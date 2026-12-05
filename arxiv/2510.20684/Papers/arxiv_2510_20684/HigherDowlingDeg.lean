module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20684.GeneralizedBell

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Higher-Order Degenerate $r$-Dowling Polynomials

Formal and convergent real-analytic exponential generating functions, Stirling and divided-
difference expansions, positivity and capacity bounds under $\alpha \mid m$ and $\alpha \mid r$,
recurrence relations, binomial expansions, erratum counterexamples, and $\alpha \to 0$ limits for
the higher-order degenerate $r$-Dowling polynomials $D^{\lambda, x}_{m, r}(n; \alpha)$ in Section 4
of *Higher Order $r$-Dowling polynomials* (`arXiv:2510.20684`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20684.degExp_self`, `Papers.arxiv_2510_20684.degExp_nat_mul`,
  `Papers.arxiv_2510_20684.degExp_of_dvd`, `Papers.arxiv_2510_20684.degExpSubOneDiv_of_dvd`,
  `Papers.arxiv_2510_20684.higherDowlingEGF_eq_pow_of_dvd`: polynomial-power specialization
  $(1 + \alpha X)^{r/\alpha} \exp\bigl(x\lambda \frac{(1 + \alpha X)^{m/\alpha} - 1}{m}\bigr)$ in
  $R\llbracket X \rrbracket$ when $\alpha \mid m$ and $\alpha \mid r$.
- `Papers.arxiv_2510_20684.hasSum_higherDowling_div_factorial`,
  `Papers.arxiv_2510_20684.tsum_higherDowling_div_factorial`,
  `Papers.arxiv_2510_20684.hasSum_higherDowling_div_factorial_rpow`,
  `Papers.arxiv_2510_20684.hasSum_higherDowling_div_factorial_of_dvd`,
  `Papers.arxiv_2510_20684.hasSum_higherDowling_div_factorial_rpow_of_dvd`: convergent real
  exponential generating function identities on $|\alpha z| < 1$ (and all $z \in \mathbb{R}$,
  including $1 + \alpha z > 0$, when $\alpha \mid m$ and $\alpha \mid r$).
- `Papers.arxiv_2510_20684.higherDowling_deg_eq_sum_genStirling`,
  `Papers.arxiv_2510_20684.higherDowling_deg_eq_sum_dividedDiff`,
  `Papers.arxiv_2510_20684.genStirling_eq_zero_of_dvd_of_gt`,
  `Papers.arxiv_2510_20684.genStirling_nonneg_of_dvd`,
  `Papers.arxiv_2510_20684.higherDowling_nonneg_of_dvd`: Stirling expansion, divided-difference
  closed form, capacity vanishing, and non-negativity when $\alpha \mid m$ and $\alpha \mid r$.
- `Papers.arxiv_2510_20684.higherDowling_deg_succ_shift`,
  `Papers.arxiv_2510_20684.higherDowling_deg_succ_shift_nat`,
  `Papers.arxiv_2510_20684.higherDowling_deg_succ_rec`,
  `Papers.arxiv_2510_20684.higherDowling_deg_succ_shift_erratum_counterexample`: repaired shift
  recurrence, degenerate binomial recurrence, and counterexample to the misprinted subscript.
- `Papers.arxiv_2510_20684.higherDowling_deg_succ_split`,
  `Papers.arxiv_2510_20684.higherDowling_deg_succ_split_higherDowling`,
  `Papers.arxiv_2510_20684.higherDowling_deg_succ_split_erratum_counterexample`: repaired split
  recurrence and counterexamples isolating both $(m + r \mid \alpha)_i$ and the omitted $\lambda$.
- `Papers.arxiv_2510_20684.higherDowling_deg_add_r`,
  `Papers.arxiv_2510_20684.higherDowling_deg_eq_sum_genBell_zero`,
  `Papers.arxiv_2510_20684.higherDowling_deg_eq_sum_erratum_counterexample`: repaired binomial
  expansion in $(r)_{n - i, \alpha}$ and counterexample to $\lambda^i B_i(x, \alpha, m, 0)$.
- `Papers.arxiv_2510_20684.higherDowling_zero_alpha`,
  `Papers.arxiv_2510_20684.tendsto_higherDowling_zero_alpha`,
  `Papers.arxiv_2510_20684.exists_higherDowling_deg_joint_witness`: classical $\alpha = 0$
  specialization and $\alpha \to 0$ limit, plus concrete non-degenerate joint evaluation witness
  at $(\alpha, m, r, x, \lambda, n) = (2, 4, 4, 2, 3, 2)$.

## Source correspondence

Source file: `Dowling.tex` (`arXiv:2510.20684`, Section 4):
- Equation (31) & first theorem of Section 4 (`Dowling.tex:527-540`):
  `degExp_self`, `degExp_nat_mul`, `degExp_of_dvd`, `degExpSubOneDiv_of_dvd`,
  `higherDowlingEGF_eq_pow_of_dvd`, `hasSum_higherDowling_div_factorial`,
  `tsum_higherDowling_div_factorial`, `hasSum_higherDowling_div_factorial_rpow`,
  `hasSum_higherDowling_div_factorial_of_dvd`, `hasSum_higherDowling_div_factorial_rpow_of_dvd`.
- Second theorem of Section 4 (`\label{Deg. r-Dowling th}`, `Dowling.tex:542-549`):
  `higherDowling_deg_eq_sum_genStirling`, `higherDowling_deg_eq_sum_dividedDiff`,
  `genStirling_eq_zero_of_dvd_of_gt`, `genStirling_nonneg_of_dvd`, `higherDowling_nonneg_of_dvd`,
  `genStirling_neg_of_not_dvd_example`.
- Third theorem of Section 4 (`Dowling.tex:551-563`): `higherDowling_deg_succ_shift`,
  `higherDowling_deg_succ_shift_nat`, `higherDowling_deg_succ_rec`,
  `higherDowling_deg_succ_shift_erratum_counterexample`.
- Fourth theorem of Section 4 (`Dowling.tex:565-576`): `higherDowling_deg_succ_split`,
  `higherDowling_deg_succ_split_higherDowling`,
  `higherDowling_deg_succ_split_erratum_counterexample`.
- Fifth theorem of Section 4 (`Dowling.tex:579-586`): `higherDowling_deg_add_r`,
  `higherDowling_deg_eq_sum_genBell_zero`, `higherDowling_deg_eq_sum_erratum_counterexample`.

## Formalization Notes

- `Dowling.tex:553, 562` prints $D^{\lambda, x}_{m + r - \alpha, r}(n; \alpha)$ in place of
  $D^{\lambda, x}_{m, m + r - \alpha}(n; \alpha)$. At $(n, \lambda, x, \alpha, m, r) =
  (1, 1, 1, 1, 2, 2)$ the true value is $8$ whereas the printed right-hand side gives $7 \ne 8$.
- `Dowling.tex:567, 575` prints $(m + r \mid \alpha)_i B_{n - i}(\alpha, m, 0, x)$ in place of
  $(m + r - \alpha)_{i, \alpha} B_{n - i}(\lambda x, \alpha, m, 0)$. At
  $(n, \lambda, x, \alpha, m, r) = (1, 3, 1, 1, 2, 2)$ the true value is $26$, while the printed
  right-hand side gives $23 \ne 26$ ($29 \ne 26$ with $(m + r)_{i, \alpha}$ alone and $20 \ne 26$
  with omitted $\lambda$ alone; at $(1, 1, 1, 1, 1, 1)$ it gives $4 \ne 3$).
- `Dowling.tex:581` prints an unbound subscript $n - k$ for $n - i$ and writes
  $\lambda^i B_i(\alpha, m, 0, x)$ in place of $B_i(\lambda x, \alpha, m, 0)$. At
  $(n, \lambda, x, \alpha, m, r) = (2, 2, 1, 1, 2, 2)$ the true value is $16$ whereas the printed
  sum (with $n - i$) evaluates to $18 \ne 16$.
-/

public section

namespace Papers.arxiv_2510_20684

open Finset PowerSeries
open scoped Topology

/-! ### Polynomial specialization of formal degenerate exponentials and EGF -/

section FormalPolynomialEGF

/-- Degenerate falling factorial $(\alpha)_{k, \alpha}$ vanishes for all $k \ge 2$. -/
theorem degenerateDescFactorial_self_of_lt {A : Type*} [CommRing A] (α : A) {k : ℕ}
    (hk : 2 ≤ k) :
    degenerateDescFactorial α α k = 0 := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_lt_of_le one_lt_two hk)) ?_
  simp

section PowerSeriesDiv

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Base identity $e_\alpha^\alpha(X) = 1 + \alpha X$ in $R\llbracket X \rrbracket$. -/
theorem degExp_self (α : R) : PowerSeries.degExp α α = 1 + C α * X := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · have hk : 2 ≤ k + 2 := by omega
    simp [degenerateDescFactorial_self_of_lt α hk]

/-- Natural-multiple specialization $e_\alpha^{q\alpha}(X) = (1 + \alpha X)^q$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_nat_mul (α : R) (q : ℕ) :
    PowerSeries.degExp α ((q : R) * α) = (1 + C α * X) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hcast : ((q + 1 : ℕ) : R) * α = (q : R) * α + α := by push_cast; ring
    rw [hcast, PowerSeries.degExp_add, ih, degExp_self, pow_succ]

/-- When $\alpha \mid r$ in $\mathbb{N}$, $e_\alpha^r(X) = (1 + \alpha X)^{r / \alpha}$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_of_dvd {α r : ℕ} (hαr : α ∣ r) :
    PowerSeries.degExp (α : R) (r : R) = (1 + C (α : R) * X) ^ (r / α) := by
  have hm : ((r / α : ℕ) : R) * (α : R) = (r : R) := by
    rw [← Nat.cast_mul]
    exact congrArg Nat.cast (Nat.div_mul_cancel hαr)
  rw [← hm, degExp_nat_mul]

/-- When $1 \le m$ and $\alpha \mid m$, $(e_\alpha^m(X) - 1) / m =
m^{-1} ((1 + \alpha X)^{m / \alpha} - 1)$ in $R\llbracket X \rrbracket$. -/
theorem degExpSubOneDiv_of_dvd {α m : ℕ} (hm : 1 ≤ m) (hαm : α ∣ m) :
    degExpSubOneDiv (α : R) (m : R) =
      (m : ℚ)⁻¹ • ((1 + C (α : R) * X) ^ (m / α) - 1) := by
  have hmul := C_mul_degExpSubOneDiv (α : R) (m : R)
  rw [degExp_of_dvd hαm] at hmul
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv : C (algebraMap ℚ R (m : ℚ)⁻¹) * C (m : R) = 1 := by
    rw [← map_mul, ← map_natCast (algebraMap ℚ R) m, ← map_mul, inv_mul_cancel₀ hm0, map_one,
      map_one]
  have hsmul : ∀ f : R⟦X⟧, (m : ℚ)⁻¹ • f = C (algebraMap ℚ R (m : ℚ)⁻¹) * f := fun f ↦ by
    ext n; simp [Algebra.smul_def]
  rw [hsmul, ← hmul, ← mul_assoc, hinv, one_mul]

/-- Formal exponential generating function specialization when $1 \le m$, $\alpha \mid m$, and
$\alpha \mid r$:
$\sum_{n=0}^\infty D^{\lambda, x}_{m, r}(n; \alpha) \frac{X^n}{n!} =
(1 + \alpha X)^{r / \alpha} \exp\bigl(x\lambda \frac{(1 + \alpha X)^{m / \alpha} - 1}{m}\bigr)$
in $R\llbracket X \rrbracket$. -/
theorem higherDowlingEGF_eq_pow_of_dvd (lam x : R) {α m r : ℕ}
    (hm : 1 ≤ m) (hαm : α ∣ m) (hαr : α ∣ r) :
    higherDowlingEGF lam x (α : R) (m : R) (r : R) =
      (1 + C (α : R) * X) ^ (r / α) *
        (PowerSeries.exp R).subst
          (C (x * lam) * ((m : ℚ)⁻¹ • ((1 + C (α : R) * X) ^ (m / α) - 1))) := by
  rw [higherDowlingEGF_eq, degExp_of_dvd hαr, degExpSubOneDiv_of_dvd hm hαm, mul_comm lam x]

end PowerSeriesDiv

end FormalPolynomialEGF

/-! ### Convergent real-analytic exponential generating functions -/

section RealAnalyticEGF

private lemma powerSeries_eq_of_one_add_mul_derivative_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : R) (P F G : R⟦X⟧) (h0 : constantCoeff F = constantCoeff G)
    (hF : (1 + C α * X) * d⁄dX F = P * F)
    (hG : (1 + C α * X) * d⁄dX G = P * G) : F = G := by
  let D : R⟦X⟧ := F - G
  have hD0 : coeff 0 D = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
  have hD_ode : (1 + C α * X) * d⁄dX D = P * D := by
    dsimp only [D]
    rw [map_sub, mul_sub, hF, hG, mul_sub]
  have hcoeff : ∀ n : ℕ, coeff n D = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => exact hD0
      | succ k =>
        have hcn := congrArg (coeff k) hD_ode
        have hlhs : coeff k ((1 + C α * X) * d⁄dX D) =
            ((k + 1 : ℕ) : R) * coeff (k + 1) D := by
          rw [add_mul, one_mul, mul_assoc]
          cases k with
          | zero =>
            simp only [map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero,
              coeff_derivative, zero_add, Nat.cast_one]
            ring
          | succ j =>
            simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative,
              ih (j + 1) (Nat.lt_succ_self (j + 1)), zero_mul, mul_zero, add_zero]
            push_cast; ring
        have hrhs : coeff k (P * D) = 0 := by
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [ih (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j)), mul_zero]
        rw [hlhs, hrhs] at hcn
        have hinv : algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : R) = 1 := by
          rw [← map_natCast (algebraMap ℚ R) (k + 1), ← map_mul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), map_one]
        calc coeff (k + 1) D
            = (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : R)) * coeff (k + 1) D := by
                rw [hinv, one_mul]
          _ = algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * (((k + 1 : ℕ) : R) * coeff (k + 1) D) := by
                ring
          _ = 0 := by rw [hcn, mul_zero]
  ext n
  exact sub_eq_zero.mp (hcoeff n)

private lemma taylorSeries_one_add_mul_zero (α : ℂ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ 1 + α * w) 0 = 1 + C α * X := by
  have ha1 : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
  have ha2 : AnalyticAt ℂ (fun w : ℂ ↦ α * w) 0 := analyticAt_const.mul analyticAt_id
  have hsum : (fun w : ℂ ↦ 1 + α * w) = (fun _ : ℂ ↦ (1 : ℂ)) + fun w : ℂ ↦ α * w := rfl
  have hmul : (fun w : ℂ ↦ α * w) = (fun _ : ℂ ↦ α) * fun w : ℂ ↦ w - 0 := by ext w; simp
  rw [hsum, TauCeti.taylorSeries_add ha1 ha2, TauCeti.taylorSeries_const, map_one, hmul,
    TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]

private noncomputable def complexDegExp (α c : ℝ) : ℂ → ℂ :=
  if α = 0 then fun w ↦ Complex.exp ((c : ℂ) * w)
  else fun w ↦ Complex.exp (((c / α : ℝ) : ℂ) * Complex.log (1 + (α : ℂ) * w))

private lemma mem_slitPlane_one_add_mul_of_mem_ball {α : ℝ} (hα : α ≠ 0) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) |α|⁻¹) :
    1 + (α : ℂ) * w ∈ Complex.slitPlane := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hnorm : ‖(α : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_left hw (abs_pos.mpr hα)).trans_eq
      (mul_inv_cancel₀ (abs_ne_zero.mpr hα))
  exact Complex.mem_slitPlane_of_norm_lt_one hnorm

private lemma eventually_analyticAt_complexDegExp (α c : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ (complexDegExp α c) w := by
  by_cases hα : α = 0
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    simp only [complexDegExp, hα, ↓reduceIte]
    fun_prop
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (abs_pos.mpr hα))] with w hw
    have hslit := mem_slitPlane_one_add_mul_of_mem_ball hα hw
    simp only [complexDegExp, hα, ↓reduceIte]
    exact (analyticAt_const.mul ((by fun_prop : AnalyticAt ℂ _ w).clog hslit)).cexp

private lemma eventually_hasDerivAt_complexDegExp (α c : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      (1 + (α : ℂ) * w) ≠ 0 ∧
        HasDerivAt (complexDegExp α c)
          (complexDegExp α c w * ((c : ℂ) / (1 + (α : ℂ) * w))) w := by
  by_cases hα : α = 0
  · refine Filter.Eventually.of_forall fun w ↦ ⟨by simp [hα], ?_⟩
    simp only [complexDegExp, hα, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero, div_one]
    simpa using ((hasDerivAt_id w).const_mul (c : ℂ)).cexp
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (abs_pos.mpr hα))] with w hw
    have hslit := mem_slitPlane_one_add_mul_of_mem_ball hα hw
    refine ⟨Complex.slitPlane_ne_zero hslit, ?_⟩
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 + (α : ℂ) * z) (α : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (α : ℂ)).const_add (1 : ℂ)
    have hd : HasDerivAt (complexDegExp α c)
        (complexDegExp α c w * (((c / α : ℝ) : ℂ) * ((α : ℂ) / (1 + (α : ℂ) * w)))) w := by
      simpa [complexDegExp, hα] using ((hlin.clog hslit).const_mul ((c / α : ℝ) : ℂ)).cexp
    have hca : ((c / α : ℝ) : ℂ) * (α : ℂ) = (c : ℂ) := by
      exact_mod_cast div_mul_cancel₀ c hα
    refine hd.congr_deriv ?_
    rw [← mul_div_assoc, hca]

private lemma taylorSeries_complexDegExp_zero (α c : ℝ) :
    TauCeti.taylorSeries (complexDegExp α c) 0 = PowerSeries.degExp (α : ℂ) (c : ℂ) := by
  have hE_ev := eventually_analyticAt_complexDegExp α c
  have hE0_an : AnalyticAt ℂ (complexDegExp α c) 0 := hE_ev.self_of_nhds
  have hderiv_ev :
      ((fun w : ℂ ↦ 1 + (α : ℂ) * w) * deriv (complexDegExp α c)) =ᶠ[𝓝 (0 : ℂ)]
        ((fun _ : ℂ ↦ (c : ℂ)) * complexDegExp α c) := by
    filter_upwards [eventually_hasDerivAt_complexDegExp α c] with w ⟨hne, hd⟩
    change (1 + (α : ℂ) * w) * deriv (complexDegExp α c) w = (c : ℂ) * complexDegExp α c w
    rw [hd.deriv]
    calc (1 + (α : ℂ) * w) * (complexDegExp α c w * ((c : ℂ) / (1 + (α : ℂ) * w)))
        = (c : ℂ) * ((1 + (α : ℂ) * w) / (1 + (α : ℂ) * w)) * complexDegExp α c w := by ring
      _ = (c : ℂ) * complexDegExp α c w := by rw [div_self hne, mul_one]
  have hconst : constantCoeff (TauCeti.taylorSeries (complexDegExp α c) 0) =
      constantCoeff (PowerSeries.degExp (α : ℂ) (c : ℂ)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries, Function.iterate_zero,
      id_eq, constantCoeff_degExp]
    by_cases hα : α = 0 <;> simp [complexDegExp, hα]
  have hode : (1 + C (α : ℂ) * X) * d⁄dX (TauCeti.taylorSeries (complexDegExp α c) 0) =
      C (c : ℂ) * TauCeti.taylorSeries (complexDegExp α c) 0 := by
    rw [TauCeti.derivative_taylorSeries_of_eventually hE_ev, ← taylorSeries_one_add_mul_zero,
      ← TauCeti.taylorSeries_mul (by fun_prop) hE0_an.deriv, TauCeti.taylorSeries_congr hderiv_ev,
      TauCeti.taylorSeries_mul analyticAt_const hE0_an, TauCeti.taylorSeries_const]
  exact powerSeries_eq_of_one_add_mul_derivative_eq (α : ℂ) (C (c : ℂ)) _ _ hconst hode
    (one_add_C_mul_X_mul_derivative_degExp (α : ℂ) (c : ℂ))

private noncomputable def complexHigherDowlingGen (lam x α m r : ℝ) (w : ℂ) : ℂ :=
  complexDegExp α r w *
    Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m w - 1))

private lemma taylorSeries_complexHigherDowlingGen (lam x α : ℝ) {m : ℝ} (r : ℝ) (hm : m ≠ 0) :
    TauCeti.taylorSeries (complexHigherDowlingGen lam x α m r) 0 =
      higherDowlingEGF (lam : ℂ) (x : ℂ) (α : ℂ) (m : ℂ) (r : ℂ) := by
  let F : ℂ → ℂ := complexHigherDowlingGen lam x α m r
  have hEr_ev := eventually_analyticAt_complexDegExp α r
  have hEm_ev := eventually_analyticAt_complexDegExp α m
  have hEm0_an : AnalyticAt ℂ (complexDegExp α m) 0 := hEm_ev.self_of_nhds
  have hF_ev : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ F w := by
    filter_upwards [hEr_ev, hEm_ev] with w hEr hEm
    exact hEr.mul (analyticAt_const.mul (hEm.sub analyticAt_const)).cexp
  have hF0_an : AnalyticAt ℂ F 0 := hF_ev.self_of_nhds
  have hF_deriv_ev :
      ((fun w : ℂ ↦ 1 + (α : ℂ) * w) * deriv F) =ᶠ[𝓝 (0 : ℂ)]
        ((fun w : ℂ ↦ (r : ℂ) + (lam : ℂ) * (x : ℂ) * complexDegExp α m w) * F) := by
    filter_upwards [eventually_hasDerivAt_complexDegExp α r,
      eventually_hasDerivAt_complexDegExp α m] with w ⟨hne, hdEr⟩ ⟨_, hdEm⟩
    have hdExp : HasDerivAt
        (fun u : ℂ ↦ Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m u - 1)))
        (Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m w - 1)) *
          (((lam * x / m : ℝ) : ℂ) *
            (complexDegExp α m w * ((m : ℂ) / (1 + (α : ℂ) * w))))) w := by
      simpa using (((hdEm.sub_const 1).const_mul ((lam * x / m : ℝ) : ℂ))).cexp
    have hdF : HasDerivAt F _ w := hdEr.mul hdExp
    change (1 + (α : ℂ) * w) * deriv F w =
      ((r : ℂ) + (lam : ℂ) * (x : ℂ) * complexDegExp α m w) * F w
    rw [hdF.deriv]
    have hdiv : ((lam * x / m : ℝ) : ℂ) * (m : ℂ) = (lam : ℂ) * (x : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (lam * x) hm
    change (1 + (α : ℂ) * w) * _ =
      ((r : ℂ) + (lam : ℂ) * (x : ℂ) * complexDegExp α m w) *
        (complexDegExp α r w *
          Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m w - 1)))
    calc (1 + (α : ℂ) * w) *
          (complexDegExp α r w * ((r : ℂ) / (1 + (α : ℂ) * w)) *
              Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m w - 1)) +
            complexDegExp α r w *
              (Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m w - 1)) *
                (((lam * x / m : ℝ) : ℂ) *
                  (complexDegExp α m w * ((m : ℂ) / (1 + (α : ℂ) * w))))))
        = ((r : ℂ) + (((lam * x / m : ℝ) : ℂ) * (m : ℂ)) * complexDegExp α m w) *
            ((1 + (α : ℂ) * w) / (1 + (α : ℂ) * w)) *
            (complexDegExp α r w *
              Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m w - 1))) := by ring
      _ = ((r : ℂ) + (lam : ℂ) * (x : ℂ) * complexDegExp α m w) *
            (complexDegExp α r w *
              Complex.exp (((lam * x / m : ℝ) : ℂ) * (complexDegExp α m w - 1))) := by
            rw [hdiv, div_self hne, mul_one]
  have hcoef_an : AnalyticAt ℂ
      (fun w : ℂ ↦ (r : ℂ) + (lam : ℂ) * (x : ℂ) * complexDegExp α m w) 0 :=
    analyticAt_const.add (analyticAt_const.mul hEm0_an)
  have hcoef_ts :
      TauCeti.taylorSeries (fun w : ℂ ↦ (r : ℂ) + (lam : ℂ) * (x : ℂ) * complexDegExp α m w) 0 =
        C (r : ℂ) + C ((lam : ℂ) * (x : ℂ)) * PowerSeries.degExp (α : ℂ) (m : ℂ) := by
    have hsplit : (fun w : ℂ ↦ (r : ℂ) + (lam : ℂ) * (x : ℂ) * complexDegExp α m w) =
        (fun _ : ℂ ↦ (r : ℂ)) + (fun _ : ℂ ↦ (lam : ℂ) * (x : ℂ)) * complexDegExp α m := rfl
    rw [hsplit, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul hEm0_an),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul analyticAt_const hEm0_an,
      TauCeti.taylorSeries_const, taylorSeries_complexDegExp_zero α m]
  have hode_F : (1 + C (α : ℂ) * X) * d⁄dX (TauCeti.taylorSeries F 0) =
      (C (r : ℂ) + C ((lam : ℂ) * (x : ℂ)) * PowerSeries.degExp (α : ℂ) (m : ℂ)) *
        TauCeti.taylorSeries F 0 := by
    rw [TauCeti.derivative_taylorSeries_of_eventually hF_ev, ← taylorSeries_one_add_mul_zero,
      ← TauCeti.taylorSeries_mul (by fun_prop) hF0_an.deriv,
      TauCeti.taylorSeries_congr hF_deriv_ev, TauCeti.taylorSeries_mul hcoef_an hF0_an, hcoef_ts]
  have hode_rhs : (1 + C (α : ℂ) * X) *
      d⁄dX (higherDowlingEGF (lam : ℂ) (x : ℂ) (α : ℂ) (m : ℂ) (r : ℂ)) =
      (C (r : ℂ) + C ((lam : ℂ) * (x : ℂ)) * PowerSeries.degExp (α : ℂ) (m : ℂ)) *
        higherDowlingEGF (lam : ℂ) (x : ℂ) (α : ℂ) (m : ℂ) (r : ℂ) := by
    rw [higherDowlingEGF_eq_genBellEGF, one_add_C_mul_X_mul_derivative_genBellEGF]; ring
  have hc0 : constantCoeff (TauCeti.taylorSeries F 0) =
      constantCoeff (higherDowlingEGF (lam : ℂ) (x : ℂ) (α : ℂ) (m : ℂ) (r : ℂ)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      TauCeti.coeff_taylorSeries, Function.iterate_zero, id_eq, coeff_higherDowlingEGF]
    by_cases hα : α = 0 <;> simp [F, complexHigherDowlingGen, complexDegExp, hα]
  exact powerSeries_eq_of_one_add_mul_derivative_eq (α : ℂ) _ _ _ hc0 hode_F hode_rhs

private lemma hasSum_real_of_complex_taylorSeries {f : ℂ → ℂ} (lam x α m r z val : ℝ)
    (ha : AnalyticAt ℂ f 0)
    (hts : TauCeti.taylorSeries f 0 =
      higherDowlingEGF (lam : ℂ) (x : ℂ) (α : ℂ) (m : ℂ) (r : ℂ))
    (hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((z : ℂ) - 0) ^ n • iteratedDeriv n f 0)
      (f (z : ℂ)))
    (hval : (f (z : ℂ)).re = val) :
    HasSum (fun n : ℕ ↦ higherDowling lam x α m r n * (z ^ n / (n.factorial : ℝ))) val := by
  have hC : HasSum (fun n : ℕ ↦
      (((higherDowling lam x α m r n * (z ^ n / (n.factorial : ℝ)) : ℝ) : ℂ))) (f (z : ℂ)) := by
    refine hsum.congr_fun fun n ↦ ?_
    have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
      rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul]
    have hcast : higherDowling (lam : ℂ) (x : ℂ) (α : ℂ) (m : ℂ) (r : ℂ) n =
        ((higherDowling lam x α m r n : ℝ) : ℂ) := by
      simpa using (RingHom.map_higherDowling Complex.ofRealHom lam x α m r n).symm
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts, coeff_higherDowlingEGF,
      Algebra.smul_def, eq_ratCast, hcast]
    push_cast; ring
  have hre := Complex.hasSum_re hC
  simp only [Complex.ofReal_re] at hre
  rwa [hval] at hre

/-- Convergent real exponential generating function for higher-order degenerate $r$-Dowling
polynomials: for $m \ne 0$ and $|\alpha z| < 1$,
$\sum_{n=0}^{\infty} D^{\lambda, x}_{m, r}(n; \alpha) \frac{z^n}{n!} =
e_\alpha^r(z) \exp\bigl(x\lambda \frac{e_\alpha^m(z) - 1}{m}\bigr)$. -/
theorem hasSum_higherDowling_div_factorial (lam x α m r z : ℝ)
    (hm : m ≠ 0) (hz : |α * z| < 1) :
    HasSum (fun n : ℕ ↦ higherDowling lam x α m r n * (z ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp α r z *
        Real.exp (x * lam * ((Real.degenerateExp α m z - 1) / m))) := by
  have hF0_an : AnalyticAt ℂ (complexHigherDowlingGen lam x α m r) 0 :=
    (eventually_analyticAt_complexDegExp α r).self_of_nhds.mul
      (analyticAt_const.mul
        (((eventually_analyticAt_complexDegExp α m).self_of_nhds).sub analyticAt_const)).cexp
  have hdeg_eval : ∀ c : ℝ,
      complexDegExp α c (z : ℂ) = (Real.degenerateExp α c z : ℂ) := fun c ↦ by
    by_cases hα : α = 0
    · simp only [complexDegExp, hα, ↓reduceIte, Real.degenerateExp_zero_left]
      rw [show (c : ℂ) * (z : ℂ) = ((c * z : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    · have hpos : 0 < 1 + α * z := by linarith [(abs_lt.mp hz).1]
      have hlog : Complex.log (1 + (α : ℂ) * (z : ℂ)) = (Real.log (1 + α * z) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.ofReal_log hpos.le]
      simp only [complexDegExp, hα, ↓reduceIte, hlog, Real.degenerateExp_of_ne_zero hα,
        Real.rpow_def_of_pos hpos]
      rw [show ((c / α : ℝ) : ℂ) * (Real.log (1 + α * z) : ℂ) =
          ((Real.log (1 + α * z) * (c / α) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
  have hval : (complexHigherDowlingGen lam x α m r (z : ℂ)).re =
      Real.degenerateExp α r z *
        Real.exp (x * lam * ((Real.degenerateExp α m z - 1) / m)) := by
    unfold complexHigherDowlingGen
    rw [hdeg_eval r, hdeg_eval m]
    have hexp : Complex.exp (((lam * x / m : ℝ) : ℂ) * ((Real.degenerateExp α m z : ℂ) - 1)) =
        (Real.exp (x * lam * ((Real.degenerateExp α m z - 1) / m)) : ℂ) := by
      rw [show ((lam * x / m : ℝ) : ℂ) * ((Real.degenerateExp α m z : ℂ) - 1) =
          ((x * lam * ((Real.degenerateExp α m z - 1) / m) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases hα : α = 0
  · have hdiff : Differentiable ℂ (complexHigherDowlingGen lam x α m r) := by
      unfold complexHigherDowlingGen
      simp only [complexDegExp, hα, ↓reduceIte]
      fun_prop
    exact hasSum_real_of_complex_taylorSeries lam x α m r z _ hF0_an
      (taylorSeries_complexHigherDowlingGen lam x α r hm)
      (Complex.hasSum_taylorSeries_of_entire hdiff 0 (z : ℂ)) hval
  · have hRpos : 0 < |α|⁻¹ := inv_pos.mpr (abs_pos.mpr hα)
    have hdiff : DifferentiableOn ℂ (complexHigherDowlingGen lam x α m r)
        (Metric.ball (0 : ℂ) |α|⁻¹) := fun w hw ↦ by
      have hslit := mem_slitPlane_one_add_mul_of_mem_ball hα hw
      have hlog : AnalyticAt ℂ (fun u : ℂ ↦ Complex.log (1 + (α : ℂ) * u)) w :=
        (by fun_prop : AnalyticAt ℂ _ w).clog hslit
      have han : AnalyticAt ℂ (complexHigherDowlingGen lam x α m r) w := by
        unfold complexHigherDowlingGen
        simp only [complexDegExp, hα, ↓reduceIte]
        exact (analyticAt_const.mul hlog).cexp.mul
          (analyticAt_const.mul ((analyticAt_const.mul hlog).cexp.sub analyticAt_const)).cexp
      exact han.differentiableAt.differentiableWithinAt
    have hz_ball : (z : ℂ) ∈ Metric.ball (0 : ℂ) |α|⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |z| * |α| < 1 := by rwa [← abs_mul, mul_comm]
      calc |z| = |z| * |α| * |α|⁻¹ := by rw [mul_inv_cancel_right₀ (abs_ne_zero.mpr hα)]
        _ < 1 * |α|⁻¹ := mul_lt_mul_of_pos_right h1 hRpos
        _ = |α|⁻¹ := one_mul _
    exact hasSum_real_of_complex_taylorSeries lam x α m r z _ hF0_an
      (taylorSeries_complexHigherDowlingGen lam x α r hm)
      (Complex.hasSum_taylorSeries_on_ball hdiff hz_ball) hval

/-- `tsum` form of the real exponential generating function: for $m \ne 0$ and $|\alpha z| < 1$,
$\sum_{n=0}^{\infty} D^{\lambda, x}_{m, r}(n; \alpha) \frac{z^n}{n!} =
e_\alpha^r(z) \exp\bigl(x\lambda \frac{e_\alpha^m(z) - 1}{m}\bigr)$. -/
theorem tsum_higherDowling_div_factorial (lam x α m r z : ℝ)
    (hm : m ≠ 0) (hz : |α * z| < 1) :
    (∑' n : ℕ, higherDowling lam x α m r n * (z ^ n / (n.factorial : ℝ))) =
      Real.degenerateExp α r z *
        Real.exp (x * lam * ((Real.degenerateExp α m z - 1) / m)) :=
  (hasSum_higherDowling_div_factorial lam x α m r z hm hz).tsum_eq

/-- Explicit `Real.rpow` form of the convergent exponential generating function for $\alpha \ne 0$,
$m \ne 0$, and $|\alpha z| < 1$:
$\sum_{n=0}^{\infty} D^{\lambda, x}_{m, r}(n; \alpha) \frac{z^n}{n!} =
(1 + \alpha z)^{r / \alpha} \exp\bigl(x\lambda \frac{(1 + \alpha z)^{m / \alpha} - 1}{m}\bigr)$. -/
theorem hasSum_higherDowling_div_factorial_rpow (lam x α m r z : ℝ)
    (hα : α ≠ 0) (hm : m ≠ 0) (hz : |α * z| < 1) :
    HasSum (fun n : ℕ ↦ higherDowling lam x α m r n * (z ^ n / (n.factorial : ℝ)))
      ((1 + α * z) ^ (r / α) *
        Real.exp (x * lam * (((1 + α * z) ^ (m / α) - 1) / m))) := by
  simpa [Real.degenerateExp_of_ne_zero hα] using
    hasSum_higherDowling_div_factorial lam x α m r z hm hz

/-- Entire real exponential generating function when $1 \le m$, $\alpha \mid m$, and
$\alpha \mid r$: for every $z \in \mathbb{R}$,
$\sum_{n=0}^{\infty} D^{\lambda, x}_{m, r}(n; \alpha) \frac{z^n}{n!} =
(1 + \alpha z)^{r / \alpha} \exp\bigl(x\lambda \frac{(1 + \alpha z)^{m / \alpha} - 1}{m}\bigr)$. -/
theorem hasSum_higherDowling_div_factorial_of_dvd (lam x : ℝ) {α m r : ℕ}
    (hm : 1 ≤ m) (hαm : α ∣ m) (hαr : α ∣ r) (z : ℝ) :
    HasSum (fun n : ℕ ↦
        higherDowling lam x (α : ℝ) (m : ℝ) (r : ℝ) n * (z ^ n / (n.factorial : ℝ)))
      ((1 + (α : ℝ) * z) ^ (r / α) *
        Real.exp (x * lam * (((1 + (α : ℝ) * z) ^ (m / α) - 1) / (m : ℝ)))) := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact absurd (eq_zero_of_zero_dvd hαm) (by omega)
  have hαR : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα0
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G : ℂ → ℂ := fun w ↦
    (1 + (α : ℂ) * w) ^ (r / α) *
      Complex.exp (((lam * x / (m : ℝ) : ℝ) : ℂ) * ((1 + (α : ℂ) * w) ^ (m / α) - 1))
  have hG_diff : Differentiable ℂ G := by dsimp only [G]; fun_prop
  have hG_an : AnalyticAt ℂ G 0 := by dsimp only [G]; fun_prop
  have hG_eq : G =ᶠ[𝓝 (0 : ℂ)] complexHigherDowlingGen lam x (α : ℝ) (m : ℝ) (r : ℝ) := by
    have hRpos : 0 < |(α : ℝ)|⁻¹ := inv_pos.mpr (abs_pos.mpr hαR)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hRpos] with w hw
    have hslit := mem_slitPlane_one_add_mul_of_mem_ball hαR hw
    have hpow : ∀ {c : ℕ}, α ∣ c →
        (1 + (α : ℂ) * w) ^ (c / α) = complexDegExp (α : ℝ) (c : ℝ) w := by
      intro c hc
      have hdiv : ((c : ℝ) / (α : ℝ) : ℝ) = ((c / α : ℕ) : ℝ) := by
        have hmul : ((c / α : ℕ) : ℝ) * (α : ℝ) = (c : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hc
        exact (div_eq_iff hαR).mpr hmul.symm
      simp only [complexDegExp, hαR, ↓reduceIte]
      rw [hdiv, Complex.ofReal_natCast, Complex.exp_nat_mul, Complex.ofReal_natCast,
        Complex.exp_log (Complex.slitPlane_ne_zero (by simpa using hslit))]
    dsimp only [G, complexHigherDowlingGen]
    rw [hpow hαr, hpow hαm]
  have hts : TauCeti.taylorSeries G 0 =
      higherDowlingEGF (lam : ℂ) (x : ℂ) (α : ℂ) (m : ℂ) (r : ℂ) := by
    rw [TauCeti.taylorSeries_congr hG_eq]
    simpa using taylorSeries_complexHigherDowlingGen lam x (α : ℝ) (r : ℝ) hmR
  have hval : (G (z : ℂ)).re =
      (1 + (α : ℝ) * z) ^ (r / α) *
        Real.exp (x * lam * (((1 + (α : ℝ) * z) ^ (m / α) - 1) / (m : ℝ))) := by
    have hG_real : G (z : ℂ) =
        (((1 + (α : ℝ) * z) ^ (r / α) *
          Real.exp (x * lam * (((1 + (α : ℝ) * z) ^ (m / α) - 1) / (m : ℝ))) : ℝ) : ℂ) := by
      dsimp only [G]
      have hexp : Complex.exp (((lam * x / (m : ℝ) : ℝ) : ℂ) *
          ((1 + (α : ℂ) * (z : ℂ)) ^ (m / α) - 1)) =
          (Real.exp (x * lam * (((1 + (α : ℝ) * z) ^ (m / α) - 1) / (m : ℝ))) : ℂ) := by
        rw [show ((lam * x / (m : ℝ) : ℝ) : ℂ) * ((1 + (α : ℂ) * (z : ℂ)) ^ (m / α) - 1) =
            ((x * lam * (((1 + (α : ℝ) * z) ^ (m / α) - 1) / (m : ℝ)) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp]
      rw [hexp]
      push_cast; rfl
    rw [hG_real, Complex.ofReal_re]
  exact hasSum_real_of_complex_taylorSeries lam x (α : ℝ) (m : ℝ) (r : ℝ) z _ hG_an
    (by simpa using hts) (Complex.hasSum_taylorSeries_of_entire hG_diff 0 (z : ℂ)) hval

/-- `Real.rpow` form of the convergent generating function when $1 \le m$, $\alpha \mid m$, and
$\alpha \mid r$ (holding for all $z \in \mathbb{R}$, and in particular on $1 + \alpha z > 0$):
$\sum_{n=0}^{\infty} D^{\lambda, x}_{m, r}(n; \alpha) \frac{z^n}{n!} =
(1 + \alpha z)^{r / \alpha} \exp\bigl(x\lambda \frac{(1 + \alpha z)^{m / \alpha} - 1}{m}\bigr)$. -/
theorem hasSum_higherDowling_div_factorial_rpow_of_dvd (lam x : ℝ) {α m r : ℕ}
    (hm : 1 ≤ m) (hαm : α ∣ m) (hαr : α ∣ r) (z : ℝ) :
    HasSum (fun n : ℕ ↦
        higherDowling lam x (α : ℝ) (m : ℝ) (r : ℝ) n * (z ^ n / (n.factorial : ℝ)))
      ((1 + (α : ℝ) * z) ^ ((r : ℝ) / (α : ℝ)) *
        Real.exp (x * lam * (((1 + (α : ℝ) * z) ^ ((m : ℝ) / (α : ℝ)) - 1) / (m : ℝ)))) := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact absurd (eq_zero_of_zero_dvd hαm) (by omega)
  have hαR : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα0
  have hdiv : ∀ {c : ℕ}, α ∣ c → (c : ℝ) / (α : ℝ) = ((c / α : ℕ) : ℝ) := by
    intro c hc
    have hmul : ((c / α : ℕ) : ℝ) * (α : ℝ) = (c : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hc
    exact (div_eq_iff hαR).mpr hmul.symm
  rw [hdiv hαr, hdiv hαm, Real.rpow_natCast, Real.rpow_natCast]
  exact hasSum_higherDowling_div_factorial_of_dvd lam x hm hαm hαr z

end RealAnalyticEGF

/-! ### Stirling expansion, divided differences, and non-negativity under divisibility -/

section StirlingAndPositivity

/-- Stirling-number expansion of higher-order degenerate $r$-Dowling polynomials over any
commutative ring:
$D^{\lambda, x}_{m, r}(n; \alpha) = \sum_{k=0}^n (x\lambda)^k S(n, k; \alpha, m, r)$. -/
theorem higherDowling_deg_eq_sum_genStirling {A : Type*} [CommRing A]
    (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r n =
      ∑ k ∈ Finset.range (n + 1), (x * lam) ^ k * genStirling α m r n k := by
  rw [higherDowling_def]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm x lam]

/-- Divided-difference expansion over any field of characteristic zero with $m \ne 0$:
$D^{\lambda, x}_{m, r}(n; \alpha) = \sum_{k=0}^n \frac{(x\lambda)^k}{m^k k!}
\sum_{s=0}^k \binom{k}{s} (-1)^{k - s} (ms + r)_{n, \alpha}$. -/
theorem higherDowling_deg_eq_sum_dividedDiff {K : Type*} [Field K] [CharZero K]
    (lam x α m r : K) (hm : m ≠ 0) (n : ℕ) :
    higherDowling lam x α m r n =
      ∑ k ∈ Finset.range (n + 1),
        (x * lam) ^ k / (m ^ k * (k.factorial : K)) *
          ∑ s ∈ Finset.range (k + 1),
            (k.choose s : K) * (-1 : K) ^ (k - s) *
              degenerateDescFactorial α (m * (s : K) + r) n := by
  rw [higherDowling_deg_eq_sum_genStirling]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmk : m ^ k ≠ 0 := pow_ne_zero k hm
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hst := pow_mul_factorial_mul_genStirling α m r n k
  have hsum :
      (∑ s ∈ Finset.range (k + 1),
          (k.choose s : K) * (-1 : K) ^ (k - s) *
            degenerateDescFactorial α (m * (s : K) + r) n) =
        m ^ k * (k.factorial : K) * genStirling α m r n k := by
    rw [hst]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_comm m (s : K)]
    ring
  rw [hsum]
  field_simp [hmk, hk0]

/-- Capacity cutoff under $\alpha \mid m$ and $\alpha \mid r$: when $1 \le m$, $\alpha \mid m$, and
$\alpha \mid r$, $S(n, k; \alpha, m, r) = 0$ whenever $k (m / \alpha) + r / \alpha < n$. -/
theorem genStirling_eq_zero_of_dvd_of_gt {α m r : ℕ} (hm : 1 ≤ m)
    (hαm : α ∣ m) (hαr : α ∣ r) {n k : ℕ} (hgt : k * (m / α) + r / α < n) :
    genStirling (α : ℤ) (m : ℤ) (r : ℤ) n k = 0 := by
  have hqm_pos : 1 ≤ m / α := by
    have hmul := Nat.div_mul_cancel hαm
    rcases Nat.eq_zero_or_pos (m / α) with h0 | hpos
    · rw [h0, zero_mul] at hmul; omega
    · exact hpos
  have hm_eq : ((m / α : ℕ) : ℤ) * (α : ℤ) = (m : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hαm
  have hr_eq : ((r / α : ℕ) : ℤ) * (α : ℤ) = (r : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hαr
  induction n generalizing k with
  | zero => exact absurd hgt (Nat.not_lt_zero _)
  | succ n ih =>
    cases k with
    | zero =>
      rw [zero_mul, zero_add] at hgt
      rw [genStirling_succ_zero]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hgt) with hlt | heq
      · rw [ih (by simpa using hlt), mul_zero]
      · subst heq
        rw [← hr_eq, sub_self, zero_mul]
    | succ k =>
      rw [genStirling_succ_succ]
      have hlt_k : k * (m / α) + r / α < n := by
        have hstep : k * (m / α) + m / α = (k + 1) * (m / α) := by ring
        omega
      rw [ih hlt_k, zero_add]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hgt) with hlt | heq
      · rw [ih hlt, mul_zero]
      · have hcoef : (((k + 1 : ℕ) : ℤ) * (m : ℤ) - (n : ℤ) * (α : ℤ) + (r : ℤ)) = 0 := by
          have hn : (n : ℤ) = ((k + 1 : ℕ) : ℤ) * ((m / α : ℕ) : ℤ) + ((r / α : ℕ) : ℤ) := by
            exact_mod_cast heq.symm
          rw [← hm_eq, ← hr_eq, hn]; ring
        rw [hcoef, zero_mul]

/-- Combinatorial non-negativity under $\alpha \mid m$ and $\alpha \mid r$: when $1 \le m$,
$\alpha \mid m$, and $\alpha \mid r$, $S(n, k; \alpha, m, r) \ge 0$ for all $n, k \in \mathbb{N}$.
-/
theorem genStirling_nonneg_of_dvd {α m r : ℕ} (hm : 1 ≤ m) (hαm : α ∣ m) (hαr : α ∣ r)
    (n k : ℕ) :
    0 ≤ genStirling (α : ℤ) (m : ℤ) (r : ℤ) n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [genStirling_succ_zero]
      rcases lt_or_ge (r / α) n with hlt | hge
      · rw [genStirling_eq_zero_of_dvd_of_gt hm hαm hαr (by simpa using hlt), mul_zero]
      · have hsub : 0 ≤ (r : ℤ) - (n : ℤ) * (α : ℤ) := by
          have hnat : n * α ≤ r := by
            simpa [Nat.div_mul_cancel hαr] using Nat.mul_le_mul_right α hge
          have hle : ((n * α : ℕ) : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr hnat
          push_cast at hle
          linarith
        exact mul_nonneg hsub (ih 0)
    | succ k =>
      rw [genStirling_succ_succ]
      refine add_nonneg (ih k) ?_
      rcases lt_or_ge ((k + 1) * (m / α) + r / α) n with hlt | hge
      · rw [genStirling_eq_zero_of_dvd_of_gt hm hαm hαr hlt, mul_zero]
      · have hcoef : 0 ≤ ((k + 1 : ℕ) : ℤ) * (m : ℤ) - (n : ℤ) * (α : ℤ) + (r : ℤ) := by
          have hnat : n * α ≤ (k + 1) * m + r := by
            have h1 := Nat.mul_le_mul_right α hge
            rwa [add_mul, mul_assoc, Nat.div_mul_cancel hαm, Nat.div_mul_cancel hαr] at h1
          have hle : ((n * α : ℕ) : ℤ) ≤ (((k + 1) * m + r : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
          push_cast at hle ⊢
          linarith
        exact mul_nonneg hcoef (ih (k + 1))

/-- Under $1 \le m$, $\alpha \mid m$, and $\alpha \mid r$, higher-order degenerate $r$-Dowling
values $D^{\lambda, x}_{m, r}(n; \alpha)$ are non-negative integers for all
$\lambda, x, n \in \mathbb{N}$. -/
theorem higherDowling_nonneg_of_dvd (lam x : ℕ) {α m r : ℕ}
    (hm : 1 ≤ m) (hαm : α ∣ m) (hαr : α ∣ r) (n : ℕ) :
    0 ≤ higherDowling (lam : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) n := by
  rw [higherDowling_deg_eq_sum_genStirling]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg lam)) k)
    (genStirling_nonneg_of_dvd hm hαm hαr n k)

/-- Sharpness of the divisibility hypothesis $\alpha \mid r$ in `genStirling_nonneg_of_dvd`:
at $(\alpha, m, r) = (2, 2, 1)$ where $2 \nmid 1$, $S(2, 0; 2, 2, 1) = -1 < 0$. -/
theorem genStirling_neg_of_not_dvd_example :
    genStirling (2 : ℤ) 2 1 2 0 = -1 ∧ genStirling (2 : ℤ) 2 1 2 0 < 0 := by
  have h : genStirling (2 : ℤ) 2 1 2 0 = -1 := by simp [genStirling_succ_zero]
  exact ⟨h, by omega⟩

end StirlingAndPositivity

/-! ### Degenerate shift and binomial recurrences -/

section ShiftAndBinomialRecurrences

/-- Repaired shift recurrence for higher-order degenerate $r$-Dowling polynomials over any
commutative ring:
$D^{\lambda, x}_{m, r}(n + 1; \alpha) = r D^{\lambda, x}_{m, r - \alpha}(n; \alpha) +
x\lambda D^{\lambda, x}_{m, m + r - \alpha}(n; \alpha)$. -/
theorem higherDowling_deg_succ_shift {A : Type*} [CommRing A]
    (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r (n + 1) =
      r * higherDowling lam x α m (r - α) n +
        x * lam * higherDowling lam x α m (m + r - α) n := by
  rw [higherDowling_eq_genBell, higherDowling_eq_genBell, higherDowling_eq_genBell,
    genBell_succ_shift, mul_comm x lam]

/-- Natural-number divisibility specialization of the repaired shift recurrence: when $1 \le m$,
$1 \le r$, $\alpha \mid m$, and $\alpha \mid r$, both $r - \alpha$ and $m + r - \alpha$ are
non-negative multiples of $\alpha$. -/
theorem higherDowling_deg_succ_shift_nat (lam x : ℕ) {α m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hαm : α ∣ m) (hαr : α ∣ r) (n : ℕ) :
    higherDowling (lam : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) (n + 1) =
      (r : ℤ) * higherDowling (lam : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) ((r - α : ℕ) : ℤ) n +
        (x : ℤ) * (lam : ℤ) *
          higherDowling (lam : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) ((m + r - α : ℕ) : ℤ) n := by
  have hle_r : α ≤ r := Nat.le_of_dvd hr hαr
  have hle_mr : α ≤ m + r := le_trans (Nat.le_of_dvd hm hαm) (Nat.le_add_right m r)
  rw [Nat.cast_sub hle_r, Nat.cast_sub hle_mr, Nat.cast_add]
  exact higherDowling_deg_succ_shift (lam : ℤ) (x : ℤ) (α : ℤ) (m : ℤ) (r : ℤ) n

/-- Degenerate binomial recurrence for higher-order $r$-Dowling polynomials over any commutative
ring: $D^{\lambda, x}_{m, r}(n + 1; \alpha) = (r - n\alpha) D^{\lambda, x}_{m, r}(n; \alpha) +
x\lambda \sum_{k=0}^n \binom{n}{k} (m)_{k, \alpha} D^{\lambda, x}_{m, r}(n - k; \alpha)$. -/
theorem higherDowling_deg_succ_rec {A : Type*} [CommRing A]
    (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r (n + 1) =
      (r - (n : A) * α) * higherDowling lam x α m r n +
        x * lam * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : A) * degenerateDescFactorial α m k *
            higherDowling lam x α m r (n - k) := by
  simp_rw [higherDowling_eq_genBell]
  rw [genBell_succ_rec, mul_comm x lam]

/-- Erratum counterexample for the misprinted subscript in the degenerate shift recurrence: at
$(n, \lambda, x, \alpha, m, r) = (1, 1, 1, 1, 2, 2)$ (satisfying $\alpha, x, m, r \ge 1$,
$\alpha \mid m$, and $\alpha \mid r$), $D^{1, 1}_{2, 2}(2; 1) = 8$, whereas replacing
$D^{\lambda, x}_{m, m + r - \alpha}(n; \alpha)$ by
$D^{\lambda, x}_{m + r - \alpha, r}(n; \alpha)$ gives $7 \ne 8$. -/
theorem higherDowling_deg_succ_shift_erratum_counterexample :
    (1 ≤ (1 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (1 : ℕ) ∣ 2) ∧
      higherDowling (1 : ℤ) 1 1 2 2 (1 + 1) = 8 ∧
      (2 : ℤ) * higherDowling (1 : ℤ) 1 1 2 (2 - 1) 1 +
          (1 : ℤ) * 1 * higherDowling (1 : ℤ) 1 1 (2 + 2 - 1) 2 1 = 7 ∧
      ((7 : ℤ) ≠ 8) := by
  have hlhs : higherDowling (1 : ℤ) 1 1 2 2 (1 + 1) = 8 := by
    simp only [higherDowling_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero]
    norm_num
  have hrhs :
      (2 : ℤ) * higherDowling (1 : ℤ) 1 1 2 (2 - 1) 1 +
          (1 : ℤ) * 1 * higherDowling (1 : ℤ) 1 1 (2 + 2 - 1) 2 1 = 7 := by
    simp only [higherDowling_one]
    norm_num
  exact ⟨⟨le_refl 1, by decide, ⟨2, rfl⟩⟩, hlhs, hrhs, by decide⟩

end ShiftAndBinomialRecurrences

/-! ### Degenerate split recurrence -/

section SplitRecurrence

/-- Repaired split recurrence for higher-order degenerate $r$-Dowling polynomials over any
commutative ring:
$D^{\lambda, x}_{m, r}(n + 1; \alpha) = r D^{\lambda, x}_{m, r - \alpha}(n; \alpha) +
x\lambda \sum_{i=0}^n \binom{n}{i} (m + r - \alpha)_{i, \alpha} B_{n - i}(\lambda x, \alpha, m, 0)$.
-/
theorem higherDowling_deg_succ_split {A : Type*} [CommRing A]
    (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r (n + 1) =
      r * higherDowling lam x α m (r - α) n +
        x * lam * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : A) * degenerateDescFactorial α (m + r - α) i *
            genBell (lam * x) α m 0 (n - i) := by
  rw [higherDowling_eq_genBell, higherDowling_eq_genBell, genBell_succ_split, mul_comm x lam]

/-- Equivalent form of the repaired split recurrence written purely in terms of `higherDowling`:
$D^{\lambda, x}_{m, r}(n + 1; \alpha) = r D^{\lambda, x}_{m, r - \alpha}(n; \alpha) +
x\lambda \sum_{i=0}^n \binom{n}{i} (m + r - \alpha)_{i, \alpha}
D^{\lambda, x}_{m, 0}(n - i; \alpha)$. -/
theorem higherDowling_deg_succ_split_higherDowling {A : Type*} [CommRing A]
    (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r (n + 1) =
      r * higherDowling lam x α m (r - α) n +
        x * lam * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : A) * degenerateDescFactorial α (m + r - α) i *
            higherDowling lam x α m 0 (n - i) := by
  rw [higherDowling_deg_succ_split]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [higherDowling_eq_genBell]

/-- Erratum counterexamples for the misprinted degenerate split recurrence under all standing
hypotheses ($\alpha, x, m, r \ge 1$, $\alpha \mid m$, $\alpha \mid r$):
- at $(n, \lambda, x, \alpha, m, r) = (1, 1, 1, 1, 1, 1)$, $D^{1, 1}_{1, 1}(2; 1) = 3$ while
  $(m + r)_{i, \alpha}$ yields $4 \ne 3$;
- at $(n, \lambda, x, \alpha, m, r) = (1, 3, 1, 1, 2, 2)$, $D^{3, 1}_{2, 2}(2; 1) = 26$, whereas
  the printed formula (both $(m + r)_{i, \alpha}$ and omitted $\lambda$ in
  $B_{n-i}(x, \alpha, m, 0)$) yields $23 \ne 26$, $(m + r)_{i, \alpha}$ alone yields $29 \ne 26$,
  and omitting $\lambda$ alone yields $20 \ne 26$. -/
theorem higherDowling_deg_succ_split_erratum_counterexample :
    higherDowling (1 : ℤ) 1 1 1 1 (1 + 1) = 3 ∧
      (1 : ℤ) * higherDowling (1 : ℤ) 1 1 1 (1 - 1) 1 +
          1 * 1 * ∑ i ∈ Finset.range 2,
            ((1 : ℕ).choose i : ℤ) * degenerateDescFactorial (1 : ℤ) (1 + 1) i *
              genBell (1 : ℤ) 1 1 0 (1 - i) = 4 ∧
      ((4 : ℤ) ≠ 3) ∧
      higherDowling (3 : ℤ) 1 1 2 2 (1 + 1) = 26 ∧
      (2 : ℤ) * higherDowling (3 : ℤ) 1 1 2 (2 - 1) 1 +
          1 * 3 * ∑ i ∈ Finset.range 2,
            ((1 : ℕ).choose i : ℤ) * degenerateDescFactorial (1 : ℤ) (2 + 2) i *
              genBell (1 : ℤ) 1 2 0 (1 - i) = 23 ∧
      ((23 : ℤ) ≠ 26) ∧
      (2 : ℤ) * higherDowling (3 : ℤ) 1 1 2 (2 - 1) 1 +
          1 * 3 * ∑ i ∈ Finset.range 2,
            ((1 : ℕ).choose i : ℤ) * degenerateDescFactorial (1 : ℤ) (2 + 2) i *
              genBell ((3 : ℤ) * 1) 1 2 0 (1 - i) = 29 ∧
      ((29 : ℤ) ≠ 26) ∧
      (2 : ℤ) * higherDowling (3 : ℤ) 1 1 2 (2 - 1) 1 +
          1 * 3 * ∑ i ∈ Finset.range 2,
            ((1 : ℕ).choose i : ℤ) * degenerateDescFactorial (1 : ℤ) (2 + 2 - 1) i *
              genBell (1 : ℤ) 1 2 0 (1 - i) = 20 ∧
      ((20 : ℤ) ≠ 26) := by
  have h1 : higherDowling (1 : ℤ) 1 1 1 1 (1 + 1) = 3 := by
    simp only [higherDowling_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero]
    norm_num
  have h2 : higherDowling (3 : ℤ) 1 1 2 2 (1 + 1) = 26 := by
    simp only [higherDowling_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero]
    norm_num
  refine ⟨h1, ?_, by decide, h2, ?_, by decide, ?_, by decide, ?_, by decide⟩ <;>
    · simp only [higherDowling_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.sub_zero, Nat.sub_self, degenerateDescFactorial_zero, degenerateDescFactorial_one,
        genBell_zero, genBell_one]
      norm_num

end SplitRecurrence

/-! ### Binomial expansion in degenerate falling factorials -/

section BinomialExpansion

/-- Additive parameter shift in $r$ for higher-order degenerate $r$-Dowling polynomials over any
commutative ring:
$D^{\lambda, x}_{m, r + s}(n; \alpha) = \sum_{i=0}^n \binom{n}{i}
D^{\lambda, x}_{m, s}(i; \alpha) (r)_{n - i, \alpha}$. -/
theorem higherDowling_deg_add_r {A : Type*} [CommRing A]
    (lam x α m r s : A) (n : ℕ) :
    higherDowling lam x α m (r + s) n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * higherDowling lam x α m s i *
          degenerateDescFactorial α r (n - i) := by
  simp_rw [higherDowling_eq_genBell]
  rw [genBell_add_r, ← Finset.sum_range_reflect
    (fun j ↦ (n.choose j : A) * degenerateDescFactorial α r j * genBell (lam * x) α m s (n - j))
    (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have href : n + 1 - 1 - i = n - i := by omega
  rw [href, Nat.choose_symm hin, Nat.sub_sub_self hin]
  ring

/-- Repaired binomial expansion of higher-order degenerate $r$-Dowling polynomials over any
commutative ring:
$D^{\lambda, x}_{m, r}(n; \alpha) = \sum_{i=0}^n \binom{n}{i} B_i(\lambda x, \alpha, m, 0)
(r)_{n - i, \alpha}$. -/
theorem higherDowling_deg_eq_sum_genBell_zero {A : Type*} [CommRing A]
    (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * genBell (lam * x) α m 0 i *
          degenerateDescFactorial α r (n - i) := by
  have h := higherDowling_deg_add_r lam x α m r 0 n
  rw [add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [higherDowling_eq_genBell]

/-- Erratum counterexample for the misprinted $\lambda^i B_i(x, \alpha, m, 0)$ binomial expansion:
at $(n, \lambda, x, \alpha, m, r) = (2, 2, 1, 1, 2, 2)$ (satisfying $\alpha, x, m, r \ge 1$,
$\alpha \mid m$, and $\alpha \mid r$), $D^{2, 1}_{2, 2}(2; 1) = 16$, whereas
$\sum_{i=0}^n \binom{n}{i} \lambda^i B_i(x, \alpha, m, 0) (r)_{n - i, \alpha}$ evaluates to
$18 \ne 16$. -/
theorem higherDowling_deg_eq_sum_erratum_counterexample :
    higherDowling (2 : ℤ) 1 1 2 2 2 = 16 ∧
      (∑ i ∈ Finset.range 3,
          ((2 : ℕ).choose i : ℤ) * (2 : ℤ) ^ i * genBell (1 : ℤ) 1 2 0 i *
            degenerateDescFactorial (1 : ℤ) 2 (2 - i)) = 18 ∧
      ((18 : ℤ) ≠ 16) := by
  have hlhs : higherDowling (2 : ℤ) 1 1 2 2 2 = 16 := by
    simp only [higherDowling_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero]
    norm_num
  have hrhs :
      (∑ i ∈ Finset.range 3,
          ((2 : ℕ).choose i : ℤ) * (2 : ℤ) ^ i * genBell (1 : ℤ) 1 2 0 i *
            degenerateDescFactorial (1 : ℤ) 2 (2 - i)) = 18 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, genBell_def,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero,
      degenerateDescFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  exact ⟨hlhs, hrhs, by decide⟩

end BinomialExpansion

/-! ### Classical $\alpha \to 0$ limit and concrete non-degenerate joint evaluation witness -/

section LimitAndWitness

/-- Specialization at $\alpha = 0$ recovers the non-degenerate higher-order $r$-Dowling
polynomials $D^{\lambda, x}_{m, r}(n; 0) = \sum_{k=0}^n (\lambda x)^k S(n, k; 0, m, r)$. -/
theorem higherDowling_zero_alpha {A : Type*} [CommRing A] (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ k ∈ Finset.range (n + 1), (lam * x) ^ k * genStirling 0 m r n k :=
  higherDowling_def lam x 0 m r n

private lemma continuous_genStirling_alpha (m r : ℝ) (n k : ℕ) :
    Continuous fun α : ℝ ↦ genStirling α m r n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa using continuous_const
    | succ k => simpa using continuous_const
  | succ n ih =>
    cases k with
    | zero =>
      simp_rw [genStirling_succ_zero]
      exact (continuous_const.sub (continuous_const.mul continuous_id)).mul (ih 0)
    | succ k =>
      simp_rw [genStirling_succ_succ]
      exact (ih k).add
        (((continuous_const.sub (continuous_const.mul continuous_id)).add continuous_const).mul
          (ih (k + 1)))

private lemma continuous_sum_range (f : ℕ → ℝ → ℝ) (hf : ∀ k, Continuous (f k)) (m : ℕ) :
    Continuous fun α : ℝ ↦ ∑ k ∈ Finset.range m, f k α := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf m)

/-- Classical limit $\lim_{\alpha \to 0} D^{\lambda, x}_{m, r}(n; \alpha) =
D^{\lambda, x}_{m, r}(n; 0)$ in $\mathbb{R}$. -/
theorem tendsto_higherDowling_zero_alpha (lam x m r : ℝ) (n : ℕ) :
    Filter.Tendsto (fun α : ℝ ↦ higherDowling lam x α m r n)
      (𝓝 0) (𝓝 (higherDowling lam x 0 m r n)) := by
  have hc : Continuous fun α : ℝ ↦ higherDowling lam x α m r n := by
    simp_rw [higherDowling_def]
    exact continuous_sum_range _
      (fun k ↦ continuous_const.mul (continuous_genStirling_alpha m r n k)) (n + 1)
  exact hc.tendsto 0

/-- Concrete non-degenerate joint satisfiability and evaluation witness at
$(\alpha, m, r, x, \lambda, n) = (2, 4, 4, 2, 3, 2)$ and $z = 1 / 4$: all parameters are $\ge 2$
with $\alpha \mid m$ and $\alpha \mid r$, $|\alpha z| < 1$, $1 + \alpha z > 0$,
$D^{3, 2}_{4, 4}(2; 2) = 104 \ne 124 = D^{3, 2}_{4, 4}(2; 0)$, and the convergent real EGF
evaluates in finite closed form. -/
theorem exists_higherDowling_deg_joint_witness :
    (2 ≤ (2 : ℕ) ∧ (2 : ℕ) ∣ 4 ∧ |(2 : ℝ) * (1 / 4 : ℝ)| < 1 ∧
        0 < 1 + (2 : ℝ) * (1 / 4 : ℝ)) ∧
      higherDowling (3 : ℤ) 2 2 4 4 2 = 104 ∧
      higherDowling (3 : ℤ) 2 0 4 4 2 = 124 ∧
      higherDowling (3 : ℤ) 2 2 4 4 2 ≠ higherDowling (3 : ℤ) 2 0 4 4 2 ∧
      HasSum
        (fun n : ℕ ↦
          higherDowling (3 : ℝ) 2 2 4 4 n * ((1 / 4 : ℝ) ^ n / (n.factorial : ℝ)))
        ((1 + (2 : ℝ) * (1 / 4 : ℝ)) ^ 2 *
          Real.exp ((2 : ℝ) * 3 * (((1 + (2 : ℝ) * (1 / 4 : ℝ)) ^ 2 - 1) / 4))) := by
  have hd2 : higherDowling (3 : ℤ) 2 2 4 4 2 = 104 := by
    simp only [higherDowling_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero]
    norm_num
  have hd0 : higherDowling (3 : ℤ) 2 0 4 4 2 = 124 := by
    simp only [higherDowling_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero]
    norm_num
  have hsum := hasSum_higherDowling_div_factorial_of_dvd (3 : ℝ) (2 : ℝ)
    (α := 2) (m := 4) (r := 4) (by decide) ⟨2, rfl⟩ ⟨2, rfl⟩ (1 / 4 : ℝ)
  refine ⟨⟨le_refl 2, ⟨2, rfl⟩, by norm_num, by norm_num⟩, hd2, hd0, by omega, ?_⟩
  simpa only [Nat.cast_ofNat, show (4 : ℕ) / 2 = 2 by rfl] using hsum

end LimitAndWitness

end Papers.arxiv_2510_20684
