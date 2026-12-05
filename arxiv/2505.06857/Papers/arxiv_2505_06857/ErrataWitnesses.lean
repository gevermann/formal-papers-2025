module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Sato, Kouichi Takemura,
   "Degenerations of $q$-Heun equation", arXiv:2505.06857v1, https://arxiv.org/abs/2505.06857.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06857.Defs

/-!
# Source Discrepancy Counterexamples (`arXiv:2505.06857v1`)

Compiling counterexamples on genuine carriers satisfying all standing assumptions of Chihiro Sato
and Kouichi Takemura, *Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, 2025-05-11;
`main.tex`), paired with the repaired formulas documented in
`README.md#formalization-notes`.

## Main declarations

* `erratum_eq19_counterexample`: Eq. (1.9) (`main.tex` line 196) index typo in the $z y(z)$
  coefficient.
* `erratum_eq22_gauge_direction_counterexample`: Section 2 (`main.tex` line 281) gauge
  direction between Eqs. (2.2) and (2.3).
* `erratum_murata_a4_gauge_counterexample`: Section 3.1 (`main.tex` line 386) leading factor and
  $d$-sign in the gauge-transformed $q$-P($A_4$) equation.
* `erratum_murata_a5_limit_counterexample`: Section 3.2 (`main.tex` lines 435–441) $\lambda \to 0$
  scaling factor in $\mu$.
* `erratum_kny_e31b_sign_counterexample`: Section 4.3 (`main.tex` line 898) sign on the
  $y(z/q)$ term in the $q$-P($E_3^{(1)}; b$) Lax reduction.

## Source correspondence

* `main.tex` lines 196, 281, 386, 435–441, and 898.
-/

@[expose] public section

namespace Papers.arxiv_2505_06857

open QCalculus

section ErrataCounterexamples

/-- Counterexample to the printed Eq. (1.9) (`main.tex` line 196): for genuine nonzero
parameters satisfying $\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ with $q \neq 1$, a solution
$y$ of $L_1 y(z) = 0$ at $f = \nu_4$ satisfies the repaired equation with
$(\nu_4 \nu_7 - \kappa_1)(\nu_4 \nu_8 - \kappa_1)$ (`isQuadQShiftEqOn_d5LaxEq_nu4_iff`), whereas
the printed numerator $(\nu_3 \nu_7 - \kappa_1)(\nu_4 \nu_7 - \kappa_1)$ fails. -/
theorem erratum_eq19_counterexample :
    ∃ (ν : Fin 8 → ℚ) (κ₁ κ₂ q g z : ℚ) (y : ℚ → ℚ),
      qPD5ParameterConstraint κ₁ κ₂ q ν ∧ (∀ i, ν i ≠ 0) ∧
      κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ g ≠ 0 ∧ z ≠ ν 3 ∧ z ≠ q * ν 3 ∧
      d5LaxOp ν κ₁ κ₂ q (ν 3) g y z = 0 ∧
      (1 / (ν 0 * ν 1) * z ^ 2 +
          -((κ₁ / ν 6 + κ₁ / ν 7) / (ν 0 * ν 1)) * z +
          κ₁ ^ 2 / (ν 0 * ν 1 * ν 6 * ν 7)) * y (q * z) -
        ((1 / ν 0 + 1 / ν 1) * z ^ 2 -
          ((ν 2 * ν 6 - κ₁) * (ν 3 * ν 6 - κ₁) / (ν 0 * ν 1 * ν 3 * ν 6 * ν 7 * g) +
            ν 3 / ν 0 + ν 3 / ν 1 + q * ν 2 * ν 4 / κ₂ + q * ν 2 * ν 5 / κ₂) * z +
          q * ν 2 * ν 3 * (ν 4 + ν 5) / κ₂) * y z +
        (1 * z ^ 2 + -(q * ν 2 + ν 3) * z + q * ν 2 * ν 3) * y (z / q) ≠ 0 := by
  let ν : Fin 8 → ℚ := ![1, 1, 2, 1, 1, 1, 1, 9]
  refine ⟨ν, 3, 1, 1 / 2, 1, 2, fun _ ↦ 1, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num [ν], by norm_num [ν], ?_, ?_⟩
  · norm_num [qPD5ParameterConstraint_def, Fin.prod_univ_eight, ν]
  · intro i; fin_cases i <;> norm_num [ν]
  · norm_num [d5LaxOp_def, ν]
  · norm_num [ν]

/-- Counterexample to the printed gauge direction in Section 2 (`main.tex` line 281): for
$q = 1/2$, $\beta_1 = -3/2$, $\beta_0 = 2$, $\gamma = \tilde{\gamma}_1 = \tilde{\gamma}_2 = 1$,
$g(x) \equiv 1$ solves Eq. (2.3) (`eq:a10c10`) on all of $\mathbb{C}$, yet
$f(x) = (q \tilde{\gamma}_1 x; q)_\infty g(x)$ fails Eq. (2.2) (`eq:a0g20`) at $x = 1/2$, whereas
$g(x) = (q \tilde{\gamma}_1 x; q)_\infty f(x)$ (`isQuadQShiftEqOn_eqA0G20_qPochhammerInf_gauge_iff`)
is the exact equivalence. -/
theorem erratum_eq22_gauge_direction_counterexample :
    let q : ℂ := 1 / 2
    let β₁ : ℂ := -(3 / 2)
    let β₀ : ℂ := 2
    let γ : ℂ := 1
    let γ₁' : ℂ := 1
    let γ₂' : ℂ := 1
    let g : ℂ → ℂ := fun _ ↦ 1
    let f_printed : ℂ → ℂ := fun x ↦ TauCeti.qPochhammerInf (q * γ₁' * x) q * g x
    IsQuadQShiftEqOn 0 (-q * γ₁') 1 0 β₁ β₀ 0 (-γ * γ₂') γ q g Set.univ ∧
      ¬ IsQuadQShiftEqOn 0 0 1 0 β₁ β₀ (γ * γ₁' * γ₂') (-γ * (γ₁' + γ₂')) γ q
        f_printed {1 / 2} := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isQuadQShiftEqOn_iff]
    intro x _
    ring
  · rw [isQuadQShiftEqOn_iff]
    push Not
    refine ⟨1 / 2, Set.mem_singleton _, ?_⟩
    have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    have hp2 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2 : ℂ)) (1 / 2) =
        (1 - 1 / 4) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) (1 / 2) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hq ((1 / 2 : ℂ) * 1 * (1 / 2 : ℂ))
      convert h using 2 <;> norm_num
    have hp1 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * ((1 / 2 : ℂ) / (1 / 2 : ℂ))) (1 / 2) =
        (1 - 1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2 : ℂ)) (1 / 2) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hq
        ((1 / 2 : ℂ) * 1 * ((1 / 2 : ℂ) / (1 / 2 : ℂ)))
      convert h using 2 <;> norm_num
    have hne :
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) (1 / 2) ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero hq fun n hn ↦ ?_
      have hnorm : ‖((1 / 2 : ℂ) * 1 * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) * (1 / 2 : ℂ) ^ n‖ < 1 := by
        have h1 : (1 / 2 : ℂ) * 1 * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (1 / 2 : ℂ) ^ 3 := by norm_num
        rw [h1, ← pow_add, norm_pow]
        exact pow_lt_one₀ (by positivity) hq (by omega)
      rw [hn, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    intro heq
    rw [hp1, hp2] at heq
    have hfac : (5 / 32 : ℂ) *
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) (1 / 2) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hfac with h0 | h0
    · norm_num at h0
    · exact hne h0

/-- Counterexample to the printed Eq. (3.5) (`main.tex` line 386) in Section 3.1 ($q$-P($A_4$)):
when $y_1 \equiv 1$ solves Eq. (3.4) and $u \equiv 1$ satisfies $u(q x) = (x - a_1 t) u(x)$ at
$x = 2$ with $f(z) = y_1(q z) / u(q z) \equiv 1$, the repaired equation with $(x - a_1 t) f(q x)$
and $-d x f(x)$ holds, whereas the printed $(q x - a_1 t) f(q x)$ and $+d x f(x)$ fails. -/
theorem erratum_murata_a4_gauge_counterexample :
    ∃ (q κ₁ κ₂ a₁ a₂ a₃ θ₁ θ₂ t d x : ℚ) (y₁ u : ℚ → ℚ),
      q ≠ 0 ∧ q ≠ 1 ∧ κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧ t ≠ 0 ∧ d ≠ 0 ∧
      θ₁ * θ₂ = -κ₁ * κ₂ * a₁ * a₂ * a₃ ∧
      u (q * x) = (x - a₁ * t) * u x ∧ u (q * x) ≠ 0 ∧ x - a₁ * t ≠ 0 ∧
      y₁ (q * (q * x)) - (q ^ 2 * κ₁ * x ^ 2 - d * x + (θ₁ + θ₂) * t) * y₁ (q * x) +
        κ₁ * κ₂ * (q * x - a₃) * (x - a₁ * t) * (x - a₂ * t) * y₁ x = 0 ∧
      let f := fun z ↦ y₁ (q * z) / u (q * z)
      (x - a₁ * t) * f (q * x) - (q ^ 2 * κ₁ * x ^ 2 - d * x + (θ₁ + θ₂) * t) * f x +
        κ₁ * κ₂ * (q * x - a₃) * (x - a₂ * t) * f (x / q) = 0 ∧
      (q * x - a₁ * t) * f (q * x) - (q ^ 2 * κ₁ * x ^ 2 + d * x + (θ₁ + θ₂) * t) * f x +
        κ₁ * κ₂ * (q * x - a₃) * (x - a₂ * t) * f (x / q) ≠ 0 := by
  refine ⟨1 / 2, 1, 1, 1, 1, 2, 2, -1, 1, 1, 2, fun _ ↦ 1, fun _ ↦ 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · dsimp only; norm_num
  · dsimp only; norm_num

/-- Counterexample to the unnormalized $\lambda \to 0$ ansatz in Section 3.2 ($q$-P($A_5$),
`main.tex` lines 435–441): with $\mu(\lambda) = \frac{a_1 a_2 t}{q \theta_1} + d \lambda$,
the $\lambda \to 0$ limit of the $x y_1(q x)$ coefficient carries $\frac{q^2 \theta_1^2}{a_1 a_2} d$
rather than $q \theta_1 t d$, whereas the normalized ansatz
$\mu(\lambda) = \frac{a_1 a_2 t}{q \theta_1}(1 + d \lambda)$ reproduces Eq. (3.13) identically. -/
theorem erratum_murata_a5_limit_counterexample :
    let q : ℚ := 1 / 2
    let κ₁ : ℚ := 1
    let κ₂ : ℚ := 1
    let a₁ : ℚ := 1
    let a₂ : ℚ := 1
    let θ₁ : ℚ := 1
    let t : ℚ := 1
    let d : ℚ := 1
    let coeff_unnorm : ℚ :=
      -q * ((q * θ₁ ^ 2 / (a₁ * a₂)) * d + θ₁ * (1 / a₁ + 1 / a₂) -
        a₁ * a₂ * κ₁ * κ₂ * t / θ₁)
    let coeff_printed : ℚ :=
      -q * (θ₁ * t * d + θ₁ * (1 / a₁ + 1 / a₂) - a₁ * a₂ * κ₁ * κ₂ * t / θ₁)
    coeff_unnorm ≠ coeff_printed := by
  norm_num

/-- Counterexample to the printed sign on $y(z/q)$ in Section 4.3 ($q$-P($E_3^{(1)}; b$),
`main.tex` line 898): for genuine nonzero parameters satisfying
$\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ with $q \neq 1$, a solution $y \equiv 1$ at
$f = \nu_4$ satisfies the repaired equation with $-q \nu_1 \nu_2 \nu_3 (z - \nu_4) y(z/q)$,
whereas the printed $+q \nu_1 \nu_2 \nu_3 (z - \nu_4) y(z/q)$ fails. -/
theorem erratum_kny_e31b_sign_counterexample :
    ∃ (ν : Fin 8 → ℚ) (κ₁ κ₂ q g z : ℚ) (y : ℚ → ℚ),
      qPD5ParameterConstraint κ₁ κ₂ q ν ∧ (∀ i, ν i ≠ 0) ∧
      κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ g ≠ 0 ∧ z ≠ ν 3 ∧ z ≠ q * ν 3 ∧
      let d := ν 0 * (q * ν 1 * ν 2 * ν 4 + κ₂ * ν 3) / (q * κ₂) +
        (κ₁ - ν 3 * ν 7) / (q * ν 7) * (1 / g)
      (g - ν 4 / κ₂) * (ν 0 * ν 1 * ν 2 * ν 3 / ν 3) * y z +
        (g * ν 0 - 1) * z / (q * g) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (ν 3 - z / q) * (g * y z - y (z / q)) +
        z * (z - κ₁ / ν 7) / (q * (ν 3 - z)) * (y (q * z) - y z / g) = 0 ∧
      z * (z - κ₁ / ν 7) * y (q * z) +
        (-ν 0 * z ^ 2 + q * d * z - q * (ν 0 * ν 1 * ν 2 * ν 3 * ν 4) / κ₂) * y z -
        q * ν 0 * ν 1 * ν 2 * (z - ν 3) * y (z / q) = 0 ∧
      z * (z - κ₁ / ν 7) * y (q * z) +
        (-ν 0 * z ^ 2 + q * d * z - q * (ν 0 * ν 1 * ν 2 * ν 3 * ν 4) / κ₂) * y z +
        q * ν 0 * ν 1 * ν 2 * (z - ν 3) * y (z / q) ≠ 0 := by
  let ν : Fin 8 → ℚ := ![1, 1, 1, 1, 1, 1, 2, 9]
  refine ⟨ν, 3, 1, 1 / 2, 1, 2, fun _ ↦ 1, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num [ν], by norm_num [ν], ?_, ?_, ?_⟩
  · norm_num [qPD5ParameterConstraint_def, Fin.prod_univ_eight, ν]
  · intro i; fin_cases i <;> norm_num [ν]
  · dsimp only; norm_num [ν]
  · dsimp only; norm_num [ν]
  · dsimp only; norm_num [ν]

end ErrataCounterexamples

end Papers.arxiv_2505_06857
