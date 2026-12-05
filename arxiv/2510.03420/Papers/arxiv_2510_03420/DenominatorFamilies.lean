module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang and Matthias Ehrhardt,
"A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications", arXiv:2510.03420 (v1), https://arxiv.org/abs/2510.03420.
Original paper copyright (c) 2025 Manh Tuan Hoang and Matthias Ehrhardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_03420.GeneralizedNSFD

/-!
# Denominator Families, Weight Functions, and Constant-Denominator NSFD Methods

This module formalizes the concrete denominator families, weight functions, and constant-denominator
specializations from Section 3 (Remark 3.3 and `\eqref{eq:P1}`–`\eqref{eq:P2}`) of Manh Tuan Hoang
and Matthias Ehrhardt, *A Generalized Second-Order Positivity-Preserving Numerical Method for
Non-Autonomous Dynamical Systems with Applications* (`arXiv:2510.03420v1`), building on the core
method in `Papers.arxiv_2510_03420.GeneralizedNSFD`:

1. **Exponential denominator family**: `Papers.arxiv_2510_03420.expDenom`, smoothness
   `contDiff_expDenom`, unconditional denominator verification `isDenominatorFun_expDenom`, and
   second derivative `iteratedDeriv_two_expDenom_zero`.
2. **Polynomial denominator family**: `Papers.arxiv_2510_03420.polyDenom`, smoothness
   `contDiff_polyDenom`, denominator verification `isDenominatorFun_polyDenom`, and second
   derivative `iteratedDeriv_two_polyDenom_zero`.
3. **Bounded rational denominator family and cubic specialization**:
   `Papers.arxiv_2510_03420.ratDenom` and `Papers.arxiv_2510_03420.cubicRatDenom`, together with
   smoothness at `h = 0`, second-derivative evaluation, denominator verification, vanishing as
   `h → ∞`, and uniform boundedness on `(0, ∞)`.
4. **Canonical weight families**: linear identity weight `Papers.arxiv_2510_03420.idWeight` and
   bounded exponential weight `Papers.arxiv_2510_03420.expWeight`.
5. **Constant-denominator specializations under linear lower bounds**: step-only exponential
   (`ofLinearLowerBound_expDenom_positivity_and_order_two`), quadratic polynomial
   (`ofLinearLowerBound_polyDenom_positivity_and_order_two`), and cubic bounded rational
   (`ofLinearLowerBound_cubicRatDenom_positivity_and_order_two`) schemes.

## Main declarations

- `Papers.arxiv_2510_03420.expDenom`, `Papers.arxiv_2510_03420.isDenominatorFun_expDenom`,
  `Papers.arxiv_2510_03420.iteratedDeriv_two_expDenom_zero`.
- `Papers.arxiv_2510_03420.polyDenom`, `Papers.arxiv_2510_03420.isDenominatorFun_polyDenom`,
  `Papers.arxiv_2510_03420.iteratedDeriv_two_polyDenom_zero`.
- `Papers.arxiv_2510_03420.ratDenom`, `Papers.arxiv_2510_03420.isDenominatorFun_ratDenom`,
  `Papers.arxiv_2510_03420.iteratedDeriv_two_ratDenom_zero`,
  `Papers.arxiv_2510_03420.tendsto_ratDenom_atTop_zero`,
  `Papers.arxiv_2510_03420.exists_upperBound_ratDenom_on_Ioi`.
- `Papers.arxiv_2510_03420.cubicRatDenom`,
  `Papers.arxiv_2510_03420.isDenominatorFun_cubicRatDenom`,
  `Papers.arxiv_2510_03420.iteratedDeriv_two_cubicRatDenom_zero`,
  `Papers.arxiv_2510_03420.tendsto_cubicRatDenom_atTop_zero`,
  `Papers.arxiv_2510_03420.exists_upperBound_cubicRatDenom_on_Ioi`.
- `Papers.arxiv_2510_03420.idWeight`, `Papers.arxiv_2510_03420.isWeightFun_idWeight`,
  `Papers.arxiv_2510_03420.expWeight`, `Papers.arxiv_2510_03420.isWeightFun_expWeight`.
- `Papers.arxiv_2510_03420.IsOrderTwoConsistentFor`,
  `Papers.arxiv_2510_03420.IsConstDenomOrderTwoScheme`,
  `Papers.arxiv_2510_03420.ofLinearLowerBound_expDenom_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.ofLinearLowerBound_polyDenom_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.ofLinearLowerBound_cubicRatDenom_positivity_and_order_two`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Section 3:
  - `\eqref{eq:14}`, `\eqref{eq:15}`, `\eqref{eq:15a}`, and Section 4 Tables 1–2:
    `expDenom`, `polyDenom`, `ratDenom`, `cubicRatDenom`, `idWeight`, `expWeight`.
  - `\eqref{eq:P1}`–`\eqref{eq:P2}`:
    `ofLinearLowerBound_expDenom_positivity_and_order_two`,
    `ofLinearLowerBound_polyDenom_positivity_and_order_two`,
    `ofLinearLowerBound_cubicRatDenom_positivity_and_order_two`.

## Formalization notes

- In `\eqref{eq:15a}` (`arXiv:2510.03420v1`, p. 8, line 498), the denominator prints exponent $3$
  in $\gamma_4(t, y) \Delta t^3$ alongside the side condition $m > 2$ on line 500; here
  `ratDenom` formalizes the general exponent $m \ge 3$ and `cubicRatDenom` specializes to $m = 3$.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff Topology

namespace Papers.arxiv_2510_03420

section DenominatorAndWeightFamilies

private theorem eventually_differentiableAt_of_contDiffAt_two {ψ : ℝ → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ ψ x := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hψ.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
  exact ((hu_cd.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
    (by norm_num)

private theorem iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply]
  rfl

private theorem deriv_and_iteratedDeriv_two_div_zero {N D : ℝ → ℝ}
    (hN : ContDiffAt ℝ 2 N 0) (hD : ContDiffAt ℝ 2 D 0) (hN0 : N 0 = 0) (hD0 : D 0 = 1) :
    deriv (fun h ↦ N h / D h) 0 = deriv N 0 ∧
      iteratedDeriv 2 (fun h ↦ N h / D h) 0 =
        iteratedDeriv 2 N 0 - 2 * deriv N 0 * deriv D 0 := by
  have hN_d0 : DifferentiableAt ℝ N 0 := hN.differentiableAt (by norm_num)
  have hD_d0 : DifferentiableAt ℝ D 0 := hD.differentiableAt (by norm_num)
  have hN'_d0 : DifferentiableAt ℝ (deriv N) 0 :=
    (hN.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD'_d0 : DifferentiableAt ℝ (deriv D) 0 :=
    (hD.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD_ne : ∀ᶠ x in 𝓝 0, D x ≠ 0 :=
    hD_d0.continuousAt.eventually_ne (hD0.symm ▸ one_ne_zero)
  have hderiv_ev : ∀ᶠ x in 𝓝 0,
      HasDerivAt (fun h ↦ N h / D h) ((deriv N x * D x - N x * deriv D x) / (D x) ^ 2) x := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hN,
      eventually_differentiableAt_of_contDiffAt_two hD, hD_ne] with x hNx hDx hDx_ne
    exact hNx.hasDerivAt.div hDx.hasDerivAt hDx_ne
  refine ⟨by rw [hderiv_ev.self_of_nhds.deriv, hN0, hD0]; ring, ?_⟩
  have hd_eq : deriv (fun h ↦ N h / D h) =ᶠ[𝓝 0]
      fun x ↦ (deriv N x * D x - N x * deriv D x) / (D x) ^ 2 :=
    hderiv_ev.mono fun _ hx ↦ hx.deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, hd_eq.deriv_eq]
  have hnum_d0 : HasDerivAt (fun x ↦ deriv N x * D x - N x * deriv D x) _ 0 :=
    (hN'_d0.hasDerivAt.mul hD_d0.hasDerivAt).sub (hN_d0.hasDerivAt.mul hD'_d0.hasDerivAt)
  have hquot_d0 : HasDerivAt (fun x ↦ (deriv N x * D x - N x * deriv D x) / (D x) ^ 2) _ 0 :=
    hnum_d0.div (hD_d0.hasDerivAt.pow 2) (by rw [hD0]; norm_num)
  rw [hquot_d0.deriv, hN0, hD0, ← iteratedDeriv_two_eq_deriv_deriv]
  ring

/-! ### Exponential Denominator Family -/

/-- Exponential denominator function
`ϕ(h, t, y) = h` when `g(t, y) = 0` and `(exp(2 * g(t, y) * h) - 1) / (2 * g(t, y))` otherwise. -/
noncomputable def expDenom {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if g t y = 0 then h else (Real.exp (2 * g t y * h) - 1) / (2 * g t y)

/-- Defining equality for `Papers.arxiv_2510_03420.expDenom`. -/
theorem expDenom_def {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    expDenom g h t y = if g t y = 0 then h else (Real.exp (2 * g t y * h) - 1) / (2 * g t y) := rfl

@[simp, grind =]
theorem expDenom_of_eq_zero {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hg : g t y = 0) (h : ℝ) :
    expDenom g h t y = h := by simp [expDenom_def, hg]

@[simp, grind =]
theorem expDenom_of_ne_zero {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hg : g t y ≠ 0) (h : ℝ) :
    expDenom g h t y = (Real.exp (2 * g t y * h) - 1) / (2 * g t y) := by simp [expDenom_def, hg]

@[simp, grind =]
theorem expDenom_zero {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : expDenom g 0 t y = 0 := by
  by_cases hg : g t y = 0 <;> simp [hg]

/-- For every `g`, `t`, and `y`, `h ↦ expDenom g h t y` is `ContDiff ℝ k` for every `k : ℕ∞ω`. -/
@[fun_prop]
theorem contDiff_expDenom {k : ℕ∞ω} {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ k (fun h ↦ expDenom g h t y) := by
  by_cases hg : g t y = 0
  · simp_rw [expDenom_of_eq_zero hg]; exact contDiff_id
  · simp_rw [expDenom_of_ne_zero hg, div_eq_mul_inv]; fun_prop

/-- `expDenom g` is a denominator function unconditionally for every `g : ℝ → EuclideanSpace ℝ
(Fin n) → ℝ` (for positive, zero, and negative values of `g t y` alike). -/
theorem isDenominatorFun_expDenom {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDenominatorFun (expDenom g) := by
  rw [isDenominatorFun_iff]
  refine ⟨fun h hh t _ y _ ↦ ?_, fun t _ y _ ↦ ?_⟩
  · rcases lt_trichotomy (g t y) 0 with hneg | hzero | hpos
    · rw [expDenom_of_ne_zero hneg.ne]
      have hden_neg : 2 * g t y < 0 := by linarith
      exact div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hden_neg hh))) hden_neg
    · rw [expDenom_of_eq_zero hzero]; exact hh
    · rw [expDenom_of_ne_zero hpos.ne']
      have hden_pos : 0 < 2 * g t y := by linarith
      exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hden_pos hh))) hden_pos
  · rw [sub_id_isBigO_sq_nhdsWithin_iff (contDiff_expDenom g t y).contDiffAt]
    refine ⟨expDenom_zero g t y, ?_⟩
    by_cases hg : g t y = 0
    · simp_rw [expDenom_of_eq_zero hg]; exact (hasDerivAt_id' (0 : ℝ)).deriv
    · simp_rw [expDenom_of_ne_zero hg]
      have hc_ne : 2 * g t y ≠ 0 := mul_ne_zero two_ne_zero hg
      have hexp : HasDerivAt (fun h ↦ Real.exp (2 * g t y * h) - 1) (2 * g t y) 0 := by
        convert (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * g t y)).exp).sub_const 1 using 1; simp
      have hd : HasDerivAt (fun h ↦ (Real.exp (2 * g t y * h) - 1) / (2 * g t y)) 1 0 := by
        convert hexp.div_const (2 * g t y) using 1
        exact (div_self hc_ne).symm
      exact hd.deriv

/-- The second step-size derivative of `expDenom g` at `h = 0` equals `2 * g t y` for all
`g`, `t`, and `y`. -/
@[simp]
theorem iteratedDeriv_two_expDenom_zero {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    iteratedDeriv 2 (fun h ↦ expDenom g h t y) 0 = 2 * g t y := by
  by_cases hg : g t y = 0
  · simp_rw [expDenom_of_eq_zero hg]
    rw [hg, mul_zero, iteratedDeriv_two_eq_deriv_deriv, deriv_id'', deriv_const]
  · simp_rw [expDenom_of_ne_zero hg]
    have hc_ne : 2 * g t y ≠ 0 := mul_ne_zero two_ne_zero hg
    have hd1 : (deriv fun r ↦ (Real.exp (2 * g t y * r) - 1) / (2 * g t y)) =
        fun h ↦ Real.exp (2 * g t y * h) := by
      ext h
      have hexp : HasDerivAt (fun r ↦ Real.exp (2 * g t y * r) - 1)
          (Real.exp (2 * g t y * h) * (2 * g t y)) h := by
        convert (((hasDerivAt_id' h).const_mul (2 * g t y)).exp).sub_const 1 using 1; ring
      have hdiv := hexp.div_const (2 * g t y)
      rw [mul_div_cancel_right₀ _ hc_ne] at hdiv
      exact hdiv.deriv
    rw [iteratedDeriv_two_eq_deriv_deriv, hd1]
    have hd2 : HasDerivAt (fun h ↦ Real.exp (2 * g t y * h)) (2 * g t y) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * g t y)).exp using 1; simp
    exact hd2.deriv

/-! ### Polynomial Denominator Family -/

/-- Quadratic polynomial denominator function `ϕ(h, t, y) = g(t, y) * h^2 + h`. -/
def polyDenom {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ := g t y * h ^ 2 + h

/-- Defining equality for `Papers.arxiv_2510_03420.polyDenom`. -/
theorem polyDenom_def {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : polyDenom g h t y = g t y * h ^ 2 + h := rfl

@[simp, grind =]
theorem polyDenom_apply {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : polyDenom g h t y = g t y * h ^ 2 + h := rfl

/-- `h ↦ polyDenom g h t y` is `ContDiff ℝ k` for every `k : ℕ∞ω` (including `⊤`). -/
@[fun_prop]
theorem contDiff_polyDenom {k : ℕ∞ω} {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ k (fun h ↦ polyDenom g h t y) := by
  dsimp only [polyDenom]; fun_prop

/-- Whenever `0 ≤ g t y` on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`, `polyDenom g` is a
denominator function. -/
theorem isDenominatorFun_polyDenom {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ g t y) :
    IsDenominatorFun (polyDenom g) := by
  rw [isDenominatorFun_iff]
  refine ⟨fun h hh t ht y hy ↦ ?_, fun t _ y _ ↦ ?_⟩
  · have hg_nonneg : 0 ≤ g t y := hg t ht y hy
    rw [polyDenom_apply]; positivity
  · refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0)).const_mul_left
      (g t y)).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun h ↦ by dsimp only [polyDenom]; ring

/-- The second step-size derivative of `polyDenom g` at `h = 0` equals `2 * g t y` for all
`g`, `t`, and `y`. -/
theorem iteratedDeriv_two_polyDenom_zero {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    iteratedDeriv 2 (fun h ↦ polyDenom g h t y) 0 = 2 * g t y := by
  have hd1 : (deriv fun r ↦ polyDenom g r t y) = fun h ↦ 2 * g t y * h + 1 := by
    ext h
    have hd : HasDerivAt (fun r ↦ g t y * r ^ 2 + r) (2 * g t y * h + 1) h := by
      convert (((hasDerivAt_pow 2 h).const_mul (g t y)).add (hasDerivAt_id' h)) using 1; ring
    exact hd.deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, hd1]
  have hd2 : HasDerivAt (fun h : ℝ ↦ 2 * g t y * h + 1) (2 * g t y) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * g t y)).add_const 1 using 1; ring
  exact hd2.deriv

/-! ### Bounded Rational Denominator Family and Cubic Specialization -/

/-- Bounded rational denominator function
`ϕ(h, t, y) = (γ₁(t, y) * h + γ₂(t, y) * h^2) / (γ₃(t, y) + γ₄(t, y) * h^m)`. -/
noncomputable def ratDenom {n : ℕ} (γ₁ γ₂ γ₃ γ₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (γ₁ t y * h + γ₂ t y * h ^ 2) / (γ₃ t y + γ₄ t y * h ^ m)

/-- Defining equality for `Papers.arxiv_2510_03420.ratDenom`. -/
theorem ratDenom_def {n : ℕ} (γ₁ γ₂ γ₃ γ₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ratDenom γ₁ γ₂ γ₃ γ₄ m h t y = (γ₁ t y * h + γ₂ t y * h ^ 2) / (γ₃ t y + γ₄ t y * h ^ m) := rfl

@[simp, grind =]
theorem ratDenom_apply {n : ℕ} (γ₁ γ₂ γ₃ γ₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ratDenom γ₁ γ₂ γ₃ γ₄ m h t y = (γ₁ t y * h + γ₂ t y * h ^ 2) / (γ₃ t y + γ₄ t y * h ^ m) := rfl

/-- When `1 ≤ m` and `γ₃ t y ≠ 0`, `h ↦ ratDenom γ₁ γ₂ γ₃ γ₄ m h t y` is `ContDiffAt ℝ k` at
`h = 0` for every `k : ℕ∞ω` (including `⊤`). -/
theorem contDiffAt_ratDenom_zero {k : ℕ∞ω} {n : ℕ}
    {γ₁ γ₂ γ₃ γ₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hm : 1 ≤ m) (hγ₃ : γ₃ t y ≠ 0) :
    ContDiffAt ℝ k (fun h ↦ ratDenom γ₁ γ₂ γ₃ γ₄ m h t y) 0 := by
  dsimp only [ratDenom]
  exact ContDiffAt.div (by fun_prop) (by fun_prop)
    (by rw [zero_pow (by omega : m ≠ 0), mul_zero, add_zero]; exact hγ₃)

/-- Second step-size derivative of `ratDenom` at `h = 0`: when `3 ≤ m`, `0 < γ₃ t y`,
`γ₁ t y = γ₃ t y`, and `γ₂ t y / γ₃ t y = g t y`, we have
`iteratedDeriv 2 (fun h ↦ ratDenom γ₁ γ₂ γ₃ γ₄ m h t y) 0 = 2 * g t y`. -/
theorem iteratedDeriv_two_ratDenom_zero {n : ℕ}
    {γ₁ γ₂ γ₃ γ₄ g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hm : 3 ≤ m) (hγ₃ : 0 < γ₃ t y)
    (hγ₁₃ : γ₁ t y = γ₃ t y) (hγ₂₃ : γ₂ t y / γ₃ t y = g t y) :
    iteratedDeriv 2 (fun h ↦ ratDenom γ₁ γ₂ γ₃ γ₄ m h t y) 0 = 2 * g t y := by
  let N : ℝ → ℝ := fun h ↦ h + g t y * h ^ 2
  let D : ℝ → ℝ := fun h ↦ 1 + (γ₄ t y / γ₃ t y) * h ^ m
  have heq : (fun h ↦ ratDenom γ₁ γ₂ γ₃ γ₄ m h t y) = fun h ↦ N h / D h := by
    ext h; dsimp only [ratDenom, N, D]
    rw [← mul_div_mul_left (h + g t y * h ^ 2) _ hγ₃.ne']
    congr 1 <;> symm
    · rw [← hγ₂₃, hγ₁₃]
      calc γ₃ t y * (h + γ₂ t y / γ₃ t y * h ^ 2)
        _ = γ₃ t y * h + γ₃ t y * (γ₂ t y / γ₃ t y) * h ^ 2 := by ring
        _ = γ₃ t y * h + γ₂ t y * h ^ 2 := by rw [mul_div_cancel₀ _ hγ₃.ne']
    · calc γ₃ t y * (1 + (γ₄ t y / γ₃ t y) * h ^ m)
        _ = γ₃ t y + γ₃ t y * (γ₄ t y / γ₃ t y) * h ^ m := by ring
        _ = γ₃ t y + γ₄ t y * h ^ m := by rw [mul_div_cancel₀ _ hγ₃.ne']
  have hN_cd : ContDiffAt ℝ 2 N 0 := by dsimp only [N]; fun_prop
  have hD_cd : ContDiffAt ℝ 2 D 0 := by dsimp only [D]; fun_prop
  have hN0 : N 0 = 0 := by simp [N]
  have hD0 : D 0 = 1 := by simp [D, zero_pow (by omega : m ≠ 0)]
  have hdN0 : deriv N 0 = 1 := by
    have hd : HasDerivAt N 1 0 := by
      dsimp only [N]
      convert (hasDerivAt_id' (0 : ℝ)).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (g t y)) using 1
      ring
    exact hd.deriv
  have hdD0 : deriv D 0 = 0 := by
    have hd : HasDerivAt D 0 0 := by
      dsimp only [D]
      convert (((hasDerivAt_pow m (0 : ℝ)).const_mul (γ₄ t y / γ₃ t y)).const_add 1) using 1
      rw [zero_pow (by omega : m - 1 ≠ 0)]; ring
    exact hd.deriv
  have hN2 : iteratedDeriv 2 N 0 = 2 * g t y := by
    have hpoly : N = fun h ↦ polyDenom g h t y := by ext h; simp [N, polyDenom]; ring
    rw [hpoly, iteratedDeriv_two_polyDenom_zero]
  rw [heq, (deriv_and_iteratedDeriv_two_div_zero hN_cd hD_cd hN0 hD0).2, hN2, hdN0, hdD0]; ring

/-- When `3 ≤ m`, `0 < γ₃ = γ₁`, `0 ≤ γ₂`, and `0 < γ₄` on
`[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`, `ratDenom γ₁ γ₂ γ₃ γ₄ m` is a denominator
function. -/
theorem isDenominatorFun_ratDenom {n : ℕ}
    {γ₁ γ₂ γ₃ γ₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ} (hm : 3 ≤ m)
    (hγ₃ : ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 < γ₃ t y)
    (hγ₁₃ : ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), γ₁ t y = γ₃ t y)
    (hγ₂ : ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ γ₂ t y)
    (hγ₄ : ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 < γ₄ t y) :
    IsDenominatorFun (ratDenom γ₁ γ₂ γ₃ γ₄ m) := by
  rw [isDenominatorFun_iff]
  refine ⟨fun h hh t ht y hy ↦ ?_, fun t ht y hy ↦ ?_⟩
  · have h3 : 0 < γ₃ t y := hγ₃ t ht y hy
    have h1 : 0 < γ₁ t y := (hγ₁₃ t ht y hy).symm ▸ h3
    have h2 : 0 ≤ γ₂ t y := hγ₂ t ht y hy
    have h4 : 0 < γ₄ t y := hγ₄ t ht y hy
    rw [ratDenom_apply]; positivity
  · have h3 : 0 < γ₃ t y := hγ₃ t ht y hy
    rw [sub_id_isBigO_sq_nhdsWithin_iff (contDiffAt_ratDenom_zero (by omega) h3.ne')]
    refine ⟨by simp [ratDenom, zero_pow (by omega : m ≠ 0)], ?_⟩
    let N : ℝ → ℝ := fun h ↦ γ₁ t y * h + γ₂ t y * h ^ 2
    let D : ℝ → ℝ := fun h ↦ γ₃ t y + γ₄ t y * h ^ m
    have hN_d : HasDerivAt N (γ₁ t y) 0 := by
      dsimp only [N]
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul (γ₁ t y)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (γ₂ t y)) using 1; ring
    have hD_d : HasDerivAt D 0 0 := by
      dsimp only [D]
      convert (((hasDerivAt_pow m (0 : ℝ)).const_mul (γ₄ t y)).const_add (γ₃ t y)) using 1
      rw [zero_pow (by omega : m - 1 ≠ 0)]; ring
    have hD0 : D 0 = γ₃ t y := by simp [D, zero_pow (by omega : m ≠ 0)]
    have hD_ne : D 0 ≠ 0 := by rw [hD0]; exact h3.ne'
    have hquot : HasDerivAt (fun h ↦ ratDenom γ₁ γ₂ γ₃ γ₄ m h t y)
        ((γ₁ t y * D 0 - N 0 * 0) / (D 0) ^ 2) 0 := hN_d.div hD_d hD_ne
    rw [hquot.deriv, hD0, show N 0 = 0 by simp [N], hγ₁₃ t ht y hy]
    have hne : γ₃ t y ≠ 0 := h3.ne'
    field_simp [hne]; ring

/-- For `3 ≤ m` and `0 < γ₄ t y`, `ratDenom γ₁ γ₂ γ₃ γ₄ m h t y → 0` as `h → ∞`. -/
theorem tendsto_ratDenom_atTop_zero {n : ℕ}
    {γ₁ γ₂ γ₃ γ₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hm : 3 ≤ m) (hγ₄ : 0 < γ₄ t y) :
    Tendsto (fun h ↦ ratDenom γ₁ γ₂ γ₃ γ₄ m h t y) atTop (𝓝 0) := by
  have hp1 : Tendsto (fun h : ℝ ↦ (h ^ (m - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : m - 1 ≠ 0))
  have hp2 : Tendsto (fun h : ℝ ↦ (h ^ (m - 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : m - 2 ≠ 0))
  have hpm : Tendsto (fun h : ℝ ↦ (h ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : m ≠ 0))
  have hnum : Tendsto (fun h : ℝ ↦ γ₁ t y * (h ^ (m - 1))⁻¹ + γ₂ t y * (h ^ (m - 2))⁻¹)
      atTop (𝓝 0) := by simpa using (hp1.const_mul (γ₁ t y)).add (hp2.const_mul (γ₂ t y))
  have hden : Tendsto (fun h : ℝ ↦ γ₃ t y * (h ^ m)⁻¹ + γ₄ t y) atTop (𝓝 (γ₄ t y)) := by
    simpa using (hpm.const_mul (γ₃ t y)).add_const (γ₄ t y)
  have hquot : Tendsto
      (fun h : ℝ ↦ (γ₁ t y * (h ^ (m - 1))⁻¹ + γ₂ t y * (h ^ (m - 2))⁻¹) /
        (γ₃ t y * (h ^ m)⁻¹ + γ₄ t y)) atTop (𝓝 0) := by
    have hd := hnum.div hden hγ₄.ne'; rw [zero_div] at hd; exact hd
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hhm_ne : h ^ m ≠ 0 := pow_ne_zero m hh.ne'
  rw [← mul_div_mul_right _ _ hhm_ne, ratDenom_apply]
  congr 1
  · have hm1 : (h ^ (m - 1))⁻¹ * h ^ m = h := by
      rw [show h ^ m = h ^ (m - 1) * h by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m - 1) hh.ne'), one_mul]
    have hm2 : (h ^ (m - 2))⁻¹ * h ^ m = h ^ 2 := by
      rw [show h ^ m = h ^ (m - 2) * h ^ 2 by rw [← pow_add, Nat.sub_add_cancel (by omega)],
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m - 2) hh.ne'), one_mul]
    calc (γ₁ t y * (h ^ (m - 1))⁻¹ + γ₂ t y * (h ^ (m - 2))⁻¹) * h ^ m
      _ = γ₁ t y * ((h ^ (m - 1))⁻¹ * h ^ m) + γ₂ t y * ((h ^ (m - 2))⁻¹ * h ^ m) := by ring
      _ = γ₁ t y * h + γ₂ t y * h ^ 2 := by rw [hm1, hm2]
  · calc (γ₃ t y * (h ^ m)⁻¹ + γ₄ t y) * h ^ m
      _ = γ₃ t y * ((h ^ m)⁻¹ * h ^ m) + γ₄ t y * h ^ m := by ring
      _ = γ₃ t y + γ₄ t y * h ^ m := by rw [inv_mul_cancel₀ hhm_ne, mul_one]

/-- Uniform boundedness of `ratDenom γ₁ γ₂ γ₃ γ₄ m` over all positive step sizes `h ∈ (0, ∞)` when
`3 ≤ m`, `0 < γ₃ t y`, and `0 < γ₄ t y`. -/
theorem exists_upperBound_ratDenom_on_Ioi {n : ℕ}
    {γ₁ γ₂ γ₃ γ₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hm : 3 ≤ m) (hγ₃ : 0 < γ₃ t y) (hγ₄ : 0 < γ₄ t y) :
    ∃ M > 0, ∀ h > 0, |ratDenom γ₁ γ₂ γ₃ γ₄ m h t y| ≤ M := by
  let S_num : ℝ := |γ₁ t y| + |γ₂ t y|
  let M : ℝ := max (S_num / γ₃ t y) (S_num / γ₄ t y) + 1
  have hM_pos : 0 < M := lt_of_le_of_lt
    ((div_nonneg (by positivity) hγ₃.le).trans (le_max_left _ _)) (lt_add_one _)
  refine ⟨M, hM_pos, fun h hh ↦ ?_⟩
  rw [ratDenom_apply, abs_div, abs_of_pos (by positivity : 0 < γ₃ t y + γ₄ t y * h ^ m)]
  have habs_num : |γ₁ t y * h + γ₂ t y * h ^ 2| ≤ |γ₁ t y| * h + |γ₂ t y| * h ^ 2 := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (pow_pos hh 2)]
  rcases le_or_gt h 1 with hh_le | hh_gt
  · have hh2_le : h ^ 2 ≤ 1 := by nlinarith
    have hnum_le : |γ₁ t y * h + γ₂ t y * h ^ 2| ≤ S_num :=
      habs_num.trans (by calc |γ₁ t y| * h + |γ₂ t y| * h ^ 2
        _ ≤ |γ₁ t y| * 1 + |γ₂ t y| * 1 := by gcongr
        _ = S_num := by ring)
    exact (div_le_div₀ (by positivity) hnum_le hγ₃
      (le_add_of_nonneg_right (mul_nonneg hγ₄.le (pow_nonneg hh.le m)))).trans
      ((le_max_left _ _).trans (lt_add_one _).le)
  · have hh1_le : h ≤ h ^ m := by
      simpa only [pow_one] using pow_le_pow_right₀ hh_gt.le (by omega : 1 ≤ m)
    have hh2_le : h ^ 2 ≤ h ^ m := pow_le_pow_right₀ hh_gt.le (by omega : 2 ≤ m)
    have hnum_le : |γ₁ t y * h + γ₂ t y * h ^ 2| ≤ S_num * h ^ m :=
      habs_num.trans (by calc |γ₁ t y| * h + |γ₂ t y| * h ^ 2
        _ ≤ |γ₁ t y| * h ^ m + |γ₂ t y| * h ^ m := by gcongr
        _ = S_num * h ^ m := by ring)
    have hhm_pos : 0 < h ^ m := pow_pos hh m
    exact ((div_le_div₀ (by positivity) hnum_le (mul_pos hγ₄ hhm_pos)
      (le_add_of_nonneg_left hγ₃.le)).trans_eq
      (mul_div_mul_right S_num (γ₄ t y) hhm_pos.ne')).trans
      ((le_max_right _ _).trans (lt_add_one _).le)

/-- Canonical cubic bounded rational denominator `ϕ(h, t, y) = (h + g(t, y) * h^2) / (1 + h^3)`. -/
noncomputable def cubicRatDenom {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ := (h + g t y * h ^ 2) / (1 + h ^ 3)

/-- Defining equality for `Papers.arxiv_2510_03420.cubicRatDenom`. -/
theorem cubicRatDenom_def {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicRatDenom g h t y = (h + g t y * h ^ 2) / (1 + h ^ 3) := rfl

@[simp, grind =]
theorem cubicRatDenom_apply {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicRatDenom g h t y = (h + g t y * h ^ 2) / (1 + h ^ 3) := rfl

/-- `cubicRatDenom g` is the `m = 3`, `γ₁ = γ₃ = γ₄ = 1`, `γ₂ = g` specialization of `ratDenom`. -/
theorem cubicRatDenom_eq_ratDenom {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicRatDenom g h t y = ratDenom (fun _ _ ↦ 1) g (fun _ _ ↦ 1) (fun _ _ ↦ 1) 3 h t y := by
  simp [cubicRatDenom, ratDenom]

/-- `h ↦ cubicRatDenom g h t y` is `ContDiffAt ℝ k` at `h = 0` for every `k : ℕ∞ω`. -/
@[fun_prop]
theorem contDiffAt_cubicRatDenom_zero {k : ℕ∞ω} {n : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ k (fun h ↦ cubicRatDenom g h t y) 0 := by
  simp_rw [cubicRatDenom_eq_ratDenom]; exact contDiffAt_ratDenom_zero (by omega) one_ne_zero

/-- Whenever `0 ≤ g t y` on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`, `cubicRatDenom g` is
a denominator function. -/
theorem isDenominatorFun_cubicRatDenom {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ g t y) :
    IsDenominatorFun (cubicRatDenom g) := by
  have heq : cubicRatDenom g = ratDenom (fun _ _ ↦ 1) g (fun _ _ ↦ 1) (fun _ _ ↦ 1) 3 := by
    ext h t y; exact cubicRatDenom_eq_ratDenom g h t y
  rw [heq]
  exact isDenominatorFun_ratDenom (by omega) (fun _ _ _ _ ↦ zero_lt_one) (fun _ _ _ _ ↦ rfl)
    hg (fun _ _ _ _ ↦ zero_lt_one)

/-- The second step-size derivative of `cubicRatDenom g` at `h = 0` equals `2 * g t y`. -/
theorem iteratedDeriv_two_cubicRatDenom_zero {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    iteratedDeriv 2 (fun h ↦ cubicRatDenom g h t y) 0 = 2 * g t y := by
  simp_rw [cubicRatDenom_eq_ratDenom]
  exact iteratedDeriv_two_ratDenom_zero (by omega) zero_lt_one rfl (div_one _)

/-- `cubicRatDenom g h t y → 0` as `h → ∞`. -/
theorem tendsto_cubicRatDenom_atTop_zero {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun h ↦ cubicRatDenom g h t y) atTop (𝓝 0) := by
  simp_rw [cubicRatDenom_eq_ratDenom]; exact tendsto_ratDenom_atTop_zero (by omega) zero_lt_one

/-- `cubicRatDenom g` is uniformly bounded over all positive step sizes `h ∈ (0, ∞)`. -/
theorem exists_upperBound_cubicRatDenom_on_Ioi {n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ M > 0, ∀ h > 0, |cubicRatDenom g h t y| ≤ M := by
  simp_rw [cubicRatDenom_eq_ratDenom]
  exact exists_upperBound_ratDenom_on_Ioi (by omega) zero_lt_one zero_lt_one

/-! ### Canonical Weight Families -/

/-- Canonical linear weight function `φ(h) = h` with unit slope `κ = 1`. -/
def idWeight (h : ℝ) : ℝ := h

/-- Defining equality for `Papers.arxiv_2510_03420.idWeight`. -/
theorem idWeight_def (h : ℝ) : idWeight h = h := rfl

@[simp, grind =]
theorem idWeight_apply (h : ℝ) : idWeight h = h := rfl

/-- `idWeight` is a weight function with slope parameter `1`. -/
theorem isWeightFun_idWeight : IsWeightFun idWeight 1 :=
  ⟨fun _ hh ↦ hh, rfl, hasDerivAt_id' 0, zero_lt_one⟩

/-- `idWeight` is `ContDiff ℝ k` for every `k : ℕ∞ω` (including `⊤`). -/
@[fun_prop]
theorem contDiff_idWeight {k : ℕ∞ω} : ContDiff ℝ k idWeight := contDiff_id

/-- Bounded exponential weight function `φ_τ(h) = 1 - exp(-τ * h)` with slope parameter `κ = τ`. -/
noncomputable def expWeight (τ h : ℝ) : ℝ := 1 - Real.exp (-τ * h)

/-- Defining equality for `Papers.arxiv_2510_03420.expWeight`. -/
theorem expWeight_def (τ h : ℝ) : expWeight τ h = 1 - Real.exp (-τ * h) := rfl

@[simp, grind =]
theorem expWeight_apply (τ h : ℝ) : expWeight τ h = 1 - Real.exp (-τ * h) := rfl

/-- For every `τ > 0`, `expWeight τ` is a weight function with slope parameter `τ`. -/
theorem isWeightFun_expWeight {τ : ℝ} (hτ : 0 < τ) : IsWeightFun (expWeight τ) τ := by
  refine ⟨fun h hh ↦ ?_, by simp [expWeight], ?_, hτ⟩
  · rw [expWeight_apply, sub_pos, Real.exp_lt_one_iff]; nlinarith
  · have hexp : HasDerivAt (fun h ↦ Real.exp (-τ * h)) (-τ) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-τ)).exp using 1; simp
    have hsub : HasDerivAt (fun h ↦ 1 - Real.exp (-τ * h)) τ 0 := by
      convert hexp.const_sub (1 : ℝ) using 1; ring
    exact hsub

/-- `expWeight τ` is `ContDiff ℝ k` for every `k : ℕ∞ω` (including `⊤`). -/
@[fun_prop]
theorem contDiff_expWeight {k : ℕ∞ω} (τ : ℝ) : ContDiff ℝ k (expWeight τ) := by
  unfold expWeight; fun_prop

/-! ### Constant-Denominator Specialization under Linear Lower Bounds -/

@[simp, grind =]
theorem rhs_ofLinearLowerBound_eq_self {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i) :
    (ProductionDestructionSystem.ofLinearLowerBound F α hα hF).rhs = F := by
  ext t y i; rw [ProductionDestructionSystem.rhs_ofLinearLowerBound_eq]

@[simp, grind =]
theorem polyDenom_ofLinearLowerBound_g {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    (i : Fin n) (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    polyDenom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i) h t y =
      α i * h ^ 2 + h := rfl

@[simp, grind =]
theorem expDenom_ofLinearLowerBound_g {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    (i : Fin n) (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    expDenom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i) h t y =
      if α i = 0 then h else (Real.exp (2 * α i * h) - 1) / (2 * α i) := rfl

@[simp, grind =]
theorem cubicRatDenom_ofLinearLowerBound_g {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    (i : Fin n) (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicRatDenom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i) h t y =
      (h + α i * h ^ 2) / (1 + h ^ 3) := rfl

/-- A generalized NSFD scheme `genNSFDStep S ϕ φ A B` is **second-order consistent** for
`y' = F(t, y)` if along every `C^3` trajectory `y` in `interior (ODE.nonnegOrthant (Fin n))`
(with `φ i` `C^2` at `0` and `F` differentiable at `(t, y t)`), the local truncation error is
`O(h^3)` along `𝓝[>] 0`. -/
abbrev IsOrderTwoConsistentFor {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ),
    0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin n)) →
    (∀ i, ContDiffAt ℝ 2 (φ i) 0) → (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
    (∀ᶠ s in 𝓝 t, HasDerivAt y (F s (y s)) s) →
    (∀ i, DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F p.1 p.2 i) (t, y t)) →
    (fun h ↦ ‖genNSFDStep S ϕ φ A B h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)

/-- Joint specification for a constant-denominator generalized NSFD scheme derived from
`ProductionDestructionSystem.ofLinearLowerBound F α hα hF`: time- and state-independence of
`ϕ i := denom (S.g i)`, unconditional positivity preservation, and second-order consistency for
`y' = F(t, y)`. -/
abbrev IsConstDenomOrderTwoScheme {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    (denom : (ℝ → EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : Fin n → ℝ → ℝ) (A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  let S := ProductionDestructionSystem.ofLinearLowerBound F α hα hF
  let ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ denom (S.g i)
  (∀ i h t₁ y₁ t₂ y₂, ϕ i h t₁ y₁ = ϕ i h t₂ y₂) ∧
    IsPositivityPreserving (genNSFDStep S ϕ φ A B) ∧
    IsOrderTwoConsistentFor S ϕ φ A B F

private theorem ofLinearLowerBound_positivity_and_order_two {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ} {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet F i p.1 p.2 / (2 * κ i)))
    (denom : (ℝ → EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hconst : ∀ i h t₁ y₁ t₂ y₂,
      denom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i) h t₁ y₁ =
        denom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i) h t₂ y₂)
    (hϕ : ∀ i, IsDenominatorFun
      (denom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i)))
    (hϕ2 : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      iteratedDeriv 2
        (fun h ↦ denom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i) h t y) 0 =
        2 * (ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i t y)
    (hϕ_cd : ∀ t, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), ∀ i, ContDiffAt ℝ 3
      (fun h ↦ denom ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g i) h t y) 0) :
    IsConstDenomOrderTwoScheme F α hα hF denom φ A B := by
  let S := ProductionDestructionSystem.ofLinearLowerBound F α hα hF
  let ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ denom (S.g i)
  have hrhs : S.rhs = F := rhs_ofLinearLowerBound_eq_self F α hα hF
  have hmain := genNSFD_positivity_and_order_two_consistent
    (S := S) (ϕ := ϕ) (φ := φ) (κ := κ) (A := A) (B := B)
    hϕ hϕ2 hφ (by simpa only [hrhs] using hAB)
  exact ⟨hconst, hmain.1, fun y t ht hyt hφ_cd hy_cd hy_sol hF_diff ↦
    hmain.2 y t ht hyt (hϕ_cd t (y t) hyt) hφ_cd hy_cd
      (by simpa only [hrhs] using hy_sol) (by simpa only [hrhs] using hF_diff)⟩

/-- **Constant-denominator exponential NSFD method under linear lower bounds**: when
`0 ≤ F t y i + α i * y i` (`α i ≥ 0`) on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`, the
exponential denominators associated with `ProductionDestructionSystem.ofLinearLowerBound F α hα hF`
depend only on `h` (requiring no state or time updates across steps) and yield an unconditionally
positivity-preserving, second-order consistent generalized NSFD scheme for `y' = F(t, y)`. -/
theorem ofLinearLowerBound_expDenom_positivity_and_order_two {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ} {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet F i p.1 p.2 / (2 * κ i))) :
    IsConstDenomOrderTwoScheme F α hα hF expDenom φ A B :=
  ofLinearLowerBound_positivity_and_order_two hα hF hφ hAB expDenom
    (fun i h t₁ y₁ t₂ y₂ ↦ by simp) (fun i ↦ isDenominatorFun_expDenom _)
    (fun i t _ y _ ↦ iteratedDeriv_two_expDenom_zero _ t y)
    (fun t y _ i ↦ (contDiff_expDenom _ t y).contDiffAt)

/-- **Constant-denominator polynomial NSFD method under linear lower bounds**: when
`0 ≤ F t y i + α i * y i` (`α i ≥ 0`) on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`, the
polynomial denominators associated with `ProductionDestructionSystem.ofLinearLowerBound F α hα hF`
depend only on `h` and yield an unconditionally positivity-preserving, second-order consistent
generalized NSFD scheme for `y' = F(t, y)`. -/
theorem ofLinearLowerBound_polyDenom_positivity_and_order_two {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ} {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet F i p.1 p.2 / (2 * κ i))) :
    IsConstDenomOrderTwoScheme F α hα hF polyDenom φ A B :=
  ofLinearLowerBound_positivity_and_order_two hα hF hφ hAB polyDenom
    (fun i h t₁ y₁ t₂ y₂ ↦ by simp)
    (fun i ↦ isDenominatorFun_polyDenom
      ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g_nonneg i))
    (fun i t _ y _ ↦ iteratedDeriv_two_polyDenom_zero _ t y)
    (fun t y _ i ↦ (contDiff_polyDenom _ t y).contDiffAt)

/-- **Constant-denominator cubic rational NSFD method under linear lower bounds**: when
`0 ≤ F t y i + α i * y i` (`α i ≥ 0`) on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`, the
cubic bounded rational denominators associated with
`ProductionDestructionSystem.ofLinearLowerBound F α hα hF` depend only on `h` and yield an
unconditionally positivity-preserving, second-order consistent generalized NSFD scheme for
`y' = F(t, y)`. -/
theorem ofLinearLowerBound_cubicRatDenom_positivity_and_order_two {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ F t y i + α i * y i)
    {φ : Fin n → ℝ → ℝ} {κ : Fin n → ℝ} {A B : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain n)
        (fun p ↦ trajectoryJet F i p.1 p.2 / (2 * κ i))) :
    IsConstDenomOrderTwoScheme F α hα hF cubicRatDenom φ A B :=
  ofLinearLowerBound_positivity_and_order_two hα hF hφ hAB cubicRatDenom
    (fun i h t₁ y₁ t₂ y₂ ↦ by simp)
    (fun i ↦ isDenominatorFun_cubicRatDenom
      ((ProductionDestructionSystem.ofLinearLowerBound F α hα hF).g_nonneg i))
    (fun i t _ y _ ↦ iteratedDeriv_two_cubicRatDenom_zero _ t y)
    (fun t y _ i ↦ contDiffAt_cubicRatDenom_zero _ t y)

end DenominatorAndWeightFamilies

end Papers.arxiv_2510_03420
