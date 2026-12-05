module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kisun Lee, "A priori bounds for certified
   Krawczyk homotopy tracking", arXiv:2512.01355, https://arxiv.org/abs/2512.01355. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01355.StepsizeBound
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Complexity Analysis and Iteration Count Bound

Formalization of Section 4.1 of `arXiv:2512.01355`:

- **Weighted path length (`weightedPathLength`, line 350)**:
  $$L := \int_0^1 \frac{1}{r(t)} \left( \|JF_t(x(t))^{-1} F^{(1)}(x(t))\| +
    r(t) \sup_{z \in x(t) + r(t)B} \|JF_t(x(t))^{-1} JF^{(1)}(z)\| \right) dt.$$
- **Path velocity identity (`path_velocity_eq`, lines 359–366)**:
  differentiating $F_t(x(t)) = 0$ gives $\dot{x}(t) = -JF_t(x(t))^{-1} F^{(1)}(x(t))$ and
  $\|\dot{x}(t)\| = \|JF_t(x(t))^{-1} F^{(1)}(x(t))\|$.
- **Lemma 3 (`lem_inv_jacobian_mulVec_lower_bound` and `lem_inv_jacobian_lower_bound`, lines
  374–390)**:
  if $y$ is a $\tau$-approximate solution to $F_t = 0$ with preconditioner $Y = JF_{t_0}(y)^{-1}$
  and $x(t) \in y + rB$, then for every $u \in \mathbb{C}^n$,
  $$\|(JF_t(x(t))^{-1} JF_{t_0}(y)) u\| \ge \frac{1}{1 + \tau} \|u\|,
    \qquad \|JF_t(x(t))^{-1} JF_{t_0}(y)\| \ge \frac{1}{1 + \tau}.$$
- **Theorem 4 (`thm_complexity`, `thm_complexity_overshoot`, `thm_complexity_overshoot_add_one`,
  lines 393–454)**:
  iteration count upper bound
  $$P \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L$$
  when $t_P = 1$, and $P - 1 \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L$ (hence
  $P \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L + 1$) when $t_{P-1} < 1 \le t_P$.

## Main declarations

- `Papers.arxiv_2512_01355.weightedPathIntegrand`,
  `Papers.arxiv_2512_01355.weightedPathLength`,
  `Papers.arxiv_2512_01355.path_velocity_eq`,
  `Papers.arxiv_2512_01355.lem_inv_jacobian_mulVec_lower_bound`,
  `Papers.arxiv_2512_01355.lem_inv_jacobian_lower_bound`,
  `Papers.arxiv_2512_01355.step_integrand_ge`,
  `Papers.arxiv_2512_01355.thm_complexity_prefix`,
  `Papers.arxiv_2512_01355.thm_complexity`,
  `Papers.arxiv_2512_01355.thm_complexity_overshoot`,
  `Papers.arxiv_2512_01355.thm_complexity_overshoot_add_one`.

## Source correspondence

From `main.tex` (`arXiv:2512.01355`, Section 4.1):
- Weighted path length $L$ (line 350), path velocity `\label{eq:velocity}` (lines 359–366),
  Lemma 3 / `\label{eq:E-bound}` (lines 374–390), and Theorem 4 / `\label{thm:complexity}` /
  `\label{eq:complextiy_bound}` (lines 393–454).

## Formalization Notes

In `arXiv:2512.01355` (Section 4.1, lines 395–399 and 437–444), Eq. `\eqref{eq:eta}` bounds
$r(t)\sup_{z \in x(t)+r(t)B}\|JF_t(x(t))^{-1} JF_t(z)\|$ rather than
$r(t)\sup_{z \in x(t)+r(t)B}\|JF_t(x(t))^{-1} JF^{(1)}(z)\|$, and line 411 assumes $t_P = 1$
whereas Algorithm 3 terminates at $t_P \ge 1$. Both are documented with counterexamples in
`README.md#formalization-notes` and `Papers/arxiv_2512_01355/Examples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2512_01355

open NumericalAnalysis MeasureTheory intervalIntegral

noncomputable section

/-! ### 1. Weighted Path Length (`L`, line 350) -/

/-- The integrand of the weighted path length $L$ at time $t \in [0, 1]$ (line 350):
$$\frac{1}{r(t)} \left( \|JF_t(x(t))^{-1} F^{(1)}(x(t))\| +
  r(t) \sup_{z \in x(t) + r(t)B} \|JF_t(x(t))^{-1} JF^{(1)}(z)\| \right).$$ -/
def weightedPathIntegrand {n : ℕ}
    (JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (F₁ : (Fin n → ℂ) → (Fin n → ℂ))
    (JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : ℝ → Fin n → ℂ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / r t) *
    (boxNorm ((JF t (x t))⁻¹.mulVec (F₁ (x t))) +
      r t * ⨆ z ∈ closedBox (x t) (r t), matrixBoxNorm ((JF t (x t))⁻¹ * JF₁ z))

/-- Definitional formula for `weightedPathIntegrand`. -/
theorem weightedPathIntegrand_def {n : ℕ}
    (JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (F₁ : (Fin n → ℂ) → (Fin n → ℂ))
    (JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : ℝ → Fin n → ℂ) (r : ℝ → ℝ) (t : ℝ) :
    weightedPathIntegrand JF F₁ JF₁ x r t =
      (1 / r t) *
        (boxNorm ((JF t (x t))⁻¹.mulVec (F₁ (x t))) +
          r t * ⨆ z ∈ closedBox (x t) (r t), matrixBoxNorm ((JF t (x t))⁻¹ * JF₁ z)) := rfl

/-- The *weighted path length* $L$ over $[0, 1]$ (line 350). -/
def weightedPathLength {n : ℕ}
    (JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (F₁ : (Fin n → ℂ) → (Fin n → ℂ))
    (JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : ℝ → Fin n → ℂ) (r : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, weightedPathIntegrand JF F₁ JF₁ x r t

/-- Definitional formula for `weightedPathLength`. -/
theorem weightedPathLength_def {n : ℕ}
    (JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (F₁ : (Fin n → ℂ) → (Fin n → ℂ))
    (JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : ℝ → Fin n → ℂ) (r : ℝ → ℝ) :
    weightedPathLength JF F₁ JF₁ x r =
      ∫ t in (0 : ℝ)..1, weightedPathIntegrand JF F₁ JF₁ x r t := rfl

/-- Nonnegativity of `weightedPathIntegrand` when `0 ≤ r t`. -/
theorem weightedPathIntegrand_nonneg {n : ℕ}
    (JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (F₁ : (Fin n → ℂ) → (Fin n → ℂ))
    (JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : ℝ → Fin n → ℂ) (r : ℝ → ℝ) {t : ℝ} (hr : 0 ≤ r t) :
    0 ≤ weightedPathIntegrand JF F₁ JF₁ x r t := by
  unfold weightedPathIntegrand
  refine mul_nonneg (one_div_nonneg.mpr hr) ?_
  exact aPrioriStepSize_denom_nonneg F₁ JF₁ (x t) hr (JF t (x t))⁻¹

/-! ### 2. Path Velocity Identity (`\label{eq:velocity}`, lines 359–366) -/

/-- **Path velocity identity (`\label{eq:velocity}`, lines 359–366)**:
For an affine linear parameter homotopy $F_t$ with $F_s(x(s)) = 0$ along a differentiable solution
path $x(s)$ with velocity $\dot{x}(t)$ and nonsingular Jacobian $JF_t(x(t))$, differentiating
$F_s(x(s)) = 0$ at $s = t$ yields
$$\dot{x}(t) = -JF_t(x(t))^{-1} F^{(1)}(x(t)), \qquad
  \|\dot{x}(t)\| = \|JF_t(x(t))^{-1} F^{(1)}(x(t))\|.$$ -/
theorem path_velocity_eq {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hAff : IsAffineLinearHomotopy F F₁)
    {x xDot : ℝ → Fin n → ℂ} {t : ℝ}
    (hPath : ∀ s : ℝ, F s (x s) = 0)
    (hxDeriv : HasDerivAt (fun s : ℝ ↦ BoxSpace.ofPi (x s)) (BoxSpace.ofPi (xDot t)) t)
    (hJF_at : HasFDerivAt (fun z : BoxSpace n ↦ BoxSpace.ofPi (F t z.toPi))
      (toBoxCLM (JF t (x t))) (BoxSpace.ofPi (x t)))
    (hF₁_cont : ContinuousAt (fun z : BoxSpace n ↦ BoxSpace.ofPi (F₁ z.toPi))
      (BoxSpace.ofPi (x t)))
    (hJF_unit : IsUnit (JF t (x t)).det) :
    xDot t = -((JF t (x t))⁻¹.mulVec (F₁ (x t))) ∧
      boxNorm (xDot t) = boxNorm ((JF t (x t))⁻¹.mulVec (F₁ (x t))) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ BoxSpace.ofPi (F t (x s)))
      (toBoxCLM (JF t (x t)) (BoxSpace.ofPi (xDot t))) t :=
    hJF_at.comp_hasDerivAt t hxDeriv
  have hF₁_s : ContinuousAt (fun s : ℝ ↦ BoxSpace.ofPi (F₁ (x s))) t :=
    ContinuousAt.comp (g := fun z : BoxSpace n ↦ BoxSpace.ofPi (F₁ z.toPi))
      (f := fun s : ℝ ↦ BoxSpace.ofPi (x s)) hF₁_cont hxDeriv.continuousAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - t) • BoxSpace.ofPi (F₁ (x s)))
      (BoxSpace.ofPi (F₁ (x t))) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have htend : ∀ᶠ s in nhds t, dist (BoxSpace.ofPi (F₁ (x s))) (BoxSpace.ofPi (F₁ (x t))) < c :=
      (Metric.tendsto_nhds.mp hF₁_s) c hc
    filter_upwards [htend] with s hs
    have hdiff : (s - t) • BoxSpace.ofPi (F₁ (x s)) - (t - t) • BoxSpace.ofPi (F₁ (x t)) -
        (s - t) • BoxSpace.ofPi (F₁ (x t)) =
        (s - t) • (BoxSpace.ofPi (F₁ (x s)) - BoxSpace.ofPi (F₁ (x t))) := by
      simp only [sub_self, zero_smul, sub_zero, smul_sub]
    rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, mul_comm c |s - t|]
    exact mul_le_mul_of_nonneg_left hs.le (abs_nonneg (s - t))
  have hsum : HasDerivAt
      (fun s : ℝ ↦ BoxSpace.ofPi (F t (x s)) + (s - t) • BoxSpace.ofPi (F₁ (x s)))
      (toBoxCLM (JF t (x t)) (BoxSpace.ofPi (xDot t)) + BoxSpace.ofPi (F₁ (x t))) t :=
    h1.add h2
  have hfn_eq : (fun s : ℝ ↦ BoxSpace.ofPi (F t (x s)) + (s - t) • BoxSpace.ofPi (F₁ (x s))) =
      fun _ : ℝ ↦ (0 : BoxSpace n) := by
    ext s i
    have hs_add : t + (s - t) = s := add_sub_cancel t s
    change (F t (x s) + (s - t) • F₁ (x s)) i = 0
    rw [← hAff t (s - t) (x s), hs_add, hPath s]
    rfl
  rw [hfn_eq] at hsum
  have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : BoxSpace n)) 0 t := hasDerivAt_const t 0
  have hzero_eq : toBoxCLM (JF t (x t)) (BoxSpace.ofPi (xDot t)) + BoxSpace.ofPi (F₁ (x t)) = 0 :=
    hsum.unique h0
  have hmul : (JF t (x t)).mulVec (xDot t) = -(F₁ (x t)) := by
    ext i
    have hi := congr_arg (fun v : BoxSpace n ↦ v.toPi i) hzero_eq
    change ((JF t (x t)).mulVec (xDot t) + F₁ (x t)) i = 0 at hi
    exact eq_neg_of_add_eq_zero_left hi
  have hxDot : xDot t = -((JF t (x t))⁻¹.mulVec (F₁ (x t))) := by
    calc
      xDot t = ((JF t (x t))⁻¹ * JF t (x t)).mulVec (xDot t) := by
          rw [Matrix.nonsing_inv_mul _ hJF_unit, Matrix.one_mulVec]
      _ = (JF t (x t))⁻¹.mulVec ((JF t (x t)).mulVec (xDot t)) := by
          rw [Matrix.mulVec_mulVec]
      _ = (JF t (x t))⁻¹.mulVec (-(F₁ (x t))) := by rw [hmul]
      _ = -((JF t (x t))⁻¹.mulVec (F₁ (x t))) := Matrix.mulVec_neg _ _
  refine ⟨hxDot, ?_⟩
  rw [hxDot, boxNorm_neg]

/-! ### 3. Lemma 3 (`\label{eq:E-bound}`, lines 374–390) -/

/-- Pointwise vector lower bound in Lemma 3 (`\label{eq:E-bound}`, lines 381–388): for every
$u \in \mathbb{C}^n$,
$$\|(JF_t(x(t))^{-1} JF_{t_0}(y)) u\| \ge \frac{1}{1 + \tau} \|u\|.$$ -/
theorem lem_inv_jacobian_mulVec_lower_bound {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {t₀ t : ℝ} {y x_t : Fin n → ℂ} {r τ : ℝ}
    (hApprox : IsPointwiseApproxSol (F t) (JF t) y r (JF t₀ y)⁻¹ τ)
    (hx_mem : x_t ∈ closedBox y r)
    (hJF₀_unit : IsUnit (JF t₀ y).det)
    (hJFt_unit : IsUnit (JF t x_t).det)
    (u : Fin n → ℂ) :
    1 / (1 + τ) * boxNorm u ≤ boxNorm (((JF t x_t)⁻¹ * JF t₀ y).mulVec u) := by
  have hτ : 0 ≤ τ := hApprox.2.1
  let Y : Matrix (Fin n) (Fin n) ℂ := (JF t₀ y)⁻¹
  let E : Matrix (Fin n) (Fin n) ℂ := 1 - Y * JF t x_t
  have hE_norm : matrixBoxNorm E ≤ τ :=
    matrixBoxNorm_sub_mul_le_of_pointwise hApprox hx_mem
  let A : Matrix (Fin n) (Fin n) ℂ := (JF t x_t)⁻¹ * JF t₀ y
  let v : Fin n → ℂ := A.mulVec u
  have hid_E : (1 - E) * A = 1 := by
    have h1E : 1 - E = Y * JF t x_t := by simp [E]
    rw [h1E]
    calc
      (Y * JF t x_t) * ((JF t x_t)⁻¹ * JF t₀ y)
        = Y * (JF t x_t * (JF t x_t)⁻¹) * JF t₀ y := by simp only [Matrix.mul_assoc]
      _ = Y * 1 * JF t₀ y := by rw [Matrix.mul_nonsing_inv _ hJFt_unit]
      _ = (JF t₀ y)⁻¹ * JF t₀ y := by rw [Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hJF₀_unit
  have hu_eq : u = v - E.mulVec v := by
    calc
      u = ((1 - E) * A).mulVec u := by rw [hid_E, Matrix.one_mulVec]
      _ = (1 - E).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = v - E.mulVec v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hu_le : boxNorm u ≤ (1 + τ) * boxNorm v := by
    calc
      boxNorm u = boxNorm (v - E.mulVec v) := by rw [hu_eq]
      _ ≤ boxNorm v + boxNorm (E.mulVec v) := boxNorm_sub_le _ _
      _ ≤ boxNorm v + matrixBoxNorm E * boxNorm v :=
          add_le_add le_rfl (boxNorm_mulVec_le E v)
      _ ≤ boxNorm v + τ * boxNorm v :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hE_norm (boxNorm_nonneg v))
      _ = (1 + τ) * boxNorm v := by ring
  have h1τ_pos : 0 < 1 + τ := by linarith
  calc
    1 / (1 + τ) * boxNorm u = boxNorm u / (1 + τ) := one_div_mul_eq_div _ _
    _ ≤ ((1 + τ) * boxNorm v) / (1 + τ) := div_le_div_of_nonneg_right hu_le h1τ_pos.le
    _ = boxNorm v := mul_div_cancel_left₀ _ h1τ_pos.ne'

/-- **Lemma 3 (`\label{eq:E-bound}`, lines 374–390)**:
Let $y$ be a $\tau$-approximate solution to $F_t = 0$ with radius $r > 0$ and preconditioner
$Y = JF_{t_0}(y)^{-1}$, and let $x(t) \in y + rB$ be a nonsingular point of $F_t$. Then
$$\|JF_t(x(t))^{-1} JF_{t_0}(y)\| \ge \frac{1}{1 + \tau}.$$ -/
theorem lem_inv_jacobian_lower_bound {n : ℕ} [NeZero n]
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {t₀ t : ℝ} {y x_t : Fin n → ℂ} {r τ : ℝ}
    (hApprox : IsPointwiseApproxSol (F t) (JF t) y r (JF t₀ y)⁻¹ τ)
    (hx_mem : x_t ∈ closedBox y r)
    (hJF₀_unit : IsUnit (JF t₀ y).det)
    (hJFt_unit : IsUnit (JF t x_t).det) :
    1 / (1 + τ) ≤ matrixBoxNorm ((JF t x_t)⁻¹ * JF t₀ y) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let w : Fin n → ℂ := fun i ↦ if i = i₀ then 1 else 0
  have hw_norm : boxNorm w = 1 := by
    refine le_antisymm ?_ ?_
    · rw [boxNorm_le_iff zero_le_one]
      intro i
      simp only [w]
      split_ifs <;> simp [complexBoxNorm_def]
    · have hi₀ : complexBoxNorm (w i₀) ≤ boxNorm w := complexBoxNorm_apply_le_boxNorm w i₀
      simpa only [w, ↓reduceIte, complexBoxNorm_def, Complex.one_re, Complex.one_im,
        abs_one, abs_zero, max_eq_left zero_le_one] using hi₀
  have hvec := lem_inv_jacobian_mulVec_lower_bound hApprox hx_mem hJF₀_unit hJFt_unit w
  rw [hw_norm, mul_one] at hvec
  exact le_trans hvec (le_matrixBoxNorm_of_unit_mulVec hw_norm)

/-! ### 4. Step-Integrand Lower Bound and Theorem 4 -/

/-- Composition of `HasJacobianOn F₁ JF₁ S` with left multiplication by a constant matrix `M`. -/
theorem hasJacobianOn_matrix_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ)
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {S : Set (Fin n → ℂ)}
    (hJF₁ : HasJacobianOn F₁ JF₁ S) :
    HasJacobianOn (fun u ↦ M.mulVec (F₁ u)) (fun z ↦ M * JF₁ z) S := by
  refine ⟨fun z hz ↦ ?_, continuousOn_const.mul hJF₁.2⟩
  have hlin : HasFDerivAt (toBoxCLM M) (toBoxCLM M) (BoxSpace.ofPi (F₁ z)) := by
    rw [hasFDerivAt_iff_isLittleO]
    simp only [toBoxCLM_apply, map_sub, sub_self, Asymptotics.isLittleO_zero]
  have hcomp := hlin.comp_hasFDerivWithinAt (BoxSpace.ofPi z) (hJF₁.1 z hz)
  have hfun : ((toBoxCLM M) ∘ fun u : BoxSpace n ↦ BoxSpace.ofPi (F₁ u.toPi)) =
      (fun u : BoxSpace n ↦ BoxSpace.ofPi (M.mulVec (F₁ u.toPi))) := rfl
  have hder : (toBoxCLM M).comp (toBoxCLM (JF₁ z)) = toBoxCLM (M * JF₁ z) :=
    (toBoxCLM_mul M (JF₁ z)).symm
  rw [hfun, hder] at hcomp
  exact hcomp

/-- Combined lower bound (lines 422–436): at any $t \in [t_i, t_{i+1}]$, if $y_i \in x(t) + r(t)B$
and $x(t) \in y_i + r_i B$, then
$$\|JF_t(x(t))^{-1} F^{(1)}(x(t))\| + r(t) \sup_{z \in x(t) + r(t)B} \|JF_t(x(t))^{-1} JF^{(1)}(z)\|
  \ge \frac{1}{1 + \tau} \|JF_{t_i}(y_i)^{-1} F^{(1)}(y_i)\|.$$ -/
theorem step_integrand_ge {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {t_i t : ℝ} {y_i x_t : Fin n → ℂ} {r_i r_t τ : ℝ}
    (hr_t : 0 < r_t)
    (hApprox_t : IsPointwiseApproxSol (F t) (JF t) y_i r_i (JF t_i y_i)⁻¹ τ)
    (hy_mem : y_i ∈ closedBox x_t r_t)
    (hx_mem : x_t ∈ closedBox y_i r_i)
    (hJF₁ : HasJacobianOn F₁ JF₁ (closedBox x_t r_t))
    (hJF₀_unit : IsUnit (JF t_i y_i).det)
    (hJFt_unit : IsUnit (JF t x_t).det) :
    1 / (1 + τ) * boxNorm ((JF t_i y_i)⁻¹.mulVec (F₁ y_i)) ≤
      boxNorm ((JF t x_t)⁻¹.mulVec (F₁ x_t)) +
        r_t * ⨆ z ∈ closedBox x_t r_t, matrixBoxNorm ((JF t x_t)⁻¹ * JF₁ z) := by
  let M : Matrix (Fin n) (Fin n) ℂ := (JF t x_t)⁻¹
  have hbdd : BddAbove ((fun z ↦ matrixBoxNorm (M * JF₁ z)) '' closedBox x_t r_t) :=
    bddAbove_matrixBoxNorm_mul_on_closedBox M x_t r_t hJF₁.2
  have hM_jac : HasJacobianOn (fun u ↦ M.mulVec (F₁ u)) (fun z ↦ M * JF₁ z) (closedBox x_t r_t) :=
    hasJacobianOn_matrix_mulVec M hJF₁
  have hx_self : x_t ∈ closedBox x_t r_t := self_mem_closedBox x_t hr_t.le
  have hmvt : boxNorm (M.mulVec (F₁ y_i) - M.mulVec (F₁ x_t)) ≤
      (⨆ z ∈ closedBox x_t r_t, matrixBoxNorm (M * JF₁ z)) * boxNorm (y_i - x_t) := by
    refine boxNorm_sub_le_of_hasJacobianOn (closedBox_convex x_t r_t) hM_jac
      (fun z hz ↦ matrixBoxNorm_mul_le_iSup M x_t r_t hbdd hz) hy_mem hx_self
  have hyx_norm : boxNorm (y_i - x_t) ≤ r_t := (mem_closedBox_iff x_t y_i r_t).mp hy_mem
  have hsup_nonneg : 0 ≤ ⨆ z ∈ closedBox x_t r_t, matrixBoxNorm (M * JF₁ z) :=
    Real.iSup_nonneg fun z ↦ Real.iSup_nonneg fun _ ↦ matrixBoxNorm_nonneg _
  have hmvt' : boxNorm (M.mulVec (F₁ y_i) - M.mulVec (F₁ x_t)) ≤
      r_t * ⨆ z ∈ closedBox x_t r_t, matrixBoxNorm (M * JF₁ z) := by
    calc
      boxNorm (M.mulVec (F₁ y_i) - M.mulVec (F₁ x_t))
        ≤ (⨆ z ∈ closedBox x_t r_t, matrixBoxNorm (M * JF₁ z)) * boxNorm (y_i - x_t) := hmvt
      _ ≤ (⨆ z ∈ closedBox x_t r_t, matrixBoxNorm (M * JF₁ z)) * r_t :=
          mul_le_mul_of_nonneg_left hyx_norm hsup_nonneg
      _ = r_t * ⨆ z ∈ closedBox x_t r_t, matrixBoxNorm (M * JF₁ z) := mul_comm _ _
  have hstep_bound : boxNorm (M.mulVec (F₁ y_i)) ≤
      boxNorm (M.mulVec (F₁ x_t)) +
        r_t * ⨆ z ∈ closedBox x_t r_t, matrixBoxNorm (M * JF₁ z) := by
    have htri : boxNorm (M.mulVec (F₁ y_i)) ≤
        boxNorm (M.mulVec (F₁ x_t)) + boxNorm (M.mulVec (F₁ y_i) - M.mulVec (F₁ x_t)) := by
      have hid : M.mulVec (F₁ y_i) =
          M.mulVec (F₁ x_t) + (M.mulVec (F₁ y_i) - M.mulVec (F₁ x_t)) := by abel
      conv_lhs => rw [hid]
      exact boxNorm_add_le _ _
    exact le_trans htri (add_le_add le_rfl hmvt')
  have hE_mul : 1 / (1 + τ) * boxNorm ((JF t_i y_i)⁻¹.mulVec (F₁ y_i)) ≤
      boxNorm (M.mulVec (F₁ y_i)) := by
    have hvec : (M * JF t_i y_i).mulVec ((JF t_i y_i)⁻¹.mulVec (F₁ y_i)) = M.mulVec (F₁ y_i) := by
      rw [← Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJF₀_unit, Matrix.one_mulVec]
    have hlow := lem_inv_jacobian_mulVec_lower_bound hApprox_t hx_mem hJF₀_unit hJFt_unit
      ((JF t_i y_i)⁻¹.mulVec (F₁ y_i))
    rwa [hvec] at hlow
  exact le_trans hE_mul hstep_bound

/-- Lower bound on the discrete step contribution $\Delta t_i \|Y_i F^{(1)}(y_i)\|$ (line 447):
if $\Delta t_i = \mathrm{aPrioriStepSize}(F^{(1)}, JF^{(1)}, y_i, r_i, Y_i, \rho, \tau) > 0$ and
$r_i \sup_{z \in y_i + r_i B} \|Y_i JF^{(1)}(z)\| \le \eta \|Y_i F^{(1)}(y_i)\|$, then
$$\frac{(\tau - \rho) r_i}{1 + \eta} \le \Delta t_i \|Y_i F^{(1)}(y_i)\|.$$ -/
theorem step_velocity_product_ge {n : ℕ}
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {y_i : Fin n → ℂ} {r_i ρ τ η : ℝ}
    {Y_i : Matrix (Fin n) (Fin n) ℂ}
    (hr_i : 0 < r_i) (hρτ : ρ ≤ τ) (hη : 0 < η)
    (hdt_pos : 0 < aPrioriStepSize F₁ JF₁ y_i r_i Y_i ρ τ)
    (hreg : r_i * (⨆ z ∈ closedBox y_i r_i, matrixBoxNorm (Y_i * JF₁ z)) ≤
      η * boxNorm (Y_i.mulVec (F₁ y_i))) :
    (τ - ρ) * r_i / (1 + η) ≤
      aPrioriStepSize F₁ JF₁ y_i r_i Y_i ρ τ * boxNorm (Y_i.mulVec (F₁ y_i)) := by
  let v : ℝ := boxNorm (Y_i.mulVec (F₁ y_i))
  let s : ℝ := r_i * ⨆ z ∈ closedBox y_i r_i, matrixBoxNorm (Y_i * JF₁ z)
  have hv0 : 0 ≤ v := boxNorm_nonneg _
  have hsup0 : 0 ≤ ⨆ z ∈ closedBox y_i r_i, matrixBoxNorm (Y_i * JF₁ z) :=
    Real.iSup_nonneg fun z ↦ Real.iSup_nonneg fun _ ↦ matrixBoxNorm_nonneg _
  have hs0 : 0 ≤ s := mul_nonneg hr_i.le hsup0
  have hnum0 : 0 ≤ (τ - ρ) * r_i := mul_nonneg (sub_nonneg.mpr hρτ) hr_i.le
  have h1η : 0 < 1 + η := by linarith
  have hD_pos : 0 < v + s := by
    by_contra hnot
    have hD_eq : v + s = 0 := le_antisymm (not_lt.mp hnot) (add_nonneg hv0 hs0)
    have hdt0 : aPrioriStepSize F₁ JF₁ y_i r_i Y_i ρ τ = 0 := by
      rw [aPrioriStepSize_def]
      change ((τ - ρ) * r_i) / (v + s) = 0
      rw [hD_eq, div_zero]
    exact hdt_pos.ne' hdt0
  have hD_le : v + s ≤ (1 + η) * v := by linarith
  calc
    (τ - ρ) * r_i / (1 + η)
      = ((τ - ρ) * r_i / ((1 + η) * v)) * v := by
          have hv_pos : 0 < v := by nlinarith
          field_simp [h1η.ne', hv_pos.ne']
    _ ≤ ((τ - ρ) * r_i / (v + s)) * v := by
          refine mul_le_mul_of_nonneg_right ?_ hv0
          exact div_le_div_of_nonneg_left hnum0 hD_pos hD_le
    _ = aPrioriStepSize F₁ JF₁ y_i r_i Y_i ρ τ * v := rfl

/-- Prefix iteration-count bound for any prefix of $K \le P$ complete steps $[t_i, t_{i+1}]$
contained in $[0, 1]$ ($t_K \le 1$). -/
theorem thm_complexity_prefix {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {ρ τ η r_min : ℝ} {P K : ℕ}
    (hAff : IsAffineLinearHomotopy F F₁)
    (hJF_lin : ∀ t s : ℝ, JF (t + s) = fun z ↦ JF t z + s • JF₁ z)
    (tr : AprioriTrackTrace F JF F₁ JF₁ ρ τ P)
    (hKP : K ≤ P) (htK_le_one : tr.t K ≤ 1)
    (hρ : 0 ≤ ρ) (hρτ : ρ < τ) (hη : 0 < η)
    (hr_min_pos : 0 < r_min) (hr_min_le : ∀ i < P, r_min ≤ tr.r i)
    {x : ℝ → Fin n → ℂ} {r : ℝ → ℝ}
    (hr_path : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r t ∧ r t ≤ 1)
    (hJFt_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (JF t (x t)).det)
    (hJF_step_unit : ∀ i < P, IsUnit (JF (tr.t i) (tr.y i)).det)
    (hJF₁_step : ∀ i < K, HasJacobianOn F₁ JF₁ (closedBox (tr.y i) (tr.r i)))
    (hCov : ∀ i < K, ∀ t ∈ Set.Icc (tr.t i) (tr.t (i + 1)),
      tr.y i ∈ closedBox (x t) (r t) ∧ x t ∈ closedBox (tr.y i) (tr.r i) ∧
        HasJacobianOn F₁ JF₁ (closedBox (x t) (r t)))
    (hReg : ∀ i < K,
      tr.r i * (⨆ z ∈ closedBox (tr.y i) (tr.r i),
        matrixBoxNorm ((JF (tr.t i) (tr.y i))⁻¹ * JF₁ z)) ≤
        η * boxNorm ((JF (tr.t i) (tr.y i))⁻¹.mulVec (F₁ (tr.y i))))
    (hInt : IntervalIntegrable (weightedPathIntegrand JF F₁ JF₁ x r) volume 0 1) :
    (K : ℝ) ≤ ((1 + τ) * (1 + η)) / ((τ - ρ) * r_min) *
      weightedPathLength JF F₁ JF₁ x r := by
  have _ := hρ
  have ht_nonneg : ∀ k ≤ P, 0 ≤ tr.t k := by
    intro k hk
    induction k with
    | zero => rw [tr.t_zero]
    | succ k ih =>
        have hkP : k < P := Nat.lt_of_succ_le hk
        exact le_trans (ih hkP.le) (tr.t_strictMono k hkP).le
  have ht_mono : MonotoneOn tr.t (Set.Iic P) := by
    intro a _ b hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
        have had_le : a + d ≤ P := Nat.le_of_succ_le (by simpa [Nat.add_assoc] using hb)
        have had : a + d < P := Nat.lt_of_succ_le (by simpa [Nat.add_assoc] using hb)
        exact le_trans (ih had_le (Nat.le_add_right a d))
          (tr.t_strictMono (a + d) had).le
  have hStepInt : ∀ i < K,
      ((τ - ρ) * r_min) / ((1 + τ) * (1 + η)) ≤
        ∫ t in (tr.t i)..(tr.t (i + 1)), weightedPathIntegrand JF F₁ JF₁ x r t := by
    intro i hiK
    have hiP : i < P := lt_of_lt_of_le hiK hKP
    have hti0 : 0 ≤ tr.t i := ht_nonneg i hiP.le
    have hti1_le_K : tr.t (i + 1) ≤ tr.t K :=
      ht_mono (Nat.succ_le_of_lt hiP) hKP (Nat.succ_le_of_lt hiK)
    have hti1_le_one : tr.t (i + 1) ≤ 1 := le_trans hti1_le_K htK_le_one
    have hti_le_ti1 : tr.t i ≤ tr.t (i + 1) := (tr.t_strictMono i hiP).le
    have hdt_pos : 0 < tr.t (i + 1) - tr.t i := sub_pos.mpr (tr.t_strictMono i hiP)
    have hdt_eq : tr.t (i + 1) - tr.t i =
        aPrioriStepSize F₁ JF₁ (tr.y i) (tr.r i) (JF (tr.t i) (tr.y i))⁻¹ ρ τ :=
      tr.step_eq i hiP
    have hApprox_all := (thm_stepsize_bound hAff
      ⟨hti0, (tr.t_lt_one i hiP).le⟩ hdt_pos.le hρτ.le
      (tr.approx_step i hiP) (hJF₁_step i hiK) hdt_eq.le).2
    let c_i : ℝ := (1 / (1 + τ)) * boxNorm ((JF (tr.t i) (tr.y i))⁻¹.mulVec (F₁ (tr.y i)))
    have hc_nonneg : 0 ≤ c_i :=
      mul_nonneg (one_div_nonneg.mpr (by linarith)) (boxNorm_nonneg _)
    have hpt : ∀ t ∈ Set.Icc (tr.t i) (tr.t (i + 1)),
        c_i ≤ weightedPathIntegrand JF F₁ JF₁ x r t := by
      intro t ht
      have ht_sub : t ∈ Set.Icc (tr.t i) (tr.t i + (tr.t (i + 1) - tr.t i)) := by
        simpa only [add_sub_cancel] using ht
      have hApprox_t_raw := hApprox_all t ht_sub
      have hJF_t_eq : (fun z ↦ JF (tr.t i) z + (t - tr.t i) • JF₁ z) = JF t := by
        rw [← hJF_lin (tr.t i) (t - tr.t i), add_sub_cancel]
      have hApprox_t : IsPointwiseApproxSol (F t) (JF t) (tr.y i) (tr.r i)
          (JF (tr.t i) (tr.y i))⁻¹ τ := by
        rwa [hJF_t_eq] at hApprox_t_raw
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hti0 ht.1, le_trans ht.2 hti1_le_one⟩
      obtain ⟨hr_pos, hr_le_one⟩ := hr_path t ht01
      obtain ⟨hy_mem, hx_mem, hJF₁_xt⟩ := hCov i hiK t ht
      have h1_div : 1 ≤ 1 / r t := one_le_one_div hr_pos hr_le_one
      have hge := step_integrand_ge hr_pos hApprox_t hy_mem hx_mem hJF₁_xt
        (hJF_step_unit i hiP) (hJFt_unit t ht01)
      unfold weightedPathIntegrand
      calc
        c_i = 1 * c_i := (one_mul c_i).symm
        _ ≤ (1 / r t) *
              (boxNorm ((JF t (x t))⁻¹.mulVec (F₁ (x t))) +
                r t * ⨆ z ∈ closedBox (x t) (r t), matrixBoxNorm ((JF t (x t))⁻¹ * JF₁ z)) :=
            mul_le_mul h1_div hge hc_nonneg (one_div_nonneg.mpr hr_pos.le)
    have hsub_int : IntervalIntegrable (weightedPathIntegrand JF F₁ JF₁ x r) volume
        (tr.t i) (tr.t (i + 1)) := by
      refine hInt.mono_set ?_
      rw [Set.uIcc_of_le hti_le_ti1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hti0 hti1_le_one
    have hint_ge : c_i * (tr.t (i + 1) - tr.t i) ≤
        ∫ t in (tr.t i)..(tr.t (i + 1)), weightedPathIntegrand JF F₁ JF₁ x r t := by
      have hconst : (∫ _ in (tr.t i)..(tr.t (i + 1)), c_i) = c_i * (tr.t (i + 1) - tr.t i) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact integral_mono_on hti_le_ti1 intervalIntegrable_const hsub_int hpt
    have hdt_apriori_pos :
        0 < aPrioriStepSize F₁ JF₁ (tr.y i) (tr.r i) (JF (tr.t i) (tr.y i))⁻¹ ρ τ := by
      rwa [← hdt_eq]
    have hvel := step_velocity_product_ge (tr.r_pos i hiP) hρτ.le hη hdt_apriori_pos (hReg i hiK)
    rw [← hdt_eq] at hvel
    have hr_bound : ((τ - ρ) * r_min) / ((1 + τ) * (1 + η)) ≤ c_i * (tr.t (i + 1) - tr.t i) := by
      have h1τ_pos : 0 < 1 + τ := by linarith
      calc
        ((τ - ρ) * r_min) / ((1 + τ) * (1 + η))
          ≤ ((τ - ρ) * tr.r i) / ((1 + τ) * (1 + η)) := by
              gcongr
              exact hr_min_le i hiP
        _ = (1 / (1 + τ)) * (((τ - ρ) * tr.r i) / (1 + η)) := by
              rw [one_div, inv_mul_eq_div, div_div, mul_comm (1 + τ) (1 + η)]
        _ ≤ (1 / (1 + τ)) *
              ((tr.t (i + 1) - tr.t i) *
                boxNorm ((JF (tr.t i) (tr.y i))⁻¹.mulVec (F₁ (tr.y i)))) :=
              mul_le_mul_of_nonneg_left hvel (one_div_nonneg.mpr h1τ_pos.le)
        _ = c_i * (tr.t (i + 1) - tr.t i) := by
              dsimp only [c_i]
              ring
    exact le_trans hr_bound hint_ge
  have hsum_int :
      (∑ i ∈ Finset.range K, ∫ t in (tr.t i)..(tr.t (i + 1)),
        weightedPathIntegrand JF F₁ JF₁ x r t) =
      ∫ t in (0 : ℝ)..(tr.t K), weightedPathIntegrand JF F₁ JF₁ x r t := by
    have hadj := sum_integral_adjacent_intervals
      (f := weightedPathIntegrand JF F₁ JF₁ x r) (μ := volume) (a := tr.t) (n := K)
      (fun i hi ↦ by
        have hiP : i < P := lt_of_lt_of_le hi hKP
        have hti0 : 0 ≤ tr.t i := ht_nonneg i hiP.le
        have hti1_le_one : tr.t (i + 1) ≤ 1 :=
          le_trans (ht_mono (Nat.succ_le_of_lt hiP) hKP (Nat.succ_le_of_lt hi)) htK_le_one
        refine hInt.mono_set ?_
        rw [Set.uIcc_of_le (tr.t_strictMono i hiP).le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hti0 hti1_le_one)
    rwa [tr.t_zero] at hadj
  have hint_le_L :
      (∫ t in (0 : ℝ)..(tr.t K), weightedPathIntegrand JF F₁ JF₁ x r t) ≤
        weightedPathLength JF F₁ JF₁ x r := by
    have htK0 : 0 ≤ tr.t K := ht_nonneg K hKP
    exact integral_mono_interval (le_refl 0) htK0 htK_le_one
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        weightedPathIntegrand_nonneg JF F₁ JF₁ x r (hr_path t ⟨ht.1.le, ht.2⟩).1.le)
      hInt
  have hK_mul : (K : ℝ) * (((τ - ρ) * r_min) / ((1 + τ) * (1 + η))) ≤
      weightedPathLength JF F₁ JF₁ x r := by
    calc
      (K : ℝ) * (((τ - ρ) * r_min) / ((1 + τ) * (1 + η)))
        = ∑ _ ∈ Finset.range K, (((τ - ρ) * r_min) / ((1 + τ) * (1 + η))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range K, ∫ t in (tr.t i)..(tr.t (i + 1)),
            weightedPathIntegrand JF F₁ JF₁ x r t :=
            Finset.sum_le_sum fun i hi ↦ hStepInt i (Finset.mem_range.mp hi)
      _ = ∫ t in (0 : ℝ)..(tr.t K), weightedPathIntegrand JF F₁ JF₁ x r t := hsum_int
      _ ≤ weightedPathLength JF F₁ JF₁ x r := hint_le_L
  have hnum_pos : 0 < (τ - ρ) * r_min := mul_pos (sub_pos.mpr hρτ) hr_min_pos
  have hden_pos : 0 < (1 + τ) * (1 + η) := mul_pos (by linarith) (by linarith)
  calc
    (K : ℝ) = ((1 + τ) * (1 + η)) / ((τ - ρ) * r_min) *
          ((K : ℝ) * (((τ - ρ) * r_min) / ((1 + τ) * (1 + η)))) := by
          field_simp [hnum_pos.ne', hden_pos.ne']
          rw [mul_div_cancel_right₀ (K : ℝ) (by linarith : 1 + τ ≠ 0)]
    _ ≤ ((1 + τ) * (1 + η)) / ((τ - ρ) * r_min) * weightedPathLength JF F₁ JF₁ x r :=
          mul_le_mul_of_nonneg_left hK_mul (div_nonneg hden_pos.le hnum_pos.le)

/-- **Theorem 4 (`\label{thm:complexity}`, lines 393–454, exact
endpoint $t_P = 1$)**:
When $t_P = 1$ (as in line 411 of `arXiv:2512.01355`) and the parameter-linear regularity bound
$$r_i \sup_{z \in y_i + r_i B} \|JF_{t_i}(y_i)^{-1} JF^{(1)}(z)\| \le
  \eta \|JF_{t_i}(y_i)^{-1} F^{(1)}(y_i)\|$$
holds at each step $i < P$, the total number of tracking steps $P$ satisfies
$$P \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L.$$ -/
theorem thm_complexity {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {ρ τ η r_min : ℝ} {P : ℕ}
    (hAff : IsAffineLinearHomotopy F F₁)
    (hJF_lin : ∀ t s : ℝ, JF (t + s) = fun z ↦ JF t z + s • JF₁ z)
    (tr : AprioriTrackTrace F JF F₁ JF₁ ρ τ P)
    (htP_eq_one : tr.t P = 1)
    (hρ : 0 ≤ ρ) (hρτ : ρ < τ) (hη : 0 < η)
    (hr_min_pos : 0 < r_min) (hr_min_le : ∀ i < P, r_min ≤ tr.r i)
    {x : ℝ → Fin n → ℂ} {r : ℝ → ℝ}
    (hr_path : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r t ∧ r t ≤ 1)
    (hJFt_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (JF t (x t)).det)
    (hJF_step_unit : ∀ i < P, IsUnit (JF (tr.t i) (tr.y i)).det)
    (hJF₁_step : ∀ i < P, HasJacobianOn F₁ JF₁ (closedBox (tr.y i) (tr.r i)))
    (hCov : ∀ i < P, ∀ t ∈ Set.Icc (tr.t i) (tr.t (i + 1)),
      tr.y i ∈ closedBox (x t) (r t) ∧ x t ∈ closedBox (tr.y i) (tr.r i) ∧
        HasJacobianOn F₁ JF₁ (closedBox (x t) (r t)))
    (hReg : ∀ i < P,
      tr.r i * (⨆ z ∈ closedBox (tr.y i) (tr.r i),
        matrixBoxNorm ((JF (tr.t i) (tr.y i))⁻¹ * JF₁ z)) ≤
        η * boxNorm ((JF (tr.t i) (tr.y i))⁻¹.mulVec (F₁ (tr.y i))))
    (hInt : IntervalIntegrable (weightedPathIntegrand JF F₁ JF₁ x r) volume 0 1) :
    (P : ℝ) ≤ ((1 + τ) * (1 + η)) / ((τ - ρ) * r_min) *
      weightedPathLength JF F₁ JF₁ x r :=
  thm_complexity_prefix hAff hJF_lin tr (le_refl P) htP_eq_one.le hρ hρτ hη hr_min_pos
    hr_min_le hr_path hJFt_unit hJF_step_unit hJF₁_step hCov hReg hInt

/-- **Theorem 4 (overshoot variant for `AprioriTrackTrace` with $t_{P-1} < 1 \le t_P$)**:
Without assuming $t_P = 1$, the first $P - 1$ complete steps $[t_i, t_{i+1}] \subseteq [0, 1]$
satisfy
$$P - 1 \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L.$$ -/
theorem thm_complexity_overshoot {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {ρ τ η r_min : ℝ} {P : ℕ}
    (hAff : IsAffineLinearHomotopy F F₁)
    (hJF_lin : ∀ t s : ℝ, JF (t + s) = fun z ↦ JF t z + s • JF₁ z)
    (tr : AprioriTrackTrace F JF F₁ JF₁ ρ τ P)
    (hρ : 0 ≤ ρ) (hρτ : ρ < τ) (hη : 0 < η)
    (hr_min_pos : 0 < r_min) (hr_min_le : ∀ i < P, r_min ≤ tr.r i)
    {x : ℝ → Fin n → ℂ} {r : ℝ → ℝ}
    (hr_path : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r t ∧ r t ≤ 1)
    (hJFt_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (JF t (x t)).det)
    (hJF_step_unit : ∀ i < P, IsUnit (JF (tr.t i) (tr.y i)).det)
    (hJF₁_step : ∀ i < P - 1, HasJacobianOn F₁ JF₁ (closedBox (tr.y i) (tr.r i)))
    (hCov : ∀ i < P - 1, ∀ t ∈ Set.Icc (tr.t i) (tr.t (i + 1)),
      tr.y i ∈ closedBox (x t) (r t) ∧ x t ∈ closedBox (tr.y i) (tr.r i) ∧
        HasJacobianOn F₁ JF₁ (closedBox (x t) (r t)))
    (hReg : ∀ i < P - 1,
      tr.r i * (⨆ z ∈ closedBox (tr.y i) (tr.r i),
        matrixBoxNorm ((JF (tr.t i) (tr.y i))⁻¹ * JF₁ z)) ≤
        η * boxNorm ((JF (tr.t i) (tr.y i))⁻¹.mulVec (F₁ (tr.y i))))
    (hInt : IntervalIntegrable (weightedPathIntegrand JF F₁ JF₁ x r) volume 0 1) :
    ((P - 1 : ℕ) : ℝ) ≤ ((1 + τ) * (1 + η)) / ((τ - ρ) * r_min) *
      weightedPathLength JF F₁ JF₁ x r := by
  have hP_pos : 0 < P := by
    by_contra hP0
    have hP_eq : P = 0 := Nat.eq_zero_of_not_pos hP0
    have h1 : 1 ≤ tr.t 0 := hP_eq ▸ tr.one_le_t_end
    rw [tr.t_zero] at h1
    linarith
  have hPm1_lt : P - 1 < P := Nat.sub_lt hP_pos Nat.one_pos
  exact thm_complexity_prefix hAff hJF_lin tr (Nat.sub_le P 1) (tr.t_lt_one (P - 1) hPm1_lt).le
    hρ hρτ hη hr_min_pos hr_min_le hr_path hJFt_unit hJF_step_unit hJF₁_step hCov hReg hInt

/-- **Theorem 4 (explicit $P$ upper bound under overshoot $t_{P-1} < 1 \le t_P$)**:
Combining `thm_complexity_overshoot` with $1 \le P$ yields
$$P \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L + 1.$$ -/
theorem thm_complexity_overshoot_add_one {n : ℕ}
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {F₁ : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF₁ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {ρ τ η r_min : ℝ} {P : ℕ}
    (hAff : IsAffineLinearHomotopy F F₁)
    (hJF_lin : ∀ t s : ℝ, JF (t + s) = fun z ↦ JF t z + s • JF₁ z)
    (tr : AprioriTrackTrace F JF F₁ JF₁ ρ τ P)
    (hρ : 0 ≤ ρ) (hρτ : ρ < τ) (hη : 0 < η)
    (hr_min_pos : 0 < r_min) (hr_min_le : ∀ i < P, r_min ≤ tr.r i)
    {x : ℝ → Fin n → ℂ} {r : ℝ → ℝ}
    (hr_path : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r t ∧ r t ≤ 1)
    (hJFt_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (JF t (x t)).det)
    (hJF_step_unit : ∀ i < P, IsUnit (JF (tr.t i) (tr.y i)).det)
    (hJF₁_step : ∀ i < P - 1, HasJacobianOn F₁ JF₁ (closedBox (tr.y i) (tr.r i)))
    (hCov : ∀ i < P - 1, ∀ t ∈ Set.Icc (tr.t i) (tr.t (i + 1)),
      tr.y i ∈ closedBox (x t) (r t) ∧ x t ∈ closedBox (tr.y i) (tr.r i) ∧
        HasJacobianOn F₁ JF₁ (closedBox (x t) (r t)))
    (hReg : ∀ i < P - 1,
      tr.r i * (⨆ z ∈ closedBox (tr.y i) (tr.r i),
        matrixBoxNorm ((JF (tr.t i) (tr.y i))⁻¹ * JF₁ z)) ≤
        η * boxNorm ((JF (tr.t i) (tr.y i))⁻¹.mulVec (F₁ (tr.y i))))
    (hInt : IntervalIntegrable (weightedPathIntegrand JF F₁ JF₁ x r) volume 0 1) :
    (P : ℝ) ≤ ((1 + τ) * (1 + η)) / ((τ - ρ) * r_min) *
      weightedPathLength JF F₁ JF₁ x r + 1 := by
  have hP_pos : 1 ≤ P := by
    by_contra hP0
    have hP_eq : P = 0 := by omega
    have h1 : 1 ≤ tr.t 0 := hP_eq ▸ tr.one_le_t_end
    rw [tr.t_zero] at h1
    linarith
  have hcast : (P : ℝ) = ((P - 1 : ℕ) : ℝ) + 1 := by
    have : P = (P - 1) + 1 := (Nat.sub_add_cancel hP_pos).symm
    conv_lhs => rw [this]
    push_cast
    rfl
  rw [hcast]
  linarith [thm_complexity_overshoot hAff hJF_lin tr hρ hρτ hη hr_min_pos hr_min_le
    hr_path hJFt_unit hJF_step_unit hJF₁_step hCov hReg hInt]

end

end Papers.arxiv_2512_01355
