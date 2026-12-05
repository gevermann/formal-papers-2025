module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Wei Chou, Ying-Chieh Lin, Naoki Tsuge,
   "Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems",
   arXiv:2501.09346, https://arxiv.org/abs/2501.09346. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_09346/README.md.
-/

public import Papers.arxiv_2501_09346.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Recurrent Integral Inequality Lemma 0.2 and Uniform Convergence (`arXiv:2501.09346`)

This module formalizes **Lemma 0.2** (`main.tex` lines 234–264, Eqs. `\label{recurrent}` and
`\label{conv}`) and the Weierstrass M-test uniform convergence consequence for Step 3 (`main.tex`
lines 224–233):

1. **Auxiliary integral $W_\nu(\tau)$** (`recurrentW`, `main.tex` line 250), its derivative on
   $[0, T]$ (`hasDerivWithinAt_recurrentW`), and its differential inequality
   (`deriv_recurrentW_le`, `main.tex` line 254).
2. **Integrating-factor bound** (`recurrentW_le_integral_exp`, `recurrent_step_le_integral_exp`,
   `main.tex` lines 256–263): multiplying by $e^{-\alpha \eta}$ and integrating on $[0, \tau]$
   yields
   $Z_\nu(\tau) \le W_\nu(\tau) \le
   \beta \int_0^\tau e^{\alpha(\tau - \eta)} Z_{\nu - 1}(\eta)\,d\eta$.
3. **Factorial induction bound and series summation** (`recurrent_factorial_bound_nonneg`,
   `hasSum_recurrent_majorant`, `tsum_recurrent_majorant`, `recurrent_lemma_nonneg`,
   `recurrent_lemma`, `main.tex` lines 234–245, 264): proves
   $Z_\nu(\tau) \le \frac{(\beta \tau)^\nu e^{\alpha \tau}}{\nu!} \bar{Z}$ by induction on $\nu$
   and evaluates the majorant series
   $\sum_{\nu=0}^\infty \frac{(\beta \tau)^\nu e^{\alpha \tau}}{\nu!} \bar{Z} =
   e^{(\alpha + \beta)\tau} \bar{Z}$, establishing
   $\sum_{\nu=0}^\infty Z_\nu(\tau) \le e^{(\alpha + \beta)\tau} \bar{Z}$.
4. **Uniform tail bound and Weierstrass M-test on $\mathcal{D}_{\Lambda, T}$**
   (`uniform_tail_bound_of_recurrent`, `main.tex` line 232): deduces uniform convergence of the
   iteration sequence $u^{(\nu)}$ on $\mathcal{D}_{\Lambda, T}$ to a continuous limit $u$.
5. **Counterexample witness for literal equality in Eq. `\label{conv}`**
   (`not_tsum_eq_exp_of_recurrent_zero_witness`): exhibits $Z_\nu \equiv 0$ with $T = \alpha =
   \beta = \bar{Z} = 1$, satisfying all hypotheses of Lemma 0.2 while
   $\sum_{\nu=0}^\infty Z_\nu(0) = 0 < 1 = e^{(\alpha + \beta)\cdot 0} \bar{Z}$.
-/

public section

open Set Filter Topology MeasureTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2501_09346

/-! ## 1. Auxiliary Integral $W_\nu(\tau)$ and Differential Inequality (`main.tex` lines 250–255) -/

/-- Auxiliary integral
$W_\nu(\tau) := \int_0^\tau (\alpha Z_\nu(\eta) + \beta Z_{\nu-1}(\eta))\,d\eta$
in the proof of Lemma 0.2 (`main.tex` line 250). -/
noncomputable def recurrentW (α β : ℝ) (Z : ℕ → ℝ → ℝ) (ν : ℕ) (τ : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η)

/-- Defining equality for `recurrentW`. -/
theorem recurrentW_def (α β : ℝ) (Z : ℕ → ℝ → ℝ) (ν : ℕ) (τ : ℝ) :
    recurrentW α β Z ν τ = ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η) := by rfl

/-- At $\tau = 0$, $W_\nu(0) = 0$. -/
@[simp, grind =]
theorem recurrentW_zero (α β : ℝ) (Z : ℕ → ℝ → ℝ) (ν : ℕ) :
    recurrentW α β Z ν 0 = 0 := by
  simp [recurrentW_def]

/-- Fundamental Theorem of Calculus on $[0, T]$ for any function continuous on $[0, T]$. -/
private theorem hasDerivWithinAt_integral_of_continuousOn {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ η in (0 : ℝ)..t, g η) (g τ) (Icc 0 T) τ := by
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t, clamp t ∈ Icc 0 T := fun t ↦
    ⟨le_max_left 0 (min T t), max_le hT (min_le_left T t)⟩
  have hclamp_eq : ∀ t ∈ Icc 0 T, clamp t = t := fun t ht ↦ by
    dsimp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let gExt : ℝ → ℝ := fun t ↦ g (clamp t)
  have hgExt_cont : Continuous gExt := hg.comp_continuous hclamp_cont hclamp_mem
  have hd_ext : HasDerivAt (fun t ↦ ∫ η in (0 : ℝ)..t, gExt η) (gExt τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 τ)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) hgExt_cont.continuousAt
  have hd_within : HasDerivWithinAt (fun t ↦ ∫ η in (0 : ℝ)..t, gExt η) (g τ) (Icc 0 T) τ := by
    simpa only [gExt, hclamp_eq τ hτ] using hd_ext.hasDerivWithinAt
  have hint_eq : ∀ t ∈ Icc 0 T,
      (∫ η in (0 : ℝ)..t, g η) = ∫ η in (0 : ℝ)..t, gExt η := fun t ht ↦ by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    have hη_mem : η ∈ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hη
    simp only [gExt, hclamp_eq η hη_mem]
  exact hd_within.congr hint_eq (hint_eq τ hτ)

/-- Derivative of $W_\nu(\tau)$ on $[0, T]$ (`main.tex` line 254):
$W'_\nu(\tau) = \alpha Z_\nu(\tau) + \beta Z_{\nu-1}(\tau)$. -/
theorem hasDerivWithinAt_recurrentW {Z : ℕ → ℝ → ℝ} {T α β : ℝ} {ν : ℕ}
    (hZ_curr : ContinuousOn (Z ν) (Icc 0 T))
    (hZ_prev : ContinuousOn (Z (ν - 1)) (Icc 0 T))
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (recurrentW α β Z ν) (α * Z ν τ + β * Z (ν - 1) τ) (Icc 0 T) τ := by
  have hcont : ContinuousOn (fun η ↦ α * Z ν η + β * Z (ν - 1) η) (Icc 0 T) :=
    (continuousOn_const.mul hZ_curr).add (continuousOn_const.mul hZ_prev)
  exact hasDerivWithinAt_integral_of_continuousOn hcont hτ

/-- Continuity of $W_\nu$ on $[0, T]$. -/
theorem continuousOn_recurrentW {Z : ℕ → ℝ → ℝ} {T α β : ℝ} {ν : ℕ}
    (hZ_curr : ContinuousOn (Z ν) (Icc 0 T))
    (hZ_prev : ContinuousOn (Z (ν - 1)) (Icc 0 T)) :
    ContinuousOn (recurrentW α β Z ν) (Icc 0 T) := fun _ hτ ↦
  (hasDerivWithinAt_recurrentW hZ_curr hZ_prev hτ).continuousWithinAt

/-- Differential inequality for $W_\nu$ (`main.tex` line 254):
$W'_\nu(\tau) = \alpha Z_\nu(\tau) + \beta Z_{\nu-1}(\tau) \le
\alpha W_\nu(\tau) + \beta Z_{\nu-1}(\tau)$. -/
theorem deriv_recurrentW_le {α β : ℝ} {Z : ℕ → ℝ → ℝ} {ν : ℕ} {τ : ℝ}
    (hα : 0 ≤ α) (hrec : Z ν τ ≤ recurrentW α β Z ν τ) :
    α * Z ν τ + β * Z (ν - 1) τ ≤ α * recurrentW α β Z ν τ + β * Z (ν - 1) τ := by
  nlinarith

/-! ## 2. Integrating-Factor Bound (`main.tex` lines 256–263) -/

/-- Product-rule derivative of the integrating-factor function
$\eta \mapsto e^{-\alpha \eta} W_\nu(\eta)$ on $[0, T]$ (`main.tex` line 256). -/
theorem hasDerivWithinAt_exp_neg_mul_recurrentW {Z : ℕ → ℝ → ℝ} {T α β : ℝ} {ν : ℕ}
    (hZ_curr : ContinuousOn (Z ν) (Icc 0 T))
    (hZ_prev : ContinuousOn (Z (ν - 1)) (Icc 0 T))
    {η : ℝ} (hη : η ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ Real.exp (-α * t) * recurrentW α β Z ν t)
      (Real.exp (-α * η) *
        (α * Z ν η + β * Z (ν - 1) η - α * recurrentW α β Z ν η))
      (Icc 0 T) η := by
  have hd_exp : HasDerivWithinAt (fun t ↦ Real.exp (-α * t))
      (Real.exp (-α * η) * (-α * 1)) (Icc 0 T) η :=
    (((hasDerivAt_id η).const_mul (-α)).exp).hasDerivWithinAt
  have hd_W : HasDerivWithinAt (recurrentW α β Z ν)
      (α * Z ν η + β * Z (ν - 1) η) (Icc 0 T) η :=
    hasDerivWithinAt_recurrentW hZ_curr hZ_prev hη
  refine (hd_exp.mul hd_W).congr_deriv ?_
  ring

/-- Integrating-factor bound on $W_\nu(\tau)$ (`main.tex` lines 256–259):
$W_\nu(\tau) \le \beta \int_0^\tau e^{\alpha(\tau - \eta)} Z_{\nu-1}(\eta)\,d\eta$. -/
theorem recurrentW_le_integral_exp {Z : ℕ → ℝ → ℝ} {T α β : ℝ} {ν : ℕ}
    (hα : 0 ≤ α)
    (hZ_curr : ContinuousOn (Z ν) (Icc 0 T))
    (hZ_prev : ContinuousOn (Z (ν - 1)) (Icc 0 T))
    (hrec : ∀ t ∈ Icc 0 T, Z ν t ≤ recurrentW α β Z ν t)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    recurrentW α β Z ν τ ≤
      β * ∫ η in (0 : ℝ)..τ, Real.exp (α * (τ - η)) * Z (ν - 1) η := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * recurrentW α β Z ν t
  let g' : ℝ → ℝ := fun t ↦
    Real.exp (-α * t) * (α * Z ν t + β * Z (ν - 1) t - α * recurrentW α β Z ν t)
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hcont_W : ContinuousOn (recurrentW α β Z ν) (Icc 0 T) :=
    continuousOn_recurrentW hZ_curr hZ_prev
  have hcont_exp : ContinuousOn (fun t ↦ Real.exp (-α * t)) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hcont_g : ContinuousOn g (Icc 0 τ) :=
    (hcont_exp.mul hcont_W).mono hsub
  have hcont_g' : ContinuousOn g' (Icc 0 T) :=
    hcont_exp.mul (((continuousOn_const.mul hZ_curr).add
      (continuousOn_const.mul hZ_prev)).sub (continuousOn_const.mul hcont_W))
  have hint_g' : IntervalIntegrable g' volume 0 τ := by
    refine (hcont_g'.mono ?_).intervalIntegrable
    rwa [uIcc_of_le hτ.1]
  have hderiv_right : ∀ η ∈ Ioo 0 τ, HasDerivWithinAt g (g' η) (Ioi η) η := fun η hη ↦ by
    have hη_Ioo : η ∈ Ioo 0 T := ⟨hη.1, lt_of_lt_of_le hη.2 hτ.2⟩
    have hη_Icc : η ∈ Icc 0 T := ⟨hη_Ioo.1.le, hη_Ioo.2.le⟩
    have hd_Icc : HasDerivWithinAt g (g' η) (Icc 0 T) η :=
      hasDerivWithinAt_exp_neg_mul_recurrentW hZ_curr hZ_prev hη_Icc
    have hd_at : HasDerivAt g (g' η) η :=
      hd_Icc.hasDerivAt (Icc_mem_nhds hη_Ioo.1 hη_Ioo.2)
    exact hd_at.hasDerivWithinAt
  have hftc : (∫ η in (0 : ℝ)..τ, g' η) = g τ - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1 hcont_g hderiv_right hint_g'
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hcont_rhs : ContinuousOn (fun η ↦ Real.exp (-α * η) * (β * Z (ν - 1) η)) (uIcc 0 τ) := by
    rw [uIcc_of_le hτ.1]
    exact (hcont_exp.mul (continuousOn_const.mul hZ_prev)).mono hsub
  have hle_integrand : ∀ η ∈ Icc 0 τ,
      g' η ≤ Real.exp (-α * η) * (β * Z (ν - 1) η) := fun η hη ↦ by
    have hη_T : η ∈ Icc 0 T := hsub hη
    have h1 := deriv_recurrentW_le hα (hrec η hη_T)
    have h2 : α * Z ν η + β * Z (ν - 1) η - α * recurrentW α β Z ν η ≤ β * Z (ν - 1) η := by
      linarith
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hint_mono : g τ ≤ ∫ η in (0 : ℝ)..τ, Real.exp (-α * η) * (β * Z (ν - 1) η) := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on hτ.1 hint_g' hcont_rhs.intervalIntegrable hle_integrand
  have hmul := mul_le_mul_of_nonneg_left hint_mono (Real.exp_pos (α * τ)).le
  have hlhs : Real.exp (α * τ) * g τ = recurrentW α β Z ν τ := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    have : α * τ + -α * τ = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hlhs, ← intervalIntegral.integral_const_mul] at hmul
  refine hmul.trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  have hexp : Real.exp (α * τ) * Real.exp (-α * η) = Real.exp (α * (τ - η)) := by
    rw [← Real.exp_add]
    ring_nf
  calc Real.exp (α * τ) * (Real.exp (-α * η) * (β * Z (ν - 1) η))
    _ = β * ((Real.exp (α * τ) * Real.exp (-α * η)) * Z (ν - 1) η) := by ring
    _ = β * (Real.exp (α * (τ - η)) * Z (ν - 1) η) := by rw [hexp]

/-- Integrating-factor step inequality for $Z_\nu(\tau)$ (`main.tex` lines 260–263):
$Z_\nu(\tau) \le \beta \int_0^\tau e^{\alpha(\tau - \eta)} Z_{\nu-1}(\eta)\,d\eta$. -/
theorem recurrent_step_le_integral_exp {Z : ℕ → ℝ → ℝ} {T α β : ℝ} {ν : ℕ}
    (hα : 0 ≤ α)
    (hZ_curr : ContinuousOn (Z ν) (Icc 0 T))
    (hZ_prev : ContinuousOn (Z (ν - 1)) (Icc 0 T))
    (hrec : ∀ t ∈ Icc 0 T, Z ν t ≤ recurrentW α β Z ν t)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    Z ν τ ≤
      β * ∫ η in (0 : ℝ)..τ, Real.exp (α * (τ - η)) * Z (ν - 1) η :=
  (hrec τ hτ).trans (recurrentW_le_integral_exp hα hZ_curr hZ_prev hrec hτ)

/-! ## 3. Factorial Induction Bound and Series Evaluation (`main.tex` lines 234–245, 264) -/

/-- Factorial induction bound for the recurrent integral inequality (`main.tex` Eq. `\label{conv}`
first part, lines 243 and 264):
for all $\nu \ge 0$ and $\tau \in [0, T]$,
$Z_\nu(\tau) \le \frac{(\beta \tau)^\nu e^{\alpha \tau}}{\nu!} \bar{Z}$. -/
theorem recurrent_factorial_bound_nonneg {Z : ℕ → ℝ → ℝ} {T α β ZBar : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hZBar : 0 ≤ ZBar)
    (hZ_cont : ∀ ν, ContinuousOn (Z ν) (Icc 0 T))
    (hZ_nonneg : ∀ ν, ∀ τ ∈ Icc 0 T, 0 ≤ Z ν τ)
    (hZ0 : ∀ τ ∈ Icc 0 T, Z 0 τ ≤ ZBar * Real.exp (α * τ))
    (hrec : ∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η))
    (ν : ℕ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    Z ν τ ≤ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar := by
  induction ν generalizing τ with
  | zero =>
    simpa [mul_comm] using hZ0 τ hτ
  | succ ν ih =>
    have hstep : Z (ν + 1) τ ≤
        β * ∫ η in (0 : ℝ)..τ, Real.exp (α * (τ - η)) * Z ν η :=
      recurrent_step_le_integral_exp hα (hZ_cont (ν + 1)) (hZ_cont ν)
        (hrec (ν + 1) (Nat.le_add_left 1 ν)) hτ
    have hsub : uIcc 0 τ ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ hτ
    have hcont_lhs : ContinuousOn (fun η ↦ Real.exp (α * (τ - η)) * Z ν η) (uIcc 0 τ) := by
      have hexp : ContinuousOn (fun η ↦ Real.exp (α * (τ - η))) (uIcc 0 τ) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      exact hexp.mul ((hZ_cont ν).mono hsub)
    let c : ℝ := β ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)
    have hcont_rhs : ContinuousOn (fun η ↦ (c * η ^ ν) * ZBar) (uIcc 0 τ) :=
      (continuousOn_const.mul (continuous_pow ν).continuousOn).mul continuousOn_const
    have hle_integrand : ∀ η ∈ Icc 0 τ,
        Real.exp (α * (τ - η)) * Z ν η ≤ (c * η ^ ν) * ZBar := fun η hη ↦ by
      have hη_T : η ∈ Icc 0 T := by
        rw [← uIcc_of_le hτ.1] at hη
        exact hsub hη
      have hmul : Real.exp (α * (τ - η)) * Z ν η ≤
          Real.exp (α * (τ - η)) *
            (((β * η) ^ ν * Real.exp (α * η) / (ν.factorial : ℝ)) * ZBar) :=
        mul_le_mul le_rfl (ih hη_T) (hZ_nonneg ν η hη_T) (Real.exp_pos _).le
      refine hmul.trans_eq ?_
      dsimp only [c]
      have hexp : Real.exp (α * (τ - η)) * Real.exp (α * η) = Real.exp (α * τ) := by
        rw [← Real.exp_add]
        ring_nf
      calc Real.exp (α * (τ - η)) *
          (((β * η) ^ ν * Real.exp (α * η) / (ν.factorial : ℝ)) * ZBar)
        _ = ((β ^ ν * (Real.exp (α * (τ - η)) * Real.exp (α * η)) /
              (ν.factorial : ℝ)) * η ^ ν) * ZBar := by
            rw [mul_pow]
            ring
        _ = ((β ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * η ^ ν) * ZBar := by
            rw [hexp]
    have hint_le : (∫ η in (0 : ℝ)..τ, Real.exp (α * (τ - η)) * Z ν η) ≤
        (∫ η in (0 : ℝ)..τ, c * η ^ ν) * ZBar := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hτ.1 hcont_lhs.intervalIntegrable
        hcont_rhs.intervalIntegrable hle_integrand
    have hpow_int : (∫ η in (0 : ℝ)..τ, c * η ^ ν) = c * (τ ^ (ν + 1) / (ν + 1 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero ν),
        sub_zero]
    have hpow_le : (∫ η in (0 : ℝ)..τ, c * η ^ ν) * ZBar ≤
        (c * (τ ^ (ν + 1) / (ν + 1 : ℝ))) * ZBar :=
      mul_le_mul_of_nonneg_right hpow_int.le hZBar
    refine hstep.trans ((mul_le_mul_of_nonneg_left (hint_le.trans hpow_le) hβ).trans_eq ?_)
    dsimp only [c]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ,
      div_mul_eq_div_div]
    ring

/-- The majorant factorial series
$\sum_{\nu=0}^\infty \frac{(\beta \tau)^\nu e^{\alpha \tau}}{\nu!} \bar{Z}$ has sum
$e^{(\alpha + \beta)\tau} \bar{Z}$ (`main.tex` Eq. `\label{conv}` second part, line 243). -/
theorem hasSum_recurrent_majorant (α β τ ZBar : ℝ) :
    HasSum (fun ν : ℕ ↦ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar)
      (Real.exp ((α + β) * τ) * ZBar) := by
  have h1 : HasSum (fun ν : ℕ ↦ (β * τ) ^ ν / (ν.factorial : ℝ)) (Real.exp (β * τ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (β * τ)
  have h2 := h1.mul_right (Real.exp (α * τ) * ZBar)
  have hfun : (fun ν : ℕ ↦ ((β * τ) ^ ν / (ν.factorial : ℝ)) * (Real.exp (α * τ) * ZBar)) =
      (fun ν : ℕ ↦ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar) := by
    ext ν
    ring
  have hval : Real.exp (β * τ) * (Real.exp (α * τ) * ZBar) =
      Real.exp ((α + β) * τ) * ZBar := by
    calc Real.exp (β * τ) * (Real.exp (α * τ) * ZBar)
      _ = (Real.exp (α * τ) * Real.exp (β * τ)) * ZBar := by ring
      _ = Real.exp (α * τ + β * τ) * ZBar := by rw [← Real.exp_add]
      _ = Real.exp ((α + β) * τ) * ZBar := by ring_nf
  rwa [hfun, hval] at h2

/-- Summability of the majorant factorial series
$\sum_{\nu=0}^\infty \frac{(\beta \tau)^\nu e^{\alpha \tau}}{\nu!} \bar{Z}$. -/
theorem summable_recurrent_majorant (α β τ ZBar : ℝ) :
    Summable (fun ν : ℕ ↦ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar) :=
  (hasSum_recurrent_majorant α β τ ZBar).summable

/-- Total sum of the majorant factorial series
$\sum_{\nu=0}^\infty \frac{(\beta \tau)^\nu e^{\alpha \tau}}{\nu!} \bar{Z} =
e^{(\alpha + \beta)\tau} \bar{Z}$. -/
theorem tsum_recurrent_majorant (α β τ ZBar : ℝ) :
    (∑' ν : ℕ, ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar) =
      Real.exp ((α + β) * τ) * ZBar :=
  (hasSum_recurrent_majorant α β τ ZBar).tsum_eq

/-- General $\alpha \ge 0$ version of Lemma 0.2 (`main.tex` lines 234–245, Eqs. `\label{recurrent}`
and `\label{conv}`), covering both $\alpha > 0$ (Lemma 0.2) and $\alpha = 0$ (used directly in
Step 3 Eq. (17) `\label{Z_ineq}`). -/
theorem recurrent_lemma_nonneg {Z : ℕ → ℝ → ℝ} {T α β ZBar : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hZBar : 0 ≤ ZBar)
    (hZ_cont : ∀ ν, ContinuousOn (Z ν) (Icc 0 T))
    (hZ_nonneg : ∀ ν, ∀ τ ∈ Icc 0 T, 0 ≤ Z ν τ)
    (hZ0 : ∀ τ ∈ Icc 0 T, Z 0 τ ≤ ZBar * Real.exp (α * τ))
    (hrec : ∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η)) :
    (∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar) ∧
    (∀ τ ∈ Icc 0 T,
      Summable (fun ν ↦ Z ν τ) ∧
      (∑' ν : ℕ, Z ν τ) ≤ Real.exp ((α + β) * τ) * ZBar) := by
  have hbound : ∀ ν, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar :=
    fun ν _ hτ ↦ recurrent_factorial_bound_nonneg hT hα hβ hZBar hZ_cont hZ_nonneg hZ0 hrec ν hτ
  refine ⟨fun ν _ τ hτ ↦ hbound ν τ hτ, fun τ hτ ↦ ?_⟩
  have hsum_maj : Summable
      (fun ν : ℕ ↦ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar) :=
    summable_recurrent_majorant α β τ ZBar
  have hsum_Z : Summable (fun ν ↦ Z ν τ) :=
    Summable.of_nonneg_of_le (fun ν ↦ hZ_nonneg ν τ hτ) (fun ν ↦ hbound ν τ hτ) hsum_maj
  refine ⟨hsum_Z, ?_⟩
  rw [← tsum_recurrent_majorant α β τ ZBar]
  exact hsum_Z.tsum_le_tsum (fun ν ↦ hbound ν τ hτ) hsum_maj

/-- **Lemma 0.2** (`main.tex` lines 234–245, Eqs. `\label{recurrent}` and `\label{conv}`),
with the literal equality $\sum_{\nu=0}^\infty Z_\nu(\tau) = e^{(\alpha + \beta)\tau}\bar{Y}$ in
Eq. `\label{conv}` repaired to the upper bound
$\sum_{\nu=0}^\infty Z_\nu(\tau) \le e^{(\alpha + \beta)\tau}\bar{Z}$ (see `README.md`
`## Formalization Notes` and `not_tsum_eq_exp_of_recurrent_zero_witness`). -/
theorem recurrent_lemma {Z : ℕ → ℝ → ℝ} {T α β ZBar : ℝ}
    (hT : 0 ≤ T) (hα : 0 < α) (hβ : 0 ≤ β) (hZBar : 0 ≤ ZBar)
    (hZ_cont : ∀ ν, ContinuousOn (Z ν) (Icc 0 T))
    (hZ_nonneg : ∀ ν, ∀ τ ∈ Icc 0 T, 0 ≤ Z ν τ)
    (hZ0 : ∀ τ ∈ Icc 0 T, Z 0 τ ≤ ZBar * Real.exp (α * τ))
    (hrec : ∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η)) :
    (∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ((β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ)) * ZBar) ∧
    (∀ τ ∈ Icc 0 T,
      Summable (fun ν ↦ Z ν τ) ∧
      (∑' ν : ℕ, Z ν τ) ≤ Real.exp ((α + β) * τ) * ZBar) :=
  recurrent_lemma_nonneg hT hα.le hβ hZBar hZ_cont hZ_nonneg hZ0 hrec

/-! ## 4. Uniform Tail Bound and Weierstrass M-Test on $\mathcal{D}_{\Lambda, T}$
(`main.tex` lines 232–233) -/

/-- Uniform time-horizon majorant bound on $[0, T]$:
under the hypotheses of `recurrent_factorial_bound_nonneg`, for all $\nu \ge 0$ and
$\tau \in [0, T]$,
$Z_\nu(\tau) \le \frac{(\beta T)^\nu e^{\alpha T}}{\nu!} \bar{Z}$. -/
theorem recurrent_uniform_majorant_le {Z : ℕ → ℝ → ℝ} {T α β ZBar : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hZBar : 0 ≤ ZBar)
    (hZ_cont : ∀ ν, ContinuousOn (Z ν) (Icc 0 T))
    (hZ_nonneg : ∀ ν, ∀ τ ∈ Icc 0 T, 0 ≤ Z ν τ)
    (hZ0 : ∀ τ ∈ Icc 0 T, Z 0 τ ≤ ZBar * Real.exp (α * τ))
    (hrec : ∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η))
    (ν : ℕ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    Z ν τ ≤ ((β * T) ^ ν * Real.exp (α * T) / (ν.factorial : ℝ)) * ZBar := by
  have h1 := recurrent_factorial_bound_nonneg hT hα hβ hZBar hZ_cont hZ_nonneg hZ0 hrec ν hτ
  have hpow : (β * τ) ^ ν ≤ (β * T) ^ ν :=
    pow_le_pow_left₀ (mul_nonneg hβ hτ.1) (mul_le_mul_of_nonneg_left hτ.2 hβ) ν
  have hexp : Real.exp (α * τ) ≤ Real.exp (α * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hα)
  have hmul : (β * τ) ^ ν * Real.exp (α * τ) ≤ (β * T) ^ ν * Real.exp (α * T) :=
    mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (mul_nonneg hβ hT) ν)
  have hdiv : (β * τ) ^ ν * Real.exp (α * τ) / (ν.factorial : ℝ) ≤
      (β * T) ^ ν * Real.exp (α * T) / (ν.factorial : ℝ) :=
    div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv hZBar)

/-- Telescoping representation of $u^{(\nu)}$ from $u^{(0)}$ and successive differences:
$u^{(\nu)}(p) = u^{(0)}(p) + \sum_{k=0}^{\nu-1} (u^{(k+1)}(p) - u^{(k)}(p))$. -/
private theorem iterate_eq_zero_add_sum_range_sub {n : ℕ}
    (u : ℕ → (ℝ × ℝ) → (Fin n → ℝ)) (p : ℝ × ℝ) (ν : ℕ) :
    u ν p = u 0 p + ∑ k ∈ Finset.range ν, (u (k + 1) p - u k p) := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    abel

/-- Weierstrass M-test and uniform convergence on $\mathcal{D}_{\Lambda, T}$ from the recurrent
inequality (`main.tex` lines 232–233):
if $\|u^{(\nu+1)}(p) - u^{(\nu)}(p)\| \le Z_{\nu+1}(p_2)$ on $\mathcal{D}_{\Lambda, T}$ where
$Z_\nu$ satisfies the recurrent inequality hypotheses of Lemma 0.2, then the majorant series
$\sum_{\nu=0}^\infty \frac{(\beta T)^\nu e^{\alpha T}}{\nu!} \bar{Z}$ is summable and $u^{(\nu)}$
converges uniformly on $\mathcal{D}_{\Lambda, T}$ to a limit $u_{\lim}$ (which is continuous on
$\mathcal{D}_{\Lambda, T}$ whenever each $u^{(\nu)}$ is continuous on
$\mathcal{D}_{\Lambda, T}$). -/
theorem uniform_tail_bound_of_recurrent {n : ℕ} {a b Λ T α β ZBar : ℝ}
    {Z : ℕ → ℝ → ℝ} {u : ℕ → (ℝ × ℝ) → (Fin n → ℝ)}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hZBar : 0 ≤ ZBar)
    (hZ_cont : ∀ ν, ContinuousOn (Z ν) (Icc 0 T))
    (hZ_nonneg : ∀ ν, ∀ τ ∈ Icc 0 T, 0 ≤ Z ν τ)
    (hZ0 : ∀ τ ∈ Icc 0 T, Z 0 τ ≤ ZBar * Real.exp (α * τ))
    (hrec : ∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η))
    (hu_diff : ∀ ν, ∀ p ∈ domainD a b Λ T, ‖u (ν + 1) p - u ν p‖ ≤ Z (ν + 1) p.2) :
    (∀ ν, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ((β * T) ^ ν * Real.exp (α * T) / (ν.factorial : ℝ)) * ZBar) ∧
    Summable (fun ν : ℕ ↦ ((β * T) ^ ν * Real.exp (α * T) / (ν.factorial : ℝ)) * ZBar) ∧
    ∃ uLim : (ℝ × ℝ) → (Fin n → ℝ),
      TendstoUniformlyOn u uLim atTop (domainD a b Λ T) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ ν ≥ N, ∀ p ∈ domainD a b Λ T, ‖u ν p - uLim p‖ < ε) ∧
      ((∀ ν, ContinuousOn (u ν) (domainD a b Λ T)) →
        ContinuousOn uLim (domainD a b Λ T)) := by
  let M : ℕ → ℝ := fun ν ↦ ((β * T) ^ ν * Real.exp (α * T) / (ν.factorial : ℝ)) * ZBar
  have hM_bound : ∀ ν, ∀ τ ∈ Icc 0 T, Z ν τ ≤ M ν := fun ν _ hτ ↦
    recurrent_uniform_majorant_le hT hα hβ hZBar hZ_cont hZ_nonneg hZ0 hrec ν hτ
  have hM_sum : Summable M := summable_recurrent_majorant α β T ZBar
  have hM_shift : Summable (fun k : ℕ ↦ M (k + 1)) :=
    (_root_.summable_nat_add_iff 1).mpr hM_sum
  let uLim : (ℝ × ℝ) → (Fin n → ℝ) := fun p ↦ u 0 p + ∑' k : ℕ, (u (k + 1) p - u k p)
  have hdiff_le : ∀ k, ∀ p ∈ domainD a b Λ T, ‖u (k + 1) p - u k p‖ ≤ M (k + 1) :=
    fun k p hp ↦ (hu_diff k p hp).trans (hM_bound (k + 1) p.2 (mem_domainD_iff.mp hp).1)
  have htail_bound : ∀ ν, ∀ p ∈ domainD a b Λ T,
      ‖u ν p - uLim p‖ ≤ ∑' k : ℕ, M (k + ν + 1) := fun ν p hp ↦ by
    have hsum_p : Summable (fun k : ℕ ↦ u (k + 1) p - u k p) :=
      Summable.of_norm_bounded hM_shift (fun k ↦ hdiff_le k p hp)
    have hM_shift_ν : Summable (fun k : ℕ ↦ M (k + ν + 1)) :=
      (_root_.summable_nat_add_iff ν).mpr hM_shift
    have hsub_eq : uLim p - u ν p = ∑' k : ℕ, (u (k + ν + 1) p - u (k + ν) p) := by
      dsimp only [uLim]
      rw [iterate_eq_zero_add_sum_range_sub u p ν, add_sub_add_left_eq_sub,
        ← hsum_p.sum_add_tsum_nat_add ν, add_sub_cancel_left]
    rw [norm_sub_rev, hsub_eq]
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖u (k + ν + 1) p - u (k + ν) p‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hdiff_le (k + ν) p hp) hM_shift_ν
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun k ↦ hdiff_le (k + ν) p hp) hM_shift_ν)
  have htail_tendsto : Tendsto (fun ν : ℕ ↦ ∑' k : ℕ, M (k + ν + 1)) atTop (𝓝 0) := by
    have hhas : HasSum (fun k : ℕ ↦ M (k + 1)) (∑' k : ℕ, M (k + 1)) := hM_shift.hasSum
    have hrange : Tendsto (fun ν : ℕ ↦ ∑ k ∈ Finset.range ν, M (k + 1)) atTop
        (𝓝 (∑' k : ℕ, M (k + 1))) :=
      hhas.tendsto_sum_nat
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, M (k + 1))).sub hrange
    rw [sub_self] at hsub
    refine hsub.congr fun ν ↦ ?_
    rw [← hM_shift.sum_add_tsum_nat_add ν, add_sub_cancel_left]
  have h_eps : ∀ ε > 0, ∃ N : ℕ, ∀ ν ≥ N, ∀ p ∈ domainD a b Λ T, ‖u ν p - uLim p‖ < ε := by
    intro ε hε
    have hev : ∀ᶠ ν : ℕ in atTop, (∑' k : ℕ, M (k + ν + 1)) < ε :=
      (tendsto_order.mp htail_tendsto).2 ε hε
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    exact ⟨N, fun ν hν p hp ↦ (htail_bound ν p hp).trans_lt (hN ν hν)⟩
  have h_unif : TendstoUniformlyOn u uLim atTop (domainD a b Λ T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases h_eps ε hε with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun ν hν p hp ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hN ν hν p hp
  refine ⟨hM_bound, hM_sum, uLim, h_unif, h_eps, fun hcont ↦ ?_⟩
  exact h_unif.continuousOn (Filter.Eventually.of_forall hcont).frequently

/-! ## 5. Counterexample for Literal Equality in Eq. `\label{conv}` -/

/-- Counterexample showing that the literal equality
$\sum_{\nu=0}^\infty Z_\nu(\tau) = e^{(\alpha + \beta)\tau}\bar{Z}$ in Eq. `\label{conv}`
(`main.tex` line 243) does not hold under the hypotheses of Lemma 0.2:
taking $Z_\nu(\tau) \equiv 0$ and $T = \alpha = \beta = \bar{Z} = 1$, all hypotheses of
Lemma 0.2 hold, yet at $\tau = 0 \in [0, T]$ we have
$\sum_{\nu=0}^\infty Z_\nu(0) = 0 \ne 1 = e^{(\alpha + \beta)\cdot 0}\bar{Z}$. -/
theorem not_tsum_eq_exp_of_recurrent_zero_witness :
    let Z : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let T : ℝ := 1
    let α : ℝ := 1
    let β : ℝ := 1
    let ZBar : ℝ := 1
    0 ≤ T ∧ 0 < α ∧ 0 ≤ β ∧ 0 ≤ ZBar ∧
    (∀ ν, ContinuousOn (Z ν) (Icc 0 T)) ∧
    (∀ ν, ∀ τ ∈ Icc 0 T, 0 ≤ Z ν τ) ∧
    (∀ τ ∈ Icc 0 T, Z 0 τ ≤ ZBar * Real.exp (α * τ)) ∧
    (∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ∫ η in (0 : ℝ)..τ, (α * Z ν η + β * Z (ν - 1) η)) ∧
    (0 : ℝ) ∈ Icc 0 T ∧
    (∑' ν : ℕ, Z ν 0) ≠ Real.exp ((α + β) * 0) * ZBar := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ continuousOn_const, fun _ _ _ ↦ le_rfl,
    fun τ _ ↦ by positivity, fun _ _ τ _ ↦ by simp,
    ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp

end Papers.arxiv_2501_09346
