module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and formalized proofs in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Expected Trajectories and Technical Estimates for the $K_4^-$-Free Process

This module formalizes, in Lean with standard axioms, the differential equation trajectory
function $\Psi$ and all deterministic trajectory sequences, algorithm parameters, and analytical
bounds used in the nibble construction of $K_4^-$-free triple systems without large stars in the
complement (Mubayi and Spanier, `arXiv:2504.06076v1`).

## Main declarations

* `psiInv`, `psiOrderIso`, `psi`, `psiDeriv1`, `psiDeriv2`: inverse integral
  $\Psi^{-1}(y) = \int_0^y e^{3 t^2}\,dt$, order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$,
  global solution $\Psi$ to $\Psi'(x) = e^{-3 \Psi(x)^2}$ with $\Psi(0) = 0$, and derivatives.
* `betaZero`, `sigmaParam`, `probParam`, `stepCount`, `qTraj`, `piTraj`, `pHatParam`, `rhoParam`,
  `sParam`, `sParamBeta`, `tauTraj`: nibble parameters $\beta_0, \sigma, p, I, q_i, \pi_i,
  \hat{p}_{e,i}, \rho, s, \tau_i$.
* `psi_mem_Icc`, `qTraj_mem_Icc`, `piTraj_sub_psi_mem_Icc`, `sqrt_sigmaParam_mul_piTraj_le_one`,
  `qTraj_mul_piTraj_pow_le_one`, `abs_qTraj_sub_succ_sub_six_le`, `one_tenth_mul_rpow_le_qTraj`,
  `qTraj_pow_mul_sqrt_ge`, `pHatParam_le_qTraj`, `qTraj_sub_succ_le_twelve_mul_min`: all nine
  trajectory bounds and polynomial lower bounds.
* `one_sub_mul_le_rpow`, `one_sub_rpow_le_mul`, `rpow_one_sub_le_quad`, `rpow_one_sub_bounds`,
  `piTraj_stepCount_mem_Icc`, `piTraj_stepCount_le_eleven_tenths`, `tauTraj_sub_succ_ge`,
  `piTraj_stepCount_sub_sigmaParam_bounds`: Bernoulli real-power estimates and terminal-step
  $\pi_I$ and $\tau_i$ asymptotics.

## Source correspondence

* Section 2, Eqs. (3)–(4) (`main.tex` lines 150–216): `sigmaParam`, `probParam`, `pHatParam`,
  `stepCount`.
* Section 3, Eqs. (5)–(8) (`main.tex` lines 254–275): `psiInv`, `psiOrderIso`, `psi`, `qTraj`,
  `piTraj`.
* Section 4 & Appendix 9.1 (`main.tex` lines 281–343, 1714–1775): trajectory bounds and
  $q_i^j \sqrt{N}$ lower bounds.
* Section 5, Eq. (18) (`main.tex` lines 504–542): `sParam`, `sParamBeta`, `tauTraj`, `rhoParam`.
* Sections 7–8 (`main.tex` lines 618–640, 1188–1193, 1523–1538): `rpow_one_sub_bounds`,
  `one_sub_probParam_rpow_six_sub_div_mem_Icc`, `tauTraj_sub_succ_ge`, `piTraj_stepCount_mem_Icc`,
  `piTraj_stepCount_sub_sigmaParam_bounds`.

## Formalization Notes

None. (In Appendix Section 9.1, line 1758, an intermediate scratch expression for $\Psi'''$ wrote
$-6 (\Psi')^3 (1 + 2 \Psi^2)$ instead of $6 (\Psi')^3 (12 \Psi^2 - 1)$, while the stated bound
$|(q_i - q_{i+1}) - 6 \sigma q_i^2 \pi_i| \le 16 \sigma^2 q_i^2$ holds unconditionally.)
-/

@[expose] public section

namespace Papers.arxiv_2504_06076

/-! ### 1. Differential equation solution $\Psi$ and its derivatives -/

private theorem image_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hC : ∀ t ∈ Set.Icc a b, f' t ≤ C) :
    f b - f a ≤ C * (b - a) :=
  Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b)
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt) (C := C)
    (fun s hs => by rw [(hf s).deriv]; exact hC s (interior_subset hs))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

private theorem mul_sub_le_image_sub_of_le_hasDerivAt {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hC : ∀ t ∈ Set.Icc a b, C ≤ f' t) :
    C * (b - a) ≤ f b - f a :=
  Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt) (C := C)
    (fun s hs => by rw [(hf s).deriv]; exact hC s (interior_subset hs))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

private theorem hasDerivAt_sq_fn {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z => f z ^ 2) (2 * f x * f') x := by
  convert hf.mul hf using 1
  · ext z; exact sq (f z)
  · ring

/-- Inverse function $\Psi^{-1}(y) = \int_0^y e^{3 t^2}\,dt$ of the trajectory function $\Psi$. -/
noncomputable def psiInv (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, Real.exp (3 * t ^ 2)
theorem psiInv_def (y : ℝ) : psiInv y = ∫ t in (0 : ℝ)..y, Real.exp (3 * t ^ 2) := rfl
@[simp] theorem psiInv_zero : psiInv 0 = 0 := by simp [psiInv]

/-- Strict derivative of `psiInv`: $(\Psi^{-1})'(y) = e^{3 y^2}$. -/
theorem hasStrictDerivAt_psiInv (y : ℝ) : HasStrictDerivAt psiInv (Real.exp (3 * y ^ 2)) y :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (3 * t ^ 2)).integral_hasStrictDerivAt 0 y

/-- Derivative of `psiInv`: $(\Psi^{-1})'(y) = e^{3 y^2}$. -/
theorem hasDerivAt_psiInv (y : ℝ) : HasDerivAt psiInv (Real.exp (3 * y ^ 2)) y :=
  (hasStrictDerivAt_psiInv y).hasDerivAt

@[simp] theorem deriv_psiInv (y : ℝ) : deriv psiInv y = Real.exp (3 * y ^ 2) :=
  (hasDerivAt_psiInv y).deriv
theorem differentiable_psiInv : Differentiable ℝ psiInv :=
  fun y => (hasDerivAt_psiInv y).differentiableAt
theorem continuous_psiInv : Continuous psiInv := differentiable_psiInv.continuous

/-- `psiInv` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_psiInv : StrictMono psiInv :=
  strictMono_of_hasDerivAt_pos hasDerivAt_psiInv fun y => Real.exp_pos (3 * y ^ 2)

/-- `psiInv` is odd: $\Psi^{-1}(-y) = -\Psi^{-1}(y)$. -/
@[simp] theorem psiInv_neg (y : ℝ) : psiInv (-y) = -psiInv y := by
  let g : ℝ → ℝ := fun z => psiInv (-z) + psiInv z
  have hg : ∀ z : ℝ, HasDerivAt g 0 z := fun z => by
    have h1 : HasDerivAt (fun w => psiInv (-w)) (Real.exp (3 * (-z) ^ 2) * (-1)) z :=
      (hasDerivAt_psiInv (-z)).comp z (hasDerivAt_id z).neg
    convert h1.add (hasDerivAt_psiInv z) using 1
    simp only [even_two.neg_pow]; ring
  have hconst : g y = g 0 :=
    is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt) (fun z => (hg z).deriv) y 0
  linarith [show psiInv (-y) + psiInv y = 0 from hconst.trans (by simp [g])]

/-- For $y \ge 0$, $\Psi^{-1}(y) \ge y$ because $e^{3 t^2} \ge 1$. -/
theorem le_psiInv_of_nonneg {y : ℝ} (hy : 0 ≤ y) : y ≤ psiInv y := by
  have h := mul_sub_le_image_sub_of_le_hasDerivAt hy hasDerivAt_psiInv
    fun z _ => Real.one_le_exp (by positivity)
  linarith [psiInv_zero]

/-- For $y \le 0$, $\Psi^{-1}(y) \le y$ because $e^{3 t^2} \ge 1$. -/
theorem psiInv_le_of_nonpos {y : ℝ} (hy : y ≤ 0) : psiInv y ≤ y := by
  have h := mul_sub_le_image_sub_of_le_hasDerivAt hy hasDerivAt_psiInv
    fun z _ => Real.one_le_exp (by positivity)
  linarith [psiInv_zero]

/-- `psiInv` is surjective onto $\mathbb{R}$. -/
theorem surjective_psiInv : Function.Surjective psiInv := fun x => by
  rcases le_total 0 x with hx | hx
  · obtain ⟨y, _, hy⟩ := intermediate_value_Icc hx continuous_psiInv.continuousOn
      (by rw [psiInv_zero]; exact ⟨hx, le_psiInv_of_nonneg hx⟩)
    exact ⟨y, hy⟩
  · obtain ⟨y, _, hy⟩ := intermediate_value_Icc hx continuous_psiInv.continuousOn
      (by rw [psiInv_zero]; exact ⟨psiInv_le_of_nonpos hx, hx⟩)
    exact ⟨y, hy⟩

/-- Change of variables $\Psi^{-1}(y) = \frac{1}{\sqrt{3}} \int_0^{\sqrt{3} y} e^{u^2}\,du$. -/
theorem psiInv_eq_inv_sqrt_three_mul_integral (y : ℝ) :
    psiInv y = (Real.sqrt 3)⁻¹ * ∫ u in (0 : ℝ)..(Real.sqrt 3 * y), Real.exp (u ^ 2) := by
  have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hfun : (fun t : ℝ => Real.exp (3 * t ^ 2)) =
      fun t : ℝ => Real.exp ((Real.sqrt 3 * t) ^ 2) := by
    ext t; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [psiInv_def, hfun, intervalIntegral.integral_comp_mul_left (fun u => Real.exp (u ^ 2)) hs3]
  simp [smul_eq_mul]

/-- Order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ induced by `psiInv`. -/
noncomputable def psiOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective psiInv strictMono_psiInv surjective_psiInv

/-- Global solution $\Psi : \mathbb{R} \to \mathbb{R}$ to $\Psi'(x) = e^{-3 \Psi(x)^2}$ with
$\Psi(0) = 0$, defined as the inverse of `psiOrderIso`. -/
noncomputable def psi (x : ℝ) : ℝ := psiOrderIso.symm x
theorem psi_def (x : ℝ) : psi x = psiOrderIso.symm x := rfl
@[simp] theorem psiOrderIso_apply (y : ℝ) : psiOrderIso y = psiInv y := rfl
@[simp] theorem psiOrderIso_symm_apply (x : ℝ) : psiOrderIso.symm x = psi x := rfl
@[simp] theorem psiInv_psi (x : ℝ) : psiInv (psi x) = x := psiOrderIso.apply_symm_apply x
@[simp] theorem psi_psiInv (y : ℝ) : psi (psiInv y) = y := psiOrderIso.symm_apply_apply y
theorem psi_eq_iff {x y : ℝ} : psi x = y ↔ psiInv y = x := psiOrderIso.symm_apply_eq.trans eq_comm
theorem psi_le_iff {x y : ℝ} : psi x ≤ y ↔ x ≤ psiInv y := psiOrderIso.symm_apply_le
theorem le_psi_iff {x y : ℝ} : y ≤ psi x ↔ psiInv y ≤ x := psiOrderIso.le_symm_apply
theorem strictMono_psi : StrictMono psi := psiOrderIso.symm.strictMono
theorem monotone_psi : Monotone psi := strictMono_psi.monotone
theorem continuous_psi : Continuous psi := psiOrderIso.symm.continuous
@[simp] theorem psi_zero : psi 0 = 0 := by rw [psi_eq_iff, psiInv_zero]
@[simp] theorem psi_neg (x : ℝ) : psi (-x) = -psi x := by rw [psi_eq_iff, psiInv_neg, psiInv_psi]
@[simp] theorem psi_nonneg_iff {x : ℝ} : 0 ≤ psi x ↔ 0 ≤ x := by rw [le_psi_iff, psiInv_zero]
@[simp] theorem psi_pos_iff {x : ℝ} : 0 < psi x ↔ 0 < x := by
  simpa [psi_zero] using strictMono_psi.lt_iff_lt (a := 0) (b := x)

/-- For $x \ge 0$, $\Psi(x) \le x$. -/
theorem psi_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : psi x ≤ x :=
  psi_le_iff.mpr (le_psiInv_of_nonneg hx)

/-- Implicit integral identity $\int_0^{\Psi(x)} e^{3 t^2}\,dt = x$ for all $x \in \mathbb{R}$. -/
theorem integral_exp_three_sq_psi (x : ℝ) :
    (∫ t in (0 : ℝ)..psi x, Real.exp (3 * t ^ 2)) = x := psiInv_psi x

/-- Strict derivative of $\Psi$: $\Psi'(x) = e^{-3 \Psi(x)^2}$. -/
theorem hasStrictDerivAt_psi (x : ℝ) : HasStrictDerivAt psi (Real.exp (-3 * psi x ^ 2)) x := by
  have h := HasStrictDerivAt.of_local_left_inverse continuous_psi.continuousAt
    (hasStrictDerivAt_psiInv (psi x)) (Real.exp_pos _).ne' (Filter.Eventually.of_forall psiInv_psi)
  convert h using 1; rw [← Real.exp_neg]; ring_nf

/-- Differential equation $\Psi'(x) = e^{-3 \Psi(x)^2}$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_psi (x : ℝ) : HasDerivAt psi (Real.exp (-3 * psi x ^ 2)) x :=
  (hasStrictDerivAt_psi x).hasDerivAt
@[simp] theorem deriv_psi (x : ℝ) : deriv psi x = Real.exp (-3 * psi x ^ 2) :=
  (hasDerivAt_psi x).deriv

/-- First derivative function $\Psi'(x) = e^{-3 \Psi(x)^2}$. -/
noncomputable def psiDeriv1 (x : ℝ) : ℝ := Real.exp (-3 * psi x ^ 2)
theorem psiDeriv1_def (x : ℝ) : psiDeriv1 x = Real.exp (-3 * psi x ^ 2) := rfl
theorem psiDeriv1_eq_deriv_psi (x : ℝ) : psiDeriv1 x = deriv psi x := (deriv_psi x).symm
@[simp] theorem psiDeriv1_zero : psiDeriv1 0 = 1 := by simp [psiDeriv1]
theorem psiDeriv1_pos (x : ℝ) : 0 < psiDeriv1 x := Real.exp_pos _
theorem psiDeriv1_nonneg (x : ℝ) : 0 ≤ psiDeriv1 x := (psiDeriv1_pos x).le
theorem psiDeriv1_le_one (x : ℝ) : psiDeriv1 x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (psi x)])
theorem antitoneOn_psiDeriv1 : AntitoneOn psiDeriv1 (Set.Ici 0) :=
  fun _ hx _ _ hxy => Real.exp_le_exp.mpr (by nlinarith [psi_nonneg_iff.mpr hx, monotone_psi hxy])

/-- Second derivative function $\Psi''(x) = -6 \Psi'(x)^2 \Psi(x)$. -/
noncomputable def psiDeriv2 (x : ℝ) : ℝ := -6 * psiDeriv1 x ^ 2 * psi x
theorem psiDeriv2_def (x : ℝ) : psiDeriv2 x = -6 * psiDeriv1 x ^ 2 * psi x := rfl
@[simp] theorem psiDeriv2_zero : psiDeriv2 0 = 0 := by simp [psiDeriv2]

/-- Derivative of $\Psi'$: $(\Psi')'(x) = -6 \Psi'(x)^2 \Psi(x)$. -/
theorem hasDerivAt_psiDeriv1 (x : ℝ) :
    HasDerivAt psiDeriv1 (-6 * psiDeriv1 x ^ 2 * psi x) x := by
  convert ((hasDerivAt_sq_fn (hasDerivAt_psi x)).const_mul (-3)).exp using 1
  · rfl
  · rw [psiDeriv1_def]; ring

theorem deriv_psiDeriv1 (x : ℝ) : deriv psiDeriv1 x = psiDeriv2 x := (hasDerivAt_psiDeriv1 x).deriv

/-- Derivative of $\Psi''$: $(\Psi'')'(x) = 6 \Psi'(x)^3 (12 \Psi(x)^2 - 1)$. -/
theorem hasDerivAt_psiDeriv2 (x : ℝ) :
    HasDerivAt psiDeriv2 (6 * psiDeriv1 x ^ 3 * (12 * psi x ^ 2 - 1)) x := by
  convert ((hasDerivAt_sq_fn (hasDerivAt_psiDeriv1 x)).mul (hasDerivAt_psi x)).const_mul (-6)
    using 1
  · ext z; unfold psiDeriv2; dsimp; ring
  · rw [psiDeriv1_def]; ring

theorem deriv_psiDeriv2 (x : ℝ) :
    deriv psiDeriv2 x = 6 * psiDeriv1 x ^ 3 * (12 * psi x ^ 2 - 1) :=
  (hasDerivAt_psiDeriv2 x).deriv

private theorem abs_four_mul_sub_one_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    |4 * u - 1| * Real.exp (-u) ≤ 4 / 3 := by
  have hexp_5_4 : (3 : ℝ) ≤ Real.exp (5 / 4) := by
    have hpow : (37 / 32 : ℝ) ^ 8 ≤ Real.exp (5 / 32) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (5 / 32 : ℝ)]) 8
    have hexp8 : Real.exp (5 / 32 : ℝ) ^ 8 = Real.exp (5 / 4) := by
      rw [← Real.exp_nat_mul]; norm_num
    exact (by norm_num : (3 : ℝ) ≤ (37 / 32) ^ 8).trans (hexp8 ▸ hpow)
  have hbound : |4 * u - 1| ≤ (4 / 3) * Real.exp u := by
    rw [abs_le]; refine ⟨by linarith [Real.one_le_exp hu], ?_⟩
    by_cases hu4 : u ≤ 1 / 4
    · linarith [Real.exp_pos u]
    · push Not at hu4
      have hprod := mul_le_mul hexp_5_4 (by linarith [Real.add_one_le_exp (u - 5 / 4)] :
        u - 1 / 4 ≤ Real.exp (u - 5 / 4)) (by linarith) (Real.exp_pos _).le
      rw [← Real.exp_add, show (5 / 4 : ℝ) + (u - 5 / 4) = u by ring] at hprod; linarith
  exact (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])

/-- Pointwise bound $|\Psi'''(s)| \le 8 \Psi'(s)^2$ for all $s \in \mathbb{R}$. -/
theorem abs_deriv_psiDeriv2_le (s : ℝ) :
    |6 * psiDeriv1 s ^ 3 * (12 * psi s ^ 2 - 1)| ≤ 8 * psiDeriv1 s ^ 2 := by
  have hq : 0 < psiDeriv1 s := psiDeriv1_pos s
  have hmain := abs_four_mul_sub_one_mul_exp_neg_le (by positivity : 0 ≤ 3 * psi s ^ 2)
  have hrewrite : |6 * psiDeriv1 s ^ 3 * (12 * psi s ^ 2 - 1)| =
      6 * psiDeriv1 s ^ 2 * (|4 * (3 * psi s ^ 2) - 1| * Real.exp (-(3 * psi s ^ 2))) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * psiDeriv1 s ^ 3)]
    have hq_eq : psiDeriv1 s = Real.exp (-(3 * psi s ^ 2)) := by unfold psiDeriv1; ring_nf
    rw [show 12 * psi s ^ 2 - 1 = 4 * (3 * psi s ^ 2) - 1 by ring, pow_succ, hq_eq]; ring
  rw [hrewrite]; nlinarith

private theorem abs_sub_deriv_mul_le_half_sq {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Set.Icc a b, |f'' t| ≤ M) :
    |f b - f a - f' a * (b - a)| ≤ M / 2 * (b - a) ^ 2 := by
  have upper : ∀ (g g' g'' : ℝ → ℝ),
      (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) →
      (∀ t ∈ Set.Icc a b, g'' t ≤ M) → g b - g a - g' a * (b - a) ≤ M / 2 * (b - a) ^ 2 := by
    intro g g' g'' hg hg' hgM
    let u : ℝ → ℝ := fun t => g' t - g' a - M * (t - a)
    have hu_deriv : ∀ t, HasDerivAt u (g'' t - M) t := fun t => by
      convert ((hg' t).sub_const (g' a)).sub (((hasDerivAt_id t).sub_const a).const_mul M) using 1
      · ext s; dsimp [u]
      · ring
    have hu_nonpos : ∀ t ∈ Set.Icc a b, u t ≤ 0 := fun t ht => by
      have hm := image_sub_le_of_hasDerivAt_le (C := 0) ht.1 hu_deriv fun s hs => by
        linarith [hgM s ⟨hs.1, hs.2.trans ht.2⟩]
      linarith [show u a = 0 by simp [u]]
    let U : ℝ → ℝ := fun t => g t - g a - g' a * (t - a) - M / 2 * (t - a) ^ 2
    have hU_deriv : ∀ t, HasDerivAt U (u t) t := fun t => by
      have hlin := ((hasDerivAt_id t).sub_const a).const_mul (g' a)
      have hquad := (hasDerivAt_sq_fn ((hasDerivAt_id t).sub_const a)).const_mul (M / 2)
      convert (((hg t).sub_const (g a)).sub hlin).sub hquad using 1
      · ext s; dsimp [U]
      · dsimp [u]; ring
    have hU_le := image_sub_le_of_hasDerivAt_le (C := 0) hab hU_deriv hu_nonpos
    have hUa : U a = 0 := by simp [U]
    rw [hUa, sub_zero, zero_mul] at hU_le; dsimp [U] at hU_le; linarith
  rw [abs_le]; refine ⟨?_, upper f f' f'' hf hf' fun t ht => (le_abs_self _).trans (hM t ht)⟩
  linarith [upper (fun t => -f t) (fun t => -f' t) (fun t => -f'' t)
    (fun t => (hf t).neg) (fun t => (hf' t).neg) (fun t ht => (neg_le_abs _).trans (hM t ht))]

/-! ### 2. Asymptotic bounds on $\Psi$ -/

/-- Sharper lower integral bound $\int_0^{\sqrt{\log u} - 1/2} e^{t^2}\,dt \le u$ for $u \ge e$. -/
theorem integral_exp_sq_half_sub_le_of_exp_one_le {u : ℝ} (hu : Real.exp 1 ≤ u) :
    (∫ t in (0 : ℝ)..(Real.sqrt (Real.log u) - 1 / 2), Real.exp (t ^ 2)) ≤ u := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hlog : 1 ≤ Real.log u := by simpa using Real.log_le_log (Real.exp_pos 1) hu
  set s := Real.sqrt (Real.log u)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hlog
  have hs_sq : s ^ 2 = Real.log u := Real.sq_sqrt (by linarith)
  have hcont : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : 0 ≤ s - 1 / 2) (hcont.intervalIntegrable _ _)
    ((continuous_const (y := Real.exp ((s - 1 / 2) ^ 2))).intervalIntegrable _ _)
    fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc
    (∫ t in (0 : ℝ)..(s - 1 / 2), Real.exp (t ^ 2))
        ≤ Real.exp (s - 1 / 4) * Real.exp ((s - 1 / 2) ^ 2) :=
      hint.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s - 1 / 4)])
        (Real.exp_pos _).le)
    _ = u := by rw [← Real.exp_add]; ring_nf; rw [hs_sq, Real.exp_log hu_pos]

/-- Lower integral estimate $\int_0^{\sqrt{\log u} - 1} e^{t^2}\,dt \le u$ for $u \ge e$. -/
theorem integral_exp_sq_le_of_exp_one_le {u : ℝ} (hu : Real.exp 1 ≤ u) :
    (∫ t in (0 : ℝ)..(Real.sqrt (Real.log u) - 1), Real.exp (t ^ 2)) ≤ u := by
  have hs : 1 ≤ Real.sqrt (Real.log u) :=
    Real.one_le_sqrt.mpr (by simpa using Real.log_le_log (Real.exp_pos 1) hu)
  have hcont : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := Real.sqrt (Real.log u) - 1) (c := Real.sqrt (Real.log u) - 1 / 2)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have htail : 0 ≤ ∫ t in (Real.sqrt (Real.log u) - 1)..(Real.sqrt (Real.log u) - 1 / 2),
      Real.exp (t ^ 2) := intervalIntegral.integral_nonneg (by linarith) fun t _ =>
    (Real.exp_pos _).le
  linarith [integral_exp_sq_half_sub_le_of_exp_one_le hu]

/-- Upper integral estimate $u \le \int_0^{\sqrt{\log u} + 1} e^{t^2}\,dt$ for $u \ge e$. -/
theorem le_integral_exp_sq_of_exp_one_le {u : ℝ} (hu : Real.exp 1 ≤ u) :
    u ≤ ∫ t in (0 : ℝ)..(Real.sqrt (Real.log u) + 1), Real.exp (t ^ 2) := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hlog : 1 ≤ Real.log u := by simpa using Real.log_le_log (Real.exp_pos 1) hu
  set s := Real.sqrt (Real.log u)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = Real.log u := Real.sq_sqrt (by linarith)
  have hcont : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := s) (c := s + 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : s ≤ s + 1) ((continuous_const (y := u)).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) fun t ht => by
      rw [← Real.exp_log hu_pos, ← hs_sq]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1, hs0])
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hs0
    fun t _ => (Real.exp_pos (t ^ 2)).le, show u ≤ ∫ t in s..(s + 1), Real.exp (t ^ 2) by
      simpa using hm]

/-- Two-sided Gaussian-type integral bounds for $u \ge e$. -/
theorem integral_exp_sq_bounds {u : ℝ} (hu : Real.exp 1 ≤ u) :
    (∫ t in (0 : ℝ)..(Real.sqrt (Real.log u) - 1), Real.exp (t ^ 2)) ≤ u ∧
      u ≤ ∫ t in (0 : ℝ)..(Real.sqrt (Real.log u) + 1), Real.exp (t ^ 2) :=
  ⟨integral_exp_sq_le_of_exp_one_le hu, le_integral_exp_sq_of_exp_one_le hu⟩

/-- Sharper lower bound $\sqrt{\frac{\log (\sqrt{3} x)}{3}} - \frac{1}{2 \sqrt{3}} \le \Psi(x)$
for $x \ge e / \sqrt{3}$. -/
theorem psi_lower_bound_sharper {x : ℝ} (hx : Real.exp 1 / Real.sqrt 3 ≤ x) :
    Real.sqrt (Real.log (Real.sqrt 3 * x) / 3) - 1 / (2 * Real.sqrt 3) ≤ psi x := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu : Real.exp 1 ≤ Real.sqrt 3 * x := by
    have := mul_le_mul_of_nonneg_left hx hs3_pos.le; rwa [mul_div_cancel₀ _ hs3_pos.ne'] at this
  have hlog_u : 1 ≤ Real.log (Real.sqrt 3 * x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hu
  rw [le_psi_iff, psiInv_eq_inv_sqrt_three_mul_integral, show Real.sqrt 3 *
      (Real.sqrt (Real.log (Real.sqrt 3 * x) / 3) - 1 / (2 * Real.sqrt 3)) =
      Real.sqrt (Real.log (Real.sqrt 3 * x)) - 1 / 2 by
    rw [Real.sqrt_div (by linarith)]; field_simp [hs3_pos.ne']]
  simpa [inv_mul_cancel_left₀ hs3_pos.ne'] using mul_le_mul_of_nonneg_left
    (integral_exp_sq_half_sub_le_of_exp_one_le hu) (inv_nonneg.mpr hs3_pos.le)

/-- Lower bound $\sqrt{\frac{\log (\sqrt{3} x)}{3}} - \frac{1}{\sqrt{3}} \le \Psi(x)$ for
$x \ge e$. -/
theorem psi_lower_bound {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Real.sqrt (Real.log (Real.sqrt 3 * x) / 3) - 1 / Real.sqrt 3 ≤ psi x := by
  have hs3_gt_one : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  linarith [psi_lower_bound_sharper ((div_le_self (Real.exp_pos 1).le hs3_gt_one.le).trans hx),
    div_le_div_of_nonneg_left zero_le_one hs3_pos (by linarith : Real.sqrt 3 ≤ 2 * Real.sqrt 3)]

/-- Upper bound $\Psi(x) \le \sqrt{\frac{\log (\sqrt{3} x)}{3}} + \frac{1}{\sqrt{3}}$ for
$x \ge e$. -/
theorem psi_upper_bound {x : ℝ} (hx : Real.exp 1 ≤ x) :
    psi x ≤ Real.sqrt (Real.log (Real.sqrt 3 * x) / 3) + 1 / Real.sqrt 3 := by
  have hs3_gt_one : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  have hu : Real.exp 1 ≤ Real.sqrt 3 * x := by nlinarith [Real.exp_pos 1]
  have hlog_u : 1 ≤ Real.log (Real.sqrt 3 * x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hu
  rw [psi_le_iff, psiInv_eq_inv_sqrt_three_mul_integral, show Real.sqrt 3 *
      (Real.sqrt (Real.log (Real.sqrt 3 * x) / 3) + 1 / Real.sqrt 3) =
      Real.sqrt (Real.log (Real.sqrt 3 * x)) + 1 by
    rw [Real.sqrt_div (by linarith)]; field_simp [hs3_pos.ne']]
  simpa [inv_mul_cancel_left₀ hs3_pos.ne'] using mul_le_mul_of_nonneg_left
    (le_integral_exp_sq_of_exp_one_le hu) (inv_nonneg.mpr hs3_pos.le)

/-- Two-sided asymptotic interval for $\Psi(x)$ for all $x \ge e$. -/
theorem psi_mem_Icc {x : ℝ} (hx : Real.exp 1 ≤ x) :
    psi x ∈ Set.Icc (Real.sqrt (Real.log (Real.sqrt 3 * x) / 3) - 1 / Real.sqrt 3)
      (Real.sqrt (Real.log (Real.sqrt 3 * x) / 3) + 1 / Real.sqrt 3) :=
  ⟨psi_lower_bound hx, psi_upper_bound hx⟩

/-! ### 3. Algorithm parameters and trajectory sequences -/

private theorem exp_div_lt_of_le {a m k N : ℕ} (hk : 0 < k) (haN : a ≤ N)
    (h : (2.7182818286 : ℝ) ^ m < (a : ℝ) ^ k) :
    Real.exp ((m : ℝ) / (k : ℝ)) < (N : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpow_eq : Real.exp ((m : ℝ) / (k : ℝ)) ^ k = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_cancel₀ _ hk_ne, mul_one]
  have hlt : Real.exp 1 ^ m < (a : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using h
    · exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hm.ne').trans h
  have ha : Real.exp ((m : ℝ) / (k : ℝ)) < (a : ℝ) := by
    by_contra! hge
    exact (hlt.trans_le (hpow_eq ▸ pow_le_pow_left₀ (Nat.cast_nonneg a) hge k)).false
  exact ha.trans_le (by exact_mod_cast haN)

private theorem log_ge_of_ceil_exp {C : ℝ} {N : ℕ} (h : Nat.ceil (Real.exp C) ≤ N) :
    C ≤ Real.log (N : ℝ) := by
  simpa using Real.log_le_log (Real.exp_pos C) ((Nat.le_ceil _).trans (by exact_mod_cast h))

/-- Upper bound $\beta_0 = 1 / 100$ on the step-count exponent $\beta$. -/
noncomputable def betaZero : ℝ := 1 / 100
theorem betaZero_def : betaZero = 1 / 100 := rfl
theorem betaZero_pos : 0 < betaZero := by norm_num [betaZero]
theorem betaZero_lt_one : betaZero < 1 := by norm_num [betaZero]

/-- Step-size parameter $\sigma = 1 / (\log N)^2$. -/
noncomputable def sigmaParam (N : ℕ) : ℝ := 1 / (Real.log (N : ℝ)) ^ 2
theorem sigmaParam_def (N : ℕ) : sigmaParam N = 1 / (Real.log (N : ℝ)) ^ 2 := rfl
theorem sigmaParam_nonneg (N : ℕ) : 0 ≤ sigmaParam N := by unfold sigmaParam; positivity
theorem sigmaParam_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sigmaParam N := by
  unfold sigmaParam
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  positivity

private theorem one_lt_log_nat {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log (N : ℝ) := by
  simpa using Real.log_lt_log (Real.exp_pos 1)
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN))

theorem sigmaParam_lt_one {N : ℕ} (hN : 3 ≤ N) : sigmaParam N < 1 := by
  unfold sigmaParam; have hlog := one_lt_log_nat hN; rw [div_lt_one (by positivity)]; nlinarith

/-- For $N \ge 6$, $\sigma \le 1 / 3$. -/
theorem sigmaParam_le_inv_three {N : ℕ} (hN : 6 ≤ N) : sigmaParam N ≤ 1 / 3 := by
  have hexp := exp_div_lt_of_le (a := 6) (m := 7) (k := 4) (by decide) hN (by norm_num)
  have hlog : (7 / 4 : ℝ) < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp
  unfold sigmaParam; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

/-- For $N \ge 33$, $6 \sigma \le 1 / 2$ (equivalently $\sigma \le 1 / 12$). -/
theorem six_mul_sigmaParam_le_half {N : ℕ} (hN : 33 ≤ N) : 6 * sigmaParam N ≤ 1 / 2 := by
  have hexp := exp_div_lt_of_le (a := 33) (m := 139) (k := 40) (by decide) hN (by norm_num)
  have hlog : (139 / 40 : ℝ) < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp
  have hsq : 12 < (Real.log (N : ℝ)) ^ 2 := by nlinarith
  unfold sigmaParam; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith

theorem sqrt_sigmaParam {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (sigmaParam N) = 1 / Real.log (N : ℝ) := by
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  rw [sigmaParam_def, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hlog.le]

theorem rpow_quarter_sigmaParam {N : ℕ} (hN : 2 ≤ N) :
    (sigmaParam N) ^ (1 / 4 : ℝ) = 1 / Real.sqrt (Real.log (N : ℝ)) := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
    Real.rpow_mul (sigmaParam_nonneg N), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    sqrt_sigmaParam hN, Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem rpow_five_quarters_sigmaParam {N : ℕ} (hN : 2 ≤ N) :
    (sigmaParam N) ^ (5 / 4 : ℝ) = sigmaParam N / Real.sqrt (Real.log (N : ℝ)) := by
  rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (sigmaParam_pos hN),
    Real.rpow_one, rpow_quarter_sigmaParam hN, mul_one_div]

/-- Sampling probability parameter $p = \sigma / \sqrt{N} = 1 / (\sqrt{N} \log^2 N)$. -/
noncomputable def probParam (N : ℕ) : ℝ := sigmaParam N / Real.sqrt (N : ℝ)
theorem probParam_def (N : ℕ) : probParam N = sigmaParam N / Real.sqrt (N : ℝ) := rfl
theorem probParam_eq_inv_sqrt_mul_sq_log (N : ℕ) :
    probParam N = 1 / (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  unfold probParam sigmaParam; ring
theorem probParam_nonneg (N : ℕ) : 0 ≤ probParam N :=
  div_nonneg (sigmaParam_nonneg N) (Real.sqrt_nonneg _)
theorem probParam_pos {N : ℕ} (hN : 2 ≤ N) : 0 < probParam N :=
  div_pos (sigmaParam_pos hN) (Real.sqrt_pos.mpr (by positivity))
theorem probParam_lt_one {N : ℕ} (hN : 3 ≤ N) : probParam N < 1 := by
  unfold probParam
  have hsqrt : 1 < Real.sqrt (N : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  rw [div_lt_one (by linarith)]; linarith [sigmaParam_lt_one hN]
theorem probParam_le_one {N : ℕ} (hN : 3 ≤ N) : probParam N ≤ 1 := (probParam_lt_one hN).le
theorem probParam_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    probParam N * Real.sqrt (N : ℝ) = sigmaParam N :=
  div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN))

/-- Total number of nibble iterations $I = \lceil N^\beta \rceil$. -/
noncomputable def stepCount (β : ℝ) (N : ℕ) : ℕ := Nat.ceil ((N : ℝ) ^ β)
theorem stepCount_def (β : ℝ) (N : ℕ) : stepCount β N = Nat.ceil ((N : ℝ) ^ β) := rfl
theorem stepCount_pos (β : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < stepCount β N :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) β)
theorem rpow_le_stepCount (β : ℝ) (N : ℕ) : (N : ℝ) ^ β ≤ (stepCount β N : ℝ) := Nat.le_ceil _
theorem stepCount_lt_rpow_add_one (β : ℝ) (N : ℕ) : (stepCount β N : ℝ) < (N : ℝ) ^ β + 1 :=
  Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) β)
theorem stepCount_le_two_mul_rpow {β : ℝ} {N : ℕ} (hβ : 0 ≤ β) (hN : 1 ≤ N) :
    (stepCount β N : ℝ) ≤ 2 * (N : ℝ) ^ β := by
  linarith [Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)) hβ,
    stepCount_lt_rpow_add_one β N]
theorem stepCount_le_self {β : ℝ} {N : ℕ} (hβ : β ≤ 1) (hN : 1 ≤ N) : stepCount β N ≤ N := by
  rw [stepCount_def, Nat.ceil_le]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hβ).trans_eq (Real.rpow_one _)

/-- Open-edge density trajectory $q_i = e^{-3 \Psi(i \sigma)^2} = \Psi'(i \sigma)$. -/
noncomputable def qTraj (N i : ℕ) : ℝ := Real.exp (-3 * psi ((i : ℝ) * sigmaParam N) ^ 2)
theorem qTraj_def (N i : ℕ) : qTraj N i = Real.exp (-3 * psi ((i : ℝ) * sigmaParam N) ^ 2) := rfl
theorem qTraj_eq_psiDeriv1 (N i : ℕ) : qTraj N i = psiDeriv1 ((i : ℝ) * sigmaParam N) := rfl
theorem qTraj_eq_deriv_psi (N i : ℕ) : qTraj N i = deriv psi ((i : ℝ) * sigmaParam N) :=
  (deriv_psi ((i : ℝ) * sigmaParam N)).symm
@[simp] theorem qTraj_zero (N : ℕ) : qTraj N 0 = 1 := by simp [qTraj]

/-- Chosen-edge normalized density trajectory $\pi_i = \sigma + \sum_{j = 0}^{i - 1} \sigma q_j$. -/
noncomputable def piTraj (N i : ℕ) : ℝ :=
  sigmaParam N + ∑ j ∈ Finset.range i, sigmaParam N * qTraj N j
theorem piTraj_def (N i : ℕ) :
    piTraj N i = sigmaParam N + ∑ j ∈ Finset.range i, sigmaParam N * qTraj N j := rfl
@[simp] theorem piTraj_zero (N : ℕ) : piTraj N 0 = sigmaParam N := by simp [piTraj]
theorem piTraj_succ (N i : ℕ) : piTraj N (i + 1) = piTraj N i + sigmaParam N * qTraj N i := by
  rw [piTraj_def, Finset.sum_range_succ, ← add_assoc, ← piTraj_def]
theorem piTraj_succ_sub (N i : ℕ) : piTraj N (i + 1) - piTraj N i = sigmaParam N * qTraj N i := by
  linarith [piTraj_succ N i]
theorem piTraj_sub_sigmaParam (N i : ℕ) :
    piTraj N i - sigmaParam N = ∑ j ∈ Finset.range i, sigmaParam N * qTraj N j := by
  unfold piTraj; ring
theorem probParam_sum_qTraj_eq (N I : ℕ) :
    probParam N * (∑ i ∈ Finset.range I, qTraj N i) =
      (piTraj N I - sigmaParam N) / Real.sqrt (N : ℝ) := by
  rw [piTraj_sub_sigmaParam, ← Finset.mul_sum, probParam_def, div_mul_eq_mul_div]

/-- Auxiliary edge-removal stabilization probability
$\hat{p}_{e,i} = 1 - (1 - p)^{\max\{6 \sqrt{N} q_i (\pi_i + \sqrt{\sigma}) - |\hat{S}_i(e)|, 0\}}$,
parameterized by `sHatCard = |\hat{S}_i(e)|`. -/
noncomputable def pHatParam (N i sHatCard : ℕ) : ℝ :=
  1 - (1 - probParam N) ^
    max (6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) -
      (sHatCard : ℝ)) 0
theorem pHatParam_def (N i sHatCard : ℕ) :
    pHatParam N i sHatCard =
      1 - (1 - probParam N) ^
        max (6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) -
          (sHatCard : ℝ)) 0 := rfl

/-- Exact stabilization identity
$(1 - p)^{|\hat{S}_i(e)|} (1 - \hat{p}_{e,i}) = (1 - p)^{6 \sqrt{N} q_i (\pi_i + \sqrt{\sigma})}$
whenever $|\hat{S}_i(e)| \le 6 \sqrt{N} q_i (\pi_i + \sqrt{\sigma})$ and $N \ge 3$. -/
theorem one_sub_pHatParam_mul_pow {N i sHatCard : ℕ} (hN : 3 ≤ N)
    (hs : (sHatCard : ℝ) ≤
      6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N))) :
    (1 - probParam N) ^ sHatCard * (1 - pHatParam N i sHatCard) =
      (1 - probParam N) ^
        (6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N))) := by
  rw [pHatParam_def, sub_sub_cancel, max_eq_left (sub_nonneg.mpr hs), ← Real.rpow_natCast,
    ← Real.rpow_add (sub_pos.mpr (probParam_lt_one hN))]
  congr 1; ring

/-- Final bipartite link edge density $\rho = \sqrt{\frac{\beta \log N}{3 N}}$. -/
noncomputable def rhoParam (β : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (β * Real.log (N : ℝ) / (3 * (N : ℝ)))
theorem rhoParam_def (β : ℝ) (N : ℕ) :
    rhoParam β N = Real.sqrt (β * Real.log (N : ℝ) / (3 * (N : ℝ))) := rfl
theorem rhoParam_nonneg (β : ℝ) (N : ℕ) : 0 ≤ rhoParam β N := Real.sqrt_nonneg _
theorem rhoParam_pos {β : ℝ} {N : ℕ} (hβ : 0 < β) (hN : 2 ≤ N) : 0 < rhoParam β N := by
  unfold rhoParam
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hNpos : 0 < (N : ℝ) := by positivity
  exact Real.sqrt_pos.mpr (by positivity)

/-- Pseudorandomness set-size threshold $s = n \sigma^4 q_I^2$. -/
noncomputable def sParam (n : ℝ) (N I : ℕ) : ℝ := n * (sigmaParam N) ^ 4 * (qTraj N I) ^ 2
theorem sParam_def (n : ℝ) (N I : ℕ) : sParam n N I = n * (sigmaParam N) ^ 4 * (qTraj N I) ^ 2 :=
  rfl

/-- Pseudorandomness set-size threshold specialized to $I = \lceil N^\beta \rceil$. -/
noncomputable def sParamBeta (β n : ℝ) (N : ℕ) : ℝ := sParam n N (stepCount β N)
theorem sParamBeta_def (β n : ℝ) (N : ℕ) : sParamBeta β n N = sParam n N (stepCount β N) := rfl

/-- Lower-tail discount sequence $\tau_i = 1 - \frac{\delta \pi_i}{2 \pi_I}$. -/
noncomputable def tauTraj (δ : ℝ) (N I i : ℕ) : ℝ := 1 - δ * piTraj N i / (2 * piTraj N I)
theorem tauTraj_def (δ : ℝ) (N I i : ℕ) :
    tauTraj δ N I i = 1 - δ * piTraj N i / (2 * piTraj N I) := rfl
theorem tauTraj_sub_succ (δ : ℝ) (N I i : ℕ) :
    tauTraj δ N I i - tauTraj δ N I (i + 1) =
      δ * (sigmaParam N * qTraj N i) / (2 * piTraj N I) := by
  unfold tauTraj
  rw [show 1 - δ * piTraj N i / (2 * piTraj N I) - (1 - δ * piTraj N (i + 1) / (2 * piTraj N I)) =
    δ * (piTraj N (i + 1) - piTraj N i) / (2 * piTraj N I) by ring, piTraj_succ_sub]

/-! ### 4. Trajectory bounds on $q_i$, $\pi_i$, and $\tau_i$ -/

/-- Open-edge trajectory positivity: $q_i > 0$ for all $N, i \in \mathbb{N}$. -/
theorem qTraj_pos (N i : ℕ) : 0 < qTraj N i := Real.exp_pos _
theorem qTraj_nonneg (N i : ℕ) : 0 ≤ qTraj N i := (qTraj_pos N i).le
theorem qTraj_le_one (N i : ℕ) : qTraj N i ≤ 1 := psiDeriv1_le_one _
theorem qTraj_mem_Icc (N i : ℕ) : qTraj N i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨qTraj_nonneg N i, qTraj_le_one N i⟩

/-- `qTraj N` is antitone in $i$ for every $N \in \mathbb{N}$. -/
theorem antitone_qTraj (N : ℕ) : Antitone (qTraj N) := fun i j hij =>
  antitoneOn_psiDeriv1 (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg i) (sigmaParam_nonneg N)))
    (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg j) (sigmaParam_nonneg N)))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (sigmaParam_nonneg N))

/-- `qTraj N` is strictly decreasing in $i$ for $N \ge 2$. -/
theorem strictAnti_qTraj {N : ℕ} (hN : 2 ≤ N) : StrictAnti (qTraj N) := fun i j hij => by
  unfold qTraj; apply Real.exp_lt_exp.mpr
  have hσ : 0 < sigmaParam N := sigmaParam_pos hN
  have hlt : (i : ℝ) * sigmaParam N < (j : ℝ) * sigmaParam N :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) hσ
  nlinarith [psi_nonneg_iff.mpr (mul_nonneg (Nat.cast_nonneg i) hσ.le), strictMono_psi hlt]

theorem sParam_pos {n : ℝ} {N : ℕ} (hn : 0 < n) (hN : 2 ≤ N) (I : ℕ) : 0 < sParam n N I := by
  unfold sParam; have := sigmaParam_pos hN; have := qTraj_pos N I; positivity
theorem sParamBeta_pos (β : ℝ) {n : ℝ} {N : ℕ} (hn : 0 < n) (hN : 2 ≤ N) :
    0 < sParamBeta β n N := sParam_pos hn hN (stepCount β N)

/-- `piTraj N` is monotone nondecreasing in $i$. -/
theorem monotone_piTraj (N : ℕ) : Monotone (piTraj N) :=
  monotone_nat_of_le_succ fun i => by
    rw [piTraj_succ]; linarith [mul_nonneg (sigmaParam_nonneg N) (qTraj_nonneg N i)]

/-- `piTraj N` is strictly increasing in $i$ for $N \ge 2$. -/
theorem strictMono_piTraj {N : ℕ} (hN : 2 ≤ N) : StrictMono (piTraj N) :=
  strictMono_nat_of_lt_succ fun i => by
    rw [piTraj_succ]; linarith [mul_pos (sigmaParam_pos hN) (qTraj_pos N i)]

theorem piTraj_nonneg (N i : ℕ) : 0 ≤ piTraj N i :=
  (sigmaParam_nonneg N).trans (piTraj_zero N ▸ monotone_piTraj N (Nat.zero_le i))
theorem piTraj_pos {N : ℕ} (hN : 2 ≤ N) (i : ℕ) : 0 < piTraj N i :=
  (sigmaParam_pos hN).trans_le (piTraj_zero N ▸ monotone_piTraj N (Nat.zero_le i))

@[simp]
theorem tauTraj_self {δ : ℝ} {N : ℕ} (hN : 2 ≤ N) (I : ℕ) : tauTraj δ N I I = 1 - δ / 2 := by
  unfold tauTraj; have hpi := (piTraj_pos hN I).ne'; field_simp [hpi]

theorem tauTraj_le_one {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hN : 2 ≤ N) (I i : ℕ) :
    tauTraj δ N I i ≤ 1 := by
  unfold tauTraj
  linarith [div_nonneg (mul_nonneg hδ (piTraj_nonneg N i))
    (mul_pos two_pos (piTraj_pos hN I)).le]

theorem one_sub_half_le_tauTraj {δ : ℝ} {N I i : ℕ} (hδ : 0 ≤ δ) (hN : 2 ≤ N) (hi : i ≤ I) :
    1 - δ / 2 ≤ tauTraj δ N I i := by
  unfold tauTraj
  have hpiI : 0 < piTraj N I := piTraj_pos hN I
  have hdiv : δ * piTraj N i / (2 * piTraj N I) ≤ δ * piTraj N I / (2 * piTraj N I) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (monotone_piTraj N hi) hδ)
      (by positivity)
  linarith [show δ * piTraj N I / (2 * piTraj N I) = δ / 2 by field_simp [hpiI.ne']]

theorem half_le_tauTraj {δ : ℝ} {N I i : ℕ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hN : 2 ≤ N) (hi : i ≤ I) : 1 / 2 ≤ tauTraj δ N I i := by
  linarith [one_sub_half_le_tauTraj hδ0 hN hi]

theorem antitone_tauTraj {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hN : 2 ≤ N) (I : ℕ) :
    Antitone (tauTraj δ N I) := fun _ _ hij => by
  unfold tauTraj
  linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (monotone_piTraj N hij) hδ)
    (mul_pos two_pos (piTraj_pos hN I)).le]

private theorem psi_step_bounds (N j : ℕ) :
    sigmaParam N * qTraj N (j + 1) ≤
      psi (((j + 1 : ℕ) : ℝ) * sigmaParam N) - psi ((j : ℝ) * sigmaParam N) ∧
    psi (((j + 1 : ℕ) : ℝ) * sigmaParam N) - psi ((j : ℝ) * sigmaParam N) ≤
      sigmaParam N * qTraj N j := by
  set σ := sigmaParam N
  have hσ : 0 ≤ σ := sigmaParam_nonneg N
  set a := (j : ℝ) * σ
  set b := ((j + 1 : ℕ) : ℝ) * σ
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg j) hσ
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hσ
  have hba : b - a = σ := by dsimp [a, b]; push_cast; ring
  have hlow := mul_sub_le_image_sub_of_le_hasDerivAt (C := qTraj N (j + 1)) hab hasDerivAt_psi
    fun s hs => antitoneOn_psiDeriv1 (Set.mem_Ici.mpr (ha0.trans hs.1))
      (Set.mem_Ici.mpr (ha0.trans hab)) hs.2
  have hhigh := image_sub_le_of_hasDerivAt_le (C := qTraj N j) hab hasDerivAt_psi
    fun s hs => antitoneOn_psiDeriv1 (Set.mem_Ici.mpr ha0)
      (Set.mem_Ici.mpr (ha0.trans hs.1)) hs.1
  rw [hba, mul_comm] at hlow hhigh; exact ⟨hlow, hhigh⟩

/-- Lower Euler-quadrature bound $\sigma \le \pi_i - \Psi(i \sigma)$ for $N, i \in \mathbb{N}$. -/
theorem sigmaParam_le_piTraj_sub_psi (N i : ℕ) :
    sigmaParam N ≤ piTraj N i - psi ((i : ℝ) * sigmaParam N) := by
  have htele : ∑ j ∈ Finset.range i,
      (psi (((j + 1 : ℕ) : ℝ) * sigmaParam N) - psi ((j : ℝ) * sigmaParam N)) =
      psi ((i : ℝ) * sigmaParam N) := by
    simpa [psi_zero] using Finset.sum_range_sub (fun k : ℕ => psi ((k : ℝ) * sigmaParam N)) i
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range i) => (psi_step_bounds N j).2
  rw [htele] at hsum; unfold piTraj; linarith

/-- Upper Euler-quadrature bound $\pi_i - \Psi(i \sigma) \le 2 \sigma$ for $N, i \in \mathbb{N}$. -/
theorem piTraj_sub_psi_le_two_mul_sigmaParam (N i : ℕ) :
    piTraj N i - psi ((i : ℝ) * sigmaParam N) ≤ 2 * sigmaParam N := by
  have htele : ∑ j ∈ Finset.range i,
      (psi (((j + 1 : ℕ) : ℝ) * sigmaParam N) - psi ((j : ℝ) * sigmaParam N)) =
      psi ((i : ℝ) * sigmaParam N) := by
    simpa [psi_zero] using Finset.sum_range_sub (fun k : ℕ => psi ((k : ℝ) * sigmaParam N)) i
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range i) => (psi_step_bounds N j).1
  rw [htele] at hsum
  have hshift : (∑ j ∈ Finset.range i, sigmaParam N * qTraj N j) + sigmaParam N * qTraj N i =
      sigmaParam N * qTraj N 0 + ∑ j ∈ Finset.range i, sigmaParam N * qTraj N (j + 1) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ' (fun j => sigmaParam N * qTraj N j) i,
      add_comm]
  rw [qTraj_zero, mul_one] at hshift; unfold piTraj
  linarith [mul_nonneg (sigmaParam_nonneg N) (qTraj_nonneg N i)]

/-- Two-sided Euler-quadrature bound $\pi_i - \Psi(i \sigma) \in [\sigma, 2 \sigma]$. -/
theorem piTraj_sub_psi_mem_Icc (N i : ℕ) :
    piTraj N i - psi ((i : ℝ) * sigmaParam N) ∈ Set.Icc (sigmaParam N) (2 * sigmaParam N) :=
  ⟨sigmaParam_le_piTraj_sub_psi N i, piTraj_sub_psi_le_two_mul_sigmaParam N i⟩

/-- Shifted trajectory comparison $\Psi((i + 1) \sigma) \le \pi_i$. -/
theorem psi_succ_le_piTraj (N i : ℕ) :
    psi (((i + 1 : ℕ) : ℝ) * sigmaParam N) ≤ piTraj N i := by
  linarith [sigmaParam_le_piTraj_sub_psi N (i + 1), piTraj_succ N i,
    mul_le_of_le_one_right (sigmaParam_nonneg N) (qTraj_le_one N i)]

/-- Uniform bound $\sqrt{\sigma} \pi_i \le 1$ for $\beta \le 1$, $N \ge 27$, and
$i \le \lceil N^\beta \rceil$. -/
theorem sqrt_sigmaParam_mul_piTraj_le_one {β : ℝ} {N i : ℕ}
    (hβ : β ≤ 1) (hN : 27 ≤ N) (hi : i ≤ stepCount β N) :
    Real.sqrt (sigmaParam N) * piTraj N i ≤ 1 := by
  have hexp3 := exp_div_lt_of_le (a := 27) (m := 3) (k := 1) (by decide) hN (by norm_num)
  set L := Real.log (N : ℝ)
  have hL : 3 < L := by simpa [L] using Real.log_lt_log (Real.exp_pos _) hexp3
  have hσ0 : 0 ≤ sigmaParam N := sigmaParam_nonneg N
  have hσ : sigmaParam N < 1 / 9 :=
    one_div_lt_one_div_of_lt (by norm_num) (by nlinarith : (9 : ℝ) < L ^ 2)
  set I := stepCount β N
  have hI_le_N : (I : ℝ) ≤ (N : ℝ) := by exact_mod_cast stepCount_le_self hβ (by omega)
  have hpiI_le_L : piTraj N I ≤ L := by
    have hpi_psi := piTraj_sub_psi_le_two_mul_sigmaParam N I
    by_cases hx : (I : ℝ) * sigmaParam N ≤ Real.exp 1
    · linarith [(psi_le_self_of_nonneg (mul_nonneg (Nat.cast_nonneg I) hσ0)).trans hx,
        Real.exp_one_lt_d9]
    · push Not at hx
      have hs3_lt_2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hs3_gt_1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have harg_le_N : Real.sqrt 3 * ((I : ℝ) * sigmaParam N) ≤ (N : ℝ) := by
        nlinarith [mul_le_mul hI_le_N hσ.le hσ0 (Nat.cast_nonneg N), Nat.cast_nonneg (α := ℝ) N]
      have hlog_le : Real.log (Real.sqrt 3 * ((I : ℝ) * sigmaParam N)) ≤ L :=
        Real.log_le_log (by nlinarith [Real.exp_pos 1]) harg_le_N
      have hsq := Real.sqrt_le_sqrt (by linarith :
        Real.log (Real.sqrt 3 * ((I : ℝ) * sigmaParam N)) / 3 ≤ L / 3)
      have hamgm : Real.sqrt (L / 3) ≤ L / 6 + 1 / 2 := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ L / 3), sq_nonneg (Real.sqrt (L / 3) - 1)]
      linarith [psi_upper_bound hx.le, hsq.trans hamgm,
        (div_lt_one (by linarith : (0 : ℝ) < Real.sqrt 3)).mpr hs3_gt_1]
  rw [sqrt_sigmaParam (by omega)]
  exact (mul_le_mul_of_nonneg_left ((monotone_piTraj N hi).trans hpiI_le_L)
    (by positivity)).trans_eq (one_div_mul_cancel (by linarith))

private theorem exp_neg_three_sq_mul_bounds (y : ℝ) :
    Real.exp (-3 * y ^ 2) * y ≤ 3 / 10 ∧ Real.exp (-3 * y ^ 2) * y ^ 2 ≤ 1 / 7 := by
  have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 3 * y ^ 2)
  have heq : Real.exp (-3 * y ^ 2) * Real.exp (3 * y ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  refine ⟨?_, ?_⟩
  · have hsos : 10 / 3 * y ≤ 1 + 3 * y ^ 2 + (3 * y ^ 2) ^ 2 / 2 := by
      nlinarith [sq_nonneg (y ^ 2 - 2 / 9), sq_nonneg (y - 1 / 3)]
    have h2 := mul_le_mul_of_nonneg_left (hsos.trans hquad) (Real.exp_pos (-3 * y ^ 2)).le
    rw [heq] at h2; linarith
  · have hsos : 7 * y ^ 2 ≤ 1 + 3 * y ^ 2 + (3 * y ^ 2) ^ 2 / 2 := by
      nlinarith [sq_nonneg (y ^ 2 - 4 / 9)]
    have h2 := mul_le_mul_of_nonneg_left (hsos.trans hquad) (Real.exp_pos (-3 * y ^ 2)).le
    rw [heq] at h2; linarith

/-- Product bound $q_i \pi_i \le 1$ for all $N \ge 6$ and $i \in \mathbb{N}$. -/
theorem qTraj_mul_piTraj_le_one {N : ℕ} (hN : 6 ≤ N) (i : ℕ) :
    qTraj N i * piTraj N i ≤ 1 := by
  set y := psi ((i : ℝ) * sigmaParam N)
  have hpi : piTraj N i ≤ y + 2 * sigmaParam N := by
    linarith [piTraj_sub_psi_le_two_mul_sigmaParam N i]
  have h1 := mul_le_mul_of_nonneg_left hpi (qTraj_nonneg N i)
  have h2 : qTraj N i * (y + 2 * sigmaParam N) =
      Real.exp (-3 * y ^ 2) * y + 2 * sigmaParam N * qTraj N i := by unfold qTraj; ring
  nlinarith [(exp_neg_three_sq_mul_bounds y).1, sigmaParam_le_inv_three hN, qTraj_le_one N i,
    sigmaParam_nonneg N, qTraj_nonneg N i]

/-- Product bound $q_i \pi_i^2 \le 1$ for all $N \ge 6$ and $i \in \mathbb{N}$. -/
theorem qTraj_mul_piTraj_sq_le_one {N : ℕ} (hN : 6 ≤ N) (i : ℕ) :
    qTraj N i * (piTraj N i) ^ 2 ≤ 1 := by
  set y := psi ((i : ℝ) * sigmaParam N)
  have hpi_sq := pow_le_pow_left₀ (piTraj_nonneg N i)
    (by linarith [piTraj_sub_psi_le_two_mul_sigmaParam N i] : piTraj N i ≤ y + 2 * sigmaParam N) 2
  have hσ : sigmaParam N ≤ 1 / 3 := sigmaParam_le_inv_three hN
  obtain ⟨hy1, hy2⟩ := exp_neg_three_sq_mul_bounds y
  have h1 := mul_le_mul_of_nonneg_left hpi_sq (qTraj_nonneg N i)
  have h2 : qTraj N i * (y + 2 * sigmaParam N) ^ 2 = Real.exp (-3 * y ^ 2) * y ^ 2 +
      4 * sigmaParam N * (Real.exp (-3 * y ^ 2) * y) + 4 * (sigmaParam N) ^ 2 * qTraj N i := by
    unfold qTraj; ring
  nlinarith [pow_le_pow_left₀ (sigmaParam_nonneg N) hσ 2, qTraj_le_one N i,
    sigmaParam_nonneg N, qTraj_nonneg N i]

/-- Combined product bound $q_i \pi_i^k \le 1$ for $N \ge 6$, $i \in \mathbb{N}$, and
$k \in \{1, 2\}$. -/
theorem qTraj_mul_piTraj_pow_le_one {N : ℕ} (hN : 6 ≤ N) (i : ℕ)
    {k : ℕ} (hk : k ∈ ({1, 2} : Set ℕ)) :
    qTraj N i * (piTraj N i) ^ k ≤ 1 := by
  rcases hk with rfl | rfl
  · simpa using qTraj_mul_piTraj_le_one hN i
  · exact qTraj_mul_piTraj_sq_le_one hN i

/-- One-step trajectory difference approximation
$|(q_i - q_{i+1}) - 6 \sigma q_i^2 \pi_i| \le 16 \sigma^2 q_i^2$ for all $N, i \in \mathbb{N}$. -/
theorem abs_qTraj_sub_succ_sub_six_le (N i : ℕ) :
    |(qTraj N i - qTraj N (i + 1)) - 6 * sigmaParam N * (qTraj N i) ^ 2 * piTraj N i| ≤
      16 * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 := by
  set σ := sigmaParam N
  have hσ : 0 ≤ σ := sigmaParam_nonneg N
  set a := (i : ℝ) * σ
  set b := ((i + 1 : ℕ) : ℝ) * σ
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg i) hσ
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hσ
  have hba : b - a = σ := by dsimp [a, b]; push_cast; ring
  have htaylor := abs_sub_deriv_mul_le_half_sq hab hasDerivAt_psiDeriv1 hasDerivAt_psiDeriv2
    (M := 8 * (qTraj N i) ^ 2) fun s hs => by
      have h2 : psiDeriv1 s ≤ qTraj N i :=
        antitoneOn_psiDeriv1 (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr (ha0.trans hs.1)) hs.1
      nlinarith [abs_deriv_psiDeriv2_le s, pow_le_pow_left₀ (psiDeriv1_nonneg s) h2 2]
  rw [hba] at htaylor
  have hpi_diff : |piTraj N i - psi a| ≤ 2 * σ :=
    abs_le.mpr ⟨by linarith [(piTraj_sub_psi_mem_Icc N i).1], (piTraj_sub_psi_mem_Icc N i).2⟩
  set R₁ := psiDeriv1 b - psiDeriv1 a - psiDeriv2 a * σ
  set R₂ := 6 * σ * (qTraj N i) ^ 2 * (piTraj N i - psi a)
  change |R₁| ≤ 8 * (qTraj N i) ^ 2 / 2 * σ ^ 2 at htaylor
  have hdecomp : (qTraj N i - qTraj N (i + 1)) - 6 * σ * (qTraj N i) ^ 2 * piTraj N i =
      -R₁ - R₂ := by
    dsimp [R₁, R₂]; unfold psiDeriv2
    rw [← qTraj_eq_psiDeriv1 N i, ← qTraj_eq_psiDeriv1 N (i + 1)]; ring
  have hterm2 : |R₂| ≤ 12 * σ ^ 2 * (qTraj N i) ^ 2 := by
    dsimp [R₂]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * σ * (qTraj N i) ^ 2)]
    exact (mul_le_mul_of_nonneg_left hpi_diff (by positivity)).trans_eq (by ring)
  rw [hdecomp]
  linarith [show |-R₁ - R₂| ≤ |R₁| + |R₂| by
    rw [show -R₁ - R₂ = -(R₁ + R₂) by ring, abs_neg]; exact abs_add_le R₁ R₂]

/-- Ratio form $\left|\frac{q_{i+1}}{q_i} - (1 - 6 \sigma q_i \pi_i)\right| \le 16 \sigma^2 q_i$. -/
theorem abs_qTraj_succ_div_sub_le (N i : ℕ) :
    |qTraj N (i + 1) / qTraj N i - (1 - 6 * sigmaParam N * qTraj N i * piTraj N i)| ≤
      16 * (sigmaParam N) ^ 2 * qTraj N i := by
  have hq : 0 < qTraj N i := qTraj_pos N i
  have hdiv := div_le_div_of_nonneg_right (abs_qTraj_sub_succ_sub_six_le N i) hq.le
  rw [show qTraj N (i + 1) / qTraj N i - (1 - 6 * sigmaParam N * qTraj N i * piTraj N i) =
    -(((qTraj N i - qTraj N (i + 1)) - 6 * sigmaParam N * (qTraj N i) ^ 2 * piTraj N i) /
      qTraj N i) by field_simp [hq.ne']; ring, abs_neg, abs_div, abs_of_pos hq]
  exact hdiv.trans_eq (by field_simp [hq.ne'])

/-- Sharper one-step decay bound $0 \le q_i - q_{i+1} \le 6 \sigma q_i^2 \pi_i$ for all
$N, i \in \mathbb{N}$. -/
theorem qTraj_sub_succ_le_six_mul (N i : ℕ) :
    0 ≤ qTraj N i - qTraj N (i + 1) ∧
      qTraj N i - qTraj N (i + 1) ≤ 6 * sigmaParam N * (qTraj N i) ^ 2 * piTraj N i := by
  refine ⟨sub_nonneg.mpr (antitone_qTraj N (Nat.le_succ i)), ?_⟩
  set σ := sigmaParam N
  have hσ : 0 ≤ σ := sigmaParam_nonneg N
  set a := (i : ℝ) * σ
  set b := ((i + 1 : ℕ) : ℝ) * σ
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg i) hσ
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hσ
  have hba : b - a = σ := by dsimp [a, b]; push_cast; ring
  have hlow := mul_sub_le_image_sub_of_le_hasDerivAt (C := -6 * (qTraj N i) ^ 2 * piTraj N i)
    hab hasDerivAt_psiDeriv1 fun s hs => by
      have hqs : psiDeriv1 s ≤ qTraj N i :=
        antitoneOn_psiDeriv1 (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr (ha0.trans hs.1)) hs.1
      have hmul := mul_le_mul (pow_le_pow_left₀ (psiDeriv1_nonneg s) hqs 2)
        ((monotone_psi hs.2).trans (psi_succ_le_piTraj N i))
        (psi_nonneg_iff.mpr (ha0.trans hs.1)) (by positivity)
      linarith
  rw [hba, ← qTraj_eq_psiDeriv1 N i, ← qTraj_eq_psiDeriv1 N (i + 1)] at hlow; linarith

private theorem qTraj_sub_succ_le_six_mul_qTraj (N i : ℕ) (hN : 6 ≤ N) :
    qTraj N i - qTraj N (i + 1) ≤ 6 * sigmaParam N * qTraj N i := by
  have h6 := (qTraj_sub_succ_le_six_mul N i).2
  have hnonneg : 0 ≤ 6 * sigmaParam N * qTraj N i :=
    mul_nonneg (mul_nonneg (by norm_num) (sigmaParam_nonneg N)) (qTraj_nonneg N i)
  exact (by linarith : qTraj N i - qTraj N (i + 1) ≤
    (6 * sigmaParam N * qTraj N i) * (qTraj N i * piTraj N i)).trans
    ((mul_le_mul_of_nonneg_left (qTraj_mul_piTraj_le_one hN i) hnonneg).trans_eq (mul_one _))

/-- Consecutive open-edge density ratio bound $q_i \le 2 q_{i+1}$ for $N \ge 33$ and
$i \in \mathbb{N}$. -/
theorem qTraj_le_two_mul_succ {N : ℕ} (hN : 33 ≤ N) (i : ℕ) :
    qTraj N i ≤ 2 * qTraj N (i + 1) := by
  linarith [qTraj_sub_succ_le_six_mul_qTraj N i (by omega),
    mul_le_mul_of_nonneg_right (six_mul_sigmaParam_le_half hN) (qTraj_nonneg N i)]

/-- Minimum-form one-step decay bound
$0 \le q_i - q_{i+1} \le 12 \sigma \min\{q_i, q_{i+1}, q_i \pi_i\}$ for $N \ge 33$ and
$i \in \mathbb{N}$. -/
theorem qTraj_sub_succ_le_twelve_mul_min {N : ℕ} (hN : 33 ≤ N) (i : ℕ) :
    0 ≤ qTraj N i - qTraj N (i + 1) ∧
      qTraj N i - qTraj N (i + 1) ≤
        12 * sigmaParam N * min (qTraj N i) (min (qTraj N (i + 1)) (qTraj N i * piTraj N i)) := by
  obtain ⟨hnonneg, h6⟩ := qTraj_sub_succ_le_six_mul N i
  refine ⟨hnonneg, ?_⟩
  have hσ : 0 ≤ sigmaParam N := sigmaParam_nonneg N
  have hb1 := qTraj_sub_succ_le_six_mul_qTraj N i (by omega)
  have hb2 : qTraj N i - qTraj N (i + 1) ≤ 12 * sigmaParam N * qTraj N (i + 1) := by
    linarith [mul_le_mul_of_nonneg_left (qTraj_le_two_mul_succ hN i)
      (by positivity : 0 ≤ 6 * sigmaParam N)]
  have hb3 : qTraj N i - qTraj N (i + 1) ≤ 12 * sigmaParam N * (qTraj N i * piTraj N i) := by
    have hqpi0 : 0 ≤ qTraj N i * piTraj N i := mul_nonneg (qTraj_nonneg N i) (piTraj_nonneg N i)
    linarith [mul_le_mul_of_nonneg_right (qTraj_le_one N i)
      (mul_nonneg (by positivity : 0 ≤ 6 * sigmaParam N) hqpi0), mul_nonneg hσ hqpi0]
  have h12σ : 0 ≤ 12 * sigmaParam N := by positivity
  rw [mul_min_of_nonneg _ _ h12σ, mul_min_of_nonneg _ _ h12σ]
  exact le_min (by linarith [mul_nonneg hσ (qTraj_nonneg N i)]) (le_min hb2 hb3)

/-! ### 5. Bernoulli real-power inequalities and stabilization probability bounds -/

/-- Bernoulli's inequality for real powers $b \ge 1$: $1 - a b \le (1 - a)^b$ for $a \in [0, 1]$. -/
theorem one_sub_mul_le_rpow {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    1 - a * b ≤ (1 - a) ^ b := by
  let f : ℝ → ℝ := fun t => (1 - t) ^ b - (1 - b * t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (b * (1 - (1 - t) ^ (b - 1))) t := fun t => by
    have h1 := (Real.hasDerivAt_rpow_const (Or.inr hb)).comp t ((hasDerivAt_id t).const_sub 1)
    convert h1.sub (((hasDerivAt_id t).const_mul b).const_sub 1) using 1
    · ext s; dsimp [f]
    · dsimp; ring
  have hmono := mul_sub_le_image_sub_of_le_hasDerivAt (C := 0) ha0 hf_deriv fun s hs => by
    have hpow : (1 - s) ^ (b - 1) ≤ 1 :=
      Real.rpow_le_one (by linarith [hs.2, ha1]) (by linarith [hs.1]) (by linarith)
    nlinarith
  have hf0 : f 0 = 0 := by simp [f, Real.one_rpow]
  rw [hf0, sub_zero, zero_mul] at hmono; dsimp [f] at hmono
  linarith [show b * a = a * b by ring]

/-- Upper bound $1 - (1 - a)^b \le a b$ for $a \in [0, 1]$ and $b \ge 1$. -/
theorem one_sub_rpow_le_mul {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    1 - (1 - a) ^ b ≤ a * b := by linarith [one_sub_mul_le_rpow ha0 ha1 hb]

/-- Quadratic upper bound $(1 - a)^b \le 1 - a b + \frac{1}{2} a^2 b^2$ for $a \in [0, 1]$,
$b \ge 2$. -/
theorem rpow_one_sub_le_quad {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 2 ≤ b) :
    (1 - a) ^ b ≤ 1 - a * b + (1 / 2) * a ^ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b - 1 := by linarith
  let g : ℝ → ℝ := fun t => -b * (1 - t) ^ (b - 1) - (-b + b ^ 2 * t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (b * (b - 1) * (1 - t) ^ (b - 2) - b ^ 2) t := fun t => by
    have h1 := ((Real.hasDerivAt_rpow_const (Or.inr hb1)).comp t
      ((hasDerivAt_id t).const_sub 1)).const_mul (-b)
    convert h1.sub (((hasDerivAt_id t).const_mul (b ^ 2)).const_add (-b)) using 1
    · ext s; dsimp [g]
    · dsimp; rw [show b - 1 - 1 = b - 2 by ring]; ring
  have hg_nonpos : ∀ t ∈ Set.Icc 0 a, g t ≤ 0 := fun t ht => by
    have hle := image_sub_le_of_hasDerivAt_le (C := 0) ht.1 hg_deriv fun s hs => by
      have hpow : (1 - s) ^ (b - 2) ≤ 1 :=
        Real.rpow_le_one (by linarith [hs.2, ht.2, ha1]) (by linarith [hs.1]) (by linarith)
      nlinarith [show 0 ≤ b * (b - 1) by nlinarith]
    linarith [show g 0 = 0 by simp [g, Real.one_rpow]]
  let F : ℝ → ℝ := fun t => (1 - t) ^ b - (1 - b * t + (1 / 2) * b ^ 2 * t ^ 2)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (g t) t := fun t => by
    have h1 := (Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ b))).comp t
      ((hasDerivAt_id t).const_sub 1)
    have h2 := ((hasDerivAt_id t).const_mul b).const_sub 1
    convert h1.sub (h2.add ((hasDerivAt_sq_fn (hasDerivAt_id t)).const_mul ((1 / 2) * b ^ 2)))
      using 1
    · ext s; dsimp [F]
    · dsimp [g]; ring
  have hFle := image_sub_le_of_hasDerivAt_le (C := 0) ha0 hF_deriv hg_nonpos
  have hF0 : F 0 = 0 := by simp [F, Real.one_rpow]
  rw [hF0, sub_zero, zero_mul] at hFle; dsimp [F] at hFle
  linarith [show b * a = a * b by ring, show b ^ 2 * a ^ 2 = a ^ 2 * b ^ 2 by ring]

/-- Two-sided Bernoulli real-power bounds $1 - a b \le (1 - a)^b \le 1 - a b + a^2 b^2$ for all
$a \in [0, 1]$ and $b \ge 2$. -/
theorem rpow_one_sub_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 2 ≤ b) :
    1 - a * b ≤ (1 - a) ^ b ∧ (1 - a) ^ b ≤ 1 - a * b + a ^ 2 * b ^ 2 :=
  ⟨one_sub_mul_le_rpow ha0 ha1 (by linarith),
    (rpow_one_sub_le_quad ha0 ha1 hb).trans (by nlinarith [sq_nonneg (a * b)])⟩

theorem pHatParam_nonneg {N : ℕ} (hN : 3 ≤ N) (i sHatCard : ℕ) :
    0 ≤ pHatParam N i sHatCard := by
  unfold pHatParam
  linarith [Real.rpow_le_one (sub_nonneg.mpr (probParam_le_one hN))
    (sub_le_self 1 (probParam_nonneg N)) (le_max_right (6 * Real.sqrt (N : ℝ) * qTraj N i *
      (piTraj N i + Real.sqrt (sigmaParam N)) - (sHatCard : ℝ)) 0)]

theorem pHatParam_le_one {N : ℕ} (hN : 3 ≤ N) (i sHatCard : ℕ) :
    pHatParam N i sHatCard ≤ 1 := by
  unfold pHatParam
  linarith [Real.rpow_pos_of_pos (sub_pos.mpr (probParam_lt_one hN))
    (max (6 * Real.sqrt (N : ℝ) * qTraj N i *
      (piTraj N i + Real.sqrt (sigmaParam N)) - (sHatCard : ℝ)) 0)]

/-- For $N \ge 3$, $\hat{p}_{e,i} \in [0, 1]$ is a valid probability. -/
theorem pHatParam_mem_Icc {N : ℕ} (hN : 3 ≤ N) (i sHatCard : ℕ) :
    pHatParam N i sHatCard ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pHatParam_nonneg hN i sHatCard, pHatParam_le_one hN i sHatCard⟩

/-- For $N \ge 7$ and $\beta \ge 0$, $\sqrt{3} I \sigma \le N^\beta$. -/
theorem sqrt_three_mul_stepCount_mul_sigmaParam_le_rpow {β : ℝ} {N : ℕ}
    (hβ : 0 ≤ β) (hN : 7 ≤ N) :
    Real.sqrt 3 * ((stepCount β N : ℝ) * sigmaParam N) ≤ (N : ℝ) ^ β := by
  have hexp := exp_div_lt_of_le (a := 7) (m := 19) (k := 10) (by decide) hN (by norm_num)
  have hlog : (19 / 10 : ℝ) < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp
  have hs3 : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2σ : 2 * Real.sqrt 3 * sigmaParam N ≤ 1 := by
    unfold sigmaParam; rw [mul_one_div, div_le_one (by positivity)]; nlinarith
  have hI := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (stepCount_le_two_mul_rpow (N := N) hβ (by omega)) (sigmaParam_nonneg N)) (Real.sqrt_nonneg 3)
  exact hI.trans ((by ring : Real.sqrt 3 * ((2 * (N : ℝ) ^ β) * sigmaParam N) =
    (2 * Real.sqrt 3 * sigmaParam N) * (N : ℝ) ^ β).trans_le
    (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg N) β) h2σ))

/-- Uniform quantitative lower bound on $q_i$: for every $\varepsilon > 0$, there exists $N_0$ such
that for all $N \ge N_0$, all $\beta \in [0, 1]$, and all $i \le \lceil N^\beta \rceil$,
$N^{-\beta - \varepsilon} \le q_i$. -/
theorem rpow_neg_sub_le_qTraj_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃i : ℕ⦄, i ≤ stepCount β N → (N : ℝ) ^ (-β - ε) ≤ qTraj N i := by
  set L₀ := max (12 : ℝ) (max ((2 / ε) ^ 2) (27 / ε))
  refine ⟨Nat.ceil (Real.exp L₀) + 7, fun N hN β hβ i hi => ?_⟩
  have hN7 : 7 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_ge : L₀ ≤ Real.log (N : ℝ) := log_ge_of_ceil_exp (C := L₀) (by omega)
  have hL12 : 12 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL_ge
  have hL_sq_eps : (2 / ε) ^ 2 ≤ Real.log (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_27_eps : 27 / ε ≤ Real.log (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  suffices hI : (N : ℝ) ^ (-β - ε) ≤ qTraj N (stepCount β N) from hI.trans (antitone_qTraj N hi)
  set I := stepCount β N; set x := (I : ℝ) * sigmaParam N
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg I) (sigmaParam_nonneg N)
  by_cases hx_e : x ≤ Real.exp 1
  · have hpsi_x : psi x ≤ 3 :=
      (psi_le_self_of_nonneg hx0).trans (hx_e.trans Real.exp_one_lt_three.le)
    have hpsi0 : 0 ≤ psi x := psi_nonneg_iff.mpr hx0
    have hεL : 27 ≤ ε * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL_27_eps hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at this
    exact (Real.rpow_le_rpow_of_exponent_le hN_ge_one (by linarith [hβ.1])).trans
      ((Real.rpow_def_of_pos hN_pos (-ε)).trans_le (Real.exp_le_exp.mpr (by nlinarith)))
  · push Not at hx_e
    have hpsi0 : 0 ≤ psi x := psi_nonneg_iff.mpr hx0
    have hs3_gt_1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs3_pos : 0 < Real.sqrt 3 := by linarith
    have hs3x_gt_e : Real.exp 1 ≤ Real.sqrt 3 * x := by nlinarith [Real.exp_pos 1]
    have hs3x_pos : 0 < Real.sqrt 3 * x := (Real.exp_pos 1).trans_le hs3x_gt_e
    have hlog_pos : 0 ≤ Real.log (Real.sqrt 3 * x) := by
      have := Real.log_le_log (Real.exp_pos 1) hs3x_gt_e; rw [Real.log_exp] at this; linarith
    have h3psi : 3 * psi x ^ 2 ≤
        Real.log (Real.sqrt 3 * x) + 2 * Real.sqrt (Real.log (Real.sqrt 3 * x)) + 1 := by
      have h1 := mul_le_mul_of_nonneg_left (psi_upper_bound hx_e.le) hs3_pos.le
      rw [mul_add, Real.sqrt_div hlog_pos, mul_div_cancel₀ _ hs3_pos.ne',
        mul_one_div_cancel hs3_pos.ne'] at h1
      have hsq := pow_le_pow_left₀ (mul_nonneg hs3_pos.le hpsi0) h1 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt hlog_pos] at hsq; linarith
    have hlog_le_βL : Real.log (Real.sqrt 3 * x) ≤ β * Real.log (N : ℝ) := by
      have := Real.log_le_log hs3x_pos (sqrt_three_mul_stepCount_mul_sigmaParam_le_rpow hβ.1 hN7)
      rwa [Real.log_rpow hN_pos] at this
    have hsqrt_le : 2 * Real.sqrt (Real.log (Real.sqrt 3 * x)) ≤ ε * Real.log (N : ℝ) := by
      have h1 : Real.sqrt (Real.log (Real.sqrt 3 * x)) ≤ Real.sqrt (Real.log (N : ℝ)) :=
        Real.sqrt_le_sqrt (hlog_le_βL.trans
          (by nlinarith [hβ.2] : β * Real.log (N : ℝ) ≤ Real.log (N : ℝ)))
      have h3 := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hL_sq_eps) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (Real.log (N : ℝ)))
      rw [mul_assoc, Real.mul_self_sqrt (by linarith)] at h4; linarith
    have hlog_x_upper : Real.log (Real.sqrt 3 * x) + 1 ≤ β * Real.log (N : ℝ) := by
      have hs3x_tight : Real.sqrt 3 * x ≤
          (2 * Real.sqrt 3 / Real.log (N : ℝ) ^ 2) * (N : ℝ) ^ β := by
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (stepCount_le_two_mul_rpow (N := N) hβ.1 (by omega)) (sigmaParam_nonneg N)) hs3_pos.le
        simpa [x, sigmaParam, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hm
      have hs3_lt_2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hconst_e : 2 * Real.sqrt 3 / Real.log (N : ℝ) ^ 2 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, div_le_iff₀ (by positivity), le_inv_mul_iff₀ (Real.exp_pos 1)]
        nlinarith [Real.exp_one_lt_three]
      have hlogp := Real.log_le_log hs3x_pos (hs3x_tight.trans
        (mul_le_mul_of_nonneg_right hconst_e (Real.rpow_nonneg hN_pos.le β)))
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hN_pos β).ne',
        Real.log_exp, Real.log_rpow hN_pos] at hlogp; linarith
    exact (Real.rpow_def_of_pos hN_pos (-β - ε)).trans_le (Real.exp_le_exp.mpr (by linarith))

/-- Asymptotic polynomial lower bound: for every $\varepsilon > 0$, $\frac{1}{10} N^{-\beta -
\varepsilon} \le q_i$ for $\beta \in [0, 1]$, $i \le \lceil N^\beta \rceil$, and large $N$. -/
theorem one_tenth_mul_rpow_le_qTraj {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃i : ℕ⦄, i ≤ stepCount β N → (1 / 10 : ℝ) * (N : ℝ) ^ (-β - ε) ≤ qTraj N i := by
  obtain ⟨N₀, hN₀⟩ := rpow_neg_sub_le_qTraj_uniform hε
  exact ⟨max N₀ 1, fun N hN β hβ i hi => by
    linarith [hN₀ ((le_max_left _ _).trans hN) hβ hi,
      Real.rpow_nonneg (Nat.cast_nonneg N) (-β - ε)]⟩

/-- Uniform lower bound $N^{-\beta - 1/200} \le q_i$ for $\beta \in [0, \beta_0]$, sufficiently
large $N$, and all $i \le \lceil N^\beta \rceil$. -/
theorem rpow_neg_sub_inv_200_le_qTraj :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃i : ℕ⦄, i ≤ stepCount β N → (N : ℝ) ^ (-β - 1 / 200) ≤ qTraj N i := by
  obtain ⟨N₀, hN₀⟩ := rpow_neg_sub_le_qTraj_uniform (ε := 1 / 200) (by norm_num)
  exact ⟨N₀, fun N hN β hβ i hi => hN₀ hN ⟨hβ.1, hβ.2.trans betaZero_lt_one.le⟩ hi⟩

/-- Polynomial lower bound $q_i^j \sqrt{N} \ge N^{-j \beta + 1/4} \ge N^{3/20}$ uniformly for all
$\beta \in [0, \beta_0]$, $i \le \lceil N^\beta \rceil$, and $j < 10$, once $N$ is large. -/
theorem qTraj_pow_mul_sqrt_ge :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃i : ℕ⦄, i ≤ stepCount β N → ∀ ⦃j : ℕ⦄, j < 10 →
        (N : ℝ) ^ (3 / 20 : ℝ) ≤ (N : ℝ) ^ (-(j : ℝ) * β + 1 / 4) ∧
          (N : ℝ) ^ (-(j : ℝ) * β + 1 / 4) ≤ (qTraj N i) ^ j * Real.sqrt (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := rpow_neg_sub_inv_200_le_qTraj
  refine ⟨max N₀ 2, fun N hN β hβ i hi j hj => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hj9 : (j : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp hj
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hβ_le : β ≤ 1 / 100 := hβ.2
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN_ge_one (by nlinarith [hβ.1]), ?_⟩
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _)
    (hN₀ ((le_max_left _ _).trans hN) hβ hi) j
  rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) j, ← Real.rpow_mul hN_pos.le] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg (N : ℝ))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos] at hmul
  simpa [Real.sqrt_eq_rpow] using
    (Real.rpow_le_rpow_of_exponent_le hN_ge_one (by nlinarith)).trans hmul

/-- Exponent lower bound $2 \le 6 \sqrt{N} q_i (\pi_i + \sqrt{\sigma})$ for $\beta \in [0, 1/2)$,
$i \le \lceil N^\beta \rceil$, and all sufficiently large $N$. -/
theorem two_le_six_sqrt_mul_qTraj_mul_piTraj_add {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i ≤ stepCount β N →
      2 ≤ 6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) := by
  set ε := (1 / 2 - β) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N₁, hN₁⟩ := rpow_neg_sub_le_qTraj_uniform hε
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (((isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 3)))
  refine ⟨max (max N₁ 3) (Nat.ceil X₀ + 1), fun N hN i hi => ?_⟩
  have hN3 : 3 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hX : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hN))
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hlog_lt := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos ε)).mp (hX₀ (N : ℝ) hX)
  have hqi := hN₁ (((le_max_left _ _).trans (le_max_left _ _)).trans hN) ⟨hβ0, by linarith⟩ hi
  have hsqrt_qi : (N : ℝ) ^ ε ≤ Real.sqrt (N : ℝ) * qTraj N i := by
    have heq : (N : ℝ) ^ ε = Real.sqrt (N : ℝ) * (N : ℝ) ^ (-β - ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; congr 1; dsimp [ε]; ring
    exact heq ▸ mul_le_mul_of_nonneg_left hqi (Real.sqrt_nonneg (N : ℝ))
  have hpi_ge : 1 / Real.log (N : ℝ) ≤ piTraj N i + Real.sqrt (sigmaParam N) := by
    rw [← sqrt_sigmaParam (by omega)]; linarith [piTraj_nonneg N i]
  have hprod := mul_le_mul hsqrt_qi hpi_ge (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (qTraj_nonneg N i))
  have hthird : 1 / 3 ≤ (N : ℝ) ^ ε * (1 / Real.log (N : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hlog_pos]; linarith
  linarith [show 6 * ((Real.sqrt (N : ℝ) * qTraj N i) * (piTraj N i + Real.sqrt (sigmaParam N))) =
    6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) by ring]

/-- Stabilization probability bound $\hat{p}_{e,i} \le q_i$ for $\beta \in [0, 1/2)$, all
sufficiently large $N$, all $i \le \lceil N^\beta \rceil$, and any neighbor count `sHatCard`. -/
theorem pHatParam_le_qTraj {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i ≤ stepCount β N → ∀ sHatCard : ℕ,
      pHatParam N i sHatCard ≤ qTraj N i := by
  obtain ⟨N₁, hN₁⟩ := two_le_six_sqrt_mul_qTraj_mul_piTraj_add hβ0 hβ1
  refine ⟨max N₁ (Nat.ceil (Real.exp 7) + 27), fun N hN i hi sHatCard => ?_⟩
  have hN27 : 27 ≤ N := by have := (le_max_right _ _).trans hN; omega
  have hN3 : 3 ≤ N := by omega
  set B := 6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N))
  have hB2 : 2 ≤ B := hN₁ ((le_max_left _ _).trans hN) hi
  have hrpow_anti := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr (probParam_lt_one hN3))
    (sub_le_self 1 (probParam_nonneg N))
    (max_le (sub_le_self B (Nat.cast_nonneg sHatCard)) (by linarith : (0 : ℝ) ≤ B))
  have hstep1 : pHatParam N i sHatCard ≤ 1 - (1 - probParam N) ^ B := by unfold pHatParam; linarith
  have hstep2 := one_sub_rpow_le_mul (probParam_nonneg N) (probParam_le_one hN3)
    (by linarith : 1 ≤ B)
  have hpB : probParam N * B =
      6 * sigmaParam N * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) := by
    dsimp [B]
    rw [show probParam N * (6 * Real.sqrt (N : ℝ) * qTraj N i *
          (piTraj N i + Real.sqrt (sigmaParam N))) =
        6 * (probParam N * Real.sqrt (N : ℝ)) * qTraj N i *
          (piTraj N i + Real.sqrt (sigmaParam N)) by ring, probParam_mul_sqrt (by omega)]
  have hlog7 : 7 ≤ Real.log (N : ℝ) := log_ge_of_ceil_exp (C := 7) (by omega)
  have hsqrt_σ : Real.sqrt (sigmaParam N) ≤ 1 / 7 := by
    rw [sqrt_sigmaParam (by omega)]; exact one_div_le_one_div_of_le (by norm_num) hlog7
  have hσ_49 : sigmaParam N ≤ 1 / 49 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith : (49 : ℝ) ≤ Real.log (N : ℝ) ^ 2)
  have hsqrt_pi := sqrt_sigmaParam_mul_piTraj_le_one (by linarith) hN27 hi
  have hfactor : 6 * sigmaParam N * (piTraj N i + Real.sqrt (sigmaParam N)) ≤ 1 := by
    have hsq : Real.sqrt (sigmaParam N) * Real.sqrt (sigmaParam N) = sigmaParam N :=
      Real.mul_self_sqrt (sigmaParam_nonneg N)
    have hrewrite : 6 * sigmaParam N * (piTraj N i + Real.sqrt (sigmaParam N)) =
        6 * Real.sqrt (sigmaParam N) * (Real.sqrt (sigmaParam N) * piTraj N i + sigmaParam N) := by
      calc
        6 * sigmaParam N * (piTraj N i + Real.sqrt (sigmaParam N))
            = 6 * (Real.sqrt (sigmaParam N) * Real.sqrt (sigmaParam N)) * piTraj N i +
              6 * sigmaParam N * Real.sqrt (sigmaParam N) := by rw [hsq]; ring
        _ = 6 * Real.sqrt (sigmaParam N) *
              (Real.sqrt (sigmaParam N) * piTraj N i + sigmaParam N) := by ring
    rw [hrewrite]; nlinarith [Real.sqrt_nonneg (sigmaParam N), sigmaParam_nonneg N]
  have hstep3 : 6 * sigmaParam N * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) ≤
      qTraj N i := by
    rw [show 6 * sigmaParam N * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) =
      (6 * sigmaParam N * (piTraj N i + Real.sqrt (sigmaParam N))) * qTraj N i by ring]
    exact mul_le_of_le_one_left (qTraj_nonneg N i) hfactor
  linarith

/-- Quantitative stabilization estimate
$(1 - p)^{6 \sqrt{N} q_i (\pi_i + \sqrt{\sigma})} - \frac{q_{i+1}}{q_i}
\in [-7 \sigma^{3/2} q_i, -5 \sigma^{3/2} q_i]$
for $\beta \in [0, 1/2)$, all sufficiently large $N$, and all $i \le \lceil N^\beta \rceil$. -/
theorem one_sub_probParam_rpow_six_sub_div_mem_Icc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i ≤ stepCount β N →
      (1 - probParam N) ^
          (6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N))) -
        qTraj N (i + 1) / qTraj N i ∈
      Set.Icc (-7 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
        (-5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
  obtain ⟨N₁, hN₁⟩ := two_le_six_sqrt_mul_qTraj_mul_piTraj_add hβ0 hβ1
  refine ⟨max N₁ (Nat.ceil (Real.exp 200) + 6), fun N hN i hi => ?_⟩
  have hN6 : 6 ≤ N := by have := (le_max_right _ _).trans hN; omega
  set p := probParam N; set σ := sigmaParam N; set q := qTraj N i
  set B := 6 * Real.sqrt (N : ℝ) * q * (piTraj N i + Real.sqrt σ)
  obtain ⟨hlow_rpow, hhigh_rpow⟩ := rpow_one_sub_bounds (probParam_nonneg N)
    (probParam_le_one (by omega)) (hN₁ ((le_max_left _ _).trans hN) hi)
  have hpB : p * B = 6 * σ * q * (piTraj N i + Real.sqrt σ) := by
    dsimp [p, B]; rw [show probParam N * (6 * Real.sqrt (N : ℝ) * q * (piTraj N i + Real.sqrt σ)) =
      6 * (probParam N * Real.sqrt (N : ℝ)) * q * (piTraj N i + Real.sqrt σ) by ring,
      probParam_mul_sqrt (by omega)]
  have hratio := abs_le.mp (abs_qTraj_succ_div_sub_le N i)
  have hsqrt_σ_le : Real.sqrt σ ≤ 1 / 200 := by
    rw [sqrt_sigmaParam (by omega)]
    exact one_div_le_one_div_of_le (by norm_num) (log_ge_of_ceil_exp (C := 200) (by omega))
  have hσ_3_2 : σ ^ (3 / 2 : ℝ) = σ * Real.sqrt σ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (sigmaParam_pos (by omega)),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hσ_sq_le : 160 * σ ^ 2 * q ≤ σ * Real.sqrt σ * q := by
    have hself : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt (sigmaParam_nonneg N)
    have hsq : σ ^ 2 = (σ * Real.sqrt σ) * Real.sqrt σ := by
      calc
        σ ^ 2 = σ * (Real.sqrt σ * Real.sqrt σ) := by rw [hself, sq]
        _ = (σ * Real.sqrt σ) * Real.sqrt σ := by ring
    rw [hsq, show 160 * ((σ * Real.sqrt σ) * Real.sqrt σ) * q =
      (σ * Real.sqrt σ * q) * (160 * Real.sqrt σ) by ring]
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (Real.sqrt_nonneg σ)) (qTraj_nonneg N i))
      (by linarith)
  have hquad_term : p ^ 2 * B ^ 2 ≤ 144 * σ ^ 2 * q := by
    have hsum_sq : (piTraj N i + Real.sqrt σ) ^ 2 ≤ 2 * (piTraj N i) ^ 2 + 2 * σ := by
      nlinarith [Real.sq_sqrt (sigmaParam_nonneg N), sq_nonneg (piTraj N i - Real.sqrt σ)]
    have hq_sum : q * (piTraj N i + Real.sqrt σ) ^ 2 ≤ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hsum_sq (qTraj_nonneg N i),
        qTraj_mul_piTraj_sq_le_one hN6 i, qTraj_le_one N i, qTraj_nonneg N i,
        (sigmaParam_lt_one (N := N) (by omega)).le]
    rw [show p ^ 2 * B ^ 2 = (p * B) ^ 2 by ring, hpB,
      show (6 * σ * q * (piTraj N i + Real.sqrt σ)) ^ 2 =
        36 * σ ^ 2 * q * (q * (piTraj N i + Real.sqrt σ) ^ 2) by ring]
    linarith [mul_le_mul_of_nonneg_left hq_sum
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) (sq_nonneg σ)) (qTraj_nonneg N i))]
  have hσ2q_nonneg : 0 ≤ σ ^ 2 * q := mul_nonneg (sq_nonneg σ) (qTraj_nonneg N i)
  rw [hσ_3_2]
  exact ⟨by linarith [hlow_rpow, hpB, hratio.2, hσ_sq_le],
    by linarith [hhigh_rpow, hpB, hratio.1, hquad_term, hσ_sq_le]⟩

/-! ### 6. Terminal-step asymptotics for $\pi_I$ and $\tau_i$ -/

/-- Terminal-step interval for $\pi_I$ (`I = stepCount β N`): for any $\beta > 0$ and large $N$,
$\sqrt{\frac{\log (\sqrt{3}) + \beta \log N}{3}} - \frac{1}{\sqrt{3}} + \sigma \le \pi_I
\le \sqrt{\frac{\log (\sqrt{3}) + \beta \log N}{3}} + \frac{1}{\sqrt{3}} + 2 \sigma$. -/
theorem piTraj_stepCount_mem_Icc {β : ℝ} (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      piTraj N (stepCount β N) ∈ Set.Icc
        (Real.sqrt ((Real.log (Real.sqrt 3) + β * Real.log (N : ℝ)) / 3) -
          1 / Real.sqrt 3 + sigmaParam N)
        (Real.sqrt ((Real.log (Real.sqrt 3) + β * Real.log (N : ℝ)) / 3) +
          1 / Real.sqrt 3 + 2 * sigmaParam N) := by
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (((isLittleO_log_rpow_rpow_atTop 2 hβ).tendsto_div_nhds_zero).eventually
      (gt_mem_nhds (by positivity : 0 < 1 / Real.exp 1)))
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
    (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).eventually
      (gt_mem_nhds (div_pos (Real.sqrt_pos.mpr hβ) (by norm_num : (0 : ℝ) < 4))))
  refine ⟨Nat.ceil (max X₁ (Real.exp (max L₂ (4 / β)))) + 7, fun N hN => ?_⟩
  have hN7 : 7 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmax_le : max X₁ (Real.exp (max L₂ (4 / β))) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil (max X₁ (Real.exp (max L₂ (4 / β)))) ≤ N))
  set L := Real.log (N : ℝ)
  have hL_max : max L₂ (4 / β) ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hmax_le)
  have h4β : 4 ≤ β * L := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hL_max) hβ.le
    rwa [mul_div_cancel₀ _ hβ.ne'] at this
  have hL_pos : 0 < L := by linarith [one_lt_log_nat (by omega : 3 ≤ N)]
  set I := stepCount β N; set x := (I : ℝ) * sigmaParam N
  have hx_ge_e : Real.exp 1 ≤ x := by
    have hdiv := hX₁ (N : ℝ) ((le_max_left _ _).trans hmax_le)
    rw [Real.rpow_two] at hdiv
    have h1 := mul_le_mul_of_nonneg_left
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos β)).mp hdiv).le (Real.exp_pos 1).le
    rw [← mul_assoc, mul_one_div_cancel (Real.exp_pos 1).ne', one_mul] at h1
    dsimp [x, sigmaParam]; rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact h1.trans (rpow_le_stepCount β N)
  obtain ⟨hpi_low, hpi_high⟩ := piTraj_sub_psi_mem_Icc N I
  have hs3_gt_1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  have hlog_s3_pos : 0 < Real.log (Real.sqrt 3) := Real.log_pos hs3_gt_1
  constructor
  · have hpsi_sharp := psi_lower_bound_sharper
      ((div_le_self (Real.exp_pos 1).le hs3_gt_1.le).trans hx_ge_e)
    have hx_low : (N : ℝ) ^ β / L ^ 2 ≤ x := by
      dsimp [x, sigmaParam]; rw [mul_one_div]
      exact div_le_div_of_nonneg_right (rpow_le_stepCount β N) (by positivity)
    have hlog_low : Real.log (Real.sqrt 3) + β * L - 2 * Real.log L ≤
        Real.log (Real.sqrt 3 * x) := by
      have h1 := Real.log_le_log
        (mul_pos hs3_pos (div_pos (Real.rpow_pos_of_pos hN_pos β) (by positivity)))
        (mul_le_mul_of_nonneg_left hx_low hs3_pos.le)
      rw [Real.log_mul hs3_pos.ne' (by positivity),
        Real.log_div (Real.rpow_pos_of_pos hN_pos β).ne' (by positivity),
        Real.log_rpow hN_pos, Real.log_pow] at h1
      dsimp [L] at h1 ⊢; linarith
    set A := (Real.log (Real.sqrt 3) + β * L) / 3
    set B := (Real.log (Real.sqrt 3) + β * L - 2 * Real.log L) / 3
    have hlogL_lt : Real.log L < Real.sqrt β / 4 * Real.sqrt L := by
      have hd := hL₂ L ((le_max_left _ _).trans hL_max)
      rw [← Real.sqrt_eq_rpow] at hd; exact (div_lt_iff₀ (Real.sqrt_pos.mpr hL_pos)).mp hd
    have h2logL_le : 2 * Real.log L ≤ (1 / 2) * β * L := by
      have hsq : 2 ≤ Real.sqrt β * Real.sqrt L := by
        rw [← Real.sqrt_mul hβ.le, Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact h4β
      have hm := mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (Real.sqrt_nonneg β) (Real.sqrt_nonneg L))
      rw [show Real.sqrt β * Real.sqrt L * (Real.sqrt β * Real.sqrt L) =
          (Real.sqrt β * Real.sqrt β) * (Real.sqrt L * Real.sqrt L) by ring,
        Real.mul_self_sqrt hβ.le, Real.mul_self_sqrt hL_pos.le] at hm
      linarith
    have hB_pos : 0 < B := by dsimp [B]; linarith
    have hA_pos : 0 < A := by dsimp [A]; linarith
    have hsqrt_diff : Real.sqrt A - Real.sqrt B ≤ 1 / (2 * Real.sqrt 3) := by
      have hsum_sqrt : Real.sqrt (β * L / 3) ≤ Real.sqrt A + Real.sqrt B := by
        linarith [Real.sqrt_le_sqrt (by dsimp [A]; linarith : β * L / 3 ≤ A), Real.sqrt_nonneg B]
      have hident : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) =
          2 * Real.log L / 3 := by
        rw [show (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) =
            Real.sqrt A ^ 2 - Real.sqrt B ^ 2 by ring,
          Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]; dsimp [A, B]; ring
      have hprod_le : 2 * Real.log L / 3 ≤ 1 / (2 * Real.sqrt 3) * Real.sqrt (β * L / 3) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hβ.le]
        have h2 : 2 * (Real.sqrt β / 4 * Real.sqrt L) / 3 =
            1 / (2 * Real.sqrt 3) * (Real.sqrt β * Real.sqrt L / Real.sqrt 3) := by
          field_simp [hs3_pos.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
        linarith
      have hlogL0 : 0 ≤ Real.log L :=
        Real.log_nonneg (by linarith [one_lt_log_nat (by omega : 3 ≤ N)] : 1 ≤ L)
      have hnonneg_diff : 0 ≤ Real.sqrt A - Real.sqrt B :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by dsimp [A, B]; linarith))
      exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hsum_sqrt hnonneg_diff).trans
        (hident.trans_le hprod_le)) (Real.sqrt_pos.mpr (by positivity))
    linarith [Real.sqrt_le_sqrt (by dsimp [B]; linarith : B ≤ Real.log (Real.sqrt 3 * x) / 3),
      show 1 / (2 * Real.sqrt 3) + 1 / (2 * Real.sqrt 3) = 1 / Real.sqrt 3 by ring]
  · have h1 := Real.log_le_log (by nlinarith [Real.exp_pos 1])
      (sqrt_three_mul_stepCount_mul_sigmaParam_le_rpow hβ.le hN7)
    rw [Real.log_rpow hN_pos] at h1
    linarith [psi_upper_bound hx_ge_e, Real.sqrt_le_sqrt (by linarith :
      Real.log (Real.sqrt 3 * x) / 3 ≤ (Real.log (Real.sqrt 3) + β * L) / 3)]

/-- Two-sided $(1 \pm \eta)$ asymptotic for $\pi_I - \sigma$: for $\beta > 0$, $\eta > 0$, and
sufficiently large $N$,
$(1 - \eta) \sqrt{\frac{\beta \log N}{3}} \le \pi_I - \sigma
\le (1 + \eta) \sqrt{\frac{\beta \log N}{3}}$. -/
theorem piTraj_stepCount_sub_sigmaParam_bounds {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      (1 - η) * Real.sqrt (β * Real.log (N : ℝ) / 3) ≤
        piTraj N (stepCount β N) - sigmaParam N ∧
      piTraj N (stepCount β N) - sigmaParam N ≤
        (1 + η) * Real.sqrt (β * Real.log (N : ℝ) / 3) := by
  obtain ⟨N₁, hN₁⟩ := piTraj_stepCount_mem_Icc hβ
  refine ⟨max N₁ (Nat.ceil (Real.exp (3 * (4 / η) ^ 2 / β)) + 3), fun N hN => ?_⟩
  have hceil : Nat.ceil (Real.exp (3 * (4 / η) ^ 2 / β)) + 3 ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := by omega
  obtain ⟨hlow, hhigh⟩ := hN₁ ((le_max_left _ _).trans hN)
  set L := Real.log (N : ℝ)
  have hL_pos : 0 < L := by linarith [one_lt_log_nat hN3]
  have hM_sq : (4 / η) ^ 2 ≤ β * L / 3 := by
    have h1 := mul_le_mul_of_nonneg_left
      (log_ge_of_ceil_exp (C := 3 * (4 / η) ^ 2 / β) (N := N) (by omega)) hβ.le
    rw [mul_div_cancel₀ _ hβ.ne'] at h1; linarith
  set M := Real.sqrt (β * L / 3)
  have h4_le_ηM : 4 ≤ η * M := by
    have h2 := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hM_sq) hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at h2
  have hs3_gt_1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlog_s3_bounds : 0 < Real.log (Real.sqrt 3) ∧ Real.log (Real.sqrt 3) ≤ 1 := by
    refine ⟨Real.log_pos hs3_gt_1, ?_⟩
    have hs3_lt_2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simpa using Real.log_le_log (by linarith) (by linarith [Real.exp_one_gt_d9] :
      Real.sqrt 3 ≤ Real.exp 1)
  have hsqrt_ge_M : M ≤ Real.sqrt ((Real.log (Real.sqrt 3) + β * L) / 3) :=
    Real.sqrt_le_sqrt (by linarith [hlog_s3_bounds.1])
  have h2_sq : β * L / 3 + 1 ≤ (M + 1) ^ 2 := by
    have hsq : M ^ 2 = β * L / 3 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (β * L / 3)]
  have hsqrt_le_M : Real.sqrt ((Real.log (Real.sqrt 3) + β * L) / 3) ≤ M + 1 :=
    (Real.sqrt_le_sqrt (by linarith [hlog_s3_bounds.2])).trans
      ((Real.sqrt_le_sqrt h2_sq).trans_eq (Real.sqrt_sq (by positivity : 0 ≤ M + 1)))
  have hinv_s3 : 1 / Real.sqrt 3 ≤ 1 := (div_le_one (by linarith)).mpr hs3_gt_1.le
  have hσ_le : sigmaParam N ≤ 1 := (sigmaParam_lt_one hN3).le
  exact ⟨by linarith, by linarith⟩

/-- Normalized $(1 \pm \eta) \rho$ asymptotic for $(\pi_I - \sigma) / \sqrt{N}$. -/
theorem piTraj_stepCount_sub_sigmaParam_div_sqrt_bounds {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      (1 - η) * rhoParam β N ≤
        (piTraj N (stepCount β N) - sigmaParam N) / Real.sqrt (N : ℝ) ∧
      (piTraj N (stepCount β N) - sigmaParam N) / Real.sqrt (N : ℝ) ≤
        (1 + η) * rhoParam β N := by
  obtain ⟨N₀, hN₀⟩ := piTraj_stepCount_sub_sigmaParam_bounds hβ hη
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hlow, hhigh⟩ := hN₀ ((le_max_left _ _).trans hN)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hrho : Real.sqrt (β * Real.log (N : ℝ) / 3) / Real.sqrt (N : ℝ) = rhoParam β N := by
    rw [← Real.sqrt_div (by positivity), rhoParam_def, div_div]
  refine ⟨?_, ?_⟩
  · have := div_le_div_of_nonneg_right hlow (Real.sqrt_nonneg (N : ℝ))
    rwa [mul_div_assoc, hrho] at this
  · have := div_le_div_of_nonneg_right hhigh (Real.sqrt_nonneg (N : ℝ))
    rwa [mul_div_assoc, hrho] at this

/-- Upper bound $\pi_I \le \frac{11}{10} \sqrt{\frac{\beta \log N}{3}}$ for $\beta > 0$ and all
sufficiently large $N$. -/
theorem piTraj_stepCount_le_eleven_tenths {β : ℝ} (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      piTraj N (stepCount β N) ≤ (11 / 10) * Real.sqrt (β * Real.log (N : ℝ) / 3) := by
  obtain ⟨N₁, hN₁⟩ := piTraj_stepCount_sub_sigmaParam_bounds hβ (η := 1 / 20) (by norm_num)
  refine ⟨max N₁ (Nat.ceil (Real.exp (3 * (20 : ℝ) ^ 2 / β)) + 3), fun N hN => ?_⟩
  have hceil : Nat.ceil (Real.exp (3 * (20 : ℝ) ^ 2 / β)) + 3 ≤ N := (le_max_right _ _).trans hN
  have hsq : (20 : ℝ) ^ 2 ≤ β * Real.log (N : ℝ) / 3 := by
    have h1 := mul_le_mul_of_nonneg_left
      (log_ge_of_ceil_exp (C := 3 * (20 : ℝ) ^ 2 / β) (N := N) (by omega)) hβ.le
    rw [mul_div_cancel₀ _ hβ.ne'] at h1; linarith
  linarith [(hN₁ ((le_max_left _ _).trans hN)).2, Real.le_sqrt_of_sq_le hsq,
    (sigmaParam_lt_one (N := N) (by omega)).le]

/-- One-step lower bound on $\tau_i - \tau_{i+1}$ for $I = \lceil N^\beta \rceil$: for $\beta > 0$
and all sufficiently large $N$, for all $\delta \ge 0$ and all $i \in \mathbb{N}$,
$\frac{\sqrt{3} \delta q_i \sigma^{5/4}}{(11 / 5) \sqrt{\beta}} \le \tau_i - \tau_{i+1}$. -/
theorem tauTraj_sub_succ_ge {β : ℝ} (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ i : ℕ,
      Real.sqrt 3 * δ * qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ) /
          ((11 / 5) * Real.sqrt β) ≤
        tauTraj δ N (stepCount β N) i - tauTraj δ N (stepCount β N) (i + 1) := by
  obtain ⟨N₀, hN₀⟩ := piTraj_stepCount_le_eleven_tenths hβ
  refine ⟨max N₀ 2, fun N hN δ hδ i => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hdiv : δ * (sigmaParam N * qTraj N i) /
        (2 * ((11 / 10) * Real.sqrt (β * Real.log (N : ℝ) / 3))) ≤
      δ * (sigmaParam N * qTraj N i) / (2 * piTraj N (stepCount β N)) :=
    div_le_div_of_nonneg_left
      (mul_nonneg hδ (mul_nonneg (sigmaParam_nonneg N) (qTraj_nonneg N i)))
      (mul_pos two_pos (piTraj_pos hN2 _))
      (mul_le_mul_of_nonneg_left (hN₀ ((le_max_left _ _).trans hN)) zero_le_two)
  rw [tauTraj_sub_succ]; refine le_trans (le_of_eq ?_) hdiv
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsL_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  rw [rpow_five_quarters_sigmaParam hN2, Real.sqrt_div (by positivity), Real.sqrt_mul hβ.le]
  field_simp [hs3_pos.ne', hsβ_pos.ne', hsL_pos.ne']; ring

end Papers.arxiv_2504_06076
