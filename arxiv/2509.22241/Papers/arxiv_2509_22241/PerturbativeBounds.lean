module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Antiferromagnetic domain walls under spin-orbit torque", arXiv:2509.22241 (v2),
   https://arxiv.org/abs/2509.22241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22241.PropagatingLowCurrent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Canonical Perturbative Profiles, Exponential Bounds, and `O(β)` Integrability

Formalization of canonical `O(1)` and `O(β)` domain-wall profiles, exponential decay bounds,
integrability, asymptotic limits, and `∫ Θ₀' Θ₁' = 0` (`DWcurrent.tex:394`) for G. Theodorou and
S. Komineas, *Antiferromagnetic domain walls under spin-orbit torque* (`arXiv:2509.22241v2`),
constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `theta0Canon`, `theta1Canon`, `theta1_eq_theta1Canon`: canonical static `σ = -1` wall profile
  `Θ₀` and parameter-free `O(β)` correction `Θ₁`, plus derivatives and ODE verification.
- `theta1Canon_exp_bounds`, `bdd_theta1Canon`: uniform exponential decay bounds on `Θ₁ - 1` and
  `Θ₁'`, and global boundedness of `Θ₁`.
- `integrable_deriv_theta1Canon`, `integrable_deriv_theta1Canon_sq`,
  `integrable_deriv_deriv_theta1Canon`, `tendsto_deriv_theta1Canon_atTop`,
  `tendsto_deriv_theta1Canon_atBot`: `L¹`/`L²` integrability and vanishing limits of `Θ₁'`/`Θ₁''`.
- `integral_deriv_theta0Canon_mul_deriv_theta1Canon`: orthogonality `∫ Θ₀' Θ₁' dξ = 0`
  (`DWcurrent.tex:394`).
-/

public section

namespace Papers.arxiv_2509_22241

open Filter MeasureTheory Topology

/-! ### Canonical `O(1)` and `O(β)` profiles, exponential bounds, and integrability -/

/-- Canonical static `σ = -1` domain-wall profile `Θ₀(ξ) = dwTheta (-1) 0 1 ξ`. -/
noncomputable def theta0Canon (ξ : ℝ) : ℝ := dwTheta (-1) 0 1 ξ
lemma theta0Canon_apply (ξ : ℝ) : theta0Canon ξ = dwTheta (-1) 0 1 ξ := by rw [theta0Canon]
lemma theta0Canon_def : theta0Canon = dwTheta (-1) 0 1 := funext theta0Canon_apply

/-- Canonical parameter-free `O(β)` wall correction `Θ₁` for `σ = -1`, `α v₁ = π / 2`. -/
noncomputable def theta1Canon (ξ : ℝ) : ℝ := theta1 1 (Real.pi / 2) (-1) ξ
lemma theta1Canon_apply (ξ : ℝ) : theta1Canon ξ = theta1 1 (Real.pi / 2) (-1) ξ := by
  rw [theta1Canon]
lemma theta1Canon_def : theta1Canon = theta1 1 (Real.pi / 2) (-1) := funext theta1Canon_apply

/-- Under `α * v₁ = π / 2`, `theta1 α v₁ (-1)` is parameter-free and equals `theta1Canon`. -/
theorem theta1_eq_theta1Canon {α v₁ : ℝ} (hsolv : α * v₁ = Real.pi / 2) :
    theta1 α v₁ (-1) = theta1Canon := by
  funext ξ; simp only [theta1Canon_apply, theta1_apply, hsolv, one_mul]

lemma theta0Canon_zero : theta0Canon 0 = Real.pi / 2 := by
  rw [theta0Canon_apply, dwTheta_at_center]

theorem hasDerivAt_theta0Canon (ξ : ℝ) : HasDerivAt theta0Canon (-(Real.cosh ξ)⁻¹) ξ := by
  rw [theta0Canon_def]
  simpa using (hasDerivAt_dwTheta one_ne_zero (-1) 0 ξ).congr_deriv (by simp [Real.cosh_neg])

theorem deriv_theta0Canon (ξ : ℝ) : deriv theta0Canon ξ = -(Real.cosh ξ)⁻¹ :=
  (hasDerivAt_theta0Canon ξ).deriv

lemma deriv_theta0Canon_neg (ξ : ℝ) : deriv theta0Canon (-ξ) = deriv theta0Canon ξ := by
  rw [deriv_theta0Canon, deriv_theta0Canon, Real.cosh_neg]

theorem hasDerivAt_deriv_theta0Canon (ξ : ℝ) :
    HasDerivAt (deriv theta0Canon) (Real.tanh ξ * (Real.cosh ξ)⁻¹) ξ := by
  rw [show deriv theta0Canon = fun t ↦ -(Real.cosh t)⁻¹ from funext deriv_theta0Canon]
  convert (Real.hasDerivAt_inv_cosh ξ).neg using 1; ring

theorem iteratedDeriv_two_theta0Canon (ξ : ℝ) :
    iteratedDeriv 2 theta0Canon ξ = Real.tanh ξ * (Real.cosh ξ)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_theta0Canon ξ).deriv]

theorem contDiff_theta0Canon {n : WithTop ℕ∞} : ContDiff ℝ n theta0Canon := by
  rw [theta0Canon_def, show dwTheta (-1) 0 1 =
      fun x : ℝ ↦ 2 * Real.arctan (Real.exp (-x)) from funext fun x ↦ by
        rw [dwTheta_def]; simp [div_one]]
  exact contDiff_const.mul (Real.contDiff_arctan.comp (Real.contDiff_exp.comp contDiff_neg))

theorem sin_two_mul_theta0Canon (ξ : ℝ) :
    Real.sin (2 * theta0Canon ξ) = 2 * Real.tanh ξ * (Real.cosh ξ)⁻¹ := by
  rw [theta0Canon_apply, Real.sin_two_mul, sin_dwTheta_of_sq_eq_one (by norm_num),
    cos_dwTheta_of_sq_eq_one (by norm_num)]
  simp only [sub_zero, div_one, neg_neg, one_mul]; ring

theorem cos_two_mul_theta0Canon (ξ : ℝ) :
    Real.cos (2 * theta0Canon ξ) = 1 - 2 * (Real.cosh ξ)⁻¹ ^ 2 := by
  rw [theta0Canon_apply, cos_two_mul_dwTheta_of_sq_eq_one (by norm_num)]; simp

theorem sin_two_mul_theta0Canon_neg (ξ : ℝ) :
    Real.sin (2 * theta0Canon (-ξ)) = -Real.sin (2 * theta0Canon ξ) := by
  simp only [sin_two_mul_theta0Canon, Real.tanh_neg, Real.cosh_neg]; ring

@[simp] lemma theta1Canon_zero : theta1Canon 0 = 0 := by rw [theta1Canon_apply, theta1_zero]

theorem theta1Canon_neg (ξ : ℝ) : theta1Canon (-ξ) = theta1Canon ξ := by
  rw [theta1Canon_apply, theta1Canon_apply]
  exact theta1_neg_of_solvability (by norm_num) (by ring) ξ

theorem deriv_theta1Canon_neg (ξ : ℝ) : deriv theta1Canon (-ξ) = -deriv theta1Canon ξ := by
  have h1 := ((contDiff_theta1 1 (Real.pi / 2) (-1)).differentiable (by norm_num) (-ξ)).hasDerivAt
  have hd := (h1.comp ξ (hasDerivAt_id ξ).neg).deriv
  rw [Function.comp_def] at hd
  rw [show (fun x ↦ theta1 1 (Real.pi / 2) (-1) (-x)) = theta1Canon from
    funext fun x ↦ by rw [← theta1Canon_apply, theta1Canon_neg], ← theta1Canon_def] at hd
  linarith

theorem theta1Canon_solves_ode (ξ : ℝ) :
    iteratedDeriv 2 theta1Canon ξ - Real.cos (2 * theta0Canon ξ) * theta1Canon ξ =
      -1 + (Real.pi / 2) * (Real.cosh ξ)⁻¹ := by
  rw [theta1Canon_def, theta0Canon_def]
  have h := theta1_solves_ode (α := 1) (v₁ := Real.pi / 2) (σ := -1) (by norm_num) ξ
  rw [deriv_dwTheta_unit (by norm_num)] at h; linarith

theorem hasDerivAt_deriv_theta1Canon (ξ : ℝ) :
    HasDerivAt (deriv theta1Canon) ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * theta1Canon ξ -
      1 + (Real.pi / 2) * (Real.cosh ξ)⁻¹) ξ := by
  rw [theta1Canon_def]; convert hasDerivAt_deriv_theta1 1 (Real.pi / 2) (-1) ξ using 1; ring

lemma inv_cosh_le_two_exp_neg_abs (ξ : ℝ) : (Real.cosh ξ)⁻¹ ≤ 2 * Real.exp (-|ξ|) := by
  have hexp : Real.exp |ξ| ≤ 2 * Real.cosh ξ := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
    rcases abs_cases ξ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-ξ)]
    · linarith [Real.exp_pos ξ]
  rw [show (Real.cosh ξ)⁻¹ = 2 * (2 * Real.cosh ξ)⁻¹ by ring, Real.exp_neg]
  linarith [inv_anti₀ (Real.exp_pos |ξ|) hexp]

lemma cosh_le_exp_abs (ξ : ℝ) : Real.cosh ξ ≤ Real.exp |ξ| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self ξ), Real.exp_le_exp.mpr (neg_le_abs ξ)]

lemma abs_pow_mul_exp_neg_le (k : ℕ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    |ξ| ^ k * Real.exp (-(a * |ξ|)) ≤
      (2 / a) ^ k * (Nat.factorial k : ℝ) * Real.exp (-((a / 2) * |ξ|)) := by
  have hf := Real.pow_div_factorial_le_exp ((a / 2) * |ξ|) (by positivity) k
  have hk : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : ((a / 2) * |ξ|) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((a / 2) * |ξ|) :=
    ((div_le_iff₀ hk).mp hf).trans_eq (mul_comm _ _)
  rw [mul_pow] at h1
  have hpow : |ξ| ^ k ≤ (2 / a) ^ k * (Nat.factorial k : ℝ) * Real.exp ((a / 2) * |ξ|) := by
    calc |ξ| ^ k = (2 / a) ^ k * ((a / 2) ^ k * |ξ| ^ k) := by
          rw [← mul_assoc, ← mul_pow,
            show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'], one_pow, one_mul]
      _ ≤ (2 / a) ^ k * ((Nat.factorial k : ℝ) * Real.exp ((a / 2) * |ξ|)) := by gcongr
      _ = _ := by ring
  calc |ξ| ^ k * Real.exp (-(a * |ξ|))
      ≤ ((2 / a) ^ k * (Nat.factorial k : ℝ) * Real.exp ((a / 2) * |ξ|)) *
          Real.exp (-(a * |ξ|)) := by gcongr
    _ = (2 / a) ^ k * (Nat.factorial k : ℝ) * Real.exp (-((a / 2) * |ξ|)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem integrable_abs_pow_mul_exp_neg_mul_abs (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * Real.exp (-(a * |ξ|))) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (half_pos ha)).const_mul
    ((2 / a) ^ k * (Nat.factorial k : ℝ))).mono' (by fun_prop)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact abs_pow_mul_exp_neg_le k ha ξ

theorem integrable_abs_pow_mul_inv_cosh (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * (Real.cosh ξ)⁻¹) := by
  refine ((integrable_abs_pow_mul_exp_neg_mul_abs k one_pos).const_mul 2).mono' (by fun_prop)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc |ξ| ^ k * (Real.cosh ξ)⁻¹ ≤ |ξ| ^ k * (2 * Real.exp (-|ξ|)) := by
        gcongr; exact inv_cosh_le_two_exp_neg_abs ξ
    _ = 2 * (|ξ| ^ k * Real.exp (-(1 * |ξ|))) := by ring_nf

theorem integrable_one_add_abs_mul_inv_cosh :
    Integrable (fun ξ : ℝ ↦ (1 + |ξ|) * (Real.cosh ξ)⁻¹) := by
  have h1 : Integrable (fun ξ : ℝ ↦ |ξ| * (Real.cosh ξ)⁻¹) :=
    (integrable_abs_pow_mul_inv_cosh 1).congr (Eventually.of_forall fun ξ ↦ by simp)
  exact (integrable_inv_cosh.add h1).congr
    (Eventually.of_forall fun ξ ↦ by simp [Pi.add_apply, add_mul])

theorem integrable_one_add_abs_mul_inv_cosh_sq :
    Integrable (fun ξ : ℝ ↦ (1 + |ξ|) * (Real.cosh ξ)⁻¹ ^ 2) := by
  refine integrable_one_add_abs_mul_inv_cosh.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
  have h1 : (Real.cosh ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh ξ)
  rw [Real.norm_of_nonneg (by positivity), sq]
  calc (1 + |ξ|) * ((Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹)
      ≤ (1 + |ξ|) * ((Real.cosh ξ)⁻¹ * 1) := by gcongr
    _ = (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by ring

theorem integrable_poly_mul_inv_cosh (p : ℝ → ℝ) {C : ℝ} {k : ℕ} (hp : Continuous p)
    (hbd : ∀ ξ : ℝ, |p ξ| ≤ C * (1 + |ξ|) ^ k) :
    Integrable (fun ξ : ℝ ↦ p ξ * (Real.cosh ξ)⁻¹) := by
  have hC : 0 ≤ C := by
    have h0 := hbd 0; simp only [abs_zero, add_zero, one_pow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  refine ((integrable_inv_cosh.add (integrable_abs_pow_mul_inv_cosh k)).const_mul
    (2 ^ k * C)).mono' ((hp.mul (Real.continuous_cosh.inv₀ fun ξ ↦
      (Real.cosh_pos ξ).ne')).aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
  have hpow : (1 + |ξ|) ^ k ≤ 2 ^ k * (1 + |ξ| ^ k) := by
    have ha : (1 + |ξ|) / 2 ≤ max 1 |ξ| := by
      rcases le_total 1 |ξ| with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
    have hm : max (1 : ℝ) |ξ| ^ k ≤ 1 + |ξ| ^ k := by
      rcases le_total 1 |ξ| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg ξ) k]
    calc (1 + |ξ|) ^ k = 2 ^ k * ((1 + |ξ|) / 2) ^ k := by rw [← mul_pow]; ring_nf
      _ ≤ 2 ^ k * max 1 |ξ| ^ k := by gcongr
      _ ≤ 2 ^ k * (1 + |ξ| ^ k) := by gcongr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
  calc |p ξ| * (Real.cosh ξ)⁻¹ ≤ (C * (1 + |ξ|) ^ k) * (Real.cosh ξ)⁻¹ := by gcongr; exact hbd ξ
    _ ≤ (C * (2 ^ k * (1 + |ξ| ^ k))) * (Real.cosh ξ)⁻¹ := by gcongr
    _ = (2 ^ k * C) * ((Real.cosh ξ)⁻¹ + |ξ| ^ k * (Real.cosh ξ)⁻¹) := by ring

lemma integral_of_odd_integrable {f : ℝ → ℝ} (hf : Integrable f)
    (hodd : ∀ ξ, f (-ξ) = -f ξ) : ∫ ξ : ℝ, f ξ = 0 := by
  have h1 : ∫ ξ in Set.Iic (0 : ℝ), f ξ = -(∫ ξ in Set.Ioi (0 : ℝ), f ξ) := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) f
    simp_rw [hodd, neg_zero, integral_neg] at hcomp; linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn, h1]; ring

private lemma theta1Canon_Iic_eq (ξ : ℝ) :
    ∫ t in Set.Iic ξ, (-1 - 1 * (Real.pi / 2) * (-1 * (Real.cosh t)⁻¹)) * homSol1 t =
      (Real.pi / 2 - Real.gudermannian ξ) - (Real.pi / 2) * (1 - Real.tanh ξ) := by
  have hint := integrable_forcing_mul_homSol1 1 (Real.pi / 2) (-1)
  have htot : ∫ t : ℝ, (-1 - 1 * (Real.pi / 2) * (-1 * (Real.cosh t)⁻¹)) * homSol1 t = 0 := by
    rw [integral_forcing_mul_homSol1]; ring
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := ξ) hint.integrableOn hint.integrableOn
  rw [htot] at hsplit
  have hIoi : ∫ t in Set.Ioi ξ, (-1 - 1 * (Real.pi / 2) * (-1 * (Real.cosh t)⁻¹)) * homSol1 t =
      -(Real.pi / 2 - Real.gudermannian ξ) + (Real.pi / 2) * (1 - Real.tanh ξ) := by
    simp_rw [show ∀ t : ℝ, (-1 - 1 * (Real.pi / 2) * (-1 * (Real.cosh t)⁻¹)) * homSol1 t =
        -(Real.cosh t)⁻¹ + (Real.pi / 2) * (Real.cosh t)⁻¹ ^ 2 from fun t ↦ by
      rw [homSol1_apply]; ring]
    rw [integral_add (f := fun t ↦ -(Real.cosh t)⁻¹)
        (integrable_inv_cosh.neg.congr (Eventually.of_forall fun _ ↦ rfl)).integrableOn
        (integrable_inv_cosh_sq.const_mul _).integrableOn,
      integral_neg, integral_const_mul]
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ Real.hasDerivAt_gudermannian x)
      (fun x _ ↦ (inv_pos.mpr (Real.cosh_pos x)).le)
      (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds)]
    rw [integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ ↦ by simpa [one_div, inv_pow] using Real.hasDerivAt_tanh x)
      (fun x _ ↦ sq_nonneg _) Real.tendsto_tanh_atTop]
  linarith

private lemma sub_arctan_le_cube_div_three {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y - Real.arctan y ∧ y - Real.arctan y ≤ y ^ 3 / 3 := by
  have hmono : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → f 0 = 0 →
      (∀ t, 0 ≤ t → 0 ≤ f' t) → ∀ x, 0 ≤ x → 0 ≤ f x := fun hf h0 hge x hx ↦
    h0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hf t).deriv ▸ hge t (interior_subset ht)) le_rfl hx hx
  have h0 : ∀ x, 0 ≤ x → 0 ≤ x - Real.arctan x :=
    hmono (f' := fun t ↦ 1 - (1 + t ^ 2)⁻¹)
      (fun t ↦ (hasDerivAt_id t).sub ((Real.hasDerivAt_arctan t).congr_deriv (one_div _)))
      (by simp) (fun t _ ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])))
  have h1 : ∀ x, 0 ≤ x → 0 ≤ x ^ 3 / 3 - (x - Real.arctan x) :=
    hmono (f' := fun t ↦ t ^ 2 - (1 - (1 + t ^ 2)⁻¹))
      (fun t ↦ (((hasDerivAt_pow 3 t).div_const 3).sub
        ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t))).congr_deriv (by ring))
      (by simp) (fun t _ ↦ by
        rw [sub_nonneg]
        calc 1 - (1 + t ^ 2)⁻¹ = t ^ 2 / (1 + t ^ 2) := by
              field_simp [(by positivity : 0 < 1 + t ^ 2).ne']; ring
          _ ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith [sq_nonneg t]))
  exact ⟨h0 y hy, sub_nonneg.mp (h1 y hy)⟩

private lemma abs_t_mul_inv_cosh_le_two (t : ℝ) : |t * (Real.cosh t)⁻¹| ≤ 2 := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
  have hexp : 1 + |t| ≤ 2 * Real.cosh t := by
    have h := Real.add_one_le_exp |t|
    have hc2 : Real.exp |t| ≤ 2 * Real.cosh t := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
      rcases abs_cases t with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht]
      · linarith [Real.exp_pos (-t)]
      · linarith [Real.exp_pos t]
    linarith
  calc |t| * (Real.cosh t)⁻¹ ≤ (2 * Real.cosh t) * (Real.cosh t)⁻¹ := by gcongr; linarith
    _ = 2 := by field_simp [hc.ne']

private noncomputable def theta1Rem (t : ℝ) : ℝ :=
  -t * (Real.cosh t)⁻¹ + (Real.pi / 2) * Real.tanh t + (Real.pi / 2) * t * (Real.cosh t)⁻¹ ^ 2

private lemma continuous_theta1Rem : Continuous theta1Rem :=
  ((continuous_id.neg.mul (Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne')).add
    (continuous_const.mul Real.continuous_tanh)).add
    ((continuous_const.mul continuous_id).mul
      ((Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne').pow 2))

private lemma abs_theta1Rem_le (t : ℝ) : |theta1Rem t| ≤ 2 + 3 * (Real.pi / 2) := by
  have h1 : |-t * (Real.cosh t)⁻¹| ≤ 2 := by simpa using abs_t_mul_inv_cosh_le_two t
  have h2 : |(Real.pi / 2) * Real.tanh t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one t).le
  have h3 : |(Real.pi / 2) * t * (Real.cosh t)⁻¹ ^ 2| ≤ 2 * (Real.pi / 2) := by
    have hc1 : |(Real.cosh t)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
      exact inv_le_one_of_one_le₀ (Real.one_le_cosh t)
    rw [show (Real.pi / 2) * t * (Real.cosh t)⁻¹ ^ 2 =
        (Real.pi / 2) * (t * (Real.cosh t)⁻¹) * (Real.cosh t)⁻¹ by ring,
      abs_mul, abs_mul, abs_of_pos (by positivity)]
    calc Real.pi / 2 * |t * (Real.cosh t)⁻¹| * |(Real.cosh t)⁻¹|
        ≤ Real.pi / 2 * 2 * 1 := by gcongr; exact abs_t_mul_inv_cosh_le_two t
      _ = 2 * (Real.pi / 2) := by ring
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)

private lemma theta1Canon_I0_eq (ξ : ℝ) :
    ∫ t in (0 : ℝ)..ξ, (-1 - 1 * (Real.pi / 2) * (-1 * (Real.cosh t)⁻¹)) * homSol2 t =
      -(Real.cosh ξ - 1) + ∫ t in (0 : ℝ)..ξ, theta1Rem t := by
  have hsinh : ∫ t in (0 : ℝ)..ξ, (-Real.sinh t) = -(Real.cosh ξ - 1) := by
    rw [intervalIntegral.integral_neg]
    simpa using congrArg Neg.neg (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_cosh t) (Real.continuous_sinh.intervalIntegrable 0 ξ))
  have hns : Continuous (fun t : ℝ ↦ -Real.sinh t) := continuous_neg.comp Real.continuous_sinh
  rw [show (fun t : ℝ ↦ (-1 - 1 * (Real.pi / 2) * (-1 * (Real.cosh t)⁻¹)) * homSol2 t) =
      fun t ↦ (-Real.sinh t) + theta1Rem t from funext fun t ↦ by
        dsimp only [theta1Rem]; rw [homSol2_apply, Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.cosh_pos t).ne']; ring,
    intervalIntegral.integral_add (hns.intervalIntegrable 0 ξ)
      (continuous_theta1Rem.intervalIntegrable 0 ξ), hsinh]

private lemma theta1Canon_val_bound_ge_one {ξ : ℝ} (hξ : 1 ≤ ξ) :
    |theta1Canon ξ - 1| ≤ (20 + 6 * Real.pi) * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
  have hξ0 : 0 ≤ ξ := by linarith
  have hcpos : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have hspos : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr (by linarith)
  have hcs : Real.cosh ξ ≤ 2 * Real.sinh ξ := by
    have hexp2 : (3 : ℝ) ≤ Real.exp (2 * ξ) :=
      (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hmul : 3 * Real.exp (-ξ) ≤ Real.exp ξ := by
      calc 3 * Real.exp (-ξ) ≤ Real.exp (2 * ξ) * Real.exp (-ξ) := by gcongr
        _ = Real.exp ξ := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, Real.sinh_eq]; linarith
  have hsinv : (Real.sinh ξ)⁻¹ ≤ 2 * (Real.cosh ξ)⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hspos hcpos]; linarith
  have harc := sub_arctan_le_cube_div_three (inv_pos.mpr hspos).le
  have hgd : Real.pi / 2 - Real.gudermannian ξ = Real.arctan (Real.sinh ξ)⁻¹ := by
    rw [Real.gudermannian_def, Real.arctan_inv_of_pos hspos]
  have hgd_bd : |Real.pi / 2 - Real.gudermannian ξ| ≤ Real.pi := by
    have hm := Real.gudermannian_mem_Ioo ξ
    exact abs_le.mpr ⟨by linarith [hm.2, Real.pi_pos], by linarith [hm.1, Real.pi_pos]⟩
  have hexp_le : Real.exp (-ξ) ≤ 2 * (Real.cosh ξ)⁻¹ := by
    have h : Real.exp (-ξ) * Real.cosh ξ ≤ 2 := by
      rw [Real.cosh_eq]
      nlinarith [Real.exp_le_one_iff.mpr (by linarith : -ξ ≤ 0), (Real.exp_pos (-ξ)).le,
        show Real.exp (-ξ) * Real.exp ξ = 1 by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
    rwa [le_mul_inv_iff₀ hcpos]
  have h1tanh_bd : |1 - Real.tanh ξ| ≤ 2 := by
    have ht := abs_le.mp (Real.abs_tanh_lt_one ξ).le
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hRint : |∫ t in (0 : ℝ)..ξ, theta1Rem t| ≤ (2 + 3 * (Real.pi / 2)) * ξ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hξ0] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ξ) (f := theta1Rem)
        (C := 2 + 3 * (Real.pi / 2)) fun t _ ↦ by
          simpa [Real.norm_eq_abs] using abs_theta1Rem_le t
  have hcinv_le : (Real.cosh ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh ξ)
  have hc_nn : (0 : ℝ) ≤ (Real.cosh ξ)⁻¹ := (inv_pos.mpr hcpos).le
  have hc_abs : |(Real.cosh ξ)⁻¹| = (Real.cosh ξ)⁻¹ := abs_of_pos (inv_pos.mpr hcpos)
  have hsinh_arc : |Real.sinh ξ * (Real.pi / 2 - Real.gudermannian ξ) - 1| ≤
      (4 / 3 : ℝ) * (Real.cosh ξ)⁻¹ := by
    rw [hgd, show Real.sinh ξ * Real.arctan (Real.sinh ξ)⁻¹ - 1 =
        -(Real.sinh ξ * ((Real.sinh ξ)⁻¹ - Real.arctan (Real.sinh ξ)⁻¹)) by
          field_simp [hspos.ne']; ring,
      abs_neg, abs_mul, abs_of_pos hspos, abs_of_nonneg harc.1]
    calc Real.sinh ξ * ((Real.sinh ξ)⁻¹ - Real.arctan (Real.sinh ξ)⁻¹)
        ≤ Real.sinh ξ * ((Real.sinh ξ)⁻¹ ^ 3 / 3) := by gcongr; exact harc.2
      _ = (1 / 3 : ℝ) * (Real.sinh ξ)⁻¹ ^ 2 := by field_simp [hspos.ne']
      _ ≤ (1 / 3 : ℝ) * (2 * (Real.cosh ξ)⁻¹) ^ 2 := by gcongr
      _ = (4 / 3 : ℝ) * (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹ := by ring
      _ ≤ (4 / 3 : ℝ) * (Real.cosh ξ)⁻¹ * 1 := by gcongr
      _ = _ := by ring
  have hsplit_val : theta1Canon ξ - 1 =
      -(1 / 2) * (Real.cosh ξ)⁻¹ - (1 / 2) * (Real.cosh ξ)⁻¹ * (∫ t in (0 : ℝ)..ξ, theta1Rem t) +
        (1 / 2) * (Real.sinh ξ * (Real.pi / 2 - Real.gudermannian ξ) - 1) +
        (1 / 2) * ξ * (Real.cosh ξ)⁻¹ * (Real.pi / 2 - Real.gudermannian ξ) -
        (Real.pi / 4) * Real.tanh ξ * Real.exp (-ξ) -
        (Real.pi / 4) * ξ * (Real.cosh ξ)⁻¹ * (1 - Real.tanh ξ) := by
    rw [theta1Canon_apply, theta1_apply, theta1Canon_I0_eq ξ, theta1Canon_Iic_eq ξ, homSol1_apply,
      homSol2_apply, Real.one_sub_tanh, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcpos.ne']; ring
  have h1 : |-(1 / 2 : ℝ) * (Real.cosh ξ)⁻¹| = (1 / 2) * (Real.cosh ξ)⁻¹ := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by norm_num), hc_abs]
  have h2 : |(1 / 2 : ℝ) * (Real.cosh ξ)⁻¹ * (∫ t in (0 : ℝ)..ξ, theta1Rem t)| ≤
      (1 + 3 * Real.pi / 4) * ξ * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), hc_abs]
    calc (1 / 2) * (Real.cosh ξ)⁻¹ * |∫ t in (0 : ℝ)..ξ, theta1Rem t|
        ≤ (1 / 2) * (Real.cosh ξ)⁻¹ * ((2 + 3 * (Real.pi / 2)) * ξ) := by gcongr
      _ = (1 + 3 * Real.pi / 4) * ξ * (Real.cosh ξ)⁻¹ := by ring
  have h3 : |(1 / 2 : ℝ) * (Real.sinh ξ * (Real.pi / 2 - Real.gudermannian ξ) - 1)| ≤
      (2 / 3 : ℝ) * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have h4 : |(1 / 2 : ℝ) * ξ * (Real.cosh ξ)⁻¹ * (Real.pi / 2 - Real.gudermannian ξ)| ≤
      (Real.pi / 2) * ξ * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hξ0, hc_abs]
    calc (1 / 2) * ξ * (Real.cosh ξ)⁻¹ * |Real.pi / 2 - Real.gudermannian ξ|
        ≤ (1 / 2) * ξ * (Real.cosh ξ)⁻¹ * Real.pi := by gcongr
      _ = (Real.pi / 2) * ξ * (Real.cosh ξ)⁻¹ := by ring
  have h5 : |(Real.pi / 4) * Real.tanh ξ * Real.exp (-ξ)| ≤ (Real.pi / 2) * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos (-ξ))]
    calc Real.pi / 4 * |Real.tanh ξ| * Real.exp (-ξ)
        ≤ Real.pi / 4 * 1 * (2 * (Real.cosh ξ)⁻¹) := by
          gcongr; exact (Real.abs_tanh_lt_one ξ).le
      _ = (Real.pi / 2) * (Real.cosh ξ)⁻¹ := by ring
  have h6 : |(Real.pi / 4) * ξ * (Real.cosh ξ)⁻¹ * (1 - Real.tanh ξ)| ≤
      (Real.pi / 2) * ξ * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg hξ0, hc_abs]
    calc Real.pi / 4 * ξ * (Real.cosh ξ)⁻¹ * |1 - Real.tanh ξ|
        ≤ Real.pi / 4 * ξ * (Real.cosh ξ)⁻¹ * 2 := by gcongr
      _ = (Real.pi / 2) * ξ * (Real.cosh ξ)⁻¹ := by ring
  have htri : |theta1Canon ξ - 1| ≤
      |-(1 / 2 : ℝ) * (Real.cosh ξ)⁻¹| +
      |(1 / 2 : ℝ) * (Real.cosh ξ)⁻¹ * (∫ t in (0 : ℝ)..ξ, theta1Rem t)| +
      |(1 / 2 : ℝ) * (Real.sinh ξ * (Real.pi / 2 - Real.gudermannian ξ) - 1)| +
      |(1 / 2 : ℝ) * ξ * (Real.cosh ξ)⁻¹ * (Real.pi / 2 - Real.gudermannian ξ)| +
      |(Real.pi / 4) * Real.tanh ξ * Real.exp (-ξ)| +
      |(Real.pi / 4) * ξ * (Real.cosh ξ)⁻¹ * (1 - Real.tanh ξ)| := by
    rw [hsplit_val]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  rw [abs_of_nonneg hξ0]
  have hsum : (1 / 2 : ℝ) * (Real.cosh ξ)⁻¹ + (1 + 3 * Real.pi / 4) * ξ * (Real.cosh ξ)⁻¹ +
      (2 / 3) * (Real.cosh ξ)⁻¹ + (Real.pi / 2) * ξ * (Real.cosh ξ)⁻¹ +
      (Real.pi / 2) * (Real.cosh ξ)⁻¹ + (Real.pi / 2) * ξ * (Real.cosh ξ)⁻¹ ≤
      (20 + 6 * Real.pi) * (1 + ξ) * (Real.cosh ξ)⁻¹ := by
    have hcoeff : (7 / 6 + Real.pi / 2 : ℝ) + (1 + 7 * Real.pi / 4) * ξ ≤
        (20 + 6 * Real.pi) * (1 + ξ) := by nlinarith [Real.pi_pos]
    calc _ = ((7 / 6 + Real.pi / 2) + (1 + 7 * Real.pi / 4) * ξ) * (Real.cosh ξ)⁻¹ := by ring
      _ ≤ (20 + 6 * Real.pi) * (1 + ξ) * (Real.cosh ξ)⁻¹ := by gcongr
  linarith

private lemma theta1Canon_deriv_bound_ge_one {ξ : ℝ} (hξ : 1 ≤ ξ) :
    |deriv theta1Canon ξ| ≤ (20 + 6 * Real.pi) * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
  have hξ0 : 0 ≤ ξ := by linarith
  have hcpos : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have hspos : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr (by linarith)
  have hcs : Real.cosh ξ ≤ 2 * Real.sinh ξ := by
    have hexp2 : (3 : ℝ) ≤ Real.exp (2 * ξ) :=
      (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hmul : 3 * Real.exp (-ξ) ≤ Real.exp ξ := by
      calc 3 * Real.exp (-ξ) ≤ Real.exp (2 * ξ) * Real.exp (-ξ) := by gcongr
        _ = Real.exp ξ := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, Real.sinh_eq]; linarith
  have hsinv : (Real.sinh ξ)⁻¹ ≤ 2 * (Real.cosh ξ)⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hspos hcpos]; linarith
  have harc := sub_arctan_le_cube_div_three (inv_pos.mpr hspos).le
  have hgd : Real.pi / 2 - Real.gudermannian ξ = Real.arctan (Real.sinh ξ)⁻¹ := by
    rw [Real.gudermannian_def, Real.arctan_inv_of_pos hspos]
  have hgd_bd : |Real.pi / 2 - Real.gudermannian ξ| ≤ Real.pi := by
    have hm := Real.gudermannian_mem_Ioo ξ
    exact abs_le.mpr ⟨by linarith [hm.2, Real.pi_pos], by linarith [hm.1, Real.pi_pos]⟩
  have hexp_le : Real.exp (-ξ) ≤ 2 * (Real.cosh ξ)⁻¹ := by
    have h : Real.exp (-ξ) * Real.cosh ξ ≤ 2 := by
      rw [Real.cosh_eq]
      nlinarith [Real.exp_le_one_iff.mpr (by linarith : -ξ ≤ 0), (Real.exp_pos (-ξ)).le,
        show Real.exp (-ξ) * Real.exp ξ = 1 by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
    rwa [le_mul_inv_iff₀ hcpos]
  have h1tanh_bd : |1 - Real.tanh ξ| ≤ 2 := by
    have ht := abs_le.mp (Real.abs_tanh_lt_one ξ).le
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hRint : |∫ t in (0 : ℝ)..ξ, theta1Rem t| ≤ (2 + 3 * (Real.pi / 2)) * ξ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hξ0] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ξ) (f := theta1Rem)
        (C := 2 + 3 * (Real.pi / 2)) fun t _ ↦ by
          simpa [Real.norm_eq_abs] using abs_theta1Rem_le t
  have hcinv_le : (Real.cosh ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh ξ)
  have hc_nn : (0 : ℝ) ≤ (Real.cosh ξ)⁻¹ := (inv_pos.mpr hcpos).le
  have hc_abs : |(Real.cosh ξ)⁻¹| = (Real.cosh ξ)⁻¹ := abs_of_pos (inv_pos.mpr hcpos)
  have hderiv_eq : deriv theta1Canon ξ =
      (1 / 2) * Real.cosh ξ * (Real.arctan (Real.sinh ξ)⁻¹ - (Real.sinh ξ)⁻¹) +
      (1 / 2) * (Real.cosh ξ * (Real.sinh ξ)⁻¹ - Real.tanh ξ) +
      (1 / 2) * Real.tanh ξ * (Real.cosh ξ)⁻¹ * (1 + ∫ t in (0 : ℝ)..ξ, theta1Rem t) -
      (Real.pi / 4) * Real.exp (-ξ) +
      (1 / 2) * (1 - ξ * Real.tanh ξ) * (Real.cosh ξ)⁻¹ *
        ((Real.pi / 2 - Real.gudermannian ξ) - (Real.pi / 2) * (1 - Real.tanh ξ)) := by
    have hd := (hasDerivAt_theta1 1 (Real.pi / 2) (-1) ξ).deriv
    rw [← theta1Canon_def] at hd
    rw [hd, theta1Canon_I0_eq ξ, theta1Canon_Iic_eq ξ, deriv_homSol1, deriv_homSol2, hgd,
      Real.one_sub_tanh, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcpos.ne']; ring
  have h1 : |(1 / 2 : ℝ) * Real.cosh ξ * (Real.arctan (Real.sinh ξ)⁻¹ - (Real.sinh ξ)⁻¹)| ≤
      (4 / 3 : ℝ) * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hcpos, ← abs_neg, neg_sub,
      abs_of_nonneg harc.1]
    calc (1 / 2) * Real.cosh ξ * ((Real.sinh ξ)⁻¹ - Real.arctan (Real.sinh ξ)⁻¹)
        ≤ (1 / 2) * Real.cosh ξ * ((Real.sinh ξ)⁻¹ ^ 3 / 3) := by gcongr; exact harc.2
      _ ≤ (1 / 2) * Real.cosh ξ * ((2 * (Real.cosh ξ)⁻¹) ^ 3 / 3) := by gcongr
      _ = (4 / 3 : ℝ) * (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹ := by field_simp [hcpos.ne']; ring
      _ ≤ (4 / 3 : ℝ) * (Real.cosh ξ)⁻¹ * 1 := by gcongr
      _ = _ := by ring
  have h2 : |(1 / 2 : ℝ) * (Real.cosh ξ * (Real.sinh ξ)⁻¹ - Real.tanh ξ)| ≤
      (Real.cosh ξ)⁻¹ := by
    have hid : Real.cosh ξ * (Real.sinh ξ)⁻¹ - Real.tanh ξ =
        (Real.sinh ξ * Real.cosh ξ)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hspos.ne', hcpos.ne']
      linear_combination Real.cosh_sq_sub_sinh_sq ξ
    rw [hid, abs_mul, abs_of_pos (by norm_num), abs_of_pos (inv_pos.mpr (mul_pos hspos hcpos)),
      mul_inv]
    calc (1 / 2 : ℝ) * ((Real.sinh ξ)⁻¹ * (Real.cosh ξ)⁻¹)
        = ((1 / 2 : ℝ) * (Real.sinh ξ)⁻¹) * (Real.cosh ξ)⁻¹ := by ring
      _ ≤ ((1 / 2 : ℝ) * (2 * (Real.cosh ξ)⁻¹)) * (Real.cosh ξ)⁻¹ := by gcongr
      _ = (Real.cosh ξ)⁻¹ * (Real.cosh ξ)⁻¹ := by ring
      _ ≤ (Real.cosh ξ)⁻¹ * 1 := by gcongr
      _ = _ := by ring
  have h3 : |(1 / 2 : ℝ) * Real.tanh ξ * (Real.cosh ξ)⁻¹ * (1 + ∫ t in (0 : ℝ)..ξ, theta1Rem t)| ≤
      ((1 / 2 : ℝ) + (1 + 3 * Real.pi / 4) * ξ) * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), hc_abs]
    have h1r : |1 + ∫ t in (0 : ℝ)..ξ, theta1Rem t| ≤ 1 + (2 + 3 * (Real.pi / 2)) * ξ :=
      (abs_add_le _ _).trans (by rw [abs_one]; gcongr)
    calc (1 / 2) * |Real.tanh ξ| * (Real.cosh ξ)⁻¹ * |1 + ∫ t in (0 : ℝ)..ξ, theta1Rem t|
        ≤ (1 / 2) * 1 * (Real.cosh ξ)⁻¹ * (1 + (2 + 3 * (Real.pi / 2)) * ξ) := by
          gcongr; exact (Real.abs_tanh_lt_one ξ).le
      _ = _ := by ring
  have h4 : |(Real.pi / 4) * Real.exp (-ξ)| ≤ (Real.pi / 2) * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos (-ξ))]
    calc (Real.pi / 4) * Real.exp (-ξ) ≤ (Real.pi / 4) * (2 * (Real.cosh ξ)⁻¹) := by gcongr
      _ = _ := by ring
  have h5 : |(1 / 2 : ℝ) * (1 - ξ * Real.tanh ξ) * (Real.cosh ξ)⁻¹ *
        ((Real.pi / 2 - Real.gudermannian ξ) - (Real.pi / 2) * (1 - Real.tanh ξ))| ≤
      Real.pi * (1 + ξ) * (Real.cosh ξ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), hc_abs]
    have h1x : |1 - ξ * Real.tanh ξ| ≤ 1 + ξ := by
      refine (abs_sub _ _).trans ?_; rw [abs_one, abs_mul, abs_of_nonneg hξ0]
      linarith [mul_le_of_le_one_right hξ0 (Real.abs_tanh_lt_one ξ).le]
    have hg2 : |(Real.pi / 2 - Real.gudermannian ξ) - (Real.pi / 2) * (1 - Real.tanh ξ)| ≤
        2 * Real.pi := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (Real.pi / 2), abs_of_pos (by positivity : 0 < Real.pi / 2)]
      calc |Real.pi / 2 - Real.gudermannian ξ| + (Real.pi / 2) * |1 - Real.tanh ξ|
          ≤ Real.pi + (Real.pi / 2) * 2 := by gcongr
        _ = 2 * Real.pi := by ring
    calc (1 / 2) * |1 - ξ * Real.tanh ξ| * (Real.cosh ξ)⁻¹ *
          |(Real.pi / 2 - Real.gudermannian ξ) - (Real.pi / 2) * (1 - Real.tanh ξ)|
        ≤ (1 / 2) * (1 + ξ) * (Real.cosh ξ)⁻¹ * (2 * Real.pi) := by gcongr
      _ = _ := by ring
  have htri : |deriv theta1Canon ξ| ≤
      |(1 / 2 : ℝ) * Real.cosh ξ * (Real.arctan (Real.sinh ξ)⁻¹ - (Real.sinh ξ)⁻¹)| +
      |(1 / 2 : ℝ) * (Real.cosh ξ * (Real.sinh ξ)⁻¹ - Real.tanh ξ)| +
      |(1 / 2 : ℝ) * Real.tanh ξ * (Real.cosh ξ)⁻¹ * (1 + ∫ t in (0 : ℝ)..ξ, theta1Rem t)| +
      |(Real.pi / 4) * Real.exp (-ξ)| +
      |(1 / 2 : ℝ) * (1 - ξ * Real.tanh ξ) * (Real.cosh ξ)⁻¹ *
        ((Real.pi / 2 - Real.gudermannian ξ) - (Real.pi / 2) * (1 - Real.tanh ξ))| := by
    rw [hderiv_eq]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  rw [abs_of_nonneg hξ0]
  have hsum : (4 / 3 : ℝ) * (Real.cosh ξ)⁻¹ + (Real.cosh ξ)⁻¹ +
      ((1 / 2 : ℝ) + (1 + 3 * Real.pi / 4) * ξ) * (Real.cosh ξ)⁻¹ +
      (Real.pi / 2) * (Real.cosh ξ)⁻¹ + Real.pi * (1 + ξ) * (Real.cosh ξ)⁻¹ ≤
      (20 + 6 * Real.pi) * (1 + ξ) * (Real.cosh ξ)⁻¹ := by
    have hcoeff : (17 / 6 + 3 * Real.pi / 2 : ℝ) + (1 + 7 * Real.pi / 4) * ξ ≤
        (20 + 6 * Real.pi) * (1 + ξ) := by nlinarith [Real.pi_pos]
    calc _ = ((17 / 6 + 3 * Real.pi / 2) + (1 + 7 * Real.pi / 4) * ξ) * (Real.cosh ξ)⁻¹ := by ring
      _ ≤ (20 + 6 * Real.pi) * (1 + ξ) * (Real.cosh ξ)⁻¹ := by gcongr
  linarith

theorem theta1Canon_exp_bounds :
    ∃ C > 0, ∀ ξ : ℝ,
      |theta1Canon ξ - 1| ≤ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ ∧
      |deriv theta1Canon ξ| ≤ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
  let C₁ : ℝ := 20 + 6 * Real.pi
  have hC₁ : 0 < C₁ := by positivity
  have hc_t1 : Continuous fun ξ : ℝ ↦ |theta1Canon ξ - 1| :=
    (((contDiff_theta1 1 (Real.pi / 2) (-1)).continuous.comp continuous_id).sub
      continuous_const).abs
  have hc_dt1 : Continuous fun ξ : ℝ ↦ |deriv theta1Canon ξ| :=
    (continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_deriv_theta1Canon ξ).continuousAt).abs
  obtain ⟨ξ₁, _, hmax1⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hc_t1.continuousOn
  obtain ⟨ξ₂, _, hmax2⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hc_dt1.continuousOn
  let M := max |theta1Canon ξ₁ - 1| |deriv theta1Canon ξ₂|
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  let C := max C₁ (M * Real.cosh 1 + 1)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hmid : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1,
      |theta1Canon ξ - 1| ≤ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ ∧
      |deriv theta1Canon ξ| ≤ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := fun ξ hξ ↦ by
    have hcosh_le : Real.cosh ξ ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by simpa using abs_le.mpr ⟨hξ.1, hξ.2⟩)
    have h1 : (1 : ℝ) ≤ Real.cosh 1 * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by
      rw [le_mul_inv_iff₀ (Real.cosh_pos ξ), one_mul]
      exact hcosh_le.trans
        (le_mul_of_one_le_right (Real.cosh_pos 1).le (by linarith [abs_nonneg ξ]))
    have hMC : M * Real.cosh 1 ≤ C :=
      (by linarith : M * Real.cosh 1 ≤ M * Real.cosh 1 + 1).trans (le_max_right _ _)
    have hc_nn : 0 ≤ (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by positivity
    refine ⟨?_, ?_⟩
    · calc |theta1Canon ξ - 1| ≤ |theta1Canon ξ₁ - 1| := hmax1 hξ
        _ ≤ M := le_max_left _ _
        _ ≤ M * (Real.cosh 1 * (1 + |ξ|) * (Real.cosh ξ)⁻¹) := le_mul_of_one_le_right hMnn h1
        _ = (M * Real.cosh 1) * ((1 + |ξ|) * (Real.cosh ξ)⁻¹) := by ring
        _ ≤ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by nlinarith
    · calc |deriv theta1Canon ξ| ≤ |deriv theta1Canon ξ₂| := hmax2 hξ
        _ ≤ M := le_max_right _ _
        _ ≤ M * (Real.cosh 1 * (1 + |ξ|) * (Real.cosh ξ)⁻¹) := le_mul_of_one_le_right hMnn h1
        _ = (M * Real.cosh 1) * ((1 + |ξ|) * (Real.cosh ξ)⁻¹) := by ring
        _ ≤ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by nlinarith
  refine ⟨C, hC, fun ξ ↦ ?_⟩
  rcases le_or_gt 1 ξ with h1 | hlt1
  · have hnn : 0 ≤ (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by positivity
    have hC1 : C₁ ≤ C := le_max_left _ _
    exact ⟨(theta1Canon_val_bound_ge_one h1).trans (by nlinarith),
      (theta1Canon_deriv_bound_ge_one h1).trans (by nlinarith)⟩
  · rcases le_or_gt ξ (-1) with hm1 | hgt_m1
    · have h1 := theta1Canon_val_bound_ge_one (ξ := -ξ) (by linarith)
      have h2 := theta1Canon_deriv_bound_ge_one (ξ := -ξ) (by linarith)
      rw [theta1Canon_neg ξ, abs_neg, Real.cosh_neg] at h1
      rw [deriv_theta1Canon_neg, abs_neg, abs_neg, Real.cosh_neg] at h2
      have hnn : 0 ≤ (1 + |ξ|) * (Real.cosh ξ)⁻¹ := by positivity
      have hC1 : C₁ ≤ C := le_max_left _ _
      exact ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩
    · exact hmid ξ ⟨hgt_m1.le, hlt1.le⟩

theorem integrable_deriv_theta1Canon : Integrable (deriv theta1Canon) := by
  obtain ⟨C, _, hbd⟩ := theta1Canon_exp_bounds
  refine (integrable_one_add_abs_mul_inv_cosh.const_mul C).mono'
    (continuous_iff_continuousAt.mpr fun ξ ↦
      (hasDerivAt_deriv_theta1Canon ξ).continuousAt).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact (hbd ξ).2.trans_eq (by ring))

theorem integrable_deriv_theta1Canon_sq : Integrable (fun ξ ↦ deriv theta1Canon ξ ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := theta1Canon_exp_bounds
  have hb : ∀ ξ : ℝ, |deriv theta1Canon ξ| ≤ 4 * C := fun ξ ↦ by
    have h1 : (1 + |ξ|) * (Real.cosh ξ)⁻¹ ≤ 4 := by
      have hle : 1 + |ξ| ≤ 2 * Real.exp |ξ| := by linarith [Real.add_one_le_exp |ξ|, abs_nonneg ξ]
      calc (1 + |ξ|) * (Real.cosh ξ)⁻¹ ≤ (2 * Real.exp |ξ|) * (2 * Real.exp (-|ξ|)) := by
            gcongr; exact inv_cosh_le_two_exp_neg_abs ξ
        _ = 4 := by rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num
    nlinarith [(hbd ξ).2]
  refine (integrable_deriv_theta1Canon.norm.const_mul (4 * C)).mono'
    ((continuous_iff_continuousAt.mpr fun ξ ↦
      (hasDerivAt_deriv_theta1Canon ξ).continuousAt).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb ξ) (abs_nonneg _))

theorem bdd_theta1Canon : ∃ M > 0, ∀ ξ : ℝ, |theta1Canon ξ| ≤ M := by
  obtain ⟨C, hC, hbd⟩ := theta1Canon_exp_bounds
  refine ⟨1 + 4 * C, by linarith, fun ξ ↦ ?_⟩
  have h1 : (1 + |ξ|) * (Real.cosh ξ)⁻¹ ≤ 4 := by
    have hle : 1 + |ξ| ≤ 2 * Real.exp |ξ| := by
      linarith [Real.add_one_le_exp |ξ|, abs_nonneg ξ]
    calc (1 + |ξ|) * (Real.cosh ξ)⁻¹ ≤ (2 * Real.exp |ξ|) * (2 * Real.exp (-|ξ|)) := by
          gcongr; exact inv_cosh_le_two_exp_neg_abs ξ
      _ = 4 := by rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num
  have htri : |theta1Canon ξ| ≤ |theta1Canon ξ - 1| + 1 := by
    simpa using abs_add_le (theta1Canon ξ - 1) 1
  nlinarith [(hbd ξ).1]

theorem integrable_deriv_deriv_theta1Canon : Integrable (deriv (deriv theta1Canon)) := by
  obtain ⟨C, _, hbd⟩ := theta1Canon_exp_bounds
  obtain ⟨M, _, hM⟩ := bdd_theta1Canon
  rw [show deriv (deriv theta1Canon) = fun ξ : ℝ ↦
      (theta1Canon ξ - 1) - 2 * (Real.cosh ξ)⁻¹ ^ 2 * theta1Canon ξ +
        (Real.pi / 2) * (Real.cosh ξ)⁻¹ from funext fun ξ ↦ by
      rw [(hasDerivAt_deriv_theta1Canon ξ).deriv]; ring]
  have h1 : Integrable (fun ξ : ℝ ↦ theta1Canon ξ - 1) :=
    (integrable_one_add_abs_mul_inv_cosh.const_mul C).mono'
      (((contDiff_theta1 1 (Real.pi / 2) (-1)).continuous.comp continuous_id).sub
        continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact (hbd ξ).1.trans_eq (by ring))
  have h2 : Integrable (fun ξ : ℝ ↦ 2 * (Real.cosh ξ)⁻¹ ^ 2 * theta1Canon ξ) :=
    (integrable_inv_cosh_sq.const_mul (2 * M)).mono'
      (((continuous_const.mul ((Real.continuous_cosh.inv₀ fun ξ ↦
        (Real.cosh_pos ξ).ne').pow 2)).mul
        ((contDiff_theta1 1 (Real.pi / 2)
          (-1)).continuous.comp continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_pow,
          abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
        calc 2 * (Real.cosh ξ)⁻¹ ^ 2 * |theta1Canon ξ| ≤ 2 * (Real.cosh ξ)⁻¹ ^ 2 * M := by
              gcongr; exact hM ξ
          _ = 2 * M * (Real.cosh ξ)⁻¹ ^ 2 := by ring)
  exact (h1.sub h2).add (integrable_inv_cosh.const_mul _)

theorem tendsto_deriv_theta1Canon_atTop : Tendsto (deriv theta1Canon) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := theta1Canon_exp_bounds
  have ht1 : Tendsto (fun ξ : ℝ ↦ Real.exp (-|ξ|)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop)
  have ht2 : Tendsto (fun ξ : ℝ ↦ |ξ| * Real.exp (-|ξ|)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_abs_atTop_atTop).congr
      fun ξ ↦ by simp
  have hlim : Tendsto (fun ξ : ℝ ↦ C * (1 + |ξ|) * (Real.cosh ξ)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun ξ ↦ by positivity) (fun ξ ↦ ?_)
      (by simpa using (ht1.add ht2).const_mul (2 * C))
    calc C * (1 + |ξ|) * (Real.cosh ξ)⁻¹ ≤ C * (1 + |ξ|) * (2 * Real.exp (-|ξ|)) := by
          gcongr; exact inv_cosh_le_two_exp_neg_abs ξ
      _ = 2 * C * (Real.exp (-|ξ|) + |ξ| * Real.exp (-|ξ|)) := by ring
  refine squeeze_zero_norm' ?_ hlim
  exact Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using (hbd ξ).2

theorem tendsto_deriv_theta1Canon_atBot : Tendsto (deriv theta1Canon) atBot (𝓝 0) := by
  have h := tendsto_deriv_theta1Canon_atTop.neg.comp tendsto_neg_atBot_atTop
  rw [neg_zero] at h
  exact h.congr fun ξ ↦ by simp [deriv_theta1Canon_neg]

/-- Orthogonality `∫ Θ₀' Θ₁' dξ = 0` (`DWcurrent.tex:394`): `Θ₀'` is even and `Θ₁'` is odd. -/
theorem integral_deriv_theta0Canon_mul_deriv_theta1Canon :
    ∫ ξ : ℝ, deriv theta0Canon ξ * deriv theta1Canon ξ = 0 := by
  have hint : Integrable (fun ξ : ℝ ↦ deriv theta0Canon ξ * deriv theta1Canon ξ) := by
    refine integrable_deriv_theta1Canon.mono
      ((continuous_iff_continuousAt.mpr fun ξ ↦
        (hasDerivAt_deriv_theta0Canon ξ).continuousAt).mul
        (continuous_iff_continuousAt.mpr fun ξ ↦
          (hasDerivAt_deriv_theta1Canon ξ).continuousAt)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, deriv_theta0Canon, abs_neg,
      abs_of_pos (inv_pos.mpr (Real.cosh_pos ξ))]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_cosh ξ))
  have hodd : ∀ ξ : ℝ,
      deriv theta0Canon (-ξ) * deriv theta1Canon (-ξ) =
        -(deriv theta0Canon ξ * deriv theta1Canon ξ) := fun ξ ↦ by
    rw [deriv_theta0Canon_neg, deriv_theta1Canon_neg]; ring
  exact integral_of_odd_integrable hint hodd

end Papers.arxiv_2509_22241
