module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Bauer, Alice Le Brigant, Cy Maor, "A Riemannian viewpoint on the Amari-Cencov
alpha-connections and Proudman-Johnson equations", arXiv:2508.00371 (v1),
https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2508_00371.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-Dimensional Exponential Families and Metricity of $\alpha$-Connections

Formalization of the exponential-family results of Section 4.3 (lines 1084–1210 of `alpha_v2.tex`)
of Martin Bauer, Alice Le Brigant, and Cy Maor, *A Riemannian viewpoint on the Amari-Čencov
$\alpha$-connections and Proudman-Johnson equations* (`arXiv:2508.00371v1`), under standard Lean
axioms:
- **Exponential family geometry**: `expFamilyDensity`,
  `integral_partialDeriv_logDensity_expFamily`, `paramFisherRao_expFamily`,
  `paramAlphaChristoffelFirst_expFamily`, `paramAlphaChristoffelSecond_expFamily`, and
  `coordCurvature_expFamily` (`\label{exp_family}`, lines 1085–1137).
- **Two-dimensional metricity dichotomy**: on open `Θ \subseteq \mathbb{R}^2` with
  positive-definite non-flat Fisher–Rao metric, `\nabla^{(\alpha)}` is Levi-Civita for `1`,
  `\mathrm{Hess}\,F`, and `(\mathrm{Hess}\,F)^2` at `\alpha = 1, 0, -1`
  (`isLeviCivitaCoord_expFamily_one`, `isLeviCivitaCoord_expFamily_zero`,
  `isLeviCivitaCoord_expFamily_neg_one`), and non-metric for `\alpha \notin \{-1, 0, 1\}`
  (`not_exists_isLeviCivitaCoord_expFamily_two`, `exists_isLeviCivitaCoord_expFamily_two_iff`;
  `\label{prop:exponential}`, lines 1140–1210).
- **One-dimensional Gaussian witness**: see `Papers.arxiv_2508_00371.GaussianFamily`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

/-! ### Exponential Family Definition and Log-Density Derivatives -/

section ExponentialFamilyDef

variable {n d : ℕ}

/-- Density `p(x, \theta) = \exp(h(x) + \theta \cdot \varphi(x) - F(\theta))` of an exponential
family with base log-carrier `h`, sufficient statistics `\varphi`, and log-partition `F`. -/
@[expose] def expFamilyDensity (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) : ℝ :=
  Real.exp (h x + ∑ i : Fin d, θ i * φ x i - F θ)

/-- Definitional equality for `expFamilyDensity`. -/
theorem expFamilyDensity_def (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) :
    expFamilyDensity h φ F x θ = Real.exp (h x + ∑ i : Fin d, θ i * φ x i - F θ) := rfl

@[simp, grind =] theorem expFamilyDensity_apply (h : (Fin n → ℝ) → ℝ)
    (φ : (Fin n → ℝ) → (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) :
    expFamilyDensity h φ F x θ = Real.exp (h x + ∑ i : Fin d, θ i * φ x i - F θ) := rfl

/-- Strict positivity of `expFamilyDensity`. -/
theorem expFamilyDensity_pos (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) :
    0 < expFamilyDensity h φ F x θ := Real.exp_pos _

private lemma logDensity_expFamily (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) :
    logDensity (expFamilyDensity h φ F) x θ = h x + ∑ m : Fin d, θ m * φ x m - F θ := by
  rw [logDensity_apply, expFamilyDensity_apply, Real.log_exp]

private lemma contDiffOn_pd1 {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hf : ContDiffOn ℝ 2 f Θ) (i : Fin d) :
    ContDiffOn ℝ 1 (partialDeriv i f) Θ := contDiffOn_partialDeriv (m := 1) hf hΘ (by norm_num) i

private lemma contDiffOn_pd2 {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hf : ContDiffOn ℝ 3 f Θ) (i : Fin d) :
    ContDiffOn ℝ 2 (partialDeriv i f) Θ := contDiffOn_partialDeriv (m := 2) hf hΘ (by norm_num) i

private lemma contDiffOn_pd3 {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hf : ContDiffOn ℝ 4 f Θ) (i : Fin d) :
    ContDiffOn ℝ 3 (partialDeriv i f) Θ := contDiffOn_partialDeriv (m := 3) hf hΘ (by norm_num) i

private lemma partialDeriv_logDensity_expFamily {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hF : ContDiffOn ℝ 1 F Θ) (h : (Fin n → ℝ) → ℝ)
    (φ : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i : Fin d) :
    partialDeriv i (logDensity (expFamilyDensity h φ F) x) θ = φ x i - partialDeriv i F θ := by
  have hp : ∀ m : Fin d, DifferentiableAt ℝ (fun θ' : Fin d → ℝ ↦ θ' m) θ := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).differentiableAt
  have hd_lin : ∀ m : Fin d, DifferentiableAt ℝ (fun θ' : Fin d → ℝ ↦ θ' m * φ x m) θ := fun m ↦
    (hp m).mul (differentiableAt_const (φ x m))
  have hterm : ∀ m : Fin d, partialDeriv i (fun θ' : Fin d → ℝ ↦ θ' m * φ x m) θ =
      (if i = m then 1 else 0) * φ x m := fun m ↦ by
    rw [partialDeriv_mul i (hp m) (differentiableAt_const (φ x m)), partialDeriv_coord,
      partialDeriv_const, mul_zero, add_zero]
  rw [show logDensity (expFamilyDensity h φ F) x =
      fun θ' : Fin d → ℝ ↦ (h x + ∑ m : Fin d, θ' m * φ x m) - F θ' from
      funext fun θ' ↦ logDensity_expFamily h φ F x θ',
    partialDeriv_sub i (DifferentiableAt.fun_add (differentiableAt_const (h x))
      (DifferentiableAt.fun_sum fun m _ ↦ hd_lin m))
      (differentiableAt_of_contDiffOn hF hΘ le_rfl hθ),
    partialDeriv_add i (differentiableAt_const (h x))
      (DifferentiableAt.fun_sum fun m _ ↦ hd_lin m),
    partialDeriv_const, zero_add,
    partialDeriv_finset_sum Finset.univ (f := fun m θ' ↦ θ' m * φ x m) i fun m _ ↦ hd_lin m]
  simp_rw [hterm]; simp

private lemma partialDeriv_partialDeriv_logDensity_expFamily {F : (Fin d → ℝ) → ℝ}
    {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ) (hF : ContDiffOn ℝ 2 F Θ)
    (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j : Fin d) :
    partialDeriv i (partialDeriv j (logDensity (expFamilyDensity h φ F) x)) θ =
      -partialDeriv i (partialDeriv j F) θ := by
  rw [partialDeriv_congr_eventuallyEq i (Filter.eventuallyEq_of_mem (hΘ.mem_nhds hθ) fun θ' hθ' ↦
      partialDeriv_logDensity_expFamily hΘ (hF.of_le (by norm_num)) h φ x hθ' j),
    partialDeriv_sub i (differentiableAt_const (φ x j))
      (differentiableAt_of_contDiffOn (contDiffOn_pd1 hΘ hF j) hΘ le_rfl hθ),
    partialDeriv_const, zero_sub]

end ExponentialFamilyDef

/-! ### Differentiation Under the Integral Sign and Exponential Family Geometry -/

section ExponentialFamilyGeometry

variable {n d : ℕ}

private structure IsExpFamilyReg (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) (Θ : Set (Fin d → ℝ)) : Prop where
  isOpen : IsOpen Θ
  meas_h : Measurable h
  meas_φ : ∀ m : Fin d, Measurable (fun x ↦ φ x m)
  prob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1

private def expUnnorm (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (x : Fin n → ℝ) (θ : Fin d → ℝ) : ℝ := Real.exp (h x + ∑ i : Fin d, θ i * φ x i)

private def coordBasis (i : Fin d) : Fin d → ℝ := Pi.single i 1

private lemma expUnnorm_eq_mul_exp (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) :
    expUnnorm h φ x θ = expFamilyDensity h φ F x θ * Real.exp (F θ) := by
  rw [expUnnorm, expFamilyDensity_apply, ← Real.exp_add]; congr 1; ring

private lemma integrable_expUnnorm {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) : Integrable (fun x : Fin n → ℝ ↦ expUnnorm h φ x θ) := by
  rw [show (fun x ↦ expUnnorm h φ x θ) = fun x ↦ Real.exp (F θ) * expFamilyDensity h φ F x θ from
    funext fun x ↦ by rw [expUnnorm_eq_mul_exp h φ F x θ, mul_comm]]
  exact (MeasureTheory.integrable_of_integral_eq_one (hprob θ hθ)).const_mul _

private lemma integral_expUnnorm {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) : ∫ x : Fin n → ℝ, expUnnorm h φ x θ = Real.exp (F θ) := by
  rw [show (fun x ↦ expUnnorm h φ x θ) = fun x ↦ Real.exp (F θ) * expFamilyDensity h φ F x θ from
    funext fun x ↦ by rw [expUnnorm_eq_mul_exp h φ F x θ, mul_comm],
    integral_const_mul, hprob θ hθ, mul_one]

private lemma expUnnorm_line_shift (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (x : Fin n → ℝ) (θ : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    expUnnorm h φ x (θ + t • coordBasis i) = expUnnorm h φ x θ * Real.exp (t * φ x i) := by
  rw [expUnnorm, expUnnorm, ← Real.exp_add]; congr 1
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rw [← add_assoc, add_right_inj, Finset.sum_eq_single i (fun m _ hmi ↦ by
    simp [coordBasis, Pi.single_eq_of_ne hmi]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [coordBasis]

private lemma hasDerivAt_expUnnorm_line (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (x : Fin n → ℝ) (θ : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expUnnorm h φ x (θ + s • coordBasis i))
      (φ x i * expUnnorm h φ x (θ + t • coordBasis i)) t := by
  rw [show (fun s : ℝ ↦ expUnnorm h φ x (θ + s • coordBasis i)) =
    fun s ↦ expUnnorm h φ x θ * Real.exp (s * φ x i) from
      funext fun s ↦ expUnnorm_line_shift h φ x θ i s, expUnnorm_line_shift h φ x θ i t]
  exact (((hasDerivAt_id t).mul_const (φ x i)).exp.const_mul (expUnnorm h φ x θ)).congr_deriv
    (by simp only [id_eq]; ring)

private lemma measurable_expUnnorm (h : (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (hh : Measurable h) (hφ : ∀ i : Fin d, Measurable (fun x : Fin n → ℝ ↦ φ x i))
    (θ : Fin d → ℝ) : Measurable (fun x : Fin n → ℝ ↦ expUnnorm h φ x θ) :=
  Measurable.exp (hh.add (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (hφ i)))

private lemma measurable_list_stat_prod (φ : (Fin n → ℝ) → (Fin d → ℝ))
    (hφ : ∀ m : Fin d, Measurable (fun x : Fin n → ℝ ↦ φ x m)) (u : List (Fin d)) :
    Measurable fun x : Fin n → ℝ ↦ (u.map (fun m ↦ φ x m)).prod := by
  induction u with
  | nil => simp [measurable_const]
  | cons a tl ih => simp only [List.map_cons, List.prod_cons]; exact (hφ a).mul ih

private lemma integrable_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ m ∈ s, Integrable (f m)) : Integrable (fun x : Fin n → ℝ ↦ ∑ m ∈ s, f m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ m ∈ insert a s, f m x) = fun x ↦ f a x + ∑ m ∈ s, f m x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma exp_abs_mul_le_add_exp (c u : ℝ) :
    Real.exp (c * |u|) ≤ Real.exp (c * u) + Real.exp (-c * u) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma abs_pow_three_le_exp_sum {c : ℝ} (hc : 0 < c) (u : ℝ) :
    |u| ^ 3 ≤ (6 / c ^ 3) * (Real.exp (c * u) + Real.exp (-c * u)) := by
  have hpoly : (c * |u|) ^ 3 / 6 ≤ Real.exp (c * |u|) := by
    simpa [Nat.factorial] using
      Real.pow_div_factorial_le_exp (c * |u|) (mul_nonneg hc.le (abs_nonneg u)) 3
  rw [mul_pow] at hpoly
  calc |u| ^ 3 = (6 / c ^ 3) * ((c ^ 3 * |u| ^ 3) / 6) := by field_simp
    _ ≤ (6 / c ^ 3) * Real.exp (c * |u|) := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ (6 / c ^ 3) * (Real.exp (c * u) + Real.exp (-c * u)) :=
        mul_le_mul_of_nonneg_left (exp_abs_mul_le_add_exp c u) (by positivity)

private lemma abs_pow_le_one_add_cube (u : ℝ) (k : ℕ) (hk : k ≤ 3) : |u| ^ k ≤ 1 + |u| ^ 3 := by
  rcases le_or_gt |u| 1 with hu | hu
  · linarith [pow_le_one₀ (n := k) (abs_nonneg u) hu, pow_nonneg (abs_nonneg u) 3]
  · linarith [pow_le_pow_right₀ hu.le hk]

private lemma abs_list_stat_prod_le (φ : (Fin n → ℝ) → (Fin d → ℝ)) (x : Fin n → ℝ)
    (s : List (Fin d)) (hs : s.length ≤ 3) :
    |(s.map (fun m ↦ φ x m)).prod| ≤ 1 + ∑ m ∈ s.toFinset, |φ x m| ^ 3 := by
  have hle : ∀ (u : Fin d) (S : Finset (Fin d)), u ∈ S → |φ x u| ^ 3 ≤ ∑ m ∈ S, |φ x m| ^ 3 :=
    fun u S hu ↦ Finset.single_le_sum (f := fun m ↦ |φ x m| ^ 3) (fun _ _ ↦ by positivity) hu
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | _⟩⟩⟩
  · simp
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]
    simpa using abs_pow_le_one_add_cube (φ x a) 1 (by norm_num)
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, abs_mul]
    nlinarith [sq_nonneg (|φ x a| - |φ x b|), abs_pow_le_one_add_cube (φ x a) 2 (by norm_num),
      abs_pow_le_one_add_cube (φ x b) 2 (by norm_num),
      hle a (insert a {b}) (by simp), hle b (insert a {b}) (by simp)]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, abs_mul]
    have hsq : 0 ≤ (|φ x a| + |φ x b| + |φ x e|) *
        ((|φ x a| - |φ x b|) ^ 2 + (|φ x b| - |φ x e|) ^ 2 + (|φ x e| - |φ x a|) ^ 2) := by
      positivity
    linarith [hle a (insert a (insert b {e})) (by simp),
      hle b (insert a (insert b {e})) (by simp), hle e (insert a (insert b {e})) (by simp)]
  · dsimp at hs; omega

private lemma integrable_expUnnorm_shift_single {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1) {θ : Fin d → ℝ} {c : ℝ}
    {i : Fin d} (hp : θ + c • coordBasis i ∈ Θ) (hm : θ - c • coordBasis i ∈ Θ) :
    Integrable fun x : Fin n → ℝ ↦
      expUnnorm h φ x θ * (Real.exp (c * φ x i) + Real.exp (-c * φ x i)) := by
  have hsub : θ - c • coordBasis i = θ + (-c) • coordBasis i := by ext j; simp [sub_eq_add_neg]
  exact ((integrable_expUnnorm hprob hp).add (integrable_expUnnorm hprob hm)).congr
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply]; rw [hsub, expUnnorm_line_shift, expUnnorm_line_shift]; ring)

private lemma mem_ball_add_smul_single {θ₀ : Fin d → ℝ} {r c : ℝ} (i : Fin d) (hc : |c| < r) :
    θ₀ + c • coordBasis i ∈ Metric.ball θ₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, coordBasis, Pi.norm_single,
    Real.norm_eq_abs, norm_one, mul_one]; exact hc

private lemma mem_ball_sub_smul_single {θ₀ : Fin d → ℝ} {r c : ℝ} (i : Fin d) (hc : |c| < r) :
    θ₀ - c • coordBasis i ∈ Metric.ball θ₀ r := by
  rw [sub_eq_add_neg, ← neg_smul]; exact mem_ball_add_smul_single i (by rwa [abs_neg])

private lemma eventually_line_mem_open {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i : Fin d) : ∀ᶠ t : ℝ in 𝓝 0, θ + t • coordBasis i ∈ Θ :=
  ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt).preimage_mem_nhds
    (hΘ.mem_nhds (by simpa using hθ))

private lemma integrable_stat_cube_mul_expUnnorm {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) {θ₀ : Fin d → ℝ} (hθ₀ : θ₀ ∈ Θ) (m : Fin d) :
    Integrable fun x : Fin n → ℝ ↦ (1 + |φ x m| ^ 3) * expUnnorm h φ x θ₀ := by
  rcases Metric.isOpen_iff.mp M.isOpen θ₀ hθ₀ with ⟨r, hr, hball⟩
  let c := r / 2; have hc : 0 < c := by positivity
  have hcr : |c| < r := by rw [abs_of_pos hc]; dsimp [c]; linarith
  have hdom := (integrable_expUnnorm M.prob hθ₀).add ((integrable_expUnnorm_shift_single M.prob
    (hball (mem_ball_add_smul_single m hcr)) (hball (mem_ball_sub_smul_single m hcr))).const_mul
      (6 / c ^ 3))
  refine hdom.mono' (((measurable_const.add
      ((continuous_abs.measurable.comp (M.meas_φ m)).pow_const 3)).mul
    (measurable_expUnnorm h φ M.meas_h M.meas_φ θ₀)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp_pos : 0 ≤ expUnnorm h φ x θ₀ := (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right (abs_pow_three_le_exp_sum hc (φ x m)) hexp_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hexp_pos)]
  dsimp only [Pi.add_apply]; linarith

private lemma integrable_stat_prod_expUnnorm_of_le {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) {θ₀ : Fin d → ℝ} (hθ₀ : θ₀ ∈ Θ)
    (s : List (Fin d)) (hs : s.length ≤ 3) :
    Integrable fun x : Fin n → ℝ ↦ (s.map (fun m ↦ φ x m)).prod * expUnnorm h φ x θ₀ := by
  have hbase := integrable_expUnnorm M.prob hθ₀
  have hsum : Integrable fun x : Fin n → ℝ ↦
      ∑ m ∈ s.toFinset, |φ x m| ^ 3 * expUnnorm h φ x θ₀ :=
    integrable_sum s.toFinset fun m _ ↦
      ((integrable_stat_cube_mul_expUnnorm M hθ₀ m).sub hbase).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hdom : Integrable fun x : Fin n → ℝ ↦
      (1 + ∑ m ∈ s.toFinset, |φ x m| ^ 3) * expUnnorm h φ x θ₀ :=
    (hbase.add hsum).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, add_mul, one_mul, Finset.sum_mul])
  refine hdom.mono' (((measurable_list_stat_prod φ M.meas_φ s).mul
      (measurable_expUnnorm h φ M.meas_h M.meas_φ θ₀)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp_pos : 0 ≤ expUnnorm h φ x θ₀ := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
  exact mul_le_mul_of_nonneg_right (abs_list_stat_prod_le φ x s hs) hexp_pos

private lemma hasDerivAt_integral_stat_prod_expUnnorm_line {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) {θ₀ : Fin d → ℝ} (hθ₀ : θ₀ ∈ Θ)
    (s : List (Fin d)) (hs : s.length ≤ 2) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦
        ∫ x : Fin n → ℝ, (s.map (fun m ↦ φ x m)).prod * expUnnorm h φ x (θ₀ + t • coordBasis i))
      (∫ x : Fin n → ℝ, ((i :: s).map (fun m ↦ φ x m)).prod * expUnnorm h φ x θ₀) 0 := by
  rcases Metric.isOpen_iff.mp M.isOpen θ₀ hθ₀ with ⟨r, hr, hball⟩
  let δ := r / 4; have hδ : 0 < δ := by positivity
  let c := r / 2; have hc : 0 < c := by positivity
  have hcr : |c| < r := by rw [abs_of_pos hc]; dsimp [c]; linarith
  have hp := hball (mem_ball_add_smul_single i hcr)
  have hm := hball (mem_ball_sub_smul_single i hcr)
  have hdom_shift := integrable_expUnnorm_shift_single M.prob hp hm
  have hsub : θ₀ - c • coordBasis i = θ₀ + (-c) • coordBasis i := by ext j; simp [sub_eq_add_neg]
  have hsum : Integrable fun x : Fin n → ℝ ↦ ∑ m ∈ (i :: s).toFinset,
      |φ x m| ^ 3 * (expUnnorm h φ x θ₀ * (Real.exp (c * φ x i) + Real.exp (-c * φ x i))) :=
    integrable_sum (i :: s).toFinset fun m _ ↦
      (((integrable_stat_cube_mul_expUnnorm M hp m).add
        (integrable_stat_cube_mul_expUnnorm M hm m)).sub hdom_shift).congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [hsub, expUnnorm_line_shift, expUnnorm_line_shift]; ring)
  have hdom_s : Integrable fun x : Fin n → ℝ ↦
      (1 + ∑ m ∈ (i :: s).toFinset, |φ x m| ^ 3) *
        (expUnnorm h φ x θ₀ * (Real.exp (c * φ x i) + Real.exp (-c * φ x i))) :=
    (hdom_shift.add hsum).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, add_mul, one_mul, Finset.sum_mul])
  have hbound : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      ‖((i :: s).map (fun m ↦ φ x m)).prod * expUnnorm h φ x (θ₀ + t • coordBasis i)‖ ≤
        (1 + ∑ m ∈ (i :: s).toFinset, |φ x m| ^ 3) *
          (expUnnorm h φ x θ₀ * (Real.exp (c * φ x i) + Real.exp (-c * φ x i))) := by
    refine Filter.Eventually.of_forall fun x t ht ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have htc : t * φ x i ≤ c * |φ x i| := (le_abs_self _).trans ((abs_mul t (φ x i)).le.trans
      (mul_le_mul_of_nonneg_right (by dsimp [δ, c] at ht ⊢; linarith) (abs_nonneg _)))
    have hexp_nn : 0 ≤ expUnnorm h φ x θ₀ := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, expUnnorm_line_shift, abs_mul, abs_mul, abs_of_nonneg hexp_nn,
      abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (abs_list_stat_prod_le φ x (i :: s) (by simp; omega))
      (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr htc).trans (exp_abs_mul_le_add_exp c (φ x i))) hexp_nn)
      (by positivity) (by positivity)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ (s.map (fun m ↦ φ x m)).prod * expUnnorm h φ x (θ₀ + t • coordBasis i))
    (F' := fun t x ↦ ((i :: s).map (fun m ↦ φ x m)).prod *
      expUnnorm h φ x (θ₀ + t • coordBasis i))
    (Metric.ball_mem_nhds 0 hδ)
    (Filter.Eventually.of_forall fun t ↦ ((measurable_list_stat_prod φ M.meas_φ s).mul
      (measurable_expUnnorm h φ M.meas_h M.meas_φ (θ₀ + t • coordBasis i))).aestronglyMeasurable)
    (by simpa only [zero_smul, add_zero] using
      integrable_stat_prod_expUnnorm_of_le M hθ₀ s (by omega))
    (((measurable_list_stat_prod φ M.meas_φ (i :: s)).mul
      (measurable_expUnnorm h φ M.meas_h M.meas_φ
        (θ₀ + (0 : ℝ) • coordBasis i))).aestronglyMeasurable)
    hbound hdom_s (Filter.Eventually.of_forall fun x t _ ↦
      ((hasDerivAt_expUnnorm_line h φ x θ₀ i t).const_mul (s.map (fun m ↦ φ x m)).prod
        ).congr_deriv (by simp only [List.map_cons, List.prod_cons]; ring))).2
  simpa only [zero_smul, add_zero] using hmain

private lemma hasDerivAt_partialDeriv_of_contDiffOn {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hf : ContDiffOn ℝ 1 f Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ f (θ + t • coordBasis i)) (partialDeriv i f θ) 0 := by
  have hfd : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • coordBasis i) := by
    simpa using (differentiableAt_of_contDiffOn hf hΘ le_rfl hθ).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • coordBasis i) (coordBasis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis i)).const_add θ
  simpa [Function.comp_def, partialDeriv_apply, coordBasis] using hfd.comp_hasDerivAt 0 hline

private lemma hasDerivAt_exp_comp_of_contDiffOn {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hF : ContDiffOn ℝ 1 F Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (F (θ + t • coordBasis i)))
      (partialDeriv i F θ * Real.exp (F θ)) 0 := by
  simpa only [zero_smul, add_zero, mul_comm (Real.exp (F θ))] using
    (hasDerivAt_partialDeriv_of_contDiffOn hΘ hF hθ i).exp

private lemma integral_stat_prod_eq_exp_mul {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) (hF : ContDiffOn ℝ 3 F Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) :
    (∀ k : Fin d,
      ∫ x : Fin n → ℝ, φ x k * expFamilyDensity h φ F x θ = partialDeriv k F θ) ∧
    (∀ j k : Fin d,
      ∫ x : Fin n → ℝ, φ x j * φ x k * expFamilyDensity h φ F x θ =
        partialDeriv j (partialDeriv k F) θ + partialDeriv j F θ * partialDeriv k F θ) ∧
    (∀ i j k : Fin d,
      ∫ x : Fin n → ℝ, φ x i * φ x j * φ x k * expFamilyDensity h φ F x θ =
        partialDeriv i (partialDeriv j (partialDeriv k F)) θ +
          partialDeriv i (partialDeriv k F) θ * partialDeriv j F θ +
          partialDeriv j (partialDeriv k F) θ * partialDeriv i F θ +
          partialDeriv i (partialDeriv j F) θ * partialDeriv k F θ +
          partialDeriv i F θ * partialDeriv j F θ * partialDeriv k F θ) := by
  have h1_eq : ∀ θ' ∈ Θ, ∀ k : Fin d,
      ∫ x : Fin n → ℝ, φ x k * expUnnorm h φ x θ' = partialDeriv k F θ' * Real.exp (F θ') := by
    intro θ' hθ' k
    have hL : HasDerivAt (fun t : ℝ ↦ ∫ x, expUnnorm h φ x (θ' + t • coordBasis k))
        (∫ x, φ x k * expUnnorm h φ x θ') 0 := by
      simpa using hasDerivAt_integral_stat_prod_expUnnorm_line M hθ' [] (by norm_num) k
    exact hL.unique ((hasDerivAt_exp_comp_of_contDiffOn M.isOpen (hF.of_le (by norm_num)) hθ' k
      ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (eventually_line_mem_open M.isOpen hθ' k) fun _ ht ↦ integral_expUnnorm M.prob ht))
  have h2_eq : ∀ θ' ∈ Θ, ∀ j k : Fin d,
      ∫ x : Fin n → ℝ, φ x j * φ x k * expUnnorm h φ x θ' =
        (partialDeriv j (partialDeriv k F) θ' + partialDeriv j F θ' * partialDeriv k F θ') *
          Real.exp (F θ') := fun θ' hθ' j k ↦ by
    have hL : HasDerivAt (fun t : ℝ ↦ ∫ x, φ x k * expUnnorm h φ x (θ' + t • coordBasis j))
        (∫ x, φ x j * φ x k * expUnnorm h φ x θ') 0 := by
      simpa [mul_assoc] using
        hasDerivAt_integral_stat_prod_expUnnorm_line M hθ' [k] (by norm_num) j
    have hd_Fk := hasDerivAt_partialDeriv_of_contDiffOn M.isOpen
      ((contDiffOn_pd2 M.isOpen hF k).of_le (by norm_num)) hθ' j
    have hd_exp := hasDerivAt_exp_comp_of_contDiffOn M.isOpen (hF.of_le (by norm_num)) hθ' j
    exact hL.unique (((hd_Fk.mul hd_exp).congr_deriv (by simp only [zero_smul, add_zero]; ring
      )).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (eventually_line_mem_open M.isOpen hθ' j) fun _ ht ↦ h1_eq _ ht k))
  have h3_eq : ∀ i j k : Fin d,
      ∫ x : Fin n → ℝ, φ x i * φ x j * φ x k * expUnnorm h φ x θ =
        (partialDeriv i (partialDeriv j (partialDeriv k F)) θ +
          partialDeriv i (partialDeriv k F) θ * partialDeriv j F θ +
          partialDeriv j (partialDeriv k F) θ * partialDeriv i F θ +
          partialDeriv i (partialDeriv j F) θ * partialDeriv k F θ +
          partialDeriv i F θ * partialDeriv j F θ * partialDeriv k F θ) * Real.exp (F θ) :=
    fun i j k ↦ by
      have hL : HasDerivAt
          (fun t : ℝ ↦ ∫ x, φ x j * φ x k * expUnnorm h φ x (θ + t • coordBasis i))
          (∫ x, φ x i * φ x j * φ x k * expUnnorm h φ x θ) 0 := by
        simpa [mul_assoc] using
          hasDerivAt_integral_stat_prod_expUnnorm_line M hθ [j, k] (by norm_num) i
      have hFk := contDiffOn_pd2 M.isOpen hF k
      have hd_Fijk := hasDerivAt_partialDeriv_of_contDiffOn M.isOpen
        (contDiffOn_pd1 M.isOpen hFk j) hθ i
      have hd_Fj := hasDerivAt_partialDeriv_of_contDiffOn M.isOpen
        ((contDiffOn_pd2 M.isOpen hF j).of_le (by norm_num)) hθ i
      have hd_Fk := hasDerivAt_partialDeriv_of_contDiffOn M.isOpen (hFk.of_le (by norm_num)) hθ i
      have hd_exp := hasDerivAt_exp_comp_of_contDiffOn M.isOpen (hF.of_le (by norm_num)) hθ i
      exact hL.unique ((((hd_Fijk.add (hd_Fj.mul hd_Fk)).mul hd_exp).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (eventually_line_mem_open M.isOpen hθ i)
          fun _ ht ↦ h2_eq _ ht j k)).congr_deriv
        (by simp only [zero_smul, add_zero, Pi.add_apply, Pi.mul_apply]; ring))
  have hcancel : ∀ (g : (Fin n → ℝ) → ℝ) (c : ℝ),
      ∫ x, g x * expUnnorm h φ x θ = c * Real.exp (F θ) →
      ∫ x, g x * expFamilyDensity h φ F x θ = c := fun g c hgc ↦ by
    apply mul_right_cancel₀ (Real.exp_pos (F θ)).ne'
    rw [← integral_mul_const]; refine Eq.trans ?_ hgc
    congr 1 with x; rw [expUnnorm_eq_mul_exp h φ F x θ]; ring
  exact ⟨fun k ↦ hcancel _ _ (h1_eq θ hθ k), fun j k ↦ hcancel _ _ (h2_eq θ hθ j k),
    fun i j k ↦ hcancel _ _ (h3_eq i j k)⟩

private lemma integrable_stat_mul_density {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (s : List (Fin d)) (hs : s.length ≤ 3) :
    Integrable fun x : Fin n → ℝ ↦ (s.map (fun m ↦ φ x m)).prod * expFamilyDensity h φ F x θ := by
  refine ((integrable_stat_prod_expUnnorm_of_le M hθ s hs).const_mul (Real.exp (-F θ))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [expUnnorm_eq_mul_exp h φ F x θ]
  calc Real.exp (-F θ) * ((s.map (fun m ↦ φ x m)).prod *
          (expFamilyDensity h φ F x θ * Real.exp (F θ)))
      = (s.map (fun m ↦ φ x m)).prod * expFamilyDensity h φ F x θ *
          (Real.exp (-F θ) * Real.exp (F θ)) := by ring
    _ = (s.map (fun m ↦ φ x m)).prod * expFamilyDensity h φ F x θ := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma integrable_stat1 {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)} (M : IsExpFamilyReg h φ F Θ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i : Fin d) :
    Integrable fun x : Fin n → ℝ ↦ φ x i * expFamilyDensity h φ F x θ := by
  simpa using integrable_stat_mul_density M hθ [i] (by norm_num)

private lemma integrable_stat2 {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)} (M : IsExpFamilyReg h φ F Θ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j : Fin d) :
    Integrable fun x : Fin n → ℝ ↦ φ x i * φ x j * expFamilyDensity h φ F x θ := by
  simpa [mul_assoc] using integrable_stat_mul_density M hθ [i, j] (by norm_num)

/-- Score expectation vanishes for an exponential family on an open domain. -/
theorem integral_partialDeriv_logDensity_expFamily {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m)) (hF : ContDiffOn ℝ 3 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (k : Fin d) :
    ∫ x : Fin n → ℝ, partialDeriv k (logDensity (expFamilyDensity h φ F) x) θ *
      expFamilyDensity h φ F x θ = 0 := by
  let M : IsExpFamilyReg h φ F Θ := ⟨hΘ, hh, hφ, hprob⟩
  simp_rw [partialDeriv_logDensity_expFamily hΘ (hF.of_le (by norm_num)) h φ _ hθ k, sub_mul]
  rw [integral_sub (integrable_stat1 M hθ k)
      ((MeasureTheory.integrable_of_integral_eq_one (hprob θ hθ)).const_mul _),
    integral_const_mul, (integral_stat_prod_eq_exp_mul M hF hθ).1 k, hprob θ hθ, mul_one,
    sub_self]

/-- Fisher–Rao metric of an exponential family equals the Hessian of `F`:
`G_{ij}(\theta) = \partial_i \partial_j F(\theta)`. -/
theorem paramFisherRao_expFamily {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m)) (hF : ContDiffOn ℝ 3 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j : Fin d) :
    paramFisherRao (expFamilyDensity h φ F) θ i j = partialDeriv i (partialDeriv j F) θ := by
  rw [paramFisherRao_apply]
  let M : IsExpFamilyReg h φ F Θ := ⟨hΘ, hh, hφ, hprob⟩
  have hmom := integral_stat_prod_eq_exp_mul M hF hθ
  have hi_eq := partialDeriv_logDensity_expFamily hΘ (hF.of_le (by norm_num)) h φ
  have hp_int := MeasureTheory.integrable_of_integral_eq_one (hprob θ hθ)
  have h1i := integrable_stat1 M hθ i; have h1j := integrable_stat1 M hθ j
  have h2ij := integrable_stat2 M hθ i j
  let Fi := partialDeriv i F θ; let Fj := partialDeriv j F θ
  have hs1 : Integrable fun x ↦ φ x i * φ x j * expFamilyDensity h φ F x θ -
      Fj * (φ x i * expFamilyDensity h φ F x θ) := h2ij.sub (h1i.const_mul Fj)
  have hs2 : Integrable fun x ↦ (φ x i * φ x j * expFamilyDensity h φ F x θ -
      Fj * (φ x i * expFamilyDensity h φ F x θ)) -
      Fi * (φ x j * expFamilyDensity h φ F x θ) := hs1.sub (h1j.const_mul Fi)
  rw [show (fun x ↦ partialDeriv i (logDensity (expFamilyDensity h φ F) x) θ *
      partialDeriv j (logDensity (expFamilyDensity h φ F) x) θ * expFamilyDensity h φ F x θ) =
      fun x ↦ ((φ x i * φ x j * expFamilyDensity h φ F x θ -
          Fj * (φ x i * expFamilyDensity h φ F x θ)) -
          Fi * (φ x j * expFamilyDensity h φ F x θ)) + (Fi * Fj) * expFamilyDensity h φ F x θ from
    funext fun x ↦ by dsimp only [Fi, Fj]; rw [hi_eq x hθ i, hi_eq x hθ j]; ring,
    integral_add hs2 (hp_int.const_mul (Fi * Fj)), integral_sub hs1 (h1j.const_mul Fi),
    integral_sub h2ij (h1i.const_mul Fj), integral_const_mul, integral_const_mul,
    integral_const_mul, hmom.2.1 i j, hmom.1 i, hmom.1 j, hprob θ hθ, mul_one]
  dsimp only [Fi, Fj]; ring

/-- First-kind `\alpha`-Christoffel symbols of an exponential family equal
`\frac{1-\alpha}{2} \partial_i \partial_j \partial_k F(\theta)`. -/
theorem paramAlphaChristoffelFirst_expFamily (α : ℝ) {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m)) (hF : ContDiffOn ℝ 3 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k : Fin d) :
    paramAlphaChristoffelFirst α (expFamilyDensity h φ F) θ i j k =
      ((1 - α) / 2) * partialDeriv i (partialDeriv j (partialDeriv k F)) θ := by
  rw [paramAlphaChristoffelFirst_apply]
  let M : IsExpFamilyReg h φ F Θ := ⟨hΘ, hh, hφ, hprob⟩
  have hmom := integral_stat_prod_eq_exp_mul M hF hθ
  have h1d := partialDeriv_logDensity_expFamily hΘ (hF.of_le (by norm_num)) h φ
  have h2d := partialDeriv_partialDeriv_logDensity_expFamily hΘ (hF.of_le (by norm_num)) h φ
  have hp_int := MeasureTheory.integrable_of_integral_eq_one (hprob θ hθ)
  have h1i := integrable_stat1 M hθ i; have h1j := integrable_stat1 M hθ j
  have h1k := integrable_stat1 M hθ k; have h2ij := integrable_stat2 M hθ i j
  have h2ik := integrable_stat2 M hθ i k; have h2jk := integrable_stat2 M hθ j k
  have h3ijk : Integrable fun x ↦ φ x i * φ x j * φ x k * expFamilyDensity h φ F x θ := by
    simpa [mul_assoc] using integrable_stat_mul_density M hθ [i, j, k] (by norm_num)
  have hscore_k : Integrable fun x ↦
      partialDeriv k (logDensity (expFamilyDensity h φ F) x) θ * expFamilyDensity h φ F x θ :=
    (h1k.sub (hp_int.const_mul (partialDeriv k F θ))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; rw [h1d x hθ k, sub_mul])
  let p := expFamilyDensity h φ F; let F1 := fun m ↦ partialDeriv m F θ
  let a2 := fun x ↦ F1 k * (φ x i * φ x j * p x θ) + F1 j * (φ x i * φ x k * p x θ) +
    F1 i * (φ x j * φ x k * p x θ)
  let a1 := fun x ↦ (F1 i * F1 j) * (φ x k * p x θ) + (F1 i * F1 k) * (φ x j * p x θ) +
    (F1 j * F1 k) * (φ x i * p x θ)
  let tail := fun x ↦ φ x i * φ x j * φ x k * p x θ - a2 x + a1 x - (F1 i * F1 j * F1 k) * p x θ
  have ha20 : Integrable fun x ↦
      F1 k * (φ x i * φ x j * p x θ) + F1 j * (φ x i * φ x k * p x θ) :=
    (h2ij.const_mul (F1 k)).add (h2ik.const_mul (F1 j))
  have ha2 : Integrable a2 := ha20.add (h2jk.const_mul (F1 i))
  have ha10 : Integrable fun x ↦
      (F1 i * F1 j) * (φ x k * p x θ) + (F1 i * F1 k) * (φ x j * p x θ) :=
    (h1k.const_mul (F1 i * F1 j)).add (h1j.const_mul (F1 i * F1 k))
  have ha1 : Integrable a1 := ha10.add (h1i.const_mul (F1 j * F1 k))
  have ht1 : Integrable fun x ↦ φ x i * φ x j * φ x k * p x θ - a2 x := h3ijk.sub ha2
  have ht2 : Integrable fun x ↦ (φ x i * φ x j * φ x k * p x θ - a2 x) + a1 x := ht1.add ha1
  have htail : Integrable tail := ht2.sub (hp_int.const_mul (F1 i * F1 j * F1 k))
  rw [show (fun x ↦ (partialDeriv i (partialDeriv j (logDensity p x)) θ +
      ((1 - α) / 2) * partialDeriv i (logDensity p x) θ * partialDeriv j (logDensity p x) θ) *
      partialDeriv k (logDensity p x) θ * p x θ) = fun x ↦
      (-partialDeriv i (partialDeriv j F) θ) * (partialDeriv k (logDensity p x) θ * p x θ) +
        ((1 - α) / 2) * tail x from
    funext fun x ↦ by
      dsimp only [tail, a2, a1, F1, p]
      rw [h2d x hθ i j, h1d x hθ i, h1d x hθ j, h1d x hθ k]; ring,
    integral_add (hscore_k.const_mul _) (htail.const_mul _), integral_const_mul,
    integral_partialDeriv_logDensity_expFamily hΘ hh hφ hF hprob hθ k, mul_zero, zero_add,
    integral_const_mul]
  congr 1; dsimp only [tail]
  rw [integral_sub ht2 (hp_int.const_mul _), integral_add ht1 ha1, integral_sub h3ijk ha2,
    show ∫ x, a2 x = F1 k * (∫ x, φ x i * φ x j * p x θ) +
        F1 j * (∫ x, φ x i * φ x k * p x θ) + F1 i * (∫ x, φ x j * φ x k * p x θ) by
      dsimp only [a2]; rw [integral_add ha20 (h2jk.const_mul _),
        integral_add (h2ij.const_mul _) (h2ik.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul],
    show ∫ x, a1 x = (F1 i * F1 j) * (∫ x, φ x k * p x θ) +
        (F1 i * F1 k) * (∫ x, φ x j * p x θ) + (F1 j * F1 k) * (∫ x, φ x i * p x θ) by
      dsimp only [a1]; rw [integral_add ha10 (h1i.const_mul _),
        integral_add (h1k.const_mul _) (h1j.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul],
    integral_const_mul]
  dsimp only [p, F1]; rw [hmom.2.2 i j k, hmom.2.1 i j, hmom.2.1 i k, hmom.2.1 j k,
    hmom.1 k, hmom.1 j, hmom.1 i, hprob θ hθ, mul_one]; ring

private lemma contDiffOn_det_of_contDiffOn {k : ℕ∞ω} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {Θ : Set (Fin d → ℝ)} (hA : ∀ i j, ContDiffOn ℝ k (fun θ ↦ A θ i j) Θ) :
    ContDiffOn ℝ k (fun θ ↦ (A θ).det) Θ := by
  rw [show (fun θ ↦ (A θ).det) = fun θ ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A θ (σ i) i from funext fun θ ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA _ i)

private lemma contDiffOn_adjugate_of_contDiffOn {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Θ : Set (Fin d → ℝ)}
    (hA : ∀ i j, ContDiffOn ℝ k (fun θ ↦ A θ i j) Θ) (i j : Fin d) :
    ContDiffOn ℝ k (fun θ ↦ (A θ).adjugate i j) Θ := by
  rw [show (fun θ ↦ (A θ).adjugate i j) = fun θ ↦ ((A θ).updateRow j (coordBasis i)).det from
    funext fun θ ↦ Matrix.adjugate_apply (A θ) i j]
  refine contDiffOn_det_of_contDiffOn fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    exact (contDiffOn_const (c := coordBasis i b)).congr fun _ _ ↦ by simp [Matrix.updateRow_self]
  · exact (hA a b).congr fun _ _ ↦ by simp [Matrix.updateRow_apply, ha]

private lemma contDiffOn_inv_of_posDef {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Θ : Set (Fin d → ℝ)}
    (hA : ∀ i j, ContDiffOn ℝ k (fun θ ↦ A θ i j) Θ)
    (hpos : ∀ θ ∈ Θ, (A θ).PosDef) (m l : Fin d) :
    ContDiffOn ℝ k (fun θ ↦ (A θ)⁻¹ m l) Θ :=
  ((contDiffOn_adjugate_of_contDiffOn hA m l).div (contDiffOn_det_of_contDiffOn hA)
    fun θ hθ ↦ (hpos θ hθ).det_pos.ne').congr fun θ _ ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
        Pi.div_apply, div_eq_inv_mul]

private lemma contDiffOn_paramFisherRao {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) (hF : ContDiffOn ℝ 4 F Θ) (i j : Fin d) :
    ContDiffOn ℝ 2 (fun θ ↦ paramFisherRao (expFamilyDensity h φ F) θ i j) Θ :=
  (contDiffOn_pd2 M.isOpen (contDiffOn_pd3 M.isOpen hF j) i).congr fun _ hθ ↦
    paramFisherRao_expFamily M.isOpen M.meas_h M.meas_φ (hF.of_le (by norm_num)) M.prob hθ i j

private lemma partialDeriv_paramFisherRao_expFamily {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) (hF : ContDiffOn ℝ 3 F Θ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (a b c : Fin d) :
    partialDeriv a (fun θ' ↦ paramFisherRao (expFamilyDensity h φ F) θ' b c) θ =
      partialDeriv a (partialDeriv b (partialDeriv c F)) θ :=
  partialDeriv_congr_eventuallyEq a (Filter.eventuallyEq_of_mem (M.isOpen.mem_nhds hθ)
    fun _ hθ' ↦ paramFisherRao_expFamily M.isOpen M.meas_h M.meas_φ hF M.prob hθ' b c)

private lemma sum_inv_mul_self_of_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (r a : Fin d) : ∑ m : Fin d, A⁻¹ r m * A m a = if r = a then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul A (Ne.isUnit hA.det_pos.ne'), Matrix.one_apply]

private lemma sum_self_mul_inv_of_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (r a : Fin d) : ∑ m : Fin d, A r m * A⁻¹ m a = if r = a then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv A (Ne.isUnit hA.det_pos.ne'), Matrix.one_apply]

private lemma sum_contract_inv_of_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : Fin d → ℝ) (k : Fin d) : ∑ m : Fin d, (∑ r : Fin d, v r * A⁻¹ r m) * A m k = v k := by
  simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_inv_mul_self_of_posDef hA]; simp

private lemma partialDeriv_matrix_inv_of_posDef
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hA : ∀ i j, ContDiffOn ℝ 1 (fun θ ↦ A θ i j) Θ)
    (hpos : ∀ θ ∈ Θ, (A θ).PosDef) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i m l : Fin d) :
    partialDeriv i (fun θ' ↦ (A θ')⁻¹ m l) θ = -∑ r : Fin d, ∑ s : Fin d,
      (A θ)⁻¹ m r * partialDeriv i (fun θ' ↦ A θ' r s) θ * (A θ)⁻¹ s l := by
  have hd_A : ∀ r s, DifferentiableAt ℝ (fun θ' ↦ A θ' r s) θ := fun r s ↦
    differentiableAt_of_contDiffOn (hA r s) hΘ le_rfl hθ
  have hd_inv : ∀ r s, DifferentiableAt ℝ (fun θ' ↦ (A θ')⁻¹ r s) θ := fun r s ↦
    differentiableAt_of_contDiffOn (contDiffOn_inv_of_posDef hA hpos r s) hΘ le_rfl hθ
  have hleib : ∀ a : Fin d, ∑ r : Fin d, partialDeriv i (fun θ' ↦ (A θ')⁻¹ m r) θ * A θ r a +
      ∑ r : Fin d, (A θ)⁻¹ m r * partialDeriv i (fun θ' ↦ A θ' r a) θ = 0 := fun a ↦ by
    have h0 : partialDeriv i (fun θ' ↦ ∑ r : Fin d, (A θ')⁻¹ m r * A θ' r a) θ = 0 := by
      rw [partialDeriv_congr_eventuallyEq i (Filter.eventuallyEq_of_mem (hΘ.mem_nhds hθ)
          fun θ' hθ' ↦ sum_inv_mul_self_of_posDef (hpos θ' hθ') m a), partialDeriv_const]
    rw [partialDeriv_finset_sum Finset.univ (f := fun r θ' ↦ (A θ')⁻¹ m r * A θ' r a) i
      fun r _ ↦ (hd_inv m r).mul (hd_A r a)] at h0
    simp_rw [partialDeriv_mul i (hd_inv m _) (hd_A _ a), Finset.sum_add_distrib] at h0; exact h0
  have hlhs : ∑ a : Fin d, (∑ r : Fin d, partialDeriv i (fun θ' ↦ (A θ')⁻¹ m r) θ * A θ r a) *
      (A θ)⁻¹ a l = partialDeriv i (fun θ' ↦ (A θ')⁻¹ m l) θ := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_self_mul_inv_of_posDef (hpos θ hθ)]; simp
  rw [← hlhs, Finset.sum_congr rfl fun a _ ↦ by
      rw [eq_neg_of_add_eq_zero_left (hleib a), neg_mul, Finset.sum_mul],
    Finset.sum_neg_distrib, Finset.sum_comm]

/-- Second-kind `\alpha`-Christoffel symbols of an exponential family equal
`\frac{1-\alpha}{2} \sum_m F_{ijm}(\theta) G^{mk}(\theta)`. -/
theorem paramAlphaChristoffelSecond_expFamily (α : ℝ) {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m)) (hF : ContDiffOn ℝ 3 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k : Fin d) :
    paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ i j k =
      ((1 - α) / 2) * ∑ m : Fin d,
        partialDeriv i (partialDeriv j (partialDeriv m F)) θ *
          (paramFisherRao (expFamilyDensity h φ F) θ)⁻¹ m k := by
  rw [paramAlphaChristoffelSecond_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [paramAlphaChristoffelFirst_expFamily α hΘ hh hφ hF hprob hθ i j m, mul_assoc]

private lemma paramAlphaChristoffelSecond_symm_expFamily (α : ℝ) {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) (hF : ContDiffOn ℝ 3 F Θ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k : Fin d) :
    paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ i j k =
      paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ j i k := by
  rw [paramAlphaChristoffelSecond_expFamily α M.isOpen M.meas_h M.meas_φ hF M.prob hθ i j k,
    paramAlphaChristoffelSecond_expFamily α M.isOpen M.meas_h M.meas_φ hF M.prob hθ j i k]
  exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
    rw [partialDeriv_three_comm_fst_snd hF M.isOpen hθ i j m])

/-- Coordinate Riemann curvature tensor of the `\alpha`-connection on an exponential family:
`R^{(\alpha)}{}_{ijk}^l(\theta) = \frac{1-\alpha^2}{4} \sum_{r,m,s} G^{rm} G^{sl}`
`(F_{ikm} F_{jrs} - F_{jkm} F_{irs})`. -/
theorem coordCurvature_expFamily (α : ℝ) {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m))
    (hF : ContDiffOn ℝ 4 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k l : Fin d) :
    coordCurvature (paramAlphaChristoffelSecond α (expFamilyDensity h φ F)) θ i j k l =
      ((1 - α ^ 2) / 4) *
        ∑ r : Fin d, ∑ m : Fin d, ∑ s : Fin d,
          (paramFisherRao (expFamilyDensity h φ F) θ)⁻¹ r m *
            (paramFisherRao (expFamilyDensity h φ F) θ)⁻¹ s l *
            (partialDeriv i (partialDeriv k (partialDeriv m F)) θ *
              partialDeriv j (partialDeriv r (partialDeriv s F)) θ -
             partialDeriv j (partialDeriv k (partialDeriv m F)) θ *
              partialDeriv i (partialDeriv r (partialDeriv s F)) θ) := by
  let M : IsExpFamilyReg h φ F Θ := ⟨hΘ, hh, hφ, hprob⟩
  let G := fun θ' ↦ paramFisherRao (expFamilyDensity h φ F) θ'
  let F3 := fun a b c ↦ partialDeriv a (partialDeriv b (partialDeriv c F))
  have hG_c1 : ∀ a b, ContDiffOn ℝ 1 (fun θ' ↦ G θ' a b) Θ := fun a b ↦
    (contDiffOn_paramFisherRao M hF a b).of_le (by norm_num)
  have hd_Ginv : ∀ a b, DifferentiableAt ℝ (fun θ' ↦ (G θ')⁻¹ a b) θ := fun a b ↦
    differentiableAt_of_contDiffOn (contDiffOn_inv_of_posDef hG_c1 hpos a b) hΘ le_rfl hθ
  have hd_F3 : ∀ a b c : Fin d, DifferentiableAt ℝ (F3 a b c) θ := fun a b c ↦
    differentiableAt_of_contDiffOn
      (contDiffOn_pd1 hΘ (contDiffOn_pd2 hΘ (contDiffOn_pd3 hΘ hF c) b) a) hΘ le_rfl hθ
  have hG_symm : ∀ a b : Fin d, (G θ)⁻¹ a b = (G θ)⁻¹ b a := fun a b ↦
    congrFun (congrFun (paramFisherRao_isSymm (expFamilyDensity h φ F) θ).inv b) a
  have hderiv_Γ : ∀ a b c : Fin d,
      partialDeriv a (fun θ' ↦ paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ' b c l)
        θ = ((1 - α) / 2) * (∑ m : Fin d, partialDeriv a (F3 b c m) θ * (G θ)⁻¹ m l -
          ∑ r : Fin d, ∑ m : Fin d, ∑ s : Fin d,
            (G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 b c m θ * F3 a r s θ)) := fun a b c ↦ by
    rw [partialDeriv_congr_eventuallyEq a (Filter.eventuallyEq_of_mem (hΘ.mem_nhds hθ)
        fun θ' hθ' ↦ paramAlphaChristoffelSecond_expFamily α hΘ hh hφ (hF.of_le (by norm_num))
          hprob hθ' b c l),
      partialDeriv_const_mul, partialDeriv_finset_sum Finset.univ
        (f := fun m θ' ↦ F3 b c m θ' * (G θ')⁻¹ m l) a fun m _ ↦ (hd_F3 b c m).mul (hd_Ginv m l)]
    congr 1
    have hterm : ∀ m : Fin d, partialDeriv a (fun θ' ↦ F3 b c m θ' * (G θ')⁻¹ m l) θ =
        partialDeriv a (F3 b c m) θ * (G θ)⁻¹ m l - ∑ r : Fin d, ∑ s : Fin d,
            (G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 b c m θ * F3 a r s θ) := fun m ↦ by
      rw [partialDeriv_mul a (hd_F3 b c m) (hd_Ginv m l),
        partialDeriv_matrix_inv_of_posDef hΘ hG_c1 hpos hθ a m l, mul_neg, ← sub_eq_add_neg]
      congr 1; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hG_symm m r, partialDeriv_paramFisherRao_expFamily M (hF.of_le (by norm_num)) hθ a r s]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_comm]
  have hprod_id : ∀ a b c d1 : Fin d,
      ∑ u : Fin d, paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ a u d1 *
        paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ b c u =
      ((1 - α) ^ 2 / 4) * ∑ r : Fin d, ∑ m : Fin d, ∑ s : Fin d,
        (G θ)⁻¹ r m * (G θ)⁻¹ s d1 * (F3 b c m θ * F3 a r s θ) := fun a b c d1 ↦ by
    simp_rw [paramAlphaChristoffelSecond_expFamily α hΘ hh hφ (hF.of_le (by norm_num)) hprob hθ,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    have hsm : (paramFisherRao (expFamilyDensity h φ F) θ)⁻¹ m r =
        (paramFisherRao (expFamilyDensity h φ F) θ)⁻¹ r m := hG_symm m r
    dsimp only [G, F3]; rw [hsm]; ring
  rw [coordCurvature_apply, hderiv_Γ i j k, hderiv_Γ j i k, Finset.sum_sub_distrib,
    hprod_id i j k l, hprod_id j i k l,
    Finset.sum_congr rfl (fun m _ ↦ by rw [partialDeriv_four_comm_fst_snd hF hΘ hθ i j k m]),
    ← mul_sub, show ∀ A B C : ℝ, (A - B) - (A - C) = C - B from fun _ _ _ ↦ by ring, ← mul_sub]
  simp_rw [← Finset.sum_sub_distrib]
  have hneg : ∑ r : Fin d, ∑ m : Fin d, ∑ s : Fin d,
      ((G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 j k m θ * F3 i r s θ) -
       (G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 i k m θ * F3 j r s θ)) =
      -∑ r : Fin d, ∑ m : Fin d, ∑ s : Fin d,
        (G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 i k m θ * F3 j r s θ - F3 j k m θ * F3 i r s θ) := by
    simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpos_sum : ∑ r : Fin d, ∑ m : Fin d, ∑ s : Fin d,
      ((G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 i k m θ * F3 j r s θ) -
       (G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 j k m θ * F3 i r s θ)) =
      ∑ r : Fin d, ∑ m : Fin d, ∑ s : Fin d,
        (G θ)⁻¹ r m * (G θ)⁻¹ s l * (F3 i k m θ * F3 j r s θ - F3 j k m θ * F3 i r s θ) :=
    Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpos_sum, hneg]; dsimp only [G, F3]; ring

end ExponentialFamilyGeometry

/-! ### Metricity Dichotomy on Two-Dimensional Exponential Families -/

section ExponentialMetricity

variable {n d : ℕ}

private lemma matrix_one_posDef : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one) fun v hv ↦ ?_
  rw [Matrix.one_mulVec]; rcases Function.ne_iff.mp hv with ⟨i, hi⟩
  calc 0 < v i * v i := mul_self_pos.mpr hi
    _ ≤ ∑ j : Fin d, star (v j) * v j := Finset.single_le_sum (f := fun j ↦ star (v j) * v j)
        (fun _ _ ↦ by simp [mul_self_nonneg]) (Finset.mem_univ i)

/-- For `\alpha = 1`, the `\alpha`-connection on an exponential family is the Levi-Civita
connection of the Euclidean metric `fun _ ↦ 1` on `Θ`. -/
theorem isLeviCivitaCoord_expFamily_one {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m))
    (hF : ContDiffOn ℝ 3 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1) :
    IsLeviCivitaCoord Θ (fun _ : Fin d → ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (paramAlphaChristoffelSecond 1 (expFamilyDensity h φ F)) := by
  have hΓ0 : ∀ θ ∈ Θ, ∀ i j k : Fin d,
      paramAlphaChristoffelSecond 1 (expFamilyDensity h φ F) θ i j k = 0 := fun θ hθ i j k ↦ by
    rw [paramAlphaChristoffelSecond_expFamily 1 hΘ hh hφ hF hprob hθ i j k]; ring
  refine (isLeviCivitaCoord_iff Θ _ _).mpr ⟨fun _ _ ↦ contDiffOn_const,
    fun _ _ ↦ matrix_one_posDef, (isMetricCompatibleCoord_iff _ _ _).mpr fun θ hθ i j k ↦ by
      simp only [hΓ0 θ hθ, partialDeriv_const, zero_mul, Finset.sum_const_zero, add_zero],
    (isTorsionFreeCoord_iff _ _).mpr fun θ hθ i j k ↦ by rw [hΓ0 θ hθ i j k, hΓ0 θ hθ j i k]⟩

/-- For `\alpha = 0`, the `\alpha`-connection on an exponential family is the Levi-Civita
connection of the Fisher–Rao metric on `Θ`. -/
theorem isLeviCivitaCoord_expFamily_zero {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m))
    (hF : ContDiffOn ℝ 4 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef) :
    IsLeviCivitaCoord Θ (paramFisherRao (expFamilyDensity h φ F))
      (paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F)) := by
  let M : IsExpFamilyReg h φ F Θ := ⟨hΘ, hh, hφ, hprob⟩
  have hF3 : ContDiffOn ℝ 3 F Θ := hF.of_le (by norm_num)
  refine (isLeviCivitaCoord_iff Θ _ _).mpr ⟨fun i j ↦ contDiffOn_paramFisherRao M hF i j, hpos,
    (isMetricCompatibleCoord_iff _ _ _).mpr fun θ hθ i j k ↦ ?_,
    (isTorsionFreeCoord_iff _ _).mpr fun θ hθ i j k ↦
      paramAlphaChristoffelSecond_symm_expFamily 0 M hF3 hθ i j k⟩
  rw [partialDeriv_paramFisherRao_expFamily M hF3 hθ i j k]
  have hcontract : ∀ a b c : Fin d,
      ∑ m : Fin d, paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F) θ a b m *
        paramFisherRao (expFamilyDensity h φ F) θ m c =
        (1 / 2 : ℝ) * partialDeriv a (partialDeriv b (partialDeriv c F)) θ := fun a b c ↦ by
    simp_rw [paramAlphaChristoffelSecond_expFamily 0 hΘ hh hφ hF3 hprob hθ a b]
    rw [← sum_contract_inv_of_posDef (hpos θ hθ)
      (fun r ↦ (1 / 2 : ℝ) * partialDeriv a (partialDeriv b (partialDeriv r F)) θ) c]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hsym : ∀ m : Fin d, paramFisherRao (expFamilyDensity h φ F) θ j m =
      paramFisherRao (expFamilyDensity h φ F) θ m j := fun m ↦
    congrFun (congrFun (paramFisherRao_isSymm (expFamilyDensity h φ F) θ) m) j
  simp_rw [hsym]
  rw [hcontract i j k, hcontract i k j, partialDeriv_three_comm_snd_thd hF3 hΘ hθ i j k]; ring

/-- For `\alpha = -1`, the `\alpha`-connection on an exponential family is the Levi-Civita
connection of the squared Fisher–Rao metric `G^{(-1)}(\theta) = (\mathrm{Hess}_\theta F)^2`. -/
theorem isLeviCivitaCoord_expFamily_neg_one {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (hh : Measurable h) (hφ : ∀ m : Fin d, Measurable (fun x ↦ φ x m))
    (hF : ContDiffOn ℝ 4 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef) :
    IsLeviCivitaCoord Θ (fun θ ↦ (paramFisherRao (expFamilyDensity h φ F) θ) ^ 2)
      (paramAlphaChristoffelSecond (-1) (expFamilyDensity h φ F)) := by
  let M : IsExpFamilyReg h φ F Θ := ⟨hΘ, hh, hφ, hprob⟩
  let G := paramFisherRao (expFamilyDensity h φ F)
  have hF3 : ContDiffOn ℝ 3 F Θ := hF.of_le (by norm_num)
  have hG_c2 : ∀ a b, ContDiffOn ℝ 2 (fun θ ↦ G θ a b) Θ := contDiffOn_paramFisherRao M hF
  refine (isLeviCivitaCoord_iff Θ _ _).mpr ⟨fun i j ↦ ?_, fun θ hθ ↦ ?_,
    (isMetricCompatibleCoord_iff _ _ _).mpr fun θ hθ i j k ↦ ?_,
    (isTorsionFreeCoord_iff _ _).mpr fun θ hθ i j k ↦
      paramAlphaChristoffelSecond_symm_expFamily (-1) M hF3 hθ i j k⟩
  · rw [show (fun θ ↦ ((G θ) ^ 2) i j) = fun θ ↦ ∑ r : Fin d, G θ i r * G θ r j from
      funext fun θ ↦ by rw [pow_two, Matrix.mul_apply]]
    exact ContDiffOn.sum fun r _ ↦ (hG_c2 i r).mul (hG_c2 r j)
  · rw [show (G θ) ^ 2 = (G θ)ᴴ * G θ by rw [pow_two, (hpos θ hθ).isHermitian]]
    exact Matrix.PosDef.conjTranspose_mul_self _ (hpos θ hθ).mulVec_injective
  · have hd_G : ∀ a b, DifferentiableAt ℝ (fun θ' ↦ G θ' a b) θ := fun a b ↦
      differentiableAt_of_contDiffOn (hG_c2 a b) hΘ (by norm_num) hθ
    rw [show (fun θ' ↦ ((G θ') ^ 2) j k) = fun θ' ↦ ∑ r : Fin d, G θ' j r * G θ' r k from
        funext fun θ' ↦ by rw [pow_two, Matrix.mul_apply],
      partialDeriv_finset_sum Finset.univ (f := fun r θ' ↦ G θ' j r * G θ' r k) i
        fun r _ ↦ (hd_G j r).mul (hd_G r k)]
    have hcontract : ∀ a b c : Fin d,
        ∑ m : Fin d, paramAlphaChristoffelSecond (-1) (expFamilyDensity h φ F) θ a b m *
          ((G θ) ^ 2) m c =
        ∑ r : Fin d, partialDeriv a (partialDeriv b (partialDeriv r F)) θ * G θ r c :=
      fun a b c ↦ by
        simp_rw [paramAlphaChristoffelSecond_expFamily (-1) hΘ hh hφ hF3 hprob hθ a b,
          pow_two, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hstep : ∑ x : Fin d, (∑ r : Fin d, ((1 - (-1 : ℝ)) / 2) *
              (partialDeriv a (partialDeriv b (partialDeriv r F)) θ * (G θ)⁻¹ r x)) *
              (G θ x s * G θ s c) = (∑ x : Fin d, (∑ r : Fin d, (((1 - (-1 : ℝ)) / 2) *
              partialDeriv a (partialDeriv b (partialDeriv r F)) θ) * (G θ)⁻¹ r x) *
              G θ x s) * G θ s c := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mul_assoc]
          exact congrArg (· * G θ s c) (congrArg (· * G θ x s)
            (Finset.sum_congr rfl fun _ _ ↦ by ring))
        rw [hstep, sum_contract_inv_of_posDef (hpos θ hθ)]; ring
    have hG_symm : ∀ a b : Fin d, G θ a b = G θ b a := fun a b ↦
      congrFun (congrFun (paramFisherRao_isSymm (expFamilyDensity h φ F) θ) b) a
    have hG2_symm : ∀ m : Fin d, ((G θ) ^ 2) j m = ((G θ) ^ 2) m j := fun m ↦ by
      rw [pow_two, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hG_symm j s, hG_symm s m, mul_comm]
    calc ∑ r : Fin d, partialDeriv i (fun θ' ↦ G θ' j r * G θ' r k) θ
        = ∑ r : Fin d, (partialDeriv i (partialDeriv j (partialDeriv r F)) θ * G θ r k +
            partialDeriv i (partialDeriv k (partialDeriv r F)) θ * G θ r j) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [partialDeriv_mul i (hd_G j r) (hd_G r k),
              partialDeriv_paramFisherRao_expFamily M hF3 hθ i j r,
              partialDeriv_paramFisherRao_expFamily M hF3 hθ i r k,
              hG_symm j r, partialDeriv_three_comm_snd_thd hF3 hΘ hθ i k r]; ring
      _ = ∑ m : Fin d, paramAlphaChristoffelSecond (-1) (expFamilyDensity h φ F) θ i j m *
            ((G θ) ^ 2) m k +
          ∑ m : Fin d, paramAlphaChristoffelSecond (-1) (expFamilyDensity h φ F) θ i k m *
            ((G θ) ^ 2) j m := by
          rw [Finset.sum_add_distrib, ← hcontract i j k, ← hcontract i k j]
          exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [hG2_symm m])

private noncomputable def expFamilyTwoSkewNumerator (F : (Fin 2 → ℝ) → ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  let T000 := partialDeriv 0 (partialDeriv 0 (partialDeriv 0 F)) θ
  let T001 := partialDeriv 0 (partialDeriv 0 (partialDeriv 1 F)) θ
  let T011 := partialDeriv 0 (partialDeriv 1 (partialDeriv 1 F)) θ
  let T111 := partialDeriv 1 (partialDeriv 1 (partialDeriv 1 F)) θ
  partialDeriv 1 (partialDeriv 1 F) θ * (T000 * T011 - T001 ^ 2) +
    partialDeriv 0 (partialDeriv 0 F) θ * (T111 * T001 - T011 ^ 2) -
    partialDeriv 0 (partialDeriv 1 F) θ * (T000 * T111 - T001 * T011)

private lemma inv_fin_two_entries {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    (h10 : A 1 0 = A 0 1) :
    A⁻¹ 0 0 = A 1 1 / A.det ∧ A⁻¹ 0 1 = -A 0 1 / A.det ∧
    A⁻¹ 1 0 = -A 0 1 / A.det ∧ A⁻¹ 1 1 = A 0 0 / A.det := by
  have hd0 : A.det ≠ 0 := hA.det_pos.ne'
  have hd : A.det = A 0 0 * A 1 1 - A 0 1 * A 0 1 := by rw [Matrix.det_fin_two, h10]
  have hm := Matrix.mul_nonsing_inv A (Ne.isUnit hd0)
  have h00 : A 0 0 * A⁻¹ 0 0 + A 0 1 * A⁻¹ 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hm 0) 0
  have h01 : A 0 0 * A⁻¹ 0 1 + A 0 1 * A⁻¹ 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hm 0) 1
  have h10' : A 0 1 * A⁻¹ 0 0 + A 1 1 * A⁻¹ 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hm 1) 0
  have h11 : A 0 1 * A⁻¹ 0 1 + A 1 1 * A⁻¹ 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hm 1) 1
  exact ⟨eq_div_of_mul_eq hd0 (by rw [hd]; linear_combination A 1 1 * h00 - A 0 1 * h10'),
    eq_div_of_mul_eq hd0 (by rw [hd]; linear_combination A 1 1 * h01 - A 0 1 * h11),
    eq_div_of_mul_eq hd0 (by rw [hd]; linear_combination A 0 0 * h10' - A 0 1 * h00),
    eq_div_of_mul_eq hd0 (by rw [hd]; linear_combination A 0 0 * h11 - A 0 1 * h01)⟩

private lemma coordCurvature_expFamily_two_entries (α : ℝ) {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℝ} {Θ : Set (Fin 2 → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) (hF : ContDiffOn ℝ 4 F Θ)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef)
    {θ : Fin 2 → ℝ} (hθ : θ ∈ Θ) :
    let R := coordCurvature (paramAlphaChristoffelSecond α (expFamilyDensity h φ F)) θ 0 1
    let G := paramFisherRao (expFamilyDensity h φ F) θ
    let c := ((1 - α ^ 2) / 4) * (expFamilyTwoSkewNumerator F θ / G.det)
    R 0 0 = c * G⁻¹ 0 1 ∧ R 0 1 = c * G⁻¹ 1 1 ∧ R 1 0 = -c * G⁻¹ 0 0 ∧ R 1 1 = -c * G⁻¹ 0 1 := by
  have hF3 : ContDiffOn ℝ 3 F Θ := hF.of_le (by norm_num)
  let G := paramFisherRao (expFamilyDensity h φ F) θ
  have hG00 := paramFisherRao_expFamily M.isOpen M.meas_h M.meas_φ hF3 M.prob hθ 0 0
  have hG01 := paramFisherRao_expFamily M.isOpen M.meas_h M.meas_φ hF3 M.prob hθ 0 1
  have hG10 : G 1 0 = G 0 1 :=
    congrFun (congrFun (paramFisherRao_isSymm (expFamilyDensity h φ F) θ) 0) 1
  have hG11 := paramFisherRao_expFamily M.isOpen M.meas_h M.meas_φ hF3 M.prob hθ 1 1
  have hdet_ne : G.det ≠ 0 := (hpos θ hθ).det_pos.ne'
  have hdet_eq : G.det = G 0 0 * G 1 1 - G 0 1 * G 0 1 := by rw [Matrix.det_fin_two, hG10]
  have hGinv := inv_fin_two_entries (hpos θ hθ) hG10
  have h100 := (partialDeriv_three_comm_fst_snd hF3 M.isOpen hθ 1 0 0).trans
    (partialDeriv_three_comm_snd_thd hF3 M.isOpen hθ 0 1 0)
  have h010 := partialDeriv_three_comm_snd_thd hF3 M.isOpen hθ 0 1 0
  have h101 := partialDeriv_three_comm_fst_snd hF3 M.isOpen hθ 1 0 1
  have h110 := (partialDeriv_three_comm_snd_thd hF3 M.isOpen hθ 1 1 0).trans h101
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [coordCurvature_expFamily α M.isOpen M.meas_h M.meas_φ hF M.prob hpos hθ]
     simp only [Fin.sum_univ_two, h100, h010, h101, h110, expFamilyTwoSkewNumerator]
     rw [← hG00, ← hG01, ← hG11, hGinv.1, hGinv.2.1, hGinv.2.2.1, hGinv.2.2.2, hdet_eq]
     field_simp [hdet_ne]; ring)

private lemma expFamilyTwoSkewNumerator_ne_zero_of_curvature
    {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℝ}
    {Θ : Set (Fin 2 → ℝ)} (M : IsExpFamilyReg h φ F Θ) (hF : ContDiffOn ℝ 4 F Θ)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef)
    {θ₀ : Fin 2 → ℝ} (hθ₀ : θ₀ ∈ Θ) {i j k l : Fin 2}
    (hne :
      coordCurvature (paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F)) θ₀ i j k l ≠ 0) :
    expFamilyTwoSkewNumerator F θ₀ ≠ 0 := by
  intro hN0
  have hent := coordCurvature_expFamily_two_entries 0 M hF hpos hθ₀
  have hS0 : expFamilyTwoSkewNumerator F θ₀ /
      (paramFisherRao (expFamilyDensity h φ F) θ₀).det = 0 := by rw [hN0, zero_div]
  have h01 : ∀ k' l' : Fin 2,
      coordCurvature (paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F)) θ₀ 0 1 k' l' = 0 :=
    fun k' l' ↦ by
      fin_cases k' <;> fin_cases l' <;>
        simp only [Fin.zero_eta, Fin.mk_one, hent.1, hent.2.1, hent.2.2.1, hent.2.2.2, hS0,
          mul_zero, zero_mul, neg_zero]
  have h10 : ∀ k' l' : Fin 2,
      coordCurvature (paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F)) θ₀ 1 0 k' l' = 0 :=
    fun k' l' ↦ by
      have h01' := h01 k' l'
      rw [coordCurvature_expFamily 0 M.isOpen M.meas_h M.meas_φ hF M.prob hpos hθ₀] at h01' ⊢
      let A := (paramFisherRao (expFamilyDensity h φ F) θ₀)⁻¹
      let T := fun a b c ↦ partialDeriv a (partialDeriv b (partialDeriv c F)) θ₀
      have hneg : ∑ r : Fin 2, ∑ m : Fin 2, ∑ s : Fin 2,
          A r m * A s l' * (T 1 k' m * T 0 r s - T 0 k' m * T 1 r s) =
          -∑ r : Fin 2, ∑ m : Fin 2, ∑ s : Fin 2,
            A r m * A s l' * (T 0 k' m * T 1 r s - T 1 k' m * T 0 r s) := by
        simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [A, T] at hneg; rw [hneg, mul_neg, h01', neg_zero]
  have hdiag : ∀ a k' l' : Fin 2,
      coordCurvature (paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F)) θ₀ a a k' l' = 0 :=
    fun a k' l' ↦ by
      rw [coordCurvature_expFamily 0 M.isOpen M.meas_h M.meas_φ hF M.prob hpos hθ₀ a a k' l',
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by ring, mul_zero]
  fin_cases i <;> fin_cases j <;>
    exact hne (by first | exact hdiag _ k l | exact h01 k l | exact h10 k l)

private lemma contDiffOn_paramAlphaChristoffelSecond {h : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℝ} {Θ : Set (Fin 2 → ℝ)}
    (M : IsExpFamilyReg h φ F Θ) (hF : ContDiffOn ℝ 4 F Θ)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef)
    (α : ℝ) (i j k : Fin 2) :
    ContDiffOn ℝ 1
      (fun θ ↦ paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ i j k) Θ :=
  (contDiffOn_const.mul (ContDiffOn.sum fun m _ ↦
    (contDiffOn_pd1 M.isOpen (contDiffOn_pd2 M.isOpen (contDiffOn_pd3 M.isOpen hF m) j) i).mul
      (contDiffOn_inv_of_posDef
        (fun a b ↦ (contDiffOn_paramFisherRao M hF a b).of_le (by norm_num)) hpos m k))).congr
    fun _ hθ ↦ paramAlphaChristoffelSecond_expFamily α M.isOpen M.meas_h M.meas_φ
      (hF.of_le (by norm_num)) M.prob hθ i j k

/-- For `d = 2` and `\alpha \notin \{-1, 0, 1\}`, if the Fisher–Rao metric is non-flat on open
`Θ`, then `\nabla^{(\alpha)}` is not the Levi-Civita connection of any `C²` Riemannian metric on
`Θ`. -/
theorem not_exists_isLeviCivitaCoord_expFamily_two {α : ℝ}
    {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℝ}
    {Θ : Set (Fin 2 → ℝ)}
    (hΘ : IsOpen Θ) (hh : Measurable h) (hφ : ∀ m : Fin 2, Measurable (fun x ↦ φ x m))
    (hF : ContDiffOn ℝ 4 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef)
    (hcurv : ∃ θ₀ ∈ Θ, ∃ i j k l : Fin 2,
      coordCurvature (paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F)) θ₀ i j k l ≠ 0)
    (hα1 : α ≠ 1) (hα0 : α ≠ 0) (hαm1 : α ≠ -1) :
    ¬ ∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      IsLeviCivitaCoord Θ g (paramAlphaChristoffelSecond α (expFamilyDensity h φ F)) := by
  rintro ⟨g, hlc⟩
  let M : IsExpFamilyReg h φ F Θ := ⟨hΘ, hh, hφ, hprob⟩
  rcases (isLeviCivitaCoord_iff Θ _ _).mp hlc with ⟨hg_c2, hg_pos, hg_mc, _⟩
  rcases hcurv with ⟨θ₀, hθ₀, _, _, _, _, hcurv0⟩
  have hF3 : ContDiffOn ℝ 3 F Θ := hF.of_le (by norm_num)
  have hN0 := expFamilyTwoSkewNumerator_ne_zero_of_curvature M hF hpos hθ₀ hcurv0
  have hN_c1 : ContDiffOn ℝ 1 (expFamilyTwoSkewNumerator F) Θ := by
    have hp2 : ∀ a b : Fin 2, ContDiffOn ℝ 1 (partialDeriv a (partialDeriv b F)) Θ := fun a b ↦
      (contDiffOn_pd2 hΘ (contDiffOn_pd3 hΘ hF b) a).of_le (by norm_num)
    have hp3 : ∀ a b c : Fin 2,
        ContDiffOn ℝ 1 (partialDeriv a (partialDeriv b (partialDeriv c F))) Θ := fun a b c ↦
      contDiffOn_pd1 hΘ (contDiffOn_pd2 hΘ (contDiffOn_pd3 hΘ hF c) b) a
    exact (((hp2 1 1).mul (((hp3 0 0 0).mul (hp3 0 1 1)).sub ((hp3 0 0 1).pow 2))).add
      ((hp2 0 0).mul (((hp3 1 1 1).mul (hp3 0 0 1)).sub ((hp3 0 1 1).pow 2)))).sub
      ((hp2 0 1).mul (((hp3 0 0 0).mul (hp3 1 1 1)).sub ((hp3 0 0 1).mul (hp3 0 1 1))))
  let U : Set (Fin 2 → ℝ) := {θ ∈ Θ | expFamilyTwoSkewNumerator F θ ≠ 0}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun θ hθ ↦ Filter.inter_mem
    (hΘ.mem_nhds hθ.1) (((hN_c1.continuousOn θ hθ.1).continuousAt
      (hΘ.mem_nhds hθ.1)).preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hθ.2))
  have hθ₀U : θ₀ ∈ U := ⟨hθ₀, hN0⟩
  let G := fun θ ↦ paramFisherRao (expFamilyDensity h φ F) θ
  have hconf : ∀ θ ∈ U, ∀ a b : Fin 2, g θ a b = (g θ 0 0 / G θ 0 0) * G θ a b := by
    intro θ hθU a b; have hθ := hθU.1; have hG_pd := hpos θ hθ
    have hG00_ne : G θ 0 0 ≠ 0 := hG_pd.diag_pos.ne'
    have hG_symm : G θ 1 0 = G θ 0 1 :=
      congrFun (congrFun (paramFisherRao_isSymm (expFamilyDensity h φ F) θ) 0) 1
    have hg_symm : g θ 1 0 = g θ 0 1 := congrFun (congrFun (hg_pos θ hθ).isHermitian 0) 1
    have hΓ_c1 := contDiffOn_paramAlphaChristoffelSecond M hF hpos α
    have hskew00 := hlc.coordCurvature_skew hΘ hΓ_c1 hθ 0 1 0 0
    have hskew01 := hlc.coordCurvature_skew hΘ hΓ_c1 hθ 0 1 0 1
    have hent := coordCurvature_expFamily_two_entries α M hF hpos hθ
    have h1a2 : 1 - α ^ 2 ≠ 0 := fun h0 ↦ by
      rcases sq_eq_one_iff.mp (by linarith : α ^ 2 = 1) with rfl | rfl <;> contradiction
    simp only [Fin.sum_univ_two, hent.1, hent.2.1, hent.2.2.1, hent.2.2.2,
      hg_symm] at hskew00 hskew01
    have hGinv := inv_fin_two_entries hG_pd hG_symm
    have hdet_eq : (G θ).det = G θ 0 0 * G θ 1 1 - G θ 0 1 * G θ 0 1 := by
      rw [Matrix.det_fin_two, hG_symm]
    dsimp only [G] at hskew00 hskew01 hGinv hdet_eq
    rw [hGinv.2.1, hGinv.2.2.2, hdet_eq] at hskew00
    rw [hGinv.1, hGinv.2.1, hGinv.2.2.2, hdet_eq] at hskew01
    have hdet_poly : G θ 0 0 * G θ 1 1 - G θ 0 1 ^ 2 ≠ 0 := fun h0 ↦
      hG_pd.det_pos.ne' (by rw [hdet_eq]; dsimp only [G] at h0; linear_combination h0)
    have hc_num_ne : ((1 - α ^ 2) / 4) * expFamilyTwoSkewNumerator F θ ≠ 0 :=
      mul_ne_zero (div_ne_zero h1a2 (by norm_num)) hθU.2
    dsimp only [G] at hdet_poly; field_simp [hdet_poly] at hskew00 hskew01
    have hdiv_eq : ∀ u v : ℝ, ((1 - α ^ 2) / 4) * expFamilyTwoSkewNumerator F θ *
        (G θ 0 0 * u - v * g θ 0 0) = 0 → u = (g θ 0 0 / G θ 0 0) * v := fun u v h ↦
      mul_left_cancel₀ hG00_ne ((sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc_num_ne)).trans
        (by field_simp [hG00_ne]))
    fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · field_simp [hG00_ne]
    · exact hdiv_eq _ _ (by dsimp only [G]; linear_combination hskew00 / 8)
    · rw [hg_symm, hG_symm]; exact hdiv_eq _ _ (by dsimp only [G]; linear_combination hskew00 / 8)
    · exact hdiv_eq _ _ (by dsimp only [G]; linear_combination hskew01 / 4)
  let hc_fn : (Fin 2 → ℝ) → ℝ := fun θ ↦ g θ 0 0 / G θ 0 0
  have hc_pos : 0 < hc_fn θ₀ := div_pos (hg_pos θ₀ hθ₀).diag_pos (hpos θ₀ hθ₀).diag_pos
  have hdc : DifferentiableAt ℝ hc_fn θ₀ := differentiableAt_of_contDiffOn
    ((((hg_c2 0 0).mono fun _ (h : _ ∈ U) ↦ h.1).of_le (by norm_num)).div
      (((contDiffOn_paramFisherRao M hF 0 0).mono fun _ (h : _ ∈ U) ↦ h.1).of_le (by norm_num))
      (fun θ hθU ↦ (hpos θ hθU.1).diag_pos.ne')) hU_open le_rfl hθ₀U
  have hdG : ∀ j k : Fin 2, DifferentiableAt ℝ (fun θ ↦ G θ j k) θ₀ := fun j k ↦
    differentiableAt_of_contDiffOn (contDiffOn_paramFisherRao M hF j k) hΘ (by norm_num) hθ₀
  have hG0_symm : ∀ a b : Fin 2, G θ₀ a b = G θ₀ b a := fun a b ↦
    congrFun (congrFun (paramFisherRao_isSymm (expFamilyDensity h φ F) θ₀) b) a
  have hcompat_conf : ∀ i j k : Fin 2, partialDeriv i hc_fn θ₀ * G θ₀ j k =
      -α * hc_fn θ₀ * partialDeriv i (partialDeriv j (partialDeriv k F)) θ₀ := fun i j k ↦ by
    have hlhs : partialDeriv i (fun θ ↦ g θ j k) θ₀ = partialDeriv i hc_fn θ₀ * G θ₀ j k +
        hc_fn θ₀ * partialDeriv i (partialDeriv j (partialDeriv k F)) θ₀ := by
      rw [partialDeriv_congr_eventuallyEq i
          (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ₀U) fun θ hθU ↦ hconf θ hθU j k),
        partialDeriv_mul i hdc (hdG j k), partialDeriv_paramFisherRao_expFamily M hF3 hθ₀ i j k]
    have hmc := (isMetricCompatibleCoord_iff Θ g _).mp hg_mc θ₀ hθ₀ i j k
    have hcontract : ∀ a b c : Fin 2,
        ∑ m : Fin 2, paramAlphaChristoffelSecond α (expFamilyDensity h φ F) θ₀ a b m *
          (hc_fn θ₀ * G θ₀ m c) =
        hc_fn θ₀ * ((1 - α) / 2) * partialDeriv a (partialDeriv b (partialDeriv c F)) θ₀ :=
      fun a b c ↦ by
        simp_rw [paramAlphaChristoffelSecond_expFamily α hΘ hh hφ hF3 hprob hθ₀ a b]
        rw [← sum_contract_inv_of_posDef (hpos θ₀ hθ₀)
          (fun r ↦ hc_fn θ₀ * ((1 - α) / 2) *
            partialDeriv a (partialDeriv b (partialDeriv r F)) θ₀) c]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; dsimp only [G]; rw [← mul_assoc]; refine congrArg (· * _) ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hgm1 : ∀ m : Fin 2, g θ₀ m k = hc_fn θ₀ * G θ₀ m k := fun m ↦ hconf θ₀ hθ₀U m k
    have hgm2 : ∀ m : Fin 2, g θ₀ j m = hc_fn θ₀ * G θ₀ m j := fun m ↦ by
      rw [hconf θ₀ hθ₀U j m, hG0_symm j m]
    simp_rw [hgm1, hgm2] at hmc
    rw [hmc, hcontract i j k, hcontract i k j,
      partialDeriv_three_comm_snd_thd hF3 hΘ hθ₀ i k j] at hlhs; linarith
  let w : Fin 2 → ℝ := fun i ↦ -(partialDeriv i hc_fn θ₀) / (α * hc_fn θ₀)
  have hw_eq : ∀ i j k : Fin 2,
      partialDeriv i (partialDeriv j (partialDeriv k F)) θ₀ = w i * G θ₀ j k := fun i j k ↦ by
    have hmul := hcompat_conf i j k; dsimp [w]; field_simp [mul_ne_zero hα0 hc_pos.ne']; linarith
  have heq001 : w 0 * G θ₀ 0 1 = w 1 * G θ₀ 0 0 := by
    have hsym := (partialDeriv_three_comm_fst_snd hF3 hΘ hθ₀ 1 0 0).trans
      (partialDeriv_three_comm_snd_thd hF3 hΘ hθ₀ 0 1 0)
    rw [hw_eq 1 0 0, hw_eq 0 0 1] at hsym; exact hsym.symm
  have heq011 : w 0 * G θ₀ 1 1 = w 1 * G θ₀ 0 1 := by
    have hsym := partialDeriv_three_comm_fst_snd hF3 hΘ hθ₀ 0 1 1
    rw [hw_eq 0 1 1, hw_eq 1 0 1] at hsym; exact hsym
  have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
    rw [Matrix.det_fin_two, hG0_symm 1 0]
    linear_combination G θ₀ 0 0 * heq011 - G θ₀ 0 1 * heq001 : w 0 * (G θ₀).det = 0
    )).resolve_right (hpos θ₀ hθ₀).det_pos.ne'
  have hw1 : w 1 = 0 := (mul_eq_zero.mp (by rw [← heq001, hw0, zero_mul] :
    w 1 * G θ₀ 0 0 = 0)).resolve_right (hpos θ₀ hθ₀).diag_pos.ne'
  have hF3_zero : ∀ a b c : Fin 2, partialDeriv a (partialDeriv b (partialDeriv c F)) θ₀ = 0 :=
    fun a b c ↦ by rw [hw_eq a b c]; fin_cases a <;> simp [hw0, hw1]
  apply hN0; dsimp only [expFamilyTwoSkewNumerator]; simp only [hF3_zero]; ring

/-- Complete characterization of metricity for `\alpha`-connections on a non-flat two-dimensional
exponential family: `\nabla^{(\alpha)}` is Levi-Civita for some `C²` Riemannian metric on `Θ` if
and only if `\alpha \in \{-1, 0, 1\}`. -/
theorem exists_isLeviCivitaCoord_expFamily_two_iff (α : ℝ)
    {h : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℝ}
    {Θ : Set (Fin 2 → ℝ)} (hΘ : IsOpen Θ) (hh : Measurable h)
    (hφ : ∀ m : Fin 2, Measurable (fun x ↦ φ x m)) (hF : ContDiffOn ℝ 4 F Θ)
    (hprob : ∀ θ ∈ Θ, ∫ x : Fin n → ℝ, expFamilyDensity h φ F x θ = 1)
    (hpos : ∀ θ ∈ Θ, (paramFisherRao (expFamilyDensity h φ F) θ).PosDef)
    (hcurv : ∃ θ₀ ∈ Θ, ∃ i j k l : Fin 2,
      coordCurvature (paramAlphaChristoffelSecond 0 (expFamilyDensity h φ F)) θ₀ i j k l ≠ 0) :
    (∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      IsLeviCivitaCoord Θ g (paramAlphaChristoffelSecond α (expFamilyDensity h φ F))) ↔
      α = -1 ∨ α = 0 ∨ α = 1 := by
  constructor
  · intro hex; by_contra hnot; push Not at hnot
    exact not_exists_isLeviCivitaCoord_expFamily_two hΘ hh hφ hF hprob hpos hcurv
      hnot.2.2 hnot.2.1 hnot.1 hex
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, isLeviCivitaCoord_expFamily_neg_one hΘ hh hφ hF hprob hpos⟩
    · exact ⟨_, isLeviCivitaCoord_expFamily_zero hΘ hh hφ hF hprob hpos⟩
    · exact ⟨_, isLeviCivitaCoord_expFamily_one hΘ hh hφ (hF.of_le (by norm_num)) hprob⟩

end ExponentialMetricity

end Papers.arxiv_2508_00371

end
