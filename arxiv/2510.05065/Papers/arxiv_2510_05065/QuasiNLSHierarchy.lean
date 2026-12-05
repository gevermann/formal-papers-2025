module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.IntroConservation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gutkin Recursion $\mathcal{PT}$-Parity and Quasi-NLS 1-Soliton (Subsection 2.2)

Formalizes the all-orders Gutkin recursion (`E68`, `E029`) and the quasi-NLS 1-soliton amplitude
(`NEq3`) in Subsection 2.2 of `arXiv:2510.05065v1`.

## Main declarations

- `nlsRecDensity_zero_eq`, `nlsRecDensity_one_eq`, `nlsRecDensity_two_eq`: evaluation of
  Gutkin's recursion densities at $n = 0, 1, 2$ in terms of `E68`.
- `isPTEvenScalar_I_pow_nlsRecDensity`, `isPTOddScalar_nlsVarAnomaly_of_ptEven`,
  `isPTOddScalar_nlsVarAnomalySum_of_ptEven`: all-orders $\mathcal{PT}$-parity of Gutkin's
  recursion and full $k$-sum variational charge variations (`E029`).
- `quasiNLSOneSolitonModulus`, `quasiNLSOneSolitonModulus_pos`,
  `isPTEvenReal_quasiNLSOneSolitonModulus`: positivity guard and $\mathcal{PT}$-evenness (`NEq3`).

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Subsection 2.2
  (`\label{Se2}`, lines 259–286, equations `E68`, `E029`, `NEq3`).
-/

namespace Papers.arxiv_2510_05065

open Complex

public section

private lemma hasDerivAt_star_eval {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y : ℝ ↦ star (f y)) (star (deriv f x)) x :=
  hf.hasDerivAt.star

private lemma hasDerivAt_star_mul {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y ↦ star (f y) * g y)
      (star (deriv f x) * g x + star (f x) * deriv g x) x :=
  (hasDerivAt_star_eval hf).mul hg.hasDerivAt

private lemma hasDerivAt_mul_star {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y ↦ f y * star (g y))
      (deriv f x * star (g x) + f x * star (deriv g x)) x :=
  hf.hasDerivAt.mul (hasDerivAt_star_eval hg)

private lemma deriv_deriv_x_eq_iteratedDeriv2 (f : ℝ → ℂ) (x : ℝ) :
    deriv (deriv f) x = iteratedDeriv 2 f x := by
  rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]

private lemma hasDerivAt_nlsRho2_x {f : ℝ → ℂ} {x : ℝ}
    (h0 : DifferentiableAt ℝ f x) (h1 : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (fun y ↦ star (f y) * deriv f y - f y * star (deriv f y))
      ((star (deriv f x) * deriv f x + star (f x) * iteratedDeriv 2 f x) -
        (deriv f x * star (deriv f x) + f x * star (iteratedDeriv 2 f x))) x := by
  have hsub := (hasDerivAt_star_mul h0 h1).sub (hasDerivAt_mul_star h0 h1)
  rwa [deriv_deriv_x_eq_iteratedDeriv2] at hsub

private lemma ptEven_apply_neg {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) (x t : ℝ) :
    u (-x) (-t) = star (u x t) := by
  simpa [ptScalar_apply] using congrArg star (hu x t)

private lemma normSq_fun_eq (f : ℝ → ℂ) :
    (fun y ↦ (Complex.normSq (f y) : ℂ)) = fun y ↦ star (f y) * f y := by
  ext y; rw [mul_comm, ← Complex.mul_conj]; simp

private lemma neg_I_mul_I : (-I : ℂ) * I = 1 := by
  calc (-I : ℂ) * I = -(I ^ 2) := by ring
  _ = 1 := by rw [Complex.I_sq]; ring

private lemma normSq_div_star_eq (z : ℂ) : (Complex.normSq z : ℂ) / star z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [← Complex.mul_conj]; simp only [Complex.star_def]
    exact mul_div_cancel_right₀ z (star_ne_zero.mpr hz)

/-! ### Gutkin recursion densities at $n = 0, 1, 2$ and `E68` charge densities -/

/-- The $n = 0$ Gutkin recursion density coincides with the first charge density $|q_d|^2$
in `E68`. -/
theorem nlsRecDensity_zero_eq (kappa : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsRecDensity kappa q 0 x t = (Complex.normSq (q x t) : ℂ) :=
  nlsRecDensity_zero kappa q x t

/-- The $n = 1$ Gutkin recursion density coincides with $\frac{1}{2}$ times the second charge
density $q_d^* q_{d,x} - q_d q_{d,x}^*$ in `E68`. -/
theorem nlsRecDensity_one_eq (kappa : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsRecDensity kappa q 1 x t =
      (1 / 2 : ℂ) * (star (q x t) * deriv (fun y ↦ q y t) x -
        q x t * star (deriv (fun y ↦ q y t) x)) := by
  have hfun : (fun y ↦ (Complex.normSq (q y t) : ℂ) / star (q y t)) = fun y ↦ q y t :=
    funext fun y ↦ normSq_div_star_eq (q y t)
  rw [nlsRecDensity_one, hfun, normSq_div_star_eq]; ring

/-- The $n = 2$ Gutkin recursion density equals $-\frac{1}{2}$ times the third charge density
$\frac{1}{2}(|q_{d,x}|^2 + \kappa |q_d|^4)$ in `E68` modulo the total spatial derivative
$\partial_x \big(\frac{1}{4}(q_d^* q_{d,x} - q_d q_{d,x}^*)\big)$ and the recursion's
$-\frac{1}{2}\kappa |q_d|^4 + \frac{1}{2} q_d (q_{d,x}^*)^2 / q_d^*$ terms. -/
theorem nlsRecDensity_two_eq (kappa : ℝ) {q : ℝ → ℝ → ℂ} {x t : ℝ}
    (hq_ne : q x t ≠ 0) (hq_x : ContDiffAt ℝ 2 (fun y ↦ q y t) x) :
    nlsRecDensity kappa q 2 x t =
      -(1 / 2 : ℂ) * ((Complex.normSq (deriv (fun y ↦ q y t) x) : ℂ) +
        (kappa : ℂ) * (Complex.normSq (q x t) : ℂ) ^ 2) -
      (1 / 2 : ℂ) * (kappa : ℂ) * (Complex.normSq (q x t) : ℂ) ^ 2 +
      (1 / 2 : ℂ) * (q x t * star (deriv (fun y ↦ q y t) x) ^ 2 / star (q x t)) +
      deriv (fun y ↦ (1 / 4 : ℂ) * (star (q y t) * deriv (fun z ↦ q z t) y -
        q y t * star (deriv (fun z ↦ q z t) y))) x := by
  have h0 := differentiableAt_iteratedDeriv_x hq_x (by decide : 0 < 2)
  have h1 := differentiableAt_iteratedDeriv_x hq_x (by decide : 1 < 2)
  rw [iteratedDeriv_zero] at h0; rw [iteratedDeriv_one] at h1
  let rho1 : ℝ → ℂ := fun y ↦
    (1 / 2 : ℂ) * (star (q y t) * deriv (fun z ↦ q z t) y -
      q y t * star (deriv (fun z ↦ q z t) y))
  have hrho1_eq : ∀ y : ℝ, nlsRecDensity kappa q 1 y t = rho1 y := fun y ↦ by
    have hfun : (fun z ↦ (Complex.normSq (q z t) : ℂ) / star (q z t)) = fun z ↦ q z t :=
      funext fun z ↦ normSq_div_star_eq (q z t)
    dsimp only [rho1]; rw [nlsRecDensity_one, hfun, normSq_div_star_eq]; ring
  have hrho1_deriv : HasDerivAt rho1
      ((1 / 2 : ℂ) * (star (q x t) * iteratedDeriv 2 (fun z ↦ q z t) x -
        q x t * star (iteratedDeriv 2 (fun z ↦ q z t) x))) x := by
    convert (hasDerivAt_nlsRho2_x h0 h1).const_mul (1 / 2 : ℂ) using 1; ring
  have hqs_ne : star (q x t) ≠ 0 := star_ne_zero.mpr hq_ne
  have hdiv' : deriv (fun y ↦ rho1 y / star (q y t)) x =
      ((1 / 2 : ℂ) * (star (q x t) * iteratedDeriv 2 (fun z ↦ q z t) x -
        q x t * star (iteratedDeriv 2 (fun z ↦ q z t) x)) * star (q x t) -
      rho1 x * star (deriv (fun y ↦ q y t) x)) / star (q x t) ^ 2 :=
    (hrho1_deriv.div (hasDerivAt_star_eval h0) hqs_ne).deriv
  have hanti :
      (∑ p ∈ Finset.antidiagonal 0, nlsRecDensity kappa q p.1 x t * nlsRecDensity kappa q p.2 x t) =
        (Complex.normSq (q x t) : ℂ) ^ 2 := by simp [sq]
  rw [nlsRecDensity_succ_succ, hanti, show (0 : ℕ) + 1 = 1 from rfl,
    show (fun y ↦ nlsRecDensity kappa q 1 y t / star (q y t)) = fun y ↦ rho1 y / star (q y t) from
      funext fun y ↦ by rw [hrho1_eq y], hdiv', hrho1_eq x,
    show (fun y ↦ (1 / 4 : ℂ) * (star (q y t) * deriv (fun z ↦ q z t) y -
        q y t * star (deriv (fun z ↦ q z t) y))) = fun y ↦ (1 / 2 : ℂ) * rho1 y from
      funext fun y ↦ by dsimp only [rho1]; ring,
    (hrho1_deriv.const_mul (1 / 2 : ℂ)).deriv,
    congrFun (normSq_fun_eq (fun y ↦ deriv (fun z ↦ q z t) y)) x,
    congrFun (normSq_fun_eq (fun y ↦ q y t)) x]
  dsimp only [rho1]; field_simp [hqs_ne]; ring

/-! ### All-orders $\mathcal{PT}$-parity of Gutkin's recursion (`E029`) -/

/-- Strong induction: for every $n \in \mathbb{N}$, the normalized Gutkin charge density
$i^n \rho_d^n$ is $\mathcal{PT}$-even whenever $q_d$ is $\mathcal{PT}$-even and nonvanishing
(`E68` recursion, `E029`). -/
theorem isPTEvenScalar_I_pow_nlsRecDensity (kappa : ℝ) {q : ℝ → ℝ → ℂ}
    (hq : IsPTEvenScalar q) (hq_ne : ∀ x t : ℝ, q x t ≠ 0) (n : ℕ) :
    IsPTEvenScalar (fun x t ↦ I ^ n * nlsRecDensity kappa q n x t) := by
  have hdiv_pt : ∀ a b : ℝ, (Complex.normSq (q a b) : ℂ) / star (q a b) = q a b := fun a b ↦ by
    rw [← Complex.mul_conj]; simp only [Complex.star_def]
    exact mul_div_cancel_right₀ (q a b) (star_ne_zero.mpr (hq_ne a b))
  have hq_val : ∀ a b : ℝ, q (-a) (-b) = star (q a b) := ptEven_apply_neg hq
  have hqx_val : ∀ a b : ℝ, deriv (fun y ↦ q y (-b)) (-a) = -star (deriv (fun y ↦ q y b) a) :=
    fun a b ↦ by simpa using congrArg star (isPTOddScalar_deriv_x hq a b)
  have hpow_id : ∀ j : ℕ, (-I : ℂ) ^ j * I ^ j = 1 := fun j ↦ by
    rw [← mul_pow, neg_I_mul_I, one_pow]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · intro x t
      simp only [ptScalar_apply, pow_zero, one_mul, nlsRecDensity_zero, hq_val x t,
        Complex.normSq_conj, Complex.star_def, Complex.conj_ofReal]
    · intro x t
      have hrho1 : ∀ a b : ℝ, nlsRecDensity kappa q 1 a b =
          (1 / 2 : ℂ) * (star (q a b) * deriv (fun y ↦ q y b) a -
            star (deriv (fun y ↦ q y b) a) * q a b) := fun a b ↦ by
        have hdiv : (fun y ↦ (Complex.normSq (q y b) : ℂ) / star (q y b)) = fun y ↦ q y b :=
          funext fun y ↦ hdiv_pt y b
        rw [nlsRecDensity_one, hdiv, hdiv_pt a b]
      simp only [ptScalar_apply, hrho1, star_mul, star_sub, star_div₀, Complex.star_def,
        star_one, star_ofNat, hq_val x t, hqx_val x t]
      simp [Complex.conj_I]; ring
    · intro x t
      let k := m + 1
      have hk := ih k (by omega)
      have hratio_even : IsPTEvenScalar
          (fun a b ↦ I ^ k * nlsRecDensity kappa q k a b / star (q a b)) := fun a b ↦ by
        simp only [ptScalar_apply, star_div₀]
        have hnum := hk a b; simp only [ptScalar_apply] at hnum
        rw [hnum, star_star, hq_val a b]
      have hratio_deriv_odd := isPTOddScalar_deriv_x hratio_even x t
      simp only [ptScalar_apply] at hratio_deriv_odd
      have hratio_eq : ∀ s : ℝ, (fun y ↦ nlsRecDensity kappa q k y s / star (q y s)) =
          fun y ↦ (-I) ^ k * (I ^ k * nlsRecDensity kappa q k y s / star (q y s)) := fun s ↦
        funext fun y ↦ by rw [← mul_div_assoc, ← mul_assoc, hpow_id k, one_mul]
      have hI_pow : I ^ k * (-1 : ℂ) = (-1 : ℂ) ^ (k + 1) * (-I) ^ k := by
        rw [show (I : ℂ) = (-1 : ℂ) * (-I) by ring, mul_pow, pow_succ]; ring
      have hderiv_ratio :
          star (deriv (fun y ↦ nlsRecDensity kappa q k y (-t) / star (q y (-t))) (-x)) =
            (-1 : ℂ) ^ (k + 1) * deriv (fun y ↦ nlsRecDensity kappa q k y t / star (q y t)) x := by
        rw [hratio_eq (-t), hratio_eq t, deriv_const_mul_field, deriv_const_mul_field,
          star_mul, hratio_deriv_odd, star_pow, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        calc
          (-deriv (fun y ↦ I ^ k * nlsRecDensity kappa q k y t / star (q y t)) x) * I ^ k
            = (I ^ k * (-1 : ℂ)) *
                deriv (fun y ↦ I ^ k * nlsRecDensity kappa q k y t / star (q y t)) x := by ring
          _ = (-1 : ℂ) ^ (k + 1) * ((-I) ^ k *
                deriv (fun y ↦ I ^ k * nlsRecDensity kappa q k y t / star (q y t)) x) := by
                rw [hI_pow]; ring
      have hrho_star : ∀ j < m + 2, ∀ a b : ℝ,
          star (nlsRecDensity kappa q j (-a) (-b)) =
            (-1 : ℂ) ^ j * nlsRecDensity kappa q j a b := fun j hj a b ↦ by
        have h := ih j hj a b; simp only [ptScalar_apply, star_mul, star_pow] at h
        calc star (nlsRecDensity kappa q j (-a) (-b))
            = (star (nlsRecDensity kappa q j (-a) (-b)) * star I ^ j) * I ^ j := by
                simp only [Complex.star_def, Complex.conj_I, mul_assoc, hpow_id j, mul_one]
          _ = (I ^ j * nlsRecDensity kappa q j a b) * I ^ j := by rw [h]
          _ = (-1 : ℂ) ^ j * nlsRecDensity kappa q j a b := by
                rw [mul_right_comm, ← mul_pow, Complex.I_mul_I]
      have hsum :
          star (∑ p ∈ Finset.antidiagonal m,
            nlsRecDensity kappa q p.1 (-x) (-t) * nlsRecDensity kappa q p.2 (-x) (-t)) =
          (-1 : ℂ) ^ m * ∑ p ∈ Finset.antidiagonal m,
            nlsRecDensity kappa q p.1 x t * nlsRecDensity kappa q p.2 x t := by
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_eq := Finset.mem_antidiagonal.mp hp
        rw [star_mul, hrho_star p.1 (by omega) x t, hrho_star p.2 (by omega) x t, ← hp_eq,
          pow_add]; ring
      have hm_pow : (-1 : ℂ) ^ (m + 2) = (-1 : ℂ) ^ m := by rw [pow_add]; norm_num
      have hpow_m1 : -((-1 : ℂ) ^ (m + 1)) = (-1 : ℂ) ^ m := by rw [pow_succ]; ring
      have hI_step : (-I : ℂ) ^ (m + 2) * (-1 : ℂ) ^ m = I ^ (m + 2) := by
        rw [← hm_pow, ← mul_pow]; ring
      simp only [ptScalar_apply, nlsRecDensity_succ_succ, star_sub, star_mul, star_div₀, star_pow,
        Complex.star_def, Complex.conj_I, star_one, star_ofNat, Complex.conj_ofReal, hq_val x t,
        hqx_val x t, hsum]
      have h1 : (starRingEnd ℂ) (deriv (fun y ↦ nlsRecDensity kappa q (m + 1) y (-t) /
          (starRingEnd ℂ) (q y (-t))) (-x)) =
          (-1 : ℂ) ^ m * deriv (fun y ↦ nlsRecDensity kappa q (m + 1) y t / star (q y t)) x := by
        change star (deriv (fun y ↦ nlsRecDensity kappa q k y (-t) / star (q y (-t))) (-x)) = _
        rw [hderiv_ratio]; change (-1 : ℂ) ^ (m + 2) * _ = _; rw [hm_pow]
      rw [h1, show (starRingEnd ℂ) (nlsRecDensity kappa q (m + 1) (-x) (-t)) =
        (-1 : ℂ) ^ (m + 1) * nlsRecDensity kappa q (m + 1) x t from hrho_star k (by omega) x t]
      simp only [Complex.star_def, starRingEnd_self_apply]
      linear_combination (-I : ℂ) ^ (m + 2) *
        ((starRingEnd ℂ) (deriv (fun y ↦ q y t) x) *
          (nlsRecDensity kappa q (m + 1) x t / (starRingEnd ℂ) (q x t)) / 2) * hpow_m1 +
        (((starRingEnd ℂ) (q x t) * deriv (fun y ↦ nlsRecDensity kappa q (m + 1) y t /
            (starRingEnd ℂ) (q y t)) x -
          (starRingEnd ℂ) (deriv (fun y ↦ q y t) x) *
            (nlsRecDensity kappa q (m + 1) x t / (starRingEnd ℂ) (q x t))) / 2 -
          (kappa : ℂ) * ∑ p ∈ Finset.antidiagonal m,
            nlsRecDensity kappa q p.1 x t * nlsRecDensity kappa q p.2 x t) * hI_step

/-- For a $\mathcal{PT}$-even variational derivative $\mu$ and $\mathcal{PT}$-even anomaly
$\mathcal{Y}$, the variational integrand $-i \mu \mathcal{Y} + i \mu^* \mathcal{Y}^*$ in
`E029` is $\mathcal{PT}$-odd. -/
theorem isPTOddScalar_nlsVarAnomaly_of_ptEven {mu Y : ℝ → ℝ → ℂ}
    (hmu : IsPTEvenScalar mu) (hY : IsPTEvenScalar Y) :
    IsPTOddScalar (fun x t ↦ -I * mu x t * Y x t + I * star (mu x t) * star (Y x t)) :=
  fun x t ↦ by
    simp only [ptScalar_apply, ptEven_apply_neg hmu x t, ptEven_apply_neg hY x t, star_add,
      star_mul, star_neg, Complex.star_def, Complex.conj_I, starRingEnd_self_apply]
    ring

/-- Full $k$-sum Euler–Lagrange variational anomaly parity (`E029`): whenever each variational
coefficient $\mu_k = (-1)^k \partial_x^k (\partial \rho_d^n / \partial q_d^{(k)})$ ($k < M$)
and the deformation $\mathcal{Y}$ are $\mathcal{PT}$-even, the full variational integrand
$\sum_{k=0}^{M-1} (-i \mu_k \mathcal{Y} + i \mu_k^* \mathcal{Y}^*)$ is $\mathcal{PT}$-odd. -/
theorem isPTOddScalar_nlsVarAnomalySum_of_ptEven (M : ℕ) {mu : ℕ → ℝ → ℝ → ℂ} {Y : ℝ → ℝ → ℂ}
    (hmu : ∀ k < M, IsPTEvenScalar (mu k)) (hY : IsPTEvenScalar Y) :
    IsPTOddScalar (fun x t ↦ ∑ k ∈ Finset.range M,
      (-I * mu k x t * Y x t + I * star (mu k x t) * star (Y x t))) := fun x t ↦ by
  simp only [ptScalar_apply, star_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk ↦
    isPTOddScalar_nlsVarAnomaly_of_ptEven (hmu k (Finset.mem_range.mp hk)) hY x t

/-! ### Quasi-NLS 1-soliton amplitude (`NEq3`) -/

/-- Modulus profile $|q^{\text{1-Sol}}_d(x, t)|$ of the quasi-NLS 1-soliton (`NEq3`). -/
@[expose] noncomputable def quasiNLSOneSolitonModulus (eps rho eta v x t : ℝ) : ℝ :=
  (((2 + eps) / 2) * (rho ^ 2 / |eta|) *
    (Real.cosh ((1 + eps) * (x - v * t)))⁻¹ ^ 2) ^ ((1 : ℝ) / (2 + 2 * eps))

lemma quasiNLSOneSolitonModulus_def (eps rho eta v x t : ℝ) :
    quasiNLSOneSolitonModulus eps rho eta v x t =
      (((2 + eps) / 2) * (rho ^ 2 / |eta|) *
        (Real.cosh ((1 + eps) * (x - v * t)))⁻¹ ^ 2) ^ ((1 : ℝ) / (2 + 2 * eps)) :=
  rfl

/-- Positivity and well-definedness guard for `NEq3`: when $\varepsilon > -1$, $\rho \neq 0$, and
$\eta \neq 0$, the fractional exponent $1/(2 + 2\varepsilon)$ has positive denominator and the
base is strictly positive everywhere, so $|q^{\text{1-Sol}}_d(x, t)| > 0$. -/
theorem quasiNLSOneSolitonModulus_pos {eps rho eta : ℝ} (heps : -1 < eps)
    (hrho : rho ≠ 0) (heta : eta ≠ 0) (v x t : ℝ) :
    0 < quasiNLSOneSolitonModulus eps rho eta v x t := by
  rw [quasiNLSOneSolitonModulus_def]
  exact Real.rpow_pos_of_pos (mul_pos
    (mul_pos (by linarith) (div_pos (sq_pos_of_ne_zero hrho) (abs_pos.mpr heta)))
    (sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _)))) _

/-- The quasi-NLS 1-soliton amplitude $|q^{\text{1-Sol}}_d|$ is $\mathcal{PT}$-even (`NEq3`). -/
theorem isPTEvenReal_quasiNLSOneSolitonModulus (eps rho eta v : ℝ) :
    IsPTEvenReal (quasiNLSOneSolitonModulus eps rho eta v) := fun x t ↦ by
  simp only [ptReal_apply, quasiNLSOneSolitonModulus_def]
  rw [show (1 + eps) * (-x - v * -t) = -((1 + eps) * (x - v * t)) by ring, Real.cosh_neg]

end

end Papers.arxiv_2510_05065
