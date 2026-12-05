module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Short-time blowup
   statistics of a Brownian particle in repulsive potentials", arXiv:2509.01252 (v1),
   https://arxiv.org/abs/2509.01252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deterministic Blowup Dynamics and Dimensionless Asymptotic Constants

This module formalizes the deterministic blowup solution, repulsive power-law potential,
and the $n$-dependent Gamma-function constants $\alpha_n$, $A_n$, $\mu_n$, $\kappa_n$, and
$\beta_n$ governing the short-time blowup statistics of an overdamped Brownian particle in a
repulsive potential $U(x, n) = -x^{n+1}/(n+1)$.

## Main declarations

- `determSol` / `hasDerivAt_determSol` / `tendsto_determSol_atTop`: exact finite-time blowup
  solution of $\dot{x}(t) = x(t)^n$ starting from $x_0 > 0$.
- `repulsivePotential` / `hasDerivAt_repulsivePotential`: repulsive potential
  $U(x, n) = -x^{n+1}/(n+1)$ with $-U'(x, n) = x^n$.
- `alphaConst`: leading exponential rate $\alpha_n$ from Krapivsky–Meerson (2025).
- `actionConst` / `actionConst_pos` / `actionConst_eq_posGamma` / `actionConst_three`:
  WKB action constant $A_n > 0$ and its exact evaluation at $n = 3$.
- `multiplicityConst` / `kappaConst` / `betaConst`: pre-exponential factor $\mu_n \kappa_n$
  and exponential constant $\beta_n$ of the short-time blowup-time distribution.
- `betaConst_eq_alphaConst`: proof that $\beta_n = \alpha_n$ for every integer $n \ge 2$.
- `saddle_value_eq_beta` / `saddle_prefactor_eq_kappa`: algebraic identities linking the
  saddle-point parameters of $s T - A_n s^{(n+1)/(2n)}$ to $\beta_n$ and $\kappa_n$.

## Source correspondence

- `M2025_resub.tex` (`arXiv:2509.01252v1`), Section 1 and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_01252

open Filter Real
open scoped Topology

/-! ### Deterministic Blowup Solution and Repulsive Potential -/

/-- Exact deterministic solution $x(t) = x_0 [1 - (n - 1) x_0^{n - 1} t]^{-1/(n - 1)}$
of $\dot{x}(t) = x(t)^n$ with initial condition $x(0) = x_0 > 0$ on $[0, t_{\mathrm{blow}})$,
where $t_{\mathrm{blow}} = ((n - 1) x_0^{n - 1})^{-1}$. -/
noncomputable def determSol (n : ℕ) (x₀ t : ℝ) : ℝ :=
  x₀ / (1 - (n - 1 : ℝ) * x₀ ^ (n - 1) * t) ^ ((1 : ℝ) / (n - 1 : ℝ))

/-- At $t = 0$, `determSol n x₀ 0` equals the initial position `x₀`. -/
@[simp]
theorem determSol_zero (n : ℕ) (x₀ : ℝ) : determSol n x₀ 0 = x₀ := by
  simp [determSol]

/-- The deterministic trajectory `determSol n x₀` satisfies $\dot{x}(t) = x(t)^n$ for every
$n \ge 2$, $x_0 > 0$, and $t < ((n - 1) x_0^{n - 1})^{-1}$. -/
theorem hasDerivAt_determSol {n : ℕ} (hn : 2 ≤ n) {x₀ t : ℝ} (hx₀ : 0 < x₀)
    (ht : t < ((n - 1 : ℝ) * x₀ ^ (n - 1))⁻¹) :
    HasDerivAt (determSol n x₀) ((determSol n x₀ t) ^ n) t := by
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hden_pos : 0 < (n - 1 : ℝ) * x₀ ^ (n - 1) := mul_pos hn1 (pow_pos hx₀ _)
  have hu : 0 < 1 - (n - 1 : ℝ) * x₀ ^ (n - 1) * t := by
    have hlt := mul_lt_mul_of_pos_left ht hden_pos
    rw [mul_inv_cancel₀ hden_pos.ne'] at hlt
    linarith
  set u : ℝ → ℝ := fun τ ↦ 1 - (n - 1 : ℝ) * x₀ ^ (n - 1) * τ
  set p : ℝ := (1 : ℝ) / (n - 1 : ℝ)
  have hu_deriv : HasDerivAt u (-((n - 1 : ℝ) * x₀ ^ (n - 1))) t := by
    simpa [u] using ((hasDerivAt_id t).const_mul ((n - 1 : ℝ) * x₀ ^ (n - 1))).const_sub 1
  have hpow_deriv : HasDerivAt (fun τ ↦ u τ ^ p)
      (-((n - 1 : ℝ) * x₀ ^ (n - 1)) * p * u t ^ (p - 1)) t :=
    hu_deriv.rpow_const (Or.inl hu.ne')
  have hpow_ne : u t ^ p ≠ 0 := (rpow_pos_of_pos hu p).ne'
  have hdiv : HasDerivAt (fun τ ↦ x₀ * (u τ ^ p)⁻¹)
      (x₀ * (-(-((n - 1 : ℝ) * x₀ ^ (n - 1)) * p * u t ^ (p - 1)) / (u t ^ p) ^ 2)) t :=
    (hpow_deriv.inv hpow_ne).const_mul x₀
  have hfun : determSol n x₀ = fun τ ↦ x₀ * (u τ ^ p)⁻¹ := by
    ext τ
    simp [determSol, u, p, div_eq_mul_inv]
  rw [hfun]
  convert hdiv using 1
  have hn1_ne : (n - 1 : ℝ) ≠ 0 := hn1.ne'
  have hp_mul : p * (n - 1 : ℝ) = 1 := one_div_mul_cancel hn1_ne
  have hexp : p - 1 - 2 * p = -((n : ℝ) * p) := by
    simp only [p]
    field_simp [hn1_ne]
    ring
  have hpow_n : (u t ^ p) ^ n = u t ^ ((n : ℝ) * p) := by
    rw [← rpow_natCast (u t ^ p) n, ← rpow_mul hu.le]
    congr 1
    ring
  have h2p : (u t ^ p) ^ 2 = u t ^ (2 * p) := by
    rw [← rpow_two (u t ^ p), ← rpow_mul hu.le]
    congr 1
    ring
  calc
    (x₀ * (u t ^ p)⁻¹) ^ n = x₀ ^ n / u t ^ ((n : ℝ) * p) := by
        rw [← div_eq_mul_inv, div_pow, hpow_n]
    _ = x₀ ^ n * u t ^ (-((n : ℝ) * p)) := by
        rw [rpow_neg hu.le, div_eq_mul_inv]
    _ = x₀ ^ n * u t ^ (p - 1 - 2 * p) := by rw [hexp]
    _ = x₀ ^ n * (1 * (u t ^ (p - 1) / u t ^ (2 * p))) := by
        rw [one_mul, rpow_sub hu]
    _ = (x₀ * x₀ ^ (n - 1)) * (p * (n - 1 : ℝ)) * (u t ^ (p - 1) / (u t ^ p) ^ 2) := by
        rw [← pow_succ' x₀ (n - 1), Nat.sub_add_cancel (by omega), hp_mul, h2p]
        ring
    _ = x₀ * (-(-((n - 1 : ℝ) * x₀ ^ (n - 1)) * p * u t ^ (p - 1)) / (u t ^ p) ^ 2) := by ring

/-- As $t$ approaches the blowup time $((n - 1) x_0^{n - 1})^{-1}$ from the left,
`determSol n x₀ t` diverges to $+\infty$. -/
theorem tendsto_determSol_atTop {n : ℕ} (hn : 2 ≤ n) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (determSol n x₀) (𝓝[<] ((n - 1 : ℝ) * x₀ ^ (n - 1))⁻¹) atTop := by
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hc : 0 < (n - 1 : ℝ) * x₀ ^ (n - 1) := mul_pos hn1 (pow_pos hx₀ _)
  set t_b : ℝ := ((n - 1 : ℝ) * x₀ ^ (n - 1))⁻¹
  have hu_tend : Tendsto (fun t ↦ 1 - (n - 1 : ℝ) * x₀ ^ (n - 1) * t) (𝓝[<] t_b) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : 1 - (n - 1 : ℝ) * x₀ ^ (n - 1) * t_b = 0 := by
        simp only [t_b]
        rw [mul_inv_cancel₀ hc.ne', sub_self]
      rw [← h0]
      have hcont : ContinuousAt (fun t ↦ 1 - (n - 1 : ℝ) * x₀ ^ (n - 1) * t) t_b :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Iio] at ht
      rw [Set.mem_Ioi]
      have hlt := mul_lt_mul_of_pos_left ht hc
      simp only [t_b] at hlt
      rw [mul_inv_cancel₀ hc.ne'] at hlt
      linarith
  have hp : (0 : ℝ) < (1 : ℝ) / (n - 1 : ℝ) := one_div_pos.mpr hn1
  have hrpow : Tendsto (fun u : ℝ ↦ u ^ ((1 : ℝ) / (n - 1 : ℝ))) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc0 : ContinuousAt (fun u : ℝ ↦ u ^ ((1 : ℝ) / (n - 1 : ℝ))) 0 :=
        continuousAt_id.rpow_const (Or.inr hp.le)
      have ht0 := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [zero_rpow hp.ne'] at ht0
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact rpow_pos_of_pos hu _
  have hinv : Tendsto (fun u : ℝ ↦ x₀ * u⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hx₀ tendsto_inv_nhdsGT_zero
  exact hinv.comp (hrpow.comp hu_tend)

/-- Repulsive power-law potential $U(x, n) = -x^{n + 1} / (n + 1)$. -/
noncomputable def repulsivePotential (n : ℕ) (x : ℝ) : ℝ :=
  -x ^ (n + 1) / (n + 1 : ℝ)

/-- The force $-U'(x, n)$ derived from `repulsivePotential n` equals $x^n$. -/
theorem hasDerivAt_repulsivePotential (n : ℕ) (x : ℝ) :
    HasDerivAt (repulsivePotential n) (-(x ^ n)) x := by
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ (n + 1)) / (n + 1 : ℝ))
      (-(((n + 1 : ℕ) : ℝ) * x ^ n) / (n + 1 : ℝ)) x :=
    ((hasDerivAt_pow (n + 1) x).neg).div_const (n + 1 : ℝ)
  unfold repulsivePotential
  convert h1 using 1
  push_cast
  field_simp [hn1]

/-! ### Dimensionless Gamma-Function Constants -/

/-- Leading-order short-time exponential constant $\alpha_n$ from Krapivsky–Meerson (2025). -/
noncomputable def alphaConst (n : ℕ) : ℝ :=
  (Real.Gamma (3 / 2 - 1 / (2 * (n : ℝ))) * Real.Gamma (1 / (2 * (n : ℝ))) *
    (Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) ^
      (((n : ℝ) + 1) / ((n : ℝ) - 1))) /
    (4 * ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1)))

/-- WKB action constant
$A_n = -\Gamma(1 + \frac{1}{2n}) \Gamma(-\frac{n+1}{2n}) / (\sqrt{\pi}\, 2^{(n-1)/n})$. -/
noncomputable def actionConst (n : ℕ) : ℝ :=
  -(Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (-(((n : ℝ) + 1) / (2 * (n : ℝ))))) /
    (Real.sqrt Real.pi * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))

/-- Multiplicity factor $\mu_n = 1$ for even $n$ (single blowup channel at $+\infty$) and
$\mu_n = 2$ for odd $n$ (symmetric blowup channels at $\pm\infty$). -/
noncomputable def multiplicityConst (n : ℕ) : ℝ :=
  if Even n then 1 else 2

/-- Evaluation formula for `multiplicityConst`. -/
@[simp]
theorem multiplicityConst_apply (n : ℕ) :
    multiplicityConst n = if Even n then 1 else 2 := by
  rfl

/-- For even $n$, `multiplicityConst n = 1`. -/
theorem multiplicityConst_of_even {n : ℕ} (hn : Even n) : multiplicityConst n = 1 := by
  simp [multiplicityConst, hn]

/-- For odd $n$, `multiplicityConst n = 2`. -/
theorem multiplicityConst_of_not_even {n : ℕ} (hn : ¬Even n) : multiplicityConst n = 2 := by
  simp [multiplicityConst, hn]

/-- Positivity of `multiplicityConst n` for all $n$. -/
theorem multiplicityConst_pos (n : ℕ) : 0 < multiplicityConst n := by
  by_cases hn : Even n <;> simp [multiplicityConst, hn]

/-- Pre-exponential constant $\kappa_n$ of the short-time blowup-time distribution. -/
noncomputable def kappaConst (n : ℕ) : ℝ :=
  ((Real.Gamma ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
    (Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) /
    (4 * Real.pi ^ ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) *
      (Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((1 : ℝ) / 2))

/-- Exponential constant $\beta_n$ obtained from steepest-descent inversion of the WKB
generating function. -/
noncomputable def betaConst (n : ℕ) : ℝ :=
  (((n : ℝ) - 1) * ((2 : ℝ) ^ (1 / (n : ℝ) - 1) *
    Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) ^
      ((2 * (n : ℝ)) / ((n : ℝ) - 1))) /
    (Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) + 1))

/-- Positive-argument Gamma-function expression for the WKB action constant $A_n$. -/
theorem actionConst_eq_posGamma {n : ℕ} (hn : 2 ≤ n) :
    actionConst n = (2 * (n : ℝ)) / ((n : ℝ) + 1) *
      ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * Real.Gamma (1 + 1 / (2 * (n : ℝ))) *
        Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) / Real.sqrt Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have harg : -(((n : ℝ) + 1) / (2 * (n : ℝ))) + 1 = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    field_simp [hn_ne]
    ring
  have hne_zero : -(((n : ℝ) + 1) / (2 * (n : ℝ))) ≠ 0 := by
    intro h
    have : (n : ℝ) + 1 = 0 := by
      have := congrArg (fun x ↦ x * (2 * (n : ℝ))) h
      field_simp [hn_ne] at this
      linarith
    exact hn1_ne this
  have hgamma : Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) =
      -(((n : ℝ) + 1) / (2 * (n : ℝ))) * Real.Gamma (-(((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
    rw [← harg, Real.Gamma_add_one hne_zero]
  have hneg_gamma : -Real.Gamma (-(((n : ℝ) + 1) / (2 * (n : ℝ)))) =
      (2 * (n : ℝ)) / ((n : ℝ) + 1) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
    have := congrArg (fun x ↦ x * ((2 * (n : ℝ)) / ((n : ℝ) + 1))) hgamma
    field_simp [hn_ne, hn1_ne] at this ⊢
    linarith
  have hpow2 : ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))⁻¹ = (2 : ℝ) ^ (1 / (n : ℝ) - 1) := by
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    field_simp [hn_ne]
    ring
  simp only [actionConst]
  calc
    -(Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (-(((n : ℝ) + 1) / (2 * (n : ℝ))))) /
        (Real.sqrt Real.pi * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))
      = (Real.Gamma (1 + 1 / (2 * (n : ℝ))) * (-Real.Gamma (-(((n : ℝ) + 1) / (2 * (n : ℝ))))) *
          ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))⁻¹) / Real.sqrt Real.pi := by
        rw [div_eq_mul_inv, mul_inv]
        ring
    _ = (2 * (n : ℝ)) / ((n : ℝ) + 1) *
          ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * Real.Gamma (1 + 1 / (2 * (n : ℝ))) *
            Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) / Real.sqrt Real.pi := by
        rw [hneg_gamma, hpow2]
        ring

/-- For every integer $n \ge 2$, the WKB action constant $A_n$ is strictly positive. -/
theorem actionConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < actionConst n := by
  rw [actionConst_eq_posGamma hn]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : 0 < 1 + 1 / (2 * (n : ℝ)) := by positivity
  have h2 : 0 < ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    apply div_pos <;> linarith
  have hg1 : 0 < Real.Gamma (1 + 1 / (2 * (n : ℝ))) := Real.Gamma_pos_of_pos h1
  have hg2 : 0 < Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) := Real.Gamma_pos_of_pos h2
  have hp2 : 0 < (2 : ℝ) ^ (1 / (n : ℝ) - 1) := Real.rpow_pos_of_pos (by positivity) _
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- For every integer $n \ge 2$, the pre-exponential constant $\kappa_n$ is strictly positive. -/
theorem kappaConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < kappaConst n := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have ha : 0 < (2 * (n : ℝ) + 1) / (2 * (n : ℝ)) := by positivity
  have hb : 0 < ((n : ℝ) - 1) / (2 * (n : ℝ)) := div_pos (by linarith) (by linarith)
  have hc : 0 < (3 * (n : ℝ) - 1) / (2 * (n : ℝ)) := div_pos (by linarith) (by linarith)
  have hga : 0 < (Real.Gamma ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos ha) _
  have hgb : 0 < (Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) ^
      ((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hb) _
  have hgc : 0 < (Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hc) _
  have hpi : 0 < Real.pi ^ ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  simp only [kappaConst]
  positivity

/-- Exact Gamma-function identity $\beta_n = \alpha_n$ for every integer $n \ge 2$. -/
theorem betaConst_eq_alphaConst {n : ℕ} (hn : 2 ≤ n) : betaConst n = alphaConst n := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n_ne : 2 * (n : ℝ) ≠ 0 := by linarith
  have h1 : 3 / 2 - 1 / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) + 1 := by
    field_simp [hn_ne]
    ring
  have h2 : 1 + 1 / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) + 1 := add_comm _ _
  have hinv_ne : 1 / (2 * (n : ℝ)) ≠ 0 := one_div_ne_zero h2n_ne
  have hsub_ne : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≠ 0 := div_ne_zero hnm1_ne h2n_ne
  have hg1 : Real.Gamma (3 / 2 - 1 / (2 * (n : ℝ))) =
      ((n : ℝ) - 1) / (2 * (n : ℝ)) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
    rw [h1, Real.Gamma_add_one hsub_ne]
  have hg2 : Real.Gamma (1 + 1 / (2 * (n : ℝ))) =
      1 / (2 * (n : ℝ)) * Real.Gamma (1 / (2 * (n : ℝ))) := by
    rw [h2, Real.Gamma_add_one hinv_ne]
  have hg2' :
      Real.Gamma (1 / (2 * (n : ℝ))) = 2 * (n : ℝ) * Real.Gamma (1 + 1 / (2 * (n : ℝ))) := by
    have := congrArg (fun x ↦ 2 * (n : ℝ) * x) hg2
    field_simp [hn_ne] at this ⊢
    linarith
  set G : ℝ := Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))
  have hG_pos : 0 < G := by
    apply mul_pos
    · exact Real.Gamma_pos_of_pos (by positivity)
    · exact Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith))
  have hG_prod : Real.Gamma (3 / 2 - 1 / (2 * (n : ℝ))) * Real.Gamma (1 / (2 * (n : ℝ))) =
      ((n : ℝ) - 1) * G := by
    rw [hg1, hg2']
    simp only [G]
    field_simp [hn_ne]
  have hexp_sum : 1 + ((n : ℝ) + 1) / ((n : ℝ) - 1) = (2 * (n : ℝ)) / ((n : ℝ) - 1) := by
    field_simp [hnm1_ne]
    ring
  have hG_rpow : G * G ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) = G ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) := by
    have h1G : G = G ^ (1 : ℝ) := (Real.rpow_one G).symm
    calc
      G * G ^ (((n : ℝ) + 1) / ((n : ℝ) - 1))
        = G ^ (1 : ℝ) * G ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) := by nth_rw 1 [h1G]
      _ = G ^ (1 + ((n : ℝ) + 1) / ((n : ℝ) - 1)) := (Real.rpow_add hG_pos _ _).symm
      _ = G ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) := by rw [hexp_sum]
  have h2_rpow : ((2 : ℝ) ^ (1 / (n : ℝ) - 1)) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) = (1 : ℝ) / 4 := by
    rw [← Real.rpow_mul (by positivity)]
    have hexp2 : (1 / (n : ℝ) - 1) * ((2 * (n : ℝ)) / ((n : ℝ) - 1)) = (-2 : ℝ) := by
      field_simp [hn_ne, hnm1_ne]
      ring
    rw [hexp2, Real.rpow_neg (by positivity), Real.rpow_two]
    norm_num
  have hmul_rpow : ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * G) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) =
      (1 / 4 : ℝ) * G ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hG_pos.le, h2_rpow]
  simp only [betaConst, alphaConst]
  rw [mul_assoc ((2 : ℝ) ^ (1 / (n : ℝ) - 1))]
  change (((n : ℝ) - 1) * ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * G) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1))) /
      (Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) + 1)) =
    (Real.Gamma (3 / 2 - 1 / (2 * (n : ℝ))) * Real.Gamma (1 / (2 * (n : ℝ))) *
      G ^ (((n : ℝ) + 1) / ((n : ℝ) - 1))) /
      (4 * ((n : ℝ) + 1) * Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1)))
  rw [hmul_rpow, hG_prod, mul_assoc ((n : ℝ) - 1) G, hG_rpow]
  have hpi_ne : Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hpi_ne, hnp1_ne]

/-- Positivity of $\beta_n$ (and hence $\alpha_n$) for every integer $n \ge 2$. -/
theorem betaConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < betaConst n := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hG : 0 < Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) :=
    mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith)))
  have hbase : 0 < (2 : ℝ) ^ (1 / (n : ℝ) - 1) *
      Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
    rw [mul_assoc]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hG
  have hnum : 0 < ((n : ℝ) - 1) * ((2 : ℝ) ^ (1 / (n : ℝ) - 1) *
      Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) ^
      ((2 * (n : ℝ)) / ((n : ℝ) - 1)) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hbase _)
  have hden : 0 < Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) + 1) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (by linarith)
  exact div_pos hnum hden

/-- Positivity of $\alpha_n$ for every integer $n \ge 2$. -/
theorem alphaConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < alphaConst n := by
  rw [← betaConst_eq_alphaConst hn]
  exact betaConst_pos hn

/-- Exact evaluation of the WKB action constant at $n = 3$ (quartic potential):
$A_3 = \frac{\Gamma(1/6)\Gamma(1/3)}{2^{8/3}\sqrt{\pi}}$. -/
theorem actionConst_three :
    actionConst 3 = Real.Gamma (1 / 6) * Real.Gamma (1 / 3) /
      ((2 : ℝ) ^ ((8 : ℝ) / 3) * Real.sqrt Real.pi) := by
  rw [actionConst_eq_posGamma (by norm_num)]
  have harg1 : 1 + 1 / (2 * ((3 : ℕ) : ℝ)) = (1 / 6 : ℝ) + 1 := by norm_num
  have harg2 : (((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ)) = (1 / 3 : ℝ) := by norm_num
  have harg3 : 1 / ((3 : ℕ) : ℝ) - 1 = (-((2 : ℝ) / 3)) := by norm_num
  have hg1 : Real.Gamma (1 + 1 / (2 * ((3 : ℕ) : ℝ))) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
    rw [harg1, Real.Gamma_add_one (by norm_num)]
  rw [hg1, harg2, harg3]
  have hpow : (2 : ℝ) ^ ((8 : ℝ) / 3) = 4 * ((2 : ℝ) ^ (-((2 : ℝ) / 3)))⁻¹ := by
    rw [← Real.rpow_neg (by positivity), neg_neg]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add (by positivity)]
    congr 1
    norm_num
  rw [hpow]
  have hne2 : (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  field_simp [hne2, hpi]
  ring

/-! ### Saddle-Point Algebraic Identities -/

/-- Saddle-point exponent identity: with $p = (n + 1)/(2n)$,
$(1 - p) p^{p / (1 - p)} A_n^{1 / (1 - p)} = \beta_n$. -/
theorem saddle_value_eq_beta {n : ℕ} (hn : 2 ≤ n) :
    let p : ℝ := ((n : ℝ) + 1) / (2 * (n : ℝ))
    (1 - p) * p ^ (p / (1 - p)) * (actionConst n) ^ (1 / (1 - p)) = betaConst n := by
  intro p
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  have h1mp : 1 - p = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    simp only [p]; field_simp [hn_ne]; ring
  have hp_div : p / (1 - p) = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    rw [h1mp]; simp only [p]; field_simp [hn_ne, hnm1_ne]
  have hinv_1mp : 1 / (1 - p) = (2 * (n : ℝ)) / ((n : ℝ) - 1) := by
    rw [h1mp]; field_simp [hn_ne, hnm1_ne]
  set B : ℝ := (2 : ℝ) ^ (1 / (n : ℝ) - 1) *
    Real.Gamma (1 + 1 / (2 * (n : ℝ))) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))
  have hB_pos : 0 < B := by
    simp only [B, mul_assoc]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (mul_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith))))
  have hA : actionConst n = p⁻¹ * (B / Real.sqrt Real.pi) := by
    rw [actionConst_eq_posGamma hn]
    simp only [p, B]
    field_simp [hn_ne, hnp1_ne]
  have hp_pos : 0 < p := by simp only [p]; positivity
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [hA, hinv_1mp, Real.mul_rpow (inv_nonneg.mpr hp_pos.le) (div_nonneg hB_pos.le hpi_pos.le),
    Real.div_rpow hB_pos.le hpi_pos.le, Real.inv_rpow hp_pos.le, hp_div]
  have hp_cancel : p ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
      (p ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)))⁻¹ = p⁻¹ := by
    rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos, ← Real.rpow_neg_one p]
    congr 1
    field_simp [hnm1_ne]
    ring
  have hpi_pow : (Real.sqrt Real.pi) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) =
      Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    field_simp [hnm1_ne]
  calc
    (1 - p) * p ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
        ((p ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)))⁻¹ *
          (B ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) /
            (Real.sqrt Real.pi) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1))))
      = (1 - p) * (p ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
          (p ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)))⁻¹) *
          (B ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) / Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1))) := by
        rw [hpi_pow]; ring
    _ = (1 - p) * p⁻¹ *
          (B ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1)) / Real.pi ^ ((n : ℝ) / ((n : ℝ) - 1))) := by
        rw [hp_cancel]
    _ = betaConst n := by
        rw [h1mp]
        simp only [p, betaConst, B]
        field_simp [hn_ne, hnm1_ne, hnp1_ne]

/-- Saddle-point Gaussian prefactor identity: with $p = (n + 1)/(2n)$,
$(p A_n)^{1 / (2(1 - p))} / (2 \sqrt{\pi (1 - p)}) = \kappa_n$. -/
theorem saddle_prefactor_eq_kappa {n : ℕ} (hn : 2 ≤ n) :
    let p : ℝ := ((n : ℝ) + 1) / (2 * (n : ℝ))
    (p * actionConst n) ^ (1 / (2 * (1 - p))) / (2 * Real.sqrt (Real.pi * (1 - p))) =
      kappaConst n := by
  intro p
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  have h1mp : 1 - p = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    simp only [p]; field_simp [hn_ne]; ring
  have hexp : 1 / (2 * (1 - p)) = (n : ℝ) / ((n : ℝ) - 1) := by
    rw [h1mp]; field_simp [hn_ne, hnm1_ne]
  have hgamma_shift1 : Real.Gamma (1 + 1 / (2 * (n : ℝ))) =
      Real.Gamma ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) := by
    congr 1; field_simp [hn_ne]
  have hgamma_shift2 : Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ))) =
      (1 - p) * Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
    have harg : (3 * (n : ℝ) - 1) / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) + 1 := by
      field_simp [hn_ne]; ring
    have hsub_ne : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≠ 0 := div_ne_zero hnm1_ne (by linarith)
    rw [harg, Real.Gamma_add_one hsub_ne, h1mp]
  set G₁ : ℝ := Real.Gamma ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))
  set G₂ : ℝ := Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))
  have hG₁_pos : 0 < G₁ := Real.Gamma_pos_of_pos (by positivity)
  have hG₂_pos : 0 < G₂ := Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith))
  have hpA : p * actionConst n =
      ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * (G₁ * G₂)) / Real.sqrt Real.pi := by
    rw [actionConst_eq_posGamma hn, hgamma_shift1]
    simp only [p, G₁, G₂]
    field_simp [hn_ne, hnp1_ne]
  have h2pow : ((2 : ℝ) ^ (1 / (n : ℝ) - 1)) ^ ((n : ℝ) / ((n : ℝ) - 1)) = (1 : ℝ) / 2 := by
    rw [← Real.rpow_mul (by positivity)]
    have hexp2 : (1 / (n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - 1)) = (-1 : ℝ) := by
      field_simp [hn_ne, hnm1_ne]; ring
    rw [hexp2, Real.rpow_neg_one]
    norm_num
  have hnum_rpow : (p * actionConst n) ^ ((n : ℝ) / ((n : ℝ) - 1)) =
      ((1 / 2 : ℝ) * (G₁ ^ ((n : ℝ) / ((n : ℝ) - 1)) * G₂ ^ ((n : ℝ) / ((n : ℝ) - 1)))) /
        Real.pi ^ ((n : ℝ) / (2 * ((n : ℝ) - 1))) := by
    have hexp_pi : (1 : ℝ) / 2 * ((n : ℝ) / ((n : ℝ) - 1)) =
        (n : ℝ) / (2 * ((n : ℝ) - 1)) := by field_simp [hnm1_ne]
    rw [hpA, Real.div_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (mul_pos hG₁_pos hG₂_pos).le) (Real.sqrt_pos.mpr Real.pi_pos).le,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (mul_pos hG₁_pos hG₂_pos).le,
      Real.mul_rpow hG₁_pos.le hG₂_pos.le, h2pow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le, hexp_pi]
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; exact div_pos (by linarith) (by linarith)
  have hden_sqrt : Real.sqrt (Real.pi * (1 - p)) =
      Real.pi ^ ((1 : ℝ) / 2) *
        ((Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((1 : ℝ) / 2) /
          G₂ ^ ((1 : ℝ) / 2)) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      hgamma_shift2, Real.mul_rpow h1mp_pos.le hG₂_pos.le]
    field_simp [(Real.rpow_pos_of_pos hG₂_pos _).ne']
  rw [hexp, hnum_rpow, hden_sqrt]
  have hpi_comb : Real.pi ^ ((n : ℝ) / (2 * ((n : ℝ) - 1))) * Real.pi ^ ((1 : ℝ) / 2) =
      Real.pi ^ ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    field_simp [hnm1_ne]
    ring
  have hG₂_comb : G₂ ^ ((n : ℝ) / ((n : ℝ) - 1)) * G₂ ^ ((1 : ℝ) / 2) =
      G₂ ^ ((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) := by
    rw [← Real.rpow_add hG₂_pos]
    congr 1
    field_simp [hnm1_ne]
    ring
  simp only [kappaConst, G₁, G₂] at hpi_comb hG₂_comb ⊢
  have hG₃_ne : (Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith))) _).ne'
  have hG₂_half_ne : G₂ ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hG₂_pos _).ne'
  have hpi_ne : Real.pi ^ ((n : ℝ) / (2 * ((n : ℝ) - 1))) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi_half_ne : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  calc
    ((1 / 2 : ℝ) * (G₁ ^ ((n : ℝ) / ((n : ℝ) - 1)) * G₂ ^ ((n : ℝ) / ((n : ℝ) - 1)))) /
        Real.pi ^ ((n : ℝ) / (2 * ((n : ℝ) - 1))) /
        (2 * (Real.pi ^ ((1 : ℝ) / 2) *
          ((Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((1 : ℝ) / 2) /
            G₂ ^ ((1 : ℝ) / 2))))
      = (G₁ ^ ((n : ℝ) / ((n : ℝ) - 1)) * (G₂ ^ ((n : ℝ) / ((n : ℝ) - 1)) * G₂ ^ ((1 : ℝ) / 2))) /
          (4 * (Real.pi ^ ((n : ℝ) / (2 * ((n : ℝ) - 1))) * Real.pi ^ ((1 : ℝ) / 2)) *
            (Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((1 : ℝ) / 2)) := by
        field_simp [hG₃_ne, hG₂_half_ne, hpi_ne, hpi_half_ne]
        ring
    _ = (G₁ ^ ((n : ℝ) / ((n : ℝ) - 1)) * G₂ ^ ((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) /
          (4 * Real.pi ^ ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) *
            (Real.Gamma ((3 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ ((1 : ℝ) / 2)) := by
        rw [hG₂_comb, hpi_comb]

end Papers.arxiv_2509_01252
