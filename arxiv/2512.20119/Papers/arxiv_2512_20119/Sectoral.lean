module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Smain Amari,
   "Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics",
   arXiv:2512.20119 (v1), https://arxiv.org/abs/2512.20119. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2512_20119.AngularMomentum

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Sectoral Family as Highest-Weight Solutions

Formalization of Section 3 of Mustafa Bakr and Smain Amari,
*Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics*
(`arXiv:2512.20119v1`).

## Main Definitions and Results

- Sectoral angular modes `sectoralMode m θ φ = (sin θ)^m e^{i m φ}` and lowest-weight
  counterparts `sectoralModeNeg m θ φ = (sin θ)^m e^{-i m φ}` for real weight `m`.
- First-order ODE characterization `angularLPlus_separableMode_eq_zero_iff` and
  `firstOrder_highestWeight_ode_iff` showing that on `(0, π)`, the highest-weight condition
  $L_+(f(\theta) e^{i m \phi}) = 0$ is equivalent to $f'(\theta) = m \cot\theta \, f(\theta)$
  and has general solution $f(\theta) = C (\sin\theta)^m$, together with the lowest-weight
  analogue `firstOrder_lowestWeight_ode_iff`.
- Continuous Sectoral Family (`theorem_continuous_sectoral_family`): for every real $m > 0$,
  $\psi_m(\theta, \phi) = (\sin\theta)^m e^{i m \phi}$ satisfies $L_+ \psi_m = 0$,
  $L_z \psi_m = m \psi_m$, $\mathrm{L}^2 \psi_m = m(m+1)\psi_m$, and is continuous on $[0, \pi]$
  with polar asymptotics $(\sin\theta)^m \sim \theta^m$ as $\theta \to 0^+$ and
  $(\sin\theta)^m \sim (\pi - \theta)^m$ as $\theta \to \pi^-$.
- Bridge `sphericalHarmonicMode_highest_eq_const_mul_sectoralMode` identifying the integer
  highest-weight spherical harmonics $Y_\ell^\ell$ as nonzero scalar multiples of
  `sectoralMode (ℓ : ℝ)`.
- Azimuthal single-valuedness (`exp_I_mul_periodic_two_pi_iff`, `sectoralMode_periodic_two_pi_iff`):
  $2\pi$-periodicity holds if and only if $m \in \mathbb{Z}$.
- Boundary limit as $m \to 0^+$ (`tendsto_sin_rpow_m_zero`, `tendsto_sectoralMode_m_zero`,
  `tendsto_casimir_eigenvalue_m_zero`, and trivial annihilation of the constant mode `1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_20119

open scoped Real Topology

/-! ### Private Calculus and Polynomial Helpers -/

private lemma hasDerivAt_sin_rpow (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s ^ m)
      (m * (Real.cos θ / Real.sin θ) * Real.sin θ ^ m) θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ m)
      (m * Real.sin θ ^ (m - 1) * Real.cos θ) θ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sin θ).rpow_const (Or.inl hsin_ne)
  refine h1.congr_deriv ?_
  have hrpow : Real.sin θ ^ (m - 1) = Real.sin θ ^ m / Real.sin θ := by
    rw [Real.rpow_sub hsin_pos, Real.rpow_one]
  rw [hrpow]
  field_simp

private lemma hasDerivAt_sin_rpow_complex (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun s : ℝ ↦ ((Real.sin s ^ m : ℝ) : ℂ))
      ((m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * ((Real.sin θ ^ m : ℝ) : ℂ)) θ := by
  simpa [Complex.ofReal_mul] using (hasDerivAt_sin_rpow m hθ).ofReal_comp

private lemma differentiableAt_sin_rpow_complex (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    DifferentiableAt ℝ (fun s : ℝ ↦ ((Real.sin s ^ m : ℝ) : ℂ)) θ :=
  (hasDerivAt_sin_rpow_complex m hθ).differentiableAt

private lemma deriv_sin_rpow_complex (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (fun s : ℝ ↦ ((Real.sin s ^ m : ℝ) : ℂ)) θ =
      (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * ((Real.sin θ ^ m : ℝ) : ℂ) :=
  (hasDerivAt_sin_rpow_complex m hθ).deriv

private lemma differentiableAt_deriv_sin_rpow_complex (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    DifferentiableAt ℝ (deriv (fun s : ℝ ↦ ((Real.sin s ^ m : ℝ) : ℂ))) θ := by
  have heq : deriv (fun s : ℝ ↦ ((Real.sin s ^ m : ℝ) : ℂ)) =ᶠ[𝓝 θ]
      (fun s : ℝ ↦ (m : ℂ) * ((Real.cos s / Real.sin s : ℝ) : ℂ) *
        ((Real.sin s ^ m : ℝ) : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    exact deriv_sin_rpow_complex m hs
  refine heq.differentiableAt_iff.mpr ?_
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hcot_real : DifferentiableAt ℝ (fun s : ℝ ↦ Real.cos s / Real.sin s) θ :=
    (Real.differentiableAt_cos).div (Real.differentiableAt_sin) hsin_ne
  have hcot : DifferentiableAt ℝ (fun s : ℝ ↦ ((Real.cos s / Real.sin s : ℝ) : ℂ)) θ :=
    Complex.ofRealCLM.differentiableAt.comp θ hcot_real
  exact (hcot.const_mul (m : ℂ)).mul (differentiableAt_sin_rpow_complex m hθ)

private lemma iterate_derivative_eval_zero_of_natDegree (p : Polynomial ℝ) (n : ℕ)
    (hdeg : p.natDegree = n) :
    ((Polynomial.derivative^[n]) p).eval 0 = (n.factorial : ℝ) * p.leadingCoeff := by
  have hcoeff : ((Polynomial.derivative^[n]) p).coeff 0 = (n.factorial : ℝ) * p.coeff n := by
    rw [Polynomial.coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff, ← hdeg, Polynomial.coeff_natDegree]

private lemma tendsto_sin_div_self_zero_right :
    Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using h

/-! ### Section 1: Sectoral Modes and Basic API -/

/-- Highest-weight sectoral angular mode $\psi_m(\theta, \phi) = (\sin\theta)^m e^{i m \phi}$
for real weight $m$. -/
def sectoralMode (m θ φ : ℝ) : ℂ :=
  ((Real.sin θ ^ m : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Lowest-weight sectoral angular mode $\psi_{-m}(\theta, \phi) = (\sin\theta)^m e^{-i m \phi}$
for real weight $m$. -/
def sectoralModeNeg (m θ φ : ℝ) : ℂ :=
  ((Real.sin θ ^ m : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))

/-- Definitional unfolding of `sectoralMode`. -/
theorem sectoralMode_def (m θ φ : ℝ) :
    sectoralMode m θ φ =
      ((Real.sin θ ^ m : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by rfl

/-- Definitional unfolding of `sectoralModeNeg`. -/
theorem sectoralModeNeg_def (m θ φ : ℝ) :
    sectoralModeNeg m θ φ =
      ((Real.sin θ ^ m : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) := by rfl

/-- `sectoralMode m` is a separable mode of weight `m` with polar profile `(sin θ)^m`. -/
theorem sectoralMode_eq_separableMode (m : ℝ) :
    sectoralMode m = separableMode (fun θ ↦ ((Real.sin θ ^ m : ℝ) : ℂ)) m := by
  ext θ φ
  rw [sectoralMode_def, separableMode_def]

/-- `sectoralModeNeg m` is a separable mode of weight `-m` with polar profile `(sin θ)^m`. -/
theorem sectoralModeNeg_eq_separableMode (m : ℝ) :
    sectoralModeNeg m = separableMode (fun θ ↦ ((Real.sin θ ^ m : ℝ) : ℂ)) (-m) := by
  ext θ φ
  rw [sectoralModeNeg_def, separableMode_def]
  simp only [Complex.ofReal_neg]
  ring_nf

@[simp]
theorem sectoralMode_zero_m (θ φ : ℝ) : sectoralMode 0 θ φ = 1 := by
  simp [sectoralMode_def]

@[simp]
theorem sectoralModeNeg_zero_m (θ φ : ℝ) : sectoralModeNeg 0 θ φ = 1 := by
  simp [sectoralModeNeg_def]

/-- Nonvanishing of `sectoralMode m` on the open polar interval `(0, π)`. -/
@[simp]
theorem sectoralMode_ne_zero (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    sectoralMode m θ φ ≠ 0 := by
  rw [sectoralMode_def]
  have hsin : 0 < Real.sin θ ^ m := Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) m
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hsin)) (Complex.exp_ne_zero _)

/-- Nonvanishing of `sectoralModeNeg m` on the open polar interval `(0, π)`. -/
@[simp]
theorem sectoralModeNeg_ne_zero (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    sectoralModeNeg m θ φ ≠ 0 := by
  rw [sectoralModeNeg_def]
  have hsin : 0 < Real.sin θ ^ m := Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) m
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hsin)) (Complex.exp_ne_zero _)

/-! ### Section 2: First-Order Highest-Weight and Lowest-Weight ODE Equivalence -/

/-- A separable mode $f(\theta) e^{i m \phi}$ is annihilated by $L_+$ at $(\theta, \phi)$ if and
only if $f'(\theta) = m \cot\theta \, f(\theta)$. -/
theorem angularLPlus_separableMode_eq_zero_iff (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLPlus (separableMode f m) θ φ = 0 ↔
      deriv f θ = (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * f θ := by
  rw [angularLPlus_separableMode, mul_eq_zero]
  simp only [Complex.exp_ne_zero, false_or, sub_eq_zero]

/-- On $(0, \pi)$, a differentiable polar profile $f$ satisfies the first-order highest-weight ODE
$f'(\theta) = m \cot\theta \, f(\theta)$ if and only if $f(\theta) = C (\sin\theta)^m$ for some
constant $C \in \mathbb{C}$. -/
theorem firstOrder_highestWeight_ode_iff (m : ℝ) {f : ℝ → ℂ}
    (hf : DifferentiableOn ℝ f (Set.Ioo 0 π)) :
    (∀ θ ∈ Set.Ioo 0 π, deriv f θ = (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * f θ) ↔
      ∃ C : ℂ, ∀ θ ∈ Set.Ioo 0 π, f θ = C * ((Real.sin θ ^ m : ℝ) : ℂ) := by
  constructor
  · intro hode
    let g : ℝ → ℂ := fun θ ↦ ((Real.sin θ ^ (-m) : ℝ) : ℂ) * f θ
    have hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 π) := by
      intro θ hθ
      exact ((differentiableAt_sin_rpow_complex (-m) hθ).mul
        (hf.differentiableAt (isOpen_Ioo.mem_nhds hθ))).differentiableWithinAt
    have hg_deriv : Set.EqOn (deriv g) 0 (Set.Ioo 0 π) := by
      intro θ hθ
      have h1 := hasDerivAt_sin_rpow_complex (-m) hθ
      have h2 := (hf.differentiableAt (isOpen_Ioo.mem_nhds hθ)).hasDerivAt
      have hg' : HasDerivAt g
          (((((-m : ℝ) : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
              ((Real.sin θ ^ (-m) : ℝ) : ℂ)) * f θ) +
            ((Real.sin θ ^ (-m) : ℝ) : ℂ) * deriv f θ) θ :=
        h1.mul h2
      rw [hg'.deriv, hode θ hθ]
      simp only [Complex.ofReal_neg, Pi.zero_apply]
      ring
    have hconst : ∀ θ ∈ Set.Ioo 0 π, g θ = g (π / 2) := by
      intro θ hθ
      have hpi2 : π / 2 ∈ Set.Ioo 0 π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv hθ hpi2
    refine ⟨g (π / 2), fun θ hθ ↦ ?_⟩
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hprod : ((Real.sin θ ^ m : ℝ) : ℂ) * ((Real.sin θ ^ (-m) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hsin_pos, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    have hθ_eq := hconst θ hθ
    calc
      f θ = (((Real.sin θ ^ m : ℝ) : ℂ) * ((Real.sin θ ^ (-m) : ℝ) : ℂ)) * f θ := by
        rw [hprod, one_mul]
      _ = ((Real.sin θ ^ m : ℝ) : ℂ) * g θ := by
        simp only [g, mul_assoc]
      _ = ((Real.sin θ ^ m : ℝ) : ℂ) * g (π / 2) := by rw [hθ_eq]
      _ = g (π / 2) * ((Real.sin θ ^ m : ℝ) : ℂ) := mul_comm _ _
  · rintro ⟨C, hC⟩ θ hθ
    have heq : f =ᶠ[𝓝 θ] (fun s ↦ C * ((Real.sin s ^ m : ℝ) : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
      exact hC s hs
    rw [heq.deriv_eq, hC θ hθ]
    have hd := (hasDerivAt_sin_rpow_complex m hθ).const_mul C
    rw [hd.deriv]
    ring

/-- Lowest-weight analogue: a separable mode $f(\theta) e^{-i m \phi}$ is annihilated by $L_-$ at
$(\theta, \phi)$ if and only if $f'(\theta) = m \cot\theta \, f(\theta)$. -/
theorem firstOrder_lowestWeight_ode_iff (f : ℝ → ℂ) (m θ φ : ℝ) :
    angularLMinus (separableMode f (-m)) θ φ = 0 ↔
      deriv f θ = (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * f θ := by
  rw [angularLMinus_separableMode, mul_eq_zero]
  simp only [Complex.exp_ne_zero, false_or, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- On $(0, \pi)$, a differentiable polar profile $f$ satisfies the lowest-weight annihilation
condition $L_-(f(\theta) e^{-i m \phi}) = 0$ if and only if $f(\theta) = C (\sin\theta)^m$ for
some constant $C \in \mathbb{C}$. -/
theorem firstOrder_lowestWeight_ode_solution_iff (m : ℝ) {f : ℝ → ℂ}
    (hf : DifferentiableOn ℝ f (Set.Ioo 0 π)) :
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, angularLMinus (separableMode f (-m)) θ φ = 0) ↔
      ∃ C : ℂ, ∀ θ ∈ Set.Ioo 0 π, f θ = C * ((Real.sin θ ^ m : ℝ) : ℂ) := by
  rw [← firstOrder_highestWeight_ode_iff m hf]
  constructor
  · intro h θ hθ
    exact (firstOrder_lowestWeight_ode_iff f m θ 0).mp (h θ hθ 0)
  · intro h θ hθ φ
    exact (firstOrder_lowestWeight_ode_iff f m θ φ).mpr (h θ hθ)

/-! ### Section 3: Continuous Sectoral Family and Polar Regularity -/

/-- Highest-weight annihilation $L_+ \psi_m = 0$ on $(0, \pi)$ for any real $m$. -/
theorem angularLPlus_sectoralMode (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLPlus (sectoralMode m) θ φ = 0 := by
  rw [sectoralMode_eq_separableMode, angularLPlus_separableMode_eq_zero_iff]
  exact deriv_sin_rpow_complex m hθ

/-- Azimuthal eigenvalue relation $L_z \psi_m = m \psi_m$ for any real $m$. -/
theorem angularLz_sectoralMode (m θ φ : ℝ) :
    angularLz (sectoralMode m) θ φ = (m : ℂ) * sectoralMode m θ φ := by
  rw [sectoralMode_eq_separableMode, angularLz_separableMode]

/-- Casimir eigenvalue relation $\mathrm{L}^2 \psi_m = m(m+1)\psi_m$ on $(0, \pi)$ for any real
$m$, proved via the algebraic factorization $\mathrm{L}^2 = L_- L_+ + L_z^2 + L_z$. -/
theorem angularCasimir_sectoralMode (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularCasimir (sectoralMode m) θ φ = ((m * (m + 1) : ℝ) : ℂ) * sectoralMode m θ φ := by
  have hf := differentiableAt_sin_rpow_complex m hθ
  have hf' := differentiableAt_deriv_sin_rpow_complex m hθ
  have hfac := angularCasimir_eq_lMinus_lPlus_separableMode (m := m) (φ := φ) hf hf' hθ
  rw [← sectoralMode_eq_separableMode] at hfac
  have hlp_zero : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ, angularLPlus (sectoralMode m) s t = 0 :=
    fun s hs t ↦ angularLPlus_sectoralMode m hs t
  have hlm_zero : angularLMinus (angularLPlus (sectoralMode m)) θ φ = 0 := by
    rw [angularLMinus_congr_polar hθ hlp_zero, angularLMinus_zero]
  have hLz : angularLz (sectoralMode m) = fun s t ↦ (m : ℂ) * sectoralMode m s t := by
    ext s t
    exact angularLz_sectoralMode m s t
  rw [hfac, hlm_zero, hLz, angularLz_const_mul, angularLz_sectoralMode]
  push_cast
  ring

/-- Continuity of $\theta \mapsto (\sin\theta)^m$ on $[0, \pi]$ for $m > 0$. -/
theorem continuousOn_sin_rpow {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun θ : ℝ ↦ Real.sin θ ^ m) (Set.Icc 0 π) :=
  (Real.continuous_sin.rpow_const fun _ ↦ Or.inr hm.le).continuousOn

/-- Polar vanishing $(\sin\theta)^m \to 0$ as $\theta \to 0^+$ for $m > 0$. -/
theorem tendsto_sin_rpow_zero {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun θ : ℝ ↦ Real.sin θ ^ m) :=
    Real.continuous_sin.rpow_const fun _ ↦ Or.inr hm.le
  simpa [Real.sin_zero, Real.zero_rpow hm.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Polar vanishing $(\sin\theta)^m \to 0$ as $\theta \to \pi^-$ for $m > 0$. -/
theorem tendsto_sin_rpow_pi {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m) (𝓝[<] π) (𝓝 0) := by
  have hcont : Continuous (fun θ : ℝ ↦ Real.sin θ ^ m) :=
    Real.continuous_sin.rpow_const fun _ ↦ Or.inr hm.le
  simpa [Real.sin_pi, Real.zero_rpow hm.ne'] using (hcont.tendsto π).mono_left nhdsWithin_le_nhds

/-- Exact north-pole asymptotic $(\sin\theta)^m / \theta^m \to 1$ as $\theta \to 0^+$ for
$m > 0$. -/
theorem tendsto_sin_rpow_div_rpow_zero {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m / θ ^ m) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ m) := Real.continuous_rpow_const hm.le
  have hlim : Filter.Tendsto (fun θ : ℝ ↦ (Real.sin θ / θ) ^ m) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (hcont.tendsto 1).comp tendsto_sin_div_self_zero_right
  refine hlim.congr' ?_
  have hmem : Set.Ioo 0 π ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT Real.pi_pos
  filter_upwards [hmem] with θ hθ
  exact Real.div_rpow (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) (le_of_lt hθ.1) m

/-- Exact south-pole asymptotic $(\sin\theta)^m / (\pi - \theta)^m \to 1$ as $\theta \to \pi^-$
for $m > 0$. -/
theorem tendsto_sin_rpow_div_pi_sub_rpow_pi {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m / (π - θ) ^ m) (𝓝[<] π) (𝓝 1) := by
  have hmap : Filter.Tendsto (fun θ : ℝ ↦ π - θ) (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun θ : ℝ ↦ π - θ) := continuous_const.sub continuous_id
      simpa using (hcont.tendsto π).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact sub_pos.mpr hθ
  have hcomp := (tendsto_sin_rpow_div_rpow_zero hm).comp hmap
  refine hcomp.congr fun θ ↦ ?_
  simp only [Function.comp_apply, Real.sin_pi_sub]

/-- Continuous Sectoral Family: for every real $m > 0$, $\psi_m(\theta, \phi) =
(\sin\theta)^m e^{i m \phi}$ satisfies $L_+ \psi_m = 0$, $L_z \psi_m = m \psi_m$,
$\mathrm{L}^2 \psi_m = m(m+1)\psi_m$, and is continuous on $[0, \pi]$ with polar vanishing
$(\sin\theta)^m \to 0$ as $\theta \to 0^+$ and $\theta \to \pi^-$. -/
theorem theorem_continuous_sectoral_family {m : ℝ} (hm : 0 < m) :
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, angularLPlus (sectoralMode m) θ φ = 0) ∧
    (∀ θ φ : ℝ, angularLz (sectoralMode m) θ φ = (m : ℂ) * sectoralMode m θ φ) ∧
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      angularCasimir (sectoralMode m) θ φ = ((m * (m + 1) : ℝ) : ℂ) * sectoralMode m θ φ) ∧
    (ContinuousOn (fun θ : ℝ ↦ Real.sin θ ^ m) (Set.Icc 0 π) ∧
      Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m) (𝓝[>] 0) (𝓝 0) ∧
      Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m) (𝓝[<] π) (𝓝 0)) :=
  ⟨fun _ hθ φ ↦ angularLPlus_sectoralMode m hθ φ,
   fun θ φ ↦ angularLz_sectoralMode m θ φ,
   fun _ hθ φ ↦ angularCasimir_sectoralMode m hθ φ,
   ⟨continuousOn_sin_rpow hm, tendsto_sin_rpow_zero hm, tendsto_sin_rpow_pi hm⟩⟩

/-- Lowest-weight annihilation $L_- \psi_{-m} = 0$ on $(0, \pi)$ for any real $m$. -/
theorem angularLMinus_sectoralModeNeg (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLMinus (sectoralModeNeg m) θ φ = 0 := by
  rw [sectoralModeNeg_eq_separableMode, firstOrder_lowestWeight_ode_iff]
  exact deriv_sin_rpow_complex m hθ

/-- Azimuthal eigenvalue relation $L_z \psi_{-m} = -m \psi_{-m}$ for any real $m$. -/
theorem angularLz_sectoralModeNeg (m θ φ : ℝ) :
    angularLz (sectoralModeNeg m) θ φ = -(m : ℂ) * sectoralModeNeg m θ φ := by
  rw [sectoralModeNeg_eq_separableMode, angularLz_separableMode, Complex.ofReal_neg]

/-- Casimir eigenvalue relation $\mathrm{L}^2 \psi_{-m} = m(m+1)\psi_{-m}$ on $(0, \pi)$ for any
real $m$, proved via $\mathrm{L}^2 = L_+ L_- + L_z^2 - L_z$. -/
theorem angularCasimir_sectoralModeNeg (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularCasimir (sectoralModeNeg m) θ φ = ((m * (m + 1) : ℝ) : ℂ) * sectoralModeNeg m θ φ := by
  have hf := differentiableAt_sin_rpow_complex m hθ
  have hf' := differentiableAt_deriv_sin_rpow_complex m hθ
  have hfac := angularCasimir_eq_lPlus_lMinus_separableMode (m := -m) (φ := φ) hf hf' hθ
  rw [← sectoralModeNeg_eq_separableMode] at hfac
  have hlm_zero : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ, angularLMinus (sectoralModeNeg m) s t = 0 :=
    fun s hs t ↦ angularLMinus_sectoralModeNeg m hs t
  have hlp_zero : angularLPlus (angularLMinus (sectoralModeNeg m)) θ φ = 0 := by
    rw [angularLPlus_congr_polar hθ hlm_zero, angularLPlus_zero]
  have hLz : angularLz (sectoralModeNeg m) = fun s t ↦ -(m : ℂ) * sectoralModeNeg m s t := by
    ext s t
    exact angularLz_sectoralModeNeg m s t
  rw [hfac, hlp_zero, hLz, angularLz_const_mul, angularLz_sectoralModeNeg]
  push_cast
  ring

/-- Bridge to integer spherical harmonics: every highest-weight spherical harmonic $Y_\ell^\ell$
is a nonzero constant multiple of `sectoralMode (ℓ : ℝ)` on $(0, \pi) \times \mathbb{R}$. -/
theorem sphericalHarmonicMode_highest_eq_const_mul_sectoralMode (ℓ : ℕ) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      sphericalHarmonicMode ℓ (ℓ : ℤ) θ φ = C * sectoralMode (ℓ : ℝ) θ φ := by
  let f : ℝ → ℂ := fun θ ↦
    ((SphericalHarmonic.normFactor ℓ (ℓ : ℤ) *
      Real.assocLegendre ℓ (ℓ : ℤ) (Real.cos θ) : ℝ) : ℂ)
  have hf_eq : sphericalHarmonicMode ℓ (ℓ : ℤ) = separableMode f (ℓ : ℝ) := by
    simpa [f] using sphericalHarmonicMode_eq_separableMode ℓ (ℓ : ℤ)
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 π) := by
    intro θ hθ
    have hleg : DifferentiableAt ℝ (fun t ↦ Real.assocLegendre ℓ (ℓ : ℤ) (Real.cos t)) θ :=
      (Real.hasDerivAt_assocLegendre_cos_self ℓ hθ).differentiableAt
    have hreal : DifferentiableAt ℝ
        (fun t ↦ SphericalHarmonic.normFactor ℓ (ℓ : ℤ) *
          Real.assocLegendre ℓ (ℓ : ℤ) (Real.cos t)) θ :=
      hleg.const_mul _
    exact (Complex.ofRealCLM.differentiableAt.comp θ hreal).differentiableWithinAt
  have hode : ∀ θ ∈ Set.Ioo 0 π,
      deriv f θ = ((ℓ : ℝ) : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * f θ := by
    intro θ hθ
    have hlp := angularLPlus_sphericalHarmonicMode_highest ℓ hθ 0
    rw [hf_eq, angularLPlus_separableMode_eq_zero_iff] at hlp
    exact hlp
  obtain ⟨C, hC⟩ := (firstOrder_highestWeight_ode_iff (ℓ : ℝ) hf_diff).mp hode
  have hC_ne : C ≠ 0 := by
    have hpi2 : π / 2 ∈ Set.Ioo 0 π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hval := hC (π / 2) hpi2
    simp only [Real.sin_pi_div_two, Real.one_rpow, Complex.ofReal_one, mul_one] at hval
    rw [← hval]
    have hnorm_ne : SphericalHarmonic.normFactor ℓ (ℓ : ℤ) ≠ 0 :=
      ne_of_gt (SphericalHarmonic.normFactor_pos (by simp))
    have hleg_val : Real.assocLegendre ℓ (ℓ : ℤ) (Real.cos (π / 2)) =
        (-1 : ℝ) ^ ℓ * ((ℓ.factorial : ℝ) * (Polynomial.legendre ℓ).leadingCoeff) := by
      rw [Real.assocLegendre_cos ℓ (ℓ : ℤ) (Set.Ioo_subset_Icc_self hpi2)]
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, Real.sin_pi_div_two,
        one_pow, mul_one, Real.cos_pi_div_two]
      rw [iterate_derivative_eval_zero_of_natDegree _ ℓ (Polynomial.natDegree_legendre ℓ)]
    have hleg_ne : Real.assocLegendre ℓ (ℓ : ℤ) (Real.cos (π / 2)) ≠ 0 := by
      rw [hleg_val]
      refine mul_ne_zero (pow_ne_zero ℓ (by norm_num)) ?_
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero ℓ))
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hnorm_ne hleg_ne)
  refine ⟨C, hC_ne, fun θ hθ φ ↦ ?_⟩
  rw [hf_eq, separableMode_def, hC θ hθ, sectoralMode_def, mul_assoc]

/-! ### Section 4: Azimuthal Single-Valuedness (Domain of Validity) -/

/-- The azimuthal phase $e^{i m \phi}$ is $2\pi$-periodic in $\phi$ if and only if $m \in
\mathbb{Z}$. -/
theorem exp_I_mul_periodic_two_pi_iff (m : ℝ) :
    (∀ φ : ℝ, Complex.exp (Complex.I * (m : ℂ) * ((φ + 2 * π : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) ↔
      ∃ k : ℤ, m = k := by
  constructor
  · intro h
    have h0 := h 0
    simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
    rw [Complex.exp_eq_one_iff] at h0
    obtain ⟨k, hk⟩ := h0
    refine ⟨k, ?_⟩
    have h2piI : (2 : ℂ) * (π : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcm : (m : ℂ) * ((2 : ℂ) * (π : ℂ) * Complex.I) =
        (k : ℂ) * ((2 : ℂ) * (π : ℂ) * Complex.I) := by
      push_cast at hk
      linear_combination hk
    have hmk : (m : ℂ) = ((k : ℝ) : ℂ) := by
      simpa using mul_right_cancel₀ h2piI hcm
    exact Complex.ofReal_injective hmk
  · rintro ⟨k, rfl⟩ φ
    have hadd : Complex.I * ((k : ℝ) : ℂ) * ((φ + 2 * π : ℝ) : ℂ) =
        Complex.I * ((k : ℝ) : ℂ) * (φ : ℂ) + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The sectoral mode $\psi_m(\theta, \phi)$ is $2\pi$-periodic in $\phi$ on $(0, \pi) \times
\mathbb{R}$ if and only if $m \in \mathbb{Z}$. -/
theorem sectoralMode_periodic_two_pi_iff (m : ℝ) :
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, sectoralMode m θ (φ + 2 * π) = sectoralMode m θ φ) ↔
      ∃ k : ℤ, m = k := by
  rw [← exp_I_mul_periodic_two_pi_iff]
  constructor
  · intro h φ
    have hpi2 : π / 2 ∈ Set.Ioo 0 π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hval := h (π / 2) hpi2 φ
    simpa [sectoralMode_def, Real.sin_pi_div_two] using hval
  · intro h θ _ φ
    rw [sectoralMode_def, sectoralMode_def, h φ]

/-- Spherical-to-Cartesian map $(\theta, \phi) \mapsto (\sin\theta\cos\phi, \sin\theta\sin\phi,
\cos\theta)$ onto the unit sphere $S^2 \subset \mathbb{R}^3$. -/
@[expose]
def sphericalToCartesian (θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)

/-- Definitional unfolding of `sphericalToCartesian`. -/
@[simp]
theorem sphericalToCartesian_def (θ φ : ℝ) :
    sphericalToCartesian θ φ =
      (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) := by
  rfl

/-- Single-valuedness on the sphere (Remark 3.1, `rem:domain`): the sectoral mode
$\psi_m(\theta, \phi) = (\sin\theta)^m e^{i m \phi}$ factors through a single-valued function
$\Psi : \mathbb{R}^3 \to \mathbb{C}$ of the Cartesian point on $S^2$ over $(0, \pi) \times
\mathbb{R}$ if and only if $m \in \mathbb{Z}$. -/
theorem sectoralMode_singleValued_on_sphere_iff (m : ℝ) :
    (∃ Ψ : ℝ × ℝ × ℝ → ℂ, ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
        sectoralMode m θ φ = Ψ (sphericalToCartesian θ φ)) ↔
      ∃ k : ℤ, m = k := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    refine (sectoralMode_periodic_two_pi_iff m).mp fun θ hθ φ ↦ ?_
    have hcart : sphericalToCartesian θ (φ + 2 * π) = sphericalToCartesian θ φ := by
      simp [sphericalToCartesian_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hΨ θ hθ (φ + 2 * π), hcart, ← hΨ θ hθ φ]
  · rintro ⟨k, rfl⟩
    refine ⟨fun p ↦ ((p.1 : ℂ) + Complex.I * (p.2.1 : ℂ)) ^ k, fun θ _ φ ↦ ?_⟩
    have hxy : ((sphericalToCartesian θ φ).1 : ℂ) +
        Complex.I * ((sphericalToCartesian θ φ).2.1 : ℂ) =
        ((Real.sin θ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      simp only [sphericalToCartesian_def, Complex.ofReal_mul, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hrpow : ((Real.sin θ ^ (k : ℝ) : ℝ) : ℂ) = ((Real.sin θ : ℝ) : ℂ) ^ k := by
      rw [Real.rpow_intCast, Complex.ofReal_zpow]
    have hexp : (Complex.exp ((φ : ℂ) * Complex.I)) ^ k =
        Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    dsimp only
    rw [sectoralMode_def, hxy, mul_zpow, hrpow, hexp]

/-! ### Section 5: Boundary Limit as $m \to 0^+$ -/

/-- Pointwise limit $(\sin\theta)^m \to 1$ as $m \to 0^+$ for $\theta \in (0, \pi)$. -/
theorem tendsto_sin_rpow_m_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Filter.Tendsto (fun m : ℝ ↦ Real.sin θ ^ m) (𝓝[>] 0) (𝓝 1) := by
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hcont : ContinuousAt (fun m : ℝ ↦ Real.sin θ ^ m) 0 :=
    continuousAt_const.rpow continuousAt_id (Or.inl hsin_ne)
  simpa [Real.rpow_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Pointwise limit $\psi_m(\theta, \phi) \to 1$ as $m \to 0^+$ for $\theta \in (0, \pi)$. -/
theorem tendsto_sectoralMode_m_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    Filter.Tendsto (fun m : ℝ ↦ sectoralMode m θ φ) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Filter.Tendsto (fun m : ℝ ↦ ((Real.sin θ ^ m : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 1).comp (tendsto_sin_rpow_m_zero hθ)
  have h2 : Filter.Tendsto (fun m : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun m : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [sectoralMode_def] using h1.mul h2

/-- The Casimir eigenvalue $m(m+1) \to 0$ as $m \to 0^+$. -/
theorem tendsto_casimir_eigenvalue_m_zero :
    Filter.Tendsto (fun m : ℝ ↦ m * (m + 1)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun m : ℝ ↦ m * (m + 1)) :=
    continuous_id.mul (continuous_id.add continuous_const)
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Trivial annihilation $L_+(1) = 0$ of the constant mode. -/
theorem angularLPlus_const_one (θ φ : ℝ) :
    angularLPlus (fun _ _ ↦ (1 : ℂ)) θ φ = 0 := by
  simp [angularLPlus_def]

/-- Trivial annihilation $L_z(1) = 0$ of the constant mode. -/
theorem angularLz_const_one (θ φ : ℝ) :
    angularLz (fun _ _ ↦ (1 : ℂ)) θ φ = 0 := by
  simp [angularLz_def]

/-- Trivial annihilation $\mathrm{L}^2(1) = 0$ of the constant mode. -/
theorem angularCasimir_const_one (θ φ : ℝ) :
    angularCasimir (fun _ _ ↦ (1 : ℂ)) θ φ = 0 := by
  simp [angularCasimir_def]

end Papers.arxiv_2512_20119
