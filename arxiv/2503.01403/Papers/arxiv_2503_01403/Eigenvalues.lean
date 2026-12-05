module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.Asymptotics
public import Papers.arxiv_2503_01403.Entirety
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Eigenvalue Reality and Asymptotics (Equation (14) and $\mu_n$ Asymptotics)

This module formalizes the reality of eigenvalues and their large-$|n|$ asymptotic
distribution for the discontinuous Dirac boundary value problem $L$ in Section 2 of Keskin
(`arXiv:2503.01403v1`):

- `isEigenvalue_im_eq_zero`: every eigenvalue $\mu \in \mathbb{C}$ of $L$ is real
  ($\mathrm{Im}\,\mu = 0$), proved via the Lagrange/Green identity on $[0, \pi/2]$ and
  $[\pi/2, \pi]$ together with the conservative jump condition $y_1(\pi/2 + 0) = \sigma
  y_1(\pi/2 - 0)$, $y_2(\pi/2 + 0) = \sigma^{-1} y_2(\pi/2 - 0)$ ($\sigma > 0$).
- `characteristicFunctionAsymp` and `characteristicFunction_asymp`: asymptotic expansion (14) of the
  characteristic function $\Delta(\mu)$ as $|\mu| \to \infty$ (incorporating the corrected sign
  $-\frac{\sigma^- m}{\mu}\cos(\beta - \theta)\sin(2\rho(\pi/2))$).
- `auxCharacteristicFunction` $\Delta_0(\mu)$ and `unperturbedEigenvalue` $\mu_n^0$: exact zeros
  of the leading-order trigonometric part.
- `eigenvalue_exists_unique_and_asymp`: application of Rouché's theorem (`TauCeti.rouche_add` and
  `TauCeti.rouche_add_exists_eq_zero_iff`) proving that for sufficiently large $|n|$, $\Delta(\mu)$
  has a unique zero $\mu_n$ in a fixed neighborhood of $\mu_n^0$, which is real and satisfies
  $|\mu_n - \mu_n^0| \le C / |n|$ (sharpening the unnumbered $\mu_n = \mu_n^0 + o(1)$ display at
  `main.tex`, lines 487–492).
-/

open Complex MeasureTheory Set Filter Metric intervalIntegral

namespace Papers.arxiv_2503_01403

@[expose] public section

/-! ### Reality of Eigenvalues via the Lagrange Identity -/

private lemma wronskian_hasDerivWithinAt {m : ℝ} {V : ℝ → ℝ} {μ : ℂ}
    {y₁ y₂ : ℝ → ℂ} {s : Set ℝ} {x : ℝ}
    (hode : HasDerivWithinAt y₁ (((V x : ℂ) - (m : ℂ) - μ) * y₂ x) s x ∧
      HasDerivWithinAt y₂ ((μ - (V x : ℂ) - (m : ℂ)) * y₁ x) s x) :
    HasDerivWithinAt (fun t ↦ y₁ t * star (y₂ t) - star (y₁ t) * y₂ t)
      ((star μ - μ) *
        ((Complex.normSq (y₁ x) : ℂ) + (Complex.normSq (y₂ x) : ℂ))) s x := by
  have h1c : HasDerivWithinAt (fun t ↦ star (y₁ t))
      (star (((V x : ℂ) - (m : ℂ) - μ) * y₂ x)) s x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x hode.1
  have h2c : HasDerivWithinAt (fun t ↦ star (y₂ t))
      (star ((μ - (V x : ℂ) - (m : ℂ)) * y₁ x)) s x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x hode.2
  have hd := (hode.1.fun_mul h2c).fun_sub (h1c.fun_mul hode.2)
  have heq : ((V x : ℂ) - (m : ℂ) - μ) * y₂ x * star (y₂ x) +
      y₁ x * star ((μ - (V x : ℂ) - (m : ℂ)) * y₁ x) -
      (star (((V x : ℂ) - (m : ℂ) - μ) * y₂ x) * y₂ x +
        star (y₁ x) * ((μ - (V x : ℂ) - (m : ℂ)) * y₁ x)) =
      (star μ - μ) * ((Complex.normSq (y₁ x) : ℂ) + (Complex.normSq (y₂ x) : ℂ)) := by
    simp only [star_mul, star_sub, Complex.star_def, Complex.conj_ofReal]
    have h1 := Complex.mul_conj (y₁ x)
    have h2 := Complex.mul_conj (y₂ x)
    rw [mul_comm (y₁ x) ((starRingEnd ℂ) (y₁ x))] at h1
    rw [mul_comm (y₂ x) ((starRingEnd ℂ) (y₂ x))] at h2
    calc ((V x : ℂ) - (m : ℂ) - μ) * y₂ x * (starRingEnd ℂ) (y₂ x) +
          y₁ x * ((starRingEnd ℂ) (y₁ x) * ((starRingEnd ℂ) μ - (V x : ℂ) - (m : ℂ))) -
          ((starRingEnd ℂ) (y₂ x) * ((V x : ℂ) - (m : ℂ) - (starRingEnd ℂ) μ) * y₂ x +
            (starRingEnd ℂ) (y₁ x) * ((μ - (V x : ℂ) - (m : ℂ)) * y₁ x))
        = ((starRingEnd ℂ) μ - μ) * ((starRingEnd ℂ) (y₁ x) * y₁ x) +
          ((starRingEnd ℂ) μ - μ) * ((starRingEnd ℂ) (y₂ x) * y₂ x) := by ring
      _ = (star μ - μ) * ((Complex.normSq (y₁ x) : ℂ) + (Complex.normSq (y₂ x) : ℂ)) := by
          rw [h1, h2]; simp only [Complex.star_def]; ring
  exact heq ▸ hd

private lemma wronskian_eq_zero_of_real_bc {y₁ y₂ : ℂ} {α : ℝ}
    (hbc : y₁ * (Real.sin α : ℂ) + y₂ * (Real.cos α : ℂ) = 0) :
    y₁ * star y₂ - star y₁ * y₂ = 0 := by
  have hbc_conj : star y₁ * (Real.sin α : ℂ) + star y₂ * (Real.cos α : ℂ) = 0 := by
    have h := congrArg star hbc
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, star_zero] at h
    simpa [Complex.star_def, mul_comm] using h
  have hsc : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  calc y₁ * star y₂ - star y₁ * y₂
      = (y₁ * star y₂ - star y₁ * y₂) * ((Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2) := by
          rw [hsc, mul_one]
    _ = ((Real.sin α : ℂ) * star y₂ - (Real.cos α : ℂ) * star y₁) *
            (y₁ * (Real.sin α : ℂ) + y₂ * (Real.cos α : ℂ)) +
          ((Real.cos α : ℂ) * y₁ - (Real.sin α : ℂ) * y₂) *
            (star y₁ * (Real.sin α : ℂ) + star y₂ * (Real.cos α : ℂ)) := by ring
    _ = 0 := by rw [hbc, hbc_conj]; ring

/-- Every eigenvalue $\mu \in \mathbb{C}$ of the discontinuous Dirac boundary value problem $L$ is
real ($\mathrm{Im}\,\mu = 0$). -/
theorem isEigenvalue_im_eq_zero (L : DiscontinuousDiracProblem) {μ : ℂ}
    (hμ : IsEigenvalue L μ) : μ.im = 0 := by
  obtain ⟨y₁L, y₂L, y₁R, y₂R, hsol, hbc0, hbcπ, hnt⟩ := hμ
  obtain ⟨hc₁L, hc₂L, hc₁R, hc₂R, hodeL, hodeR, hj₁, hj₂⟩ := hsol
  let WL : ℝ → ℂ := fun x ↦ y₁L x * star (y₂L x) - star (y₁L x) * y₂L x
  let WR : ℝ → ℂ := fun x ↦ y₁R x * star (y₂R x) - star (y₁R x) * y₂R x
  let ρL : ℝ → ℝ := fun x ↦ Complex.normSq (y₁L x) + Complex.normSq (y₂L x)
  let ρR : ℝ → ℝ := fun x ↦ Complex.normSq (y₁R x) + Complex.normSq (y₂R x)
  have hWL0 : WL 0 = 0 := wronskian_eq_zero_of_real_bc hbc0
  have hWRπ : WR Real.pi = 0 := wronskian_eq_zero_of_real_bc hbcπ
  have hjumpW : WR (Real.pi / 2) = WL (Real.pi / 2) := by
    dsimp only [WR, WL]
    rw [hj₁, hj₂]
    simp only [star_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hσ : (L.σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hσ.ne'
    field_simp [hσ]
  have hWL_cont : ContinuousOn WL (Icc 0 (Real.pi / 2)) :=
    (hc₁L.mul (Complex.continuous_conj.comp_continuousOn hc₂L)).sub
      ((Complex.continuous_conj.comp_continuousOn hc₁L).mul hc₂L)
  have hWR_cont : ContinuousOn WR (Icc (Real.pi / 2) Real.pi) :=
    (hc₁R.mul (Complex.continuous_conj.comp_continuousOn hc₂R)).sub
      ((Complex.continuous_conj.comp_continuousOn hc₁R).mul hc₂R)
  have hρL_cont : ContinuousOn ρL (Icc 0 (Real.pi / 2)) := by
    dsimp only [ρL]
    exact (Complex.continuous_normSq.comp_continuousOn hc₁L).add
      (Complex.continuous_normSq.comp_continuousOn hc₂L)
  have hρR_cont : ContinuousOn ρR (Icc (Real.pi / 2) Real.pi) := by
    dsimp only [ρR]
    exact (Complex.continuous_normSq.comp_continuousOn hc₁R).add
      (Complex.continuous_normSq.comp_continuousOn hc₂R)
  have hftcL : ∫ x in (0 : ℝ)..(Real.pi / 2),
      (star μ - μ) * (ρL x : ℂ) = WL (Real.pi / 2) - WL 0 := by
    refine integral_eq_sub_of_hasDeriv_right_of_le (by positivity) hWL_cont ?_
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hρL_cont)
        |>.intervalIntegrable_of_Icc (by positivity))
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) (Real.pi / 2) := Ioo_subset_Icc_self hx
    have h1 := hodeL x hx'
    have h1' : HasDerivWithinAt y₁L (((L.V x : ℂ) - (L.m : ℂ) - μ) * y₂L x)
        (Icc 0 (Real.pi / 2)) x := by
      rw [show ((L.V x : ℂ) - (L.m : ℂ) - μ) * y₂L x =
          ((L.V x - L.m : ℝ) : ℂ) * y₂L x - μ * y₂L x by push_cast; ring]
      exact h1.1
    have h2' : HasDerivWithinAt y₂L ((μ - (L.V x : ℂ) - (L.m : ℂ)) * y₁L x)
        (Icc 0 (Real.pi / 2)) x := by
      rw [show (μ - (L.V x : ℂ) - (L.m : ℂ)) * y₁L x =
          μ * y₁L x - ((L.V x + L.m : ℝ) : ℂ) * y₁L x by push_cast; ring]
      exact h1.2
    have hd : HasDerivWithinAt WL ((star μ - μ) * (ρL x : ℂ)) (Icc 0 (Real.pi / 2)) x := by
      dsimp only [WL, ρL]
      rw [Complex.ofReal_add]
      exact wronskian_hasDerivWithinAt ⟨h1', h2'⟩
    exact hd.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2) fun y hy ↦ ⟨(hx.1.trans hy.1).le, hy.2.le⟩)
  have hftcR : ∫ x in (Real.pi / 2)..Real.pi,
      (star μ - μ) * (ρR x : ℂ) = WR Real.pi - WR (Real.pi / 2) := by
    refine integral_eq_sub_of_hasDeriv_right_of_le (by linarith [Real.pi_pos]) hWR_cont ?_
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hρR_cont)
        |>.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
    intro x hx
    have hx' : x ∈ Icc (Real.pi / 2) Real.pi := Ioo_subset_Icc_self hx
    have h1 := hodeR x hx'
    have h1' : HasDerivWithinAt y₁R (((L.V x : ℂ) - (L.m : ℂ) - μ) * y₂R x)
        (Icc (Real.pi / 2) Real.pi) x := by
      rw [show ((L.V x : ℂ) - (L.m : ℂ) - μ) * y₂R x =
          ((L.V x - L.m : ℝ) : ℂ) * y₂R x - μ * y₂R x by push_cast; ring]
      exact h1.1
    have h2' : HasDerivWithinAt y₂R ((μ - (L.V x : ℂ) - (L.m : ℂ)) * y₁R x)
        (Icc (Real.pi / 2) Real.pi) x := by
      rw [show (μ - (L.V x : ℂ) - (L.m : ℂ)) * y₁R x =
          μ * y₁R x - ((L.V x + L.m : ℝ) : ℂ) * y₁R x by push_cast; ring]
      exact h1.2
    have hd : HasDerivWithinAt WR ((star μ - μ) * (ρR x : ℂ))
        (Icc (Real.pi / 2) Real.pi) x := by
      dsimp only [WR, ρR]
      rw [Complex.ofReal_add]
      exact wronskian_hasDerivWithinAt ⟨h1', h2'⟩
    exact hd.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2) fun y hy ↦ ⟨(hx.1.trans hy.1).le, hy.2.le⟩)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hftcL hftcR
  have hsum_zero : (star μ - μ) *
      (((∫ x in (0 : ℝ)..(Real.pi / 2), ρL x) +
        (∫ x in (Real.pi / 2)..Real.pi, ρR x) : ℝ) : ℂ) = 0 := by
    calc (star μ - μ) * (((∫ x in (0 : ℝ)..(Real.pi / 2), ρL x) +
            (∫ x in (Real.pi / 2)..Real.pi, ρR x) : ℝ) : ℂ)
        = (star μ - μ) * ↑(∫ x in (0 : ℝ)..(Real.pi / 2), ρL x) +
            (star μ - μ) * ↑(∫ x in (Real.pi / 2)..Real.pi, ρR x) := by
          push_cast; ring
      _ = (WL (Real.pi / 2) - WL 0) + (WR Real.pi - WR (Real.pi / 2)) := by rw [hftcL, hftcR]
      _ = 0 := by rw [hWL0, hWRπ, hjumpW]; ring
  have hIL_pos : 0 < ∫ x in (0 : ℝ)..(Real.pi / 2), ρL x := by
    apply intervalIntegral.integral_pos (by positivity) hρL_cont
    · intro x _
      exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      dsimp only [ρL]
      rcases hnt with h1 | h2
      · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (y₂L 0)]
      · linarith [Complex.normSq_nonneg (y₁L 0), Complex.normSq_pos.mpr h2]
  have hIR_nonneg : 0 ≤ ∫ x in (Real.pi / 2)..Real.pi, ρR x := by
    apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    intro x _
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have htot_ne : (((∫ x in (0 : ℝ)..(Real.pi / 2), ρL x) +
      (∫ x in (Real.pi / 2)..Real.pi, ρR x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have hconj : star μ - μ = 0 := (mul_eq_zero.mp hsum_zero).resolve_right htot_ne
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im, Complex.sub_im, Complex.zero_im] at him
  linarith

/-! ### Asymptotic Formula for $\Delta(\mu)$ (Equation (14)) -/

/-- Leading and $O(1/\mu)$ terms in the large-$|\mu|$ asymptotic expansion of the characteristic
function $\Delta(\mu)$ (equation (14), with the corrected sign on the $\sigma^- m$ term). -/
noncomputable def characteristicFunctionAsymp (L : DiscontinuousDiracProblem) (μ : ℂ) : ℂ :=
  (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
    (sigmaMinus L.σ : ℂ) *
      Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) -
    ((sigmaPlus L.σ * L.m : ℝ) : ℂ) / μ *
      (Real.cos (L.θ + L.β) : ℂ) * Complex.sin (μ * (Real.pi : ℂ)) -
    ((sigmaMinus L.σ * L.m : ℝ) : ℂ) / μ *
      (Real.cos (L.β - L.θ) : ℂ) * (Real.sin (2 * rho L.V (Real.pi / 2)) : ℂ) -
    ((sigmaPlus L.σ * L.m ^ 2 * Real.pi : ℝ) : ℂ) / (2 * μ) *
      Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))

lemma characteristicFunctionAsymp_def (L : DiscontinuousDiracProblem) (μ : ℂ) :
    characteristicFunctionAsymp L μ =
      (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
        (sigmaMinus L.σ : ℂ) *
          Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) -
        ((sigmaPlus L.σ * L.m : ℝ) : ℂ) / μ *
          (Real.cos (L.θ + L.β) : ℂ) * Complex.sin (μ * (Real.pi : ℂ)) -
        ((sigmaMinus L.σ * L.m : ℝ) : ℂ) / μ *
          (Real.cos (L.β - L.θ) : ℂ) * (Real.sin (2 * rho L.V (Real.pi / 2)) : ℂ) -
        ((sigmaPlus L.σ * L.m ^ 2 * Real.pi : ℝ) : ℂ) / (2 * μ) *
          Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) := rfl

private lemma characteristicFunctionAsymp_eq_rightAsymp (L : DiscontinuousDiracProblem) (μ : ℂ) :
    (Real.sin L.β : ℂ) * psi₁RightAsymp L μ Real.pi +
      (Real.cos L.β : ℂ) * psi₂RightAsymp L μ Real.pi =
      characteristicFunctionAsymp L μ := by
  dsimp only [psi₁RightAsymp, psi₂RightAsymp, characteristicFunctionAsymp]
  have hρπ : rho L.V Real.pi = 0 := L.rho_pi
  rw [hρπ]
  simp only [Complex.ofReal_zero, sub_zero, zero_add, sub_self, mul_zero]
  set α : ℂ := μ * (Real.pi : ℂ) - (L.θ : ℂ)
  set γ₀ : ℂ := ((2 * rho L.V (Real.pi / 2) + L.θ : ℝ) : ℂ)
  have hsin1 : Complex.sin (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) =
      Complex.sin α * (Real.cos L.β : ℂ) + Complex.cos α * (Real.sin L.β : ℂ) := by
    rw [Complex.sin_add, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos1 : Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) =
      Complex.cos α * (Real.cos L.β : ℂ) - Complex.sin α * (Real.sin L.β : ℂ) := by
    rw [Complex.cos_add, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsin2 : Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) =
      Complex.sin γ₀ * (Real.cos L.β : ℂ) + Complex.cos γ₀ * (Real.sin L.β : ℂ) := by
    have hsplit : ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) = γ₀ + (L.β : ℂ) := by
      dsimp only [γ₀]; push_cast; ring
    rw [hsplit, Complex.sin_add, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos_plus : (Real.cos (L.θ + L.β) : ℂ) =
      (Real.cos L.θ : ℂ) * (Real.cos L.β : ℂ) - (Real.sin L.θ : ℂ) * (Real.sin L.β : ℂ) := by
    rw [Real.cos_add]; push_cast; ring
  have hcos_minus : (Real.cos (L.β - L.θ) : ℂ) =
      (Real.cos L.β : ℂ) * (Real.cos L.θ : ℂ) + (Real.sin L.β : ℂ) * (Real.sin L.θ : ℂ) := by
    rw [Real.cos_sub]; push_cast; ring
  have hc_arg : Complex.cos (2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ)) = Complex.cos γ₀ := by
    congr 1; dsimp only [γ₀]; push_cast; ring
  have hs_arg : Complex.sin (2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ)) = Complex.sin γ₀ := by
    congr 1; dsimp only [γ₀]; push_cast; ring
  have hs_arg2 : Complex.sin (2 * (rho L.V (Real.pi / 2) : ℂ)) =
      (Real.sin (2 * rho L.V (Real.pi / 2)) : ℂ) := by
    have h2 : (2 : ℂ) * (rho L.V (Real.pi / 2) : ℂ) = ((2 * rho L.V (Real.pi / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, ← Complex.ofReal_sin]
  rw [show μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ) = α + (L.β : ℂ) from rfl]
  rw [hc_arg, hs_arg, hs_arg2, hsin1, hcos1, hsin2, hcos_plus, hcos_minus]
  push_cast
  ring

/-- Asymptotic expansion (14) of the characteristic function $\Delta(\mu)$ as $|\mu| \to \infty$:
$\Delta(\mu) = \text{characteristicFunctionAsymp}(L, \mu) + o(e^{|\mathrm{Im}\,\mu|\pi} / \mu)$. -/
theorem characteristicFunction_asymp (L : DiscontinuousDiracProblem) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ (μ : ℂ), R ≤ ‖μ‖ →
      ‖characteristicFunction L μ - characteristicFunctionAsymp L μ‖ ≤
        ε * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
  intro ε hε
  obtain ⟨R, hR, hbound⟩ := theorem1_right L (ε / 2) (half_pos hε)
  refine ⟨R, hR, fun μ hμ ↦ ?_⟩
  rw [characteristicFunction_eq_right, ← characteristicFunctionAsymp_eq_rightAsymp]
  have hpi : Real.pi ∈ Icc (Real.pi / 2) Real.pi :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  obtain ⟨hb1, hb2⟩ := hbound μ hμ Real.pi hpi
  have hsplit : ((Real.sin L.β : ℂ) * psi₁Right L μ Real.pi +
        (Real.cos L.β : ℂ) * psi₂Right L μ Real.pi) -
      ((Real.sin L.β : ℂ) * psi₁RightAsymp L μ Real.pi +
        (Real.cos L.β : ℂ) * psi₂RightAsymp L μ Real.pi) =
      (Real.sin L.β : ℂ) * (psi₁Right L μ Real.pi - psi₁RightAsymp L μ Real.pi) +
      (Real.cos L.β : ℂ) * (psi₂Right L μ Real.pi - psi₂RightAsymp L μ Real.pi) := by ring
  rw [hsplit]
  have hsin_le : ‖(Real.sin L.β : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one L.β
  have hcos_le : ‖(Real.cos L.β : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one L.β
  calc ‖_‖ ≤ ‖(Real.sin L.β : ℂ) * (psi₁Right L μ Real.pi - psi₁RightAsymp L μ Real.pi)‖ +
          ‖(Real.cos L.β : ℂ) * (psi₂Right L μ Real.pi - psi₂RightAsymp L μ Real.pi)‖ :=
        norm_add_le _ _
    _ = ‖(Real.sin L.β : ℂ)‖ * ‖psi₁Right L μ Real.pi - psi₁RightAsymp L μ Real.pi‖ +
          ‖(Real.cos L.β : ℂ)‖ * ‖psi₂Right L μ Real.pi - psi₂RightAsymp L μ Real.pi‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ 1 * ((ε / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖)) +
          1 * ((ε / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖)) :=
        add_le_add (mul_le_mul hsin_le hb1 (norm_nonneg _) zero_le_one)
          (mul_le_mul hcos_le hb2 (norm_nonneg _) zero_le_one)
    _ = ε * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by ring

/-! ### Auxiliary Function $\Delta_0(\mu)$, Unperturbed Zeros $\mu_n^0$, and Eigenvalues -/

/-- Leading-order characteristic function $\Delta_0(\mu) = \sigma^+\sin(\mu\pi - \theta + \beta) +
\sigma^-\sin(2\rho(\pi/2) + \theta + \beta)$ (Section 3). -/
noncomputable def auxCharacteristicFunction (L : DiscontinuousDiracProblem) (μ : ℂ) : ℂ :=
  (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
    (sigmaMinus L.σ : ℂ) *
      Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ)

lemma auxCharacteristicFunction_def (L : DiscontinuousDiracProblem) (μ : ℂ) :
    auxCharacteristicFunction L μ =
      (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
        (sigmaMinus L.σ : ℂ) *
          Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) := rfl

lemma differentiable_auxCharacteristicFunction (L : DiscontinuousDiracProblem) :
    Differentiable ℂ (auxCharacteristicFunction L) := by
  unfold auxCharacteristicFunction
  exact (((differentiable_id.mul_const _).sub_const _).add_const _ |>.csin.const_mul _).add_const _

/-- Jump-phase $\gamma = -\frac{\sigma^-}{\sigma^+}\sin(2\rho(\pi/2) + \theta + \beta)$. -/
noncomputable def gammaParam (L : DiscontinuousDiracProblem) : ℝ :=
  -(sigmaMinus L.σ / sigmaPlus L.σ) *
    Real.sin (2 * rho L.V (Real.pi / 2) + L.θ + L.β)

lemma gammaParam_def (L : DiscontinuousDiracProblem) :
    gammaParam L =
      -(sigmaMinus L.σ / sigmaPlus L.σ) *
        Real.sin (2 * rho L.V (Real.pi / 2) + L.θ + L.β) := rfl

lemma abs_gammaParam_lt_one (L : DiscontinuousDiracProblem) :
    |gammaParam L| < 1 := by
  dsimp only [gammaParam]
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (sigmaPlus_pos L.hσ)]
  have hsin := Real.abs_sin_le_one (2 * rho L.V (Real.pi / 2) + L.θ + L.β)
  have hnn : 0 ≤ |sigmaMinus L.σ| / sigmaPlus L.σ :=
    div_nonneg (abs_nonneg _) (sigmaPlus_pos L.hσ).le
  calc |sigmaMinus L.σ| / sigmaPlus L.σ *
        |Real.sin (2 * rho L.V (Real.pi / 2) + L.θ + L.β)|
      ≤ |sigmaMinus L.σ| / sigmaPlus L.σ * 1 := mul_le_mul_of_nonneg_left hsin hnn
    _ = |sigmaMinus L.σ| / sigmaPlus L.σ := mul_one _
    _ < 1 := (div_lt_one (sigmaPlus_pos L.hσ)).mpr (abs_sigmaMinus_lt_sigmaPlus L.hσ)

/-- Unperturbed zeros $\mu_n^0 = n - \frac{\beta - \theta}{\pi} + \frac{(-1)^n}{\pi}\arcsin\gamma$
of $\Delta_0(\mu)$ (Section 3). -/
noncomputable def unperturbedEigenvalue (L : DiscontinuousDiracProblem) (n : ℤ) : ℝ :=
  (n : ℝ) - (L.β - L.θ) / Real.pi + ((-1 : ℝ) ^ n / Real.pi) * Real.arcsin (gammaParam L)

lemma unperturbedEigenvalue_def (L : DiscontinuousDiracProblem) (n : ℤ) :
    unperturbedEigenvalue L n =
      (n : ℝ) - (L.β - L.θ) / Real.pi + ((-1 : ℝ) ^ n / Real.pi) * Real.arcsin (gammaParam L) :=
  rfl

lemma unperturbedEigenvalue_phase (L : DiscontinuousDiracProblem) (n : ℤ) :
    unperturbedEigenvalue L n * Real.pi - L.θ + L.β =
      (n : ℝ) * Real.pi + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) := by
  dsimp only [unperturbedEigenvalue]
  field_simp [Real.pi_ne_zero]
  ring

private lemma real_sin_int_mul_pi_add (n : ℤ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi + x) = (-1 : ℝ) ^ n * Real.sin x := by
  rw [Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi, zero_mul, zero_add, mul_comm]

private lemma real_sin_zpow_mul (n : ℤ) (x : ℝ) :
    Real.sin ((-1 : ℝ) ^ n * x) = (-1 : ℝ) ^ n * Real.sin x := by
  rcases Int.even_or_odd n with he | ho
  · rw [he.neg_one_zpow, one_mul, one_mul]
  · rw [ho.neg_one_zpow, neg_one_mul, Real.sin_neg, neg_one_mul]

lemma auxCharacteristicFunction_unperturbedEigenvalue (L : DiscontinuousDiracProblem) (n : ℤ) :
    auxCharacteristicFunction L (unperturbedEigenvalue L n : ℂ) = 0 := by
  dsimp only [auxCharacteristicFunction]
  have harg : ((unperturbedEigenvalue L n : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) =
      ((unperturbedEigenvalue L n * Real.pi - L.θ + L.β : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
  rw [unperturbedEigenvalue_phase, real_sin_int_mul_pi_add, real_sin_zpow_mul]
  have hmul_neg : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.sin (Real.arcsin (gammaParam L))) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * Real.sin (Real.arcsin (gammaParam L)) := by ring
  have hneg_sq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_zpow]; norm_num
  have hγ := abs_gammaParam_lt_one L
  rw [hmul_neg, hneg_sq, one_mul,
    Real.sin_arcsin (neg_le_of_abs_le hγ.le) (le_of_abs_le hγ.le)]
  dsimp only [gammaParam]
  have hsp : sigmaPlus L.σ ≠ 0 := sigmaPlus_ne_zero L.hσ
  field_simp [hsp]
  ring

private lemma norm_csin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hdef : Complex.sin z = (Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2 := by
    simp [Complex.sin]
  rw [hdef]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  calc ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr <;> [exact le_abs_self _; exact neg_le_abs _]
    _ = Real.exp |z.im| := by ring

private lemma norm_ccos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hdef : Complex.cos z = (Complex.exp (z * I) + Complex.exp (-z * I)) / 2 := by
    simp [Complex.cos]
  rw [hdef]
  have h1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have h2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  calc ‖(Complex.exp (z * I) + Complex.exp (-z * I)) / 2‖
      = ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr <;> [exact neg_le_abs _; exact le_abs_self _]
    _ = Real.exp |z.im| := by ring

private lemma norm_csin_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sin w - w‖ ≤ 3 * ‖w‖ ^ 2 := by
  have hcos_b : ∀ s ∈ Icc (0 : ℝ) 1, ‖Complex.cos ((s : ℂ) * w) - 1‖ ≤ 3 * ‖w‖ := by
    intro s hs
    have hd2 : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.cos ((r : ℂ) * w))
        (-Complex.sin ((u : ℂ) * w) * w) u := by
      intro u
      have hu : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w) (1 * w) u :=
        (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w
      have hc := (Complex.hasDerivAt_cos ((u : ℂ) * w)).scomp u hu
      rw [smul_eq_mul, one_mul] at hc
      have hval : w * -Complex.sin ((u : ℂ) * w) = -Complex.sin ((u : ℂ) * w) * w := by ring
      exact hval ▸ hc
    have hftc2 : Complex.cos ((s : ℂ) * w) - 1 =
        ∫ u in (0 : ℝ)..s, (-Complex.sin ((u : ℂ) * w) * w) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd2 u)
        ((by fun_prop : Continuous fun u : ℝ ↦ -Complex.sin ((u : ℂ) * w) * w).intervalIntegrable
          0 s)
      simpa using h.symm
    rw [hftc2]
    calc ‖∫ u in (0 : ℝ)..s, (-Complex.sin ((u : ℂ) * w) * w)‖
        ≤ (3 * ‖w‖) * |s - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro u hu
          rw [uIoc_of_le hs.1] at hu
          rw [norm_mul, norm_neg]
          have hnorm_uw : ‖(u : ℂ) * w‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1.le]
            nlinarith [hu.2, hs.2, norm_nonneg w]
          have hsin_u : ‖Complex.sin ((u : ℂ) * w)‖ ≤ 3 := by
            calc ‖Complex.sin ((u : ℂ) * w)‖
                ≤ Real.exp |((u : ℂ) * w).im| := norm_csin_le_exp_abs_im _
              _ ≤ Real.exp ‖(u : ℂ) * w‖ := Real.exp_le_exp.mpr (Complex.abs_im_le_norm _)
              _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hnorm_uw
              _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
          exact mul_le_mul_of_nonneg_right hsin_u (norm_nonneg w)
      _ ≤ 3 * ‖w‖ := by
          rw [sub_zero, abs_of_nonneg hs.1]
          nlinarith [hs.2, norm_nonneg w]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.sin ((s : ℂ) * w) - (s : ℂ) * w)
      ((Complex.cos ((t : ℂ) * w) - 1) * w) t := by
    intro t
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) (1 * w) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hcomp := ((Complex.hasDerivAt_sin ((t : ℂ) * w)).scomp t hs).sub hs
    rw [smul_eq_mul, one_mul] at hcomp
    have hval : w * Complex.cos ((t : ℂ) * w) - w =
        (Complex.cos ((t : ℂ) * w) - 1) * w := by ring
    exact hval ▸ hcomp
  have hftc1 : Complex.sin w - w =
      ∫ t in (0 : ℝ)..1, ((Complex.cos ((t : ℂ) * w) - 1) * w) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd1 t)
      ((by fun_prop : Continuous fun t : ℝ ↦ (Complex.cos ((t : ℂ) * w) - 1) * w).intervalIntegrable
        0 1)
    simpa using h.symm
  rw [hftc1]
  calc ‖∫ t in (0 : ℝ)..1, ((Complex.cos ((t : ℂ) * w) - 1) * w)‖
      ≤ (3 * ‖w‖ ^ 2) * |(1 : ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul]
        calc ‖Complex.cos ((t : ℂ) * w) - 1‖ * ‖w‖
            ≤ (3 * ‖w‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (hcos_b t ⟨ht.1.le, ht.2⟩) (norm_nonneg w)
          _ = 3 * ‖w‖ ^ 2 := by ring
    _ = 3 * ‖w‖ ^ 2 := by norm_num

private lemma norm_csin_add_sub_real_ge {φ₀ : ℝ} {w : ℂ}
    (hw1 : ‖w‖ ≤ 1) (hw2 : ‖w‖ ≤ |Real.cos φ₀| / 16) :
    (|Real.cos φ₀| / 2) * ‖w‖ ≤
      ‖Complex.sin ((φ₀ : ℂ) + w) - (Real.sin φ₀ : ℂ)‖ := by
  have hcos_b : ‖Complex.cos w - 1‖ ≤ 4 * ‖w‖ ^ 2 := by
    have hd2 : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.cos ((r : ℂ) * w))
        (-Complex.sin ((u : ℂ) * w) * w) u := by
      intro u
      have hu : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w) (1 * w) u :=
        (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w
      have hc := (Complex.hasDerivAt_cos ((u : ℂ) * w)).scomp u hu
      rw [smul_eq_mul, one_mul] at hc
      have hval : w * -Complex.sin ((u : ℂ) * w) = -Complex.sin ((u : ℂ) * w) * w := by ring
      exact hval ▸ hc
    have hftc2 : Complex.cos w - 1 =
        ∫ u in (0 : ℝ)..1, (-Complex.sin ((u : ℂ) * w) * w) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd2 u)
        ((by fun_prop : Continuous fun u : ℝ ↦ -Complex.sin ((u : ℂ) * w) * w).intervalIntegrable
          0 1)
      simpa using h.symm
    rw [hftc2]
    calc ‖∫ u in (0 : ℝ)..1, (-Complex.sin ((u : ℂ) * w) * w)‖
        ≤ (4 * ‖w‖ ^ 2) * |(1 : ℝ) - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro u hu
          rw [uIoc_of_le zero_le_one] at hu
          rw [norm_mul, norm_neg]
          have hnorm_uw : ‖(u : ℂ) * w‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1.le]
            nlinarith [hu.2, hw1, norm_nonneg w]
          have hsin_u : ‖Complex.sin ((u : ℂ) * w)‖ ≤ 4 * ‖(u : ℂ) * w‖ := by
            have h1 := norm_csin_sub_le hnorm_uw
            have h2 := norm_sub_norm_le (Complex.sin ((u : ℂ) * w)) ((u : ℂ) * w)
            nlinarith [norm_nonneg ((u : ℂ) * w)]
          calc ‖Complex.sin ((u : ℂ) * w)‖ * ‖w‖
              ≤ (4 * ‖(u : ℂ) * w‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right hsin_u (norm_nonneg w)
            _ ≤ (4 * ‖w‖) * ‖w‖ := by
                have h_uw_le : ‖(u : ℂ) * w‖ ≤ ‖w‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1.le]
                  nlinarith [hu.2, norm_nonneg w]
                exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
            _ = 4 * ‖w‖ ^ 2 := by ring
      _ = 4 * ‖w‖ ^ 2 := by norm_num
  have hsplit : Complex.sin ((φ₀ : ℂ) + w) - (Real.sin φ₀ : ℂ) =
      w * (Real.cos φ₀ : ℂ) +
        ((Complex.sin w - w) * (Real.cos φ₀ : ℂ) +
          (Complex.cos w - 1) * (Real.sin φ₀ : ℂ)) := by
    rw [Complex.sin_add, Complex.ofReal_sin, Complex.ofReal_cos]; ring
  rw [hsplit]
  have herr_b : ‖(Complex.sin w - w) * (Real.cos φ₀ : ℂ) +
      (Complex.cos w - 1) * (Real.sin φ₀ : ℂ)‖ ≤ 7 * ‖w‖ ^ 2 := by
    calc _ ≤ ‖(Complex.sin w - w) * (Real.cos φ₀ : ℂ)‖ +
            ‖(Complex.cos w - 1) * (Real.sin φ₀ : ℂ)‖ := norm_add_le _ _
      _ = ‖Complex.sin w - w‖ * |Real.cos φ₀| + ‖Complex.cos w - 1‖ * |Real.sin φ₀| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (3 * ‖w‖ ^ 2) * 1 + (4 * ‖w‖ ^ 2) * 1 :=
          add_le_add (mul_le_mul (norm_csin_sub_le hw1) (Real.abs_cos_le_one φ₀)
              (abs_nonneg _) (by positivity))
            (mul_le_mul hcos_b (Real.abs_sin_le_one φ₀) (abs_nonneg _) (by positivity))
      _ = 7 * ‖w‖ ^ 2 := by ring
  have hmain : ‖w * (Real.cos φ₀ : ℂ)‖ = |Real.cos φ₀| * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have hrev := norm_sub_norm_le (w * (Real.cos φ₀ : ℂ))
    (-((Complex.sin w - w) * (Real.cos φ₀ : ℂ) + (Complex.cos w - 1) * (Real.sin φ₀ : ℂ)))
  rw [sub_neg_eq_add, norm_neg, hmain] at hrev
  nlinarith [norm_nonneg w, abs_nonneg (Real.cos φ₀)]

private lemma auxCharacteristicFunction_lower_bound (L : DiscontinuousDiracProblem) :
    ∃ r₀ c₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ 0 < c₀ ∧
      ∀ (n : ℤ) {r : ℝ}, 0 ≤ r → r ≤ r₀ →
        ∀ z ∈ sphere (unperturbedEigenvalue L n : ℂ) r,
          c₀ * r ≤ ‖auxCharacteristicFunction L z‖ := by
  have hγ := abs_gammaParam_lt_one L
  let φ₀ : ℝ := Real.arcsin (gammaParam L)
  have hcos_pos : 0 < Real.cos φ₀ := by
    dsimp only [φ₀]
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hγ])
  let r₀ : ℝ := min (1 / 4) (Real.cos φ₀ / (16 * Real.pi))
  let c₀ : ℝ := sigmaPlus L.σ * Real.pi * (Real.cos φ₀ / 2)
  refine ⟨r₀, c₀, lt_min (by norm_num) (div_pos hcos_pos (by positivity)),
    min_le_left _ _, mul_pos (mul_pos (sigmaPlus_pos L.hσ) Real.pi_pos) (half_pos hcos_pos), ?_⟩
  intro n r hr0 hrr₀ z hz
  rw [mem_sphere_iff_norm] at hz
  set μ₀ : ℂ := (unperturbedEigenvalue L n : ℂ)
  set w : ℂ := (z - μ₀) * (Real.pi : ℂ)
  have hw_norm : ‖w‖ = Real.pi * r := by
    dsimp only [w]
    rw [norm_mul, hz, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_comm]
  let φn : ℝ := (-1 : ℝ) ^ n * φ₀
  have hcos_φn : |Real.cos φn| = Real.cos φ₀ := by
    dsimp only [φn]
    rcases Int.even_or_odd n with he | ho
    · rw [he.neg_one_zpow, one_mul, abs_of_pos hcos_pos]
    · rw [ho.neg_one_zpow, neg_one_mul, Real.cos_neg, abs_of_pos hcos_pos]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hw_norm]
    have hr14 : r ≤ 1 / 4 := le_trans hrr₀ (min_le_left _ _)
    nlinarith [Real.pi_lt_four]
  have hw2 : ‖w‖ ≤ |Real.cos φn| / 16 := by
    rw [hw_norm, hcos_φn]
    have hr_cos : r ≤ Real.cos φ₀ / (16 * Real.pi) := le_trans hrr₀ (min_le_right _ _)
    have hmul : r * (16 * Real.pi) ≤ Real.cos φ₀ :=
      (le_div_iff₀ (by positivity)).mp hr_cos
    linarith
  have hΔ₀_sub : auxCharacteristicFunction L z =
      auxCharacteristicFunction L z - auxCharacteristicFunction L μ₀ := by
    dsimp only [μ₀]; rw [auxCharacteristicFunction_unperturbedEigenvalue, sub_zero]
  have harg_z : z * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ) =
      ((n : ℝ) * Real.pi : ℂ) + ((φn : ℂ) + w) := by
    dsimp only [μ₀, w, φn, φ₀]
    have hp : ((unperturbedEigenvalue L n * Real.pi - L.θ + L.β : ℝ) : ℂ) =
        (((n : ℝ) * Real.pi + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) : ℝ) : ℂ) := by
      rw [unperturbedEigenvalue_phase]
    push_cast at hp ⊢
    linear_combination hp
  have harg_μ₀ : μ₀ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ) =
      ((n : ℝ) * Real.pi : ℂ) + (φn : ℂ) := by
    dsimp only [μ₀, φn, φ₀]
    have hp : ((unperturbedEigenvalue L n * Real.pi - L.θ + L.β : ℝ) : ℂ) =
        (((n : ℝ) * Real.pi + (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) : ℝ) : ℂ) := by
      rw [unperturbedEigenvalue_phase]
    push_cast at hp ⊢
    exact hp
  have hsin_shift : Complex.sin (z * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) -
      Complex.sin (μ₀ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) =
      ((-1 : ℂ) ^ n) * (Complex.sin ((φn : ℂ) + w) - (Real.sin φn : ℂ)) := by
    rw [harg_z, harg_μ₀]
    have h1 : Complex.sin (((n : ℝ) * Real.pi : ℂ) + ((φn : ℂ) + w)) =
        ((-1 : ℂ) ^ n) * Complex.sin ((φn : ℂ) + w) := by
      rw [Complex.sin_add]
      have hsin_pi : Complex.sin (((n : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
      have hcos_pi : Complex.cos (((n : ℝ) * Real.pi : ℝ) : ℂ) = (-1 : ℂ) ^ n := by
        rw [← Complex.ofReal_cos, Real.cos_int_mul_pi]
        push_cast; rfl
      rw [show ((n : ℝ) * Real.pi : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
        hsin_pi, hcos_pi]
      ring
    have h2 : Complex.sin (((n : ℝ) * Real.pi : ℂ) + (φn : ℂ)) =
        ((-1 : ℂ) ^ n) * (Real.sin φn : ℂ) := by
      have hid : (((n : ℝ) * Real.pi : ℂ) + (φn : ℂ)) =
          (((n : ℝ) * Real.pi + φn : ℝ) : ℂ) := by push_cast; ring
      rw [hid, ← Complex.ofReal_sin, real_sin_int_mul_pi_add]
      push_cast; ring
    rw [h1, h2]; ring
  rw [hΔ₀_sub]
  dsimp only [auxCharacteristicFunction]
  have hdiff : ((sigmaPlus L.σ : ℂ) * Complex.sin (z * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
        (sigmaMinus L.σ : ℂ) *
          Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ)) -
      ((sigmaPlus L.σ : ℂ) * Complex.sin (μ₀ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
        (sigmaMinus L.σ : ℂ) *
          Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ)) =
      (sigmaPlus L.σ : ℂ) * ((-1 : ℂ) ^ n) *
        (Complex.sin ((φn : ℂ) + w) - (Real.sin φn : ℂ)) := by
    linear_combination (sigmaPlus L.σ : ℂ) * hsin_shift
  rw [hdiff, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sigmaPlus_pos L.hσ).le, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  have hlow := norm_csin_add_sub_real_ge hw1 hw2
  rw [hcos_φn, hw_norm] at hlow
  calc c₀ * r = sigmaPlus L.σ * ((Real.cos φ₀ / 2) * (Real.pi * r)) := by
        dsimp only [c₀]; ring
    _ ≤ sigmaPlus L.σ * ‖Complex.sin ((φn : ℂ) + w) - (Real.sin φn : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hlow (sigmaPlus_pos L.hσ).le

private lemma characteristicFunction_sub_aux_bound (L : DiscontinuousDiracProblem) :
    ∃ R₁ C_diff : ℝ, 0 < R₁ ∧ 0 < C_diff ∧ ∀ (μ : ℂ), R₁ ≤ ‖μ‖ →
      ‖characteristicFunction L μ - auxCharacteristicFunction L μ‖ ≤
        C_diff * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
  obtain ⟨R₁, hR₁, hΔ⟩ := characteristicFunction_asymp L 1 zero_lt_one
  let C_diff : ℝ := 1 + sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
    sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2
  have hsp_nn : 0 ≤ sigmaPlus L.σ := (sigmaPlus_pos L.hσ).le
  refine ⟨R₁, C_diff, hR₁, by positivity, fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le hR₁ hμ
  have hsplit : characteristicFunction L μ - auxCharacteristicFunction L μ =
      (characteristicFunction L μ - characteristicFunctionAsymp L μ) +
      (characteristicFunctionAsymp L μ - auxCharacteristicFunction L μ) := by ring
  have hrem : characteristicFunctionAsymp L μ - auxCharacteristicFunction L μ =
      -(((sigmaPlus L.σ * L.m : ℝ) : ℂ) / μ *
        (Real.cos (L.θ + L.β) : ℂ) * Complex.sin (μ * (Real.pi : ℂ))) -
      ((sigmaMinus L.σ * L.m : ℝ) : ℂ) / μ *
        (Real.cos (L.β - L.θ) : ℂ) * (Real.sin (2 * rho L.V (Real.pi / 2)) : ℂ) -
      ((sigmaPlus L.σ * L.m ^ 2 * Real.pi : ℝ) : ℂ) / (2 * μ) *
        Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) := by
    dsimp only [characteristicFunctionAsymp, auxCharacteristicFunction]; ring
  have hsin_μ : ‖Complex.sin (μ * (Real.pi : ℂ))‖ ≤ Real.exp (|μ.im| * Real.pi) := by
    have him : |(μ * (Real.pi : ℂ)).im| = |μ.im| * Real.pi := by
      simp [abs_mul, abs_of_pos Real.pi_pos]
    simpa [him] using norm_csin_le_exp_abs_im (μ * (Real.pi : ℂ))
  have hcos_μ : ‖Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))‖ ≤
      Real.exp (|μ.im| * Real.pi) := by
    have him : |(μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)).im| = |μ.im| * Real.pi := by
      simp [abs_mul, abs_of_pos Real.pi_pos]
    simpa [him] using norm_ccos_le_exp_abs_im (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))
  have hexp_ge_one : 1 ≤ Real.exp (|μ.im| * Real.pi) :=
    Real.one_le_exp (mul_nonneg (abs_nonneg _) Real.pi_pos.le)
  have ht1 : ‖((sigmaPlus L.σ * L.m : ℝ) : ℂ) / μ *
      (Real.cos (L.θ + L.β) : ℂ) * Complex.sin (μ * (Real.pi : ℂ))‖ ≤
      (sigmaPlus L.σ * |L.m|) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (sigmaPlus_pos L.hσ)]
    calc sigmaPlus L.σ * |L.m| / ‖μ‖ * |Real.cos (L.θ + L.β)| *
          ‖Complex.sin (μ * (Real.pi : ℂ))‖
        ≤ sigmaPlus L.σ * |L.m| / ‖μ‖ * 1 * Real.exp (|μ.im| * Real.pi) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (div_nonneg (mul_nonneg hsp_nn (abs_nonneg _)) hμ_pos.le))
            hsin_μ (norm_nonneg _) (mul_nonneg
              (div_nonneg (mul_nonneg hsp_nn (abs_nonneg _)) hμ_pos.le) zero_le_one)
      _ = (sigmaPlus L.σ * |L.m|) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by ring
  have ht2 : ‖((sigmaMinus L.σ * L.m : ℝ) : ℂ) / μ *
      (Real.cos (L.β - L.θ) : ℂ) * (Real.sin (2 * rho L.V (Real.pi / 2)) : ℂ)‖ ≤
      (|sigmaMinus L.σ| * |L.m|) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |sigmaMinus L.σ| * |L.m| / ‖μ‖ * |Real.cos (L.β - L.θ)| *
          |Real.sin (2 * rho L.V (Real.pi / 2))|
        ≤ |sigmaMinus L.σ| * |L.m| / ‖μ‖ * 1 * Real.exp (|μ.im| * Real.pi) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hμ_pos.le))
            (le_trans (Real.abs_sin_le_one _) hexp_ge_one) (abs_nonneg _) (mul_nonneg
              (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hμ_pos.le) zero_le_one)
      _ = (|sigmaMinus L.σ| * |L.m|) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by ring
  have ht3 : ‖((sigmaPlus L.σ * L.m ^ 2 * Real.pi : ℝ) : ℂ) / (2 * μ) *
      Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))‖ ≤
      (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (by positivity)]
    calc sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * ‖μ‖) *
          ‖Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))‖
        ≤ sigmaPlus L.σ * L.m ^ 2 * Real.pi / (2 * ‖μ‖) * Real.exp (|μ.im| * Real.pi) :=
          mul_le_mul_of_nonneg_left hcos_μ (by positivity)
      _ = (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
          ring
  have hrem_b : ‖characteristicFunctionAsymp L μ - auxCharacteristicFunction L μ‖ ≤
      (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
        sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
    rw [hrem]
    set t1 : ℂ := ((sigmaPlus L.σ * L.m : ℝ) : ℂ) / μ *
      (Real.cos (L.θ + L.β) : ℂ) * Complex.sin (μ * (Real.pi : ℂ))
    set t2 : ℂ := ((sigmaMinus L.σ * L.m : ℝ) : ℂ) / μ *
      (Real.cos (L.β - L.θ) : ℂ) * (Real.sin (2 * rho L.V (Real.pi / 2)) : ℂ)
    set t3 : ℂ := ((sigmaPlus L.σ * L.m ^ 2 * Real.pi : ℝ) : ℂ) / (2 * μ) *
      Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))
    have htri : ‖-t1 - t2 - t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := by
      calc ‖-t1 - t2 - t3‖ ≤ ‖-t1 - t2‖ + ‖t3‖ := norm_sub_le _ _
        _ ≤ (‖-t1‖ + ‖t2‖) + ‖t3‖ := by linarith [norm_sub_le (-t1) t2]
        _ = ‖t1‖ + ‖t2‖ + ‖t3‖ := by rw [norm_neg]
    calc ‖-t1 - t2 - t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := htri
      _ ≤ (sigmaPlus L.σ * |L.m|) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) +
            (|sigmaMinus L.σ| * |L.m|) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) +
            (sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
            sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
          ring
  rw [hsplit]
  calc ‖_‖ ≤ ‖characteristicFunction L μ - characteristicFunctionAsymp L μ‖ +
          ‖characteristicFunctionAsymp L μ - auxCharacteristicFunction L μ‖ := norm_add_le _ _
    _ ≤ 1 * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) +
          (sigmaPlus L.σ * |L.m| + |sigmaMinus L.σ| * |L.m| +
            sigmaPlus L.σ * L.m ^ 2 * Real.pi / 2) * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) :=
        add_le_add (hΔ μ hμ) hrem_b
    _ = C_diff * (Real.exp (|μ.im| * Real.pi) / ‖μ‖) := by
        dsimp only [C_diff]; ring

/-- Existence, reality, local uniqueness, and $O(1/|n|)$ asymptotic expansion of the eigenvalues
$\mu_n$ of $L$ for large $|n|$ (unnumbered display at `main.tex`, lines 487–492): there exist
$N_0 \in \mathbb{N}$, $r_0 > 0$, and $C > 0$ such that for every $n \in \mathbb{Z}$ with
$N_0 \le |n|$, there is a unique real eigenvalue $\mu_n \in (\mu_n^0 - r_0, \mu_n^0 + r_0)$ of $L$,
and it satisfies $|\mu_n - \mu_n^0| \le C / |n|$. -/
theorem eigenvalue_exists_unique_and_asymp (L : DiscontinuousDiracProblem) :
    ∃ (N₀ : ℕ) (r₀ C : ℝ), 0 < r₀ ∧ 0 < C ∧ ∀ n : ℤ, (N₀ : ℤ) ≤ |n| →
      ∃! μ : ℝ, |μ - unperturbedEigenvalue L n| < r₀ ∧ IsEigenvalue L (μ : ℂ) ∧
        |μ - unperturbedEigenvalue L n| ≤ C / |(n : ℝ)| := by
  obtain ⟨r₀, c₀, hr₀_pos, hr₀_le, hc₀_pos, hΔ₀_low⟩ := auxCharacteristicFunction_lower_bound L
  obtain ⟨R₁, C_diff, hR₁_pos, hCdiff_pos, hΔ_diff⟩ := characteristicFunction_sub_aux_bound L
  let C₁ : ℝ := C_diff * Real.exp (Real.pi / 4)
  let C : ℝ := 8 * C₁ / c₀
  have hC₁_pos : 0 < C₁ := mul_pos hCdiff_pos (Real.exp_pos _)
  have hC_pos : 0 < C := div_pos (by positivity) hc₀_pos
  have hshift_b : ∀ n : ℤ, |unperturbedEigenvalue L n - (n : ℝ)| ≤
      |L.β - L.θ| / Real.pi + 1 := by
    intro n
    dsimp only [unperturbedEigenvalue]
    have h1 : (n : ℝ) - (L.β - L.θ) / Real.pi +
        ((-1 : ℝ) ^ n / Real.pi) * Real.arcsin (gammaParam L) - (n : ℝ) =
        -((L.β - L.θ) / Real.pi) + ((-1 : ℝ) ^ n / Real.pi) * Real.arcsin (gammaParam L) := by
      ring
    rw [h1]
    have harc : |Real.arcsin (gammaParam L)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    calc _ ≤ |-((L.β - L.θ) / Real.pi)| +
            |((-1 : ℝ) ^ n / Real.pi) * Real.arcsin (gammaParam L)| := abs_add_le _ _
      _ = |L.β - L.θ| / Real.pi + |Real.arcsin (gammaParam L)| / Real.pi := by
          rw [abs_neg, abs_div, abs_mul, abs_div, abs_zpow, abs_neg, abs_one, one_zpow, one_div,
            abs_of_pos Real.pi_pos, inv_mul_eq_div]
      _ ≤ |L.β - L.θ| / Real.pi + (Real.pi / 2) / Real.pi := by
          gcongr
      _ ≤ |L.β - L.θ| / Real.pi + 1 := by
          have : (Real.pi / 2) / Real.pi = 1 / 2 := by field_simp [Real.pi_ne_zero]
          linarith
  let B₀ : ℝ := 2 * (|L.β - L.θ| / Real.pi + 2) + 4 * R₁ + C / r₀ + 2
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B₀
  refine ⟨N₀, r₀, C, hr₀_pos, hC_pos, fun n hn ↦ ?_⟩
  have hn_ge : B₀ < |(n : ℝ)| := by
    have h1 : (N₀ : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
    linarith
  have hn_pos : 0 < |(n : ℝ)| := lt_trans hB₀_pos hn_ge
  let μ₀ : ℝ := unperturbedEigenvalue L n
  have hμ₀_ge : |(n : ℝ)| / 2 ≤ |μ₀| := by
    have h := abs_sub_abs_le_abs_sub (n : ℝ) μ₀
    rw [abs_sub_comm] at h
    have hsb := hshift_b n
    have h1 : 2 * (|L.β - L.θ| / Real.pi + 2) ≤ B₀ := by
      dsimp only [B₀]
      have hCr : 0 ≤ C / r₀ := div_nonneg hC_pos.le hr₀_pos.le
      linarith [hR₁_pos.le, hCr]
    linarith
  let r_n : ℝ := C / |(n : ℝ)|
  have hrn_pos : 0 < r_n := div_pos hC_pos hn_pos
  have hrn_le : r_n ≤ r₀ := by
    dsimp only [r_n]
    rw [div_le_iff₀ hn_pos]
    have h1 : C / r₀ < |(n : ℝ)| := by
      have h_le : C / r₀ ≤ B₀ := by
        dsimp only [B₀]
        have h_ang : 0 ≤ 2 * (|L.β - L.θ| / Real.pi + 2) := by positivity
        linarith [hR₁_pos.le, h_ang]
      linarith
    have h2 : C < |(n : ℝ)| * r₀ := (div_lt_iff₀ hr₀_pos).mp h1
    linarith
  have hrouche_bound : ∀ {r : ℝ}, r_n ≤ r → r ≤ r₀ →
      ∀ z ∈ sphere (μ₀ : ℂ) r,
        ‖characteristicFunction L z - auxCharacteristicFunction L z‖ <
          ‖auxCharacteristicFunction L z‖ := by
    intro r hrrn hrr₀ z hz
    rw [mem_sphere_iff_norm] at hz
    have hr_pos : 0 < r := lt_of_lt_of_le hrn_pos hrrn
    have hz_norm : R₁ ≤ ‖z‖ := by
      have h1 : ‖(μ₀ : ℂ)‖ - ‖z - (μ₀ : ℂ)‖ ≤ ‖z‖ := by
        have h' := norm_sub_norm_le (μ₀ : ℂ) z
        rw [norm_sub_rev (μ₀ : ℂ) z] at h'
        linarith
      rw [Complex.norm_real, Real.norm_eq_abs, hz] at h1
      have hr14 : r ≤ 1 / 4 := le_trans hrr₀ hr₀_le
      have hR₁_b : 4 * R₁ ≤ B₀ := by
        dsimp only [B₀]
        have h_ang : 0 ≤ 2 * (|L.β - L.θ| / Real.pi + 2) := by positivity
        have hCr : 0 ≤ C / r₀ := div_nonneg hC_pos.le hr₀_pos.le
        linarith
      have h_half : 2 * R₁ ≤ |μ₀| := by linarith only [hn_ge, hμ₀_ge, hR₁_b]
      have h_b2 : 2 ≤ B₀ := by
        dsimp only [B₀]
        have h_ang : 0 ≤ 2 * (|L.β - L.θ| / Real.pi + 2) := by positivity
        have hCr : 0 ≤ C / r₀ := div_nonneg hC_pos.le hr₀_pos.le
        linarith only [hR₁_pos.le, h_ang, hCr]
      have h_mu_ge1 : 1 ≤ |μ₀| := by linarith only [hn_ge, hμ₀_ge, h_b2]
      rcases le_or_gt (1 / 4) R₁ with hR1_ge | hR1_lt
      · linarith only [h1, hr14, h_half, hR1_ge]
      · linarith only [h1, hr14, h_mu_ge1, hR1_lt]
    have hzim : |z.im| ≤ 1 / 4 := by
      have h1 : |z.im| = |(z - (μ₀ : ℂ)).im| := by simp
      rw [h1]
      exact le_trans (Complex.abs_im_le_norm _) (by rw [hz]; exact le_trans hrr₀ hr₀_le)
    have hdiff := hΔ_diff z hz_norm
    have hlow := hΔ₀_low n hr_pos.le hrr₀ z (mem_sphere_iff_norm.mpr hz)
    have hz_quarter : |(n : ℝ)| / 4 ≤ ‖z‖ := by
      have h1 : ‖(μ₀ : ℂ)‖ - ‖z - (μ₀ : ℂ)‖ ≤ ‖z‖ := by
        have h' := norm_sub_norm_le (μ₀ : ℂ) z
        rw [norm_sub_rev (μ₀ : ℂ) z] at h'
        linarith
      rw [Complex.norm_real, Real.norm_eq_abs, hz] at h1
      have hr14 : r ≤ 1 / 4 := le_trans hrr₀ hr₀_le
      have h2_b : 2 ≤ |(n : ℝ)| := by
        have h_ang : 0 ≤ 2 * (|L.β - L.θ| / Real.pi + 2) := by positivity
        have hCr : 0 ≤ C / r₀ := div_nonneg hC_pos.le hr₀_pos.le
        have hB2 : 2 ≤ B₀ := by dsimp only [B₀]; linarith [hR₁_pos.le, h_ang, hCr]
        linarith
      linarith [h1, hr14, hμ₀_ge, h2_b]
    have hz_quarter_pos : 0 < |(n : ℝ)| / 4 := by linarith
    have hzim_pi : |z.im| * Real.pi ≤ Real.pi / 4 := by
      have := mul_le_mul_of_nonneg_right hzim Real.pi_pos.le
      linarith
    calc ‖characteristicFunction L z - auxCharacteristicFunction L z‖
        ≤ C_diff * (Real.exp (|z.im| * Real.pi) / ‖z‖) := hdiff
      _ ≤ C_diff * (Real.exp (Real.pi / 4) / (|(n : ℝ)| / 4)) := by
          gcongr
      _ = 4 * C₁ / |(n : ℝ)| := by dsimp only [C₁]; ring
      _ < c₀ * r_n := by
          dsimp only [r_n, C]
          have hmul : c₀ * (8 * C₁ / c₀ / |(n : ℝ)|) = 8 * C₁ / |(n : ℝ)| := by
            field_simp [hc₀_pos.ne', hn_pos.ne']
          rw [hmul]
          exact div_lt_div_of_pos_right (by linarith) hn_pos
      _ ≤ c₀ * r := mul_le_mul_of_nonneg_left hrrn hc₀_pos.le
      _ ≤ ‖auxCharacteristicFunction L z‖ := hlow
  have hf_an : AnalyticOnNhd ℂ (auxCharacteristicFunction L) (closedBall (μ₀ : ℂ) r_n) :=
    ((differentiable_auxCharacteristicFunction L).differentiableOn).analyticOnNhd isOpen_univ
      |>.mono (subset_univ _)
  have hg_an : AnalyticOnNhd ℂ
      (fun z ↦ characteristicFunction L z - auxCharacteristicFunction L z)
      (closedBall (μ₀ : ℂ) r_n) :=
    (((differentiable_characteristicFunction L).sub
      (differentiable_auxCharacteristicFunction L)).differentiableOn).analyticOnNhd isOpen_univ
      |>.mono (subset_univ _)
  have hex_z : ∃ z ∈ ball (μ₀ : ℂ) r_n, characteristicFunction L z = 0 := by
    have hiff := TauCeti.rouche_add_exists_eq_zero_iff hf_an hg_an
      (fun z hz ↦ hrouche_bound le_rfl hrn_le z hz)
    have heq_f : ∀ z, auxCharacteristicFunction L z +
        (characteristicFunction L z - auxCharacteristicFunction L z) =
        characteristicFunction L z := fun z ↦ by ring
    simp only [heq_f] at hiff
    exact hiff.mp ⟨(μ₀ : ℂ), mem_ball_self hrn_pos,
      auxCharacteristicFunction_unperturbedEigenvalue L n⟩
  obtain ⟨z₀, hz₀_ball, hz₀_zero⟩ := hex_z
  have hz₀_eig : IsEigenvalue L z₀ :=
    (characteristicFunction_eq_zero_iff_isEigenvalue L z₀).mp hz₀_zero
  have hz₀_im : z₀.im = 0 := isEigenvalue_im_eq_zero L hz₀_eig
  have hz₀_eq : (z₀.re : ℂ) = z₀ := Complex.ext rfl hz₀_im.symm
  refine ⟨z₀.re, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_ball_iff_norm, ← hz₀_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hz₀_ball
    exact lt_of_lt_of_le hz₀_ball hrn_le
  · rwa [hz₀_eq]
  · rw [mem_ball_iff_norm, ← hz₀_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hz₀_ball
    exact hz₀_ball.le
  · intro μ' ⟨hμ'_r₀, hμ'_eig, _⟩
    have hf_an0 : AnalyticOnNhd ℂ (auxCharacteristicFunction L) (closedBall (μ₀ : ℂ) r₀) :=
      ((differentiable_auxCharacteristicFunction L).differentiableOn).analyticOnNhd isOpen_univ
        |>.mono (subset_univ _)
    have hg_an0 : AnalyticOnNhd ℂ
        (fun z ↦ characteristicFunction L z - auxCharacteristicFunction L z)
        (closedBall (μ₀ : ℂ) r₀) :=
      (((differentiable_characteristicFunction L).sub
        (differentiable_auxCharacteristicFunction L)).differentiableOn).analyticOnNhd isOpen_univ
        |>.mono (subset_univ _)
    have hcount := TauCeti.rouche_add hf_an0 hg_an0
      (fun z hz ↦ hrouche_bound hrn_le le_rfl z hz)
    have hsum : (fun w ↦ auxCharacteristicFunction L w +
        (characteristicFunction L w - auxCharacteristicFunction L w)) =
        characteristicFunction L := by ext w; ring
    rw [hsum] at hcount
    have hat_Δ₀ : AnalyticAt ℂ (auxCharacteristicFunction L) (μ₀ : ℂ) :=
      (differentiable_auxCharacteristicFunction L).analyticAt _
    have hderiv_Δ₀ : deriv (auxCharacteristicFunction L) (μ₀ : ℂ) ≠ 0 := by
      have hd : HasDerivAt (auxCharacteristicFunction L)
          ((sigmaPlus L.σ : ℂ) *
            Complex.cos ((μ₀ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) *
            (Real.pi : ℂ)) (μ₀ : ℂ) := by
        rw [show auxCharacteristicFunction L = fun w ↦ (sigmaPlus L.σ : ℂ) *
            Complex.sin (w * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
            (sigmaMinus L.σ : ℂ) *
              Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) from rfl]
        have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))
            (Real.pi : ℂ) (μ₀ : ℂ) := by
          simpa using (((hasDerivAt_id (μ₀ : ℂ)).mul_const (Real.pi : ℂ)).sub_const
            (L.θ : ℂ)).add_const (L.β : ℂ)
        convert ((h1.csin).const_mul (sigmaPlus L.σ : ℂ)).add_const _ using 1
        ring
      rw [hd.deriv]
      have hcos_ne : Complex.cos ((μ₀ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) ≠ 0 := by
        intro hc0
        have hs0 := auxCharacteristicFunction_unperturbedEigenvalue L n
        dsimp only [auxCharacteristicFunction] at hs0
        have hsc1 := Complex.sin_sq_add_cos_sq
          ((μ₀ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))
        rw [hc0] at hsc1
        have hsin_sq : Complex.sin ((μ₀ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) ^ 2 = 1 := by
          linear_combination hsc1
        have harg_r : ((μ₀ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) =
            ((μ₀ * Real.pi - L.θ + L.β : ℝ) : ℂ) := by push_cast; ring
        rw [harg_r, ← Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          Complex.ofReal_inj] at hsin_sq
        have hsin_eq : (sigmaPlus L.σ : ℂ) *
            ((Real.sin (μ₀ * Real.pi - L.θ + L.β) : ℝ) : ℂ) =
            -(sigmaMinus L.σ : ℂ) *
              Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) := by
          rw [harg_r, ← Complex.ofReal_sin] at hs0
          linear_combination hs0
        rw [← Complex.ofReal_sin, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, Complex.ofReal_inj] at hsin_eq
        have hsin_val : Real.sin (μ₀ * Real.pi - L.θ + L.β) = gammaParam L := by
          dsimp only [gammaParam]
          have hsp : sigmaPlus L.σ ≠ 0 := sigmaPlus_ne_zero L.hσ
          field_simp [hsp]
          linarith
        rw [hsin_val] at hsin_sq
        have hγ := abs_gammaParam_lt_one L
        nlinarith [sq_abs (gammaParam L), abs_nonneg (gammaParam L)]
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sigmaPlus_ne_zero L.hσ))
        hcos_ne) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hord_μ₀ : analyticOrderNatAt (auxCharacteristicFunction L) (μ₀ : ℂ) = 1 := by
      have hord1 := hat_Δ₀.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (auxCharacteristicFunction_unperturbedEigenvalue L n) hderiv_Δ₀
      have hne_top : analyticOrderAt (auxCharacteristicFunction L) (μ₀ : ℂ) ≠ ⊤ := by
        rw [hord1]; exact ENat.natCast_ne_top 1
      have hcast := Nat.cast_analyticOrderNatAt hne_top
      rw [hord1] at hcast
      exact Nat.cast_inj.mp hcast
    classical
    have hΔ₀_order1 : (∑ᶠ z ∈ ball (μ₀ : ℂ) r₀,
        analyticOrderNatAt (auxCharacteristicFunction L) z) = 1 := by
      have hsupp : Function.support
          ((ball (μ₀ : ℂ) r₀).indicator (analyticOrderNatAt (auxCharacteristicFunction L))) =
          {(μ₀ : ℂ)} := by
        ext z
        simp only [Function.mem_support, ne_eq, Set.indicator_apply_eq_zero, not_forall,
          mem_singleton_iff]
        constructor
        · rintro ⟨hzb, hord⟩
          have hz0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hord
          by_contra hne
          have hr_pos : 0 < ‖z - (μ₀ : ℂ)‖ := norm_sub_pos_iff.mpr hne
          rw [mem_ball_iff_norm] at hzb
          have hlow := hΔ₀_low n hr_pos.le hzb.le z (mem_sphere_iff_norm.mpr rfl)
          rw [hz0, norm_zero] at hlow
          linarith [mul_pos hc₀_pos hr_pos]
        · rintro rfl
          refine ⟨mem_ball_self hr₀_pos, ?_⟩
          rw [hord_μ₀]; exact one_ne_zero
      rw [finsum_mem_def]
      have h1 : (∑ᶠ z, (ball (μ₀ : ℂ) r₀).indicator
            (analyticOrderNatAt (auxCharacteristicFunction L)) z) =
          ∑ z ∈ ({(μ₀ : ℂ)} : Finset ℂ), (ball (μ₀ : ℂ) r₀).indicator
            (analyticOrderNatAt (auxCharacteristicFunction L)) z := by
        apply finsum_eq_sum_of_support_subset
        rw [hsupp]
        simp
      rw [h1, Finset.sum_singleton, Set.indicator_of_mem (mem_ball_self hr₀_pos), hord_μ₀]
    have hΔ_order1 : (∑ᶠ z ∈ ball (μ₀ : ℂ) r₀,
        analyticOrderNatAt (characteristicFunction L) z) = 1 := by
      rw [← hcount, hΔ₀_order1]
    have hΔ_an0 : AnalyticOnNhd ℂ (characteristicFunction L) (closedBall (μ₀ : ℂ) r₀) :=
      ((differentiable_characteristicFunction L).differentiableOn).analyticOnNhd isOpen_univ
        |>.mono (subset_univ _)
    have hΔ_nonvanish : ∃ a ∈ closedBall (μ₀ : ℂ) r₀, characteristicFunction L a ≠ 0 := by
      let a : ℂ := (μ₀ : ℂ) + (r₀ : ℂ)
      have ha_sph : a ∈ sphere (μ₀ : ℂ) r₀ := by
        rw [mem_sphere_iff_norm]
        dsimp only [a]
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      refine ⟨a, sphere_subset_closedBall ha_sph, ?_⟩
      intro ha0
      have hstrict := hrouche_bound hrn_le le_rfl a ha_sph
      rw [ha0, zero_sub, norm_neg] at hstrict
      exact lt_irrefl _ hstrict
    obtain ⟨a, ha_cb, ha_ne⟩ := hΔ_nonvanish
    obtain ⟨S, hS_mem, hS_sum⟩ :=
      hΔ_an0.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cb ha_ne
    rw [hΔ_order1] at hS_sum
    have hpos_ord : ∀ z ∈ S, 1 ≤ analyticOrderNatAt (characteristicFunction L) z := by
      intro z hzS
      obtain ⟨hz_ball, hz_zero⟩ := (hS_mem z).mp hzS
      have hz_cb : z ∈ closedBall (μ₀ : ℂ) r₀ := ball_subset_closedBall hz_ball
      have hat := hΔ_an0 z hz_cb
      have hata := hΔ_an0 a ha_cb
      have hne_top : analyticOrderAt (characteristicFunction L) z ≠ ⊤ :=
        hΔ_an0.analyticOrderAt_ne_top_of_isPreconnected
          (convex_closedBall (μ₀ : ℂ) r₀).isPreconnected ha_cb hz_cb
          (hata.analyticOrderAt_eq_zero.mpr ha_ne ▸ ENat.zero_ne_top)
      have hne_zero : analyticOrderAt (characteristicFunction L) z ≠ 0 :=
        hat.analyticOrderAt_ne_zero.mpr hz_zero
      have hcast := Nat.cast_analyticOrderNatAt hne_top
      have hnat_ne : analyticOrderNatAt (characteristicFunction L) z ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at hcast
        exact hne_zero hcast.symm
      omega
    have hcard : S.card ≤ 1 := by
      have hle : ∑ _z ∈ S, 1 ≤ ∑ z ∈ S, analyticOrderNatAt (characteristicFunction L) z :=
        Finset.sum_le_sum hpos_ord
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← hS_sum] at hle
      exact hle
    have hμ'_ball : (μ' : ℂ) ∈ ball (μ₀ : ℂ) r₀ := by
      rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hμ'_r₀
    have hz₀_ball0 : z₀ ∈ ball (μ₀ : ℂ) r₀ := by
      rw [mem_ball_iff_norm] at hz₀_ball ⊢
      exact lt_of_lt_of_le hz₀_ball hrn_le
    have hμ'_in_S : (μ' : ℂ) ∈ S :=
      (hS_mem (μ' : ℂ)).mpr ⟨hμ'_ball,
        (characteristicFunction_eq_zero_iff_isEigenvalue L (μ' : ℂ)).mpr hμ'_eig⟩
    have hz₀_in_S : z₀ ∈ S := (hS_mem z₀).mpr ⟨hz₀_ball0, hz₀_zero⟩
    have heq_c : (μ' : ℂ) = z₀ := Finset.card_le_one.mp hcard (μ' : ℂ) hμ'_in_S z₀ hz₀_in_S
    exact congrArg Complex.re heq_c

end

end Papers.arxiv_2503_01403
