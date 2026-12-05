module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OscillatoryBounds
public import Papers.arxiv_2508_04520.OscillatoryContinuity
public import Papers.arxiv_2508_04520.OscillatoryRegion

import PaperLib.Analysis.SpecialFunctions.GaussianMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Oscillatory Asymptotic Expansion and Error Bound (Theorem 2)

Formalizes the asymptotic expansion of `oscIPlus n α β γ` (`\label{Eq:I2juer}`), the remainder
`oscErrorPlus` (`\label{Eq:epsilon+}`), Lemma 11 (`norm_oscErrorPlus_le`), and Theorem 2
(`\label{Th:C2}`, repaired `\label{Eq:PnC2}` with the `- sin` phase combination) together with
an unconditional non-vacuity witness under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Oscillatory Remainder `oscErrorPlus` and Phase Constants -/

/-- Oscillatory remainder `ε_p^+(n, α, β)` (`\label{Eq:epsilon+}`, line 1630). -/
def oscErrorPlus (n : ℕ) (α β γ : ℝ) (p : ℕ) : ℂ :=
  -(((Real.sqrt (n : ℝ) : ℂ) * (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) /
      (4 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * γ) *
        (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
        (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ))) *
    ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
      oscRemainderKernel α β γ p u

theorem oscErrorPlus_def (n : ℕ) (α β γ : ℝ) (p : ℕ) :
    oscErrorPlus n α β γ p =
      -(((Real.sqrt (n : ℝ) : ℂ) * (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) /
          (4 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * γ) *
            (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
            (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ))) *
        ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
          oscRemainderKernel α β γ p u := by
  rfl

/-- Oscillatory frequency parameter `N = (α + β + 1) / 2 + n` (`\label{Th:C2}`). -/
def oscN (n : ℕ) (α β : ℝ) : ℝ := (α + β + 1) / 2 + (n : ℝ)

theorem oscN_def (n : ℕ) (α β : ℝ) : oscN n α β = (α + β + 1) / 2 + (n : ℝ) := by rfl

/-- Oscillatory phase shift `κ = -(α / 2 + 1 / 4) * π` (`\label{Th:C2}`). -/
def oscKappa (α : ℝ) : ℝ := -(α / 2 + 1 / 4) * Real.pi

theorem oscKappa_def (α : ℝ) : oscKappa α = -(α / 2 + 1 / 4) * Real.pi := by rfl

/-- Real oscillatory error term `ε_p(n, α, β) = Re(ε_p^+(n, α, β) * exp(i(Nγ + κ)))`. -/
def oscError (n : ℕ) (α β γ : ℝ) (p : ℕ) : ℝ :=
  (oscErrorPlus n α β γ p *
    Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re

theorem oscError_def (n : ℕ) (α β γ : ℝ) (p : ℕ) :
    oscError n α β γ p =
      (oscErrorPlus n α β γ p *
        Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re := by
  rfl

/-- Asymptotic error coefficient `\hat c_p` for Case 2 (`\label{Th:C2}`). -/
def oscCHat (n : ℕ) (α β γ : ℝ) (p : ℕ) : ℝ :=
  |(asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) *
      Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re| +
    oscCPlus α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ)

theorem oscCHat_def (n : ℕ) (α β γ : ℝ) (p : ℕ) :
    oscCHat n α β γ p =
      |(asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) *
          Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re| +
        oscCPlus α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ) := by
  rfl

/-! ### Section 2: Polar Identities and Integrability of the Remainder Kernel -/

private lemma one_sub_cexp_I_eq {γ : ℝ} :
    1 - Complex.exp (Complex.I * (γ : ℂ)) =
      ((2 * Real.sin (γ / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((γ / 2 - Real.pi / 2 : ℝ) : ℂ)) := by
  rw [mul_comm Complex.I (γ : ℂ), mul_comm Complex.I ((γ / 2 - Real.pi / 2 : ℝ) : ℂ)]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
      Real.cos_sub_pi_div_two]
    have hcos : Real.cos γ = 1 - 2 * Real.sin (γ / 2) ^ 2 := by
      have := Real.cos_two_mul (γ / 2)
      rw [show 2 * (γ / 2) = γ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (γ / 2)]
    linarith
  · simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
      Real.sin_sub_pi_div_two]
    have hsin : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
      simpa [show 2 * (γ / 2) = γ by ring] using Real.sin_two_mul (γ / 2)
    linarith

private lemma cexp_I_add_one_eq {γ : ℝ} :
    Complex.exp (Complex.I * (γ : ℂ)) + 1 =
      ((2 * Real.cos (γ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) := by
  rw [mul_comm Complex.I (γ : ℂ), mul_comm Complex.I ((γ / 2 : ℝ) : ℂ)]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 - 1 := by
      simpa [show 2 * (γ / 2) = γ by ring] using Real.cos_two_mul (γ / 2)
    linarith
  · simp only [Complex.add_im, Complex.one_im, add_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
      simpa [show 2 * (γ / 2) = γ by ring] using Real.sin_two_mul (γ / 2)
    linarith

private lemma cexp_two_mul_I_sub_one_eq {γ : ℝ} :
    Complex.exp (2 * Complex.I * (γ : ℂ)) - 1 =
      ((2 * Real.sin γ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((γ + Real.pi / 2 : ℝ) : ℂ)) := by
  rw [show 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    mul_comm Complex.I ((γ + Real.pi / 2 : ℝ) : ℂ)]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
      Real.cos_add_pi_div_two]
    have hcos : Real.cos (2 * γ) = 1 - 2 * Real.sin γ ^ 2 := by
      linarith [Real.cos_two_mul γ, Real.sin_sq_add_cos_sq γ]
    linarith
  · simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
      Real.sin_add_pi_div_two]
    rw [Real.sin_two_mul]

private lemma cpow_ofReal_mul_cexp_I {r θ a : ℝ} (hr : 0 < r)
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (a : ℂ) =
      ((r ^ a : ℝ) : ℂ) * Complex.exp (Complex.I * ((a * θ : ℝ) : ℂ)) := by
  have hne : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have h_eq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp ((Real.log r : ℂ) + Complex.I * (θ : ℂ)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have him : ((Real.log r : ℂ) + Complex.I * (θ : ℂ)).im = θ := by simp
  have him1 : -Real.pi < ((Real.log r : ℂ) + Complex.I * (θ : ℂ)).im := by
    rw [him]; exact hθ1
  have him2 : ((Real.log r : ℂ) + Complex.I * (θ : ℂ)).im ≤ Real.pi := by
    rw [him]; exact hθ2
  rw [Complex.cpow_def_of_ne_zero hne, h_eq, Complex.log_exp him1 him2,
    add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hr]
  congr 2; push_cast; ring

private lemma osc_polar_factors_ne_zero {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    1 - Complex.exp (Complex.I * (γ : ℂ)) ≠ 0 ∧
      Complex.exp (Complex.I * (γ : ℂ)) + 1 ≠ 0 ∧
      Complex.exp (2 * Complex.I * (γ : ℂ)) - 1 ≠ 0 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hsin_half : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_half : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [one_sub_cexp_I_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  · rw [cexp_I_add_one_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  · rw [cexp_two_mul_I_sub_one_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)

private lemma norm_cpow_ofReal_eq {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * (r : ℂ)).re = Real.log ‖z‖ * r := by
    simp [Complex.mul_re, Complex.log_re]
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

theorem integrable_cexp_pow_mul_oscRemainderKernel {n : ℕ} (hn : 1 ≤ n)
    {α β γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
        oscRemainderKernel α β γ p u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdom : Integrable (fun u : ℝ ↦
      oscCPlus α β γ p * (Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p))) :=
    (Real.integrable_exp_neg_mul_sq_mul_pow hn_pos (2 * p)).const_mul _
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
        oscRemainderKernel α β γ p u) :=
    ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p))).mul
      (continuous_oscRemainderKernel α β hγ0 hγπ hβ hβα hα0 p)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hexp_norm : ‖Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2)‖ = Real.exp (-(n : ℝ) * u ^ 2) := by
    rw [show -(n : ℂ) * (u : ℂ) ^ 2 = ((-(n : ℝ) * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  have hu_norm : ‖(u : ℂ) ^ (2 * p)‖ = u ^ (2 * p) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  rw [norm_mul, norm_mul, hexp_norm, hu_norm]
  have hker := norm_oscRemainderKernel_le hγ0 hγπ hβ hβα hα0 p u
  have hnn : 0 ≤ Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p) := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg u) p
  exact (mul_le_mul_of_nonneg_left hker hnn).trans_eq (mul_comm _ _)

/-- Convergence of the `ε`-truncated integral to `oscErrorPlus` as `ε → 0⁺`
(`\label{Eq:epsilon+}`). -/
theorem tendsto_oscErrorPlus_eps {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    Tendsto (fun ε : ℝ ↦
      -(((Real.sqrt (n : ℝ) : ℂ) * (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) /
          (4 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * γ) *
            (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
            (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ))) *
        ∫ u in (-Real.sqrt (-Real.log ε) / 2)..(Real.sqrt (-Real.log ε) / 2),
          Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
            oscRemainderKernel α β γ p u)
      (𝓝[>] 0) (𝓝 (oscErrorPlus n α β γ p)) := by
  have hint := integrable_cexp_pow_mul_oscRemainderKernel hn hγ0 hγπ hβ hβα hα0 p
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have htop : Tendsto (fun ε : ℝ ↦ Real.sqrt (-Real.log ε) / 2) (𝓝[>] 0) atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      (Real.tendsto_sqrt_atTop.comp hlog)
  have hbot : Tendsto (fun ε : ℝ ↦ -Real.sqrt (-Real.log ε) / 2) (𝓝[>] 0) atBot :=
    (tendsto_neg_atTop_atBot.comp htop).congr fun ε ↦ by dsimp; ring
  have hind := MeasureTheory.intervalIntegral_tendsto_integral hint hbot htop
  rw [oscErrorPlus_def]
  exact hind.const_mul _

/-! ### Section 3: Steepest-Descent Expansion (`\label{Eq:I2juer}`) and Lemma 11 -/

private lemma integrable_sum_cexp_pow {n : ℕ} (hn : 0 < (n : ℝ)) (c : ℕ → ℂ) :
    ∀ m : ℕ, Integrable (fun u : ℝ ↦
      ∑ k ∈ Finset.range m,
        (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * c k)
  | 0 => by simp
  | m + 1 => by
    simp only [Finset.sum_range_succ]
    have hm : Integrable (fun u : ℝ ↦
        (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ m) * c m) := by
      simpa only [Complex.ofReal_natCast] using
        (Real.integrable_cexp_neg_mul_sq_mul_pow hn m).mul_const (c m)
    exact (integrable_sum_cexp_pow hn c m).add hm

private lemma integral_sum_cexp_pow {n : ℕ} (hn : 0 < (n : ℝ)) (c : ℕ → ℂ) :
    ∀ m : ℕ,
      (∫ u : ℝ, ∑ k ∈ Finset.range m,
          (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * c k) =
        ∑ k ∈ Finset.range m,
          (∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * c k
  | 0 => by simp
  | m + 1 => by
    simp only [Finset.sum_range_succ]
    have hm : Integrable (fun u : ℝ ↦
        (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ m) * c m) := by
      simpa only [Complex.ofReal_natCast] using
        (Real.integrable_cexp_neg_mul_sq_mul_pow hn m).mul_const (c m)
    rw [MeasureTheory.integral_add (integrable_sum_cexp_pow hn c m) hm,
      integral_sum_cexp_pow hn c m, MeasureTheory.integral_mul_const]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ p : ℕ, ∑ k ∈ Finset.range (2 * p), f k = ∑ j ∈ Finset.range p, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | p + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f p, Finset.sum_range_succ, add_assoc]

/-- Asymptotic expansion of `oscIPlus n α β γ` (`\label{Eq:I2juer}`, line 1163). -/
theorem oscIPlus_eq_expansion {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    oscIPlus n α β γ =
      ((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
          (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
          (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
          Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
        ((2 : ℂ) ^ n * ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) *
        ((∑ j ∈ Finset.range p,
            asymptoticCoeff α β j (Complex.exp (Complex.I * γ)) / (n : ℂ) ^ j) +
          oscErrorPlus n α β γ p) := by
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨h1e_ne, he1_ne, he2_ne⟩ := osc_polar_factors_ne_zero hγ0 hγπ
  have hc1_ne : (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1e_ne)
  have hc2_ne : (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl he1_ne)
  have hs_ne : (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl he2_ne)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  have hsq_np : Real.sqrt ((n : ℝ) * Real.pi) = Real.sqrt (n : ℝ) * Real.sqrt Real.pi :=
    Real.sqrt_mul hn_pos.le Real.pi
  have hsq_n_ne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let K : ℕ → ℂ := fun k ↦
    oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (k + 1))
  have hint_sum := integrable_sum_cexp_pow hn_pos K (2 * p)
  have hint_rem := integrable_cexp_pow_mul_oscRemainderKernel hn hγ0 hγπ hβ hβα hα0 p
  have h_integrand :
      (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))) =
        fun u : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∑ k ∈ Finset.range (2 * p),
              (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * K k) +
            Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
              oscRemainderKernel α β γ p u) := by
    ext u
    rw [oscAmplitude_div_deriv_oscW_eq_keyhole α β hγ0 hγπ hα hα0 hβ hβ0 u,
      oscKeyholeIntegral_div_sub_eq_sum α β hγ0 hγπ hα hα0 hβ hβ0 p u]
    have hmul_sum :
        Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (∑ k ∈ Finset.range (2 * p), (u : ℂ) ^ k * K k) =
          ∑ k ∈ Finset.range (2 * p),
            (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * K k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp [K] at hmul_sum ⊢
    rw [mul_left_comm (Complex.exp _), mul_add, hmul_sum]
    ring
  have h_int_eq :
      (∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∑ j ∈ Finset.range p,
              ((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) /
                (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) * K (2 * j)) +
            ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
              oscRemainderKernel α β γ p u) := by
    rw [h_integrand, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hint_sum hint_rem, integral_sum_cexp_pow hn_pos K (2 * p),
      sum_range_two_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hodd : ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j + 1) = 0 := by
      simpa only [Complex.ofReal_natCast] using
        Real.integral_cexp_neg_mul_sq_mul_pow_odd (n : ℝ) j
    have heven : ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j) =
        (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using
        Real.integral_cexp_neg_mul_sq_mul_pow_even hn_pos j
    rw [hodd, zero_mul, add_zero, heven]
  have h_term : ∀ j : ℕ,
      ((-1 : ℂ) ^ n * Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
          ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) /
              (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) * K (2 * j))) =
        ((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
            (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
            (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
            Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
          ((2 : ℂ) ^ n * ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
            (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) *
          (asymptoticCoeff α β j (Complex.exp (Complex.I * γ)) / (n : ℂ) ^ j) := by
    intro j
    have hcoeff := asymptoticCoeff_exp_I_eq_keyhole α β hγ0 hγπ hα hα0 hβ hβ0 j
    have hKj : K (2 * j) =
        oscKeyholeIntegral γ (fun z ↦ oscAmplitude α β γ z / (oscW γ z) ^ (2 * j + 1)) := rfl
    rw [← hcoeff, ← hKj]
    have hnr : (n : ℝ) ^ ((j : ℝ) + 1 / 2) = (n : ℝ) ^ j * Real.sqrt (n : ℝ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hpi_sq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      norm_cast; exact Real.sq_sqrt Real.pi_pos.le
    rw [hnr, hpi3, hsq_np]
    push_cast
    rw [pow_succ (2 : ℂ) n]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpi_ne, Complex.I_ne_zero, hsq_n_ne, hsq_pi_ne, Complex.exp_ne_zero,
      hc1_ne, hc2_ne, hs_ne, hn_ne]
    rw [Complex.I_sq, hpi_sq]
    ring
  have h_err :
      ((-1 : ℂ) ^ n * Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
          ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
              oscRemainderKernel α β γ p u) =
        ((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
            (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
            (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
            Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
          ((2 : ℂ) ^ n * ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
            (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) *
          oscErrorPlus n α β γ p := by
    have hpi_sq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      norm_cast; exact Real.sq_sqrt Real.pi_pos.le
    rw [oscErrorPlus_def, hpi3, hsq_np]
    push_cast
    rw [pow_succ (2 : ℂ) n]
    field_simp [hpi_ne, Complex.I_ne_zero, hsq_n_ne, hsq_pi_ne, Complex.exp_ne_zero,
      hc1_ne, hc2_ne, hs_ne]
    rw [Complex.I_sq, hpi_sq]
    ring
  rw [oscIPlus_def, h_int_eq, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ h_term j, h_err]

/-- **Lemma 11** (lines 1615–1636): explicit bound on the oscillatory remainder
`‖oscErrorPlus n α β γ p‖ ≤ oscCPlus α β γ p * Real.Gamma (p + 1 / 2) / n ^ p`. -/
theorem norm_oscErrorPlus_le {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    ‖oscErrorPlus n α β γ p‖ ≤
      oscCPlus α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨h1e_ne, he1_ne, he2_ne⟩ := osc_polar_factors_ne_zero hγ0 hγπ
  have h1e_pos : 0 < ‖1 - Complex.exp (Complex.I * γ)‖ := norm_pos_iff.mpr h1e_ne
  have he1_pos : 0 < ‖Complex.exp (Complex.I * γ) + 1‖ := norm_pos_iff.mpr he1_ne
  have hs_le : ‖(Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_ofReal_eq he2_ne,
      ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt ?_
    calc ‖Complex.exp (2 * Complex.I * γ) - 1‖
        ≤ ‖Complex.exp (2 * Complex.I * γ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          rw [show 2 * Complex.I * (γ : ℂ) = (((2 * γ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have h1e_le : ‖(1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ)‖⁻¹ ≤ 2 := by
    rw [norm_cpow_ofReal_eq h1e_ne, ← Real.rpow_neg h1e_pos.le]
    have hnorm : ‖1 - Complex.exp (Complex.I * γ)‖ ≤ 2 := by
      calc ‖1 - Complex.exp (Complex.I * γ)‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * γ)‖ := norm_sub_le _ _
        _ = 2 := by rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)).trans
      ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2))
  have he1_le : ‖(Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)‖⁻¹ ≤ 2 := by
    rw [norm_cpow_ofReal_eq he1_ne, ← Real.rpow_neg he1_pos.le]
    have hnorm : ‖Complex.exp (Complex.I * γ) + 1‖ ≤ 2 := by
      calc ‖Complex.exp (Complex.I * γ) + 1‖
          ≤ ‖Complex.exp (Complex.I * γ)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)).trans
      ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2))
  have hpi32 : Real.sqrt 2 ≤ Real.pi ^ (3 / 2 : ℝ) := by
    have hsq : (Real.sqrt 2) ^ 2 ≤ (Real.pi ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two, ← Real.rpow_natCast (Real.pi ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul Real.pi_pos.le,
        show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have h3 : (3 : ℝ) ^ 3 ≤ Real.pi ^ 3 :=
        pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 3
      linarith
    exact le_of_sq_le_sq hsq (Real.rpow_nonneg Real.pi_pos.le _)
  have hpref_le :
      ‖-(((Real.sqrt (n : ℝ) : ℂ) * (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) /
          (4 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * γ) *
            (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
            (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)))‖ ≤ Real.sqrt (n : ℝ) := by
    have hexp_norm : ‖Complex.exp (Complex.I * γ)‖ = 1 := by
      rw [mul_comm Complex.I (γ : ℂ), Complex.norm_exp_ofReal_mul_I]
    rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _), hexp_norm, mul_one]
    have hprod : ‖(Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)‖ *
        ‖(1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ)‖⁻¹ *
        ‖(Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)‖⁻¹ /
        (4 * Real.pi ^ (3 / 2 : ℝ)) ≤ 1 := by
      calc ‖(Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)‖ *
            ‖(1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ)‖⁻¹ *
            ‖(Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)‖⁻¹ /
            (4 * Real.pi ^ (3 / 2 : ℝ))
          ≤ (Real.sqrt 2 * 2 * 2) / (4 * Real.pi ^ (3 / 2 : ℝ)) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul hs_le h1e_le (by positivity) (by positivity))
                he1_le (by positivity) (by positivity)) (by positivity)
        _ = Real.sqrt 2 / Real.pi ^ (3 / 2 : ℝ) := by ring
        _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos Real.pi_pos _)).mpr hpi32
    calc Real.sqrt (n : ℝ) * ‖(Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)‖ /
          (4 * Real.pi ^ (3 / 2 : ℝ) *
            ‖(1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ)‖ *
            ‖(Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)‖)
        = Real.sqrt (n : ℝ) * (‖(Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)‖ *
            ‖(1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ)‖⁻¹ *
            ‖(Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)‖⁻¹ /
            (4 * Real.pi ^ (3 / 2 : ℝ))) := by
          have h1 : ‖(1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ)‖ ≠ 0 := by
            exact norm_ne_zero_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl h1e_ne))
          have h2 : ‖(Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ)‖ ≠ 0 := by
            exact norm_ne_zero_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl he1_ne))
          field_simp [h1, h2]
      _ ≤ Real.sqrt (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
      _ = Real.sqrt (n : ℝ) := mul_one _
  have hnorm_int :
      ‖∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
          oscRemainderKernel α β γ p u‖ ≤
        oscCPlus α β γ p * (Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ ((p : ℝ) + 1 / 2)) := by
    calc ‖∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
            oscRemainderKernel α β γ p u‖
        ≤ ∫ u : ℝ, ‖Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
            oscRemainderKernel α β γ p u‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, oscCPlus α β γ p * (Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p)) := by
          refine MeasureTheory.integral_mono
            (integrable_cexp_pow_mul_oscRemainderKernel hn hγ0 hγπ hβ hβα hα0 p).norm
            ((Real.integrable_exp_neg_mul_sq_mul_pow hn_pos (2 * p)).const_mul _) fun u ↦ ?_
          have hexp_norm :
              ‖Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2)‖ = Real.exp (-(n : ℝ) * u ^ 2) := by
            rw [show -(n : ℂ) * (u : ℂ) ^ 2 = ((-(n : ℝ) * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_exp_ofReal]
          have hu_norm : ‖(u : ℂ) ^ (2 * p)‖ = u ^ (2 * p) := by
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
          rw [norm_mul, norm_mul, hexp_norm, hu_norm]
          have hnn : 0 ≤ Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p) := by
            refine mul_nonneg (Real.exp_pos _).le ?_
            rw [pow_mul]
            exact pow_nonneg (sq_nonneg u) p
          exact (mul_le_mul_of_nonneg_left (norm_oscRemainderKernel_le hγ0 hγπ hβ hβα hα0 p u)
            hnn).trans_eq (mul_comm _ _)
      _ = oscCPlus α β γ p * (Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ ((p : ℝ) + 1 / 2)) := by
          rw [MeasureTheory.integral_const_mul, Real.integral_exp_neg_mul_sq_mul_pow_even hn_pos p]
  have hnr : (n : ℝ) ^ ((p : ℝ) + 1 / 2) = (n : ℝ) ^ p * Real.sqrt (n : ℝ) := by
    rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [oscErrorPlus_def, norm_mul]
  calc ‖-_‖ * ‖∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
          oscRemainderKernel α β γ p u‖
      ≤ Real.sqrt (n : ℝ) *
          (oscCPlus α β γ p * (Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ ((p : ℝ) + 1 / 2))) :=
        mul_le_mul hpref_le hnorm_int (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = oscCPlus α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
        rw [hnr]
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hsq_ne, (pow_pos hn_pos p).ne']

/-! ### Section 4: Error Shift, Exponential Prefactor Identity, and Theorem 2 -/

/-- One-step shift identity for `oscErrorPlus` (`\label{Eq:I2juer}`). -/
theorem oscErrorPlus_eq_first_term_add_succ {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    oscErrorPlus n α β γ p =
      asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) / (n : ℂ) ^ p +
        oscErrorPlus n α β γ (p + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨h1e_ne, he1_ne, he2_ne⟩ := osc_polar_factors_ne_zero hγ0 hγπ
  have hc1_ne : (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1e_ne)
  have hc2_ne : (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl he1_ne)
  have hs_ne : (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl he2_ne)
  have hsq_ne : ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hn_pos Real.pi_pos)).ne'
  have hpref_ne :
      ((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
          (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
          (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
          Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
        ((2 : ℂ) ^ n * ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
      (Complex.exp_ne_zero _)) hc1_ne) hc2_ne) (Complex.exp_ne_zero _))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num)) hsq_ne) hs_ne)
  have h1 := oscIPlus_eq_expansion hn hγ0 hγπ hβ hβα hα0 p
  have h2 := oscIPlus_eq_expansion hn hγ0 hγπ hβ hβα hα0 (p + 1)
  have heq := h1.symm.trans h2
  have hcan := mul_left_cancel₀ hpref_ne heq
  rw [Finset.sum_range_succ, add_assoc] at hcan
  exact add_left_cancel hcan

/-- One-step shift identity for `oscError` (lines 1649–1653). -/
theorem oscError_eq_first_term_add_succ {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    oscError n α β γ p =
      (asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) *
          Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re /
        (n : ℝ) ^ p + oscError n α β γ (p + 1) := by
  have hshift := oscErrorPlus_eq_first_term_add_succ hn hγ0 hγπ hβ hβα hα0 p
  rw [oscError_def, oscError_def, hshift, add_mul, Complex.add_re]
  congr 1
  have hn_cast : (n : ℂ) ^ p = (((n : ℝ) ^ p : ℝ) : ℂ) := by push_cast; rfl
  rw [div_mul_eq_mul_div, hn_cast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

/-- Direct remainder bound `|oscError n α β γ p| ≤ oscCPlus α β γ p * Γ(p + 1/2) / n^p`. -/
theorem abs_oscError_le {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    |oscError n α β γ p| ≤
      oscCPlus α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
  rw [oscError_def]
  have hre : |(oscErrorPlus n α β γ p *
      Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re| ≤
      ‖oscErrorPlus n α β γ p *
        Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))‖ :=
    Complex.abs_re_le_norm _
  have hnorm : ‖oscErrorPlus n α β γ p *
      Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))‖ =
      ‖oscErrorPlus n α β γ p‖ := by
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hre.trans (hnorm ▸ norm_oscErrorPlus_le hn hγ0 hγπ hβ hβα hα0 p)

/-- Sharpened remainder bound `|oscError n α β γ p| ≤ oscCHat n α β γ p / n^p` (`\label{Th:C2}`). -/
theorem abs_oscError_le_oscCHat {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (p : ℕ) :
    |oscError n α β γ p| ≤ oscCHat n α β γ p / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [oscError_eq_first_term_add_succ hn hγ0 hγπ hβ hβα hα0 p]
  have hsucc := abs_oscError_le hn hγ0 hγπ hβ hβα hα0 (p + 1)
  have h2 : oscCPlus α β γ (p + 1) * Real.Gamma (((p + 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ^ (p + 1) =
      (oscCPlus α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ)) / (n : ℝ) ^ p := by
    rw [Nat.cast_add, Nat.cast_one, show (p : ℝ) + 1 + 1 / 2 = (p : ℝ) + 3 / 2 by ring, pow_succ']
    ring
  calc |(asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) *
          Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re /
          (n : ℝ) ^ p + oscError n α β γ (p + 1)|
      ≤ |(asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) *
            Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re /
            (n : ℝ) ^ p| + |oscError n α β γ (p + 1)| := abs_add_le _ _
    _ ≤ |(asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) *
            Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re| /
            (n : ℝ) ^ p +
          (oscCPlus α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ)) / (n : ℝ) ^ p := by
        rw [abs_div, abs_of_pos (pow_pos hn_pos p)]
        exact add_le_add le_rfl (hsucc.trans_eq h2)
    _ = oscCHat n α β γ p / (n : ℝ) ^ p := by rw [oscCHat_def, add_div]

/-- Asymptotic convergence of the excess term in `oscCHat` to `0` as `n → ∞` (`\label{Th:C2}`). -/
theorem tendsto_oscCHat_sub_leading_atTop (α β γ : ℝ) (p : ℕ) :
    Tendsto (fun n : ℕ ↦
      oscCHat n α β γ p -
        |(asymptoticCoeff α β p (Complex.exp (Complex.I * γ)) *
          Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re|)
      atTop (𝓝 0) := by
  simp only [oscCHat_def, add_sub_cancel_left]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma osc_prefactor_eq (n : ℕ) (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) :
    ((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
        (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
        (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
        Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
      ((2 : ℂ) ^ n * (((1 - Real.cos γ) ^ α : ℝ) : ℂ) * (((1 + Real.cos γ) ^ β : ℝ) : ℂ) *
        (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) =
      Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ)) /
        (((2 : ℝ) * Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2) : ℝ) : ℂ) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hsin_half : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_half : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hlt
  have h1 : (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) =
      (((2 * Real.sin (γ / 2)) ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * (γ / 2 - Real.pi / 2) : ℝ) : ℂ)) := by
    rw [one_sub_cexp_I_eq]
    exact cpow_ofReal_mul_cexp_I (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have h2 : (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) =
      (((2 * Real.cos (γ / 2)) ^ β : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((β * (γ / 2) : ℝ) : ℂ)) := by
    rw [cexp_I_add_one_eq]
    exact cpow_ofReal_mul_cexp_I (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have h3 : (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ) =
      (((2 * Real.sin γ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((1 / 2 : ℝ) * (γ + Real.pi / 2) : ℝ) : ℂ)) := by
    rw [cexp_two_mul_I_sub_one_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact cpow_ofReal_mul_cexp_I (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  have h4 : (-1 : ℂ) ^ n * Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ)) =
      (2 : ℂ) ^ n * Complex.exp (Complex.I * (((n : ℝ) * γ : ℝ) : ℂ)) := by
    rw [oscPhase_saddlePlus hγ0 hlt]
    have hexp_npi : Complex.exp (-(n : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ n := by
      rw [show -(n : ℂ) * ((Real.pi : ℂ) * Complex.I) =
          (n : ℂ) * (-((Real.pi : ℂ) * Complex.I)) by ring,
        Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [show -(n : ℂ) * (-(Real.log 2 : ℂ) + Complex.I * ((Real.pi : ℂ) - (γ : ℂ))) =
        (((n : ℝ) * Real.log 2 : ℝ) : ℂ) + -(n : ℂ) * ((Real.pi : ℂ) * Complex.I) +
          Complex.I * (((n : ℝ) * γ : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
      show Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n by
        rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast],
      Complex.ofReal_pow, Complex.ofReal_ofNat, hexp_npi]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ n * ((2 : ℂ) ^ n * (-1 : ℂ) ^ n *
          Complex.exp (Complex.I * (((n : ℝ) * γ : ℝ) : ℂ)))
        = (2 : ℂ) ^ n * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            Complex.exp (Complex.I * (((n : ℝ) * γ : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hsq, mul_one]
  have hcos_sub : 1 - Real.cos γ = 2 * Real.sin (γ / 2) ^ 2 := by
    have := Real.cos_two_mul (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (γ / 2)]
  have hcos_add : 1 + Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 := by
    have := Real.cos_two_mul (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at this
    linarith
  have hsin_eq : 2 * Real.sin γ = 4 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    have := Real.sin_two_mul (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at this
    linarith
  have hreal_amp :
      (2 * Real.sin (γ / 2)) ^ α * (2 * Real.cos (γ / 2)) ^ β /
        ((1 - Real.cos γ) ^ α * (1 + Real.cos γ) ^ β * (2 * Real.sin γ) ^ (1 / 2 : ℝ)) =
      ((2 : ℝ) * Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2))⁻¹ := by
    rw [hcos_sub, hcos_add, hsin_eq,
      Real.mul_rpow two_pos.le hsin_half.le,
      Real.mul_rpow two_pos.le hcos_half.le,
      Real.mul_rpow two_pos.le (sq_nonneg _),
      Real.mul_rpow two_pos.le (sq_nonneg _),
      Real.mul_rpow (mul_nonneg (by norm_num) hsin_half.le) hcos_half.le,
      Real.mul_rpow (by norm_num) hsin_half.le,
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      ← Real.rpow_natCast (Real.sin (γ / 2)) 2, ← Real.rpow_mul hsin_half.le,
      ← Real.rpow_natCast (Real.cos (γ / 2)) 2, ← Real.rpow_mul hcos_half.le,
      Real.rpow_add hsin_half, Real.rpow_add hcos_half]
    have h2a_ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
    have h2b_ne : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos two_pos β).ne'
    have hsa_ne : Real.sin (γ / 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos hsin_half α).ne'
    have hcb_ne : Real.cos (γ / 2) ^ β ≠ 0 := (Real.rpow_pos_of_pos hcos_half β).ne'
    have hsh_ne : Real.sin (γ / 2) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hsin_half (1 / 2)).ne'
    have hch_ne : Real.cos (γ / 2) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hcos_half (1 / 2)).ne'
    have hsa2 : Real.sin (γ / 2) ^ (((2 : ℕ) : ℝ) * α) =
        Real.sin (γ / 2) ^ α * Real.sin (γ / 2) ^ α := by
      rw [show ((2 : ℕ) : ℝ) * α = α + α by push_cast; ring, Real.rpow_add hsin_half]
    have hcb2 : Real.cos (γ / 2) ^ (((2 : ℕ) : ℝ) * β) =
        Real.cos (γ / 2) ^ β * Real.cos (γ / 2) ^ β := by
      rw [show ((2 : ℕ) : ℝ) * β = β + β by push_cast; ring, Real.rpow_add hcos_half]
    rw [hsa2, hcb2]
    field_simp [h2a_ne, h2b_ne, hsa_ne, hcb_ne, hsh_ne, hch_ne]
  have hphase :
      Complex.exp (Complex.I * γ) *
          Complex.exp (Complex.I * ((α * (γ / 2 - Real.pi / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((β * (γ / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((n : ℝ) * γ : ℝ) : ℂ)) /
          Complex.exp (Complex.I * (((1 / 2 : ℝ) * (γ + Real.pi / 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    rw [oscN_def, oscKappa_def]
    push_cast
    ring
  rw [show (-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
        (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
        (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
        Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ)) =
      ((-1 : ℂ) ^ n * Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) *
        Complex.exp (Complex.I * γ) * (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
        (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) by ring,
    h4, h1, h2, h3]
  have h2n_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hamp_c :
      ((((2 * Real.sin (γ / 2)) ^ α : ℝ) : ℂ) * (((2 * Real.cos (γ / 2)) ^ β : ℝ) : ℂ) /
        ((((1 - Real.cos γ) ^ α : ℝ) : ℂ) * (((1 + Real.cos γ) ^ β : ℝ) : ℂ) *
          (((2 * Real.sin γ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) =
        (((((2 : ℝ) * Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β +
          1 / 2) : ℝ)) : ℂ)⁻¹) := by
    exact_mod_cast hreal_amp
  calc (2 : ℂ) ^ n * Complex.exp (Complex.I * (((n : ℝ) * γ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * γ) *
        ((((2 * Real.sin (γ / 2)) ^ α : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((α * (γ / 2 - Real.pi / 2) : ℝ) : ℂ))) *
        ((((2 * Real.cos (γ / 2)) ^ β : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((β * (γ / 2) : ℝ) : ℂ))) /
        ((2 : ℂ) ^ n * (((1 - Real.cos γ) ^ α : ℝ) : ℂ) * (((1 + Real.cos γ) ^ β : ℝ) : ℂ) *
          ((((2 * Real.sin γ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((1 / 2 : ℝ) * (γ + Real.pi / 2) : ℝ) : ℂ))))
      = ((((2 * Real.sin (γ / 2)) ^ α : ℝ) : ℂ) *
            (((2 * Real.cos (γ / 2)) ^ β : ℝ) : ℂ) /
          ((((1 - Real.cos γ) ^ α : ℝ) : ℂ) * (((1 + Real.cos γ) ^ β : ℝ) : ℂ) *
            (((2 * Real.sin γ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * γ) *
            Complex.exp (Complex.I * ((α * (γ / 2 - Real.pi / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((β * (γ / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((n : ℝ) * γ : ℝ) : ℂ)) /
            Complex.exp (Complex.I * (((1 / 2 : ℝ) * (γ + Real.pi / 2) : ℝ) : ℂ))) := by
        field_simp [h2n_ne, Complex.exp_ne_zero]
    _ = (((2 * Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2) : ℝ) : ℂ)⁻¹) *
          Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ)) := by
        rw [hamp_c, hphase]
    _ = _ := by rw [← div_eq_inv_mul]

/-- **Theorem 2** (real-part form, `\label{Eq:Jc3}` + `\label{Eq:I2juer}`, line 1672):
for `1 ≤ n`, `-1 < β ≤ α ≤ 0`, `0 < γ ≤ π / 2`, and `p : ℕ`,
`(jacobiPoly ℝ α β n).eval (cos γ)` equals the oscillatory series with remainder `oscError`,
satisfying `|oscError n α β γ p| ≤ oscCHat n α β γ p / n ^ p`. -/
theorem jacobiPoly_eval_cos_asymptotic_re {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (p : ℕ) :
    (Polynomial.jacobiPoly ℝ α β n).eval (Real.cos γ) =
      1 / (Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2) *
          Real.sqrt ((n : ℝ) * Real.pi)) *
        ((∑ j ∈ Finset.range p,
            (asymptoticCoeff α β j (Complex.exp (Complex.I * γ)) *
              Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re /
              (n : ℝ) ^ j) +
          oscError n α β γ p) ∧
      |oscError n α β γ p| ≤ oscCHat n α β γ p / (n : ℝ) ^ p := by
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hsin_half : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_half : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨?_, abs_oscError_le_oscCHat hn hγ0 hγπ hβ hβα hα0 p⟩
  have hjc := jacobiPoly_eval_cos_eq_two_mul_re_oscIPlus hn hα hα0 hβ hβ0 hγ0 hγπ
  have hexp := oscIPlus_eq_expansion hn hγ0 hγπ hβ hβα hα0 p
  have hpref := osc_prefactor_eq n α β hγ0 hγπ
  let S : ℂ := (∑ j ∈ Finset.range p,
    asymptoticCoeff α β j (Complex.exp (Complex.I * γ)) / (n : ℂ) ^ j) +
    oscErrorPlus n α β γ p
  have hmul :
      ((2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) : ℝ) : ℂ) * oscIPlus n α β γ =
        ((1 / (Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2) *
            Real.sqrt ((n : ℝ) * Real.pi)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ)) * S) := by
    rw [hexp]
    have h1c_ne : ((1 - Real.cos γ) ^ α : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith [hcos.2]) α).ne'
    have h2c_ne : ((1 + Real.cos γ) ^ β : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith [hcos.1]) β).ne'
    have hsq_ne : (Real.sqrt ((n : ℝ) * Real.pi) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hn_pos Real.pi_pos)).ne'
    have hsh_ne : Real.sin (γ / 2) ^ (α + 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hsin_half _).ne'
    have hch_ne : Real.cos (γ / 2) ^ (β + 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hcos_half _).ne'
    have hneg_a : (1 - Real.cos γ) ^ (-α) = ((1 - Real.cos γ) ^ α)⁻¹ :=
      Real.rpow_neg (by linarith [hcos.2]) α
    have hneg_b : (1 + Real.cos γ) ^ (-β) = ((1 + Real.cos γ) ^ β)⁻¹ :=
      Real.rpow_neg (by linarith [hcos.1]) β
    have hstep1 :
        ((2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) : ℝ) : ℂ) *
          (((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
              (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
              (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
              Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
            ((2 : ℂ) ^ n * ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
              (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ))) =
          (2 / (Real.sqrt ((n : ℝ) * Real.pi) : ℂ)) *
            (((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
                (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
                (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
                Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
              ((2 : ℂ) ^ n * (((1 - Real.cos γ) ^ α : ℝ) : ℂ) *
                (((1 + Real.cos γ) ^ β : ℝ) : ℂ) *
                (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ))) := by
      rw [hneg_a, hneg_b]
      push_cast
      have h1cc : (((1 - Real.cos γ) ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1c_ne
      have h2cc : (((1 + Real.cos γ) ^ β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2c_ne
      have hsqc : ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsq_ne
      field_simp [h1cc, h2cc, hsqc]
    calc ((2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) : ℝ) : ℂ) *
          (((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
              (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
              (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
              Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
            ((2 : ℂ) ^ n * ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
              (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)) * S)
        = (((2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) : ℝ) : ℂ) *
            (((-1 : ℂ) ^ n * Complex.exp (Complex.I * γ) *
                (1 - Complex.exp (Complex.I * γ)) ^ (α : ℂ) *
                (Complex.exp (Complex.I * γ) + 1) ^ (β : ℂ) *
                Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
              ((2 : ℂ) ^ n * ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
                (Complex.exp (2 * Complex.I * γ) - 1) ^ (1 / 2 : ℂ)))) * S := by ring
      _ = (2 / (Real.sqrt ((n : ℝ) * Real.pi) : ℂ)) *
            (Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ)) /
              (((2 : ℝ) * Real.sin (γ / 2) ^ (α + 1 / 2) *
                Real.cos (γ / 2) ^ (β + 1 / 2) : ℝ) : ℂ)) * S := by
          rw [hstep1, hpref]
      _ = ((1 / (Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2) *
              Real.sqrt ((n : ℝ) * Real.pi)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ)) * S) := by
          push_cast
          have hsqc : ((Real.sqrt ((n : ℝ) * Real.pi) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hsq_ne
          have hshc : ((Real.sin (γ / 2) ^ (α + 1 / 2) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hsh_ne
          have hchc : ((Real.cos (γ / 2) ^ (β + 1 / 2) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hch_ne
          field_simp [hsqc, hshc, hchc]
  have hre := congrArg Complex.re hmul
  simp only [Complex.re_ofReal_mul] at hre
  have hS_re :
      (Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ)) * S).re =
        (∑ j ∈ Finset.range p,
          (asymptoticCoeff α β j (Complex.exp (Complex.I * γ)) *
            Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re /
            (n : ℝ) ^ j) +
        oscError n α β γ p := by
    dsimp [S]
    rw [mul_add, Complex.add_re, Finset.mul_sum, Complex.re_sum, oscError_def, mul_comm
      (oscErrorPlus n α β γ p) _]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hn_cast : (n : ℂ) ^ j = (((n : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
    rw [mul_div_assoc', hn_cast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm
        (Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))) _,
      div_eq_mul_inv]
  rw [hjc]
  simpa only [← Complex.re_ofReal_mul, hS_re] using hre

/-- **Theorem 2** (`\label{Th:C2}`, repaired `\label{Eq:PnC2}` with `- sin`):
for `1 ≤ n`, `-1 < β ≤ α ≤ 0`, `0 < γ ≤ π / 2`, and `p : ℕ`,
`P_n^{(α, β)}(cos γ) = 1 / (sin(γ/2)^{α+1/2} cos(γ/2)^{β+1/2} √(nπ)) *`
`{cos(Nγ + κ) ∑_{j<p} Re(A_j(e^{iγ})) / n^j - sin(Nγ + κ) ∑_{j<p} Im(A_j(e^{iγ})) / n^j + ε_p}`
with `|ε_p| ≤ \hat c_p / n^p`. -/
theorem jacobiPoly_eval_cos_asymptotic {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (p : ℕ) :
    (Polynomial.jacobiPoly ℝ α β n).eval (Real.cos γ) =
      1 / (Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2) *
          Real.sqrt ((n : ℝ) * Real.pi)) *
        (Real.cos (oscN n α β * γ + oscKappa α) *
            (∑ j ∈ Finset.range p,
              (asymptoticCoeff α β j (Complex.exp (Complex.I * γ))).re / (n : ℝ) ^ j) -
          Real.sin (oscN n α β * γ + oscKappa α) *
            (∑ j ∈ Finset.range p,
              (asymptoticCoeff α β j (Complex.exp (Complex.I * γ))).im / (n : ℝ) ^ j) +
          oscError n α β γ p) ∧
      |oscError n α β γ p| ≤ oscCHat n α β γ p / (n : ℝ) ^ p := by
  obtain ⟨hre, hbd⟩ := jacobiPoly_eval_cos_asymptotic_re hn hβ hβα hα0 hγ0 hγπ p
  refine ⟨?_, hbd⟩
  have hsum :
      (∑ j ∈ Finset.range p,
        (asymptoticCoeff α β j (Complex.exp (Complex.I * γ)) *
          Complex.exp (Complex.I * ((oscN n α β * γ + oscKappa α : ℝ) : ℂ))).re /
          (n : ℝ) ^ j) =
        Real.cos (oscN n α β * γ + oscKappa α) *
            (∑ j ∈ Finset.range p,
              (asymptoticCoeff α β j (Complex.exp (Complex.I * γ))).re / (n : ℝ) ^ j) -
          Real.sin (oscN n α β * γ + oscKappa α) *
            (∑ j ∈ Finset.range p,
              (asymptoticCoeff α β j (Complex.exp (Complex.I * γ))).im / (n : ℝ) ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm Complex.I ((oscN n α β * γ + oscKappa α : ℝ) : ℂ), Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre, hsum]

/-- Unconditional non-vacuity witness for Theorem 2 (`jacobiPoly_eval_cos_asymptotic`) at
`α = -1 / 2`, `β = -1 / 2`, `γ = π / 4`, `n = 1`, `p = 1`. -/
theorem oscillatoryTheorem2_nonvacuous :
    ∃ (n p : ℕ) (α β γ : ℝ), 1 ≤ n ∧ 1 ≤ p ∧ -1 < β ∧ β ≤ α ∧ α ≤ 0 ∧
      0 < γ ∧ γ ≤ Real.pi / 2 ∧
      (Polynomial.jacobiPoly ℝ α β n).eval (Real.cos γ) =
        1 / (Real.sin (γ / 2) ^ (α + 1 / 2) * Real.cos (γ / 2) ^ (β + 1 / 2) *
            Real.sqrt ((n : ℝ) * Real.pi)) *
          (Real.cos (oscN n α β * γ + oscKappa α) *
              (∑ j ∈ Finset.range p,
                (asymptoticCoeff α β j (Complex.exp (Complex.I * γ))).re / (n : ℝ) ^ j) -
            Real.sin (oscN n α β * γ + oscKappa α) *
              (∑ j ∈ Finset.range p,
                (asymptoticCoeff α β j (Complex.exp (Complex.I * γ))).im / (n : ℝ) ^ j) +
            oscError n α β γ p) ∧
      |oscError n α β γ p| ≤ oscCHat n α β γ p / (n : ℝ) ^ p :=
  ⟨1, 1, -1 / 2, -1 / 2, Real.pi / 4, le_rfl, le_rfl, by norm_num, le_rfl, by norm_num,
    by positivity, by linarith [Real.pi_pos],
    jacobiPoly_eval_cos_asymptotic le_rfl (by norm_num) le_rfl (by norm_num)
      (by positivity) (by linarith [Real.pi_pos]) 1⟩

end Papers.arxiv_2508_04520

end
