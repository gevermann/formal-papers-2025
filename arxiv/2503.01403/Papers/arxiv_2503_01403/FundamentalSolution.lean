module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.VolterraPicard

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Solution $\psi(x, \mu)$ and Volterra Integral Equations (5)–(8)

Constructs the fundamental solution $\psi(x, \mu) = (\psi_1(x, \mu), \psi_2(x, \mu))^T$ of the
discontinuous Dirac system (1) and (4) with initial condition
$\psi(0, \mu) = (\cos\theta, -\sin\theta)^T$, proves uniqueness via Grönwall's inequality, and
derives the Volterra integral equations (5)–(8) on $[0, \pi / 2]$ and $[\pi / 2, \pi]$.

## Main declarations

- `Papers.arxiv_2503_01403.wLeft`, `Papers.arxiv_2503_01403.wRight`: gauge-transformed
  solutions on $[0, \pi / 2]$ and $[\pi / 2, \pi]$.
- `Papers.arxiv_2503_01403.psi₁Left`, `Papers.arxiv_2503_01403.psi₂Left`,
  `Papers.arxiv_2503_01403.psi₁Right`, `Papers.arxiv_2503_01403.psi₂Right`,
  `Papers.arxiv_2503_01403.psi₁`, `Papers.arxiv_2503_01403.psi₂`: fundamental solution
  components.
- `Papers.arxiv_2503_01403.psi_jump_half_pi`, `Papers.arxiv_2503_01403.psi_isDiracSolution`,
  `Papers.arxiv_2503_01403.psi_unique`: jump condition, ODE verification, and uniqueness of
  $\psi(x, \mu)$.
- `Papers.arxiv_2503_01403.psi_volterra_left`, `Papers.arxiv_2503_01403.psi_volterra_right`:
  Volterra integral equations (5)–(8).

## Source correspondence

- Fundamental solution $\psi(x, \mu)$ and Volterra integral equations (5)–(8):
  `main.tex`, lines 146–192.
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

namespace Papers.arxiv_2503_01403

/-! ### Fundamental Solution $\psi(x, \mu)$ on $[0, \pi/2]$ and $[\pi/2, \pi]$ -/

/-- Gauge-transformed complex solution $(w_1^-, w_2^-)$ on $[0, \pi / 2]$ with initial data
$(w_1^-(0), w_2^-(0)) = (e^{i\theta}, e^{-i\theta})$. -/
noncomputable def wLeft (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ × ℂ :=
  gaugeVolterraSol L.m L.V μ 0
    (Complex.exp (I * (L.θ : ℂ))) (Complex.exp (-I * (L.θ : ℂ))) x

/-- Gauge-transformed complex solution $(w_1^+, w_2^+)$ on $[\pi / 2, \pi]$ starting from the
jump-transformed values at $x = \pi / 2$. -/
noncomputable def wRight (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ × ℂ :=
  let rhalf : ℂ := (rho L.V (Real.pi / 2) : ℂ)
  let w₁m := (wLeft L μ (Real.pi / 2)).1
  let w₂m := (wLeft L μ (Real.pi / 2)).2
  let w₁p := (sigmaPlus L.σ : ℂ) * w₁m +
    (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * rhalf) * w₂m
  let w₂p := (sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * rhalf) * w₁m +
    (sigmaPlus L.σ : ℂ) * w₂m
  gaugeVolterraSol L.m L.V μ (Real.pi / 2) w₁p w₂p x

/-- First component $\psi_1^-(x, \mu)$ of the fundamental solution on $[0, \pi / 2]$. -/
noncomputable def psi₁Left (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  (Complex.exp (I * (rho L.V x : ℂ)) * (wLeft L μ x).1 +
    Complex.exp (-I * (rho L.V x : ℂ)) * (wLeft L μ x).2) / 2

/-- Second component $\psi_2^-(x, \mu)$ of the fundamental solution on $[0, \pi / 2]$. -/
noncomputable def psi₂Left (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  I * (Complex.exp (I * (rho L.V x : ℂ)) * (wLeft L μ x).1 -
    Complex.exp (-I * (rho L.V x : ℂ)) * (wLeft L μ x).2) / 2

/-- First component $\psi_1^+(x, \mu)$ of the fundamental solution on $[\pi / 2, \pi]$. -/
noncomputable def psi₁Right (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  (Complex.exp (I * (rho L.V x : ℂ)) * (wRight L μ x).1 +
    Complex.exp (-I * (rho L.V x : ℂ)) * (wRight L μ x).2) / 2

/-- Second component $\psi_2^+(x, \mu)$ of the fundamental solution on $[\pi / 2, \pi]$. -/
noncomputable def psi₂Right (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  I * (Complex.exp (I * (rho L.V x : ℂ)) * (wRight L μ x).1 -
    Complex.exp (-I * (rho L.V x : ℂ)) * (wRight L μ x).2) / 2

/-- First component $\psi_1(x, \mu)$ of the fundamental solution on $[0, \pi]$ (taking the
left-hand branch on $[0, \pi / 2)$ and the right-hand branch on $[\pi / 2, \pi]$). -/
noncomputable def psi₁ (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  if x < Real.pi / 2 then psi₁Left L μ x else psi₁Right L μ x

/-- Second component $\psi_2(x, \mu)$ of the fundamental solution on $[0, \pi]$. -/
noncomputable def psi₂ (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  if x < Real.pi / 2 then psi₂Left L μ x else psi₂Right L μ x

lemma psi₁_of_lt_half_pi (L : DiscontinuousDiracProblem) (μ : ℂ) {x : ℝ} (hx : x < Real.pi / 2) :
    psi₁ L μ x = psi₁Left L μ x := ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma psi₂_of_lt_half_pi (L : DiscontinuousDiracProblem) (μ : ℂ) {x : ℝ} (hx : x < Real.pi / 2) :
    psi₂ L μ x = psi₂Left L μ x := ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma psi₁_of_half_pi_le (L : DiscontinuousDiracProblem) (μ : ℂ) {x : ℝ} (hx : Real.pi / 2 ≤ x) :
    psi₁ L μ x = psi₁Right L μ x := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

lemma psi₂_of_half_pi_le (L : DiscontinuousDiracProblem) (μ : ℂ) {x : ℝ} (hx : Real.pi / 2 ≤ x) :
    psi₂ L μ x = psi₂Right L μ x := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

@[simp]
lemma psi₁Left_zero (L : DiscontinuousDiracProblem) (μ : ℂ) :
    psi₁Left L μ 0 = (Real.cos L.θ : ℂ) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simp only [psi₁Left, wLeft, gaugeVolterraSol_initial L.m L.hV_cont μ hpi, rho_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have he1 : Complex.exp (I * (L.θ : ℂ)) =
      Complex.cos (L.θ : ℂ) + Complex.sin (L.θ : ℂ) * I := by
    rw [mul_comm]; exact Complex.exp_mul_I (L.θ : ℂ)
  have he2 : Complex.exp (-I * (L.θ : ℂ)) =
      Complex.cos (L.θ : ℂ) - Complex.sin (L.θ : ℂ) * I := by
    have hneg : -I * (L.θ : ℂ) = (-(L.θ : ℂ)) * I := by ring
    rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [he1, he2, ← Complex.ofReal_cos]
  ring

@[simp]
lemma psi₂Left_zero (L : DiscontinuousDiracProblem) (μ : ℂ) :
    psi₂Left L μ 0 = -(Real.sin L.θ : ℂ) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simp only [psi₂Left, wLeft, gaugeVolterraSol_initial L.m L.hV_cont μ hpi, rho_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have he1 : Complex.exp (I * (L.θ : ℂ)) =
      Complex.cos (L.θ : ℂ) + Complex.sin (L.θ : ℂ) * I := by
    rw [mul_comm]; exact Complex.exp_mul_I (L.θ : ℂ)
  have he2 : Complex.exp (-I * (L.θ : ℂ)) =
      Complex.cos (L.θ : ℂ) - Complex.sin (L.θ : ℂ) * I := by
    have hneg : -I * (L.θ : ℂ) = (-(L.θ : ℂ)) * I := by ring
    rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [he1, he2, Complex.ofReal_sin]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  linear_combination Complex.sin (L.θ : ℂ) * hI2

@[simp]
lemma psi₁_zero (L : DiscontinuousDiracProblem) (μ : ℂ) :
    psi₁ L μ 0 = (Real.cos L.θ : ℂ) := by
  rw [psi₁_of_lt_half_pi L μ (by linarith [Real.pi_pos]), psi₁Left_zero]

@[simp]
lemma psi₂_zero (L : DiscontinuousDiracProblem) (μ : ℂ) :
    psi₂ L μ 0 = -(Real.sin L.θ : ℂ) := by
  rw [psi₂_of_lt_half_pi L μ (by linarith [Real.pi_pos]), psi₂Left_zero]

@[simp]
lemma psi₁_pi (L : DiscontinuousDiracProblem) (μ : ℂ) :
    psi₁ L μ Real.pi = psi₁Right L μ Real.pi :=
  psi₁_of_half_pi_le L μ (by linarith [Real.pi_pos])

@[simp]
lemma psi₂_pi (L : DiscontinuousDiracProblem) (μ : ℂ) :
    psi₂ L μ Real.pi = psi₂Right L μ Real.pi :=
  psi₂_of_half_pi_le L μ (by linarith [Real.pi_pos])

/-- Jump condition (4) at $x = \pi / 2$ for the constructed fundamental solution. -/
lemma psi_jump_half_pi (L : DiscontinuousDiracProblem) (μ : ℂ) :
    psi₁Right L μ (Real.pi / 2) = (L.σ : ℂ) * psi₁Left L μ (Real.pi / 2) ∧
    psi₂Right L μ (Real.pi / 2) = (L.σ⁻¹ : ℂ) * psi₂Left L μ (Real.pi / 2) := by
  have hpi : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hwR := gaugeVolterraSol_initial L.m L.hV_cont μ hpi
    ((sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).1 +
      (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) *
        (wLeft L μ (Real.pi / 2)).2)
    ((sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) *
        (wLeft L μ (Real.pi / 2)).1 +
      (sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).2)
  set r : ℂ := (rho L.V (Real.pi / 2) : ℂ)
  have he1 : Complex.exp (I * r) * Complex.exp (-2 * I * r) = Complex.exp (-I * r) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-I * r) * Complex.exp (2 * I * r) = Complex.exp (I * r) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsp : (sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ) = (L.σ : ℂ) := by
    exact_mod_cast sigmaPlus_add_sigmaMinus L.σ
  have hsm : (sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ) = (L.σ⁻¹ : ℂ) := by
    exact_mod_cast sigmaPlus_sub_sigmaMinus L.σ
  refine ⟨?_, ?_⟩
  · simp only [psi₁Right, psi₁Left, wRight, hwR, r]
    calc (Complex.exp (I * r) * ((sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).1 +
            (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * r) * (wLeft L μ (Real.pi / 2)).2) +
          Complex.exp (-I * r) * ((sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * r) *
            (wLeft L μ (Real.pi / 2)).1 + (sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).2)) / 2
        = ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
            ((Complex.exp (I * r) * (wLeft L μ (Real.pi / 2)).1 +
              Complex.exp (-I * r) * (wLeft L μ (Real.pi / 2)).2) / 2) := by
          linear_combination ((sigmaMinus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).2 / 2) * he1 +
            ((sigmaMinus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).1 / 2) * he2
      _ = _ := by rw [hsp]
  · simp only [psi₂Right, psi₂Left, wRight, hwR, r]
    calc I * (Complex.exp (I * r) * ((sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).1 +
            (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * r) * (wLeft L μ (Real.pi / 2)).2) -
          Complex.exp (-I * r) * ((sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * r) *
            (wLeft L μ (Real.pi / 2)).1 + (sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).2)) / 2
        = ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
            (I * (Complex.exp (I * r) * (wLeft L μ (Real.pi / 2)).1 -
              Complex.exp (-I * r) * (wLeft L μ (Real.pi / 2)).2) / 2) := by
          linear_combination (I * (sigmaMinus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).2 / 2) * he1 -
            (I * (sigmaMinus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).1 / 2) * he2
      _ = _ := by rw [hsm]

private lemma backTransform_hasDerivWithinAt {m : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {s : Set ℝ} {w : ℝ → ℂ × ℂ} {x : ℝ}
    (hd₁ : HasDerivWithinAt (fun t ↦ (w t).1)
      (-I * μ * (w x).1 + I * (m : ℂ) * Complex.exp (-2 * I * (rho V x : ℂ)) * (w x).2) s x)
    (hd₂ : HasDerivWithinAt (fun t ↦ (w t).2)
      (I * μ * (w x).2 - I * (m : ℂ) * Complex.exp (2 * I * (rho V x : ℂ)) * (w x).1) s x) :
    HasDerivWithinAt (fun t ↦
        (Complex.exp (I * (rho V t : ℂ)) * (w t).1 +
          Complex.exp (-I * (rho V t : ℂ)) * (w t).2) / 2)
      ((V x - m : ℝ) * (I * (Complex.exp (I * (rho V x : ℂ)) * (w x).1 -
          Complex.exp (-I * (rho V x : ℂ)) * (w x).2) / 2) -
        μ * (I * (Complex.exp (I * (rho V x : ℂ)) * (w x).1 -
          Complex.exp (-I * (rho V x : ℂ)) * (w x).2) / 2)) s x ∧
    HasDerivWithinAt (fun t ↦
        I * (Complex.exp (I * (rho V t : ℂ)) * (w t).1 -
          Complex.exp (-I * (rho V t : ℂ)) * (w t).2) / 2)
      (μ * ((Complex.exp (I * (rho V x : ℂ)) * (w x).1 +
          Complex.exp (-I * (rho V x : ℂ)) * (w x).2) / 2) -
        (V x + m : ℝ) * ((Complex.exp (I * (rho V x : ℂ)) * (w x).1 +
          Complex.exp (-I * (rho V x : ℂ)) * (w x).2) / 2)) s x := by
  have hdrho : HasDerivWithinAt (fun t : ℝ ↦ (rho V t : ℂ)) (V x : ℂ) s x :=
    ((hasDerivAt_rho hV x).ofReal_comp).hasDerivWithinAt
  have hde_pos : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (I * (rho V t : ℂ)))
      (I * (V x : ℂ) * Complex.exp (I * (rho V x : ℂ))) s x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hdrho.const_mul I).cexp
  have hde_neg : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-I * (rho V t : ℂ)))
      (-I * (V x : ℂ) * Complex.exp (-I * (rho V x : ℂ))) s x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hdrho.const_mul (-I)).cexp
  have hp1 := hde_pos.mul hd₁
  have hp2 := hde_neg.mul hd₂
  generalize hr : (rho V x : ℂ) = r at hp1 hp2 ⊢
  have he1 : Complex.exp (I * r) * Complex.exp (-2 * I * r) = Complex.exp (-I * r) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-I * r) * Complex.exp (2 * I * r) = Complex.exp (I * r) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_⟩
  · convert (hp1.add hp2).div_const 2 using 1
    push_cast
    linear_combination -(I * (m : ℂ) * (w x).2 / 2) * he1 +
      (I * (m : ℂ) * (w x).1 / 2) * he2
  · convert ((hp1.sub hp2).const_mul I).div_const 2 using 1
    push_cast
    linear_combination (m : ℂ) * (w x).2 * he1 / 2 +
      (m : ℂ) * (w x).1 * he2 / 2 +
      ((μ * Complex.exp (I * r) * (w x).1 + μ * Complex.exp (-I * r) * (w x).2 -
        Complex.exp (I * r) * (w x).1 * (V x : ℂ) -
        Complex.exp (-I * r) * (w x).2 * (V x : ℂ) -
        Complex.exp (I * r) * (w x).2 * (m : ℂ) * Complex.exp (-2 * I * r) -
        (w x).1 * Complex.exp (-I * r) * (m : ℂ) * Complex.exp (2 * I * r)) / 2) * hI2

/-- The fundamental solution $(\psi_1^-, \psi_2^-, \psi_1^+, \psi_2^+)$ solves the
discontinuous Dirac system (1) with jump condition (4). -/
theorem psi_isDiracSolution (L : DiscontinuousDiracProblem) (μ : ℂ) :
    IsDiracSolution L μ (psi₁Left L μ) (psi₂Left L μ) (psi₁Right L μ) (psi₂Right L μ) := by
  have hpi1 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hrho_cont : Continuous fun x : ℝ ↦ (rho L.V x : ℂ) :=
    Complex.continuous_ofReal.comp L.continuous_rho
  have hwL_cont := continuousOn_gaugeVolterraSol L.m L.hV_cont μ hpi1
    (Complex.exp (I * (L.θ : ℂ))) (Complex.exp (-I * (L.θ : ℂ)))
  have hwR_cont := continuousOn_gaugeVolterraSol L.m L.hV_cont μ hpi2
    ((sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).1 +
      (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) *
        (wLeft L μ (Real.pi / 2)).2)
    ((sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) *
        (wLeft L μ (Real.pi / 2)).1 +
      (sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).2)
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, psi_jump_half_pi L μ⟩
  · exact (((hrho_cont.const_mul I).cexp.continuousOn.mul
        (continuous_fst.comp_continuousOn hwL_cont)).add
      ((hrho_cont.const_mul (-I)).cexp.continuousOn.mul
        (continuous_snd.comp_continuousOn hwL_cont))).div_const 2
  · exact (continuousOn_const.mul
      (((hrho_cont.const_mul I).cexp.continuousOn.mul
          (continuous_fst.comp_continuousOn hwL_cont)).sub
        ((hrho_cont.const_mul (-I)).cexp.continuousOn.mul
          (continuous_snd.comp_continuousOn hwL_cont)))).div_const 2
  · exact (((hrho_cont.const_mul I).cexp.continuousOn.mul
        (continuous_fst.comp_continuousOn hwR_cont)).add
      ((hrho_cont.const_mul (-I)).cexp.continuousOn.mul
        (continuous_snd.comp_continuousOn hwR_cont))).div_const 2
  · exact (continuousOn_const.mul
      (((hrho_cont.const_mul I).cexp.continuousOn.mul
          (continuous_fst.comp_continuousOn hwR_cont)).sub
        ((hrho_cont.const_mul (-I)).cexp.continuousOn.mul
          (continuous_snd.comp_continuousOn hwR_cont)))).div_const 2
  · obtain ⟨hd1, hd2⟩ := hasDerivWithinAt_gaugeVolterraSol L.m L.hV_cont μ hpi1
      (Complex.exp (I * (L.θ : ℂ))) (Complex.exp (-I * (L.θ : ℂ))) hx
    exact backTransform_hasDerivWithinAt L.hV_cont μ hd1 hd2
  · obtain ⟨hd1, hd2⟩ := hasDerivWithinAt_gaugeVolterraSol L.m L.hV_cont μ hpi2
      ((sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).1 +
        (sigmaMinus L.σ : ℂ) * Complex.exp (-2 * I * (rho L.V (Real.pi / 2) : ℂ)) *
          (wLeft L μ (Real.pi / 2)).2)
      ((sigmaMinus L.σ : ℂ) * Complex.exp (2 * I * (rho L.V (Real.pi / 2) : ℂ)) *
          (wLeft L μ (Real.pi / 2)).1 +
        (sigmaPlus L.σ : ℂ) * (wLeft L μ (Real.pi / 2)).2) hx
    exact backTransform_hasDerivWithinAt L.hV_cont μ hd1 hd2

/-! ### Uniqueness of Solutions by Grönwall's Inequality -/

private lemma dirac_ivp_unique_on_Icc (L : DiscontinuousDiracProblem) (μ : ℂ)
    {a b : ℝ} (hab : a ≤ b) {y₁ y₂ z₁ z₂ : ℝ → ℂ}
    (hy₁c : ContinuousOn y₁ (Icc a b)) (hy₂c : ContinuousOn y₂ (Icc a b))
    (hz₁c : ContinuousOn z₁ (Icc a b)) (hz₂c : ContinuousOn z₂ (Icc a b))
    (hy₁d : ∀ x ∈ Icc a b,
      HasDerivWithinAt y₁ ((L.V x - L.m : ℝ) * y₂ x - μ * y₂ x) (Icc a b) x)
    (hy₂d : ∀ x ∈ Icc a b,
      HasDerivWithinAt y₂ (μ * y₁ x - (L.V x + L.m : ℝ) * y₁ x) (Icc a b) x)
    (hz₁d : ∀ x ∈ Icc a b,
      HasDerivWithinAt z₁ ((L.V x - L.m : ℝ) * z₂ x - μ * z₂ x) (Icc a b) x)
    (hz₂d : ∀ x ∈ Icc a b,
      HasDerivWithinAt z₂ (μ * z₁ x - (L.V x + L.m : ℝ) * z₁ x) (Icc a b) x)
    (ha₁ : y₁ a = z₁ a) (ha₂ : y₂ a = z₂ a) :
    ∀ x ∈ Icc a b, y₁ x = z₁ x ∧ y₂ x = z₂ x := by
  let d : ℝ → ℂ × ℂ := fun x ↦ (y₁ x - z₁ x, y₂ x - z₂ x)
  let d' : ℝ → ℂ × ℂ := fun x ↦
    ((L.V x - L.m : ℝ) * (y₂ x - z₂ x) - μ * (y₂ x - z₂ x),
     μ * (y₁ x - z₁ x) - (L.V x + L.m : ℝ) * (y₁ x - z₁ x))
  have hd_cont : ContinuousOn d (Icc a b) :=
    (hy₁c.sub hz₁c).prodMk (hy₂c.sub hz₂c)
  obtain ⟨MV, hMV⟩ : ∃ MV : ℝ, ∀ x ∈ Icc a b, |L.V x| ≤ MV := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) (L.hV_cont.norm.continuousOn)
    exact ⟨|L.V x₀|, fun x hx ↦ hx₀ hx⟩
  let K := max (MV + |L.m| + ‖μ‖) 0
  have hd_right : ∀ x ∈ Ico a b, HasDerivWithinAt d (d' x) (Ici x) x := by
    intro x hx
    have hxIcc : x ∈ Icc a b := Ico_subset_Icc_self hx
    have hsub : Icc a b ∈ 𝓝[≥] x :=
      Filter.mem_of_superset (Ico_mem_nhdsGE hx.2) fun y hy ↦ ⟨hx.1.trans hy.1, hy.2.le⟩
    have hd1 : HasDerivWithinAt (fun t ↦ y₁ t - z₁ t)
        ((L.V x - L.m : ℝ) * (y₂ x - z₂ x) - μ * (y₂ x - z₂ x)) (Ici x) x := by
      convert ((hy₁d x hxIcc).sub (hz₁d x hxIcc)).mono_of_mem_nhdsWithin hsub using 1
      ring
    have hd2 : HasDerivWithinAt (fun t ↦ y₂ t - z₂ t)
        (μ * (y₁ x - z₁ x) - (L.V x + L.m : ℝ) * (y₁ x - z₁ x)) (Ici x) x := by
      convert ((hy₂d x hxIcc).sub (hz₂d x hxIcc)).mono_of_mem_nhdsWithin hsub using 1
      ring
    exact hd1.prodMk hd2
  have hbound : ∀ x ∈ Ico a b, ‖d' x‖ ≤ K * ‖d x‖ := by
    intro x hx
    have hxIcc : x ∈ Icc a b := Ico_subset_Icc_self hx
    have hV : |L.V x| ≤ MV := hMV x hxIcc
    have hMV0 : 0 ≤ MV := (abs_nonneg _).trans hV
    have h1 : ‖(d' x).1‖ ≤ K * ‖d x‖ := by
      calc ‖(L.V x - L.m : ℝ) * (y₂ x - z₂ x) - μ * (y₂ x - z₂ x)‖
          ≤ ‖((L.V x - L.m : ℝ)) * (y₂ x - z₂ x)‖ + ‖μ * (y₂ x - z₂ x)‖ := norm_sub_le _ _
        _ = (|L.V x - L.m| + ‖μ‖) * ‖(d x).2‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ (MV + |L.m| + ‖μ‖) * ‖d x‖ := by
            have habs : |L.V x - L.m| ≤ MV + |L.m| :=
              (abs_sub _ _).trans (add_le_add_left hV _)
            exact mul_le_mul (by linarith) (norm_snd_le (d x)) (norm_nonneg _) (by positivity)
        _ ≤ K * ‖d x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : ‖(d' x).2‖ ≤ K * ‖d x‖ := by
      calc ‖μ * (y₁ x - z₁ x) - (L.V x + L.m : ℝ) * (y₁ x - z₁ x)‖
          ≤ ‖μ * (y₁ x - z₁ x)‖ + ‖((L.V x + L.m : ℝ)) * (y₁ x - z₁ x)‖ := norm_sub_le _ _
        _ = (|L.V x + L.m| + ‖μ‖) * ‖(d x).1‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ (MV + |L.m| + ‖μ‖) * ‖d x‖ := by
            have habs : |L.V x + L.m| ≤ MV + |L.m| :=
              (abs_add_le _ _).trans (add_le_add_left hV _)
            exact mul_le_mul (by linarith) (norm_fst_le (d x)) (norm_nonneg _) (by positivity)
        _ ≤ K * ‖d x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    rw [Prod.norm_def]
    exact max_le h1 h2
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hd_cont hd_right (by simp [d, ha₁, ha₂]) hbound
  intro x hx
  have hdx := hzero x hx
  exact ⟨sub_eq_zero.mp (congr_arg Prod.fst hdx), sub_eq_zero.mp (congr_arg Prod.snd hdx)⟩

/-- Uniqueness of the fundamental solution: any solution of (1) and (4) with initial value
$(\cos\theta, -\sin\theta)^T$ coincides with $(\psi_1^-, \psi_2^-)$ on $[0, \pi / 2]$ and
$(\psi_1^+, \psi_2^+)$ on $[\pi / 2, \pi]$. -/
theorem psi_unique (L : DiscontinuousDiracProblem) (μ : ℂ)
    {y₁L y₂L y₁R y₂R : ℝ → ℂ}
    (hsol : IsDiracSolution L μ y₁L y₂L y₁R y₂R)
    (hy₁₀ : y₁L 0 = (Real.cos L.θ : ℂ))
    (hy₂₀ : y₂L 0 = -(Real.sin L.θ : ℂ)) :
    (∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), y₁L x = psi₁Left L μ x ∧ y₂L x = psi₂Left L μ x) ∧
    (∀ x ∈ Icc (Real.pi / 2) Real.pi, y₁R x = psi₁Right L μ x ∧ y₂R x = psi₂Right L μ x) := by
  obtain ⟨hc₁L, hc₂L, hc₁R, hc₂R, hodeL, hodeR, hj₁, hj₂⟩ := hsol
  obtain ⟨pc₁L, pc₂L, pc₁R, pc₂R, podeL, podeR, pj₁, pj₂⟩ := psi_isDiracSolution L μ
  have hpi1 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hleft := dirac_ivp_unique_on_Icc L μ hpi1 hc₁L hc₂L pc₁L pc₂L
    (fun x hx ↦ (hodeL x hx).1) (fun x hx ↦ (hodeL x hx).2)
    (fun x hx ↦ (podeL x hx).1) (fun x hx ↦ (podeL x hx).2)
    (by simp [hy₁₀]) (by simp [hy₂₀])
  obtain ⟨hhalf₁, hhalf₂⟩ := hleft (Real.pi / 2) (right_mem_Icc.mpr hpi1)
  have hright := dirac_ivp_unique_on_Icc L μ hpi2 hc₁R hc₂R pc₁R pc₂R
    (fun x hx ↦ (hodeR x hx).1) (fun x hx ↦ (hodeR x hx).2)
    (fun x hx ↦ (podeR x hx).1) (fun x hx ↦ (podeR x hx).2)
    (by rw [hj₁, pj₁, hhalf₁]) (by rw [hj₂, pj₂, hhalf₂])
  exact ⟨hleft, hright⟩

/-! ### Volterra Integral Equations (5)–(8) -/

/-- Volterra integral equations (5)–(6) on $[0, \pi / 2]$. -/
theorem psi_volterra_left (L : DiscontinuousDiracProblem) (μ : ℂ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    psi₁Left L μ x =
      Complex.cos (μ * (x : ℂ) - (L.θ : ℂ)) -
        (∫ t in (0 : ℝ)..x, Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
          psi₁Left L μ t * (L.V t + L.m : ℝ)) +
        (∫ t in (0 : ℝ)..x, Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
          psi₂Left L μ t * (L.V t - L.m : ℝ)) ∧
    psi₂Left L μ x =
      Complex.sin (μ * (x : ℂ) - (L.θ : ℂ)) -
        (∫ t in (0 : ℝ)..x, Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
          psi₁Left L μ t * (L.V t + L.m : ℝ)) -
        (∫ t in (0 : ℝ)..x, Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
          psi₂Left L μ t * (L.V t - L.m : ℝ)) := by
  obtain ⟨hc₁, hc₂, _, _, hode, _, _, _⟩ := psi_isDiracSolution L μ
  let F₁ : ℝ → ℂ := fun t ↦
    Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₁Left L μ t +
      Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₂Left L μ t
  let F₂ : ℝ → ℂ := fun t ↦
    -Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₁Left L μ t +
      Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₂Left L μ t
  let G₁ : ℝ → ℂ := fun t ↦
    -Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₁Left L μ t * (L.V t + L.m : ℝ) +
      Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₂Left L μ t * (L.V t - L.m : ℝ)
  let G₂ : ℝ → ℂ := fun t ↦
    -Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₁Left L μ t * (L.V t + L.m : ℝ) -
      Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₂Left L μ t * (L.V t - L.m : ℝ)
  have hdF : ∀ t ∈ Icc (0 : ℝ) x,
      HasDerivWithinAt F₁ (G₁ t) (Icc 0 x) t ∧ HasDerivWithinAt F₂ (G₂ t) (Icc 0 x) t := by
    intro t ht
    obtain ⟨hd1, hd2⟩ := hode t ⟨ht.1, ht.2.trans hx.2⟩
    have hd1' := hd1.mono (Icc_subset_Icc_right hx.2)
    have hd2' := hd2.mono (Icc_subset_Icc_right hx.2)
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * ((s - x : ℝ) : ℂ)) μ t := by
      simpa using (((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).sub_const (x : ℂ)).const_mul μ)
    have hcos : HasDerivWithinAt (fun s : ℝ ↦ Complex.cos (μ * ((s - x : ℝ) : ℂ)))
        (-Complex.sin (μ * ((t - x : ℝ) : ℂ)) * μ) (Icc 0 x) t :=
      ((Complex.hasDerivAt_cos _).comp t hlin).hasDerivWithinAt
    have hsin : HasDerivWithinAt (fun s : ℝ ↦ Complex.sin (μ * ((s - x : ℝ) : ℂ)))
        (Complex.cos (μ * ((t - x : ℝ) : ℂ)) * μ) (Icc 0 x) t :=
      ((Complex.hasDerivAt_sin _).comp t hlin).hasDerivWithinAt
    refine ⟨?_, ?_⟩
    · convert (hcos.fun_mul hd1').fun_add (hsin.fun_mul hd2') using 1
      simp only [G₁]; push_cast; ring
    · convert (hsin.neg.fun_mul hd1').fun_add (hcos.fun_mul hd2') using 1
      simp only [G₂, Pi.neg_apply]; push_cast; ring
  have hsub : Icc (0 : ℝ) x ⊆ Icc 0 (Real.pi / 2) := Icc_subset_Icc_right hx.2
  have hcos_cont : Continuous fun t : ℝ ↦ Complex.cos (μ * ((t - x : ℝ) : ℂ)) :=
    Complex.continuous_cos.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hsin_cont : Continuous fun t : ℝ ↦ Complex.sin (μ * ((t - x : ℝ) : ℂ)) :=
    Complex.continuous_sin.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hVp_cont : Continuous fun t : ℝ ↦ ((L.V t + L.m : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (L.hV_cont.add continuous_const)
  have hVm_cont : Continuous fun t : ℝ ↦ ((L.V t - L.m : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (L.hV_cont.sub continuous_const)
  have ha1 : IntervalIntegrable (fun t ↦ -Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Left L μ t * (L.V t + L.m : ℝ)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hsin_cont.neg.continuousOn).mul (hc₁.mono hsub)).mul hVp_cont.continuousOn
  have hb1 : IntervalIntegrable (fun t ↦ Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
      psi₂Left L μ t * (L.V t - L.m : ℝ)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hcos_cont.continuousOn).mul (hc₂.mono hsub)).mul hVm_cont.continuousOn
  have ha2 : IntervalIntegrable (fun t ↦ -Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Left L μ t * (L.V t + L.m : ℝ)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hcos_cont.neg.continuousOn).mul (hc₁.mono hsub)).mul hVp_cont.continuousOn
  have hb2 : IntervalIntegrable (fun t ↦ Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
      psi₂Left L μ t * (L.V t - L.m : ℝ)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hsin_cont.continuousOn).mul (hc₂.mono hsub)).mul hVm_cont.continuousOn
  have hF₁_cont : ContinuousOn F₁ (Icc 0 x) :=
    (hcos_cont.continuousOn.mul (hc₁.mono hsub)).add (hsin_cont.continuousOn.mul (hc₂.mono hsub))
  have hF₂_cont : ContinuousOn F₂ (Icc 0 x) :=
    (hsin_cont.neg.continuousOn.mul (hc₁.mono hsub)).add
      (hcos_cont.continuousOn.mul (hc₂.mono hsub))
  have hftc1 := integral_eq_sub_of_hasDeriv_right_of_le hx.1 hF₁_cont
    (fun t ht ↦ (hdF t (Ioo_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun y hy ↦ ⟨(ht.1.trans hy.1).le, hy.2.le⟩))
    (ha1.add hb1)
  have hftc2 := integral_eq_sub_of_hasDeriv_right_of_le hx.1 hF₂_cont
    (fun t ht ↦ (hdF t (Ioo_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun y hy ↦ ⟨(ht.1.trans hy.1).le, hy.2.le⟩))
    (ha2.sub hb2)
  have hF₁x : F₁ x = psi₁Left L μ x := by simp [F₁]
  have hF₂x : F₂ x = psi₂Left L μ x := by simp [F₂]
  have hF₁0 : F₁ 0 = Complex.cos (μ * (x : ℂ) - (L.θ : ℂ)) := by
    simp only [F₁, psi₁Left_zero, psi₂Left_zero, zero_sub, Complex.ofReal_neg, mul_neg,
      Complex.cos_neg, Complex.sin_neg]
    rw [Complex.cos_sub]; push_cast; ring
  have hF₂0 : F₂ 0 = Complex.sin (μ * (x : ℂ) - (L.θ : ℂ)) := by
    simp only [F₂, psi₁Left_zero, psi₂Left_zero, zero_sub, Complex.ofReal_neg, mul_neg,
      Complex.cos_neg, Complex.sin_neg]
    rw [Complex.sin_sub]; push_cast; ring
  have hn1 : (fun t ↦ -Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Left L μ t * (L.V t + L.m : ℝ)) =
      fun t ↦ -(Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
        psi₁Left L μ t * (L.V t + L.m : ℝ)) := by ext t; ring
  have hn2 : (fun t ↦ -Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Left L μ t * (L.V t + L.m : ℝ)) =
      fun t ↦ -(Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
        psi₁Left L μ t * (L.V t + L.m : ℝ)) := by ext t; ring
  simp only [G₁, G₂] at hftc1 hftc2
  rw [hF₁x, hF₁0, intervalIntegral.integral_add ha1 hb1, hn1,
    intervalIntegral.integral_neg] at hftc1
  rw [hF₂x, hF₂0, intervalIntegral.integral_sub ha2 hb2, hn2,
    intervalIntegral.integral_neg] at hftc2
  exact ⟨by linear_combination -hftc1, by linear_combination -hftc2⟩

/-- Volterra integral equations (7)–(8) on $[\pi / 2, \pi]$. -/
theorem psi_volterra_right (L : DiscontinuousDiracProblem) (μ : ℂ)
    {x : ℝ} (hx : x ∈ Icc (Real.pi / 2) Real.pi) :
    psi₁Right L μ x =
      (sigmaPlus L.σ : ℂ) * Complex.cos (μ * (x : ℂ) - (L.θ : ℂ)) +
        (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ)) -
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) +
            (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) +
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) +
            (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) -
        (∫ t in (Real.pi / 2)..x, Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
          psi₁Right L μ t * (L.V t + L.m : ℝ)) +
        (∫ t in (Real.pi / 2)..x, Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
          psi₂Right L μ t * (L.V t - L.m : ℝ)) ∧
    psi₂Right L μ x =
      (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (x : ℂ) - (L.θ : ℂ)) -
        (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ)) -
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) -
            (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) -
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) -
            (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) -
        (∫ t in (Real.pi / 2)..x, Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
          psi₁Right L μ t * (L.V t + L.m : ℝ)) -
        (∫ t in (Real.pi / 2)..x, Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
          psi₂Right L μ t * (L.V t - L.m : ℝ)) := by
  obtain ⟨hc₁L, hc₂L, hc₁R, hc₂R, _, hodeR, hj₁, hj₂⟩ := psi_isDiracSolution L μ
  have hpi1 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let F₁ : ℝ → ℂ := fun t ↦
    Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₁Right L μ t +
      Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₂Right L μ t
  let F₂ : ℝ → ℂ := fun t ↦
    -Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₁Right L μ t +
      Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₂Right L μ t
  let G₁ : ℝ → ℂ := fun t ↦
    -Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₁Right L μ t * (L.V t + L.m : ℝ) +
      Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₂Right L μ t * (L.V t - L.m : ℝ)
  let G₂ : ℝ → ℂ := fun t ↦
    -Complex.cos (μ * ((t - x : ℝ) : ℂ)) * psi₁Right L μ t * (L.V t + L.m : ℝ) -
      Complex.sin (μ * ((t - x : ℝ) : ℂ)) * psi₂Right L μ t * (L.V t - L.m : ℝ)
  have hdF : ∀ t ∈ Icc (Real.pi / 2) x,
      HasDerivWithinAt F₁ (G₁ t) (Icc (Real.pi / 2) x) t ∧
      HasDerivWithinAt F₂ (G₂ t) (Icc (Real.pi / 2) x) t := by
    intro t ht
    obtain ⟨hd1, hd2⟩ := hodeR t ⟨ht.1, ht.2.trans hx.2⟩
    have hd1' := hd1.mono (Icc_subset_Icc_right hx.2)
    have hd2' := hd2.mono (Icc_subset_Icc_right hx.2)
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * ((s - x : ℝ) : ℂ)) μ t := by
      simpa using (((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).sub_const (x : ℂ)).const_mul μ)
    have hcos : HasDerivWithinAt (fun s : ℝ ↦ Complex.cos (μ * ((s - x : ℝ) : ℂ)))
        (-Complex.sin (μ * ((t - x : ℝ) : ℂ)) * μ) (Icc (Real.pi / 2) x) t :=
      ((Complex.hasDerivAt_cos _).comp t hlin).hasDerivWithinAt
    have hsin : HasDerivWithinAt (fun s : ℝ ↦ Complex.sin (μ * ((s - x : ℝ) : ℂ)))
        (Complex.cos (μ * ((t - x : ℝ) : ℂ)) * μ) (Icc (Real.pi / 2) x) t :=
      ((Complex.hasDerivAt_sin _).comp t hlin).hasDerivWithinAt
    refine ⟨?_, ?_⟩
    · convert (hcos.fun_mul hd1').fun_add (hsin.fun_mul hd2') using 1
      simp only [G₁]; push_cast; ring
    · convert (hsin.neg.fun_mul hd1').fun_add (hcos.fun_mul hd2') using 1
      simp only [G₂, Pi.neg_apply]; push_cast; ring
  have hsub : Icc (Real.pi / 2) x ⊆ Icc (Real.pi / 2) Real.pi := Icc_subset_Icc_right hx.2
  have hcos_cont : Continuous fun t : ℝ ↦ Complex.cos (μ * ((t - x : ℝ) : ℂ)) :=
    Complex.continuous_cos.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hsin_cont : Continuous fun t : ℝ ↦ Complex.sin (μ * ((t - x : ℝ) : ℂ)) :=
    Complex.continuous_sin.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hVp_cont : Continuous fun t : ℝ ↦ ((L.V t + L.m : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (L.hV_cont.add continuous_const)
  have hVm_cont : Continuous fun t : ℝ ↦ ((L.V t - L.m : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (L.hV_cont.sub continuous_const)
  have ha1 : IntervalIntegrable (fun t ↦ -Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Right L μ t * (L.V t + L.m : ℝ)) volume (Real.pi / 2) x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hsin_cont.neg.continuousOn).mul (hc₁R.mono hsub)).mul hVp_cont.continuousOn
  have hb1 : IntervalIntegrable (fun t ↦ Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
      psi₂Right L μ t * (L.V t - L.m : ℝ)) volume (Real.pi / 2) x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hcos_cont.continuousOn).mul (hc₂R.mono hsub)).mul hVm_cont.continuousOn
  have ha2 : IntervalIntegrable (fun t ↦ -Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Right L μ t * (L.V t + L.m : ℝ)) volume (Real.pi / 2) x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hcos_cont.neg.continuousOn).mul (hc₁R.mono hsub)).mul hVp_cont.continuousOn
  have hb2 : IntervalIntegrable (fun t ↦ Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
      psi₂Right L μ t * (L.V t - L.m : ℝ)) volume (Real.pi / 2) x := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx.1]
    exact ((hsin_cont.continuousOn).mul (hc₂R.mono hsub)).mul hVm_cont.continuousOn
  have hF₁_cont : ContinuousOn F₁ (Icc (Real.pi / 2) x) :=
    (hcos_cont.continuousOn.mul (hc₁R.mono hsub)).add (hsin_cont.continuousOn.mul (hc₂R.mono hsub))
  have hF₂_cont : ContinuousOn F₂ (Icc (Real.pi / 2) x) :=
    (hsin_cont.neg.continuousOn.mul (hc₁R.mono hsub)).add
      (hcos_cont.continuousOn.mul (hc₂R.mono hsub))
  have hftc1 := integral_eq_sub_of_hasDeriv_right_of_le hx.1 hF₁_cont
    (fun t ht ↦ (hdF t (Ioo_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun y hy ↦ ⟨(ht.1.trans hy.1).le, hy.2.le⟩))
    (ha1.add hb1)
  have hftc2 := integral_eq_sub_of_hasDeriv_right_of_le hx.1 hF₂_cont
    (fun t ht ↦ (hdF t (Ioo_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun y hy ↦ ⟨(ht.1.trans hy.1).le, hy.2.le⟩))
    (ha2.sub hb2)
  obtain ⟨hvl1, hvl2⟩ := psi_volterra_left L μ (right_mem_Icc.mpr hpi1)
  have hsp : (sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ) = (L.σ : ℂ) := by
    exact_mod_cast sigmaPlus_add_sigmaMinus L.σ
  have hsm : (sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ) = (L.σ⁻¹ : ℂ) := by
    exact_mod_cast sigmaPlus_sub_sigmaMinus L.σ
  set α : ℂ := μ * ((Real.pi / 2 - x : ℝ) : ℂ)
  set β₀ : ℂ := μ * ((Real.pi / 2 : ℝ) : ℂ) - (L.θ : ℂ)
  have htrig_init1 :
      Complex.cos α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) * Complex.cos β₀ +
      Complex.sin α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) * Complex.sin β₀ =
      (sigmaPlus L.σ : ℂ) * Complex.cos (μ * (x : ℂ) - (L.θ : ℂ)) +
      (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ)) := by
    have h1 := Complex.cos_sub β₀ α
    have h2 := Complex.cos_add β₀ α
    have ha1' : β₀ - α = μ * (x : ℂ) - (L.θ : ℂ) := by simp only [α, β₀]; push_cast; ring
    have ha2' : β₀ + α = μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ) := by
      simp only [α, β₀]; push_cast; ring
    rw [ha1'] at h1; rw [ha2'] at h2
    linear_combination -(sigmaPlus L.σ : ℂ) * h1 - (sigmaMinus L.σ : ℂ) * h2
  have htrig_init2 :
      -Complex.sin α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) * Complex.cos β₀ +
      Complex.cos α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) * Complex.sin β₀ =
      (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (x : ℂ) - (L.θ : ℂ)) -
      (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ)) := by
    have h1 := Complex.sin_sub β₀ α
    have h2 := Complex.sin_add β₀ α
    have ha1' : β₀ - α = μ * (x : ℂ) - (L.θ : ℂ) := by simp only [α, β₀]; push_cast; ring
    have ha2' : β₀ + α = μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ) := by
      simp only [α, β₀]; push_cast; ring
    rw [ha1'] at h1; rw [ha2'] at h2
    linear_combination -(sigmaPlus L.σ : ℂ) * h1 + (sigmaMinus L.σ : ℂ) * h2
  have htrig_ker (t : ℝ) :
      (Complex.cos α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) +
        Complex.sin α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) =
        (sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) +
          (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ))) ∧
      (Complex.cos α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) -
        Complex.sin α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) =
        (sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) +
          (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) ∧
      (-Complex.sin α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) +
        Complex.cos α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) =
        (sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) -
          (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) ∧
      (-Complex.sin α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) -
        Complex.cos α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) =
        -((sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) -
          (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ)))) := by
    set γ : ℂ := μ * ((t - Real.pi / 2 : ℝ) : ℂ)
    have hsin_add := Complex.sin_add γ α
    have hsin_sub := Complex.sin_sub γ α
    have hcos_add := Complex.cos_add γ α
    have hcos_sub := Complex.cos_sub γ α
    have ha1' : γ + α = μ * ((t - x : ℝ) : ℂ) := by simp only [α, γ]; push_cast; ring
    have ha2' : γ - α = μ * ((x + t - Real.pi : ℝ) : ℂ) := by simp only [α, γ]; push_cast; ring
    rw [ha1'] at hsin_add hcos_add; rw [ha2'] at hsin_sub hcos_sub
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -(sigmaPlus L.σ : ℂ) * hsin_add - (sigmaMinus L.σ : ℂ) * hsin_sub
    · linear_combination -(sigmaPlus L.σ : ℂ) * hcos_add - (sigmaMinus L.σ : ℂ) * hcos_sub
    · linear_combination -(sigmaPlus L.σ : ℂ) * hcos_add + (sigmaMinus L.σ : ℂ) * hcos_sub
    · linear_combination (sigmaPlus L.σ : ℂ) * hsin_add - (sigmaMinus L.σ : ℂ) * hsin_sub
  have hcos_half_cont : Continuous fun t : ℝ ↦ Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) :=
    Complex.continuous_cos.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hsin_half_cont : Continuous fun t : ℝ ↦ Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) :=
    Complex.continuous_sin.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hi1a : IntervalIntegrable (fun t ↦ Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
      psi₁Left L μ t * (L.V t + L.m : ℝ)) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpi1]
    exact (hsin_half_cont.continuousOn.mul hc₁L).mul hVp_cont.continuousOn
  have hi1b : IntervalIntegrable (fun t ↦ Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
      psi₂Left L μ t * (L.V t - L.m : ℝ)) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpi1]
    exact (hcos_half_cont.continuousOn.mul hc₂L).mul hVm_cont.continuousOn
  have hi2a : IntervalIntegrable (fun t ↦ Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
      psi₁Left L μ t * (L.V t + L.m : ℝ)) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpi1]
    exact (hcos_half_cont.continuousOn.mul hc₁L).mul hVp_cont.continuousOn
  have hi2b : IntervalIntegrable (fun t ↦ Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
      psi₂Left L μ t * (L.V t - L.m : ℝ)) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hpi1]
    exact (hsin_half_cont.continuousOn.mul hc₂L).mul hVm_cont.continuousOn
  have hF₁half : F₁ (Real.pi / 2) =
      (sigmaPlus L.σ : ℂ) * Complex.cos (μ * (x : ℂ) - (L.θ : ℂ)) +
        (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ)) -
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) +
            (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) +
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) +
            (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) := by
    simp only [F₁, hj₁, hj₂, hvl1, hvl2]; rw [← hsm, ← hsp]
    have hcomb1 : Complex.cos α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) +
        Complex.sin α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) =
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) +
            (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₁Left L μ t * (L.V t + L.m : ℝ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1a.const_mul _) (hi2a.const_mul _)]
      refine integral_congr fun t _ ↦ ?_
      have hk := (htrig_ker t).1
      linear_combination (psi₁Left L μ t * (L.V t + L.m : ℝ)) * hk
    have hcomb2 : Complex.cos α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) -
        Complex.sin α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) =
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) +
            (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₂Left L μ t * (L.V t - L.m : ℝ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi1b.const_mul _) (hi2b.const_mul _)]
      refine integral_congr fun t _ ↦ ?_
      have hk := (htrig_ker t).2.1
      linear_combination (psi₂Left L μ t * (L.V t - L.m : ℝ)) * hk
    linear_combination htrig_init1 - hcomb1 + hcomb2
  have hF₂half : F₂ (Real.pi / 2) =
      (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (x : ℂ) - (L.θ : ℂ)) -
        (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((Real.pi - x : ℝ) : ℂ) - (L.θ : ℂ)) -
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) -
            (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) -
        (∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) -
            (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) := by
    simp only [F₂, hj₁, hj₂, hvl1, hvl2]
    rw [← hsm, ← hsp]
    have hcomb1 : -Complex.sin α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) +
        Complex.cos α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₁Left L μ t * (L.V t + L.m : ℝ)) =
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.cos (μ * ((t - x : ℝ) : ℂ)) -
            (sigmaMinus L.σ : ℂ) * Complex.cos (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₁Left L μ t * (L.V t + L.m : ℝ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1a.const_mul _) (hi2a.const_mul _)]
      refine integral_congr fun t _ ↦ ?_
      have hk := (htrig_ker t).2.2.1
      linear_combination (psi₁Left L μ t * (L.V t + L.m : ℝ)) * hk
    have hcomb2 : -Complex.sin α * ((sigmaPlus L.σ : ℂ) + (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.cos (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) -
        Complex.cos α * ((sigmaPlus L.σ : ℂ) - (sigmaMinus L.σ : ℂ)) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Complex.sin (μ * ((t - Real.pi / 2 : ℝ) : ℂ)) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) =
        -(∫ t in (0 : ℝ)..(Real.pi / 2),
          ((sigmaPlus L.σ : ℂ) * Complex.sin (μ * ((t - x : ℝ) : ℂ)) -
            (sigmaMinus L.σ : ℂ) * Complex.sin (μ * ((x + t - Real.pi : ℝ) : ℂ))) *
            psi₂Left L μ t * (L.V t - L.m : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi1b.const_mul _) (hi2b.const_mul _),
        ← intervalIntegral.integral_neg]
      refine integral_congr fun t _ ↦ ?_
      have hk := (htrig_ker t).2.2.2
      linear_combination (psi₂Left L μ t * (L.V t - L.m : ℝ)) * hk
    linear_combination htrig_init2 - hcomb1 + hcomb2
  have hn1 : (fun t ↦ -Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Right L μ t * (L.V t + L.m : ℝ)) =
      fun t ↦ -(Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
        psi₁Right L μ t * (L.V t + L.m : ℝ)) := by ext t; ring
  have hn2 : (fun t ↦ -Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
      psi₁Right L μ t * (L.V t + L.m : ℝ)) =
      fun t ↦ -(Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
        psi₁Right L μ t * (L.V t + L.m : ℝ)) := by ext t; ring
  have hF₁x : F₁ x = psi₁Right L μ x := by simp [F₁]
  have hF₂x : F₂ x = psi₂Right L μ x := by simp [F₂]
  simp only [G₁, G₂] at hftc1 hftc2
  rw [hF₁x, intervalIntegral.integral_add ha1 hb1, hn1,
    intervalIntegral.integral_neg] at hftc1
  rw [hF₂x, intervalIntegral.integral_sub ha2 hb2, hn2,
    intervalIntegral.integral_neg] at hftc2
  have hftc1' : (-(∫ t in (Real.pi / 2)..x, Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
        psi₁Right L μ t * (L.V t + L.m : ℝ))) +
      (∫ t in (Real.pi / 2)..x, Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
        psi₂Right L μ t * (L.V t - L.m : ℝ)) =
      psi₁Right L μ x - F₁ (Real.pi / 2) := hftc1
  have hftc2' : (-(∫ t in (Real.pi / 2)..x, Complex.cos (μ * ((t - x : ℝ) : ℂ)) *
        psi₁Right L μ t * (L.V t + L.m : ℝ))) -
      (∫ t in (Real.pi / 2)..x, Complex.sin (μ * ((t - x : ℝ) : ℂ)) *
        psi₂Right L μ t * (L.V t - L.m : ℝ)) =
      psi₂Right L μ x - F₂ (Real.pi / 2) := hftc2
  rw [hF₁half] at hftc1'
  rw [hF₂half] at hftc2'
  exact ⟨by linear_combination -hftc1', by linear_combination -hftc2'⟩

end Papers.arxiv_2503_01403
