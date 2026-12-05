module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14451.QuasiMonteCarlo

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witness for LCU-CPP Main Theorems

This module provides a concrete, non-degenerate intended-domain quantum LCU-CPP setup on the
2-dimensional hyperrectangle $V = [0, 2]^2$ (volume $4 \ne 1$) with a 2-level Hilbert space
($\mathrm{Fin}\, 2$), a nontrivial mixed density matrix $\rho = \mathrm{diag}(3/4, 1/4)$, and a
genuinely non-constant unitary family $G(\mathbf{t}) = \mathrm{diag}(e^{-i(t_0 + t_1)},
e^{-it_0})$ whose observable expectation $g(\mathbf{t}) = \mathrm{Re}[\mathrm{Tr}(G(\mathbf{t})
\rho)]$ satisfies $g(0, 0) \ne g(\pi/2, 0)$. It simultaneously discharges every hypothesis and
instantiates the conclusions of the main Monte Carlo, Trapezoid Rule, and Quasi-Monte Carlo
LCU-CPP theorems (`mcEstimator_lcu_analysis`, `trapezoidEstimator_variance_le`, and
`qmcEstimator_lcu_analysis`).

## Main results

* `Papers.arxiv_2509_14451.joint_lcu_cpp_nonvacuity_witness`: concrete joint non-vacuity
  witness for all three LCU-CPP integration schemes.
-/

public section

namespace Papers.arxiv_2509_14451

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

private noncomputable def smulMatCLMWitness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c : ℂ ↦ c • M
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ M
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply, Complex.real_smul]
        ext i j; simp [Complex.real_smul, mul_assoc] }
    ‖M‖ (fun c ↦ by change ‖c • M‖ ≤ ‖M‖ * ‖c‖; rw [norm_smul, mul_comm])

private lemma hasMixedPartialsOn_cos_coord {d : ℕ} (a b : Fin d → ℝ) (k : Fin d) :
    HasMixedPartialsOn a b (fun x : Fin d → ℝ ↦ Real.cos (x k)) := by
  obtain ⟨δ, hδ, hcoord⟩ :=
    (HasMixedPartialsOn.coord (fun _ : Fin d ↦ (-2 : ℝ)) (fun _ ↦ 2) k).exists_open
  refine HasMixedPartialsOn.of_open zero_lt_one ?_
  have hcomp := hasMixedPartialsOnOpen_comp_coord
    (u := fun j ↦ a j - 1) (v := fun j ↦ b j + 1)
    (a' := fun _ ↦ (-2 : ℝ) - δ) (b' := fun _ ↦ (2 : ℝ) + δ)
    (φ := fun _ ↦ Real.cos) (φ' := fun _ t ↦ -Real.sin t)
    (h := fun y ↦ y k)
    (fun _ ↦ Real.continuous_cos.continuousOn)
    (fun _ ↦ Real.continuous_sin.neg.continuousOn)
    (fun _ t _ ↦ Real.hasDerivAt_cos t)
    (fun _ t _ ↦ ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩)
    hcoord
  exact hcomp.1

private lemma hasMixedPartialsOn_sin_coord {d : ℕ} (a b : Fin d → ℝ) (k : Fin d) :
    HasMixedPartialsOn a b (fun x : Fin d → ℝ ↦ Real.sin (x k)) := by
  obtain ⟨δ, hδ, hcoord⟩ :=
    (HasMixedPartialsOn.coord (fun _ : Fin d ↦ (-2 : ℝ)) (fun _ ↦ 2) k).exists_open
  refine HasMixedPartialsOn.of_open zero_lt_one ?_
  have hcomp := hasMixedPartialsOnOpen_comp_coord
    (u := fun j ↦ a j - 1) (v := fun j ↦ b j + 1)
    (a' := fun _ ↦ (-2 : ℝ) - δ) (b' := fun _ ↦ (2 : ℝ) + δ)
    (φ := fun _ ↦ Real.sin) (φ' := fun _ ↦ Real.cos)
    (h := fun y ↦ y k)
    (fun _ ↦ Real.continuous_sin.continuousOn)
    (fun _ ↦ Real.continuous_cos.continuousOn)
    (fun _ t _ ↦ Real.hasDerivAt_sin t)
    (fun _ t _ ↦ ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩)
    hcoord
  exact hcomp.1

private lemma iteratedDeriv_two_trig_line {A B θ C : ℝ}
    (hABC : |A| + |B| + |C| ≤ 1) (s : ℝ) :
    |iteratedDeriv 2 (fun r : ℝ ↦ (1 / 16 : ℝ) *
      (1 - (A * Real.cos (r + θ) + B * Real.cos r + C) ^ 2)) s| ≤ 1 := by
  let φ : ℝ → ℝ := fun r ↦ A * Real.cos (r + θ) + B * Real.cos r + C
  let φ' : ℝ → ℝ := fun r ↦ -(A * Real.sin (r + θ)) - B * Real.sin r
  let φ'' : ℝ → ℝ := fun r ↦ -(A * Real.cos (r + θ)) - B * Real.cos r
  have hφ : ∀ r, HasDerivAt φ (φ' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ A * Real.cos (x + θ)) (-(A * Real.sin (r + θ))) r := by
      have ha : HasDerivAt (fun x : ℝ ↦ x + θ) 1 r := (hasDerivAt_id r).add_const θ
      simpa [mul_neg, mul_one] using (ha.cos).const_mul A
    have h2 : HasDerivAt (fun x : ℝ ↦ B * Real.cos x) (-(B * Real.sin r)) r := by
      simpa [mul_neg] using (Real.hasDerivAt_cos r).const_mul B
    exact (h1.add h2).add_const C
  have hφ' : ∀ r, HasDerivAt φ' (φ'' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(A * Real.sin (x + θ))) (-(A * Real.cos (r + θ))) r := by
      have ha : HasDerivAt (fun x : ℝ ↦ x + θ) 1 r := (hasDerivAt_id r).add_const θ
      have hmul : HasDerivAt (fun x : ℝ ↦ A * Real.sin (x + θ)) (A * Real.cos (r + θ)) r := by
        simpa [mul_one] using (ha.sin).const_mul A
      exact hmul.neg
    have h2 : HasDerivAt (fun x : ℝ ↦ B * Real.sin x) (B * Real.cos r) r :=
      (Real.hasDerivAt_sin r).const_mul B
    exact h1.sub h2
  have hh1 : ∀ r, HasDerivAt (fun x : ℝ ↦ (1 / 16 : ℝ) * (1 - φ x ^ 2))
      (-(1 / 8 : ℝ) * (φ r * φ' r)) r := fun r ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ φ x ^ 2) (φ' r * φ r + φ r * φ' r) r := by
      convert (hφ r).mul (hφ r) using 1
      funext x; exact sq (φ x)
    convert (((hasDerivAt_const r (1 : ℝ)).sub hsq).const_mul (1 / 16 : ℝ)) using 1
    ring
  have hh2 : HasDerivAt (fun x : ℝ ↦ -(1 / 8 : ℝ) * (φ x * φ' x))
      (-(1 / 8 : ℝ) * (φ' s * φ' s + φ s * φ'' s)) s := by
    convert (((hφ s).mul (hφ' s)).const_mul (-(1 / 8 : ℝ))) using 1
  have hder1 : deriv (fun x : ℝ ↦ (1 / 16 : ℝ) * (1 - φ x ^ 2)) =
      fun x : ℝ ↦ -(1 / 8 : ℝ) * (φ x * φ' x) := funext fun r ↦ (hh1 r).deriv
  have hit2 : iteratedDeriv 2 (fun x : ℝ ↦ (1 / 16 : ℝ) * (1 - φ x ^ 2)) s =
      -(1 / 8 : ℝ) * (φ' s * φ' s + φ s * φ'' s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hder1]
    exact hh2.deriv
  change |iteratedDeriv 2 (fun x : ℝ ↦ (1 / 16 : ℝ) * (1 - φ x ^ 2)) s| ≤ 1
  rw [hit2]
  have hφ_le : |φ s| ≤ 1 := by
    calc
      |φ s| ≤ |A * Real.cos (s + θ) + B * Real.cos s| + |C| := abs_add_le _ _
      _ ≤ |A * Real.cos (s + θ)| + |B * Real.cos s| + |C| := by
          linarith [abs_add_le (A * Real.cos (s + θ)) (B * Real.cos s)]
      _ = |A| * |Real.cos (s + θ)| + |B| * |Real.cos s| + |C| := by rw [abs_mul, abs_mul]
      _ ≤ |A| * 1 + |B| * 1 + |C| := by
          have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (s + θ)) (abs_nonneg A)
          have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg B)
          linarith
      _ ≤ 1 := by linarith
  have hφ'_le : |φ' s| ≤ 1 := by
    calc
      |φ' s| ≤ |-(A * Real.sin (s + θ))| + |B * Real.sin s| := abs_sub _ _
      _ = |A| * |Real.sin (s + θ)| + |B| * |Real.sin s| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ |A| * 1 + |B| * 1 := by
          have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (s + θ)) (abs_nonneg A)
          have h2 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one s) (abs_nonneg B)
          linarith
      _ ≤ 1 := by linarith [abs_nonneg C]
  have hφ''_le : |φ'' s| ≤ 1 := by
    calc
      |φ'' s| ≤ |-(A * Real.cos (s + θ))| + |B * Real.cos s| := abs_sub _ _
      _ = |A| * |Real.cos (s + θ)| + |B| * |Real.cos s| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ |A| * 1 + |B| * 1 := by
          have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (s + θ)) (abs_nonneg A)
          have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg B)
          linarith
      _ ≤ 1 := by linarith [abs_nonneg C]
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have hsum : |φ' s * φ' s + φ s * φ'' s| ≤ 2 := by
    calc
      |φ' s * φ' s + φ s * φ'' s| ≤ |φ' s * φ' s| + |φ s * φ'' s| := abs_add_le _ _
      _ = |φ' s| * |φ' s| + |φ s| * |φ'' s| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := by
          have h1 := mul_le_mul hφ'_le hφ'_le (abs_nonneg _) zero_le_one
          have h2 := mul_le_mul hφ_le hφ''_le (abs_nonneg _) zero_le_one
          linarith
      _ = 2 := by norm_num
  linarith

/-- **Joint non-vacuity witness**: a concrete, non-degenerate 2D quantum LCU-CPP setup on
$V = [0, 2]^2$ (volume $4 \ne 1$), a 2-level Hilbert space ($\mathrm{Fin}\, 2$), a nontrivial
mixed density matrix $\rho = \mathrm{diag}(3/4, 1/4)$, a genuinely non-constant unitary family
$G(\mathbf{t}) = \mathrm{diag}(e^{-i(t_0 + t_1)}, e^{-it_0})$ with non-constant observable
$g(\mathbf{t}) = \mathrm{Re}[\mathrm{Tr}(G(\mathbf{t})\rho)]$ satisfying
$g(0, 0) \ne g(\pi/2, 0)$, uniform product density $f = 1/4$, prime Halton bases $(2, 3)$,
$K = 4$ ($N = 2$), and $M = 10$ shots, simultaneously satisfying every hypothesis and yielding
the conclusions of `mcEstimator_lcu_analysis`, `trapezoidEstimator_variance_le`, and
`qmcEstimator_lcu_analysis`. -/
theorem joint_lcu_cpp_nonvacuity_witness :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 2
    let f : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1 / 4
    let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
      Matrix.diagonal ![Complex.exp (-(Complex.I * ((t 0 + t 1 : ℝ) : ℂ))),
        Complex.exp (-(Complex.I * (t 0 : ℂ)))]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]
    let F : Matrix (Fin 2) (Fin 2) ℂ := ∫ t in hyperrect a b, (f t : ℂ) • G t
    let g : (Fin 2 → ℝ) → ℝ := fun t ↦ (G t * ρ).trace.re
    let u : ℕ → Fin 2 → ℝ := fun k j ↦ 2 * haltonPoint (primeHaltonBases 2) k j
    let M₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    hyperrectVolume a b = 4 ∧
    (![(0 : ℝ), 0] ∈ hyperrect a b) ∧
    (![Real.pi / 2, 0] ∈ hyperrect a b) ∧
    g ![0, 0] ≠ g ![Real.pi / 2, 0] ∧
    (∃ (hg_meas : Measurable g) (hP : IsProbabilityMeasure (pdfMeasure volume (hyperrect a b) f)),
      let _ : IsProbabilityMeasure (pdfMeasure volume (hyperrect a b) f) := hP
      let P := mcMeasure 4 (pdfMeasure volume (hyperrect a b) f) 10 g hg_meas
      ∫ ω, mcEstimator 4 10 ω ∂P = (F * ρ).trace.re ∧
      ProbabilityTheory.variance (mcEstimator 4 10) P =
        mcHtConst (hyperrect a b) f G ρ / (10 * 4) +
        mcNiConst (hyperrect a b) f G F ρ / 4) ∧
    (ProbabilityTheory.variance (trapezoidEstimator a b (fun _ ↦ 2) 10 f)
        (trapezoidMeasure a b (fun _ ↦ 2) 10 g) ≤
      trapezoidHtConst a b f g / ((10 : ℝ) * ((2 ^ 2 : ℕ) : ℝ)) +
      ((2 : ℝ) ^ 2 * hyperrectVolume a b * trapezoidNiConst a b M₂) /
        ((10 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 : ℝ) + 1))) ∧
    (∫ ω, qmcEstimator 4 10 ω ∂qmcMeasure u 4 10 g =
      (F * ρ).trace.re + qmcBias a b f g u 4 ∧
     |qmcBias a b f g u 4| ≤
      (hardyKrauseVariation a b g * haltonDiscrepancyConst (primeHaltonBases 2)) *
        ((Real.log (4 : ℝ)) ^ 2 / (4 : ℝ))) := by
  intro a b f G ρ F g u M₂
  have hab : ∀ j : Fin 2, a j ≤ b j := fun _ ↦ by norm_num [a, b]
  have hvol : hyperrectVolume a b = 4 := by
    rw [hyperrectVolume_eq_prod, Fin.prod_univ_two]
    norm_num [a, b]
  have h0_mem : ![(0 : ℝ), 0] ∈ hyperrect a b := by
    rw [mem_hyperrect_iff]; intro j; fin_cases j <;> simp [a, b]
  have hpi_mem : ![Real.pi / 2, 0] ∈ hyperrect a b := by
    rw [mem_hyperrect_iff]; intro j
    match j with
    | 0 =>
      change Real.pi / 2 ∈ Set.Icc (0 : ℝ) 2
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩
    | 1 =>
      change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2
      norm_num
  have hg_eq : ∀ t : Fin 2 → ℝ,
      g t = (3 / 4 : ℝ) * Real.cos (t 0 + t 1) + (1 / 4 : ℝ) * Real.cos (t 0) := fun t ↦ by
    dsimp only [g, G, ρ]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.mul_re]
    have hcexp : ∀ θ : ℝ,
        (Complex.exp (-(Complex.I * (θ : ℂ)))).re = Real.cos θ := fun θ ↦ by
      rw [show -(Complex.I * (θ : ℂ)) = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_neg]
      ring
    rw [hcexp (t 0 + t 1), hcexp (t 0)]
    have h34 : (3 / 4 : ℂ).re = 3 / 4 ∧ (3 / 4 : ℂ).im = 0 := by norm_num
    have h14 : (1 / 4 : ℂ).re = 1 / 4 ∧ (1 / 4 : ℂ).im = 0 := by norm_num
    rw [h34.1, h34.2, h14.1, h14.2]
    ring
  have hnonconst : g ![0, 0] ≠ g ![Real.pi / 2, 0] := by
    rw [hg_eq, hg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, Real.cos_zero,
      Real.cos_pi_div_two]
    norm_num
  have hρ : Cslib.Quantum.IsDensityMatrix ρ := by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
      match i with
      | 0 =>
        change (0 : ℂ) ≤ (3 / 4 : ℂ)
        have h34 : (0 : ℂ) ≤ ((3 / 4 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
        rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat] at h34
        exact h34
      | 1 =>
        change (0 : ℂ) ≤ (1 / 4 : ℂ)
        have h14 : (0 : ℂ) ≤ ((1 / 4 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h14
        exact h14
    · rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
  have hG_unit : ∀ t ∈ hyperrect a b, G t ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun t _ ↦ by
    rw [Matrix.mem_unitaryGroup_iff]
    dsimp only [G]
    have hstar : star (Matrix.diagonal ![Complex.exp (-(Complex.I * ((t 0 + t 1 : ℝ) : ℂ))),
          Complex.exp (-(Complex.I * (t 0 : ℂ)))]) =
        Matrix.diagonal ![Complex.exp (Complex.I * ((t 0 + t 1 : ℝ) : ℂ)),
          Complex.exp (Complex.I * (t 0 : ℂ))] := by
      ext i j
      by_cases hij : i = j
      · subst hij
        match i with
        | 0 =>
          change (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((t 0 + t 1 : ℝ) : ℂ)))) =
            Complex.exp (Complex.I * ((t 0 + t 1 : ℝ) : ℂ))
          rw [← Complex.exp_conj]; congr 1; simp
        | 1 =>
          change (starRingEnd ℂ) (Complex.exp (-(Complex.I * (t 0 : ℂ)))) =
            Complex.exp (Complex.I * (t 0 : ℂ))
          rw [← Complex.exp_conj]; congr 1; simp
      · simp [Matrix.star_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    rw [hstar, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp [← Complex.exp_add]
  have hFG_cont : Continuous (fun t ↦ (f t : ℂ) • G t) := by
    have hdecomp : (fun t ↦ (f t : ℂ) • G t) = fun t ↦
        ((1 / 4 : ℂ) * Complex.exp (-(Complex.I * ((t 0 + t 1 : ℝ) : ℂ)))) •
          Matrix.single (0 : Fin 2) 0 (1 : ℂ) +
        ((1 / 4 : ℂ) * Complex.exp (-(Complex.I * (t 0 : ℂ)))) •
          Matrix.single (1 : Fin 2) 1 (1 : ℂ) := by
      funext t; ext i j
      fin_cases i <;> fin_cases j <;> simp [f, G]
    rw [hdecomp]
    exact Continuous.add
      ((smulMatCLMWitness _).continuous.comp (by fun_prop))
      ((smulMatCLMWitness _).continuous.comp (by fun_prop))
  have hf_int : IntegrableOn f (hyperrect a b) :=
    continuousOn_const.integrableOn_compact (isCompact_hyperrect a b)
  have hf_one : ∫ t in hyperrect a b, f t = 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_hyperrect hab, hvol]
    norm_num [f]
  have hFG_int : IntegrableOn (fun t ↦ (f t : ℂ) • G t) (hyperrect a b) :=
    hFG_cont.continuousOn.integrableOn_compact (isCompact_hyperrect a b)
  have hg_cont : Continuous g := by
    have : g = fun t ↦ (3 / 4 : ℝ) * Real.cos (t 0 + t 1) + (1 / 4 : ℝ) * Real.cos (t 0) :=
      funext hg_eq
    rw [this]; fun_prop
  have hg_meas : Measurable g := hg_cont.measurable
  have hP : IsProbabilityMeasure (pdfMeasure volume (hyperrect a b) f) :=
    isProbabilityMeasure_pdfMeasure_of_measurableSet (measurableSet_hyperrect a b)
      (fun _ _ ↦ by norm_num [f]) hf_int hf_one
  have hmc := mcEstimator_lcu_analysis (measurableSet_hyperrect a b)
    (fun _ _ ↦ by norm_num [f]) hf_int hf_one hG_unit hρ rfl hFG_int hg_meas
    (K := 4) (M := 10) (by omega) (by omega)
  have hg_bdd : ∀ t ∈ hyperrect a b, g t ∈ Set.Icc (-1 : ℝ) 1 := fun t ht ↦
    re_trace_unitary_mul_densityMatrix_mem_Icc (hG_unit t ht) hρ
  have htr_c2 : ∀ j (x : Fin 2 → ℝ), x ∈ hyperrect a b →
      ContDiffOn ℝ 2 (fun s ↦ f (Function.update x j s) ^ 2 *
        (1 - g (Function.update x j s) ^ 2)) (Set.Icc (a j) (b j)) := by
    intro j x _
    match j with
    | 0 =>
      have hfun : (fun s : ℝ ↦ f (Function.update x 0 s) ^ 2 *
          (1 - g (Function.update x 0 s) ^ 2)) =
          fun s : ℝ ↦ (1 / 16 : ℝ) *
            (1 - ((3 / 4 : ℝ) * Real.cos (s + x 1) + (1 / 4 : ℝ) * Real.cos s) ^ 2) := by
        funext s; rw [hg_eq]
        simp only [f, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        ring
      rw [hfun]
      exact ContDiff.contDiffOn (by fun_prop)
    | 1 =>
      have hfun : (fun s : ℝ ↦ f (Function.update x 1 s) ^ 2 *
          (1 - g (Function.update x 1 s) ^ 2)) =
          fun s : ℝ ↦ (1 / 16 : ℝ) *
            (1 - ((3 / 4 : ℝ) * Real.cos (x 0 + s) + (1 / 4 : ℝ) * Real.cos (x 0)) ^ 2) := by
        funext s; rw [hg_eq]
        simp only [f, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        ring
      rw [hfun]
      exact ContDiff.contDiffOn (by fun_prop)
  have htr_M2 : ∀ j (x : Fin 2 → ℝ), x ∈ hyperrect a b → ∀ s,
      |iteratedDerivWithin 2 (fun r ↦ f (Function.update x j r) ^ 2 *
        (1 - g (Function.update x j r) ^ 2)) (Set.Icc (a j) (b j)) s| ≤ M₂ j j := by
    intro j x _ s
    by_cases hs : s ∈ Set.Icc (a j) (b j)
    · have hu : UniqueDiffOn ℝ (Set.Icc (a j) (b j)) :=
        uniqueDiffOn_Icc (by norm_num [a, b])
      match j with
      | 0 =>
        have hfun : (fun r : ℝ ↦ f (Function.update x 0 r) ^ 2 *
            (1 - g (Function.update x 0 r) ^ 2)) =
            fun r : ℝ ↦ (1 / 16 : ℝ) *
              (1 - ((3 / 4 : ℝ) * Real.cos (r + x 1) + (1 / 4 : ℝ) * Real.cos r + 0) ^ 2) := by
          funext r; rw [hg_eq]
          simp only [f, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          ring
        have hcd0 : ContDiff ℝ 2 (fun r : ℝ ↦ (1 / 16 : ℝ) *
            (1 - ((3 / 4 : ℝ) * Real.cos (r + x 1) + (1 / 4 : ℝ) * Real.cos r + 0) ^ 2)) := by
          fun_prop
        rw [hfun, iteratedDerivWithin_eq_iteratedDeriv hu hcd0.contDiffAt hs]
        exact iteratedDeriv_two_trig_line (by norm_num) s
      | 1 =>
        have hfun : (fun r : ℝ ↦ f (Function.update x 1 r) ^ 2 *
            (1 - g (Function.update x 1 r) ^ 2)) =
            fun r : ℝ ↦ (1 / 16 : ℝ) *
              (1 - ((3 / 4 : ℝ) * Real.cos (r + x 0) + (0 : ℝ) * Real.cos r +
                (1 / 4 : ℝ) * Real.cos (x 0)) ^ 2) := by
          funext r; rw [hg_eq]
          simp only [f, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          rw [add_comm (x 0) r]
          ring
        rw [hfun, iteratedDerivWithin_eq_iteratedDeriv hu
          ((by fun_prop : ContDiff ℝ 2 (fun r : ℝ ↦ (1 / 16 : ℝ) *
            (1 - ((3 / 4 : ℝ) * Real.cos (r + x 0) + (0 : ℝ) * Real.cos r +
              (1 / 4 : ℝ) * Real.cos (x 0)) ^ 2))).contDiffAt)
          hs]
        refine iteratedDeriv_two_trig_line ?_ s
        norm_num
        linarith [Real.abs_cos_le_one (x 0)]
    · have hnot : ¬ UniqueDiffWithinAt ℝ (Set.Icc (a j) (b j)) s := fun hu ↦
        hs ((isClosed_Icc (α := ℝ)).closure_eq ▸ hu.mem_closure)
      rw [iteratedDerivWithin_succ, derivWithin, fderivWithin_zero_of_not_uniqueDiffWithinAt hnot]
      norm_num [M₂]
  let p : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let φ : Fin 2 → ℝ → ℝ := fun _ r ↦ 2 * r
  let φ' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 2
  have hf_prod : ∀ t : Fin 2 → ℝ, f t = ∏ j : Fin 2, p j (t j) := fun t ↦ by
    rw [Fin.prod_univ_two]; norm_num [f, p]
  have hF_prod : F = ∫ t in hyperrect a b, ((∏ j : Fin 2, p j (t j) : ℝ) : ℂ) • G t := by
    dsimp only [F]; simp_rw [← hf_prod]
  have hFG_prod : IntegrableOn (fun t ↦ ((∏ j : Fin 2, p j (t j) : ℝ) : ℂ) • G t)
      (hyperrect a b) := by
    simpa only [← hf_prod] using hFG_int
  have hg_smooth : HasMixedPartialsOn a b g := by
    have hdecomp : g = fun t ↦
        ((3 / 4 : ℝ) * (Real.cos (t 0) * Real.cos (t 1) - Real.sin (t 0) * Real.sin (t 1))) -
          ((0 : ℝ) - (1 / 4 : ℝ) * Real.cos (t 0)) := by
      funext t; rw [hg_eq, Real.cos_add]; ring
    rw [hdecomp]
    have hc0 := hasMixedPartialsOn_cos_coord a b 0
    have hc1 := hasMixedPartialsOn_cos_coord a b 1
    have hs0 := hasMixedPartialsOn_sin_coord a b 0
    have hs1 := hasMixedPartialsOn_sin_coord a b 1
    exact ((HasMixedPartialsOn.const a b (3 / 4)).mul ((hc0.mul hc1).sub (hs0.mul hs1))).sub
      ((HasMixedPartialsOn.const a b 0).sub ((HasMixedPartialsOn.const a b (1 / 4)).mul hc0))
  have hqmc := qmcEstimator_lcu_analysis hab
    (p := p) (φ := φ) (φ' := φ')
    (fun _ ↦ continuousOn_const)
    (fun _ r₁ r₂ h ↦ by dsimp only [φ]; linarith)
    (fun _ ↦ continuous_const.mul continuous_id)
    (fun _ ↦ continuous_const)
    (fun _ r ↦ by simpa [φ, φ'] using (hasDerivAt_id r).const_mul (2 : ℝ))
    (fun _ _ _ ↦ by norm_num [φ'])
    (fun _ ↦ by norm_num [φ, a])
    (fun _ ↦ by norm_num [φ, b])
    (fun _ _ _ ↦ by norm_num [p, φ'])
    hF_prod hFG_prod hG_unit hρ hg_smooth
    (fun j ↦ primeHaltonBases_ge_two j) (fun _ _ hij ↦ primeHaltonBases_coprime hij)
    (K := 4) (M := 10) (by omega) (by omega)
  have htr := trapezoidEstimator_variance_le (d := 2) (by omega) hab (N := 2) (M := 10)
    (by omega) (by omega) hg_bdd
    ((continuous_const.pow 2).mul (continuous_const.sub (hg_cont.pow 2))).continuousOn
    (fun _ _ ↦ by norm_num [M₂]) htr_c2 htr_M2
  refine ⟨hvol, h0_mem, hpi_mem, hnonconst, ⟨hg_meas, hP, hmc.1, hmc.2.1⟩, htr, ?_⟩
  have hfp : (fun t : Fin 2 → ℝ ↦ ∏ j : Fin 2, p j (t j)) = f := funext fun t ↦ (hf_prod t).symm
  dsimp only [φ] at hqmc
  rw [hfp] at hqmc
  exact ⟨hqmc.1, hqmc.2.1⟩

end Papers.arxiv_2509_14451
