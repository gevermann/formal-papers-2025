module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2509_08726.Convergence

/-!
# Joint Intended-Domain Non-Vacuity Witness for DNSGD

Concrete non-degenerate instantiation demonstrating that all standing assumptions of Theorem 1
(`Papers.arxiv_2509_08726.thm_main_mean_stationarity`) and Corollary 1
(`Papers.arxiv_2509_08726.cor_main_initial_lyapunov_bound`,
`Papers.arxiv_2509_08726.cor_main_local_agent_stationarity`) are jointly inhabited on a
connected 2-agent network with heterogeneous, nonconvex, globally non-Lipschitz
`(3, (log 2)⁻¹)`-smooth local objectives and a non-degenerate Rademacher stochastic gradient
oracle.

## Main declarations

- `Papers.arxiv_2509_08726.dnsgd_nonvacuity_witness`
-/

@[expose] public section

open MeasureTheory
open scoped Gradient ENNReal

namespace Papers.arxiv_2509_08726

section NonVacuity

/-- **Joint intended-domain non-vacuity witness:** on the connected 2-agent network
`⊤ : SimpleGraph (Fin 2)` with doubly stochastic symmetric mixing matrix
`W = Matrix.of (fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5)`, heterogeneous
nonconvex, globally non-Lipschitz `(3, (log 2)⁻¹)`-smooth local objectives
`f 0 x = exp x - sin x` and `f 1 x = exp x + sin x` (with `f(x) = exp x ≥ 0`), bounded gradient
dissimilarity `\zeta = 1`, and a non-degenerate Rademacher stochastic gradient oracle
(`\sigma = 1`), all assumptions of Theorem 1 and Corollary 1 are jointly inhabited. -/
theorem dnsgd_nonvacuity_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5
    let f : Fin 2 → ℝ → ℝ := fun i x ↦
      if i = 0 then Real.exp x - Real.sin x else Real.exp x + Real.sin x
    let gradF : Fin 2 → ℝ → Bool → ℝ := fun i x ξ ↦
      gradient (f i) x + if ξ then (1 : ℝ) else -1
    let D : Fin 2 → Measure Bool := fun _ ↦
      ((1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false)
    IsNetworkMixingMatrix (⊤ : SimpleGraph (Fin 2)) W ∧
      IsLowerBounded (globalObj f) ∧
      (∀ i : Fin 2, Optimization.IsLocalL0L1Smooth 3 (Real.log 2)⁻¹ (f i)) ∧
      HasBoundedGradDissimilarity f 1 ∧
      (∀ i : Fin 2, IsProbabilityMeasure (D i)) ∧
      IsStochasticGradOracle D f gradF 1 := by
  intro W f gradF D
  have hmix : IsNetworkMixingMatrix (⊤ : SimpleGraph (Fin 2)) W :=
    isNetworkMixingMatrix_finTwo_witness.1
  have hf0_deriv : ∀ x : ℝ, HasDerivAt (f 0) (Real.exp x - Real.cos x) x := fun x ↦ by
    have : f 0 = fun y ↦ Real.exp y - Real.sin y := rfl
    rw [this]
    exact (Real.hasDerivAt_exp x).sub (Real.hasDerivAt_sin x)
  have hf1_deriv : ∀ x : ℝ, HasDerivAt (f 1) (Real.exp x + Real.cos x) x := fun x ↦ by
    have : f 1 = fun y ↦ Real.exp y + Real.sin y := rfl
    rw [this]
    exact (Real.hasDerivAt_exp x).add (Real.hasDerivAt_sin x)
  have hg0 : ∀ x : ℝ, gradient (f 0) x = Real.exp x - Real.cos x := fun x ↦
    (hf0_deriv x).hasGradientAt.gradient
  have hg1 : ∀ x : ℝ, gradient (f 1) x = Real.exp x + Real.cos x := fun x ↦
    (hf1_deriv x).hasGradientAt.gradient
  have hglob_eq : ∀ x : ℝ, globalObj f x = Real.exp x := fun x ↦ by
    rw [globalObj_apply,
      TauCeti.finiteMean_eq_inv_smul_sum (z := fun i : Fin 2 ↦ f i x), Fin.sum_univ_two]
    have hf0 : f 0 x = Real.exp x - Real.sin x := rfl
    have hf1 : f 1 x = Real.exp x + Real.sin x := rfl
    rw [hf0, hf1]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hbdd : IsLowerBounded (globalObj f) := ⟨0, by
    rintro _ ⟨x, rfl⟩
    rw [hglob_eq x]
    exact (Real.exp_pos x).le⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hinv_le_two : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlog2_pos (by norm_num)]
    linarith
  have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ |x - y| := fun x y ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z)
      (Set.mem_univ y) (Set.mem_univ x)
    simp only [Real.norm_eq_abs] at h
    linarith
  have hexp_lip : ∀ x y : ℝ, (Real.log 2)⁻¹ * |x - y| ≤ 1 →
      |Real.exp x - Real.exp y| ≤ (Real.log 2)⁻¹ * Real.exp x * |x - y| := by
    intro x y hxy
    have hexp := Optimization.isLocalL0L1Smooth_exp_mul (L := 1) zero_lt_one
    have hg_exp : ∀ z : ℝ, gradient (fun u : ℝ ↦ Real.exp (1 * u)) z = Real.exp z := fun z ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (1 * u)) (Real.exp z) z := by
        simpa using Real.hasDerivAt_exp z
      exact hd.hasGradientAt.gradient
    have hxy' : (1 / Real.log 2) * ‖x - y‖ ≤ 1 := by
      simpa [one_div, Real.norm_eq_abs] using hxy
    have hsub := hexp.norm_gradient_sub_le (x := x) (y := y) hxy'
    rw [hg_exp x, hg_exp y, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos x)] at hsub
    simpa [one_div] using hsub
  have hsmooth : ∀ i : Fin 2, Optimization.IsLocalL0L1Smooth 3 (Real.log 2)⁻¹ (f i) := by
    intro i
    fin_cases i
    · refine ⟨by norm_num, inv_nonneg.2 hlog2_pos.le,
        fun x ↦ (hf0_deriv x).differentiableAt, fun {x y} hxy ↦ ?_⟩
      change ‖gradient (f 0) x - gradient (f 0) y‖ ≤
        (3 + (Real.log 2)⁻¹ * ‖gradient (f 0) x‖) * ‖x - y‖
      rw [hg0 x, hg0 y, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hxy' : (Real.log 2)⁻¹ * |x - y| ≤ 1 := by simpa [Real.norm_eq_abs] using hxy
      have htri1 : |(Real.exp x - Real.cos x) - (Real.exp y - Real.cos y)| ≤
          |Real.exp x - Real.exp y| + |Real.cos x - Real.cos y| := by
        have heq : (Real.exp x - Real.cos x) - (Real.exp y - Real.cos y) =
            (Real.exp x - Real.exp y) - (Real.cos x - Real.cos y) := by ring
        rw [heq]
        exact abs_sub _ _
      have hexp_bd : Real.exp x ≤ 1 + |Real.exp x - Real.cos x| := by
        have h2 := abs_add_le (Real.exp x - Real.cos x) (Real.cos x)
        rw [sub_add_cancel] at h2
        linarith [le_abs_self (Real.exp x), Real.abs_cos_le_one x]
      have he1 := hexp_lip x y hxy'
      have hc1 := hcos_lip x y
      have he2 : (Real.log 2)⁻¹ * Real.exp x ≤ 2 + (Real.log 2)⁻¹ * |Real.exp x - Real.cos x| := by
        have hm := mul_le_mul_of_nonneg_left hexp_bd (inv_nonneg.2 hlog2_pos.le)
        linarith
      have he3 : (Real.log 2)⁻¹ * Real.exp x * |x - y| ≤
          (2 + (Real.log 2)⁻¹ * |Real.exp x - Real.cos x|) * |x - y| :=
        mul_le_mul_of_nonneg_right he2 (abs_nonneg (x - y))
      calc |(Real.exp x - Real.cos x) - (Real.exp y - Real.cos y)|
          ≤ |Real.exp x - Real.exp y| + |Real.cos x - Real.cos y| := htri1
        _ ≤ (Real.log 2)⁻¹ * Real.exp x * |x - y| + 1 * |x - y| := by linarith
        _ ≤ (2 + (Real.log 2)⁻¹ * |Real.exp x - Real.cos x|) * |x - y| + 1 * |x - y| := by
            linarith
        _ = (3 + (Real.log 2)⁻¹ * |Real.exp x - Real.cos x|) * |x - y| := by ring
    · refine ⟨by norm_num, inv_nonneg.2 hlog2_pos.le,
        fun x ↦ (hf1_deriv x).differentiableAt, fun {x y} hxy ↦ ?_⟩
      change ‖gradient (f 1) x - gradient (f 1) y‖ ≤
        (3 + (Real.log 2)⁻¹ * ‖gradient (f 1) x‖) * ‖x - y‖
      rw [hg1 x, hg1 y, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hxy' : (Real.log 2)⁻¹ * |x - y| ≤ 1 := by simpa [Real.norm_eq_abs] using hxy
      have htri1 : |(Real.exp x + Real.cos x) - (Real.exp y + Real.cos y)| ≤
          |Real.exp x - Real.exp y| + |Real.cos x - Real.cos y| := by
        have heq : (Real.exp x + Real.cos x) - (Real.exp y + Real.cos y) =
            (Real.exp x - Real.exp y) + (Real.cos x - Real.cos y) := by ring
        rw [heq]
        exact abs_add_le _ _
      have hexp_bd : Real.exp x ≤ 1 + |Real.exp x + Real.cos x| := by
        have h2 := abs_sub (Real.exp x + Real.cos x) (Real.cos x)
        rw [add_sub_cancel_right] at h2
        linarith [le_abs_self (Real.exp x), Real.abs_cos_le_one x]
      have he1 := hexp_lip x y hxy'
      have hc1 := hcos_lip x y
      have he2 : (Real.log 2)⁻¹ * Real.exp x ≤ 2 + (Real.log 2)⁻¹ * |Real.exp x + Real.cos x| := by
        have hm := mul_le_mul_of_nonneg_left hexp_bd (inv_nonneg.2 hlog2_pos.le)
        linarith
      have he3 : (Real.log 2)⁻¹ * Real.exp x * |x - y| ≤
          (2 + (Real.log 2)⁻¹ * |Real.exp x + Real.cos x|) * |x - y| :=
        mul_le_mul_of_nonneg_right he2 (abs_nonneg (x - y))
      calc |(Real.exp x + Real.cos x) - (Real.exp y + Real.cos y)|
          ≤ |Real.exp x - Real.exp y| + |Real.cos x - Real.cos y| := htri1
        _ ≤ (Real.log 2)⁻¹ * Real.exp x * |x - y| + 1 * |x - y| := by linarith
        _ ≤ (2 + (Real.log 2)⁻¹ * |Real.exp x + Real.cos x|) * |x - y| + 1 * |x - y| := by
            linarith
        _ = (3 + (Real.log 2)⁻¹ * |Real.exp x + Real.cos x|) * |x - y| := by ring
  have hg_glob : ∀ x : ℝ, gradient (globalObj f) x = Real.exp x := fun x ↦ by
    have h1 := gradient_globalObj (f := f) (x := x)
      (fun j ↦ (hsmooth j).differentiable.differentiableAt)
    rw [h1, TauCeti.finiteMean_eq_inv_smul_sum (z := fun i : Fin 2 ↦ gradient (f i) x),
      Fin.sum_univ_two, hg0 x, hg1 x]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hdiss : HasBoundedGradDissimilarity f 1 := by
    refine ⟨by norm_num, fun i x ↦ ?_⟩
    fin_cases i
    · change ‖gradient (f 0) x - gradient (globalObj f) x‖ ≤ 1
      rw [hg0 x, hg_glob x, Real.norm_eq_abs]
      have heq : (Real.exp x - Real.cos x) - Real.exp x = -Real.cos x := by ring
      rw [heq, abs_neg]
      exact Real.abs_cos_le_one x
    · change ‖gradient (f 1) x - gradient (globalObj f) x‖ ≤ 1
      rw [hg1 x, hg_glob x, Real.norm_eq_abs]
      have heq : (Real.exp x + Real.cos x) - Real.exp x = Real.cos x := by ring
      rw [heq]
      exact Real.abs_cos_le_one x
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure (D i) := fun _ ↦ by
    refine ⟨?_⟩
    dsimp only [D]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    simpa [one_div] using ENNReal.inv_two_add_inv_two
  have hhalf_ne_top : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  have horacle : IsStochasticGradOracle D f gradF 1 := by
    have : ∀ i : Fin 2, IsProbabilityMeasure (D i) := hprob
    refine
      { sigma_pos := by norm_num
        meas_gradF := fun i ↦ by
          have hg_cont : Continuous (gradient (f i)) := by
            fin_cases i
            · change Continuous (gradient (f 0))
              have heq : gradient (f 0) = fun x ↦ Real.exp x - Real.cos x := funext hg0
              rw [heq]; fun_prop
            · change Continuous (gradient (f 1))
              have heq : gradient (f 1) = fun x ↦ Real.exp x + Real.cos x := funext hg1
              rw [heq]; fun_prop
          have hb_meas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
            Measurable.of_discrete
          exact (hg_cont.measurable.comp measurable_fst).add (hb_meas.comp measurable_snd)
        integrable := fun i x ↦ by
          dsimp only [D]
          exact Integrable.add_measure
            ((integrable_dirac (by simp)).smul_measure hhalf_ne_top)
            ((integrable_dirac (by simp)).smul_measure hhalf_ne_top)
        unbiased := fun i x ↦ by
          dsimp only [D, gradF]
          rw [integral_add_measure
              ((integrable_dirac (by simp)).smul_measure hhalf_ne_top)
              ((integrable_dirac (by simp)).smul_measure hhalf_ne_top),
            integral_smul_measure, integral_smul_measure,
            integral_dirac, integral_dirac]
          simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_div, ENNReal.toReal_one,
            ENNReal.toReal_ofNat, smul_eq_mul]
          ring
        integrable_sq := fun i x ↦ by
          dsimp only [D]
          exact Integrable.add_measure
            ((integrable_dirac (by simp)).smul_measure hhalf_ne_top)
            ((integrable_dirac (by simp)).smul_measure hhalf_ne_top)
        variance_le := fun i x ↦ by
          dsimp only [D, gradF]
          rw [integral_add_measure
              ((integrable_dirac (by simp)).smul_measure hhalf_ne_top)
              ((integrable_dirac (by simp)).smul_measure hhalf_ne_top),
            integral_smul_measure, integral_smul_measure,
            integral_dirac, integral_dirac]
          simp only [↓reduceIte, Bool.false_eq_true, add_sub_cancel_left, Real.norm_eq_abs,
            abs_one, abs_neg, one_pow, ENNReal.toReal_div, ENNReal.toReal_one,
            ENNReal.toReal_ofNat, smul_eq_mul]
          norm_num }
  exact ⟨hmix, hbdd, hsmooth, hdiss, hprob, horacle⟩

end NonVacuity

end Papers.arxiv_2509_08726
