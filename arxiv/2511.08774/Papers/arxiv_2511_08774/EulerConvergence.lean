module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.EulerPosConvergence

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Full Two-Sided Euler Convergence (`lemma_euler_cv`, Section 3.3)

Formalization in Lean with standard axioms of the full Section 3.3 Euler convergence estimate
`lemma_euler_cv`, bounding position error `‖x_k(s_i) - x_k^i‖`, rescaled weight error
`|ω̃_k(s_i) - ω_k^i|`, rescaled mass error `|ρ̃_k(s_i) - ρ_k^i|`, and discrete a priori bounds
`|ω_k^i|` and `|ρ_k^i|` uniformly on `[⌊t / Δs⌋, ⌊T / Δs⌋] ⊂ (-ℓ, +∞)`.

## Main declarations

* `Papers.arxiv_2511_08774.lemma_euler_cv`: Lemma `lemma_euler_cv` of Section 3.3.

## Source correspondence

Formalizes Lemma `lemma_euler_cv` (including `(eq_bound_x(s)-x^j)`, `(eq_bound_omega_w)`,
`(eq_bound_rho_rho)`, `(eq_lemma_bound_rhokj_cst)`, and the surrounding Section 3.3 a priori
bounds) of R. Bailo, J. Binard, P. Degond, P. Noble,
*A Particle method for stationary transport equations* (`arXiv:2511.08774v1`).

## Formalization Notes

See `Papers/arxiv_2511_08774/DiscreteScheme.lean` for the backward-step erratum in
`(eq_syst_part_discret)`. `lemma_euler_cv` is stated and proved for the canonical explicit
two-sided scheme `(eulerPos, eulerWeight, eulerRho)` for `0 < Δs ≤ Δ₀`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2511_08774

open TauCeti

private lemma abs_fderivDivergence_le {d : ℕ} {a : CoordinateSpace d → CoordinateSpace d}
    {x : CoordinateSpace d} (ha : DifferentiableAt ℝ a x) :
    |MeasureTheory.fderivDivergence a x| ≤ (d : ℝ) * ‖fderiv ℝ a x‖ := by
  rw [MeasureTheory.fderivDivergence_apply]
  calc |∑ j : Fin d, fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j 1)|
      ≤ ∑ j : Fin d, |fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, ‖fderiv ℝ a x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hp := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x ha.hasFDerivAt
        change |fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) x
            (EuclideanSpace.single j (1 : ℝ))| ≤ ‖fderiv ℝ a x‖
        rw [hp.fderiv, ← Real.norm_eq_abs]
        calc ‖(((fderiv ℝ a x) (EuclideanSpace.single j (1 : ℝ))) j : ℝ)‖
            ≤ ‖(fderiv ℝ a x) (EuclideanSpace.single j (1 : ℝ))‖ := PiLp.norm_apply_le _ j
          _ ≤ ‖fderiv ℝ a x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ a x).le_opNorm _
          _ ≤ ‖fderiv ℝ a x‖ * 1 := by gcongr; rw [PiLp.norm_single, norm_one]
          _ = ‖fderiv ℝ a x‖ := mul_one _
    _ = (d : ℝ) * ‖fderiv ℝ a x‖ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma abs_fderivDivergence_sub_le {d : ℕ} {a : CoordinateSpace d → CoordinateSpace d}
    {x y : CoordinateSpace d} (hx : DifferentiableAt ℝ a x) (hy : DifferentiableAt ℝ a y) :
    |MeasureTheory.fderivDivergence a x - MeasureTheory.fderivDivergence a y| ≤
      (d : ℝ) * ‖fderiv ℝ a x - fderiv ℝ a y‖ := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply,
    ← Finset.sum_sub_distrib]
  calc |∑ j : Fin d, (fderiv ℝ (fun z ↦ a z j) x (EuclideanSpace.single j 1) -
          fderiv ℝ (fun z ↦ a z j) y (EuclideanSpace.single j 1))|
      ≤ ∑ j : Fin d, |fderiv ℝ (fun z ↦ a z j) x (EuclideanSpace.single j 1) -
          fderiv ℝ (fun z ↦ a z j) y (EuclideanSpace.single j 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, ‖fderiv ℝ a x - fderiv ℝ a y‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpx := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hx.hasFDerivAt
        have hpy := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y hy.hasFDerivAt
        change |fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) x
            (EuclideanSpace.single j (1 : ℝ)) -
            fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) y
              (EuclideanSpace.single j (1 : ℝ))| ≤ ‖fderiv ℝ a x - fderiv ℝ a y‖
        rw [hpx.fderiv, hpy.fderiv, ← Real.norm_eq_abs]
        calc ‖(((fderiv ℝ a x - fderiv ℝ a y) (EuclideanSpace.single j (1 : ℝ))) j : ℝ)‖
            ≤ ‖(fderiv ℝ a x - fderiv ℝ a y) (EuclideanSpace.single j (1 : ℝ))‖ :=
              PiLp.norm_apply_le _ j
          _ ≤ ‖fderiv ℝ a x - fderiv ℝ a y‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
              (fderiv ℝ a x - fderiv ℝ a y).le_opNorm _
          _ ≤ ‖fderiv ℝ a x - fderiv ℝ a y‖ * 1 := by
              gcongr; rw [PiLp.norm_single, norm_one]
          _ = ‖fderiv ℝ a x - fderiv ℝ a y‖ := mul_one _
    _ = (d : ℝ) * ‖fderiv ℝ a x - fderiv ℝ a y‖ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma seq_weight_err_le {w_ex w_eul div_ex div_eul : ℕ → ℝ}
    {N : ℕ} {sgn Δs Mdiv C₁ C₂ K_div C_Φ T_span ε_pow : ℝ}
    (hsgn : |sgn| = 1) (hΔ : 0 ≤ Δs) (hMdiv : 0 ≤ Mdiv) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K_div) (hCΦ : 0 ≤ C_Φ) (hT : 0 ≤ T_span) (hε : 0 ≤ ε_pow)
    (hinit : w_ex 0 - w_eul 0 = 0)
    (hdiv_bd : ∀ n < N, |div_eul n| ≤ Mdiv)
    (hdiv_diff : ∀ n < N, |div_ex n - div_eul n| ≤ K_div * C_Φ * Δs)
    (hw_bd : ∀ n < N, |w_ex n| ≤ Δs * C₁ * ε_pow)
    (htay : ∀ n < N,
      |w_ex (n + 1) - (w_ex n + sgn * Δs * (div_ex n * w_ex n))| ≤ C₂ * ε_pow * Δs ^ 3)
    (heul : ∀ n < N, w_eul (n + 1) = w_eul n * (1 + sgn * Δs * div_eul n))
    (hN_span : (N : ℝ) * Δs ≤ T_span) :
    ∀ n ≤ N, |w_ex n - w_eul n| ≤
      ((C₁ * (K_div * C_Φ) + C₂) * T_span * Real.exp (Mdiv * T_span)) * Δs ^ 2 * ε_pow := by
  let C_step : ℝ := C₁ * (K_div * C_Φ) + C₂
  have hC_step : 0 ≤ C_step := by positivity
  have hgr := discrete_gronwall_zero
    (e := fun n ↦ |w_ex n - w_eul n|) (N := N) (α := Mdiv) (β := C_step * Δs * ε_pow)
    (Δs := Δs) hMdiv (by positivity) hΔ (by simp [hinit]) ?_
  · intro n hn
    have hn_span : (n : ℝ) * Δs ≤ T_span :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔ).trans hN_span
    calc |w_ex n - w_eul n|
        ≤ (n : ℝ) * (C_step * Δs * ε_pow) * Δs ^ 2 * Real.exp (Mdiv * (n : ℝ) * Δs) := hgr n hn
      _ = C_step * ((n : ℝ) * Δs) * Real.exp (Mdiv * ((n : ℝ) * Δs)) * Δs ^ 2 * ε_pow := by
          ring
      _ ≤ C_step * T_span * Real.exp (Mdiv * T_span) * Δs ^ 2 * ε_pow := by gcongr
  · intro n hn
    have hsplit : w_ex (n + 1) - w_eul (n + 1) =
        (w_ex n - w_eul n) * (1 + sgn * Δs * div_eul n) +
        sgn * Δs * w_ex n * (div_ex n - div_eul n) +
        (w_ex (n + 1) - (w_ex n + sgn * Δs * (div_ex n * w_ex n))) := by
      rw [heul n hn]; ring
    have hmul_bd : |1 + sgn * Δs * div_eul n| ≤ 1 + Mdiv * Δs := by
      calc |1 + sgn * Δs * div_eul n|
          ≤ |1| + |sgn * Δs * div_eul n| := abs_add_le _ _
        _ = 1 + Δs * |div_eul n| := by
            rw [abs_one, abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
        _ ≤ 1 + Mdiv * Δs := add_le_add le_rfl (by
            rw [mul_comm Mdiv Δs]
            exact mul_le_mul_of_nonneg_left (hdiv_bd n hn) hΔ)
    have ht1 : |w_ex n - w_eul n| * |1 + sgn * Δs * div_eul n| ≤
        |w_ex n - w_eul n| * (1 + Mdiv * Δs) :=
      mul_le_mul_of_nonneg_left hmul_bd (abs_nonneg _)
    have ht2 : |sgn * Δs| * |w_ex n| * |div_ex n - div_eul n| ≤
        Δs * (Δs * C₁ * ε_pow) * (K_div * C_Φ * Δs) := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_bd n hn) hΔ) (hdiv_diff n hn)
        (abs_nonneg _) (by positivity)
    calc |w_ex (n + 1) - w_eul (n + 1)|
        ≤ |w_ex n - w_eul n| * |1 + sgn * Δs * div_eul n| +
            |sgn * Δs| * |w_ex n| * |div_ex n - div_eul n| +
            |w_ex (n + 1) - (w_ex n + sgn * Δs * (div_ex n * w_ex n))| := by
          rw [hsplit]
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul]) (by rw [abs_mul, abs_mul]))) le_rfl)
      _ ≤ |w_ex n - w_eul n| * (1 + Mdiv * Δs) +
            Δs * (Δs * C₁ * ε_pow) * (K_div * C_Φ * Δs) + C₂ * ε_pow * Δs ^ 3 :=
          add_le_add (add_le_add ht1 ht2) (htay n hn)
      _ = (1 + Mdiv * Δs) * |w_ex n - w_eul n| + (C_step * Δs * ε_pow) * Δs ^ 2 := by
          dsimp only [C_step]; ring

private lemma seq_rho_err_le {w_ex w_eul r_ex r_eul a0_ex a0_eul S_ex S_eul : ℕ → ℝ}
    {N : ℕ} {sgn Δs Ma0 Mda0 MdS MS C₁ C₃₀ C₃₂ C_Φ C_ω T_span ε_pow : ℝ}
    (hsgn : |sgn| = 1) (hΔ : 0 ≤ Δs) (hMa0 : 0 ≤ Ma0) (hMda0 : 0 ≤ Mda0) (hMdS : 0 ≤ MdS)
    (hMS : 0 ≤ MS) (hC₁ : 0 ≤ C₁) (hC₃₀ : 0 ≤ C₃₀) (hC₃₂ : 0 ≤ C₃₂) (hCΦ : 0 ≤ C_Φ)
    (hCω : 0 ≤ C_ω) (hT : 0 ≤ T_span) (hε : 0 ≤ ε_pow)
    (hinit : r_ex 0 - r_eul 0 = 0)
    (ha0_bd : ∀ n < N, |a0_eul n| ≤ Ma0)
    (hS_bd : ∀ n < N, |S_eul n| ≤ MS)
    (ha0_diff : ∀ n < N, |a0_ex n - a0_eul n| ≤ Mda0 * C_Φ * Δs)
    (hS_diff : ∀ n < N, |S_ex n - S_eul n| ≤ MdS * C_Φ * Δs)
    (hw_bd : ∀ n < N, |w_ex n| ≤ Δs * C₁ * ε_pow)
    (hr_bd : ∀ n < N, |r_ex n| ≤ Δs * C₃₀ * ε_pow)
    (hw_err : ∀ n < N, |w_ex n - w_eul n| ≤ C_ω * Δs ^ 2 * ε_pow)
    (htay : ∀ n < N,
      |r_ex (n + 1) - (r_ex n + sgn * Δs * (-a0_ex n * r_ex n + w_ex n * S_ex n))| ≤
        C₃₂ * ε_pow * Δs ^ 3)
    (heul : ∀ n < N,
      r_eul (n + 1) = r_eul n - sgn * Δs * a0_eul n * r_eul n + sgn * Δs * w_eul n * S_eul n)
    (hN_span : (N : ℝ) * Δs ≤ T_span) :
    ∀ n ≤ N, |r_ex n - r_eul n| ≤
      ((Mda0 * C_Φ * C₃₀ + MdS * C_Φ * C₁ + MS * C_ω + C₃₂) * T_span *
        Real.exp (Ma0 * T_span)) * Δs ^ 2 * ε_pow := by
  let C_step : ℝ := Mda0 * C_Φ * C₃₀ + MdS * C_Φ * C₁ + MS * C_ω + C₃₂
  have hC_step : 0 ≤ C_step := by positivity
  have hgr := discrete_gronwall_zero
    (e := fun n ↦ |r_ex n - r_eul n|) (N := N) (α := Ma0) (β := C_step * Δs * ε_pow)
    (Δs := Δs) hMa0 (by positivity) hΔ (by simp [hinit]) ?_
  · intro n hn
    have hn_span : (n : ℝ) * Δs ≤ T_span :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔ).trans hN_span
    calc |r_ex n - r_eul n|
        ≤ (n : ℝ) * (C_step * Δs * ε_pow) * Δs ^ 2 * Real.exp (Ma0 * (n : ℝ) * Δs) := hgr n hn
      _ = C_step * ((n : ℝ) * Δs) * Real.exp (Ma0 * ((n : ℝ) * Δs)) * Δs ^ 2 * ε_pow := by
          ring
      _ ≤ C_step * T_span * Real.exp (Ma0 * T_span) * Δs ^ 2 * ε_pow := by gcongr
  · intro n hn
    have hsplit : r_ex (n + 1) - r_eul (n + 1) =
        (r_ex n - r_eul n) * (1 - sgn * Δs * a0_eul n) -
        sgn * Δs * (a0_ex n - a0_eul n) * r_ex n +
        sgn * Δs * (S_ex n - S_eul n) * w_ex n +
        sgn * Δs * S_eul n * (w_ex n - w_eul n) +
        (r_ex (n + 1) - (r_ex n + sgn * Δs * (-a0_ex n * r_ex n + w_ex n * S_ex n))) := by
      rw [heul n hn]; ring
    have h1_a0 : |1 - sgn * Δs * a0_eul n| ≤ 1 + Ma0 * Δs := by
      calc |1 - sgn * Δs * a0_eul n|
          ≤ |1| + |sgn * Δs * a0_eul n| := abs_sub _ _
        _ = 1 + Δs * |a0_eul n| := by
            rw [abs_one, abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
        _ ≤ 1 + Ma0 * Δs := add_le_add le_rfl (by
            rw [mul_comm Ma0 Δs]
            exact mul_le_mul_of_nonneg_left (ha0_bd n hn) hΔ)
    have ht1 : |r_ex n - r_eul n| * |1 - sgn * Δs * a0_eul n| ≤
        |r_ex n - r_eul n| * (1 + Ma0 * Δs) :=
      mul_le_mul_of_nonneg_left h1_a0 (abs_nonneg _)
    have ht2 : |sgn * Δs| * |a0_ex n - a0_eul n| * |r_ex n| ≤
        Δs * (Mda0 * C_Φ * Δs) * (Δs * C₃₀ * ε_pow) := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha0_diff n hn) hΔ) (hr_bd n hn)
        (abs_nonneg _) (by positivity)
    have ht3 : |sgn * Δs| * |S_ex n - S_eul n| * |w_ex n| ≤
        Δs * (MdS * C_Φ * Δs) * (Δs * C₁ * ε_pow) := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hS_diff n hn) hΔ) (hw_bd n hn)
        (abs_nonneg _) (by positivity)
    have ht4 : |sgn * Δs| * |S_eul n| * |w_ex n - w_eul n| ≤
        Δs * MS * (C_ω * Δs ^ 2 * ε_pow) := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hS_bd n hn) hΔ) (hw_err n hn)
        (abs_nonneg _) (by positivity)
    calc |r_ex (n + 1) - r_eul (n + 1)|
        ≤ |r_ex n - r_eul n| * |1 - sgn * Δs * a0_eul n| +
            |sgn * Δs| * |a0_ex n - a0_eul n| * |r_ex n| +
            |sgn * Δs| * |S_ex n - S_eul n| * |w_ex n| +
            |sgn * Δs| * |S_eul n| * |w_ex n - w_eul n| +
            |r_ex (n + 1) - (r_ex n + sgn * Δs * (-a0_ex n * r_ex n + w_ex n * S_ex n))| := by
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
              (add_le_add (by rw [abs_mul]) (by rw [abs_mul, abs_mul])))
              (by rw [abs_mul, abs_mul]))) (by rw [abs_mul, abs_mul]))) le_rfl)
      _ ≤ |r_ex n - r_eul n| * (1 + Ma0 * Δs) +
            Δs * (Mda0 * C_Φ * Δs) * (Δs * C₃₀ * ε_pow) +
            Δs * (MdS * C_Φ * Δs) * (Δs * C₁ * ε_pow) +
            Δs * MS * (C_ω * Δs ^ 2 * ε_pow) + C₃₂ * ε_pow * Δs ^ 3 :=
          add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) (htay n hn)
      _ = (1 + Ma0 * Δs) * |r_ex n - r_eul n| + (C_step * Δs * ε_pow) * Δs ^ 2 := by
          dsimp only [C_step]; ring

private lemma seq_weight_apriori_le {w_eul div_eul : ℕ → ℝ}
    {N : ℕ} {sgn Δs Mdiv β T_span ε_pow : ℝ}
    (hsgn : |sgn| = 1) (hΔ : 0 ≤ Δs) (hMdiv : 0 ≤ Mdiv) (hβ : 0 ≤ β) (hε : 0 ≤ ε_pow)
    (hb0 : |w_eul 0| ≤ β * Δs * ε_pow)
    (hdiv_bd : ∀ n < N, |div_eul n| ≤ Mdiv)
    (heul : ∀ n < N, w_eul (n + 1) = w_eul n * (1 + sgn * Δs * div_eul n))
    (hN_span : (N : ℝ) * Δs ≤ T_span) :
    ∀ n ≤ N, |w_eul n| ≤ (β * Real.exp (Mdiv * T_span)) * Δs * ε_pow := by
  have hgr := discrete_gronwall_linear
    (b := fun n ↦ |w_eul n|) (N := N) (α := Mdiv) (γ := 0) (Δs := Δs)
    (B₀ := β * Δs * ε_pow) hMdiv le_rfl hΔ (by positivity) hb0 ?_
  · intro n hn
    have hn_span : (n : ℝ) * Δs ≤ T_span :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔ).trans hN_span
    calc |w_eul n|
        ≤ (β * Δs * ε_pow + (n : ℝ) * 0 * Δs) * Real.exp (Mdiv * (n : ℝ) * Δs) := hgr n hn
      _ = β * Real.exp (Mdiv * ((n : ℝ) * Δs)) * Δs * ε_pow := by ring
      _ ≤ β * Real.exp (Mdiv * T_span) * Δs * ε_pow := by gcongr
  · intro n hn
    rw [heul n hn, abs_mul, zero_mul, add_zero, mul_comm |w_eul n| _]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |1 + sgn * Δs * div_eul n|
        ≤ |1| + |sgn * Δs * div_eul n| := abs_add_le _ _
      _ = 1 + Δs * |div_eul n| := by
          rw [abs_one, abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
      _ ≤ 1 + Mdiv * Δs := add_le_add le_rfl (by
          rw [mul_comm Mdiv Δs]
          exact mul_le_mul_of_nonneg_left (hdiv_bd n hn) hΔ)

private lemma seq_rho_apriori_le {w_eul r_eul a0_eul S_eul : ℕ → ℝ}
    {N : ℕ} {sgn Δs Ma0 MS β Mg C_ω0 T_span ε_pow : ℝ}
    (hsgn : |sgn| = 1) (hΔ : 0 ≤ Δs) (hMa0 : 0 ≤ Ma0) (hMS : 0 ≤ MS) (hβ : 0 ≤ β)
    (hMg : 0 ≤ Mg) (hCω0 : 0 ≤ C_ω0) (hT : 0 ≤ T_span) (hε : 0 ≤ ε_pow)
    (hb0 : |r_eul 0| ≤ β * Mg * Δs * ε_pow)
    (ha0_bd : ∀ n < N, |a0_eul n| ≤ Ma0)
    (hS_bd : ∀ n < N, |S_eul n| ≤ MS)
    (hw_bd : ∀ n < N, |w_eul n| ≤ C_ω0 * Δs * ε_pow)
    (heul : ∀ n < N,
      r_eul (n + 1) = r_eul n - sgn * Δs * a0_eul n * r_eul n + sgn * Δs * w_eul n * S_eul n)
    (hN_span : (N : ℝ) * Δs ≤ T_span) :
    ∀ n ≤ N, |r_eul n| ≤
      ((β * Mg + T_span * (MS * C_ω0)) * Real.exp (Ma0 * T_span)) * Δs * ε_pow := by
  have hgr := discrete_gronwall_linear
    (b := fun n ↦ |r_eul n|) (N := N) (α := Ma0) (γ := MS * C_ω0 * Δs * ε_pow) (Δs := Δs)
    (B₀ := β * Mg * Δs * ε_pow) hMa0 (by positivity) hΔ (by positivity) hb0 ?_
  · intro n hn
    have hn_span : (n : ℝ) * Δs ≤ T_span :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔ).trans hN_span
    calc |r_eul n|
        ≤ (β * Mg * Δs * ε_pow + (n : ℝ) * (MS * C_ω0 * Δs * ε_pow) * Δs) *
            Real.exp (Ma0 * (n : ℝ) * Δs) := hgr n hn
      _ = (β * Mg + ((n : ℝ) * Δs) * (MS * C_ω0)) *
            Real.exp (Ma0 * ((n : ℝ) * Δs)) * Δs * ε_pow := by ring
      _ ≤ (β * Mg + T_span * (MS * C_ω0)) * Real.exp (Ma0 * T_span) * Δs * ε_pow := by gcongr
  · intro n hn
    rw [heul n hn]
    have h1_a0 : |1 - sgn * Δs * a0_eul n| ≤ 1 + Ma0 * Δs := by
      calc |1 - sgn * Δs * a0_eul n|
          ≤ |1| + |sgn * Δs * a0_eul n| := abs_sub _ _
        _ = 1 + Δs * |a0_eul n| := by
            rw [abs_one, abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
        _ ≤ 1 + Ma0 * Δs := add_le_add le_rfl (by
            rw [mul_comm Ma0 Δs]
            exact mul_le_mul_of_nonneg_left (ha0_bd n hn) hΔ)
    calc |r_eul n - sgn * Δs * a0_eul n * r_eul n + sgn * Δs * w_eul n * S_eul n|
        ≤ |r_eul n * (1 - sgn * Δs * a0_eul n)| + |sgn * Δs * w_eul n * S_eul n| := by
          rw [show r_eul n - sgn * Δs * a0_eul n * r_eul n =
                r_eul n * (1 - sgn * Δs * a0_eul n) by ring]
          exact abs_add_le _ _
      _ ≤ |r_eul n| * (1 + Ma0 * Δs) + Δs * (C_ω0 * Δs * ε_pow) * MS := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hΔ]
          exact add_le_add (mul_le_mul_of_nonneg_left h1_a0 (abs_nonneg _))
            (mul_le_mul (mul_le_mul_of_nonneg_left (hw_bd n hn) hΔ) (hS_bd n hn)
              (abs_nonneg _) (by positivity))
      _ = (1 + Ma0 * Δs) * |r_eul n| + (MS * C_ω0 * Δs * ε_pow) * Δs := by ring

/-- **Lemma `lemma_euler_cv`** (Section 3.3): under `HasRegData`, `-ℓ < t < 0 < T`, and a classical
PDE solution `u` on `V = Φ(Ω_ℓ)`, there exist `Δ₀ > 0` and constants `C_Φ, C_ω, C_ρ, C_ω0, C_ρ0`
independent of `Δs`, `ε`, and `k` such that for all `0 < Δs ≤ Δ₀`, `0 ≤ ε`, `k ∈ ℤ^{d-1}`, and
`i ∈ [⌊t/Δs⌋, ⌊T/Δs⌋]`, the explicit two-sided Euler scheme satisfies all five error and a priori
bounds. -/
theorem lemma_euler_cv {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} {S a₀ u : CoordinateSpace d → ℝ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hreg : HasRegData (charFlow hd U a '' omegaTube d ℓ) a g a₀ S)
    (hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ, DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ,
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ)
    {t T : ℝ} (htℓ : -ℓ < t) (ht0 : t < 0) (h0T : 0 < T) :
    ∃ Δ₀ > 0, ∃ C_Φ > 0, ∃ C_ω > 0, ∃ C_ρ > 0, ∃ C_ω0 > 0, ∃ C_ρ0 > 0,
      ∀ {Δs : ℝ}, 0 < Δs → Δs ≤ Δ₀ → ∀ {ε : ℝ}, 0 ≤ ε →
        ∀ (k : Fin (d - 1) → ℤ) (i : ℤ), ⌊t / Δs⌋ ≤ i → i ≤ ⌊T / Δs⌋ →
          eulerPos hd a ε Δs k i ∈ charFlow hd U a '' omegaTube d ℓ ∧
          ‖partPos hd U a ε k (gridTime Δs i) - eulerPos hd a ε Δs k i‖ ≤ C_Φ * Δs ∧
          |scaledPartWeight hd U a ε Δs k (gridTime Δs i) -
              eulerWeight hd a g S a₀ ε Δs k i| ≤ C_ω * Δs ^ 2 * ε ^ (d - 1) ∧
          |scaledPartRho hd U a u ε Δs k (gridTime Δs i) -
              eulerRho hd a g S a₀ ε Δs k i| ≤ C_ρ * Δs ^ 2 * ε ^ (d - 1) ∧
          |eulerWeight hd a g S a₀ ε Δs k i| ≤ C_ω0 * Δs * ε ^ (d - 1) ∧
          |eulerRho hd a g S a₀ ε Δs k i| ≤ C_ρ0 * Δs * ε ^ (d - 1) := by
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hVU : V ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact charFlow_mem hU ha1 (hΩ hp)
  obtain ⟨Mda, hMda_nn, hMda⟩ := hreg.exists_norm_fderiv_a_le hV_open
  obtain ⟨K, hK⟩ := hreg.fderiv_a_lip
  obtain ⟨Mg, hMg_nn, hMg⟩ := hreg.exists_abs_g_le
  obtain ⟨Ma0, hMa0_nn, hMa0⟩ := hreg.exists_norm_a0_le hV_open
  obtain ⟨Mda0, hMda0_nn, hMda0⟩ := hreg.exists_norm_fderiv_a0_le hV_open
  obtain ⟨MS, hMS_nn, hMS⟩ := hreg.exists_norm_S_le hV_open
  obtain ⟨MdS, hMdS_nn, hMdS⟩ := hreg.exists_norm_fderiv_S_le hV_open
  let t' : ℝ := (-ℓ + t) / 2
  let T' : ℝ := T + 1
  have ht'ℓ : -ℓ < t' := by dsimp only [t']; linarith
  have ht't : t' < t := by dsimp only [t']; linarith
  have ht'0 : t' < 0 := ht't.trans ht0
  have h0T' : 0 < T' := by dsimp only [T']; linarith
  obtain ⟨Δ₀_pos, hΔ₀_pos, C_Φ, hC_Φ_pos, heul_pos⟩ :=
    lemma_euler_cv_pos hU ha1 hinc hΩ hreg.a_memLp hreg.fderiv_a_memLp htℓ ht0 h0T
  obtain ⟨r, hr_pos, hball_V⟩ :=
    exists_ball_subset_image_omegaTube hU ha1 hinc hΩ hreg.fderiv_a_memLp ht'ℓ ht'0 h0T'
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃₀, hC₃₀, C₃₂, hC₃₂, hbound⟩ :=
    lemma_bound_wk_rhok hU ha hinc hℓ hΩ hreg hu_diff hpde hbc ht'ℓ ht'0 h0T'
  let Δ₀ : ℝ := min Δ₀_pos (min 1 (min ((t - t') / 2) (r / (2 * C_Φ))))
  have hΔ₀ : 0 < Δ₀ := lt_min hΔ₀_pos (lt_min one_pos (lt_min (by linarith)
    (div_pos hr_pos (by positivity))))
  let T_span : ℝ := max (-t + 1) T
  have hT_span_pos : 0 < T_span := lt_of_lt_of_le h0T (le_max_right _ _)
  let Mdiv : ℝ := (d : ℝ) * Mda
  have hMdiv_nn : 0 ≤ Mdiv := mul_nonneg (Nat.cast_nonneg d) hMda_nn
  let C_ω_step : ℝ := C₁ * (((d : ℝ) * (K : ℝ)) * C_Φ) + C₂
  have hC_ω_step : 0 < C_ω_step := by positivity
  let C_ω : ℝ := C_ω_step * T_span * Real.exp (Mdiv * T_span)
  have hC_ω : 0 < C_ω := by positivity
  let C_ρ_step : ℝ := Mda0 * C_Φ * C₃₀ + MdS * C_Φ * C₁ + MS * C_ω + C₃₂
  have hC_ρ_step : 0 < C_ρ_step := by positivity
  let C_ρ : ℝ := C_ρ_step * T_span * Real.exp (Ma0 * T_span)
  have hC_ρ : 0 < C_ρ := by positivity
  let C_ω0 : ℝ := β * Real.exp (Mdiv * T_span)
  have hC_ω0 : 0 < C_ω0 := mul_pos hinc.pos_beta (Real.exp_pos _)
  let C_ρ0 : ℝ := max ((β * Mg + T_span * (MS * C_ω0)) * Real.exp (Ma0 * T_span)) 1
  have hC_ρ0 : 0 < C_ρ0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Δ₀, hΔ₀, C_Φ, hC_Φ_pos, C_ω, hC_ω, C_ρ, hC_ρ, C_ω0, hC_ω0, C_ρ0, hC_ρ0, ?_⟩
  intro Δs hΔ hΔ₀ ε hε k i hi_low hi_high
  have hΔ_pos_le : Δs ≤ Δ₀_pos := hΔ₀.trans (min_le_left _ _)
  have hΔ_le1 : Δs ≤ 1 := hΔ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_t' : t' < t - Δs := by
    have : Δs ≤ (t - t') / 2 :=
      hΔ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hCΦΔ_lt : C_Φ * Δs < r := by
    have h1 : Δs ≤ r / (2 * C_Φ) :=
      hΔ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc C_Φ * Δs ≤ C_Φ * (r / (2 * C_Φ)) := mul_le_mul_of_nonneg_left h1 hC_Φ_pos.le
      _ = r / 2 := by field_simp [hC_Φ_pos.ne']
      _ < r := half_lt_self hr_pos
  have hε_pow : 0 ≤ ε ^ (d - 1) := pow_nonneg hε (d - 1)
  obtain ⟨hw_bd, hw_lip, _, hrho_bd, hrho_d2⟩ := hbound hε k
  obtain ⟨hode, hode0⟩ := prop_syst_u_k hU ha hℓ hΩ hu_diff hpde hbc ε k
  obtain ⟨hrho_ode, hrho_init⟩ := corr_syst_rho_k hU ha hℓ hΩ hu_diff hpde hbc ε k
  have hmem_V : ∀ {s : ℝ}, -ℓ < s → partPos hd U a ε k s ∈ V := fun {s} hs ↦
    ⟨(s, transverseNode d ε k), mem_omegaTube_iff.mpr hs, (partPos_def hd U a ε k s).symm⟩
  have hdiv_bound : ∀ y ∈ V, |MeasureTheory.fderivDivergence a y| ≤ Mdiv := fun y hy ↦
    (abs_fderivDivergence_le ((hreg.a_contDiff.differentiableOn one_ne_zero).differentiableAt
      (hV_open.mem_nhds hy))).trans (mul_le_mul_of_nonneg_left (hMda y hy) (by positivity))
  have hgrid_pos : ∀ {j : ℤ}, ⌊t / Δs⌋ ≤ j → j ≤ ⌊T / Δs⌋ →
      gridTime Δs j ∈ Icc t' T' ∧
      eulerPos hd a ε Δs k j ∈ ball (partPos hd U a ε k (gridTime Δs j)) r ∧
      eulerPos hd a ε Δs k j ∈ V := by
    intro j hj_low hj_high
    have hj_Icc : gridTime Δs j ∈ Icc t' T' := by
      rcases le_total 0 j with hj0 | hj0
      · have := gridTime_mem_Icc_of_le_floor hΔ hj0 hj_high
        exact ⟨ht'0.le.trans this.1, this.2.trans (by dsimp only [T']; linarith)⟩
      · have := gridTime_floor_mem_Icc hΔ hj_low hj0
        exact ⟨by linarith [this.1, hΔ_t'], this.2.trans h0T'.le⟩
    obtain ⟨hjV, hj_norm⟩ := heul_pos hΔ hΔ_pos_le ε k j hj_low hj_high
    have hj_ball : eulerPos hd a ε Δs k j ∈ ball (partPos hd U a ε k (gridTime Δs j)) r := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact hj_norm.trans_lt hCΦΔ_lt
    exact ⟨hj_Icc, hj_ball, hjV⟩
  have hball_sub : ∀ s ∈ Icc t' T', ball (partPos hd U a ε k s) r ⊆ V := fun s hs ↦ by
    rw [partPos_def]; exact hball_V s hs (transverseNode d ε k)
  have hdiff_div : ∀ {j : ℤ}, ⌊t / Δs⌋ ≤ j → j ≤ ⌊T / Δs⌋ →
      |MeasureTheory.fderivDivergence a (partPos hd U a ε k (gridTime Δs j)) -
        MeasureTheory.fderivDivergence a (eulerPos hd a ε Δs k j)| ≤
      ((d : ℝ) * (K : ℝ)) * C_Φ * Δs := by
    intro j hj_low hj_high
    obtain ⟨hj_Icc, hj_ball, hjV⟩ := hgrid_pos hj_low hj_high
    have hpx := (hreg.a_contDiff.differentiableOn one_ne_zero).differentiableAt
      (hV_open.mem_nhds (hmem_V (ht'ℓ.trans_le hj_Icc.1)))
    have hpy := (hreg.a_contDiff.differentiableOn one_ne_zero).differentiableAt
      (hV_open.mem_nhds hjV)
    have hlip_j := hK _ (hmem_V (ht'ℓ.trans_le hj_Icc.1)) r hr_pos (hball_sub _ hj_Icc)
    have hda_sub : ‖fderiv ℝ a (partPos hd U a ε k (gridTime Δs j)) -
        fderiv ℝ a (eulerPos hd a ε Δs k j)‖ ≤ (K : ℝ) * C_Φ * Δs := by
      calc ‖fderiv ℝ a (partPos hd U a ε k (gridTime Δs j)) -
              fderiv ℝ a (eulerPos hd a ε Δs k j)‖
          ≤ (K : ℝ) * ‖partPos hd U a ε k (gridTime Δs j) - eulerPos hd a ε Δs k j‖ :=
            hlip_j.norm_sub_le (mem_ball_self hr_pos) hj_ball
        _ ≤ (K : ℝ) * (C_Φ * Δs) := mul_le_mul_of_nonneg_left
            (heul_pos hΔ hΔ_pos_le ε k j hj_low hj_high).2 K.coe_nonneg
        _ = (K : ℝ) * C_Φ * Δs := by ring
    calc |MeasureTheory.fderivDivergence a (partPos hd U a ε k (gridTime Δs j)) -
            MeasureTheory.fderivDivergence a (eulerPos hd a ε Δs k j)|
        ≤ (d : ℝ) * ‖fderiv ℝ a (partPos hd U a ε k (gridTime Δs j)) -
            fderiv ℝ a (eulerPos hd a ε Δs k j)‖ := abs_fderivDivergence_sub_le hpx hpy
      _ ≤ (d : ℝ) * ((K : ℝ) * C_Φ * Δs) := mul_le_mul_of_nonneg_left hda_sub (by positivity)
      _ = ((d : ℝ) * (K : ℝ)) * C_Φ * Δs := by ring
  have hdiff_a0 : ∀ {j : ℤ}, ⌊t / Δs⌋ ≤ j → j ≤ ⌊T / Δs⌋ →
      |a₀ (partPos hd U a ε k (gridTime Δs j)) - a₀ (eulerPos hd a ε Δs k j)| ≤
      Mda0 * C_Φ * Δs := by
    intro j hj_low hj_high
    obtain ⟨hj_Icc, hj_ball, _⟩ := hgrid_pos hj_low hj_high
    have hlip :=
      (convex_ball (partPos hd U a ε k (gridTime Δs j)) r).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hreg.a0_contDiff.differentiableOn one_ne_zero).differentiableAt
          (hV_open.mem_nhds (hball_sub _ hj_Icc hw)))
        (fun w hw ↦ hMda0 w (hball_sub _ hj_Icc hw)) hj_ball (mem_ball_self hr_pos)
    rw [Real.norm_eq_abs] at hlip
    calc |a₀ (partPos hd U a ε k (gridTime Δs j)) - a₀ (eulerPos hd a ε Δs k j)|
        ≤ Mda0 * ‖partPos hd U a ε k (gridTime Δs j) - eulerPos hd a ε Δs k j‖ := hlip
      _ ≤ Mda0 * (C_Φ * Δs) := mul_le_mul_of_nonneg_left
          (heul_pos hΔ hΔ_pos_le ε k j hj_low hj_high).2 hMda0_nn
      _ = Mda0 * C_Φ * Δs := by ring
  have hdiff_S : ∀ {j : ℤ}, ⌊t / Δs⌋ ≤ j → j ≤ ⌊T / Δs⌋ →
      |S (partPos hd U a ε k (gridTime Δs j)) - S (eulerPos hd a ε Δs k j)| ≤
      MdS * C_Φ * Δs := by
    intro j hj_low hj_high
    obtain ⟨hj_Icc, hj_ball, _⟩ := hgrid_pos hj_low hj_high
    have hlip :=
      (convex_ball (partPos hd U a ε k (gridTime Δs j)) r).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hreg.S_contDiff.differentiableOn one_ne_zero).differentiableAt
          (hV_open.mem_nhds (hball_sub _ hj_Icc hw)))
        (fun w hw ↦ hMdS w (hball_sub _ hj_Icc hw)) hj_ball (mem_ball_self hr_pos)
    rw [Real.norm_eq_abs] at hlip
    calc |S (partPos hd U a ε k (gridTime Δs j)) - S (eulerPos hd a ε Δs k j)|
        ≤ MdS * ‖partPos hd U a ε k (gridTime Δs j) - eulerPos hd a ε Δs k j‖ := hlip
      _ ≤ MdS * (C_Φ * Δs) := mul_le_mul_of_nonneg_left
          (heul_pos hΔ hΔ_pos_le ε k j hj_low hj_high).2 hMdS_nn
      _ = MdS * C_Φ * Δs := by ring
  have hw_taylor : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc t' T' → s₂ ∈ Icc t' T' → s₁ ≤ s₂ →
      |partWeight hd U a ε k s₂ - (partWeight hd U a ε k s₁ +
          (s₂ - s₁) * deriv (partWeight hd U a ε k) s₁)| ≤
        (C₂ * ε ^ (d - 1)) * (s₂ - s₁) ^ 2 ∧
      |partWeight hd U a ε k s₁ - (partWeight hd U a ε k s₂ -
          (s₂ - s₁) * deriv (partWeight hd U a ε k) s₂)| ≤
        (C₂ * ε ^ (d - 1)) * (s₂ - s₁) ^ 2 := by
    intro s₁ s₂ hs₁ hs₂ hs₁₂
    have hIcc_sub : Icc s₁ s₂ ⊆ Icc t' T' := fun τ hτ ↦ ⟨hs₁.1.trans hτ.1, hτ.2.trans hs₂.2⟩
    refine taylor1_norm_le_of_lip (E := ℝ) (f := partWeight hd U a ε k)
      (df := deriv (partWeight hd U a ε k)) hs₁₂ (mul_nonneg hC₂.le hε_pow)
      (fun τ hτ ↦ (hode (ht'ℓ.trans_le (hIcc_sub hτ).1)).2.1.differentiableAt.hasDerivAt)
      (fun τ hτ ↦ by
        have h := hw_lip.norm_sub_le (hIcc_sub hτ) hs₁
        rwa [Real.norm_eq_abs, Real.coe_toNNReal _ (mul_nonneg hC₂.le hε_pow),
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at h)
      (fun τ hτ ↦ by
        have h := hw_lip.norm_sub_le (hIcc_sub hτ) hs₂
        rwa [Real.norm_eq_abs, Real.coe_toNNReal _ (mul_nonneg hC₂.le hε_pow),
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub] at h)
  have hrho_deriv_diff : ∀ τ ∈ Icc t' T', DifferentiableAt ℝ (deriv (partRho hd U a u ε k)) τ := by
    intro τ hτ
    have hτℓ : -ℓ < τ := ht'ℓ.trans_le hτ.1
    have hev : (fun r ↦ deriv (partRho hd U a u ε k) r) =ᶠ[𝓝 τ]
        fun r ↦ -a₀ (partPos hd U a ε k r) * partRho hd U a u ε k r +
          partWeight hd U a ε k r * S (partPos hd U a ε k r) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτℓ) fun r hr ↦ (hrho_ode hr).deriv
    have ha0_at := (hreg.a0_contDiff.differentiableOn one_ne_zero).differentiableAt
      (hV_open.mem_nhds (hmem_V hτℓ))
    have hS_at := (hreg.S_contDiff.differentiableOn one_ne_zero).differentiableAt
      (hV_open.mem_nhds (hmem_V hτℓ))
    have hprod := ((ha0_at.comp τ (hode hτℓ).1.differentiableAt).neg.mul
      (hrho_ode hτℓ).differentiableAt).add
      ((hode hτℓ).2.1.differentiableAt.mul (hS_at.comp τ (hode hτℓ).1.differentiableAt))
    exact hprod.congr_of_eventuallyEq hev
  have hrho_taylor : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc t' T' → s₂ ∈ Icc t' T' → s₁ ≤ s₂ →
      |partRho hd U a u ε k s₂ - (partRho hd U a u ε k s₁ +
          (s₂ - s₁) * deriv (partRho hd U a u ε k) s₁)| ≤
        (C₃₂ * ε ^ (d - 1)) * (s₂ - s₁) ^ 2 ∧
      |partRho hd U a u ε k s₁ - (partRho hd U a u ε k s₂ -
          (s₂ - s₁) * deriv (partRho hd U a u ε k) s₂)| ≤
        (C₃₂ * ε ^ (d - 1)) * (s₂ - s₁) ^ 2 := by
    intro s₁ s₂ hs₁ hs₂ hs₁₂
    have hIcc_sub : Icc s₁ s₂ ⊆ Icc t' T' := fun τ hτ ↦ ⟨hs₁.1.trans hτ.1, hτ.2.trans hs₂.2⟩
    refine taylor1_norm_le_of_lip (E := ℝ) (f := partRho hd U a u ε k)
      (df := deriv (partRho hd U a u ε k)) hs₁₂ (mul_nonneg hC₃₂.le hε_pow)
      (fun τ hτ ↦ (hrho_ode (ht'ℓ.trans_le (hIcc_sub hτ).1)).differentiableAt.hasDerivAt)
      (fun τ hτ ↦ by
        have hmvt := (convex_Icc s₁ s₂).norm_image_sub_le_of_norm_deriv_le
          (fun r hr ↦ hrho_deriv_diff r (hIcc_sub hr))
          (fun r hr ↦ hrho_d2 r (hIcc_sub hr)) ⟨le_rfl, hs₁₂⟩ hτ
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] using hmvt)
      (fun τ hτ ↦ by
        have hmvt := (convex_Icc s₁ s₂).norm_image_sub_le_of_norm_deriv_le
          (fun r hr ↦ hrho_deriv_diff r (hIcc_sub hr))
          (fun r hr ↦ hrho_d2 r (hIcc_sub hr)) ⟨hs₁₂, le_rfl⟩ hτ
        simpa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub] using hmvt)
  have h1st_a0 : ∀ ξ', |firstCoord (a (toCoord hd 0 ξ'))| ≤ β := fun ξ' ↦ by
    rw [abs_of_pos (hinc.firstCoord_pos ξ'), firstCoord_apply hd]
    exact (le_abs_self _).trans ((PiLp.norm_apply_le _ ⟨0, by omega⟩).trans (hinc.norm_le ξ'))
  obtain ⟨hi_V, hi_pos⟩ := heul_pos hΔ hΔ_pos_le ε k i hi_low hi_high
  refine ⟨hi_V, hi_pos, ?_⟩
  have hchain : ∀ (N : ℕ) (idx : ℕ → ℤ) (sgn : ℝ), |sgn| = 1 → idx 0 = 0 →
      (∀ n ≤ N, ⌊t / Δs⌋ ≤ idx n ∧ idx n ≤ ⌊T / Δs⌋) →
      (∀ n < N, gridTime Δs (idx (n + 1)) - gridTime Δs (idx n) = sgn * Δs) →
      (∀ n < N, eulerWeight hd a g S a₀ ε Δs k (idx (n + 1)) =
        eulerWeight hd a g S a₀ ε Δs k (idx n) *
          (1 + sgn * Δs * MeasureTheory.fderivDivergence a (eulerPos hd a ε Δs k (idx n)))) →
      (∀ n < N, eulerRho hd a g S a₀ ε Δs k (idx (n + 1)) =
        eulerRho hd a g S a₀ ε Δs k (idx n) -
          sgn * Δs * a₀ (eulerPos hd a ε Δs k (idx n)) *
            eulerRho hd a g S a₀ ε Δs k (idx n) +
          sgn * Δs * eulerWeight hd a g S a₀ ε Δs k (idx n) *
            S (eulerPos hd a ε Δs k (idx n))) →
      (∀ n < N,
        |partWeight hd U a ε k (gridTime Δs (idx (n + 1))) -
          (partWeight hd U a ε k (gridTime Δs (idx n)) +
            sgn * Δs * deriv (partWeight hd U a ε k) (gridTime Δs (idx n)))| ≤
          (C₂ * ε ^ (d - 1)) * Δs ^ 2) →
      (∀ n < N,
        |partRho hd U a u ε k (gridTime Δs (idx (n + 1))) -
          (partRho hd U a u ε k (gridTime Δs (idx n)) +
            sgn * Δs * deriv (partRho hd U a u ε k) (gridTime Δs (idx n)))| ≤
          (C₃₂ * ε ^ (d - 1)) * Δs ^ 2) →
      (N : ℝ) * Δs ≤ T_span →
      |scaledPartWeight hd U a ε Δs k (gridTime Δs (idx N)) -
          eulerWeight hd a g S a₀ ε Δs k (idx N)| ≤ C_ω * Δs ^ 2 * ε ^ (d - 1) ∧
      |scaledPartRho hd U a u ε Δs k (gridTime Δs (idx N)) -
          eulerRho hd a g S a₀ ε Δs k (idx N)| ≤ C_ρ * Δs ^ 2 * ε ^ (d - 1) ∧
      |eulerWeight hd a g S a₀ ε Δs k (idx N)| ≤ C_ω0 * Δs * ε ^ (d - 1) ∧
      |eulerRho hd a g S a₀ ε Δs k (idx N)| ≤ C_ρ0 * Δs * ε ^ (d - 1) := by
    intro N idx sgn hsgn hidx0 hrng _ heul_w heul_rho htay_w htay_rho hN_span
    let w_ex : ℕ → ℝ := fun n ↦ scaledPartWeight hd U a ε Δs k (gridTime Δs (idx n))
    let w_eul : ℕ → ℝ := fun n ↦ eulerWeight hd a g S a₀ ε Δs k (idx n)
    let r_ex : ℕ → ℝ := fun n ↦ scaledPartRho hd U a u ε Δs k (gridTime Δs (idx n))
    let r_eul : ℕ → ℝ := fun n ↦ eulerRho hd a g S a₀ ε Δs k (idx n)
    let div_ex : ℕ → ℝ := fun n ↦
      MeasureTheory.fderivDivergence a (partPos hd U a ε k (gridTime Δs (idx n)))
    let div_eul : ℕ → ℝ := fun n ↦
      MeasureTheory.fderivDivergence a (eulerPos hd a ε Δs k (idx n))
    let a0_ex : ℕ → ℝ := fun n ↦ a₀ (partPos hd U a ε k (gridTime Δs (idx n)))
    let a0_eul : ℕ → ℝ := fun n ↦ a₀ (eulerPos hd a ε Δs k (idx n))
    let S_ex : ℕ → ℝ := fun n ↦ S (partPos hd U a ε k (gridTime Δs (idx n)))
    let S_eul : ℕ → ℝ := fun n ↦ S (eulerPos hd a ε Δs k (idx n))
    have hw_err : ∀ n ≤ N, |w_ex n - w_eul n| ≤ C_ω * Δs ^ 2 * ε ^ (d - 1) :=
      seq_weight_err_le (w_ex := w_ex) (w_eul := w_eul) (div_ex := div_ex) (div_eul := div_eul)
        hsgn hΔ.le hMdiv_nn hC₁.le hC₂.le (by positivity) hC_Φ_pos.le hT_span_pos.le hε_pow
        (by simp [w_ex, w_eul, hidx0, hode0.2.1, mul_assoc])
        (fun n hn ↦ hdiv_bound _ (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).2.2)
        (fun n hn ↦ hdiff_div (hrng n hn.le).1 (hrng n hn.le).2)
        (fun n hn ↦ by
          have hn_Icc := (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).1
          dsimp only [w_ex]
          rw [scaledPartWeight_apply, abs_mul, abs_of_nonneg hΔ.le,
            abs_of_nonneg ((mul_nonneg hC₀.le hε_pow).trans (hw_bd _ hn_Icc).1)]
          calc Δs * partWeight hd U a ε k (gridTime Δs (idx n)) ≤ Δs * (C₁ * ε ^ (d - 1)) :=
                mul_le_mul_of_nonneg_left (hw_bd _ hn_Icc).2 hΔ.le
            _ = Δs * C₁ * ε ^ (d - 1) := by ring)
        (fun n hn ↦ by
          have hn_Icc := (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).1
          have ht := htay_w n hn
          rw [(hode (ht'ℓ.trans_le hn_Icc.1)).2.1.deriv] at ht
          have heq : w_ex (n + 1) - (w_ex n + sgn * Δs * (div_ex n * w_ex n)) =
              Δs * (partWeight hd U a ε k (gridTime Δs (idx (n + 1))) -
                (partWeight hd U a ε k (gridTime Δs (idx n)) +
                  sgn * Δs * (div_ex n * partWeight hd U a ε k (gridTime Δs (idx n))))) := by
            dsimp only [w_ex, div_ex]
            simp only [scaledPartWeight_apply]
            ring
          rw [heq, abs_mul, abs_of_nonneg hΔ.le]
          calc Δs * _ ≤ Δs * (C₂ * ε ^ (d - 1) * Δs ^ 2) := mul_le_mul_of_nonneg_left ht hΔ.le
            _ = C₂ * ε ^ (d - 1) * Δs ^ 3 := by ring)
        heul_w hN_span
    have hrho_err : ∀ n ≤ N, |r_ex n - r_eul n| ≤ C_ρ * Δs ^ 2 * ε ^ (d - 1) :=
      seq_rho_err_le (w_ex := w_ex) (w_eul := w_eul) (r_ex := r_ex) (r_eul := r_eul)
        (a0_ex := a0_ex) (a0_eul := a0_eul) (S_ex := S_ex) (S_eul := S_eul)
        hsgn hΔ.le hMa0_nn hMda0_nn hMdS_nn hMS_nn hC₁.le hC₃₀.le hC₃₂.le hC_Φ_pos.le
        hC_ω.le hT_span_pos.le hε_pow
        (by simp [r_ex, r_eul, hidx0, hrho_init, mul_assoc])
        (fun n hn ↦ hMa0 _ (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).2.2)
        (fun n hn ↦ hMS _ (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).2.2)
        (fun n hn ↦ hdiff_a0 (hrng n hn.le).1 (hrng n hn.le).2)
        (fun n hn ↦ hdiff_S (hrng n hn.le).1 (hrng n hn.le).2)
        (fun n hn ↦ by
          have hn_Icc := (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).1
          dsimp only [w_ex]
          rw [scaledPartWeight_apply, abs_mul, abs_of_nonneg hΔ.le,
            abs_of_nonneg ((mul_nonneg hC₀.le hε_pow).trans (hw_bd _ hn_Icc).1)]
          calc Δs * partWeight hd U a ε k (gridTime Δs (idx n)) ≤ Δs * (C₁ * ε ^ (d - 1)) :=
                mul_le_mul_of_nonneg_left (hw_bd _ hn_Icc).2 hΔ.le
            _ = Δs * C₁ * ε ^ (d - 1) := by ring)
        (fun n hn ↦ by
          have hn_Icc := (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).1
          dsimp only [r_ex]
          rw [scaledPartRho_apply, abs_mul, abs_of_nonneg hΔ.le]
          calc Δs * |partRho hd U a u ε k (gridTime Δs (idx n))| ≤ Δs * (C₃₀ * ε ^ (d - 1)) :=
                mul_le_mul_of_nonneg_left (hrho_bd _ hn_Icc) hΔ.le
            _ = Δs * C₃₀ * ε ^ (d - 1) := by ring)
        (fun n hn ↦ hw_err n hn.le)
        (fun n hn ↦ by
          have hn_Icc := (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).1
          have ht := htay_rho n hn
          rw [(hrho_ode (ht'ℓ.trans_le hn_Icc.1)).deriv] at ht
          have heq : r_ex (n + 1) - (r_ex n + sgn * Δs * (-a0_ex n * r_ex n + w_ex n * S_ex n)) =
              Δs * (partRho hd U a u ε k (gridTime Δs (idx (n + 1))) -
                (partRho hd U a u ε k (gridTime Δs (idx n)) +
                  sgn * Δs * (-a0_ex n * partRho hd U a u ε k (gridTime Δs (idx n)) +
                    partWeight hd U a ε k (gridTime Δs (idx n)) * S_ex n))) := by
            dsimp only [r_ex, w_ex, a0_ex, S_ex]
            simp only [scaledPartRho_apply, scaledPartWeight_apply]
            ring
          rw [heq, abs_mul, abs_of_nonneg hΔ.le]
          calc Δs * _ ≤ Δs * (C₃₂ * ε ^ (d - 1) * Δs ^ 2) := mul_le_mul_of_nonneg_left ht hΔ.le
            _ = C₃₂ * ε ^ (d - 1) * Δs ^ 3 := by ring)
        heul_rho hN_span
    have hw_apriori : ∀ n ≤ N, |w_eul n| ≤ C_ω0 * Δs * ε ^ (d - 1) :=
      seq_weight_apriori_le (w_eul := w_eul) (div_eul := div_eul)
        hsgn hΔ.le hMdiv_nn hinc.pos_beta.le hε_pow
        (by
          dsimp only [w_eul]
          rw [hidx0, eulerWeight_zero, abs_mul, abs_mul, abs_of_nonneg hΔ.le, abs_of_nonneg hε_pow]
          exact (mul_le_mul_of_nonneg_left (h1st_a0 _) (mul_nonneg hΔ.le hε_pow)).trans_eq
            (by ring))
        (fun n hn ↦ hdiv_bound _ (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).2.2)
        heul_w hN_span
    have hrho_apriori : ∀ n ≤ N, |r_eul n| ≤ C_ρ0 * Δs * ε ^ (d - 1) := fun n hn ↦ by
      have hbd := seq_rho_apriori_le (w_eul := w_eul) (r_eul := r_eul)
        (a0_eul := a0_eul) (S_eul := S_eul)
        hsgn hΔ.le hMa0_nn hMS_nn hinc.pos_beta.le hMg_nn hC_ω0.le hT_span_pos.le hε_pow
        (by
          dsimp only [r_eul]
          rw [hidx0, eulerRho_zero, eulerWeight_zero, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hΔ.le, abs_of_nonneg hε_pow]
          calc Δs * ε ^ (d - 1) * |firstCoord (a (toCoord hd 0 (transverseNode d ε k)))| *
                |g (transverseNode d ε k)|
              ≤ Δs * ε ^ (d - 1) * β * Mg :=
                mul_le_mul (mul_le_mul_of_nonneg_left (h1st_a0 _) (mul_nonneg hΔ.le hε_pow))
                  (hMg _) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hΔ.le hε_pow) hinc.pos_beta.le)
            _ = β * Mg * Δs * ε ^ (d - 1) := by ring)
        (fun n hn ↦ hMa0 _ (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).2.2)
        (fun n hn ↦ hMS _ (hgrid_pos (hrng n hn.le).1 (hrng n hn.le).2).2.2)
        (fun n hn ↦ hw_apriori n hn.le)
        heul_rho hN_span n hn
      exact hbd.trans (by gcongr; exact le_max_left _ _)
    exact ⟨hw_err N le_rfl, hrho_err N le_rfl, hw_apriori N le_rfl, hrho_apriori N le_rfl⟩
  have hfl0 : ⌊t / Δs⌋ ≤ 0 := Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg ht0.le hΔ.le)
  rcases le_total 0 i with hi0 | hi0
  · lift i to ℕ using hi0
    have hN_span : (i : ℝ) * Δs ≤ T_span := by
      simpa only [gridTime_apply, Int.cast_natCast] using
        (gridTime_mem_Icc_of_le_floor hΔ (Int.natCast_nonneg i) hi_high).2.trans
          (le_max_right (-t + 1) T)
    exact hchain i (fun n ↦ (n : ℤ)) 1 abs_one rfl
      (fun n hn ↦ ⟨hfl0.trans (Int.natCast_nonneg n), (Int.ofNat_le.mpr hn).trans hi_high⟩)
      (fun n _ ↦ by push_cast; rw [gridTime_add_one]; ring)
      (fun n _ ↦ by
        push_cast; rw [one_mul]
        exact eulerWeight_add_one_of_nonneg hd a g S a₀ ε Δs k (Int.natCast_nonneg n))
      (fun n _ ↦ by
        push_cast; rw [one_mul]
        exact eulerRho_add_one_of_nonneg hd a g S a₀ ε Δs k (Int.natCast_nonneg n))
      (fun n hn ↦ by
        have hn_Icc := (hgrid_pos (hfl0.trans (Int.natCast_nonneg n))
          ((Int.ofNat_le.mpr hn.le).trans hi_high)).1
        have hn1_Icc := (hgrid_pos (hfl0.trans (Int.natCast_nonneg (n + 1)))
          ((Int.ofNat_le.mpr hn).trans hi_high)).1
        have hdiff : gridTime Δs ((n + 1 : ℕ) : ℤ) - gridTime Δs (n : ℤ) = Δs := by
          push_cast; rw [gridTime_add_one]; ring
        have ht := (hw_taylor _ _ hn_Icc hn1_Icc (by linarith)).1
        simpa only [hdiff, one_mul] using ht)
      (fun n hn ↦ by
        have hn_Icc := (hgrid_pos (hfl0.trans (Int.natCast_nonneg n))
          ((Int.ofNat_le.mpr hn.le).trans hi_high)).1
        have hn1_Icc := (hgrid_pos (hfl0.trans (Int.natCast_nonneg (n + 1)))
          ((Int.ofNat_le.mpr hn).trans hi_high)).1
        have hdiff : gridTime Δs ((n + 1 : ℕ) : ℤ) - gridTime Δs (n : ℤ) = Δs := by
          push_cast; rw [gridTime_add_one]; ring
        have ht := (hrho_taylor _ _ hn_Icc hn1_Icc (by linarith)).1
        simpa only [hdiff, one_mul] using ht)
      hN_span
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, i = -(N : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hN
    have hN_span : (N : ℝ) * Δs ≤ T_span := by
      have hs_mem := gridTime_floor_mem_Icc hΔ hi_low (by omega)
      have h1 : -(gridTime Δs (-(N : ℤ))) ≤ -t + Δs := by linarith [hs_mem.1]
      have h2 : -(gridTime Δs (-(N : ℤ))) = (N : ℝ) * Δs := by
        rw [gridTime_apply]; push_cast; ring
      rw [← h2]
      exact h1.trans (by linarith [le_max_left (-t + 1) T])
    have h0_floor : (0 : ℤ) ≤ ⌊T / Δs⌋ := Int.floor_nonneg.mpr (div_nonneg h0T.le hΔ.le)
    exact hchain N (fun n ↦ -(n : ℤ)) (-1) (by norm_num) (by simp)
      (fun n hn ↦ ⟨hi_low.trans (Int.neg_le_neg (Int.ofNat_le.mpr hn)),
        (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)).trans h0_floor⟩)
      (fun n _ ↦ by rw [gridTime_apply, gridTime_apply]; push_cast; ring)
      (fun n _ ↦ by
        have heq_sub : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
        rw [heq_sub, eulerWeight_sub_one_of_nonpos hd a g S a₀ ε Δs k
          (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n))]
        congr 1; ring)
      (fun n _ ↦ by
        have heq_sub : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
        rw [heq_sub, eulerRho_sub_one_of_nonpos hd a g S a₀ ε Δs k
          (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n))]
        ring)
      (fun n hn ↦ by
        have hn_Icc := (hgrid_pos (hi_low.trans (Int.neg_le_neg (Int.ofNat_le.mpr hn.le)))
          ((Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)).trans h0_floor)).1
        have hn1_Icc := (hgrid_pos (hi_low.trans (Int.neg_le_neg (Int.ofNat_le.mpr hn)))
          ((Int.neg_nonpos_of_nonneg (Int.natCast_nonneg (n + 1))).trans h0_floor)).1
        have hdiff : gridTime Δs (-(n : ℤ)) - gridTime Δs (-((n + 1 : ℕ) : ℤ)) = Δs := by
          rw [gridTime_apply, gridTime_apply]; push_cast; ring
        have ht := (hw_taylor _ _ hn1_Icc hn_Icc (by linarith)).2
        rw [hdiff] at ht
        rw [neg_one_mul, neg_mul, ← sub_eq_add_neg]
        exact ht)
      (fun n hn ↦ by
        have hn_Icc := (hgrid_pos (hi_low.trans (Int.neg_le_neg (Int.ofNat_le.mpr hn.le)))
          ((Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)).trans h0_floor)).1
        have hn1_Icc := (hgrid_pos (hi_low.trans (Int.neg_le_neg (Int.ofNat_le.mpr hn)))
          ((Int.neg_nonpos_of_nonneg (Int.natCast_nonneg (n + 1))).trans h0_floor)).1
        have hdiff : gridTime Δs (-(n : ℤ)) - gridTime Δs (-((n + 1 : ℕ) : ℤ)) = Δs := by
          rw [gridTime_apply, gridTime_apply]; push_cast; ring
        have ht := (hrho_taylor _ _ hn1_Icc hn_Icc (by linarith)).2
        rw [hdiff] at ht
        rw [neg_one_mul, neg_mul, ← sub_eq_add_neg]
        exact ht)
      hN_span

end Papers.arxiv_2511_08774
