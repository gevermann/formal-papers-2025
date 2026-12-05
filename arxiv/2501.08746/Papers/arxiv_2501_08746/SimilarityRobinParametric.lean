module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.SimilarityRobin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 3 (Part 2b): Robin-Neumann Sign and Parametric Formulas (`arXiv:2501.08746`)

Formalizes the positivity, monotonicity, Remark 3.4 parametric formulas, and `t = 0` boundary
singularity (`main.tex:769-790`) under standard Lean axioms on top of `SimilarityRobin`:
1. Sign, monotonicity, and Cole-Hopf domain positivity of `robinNeumannSimilarityW`
   (`robinNeumannCoeffC_pos`, `robinNeumannCoeffD_neg`,
   `robinNeumannSimilarityW_pos_and_partialSpace_neg`,
   `robinNeumannSimilarityW_one_add_mul_coleHopf_pos`).
2. Remark 3.4 parametric formulas (`remark_3_4_robinNeumann_parametric_P4Star`,
   `remark_3_4_robinNeumann_parametric_theta`), `O(τ⁻¹)` `(13d)^*` integrand identity
   (`remark_3_4_P4Star_integrand_eq_half_inv`), and `t = 0` boundary singularity
   (`remark_3_4_singularity_at_zero`).

Local `(13a)` / `(13c)` verification lives in `SimilarityRobinLocalPDE`, shifted `(13d)^*` and
non-vacuity witnesses live in `SimilarityRobinNonvacuous`, and the formal Remark 3.2 disproof
lives in `SimilarityRobinDisproof`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

private theorem robinNeumann_denom_pos {γ h₀ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    0 < Real.sqrt Real.pi * erf γ + 2 * h₀ * ε := by
  have := erf_pos hγ; have := Real.sqrt_pos.mpr Real.pi_pos; positivity

private theorem robinNeumann_denom_ne_zero {γ h₀ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    Real.sqrt Real.pi * erf γ + 2 * h₀ * ε ≠ 0 :=
  (robinNeumann_denom_pos hγ hε hh₀).ne'

/-! ### 2. Sign, Monotonicity, and Cole-Hopf Domain Positivity -/

/-- Strict positivity of `robinNeumannCoeffC` when `γ > 0` solves `(30)`. -/
theorem robinNeumannCoeffC_pos {L₀ h₀ v₀ w_m₀ ε γ : ℝ}
    (hL₀ : 0 < L₀) (hh₀ : 0 < h₀) (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hγ : 0 < γ)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    0 < robinNeumannCoeffC v₀ h₀ L₀ ε γ := by
  have hcut := robinNeumann_gamma_lt_cutoff hL₀ hh₀ hwm₀ hε hγ htrans
  have hmul := mul_lt_mul_of_pos_left hcut hL₀
  rw [mul_div_cancel₀ _ hL₀.ne'] at hmul; rw [robinNeumannCoeffC_apply]
  exact div_pos (by linarith) (robinNeumann_denom_pos hγ hε hh₀)

/-- Strict negativity of `robinNeumannCoeffD` for `L₀ ≥ 0`, `h₀ > 0`, `v₀ > 0`, `ε ≥ 0`, `γ > 0`.
-/
theorem robinNeumannCoeffD_neg {L₀ h₀ v₀ ε γ : ℝ}
    (hL₀ : 0 ≤ L₀) (hh₀ : 0 < h₀) (hv₀ : 0 < v₀) (hε : 0 ≤ ε) (hγ : 0 < γ) :
    robinNeumannCoeffD v₀ h₀ L₀ ε γ < 0 := by
  rw [robinNeumannCoeffD_apply, neg_div]
  have := erf_pos hγ; have := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : 0 ≤ 2 * L₀ * γ * h₀ * ε := by positivity
  have h2 : 0 < 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ := by positivity
  exact neg_lt_zero.mpr (div_pos (by linarith) (robinNeumann_denom_pos hγ hε hh₀))

/-- Sign, monotonicity, and positivity of `robinNeumannSimilarityW` on `0 ≤ z ≤ s^ε(t)`. -/
theorem robinNeumannSimilarityW_pos_and_partialSpace_neg
    {L₀ h₀ v₀ w_m₀ ε γ z t : ℝ} (hL₀ : 0 < L₀) (hh₀ : 0 < h₀)
    (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀) (hγ : 0 < γ) (ht : 0 < t)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ)
    (hz0 : 0 ≤ z) (hzs : z ≤ robinNeumannSimilarityS γ t) :
    0 < robinNeumannCoeffC v₀ h₀ L₀ ε γ ∧
      robinNeumannCoeffD v₀ h₀ L₀ ε γ < 0 ∧
      (∀ η, η ≤ γ →
        deriv (similarityFuncT (robinNeumannCoeffC v₀ h₀ L₀ ε γ)
          (robinNeumannCoeffD v₀ h₀ L₀ ε γ)) η ≤ -L₀ * γ) ∧
      partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t < 0 ∧
      w_m₀ * (2 * Real.sqrt t) ≤ robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t ∧
      (z < robinNeumannSimilarityS γ t → 0 ≤ w_m₀ →
        0 < robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t) := by
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt (mul_nonneg hε hwm₀) hv₀
  have hC_pos := robinNeumannCoeffC_pos hL₀ hh₀ hwm₀ hε hγ htrans
  have hD_neg := robinNeumannCoeffD_neg hL₀.le hh₀ hv₀_pos hε hγ
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  let T := similarityFuncT C D
  obtain ⟨_, _, hT'γ, hTγ, _⟩ := isRobinNeumannSimilarityODESolution_iff.mp
    ((theorem_3_3_robinNeumann_ode_iff hγ (robinNeumann_denom_ne_zero hγ hε hh₀)).mpr
      ⟨rfl, rfl, htrans⟩)
  have h_deriv_neg : ∀ η, η ≤ γ → deriv T η ≤ -L₀ * γ := fun η hηγ ↦ by
    rw [deriv_similarityFuncT]; rw [deriv_similarityFuncT] at hT'γ
    linarith [mul_le_mul_of_nonneg_left (strictMono_erf.monotone hηγ)
      (mul_nonneg hC_pos.le (Real.sqrt_nonneg Real.pi))]
  have hη_le : similarityEta z t ≤ γ := by
    rw [← similarityEta_at_robinNeumann_boundary γ ht, similarityEta_apply, similarityEta_apply]
    exact div_le_div_of_nonneg_right hzs (mul_pos two_pos (Real.sqrt_pos.mpr ht)).le
  have hη_mem : similarityEta z t ∈ Icc 0 γ :=
    ⟨by rw [similarityEta_apply]; exact div_nonneg hz0 (by positivity), hη_le⟩
  have h_anti : StrictAntiOn T (Icc 0 γ) := strictAntiOn_of_deriv_neg (convex_Icc 0 γ)
    (differentiable_similarityFuncT C D).continuous.continuousOn fun η hη ↦ by
      rw [interior_Icc] at hη; exact lt_of_le_of_lt (h_deriv_neg η hη.2.le) (by nlinarith)
  have hw_eq := robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ z ht
  have hwz_eq : partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t =
      deriv T (similarityEta z t) := by
    rw [robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ z ht, deriv_similarityFuncT,
      similarityEta_apply]
  refine ⟨hC_pos, hD_neg, h_deriv_neg,
    by rw [hwz_eq]; exact lt_of_le_of_lt (h_deriv_neg _ hη_le) (by nlinarith), ?_, ?_⟩
  · rw [hw_eq, mul_comm w_m₀, ← hTγ]
    exact mul_le_mul_of_nonneg_left (h_anti.antitoneOn hη_mem ⟨hγ.le, le_rfl⟩ hη_le)
      (mul_nonneg two_pos.le (Real.sqrt_nonneg t))
  · intro hz_lt _
    have hη_lt : similarityEta z t < γ := by
      rw [← similarityEta_at_robinNeumann_boundary γ ht, similarityEta_apply, similarityEta_apply]
      exact div_lt_div_of_pos_right hz_lt (mul_pos two_pos (Real.sqrt_pos.mpr ht))
    rw [hw_eq]; exact mul_pos (by positivity)
      (by have := h_anti hη_mem ⟨hγ.le, le_rfl⟩ hη_lt; linarith [hTγ])

/-- Positivity of `1 - 2 m w^ε_z / (σ w^ε)` on `0 ≤ z ≤ s^ε(t)` for `t > 0`. -/
theorem robinNeumannSimilarityW_one_add_mul_coleHopf_pos
    {σ m L₀ h₀ v₀ w_m₀ ε γ z t : ℝ} (hσ : 0 < σ) (hm : 0 < m)
    (hL₀ : 0 < L₀) (hh₀ : 0 < h₀) (hwm₀ : 0 < w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀)
    (hγ : 0 < γ) (ht : 0 < t)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ)
    (hz0 : 0 ≤ z) (hzs : z ≤ robinNeumannSimilarityS γ t) :
    0 < 1 - 2 * m * partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t /
      (σ * robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t) := by
  obtain ⟨_, _, _, hwz_neg, hw_ge, _⟩ :=
    robinNeumannSimilarityW_pos_and_partialSpace_neg hL₀ hh₀ hwm₀.le hε hv₀ hγ ht htrans hz0 hzs
  have hw_pos : 0 < robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t :=
    lt_of_lt_of_le (mul_pos hwm₀ (by positivity)) hw_ge
  have hneg : 2 * m * partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t /
      (σ * robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hwz_neg) (mul_pos hσ hw_pos)
  linarith

/-! ### 3. Remark 3.4: Parametric Formulas and `t = 0` Singularity -/

private theorem robinNeumannSimilarityW_zero_vals (v₀ h₀ L₀ ε γ : ℝ) {t : ℝ} (ht : 0 < t) :
    robinNeumannSimilarityW v₀ h₀ L₀ ε γ 0 t =
        2 * robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt t ∧
      partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 t =
        robinNeumannCoeffD v₀ h₀ L₀ ε γ ∧
      partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 t =
        robinNeumannCoeffC v₀ h₀ L₀ ε γ / Real.sqrt t :=
  ⟨by rw [robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ 0 ht, similarityEta_apply,
      zero_div, similarityFuncT_zero]; ring,
   by rw [robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ 0 ht, zero_div, erf_zero]; ring,
   by rw [robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ 0 ht, zero_pow two_ne_zero, neg_zero,
      zero_div, Real.exp_zero, mul_one]⟩

private theorem robinNeumannSimilarityW_boundary_vals
    {L₀ h₀ v₀ w_m₀ ε γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    robinNeumannSimilarityW v₀ h₀ L₀ ε γ (robinNeumannSimilarityS γ t) t = 2 * w_m₀ * Real.sqrt t ∧
      partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannSimilarityS γ t) t =
        -L₀ * γ ∧
      partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannSimilarityS γ t) t =
        (L₀ * γ ^ 2 + w_m₀) / Real.sqrt t := by
  have hden := robinNeumann_denom_ne_zero hγ hε hh₀
  obtain ⟨_, _, hT'γ, hTγ, _⟩ := isRobinNeumannSimilarityODESolution_iff.mp
    ((theorem_3_3_robinNeumann_ode_iff hγ hden).mpr ⟨rfl, rfl, htrans⟩)
  have harg : robinNeumannSimilarityS γ t / (2 * Real.sqrt t) = γ := by
    simpa [similarityEta_apply] using similarityEta_at_robinNeumann_boundary γ ht
  refine ⟨by rw [robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ _ ht,
      similarityEta_at_robinNeumann_boundary γ ht, hTγ]; ring,
    by rw [robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ _ ht, harg]
       rw [deriv_similarityFuncT] at hT'γ; exact hT'γ, ?_⟩
  rw [robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ _ ht,
    show -(robinNeumannSimilarityS γ t) ^ 2 / (4 * t) = -γ ^ 2 by
      rw [robinNeumannSimilarityS_apply, mul_pow, mul_pow, Real.sq_sqrt ht.le]
      field_simp [ht.ne']; ring,
    div_mul_eq_mul_div, robinNeumannCoeffC_apply, div_mul_eq_mul_div]
  rw [robinNeumannGammaG_apply, robinNeumannGammaF_apply] at htrans
  congr 1; rw [div_eq_iff hden]; linarith

private theorem robinNeumann_parametricY0_val {σ m v₀ h₀ L₀ ε γ t : ℝ}
    (hσ : σ ≠ 0) (hm : m ≠ 0) (hC : robinNeumannCoeffC v₀ h₀ L₀ ε γ ≠ 0) (ht : 0 < t) :
    parametricY0FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) t =
      (1 / m) * Real.log (1 - m * robinNeumannCoeffD v₀ h₀ L₀ ε γ /
        (σ * robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt t)) := by
  obtain ⟨hw0, hwz0, _⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ ht
  apply mul_left_cancel₀ hm
  rw [parametricY0FromW_apply, parametricYFromW_apply, hw0, hwz0]
  simp only [one_div, mul_inv_cancel_left₀ hm]
  congr 1; field_simp [hσ, hC, (Real.sqrt_pos.mpr ht).ne']

private theorem robinNeumann_parametricY1_val {σ m L₀ v₀ h₀ w_m₀ ε γ t : ℝ}
    (hσ : σ ≠ 0) (hm : m ≠ 0) (hwm₀ : 0 < w_m₀) (ht : 0 < t)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    parametricY1FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannSimilarityS γ) t =
      (1 / m) * Real.log (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) := by
  obtain ⟨hws, hwzs, _⟩ := robinNeumannSimilarityW_boundary_vals ht hγ hε hh₀ htrans
  apply mul_left_cancel₀ hm
  rw [parametricY1FromW_apply, parametricYFromW_apply, hws, hwzs]
  simp only [one_div, mul_inv_cancel_left₀ hm]
  congr 1; field_simp [hσ, hwm₀.ne', (Real.sqrt_pos.mpr ht).ne']; ring

/-- Remark 3.4: explicit derivatives and parametric free-boundary formulas `Y_0(t)` and `Y_1(t)`
for `(P_4^*)` evaluated on `(robinNeumannSimilarityW, robinNeumannSimilarityS)` with strictly
positive logarithm arguments (`> 1`). -/
theorem remark_3_4_robinNeumann_parametric_P4Star
    {σ m ε L₀ v₀ h₀ w_m₀ γ z t : ℝ} (hσ : 0 < σ) (hm : 0 < m)
    (hL₀ : 0 < L₀) (hwm₀ : 0 < w_m₀) (ht : 0 < t) (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t =
        robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt Real.pi * erf (z / (2 * Real.sqrt t)) +
          robinNeumannCoeffD v₀ h₀ L₀ ε γ ∧
      partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t =
        (robinNeumannCoeffC v₀ h₀ L₀ ε γ / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) ∧
      parametricY0FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) t =
        (1 / m) * Real.log (1 - m * robinNeumannCoeffD v₀ h₀ L₀ ε γ /
          (σ * robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt t)) ∧
      parametricY1FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ)
          (robinNeumannSimilarityS γ) t =
        (1 / m) * Real.log (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) :=
  ⟨robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ z ht,
    robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ z ht,
    robinNeumann_parametricY0_val hσ.ne' hm.ne'
      (robinNeumannCoeffC_pos hL₀ hh₀ hwm₀.le hε hγ htrans).ne' ht,
    robinNeumann_parametricY1_val hσ.ne' hm.ne' hwm₀ ht hγ hε hh₀ htrans⟩

/-- Explicit parametric formula (19) (`\label{sol_1.1}`, `main.tex:605, 787`) for `θ^ε(y, t)`. -/
theorem remark_3_4_robinNeumann_parametric_theta
    {σ m ε L₀ v₀ h₀ γ z t : ℝ} (ht : 0 < t) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let η := z / (2 * Real.sqrt t)
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ
    let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    parametricThetaFromW σ m w z t =
      (m * (C * Real.sqrt Real.pi * erf η + D) * (2 * Real.sqrt t * (C * similarityBasisPhi η +
        D * η)) -
        (σ / 2) * (2 * Real.sqrt t * (C * similarityBasisPhi η + D * η)) ^ 2) /
      (((C / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t))) *
        (2 * Real.sqrt t * (C * similarityBasisPhi η + D * η)) -
        (C * Real.sqrt Real.pi * erf η + D) ^ 2) := by
  dsimp only; rw [parametricThetaFromW_apply,
    robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ z ht,
    robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ z ht,
    robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ z ht, similarityFuncT_apply,
    similarityEta_apply]

private theorem rn_nonintegrable_mul_inv {k t : ℝ} (hk : 0 < k) (ht : 0 < t) {g : ℝ → ℝ}
    (hg : ∀ τ, 0 < τ → g τ = k * τ⁻¹) : ¬ IntervalIntegrable g volume 0 t := fun hint ↦ by
  have hint_k : IntervalIntegrable (fun τ ↦ k * τ⁻¹) volume 0 t :=
    hint.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun τ hτ ↦ hg τ (by rw [uIoc_of_le ht.le] at hτ; exact hτ.1)))
  have hint_inv : IntervalIntegrable (fun τ : ℝ ↦ τ⁻¹) volume 0 t := by
    simpa [hk.ne'] using hint_k.const_mul k⁻¹
  rcases intervalIntegrable_inv_iff.mp hint_inv with h0 | hmem
  · exact ht.ne h0
  · exact hmem left_mem_uIcc

/-- Along `z = 0` when `2 C^2 - D^2 ≠ 0`, the `(13d)^*` boundary integrand equals
`(1 / 2) * τ⁻¹` for `τ > 0` (`main.tex:785-789`). -/
theorem remark_3_4_P4Star_integrand_eq_half_inv
    {σ m ε L₀ v₀ h₀ γ τ : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0)
    (hC : robinNeumannCoeffC v₀ h₀ L₀ ε γ ≠ 0)
    (hden_const : 2 * (robinNeumannCoeffC v₀ h₀ L₀ ε γ) ^ 2 -
      (robinNeumannCoeffD v₀ h₀ L₀ ε γ) ^ 2 ≠ 0)
    (hτ : 0 < τ)
    (hdom : 0 < 1 - m * robinNeumannCoeffD v₀ h₀ L₀ ε γ /
      (σ * robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt τ)) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let Y₀ := parametricY0FromW σ m w
    let θ₀ := fun t ↦ parametricThetaFromW σ m w 0 t
    σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * Y₀ τ) / (2 * θ₀ τ) = (1 / 2) * τ⁻¹ := by
  dsimp only
  set C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; set D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  have hsqrt_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
  obtain ⟨hw0, hwz0, hwzz0⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ hτ
  have hexpY0 : Real.exp (m * parametricY0FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) τ) =
      1 - m * D / (σ * C * Real.sqrt τ) := by
    rw [robinNeumann_parametricY0_val hσ hm hC hτ, ← mul_assoc, mul_one_div_cancel hm, one_mul,
      Real.exp_log hdom]
  have hfact : 2 * m * D * C * Real.sqrt τ - 2 * σ * C ^ 2 * τ =
      -(2 * C * Real.sqrt τ) * (σ * C * Real.sqrt τ - m * D) := by
    rw [(show 2 * σ * C ^ 2 * τ = 2 * σ * C ^ 2 * (Real.sqrt τ) ^ 2 by rw [hsq])]; ring
  have hθ0 : parametricThetaFromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 τ =
      (-(2 * C * Real.sqrt τ) * (σ * C * Real.sqrt τ - m * D)) / (2 * C ^ 2 - D ^ 2) := by
    rw [← hfact, parametricThetaFromW_apply, hw0, hwz0, hwzz0,
      (show C / Real.sqrt τ * (2 * C * Real.sqrt τ) - D ^ 2 = 2 * C ^ 2 - D ^ 2 by
        field_simp [hsqrt_ne])]
    congr 1; rw [show (2 * C * Real.sqrt τ) ^ 2 = 4 * C ^ 2 * (Real.sqrt τ) ^ 2 by ring, hsq]
    dsimp only [C, D]; ring
  have hlin : σ * C * Real.sqrt τ - m * D ≠ 0 := by
    have hpos : 0 < (σ * C * Real.sqrt τ - m * D) / (σ * C * Real.sqrt τ) := by
      rwa [(show (σ * C * Real.sqrt τ - m * D) / (σ * C * Real.sqrt τ) =
          1 - m * D / (σ * C * Real.sqrt τ) by field_simp [hσ, hC, hsqrt_ne])]
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have h1 : Real.exp (m * parametricY0FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) τ) - 1 =
      -(m * D) / (σ * C * Real.sqrt τ) := by
    rw [hexpY0]; field_simp [hσ, hC, hsqrt_ne]; ring
  have h2 : 2 * parametricThetaFromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 τ =
      (-(4 * C * Real.sqrt τ) * (σ * C * Real.sqrt τ - m * D)) / (2 * C ^ 2 - D ^ 2) := by
    rw [hθ0]; ring
  have hsub : 1 - m * D / (σ * C * Real.sqrt τ) =
      (σ * C * Real.sqrt τ - m * D) / (σ * C * Real.sqrt τ) := by
    field_simp [hσ, hC, hsqrt_ne]
  have hterm1 : σ ^ 2 * (-(m * D) / (σ * C * Real.sqrt τ)) ^ 2 / (4 * m ^ 2) =
      D ^ 2 / (4 * C ^ 2 * τ) := by
    field_simp [hσ, hm, hC, hsqrt_ne]; rw [hsq]
  have hterm2 : σ * (1 - m * D / (σ * C * Real.sqrt τ)) /
      ((-(4 * C * Real.sqrt τ) * (σ * C * Real.sqrt τ - m * D)) / (2 * C ^ 2 - D ^ 2)) =
      -(2 * C ^ 2 - D ^ 2) / (4 * C ^ 2 * τ) := by
    rw [hsub, div_div_eq_mul_div]
    calc σ * ((σ * C * Real.sqrt τ - m * D) / (σ * C * Real.sqrt τ)) * (2 * C ^ 2 - D ^ 2) /
          (-(4 * C * Real.sqrt τ) * (σ * C * Real.sqrt τ - m * D))
        = ((σ * C * Real.sqrt τ - m * D) * (σ * (2 * C ^ 2 - D ^ 2))) /
            ((σ * C * Real.sqrt τ - m * D) * (σ * C * Real.sqrt τ * -(4 * C * Real.sqrt τ))) := by
          field_simp [hσ, hC, hsqrt_ne]
      _ = (σ * (2 * C ^ 2 - D ^ 2)) / (σ * C * Real.sqrt τ * -(4 * C * Real.sqrt τ)) :=
          mul_div_mul_left _ _ hlin
      _ = -(2 * C ^ 2 - D ^ 2) / (4 * C ^ 2 * τ) := by
          field_simp [hσ, hC, hsqrt_ne]; rw [hsq]
  rw [h1, hexpY0, h2, hterm1, hterm2]
  field_simp [hC, hτ.ne']; ring

/-- Boundary singularity at `t = 0` under `(20)` for `(P_4^*)`:
(a) `w_m(0) = 0` and `w^ε(0, 0) = 0`, whereas `h(t) v(t) = 2 h₀ v₀ > 0`;
(b) `(coleHopfTransform σ w^ε 0 τ)^2 = (D^2 / (σ^2 C^2)) * τ⁻¹` for `τ > 0`, so it is not
`IntervalIntegrable` on `0..t`. -/
theorem remark_3_4_singularity_at_zero
    {σ ε L₀ v₀ h₀ w_m₀ γ t : ℝ} (hσ : σ ≠ 0) (hL₀ : 0 < L₀) (hh₀ : 0 < h₀)
    (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀) (hγ : 0 < γ) (ht : 0 < t)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ
    let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    let c := D ^ 2 / (σ ^ 2 * C ^ 2)
    specialMeltingTemp w_m₀ 0 = 0 ∧ w 0 0 = 0 ∧
      specialHeatTransfer h₀ t * specialFixedFaceTemp v₀ t = 2 * h₀ * v₀ ∧
      0 < specialHeatTransfer h₀ t * specialFixedFaceTemp v₀ t ∧ 0 < c ∧
      (∀ τ, 0 < τ → (coleHopfTransform σ w 0 τ) ^ 2 = c * τ⁻¹) ∧
      ¬ IntervalIntegrable (fun τ ↦ (coleHopfTransform σ w 0 τ) ^ 2) volume 0 t := by
  dsimp only
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt (mul_nonneg hε hwm₀) hv₀
  have hC_pos := robinNeumannCoeffC_pos hL₀ hh₀ hwm₀ hε hγ htrans
  have hD_neg := robinNeumannCoeffD_neg hL₀.le hh₀ hv₀_pos hε hγ
  set C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; set D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  set c := D ^ 2 / (σ ^ 2 * C ^ 2)
  have hc_pos : 0 < c := div_pos (sq_pos_of_ne_zero hD_neg.ne)
    (mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_pos hC_pos))
  have hhv_eq : specialHeatTransfer h₀ t * specialFixedFaceTemp v₀ t = 2 * h₀ * v₀ := by
    rw [specialHeatTransfer_apply, specialFixedFaceTemp_apply]
    field_simp [(Real.sqrt_pos.mpr ht).ne']
  have hscale : ∀ τ, 0 < τ →
      (coleHopfTransform σ (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) 0 τ) ^ 2 = c * τ⁻¹ :=
    fun τ hτ ↦ by
      obtain ⟨hw0, hwz0, _⟩ := robinNeumannSimilarityW_zero_vals v₀ h₀ L₀ ε γ hτ
      rw [coleHopfTransform_apply, hw0, hwz0]
      dsimp only [c, C, D]; field_simp [hσ, hC_pos.ne', (Real.sqrt_pos.mpr hτ).ne']
      rw [Real.sq_sqrt hτ.le]
  exact ⟨by simp [specialMeltingTemp_apply], by simp [robinNeumannSimilarityW_apply],
    hhv_eq, by rw [hhv_eq]; positivity, hc_pos, hscale,
    rn_nonintegrable_mul_inv hc_pos ht hscale⟩

end Papers.arxiv_2501_08746

end
