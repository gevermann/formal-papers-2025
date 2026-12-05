module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isidora Rapajić, Srboljub Simić, Endre
   Süli, "Modelling Capillary Rise with a Slip Boundary Condition: Well-posedness and Long-time
   Dynamics of Solutions to Washburn's Equation", arXiv:2502.14312,
   https://arxiv.org/abs/2502.14312, DOI: https://doi.org/10.1016/j.physd.2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2502_14312.DimensionalAnalysis

import PaperLib.Analysis.FixedPoint.DecreasingCone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Well-Posedness, Uniqueness, and Continuous Dependence for Washburn's Equation with Slip

This module completes the Hadamard well-posedness theory for the transformed and dimensionless
Washburn initial-value problems with wall slip (`arXiv:2502.14312`,
`CapillaryRiseWithSlip.tex`, Section 4):

1. **Uniqueness for `α ∈ (0, 3 / 2]`**: uniform strict positivity on `[0, S]` gives a positive
   lower bound `δ > 0`, making `u ↦ √(2u)` Lipschitz on `[δ, ∞)` so Grönwall's inequality
   forces uniqueness on `[0, S]`.
2. **Local uniqueness for `α = 0` via Precup's fixed-point theorem**: on `[0, s_*]` with
   `s_* = min (1 / 2) (min (√ω / β) S)`, the Volterra operator `T` maps the order interval
   `[s² / 6, s² / 2] ⊆ C([0, s_*], ℝ)` into itself, is decreasing, continuous, compact, and
   satisfies `T(c • v) ≤ (1 / √c) • T(v)` on `(0, 1)`. Since every `IsTransformedWashburnSolOn`
   solution at `α = 0` satisfies `s² / 6 ≤ u(s) ≤ s² / 2` on `[0, s_*]`, Precup's theorem
   (`existsUnique_fixedPoint_antitoneOn_Icc_of_le`) yields local uniqueness on `[0, s_*]`.
3. **Shifted Volterra identity and global `[0, ∞)` well-posedness**: exact shifted Volterra
   representation from `a ∈ [0, S]` (correcting the sign in `\eqref{eq::AA2}`/`\eqref{eq::AA3}`)
   plus Grönwall on `[s_*, S]` yields global uniqueness and existence on `[0, ∞)` for
   `transformedWashburnSol ω β α` (`α ∈ [0, 3 / 2]`), `dimensionlessWashburnSol ω β α`
   (`α ∈ (0, 3 / 2]`), and the dimensional IVP `IsDimensionalWashburnSol`.
4. **Hadamard continuous dependence**: `transformedWashburnSolMap ω β S : ℝ → C([0, S], ℝ)` is
   continuous on `[0, 3 / 2]` by Arzelà–Ascoli and uniqueness.
5. **Witnesses and `\eqref{eq::AA2}` counterexample**: concrete equilibrium, `α = 0`, and
   non-constant dimensionless uniqueness witnesses, plus an explicit counterexample on
   `transformedWashburnSol 1 1 0` showing the printed sign in `\eqref{eq::AA2}`/`\eqref{eq::AA3}`
   is false.

## Main declarations

- `CapillaryRiseWithSlip.eqOn_of_isTransformedWashburnSolOn_pos`,
  `CapillaryRiseWithSlip.isTransformedWashburnSolOn_zero_quad_bounds`,
  `CapillaryRiseWithSlip.eqOn_of_isTransformedWashburnSolOn_zero`,
  `CapillaryRiseWithSlip.eqOn_of_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.existsUniqueOn_isTransformedWashburnSolOn`.
- `CapillaryRiseWithSlip.eq_shiftedVolterra_of_isTransformedWashburnSolOn`.
- `CapillaryRiseWithSlip.transformedWashburnSol`,
  `CapillaryRiseWithSlip.transformedWashburnSol_def`,
  `CapillaryRiseWithSlip.eqOn_transformedWashburnSol_of_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.transformedWashburnSol_isTransformedWashburnSolOn`,
  `CapillaryRiseWithSlip.transformedWashburnSol_isTransformedWashburnSol`,
  `CapillaryRiseWithSlip.eqOn_transformedWashburnSol_of_isTransformedWashburnSol`,
  `CapillaryRiseWithSlip.existsUnique_eqOn_isTransformedWashburnSol`.
- `CapillaryRiseWithSlip.dimensionlessWashburnSol`,
  `CapillaryRiseWithSlip.dimensionlessWashburnSol_def`,
  `CapillaryRiseWithSlip.dimensionlessWashburnSol_isDimensionlessWashburnSol`,
  `CapillaryRiseWithSlip.eqOn_dimensionlessWashburnSol_of_isDimensionlessWashburnSol`,
  `CapillaryRiseWithSlip.existsUnique_eqOn_isDimensionlessWashburnSol`,
  `CapillaryRiseWithSlip.existsUnique_eqOn_isDimensionalWashburnSol`.
- `CapillaryRiseWithSlip.transformedWashburnSolMap`,
  `CapillaryRiseWithSlip.transformedWashburnSolMap_def`,
  `CapillaryRiseWithSlip.transformedWashburnSolMap_apply`,
  `CapillaryRiseWithSlip.continuousOn_transformedWashburnSolMap`.
- `CapillaryRiseWithSlip.aa2_printed_formula_ne_solution_witness`,
  `CapillaryRiseWithSlip.transformedWashburnSol_equilibrium_eq`,
  `CapillaryRiseWithSlip.transformedWashburnSol_alpha_zero_witness`,
  `CapillaryRiseWithSlip.dimensionlessWashburnSol_witness`.

## Source correspondence

- `CapillaryRiseWithSlip.tex`:
  - `\label{th::global}` (`α ∈ (0, 3/2]` uniqueness, `\alpha = 0` Precup fixed-point uniqueness,
    extension from `[0, s_*]` to `[0, S]`, global `[0, ∞)` well-posedness, Hadamard continuous
    dependence on `α ∈ [0, 3/2]`): `eqOn_of_isTransformedWashburnSolOn`,
    `existsUniqueOn_isTransformedWashburnSolOn`, `transformedWashburnSol_isTransformedWashburnSol`,
    `dimensionlessWashburnSol_isDimensionlessWashburnSol`,
    `continuousOn_transformedWashburnSolMap`.
  - `\label{eq::AA2}`, `\label{eq::AA3}`: `eq_shiftedVolterra_of_isTransformedWashburnSolOn`
    (corrected kernel factor) and `aa2_printed_formula_ne_solution_witness` (discrepancy check).

## Formalization Notes

- **Section 4 (`\label{eq::AA2}`, lines 824 and 832, sign typo)**:
  In the `[s_*, S]` integral identity for `α = 0`, `\eqref{eq::AA2}` and `\eqref{eq::AA3}` print
  `1 - \exp(\beta (s - s_*) / \sqrt{\omega})` in the coefficient of `u'_*`, omitting the minus
  sign in `1 - \exp(-\beta (s - s_*) / \sqrt{\omega})` required by the integrating-factor solution
  `washburnKernel ω β (s - s_*)` (`eq_shiftedVolterra_of_isTransformedWashburnSolOn`). Since
  `u'(s_*) > 0` for `α = 0`, the printed right-hand side is strictly smaller than `u(s)` for
  `s > s_*` (`aa2_printed_formula_ne_solution_witness` at `(ω, β, α, S) = (1, 1, 0, 1)`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace CapillaryRiseWithSlip

/-! ### 1. Positive-`α` Uniqueness and Shifted Grönwall Comparison -/

section GronwallUniqueness

private lemma abs_max_zero_sub_le' (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

private lemma abs_sqrt_sub_sqrt_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (abs_nonneg _)]
  wlog hab : b ≤ a generalizing a b
  · simpa [abs_sub_comm, sub_sq_comm] using this hb ha (le_of_not_ge hab)
  have hsqrt_le : b ≤ Real.sqrt a * Real.sqrt b := by
    calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
      _ ≤ Real.sqrt a * Real.sqrt b :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg b)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma abs_sqrt_two_sub_le {δ a b : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |Real.sqrt (2 * a) - Real.sqrt (2 * b)| ≤ (1 / Real.sqrt (2 * δ)) * |a - b| := by
  have h2δ : 0 < Real.sqrt (2 * δ) := Real.sqrt_pos.mpr (by positivity)
  have hsa : Real.sqrt (2 * δ) ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt (by linarith)
  have hsb : Real.sqrt (2 * δ) ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt (by linarith)
  have hsum_pos : 0 < Real.sqrt (2 * a) + Real.sqrt (2 * b) := by linarith
  have hprod :
      (Real.sqrt (2 * a) + Real.sqrt (2 * b)) * |Real.sqrt (2 * a) - Real.sqrt (2 * b)| =
        2 * |a - b| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    have ha0 : 0 ≤ 2 * a := by linarith
    have hb0 : 0 ≤ 2 * b := by linarith
    have hsq :
        (Real.sqrt (2 * a) + Real.sqrt (2 * b)) * (Real.sqrt (2 * a) - Real.sqrt (2 * b)) =
          2 * (a - b) := by nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    rw [hsq, abs_mul, abs_of_pos two_pos]
  calc |Real.sqrt (2 * a) - Real.sqrt (2 * b)|
      = (2 * |a - b|) / (Real.sqrt (2 * a) + Real.sqrt (2 * b)) :=
          eq_div_of_mul_eq hsum_pos.ne' (by linarith)
    _ ≤ (2 * |a - b|) / (2 * Real.sqrt (2 * δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = (1 / Real.sqrt (2 * δ)) * |a - b| := by field_simp [h2δ.ne']

private lemma eqOn_Icc_of_sol_eq_at {ω β α S a : ℝ} {u v : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (hv : IsTransformedWashburnSolOn ω β α S v)
    (ha0 : 0 ≤ a) (haS : a ≤ S) (hua : u a = v a)
    (hu'a : derivWithin u (Icc 0 S) a = derivWithin v (Icc 0 S) a)
    (hpos : ∃ δ > 0, ∀ s ∈ Icc a S, δ ≤ u s ∧ δ ≤ v s) :
    EqOn u v (Icc a S) := by
  rcases eq_or_lt_of_le haS with rfl | ha_lt
  · intro s hs; simpa [le_antisymm hs.2 hs.1] using hua
  · obtain ⟨δ, hδ, hlow⟩ := hpos
    have hω := hu.2.1; have hβ := hu.2.2.1
    set Kreal : ℝ := max 1 (β / Real.sqrt ω + 1 / Real.sqrt (2 * δ))
    have hK1 : 1 ≤ Kreal := le_max_left _ _
    let K : ℝ≥0 := Kreal.toNNReal
    let dom : ℝ → Set (ℝ × ℝ) := fun _ ↦ {p : ℝ × ℝ | δ ≤ p.1}
    let vec : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ p ↦
      (p.2, 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1))
    have hvec_lip : ∀ t ∈ Ico a S, LipschitzOnWith K (vec t) (dom t) := fun _ _ ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      have hd1 : |p.1 - q.1| ≤ dist p q := by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hd2 : |p.2 - q.2| ≤ dist p q := by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
      dsimp only [K, vec]
      rw [Real.coe_toNNReal Kreal (zero_le_one.trans hK1), Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le (hd2.trans (le_mul_of_one_le_left dist_nonneg hK1)) ?_
      rw [show (1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1)) -
            (1 - (β / Real.sqrt ω) * q.2 - Real.sqrt (2 * q.1)) =
          -(β / Real.sqrt ω) * (p.2 - q.2) - (Real.sqrt (2 * p.1) - Real.sqrt (2 * q.1)) by ring]
      calc |-(β / Real.sqrt ω) * (p.2 - q.2) - (Real.sqrt (2 * p.1) - Real.sqrt (2 * q.1))|
          ≤ |-(β / Real.sqrt ω) * (p.2 - q.2)| + |Real.sqrt (2 * p.1) - Real.sqrt (2 * q.1)| :=
              abs_sub _ _
        _ = (β / Real.sqrt ω) * |p.2 - q.2| + |Real.sqrt (2 * p.1) - Real.sqrt (2 * q.1)| := by
              rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
        _ ≤ (β / Real.sqrt ω) * dist p q + (1 / Real.sqrt (2 * δ)) * dist p q := by
              gcongr; exact (abs_sqrt_two_sub_le hδ hp hq).trans (by gcongr)
        _ = (β / Real.sqrt ω + 1 / Real.sqrt (2 * δ)) * dist p q := by ring
        _ ≤ Kreal * dist p q := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    let φ : ℝ → ℝ × ℝ := fun t ↦ (u t, derivWithin u (Icc 0 S) t)
    let ψ : ℝ → ℝ × ℝ := fun t ↦ (v t, derivWithin v (Icc 0 S) t)
    have hsub : Icc a S ⊆ Icc 0 S := Icc_subset_Icc_left ha0
    have hφ_cont : ContinuousOn φ (Icc a S) := (hu.2.2.2.2.2.1.continuousOn.mono hsub).prodMk
      fun s hs ↦ ((hu.hasDerivWithinAt_second (hsub hs)).mono hsub).continuousWithinAt
    have hψ_cont : ContinuousOn ψ (Icc a S) := (hv.2.2.2.2.2.1.continuousOn.mono hsub).prodMk
      fun s hs ↦ ((hv.hasDerivWithinAt_second (hsub hs)).mono hsub).continuousWithinAt
    have hφ_deriv : ∀ t ∈ Ico a S, HasDerivWithinAt φ (vec t (φ t)) (Ici t) t := fun t ht ↦ by
      have htS : t ∈ Ico 0 S := ⟨ha0.trans ht.1, ht.2⟩
      refine (hu.hasDerivWithinAt_Ici_first htS).prodMk
        ((hu.hasDerivWithinAt_Ici_second htS).congr_deriv ?_)
      have hode := hu.2.2.2.2.2.2.2.2 t ⟨htS.1, htS.2.le⟩
      dsimp [vec, φ]; linarith
    have hψ_deriv : ∀ t ∈ Ico a S, HasDerivWithinAt ψ (vec t (ψ t)) (Ici t) t := fun t ht ↦ by
      have htS : t ∈ Ico 0 S := ⟨ha0.trans ht.1, ht.2⟩
      refine (hv.hasDerivWithinAt_Ici_first htS).prodMk
        ((hv.hasDerivWithinAt_Ici_second htS).congr_deriv ?_)
      have hode := hv.2.2.2.2.2.2.2.2 t ⟨htS.1, htS.2.le⟩
      dsimp [vec, ψ]; linarith
    have hdist0 : dist (φ a) (ψ a) ≤ 0 := by simp [φ, ψ, hua, hu'a]
    have hgron := dist_le_of_trajectories_ODE_of_mem hvec_lip hφ_cont hφ_deriv
      (fun t ht ↦ (hlow t ⟨ht.1, ht.2.le⟩).1) hψ_cont hψ_deriv
      (fun t ht ↦ (hlow t ⟨ht.1, ht.2.le⟩).2) hdist0
    exact fun s hs ↦ congrArg Prod.fst
      (dist_eq_zero.mp (le_antisymm (by simpa using hgron s hs) dist_nonneg))

/-- Uniqueness on `[0, S]` for the transformed Washburn IVP when `α ∈ (0, 3 / 2]`. -/
theorem eqOn_of_isTransformedWashburnSolOn_pos {ω β α S : ℝ} {u v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 3 / 2)
    (hu : IsTransformedWashburnSolOn ω β α S u) (hv : IsTransformedWashburnSolOn ω β α S v) :
    EqOn u v (Icc 0 S) := by
  have hS := hu.1; have hne : (Icc (0 : ℝ) S).Nonempty := ⟨0, le_rfl, hS.le⟩
  obtain ⟨s₁, hs₁, hs₁_min⟩ := isCompact_Icc.exists_isMinOn hne hu.2.2.2.2.2.1.continuousOn
  obtain ⟨s₂, hs₂, hs₂_min⟩ := isCompact_Icc.exists_isMinOn hne hv.2.2.2.2.2.1.continuousOn
  exact eqOn_Icc_of_sol_eq_at hu hv le_rfl hS.le
    (hu.2.2.2.2.2.2.1.trans hv.2.2.2.2.2.2.1.symm)
    (hu.2.2.2.2.2.2.2.1.trans hv.2.2.2.2.2.2.2.1.symm)
    ⟨min (u s₁) (v s₂), lt_min (pos_of_mem_Icc_of_isTransformedWashburnSolOn hu hα0 hα1 hs₁)
      (pos_of_mem_Icc_of_isTransformedWashburnSolOn hv hα0 hα1 hs₂), fun s hs ↦
      ⟨(min_le_left _ _).trans (hs₁_min hs), (min_le_right _ _).trans (hs₂_min hs)⟩⟩

end GronwallUniqueness

/-! ### 2. `α = 0` Local Uniqueness via Precup's Fixed-Point Theorem -/

section AlphaZeroPrecup

private noncomputable def precupSStar (ω β S : ℝ) : ℝ :=
  min (1 / 2) (min (Real.sqrt ω / β) S)

private lemma precupSStar_pos {ω β S : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hS : 0 < S) :
    0 < precupSStar ω β S := lt_min (by norm_num) (lt_min (by positivity) hS)

private lemma precupSStar_le_half (ω β S : ℝ) : precupSStar ω β S ≤ 1 / 2 := min_le_left _ _

private lemma precupSStar_le_S (ω β S : ℝ) : precupSStar ω β S ≤ S :=
  (min_le_right _ _).trans (min_le_right _ _)

private lemma gamma_mul_precupSStar_le_one {ω β S : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    (β / Real.sqrt ω) * precupSStar ω β S ≤ 1 := by
  have h1 : precupSStar ω β S ≤ Real.sqrt ω / β := (min_le_right _ _).trans (min_le_left _ _)
  calc (β / Real.sqrt ω) * precupSStar ω β S
      ≤ (β / Real.sqrt ω) * (Real.sqrt ω / β) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp [(Real.sqrt_pos.mpr hω).ne']

private lemma sub_sq_half_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - (t - t ^ 2 / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - (1 - t)) t := fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by rw [(hg_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have hge := hmono self_mem_Ici hx hx
  dsimp [g] at hge; simp only [neg_zero, Real.exp_zero] at hge; linarith

private lemma abs_washburnKernel_sub_le {ω β a b : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |washburnKernel ω β a - washburnKernel ω β b| ≤ |a - b| := by
  set γ : ℝ := β / Real.sqrt ω
  have hω_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  have hd : ∀ t : ℝ, HasDerivAt (washburnKernel ω β) (Real.exp (-γ * t)) t := fun t ↦ by
    have hfun : washburnKernel ω β = fun r ↦ (Real.sqrt ω / β) * (1 - Real.exp (-γ * r)) := by
      ext r; rw [washburnKernel_def]
    rw [hfun]
    have hexp : HasDerivAt (fun r ↦ Real.exp (-γ * r)) (Real.exp (-γ * t) * (-γ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-γ)).exp
    refine (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (Real.sqrt ω / β)).congr_deriv ?_
    dsimp [γ]; field_simp; ring
  have hlip : LipschitzOnWith 1 (washburnKernel ω β) (Ici 0) :=
    Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Ici 0)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          NNReal.coe_one, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht
  simpa [Real.dist_eq] using hlip.dist_le_mul a ha b hb

private lemma washburnKernel_le_self {ω β d : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hd : 0 ≤ d) :
    washburnKernel ω β d ≤ d := by
  have h := abs_washburnKernel_sub_le hω hβ hd le_rfl
  rw [washburnKernel_zero, sub_zero, sub_zero, abs_of_nonneg hd] at h
  exact (le_abs_self _).trans h

private lemma washburnKernel_ge_quad {ω β d : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hd : 0 ≤ d) :
    d - (β / Real.sqrt ω) * d ^ 2 / 2 ≤ washburnKernel ω β d := by
  set γ : ℝ := β / Real.sqrt ω
  have hγ : 0 < γ := by positivity
  have hle := sub_sq_half_le_one_sub_exp_neg (mul_nonneg hγ.le hd)
  rw [washburnKernel_def]
  have hmul : (Real.sqrt ω / β) * (γ * d - (γ * d) ^ 2 / 2) ≤
      (Real.sqrt ω / β) * (1 - Real.exp (-(γ * d))) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have hω_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  have hid : (Real.sqrt ω / β) * (γ * d - (γ * d) ^ 2 / 2) = d - γ * d ^ 2 / 2 := by
    dsimp [γ]; field_simp
  rwa [hid, show -(γ * d) = -(β / Real.sqrt ω) * d by dsimp [γ]; ring] at hmul

private lemma washburnKernel_nonneg' {ω β d : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hd : 0 ≤ d) :
    0 ≤ washburnKernel ω β d := by
  rw [washburnKernel_def]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd)))

private noncomputable def extIcc {sStar : ℝ} (hs : 0 < sStar) (v : C(Icc (0 : ℝ) sStar, ℝ)) :
    ℝ → ℝ := fun t ↦ v (Set.projIcc 0 sStar hs.le t)

private lemma continuous_extIcc {sStar : ℝ} (hs : 0 < sStar) (v : C(Icc (0 : ℝ) sStar, ℝ)) :
    Continuous (extIcc hs v) := v.continuous.comp continuous_projIcc

private lemma extIcc_of_mem {sStar : ℝ} (hs : 0 < sStar) (v : C(Icc (0 : ℝ) sStar, ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 sStar) : extIcc hs v t = v ⟨t, ht⟩ := by
  dsimp [extIcc]; rw [Set.projIcc_of_mem hs.le ht]

private lemma continuous_precupIntegrand (ω β sStar : ℝ) (hs : 0 < sStar)
    (v : C(Icc (0 : ℝ) sStar, ℝ)) (s : ℝ) :
    Continuous
      (fun t ↦ washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (extIcc hs v t) 0))) := by
  have hvc := continuous_extIcc hs v; fun_prop

private lemma integral_sub_left_id (s : ℝ) : ∫ t in (0 : ℝ)..s, (s - t) = s ^ 2 / 2 := by
  simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) s (a := (0 : ℝ)) (b := s)

private noncomputable def precupFun (ω β sStar : ℝ) (hs : 0 < sStar)
    (v : C(Icc (0 : ℝ) sStar, ℝ)) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (extIcc hs v t) 0))

private lemma continuous_precupFun (ω β sStar : ℝ) (hs : 0 < sStar)
    (v : C(Icc (0 : ℝ) sStar, ℝ)) : Continuous (precupFun ω β sStar hs v) := by
  set γ : ℝ := β / Real.sqrt ω
  let f : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (2 * max (extIcc hs v t) 0)
  have hf_cont : Continuous f := by have hv_cont := continuous_extIcc hs v; fun_prop
  let g : ℝ → ℝ := fun t ↦ Real.exp (γ * t) * f t
  have hg_cont : Continuous g := by fun_prop
  have heq : precupFun ω β sStar hs v = fun r ↦
      (Real.sqrt ω / β) * (∫ t in (0 : ℝ)..r, f t) -
        (Real.sqrt ω / β) * Real.exp (-γ * r) * (∫ t in (0 : ℝ)..r, g t) := by
    ext r
    have heq_in : (fun t ↦ washburnKernel ω β (r - t) * f t) =
        fun t ↦ (Real.sqrt ω / β) * f t - (Real.sqrt ω / β) * Real.exp (-γ * r) * g t := by
      ext t; rw [washburnKernel_def, show -(β / Real.sqrt ω) * (r - t) = -γ * r + γ * t by
        dsimp [γ]; ring, Real.exp_add]; dsimp [g]; ring
    dsimp [precupFun]
    rw [intervalIntegral.integral_congr fun t _ ↦ congrFun heq_in t,
      intervalIntegral.integral_sub ((hf_cont.const_mul _).intervalIntegrable 0 r)
        ((hg_cont.const_mul _).intervalIntegrable 0 r),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]
  have h1 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hf_cont.intervalIntegrable a b) 0
  have h2 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  fun_prop

private noncomputable def precupOp (ω β sStar : ℝ) (hs : 0 < sStar) :
    C(Icc (0 : ℝ) sStar, ℝ) → C(Icc (0 : ℝ) sStar, ℝ) :=
  fun v ↦ ⟨fun s ↦ precupFun ω β sStar hs v s.1,
    (continuous_precupFun ω β sStar hs v).comp continuous_subtype_val⟩

private lemma precupOp_antitone {ω β sStar : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hs : 0 < sStar) :
    Antitone (precupOp ω β sStar hs) := fun v w hvw s ↦ by
  change precupFun ω β sStar hs w s.1 ≤ precupFun ω β sStar hs v s.1
  refine intervalIntegral.integral_mono_on s.2.1
    ((continuous_precupIntegrand ω β sStar hs w s.1).intervalIntegrable 0 s.1)
    ((continuous_precupIntegrand ω β sStar hs v s.1).intervalIntegrable 0 s.1) fun t ht ↦ ?_
  have hle : extIcc hs v t ≤ extIcc hs w t := hvw (Set.projIcc 0 sStar hs.le t)
  have h2le : 2 * max (extIcc hs v t) 0 ≤ 2 * max (extIcc hs w t) 0 := by gcongr
  have hsqrt := Real.sqrt_le_sqrt h2le
  exact mul_le_mul_of_nonneg_left (by linarith) (washburnKernel_nonneg' hω hβ (sub_nonneg.mpr ht.2))

private lemma continuous_precupOp {ω β sStar : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hs : 0 < sStar) :
    Continuous (precupOp ω β sStar hs) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let δ : ℝ := (ε / (sStar ^ 2 + 1)) ^ 2 / 2
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  have hw' : dist v w < δ := by simpa [dist_comm] using hw
  rw [dist_eq_norm]
  have hnorm_le : ‖precupOp ω β sStar hs w - precupOp ω β sStar hs v‖ ≤
      sStar ^ 2 * Real.sqrt (2 * dist v w) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
    change |precupFun ω β sStar hs w s.1 - precupFun ω β sStar hs v s.1| ≤ _
    have hdiff : precupFun ω β sStar hs w s.1 - precupFun ω β sStar hs v s.1 =
        ∫ t in (0 : ℝ)..s.1, washburnKernel ω β (s.1 - t) *
          (Real.sqrt (2 * max (extIcc hs v t) 0) - Real.sqrt (2 * max (extIcc hs w t) 0)) := by
      dsimp [precupFun]
      rw [← intervalIntegral.integral_sub
        ((continuous_precupIntegrand ω β sStar hs w s.1).intervalIntegrable 0 s.1)
        ((continuous_precupIntegrand ω β sStar hs v s.1).intervalIntegrable 0 s.1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hdiff, ← Real.norm_eq_abs]
    have hbd : ∀ t ∈ uIoc 0 s.1,
        ‖washburnKernel ω β (s.1 - t) *
          (Real.sqrt (2 * max (extIcc hs v t) 0) - Real.sqrt (2 * max (extIcc hs w t) 0))‖ ≤
          sStar * Real.sqrt (2 * dist v w) := fun t ht ↦ by
      rw [uIoc_of_le s.2.1] at ht
      have hker0 := washburnKernel_nonneg' hω hβ (sub_nonneg.mpr ht.2)
      have hker_le : washburnKernel ω β (s.1 - t) ≤ sStar :=
        (washburnKernel_le_self hω hβ (sub_nonneg.mpr ht.2)).trans (by linarith [ht.1, s.2.2])
      have hdiff_pt : |extIcc hs v t - extIcc hs w t| ≤ dist v w := by
        rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
      have hsq : |Real.sqrt (2 * max (extIcc hs v t) 0) -
          Real.sqrt (2 * max (extIcc hs w t) 0)| ≤ Real.sqrt (2 * dist v w) := by
        refine (abs_sqrt_sub_sqrt_le' (by positivity) (by positivity)).trans (Real.sqrt_le_sqrt ?_)
        have hm := abs_max_zero_sub_le' (extIcc hs v t) (extIcc hs w t)
        calc |2 * max (extIcc hs v t) 0 - 2 * max (extIcc hs w t) 0|
            = 2 * |max (extIcc hs v t) 0 - max (extIcc hs w t) 0| := by
                rw [← mul_sub, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * dist v w := by gcongr; exact hm.trans hdiff_pt
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker0]
      exact mul_le_mul hker_le hsq (abs_nonneg _) hs.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_nonneg s.2.1] at hint
    exact hint.trans (calc sStar * Real.sqrt (2 * dist v w) * s.1
        ≤ sStar * Real.sqrt (2 * dist v w) * sStar :=
            mul_le_mul_of_nonneg_left s.2.2 (by positivity)
      _ = sStar ^ 2 * Real.sqrt (2 * dist v w) := by ring)
  have hsqrt_lt : Real.sqrt (2 * dist v w) < ε / (sStar ^ 2 + 1) := by
    have hlt : 2 * dist v w < (ε / (sStar ^ 2 + 1)) ^ 2 := by dsimp [δ] at hw'; linarith
    calc Real.sqrt (2 * dist v w)
        < Real.sqrt ((ε / (sStar ^ 2 + 1)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = ε / (sStar ^ 2 + 1) := Real.sqrt_sq (by positivity)
  have hmul : sStar ^ 2 * Real.sqrt (2 * dist v w) < sStar ^ 2 * (ε / (sStar ^ 2 + 1)) :=
    mul_lt_mul_of_pos_left hsqrt_lt (sq_pos_of_pos hs)
  have hlt_eps : sStar ^ 2 * (ε / (sStar ^ 2 + 1)) < ε := by
    have hden : 0 < sStar ^ 2 + 1 := by positivity
    calc sStar ^ 2 * (ε / (sStar ^ 2 + 1))
        = ε * (sStar ^ 2 / (sStar ^ 2 + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hε
      _ = ε := mul_one ε
  linarith

private noncomputable def precupLower (sStar : ℝ) : C(Icc (0 : ℝ) sStar, ℝ) :=
  ⟨fun s ↦ s.1 ^ 2 / 6, by fun_prop⟩

private noncomputable def precupUpper (sStar : ℝ) : C(Icc (0 : ℝ) sStar, ℝ) :=
  ⟨fun s ↦ s.1 ^ 2 / 2, by fun_prop⟩

private lemma precupLower_le_precupOp_upper {ω β S : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hS : 0 < S) :
    precupLower (precupSStar ω β S) ≤
      precupOp ω β (precupSStar ω β S) (precupSStar_pos hω hβ hS)
        (precupUpper (precupSStar ω β S)) := by
  let sStar := precupSStar ω β S
  have hs := precupSStar_pos hω hβ hS
  let γ : ℝ := β / Real.sqrt ω
  intro s
  change s.1 ^ 2 / 6 ≤ precupFun ω β sStar hs (precupUpper sStar) s.1
  have hquad_cont : Continuous (fun t ↦ (1 / 2 : ℝ) * ((s.1 - t) - γ * (s.1 - t) ^ 2 / 2)) := by
    fun_prop
  have hint_mono :
      ∫ t in (0 : ℝ)..s.1, (1 / 2 : ℝ) * ((s.1 - t) - γ * (s.1 - t) ^ 2 / 2) ≤
        precupFun ω β sStar hs (precupUpper sStar) s.1 := by
    refine intervalIntegral.integral_mono_on s.2.1 (hquad_cont.intervalIntegrable 0 s.1)
      ((continuous_precupIntegrand ω β sStar hs (precupUpper sStar) s.1).intervalIntegrable 0 s.1)
      fun t ht ↦ ?_
    rw [extIcc_of_mem hs _ ⟨ht.1, ht.2.trans s.2.2⟩]
    change _ ≤ washburnKernel ω β (s.1 - t) * (1 - Real.sqrt (2 * max (t ^ 2 / 2) 0))
    rw [max_eq_left (by positivity), show 2 * (t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq ht.1]
    have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2, s.2.2, precupSStar_le_half ω β S]
    have hker := washburnKernel_ge_quad hω hβ (sub_nonneg.mpr ht.2)
    calc (1 / 2 : ℝ) * ((s.1 - t) - γ * (s.1 - t) ^ 2 / 2)
        ≤ (1 / 2) * washburnKernel ω β (s.1 - t) := mul_le_mul_of_nonneg_left hker (by norm_num)
      _ ≤ (1 - t) * washburnKernel ω β (s.1 - t) :=
          mul_le_mul_of_nonneg_right h1t (washburnKernel_nonneg' hω hβ (sub_nonneg.mpr ht.2))
      _ = washburnKernel ω β (s.1 - t) * (1 - t) := mul_comm _ _
  have hint_eval :
      ∫ t in (0 : ℝ)..s.1, (1 / 2 : ℝ) * ((s.1 - t) - γ * (s.1 - t) ^ 2 / 2) =
        (s.1 ^ 2 / 4) * (1 - γ * s.1 / 3) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub : ∫ t in (0 : ℝ)..s.1, ((s.1 - t) - γ * (s.1 - t) ^ 2 / 2) =
        ∫ x in (0 : ℝ)..s.1, (x - γ * x ^ 2 / 2) := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ x - γ * x ^ 2 / 2) s.1 (a := (0 : ℝ)) (b := s.1)
    have hpow1 : ∫ x in (0 : ℝ)..s.1, x = s.1 ^ 2 / 2 := by simp
    have hpow2 : ∫ x in (0 : ℝ)..s.1, γ * x ^ 2 / 2 = γ * s.1 ^ 3 / 6 := by
      rw [show (fun x : ℝ ↦ γ * x ^ 2 / 2) = fun x ↦ (γ / 2) * x ^ 2 by ext x; ring,
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    have hind : ∫ x in (0 : ℝ)..s.1, (x - γ * x ^ 2 / 2) =
        (∫ x in (0 : ℝ)..s.1, x) - ∫ x in (0 : ℝ)..s.1, γ * x ^ 2 / 2 :=
      intervalIntegral.integral_sub
        ((continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 s.1)
        ((by fun_prop : Continuous fun x : ℝ ↦ γ * x ^ 2 / 2).intervalIntegrable 0 s.1)
    rw [hsub, hind, hpow1, hpow2]; ring
  have hγs : γ * s.1 ≤ 1 :=
    (mul_le_mul_of_nonneg_left s.2.2 (by positivity)).trans (gamma_mul_precupSStar_le_one hω hβ)
  have hlow : s.1 ^ 2 / 6 ≤ (s.1 ^ 2 / 4) * (1 - γ * s.1 / 3) := by nlinarith [sq_nonneg s.1]
  linarith

private lemma precupOp_lower_le_upper {ω β S : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hS : 0 < S) :
    precupOp ω β (precupSStar ω β S) (precupSStar_pos hω hβ hS)
        (precupLower (precupSStar ω β S)) ≤
      precupUpper (precupSStar ω β S) := by
  let sStar := precupSStar ω β S
  have hs := precupSStar_pos hω hβ hS
  intro s
  change precupFun ω β sStar hs (precupLower sStar) s.1 ≤ s.1 ^ 2 / 2
  have hint_mono :
      precupFun ω β sStar hs (precupLower sStar) s.1 ≤ ∫ t in (0 : ℝ)..s.1, (s.1 - t) := by
    refine intervalIntegral.integral_mono_on s.2.1
      ((continuous_precupIntegrand ω β sStar hs (precupLower sStar) s.1).intervalIntegrable 0 s.1)
      ((by fun_prop : Continuous fun t ↦ s.1 - t).intervalIntegrable 0 s.1) fun t ht ↦ ?_
    have hker0 := washburnKernel_nonneg' hω hβ (sub_nonneg.mpr ht.2)
    have hker_le := washburnKernel_le_self hω hβ (sub_nonneg.mpr ht.2)
    have hf_le : 1 - Real.sqrt (2 * max (extIcc hs (precupLower sStar) t) 0) ≤ 1 := by
      linarith [Real.sqrt_nonneg (2 * max (extIcc hs (precupLower sStar) t) 0)]
    exact ((mul_le_mul_of_nonneg_left hf_le hker0).trans_eq (mul_one _)).trans hker_le
  linarith [integral_sub_left_id s.1]

private lemma precupOp_compact_on_Icc {ω β S : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hS : 0 < S)
    (A : Set C(Icc (0 : ℝ) (precupSStar ω β S), ℝ))
    (hA : A ⊆ Set.Icc (precupLower (precupSStar ω β S)) (precupUpper (precupSStar ω β S))) :
    IsCompact (closure (precupOp ω β (precupSStar ω β S) (precupSStar_pos hω hβ hS) '' A)) := by
  let sStar := precupSStar ω β S
  have hs := precupSStar_pos hω hβ hS
  let T := precupOp ω β sStar hs
  change IsCompact (closure (T '' A))
  rw [Set.image_eq_range T A]
  have hmaps : MapsTo T (Set.Icc (precupLower sStar) (precupUpper sStar))
      (Set.Icc (precupLower sStar) (precupUpper sStar)) :=
    mapsTo_Icc_of_antitoneOn (fun _ ↦ by dsimp [precupLower]; positivity)
      ((precupOp_antitone hω hβ hs).antitoneOn _) (precupLower_le_precupOp_upper hω hβ hS)
      (precupOp_lower_le_upper hω hβ hS)
  have hpt : ∀ s : Icc (0 : ℝ) sStar,
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ v : A, T v.1 s ∈ Q := fun s ↦ by
    refine ⟨Icc 0 (sStar ^ 2 / 2), isCompact_Icc, fun v ↦ ?_⟩
    have hv_mem := hmaps (hA v.2)
    have hlo : s.1 ^ 2 / 6 ≤ T v.1 s := hv_mem.1 s
    have hup : T v.1 s ≤ s.1 ^ 2 / 2 := hv_mem.2 s
    refine ⟨by linarith [sq_nonneg s.1], by nlinarith [s.2.1, s.2.2]⟩
  have hlip : ∀ v : A, LipschitzWith (2 * sStar).toNNReal (fun s ↦ T v.1 s) := fun v ↦ by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    wlog hs12 : s₁.1 ≤ s₂.1 generalizing s₁ s₂
    · simpa [dist_comm] using this s₂ s₁ (le_of_not_ge hs12)
    have hF_bd : ∀ t ∈ Icc (0 : ℝ) sStar, |1 - Real.sqrt (2 * max (extIcc hs v.1 t) 0)| ≤ 1 :=
      fun t ht ↦ by
        rw [extIcc_of_mem hs v.1 ht]
        have hv0 : 0 ≤ v.1 ⟨t, ht⟩ := by
          have hlo : t ^ 2 / 6 ≤ v.1 ⟨t, ht⟩ := (hA v.2).1 ⟨t, ht⟩
          linarith [sq_nonneg t]
        have hup : v.1 ⟨t, ht⟩ ≤ t ^ 2 / 2 := (hA v.2).2 ⟨t, ht⟩
        have hv1 : v.1 ⟨t, ht⟩ ≤ 1 / 8 := by nlinarith [ht.1, ht.2, precupSStar_le_half ω β S]
        have hsq : Real.sqrt (2 * max (v.1 ⟨t, ht⟩) 0) ≤ 1 / 2 := by
          rw [max_eq_left hv0]
          calc Real.sqrt (2 * v.1 ⟨t, ht⟩) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by linarith)
            _ = 1 / 2 := by
                rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact abs_le.mpr ⟨by linarith, by linarith [Real.sqrt_nonneg (2 * max (v.1 ⟨t, ht⟩) 0)]⟩
    let F : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (2 * max (extIcc hs v.1 t) 0)
    have hF_cont : Continuous F := by have hv_c := continuous_extIcc hs v.1; fun_prop
    have hi : ∀ r a b : ℝ,
        IntervalIntegrable (fun t ↦ washburnKernel ω β (r - t) * F t) volume a b :=
      fun r a b ↦ ((continuous_washburnKernel ω β).comp (continuous_const.sub continuous_id) |>.mul
        hF_cont).intervalIntegrable a b
    have hsplit : T v.1 s₂ - T v.1 s₁ =
        (∫ t in (0 : ℝ)..s₁.1,
            (washburnKernel ω β (s₂.1 - t) - washburnKernel ω β (s₁.1 - t)) * F t) +
          (∫ t in s₁.1..s₂.1, washburnKernel ω β (s₂.1 - t) * F t) := by
      change precupFun ω β sStar hs v.1 s₂.1 - precupFun ω β sStar hs v.1 s₁.1 = _
      dsimp only [precupFun]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi s₂.1 0 s₁.1) (hi s₂.1 s₁.1 s₂.1),
        add_sub_right_comm, ← intervalIntegral.integral_sub (hi s₂.1 0 s₁.1) (hi s₁.1 0 s₁.1)]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have h1_bd : ∀ t ∈ uIoc 0 s₁.1,
        ‖(washburnKernel ω β (s₂.1 - t) - washburnKernel ω β (s₁.1 - t)) * F t‖ ≤ s₂.1 - s₁.1 :=
      fun t ht ↦ by
        rw [uIoc_of_le s₁.2.1] at ht
        have hker := abs_washburnKernel_sub_le hω hβ (sub_nonneg.mpr (ht.2.trans hs12))
          (sub_nonneg.mpr ht.2)
        rw [show (s₂.1 - t) - (s₁.1 - t) = s₂.1 - s₁.1 by ring, abs_of_nonneg (sub_nonneg.mpr hs12)]
          at hker
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hker (hF_bd t ⟨ht.1.le, ht.2.trans s₁.2.2⟩) (abs_nonneg _)
          (sub_nonneg.mpr hs12)).trans_eq (mul_one _)
    have h2_bd : ∀ t ∈ uIoc s₁.1 s₂.1, ‖washburnKernel ω β (s₂.1 - t) * F t‖ ≤ sStar :=
      fun t ht ↦ by
        rw [uIoc_of_le hs12] at ht
        have hker0 := washburnKernel_nonneg' hω hβ (sub_nonneg.mpr ht.2)
        have hker_le : washburnKernel ω β (s₂.1 - t) ≤ sStar :=
          (washburnKernel_le_self hω hβ (sub_nonneg.mpr ht.2)).trans
            (by linarith [s₁.2.1, ht.1, s₂.2.2])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker0]
        exact (mul_le_mul hker_le (hF_bd t ⟨s₁.2.1.trans ht.1.le, ht.2.trans s₂.2.2⟩)
          (abs_nonneg _) hs.le).trans_eq (mul_one _)
    have hint1 := intervalIntegral.norm_integral_le_of_norm_le_const h1_bd
    have hint2 := intervalIntegral.norm_integral_le_of_norm_le_const h2_bd
    rw [sub_zero, abs_of_nonneg s₁.2.1] at hint1
    rw [abs_of_nonneg (sub_nonneg.mpr hs12)] at hint2
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      abs_sub_comm s₁.1 s₂.1, abs_sub_comm (T v.1 s₁) (T v.1 s₂),
      abs_of_nonneg (sub_nonneg.mpr hs12), hsplit]
    exact (abs_add_le _ _).trans (by
      rw [Real.norm_eq_abs] at hint1 hint2
      have h12 : (s₂.1 - s₁.1) * s₁.1 ≤ (s₂.1 - s₁.1) * sStar :=
        mul_le_mul_of_nonneg_left s₁.2.2 (sub_nonneg.mpr hs12)
      linarith)
  have hequi : Equicontinuous fun v : A ↦ ⇑(T v.1) :=
    Metric.equicontinuous_of_continuity_modulus (fun h ↦ (2 * sStar) * h)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 * sStar)) _ fun x y v ↦ by
        simpa [Real.coe_toNNReal (2 * sStar) (by positivity)] using (hlip v).dist_le_mul x y
  exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt

private lemma precupOp_subhomogeneous {ω β S : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hS : 0 < S)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {v : C(Icc (0 : ℝ) (precupSStar ω β S), ℝ)}
    (hv : v ∈ Set.Icc (precupLower (precupSStar ω β S)) (precupUpper (precupSStar ω β S))) :
    precupOp ω β (precupSStar ω β S) (precupSStar_pos hω hβ hS) (c • v) ≤
      (1 / Real.sqrt c) • precupOp ω β (precupSStar ω β S) (precupSStar_pos hω hβ hS) v := by
  let sStar := precupSStar ω β S
  have hs := precupSStar_pos hω hβ hS
  have hsqc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc.1
  intro s
  change precupFun ω β sStar hs (c • v) s.1 ≤ (1 / Real.sqrt c) * precupFun ω β sStar hs v s.1
  dsimp only [precupFun]
  rw [← intervalIntegral.integral_const_mul]
  have h2_cont : Continuous (fun t ↦ (1 / Real.sqrt c) *
      (washburnKernel ω β (s.1 - t) * (1 - Real.sqrt (2 * max (extIcc hs v t) 0)))) :=
    continuous_const.mul (continuous_precupIntegrand ω β sStar hs v s.1)
  refine intervalIntegral.integral_mono_on s.2.1
    ((continuous_precupIntegrand ω β sStar hs (c • v) s.1).intervalIntegrable 0 s.1)
    (h2_cont.intervalIntegrable 0 s.1) fun t ht ↦ ?_
  have ht_mem : t ∈ Icc 0 sStar := ⟨ht.1, ht.2.trans s.2.2⟩
  have hv0 : 0 ≤ v ⟨t, ht_mem⟩ := le_trans (by dsimp [precupLower]; positivity) (hv.1 ⟨t, ht_mem⟩)
  have hvu : v ⟨t, ht_mem⟩ ≤ sStar ^ 2 / 2 := by
    have hup : v ⟨t, ht_mem⟩ ≤ t ^ 2 / 2 := hv.2 ⟨t, ht_mem⟩
    nlinarith [ht.1, ht_mem.2]
  have hsc_v : Real.sqrt (2 * v ⟨t, ht_mem⟩) ≤ 1 / 2 := by
    have hle : 2 * v ⟨t, ht_mem⟩ ≤ 1 / 4 := by nlinarith [hvu, precupSStar_le_half ω β S, hs]
    exact (Real.sqrt_le_sqrt hle).trans_eq
      (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hsqc_lt : Real.sqrt c < 1 := by simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hc.1.le hc.2
  have hineq : 1 - Real.sqrt (2 * (c * v ⟨t, ht_mem⟩)) ≤
      (1 / Real.sqrt c) * (1 - Real.sqrt (2 * v ⟨t, ht_mem⟩)) := by
    rw [show 2 * (c * v ⟨t, ht_mem⟩) = c * (2 * v ⟨t, ht_mem⟩) by ring,
      Real.sqrt_mul hc.1.le (2 * v ⟨t, ht_mem⟩)]
    have hcsq : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.1.le).symm
    have hmul : Real.sqrt (2 * v ⟨t, ht_mem⟩) * (1 - c) ≤ 1 - Real.sqrt c := by
      have hid : 1 - c = (1 + Real.sqrt c) * (1 - Real.sqrt c) := by
        nlinarith [Real.sq_sqrt hc.1.le]
      have hfac : Real.sqrt (2 * v ⟨t, ht_mem⟩) * (1 + Real.sqrt c) ≤ 1 := by
        nlinarith [Real.sqrt_nonneg (2 * v ⟨t, ht_mem⟩), hsc_v, hsqc.le, hsqc_lt]
      rw [hid]
      nlinarith [sub_nonneg.mpr hsqc_lt.le, hfac]
    have hclear : Real.sqrt c - c * Real.sqrt (2 * v ⟨t, ht_mem⟩) ≤
        1 - Real.sqrt (2 * v ⟨t, ht_mem⟩) := by nlinarith
    have heq : 1 - Real.sqrt c * Real.sqrt (2 * v ⟨t, ht_mem⟩) =
        (Real.sqrt c - c * Real.sqrt (2 * v ⟨t, ht_mem⟩)) / Real.sqrt c := by
      symm; rw [div_eq_iff hsqc.ne']; nlinarith [hcsq]
    rw [heq, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hclear hsqc.le
  rw [extIcc_of_mem hs (c • v) ht_mem, extIcc_of_mem hs v ht_mem]
  change washburnKernel ω β (s.1 - t) * (1 - Real.sqrt (2 * max (c * v ⟨t, ht_mem⟩) 0)) ≤
    (1 / Real.sqrt c) * (washburnKernel ω β (s.1 - t) *
      (1 - Real.sqrt (2 * max (v ⟨t, ht_mem⟩) 0)))
  rw [max_eq_left (mul_nonneg hc.1.le hv0), max_eq_left hv0]
  exact (mul_le_mul_of_nonneg_left hineq
    (washburnKernel_nonneg' hω hβ (sub_nonneg.mpr ht.2))).trans_eq (mul_left_comm _ _ _)

private noncomputable def restrSStar {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    C(Icc (0 : ℝ) (precupSStar ω β S), ℝ) :=
  ⟨fun r ↦ u r.1, hu.2.2.2.2.2.1.continuousOn.comp_continuous continuous_subtype_val
    fun r ↦ ⟨r.2.1, r.2.2.trans (precupSStar_le_S ω β S)⟩⟩

private lemma restrSStar_isFixedPt {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) :
    precupOp ω β (precupSStar ω β S) (precupSStar_pos hu.2.1 hu.2.2.1 hu.1) (restrSStar hu) =
      restrSStar hu := by
  have hS := hu.1; have hω := hu.2.1; have hβ := hu.2.2.1
  let sStar := precupSStar ω β S
  have hsStar := precupSStar_pos hω hβ hS
  have hvol := eq_washburnVolterra_of_isTransformedWashburnSolOn hu
  ext r
  change precupFun ω β sStar hsStar (restrSStar hu) r.1 = (restrSStar hu) r
  have hrhs : (restrSStar hu) r = u r.1 := rfl
  have hvol_r := hvol r.1 ⟨r.2.1, r.2.2.trans (precupSStar_le_S ω β S)⟩
  rw [washburnVolterra_def, zero_pow two_ne_zero, zero_div, zero_add] at hvol_r
  dsimp only [precupFun]
  rw [hrhs, hvol_r]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le r.2.1] at ht
  rw [extIcc_of_mem hsStar (restrSStar hu) ⟨ht.1, ht.2.trans r.2.2⟩]
  rfl

/-- For `α = 0`, every solution `u` of `IsTransformedWashburnSolOn ω β 0 S u` satisfies
`s² / 6 ≤ u s ≤ s² / 2` on `[0, s_*]`, where `s_* = min (1 / 2) (min (√ω / β) S)`. -/
theorem isTransformedWashburnSolOn_zero_quad_bounds {ω β S : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u)
    {s : ℝ} (hs : s ∈ Icc 0 (min (1 / 2) (min (Real.sqrt ω / β) S))) :
    s ^ 2 / 6 ≤ u s ∧ u s ≤ s ^ 2 / 2 := by
  have hS := hu.1; have hω := hu.2.1; have hβ := hu.2.2.1
  let sStar := precupSStar ω β S
  have hsStar := precupSStar_pos hω hβ hS
  let w : C(Icc (0 : ℝ) sStar, ℝ) := restrSStar hu
  have hfp : precupOp ω β sStar hsStar w = w := restrSStar_isFixedPt hu
  have hle_up : w ≤ precupUpper sStar := fun r ↦ by
    change w r ≤ r.1 ^ 2 / 2
    rw [← hfp]
    change precupFun ω β sStar hsStar w r.1 ≤ r.1 ^ 2 / 2
    have hmono : precupFun ω β sStar hsStar w r.1 ≤ ∫ t in (0 : ℝ)..r.1, (r.1 - t) := by
      refine intervalIntegral.integral_mono_on r.2.1
        ((continuous_precupIntegrand ω β sStar hsStar w r.1).intervalIntegrable 0 r.1)
        ((by fun_prop : Continuous fun t ↦ r.1 - t).intervalIntegrable 0 r.1) fun t ht ↦ ?_
      have hf_le : 1 - Real.sqrt (2 * max (extIcc hsStar w t) 0) ≤ 1 := by
        linarith [Real.sqrt_nonneg (2 * max (extIcc hsStar w t) 0)]
      exact ((mul_le_mul_of_nonneg_left hf_le (washburnKernel_nonneg' hω hβ
        (sub_nonneg.mpr ht.2))).trans_eq (mul_one _)).trans
        (washburnKernel_le_self hω hβ (sub_nonneg.mpr ht.2))
    exact hmono.trans_eq (integral_sub_left_id r.1)
  have hge_lo : precupLower sStar ≤ w :=
    (precupLower_le_precupOp_upper hω hβ hS).trans
      (((precupOp_antitone hω hβ hsStar) hle_up).trans_eq hfp)
  exact ⟨hge_lo ⟨s, hs⟩, hle_up ⟨s, hs⟩⟩

private lemma eqOn_Icc_zero_precupSStar {ω β S : ℝ} {u v : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) (hv : IsTransformedWashburnSolOn ω β 0 S v) :
    EqOn u v (Icc 0 (precupSStar ω β S)) := by
  have hS := hu.1; have hω := hu.2.1; have hβ := hu.2.2.1
  let sStar := precupSStar ω β S
  have hsStar := precupSStar_pos hω hβ hS
  have hχ : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < (1 / Real.sqrt c) ∧ (1 / Real.sqrt c) < 1 / c ∧
      ∀ w ∈ Set.Icc (precupLower sStar) (precupUpper sStar),
        precupOp ω β sStar hsStar (c • w) ≤
          (1 / Real.sqrt c) • precupOp ω β sStar hsStar w := fun c hc ↦ by
    have hc0 : 0 < c := hc.1
    refine ⟨by positivity, ?_, fun _ hw ↦ precupOp_subhomogeneous hω hβ hS hc hw⟩
    rw [one_div_lt_one_div (Real.sqrt_pos.mpr hc0) hc0]
    have hsqc : Real.sqrt c < 1 := by simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hc0.le hc.2
    nlinarith [Real.sqrt_pos.mpr hc0, Real.mul_self_sqrt hc0.le]
  have huniq : ∃! w ∈ Set.Icc (precupLower sStar) (precupUpper sStar),
      precupOp ω β sStar hsStar w = w :=
    existsUnique_fixedPoint_antitoneOn_Icc_of_le (ContinuousMap.isNormalCone isNormalCone_real)
      (fun _ ↦ by dsimp [precupLower]; positivity)
      (fun s ↦ by dsimp [precupLower, precupUpper]; linarith [sq_nonneg s.1])
      ⟨1 / 3, by norm_num, fun s ↦ by change (1 / 3 : ℝ) * (s.1 ^ 2 / 2) ≤ s.1 ^ 2 / 6; linarith⟩
      ((precupOp_antitone hω hβ hsStar).antitoneOn _)
      (continuous_precupOp hω hβ hsStar).continuousOn
      (precupLower_le_precupOp_upper hω hβ hS) (precupOp_lower_le_upper hω hβ hS)
      (fun A hA _ ↦ precupOp_compact_on_Icc hω hβ hS A hA) hχ
  have hwu_mem : restrSStar hu ∈ Set.Icc (precupLower sStar) (precupUpper sStar) :=
    ⟨fun s ↦ (isTransformedWashburnSolOn_zero_quad_bounds hu s.2).1,
     fun s ↦ (isTransformedWashburnSolOn_zero_quad_bounds hu s.2).2⟩
  have hwv_mem : restrSStar hv ∈ Set.Icc (precupLower sStar) (precupUpper sStar) :=
    ⟨fun s ↦ (isTransformedWashburnSolOn_zero_quad_bounds hv s.2).1,
     fun s ↦ (isTransformedWashburnSolOn_zero_quad_bounds hv s.2).2⟩
  obtain ⟨wStar, _, hwStar_uniq⟩ := huniq
  have heq_w : restrSStar hu = restrSStar hv :=
    (hwStar_uniq (restrSStar hu) ⟨hwu_mem, restrSStar_isFixedPt hu⟩).trans
      (hwStar_uniq (restrSStar hv) ⟨hwv_mem, restrSStar_isFixedPt hv⟩).symm
  exact fun s hs ↦ congrArg (fun f : C(Icc (0 : ℝ) sStar, ℝ) ↦ f ⟨s, hs⟩) heq_w

end AlphaZeroPrecup

/-! ### 3. Shifted Volterra Identity and Global-Interval Uniqueness -/

section ShiftedVolterraAndUniqueness

private lemma hasDerivWithinAt_exp_mul' (c : ℝ) (T : Set ℝ) (s : ℝ) :
    HasDerivWithinAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) T s := by
  have h : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).exp
  exact h.hasDerivWithinAt

private lemma hasDerivWithinAt_primitive_Icc_shift {a S : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a S)) {s : ℝ} (hs : s ∈ Icc a S) :
    HasDerivWithinAt (fun r ↦ ∫ t in a..r, f t) (f s) (Icc a S) s := by
  have hfact : Fact (s ∈ Icc a S) := ⟨hs⟩
  have hsub : uIcc a s ⊆ Icc a S := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  exact intervalIntegral.integral_hasDerivWithinAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)

private lemma eq_const_zero_of_hasDerivWithinAt_zero_Icc_shift {a S : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc a S)) (hφa : φ a = 0)
    (hderiv : ∀ s ∈ Icc a S, HasDerivWithinAt φ 0 (Icc a S) s) :
    ∀ s ∈ Icc a S, φ s = 0 := by
  have hmono : MonotoneOn φ (Icc a S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a S) hcont
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn φ (Icc a S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a S) hcont
      (fun s hs ↦ (hderiv s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
  intro s hs
  have ha_mem : a ∈ Icc a S := ⟨le_rfl, hs.1.trans hs.2⟩
  exact le_antisymm ((hanti ha_mem hs hs.1).trans_eq hφa)
    (hφa.symm.trans_le (hmono ha_mem hs hs.1))

private lemma hasDerivWithinAt_volterraKernel_integral_shift {ω β a S : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a S))
    {s : ℝ} (hs : s ∈ Icc a S) :
    HasDerivWithinAt (fun r ↦ ∫ t in a..r, washburnKernel ω β (r - t) * f t)
      (Real.exp (-(β / Real.sqrt ω) * s) *
        ∫ t in a..s, Real.exp ((β / Real.sqrt ω) * t) * f t) (Icc a S) s := by
  set γ : ℝ := β / Real.sqrt ω
  let F₁ : ℝ → ℝ := fun r ↦ ∫ t in a..r, f t
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp (γ * t) * f t
  let F₂ : ℝ → ℝ := fun r ↦ ∫ t in a..r, g₂ t
  have hg₂_cont : ContinuousOn g₂ (Icc a S) := (Continuous.continuousOn (by fun_prop)).mul hf
  have hdexp : HasDerivWithinAt (fun r ↦ (Real.sqrt ω / β) * Real.exp (-γ * r))
      (-Real.exp (-γ * s)) (Icc a S) s := by
    refine ((hasDerivWithinAt_exp_mul' (-γ) (Icc a S) s).const_mul (Real.sqrt ω / β)).congr_deriv ?_
    dsimp [γ]; have hω_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'; field_simp
  have hsub := ((hasDerivWithinAt_primitive_Icc_shift hf hs).const_mul (Real.sqrt ω / β)).sub
    (hdexp.mul (hasDerivWithinAt_primitive_Icc_shift hg₂_cont hs))
  have hcongr : EqOn (fun r ↦ ∫ t in a..r, washburnKernel ω β (r - t) * f t)
      (fun r ↦ (Real.sqrt ω / β) * F₁ r - (Real.sqrt ω / β) * Real.exp (-γ * r) * F₂ r)
      (Icc a S) := fun r hr ↦ by
    have hr_sub : uIcc a r ⊆ Icc a S := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have heq_int : (fun t ↦ washburnKernel ω β (r - t) * f t) =
        fun t ↦ (Real.sqrt ω / β) * f t - (Real.sqrt ω / β) * Real.exp (-γ * r) * g₂ t := by
      ext t; rw [washburnKernel_def, show -(β / Real.sqrt ω) * (r - t) = -γ * r + γ * t by
        dsimp [γ]; ring, Real.exp_add]; dsimp [g₂]; ring
    dsimp only [F₁, F₂]
    rw [intervalIntegral.integral_congr fun t _ ↦ congrFun heq_int t,
      intervalIntegral.integral_sub ((hf.mono hr_sub).const_mul _).intervalIntegrable
        ((hg₂_cont.mono hr_sub).const_mul _).intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine (hsub.congr hcongr (hcongr hs)).congr_deriv ?_
  have hcancel : Real.exp (-γ * s) * g₂ s = f s := by
    dsimp [g₂]
    rw [← mul_assoc, ← Real.exp_add, show -γ * s + γ * s = 0 by ring, Real.exp_zero, one_mul]
  calc (Real.sqrt ω / β) * f s -
        (-Real.exp (-γ * s) * F₂ s + (Real.sqrt ω / β) * Real.exp (-γ * s) * g₂ s)
      = (Real.sqrt ω / β) * f s - (-Real.exp (-γ * s) * F₂ s + (Real.sqrt ω / β) * f s) := by
          rw [mul_assoc, hcancel]
    _ = Real.exp (-γ * s) * F₂ s := by ring

/-- Exact shifted Volterra identity on `[a, S]` with the negative exponential factor
`-β (s - a) / √ω` inside `washburnKernel ω β (s - a)`. -/
theorem eq_shiftedVolterra_of_isTransformedWashburnSolOn {ω β α S a : ℝ} {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β α S u) (ha : a ∈ Icc 0 S)
    {s : ℝ} (hs : s ∈ Icc a S) :
    u s = u a + washburnKernel ω β (s - a) * derivWithin u (Icc 0 S) a +
      ∫ t in a..s, washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * u t)) := by
  have hω := hu.2.1; have hβ := hu.2.2.1; set γ : ℝ := β / Real.sqrt ω
  let f : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (2 * u t)
  have hsub : Icc a S ⊆ Icc 0 S := Icc_subset_Icc_left ha.1
  have hf_cont : ContinuousOn f (Icc a S) :=
    continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (hu.2.2.2.2.2.1.continuousOn.mono hsub)))
  let g : ℝ → ℝ := fun t ↦ Real.exp (γ * t) * f t
  have hg_cont : ContinuousOn g (Icc a S) := (Continuous.continuousOn (by fun_prop)).mul hf_cont
  let v₀ := derivWithin u (Icc 0 S) a
  let φ : ℝ → ℝ := fun r ↦
    Real.exp (γ * r) * derivWithin u (Icc 0 S) r - Real.exp (γ * a) * v₀ - ∫ t in a..r, g t
  have hφ_deriv : ∀ r ∈ Icc a S, HasDerivWithinAt φ 0 (Icc a S) r := fun r hr ↦ by
    have hv_der : HasDerivWithinAt (derivWithin u (Icc 0 S))
        (f r - γ * derivWithin u (Icc 0 S) r) (Icc a S) r := by
      have hode := hu.2.2.2.2.2.2.2.2 r (hsub hr)
      refine ((hu.hasDerivWithinAt_second (hsub hr)).mono hsub).congr_deriv ?_
      dsimp [f, γ]; linarith
    refine ((((hasDerivWithinAt_exp_mul' γ (Icc a S) r).mul hv_der).sub_const
      (Real.exp (γ * a) * v₀)).sub (hasDerivWithinAt_primitive_Icc_shift hg_cont hr)).congr_deriv ?_
    dsimp [g, γ]; ring
  have hφ_zero := eq_const_zero_of_hasDerivWithinAt_zero_Icc_shift
    (fun r hr ↦ (hφ_deriv r hr).continuousWithinAt) (by simp [φ, v₀]) hφ_deriv
  have hv_eq : ∀ r ∈ Icc a S,
      derivWithin u (Icc 0 S) r =
        Real.exp (-γ * (r - a)) * v₀ + Real.exp (-γ * r) * ∫ t in a..r, g t := fun r hr ↦ by
    have h2 : Real.exp (γ * r) * derivWithin u (Icc 0 S) r =
        Real.exp (γ * a) * v₀ + ∫ t in a..r, g t := by linarith [sub_eq_zero.mp (hφ_zero r hr)]
    calc derivWithin u (Icc 0 S) r
        = Real.exp (-γ * r) * (Real.exp (γ * r) * derivWithin u (Icc 0 S) r) := by
            rw [← mul_assoc, ← Real.exp_add, show -γ * r + γ * r = 0 by ring,
              Real.exp_zero, one_mul]
      _ = Real.exp (-γ * (r - a)) * v₀ + Real.exp (-γ * r) * ∫ t in a..r, g t := by
            rw [h2, mul_add, ← mul_assoc, ← Real.exp_add,
              show -γ * r + γ * a = -γ * (r - a) by ring]
  let ψ : ℝ → ℝ := fun r ↦
    u r - (u a + washburnKernel ω β (r - a) * v₀ + ∫ t in a..r, washburnKernel ω β (r - t) * f t)
  have hψ_deriv : ∀ r ∈ Icc a S, HasDerivWithinAt ψ 0 (Icc a S) r := fun r hr ↦ by
    have hker_deriv : HasDerivWithinAt (fun t ↦ washburnKernel ω β (t - a) * v₀)
        (Real.exp (-γ * (r - a)) * v₀) (Icc a S) r := by
      have hω_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
      have hfun : (fun t ↦ washburnKernel ω β (t - a) * v₀) =
          fun t ↦ (Real.sqrt ω / β) * (1 - Real.exp (-γ * (t - a))) * v₀ := by
        ext t; rw [washburnKernel_def]
      rw [hfun]
      have hexp : HasDerivAt (fun t ↦ Real.exp (-γ * (t - a)))
          (Real.exp (-γ * (r - a)) * (-γ)) r := by
        simpa [mul_one] using (((hasDerivAt_id r).sub_const a).const_mul (-γ)).exp
      refine ((((hasDerivAt_const r (1 : ℝ)).sub hexp).const_mul
        (Real.sqrt ω / β)).mul_const v₀).hasDerivWithinAt.congr_deriv ?_
      dsimp [γ]; field_simp; ring
    refine (((hu.hasDerivWithinAt_first (hsub hr)).mono hsub).sub ((hker_deriv.const_add (u a)).add
      (hasDerivWithinAt_volterraKernel_integral_shift hω hβ hf_cont hr))).congr_deriv ?_
    rw [hv_eq r hr]; dsimp [g, γ]; ring
  exact sub_eq_zero.mp (eq_const_zero_of_hasDerivWithinAt_zero_Icc_shift
    (fun r hr ↦ (hψ_deriv r hr).continuousWithinAt) (by simp [ψ]) hψ_deriv s hs)

/-- Global-interval uniqueness on `[0, S]` for the transformed Washburn IVP at `α = 0`. -/
theorem eqOn_of_isTransformedWashburnSolOn_zero {ω β S : ℝ} {u v : ℝ → ℝ}
    (hu : IsTransformedWashburnSolOn ω β 0 S u) (hv : IsTransformedWashburnSolOn ω β 0 S v) :
    EqOn u v (Icc 0 S) := by
  have hS := hu.1; have hω := hu.2.1; have hβ := hu.2.2.1
  let sStar := precupSStar ω β S
  have hsStar := precupSStar_pos hω hβ hS
  have heq1 := eqOn_Icc_zero_precupSStar hu hv
  rcases eq_or_lt_of_le (precupSStar_le_S ω β S) with h_eq | h_lt
  · simpa [h_eq] using heq1
  · have hsStar_S : sStar ∈ Icc 0 S := ⟨hsStar.le, h_lt.le⟩
    have hsub : Icc 0 sStar ⊆ Icc 0 S := Icc_subset_Icc_right h_lt.le
    have hd_u : HasDerivWithinAt u (derivWithin u (Icc 0 S) sStar) (Icc 0 sStar) sStar :=
      (hu.hasDerivWithinAt_first hsStar_S).mono hsub
    have hd_v : HasDerivWithinAt v (derivWithin v (Icc 0 S) sStar) (Icc 0 sStar) sStar :=
      (hv.hasDerivWithinAt_first hsStar_S).mono hsub
    have hd_u_congr : HasDerivWithinAt v (derivWithin u (Icc 0 S) sStar) (Icc 0 sStar) sStar :=
      hd_u.congr (fun _ ht ↦ (heq1 ht).symm) (heq1 ⟨hsStar.le, le_rfl⟩).symm
    have hux : UniqueDiffWithinAt ℝ (Icc 0 sStar) sStar :=
      uniqueDiffOn_Icc hsStar sStar ⟨hsStar.le, le_rfl⟩
    have hder_eq : derivWithin u (Icc 0 S) sStar = derivWithin v (Icc 0 S) sStar :=
      (hd_u_congr.derivWithin hux).symm.trans (hd_v.derivWithin hux)
    have hne : (Icc sStar S).Nonempty := ⟨sStar, le_rfl, h_lt.le⟩
    obtain ⟨s₁, hs₁, hs₁_min⟩ := isCompact_Icc.exists_isMinOn hne
      (hu.2.2.2.2.2.1.continuousOn.mono (Icc_subset_Icc_left hsStar.le))
    obtain ⟨s₂, hs₂, hs₂_min⟩ := isCompact_Icc.exists_isMinOn hne
      (hv.2.2.2.2.2.1.continuousOn.mono (Icc_subset_Icc_left hsStar.le))
    have heq2 : EqOn u v (Icc sStar S) :=
      eqOn_Icc_of_sol_eq_at hu hv hsStar.le h_lt.le (heq1 ⟨hsStar.le, le_rfl⟩) hder_eq
        ⟨min (u s₁) (v s₂),
          lt_min
            (pos_of_mem_Ioc_of_isTransformedWashburnSolOn hu (by norm_num)
              ⟨hsStar.trans_le hs₁.1, hs₁.2⟩)
            (pos_of_mem_Ioc_of_isTransformedWashburnSolOn hv (by norm_num)
              ⟨hsStar.trans_le hs₂.1, hs₂.2⟩),
          fun s hs ↦ ⟨(min_le_left _ _).trans (hs₁_min hs), (min_le_right _ _).trans (hs₂_min hs)⟩⟩
    intro s hs
    rcases le_total s sStar with hle | hge
    · exact heq1 ⟨hs.1, hle⟩
    · exact heq2 ⟨hge, hs.2⟩

/-- Uniqueness on `[0, S]` for the transformed Washburn IVP for all `α ∈ [0, 3 / 2]`. -/
theorem eqOn_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u v : ℝ → ℝ}
    (hα1 : α ≤ 3 / 2)
    (hu : IsTransformedWashburnSolOn ω β α S u) (hv : IsTransformedWashburnSolOn ω β α S v) :
    EqOn u v (Icc 0 S) := by
  rcases hu.2.2.2.1.eq_or_lt with rfl | hα0
  · exact eqOn_of_isTransformedWashburnSolOn_zero hu hv
  · exact eqOn_of_isTransformedWashburnSolOn_pos hα0 hα1 hu hv

/-- Existence and uniqueness on `[0, S]` for the transformed Washburn IVP when `S > 0`, `ω > 0`,
`β > 0`, and `α ∈ [0, 3 / 2]`. -/
theorem existsUniqueOn_isTransformedWashburnSolOn {ω β α S : ℝ}
    (hS : 0 < S) (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    ∃ u : ℝ → ℝ, IsTransformedWashburnSolOn ω β α S u ∧
      ∀ v : ℝ → ℝ, IsTransformedWashburnSolOn ω β α S v → EqOn v u (Icc 0 S) := by
  obtain ⟨u, hu⟩ := exists_isTransformedWashburnSolOn hS hω hβ hα0 hα1
  exact ⟨u, hu, fun _ hv ↦ eqOn_of_isTransformedWashburnSolOn hα1 hv hu⟩

end ShiftedVolterraAndUniqueness

/-! ### 4. Global `[0, ∞)` Well-Posedness and Hadamard Continuous Dependence -/

section GlobalAndHadamard

/-- Canonical global solution on `[0, ∞)` to the transformed Washburn IVP (`α ∈ [0, 3 / 2]`). -/
noncomputable def transformedWashburnSol (ω β α : ℝ) (s : ℝ) : ℝ :=
  if h : 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 3 / 2 then
    (exists_isTransformedWashburnSolOn (show 0 < max s 0 + 1 by positivity)
      h.1 h.2.1 h.2.2.1 h.2.2.2).choose s
  else 0

/-- Defining formula for `CapillaryRiseWithSlip.transformedWashburnSol`. -/
theorem transformedWashburnSol_def (ω β α s : ℝ) :
    transformedWashburnSol ω β α s =
      if h : 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 3 / 2 then
        (exists_isTransformedWashburnSolOn (show 0 < max s 0 + 1 by positivity)
          h.1 h.2.1 h.2.2.1 h.2.2.2).choose s
      else 0 := rfl

/-- On `[0, S]`, every solution of `IsTransformedWashburnSolOn ω β α S u` agrees with
`transformedWashburnSol ω β α` whenever `α ≤ 3 / 2`. -/
theorem eqOn_transformedWashburnSol_of_isTransformedWashburnSolOn {ω β α S : ℝ} {u : ℝ → ℝ}
    (hα1 : α ≤ 3 / 2) (hu : IsTransformedWashburnSolOn ω β α S u) :
    EqOn (transformedWashburnSol ω β α) u (Icc 0 S) := fun s hs ↦ by
  have hω := hu.2.1; have hβ := hu.2.2.1; have hα0 := hu.2.2.2.1; have hS := hu.1
  have hpar : 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 3 / 2 := ⟨hω, hβ, hα0, hα1⟩
  rw [transformedWashburnSol_def]; split_ifs
  let S' : ℝ := max s 0 + 1
  have hS' : 0 < S' := by positivity
  let v := (exists_isTransformedWashburnSolOn hS' hω hβ hα0 hα1).choose
  have hv := (exists_isTransformedWashburnSolOn hS' hω hβ hα0 hα1).choose_spec
  let M : ℝ := min S S'
  have hM : 0 < M := lt_min hS hS'
  exact eqOn_of_isTransformedWashburnSolOn hα1 (hv.mono hM (min_le_right _ _))
    (hu.mono hM (min_le_left _ _)) ⟨hs.1, le_min hs.2 (by dsimp [S']; linarith [le_max_left s 0])⟩

private lemma isTransformedWashburnSolOn_congr {ω β α S : ℝ} {u v : ℝ → ℝ}
    (heq : EqOn u v (Icc 0 S)) (hu : IsTransformedWashburnSolOn ω β α S u) :
    IsTransformedWashburnSolOn ω β α S v := by
  rcases hu with ⟨hS, hω, hβ, hα, hnn, hc2, hu0, hu'0, hode⟩
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hd1 : EqOn (derivWithin u (Icc 0 S)) (derivWithin v (Icc 0 S)) (Icc 0 S) :=
    fun s hs ↦ derivWithin_congr heq (heq hs)
  have hd2 : EqOn (derivWithin (derivWithin u (Icc 0 S)) (Icc 0 S))
      (derivWithin (derivWithin v (Icc 0 S)) (Icc 0 S)) (Icc 0 S) :=
    fun s hs ↦ derivWithin_congr hd1 (hd1 hs)
  refine ⟨hS, hω, hβ, hα, fun s hs ↦ (heq hs) ▸ hnn s hs, hc2.congr fun s hs ↦ (heq hs).symm,
    (heq h0).symm.trans hu0, (hd1 h0) ▸ hu'0, fun s hs ↦ ?_⟩
  rw [← hd2 hs, ← hd1 hs, ← heq hs]; exact hode s hs

/-- For `S > 0`, `ω > 0`, `β > 0`, `α ∈ [0, 3 / 2]`, `transformedWashburnSol ω β α` solves
`IsTransformedWashburnSolOn ω β α S`. -/
theorem transformedWashburnSol_isTransformedWashburnSolOn {ω β α S : ℝ}
    (hS : 0 < S) (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    IsTransformedWashburnSolOn ω β α S (transformedWashburnSol ω β α) := by
  obtain ⟨u, hu⟩ := exists_isTransformedWashburnSolOn hS hω hβ hα0 hα1
  exact isTransformedWashburnSolOn_congr
    (fun _ hs ↦ (eqOn_transformedWashburnSol_of_isTransformedWashburnSolOn hα1 hu hs).symm) hu

/-- Global `[0, ∞)` existence for `CapillaryRiseWithSlip.transformedWashburnSol` when
`ω > 0`, `β > 0`, and `α ∈ [0, 3 / 2]`. -/
theorem transformedWashburnSol_isTransformedWashburnSol {ω β α : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    IsTransformedWashburnSol ω β α (transformedWashburnSol ω β α) :=
  (isTransformedWashburnSol_iff_forall_on ω β α _).mpr fun _ hS ↦
    transformedWashburnSol_isTransformedWashburnSolOn hS hω hβ hα0 hα1

/-- Every global solution of `IsTransformedWashburnSol ω β α u` (`α ≤ 3 / 2`) agrees with
`transformedWashburnSol ω β α` on `[0, ∞)`. -/
theorem eqOn_transformedWashburnSol_of_isTransformedWashburnSol {ω β α : ℝ} {u : ℝ → ℝ}
    (hα1 : α ≤ 3 / 2) (hu : IsTransformedWashburnSol ω β α u) :
    EqOn u (transformedWashburnSol ω β α) (Ici 0) := fun s hs ↦
  (eqOn_transformedWashburnSol_of_isTransformedWashburnSolOn hα1
    (hu.toOn (S := s + 1) (by linarith [mem_Ici.mp hs])) ⟨hs, by linarith⟩).symm

/-- Global existence and uniqueness on `[0, ∞)` for the transformed Washburn IVP for
`α ∈ [0, 3 / 2]`. -/
theorem existsUnique_eqOn_isTransformedWashburnSol {ω β α : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    ∃ u : ℝ → ℝ, IsTransformedWashburnSol ω β α u ∧
      ∀ v : ℝ → ℝ, IsTransformedWashburnSol ω β α v → EqOn v u (Ici 0) :=
  ⟨transformedWashburnSol ω β α, transformedWashburnSol_isTransformedWashburnSol hω hβ hα0 hα1,
    fun _ hv ↦ eqOn_transformedWashburnSol_of_isTransformedWashburnSol hα1 hv⟩

/-- Strict positivity on `(0, ∞)` of `transformedWashburnSol ω β α` for `α ∈ [0, 3 / 2]`. -/
theorem transformedWashburnSol_pos_of_pos {ω β α s : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) (hs : 0 < s) :
    0 < transformedWashburnSol ω β α s :=
  pos_of_mem_Ioc_of_isTransformedWashburnSolOn
    (transformedWashburnSol_isTransformedWashburnSolOn (S := s + 1) (by linarith) hω hβ hα0 hα1)
    hα1 ⟨hs, by linarith⟩

/-- Strict positivity on `[0, ∞)` of `transformedWashburnSol ω β α` for `α ∈ (0, 3 / 2]`. -/
theorem transformedWashburnSol_pos_of_alpha_pos {ω β α s : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α ≤ 3 / 2) (hs : 0 ≤ s) :
    0 < transformedWashburnSol ω β α s :=
  pos_of_mem_Icc_of_isTransformedWashburnSolOn
    (transformedWashburnSol_isTransformedWashburnSolOn (S := s + 1) (by linarith) hω hβ hα0.le hα1)
    hα0 hα1 ⟨hs, by linarith⟩

/-- Strict upper bound `transformedWashburnSol ω β α s < 9 / 8` on `[0, ∞)` for `α ∈ [0, 3 / 2)`. -/
theorem transformedWashburnSol_lt_nine_eighths {ω β α s : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α < 3 / 2) (hs : 0 ≤ s) :
    transformedWashburnSol ω β α s < 9 / 8 :=
  lt_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn
    (transformedWashburnSol_isTransformedWashburnSolOn (S := s + 1) (by linarith) hω hβ hα0 hα1.le)
    hα1 ⟨hs, by linarith⟩

/-- Upper bound `transformedWashburnSol ω β α s ≤ 9 / 8` on `[0, ∞)` for `α ∈ [0, 3 / 2]`. -/
theorem transformedWashburnSol_le_nine_eighths {ω β α s : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) (hs : 0 ≤ s) :
    transformedWashburnSol ω β α s ≤ 9 / 8 :=
  le_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn
    (transformedWashburnSol_isTransformedWashburnSolOn (S := s + 1) (by linarith) hω hβ hα0 hα1)
    hα1 ⟨hs, by linarith⟩

/-- Canonical global solution on `[0, ∞)` to the dimensionless Washburn IVP (`α ∈ (0, 3 / 2]`),
defined by `H(T) = √(2 u(T / √ω))`. -/
noncomputable def dimensionlessWashburnSol (ω β α T : ℝ) : ℝ :=
  Real.sqrt (2 * transformedWashburnSol ω β α (T / Real.sqrt ω))

/-- Defining formula for `CapillaryRiseWithSlip.dimensionlessWashburnSol`. -/
theorem dimensionlessWashburnSol_def (ω β α T : ℝ) :
    dimensionlessWashburnSol ω β α T =
      Real.sqrt (2 * transformedWashburnSol ω β α (T / Real.sqrt ω)) := rfl

/-- For `ω > 0`, `β > 0`, and `α ∈ (0, 3 / 2]`, `dimensionlessWashburnSol ω β α` solves
`IsDimensionlessWashburnSol ω β α`. -/
theorem dimensionlessWashburnSol_isDimensionlessWashburnSol {ω β α : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : α ∈ Ioc 0 (3 / 2)) :
    IsDimensionlessWashburnSol ω β α (dimensionlessWashburnSol ω β α) :=
  isDimensionlessWashburnSol_of_isTransformedWashburnSol_of_alpha_pos
    (transformedWashburnSol_isTransformedWashburnSol hω hβ hα.1.le hα.2) hα

/-- For `α ∈ (0, 3 / 2]`, every solution of `IsDimensionlessWashburnSol ω β α H` agrees with
`dimensionlessWashburnSol ω β α` on `[0, ∞)`. -/
theorem eqOn_dimensionlessWashburnSol_of_isDimensionlessWashburnSol {ω β α : ℝ} {H : ℝ → ℝ}
    (hα : α ∈ Ioc 0 (3 / 2)) (hH : IsDimensionlessWashburnSol ω β α H) :
    EqOn H (dimensionlessWashburnSol ω β α) (Ici 0) := fun T hT ↦ by
  have heq := eqOn_transformedWashburnSol_of_isTransformedWashburnSol hα.2
    (isTransformedWashburnSol_of_isDimensionlessWashburnSol hH)
  rw [dimensionlessWashburnSol_def, ← heq (div_nonneg hT (Real.sqrt_pos.mpr hH.1).le)]
  exact (roundTrip_transformed_of_dimensionless hH.1 hH.2.2.2.1 hT).symm

/-- Global existence and uniqueness on `[0, ∞)` for the dimensionless Washburn IVP when
`ω > 0`, `β > 0`, and `α ∈ (0, 3 / 2]`. -/
theorem existsUnique_eqOn_isDimensionlessWashburnSol {ω β α : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : α ∈ Ioc 0 (3 / 2)) :
    ∃ H : ℝ → ℝ, IsDimensionlessWashburnSol ω β α H ∧
      ∀ H' : ℝ → ℝ, IsDimensionlessWashburnSol ω β α H' → EqOn H' H (Ici 0) :=
  ⟨dimensionlessWashburnSol ω β α, dimensionlessWashburnSol_isDimensionlessWashburnSol hω hβ hα,
    fun _ hH' ↦ eqOn_dimensionlessWashburnSol_of_isDimensionlessWashburnSol hα hH'⟩

/-- Global existence and uniqueness on `[0, ∞)` for the dimensional Washburn IVP when
`0 < h₀ ≤ (3 / 2) * jurinHeight ρ g R γ θ`. -/
theorem existsUnique_eqOn_isDimensionalWashburnSol {ρ μ β g R γ θ h₀ : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hβ : 0 < β) (hg : 0 < g) (hR : 0 < R) (hγ : 0 < γ)
    (hθ : 0 < Real.cos θ) (hh₀ : h₀ ∈ Ioc 0 ((3 / 2) * jurinHeight ρ g R γ θ)) :
    ∃ h : ℝ → ℝ, IsDimensionalWashburnSol ρ μ β g R γ θ h₀ h ∧
      ∀ h' : ℝ → ℝ, IsDimensionalWashburnSol ρ μ β g R γ θ h₀ h' → EqOn h' h (Ici 0) := by
  have hhₑ := jurinHeight_pos hρ hg hR hγ hθ
  have hω := dimOmega_pos hρ hμ hg hR hγ hθ
  have hτ := dimTau_pos hρ hμ hg hR hγ hθ
  have hα : h₀ / jurinHeight ρ g R γ θ ∈ Ioc 0 (3 / 2) :=
    ⟨div_pos hh₀.1 hhₑ, (div_le_iff₀ hhₑ).mpr hh₀.2⟩
  refine ⟨fun t ↦ jurinHeight ρ g R γ θ *
      dimensionlessWashburnSol (dimOmega ρ μ g R γ θ) β (h₀ / jurinHeight ρ g R γ θ)
        (t / dimTau ρ μ g R γ θ), ?_, fun h' hh' t ht ↦ ?_⟩
  · exact (isDimensionlessWashburnSol_iff_isDimensional hρ hμ hg hR hγ hθ _).mp
      (dimensionlessWashburnSol_isDimensionlessWashburnSol hω hβ hα)
  · have hH' := (isDimensionalWashburnSol_iff_isDimensionless hρ hμ hg hR hγ hθ h').mp hh'
    have heq := eqOn_dimensionlessWashburnSol_of_isDimensionlessWashburnSol hα hH'
      (div_nonneg ht hτ.le)
    dsimp only at heq ⊢
    rw [mul_div_cancel₀ _ hτ.ne'] at heq
    rw [← heq, mul_div_cancel₀ _ hhₑ.ne']

/-- Continuous solution map `α ↦ transformedWashburnSol ω β α ∈ C([0, S], ℝ)` for Hadamard
continuous dependence. -/
noncomputable def transformedWashburnSolMap (ω β S α : ℝ) : C(Icc (0 : ℝ) S, ℝ) :=
  if h : 0 < S ∧ 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 3 / 2 then
    ⟨fun s ↦ transformedWashburnSol ω β α s.1,
      (transformedWashburnSol_isTransformedWashburnSolOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2).2.2.2.2.2.1.continuousOn.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  else 0

/-- Defining formula for `CapillaryRiseWithSlip.transformedWashburnSolMap`. -/
theorem transformedWashburnSolMap_def (ω β S α : ℝ) :
    transformedWashburnSolMap ω β S α =
      if h : 0 < S ∧ 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 3 / 2 then
        ⟨fun s ↦ transformedWashburnSol ω β α s.1,
          (transformedWashburnSol_isTransformedWashburnSolOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
            h.2.2.2.2).2.2.2.2.2.1.continuousOn.comp_continuous continuous_subtype_val
              fun s ↦ s.2⟩
      else 0 := rfl

@[simp, grind =]
theorem transformedWashburnSolMap_apply {ω β S α : ℝ} (hS : 0 < S) (hω : 0 < ω) (hβ : 0 < β)
    (hα : α ∈ Icc (0 : ℝ) (3 / 2)) (s : Icc (0 : ℝ) S) :
    transformedWashburnSolMap ω β S α s = transformedWashburnSol ω β α s.1 := by
  have hpar : 0 < S ∧ 0 < ω ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 3 / 2 := ⟨hS, hω, hβ, hα.1, hα.2⟩
  rw [transformedWashburnSolMap_def]; split_ifs; rfl

/-- Hadamard continuous dependence on `[0, 3 / 2]`: for fixed `S > 0`, `ω > 0`, and `β > 0`, the
map `α ↦ u_α ∈ C([0, S], ℝ)` is continuous on `[0, 3 / 2]`. -/
theorem continuousOn_transformedWashburnSolMap {ω β S : ℝ}
    (hS : 0 < S) (hω : 0 < ω) (hβ : 0 < β) :
    ContinuousOn (transformedWashburnSolMap ω β S) (Icc (0 : ℝ) (3 / 2)) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro α α₀ hα_lim
  refine tendsto_of_subseq_tendsto fun φ hφ_top ↦ ?_
  let F : ℕ → C(Icc (0 : ℝ) S, ℝ) := fun n ↦ transformedWashburnSolMap ω β S (α (φ n)).1
  have hF_bd : ∀ n : ℕ, ∀ s : Icc (0 : ℝ) S, F n s ∈ Icc (0 : ℝ) (9 / 8) := fun n s ↦ by
    have hsol := transformedWashburnSol_isTransformedWashburnSolOn hS hω hβ
      (α (φ n)).2.1 (α (φ n)).2.2
    rw [show F n s = transformedWashburnSol ω β (α (φ n)).1 s.1 from
      transformedWashburnSolMap_apply hS hω hβ (α (φ n)).2 s]
    exact ⟨hsol.2.2.2.2.1 s.1 s.2,
      le_nine_eighths_of_mem_Icc_of_isTransformedWashburnSolOn hsol (α (φ n)).2.2 s.2⟩
  have hF_lip : ∀ n : ℕ, LipschitzWith S.toNNReal (fun s : Icc (0 : ℝ) S ↦ F n s) := fun n ↦ by
    have hsol := transformedWashburnSol_isTransformedWashburnSolOn hS hω hβ
      (α (φ n)).2.1 (α (φ n)).2.2
    have hlipOn : LipschitzOnWith S.toNNReal (transformedWashburnSol ω β (α (φ n)).1)
        (Icc 0 S) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 S)
        (fun s hs ↦ hsol.hasDerivWithinAt_first hs) fun s hs ↦ ?_
      change ‖derivWithin (transformedWashburnSol ω β (α (φ n)).1) (Icc 0 S) s‖₊ ≤ S.toNNReal
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal S hS.le]
      exact abs_derivWithin_le_of_isTransformedWashburnSolOn hsol (α (φ n)).2.2 hs
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Subtype.dist_eq, Real.coe_toNNReal S hS.le]
    simpa [F, transformedWashburnSolMap_apply hS hω hβ (α (φ n)).2, Real.coe_toNNReal S hS.le] using
      hlipOn.dist_le_mul x.1 x.2 y.1 y.2
  have hF_equi : Equicontinuous fun n ↦ ⇑(F n) :=
    Metric.equicontinuous_of_continuity_modulus (fun h ↦ S * h)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul S) _ fun x y n ↦ by
        simpa [Real.coe_toNNReal S hS.le] using (hF_lip n).dist_le_mul x y
  obtain ⟨g, -, ψ, hψ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi
      fun s ↦ ⟨Icc 0 (9 / 8), isCompact_Icc, fun n ↦ hF_bd n s⟩).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hunif : TendstoUniformly (fun n (s : Icc (0 : ℝ) S) ↦ F (ψ n) s) g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  let gExt : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 S hS.le s)
  have hgExt_cont : Continuous gExt := g.continuous.comp continuous_projIcc
  have hgExt_eq : ∀ s (hs : s ∈ Icc 0 S), gExt s = g ⟨s, hs⟩ := fun s hs ↦ by
    dsimp [gExt]; rw [Set.projIcc_of_mem hS.le hs]
  have hα_sub : Tendsto (fun n ↦ (α (φ (ψ n))).1) atTop (𝓝 α₀.1) :=
    ((continuous_subtype_val.continuousAt.tendsto.comp hα_lim).comp hφ_top).comp hψ.tendsto_atTop
  have hvol : ∀ s ∈ Icc 0 S, gExt s = washburnVolterra ω β α₀.1 gExt s := fun s hs ↦ by
    have hlhs : Tendsto (fun n ↦ transformedWashburnSol ω β (α (φ (ψ n))).1 s)
        atTop (𝓝 (gExt s)) := by
      rw [hgExt_eq s hs]
      have heq_f : (fun n ↦ transformedWashburnSol ω β (α (φ (ψ n))).1 s) =
          fun n ↦ F (ψ n) ⟨s, hs⟩ := by
        ext n; exact (transformedWashburnSolMap_apply hS hω hβ (α (φ (ψ n))).2 ⟨s, hs⟩).symm
      rw [heq_f]; exact hunif.tendsto_at ⟨s, hs⟩
    have hrhs : Tendsto (fun n ↦ washburnVolterra ω β (α (φ (ψ n))).1
          (transformedWashburnSol ω β (α (φ (ψ n))).1) s)
        atTop (𝓝 (washburnVolterra ω β α₀.1 gExt s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set K : ℝ := Real.sqrt ω / β
      have hK_pos : 0 < K := by positivity
      set η : ℝ := ε / (2 * (S * K + 1))
      have hη_pos : 0 < η := by positivity
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
        ((Metric.tendstoUniformly_iff.1 hunif) (η ^ 2 / 2) (by positivity))
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1
        (((continuous_pow 2).continuousAt.tendsto.div_const 2).comp hα_sub))
        (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      let fn : ℝ → ℝ := fun t ↦ washburnKernel ω β (s - t) *
        (1 - Real.sqrt (2 * max (transformedWashburnSol ω β (α (φ (ψ n))).1 t) 0))
      let f0 : ℝ → ℝ := fun t ↦ washburnKernel ω β (s - t) * (1 - Real.sqrt (2 * max (gExt t) 0))
      have hfn_cont : ContinuousOn fn (Icc 0 s) := by
        have hsol := transformedWashburnSol_isTransformedWashburnSolOn hS hω hβ
          (α (φ (ψ n))).2.1 (α (φ (ψ n))).2.2
        have huc := hsol.2.2.2.2.2.1.continuousOn.mono (Icc_subset_Icc_right hs.2)
        exact ((continuous_washburnKernel ω β).continuousOn.comp
          (continuousOn_const.sub continuousOn_id) (mapsTo_univ _ _)).mul
          (continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.mul (huc.sup continuousOn_const))))
      have hf0_cont : Continuous f0 := by fun_prop
      have hinit_diff : |(α (φ (ψ n))).1 ^ 2 / 2 - α₀.1 ^ 2 / 2| < ε / 2 := by
        simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
      have hbd : ∀ t ∈ uIoc 0 s, ‖fn t - f0 t‖ ≤ K * η := fun t ht ↦ by
        rw [uIoc_of_le hs.1] at ht
        have ht_mem : t ∈ Icc 0 S := ⟨ht.1.le, ht.2.trans hs.2⟩
        have hker0 := washburnKernel_nonneg' hω hβ (sub_nonneg.mpr ht.2)
        have hker_le : washburnKernel ω β (s - t) ≤ K := by
          rw [washburnKernel_def]
          nlinarith [hK_pos.le, (Real.exp_pos (-(β / Real.sqrt ω) * (s - t))).le]
        have hdiff_u :
            |transformedWashburnSol ω β (α (φ (ψ n))).1 t - gExt t| < η ^ 2 / 2 := by
          have hd := hN₁ n (le_trans (le_max_left _ _) hn) ⟨t, ht_mem⟩
          rw [Real.dist_eq, abs_sub_comm] at hd
          simpa [F, transformedWashburnSolMap_apply hS hω hβ (α (φ (ψ n))).2,
            hgExt_eq t ht_mem] using hd
        have hsqrt_le :
            |Real.sqrt (2 * max (transformedWashburnSol ω β (α (φ (ψ n))).1 t) 0) -
              Real.sqrt (2 * max (gExt t) 0)| ≤ η := by
          have h1 := abs_sqrt_sub_sqrt_le'
            (by positivity : 0 ≤ 2 * max (transformedWashburnSol ω β (α (φ (ψ n))).1 t) 0)
            (by positivity : 0 ≤ 2 * max (gExt t) 0)
          have hm : |2 * max (transformedWashburnSol ω β (α (φ (ψ n))).1 t) 0 -
              2 * max (gExt t) 0| ≤ η ^ 2 := by
            have hm' := abs_max_zero_sub_le'
              (transformedWashburnSol ω β (α (φ (ψ n))).1 t) (gExt t)
            calc |2 * max (transformedWashburnSol ω β (α (φ (ψ n))).1 t) 0 -
                    2 * max (gExt t) 0|
                = 2 * |max (transformedWashburnSol ω β (α (φ (ψ n))).1 t) 0 -
                    max (gExt t) 0| := by rw [← mul_sub, abs_mul, abs_of_pos two_pos]
              _ ≤ 2 * |transformedWashburnSol ω β (α (φ (ψ n))).1 t - gExt t| := by gcongr
              _ ≤ η ^ 2 := by linarith
          exact h1.trans ((Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq hη_pos.le))
        rw [Real.norm_eq_abs, show fn t - f0 t = washburnKernel ω β (s - t) *
            (Real.sqrt (2 * max (gExt t) 0) -
              Real.sqrt (2 * max (transformedWashburnSol ω β (α (φ (ψ n))).1 t) 0)) by
          dsimp [fn, f0]; ring, abs_mul, abs_of_nonneg hker0, abs_sub_comm]
        exact mul_le_mul hker_le hsqrt_le (abs_nonneg _) hK_pos.le
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hint_bd
      have hsub_eq :
          washburnVolterra ω β (α (φ (ψ n))).1 (transformedWashburnSol ω β (α (φ (ψ n))).1) s -
            washburnVolterra ω β α₀.1 gExt s =
          ((α (φ (ψ n))).1 ^ 2 / 2 - α₀.1 ^ 2 / 2) + ∫ t in (0 : ℝ)..s, (fn t - f0 t) := by
        rw [washburnVolterra_def, washburnVolterra_def]
        change ((α (φ (ψ n))).1 ^ 2 / 2 + ∫ t in (0 : ℝ)..s, fn t) -
            (α₀.1 ^ 2 / 2 + ∫ t in (0 : ℝ)..s, f0 t) = _
        rw [add_sub_add_comm, intervalIntegral.integral_sub
          (hfn_cont.intervalIntegrable_of_Icc hs.1) (hf0_cont.intervalIntegrable 0 s)]
      have hint_lt : |∫ t in (0 : ℝ)..s, (fn t - f0 t)| < ε / 2 := by
        refine hint_bd.trans_lt ?_
        have h1 : K * η * s ≤ K * η * S :=
          mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hK_pos.le hη_pos.le)
        have hden : 0 < S * K + 1 := by positivity
        have h2 : K * η * S < ε / 2 := by
          dsimp [η]
          calc K * (ε / (2 * (S * K + 1))) * S = (ε / 2) * (S * K / (S * K + 1)) := by
                field_simp
            _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith))
                (half_pos hε)
            _ = ε / 2 := mul_one _
        linarith
      rw [Real.dist_eq, hsub_eq]; exact (abs_add_le _ _).trans_lt (by linarith)
    have heq_seq : (fun n ↦ transformedWashburnSol ω β (α (φ (ψ n))).1 s) =
        fun n ↦ washburnVolterra ω β (α (φ (ψ n))).1
          (transformedWashburnSol ω β (α (φ (ψ n))).1) s := by
      ext n
      exact eq_washburnVolterra_of_isTransformedWashburnSolOn
        (transformedWashburnSol_isTransformedWashburnSolOn hS hω hβ
          (α (φ (ψ n))).2.1 (α (φ (ψ n))).2.2) s hs
    exact tendsto_nhds_unique hlhs (heq_seq ▸ hrhs)
  have hgSol : IsTransformedWashburnSolOn ω β α₀.1 S gExt :=
    (isTransformedWashburnSolOn_iff_isPosPartWashburnSolOn α₀.2.2 gExt).mpr
      (isPosPartWashburnSolOn_of_eq_washburnVolterra hS hω hβ α₀.2.1 hgExt_cont.continuousOn hvol)
  have hg_eq : g = transformedWashburnSolMap ω β S α₀.1 := by
    ext s; rw [← hgExt_eq s.1 s.2, transformedWashburnSolMap_apply hS hω hβ α₀.2 s]
    exact (eqOn_transformedWashburnSol_of_isTransformedWashburnSolOn α₀.2.2 hgSol s.2).symm
  exact ⟨ψ, by simpa [F, ← hg_eq, Function.comp_def] using hlim⟩

end GlobalAndHadamard

/-! ### 5. Section 4 Witnesses and `\eqref{eq::AA2}` Sign Counterexample -/

section WellPosednessWitnesses

/-- Concrete counterexample on `u := transformedWashburnSol 1 1 0` showing that using
`+β(s - s_*) / √ω` inside `1 - exp(β(s - s_*) / √ω)` in the shifted Volterra identity yields
a quantity strictly less than `u(s)` at `s = 1`, `s_* = 1 / 2` because `u'(1 / 2) > 0`, whereas
`eq_shiftedVolterra_of_isTransformedWashburnSolOn` with `washburnKernel 1 1 (1 - 1 / 2)` holds. -/
theorem aa2_printed_formula_ne_solution_witness :
    let u := transformedWashburnSol 1 1 0
    IsTransformedWashburnSolOn 1 1 0 1 u ∧
      0 < derivWithin u (Icc 0 1) (1 / 2) ∧
      u (1 / 2) + (Real.sqrt 1 / 1) * (1 - Real.exp (1 * (1 - 1 / 2) / Real.sqrt 1)) *
          derivWithin u (Icc 0 1) (1 / 2) +
        ∫ t in (1 / 2 : ℝ)..1, washburnKernel 1 1 (1 - t) * (1 - Real.sqrt (2 * u t)) < u 1 := by
  intro u
  have hu : IsTransformedWashburnSolOn 1 1 0 1 u :=
    transformedWashburnSol_isTransformedWashburnSolOn zero_lt_one zero_lt_one zero_lt_one
      le_rfl (by norm_num)
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hu'12_pos : 0 < derivWithin u (Icc 0 1) (1 / 2) := by
    rw [derivWithin_eq_of_isTransformedWashburnSolOn hu (1 / 2) h12]
    have hbot : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        (1 / 2 : ℝ) ≤ Real.exp ((1 / Real.sqrt 1) * t) * (1 - Real.sqrt (2 * u t)) := fun t ht ↦ by
      have hss : t ∈ Icc 0 (min (1 / 2) (min (Real.sqrt 1 / 1) 1)) :=
        ⟨ht.1, le_min ht.2
          (le_min (by rw [Real.sqrt_one, div_one]; linarith [ht.2]) (by linarith [ht.2]))⟩
      have hq := (isTransformedWashburnSolOn_zero_quad_bounds hu hss).2
      have hle : 2 * u t ≤ 1 / 4 := by nlinarith [ht.1, ht.2, hq]
      have hsqrt : Real.sqrt (2 * u t) ≤ 1 / 2 := (Real.sqrt_le_sqrt hle).trans_eq
        (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      have hexp1 : 1 ≤ Real.exp ((1 / Real.sqrt 1) * t) :=
        Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) ht.1)
      nlinarith
    have hcont : ContinuousOn
        (fun t ↦ Real.exp ((1 / Real.sqrt 1) * t) * (1 - Real.sqrt (2 * u t)))
        (Icc 0 (1 / 2)) :=
      (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.sub
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
          (hu.2.2.2.2.2.1.continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩))))
    have hint_ge :
        ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) ≤
          ∫ t in (0 : ℝ)..(1 / 2), Real.exp ((1 / Real.sqrt 1) * t) * (1 - Real.sqrt (2 * u t)) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (continuous_const.intervalIntegrable 0 (1 / 2))
        (hcont.intervalIntegrable_of_Icc (by norm_num)) hbot
    have hconst_int : ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) = 1 / 4 := by norm_num
    exact mul_pos (Real.exp_pos _) (by linarith)
  have htrue := eq_shiftedVolterra_of_isTransformedWashburnSolOn hu h12
    (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)
  have hker_pos : 0 < washburnKernel 1 1 (1 - 1 / 2) := by
    rw [washburnKernel_def, Real.sqrt_one, div_one, one_mul, sub_pos, Real.exp_lt_one_iff]; norm_num
  have hprint_neg : (Real.sqrt 1 / 1) * (1 - Real.exp (1 * (1 - 1 / 2) / Real.sqrt 1)) < 0 := by
    rw [Real.sqrt_one, div_one, div_one, one_mul, sub_neg, Real.one_lt_exp_iff]; norm_num
  refine ⟨hu, hu'12_pos, ?_⟩
  rw [htrue]; nlinarith

/-- Equilibrium uniqueness witness: `transformedWashburnSol ω β 1 ≡ 1 / 2` and
`dimensionlessWashburnSol ω β 1 ≡ 1` on `[0, ∞)` for any `ω > 0`, `β > 0`. -/
theorem transformedWashburnSol_equilibrium_eq {ω β s : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hs : 0 ≤ s) :
    transformedWashburnSol ω β 1 s = 1 / 2 ∧ dimensionlessWashburnSol ω β 1 s = 1 :=
  ⟨(eqOn_transformedWashburnSol_of_isTransformedWashburnSol (by norm_num)
      ((isTransformedWashburnSol_iff_forall_on ω β 1 _).mpr fun _ hS ↦
        equilibrium_isTransformedWashburnSolOn hS hω hβ) hs).symm,
   (eqOn_dimensionlessWashburnSol_of_isDimensionlessWashburnSol ⟨zero_lt_one, by norm_num⟩
      (isDimensionlessWashburnSol_const_one hω hβ) hs).symm⟩

/-- Global `α = 0` well-posedness witness at `(ω, β) = (1, 1)`: `transformedWashburnSol 1 1 0` is a
global solution on `[0, ∞)` satisfying `s² / 6 ≤ u s ≤ s² / 2` on `[0, 1 / 2]`, strict positivity
on `(0, ∞)`, and `u s < 9 / 8` everywhere on `[0, ∞)`. -/
theorem transformedWashburnSol_alpha_zero_witness :
    let u := transformedWashburnSol 1 1 0
    IsTransformedWashburnSol 1 1 0 u ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), s ^ 2 / 6 ≤ u s ∧ u s ≤ s ^ 2 / 2) ∧
      (∀ s ∈ Ioi (0 : ℝ), 0 < u s) ∧ (∀ s ∈ Ici (0 : ℝ), u s < 9 / 8) := by
  intro u
  have hloc := transformedWashburnSol_isTransformedWashburnSolOn zero_lt_one zero_lt_one zero_lt_one
    le_rfl (by norm_num)
  refine ⟨transformedWashburnSol_isTransformedWashburnSol zero_lt_one zero_lt_one le_rfl
      (by norm_num),
    fun s hs ↦ isTransformedWashburnSolOn_zero_quad_bounds hloc
      ⟨hs.1, le_min hs.2
        (le_min (by rw [Real.sqrt_one, div_one]; linarith [hs.2]) (by linarith [hs.2]))⟩,
    fun _ hs ↦ transformedWashburnSol_pos_of_pos zero_lt_one zero_lt_one le_rfl (by norm_num) hs,
    fun _ hs ↦ transformedWashburnSol_lt_nine_eighths zero_lt_one zero_lt_one le_rfl
      (by norm_num) hs⟩

/-- Non-constant dimensionless uniqueness witness at `(ω, β, α) = (1, 1 / 2, 1 / 4)`:
`dimensionlessWashburnSol 1 (1 / 2) (1 / 4)` is the unique global solution on `[0, ∞)`, starts at
`1 / 4`, is non-constant, and stays strictly positive on `[0, ∞)`. -/
theorem dimensionlessWashburnSol_witness :
    let H := dimensionlessWashburnSol 1 (1 / 2) (1 / 4)
    IsDimensionlessWashburnSol 1 (1 / 2) (1 / 4) H ∧
      H 0 = 1 / 4 ∧ (∃ T ∈ Ici (0 : ℝ), H T ≠ H 0) ∧
      (∀ T ∈ Ici (0 : ℝ), 0 < H T) ∧
      (∀ H', IsDimensionlessWashburnSol 1 (1 / 2) (1 / 4) H' → EqOn H' H (Ici 0)) := by
  intro H
  have hsol := dimensionlessWashburnSol_isDimensionlessWashburnSol (ω := 1) (β := 1 / 2)
    (α := 1 / 4) zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩
  have hH0 : H 0 = 1 / 4 := hsol.2.2.2.2.2.1
  have hnonconst : ∃ T ∈ Ici (0 : ℝ), H T ≠ H 0 := by
    by_contra hconst; push Not at hconst
    have heq : EqOn H (fun _ ↦ 1 / 4) (Ici 0) := fun T hT ↦ (hconst T hT).trans hH0
    have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
    have hode := hsol.2.2.2.2.2.2.2 0 h0
    have hd1 : EqOn (derivWithin H (Ici 0)) (fun _ ↦ 0) (Ici 0) := fun T hT ↦
      ((hasDerivWithinAt_const T (Ici 0) (1 / 4 : ℝ)).congr heq (heq hT)).derivWithin
        (uniqueDiffOn_Ici 0 T hT)
    have hd2 : derivWithin (fun S ↦ H S * derivWithin H (Ici 0) S) (Ici 0) 0 = 0 :=
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr
        (fun T hT ↦ by simp [hd1 hT]) (by simp [hd1 h0])).derivWithin (uniqueDiffOn_Ici 0 0 h0)
    dsimp [H] at hH0
    rw [hd2, hd1 h0, hH0] at hode; norm_num at hode
  refine ⟨hsol, hH0, hnonconst, fun T hT ↦ ?_, fun H' hH' ↦
    eqOn_dimensionlessWashburnSol_of_isDimensionlessWashburnSol ⟨by norm_num, by norm_num⟩ hH'⟩
  dsimp [H]; rw [dimensionlessWashburnSol_def]
  exact Real.sqrt_pos.mpr (mul_pos two_pos (transformedWashburnSol_pos_of_alpha_pos zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (div_nonneg hT (Real.sqrt_nonneg _))))

end WellPosednessWitnesses

end CapillaryRiseWithSlip
