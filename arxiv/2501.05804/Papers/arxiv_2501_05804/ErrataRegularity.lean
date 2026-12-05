module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Papers.arxiv_2501_05804.ShiftedHopfLax

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Regularity Counterexamples and Slope Errata (`Proposition 2.6` and Remark)

This module formalizes three analytic counterexamples and refutations establishing why the
corresponding arguments in Section 2.3 (`Proposition 2.6(1)`, `Proposition 2.6(3)`, and the
Regularity Remark, `main.tex` lines 304, 317–318, 389–390) of `arXiv:2501.05804v1` fail as
written, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) (the `C^∞`
spatial cusp counterexample is formalized separately in `ErrataCusp.lean`):

1. **Divergence of `E[E_t⁻¹]` (`Proposition 2.6(1)`, `main.tex` lines 304, 330)**: because
   `inverseStableDensity β r t → t ^ (-β) / Γ(1 - β) > 0` as `r → 0⁺`, `(E_t)⁻¹` is not
   integrable under `stableSubPathLaw (2 * β)`. Hence the stochastic right-hand side
   `√(quadraticLag (E_t⁻¹ • v))` has infinite expectation for every nonzero `v` (in particular on
   `euclideanCube 1 0 1`).
2. **Failure of the global `r`-uniform lower slope bound (`Proposition 2.6(3)`, `main.tex`
   lines 389–390)**: for `quadraticLag` and any nonzero `v`, neither `quadraticLag (r⁻¹ • v)` is
   bounded above as `r → 0⁺`, nor does `r ↦ r * quadraticLag (r⁻¹ • v)` satisfy a global lower
   Lipschitz bound `-c * (r₂ - r₁) ≤ r₂ * L(r₂⁻¹ • v) - r₁ * L(r₁⁻¹ • v)` on `(0, ∞)` (witnessed
   explicitly on `euclideanCube 1 0 1`).
3. **`β`-Hölder continuity does not imply bounded variation or `AC_loc` (`main.tex` lines
   317–318)**: for every `0 < β < 1`, the function `t ↦ t ^ p * sin (t ^ (-p))` with
   `p = β / (1 - β)` is `β`-Hölder on `[0, 1]` (and shifted to `[1, 2] ⊆ (0, ∞)`, extending
   globally to `(0, ∞)`), yet fails both `BoundedVariationOn` and
   `AbsolutelyContinuousOnInterval`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Divergence of `E[E_t⁻¹]` and `Proposition 2.6(1)` expectation bound -/

section InverseMomentDivergence

/-- For every `0 < β < 1` and `t > 0`, `(inverseStableSubordinator t)⁻¹` is not integrable with
respect to `stableSubPathLaw (2 * β)`, because `inverseStableDensity β · t` approaches the
strictly positive boundary trace `t ^ (-β) / Γ(1 - β)` at `0⁺`. -/
theorem not_integrable_inv_inverseStableSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    ¬ Integrable (fun ω : ℚ → ℝ ↦ (inverseStableSubordinator t ω)⁻¹)
      (stableSubPathLaw (2 * β)) := by
  intro hint
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  let L₀ : ℝ := t ^ (-β) / Real.Gamma (1 - β)
  have hL₀ : 0 < L₀ := div_pos (Real.rpow_pos_of_pos ht _) hG1β
  have htend := tendsto_inverseStableDensity_nhdsWithin_zero hβ0 hβ1 ht
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), L₀ / 2 ≤ inverseStableDensity β r t :=
    htend.eventually (Ici_mem_nhds (half_lt_self hL₀))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_le⟩ := hev
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hmeas_E : Measurable (inverseStableSubordinator t) :=
    measurable_inverseStableSubordinator t
  have hint_map : Integrable (fun r : ℝ ↦ r⁻¹)
      ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) :=
    (integrable_map_measure measurable_inv.aestronglyMeasurable hmeas_E.aemeasurable).mpr hint
  rw [map_inverseStableSubordinator hβ0 hβ1 ht,
    integrable_withDensity_iff_integrable_smul'
      (measurable_inverseStableDensity β t).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_map
  have heq : ((Ioi (0 : ℝ)).indicator fun r : ℝ ↦ r⁻¹ * inverseStableDensity β r t) =
      fun r : ℝ ↦ (ENNReal.ofReal (inverseStableDensity β r t)).toReal • r⁻¹ := by
    ext r
    by_cases hr : 0 < r
    · simp [hr, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hβ0 r t), smul_eq_mul,
        mul_comm]
    · simp [hr, inverseStableDensity_of_nonpos_left β (not_lt.mp hr) t]
  rw [← heq, integrable_indicator_iff measurableSet_Ioi] at hint_map
  have hint_oo : IntegrableOn (fun r : ℝ ↦ r⁻¹ * inverseStableDensity β r t)
      (Ioo 0 δ') volume :=
    hint_map.mono_set Ioo_subset_Ioi_self
  have hint_scaled : IntegrableOn (fun r : ℝ ↦ (L₀ / 2) * r⁻¹) (Ioo 0 δ') volume := by
    refine hint_oo.mono' (measurable_const.mul measurable_inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr_pos : 0 < r := hr.1
    have hr_lt : r < δ := lt_of_lt_of_le hr.2 (min_le_left _ _)
    have hr_dist : dist r 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt
    have hd_ge : L₀ / 2 ≤ inverseStableDensity β r t := hδ_le hr_dist hr_pos
    have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg (half_pos hL₀).le hinv_nn), mul_comm (L₀ / 2)]
    exact mul_le_mul_of_nonneg_left hd_ge hinv_nn
  have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo 0 δ') volume := by
    have hmul : IntegrableOn (fun r : ℝ ↦ (L₀ / 2)⁻¹ * ((L₀ / 2) * r⁻¹)) (Ioo 0 δ') volume :=
      hint_scaled.const_mul (L₀ / 2)⁻¹
    refine hmul.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (half_pos hL₀).ne', one_mul]
  have hint_ioc : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc 0 δ') volume :=
    hint_inv.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hint_ivl : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 δ' :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ'.le).mpr hint_ioc
  rw [intervalIntegrable_inv_iff] at hint_ivl
  rcases hint_ivl with h0 | hnot
  · exact hδ'.ne' h0.symm
  · exact hnot (Set.left_mem_uIcc)

/-- Consequently, for any nonzero vector `v : EuclideanSpace ℝ (Fin κ)`, the `quadraticLag`
expectation integrand `ω ↦ √(quadraticLag ((inverseStableSubordinator t ω)⁻¹ • v))` is not
integrable under `stableSubPathLaw (2 * β)`. -/
theorem not_integrable_sqrt_quadraticLag_scale_inverseStableSubordinator {κ : ℕ}
    {v : EuclideanSpace ℝ (Fin κ)} (hv : v ≠ 0) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    ¬ Integrable (fun ω : ℚ → ℝ ↦
        Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ • v)))
      (stableSubPathLaw (2 * β)) := by
  intro hint
  have heq : (fun ω : ℚ → ℝ ↦ Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ • v))) =
      fun ω : ℚ → ℝ ↦ (‖v‖ / Real.sqrt 2) * (inverseStableSubordinator t ω)⁻¹ := by
    ext ω
    have hr : 0 ≤ inverseStableSubordinator t ω := inverseStableSubordinator_nonneg t ω
    rw [sqrt_quadraticLag, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr)]
    ring
  rw [heq] at hint
  have hc : ‖v‖ / Real.sqrt 2 ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.mpr hv) (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hint_inv : Integrable (fun ω : ℚ → ℝ ↦ (inverseStableSubordinator t ω)⁻¹)
      (stableSubPathLaw (2 * β)) := by
    refine (hint.const_mul (‖v‖ / Real.sqrt 2)⁻¹).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact not_integrable_inv_inverseStableSubordinator hβ0 hβ1 ht hint_inv

/-- Concrete `euclideanCube 1 0 1` corollary for `Proposition 2.6(1)` (`quadraticLag`): for any
distinct points `x ≠ y` in `euclideanCube 1 0 1`, `0 < β < 1`, and `t > 0`, the stochastic
expectation integrand appearing in the `Proposition 2.6(1)` spatial modulus bound is not
integrable under `stableSubPathLaw (2 * β)`. -/
theorem not_integrable_prop2_6_one_quadraticLag_tentCube {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) {x y : euclideanCube 1 0 1} (hxy : x ≠ y) :
    ¬ Integrable (fun ω : ℚ → ℝ ↦
        (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 0 1 zero_le_one)
          (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1))) *
        max
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            ((x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))))))
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            ((y : EuclideanSpace ℝ (Fin 1)) - (x : EuclideanSpace ℝ (Fin 1)))))))
      (stableSubPathLaw (2 * β)) := by
  intro hint
  have hv : (x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1)) ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hxy (Subtype.ext h))
  have hK : intrinsicSectionBound (tentCube 1 0 1 zero_le_one)
      (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1)) = 1 := by
    simp
  have hmax : ∀ ω : ℚ → ℝ,
      max
        (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
          ((x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))))))
        (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
          ((y : EuclideanSpace ℝ (Fin 1)) - (x : EuclideanSpace ℝ (Fin 1)))))) =
      Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
        ((x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))))) := by
    intro ω
    have heq :
        Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
          ((y : EuclideanSpace ℝ (Fin 1)) - (x : EuclideanSpace ℝ (Fin 1))))) =
        Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
          ((x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))))) := by
      rw [sqrt_quadraticLag, sqrt_quadraticLag, norm_smul, norm_smul, norm_sub_rev]
    rw [heq, max_self]
  have heq_fn : (fun ω : ℚ → ℝ ↦ Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
      ((x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1)))))) =
      fun ω : ℚ → ℝ ↦ (Real.sqrt 2)⁻¹ *
        ((Real.sqrt 2 * intrinsicSectionBound (tentCube 1 0 1 zero_le_one)
          (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1))) *
        max
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            ((x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))))))
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            ((y : EuclideanSpace ℝ (Fin 1)) - (x : EuclideanSpace ℝ (Fin 1))))))) := by
    ext ω
    rw [hK, mul_one, hmax ω, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
  have hint_scaled :
      Integrable (fun ω : ℚ → ℝ ↦ (Real.sqrt 2)⁻¹ *
        ((Real.sqrt 2 * intrinsicSectionBound (tentCube 1 0 1 zero_le_one)
          (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1))) *
        max
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            ((x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))))))
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            ((y : EuclideanSpace ℝ (Fin 1)) - (x : EuclideanSpace ℝ (Fin 1))))))))
        (stableSubPathLaw (2 * β)) :=
    hint.const_mul (Real.sqrt 2)⁻¹
  rw [← heq_fn] at hint_scaled
  exact not_integrable_sqrt_quadraticLag_scale_inverseStableSubordinator hv hβ0 hβ1 ht hint_scaled

/-- Concrete endpoint instantiation of `not_integrable_prop2_6_one_quadraticLag_tentCube` at the
endpoints `1` and `0` of `euclideanCube 1 0 1`. -/
theorem not_integrable_prop2_6_one_quadraticLag_tentCube_endpoints {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) :
    ¬ Integrable (fun ω : ℚ → ℝ ↦
        (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 0 1 zero_le_one)
          (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1))) *
        max
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            (((⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
                fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩ : euclideanCube 1 0 1) :
                EuclideanSpace ℝ (Fin 1)) -
              ((⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)),
                fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩ : euclideanCube 1 0 1) :
                EuclideanSpace ℝ (Fin 1))))))
          (Real.sqrt (quadraticLag ((inverseStableSubordinator t ω)⁻¹ •
            (((⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)),
                fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩ : euclideanCube 1 0 1) :
                EuclideanSpace ℝ (Fin 1)) -
              ((⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
                fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩ : euclideanCube 1 0 1) :
                EuclideanSpace ℝ (Fin 1)))))))
      (stableSubPathLaw (2 * β)) := by
  have hxy :
      (⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩ :
        euclideanCube 1 0 1) ≠
      (⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)), fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩ :
        euclideanCube 1 0 1) := by
    intro h
    have h0 := congrArg (fun p : euclideanCube 1 0 1 ↦ p.1.ofLp 0) h
    norm_num at h0
  exact not_integrable_prop2_6_one_quadraticLag_tentCube hβ0 hβ1 ht hxy

end InverseMomentDivergence

/-! ### Part 2: Refutation of the global `r`-uniform lower slope bound (`Prop 2.6(3)`) -/

section Prop2_6ThreeSlopeErratum

/-- Refutation of the global `r`-uniform lower slope bound in the proof of `Proposition 2.6(3)`:
for every nonzero `v : EuclideanSpace ℝ (Fin κ)`:
(a) `quadraticLag (r⁻¹ • v)` is unbounded above as `r → 0⁺`, and
(b) `r ↦ r * quadraticLag (r⁻¹ • v)` admits no global lower Lipschitz constant `c : ℝ` on `(0, ∞)`
such that `-c * (r₂ - r₁) ≤ r₂ * quadraticLag (r₂⁻¹ • v) - r₁ * quadraticLag (r₁⁻¹ • v)` for all
`0 < r₁ ≤ r₂`. -/
theorem erratum_prop2_6_three_hc_bound_false {κ : ℕ} {v : EuclideanSpace ℝ (Fin κ)}
    (hv : v ≠ 0) :
    (¬ ∃ c : ℝ, ∀ {r : ℝ}, 0 < r → quadraticLag (r⁻¹ • v) ≤ c) ∧
      (¬ ∃ c : ℝ, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
        -c * (r₂ - r₁) ≤ r₂ * quadraticLag (r₂⁻¹ • v) - r₁ * quadraticLag (r₁⁻¹ • v)) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  constructor
  · rintro ⟨c, hc⟩
    let M : ℝ := max c 1
    have hM : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    let r : ℝ := ‖v‖ / (2 * Real.sqrt M)
    have hr : 0 < r := div_pos hv_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hM_pos))
    have hq_val : quadraticLag (r⁻¹ • v) = 2 * M := by
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      have hinv : r⁻¹ * ‖v‖ = 2 * Real.sqrt M := by
        dsimp only [r]
        field_simp [hv_pos.ne']
      rw [hinv, mul_pow, Real.sq_sqrt hM_pos.le]
      ring
    have hle := hc hr
    rw [hq_val] at hle
    linarith [le_max_left c 1]
  · rintro ⟨c, hc⟩
    let M : ℝ := max c 1
    have hM : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    let r₁ : ℝ := min 1 (‖v‖ / (4 * Real.sqrt M))
    let r₂ : ℝ := 2 * r₁
    have hr₁_pos : 0 < r₁ :=
      lt_min zero_lt_one (div_pos hv_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hM_pos)))
    have hr₂_pos : 0 < r₂ := mul_pos zero_lt_two hr₁_pos
    have hr₁₂ : r₁ ≤ r₂ := by linarith
    have hrew : ∀ {r : ℝ}, 0 < r → r * quadraticLag (r⁻¹ • v) = ‖v‖ ^ 2 / (2 * r) := by
      intro r hr
      rw [quadraticLag_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      field_simp [hr.ne']
    have hbound := hc hr₁_pos hr₁₂
    rw [hrew hr₂_pos, hrew hr₁_pos] at hbound
    have hdiff_eq : ‖v‖ ^ 2 / (2 * r₂) - ‖v‖ ^ 2 / (2 * r₁) = -(‖v‖ ^ 2 / (4 * r₁)) := by
      dsimp only [r₂]
      field_simp [hr₁_pos.ne']
      ring
    have hr₁_le : r₁ ≤ ‖v‖ / (4 * Real.sqrt M) := min_le_right _ _
    have hr₁_sq : r₁ ^ 2 ≤ ‖v‖ ^ 2 / (16 * M) := by
      have h1 := pow_le_pow_left₀ hr₁_pos.le hr₁_le 2
      have hsq : (‖v‖ / (4 * Real.sqrt M)) ^ 2 = ‖v‖ ^ 2 / (16 * M) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le]
        ring
      exact h1.trans_eq hsq
    have hcr₁_sq : c * r₁ ^ 2 ≤ ‖v‖ ^ 2 / 16 := by
      calc
        c * r₁ ^ 2 ≤ M * r₁ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left c 1) (sq_nonneg r₁)
        _ ≤ M * (‖v‖ ^ 2 / (16 * M)) := mul_le_mul_of_nonneg_left hr₁_sq hM_pos.le
        _ = ‖v‖ ^ 2 / 16 := by field_simp [hM_pos.ne']
    have hstrict : c * r₁ ^ 2 < ‖v‖ ^ 2 / 4 := by
      have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
      linarith
    have hstrict_div : c * r₁ < ‖v‖ ^ 2 / (4 * r₁) := by
      have hlt : c * r₁ * r₁ < ‖v‖ ^ 2 / 4 := by
        simpa [sq, mul_assoc] using hstrict
      have h1 : c * r₁ < (‖v‖ ^ 2 / 4) / r₁ := (lt_div_iff₀ hr₁_pos).mpr hlt
      refine h1.trans_eq ?_
      ring
    have hr₂_sub : r₂ - r₁ = r₁ := by dsimp only [r₂]; ring
    rw [hdiff_eq, hr₂_sub] at hbound
    linarith

/-- Concrete instantiation of `erratum_prop2_6_three_hc_bound_false` on `euclideanCube 1 0 1`
with `x = 1` and `z = 0`, where `f x - closestFiberPoint ... (f x) z ≠ 0`. -/
theorem erratum_prop2_6_three_hc_bound_false_tentCube :
    let hsec := isSectionOf_val_tentCube 1 0 1 zero_le_one
    let hπ := continuous_tentCube 1 0 1 zero_le_one
    let x : euclideanCube 1 0 1 :=
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
    let z : euclideanCube 1 0 1 :=
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)), fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    let v : EuclideanSpace ℝ (Fin 1) := (x : EuclideanSpace ℝ (Fin 1)) -
      closestFiberPoint hsec hπ (x : EuclideanSpace ℝ (Fin 1)) z
    (¬ ∃ c : ℝ, ∀ {r : ℝ}, 0 < r → quadraticLag (r⁻¹ • v) ≤ c) ∧
      (¬ ∃ c : ℝ, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
        -c * (r₂ - r₁) ≤ r₂ * quadraticLag (r₂⁻¹ • v) - r₁ * quadraticLag (r₁⁻¹ • v)) := by
  intro hsec hπ x z v
  have hnorm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_sub_closestFiberPoint, infDist_preimage_tentCube, EuclideanSpace.norm_eq]
    simp [x, z]
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  exact erratum_prop2_6_three_hc_bound_false hv

end Prop2_6ThreeSlopeErratum

/-! ### Part 3: `β`-Hölder continuity does not imply bounded variation or `AC_loc` -/

section HolderNotBVOrAC

/-- Standard oscillatory counterexample `ψ_p(t) = t ^ p * sin (t ^ (-p))` for `t > 0` and `0` for
`t ≤ 0`. For `0 < β < 1` and `p = β / (1 - β)`, `ψ_p` is `β`-Hölder on `[0, 1]` (and shifted to
`[1, 2] ⊆ (0, ∞)`), yet fails both `BoundedVariationOn` and `AbsolutelyContinuousOnInterval`. -/
noncomputable def oscillatingHolderFn (p t : ℝ) : ℝ :=
  if 0 < t then t ^ p * Real.sin (t ^ (-p)) else 0

/-- Unfolding identity for `oscillatingHolderFn`. -/
theorem oscillatingHolderFn_def (p t : ℝ) :
    oscillatingHolderFn p t = if 0 < t then t ^ p * Real.sin (t ^ (-p)) else 0 := by
  rw [oscillatingHolderFn]

/-- Positive-argument evaluation of `oscillatingHolderFn`. -/
@[simp]
theorem oscillatingHolderFn_apply_of_pos {p t : ℝ} (ht : 0 < t) :
    oscillatingHolderFn p t = t ^ p * Real.sin (t ^ (-p)) := by
  rw [oscillatingHolderFn_def, ite_eq_left ht]

/-- Nonpositive-argument evaluation of `oscillatingHolderFn`. -/
@[simp]
theorem oscillatingHolderFn_apply_of_nonpos {p t : ℝ} (ht : t ≤ 0) :
    oscillatingHolderFn p t = 0 := by
  rw [oscillatingHolderFn_def, ite_eq_right (not_lt.mpr ht)]

/-- Envelope bound `|oscillatingHolderFn p t| ≤ t ^ p` for `t ≥ 0`. -/
theorem abs_oscillatingHolderFn_le {p t : ℝ} (ht : 0 ≤ t) :
    |oscillatingHolderFn p t| ≤ t ^ p := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [oscillatingHolderFn_apply_of_nonpos le_rfl, abs_zero]
    exact Real.rpow_nonneg le_rfl _
  · rw [oscillatingHolderFn_apply_of_pos ht_pos, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) (Real.abs_sin_le_one _)

/-- Continuity of `oscillatingHolderFn p` on `ℝ` for every `p > 0`. -/
theorem continuous_oscillatingHolderFn {p : ℝ} (hp : 0 < p) :
    Continuous (oscillatingHolderFn p) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht0 | rfl | ht0
  · have hev : oscillatingHolderFn p =ᶠ[𝓝 t₀] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with t ht
      exact oscillatingHolderFn_apply_of_nonpos (mem_Iio.mp ht).le
    exact continuousAt_const.congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousAt
      simpa [Real.zero_rpow hp.ne'] using hcont.tendsto
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq, oscillatingHolderFn_apply_of_nonpos le_rfl, sub_zero]
    rcases le_or_gt t 0 with htle | htpos
    · rw [oscillatingHolderFn_apply_of_nonpos htle, abs_zero]
      exact hε
    · have h1 : dist (t ^ p) 0 < ε := hδ_lt ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg htpos.le _)] at h1
      exact (abs_oscillatingHolderFn_le htpos.le).trans_lt h1
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p * Real.sin (t ^ (-p))) t₀ := by
      have h1 : ContinuousAt (fun t : ℝ ↦ t ^ p) t₀ :=
        continuousAt_id.rpow_const (Or.inl ht0.ne')
      have h2 : ContinuousAt (fun t : ℝ ↦ Real.sin (t ^ (-p))) t₀ :=
        Real.continuous_sin.continuousAt.comp (continuousAt_id.rpow_const (Or.inl ht0.ne'))
      exact h1.mul h2
    have hev : (fun t : ℝ ↦ t ^ p * Real.sin (t ^ (-p))) =ᶠ[𝓝 t₀] oscillatingHolderFn p := by
      filter_upwards [Ioi_mem_nhds ht0] with t ht
      exact (oscillatingHolderFn_apply_of_pos (mem_Ioi.mp ht)).symm
    exact hcont.congr hev

private theorem hasDerivAt_oscillatingHolderFn {p u : ℝ} (hu : 0 < u) :
    HasDerivAt (oscillatingHolderFn p)
      (p * u ^ (p - 1) * Real.sin (u ^ (-p)) - p * u⁻¹ * Real.cos (u ^ (-p))) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (-p)) (-p * u ^ (-p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.sin (x ^ (-p)))
      (Real.cos (u ^ (-p)) * (-p * u ^ (-p - 1))) u :=
    h2.sin
  have hprod := h1.mul h3
  have hev : oscillatingHolderFn p =ᶠ[𝓝 u] (fun x : ℝ ↦ x ^ p * Real.sin (x ^ (-p))) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact oscillatingHolderFn_apply_of_pos (mem_Ioi.mp hx)
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow : u ^ p * u ^ (-p - 1) = u⁻¹ := by
    rw [← Real.rpow_add hu, show p + (-p - 1) = -1 by ring, Real.rpow_neg_one]
  calc
    p * u ^ (p - 1) * Real.sin (u ^ (-p)) +
        u ^ p * (Real.cos (u ^ (-p)) * (-p * u ^ (-p - 1))) =
        p * u ^ (p - 1) * Real.sin (u ^ (-p)) -
          p * (u ^ p * u ^ (-p - 1)) * Real.cos (u ^ (-p)) := by ring
    _ = p * u ^ (p - 1) * Real.sin (u ^ (-p)) - p * u⁻¹ * Real.cos (u ^ (-p)) := by rw [hpow]

/-- For every `0 < β < 1`, setting `p = β / (1 - β)`, `oscillatingHolderFn p` is `β`-Hölder
continuous (`HolderOnWith`) on `Icc 0 1`. -/
theorem holderOnWith_oscillatingHolderFn {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C ≥ 0, HolderOnWith (Real.toNNReal C) (Real.toNNReal β)
      (oscillatingHolderFn (β / (1 - β))) (Icc 0 1) := by
  let p : ℝ := β / (1 - β)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hp_pos : 0 < p := div_pos hβ0 h1β
  have hp_ge_β : β ≤ p := by
    have h1 : β * (1 - β) ≤ β := by nlinarith
    exact (le_div_iff₀ h1β).mpr h1
  let C₁ : ℝ := (2 : ℝ) ^ (1 + β)
  let C₂ : ℝ := (2 : ℝ) ^ ((p + 1) * (1 - β)) * (2 * p) ^ β
  let C : ℝ := max C₁ C₂
  have hC₁_ge : 1 ≤ C₁ := Real.one_le_rpow one_le_two (by linarith)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC_ge1 : 1 ≤ C := hC₁_ge.trans (le_max_left _ _)
  have hC_nn : 0 ≤ C := zero_le_one.trans hC_ge1
  refine ⟨C, hC_nn, holderOnWith_of_abs_sub_le hC_nn hβ0.le fun {s t} hs ht hst ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [oscillatingHolderFn_apply_of_nonpos le_rfl, sub_zero, sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [oscillatingHolderFn_apply_of_nonpos le_rfl, abs_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg le_rfl _)
    · have h1 : t ^ p ≤ t ^ β :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 hp_ge_β
      calc
        |oscillatingHolderFn p t| ≤ t ^ p := abs_oscillatingHolderFn_le ht.1
        _ ≤ t ^ β := h1
        _ = 1 * t ^ β := (one_mul _).symm
        _ ≤ C * t ^ β := mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg ht.1 _)
  · rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp [Real.zero_rpow hβ0.ne']
    · have ht_pos : 0 < t := lt_trans hs_pos hst_lt
      rcases le_or_gt (2 * s) t with h2s | h2s
      · have htp_β : t ^ p ≤ t ^ β :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 hp_ge_β
        have hsp_tp : s ^ p ≤ t ^ p := Real.rpow_le_rpow hs.1 hst hp_pos.le
        have ht_ts : t ≤ 2 * (t - s) := by linarith
        have htβ_ts : t ^ β ≤ C₁ * (t - s) ^ β / 2 := by
          have h1 := Real.rpow_le_rpow ht_pos.le ht_ts hβ0.le
          rw [Real.mul_rpow zero_le_two (sub_nonneg.mpr hst)] at h1
          have hC₁_eq : C₁ / 2 = (2 : ℝ) ^ β := by
            dsimp only [C₁]
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]
            ring
          rw [← hC₁_eq] at h1
          linarith
        calc
          |oscillatingHolderFn p t - oscillatingHolderFn p s| ≤
              |oscillatingHolderFn p t| + |oscillatingHolderFn p s| := abs_sub _ _
          _ ≤ t ^ p + s ^ p := add_le_add (abs_oscillatingHolderFn_le ht.1)
                (abs_oscillatingHolderFn_le hs.1)
          _ ≤ 2 * t ^ p := by linarith
          _ ≤ 2 * t ^ β := by linarith
          _ ≤ C₁ * (t - s) ^ β := by linarith
          _ ≤ C * (t - s) ^ β := mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
      · have hdiff : ∀ u ∈ Icc s t, DifferentiableAt ℝ (oscillatingHolderFn p) u := by
          intro u hu
          exact (hasDerivAt_oscillatingHolderFn (lt_of_lt_of_le hs_pos hu.1)).differentiableAt
        have hderiv_bd : ∀ u ∈ Icc s t,
            ‖deriv (oscillatingHolderFn p) u‖ ≤ 2 * p * s⁻¹ := by
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hs_pos hu.1
          have hu_le1 : u ≤ 1 := hu.2.trans ht.2
          rw [(hasDerivAt_oscillatingHolderFn hu_pos).deriv, Real.norm_eq_abs]
          have hup_le1 : u ^ p ≤ 1 := Real.rpow_le_one hu_pos.le hu_le1 hp_pos.le
          have hup1_le : u ^ (p - 1) ≤ u⁻¹ := by
            rw [Real.rpow_sub hu_pos, Real.rpow_one, div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr hu_pos.le) hup_le1
          have hsin : |p * u ^ (p - 1) * Real.sin (u ^ (-p))| ≤ p * u⁻¹ := by
            rw [abs_mul, abs_mul, abs_of_pos hp_pos,
              abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
            calc
              p * u ^ (p - 1) * |Real.sin (u ^ (-p))| ≤ p * u ^ (p - 1) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                  (mul_nonneg hp_pos.le (Real.rpow_nonneg hu_pos.le _))
              _ = p * u ^ (p - 1) := mul_one _
              _ ≤ p * u⁻¹ := mul_le_mul_of_nonneg_left hup1_le hp_pos.le
          have hcos : |p * u⁻¹ * Real.cos (u ^ (-p))| ≤ p * u⁻¹ := by
            rw [abs_mul, abs_mul, abs_of_pos hp_pos,
              abs_of_pos (inv_pos.mpr hu_pos)]
            exact mul_le_of_le_one_right (mul_nonneg hp_pos.le (inv_nonneg.mpr hu_pos.le))
              (Real.abs_cos_le_one _)
          have hus : u⁻¹ ≤ s⁻¹ := (inv_le_inv₀ hu_pos hs_pos).mpr hu.1
          calc
            |p * u ^ (p - 1) * Real.sin (u ^ (-p)) - p * u⁻¹ * Real.cos (u ^ (-p))| ≤
                |p * u ^ (p - 1) * Real.sin (u ^ (-p))| +
                  |p * u⁻¹ * Real.cos (u ^ (-p))| := abs_sub _ _
            _ ≤ p * u⁻¹ + p * u⁻¹ := add_le_add hsin hcos
            _ = 2 * p * u⁻¹ := by ring
            _ ≤ 2 * p * s⁻¹ := mul_le_mul_of_nonneg_left hus (by positivity)
        have hmvt := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le hdiff hderiv_bd
          (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hmvt
        have hcoarse : |oscillatingHolderFn p t - oscillatingHolderFn p s| ≤
            2 ^ (p + 1) * s ^ p := by
          have htp : t ^ p ≤ (2 * s) ^ p := Real.rpow_le_rpow ht_pos.le h2s.le hp_pos.le
          have hsp : s ^ p ≤ (2 * s) ^ p :=
            Real.rpow_le_rpow hs.1 (by linarith) hp_pos.le
          rw [Real.mul_rpow zero_le_two hs.1] at htp hsp
          calc
            |oscillatingHolderFn p t - oscillatingHolderFn p s| ≤
                |oscillatingHolderFn p t| + |oscillatingHolderFn p s| := abs_sub _ _
            _ ≤ t ^ p + s ^ p := add_le_add (abs_oscillatingHolderFn_le ht.1)
                  (abs_oscillatingHolderFn_le hs.1)
            _ ≤ 2 * (2 ^ p * s ^ p) := by linarith
            _ = 2 ^ (p + 1) * s ^ p := by
              rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
        let a : ℝ := |oscillatingHolderFn p t - oscillatingHolderFn p s|
        have ha_nn : 0 ≤ a := abs_nonneg _
        have ha_eq : a = a ^ (1 - β) * a ^ β := by
          rw [← Real.rpow_add_of_nonneg ha_nn h1β.le hβ0.le, sub_add_cancel, Real.rpow_one]
        have ha1 : a ^ (1 - β) ≤ (2 ^ (p + 1) * s ^ p) ^ (1 - β) :=
          Real.rpow_le_rpow ha_nn hcoarse h1β.le
        have ha2 : a ^ β ≤ (2 * p * s⁻¹ * (t - s)) ^ β :=
          Real.rpow_le_rpow ha_nn hmvt hβ0.le
        have hprod_eq : (2 ^ (p + 1) * s ^ p) ^ (1 - β) * (2 * p * s⁻¹ * (t - s)) ^ β =
            C₂ * (t - s) ^ β := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.1 _),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hs.1,
            Real.mul_rpow (by positivity) (sub_nonneg.mpr hst),
            Real.mul_rpow (by positivity) (inv_nonneg.mpr hs.1),
            ← Real.rpow_neg_one s, ← Real.rpow_mul hs.1]
          have hp_eq : p * (1 - β) = β := by dsimp only [p]; field_simp [h1β.ne']
          have hs_cancel : s ^ (p * (1 - β)) * s ^ ((-1 : ℝ) * β) = 1 := by
            rw [hp_eq, ← Real.rpow_add hs_pos]
            simp
          calc
            2 ^ ((p + 1) * (1 - β)) * s ^ (p * (1 - β)) *
                ((2 * p) ^ β * s ^ ((-1 : ℝ) * β) * (t - s) ^ β) =
                C₂ * (s ^ (p * (1 - β)) * s ^ ((-1 : ℝ) * β)) * (t - s) ^ β := by
                  dsimp only [C₂]; ring
            _ = C₂ * (t - s) ^ β := by rw [hs_cancel, mul_one]
        calc
          a = a ^ (1 - β) * a ^ β := ha_eq
          _ ≤ (2 ^ (p + 1) * s ^ p) ^ (1 - β) * (2 * p * s⁻¹ * (t - s)) ^ β :=
            mul_le_mul ha1 ha2 (Real.rpow_nonneg ha_nn _) (by positivity)
          _ = C₂ * (t - s) ^ β := hprod_eq
          _ ≤ C * (t - s) ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg (sub_nonneg.mpr hst) _)

/-- Shifted to `[1, 2] ⊆ Ioi 0`, `t ↦ oscillatingHolderFn (β / (1 - β)) (t - 1)` is `β`-Hölder
continuous (`HolderOnWith`) on `Icc 1 2`. -/
theorem holderOnWith_oscillatingHolderFn_shift {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C ≥ 0, HolderOnWith (Real.toNNReal C) (Real.toNNReal β)
      (fun t : ℝ ↦ oscillatingHolderFn (β / (1 - β)) (t - 1)) (Icc 1 2) := by
  obtain ⟨C, hC, hholder⟩ := holderOnWith_oscillatingHolderFn hβ0 hβ1
  refine ⟨C, hC, fun s hs t ht ↦ ?_⟩
  have hs' : s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht' : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := hholder (s - 1) hs' (t - 1) ht'
  simpa [edist_sub_right] using h

/-- Extending `oscillatingHolderFn (β / (1 - β)) (max 0 (min 1 (t - 1)))` by clamping yields a
function globally `β`-Hölder on `Ioi 0` (matching `oscillatingHolderFn ... (t - 1)` on `[1, 2]`).
-/
theorem holderOnWith_oscillatingHolderFn_Ioi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C ≥ 0, HolderOnWith (Real.toNNReal C) (Real.toNNReal β)
      (fun t : ℝ ↦ oscillatingHolderFn (β / (1 - β)) (max 0 (min 1 (t - 1)))) (Ioi 0) := by
  obtain ⟨C, hC, hholder⟩ := holderOnWith_oscillatingHolderFn hβ0 hβ1
  refine ⟨C, hC, fun s _ t _ ↦ ?_⟩
  let τ : ℝ → ℝ := fun u ↦ max 0 (min 1 (u - 1))
  have hmem : ∀ u : ℝ, τ u ∈ Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlip : edist (τ s) (τ t) ≤ edist s t := by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |min 1 (s - 1) - min 1 (t - 1)| ≤ |(s - 1) - (t - 1)| := by
      have hle := abs_min_sub_min_le_max (1 : ℝ) (s - 1) 1 (t - 1)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hle
      exact hle
    have h2 : |τ s - τ t| ≤ |min 1 (s - 1) - min 1 (t - 1)| := by
      have hle := abs_max_sub_max_le_max (0 : ℝ) (min 1 (s - 1)) 0 (min 1 (t - 1))
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 (s - 1) - min 1 (t - 1)))] at hle
      exact hle
    simpa [sub_sub_sub_cancel_right] using h2.trans h1
  have hpow :
      edist (τ s) (τ t) ^ (Real.toNNReal β : ℝ) ≤ edist s t ^ (Real.toNNReal β : ℝ) :=
    ENNReal.rpow_le_rpow hlip (NNReal.coe_nonneg _)
  exact (hholder (τ s) (hmem s) (τ t) (hmem t)).trans
    (mul_le_mul_right hpow (Real.toNNReal C : ℝ≥0∞))

private noncomputable def oscAngle (k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi + Real.pi / 2

private theorem sin_oscAngle (k : ℕ) : Real.sin (oscAngle k) = (-1 : ℝ) ^ k := by
  rw [oscAngle, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

private theorem one_lt_oscAngle (k : ℕ) : 1 < oscAngle k := by
  have hk : 0 ≤ (k : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le
  dsimp only [oscAngle]
  linarith [Real.pi_gt_three]

private noncomputable def oscSample (p : ℝ) (k : ℕ) : ℝ :=
  (oscAngle k) ^ (-(1 / p))

private theorem oscSample_mem_Icc {p : ℝ} (hp : 0 < p) (k : ℕ) :
    oscSample p k ∈ Icc (0 : ℝ) 1 := by
  have ha : 1 < oscAngle k := one_lt_oscAngle k
  have ha_pos : 0 < oscAngle k := lt_trans zero_lt_one ha
  refine ⟨Real.rpow_nonneg ha_pos.le _, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos ha.le (neg_nonpos.mpr (by positivity))

private theorem oscSample_antitone {p : ℝ} (hp : 0 < p) :
    Antitone (oscSample p) := by
  intro m n hmn
  refine Real.rpow_le_rpow_of_nonpos
    (lt_trans zero_lt_one (one_lt_oscAngle m)) ?_ (neg_nonpos.mpr (by positivity))
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  dsimp only [oscAngle]
  nlinarith [Real.pi_pos]

private theorem oscillatingHolderFn_oscSample {p : ℝ} (hp : 0 < p) (k : ℕ) :
    oscillatingHolderFn p (oscSample p k) = (oscAngle k)⁻¹ * (-1 : ℝ) ^ k := by
  have ha_pos : 0 < oscAngle k := lt_trans zero_lt_one (one_lt_oscAngle k)
  have ht_pos : 0 < oscSample p k := Real.rpow_pos_of_pos ha_pos _
  rw [oscillatingHolderFn_apply_of_pos ht_pos]
  dsimp only [oscSample]
  rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_mul ha_pos.le]
  have hp1 : -(1 / p) * p = -1 := by field_simp [hp.ne']
  have hp2 : -(1 / p) * (-p) = 1 := by field_simp [hp.ne']
  rw [hp1, hp2, Real.rpow_neg_one, Real.rpow_one, sin_oscAngle]

private theorem not_boundedVariationOn_oscillatingHolderFn_aux {p : ℝ} (hp : 0 < p) {a : ℝ} :
    ¬ BoundedVariationOn (fun t : ℝ ↦ oscillatingHolderFn p (t - a)) (Icc a (a + 1)) := by
  intro hbv
  rw [BoundedVariationOn] at hbv
  let ψ : ℝ → ℝ := fun t ↦ oscillatingHolderFn p (t - a)
  have hsum_le : ∀ N : ℕ,
      (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤
        (eVariationOn ψ (Icc a (a + 1))).toReal := by
    intro N
    let u : ℕ → ℝ := fun i ↦ a + oscSample p (N - i)
    have hu_mono : MonotoneOn u (Iic N) := by
      intro i _ j _ hij
      exact add_le_add_right (oscSample_antitone hp (Nat.sub_le_sub_left hij N)) a
    have hu_mem : ∀ i ≤ N, u i ∈ Icc a (a + 1) := by
      intro i _
      have hm := oscSample_mem_Icc hp (N - i)
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hvar := eVariationOn.sum_le_of_monotoneOn_Iic (f := ψ) hu_mono hu_mem
    have hterm_ge : ∀ i ∈ Finset.range N,
        ENNReal.ofReal ((1 / 4 : ℝ) * (1 / ((N - i : ℕ) : ℝ))) ≤
          edist (ψ (u (i + 1))) (ψ (u i)) := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hsub_succ : N - i = (N - (i + 1)) + 1 := by omega
      have hψ_1 : ψ (u (i + 1)) = (oscAngle (N - (i + 1)))⁻¹ * (-1 : ℝ) ^ (N - (i + 1)) := by
        dsimp only [ψ, u]
        rw [add_sub_cancel_left, oscillatingHolderFn_oscSample hp]
      have hψ_0 : ψ (u i) =
          -(oscAngle (N - i))⁻¹ * (-1 : ℝ) ^ (N - (i + 1)) := by
        dsimp only [ψ, u]
        rw [add_sub_cancel_left, oscillatingHolderFn_oscSample hp, hsub_succ, pow_succ]
        ring
      have hdist : dist (ψ (u (i + 1))) (ψ (u i)) =
          (oscAngle (N - (i + 1)))⁻¹ + (oscAngle (N - i))⁻¹ := by
        rw [Real.dist_eq, hψ_1, hψ_0]
        have heq :
            (oscAngle (N - (i + 1)))⁻¹ * (-1 : ℝ) ^ (N - (i + 1)) -
                -(oscAngle (N - i))⁻¹ * (-1 : ℝ) ^ (N - (i + 1)) =
              (-1 : ℝ) ^ (N - (i + 1)) *
                ((oscAngle (N - (i + 1)))⁻¹ + (oscAngle (N - i))⁻¹) := by ring
        rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (add_nonneg
            (inv_nonneg.mpr (lt_trans zero_lt_one (one_lt_oscAngle _)).le)
            (inv_nonneg.mpr (lt_trans zero_lt_one (one_lt_oscAngle _)).le))]
      have hangle_le : oscAngle (N - (i + 1)) ≤ 4 * ((N - i : ℕ) : ℝ) := by
        dsimp only [oscAngle]
        have hcast : ((N - i : ℕ) : ℝ) = ((N - (i + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hsub_succ
        rw [hcast]
        have hpi : Real.pi < 4 := Real.pi_lt_four
        nlinarith [Real.pi_pos]
      have hN_i_pos : (0 : ℝ) < (N - i : ℕ) := by
        exact_mod_cast (by omega : 0 < N - i)
      have ha1_pos : 0 < oscAngle (N - (i + 1)) :=
        lt_trans zero_lt_one (one_lt_oscAngle _)
      have ha0_nn : 0 ≤ (oscAngle (N - i))⁻¹ :=
        inv_nonneg.mpr (lt_trans zero_lt_one (one_lt_oscAngle _)).le
      have hinv_ge : (1 / 4 : ℝ) * (1 / ((N - i : ℕ) : ℝ)) ≤ dist (ψ (u (i + 1))) (ψ (u i)) := by
        rw [hdist]
        have hinv1 : (1 / 4 : ℝ) * (1 / ((N - i : ℕ) : ℝ)) = (4 * ((N - i : ℕ) : ℝ))⁻¹ := by
          ring
        rw [hinv1]
        have hinv2 := (inv_le_inv₀ (by positivity) ha1_pos).mpr hangle_le
        linarith
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hinv_ge
    have hsum_rev :
        ∑ i ∈ Finset.range N, (1 : ℝ) / ((N - i : ℕ) : ℝ) =
          ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [← Finset.sum_range_reflect (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) N]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hsub : N - i = N - 1 - i + 1 := by omega
      rw [hsub]
      push_cast
      ring
    have hsum_enn :
        ENNReal.ofReal ((1 / 4 : ℝ) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) ≤
          eVariationOn ψ (Icc a (a + 1)) := by
      rw [← hsum_rev, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
      exact (Finset.sum_le_sum hterm_ge).trans hvar
    exact (ENNReal.ofReal_le_iff_le_toReal hbv).mp hsum_enn
  have htend : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1))
      atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htend.eventually_gt_atTop (eVariationOn ψ (Icc a (a + 1))).toReal)
  linarith [hN N le_rfl, hsum_le N]

/-- For every `p > 0`, `oscillatingHolderFn p` does not have bounded variation on `[0, 1]`. -/
theorem not_boundedVariationOn_oscillatingHolderFn {p : ℝ} (hp : 0 < p) :
    ¬ BoundedVariationOn (oscillatingHolderFn p) (Icc 0 1) := by
  simpa using not_boundedVariationOn_oscillatingHolderFn_aux hp (a := 0)

/-- For every `p > 0`, `oscillatingHolderFn p` is not absolutely continuous on `[0, 1]`. -/
theorem not_absolutelyContinuousOnInterval_oscillatingHolderFn {p : ℝ} (hp : 0 < p) :
    ¬ AbsolutelyContinuousOnInterval (oscillatingHolderFn p) 0 1 := by
  intro hac
  have hbv := hac.boundedVariationOn
  rw [uIcc_of_le zero_le_one] at hbv
  exact not_boundedVariationOn_oscillatingHolderFn hp hbv

/-- For every `p > 0`, the shifted function `t ↦ oscillatingHolderFn p (t - 1)` does not have
bounded variation on `[1, 2] ⊆ Ioi 0`. -/
theorem not_boundedVariationOn_oscillatingHolderFn_shift {p : ℝ} (hp : 0 < p) :
    ¬ BoundedVariationOn (fun t : ℝ ↦ oscillatingHolderFn p (t - 1)) (Icc 1 2) := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
    not_boundedVariationOn_oscillatingHolderFn_aux hp (a := 1)

/-- For every `p > 0`, the shifted function `t ↦ oscillatingHolderFn p (t - 1)` is not absolutely
continuous on `[1, 2] ⊆ Ioi 0`. -/
theorem not_absolutelyContinuousOnInterval_oscillatingHolderFn_shift {p : ℝ} (hp : 0 < p) :
    ¬ AbsolutelyContinuousOnInterval (fun t : ℝ ↦ oscillatingHolderFn p (t - 1)) 1 2 := by
  intro hac
  have hbv := hac.boundedVariationOn
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hbv
  exact not_boundedVariationOn_oscillatingHolderFn_shift hp hbv

end HolderNotBVOrAC

end Papers.arxiv_2501_05804
