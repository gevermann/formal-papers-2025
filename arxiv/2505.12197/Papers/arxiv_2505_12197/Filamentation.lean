module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Marco Marin, Emeric Roulley,
   "Filamentation near monotone zonal vortex caps", arXiv:2505.12197,
   https://arxiv.org/abs/2505.12197. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12197/README.md.
-/

public import Papers.arxiv_2505_12197.FlowConfinement
public import Papers.arxiv_2505_12197.ZonalWitness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Differential Rotation, Interface Stretching, and Filamentation Near Monotone Zonal Vortex Caps

Unconditional proofs of the non-vanishing differential angular velocity across any interior jump
latitude of a monotone zonal vortex cap (`Lemma \ref{lem alpha non zero}`), the linear-in-time
rectifiable arc-length (`eVariationOn`) lower bounds for deformed interfaces
(`Proposition \ref{prop length}`), the main filamentation theorem
(`Theorem \ref{thm filamentation}`), an explicit counterexample built from a genuine stationary
`VortexCapSolution` showing that the unperturbed case `μ = 0` has constant interface length `2π`,
and an unconditional non-vacuity witness at every rotation speed `γ : ℝ`.

## Main declarations

* `Papers.arxiv_2505_12197.zonalCumFlux`: cumulative zonal flux `C(m)` up to zone `m`.
* `Papers.arxiv_2505_12197.exists_zonalAngularVel_diff_ne_zero`: non-vanishing differential
  angular velocity `α(μ) = Φ̇_⋆(θ_{k₀} + μ) - Φ̇_⋆(θ_{k₀}) ≠ 0` for `0 < |μ| < μ₀`
  (`Lemma \ref{lem alpha non zero}`).
* `Papers.arxiv_2505_12197.sphereCurveLength`, `Papers.arxiv_2505_12197.sphereCurveLength_def`:
  `C¹` arc length integral on `UnitSphere2`.
* `Papers.arxiv_2505_12197.filamentation_max_length_lower_bound`: unconditional two-time
  `max (Length(γ₀)) (Length(γ_T)) ≥ κ (T - T₀)` lower bound for any interior jump index `k₀`.
* `Papers.arxiv_2505_12197.filamentation_length_lower_bound`: unconditional single-time
  linear-in-time length growth `Length(γ_T([0, 1])) ≥ κ (T - T₀)` (`Proposition \ref{prop length}`).
* `Papers.arxiv_2505_12197.filamentation_near_monotone_zonal_cap`: unconditional main
  filamentation theorem (`Theorem \ref{thm filamentation}`).
* `Papers.arxiv_2505_12197.erratum_zero_perturbation_counterexample`: genuine stationary
  `VortexCapSolution` counterexample for `μ = 0` at every rotation speed `γ : ℝ`.
* `Papers.arxiv_2505_12197.filamentation_theorem_nonvacuous`: unconditional non-vacuity witness
  for `Theorem \ref{thm filamentation}` at every rotation speed `γ : ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2505.12197`):
  - Section 1.2: Theorem 1.1.
  - Section 3.2: Lemma 3.1 and Proposition 3.3.

## Formalization Notes

See `Papers/arxiv_2505_12197/README.md` (`## Formalization Notes`):
`Theorem \ref{thm filamentation}`, `Lemma \ref{lem alpha non zero}`, and
`Proposition \ref{prop length}` omit `μ ≠ 0` in their displayed statements (`μ ∈ (-μ₀, μ₀)`
instead of `μ ∈ (-μ₀, μ₀) \ {0}`); `erratum_zero_perturbation_counterexample` exhibits a genuine
stationary `VortexCapSolution` with constant equatorial interface length `2π` at `μ = 0`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology InnerProductSpace

/-! ### 1. Differential Angular Velocity Across Interior Jump Latitudes
(`Lemma \ref{lem alpha non zero}`) -/

/-- Cumulative zonal flux `C(m) = ∑_{k < m} ω_k (cos θ_k - cos θ_{k+1})`
(`\eqref{lem alpha non zero}`). -/
@[expose] def zonalCumFlux (cap : ZonalVortexCap) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < m),
    cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))

theorem zonalCumFlux_def (cap : ZonalVortexCap) (m : ℕ) :
    zonalCumFlux cap m =
      ∑ k ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < m),
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ)) := rfl

lemma zonalCumFlux_zero (cap : ZonalVortexCap) : zonalCumFlux cap 0 = 0 := by
  simp [zonalCumFlux]

lemma zonalCumFlux_succ (cap : ZonalVortexCap) {m : ℕ} (hm : m < cap.numZones) :
    zonalCumFlux cap (m + 1) =
      zonalCumFlux cap m +
        cap.omega ⟨m, hm⟩ *
          (Real.cos (cap.theta ⟨m, Nat.lt_succ_of_lt hm⟩) -
            Real.cos (cap.theta ⟨m + 1, Nat.succ_lt_succ hm⟩)) := by
  dsimp only [zonalCumFlux]
  have hsplit :
      Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < m)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem :
      (⟨m, hm⟩ : Fin cap.numZones) ∉
        Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < m) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]
  rfl

lemma zonalCumFlux_numZones (cap : ZonalVortexCap) : zonalCumFlux cap cap.numZones = 0 := by
  dsimp only [zonalCumFlux]
  have huniv :
      Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < cap.numZones) = Finset.univ := by
    ext k; simp
  rw [huniv]
  have hneg :
      (∑ k : Fin cap.numZones,
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))) =
      -∑ k : Fin cap.numZones,
        cap.omega k * (Real.cos (cap.theta k.succ) - Real.cos (cap.theta k.castSucc)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hneg, cap.gauss_constraint, neg_zero]

/-- Elementary shear difference
`(sin(θ₀ + μ)⁻² - sin(θ₀)⁻²) C + (Ω / sin(θ₀ + μ)²) (cos θ₀ - cos(θ₀ + μ))`. -/
private def shearDiff (C Ω θ₀ μ : ℝ) : ℝ :=
  (1 / Real.sin (θ₀ + μ) ^ 2 - 1 / Real.sin θ₀ ^ 2) * C +
    (Ω / Real.sin (θ₀ + μ) ^ 2) * (Real.cos θ₀ - Real.cos (θ₀ + μ))

private lemma shearDiff_zero (C Ω θ₀ : ℝ) : shearDiff C Ω θ₀ 0 = 0 := by
  simp [shearDiff]

private def shearDiffDeriv (C Ω θ₀ μ : ℝ) : ℝ :=
  (-2 * Real.cos (θ₀ + μ) * C +
    Ω * (Real.sin (θ₀ + μ) ^ 2 -
      2 * Real.cos (θ₀ + μ) * (Real.cos θ₀ - Real.cos (θ₀ + μ)))) /
    Real.sin (θ₀ + μ) ^ 3

private lemma hasDerivAt_shearDiff (C Ω θ₀ μ : ℝ) (hsin : Real.sin (θ₀ + μ) ≠ 0) :
    HasDerivAt (shearDiff C Ω θ₀) (shearDiffDeriv C Ω θ₀ μ) μ := by
  have harg : HasDerivAt (fun t ↦ θ₀ + t) 1 μ := (hasDerivAt_id μ).const_add θ₀
  have hsin_d : HasDerivAt (fun t ↦ Real.sin (θ₀ + t)) (Real.cos (θ₀ + μ)) μ :=
    ((Real.hasDerivAt_sin (θ₀ + μ)).comp μ harg).congr_deriv (mul_one _)
  have hcos_d : HasDerivAt (fun t ↦ Real.cos (θ₀ + t)) (-Real.sin (θ₀ + μ)) μ :=
    ((Real.hasDerivAt_cos (θ₀ + μ)).comp μ harg).congr_deriv (mul_one _)
  have hsq_d :
      HasDerivAt (fun t ↦ Real.sin (θ₀ + t) ^ 2)
        (2 * Real.sin (θ₀ + μ) * Real.cos (θ₀ + μ)) μ :=
    (hsin_d.pow 2).congr_deriv (by ring)
  have hsq_ne : Real.sin (θ₀ + μ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hinv_d :
      HasDerivAt (fun t ↦ 1 / Real.sin (θ₀ + t) ^ 2)
        (-(2 * Real.sin (θ₀ + μ) * Real.cos (θ₀ + μ)) / (Real.sin (θ₀ + μ) ^ 2) ^ 2) μ := by
    have h := ((hasDerivAt_const μ (1 : ℝ)).div hsq_d hsq_ne).congr_deriv (by ring :
      (0 * Real.sin (θ₀ + μ) ^ 2 - 1 * (2 * Real.sin (θ₀ + μ) * Real.cos (θ₀ + μ))) /
        (Real.sin (θ₀ + μ) ^ 2) ^ 2 =
      -(2 * Real.sin (θ₀ + μ) * Real.cos (θ₀ + μ)) / (Real.sin (θ₀ + μ) ^ 2) ^ 2)
    exact h
  have hnum_d :
      HasDerivAt (fun t ↦ Ω * (Real.cos θ₀ - Real.cos (θ₀ + t)))
        (Ω * Real.sin (θ₀ + μ)) μ := by
    refine ((hasDerivAt_const μ (Real.cos θ₀)).sub hcos_d).const_mul Ω |>.congr_deriv ?_
    ring
  have hquot_d := hnum_d.div hsq_d hsq_ne
  have hfull := ((hinv_d.sub_const (1 / Real.sin θ₀ ^ 2)).mul_const C).add hquot_d
  have heq_fn :
      (fun t ↦
        (1 / Real.sin (θ₀ + t) ^ 2 - 1 / Real.sin θ₀ ^ 2) * C +
          (Ω * (Real.cos θ₀ - Real.cos (θ₀ + t))) / Real.sin (θ₀ + t) ^ 2) =
      shearDiff C Ω θ₀ := by
    ext t; dsimp only [shearDiff]; ring
  rw [← heq_fn]
  refine hfull.congr_deriv ?_
  dsimp only [shearDiffDeriv]
  field_simp [hsin]

private lemma hasDerivAt_shearDiffDeriv_zero (C Ω θ₀ : ℝ) (hsin : Real.sin θ₀ ≠ 0)
    (hfirst : Ω * Real.sin θ₀ ^ 2 - 2 * C * Real.cos θ₀ = 0) :
    HasDerivAt (shearDiffDeriv C Ω θ₀) (2 * C / Real.sin θ₀ ^ 2) 0 := by
  let num : ℝ → ℝ := fun t ↦
    -2 * Real.cos (θ₀ + t) * C +
      Ω * (Real.sin (θ₀ + t) ^ 2 -
        2 * Real.cos (θ₀ + t) * (Real.cos θ₀ - Real.cos (θ₀ + t)))
  let den : ℝ → ℝ := fun t ↦ Real.sin (θ₀ + t) ^ 3
  have harg : HasDerivAt (fun t ↦ θ₀ + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add θ₀
  have hsin0_d : HasDerivAt Real.sin (Real.cos θ₀) (θ₀ + 0) := by
    simpa using Real.hasDerivAt_sin θ₀
  have hcos0_d : HasDerivAt Real.cos (-Real.sin θ₀) (θ₀ + 0) := by
    simpa using Real.hasDerivAt_cos θ₀
  have hsin_d : HasDerivAt (fun t ↦ Real.sin (θ₀ + t)) (Real.cos θ₀) 0 :=
    (hsin0_d.comp (0 : ℝ) harg).congr_deriv (mul_one _)
  have hcos_d : HasDerivAt (fun t ↦ Real.cos (θ₀ + t)) (-Real.sin θ₀) 0 :=
    (hcos0_d.comp (0 : ℝ) harg).congr_deriv (mul_one _)
  have hnum_d : HasDerivAt num (2 * C * Real.sin θ₀) 0 := by
    have h1 : HasDerivAt (fun t ↦ -2 * Real.cos (θ₀ + t) * C) (2 * C * Real.sin θ₀) 0 := by
      refine ((hcos_d.const_mul (-2)).mul_const C).congr_deriv ?_
      ring
    have h2a :
        HasDerivAt (fun t ↦ Real.sin (θ₀ + t) ^ 2) (2 * Real.sin θ₀ * Real.cos θ₀) 0 :=
      (hsin_d.pow 2).congr_deriv (by norm_num)
    have h2b :
        HasDerivAt (fun t ↦ 2 * Real.cos (θ₀ + t) * (Real.cos θ₀ - Real.cos (θ₀ + t)))
          (2 * Real.sin θ₀ * Real.cos θ₀) 0 := by
      refine ((hcos_d.const_mul 2).mul
        ((hasDerivAt_const (0 : ℝ) (Real.cos θ₀)).sub hcos_d)).congr_deriv ?_
      simp; ring
    have h2 :
        HasDerivAt
          (fun t ↦
            Ω * (Real.sin (θ₀ + t) ^ 2 -
              2 * Real.cos (θ₀ + t) * (Real.cos θ₀ - Real.cos (θ₀ + t))))
          0 0 := by
      refine ((h2a.sub h2b).const_mul Ω).congr_deriv ?_
      ring
    exact (h1.add h2).congr_deriv (add_zero _)
  have hden_d : HasDerivAt den (3 * Real.sin θ₀ ^ 2 * Real.cos θ₀) 0 :=
    (hsin_d.pow 3).congr_deriv (by norm_num)
  have hden0 : den 0 ≠ 0 := by dsimp [den]; simp [pow_ne_zero 3 hsin]
  have hquot := hnum_d.div hden_d hden0
  have hnum0 : num 0 = 0 := by dsimp [num]; simp; linarith
  refine hquot.congr_deriv ?_
  rw [hnum0]
  dsimp [den]
  simp only [add_zero, zero_mul, sub_zero]
  field_simp [hsin]

private lemma exists_shearDiff_ne_zero {C Ω θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) Real.pi)
    (hne : C ≠ 0 ∨ Ω ≠ 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (-δ) δ, μ ≠ 0 → shearDiff C Ω θ₀ μ ≠ 0 := by
  let r : ℝ := min θ₀ (Real.pi - θ₀)
  have hr_pos : 0 < r := lt_min hθ₀.1 (sub_pos.mpr hθ₀.2)
  have hsin0 : Real.sin θ₀ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ₀).ne'
  have hsin_r : ∀ μ ∈ Ioo (-r) r, Real.sin (θ₀ + μ) ≠ 0 := by
    intro μ hμ
    have hr1 : r ≤ θ₀ := min_le_left _ _
    have hr2 : r ≤ Real.pi - θ₀ := min_le_right _ _
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hμ.1]) (by linarith [hμ.2])).ne'
  by_cases h1 : Ω * Real.sin θ₀ ^ 2 - 2 * C * Real.cos θ₀ ≠ 0
  · have hd0 : shearDiffDeriv C Ω θ₀ 0 ≠ 0 := by
      dsimp only [shearDiffDeriv]
      simp only [add_zero, sub_self, mul_zero, sub_zero]
      have h1' : -2 * Real.cos θ₀ * C + Ω * Real.sin θ₀ ^ 2 ≠ 0 := by
        convert h1 using 1; ring
      exact div_ne_zero h1' (pow_ne_zero 3 hsin0)
    have htend := (hasDerivAt_shearDiff C Ω θ₀ 0 (by simpa using hsin0)).tendsto_slope_zero
    simp only [zero_add, shearDiff_zero, sub_zero] at htend
    have hnhds : ∀ᶠ μ in 𝓝[≠] (0 : ℝ), μ⁻¹ • shearDiff C Ω θ₀ μ ≠ 0 :=
      htend.eventually_ne hd0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hnhds
    refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, fun μ hμ hμ_ne ↦ ?_⟩
    have hdist : dist μ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hμ.1,
        lt_of_lt_of_le hμ.2 (min_le_right _ _)⟩
    have hsmul := hδ₁ hdist hμ_ne
    rw [smul_eq_mul] at hsmul
    exact right_ne_zero_of_mul hsmul
  · push Not at h1
    have hC_ne : C ≠ 0 := by
      intro hC0
      rw [hC0] at h1
      simp only [mul_zero, zero_mul, sub_zero, mul_eq_zero, sq_eq_zero_iff] at h1
      rcases h1 with hΩ0 | hsin0'
      · rcases hne with hC | hΩ
        · exact hC hC0
        · exact hΩ hΩ0
      · exact hsin0 hsin0'
    have hd2 : 2 * C / Real.sin θ₀ ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hC_ne) (pow_ne_zero 2 hsin0)
    have htend := (hasDerivAt_shearDiffDeriv_zero C Ω θ₀ hsin0 h1).tendsto_slope_zero
    have hd0 : shearDiffDeriv C Ω θ₀ 0 = 0 := by
      dsimp only [shearDiffDeriv]
      simp only [add_zero, sub_self, mul_zero, sub_zero]
      have hnum0 : -2 * Real.cos θ₀ * C + Ω * Real.sin θ₀ ^ 2 = 0 := by linarith
      rw [hnum0, zero_div]
    simp only [zero_add, hd0, sub_zero] at htend
    have hnhds : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • shearDiffDeriv C Ω θ₀ t ≠ 0 :=
      htend.eventually_ne hd2
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hnhds
    refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, fun μ hμ hμ_ne ↦ ?_⟩
    have hderiv_ne : ∀ t ∈ Ioo (-min r δ₁) (min r δ₁), t ≠ 0 → shearDiffDeriv C Ω θ₀ t ≠ 0 := by
      intro t ht ht_ne
      have hdist : dist t 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
          lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      have hsmul := hδ₁ hdist ht_ne
      rw [smul_eq_mul] at hsmul
      exact right_ne_zero_of_mul hsmul
    intro hμ_zero
    rcases lt_or_gt_of_ne hμ_ne with hneg | hpos
    · have hsub : Icc μ 0 ⊆ Ioo (-r) r := by
        intro t ht
        exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hμ.1) ht.1,
          lt_of_le_of_lt ht.2 hr_pos⟩
      have hdiff : ∀ t ∈ Ioo μ 0, HasDerivAt (shearDiff C Ω θ₀) (shearDiffDeriv C Ω θ₀ t) t :=
        fun t ht ↦ hasDerivAt_shearDiff C Ω θ₀ t (hsin_r t (hsub (Ioo_subset_Icc_self ht)))
      have hcont : ContinuousOn (shearDiff C Ω θ₀) (Icc μ 0) :=
        fun t ht ↦
          (hasDerivAt_shearDiff C Ω θ₀ t (hsin_r t (hsub ht))).continuousAt.continuousWithinAt
      obtain ⟨t, ht_mem, ht_zero⟩ :=
        exists_hasDerivAt_eq_zero hneg hcont (hμ_zero.trans (shearDiff_zero C Ω θ₀).symm) hdiff
      exact hderiv_ne t ⟨lt_trans hμ.1 ht_mem.1, lt_trans ht_mem.2 (lt_min hr_pos hδ₁_pos)⟩
        ht_mem.2.ne ht_zero
    · have hsub : Icc 0 μ ⊆ Ioo (-r) r := by
        intro t ht
        exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hr_pos) ht.1,
          lt_of_le_of_lt ht.2 (lt_of_lt_of_le hμ.2 (min_le_left _ _))⟩
      have hdiff : ∀ t ∈ Ioo 0 μ, HasDerivAt (shearDiff C Ω θ₀) (shearDiffDeriv C Ω θ₀ t) t :=
        fun t ht ↦ hasDerivAt_shearDiff C Ω θ₀ t (hsin_r t (hsub (Ioo_subset_Icc_self ht)))
      have hcont : ContinuousOn (shearDiff C Ω θ₀) (Icc 0 μ) :=
        fun t ht ↦
          (hasDerivAt_shearDiff C Ω θ₀ t (hsin_r t (hsub ht))).continuousAt.continuousWithinAt
      obtain ⟨t, ht_mem, ht_zero⟩ :=
        exists_hasDerivAt_eq_zero hpos hcont ((shearDiff_zero C Ω θ₀).trans hμ_zero.symm) hdiff
      exact hderiv_ne t ⟨lt_trans (neg_lt_zero.mpr (lt_min hr_pos hδ₁_pos)) ht_mem.1,
        lt_trans ht_mem.2 hμ.2⟩ ht_mem.1.ne' ht_zero

/-- Monotonicity + Gauss constraint implies `(C(m), ω_m) ≠ (0, 0)` for every `1 ≤ m < N`
and `(C(m), ω_{m+1}) ≠ (0, 0)` for every `1 ≤ m < N`. -/
private lemma monotone_flux_omega_ne_zero {γ : ℝ} (cap : ZonalVortexCap) (hmono : cap.IsMonotone γ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m < cap.numZones) :
    (zonalCumFlux cap m ≠ 0 ∨ cap.omega ⟨m, hmN⟩ ≠ 0) ∧
    (zonalCumFlux cap (m - 1) ≠ 0 ∨
      cap.omega ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩ ≠ 0) := by
  have hterm_pos : ∀ k : Fin cap.numZones,
      0 < Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ) :=
    fun k ↦ cap.cos_diff_pos k
  have hk_prev : m - 1 < cap.numZones := Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN
  rcases cap.strictMono_or_strictAnti_of_isMonotone hmono with hinc | hdec
  · constructor
    · by_cases hω : cap.omega ⟨m, hmN⟩ = 0
      · left
        have hsum_neg : zonalCumFlux cap m < 0 := by
          dsimp only [zonalCumFlux]
          rw [← neg_pos, ← Finset.sum_neg_distrib]
          refine Finset.sum_pos' ?_ (Exists.intro ⟨m - 1, hk_prev⟩ (And.intro ?_ ?_))
          · intro k hk
            rw [Finset.mem_filter] at hk
            have hlt : cap.omega k < 0 := by
              rw [← hω]
              exact hinc (show k < ⟨m, hmN⟩ from hk.2)
            exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hlt.le (hterm_pos k).le)
          · simp [Nat.sub_lt hm1 zero_lt_one]
          · have hlt : cap.omega ⟨m - 1, hk_prev⟩ < 0 := by
              rw [← hω]
              exact hinc (show (⟨m - 1, hk_prev⟩ : Fin cap.numZones) < ⟨m, hmN⟩ by
                simp [Fin.lt_def]; omega)
            exact neg_pos.mpr (mul_neg_of_neg_of_pos hlt (hterm_pos ⟨m - 1, hk_prev⟩))
        exact hsum_neg.ne
      · exact Or.inr hω
    · by_cases hω : cap.omega ⟨m - 1, hk_prev⟩ = 0
      · rcases eq_or_lt_of_le hm1 with hm_eq1 | hm_gt1
        · subst hm_eq1
          exfalso
          have hgauss_pos :
              0 < ∑ k : Fin cap.numZones,
                cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ)) := by
            refine Finset.sum_pos' ?_ (Exists.intro ⟨1, hmN⟩ (And.intro (Finset.mem_univ _) ?_))
            · intro k _
              have hle : 0 ≤ cap.omega k := by
                rw [← hω]
                exact hinc.monotone (Nat.zero_le k.1)
              exact mul_nonneg hle (hterm_pos k).le
            · have hgt : 0 < cap.omega ⟨1, hmN⟩ := by
                rw [← hω]
                exact hinc (show (⟨0, hk_prev⟩ : Fin cap.numZones) < ⟨1, hmN⟩ by
                  simp [Fin.lt_def])
              exact mul_pos hgt (hterm_pos ⟨1, hmN⟩)
          have hzero := zonalCumFlux_numZones cap
          dsimp only [zonalCumFlux] at hzero
          have huniv :
              Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < cap.numZones) = Finset.univ := by
            ext k; simp
          rw [huniv] at hzero
          linarith
        · left
          have hk_prev2 : m - 2 < cap.numZones := Nat.lt_of_le_of_lt (Nat.sub_le m 2) hmN
          have hsum_neg : zonalCumFlux cap (m - 1) < 0 := by
            dsimp only [zonalCumFlux]
            rw [← neg_pos, ← Finset.sum_neg_distrib]
            refine Finset.sum_pos' ?_ (Exists.intro ⟨m - 2, hk_prev2⟩ (And.intro ?_ ?_))
            · intro k hk
              rw [Finset.mem_filter] at hk
              have hlt : cap.omega k < 0 := by
                rw [← hω]
                exact hinc (show k < ⟨m - 1, hk_prev⟩ from hk.2)
              exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hlt.le (hterm_pos k).le)
            · simp; omega
            · have hlt : cap.omega ⟨m - 2, hk_prev2⟩ < 0 := by
                rw [← hω]
                exact hinc (show (⟨m - 2, hk_prev2⟩ : Fin cap.numZones) < ⟨m - 1, hk_prev⟩ by
                  simp [Fin.lt_def]; omega)
              exact neg_pos.mpr (mul_neg_of_neg_of_pos hlt (hterm_pos ⟨m - 2, hk_prev2⟩))
          exact hsum_neg.ne
      · exact Or.inr hω
  · constructor
    · by_cases hω : cap.omega ⟨m, hmN⟩ = 0
      · left
        have hsum_pos : 0 < zonalCumFlux cap m := by
          dsimp only [zonalCumFlux]
          refine Finset.sum_pos' ?_ (Exists.intro ⟨m - 1, hk_prev⟩ (And.intro ?_ ?_))
          · intro k hk
            rw [Finset.mem_filter] at hk
            have hgt : 0 < cap.omega k := by
              rw [← hω]
              exact hdec (show k < ⟨m, hmN⟩ from hk.2)
            exact mul_nonneg hgt.le (hterm_pos k).le
          · simp [Nat.sub_lt hm1 zero_lt_one]
          · have hgt : 0 < cap.omega ⟨m - 1, hk_prev⟩ := by
              rw [← hω]
              exact hdec (show (⟨m - 1, hk_prev⟩ : Fin cap.numZones) < ⟨m, hmN⟩ by
                simp [Fin.lt_def]; omega)
            exact mul_pos hgt (hterm_pos ⟨m - 1, hk_prev⟩)
        exact hsum_pos.ne'
      · exact Or.inr hω
    · by_cases hω : cap.omega ⟨m - 1, hk_prev⟩ = 0
      · rcases eq_or_lt_of_le hm1 with hm_eq1 | hm_gt1
        · subst hm_eq1
          exfalso
          have hgauss_neg :
              (∑ k : Fin cap.numZones,
                cap.omega k *
                  (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))) < 0 := by
            rw [← neg_pos, ← Finset.sum_neg_distrib]
            refine Finset.sum_pos' ?_ (Exists.intro ⟨1, hmN⟩ (And.intro (Finset.mem_univ _) ?_))
            · intro k _
              have hle : cap.omega k ≤ 0 := by
                rw [← hω]
                exact hdec.antitone (Nat.zero_le k.1)
              exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hle (hterm_pos k).le)
            · have hlt : cap.omega ⟨1, hmN⟩ < 0 := by
                rw [← hω]
                exact hdec (show (⟨0, hk_prev⟩ : Fin cap.numZones) < ⟨1, hmN⟩ by
                  simp [Fin.lt_def])
              exact neg_pos.mpr (mul_neg_of_neg_of_pos hlt (hterm_pos ⟨1, hmN⟩))
          have hzero := zonalCumFlux_numZones cap
          dsimp only [zonalCumFlux] at hzero
          have huniv :
              Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < cap.numZones) = Finset.univ := by
            ext k; simp
          rw [huniv] at hzero
          linarith
        · left
          have hk_prev2 : m - 2 < cap.numZones := Nat.lt_of_le_of_lt (Nat.sub_le m 2) hmN
          have hsum_pos : 0 < zonalCumFlux cap (m - 1) := by
            dsimp only [zonalCumFlux]
            refine Finset.sum_pos' ?_ (Exists.intro ⟨m - 2, hk_prev2⟩ (And.intro ?_ ?_))
            · intro k hk
              rw [Finset.mem_filter] at hk
              have hgt : 0 < cap.omega k := by
                rw [← hω]
                exact hdec (show k < ⟨m - 1, hk_prev⟩ from hk.2)
              exact mul_nonneg hgt.le (hterm_pos k).le
            · simp; omega
            · have hgt : 0 < cap.omega ⟨m - 2, hk_prev2⟩ := by
                rw [← hω]
                exact hdec (show (⟨m - 2, hk_prev2⟩ : Fin cap.numZones) < ⟨m - 1, hk_prev⟩ by
                  simp [Fin.lt_def]; omega)
              exact mul_pos hgt (hterm_pos ⟨m - 2, hk_prev2⟩)
          exact hsum_pos.ne'
      · exact Or.inr hω

/-- Non-vanishing differential angular velocity across any interior jump latitude `θ_{k₀}`
(`Lemma \ref{lem alpha non zero}`): there exists `μ₀ > 0` such that for all `μ ∈ (-μ₀, μ₀) \ {0}`,
`Φ̇_⋆(θ_{k₀} + μ) - Φ̇_⋆(θ_{k₀}) ≠ 0`. -/
theorem exists_zonalAngularVel_diff_ne_zero (γ : ℝ) (cap : ZonalVortexCap)
    (hmono : cap.IsMonotone γ) {k₀ : Fin (cap.numZones + 1)}
    (hk₀_zero : k₀ ≠ 0) (hk₀_last : k₀ ≠ Fin.last cap.numZones) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo (-μ₀) μ₀, μ ≠ 0 →
      zonalAngularVel γ cap (cap.theta k₀ + μ) - zonalAngularVel γ cap (cap.theta k₀) ≠ 0 := by
  have hk₀_pos : 1 ≤ k₀.1 := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hk₀_zero (Fin.ext h))
  have hk₀_lt : k₀.1 < cap.numZones := Fin.lt_last_iff_ne_last.mpr hk₀_last
  let θ₀ : ℝ := cap.theta k₀
  have hθ₀_mem : θ₀ ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨cap.theta_pos_of_ne_zero hk₀_zero, cap.theta_lt_pi_of_ne_last hk₀_last⟩
  have hsin₀ : Real.sin θ₀ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ₀_mem).ne'
  let k_pos : Fin cap.numZones := ⟨k₀.1, hk₀_lt⟩
  let k_neg : Fin cap.numZones := ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k₀.1 1) hk₀_lt⟩
  have hcast_pos : k_pos.castSucc = k₀ := Fin.ext rfl
  have hsucc_neg : k_neg.succ = k₀ := Fin.ext (Nat.sub_add_cancel hk₀_pos)
  have hang0 : zonalAngularVel γ cap θ₀ = zonalCumFlux cap k₀.1 / Real.sin θ₀ ^ 2 + γ := by
    rw [zonalAngularVel_def, zonalStreamDeriv_def]
    have hfl : zonalFlux cap θ₀ = zonalCumFlux cap k₀.1 := by
      have h := zonalFlux_eq_of_mem_Ico cap k_pos (by rw [hcast_pos])
        (by rw [← hcast_pos]; exact cap.strictMono_theta (Fin.castSucc_lt_succ (i := k_pos)))
      rw [hcast_pos, sub_self, mul_zero, add_zero] at h
      rw [h]
      have hs_eq :
          Finset.univ.filter (fun k : Fin cap.numZones ↦ k < k_pos) =
          Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < k₀.1) := by
        ext k; simp [Fin.lt_def, k_pos]
      dsimp only [zonalCumFlux]
      rw [hs_eq]
    rw [hfl]
    field_simp [hsin₀]
  obtain ⟨hne_pos, hne_neg⟩ := monotone_flux_omega_ne_zero cap hmono hk₀_pos hk₀_lt
  have hcum_rel :
      zonalCumFlux cap k₀.1 =
      zonalCumFlux cap (k₀.1 - 1) +
        cap.omega k_neg * (Real.cos (cap.theta k_neg.castSucc) - Real.cos θ₀) := by
    have h := zonalCumFlux_succ cap (Nat.lt_of_le_of_lt (Nat.sub_le k₀.1 1) hk₀_lt)
    have heq1 : k₀.1 - 1 + 1 = k₀.1 := Nat.sub_add_cancel hk₀_pos
    have htheta_eq : cap.theta ⟨k₀.1 - 1 + 1, Nat.succ_lt_succ
        (Nat.lt_of_le_of_lt (Nat.sub_le k₀.1 1) hk₀_lt)⟩ = θ₀ := by
      dsimp only [θ₀]
      congr 1
    calc
      zonalCumFlux cap k₀.1 = zonalCumFlux cap (k₀.1 - 1 + 1) := by rw [heq1]
      _ = zonalCumFlux cap (k₀.1 - 1) +
            cap.omega k_neg * (Real.cos (cap.theta k_neg.castSucc) - Real.cos θ₀) := by
          rw [h, htheta_eq]
          rfl
  have hne_neg' : zonalCumFlux cap k₀.1 ≠ 0 ∨ cap.omega k_neg ≠ 0 := by
    by_cases hω : cap.omega k_neg = 0
    · left
      rw [hcum_rel, hω, zero_mul, add_zero]
      rcases hne_neg with hC | hΩ
      · exact hC
      · exact absurd hω hΩ
    · exact Or.inr hω
  obtain ⟨δ_pos, hδ_pos_gt, hshear_pos⟩ :=
    exists_shearDiff_ne_zero (C := zonalCumFlux cap k₀.1) (Ω := cap.omega k_pos) hθ₀_mem hne_pos
  obtain ⟨δ_neg, hδ_neg_gt, hshear_neg⟩ :=
    exists_shearDiff_ne_zero (C := zonalCumFlux cap k₀.1) (Ω := cap.omega k_neg) hθ₀_mem hne_neg'
  let gap_pos : ℝ := cap.theta k_pos.succ - θ₀
  let gap_neg : ℝ := θ₀ - cap.theta k_neg.castSucc
  have hgap_pos : 0 < gap_pos := by
    dsimp only [gap_pos, θ₀]
    rw [← hcast_pos]
    exact sub_pos.mpr (cap.strictMono_theta (Fin.castSucc_lt_succ (i := k_pos)))
  have hgap_neg : 0 < gap_neg := by
    dsimp only [gap_neg, θ₀]
    rw [← hsucc_neg]
    exact sub_pos.mpr (cap.strictMono_theta (Fin.castSucc_lt_succ (i := k_neg)))
  let μ₀ : ℝ := min (min δ_pos δ_neg) (min gap_pos gap_neg)
  have hμ₀_pos : 0 < μ₀ :=
    lt_min (lt_min hδ_pos_gt hδ_neg_gt) (lt_min hgap_pos hgap_neg)
  refine ⟨μ₀, hμ₀_pos, fun μ hμ hμ_ne ↦ ?_⟩
  have hμ_δpos : μ ∈ Ioo (-δ_pos) δ_pos := by
    have hle : μ₀ ≤ δ_pos := le_trans (min_le_left _ _) (min_le_left _ _)
    exact ⟨lt_of_le_of_lt (neg_le_neg hle) hμ.1, lt_of_lt_of_le hμ.2 hle⟩
  have hμ_δneg : μ ∈ Ioo (-δ_neg) δ_neg := by
    have hle : μ₀ ≤ δ_neg := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨lt_of_le_of_lt (neg_le_neg hle) hμ.1, lt_of_lt_of_le hμ.2 hle⟩
  rcases lt_or_gt_of_ne hμ_ne with hneg | hpos
  · have hμ_gap : -gap_neg < μ := by
      have hle : μ₀ ≤ gap_neg := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [hμ.1]
    have hmem_Ico :
        cap.theta k_neg.castSucc < θ₀ + μ ∧ θ₀ + μ < cap.theta k_neg.succ := by
      rw [hsucc_neg]
      exact ⟨by dsimp only [gap_neg] at hμ_gap; linarith, by linarith⟩
    have hsin_μ : Real.sin (θ₀ + μ) ≠ 0 := by
      have h0_le : 0 ≤ cap.theta k_neg.castSucc := by
        rw [← cap.theta_zero]; exact cap.strictMono_theta.monotone (Fin.zero_le _)
      have h_le_pi : cap.theta k_neg.succ ≤ Real.pi := by
        rw [← cap.theta_last]; exact cap.strictMono_theta.monotone (Fin.le_last _)
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt h0_le hmem_Ico.1)
        (lt_of_lt_of_le hmem_Ico.2 h_le_pi)).ne'
    have hang_μ :
        zonalAngularVel γ cap (θ₀ + μ) =
        (zonalCumFlux cap k₀.1 +
          cap.omega k_neg * (Real.cos θ₀ - Real.cos (θ₀ + μ))) /
          Real.sin (θ₀ + μ) ^ 2 + γ := by
      rw [zonalAngularVel_def, zonalStreamDeriv_def]
      rw [zonalFlux_eq_of_mem_Ico cap k_neg hmem_Ico.1.le hmem_Ico.2]
      have hs_eq :
          Finset.univ.filter (fun k : Fin cap.numZones ↦ k < k_neg) =
          Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < k₀.1 - 1) := by
        ext k; simp [Fin.lt_def, k_neg]
      dsimp only [zonalCumFlux] at hcum_rel ⊢
      rw [hs_eq, hcum_rel]
      have hlin :
          ∑ x ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < k₀.1 - 1),
            cap.omega x * (Real.cos (cap.theta x.castSucc) - Real.cos (cap.theta x.succ)) +
          cap.omega k_neg * (Real.cos (cap.theta k_neg.castSucc) - Real.cos (θ₀ + μ)) =
          (∑ x ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < k₀.1 - 1),
            cap.omega x * (Real.cos (cap.theta x.castSucc) - Real.cos (cap.theta x.succ)) +
          cap.omega k_neg * (Real.cos (cap.theta k_neg.castSucc) - Real.cos θ₀)) +
          cap.omega k_neg * (Real.cos θ₀ - Real.cos (θ₀ + μ)) := by ring
      rw [hlin]
      field_simp [hsin_μ]
    have heq_shear :
        zonalAngularVel γ cap (θ₀ + μ) - zonalAngularVel γ cap θ₀ =
        shearDiff (zonalCumFlux cap k₀.1) (cap.omega k_neg) θ₀ μ := by
      rw [hang_μ, hang0]
      dsimp only [shearDiff]
      field_simp [hsin_μ, hsin₀]
      ring
    rw [heq_shear]
    exact hshear_neg μ hμ_δneg hμ_ne
  · have hμ_gap : μ < gap_pos := by
      have hle : μ₀ ≤ gap_pos := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hμ.2]
    have hmem_Ico :
        cap.theta k_pos.castSucc ≤ θ₀ + μ ∧ θ₀ + μ < cap.theta k_pos.succ := by
      rw [hcast_pos]
      exact ⟨by linarith, by dsimp only [gap_pos] at hμ_gap; linarith⟩
    have hsin_μ : Real.sin (θ₀ + μ) ≠ 0 := by
      have h_le_pi : cap.theta k_pos.succ ≤ Real.pi := by
        rw [← cap.theta_last]; exact cap.strictMono_theta.monotone (Fin.le_last _)
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀_mem.1])
        (lt_of_lt_of_le hmem_Ico.2 h_le_pi)).ne'
    have hang_μ :
        zonalAngularVel γ cap (θ₀ + μ) =
        (zonalCumFlux cap k₀.1 +
          cap.omega k_pos * (Real.cos θ₀ - Real.cos (θ₀ + μ))) /
          Real.sin (θ₀ + μ) ^ 2 + γ := by
      rw [zonalAngularVel_def, zonalStreamDeriv_def]
      rw [zonalFlux_eq_of_mem_Ico cap k_pos hmem_Ico.1 hmem_Ico.2, hcast_pos]
      have hs_eq :
          Finset.univ.filter (fun k : Fin cap.numZones ↦ k < k_pos) =
          Finset.univ.filter (fun k : Fin cap.numZones ↦ k.1 < k₀.1) := by
        ext k; simp [Fin.lt_def, k_pos]
      dsimp only [zonalCumFlux, θ₀]
      rw [hs_eq]
      field_simp [hsin_μ]
    have heq_shear :
        zonalAngularVel γ cap (θ₀ + μ) - zonalAngularVel γ cap θ₀ =
        shearDiff (zonalCumFlux cap k₀.1) (cap.omega k_pos) θ₀ μ := by
      rw [hang_μ, hang0]
      dsimp only [shearDiff]
      field_simp [hsin_μ, hsin₀]
      ring
    rw [heq_shear]
    exact hshear_pos μ hμ_δpos hμ_ne

/-! ### 2. Spherical Arc Length and Linear-in-Time Filamentation
(`Proposition \ref{prop length}`, `Theorem \ref{thm filamentation}`) -/

/-- Arc length `∫_0^1 ‖γ'(s)‖ ds` of a parametrized curve `γ : ℝ → UnitSphere2` on `[0, 1]`. -/
@[expose] def sphereCurveLength (η : ℝ → UnitSphere2) : ℝ :=
  ∫ s in (0 : ℝ)..1, ‖deriv (fun r ↦ (η r : EuclideanSpace ℝ (Fin 3))) s‖

theorem sphereCurveLength_def (η : ℝ → UnitSphere2) :
    sphereCurveLength η =
      ∫ s in (0 : ℝ)..1, ‖deriv (fun r ↦ (η r : EuclideanSpace ℝ (Fin 3))) s‖ := rfl

private lemma sphereChart1_arccos_of_polar_fil {y : UnitSphere2} {φ : ℝ}
    (hpol : horizComplex y = ↑‖horizComplex y‖ * Complex.exp (↑φ * Complex.I)) :
    y = sphereChart1 (Real.arccos ((y : EuclideanSpace ℝ (Fin 3)) 2)) φ := by
  have hy_sq := unitSphere2_coord_sq_sum y
  have hz_le : (y : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 := by
    nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 1),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 2 - 1)]
  have hz_ge : -1 ≤ (y : EuclideanSpace ℝ (Fin 3)) 2 := by
    nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 1),
      sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 2 + 1)]
  have hhc :
      horizComplex y =
        horizComplex (sphereChart1 (Real.arccos ((y : EuclideanSpace ℝ (Fin 3)) 2)) φ) := by
    rw [hpol, norm_horizComplex_eq_sin_arccos, horizComplex_sphereChart1]
  apply Subtype.ext; ext i; fin_cases i
  · exact congrArg Complex.re hhc
  · exact congrArg Complex.im hhc
  · simp [sphereChart1_coe_two, Real.cos_arccos hz_ge hz_le]

private lemma continuous_horizComplex_fil : Continuous horizComplex := by
  have hrew : horizComplex = fun y : UnitSphere2 ↦
      (↑((y : EuclideanSpace ℝ (Fin 3)) 0) : ℂ) +
        (↑((y : EuclideanSpace ℝ (Fin 3)) 1) : ℂ) * Complex.I := by
    ext y; apply Complex.ext <;> simp
  rw [hrew]; fun_prop

/-- Shared homotopy angle-lifting and longitudinal confinement step on a sub-arc `[u, v]` whose
initial colatitudes lie in `[θ_min, θ_max] ⊂ (0, π)`. -/
private lemma exists_confined_homotopy_lift {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ)
    {θ_min θ_max : ℝ} (hmin : 0 < θ_min) (hminmax : θ_min < θ_max) (hmax : θ_max < Real.pi)
    {T M : ℝ} (hT : 1 ≤ T) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (sol : VortexCapSolution γ) {u v : ℝ}, u ≤ v → ∀ (γ₀ : ℝ → UnitSphere2),
      ContinuousOn γ₀ (Icc u v) →
      (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ →
      (∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) →
      (∀ s ∈ Icc u v, Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2) ∈ Icc θ_min θ_max) →
      ∃ Φ : ℝ → ℝ → ℝ,
        ContinuousOn (fun s ↦ Φ 0 s) (Icc u v) ∧
        ContinuousOn (fun s ↦ Φ T s) (Icc u v) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc u v,
          sol.flow t (γ₀ s) =
            sphereChart1 (Real.arccos ((sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)) 2))
              (Φ t s)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc u v,
          min (Real.sin θ_min) (Real.sin θ_max) / 2 ≤
            Real.sin (Real.arccos ((sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)) 2))) ∧
        (∀ s ∈ Icc u v,
          |Φ T s - (zonalAngularVel γ cap
            (Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2)) * T + Φ 0 s)| ≤ η) := by
  let m : ℝ := min (Real.sin θ_min) (Real.sin θ_max)
  have hm_pos : 0 < m :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi hmin (lt_trans hminmax hmax))
      (Real.sin_pos_of_pos_of_lt_pi (lt_trans hmin hminmax) hmax)
  obtain ⟨ξ₀, hξ₀_pos, hconf⟩ :=
    flow_confinement_unique_lift hmono hM zero_lt_one hmin hminmax hmax
  let ξ : ℝ := min (min (η * m ^ 2) (m / 2)) ξ₀
  have hξ_pos : 0 < ξ :=
    lt_min (lt_min (by positivity) (half_pos hm_pos)) hξ₀_pos
  have hξ_le_ξ₀ : ξ ≤ ξ₀ := min_le_right _ _
  have hξ_le_m2 : ξ ≤ m / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hξ_div_m2 : ξ / m ^ 2 ≤ η := by
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hconf hT hξ_pos hξ_le_ξ₀
  refine ⟨δ₂, hδ₂_pos, fun sol {u v} huv γ₀ hγ₀_cont hinit hinit_bdd hg_in ↦ ?_⟩
  have hT_nonneg : 0 ≤ T := le_trans zero_le_one hT
  have hsin_ge : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc u v,
      m / 2 ≤ Real.sin (Real.arccos ((sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)) 2)) := by
    intro t ht s hs
    have hx_chart : γ₀ s =
        sphereChart1 (Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2))
          (Complex.arg (horizComplex (γ₀ s))) :=
      sphereChart1_arccos_of_polar_fil (Complex.norm_mul_exp_arg_mul_I _).symm
    obtain ⟨_, _, _, _, _, hbd, _⟩ := hδ₂ sol hinit hinit_bdd hx_chart (hg_in s hs)
    have hsin_init : m ≤ Real.sin (Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2)) :=
      sin_ge_min_endpoints hmin hmax (hg_in s hs)
    have hlip := Real.lipschitzWith_sin.dist_le_mul
      (Real.arccos ((sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)) 2))
      (Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
    have hab := abs_le.mp hlip
    linarith [hab.1, (hbd t ht).1, hξ_le_m2]
  let W : ℝ → ℝ → ℂ := fun t s ↦ horizComplex (sol.flow t (γ₀ s))
  have hW_cont : ContinuousOn (Function.uncurry W) (Icc (0 : ℝ) T ×ˢ Icc u v) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, γ₀ p.2)) (Icc (0 : ℝ) T ×ˢ Icc u v) :=
      continuousOn_fst.prodMk (hγ₀_cont.comp continuousOn_snd fun _ hp ↦ hp.2)
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, γ₀ p.2)) (Icc (0 : ℝ) T ×ˢ Icc u v)
        (Ici (0 : ℝ) ×ˢ univ) := fun _ hp ↦ ⟨hp.1.1, trivial⟩
    exact continuous_horizComplex_fil.comp_continuousOn
      (sol.continuousOn_flow.comp hmap hmaps)
  have hW_ne : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc u v, W t s ≠ 0 := by
    intro t ht s hs
    rw [← norm_pos_iff]
    dsimp only [W]
    rw [norm_horizComplex_eq_sin_arccos]
    exact lt_of_lt_of_le (half_pos hm_pos) (hsin_ge t ht s hs)
  obtain ⟨Φ, hΦ_t, hΦ_0, hΦ_T, hΦ_pol⟩ :=
    exists_homotopy_angleLift hT_nonneg huv hW_cont hW_ne
  have hΦ_lift : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc u v,
      sol.flow t (γ₀ s) =
        sphereChart1 (Real.arccos ((sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)) 2)) (Φ t s) :=
    fun t ht s hs ↦ sphereChart1_arccos_of_polar_fil (hΦ_pol t ht s hs)
  refine ⟨Φ, hΦ_0, hΦ_T, hΦ_lift, hsin_ge, fun s hs ↦ ?_⟩
  have hx_chart : γ₀ s =
      sphereChart1 (Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2)) (Φ 0 s) := by
    have h0 := hΦ_lift 0 ⟨le_rfl, hT_nonneg⟩ s hs
    rwa [sol.flow_zero] at h0
  obtain ⟨_, _, _, _, _, _, huniq⟩ := hδ₂ sol hinit hinit_bdd hx_chart (hg_in s hs)
  have hbound_s := (huniq (fun t ↦ Φ t s) (hΦ_t s hs) rfl (fun t ht ↦ hΦ_lift t ht s hs)).2
  exact le_trans (hbound_s T ⟨hT_nonneg, le_rfl⟩) hξ_div_m2

private lemma exists_band_shear_params {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ)
    {k₀ : Fin (cap.numZones + 1)} (hk₀_zero : k₀ ≠ 0) (hk₀_last : k₀ ≠ Fin.last cap.numZones) :
    ∃ μ₀ > 0, ∀ {μ : ℝ}, μ ∈ Ioo (-μ₀) μ₀ → μ ≠ 0 →
      0 < cap.theta k₀ - |μ| ∧
      cap.theta k₀ - |μ| < cap.theta k₀ + |μ| ∧
      cap.theta k₀ + |μ| < Real.pi ∧
      0 < min (Real.sin (cap.theta k₀ - |μ|)) (Real.sin (cap.theta k₀ + |μ|)) ∧
      zonalAngularVel γ cap (cap.theta k₀ + μ) - zonalAngularVel γ cap (cap.theta k₀) ≠ 0 := by
  have hθ₀_pos : 0 < cap.theta k₀ := cap.theta_pos_of_ne_zero hk₀_zero
  have hθ₀_lt_pi : cap.theta k₀ < Real.pi := cap.theta_lt_pi_of_ne_last hk₀_last
  obtain ⟨μ₀_lem, hμ₀_lem_pos, hα_ne⟩ :=
    exists_zonalAngularVel_diff_ne_zero γ cap hmono hk₀_zero hk₀_last
  let μ₀ : ℝ := min μ₀_lem (min (cap.theta k₀ / 2) ((Real.pi - cap.theta k₀) / 2))
  refine ⟨μ₀, lt_min hμ₀_lem_pos (lt_min (half_pos hθ₀_pos) (half_pos (sub_pos.mpr hθ₀_lt_pi))),
    fun {μ} hμ hμ_ne ↦ ?_⟩
  have hμ_abs : |μ| < μ₀ := abs_lt.mpr hμ
  have hμ_lem : μ ∈ Ioo (-μ₀_lem) μ₀_lem := abs_lt.mp (lt_of_lt_of_le hμ_abs (min_le_left _ _))
  have hμ_h1 : |μ| < cap.theta k₀ / 2 :=
    lt_of_lt_of_le hμ_abs (le_trans (min_le_right _ _) (min_le_left _ _))
  have hμ_h2 : |μ| < (Real.pi - cap.theta k₀) / 2 :=
    lt_of_lt_of_le hμ_abs (le_trans (min_le_right _ _) (min_le_right _ _))
  have hmin : 0 < cap.theta k₀ - |μ| := by linarith
  have hmax : cap.theta k₀ + |μ| < Real.pi := by linarith
  have hminmax : cap.theta k₀ - |μ| < cap.theta k₀ + |μ| := by linarith [abs_pos.mpr hμ_ne]
  exact ⟨hmin, hminmax, hmax,
    lt_min (Real.sin_pos_of_pos_of_lt_pi hmin (lt_trans hminmax hmax))
      (Real.sin_pos_of_pos_of_lt_pi (lt_trans hmin hminmax) hmax),
    hα_ne μ hμ_lem hμ_ne⟩

/-- Unconditional two-time rectifiable arc-length lower bound across a single interior jump
latitude `θ_{k₀}`: for any continuous curve `γ₀` on `[0, 1]` meeting latitudes `θ_{k₀}` and
`θ_{k₀} + μ`, `max (eVariationOn γ₀ [0, 1]) (eVariationOn (φ_T ∘ γ₀) [0, 1]) ≥ κ (T - T₀)`. -/
theorem filamentation_max_length_lower_bound {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ)
    {k₀ : Fin (cap.numZones + 1)} (hk₀_zero : k₀ ≠ 0) (hk₀_last : k₀ ≠ Fin.last cap.numZones) :
    ∃ μ₀ > 0, ∀ {μ : ℝ}, μ ∈ Set.Ioo (-μ₀) μ₀ → μ ≠ 0 →
      ∃ κ > 0, ∃ T₀ > 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {M : ℝ}, 1 ≤ M →
        ∃ δ_bar > 0, ∀ (sol : VortexCapSolution γ) (γ₀ : ℝ → UnitSphere2),
          ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
          (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ_bar →
          (∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) →
          (∃ s₀ ∈ Set.Icc (0 : ℝ) 1,
            Real.arccos ((γ₀ s₀ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀) →
          (∃ s₁ ∈ Set.Icc (0 : ℝ) 1,
            Real.arccos ((γ₀ s₁ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ + μ) →
          ENNReal.ofReal (κ * (T - T₀)) ≤
            max
              (eVariationOn (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) (Set.Icc (0 : ℝ) 1))
              (eVariationOn (fun s ↦ (sol.flow T (γ₀ s) : EuclideanSpace ℝ (Fin 3)))
                (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨μ₀, hμ₀_pos, hparams⟩ := exists_band_shear_params hmono hk₀_zero hk₀_last
  refine ⟨μ₀, hμ₀_pos, fun {μ} hμ hμ_ne ↦ ?_⟩
  obtain ⟨hmin, hminmax, hmax, hm_pos, hα⟩ := hparams hμ hμ_ne
  let θ_min : ℝ := cap.theta k₀ - |μ|
  let θ_max : ℝ := cap.theta k₀ + |μ|
  let m : ℝ := min (Real.sin θ_min) (Real.sin θ_max)
  let β : ℝ := m / 2
  have hβ_pos : 0 < β := half_pos hm_pos
  let α : ℝ := zonalAngularVel γ cap (cap.theta k₀ + μ) - zonalAngularVel γ cap (cap.theta k₀)
  have hα_abs_pos : 0 < |α| := abs_pos.mpr hα
  let κ : ℝ := β * |α| / 2
  let T₀ : ℝ := max 1 (|μ| / |α|)
  refine ⟨κ, by dsimp only [κ]; positivity, T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {T} hT_ge {M} hM ↦ ?_⟩
  have hT_ge_one : 1 ≤ T := le_trans (le_max_left _ _) hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge_one
  obtain ⟨δ_bar, hδ_pos, hδ⟩ := exists_confined_homotopy_lift hmono hmin hminmax hmax hT_ge_one hM
    (half_pos (abs_pos.mpr hμ_ne))
  refine ⟨δ_bar, hδ_pos, fun sol γ₀ hγ₀_cont hinit hinit_bdd ⟨s₀, hs₀, hg₀⟩ ⟨s₁, hs₁, hg₁⟩ ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    have hcoord : Continuous (fun y : UnitSphere2 ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) := by
      fun_prop
    exact Real.continuous_arccos.comp_continuousOn (hcoord.comp_continuousOn hγ₀_cont)
  obtain ⟨u, v, hu, hv, huv, hend, hband⟩ :=
    exists_subinterval_in_band hg_cont hμ_ne hs₀ hs₁ hg₀ hg₁
  have hsub_uv : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
  have hg_in : ∀ s ∈ Icc u v, g s ∈ Icc θ_min θ_max := by
    intro s hs
    have hb := abs_le.mp (hband s hs)
    exact ⟨by dsimp only [θ_min]; linarith, by dsimp only [θ_max]; linarith⟩
  obtain ⟨Φ, hΦ_0, hΦ_T, hΦ_lift, hsin_ge, hlong_bd⟩ :=
    hδ sol huv.le γ₀ (hγ₀_cont.mono hsub_uv) hinit hinit_bdd hg_in
  have hu_mem : u ∈ Icc u v := left_mem_Icc.mpr huv.le
  have hv_mem : v ∈ Icc u v := right_mem_Icc.mpr huv.le
  let ω_diff : ℝ := zonalAngularVel γ cap (g v) - zonalAngularVel γ cap (g u)
  have hω_abs : |ω_diff| = |α| := by
    rcases hend with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩
    · dsimp only [ω_diff, α]; rw [hgu, hgv]
    · dsimp only [ω_diff, α]; rw [hgu, hgv, ← abs_neg]; congr 1; ring
  have herr : |((Φ T v - Φ T u) - (Φ 0 v - Φ 0 u)) - ω_diff * T| ≤ |μ| := by
    have hid : ((Φ T v - Φ T u) - (Φ 0 v - Φ 0 u)) - ω_diff * T =
        (Φ T v - (zonalAngularVel γ cap (g v) * T + Φ 0 v)) -
          (Φ T u - (zonalAngularVel γ cap (g u) * T + Φ 0 u)) := by dsimp only [ω_diff]; ring
    rw [hid]
    exact (abs_sub _ _).trans ((add_le_add (hlong_bd v hv_mem) (hlong_bd u hu_mem)).trans
      (add_halves _).le)
  have hT₀_mul : |μ| ≤ |α| * T₀ := by
    linarith [(div_le_iff₀ hα_abs_pos).mp (le_max_right (1 : ℝ) (|μ| / |α|))]
  have hmax_angle : (|α| / 2) * (T - T₀) ≤ max |Φ 0 v - Φ 0 u| |Φ T v - Φ T u| := by
    have htri1 := abs_sub_abs_le_abs_sub (ω_diff * T) ((Φ T v - Φ T u) - (Φ 0 v - Φ 0 u))
    rw [abs_sub_comm (ω_diff * T), abs_mul, hω_abs, abs_of_pos hT_pos] at htri1
    linarith [abs_sub (Φ T v - Φ T u) (Φ 0 v - Φ 0 u),
      le_max_left |Φ 0 v - Φ 0 u| |Φ T v - Φ T u|, le_max_right |Φ 0 v - Φ 0 u| |Φ T v - Φ T u|]
  have hvar0 : ENNReal.ofReal (β * |Φ 0 v - Φ 0 u|) ≤
      eVariationOn (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1) :=
    (eVariationOn_sphereChart1_ge huv.le hβ_pos.le hΦ_0
      (fun s hs ↦ by have h := hΦ_lift 0 ⟨le_rfl, hT_pos.le⟩ s hs; rwa [sol.flow_zero] at h)
      (fun s hs ↦ by have h := hsin_ge 0 ⟨le_rfl, hT_pos.le⟩ s hs; rwa [sol.flow_zero] at h)).trans
      (eVariationOn.mono _ hsub_uv)
  have hvarT : ENNReal.ofReal (β * |Φ T v - Φ T u|) ≤
      eVariationOn (fun s ↦ (sol.flow T (γ₀ s) : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1) :=
    (eVariationOn_sphereChart1_ge huv.le hβ_pos.le hΦ_T
      (fun s hs ↦ hΦ_lift T ⟨hT_pos.le, le_rfl⟩ s hs)
      (fun s hs ↦ hsin_ge T ⟨hT_pos.le, le_rfl⟩ s hs)).trans (eVariationOn.mono _ hsub_uv)
  have hreal_bound : κ * (T - T₀) ≤ max (β * |Φ 0 v - Φ 0 u|) (β * |Φ T v - Φ T u|) := by
    rw [← mul_max_of_nonneg _ _ hβ_pos.le]
    exact (show κ * (T - T₀) = β * ((|α| / 2) * (T - T₀)) by dsimp only [κ]; ring).le.trans
      (mul_le_mul_of_nonneg_left hmax_angle hβ_pos.le)
  calc
    ENNReal.ofReal (κ * (T - T₀))
      ≤ ENNReal.ofReal (max (β * |Φ 0 v - Φ 0 u|) (β * |Φ T v - Φ T u|)) :=
        ENNReal.ofReal_le_ofReal hreal_bound
    _ = max (ENNReal.ofReal (β * |Φ 0 v - Φ 0 u|)) (ENNReal.ofReal (β * |Φ T v - Φ T u|)) := by
        rcases le_total (β * |Φ 0 v - Φ 0 u|) (β * |Φ T v - Φ T u|) with h | h
        · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
        · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]
    _ ≤ max (eVariationOn (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1))
          (eVariationOn (fun s ↦ (sol.flow T (γ₀ s) : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1)) :=
        max_le_max hvar0 hvarT

/-- Unconditional single-time interface stretching lower bound (`Proposition \ref{prop length}`):
given a monotone zonal cap `cap` and an interior jump index `k₀ ∈ {1, ..., N - 1}`, there exists
`μ₀ > 0` such that for every `μ ∈ (-μ₀, μ₀) \ {0}`, there exist `κ > 0` and `T₀ > 0` such that
for every `T ≥ T₀` and `M ≥ 1`, there exists `δ̄ > 0` such that any continuous initial interface
`γ₀` confined to `[θ_{k₀} - |μ|, θ_{k₀} + |μ|]` connecting `θ_{k₀}` to `θ_{k₀} + μ` with initial
longitudinal span `|Φ₀(1) - Φ₀(0)| ≤ 2π` satisfies
`eVariationOn (φ_T ∘ γ₀) [0, 1] ≥ κ (T - T₀)`. -/
theorem filamentation_length_lower_bound {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ)
    {k₀ : Fin (cap.numZones + 1)} (hk₀_zero : k₀ ≠ 0) (hk₀_last : k₀ ≠ Fin.last cap.numZones) :
    ∃ μ₀ > 0, ∀ {μ : ℝ}, μ ∈ Set.Ioo (-μ₀) μ₀ → μ ≠ 0 →
      ∃ κ > 0, ∃ T₀ > 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {M : ℝ}, 1 ≤ M →
        ∃ δ_bar > 0, ∀ (sol : VortexCapSolution γ) (γ₀ : ℝ → UnitSphere2) (Φ₀ : ℝ → ℝ),
          ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
          ContinuousOn Φ₀ (Set.Icc (0 : ℝ) 1) →
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            γ₀ s = sphereChart1 (Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2)) (Φ₀ s)) →
          |Φ₀ 1 - Φ₀ 0| ≤ 2 * Real.pi →
          (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ_bar →
          (∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) →
          Real.arccos ((γ₀ 0 : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ →
          Real.arccos ((γ₀ 1 : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ + μ →
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            |Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2) - cap.theta k₀| ≤ |μ|) →
          ENNReal.ofReal (κ * (T - T₀)) ≤
            eVariationOn (fun s ↦ (sol.flow T (γ₀ s) : EuclideanSpace ℝ (Fin 3)))
              (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨μ₀, hμ₀_pos, hparams⟩ := exists_band_shear_params hmono hk₀_zero hk₀_last
  refine ⟨μ₀, hμ₀_pos, fun {μ} hμ hμ_ne ↦ ?_⟩
  obtain ⟨hmin, hminmax, hmax, hm_pos, hα⟩ := hparams hμ hμ_ne
  let θ_min : ℝ := cap.theta k₀ - |μ|
  let θ_max : ℝ := cap.theta k₀ + |μ|
  let β : ℝ := min (Real.sin θ_min) (Real.sin θ_max) / 2
  have hβ_pos : 0 < β := half_pos hm_pos
  let α : ℝ := zonalAngularVel γ cap (cap.theta k₀ + μ) - zonalAngularVel γ cap (cap.theta k₀)
  have hα_abs_pos : 0 < |α| := abs_pos.mpr hα
  let κ : ℝ := β * |α|
  let T₀ : ℝ := max 1 ((2 * Real.pi + |μ|) / |α|)
  refine ⟨κ, mul_pos hβ_pos hα_abs_pos, T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {T} hT_ge {M} hM ↦ ?_⟩
  have hT_ge_one : 1 ≤ T := le_trans (le_max_left _ _) hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge_one
  obtain ⟨δ_bar, hδ_pos, hδ⟩ := exists_confined_homotopy_lift hmono hmin hminmax hmax hT_ge_one hM
    (half_pos (abs_pos.mpr hμ_ne))
  refine ⟨δ_bar, hδ_pos, fun sol γ₀ Φ₀ hγ₀_cont hΦ₀_cont hΦ₀_lift hΦ₀_span hinit hinit_bdd
    hg0 hg1 hband ↦ ?_⟩
  have hg_in : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2) ∈ Icc θ_min θ_max := fun s hs ↦ by
    have hb := abs_le.mp (hband s hs)
    exact ⟨by dsimp only [θ_min]; linarith, by dsimp only [θ_max]; linarith⟩
  obtain ⟨Φ, hΦ_0, hΦ_T, hΦ_lift, hsin_ge, hlong_bd⟩ :=
    hδ sol zero_le_one γ₀ hγ₀_cont hinit hinit_bdd hg_in
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hw_ne : ∀ s ∈ Icc (0 : ℝ) 1, horizComplex (γ₀ s) ≠ 0 := fun s hs ↦ by
    rw [← norm_pos_iff, norm_horizComplex_eq_sin_arccos]
    exact lt_of_lt_of_le hm_pos (sin_ge_min_endpoints hmin hmax (hg_in s hs))
  have hpol_Φ0 : ∀ s ∈ Icc (0 : ℝ) 1,
      horizComplex (γ₀ s) = ↑‖horizComplex (γ₀ s)‖ * Complex.exp (↑(Φ 0 s) * Complex.I) := by
    intro s hs
    have h := hΦ_lift 0 ⟨le_rfl, hT_pos.le⟩ s hs; rw [sol.flow_zero] at h
    rw [norm_horizComplex_eq_sin_arccos]; conv_lhs => rw [h]; exact horizComplex_sphereChart1 _ _
  have hpol_init : ∀ s ∈ Icc (0 : ℝ) 1,
      horizComplex (γ₀ s) = ↑‖horizComplex (γ₀ s)‖ * Complex.exp (↑(Φ₀ s) * Complex.I) := by
    intro s hs
    rw [norm_horizComplex_eq_sin_arccos]; conv_lhs => rw [hΦ₀_lift s hs]
    exact horizComplex_sphereChart1 _ _
  have hexp_shift : Complex.exp (↑(Φ 0 0 - Φ₀ 0) * Complex.I) = 1 := by
    have hnorm0 : (↑‖horizComplex (γ₀ 0)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne 0 h0_mem))
    have hexp0 := mul_left_cancel₀ hnorm0 ((hpol_Φ0 0 h0_mem).symm.trans (hpol_init 0 h0_mem))
    have harg : (↑(Φ 0 0 - Φ₀ 0) : ℂ) * Complex.I =
        ↑(Φ 0 0) * Complex.I - ↑(Φ₀ 0) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_sub, hexp0, div_self (Complex.exp_ne_zero _)]
  have hshift_eq : ∀ s ∈ Icc (0 : ℝ) 1, Φ 0 s = Φ₀ s + (Φ 0 0 - Φ₀ 0) :=
    angleLift_unique hw_ne hΦ_0 (hΦ₀_cont.add continuousOn_const) (by ring) hpol_Φ0 fun s hs ↦ by
      have harg : (↑(Φ₀ s + (Φ 0 0 - Φ₀ 0)) : ℂ) * Complex.I =
          ↑(Φ₀ s) * Complex.I + ↑(Φ 0 0 - Φ₀ 0) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, hexp_shift, mul_one]; exact hpol_init s hs
  have hspan : |Φ 0 1 - Φ 0 0| ≤ 2 * Real.pi := by
    rwa [show Φ 0 1 - Φ 0 0 = Φ₀ 1 - Φ₀ 0 by linarith [hshift_eq 1 h1_mem]]
  have hΦ0_err : |Φ T 0 - (zonalAngularVel γ cap (cap.theta k₀) * T + Φ 0 0)| ≤ |μ| / 2 := by
    have h := hlong_bd 0 h0_mem; rwa [hg0] at h
  have hΦ1_err : |Φ T 1 - (zonalAngularVel γ cap (cap.theta k₀ + μ) * T + Φ 0 1)| ≤ |μ| / 2 := by
    have h := hlong_bd 1 h1_mem; rwa [hg1] at h
  have hdiff_err : |(Φ T 1 - Φ T 0) - (α * T + (Φ 0 1 - Φ 0 0))| ≤ |μ| := by
    have hid : (Φ T 1 - Φ T 0) - (α * T + (Φ 0 1 - Φ 0 0)) =
        (Φ T 1 - (zonalAngularVel γ cap (cap.theta k₀ + μ) * T + Φ 0 1)) -
          (Φ T 0 - (zonalAngularVel γ cap (cap.theta k₀) * T + Φ 0 0)) := by dsimp only [α]; ring
    rw [hid]
    exact (abs_sub _ _).trans ((add_le_add hΦ1_err hΦ0_err).trans (add_halves _).le)
  have hαT₀_ge : 2 * Real.pi + |μ| ≤ |α| * T₀ := by
    linarith [(div_le_iff₀ hα_abs_pos).mp (le_max_right (1 : ℝ) ((2 * Real.pi + |μ|) / |α|))]
  have hΦ_diff_ge : |α| * (T - T₀) ≤ |Φ T 1 - Φ T 0| := by
    have htri1 := abs_sub_abs_le_abs_sub (α * T + (Φ 0 1 - Φ 0 0)) (Φ T 1 - Φ T 0)
    rw [abs_sub_comm (α * T + (Φ 0 1 - Φ 0 0))] at htri1
    have htri2 := abs_sub_abs_le_abs_sub (α * T) (-(Φ 0 1 - Φ 0 0))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hT_pos] at htri2
    linarith
  exact (ENNReal.ofReal_le_ofReal (by dsimp only [κ]; nlinarith [hβ_pos])).trans
    (eVariationOn_sphereChart1_ge zero_le_one hβ_pos.le hΦ_T
      (fun s hs ↦ hΦ_lift T ⟨hT_pos.le, le_rfl⟩ s hs)
      (fun s hs ↦ hsin_ge T ⟨hT_pos.le, le_rfl⟩ s hs))

/-- Main filamentation theorem near monotone zonal vortex caps (`Theorem \ref{thm filamentation}`):
for every monotone zonal vortex cap `cap`, there exists `μ₀ > 0` such that for every
`μ ∈ (-μ₀, μ₀) \ {0}`, there exist `κ > 0` and `T₀ > 0` such that for every `T > T₀` and `M ≥ 1`,
there exists `δ̄ > 0` such that any vortex cap solution `sol` with `‖ζ₀ - ζ_⋆‖_{L¹} < δ̄` and
`‖ζ₀‖_{L^∞} ≤ M` stretches every continuous initial curve `γ₀` meeting some interior jump latitude
`θ_{k₀}` and shifted latitude `θ_{k₀} + μ` so that
`sup_{0 ≤ t ≤ T} Length(φ_t(γ₀)) ≥ κ (T - T₀)`. -/
theorem filamentation_near_monotone_zonal_cap {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ) :
    ∃ μ₀ > 0, ∀ {μ : ℝ}, μ ∈ Set.Ioo (-μ₀) μ₀ → μ ≠ 0 →
      ∃ κ > 0, ∃ T₀ > 0, ∀ {T : ℝ}, T₀ < T → ∀ {M : ℝ}, 1 ≤ M →
        ∃ δ_bar > 0, ∀ (sol : VortexCapSolution γ) (γ₀ : ℝ → UnitSphere2),
          ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
          (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ_bar →
          (∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) →
          (∃ k₀ : Fin (cap.numZones + 1), k₀ ≠ 0 ∧ k₀ ≠ Fin.last cap.numZones ∧
            (∃ s₀ ∈ Set.Icc (0 : ℝ) 1,
              Real.arccos ((γ₀ s₀ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀) ∧
            (∃ s₁ ∈ Set.Icc (0 : ℝ) 1,
              Real.arccos ((γ₀ s₁ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ + μ)) →
          ENNReal.ofReal (κ * (T - T₀)) ≤
            ⨆ t ∈ Set.Icc (0 : ℝ) T,
              eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)))
                (Set.Icc (0 : ℝ) 1) := by
  let S : Finset (Fin (cap.numZones + 1)) :=
    Finset.univ.filter (fun k ↦ k ≠ 0 ∧ k ≠ Fin.last cap.numZones)
  have hS_ne : S.Nonempty := by
    have hN2 := cap.two_le_numZones
    refine ⟨⟨1, by omega⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.val_zero,
      Fin.val_last]
    omega
  have hSa_ne : S.attach.Nonempty := hS_ne.attach
  let Q : {k // k ∈ S} → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun k μ κ T₀ T M δ_bar ↦
    ∀ (sol : VortexCapSolution γ) (γ₀ : ℝ → UnitSphere2),
      ContinuousOn γ₀ (Icc (0 : ℝ) 1) →
      (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ_bar →
      (∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) →
      (∃ s₀ ∈ Icc (0 : ℝ) 1,
        Real.arccos ((γ₀ s₀ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k.1) →
      (∃ s₁ ∈ Icc (0 : ℝ) 1,
        Real.arccos ((γ₀ s₁ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k.1 + μ) →
      ENNReal.ofReal (κ * (T - T₀)) ≤
        max (eVariationOn (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1))
          (eVariationOn (fun s ↦ (sol.flow T (γ₀ s) : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1))
  have hstep1 : ∀ k : {k // k ∈ S},
      ∃ μ₀ > 0, ∀ {μ : ℝ}, μ ∈ Ioo (-μ₀) μ₀ → μ ≠ 0 →
        ∃ κ > 0, ∃ T₀ > 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {M : ℝ}, 1 ≤ M →
          ∃ δ_bar > 0, Q k μ κ T₀ T M δ_bar := fun ⟨k, hk⟩ ↦ by
    have hk' := (Finset.mem_filter.mp hk).2
    exact filamentation_max_length_lower_bound hmono hk'.1 hk'.2
  choose μ₀_fn hμ₀_pos hμ₀_prop using hstep1
  let μ₀ : ℝ := S.attach.inf' hSa_ne μ₀_fn
  have hμ₀_gt : 0 < μ₀ := (Finset.lt_inf'_iff hSa_ne).mpr fun k _ ↦ hμ₀_pos k
  refine ⟨μ₀, hμ₀_gt, fun {μ} hμ hμ_ne ↦ ?_⟩
  have hstep2 : ∀ k : {k // k ∈ S},
      ∃ κ > 0, ∃ T₀ > 0, ∀ {T : ℝ}, T₀ ≤ T → ∀ {M : ℝ}, 1 ≤ M →
        ∃ δ_bar > 0, Q k μ κ T₀ T M δ_bar := fun k ↦ by
    have hle : μ₀ ≤ μ₀_fn k := Finset.inf'_le μ₀_fn (Finset.mem_attach _ k)
    exact hμ₀_prop k ⟨lt_of_le_of_lt (neg_le_neg hle) hμ.1, lt_of_lt_of_le hμ.2 hle⟩ hμ_ne
  choose κ_fn hκ_pos T₀_fn hT₀_pos hT₀_prop using hstep2
  let κ : ℝ := S.attach.inf' hSa_ne κ_fn
  let T₀ : ℝ := S.attach.sup' hSa_ne T₀_fn
  have hκ_gt : 0 < κ := (Finset.lt_inf'_iff hSa_ne).mpr fun k _ ↦ hκ_pos k
  have hT₀_gt : 0 < T₀ := by
    obtain ⟨k, hk⟩ := hSa_ne
    exact lt_of_lt_of_le (hT₀_pos k) (Finset.le_sup' T₀_fn hk)
  refine ⟨κ, hκ_gt, T₀, hT₀_gt, fun {T} hT_gt {M} hM ↦ ?_⟩
  have hstep3 : ∀ k : {k // k ∈ S}, ∃ δ_bar > 0, Q k μ (κ_fn k) (T₀_fn k) T M δ_bar := fun k ↦
    hT₀_prop k (le_trans (Finset.le_sup' T₀_fn (Finset.mem_attach _ k)) hT_gt.le) hM
  choose δ_fn hδ_pos hδ_prop using hstep3
  let δ_bar : ℝ := S.attach.inf' hSa_ne δ_fn
  have hδ_gt : 0 < δ_bar := (Finset.lt_inf'_iff hSa_ne).mpr fun k _ ↦ hδ_pos k
  refine ⟨δ_bar, hδ_gt, fun sol γ₀ hγ₀_cont hinit hinit_bdd ⟨k₀, hk0, hk_last, hs0, hs1⟩ ↦ ?_⟩
  let k' : {k // k ∈ S} := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk0, hk_last⟩⟩
  have hκ_le : κ ≤ κ_fn k' := Finset.inf'_le κ_fn (Finset.mem_attach _ k')
  have hT₀_le : T₀_fn k' ≤ T₀ := Finset.le_sup' T₀_fn (Finset.mem_attach _ k')
  have hδ_le : δ_bar ≤ δ_fn k' := Finset.inf'_le δ_fn (Finset.mem_attach _ k')
  have hT_nonneg : 0 ≤ T := le_trans hT₀_gt.le hT_gt.le
  have hbound_k := hδ_prop k' sol γ₀ hγ₀_cont (lt_of_lt_of_le hinit hδ_le) hinit_bdd hs0 hs1
  have hmono_real : κ * (T - T₀) ≤ κ_fn k' * (T - T₀_fn k') :=
    mul_le_mul hκ_le (by linarith) (sub_nonneg.mpr hT_gt.le) (hκ_pos k').le
  have hmax_le_iSup :
      max (eVariationOn (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1))
          (eVariationOn (fun s ↦ (sol.flow T (γ₀ s) : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1)) ≤
        ⨆ t ∈ Icc (0 : ℝ) T,
          eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1)
            := by
    refine max_le ?_ (le_biSup
      (fun t ↦ eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)))
        (Icc (0 : ℝ) 1))
      (⟨hT_nonneg, le_rfl⟩ : T ∈ Icc (0 : ℝ) T))
    have h0_eq : (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) =
        fun s ↦ (sol.flow 0 (γ₀ s) : EuclideanSpace ℝ (Fin 3)) := by ext s; simp [sol.flow_zero]
    rw [h0_eq]
    exact le_biSup
      (fun t ↦ eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)))
        (Icc (0 : ℝ) 1))
      (⟨le_rfl, hT_nonneg⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) T)
  exact (ENNReal.ofReal_le_ofReal hmono_real).trans (hbound_k.trans hmax_le_iSup)

/-! ### 3. Counterexample for `μ = 0` and Unconditional Non-Vacuity Witness -/

private def equatorialCap (γ : ℝ) : ZonalVortexCap where
  numZones := 2
  two_le_numZones := le_rfl
  theta := ![0, Real.pi / 2, Real.pi]
  theta_zero := rfl
  theta_last := rfl
  strictMono_theta := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> linarith [Real.pi_pos]
  omega := if γ ≤ 0 then ![-1, 1] else ![1, -1]
  gauss_constraint := by
    split_ifs <;> simp [Fin.sum_univ_two, Real.cos_pi_div_two]

private lemma equatorialCap_isMonotone (γ : ℝ) : (equatorialCap γ).IsMonotone γ := by
  have h2 : ∀ a b : Fin (equatorialCap γ).numZones, a < b →
      a = ⟨0, by norm_num [equatorialCap]⟩ ∧ b = ⟨1, by norm_num [equatorialCap]⟩ := by
    intro a b hab
    have ha := a.2; have hb := b.2; change a.1 < 2 at ha; change b.1 < 2 at hb
    change a.1 < b.1 at hab
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  by_cases hγ : γ ≤ 0
  · refine Or.inl ⟨hγ, fun a b hab ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := h2 a b hab
    dsimp only [equatorialCap]; simp only [hγ, ↓reduceIte]; norm_num
  · refine Or.inr ⟨le_of_not_ge hγ, fun a b hab ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := h2 a b hab
    dsimp only [equatorialCap]; simp only [hγ, ↓reduceIte]; norm_num

private lemma equatorialCap_adj_ne (γ : ℝ) :
    ∀ k : Fin (equatorialCap γ).numZones, (h : k.1 + 1 < (equatorialCap γ).numZones) →
      (equatorialCap γ).omega k ≠ (equatorialCap γ).omega ⟨k.1 + 1, h⟩ := by
  intro k hk
  change k.1 + 1 < 2 at hk
  have hk0 : k = ⟨0, by norm_num [equatorialCap]⟩ := Fin.ext (by simp; omega)
  subst hk0; dsimp only [equatorialCap]; split_ifs <;> norm_num

private lemma equatorialCap_profile_abs_le_one (γ : ℝ) (x : UnitSphere2) :
    |(equatorialCap γ).profile x| ≤ 1 := by
  set z : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hsum :
      (equatorialCap γ).profile x =
        Set.indicator (Ioc (0 : ℝ) 1)
          (fun _ ↦ (if γ ≤ 0 then (![-1, 1] : Fin 2 → ℝ) else ![1, -1]) 0) z +
        Set.indicator (Icc (-1 : ℝ) 0)
          (fun _ ↦ (if γ ≤ 0 then (![-1, 1] : Fin 2 → ℝ) else ![1, -1]) 1) z := by
    rw [ZonalVortexCap.profile_def]; change ∑ k : Fin 2, _ = _; rw [Fin.sum_univ_two]
    simp [equatorialCap, Real.cos_pi_div_two, z]
  rw [hsum]
  by_cases hz : 0 < z
  · have hnot : z ∉ Icc (-1 : ℝ) 0 := fun h ↦ by linarith [h.2]
    rw [Set.indicator_of_notMem hnot, add_zero]
    by_cases hz1 : z ≤ 1
    · rw [Set.indicator_of_mem (show z ∈ Ioc (0 : ℝ) 1 from ⟨hz, hz1⟩)]; split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem (show z ∉ Ioc (0 : ℝ) 1 from fun h ↦ hz1 h.2)]; norm_num
  · have hnot : z ∉ Ioc (0 : ℝ) 1 := fun h ↦ hz h.1
    rw [Set.indicator_of_notMem hnot, zero_add]
    by_cases hz0 : -1 ≤ z
    · rw [Set.indicator_of_mem (show z ∈ Icc (-1 : ℝ) 0 from ⟨hz0, le_of_not_gt hz⟩)]
      split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem (show z ∉ Icc (-1 : ℝ) 0 from fun h ↦ hz0 h.1)]; norm_num

/-- Genuine stationary `VortexCapSolution` counterexample for `μ = 0` at every rotation speed
`γ : ℝ` (see `Papers/arxiv_2505_12197/README.md`, `## Formalization Notes`): on the 2-zone
equatorial monotone zonal vortex cap with `θ₁ = π / 2`, the unperturbed equatorial interface
`γ₀(s) = ψ₁(π / 2, 2π s)` evolves by rigid zonal rotation with constant arc length `2π` and
`eVariationOn (φ_t ∘ γ₀) [0, 1] ≤ 2π` for all `t ≥ 0`, so
`⨆ t ∈ [0, T], eVariationOn (φ_t ∘ γ₀) [0, 1]` cannot grow linearly as `T → ∞`. -/
theorem erratum_zero_perturbation_counterexample (γ : ℝ) :
    ∃ (cap : ZonalVortexCap) (k₀ : Fin (cap.numZones + 1))
      (sol : VortexCapSolution γ) (γ₀ : ℝ → UnitSphere2),
      cap.IsMonotone γ ∧
      k₀ ≠ 0 ∧
      k₀ ≠ Fin.last cap.numZones ∧
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
      sol.absVort0 = cap.profile ∧
      (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) = 0 ∧
      (∀ x : UnitSphere2, |sol.absVort0 x| ≤ 1) ∧
      Real.arccos ((γ₀ 0 : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ ∧
      Real.arccos ((γ₀ 1 : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ + 0 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        |Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2) - cap.theta k₀| ≤ |(0 : ℝ)|) ∧
      (∀ t ≥ 0,
        eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)))
          (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (2 * Real.pi)) ∧
      (∀ t ≥ 0, sphereCurveLength (fun s ↦ sol.flow t (γ₀ s)) = 2 * Real.pi) ∧
      ∀ κ > 0, ∀ T₀ > 0, ∃ T > T₀,
        (⨆ t ∈ Set.Icc (0 : ℝ) T,
          eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3)))
            (Set.Icc (0 : ℝ) 1)) < ENNReal.ofReal (κ * (T - T₀)) := by
  let cap : ZonalVortexCap := equatorialCap γ
  let k₀ : Fin (cap.numZones + 1) := ⟨1, by dsimp only [cap, equatorialCap]; omega⟩
  let sol : VortexCapSolution γ := cap.toVortexCapSolution γ (equatorialCap_adj_ne γ)
  let γ₀ : ℝ → UnitSphere2 := fun s ↦ sphereChart1 (Real.pi / 2) (2 * Real.pi * s)
  have hpi2_mem : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hflow_eq : ∀ t s : ℝ, sol.flow t (γ₀ s) =
      sphereChart1 (Real.pi / 2) (2 * Real.pi * s + zonalAngularVel γ cap (Real.pi / 2) * t) :=
    fun t s ↦ toVortexCapSolution_flow_sphereChart1 γ cap (equatorialCap_adj_ne γ) t hpi2_mem _
  have hderiv : ∀ t s : ℝ,
      HasDerivAt (fun r ↦ (sol.flow t (γ₀ r) : EuclideanSpace ℝ (Fin 3)))
        ((2 * Real.pi) •
          unitVecPhi (2 * Real.pi * s + zonalAngularVel γ cap (Real.pi / 2) * t)) s := by
    intro t s
    have heq : (fun r ↦ (sol.flow t (γ₀ r) : EuclideanSpace ℝ (Fin 3))) = fun r ↦
        (sphereChart1 (Real.pi / 2) (2 * Real.pi * r + zonalAngularVel γ cap (Real.pi / 2) * t) :
          EuclideanSpace ℝ (Fin 3)) := funext fun r ↦ congrArg Subtype.val (hflow_eq t r)
    rw [heq]
    have hd2 : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r + zonalAngularVel γ cap (Real.pi / 2) * t)
        (2 * Real.pi) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).add_const
        (zonalAngularVel γ cap (Real.pi / 2) * t)
    simpa [Real.sin_pi_div_two] using hasDerivAt_chartCurve (hasDerivAt_const s (Real.pi / 2)) hd2
  have hγ₀_cont : ContinuousOn γ₀ (Icc (0 : ℝ) 1) := by
    have hcont_val : Continuous (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) :=
      continuous_iff_continuousAt.mpr fun s ↦ by
        have h0 := hderiv 0 s; simp only [sol.flow_zero] at h0; exact h0.continuousAt
    exact (hcont_val.subtype_mk _).continuousOn
  have habs0_eq : sol.absVort0 = cap.profile := by
    ext x; rw [VortexCapSolution.absVort0_def]
    exact toVortexCapSolution_absVort γ cap (equatorialCap_adj_ne γ) 0 x
  have harccos_eq : ∀ s : ℝ, Real.arccos ((γ₀ s : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ := by
    intro s; have hθ : cap.theta k₀ = Real.pi / 2 := rfl; rw [hθ]; simp [γ₀, sphereChart1_coe_two]
  have hnorm_deriv : ∀ t s : ℝ,
      ‖((2 * Real.pi) • unitVecPhi (2 * Real.pi * s + zonalAngularVel γ cap (Real.pi / 2) * t))‖ =
        2 * Real.pi := fun t s ↦ by
    rw [norm_smul, unitVecPhi_norm, mul_one, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  have hevar_le : ∀ t ≥ 0,
      eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1) ≤
        ENNReal.ofReal (2 * Real.pi) := by
    intro t _
    have hφ : Continuous (fun s : ℝ ↦ 2 * Real.pi * s + zonalAngularVel γ cap (Real.pi / 2) * t) :=
      (continuous_const.mul continuous_id).add continuous_const
    have hcont_f' : Continuous (fun s : ℝ ↦
        (2 * Real.pi) • unitVecPhi (2 * Real.pi * s + zonalAngularVel γ cap (Real.pi / 2) * t)) :=
      (continuous_unitVecPhi.comp hφ).const_smul (2 * Real.pi)
    calc
      eVariationOn (fun s ↦ (sol.flow t (γ₀ s) : EuclideanSpace ℝ (Fin 3))) (Icc (0 : ℝ) 1)
        ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..1,
            ‖(2 * Real.pi) •
              unitVecPhi (2 * Real.pi * s + zonalAngularVel γ cap (Real.pi / 2) * t)‖) :=
          eVariationOn_le_ofReal_integral_norm_deriv zero_le_one (fun s _ ↦ hderiv t s)
            hcont_f'.continuousOn
      _ = ENNReal.ofReal (2 * Real.pi) := by
          simp [hnorm_deriv, intervalIntegral.integral_const, smul_eq_mul]
  have hlen_eq : ∀ t ≥ 0, sphereCurveLength (fun s ↦ sol.flow t (γ₀ s)) = 2 * Real.pi := by
    intro t _; rw [sphereCurveLength_def]
    have hsp : ∀ s : ℝ, ‖deriv (fun r ↦ (sol.flow t (γ₀ r) : EuclideanSpace ℝ (Fin 3))) s‖ =
        2 * Real.pi := fun s ↦ by rw [(hderiv t s).deriv, hnorm_deriv]
    simp [hsp, intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨cap, k₀, sol, γ₀, equatorialCap_isMonotone γ,
    by simp [k₀, Fin.ext_iff], by simp [k₀, cap, equatorialCap, Fin.ext_iff],
    hγ₀_cont, habs0_eq, by simp [habs0_eq],
    fun x ↦ by rw [habs0_eq]; exact equatorialCap_profile_abs_le_one γ x,
    harccos_eq 0, by rw [add_zero]; exact harccos_eq 1,
    fun s _ ↦ by simp [harccos_eq s], hevar_le, hlen_eq, fun κ hκ T₀ hT₀ ↦ ?_⟩
  let T : ℝ := max (T₀ + 1) (T₀ + (2 * Real.pi + 1) / κ)
  have hT_gt : T₀ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hle_T : T₀ + (2 * Real.pi + 1) / κ ≤ T := le_max_right _ _
  have hκ_bound : 2 * Real.pi < κ * (T - T₀) := by
    have h := (div_le_iff₀ hκ).mp (show (2 * Real.pi + 1) / κ ≤ T - T₀ by linarith)
    linarith
  refine ⟨T, hT_gt, lt_of_le_of_lt (iSup₂_le fun t ht ↦ hevar_le t ht.1)
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hκ (sub_pos.mpr hT_gt))).mpr hκ_bound)⟩

/-- Unconditional non-vacuity witness for `Theorem \ref{thm filamentation}`
(`filamentation_near_monotone_zonal_cap`) at every rotation speed `γ : ℝ` (including `γ = 0`,
`γ = -1`, and `γ = 1`): exhibits a monotone zonal vortex cap `cap`, an interior jump index `k₀`,
a genuine stationary `VortexCapSolution γ` with `sol.absVort0 = cap.profile` and
`|sol.absVort0| ≤ 1`, and for any `μ₀ > 0`, a nonzero shift `μ ∈ (-μ₀, μ₀)` and continuous
meridian arc `γ₀` meeting `θ_{k₀}` and `θ_{k₀} + μ`. -/
theorem filamentation_theorem_nonvacuous (γ : ℝ) :
    ∃ (cap : ZonalVortexCap) (_hmono : cap.IsMonotone γ)
      (k₀ : Fin (cap.numZones + 1)) (_hk₀_zero : k₀ ≠ 0) (_hk₀_last : k₀ ≠ Fin.last cap.numZones)
      (sol : VortexCapSolution γ),
      (∀ t ≥ 0, sol.absVort t = cap.profile) ∧
      (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) = 0 ∧
      (∀ x : UnitSphere2, |sol.absVort0 x| ≤ 1) ∧
      ∀ μ₀ > 0, ∃ μ ∈ Set.Ioo (-μ₀) μ₀, μ ≠ 0 ∧
        ∃ γ₀ : ℝ → UnitSphere2,
          ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
          (∃ s₀ ∈ Set.Icc (0 : ℝ) 1,
            Real.arccos ((γ₀ s₀ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀) ∧
          (∃ s₁ ∈ Set.Icc (0 : ℝ) 1,
            Real.arccos ((γ₀ s₁ : EuclideanSpace ℝ (Fin 3)) 2) = cap.theta k₀ + μ) := by
  let cap : ZonalVortexCap := equatorialCap γ
  let k₀ : Fin (cap.numZones + 1) := ⟨1, by dsimp only [cap, equatorialCap]; omega⟩
  let sol : VortexCapSolution γ := cap.toVortexCapSolution γ (equatorialCap_adj_ne γ)
  have hstat : ∀ t ≥ 0, sol.absVort t = cap.profile := fun t _ ↦
    funext fun x ↦ toVortexCapSolution_absVort γ cap (equatorialCap_adj_ne γ) t x
  have habs0 : sol.absVort0 = cap.profile := by
    rw [VortexCapSolution.absVort0_def]; exact hstat 0 le_rfl
  refine ⟨cap, equatorialCap_isMonotone γ, k₀,
    by simp [k₀, Fin.ext_iff], by simp [k₀, cap, equatorialCap, Fin.ext_iff], sol, hstat,
    by simp [habs0], fun x ↦ by rw [habs0]; exact equatorialCap_profile_abs_le_one γ x,
    fun μ₀ hμ₀ ↦ ?_⟩
  let μ : ℝ := min (μ₀ / 2) (Real.pi / 4)
  have hμ_pos : 0 < μ := lt_min (half_pos hμ₀) (by positivity)
  have hμ_mem : μ ∈ Ioo (-μ₀) μ₀ :=
    ⟨by linarith, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hμ₀)⟩
  let γ₀ : ℝ → UnitSphere2 := fun s ↦ sphereChart1 (Real.pi / 2 + s * μ) 0
  have hγ₀_cont : ContinuousOn γ₀ (Icc (0 : ℝ) 1) := by
    have hcont_val : Continuous (fun s ↦ (γ₀ s : EuclideanSpace ℝ (Fin 3))) :=
      continuous_iff_continuousAt.mpr fun s ↦ by
        have hd1 : HasDerivAt (fun r : ℝ ↦ Real.pi / 2 + r * μ) μ s := by
          simpa using ((hasDerivAt_id s).mul_const μ).const_add (Real.pi / 2)
        exact (hasDerivAt_chartCurve hd1 (hasDerivAt_const s 0)).continuousAt
    exact (hcont_val.subtype_mk _).continuousOn
  have hk₀_eq : cap.theta k₀ = Real.pi / 2 := rfl
  have hμ_le_pi4 : μ ≤ Real.pi / 4 := min_le_right _ _
  refine ⟨μ, hμ_mem, hμ_pos.ne', γ₀, hγ₀_cont,
    ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
  · rw [hk₀_eq]; dsimp only [γ₀]
    rw [sphereChart1_coe_two, zero_mul, add_zero,
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  · rw [hk₀_eq]; dsimp only [γ₀]
    rw [sphereChart1_coe_two, one_mul,
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

end Papers.arxiv_2505_12197
