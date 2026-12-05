module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.Energy

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Singular Concentration, Exclusion of Pure Dirac States, and Radial Symmetry

This module formalizes Section 2.1 and Appendix A of the paper:
- Lemma 2.1 and Appendix A: singular-part concentration to a single Dirac delta mass via the
  spherical Möbius push-map `sphereMobiusMap` and antipodal rotation;
- Lemma 2.2: exclusion of pure Dirac delta global energy minimizers via uniform-mixtures;
- Lemma 2.3: radial symmetry and alignment of global minimizers via convex interpolation and
  characteristic functions on `ℝ^{d+1}`;
- Infimum reduction: `sInf (E '' P_sym(S^d)) = sInf (E '' P(S^d))`.

## Main declarations

* `Papers.arxiv_2512_18358.sphereMobiusMap`,
  `Papers.arxiv_2512_18358.hasDerivAt_inner_sphereMobiusMap`,
  `Papers.arxiv_2512_18358.hasDerivAt_inner_sphereMobiusMap_zero`,
  `Papers.arxiv_2512_18358.hasDerivAt_inner_barycenter_map_sphereMobiusMap_zero`,
  `Papers.arxiv_2512_18358.norm_barycenter_two_dirac_rot_sq`,
  `Papers.arxiv_2512_18358.lt_norm_barycenter_two_dirac_rot`,
  `Papers.arxiv_2512_18358.not_isGlobalEnergyMinimizer_of_singularPart_not_dirac`: Lemma 2.1
  and Appendix A.
* `Papers.arxiv_2512_18358.sphereFastDiffusionEnergy_dirac_unif_mix`,
  `Papers.arxiv_2512_18358.not_isGlobalEnergyMinimizer_dirac`: Lemma 2.2.
* `Papers.arxiv_2512_18358.IsRadiallySymmetricWRT`,
  `Papers.arxiv_2512_18358.isGlobalEnergyMinimizer_ae_eq_comp_of_fix_barycenter`,
  `Papers.arxiv_2512_18358.exists_radiallySymmetric_of_isGlobalEnergyMinimizer`,
  `Papers.arxiv_2512_18358.exists_radiallySymmetric_aligned_of_isGlobalEnergyMinimizer`,
  `Papers.arxiv_2512_18358.exists_mem_admissibleSymSet_energy_le`,
  `Papers.arxiv_2512_18358.sInf_admissibleSymSet_eq_sInf_isProbabilityMeasure`: Lemma 2.3 and
  admissible-set reduction.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  - `\label{Lemma:Dirac-delta-concentration}`,
    `\label{eqn:deriv-ip}`: `sphereMobiusMap`, `hasDerivAt_inner_sphereMobiusMap`,
    `hasDerivAt_inner_sphereMobiusMap_zero`, `hasDerivAt_inner_barycenter_map_sphereMobiusMap_zero`,
    `norm_barycenter_two_dirac_rot_sq`, `lt_norm_barycenter_two_dirac_rot`,
    `not_isGlobalEnergyMinimizer_of_singularPart_not_dirac`.
  - `\label{lem:single-delta}`: `sphereFastDiffusionEnergy_dirac_unif_mix`,
    `not_isGlobalEnergyMinimizer_dirac`.
  - `\label{lem:symmetry-steady-states}` and line 302: `IsRadiallySymmetricWRT`,
    `isGlobalEnergyMinimizer_ae_eq_comp_of_fix_barycenter`,
    `exists_radiallySymmetric_of_isGlobalEnergyMinimizer`,
    `exists_radiallySymmetric_aligned_of_isGlobalEnergyMinimizer`,
    `exists_mem_admissibleSymSet_energy_le`,
    `sInf_admissibleSymSet_eq_sInf_isProbabilityMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation3 "dS(" d ")" => (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-! ### Singular-part concentration (Lemma 2.1 and Appendix A) -/

section SingularPartConcentration

/-- Spherical push-map `f_z^t(x) = (x + t z) / ‖x + t z‖` towards `z ∈ S^d`. -/
def sphereMobiusMap (d : ℕ) (z : S(d)) (t : ℝ) (x : S(d)) : S(d) :=
  TauCeti.sphereDirection z ((x : E(d)) + t • (z : E(d)))

theorem sphereMobiusMap_def (d : ℕ) (z : S(d)) (t : ℝ) (x : S(d)) :
    sphereMobiusMap d z t x = TauCeti.sphereDirection z ((x : E(d)) + t • (z : E(d))) := by rfl

private lemma norm_add_smul_pos {d : ℕ} (z x : S(d)) {t : ℝ} (ht : |t| < 1) :
    0 < ‖(x : E(d)) + t • (z : E(d))‖ := by
  have h1 := norm_sub_norm_le (x : E(d)) (-(t • (z : E(d))))
  rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere z, mul_one] at h1; linarith

private lemma norm_sq_add_smul {d : ℕ} (z x : S(d)) (t : ℝ) :
    ‖(x : E(d)) + t • (z : E(d))‖ ^ 2 = 1 + 2 * t * inner ℝ (x : E(d)) (z : E(d)) + t ^ 2 := by
  rw [norm_add_sq_real, norm_eq_of_mem_sphere x, norm_smul, Real.norm_eq_abs,
    norm_eq_of_mem_sphere z, mul_one, sq_abs, real_inner_smul_right]; ring

/-- Derivative `d/dt ⟪f_z^t(x), z⟫ = 1 / ‖x + t z‖ - ⟪x + t z, z⟫² / ‖x + t z‖³` for `|t| < 1`. -/
theorem hasDerivAt_inner_sphereMobiusMap (d : ℕ) (z x : S(d)) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (sphereMobiusMap d z s x : E(d)) (z : E(d)))
      (1 / ‖(x : E(d)) + t • (z : E(d))‖ - inner ℝ ((x : E(d)) + t • (z : E(d))) (z : E(d)) ^ 2 /
          ‖(x : E(d)) + t • (z : E(d))‖ ^ 3) t := by
  set c : ℝ := inner ℝ (x : E(d)) (z : E(d)); let g : ℝ → ℝ := fun s ↦ 1 + 2 * s * c + s ^ 2
  have hg_eq : ∀ s, ‖(x : E(d)) + s • (z : E(d))‖ = Real.sqrt (g s) := fun s ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_add_smul]
  have hg_pos : 0 < g t := by
    have := norm_add_smul_pos z x ht; change 0 < 1 + 2 * t * c + t ^ 2
    rw [← norm_sq_add_smul]; positivity
  have hg_deriv : HasDerivAt g (2 * (c + t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * c) (2 * c) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const c
    convert ((hasDerivAt_const t (1 : ℝ)).add h1).add
      (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t) using 1
    ring
  have hsr_ne : Real.sqrt (g t) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ c + s) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_add c
  have hden : HasDerivAt (fun s ↦ Real.sqrt (g s)) ((c + t) / Real.sqrt (g t)) t := by
    convert hg_deriv.sqrt hg_pos.ne' using 1; field_simp [hsr_ne]
  have hdiv := hnum.div hden hsr_ne
  have hval : (1 * Real.sqrt (g t) - (c + t) * ((c + t) / Real.sqrt (g t))) / Real.sqrt (g t) ^ 2 =
      1 / ‖(x : E(d)) + t • (z : E(d))‖ - inner ℝ ((x : E(d)) + t • (z : E(d))) (z : E(d)) ^ 2 /
        ‖(x : E(d)) + t • (z : E(d))‖ ^ 3 := by
    have hinner_t : inner ℝ ((x : E(d)) + t • (z : E(d))) (z : E(d)) = c + t := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z,
        one_pow, mul_one]
    rw [hg_eq t, hinner_t]; field_simp [hsr_ne]
  rw [hval] at hdiv; refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
  rw [sphereMobiusMap_def,
    TauCeti.coe_sphereDirection_of_ne_zero z (norm_pos_iff.mp (norm_add_smul_pos z x hs))]
  change inner ℝ (‖(x : E(d)) + s • (z : E(d))‖⁻¹ • ((x : E(d)) + s • (z : E(d)))) (z : E(d)) =
    (c + s) / Real.sqrt (g s)
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere z, one_pow, mul_one, div_eq_inv_mul, hg_eq s]

/-- At `t = 0`, `d/dt ⟪f_z^t(x), z⟫|_{t=0} = 1 - ⟪x, z⟫²`. -/
theorem hasDerivAt_inner_sphereMobiusMap_zero (d : ℕ) (z x : S(d)) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (sphereMobiusMap d z t x : E(d)) (z : E(d)))
      (1 - inner ℝ (x : E(d)) (z : E(d)) ^ 2) 0 := by
  simpa [norm_eq_of_mem_sphere x] using
    hasDerivAt_inner_sphereMobiusMap d z x (t := 0) (by norm_num)

/-- Integral derivative identity (Appendix A, `\eqref{eqn:deriv-ip}` at `t = 0`):
`d/dt ⟪c_{(f_z^t)_# μ}, z⟫|_{t=0} = ∫ (1 - ⟪x, z⟫²) dμ(x)`. -/
theorem hasDerivAt_inner_barycenter_map_sphereMobiusMap_zero (d : ℕ) (z : S(d))
    (μ : Measure S(d)) [IsFiniteMeasure μ] :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (sphereBarycenter d (μ.map (sphereMobiusMap d z t))) (z : E(d)))
      (∫ x, (1 - inner ℝ (x : E(d)) (z : E(d)) ^ 2) ∂μ) 0 := by
  let F : ℝ → S(d) → ℝ := fun t x ↦ inner ℝ (sphereMobiusMap d z t x : E(d)) (z : E(d))
  let F' : ℝ → S(d) → ℝ := fun t x ↦ 1 / ‖(x : E(d)) + t • (z : E(d))‖ -
      inner ℝ ((x : E(d)) + t • (z : E(d))) (z : E(d)) ^ 2 / ‖(x : E(d)) + t • (z : E(d))‖ ^ 3
  have hmap_m (t : ℝ) : Measurable (sphereMobiusMap d z t) := by
    simp only [funext (sphereMobiusMap_def d z t)]
    exact (TauCeti.measurable_sphereDirection z).comp (measurable_subtype_coe.add measurable_const)
  have hF_meas (t : ℝ) : Measurable (F t) :=
    (continuous_subtype_val.inner continuous_const).measurable.comp (hmap_m t)
  have hF_eq (t : ℝ) :
      inner ℝ (sphereBarycenter d (μ.map (sphereMobiusMap d z t))) (z : E(d)) = ∫ x, F t x ∂μ := by
    have : IsFiniteMeasure (μ.map (sphereMobiusMap d z t)) :=
      Measure.isFiniteMeasure_map μ (sphereMobiusMap d z t)
    have hcomm := (innerSL ℝ (z : E(d))).integral_comp_comm
      (integrable_coe_sphere d (μ.map (sphereMobiusMap d z t)))
    rw [← sphereBarycenter_def] at hcomm
    change ∫ x, inner ℝ (z : E(d)) (x : E(d)) ∂(μ.map (sphereMobiusMap d z t)) =
      inner ℝ (z : E(d)) (sphereBarycenter d (μ.map (sphereMobiusMap d z t))) at hcomm
    rw [real_inner_comm, ← hcomm, integral_map (hmap_m t).aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hF'_bound : ∀ x : S(d), ∀ t ∈ ball (0 : ℝ) (1 / 2), ‖F' t x‖ ≤ 4 := fun x t ht ↦ by
    have habs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
    have hlow : (1 / 2 : ℝ) ≤ ‖(x : E(d)) + t • (z : E(d))‖ := by
      have h1 := norm_sub_norm_le (x : E(d)) (-(t • (z : E(d))))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x,
        norm_eq_of_mem_sphere z, mul_one] at h1; linarith
    have hpos : 0 < ‖(x : E(d)) + t • (z : E(d))‖ := by linarith
    have hcs : inner ℝ ((x : E(d)) + t • (z : E(d))) (z : E(d)) ^ 2 ≤
        ‖(x : E(d)) + t • (z : E(d))‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm ((x : E(d)) + t • (z : E(d))) (z : E(d))
      rw [norm_eq_of_mem_sphere z, mul_one] at h1
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hF'_nn : 0 ≤ F' t x := by
      have hdiv : inner ℝ ((x : E(d)) + t • (z : E(d))) (z : E(d)) ^ 2 /
          ‖(x : E(d)) + t • (z : E(d))‖ ^ 3 ≤ 1 / ‖(x : E(d)) + t • (z : E(d))‖ := by
        rw [div_le_div_iff₀ (pow_pos hpos 3) hpos]; nlinarith
      dsimp only [F']; linarith
    have hinv : 1 / ‖(x : E(d)) + t • (z : E(d))‖ ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    have hnn : 0 ≤ inner ℝ ((x : E(d)) + t • (z : E(d))) (z : E(d)) ^ 2 /
        ‖(x : E(d)) + t • (z : E(d))‖ ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hpos.le 3)
    rw [Real.norm_of_nonneg hF'_nn]; dsimp only [F']; linarith
  have hF'0_eq : F' 0 = fun x : S(d) ↦ 1 - inner ℝ (x : E(d)) (z : E(d)) ^ 2 := by
    ext x; simp [F', norm_eq_of_mem_sphere x]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (bound := fun _ ↦ (4 : ℝ)) (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    (Eventually.of_forall fun t ↦ (hF_meas t).aestronglyMeasurable)
    (Integrable.of_bound (hF_meas 0).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      simpa [F, norm_eq_of_mem_sphere] using abs_real_inner_le_norm
        (sphereMobiusMap d z 0 x : E(d)) (z : E(d))))
    (by rw [hF'0_eq]
        exact (continuous_const.sub ((continuous_subtype_val.inner continuous_const).pow 2)
          ).aestronglyMeasurable)
    (Eventually.of_forall hF'_bound) (integrable_const 4)
    (Eventually.of_forall fun x t ht ↦ hasDerivAt_inner_sphereMobiusMap d z x (by
      have habs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
      linarith))).2
  rw [hF'0_eq] at hmain; simpa only [hF_eq] using hmain

/-- Exact squared-norm formula (Appendix A, line 1393) for rotating an antipodal delta mass. -/
theorem norm_barycenter_two_dirac_rot_sq (d : ℕ) (z w : S(d))
    (hzw : inner ℝ (z : E(d)) (w : E(d)) = 0) (α₁ α₂ c₀ t : ℝ) :
    ‖α₁ • (z : E(d)) + α₂ • (-Real.cos t • (z : E(d)) + Real.sin t • (w : E(d))) +
        c₀ • (z : E(d))‖ ^ 2 =
      ((α₁ - α₂) + α₂ * (1 - Real.cos t) + c₀) ^ 2 + (α₂ * Real.sin t) ^ 2 := by
  have hvec : α₁ • (z : E(d)) + α₂ • (-Real.cos t • (z : E(d)) + Real.sin t • (w : E(d))) +
      c₀ • (z : E(d)) =
      ((α₁ - α₂) + α₂ * (1 - Real.cos t) + c₀) • (z : E(d)) + (α₂ * Real.sin t) • (w : E(d)) := by
    rw [smul_add, neg_smul, smul_neg, smul_smul, smul_smul]; module
  rw [hvec, norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere z,
    norm_eq_of_mem_sphere w, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hzw]; ring

/-- Strictly larger center-of-mass norm under antipodal orthogonal rotation at `t = π / 2`. -/
theorem lt_norm_barycenter_two_dirac_rot (d : ℕ) (z w : S(d))
    (hzw : inner ℝ (z : E(d)) (w : E(d)) = 0) {α₁ α₂ c₀ : ℝ}
    (hα₁ : α₂ ≤ α₁) (hα₂ : 0 < α₂) (hc₀ : 0 ≤ c₀) :
    ‖((α₁ - α₂) + c₀) • (z : E(d))‖ ^ 2 < ‖α₁ • (z : E(d)) +
        α₂ • (-Real.cos (Real.pi / 2) • (z : E(d)) + Real.sin (Real.pi / 2) • (w : E(d))) +
        c₀ • (z : E(d))‖ ^ 2 := by
  rw [norm_barycenter_two_dirac_rot_sq d z w hzw α₁ α₂ c₀ (Real.pi / 2), Real.cos_pi_div_two,
    Real.sin_pi_div_two, norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith

private lemma exists_linearIsometryEquiv_align_unit {d : ℕ} (u z : S(d)) :
    ∃ R : E(d) ≃ₗᵢ[ℝ] E(d), R (u : E(d)) = (z : E(d)) :=
  ⟨(ℝ ∙ ((u : E(d)) - (z : E(d))))ᗮ.reflection,
    Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere z])⟩

private lemma singularPart_isDirac_of_barycenter_eq_mass {d : ℕ} {μs : Measure S(d)}
    [IsFiniteMeasure μs] (hpos : 0 < μs.real Set.univ)
    (heq : ‖sphereBarycenter d μs‖ = μs.real Set.univ) :
    ∃ x₀ : S(d), μs = (μs Set.univ) • Measure.dirac x₀ := by
  have hne0 : μs Set.univ ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
  let ν : Measure S(d) := (μs Set.univ)⁻¹ • μs
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hne0 (measure_ne_top μs _)]⟩
  have hν_bar : ‖sphereBarycenter d ν‖ = 1 := by
    have hsmul : sphereBarycenter d ν = (μs.real Set.univ)⁻¹ • sphereBarycenter d μs := by
      rw [sphereBarycenter_def, sphereBarycenter_def, integral_smul_measure, ENNReal.toReal_inv,
        measureReal_def]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), heq,
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨x₀, hx₀⟩ := (norm_sphereBarycenter_eq_one_iff_exists_dirac d ν).mp hν_bar
  exact ⟨x₀, by rw [← hx₀, smul_smul, ENNReal.mul_inv_cancel hne0 (measure_ne_top μs _), one_smul]⟩

/-- **Lemma 2.1 (Dirac delta concentration of the singular part)**: in dimension `d ≥ 1` with
`κ > 0`, if the singular part of a probability measure `μ` on `S^d` with respect to
`volume.toSphere` is not concentrated at a single point, then `μ` cannot be a global minimizer
of `sphereFastDiffusionEnergy d m κ` (in particular for `0 < m < 1`, where the entropy integral is
finite). -/
theorem not_isGlobalEnergyMinimizer_of_singularPart_not_dirac {d : ℕ} (hd : 1 ≤ d) (m : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (μ : Measure S(d)) [IsProbabilityMeasure μ]
    (hnot : ¬ ∃ x₀, μ.singularPart dS(d) = (μ.singularPart dS(d) Set.univ) • Measure.dirac x₀) :
    ¬ IsGlobalEnergyMinimizer d m κ μ := by
  intro hmin
  let μs := μ.singularPart dS(d); let μa := dS(d).withDensity (μ.rnDeriv dS(d))
  have hμ_decomp : μ = μs + μa :=
    @Measure.haveLebesgueDecomposition_add _ _ μ dS(d)
      (Measure.haveLebesgueDecomposition_of_sigmaFinite μ dS(d))
  have hμs_pos : 0 < μs.real Set.univ := by
    by_contra hle
    have h0 : μs Set.univ = 0 := (ENNReal.toReal_eq_zero_iff (μs Set.univ)).mp
      (le_antisymm (not_lt.mp hle) measureReal_nonneg) |>.resolve_right (measure_ne_top μs _)
    exact hnot ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by
      change μs = (μs Set.univ) • _; rw [h0, Measure.measure_univ_eq_zero.mp h0, zero_smul]⟩
  have hbar_lt : ‖sphereBarycenter d μs‖ < μs.real Set.univ :=
    lt_of_le_of_ne (by
      rw [sphereBarycenter_def]
      exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_eq_of_mem_sphere]))
      fun heq ↦ hnot (singularPart_isDirac_of_barycenter_eq_mass hμs_pos heq)
  let z : S(d) :=
    TauCeti.sphereDirection ⟨EuclideanSpace.single 0 1, by simp⟩ (sphereBarycenter d μa)
  set ra : ℝ := ‖sphereBarycenter d μa‖
  have hμa_align : sphereBarycenter d μa = ra • (z : E(d)) :=
    (TauCeti.norm_smul_sphereDirection _ _).symm
  let ν : Measure S(d) := (μs Set.univ) • Measure.dirac z + μa
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have h1 : μs Set.univ + μa Set.univ = 1 := by rw [← add_apply, ← hμ_decomp, measure_univ]
    simpa [ν, add_apply, smul_apply, smul_eq_mul] using h1⟩
  have : IsFiniteMeasure ((μs Set.univ) • Measure.dirac z) :=
    Measure.smul_finite _ (measure_ne_top μs _)
  have hν_ac : sphereAcDensity d ν =ᵐ[dS(d)] sphereAcDensity d μ := by
    have hadd := Measure.rnDeriv_add_of_mutuallySingular μa ((μs Set.univ) • Measure.dirac z) dS(d)
      ((mutuallySingular_dirac_toSphere hd z).smul (μs Set.univ))
    have hcomm : ν = μa + (μs Set.univ) • Measure.dirac z := add_comm _ _
    filter_upwards [hadd, Measure.rnDeriv_withDensity dS(d) (Measure.measurable_rnDeriv μ _)]
      with x hx₁ hx₂ using by rw [hcomm, sphereAcDensity_def, sphereAcDensity_def, hx₁, hx₂]
  have hnorm_lt : ‖sphereBarycenter d μ‖ < ‖sphereBarycenter d ν‖ := by
    have hsmul : sphereBarycenter d ((μs Set.univ) • Measure.dirac z) =
        μs.real Set.univ • (z : E(d)) := by
      rw [sphereBarycenter_def, integral_smul_measure, integral_dirac]; rfl
    have hν_norm : ‖sphereBarycenter d ν‖ = μs.real Set.univ + ra := by
      rw [show ν = (μs Set.univ) • Measure.dirac z + μa from rfl, sphereBarycenter_add, hsmul,
        hμa_align, ← add_smul, norm_smul, norm_eq_of_mem_sphere z, mul_one,
        Real.norm_of_nonneg (add_nonneg hμs_pos.le (norm_nonneg _))]
    rw [hν_norm, hμ_decomp, sphereBarycenter_add]; exact (norm_add_le _ _).trans_lt (by linarith)
  have hle := ((isGlobalEnergyMinimizer_iff _ _ _).mp hmin).2 ν hν_prob
  rw [sphereFastDiffusionEnergy_eq_barycenter_form, sphereFastDiffusionEnergy_eq_barycenter_form,
    integral_congr_ae (hν_ac.mono fun _ hx ↦ congrArg (· ^ m) hx)] at hle
  have hsq : ‖sphereBarycenter d μ‖ ^ 2 < ‖sphereBarycenter d ν‖ ^ 2 := by
    nlinarith [norm_nonneg (sphereBarycenter d μ), norm_nonneg (sphereBarycenter d ν)]
  nlinarith

end SingularPartConcentration

/-! ### Exclusion of pure Dirac delta minimizers (Lemma 2.2) -/

section SingleDelta

/-- Exact free energy formula (Lemma 2.2, lines 234–235) for `(1 - t) δ_{x₀} + t σ` (`d ≥ 1`). -/
theorem sphereFastDiffusionEnergy_dirac_unif_mix {d : ℕ} (hd : 1 ≤ d) (m κ : ℝ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (ENNReal.ofReal (1 - t) • Measure.dirac x₀ +
          ENNReal.ofReal t • TauCeti.Probability.uniformSphereMeasure E(d)) =
      t ^ m / ((m - 1) * TauCeti.roundSphereVolume d ^ (m - 1)) - κ / 2 * (1 - t) ^ 2 + κ / 2 := by
  have : Nontrivial E(d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hV := TauCeti.roundSphereVolume_pos d
  have hρu := isSphereProbDensity_unif d
  have hmix : ENNReal.ofReal (1 - t) • Measure.dirac x₀ +
      ENNReal.ofReal t • TauCeti.Probability.uniformSphereMeasure E(d) =
      mixedSphereMeasure d (1 - t) x₀ (fun _ ↦ (TauCeti.roundSphereVolume d)⁻¹) := by
    rw [mixedSphereMeasure_def, sub_sub_cancel, uniformSphereMeasure_eq_acSphereMeasure d]
  rw [hmix, sphereFastDiffusionEnergy_mixedSphereMeasure hd m κ (sub_nonneg.mpr ht₁)
    (by linarith) x₀ hρu,
    sphereBarycenter_mixedSphereMeasure d (sub_nonneg.mpr ht₁) (by linarith) x₀ hρu,
    densityBarycenter_unif d, smul_zero, add_zero, sub_sub_cancel, norm_smul,
    norm_eq_of_mem_sphere x₀, mul_one, Real.norm_eq_abs, sq_abs, integral_const, smul_eq_mul,
    toSphere_real_univ_eq_vol]
  have hpow : TauCeti.roundSphereVolume d * (t ^ m * (TauCeti.roundSphereVolume d)⁻¹ ^ m) =
      t ^ m / TauCeti.roundSphereVolume d ^ (m - 1) := by
    rw [Real.inv_rpow hV.le, Real.rpow_sub hV, Real.rpow_one]
    have hVm : TauCeti.roundSphereVolume d ^ m ≠ 0 := (Real.rpow_pos_of_pos hV m).ne'
    field_simp [hV.ne', hVm]
  rw [hpow, one_div, div_mul_eq_div_div, div_eq_inv_mul]; ring

private lemma exists_dirac_unif_mix_energy_neg {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 < κ) (x₀ : S(d)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ sphereFastDiffusionEnergy d m κ
        (ENNReal.ofReal (1 - t) • Measure.dirac x₀ +
          ENNReal.ofReal t • TauCeti.Probability.uniformSphereMeasure E(d)) < 0 := by
  have hV := TauCeti.roundSphereVolume_pos d; have h1m_pos : 0 < 1 - m := sub_pos.mpr hm₁
  set A : ℝ := 1 / ((1 - m) * TauCeti.roundSphereVolume d ^ (m - 1))
  have hA_pos : 0 < A := by have := Real.rpow_pos_of_pos hV (m - 1); positivity
  set t : ℝ := min (1 / 2) ((A / (2 * κ)) ^ (1 / (1 - m)))
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have ht_le : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_rpow : t ^ (1 - m) ≤ A / (2 * κ) :=
    (Real.rpow_le_rpow ht_pos.le (min_le_right _ _) h1m_pos.le).trans_eq (by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1m_pos.ne', Real.rpow_one])
  refine ⟨t, ht_pos, ht_le, ?_⟩
  rw [sphereFastDiffusionEnergy_dirac_unif_mix hd m κ ht_pos.le ht_le x₀]
  have hterm : t ^ m / ((m - 1) * TauCeti.roundSphereVolume d ^ (m - 1)) = -(A * t ^ m) := by
    have hVm : TauCeti.roundSphereVolume d ^ (m - 1) ≠ 0 := (Real.rpow_pos_of_pos hV _).ne'
    have h1m : m - 1 ≠ 0 := by linarith
    dsimp only [A]; field_simp [hVm, h1m]; ring
  rw [hterm]; have htm_pos : 0 < t ^ m := Real.rpow_pos_of_pos ht_pos m
  have hκt : κ * t ≤ (A / 2) * t ^ m := by
    have h1 : κ * t ^ (1 - m) ≤ A / 2 := by
      have hmul := mul_le_mul_of_nonneg_left ht_rpow hκ.le
      have h2 : κ * (A / (2 * κ)) = A / 2 := by field_simp [hκ.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right h1 htm_pos.le
    have hprod : κ * t ^ (1 - m) * t ^ m = κ * t := by
      rw [mul_assoc, ← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
    linarith
  have hquad : -(κ / 2 * (1 - t) ^ 2) + κ / 2 < κ * t := by
    have : -(κ / 2 * (1 - t) ^ 2) + κ / 2 = κ * t - κ / 2 * t ^ 2 := by ring
    nlinarith [sq_pos_of_pos ht_pos]
  nlinarith [hm₀]

/-- **Lemma 2.2**: in dimension `d ≥ 1` with `0 < m < 1` and `κ > 0`, a pure Dirac delta mass
`δ_{x₀}` is not a global minimizer of `sphereFastDiffusionEnergy d m κ`. -/
theorem not_isGlobalEnergyMinimizer_dirac {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 < κ) (x₀ : S(d)) :
    ¬ IsGlobalEnergyMinimizer d m κ (Measure.dirac x₀) := by
  intro hmin
  have : Nontrivial E(d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨t, ht_pos, ht_le, hneg⟩ := exists_dirac_unif_mix_energy_neg hd hm₀ hm₁ hκ x₀
  let μt := ENNReal.ofReal (1 - t) • Measure.dirac x₀ +
    ENNReal.ofReal t • TauCeti.Probability.uniformSphereMeasure E(d)
  have hμt_prob : IsProbabilityMeasure μt := ⟨by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht_le) ht_pos.le,
      sub_add_cancel, ENNReal.ofReal_one]⟩
  have hle := ((isGlobalEnergyMinimizer_iff _ _ _).mp hmin).2 μt hμt_prob
  rw [sphereFastDiffusionEnergy_dirac hd hm₀ κ x₀] at hle; linarith

end SingleDelta

/-! ### Radial symmetry of global minimizers (Lemma 2.3) and admissible-set reduction -/

section RadialSymmetry

/-- A function `ρ : S^d → ℝ` is radially symmetric with respect to `z ∈ S^d` if `ρ y₁ = ρ y₂`
whenever `⟪z, y₁⟫ = ⟪z, y₂⟫`. -/
def IsRadiallySymmetricWRT (d : ℕ) (z : S(d)) (ρ : S(d) → ℝ) : Prop :=
  ∀ y₁ y₂ : S(d), inner ℝ (z : E(d)) (y₁ : E(d)) = inner ℝ (z : E(d)) (y₂ : E(d)) → ρ y₁ = ρ y₂

theorem isRadiallySymmetricWRT_def (d : ℕ) (z : S(d)) (ρ : S(d) → ℝ) :
    IsRadiallySymmetricWRT d z ρ = (∀ y₁ y₂ : S(d),
        inner ℝ (z : E(d)) (y₁ : E(d)) = inner ℝ (z : E(d)) (y₂ : E(d)) → ρ y₁ = ρ y₂) := by rfl

@[grind =]
theorem isRadiallySymmetricWRT_iff (d : ℕ) (z : S(d)) {ρ : S(d) → ℝ} :
    IsRadiallySymmetricWRT d z ρ ↔ ∀ y₁ y₂ : S(d),
        inner ℝ (z : E(d)) (y₁ : E(d)) = inner ℝ (z : E(d)) (y₂ : E(d)) → ρ y₁ = ρ y₂ := Iff.rfl

/-- **Orthogonal invariance of the density of a global minimizer (first half of Lemma 2.3(a))**:
if `mixedSphereMeasure d α x₀ ρ` is a global minimizer (`d ≥ 1`, `0 < m < 1`, `0 ≤ α < 1`),
then `ρ ∘ R =ᵐ[dS] ρ` for every `R : E(d) ≃ₗᵢ[ℝ] E(d)` fixing `densityBarycenter d ρ`. -/
theorem isGlobalEnergyMinimizer_ae_eq_comp_of_fix_barycenter {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x₀ : S(d)) {ρ : S(d) → ℝ}
    (hρ : IsSphereProbDensity d ρ)
    (hmin : IsGlobalEnergyMinimizer d m κ (mixedSphereMeasure d α x₀ ρ))
    (R : E(d) ≃ₗᵢ[ℝ] E(d)) (hfix : R (densityBarycenter d ρ) = densityBarycenter d ρ) :
    ρ ∘ (Subtype.map R fun _ hx ↦ by simpa using hx) =ᵐ[dS(d)] ρ := by
  let Rmap : S(d) → S(d) := Subtype.map R fun _ hx ↦ by simpa using hx
  let ρ' := ρ ∘ Rmap; have hρ' := isSphereProbDensity_comp_linearIsometryEquiv R hρ
  have hc' : densityBarycenter d ρ' = densityBarycenter d ρ := by
    rw [densityBarycenter_comp_linearIsometryEquiv R hρ, R.symm_apply_eq, hfix]
  let ρmid : S(d) → ℝ := fun x ↦ (ρ x + ρ' x) / 2
  have hρmid : IsSphereProbDensity d ρmid := by
    rw [isSphereProbDensity_iff] at hρ hρ' ⊢
    refine ⟨?_, (hρ.2.1.add hρ'.2.1).div_const 2, ?_⟩
    · filter_upwards [hρ.1, hρ'.1] with x hx₁ hx₂; dsimp only [ρmid]; linarith
    · dsimp only [ρmid]; rw [integral_div, integral_add hρ.2.1 hρ'.2.1, hρ.2.2, hρ'.2.2]; norm_num
  have hcmid : densityBarycenter d ρmid = densityBarycenter d ρ := by
    rw [isSphereProbDensity_iff] at hρ hρ'
    have hvec (f : S(d) → ℝ) (hf : Integrable f dS(d)) :
        Integrable (fun x ↦ f x • (x : E(d))) dS(d) :=
      Integrable.mono' hf.norm (hf.1.smul continuous_subtype_val.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by simp [norm_smul, norm_eq_of_mem_sphere])
    have hsplit : (fun x : S(d) ↦ ρmid x • (x : E(d))) =
        fun x ↦ (1 / 2 : ℝ) • (ρ x • (x : E(d)) + ρ' x • (x : E(d))) := by
      ext x : 1; dsimp only [ρmid]; rw [← add_smul, smul_smul]; ring_nf
    rw [densityBarycenter_def, hsplit, integral_smul,
      integral_add (hvec ρ hρ.2.1) (hvec ρ' hρ'.2.1), ← densityBarycenter_def,
      ← densityBarycenter_def, hc', ← two_smul ℝ, smul_smul]; norm_num
  have hbar_mid : sphereBarycenter d (mixedSphereMeasure d α x₀ ρmid) =
      sphereBarycenter d (mixedSphereMeasure d α x₀ ρ) := by
    rw [sphereBarycenter_mixedSphereMeasure d hα₀ hα₁.le x₀ hρmid,
      sphereBarycenter_mixedSphereMeasure d hα₀ hα₁.le x₀ hρ, hcmid]
  have hint_ρ' : ∫ x, ρ' x ^ m ∂dS(d) = ∫ x, ρ x ^ m ∂dS(d) :=
    (measurePreserving_subtypeMap_linearIsometryEquiv R).integral_comp
      (measurableEmbedding_subtypeMap_linearIsometryEquiv R) (fun x ↦ ρ x ^ m)
  have hρ_p := (isSphereProbDensity_iff d).mp hρ
  have hρ'_p := (isSphereProbDensity_iff d).mp hρ'
  have hρmid_p := (isSphereProbDensity_iff d).mp hρmid
  have hrp_ρ := integrable_rpow_of_integrable_nonneg hρ_p.1 hρ_p.2.1 hm₀ hm₁
  have hrp_ρ' := integrable_rpow_of_integrable_nonneg hρ'_p.1 hρ'_p.2.1 hm₀ hm₁
  have hrp_mid := integrable_rpow_of_integrable_nonneg hρmid_p.1 hρmid_p.2.1 hm₀ hm₁
  have hle := ((isGlobalEnergyMinimizer_iff _ _ _).mp hmin).2 (mixedSphereMeasure d α x₀ ρmid)
    (isProbabilityMeasure_mixedSphereMeasure d hα₀ hα₁.le x₀ hρmid)
  rw [sphereFastDiffusionEnergy_mixedSphereMeasure hd m κ hα₀ hα₁.le x₀ hρ,
    sphereFastDiffusionEnergy_mixedSphereMeasure hd m κ hα₀ hα₁.le x₀ hρmid, hbar_mid,
    integral_const_mul, integral_const_mul] at hle
  have hint_mid_le : ∫ x, ρmid x ^ m ∂dS(d) ≤ ∫ x, ρ x ^ m ∂dS(d) := by
    by_contra hlt; push Not at hlt
    have h1 := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos (sub_pos.mpr hα₁) m)
    have hneg : 1 / (m - 1) < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
    have h2 := mul_lt_mul_of_neg_left h1 hneg; linarith
  let avg : S(d) → ℝ := fun x ↦ (ρ x ^ m + ρ' x ^ m) / 2
  have havg_int : Integrable avg dS(d) := (hrp_ρ.add hrp_ρ').div_const 2
  let diff : S(d) → ℝ := fun x ↦ ρmid x ^ m - avg x
  have hdiff_nn : ∀ᵐ x ∂dS(d), 0 ≤ diff x := by
    filter_upwards [hρ_p.1, hρ'_p.1] with x hx₁ hx₂
    have hconc := (Real.concaveOn_rpow hm₀.le hm₁.le).2 hx₁ hx₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have hmid : 1 / 2 * ρ x + 1 / 2 * ρ' x = ρmid x := by dsimp only [ρmid]; ring
    rw [hmid] at hconc; dsimp only [diff, avg]; linarith
  have hdiff_eq : ∫ x, diff x ∂dS(d) = 0 := le_antisymm (by
    have h2 : ∫ x, avg x ∂dS(d) = ∫ x, ρ x ^ m ∂dS(d) := by
      dsimp only [avg]; rw [integral_div, integral_add hrp_ρ hrp_ρ', hint_ρ']; ring
    dsimp only [diff]; rw [integral_sub hrp_mid havg_int, h2]; linarith)
    (integral_nonneg_of_ae hdiff_nn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hrp_mid.sub havg_int)).mp hdiff_eq,
    hρ_p.1, hρ'_p.1] with x hx hx₁ hx₂
  by_contra hne
  have hstrict := (Real.strictConcaveOn_rpow hm₀ hm₁).2 hx₁ hx₂ (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hmid : 1 / 2 * ρ x + 1 / 2 * ρ' x = ρmid x := by dsimp only [ρmid]; ring
  rw [hmid] at hstrict; change diff x = 0 at hx; dsimp only [diff, avg] at hx; linarith

private lemma charFun_eq_of_fix_pole {d : ℕ} (hd : 1 ≤ d) (z : S(d)) {μ : Measure S(d)}
    [IsFiniteMeasure μ]
    (hfix_μ : ∀ R : E(d) ≃ₗᵢ[ℝ] E(d), R (z : E(d)) = (z : E(d)) →
      μ.map (Subtype.map R fun _ hx ↦ by simpa using hx) = μ)
    {ν : Measure S(d)} [IsFiniteMeasure ν]
    (hfix_ν : ∀ R : E(d) ≃ₗᵢ[ℝ] E(d), R (z : E(d)) = (z : E(d)) →
      ν.map (Subtype.map R fun _ hx ↦ by simpa using hx) = ν)
    (hproj : μ.map (fun y : S(d) ↦ inner ℝ (z : E(d)) (y : E(d))) =
      ν.map (fun y : S(d) ↦ inner ℝ (z : E(d)) (y : E(d)))) :
    charFun (μ.map Subtype.val) = charFun (ν.map Subtype.val) := by
  let W : Submodule ℝ E(d) := (ℝ ∙ (z : E(d)))ᗮ
  obtain ⟨f_iso, hf_iso⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (z : E(d))
    ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩
  let e₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E(d))) :=
    EuclideanSpace.single ⟨1, by rw [finrank_euclideanSpace_fin]; omega⟩ 1
  let e_orth : E(d) := f_iso.symm e₁
  have he_norm : ‖e_orth‖ = 1 := by simp [e_orth, e₁]
  have he_orth : inner ℝ (z : E(d)) e_orth = 0 := by
    rw [hf_iso, norm_eq_of_mem_sphere z, one_mul, f_iso.apply_symm_apply]
    simp [e₁, EuclideanSpace.single]
  let eW_vec : W := ⟨e_orth, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he_orth⟩
  let eW : sphere (0 : W) 1 := ⟨eW_vec, mem_sphere_zero_iff_norm.mpr he_norm⟩
  have : Nontrivial W := ⟨⟨eW_vec, 0, fun h ↦ by
    have := congrArg (‖·‖) h; simp [eW_vec, he_norm] at this⟩⟩
  let σW := TauCeti.Probability.uniformSphereMeasure W
  let πz : S(d) → ℝ := fun y ↦ inner ℝ (z : E(d)) (y : E(d))
  have hπz_m : Measurable πz := (continuous_const.inner continuous_subtype_val).measurable
  ext w; let a : ℝ := inner ℝ (z : E(d)) w; let b : ℝ := ‖w - a • (z : E(d))‖
  let ψ : ℝ → ℂ := fun s ↦ ∫ η : sphere (0 : W) 1,
    Complex.exp (↑(a * s + b * Real.sqrt (1 - s ^ 2) * inner ℝ (eW : W) (η : W)) * Complex.I) ∂σW
  have hψ_cont : Continuous (fun p : sphere (0 : W) 1 × ℝ ↦ Complex.exp
      (↑(a * p.2 + b * Real.sqrt (1 - p.2 ^ 2) * inner ℝ (eW : W) (p.1 : W)) * Complex.I)) := by
    fun_prop
  have hψ_sm : StronglyMeasurable ψ := hψ_cont.stronglyMeasurable.integral_prod_left'
  have hformula (ξ : Measure S(d)) [IsFiniteMeasure ξ]
      (hfix : ∀ R : E(d) ≃ₗᵢ[ℝ] E(d), R (z : E(d)) = (z : E(d)) →
        ξ.map (Subtype.map R fun _ hx ↦ by simpa using hx) = ξ) :
      charFun (ξ.map Subtype.val) w = ∫ s, ψ s ∂(ξ.map πz) := by
    let wη (η : sphere (0 : W) 1) : E(d) := a • (z : E(d)) + b • ((η : W) : E(d))
    have hchar_η (η : sphere (0 : W) 1) : charFun (ξ.map Subtype.val) w =
        ∫ y : S(d), Complex.exp (↑(inner ℝ (y : E(d)) (wη η)) * Complex.I) ∂ξ := by
      have hηz : inner ℝ (z : E(d)) ((η : W) : E(d)) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (η : W).2
      have hwz : inner ℝ (z : E(d)) (w - a • (z : E(d))) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere z]; dsimp only [a]; ring
      have hnorm_w : ‖w‖ = ‖wη η‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        conv_lhs => rw [show w = a • (z : E(d)) + (w - a • (z : E(d))) by abel]
        have hη_n : ‖((η : W) : E(d))‖ = 1 := norm_eq_of_mem_sphere η
        rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere z,
          hη_n, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hwz, hηz]; ring
      let Rη : E(d) ≃ₗᵢ[ℝ] E(d) := (ℝ ∙ (w - wη η))ᗮ.reflection
      have hRη_w : Rη w = wη η := Submodule.reflection_sub hnorm_w
      have hRη_z : Rη (z : E(d)) = (z : E(d)) := Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
          dsimp only [wη]; rw [inner_sub_right, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, hηz]
          dsimp only [a]; ring))
      rw [charFun_apply, integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
      conv_rhs =>
        rw [← hfix Rη hRη_z,
          (measurableEmbedding_subtypeMap_linearIsometryEquiv Rη).integral_map]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [Subtype.map_coe, ← hRη_w, Rη.inner_map_map]
    let K : sphere (0 : W) 1 → S(d) → ℂ :=
      fun η y ↦ Complex.exp (↑(inner ℝ (y : E(d)) (wη η)) * Complex.I)
    have hK_cont : Continuous (uncurry K) := by
      dsimp only [uncurry, K, wη]; fun_prop
    have hK_int : Integrable (uncurry K) (σW.prod ξ) :=
      Integrable.of_bound hK_cont.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
        dsimp only [uncurry, K]; rw [Complex.norm_exp_ofReal_mul_I])
    have hlhs : ∫ η, (∫ y, K η y ∂ξ) ∂σW = charFun (ξ.map Subtype.val) w := by
      rw [show (fun η ↦ ∫ y, K η y ∂ξ) = fun _ ↦ charFun (ξ.map Subtype.val) w from
        funext fun η ↦ (hchar_η η).symm, integral_const, probReal_univ, one_smul]
    rw [← hlhs, integral_integral_swap hK_int,
      integral_map hπz_m.aemeasurable hψ_sm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    let s := πz y
    let u_vec : W := ⟨(y : E(d)) - s • (z : E(d)),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere z]; dsimp only [s, πz]; ring)⟩
    have hu_norm : ‖u_vec‖ = Real.sqrt (1 - s ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg u_vec)]; congr 1
      change ‖(y : E(d)) - s • (z : E(d))‖ ^ 2 = 1 - s ^ 2
      have hzy : inner ℝ (y : E(d)) (z : E(d)) = s := real_inner_comm _ _
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere y, norm_smul, norm_eq_of_mem_sphere z, mul_one,
        Real.norm_eq_abs, sq_abs, real_inner_smul_right, hzy]; ring
    let vy : sphere (0 : W) 1 := TauCeti.sphereDirection eW u_vec
    have hu_eq : u_vec = Real.sqrt (1 - s ^ 2) • (vy : W) := by
      rw [← hu_norm]; exact (TauCeti.norm_smul_sphereDirection eW u_vec).symm
    let Qy : W ≃ₗᵢ[ℝ] W := (ℝ ∙ ((eW : W) - (vy : W)))ᗮ.reflection
    have hQy : Qy (eW : W) = (vy : W) :=
      Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere eW, norm_eq_of_mem_sphere vy])
    have hinner_y (η : sphere (0 : W) 1) : inner ℝ (y : E(d)) (wη η) =
          a * s + b * Real.sqrt (1 - s ^ 2) * inner ℝ (vy : W) (η : W) := by
      have hηz : inner ℝ (z : E(d)) ((η : W) : E(d)) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (η : W).2
      have huz : inner ℝ (u_vec : E(d)) (z : E(d)) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp u_vec.2
      have huη : inner ℝ (u_vec : E(d)) ((η : W) : E(d)) =
          Real.sqrt (1 - s ^ 2) * inner ℝ (vy : W) (η : W) := by
        change inner ℝ u_vec (η : W) = _; rw [hu_eq, real_inner_smul_left]
      rw [show (y : E(d)) = s • (z : E(d)) + (u_vec : E(d)) by simp [u_vec]]; dsimp only [wη]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, hηz, huz, huη]
      ring
    dsimp only [K, ψ, σW]; simp_rw [hinner_y]
    conv_lhs => rw [← Qy.map_uniformSphereMeasure (E := W)]
    rw [integral_map (Qy.continuous.measurable.subtype_map _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    have hrot : inner ℝ (vy : W) (Qy (η : W)) = inner ℝ (eW : W) (η : W) := by
      conv_lhs => rw [← hQy]
      exact Qy.inner_map_map (eW : W) (η : W)
    change Complex.exp (↑(a * s + b * Real.sqrt (1 - s ^ 2) *
      inner ℝ (vy : W) (Qy (η : W))) * Complex.I) = _
    rw [hrot]
  rw [hformula μ hfix_μ, hformula ν hfix_ν, hproj]

private lemma exists_radiallySymmetric_wrt_of_fix {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x₀ z : S(d)) {ρ : S(d) → ℝ}
    (hρ : IsSphereProbDensity d ρ)
    (hmin : IsGlobalEnergyMinimizer d m κ (mixedSphereMeasure d α x₀ ρ))
    (hz_align : densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (z : E(d))) :
    ∃ ρ_sym : S(d) → ℝ, IsRadiallySymmetricWRT d z ρ_sym ∧ ρ =ᵐ[dS(d)] ρ_sym := by
  let πz : S(d) → ℝ := fun y ↦ inner ℝ (z : E(d)) (y : E(d))
  have hπz_m : Measurable πz := (continuous_const.inner continuous_subtype_val).measurable
  let μ₀ : Measure S(d) := acSphereMeasure d ρ; have := isProbabilityMeasure_acSphereMeasure d hρ
  let νz : Measure ℝ := dS(d).map πz; let ν : Measure ℝ := μ₀.map πz
  have : IsFiniteMeasure νz := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hν_ac : ν ≪ νz := Measure.AbsolutelyContinuous.mk fun B hB hνB ↦ by
    rw [Measure.map_apply hπz_m hB] at hνB ⊢
    change (acSphereMeasure d ρ) (πz ⁻¹' B) = 0; rw [acSphereMeasure_def]
    exact withDensity_absolutelyContinuous _ _ hνB
  let φ : ℝ → ℝ := fun s ↦ (ν.rnDeriv νz s).toReal; let ρ_sym : S(d) → ℝ := fun y ↦ φ (πz y)
  have hρ_sym_m : Measurable ρ_sym := ((Measure.measurable_rnDeriv ν νz).ennreal_toReal).comp hπz_m
  refine ⟨ρ_sym, fun y₁ y₂ heq ↦ congrArg φ heq, ?_⟩
  let μ_sym : Measure S(d) := acSphereMeasure d ρ_sym
  have hqmp : QuasiMeasurePreserving πz dS(d) νz :=
    ⟨hπz_m.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hμ_sym_eq : μ_sym = dS(d).withDensity (fun y ↦ ν.rnDeriv νz (πz y)) := by
    rw [show μ_sym = acSphereMeasure d ρ_sym from rfl, acSphereMeasure_def]
    exact withDensity_congr_ae ((hqmp.ae (Measure.rnDeriv_lt_top ν νz)).mono
      fun _ hy ↦ ENNReal.ofReal_toReal hy.ne)
  have hproj_eq : μ_sym.map πz = ν := by
    ext B hB
    rw [Measure.map_apply hπz_m hB, hμ_sym_eq, withDensity_apply _ (hπz_m hB),
      ← lintegral_indicator (hπz_m hB)]
    have hind : (πz ⁻¹' B).indicator (fun y ↦ ν.rnDeriv νz (πz y)) =
        fun y ↦ B.indicator (ν.rnDeriv νz) (πz y) := by
      ext y; by_cases hy : πz y ∈ B <;> simp [hy]
    rw [hind, ← lintegral_map ((Measure.measurable_rnDeriv ν νz).indicator hB) hπz_m,
      lintegral_indicator hB, ← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq ν νz hν_ac]
  have : IsProbabilityMeasure μ_sym := ⟨by
    have h1 := congrArg (fun ξ : Measure ℝ ↦ ξ Set.univ) hproj_eq
    simpa only [Measure.map_apply hπz_m MeasurableSet.univ, preimage_univ, ν, measure_univ]
      using h1⟩
  have hfix_μ₀ (R : E(d) ≃ₗᵢ[ℝ] E(d)) (hRz : R (z : E(d)) = (z : E(d))) :
      μ₀.map (Subtype.map R fun _ hx ↦ by simpa using hx) = μ₀ := by
    have hRsymm : R.symm (densityBarycenter d ρ) = densityBarycenter d ρ := by
      rw [hz_align, map_smul, show R.symm (z : E(d)) = (z : E(d)) by
        rw [R.symm_apply_eq]; exact hRz.symm]
    have hae := isGlobalEnergyMinimizer_ae_eq_comp_of_fix_barycenter hd hm₀ hm₁ hα₀ hα₁ x₀ hρ
      hmin R.symm hRsymm
    rw [show μ₀ = acSphereMeasure d ρ from rfl, acSphereMeasure_def,
      map_withDensity_subtypeMap_linearIsometryEquiv R]
    refine withDensity_congr_ae (hae.mono fun x hx ↦ ?_)
    exact congrArg ENNReal.ofReal hx
  have hfix_sym (R : E(d) ≃ₗᵢ[ℝ] E(d)) (hRz : R (z : E(d)) = (z : E(d))) :
      μ_sym.map (Subtype.map R fun _ hx ↦ by simpa using hx) = μ_sym := by
    rw [show μ_sym = acSphereMeasure d ρ_sym from rfl, acSphereMeasure_def,
      map_withDensity_subtypeMap_linearIsometryEquiv R]
    refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hπ : πz (Subtype.map R.symm (fun _ hx ↦ by simpa using hx) y) = πz y := by
      dsimp only [πz]; rw [Subtype.map_coe]
      have hz_symm : R.symm (z : E(d)) = (z : E(d)) := by rw [R.symm_apply_eq]; exact hRz.symm
      conv_lhs => rw [← hz_symm, R.symm.inner_map_map]
    dsimp only [ρ_sym]; rw [hπ]
  have hchar := charFun_eq_of_fix_pole hd z hfix_μ₀ hfix_sym hproj_eq.symm
  have hμ_eq : μ₀ = μ_sym :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).map_injective
      (Measure.ext_of_charFun hchar)
  filter_upwards [sphereAcDensity_acSphereMeasure_ae_eq d hρ,
    Measure.rnDeriv_withDensity dS(d) hρ_sym_m.ennreal_ofReal] with y hy₁ hy₂
  rw [← hy₁, show acSphereMeasure d ρ = μ_sym from hμ_eq, sphereAcDensity_def,
    show μ_sym = acSphereMeasure d ρ_sym from rfl, acSphereMeasure_def, hy₂,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- **Lemma 2.3(a) (Radial symmetry of global minimizers)**: if `mixedSphereMeasure d α x₀ ρ` is a
global minimizer (`d ≥ 1`, `0 < m < 1`, `0 ≤ α < 1`), then there exist `z ∈ S^d` and `ρ_sym`
radially symmetric with respect to `z` such that `c_ρ = ‖c_ρ‖ z` and `ρ =ᵐ[dS] ρ_sym`. -/
theorem exists_radiallySymmetric_of_isGlobalEnergyMinimizer {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x₀ : S(d)) {ρ : S(d) → ℝ}
    (hρ : IsSphereProbDensity d ρ)
    (hmin : IsGlobalEnergyMinimizer d m κ (mixedSphereMeasure d α x₀ ρ)) :
    ∃ (z : S(d)) (ρ_sym : S(d) → ℝ), densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (z : E(d)) ∧
      IsRadiallySymmetricWRT d z ρ_sym ∧ ρ =ᵐ[dS(d)] ρ_sym := by
  let z : S(d) := TauCeti.sphereDirection x₀ (densityBarycenter d ρ)
  have hz_align : densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (z : E(d)) :=
    (TauCeti.norm_smul_sphereDirection x₀ _).symm
  obtain ⟨ρ_sym, hsym, hae⟩ :=
    exists_radiallySymmetric_wrt_of_fix hd hm₀ hm₁ hα₀ hα₁ x₀ z hρ hmin hz_align
  exact ⟨z, ρ_sym, hz_align, hsym, hae⟩

/-- **Lemma 2.3(b) (Alignment with the Dirac point when `0 < α < 1`)**: if
`mixedSphereMeasure d α x₀ ρ` is a global minimizer (`d ≥ 1`, `0 < m < 1`, `κ > 0`, `0 < α < 1`),
then `c_ρ = ‖c_ρ‖ x₀` and `ρ` agrees a.e. with a density radially symmetric with respect to `x₀`. -/
theorem exists_radiallySymmetric_aligned_of_isGlobalEnergyMinimizer {d : ℕ} (hd : 1 ≤ d)
    {m κ α : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 < κ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : S(d)) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ)
    (hmin : IsGlobalEnergyMinimizer d m κ (mixedSphereMeasure d α x₀ ρ)) :
    densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d)) ∧
      ∃ ρ_sym : S(d) → ℝ, IsRadiallySymmetricWRT d x₀ ρ_sym ∧ ρ =ᵐ[dS(d)] ρ_sym := by
  by_cases hbar0 : densityBarycenter d ρ = 0
  · have halign : densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d)) := by simp [hbar0]
    exact ⟨halign, exists_radiallySymmetric_wrt_of_fix hd hm₀ hm₁ hα₀.le hα₁ x₀ x₀ hρ hmin halign⟩
  · let z : S(d) := TauCeti.sphereDirection x₀ (densityBarycenter d ρ)
    set r : ℝ := ‖densityBarycenter d ρ‖; have hr_pos : 0 < r := norm_pos_iff.mpr hbar0
    have hz_align : densityBarycenter d ρ = r • (z : E(d)) :=
      (TauCeti.norm_smul_sphereDirection x₀ _).symm
    have hz_eq : z = x₀ := by
      by_contra hne
      have hinner_lt : inner ℝ (x₀ : E(d)) (z : E(d)) < 1 := by
        have hpos : 0 < ‖(x₀ : E(d)) - (z : E(d))‖ ^ 2 :=
          sq_pos_of_pos (norm_sub_pos_iff.mpr fun h ↦ hne (Subtype.ext h.symm))
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere x₀, norm_eq_of_mem_sphere z] at hpos; linarith
      have hle := ((isGlobalEnergyMinimizer_iff _ _ _).mp hmin).2 (mixedSphereMeasure d α z ρ)
        (isProbabilityMeasure_mixedSphereMeasure d hα₀.le hα₁.le z hρ)
      rw [sphereFastDiffusionEnergy_mixedSphereMeasure hd m κ hα₀.le hα₁.le x₀ hρ,
        sphereFastDiffusionEnergy_mixedSphereMeasure hd m κ hα₀.le hα₁.le z hρ] at hle
      have hbar_x0 : ‖sphereBarycenter d (mixedSphereMeasure d α x₀ ρ)‖ ^ 2 =
          α ^ 2 + 2 * α * (1 - α) * r * inner ℝ (x₀ : E(d)) (z : E(d)) + (1 - α) ^ 2 * r ^ 2 := by
        rw [sphereBarycenter_mixedSphereMeasure d hα₀.le hα₁.le x₀ hρ, hz_align, smul_smul,
          norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere x₀,
          norm_eq_of_mem_sphere z, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
      have hbar_z : ‖sphereBarycenter d (mixedSphereMeasure d α z ρ)‖ ^ 2 =
          α ^ 2 + 2 * α * (1 - α) * r + (1 - α) ^ 2 * r ^ 2 := by
        rw [sphereBarycenter_mixedSphereMeasure d hα₀.le hα₁.le z hρ, hz_align, smul_smul,
          ← add_smul, norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_eq_abs, sq_abs]; ring
      rw [hbar_x0, hbar_z] at hle
      have hcoeff : 0 < κ / 2 * (2 * α * (1 - α) * r) := by
        have : 0 < 1 - α := sub_pos.mpr hα₁; positivity
      have := mul_lt_mul_of_pos_left hinner_lt hcoeff; linarith
    have hx₀_align : densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d)) :=
      hz_eq ▸ hz_align
    exact ⟨hx₀_align,
      exists_radiallySymmetric_wrt_of_fix hd hm₀ hm₁ hα₀.le hα₁ x₀ x₀ hρ hmin hx₀_align⟩

/-- For every probability measure `μ` on `S^d` (`d ≥ 1`, `0 < m < 1`, `κ > 0`) and any fixed pole
`x₀ ∈ S^d`, there exists `ν ∈ admissibleSymSet d x₀` with `E[ν] ≤ E[μ]`. -/
theorem exists_mem_admissibleSymSet_energy_le {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 < κ) (x₀ : S(d)) (μ : Measure S(d))
    [IsProbabilityMeasure μ] :
    ∃ ν ∈ admissibleSymSet d x₀,
      sphereFastDiffusionEnergy d m κ ν ≤ sphereFastDiffusionEnergy d m κ μ := by
  let μs := μ.singularPart dS(d); let μa := dS(d).withDensity (μ.rnDeriv dS(d))
  have hμ_decomp : μ = μs + μa :=
    @Measure.haveLebesgueDecomposition_add _ _ μ dS(d)
      (Measure.haveLebesgueDecomposition_of_sigmaFinite μ dS(d))
  set α : ℝ := μs.real Set.univ; have hα₀ : 0 ≤ α := measureReal_nonneg
  have hμa_mass : μa.real Set.univ = 1 - α := by
    have h1 : μs.real Set.univ + μa.real Set.univ = 1 := by
      rw [← measureReal_add_apply, ← hμ_decomp, probReal_univ]
    linarith
  have hα₁ : α ≤ 1 := by linarith [measureReal_nonneg (μ := μa) (s := Set.univ)]
  rcases eq_or_lt_of_le hα₁ with hα_eq1 | hα_lt1
  · have hμa_zero : μa Set.univ = 0 :=
      (ENNReal.toReal_eq_zero_iff (μa Set.univ)).mp (show μa.real Set.univ = 0 by linarith)
        |>.resolve_right (measure_ne_top μa _)
    have hdens0 : sphereAcDensity d μ =ᵐ[dS(d)] 0 := by
      have hrn0 := (withDensity_eq_zero_iff (Measure.measurable_rnDeriv μ dS(d)).aemeasurable).mp
        (Measure.measure_univ_eq_zero.mp hμa_zero)
      filter_upwards [hrn0] with x hx
      rw [sphereAcDensity_def, hx, Pi.zero_apply, ENNReal.toReal_zero, Pi.zero_apply]
    have hEμ_nn : 0 ≤ sphereFastDiffusionEnergy d m κ μ := by
      rw [sphereFastDiffusionEnergy_eq_barycenter_form]
      have hint0 : ∫ x, sphereAcDensity d μ x ^ m ∂dS(d) = 0 :=
        integral_eq_zero_of_ae (hdens0.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, Real.zero_rpow hm₀.ne'])
      have hcm : ‖sphereBarycenter d μ‖ ^ 2 ≤ 1 := by
        nlinarith [norm_sphereBarycenter_le_one d μ, norm_nonneg (sphereBarycenter d μ)]
      rw [hint0, mul_zero, zero_sub]; nlinarith
    obtain ⟨t, ht_pos, ht_le, hneg⟩ := exists_dirac_unif_mix_energy_neg hd hm₀ hm₁ hκ x₀
    have hmix_eq : mixedSphereMeasure d (1 - t) x₀ (fun _ ↦ (TauCeti.roundSphereVolume d)⁻¹) =
        ENNReal.ofReal (1 - t) • Measure.dirac x₀ +
          ENNReal.ofReal t • TauCeti.Probability.uniformSphereMeasure E(d) := by
      rw [mixedSphereMeasure_def, sub_sub_cancel, uniformSphereMeasure_eq_acSphereMeasure d]
    refine ⟨mixedSphereMeasure d (1 - t) x₀ (fun _ ↦ (TauCeti.roundSphereVolume d)⁻¹), ?_, ?_⟩
    · rw [mem_admissibleSymSet_iff]
      exact ⟨1 - t, _, sub_nonneg.mpr ht_le, by linarith, isSphereProbDensity_unif d,
        by simp [densityBarycenter_unif d], rfl⟩
    · rw [hmix_eq]; linarith
  · have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
    let ρ₀ : S(d) → ℝ := fun x ↦ (1 - α)⁻¹ * sphereAcDensity d μ x
    have hρ₀ : IsSphereProbDensity d ρ₀ := by
      rw [isSphereProbDensity_iff]
      exact ⟨Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr h1α_pos.le)
        (sphereAcDensity_nonneg d μ x), (integrable_sphereAcDensity d μ).const_mul _, by
        dsimp only [ρ₀]; rw [integral_const_mul, integral_sphereAcDensity_eq, probReal_univ]
        exact inv_mul_cancel₀ h1α_pos.ne'⟩
    let z : S(d) := TauCeti.sphereDirection x₀ (densityBarycenter d ρ₀)
    set r₀ : ℝ := ‖densityBarycenter d ρ₀‖
    have hz_align : densityBarycenter d ρ₀ = r₀ • (z : E(d)) :=
      (TauCeti.norm_smul_sphereDirection x₀ _).symm
    obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_align_unit x₀ z
    let ρ : S(d) → ℝ := ρ₀ ∘ Subtype.map R fun _ hx ↦ by simpa using hx
    have hρ : IsSphereProbDensity d ρ := isSphereProbDensity_comp_linearIsometryEquiv R hρ₀
    have hρ_bar : densityBarycenter d ρ = r₀ • (x₀ : E(d)) := by
      rw [densityBarycenter_comp_linearIsometryEquiv R hρ₀, hz_align, map_smul,
        show R.symm (z : E(d)) = (x₀ : E(d)) by rw [R.symm_apply_eq]; exact hR.symm]
    have hρ_align : densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d)) := by
      rw [hρ_bar, norm_smul, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
    refine ⟨mixedSphereMeasure d α x₀ ρ, ?_, ?_⟩
    · rw [mem_admissibleSymSet_iff]; exact ⟨α, ρ, hα₀, hα_lt1, hρ, hρ_align, rfl⟩
    have hent_eq : ∫ x, (1 - α) ^ m * ρ x ^ m ∂dS(d) = ∫ x, sphereAcDensity d μ x ^ m ∂dS(d) := by
      rw [integral_const_mul]
      change (1 - α) ^ m * ∫ x, (ρ₀ (Subtype.map R (fun _ hx ↦ by simpa using hx) x)) ^ m
        ∂dS(d) = _
      rw [(measurePreserving_subtypeMap_linearIsometryEquiv R).integral_comp
        (measurableEmbedding_subtypeMap_linearIsometryEquiv R) (fun x ↦ ρ₀ x ^ m),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [ρ₀]
      rw [Real.mul_rpow (inv_nonneg.mpr h1α_pos.le) (sphereAcDensity_nonneg d μ x), ← mul_assoc,
        Real.inv_rpow h1α_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h1α_pos m).ne', one_mul]
    have hμa_eq : μa = ENNReal.ofReal (1 - α) • acSphereMeasure d ρ₀ := by
      rw [acSphereMeasure_def, ← withDensity_smul _
        ((measurable_sphereAcDensity d μ).const_mul _ |>.ennreal_ofReal)]
      refine withDensity_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top μ dS(d)] with x hx
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul h1α_pos.le, ← mul_assoc,
        mul_inv_cancel₀ h1α_pos.ne', one_mul, sphereAcDensity_def, ENNReal.ofReal_toReal hx.ne]
    have hμ_bar : sphereBarycenter d μ =
        sphereBarycenter d μs + (1 - α) • densityBarycenter d ρ₀ := by
      have : IsProbabilityMeasure (acSphereMeasure d ρ₀) :=
        isProbabilityMeasure_acSphereMeasure d hρ₀
      have : IsFiniteMeasure (ENNReal.ofReal (1 - α) • acSphereMeasure d ρ₀) :=
        Measure.smul_finite _ ENNReal.ofReal_ne_top
      rw [hμ_decomp, sphereBarycenter_add, hμa_eq, sphereBarycenter_smul d h1α_pos.le,
        sphereBarycenter_acSphereMeasure d hρ₀]
    have hμs_le : ‖sphereBarycenter d μs‖ ≤ α := by
      rw [sphereBarycenter_def]
      exact (norm_integral_le_integral_norm _).trans_eq (by simp [α, norm_eq_of_mem_sphere])
    have hnorm_le : ‖sphereBarycenter d μ‖ ≤
        ‖sphereBarycenter d (mixedSphereMeasure d α x₀ ρ)‖ := by
      have hν_norm : ‖sphereBarycenter d (mixedSphereMeasure d α x₀ ρ)‖ = α + (1 - α) * r₀ := by
        rw [sphereBarycenter_mixedSphereMeasure d hα₀ hα₁ x₀ hρ, hρ_bar, smul_smul, ← add_smul,
          norm_smul, norm_eq_of_mem_sphere x₀, mul_one,
          Real.norm_of_nonneg (add_nonneg hα₀ (mul_nonneg h1α_pos.le (norm_nonneg _)))]
      rw [hν_norm, hμ_bar]
      calc ‖sphereBarycenter d μs + (1 - α) • densityBarycenter d ρ₀‖
          ≤ ‖sphereBarycenter d μs‖ + ‖(1 - α) • densityBarycenter d ρ₀‖ := norm_add_le _ _
        _ = ‖sphereBarycenter d μs‖ + (1 - α) * r₀ := by
            rw [norm_smul, Real.norm_of_nonneg h1α_pos.le]
        _ ≤ α + (1 - α) * r₀ := by linarith
    rw [sphereFastDiffusionEnergy_mixedSphereMeasure hd m κ hα₀ hα₁ x₀ hρ,
      sphereFastDiffusionEnergy_eq_barycenter_form, hent_eq]
    have hsq : ‖sphereBarycenter d μ‖ ^ 2 ≤
        ‖sphereBarycenter d (mixedSphereMeasure d α x₀ ρ)‖ ^ 2 := by
      nlinarith [norm_nonneg (sphereBarycenter d μ),
        norm_nonneg (sphereBarycenter d (mixedSphereMeasure d α x₀ ρ))]
    nlinarith

/-- **Admissible-set infimum reduction (line 302)**: in dimension `d ≥ 1` with `0 < m < 1` and
`κ > 0`, the infimum of `sphereFastDiffusionEnergy d m κ` over `admissibleSymSet d x₀` equals its
infimum over all probability measures on `S^d`. -/
theorem sInf_admissibleSymSet_eq_sInf_isProbabilityMeasure {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hκ : 0 < κ) (x₀ : S(d)) :
    sInf (sphereFastDiffusionEnergy d m κ '' admissibleSymSet d x₀) =
      sInf (sphereFastDiffusionEnergy d m κ '' {μ : Measure S(d) | IsProbabilityMeasure μ}) := by
  have hsub : admissibleSymSet d x₀ ⊆ {μ : Measure S(d) | IsProbabilityMeasure μ} := by
    intro μ hμ; rw [mem_admissibleSymSet_iff] at hμ
    obtain ⟨α, ρ, hα₀, hα₁, hρ, _, rfl⟩ := hμ
    exact isProbabilityMeasure_mixedSphereMeasure d hα₀ hα₁.le x₀ hρ
  have hbdd := bddBelow_sphereFastDiffusionEnergy d hm₀ hm₁ hκ.le
  have hne_sym : (sphereFastDiffusionEnergy d m κ '' admissibleSymSet d x₀).Nonempty := by
    obtain ⟨ν, hν, _⟩ := exists_mem_admissibleSymSet_energy_le hd hm₀ hm₁ hκ x₀ (Measure.dirac x₀)
    exact ⟨_, ν, hν, rfl⟩
  refine le_antisymm ?_ (csInf_le_csInf hbdd hne_sym (Set.image_mono hsub))
  refine le_csInf (hne_sym.mono (Set.image_mono hsub)) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨ν, hν, hle⟩ := @exists_mem_admissibleSymSet_energy_le d hd m κ hm₀ hm₁ hκ x₀ μ hμ
  exact (csInf_le (hbdd.mono (Set.image_mono hsub)) ⟨ν, hν, rfl⟩).trans hle

end RadialSymmetry

end Papers.arxiv_2512_18358

end
