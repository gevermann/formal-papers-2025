module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23227.Defs
public import Papers.arxiv_2509_23227.SphereZonal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stability of the Uniform Distribution on the Sphere

This module establishes the center-of-mass reformulation of the diffusion-aggregation free energy,
variational stationarity and first/second variation identities around $\rho_{\mathrm{uni}}$ on
$\mathbb{S}^d$, the sharp Rayleigh-quotient minimization on zero-mean $L^2(\mathbb{S}^d)$
perturbations with dipolar mode characterization and Onsager linear-diffusion consistency, and
linear and nonlinear $L^\infty$-local stability and instability thresholds at
$\kappa_1 = \frac{m(d+1)}{|\mathbb{S}^d|^{m-1}}$ under standard Lean axioms.

## Main declarations

* `freeEnergy_eq_entropy_sub_centerOfMass_sq`, `extFreeEnergy_eq_ofReal_freeEnergy`,
  `extFreeEnergy_eq_top_of_not_integrable`, `freeEnergy_uniformDensity`,
  `isEquilibrium_uniformDensity`.
* `isProbDensity_uniformDensity_add_smul`, `hasDerivAt_freeEnergy_uniformDensity_add`,
  `secondDeriv_freeEnergy_uniformDensity`, `secondDeriv_freeEnergy_curve_at_zero`.
* `integral_sub_proj_centerOfMass_sq`, `norm_centerOfMass_sq_le`, `zeroMeanNonzeroL2_smul_inner`,
  `calF_smul_inner`, `calF_eq_min_iff`, `iInf_extCalF`, `sInf_calF`,
  `hasDerivAt_linearFreeEnergy_uniformDensity_add`,
  `secondDeriv_linearFreeEnergy_uniformDensity`, `calF_ge_of_linear_secondVar_nonneg`.
* `kappa1_pos`, `isSecondOrderStable_uniformDensity_iff`, `isStrictLInftyLocalMin_uniformDensity`,
  `isLInftyLocalMin_uniformDensity`, `not_isLInftyLocalMin_uniformDensity_of_gt`,
  `kappa1_one`, `tendsto_kappa1_nhdsGT_one`.

## Source correspondence

* `arXiv:2509.23227`, `main.tex`: `\label{eqn:energy-s}`, `\label{rmk:lin-consist}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Energy center-of-mass reformulation, extended energy bridge, and uniform equilibrium -/

private lemma integrable_smul_coe {d : ℕ} {ρ : UnitSphere d → ℝ}
    (hρ : Integrable ρ (sphereMeasure d)) :
    Integrable (fun x : UnitSphere d ↦ ρ x • (x : AmbientSpace d)) (sphereMeasure d) :=
  hρ.norm.mono' (hρ.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])

private lemma inner_centerOfMass_eq_integral {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : Integrable ψ (sphereMeasure d)) (v : AmbientSpace d) :
    ⟪v, centerOfMass d ψ⟫ = ∫ x, ⟪v, (x : AmbientSpace d)⟫ * ψ x ∂sphereMeasure d := by
  have hclm := (innerSL ℝ v).integral_comp_comm (integrable_smul_coe hψ)
  rw [innerSL_apply_apply, ← centerOfMass_def] at hclm
  exact hclm.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [innerSL_apply_apply, real_inner_smul_right, mul_comm]))

private lemma centerOfMass_const_add_mul {d : ℕ} (a b : ℝ) {φ : UnitSphere d → ℝ}
    (hφ : Integrable φ (sphereMeasure d)) :
    centerOfMass d (fun x ↦ a + b * φ x) = b • centerOfMass d φ := by
  rw [centerOfMass_def, centerOfMass_def]
  have ha := integrable_smul_coe (integrable_const (μ := sphereMeasure d) a)
  have hb : Integrable (fun x : UnitSphere d ↦ b • (φ x • (x : AmbientSpace d)))
      (sphereMeasure d) :=
    (integrable_smul_coe (hφ.const_mul b)).congr (ae_of_all _ fun x ↦ by simp [mul_smul])
  have heq : (fun x : UnitSphere d ↦ (a + b * φ x) • (x : AmbientSpace d)) =
      fun x : UnitSphere d ↦ a • (x : AmbientSpace d) + b • (φ x • (x : AmbientSpace d)) := by
    ext x; simp [add_smul, mul_smul]
  rw [heq, integral_add ha hb, integral_smul, integral_coe_sphereMeasure, smul_zero, zero_add,
    integral_smul]

private lemma integrable_interaction_prod {d : ℕ} {ρ : UnitSphere d → ℝ}
    (hρ : Integrable ρ (sphereMeasure d)) :
    Integrable (fun p : UnitSphere d × UnitSphere d ↦
      ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2)
      ((sphereMeasure d).prod (sphereMeasure d)) := by
  have hprod := hρ.mul_prod hρ
  have hcont : Continuous fun p : UnitSphere d × UnitSphere d ↦
      ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2
  refine (hprod.norm.const_mul 4).mono'
    ((hcont.aestronglyMeasurable.fun_mul hprod.aestronglyMeasurable).congr
      (ae_of_all _ fun p ↦ by dsimp only; ring)) (ae_of_all _ fun p ↦ ?_)
  have h4 : ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 ≤ 4 := by
    rw [norm_sub_sq_unitSphere]; linarith [(inner_mem_Icc_unitSphere p.1 p.2).1]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
    mul_assoc]
  exact mul_le_mul_of_nonneg_right h4 (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma integral_interaction_prod {d : ℕ} {ρ : UnitSphere d → ℝ}
    (hρ : Integrable ρ (sphereMeasure d)) :
    (∫ p : UnitSphere d × UnitSphere d,
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2
        ∂(sphereMeasure d).prod (sphereMeasure d)) =
      2 * (∫ x, ρ x ∂sphereMeasure d) ^ 2 - 2 * ‖centerOfMass d ρ‖ ^ 2 := by
  rw [integral_prod _ (integrable_interaction_prod hρ)]
  have hslice (x : UnitSphere d) :
      (∫ y : UnitSphere d,
          ‖(x : AmbientSpace d) - (y : AmbientSpace d)‖ ^ 2 * ρ x * ρ y ∂sphereMeasure d) =
        2 * ρ x * (∫ y, ρ y ∂sphereMeasure d) -
          2 * ⟪centerOfMass d ρ, ρ x • (x : AmbientSpace d)⟫ := by
    have h2 : Integrable (fun y : UnitSphere d ↦ ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫ * ρ y)
        (sphereMeasure d) := hρ.norm.mono'
      ((continuous_const.inner continuous_subtype_val).aestronglyMeasurable.fun_mul
        hρ.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right (abs_le.mpr (inner_mem_Icc_unitSphere x y))
          (abs_nonneg _))
    have hfun : (fun y : UnitSphere d ↦
          ‖(x : AmbientSpace d) - (y : AmbientSpace d)‖ ^ 2 * ρ x * ρ y) =
        fun y ↦ (2 * ρ x) * ρ y -
          (2 * ρ x) * (⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫ * ρ y) :=
      funext fun y ↦ by rw [norm_sub_sq_unitSphere]; ring
    rw [hfun, integral_sub (hρ.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul, ← inner_centerOfMass_eq_integral hρ, real_inner_smul_right,
      real_inner_comm]; ring
  simp_rw [hslice]
  have hint2 : Integrable
      (fun x : UnitSphere d ↦ 2 * ⟪centerOfMass d ρ, ρ x • (x : AmbientSpace d)⟫)
      (sphereMeasure d) :=
    ((innerSL ℝ (centerOfMass d ρ)).integrable_comp (integrable_smul_coe hρ)).const_mul 2
  have hclm := (innerSL ℝ (centerOfMass d ρ)).integral_comp_comm (integrable_smul_coe hρ)
  simp only [innerSL_apply_apply, ← centerOfMass_def, real_inner_self_eq_norm_sq] at hclm
  rw [integral_sub ((hρ.const_mul 2).mul_const _) hint2, integral_mul_const, integral_const_mul,
    integral_const_mul, hclm]; ring

/-- Center-of-mass representation of `freeEnergy` for any integrable function of unit integral. -/
theorem freeEnergy_eq_of_integral_eq_one {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (hρ : Integrable ρ (sphereMeasure d)) (hmass : ∫ x, ρ x ∂sphereMeasure d = 1) :
    freeEnergy d m κ ρ = (1 / (m - 1)) * (∫ x, ρ x ^ m ∂sphereMeasure d) -
      (κ / 2) * ‖centerOfMass d ρ‖ ^ 2 + κ / 2 := by
  rw [freeEnergy_def, integral_interaction_prod hρ, hmass]; ring

/-- Center-of-mass reformulation of `freeEnergy` for any probability density on $\mathbb{S}^d$. -/
theorem freeEnergy_eq_entropy_sub_centerOfMass_sq {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) :
    freeEnergy d m κ ρ = (1 / (m - 1)) * ∫ x, ρ x ^ m ∂sphereMeasure d -
      (κ / 2) * ‖centerOfMass d ρ‖ ^ 2 + κ / 2 :=
  let ⟨h1, _, h3⟩ := isProbDensity_iff.mp hρ; freeEnergy_eq_of_integral_eq_one h1 h3

/-- Almost-everywhere congruence for `freeEnergy`. -/
theorem freeEnergy_congr_ae {d : ℕ} {m κ : ℝ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (h : ρ₁ =ᵐ[sphereMeasure d] ρ₂) : freeEnergy d m κ ρ₁ = freeEnergy d m κ ρ₂ := by
  rw [freeEnergy_def, freeEnergy_def,
    integral_congr_ae (h.mono fun x hx ↦ by rw [show ρ₁ x = ρ₂ x from hx])]
  congr 2; apply integral_congr_ae
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h] with p hp1 hp2
  rw [show ρ₁ p.1 = ρ₂ p.1 from hp1, show ρ₁ p.2 = ρ₂ p.2 from hp2]

/-- Almost-everywhere congruence for `extFreeEnergy`. -/
theorem extFreeEnergy_congr_ae {d : ℕ} {m κ : ℝ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (h : ρ₁ =ᵐ[sphereMeasure d] ρ₂) : extFreeEnergy d m κ ρ₁ = extFreeEnergy d m κ ρ₂ := by
  rw [extFreeEnergy_def, extFreeEnergy_def,
    lintegral_congr_ae (h.mono fun x hx ↦ by rw [show ρ₁ x = ρ₂ x from hx])]
  congr 2; apply lintegral_congr_ae
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h] with p hp1 hp2
  rw [show ρ₁ p.1 = ρ₂ p.1 from hp1, show ρ₁ p.2 = ρ₂ p.2 from hp2]

private lemma aestronglyMeasurable_rpow_of_nonneg_ae {d : ℕ} {m : ℝ} (hm : 0 ≤ m)
    {ρ : UnitSphere d → ℝ} (hmeas : AEStronglyMeasurable ρ (sphereMeasure d))
    (hnonneg : ∀ᵐ x ∂sphereMeasure d, 0 ≤ ρ x) :
    AEStronglyMeasurable (fun x ↦ ρ x ^ m) (sphereMeasure d) :=
  (((continuous_id.max (continuous_const (y := (0 : ℝ)))).rpow_const
    fun _ ↦ Or.inr hm).comp_aestronglyMeasurable hmeas).congr
    (hnonneg.mono fun x hx ↦ by dsimp only [Function.comp_apply, id_eq]; rw [max_eq_left hx])

/-- For $m > 1$, $\kappa \ge 0$, and $L^m$-integrable probability density $\rho$, `extFreeEnergy`
coincides with `ENNReal.ofReal (freeEnergy d m κ ρ)`. -/
theorem extFreeEnergy_eq_ofReal_freeEnergy {d : ℕ} {m κ : ℝ} (hm : 1 < m) (hκ : 0 ≤ κ)
    {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ)
    (hint : Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d)) :
    extFreeEnergy d m κ ρ = ENNReal.ofReal (freeEnergy d m κ ρ) := by
  rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, -⟩
  rw [extFreeEnergy_def, freeEnergy_def]
  have hm_pos : 0 < 1 / (m - 1) := div_pos one_pos (sub_pos.mpr hm)
  have hκ4 : 0 ≤ κ / 4 := div_nonneg hκ (by positivity)
  have hnn_m : 0 ≤ᵐ[sphereMeasure d] fun x ↦ ρ x ^ m := hρ_nn.mono fun x hx ↦ Real.rpow_nonneg hx m
  have hnn_prod : 0 ≤ᵐ[(sphereMeasure d).prod (sphereMeasure d)]
      fun p : UnitSphere d × UnitSphere d ↦
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hρ_nn,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hρ_nn] with p hp1 hp2
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hp1) hp2
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_m,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_interaction_prod hρ_int) hnn_prod,
    ← ENNReal.ofReal_mul hm_pos.le, ← ENNReal.ofReal_mul hκ4,
    ← ENNReal.ofReal_add (mul_nonneg hm_pos.le (integral_nonneg_of_ae hnn_m))
      (mul_nonneg hκ4 (integral_nonneg_of_ae hnn_prod))]

/-- For $m > 1$ and any probability density $\rho \notin L^m(\mathbb{S}^d)$, `extFreeEnergy` is
$\infty$. -/
theorem extFreeEnergy_eq_top_of_not_integrable {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ)
    (hnot : ¬ Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d)) :
    extFreeEnergy d m κ ρ = ⊤ := by
  rcases isProbDensity_iff.mp hρ with ⟨hρ_int, hρ_nn, -⟩
  rw [extFreeEnergy_def]
  have hnn : 0 ≤ᵐ[sphereMeasure d] fun x ↦ ρ x ^ m := hρ_nn.mono fun x hx ↦ Real.rpow_nonneg hx m
  have htop : ∫⁻ x, ENNReal.ofReal (ρ x ^ m) ∂sphereMeasure d = ⊤ := by
    by_contra hlt
    refine hnot ⟨aestronglyMeasurable_rpow_of_nonneg_ae (by linarith) hρ_int.aestronglyMeasurable
      hρ_nn, lt_of_le_of_lt (lintegral_mono_ae (hnn.mono fun x hx ↦ ?_))
        (lt_top_iff_ne_top.mpr hlt)⟩
    rw [Real.eNorm_eq_ofReal hx]
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos one_pos (sub_pos.mpr hm))).ne',
    top_add]

/-- Free energy of the uniform distribution $\rho_{\mathrm{uni}}$ on $\mathbb{S}^d$. -/
theorem freeEnergy_uniformDensity (d : ℕ) (m κ : ℝ) :
    freeEnergy d m κ (uniformDensity d) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) + κ / 2 := by
  rw [freeEnergy_eq_entropy_sub_centerOfMass_sq (isProbDensity_uniformDensity d),
    centerOfMass_uniformDensity, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  congr 2; have hV := TauCeti.roundSphereVolume_pos d
  have hrpow : TauCeti.roundSphereVolume d ^ m =
      TauCeti.roundSphereVolume d ^ (m - 1) * TauCeti.roundSphereVolume d := by
    rw [← Real.rpow_add_one hV.ne']; congr 1; ring
  rw [uniformDensity_def, integral_const, sphereMeasure_real_univ, smul_eq_mul, one_div, one_div,
    Real.inv_rpow hV.le, hrpow]
  field_simp [hV.ne', (Real.rpow_pos_of_pos hV (m - 1)).ne']

private lemma rpow_add_le_mul_add {m : ℝ} (hm : 0 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have hle : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := Real.rpow_le_rpow (by positivity) hle hm
    _ = 2 ^ m * max a b ^ m := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
      gcongr; rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
        linarith [Real.rpow_nonneg ha m, Real.rpow_nonneg hb m]

/-- The uniform density $\rho_{\mathrm{uni}}$ is a variational equilibrium for every $m > 1$. -/
theorem isEquilibrium_uniformDensity {d : ℕ} {m κ : ℝ} (hm : 1 < m) :
    IsEquilibrium d m κ (uniformDensity d) := by
  rw [isEquilibrium_iff]
  have huni := isProbDensity_iff.mp (isProbDensity_uniformDensity d)
  refine ⟨isProbDensity_uniformDensity d, by rw [uniformDensity_def]; exact integrable_const _,
    fun ν hν hνm ↦ ⟨0, ?_, le_rfl⟩⟩
  rcases isProbDensity_iff.mp hν with ⟨hν_int, hν_nn, hν_mass⟩
  set u₀ : ℝ := 1 / TauCeti.roundSphereVolume d
  have hu₀ : 0 < u₀ := div_pos one_pos (TauCeti.roundSphereVolume_pos d)
  have hu₀_mass : ∫ _, u₀ ∂sphereMeasure d = 1 := by simpa [uniformDensity_def, u₀] using huni.2.2
  let ρt : ℝ → UnitSphere d → ℝ := fun t x ↦ (1 - t) * u₀ + t * ν x
  have hρt_int (t : ℝ) : Integrable (ρt t) (sphereMeasure d) :=
    Integrable.add (integrable_const ((1 - t) * u₀)) (hν_int.const_mul t)
  have hE (t : ℝ) : freeEnergy d m κ (ρt t) = (1 / (m - 1)) * (∫ x, ρt t x ^ m ∂sphereMeasure d) -
      (κ / 2) * (t ^ 2 * ‖centerOfMass d ν‖ ^ 2) + κ / 2 := by
    have hmass : ∫ x, ρt t x ∂sphereMeasure d = 1 := by
      change ∫ x, ((1 - t) * u₀ + t * ν x) ∂sphereMeasure d = 1
      rw [integral_add (integrable_const _) (hν_int.const_mul t), integral_const_mul,
        integral_const_mul, hu₀_mass, hν_mass]; ring
    rw [freeEnergy_eq_of_integral_eq_one (hρt_int t) hmass,
      centerOfMass_const_add_mul ((1 - t) * u₀) t hν_int, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  let g : ℝ → ℝ := fun t ↦ ∫ x, ρt t x ^ m ∂sphereMeasure d
  suffices hg : HasDerivWithinAt g 0 (Set.Ici 0) 0 by
    have hquad : HasDerivWithinAt
        (fun t : ℝ ↦ (κ / 2) * (t ^ 2 * ‖centerOfMass d ν‖ ^ 2)) 0 (Set.Ici 0) 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖centerOfMass d ν‖ ^ 2)).const_mul
        (κ / 2)).hasDerivWithinAt
    have hcomb : HasDerivWithinAt
        (fun t : ℝ ↦ (1 / (m - 1)) * g t - (κ / 2) * (t ^ 2 * ‖centerOfMass d ν‖ ^ 2) + κ / 2)
        0 (Set.Ici 0) 0 :=
      (((hg.const_mul (1 / (m - 1))).fun_sub hquad).add_const (κ / 2)).congr_deriv (by ring)
    exact hcomb.congr
      (fun t _ ↦ (freeEnergy_congr_ae (ae_of_all _ fun x ↦ by
        simp [ρt, uniformDensity_apply, u₀])).trans (hE t))
      ((freeEnergy_congr_ae (ae_of_all _ fun x ↦ by
        simp [ρt, uniformDensity_apply, u₀])).trans (hE 0))
  have hIoi : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hIoi]
  let bound : UnitSphere d → ℝ := fun x ↦ m * (2 ^ m * (u₀ ^ m + max (ν x) 0 ^ m))
  have hbound_int : Integrable bound (sphereMeasure d) :=
    ((Integrable.add (integrable_const (u₀ ^ m))
      (hνm.congr (hν_nn.mono fun x hx ↦ by dsimp only; rw [max_eq_left hx]))).const_mul
        (2 ^ m)).const_mul m
  have hzero_int : ∫ x, m * u₀ ^ (m - 1) * (ν x - u₀) ∂sphereMeasure d = 0 := by
    rw [integral_const_mul, integral_sub hν_int (integrable_const u₀), hν_mass, hu₀_mass,
      sub_self, mul_zero]
  suffices hlim : Tendsto (slope g 0) (𝓝[>] 0)
      (𝓝 (∫ x, m * u₀ ^ (m - 1) * (ν x - u₀) ∂sphereMeasure d)) by rwa [hzero_int] at hlim
  let F : ℝ → UnitSphere d → ℝ := fun t x ↦ (ρt t x ^ m - u₀ ^ m) / t
  have hφ_d (x : UnitSphere d) (s : ℝ) (hs : ρt s x ≠ 0) :
      HasDerivAt (fun r ↦ ρt r x ^ m) (m * ρt s x ^ (m - 1) * (ν x - u₀)) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) * u₀ + r * ν x) (ν x - u₀) s :=
      ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const u₀).fun_add
        ((hasDerivAt_id s).mul_const (ν x))).congr_deriv (by ring)
    exact (hlin.rpow_const (p := m) (Or.inl hs)).congr_deriv (by dsimp only [ρt]; ring)
  have hslope_eq : (fun t ↦ ∫ x, F t x ∂sphereMeasure d) =ᶠ[𝓝[>] 0] slope g 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    rw [slope_def_field, sub_zero]
    have ht_int : Integrable (fun x ↦ ρt t x ^ m) (sphereMeasure d) :=
      (hbound_int.const_mul (1 / m)).mono'
        (aestronglyMeasurable_rpow_of_nonneg_ae (by linarith) (hρt_int t).aestronglyMeasurable
          (hν_nn.mono fun x hx ↦ by dsimp [ρt]; nlinarith [ht.1, ht.2]))
        (hν_nn.mono fun x hx ↦ by
          have hpos : 0 ≤ ρt t x := by dsimp [ρt]; nlinarith [ht.1, ht.2]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos m)]
          calc ρt t x ^ m ≤ (u₀ + max (ν x) 0) ^ m := Real.rpow_le_rpow hpos
                (by rw [max_eq_left hx]; dsimp [ρt]; nlinarith [ht.1, ht.2]) (by linarith)
            _ ≤ 2 ^ m * (u₀ ^ m + max (ν x) 0 ^ m) :=
                rpow_add_le_mul_add (by linarith) hu₀.le (le_max_right _ _)
            _ = 1 / m * bound x := by dsimp [bound]; field_simp [(by linarith : m ≠ 0)])
    rw [show g 0 = ∫ _, u₀ ^ m ∂sphereMeasure d by simp [g, ρt],
      ← integral_sub ht_int (integrable_const _), ← integral_div]
  refine (tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_).congr'
    hslope_eq
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    exact (continuous_id.div_const t).comp_aestronglyMeasurable
      ((aestronglyMeasurable_rpow_of_nonneg_ae (by linarith) (hρt_int t).aestronglyMeasurable
        (hν_nn.mono fun x hx ↦ by dsimp [ρt]; nlinarith [ht.1, ht.2])).fun_sub
          aestronglyMeasurable_const)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    filter_upwards [hν_nn] with x hx
    have hd_on (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) :=
      hφ_d x s (by
        dsimp [ρt]; exact (by nlinarith [hs.1, hs.2, ht.2] : 0 < (1 - s) * u₀ + s * ν x).ne')
    obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (fun r ↦ ρt r x ^ m)
      (fun s ↦ m * ρt s x ^ (m - 1) * (ν x - u₀)) ht.1
      (fun s hs ↦ (hd_on s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hd_on s (Ioo_subset_Icc_self hs))
    have hq : F t x = m * ρt c x ^ (m - 1) * (ν x - u₀) := by simpa [F, ρt] using hmvt.symm
    have hc_pos : 0 ≤ ρt c x := by dsimp [ρt]; nlinarith [hc.1, hc.2, ht.2]
    rw [hq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < m),
      abs_of_nonneg (Real.rpow_nonneg hc_pos _)]
    calc m * ρt c x ^ (m - 1) * |ν x - u₀| ≤ m * (u₀ + ν x) ^ (m - 1) * (u₀ + ν x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hc_pos (by dsimp [ρt]; nlinarith [hc.1, hc.2, ht.2, hx, hu₀])
              (by linarith)) (by positivity))
            (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
      _ = m * (u₀ + ν x) ^ m := by
          rw [mul_assoc, ← Real.rpow_add_one (by positivity : u₀ + ν x ≠ 0)]; ring_nf
      _ ≤ bound x := by
          dsimp [bound]; rw [max_eq_left hx]
          exact mul_le_mul_of_nonneg_left (rpow_add_le_mul_add (by linarith) hu₀.le hx)
            (by positivity)
  · filter_upwards [hν_nn] with x _
    have hφ0 : HasDerivAt (fun r ↦ ρt r x ^ m) (m * u₀ ^ (m - 1) * (ν x - u₀)) 0 := by
      simpa [ρt] using hφ_d x 0 (by simp [ρt, hu₀.ne'])
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hφ0.hasDerivWithinAt (s := Set.Ici 0))
    rw [hIoi] at hsl
    exact hsl.congr' (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
      simp [slope_def_field, F, ρt])

/-! ### First and second variations around the uniform distribution -/

private lemma ae_abs_le_toReal_eLpNorm_top {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : MemLp ψ ⊤ (sphereMeasure d)) :
    ∀ᵐ x ∂sphereMeasure d, |ψ x| ≤ (eLpNorm ψ ⊤ (sphereMeasure d)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := sphereMeasure d) (f := ψ)] with x hx
  rw [← eLpNorm_exponent_top hψ.aestronglyMeasurable] at hx
  have h := ENNReal.toReal_mono hψ.eLpNorm_lt_top.ne hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h

private lemma exists_bounded_ae_eq_of_memLp_top {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : MemLp ψ ⊤ (sphereMeasure d)) :
    ∃ φ : UnitSphere d → ℝ, φ =ᵐ[sphereMeasure d] ψ ∧ AEStronglyMeasurable φ (sphereMeasure d) ∧
      ∀ x, |φ x| ≤ (eLpNorm ψ ⊤ (sphereMeasure d)).toReal := by
  set M := (eLpNorm ψ ⊤ (sphereMeasure d)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨fun x ↦ max (min (ψ x) M) (-M), ?_,
    ((continuous_id.min (continuous_const (y := M))).max
      (continuous_const (y := -M))).comp_aestronglyMeasurable hψ.aestronglyMeasurable,
    fun _ ↦ abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩⟩
  filter_upwards [ae_abs_le_toReal_eLpNorm_top hψ] with x hx
  rcases abs_le.mp hx with ⟨h1, h2⟩; rw [min_eq_left h2, max_eq_left h1]

private lemma uniformDensity_add_mem_Icc {d : ℕ} {φ : UnitSphere d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x, |φ x| ≤ M) (x : UnitSphere d) {ε : ℝ}
    (hε : ε ∈ Metric.ball (0 : ℝ) (1 / (2 * TauCeti.roundSphereVolume d * (M + 1)))) :
    1 / (2 * TauCeti.roundSphereVolume d) ≤ uniformDensity d x + ε * φ x ∧
      uniformDensity d x + ε * φ x ≤ 3 / (2 * TauCeti.roundSphereVolume d) := by
  set V := TauCeti.roundSphereVolume d
  have hV : 0 < V := TauCeti.roundSphereVolume_pos d
  rw [uniformDensity_apply]
  have hr : 0 < 1 / (2 * V * (M + 1)) := by positivity
  have hε_le : |ε| ≤ 1 / (2 * V * (M + 1)) := by
    have h := (mem_ball_zero_iff.mp hε).le; rwa [Real.norm_eq_abs] at h
  have hmul : |ε * φ x| ≤ 1 / (2 * V) := by
    rw [abs_mul]
    calc |ε| * |φ x| ≤ (1 / (2 * V * (M + 1))) * (M + 1) :=
          (mul_le_mul hε_le (hbd x) (abs_nonneg _) hr.le).trans
            (mul_le_mul_of_nonneg_left (by linarith) hr.le)
      _ = 1 / (2 * V) := by field_simp [hV.ne', (by linarith : M + 1 ≠ 0)]
  rcases abs_le.mp hmul with ⟨h1, h2⟩
  exact ⟨by linarith [show 1 / V - 1 / (2 * V) = 1 / (2 * V) by field_simp [hV.ne']; ring],
    by linarith [show 1 / V + 1 / (2 * V) = 3 / (2 * V) by field_simp [hV.ne']; ring]⟩

/-- Any zero-mean $L^\infty(\mathbb{S}^d)$ perturbation $\psi$ with
$|\varepsilon| \|\psi\|_{L^\infty} < \frac{1}{2|\mathbb{S}^d|}$ yields a probability density. -/
theorem isProbDensity_uniformDensity_add_smul {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : MemLp ψ ⊤ (sphereMeasure d)) (hzero : ∫ x, ψ x ∂sphereMeasure d = 0) {ε : ℝ}
    (hε : |ε| * (eLpNorm ψ ⊤ (sphereMeasure d)).toReal <
      1 / (2 * TauCeti.roundSphereVolume d)) :
    IsProbDensity d (fun x ↦ uniformDensity d x + ε * ψ x) := by
  rw [isProbDensity_iff]
  have huni := isProbDensity_iff.mp (isProbDensity_uniformDensity d)
  have hψ_int : Integrable ψ (sphereMeasure d) := hψ.integrable le_top
  refine ⟨Integrable.add huni.1 (hψ_int.const_mul ε), ?_, ?_⟩
  · filter_upwards [ae_abs_le_toReal_eLpNorm_top hψ] with x hx
    rw [uniformDensity_apply]
    have hlow := (abs_le.mp ((by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _) :
      |ε * ψ x| ≤ _).trans hε.le)).1
    have h12 : 1 / (2 * TauCeti.roundSphereVolume d) ≤ 1 / TauCeti.roundSphereVolume d := by
      rw [one_div, one_div]
      exact inv_anti₀ (TauCeti.roundSphereVolume_pos d)
        (by linarith [TauCeti.roundSphereVolume_pos d])
    linarith
  · rw [integral_add huni.1 (hψ_int.const_mul ε), huni.2.2, integral_const_mul, hzero, mul_zero,
      add_zero]

private lemma hasDerivAt_integral_ball {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → UnitSphere d → E} {r C ε : ℝ} (hε : ε ∈ ball (0 : ℝ) r)
    (hF_meas : ∀ s ∈ ball (0 : ℝ) r, AEStronglyMeasurable (F s) (sphereMeasure d))
    (hF_int : Integrable (F ε) (sphereMeasure d))
    (hF'_meas : AEStronglyMeasurable (F' ε) (sphereMeasure d))
    (hbound : ∀ᵐ x ∂sphereMeasure d, ∀ s ∈ ball (0 : ℝ) r, ‖F' s x‖ ≤ C)
    (hderiv : ∀ᵐ x ∂sphereMeasure d, ∀ s ∈ ball (0 : ℝ) r, HasDerivAt (F · x) (F' s x) s) :
    Integrable (F' ε) (sphereMeasure d) ∧
      HasDerivAt (fun s ↦ ∫ x, F s x ∂sphereMeasure d) (∫ x, F' ε x ∂sphereMeasure d) ε :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C) (isOpen_ball.mem_nhds hε)
    (eventually_of_mem (isOpen_ball.mem_nhds hε) hF_meas) hF_int hF'_meas hbound
    (integrable_const C) hderiv

private lemma hasDerivAt_curve_integral_comp {d : ℕ} {a b r M : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {Φ Φ' Φ'' : ℝ → ℝ} (hΦc : ContinuousOn Φ (Icc a b))
    (hΦ'c : ContinuousOn Φ' (Icc a b)) (hΦ''c : ContinuousOn Φ'' (Icc a b))
    (hΦd : ∀ t ∈ Icc a b, HasDerivAt Φ (Φ' t) t ∧ HasDerivAt Φ' (Φ'' t) t)
    {ρ : ℝ → UnitSphere d → ℝ}
    (hρ_meas : ∀ ε ∈ ball (0 : ℝ) r, AEStronglyMeasurable (ρ ε) (sphereMeasure d))
    (hd1_meas : ∀ ε ∈ ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ ρ s x) ε) (sphereMeasure d))
    (hd2_meas : AEStronglyMeasurable (fun x ↦ deriv (deriv fun s ↦ ρ s x) 0) (sphereMeasure d))
    (hreg : ∀ᵐ x ∂sphereMeasure d, ∀ ε ∈ ball (0 : ℝ) r,
      ρ ε x ∈ Icc a b ∧ DifferentiableAt ℝ (fun s ↦ ρ s x) ε ∧
      DifferentiableAt ℝ (deriv fun s ↦ ρ s x) ε ∧
      |deriv (fun s ↦ ρ s x) ε| ≤ M ∧ |deriv (deriv fun s ↦ ρ s x) ε| ≤ M) :
    (∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (fun s ↦ ∫ x, Φ (ρ s x) ∂sphereMeasure d)
      (∫ x, Φ' (ρ ε x) * deriv (fun s ↦ ρ s x) ε ∂sphereMeasure d) ε) ∧
    HasDerivAt (fun ε ↦ ∫ x, Φ' (ρ ε x) * deriv (fun s ↦ ρ s x) ε ∂sphereMeasure d)
      (∫ x, (Φ'' (ρ 0 x) * (deriv (fun s ↦ ρ s x) 0) ^ 2 +
        Φ' (ρ 0 x) * deriv (deriv fun s ↦ ρ s x) 0) ∂sphereMeasure d) 0 := by
  have hcomp_meas {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Icc a b)) {ε : ℝ} (hε : ε ∈ ball (0 : ℝ) r) :
      AEStronglyMeasurable (fun x ↦ Ψ (ρ ε x)) (sphereMeasure d) :=
    ((hΨ.comp_continuous ((continuous_id.min (continuous_const (y := b))).max
      (continuous_const (y := a))) fun _ ↦ ⟨le_max_right _ _, max_le (min_le_right _ _) hab⟩)
      |>.comp_aestronglyMeasurable (hρ_meas ε hε)).congr (hreg.mono fun x hx ↦ by
        rcases (hx ε hε).1 with ⟨h1, h2⟩
        dsimp only [Function.comp_apply, id_eq]; rw [min_eq_left h2, max_eq_left h1])
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦc
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ'c
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ''c
  have hd1 (ε : ℝ) (hε : ε ∈ ball (0 : ℝ) r) := hasDerivAt_integral_ball
    (F := fun s x ↦ Φ (ρ s x)) (F' := fun s x ↦ Φ' (ρ s x) * deriv (fun t ↦ ρ t x) s)
    (C := max C1 0 * M) hε (fun _ hs ↦ hcomp_meas hΦc hs)
    ((integrable_const C0).mono' (hcomp_meas hΦc hε) (hreg.mono fun x hx ↦ hC0 _ (hx ε hε).1))
    ((hcomp_meas hΦ'c hε).fun_mul (hd1_meas ε hε))
    (hreg.mono fun x hx s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hC1 _ (hx s hs).1).trans (le_max_left _ _)) (hx s hs).2.2.2.1
        (abs_nonneg _) (le_max_right _ _))
    (hreg.mono fun x hx s hs ↦ (hΦd _ (hx s hs).1).1.comp s (hx s hs).2.1.hasDerivAt)
  have h0 : (0 : ℝ) ∈ ball 0 r := mem_ball_self hr
  refine ⟨fun ε hε ↦ (hd1 ε hε).2, (hasDerivAt_integral_ball
    (F := fun s x ↦ Φ' (ρ s x) * deriv (fun t ↦ ρ t x) s)
    (F' := fun s x ↦ Φ'' (ρ s x) * (deriv (fun t ↦ ρ t x) s) ^ 2 +
      Φ' (ρ s x) * deriv (deriv fun t ↦ ρ t x) s)
    (C := max C2 0 * M ^ 2 + max C1 0 * M) h0
    (fun s hs ↦ (hcomp_meas hΦ'c hs).fun_mul (hd1_meas s hs)) (hd1 0 h0).1
    (((hcomp_meas hΦ''c h0).fun_mul ((hd1_meas 0 h0).pow 2)).fun_add
      ((hcomp_meas hΦ'c h0).fun_mul hd2_meas))
    (hreg.mono fun x hx s hs ↦ (norm_add_le _ _).trans (by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      exact add_le_add
        (mul_le_mul ((hC2 _ (hx s hs).1).trans (le_max_left _ _))
          (pow_le_pow_left₀ (abs_nonneg _) (hx s hs).2.2.2.1 2) (sq_nonneg _) (le_max_right _ _))
        (mul_le_mul ((hC1 _ (hx s hs).1).trans (le_max_left _ _)) (hx s hs).2.2.2.2
          (abs_nonneg _) (le_max_right _ _))))
    (hreg.mono fun x hx s hs ↦ (((hΦd _ (hx s hs).1).2.comp s (hx s hs).2.1.hasDerivAt).fun_mul
      (hx s hs).2.2.1.hasDerivAt).congr_deriv (by dsimp only [Function.comp_apply]; ring))).2⟩

private lemma hasDerivAt_curve_freeEnergy {d : ℕ} {m κ : ℝ}
    {ρ : ℝ → UnitSphere d → ℝ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hρ0 : ρ 0 = uniformDensity d)
    (hint : ∀ ε ∈ ball (0 : ℝ) r, Integrable (ρ ε) (sphereMeasure d))
    (hmass : ∀ ε ∈ ball (0 : ℝ) r, ∫ x, ρ ε x ∂sphereMeasure d = 1)
    (hd1_meas : ∀ ε ∈ ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ ρ s x) ε) (sphereMeasure d))
    (hd2_meas : ∀ ε ∈ ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x ↦ deriv (deriv fun s ↦ ρ s x) ε) (sphereMeasure d))
    (hreg : ∀ᵐ x ∂sphereMeasure d, ∀ ε ∈ ball (0 : ℝ) r,
      1 / (2 * TauCeti.roundSphereVolume d) ≤ ρ ε x ∧
      DifferentiableAt ℝ (fun s ↦ ρ s x) ε ∧ DifferentiableAt ℝ (deriv fun s ↦ ρ s x) ε ∧
      |deriv (fun s ↦ ρ s x) ε| ≤ M ∧ |deriv (deriv fun s ↦ ρ s x) ε| ≤ M) :
    (∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (fun s ↦ freeEnergy d m κ (ρ s))
      ((1 / (m - 1)) * (∫ x, m * ρ ε x ^ (m - 1) * deriv (fun s ↦ ρ s x) ε ∂sphereMeasure d) -
        κ * ⟪centerOfMass d (ρ ε), centerOfMass d (fun x ↦ deriv (fun s ↦ ρ s x) ε)⟫) ε) ∧
    HasDerivAt (fun s ↦ freeEnergy d m κ (ρ s)) 0 0 ∧
    HasDerivAt (deriv fun s ↦ freeEnergy d m κ (ρ s))
      ((1 / (m - 1)) * ((m * (m - 1) / TauCeti.roundSphereVolume d ^ (m - 2)) *
        ∫ x, (deriv (fun s ↦ ρ s x) 0) ^ 2 ∂sphereMeasure d) -
        κ * ‖centerOfMass d (fun x ↦ deriv (fun s ↦ ρ s x) 0)‖ ^ 2) 0 := by
  let δρ : ℝ → UnitSphere d → ℝ := fun ε x ↦ deriv (fun s ↦ ρ s x) ε
  let δ2ρ : ℝ → UnitSphere d → ℝ := fun ε x ↦ deriv (deriv fun s ↦ ρ s x) ε
  set V := TauCeti.roundSphereVolume d
  have hV : 0 < V := TauCeti.roundSphereVolume_pos d
  have h0 : (0 : ℝ) ∈ ball 0 r := mem_ball_self hr
  have hρ_mem : ∀ᵐ x ∂sphereMeasure d, ∀ ε ∈ ball (0 : ℝ) r,
      ρ ε x ∈ Icc (1 / (2 * V)) (1 / V + M * r) := hreg.mono fun x hx ε hε ↦ by
    refine ⟨(hx ε hε).1, ?_⟩
    obtain ⟨z, hz, hmvt⟩ := domain_mvt (f := fun s ↦ ρ s x) (s := ball 0 r)
      (f' := fun s ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (δρ s x))
      (fun s hs ↦ (hx s hs).2.1.hasDerivAt.hasFDerivAt.hasFDerivWithinAt) (convex_ball 0 r) h0 hε
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, sub_zero]
      at hmvt
    have hmul : |ε * δρ z x| ≤ r * M := by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using (mem_ball_zero_iff.mp hε).le)
        (hx z ((convex_ball 0 r).segment_subset h0 hε hz)).2.2.2.1 (abs_nonneg _) hr.le
    have h0_val : ρ 0 x = 1 / V := by rw [hρ0, uniformDensity_apply]
    linarith [h0_val, (abs_le.mp hmul).2]
  have hmass_d1 (ε : ℝ) (hε : ε ∈ ball (0 : ℝ) r) :
      Integrable (δρ ε) (sphereMeasure d) ∧ ∫ x, δρ ε x ∂sphereMeasure d = 0 := by
    have hd := hasDerivAt_integral_ball (F := ρ) (F' := δρ) (C := M) hε
      (fun s hs ↦ (hint s hs).aestronglyMeasurable) (hint ε hε) (hd1_meas ε hε)
      (hreg.mono fun x hx s hs ↦ by rw [Real.norm_eq_abs]; exact (hx s hs).2.2.2.1)
      (hreg.mono fun x hx s hs ↦ (hx s hs).2.1.hasDerivAt)
    exact ⟨hd.1, hd.2.unique ((hasDerivAt_const ε (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hε) hmass))⟩
  have hmass_d2 : ∫ x, δ2ρ 0 x ∂sphereMeasure d = 0 :=
    (hasDerivAt_integral_ball (F := δρ) (F' := δ2ρ) (C := M) h0 hd1_meas (hmass_d1 0 h0).1
      (hd2_meas 0 h0) (hreg.mono fun x hx s hs ↦ by rw [Real.norm_eq_abs]; exact (hx s hs).2.2.2.2)
      (hreg.mono fun x hx s hs ↦ (hx s hs).2.2.1.hasDerivAt)).2.unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds h0) fun s hs ↦ (hmass_d1 s hs).2))
  have hab : 1 / (2 * V) ≤ 1 / V + M * r := by
    have h12 : 1 / (2 * V) ≤ 1 / V := by rw [one_div, one_div]; exact inv_anti₀ hV (by linarith)
    linarith [mul_nonneg hM hr.le]
  have hI_pos : ∀ t ∈ Icc (1 / (2 * V)) (1 / V + M * r), 0 < t := fun _ ht ↦
    lt_of_lt_of_le (by positivity) ht.1
  obtain ⟨hent_d1, hent_d2⟩ := hasDerivAt_curve_integral_comp hab hr
    (Φ := fun t ↦ t ^ m) (Φ' := fun t ↦ m * t ^ (m - 1))
    (Φ'' := fun t ↦ m * (m - 1) * t ^ (m - 2))
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hI_pos t ht).ne')
    ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hI_pos t ht).ne').const_mul m)
    ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hI_pos t ht).ne').const_mul _)
    (fun t ht ↦ ⟨by simpa using (hasDerivAt_id t).rpow_const (Or.inl (hI_pos t ht).ne'),
      (((hasDerivAt_id t).rpow_const (p := m - 1) (Or.inl (hI_pos t ht).ne')).const_mul m)
        |>.congr_deriv (by simp [show m - 1 - 1 = m - 2 by ring]; ring)⟩)
    (fun ε hε ↦ (hint ε hε).aestronglyMeasurable) hd1_meas (hd2_meas 0 h0)
    (by filter_upwards [hρ_mem, hreg] with x hx1 hx2 ε hε; exact ⟨hx1 ε hε, (hx2 ε hε).2⟩)
  have hcm_d1 (ε : ℝ) (hε : ε ∈ ball (0 : ℝ) r) :
      HasDerivAt (fun s ↦ centerOfMass d (ρ s)) (centerOfMass d (δρ ε)) ε := by
    simp only [centerOfMass_def]
    exact (hasDerivAt_integral_ball (F := fun s x ↦ ρ s x • (x : AmbientSpace d))
      (F' := fun s x ↦ δρ s x • (x : AmbientSpace d)) (C := M) hε
      (fun s hs ↦ (integrable_smul_coe (hint s hs)).aestronglyMeasurable)
      (integrable_smul_coe (hint ε hε))
      ((hd1_meas ε hε).smul continuous_subtype_val.aestronglyMeasurable)
      (hreg.mono fun x hx s hs ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs]; exact (hx s hs).2.2.2.1)
      (hreg.mono fun x hx s hs ↦ (hx s hs).2.1.hasDerivAt.smul_const (x : AmbientSpace d))).2
  have hcm_d2 : HasDerivAt (fun ε ↦ centerOfMass d (δρ ε)) (centerOfMass d (δ2ρ 0)) 0 := by
    simp only [centerOfMass_def]
    exact (hasDerivAt_integral_ball (F := fun s x ↦ δρ s x • (x : AmbientSpace d))
      (F' := fun s x ↦ δ2ρ s x • (x : AmbientSpace d)) (C := M) h0
      (fun s hs ↦ (hd1_meas s hs).smul continuous_subtype_val.aestronglyMeasurable)
      (integrable_smul_coe (hmass_d1 0 h0).1)
      ((hd2_meas 0 h0).smul continuous_subtype_val.aestronglyMeasurable)
      (hreg.mono fun x hx s hs ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs]; exact (hx s hs).2.2.2.2)
      (hreg.mono fun x hx s hs ↦ (hx s hs).2.2.1.hasDerivAt.smul_const (x : AmbientSpace d))).2
  have hE_d1 (ε : ℝ) (hε : ε ∈ ball (0 : ℝ) r) : HasDerivAt (fun s ↦ freeEnergy d m κ (ρ s))
      ((1 / (m - 1)) * (∫ x, m * ρ ε x ^ (m - 1) * δρ ε x ∂sphereMeasure d) -
        κ * ⟪centerOfMass d (ρ ε), centerOfMass d (δρ ε)⟫) ε := by
    have hnorm : HasDerivAt (fun s ↦ ‖centerOfMass d (ρ s)‖ ^ 2)
        (2 * ⟪centerOfMass d (ρ ε), centerOfMass d (δρ ε)⟫) ε := by
      have hi := (hcm_d1 ε hε).inner ℝ (hcm_d1 ε hε)
      simp only [real_inner_self_eq_norm_sq] at hi
      exact hi.congr_deriv (by rw [real_inner_comm (centerOfMass d (δρ ε))]; ring)
    exact ((((hent_d1 ε hε).const_mul (1 / (m - 1))).fun_sub
      (hnorm.const_mul (κ / 2))).add_const (κ / 2)).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hε) fun s hs ↦
        freeEnergy_eq_of_integral_eq_one (hint s hs) (hmass s hs))
  refine ⟨hE_d1, (hE_d1 0 h0).congr_deriv ?_, ?_⟩
  · have hf : (fun x ↦ m * ρ 0 x ^ (m - 1) * δρ 0 x) = fun x ↦ (m * (1 / V) ^ (m - 1)) * δρ 0 x :=
      funext fun x ↦ by rw [hρ0, uniformDensity_apply]
    rw [hf, integral_const_mul, (hmass_d1 0 h0).2, hρ0, centerOfMass_uniformDensity,
      inner_zero_left, mul_zero, mul_zero, mul_zero, sub_zero]
  · have hinner_d2 := ((hcm_d1 0 h0).inner ℝ hcm_d2).congr_deriv (by
      rw [hρ0, centerOfMass_uniformDensity, inner_zero_left, zero_add, real_inner_self_eq_norm_sq])
    have hint_sq : Integrable (fun x ↦ δρ 0 x ^ 2) (sphereMeasure d) :=
      (integrable_const (M ^ 2)).mono' ((hd1_meas 0 h0).pow 2) (hreg.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx 0 h0).2.2.2.1 2)
    have hint_d2 : Integrable (δ2ρ 0) (sphereMeasure d) :=
      (integrable_const M).mono' (hd2_meas 0 h0) (hreg.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact (hx 0 h0).2.2.2.2)
    have hfun : (fun x ↦ m * (m - 1) * ρ 0 x ^ (m - 2) * δρ 0 x ^ 2 +
          m * ρ 0 x ^ (m - 1) * δ2ρ 0 x) =
        fun x ↦ (m * (m - 1) / V ^ (m - 2)) * δρ 0 x ^ 2 + (m / V ^ (m - 1)) * δ2ρ 0 x := by
      ext x; rw [hρ0, uniformDensity_apply, one_div, Real.inv_rpow hV.le, Real.inv_rpow hV.le]; ring
    rw [hfun, integral_add (hint_sq.const_mul _) (hint_d2.const_mul _), integral_const_mul,
      integral_const_mul, hmass_d2, mul_zero, add_zero] at hent_d2
    exact ((hent_d2.const_mul (1 / (m - 1))).fun_sub (hinner_d2.const_mul κ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds h0) fun ε hε ↦ (hE_d1 ε hε).deriv)

/-- General curve second-variation formula at $\varepsilon = 0$ for any unit-mass family
$\rho_\varepsilon$ through $\rho_{\mathrm{uni}}$ with a.e. $C^2$ regularity and uniform bounds. -/
theorem secondDeriv_freeEnergy_curve_at_zero {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    {ρ : ℝ → UnitSphere d → ℝ} {r M : ℝ} (hr : 0 < r) (hρ0 : ρ 0 = uniformDensity d)
    (hint : ∀ ε ∈ ball (0 : ℝ) r, Integrable (ρ ε) (sphereMeasure d))
    (hmass : ∀ ε ∈ ball (0 : ℝ) r, ∫ x, ρ ε x ∂sphereMeasure d = 1)
    (hd1_meas : ∀ ε ∈ ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ ρ s x) ε) (sphereMeasure d))
    (hd2_meas : ∀ ε ∈ ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x ↦ deriv (deriv fun s ↦ ρ s x) ε) (sphereMeasure d))
    (hreg : ∀ᵐ x ∂sphereMeasure d, ∀ ε ∈ ball (0 : ℝ) r,
      1 / (2 * TauCeti.roundSphereVolume d) ≤ ρ ε x ∧
      DifferentiableAt ℝ (fun s ↦ ρ s x) ε ∧ DifferentiableAt ℝ (deriv fun s ↦ ρ s x) ε ∧
      |deriv (fun s ↦ ρ s x) ε| ≤ M ∧ |deriv (deriv fun s ↦ ρ s x) ε| ≤ M) :
    deriv (deriv (fun ε ↦ freeEnergy d m κ (ρ ε))) 0 =
      (m / TauCeti.roundSphereVolume d ^ (m - 2)) *
        (∫ x, (deriv (fun ε ↦ ρ ε x) 0) ^ 2 ∂sphereMeasure d) -
        κ * ‖centerOfMass d (fun x ↦ deriv (fun ε ↦ ρ ε x) 0)‖ ^ 2 := by
  have hne : sphereMeasure d ≠ 0 := fun h0 ↦
    (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos d)).ne'
      (by simpa [h0] using (sphereMeasure_univ d).symm)
  have : Filter.NeBot (ae (sphereMeasure d)) := ae_neBot.mpr hne
  obtain ⟨x, hx⟩ := hreg.exists
  have hM : 0 ≤ M := (abs_nonneg _).trans (hx 0 (mem_ball_self hr)).2.2.2.1
  rw [(hasDerivAt_curve_freeEnergy hr hM hρ0 hint hmass hd1_meas hd2_meas hreg).2.2.deriv]
  field_simp [(sub_pos.mpr hm).ne']

private lemma hasDerivAt_linear_perturbation_core {d : ℕ} {m κ : ℝ}
    {φ : UnitSphere d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hφ_int : Integrable φ (sphereMeasure d))
    (hφ_zero : ∫ x, φ x ∂sphereMeasure d = 0) (hφ_bd : ∀ x, |φ x| ≤ M) :
    let r := 1 / (2 * TauCeti.roundSphereVolume d * (M + 1))
    (∀ ε ∈ ball (0 : ℝ) r, HasDerivAt
      (fun s ↦ freeEnergy d m κ (fun x ↦ uniformDensity d x + s * φ x))
      ((1 / (m - 1)) * (∫ x, m * (uniformDensity d x + ε * φ x) ^ (m - 1) * φ x ∂sphereMeasure d) -
        κ * ⟪centerOfMass d (fun x ↦ uniformDensity d x + ε * φ x), centerOfMass d φ⟫) ε) ∧
    HasDerivAt (fun s ↦ freeEnergy d m κ (fun x ↦ uniformDensity d x + s * φ x)) 0 0 ∧
    HasDerivAt (deriv fun s ↦ freeEnergy d m κ (fun x ↦ uniformDensity d x + s * φ x))
      ((1 / (m - 1)) * ((m * (m - 1) / TauCeti.roundSphereVolume d ^ (m - 2)) *
        ∫ x, φ x ^ 2 ∂sphereMeasure d) - κ * ‖centerOfMass d φ‖ ^ 2) 0 := by
  have huni := isProbDensity_iff.mp (isProbDensity_uniformDensity d)
  have hV := TauCeti.roundSphereVolume_pos d
  set r : ℝ := 1 / (2 * TauCeti.roundSphereVolume d * (M + 1))
  have hd1 (ε : ℝ) (x : UnitSphere d) :
      deriv (fun s : ℝ ↦ uniformDensity d x + s * φ x) ε = φ x := by
    have hl : HasDerivAt (fun s : ℝ ↦ uniformDensity d x + s * φ x) (φ x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (φ x)).const_add (uniformDensity d x)
    exact hl.deriv
  have hd2 (ε : ℝ) (x : UnitSphere d) :
      deriv (deriv fun s : ℝ ↦ uniformDensity d x + s * φ x) ε = 0 := by
    rw [show (deriv fun s : ℝ ↦ uniformDensity d x + s * φ x) = fun _ ↦ φ x from
      funext (hd1 · x), deriv_const]
  have hcore := hasDerivAt_curve_freeEnergy (m := m) (κ := κ)
    (ρ := fun ε x ↦ uniformDensity d x + ε * φ x) (r := r) (by positivity) hM (by ext x; simp)
    (fun ε _ ↦ Integrable.add huni.1 (hφ_int.const_mul ε))
    (fun ε _ ↦ by
      rw [integral_add huni.1 (hφ_int.const_mul ε), huni.2.2, integral_const_mul, hφ_zero,
        mul_zero, add_zero])
    (fun _ _ ↦ by simp_rw [hd1]; exact hφ_int.aestronglyMeasurable)
    (fun _ _ ↦ by simp_rw [hd2]; exact aestronglyMeasurable_const)
    (ae_of_all _ fun x ε hε ↦ ⟨(uniformDensity_add_mem_Icc hM hφ_bd x hε).1,
      (differentiableAt_id.mul_const (φ x)).const_add _,
      by rw [show (deriv fun s : ℝ ↦ uniformDensity d x + s * φ x) = fun _ ↦ φ x from
          funext (hd1 · x)]; exact differentiableAt_const _,
      by rw [hd1]; exact hφ_bd x, by rw [hd2, abs_zero]; exact hM⟩)
  simp_rw [hd1] at hcore; exact hcore

/-- First variation at $\varepsilon = 0$ along any bounded zero-mean perturbation vanishes. -/
theorem hasDerivAt_freeEnergy_uniformDensity_add {d : ℕ} {m κ : ℝ}
    {ψ : UnitSphere d → ℝ} (hψ : MemLp ψ ⊤ (sphereMeasure d))
    (hzero : ∫ x, ψ x ∂sphereMeasure d = 0) :
    HasDerivAt (fun ε : ℝ ↦ freeEnergy d m κ (fun x ↦ uniformDensity d x + ε * ψ x)) 0 0 := by
  obtain ⟨φ, hφ_ae, -, hφ_bd⟩ := exists_bounded_ae_eq_of_memLp_top hψ
  have hcongr (ε : ℝ) : freeEnergy d m κ (fun x ↦ uniformDensity d x + ε * ψ x) =
      freeEnergy d m κ (fun x ↦ uniformDensity d x + ε * φ x) :=
    freeEnergy_congr_ae (hφ_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  simp_rw [hcongr]
  exact (hasDerivAt_linear_perturbation_core ENNReal.toReal_nonneg
    ((hψ.integrable le_top).congr hφ_ae.symm) ((integral_congr_ae hφ_ae).trans hzero) hφ_bd).2.1

/-- Second variation of `freeEnergy` at $\varepsilon = 0$ along
$\rho_{\mathrm{uni}} + \varepsilon\psi$. -/
theorem secondDeriv_freeEnergy_uniformDensity {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    {ψ : UnitSphere d → ℝ} (hψ : MemLp ψ ⊤ (sphereMeasure d))
    (hzero : ∫ x, ψ x ∂sphereMeasure d = 0) :
    deriv (deriv (fun ε : ℝ ↦ freeEnergy d m κ (fun x ↦ uniformDensity d x + ε * ψ x))) 0 =
      (m / TauCeti.roundSphereVolume d ^ (m - 2)) * (∫ x, ψ x ^ 2 ∂sphereMeasure d) -
        κ * ‖centerOfMass d ψ‖ ^ 2 := by
  obtain ⟨φ, hφ_ae, -, hφ_bd⟩ := exists_bounded_ae_eq_of_memLp_top hψ
  have hcongr (ε : ℝ) : freeEnergy d m κ (fun x ↦ uniformDensity d x + ε * ψ x) =
      freeEnergy d m κ (fun x ↦ uniformDensity d x + ε * φ x) :=
    freeEnergy_congr_ae (hφ_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  simp_rw [hcongr]
  have hd2 := (hasDerivAt_linear_perturbation_core (m := m) (κ := κ) ENNReal.toReal_nonneg
    ((hψ.integrable le_top).congr hφ_ae.symm) ((integral_congr_ae hφ_ae).trans hzero) hφ_bd).2.2
  have hsq : ∫ x, φ x ^ 2 ∂sphereMeasure d = ∫ x, ψ x ^ 2 ∂sphereMeasure d :=
    integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hcm : centerOfMass d φ = centerOfMass d ψ := by
    rw [centerOfMass_def, centerOfMass_def]
    exact integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hd2.deriv, hsq, hcm]; field_simp [(sub_pos.mpr hm).ne']

/-! ### Rayleigh-quotient minimization and Onsager linear-diffusion consistency -/

/-- Exact $L^2(\mathbb{S}^d)$ orthogonal-projection deficit identity ($d \ge 1$). -/
theorem integral_sub_proj_centerOfMass_sq {d : ℕ} (hd : 1 ≤ d) {ψ : UnitSphere d → ℝ}
    (hψ : MemLp ψ 2 (sphereMeasure d)) :
    (∫ x : UnitSphere d,
        (ψ x - (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) *
          ⟪centerOfMass d ψ, (x : AmbientSpace d)⟫) ^ 2 ∂sphereMeasure d) =
      (∫ x, ψ x ^ 2 ∂sphereMeasure d) -
        (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ‖centerOfMass d ψ‖ ^ 2 := by
  set c := centerOfMass d ψ
  set k : ℝ := ((d : ℝ) + 1) / TauCeti.roundSphereVolume d
  have hV : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hψ_int : Integrable ψ (sphereMeasure d) := hψ.integrable one_le_two
  have hint_sq : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d) := hψ.integrable_sq
  have hint_lin : Integrable (fun x : UnitSphere d ↦ ⟪c, (x : AmbientSpace d)⟫ * ψ x)
      (sphereMeasure d) := (hψ_int.norm.const_mul ‖c‖).mono'
    ((continuous_const.inner continuous_subtype_val).aestronglyMeasurable.fun_mul
      hψ_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (by simpa [norm_eq_of_mem_sphere x] using abs_real_inner_le_norm c (x : AmbientSpace d))
        (abs_nonneg _))
  have hint_isq : Integrable (fun x : UnitSphere d ↦ ⟪c, (x : AmbientSpace d)⟫ ^ 2)
      (sphereMeasure d) :=
    ((continuous_const.inner continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hexp : (fun x : UnitSphere d ↦ (ψ x - k * ⟪c, (x : AmbientSpace d)⟫) ^ 2) =
      fun x ↦ (ψ x ^ 2 + (-2 * k) * (⟪c, (x : AmbientSpace d)⟫ * ψ x)) +
        k ^ 2 * ⟪c, (x : AmbientSpace d)⟫ ^ 2 := by ext x; ring
  rw [hexp, integral_add (hint_sq.fun_add (hint_lin.const_mul _)) (hint_isq.const_mul _),
    integral_add hint_sq (hint_lin.const_mul _), integral_const_mul, integral_const_mul,
    ← inner_centerOfMass_eq_integral hψ_int c, real_inner_self_eq_norm_sq,
    integral_inner_sq_sphereMeasure hd c]
  dsimp only [k]; field_simp [hV, hd1]; ring

/-- Sharp division-free first-moment inequality on $\mathbb{S}^d$ ($d \ge 1$). -/
theorem norm_centerOfMass_sq_le {d : ℕ} (hd : 1 ≤ d) {ψ : UnitSphere d → ℝ}
    (hψ : MemLp ψ 2 (sphereMeasure d)) :
    ‖centerOfMass d ψ‖ ^ 2 ≤
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d := by
  have hnn := integral_nonneg (μ := sphereMeasure d) fun x : UnitSphere d ↦ sq_nonneg
    (ψ x - (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ⟪centerOfMass d ψ, (x : AmbientSpace d)⟫)
  rw [integral_sub_proj_centerOfMass_sq hd hψ, sub_nonneg] at hnn
  have hV := TauCeti.roundSphereVolume_pos d
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  calc ‖centerOfMass d ψ‖ ^ 2 = (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) *
          ((((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ‖centerOfMass d ψ‖ ^ 2) := by
        field_simp [hV.ne', hd1.ne']
    _ ≤ (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d :=
        mul_le_mul_of_nonneg_left hnn (div_pos hV hd1).le

/-- Every nonzero dipolar harmonic $x \mapsto c\langle x_0, x\rangle$ ($d \ge 1$, $c \ne 0$) has
nonzero center of mass. -/
theorem centerOfMass_smul_inner_ne_zero {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {c : ℝ}
    (hc : c ≠ 0) :
    centerOfMass d (fun x ↦ c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) ≠ 0 := by
  have heq : (fun x : UnitSphere d ↦ c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      fun x : UnitSphere d ↦ ⟪c • (x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ :=
    funext fun _ ↦ (real_inner_smul_left _ _ _).symm
  rw [heq, centerOfMass_inner_eq_smul hd (c • (x₀ : AmbientSpace d)), smul_smul]
  exact smul_ne_zero
    (mul_ne_zero (div_pos (TauCeti.roundSphereVolume_pos d) (by positivity)).ne' hc)
    (ne_zero_of_mem_sphere one_ne_zero x₀)

/-- Every nonzero dipolar harmonic $x \mapsto c\langle x_0, x\rangle$ ($d \ge 1$, $c \ne 0$) belongs
to `ZeroMeanNonzeroL2 d`. -/
theorem zeroMeanNonzeroL2_smul_inner {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {c : ℝ}
    (hc : c ≠ 0) :
    ZeroMeanNonzeroL2 d (fun x ↦ c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) := by
  rw [zeroMeanNonzeroL2_iff]
  refine ⟨(memLp_top_of_bound
      ((continuous_const.inner continuous_subtype_val).const_mul c).aestronglyMeasurable |c|
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (inner_mem_Icc_unitSphere x₀ x))
          (abs_nonneg _))).mono_exponent le_top,
    by rw [integral_const_mul, integral_inner_sphereMeasure, mul_zero], fun hae ↦
      centerOfMass_smul_inner_ne_zero hd x₀ hc (by
        rw [centerOfMass_def]
        exact (integral_congr_ae (hae.mono fun x hx ↦ by
          change (c * _) • (x : AmbientSpace d) = 0
          have hx0 : c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ = 0 := hx
          rw [hx0, zero_smul])).trans (integral_zero (UnitSphere d) (AmbientSpace d)))⟩

/-- Every nonzero dipolar harmonic $x \mapsto c\langle x_0, x\rangle$ ($d \ge 1$, $c \ne 0$) attains
$\mathcal{F}[\psi] = \frac{d+1}{|\mathbb{S}^d|}$. -/
theorem calF_smul_inner {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {c : ℝ} (hc : c ≠ 0) :
    calF d (fun x ↦ c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      ((d : ℝ) + 1) / TauCeti.roundSphereVolume d := by
  set V := TauCeti.roundSphereVolume d
  have hV : V ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [calF_def]
  have hfun : (fun x : UnitSphere d ↦ (c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) ^ 2) =
      fun x : UnitSphere d ↦ c ^ 2 * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 :=
    funext fun _ ↦ mul_pow _ _ 2
  have heq : (fun x : UnitSphere d ↦ c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      fun x : UnitSphere d ↦ ⟪c • (x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ :=
    funext fun _ ↦ (real_inner_smul_left _ _ _).symm
  rw [hfun, integral_const_mul, integral_inner_sq_sphereMeasure hd (x₀ : AmbientSpace d),
    norm_eq_of_mem_sphere x₀, one_pow, mul_one, heq,
    centerOfMass_inner_eq_smul hd (c • (x₀ : AmbientSpace d)), smul_smul, norm_smul,
    norm_eq_of_mem_sphere x₀, mul_one, Real.norm_eq_abs, sq_abs]
  dsimp only [V]; field_simp [hc, hV, hd1]

/-- Every nonzero dipolar harmonic $x \mapsto c\langle x_0, x\rangle$ ($d \ge 1$, $c \ne 0$) attains
the minimum extended Rayleigh quotient. -/
theorem extCalF_smul_inner {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) {c : ℝ} (hc : c ≠ 0) :
    extCalF d (fun x ↦ c * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      ENNReal.ofReal (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) := by
  have hcm_pos := sq_pos_of_pos (norm_pos_iff.mpr (centerOfMass_smul_inner_ne_zero hd x₀ hc))
  rw [extCalF_def, ← ENNReal.ofReal_div_of_pos hcm_pos, ← calF_def, calF_smul_inner hd x₀ hc]

private lemma integral_sq_pos_of_not_ae_zero {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : MemLp ψ 2 (sphereMeasure d)) (hnz : ¬ (ψ =ᵐ[sphereMeasure d] 0)) :
    0 < ∫ x, ψ x ^ 2 ∂sphereMeasure d := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ hnz ?_
  exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg (ψ x))
    hψ.integrable_sq).mp h0.symm).mono fun _ hx ↦ sq_eq_zero_iff.mp hx

private lemma calF_ge_of_memLp {d : ℕ} (hd : 1 ≤ d) {ψ : UnitSphere d → ℝ}
    (hψ : MemLp ψ 2 (sphereMeasure d)) (hcm : centerOfMass d ψ ≠ 0) :
    ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ≤ calF d ψ := by
  have hcm_pos : 0 < ‖centerOfMass d ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcm)
  have hV := TauCeti.roundSphereVolume_pos d
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [calF_def, le_div_iff₀ hcm_pos]
  calc ((d : ℝ) + 1) / TauCeti.roundSphereVolume d * ‖centerOfMass d ψ‖ ^ 2
      ≤ ((d : ℝ) + 1) / TauCeti.roundSphereVolume d *
          ((TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d) :=
        mul_le_mul_of_nonneg_left (norm_centerOfMass_sq_le hd hψ) (div_pos hd1 hV).le
    _ = ∫ x, ψ x ^ 2 ∂sphereMeasure d := by field_simp [hV.ne', hd1.ne']

/-- Global infimum of the extended Rayleigh quotient $\mathcal{F}$ over `ZeroMeanNonzeroL2 d`. -/
theorem iInf_extCalF {d : ℕ} (hd : 1 ≤ d) :
    (⨅ (ψ : UnitSphere d → ℝ) (_ : ZeroMeanNonzeroL2 d ψ), extCalF d ψ) =
      ENNReal.ofReal (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) := by
  let x₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine le_antisymm (iInf₂_le_of_le _ (zeroMeanNonzeroL2_smul_inner hd x₀ one_ne_zero)
    (extCalF_smul_inner hd x₀ one_ne_zero).le) (le_iInf₂ fun ψ hψ ↦ ?_)
  rcases zeroMeanNonzeroL2_iff.mp hψ with ⟨hψ_l2, -, hψ_nz⟩
  rcases eq_or_ne (centerOfMass d ψ) 0 with hcm0 | hcm
  · rw [extCalF_def, hcm0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr
        (integral_sq_pos_of_not_ae_zero hψ_l2 hψ_nz)).ne']
    exact le_top
  · rw [extCalF_def, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hcm)),
      ← calF_def]
    exact ENNReal.ofReal_le_ofReal (calF_ge_of_memLp hd hψ_l2 hcm)

/-- Global infimum of the real Rayleigh quotient $\mathcal{F}$ on nonzero-moment functions in
`ZeroMeanNonzeroL2 d`. -/
theorem sInf_calF {d : ℕ} (hd : 1 ≤ d) :
    sInf (calF d '' {ψ | ZeroMeanNonzeroL2 d ψ ∧ centerOfMass d ψ ≠ 0}) =
      ((d : ℝ) + 1) / TauCeti.roundSphereVolume d := by
  let x₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact IsLeast.csInf_eq ⟨⟨_, ⟨zeroMeanNonzeroL2_smul_inner hd x₀ one_ne_zero,
    centerOfMass_smul_inner_ne_zero hd x₀ one_ne_zero⟩, calF_smul_inner hd x₀ one_ne_zero⟩,
    by rintro _ ⟨ψ, ⟨hψ, hcm⟩, rfl⟩; exact calF_ge_of_memLp hd (zeroMeanNonzeroL2_iff.mp hψ).1 hcm⟩

private lemma secondDeriv_linearFreeEnergy_core {d : ℕ} {κ : ℝ}
    {φ : UnitSphere d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hφ_int : Integrable φ (sphereMeasure d))
    (hφ_bd : ∀ x, |φ x| ≤ M) :
    deriv (deriv (fun ε : ℝ ↦ linearFreeEnergy d κ (fun x ↦ uniformDensity d x + ε * φ x))) 0 =
      TauCeti.roundSphereVolume d * (∫ x, φ x ^ 2 ∂sphereMeasure d) -
        κ * ‖centerOfMass d φ‖ ^ 2 := by
  set V := TauCeti.roundSphereVolume d
  have hV : 0 < V := TauCeti.roundSphereVolume_pos d
  set r : ℝ := 1 / (2 * V * (M + 1))
  have hr : 0 < r := by positivity
  have hd1 (ε : ℝ) (x : UnitSphere d) :
      deriv (fun s : ℝ ↦ uniformDensity d x + s * φ x) ε = φ x := by
    have hl : HasDerivAt (fun s : ℝ ↦ uniformDensity d x + s * φ x) (φ x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (φ x)).const_add (uniformDensity d x)
    exact hl.deriv
  have hd2 (ε : ℝ) (x : UnitSphere d) :
      deriv (deriv fun s : ℝ ↦ uniformDensity d x + s * φ x) ε = 0 := by
    rw [show (deriv fun s : ℝ ↦ uniformDensity d x + s * φ x) = fun _ ↦ φ x from
      funext (hd1 · x), deriv_const]
  have hab : 1 / (2 * V) ≤ 3 / (2 * V) := by field_simp [hV.ne']; norm_num
  have hI_pos : ∀ t ∈ Icc (1 / (2 * V)) (3 / (2 * V)), 0 < t := fun _ ht ↦
    lt_of_lt_of_le (by positivity) ht.1
  obtain ⟨hent_d1, hent_d2⟩ := hasDerivAt_curve_integral_comp hab hr
    (Φ := fun t ↦ t * Real.log t) (Φ' := fun t ↦ Real.log t + 1) (Φ'' := fun t ↦ t⁻¹)
    (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦ (hI_pos t ht).ne'))
    ((Real.continuousOn_log.mono fun t ht ↦ (hI_pos t ht).ne').add continuousOn_const)
    (continuousOn_id.inv₀ fun t ht ↦ (hI_pos t ht).ne')
    (fun t ht ↦ ⟨((hasDerivAt_id t).fun_mul (Real.hasDerivAt_log (hI_pos t ht).ne')).congr_deriv
      (by dsimp only [id_eq]; field_simp [(hI_pos t ht).ne']),
      (Real.hasDerivAt_log (hI_pos t ht).ne').add_const 1⟩)
    (fun ε _ ↦ (isProbDensity_iff.mp
      (isProbDensity_uniformDensity d)).1.aestronglyMeasurable.fun_add
        (hφ_int.aestronglyMeasurable.const_mul ε))
    (fun _ _ ↦ by simp_rw [hd1]; exact hφ_int.aestronglyMeasurable)
    (by simp_rw [hd2]; exact aestronglyMeasurable_const)
    (ae_of_all _ fun x ε hε ↦ ⟨uniformDensity_add_mem_Icc hM hφ_bd x hε,
      (differentiableAt_id.mul_const (φ x)).const_add _,
      by rw [show (deriv fun s : ℝ ↦ uniformDensity d x + s * φ x) = fun _ ↦ φ x from
          funext (hd1 · x)]; exact differentiableAt_const _,
      by rw [hd1]; exact hφ_bd x, by rw [hd2, abs_zero]; exact hM⟩)
  simp_rw [hd1, hd2] at hent_d1 hent_d2
  have hE1_d1 (ε : ℝ) (hε : ε ∈ ball (0 : ℝ) r) :
      HasDerivAt (fun s : ℝ ↦ linearFreeEnergy d κ (fun x ↦ uniformDensity d x + s * φ x))
        ((∫ x, (Real.log (uniformDensity d x + ε * φ x) + 1) * φ x ∂sphereMeasure d) -
          κ * ‖centerOfMass d φ‖ ^ 2 * ε) ε := by
    have hfun : (fun s : ℝ ↦ (κ / 2) *
          ‖∫ x, (uniformDensity d x + s * φ x) • (x : AmbientSpace d) ∂sphereMeasure d‖ ^ 2) =
        fun s ↦ (κ / 2) * (s ^ 2 * ‖centerOfMass d φ‖ ^ 2) := by
      ext s; simp_rw [← centerOfMass_def, uniformDensity_apply]
      rw [centerOfMass_const_add_mul _ s hφ_int, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hquad : HasDerivAt
        (fun s : ℝ ↦ (κ / 2) * ‖∫ x, (uniformDensity d x + s * φ x) • (x : AmbientSpace d)
          ∂sphereMeasure d‖ ^ 2) (κ * ‖centerOfMass d φ‖ ^ 2 * ε) ε := by
      rw [hfun]
      exact (((hasDerivAt_pow 2 ε).mul_const (‖centerOfMass d φ‖ ^ 2)).const_mul
        (κ / 2)).congr_deriv (by ring)
    simpa [linearFreeEnergy_def] using ((hent_d1 ε hε).fun_sub hquad).add_const (κ / 2)
  have hlin_d2 : HasDerivAt (fun ε : ℝ ↦ κ * ‖centerOfMass d φ‖ ^ 2 * ε)
      (κ * ‖centerOfMass d φ‖ ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (κ * ‖centerOfMass d φ‖ ^ 2)
  have hsecond := (hent_d2.fun_sub hlin_d2).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun ε hε ↦ (hE1_d1 ε hε).deriv)
  rw [hsecond.deriv]; congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [uniformDensity_apply, V])

private lemma linearFreeEnergy_congr_ae_add {d : ℕ} {κ : ℝ} {ψ φ : UnitSphere d → ℝ}
    (h : φ =ᵐ[sphereMeasure d] ψ) (ε : ℝ) :
    linearFreeEnergy d κ (fun x ↦ uniformDensity d x + ε * ψ x) =
      linearFreeEnergy d κ (fun x ↦ uniformDensity d x + ε * φ x) := by
  have h1 : (∫ x, (uniformDensity d x + ε * ψ x) * Real.log (uniformDensity d x + ε * ψ x)
        ∂sphereMeasure d) =
      ∫ x, (uniformDensity d x + ε * φ x) * Real.log (uniformDensity d x + ε * φ x)
        ∂sphereMeasure d :=
    integral_congr_ae (h.symm.mono fun x hx ↦ by
      change (uniformDensity d x + ε * ψ x) * Real.log (uniformDensity d x + ε * ψ x) =
        (uniformDensity d x + ε * φ x) * Real.log (uniformDensity d x + ε * φ x)
      rw [hx])
  have h2 : (∫ x, (uniformDensity d x + ε * ψ x) • (x : AmbientSpace d) ∂sphereMeasure d) =
      ∫ x, (uniformDensity d x + ε * φ x) • (x : AmbientSpace d) ∂sphereMeasure d :=
    integral_congr_ae (h.symm.mono fun x hx ↦ by
      change (uniformDensity d x + ε * ψ x) • (x : AmbientSpace d) =
        (uniformDensity d x + ε * φ x) • (x : AmbientSpace d)
      rw [hx])
  rw [linearFreeEnergy_def, linearFreeEnergy_def, h1, h2]

/-- Second variation of the linear-diffusion Onsager free energy at $\rho_{\mathrm{uni}}$. -/
theorem secondDeriv_linearFreeEnergy_uniformDensity {d : ℕ} {κ : ℝ}
    {ψ : UnitSphere d → ℝ} (hψ : MemLp ψ ⊤ (sphereMeasure d)) :
    deriv (deriv (fun ε : ℝ ↦ linearFreeEnergy d κ (fun x ↦ uniformDensity d x + ε * ψ x))) 0 =
      TauCeti.roundSphereVolume d * (∫ x, ψ x ^ 2 ∂sphereMeasure d) -
        κ * ‖centerOfMass d ψ‖ ^ 2 := by
  obtain ⟨φ, hφ_ae, -, hφ_bd⟩ := exists_bounded_ae_eq_of_memLp_top hψ
  simp_rw [linearFreeEnergy_congr_ae_add hφ_ae]
  have hsq : ∫ x, φ x ^ 2 ∂sphereMeasure d = ∫ x, ψ x ^ 2 ∂sphereMeasure d :=
    integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hcm : centerOfMass d φ = centerOfMass d ψ := by
    rw [centerOfMass_def, centerOfMass_def]
    exact integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [secondDeriv_linearFreeEnergy_core ENNReal.toReal_nonneg
    ((hψ.integrable le_top).congr hφ_ae.symm) hφ_bd, hsq, hcm]

/-- Nonnegativity of the Onsager second variation at $\kappa = d + 1$ implies
$\frac{d+1}{|\mathbb{S}^d|} \le \mathcal{F}[\psi]$ for $c_\psi \ne 0$. -/
theorem calF_ge_of_linear_secondVar_nonneg {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hnonneg : 0 ≤ TauCeti.roundSphereVolume d * (∫ x, ψ x ^ 2 ∂sphereMeasure d) -
      ((d : ℝ) + 1) * ‖centerOfMass d ψ‖ ^ 2)
    (hcm : centerOfMass d ψ ≠ 0) :
    ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ≤ calF d ψ := by
  rw [calF_def, div_le_div_iff₀ (TauCeti.roundSphereVolume_pos d)
    (sq_pos_of_pos (norm_pos_iff.mpr hcm))]; linarith

/-! ### Linear and nonlinear $L^\infty$ stability and instability thresholds -/

/-- Positivity of $\kappa_1 = \frac{m(d+1)}{|\mathbb{S}^d|^{m-1}}$ for $m > 0$. -/
theorem kappa1_pos {d : ℕ} {m : ℝ} (hm : 0 < m) : 0 < kappa1 d m := by
  rw [kappa1_def]; have := TauCeti.roundSphereVolume_pos d; positivity

private lemma kappa1_mul_vol_div {d : ℕ} (m : ℝ) :
    kappa1 d m * (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) =
      m / TauCeti.roundSphereVolume d ^ (m - 2) := by
  have hV := TauCeti.roundSphereVolume_pos d
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hrpow : TauCeti.roundSphereVolume d ^ (m - 1) =
      TauCeti.roundSphereVolume d ^ (m - 2) * TauCeti.roundSphereVolume d := by
    rw [← Real.rpow_add_one hV.ne']; congr 1; ring
  rw [kappa1_def, hrpow]; field_simp [hV.ne', hd1, (Real.rpow_pos_of_pos hV (m - 2)).ne']

private lemma memLp_top_inner {d : ℕ} (x₀ : UnitSphere d) :
    MemLp (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) ⊤
      (sphereMeasure d) :=
  memLp_top_of_bound (continuous_const.inner continuous_subtype_val).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_le.mpr (inner_mem_Icc_unitSphere x₀ x))

private lemma secondDeriv_dipolar_eq {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    (x₀ : UnitSphere d) :
    deriv (deriv (fun ε : ℝ ↦ freeEnergy d m κ
        (fun x ↦ uniformDensity d x + ε * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫))) 0 =
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) ^ 2 * (kappa1 d m - κ) := by
  let ψ₀ : UnitSphere d → ℝ := fun x ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫
  rw [secondDeriv_freeEnergy_uniformDensity hm (memLp_top_inner x₀)
    (integral_inner_sphereMeasure d _)]
  have hsq : ∫ x, ψ₀ x ^ 2 ∂sphereMeasure d = TauCeti.roundSphereVolume d / ((d : ℝ) + 1) := by
    simpa [ψ₀, norm_eq_of_mem_sphere x₀] using
      integral_inner_sq_sphereMeasure hd (x₀ : AmbientSpace d)
  have hcm : ‖centerOfMass d ψ₀‖ ^ 2 = (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) ^ 2 := by
    rw [show centerOfMass d ψ₀ =
        (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) • (x₀ : AmbientSpace d) from
      centerOfMass_inner_eq_smul hd (x₀ : AmbientSpace d),
      norm_smul, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hsq, hcm, ← kappa1_mul_vol_div m]; ring

/-- Necessary and sufficient condition for strict second-variation stability of
$\rho_{\mathrm{uni}}$ ($d \ge 1$, $m > 1$): $\rho_{\mathrm{uni}}$ is second-order stable if and
only if $\kappa < \kappa_1$. -/
theorem isSecondOrderStable_uniformDensity_iff {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m) :
    IsSecondOrderStable d m κ (uniformDensity d) ↔ κ < kappa1 d m := by
  rw [isSecondOrderStable_iff]
  have hratio : 0 < TauCeti.roundSphereVolume d / ((d : ℝ) + 1) :=
    div_pos (TauCeti.roundSphereVolume_pos d) (by positivity)
  constructor
  · rintro ⟨_, hstab⟩
    let x₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hψ₀_nz : ¬ ((fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
        =ᵐ[sphereMeasure d] 0) := by
      simpa only [one_mul] using
        (zeroMeanNonzeroL2_iff.mp (zeroMeanNonzeroL2_smul_inner hd x₀ one_ne_zero)).2.2
    have hpos := hstab _ (memLp_top_inner x₀) (integral_inner_sphereMeasure d _) hψ₀_nz
    rw [secondDeriv_dipolar_eq hd hm x₀] at hpos
    nlinarith [sq_pos_of_pos hratio]
  · intro hκ
    refine ⟨isEquilibrium_uniformDensity hm, fun ψ hψ hzero hnz ↦ ?_⟩
    rw [secondDeriv_freeEnergy_uniformDensity hm hψ hzero]
    have hψ2 : MemLp ψ 2 (sphereMeasure d) := hψ.mono_exponent le_top
    have hsq_pos : 0 < ∫ x, ψ x ^ 2 ∂sphereMeasure d := integral_sq_pos_of_not_ae_zero hψ2 hnz
    rcases le_or_gt κ 0 with hκ_neg | hκ_pos
    · have hcoef_pos : 0 < m / TauCeti.roundSphereVolume d ^ (m - 2) :=
        div_pos (by linarith) (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _)
      linarith [mul_pos hcoef_pos hsq_pos,
        mul_nonpos_of_nonpos_of_nonneg hκ_neg (sq_nonneg ‖centerOfMass d ψ‖)]
    · calc 0 < (kappa1 d m - κ) *
              ((TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d) :=
            mul_pos (sub_pos.mpr hκ) (mul_pos hratio hsq_pos)
        _ = (m / TauCeti.roundSphereVolume d ^ (m - 2)) * (∫ x, ψ x ^ 2 ∂sphereMeasure d) -
              κ * ((TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) *
                ∫ x, ψ x ^ 2 ∂sphereMeasure d) := by rw [← kappa1_mul_vol_div m]; ring
        _ ≤ (m / TauCeti.roundSphereVolume d ^ (m - 2)) * (∫ x, ψ x ^ 2 ∂sphereMeasure d) -
              κ * ‖centerOfMass d ψ‖ ^ 2 :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left (norm_centerOfMass_sq_le hd hψ2) hκ_pos.le) _

private lemma rpow_strong_convex_lower_bound {m u₀ δ c : ℝ} (hm : 1 < m) (hu₀ : 0 < u₀)
    (hδ : δ ≤ u₀ / 2) (hc : ∀ t ∈ Icc (u₀ - δ) (u₀ + δ), c ≤ m * t ^ (m - 2)) :
    ∀ t ∈ Icc (u₀ - δ) (u₀ + δ),
      (1 / (m - 1)) * u₀ ^ m + (m / (m - 1)) * u₀ ^ (m - 1) * (t - u₀) +
        (c / 2) * (t - u₀) ^ 2 ≤ (1 / (m - 1)) * t ^ m := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ (1 / (m - 1)) * s ^ m - (1 / (m - 1)) * u₀ ^ m -
    (m / (m - 1)) * u₀ ^ (m - 1) * (s - u₀) - (c / 2) * (s - u₀) ^ 2
  let g' : ℝ → ℝ := fun s ↦ (m / (m - 1)) * s ^ (m - 1) -
    (m / (m - 1)) * u₀ ^ (m - 1) - c * (s - u₀)
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hs_pos : ∀ s ∈ Icc (u₀ - δ) (u₀ + δ), 0 < s := fun _ hs ↦ by linarith [hs.1]
  have hg_d (s : ℝ) (hs : s ∈ Icc (u₀ - δ) (u₀ + δ)) : HasDerivAt g (g' s) s :=
    ((((((hasDerivAt_id s).rpow_const (p := m) (Or.inl (hs_pos s hs).ne')).const_mul
      (1 / (m - 1))).sub_const _).congr_deriv (by dsimp only [id_eq]; field_simp [hm1])).fun_sub
      ((((hasDerivAt_id s).sub_const u₀).const_mul _).congr_deriv (mul_one _))).fun_sub
      (((((hasDerivAt_id s).sub_const u₀).pow 2).const_mul (c / 2)).congr_deriv
        (by dsimp only [id_eq]; ring))
  have hg'_d (s : ℝ) (hs : s ∈ Icc (u₀ - δ) (u₀ + δ)) : HasDerivAt g' (m * s ^ (m - 2) - c) s :=
    ((((((hasDerivAt_id s).rpow_const (p := m - 1) (Or.inl (hs_pos s hs).ne')).const_mul
      (m / (m - 1))).sub_const _).congr_deriv
      (by dsimp only [id_eq]; rw [show m - 1 - 1 = m - 2 by ring]; field_simp [hm1])).fun_sub
      ((((hasDerivAt_id s).sub_const u₀).const_mul c).congr_deriv (mul_one c)))
  have hg'_mono : MonotoneOn g' (Icc (u₀ - δ) (u₀ + δ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs ↦ (hg'_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg'_d s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ sub_nonneg.mpr (hc s (interior_subset hs)))
  have hu₀_mem : u₀ ∈ Icc (u₀ - δ) (u₀ + δ) := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hsubR : Icc u₀ (u₀ + δ) ⊆ Icc (u₀ - δ) (u₀ + δ) := Icc_subset_Icc hu₀_mem.1 le_rfl
  have hsubL : Icc (u₀ - δ) u₀ ⊆ Icc (u₀ - δ) (u₀ + δ) := Icc_subset_Icc le_rfl hu₀_mem.2
  suffices h0 : g u₀ ≤ g t by
    simp only [g, sub_self, mul_zero, zero_pow two_ne_zero] at h0
    exact sub_nonneg.mp (by ring_nf at h0 ⊢; exact h0)
  rcases le_total u₀ t with hle | hle
  · exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u₀ (u₀ + δ))
      (fun s hs ↦ (hg_d s (hsubR hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_d s (hsubR (interior_subset hs))).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [show (0 : ℝ) = g' u₀ by simp [g']]
        exact hg'_mono hu₀_mem (hsubR (interior_subset hs)) (interior_subset hs).1)
      ⟨le_rfl, hu₀_mem.2⟩ ⟨hle, ht.2⟩ hle
  · exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (u₀ - δ) u₀)
      (fun s hs ↦ (hg_d s (hsubL hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_d s (hsubL (interior_subset hs))).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [show (0 : ℝ) = g' u₀ by simp [g']]
        exact hg'_mono (hsubL (interior_subset hs)) hu₀_mem (interior_subset hs).2)
      ⟨ht.1, hle⟩ ⟨hu₀_mem.1, le_rfl⟩ hle

/-- Nonlinear strict $L^\infty$-local stability of $\rho_{\mathrm{uni}}$ ($d \ge 1$, $m > 1$,
$0 \le \kappa < \kappa_1$). -/
theorem isStrictLInftyLocalMin_uniformDensity {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    (hκ0 : 0 ≤ κ) (hκ : κ < kappa1 d m) :
    IsStrictLInftyLocalMin d m κ (uniformDensity d) := by
  rw [isStrictLInftyLocalMin_iff]
  set V := TauCeti.roundSphereVolume d
  have hV : 0 < V := TauCeti.roundSphereVolume_pos d
  set u₀ : ℝ := 1 / V
  have hu₀ : 0 < u₀ := div_pos one_pos hV
  have hu₀_rpow : m * u₀ ^ (m - 2) = kappa1 d m * (V / ((d : ℝ) + 1)) := by
    rw [kappa1_mul_vol_div]; dsimp only [u₀, V]; rw [one_div, Real.inv_rpow hV.le]; ring
  have hgap : κ * (V / ((d : ℝ) + 1)) < m * u₀ ^ (m - 2) := by
    rw [hu₀_rpow]; exact mul_lt_mul_of_pos_right hκ (div_pos hV (by positivity))
  set c : ℝ := (κ * (V / ((d : ℝ) + 1)) + m * u₀ ^ (m - 2)) / 2
  have hc_gt : κ * (V / ((d : ℝ) + 1)) < c := by dsimp [c]; linarith
  have hc_lt : c < m * u₀ ^ (m - 2) := by dsimp [c]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    (((continuousAt_id.rpow_const (Or.inl hu₀.ne')).const_mul m).preimage_mem_nhds
      (Ioi_mem_nhds hc_lt))
  set δ : ℝ := min (u₀ / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hu₀) (half_pos hδ₁_pos)
  have hc_on : ∀ t ∈ Icc (u₀ - δ) (u₀ + δ), c ≤ m * t ^ (m - 2) := fun t ht ↦
    (hδ₁ (mem_ball_iff_norm.mpr (by
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos))))).le
  have huni := isProbDensity_iff.mp (isProbDensity_uniformDensity d)
  refine ⟨isProbDensity_uniformDensity d, δ, hδ_pos, fun ν hν heLp hne ↦ ?_⟩
  rcases isProbDensity_iff.mp hν with ⟨hν_int, hν_nn, hν_mass⟩
  let ψ : UnitSphere d → ℝ := fun x ↦ ν x - uniformDensity d x
  have hψ_top : MemLp ψ ⊤ (sphereMeasure d) := heLp.trans ENNReal.ofReal_lt_top
  have hν_mem : ∀ᵐ x ∂sphereMeasure d, ν x ∈ Icc (u₀ - δ) (u₀ + δ) := by
    filter_upwards [ae_abs_le_toReal_eLpNorm_top hψ_top] with x hx
    have hle : |ψ x| ≤ δ := hx.trans (by
      have hm_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (heLp.le : eLpNorm ψ ⊤ _ ≤ _)
      rwa [ENNReal.toReal_ofReal hδ_pos.le] at hm_le)
    dsimp [ψ] at hle; rw [uniformDensity_apply] at hle
    rcases abs_le.mp hle with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hνm_int : Integrable (fun x ↦ ν x ^ m) (sphereMeasure d) :=
    (integrable_const ((u₀ + δ) ^ m)).mono'
      (aestronglyMeasurable_rpow_of_nonneg_ae (by linarith) hν_int.aestronglyMeasurable hν_nn)
      (hν_mem.mono fun x hx ↦ by
        have hpos : 0 ≤ ν x := by linarith [hx.1, min_le_left (u₀ / 2) (δ₁ / 2)]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos m)]
        exact Real.rpow_le_rpow hpos hx.2 (by linarith))
  rw [extFreeEnergy_eq_ofReal_freeEnergy hm hκ0 (isProbDensity_uniformDensity d)
      (by rw [uniformDensity_def]; exact integrable_const _),
    extFreeEnergy_eq_ofReal_freeEnergy hm hκ0 hν hνm_int]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (by rw [freeEnergy_uniformDensity]; have : 0 < m - 1 := sub_pos.mpr hm; positivity)).mpr ?_
  have hψ2 : MemLp ψ 2 (sphereMeasure d) := hψ_top.mono_exponent le_top
  have hψ_int : Integrable ψ (sphereMeasure d) := hψ2.integrable one_le_two
  have hsq_pos : 0 < ∫ x, ψ x ^ 2 ∂sphereMeasure d :=
    integral_sq_pos_of_not_ae_zero hψ2 (fun h0 ↦ hne (h0.mono fun _ hx ↦ sub_eq_zero.mp hx))
  have hψ_zero : ∫ x, ψ x ∂sphereMeasure d = 0 := by
    dsimp [ψ]; rw [integral_sub hν_int huni.1, hν_mass, huni.2.2, sub_self]
  have hcm_eq : centerOfMass d ν = centerOfMass d ψ := by
    conv_lhs => rw [show ν = fun x ↦ u₀ + 1 * ψ x by
      ext x; dsimp only [ψ]; rw [uniformDensity_apply, one_mul]; ring]
    rw [centerOfMass_const_add_mul u₀ 1 hψ_int, one_smul]
  have hpt : (fun x ↦ (1 / (m - 1)) * u₀ ^ m +
        (m / (m - 1)) * u₀ ^ (m - 1) * ψ x + (c / 2) * ψ x ^ 2)
      ≤ᵐ[sphereMeasure d] fun x ↦ (1 / (m - 1)) * ν x ^ m :=
    hν_mem.mono fun x hx ↦ by
      simpa [ψ, uniformDensity_apply, u₀] using
        rpow_strong_convex_lower_bound hm hu₀ (min_le_left _ _) hc_on (ν x) hx
  have hint_ineq := integral_mono_ae
    (((integrable_const _).fun_add (hψ_int.const_mul _)).fun_add (hψ2.integrable_sq.const_mul _))
    (hνm_int.const_mul (1 / (m - 1))) hpt
  rw [integral_add ((integrable_const _).fun_add (hψ_int.const_mul _))
      (hψ2.integrable_sq.const_mul _),
    integral_add (integrable_const _) (hψ_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hψ_zero,
    mul_zero, add_zero] at hint_ineq
  have hcm_le : (κ / 2) * ‖centerOfMass d ν‖ ^ 2 ≤
      (κ / 2) * ((V / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d) := by
    rw [hcm_eq]; exact mul_le_mul_of_nonneg_left (norm_centerOfMass_sq_le hd hψ2) (by positivity)
  rw [freeEnergy_eq_entropy_sub_centerOfMass_sq (isProbDensity_uniformDensity d),
    freeEnergy_eq_entropy_sub_centerOfMass_sq hν, centerOfMass_uniformDensity, norm_zero,
    zero_pow two_ne_zero, mul_zero, sub_zero,
    show (∫ x, uniformDensity d x ^ m ∂sphereMeasure d) = ∫ _, u₀ ^ m ∂sphereMeasure d by
      simp only [uniformDensity_apply, u₀, V]]
  linarith [mul_pos (div_pos (sub_pos.mpr hc_gt) two_pos) hsq_pos]

/-- Nonlinear $L^\infty$-local stability of $\rho_{\mathrm{uni}}$ ($d \ge 1$, $m > 1$,
$0 \le \kappa < \kappa_1$). -/
theorem isLInftyLocalMin_uniformDensity {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    (hκ0 : 0 ≤ κ) (hκ : κ < kappa1 d m) :
    IsLInftyLocalMin d m κ (uniformDensity d) := by
  rw [isLInftyLocalMin_iff]
  rcases isStrictLInftyLocalMin_iff.mp
    (isStrictLInftyLocalMin_uniformDensity hd hm hκ0 hκ) with ⟨hprob, δ, hδ, hstrict⟩
  refine ⟨hprob, δ, hδ, fun ν hν heLp ↦ ?_⟩
  by_cases hae : ν =ᵐ[sphereMeasure d] uniformDensity d
  · exact (extFreeEnergy_congr_ae hae.symm).le
  · exact (hstrict ν hν heLp hae).le

/-- Nonlinear $L^\infty$-local instability of $\rho_{\mathrm{uni}}$ for $\kappa > \kappa_1$. -/
theorem not_isLInftyLocalMin_uniformDensity_of_gt {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    (hκ : kappa1 d m < κ) :
    ¬ IsLInftyLocalMin d m κ (uniformDensity d) := by
  intro hloc
  rcases isLInftyLocalMin_iff.mp hloc with ⟨_, δ, hδ_pos, hmin⟩
  have hκ_pos : 0 < κ := (kappa1_pos (by linarith : 0 < m)).trans hκ
  set V := TauCeti.roundSphereVolume d
  have hV : 0 < V := TauCeti.roundSphereVolume_pos d
  let x₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  let ψ₀ : UnitSphere d → ℝ := fun x ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫
  have hψ₀_bd (x : UnitSphere d) : |ψ₀ x| ≤ 1 := abs_le.mpr (inner_mem_Icc_unitSphere x₀ x)
  have hψ₀_top : MemLp ψ₀ ⊤ (sphereMeasure d) := memLp_top_inner x₀
  have hψ₀_zero : ∫ x, ψ₀ x ∂sphereMeasure d = 0 := integral_inner_sphereMeasure d _
  let g : ℝ → ℝ := fun ε ↦ freeEnergy d m κ (fun x ↦ uniformDensity d x + ε * ψ₀ x)
  have hcore := hasDerivAt_linear_perturbation_core (m := m) (κ := κ) (M := 1) zero_le_one
    (hψ₀_top.integrable le_top) hψ₀_zero hψ₀_bd
  set r : ℝ := 1 / (2 * V * (1 + 1))
  have hr : 0 < r := by positivity
  have hg''0_neg : deriv (deriv g) 0 < 0 := by
    dsimp [g]; rw [secondDeriv_dipolar_eq hd hm x₀]
    nlinarith [sq_pos_of_pos (div_pos hV (by positivity : (0 : ℝ) < (d : ℝ) + 1))]
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp
    (hcore.2.2.differentiableAt.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0))
  rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext t; simp [lt_iff_le_and_ne, eq_comm]] at hsl
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hsl.eventually (Iio_mem_nhds hg''0_neg)))
  set ε₀ : ℝ := min (min (r / 2) (r₁ / 2)) (δ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min (half_pos hr) (half_pos hr₁_pos)) (half_pos hδ_pos)
  have hε₀_r : ε₀ < r :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hr)
  have hε₀_r1 : ε₀ < r₁ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hr₁_pos)
  have hε₀_δ : ε₀ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hg_lt : g ε₀ < g 0 := strictAntiOn_of_deriv_neg (convex_Icc 0 ε₀)
    (fun t ht ↦ (hcore.1 t (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hε₀_r)).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have hsl_neg : slope (deriv g) 0 t < 0 := hr₁
        (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]
            exact lt_of_lt_of_le ht.2 hε₀_r1.le) ht.1
      rwa [slope_def_field, hcore.2.1.deriv, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul]
        at hsl_neg)
    ⟨le_rfl, hε₀_pos.le⟩ ⟨hε₀_pos.le, le_rfl⟩ hε₀_pos
  let ν : UnitSphere d → ℝ := fun x ↦ uniformDensity d x + ε₀ * ψ₀ x
  have heLp_ψ₀ : eLpNorm ψ₀ ⊤ (sphereMeasure d) ≤ ENNReal.ofReal 1 := by
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) (μ := sphereMeasure d) (C := 1)
      (continuous_const.inner continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hψ₀_bd x)
  have hν_prob : IsProbDensity d ν := isProbDensity_uniformDensity_add_smul hψ₀_top hψ₀_zero (by
    have htoReal : (eLpNorm ψ₀ ⊤ (sphereMeasure d)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_ψ₀
    rw [abs_of_pos hε₀_pos]
    calc ε₀ * (eLpNorm ψ₀ ⊤ (sphereMeasure d)).toReal ≤ ε₀ * 1 :=
          mul_le_mul_of_nonneg_left htoReal hε₀_pos.le
      _ < r := by rw [mul_one]; exact hε₀_r
      _ < 1 / (2 * V) := by dsimp [r]; field_simp [hV.ne']; norm_num)
  have hν_dist : eLpNorm (fun x ↦ ν x - uniformDensity d x) ⊤ (sphereMeasure d) <
      ENNReal.ofReal δ := by
    rw [show (fun x ↦ ν x - uniformDensity d x) = fun x ↦ ε₀ * ψ₀ x by ext x; simp [ν]]
    have hb := eLpNorm_le_of_ae_bound (p := ⊤) (μ := sphereMeasure d) (C := ε₀)
      ((continuous_const.inner continuous_subtype_val).const_mul ε₀).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε₀_pos]
        simpa using mul_le_mul_of_nonneg_left (hψ₀_bd x) hε₀_pos.le)
    exact lt_of_le_of_lt (by simpa using hb) ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hε₀_δ)
  have hνm_int : Integrable (fun x ↦ ν x ^ m) (sphereMeasure d) := by
    have hcont : Continuous ν := by
      simp_rw [ν, uniformDensity_apply]
      exact continuous_const.add ((continuous_const.inner continuous_subtype_val).const_mul ε₀)
    refine (hcont.rpow_const fun x ↦ Or.inl ?_).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hmem : ε₀ ∈ ball (0 : ℝ) r := by
      rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hε₀_pos]
    exact (lt_of_lt_of_le (by positivity)
      (uniformDensity_add_mem_Icc zero_le_one hψ₀_bd x hmem).1).ne'
  have hmin_le := hmin ν hν_prob hν_dist
  rw [extFreeEnergy_eq_ofReal_freeEnergy hm hκ_pos.le (isProbDensity_uniformDensity d)
      (by rw [uniformDensity_def]; exact integrable_const _),
    extFreeEnergy_eq_ofReal_freeEnergy hm hκ_pos.le hν_prob hνm_int] at hmin_le
  have hg0_eq : freeEnergy d m κ (uniformDensity d) = g 0 :=
    freeEnergy_congr_ae (ae_of_all _ fun x ↦ by simp)
  rw [hg0_eq] at hmin_le
  have hg0_pos : 0 < g 0 := by
    rw [← hg0_eq, freeEnergy_uniformDensity]; have : 0 < m - 1 := sub_pos.mpr hm; positivity
  exact not_lt_of_ge hmin_le ((ENNReal.ofReal_lt_ofReal_iff hg0_pos).mpr hg_lt)

/-- At $m = 1$, the critical threshold $\kappa_1$ evaluates to $d + 1$. -/
theorem kappa1_one (d : ℕ) : kappa1 d 1 = (d : ℝ) + 1 := by
  rw [kappa1_def, one_mul, sub_self, Real.rpow_zero, div_one]

/-- In the Onsager linear-diffusion limit $m \to 1^+$, $\kappa_1(m) \to d + 1$. -/
theorem tendsto_kappa1_nhdsGT_one (d : ℕ) :
    Filter.Tendsto (kappa1 d) (𝓝[>] 1) (𝓝 ((d : ℝ) + 1)) := by
  have hV := TauCeti.roundSphereVolume_pos d
  have hcont : Continuous (kappa1 d) := by
    rw [show kappa1 d = fun m ↦ m * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ^ (m - 1) from
      funext (kappa1_def d)]
    exact (continuous_id.mul continuous_const).div
      ((Real.continuous_const_rpow hV.ne').comp (continuous_id.sub continuous_const))
      fun m ↦ (Real.rpow_pos_of_pos hV (m - 1)).ne'
  rw [← kappa1_one d]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt

end Papers.arxiv_2509_23227
