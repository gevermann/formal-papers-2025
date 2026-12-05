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

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Order.LeftRight
import Papers.arxiv_2509_23227.AppendixAB
import Papers.arxiv_2509_23227.AppendixC
import Papers.arxiv_2509_23227.AppendixD
import Papers.arxiv_2509_23227.SphereZonal
import Papers.arxiv_2509_23227.UniformStability

/-!
# Canonical Equilibrium Profiles, Moment Systems, and Effective Interaction Strength

Radon-Nikodym bridges on $\mathbb{S}^d$, strict bound $\|c_\rho\| < 1$, Karush-Kuhn-Tucker to
zonal profile reductions, strict-support versus Boltzmann support contrast, full-support and
cap-support moment/energy identities, and the canonical fixed-moment family `canonicalProfile`
with `effectiveKappa` on $s \in [0, 1)$ under standard Lean axioms.

## Main declarations

* `isProbDensity_rnDeriv_of_absolutelyContinuous`,
  `densityMeasure_rnDeriv_of_absolutelyContinuous`, `extMeasureFreeEnergy_densityMeasure`,
  `norm_centerOfMass_le_one`, `norm_centerOfMass_lt_one`
* `kktProfile_eq_fsProfile`, `kktProfile_eq_csProfile`, `not_isProbDensity_kktProfile_of_le_neg`,
  `support_csProfile_ssubset_univ`, `support_boltzmann_eq_univ`
* `freeEnergy_fsProfile_eq`, `freeEnergy_uniformDensity_sub_fsProfile`, `freeEnergy_csProfile_eq`,
  `freeEnergy_uniformDensity_sub_csProfile`, `fsProfile_params_of_moments`,
  `csProfile_params_of_moments`
* `criticalS`, `fsEtaOfS`, `csPhiOfS`, `effectiveKappa`, `canonicalLambda`, `canonicalProfile`,
  `continuousOn_effectiveKappa`, `tendsto_effectiveKappa_nhdsLT_one`,
  `isProbDensity_canonicalProfile`, `centerOfMass_canonicalProfile`

## Source correspondence

* `arXiv:2509.23227`, `main.tex`: `\label{eqn:cm}`, `\label{eqn:rhok-fs-m2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Measure-level free energy, Radon-Nikodym bridges, and center-of-mass bounds -/

/-- The Radon-Nikodym derivative of $\mu \ll \mathrm{d}S$ is a probability density on
$\mathbb{S}^d$. -/
theorem isProbDensity_rnDeriv_of_absolutelyContinuous {d : ℕ} {μ : Measure (UnitSphere d)}
    [IsProbabilityMeasure μ] (hμ : μ ≪ sphereMeasure d) :
    IsProbDensity d (fun x ↦ (μ.rnDeriv (sphereMeasure d) x).toReal) := by
  rw [isProbDensity_iff]
  refine ⟨Measure.integrable_toReal_rnDeriv, ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [Measure.integral_toReal_rnDeriv hμ, probReal_univ]

/-- Reconstructing `densityMeasure` from the Radon-Nikodym derivative of $\mu \ll \mathrm{d}S$
gives $\mu$. -/
theorem densityMeasure_rnDeriv_of_absolutelyContinuous {d : ℕ} {μ : Measure (UnitSphere d)}
    [IsProbabilityMeasure μ] (hμ : μ ≪ sphereMeasure d) :
    densityMeasure d (fun x ↦ (μ.rnDeriv (sphereMeasure d) x).toReal) = μ := by
  have := Measure.haveLebesgueDecomposition_of_finiteMeasure (μ := μ) (ν := sphereMeasure d)
  rw [densityMeasure_def, withDensity_congr_ae
    ((μ.rnDeriv_lt_top (sphereMeasure d)).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)]
  exact Measure.withDensity_rnDeriv_eq μ (sphereMeasure d) hμ

/-- `densityMeasure d ρ` is a probability measure whenever $\rho$ is a probability density. -/
theorem isProbabilityMeasure_densityMeasure {d : ℕ} {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) : IsProbabilityMeasure (densityMeasure d ρ) := by
  rcases isProbDensity_iff.mp hρ with ⟨hint, hnn, hmass⟩
  exact ⟨by rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, hmass, ENNReal.ofReal_one]⟩

/-- Every `densityMeasure d ρ` is absolutely continuous with respect to `sphereMeasure d`. -/
theorem absolutelyContinuous_densityMeasure {d : ℕ} (ρ : UnitSphere d → ℝ) :
    densityMeasure d ρ ≪ sphereMeasure d := by
  rw [densityMeasure_def]; exact withDensity_absolutelyContinuous (sphereMeasure d) _

/-- `extMeasureFreeEnergy` on `densityMeasure d ρ` coincides with `extFreeEnergy` on $\rho$. -/
theorem extMeasureFreeEnergy_densityMeasure {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) :
    extMeasureFreeEnergy d m κ (densityMeasure d ρ) = extFreeEnergy d m κ ρ := by
  rcases isProbDensity_iff.mp hρ with ⟨hint, hnn, -⟩
  rw [extMeasureFreeEnergy_def, densityMeasure_def]
  refine extFreeEnergy_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ (sphereMeasure d) hint.aemeasurable.ennreal_ofReal,
    hnn] with x hx hx_nn
  rw [hx, ENNReal.toReal_ofReal hx_nn]

/-- The center of mass of any probability density on $\mathbb{S}^d$ satisfies $\|c_\rho\| \le 1$. -/
theorem norm_centerOfMass_le_one {d : ℕ} {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ) :
    ‖centerOfMass d ρ‖ ≤ 1 := by
  rcases isProbDensity_iff.mp hρ with ⟨_, hnn, hmass⟩
  rw [centerOfMass_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (Eq.trans ?_ hmass))
  refine integral_congr_ae (hnn.mono fun x hx ↦ ?_)
  dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx, norm_eq_of_mem_sphere x, mul_one]

/-- For $d \ge 1$, any probability density on $\mathbb{S}^d$ satisfies $\|c_\rho\| < 1$. -/
theorem norm_centerOfMass_lt_one {d : ℕ} (hd : 1 ≤ d) {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) : ‖centerOfMass d ρ‖ < 1 := by
  rcases isProbDensity_iff.mp hρ with ⟨hint, hnn, hmass⟩
  refine lt_of_le_of_ne (norm_centerOfMass_le_one hρ) fun hc ↦ ?_
  let x₀ : UnitSphere d := ⟨centerOfMass d ρ, mem_sphere_zero_iff_norm.mpr hc⟩
  have hsmul : Integrable (fun x : UnitSphere d ↦ ρ x • (x : AmbientSpace d)) (sphereMeasure d) :=
    hint.norm.mono' (hint.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
  have hclm := (innerSL ℝ (x₀ : AmbientSpace d)).integral_comp_comm hsmul
  have hinner : ∫ x : UnitSphere d,
      ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ * ρ x ∂sphereMeasure d = 1 := by
    have h1 : ((innerSL ℝ) (x₀ : AmbientSpace d)) (centerOfMass d ρ) = 1 := by
      rw [innerSL_apply_apply]; change ⟪centerOfMass d ρ, centerOfMass d ρ⟫ = 1
      rw [real_inner_self_eq_norm_sq, hc, one_pow]
    rw [← centerOfMass_def] at hclm
    exact (integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right, mul_comm])).trans (hclm.trans h1)
  let g : UnitSphere d → ℝ := fun x ↦ (1 - ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) * ρ x
  have hg_int : Integrable g (sphereMeasure d) :=
    (hint.const_mul 2).mono' (((continuous_const.sub
      (continuous_const.inner continuous_subtype_val)).aestronglyMeasurable).mul
      hint.aestronglyMeasurable) (hnn.mono fun x hx ↦ by
        have hb := inner_mem_Icc_unitSphere x₀ x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hb.2]) hx)]; nlinarith [hb.1])
  have hg_nn : 0 ≤ᵐ[sphereMeasure d] g :=
    hnn.mono fun x hx ↦ mul_nonneg (by linarith [(inner_mem_Icc_unitSphere x₀ x).2]) hx
  have hg_zero : ∫ x, g x ∂sphereMeasure d = 0 := by
    have hmul : Integrable (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ *
        ρ x) (sphereMeasure d) := (hint.sub hg_int).congr (ae_of_all _ fun x ↦ by dsimp [g]; ring)
    rw [show g = fun x ↦ ρ x - ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ * ρ x by
      ext x; dsimp [g]; ring, integral_sub hint hmul, hmass, hinner, sub_self]
  have hne_ae : ∀ᵐ x ∂sphereMeasure d, x ≠ x₀ := by
    rw [ae_iff, show {x : UnitSphere d | ¬ x ≠ x₀} = {x₀} by ext x; simp]
    exact sphereMeasure_singleton hd x₀
  have hρ0 : ρ =ᵐ[sphereMeasure d] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_zero, hne_ae]
      with x hx hne
    have hlt1 : ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ≠ 1 := fun heq ↦ hne <| Subtype.ext <|
      by have hnsq := norm_sub_sq_unitSphere x₀ x
         rw [heq, mul_one, sub_self, sq_eq_zero_iff, norm_sub_eq_zero_iff] at hnsq; exact hnsq.symm
    exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hlt1.symm)
  linarith [(integral_congr_ae hρ0).trans (integral_zero (UnitSphere d) ℝ)]

/-! ### Karush-Kuhn-Tucker profile properties, zonal reductions, and support contrast -/

/-- Continuity of `kktProfile d m lam v` on $\mathbb{S}^d$ for $m > 1$. -/
theorem continuous_kktProfile {d : ℕ} {m : ℝ} (hm : 1 < m) (lam : ℝ) (v : AmbientSpace d) :
    Continuous (kktProfile d m lam v) := by
  rw [kktProfile_def]
  exact continuous_const.mul (Continuous.rpow_const
    ((continuous_const.add (continuous_const.inner continuous_subtype_val)).max continuous_const)
    fun _ ↦ Or.inr (one_div_pos.mpr (sub_pos.mpr hm)).le)

/-- Pointwise nonnegativity of `kktProfile d m lam v` for $m > 1$. -/
theorem kktProfile_nonneg {d : ℕ} {m : ℝ} (hm : 1 < m) (lam : ℝ) (v : AmbientSpace d)
    (x : UnitSphere d) : 0 ≤ kktProfile d m lam v x := by
  rw [kktProfile_apply]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hm.le) (by linarith)) _)
    (Real.rpow_nonneg (le_max_right _ _) _)

/-- Karush-Kuhn-Tucker inequality $\frac{m}{m-1}\rho(x)^{m-1} \ge \lambda + \langle v, x\rangle$. -/
theorem kktProfile_rpow_ge {d : ℕ} {m : ℝ} (hm : 1 < m) (lam : ℝ) (v : AmbientSpace d)
    (x : UnitSphere d) :
    (m / (m - 1)) * kktProfile d m lam v x ^ (m - 1) ≥ lam + ⟪v, (x : AmbientSpace d)⟫ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  have hc : 0 ≤ (m - 1) / m := div_nonneg hm1.le hm0.le
  have hmx : 0 ≤ max (lam + ⟪v, (x : AmbientSpace d)⟫) 0 := le_max_right _ _
  rw [kktProfile_apply, Real.mul_rpow (Real.rpow_nonneg hc _) (Real.rpow_nonneg hmx _),
    ← Real.rpow_mul hc, ← Real.rpow_mul hmx, one_div_mul_cancel hm1.ne', Real.rpow_one,
    Real.rpow_one, show (m / (m - 1)) * (((m - 1) / m) * max (lam + ⟪v, (x : AmbientSpace d)⟫) 0) =
      max (lam + ⟪v, (x : AmbientSpace d)⟫) 0 by field_simp [hm1.ne', hm0.ne']]
  exact le_max_left _ _

/-- Complementary slackness
$\rho(x)\left(\frac{m}{m-1}\rho(x)^{m-1} - (\lambda + \langle v, x\rangle)\right) = 0$. -/
theorem mul_kktProfile_rpow_sub_eq_zero {d : ℕ} {m : ℝ} (hm : 1 < m) (lam : ℝ)
    (v : AmbientSpace d) (x : UnitSphere d) :
    kktProfile d m lam v x * ((m / (m - 1)) * kktProfile d m lam v x ^ (m - 1) -
      (lam + ⟪v, (x : AmbientSpace d)⟫)) = 0 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  rcases le_or_gt 0 (lam + ⟪v, (x : AmbientSpace d)⟫) with hge | hlt
  · have hc : 0 ≤ (m - 1) / m := div_nonneg hm1.le hm0.le
    rw [kktProfile_apply, max_eq_left hge,
      Real.mul_rpow (Real.rpow_nonneg hc _) (Real.rpow_nonneg hge _),
      ← Real.rpow_mul hc, ← Real.rpow_mul hge, one_div_mul_cancel hm1.ne', Real.rpow_one,
      Real.rpow_one]
    have hz : (m / (m - 1)) * (((m - 1) / m) * (lam + ⟪v, (x : AmbientSpace d)⟫)) -
        (lam + ⟪v, (x : AmbientSpace d)⟫) = 0 := by field_simp [hm1.ne', hm0.ne']; ring
    rw [hz, mul_zero]
  · rw [kktProfile_apply, max_eq_right hlt.le, Real.zero_rpow (one_div_pos.mpr hm1).ne',
      mul_zero, zero_mul]

/-- When $\kappa s \ge 0$ and $\lambda \ge \kappa s$, `kktProfile` reduces to `fsProfile`. -/
theorem kktProfile_eq_fsProfile {d : ℕ} {m κ lam s : ℝ} (hks : 0 ≤ κ * s) (hlam : κ * s ≤ lam)
    (x₀ : UnitSphere d) :
    kktProfile d m lam ((κ * s) • (x₀ : AmbientSpace d)) = fsProfile d m κ lam s x₀ := by
  ext x; rw [kktProfile_apply, fsProfile_apply, real_inner_smul_left, ← cos_colatitude x₀ x,
    max_eq_left (by nlinarith [Real.neg_one_le_cos (colatitude x₀ x)])]

/-- When $m > 1$, $\kappa s > 0$, and $-\kappa s < \lambda < \kappa s$, `kktProfile` reduces to
`csProfile`. -/
theorem kktProfile_eq_csProfile {d : ℕ} {m κ lam s : ℝ} (hm : 1 < m) (hks : 0 < κ * s)
    (hlam1 : -(κ * s) < lam) (hlam2 : lam < κ * s) (x₀ : UnitSphere d) :
    kktProfile d m lam ((κ * s) • (x₀ : AmbientSpace d)) = csProfile d m κ lam s x₀ := by
  ext x; rw [kktProfile_apply, csProfile_apply, real_inner_smul_left, ← cos_colatitude x₀ x]
  set θ := colatitude x₀ x; set c := -lam / (κ * s)
  have hθ := colatitude_mem_Icc x₀ x
  have hc : c ∈ Icc (-1) 1 :=
    ⟨(le_div_iff₀ hks).mpr (by linarith), (div_le_iff₀ hks).mpr (by linarith)⟩
  have hiff : θ ≤ Real.arccos c ↔ 0 ≤ lam + κ * s * Real.cos θ := by
    rw [← Real.strictAntiOn_cos.le_iff_ge ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩ hθ,
      Real.cos_arccos hc.1 hc.2, div_le_iff₀ hks]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  split_ifs with hcap
  · rw [max_eq_left (hiff.mp hcap.2)]
  · rw [max_eq_right (le_of_not_gt fun hp ↦ hcap ⟨hθ.1, hiff.mpr hp.le⟩),
      Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hm)).ne', mul_zero]

private lemma csProfile_eq_fsProfile_of_eq {d : ℕ} {m κ s : ℝ} (hks : 0 < κ * s)
    (x₀ : UnitSphere d) : csProfile d m κ (κ * s) s x₀ = fsProfile d m κ (κ * s) s x₀ := by
  ext x; rw [csProfile_apply, fsProfile_apply,
    show -(κ * s) / (κ * s) = -1 by rw [neg_div, div_self hks.ne'], Real.arccos_neg_one]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (colatitude_mem_Icc x₀ x) h

/-- When $m > 1$ and $\lambda \le -\|v\|$, `kktProfile d m lam v` vanishes identically. -/
theorem kktProfile_eq_zero_of_le_neg {d : ℕ} {m lam : ℝ} (hm : 1 < m) {v : AmbientSpace d}
    (hlam : lam ≤ -‖v‖) : kktProfile d m lam v = 0 := by
  ext x; rw [kktProfile_apply, Pi.zero_apply]
  have hcs := real_inner_le_norm v (x : AmbientSpace d)
  rw [norm_eq_of_mem_sphere x, mul_one] at hcs
  rw [max_eq_right (by linarith), Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hm)).ne', mul_zero]

/-- When $m > 1$ and $\lambda \le -\|v\|$, `kktProfile d m lam v` is not a probability density. -/
theorem not_isProbDensity_kktProfile_of_le_neg {d : ℕ} {m lam : ℝ} (hm : 1 < m)
    {v : AmbientSpace d} (hlam : lam ≤ -‖v‖) : ¬ IsProbDensity d (kktProfile d m lam v) := by
  rw [kktProfile_eq_zero_of_le_neg hm hlam, isProbDensity_iff]; rintro ⟨-, -, hm⟩; simp at hm

/-- For $m > 1$, $\kappa s > 0$, and $-\kappa s < \lambda < \kappa s$, `csProfile` has support
strictly contained in $\mathbb{S}^d$. -/
theorem support_csProfile_ssubset_univ {d : ℕ} {m κ lam s : ℝ} (hm : 1 < m) (hks : 0 < κ * s)
    (hlam1 : -(κ * s) < lam) (hlam2 : lam < κ * s) (x₀ : UnitSphere d) :
    Function.support (csProfile d m κ lam s x₀) ⊂ Set.univ := by
  rw [← kktProfile_eq_csProfile hm hks hlam1 hlam2 x₀, ssubset_univ_iff]; intro hall
  let y : UnitSphere d := ⟨-(x₀ : AmbientSpace d), by simp⟩
  have hy : y ∈ Function.support (kktProfile d m lam ((κ * s) • (x₀ : AmbientSpace d))) :=
    hall ▸ mem_univ y
  have hinner : ⟪(κ * s) • (x₀ : AmbientSpace d), (y : AmbientSpace d)⟫ = -(κ * s) := by
    change ⟪(κ * s) • (x₀ : AmbientSpace d), -(x₀ : AmbientSpace d)⟫ = -(κ * s)
    rw [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x₀, one_pow, mul_one]
  rw [Function.mem_support, kktProfile_apply, hinner, max_eq_right (by linarith),
    Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hm)).ne', mul_zero] at hy
  exact hy rfl

/-- Every Boltzmann-Gibbs density $Z^{-1}\exp\langle v, x\rangle$ ($Z \ne 0$) has full support. -/
theorem support_boltzmann_eq_univ {d : ℕ} {Z : ℝ} (hZ : Z ≠ 0) (v : AmbientSpace d) :
    Function.support (fun x : UnitSphere d ↦ Z⁻¹ * Real.exp ⟪v, (x : AmbientSpace d)⟫) =
      Set.univ := by ext x; simp [Function.mem_support, hZ, (Real.exp_pos _).ne']

/-! ### Moment equations and free-energy identities for full-support and cap-support profiles -/

private lemma scaleFactor_eq_inv {m κ W I₀ I₁ : ℝ} (hm : 1 < m) (hκ : 0 < κ) (hW : 0 < W)
    (hI₀ : 0 < I₀) (hT : ((m - 1) / m) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2) = κ⁻¹) :
    (((m - 1) / m) * (κ * (I₁ / I₀))) ^ (1 / (m - 1)) = 1 / (W * I₀) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hWI : 0 < W * I₀ := mul_pos hW hI₀
  have hbase : ((m - 1) / m) * (κ * (I₁ / I₀)) = (1 / (W * I₀)) ^ (m - 1) := by
    rw [one_div, Real.inv_rpow hWI.le, Real.mul_rpow hW.le hI₀.le, ← one_div,
      eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hW _).ne' (Real.rpow_pos_of_pos hI₀ _).ne'),
      show I₀ ^ (m - 1) = I₀ ^ (m - 2) * I₀ by rw [← Real.rpow_add_one hI₀.ne']; congr 1; ring]
    calc ((m - 1) / m) * (κ * (I₁ / I₀)) * (W ^ (m - 1) * (I₀ ^ (m - 2) * I₀))
        = κ * (((m - 1) / m) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2)) := by field_simp [hI₀.ne']
      _ = 1 := by rw [hT, mul_inv_cancel₀ hκ.ne']
  rw [hbase, ← Real.rpow_mul (one_div_pos.mpr hWI).le, mul_one_div_cancel hm1.ne', Real.rpow_one]

private lemma energy_algebra_eq {m κ W I₀ I₁ Jₘ : ℝ} (hm : 1 < m) (hκ : 0 < κ) (hW : 0 < W)
    (hI₀ : 0 < I₀) (hI₁ : 0 < I₁)
    (hT : ((m - 1) / m) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2) = κ⁻¹) :
    (1 / (m - 1)) * (W * (1 / (W * I₀)) ^ m * Jₘ) - (κ / 2) * (I₁ / I₀) ^ 2 + κ / 2 =
      κ / 2 - (m * I₁ - 2 * Jₘ) * (1 / (2 * (m - 1) * W ^ (m - 1) * I₀ ^ m)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  have hWm : W ^ m = W ^ (m - 1) * W := by rw [← Real.rpow_add_one hW.ne']; congr 1; ring
  have hIm : I₀ ^ m = I₀ ^ (m - 2) * I₀ ^ 2 := by
    rw [← Real.rpow_natCast I₀ 2, ← Real.rpow_add hI₀]; congr 1; push_cast; ring
  have hκ_eq : κ = m / ((m - 1) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1.ne'
      (Real.rpow_pos_of_pos hW _).ne') hI₁.ne') (Real.rpow_pos_of_pos hI₀ _).ne')]
    calc κ * ((m - 1) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2))
        = m * (κ * (((m - 1) / m) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2))) := by field_simp [hm0.ne']
      _ = m := by rw [hT, mul_inv_cancel₀ hκ.ne', mul_one]
  have t1 : (1 / (m - 1)) * (W * (1 / (W * I₀)) ^ m * Jₘ) =
      (2 * Jₘ) / (2 * (m - 1) * W ^ (m - 1) * I₀ ^ m) := by
    rw [one_div (W * I₀), Real.inv_rpow (mul_pos hW hI₀).le, Real.mul_rpow hW.le hI₀.le, hWm]
    field_simp [hm1.ne', hW.ne', (Real.rpow_pos_of_pos hW (m - 1)).ne',
      (Real.rpow_pos_of_pos hI₀ m).ne']
  have t2 : (κ / 2) * (I₁ / I₀) ^ 2 = (m * I₁) / (2 * (m - 1) * W ^ (m - 1) * I₀ ^ m) := by
    conv_lhs => rw [hκ_eq]
    rw [hIm]; field_simp [hm1.ne', hI₁.ne', hI₀.ne', (Real.rpow_pos_of_pos hW (m - 1)).ne',
      (Real.rpow_pos_of_pos hI₀ (m - 2)).ne']
  rw [t1, t2]; ring

private lemma transition_eq_inv_of_moments {m κ s A W I₀ I₁ : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hW : 0 < W) (hI₀ : 0 < I₀)
    (hA : A = (((m - 1) / m) * (κ * s)) ^ (1 / (m - 1)))
    (hmass : W * A * I₀ = 1) (hcm : W * A * I₁ = s) :
    s = I₁ / I₀ ∧ ((m - 1) / m) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2) = κ⁻¹ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  have hks : 0 < (m - 1) / m * (κ * s) := mul_pos (div_pos hm1 hm0) (mul_pos hκ hs)
  have hs_eq : s = I₁ / I₀ := by rw [← hcm, eq_one_div_of_mul_eq_one_left hmass]; ring
  refine ⟨hs_eq, eq_inv_of_mul_eq_one_right ?_⟩
  have hA_pos : 0 < A := by rw [hA]; exact Real.rpow_pos_of_pos hks _
  have hpow1 : (W * A * I₀) ^ (m - 1) = 1 := by rw [hmass, Real.one_rpow]
  rw [Real.mul_rpow (mul_pos hW hA_pos).le hI₀.le, Real.mul_rpow hW.le hA_pos.le, hA,
    ← Real.rpow_mul hks.le, one_div_mul_cancel hm1.ne', Real.rpow_one, hs_eq,
    show I₀ ^ (m - 1) = I₀ ^ (m - 2) * I₀ by rw [← Real.rpow_add_one hI₀.ne']; congr 1; ring]
    at hpow1
  calc κ * (((m - 1) / m) * W ^ (m - 1) * I₁ * I₀ ^ (m - 2))
      = W ^ (m - 1) * ((m - 1) / m * (κ * (I₁ / I₀))) * (I₀ ^ (m - 2) * I₀) := by
          field_simp [hI₀.ne']
    _ = 1 := hpow1

private lemma kktProfile_zonal_moments {d : ℕ} (hd : 1 ≤ d) {m κ s : ℝ} (hm : 1 < m)
    (hks : 0 < κ * s) (η : ℝ) (x₀ : UnitSphere d) :
    let A := (((m - 1) / m) * (κ * s)) ^ (1 / (m - 1))
    let W := (d : ℝ) * Metric.unitBallVolume d
    let ρ := kktProfile d m (-κ * s * η) ((κ * s) • (x₀ : AmbientSpace d))
    (∫ x, ρ x ∂sphereMeasure d = W * A *
        ∫ θ in (0 : ℝ)..Real.pi, max (Real.cos θ - η) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) ∧
      (centerOfMass d ρ = (W * A * ∫ θ in (0 : ℝ)..Real.pi,
        max (Real.cos θ - η) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) •
        (x₀ : AmbientSpace d)) ∧
      (∫ x, ρ x ^ m ∂sphereMeasure d = W * A ^ m *
        ∫ θ in (0 : ℝ)..Real.pi,
          max (Real.cos θ - η) 0 ^ (m / (m - 1)) * Real.sin θ ^ (d - 1)) := by
  intro A W ρ; have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  have hc_nn : 0 ≤ (m - 1) / m := div_nonneg hm1.le hm0.le
  let g : ℝ → ℝ := fun t ↦ A * max (t - η) 0 ^ (1 / (m - 1))
  have hg : Continuous g := continuous_const.mul
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (one_div_pos.mpr hm1).le)
  have hρ : ∀ x : UnitSphere d, ρ x = g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := fun x ↦ by
    dsimp [ρ, g, A]
    rw [kktProfile_apply, real_inner_smul_left,
      show -κ * s * η + κ * s * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ =
        (κ * s) * (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η) by ring,
      show max ((κ * s) * (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η)) 0 =
        (κ * s) * max (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η) 0 by
        rw [mul_max_of_nonneg _ _ hks.le, mul_zero],
      Real.mul_rpow hks.le (le_max_right _ _), ← mul_assoc, ← Real.mul_rpow hc_nn hks.le]
  have hmass : ∫ x, ρ x ∂sphereMeasure d = W * A *
      ∫ θ in (0 : ℝ)..Real.pi, max (Real.cos θ - η) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) := by
    simp_rw [hρ]; rw [integral_zonal_sphereMeasure hd x₀ (g := g) hg.continuousOn]
    dsimp [g, W]; simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]
  have hint : Integrable ρ (sphereMeasure d) :=
    (integrable_zonal_sphereMeasure x₀ hg.continuousOn).congr (ae_of_all _ fun x ↦ (hρ x).symm)
  let g₁ : ℝ → ℝ := fun t ↦ t * g t
  have hcm : centerOfMass d ρ = (W * A * ∫ θ in (0 : ℝ)..Real.pi,
      max (Real.cos θ - η) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) •
      (x₀ : AmbientSpace d) := by
    rw [centerOfMass_zonal_eq_smul (g := g) x₀ hint hρ]; congr 1
    have heq : (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ * ρ x) =
        fun x : UnitSphere d ↦ g₁ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      ext x; rw [hρ]
    rw [heq, integral_zonal_sphereMeasure hd x₀ (g := g₁) (continuous_id.mul hg).continuousOn]
    have hc : (∫ θ in (0 : ℝ)..Real.pi, g₁ (Real.cos θ) * Real.sin θ ^ (d - 1)) =
        A * ∫ θ in (0 : ℝ)..Real.pi,
          max (Real.cos θ - η) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [g₁, g]; ring
    rw [hc]; dsimp [W]; ring
  let gm : ℝ → ℝ := fun t ↦ A ^ m * max (t - η) 0 ^ (m / (m - 1))
  have hgm : Continuous gm := continuous_const.mul
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (div_pos hm0 hm1).le)
  have hm_int : ∫ x, ρ x ^ m ∂sphereMeasure d = W * A ^ m *
      ∫ θ in (0 : ℝ)..Real.pi, max (Real.cos θ - η) 0 ^ (m / (m - 1)) * Real.sin θ ^ (d - 1) := by
    have heq : (fun x : UnitSphere d ↦ ρ x ^ m) =
        fun x : UnitSphere d ↦ gm ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      ext x; rw [hρ, Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hc_nn hks.le) _)
        (Real.rpow_nonneg (le_max_right _ _) _), ← Real.rpow_mul (le_max_right _ _),
        one_div_mul_eq_div]
    rw [heq, integral_zonal_sphereMeasure hd x₀ (g := gm) hgm.continuousOn]
    have hc : (∫ θ in (0 : ℝ)..Real.pi, gm (Real.cos θ) * Real.sin θ ^ (d - 1)) =
        A ^ m * ∫ θ in (0 : ℝ)..Real.pi,
          max (Real.cos θ - η) 0 ^ (m / (m - 1)) * Real.sin θ ^ (d - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [gm]; ring
    rw [hc]; dsimp [W]; ring
  exact ⟨hmass, hcm, hm_int⟩

private lemma max_integral_eq_fs {p η : ℝ} (hη : η ≤ -1) (w : ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, max (Real.cos θ - η) 0 ^ p * w θ) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ p * w θ :=
  intervalIntegral.integral_congr fun θ _ ↦ by
    rw [max_eq_left (by linarith [Real.neg_one_le_cos θ])]

private lemma max_integral_eq_cap {p φ : ℝ} (hp : 0 < p) (hφ : φ ∈ Icc 0 Real.pi)
    {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ θ in (0 : ℝ)..Real.pi, max (Real.cos θ - Real.cos φ) 0 ^ p * w θ) =
      ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ p * w θ := by
  have hi : ∀ a b, IntervalIntegrable
      (fun θ ↦ max (Real.cos θ - Real.cos φ) 0 ^ p * w θ) volume a b := fun a b ↦
    ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le).mul hw).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi)]
  have h1 : (∫ θ in (0 : ℝ)..φ, max (Real.cos θ - Real.cos φ) 0 ^ p * w θ) =
      ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ p * w θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le hφ.1] at hθ
      rw [max_eq_left (sub_nonneg.mpr (Real.antitoneOn_cos ⟨hθ.1, hθ.2.trans hφ.2⟩ hφ hθ.2))]
  have h2 : (∫ θ in φ..Real.pi, max (Real.cos θ - Real.cos φ) 0 ^ p * w θ) = 0 := by
    rw [intervalIntegral.integral_congr fun θ hθ ↦ ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hφ.2] at hθ
    rw [max_eq_right (sub_nonpos.mpr (Real.antitoneOn_cos hφ ⟨hφ.1.trans hθ.1, hθ.2⟩ hθ.1)),
      Real.zero_rpow hp.ne', zero_mul]
  rw [h1, h2, add_zero]

private lemma fsProfile_equil_props {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hη : η ≤ -1) (hH : transitionH d m η = κ⁻¹) (x₀ : UnitSphere d) :
    let s := fsCenterRatio d m η; let lam := -κ * s * η
    IsProbDensity d (fsProfile d m κ lam s x₀) ∧
      centerOfMass d (fsProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d) ∧
      freeEnergy d m κ (fsProfile d m κ lam s x₀) = κ / 2 - fsG1 d m η * fsG2 d m η := by
  intro s lam; have hs : 0 < s := (fsCenterRatio_mem_Ioo hm hη).1
  have hks : 0 < κ * s := mul_pos hκ hs; have hlam : κ * s ≤ lam := by dsimp [lam]; nlinarith
  set W := (d : ℝ) * Metric.unitBallVolume d
  have hW : 0 < W := mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)
  have hI₀ := fsKernel0_pos (d := d) hm hη; have hI₁ := fsKernel1_pos (d := d) hm hη
  have hA := scaleFactor_eq_inv hm hκ hW hI₀ (by rwa [← transitionH_def])
  rw [← fsCenterRatio_def] at hA
  have hmom := kktProfile_zonal_moments hd hm hks η x₀; dsimp only at hmom
  rcases hmom with ⟨hm1, hcm1, hmint⟩
  have hcm_kern : (∫ θ in (0 : ℝ)..Real.pi,
      max (Real.cos θ - η) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) =
      fsKernel1 d m η := by
    rw [fsKernel1_def]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [max_eq_left (by linarith [Real.neg_one_le_cos θ])]
  rw [kktProfile_eq_fsProfile hks.le hlam x₀] at hm1 hcm1 hmint
  rw [max_integral_eq_fs hη, ← fsKernel0_def, hA] at hm1
  rw [hcm_kern, hA] at hcm1
  rw [max_integral_eq_fs hη, hA] at hmint
  change _ = W * (1 / (W * _)) * _ at hm1
  have hprob : IsProbDensity d (fsProfile d m κ lam s x₀) := by
    rw [isProbDensity_iff, ← kktProfile_eq_fsProfile hks.le hlam x₀]
    refine ⟨(continuous_kktProfile hm lam _).integrable_of_hasCompactSupport (.of_compactSpace _),
      ae_of_all _ (kktProfile_nonneg hm lam _), ?_⟩
    rw [kktProfile_eq_fsProfile hks.le hlam x₀]; dsimp [lam]
    rw [hm1]; field_simp [hW.ne', hI₀.ne']
  have hcm : centerOfMass d (fsProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d) := by
    dsimp [lam]; rw [hcm1]; congr 1
    change W * (1 / (W * fsKernel0 d m η)) * fsKernel1 d m η = fsCenterRatio d m η
    rw [fsCenterRatio_def]; field_simp [hW.ne', hI₀.ne']
  refine ⟨hprob, hcm, ?_⟩
  rw [freeEnergy_eq_entropy_sub_centerOfMass_sq hprob, hcm, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, norm_eq_of_mem_sphere x₀, mul_one]
  dsimp [lam]; rw [hmint, show s = fsKernel1 d m η / fsKernel0 d m η from fsCenterRatio_def d m η,
    fsG1_def, fsG2_def]
  exact energy_algebra_eq hm hκ hW hI₀ hI₁ (by rwa [← transitionH_def])

/-- $L^m$-integrability of `fsProfile` when $m > 1$ and $\lambda \ge \kappa s \ge 0$. -/
theorem integrable_rpow_fsProfile {d : ℕ} {m κ lam s : ℝ} (hm : 1 < m) (hks : 0 ≤ κ * s)
    (hlam : κ * s ≤ lam) (x₀ : UnitSphere d) :
    Integrable (fun x ↦ fsProfile d m κ lam s x₀ x ^ m) (sphereMeasure d) := by
  rw [← kktProfile_eq_fsProfile hks hlam x₀]
  exact ((continuous_kktProfile hm lam _).rpow_const fun _ ↦ Or.inr (by linarith))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- `fsProfile` is a probability density when $\eta \le -1$, $\kappa > 0$, $m > 1$, $d \ge 1$,
and $H(\eta) = \kappa^{-1}$. -/
theorem isProbDensity_fsProfile_of_transitionH {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hη : η ≤ -1) (hH : transitionH d m η = κ⁻¹) (x₀ : UnitSphere d) :
    IsProbDensity d
      (fsProfile d m κ (-κ * fsCenterRatio d m η * η) (fsCenterRatio d m η) x₀) :=
  (fsProfile_equil_props hd hm hκ hη hH x₀).1

/-- Center of mass of `fsProfile` equals $s(\eta) x_0$ when $H(\eta) = \kappa^{-1}$. -/
theorem centerOfMass_fsProfile_of_transitionH {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hη : η ≤ -1) (hH : transitionH d m η = κ⁻¹) (x₀ : UnitSphere d) :
    centerOfMass d (fsProfile d m κ (-κ * fsCenterRatio d m η * η) (fsCenterRatio d m η) x₀) =
      fsCenterRatio d m η • (x₀ : AmbientSpace d) :=
  (fsProfile_equil_props hd hm hκ hη hH x₀).2.1

/-- Free energy $E[\rho_\kappa] = \frac{\kappa}{2} - g_1(\eta) g_2(\eta)$ for `fsProfile`. -/
theorem freeEnergy_fsProfile_eq {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hη : η ≤ -1) (hH : transitionH d m η = κ⁻¹) (x₀ : UnitSphere d) :
    freeEnergy d m κ
        (fsProfile d m κ (-κ * fsCenterRatio d m η * η) (fsCenterRatio d m η) x₀) =
      κ / 2 - fsG1 d m η * fsG2 d m η :=
  (fsProfile_equil_props hd hm hκ hη hH x₀).2.2

/-- Energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ for full-support equilibria. -/
theorem freeEnergy_uniformDensity_sub_fsProfile {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hη : η ≤ -1) (hH : transitionH d m η = κ⁻¹) (x₀ : UnitSphere d) :
    freeEnergy d m κ (uniformDensity d) -
        freeEnergy d m κ
          (fsProfile d m κ (-κ * fsCenterRatio d m η * η) (fsCenterRatio d m η) x₀) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) +
        fsG1 d m η * fsG2 d m η := by
  rw [freeEnergy_uniformDensity, freeEnergy_fsProfile_eq hd hm hκ hη hH x₀]; ring

/-- Converse full-support moment reduction recovering $\eta \le -1$, $s = s(\eta)$, and
$H(\eta) = \kappa^{-1}$. -/
theorem fsProfile_params_of_moments {d : ℕ} (hd : 1 ≤ d) {m κ lam s : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hlam : κ * s ≤ lam) {x₀ : UnitSphere d}
    (hprob : IsProbDensity d (fsProfile d m κ lam s x₀))
    (hcm : centerOfMass d (fsProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d)) :
    let η := -lam / (κ * s)
    η ≤ -1 ∧ s = fsCenterRatio d m η ∧ transitionH d m η = κ⁻¹ := by
  intro η; have hks : 0 < κ * s := mul_pos hκ hs
  have hη : η ≤ -1 := (div_le_iff₀ hks).mpr (by linarith)
  have hlam_eq : -κ * s * η = lam := by
    dsimp [η]; rw [neg_div, show -κ * s * -(lam / (κ * s)) = (κ * s) * (lam / (κ * s)) by ring,
      mul_div_cancel₀ _ hks.ne']
  have hmom := kktProfile_zonal_moments hd hm hks η x₀; dsimp only at hmom
  rcases hmom with ⟨hm1, hcm1, -⟩
  have hcm_kern : (∫ θ in (0 : ℝ)..Real.pi,
      max (Real.cos θ - η) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) =
      fsKernel1 d m η := by
    rw [fsKernel1_def]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [max_eq_left (by linarith [Real.neg_one_le_cos θ])]
  rw [hlam_eq, kktProfile_eq_fsProfile hks.le hlam x₀, max_integral_eq_fs hη, ← fsKernel0_def]
    at hm1
  rw [hlam_eq, kktProfile_eq_fsProfile hks.le hlam x₀, hcm_kern] at hcm1
  obtain ⟨hs_eq, hT⟩ := transition_eq_inv_of_moments hm hκ hs
    (mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)) (fsKernel0_pos (d := d) hm hη)
    rfl (hm1.symm.trans (isProbDensity_iff.mp hprob).2.2)
    (smul_left_injective ℝ (ne_zero_of_mem_sphere one_ne_zero x₀) (hcm1.symm.trans hcm))
  exact ⟨hη, hs_eq.trans (fsCenterRatio_def d m η).symm, (transitionH_def d m η).trans hT⟩

private lemma csProfile_eq_kktProfile_of_Ioc {d : ℕ} {m κ s φ : ℝ} (hm : 1 < m) (hks : 0 < κ * s)
    (hφ : φ ∈ Ioc 0 Real.pi) (x₀ : UnitSphere d) :
    csProfile d m κ (-κ * s * Real.cos φ) s x₀ =
      kktProfile d m (-κ * s * Real.cos φ) ((κ * s) • (x₀ : AmbientSpace d)) := by
  rcases lt_or_eq_of_le hφ.2 with hlt | rfl
  · have hcos : Real.cos φ ∈ Ioo (-1) 1 :=
      ⟨by have := Real.strictAntiOn_cos ⟨hφ.1.le, hlt.le⟩ ⟨by positivity, le_rfl⟩ hlt
          rwa [Real.cos_pi] at this,
       by have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hlt.le⟩ hφ.1
          rwa [Real.cos_zero] at this⟩
    exact (kktProfile_eq_csProfile hm hks (by nlinarith [hcos.2]) (by nlinarith [hcos.1]) x₀).symm
  · rw [Real.cos_pi, show -κ * s * -1 = κ * s by ring, csProfile_eq_fsProfile_of_eq hks x₀]
    exact (kktProfile_eq_fsProfile hks.le le_rfl x₀).symm

private lemma csProfile_equil_props {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hφ : φ ∈ Ioc 0 Real.pi) (hF : transitionF d m φ = κ⁻¹) (x₀ : UnitSphere d) :
    let s := csCenterRatio d m φ; let lam := -κ * s * Real.cos φ
    IsProbDensity d (csProfile d m κ lam s x₀) ∧
      centerOfMass d (csProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d) ∧
      freeEnergy d m κ (csProfile d m κ lam s x₀) = κ / 2 - csG1 d m φ * csG2 d m φ := by
  intro s lam; have hs : 0 < s := (csCenterRatio_mem_Ioo hd hm hφ).1
  have hks : 0 < κ * s := mul_pos hκ hs; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hφ_Icc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le, hφ.2⟩
  set W := (d : ℝ) * Metric.unitBallVolume d
  have hW : 0 < W := mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)
  have hI₀ := csKernel0_pos hd hm hφ; have hI₁ := csKernel1_pos hd hm hφ
  have hA := scaleFactor_eq_inv hm hκ hW hI₀ (by rwa [← transitionF_def])
  rw [← csCenterRatio_def] at hA
  have hkkt := csProfile_eq_kktProfile_of_Ioc (m := m) hm hks hφ x₀
  have hmom := kktProfile_zonal_moments hd hm hks (Real.cos φ) x₀; dsimp only at hmom
  rcases hmom with ⟨hm_mass, hcm1, hmint⟩
  have hcm_kern : (∫ θ in (0 : ℝ)..Real.pi,
      max (Real.cos θ - Real.cos φ) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) =
      csKernel1 d m φ := by
    have heq : (∫ θ in (0 : ℝ)..Real.pi,
        max (Real.cos θ - Real.cos φ) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          max (Real.cos θ - Real.cos φ) 0 ^ (1 / (m - 1)) *
            (Real.sin θ ^ (d - 1) * Real.cos θ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq, max_integral_eq_cap (one_div_pos.mpr hm1) hφ_Icc (by fun_prop), csKernel1_def]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [← hkkt, max_integral_eq_cap (one_div_pos.mpr hm1) hφ_Icc (by fun_prop), ← csKernel0_def, hA]
    at hm_mass
  rw [← hkkt, hcm_kern, hA] at hcm1
  rw [← hkkt, max_integral_eq_cap (div_pos (by linarith) hm1) hφ_Icc (by fun_prop), hA] at hmint
  change _ = W * (1 / (W * _)) * _ at hm_mass
  have hprob : IsProbDensity d (csProfile d m κ lam s x₀) := by
    dsimp [lam]; rw [isProbDensity_iff, hkkt]
    refine ⟨(continuous_kktProfile hm _ _).integrable_of_hasCompactSupport (.of_compactSpace _),
      ae_of_all _ (kktProfile_nonneg hm _ _), ?_⟩
    rw [← hkkt, hm_mass]; field_simp [hW.ne', hI₀.ne']
  have hcm : centerOfMass d (csProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d) := by
    dsimp [lam]; rw [hcm1]; congr 1
    change W * (1 / (W * csKernel0 d m φ)) * csKernel1 d m φ = csCenterRatio d m φ
    rw [csCenterRatio_def]; field_simp [hW.ne', hI₀.ne']
  refine ⟨hprob, hcm, ?_⟩
  rw [freeEnergy_eq_entropy_sub_centerOfMass_sq hprob, hcm, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, norm_eq_of_mem_sphere x₀, mul_one]
  dsimp [lam]; rw [hmint, show s = csKernel1 d m φ / csKernel0 d m φ from csCenterRatio_def d m φ,
    csG1_def, csG2_def]
  exact energy_algebra_eq hm hκ hW hI₀ hI₁ (by rwa [← transitionF_def])

/-- $L^m$-integrability of `csProfile` along $\lambda = -\kappa s\cos\phi$ for
$\phi \in (0, \pi]$. -/
theorem integrable_rpow_csProfile {d : ℕ} {m κ s φ : ℝ} (hm : 1 < m) (hks : 0 < κ * s)
    (hφ : φ ∈ Ioc 0 Real.pi) (x₀ : UnitSphere d) :
    Integrable (fun x ↦ csProfile d m κ (-κ * s * Real.cos φ) s x₀ x ^ m) (sphereMeasure d) := by
  rw [csProfile_eq_kktProfile_of_Ioc hm hks hφ x₀]
  exact ((continuous_kktProfile hm _ _).rpow_const fun _ ↦ Or.inr (by linarith))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- `csProfile` is a probability density when $\phi \in (0, \pi]$, $\kappa > 0$, $m > 1$, $d \ge 1$,
and $F(\phi) = \kappa^{-1}$. -/
theorem isProbDensity_csProfile_of_transitionF {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioc 0 Real.pi) (hF : transitionF d m φ = κ⁻¹)
    (x₀ : UnitSphere d) :
    IsProbDensity d
      (csProfile d m κ (-κ * csCenterRatio d m φ * Real.cos φ) (csCenterRatio d m φ) x₀) :=
  (csProfile_equil_props hd hm hκ hφ hF x₀).1

/-- Center of mass of `csProfile` equals $s(\phi) x_0$ when $F(\phi) = \kappa^{-1}$. -/
theorem centerOfMass_csProfile_of_transitionF {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioc 0 Real.pi) (hF : transitionF d m φ = κ⁻¹)
    (x₀ : UnitSphere d) :
    centerOfMass d
        (csProfile d m κ (-κ * csCenterRatio d m φ * Real.cos φ) (csCenterRatio d m φ) x₀) =
      csCenterRatio d m φ • (x₀ : AmbientSpace d) :=
  (csProfile_equil_props hd hm hκ hφ hF x₀).2.1

/-- Free energy $E[\rho_\kappa] = \frac{\kappa}{2} - \bar{g}_1(\phi)\bar{g}_2(\phi)$ for
`csProfile`. -/
theorem freeEnergy_csProfile_eq {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hφ : φ ∈ Ioc 0 Real.pi) (hF : transitionF d m φ = κ⁻¹) (x₀ : UnitSphere d) :
    freeEnergy d m κ
        (csProfile d m κ (-κ * csCenterRatio d m φ * Real.cos φ) (csCenterRatio d m φ) x₀) =
      κ / 2 - csG1 d m φ * csG2 d m φ :=
  (csProfile_equil_props hd hm hκ hφ hF x₀).2.2

/-- Energy difference $E[\rho_{\mathrm{uni}}] - E[\rho_\kappa]$ for cap-supported equilibria. -/
theorem freeEnergy_uniformDensity_sub_csProfile {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioc 0 Real.pi) (hF : transitionF d m φ = κ⁻¹) (x₀ : UnitSphere d) :
    freeEnergy d m κ (uniformDensity d) -
        freeEnergy d m κ
          (csProfile d m κ (-κ * csCenterRatio d m φ * Real.cos φ) (csCenterRatio d m φ) x₀) =
      (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) +
        csG1 d m φ * csG2 d m φ := by
  rw [freeEnergy_uniformDensity, freeEnergy_csProfile_eq hd hm hκ hφ hF x₀]; ring

/-- Converse cap-support moment reduction recovering $\phi \in (0, \pi)$, $s = s(\phi)$,
$\lambda = -\kappa s\cos\phi$, and $F(\phi) = \kappa^{-1}$. -/
theorem csProfile_params_of_moments {d : ℕ} (hd : 1 ≤ d) {m κ lam s : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hlam1 : -(κ * s) < lam) (hlam2 : lam < κ * s)
    {x₀ : UnitSphere d} (hprob : IsProbDensity d (csProfile d m κ lam s x₀))
    (hcm : centerOfMass d (csProfile d m κ lam s x₀) = s • (x₀ : AmbientSpace d)) :
    let φ := Real.arccos (-lam / (κ * s))
    φ ∈ Ioo 0 Real.pi ∧ s = csCenterRatio d m φ ∧ lam = -κ * s * Real.cos φ ∧
      transitionF d m φ = κ⁻¹ := by
  intro φ; have hks : 0 < κ * s := mul_pos hκ hs; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hc1 : -1 < -lam / (κ * s) := (lt_div_iff₀ hks).mpr (by linarith)
  have hc2 : -lam / (κ * s) < 1 := (div_lt_iff₀ hks).mpr (by linarith)
  have hφ : φ ∈ Ioo 0 Real.pi := ⟨Real.arccos_pos.mpr hc2, Real.arccos_lt_pi.mpr hc1⟩
  have hφ_Ioc : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
  have hlam_eq : lam = -κ * s * Real.cos φ := by
    dsimp [φ]; rw [Real.cos_arccos hc1.le hc2.le, neg_div,
      show -κ * s * -(lam / (κ * s)) = (κ * s) * (lam / (κ * s)) by ring,
      mul_div_cancel₀ _ hks.ne']
  have hkkt := csProfile_eq_kktProfile_of_Ioc (m := m) hm hks hφ_Ioc x₀
  have hmom := kktProfile_zonal_moments hd hm hks (Real.cos φ) x₀; dsimp only at hmom
  rcases hmom with ⟨hm_mass, hcm1, -⟩
  have hcm_kern : (∫ θ in (0 : ℝ)..Real.pi,
      max (Real.cos θ - Real.cos φ) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) =
      csKernel1 d m φ := by
    have heq : (∫ θ in (0 : ℝ)..Real.pi,
        max (Real.cos θ - Real.cos φ) 0 ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          max (Real.cos θ - Real.cos φ) 0 ^ (1 / (m - 1)) *
            (Real.sin θ ^ (d - 1) * Real.cos θ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq, max_integral_eq_cap (one_div_pos.mpr hm1) ⟨hφ.1.le, hφ.2.le⟩ (by fun_prop),
      csKernel1_def]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [← hkkt, ← hlam_eq, max_integral_eq_cap (one_div_pos.mpr hm1) ⟨hφ.1.le, hφ.2.le⟩
    (by fun_prop), ← csKernel0_def] at hm_mass
  rw [← hkkt, ← hlam_eq, hcm_kern] at hcm1
  obtain ⟨hs_eq, hT⟩ := transition_eq_inv_of_moments hm hκ hs
    (mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)) (csKernel0_pos hd hm hφ_Ioc)
    rfl (hm_mass.symm.trans (isProbDensity_iff.mp hprob).2.2)
    (smul_left_injective ℝ (ne_zero_of_mem_sphere one_ne_zero x₀) (hcm1.symm.trans hcm))
  exact ⟨hφ, hs_eq.trans (csCenterRatio_def d m φ).symm, hlam_eq,
    (transitionF_def d m φ).trans hT⟩

/-! ### Critical center-of-mass norm $s_*$, moment inversions, and `effectiveKappa` -/

/-- Critical center-of-mass norm $s_* = s(-1)$ separating full-support and cap profiles. -/
def criticalS (d : ℕ) (m : ℝ) : ℝ := fsCenterRatio d m (-1)

/-- Definitional unfolding of `criticalS`. -/
theorem criticalS_def (d : ℕ) (m : ℝ) : criticalS d m = fsCenterRatio d m (-1) := by rfl

/-- For $m > 1$, `criticalS d m ∈ (0, 1)`. -/
theorem criticalS_mem_Ioo {d : ℕ} {m : ℝ} (hm : 1 < m) : criticalS d m ∈ Ioo 0 1 :=
  fsCenterRatio_mem_Ioo hm le_rfl

/-- At $\phi = \pi$, `csCenterRatio` equals `criticalS`. -/
theorem csCenterRatio_pi_eq_criticalS (d : ℕ) (m : ℝ) :
    csCenterRatio d m Real.pi = criticalS d m := csCenterRatio_pi d m

/-- Explicit quadratic evaluation $s_* = \frac{1}{d + 1}$ for $m = 2$ and $d \ge 1$. -/
theorem criticalS_two {d : ℕ} (hd : 1 ≤ d) : criticalS d 2 = 1 / ((d : ℝ) + 1) := by
  rw [criticalS_def, fsCenterRatio_def, fsKernel0_def, fsKernel1_def]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one, sub_neg_eq_add]
  have h0 : (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ + 1) * Real.sin θ ^ (d - 1)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
    rw [show (fun θ : ℝ ↦ (Real.cos θ + 1) * Real.sin θ ^ (d - 1)) =
      fun θ ↦ Real.cos θ * Real.sin θ ^ (d - 1) + Real.sin θ ^ (d - 1) by ext θ; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
      integral_cos_mul_sin_pow, zero_add]
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ + 1) * Real.sin θ ^ (d - 1) * Real.cos θ) =
      (1 / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
    rw [show (fun θ : ℝ ↦ (Real.cos θ + 1) * Real.sin θ ^ (d - 1) * Real.cos θ) =
      fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) + Real.cos θ * Real.sin θ ^ (d - 1) by
        ext θ; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
      integral_cos_mul_sin_pow, add_zero, integral_cos_sq_mul_sin_pow hd]
  have hsin_ne : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)) ≠ 0 := fun hz ↦ by
    have hvol := roundSphereVolume_eq_mul_integral_sin_pow hd
    rw [hz, mul_zero] at hvol; exact (TauCeti.roundSphereVolume_pos d).ne' hvol
  rw [h0, h1, mul_div_cancel_right₀ _ hsin_ne]

/-- For $m > 1$, `fsCenterRatio d m` maps $(-\infty, -1]$ bijectively onto $(0, s_*]$. -/
theorem bijOn_fsCenterRatio {d : ℕ} {m : ℝ} (hm : 1 < m) :
    BijOn (fsCenterRatio d m) (Iic (-1)) (Ioc 0 (criticalS d m)) := by
  refine ⟨fun η hη ↦ ⟨(fsCenterRatio_mem_Ioo hm hη).1,
      (strictMonoOn_fsCenterRatio (d := d) hm).monotoneOn hη (le_rfl : (-1 : ℝ) ≤ -1) hη⟩,
    (strictMonoOn_fsCenterRatio (d := d) hm).injOn, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · exact ⟨-1, le_rfl, rfl⟩
  · obtain ⟨η₀, hη₀_le, hη₀_lt⟩ := ((eventually_le_atBot (-1)).and
      (tendsto_fsCenterRatio_atBot.eventually (Iio_mem_nhds hs.1))).exists
    obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc hη₀_le
      ((continuousOn_fsCenterRatio hm).mono Icc_subset_Iic_self) ⟨hη₀_lt.le, hlt.le⟩
    exact ⟨η, hη_mem.2, hη_eq⟩

/-- For $d \ge 1$ and $m > 1$, `csCenterRatio d m` maps $(0, \pi]$ bijectively onto $[s_*, 1)$. -/
theorem bijOn_csCenterRatio {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    BijOn (csCenterRatio d m) (Ioc 0 Real.pi) (Ico (criticalS d m) 1) := by
  have hpi : Real.pi ∈ Ioc 0 Real.pi := ⟨Real.pi_pos, le_rfl⟩
  refine ⟨fun φ hφ ↦ ⟨by rw [← csCenterRatio_pi_eq_criticalS]
                         exact (strictAntiOn_csCenterRatio hd hm).antitoneOn hφ hpi hφ.2,
    (csCenterRatio_mem_Ioo hd hm hφ).2⟩,
    (strictAntiOn_csCenterRatio hd hm).injOn, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · exact ⟨Real.pi, hpi, csCenterRatio_pi_eq_criticalS d m⟩
  · obtain ⟨φ₀, hφ₀_mem, hφ₀_gt⟩ :=
      ((show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 Real.pi from Ioo_mem_nhdsGT Real.pi_pos).and
        ((tendsto_csCenterRatio_nhdsGT_zero hd hm).eventually (Ioi_mem_nhds hs.2))).exists
    have hmem : s ∈ Icc (csCenterRatio d m Real.pi) (csCenterRatio d m φ₀) := by
      rw [csCenterRatio_pi_eq_criticalS]; exact ⟨hgt.le, hφ₀_gt.le⟩
    obtain ⟨φ, hφ_Icc, hφ_eq⟩ := intermediate_value_Icc' hφ₀_mem.2.le
      ((continuousOn_csCenterRatio hd hm).mono fun _ hx ↦ ⟨hφ₀_mem.1.trans_le hx.1, hx.2⟩) hmem
    exact ⟨φ, ⟨hφ₀_mem.1.trans_le hφ_Icc.1, hφ_Icc.2⟩, hφ_eq⟩

/-- Inverse parameter $\eta(s) \le -1$ solving $s(\eta) = s$ for $s \in (0, s_*]$. -/
def fsEtaOfS (d : ℕ) (m s : ℝ) : ℝ := Function.invFunOn (fsCenterRatio d m) (Iic (-1)) s

/-- Definitional unfolding of `fsEtaOfS`. -/
theorem fsEtaOfS_def (d : ℕ) (m s : ℝ) :
    fsEtaOfS d m s = Function.invFunOn (fsCenterRatio d m) (Iic (-1)) s := by rfl

/-- For $m > 1$ and $s \in (0, s_*]$, `fsEtaOfS d m s ≤ -1`. -/
theorem fsEtaOfS_le_neg_one {d : ℕ} {m s : ℝ} (hm : 1 < m) (hs : s ∈ Ioc 0 (criticalS d m)) :
    fsEtaOfS d m s ≤ -1 := Function.invFunOn_mem ((bijOn_fsCenterRatio hm).surjOn hs)

/-- Right-inverse identity `fsCenterRatio d m (fsEtaOfS d m s) = s` on $(0, s_*]$. -/
@[simp]
theorem fsCenterRatio_fsEtaOfS {d : ℕ} {m s : ℝ} (hm : 1 < m) (hs : s ∈ Ioc 0 (criticalS d m)) :
    fsCenterRatio d m (fsEtaOfS d m s) = s :=
  Function.invFunOn_eq ((bijOn_fsCenterRatio hm).surjOn hs)

/-- Left-inverse identity `fsEtaOfS d m (fsCenterRatio d m η) = η` on $(-\infty, -1]$. -/
@[simp]
theorem fsEtaOfS_fsCenterRatio {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    fsEtaOfS d m (fsCenterRatio d m η) = η := (bijOn_fsCenterRatio hm).invOn_invFunOn.1 hη

/-- Uniqueness characterization of `fsEtaOfS` on $(-\infty, -1]$. -/
theorem eq_fsEtaOfS_of_fsCenterRatio_eq {d : ℕ} {m η s : ℝ} (hm : 1 < m) (hη : η ≤ -1)
    (hs : fsCenterRatio d m η = s) : η = fsEtaOfS d m s := by
  rw [← hs, fsEtaOfS_fsCenterRatio hm hη]

/-- At the critical moment $s_*$, `fsEtaOfS` evaluates to $-1$. -/
@[simp]
theorem fsEtaOfS_criticalS {d : ℕ} {m : ℝ} (hm : 1 < m) : fsEtaOfS d m (criticalS d m) = -1 :=
  fsEtaOfS_fsCenterRatio hm le_rfl

/-- `fsEtaOfS d m` is strictly increasing on $(0, s_*]$ for $m > 1$. -/
theorem strictMonoOn_fsEtaOfS {d : ℕ} {m : ℝ} (hm : 1 < m) :
    StrictMonoOn (fsEtaOfS d m) (Ioc 0 (criticalS d m)) := by
  intro s₁ hs₁ s₂ hs₂ hlt; by_contra hnot
  have hmono := (strictMonoOn_fsCenterRatio (d := d) hm).monotoneOn
    (fsEtaOfS_le_neg_one hm hs₂) (fsEtaOfS_le_neg_one hm hs₁) (le_of_not_gt hnot)
  rw [fsCenterRatio_fsEtaOfS hm hs₁, fsCenterRatio_fsEtaOfS hm hs₂] at hmono
  exact not_lt_of_ge hmono hlt

/-- Continuity of `fsEtaOfS d m` on $(0, s_*]$ for $m > 1$. -/
theorem continuousOn_fsEtaOfS {d : ℕ} {m : ℝ} (hm : 1 < m) :
    ContinuousOn (fsEtaOfS d m) (Ioc 0 (criticalS d m)) := by
  intro s₀ hs₀; rw [ContinuousWithinAt, tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha_le : a ≤ -1 := ha.le.trans (fsEtaOfS_le_neg_one hm hs₀)
    have hsa_lt : fsCenterRatio d m a < s₀ := by
      simpa only [fsCenterRatio_fsEtaOfS hm hs₀] using
        strictMonoOn_fsCenterRatio (d := d) hm ha_le (fsEtaOfS_le_neg_one hm hs₀) ha
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsa_lt), self_mem_nhdsWithin] with s hs₁ hs₂
    simpa only [fsEtaOfS_fsCenterRatio hm ha_le] using
      strictMonoOn_fsEtaOfS hm ((bijOn_fsCenterRatio (d := d) hm).mapsTo ha_le) hs₂ hs₁
  · rcases lt_or_ge (-1) b with hb1 | hb1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (fsEtaOfS_le_neg_one hm hs).trans_lt hb1
    · have hsb_gt : s₀ < fsCenterRatio d m b := by
        simpa only [fsCenterRatio_fsEtaOfS hm hs₀] using
          strictMonoOn_fsCenterRatio (d := d) hm (fsEtaOfS_le_neg_one hm hs₀) hb1 hb
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsb_gt), self_mem_nhdsWithin] with s hs₁ hs₂
      simpa only [fsEtaOfS_fsCenterRatio hm hb1] using
        strictMonoOn_fsEtaOfS hm hs₂ ((bijOn_fsCenterRatio (d := d) hm).mapsTo hb1) hs₁

/-- As $s \to 0^+$, `fsEtaOfS d m s` diverges to $-\infty$ for $m > 1$. -/
theorem tendsto_fsEtaOfS_nhdsGT_zero {d : ℕ} {m : ℝ} (hm : 1 < m) :
    Tendsto (fsEtaOfS d m) (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]; intro B; let ηB := min B (-1) - 1
  have hηB : ηB ≤ -1 := by dsimp [ηB]; linarith [min_le_right B (-1)]
  have hsB := (bijOn_fsCenterRatio (d := d) hm).mapsTo hηB
  filter_upwards [Ioo_mem_nhdsGT hsB.1] with s hs
  have hlt := strictMonoOn_fsEtaOfS hm ⟨hs.1, hs.2.le.trans hsB.2⟩ hsB hs.2
  rw [fsEtaOfS_fsCenterRatio hm hηB] at hlt; dsimp [ηB] at hlt; linarith [min_le_left B (-1)]

/-- Inverse cap radius $\phi(s) \in (0, \pi]$ solving $s(\phi) = s$ for $s \in [s_*, 1)$. -/
def csPhiOfS (d : ℕ) (m s : ℝ) : ℝ := Function.invFunOn (csCenterRatio d m) (Ioc 0 Real.pi) s

/-- Definitional unfolding of `csPhiOfS`. -/
theorem csPhiOfS_def (d : ℕ) (m s : ℝ) :
    csPhiOfS d m s = Function.invFunOn (csCenterRatio d m) (Ioc 0 Real.pi) s := by rfl

/-- For $d \ge 1$, $m > 1$, and $s \in [s_*, 1)$, `csPhiOfS d m s ∈ (0, \pi]`. -/
theorem csPhiOfS_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (criticalS d m) 1) : csPhiOfS d m s ∈ Ioc 0 Real.pi :=
  Function.invFunOn_mem ((bijOn_csCenterRatio hd hm).surjOn hs)

/-- Right-inverse identity `csCenterRatio d m (csPhiOfS d m s) = s` on $[s_*, 1)$. -/
@[simp]
theorem csCenterRatio_csPhiOfS {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (criticalS d m) 1) : csCenterRatio d m (csPhiOfS d m s) = s :=
  Function.invFunOn_eq ((bijOn_csCenterRatio hd hm).surjOn hs)

/-- Left-inverse identity `csPhiOfS d m (csCenterRatio d m φ) = φ` on $(0, \pi]$. -/
@[simp]
theorem csPhiOfS_csCenterRatio {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioc 0 Real.pi) : csPhiOfS d m (csCenterRatio d m φ) = φ :=
  (bijOn_csCenterRatio hd hm).invOn_invFunOn.1 hφ

/-- Uniqueness characterization of `csPhiOfS` on $(0, \pi]$. -/
theorem eq_csPhiOfS_of_csCenterRatio_eq {d : ℕ} (hd : 1 ≤ d) {m φ s : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioc 0 Real.pi) (hs : csCenterRatio d m φ = s) : φ = csPhiOfS d m s := by
  rw [← hs, csPhiOfS_csCenterRatio hd hm hφ]

/-- At the critical moment $s_*$, `csPhiOfS` evaluates to $\pi$. -/
@[simp]
theorem csPhiOfS_criticalS {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    csPhiOfS d m (criticalS d m) = Real.pi := by
  rw [← csCenterRatio_pi_eq_criticalS]; exact csPhiOfS_csCenterRatio hd hm ⟨Real.pi_pos, le_rfl⟩

/-- `csPhiOfS d m` is strictly decreasing on $[s_*, 1)$ for $d \ge 1$ and $m > 1$. -/
theorem strictAntiOn_csPhiOfS {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    StrictAntiOn (csPhiOfS d m) (Ico (criticalS d m) 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt; by_contra hnot
  have hanti := (strictAntiOn_csCenterRatio hd hm).antitoneOn
    (csPhiOfS_mem_Ioc hd hm hs₁) (csPhiOfS_mem_Ioc hd hm hs₂) (le_of_not_gt hnot)
  rw [csCenterRatio_csPhiOfS hd hm hs₁, csCenterRatio_csPhiOfS hd hm hs₂] at hanti
  exact not_lt_of_ge hanti hlt

/-- For $s \in (s_*, 1)$, `csPhiOfS d m s` lies strictly inside $(0, \pi)$. -/
theorem csPhiOfS_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ioo (criticalS d m) 1) : csPhiOfS d m s ∈ Ioo 0 Real.pi :=
  ⟨(csPhiOfS_mem_Ioc hd hm ⟨hs.1.le, hs.2⟩).1, by
    simpa only [csPhiOfS_criticalS hd hm] using
      strictAntiOn_csPhiOfS hd hm ⟨le_rfl, (criticalS_mem_Ioo hm).2⟩ ⟨hs.1.le, hs.2⟩ hs.1⟩

/-- Continuity of `csPhiOfS d m` on $[s_*, 1)$ for $d \ge 1$ and $m > 1$. -/
theorem continuousOn_csPhiOfS {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (csPhiOfS d m) (Ico (criticalS d m) 1) := by
  intro s₀ hs₀; have hφ₀ := csPhiOfS_mem_Ioc hd hm hs₀
  rw [ContinuousWithinAt, tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ha0.trans_lt (csPhiOfS_mem_Ioc hd hm hs).1
    · have ha_mem : a ∈ Ioc 0 Real.pi := ⟨ha0, ha.le.trans hφ₀.2⟩
      have hsa_gt : s₀ < csCenterRatio d m a := by
        simpa only [csCenterRatio_csPhiOfS hd hm hs₀] using
          strictAntiOn_csCenterRatio hd hm ha_mem hφ₀ ha
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsa_gt), self_mem_nhdsWithin] with s hs₁ hs₂
      simpa only [csPhiOfS_csCenterRatio hd hm ha_mem] using
        strictAntiOn_csPhiOfS hd hm hs₂ ((bijOn_csCenterRatio hd hm).mapsTo ha_mem) hs₁
  · rcases lt_or_ge Real.pi b with hbπ | hbπ
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (csPhiOfS_mem_Ioc hd hm hs).2.trans_lt hbπ
    · have hb_mem : b ∈ Ioc 0 Real.pi := ⟨hφ₀.1.trans hb, hbπ⟩
      have hsb_lt : csCenterRatio d m b < s₀ := by
        simpa only [csCenterRatio_csPhiOfS hd hm hs₀] using
          strictAntiOn_csCenterRatio hd hm hφ₀ hb_mem hb
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsb_lt), self_mem_nhdsWithin] with s hs₁ hs₂
      simpa only [csPhiOfS_csCenterRatio hd hm hb_mem] using
        strictAntiOn_csPhiOfS hd hm ((bijOn_csCenterRatio hd hm).mapsTo hb_mem) hs₂ hs₁

/-- As $s \to 1^-$, the canonical cap radius `csPhiOfS d m s` converges to $0$. -/
theorem tendsto_csPhiOfS_nhdsLT_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (csPhiOfS d m) (𝓝[<] 1) (𝓝 0) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (criticalS_mem_Ioo hm).2] with s hs
    exact ha.trans (csPhiOfS_mem_Ioc hd hm ⟨hs.1.le, hs.2⟩).1
  · let φb := min (b / 2) (Real.pi / 2)
    have hφb : φb ∈ Ioc 0 Real.pi := ⟨lt_min (half_pos hb) (half_pos Real.pi_pos),
      (min_le_right _ _).trans (by linarith [Real.pi_pos])⟩
    have hsb := (bijOn_csCenterRatio hd hm).mapsTo hφb
    filter_upwards [Ioo_mem_nhdsLT hsb.2] with s hs
    have hlt := strictAntiOn_csPhiOfS hd hm hsb ⟨hsb.1.trans hs.1.le, hs.2⟩ hs.1
    rw [csPhiOfS_csCenterRatio hd hm hφb] at hlt
    exact hlt.trans_le ((min_le_left _ _).trans (by linarith))

/-- Effective interaction strength $\kappa_{\mathrm{eff}}(s)$ on $s \in [0, 1)$. -/
def effectiveKappa (d : ℕ) (m s : ℝ) : ℝ :=
  if s ≤ 0 then kappa1 d m
  else if s ≤ criticalS d m then (transitionH d m (fsEtaOfS d m s))⁻¹
  else (transitionF d m (csPhiOfS d m s))⁻¹

/-- Definitional unfolding of `effectiveKappa`. -/
theorem effectiveKappa_def (d : ℕ) (m s : ℝ) :
    effectiveKappa d m s =
      if s ≤ 0 then kappa1 d m
      else if s ≤ criticalS d m then (transitionH d m (fsEtaOfS d m s))⁻¹
      else (transitionF d m (csPhiOfS d m s))⁻¹ := by rfl

/-- At $s = 0$, `effectiveKappa` equals `kappa1 d m`. -/
@[simp]
theorem effectiveKappa_zero (d : ℕ) (m : ℝ) : effectiveKappa d m 0 = kappa1 d m :=
  ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h

/-- On $(0, s_*]$, `effectiveKappa` equals $H(\eta(s))^{-1}$. -/
theorem effectiveKappa_of_mem_Ioc {d : ℕ} {m s : ℝ} (hs : s ∈ Ioc 0 (criticalS d m)) :
    effectiveKappa d m s = (transitionH d m (fsEtaOfS d m s))⁻¹ := by
  rw [effectiveKappa_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs.1),
    ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]

/-- At the critical moment $s_*$, `effectiveKappa` equals `kappa2 d m`. -/
@[simp]
theorem effectiveKappa_criticalS {d : ℕ} {m : ℝ} (hm : 1 < m) :
    effectiveKappa d m (criticalS d m) = kappa2 d m := by
  rw [effectiveKappa_of_mem_Ioc ⟨(criticalS_mem_Ioo hm).1, le_rfl⟩, fsEtaOfS_criticalS hm,
    kappa2_def]

/-- On $[s_*, 1)$, `effectiveKappa` agrees with $F(\phi(s))^{-1}$. -/
theorem effectiveKappa_of_mem_Ico {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (criticalS d m) 1) :
    effectiveKappa d m s = (transitionF d m (csPhiOfS d m s))⁻¹ := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [effectiveKappa_criticalS hm, csPhiOfS_criticalS hd hm, transitionF_pi, kappa2_def]
  · rw [effectiveKappa_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ((criticalS_mem_Ioo hm).1.trans hgt)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]

/-- Strict positivity of `effectiveKappa d m s` for $d \ge 1$, $m > 1$, and $s < 1$. -/
theorem effectiveKappa_pos {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m) (hs : s < 1) :
    0 < effectiveKappa d m s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [effectiveKappa_def, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
    exact kappa1_pos (by linarith)
  · rcases le_or_gt s (criticalS d m) with hsc | hsc
    · rw [effectiveKappa_of_mem_Ioc ⟨hs0, hsc⟩]
      exact inv_pos.mpr (transitionH_pos hd hm (fsEtaOfS_le_neg_one hm ⟨hs0, hsc⟩))
    · rw [effectiveKappa_of_mem_Ico hd hm ⟨hsc.le, hs⟩]
      exact inv_pos.mpr (transitionF_pos hd hm (csPhiOfS_mem_Ioc hd hm ⟨hsc.le, hs⟩))

/-- Continuity of `effectiveKappa d m` on $(-\infty, 1)$ for $d \ge 1$ and $m > 1$. -/
theorem continuousOn_effectiveKappa_Iio {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (effectiveKappa d m) (Iio 1) := by
  have hsc := criticalS_mem_Ioo (d := d) hm
  have hc_fs : ContinuousOn (effectiveKappa d m) (Ioc 0 (criticalS d m)) :=
    (((continuousOn_transitionH hm).comp (continuousOn_fsEtaOfS hm)
      fun _ hs ↦ fsEtaOfS_le_neg_one hm hs).inv₀
      fun _ hs ↦ (transitionH_pos hd hm (fsEtaOfS_le_neg_one hm hs)).ne').congr
      fun _ hs ↦ effectiveKappa_of_mem_Ioc hs
  have hc_cs : ContinuousOn (effectiveKappa d m) (Ico (criticalS d m) 1) :=
    (((continuousOn_transitionF hd hm).comp (continuousOn_csPhiOfS hd hm)
      fun _ hs ↦ csPhiOfS_mem_Ioc hd hm hs).inv₀
      fun _ hs ↦ (transitionF_pos hd hm (csPhiOfS_mem_Ioc hd hm hs)).ne').congr
      fun _ hs ↦ effectiveKappa_of_mem_Ico hd hm hs
  refine isOpen_Iio.continuousOn_iff.mpr fun s hs1 ↦ ?_
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · exact (continuousOn_const.congr fun x (hx : x ∈ Iio 0) ↦ by
      rw [effectiveKappa_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]).continuousAt
      (Iio_mem_nhds hs0)
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨continuousWithinAt_const.congr (fun x (hx : x ∈ Iio 0) ↦ by
      rw [effectiveKappa_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h])
      (effectiveKappa_zero d m), ?_⟩
    rw [ContinuousWithinAt, effectiveKappa_zero]
    refine ((inv_lim_transitionH_eq_kappa1 hd hm).comp
      (tendsto_fsEtaOfS_nhdsGT_zero (d := d) hm)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hsc.1] with x hx
    exact (effectiveKappa_of_mem_Ioc ⟨hx.1, hx.2.le⟩).symm
  · rcases lt_trichotomy s (criticalS d m) with hlt | rfl | hgt
    · exact (hc_fs.mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hs0 hlt)
    · rw [continuousAt_iff_continuous_left'_right']
      refine ⟨?_, ?_⟩
      · have h1 := (hc_fs (criticalS d m) ⟨hsc.1, le_rfl⟩).mono Ioo_subset_Ioc_self
        rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hsc.1] at h1
      · have h2 := (hc_cs (criticalS d m) ⟨le_rfl, hsc.2⟩).mono Ioo_subset_Ico_self
        rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hsc.2] at h2
    · exact (hc_cs.mono Ioo_subset_Ico_self).continuousAt (Ioo_mem_nhds hgt hs1)

/-- Continuity of `effectiveKappa d m` on $[0, 1)$ for $d \ge 1$ and $m > 1$. -/
theorem continuousOn_effectiveKappa {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (effectiveKappa d m) (Ico 0 1) :=
  (continuousOn_effectiveKappa_Iio hd hm).mono Ico_subset_Iio_self

/-- As $s \to 1^-$, `effectiveKappa d m s` diverges to $+\infty$ for $d \ge 1$ and $m > 1$. -/
theorem tendsto_effectiveKappa_nhdsLT_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (effectiveKappa d m) (𝓝[<] 1) atTop := by
  have hφ0 : Tendsto (csPhiOfS d m) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_csPhiOfS_nhdsLT_one hd hm) <| by
        filter_upwards [Ioo_mem_nhdsLT (criticalS_mem_Ioo hm).2] with s hs
        exact (csPhiOfS_mem_Ioc hd hm ⟨hs.1.le, hs.2⟩).1
  have hF0 : Tendsto (transitionF d m) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_transitionF_nhdsGT_zero hd hm) <| by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ
        exact transitionF_pos hd hm ⟨hφ.1, hφ.2.le⟩
  refine (tendsto_inv_nhdsGT_zero.comp (hF0.comp hφ0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (criticalS_mem_Ioo hm).2] with s hs
  exact (effectiveKappa_of_mem_Ico hd hm ⟨hs.1.le, hs.2⟩).symm

/-- For $m = 2$, $d \ge 1$, and $s \le s_*$, `effectiveKappa d 2 s = kappa1 d 2`. -/
theorem effectiveKappa_two_of_le_criticalS {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ≤ criticalS d 2) : effectiveKappa d 2 s = kappa1 d 2 := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [effectiveKappa_def, ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
  · rw [effectiveKappa_of_mem_Ioc ⟨hs0, hs⟩, transitionH_eq_inv_kappa1_of_two hd, inv_inv]

/-! ### Canonical Euler-Lagrange constant and canonical fixed-moment density family -/

/-- Canonical Euler-Lagrange multiplier $\lambda(s)$ on $s \in [0, 1)$. -/
def canonicalLambda (d : ℕ) (m s : ℝ) : ℝ :=
  if s ≤ 0 then lambdaUni d m
  else if s ≤ criticalS d m then -effectiveKappa d m s * s * fsEtaOfS d m s
  else -effectiveKappa d m s * s * Real.cos (csPhiOfS d m s)

/-- Definitional unfolding of `canonicalLambda`. -/
theorem canonicalLambda_def (d : ℕ) (m s : ℝ) :
    canonicalLambda d m s =
      if s ≤ 0 then lambdaUni d m
      else if s ≤ criticalS d m then -effectiveKappa d m s * s * fsEtaOfS d m s
      else -effectiveKappa d m s * s * Real.cos (csPhiOfS d m s) := by rfl

/-- Canonical radially symmetric equilibrium profile $\rho_*(x; s, x_0)$ on $\mathbb{S}^d$. -/
def canonicalProfile (d : ℕ) (m s : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  kktProfile d m (canonicalLambda d m s) ((effectiveKappa d m s * s) • (x₀ : AmbientSpace d))

/-- Definitional unfolding of `canonicalProfile`. -/
theorem canonicalProfile_def (d : ℕ) (m s : ℝ) (x₀ : UnitSphere d) :
    canonicalProfile d m s x₀ = kktProfile d m (canonicalLambda d m s)
      ((effectiveKappa d m s * s) • (x₀ : AmbientSpace d)) := by rfl

/-- Pointwise evaluation of `canonicalProfile`. -/
@[simp]
theorem canonicalProfile_apply (d : ℕ) (m s : ℝ) (x₀ x : UnitSphere d) :
    canonicalProfile d m s x₀ x = kktProfile d m (canonicalLambda d m s)
      ((effectiveKappa d m s * s) • (x₀ : AmbientSpace d)) x := by rfl

/-- At $s = 0$, `canonicalProfile` coincides with `uniformDensity d`. -/
@[simp]
theorem canonicalProfile_zero {d : ℕ} {m : ℝ} (hm : 1 < m) (x₀ : UnitSphere d) :
    canonicalProfile d m 0 x₀ = uniformDensity d := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  have hV := TauCeti.roundSphereVolume_pos d
  ext x; rw [canonicalProfile_apply, canonicalLambda_def,
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_zero, zero_smul, kktProfile_apply,
    inner_zero_left, add_zero, lambdaUni_def, uniformDensity_apply]
  have hlu : 0 ≤ (m / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) := by positivity
  rw [max_eq_left hlu, ← Real.mul_rpow (div_nonneg hm1.le hm0.le) hlu,
    show ((m - 1) / m) * ((m / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1))) =
      1 / TauCeti.roundSphereVolume d ^ (m - 1) by field_simp [hm1.ne', hm0.ne'],
    one_div (TauCeti.roundSphereVolume d ^ _), ← Real.inv_rpow hV.le,
    ← Real.rpow_mul (inv_nonneg.mpr hV.le), mul_one_div_cancel hm1.ne', Real.rpow_one, one_div]

/-- On $(0, s_*]$, `canonicalProfile` reduces to `fsProfile`. -/
theorem canonicalProfile_eq_fsProfile {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ioc 0 (criticalS d m)) (x₀ : UnitSphere d) :
    canonicalProfile d m s x₀ =
      fsProfile d m (effectiveKappa d m s) (canonicalLambda d m s) s x₀ := by
  have hks : 0 < effectiveKappa d m s * s :=
    mul_pos (effectiveKappa_pos hd hm (hs.2.trans_lt (criticalS_mem_Ioo hm).2)) hs.1
  have hlam : effectiveKappa d m s * s ≤ canonicalLambda d m s := by
    rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs.1),
      ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
    nlinarith [fsEtaOfS_le_neg_one hm hs]
  exact kktProfile_eq_fsProfile hks.le hlam x₀

/-- On $[s_*, 1)$, `canonicalProfile` reduces to `csProfile`. -/
theorem canonicalProfile_eq_csProfile {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (criticalS d m) 1) (x₀ : UnitSphere d) :
    canonicalProfile d m s x₀ =
      csProfile d m (effectiveKappa d m s) (canonicalLambda d m s) s x₀ := by
  have hsc := criticalS_mem_Ioo (d := d) hm; have hs0 : 0 < s := hsc.1.trans_le hs.1
  have hks : 0 < effectiveKappa d m s * s := mul_pos (effectiveKappa_pos hd hm hs.2) hs0
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · have hlam_eq : canonicalLambda d m (criticalS d m) =
        effectiveKappa d m (criticalS d m) * criticalS d m := by
      rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsc.1),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, fsEtaOfS_criticalS hm]; ring
    rw [canonicalProfile_def, hlam_eq, kktProfile_eq_fsProfile hks.le le_rfl x₀,
      csProfile_eq_fsProfile_of_eq hks x₀]
  · have hφ := csPhiOfS_mem_Ioo hd hm ⟨hgt, hs.2⟩
    have hcos : Real.cos (csPhiOfS d m s) ∈ Ioo (-1) 1 :=
      ⟨by have := Real.strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨by positivity, le_rfl⟩ hφ.2
          rwa [Real.cos_pi] at this,
       by have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1
          rwa [Real.cos_zero] at this⟩
    rw [canonicalProfile_def, canonicalLambda_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs0),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]
    exact kktProfile_eq_csProfile hm hks (by nlinarith [hcos.2]) (by nlinarith [hcos.1]) x₀

/-- Continuity of `canonicalProfile d m s x₀` on $\mathbb{S}^d$ for $m > 1$. -/
theorem continuous_canonicalProfile {d : ℕ} {m : ℝ} (hm : 1 < m) (s : ℝ) (x₀ : UnitSphere d) :
    Continuous (canonicalProfile d m s x₀) := continuous_kktProfile hm _ _

/-- $L^m$-integrability of `canonicalProfile d m s x₀` on $\mathbb{S}^d$ for $m > 1$. -/
theorem integrable_rpow_canonicalProfile {d : ℕ} {m : ℝ} (hm : 1 < m) (s : ℝ)
    (x₀ : UnitSphere d) :
    Integrable (fun x ↦ canonicalProfile d m s x₀ x ^ m) (sphereMeasure d) :=
  ((continuous_canonicalProfile hm s x₀).rpow_const fun _ ↦ Or.inr (by linarith))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma canonicalProfile_prob_and_cm {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico 0 1) (x₀ : UnitSphere d) :
    IsProbDensity d (canonicalProfile d m s x₀) ∧
      centerOfMass d (canonicalProfile d m s x₀) = s • (x₀ : AmbientSpace d) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [canonicalProfile_zero hm x₀, centerOfMass_uniformDensity, zero_smul]
    exact ⟨isProbDensity_uniformDensity d, rfl⟩
  · rcases le_or_gt s (criticalS d m) with hsc | hsc
    · have hmem : s ∈ Ioc 0 (criticalS d m) := ⟨hs0, hsc⟩
      have hκ := effectiveKappa_pos hd hm hs.2
      have hH : transitionH d m (fsEtaOfS d m s) = (effectiveKappa d m s)⁻¹ := by
        rw [effectiveKappa_of_mem_Ioc hmem, inv_inv]
      have hp := isProbDensity_fsProfile_of_transitionH hd hm hκ (fsEtaOfS_le_neg_one hm hmem) hH x₀
      have hc := centerOfMass_fsProfile_of_transitionH hd hm hκ (fsEtaOfS_le_neg_one hm hmem) hH x₀
      rw [fsCenterRatio_fsEtaOfS hm hmem] at hp hc
      rw [canonicalProfile_eq_fsProfile hd hm hmem x₀, canonicalLambda_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs0),
        ite_eq_left_iff.mpr fun h ↦ absurd hsc h]
      exact ⟨hp, hc⟩
    · have hmem : s ∈ Ico (criticalS d m) 1 := ⟨hsc.le, hs.2⟩
      have hκ := effectiveKappa_pos hd hm hs.2
      have hF : transitionF d m (csPhiOfS d m s) = (effectiveKappa d m s)⁻¹ := by
        rw [effectiveKappa_of_mem_Ico hd hm hmem, inv_inv]
      have hp := isProbDensity_csProfile_of_transitionF hd hm hκ
        (csPhiOfS_mem_Ioc hd hm hmem) hF x₀
      have hc := centerOfMass_csProfile_of_transitionF hd hm hκ
        (csPhiOfS_mem_Ioc hd hm hmem) hF x₀
      rw [csCenterRatio_csPhiOfS hd hm hmem] at hp hc
      rw [canonicalProfile_eq_csProfile hd hm hmem x₀, canonicalLambda_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs0),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsc)]
      exact ⟨hp, hc⟩

/-- For $d \ge 1$, $m > 1$, and $s \in [0, 1)$, `canonicalProfile d m s x₀` is a probability
density on $\mathbb{S}^d$. -/
theorem isProbDensity_canonicalProfile {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico 0 1) (x₀ : UnitSphere d) : IsProbDensity d (canonicalProfile d m s x₀) :=
  (canonicalProfile_prob_and_cm hd hm hs x₀).1

/-- For $d \ge 1$, $m > 1$, and $s \in [0, 1)$, `centerOfMass` of `canonicalProfile` is $s x_0$. -/
theorem centerOfMass_canonicalProfile {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico 0 1) (x₀ : UnitSphere d) :
    centerOfMass d (canonicalProfile d m s x₀) = s • (x₀ : AmbientSpace d) :=
  (canonicalProfile_prob_and_cm hd hm hs x₀).2

/-- For $m = 2$, $d \ge 1$, and $s \in [0, s_*]$, `canonicalProfile` equals `quadFsProfile`. -/
theorem canonicalProfile_two_eq_quadFsProfile {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ∈ Icc 0 (criticalS d 2)) (x₀ : UnitSphere d) :
    canonicalProfile d 2 s x₀ = quadFsProfile d s x₀ := by
  have hm2 : (1 : ℝ) < 2 := one_lt_two
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · ext x; rw [canonicalProfile_zero hm2 x₀, uniformDensity_apply, quadFsProfile_apply]; ring
  · have hmem : s ∈ Ioc 0 (criticalS d 2) := ⟨hs0, hs.2⟩
    have hη := fsEtaOfS_le_neg_one hm2 hmem
    have hrat : fsCenterRatio d 2 (fsEtaOfS d 2 s) = s := fsCenterRatio_fsEtaOfS hm2 hmem
    have h0 : fsKernel0 d 2 (fsEtaOfS d 2 s) =
        (-fsEtaOfS d 2 s) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
      rw [fsKernel0_def]; simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one]
      rw [show (fun θ : ℝ ↦ (Real.cos θ - fsEtaOfS d 2 s) * Real.sin θ ^ (d - 1)) =
        fun θ ↦ Real.cos θ * Real.sin θ ^ (d - 1) - fsEtaOfS d 2 s * Real.sin θ ^ (d - 1) by
          ext θ; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
          (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
        integral_cos_mul_sin_pow, intervalIntegral.integral_const_mul]; ring
    have h1 : fsKernel1 d 2 (fsEtaOfS d 2 s) =
        (1 / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
      rw [fsKernel1_def]; simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one]
      rw [show (fun θ : ℝ ↦ (Real.cos θ - fsEtaOfS d 2 s) * Real.sin θ ^ (d - 1) * Real.cos θ) =
        fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) -
          fsEtaOfS d 2 s * (Real.cos θ * Real.sin θ ^ (d - 1)) by ext θ; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
          (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
        integral_cos_sq_mul_sin_pow hd, intervalIntegral.integral_const_mul,
        integral_cos_mul_sin_pow, mul_zero, sub_zero]
    have hsin_ne : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)) ≠ 0 := fun hz ↦ by
      have hv := roundSphereVolume_eq_mul_integral_sin_pow hd
      rw [hz, mul_zero] at hv; exact (TauCeti.roundSphereVolume_pos d).ne' hv
    rw [fsCenterRatio_def, h0, h1, mul_div_mul_right _ _ hsin_ne] at hrat
    have hs_eta : s * (-fsEtaOfS d 2 s) = 1 / ((d : ℝ) + 1) :=
      ((div_eq_iff (by linarith : -fsEtaOfS d 2 s ≠ 0)).mp hrat).symm
    have hlam : canonicalLambda d 2 s = 2 / TauCeti.roundSphereVolume d := by
      rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs0),
        ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h, effectiveKappa_two_of_le_criticalS hd hs.2,
        show -kappa1 d 2 * s * fsEtaOfS d 2 s = kappa1 d 2 * (s * (-fsEtaOfS d 2 s)) by ring,
        hs_eta, kappa1_def]
      simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      field_simp [(by positivity : (d : ℝ) + 1 ≠ 0), (TauCeti.roundSphereVolume_pos d).ne']
    ext x; rw [canonicalProfile_eq_fsProfile hd hm2 hmem x₀, fsProfile_apply, quadFsProfile_apply,
      hlam, effectiveKappa_two_of_le_criticalS hd hs.2]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one]

end Papers.arxiv_2509_23227
