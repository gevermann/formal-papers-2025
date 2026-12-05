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
public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Hyperspherical Zonal Integration, Half-Angle Beta Integrals, and Critical Points

This module formalizes Section 2.2, Remark 2.1, and Appendix E of `arXiv:2512.18358v1`:
sphere-area bridges, hyperspherical zonal integration and radial barycenters, half-angle Beta/Gamma
integrals (`eqn:Gamma-prop`), absolutely continuous Euler–Lagrange equilibria (`eqn:equil`,
`eqn:ml1:cond`, `eqn:equil-fs`, `eqn:system-fs-ml1`), and singular-part Euler–Lagrange equilibria
(`rmk:rho-integr`, `eqn:s-simple`, `eqn:EL-alpha`, `eqn:EL-rho`, `eqn:EL-int`, `eqn:lambda-kappa`,
`eqn:mlambda`, `eqn:find-alpha`).

## Main declarations

* `Papers.arxiv_2512_18358.unitSphereArea_eq_roundSphereVolume_pred`,
  `Papers.arxiv_2512_18358.integral_comp_inner_toSphere`,
  `Papers.arxiv_2512_18358.densityBarycenter_of_radial`: hyperspherical zonal integration and
  radial center-of-mass formulas on `S^d`.
* `Papers.arxiv_2512_18358.integral_cos_half_rpow_mul_sin_half_rpow`,
  `Papers.arxiv_2512_18358.integrableOn_one_sub_cos_rpow_mul_sin_pow_iff`: half-angle Gamma
  integral (`eqn:Gamma-prop`) and sharp `(1 - cos θ)^p sin^{d-1} θ` integrability threshold.
* `Papers.arxiv_2512_18358.acEqDensity`,
  `Papers.arxiv_2512_18358.acEqDensity_eulerLagrange`,
  `Papers.arxiv_2512_18358.acEqDensity_isSphereProbDensity_and_barycenter_iff`: fully supported
  absolutely continuous Euler–Lagrange equilibria and compatibility system.
* `Papers.arxiv_2512_18358.sBar`, `Papers.arxiv_2512_18358.singRegDensity`,
  `Papers.arxiv_2512_18358.integrable_one_sub_inner_rpow_iff`,
  `Papers.arxiv_2512_18358.isSphereProbDensity_singRegDensity`,
  `Papers.arxiv_2512_18358.densityBarycenter_singRegDensity`,
  `Papers.arxiv_2512_18358.singRegDensity_alphaEq`: singular-part regular density `ρ̄`, Remark 2.1
  sharp `L¹(S^d)` threshold (`d ≥ 3 ∧ m < 1 - 2 / d`), Appendix E `s̄ = 1 / ((1 - m) d - 1)`, and
  coupled `(α, ρ)` Euler–Lagrange equations.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  - `\label{eqn:equil}`,
    `\label{eqn:system-fs-ml1}`: `acEqDensity`, `acEqDensity_eulerLagrange`,
    `eulerLagrange_ac_imp_cond_and_eq`, `acEqDensity_isSphereProbDensity_and_barycenter_iff`.
  - `\label{eqn:EL-alpha}`,
    `\label{rmk:rho-integr}`: `singRegDensity`, `integrable_one_sub_inner_rpow_iff`,
    `hasDerivAt_energy_mixedSphereMeasure_aligned`, `eulerLagrange_mixed_int`,
    `eulerLagrange_mixed_lambda_kappa`, `singRegDensity_alphaEq`,
    `singRegDensity_eulerLagrange_rho`, `singRegDensity_eulerLagrange_alpha`,
    `hasDerivAt_energy_mixedSphereMeasure_singRegDensity_zero`.
  - `\label{eqn:Gamma-prop}`, `\label{eqn:s-simple}`:
    `integral_cos_half_rpow_mul_sin_half_rpow`, `sBar`,
    `integral_one_sub_cos_rpow_mul_cos_div`, `densityBarycenter_singRegDensity`.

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

/-! ### Surface-area bridge between `unitSphereArea` and `roundSphereVolume` -/

private lemma intervalIntegral_cos_pow_mul_sin_eq {n : ℕ} (ψ : ℝ → ℝ) :
    ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n * ψ (Real.sin s) =
      ∫ θ in (0 : ℝ)..Real.pi, ψ (Real.cos θ) * Real.sin θ ^ n := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun s : ℝ ↦ Real.cos s ^ n * ψ (Real.sin s)) (a := (0 : ℝ)) (b := Real.pi) (Real.pi / 2)
  rw [show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring, sub_zero] at h
  exact h.symm.trans <| intervalIntegral.integral_congr fun _ _ ↦ by
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_comm]

/-- Surface-area identity `d * ω_d = |S^{d - 1}|` for `d ≥ 1`. -/
theorem unitSphereArea_eq_roundSphereVolume_pred {d : ℕ} (hd : 1 ≤ d) :
    Metric.unitSphereArea d = TauCeti.roundSphereVolume (d - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Metric.unitSphereArea_def, Metric.unitBallVolume_def,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_sub hd, Nat.cast_one,
    sub_add_cancel, Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0)]
  field_simp [hd_pos.ne', (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2)).ne']

/-- Hyperspherical surface-area recursion `|S^d| = d ω_d ∫_0^π sin^{d - 1} θ dθ` for `d ≥ 1`. -/
theorem roundSphereVolume_eq_unitSphereArea_mul_integral_sin_pow {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.roundSphereVolume d =
      Metric.unitSphereArea d * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [unitSphereArea_eq_roundSphereVolume_pred hd, Nat.add_sub_cancel,
    ← toSphere_real_univ_eq_vol (n + 1), ← toSphere_real_univ_eq_vol n,
    MeasureTheory.toSphere_real_univ_fin_succ n, mul_comm]; congr 1
  simpa only [mul_one, one_mul] using intervalIntegral_cos_pow_mul_sin_eq (n := n) (fun _ ↦ 1)

/-! ### Hyperspherical zonal integration and radial barycenters -/

private lemma abs_inner_le_one_sphere {d : ℕ} (z x : S(d)) :
    |inner ℝ (z : E(d)) (x : E(d))| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm (z : E(d)) (x : E(d))
private def eLast (d : ℕ) : S(d) := ⟨EuclideanSpace.single (Fin.last d) 1, by simp⟩
private def alignLast (d : ℕ) (z : S(d)) : E(d) ≃ₗᵢ[ℝ] E(d) :=
  (ℝ ∙ ((eLast d : E(d)) - (z : E(d))))ᗮ.reflection
private lemma alignLast_eLast (d : ℕ) (z : S(d)) : alignLast d z (eLast d : E(d)) = (z : E(d)) :=
  Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere (eLast d), norm_eq_of_mem_sphere z])
private lemma inner_alignLast_eq_last (d : ℕ) (z x : S(d)) :
    inner ℝ (z : E(d)) (alignLast d z (x : E(d))) = (x : E(d)) (Fin.last d) := by
  rw [← alignLast_eLast d z, LinearIsometryEquiv.inner_map_map]
  simp [eLast, EuclideanSpace.inner_single_left]
private lemma integral_alignLast_comp {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : S(n + 1)) (f : S(n + 1) → F) :
    ∫ x, f x ∂dS(n + 1) = ∫ x, f ⟨alignLast (n + 1) z (x : E(n + 1)), by simp⟩ ∂dS(n + 1) := by
  rw [← (measurePreserving_subtypeMap_linearIsometryEquiv (alignLast (n + 1) z)).integral_comp
    (measurableEmbedding_subtypeMap_linearIsometryEquiv (alignLast (n + 1) z)) f]; rfl
private lemma integrable_smul_coe {d : ℕ} {f : S(d) → ℝ} (hf : Integrable f dS(d)) :
    Integrable (fun x : S(d) ↦ f x • (x : E(d))) dS(d) :=
  hf.mono (hf.1.smul continuous_subtype_val.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simp [norm_smul, norm_eq_of_mem_sphere x])
private lemma intervalIntegrable_cos_pow_mul_sin_iff {n : ℕ} (φ : ℝ → ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Real.cos s ^ n * φ (Real.sin s))
        volume (-Real.pi / 2) (Real.pi / 2) ↔
      IntervalIntegrable (fun θ : ℝ ↦ φ (Real.cos θ) * Real.sin θ ^ n) volume 0 Real.pi :=
  ⟨fun h ↦ by
    simpa only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_comm,
      show Real.pi / 2 - Real.pi / 2 = (0 : ℝ) by ring,
      show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring] using (h.comp_sub_left (Real.pi / 2)).symm,
  fun h ↦ by
    simpa only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_comm,
      show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring, sub_zero] using
      (h.comp_sub_left (Real.pi / 2)).symm⟩
private lemma isFiniteMeasure_lat (n : ℕ) :
    IsFiniteMeasure ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s ^ n))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (setLIntegral_mono (measurable_const (a := (1 : ℝ≥0∞))) fun s hs ↦ ?_).trans_lt
    (by simp [Real.volume_Ioo])
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_one₀
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2.le⟩) (Real.cos_le_one s))⟩

/-- Sharp hyperspherical integrability criterion for zonal functions on `S^d` (`d ≥ 1`). -/
theorem integrable_comp_inner_toSphere_iff {d : ℕ} (hd : 1 ≤ d) (z : S(d)) {φ : ℝ → ℝ} :
    Integrable (fun x : S(d) ↦ φ (inner ℝ (z : E(d)) (x : E(d)))) dS(d) ↔
      IntervalIntegrable (fun θ ↦ φ (Real.cos θ) * Real.sin θ ^ (d - 1)) volume 0 Real.pi := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [← (measurePreserving_subtypeMap_linearIsometryEquiv (alignLast (n + 1) z)).integrable_comp_emb
      (measurableEmbedding_subtypeMap_linearIsometryEquiv (alignLast (n + 1) z)),
    Nat.add_sub_cancel, ← intervalIntegrable_cos_pow_mul_sin_iff,
    show (fun x : S(n + 1) ↦ φ (inner ℝ (z : E(n + 1)) (x : E(n + 1)))) ∘
        Subtype.map (alignLast (n + 1) z) (fun _ hx ↦ by simpa using hx) =
      fun x : S(n + 1) ↦ φ ((x : E(n + 1)) (Fin.last (n + 1))) from
      funext fun x ↦ by simp only [comp_apply, Subtype.map_coe, inner_alignLast_eq_last]]
  let ν : Measure ℝ := (volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
    (fun s ↦ ENNReal.ofReal (Real.cos s ^ n))
  have : IsFiniteMeasure ν := isFiniteMeasure_lat n
  have hpi : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos_m : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.cos s ^ n) :=
    (by fun_prop : Measurable fun s : ℝ ↦ Real.cos s ^ n).ennreal_ofReal
  constructor
  · intro hg
    have hlat : Integrable (fun s : ℝ ↦ φ (Real.sin s)) ν := by
      by_contra hnone
      exact (neZero_toSphere_euclideanFinSucc n).out <| Measure.measure_univ_eq_zero.mp <| by
        simpa [ae_iff] using ((MeasureTheory.integrable_toSphere_fin_succ_iff n hg.1).mp
          hg).prod_right_ae.mono fun η hη ↦
          hnone (by simpa only [MeasureTheory.sphereSlice_last] using hη)
    rw [integrable_withDensity_iff_integrable_smul' hcos_m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hlat
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi, IntegrableOn]
    exact hlat.congr <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2.le⟩) n)]
  · intro hφ
    let q : S(n + 1) → ℝ := fun x ↦ Real.arcsin ((x : E(n + 1)) (Fin.last (n + 1)))
    have hq_m : Measurable q := Real.continuous_arcsin.measurable.comp
      ((EuclideanSpace.proj (Fin.last (n + 1))).continuous.comp continuous_subtype_val).measurable
    have hqmp : QuasiMeasurePreserving q dS(n + 1) ν := ⟨hq_m.aemeasurable, by
      rw [MeasureTheory.toSphere_fin_succ_eq_map_sphereSlice n,
        Measure.map_map hq_m MeasureTheory.measurable_sphereSlice,
        show (dS(n).prod ν).map (q ∘ fun p ↦ MeasureTheory.sphereSlice p.1 p.2) =
          (dS(n).prod ν).map Prod.snd from Measure.map_congr <|
            (Measure.quasiMeasurePreserving_snd.ae ((ae_withDensity_iff hcos_m).mpr <|
              (ae_restrict_mem measurableSet_Ioo).mono fun _ h _ ↦ h)).mono fun ⟨η, s⟩ hs ↦ by
              simpa only [comp_apply, q, MeasureTheory.sphereSlice_last] using
                Real.arcsin_sin (by linarith [hs.1]) hs.2.le,
        Measure.map_snd_prod]
      exact Measure.smul_absolutelyContinuous⟩
    have hψ_aem : AEStronglyMeasurable (fun s : ℝ ↦ φ (Real.sin s)) ν :=
      ((((by fun_prop : Measurable fun s : ℝ ↦ (Real.cos s ^ n)⁻¹).aestronglyMeasurable.mul
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi).mp hφ).1).congr <|
        (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          simp [inv_mul_cancel_left₀
            (pow_ne_zero n (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩).ne')]
        ).mono_ac (withDensity_absolutelyContinuous _ _))
    exact MeasureTheory.integrable_toSphere_fin_succ_of_sphereSlice_eq n
      ((hψ_aem.comp_quasiMeasurePreserving hqmp).congr <| Eventually.of_forall fun x ↦ by
        have habs : |(x : E(n + 1)) (Fin.last (n + 1))| ≤ 1 := by
          simpa [eLast, EuclideanSpace.inner_single_left] using
            abs_inner_le_one_sphere (eLast (n + 1)) x
        simp only [comp_apply, q, Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2])
      (integrable_const 1) hφ (fun _ _ _ ↦ by simp [MeasureTheory.sphereSlice_last])

private lemma integrable_comp_last {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun θ ↦ φ (Real.cos θ) * Real.sin θ ^ n) volume 0 Real.pi) :
    Integrable (fun x : S(n + 1) ↦ φ ((x : E(n + 1)) (Fin.last (n + 1)))) dS(n + 1) :=
  ((integrable_comp_inner_toSphere_iff (by omega) (eLast (n + 1))).mpr hφ).congr
    (Eventually.of_forall fun x ↦ by simp [eLast, EuclideanSpace.inner_single_left])

/-- Hyperspherical zonal integration formula on `S^d` (`d ≥ 1`). -/
theorem integral_comp_inner_toSphere {d : ℕ} (hd : 1 ≤ d) (z : S(d)) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun θ ↦ φ (Real.cos θ) * Real.sin θ ^ (d - 1)) volume 0 Real.pi) :
    ∫ x, φ (inner ℝ (z : E(d)) (x : E(d))) ∂dS(d) =
      Metric.unitSphereArea d *
        ∫ θ in (0 : ℝ)..Real.pi, φ (Real.cos θ) * Real.sin θ ^ (d - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [integral_alignLast_comp z]; dsimp only; simp_rw [inner_alignLast_eq_last]
  rw [MeasureTheory.integral_toSphere_fin_succ_real n (integrable_comp_last hφ),
    unitSphereArea_eq_roundSphereVolume_pred (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
  simp_rw [MeasureTheory.sphereSlice_last, integral_const, smul_eq_mul, toSphere_real_univ_eq_vol]
  rw [← intervalIntegral_cos_pow_mul_sin_eq, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Hyperspherical zonal integration formula for functions continuous on `[-1, 1]`. -/
theorem integral_comp_inner_toSphere_of_continuousOn {d : ℕ} (hd : 1 ≤ d) (z : S(d)) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-1 : ℝ) 1)) :
    ∫ x, φ (inner ℝ (z : E(d)) (x : E(d))) ∂dS(d) =
      Metric.unitSphereArea d *
        ∫ θ in (0 : ℝ)..Real.pi, φ (Real.cos θ) * Real.sin θ ^ (d - 1) :=
  integral_comp_inner_toSphere hd z (((hφ.comp Real.continuous_cos.continuousOn fun θ _ ↦
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1)).continuousOn
      ).intervalIntegrable_of_Icc Real.pi_pos.le)

private lemma integral_sphereSlice_coe (n : ℕ) (s : ℝ) :
    ∫ η : S(n), (MeasureTheory.sphereSlice η s : E(n + 1)) ∂dS(n) =
      (TauCeti.roundSphereVolume n * Real.sin s) • (eLast (n + 1) : E(n + 1)) := by
  have hint : Integrable (fun η : S(n) ↦ (MeasureTheory.sphereSlice η s : E(n + 1))) dS(n) :=
    (continuous_subtype_val.comp (MeasureTheory.continuous_sphereSlice.comp
      (continuous_id.prodMk continuous_const))).integrable_toSphere
  have hzero : ∫ η : S(n), (η : E(n)) ∂dS(n) = 0 :=
    (smul_eq_zero.mp (by simpa [densityBarycenter_def, integral_smul] using
      densityBarycenter_unif n)).resolve_left (inv_ne_zero (TauCeti.roundSphereVolume_pos n).ne')
  ext i; change (EuclideanSpace.proj i) (∫ η, _ ∂dS(n)) = _
  rw [← (EuclideanSpace.proj i).integral_comp_comm hint]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change (∫ η : S(n), (MeasureTheory.sphereSlice η s : E(n + 1)) (Fin.last (n + 1)) ∂dS(n)) = _
    simp_rw [MeasureTheory.sphereSlice_last]
    rw [integral_const, smul_eq_mul, toSphere_real_univ_eq_vol]; simp [eLast, EuclideanSpace.single]
  · change (∫ η : S(n), (MeasureTheory.sphereSlice η s : E(n + 1)) j.castSucc ∂dS(n)) = _
    simp_rw [MeasureTheory.sphereSlice_castSucc, integral_const_mul]
    rw [show (∫ η : S(n), (η : E(n)) j ∂dS(n)) = (∫ η : S(n), (η : E(n)) ∂dS(n)) j from
      (EuclideanSpace.proj j).integral_comp_comm (integrable_coe_sphere n dS(n)), hzero]
    simp [eLast, EuclideanSpace.single, Fin.castSucc_ne_last]

/-- Barycenter of a radially symmetric density on `S^d` (`d ≥ 1`) aligns with the axis `z`. -/
theorem densityBarycenter_of_radial {d : ℕ} (hd : 1 ≤ d) (z : S(d)) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun θ ↦ φ (Real.cos θ) * Real.sin θ ^ (d - 1)) volume 0 Real.pi) :
    densityBarycenter d (fun x : S(d) ↦ φ (inner ℝ (z : E(d)) (x : E(d)))) =
      (Metric.unitSphereArea d *
        ∫ θ in (0 : ℝ)..Real.pi, φ (Real.cos θ) * Real.sin θ ^ (d - 1) * Real.cos θ) •
        (z : E(d)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [densityBarycenter_def, integral_alignLast_comp z]; dsimp only
  simp_rw [inner_alignLast_eq_last, ← (alignLast (n + 1) z).map_smul]
  change (∫ x, (alignLast (n + 1) z).toContinuousLinearEquiv _ ∂dS(n + 1)) = _
  rw [(alignLast (n + 1) z).toContinuousLinearEquiv.integral_comp_comm (μ := dS(n + 1)) _,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    MeasureTheory.integral_toSphere_fin_succ n (integrable_smul_coe (integrable_comp_last hφ)),
    unitSphereArea_eq_roundSphereVolume_pred (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
  simp_rw [MeasureTheory.sphereSlice_last, integral_smul, integral_sphereSlice_coe, smul_smul]
  rw [intervalIntegral.integral_smul_const, (alignLast (n + 1) z).map_smul, alignLast_eLast]
  congr 1
  rw [show (fun θ : ℝ ↦ φ (Real.cos θ) * Real.sin θ ^ n * Real.cos θ) =
      fun θ ↦ (φ (Real.cos θ) * Real.cos θ) * Real.sin θ ^ n from funext fun _ ↦ by ring,
    ← intervalIntegral_cos_pow_mul_sin_eq (fun t ↦ φ t * t), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-! ### Half-angle Beta/Gamma integral and sharp integrability -/

private lemma sin_half_and_cos_half_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < Real.sin (θ / 2) ∧ 0 < Real.cos (θ / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩⟩
private lemma one_sub_cos_eq_two_mul_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  rw [show Real.cos θ = Real.cos (2 * (θ / 2)) by ring_nf, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]
private lemma hasDerivAt_sin_half_sq (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ 2) (Real.sin (θ / 2) * Real.cos (θ / 2)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have h2 := ((Real.hasDerivAt_sin (θ / 2)).comp θ h1).pow 2
  exact h2.congr_deriv (by simp; ring)
private lemma injOn_sin_half_sq : InjOn (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) (Ioo 0 Real.pi) :=
  (strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi) (by fun_prop) fun θ hθ ↦ by
    rw [interior_Ioo] at hθ; rw [(hasDerivAt_sin_half_sq θ).deriv]
    exact mul_pos (sin_half_and_cos_half_pos hθ).1 (sin_half_and_cos_half_pos hθ).2).injOn
private lemma image_sin_half_sq_Ioo :
    (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) '' Ioo 0 Real.pi = Ioo 0 1 := by
  ext t; simp only [mem_image, mem_Ioo]; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨sq_pos_of_pos (sin_half_and_cos_half_pos hθ).1,
      by nlinarith [Real.sin_sq_add_cos_sq (θ / 2), (sin_half_and_cos_half_pos hθ).2]⟩
  · rintro ⟨ht0, ht1⟩
    have hsr0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsr1 : Real.sqrt t < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
    refine ⟨2 * Real.arcsin (Real.sqrt t), ⟨by
      linarith [Real.arcsin_zero ▸ Real.arcsin_lt_arcsin (by linarith) hsr0 hsr1.le], by
      linarith [Real.arcsin_one ▸ Real.arcsin_lt_arcsin (by linarith) hsr1 le_rfl]⟩, by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) hsr1.le,
        Real.sq_sqrt ht0.le]⟩
private lemma abs_deriv_sin_half_sq_smul (a b : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    |Real.sin (θ / 2) * Real.cos (θ / 2)| • ((Real.sin (θ / 2) ^ 2) ^ ((b + 1) / 2 - 1) *
        (1 - Real.sin (θ / 2) ^ 2) ^ ((a + 1) / 2 - 1)) =
      Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b := by
  obtain ⟨hs, hc⟩ := sin_half_and_cos_half_pos hθ
  have h1 := Real.rpow_add_one hc.ne' (a - 1)
  have h2 := Real.rpow_add_one hs.ne' (b - 1)
  rw [sub_add_cancel] at h1 h2
  rw [smul_eq_mul, abs_of_pos (mul_pos hs hc), show 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2
      by linarith [Real.sin_sq_add_cos_sq (θ / 2)], ← Real.rpow_two, ← Real.rpow_two,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hc.le, show (2 : ℝ) * ((b + 1) / 2 - 1) = b - 1 by ring,
    show (2 : ℝ) * ((a + 1) / 2 - 1) = a - 1 by ring, h1, h2]; ring
private lemma integrableOn_cos_half_rpow_mul_sin_half_rpow_iff (a b : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b) (Ioo 0 Real.pi) ↔
      -1 < a ∧ -1 < b := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_sin_half_sq θ).hasDerivWithinAt) injOn_sin_half_sq
    (fun t : ℝ ↦ t ^ ((b + 1) / 2 - 1) * (1 - t) ^ ((a + 1) / 2 - 1))
  rw [image_sin_half_sq_Ioo, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff] at h
  rw [← integrableOn_congr_fun (fun _ ↦ abs_deriv_sin_half_sq_smul a b) measurableSet_Ioo, ← h]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Interval integrability of `cos(θ / 2)^a * sin(θ / 2)^b` on `[0, π]` for `a, b > -1`. -/
theorem intervalIntegrable_cos_half_rpow_mul_sin_half_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b) volume 0 Real.pi :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr
    ((integrableOn_cos_half_rpow_mul_sin_half_rpow_iff a b).mpr ⟨ha, hb⟩)

/-- Half-angle Beta/Gamma integral identity (`\eqref{eqn:Gamma-prop}`). -/
theorem integral_cos_half_rpow_mul_sin_half_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b =
      Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2) / Real.Gamma ((a + b + 2) / 2) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_sin_half_sq θ).hasDerivWithinAt) injOn_sin_half_sq
    (fun t : ℝ ↦ t ^ ((b + 1) / 2 - 1) * (1 - t) ^ ((a + 1) / 2 - 1))
  rw [image_sin_half_sq_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hθ ↦ abs_deriv_sin_half_sq_smul a b hθ),
    setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith), ProbabilityTheory.beta] at h
  rw [← h, mul_comm (Real.Gamma ((b + 1) / 2))]; congr 2; ring

private lemma one_sub_cos_rpow_mul_sin_pow_eq {d : ℕ} (hd : 1 ≤ d) (p : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    (1 - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) = (2 : ℝ) ^ (p + (d : ℝ) - 1) *
      (Real.cos (θ / 2) ^ ((d : ℝ) - 1) * Real.sin (θ / 2) ^ (2 * p + (d : ℝ) - 1)) := by
  obtain ⟨hs, _⟩ := sin_half_and_cos_half_pos hθ
  rw [one_sub_cos_eq_two_mul_sin_half_sq,
    show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by
      rw [show Real.sin θ = Real.sin (2 * (θ / 2)) by ring_nf, Real.sin_two_mul],
    Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul hs.le, mul_pow,
    mul_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (Real.sin (θ / 2)),
    ← Real.rpow_natCast (Real.cos (θ / 2)), Nat.cast_sub hd, Nat.cast_one,
    add_sub_assoc, add_sub_assoc, Real.rpow_add two_pos, Real.rpow_add hs]; ring

/-- Sharp integrability criterion on `(0, π)` for `(1 - cos θ)^p * sin^{d - 1} θ` (`d ≥ 1`). -/
theorem integrableOn_one_sub_cos_rpow_mul_sin_pow_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ} :
    IntegrableOn (fun θ : ℝ ↦ (1 - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) (Ioo 0 Real.pi) ↔
      -(d : ℝ) / 2 < p := by
  rw [integrableOn_congr_fun (fun _ hθ ↦ one_sub_cos_rpow_mul_sin_pow_eq hd p hθ) measurableSet_Ioo,
    IntegrableOn, integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne'),
    ← IntegrableOn, integrableOn_cos_half_rpow_mul_sin_half_rpow_iff]
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun hp ↦ ⟨by linarith, by linarith⟩⟩

/-- Sharp interval integrability on `[0, π]` for `(1 - cos θ)^p * sin^{d - 1} θ` (`d ≥ 1`). -/
theorem intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ} :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) volume 0 Real.pi ↔
      -(d : ℝ) / 2 < p := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le,
    integrableOn_one_sub_cos_rpow_mul_sin_pow_iff hd]

/-- Exact Gamma evaluation of `∫_0^π (1 - cos θ)^p sin^{d - 1} θ dθ` for `p > -d / 2`, `d ≥ 1`. -/
theorem integral_one_sub_cos_rpow_mul_sin_pow {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) / 2 < p) :
    ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) =
      (2 : ℝ) ^ (p + (d : ℝ) - 1) *
        (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + (d : ℝ) / 2) / Real.Gamma (p + (d : ℝ))) := by
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hθ ↦ one_sub_cos_rpow_mul_sin_pow_eq hd p hθ),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_cos_half_rpow_mul_sin_half_rpow (by linarith) (by linarith),
    show ((d : ℝ) - 1 + 1) / 2 = (d : ℝ) / 2 by ring,
    show (2 * p + (d : ℝ) - 1 + 1) / 2 = p + (d : ℝ) / 2 by ring,
    show ((d : ℝ) - 1 + (2 * p + (d : ℝ) - 1) + 2) / 2 = p + (d : ℝ) by ring]

/-- Strict positivity of `∫_0^π (1 - cos θ)^p sin^{d - 1} θ dθ` for `p > -d / 2`, `d ≥ 1`. -/
theorem integral_one_sub_cos_rpow_mul_sin_pow_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) / 2 < p) :
    0 < ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) := by
  have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [integral_one_sub_cos_rpow_mul_sin_pow hd hp]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith)))

/-! ### Absolutely continuous critical point densities -/

private lemma rpow_inv_cancel {a b : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0) : (a ^ (1 / b)) ^ b = a := by
  rw [← Real.rpow_mul ha, one_div_mul_cancel hb, Real.rpow_one]
private lemma one_div_rpow_neg {a r : ℝ} (ha : 0 ≤ a) : (1 / a) ^ r = a ^ (-r) := by
  rw [one_div, Real.inv_rpow ha, Real.rpow_neg ha]
private lemma solve_rpow_sub_one {m A B val : ℝ} (hm : m < 1) (hA : 0 < A) (hB : 0 ≤ B)
    (hval : 0 < val) (h : -A * val ^ (m - 1) = -B) :
    val = A ^ (1 / (1 - m)) * B ^ (1 / (m - 1)) := by
  have hm1 : m - 1 < 0 := by linarith
  have h1m : 0 < 1 - m := by linarith
  rw [show val = (val ^ (m - 1)) ^ (1 / (m - 1)) by
      rw [← Real.rpow_mul hval.le, mul_one_div_cancel hm1.ne, Real.rpow_one],
    show val ^ (m - 1) = A⁻¹ * B by rw [eq_inv_mul_iff_mul_eq₀ hA.ne']; linarith,
    Real.mul_rpow (inv_nonneg.mpr hA.le) hB, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le,
    show -(1 / (m - 1)) = 1 / (1 - m) by field_simp [hm1.ne, h1m.ne']; ring]

/-- Absolutely continuous critical point density (`\eqref{eqn:equil-fs}`). -/
def acEqDensity (d : ℕ) (m κ s lam : ℝ) (x₀ x : S(d)) : ℝ :=
  (m / (1 - m)) ^ (1 / (1 - m)) * (-lam - κ * s * inner ℝ (x₀ : E(d)) (x : E(d))) ^ (1 / (m - 1))
theorem acEqDensity_def (d : ℕ) (m κ s lam : ℝ) (x₀ x : S(d)) :
    acEqDensity d m κ s lam x₀ x = (m / (1 - m)) ^ (1 / (1 - m)) *
      (-lam - κ * s * inner ℝ (x₀ : E(d)) (x : E(d))) ^ (1 / (m - 1)) := by rfl

/-- Strict positivity of `acEqDensity` wherever `-lam - κ * s * ⟪x₀, x⟫ > 0` (`0 < m < 1`). -/
theorem acEqDensity_pos {d : ℕ} {m κ s lam : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) {x₀ x : S(d)}
    (hpos : 0 < -lam - κ * s * inner ℝ (x₀ : E(d)) (x : E(d))) :
    0 < acEqDensity d m κ s lam x₀ x :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hm₀ (sub_pos.mpr hm₁)) _) (Real.rpow_pos_of_pos hpos _)

/-- `acEqDensity` satisfies the AC Euler–Lagrange equation (`\eqref{eqn:equil}`). -/
theorem acEqDensity_eulerLagrange {d : ℕ} {m κ s lam : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    {x₀ x : S(d)} (hpos : 0 < -lam - κ * s * inner ℝ (x₀ : E(d)) (x : E(d))) :
    m / (m - 1) * acEqDensity d m κ s lam x₀ x ^ (m - 1) -
      κ * inner ℝ (s • (x₀ : E(d))) (x : E(d)) = lam := by
  have hA : 0 < m / (1 - m) := div_pos hm₀ (sub_pos.mpr hm₁)
  rw [acEqDensity_def, Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hA.le, rpow_inv_cancel hpos.le (sub_ne_zero.mpr hm₁.ne),
    show 1 / (1 - m) * (m - 1) = -1 by
      field_simp [sub_ne_zero.mpr hm₁.ne, sub_ne_zero.mpr hm₁.ne']; ring,
    Real.rpow_neg_one, real_inner_smul_left]
  field_simp [hm₀.ne', sub_ne_zero.mpr hm₁.ne, sub_ne_zero.mpr hm₁.ne']; ring

/-- Any positive solution of `\eqref{eqn:equil}` satisfies `\eqref{eqn:ml1:cond}` and equals
`acEqDensity` (`\eqref{eqn:equil-fs}`). -/
theorem eulerLagrange_ac_imp_cond_and_eq {d : ℕ} {m κ s lam : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    {x₀ x : S(d)} {r : ℝ} (hr : 0 < r)
    (hel : m / (m - 1) * r ^ (m - 1) - κ * inner ℝ (s • (x₀ : E(d))) (x : E(d)) = lam) :
    lam + κ * inner ℝ (s • (x₀ : E(d))) (x : E(d)) < 0 ∧ r = acEqDensity d m κ s lam x₀ x := by
  have : m / (m - 1) * r ^ (m - 1) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hm₀ (by linarith)) (Real.rpow_pos_of_pos hr _)
  rw [real_inner_smul_left] at hel ⊢
  exact ⟨by linarith, solve_rpow_sub_one hm₁ (div_pos hm₀ (by linarith)) (by linarith) hr (by
    rw [show -(m / (1 - m)) = m / (m - 1) by
      field_simp [sub_ne_zero.mpr hm₁.ne, sub_ne_zero.mpr hm₁.ne']; ring]; linarith)⟩

/-- Hyperspherical compatibility system (`\eqref{eqn:system-fs-ml1}`) characterizing unit mass and
barycenter `s • x₀` for `acEqDensity d m κ s lam x₀` (`d ≥ 1`, `0 < m < 1`, `|κ s| < -λ`). -/
theorem acEqDensity_isSphereProbDensity_and_barycenter_iff {d : ℕ} (hd : 1 ≤ d)
    {m κ s lam : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hlam : |κ * s| < -lam) (x₀ : S(d)) :
    (IsSphereProbDensity d (acEqDensity d m κ s lam x₀) ∧
        densityBarycenter d (acEqDensity d m κ s lam x₀) = s • (x₀ : E(d))) ↔
      (1 = Metric.unitSphereArea d * ∫ θ in (0 : ℝ)..Real.pi,
          (m / (1 - m)) ^ (1 / (1 - m)) * (-lam - κ * s * Real.cos θ) ^ (1 / (m - 1)) *
            Real.sin θ ^ (d - 1) ∧
        s = Metric.unitSphereArea d * ∫ θ in (0 : ℝ)..Real.pi,
          (m / (1 - m)) ^ (1 / (1 - m)) * (-lam - κ * s * Real.cos θ) ^ (1 / (m - 1)) *
            Real.sin θ ^ (d - 1) * Real.cos θ) := by
  let φ : ℝ → ℝ := fun t ↦ (m / (1 - m)) ^ (1 / (1 - m)) * (-lam - κ * s * t) ^ (1 / (m - 1))
  have hpos_on : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < -lam - κ * s * t := fun t ht ↦ by
    have h1 := (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg (κ * s))).trans_eq (mul_one _)
    linarith [(le_abs_self (κ * s * t)).trans ((abs_mul (κ * s) t).symm ▸ h1)]
  have hφ_ii :
      IntervalIntegrable (fun θ ↦ φ (Real.cos θ) * Real.sin θ ^ (d - 1)) volume 0 Real.pi :=
    (((continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
      ).rpow_const fun t ht ↦ Or.inl (hpos_on t ht).ne')).comp Real.continuous_cos.continuousOn
      fun θ _ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1)).continuousOn
      ).intervalIntegrable_of_Icc Real.pi_pos.le
  have hnn : ∀ᵐ x ∂dS(d), 0 ≤ acEqDensity d m κ s lam x₀ x := Eventually.of_forall fun x ↦
    (acEqDensity_pos hm₀ hm₁ (hpos_on _ (abs_le.mp (abs_inner_le_one_sphere x₀ x)))).le
  have hx0_ne : (x₀ : E(d)) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere x₀; simp [h0] at h1
  rw [isSphereProbDensity_iff, show acEqDensity d m κ s lam x₀ =
      fun x : S(d) ↦ φ (inner ℝ (x₀ : E(d)) (x : E(d))) from funext fun _ ↦ rfl,
    integral_comp_inner_toSphere hd x₀ hφ_ii, densityBarycenter_of_radial hd x₀ hφ_ii,
    smul_left_inj hx0_ne]
  exact ⟨fun ⟨⟨_, _, h1⟩, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨hnn, (integrable_comp_inner_toSphere_iff hd x₀).mpr hφ_ii, h1.symm⟩, h2.symm⟩⟩

/-! ### Singular-part critical point densities, Remark 2.1, and Appendix E -/

/-- Center-of-mass magnitude `s̄ = 1 / ((1 - m) d - 1)` of `singRegDensity`
(`\eqref{eqn:s-simple}`). -/
def sBar (d : ℕ) (m : ℝ) : ℝ := 1 / ((1 - m) * (d : ℝ) - 1)
theorem sBar_def (d : ℕ) (m : ℝ) : sBar d m = 1 / ((1 - m) * (d : ℝ) - 1) := by rfl

private lemma two_lt_one_sub_mul_dim {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    2 < (1 - m) * (d : ℝ) :=
  (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mp (by linarith : 2 / (d : ℝ) < 1 - m)
private lemma m_sub_one_neg {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    m - 1 < 0 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd : (0 : ℝ) < (d : ℝ))]
private lemma neg_dim_div_two_lt_inv_sub_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) : -(d : ℝ) / 2 < 1 / (m - 1) := by
  rw [lt_div_iff_of_neg (m_sub_one_neg hd hm)]; linarith [two_lt_one_sub_mul_dim hd hm]
private lemma rpow_mul₃ {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a * b * c) ^ r = a ^ r * b ^ r * c ^ r := by
  rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]

/-- For `d ≥ 1` and `m < 1 - 2 / d`, `sBar d m > 0`. -/
theorem sBar_pos {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) : 0 < sBar d m :=
  div_pos one_pos (by linarith [two_lt_one_sub_mul_dim hd hm])

/-- For `d ≥ 1` and `m < 1 - 2 / d`, `sBar d m < 1`. -/
theorem sBar_lt_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) : sBar d m < 1 := by
  have := two_lt_one_sub_mul_dim hd hm; rw [sBar_def, div_lt_one (by linarith)]; linarith

/-- Fixed regular component density `ρ̄(x)` of singular-part equilibria
(`\eqref{eqn:equil-rho-reg}`). -/
def singRegDensity (d : ℕ) (m : ℝ) (x₀ x : S(d)) : ℝ :=
  (1 - inner ℝ (x₀ : E(d)) (x : E(d))) ^ (1 / (m - 1)) /
    (Metric.unitSphereArea d *
      ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1))
theorem singRegDensity_def (d : ℕ) (m : ℝ) (x₀ x : S(d)) :
    singRegDensity d m x₀ x = (1 - inner ℝ (x₀ : E(d)) (x : E(d))) ^ (1 / (m - 1)) /
      (Metric.unitSphereArea d *
        ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) := by rfl

/-- Sharp integrability threshold for `(1 - ⟪x₀, x⟫)^(1 / (m - 1))` (Remark 2.1): integrable on
`S^d` iff `d ≥ 3` and `m < 1 - 2 / d`. -/
theorem integrable_one_sub_inner_rpow_iff {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (x₀ : S(d)) :
    Integrable (fun x : S(d) ↦ (1 - inner ℝ (x₀ : E(d)) (x : E(d))) ^ (1 / (m - 1))) dS(d) ↔
      3 ≤ d ∧ m < 1 - 2 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [integrable_comp_inner_toSphere_iff hd x₀ (φ := fun t ↦ (1 - t) ^ (1 / (m - 1))),
    intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff hd, lt_div_iff_of_neg (by linarith)]
  refine ⟨fun h ↦ ?_, fun ⟨_, hm⟩ ↦ by linarith [two_lt_one_sub_mul_dim hd hm]⟩
  have hm_lt : m < 1 - 2 / (d : ℝ) := by
    linarith [(div_lt_iff₀ hd_pos).mpr (by linarith : 2 < (1 - m) * (d : ℝ))]
  exact ⟨by exact_mod_cast ((div_lt_one hd_pos).mp (by linarith) : (2 : ℝ) < (d : ℝ)), hm_lt⟩

/-- For `d ≥ 1` and `m < 1 - 2 / d`, `singRegDensity d m x₀` is a probability density on `S^d`. -/
theorem isSphereProbDensity_singRegDensity {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) : IsSphereProbDensity d (singRegDensity d m x₀) := by
  have hp := neg_dim_div_two_lt_inv_sub_one hd hm
  set I₀ := ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hZ : 0 < Metric.unitSphereArea d * I₀ :=
    mul_pos (Metric.unitSphereArea_pos hd) (integral_one_sub_cos_rpow_mul_sin_pow_pos hd hp)
  have hii := (intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff hd).mpr hp
  rw [isSphereProbDensity_iff]
  refine ⟨Eventually.of_forall fun x ↦ div_nonneg (Real.rpow_nonneg
      (by linarith [(abs_le.mp (abs_inner_le_one_sphere x₀ x)).2]) _) hZ.le,
    ((integrable_comp_inner_toSphere_iff hd x₀ (φ := fun t ↦ (1 - t) ^ (1 / (m - 1)))).mpr
      hii).div_const _, ?_⟩
  rw [show singRegDensity d m x₀ = fun x : S(d) ↦ (1 - inner ℝ (x₀ : E(d)) (x : E(d))) ^
      (1 / (m - 1)) / (Metric.unitSphereArea d * I₀) from funext fun _ ↦ rfl, integral_div,
    integral_comp_inner_toSphere hd x₀ (φ := fun t ↦ (1 - t) ^ (1 / (m - 1))) hii, div_self hZ.ne']

/-- Gamma ratio identity (`\eqref{eqn:factor2}` / Appendix E). -/
theorem integral_one_sub_cos_rpow_mul_sin_pow_succ_div {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) :
    (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1)) /
      (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) =
      1 - sBar d m := by
  have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm1 := m_sub_one_neg hd hm
  have hp := neg_dim_div_two_lt_inv_sub_one hd hm
  have hpd2 : 0 < 1 / (m - 1) + (d : ℝ) / 2 := by linarith
  have hpd : 0 < 1 / (m - 1) + (d : ℝ) := by linarith
  have hden1 : (1 - m) * (d : ℝ) - 1 ≠ 0 := by linarith [two_lt_one_sub_mul_dim hd hm]
  rw [show m / (m - 1) = 1 / (m - 1) + 1 by field_simp [hm1.ne]; ring,
    integral_one_sub_cos_rpow_mul_sin_pow hd (by linarith),
    integral_one_sub_cos_rpow_mul_sin_pow hd hp, sBar_def,
    add_right_comm (1 / (m - 1)) 1 ((d : ℝ) / 2), add_right_comm (1 / (m - 1)) 1 (d : ℝ),
    Real.Gamma_add_one hpd2.ne', Real.Gamma_add_one hpd.ne',
    show 1 / (m - 1) + (d : ℝ) + 1 - 1 = (1 / (m - 1) + (d : ℝ) - 1) + 1 by ring,
    Real.rpow_add_one two_pos.ne']
  set C := (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1); set G0 := Real.Gamma ((d : ℝ) / 2)
  set G1 := Real.Gamma (1 / (m - 1) + (d : ℝ) / 2); set G2 := Real.Gamma (1 / (m - 1) + (d : ℝ))
  have hden : C * (G0 * G1 / G2) ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
    (div_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
      (Real.Gamma_pos_of_pos hpd2).ne') (Real.Gamma_pos_of_pos hpd).ne')
  rw [div_eq_iff hden, div_eq_mul_inv _ ((1 / (m - 1) + (d : ℝ)) * G2), mul_inv,
    show C * 2 * (G0 * ((1 / (m - 1) + (d : ℝ) / 2) * G1) * ((1 / (m - 1) + (d : ℝ))⁻¹ * G2⁻¹)) =
      (2 * (1 / (m - 1) + (d : ℝ) / 2) / (1 / (m - 1) + (d : ℝ))) * (C * (G0 * G1 / G2)) by
      simp only [div_eq_mul_inv]; ring]
  congr 1; rw [div_eq_iff hpd.ne', one_sub_div hden1, div_mul_eq_mul_div, eq_div_iff hden1]
  field_simp [hm1.ne]; ring

/-- Appendix E evaluation of the singular-profile center-of-mass ratio (`\eqref{eqn:s-simple}`). -/
theorem integral_one_sub_cos_rpow_mul_cos_div {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) :
    (∫ θ in (0 : ℝ)..Real.pi,
        (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) /
      (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) =
      sBar d m := by
  have hp := neg_dim_div_two_lt_inv_sub_one hd hm
  have hsucc : m / (m - 1) = 1 / (m - 1) + 1 := by field_simp [(m_sub_one_neg hd hm).ne]; ring
  have hsub : ∫ θ in (0 : ℝ)..Real.pi,
      (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ =
      (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) -
        ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff hd).mpr hp)
      ((intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff hd).mpr (by linarith))]
    refine intervalIntegral.integral_congr_ae <| ((volume : Measure ℝ).ae_ne Real.pi).mono
      fun θ hne hθ ↦ ?_
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hs := (sin_half_and_cos_half_pos ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩).1
    rw [hsucc, Real.rpow_add_one
      (by rw [one_sub_cos_eq_two_mul_sin_half_sq]; positivity : 0 < 1 - Real.cos θ).ne']; ring
  rw [hsub, sub_div, div_self (integral_one_sub_cos_rpow_mul_sin_pow_pos hd hp).ne',
    integral_one_sub_cos_rpow_mul_sin_pow_succ_div hd hm]; ring

/-- The barycenter of `singRegDensity d m x₀` equals `sBar d m • x₀`. -/
theorem densityBarycenter_singRegDensity {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) :
    densityBarycenter d (singRegDensity d m x₀) = sBar d m • (x₀ : E(d)) := by
  set I₀ := ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  rw [show singRegDensity d m x₀ = fun x : S(d) ↦ (1 - inner ℝ (x₀ : E(d)) (x : E(d))) ^
        (1 / (m - 1)) / (Metric.unitSphereArea d * I₀) from funext fun _ ↦ rfl,
    densityBarycenter_of_radial hd x₀
      (φ := fun t ↦ (1 - t) ^ (1 / (m - 1)) / (Metric.unitSphereArea d * I₀)) (by
        simpa only [div_mul_eq_mul_div] using ((intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff
          hd).mpr (neg_dim_div_two_lt_inv_sub_one hd hm)).div_const _)]
  congr 1; simp_rw [div_mul_eq_mul_div]
  rw [intervalIntegral.integral_div, ← mul_div_assoc,
    mul_div_mul_left _ _ (Metric.unitSphereArea_pos hd).ne']
  exact integral_one_sub_cos_rpow_mul_cos_div hd hm

/-- The barycenter norm of `singRegDensity d m x₀` equals `sBar d m`. -/
theorem norm_densityBarycenter_singRegDensity {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) :
    ‖densityBarycenter d (singRegDensity d m x₀)‖ = sBar d m := by
  rw [densityBarycenter_singRegDensity hd hm x₀, norm_smul, norm_eq_of_mem_sphere x₀, mul_one,
    Real.norm_of_nonneg (sBar_pos hd hm).le]

/-- Closed-form `m`-th power integral of `singRegDensity d m x₀` (`\eqref{eqn:EL-alpha}`). -/
theorem integral_singRegDensity_rpow {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ))
    (x₀ : S(d)) :
    ∫ x, singRegDensity d m x₀ x ^ m ∂dS(d) = (1 - sBar d m) * (Metric.unitSphereArea d *
      ∫ θ in (0 : ℝ)..Real.pi,
        (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) ^ (1 - m) := by
  have hp := neg_dim_div_two_lt_inv_sub_one hd hm
  set I₀ := ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hI₀ : 0 < I₀ := integral_one_sub_cos_rpow_mul_sin_pow_pos hd hp
  have hZ : 0 < Metric.unitSphereArea d * I₀ := mul_pos (Metric.unitSphereArea_pos hd) hI₀
  have : m / (m - 1) = 1 / (m - 1) + 1 := by field_simp [(m_sub_one_neg hd hm).ne]; ring
  rw [show (fun x : S(d) ↦ singRegDensity d m x₀ x ^ m) = fun x : S(d) ↦
        (1 - inner ℝ (x₀ : E(d)) (x : E(d))) ^ (m / (m - 1)) / (Metric.unitSphereArea d * I₀) ^ m
      from funext fun x ↦ by
      have hnn : 0 ≤ 1 - inner ℝ (x₀ : E(d)) (x : E(d)) := by
        linarith [(abs_le.mp (abs_inner_le_one_sphere x₀ x)).2]
      rw [singRegDensity_def, Real.div_rpow (Real.rpow_nonneg hnn _) hZ.le,
        ← Real.rpow_mul hnn, one_div_mul_eq_div],
    integral_div, integral_comp_inner_toSphere hd x₀ (φ := fun t ↦ (1 - t) ^ (m / (m - 1)))
      ((intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff hd).mpr (by linarith)),
    (div_eq_iff hI₀.ne').mp (integral_one_sub_cos_rpow_mul_sin_pow_succ_div hd hm),
    ← mul_left_comm, mul_div_assoc, Real.rpow_sub hZ, Real.rpow_one]

/-- Exact derivative of `t ↦ E[μ_t]` with respect to `α ∈ (0, 1)` for `0 < m < 1`
(`\eqref{eqn:EL-alpha}`). -/
theorem hasDerivAt_energy_mixedSphereMeasure_aligned {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ)
    {α : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hα₀ : 0 < α) (hα₁ : α < 1) (x₀ : S(d)) {ρ : S(d) → ℝ}
    (hρ : IsSphereProbDensity d ρ)
    (halign : densityBarycenter d ρ = ‖densityBarycenter d ρ‖ • (x₀ : E(d))) :
    HasDerivAt (fun t : ℝ ↦ sphereFastDiffusionEnergy d m κ (mixedSphereMeasure d t x₀ ρ))
      (m * (1 - α) ^ (m - 1) / (1 - m) * (∫ x, ρ x ^ m ∂dS(d)) -
        κ * (1 - ‖densityBarycenter d ρ‖) * (α + (1 - α) * ‖densityBarycenter d ρ‖)) α := by
  obtain ⟨hρ_nn, hρ_int, _⟩ := (isSphereProbDensity_iff d).mp hρ
  have hρm : Integrable (fun x ↦ ρ x ^ m) dS(d) :=
    integrable_rpow_of_integrable_nonneg hρ_nn hρ_int hm₀ hm₁
  set I := ∫ x, ρ x ^ m ∂dS(d); set r := ‖densityBarycenter d ρ‖
  have h0 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ m) (-(m * (1 - α) ^ (m - 1))) α :=
    ((Real.hasDerivAt_rpow_const (p := m) (Or.inl (sub_pos.mpr hα₁).ne')).comp α
      ((hasDerivAt_id α).const_sub (1 : ℝ))).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ ∫ x, (1 - t) ^ m * ρ x ^ m ∂dS(d))
      (-(m * (1 - α) ^ (m - 1)) * I) α := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hasDerivAt_iff_tendsto_slope.mp h0).mul_const I).congr'
      (Eventually.of_forall fun t ↦ ?_)
    simp only [slope_def_field]
    rw [← integral_sub (hρm.const_mul _) (hρm.const_mul _)]
    simp_rw [← sub_mul]
    rw [integral_const_mul, mul_div_right_comm]
  have h2 : HasDerivAt (fun t : ℝ ↦ t + (1 - t) * r) (1 - r) α :=
    ((hasDerivAt_id α).add (((hasDerivAt_id α).const_sub 1).mul_const r)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 / (m - 1) * (∫ x, (1 - t) ^ m * ρ x ^ m ∂dS(d)) -
      κ / 2 * (t + (1 - t) * r) ^ 2 + κ / 2)
      (m * (1 - α) ^ (m - 1) / (1 - m) * I - κ * (1 - r) * (α + (1 - α) * r)) α := by
    refine (((h1.const_mul (1 / (m - 1))).sub
      ((h2.pow 2).const_mul (κ / 2))).add_const (κ / 2)).congr_deriv ?_
    norm_num; field_simp [sub_ne_zero.mpr hm₁.ne, sub_ne_zero.mpr hm₁.ne.symm]; ring
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hα₀ hα₁] with t ht
  rw [sphereFastDiffusionEnergy_mixedSphereMeasure_aligned hd m κ ht.1.le ht.2.le x₀ hρ halign]
  ring

/-- Integrated Euler–Lagrange identity (`\eqref{eqn:EL-int}`). -/
theorem eulerLagrange_mixed_int {d : ℕ} {m κ α lam : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hα₁ : α < 1)
    {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) (hr : 0 < ‖densityBarycenter d ρ‖)
    (hel : ∀ᵐ x ∂dS(d), m / (m - 1) * (1 - α) ^ m * ρ x ^ (m - 1) -
      κ * (1 - α) * inner ℝ (densityBarycenter d ρ) (x : E(d)) *
        (α / ‖densityBarycenter d ρ‖ + (1 - α)) = lam) :
    m * (1 - α) ^ (m - 1) / (1 - m) * (∫ x, ρ x ^ m ∂dS(d)) +
      κ * ‖densityBarycenter d ρ‖ * (α + (1 - α) * ‖densityBarycenter d ρ‖) = lam / (α - 1) := by
  obtain ⟨hρ_nn, hρ_int, hρ_mass⟩ := (isSphereProbDensity_iff d).mp hρ
  have hint_in : Integrable (fun x : S(d) ↦ inner ℝ (densityBarycenter d ρ) (x : E(d)) * ρ x)
      dS(d) := ((innerSL ℝ (densityBarycenter d ρ)).integrable_comp
        (integrable_smul_coe hρ_int)).congr (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  have hint_eq : ∫ x : S(d), (m * (1 - α) ^ (m - 1) / (1 - m) * ρ x ^ m +
        κ * (α / ‖densityBarycenter d ρ‖ + (1 - α)) *
          (inner ℝ (densityBarycenter d ρ) (x : E(d)) * ρ x)) ∂dS(d) =
      ∫ x : S(d), (lam / (α - 1)) * ρ x ∂dS(d) := integral_congr_ae <| by
    filter_upwards [hel, hρ_nn] with x hx hnn
    have hρm : ρ x ^ (m - 1) * ρ x = ρ x ^ m := hnn.eq_or_lt.elim
      (fun h0 ↦ by rw [← h0, mul_zero, Real.zero_rpow hm₀.ne'])
      (fun hp ↦ by rw [← Real.rpow_add_one hp.ne', sub_add_cancel])
    have hmul := congrArg (· * (ρ x / (α - 1))) hx
    rw [sub_mul, show (1 - α) ^ m = (1 - α) ^ (m - 1) * (1 - α) by
        rw [← Real.rpow_add_one (sub_pos.mpr hα₁).ne', sub_add_cancel],
      show m / (m - 1) * ((1 - α) ^ (m - 1) * (1 - α)) * ρ x ^ (m - 1) * (ρ x / (α - 1)) =
        m * (1 - α) ^ (m - 1) / (1 - m) * ρ x ^ m by
        rw [← hρm]; field_simp [sub_ne_zero.mpr hm₁.ne, sub_ne_zero.mpr hm₁.ne',
          sub_ne_zero.mpr hα₁.ne]; ring] at hmul
    rw [show lam / (α - 1) * ρ x = lam * (ρ x / (α - 1)) by ring, ← hmul]
    field_simp [sub_ne_zero.mpr hα₁.ne, hr.ne']; ring
  have hinner : ∫ x : S(d), inner ℝ (densityBarycenter d ρ) (x : E(d)) * ρ x ∂dS(d) =
      ‖densityBarycenter d ρ‖ ^ 2 := by
    simpa [← densityBarycenter_def, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
      using (innerSL ℝ (densityBarycenter d ρ)).integral_comp_comm (integrable_smul_coe hρ_int)
  rw [integral_add ((integrable_rpow_of_integrable_nonneg hρ_nn hρ_int hm₀ hm₁).const_mul _)
      (hint_in.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    hρ_mass, mul_one, hinner] at hint_eq
  rw [← hint_eq]; field_simp [hr.ne']

/-- Lagrange-multiplier relation (`\eqref{eqn:lambda-kappa}`). -/
theorem eulerLagrange_mixed_lambda_kappa {m κ α lam I r : ℝ} (hα₁ : α < 1)
    (hel_α : m * (1 - α) ^ (m - 1) / (1 - m) * I - κ * (1 - r) * (α + (1 - α) * r) = 0)
    (hel_int : m * (1 - α) ^ (m - 1) / (1 - m) * I + κ * r * (α + (1 - α) * r) = lam / (α - 1)) :
    -(lam / (1 - α)) = κ * (α + (1 - α) * r) := by
  rw [show κ * (α + (1 - α) * r) = lam / (α - 1) by linarith]
  field_simp [sub_ne_zero.mpr hα₁.ne, sub_ne_zero.mpr hα₁.ne']; ring

/-- Solving `\eqref{eqn:EL-rho}` with `\eqref{eqn:lambda-kappa}` yields `\eqref{eqn:equil-fsmu}`. -/
theorem eulerLagrange_mixed_density_eq {d : ℕ} {m κ α lam r : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hα₁ : α < 1) (hlam : -(lam / (1 - α)) = κ * (α + (1 - α) * r)) (hlam_neg : 0 < -lam)
    {x₀ x : S(d)} {val : ℝ} (hval : 0 < val)
    (hel : m / (m - 1) * (1 - α) ^ m * val ^ (m - 1) -
      κ * (1 - α) * inner ℝ (x₀ : E(d)) (x : E(d)) * (α + (1 - α) * r) = lam) :
    val = (m * (1 - α) ^ m / (1 - m)) ^ (1 / (1 - m)) * (-lam) ^ (1 / (m - 1)) *
      (1 - inner ℝ (x₀ : E(d)) (x : E(d))) ^ (1 / (m - 1)) := by
  have hprod : κ * (1 - α) * (α + (1 - α) * r) = -lam := by
    linarith [(eq_div_iff (sub_pos.mpr hα₁).ne').mp (neg_eq_iff_eq_neg.mp hlam).symm]
  have hnn : 0 ≤ 1 - inner ℝ (x₀ : E(d)) (x : E(d)) := by
    linarith [(abs_le.mp (abs_inner_le_one_sphere x₀ x)).2]
  rw [mul_assoc, ← Real.mul_rpow hlam_neg.le hnn]
  exact solve_rpow_sub_one hm₁ (div_pos (mul_pos hm₀ (Real.rpow_pos_of_pos (sub_pos.mpr hα₁) _))
      (by linarith)) (mul_nonneg hlam_neg.le hnn) hval (by
    rw [show -(m * (1 - α) ^ m / (1 - m)) = m / (m - 1) * (1 - α) ^ m by
      field_simp [sub_ne_zero.mpr hm₁.ne, sub_ne_zero.mpr hm₁.ne']; ring]; nlinarith [hprod])

/-- Equivalence between `\eqref{eqn:lambda-kappa}` + `\eqref{eqn:mlambda}` and
`\eqref{eqn:find-alpha}`. -/
theorem singRegDensity_alphaEq {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ) {α : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (hα₁ : α < 1) :
    (∃ lam : ℝ, 0 < -lam ∧ -(lam / (1 - α)) = κ * (α + (1 - α) * sBar d m) ∧
      (-lam) ^ (1 / (m - 1)) = (1 / Metric.unitSphereArea d) *
        (m * (1 - α) ^ m / (1 - m)) ^ (1 / (m - 1)) * (1 / ∫ θ in (0 : ℝ)..Real.pi,
          (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1))) ↔
      κ * (α + (1 - α) * sBar d m) = Metric.unitSphereArea d ^ (1 - m) *
        (m * (1 - α) ^ (m - 1) / (1 - m)) * (∫ θ in (0 : ℝ)..Real.pi,
          (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) ^ (1 - m) := by
  have hm1 := m_sub_one_neg hd hm
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  set I₀ := ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hI₀ : 0 < I₀ :=
    integral_one_sub_cos_rpow_mul_sin_pow_pos hd (neg_dim_div_two_lt_inv_sub_one hd hm)
  have hS := Metric.unitSphereArea_pos hd
  have hA : 0 < m * (1 - α) ^ m / (1 - m) :=
    div_pos (mul_pos hm₀ (Real.rpow_pos_of_pos h1α _)) (by linarith)
  have hαm : (1 - α) ^ (m - 1) * (1 - α) = (1 - α) ^ m := by
    rw [← Real.rpow_add_one h1α.ne', sub_add_cancel]
  refine ⟨fun ⟨lam, hlam_pos, hlk, hml⟩ ↦ ?_, fun hαeq ↦ ?_⟩
  · have hpow := congrArg (· ^ (m - 1)) hml
    rw [rpow_inv_cancel hlam_pos.le hm1.ne,
      rpow_mul₃ (one_div_nonneg.mpr hS.le) (Real.rpow_nonneg hA.le _) (one_div_nonneg.mpr hI₀.le),
      rpow_inv_cancel hA.le hm1.ne, one_div_rpow_neg hS.le, one_div_rpow_neg hI₀.le,
      show -(m - 1) = 1 - m by ring] at hpow
    rw [← hlk, ← neg_div, hpow, ← hαm]; field_simp [h1α.ne']
  · have hneg : -(-(1 - α) * (κ * (α + (1 - α) * sBar d m))) =
        Metric.unitSphereArea d ^ (1 - m) * (m * (1 - α) ^ m / (1 - m)) * I₀ ^ (1 - m) := by
      rw [neg_mul, neg_neg, hαeq, ← hαm]; ring
    refine ⟨-(1 - α) * (κ * (α + (1 - α) * sBar d m)), by rw [hneg]; positivity,
      by field_simp [h1α.ne'], ?_⟩
    rw [hneg, rpow_mul₃ (Real.rpow_nonneg hS.le _) hA.le (Real.rpow_nonneg hI₀.le _),
      ← Real.rpow_mul hS.le, ← Real.rpow_mul hI₀.le,
      show (1 - m) * (1 / (m - 1)) = -1 by field_simp [hm1.ne]; ring,
      Real.rpow_neg_one, Real.rpow_neg_one]; simp only [one_div]

/-- At any `α < 1` solving `\eqref{eqn:find-alpha}`, `singRegDensity d m x₀` satisfies
`\eqref{eqn:EL-rho}` at every `x ≠ x₀` with `λ = -(1 - α) κ (α + (1 - α) s̄)`. -/
theorem singRegDensity_eulerLagrange_rho {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα₁ : α < 1)
    (hαeq : κ * (α + (1 - α) * sBar d m) = Metric.unitSphereArea d ^ (1 - m) *
      (m * (1 - α) ^ (m - 1) / (1 - m)) * (∫ θ in (0 : ℝ)..Real.pi,
        (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) ^ (1 - m))
    {x₀ x : S(d)} (hx : x ≠ x₀) :
    m / (m - 1) * (1 - α) ^ m * singRegDensity d m x₀ x ^ (m - 1) -
      κ * (1 - α) * inner ℝ (densityBarycenter d (singRegDensity d m x₀)) (x : E(d)) *
        (α / ‖densityBarycenter d (singRegDensity d m x₀)‖ + (1 - α)) =
      -(1 - α) * κ * (α + (1 - α) * sBar d m) := by
  have hm1 := m_sub_one_neg hd hm
  set I₀ := ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hI₀ : 0 < I₀ :=
    integral_one_sub_cos_rpow_mul_sin_pow_pos hd (neg_dim_div_two_lt_inv_sub_one hd hm)
  have hS := Metric.unitSphereArea_pos hd
  have hsub : 0 < 1 - inner ℝ (x₀ : E(d)) (x : E(d)) := by
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hx)))
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x₀, real_inner_comm] at hsq
    linarith
  rw [singRegDensity_def, Real.div_rpow (Real.rpow_nonneg hsub.le _) (mul_pos hS hI₀).le,
    rpow_inv_cancel hsub.le hm1.ne, div_eq_mul_inv (1 - inner ℝ (x₀ : E(d)) (x : E(d))),
    ← Real.rpow_neg (mul_pos hS hI₀).le, show -(m - 1) = 1 - m by ring, Real.mul_rpow hS.le hI₀.le,
    norm_densityBarycenter_singRegDensity hd hm x₀, densityBarycenter_singRegDensity hd hm x₀,
    real_inner_smul_left, show (1 - α) ^ m = (1 - α) * (1 - α) ^ (m - 1) by
      rw [mul_comm, ← Real.rpow_add_one (sub_pos.mpr hα₁).ne', sub_add_cancel],
    show κ * (1 - α) * (sBar d m * inner ℝ (x₀ : E(d)) (x : E(d))) * (α / sBar d m + (1 - α)) =
      (1 - α) * (κ * (α + (1 - α) * sBar d m)) * inner ℝ (x₀ : E(d)) (x : E(d)) by
      field_simp [(sBar_pos hd hm).ne'], mul_assoc (-(1 - α)), hαeq]
  field_simp [hm1.ne, (by linarith : 1 - m ≠ 0)]; ring

/-- At any `α` solving `\eqref{eqn:find-alpha}`, `singRegDensity d m x₀` satisfies
`\eqref{eqn:EL-alpha}`. -/
theorem singRegDensity_eulerLagrange_alpha {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ))
    (hαeq : κ * (α + (1 - α) * sBar d m) = Metric.unitSphereArea d ^ (1 - m) *
      (m * (1 - α) ^ (m - 1) / (1 - m)) * (∫ θ in (0 : ℝ)..Real.pi,
        (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) ^ (1 - m))
    (x₀ : S(d)) :
    m * (1 - α) ^ (m - 1) / (1 - m) * (∫ x, singRegDensity d m x₀ x ^ m ∂dS(d)) -
      κ * (1 - ‖densityBarycenter d (singRegDensity d m x₀)‖) *
        (α + (1 - α) * ‖densityBarycenter d (singRegDensity d m x₀)‖) = 0 := by
  rw [integral_singRegDensity_rpow hd hm x₀, norm_densityBarycenter_singRegDensity hd hm x₀,
    Real.mul_rpow (Metric.unitSphereArea_pos hd).le
      (integral_one_sub_cos_rpow_mul_sin_pow_pos hd (neg_dim_div_two_lt_inv_sub_one hd hm)).le,
    mul_assoc κ, mul_left_comm κ (1 - sBar d m), hαeq]; ring

/-- Stationarity of `t ↦ E[μ_t]` wrt `α` at any `α ∈ (0, 1)` solving `\eqref{eqn:find-alpha}`
for `0 < m < 1 - 2 / d`. -/
theorem hasDerivAt_energy_mixedSphereMeasure_singRegDensity_zero {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hαeq : κ * (α + (1 - α) * sBar d m) = Metric.unitSphereArea d ^ (1 - m) *
      (m * (1 - α) ^ (m - 1) / (1 - m)) * (∫ θ in (0 : ℝ)..Real.pi,
        (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) ^ (1 - m))
    (x₀ : S(d)) :
    HasDerivAt (fun t : ℝ ↦
      sphereFastDiffusionEnergy d m κ (mixedSphereMeasure d t x₀ (singRegDensity d m x₀))) 0 α := by
  simpa only [singRegDensity_eulerLagrange_alpha hd hm hαeq x₀] using
    hasDerivAt_energy_mixedSphereMeasure_aligned hd κ hm₀ (sub_lt_zero.mp (m_sub_one_neg hd hm))
      hα₀ hα₁ x₀ (isSphereProbDensity_singRegDensity hd hm x₀) (by
        rw [norm_densityBarycenter_singRegDensity hd hm x₀, densityBarycenter_singRegDensity hd hm])

end Papers.arxiv_2512_18358

end
