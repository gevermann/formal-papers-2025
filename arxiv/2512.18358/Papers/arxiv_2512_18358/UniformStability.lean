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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_18358.Energy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Stability of the Uniform Distribution on the Unit Sphere

This module formalizes Section 2.3 of `arXiv:2512.18358v1`: the uniform probability density
`ρ_uni`, Lagrange multiplier `λ_uni`, and critical interaction strength `κ₁` (`eqn:rho-uni`,
`eqn:lambda-uni`, `eqn:kappa1`), the sharp Rayleigh-quotient infimum on zero-mean `L²(S^d)`
(`lem:minF`, `eqn:calF`), first and second variations under absolutely continuous perturbations
together with stability/instability across `κ₁` (`prop:stab-unif`, `eqn:d1Eeps`–`eqn:d2Eeps0`),
and strict energy increase under singular perturbations (`eqn:mueps-gen`, `eqn:dEmueps`).

## Main declarations

* `Papers.arxiv_2512_18358.uniformDensity`, `Papers.arxiv_2512_18358.lambdaUni`,
  `Papers.arxiv_2512_18358.kappa1`: uniform density `|S^d|⁻¹`, multiplier `λ_uni`, and first
  bifurcation threshold `κ₁ = m (d + 1) / |S^d|^{m - 1}`.
* `Papers.arxiv_2512_18358.zeroMeanL2Sphere`, `Papers.arxiv_2512_18358.calFFunctional`,
  `Papers.arxiv_2512_18358.calFFunctional_ge`, `Papers.arxiv_2512_18358.sInf_calFFunctional_eq`:
  Lemma 2.4 (`lem:minF`) sharp lower bound and infimum `(d + 1) / |S^d|`.
* `Papers.arxiv_2512_18358.acSecondVar`, `Papers.arxiv_2512_18358.hasDerivAt_acEnergy_zero`,
  `Papers.arxiv_2512_18358.hasDerivAt_deriv_acEnergy_zero`,
  `Papers.arxiv_2512_18358.acSecondVar_nonneg_iff_le_kappa1`,
  `Papers.arxiv_2512_18358.exists_acPerturb_energy_lt_of_kappa1_lt`: Proposition 2.1 Case i
  (absolutely continuous perturbations).
* `Papers.arxiv_2512_18358.hasDerivWithinAt_singularPerturb_energy`,
  `Papers.arxiv_2512_18358.derivWithin_singularPerturb_energy_pos`: Proposition 2.1 Case ii
  (strictly positive right-derivative under singular perturbations for all `κ`).

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  - `\label{eqn:rho-uni}`, `\label{eqn:kappa1}`: `uniformDensity`,
    `lambdaUni`, `uniformDensity_eulerLagrange`, `kappa1`.
  - `\label{eqn:calF}`, `\label{lem:minF}`: `zeroMeanL2Sphere`, `calFFunctional`,
    `calFFunctional_ge`, `sInf_calFFunctional_eq`.
  - `\label{prop:stab-unif}`, `\label{eqn:dEmueps}`: `acSecondVar`, `hasDerivAt_acEnergy_ball`,
    `hasDerivAt_acEnergy_zero`, `hasDerivAt_deriv_acEnergy_ball`, `hasDerivAt_deriv_acEnergy_zero`,
    `acSecondVar_nonneg_iff_le_kappa1`, `exists_acPerturb_energy_lt_of_kappa1_lt`,
    `hasDerivWithinAt_singularPerturb_energy`, `derivWithin_singularPerturb_energy_pos`.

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

/-! ### Uniform distribution, Lagrange multiplier, and critical strength `κ₁` -/

section UniformDistribution

/-- Constant uniform probability density `ρ_uni(x) = |S^d|⁻¹` on the unit sphere `S^d`. -/
def uniformDensity (d : ℕ) (_ : S(d)) : ℝ := (TauCeti.roundSphereVolume d)⁻¹

theorem uniformDensity_def (d : ℕ) (x : S(d)) :
    uniformDensity d x = (TauCeti.roundSphereVolume d)⁻¹ := by rfl

/-- The uniform density `ρ_uni` is a probability density on `S^d`. -/
theorem isSphereProbDensity_uniformDensity (d : ℕ) : IsSphereProbDensity d (uniformDensity d) :=
  isSphereProbDensity_unif d

@[simp, grind =]
theorem acSphereMeasure_uniformDensity (d : ℕ) :
    acSphereMeasure d (uniformDensity d) = TauCeti.Probability.uniformSphereMeasure E(d) :=
  (uniformSphereMeasure_eq_acSphereMeasure d).symm

@[simp, grind =]
theorem densityBarycenter_uniformDensity (d : ℕ) : densityBarycenter d (uniformDensity d) = 0 :=
  densityBarycenter_unif d

/-- Euler--Lagrange multiplier `λ_uni = (m / (m - 1)) |S^d|^{1 - m}` of the uniform state. -/
def lambdaUni (d : ℕ) (m : ℝ) : ℝ := (m / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m)

theorem lambdaUni_def (d : ℕ) (m : ℝ) :
    lambdaUni d m = (m / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) := by rfl

/-- The uniform density satisfies the Euler--Lagrange equation with multiplier `lambdaUni d m`. -/
theorem uniformDensity_eulerLagrange (d : ℕ) (m : ℝ) (x : S(d)) :
    m / (m - 1) * uniformDensity d x ^ (m - 1) = lambdaUni d m := by
  have hV := TauCeti.roundSphereVolume_pos d
  rw [uniformDensity_def, lambdaUni_def, Real.inv_rpow hV.le, ← Real.rpow_neg hV.le]; congr 2; ring

/-- Critical interaction strength `κ₁ = m (d + 1) / |S^d|^{m - 1}` for stability of `ρ_uni`. -/
def kappa1 (d : ℕ) (m : ℝ) : ℝ := m * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ^ (m - 1)

theorem kappa1_def (d : ℕ) (m : ℝ) :
    kappa1 d m = m * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ^ (m - 1) := by rfl

/-- For `0 < m`, the critical interaction strength `kappa1 d m` is strictly positive. -/
theorem kappa1_pos (d : ℕ) {m : ℝ} (hm₀ : 0 < m) : 0 < kappa1 d m :=
  div_pos (mul_pos hm₀ (by positivity)) (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _)

end UniformDistribution

/-! ### Sharp Rayleigh-quotient infimum on zero-mean `L^2(S^d)` functions -/

section RayleighQuotient

/-- Admissible class `A` of square-integrable zero-mean perturbations on `S^d`. -/
def zeroMeanL2Sphere (d : ℕ) : Set (S(d) → ℝ) :=
  {ψ | MemLp ψ 2 dS(d) ∧ ∫ x, ψ x ∂dS(d) = 0}

theorem zeroMeanL2Sphere_def (d : ℕ) :
    zeroMeanL2Sphere d = {ψ | MemLp ψ 2 dS(d) ∧ ∫ x, ψ x ∂dS(d) = 0} := by rfl

@[grind =]
theorem mem_zeroMeanL2Sphere_iff (d : ℕ) {ψ : S(d) → ℝ} :
    ψ ∈ zeroMeanL2Sphere d ↔ MemLp ψ 2 dS(d) ∧ ∫ x, ψ x ∂dS(d) = 0 := Iff.rfl

/-- Characterization of `zeroMeanL2Sphere d` via a.e. strong measurability, square-integrability,
and vanishing mean. -/
theorem mem_zeroMeanL2Sphere_iff_aestronglyMeasurable (d : ℕ) {ψ : S(d) → ℝ} :
    ψ ∈ zeroMeanL2Sphere d ↔
      AEStronglyMeasurable ψ dS(d) ∧ Integrable (fun x ↦ ψ x ^ 2) dS(d) ∧
        ∫ x, ψ x ∂dS(d) = 0 :=
  ⟨fun h ↦ ⟨h.1.aestronglyMeasurable, h.1.integrable_sq, h.2⟩,
    fun ⟨hm, hsq, h0⟩ ↦ (mem_zeroMeanL2Sphere_iff d).mpr
      ⟨(memLp_two_iff_integrable_sq hm).mpr hsq, h0⟩⟩

/-- Rayleigh-quotient functional `F[ψ] = (∫ ψ^2 dS) / ‖∫ x ψ(x) dS‖^2` on `S^d`. -/
def calFFunctional (d : ℕ) (ψ : S(d) → ℝ) : ℝ :=
  (∫ x, ψ x ^ 2 ∂dS(d)) / ‖∫ x, ψ x • (x : E(d)) ∂dS(d)‖ ^ 2

theorem calFFunctional_def (d : ℕ) (ψ : S(d) → ℝ) :
    calFFunctional d ψ = (∫ x, ψ x ^ 2 ∂dS(d)) / ‖∫ x, ψ x • (x : E(d)) ∂dS(d)‖ ^ 2 := by rfl

/-- Second-moment identity `∫_{S^d} ⟪u, x⟫ ⟪v, x⟫ dS(x) = |S^d| ⟪u, v⟫ / (d + 1)`. -/
theorem integral_inner_mul_inner_toSphere (d : ℕ) (u v : E(d)) :
    ∫ x : S(d), inner ℝ u (x : E(d)) * inner ℝ v (x : E(d)) ∂dS(d) =
      TauCeti.roundSphereVolume d * inner ℝ u v / ((d : ℝ) + 1) := by
  have hV := TauCeti.roundSphereVolume_pos d
  have h := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure u v
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    toSphere_univ_eq_ofReal_vol, ENNReal.toReal_inv, ENNReal.toReal_ofReal hV.le, smul_eq_mul,
    finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one] at h
  have hm := congrArg (TauCeti.roundSphereVolume d * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at hm; exact hm.trans (by ring)

private lemma abs_inner_le_sphere {d : ℕ} (u : E(d)) (x : S(d)) : |inner ℝ u (x : E(d))| ≤ ‖u‖ := by
  simpa [norm_eq_of_mem_sphere x] using abs_real_inner_le_norm u (x : E(d))

/-- Barycenter of the linear spherical harmonic `x ↦ ⟪u, x⟫` on `S^d`. -/
theorem densityBarycenter_inner (d : ℕ) (u : E(d)) :
    densityBarycenter d (fun x ↦ inner ℝ u (x : E(d))) =
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) • u := by
  have hint : Integrable (fun x : S(d) ↦ inner ℝ u (x : E(d)) • (x : E(d))) dS(d) :=
    Integrable.of_bound ((((innerSL ℝ u).continuous.comp continuous_subtype_val).smul
      continuous_subtype_val).aestronglyMeasurable) ‖u‖ (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x, mul_one]
        exact abs_inner_le_sphere u x)
  refine ext_inner_left ℝ fun v ↦ ?_; rw [densityBarycenter_def]
  change (innerSL ℝ v) (∫ x : S(d), inner ℝ u (x : E(d)) • (x : E(d)) ∂dS(d)) = _
  rw [← (innerSL ℝ v).integral_comp_comm hint,
    show (fun x : S(d) ↦ (innerSL ℝ v) (inner ℝ u (x : E(d)) • (x : E(d)))) =
      fun x : S(d) ↦ inner ℝ u (x : E(d)) * inner ℝ v (x : E(d)) by ext x; simp,
    integral_inner_mul_inner_toSphere, real_inner_smul_right, real_inner_comm u v]; ring

/-- Every linear function `x ↦ ⟪u, x⟫` belongs to `zeroMeanL2Sphere d`. -/
theorem inner_mem_zeroMeanL2Sphere (d : ℕ) (u : E(d)) :
    (fun x : S(d) ↦ inner ℝ u (x : E(d))) ∈ zeroMeanL2Sphere d := by
  have hmeas : AEStronglyMeasurable (fun x : S(d) ↦ inner ℝ u (x : E(d))) dS(d) :=
    ((innerSL ℝ u).continuous.comp continuous_subtype_val).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr
    (Integrable.of_bound (hmeas.pow 2) (‖u‖ ^ 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_inner_le_sphere u x, abs_nonneg (inner ℝ u (x : E(d)))])), ?_⟩
  have hcoe : ∫ x : S(d), (x : E(d)) ∂dS(d) = 0 := by
    have h := densityBarycenter_unif d; rw [densityBarycenter_def, integral_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (TauCeti.roundSphereVolume_pos d).ne')
  change ∫ x : S(d), (innerSL ℝ u) (x : E(d)) ∂dS(d) = 0
  rw [(innerSL ℝ u).integral_comp_comm (integrable_coe_sphere d dS(d)), hcoe, map_zero]

private def firstCoordMode (d : ℕ) (x : S(d)) : ℝ :=
  inner ℝ (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) (x : E(d))

private lemma firstCoordMode_props (d : ℕ) :
    firstCoordMode d ∈ zeroMeanL2Sphere d ∧ (∀ x, |firstCoordMode d x| ≤ 1) ∧
    (∫ x, firstCoordMode d x ^ 2 ∂dS(d) = TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) ∧
    ‖∫ x, firstCoordMode d x • (x : E(d)) ∂dS(d)‖ =
      TauCeti.roundSphereVolume d / ((d : ℝ) + 1) := by
  have hV := TauCeti.roundSphereVolume_pos d; have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set e₀ : E(d) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨inner_mem_zeroMeanL2Sphere d e₀, fun x ↦ he₀ ▸ abs_inner_le_sphere e₀ x,
    by simpa only [sq, firstCoordMode, e₀, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one] using
      integral_inner_mul_inner_toSphere d e₀ e₀, ?_⟩
  rw [← densityBarycenter_def]; change ‖densityBarycenter d (fun x ↦ inner ℝ e₀ (x : E(d)))‖ = _
  rw [densityBarycenter_inner, norm_smul, Real.norm_of_nonneg (div_pos hV hd1).le, he₀, mul_one]

/-- Sharp lower bound `(d + 1) / |S^d| ≤ F[ψ]` for every `ψ ∈ A` with nonzero barycenter. -/
theorem calFFunctional_ge (d : ℕ) {ψ : S(d) → ℝ} (hψ : ψ ∈ zeroMeanL2Sphere d)
    (hc : ∫ x, ψ x • (x : E(d)) ∂dS(d) ≠ 0) :
    ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ≤ calFFunctional d ψ := by
  have hV := TauCeti.roundSphereVolume_pos d; have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set c : E(d) := ∫ x, ψ x • (x : E(d)) ∂dS(d); have hc_p : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsm : Integrable (fun x : S(d) ↦ ψ x • (x : E(d))) dS(d) :=
    by_contra fun h ↦ hc (integral_undef h)
  let g : S(d) → ℝ := fun x ↦ inner ℝ c (x : E(d))
  have hψgi : Integrable (fun x ↦ ψ x * g x) dS(d) :=
    ((innerSL ℝ c).integrable_comp hsm).congr (Eventually.of_forall fun x ↦ by simp [g])
  have hψge : ∫ x, ψ x * g x ∂dS(d) = ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq c]
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [g])).symm.trans
      ((innerSL ℝ c).integral_comp_comm hsm)
  set B : ℝ := ∫ x, g x ^ 2 ∂dS(d); set t : ℝ := ‖c‖ ^ 2 / B
  have hBe : B = TauCeti.roundSphereVolume d * ‖c‖ ^ 2 / ((d : ℝ) + 1) := by
    simpa only [B, sq, g, real_inner_self_eq_norm_sq] using integral_inner_mul_inner_toSphere d c c
  have hq : 0 ≤ ∫ x, (ψ x - t * g x) ^ 2 ∂dS(d) := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ (ψ x - t * g x) ^ 2) = fun x ↦ (ψ x ^ 2 - 2 * t * (ψ x * g x)) +
      t ^ 2 * g x ^ 2 by ext x; ring,
    integral_add (f := fun x ↦ ψ x ^ 2 - 2 * t * (ψ x * g x)) (g := fun x ↦ t ^ 2 * g x ^ 2)
      (hψ.1.integrable_sq.sub (hψgi.const_mul (2 * t)))
      ((inner_mem_zeroMeanL2Sphere d c).1.integrable_sq.const_mul (t ^ 2)),
    integral_sub hψ.1.integrable_sq (hψgi.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, hψge] at hq
  rw [calFFunctional_def, le_div_iff₀ (sq_pos_of_pos hc_p)]
  have : ((d : ℝ) + 1) / TauCeti.roundSphereVolume d * ‖c‖ ^ 2 = 2 * t * ‖c‖ ^ 2 - t ^ 2 * B := by
    dsimp only [t]; rw [hBe]; field_simp [hV.ne', hd1.ne', hc_p.ne']; ring
  linarith

/-- Sharp infimum `inf_{ψ ∈ A, c_ψ ≠ 0} F[ψ] = (d + 1) / |S^d|`. -/
theorem sInf_calFFunctional_eq (d : ℕ) :
    sInf (calFFunctional d '' {ψ ∈ zeroMeanL2Sphere d | ∫ x, ψ x • (x : E(d)) ∂dS(d) ≠ 0}) =
      ((d : ℝ) + 1) / TauCeti.roundSphereVolume d := by
  have hV := TauCeti.roundSphereVolume_pos d; have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨hmem_A, _, hsq, hnorm⟩ := firstCoordMode_props d
  have hmem : ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ∈
      calFFunctional d '' {ψ ∈ zeroMeanL2Sphere d | ∫ x, ψ x • (x : E(d)) ∂dS(d) ≠ 0} :=
    ⟨firstCoordMode d, ⟨hmem_A, by rw [← norm_pos_iff, hnorm]; exact div_pos hV hd1⟩, by
      rw [calFFunctional_def, hsq, hnorm]; field_simp [hV.ne', hd1.ne']⟩
  have hlb : ∀ y ∈ calFFunctional d '' {ψ ∈ zeroMeanL2Sphere d | ∫ x, ψ x • (x : E(d)) ∂dS(d) ≠ 0},
      ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ≤ y := by
    rintro _ ⟨ψ, ⟨hψ, hc⟩, rfl⟩; exact calFFunctional_ge d hψ hc
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

end RayleighQuotient

/-! ### Stability and instability under absolutely continuous perturbations -/

section AcPerturbations

/-- Quadratic second variation of the energy at the uniform state in direction `ψ`. -/
def acSecondVar (d : ℕ) (m κ : ℝ) (ψ : S(d) → ℝ) : ℝ :=
  m / TauCeti.roundSphereVolume d ^ (m - 2) * (∫ x, ψ x ^ 2 ∂dS(d)) -
    κ * ‖∫ x, ψ x • (x : E(d)) ∂dS(d)‖ ^ 2

theorem acSecondVar_def (d : ℕ) (m κ : ℝ) (ψ : S(d) → ℝ) :
    acSecondVar d m κ ψ = m / TauCeti.roundSphereVolume d ^ (m - 2) * (∫ x, ψ x ^ 2 ∂dS(d)) -
      κ * ‖∫ x, ψ x • (x : E(d)) ∂dS(d)‖ ^ 2 := by rfl

private lemma norm_rpow_mul_le {p c x y b : ℝ} (hp : p ≤ 0) (hc : 0 < c) (hx : c ≤ x)
    (hy : |y| ≤ b) : ‖x ^ p * y‖ ≤ c ^ p * b := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hc.trans_le hx) _)]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hc hx hp) hy (abs_nonneg _)
    (Real.rpow_nonneg hc.le _)

private lemma integrable_of_sq_nonneg {d : ℕ} {B : S(d) → ℝ} (hnn : ∀ᵐ x ∂dS(d), 0 ≤ B x)
    (hsq : Integrable (fun x ↦ B x ^ 2) dS(d)) : Integrable B dS(d) :=
  ((integrable_const (1 : ℝ)).add hsq).mono' ((Real.continuous_sqrt.comp_aestronglyMeasurable
    hsq.1).congr (hnn.mono fun _ hx ↦ Real.sqrt_sq hx))
    (hnn.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx, Pi.add_apply]; nlinarith)

private lemma integrable_rpow_mul {d : ℕ} {p c : ℝ} {ρ f B : S(d) → ℝ} (hp : p ≤ 0) (hc : 0 < c)
    (hρ : ∀ᵐ x ∂dS(d), c ≤ ρ x) (hρm : AEStronglyMeasurable ρ dS(d))
    (hfm : AEStronglyMeasurable f dS(d)) (hle : ∀ᵐ x ∂dS(d), |f x| ≤ B x)
    (hB : Integrable B dS(d)) : Integrable (fun x ↦ ρ x ^ p * f x) dS(d) :=
  (hB.const_mul (c ^ p)).mono' ((hρm.aemeasurable.pow_const p).aestronglyMeasurable.mul hfm)
    (by filter_upwards [hρ, hle] with _ hp' hl'; exact norm_rpow_mul_le hp hc hp' hl')

private lemma ac_bary_and_zero_deriv {d : ℕ} {r ε C : ℝ} {f f' : ℝ → S(d) → ℝ} {B : S(d) → ℝ}
    (hε : ε ∈ ball (0 : ℝ) r) (hC : ∀ t ∈ ball (0 : ℝ) r, ∫ x, f t x ∂dS(d) = C)
    (hfm : ∀ t ∈ ball (0 : ℝ) r, AEStronglyMeasurable (f t) dS(d)) (hfi : Integrable (f ε) dS(d))
    (hf'm : AEStronglyMeasurable (f' ε) dS(d)) (hB : Integrable B dS(d))
    (hd : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, HasDerivAt (fun u ↦ f u x) (f' t x) t)
    (hle : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, |f' t x| ≤ B x) :
    ∫ x, f' ε x ∂dS(d) = 0 ∧
      HasDerivAt (fun t ↦ densityBarycenter d (f t)) (densityBarycenter d (f' ε)) ε := by
  have hnh := isOpen_ball.mem_nhds hε; simp_rw [densityBarycenter_def]
  exact ⟨(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dS(d)) (F' := f') hnh
      (eventually_of_mem hnh hfm) hfi hf'm
      (hle.mono fun _ h t ht ↦ by simpa [Real.norm_eq_abs] using h t ht) hB hd).2.unique
      ((hasDerivAt_const ε C).congr_of_eventuallyEq (eventually_of_mem hnh hC)),
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dS(d))
      (F := fun t x ↦ f t x • (x : E(d))) (F' := fun t x ↦ f' t x • (x : E(d))) hnh
      (eventually_of_mem hnh fun t ht ↦ (hfm t ht).smul continuous_subtype_val.aestronglyMeasurable)
      (hfi.norm.mono' ((hfm ε hε).smul continuous_subtype_val.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one]))
      (hf'm.smul continuous_subtype_val.aestronglyMeasurable) (hle.mono fun x h t ht ↦ by
        rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x, mul_one]; exact h t ht)
      hB (hd.mono fun x h t ht ↦ (h t ht).smul_const (x : E(d)))).2⟩

private lemma acFamily_prob {d : ℕ} {r c : ℝ} {ρ δρ : ℝ → S(d) → ℝ} {B₁ : S(d) → ℝ}
    (hr : 0 < r) (hc : 0 < c) (hρ0 : ρ 0 = uniformDensity d) (hB₁ : Integrable B₁ dS(d))
    (hmass : ∀ ε ∈ ball (0 : ℝ) r, ∫ x, ρ ε x ∂dS(d) = 1)
    (hρ_pos : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, c ≤ ρ ε x)
    (hρ_meas : ∀ ε ∈ ball (0 : ℝ) r, AEStronglyMeasurable (ρ ε) dS(d))
    (hd1 : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (fun t ↦ ρ t x) (δρ ε x) ε)
    (hδρ_le : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, |δρ ε x| ≤ B₁ x) :
    ∀ ε ∈ ball (0 : ℝ) r, IsSphereProbDensity d (ρ ε) := fun ε hε ↦
  (isSphereProbDensity_iff d).mpr ⟨hρ_pos.mono fun _ hx ↦ hc.le.trans (hx ε hε),
    integrable_of_norm_sub_le (hρ_meas ε hε)
      (hρ0 ▸ ((isSphereProbDensity_iff d).mp (isSphereProbDensity_uniformDensity d)).2.1)
      (hB₁.const_mul r) (by
        filter_upwards [hd1, hδρ_le] with x hd hle; rw [norm_sub_rev]
        have hmvt := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht ↦ (hd t ht).hasDerivWithinAt)
          (fun t ht ↦ by simpa [Real.norm_eq_abs] using hle t ht) (mem_ball_self hr) hε
        have : ‖ε - 0‖ ≤ r := by rw [sub_zero]; exact (mem_ball_zero_iff.mp hε).le
        exact hmvt.trans (by nlinarith [(abs_nonneg _).trans (hle 0 (mem_ball_self hr))])),
    hmass ε hε⟩

/-- First variation of the free energy along an AC perturbation family on `ball 0 r`. -/
theorem hasDerivAt_acEnergy_ball {d : ℕ} {m κ r c ε : ℝ} {ρ δρ : ℝ → S(d) → ℝ} {B₁ : S(d) → ℝ}
    (hm₁ : m < 1) (hr : 0 < r) (hc : 0 < c) (hε : ε ∈ ball (0 : ℝ) r)
    (hρ0 : ρ 0 = uniformDensity d) (hmass : ∀ t ∈ ball (0 : ℝ) r, ∫ x, ρ t x ∂dS(d) = 1)
    (hρ_pos : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, c ≤ ρ t x)
    (hρ_meas : ∀ t ∈ ball (0 : ℝ) r, AEStronglyMeasurable (ρ t) dS(d))
    (hδρ_meas : AEStronglyMeasurable (δρ ε) dS(d))
    (hderiv1 : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, HasDerivAt (fun u ↦ ρ u x) (δρ t x) t)
    (hδρ_le : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, |δρ t x| ≤ B₁ x) (hB₁ : Integrable B₁ dS(d)) :
    HasDerivAt (fun t ↦ sphereFastDiffusionEnergy d m κ (acSphereMeasure d (ρ t)))
      (m / (m - 1) * (∫ x, ρ ε x ^ (m - 1) * δρ ε x ∂dS(d)) -
        κ * inner ℝ (densityBarycenter d (ρ ε)) (densityBarycenter d (δρ ε))) ε := by
  have hprob := acFamily_prob hr hc hρ0 hB₁ hmass hρ_pos hρ_meas hderiv1 hδρ_le
  have hnh := isOpen_ball.mem_nhds hε; have hρi := ((isSphereProbDensity_iff d).mp (hprob ε hε)).2.1
  have hbary := (ac_bary_and_zero_deriv hε hmass hρ_meas hρi hδρ_meas hB₁ hderiv1 hδρ_le).2
  have hent := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dS(d))
    (F := fun t x ↦ ρ t x ^ m) (F' := fun t x ↦ m * (ρ t x ^ (m - 1) * δρ t x)) hnh
    (eventually_of_mem hnh fun t ht ↦
      ((hρ_meas t ht).aemeasurable.pow_const m).aestronglyMeasurable)
    ((integrable_rpow_mul (p := m - 1) (by linarith) hc (hρ_pos.mono fun _ h ↦ h ε hε)
      (hρ_meas ε hε) (hρ_meas ε hε) (hρ_pos.mono fun _ h ↦ by
        rw [abs_of_pos (hc.trans_le (h ε hε))]) hρi).congr (hρ_pos.mono fun _ h ↦ by
          dsimp only; rw [← Real.rpow_add_one (hc.trans_le (h ε hε)).ne', sub_add_cancel]))
    ((((hρ_meas ε hε).aemeasurable.pow_const (m - 1)).aestronglyMeasurable.mul
      hδρ_meas).const_mul m)
    (by filter_upwards [hρ_pos, hδρ_le] with _ hpx hle t ht; rw [norm_mul, Real.norm_eq_abs,
          mul_assoc]; exact mul_le_mul_of_nonneg_left
            (norm_rpow_mul_le (by linarith) hc (hpx t ht) (hle t ht)) (abs_nonneg m))
    (hB₁.const_mul (|m| * c ^ (m - 1)))
    (by filter_upwards [hρ_pos, hderiv1] with _ hpx hd t ht; exact ((hd t ht).rpow_const (p := m)
          (Or.inl (hc.trans_le (hpx t ht)).ne')).congr_deriv (by ring))).2
  have hnorm : HasDerivAt (fun t ↦ ‖densityBarycenter d (ρ t)‖ ^ 2)
      (2 * inner ℝ (densityBarycenter d (ρ ε)) (densityBarycenter d (δρ ε))) ε := by
    have h := HasDerivAt.inner ℝ hbary hbary; simp_rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_deriv (by rw [real_inner_comm (densityBarycenter d (δρ ε))]; ring)
  refine (((hent.const_mul (1 / (m - 1))).sub (hnorm.const_mul (κ / 2))).add_const
    (κ / 2)).congr_of_eventuallyEq (eventually_of_mem hnh fun t ht ↦
      sphereFastDiffusionEnergy_acSphereMeasure d m κ (hprob t ht)) |>.congr_deriv ?_
  rw [integral_const_mul]; ring

/-- Criticality of the uniform state under AC perturbations: `d/dε E[ρ_ε] |_{ε = 0} = 0`. -/
theorem hasDerivAt_acEnergy_zero {d : ℕ} {m κ r c : ℝ} {ρ δρ : ℝ → S(d) → ℝ} {B₁ : S(d) → ℝ}
    (hm₁ : m < 1) (hr : 0 < r) (hc : 0 < c) (hρ0 : ρ 0 = uniformDensity d)
    (hmass : ∀ ε ∈ ball (0 : ℝ) r, ∫ x, ρ ε x ∂dS(d) = 1)
    (hρ_pos : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, c ≤ ρ ε x)
    (hρ_meas : ∀ ε ∈ ball (0 : ℝ) r, AEStronglyMeasurable (ρ ε) dS(d))
    (hδρ_meas : AEStronglyMeasurable (δρ 0) dS(d))
    (hderiv1 : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (fun t ↦ ρ t x) (δρ ε x) ε)
    (hδρ_le : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, |δρ ε x| ≤ B₁ x) (hB₁ : Integrable B₁ dS(d)) :
    HasDerivAt (fun ε ↦ sphereFastDiffusionEnergy d m κ (acSphereMeasure d (ρ ε))) 0 0 := by
  have h0 := (ac_bary_and_zero_deriv (mem_ball_self hr) hmass hρ_meas
    (hρ0 ▸ ((isSphereProbDensity_iff d).mp (isSphereProbDensity_uniformDensity d)).2.1)
    hδρ_meas hB₁ hderiv1 hδρ_le).1
  refine (hasDerivAt_acEnergy_ball (κ := κ) hm₁ hr hc (mem_ball_self hr) hρ0 hmass hρ_pos hρ_meas
    hδρ_meas hderiv1 hδρ_le hB₁).congr_deriv ?_
  rw [hρ0, densityBarycenter_uniformDensity, inner_zero_left, mul_zero, sub_zero]
  simp_rw [uniformDensity_def]; rw [integral_const_mul, h0, mul_zero, mul_zero]

/-- Second variation of the free energy along an AC perturbation family on `ball 0 r`. -/
theorem hasDerivAt_deriv_acEnergy_ball {d : ℕ} {m κ r c ε : ℝ} {ρ δρ δ2ρ : ℝ → S(d) → ℝ}
    {B₁ B₂ : S(d) → ℝ} (hm₁ : m < 1) (hr : 0 < r) (hc : 0 < c) (hε : ε ∈ ball (0 : ℝ) r)
    (hρ0 : ρ 0 = uniformDensity d) (hmass : ∀ t ∈ ball (0 : ℝ) r, ∫ x, ρ t x ∂dS(d) = 1)
    (hρ_pos : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, c ≤ ρ t x)
    (hρ_meas : ∀ t ∈ ball (0 : ℝ) r, AEStronglyMeasurable (ρ t) dS(d))
    (hδρ_meas : ∀ t ∈ ball (0 : ℝ) r, AEStronglyMeasurable (δρ t) dS(d))
    (hδ2ρ_meas : AEStronglyMeasurable (δ2ρ ε) dS(d))
    (hderiv1 : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, HasDerivAt (fun u ↦ ρ u x) (δρ t x) t)
    (hderiv2 : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, HasDerivAt (fun u ↦ δρ u x) (δ2ρ t x) t)
    (hδρ_le : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, |δρ t x| ≤ B₁ x)
    (hδ2ρ_le : ∀ᵐ x ∂dS(d), ∀ t ∈ ball (0 : ℝ) r, |δ2ρ t x| ≤ B₂ x)
    (hB₁_sq : Integrable (fun x ↦ B₁ x ^ 2) dS(d)) (hB₂ : Integrable B₂ dS(d)) :
    HasDerivAt (deriv fun t ↦ sphereFastDiffusionEnergy d m κ (acSphereMeasure d (ρ t)))
      (m * (∫ x, ρ ε x ^ (m - 2) * δρ ε x ^ 2 ∂dS(d)) +
        m / (m - 1) * (∫ x, ρ ε x ^ (m - 1) * δ2ρ ε x ∂dS(d)) -
        κ * (‖densityBarycenter d (δρ ε)‖ ^ 2 +
          inner ℝ (densityBarycenter d (ρ ε)) (densityBarycenter d (δ2ρ ε)))) ε := by
  have hB₁ := integrable_of_sq_nonneg
    (hδρ_le.mono fun _ h ↦ (abs_nonneg _).trans (h 0 (mem_ball_self hr))) hB₁_sq
  have hnh := isOpen_ball.mem_nhds hε
  have hprob := acFamily_prob hr hc hρ0 hB₁ hmass hρ_pos hρ_meas hderiv1 hδρ_le
  have haux := fun t ht ↦ ac_bary_and_zero_deriv ht hmass hρ_meas
    ((isSphereProbDensity_iff d).mp (hprob t ht)).2.1 (hδρ_meas t ht) hB₁ hderiv1 hδρ_le
  have ht1 := integrable_rpow_mul (p := m - 2) (f := fun x ↦ δρ ε x ^ 2) (by linarith) hc
    (hρ_pos.mono fun _ h ↦ h ε hε) (hρ_meas ε hε) ((hδρ_meas ε hε).pow 2) (hδρ_le.mono fun x h ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (δρ ε x)]; nlinarith [h ε hε, abs_nonneg (δρ ε x)])
    hB₁_sq
  have ht2 := integrable_rpow_mul (p := m - 1) (by linarith) hc (hρ_pos.mono fun _ h ↦ h ε hε)
    (hρ_meas ε hε) hδ2ρ_meas (hδ2ρ_le.mono fun _ h ↦ h ε hε) hB₂
  have hJ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dS(d))
    (F := fun t x ↦ ρ t x ^ (m - 1) * δρ t x)
    (F' := fun t x ↦ (m - 1) * (ρ t x ^ (m - 2) * δρ t x ^ 2) + ρ t x ^ (m - 1) * δ2ρ t x)
    hnh (eventually_of_mem hnh fun t ht ↦
      (((hρ_meas t ht).aemeasurable.pow_const (m - 1)).aestronglyMeasurable).mul (hδρ_meas t ht))
    (integrable_rpow_mul (p := m - 1) (by linarith) hc (hρ_pos.mono fun _ h ↦ h ε hε)
      (hρ_meas ε hε) (hδρ_meas ε hε) (hδρ_le.mono fun _ h ↦ h ε hε) hB₁)
    ((ht1.1.const_mul (m - 1)).add ht2.1)
    (by filter_upwards [hρ_pos, hδρ_le, hδ2ρ_le] with x hpx hle1 hle2 t ht
        refine (norm_add_le _ _).trans (add_le_add ?_
          (norm_rpow_mul_le (by linarith) hc (hpx t ht) (hle2 t ht)))
        dsimp only; rw [norm_mul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_rpow_mul_le (by linarith) hc (hpx t ht) (by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (δρ t x)]
          nlinarith [hle1 t ht, abs_nonneg (δρ t x)])) (abs_nonneg _))
    ((hB₁_sq.const_mul (|m - 1| * c ^ (m - 2))).add (hB₂.const_mul (c ^ (m - 1))))
    (by filter_upwards [hρ_pos, hderiv1, hderiv2] with _ hpx hd1 hd2 t ht
        have hp := ((hd1 t ht).rpow_const (p := m - 1)
          (Or.inl (hc.trans_le (hpx t ht)).ne')).mul (hd2 t ht)
        rw [show m - 1 - 1 = m - 2 by ring] at hp; exact hp.congr_deriv (by ring))).2.congr_deriv
    (by rw [integral_add (ht1.const_mul (m - 1)) ht2, integral_const_mul])
  have hK := (HasDerivAt.inner ℝ (haux ε hε).2 (ac_bary_and_zero_deriv hε (fun t ht ↦ (haux t ht).1)
    hδρ_meas (hB₁.mono' (hδρ_meas ε hε) (hδρ_le.mono fun _ h ↦ by
      simpa [Real.norm_eq_abs] using h ε hε))
    hδ2ρ_meas hB₂ hderiv2 hδ2ρ_le).2).congr_deriv (by rw [real_inner_self_eq_norm_sq, add_comm])
  refine ((hJ.const_mul (m / (m - 1))).sub (hK.const_mul κ)).congr_of_eventuallyEq
    (eventually_of_mem hnh fun t ht ↦ (hasDerivAt_acEnergy_ball hm₁ hr hc ht hρ0 hmass hρ_pos
      hρ_meas (hδρ_meas t ht) hderiv1 hδρ_le hB₁).deriv) |>.congr_deriv ?_
  have : m - 1 ≠ 0 := by linarith
  field_simp [this]

/-- Exact second derivative of the free energy at the uniform state under AC perturbations:
`d²/dε² E[ρ_ε] |_{ε = 0} = m / |S^d|^{m - 2} ∫ (δρ_0)^2 dS - κ ‖∫ δρ_0 x dS‖^2`. -/
theorem hasDerivAt_deriv_acEnergy_zero {d : ℕ} {m κ r c : ℝ} {ρ δρ δ2ρ : ℝ → S(d) → ℝ}
    {B₁ B₂ : S(d) → ℝ} (hm₁ : m < 1) (hr : 0 < r) (hc : 0 < c) (hρ0 : ρ 0 = uniformDensity d)
    (hmass : ∀ ε ∈ ball (0 : ℝ) r, ∫ x, ρ ε x ∂dS(d) = 1)
    (hρ_pos : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, c ≤ ρ ε x)
    (hρ_meas : ∀ ε ∈ ball (0 : ℝ) r, AEStronglyMeasurable (ρ ε) dS(d))
    (hδρ_meas : ∀ ε ∈ ball (0 : ℝ) r, AEStronglyMeasurable (δρ ε) dS(d))
    (hδ2ρ_meas : AEStronglyMeasurable (δ2ρ 0) dS(d))
    (hderiv1 : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (fun t ↦ ρ t x) (δρ ε x) ε)
    (hderiv2 : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (fun t ↦ δρ t x) (δ2ρ ε x) ε)
    (hδρ_le : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, |δρ ε x| ≤ B₁ x)
    (hδ2ρ_le : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, |δ2ρ ε x| ≤ B₂ x)
    (hB₁_sq : Integrable (fun x ↦ B₁ x ^ 2) dS(d)) (hB₂ : Integrable B₂ dS(d)) :
    HasDerivAt (deriv fun ε ↦ sphereFastDiffusionEnergy d m κ (acSphereMeasure d (ρ ε)))
      (m / TauCeti.roundSphereVolume d ^ (m - 2) * (∫ x, δρ 0 x ^ 2 ∂dS(d)) -
        κ * ‖∫ x, δρ 0 x • (x : E(d)) ∂dS(d)‖ ^ 2) 0 := by
  have hB₁ := integrable_of_sq_nonneg
    (hδρ_le.mono fun _ h ↦ (abs_nonneg _).trans (h 0 (mem_ball_self hr))) hB₁_sq
  have hprob := acFamily_prob hr hc hρ0 hB₁ hmass hρ_pos hρ_meas hderiv1 hδρ_le
  have h02 := (ac_bary_and_zero_deriv (mem_ball_self hr) (fun t ht ↦ (ac_bary_and_zero_deriv ht
      hmass hρ_meas ((isSphereProbDensity_iff d).mp (hprob t ht)).2.1 (hδρ_meas t ht) hB₁ hderiv1
      hδρ_le).1) hδρ_meas (hB₁.mono' (hδρ_meas 0 (mem_ball_self hr)) (hδρ_le.mono fun _ h ↦ by
        simpa [Real.norm_eq_abs] using h 0 (mem_ball_self hr))) hδ2ρ_meas hB₂ hderiv2 hδ2ρ_le).1
  refine (hasDerivAt_deriv_acEnergy_ball (κ := κ) hm₁ hr hc (mem_ball_self hr) hρ0 hmass hρ_pos
    hρ_meas hδρ_meas hδ2ρ_meas hderiv1 hderiv2 hδρ_le hδ2ρ_le hB₁_sq hB₂).congr_deriv ?_
  rw [hρ0, densityBarycenter_uniformDensity, inner_zero_left, add_zero, densityBarycenter_def]
  simp_rw [uniformDensity_def]
  rw [integral_const_mul, integral_const_mul, h02, mul_zero, mul_zero, add_zero,
    Real.inv_rpow (TauCeti.roundSphereVolume_pos d).le, div_eq_mul_inv, mul_assoc]

private lemma acSecondVar_firstCoordMode (d : ℕ) (m κ : ℝ) :
    acSecondVar d m κ (firstCoordMode d) =
      (kappa1 d m - κ) * (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) ^ 2 := by
  have hV := TauCeti.roundSphereVolume_pos d; have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨_, _, hsq, hnorm⟩ := firstCoordMode_props d
  have hVm1 : TauCeti.roundSphereVolume d ^ (m - 2) * TauCeti.roundSphereVolume d =
      TauCeti.roundSphereVolume d ^ (m - 1) := by rw [← Real.rpow_add_one hV.ne']; congr 1; ring
  rw [acSecondVar_def, hsq, hnorm, kappa1_def, ← hVm1]
  field_simp [hV.ne', hd1.ne', (Real.rpow_pos_of_pos hV _).ne']

/-- The second variation at the uniform state is nonnegative on `zeroMeanL2Sphere d` iff
`κ ≤ kappa1 d m`. -/
theorem acSecondVar_nonneg_iff_le_kappa1 (d : ℕ) {m κ : ℝ} (hm₀ : 0 < m) :
    (∀ ψ ∈ zeroMeanL2Sphere d, 0 ≤ acSecondVar d m κ ψ) ↔ κ ≤ kappa1 d m := by
  have hV := TauCeti.roundSphereVolume_pos d; have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hVm2 : 0 < TauCeti.roundSphereVolume d ^ (m - 2) := Real.rpow_pos_of_pos hV _
  refine ⟨fun hnn ↦ ?_, fun hκ ψ hψ ↦ ?_⟩
  · have h0 := hnn _ (firstCoordMode_props d).1
    rw [acSecondVar_firstCoordMode] at h0; nlinarith [sq_pos_of_pos (div_pos hV hd1)]
  · rw [acSecondVar_def]; by_cases hc : ∫ x, ψ x • (x : E(d)) ∂dS(d) = 0
    · rw [hc, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
      exact mul_nonneg (div_pos hm₀ hVm2).le (integral_nonneg fun _ ↦ sq_nonneg _)
    · have hF := calFFunctional_ge d hψ hc
      rw [calFFunctional_def, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hc))] at hF
      have hm := mul_le_mul_of_nonneg_left hF (div_pos hm₀ hVm2).le
      have hVm1 : TauCeti.roundSphereVolume d ^ (m - 2) * TauCeti.roundSphereVolume d =
          TauCeti.roundSphereVolume d ^ (m - 1) := by rw [← Real.rpow_add_one hV.ne']; congr 1; ring
      rw [← mul_assoc, show m / TauCeti.roundSphereVolume d ^ (m - 2) *
          (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) = kappa1 d m by
        rw [kappa1_def, ← hVm1]; field_simp [hV.ne', hVm2.ne']] at hm
      nlinarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖∫ x, ψ x • (x : E(d)) ∂dS(d)‖)]

/-- Nonlinear instability of the uniform distribution when `κ > kappa1 d m`: an absolutely
continuous density has strictly lower free energy than the uniform sphere measure. -/
theorem exists_acPerturb_energy_lt_of_kappa1_lt (d : ℕ) {m κ : ℝ} (hm₁ : m < 1)
    (hκ : kappa1 d m < κ) :
    ∃ ρ : S(d) → ℝ, IsSphereProbDensity d ρ ∧
      sphereFastDiffusionEnergy d m κ (acSphereMeasure d ρ) <
        sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hV := TauCeti.roundSphereVolume_pos d; have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨hmem_A, hψ_le, _, _⟩ := firstCoordMode_props d; let ψ := firstCoordMode d
  have hψm : AEStronglyMeasurable ψ dS(d) := ((innerSL ℝ (EuclideanSpace.single (0 : Fin (d + 1))
    (1 : ℝ))).continuous.comp continuous_subtype_val).aestronglyMeasurable
  let ρ : ℝ → S(d) → ℝ := fun ε x ↦ uniformDensity d x + ε * ψ x
  set r : ℝ := (TauCeti.roundSphereVolume d)⁻¹ / 2; have hr : 0 < r := by positivity
  have hρ0 : ρ 0 = uniformDensity d := by ext x; simp [ρ]
  have hmass : ∀ ε ∈ ball (0 : ℝ) r, ∫ x, ρ ε x ∂dS(d) = 1 := fun ε _ ↦ by
    have hu := (isSphereProbDensity_iff d).mp (isSphereProbDensity_uniformDensity d)
    have hψi := (integrable_const (1 : ℝ)).mono' hψm
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψ_le x)
    dsimp only [ρ]; rw [integral_add hu.2.1 (hψi.const_mul ε), hu.2.2, integral_const_mul,
      hmem_A.2, mul_zero, add_zero]
  have hρ_pos : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, r ≤ ρ ε x := Eventually.of_forall fun x ε hε ↦ by
    have : |ε| < r := by simpa [mem_ball, dist_eq_norm, Real.norm_eq_abs] using hε
    have : -r ≤ ε * ψ x := neg_le_of_abs_le (by
      rw [abs_mul]; nlinarith [hψ_le x, abs_nonneg ε, abs_nonneg (ψ x)])
    dsimp only [ρ]; rw [uniformDensity_def, show (TauCeti.roundSphereVolume d)⁻¹ = 2 * r by
      dsimp only [r]; ring]; linarith
  have hρm : ∀ ε ∈ ball (0 : ℝ) r, AEStronglyMeasurable (ρ ε) dS(d) := fun ε _ ↦
    aestronglyMeasurable_const.add (hψm.const_mul ε)
  have hd1_a : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (fun t ↦ ρ t x) (ψ x) ε :=
    Eventually.of_forall fun x ε _ ↦ ((hasDerivAt_const ε (uniformDensity d x)).add
      ((hasDerivAt_id ε).mul_const (ψ x))).congr_deriv (by simp)
  have hB1 : ∀ᵐ x ∂dS(d), ∀ ε ∈ ball (0 : ℝ) r, |ψ x| ≤ 1 :=
    Eventually.of_forall fun x _ _ ↦ hψ_le x
  let f : ℝ → ℝ := fun ε ↦ sphereFastDiffusionEnergy d m κ (acSphereMeasure d (ρ ε))
  have hf0 := hasDerivAt_acEnergy_zero (κ := κ) hm₁ hr hr hρ0 hmass hρ_pos hρm hψm hd1_a hB1
    (integrable_const 1)
  have hf2 := hasDerivAt_deriv_acEnergy_zero (κ := κ) (δρ := fun _ ↦ ψ) (δ2ρ := fun _ _ ↦ 0) hm₁
    hr hr hρ0 hmass hρ_pos hρm (fun _ _ ↦ hψm) aestronglyMeasurable_const hd1_a
    (Eventually.of_forall fun _ ε _ ↦ hasDerivAt_const ε _) hB1
    (Eventually.of_forall fun _ _ _ ↦ by simp) (integrable_const (1 ^ 2 : ℝ)) (integrable_const 0)
  have hsec : acSecondVar d m κ ψ < 0 := by
    rw [acSecondVar_firstCoordMode]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hκ) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (show ∀ᶠ t in 𝓝[>] (0 : ℝ),
      deriv f t < 0 by
    have ht := hf2.tendsto_slope_zero_right; rw [hf0.deriv, ← acSecondVar_def] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hsec), self_mem_nhdsWithin] with t ht ht0
    simp only [smul_eq_mul, sub_zero, zero_add, inv_mul_eq_div, div_lt_iff₀ ht0] at ht; linarith)
  set ε₀ : ℝ := min (δ / 2) (r / 2); have hε₀ : 0 < ε₀ := lt_min (half_pos hδ_pos) (half_pos hr)
  have hIcc : Icc (0 : ℝ) ε₀ ⊆ ball (0 : ℝ) r := fun t ht ↦ by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  refine ⟨ρ ε₀, acFamily_prob hr hr hρ0 (integrable_const 1) hmass hρ_pos hρm hd1_a hB1 ε₀
    (hIcc (right_mem_Icc.mpr hε₀.le)), ?_⟩
  simpa only [f, hρ0, acSphereMeasure_uniformDensity] using strictAntiOn_of_deriv_neg
    (convex_Icc 0 ε₀) (fun t ht ↦ (hasDerivAt_acEnergy_ball hm₁ hr hr (hIcc ht) hρ0 hmass hρ_pos
      hρm hψm hd1_a hB1 (integrable_const 1)).differentiableAt.continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hδ_sub ⟨ht.1,
      ht.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)⟩)
    (left_mem_Icc.mpr hε₀.le) (right_mem_Icc.mpr hε₀.le) hε₀

end AcPerturbations

/-! ### Energy increase under singular perturbations -/

section SingularPerturbations

private lemma ici_zero_sdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext x; simp [lt_iff_le_and_ne, ne_comm]

private lemma norm_rpow_sub_le {m c₀ a b : ℝ} (hm₁ : m < 1) (hc₀ : 0 < c₀) (ha : c₀ ≤ a)
    (hb : c₀ ≤ b) : ‖b ^ m - a ^ m‖ ≤ |m| * c₀ ^ (m - 1) * ‖b - a‖ :=
  (convex_Ici c₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (hc₀.trans_le ht).ne')).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hc₀.trans_le ht) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hc₀ ht (by linarith)) (abs_nonneg m)) ha hb

private lemma hasDerivWithinAt_Ici_integral_lip {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : ℝ → S(d) → V} {F' : S(d) → V} {bound : S(d) → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hFm : ∀ ε ∈ Ico (0 : ℝ) δ, AEStronglyMeasurable (F ε) dS(d))
    (hF0 : Integrable (F 0) dS(d)) (hbound : Integrable bound dS(d))
    (h_lip : ∀ ε ∈ Ico (0 : ℝ) δ, ∀ᵐ x ∂dS(d), ‖F ε x - F 0 x‖ ≤ bound x * ε)
    (h_diff : ∀ᵐ x ∂dS(d), HasDerivWithinAt (fun ε ↦ F ε x) (F' x) (Ici 0) 0) :
    (∀ ε ∈ Ico (0 : ℝ) δ, Integrable (F ε) dS(d)) ∧ Integrable F' dS(d) ∧
      HasDerivWithinAt (fun ε ↦ ∫ x, F ε x ∂dS(d)) (∫ x, F' x ∂dS(d)) (Ici 0) 0 := by
  have hFi : ∀ ε ∈ Ico (0 : ℝ) δ, Integrable (F ε) dS(d) := fun ε hε ↦
    integrable_of_norm_sub_le (hFm ε hε) hF0 (hbound.norm.const_mul δ) ((h_lip ε hε).mono fun x h ↦
      by rw [norm_sub_rev]; exact h.trans (by simpa [Real.norm_eq_abs, mul_comm] using
        (show bound x * ε ≤ |bound x| * δ by
          nlinarith [le_abs_self (bound x), hε.1, hε.2, abs_nonneg (bound x)])))
  have htend : ∀ᵐ x ∂dS(d), Tendsto (fun ε : ℝ ↦ ε⁻¹ • (F ε x - F 0 x)) (𝓝[>] 0) (𝓝 (F' x)) :=
    h_diff.mono fun x hx ↦ ((hasDerivWithinAt_iff_tendsto_slope.mp hx).mono_left
      (by rw [ici_zero_sdiff])).congr fun ε ↦ by simp [slope_def_module]
  let u : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hu : ∀ n, u n ∈ Ioo (0 : ℝ) δ := fun n ↦
    ⟨div_pos hδ (by positivity), (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hut : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall fun n ↦ (hu n).1)
  have hq : ∀ {t : ℝ} {x : S(d)}, 0 < t → ‖F t x - F 0 x‖ ≤ bound x * t →
      ‖t⁻¹ • (F t x - F 0 x)‖ ≤ ‖bound x‖ := fun {t x} ht hle ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)).trans
      (by rw [show t⁻¹ * (bound x * t) = bound x by field_simp [ht.ne']]; exact le_abs_self _)
  refine ⟨hFi, hbound.norm.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
      ((hFm (u n) (Ioo_subset_Ico_self (hu n))).sub (hFm 0 ⟨le_rfl, hδ⟩)).const_smul (u n)⁻¹)
      (htend.mono fun _ hx ↦ hx.comp hut))
    (by filter_upwards [htend, ae_all_iff.mpr fun n ↦ h_lip (u n) (Ioo_subset_Ico_self (hu n))]
        with _ ht hle; exact le_of_tendsto (ht.comp hut).norm
          (Eventually.of_forall fun n ↦ hq (hu n).1 (hle n))),
    hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  rw [ici_zero_sdiff, tendsto_congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε ↦ by
    simp only [slope_def_module, sub_zero]
    rw [← integral_sub (hFi ε (Ioo_subset_Ico_self hε)) hF0, ← integral_smul])]
  exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖bound x‖)
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε ↦
      ((hFm ε (Ioo_subset_Ico_self hε)).sub (hFm 0 ⟨le_rfl, hδ⟩)).const_smul ε⁻¹)
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε ↦
      (h_lip ε (Ioo_subset_Ico_self hε)).mono fun _ hle ↦ hq hε.1 hle) hbound.norm htend

private lemma energy_convexComb_eq {d : ℕ} {m κ a : ℝ} (ν : Measure S(d)) [IsProbabilityMeasure ν]
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {ρ : S(d) → ℝ} (hρ : IsSphereProbDensity d ρ) :
    sphereFastDiffusionEnergy d m κ
      (ENNReal.ofReal a • ν + ENNReal.ofReal (1 - a) • acSphereMeasure d ρ) =
    1 / (m - 1) * (∫ x, (a * sphereAcDensity d ν x + (1 - a) * ρ x) ^ m ∂dS(d)) -
      κ / 2 * ‖a • sphereBarycenter d ν + (1 - a) • densityBarycenter d ρ‖ ^ 2 + κ / 2 := by
  have hρ' := (isSphereProbDensity_iff d).mp hρ; have hb : 0 ≤ 1 - a := by linarith
  have := isProbabilityMeasure_acSphereMeasure d hρ
  have : IsFiniteMeasure (ENNReal.ofReal a • ν) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (1 - a) • acSphereMeasure d ρ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure
      (ENNReal.ofReal a • ν + ENNReal.ofReal (1 - a) • acSphereMeasure d ρ) := ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add ha0 hb, add_sub_cancel, ENNReal.ofReal_one]⟩
  rw [sphereFastDiffusionEnergy_eq_barycenter_form, sphereBarycenter_add,
    sphereBarycenter_smul d ha0, sphereBarycenter_smul d hb, sphereBarycenter_acSphereMeasure d hρ]
  congr 3; refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_add' (ENNReal.ofReal a • ν)
      (ENNReal.ofReal (1 - a) • acSphereMeasure d ρ) dS(d),
    Measure.rnDeriv_smul_left_of_ne_top' ν dS(d) (r := ENNReal.ofReal a) ENNReal.ofReal_ne_top,
    Measure.rnDeriv_smul_left_of_ne_top' (acSphereMeasure d ρ) dS(d) (r := ENNReal.ofReal (1 - a))
      ENNReal.ofReal_ne_top, Measure.rnDeriv_withDensity₀ dS(d)
      hρ'.2.1.1.aemeasurable.ennreal_ofReal, Measure.rnDeriv_lt_top ν dS(d), hρ'.1]
    with x hadd hsm1 hsm2 hwd hlt hnn
  congr 1; rw [sphereAcDensity_def, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
    acSphereMeasure_def, hwd, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal hnn, sphereAcDensity_def]

/-- Exact right-derivative at `ε = 0+` of the free energy under a general singular-plus-regular
perturbation `μ_ε = α(ε) ν + (1 - α(ε)) ρ_ε dS` of the uniform distribution, for every `κ : ℝ`. -/
theorem hasDerivWithinAt_singularPerturb_energy {d : ℕ} {m κ δα δ c : ℝ} (ν : Measure S(d))
    [IsProbabilityMeasure ν] {α : ℝ → ℝ} {ρ : ℝ → S(d) → ℝ} {δρ B : S(d) → ℝ}
    (hm₁ : m < 1) (hα0 : α 0 = 0) (hα_deriv : HasDerivWithinAt α δα (Ici 0) 0) (hδα : 0 < δα)
    (hδ : 0 < δ) (hc : 0 < c) (hρ0 : ρ 0 = uniformDensity d) (hB_int : Integrable B dS(d))
    (hmass : ∀ ε ∈ Ico (0 : ℝ) δ, ∫ x, ρ ε x ∂dS(d) = 1)
    (hρ_pos : ∀ ε ∈ Ico (0 : ℝ) δ, ∀ᵐ x ∂dS(d), c ≤ ρ ε x)
    (hρ_meas : ∀ ε ∈ Ico (0 : ℝ) δ, AEStronglyMeasurable (ρ ε) dS(d))
    (hρ_lip : ∀ ε ∈ Ico (0 : ℝ) δ, ∀ᵐ x ∂dS(d), |ρ ε x - ρ 0 x| ≤ B x * ε)
    (hρ_deriv : ∀ᵐ x ∂dS(d), HasDerivWithinAt (fun ε ↦ ρ ε x) (δρ x) (Ici 0) 0) :
    HasDerivWithinAt (fun ε ↦ sphereFastDiffusionEnergy d m κ
        (ENNReal.ofReal (α ε) • ν + ENNReal.ofReal (1 - α ε) • acSphereMeasure d (ρ ε)))
      (m * δα * TauCeti.roundSphereVolume d ^ (1 - m) / (1 - m) *
        (ν.singularPart dS(d)).real Set.univ) (Ici 0) 0 := by
  set V := TauCeti.roundSphereVolume d; have hV : 0 < V := TauCeti.roundSphereVolume_pos d
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (show ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < α ε ∧ α ε ≤ (δα + 1) * ε ∧ α ε ≤ 1 / 2 by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hα_deriv).mono_left (by rw [ici_zero_sdiff])
    filter_upwards [hs.eventually (Ioo_mem_nhds hδα (lt_add_one δα)),
      (hα_deriv.continuousWithinAt.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually
        (gt_mem_nhds (by rw [hα0]; norm_num : α 0 < (1 : ℝ) / 2)), self_mem_nhdsWithin]
      with ε hs hc' h0
    simp only [slope_def_module, hα0, sub_zero, smul_eq_mul, inv_mul_eq_div,
      lt_div_iff₀ h0, div_lt_iff₀ h0] at hs
    exact ⟨by linarith, by linarith, hc'.le⟩)
  set δ' : ℝ := min δ δ₁; have hδ' : 0 < δ' := lt_min hδ hδ₁
  have hIco : Ico (0 : ℝ) δ' ⊆ Ico (0 : ℝ) δ := Ico_subset_Ico_right (min_le_left _ _)
  have hαb : ∀ ε ∈ Ico (0 : ℝ) δ', 0 ≤ α ε ∧ α ε ≤ (δα + 1) * ε ∧ α ε ≤ 1 / 2 := fun ε hε ↦ by
    rcases eq_or_lt_of_le hε.1 with rfl | hp
    · rw [hα0]; norm_num
    · have h := hδ₁s ⟨hp, hε.2.trans_le (min_le_right _ _)⟩; exact ⟨h.1.le, h.2.1, h.2.2⟩
  have hρ0i := hρ0 ▸ ((isSphereProbDensity_iff d).mp (isSphereProbDensity_uniformDensity d)).2.1
  obtain ⟨hρi, hδρi, hmd⟩ := hasDerivWithinAt_Ici_integral_lip hδ' (fun ε hε ↦ hρ_meas ε (hIco hε))
    hρ0i hB_int (fun ε hε ↦ (hρ_lip ε (hIco hε)).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
    hρ_deriv
  have hprob : ∀ ε ∈ Ico (0 : ℝ) δ', IsSphereProbDensity d (ρ ε) := fun ε hε ↦
    (isSphereProbDensity_iff d).mpr
      ⟨(hρ_pos ε (hIco hε)).mono fun _ hx ↦ hc.le.trans hx, hρi ε hε, hmass ε (hIco hε)⟩
  have hδρ0 : ∫ x, δρ x ∂dS(d) = 0 := by
    have hc1 := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ico_mem_nhdsGE hδ') fun ε hε ↦ hmass ε (hIco hε)) (hmass 0 ⟨le_rfl, hδ⟩)
    rw [← hmd.derivWithin (uniqueDiffWithinAt_Ici 0), hc1.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hbary : HasDerivWithinAt (fun ε ↦ densityBarycenter d (ρ ε)) (densityBarycenter d δρ)
      (Ici 0) 0 := by
    simp_rw [densityBarycenter_def]
    exact (hasDerivWithinAt_Ici_integral_lip hδ' (F := fun ε x ↦ ρ ε x • (x : E(d)))
      (F' := fun x ↦ δρ x • (x : E(d)))
      (fun ε hε ↦ (hρ_meas ε (hIco hε)).smul continuous_subtype_val.aestronglyMeasurable)
      (hρ0i.norm.mono' ((hρ_meas 0 ⟨le_rfl, hδ⟩).smul continuous_subtype_val.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])) hB_int
      (fun ε hε ↦ (hρ_lip ε (hIco hε)).mono fun x h ↦ by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x, mul_one]; exact h)
      (hρ_deriv.mono fun x hd ↦ hd.smul_const (x : E(d)))).2.2
  set g : ℝ → S(d) → ℝ := fun ε x ↦ α ε * sphereAcDensity d ν x + (1 - α ε) * ρ ε x
  set c₀ : ℝ := min V⁻¹ (c / 2); have hc₀ : 0 < c₀ := lt_min (inv_pos.mpr hV) (half_pos hc)
  set L : ℝ := |m| * c₀ ^ (m - 1)
  have hg0 : ∀ x, g 0 x = V⁻¹ := fun x ↦ by simp [g, hα0, hρ0, uniformDensity_def, V]
  have hent := (hasDerivWithinAt_Ici_integral_lip hδ' (F := fun ε x ↦ g ε x ^ m)
    (F' := fun x ↦ m * V⁻¹ ^ (m - 1) * (δα * (sphereAcDensity d ν x - V⁻¹) + δρ x))
    (bound := fun x ↦ L * ((δα + 1) * (sphereAcDensity d ν x + V⁻¹) + B x))
    (fun ε hε ↦ ((((measurable_sphereAcDensity d ν).aestronglyMeasurable.const_mul (α ε)).add
      ((hρ_meas ε (hIco hε)).const_mul (1 - α ε))).aemeasurable.pow_const m).aestronglyMeasurable)
    (by simp_rw [hg0]; exact integrable_const _)
    ((((integrable_sphereAcDensity d ν).add (integrable_const V⁻¹)).const_mul (δα + 1) |>.add
      hB_int).const_mul L)
    (fun ε hε ↦ by
      have hb := hαb ε hε
      filter_upwards [hρ_pos ε (hIco hε), hρ_lip ε (hIco hε)] with x hpx hle
      have hlip := norm_rpow_sub_le (a := g 0 x) (b := g ε x) hm₁ hc₀
        (by rw [hg0]; exact min_le_left _ _) ((min_le_right _ _).trans (by
          have := mul_nonneg hb.1 (sphereAcDensity_nonneg d ν x)
          dsimp only [g]; nlinarith [hb.2.2, hpx, hc]))
      have hdiff : ‖g ε x - g 0 x‖ ≤ ((δα + 1) * (sphereAcDensity d ν x + V⁻¹) + B x) * ε := by
        rw [Real.norm_eq_abs, show g ε x - g 0 x = α ε * (sphereAcDensity d ν x - V⁻¹) +
          (1 - α ε) * (ρ ε x - ρ 0 x) by dsimp only [g]; rw [hα0, hρ0, uniformDensity_def]; ring]
        have hsub : |sphereAcDensity d ν x - V⁻¹| ≤ sphereAcDensity d ν x + V⁻¹ :=
          abs_le.mpr ⟨by linarith [sphereAcDensity_nonneg d ν x, inv_pos.mpr hV],
            by linarith [sphereAcDensity_nonneg d ν x, inv_pos.mpr hV]⟩
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg (by linarith : 0 ≤ 1 - α ε)]
        nlinarith [hb.2.1, hle, hsub, abs_nonneg (ρ ε x - ρ 0 x),
          abs_nonneg (sphereAcDensity d ν x - V⁻¹), sphereAcDensity_nonneg d ν x, inv_pos.mpr hV,
          hε.1]
      exact hlip.trans (by
        simpa [L, mul_assoc] using mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ L)))
    (hρ_deriv.mono fun x hd ↦ (((hα_deriv.mul_const (sphereAcDensity d ν x)).add
      (((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).sub hα_deriv).mul hd)).rpow_const (p := m)
      (Or.inl (by simp [hα0, hρ0, uniformDensity_def, (inv_pos.mpr hV).ne', V]))).congr_deriv (by
        simp [hα0, hρ0, uniformDensity_def, V]; ring))).2.2
  have hnorm : HasDerivWithinAt
      (fun ε ↦ ‖α ε • sphereBarycenter d ν + (1 - α ε) • densityBarycenter d (ρ ε)‖ ^ 2) 0
      (Ici 0) 0 := by
    have hc_d := (hα_deriv.smul_const (sphereBarycenter d ν)).add
      (((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).sub hα_deriv).smul hbary)
    have h := HasDerivWithinAt.inner ℝ hc_d hc_d; simp_rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_deriv (by simp [hα0, hρ0])
  refine (((hent.const_mul (1 / (m - 1))).sub (hnorm.const_mul (κ / 2))).add_const
    (κ / 2)).congr_of_eventuallyEq (eventually_of_mem (Ico_mem_nhdsGE hδ') fun ε hε ↦
      energy_convexComb_eq ν (hαb ε hε).1 (by linarith [(hαb ε hε).2.2]) (hprob ε hε))
    (energy_convexComb_eq ν (hαb 0 ⟨le_rfl, hδ'⟩).1 (by linarith [(hαb 0 ⟨le_rfl, hδ'⟩).2.2])
      (hprob 0 ⟨le_rfl, hδ'⟩)) |>.congr_deriv ?_
  have heval : ∫ x, m * V⁻¹ ^ (m - 1) * (δα * (sphereAcDensity d ν x - V⁻¹) + δρ x) ∂dS(d) =
      m * V ^ (1 - m) * (δα * -(ν.singularPart dS(d)).real Set.univ) := by
    rw [integral_const_mul, integral_add (f := fun x ↦ δα * (sphereAcDensity d ν x - V⁻¹))
        (g := δρ) (((integrable_sphereAcDensity d ν).sub (integrable_const _)).const_mul δα) hδρi,
      hδρ0, add_zero, integral_const_mul, integral_sub (integrable_sphereAcDensity d ν)
        (integrable_const _), integral_sphereAcDensity_eq, probReal_univ, integral_const,
      smul_eq_mul, toSphere_real_univ_eq_vol, mul_inv_cancel₀ hV.ne', Real.inv_rpow hV.le,
      ← Real.rpow_neg hV.le, show -(m - 1) = 1 - m by ring]; ring
  rw [heval, mul_zero, sub_zero]
  have hm1 : m - 1 ≠ 0 := by linarith
  have h1m : 1 - m ≠ 0 := by linarith
  field_simp [hm1, h1m]; ring

/-- For `0 < m < 1`, `0 < δα`, and any probability measure `ν` with nonzero singular part, the
right-derivative under a singular perturbation of the uniform state is strictly positive and the
energy strictly increases for small `ε > 0`, for every `κ : ℝ`. -/
theorem derivWithin_singularPerturb_energy_pos {d : ℕ} {m κ δα δ c : ℝ} (ν : Measure S(d))
    [IsProbabilityMeasure ν] {α : ℝ → ℝ} {ρ : ℝ → S(d) → ℝ} {δρ B : S(d) → ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hν_sing : 0 < (ν.singularPart dS(d)).real Set.univ)
    (hα0 : α 0 = 0) (hα_deriv : HasDerivWithinAt α δα (Ici 0) 0) (hδα : 0 < δα)
    (hδ : 0 < δ) (hc : 0 < c) (hρ0 : ρ 0 = uniformDensity d) (hB_int : Integrable B dS(d))
    (hmass : ∀ ε ∈ Ico (0 : ℝ) δ, ∫ x, ρ ε x ∂dS(d) = 1)
    (hρ_pos : ∀ ε ∈ Ico (0 : ℝ) δ, ∀ᵐ x ∂dS(d), c ≤ ρ ε x)
    (hρ_meas : ∀ ε ∈ Ico (0 : ℝ) δ, AEStronglyMeasurable (ρ ε) dS(d))
    (hρ_lip : ∀ ε ∈ Ico (0 : ℝ) δ, ∀ᵐ x ∂dS(d), |ρ ε x - ρ 0 x| ≤ B x * ε)
    (hρ_deriv : ∀ᵐ x ∂dS(d), HasDerivWithinAt (fun ε ↦ ρ ε x) (δρ x) (Ici 0) 0) :
    0 < derivWithin (fun ε ↦ sphereFastDiffusionEnergy d m κ
        (ENNReal.ofReal (α ε) • ν + ENNReal.ofReal (1 - α ε) • acSphereMeasure d (ρ ε)))
        (Ici 0) 0 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) <
          sphereFastDiffusionEnergy d m κ
            (ENNReal.ofReal (α ε) • ν + ENNReal.ofReal (1 - α ε) • acSphereMeasure d (ρ ε)) := by
  have hd := hasDerivWithinAt_singularPerturb_energy (κ := κ) ν hm₁ hα0 hα_deriv hδα hδ hc hρ0
    hB_int hmass hρ_pos hρ_meas hρ_lip hρ_deriv
  have hpos : 0 < m * δα * TauCeti.roundSphereVolume d ^ (1 - m) / (1 - m) *
      (ν.singularPart dS(d)).real Set.univ := by
    have hV := TauCeti.roundSphereVolume_pos d; have h1m : 0 < 1 - m := by linarith
    positivity
  refine ⟨by rwa [hd.derivWithin (uniqueDiffWithinAt_Ici 0)], ?_⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (by rw [ici_zero_sdiff])
  filter_upwards [hslope.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with ε hε hε0
  simp only [slope_def_module, sub_zero, smul_eq_mul, hα0, ENNReal.ofReal_zero, zero_smul, zero_add,
    ENNReal.ofReal_one, one_smul, hρ0, acSphereMeasure_uniformDensity, inv_mul_eq_div,
    lt_div_iff₀ hε0] at hε
  linarith

/-- Specialization of the singular-perturbation right-derivative to pure mixtures
`μ_ε = α(ε) ν + (1 - α(ε)) σ` of a probability measure `ν` with the uniform sphere measure. -/
theorem hasDerivWithinAt_singularPerturb_uniform_energy {d : ℕ} {m κ δα : ℝ} (ν : Measure S(d))
    [IsProbabilityMeasure ν] {α : ℝ → ℝ} (hm₁ : m < 1) (hα0 : α 0 = 0)
    (hα_deriv : HasDerivWithinAt α δα (Ici 0) 0) (hδα : 0 < δα) :
    HasDerivWithinAt (fun ε ↦ sphereFastDiffusionEnergy d m κ (ENNReal.ofReal (α ε) • ν +
          ENNReal.ofReal (1 - α ε) • TauCeti.Probability.uniformSphereMeasure E(d)))
      (m * δα * TauCeti.roundSphereVolume d ^ (1 - m) / (1 - m) *
        (ν.singularPart dS(d)).real Set.univ) (Ici 0) 0 := by
  simpa only [acSphereMeasure_uniformDensity] using
    hasDerivWithinAt_singularPerturb_energy (κ := κ) (δ := 1) (c := (TauCeti.roundSphereVolume d)⁻¹)
      (ρ := fun _ ↦ uniformDensity d) (δρ := 0) (B := 0) ν hm₁ hα0 hα_deriv hδα one_pos
      (inv_pos.mpr (TauCeti.roundSphereVolume_pos d)) rfl (integrable_zero _ _ _)
      (fun _ _ ↦ ((isSphereProbDensity_iff d).mp (isSphereProbDensity_uniformDensity d)).2.2)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl) (fun _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun x ↦ hasDerivWithinAt_const (0 : ℝ) (Ici 0) (uniformDensity d x))

end SingularPerturbations

end Papers.arxiv_2512_18358
end
