module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Yang, Ye Ji, Matthias Möller, Can
   Ayas, "Efficient thermal simulation in metal additive manufacturing via semi-analytical
   isogeometric analysis", arXiv:2511.20432, https://arxiv.org/abs/2511.20432. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20432.PointSourceHeat
public import Papers.arxiv_2511_20432.QuarterCylinderNURBS
public import Papers.arxiv_2511_20432.ThetaTimeIntegration

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Temperature Decomposition, Weak Form, and Isogeometric Galerkin Assembly (`arXiv:2511.20432`)

Formalization of the temperature-decomposition boundary-value equivalence, weak formulation via the
divergence theorem, isoparametric Jacobian gradient transformation, semi-discrete isogeometric
Galerkin assembly (`M`, `K`, `F`), positive definiteness connecting to implicit $\theta$-time
integration, and continuous contour laser-scan geometry for `arXiv:2511.20432` (Yang, Ji, Möller,
and Ayas, Sections 2.1–2.3 and 3.1–3.2).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_20432.normalHeatFlux`, `complementaryNeumannFlux`, `netHeatLossRate`,
  `netHeatLossRate_eq_total_normalHeatFlux`, `netHeatLossRate_eq_zero_iff_complementaryFlux`,
  `top_normalDeriv_eq_zero_iff`, `heat_eq_reconstructed_iff_complementary`, and
  `reconstructed_initial_eq_iff`: boundary normal heat flux, complementary lateral Neumann data
  `q_N = k ∂_n T̃`, net heat loss rate `q̃ + q̂`, and full PDE/BC/IC decomposition equivalence.
- `Papers.arxiv_2511_20432.weakFormResidual`, `box_green_first_identity`, and
  `box_weak_form_of_strong_form`: weak formulation of the complementary heat equation and exact
  Green's first identity on 3D rectangular domains via Mathlib's divergence theorem.
- `Papers.arxiv_2511_20432.jacobianDet`, `isoparametric_grad_chain_rule`,
  `isoparametric_grad_inv_transpose`, `splineField`, `igaMassMatrix`, `igaStiffnessMatrix`,
  `igaLoadVector`, `igaMassMatrix_isSymm`, `igaStiffnessMatrix_isSymm`,
  `igaMassMatrix_posSemidef`, `igaStiffnessMatrix_posSemidef`, `igaMassMatrix_posDef`,
  `iga_galerkin_semi_discrete_system`, and `quarterCylinderSolid_jacobianDet_pos`:
  isoparametric gradient law `∇_x N_i = J⁻ᵀ ∇_ξ N_i`, semi-discrete Galerkin system
  `M dT̂/dt + K T̂ = F`, symmetry/definiteness properties, and non-degeneracy of the 3D
  quarter-cylinder NURBS mapping.
- `Papers.arxiv_2511_20432.relativeTempError`, `normalizedElementSize`, `offsetArcPoint`,
  `offsetArcPoint_pi_div_four_eq_benchmarkLaserSource`, `offsetArcPoint_dist_to_unit_arc`,
  `contourScanSource`, `contourScanSources`, and `contourScanSources_causal_truncation`:
  benchmark error/mesh metrics and the `100 μm`-offset continuous contour laser scan discretization.

## Source correspondence

From `elsarticle-template-num.tex`:
- Section 2 & 2.1:
  - Eqs. (2)–(6) and (9)–(11): `normalHeatFlux`,
    `complementaryNeumannFlux`, `heat_eq_reconstructed_iff_complementary`,
    `netHeatLossRate_eq_zero_iff_complementaryFlux`, `top_normalDeriv_eq_zero_iff`,
    `reconstructed_initial_eq_iff`.
- Section 2.2:
  - Eq. (12): `weakFormResidual`, `box_green_first_identity`,
    `box_weak_form_of_strong_form`.
- Section 2.3:
  - Eqs. (13)–(18): `splineField`, `jacobianDet`, `isoparametric_grad_chain_rule`,
    `isoparametric_grad_inv_transpose`, `igaMassMatrix`, `igaStiffnessMatrix`, `igaLoadVector`,
    `igaMassMatrix_posDef`, `igaStiffnessMatrix_posSemidef`, `iga_galerkin_semi_discrete_system`.
- Section 3.1 & 3.2:
  - Error/mesh metrics and net heat loss rate (lines 511–518, 571–575): `relativeTempError`,
    `normalizedElementSize`, `netHeatLossRate`, `netHeatLossRate_eq_total_normalHeatFlux`.
  - Continuous offset contour scan path (lines 614–624): `offsetArcPoint`,
    `offsetArcPoint_dist_to_unit_arc`, `contourScanSource`, `contourScanSources`,
    `contourScanSources_causal_truncation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE
export PaperLib.Analysis.PDE (gradMatrix)
end TauCeti.PDE

namespace Papers.arxiv_2511_20432

open Filter InnerProductSpace Laplacian MeasureTheory PaperLib.Analysis.PDE Real
open scoped Gradient Matrix Topology

/-! ### 1. Temperature Decomposition and Boundary Flux Equivalence -/

section TemperatureDecompositionEquiv

/-- Outward conductive normal heat flux `-k ∂_n u = -k ⟪∇ u x, n⟫` of a temperature field `u`. -/
def normalHeatFlux (m : ThermalMedium) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -m.conductivity * ⟪∇ u x, n⟫_ℝ

/-- Definitional unfolding of `normalHeatFlux`. -/
theorem normalHeatFlux_def (m : ThermalMedium) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n x : EuclideanSpace ℝ (Fin 3)) :
    normalHeatFlux m u n x = -m.conductivity * ⟪∇ u x, n⟫_ℝ := rfl

/-- Prescribed lateral Neumann flux `q_N = k ∂_n T̃` for the complementary temperature field
`T̂`. -/
def complementaryNeumannFlux (m : ThermalMedium) {N : ℕ} (sources : Fin N → PointHeatSource)
    (K : ℕ) (hK : K ≤ N) (n x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  m.conductivity * ⟪∇ (fun y ↦ superposedSourceTemp m sources K hK y t) x, n⟫_ℝ

/-- Definitional unfolding of `complementaryNeumannFlux`. -/
theorem complementaryNeumannFlux_def (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    (n x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    complementaryNeumannFlux m sources K hK n x t =
      m.conductivity * ⟪∇ (fun y ↦ superposedSourceTemp m sources K hK y t) x, n⟫_ℝ := rfl

/-- Net boundary heat loss rate `q̃ + q̂ = -k ∂_n T̃ - k ∂_n T̂` of the decomposed temperature
field. -/
def netHeatLossRate (m : ThermalMedium) (T_tilde T_hat : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  normalHeatFlux m T_tilde n x + normalHeatFlux m T_hat n x

/-- Definitional unfolding of `netHeatLossRate`. -/
theorem netHeatLossRate_def (m : ThermalMedium) (T_tilde T_hat : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n x : EuclideanSpace ℝ (Fin 3)) :
    netHeatLossRate m T_tilde T_hat n x =
      normalHeatFlux m T_tilde n x + normalHeatFlux m T_hat n x := rfl

/-- For spatially differentiable fields `T̃` and `T̂`, the net heat loss rate `q̃ + q̂` equals the
total normal heat flux `-k ∂_n (T̃ + T̂)` of the reconstructed temperature field. -/
theorem netHeatLossRate_eq_total_normalHeatFlux (m : ThermalMedium)
    {T_tilde T_hat : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h1 : DifferentiableAt ℝ T_tilde x) (h2 : DifferentiableAt ℝ T_hat x)
    (n : EuclideanSpace ℝ (Fin 3)) :
    netHeatLossRate m T_tilde T_hat n x =
      normalHeatFlux m (reconstructedTemp T_tilde T_hat) n x := by
  have hgrad :
      ∇ (reconstructedTemp T_tilde T_hat) x = ∇ T_tilde x + ∇ T_hat x := by
    rw [reconstructedTemp_def, Pi.add_def, gradient, fderiv_fun_add h1 h2, map_add]
    rfl
  rw [netHeatLossRate_def, normalHeatFlux_def, normalHeatFlux_def, normalHeatFlux_def,
    hgrad, inner_add_left]
  ring

/-- Vanishing of the net lateral heat loss rate `q̃ + q̂ = 0` is equivalent to the complementary
lateral Neumann boundary condition `-k ∂_n T̂ = q_N = k ∂_n T̃`. -/
theorem netHeatLossRate_eq_zero_iff_complementaryFlux (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    (T_hat : EuclideanSpace ℝ (Fin 3) → ℝ) (n x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    netHeatLossRate m (fun y ↦ superposedSourceTemp m sources K hK y t) T_hat n x = 0 ↔
      normalHeatFlux m T_hat n x = complementaryNeumannFlux m sources K hK n x t := by
  rw [netHeatLossRate_def, normalHeatFlux_def, normalHeatFlux_def, complementaryNeumannFlux_def]
  constructor <;> intro h <;> linarith

/-- Equivalence between the homogeneous lateral Neumann condition `∂_n (T̃ + T̂) = 0` and the
complementary Neumann condition `-k ∂_n T̂ = q_N`. -/
theorem total_normalDeriv_eq_zero_iff_complementaryFlux (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    {T_hat : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hhat : DifferentiableAt ℝ T_hat x) (n : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ⟪∇ (reconstructedTemp (fun y ↦ superposedSourceTemp m sources K hK y t) T_hat) x, n⟫_ℝ = 0 ↔
      normalHeatFlux m T_hat n x = complementaryNeumannFlux m sources K hK n x t := by
  have htilde : DifferentiableAt ℝ (fun y ↦ superposedSourceTemp m sources K hK y t) x :=
    (contDiff_superposedSourceTemp_space m sources K hK t).differentiable (by simp) x
  rw [← netHeatLossRate_eq_zero_iff_complementaryFlux,
    netHeatLossRate_eq_total_normalHeatFlux m htilde hhat n, normalHeatFlux_def, neg_mul,
    neg_eq_zero, mul_eq_zero]
  simp [m.conductivity_pos.ne']

/-- On the top surface `∂V_top` (`x 2 = (sources i).position 2` for all `i < K`), the analytical
field `T̃` satisfies `∂_{x₃} T̃ = 0` identically, so the adiabatic condition `∂_{x₃} T = 0` holds if
and only if `∂_{x₃} T̂ = 0`. -/
theorem top_normalDeriv_eq_zero_iff (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    {T_hat : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hhat : DifferentiableAt ℝ T_hat x) (t : ℝ)
    (hx : ∀ i : Fin K, x 2 = (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).position 2) :
    ⟪∇ (reconstructedTemp (fun y ↦ superposedSourceTemp m sources K hK y t) T_hat) x,
        EuclideanSpace.single (2 : Fin 3) 1⟫_ℝ = 0 ↔
      ⟪∇ T_hat x, EuclideanSpace.single (2 : Fin 3) 1⟫_ℝ = 0 := by
  rw [total_normalDeriv_eq_zero_iff_complementaryFlux m sources K hK hhat _ t,
    normalHeatFlux_def, complementaryNeumannFlux_def,
    normalDeriv_superposedSourceTemp_eq_zero_of_plane m sources K hK x t hx, mul_zero,
    neg_mul, neg_eq_zero, mul_eq_zero]
  simp [m.conductivity_pos.ne']

/-- **PDE decomposition equivalence**: because `T̃` satisfies the homogeneous 3D heat equation
`ρ c_p ∂_t T̃ = k Δ T̃` for `t > τ^(I)`, the reconstructed temperature `T = T̃ + T̂` satisfies
`ρ c_p ∂_t T = k Δ T` if and only if `T̂` satisfies `ρ c_p ∂_t T̂ = k Δ T̂`. -/
theorem heat_eq_reconstructed_iff_complementary (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    {T_hat : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hact : ∀ i : Fin K, (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).modifiedTime m < t)
    (hhat_x : ContDiffAt ℝ 2 (fun y ↦ T_hat y t) x)
    (hhat_t : DifferentiableAt ℝ (fun τ ↦ T_hat x τ) t) :
    m.density * m.specificHeat *
        deriv (fun τ ↦ reconstructedTemp (fun y ↦ superposedSourceTemp m sources K hK y τ)
          (fun y ↦ T_hat y τ) x) t =
      m.conductivity *
        Laplacian.laplacian (fun y ↦ reconstructedTemp
          (fun y ↦ superposedSourceTemp m sources K hK y t) (fun y ↦ T_hat y t) y) x ↔
      m.density * m.specificHeat * deriv (fun τ ↦ T_hat x τ) t =
        m.conductivity * Laplacian.laplacian (fun y ↦ T_hat y t) x := by
  have htilde_t :
      DifferentiableAt ℝ (fun τ ↦ superposedSourceTemp m sources K hK x τ) t :=
    (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_pointSourceTemp_time (hact i)).differentiableAt
  have hdt :
      deriv (fun τ ↦ reconstructedTemp (fun y ↦ superposedSourceTemp m sources K hK y τ)
        (fun y ↦ T_hat y τ) x) t =
      deriv (fun τ ↦ superposedSourceTemp m sources K hK x τ) t +
        deriv (fun τ ↦ T_hat x τ) t := by
    change deriv ((fun τ ↦ superposedSourceTemp m sources K hK x τ) +
      (fun τ ↦ T_hat x τ)) t = _
    exact deriv_add htilde_t hhat_t
  have htilde_x : ContDiffAt ℝ 2 (fun y ↦ superposedSourceTemp m sources K hK y t) x :=
    ((contDiff_superposedSourceTemp_space m sources K hK t).of_le (by simp)).contDiffAt
  have hsum_fn :
      (fun y ↦ reconstructedTemp (fun z ↦ superposedSourceTemp m sources K hK z t)
        (fun z ↦ T_hat z t) y) =
      fun y ↦ (superposedSourceTemp m sources K hK y t + T_hat y t) := rfl
  have hΔ :
      Δ (fun y ↦ reconstructedTemp (fun y ↦ superposedSourceTemp m sources K hK y t)
        (fun y ↦ T_hat y t) y) x =
      Δ (fun y ↦ superposedSourceTemp m sources K hK y t) x +
        Δ (fun y ↦ T_hat y t) x := by
    rw [hsum_fn, laplacian_eq_sum_partialDeriv_of_contDiffAt (htilde_x.add hhat_x),
      laplacian_eq_sum_partialDeriv_of_contDiffAt htilde_x,
      laplacian_eq_sum_partialDeriv_of_contDiffAt hhat_x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htilde_d : ∀ y, DifferentiableAt ℝ (fun z ↦ superposedSourceTemp m sources K hK z t) y :=
      fun y ↦ (contDiff_superposedSourceTemp_space m sources K hK t).differentiable (by simp) y
    have htilde_pd1 :
        DifferentiableAt ℝ
          (partialDeriv j (fun z ↦ superposedSourceTemp m sources K hK z t)) x :=
      (htilde_x.partialDeriv (m := 1) (by norm_num) j).differentiableAt (by simp)
    have hhat_pd1 :
        DifferentiableAt ℝ (partialDeriv j (fun z ↦ T_hat z t)) x :=
      (hhat_x.partialDeriv (m := 1) (by norm_num) j).differentiableAt (by simp)
    have h1 :
        partialDeriv j
            ((fun z ↦ superposedSourceTemp m sources K hK z t) + (fun z ↦ T_hat z t)) =ᶠ[𝓝 x]
          fun y ↦ partialDeriv j (fun z ↦ superposedSourceTemp m sources K hK z t) y +
            partialDeriv j (fun z ↦ T_hat z t) y := by
      filter_upwards [(htilde_x.add hhat_x).eventually (by norm_num)] with y hy
      have hhy : ContDiffAt ℝ 2 (fun z ↦ T_hat z t) y := by
        have hsub : (fun z ↦ T_hat z t) =
            ((fun w ↦ superposedSourceTemp m sources K hK w t) + (fun w ↦ T_hat w t)) -
              (fun z ↦ superposedSourceTemp m sources K hK z t) := by
          ext z; simp
        rw [hsub]
        exact hy.sub (((contDiff_superposedSourceTemp_space m sources K hK t).of_le
          (by simp)).contDiffAt)
      rw [partialDeriv_apply,
        fderiv_add (htilde_d y) (hhy.differentiableAt (by norm_num)), add_apply]
      rfl
    change partialDeriv j
        (partialDeriv j
          ((fun z ↦ superposedSourceTemp m sources K hK z t) + (fun z ↦ T_hat z t))) x = _
    rw [partialDeriv_congr_nhds j h1, partialDeriv_apply,
      fderiv_fun_add htilde_pd1 hhat_pd1, add_apply]
    rfl
  have hpde_tilde := heat_eq_superposedSourceTemp m sources K hK hact (x := x) (t := t)
  rw [hdt, hΔ, mul_add, mul_add]
  constructor <;> intro h <;> linarith

/-- Initial-condition equivalence at `t = 0`: when `0 ≤ τ^(I)` for all `i < K`, `T̃(x, 0) = 0` so
`T(x, 0) = T_c` holds if and only if `T̂(x, 0) = T_c`. -/
theorem reconstructed_initial_eq_iff (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    (T_hat : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (T_c : ℝ)
    (hτ : ∀ i : Fin K, 0 ≤ (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).modifiedTime m) :
    reconstructedTemp (fun y ↦ superposedSourceTemp m sources K hK y 0)
        (fun y ↦ T_hat y 0) x = T_c ↔
      T_hat x 0 = T_c := by
  rw [reconstructedTemp_apply, superposedSourceTemp_zero_of_modifiedTime_nonneg m sources K hK x hτ,
    zero_add]

end TemperatureDecompositionEquiv

/-! ### 2. Weak Formulation and Box Green's Identity via the Divergence Theorem -/

section WeakFormulation

/-- Residual of the weak form of the complementary heat equation:
`∫_V ρ c_p (∂_t T̂) w dV + ∫_V k ⟪∇ T̂, ∇ w⟫ dV - ∫_{∂V_lat} (-q_N) w dS`. -/
def weakFormResidual (m : ThermalMedium)
    (V dV_lat : Set (EuclideanSpace ℝ (Fin 3)))
    (μ_lat : Measure (EuclideanSpace ℝ (Fin 3)))
    (dtT_hat T_hat w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q_N : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ x in V, m.density * m.specificHeat * dtT_hat x * w x) +
    (∫ x in V, m.conductivity * ⟪∇ T_hat x, ∇ w x⟫_ℝ) -
    (∫ x in dV_lat, (-q_N x) * w x ∂μ_lat)

/-- Definitional unfolding of `weakFormResidual`. -/
theorem weakFormResidual_def (m : ThermalMedium)
    (V dV_lat : Set (EuclideanSpace ℝ (Fin 3)))
    (μ_lat : Measure (EuclideanSpace ℝ (Fin 3)))
    (dtT_hat T_hat w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q_N : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weakFormResidual m V dV_lat μ_lat dtT_hat T_hat w q_N =
      (∫ x in V, m.density * m.specificHeat * dtT_hat x * w x) +
        (∫ x in V, m.conductivity * ⟪∇ T_hat x, ∇ w x⟫_ℝ) -
        (∫ x in dV_lat, (-q_N x) * w x ∂μ_lat) := rfl

private lemma partialDeriv_mul_gradient_div {k : ℝ} {u w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) :
    spatialDiv (fun y ↦ (k * w y) • ∇ u y) x =
      k * ⟪∇ u x, ∇ w x⟫_ℝ + k * Δ u x * w x := by
  have hgrad_eq : ∇ u = spatialGrad u :=
    funext fun y ↦ (spatialGrad_eq_gradient u y).symm
  have hgrad_diff : DifferentiableAt ℝ (∇ u) x := by
    rw [hgrad_eq]
    have hcd : ContDiffAt ℝ 1 (spatialGrad u) x := by
      have : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun y ↦ spatialGrad u y i) x :=
        fun i ↦ hu.contDiffAt.partialDeriv (m := 1) (by norm_num) i
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x
        (contDiffAt_pi.mpr this)
    exact hcd.differentiableAt one_ne_zero
  have hkw_diff : DifferentiableAt ℝ (fun y ↦ k * w y) x :=
    (hw.differentiable one_ne_zero x).const_mul k
  rw [spatialDiv_smul hkw_diff hgrad_diff, hgrad_eq, spatialDiv_spatialGrad
    hu.contDiffAt]
  have hgrad_kw : spatialGrad (fun y ↦ k * w y) x = k • ∇ w x := by
    ext i
    rw [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul,
      ← spatialGrad_eq_gradient, spatialGrad_apply,
      partialDeriv_fun_mul i (differentiableAt_const k)
        (hw.differentiable one_ne_zero x), partialDeriv_const, zero_mul, zero_add]
  rw [hgrad_kw, inner_smul_left, real_inner_comm]
  simp only [conj_trivial]
  ring

/-- Boundary flux integral over the six faces of a rectangular box `[a, b]` in `Fin 3 → ℝ` for
the vector field `F(x) = (k * w(x)) • ∇ u(x)`. -/
def boxBoundaryFluxIntegral (k : ℝ) (u w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        k * w ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (b i) y)) *
          (∇ u ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (b i) y))) i) -
      (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        k * w ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (a i) y)) *
          (∇ u ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (a i) y))) i))

/-- Lateral-face flux integral (over the four vertical faces `i ∈ {0, 1}`) on `[a, b]`. -/
def boxLateralFluxIntegral (k : ℝ) (u w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i ∈ ({0, 1} : Finset (Fin 3)),
    ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        k * w ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (b i) y)) *
          (∇ u ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (b i) y))) i) -
      (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        k * w ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (a i) y)) *
          (∇ u ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (i.insertNth (a i) y))) i))

/-- **Green's first identity on 3D rectangular boxes** proved unconditionally from Mathlib's
divergence theorem:
`∫_{Icc a b} k Δ u · w dV + ∫_{Icc a b} k ⟪∇ u, ∇ w⟫ dV = boxBoundaryFluxIntegral k u w a b`. -/
theorem box_green_first_identity (k : ℝ) {u w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) {a b : Fin 3 → ℝ} (hle : a ≤ b) :
    (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b, k * Δ u x * w x) +
      (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b, k * ⟪∇ u x, ∇ w x⟫_ℝ) =
      boxBoundaryFluxIntegral k u w a b := by
  let eL := EuclideanSpace.equiv (Fin 3) ℝ
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) := eL.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (k * w x) • ∇ u x
  have hF_cd : ContDiff ℝ 1 F := by
    have hgrad_cd : ContDiff ℝ 1 (∇ u) := by
      have hgrad_eq : ∇ u = spatialGrad u :=
        funext fun y ↦ (spatialGrad_eq_gradient u y).symm
      rw [hgrad_eq]
      exact eL.symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ hu.partialDeriv (m := 1) (by norm_num) i)
    exact (contDiff_const.mul hw).smul hgrad_cd
  let f : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i y ↦ F (e.symm y) i
  let f' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i y ↦ fderiv ℝ (f i) y
  have hf_cd : ∀ i : Fin 3, ContDiff ℝ 1 (f i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF_cd).comp eL.symm.contDiff
  have hdiv_int : IntegrableOn (fun y ↦ ∑ i : Fin 3, f' i y (Pi.single i 1)) (Set.Icc a b) := by
    refine Continuous.integrableOn_Icc ?_
    simp_rw [Fin.sum_univ_three]
    have h0 : Continuous fun y ↦ f' 0 y (Pi.single 0 1) :=
      ((hf_cd 0).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h1 : Continuous fun y ↦ f' 1 y (Pi.single 1 1) :=
      ((hf_cd 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous fun y ↦ f' 2 y (Pi.single 2 1) :=
      ((hf_cd 2).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h0.add h1).add h2
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle f f' ∅
    Set.countable_empty (fun i ↦ (hf_cd i).continuous.continuousOn)
    (fun y _ i ↦ ((hf_cd i).differentiable one_ne_zero y).hasFDerivAt) hdiv_int
  have htrace : ∀ y : Fin 3 → ℝ,
      (∑ i : Fin 3, f' i y (Pi.single i 1)) =
        spatialDiv F (e.symm y) := by
    intro y
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : HasFDerivAt (f i) (f' i y) (eL (eL.symm y)) := by
      rw [eL.apply_symm_apply]
      exact ((hf_cd i).differentiable one_ne_zero y).hasFDerivAt
    have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ F x i)
        ((f' i y).comp eL.toContinuousLinearMap) (eL.symm y) :=
      h0.comp (eL.symm y) eL.hasFDerivAt
    rw [partialDeriv_apply]
    change (f' i y) (Pi.single i 1) =
      (fderiv ℝ (fun x ↦ (F x).ofLp i) (eL.symm y)) (EuclideanSpace.single i 1)
    rw [hcomp.fderiv]
    rfl
  simp_rw [htrace] at hdiv
  have he_pre : e ⁻¹' Set.Icc a b = (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, e, eL, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph]
    constructor
    · intro hx; exact ⟨WithLp.equiv 2 (Fin 3 → ℝ) x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hint_eq :
      (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b, spatialDiv F x) =
        ∫ y in Set.Icc a b, spatialDiv F (e.symm y) := by
    rw [← he_pre, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding]
    simp [e]
  have hint_split :
      (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b, spatialDiv F x) =
        (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b, k * ⟪∇ u x, ∇ w x⟫_ℝ) +
        (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b, k * Δ u x * w x) := by
    have hcongr : ∀ x, spatialDiv F x = k * ⟪∇ u x, ∇ w x⟫_ℝ + k * Δ u x * w x :=
      fun x ↦ partialDeriv_mul_gradient_div hu hw
    simp_rw [hcongr]
    have hcomp_icc : IsCompact ((WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b) :=
      isCompact_Icc.image eL.symm.continuous
    have hc1 : Continuous (fun x ↦ k * ⟪∇ u x, ∇ w x⟫_ℝ) := by
      have hgrad_u : Continuous (∇ u) := by
        rw [show ∇ u = spatialGrad u from
          funext fun y ↦ (spatialGrad_eq_gradient u y).symm]
        exact eL.symm.continuous.comp
          (continuous_pi fun i ↦ (hu.partialDeriv (m := 1) (by norm_num) i).continuous)
      have hgrad_w : Continuous (∇ w) := by
        rw [show ∇ w = spatialGrad w from
          funext fun y ↦ (spatialGrad_eq_gradient w y).symm]
        exact eL.symm.continuous.comp
          (continuous_pi fun i ↦ (hw.partialDeriv (m := 0) (by norm_num) i).continuous)
      exact continuous_const.mul (hgrad_u.inner hgrad_w)
    have hc2 : Continuous (fun x ↦ k * Δ u x * w x) := by
      have hΔ_eq : ∀ x, Δ u x = ∑ i : Fin 3,
          partialDeriv i (partialDeriv i u) x :=
        fun x ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt
      simp_rw [hΔ_eq, Fin.sum_univ_three]
      have hd0 : Continuous (partialDeriv 0 (partialDeriv 0 u)) :=
        ((hu.partialDeriv (m := 1) (by norm_num) 0).partialDeriv (m := 0)
          (by norm_num) 0).continuous
      have hd1 : Continuous (partialDeriv 1 (partialDeriv 1 u)) :=
        ((hu.partialDeriv (m := 1) (by norm_num) 1).partialDeriv (m := 0)
          (by norm_num) 1).continuous
      have hd2 : Continuous (partialDeriv 2 (partialDeriv 2 u)) :=
        ((hu.partialDeriv (m := 1) (by norm_num) 2).partialDeriv (m := 0)
          (by norm_num) 2).continuous
      have hk_lap : Continuous fun x ↦
          k * (partialDeriv 0 (partialDeriv 0 u) x +
            partialDeriv 1 (partialDeriv 1 u) x +
            partialDeriv 2 (partialDeriv 2 u) x) :=
        continuous_const.mul ((hd0.add hd1).add hd2)
      exact hk_lap.mul hw.continuous
    exact integral_add (hc1.continuousOn.integrableOn_compact hcomp_icc)
      (hc2.continuousOn.integrableOn_compact hcomp_icc)
  have hbox_eq :
      (∑ i : Fin 3,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) y)) -
          ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) y))) =
      boxBoundaryFluxIntegral k u w a b := by
    rw [boxBoundaryFluxIntegral]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  linarith [hint_split, hint_eq, hdiv, hbox_eq]

/-- **Weak form derived from strong form on a rectangular domain**: if `T̂` satisfies
`ρ c_p ∂_t T̂ = k Δ T̂` in `V = [a, b]`, `w` vanishes on the bottom Dirichlet face `x_2 = a_2`,
and `∂_{x₂} T̂ = 0` on the top adiabatic face `x_2 = b_2`, then
`∫_V ρ c_p (∂_t T̂) w dV + ∫_V k ⟪∇ T̂, ∇ w⟫ dV` equals the lateral boundary Neumann flux
integral `boxLateralFluxIntegral k T̂ w a b`. -/
theorem box_weak_form_of_strong_form (m : ThermalMedium)
    {dtT_hat T_hat w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 T_hat) (hw : ContDiff ℝ 1 w) {a b : Fin 3 → ℝ} (hle : a ≤ b)
    (hpde : ∀ x ∈ (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b,
      m.density * m.specificHeat * dtT_hat x = m.conductivity * Δ T_hat x)
    (hbot : ∀ x ∈ (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b, x 2 = a 2 → w x = 0)
    (htop : ∀ x ∈ (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b,
      x 2 = b 2 → (∇ T_hat x) 2 = 0) :
    (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b,
        m.density * m.specificHeat * dtT_hat x * w x) +
      (∫ x in (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b,
        m.conductivity * ⟪∇ T_hat x, ∇ w x⟫_ℝ) =
      boxLateralFluxIntegral m.conductivity T_hat w a b := by
  let eL := EuclideanSpace.equiv (Fin 3) ℝ
  let V := (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' Set.Icc a b
  have hint_pde :
      (∫ x in V, m.density * m.specificHeat * dtT_hat x * w x) =
        ∫ x in V, m.conductivity * Δ T_hat x * w x := by
    refine setIntegral_congr_fun ((isCompact_Icc.image eL.symm.continuous).measurableSet)
      fun x hx ↦ ?_
    rw [hpde x hx]
  have hgreen := box_green_first_identity m.conductivity hu hw hle
  have hsplit : boxBoundaryFluxIntegral m.conductivity T_hat w a b =
      boxLateralFluxIntegral m.conductivity T_hat w a b := by
    rw [boxBoundaryFluxIntegral, boxLateralFluxIntegral, Fin.sum_univ_three]
    have htop_int :
        (∫ y in Set.Icc (a ∘ (2 : Fin 3).succAbove) (b ∘ (2 : Fin 3).succAbove),
          m.conductivity *
            w ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (b 2) y)) *
            (∇ T_hat ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (b 2) y))) 2) =
        0 := by
      refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
      have hmem : (WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (b 2) y) ∈ V := by
        refine ⟨(2 : Fin 3).insertNth (b 2) y, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩
        · fin_cases j
          · change a 0 ≤ y 0; exact hy.1 0
          · change a 1 ≤ y 1; exact hy.1 1
          · change a 2 ≤ b 2; exact hle 2
        · fin_cases j
          · change y 0 ≤ b 0; exact hy.2 0
          · change y 1 ≤ b 1; exact hy.2 1
          · change b 2 ≤ b 2; exact le_rfl
      have hcoord :
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (b 2) y)) 2 = b 2 := by
        simp [WithLp.equiv]
      simp only [Pi.zero_apply]
      rw [htop _ hmem hcoord, mul_zero]
    have hbot_int :
        (∫ y in Set.Icc (a ∘ (2 : Fin 3).succAbove) (b ∘ (2 : Fin 3).succAbove),
          m.conductivity *
            w ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (a 2) y)) *
            (∇ T_hat ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (a 2) y))) 2) =
        0 := by
      refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
      have hmem : (WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (a 2) y) ∈ V := by
        refine ⟨(2 : Fin 3).insertNth (a 2) y, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩
        · fin_cases j
          · change a 0 ≤ y 0; exact hy.1 0
          · change a 1 ≤ y 1; exact hy.1 1
          · change a 2 ≤ a 2; exact le_rfl
        · fin_cases j
          · change y 0 ≤ b 0; exact hy.2 0
          · change y 1 ≤ b 1; exact hy.2 1
          · change a 2 ≤ b 2; exact hle 2
      have hcoord :
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ((2 : Fin 3).insertNth (a 2) y)) 2 = a 2 := by
        simp [WithLp.equiv]
      simp only [Pi.zero_apply]
      rw [hbot _ hmem hcoord, mul_zero, zero_mul]
    rw [htop_int, hbot_int, sub_self, add_zero]
    have h01 : ({0, 1} : Finset (Fin 3)) = insert 0 {1} := rfl
    rw [h01, Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hint_pde, hgreen, hsplit]

end WeakFormulation

/-! ### 3. Isoparametric Gradient Transformation and Isogeometric Galerkin Assembly -/

section IsogeometricGalerkin

/-- Jacobian determinant `J(ξ) = det(∂x/∂ξ)` of a 3D geometric mapping `Φ`. -/
def jacobianDet (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (TauCeti.PDE.gradMatrix Φ ξ).det

/-- Definitional unfolding of `jacobianDet`. -/
theorem jacobianDet_def (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    jacobianDet Φ ξ = (TauCeti.PDE.gradMatrix Φ ξ).det := rfl

/-- **Isoparametric covariant gradient chain rule**: for any differentiable scalar field `u` and
geometric parameterization `Φ`, `∇_ξ (u ∘ Φ)(ξ) = J(ξ)ᵀ ∇_x u(Φ(ξ))`. -/
theorem isoparametric_grad_chain_rule
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin 3)}
    (hΦ : DifferentiableAt ℝ Φ ξ) (hu : DifferentiableAt ℝ u (Φ ξ)) :
    WithLp.equiv 2 (Fin 3 → ℝ) (∇ (u ∘ Φ) ξ) =
      (TauCeti.PDE.gradMatrix Φ ξ)ᵀ *ᵥ WithLp.equiv 2 (Fin 3 → ℝ) (∇ u (Φ ξ)) := by
  ext j
  have hcomp : HasFDerivAt (u ∘ Φ) ((fderiv ℝ u (Φ ξ)).comp (fderiv ℝ Φ ξ)) ξ :=
    hu.hasFDerivAt.comp ξ hΦ.hasFDerivAt
  have hchain_pd :
      partialDeriv j (u ∘ Φ) ξ =
        ∑ i : Fin 3,
          partialDeriv i u (Φ ξ) *
            partialDeriv j (fun η ↦ Φ η i) ξ := by
    rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hvec :
        fderiv ℝ Φ ξ (EuclideanSpace.single j 1) =
          ∑ i : Fin 3,
            partialDeriv j (fun η ↦ Φ η i) ξ • EuclideanSpace.single i 1 := by
      ext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, EuclideanSpace.single,
        PiLp.ofLp_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hproj : HasFDerivAt (fun η ↦ Φ η i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ ξ)) ξ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp ξ hΦ.hasFDerivAt
      rw [partialDeriv_apply, hproj.fderiv]
      rfl
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, ← partialDeriv_apply]
  rw [← spatialGrad_eq_gradient (u ∘ Φ) ξ]
  change partialDeriv j (u ∘ Φ) ξ = _
  rw [hchain_pd, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, gradMatrix_apply,
    ← spatialGrad_eq_gradient u (Φ ξ), mul_comm]
  rfl

/-- **Isoparametric physical gradient formula** (`∇_x u = J⁻ᵀ ∇_ξ (u ∘ Φ)`): when the Jacobian
matrix `J(ξ)` is invertible, the physical spatial gradient is obtained by multiplying the
parametric gradient by `J(ξ)⁻ᵀ`. -/
theorem isoparametric_grad_inv_transpose
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin 3)}
    (hΦ : DifferentiableAt ℝ Φ ξ) (hu : DifferentiableAt ℝ u (Φ ξ))
    (hJ : IsUnit (TauCeti.PDE.gradMatrix Φ ξ)) :
    WithLp.equiv 2 (Fin 3 → ℝ) (∇ u (Φ ξ)) =
      ((TauCeti.PDE.gradMatrix Φ ξ)ᵀ)⁻¹ *ᵥ WithLp.equiv 2 (Fin 3 → ℝ) (∇ (u ∘ Φ) ξ) := by
  have hJT : IsUnit (TauCeti.PDE.gradMatrix Φ ξ)ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ)
  rw [isoparametric_grad_chain_rule hΦ hu, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJT), Matrix.one_mulVec]

/-- Spline/NURBS trial field `T̂_h(ξ) = ∑_i N_i(ξ) T̂_i`. -/
def splineField {n : ℕ} (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (coeffs : Fin n → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin n, N i ξ * coeffs i

/-- Definitional unfolding of `splineField`. -/
theorem splineField_def {n : ℕ} (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (coeffs : Fin n → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    splineField N coeffs ξ = ∑ i : Fin n, N i ξ * coeffs i := rfl

/-- Assembled isogeometric mass matrix `M_{ij} = ∫_{V̂} ρ c_p N_i(ξ) N_j(ξ) J(ξ) dξ`. -/
def igaMassMatrix (m : ThermalMedium) {n : ℕ} (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (J : EuclideanSpace ℝ (Fin 3) → ℝ) (V_hat : Set (EuclideanSpace ℝ (Fin 3))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ in V_hat, m.density * m.specificHeat * N i ξ * N j ξ * J ξ

/-- Entrywise evaluation of `igaMassMatrix`. -/
@[simp, grind =]
theorem igaMassMatrix_apply (m : ThermalMedium) {n : ℕ}
    (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_hat : Set (EuclideanSpace ℝ (Fin 3))) (i j : Fin n) :
    igaMassMatrix m N J V_hat i j =
      ∫ ξ in V_hat, m.density * m.specificHeat * N i ξ * N j ξ * J ξ := rfl

/-- Assembled isogeometric stiffness matrix
`K_{ij} = ∫_{V̂} k ⟪∇_x N_i(ξ), ∇_x N_j(ξ)⟫ J(ξ) dξ`. -/
def igaStiffnessMatrix (m : ThermalMedium) {n : ℕ}
    (gradN : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 3) → ℝ) (V_hat : Set (EuclideanSpace ℝ (Fin 3))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ in V_hat, m.conductivity * ⟪gradN i ξ, gradN j ξ⟫_ℝ * J ξ

/-- Entrywise evaluation of `igaStiffnessMatrix`. -/
@[simp, grind =]
theorem igaStiffnessMatrix_apply (m : ThermalMedium) {n : ℕ}
    (gradN : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 3) → ℝ) (V_hat : Set (EuclideanSpace ℝ (Fin 3))) (i j : Fin n) :
    igaStiffnessMatrix m gradN J V_hat i j =
      ∫ ξ in V_hat, m.conductivity * ⟪gradN i ξ, gradN j ξ⟫_ℝ * J ξ := rfl

/-- Assembled isogeometric lateral Neumann load vector
`F_i = ∫_{∂V_lat} (-q_N(x)) N_i(x) dS(x)`. -/
def igaLoadVector {n : ℕ} (N_phys : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (q_N : EuclideanSpace ℝ (Fin 3) → ℝ) (dV_lat : Set (EuclideanSpace ℝ (Fin 3)))
    (μ_lat : Measure (EuclideanSpace ℝ (Fin 3))) : Fin n → ℝ :=
  fun i ↦ ∫ x in dV_lat, (-q_N x) * N_phys i x ∂μ_lat

/-- Coordinatewise evaluation of `igaLoadVector`. -/
@[simp, grind =]
theorem igaLoadVector_apply {n : ℕ} (N_phys : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (q_N : EuclideanSpace ℝ (Fin 3) → ℝ) (dV_lat : Set (EuclideanSpace ℝ (Fin 3)))
    (μ_lat : Measure (EuclideanSpace ℝ (Fin 3))) (i : Fin n) :
    igaLoadVector N_phys q_N dV_lat μ_lat i =
      ∫ x in dV_lat, (-q_N x) * N_phys i x ∂μ_lat := rfl

/-- The assembled isogeometric mass matrix is symmetric. -/
theorem igaMassMatrix_isSymm (m : ThermalMedium) {n : ℕ}
    (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_hat : Set (EuclideanSpace ℝ (Fin 3))) :
    (igaMassMatrix m N J V_hat).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, igaMassMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)

/-- The assembled isogeometric stiffness matrix is symmetric. -/
theorem igaStiffnessMatrix_isSymm (m : ThermalMedium) {n : ℕ}
    (gradN : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 3) → ℝ) (V_hat : Set (EuclideanSpace ℝ (Fin 3))) :
    (igaStiffnessMatrix m gradN J V_hat).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, igaStiffnessMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- Quadratic-form identity `vᵀ M v = ∫_{V̂} ρ c_p (∑_i v_i N_i(ξ))² J(ξ) dξ` for the IGA mass
matrix. -/
theorem igaMassMatrix_quadForm (m : ThermalMedium) {n : ℕ}
    (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_hat : Set (EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ i j, IntegrableOn (fun ξ ↦ m.density * m.specificHeat * N i ξ * N j ξ * J ξ) V_hat)
    (v : Fin n → ℝ) :
    dotProduct v (igaMassMatrix m N J V_hat *ᵥ v) =
      ∫ ξ in V_hat, m.density * m.specificHeat * (splineField N v ξ) ^ 2 * J ξ := by
  have hint_ij : ∀ p : Fin n × Fin n,
      IntegrableOn (fun ξ ↦ v p.1 * (m.density * m.specificHeat * N p.1 ξ * N p.2 ξ * J ξ * v p.2))
        V_hat := by
    intro ⟨i, j⟩
    exact ((hint i j).mul_const (v j)).const_mul (v i)
  calc dotProduct v (igaMassMatrix m N J V_hat *ᵥ v)
      = ∑ i : Fin n, ∑ j : Fin n,
          v i * ((∫ ξ in V_hat, m.density * m.specificHeat * N i ξ * N j ξ * J ξ) * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ p : Fin n × Fin n,
          ∫ ξ in V_hat, v p.1 * (m.density * m.specificHeat * N p.1 ξ * N p.2 ξ * J ξ * v p.2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_mul_const, ← integral_const_mul]
    _ = ∫ ξ in V_hat, ∑ p : Fin n × Fin n,
          v p.1 * (m.density * m.specificHeat * N p.1 ξ * N p.2 ξ * J ξ * v p.2) :=
          (MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hint_ij p).symm
    _ = ∫ ξ in V_hat, m.density * m.specificHeat * (splineField N v ξ) ^ 2 * J ξ := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          dsimp only
          rw [Fintype.sum_prod_type, splineField_def, sq, Finset.sum_mul_sum]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic-form identity `vᵀ K v = ∫_{V̂} k ‖∑_i v_i ∇_x N_i(ξ)‖² J(ξ) dξ` for the IGA
stiffness matrix. -/
theorem igaStiffnessMatrix_quadForm (m : ThermalMedium) {n : ℕ}
    (gradN : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 3) → ℝ) (V_hat : Set (EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ i j, IntegrableOn (fun ξ ↦ m.conductivity * ⟪gradN i ξ, gradN j ξ⟫_ℝ * J ξ) V_hat)
    (v : Fin n → ℝ) :
    dotProduct v (igaStiffnessMatrix m gradN J V_hat *ᵥ v) =
      ∫ ξ in V_hat, m.conductivity * ‖∑ i : Fin n, v i • gradN i ξ‖ ^ 2 * J ξ := by
  have hint_ij : ∀ p : Fin n × Fin n,
      IntegrableOn
        (fun ξ ↦ v p.1 * (m.conductivity * ⟪gradN p.1 ξ, gradN p.2 ξ⟫_ℝ * J ξ * v p.2))
        V_hat := by
    intro ⟨i, j⟩
    exact ((hint i j).mul_const (v j)).const_mul (v i)
  calc dotProduct v (igaStiffnessMatrix m gradN J V_hat *ᵥ v)
      = ∑ i : Fin n, ∑ j : Fin n,
          v i * ((∫ ξ in V_hat, m.conductivity * ⟪gradN i ξ, gradN j ξ⟫_ℝ * J ξ) * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ p : Fin n × Fin n,
          ∫ ξ in V_hat, v p.1 * (m.conductivity * ⟪gradN p.1 ξ, gradN p.2 ξ⟫_ℝ * J ξ * v p.2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_mul_const, ← integral_const_mul]
    _ = ∫ ξ in V_hat, ∑ p : Fin n × Fin n,
          v p.1 * (m.conductivity * ⟪gradN p.1 ξ, gradN p.2 ξ⟫_ℝ * J ξ * v p.2) :=
          (MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hint_ij p).symm
    _ = ∫ ξ in V_hat, m.conductivity * ‖∑ i : Fin n, v i • gradN i ξ‖ ^ 2 * J ξ := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          dsimp only
          rw [Fintype.sum_prod_type, ← real_inner_self_eq_norm_sq, sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The assembled IGA mass matrix is positive semidefinite whenever `J(ξ) ≥ 0` on `V̂`. -/
theorem igaMassMatrix_posSemidef (m : ThermalMedium) {n : ℕ}
    (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_hat : Set (EuclideanSpace ℝ (Fin 3)))
    (hV_meas : MeasurableSet V_hat)
    (hint : ∀ i j, IntegrableOn (fun ξ ↦ m.density * m.specificHeat * N i ξ * N j ξ * J ξ) V_hat)
    (hJ : ∀ ξ ∈ V_hat, 0 ≤ J ξ) :
    (igaMassMatrix m N J V_hat).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (igaMassMatrix_isSymm m N J V_hat)) fun v ↦ ?_
  simp only [star_trivial]
  rw [igaMassMatrix_quadForm m N J V_hat hint v]
  refine setIntegral_nonneg_ae hV_meas (ae_of_all _ fun ξ hξ ↦ ?_)
  exact mul_nonneg (mul_nonneg m.density_mul_specificHeat_pos.le (sq_nonneg _)) (hJ ξ hξ)

/-- The assembled IGA stiffness matrix is positive semidefinite whenever `J(ξ) ≥ 0` on `V̂`. -/
theorem igaStiffnessMatrix_posSemidef (m : ThermalMedium) {n : ℕ}
    (gradN : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 3) → ℝ) (V_hat : Set (EuclideanSpace ℝ (Fin 3)))
    (hV_meas : MeasurableSet V_hat)
    (hint : ∀ i j, IntegrableOn (fun ξ ↦ m.conductivity * ⟪gradN i ξ, gradN j ξ⟫_ℝ * J ξ) V_hat)
    (hJ : ∀ ξ ∈ V_hat, 0 ≤ J ξ) :
    (igaStiffnessMatrix m gradN J V_hat).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (igaStiffnessMatrix_isSymm m gradN J V_hat)) fun v ↦ ?_
  simp only [star_trivial]
  rw [igaStiffnessMatrix_quadForm m gradN J V_hat hint v]
  refine setIntegral_nonneg_ae hV_meas (ae_of_all _ fun ξ hξ ↦ ?_)
  exact mul_nonneg (mul_nonneg m.conductivity_pos.le (sq_nonneg _)) (hJ ξ hξ)

/-- **Positive definiteness of the IGA mass matrix**: if `V̂` contains a nonempty open set `U` on
which the basis functions `{N_i}` are continuous and linearly independent and `J(ξ) > 0`, while
`J(ξ) ≥ 0` on `V̂`, then `M` is strictly positive definite (satisfying `M.PosDef` in
`existsUnique_theta_step` and `theta_method_unconditional_stability`). -/
theorem igaMassMatrix_posDef (m : ThermalMedium) {n : ℕ}
    (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ) (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_hat U : Set (EuclideanSpace ℝ (Fin 3)))
    (hV_meas : MeasurableSet V_hat) (hU_open : IsOpen U) (hUV : U ⊆ V_hat)
    (hint : ∀ i j, IntegrableOn (fun ξ ↦ m.density * m.specificHeat * N i ξ * N j ξ * J ξ) V_hat)
    (hN_cont : ∀ i, ContinuousOn (N i) U)
    (hJ_cont : ContinuousOn J U)
    (hJ_nonneg : ∀ ξ ∈ V_hat, 0 ≤ J ξ)
    (hJ_pos : ∀ ξ ∈ U, 0 < J ξ)
    (hlin : LinearIndependent ℝ (fun i : Fin n ↦ fun ξ : U ↦ N i ξ.1)) :
    (igaMassMatrix m N J V_hat).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (igaMassMatrix_isSymm m N J V_hat)) fun v hv ↦ ?_
  simp only [star_trivial]
  rw [igaMassMatrix_quadForm m N J V_hat hint v]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun ξ ↦ m.density * m.specificHeat * (splineField N v ξ) ^ 2 * J ξ
  have hg_int : IntegrableOn g V_hat := by
    have hsum : g = fun ξ ↦ ∑ p : Fin n × Fin n,
        v p.1 * (m.density * m.specificHeat * N p.1 ξ * N p.2 ξ * J ξ * v p.2) := by
      ext ξ
      dsimp only [g]
      rw [Fintype.sum_prod_type, splineField_def, sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    have hint_sum : ∀ s : Finset (Fin n × Fin n),
        IntegrableOn (fun ξ ↦ ∑ p ∈ s,
          v p.1 * (m.density * m.specificHeat * N p.1 ξ * N p.2 ξ * J ξ * v p.2)) V_hat := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (((hint a.1 a.2).mul_const (v a.2)).const_mul (v a.1)).add ih
    exact hint_sum Finset.univ
  have hg_nonneg : ∀ ξ ∈ V_hat, 0 ≤ g ξ := fun ξ hξ ↦
    mul_nonneg (mul_nonneg m.density_mul_specificHeat_pos.le (sq_nonneg _)) (hJ_nonneg ξ hξ)
  have hcomb_ne : (∑ i : Fin n, v i • fun ξ : U ↦ N i ξ.1) ≠ 0 := by
    intro hzero
    exact hv (funext fun i ↦ (Fintype.linearIndependent_iff.mp hlin v hzero) i)
  obtain ⟨⟨ξ₀, hξ₀U⟩, hξ₀_ne⟩ := Function.ne_iff.mp hcomb_ne
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hξ₀_ne
  have hsp_ne : splineField N v ξ₀ ≠ 0 := by
    rw [splineField_def]
    simpa [mul_comm] using hξ₀_ne
  have hg_pos_ξ₀ : 0 < g ξ₀ :=
    mul_pos (mul_pos m.density_mul_specificHeat_pos (sq_pos_of_ne_zero hsp_ne)) (hJ_pos ξ₀ hξ₀U)
  have hg_cont : ContinuousOn g U := by
    have hsp_cont : ContinuousOn (splineField N v) U := by
      have hsum_cont : ∀ s : Finset (Fin n),
          ContinuousOn (fun ξ ↦ ∑ i ∈ s, N i ξ * v i) U := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact ((hN_cont a).mul continuousOn_const).add ih
      exact hsum_cont Finset.univ
    exact (continuousOn_const.mul (hsp_cont.pow 2)).mul hJ_cont
  have hU_pos : 0 < ∫ ξ in U, g ξ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hU_open.measurableSet fun ξ hξ ↦ hg_nonneg ξ (hUV hξ))
      (hg_int.mono_set hUV)]
    have hsub : U ∩ {ξ | g ξ ≠ 0} ⊆ Function.support g ∩ U := fun ξ hξ ↦ ⟨hξ.2, hξ.1⟩
    have hopen_supp : IsOpen (U ∩ {ξ | g ξ ≠ 0}) :=
      hg_cont.isOpen_inter_preimage hU_open isOpen_ne
    exact lt_of_lt_of_le (hopen_supp.measure_pos volume ⟨ξ₀, hξ₀U, hg_pos_ξ₀.ne'⟩)
      (measure_mono hsub)
  exact lt_of_lt_of_le hU_pos
    (setIntegral_mono_set hg_int (ae_restrict_of_forall_mem hV_meas hg_nonneg)
      (Eventually.of_forall hUV))

/-- **Semi-discrete isogeometric Galerkin ODE system** (`M dT̂/dt + K T̂ = F`): testing the
pulled-back weak form with trial field `T̂_h(ξ, t) = ∑_j N_j(ξ) T̂_j(t)` and test basis `w_h = N_i`
for `i = 0, …, n - 1` yields the matrix-vector system `M *ᵥ dT_hat + K *ᵥ T_hat = F`. -/
theorem iga_galerkin_semi_discrete_system (m : ThermalMedium) {n : ℕ}
    (N : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (N_phys : Fin n → EuclideanSpace ℝ (Fin 3) → ℝ)
    (gradN : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_hat dV_lat : Set (EuclideanSpace ℝ (Fin 3)))
    (μ_lat : Measure (EuclideanSpace ℝ (Fin 3)))
    (q_N : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T_hat dT_hat : Fin n → ℝ)
    (hint_M : ∀ i j, IntegrableOn (fun ξ ↦ m.density * m.specificHeat * N i ξ * N j ξ * J ξ) V_hat)
    (hint_K : ∀ i j, IntegrableOn (fun ξ ↦ m.conductivity * ⟪gradN i ξ, gradN j ξ⟫_ℝ * J ξ) V_hat)
    (hgal : ∀ i : Fin n,
      (∫ ξ in V_hat, m.density * m.specificHeat * (splineField N dT_hat ξ) * N i ξ * J ξ) +
        (∫ ξ in V_hat, m.conductivity *
          ⟪∑ j : Fin n, T_hat j • gradN j ξ, gradN i ξ⟫_ℝ * J ξ) =
      ∫ x in dV_lat, (-q_N x) * N_phys i x ∂μ_lat) :
    igaMassMatrix m N J V_hat *ᵥ dT_hat +
        igaStiffnessMatrix m gradN J V_hat *ᵥ T_hat =
      igaLoadVector N_phys q_N dV_lat μ_lat := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, igaLoadVector_apply]
  have hM_term :
      (∑ j : Fin n, igaMassMatrix m N J V_hat i j * dT_hat j) =
        ∫ ξ in V_hat, m.density * m.specificHeat * (splineField N dT_hat ξ) * N i ξ * J ξ := by
    simp_rw [igaMassMatrix_apply, ← integral_mul_const]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hint_M i j).mul_const (dT_hat j)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [splineField_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hK_term :
      (∑ j : Fin n, igaStiffnessMatrix m gradN J V_hat i j * T_hat j) =
        ∫ ξ in V_hat, m.conductivity * ⟪∑ j : Fin n, T_hat j • gradN j ξ, gradN i ξ⟫_ℝ * J ξ := by
    simp_rw [igaStiffnessMatrix_apply, ← integral_mul_const]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hint_K i j).mul_const (T_hat j)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [sum_inner, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, conj_trivial, real_inner_comm]
    ring
  rw [hM_term, hK_term]
  exact hgal i

private lemma partialDeriv_eq_deriv_line {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {v : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1)) v 0) :
    partialDeriv i f x = v := by
  let e_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ s • e_i) e_i 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e_i
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • e_i) e_i 0 := h1.const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e_i) := by
    simpa [e_i] using hf.hasFDerivAt
  have hcomp := hf0.comp_hasDerivAt 0 hline
  simpa [partialDeriv_apply, Function.comp_def, e_i] using hcomp.unique hd

private lemma hasDerivAt_quad_basis (a b d : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        a * (1 - (1 / 2 + 2 * s)) ^ 2 +
        b * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) +
        d * (1 / 2 + 2 * s) ^ 2)
      (-2 * a + 2 * d) 0 := by
  have hu : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) + 2 * s) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (1 / 2 : ℝ)
  have h1u : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - (1 / 2 + 2 * s)) (-2) 0 := by
    simpa using hu.const_sub (1 : ℝ)
  have hq0 : HasDerivAt (fun s : ℝ ↦ (1 - (1 / 2 + 2 * s)) ^ 2) (-2) 0 := by
    refine (h1u.fun_pow 2).congr_deriv ?_
    norm_num
  have hq1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s))) 0 0 := by
    refine (hu.fun_mul h1u).congr_deriv ?_
    norm_num
  have hq2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 + 2 * s) ^ 2) 2 0 := by
    refine (hu.fun_pow 2).congr_deriv ?_
    norm_num
  have hmid : HasDerivAt (fun s : ℝ ↦ b * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s))) 0 0 := by
    simpa [mul_assoc] using hq1.const_mul b
  have hsum := ((hq0.const_mul a).add hmid).add (hq2.const_mul d)
  refine hsum.congr_deriv ?_
  ring

private lemma quarterCylinderArcPoint_zero_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    quarterCylinderArcPoint ξ 0 =
      ((1 - 2 * ξ) ^ 2 * 1 + 2 * Real.cos (Real.pi / 8) * (2 * ξ) * (1 - 2 * ξ) * 1 +
        (2 * ξ) ^ 2 * (2 - Real.sqrt 2 / 2)) /
      ((1 - 2 * ξ) ^ 2 + 2 * Real.cos (Real.pi / 8) * (2 * ξ) * (1 - 2 * ξ) + (2 * ξ) ^ 2) := by
  simp [quarterCylinderArcPoint_def, NURBS.point_euclidean_apply, NURBS.basis_apply,
    NURBS.weightSum_def, Fin.sum_univ_five, xiClampedBasis_eq_on_Icc_left hξ,
    quarterCylinderWeights_def, quarterCylinderArcCtrl_def]
  ring

private lemma quarterCylinderArcPoint_one_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    quarterCylinderArcPoint ξ 1 =
      (2 * Real.cos (Real.pi / 8) * (2 * ξ) * (1 - 2 * ξ) * (Real.sqrt 2 - 1) +
        (2 * ξ) ^ 2 * (Real.sqrt 2 / 2)) /
      ((1 - 2 * ξ) ^ 2 + 2 * Real.cos (Real.pi / 8) * (2 * ξ) * (1 - 2 * ξ) + (2 * ξ) ^ 2) := by
  simp [quarterCylinderArcPoint_def, NURBS.point_euclidean_apply, NURBS.basis_apply,
    NURBS.weightSum_def, Fin.sum_univ_five, xiClampedBasis_eq_on_Icc_left hξ,
    quarterCylinderWeights_def, quarterCylinderArcCtrl_def]
  ring

private lemma quarterCylinderOuterPoint_zero_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    quarterCylinderOuterPoint ξ 0 = 0 := by
  simp [quarterCylinderOuterPoint_def, NURBS.point_euclidean_apply, NURBS.basis_apply,
    NURBS.weightSum_def, Fin.sum_univ_five, xiClampedBasis_eq_on_Icc_left hξ,
    quarterCylinderWeights_def, quarterCylinderOuterCtrl_def]

private lemma quarterCylinderOuterPoint_one_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    quarterCylinderOuterPoint ξ 1 =
      (2 * Real.cos (Real.pi / 8) * (2 * ξ) * (1 - 2 * ξ) + 2 * (2 * ξ) ^ 2) /
      ((1 - 2 * ξ) ^ 2 + 2 * Real.cos (Real.pi / 8) * (2 * ξ) * (1 - 2 * ξ) + (2 * ξ) ^ 2) := by
  simp [quarterCylinderOuterPoint_def, NURBS.point_euclidean_apply, NURBS.basis_apply,
    NURBS.weightSum_def, Fin.sum_univ_five, xiClampedBasis_eq_on_Icc_left hξ,
    quarterCylinderWeights_def, quarterCylinderOuterCtrl_def]
  ring

/-- **Non-degeneracy of the 3D quarter-cylinder NURBS geometry**: at the interior parameter point
`ξ = (1/4, 1/2, 1/2)`, the Jacobian determinant `J = det(∂x/∂ξ)` of `quarterCylinderSolid` is
strictly positive. -/
theorem quarterCylinderSolid_jacobianDet_pos :
    0 < jacobianDet
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ quarterCylinderSolid (p 0) (p 1) (p 2))
      (!₂[1 / 4, 1 / 2, 1 / 2]) := by
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ quarterCylinderSolid (p 0) (p 1) (p 2)
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 4, 1 / 2, 1 / 2]
  let c := Real.cos (Real.pi / 8)
  let W₀ := (1 - (1 / 2 : ℝ)) ^ 2 + 2 * c * (1 / 2) * (1 - 1 / 2) + (1 / 2 : ℝ) ^ 2
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hW₀_pos : 0 < W₀ := by dsimp only [W₀]; positivity
  have hadd0 : ∀ (s : ℝ) (j : Fin 3),
      (p₀ + s • EuclideanSpace.single j (1 : ℝ)) 0 = if j = 0 then 1 / 4 + s else 1 / 4 := by
    intro s j; fin_cases j <;> simp [p₀]
  have hadd1 : ∀ (s : ℝ) (j : Fin 3),
      (p₀ + s • EuclideanSpace.single j (1 : ℝ)) 1 = if j = 1 then 1 / 2 + s else 1 / 2 := by
    intro s j; fin_cases j <;> simp [p₀]
  have hadd2 : ∀ (s : ℝ) (j : Fin 3),
      (p₀ + s • EuclideanSpace.single j (1 : ℝ)) 2 = if j = 2 then 1 / 2 + s else 1 / 2 := by
    intro s j; fin_cases j <;> simp [p₀]
  have hdiff2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ q 2) p₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt).const_mul (2 : ℝ)
  have hJ20 : gradMatrix Φ p₀ 2 0 = 0 := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff2 ?_
    have hconst : (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) =
        fun _ ↦ (2 : ℝ) * (1 / 2 : ℝ) := by
      ext s
      change 2 * (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = _
      simp [hadd2]
    rw [hconst]; exact hasDerivAt_const 0 _
  have hJ21 : gradMatrix Φ p₀ 2 1 = 0 := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff2 ?_
    have hconst : (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2) =
        fun _ ↦ (2 : ℝ) * (1 / 2 : ℝ) := by
      ext s
      change 2 * (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = _
      simp [hadd2]
    rw [hconst]; exact hasDerivAt_const 0 _
  have hJ22 : gradMatrix Φ p₀ 2 2 = 2 := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff2 ?_
    have hline : (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2) =
        fun s ↦ 2 * (1 / 2 + s) := by
      ext s
      change 2 * (p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = _
      simp [hadd2]
    rw [hline]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
    simpa using hd.const_mul (2 : ℝ)
  have hdiff0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ q 0) p₀ := by
    let g0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦
      (1 - q 1) * (((1 - 2 * q 0) ^ 2 * 1 + 2 * c * (2 * q 0) * (1 - 2 * q 0) * 1 +
        (2 * q 0) ^ 2 * (2 - Real.sqrt 2 / 2)) /
        ((1 - 2 * q 0) ^ 2 + 2 * c * (2 * q 0) * (1 - 2 * q 0) + (2 * q 0) ^ 2))
    have hev0 : (fun q ↦ Φ q 0) =ᶠ[𝓝 p₀] g0 := by
      filter_upwards [Metric.ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1 / 8)] with q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      have hq0_abs : |q 0 - p₀ 0| < 1 / 8 :=
        lt_of_le_of_lt (PiLp.norm_apply_le (q - p₀) 0) hq
      rw [abs_lt] at hq0_abs
      have hp00 : p₀ 0 = 1 / 4 := rfl
      have hξ : q 0 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      change (1 - q 1) * quarterCylinderArcPoint (q 0) 0 +
        q 1 * quarterCylinderOuterPoint (q 0) 0 = g0 q
      rw [quarterCylinderArcPoint_zero_left hξ, quarterCylinderOuterPoint_zero_left hξ]
      dsimp only [g0, c]; ring
    have hg0_diff : DifferentiableAt ℝ g0 p₀ := by
      dsimp only [g0]
      have hproj0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) p₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
      have hproj1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) p₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
      have hden_ne : (1 - 2 * p₀ 0) ^ 2 + 2 * c * (2 * p₀ 0) * (1 - 2 * p₀ 0) +
          (2 * p₀ 0) ^ 2 ≠ 0 := by
        have hp00 : p₀ 0 = 1 / 4 := rfl
        rw [hp00]; norm_num; linarith [hW₀_pos]
      fun_prop (disch := assumption)
    exact hg0_diff.congr_of_eventuallyEq hev0
  have hdiff1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ q 1) p₀ := by
    let g1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦
      (1 - q 1) * ((2 * c * (2 * q 0) * (1 - 2 * q 0) * (Real.sqrt 2 - 1) +
        (2 * q 0) ^ 2 * (Real.sqrt 2 / 2)) /
        ((1 - 2 * q 0) ^ 2 + 2 * c * (2 * q 0) * (1 - 2 * q 0) + (2 * q 0) ^ 2)) +
      q 1 * ((2 * c * (2 * q 0) * (1 - 2 * q 0) + 2 * (2 * q 0) ^ 2) /
        ((1 - 2 * q 0) ^ 2 + 2 * c * (2 * q 0) * (1 - 2 * q 0) + (2 * q 0) ^ 2))
    have hev1 : (fun q ↦ Φ q 1) =ᶠ[𝓝 p₀] g1 := by
      filter_upwards [Metric.ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1 / 8)] with q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      have hq0_abs : |q 0 - p₀ 0| < 1 / 8 :=
        lt_of_le_of_lt (PiLp.norm_apply_le (q - p₀) 0) hq
      rw [abs_lt] at hq0_abs
      have hp00 : p₀ 0 = 1 / 4 := rfl
      have hξ : q 0 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      change (1 - q 1) * quarterCylinderArcPoint (q 0) 1 +
        q 1 * quarterCylinderOuterPoint (q 0) 1 = g1 q
      rw [quarterCylinderArcPoint_one_left hξ, quarterCylinderOuterPoint_one_left hξ]
    have hg1_diff : DifferentiableAt ℝ g1 p₀ := by
      dsimp only [g1]
      have hproj0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) p₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
      have hproj1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) p₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
      have hden_ne : (1 - 2 * p₀ 0) ^ 2 + 2 * c * (2 * p₀ 0) * (1 - 2 * p₀ 0) +
          (2 * p₀ 0) ^ 2 ≠ 0 := by
        have hp00 : p₀ 0 = 1 / 4 := rfl
        rw [hp00]; norm_num; linarith [hW₀_pos]
      fun_prop (disch := assumption)
    exact hg1_diff.congr_of_eventuallyEq hev1
  have hJ02 : gradMatrix Φ p₀ 0 2 = 0 := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff0 ?_
    have hconst : (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0) =
        fun _ ↦ quarterCylinderTopSurface (1 / 4) (1 / 2) 0 := by
      ext s
      change quarterCylinderTopSurface
        ((p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0)
        ((p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1) 0 = _
      simp [hadd0, hadd1]
    rw [hconst]; exact hasDerivAt_const 0 _
  have hJ12 : gradMatrix Φ p₀ 1 2 = 0 := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff1 ?_
    have hconst : (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1) =
        fun _ ↦ quarterCylinderTopSurface (1 / 4) (1 / 2) 1 := by
      ext s
      change quarterCylinderTopSurface
        ((p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0)
        ((p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1) 1 = _
      simp [hadd0, hadd1]
    rw [hconst]; exact hasDerivAt_const 0 _
  have hW_deriv :
      HasDerivAt
        (fun s : ℝ ↦
          (1 - (1 / 2 + 2 * s)) ^ 2 + 2 * c * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) +
            (1 / 2 + 2 * s) ^ 2)
        0 0 := by
    simpa using hasDerivAt_quad_basis 1 (2 * c) 1
  have hJ00 : gradMatrix Φ p₀ 0 0 = (1 - Real.sqrt 2 / 2) / W₀ := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff0 ?_
    let g : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * (((1 - (1 / 2 + 2 * s)) ^ 2 * 1 + 2 * c * (1 / 2 + 2 * s) *
        (1 - (1 / 2 + 2 * s)) * 1 + (1 / 2 + 2 * s) ^ 2 * (2 - Real.sqrt 2 / 2)) /
        ((1 - (1 / 2 + 2 * s)) ^ 2 + 2 * c * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) +
          (1 / 2 + 2 * s) ^ 2))
    have hev :
        (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) =ᶠ[𝓝 0] g := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
      have hξ : 1 / 4 + s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      change (1 - (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) *
        quarterCylinderArcPoint ((p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) 0 +
        (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 *
        quarterCylinderOuterPoint ((p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) 0 = g s
      simp only [hadd0, hadd1, ↓reduceIte, zero_ne_one]
      rw [quarterCylinderArcPoint_zero_left hξ, quarterCylinderOuterPoint_zero_left hξ]
      dsimp only [g, c]
      have h2ξ : 2 * (1 / 4 + s) = 1 / 2 + 2 * s := by ring
      rw [h2ξ]; ring
    have hg_deriv : HasDerivAt g ((1 - Real.sqrt 2 / 2) / W₀) 0 := by
      have hnum :
          HasDerivAt
            (fun s : ℝ ↦
              (1 - (1 / 2 + 2 * s)) ^ 2 * 1 + 2 * c * (1 / 2 + 2 * s) *
                (1 - (1 / 2 + 2 * s)) * 1 + (1 / 2 + 2 * s) ^ 2 * (2 - Real.sqrt 2 / 2))
            (-2 * 1 + 2 * (2 - Real.sqrt 2 / 2)) 0 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          hasDerivAt_quad_basis 1 (2 * c) (2 - Real.sqrt 2 / 2)
      have hW_ne :
          (1 - (1 / 2 + 2 * (0 : ℝ))) ^ 2 + 2 * c * (1 / 2 + 2 * 0) *
            (1 - (1 / 2 + 2 * 0)) + (1 / 2 + 2 * 0) ^ 2 ≠ 0 := by
        simpa [W₀] using hW₀_pos.ne'
      have hd := (hnum.div hW_deriv hW_ne).const_mul (1 / 2 : ℝ)
      refine hd.congr_deriv ?_
      have hW0_eq :
          (1 - (1 / 2 + 2 * (0 : ℝ))) ^ 2 + 2 * c * (1 / 2 + 2 * 0) *
            (1 - (1 / 2 + 2 * 0)) + (1 / 2 + 2 * 0) ^ 2 = W₀ := by
        dsimp only [W₀]; ring
      rw [hW0_eq]
      field_simp [hW₀_pos.ne']
      ring
    exact hg_deriv.congr_of_eventuallyEq hev
  have hJ01 : gradMatrix Φ p₀ 0 1 = -quarterCylinderArcPoint (1 / 4) 0 := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff0 ?_
    have hline_fun :
        (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) =
          fun s ↦ (1 - (1 / 2 + s)) * quarterCylinderArcPoint (1 / 4) 0 := by
      ext s
      have hout0 : quarterCylinderOuterPoint (1 / 4) 0 = 0 :=
        quarterCylinderOuterPoint_zero_left ⟨by norm_num, by norm_num⟩
      change (1 - (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) *
        quarterCylinderArcPoint ((p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) 0 +
        (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 *
        quarterCylinderOuterPoint ((p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) 0 = _
      simp only [hadd0, hadd1, ↓reduceIte, one_ne_zero]
      rw [hout0, mul_zero, add_zero]
    rw [hline_fun]
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - ((1 / 2 : ℝ) + s)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).const_sub (1 : ℝ)
    simpa using h1.mul_const (quarterCylinderArcPoint (1 / 4) 0)
  have hJ10 : gradMatrix Φ p₀ 1 0 = (Real.sqrt 2 / 2 + 2) / W₀ := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff1 ?_
    let g : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * (((2 * c * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) * (Real.sqrt 2 - 1) +
        (1 / 2 + 2 * s) ^ 2 * (Real.sqrt 2 / 2)) +
        (2 * c * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) + 2 * (1 / 2 + 2 * s) ^ 2)) /
        ((1 - (1 / 2 + 2 * s)) ^ 2 + 2 * c * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) +
          (1 / 2 + 2 * s) ^ 2))
    have hev :
        (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) =ᶠ[𝓝 0] g := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
      have hξ : 1 / 4 + s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      change (1 - (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) *
        quarterCylinderArcPoint ((p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) 1 +
        (p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 *
        quarterCylinderOuterPoint ((p₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) 1 = g s
      simp only [hadd0, hadd1, ↓reduceIte, zero_ne_one]
      rw [quarterCylinderArcPoint_one_left hξ, quarterCylinderOuterPoint_one_left hξ]
      dsimp only [g, c]
      have h2ξ : 2 * (1 / 4 + s) = 1 / 2 + 2 * s := by ring
      rw [h2ξ]; ring
    have hg_deriv : HasDerivAt g ((Real.sqrt 2 / 2 + 2) / W₀) 0 := by
      have hnum :
          HasDerivAt
            (fun s : ℝ ↦
              (2 * c * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) * (Real.sqrt 2 - 1) +
                (1 / 2 + 2 * s) ^ 2 * (Real.sqrt 2 / 2)) +
              (2 * c * (1 / 2 + 2 * s) * (1 - (1 / 2 + 2 * s)) + 2 * (1 / 2 + 2 * s) ^ 2))
            (-2 * 0 + 2 * (Real.sqrt 2 / 2 + 2)) 0 := by
        refine (hasDerivAt_quad_basis 0 (2 * c * (Real.sqrt 2 - 1) + 2 * c)
          (Real.sqrt 2 / 2 + 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by ring)
      have hW_ne :
          (1 - (1 / 2 + 2 * (0 : ℝ))) ^ 2 + 2 * c * (1 / 2 + 2 * 0) *
            (1 - (1 / 2 + 2 * 0)) + (1 / 2 + 2 * 0) ^ 2 ≠ 0 := by
        simpa [W₀] using hW₀_pos.ne'
      have hd := (hnum.div hW_deriv hW_ne).const_mul (1 / 2 : ℝ)
      refine hd.congr_deriv ?_
      have hW0_eq :
          (1 - (1 / 2 + 2 * (0 : ℝ))) ^ 2 + 2 * c * (1 / 2 + 2 * 0) *
            (1 - (1 / 2 + 2 * 0)) + (1 / 2 + 2 * 0) ^ 2 = W₀ := by
        dsimp only [W₀]; ring
      rw [hW0_eq]
      field_simp [hW₀_pos.ne']
      ring
    exact hg_deriv.congr_of_eventuallyEq hev
  have hJ11 : gradMatrix Φ p₀ 1 1 =
      quarterCylinderOuterPoint (1 / 4) 1 - quarterCylinderArcPoint (1 / 4) 1 := by
    rw [gradMatrix_apply]
    refine partialDeriv_eq_deriv_line hdiff1 ?_
    have hline_fun :
        (fun s : ℝ ↦ Φ (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) =
          fun s ↦ (1 - (1 / 2 + s)) * quarterCylinderArcPoint (1 / 4) 1 +
            (1 / 2 + s) * quarterCylinderOuterPoint (1 / 4) 1 := by
      ext s
      change (1 - (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) *
        quarterCylinderArcPoint ((p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) 1 +
        (p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 *
        quarterCylinderOuterPoint ((p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) 1 = _
      simp [hadd0, hadd1]
    rw [hline_fun]
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - ((1 / 2 : ℝ) + s)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
    refine ((h1.mul_const (quarterCylinderArcPoint (1 / 4) 1)).add
      (h2.mul_const (quarterCylinderOuterPoint (1 / 4) 1))).congr_deriv ?_
    ring
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hJ00_pos : 0 < gradMatrix Φ p₀ 0 0 := by
    rw [hJ00]
    exact div_pos (by linarith) hW₀_pos
  have hJ10_pos : 0 < gradMatrix Φ p₀ 1 0 := by
    rw [hJ10]
    exact div_pos (by linarith) hW₀_pos
  have harc0_pos : 0 < quarterCylinderArcPoint (1 / 4) 0 := by
    rw [quarterCylinderArcPoint_zero_left ⟨by norm_num, by norm_num⟩]
    have hden : 0 < (1 - 2 * (1 / 4 : ℝ)) ^ 2 +
        2 * Real.cos (Real.pi / 8) * (2 * (1 / 4)) * (1 - 2 * (1 / 4)) + (2 * (1 / 4)) ^ 2 := by
      dsimp only [c] at hc_pos; linarith
    refine div_pos ?_ hden
    dsimp only [c] at hc_pos; linarith
  have hJ11_pos : 0 < gradMatrix Φ p₀ 1 1 := by
    rw [hJ11, quarterCylinderOuterPoint_one_left ⟨by norm_num, by norm_num⟩,
      quarterCylinderArcPoint_one_left ⟨by norm_num, by norm_num⟩, ← sub_div]
    have hden : 0 < (1 - 2 * (1 / 4 : ℝ)) ^ 2 +
        2 * Real.cos (Real.pi / 8) * (2 * (1 / 4)) * (1 - 2 * (1 / 4)) + (2 * (1 / 4)) ^ 2 := by
      dsimp only [c] at hc_pos; linarith
    refine div_pos ?_ hden
    dsimp only [c] at hc_pos
    nlinarith
  rw [jacobianDet_def, Matrix.det_fin_three, hJ02, hJ12, hJ20, hJ21, hJ22, hJ01]
  have hterm1 : 0 < gradMatrix Φ p₀ 0 0 * gradMatrix Φ p₀ 1 1 * 2 := by
    positivity
  have hterm2 :
      0 < quarterCylinderArcPoint (1 / 4) 0 * gradMatrix Φ p₀ 1 0 * 2 := by
    positivity
  linarith

end IsogeometricGalerkin

/-! ### 4. Benchmark Error Metrics and Continuous Offset Contour Laser Scan -/

section BenchmarkMetricsAndContourScan

/-- Relative temperature prediction error `e_r = |T̂ - T_ref| / |T_ref|`. -/
def relativeTempError (T_hat T_ref : ℝ) : ℝ :=
  |T_hat - T_ref| / |T_ref|

/-- Definitional unfolding of `relativeTempError`. -/
theorem relativeTempError_def (T_hat T_ref : ℝ) :
    relativeTempError T_hat T_ref = |T_hat - T_ref| / |T_ref| := rfl

/-- When `0 < T_ref`, `relativeTempError T_hat T_ref = |T_hat - T_ref| / T_ref`. -/
theorem relativeTempError_of_pos (T_hat : ℝ) {T_ref : ℝ} (hpos : 0 < T_ref) :
    relativeTempError T_hat T_ref = |T_hat - T_ref| / T_ref := by
  rw [relativeTempError_def, abs_of_pos hpos]

/-- Non-dimensional minimum element size `l_e = l_min / r_laser`. -/
def normalizedElementSize (l_min r_laser : ℝ) : ℝ :=
  l_min / r_laser

/-- Definitional unfolding of `normalizedElementSize`. -/
theorem normalizedElementSize_def (l_min r_laser : ℝ) :
    normalizedElementSize l_min r_laser = l_min / r_laser := rfl

/-- Point on the offset quarter-circle laser contour scan path at offset distance `offset` from
the inner cylindrical arc of radius `1` centered at `(2, 0)` on the top plane `x_3 = 2`,
parameterized by angle `θ` relative to the `x_2`-axis. -/
def offsetArcPoint (offset θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 - (1 + offset) * Real.sin θ, (1 + offset) * Real.cos θ, 2]

/-- Definitional unfolding of `offsetArcPoint`. -/
theorem offsetArcPoint_def (offset θ : ℝ) :
    offsetArcPoint offset θ =
      !₂[2 - (1 + offset) * Real.sin θ, (1 + offset) * Real.cos θ, 2] := rfl

/-- At `offset = 1 / 10` (`100 μm`) and `θ = π / 4`, `offsetArcPoint` coincides with
`benchmarkLaserSource`. -/
theorem offsetArcPoint_pi_div_four_eq_benchmarkLaserSource :
    offsetArcPoint (1 / 10) (Real.pi / 4) = benchmarkLaserSource := by
  ext d
  fin_cases d <;>
    simp [offsetArcPoint_def, benchmarkLaserSource_def, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- **Exact offset distance theorem**: for `offset ≥ 0`, the Euclidean distance from
`offsetArcPoint offset θ` to the corresponding radial projection `offsetArcPoint 0 θ` on the unit
quarter-circle equals `offset`, and `offset` is a sharp lower bound for the distance to any point
on the unit circle `(p 0 - 2)^2 + (p 1)^2 = 1` in `x_3 = 2`. -/
theorem offsetArcPoint_dist_to_unit_arc {offset : ℝ} (hoff : 0 ≤ offset) (θ : ℝ) :
    dist (offsetArcPoint offset θ) (offsetArcPoint 0 θ) = offset ∧
      ∀ p : EuclideanSpace ℝ (Fin 3),
        (p 0 - 2) ^ 2 + (p 1) ^ 2 = 1 → p 2 = 2 →
          offset ≤ dist (offsetArcPoint offset θ) p := by
  refine ⟨?_, ?_⟩
  · have h0 : dist (offsetArcPoint offset θ 0) (offsetArcPoint 0 θ 0) ^ 2 =
        (offset * Real.sin θ) ^ 2 := by
      rw [offsetArcPoint_def, offsetArcPoint_def, Real.dist_eq, sq_abs]
      change ((2 - (1 + offset) * Real.sin θ) - (2 - (1 + 0) * Real.sin θ)) ^ 2 = _
      ring
    have h1 : dist (offsetArcPoint offset θ 1) (offsetArcPoint 0 θ 1) ^ 2 =
        (offset * Real.cos θ) ^ 2 := by
      rw [offsetArcPoint_def, offsetArcPoint_def, Real.dist_eq, sq_abs]
      change ((1 + offset) * Real.cos θ - (1 + 0) * Real.cos θ) ^ 2 = _
      ring
    have h2 : dist (offsetArcPoint offset θ 2) (offsetArcPoint 0 θ 2) ^ 2 = 0 := by
      rw [offsetArcPoint_def, offsetArcPoint_def, Real.dist_eq, sq_abs]
      change ((2 : ℝ) - 2) ^ 2 = 0
      ring
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, h0, h1, h2]
    have htrig :
        (offset * Real.sin θ) ^ 2 + (offset * Real.cos θ) ^ 2 + 0 = offset ^ 2 := by
      calc (offset * Real.sin θ) ^ 2 + (offset * Real.cos θ) ^ 2 + 0
          = offset ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = offset ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
        _ = offset ^ 2 := mul_one _
    rw [htrig, Real.sqrt_sq hoff]
  · intro p hp_circ hp2
    let u0 := -Real.sin θ
    let u1 := Real.cos θ
    let v0 := p 0 - 2
    let v1 := p 1
    have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
      dsimp only [u0, u1]
      linear_combination Real.sin_sq_add_cos_sq θ
    have hv_sq : v0 ^ 2 + v1 ^ 2 = 1 := hp_circ
    have hcs : (u0 * v0 + u1 * v1) ^ 2 ≤ (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by
      nlinarith [sq_nonneg (u0 * v1 - u1 * v0)]
    rw [hu_sq, hv_sq, mul_one] at hcs
    have huv_le : u0 * v0 + u1 * v1 ≤ 1 := by nlinarith
    have hdist_sq :
        offset ^ 2 ≤ dist (offsetArcPoint offset θ) p ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      have hd0 : dist (offsetArcPoint offset θ 0) (p 0) ^ 2 = ((1 + offset) * u0 - v0) ^ 2 := by
        rw [offsetArcPoint_def, Real.dist_eq, sq_abs]
        change (2 - (1 + offset) * Real.sin θ - p 0) ^ 2 = _
        dsimp only [u0, v0]
        ring
      have hd1 : dist (offsetArcPoint offset θ 1) (p 1) ^ 2 = ((1 + offset) * u1 - v1) ^ 2 := by
        rw [offsetArcPoint_def, Real.dist_eq, sq_abs]
        change ((1 + offset) * Real.cos θ - p 1) ^ 2 = _
        dsimp only [u1, v1]
      have hd2 : dist (offsetArcPoint offset θ 2) (p 2) ^ 2 = 0 := by
        simp [offsetArcPoint_def, hp2]
      rw [hd0, hd1, hd2]
      have hexp :
          ((1 + offset) * u0 - v0) ^ 2 + ((1 + offset) * u1 - v1) ^ 2 + 0 =
            (1 + offset) ^ 2 * (u0 ^ 2 + u1 ^ 2) - 2 * (1 + offset) * (u0 * v0 + u1 * v1) +
              (v0 ^ 2 + v1 ^ 2) := by ring
      rw [hexp, hu_sq, hv_sq]
      nlinarith
    nlinarith [dist_nonneg (x := offsetArcPoint offset θ) (y := p)]

/-- Discrete point heat source `I` along the `100 μm`-offset circular contour scan path
(`v = 500 mm/s`, `Δt = 1e-5 s`, `P = 82.5 W`, `A = 0.77`, `r = 0.02 mm`). -/
def contourScanSource (i : ℕ) : PointHeatSource where
  position := offsetArcPoint (1 / 10) ((i : ℝ) * (500 * 1e-5 / (1 + 1 / 10)))
  activationTime := (i : ℝ) * 1e-5
  power := 82.5
  pulseDuration := 1e-5
  absorptivity := 0.77
  spotRadius := 2e-2
  power_nonneg := by norm_num
  pulseDuration_pos := by norm_num
  absorptivity_nonneg := by norm_num
  spotRadius_pos := by norm_num

/-- `N`-source discrete array for the continuous offset contour laser scan. -/
def contourScanSources (N : ℕ) : Fin N → PointHeatSource :=
  fun i ↦ contourScanSource i.1

/-- Causal truncation for the continuous contour laser scan: whenever
`t ≤ K * 1e-5 - (2e-2)^2 / (8 * α)`, all sources `i ≥ K` have modified activation time
`τ^(i) ≥ t` and contribute zero to `superposedSourceTemp`. -/
theorem contourScanSources_causal_truncation (m : ThermalMedium) {N K : ℕ} (hK : K ≤ N)
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : t ≤ (K : ℝ) * 1e-5 - (2e-2 : ℝ) ^ 2 / (8 * m.thermalDiffusivity)) :
    superposedSourceTemp m (contourScanSources N) K hK x t =
      ∑ i : Fin N, pointSourceTemp m (contourScanSources N i) x t := by
  refine superposedSourceTemp_eq_sum_all m (contourScanSources N) K hK x t fun i hi ↦ ?_
  have hmod :
      (K : ℝ) * 1e-5 - (2e-2 : ℝ) ^ 2 / (8 * m.thermalDiffusivity) ≤
        (contourScanSources N i).modifiedTime m := by
    rw [PointHeatSource.modifiedTime_def]
    change (K : ℝ) * 1e-5 - (2e-2 : ℝ) ^ 2 / (8 * m.thermalDiffusivity) ≤
      (i.1 : ℝ) * 1e-5 - (2e-2 : ℝ) ^ 2 / (8 * m.thermalDiffusivity)
    have hi_cast : (K : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hi
    nlinarith
  exact ht.trans hmod

end BenchmarkMetricsAndContourScan

end Papers.arxiv_2511_20432

end
