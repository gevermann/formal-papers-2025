module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.AsymptoticFluxConstraint
public import Papers.arxiv_2502_16151.MomentumMapVariation
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.UnitSphere

/-!
# Sharpness of the `O(r⁻¹/²)` Gauge-Parameter Decay Rate

Formalization of the `U(1)` sharpness witness for the `O(r⁻³/²⁻ε)` vs. `O(r⁻¹/²)` boundary-flux
decay condition in Section 4.1 (`arXiv:2502.16151v4`, `SciPostversion2__1_.tex:412`):

* `exists_slow_decay_sphereBoundaryWedgePairing_not_tendsto_zero`: an `O(r⁻⁷/⁴)` electric field
  paired with a gauge parameter `ξ → 0` at infinity such that `∫_{r S²} κ(E ∧ ξ) → +∞`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

section AsymptoticFluxSharpness
open scoped Topology
/-- Local `Fact` recording `finrank ℝ Space3 = 2 + 1`. -/
local instance instFactFinrankSpace3Sharpness : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  ⟨by simp⟩
/-- Local `Fact` recording `finrank ℝ Space3 = 3`. -/
local instance instFactFinrankSpace3SharpnessThree : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨by simp⟩

/-- **Necessity of the `O(r^{-1/2})` rate on `ξ` when `E = O(r^{-3/2-ε})`**: for `G = Circle`,
there exist smooth `E` with `‖E(x)‖ ≤ C_E ‖x‖^{-7/4}` and smooth `ξ → 0` at infinity
with `sphereBoundaryWedgePairing κ E ξ R → +∞` (`SciPostversion2__1_.tex:412`). -/
theorem exists_slow_decay_sphereBoundaryWedgePairing_not_tendsto_zero :
    ∃ (κ : AdjointLieFiber (𝓡 1) Circle →L[ℝ] AdjointLieFiber (𝓡 1) Circle →L[ℝ] ℝ),
      IsSymmPosDefPairing (𝓡 1) Circle κ ∧ IsAdInvariantPairing (𝓡 1) Circle κ ∧
      ∃ (E : TauCeti.SmoothForm 𝓘(ℝ, Space3) Space3 (AdjointLieFiber (𝓡 1) Circle) 2)
        (ξ : C^∞⟮𝓘(ℝ, Space3), Space3;
          𝓘(ℝ, AdjointLieFiber (𝓡 1) Circle), AdjointLieFiber (𝓡 1) Circle⟯)
        (ε C_E R₀ : ℝ), 0 < ε ∧ 0 < R₀ ∧
        (∀ x : Space3, R₀ ≤ ‖x‖ → ‖E.1 x‖ ≤ C_E * ‖x‖ ^ (-(3 : ℝ) / 2 - ε)) ∧
        Filter.Tendsto ξ (Filter.cocompact Space3) (𝓝 0) ∧
        Filter.Tendsto (sphereBoundaryWedgePairing κ E ξ) Filter.atTop Filter.atTop ∧
        ¬ Filter.Tendsto (sphereBoundaryWedgePairing κ E ξ) Filter.atTop (𝓝 0) := by
  obtain ⟨κ, hsym, hκ⟩ := exists_adjointInvariantPairing (𝓡 1) Circle
  let c₀ : AdjointLieFiber (𝓡 1) Circle := ⟨circleUnitGenerator⟩
  have hc₀_pos : 0 < κ c₀ c₀ :=
    ((isSymmPosDefPairing_def _ _ _).mp hsym).2 c₀ fun h0 ↦
      circleUnitGenerator_ne_zero (congrArg AdjointLieFiber.val h0)
  let baseFn : Space3 → ℝ := fun x ↦ 1 + ⟪x, x⟫
  have hbc : ContDiff ℝ ∞ baseFn := contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
  have hbp (x) : 0 < baseFn x := add_pos_of_pos_of_nonneg zero_lt_one real_inner_self_nonneg
  let g₁ : Space3 → ℝ := fun x ↦ baseFn x ^ (-(11 : ℝ) / 8)
  let g₂ : Space3 → ℝ := fun x ↦ baseFn x ^ (-(1 / 16 : ℝ))
  have hg₁ : ContDiff ℝ ∞ g₁ := hbc.rpow_const_of_ne fun x ↦ (hbp x).ne'
  have hg₂ : ContDiff ℝ ∞ g₂ := hbc.rpow_const_of_ne fun x ↦ (hbp x).ne'
  let E := TauCeti.SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ c₀)
    ⟨fun x ↦ g₁ x • radialTwoForm.1 x, (TauCeti.isSmoothForm_modelSpace_iff.mpr (hg₁.smul
      (TauCeti.isSmoothForm_modelSpace_iff.mp radialTwoForm.isSmoothForm))).mem_smoothBundleForms⟩
  let ξ : C^∞⟮𝓘(ℝ, Space3), Space3; 𝓘(ℝ, AdjointLieFiber (𝓡 1) Circle),
      AdjointLieFiber (𝓡 1) Circle⟯ := ⟨fun x ↦ g₂ x • c₀, hg₂.contMDiff.smul contMDiff_const⟩
  have hE_bound (x : Space3) (hx : 1 ≤ ‖x‖) :
      ‖E.1 x‖ ≤ ‖c₀‖ * ‖x‖ ^ (-(3 : ℝ) / 2 - (1 : ℝ) / 4) := by
    have hxp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
    have hE_norm : ‖E.1 x‖ ≤ ‖c₀‖ * (g₁ x * ‖x‖) := by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (hbp x).le _) hxp.le)) fun v ↦ ?_
      rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      have hrad : |radialTwoForm.1 x v| ≤ ‖x‖ * ∏ i : Fin 2, ‖v i‖ := by
        rw [show radialTwoForm.1 x v = stdSpace3Orientation.volumeForm ![x, v 0, v 1] by
          conv_lhs => rw [← FinVec.etaExpand_eq v]; exact radialTwoForm_apply x (v 0) (v 1)]
        refine (stdSpace3Orientation.abs_volumeForm_apply_le _).trans_eq ?_
        rw [Fin.prod_univ_three, Fin.prod_univ_two]; simp only [norm_tangentSpace_vectorSpace]
        exact mul_assoc ‖x‖ _ _
      change ‖(g₁ x * radialTwoForm.1 x v) • c₀‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hbp x).le _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad
        (Real.rpow_nonneg (hbp x).le _)) (norm_nonneg c₀)).trans_eq (by ring)
    have hg₁_le : g₁ x ≤ ‖x‖ ^ (-(11 : ℝ) / 4) :=
      (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxp) (by
        dsimp [baseFn]; rw [real_inner_self_eq_norm_sq]; linarith) (by norm_num)).trans_eq (by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxp.le]; congr 1; norm_num)
    refine hE_norm.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₁_le hxp.le)
      (norm_nonneg _)).trans_eq ?_)
    conv_lhs => rhs; rhs; rw [← Real.rpow_one ‖x‖]
    rw [← Real.rpow_add hxp]; congr 2; norm_num
  have hξ_lim : Filter.Tendsto ξ (Filter.cocompact Space3) (𝓝 0) := by
    change Filter.Tendsto (fun x ↦ g₂ x • c₀) (Filter.cocompact Space3) (𝓝 0)
    simpa only [zero_smul, Function.comp_def, g₂] using ((tendsto_rpow_neg_atTop
      (by norm_num : (0 : ℝ) < 1 / 16)).comp ((Filter.tendsto_atTop_add_const_left _ 1
        ((Filter.tendsto_pow_atTop two_ne_zero).comp ((tendsto_dist_right_cocompact_atTop
          (0 : Space3)).congr fun x ↦ dist_zero_right x))).congr fun x ↦ by
        dsimp [baseFn]; rw [real_inner_self_eq_norm_sq])).smul_const c₀
  have hpair_eq (R : ℝ) (hR : 0 ≤ R) : sphereBoundaryWedgePairing κ E ξ R =
      4 * Real.pi * κ c₀ c₀ * R ^ 3 * (1 + R ^ 2) ^ (-(23 : ℝ) / 16) := by
    let f : CompactBoundary3 → Space3 := fun p ↦ R • (p : Space3)
    let C := κ c₀ c₀ * R ^ 3 * (1 + R ^ 2) ^ (-(23 : ℝ) / 16)
    have hpull : TauCeti.mpullback (𝓡 2) 𝓘(ℝ, Space3) f
        (TauCeti.SmoothForm.wedgeWith κ E (TauCeti.SmoothForm.ofFunction ξ)).1 =
        C • stdSpace3Orientation.sphereVolumeForm.1 := by
      ext p v; rw [TauCeti.mpullback_apply, TauCeti.SmoothForm.wedgeWith_apply_zero_right,
        TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply,
        TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply]
      change κ ((g₁ (f p) * radialTwoForm.1 (f p) _) • c₀) (g₂ (f p) • c₀) =
        C * stdSpace3Orientation.sphereVolumeForm.1 p v
      have hn2 : ⟪f p, f p⟫ = R ^ 2 := by
        dsimp [f]; rw [real_inner_self_eq_norm_sq, norm_smul_unitSphere R hR p]
      have hgp : g₁ (f p) * g₂ (f p) = (1 + R ^ 2) ^ (-(23 : ℝ) / 16) := by
        dsimp [g₁, g₂, baseFn]; rw [hn2, ← Real.rpow_add (by positivity)]; congr 1; norm_num
      let d := fun i ↦ mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) p (v i)
      have hrad_eval : radialTwoForm.1 (f p) (fun i ↦ mfderiv (𝓡 2) 𝓘(ℝ, Space3) f p (v i)) =
          R ^ 3 * stdSpace3Orientation.sphereVolumeForm.1 p v := by
        dsimp only [f]; simp_rw [mfderiv_sphere_smul]; rw [← FinVec.etaExpand_eq (fun i ↦ R • d i)]
        change radialTwoForm.1 (R • (p : Space3)) ![R • d 0, R • d 1] = _
        rw [radialTwoForm_apply, Orientation.sphereVolumeForm_apply, show ![R • (p : Space3),
            R • d 0, R • d 1] = fun j ↦ (fun _ : Fin 3 ↦ R) j • Fin.cons (p : Space3) d j
            from funext fun j ↦ by fin_cases j <;> rfl,
          stdSpace3Orientation.volumeForm.map_smul_univ (fun _ : Fin 3 ↦ R), smul_eq_mul,
          Finset.prod_const, Finset.card_fin]
      simp only [map_smul, smul_apply, smul_eq_mul, hrad_eval]; dsimp [C]; rw [← hgp]; ring
    rw [sphereBoundaryWedgePairing_def, hpull, TauCeti.integralTopForm_smul,
      Orientation.integralTopForm_sphereOrientation_sphereVolumeForm stdSpace3Orientation]; ring
  have htop : Filter.Tendsto (sphereBoundaryWedgePairing κ E ξ) Filter.atTop Filter.atTop := by
    let C₀ := 4 * Real.pi * κ c₀ c₀ * 2 ^ (-(23 : ℝ) / 16); have hC₀ : 0 < C₀ := by positivity
    refine Filter.tendsto_atTop_mono' _ ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul_atTop hC₀)
    have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hrpow_ge :
        2 ^ (-(23 : ℝ) / 16) * R ^ (-(23 : ℝ) / 8) ≤ (1 + R ^ 2) ^ (-(23 : ℝ) / 16) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + R ^ 2)
        (by nlinarith : 1 + R ^ 2 ≤ 2 * R ^ 2) (by norm_num : (-(23 : ℝ) / 16) ≤ 0)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg R)] at h1
      conv_lhs at h1 => rhs; rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hRp.le,
        show ((2 : ℕ) : ℝ) * (-(23 : ℝ) / 16) = -(23 : ℝ) / 8 by norm_num]
      exact h1
    rw [hpair_eq R hRp.le, ← Real.rpow_natCast R 3]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hrpow_ge (by positivity))
    calc C₀ * R ^ ((1 : ℝ) / 8)
        = C₀ * (R ^ ((3 : ℕ) : ℝ) * R ^ (-(23 : ℝ) / 8)) := by
          rw [← Real.rpow_add hRp, show ((3 : ℕ) : ℝ) + -(23 : ℝ) / 8 = 1 / 8 by norm_num]
      _ = 4 * Real.pi * κ c₀ c₀ * R ^ ((3 : ℕ) : ℝ) *
            (2 ^ (-(23 : ℝ) / 16) * R ^ (-(23 : ℝ) / 8)) := by dsimp [C₀]; ring
  exact ⟨κ, hsym, hκ, E, ξ, 1 / 4, ‖c₀‖, 1, by norm_num, zero_lt_one, hE_bound, hξ_lim, htop,
    fun h0 ↦ by
      obtain ⟨R, hge, hlt⟩ := ((htop.eventually (Filter.eventually_ge_atTop (1 : ℝ))).and
        (h0.eventually (gt_mem_nhds zero_lt_one))).exists; linarith⟩

end AsymptoticFluxSharpness

end Papers.arxiv_2502_16151
