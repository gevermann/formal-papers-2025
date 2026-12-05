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

public import Papers.arxiv_2502_16151.Defs
public import Mathlib.Algebra.Lie.Quotient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.Lie.Quotient

/-!
# Radial and Angular FTC Asymptotic Decay Lemma and Lie Quotient

Formalization of `Proposition \ref{falloffprop}` (`SciPostversion2__1_.tex:497-505`) and the
`O(r^{-3/2-ε})` gauge-parameter Lie algebra quotient (`SciPostversion2__1_.tex:508, 544`) in
Section 4.3 of Borsboom and Posthuma (`arXiv:2502.16151v4`):

* Radial FTC bound (`ray_sub_norm_le_of_fderiv_decay`) and ray-limit existence
  (`exists_rayLimit_of_fderiv_decay`).
* Spherical arc bound (`sphere_arc_sub_norm_le_of_fderiv_decay`).
* Direction-independent asymptotic limit (`exists_limit_of_fderiv_decay`): any `C¹` gauge
  parameter `ξ : Space3 → AdjointLieFiber IG G` with `‖fderiv ℝ ξ x‖ = O(‖x‖ ^ (-3/2 - ε))`
  (`0 < ε`) converges to a single constant `c` at rate `O(‖x‖ ^ (-1/2 - ε))`.
* Smooth converse counterwitness `decayCounterexample` (`sin √(1 + ‖x‖²) / √(1 + ‖x‖²)`).
* `O(r^{-3/2-ε})` gauge-parameter Lie algebra `DecayLieGaugeAlg`, asymptotic limit Lie
  homomorphism `decayLimitHom`, vanishing-at-infinity ideal `decayZeroLieIdeal`, and Lie algebra
  quotient isomorphism `decayQuotientLieEquiv` (`DecayLieGaugeAlg IG G ⧸ decayZeroLieIdeal IG G
  ≃ₗ⁅ℝ⁆ 𝔤`, `SciPostversion2__1_.tex:508, 544`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2502_16151

open scoped Papers.arxiv_2502_16151

/-! ### Radial and Angular FTC Decay Lemma (`SciPostversion2__1_.tex:497-505`) -/

section RadialAngularDecay

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

private lemma norm_inv_smul_eq_one {x : Space3} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_lin_comb_eq_one {u w : Space3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u, w⟫_ℝ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖a • u + b • w‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, hw, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right, huw, mul_zero,
    mul_zero, mul_zero, add_zero, hab]

private lemma nonneg_const_of_fderiv_decay
    {ξ : Space3 → AdjointLieFiber IG G} {C ε : ℝ}
    (hb : ∀ x : Space3, 1 ≤ ‖x‖ → ‖fderiv ℝ ξ x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε)) : 0 ≤ C := by
  let e₀ : Space3 := EuclideanSpace.single (0 : Fin 3) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  simpa [he₀] using (norm_nonneg _).trans (hb e₀ he₀.ge)

private lemma integral_rpow_neg_three_halves_sub {ε r s : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hrs : r ≤ s) :
    ∫ t in r..s, t ^ (-(3 : ℝ) / 2 - ε) =
      (2 / (1 + 2 * ε)) * (r ^ (-(1 : ℝ) / 2 - ε) - s ^ (-(1 : ℝ) / 2 - ε)) := by
  let a : ℝ := -(1 : ℝ) / 2 - ε
  have ha0 : a ≠ 0 := by dsimp [a]; linarith
  have hd : ∀ t ∈ uIcc r s,
      HasDerivAt (fun x : ℝ ↦ a⁻¹ * x ^ a) (t ^ (-(3 : ℝ) / 2 - ε)) t := fun t ht ↦ by
    rw [uIcc_of_le hrs] at ht
    convert ((Real.hasDerivAt_rpow_const (p := a)
      (Or.inl (hr.trans_le ht.1).ne')).const_mul a⁻¹) using 1
    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul,
      show a - 1 = -(3 : ℝ) / 2 - ε by dsimp [a]; ring]
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2 - ε)) (uIcc r s) := fun t ht ↦
    (Real.continuousAt_rpow_const t _
      (Or.inl (hr.trans_le (uIcc_of_le hrs ▸ ht).1).ne')).continuousWithinAt
  have ha_inv : a⁻¹ = -(2 / (1 + 2 * ε)) := by
    dsimp [a]
    rw [show -(1 : ℝ) / 2 - ε = -((1 + 2 * ε) / 2) by ring, inv_neg, inv_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, ha_inv]
  ring

/-- Radial FTC bound (`SciPostversion2__1_.tex:497-505`): along any unit ray `u` (`‖u‖ = 1`) and
`1 ≤ r ≤ s`,
`‖ξ(s • u) - ξ(r • u)‖ ≤ (2 / (1 + 2 * ε)) * C * (r ^ (-1/2 - ε) - s ^ (-1/2 - ε))`. -/
theorem ray_sub_norm_le_of_fderiv_decay [CompleteSpace EG]
    {ξ : Space3 → AdjointLieFiber IG G} (hξ : ContDiff ℝ 1 ξ) {C ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ ξ x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε))
    {u : Space3} (hu : ‖u‖ = 1) {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    ‖ξ (s • u) - ξ (r • u)‖ ≤
      (2 / (1 + 2 * ε)) * C * (r ^ (-(1 : ℝ) / 2 - ε) - s ^ (-(1 : ℝ) / 2 - ε)) := by
  have hd : ∀ t ∈ uIcc r s, HasDerivAt (fun τ : ℝ ↦ ξ (τ • u)) (fderiv ℝ ξ (t • u) u) t :=
    fun t _ ↦ ((hξ.differentiable one_ne_zero) (t • u)).hasFDerivAt.comp_hasDerivAt t <| by
      simpa using (hasDerivAt_id t).smul_const u
  have hc : Continuous (fun t : ℝ ↦ fderiv ℝ ξ (t • u) u) :=
    ((hξ.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable r s)]
  refine (intervalIntegral.norm_integral_le_integral_norm hrs).trans ?_
  have hrhs : ∫ t in r..s, ‖fderiv ℝ ξ (t • u) u‖ ≤
      ∫ t in r..s, C * t ^ (-(3 : ℝ) / 2 - ε) := by
    refine intervalIntegral.integral_mono_on hrs (hc.norm.intervalIntegrable r s)
      (ContinuousOn.intervalIntegrable_of_Icc hrs fun t ht ↦
        (continuousAt_const.mul (Real.continuousAt_rpow_const t _
          (Or.inl (zero_lt_one.trans_le (hr.trans ht.1)).ne'))).continuousWithinAt)
      fun t ht ↦ ?_
    have htn : ‖t • u‖ = t := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (zero_le_one.trans (hr.trans ht.1))]
    calc ‖fderiv ℝ ξ (t • u) u‖ ≤ ‖fderiv ℝ ξ (t • u)‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * t ^ (-(3 : ℝ) / 2 - ε) := by
        rw [hu, mul_one]; exact (hbound (t • u) (by rw [htn]; exact hr.trans ht.1)).trans_eq
          (by rw [htn])
  rw [intervalIntegral.integral_const_mul,
    integral_rpow_neg_three_halves_sub hε (zero_lt_one.trans_le hr) hrs] at hrhs
  exact hrhs.trans_eq (by ring)

/-- Existence and rate of convergence of the ray limit `c(u) = lim_{s → ∞} ξ(s • u)` along each
unit direction `u` (`‖u‖ = 1`). -/
theorem exists_rayLimit_of_fderiv_decay [CompleteSpace EG]
    {ξ : Space3 → AdjointLieFiber IG G} (hξ : ContDiff ℝ 1 ξ) {C ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ ξ x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε))
    {u : Space3} (hu : ‖u‖ = 1) :
    ∃ c : AdjointLieFiber IG G,
      Tendsto (fun s : ℝ ↦ ξ (s • u)) atTop (𝓝 c) ∧
      ∀ r : ℝ, 1 ≤ r →
        ‖ξ (r • u) - c‖ ≤ (2 / (1 + 2 * ε)) * C * r ^ (-(1 : ℝ) / 2 - ε) := by
  have hC : 0 ≤ C := nonneg_const_of_fderiv_decay hbound
  have hpow_pos : 0 < (1 : ℝ) / 2 + ε := by linarith
  have hexp : -(1 : ℝ) / 2 - ε = -((1 : ℝ) / 2 + ε) := by ring
  let K : ℝ := (2 / (1 + 2 * ε)) * C
  have hK : 0 ≤ K := by positivity
  have hreal : Tendsto (fun s : ℝ ↦ K * s ^ (-(1 : ℝ) / 2 - ε)) atTop (𝓝 0) := by
    simpa only [hexp, mul_zero] using
      (tendsto_const_nhds (x := K)).mul (tendsto_rpow_neg_atTop hpow_pos)
  have hnat_bound : ∀ {m n : ℕ}, m ≤ n →
      dist (ξ (((n : ℝ) + 1) • u)) (ξ (((m : ℝ) + 1) • u)) ≤
        K * ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2 - ε) := fun {m n} hmn ↦ by
    rw [dist_eq_norm]
    exact (ray_sub_norm_le_of_fderiv_decay hξ hε hbound hu
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m) : (1 : ℝ) ≤ (m : ℝ) + 1)
      (by exact_mod_cast Nat.succ_le_succ hmn : (m : ℝ) + 1 ≤ (n : ℝ) + 1)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hK)
  have hcauchy : CauchySeq (fun n : ℕ ↦ ξ (((n : ℝ) + 1) • u)) := by
    refine cauchySeq_iff_le_tendsto_0.2
      ⟨fun n ↦ 2 * (K * ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2 - ε)), fun n ↦ by positivity,
        fun m k n hm hk ↦ ?_, by simpa using (hreal.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul 2⟩
    calc dist (ξ (((m : ℝ) + 1) • u)) (ξ (((k : ℝ) + 1) • u))
        ≤ dist (ξ (((m : ℝ) + 1) • u)) (ξ (((n : ℝ) + 1) • u)) +
          dist (ξ (((k : ℝ) + 1) • u)) (ξ (((n : ℝ) + 1) • u)) := by
          rw [dist_comm (ξ (((k : ℝ) + 1) • u))]; exact dist_triangle _ _ _
      _ ≤ _ := by linarith [hnat_bound hm, hnat_bound hk]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hrate : ∀ r : ℝ, 1 ≤ r → ‖ξ (r • u) - c‖ ≤ K * r ^ (-(1 : ℝ) / 2 - ε) := fun r hr ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge r
    rw [norm_sub_rev]
    exact le_of_tendsto ((hc.sub_const _).norm) (eventually_atTop.2 ⟨N, fun n hn ↦
      (ray_sub_norm_le_of_fderiv_decay hξ hε hbound hu hr
        (hN.trans (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n) :
          (N : ℝ) ≤ (n : ℝ) + 1))).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hK)⟩)
  refine ⟨c, ?_, hrate⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.2 ⟨1, hrate⟩) hreal

private lemma exists_orthonormal_arc_between_unit_vectors
    {u v : Space3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ (w : Space3) (θ : ℝ),
      ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
        Real.cos θ • u + Real.sin θ • w = v := by
  have exists_perp : ∃ w : Space3, ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 := by
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have := finrank_span_singleton hu0 (K := ℝ)
    have h3 : Module.finrank ℝ Space3 = 3 := finrank_euclideanSpace_fin
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    obtain ⟨w₀, hw₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (by omega : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ)
    exact ⟨‖(w₀ : Space3)‖⁻¹ • (w₀ : Space3), norm_inv_smul_eq_one (by simpa using hw₀), by
      simp [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₀.2]⟩
  let c : ℝ := ⟪u, v⟫_ℝ
  have hc_mem : c ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp <| by simpa [c, hu, hv] using abs_real_inner_le_norm u v
  let θ : ℝ := Real.arccos c
  by_cases hc1 : c = 1
  · obtain ⟨w, hw, huw⟩ := exists_perp
    have huv : u = v := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, hu, hv]; change 1 ^ 2 - 2 * c + 1 ^ 2 = 0; rw [hc1]; ring
    exact ⟨w, 0, hw, huw, le_rfl, Real.pi_pos.le, by simp [huv]⟩
  · by_cases hcm1 : c = -1
    · obtain ⟨w, hw, huw⟩ := exists_perp
      have huv : -u = v := neg_eq_iff_add_eq_zero.mpr <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [norm_add_sq_real, hu, hv]; change 1 ^ 2 + 2 * c + 1 ^ 2 = 0; rw [hcm1]; ring
      exact ⟨w, Real.pi, hw, huw, Real.pi_pos.le, le_rfl, by simp [huv]⟩
    · have h1mc2 : 0 < 1 - c ^ 2 := by
        nlinarith [lt_of_le_of_ne hc_mem.2 hc1, lt_of_le_of_ne hc_mem.1 (Ne.symm hcm1)]
      have hsin_pos : 0 < Real.sin θ := by rw [Real.sin_arccos]; positivity
      have hdiff_sq : ‖v - c • u‖ ^ 2 = 1 - c ^ 2 := by
        rw [norm_sub_sq_real, hv, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
          inner_smul_right, real_inner_comm]
        change 1 ^ 2 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2; ring
      have hnorm_diff : ‖v - c • u‖ = Real.sin θ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hsin_pos.le, hdiff_sq, Real.sin_arccos,
          Real.sq_sqrt h1mc2.le]
      refine ⟨(Real.sin θ)⁻¹ • (v - c • u), θ, ?_, ?_, Real.arccos_nonneg c,
        Real.arccos_le_pi c, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hnorm_diff,
          inv_mul_cancel₀ hsin_pos.ne']
      · simp only [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow,
          mul_one]; change (Real.sin θ)⁻¹ * (c - c) = 0; simp
      · rw [Real.cos_arccos hc_mem.1 hc_mem.2, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
        abel

/-- Spherical arc comparison (`SciPostversion2__1_.tex:497-505`): at fixed radius `r ≥ 1`, any
two points `r • u` and `r • v` on the sphere of radius `r` satisfy
`‖ξ(r • u) - ξ(r • v)‖ ≤ π C r^(-1/2 - ε)`. -/
theorem sphere_arc_sub_norm_le_of_fderiv_decay [CompleteSpace EG]
    {ξ : Space3 → AdjointLieFiber IG G} (hξ : ContDiff ℝ 1 ξ) {C ε : ℝ}
    (hbound : ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ ξ x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε))
    {u v : Space3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    ‖ξ (r • u) - ξ (r • v)‖ ≤ Real.pi * C * r ^ (-(1 : ℝ) / 2 - ε) := by
  have hC : 0 ≤ C := nonneg_const_of_fderiv_decay hbound
  obtain ⟨w, θ, hw, huw, hθ0, hθpi, hcos_sin⟩ := exists_orthonormal_arc_between_unit_vectors hu hv
  let γ : ℝ → Space3 := fun t ↦ r • (Real.cos t • u + Real.sin t • w)
  let γ' : ℝ → Space3 := fun t ↦ r • (-Real.sin t • u + Real.cos t • w)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hγ_norm (t : ℝ) : ‖γ t‖ = r := by
    rw [norm_smul, norm_lin_comb_eq_one hu hw huw (Real.cos_sq_add_sin_sq t), mul_one,
      Real.norm_of_nonneg hr0.le]
  have hγ'_norm (t : ℝ) : ‖γ' t‖ = r := by
    rw [norm_smul, norm_lin_comb_eq_one hu hw huw (by simp [Real.sin_sq_add_cos_sq]), mul_one,
      Real.norm_of_nonneg hr0.le]
  have hd (t : ℝ) (_ : t ∈ uIcc 0 θ) :
      HasDerivAt (fun τ : ℝ ↦ ξ (γ τ)) (fderiv ℝ ξ (γ t) (γ' t)) t :=
    ((hξ.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t
      ((((Real.hasDerivAt_cos t).smul_const u).add
        ((Real.hasDerivAt_sin t).smul_const w)).const_smul r)
  have hc : Continuous (fun t : ℝ ↦ fderiv ℝ ξ (γ t) (γ' t)) :=
    ((hξ.continuous_fderiv one_ne_zero).comp (by dsimp [γ]; fun_prop)).clm_apply
      (by dsimp [γ']; fun_prop)
  rw [norm_sub_rev, show r • u = γ 0 by simp [γ], show r • v = γ θ by dsimp [γ]; rw [hcos_sin],
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 θ)]
  have hpt : ∀ t ∈ Icc (0 : ℝ) θ,
      ‖fderiv ℝ ξ (γ t) (γ' t)‖ ≤ C * r ^ (-(1 : ℝ) / 2 - ε) := fun t _ ↦ by
    have hrp : r ^ (-(3 : ℝ) / 2 - ε) * r = r ^ (-(1 : ℝ) / 2 - ε) := by
      rw [show -(1 : ℝ) / 2 - ε = (-(3 : ℝ) / 2 - ε) + 1 by ring,
        Real.rpow_add hr0, Real.rpow_one]
    calc ‖fderiv ℝ ξ (γ t) (γ' t)‖ ≤ ‖fderiv ℝ ξ (γ t)‖ * ‖γ' t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖γ t‖ ^ (-(3 : ℝ) / 2 - ε)) * r := by
        rw [hγ'_norm t]
        exact mul_le_mul_of_nonneg_right (hbound (γ t) (by rw [hγ_norm t]; exact hr)) hr0.le
      _ = C * r ^ (-(1 : ℝ) / 2 - ε) := by rw [hγ_norm t, mul_assoc, hrp]
  have hle := intervalIntegral.integral_mono_on (μ := volume) hθ0
    (hc.norm.intervalIntegrable 0 θ) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  exact (intervalIntegral.norm_integral_le_integral_norm hθ0).trans (hle.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθpi hC) (by positivity)))

/-- Main FTC asymptotic theorem (`SciPostversion2__1_.tex:497-505`): any `C¹` function
`ξ : Space3 → AdjointLieFiber IG G` with `‖Dξ(x)‖ ≤ C ‖x‖ ^ (-3/2 - ε)` for `‖x‖ ≥ 1` (`0 < ε`)
converges to a single direction-independent constant `c` at rate `O(r ^ (-1/2 - ε))`. -/
theorem exists_limit_of_fderiv_decay [CompleteSpace EG]
    {ξ : Space3 → AdjointLieFiber IG G} (hξ : ContDiff ℝ 1 ξ) {C ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ ξ x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε)) :
    ∃ c : AdjointLieFiber IG G,
      (∀ u : Space3, ‖u‖ = 1 → Tendsto (fun s : ℝ ↦ ξ (s • u)) atTop (𝓝 c)) ∧
      Tendsto ξ (cocompact Space3) (𝓝 c) ∧
      (∀ x : Space3, 1 ≤ ‖x‖ →
        ‖ξ x - c‖ ≤ (2 / (1 + 2 * ε)) * C * ‖x‖ ^ (-(1 : ℝ) / 2 - ε)) ∧
      (∀ x : Space3, 1 ≤ ‖x‖ →
        ‖ξ x - c‖ ≤ (2 + Real.pi) * C * ‖x‖ ^ (-(1 : ℝ) / 2 - ε)) := by
  have hC : 0 ≤ C := nonneg_const_of_fderiv_decay hbound
  let u₀ : Space3 := EuclideanSpace.single (0 : Fin 3) 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  have hpow_pos : 0 < (1 : ℝ) / 2 + ε := by linarith
  have hexp : -(1 : ℝ) / 2 - ε = -((1 : ℝ) / 2 + ε) := by ring
  obtain ⟨c, -, hc_rate⟩ := exists_rayLimit_of_fderiv_decay hξ hε hbound hu₀
  have hrate_u (u : Space3) (hu : ‖u‖ = 1) (r : ℝ) (hr : 1 ≤ r) :
      ‖ξ (r • u) - c‖ ≤ (2 / (1 + 2 * ε)) * C * r ^ (-(1 : ℝ) / 2 - ε) := by
    obtain ⟨cu, _, hcu_rate⟩ := exists_rayLimit_of_fderiv_decay hξ hε hbound hu
    have hcu_eq : cu = c := by
      let K : ℝ := (2 * (2 / (1 + 2 * ε)) + Real.pi) * C
      have hdiff_le (R : ℝ) (hR : 1 ≤ R) : ‖cu - c‖ ≤ K * R ^ (-(1 : ℝ) / 2 - ε) := calc
        ‖cu - c‖ ≤ ‖cu - ξ (R • u)‖ + ‖ξ (R • u) - c‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖ξ (R • u) - cu‖ + (‖ξ (R • u) - ξ (R • u₀)‖ + ‖ξ (R • u₀) - c‖) := by
          linarith only [norm_sub_le_norm_sub_add_norm_sub (ξ (R • u)) (ξ (R • u₀)) c,
            norm_sub_rev cu (ξ (R • u))]
        _ ≤ K * R ^ (-(1 : ℝ) / 2 - ε) := by
          have h1 := hcu_rate R hR
          have h2 := sphere_arc_sub_norm_le_of_fderiv_decay hξ hbound hu hu₀ hR
          have h3 := hc_rate R hR
          dsimp [K]; linarith only [h1, h2, h3]
      have htend0 : Tendsto (fun R : ℝ ↦ K * R ^ (-(1 : ℝ) / 2 - ε)) atTop (𝓝 0) := by
        simpa only [hexp, mul_zero] using
          (tendsto_const_nhds (x := K)).mul (tendsto_rpow_neg_atTop hpow_pos)
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (ge_of_tendsto htend0 (eventually_atTop.2 ⟨1, hdiff_le⟩)) (norm_nonneg _)))
    rw [← hcu_eq]; exact hcu_rate r hr
  have hrate_x (x : Space3) (hx : 1 ≤ ‖x‖) :
      ‖ξ x - c‖ ≤ (2 / (1 + 2 * ε)) * C * ‖x‖ ^ (-(1 : ℝ) / 2 - ε) := by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hx).ne'
    have hxu : ‖x‖ • (‖x‖⁻¹ • x) = x := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
    simpa only [hxu] using hrate_u (‖x‖⁻¹ • x) (norm_inv_smul_eq_one hx0) ‖x‖ hx
  have hrate_pi (x : Space3) (hx : 1 ≤ ‖x‖) :
      ‖ξ x - c‖ ≤ (2 + Real.pi) * C * ‖x‖ ^ (-(1 : ℝ) / 2 - ε) := by
    have h2 : (2 / (1 + 2 * ε)) ≤ 2 + Real.pi := by
      have : 2 / (1 + 2 * ε) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by nlinarith)
      linarith [Real.pi_pos]
    exact (hrate_x x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 hC) (by positivity))
  let M : ℝ := (2 / (1 + 2 * ε)) * C
  have htend0 : Tendsto (fun s : ℝ ↦ M * s ^ (-(1 : ℝ) / 2 - ε)) atTop (𝓝 0) := by
    simpa only [hexp, mul_zero] using
      (tendsto_const_nhds (x := M)).mul (tendsto_rpow_neg_atTop hpow_pos)
  refine ⟨c, fun u hu ↦ ?_, ?_, hrate_x, hrate_pi⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.2 ⟨1, hrate_u u hu⟩) htend0
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have htn : Tendsto (fun x : Space3 ↦ ‖x‖) (cocompact Space3) atTop := by
      simpa using tendsto_norm_cocompact_atTop
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((htn.eventually_ge_atTop 1).mono hrate_x) (htend0.comp htn)

/-- Smooth scalar counterwitness to the converse of the FTC decay lemma
(`SciPostversion2__1_.tex:497-505`): `x ↦ sin √(1 + ‖x‖²) / √(1 + ‖x‖²)`. -/
def decayCounterexampleScalar (x : Space3) : ℝ :=
  Real.sin (Real.sqrt (1 + ‖x‖ ^ 2)) / Real.sqrt (1 + ‖x‖ ^ 2)

theorem decayCounterexampleScalar_def (x : Space3) :
    decayCounterexampleScalar x =
      Real.sin (Real.sqrt (1 + ‖x‖ ^ 2)) / Real.sqrt (1 + ‖x‖ ^ 2) := (rfl)

/-- Lie-algebra-valued smooth counterwitness (`SciPostversion2__1_.tex:497-505`) generated by
`X₀ : 𝔤`: `ξ(x) = (sin √(1 + ‖x‖²) / √(1 + ‖x‖²)) • X₀` satisfies
`‖ξ(x)‖ = O(r ^ (-1/2 - ε))` for `0 < ε ≤ 1/2`, while `‖Dξ(x)‖` is not `O(r ^ (-3/2 - ε))`
for any `ε > 0`. -/
def decayCounterexample (X₀ : AdjointLieFiber IG G) (x : Space3) : AdjointLieFiber IG G :=
  decayCounterexampleScalar x • X₀

theorem decayCounterexample_def (X₀ : AdjointLieFiber IG G) (x : Space3) :
    decayCounterexample X₀ x = decayCounterexampleScalar x • X₀ := (rfl)

theorem contDiff_decayCounterexampleScalar : ContDiff ℝ ∞ decayCounterexampleScalar := by
  have hρ : ContDiff ℝ ∞ (fun x : Space3 ↦ Real.sqrt (1 + ‖x‖ ^ 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ by positivity
  exact (Real.contDiff_sin.comp hρ).div hρ fun x ↦ by positivity

theorem contDiff_decayCounterexample (X₀ : AdjointLieFiber IG G) :
    ContDiff ℝ ∞ (decayCounterexample X₀) :=
  contDiff_decayCounterexampleScalar.smul contDiff_const

theorem norm_decayCounterexample_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (X₀ : AdjointLieFiber IG G) {x : Space3} (hx : 1 ≤ ‖x‖) :
    ‖decayCounterexample X₀ x‖ ≤ ‖X₀‖ * ‖x‖ ^ (-(1 : ℝ) / 2 - ε) := by
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have hρ : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hx0.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsin : |decayCounterexampleScalar x| ≤ ‖x‖ ^ (-1 : ℝ) := by
    rw [decayCounterexampleScalar_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.rpow_neg_one]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans
      ((one_div_le_one_div_of_le hx0 hρ).trans_eq (one_div _))
  rw [decayCounterexample_def, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (hsin.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))) (norm_nonneg X₀)

theorem not_fderiv_decay_decayCounterexample {X₀ : AdjointLieFiber IG G} (hX₀ : X₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ x : Space3, 1 ≤ ‖x‖ ∧
      C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) < ‖fderiv ℝ (decayCounterexample X₀) x‖ := by
  let e₀ : Space3 := EuclideanSpace.single (0 : Fin 3) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hX₀_pos : 0 < ‖X₀‖ := norm_pos_iff.mpr hX₀
  have hpow_pos : 0 < (1 : ℝ) / 2 + ε := by linarith
  obtain ⟨K, hK⟩ := (tendsto_atTop.1
    ((tendsto_rpow_atTop hpow_pos).comp tendsto_natCast_atTop_atTop)
    (4 * max C 0 / ‖X₀‖ + 2)).exists_forall_of_atTop
  let k : ℕ := max K 1
  let a : ℝ := 2 * (k : ℝ) * Real.pi
  have ha_ge : 4 ≤ a := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast le_max_right K 1
    dsimp [a]; nlinarith [Real.two_le_pi]
  let r : ℝ := Real.sqrt (a ^ 2 - 1)
  have ha2_ge : 16 ≤ a ^ 2 := by nlinarith
  have hr_ge : 1 ≤ r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hr0 : 0 < r := zero_lt_one.trans_le hr_ge
  have h1r2 : 1 + r ^ 2 = a ^ 2 := by dsimp [r]; rw [Real.sq_sqrt (by linarith)]; ring
  have hρ_r : Real.sqrt (1 + r ^ 2) = a := by rw [h1r2, Real.sqrt_sq (by linarith)]
  have hr_ge_k : (k : ℝ) ≤ r := by
    rw [← Real.sqrt_sq (show 0 ≤ (k : ℝ) by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hpi : (4 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hk2 : (k : ℝ) ^ 2 ≤ a ^ 2 := by
      rw [show a ^ 2 = (4 * Real.pi ^ 2) * (k : ℝ) ^ 2 by dsimp [a]; ring]
      nlinarith [sq_nonneg (k : ℝ)]
    nlinarith
  have hpow_ge : 4 * max C 0 / ‖X₀‖ + 2 ≤ r ^ ((1 : ℝ) / 2 + ε) :=
    (hK K le_rfl).trans (Real.rpow_le_rpow (by positivity)
      ((by exact_mod_cast le_max_left K 1 : (K : ℝ) ≤ k).trans hr_ge_k) hpow_pos.le)
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2)
  have hg : HasDerivAt g (r / a) r := by
    have hd := ((hasDerivAt_const r 1).add (hasDerivAt_pow 2 r)).sqrt
      (show (1 + r ^ 2 : ℝ) ≠ 0 by positivity)
    dsimp only [Pi.add_def, Function.comp_def, Nat.cast_ofNat, pow_one] at hd
    rw [zero_add, hρ_r] at hd
    convert hd using 1; field_simp; ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (g s)) (Real.cos a * (r / a)) r := by
    have h := (Real.hasDerivAt_sin (g r)).comp r hg
    rwa [show g r = a from hρ_r] at h
  have hdiv : HasDerivAt (fun s : ℝ ↦ Real.sin (g s) / g s) (r / (1 + r ^ 2)) r := by
    have h := HasDerivAt.fun_div hsin hg (by linarith)
    rw [show g r = a from hρ_r] at h
    convert h using 1
    have hsin_a : Real.sin a = 0 := by
      rw [show a = ((2 * k : ℕ) : ℝ) * Real.pi by dsimp [a]; push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k)
    have hcos_a : Real.cos a = 1 := by
      rw [show a = (k : ℝ) * (2 * Real.pi) by dsimp [a]; ring]; exact Real.cos_nat_mul_two_pi k
    have ha0 : a ≠ 0 := by linarith
    rw [hsin_a, hcos_a, h1r2]; field_simp; simp
  have hderiv_line : HasDerivAt (fun s : ℝ ↦ decayCounterexample X₀ (s • e₀))
      ((r / (1 + r ^ 2)) • X₀) r := by
    have hfun : (fun s : ℝ ↦ decayCounterexample X₀ (s • e₀)) =
        fun s ↦ (Real.sin (g s) / g s) • X₀ := by
      ext s; simp only [decayCounterexample_def, decayCounterexampleScalar_def, g, norm_smul, he₀,
        mul_one, Real.norm_eq_abs, sq_abs]
    rw [hfun]; exact hdiv.smul_const X₀
  have hchain : HasDerivAt (fun s : ℝ ↦ decayCounterexample X₀ (s • e₀))
      (fderiv ℝ (decayCounterexample X₀) (r • e₀) e₀) r := by
    have hf := ((contDiff_decayCounterexample (IG := IG) (G := G) X₀).differentiable
      (by simp) (r • e₀)).hasFDerivAt
    simpa [Function.comp_def] using hf.comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const e₀)
  have hnorm_ge : (r / (1 + r ^ 2)) * ‖X₀‖ ≤ ‖fderiv ℝ (decayCounterexample X₀) (r • e₀)‖ :=
    calc (r / (1 + r ^ 2)) * ‖X₀‖ = ‖(r / (1 + r ^ 2)) • X₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = ‖fderiv ℝ (decayCounterexample X₀) (r • e₀) e₀‖ := by rw [hchain.unique hderiv_line]
      _ ≤ ‖fderiv ℝ (decayCounterexample X₀) (r • e₀)‖ * ‖e₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (decayCounterexample X₀) (r • e₀)‖ := by rw [he₀, mul_one]
  have hx_norm : ‖r • e₀‖ = r := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr0.le]
  refine ⟨r • e₀, by rwa [hx_norm], ?_⟩
  rw [hx_norm]
  have hlow : 1 / (2 * r) ≤ r / (1 + r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hr_pow_split : r ^ (-(3 : ℝ) / 2 - ε) = r⁻¹ * (r ^ ((1 : ℝ) / 2 + ε))⁻¹ := by
    rw [← Real.rpow_neg hr0.le, ← Real.rpow_neg_one, ← Real.rpow_add hr0]; congr 1; ring
  have hstep2 : max C 0 < (1 / 2) * ‖X₀‖ * r ^ ((1 : ℝ) / 2 + ε) := by
    have h2 := mul_lt_mul_of_pos_right
      (show 4 * max C 0 / ‖X₀‖ < r ^ ((1 : ℝ) / 2 + ε) by linarith) hX₀_pos
    rw [div_mul_cancel₀ _ hX₀_pos.ne'] at h2; linarith [le_max_right C 0]
  have hstep4 : max C 0 * r ^ (-(3 : ℝ) / 2 - ε) < (1 / (2 * r)) * ‖X₀‖ := by
    rw [hr_pow_split, ← mul_assoc, mul_comm (max C 0) r⁻¹, mul_assoc]
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_left ((mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hr0 _)).mpr hstep2)
        (inv_pos.mpr hr0)
  exact ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans_lt hstep4).trans_le
    ((mul_le_mul_of_nonneg_right hlow hX₀_pos.le).trans hnorm_ge)

end RadialAngularDecay

/-! ### `O(r^{-3/2-ε})` Gauge-Parameter Lie Algebra Quotient (`SciPostversion2__1_.tex:508, 544`) -/

section DecayLieAlgebraQuotient

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- `C¹` gauge parameters `ξ : Space3 → AdjointLieFiber IG G` satisfying the asymptotic derivative
fall-off `‖Dξ(x)‖ ≤ C ‖x‖ ^ (-3/2 - ε)` (`‖x‖ ≥ 1`) for some `ε > 0`
(`SciPostversion2__1_.tex:497-508`). -/
structure DecayLieGaugeAlg where
  /-- Underlying `AdjointLieFiber IG G`-valued function on `Space3`. -/
  toFun : Space3 → AdjointLieFiber IG G
  /-- Continuous differentiability (`C¹`). -/
  contDiff' : ContDiff ℝ 1 toFun
  /-- Asymptotic `O(r ^ (-3/2 - ε))` derivative bound for `‖x‖ ≥ 1` and some `ε > 0`. -/
  decay_bound' :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ toFun x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε)

variable {IG G}

instance instFunLikeDecayLieGaugeAlg :
    FunLike (DecayLieGaugeAlg IG G) Space3 (AdjointLieFiber IG G) where
  coe ξ := ξ.toFun
  coe_injective ξ η h := by
    cases ξ
    cases η
    congr

@[simp]
theorem DecayLieGaugeAlg.coe_mk (f : Space3 → AdjointLieFiber IG G) (hf : ContDiff ℝ 1 f)
    (hb : ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ f x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε)) (x : Space3) :
    (DecayLieGaugeAlg.mk f hf hb : Space3 → AdjointLieFiber IG G) x = f x := (rfl)

@[simp]
theorem DecayLieGaugeAlg.toFun_eq_coe (ξ : DecayLieGaugeAlg IG G) : ξ.toFun = ⇑ξ := (rfl)

@[ext]
theorem DecayLieGaugeAlg.ext {ξ η : DecayLieGaugeAlg IG G} (h : ∀ x, ξ x = η x) : ξ = η :=
  DFunLike.ext ξ η h

theorem DecayLieGaugeAlg.contDiff (ξ : DecayLieGaugeAlg IG G) : ContDiff ℝ 1 ξ := ξ.contDiff'

theorem DecayLieGaugeAlg.continuous (ξ : DecayLieGaugeAlg IG G) : Continuous ξ :=
  ξ.contDiff.continuous

theorem DecayLieGaugeAlg.decay_bound (ξ : DecayLieGaugeAlg IG G) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ ξ x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) :=
  ξ.decay_bound'

theorem fderiv_decay_zero :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ (fun _ : Space3 ↦ (0 : AdjointLieFiber IG G)) x‖ ≤
        C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) :=
  ⟨0, 1, zero_lt_one, fun x _ ↦ by simp [fderiv_const_apply]⟩

theorem fderiv_decay_add (ξ η : DecayLieGaugeAlg IG G) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ (fun y ↦ ξ y + η y) x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) := by
  obtain ⟨C₁, ε₁, hε₁, hb₁⟩ := ξ.decay_bound
  obtain ⟨C₂, ε₂, hε₂, hb₂⟩ := η.decay_bound
  have hC₁ : 0 ≤ C₁ := nonneg_const_of_fderiv_decay hb₁
  have hC₂ : 0 ≤ C₂ := nonneg_const_of_fderiv_decay hb₂
  refine ⟨C₁ + C₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx ↦ ?_⟩
  have hd : fderiv ℝ (fun y ↦ ξ y + η y) x = fderiv ℝ ξ x + fderiv ℝ η x :=
    fderiv_add (ξ.contDiff.differentiable one_ne_zero x)
      (η.contDiff.differentiable one_ne_zero x)
  have hp₁ : ‖x‖ ^ (-(3 : ℝ) / 2 - ε₁) ≤ ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_left ε₁ ε₂])
  have hp₂ : ‖x‖ ^ (-(3 : ℝ) / 2 - ε₂) ≤ ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_right ε₁ ε₂])
  calc ‖fderiv ℝ (fun y ↦ ξ y + η y) x‖
      = ‖fderiv ℝ ξ x + fderiv ℝ η x‖ := by rw [hd]
    _ ≤ ‖fderiv ℝ ξ x‖ + ‖fderiv ℝ η x‖ := norm_add_le _ _
    _ ≤ C₁ * ‖x‖ ^ (-(3 : ℝ) / 2 - ε₁) + C₂ * ‖x‖ ^ (-(3 : ℝ) / 2 - ε₂) :=
        add_le_add (hb₁ x hx) (hb₂ x hx)
    _ ≤ C₁ * ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) +
          C₂ * ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ hC₁) (mul_le_mul_of_nonneg_left hp₂ hC₂)
    _ = (C₁ + C₂) * ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) := by ring

theorem fderiv_decay_neg (ξ : DecayLieGaugeAlg IG G) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ (fun y ↦ -ξ y) x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) := by
  obtain ⟨C, ε, hε, hb⟩ := ξ.decay_bound
  refine ⟨C, ε, hε, fun x hx ↦ ?_⟩
  change ‖fderiv ℝ (-⇑ξ) x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε)
  rw [fderiv_neg, norm_neg]
  exact hb x hx

theorem fderiv_decay_sub (ξ η : DecayLieGaugeAlg IG G) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ (fun y ↦ ξ y - η y) x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) := by
  have hsub : (fun y ↦ ξ y - η y) = (fun y ↦ ξ y + (-η y)) := funext fun y ↦ sub_eq_add_neg _ _
  have h := fderiv_decay_add ξ ⟨fun y ↦ -η y, η.contDiff.neg, fderiv_decay_neg η⟩
  simpa only [hsub, DecayLieGaugeAlg.coe_mk] using h

theorem fderiv_decay_smul (c : ℝ) (ξ : DecayLieGaugeAlg IG G) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ (fun y ↦ c • ξ y) x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) := by
  obtain ⟨C, ε, hε, hb⟩ := ξ.decay_bound
  refine ⟨‖c‖ * C, ε, hε, fun x hx ↦ ?_⟩
  have hd : fderiv ℝ (fun y ↦ c • ξ y) x = c • fderiv ℝ ξ x :=
    fderiv_const_smul (ξ.contDiff.differentiable one_ne_zero x) c
  rw [hd, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg c)

instance instAddCommGroupDecayLieGaugeAlg :
    AddCommGroup (DecayLieGaugeAlg IG G) where
  add ξ η := ⟨fun y ↦ ξ y + η y, ξ.contDiff.add η.contDiff, fderiv_decay_add ξ η⟩
  add_assoc _ _ _ := DecayLieGaugeAlg.ext fun _ ↦ add_assoc _ _ _
  zero := ⟨fun _ ↦ 0, contDiff_const, fderiv_decay_zero⟩
  zero_add _ := DecayLieGaugeAlg.ext fun _ ↦ zero_add _
  add_zero _ := DecayLieGaugeAlg.ext fun _ ↦ add_zero _
  nsmul n ξ := ⟨fun y ↦ (n : ℝ) • ξ y,
    (contDiff_const (c := (n : ℝ))).smul ξ.contDiff, fderiv_decay_smul (n : ℝ) ξ⟩
  nsmul_zero ξ := DecayLieGaugeAlg.ext fun y ↦ by
    change ((0 : ℕ) : ℝ) • ξ y = 0; simp
  nsmul_succ n ξ := DecayLieGaugeAlg.ext fun y ↦ by
    change ((n + 1 : ℕ) : ℝ) • ξ y = (n : ℝ) • ξ y + ξ y; push_cast; rw [add_smul, one_smul]
  neg ξ := ⟨fun y ↦ -ξ y, ξ.contDiff.neg, fderiv_decay_neg ξ⟩
  sub ξ η := ⟨fun y ↦ ξ y - η y, ξ.contDiff.sub η.contDiff, fderiv_decay_sub ξ η⟩
  sub_eq_add_neg _ _ := DecayLieGaugeAlg.ext fun _ ↦ sub_eq_add_neg _ _
  zsmul z ξ := ⟨fun y ↦ (z : ℝ) • ξ y,
    (contDiff_const (c := (z : ℝ))).smul ξ.contDiff, fderiv_decay_smul (z : ℝ) ξ⟩
  zsmul_zero' ξ := DecayLieGaugeAlg.ext fun y ↦ by
    change ((0 : ℤ) : ℝ) • ξ y = 0; simp
  zsmul_succ' n ξ := DecayLieGaugeAlg.ext fun y ↦ by
    change ((n.succ : ℤ) : ℝ) • ξ y = ((n : ℤ) : ℝ) • ξ y + ξ y
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n ξ := DecayLieGaugeAlg.ext fun y ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) • ξ y = -((((n.succ : ℕ) : ℤ) : ℝ) • ξ y)
    rw [Int.cast_negSucc, neg_smul]; push_cast; rfl
  neg_add_cancel _ := DecayLieGaugeAlg.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := DecayLieGaugeAlg.ext fun _ ↦ add_comm _ _

instance instModuleDecayLieGaugeAlg :
    Module ℝ (DecayLieGaugeAlg IG G) where
  smul c ξ := ⟨fun y ↦ c • ξ y, (contDiff_const (c := c)).smul ξ.contDiff, fderiv_decay_smul c ξ⟩
  one_smul _ := DecayLieGaugeAlg.ext fun _ ↦ one_smul ℝ _
  mul_smul _ _ _ := DecayLieGaugeAlg.ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := DecayLieGaugeAlg.ext fun _ ↦ smul_zero _
  smul_add _ _ _ := DecayLieGaugeAlg.ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := DecayLieGaugeAlg.ext fun _ ↦ add_smul _ _ _
  zero_smul _ := DecayLieGaugeAlg.ext fun _ ↦ zero_smul ℝ _

@[simp]
theorem DecayLieGaugeAlg.zero_apply (x : Space3) : (0 : DecayLieGaugeAlg IG G) x = 0 := (rfl)

@[simp]
theorem DecayLieGaugeAlg.add_apply (ξ η : DecayLieGaugeAlg IG G) (x : Space3) :
    (ξ + η) x = ξ x + η x := (rfl)

@[simp]
theorem DecayLieGaugeAlg.neg_apply (ξ : DecayLieGaugeAlg IG G) (x : Space3) :
    (-ξ) x = -ξ x := (rfl)

@[simp]
theorem DecayLieGaugeAlg.sub_apply (ξ η : DecayLieGaugeAlg IG G) (x : Space3) :
    (ξ - η) x = ξ x - η x := (rfl)

@[simp]
theorem DecayLieGaugeAlg.smul_apply (c : ℝ) (ξ : DecayLieGaugeAlg IG G) (x : Space3) :
    (c • ξ) x = c • ξ x := (rfl)

/-- Every `O(r ^ (-3/2 - ε))` decaying `C¹` gauge parameter is globally norm-bounded on `Space3`
(`SciPostversion2__1_.tex:497-505`). -/
theorem DecayLieGaugeAlg.norm_bounded [CompleteSpace EG] (ξ : DecayLieGaugeAlg IG G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Space3, ‖ξ x‖ ≤ M := by
  obtain ⟨C, ε, hε, hb⟩ := ξ.decay_bound
  obtain ⟨c, _, _, hrate, _⟩ := exists_limit_of_fderiv_decay ξ.contDiff hε hb
  have hC : 0 ≤ C := nonneg_const_of_fderiv_decay hb
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Space3) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ ξ.continuous.norm.continuousOn
  let K : ℝ := (2 / (1 + 2 * ε)) * C
  have hK : 0 ≤ K := by positivity
  refine ⟨max ‖ξ x₀‖ (K + ‖c‖), (norm_nonneg (ξ x₀)).trans (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · exact (hx₀ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · have hx1 : 1 ≤ ‖x‖ := (not_le.mp hx).le
    have hpow : ‖x‖ ^ (-(1 : ℝ) / 2 - ε) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_zero _)
    have hnorm : ‖ξ x‖ ≤ K + ‖c‖ := calc
      ‖ξ x‖ = ‖(ξ x - c) + c‖ := by simp
      _ ≤ ‖ξ x - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ K * ‖x‖ ^ (-(1 : ℝ) / 2 - ε) + ‖c‖ := add_le_add_left (hrate x hx1) _
      _ ≤ K * 1 + ‖c‖ := add_le_add_left (mul_le_mul_of_nonneg_left hpow hK) _
      _ = K + ‖c‖ := by rw [mul_one]
    exact hnorm.trans (le_max_right _ _)

section DecayLieAlgebra

variable [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]

theorem fderiv_decay_bracket_contDiff (ξ η : DecayLieGaugeAlg IG G) :
    ContDiff ℝ 1 (fun x ↦ ⁅ξ x, η x⁆) := by
  let B := AdjointLieFiber.lieBracketCLM IG G
  have hfun : (fun x ↦ B (ξ x) (η x)) = fun x ↦ ⁅ξ x, η x⁆ :=
    funext fun x ↦ AdjointLieFiber.lieBracketCLM_apply (ξ x) (η x)
  exact hfun ▸ ((contDiff_const (c := B)).clm_apply ξ.contDiff).clm_apply η.contDiff

theorem fderiv_decay_bracket_bound (ξ η : DecayLieGaugeAlg IG G) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : Space3, 1 ≤ ‖x‖ →
      ‖fderiv ℝ (fun y ↦ ⁅ξ y, η y⁆) x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ) / 2 - ε) := by
  let B := AdjointLieFiber.lieBracketCLM IG G
  have hfun : (fun y ↦ B (ξ y) (η y)) = fun y ↦ ⁅ξ y, η y⁆ :=
    funext fun y ↦ AdjointLieFiber.lieBracketCLM_apply (ξ y) (η y)
  obtain ⟨C₁, ε₁, hε₁, hb₁⟩ := ξ.decay_bound
  obtain ⟨C₂, ε₂, hε₂, hb₂⟩ := η.decay_bound
  obtain ⟨M₁, hM₁, hξ_bd⟩ := ξ.norm_bounded
  obtain ⟨M₂, hM₂, hη_bd⟩ := η.norm_bounded
  have hC₁ : 0 ≤ C₁ := nonneg_const_of_fderiv_decay hb₁
  have hC₂ : 0 ≤ C₂ := nonneg_const_of_fderiv_decay hb₂
  refine ⟨‖B‖ * (C₁ * M₂ + M₁ * C₂), min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx ↦ ?_⟩
  have hξx : HasFDerivAt ξ (fderiv ℝ ξ x) x := (ξ.contDiff.differentiable one_ne_zero x).hasFDerivAt
  have hηx : HasFDerivAt η (fderiv ℝ η x) x := (η.contDiff.differentiable one_ne_zero x).hasFDerivAt
  have hbr : HasFDerivAt (fun y ↦ ⁅ξ y, η y⁆)
      ((B (ξ x)).comp (fderiv ℝ η x) + (B.comp (fderiv ℝ ξ x)).flip (η x)) x :=
    hfun ▸ (B.hasFDerivAt.comp x hξx).clm_apply hηx
  have h1 : ‖(B (ξ x)).comp (fderiv ℝ η x)‖ ≤ ‖B‖ * (M₁ * ‖fderiv ℝ η x‖) := by
    have hle := (ContinuousLinearMap.opNorm_comp_le (B (ξ x)) (fderiv ℝ η x)).trans
      (mul_le_mul_of_nonneg_right ((B.le_opNorm (ξ x)).trans
        (mul_le_mul_of_nonneg_left (hξ_bd x) (norm_nonneg B))) (norm_nonneg _))
    linarith only [hle]
  have h2 : ‖(B.comp (fderiv ℝ ξ x)).flip (η x)‖ ≤ ‖B‖ * (‖fderiv ℝ ξ x‖ * M₂) := by
    have hle := ((B.comp (fderiv ℝ ξ x)).flip.le_opNorm (η x)).trans
      (mul_le_mul ((ContinuousLinearMap.opNorm_flip _).trans_le
        (ContinuousLinearMap.opNorm_comp_le B (fderiv ℝ ξ x))) (hη_bd x)
        (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg _)))
    linarith only [hle]
  have hderiv_le : ‖fderiv ℝ (fun y ↦ ⁅ξ y, η y⁆) x‖ ≤
      ‖B‖ * (‖fderiv ℝ ξ x‖ * M₂ + M₁ * ‖fderiv ℝ η x‖) := by
    rw [hbr.fderiv]
    linarith only [(ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add h1 h2)]
  have hp₁ : ‖x‖ ^ (-(3 : ℝ) / 2 - ε₁) ≤ ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_left ε₁ ε₂])
  have hp₂ : ‖x‖ ^ (-(3 : ℝ) / 2 - ε₂) ≤ ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_right ε₁ ε₂])
  have ht₁ : ‖fderiv ℝ ξ x‖ * M₂ ≤ C₁ * M₂ * ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) :=
    (mul_le_mul_of_nonneg_right (hb₁ x hx) hM₂).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_left hp₁ (mul_nonneg hC₁ hM₂))
  have ht₂ : M₁ * ‖fderiv ℝ η x‖ ≤ M₁ * C₂ * ‖x‖ ^ (-(3 : ℝ) / 2 - min ε₁ ε₂) :=
    (mul_le_mul_of_nonneg_left (hb₂ x hx) hM₁).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_left hp₂ (mul_nonneg hM₁ hC₂))
  exact hderiv_le.trans <| (mul_le_mul_of_nonneg_left (add_le_add ht₁ ht₂)
    (norm_nonneg B)).trans_eq (by ring)

instance instBracketDecayLieGaugeAlg :
    Bracket (DecayLieGaugeAlg IG G) (DecayLieGaugeAlg IG G) where
  bracket ξ η := ⟨fun x ↦ ⁅ξ x, η x⁆, by exact fderiv_decay_bracket_contDiff ξ η,
    by exact fderiv_decay_bracket_bound ξ η⟩

@[simp]
theorem DecayLieGaugeAlg.bracket_apply (ξ η : DecayLieGaugeAlg IG G) (x : Space3) :
    ⁅ξ, η⁆ x = ⁅ξ x, η x⁆ := (rfl)

instance instLieRingDecayLieGaugeAlg : LieRing (DecayLieGaugeAlg IG G) where
  toAddCommGroup := instAddCommGroupDecayLieGaugeAlg
  toBracket := instBracketDecayLieGaugeAlg
  add_lie ξ η ζ := DecayLieGaugeAlg.ext fun x ↦ add_lie (ξ x) (η x) (ζ x)
  lie_add ξ η ζ := DecayLieGaugeAlg.ext fun x ↦ lie_add (ξ x) (η x) (ζ x)
  lie_self ξ := DecayLieGaugeAlg.ext fun x ↦ lie_self (ξ x)
  leibniz_lie ξ η ζ := DecayLieGaugeAlg.ext fun x ↦ leibniz_lie (ξ x) (η x) (ζ x)

instance instLieAlgebraDecayLieGaugeAlg : LieAlgebra ℝ (DecayLieGaugeAlg IG G) where
  toModule := instModuleDecayLieGaugeAlg
  lie_smul c ξ η := DecayLieGaugeAlg.ext fun x ↦ lie_smul c (ξ x) (η x)

end DecayLieAlgebra

private lemma exists_limit_decayLieGaugeAlg [CompleteSpace EG] (ξ : DecayLieGaugeAlg IG G) :
    ∃ c : AdjointLieFiber IG G, Tendsto ξ (cocompact Space3) (𝓝 c) := by
  obtain ⟨C, ε, hε, hb⟩ := ξ.decay_bound
  obtain ⟨c, _, hc, _⟩ := exists_limit_of_fderiv_decay ξ.contDiff hε hb
  exact ⟨c, hc⟩

/-- The unique asymptotic limit `lim_{‖x‖ → ∞} ξ(x) ∈ 𝔤` of `ξ : DecayLieGaugeAlg IG G`
(`SciPostversion2__1_.tex:497-508`). -/
def decayLimit [CompleteSpace EG] (ξ : DecayLieGaugeAlg IG G) : AdjointLieFiber IG G :=
  (exists_limit_decayLieGaugeAlg ξ).choose

theorem tendsto_decayLimit [CompleteSpace EG] (ξ : DecayLieGaugeAlg IG G) :
    Tendsto ξ (cocompact Space3) (𝓝 (decayLimit ξ)) :=
  (exists_limit_decayLieGaugeAlg ξ).choose_spec

theorem decayLimit_eq_of_tendsto [CompleteSpace EG] {ξ : DecayLieGaugeAlg IG G}
    {c : AdjointLieFiber IG G} (hc : Tendsto ξ (cocompact Space3) (𝓝 c)) :
    decayLimit ξ = c :=
  tendsto_nhds_unique (tendsto_decayLimit ξ) hc

variable (IG G) in
/-- Lie algebra homomorphism taking an `O(r ^ (-3/2 - ε))` gauge parameter to its asymptotic
constant value at spatial infinity (`SciPostversion2__1_.tex:508, 544`). -/
def decayLimitHom [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] :
    DecayLieGaugeAlg IG G →ₗ⁅ℝ⁆ AdjointLieFiber IG G where
  toFun := decayLimit
  map_add' ξ η := decayLimit_eq_of_tendsto ((tendsto_decayLimit ξ).add (tendsto_decayLimit η))
  map_smul' c ξ := decayLimit_eq_of_tendsto ((tendsto_decayLimit ξ).const_smul c)
  map_lie' {ξ η} := by
    let B := AdjointLieFiber.lieBracketCLM IG G
    have hcont : Continuous (fun p : AdjointLieFiber IG G × AdjointLieFiber IG G ↦ ⁅p.1, p.2⁆) :=
      B.continuous₂.congr fun p ↦ AdjointLieFiber.lieBracketCLM_apply p.1 p.2
    have hlim : Tendsto (fun x ↦ ⁅ξ x, η x⁆) (cocompact Space3)
        (𝓝 ⁅decayLimit ξ, decayLimit η⁆) :=
      (hcont.continuousAt (x := (decayLimit ξ, decayLimit η))).tendsto.comp
        ((tendsto_decayLimit ξ).prodMk_nhds (tendsto_decayLimit η))
    exact decayLimit_eq_of_tendsto hlim

@[simp]
theorem decayLimitHom_apply [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (ξ : DecayLieGaugeAlg IG G) :
    decayLimitHom IG G ξ = decayLimit ξ := (rfl)

variable (IG G) in
theorem decayLimitHom_surjective [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] :
    Function.Surjective (decayLimitHom IG G) := fun c ↦ by
  let ξ₀ : DecayLieGaugeAlg IG G :=
    ⟨fun _ ↦ c, contDiff_const, ⟨0, 1, zero_lt_one, fun x _ ↦ by simp [fderiv_const_apply]⟩⟩
  refine ⟨ξ₀, ?_⟩
  rw [decayLimitHom_apply]
  exact decayLimit_eq_of_tendsto tendsto_const_nhds

variable (IG G) in
/-- The Lie ideal of `O(r ^ (-3/2 - ε))` gauge parameters whose asymptotic limit at spatial
infinity vanishes (`SciPostversion2__1_.tex:508, 544`). -/
def decayZeroLieIdeal [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] :
    LieIdeal ℝ (DecayLieGaugeAlg IG G) :=
  (decayLimitHom IG G).ker

@[simp]
theorem mem_decayZeroLieIdeal_iff [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (ξ : DecayLieGaugeAlg IG G) :
    ξ ∈ decayZeroLieIdeal IG G ↔ Tendsto ξ (cocompact Space3) (𝓝 0) := by
  rw [decayZeroLieIdeal, LieHom.mem_ker, decayLimitHom_apply]
  exact ⟨fun h ↦ h ▸ tendsto_decayLimit ξ, fun h ↦ decayLimit_eq_of_tendsto h⟩

variable (IG G) in
/-- Lie algebra quotient isomorphism `DecayLieGaugeAlg IG G ⧸ decayZeroLieIdeal IG G ≃ₗ⁅ℝ⁆ 𝔤`
for `O(r ^ (-3/2 - ε))` gauge parameters (`SciPostversion2__1_.tex:508, 544`). -/
def decayQuotientLieEquiv [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] :
    (DecayLieGaugeAlg IG G ⧸ decayZeroLieIdeal IG G) ≃ₗ⁅ℝ⁆ AdjointLieFiber IG G :=
  LieHom.quotKerEquivOfSurjective (decayLimitHom IG G) (decayLimitHom_surjective IG G)

@[simp]
theorem decayQuotientLieEquiv_mk [CompleteSpace EG] [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (ξ : DecayLieGaugeAlg IG G) :
    decayQuotientLieEquiv IG G (LieSubmodule.Quotient.mk ξ) = decayLimit ξ := by
  rw [decayQuotientLieEquiv]
  exact LieHom.quotKerEquivOfSurjective_apply_mk (decayLimitHom IG G)
    (decayLimitHom_surjective IG G) ξ

end DecayLieAlgebraQuotient

end Papers.arxiv_2502_16151
