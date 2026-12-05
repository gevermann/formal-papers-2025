module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Appendix Lemmas for Extreme Non-Differentiability of Typical Lipschitz Mappings

This file formalizes Appendices A, B, and C.3–C.5 of Dymond and Maleva,
"Extreme non-differentiability of typical Lipschitz mappings" (`arXiv:2504.04117v1`).

## Main declarations

- `lipschitzOnWith_of_locallyLipschitzOn_of_locallyLipschitzOn_diff`:
  Local-to-global Lipschitz bound for a locally Lipschitz map on a convex open set whose local
  Lipschitz constant is bounded by `L` outside a negligible exceptional set `F`.
- `lipschitzOnWith_of_locallyLipschitzOn_of_norm_fderiv_le`:
  Derivative-bound variant of the local-to-global Lipschitz estimate outside an exceptional set `F`.
- `lipschitzOnWith_of_locallyLipschitzOn_of_ae_norm_fderiv_le`:
  Finite-dimensional local-to-global Lipschitz estimate under an a.e. derivative norm bound.
- `lipschitzOnWith_of_continuousOn_of_locallyLipschitzOn_open`:
  Gluing a locally `L`-Lipschitz bound on an open subset `U ⊆ Q` with an `L₂`-Lipschitz bound on
  `Q \ U` for a continuous map on a closed set `Q`.
- `hasFDerivAt_iff_of_densityPoint_eq`:
  At a Lebesgue density point of `{x ∈ H | f x = g x}`, two locally Lipschitz maps have the same
  Fréchet differentiability and Fréchet derivative.
- `hasFDerivAt_iff_of_densityPoint_closedBall_eq`:
  Closed-ball density point formulation of `hasFDerivAt_iff_of_densityPoint_eq`.
- `ae_differentiableAt_and_fderiv_eq_of_locallyLipschitzOn`:
  Finite-dimensional codomain consequence: two locally Lipschitz maps are a.e. Fréchet
  differentiable with equal derivatives on their coincidence set.
- `isClosed_unitSphere_hasLineDerivAt`:
  Closedness of the set of unit directions in which a Lipschitz map has directional derivative
  agreeing with a fixed bounded linear operator.
- `contDiffOn_one_and_hasFDerivAt_of_ae_hasFDerivAt`:
  A Lipschitz map on an open subset of a finite-dimensional normed space whose Fréchet derivative
  agrees a.e. with a continuous operator-valued map `Φ` is `C¹` with derivative `Φ` everywhere.
- `exists_uniform_fderiv_remainder_le_on_compact`:
  Uniform first-order Taylor remainder estimate for a `C¹` map on a compact subset of an open set.
- `exists_isOpen_closure_subset_measure_frontier_eq_zero`:
  Separating a compact subset of an open set in a finite-dimensional normed space by an open set
  whose topological boundary has Haar measure zero.
- `exists_isOpen_closure_subset_inter_disjoint_tsupport`:
  Shrinking an open neighborhood of a compact set inside finitely many open sets while avoiding
  all tail supports of a locally finite family.
- `exists_isOpen_closure_subset_inter_disjoint_tsupport_measure_frontier_zero`:
  Finite-dimensional version additionally guaranteeing a Haar-null frontier.
- `exists_countable_smooth_lipschitz_partitionOfUnity`:
  Countable `C^∞` globally Lipschitz locally finite partition of unity with compact supports
  inside an open subset of a finite-dimensional real normed space.

## Source correspondence

- `\label{lem:lip-loc_glob}` (Lemma A.1):
  `lipschitzOnWith_of_locallyLipschitzOn_of_locallyLipschitzOn_diff` and
  `lipschitzOnWith_of_locallyLipschitzOn_of_norm_fderiv_le`
- `\label{cor:lip-loc_glob}` (Corollary A.2):
  `lipschitzOnWith_of_locallyLipschitzOn_of_ae_norm_fderiv_le`
- `\label{lemma:awkward_lipschitz_bound}` (Lemma A.3):
  `lipschitzOnWith_of_continuousOn_of_locallyLipschitzOn_open`
- `\label{lemma:dsty_pt}` (Theorem B.1):
  `hasFDerivAt_iff_of_densityPoint_eq`, `hasFDerivAt_iff_of_densityPoint_closedBall_eq`,
  `ae_differentiableAt_and_fderiv_eq_of_locallyLipschitzOn`
- `\label{lemma:closure_good_directions}` (Lemma B.2):
  `isClosed_unitSphere_hasLineDerivAt`
- `\label{lemma:der_equal_cts_ae_implies_evrywh}` (Theorem B.3):
  `contDiffOn_one_and_hasFDerivAt_of_ae_hasFDerivAt`
- `\label{lemma:C1_compact_uniform}` (Lemma C.3):
  `exists_uniform_fderiv_remainder_le_on_compact`
- `\label{rem:lip-loc_glob}` (Remark C.4):
  `exists_isOpen_closure_subset_measure_frontier_eq_zero`
- `\label{lemma:commpact_partition_unity}` (Lemma C.5):
  `exists_isOpen_closure_subset_inter_disjoint_tsupport` and
  `exists_isOpen_closure_subset_inter_disjoint_tsupport_measure_frontier_zero`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Measure Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2504_04117

/-! ### Appendix A: Local to global Lipschitz estimates -/

section AppendixA

/-- Scalar reduction step for local-to-global Lipschitz bounds along a single line segment
avoiding `F` up to `μH[1]`-measure zero. -/
private lemma abs_sub_le_along_segment {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F U : Set X} (hU_conv : Convex ℝ U) {g : X → Y} {L : ℝ≥0}
    (hg_loc : LocallyLipschitzOn U g)
    {x' y' : X} (hx' : x' ∈ U) (hy' : y' ∈ U)
    (hnull : μH[1] (segment ℝ x' y' ∩ F) = 0)
    (hderiv : ∀ z ∈ U \ F, ∀ v : X, ‖v‖ = 1 → ∀ w : StrongDual ℝ Y, ‖w‖ ≤ 1 →
      ∀ t d : ℝ, t ∈ Ioc 0 d →
        (∀ r ∈ Icc 0 d, x' + r • v ∈ U) →
        volume (Icc 0 d ∩ (fun s ↦ x' + s • v) ⁻¹' F) = 0 →
        HasDerivAt (fun s : ℝ ↦ w (g (x' + s • v)))
          (deriv (fun s : ℝ ↦ w (g (x' + s • v))) t) t →
        z = x' + t • v → |deriv (fun s : ℝ ↦ w (g (x' + s • v))) t| ≤ (L : ℝ))
    (w : StrongDual ℝ Y) (hw : ‖w‖ ≤ 1) :
    |w (g y') - w (g x')| ≤ (L : ℝ) * ‖y' - x'‖ := by
  by_cases hxy : x' = y'
  · subst hxy; simp
  set d : ℝ := ‖y' - x'‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr (Ne.symm hxy)
  set v : X := d⁻¹ • (y' - x')
  have hv_norm : ‖v‖ = 1 := by
    rw [show v = d⁻¹ • (y' - x') from rfl, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
  set γ : ℝ → X := fun t ↦ x' + t • v
  have hγ_seg : ∀ t ∈ Icc (0 : ℝ) d, γ t ∈ segment ℝ x' y' := fun t ht ↦ by
    refine ⟨1 - t / d, t / d, by linarith [(div_le_one hd_pos).mpr ht.2],
      div_nonneg ht.1 hd_pos.le, by ring, ?_⟩
    simp only [γ, v, smul_sub, sub_smul, one_smul, smul_smul, div_eq_mul_inv]; abel
  have hγ_U : ∀ t ∈ Icc (0 : ℝ) d, γ t ∈ U := fun t ht ↦
    hU_conv.segment_subset hx' hy' (hγ_seg t ht)
  have hγ_d : γ d = y' := by
    simp only [γ, v, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    simp only [γ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv_norm, mul_one,
      Real.norm_eq_abs]
  have h_loc_Icc : LocallyLipschitzOn (Icc 0 d) (fun t ↦ w (g (γ t))) := fun t ht ↦ by
    obtain ⟨K, s, hs, hK⟩ := hg_loc (hγ_U t ht)
    have hγ_tend : Tendsto γ (𝓝[Icc 0 d] t) (𝓝[U] (γ t)) :=
      hγ_iso.continuous.continuousWithinAt.tendsto_nhdsWithin fun r hr ↦ hγ_U r hr
    refine ⟨‖w‖₊ * K, γ ⁻¹' s, hγ_tend hs, ?_⟩
    have h2 : LipschitzOnWith ((‖w‖₊ * K) * 1) ((w ∘ g) ∘ γ) (γ ⁻¹' s) :=
      (w.lipschitzWith.comp_lipschitzOnWith hK).comp hγ_iso.lipschitzWith.lipschitzOnWith
        (mapsTo_preimage γ s)
    simpa [Function.comp_def] using h2
  obtain ⟨K_seg, hK_seg⟩ := h_loc_Icc.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hK_uIcc : LipschitzOnWith K_seg (fun t ↦ w (g (γ t))) (uIcc 0 d) := by
    rwa [uIcc_of_le hd_pos.le]
  have hAC : AbsolutelyContinuousOnInterval (fun t ↦ w (g (γ t))) 0 d :=
    hK_uIcc.absolutelyContinuousOnInterval
  have hftc : ∫ t in (0 : ℝ)..d, deriv (fun s ↦ w (g (γ s))) t = w (g y') - w (g x') := by
    simpa [γ, hγ_d] using hAC.integral_deriv_eq_sub
  have hpre_null : volume (Icc 0 d ∩ γ ⁻¹' F) = 0 := by
    have himg : γ '' (Icc 0 d ∩ γ ⁻¹' F) ⊆ segment ℝ x' y' ∩ F := by
      rintro z ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨hγ_seg t ht1, ht2⟩
    have hμ0 : μH[1] (γ '' (Icc 0 d ∩ γ ⁻¹' F)) = 0 := measure_mono_null himg hnull
    rwa [hγ_iso.hausdorffMeasure_image (Or.inl zero_le_one),
      MeasureTheory.hausdorffMeasure_real] at hμ0
  have hae_bound : ∀ᵐ t ∂volume, t ∈ uIoc 0 d → ‖deriv (fun s ↦ w (g (γ s))) t‖ ≤ (L : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpre_null, hAC.ae_differentiableAt]
      with t htnotF htdiff htIoc
    rw [uIoc_of_le hd_pos.le] at htIoc
    have htIcc : t ∈ Icc 0 d := Ioc_subset_Icc_self htIoc
    have htdiff' : DifferentiableAt ℝ (fun s ↦ w (g (γ s))) t :=
      htdiff (by rwa [uIcc_of_le hd_pos.le])
    rw [Real.norm_eq_abs]
    exact hderiv (γ t) ⟨hγ_U t htIcc, fun hF ↦ htnotF ⟨htIcc, hF⟩⟩ v hv_norm w hw t d htIoc
      hγ_U hpre_null htdiff'.hasDerivAt rfl
  rw [← hftc, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..d, deriv (fun s ↦ w (g (γ s))) t‖
      ≤ (L : ℝ) * |d - 0| := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bound
    _ = (L : ℝ) * d := by rw [sub_zero, abs_of_pos hd_pos]

/-- Common core for local-to-global Lipschitz bounds: deduce global `LipschitzOnWith L g U` from
the segment bound on approximating pairs `(x', y')` for every unit dual functional. -/
private lemma lipschitzOnWith_of_approx_segment_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F U : Set X} {g : X → Y} {L : ℝ≥0}
    (happrox : ∀ ε > 0, ∀ x ∈ U, ∀ y ∈ U,
      ∃ x' ∈ U, ∃ y' ∈ U, ‖x - x'‖ < ε ∧ ‖y - y'‖ < ε ∧ μH[1] (segment ℝ x' y' ∩ F) = 0)
    (hg_loc : LocallyLipschitzOn U g)
    (hseg : ∀ x' ∈ U, ∀ y' ∈ U, μH[1] (segment ℝ x' y' ∩ F) = 0 →
      ∀ w : StrongDual ℝ Y, ‖w‖ ≤ 1 → |w (g y') - w (g x')| ≤ (L : ℝ) * ‖y' - x'‖) :
    LipschitzOnWith L g U := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro y hy x hx
  obtain ⟨w, hw_norm, hw_eq⟩ := exists_dual_vector'' ℝ (g y - g x)
  have hw_eq' : w (g y) - w (g x) = ‖g y - g x‖ := by simpa [map_sub] using hw_eq
  rw [← hw_eq']
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hwg_cont : ContinuousOn (fun z ↦ w (g z)) U :=
    w.continuous.comp_continuousOn hg_loc.continuousOn
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hwg_cont x hx) (δ / 3) (by positivity)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hwg_cont y hy) (δ / 3) (by positivity)
  set ε : ℝ := min (min ε₁ ε₂) (δ / (6 * ((L : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) (by positivity)
  obtain ⟨x', hx', y', hy', hxx', hyy', hnull⟩ := happrox ε hε_pos x hx y hy
  have h1 : |w (g x') - w (g x)| < δ / 3 := by
    have : dist x' x < ε₁ := by
      rw [dist_comm, dist_eq_norm]
      exact hxx'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    simpa [Real.dist_eq] using hε₁ hx' this
  have h2 : |w (g y') - w (g y)| < δ / 3 := by
    have : dist y' y < ε₂ := by
      rw [dist_comm, dist_eq_norm]
      exact hyy'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    simpa [Real.dist_eq] using hε₂ hy' this
  have h3 : |w (g y') - w (g x')| ≤ (L : ℝ) * ‖y' - x'‖ :=
    hseg x' hx' y' hy' hnull w hw_norm
  have hnorm_tri : ‖y' - x'‖ ≤ ‖y - x‖ + 2 * ε := by
    have hsplit : y' - x' = (y - x) + (y' - y) + (x - x') := by abel
    calc ‖y' - x'‖
        ≤ ‖(y - x) + (y' - y)‖ + ‖x - x'‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖y - x‖ + ‖y' - y‖ + ‖x - x'‖ := by gcongr; exact norm_add_le _ _
      _ = ‖y - x‖ + ‖y - y'‖ + ‖x - x'‖ := by rw [norm_sub_rev y' y]
      _ ≤ ‖y - x‖ + ε + ε := by linarith
      _ = ‖y - x‖ + 2 * ε := by ring
  have hLε : (L : ℝ) * (2 * ε) ≤ δ / 3 := by
    have hε_le : ε ≤ δ / (6 * ((L : ℝ) + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc (L : ℝ) * (2 * ε)
        ≤ (L : ℝ) * (2 * (δ / (6 * ((L : ℝ) + 1)))) := by gcongr
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * (δ / 3) := by field_simp; ring
      _ ≤ 1 * (δ / 3) := by gcongr; exact (div_le_one hpos).mpr (by linarith)
      _ = δ / 3 := one_mul _
  have ha : w (g y) - w (g y') ≤ |w (g y') - w (g y)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hb : w (g y') - w (g x') ≤ |w (g y') - w (g x')| := le_abs_self _
  have hc : w (g x') - w (g x) ≤ |w (g x') - w (g x)| := le_abs_self _
  have hLmul : (L : ℝ) * ‖y' - x'‖ ≤ (L : ℝ) * ‖y - x‖ + (L : ℝ) * (2 * ε) := by
    have := mul_le_mul_of_nonneg_left hnorm_tri L.coe_nonneg; linarith
  linarith

/-- Local-to-global Lipschitz estimate (case (i)): if `g` is locally Lipschitz on a convex set
`U`, locally `L`-Lipschitz on `U \ F` (in the subspace topology), and every pair of points in `U`
can be approximated arbitrarily closely by a pair whose joining segment meets `F` in a set of
`1`-dimensional Hausdorff measure zero, then `g` is `L`-Lipschitz on `U`. -/
theorem lipschitzOnWith_of_locallyLipschitzOn_of_locallyLipschitzOn_diff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F U : Set X} (hU_conv : Convex ℝ U)
    (happrox : ∀ ε > 0, ∀ x ∈ U, ∀ y ∈ U,
      ∃ x' ∈ U, ∃ y' ∈ U, ‖x - x'‖ < ε ∧ ‖y - y'‖ < ε ∧ μH[1] (segment ℝ x' y' ∩ F) = 0)
    {g : X → Y} {L : ℝ≥0}
    (hg_loc : LocallyLipschitzOn U g)
    (hg_diff : ∀ x ∈ U \ F, ∃ s ∈ 𝓝[U \ F] x, LipschitzOnWith L g s) :
    LipschitzOnWith L g U := by
  refine lipschitzOnWith_of_approx_segment_bound happrox hg_loc
    fun x' hx' y' hy' hnull w hw ↦ ?_
  refine abs_sub_le_along_segment hU_conv hg_loc hx' hy' hnull
    (fun z hz v hv w hw t d htIoc hγ_U hpre_null hderiv hz_eq ↦ ?_) w hw
  obtain ⟨s, hs, hLs⟩ := hg_diff z hz
  obtain ⟨V, hV_open, hzV, hVs⟩ := mem_nhdsWithin.mp hs
  have hz_s : z ∈ s := hVs ⟨hzV, hz⟩
  have hγ_lip : LipschitzWith 1 (fun r : ℝ ↦ x' + r • v) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, mul_one,
        NNReal.coe_one, one_mul, Real.norm_eq_abs, le_rfl]
  have hpre_V : (fun r : ℝ ↦ x' + r • v) ⁻¹' V ∈ 𝓝 t :=
    hγ_lip.continuous.continuousAt.preimage_mem_nhds (hz_eq ▸ hV_open.mem_nhds hzV)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hpre_V
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hslope_ev : ∀ᶠ c in 𝓝[≠] (0 : ℝ),
      dist (c⁻¹ • (w (g (x' + (t + c) • v)) - w (g (x' + t • v))))
        (deriv (fun r ↦ w (g (x' + r • v))) t) < ε :=
    hderiv.tendsto_slope_zero.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope_ev)
  set r : ℝ := min (min t δ₀) δ₁
  have hr_pos : 0 < r := lt_min (lt_min htIoc.1 hδ₀_pos) hδ₁_pos
  have hex_u : ∃ u ∈ Ioo (t - r) t, x' + u • v ∉ F := by
    by_contra hall; push Not at hall
    have hsub : Ioo (t - r) t ⊆ Icc 0 d ∩ (fun s ↦ x' + s • v) ⁻¹' F := fun u hu ↦
      ⟨⟨by linarith [hu.1, min_le_left (min t δ₀) δ₁, min_le_left t δ₀],
        hu.2.le.trans htIoc.2⟩, hall u hu⟩
    have hvol0 : volume (Ioo (t - r) t) = 0 := measure_mono_null hsub hpre_null
    rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_eq_zero] at hvol0
    linarith
  obtain ⟨u, hu, hu_notF⟩ := hex_u
  set c : ℝ := u - t
  have hc_neg : c < 0 := sub_neg.mpr hu.2
  have hc_ne : c ≠ 0 := hc_neg.ne
  have hc_abs : |c| < r := by rw [abs_of_neg hc_neg]; linarith [hu.1]
  have hu_U : x' + u • v ∈ U := hγ_U u
    ⟨by linarith [hu.1, min_le_left (min t δ₀) δ₁, min_le_left t δ₀], hu.2.le.trans htIoc.2⟩
  have hu_V : x' + u • v ∈ V := hδ₀ (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hc_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hu_s : x' + u • v ∈ s := hVs ⟨hu_V, hu_U, hu_notF⟩
  have htc : t + c = u := add_sub_cancel t u
  have hclose : |c⁻¹ * (w (g (x' + (t + c) • v)) - w (g (x' + t • v))) -
      deriv (fun r ↦ w (g (x' + r • v))) t| < ε := by
    simpa [Real.dist_eq, smul_eq_mul] using hδ₁ (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hc_abs.trans_le (min_le_right _ _)) hc_ne
  have hquot_le : |c⁻¹ * (w (g (x' + (t + c) • v)) - w (g (x' + t • v)))| ≤ (L : ℝ) := by
    rw [htc, ← hz_eq, abs_mul, abs_inv]
    have hwg : |w (g (x' + u • v)) - w (g z)| ≤ ‖w‖ * ((L : ℝ) * ‖(x' + u • v) - z‖) := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (w.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hLs.norm_sub_le hu_s hz_s) (norm_nonneg w))
    have hxz_norm : ‖(x' + u • v) - z‖ = |c| := by
      rw [hz_eq, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    rw [hxz_norm] at hwg
    calc |c|⁻¹ * |w (g (x' + u • v)) - w (g z)|
        ≤ |c|⁻¹ * (‖w‖ * ((L : ℝ) * |c|)) :=
          mul_le_mul_of_nonneg_left hwg (inv_nonneg.mpr (abs_nonneg c))
      _ = ‖w‖ * (L : ℝ) := by
          have hc0 : |c| ≠ 0 := abs_ne_zero.mpr hc_ne
          field_simp [hc0]
      _ ≤ 1 * (L : ℝ) := mul_le_mul_of_nonneg_right hw L.coe_nonneg
      _ = (L : ℝ) := one_mul _
  have htri : |deriv (fun r ↦ w (g (x' + r • v))) t| ≤
      |c⁻¹ * (w (g (x' + (t + c) • v)) - w (g (x' + t • v))) -
        deriv (fun r ↦ w (g (x' + r • v))) t| +
      |c⁻¹ * (w (g (x' + (t + c) • v)) - w (g (x' + t • v)))| := by
    simpa [abs_sub_comm] using abs_sub_le
      (deriv (fun r ↦ w (g (x' + r • v))) t)
      (c⁻¹ * (w (g (x' + (t + c) • v)) - w (g (x' + t • v)))) 0
  linarith

/-- Local-to-global Lipschitz estimate (case (ii)): if `g` is locally Lipschitz on a convex set
`U`, Fréchet differentiable with `‖fderiv ℝ g x‖ ≤ L` on `U \ F`, and every pair of points in `U`
can be approximated arbitrarily closely by a pair whose joining segment meets `F` in a set of
`1`-dimensional Hausdorff measure zero, then `g` is `L`-Lipschitz on `U`. -/
theorem lipschitzOnWith_of_locallyLipschitzOn_of_norm_fderiv_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F U : Set X} (hU_conv : Convex ℝ U)
    (happrox : ∀ ε > 0, ∀ x ∈ U, ∀ y ∈ U,
      ∃ x' ∈ U, ∃ y' ∈ U, ‖x - x'‖ < ε ∧ ‖y - y'‖ < ε ∧ μH[1] (segment ℝ x' y' ∩ F) = 0)
    {g : X → Y} {L : ℝ≥0}
    (hg_loc : LocallyLipschitzOn U g)
    (hg_diff : ∀ x ∈ U \ F, DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ L) :
    LipschitzOnWith L g U := by
  refine lipschitzOnWith_of_approx_segment_bound happrox hg_loc
    fun x' hx' y' hy' hnull w hw ↦ ?_
  refine abs_sub_le_along_segment hU_conv hg_loc hx' hy' hnull
    (fun z hz v hv w hw t _ _ _ _ hderiv hz_eq ↦ ?_) w hw
  obtain ⟨hg_d, hg_norm⟩ := hg_diff z hz
  have hline : HasDerivAt (fun s : ℝ ↦ x' + s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x'
  have hcomp : HasDerivAt (fun s : ℝ ↦ w (g (x' + s • v))) (w (fderiv ℝ g z v)) t := by
    have h1 : HasFDerivAt (w ∘ g) (w.comp (fderiv ℝ g z)) (x' + t • v) := by
      rw [← hz_eq]; exact w.hasFDerivAt.comp z hg_d.hasFDerivAt
    simpa [Function.comp_def] using h1.comp_hasDerivAt t hline
  rw [hderiv.unique hcomp, ← Real.norm_eq_abs]
  calc ‖w (fderiv ℝ g z v)‖
      ≤ ‖w‖ * ‖fderiv ℝ g z v‖ := w.le_opNorm _
    _ ≤ 1 * (‖fderiv ℝ g z‖ * ‖v‖) := by gcongr; exact (fderiv ℝ g z).le_opNorm v
    _ = ‖fderiv ℝ g z‖ := by rw [one_mul, hv, mul_one]
    _ ≤ (L : ℝ) := hg_norm

/-- Finite-dimensional corollary of the local-to-global Lipschitz estimate: if `g` is locally
Lipschitz on a convex open subset `U` of a finite-dimensional real normed space and satisfies
`‖fderiv ℝ g x‖ ≤ L` almost everywhere on `U`, then `g` is `L`-Lipschitz on `U`. -/
theorem lipschitzOnWith_of_locallyLipschitzOn_of_ae_norm_fderiv_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {g : X → Y} {L : ℝ≥0}
    (hg_loc : LocallyLipschitzOn U g)
    (hg_ae : ∀ᵐ x ∂(μ.restrict U), DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ L) :
    LipschitzOnWith L g U := by
  let B : Set X := {x ∈ U | ¬ (DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ L)}
  have hB_null : μ B = 0 := by
    have h1 := (ae_restrict_iff' hU_open.measurableSet).mp hg_ae
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with x hx hmem using hmem.2 (hx hmem.1)
  let F : Set X := toMeasurable μ B ∩ U
  have hF_meas : MeasurableSet F := (measurableSet_toMeasurable μ B).inter hU_open.measurableSet
  have hF_null : μ F = 0 := measure_mono_null inter_subset_left (by rwa [measure_toMeasurable])
  have hdiff : ∀ x ∈ U \ F, DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ L := fun x ⟨hxU, hxnotF⟩ ↦ by
    by_contra hnot
    exact hxnotF ⟨subset_toMeasurable μ B ⟨hxU, hnot⟩, hxU⟩
  refine lipschitzOnWith_of_locallyLipschitzOn_of_norm_fderiv_le hU_conv ?_ hg_loc hdiff
  intro ε hε x hx y hy
  by_cases hxy : x = y
  · subst hxy
    refine ⟨x, hx, x, hx, by simpa, by simpa, ?_⟩
    have hseg0 : μH[1] (segment ℝ x x) = 0 := by
      rw [MeasureTheory.hausdorffMeasure_segment x x, edist_self]
    exact measure_mono_null inter_subset_left hseg0
  set d : ℝ := ‖y - x‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr (Ne.symm hxy)
  set v : X := d⁻¹ • (y - x)
  have hv_norm : ‖v‖ = 1 := by
    rw [show v = d⁻¹ • (y - x) from rfl, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU_open x hx
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hU_open y hy
  set r : ℝ := min (min r₁ r₂) ε
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) hε
  let Lmap : ℝ →ₗ[ℝ] X := LinearMap.toSpanSingleton ℝ X v
  have hae_line : ∀ᵐ z ∂μ, ∀ᵐ t : ℝ ∂volume, z + t • v ∉ F := by
    have hcomp : ∀ᵐ z ∂μ, z ∈ Fᶜ := measure_eq_zero_iff_ae_notMem.mp hF_null
    simpa [Lmap, LinearMap.toSpanSingleton_apply] using
      (MeasureTheory.ae_ae_add_linearMap_mem_iff Lmap volume μ hF_meas.compl).mpr hcomp
  have hpos_ball : μ (Metric.ball x r) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos (μ := μ) (Metric.ball x r) isOpen_ball
      (Metric.nonempty_ball.mpr hr_pos)
  have hex : ∃ x' ∈ Metric.ball x r, ∀ᵐ t : ℝ ∂volume, x' + t • v ∉ F := by
    by_contra hall; push Not at hall
    exact hpos_ball (measure_mono_null (fun z hz ↦ hall z hz) (ae_iff.mp hae_line))
  obtain ⟨x', hx'_ball, hx'_ae⟩ := hex
  set y' : X := x' + (y - x)
  have hxx' : ‖x - x'‖ < ε := by
    have hlt : dist x' x < r := Metric.mem_ball.mp hx'_ball
    rw [dist_comm, dist_eq_norm] at hlt; exact hlt.trans_le (min_le_right _ _)
  have hyy' : ‖y - y'‖ < ε := by rwa [show y - y' = x - x' by simp only [y']; abel]
  have hx'U : x' ∈ U := hr₁ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    hx'_ball)
  have hy'U : y' ∈ U := hr₂ <| by
    rw [Metric.mem_ball, dist_eq_norm, show y' - y = x' - x by simp only [y']; abel, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hx'_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨x', hx'U, y', hy'U, hxx', hyy', ?_⟩
  let γ : ℝ → X := fun t ↦ x' + t • v
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    simp only [γ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv_norm, mul_one,
      Real.norm_eq_abs]
  have hsub_img : segment ℝ x' y' ∩ F ⊆ γ '' {t : ℝ | x' + t • v ∈ F} := by
    rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, hzF⟩
    have hpt : a • x' + b • y' = x' + (b * d) • v := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul]
      simp only [y', v, smul_add, smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one,
        smul_sub]; abel
    exact ⟨b * d, by change x' + (b * d) • v ∈ F; rwa [← hpt], hpt.symm⟩
  refine measure_mono_null hsub_img ?_
  rw [hγ_iso.hausdorffMeasure_image (Or.inl zero_le_one), MeasureTheory.hausdorffMeasure_real]
  simpa using ae_iff.mp hx'_ae

/-- Helper: if `f` is continuous on `[0, 1]` along `[x, y]` and locally `L`-Lipschitz on `[0, 1)`
along `[x, y]`, then `‖f y - f x‖ ≤ L * ‖y - x‖`. -/
private lemma norm_sub_le_of_continuousOn_segment_of_locallyLipschitzOn_Ico {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {f : X → Y} {L : ℝ≥0} {x y : X}
    (hcont : ContinuousOn (fun t : ℝ ↦ f (x + t • (y - x))) (Icc 0 1))
    (hloc : ∀ t ∈ Ico (0 : ℝ) 1,
      ∃ s ∈ 𝓝 t, LipschitzOnWith L f ((fun r : ℝ ↦ x + r • (y - x)) '' s)) :
    ‖f y - f x‖ ≤ (L : ℝ) * ‖y - x‖ := by
  let γ : ℝ → X := fun t ↦ x + t • (y - x)
  have hγ_lip : ∀ t₁ t₂ : ℝ, ‖γ t₁ - γ t₂‖ = |t₁ - t₂| * ‖y - x‖ := fun t₁ t₂ ↦ by
    simp only [γ, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have h_ico : ∀ s ∈ Ico (0 : ℝ) 1, ‖f (γ s) - f (γ 0)‖ ≤ (L : ℝ) * s * ‖y - x‖ := by
    intro s hs
    have hcomp_loc : ∀ t ∈ Icc (0 : ℝ) s,
        ∃ u ∈ 𝓝 t, LipschitzOnWith (L * ‖y - x‖₊) (f ∘ γ) u := fun t ht ↦ by
      obtain ⟨u, hu, hLu⟩ := hloc t ⟨ht.1, ht.2.trans_lt hs.2⟩
      refine ⟨u, hu, lipschitzOnWith_iff_norm_sub_le.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have h1 := hLu.norm_sub_le (mem_image_of_mem γ ht₁) (mem_image_of_mem γ ht₂)
      rw [hγ_lip] at h1
      simp only [Function.comp_apply, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]; linarith
    let S : Set ℝ := {t ∈ Icc 0 s | ∀ ε > 0, ‖f (γ t) - f (γ 0)‖ ≤ ((L : ℝ) * ‖y - x‖ + ε) * t}
    suffices hsS : s ∈ S by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [hδ.le]
      · linarith [hsS.2 (δ / s) (div_pos hδ hs_pos), div_mul_cancel₀ δ hs_pos.ne']
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hs.1⟩, fun _ _ ↦ by simp⟩
    have hS_bdd : BddAbove S := ⟨s, fun t ht ↦ ht.1.2⟩
    set c : ℝ := sSup S
    have hc_mem : c ∈ Icc (0 : ℝ) s := ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun t ht ↦ ht.1.2⟩
    have hcS : c ∈ S := by
      refine ⟨hc_mem, fun ε hε ↦ ?_⟩
      obtain ⟨u, hu, hLu⟩ := hcomp_loc c hc_mem
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hu
      have h_exists : ∃ t ∈ S, c - r < t ∧ t ≤ c := by
        by_contra hno; push Not at hno
        have hle_cr : c ≤ c - r := csSup_le ⟨0, h0S⟩ fun t ht ↦ by
          by_contra hlt; push Not at hlt; exact (hno t ht hlt).not_ge (le_csSup hS_bdd ht)
        linarith
      obtain ⟨t, htS, htc_gt, htc_le⟩ := h_exists
      have ht_ball : t ∈ Metric.ball c r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      have hct := hLu.norm_sub_le (hr (Metric.mem_ball_self hr_pos)) (hr ht_ball)
      simp only [Function.comp_apply, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr htc_le)] at hct
      have htri : ‖f (γ c) - f (γ 0)‖ ≤ ‖f (γ c) - f (γ t)‖ + ‖f (γ t) - f (γ 0)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith [htS.2 ε hε, mul_nonneg hε.le (sub_nonneg.mpr htc_le)]
    have hc_eq : c = s := by
      by_contra hne
      have hc_lt : c < s := lt_of_le_of_ne hc_mem.2 hne
      obtain ⟨u, hu, hLu⟩ := hcomp_loc c hc_mem
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hu
      set t₁ : ℝ := min s (c + r / 2)
      have hc_lt_t₁ : c < t₁ := lt_min hc_lt (by linarith)
      have ht₁_ball : t₁ ∈ Metric.ball c r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_lt_t₁.le)]
        linarith [min_le_right s (c + r / 2)]
      have ht₁S : t₁ ∈ S := by
        refine ⟨⟨hc_mem.1.trans hc_lt_t₁.le, min_le_left _ _⟩, fun ε hε ↦ ?_⟩
        have h1 := hLu.norm_sub_le (hr ht₁_ball) (hr (Metric.mem_ball_self hr_pos))
        simp only [Function.comp_apply, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hc_lt_t₁.le)] at h1
        have htri : ‖f (γ t₁) - f (γ 0)‖ ≤ ‖f (γ t₁) - f (γ c)‖ + ‖f (γ c) - f (γ 0)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [hcS.2 ε hε, mul_nonneg hε.le (sub_nonneg.mpr hc_lt_t₁.le)]
      exact hc_lt_t₁.not_ge (le_csSup hS_bdd ht₁S)
    rwa [← hc_eq]
  have htend_lhs : Tendsto (fun s : ℝ ↦ ‖f (γ s) - f (γ 0)‖) (𝓝[<] 1) (𝓝 ‖f (γ 1) - f (γ 0)‖) := by
    have hle_filt : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] (1 : ℝ) := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
    exact (((hcont 1 ⟨zero_le_one, le_rfl⟩).mono_left hle_filt).sub tendsto_const_nhds).norm
  have htend_rhs : Tendsto (fun s : ℝ ↦ (L : ℝ) * s * ‖y - x‖) (𝓝[<] 1)
      (𝓝 ((L : ℝ) * 1 * ‖y - x‖)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousWithinAt
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖f (γ s) - f (γ 0)‖ ≤ (L : ℝ) * s * ‖y - x‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs using h_ico s ⟨hs.1.le, hs.2⟩
  simpa [γ] using le_of_tendsto_of_tendsto htend_lhs htend_rhs hev

/-- First exit point from an open set `U` along a segment starting in `U` that leaves `U`. -/
private lemma exists_exit_time_segment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U Q : Set X} (hUQ : U ⊆ Q) (hU_open : IsOpen U) (hQ_closed : IsClosed Q)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ U) (hexit : ∃ t ∈ Icc (0 : ℝ) 1, x₁ + t • (x₂ - x₁) ∉ U) :
    ∃ t₀ ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Ico (0 : ℝ) t₀, x₁ + t • (x₂ - x₁) ∈ U) ∧
      x₁ + t₀ • (x₂ - x₁) ∈ Q \ U := by
  let γ : ℝ → X := fun t ↦ x₁ + t • (x₂ - x₁)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let E : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ U}
  obtain ⟨t_out, ht_out_Icc, ht_out_notU⟩ := hexit
  have hE_ne : E.Nonempty := ⟨t_out, ht_out_Icc, ht_out_notU⟩
  have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf E
  have ht₀_mem : t₀ ∈ E :=
    (isClosed_Icc.inter (hU_open.isClosed_compl.preimage hγ_cont)).csInf_mem hE_ne hE_bdd
  have ht₀_pos : 0 < t₀ := by
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp (hU_open.preimage hγ_cont) 0
      (by simpa [γ] using hx₁)
    refine (lt_min hr_pos zero_lt_one).trans_le (le_csInf hE_ne fun t ht ↦ ?_)
    by_contra hlt; push Not at hlt
    exact ht.2 (hr (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1.1]
      exact hlt.trans_le (min_le_left _ _)))
  have ht₀_U : ∀ t ∈ Ico (0 : ℝ) t₀, γ t ∈ U := fun t ht ↦ by
    by_contra hnot
    exact ht.2.not_ge (csInf_le hE_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hnot⟩)
  have hb_cl : γ t₀ ∈ closure U := mem_closure_of_tendsto
    (hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht using ht₀_U t ⟨ht.1.le, ht.2⟩)
  exact ⟨t₀, ⟨ht₀_pos, ht₀_mem.1.2⟩, ht₀_U, ⟨hQ_closed.closure_subset_iff.mpr hUQ hb_cl, ht₀_mem.2⟩⟩

/-- Gluing a locally `L`-Lipschitz estimate on an open subset `U ⊆ Q` with an `L₂`-Lipschitz
estimate on `Q \ U` for a continuous function `f` on a closed set `Q`: `f` is `max L L₂`-Lipschitz
on all of `Q`. -/
theorem lipschitzOnWith_of_continuousOn_of_locallyLipschitzOn_open {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {U Q : Set X} (hUQ : U ⊆ Q) (hU_open : IsOpen U) (hQ_closed : IsClosed Q)
    {f : X → Y} {L L₂ : ℝ≥0} (hf_cont : ContinuousOn f Q)
    (hf_U : ∀ x ∈ U, ∃ s ∈ 𝓝 x, LipschitzOnWith L f s)
    (hf_diff : LipschitzOnWith L₂ f (Q \ U)) :
    LipschitzOnWith (max L L₂) f Q := by
  have hL_le : (L : ℝ) ≤ ((max L L₂ : ℝ≥0) : ℝ) := by exact_mod_cast le_max_left L L₂
  have hL₂_le : (L₂ : ℝ) ≤ ((max L L₂ : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right L L₂
  have hmixed : ∀ x₁ ∈ U, ∀ x₂ ∈ Q \ U,
      ‖f x₂ - f x₁‖ ≤ ((max L L₂ : ℝ≥0) : ℝ) * ‖x₂ - x₁‖ := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, ht₀_U, hb_diff⟩ := exists_exit_time_segment hUQ hU_open
      hQ_closed hx₁ ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hx₂.2⟩
    set b : X := x₁ + t₀ • (x₂ - x₁)
    have hcont_seg : ContinuousOn (fun s : ℝ ↦ f (x₁ + s • (b - x₁))) (Icc 0 1) :=
      hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun s hs ↦ by
          rw [show x₁ + s • (b - x₁) = x₁ + (s * t₀) • (x₂ - x₁) by
            simp only [b, add_sub_cancel_left, smul_smul]]
          rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
          · simpa [b] using hb_diff.1
          · exact hUQ (ht₀_U (s * t₀) ⟨mul_nonneg hs.1 ht₀_pos.le,
              (mul_lt_iff_lt_one_left ht₀_pos).mpr hs_lt⟩)
    have hloc_seg : ∀ s ∈ Ico (0 : ℝ) 1,
        ∃ u ∈ 𝓝 s, LipschitzOnWith L f ((fun r : ℝ ↦ x₁ + r • (b - x₁)) '' u) := fun s hs ↦ by
      have hpt_U : x₁ + s • (b - x₁) ∈ U := by
        rw [show x₁ + s • (b - x₁) = x₁ + (s * t₀) • (x₂ - x₁) by
          simp only [b, add_sub_cancel_left, smul_smul]]
        exact ht₀_U (s * t₀) ⟨mul_nonneg hs.1 ht₀_pos.le, (mul_lt_iff_lt_one_left ht₀_pos).mpr hs.2⟩
      obtain ⟨w, hw, hLw⟩ := hf_U _ hpt_U
      exact ⟨(fun r : ℝ ↦ x₁ + r • (b - x₁)) ⁻¹' w,
        (continuous_const.add (continuous_id.smul
          continuous_const)).continuousAt.preimage_mem_nhds hw,
        hLw.mono (image_preimage_subset _ _)⟩
    have hfb : ‖f b - f x₁‖ ≤ (L : ℝ) * ‖b - x₁‖ :=
      norm_sub_le_of_continuousOn_segment_of_locallyLipschitzOn_Ico hcont_seg hloc_seg
    have hfx₂b : ‖f x₂ - f b‖ ≤ (L₂ : ℝ) * ‖x₂ - b‖ := hf_diff.norm_sub_le hx₂ hb_diff
    have hbx₁ : ‖b - x₁‖ = t₀ * ‖x₂ - x₁‖ := by
      simp only [b, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
    have hx₂b : ‖x₂ - b‖ = (1 - t₀) * ‖x₂ - x₁‖ := by
      rw [show x₂ - b = (1 - t₀) • (x₂ - x₁) by simp only [b, sub_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀_le)]
    have htri : ‖f x₂ - f x₁‖ ≤ ‖f x₂ - f b‖ + ‖f b - f x₁‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hstep1 : ‖f x₂ - f b‖ ≤ ((max L L₂ : ℝ≥0) : ℝ) * ((1 - t₀) * ‖x₂ - x₁‖) := by
      rw [hx₂b] at hfx₂b
      exact hfx₂b.trans (mul_le_mul_of_nonneg_right hL₂_le
        (mul_nonneg (sub_nonneg.mpr ht₀_le) (norm_nonneg _)))
    have hstep2 : ‖f b - f x₁‖ ≤ ((max L L₂ : ℝ≥0) : ℝ) * (t₀ * ‖x₂ - x₁‖) := by
      rw [hbx₁] at hfb
      exact hfb.trans (mul_le_mul_of_nonneg_right hL_le (mul_nonneg ht₀_pos.le (norm_nonneg _)))
    linarith
  rw [lipschitzOnWith_iff_norm_sub_le]; intro x₁ hx₁ x₂ hx₂
  by_cases h1U : x₁ ∈ U
  · by_cases h2U : x₂ ∈ U
    · by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, x₁ + t • (x₂ - x₁) ∈ U
      · have hγ_cont : Continuous (fun t : ℝ ↦ x₁ + t • (x₂ - x₁)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hle := norm_sub_le_of_continuousOn_segment_of_locallyLipschitzOn_Ico
          (hf_cont.comp hγ_cont.continuousOn fun t ht ↦ hUQ (hall t ht))
          (fun t ht ↦ by
            obtain ⟨w, hw, hLw⟩ := hf_U _ (hall t ⟨ht.1, ht.2.le⟩)
            exact ⟨(fun r : ℝ ↦ x₁ + r • (x₂ - x₁)) ⁻¹' w,
              hγ_cont.continuousAt.preimage_mem_nhds hw, hLw.mono (image_preimage_subset _ _)⟩)
        rw [norm_sub_rev, norm_sub_rev x₂ x₁] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
      · push Not at hall
        obtain ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, _, hb_diff⟩ :=
          exists_exit_time_segment hUQ hU_open hQ_closed h1U hall
        set b : X := x₁ + t₀ • (x₂ - x₁)
        have h1b := hmixed x₁ h1U b hb_diff
        have h2b := hmixed x₂ h2U b hb_diff
        rw [norm_sub_rev (f b) (f x₁), norm_sub_rev b x₁] at h1b
        have htri : ‖f x₁ - f x₂‖ ≤ ‖f x₁ - f b‖ + ‖f b - f x₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hx₁b : ‖x₁ - b‖ = t₀ * ‖x₁ - x₂‖ := by
          rw [norm_sub_rev x₁ b, norm_sub_rev x₁ x₂]
          simp only [b, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
        have hbx₂ : ‖b - x₂‖ = (1 - t₀) * ‖x₁ - x₂‖ := by
          have hsub : b - x₂ = (1 - t₀) • (x₁ - x₂) := by
            simp only [b, sub_smul, smul_sub, one_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀_le)]
        calc ‖f x₁ - f x₂‖
            ≤ ((max L L₂ : ℝ≥0) : ℝ) * ‖x₁ - b‖ + ((max L L₂ : ℝ≥0) : ℝ) * ‖b - x₂‖ := by
              linarith
          _ = ((max L L₂ : ℝ≥0) : ℝ) * (t₀ * ‖x₁ - x₂‖) +
              ((max L L₂ : ℝ≥0) : ℝ) * ((1 - t₀) * ‖x₁ - x₂‖) := by rw [hx₁b, hbx₂]
          _ = ((max L L₂ : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by ring
    · have h := hmixed x₁ h1U x₂ ⟨hx₂, h2U⟩; rwa [norm_sub_rev, norm_sub_rev x₂ x₁] at h
  · by_cases h2U : x₂ ∈ U
    · exact hmixed x₂ h2U x₁ ⟨hx₁, h1U⟩
    · exact (hf_diff.norm_sub_le ⟨hx₁, h1U⟩ ⟨hx₂, h2U⟩).trans
        (mul_le_mul_of_nonneg_right hL₂_le (norm_nonneg _))

end AppendixA

/-! ### Appendix B: Derivatives of Lipschitz mappings -/

section AppendixB

/-- Core density-point Fréchet derivative implication: at a Lebesgue density point `x ∈ A` of
`{z ∈ H | f z = g z}` (expressed using open balls), if `f` has Fréchet derivative `L` at `x`, then
`g` also has Fréchet derivative `L` at `x`. -/
private lemma hasFDerivAt_of_densityPoint_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Set X} (hH_open : IsOpen H) {f g : X → Y}
    (hf_loc : LocallyLipschitzOn H f)
    (hg_loc : LocallyLipschitzOn H g)
    {x : X} (hxH : x ∈ H) (hfgx : f x = g x)
    (hdens : Tendsto (fun t ↦ μ (Metric.ball x t ∩ {z ∈ H | f z = g z}) / μ (Metric.ball x t))
      (𝓝[>] 0) (𝓝 1))
    {L : X →L[ℝ] Y} (hfL : HasFDerivAt f L x) :
    HasFDerivAt g L x := by
  by_cases hsub : Subsingleton X
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro _ _; exact Filter.Eventually.of_forall fun y ↦ by
      have hy0 : y = 0 := Subsingleton.elim y 0; subst hy0; simp
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  set d : ℕ := Module.finrank ℝ X
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨K₁, s₁, hs₁, hK₁⟩ := hf_loc hxH
  obtain ⟨K₂, s₂, hs₂, hK₂⟩ := hg_loc hxH
  have hs₁' : s₁ ∈ 𝓝 x := (hH_open.nhdsWithin_eq hxH) ▸ hs₁
  have hs₂' : s₂ ∈ 𝓝 x := (hH_open.nhdsWithin_eq hxH) ▸ hs₂
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hH_open.mem_nhds hxH) hs₁') hs₂')
  set B : Set X := Metric.ball x r
  have hf_B : LipschitzOnWith K₁ f B := hK₁.mono fun z hz ↦ (hr hz).1.2
  have hg_B : LipschitzOnWith K₂ g B := hK₂.mono fun z hz ↦ (hr hz).2
  have hL_le : ‖L‖ ≤ (K₁ : ℝ) := ContinuousLinearMap.opNorm_le_bound L K₁.coe_nonneg fun v ↦
    (hfL.hasLineDerivAt v).le_of_lipschitzOn (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
      hf_B
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_lt_one : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set M : ℝ := (K₁ : ℝ) + (K₂ : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  set α : ℝ := ε / (16 * M)
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 / 16 := by
    have : (1 : ℝ) ≤ M := by linarith [K₁.coe_nonneg, K₂.coe_nonneg]
    calc α = ε / (16 * M) := rfl
      _ < 1 / (16 * 1) := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      _ = 1 / 16 := by norm_num
  set η : ℝ := α ^ d
  have hη_pos : 0 < η := pow_pos hα_pos d
  have hη_lt_half : η < 1 / 2 :=
    (pow_le_pow_left₀ hα_pos.le hα_lt.le d).trans_lt <|
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_pos).trans_lt (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfL)) hη_pos)
  have hdens_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - η) < μ (Metric.ball x t ∩ {z ∈ H | f z = g z}) / μ (Metric.ball x t) :=
    hdens.eventually (Ioi_mem_nhds (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hdens_ev)
  set δ : ℝ := min (min δ₁ δ₂) r
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) hr_pos
  refine Metric.mem_nhds_iff.mpr ⟨δ / 2, by positivity, fun y hy ↦ ?_⟩
  rw [mem_ball_zero_iff] at hy
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set t : ℝ := 2 * ‖y‖
  have ht_pos : 0 < t := by positivity
  have ht_lt_δ : t < δ := by linarith
  have ht_lt_r : t < r := ht_lt_δ.trans_le (min_le_right _ _)
  have ht_lt_δ₂ : t < δ₂ := ht_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  set ρ : ℝ := 2 * α * t
  have hρ_pos : 0 < ρ := by positivity
  have hsmall_sub : Metric.ball (x + y) ρ ⊆ Metric.ball x t := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hsplit : z - x = (z - (x + y)) + y := by abel
    have htri : ‖z - x‖ ≤ ‖z - (x + y)‖ + ‖y‖ := by rw [hsplit]; exact norm_add_le _ _
    have hρ_le : ρ < ‖y‖ := by nlinarith
    linarith
  have hμ_t_pos : μ (Metric.ball x t) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos (μ := μ) (Metric.ball x t) isOpen_ball
      (Metric.nonempty_ball.mpr ht_pos)
  have hμ_t_ne_top : μ (Metric.ball x t) ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  have hdens_t : ENNReal.ofReal (1 - η) <
      μ (Metric.ball x t ∩ {z ∈ H | f z = g z}) / μ (Metric.ball x t) := hδ₂ (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]; exact ht_lt_δ₂)
    ht_pos
  have hμ_inter_gt : ENNReal.ofReal (1 - η) * μ (Metric.ball x t) <
      μ (Metric.ball x t ∩ {z ∈ H | f z = g z}) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hμ_t_pos) (Or.inl hμ_t_ne_top)).mp hdens_t
  have hμ_small : μ (Metric.ball (x + y) ρ) =
      ENNReal.ofReal ((2 * α) ^ d) * μ (Metric.ball x t) := by
    rw [μ.addHaar_ball_of_pos (x + y) hρ_pos, μ.addHaar_ball_of_pos x ht_pos,
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) d)]
    congr 2; rw [← mul_pow]
  have hpow_ge : 2 * η ≤ (2 * α) ^ d := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hd_pos) hη_pos.le
  have hnonempty : (Metric.ball (x + y) ρ ∩ {z ∈ H | f z = g z}).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (Metric.ball (x + y) ρ) (Metric.ball x t ∩ {z ∈ H | f z = g z}) :=
      Set.disjoint_iff.mpr fun z ⟨hz1, hz2⟩ ↦ Set.notMem_empty z (hempty ▸ ⟨hz1, hz2.2⟩)
    have hsum_le : μ (Metric.ball (x + y) ρ) + μ (Metric.ball x t ∩ {z ∈ H | f z = g z}) ≤
        μ (Metric.ball x t) := by
      rw [add_comm, ← measure_union hdisj.symm isOpen_ball.measurableSet]
      exact measure_mono (union_subset inter_subset_left hsmall_sub)
    have h1 : ENNReal.ofReal (2 * η) * μ (Metric.ball x t) ≤ μ (Metric.ball (x + y) ρ) := by
      rw [hμ_small]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_ge) (bot_le)
    have h2 := ENNReal.add_lt_add_of_le_of_lt
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_t_ne_top) h1 hμ_inter_gt
    have h3 : μ (Metric.ball x t) ≤
        ENNReal.ofReal (2 * η) * μ (Metric.ball x t) +
        ENNReal.ofReal (1 - η) * μ (Metric.ball x t) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by linarith)]
      have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * η + (1 - η)) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      simpa using mul_le_mul_of_nonneg_right h1le (bot_le)
    exact (h3.trans_lt h2).not_ge hsum_le
  obtain ⟨z, hz_small, _, hfgz⟩ := hnonempty
  set y' : X := z - x
  have hz_eq : x + y' = z := by simp only [y', add_sub_cancel]
  have hy'_sub_y : ‖y' - y‖ ≤ 4 * α * ‖y‖ := by
    have h1 : y' - y = z - (x + y) := by simp only [y']; abel
    have h2 : ‖z - (x + y)‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz_small
    have hρ_eq : ρ = 4 * α * ‖y‖ := by simp only [ρ, t]; ring
    rw [h1]; linarith
  have hy'_norm : ‖y'‖ ≤ (1 + 4 * α) * ‖y‖ := by
    have h1 : y' = y + (y' - y) := by abel
    calc ‖y'‖ = ‖y + (y' - y)‖ := by rw [← h1]
      _ ≤ ‖y‖ + ‖y' - y‖ := norm_add_le _ _
      _ ≤ ‖y‖ + 4 * α * ‖y‖ := by linarith
      _ = (1 + 4 * α) * ‖y‖ := by ring
  have hy'_lt_δ₁ : ‖y'‖ < δ₁ := by
    have h1 : (1 + 4 * α) * ‖y‖ < 2 * ‖y‖ := by nlinarith
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    exact (hy'_norm.trans_lt h1).trans (ht_lt_δ.trans_le h2)
  have hxy_B : x + y ∈ B := by
    change x + y ∈ Metric.ball x r
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hz_B : z ∈ B := Metric.ball_subset_ball ht_lt_r.le (hsmall_sub hz_small)
  have hDf_y' : ‖f (x + y') - f x - L y'‖ ≤ η * ‖y'‖ := hδ₁ (mem_ball_zero_iff.mpr hy'_lt_δ₁)
  have hg_step : ‖g (x + y) - g z‖ ≤ (K₂ : ℝ) * (4 * α * ‖y‖) := by
    have h1 := hg_B.norm_sub_le hxy_B hz_B
    have h2 : (x + y) - z = -(y' - y) := by simp only [y']; abel
    rw [h2, norm_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hy'_sub_y K₂.coe_nonneg)
  have hL_step : ‖L (y' - y)‖ ≤ (K₁ : ℝ) * (4 * α * ‖y‖) := (L.le_opNorm _).trans (by gcongr)
  have hsplit : g (x + y) - g x - L y =
      (g (x + y) - g z) + (f (x + y') - f x - L y') + L (y' - y) := by
    have hLz : L y' - L y = L (y' - y) := (map_sub L y' y).symm
    rw [hz_eq, hfgz, hfgx, ← hLz]; abel
  have htri : ‖g (x + y) - g x - L y‖ ≤
      ‖g (x + y) - g z‖ + ‖f (x + y') - f x - L y'‖ + ‖L (y' - y)‖ := by
    rw [hsplit]; exact norm_add₃_le
  have hη_le_α : η ≤ α :=
    (pow_le_pow_of_le_one hα_pos.le (hα_lt.le.trans (by norm_num)) hd_pos).trans_eq (pow_one α)
  have hterm1 : (K₂ : ℝ) * (4 * α * ‖y‖) ≤ (ε / 4) * ‖y‖ := by
    have hK₂ : (K₂ : ℝ) * (4 * α) ≤ ε / 4 := by
      have hdiv : (K₂ : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith [K₁.coe_nonneg])
      have : (K₂ : ℝ) * (4 * (ε / (16 * M))) = ((K₂ : ℝ) / M) * (ε / 4) := by field_simp; ring
      rw [show α = ε / (16 * M) from rfl, this]; nlinarith
    nlinarith
  have hterm2 : η * ‖y'‖ ≤ (ε / 2) * ‖y‖ := by
    have hα_bound : α ≤ ε / 16 := div_le_div_of_nonneg_left hε_pos.le (by positivity)
      (by linarith [K₁.coe_nonneg, K₂.coe_nonneg])
    have hη_bound : η * 2 ≤ ε / 2 := by linarith
    calc η * ‖y'‖ ≤ η * ((1 + 4 * α) * ‖y‖) := by gcongr
      _ ≤ η * (2 * ‖y‖) := by gcongr; linarith
      _ = (η * 2) * ‖y‖ := by ring
      _ ≤ (ε / 2) * ‖y‖ := by gcongr
  have hterm3 : (K₁ : ℝ) * (4 * α * ‖y‖) ≤ (ε / 4) * ‖y‖ := by
    have hK₁ : (K₁ : ℝ) * (4 * α) ≤ ε / 4 := by
      have hdiv : (K₁ : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith [K₂.coe_nonneg])
      have : (K₁ : ℝ) * (4 * (ε / (16 * M))) = ((K₁ : ℝ) / M) * (ε / 4) := by field_simp; ring
      rw [show α = ε / (16 * M) from rfl, this]; nlinarith
    nlinarith
  calc ‖g (x + y) - g x - L y‖
      ≤ (K₂ : ℝ) * (4 * α * ‖y‖) + η * ‖y'‖ + (K₁ : ℝ) * (4 * α * ‖y‖) := by linarith
    _ ≤ (ε / 4) * ‖y‖ + (ε / 2) * ‖y‖ + (ε / 4) * ‖y‖ := by linarith
    _ = ε * ‖y‖ := by ring
    _ ≤ ε₀ * ‖y‖ := by gcongr

/-- At every Lebesgue density point `x` of `A = {z ∈ H | f z = g z}` (with respect to open balls),
two locally Lipschitz maps `f, g` on an open subset `H` of a finite-dimensional real normed space
have the same Fréchet derivatives: `HasFDerivAt f L x ↔ HasFDerivAt g L x`. -/
theorem hasFDerivAt_iff_of_densityPoint_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Set X} (hH_open : IsOpen H) {f g : X → Y}
    (hf_loc : LocallyLipschitzOn H f)
    (hg_loc : LocallyLipschitzOn H g)
    {x : X} (hx : x ∈ {z ∈ H | f z = g z})
    (hdens : Tendsto (fun t ↦ μ (Metric.ball x t ∩ {z ∈ H | f z = g z}) / μ (Metric.ball x t))
      (𝓝[>] 0) (𝓝 1))
    (L : X →L[ℝ] Y) :
    HasFDerivAt f L x ↔ HasFDerivAt g L x := by
  constructor
  · exact hasFDerivAt_of_densityPoint_eq (μ := μ) hH_open hf_loc hg_loc hx.1 hx.2 hdens
  · intro hgL
    have hA_eq : {z ∈ H | g z = f z} = {z ∈ H | f z = g z} := by ext z; simp [eq_comm]
    refine hasFDerivAt_of_densityPoint_eq (μ := μ) hH_open hg_loc hf_loc hx.1 hx.2.symm ?_ hgL
    rwa [hA_eq]

/-- Closed-ball density point formulation of `hasFDerivAt_iff_of_densityPoint_eq`: since spheres
have Haar measure zero in nontrivial finite-dimensional real normed spaces, the closed-ball
density ratio agrees with the open-ball density ratio. -/
theorem hasFDerivAt_iff_of_densityPoint_closedBall_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Set X} (hH_open : IsOpen H) {f g : X → Y}
    (hf_loc : LocallyLipschitzOn H f)
    (hg_loc : LocallyLipschitzOn H g)
    {x : X} (hx : x ∈ {z ∈ H | f z = g z})
    (hdens : Tendsto
      (fun t ↦ μ (Metric.closedBall x t ∩ {z ∈ H | f z = g z}) / μ (Metric.closedBall x t))
      (𝓝[>] 0) (𝓝 1))
    (L : X →L[ℝ] Y) :
    HasFDerivAt f L x ↔ HasFDerivAt g L x := by
  by_cases hsub : Subsingleton X
  · constructor <;> intro _ <;>
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro _ _; exact Filter.Eventually.of_forall fun y ↦ by
        have hy0 : y = 0 := Subsingleton.elim y 0; subst hy0; simp
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  refine hasFDerivAt_iff_of_densityPoint_eq (μ := μ) hH_open hf_loc hg_loc hx ?_ L
  refine hdens.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ht : 0 < t)
  have hsphere : μ (Metric.sphere x t) = 0 := μ.addHaar_sphere x t
  have hden : μ (Metric.closedBall x t) = μ (Metric.ball x t) :=
    μ.addHaar_closedBall_eq_addHaar_ball x t
  have hnum : μ (Metric.closedBall x t ∩ {z ∈ H | f z = g z}) =
      μ (Metric.ball x t ∩ {z ∈ H | f z = g z}) := by
    have hdiff_sub : (Metric.closedBall x t ∩ {z ∈ H | f z = g z}) \
        (Metric.ball x t ∩ {z ∈ H | f z = g z}) ⊆ Metric.sphere x t := by
      rintro z ⟨⟨hz_cl, hzA⟩, hz_not⟩; rw [Metric.mem_sphere]
      exact le_antisymm (Metric.mem_closedBall.mp hz_cl)
        (not_lt.mp fun hb ↦ hz_not ⟨hb, hzA⟩)
    exact (measure_eq_measure_of_null_sdiff
      (inter_subset_inter_left _ Metric.ball_subset_closedBall)
      (measure_mono_null hdiff_sub hsphere)).symm
  rw [hnum, hden]

/-- If `X` and `Y` are finite-dimensional real normed spaces and `f, g : X → Y` are locally
Lipschitz on an open set `H ⊆ X`, then at almost every point `x` of `A = {z ∈ H | f z = g z}`,
both `f` and `g` are Fréchet differentiable at `x` with `fderiv ℝ f x = fderiv ℝ g x`. -/
theorem ae_differentiableAt_and_fderiv_eq_of_locallyLipschitzOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {H : Set X} (hH_open : IsOpen H) {f g : X → Y}
    (hf_loc : LocallyLipschitzOn H f)
    (hg_loc : LocallyLipschitzOn H g) :
    ∀ᵐ x ∂(μ.restrict {z ∈ H | f z = g z}),
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧ fderiv ℝ f x = fderiv ℝ g x := by
  set A : Set X := {z ∈ H | f z = g z}
  have hf_ae_H : ∀ᵐ x ∂(μ.restrict H), DifferentiableAt ℝ f x := by
    have hcov : ∀ z : H, ∃ r > 0, Metric.ball (z : X) r ⊆ H ∧
        ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball (z : X) r) := by
      rintro ⟨z, hz⟩; obtain ⟨K, s, hs, hK⟩ := hf_loc hz
      have hs' : s ∈ 𝓝 z := (hH_open.nhdsWithin_eq hz) ▸ hs
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hH_open.mem_nhds hz) hs')
      exact ⟨r, hr_pos, fun w hw ↦ (hr hw).1, K, hK.mono fun w hw ↦ (hr hw).2⟩
    choose r hr_pos _ K hK using hcov
    obtain ⟨t, ht_count, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z : H ↦ Metric.ball (z : X) (r z)) (fun _ ↦ isOpen_ball)
    have hH_sub : H ⊆ ⋃ z ∈ t, Metric.ball (z : X) (r z) := fun x hx ↦ by
      rw [ht_eq]; exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
    have hball_ae : ∀ z ∈ t, ∀ᵐ x ∂μ, x ∈ Metric.ball (z : X) (r z) → DifferentiableAt ℝ f x :=
      fun z _ ↦ by
        filter_upwards [(hK z).ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hmem
        exact (hx hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
    rw [ae_restrict_iff' hH_open.measurableSet]
    filter_upwards [(ae_ball_iff ht_count).mpr hball_ae] with x hx hxH
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (hH_sub hxH); exact hx z hzt hxz
  have hf_ae_A : ∀ᵐ x ∂(μ.restrict A), DifferentiableAt ℝ f x :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hz ↦ hz.1) hf_ae_H
  have hdens_ae : ∀ᵐ x ∂(μ.restrict A),
      Tendsto (fun t ↦ μ (Metric.closedBall x t ∩ A) / μ (Metric.closedBall x t))
        (𝓝[>] 0) (𝓝 1) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ A 1] with x hx
    simpa [inter_comm] using hx (fun _ : ℝ ↦ x) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [Metric.mem_closedBall, ht.le])
  have hA_meas : MeasurableSet A := by
    have hfg_cont : ContinuousOn (fun z ↦ (f z, g z)) H :=
      hf_loc.continuousOn.prodMk hg_loc.continuousOn
    have hclosed_rel : IsClosed ((Subtype.val : H → X) ⁻¹' A) := by
      have heq : (Subtype.val : H → X) ⁻¹' A =
          (fun z : H ↦ (f z, g z)) ⁻¹' {p : Y × Y | p.1 = p.2} := by ext ⟨z, hz⟩; simp [A]
      rw [heq]; exact isClosed_diagonal.preimage hfg_cont.domRestrict
    obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hclosed_rel
    have hAF : A = H ∩ F := by
      ext z; constructor
      · intro hz
        have hmem : (⟨z, hz.1⟩ : H) ∈ (Subtype.val : H → X) ⁻¹' F := hF_eq ▸ hz
        exact ⟨hz.1, hmem⟩
      · rintro ⟨hzH, hzF⟩
        exact show (⟨z, hzH⟩ : H) ∈ (Subtype.val : H → X) ⁻¹' A from hF_eq ▸ hzF
    rw [hAF]; exact hH_open.measurableSet.inter hF_closed.measurableSet
  filter_upwards [ae_restrict_mem hA_meas, hf_ae_A, hdens_ae] with x hxA hfd hdens
  have hgL : HasFDerivAt g (fderiv ℝ f x) x :=
    (hasFDerivAt_iff_of_densityPoint_closedBall_eq (μ := μ) hH_open hf_loc hg_loc hxA hdens
      (fderiv ℝ f x)).mp hfd.hasFDerivAt
  exact ⟨hfd, hgL.differentiableAt, hgL.fderiv.symm⟩

/-- For a Lipschitz map `f` on an open set `H`, a point `z ∈ H`, and a bounded linear operator
`L : X →L[ℝ] Y`, the set of unit vectors `u ∈ sphere 0 1` along which `f` has line derivative
`L u` at `z` is closed. -/
theorem isClosed_unitSphere_hasLineDerivAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Set X} (hH_open : IsOpen H) (L : X →L[ℝ] Y) {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzOnWith K f H) {z : X} (hz : z ∈ H) :
    IsClosed {u ∈ Metric.sphere (0 : X) 1 | HasLineDerivAt ℝ f (L u) z u} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq u hseq htend
  have hu_sphere : u ∈ Metric.sphere (0 : X) 1 :=
    Metric.isClosed_sphere.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ (hseq n).1)
  refine ⟨hu_sphere, ?_⟩
  rw [hasLineDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hH_open z hz
  set M : ℝ := (K : ℝ) + ‖L‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / (3 * M)) (by positivity)
  have huN_dist : ‖seq N - u‖ < ε / (3 * M) := by simpa [dist_eq_norm] using hN N le_rfl
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp
      (hasLineDerivAt_iff_isLittleO_nhds_zero.mp (hseq N).2)) (show 0 < ε / 3 by positivity))
  set δ : ℝ := min δ₁ (r / 2)
  refine Metric.mem_nhds_iff.mpr ⟨δ, lt_min hδ₁_pos (by positivity), fun t ht ↦ ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_sphere
  have huN_norm : ‖seq N‖ = 1 := by simpa [Metric.mem_sphere] using (hseq N).1
  have hzu : z + t • u ∈ H := hr <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
      Real.norm_eq_abs]; exact ht.trans_le ((min_le_right _ _).trans (by linarith))
  have hzuN : z + t • seq N ∈ H := hr <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, huN_norm, mul_one,
      Real.norm_eq_abs]; exact ht.trans_le ((min_le_right _ _).trans (by linarith))
  have hsplit : f (z + t • u) - f z - t • L u =
      (f (z + t • u) - f (z + t • seq N)) +
      (f (z + t • seq N) - f z - t • L (seq N)) + t • L (seq N - u) := by
    rw [map_sub, smul_sub]; abel
  have h1 : ‖f (z + t • u) - f (z + t • seq N)‖ ≤ (K : ℝ) * (|t| * ‖seq N - u‖) := by
    have hlip := hf.norm_sub_le hzu hzuN
    have hdiff : (z + t • u) - (z + t • seq N) = -(t • (seq N - u)) := by rw [smul_sub]; abel
    rwa [hdiff, norm_neg, norm_smul, Real.norm_eq_abs] at hlip
  have h2 : ‖f (z + t • seq N) - f z - t • L (seq N)‖ ≤ (ε / 3) * |t| := by
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact ht.trans_le (min_le_left _ _)
    simpa [Real.norm_eq_abs] using hδ₁ ht_ball
  have h3 : ‖t • L (seq N - u)‖ ≤ ‖L‖ * (|t| * ‖seq N - u‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖L (seq N - u)‖ ≤ |t| * (‖L‖ * ‖seq N - u‖) := by gcongr; exact L.le_opNorm _
      _ = ‖L‖ * (|t| * ‖seq N - u‖) := by ring
  have h13 : ((K : ℝ) + ‖L‖) * (|t| * ‖seq N - u‖) ≤ (ε / 3) * |t| := by
    have hKL_le : (K : ℝ) + ‖L‖ ≤ M := by linarith
    calc ((K : ℝ) + ‖L‖) * (|t| * ‖seq N - u‖) ≤ M * (|t| * (ε / (3 * M))) := by gcongr
      _ = (ε / 3) * |t| := by field_simp
  have htri : ‖f (z + t • u) - f z - t • L u‖ ≤
      ‖f (z + t • u) - f (z + t • seq N)‖ +
      ‖f (z + t • seq N) - f z - t • L (seq N)‖ + ‖t • L (seq N - u)‖ := by
    rw [hsplit]; exact norm_add₃_le
  have h4 : ‖f (z + t • u) - f z - t • L u‖ ≤ ε * |t| := by
    calc ‖f (z + t • u) - f z - t • L u‖
        ≤ (K : ℝ) * (|t| * ‖seq N - u‖) + (ε / 3) * |t| + ‖L‖ * (|t| * ‖seq N - u‖) := by
          linarith
      _ = ((K : ℝ) + ‖L‖) * (|t| * ‖seq N - u‖) + (ε / 3) * |t| := by ring
      _ ≤ (ε / 3) * |t| + (ε / 3) * |t| := by gcongr
      _ ≤ ε * |t| := by nlinarith [abs_nonneg t]
  change ‖f (z + t • u) - f z - t • L u‖ ≤ ε * ‖t‖; rwa [Real.norm_eq_abs]

/-- If `f : X → Y` is Lipschitz on an open subset `H` of a finite-dimensional real normed space
and `Φ : X → (X →L[ℝ] Y)` is continuous on `H` with `HasFDerivAt f (Φ x) x` for almost every
`x ∈ H`, then `f` is `C¹` on `H` and `HasFDerivAt f (Φ x) x` holds for every `x ∈ H`. -/
theorem contDiffOn_one_and_hasFDerivAt_of_ae_hasFDerivAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Set X} (hH_open : IsOpen H) {Φ : X → (X →L[ℝ] Y)}
    (hΦ_cont : ContinuousOn Φ H) {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzOnWith K f H)
    (hae : ∀ᵐ x ∂(μ.restrict H), HasFDerivAt f (Φ x) x) :
    ContDiffOn ℝ 1 f H ∧ ∀ x ∈ H, HasFDerivAt f (Φ x) x := by
  have hderiv : ∀ x₀ ∈ H, HasFDerivAt f (Φ x₀) x₀ := by
    intro x₀ hx₀
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hH_open x₀ hx₀
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp
      (hΦ_cont.continuousAt (hH_open.mem_nhds hx₀)) ε hε
    set r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    set B : Set X := Metric.ball x₀ r
    have hB_H : B ⊆ H := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁
    let g : X → Y := fun x ↦ f x - Φ x₀ x
    have hg_loc : LocallyLipschitzOn B g := fun _ _ ↦
      ⟨K + ‖Φ x₀‖₊, B, self_mem_nhdsWithin,
        lipschitzOnWith_iff_norm_sub_le.mpr fun a ha b hb ↦ by
          have hsplit : g a - g b = (f a - f b) - Φ x₀ (a - b) := by simp only [g, map_sub]; abel
          calc ‖g a - g b‖ ≤ ‖f a - f b‖ + ‖Φ x₀ (a - b)‖ := by rw [hsplit]; exact norm_sub_le _ _
            _ ≤ (K : ℝ) * ‖a - b‖ + ‖Φ x₀‖ * ‖a - b‖ := by
                gcongr; exacts [(hf.mono hB_H).norm_sub_le ha hb, (Φ x₀).le_opNorm _]
            _ = ((K + ‖Φ x₀‖₊ : ℝ≥0) : ℝ) * ‖a - b‖ := by simp [add_mul]⟩
    set ε' : ℝ≥0 := ⟨ε, hε.le⟩
    have hg_ae : ∀ᵐ x ∂(μ.restrict B), DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ (ε' : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_H hae,
        ae_restrict_mem measurableSet_ball] with x hx_d hxB
      have hgx : HasFDerivAt g (Φ x - Φ x₀) x := hx_d.sub (Φ x₀).hasFDerivAt
      refine ⟨hgx.differentiableAt, ?_⟩
      rw [hgx.fderiv]
      have hdist : dist (Φ x) (Φ x₀) < ε :=
        hr₂ ((Metric.mem_ball.mp hxB).trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hdist; exact hdist.le
    have hg_lip : LipschitzOnWith ε' g B :=
      lipschitzOnWith_of_locallyLipschitzOn_of_ae_norm_fderiv_le (μ := μ) isOpen_ball
        (convex_ball x₀ r) hg_loc hg_ae
    refine Metric.mem_nhds_iff.mpr ⟨r, hr_pos, fun v hv ↦ ?_⟩
    rw [mem_ball_zero_iff] at hv
    have hx₀v_B : x₀ + v ∈ B := by
      change x₀ + v ∈ Metric.ball x₀ r
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv
    have hle := hg_lip.norm_sub_le hx₀v_B (Metric.mem_ball_self hr_pos)
    have hrew : g (x₀ + v) - g x₀ = f (x₀ + v) - f x₀ - Φ x₀ v := by simp only [g, map_add]; abel
    have hε'_coe : (ε' : ℝ) = ε := rfl
    change ‖f (x₀ + v) - f x₀ - Φ x₀ v‖ ≤ ε * ‖v‖
    simpa only [hrew, add_sub_cancel_left, hε'_coe] using hle
  refine ⟨?_, hderiv⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_fderivWithin hH_open.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt,
    fun h0 ↦ absurd h0 (by simp), ?_⟩
  rw [contDiffOn_zero]
  exact hΦ_cont.congr fun x hx ↦
    (hderiv x hx).hasFDerivWithinAt.fderivWithin (hH_open.uniqueDiffOn x hx)

end AppendixB

/-! ### Appendix C.3–C.5: Uniform `C¹` estimates and partitions of unity -/

section AppendixC

/-- Uniform first-order Taylor remainder bound on a compact subset `E` of an open set `U` for a
`C¹` map `g : X → Y`: for every `θ > 0`, there exists `δ ∈ (0, θ)` such that for all `x ∈ E`
and `‖y‖ ≤ δ`, `x + y ∈ U` and `‖g (x + y) - g x - fderiv ℝ g x y‖ ≤ θ * ‖y‖`. -/
theorem exists_uniform_fderiv_remainder_le_on_compact {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E U : Set X} (hEU : E ⊆ U) (hE_comp : IsCompact E) (hU_open : IsOpen U)
    {g : X → Y} (hg : ContDiffOn ℝ 1 g U) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ ∈ Ioo (0 : ℝ) θ, ∀ x ∈ E, ∀ y : X, ‖y‖ ≤ δ →
      x + y ∈ U ∧ ‖g (x + y) - g x - fderiv ℝ g x y‖ ≤ θ * ‖y‖ := by
  have hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z := fun z hz ↦
    (hg.differentiableOn one_ne_zero z hz).differentiableAt (hU_open.mem_nhds hz)
  have hfderiv_cont : ContinuousOn (fderiv ℝ g) U :=
    (hg.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl).congr fun z hz ↦
      ((hg_diff z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hU_open.uniqueDiffOn z hz)).symm
  have hloc : ∀ x ∈ E, ∃ r > 0, Metric.ball x (2 * r) ⊆ U ∧
      ∀ z ∈ Metric.ball x (2 * r), ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ θ / 2 := by
    intro x hx
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU_open x (hEU hx)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp
      (hfderiv_cont.continuousAt (hU_open.mem_nhds (hEU hx))) (θ / 2) (by positivity)
    set r : ℝ := min r₁ r₂ / 2
    refine ⟨r, by positivity, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Metric.mem_ball] at hz
      have hz_min : dist z x < min r₁ r₂ := by rw [show min r₁ r₂ = 2 * r by ring]; exact hz
      exact hr₁ (Metric.mem_ball.mpr (hz_min.trans_le (min_le_left _ _)))
    · rw [Metric.mem_ball] at hz
      have hz_min : dist z x < min r₁ r₂ := by rw [show min r₁ r₂ = 2 * r by ring]; exact hz
      have hdist := hr₂ (hz_min.trans_le (min_le_right _ _))
      simpa [dist_eq_norm] using hdist.le
  choose r hr_pos hr_sub hr_osc using fun x : E ↦ hloc x.1 x.2
  have hcov : E ⊆ ⋃ x : E, Metric.ball x.1 (r x) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hE_comp.elim_finite_subcover (fun x : E ↦ Metric.ball x.1 (r x))
    (fun _ ↦ isOpen_ball) hcov
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · exact ⟨θ / 2, ⟨by positivity, by linarith⟩, fun x hx ↦ False.elim (by simpa using ht hx)⟩
  set rmin : ℝ := t.inf' ht_ne (fun i ↦ r i)
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ hr_pos i
  set δ : ℝ := min (θ / 2) (rmin / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, ⟨hδ_pos, (min_le_left _ _).trans_lt (by linarith)⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨i, hi_t, hxi⟩ := mem_iUnion₂.mp (ht hx)
  have hδ_lt_ri : δ < r i :=
    (min_le_right _ _).trans_lt (by linarith [Finset.inf'_le (f := fun j ↦ r j) hi_t])
  have hx_2r : x ∈ Metric.ball i.1 (2 * r i) :=
    Metric.ball_subset_ball (by linarith [hr_pos i]) hxi
  have hxy_2r : x + y ∈ Metric.ball i.1 (2 * r i) := by
    rw [Metric.mem_ball, dist_eq_norm] at hxi ⊢
    have hsplit : x + y - i.1 = (x - i.1) + y := by abel
    calc ‖x + y - i.1‖ ≤ ‖x - i.1‖ + ‖y‖ := by rw [hsplit]; exact norm_add_le _ _
      _ < r i + r i := by linarith
      _ = 2 * r i := by ring
  refine ⟨hr_sub i hxy_2r, ?_⟩
  let h : X → Y := fun z ↦ g z - fderiv ℝ g x z
  have hh_deriv : ∀ z ∈ Metric.ball i.1 (2 * r i),
      HasFDerivWithinAt h (fderiv ℝ g z - fderiv ℝ g x) (Metric.ball i.1 (2 * r i)) z :=
    fun z hz ↦ ((hg_diff z (hr_sub i hz)).hasFDerivAt.sub
      (fderiv ℝ g x).hasFDerivAt).hasFDerivWithinAt
  have hh_bound : ∀ z ∈ Metric.ball i.1 (2 * r i), ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ θ :=
    fun z hz ↦ by
      have hsplit : fderiv ℝ g z - fderiv ℝ g x =
          (fderiv ℝ g z - fderiv ℝ g i.1) - (fderiv ℝ g x - fderiv ℝ g i.1) := by abel
      calc ‖fderiv ℝ g z - fderiv ℝ g x‖
          ≤ ‖fderiv ℝ g z - fderiv ℝ g i.1‖ + ‖fderiv ℝ g x - fderiv ℝ g i.1‖ := by
            rw [hsplit]; exact norm_sub_le _ _
        _ ≤ θ / 2 + θ / 2 := add_le_add (hr_osc i z hz) (hr_osc i x hx_2r)
        _ = θ := add_halves θ
  have hmv := (convex_ball i.1 (2 * r i)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hh_deriv hh_bound hx_2r hxy_2r
  have hrew : h (x + y) - h x = g (x + y) - g x - fderiv ℝ g x y := by simp only [h, map_add]; abel
  simpa [hrew, add_sub_cancel_left] using hmv

/-- In a finite-dimensional real normed space, any compact subset `E` of an open set `U` can be
separated by an open set `U₀` with `E ⊆ U₀`, `closure U₀ ⊆ U`, and Haar-null topological boundary
`μ (frontier U₀) = 0`. -/
theorem exists_isOpen_closure_subset_measure_frontier_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {E U : Set X} (hEU : E ⊆ U) (hE_comp : IsCompact E) (hU_open : IsOpen U) :
    ∃ U₀ : Set X, IsOpen U₀ ∧ E ⊆ U₀ ∧ closure U₀ ⊆ U ∧ μ (frontier U₀) = 0 := by
  have hloc : ∀ x ∈ E, ∃ r > 0, Metric.closedBall x r ⊆ U := fun x hx ↦ by
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp hU_open x (hEU hx)
    exact ⟨R / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hR⟩
  choose r hr_pos hr_sub using fun x : E ↦ hloc x.1 x.2
  obtain ⟨t, ht⟩ := hE_comp.elim_finite_subcover (fun x : E ↦ Metric.ball x.1 (r x))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  refine ⟨⋃ i ∈ t, Metric.ball i.1 (r i), isOpen_biUnion fun _ _ ↦ isOpen_ball, ht, ?_, ?_⟩
  · rw [t.closure_biUnion]
    exact iUnion₂_subset fun i _ ↦ Metric.closure_ball_subset_closedBall.trans (hr_sub i)
  · refine measure_mono_null (t.frontier_biUnion_subset fun i ↦ Metric.ball i.1 (r i)) ?_
    exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i _ ↦
      measure_mono_null Metric.frontier_ball_subset_sphere
        (μ.addHaar_sphere_of_ne_zero i.1 (hr_pos i).ne')

/-- Given a compact subset `E` of an open set `V` in a metric space, a sequence of open sets `G k`
containing `E`, and a family `φ : ℕ → X → ℝ` whose supports are locally finite on `V`, there exist
`K : ℕ` and an open set `U` such that `E ⊆ U`, `closure U ⊆ V`, `closure U ⊆ G k` for all `k ≤ K`,
and `Disjoint (tsupport (φ k)) U` for all `k > K`. -/
theorem exists_isOpen_closure_subset_inter_disjoint_tsupport {X : Type*} [MetricSpace X]
    {E V : Set X} (hEV : E ⊆ V) (hE_comp : IsCompact E) (hV_open : IsOpen V)
    {G : ℕ → Set X} (hG : ∀ k, IsOpen (G k) ∧ E ⊆ G k)
    {φ : ℕ → X → ℝ}
    (hφ_lf : ∀ x ∈ V, ∃ W ∈ 𝓝 x, {k | (tsupport (φ k) ∩ W).Nonempty}.Finite) :
    ∃ (K : ℕ) (U : Set X), IsOpen U ∧ E ⊆ U ∧ closure U ⊆ V ∧
      (∀ k ≤ K, closure U ⊆ G k) ∧ ∀ k > K, Disjoint (tsupport (φ k)) U := by
  have hloc : ∀ x ∈ E, ∃ r > 0, Metric.closedBall x r ⊆ V ∧
      {k | (tsupport (φ k) ∩ Metric.ball x r).Nonempty}.Finite := fun x hx ↦ by
    obtain ⟨W, hW, hW_fin⟩ := hφ_lf x (hEV hx)
    obtain ⟨R, hR_pos, hR⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds (hEV hx)) hW)
    refine ⟨R / 2, by positivity,
      (Metric.closedBall_subset_ball (by linarith)).trans (fun z hz ↦ (hR hz).1),
      hW_fin.subset fun k ⟨z, hz_supp, hz_ball⟩ ↦
        ⟨z, hz_supp, (hR (Metric.ball_subset_ball (by linarith) hz_ball)).2⟩⟩
  choose r hr_pos hr_sub hr_fin using fun x : E ↦ hloc x.1 x.2
  obtain ⟨t, ht⟩ := hE_comp.elim_finite_subcover (fun x : E ↦ Metric.ball x.1 (r x))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  let M : Set ℕ := ⋃ i ∈ t, {k | (tsupport (φ k) ∩ Metric.ball i.1 (r i)).Nonempty}
  have hM_fin : M.Finite := t.finite_toSet.biUnion fun i _ ↦ hr_fin i
  set K : ℕ := hM_fin.toFinset.sup id
  set V' : Set X := (⋃ i ∈ t, Metric.ball i.1 (r i)) ∩ ⋂ k ∈ Finset.Iic K, G k
  have hV'_open : IsOpen V' :=
    (isOpen_biUnion fun _ _ ↦ isOpen_ball).inter (isOpen_biInter_finset fun k _ ↦ (hG k).1)
  obtain ⟨U, hU_open, hEU, hclU_V'⟩ := hE_comp.exists_isOpen_closure_subset
    (hV'_open.mem_nhdsSet.mpr fun x hx ↦ ⟨ht hx, mem_iInter₂.mpr fun k _ ↦ (hG k).2 hx⟩)
  refine ⟨K, U, hU_open, hEU,
    hclU_V'.trans (inter_subset_left.trans
      (iUnion₂_subset fun i _ ↦ Metric.ball_subset_closedBall.trans (hr_sub i))),
    fun k hk ↦ hclU_V'.trans (inter_subset_right.trans
      (biInter_subset_of_mem (Finset.mem_Iic.mpr hk))),
    fun k hk ↦ Set.disjoint_iff.mpr fun x ⟨hx_supp, hxU⟩ ↦ ?_⟩
  obtain ⟨i, hi_t, hxi⟩ := mem_iUnion₂.mp (hclU_V' (subset_closure hxU)).1
  exact hk.not_ge (Finset.le_sup (f := id)
    (hM_fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨i, hi_t, ⟨x, hx_supp, hxi⟩⟩)))

/-- Finite-dimensional normed-space refinement of
`exists_isOpen_closure_subset_inter_disjoint_tsupport`, additionally guaranteeing
`μ (frontier U) = 0`. -/
theorem exists_isOpen_closure_subset_inter_disjoint_tsupport_measure_frontier_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {E V : Set X} (hEV : E ⊆ V) (hE_comp : IsCompact E) (hV_open : IsOpen V)
    {G : ℕ → Set X} (hG : ∀ k, IsOpen (G k) ∧ E ⊆ G k)
    {φ : ℕ → X → ℝ}
    (hφ_lf : ∀ x ∈ V, ∃ W ∈ 𝓝 x, {k | (tsupport (φ k) ∩ W).Nonempty}.Finite) :
    ∃ (K : ℕ) (U : Set X), IsOpen U ∧ E ⊆ U ∧ closure U ⊆ V ∧
      (∀ k ≤ K, closure U ⊆ G k) ∧ (∀ k > K, Disjoint (tsupport (φ k)) U) ∧
      μ (frontier U) = 0 := by
  obtain ⟨K, U₁, hU₁_open, hEU₁, hclU₁_V, hclU₁_G, hdisj₁⟩ :=
    exists_isOpen_closure_subset_inter_disjoint_tsupport hEV hE_comp hV_open hG hφ_lf
  obtain ⟨U, hU_open, hEU, hclU_U₁, hfront⟩ :=
    exists_isOpen_closure_subset_measure_frontier_eq_zero (μ := μ) hEU₁ hE_comp hU₁_open
  exact ⟨K, U, hU_open, hEU, hclU_U₁.trans (subset_closure.trans hclU₁_V),
    fun k hk ↦ hclU_U₁.trans (subset_closure.trans (hclU₁_G k hk)),
    fun k hk ↦ (hdisj₁ k hk).mono_right (subset_closure.trans hclU_U₁), hfront⟩

/-- Every open subset `U` of a finite-dimensional real normed space admits a countable `C^∞`
globally Lipschitz locally finite partition of unity with compact supports contained in `U` and
subordinate to any given open cover of `U`. -/
theorem exists_countable_smooth_lipschitz_partitionOfUnity {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} (hU_open : IsOpen U) {W : ι → Set X}
    (hW_open : ∀ i, IsOpen (W i)) (hUW : U ⊆ ⋃ i, W i) :
    ∃ (φ : ℕ → X → ℝ) (Lφ : ℕ → ℝ≥0),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧
      (∀ k, LipschitzWith (Lφ k) (φ k)) ∧
      (∀ k x, 0 ≤ φ k x) ∧
      (∀ k, IsCompact (tsupport (φ k)) ∧ tsupport (φ k) ⊆ U ∧
        (tsupport (φ k) = ∅ ∨ ∃ i, tsupport (φ k) ⊆ W i)) ∧
      (∀ x ∈ U, ∃ N ∈ 𝓝 x, {k | (tsupport (φ k) ∩ N).Nonempty}.Finite) ∧
      (∀ x ∈ U, ∑' k, φ k x = 1) := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · exact ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ contDiff_const, fun _ ↦ LipschitzWith.const 0,
      fun _ _ ↦ le_rfl, fun _ ↦ ⟨by simp, by simp, Or.inl (by simp)⟩,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  have : LocallyCompactSpace U := hU_open.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  let K' : CompactExhaustion U := CompactExhaustion.choice U
  let K : CompactExhaustion U := K'.shiftr.shiftr
  let Kdiff : ℕ → Set U := fun n ↦ K (n + 1) \ interior (K n)
  have hKcov : ∀ x : U, x ∈ Kdiff (K'.find x + 1) := fun x ↦ by
    simpa only [K'.find_shiftr] using
      sdiff_subset_sdiff_right interior_subset (K'.shiftr.mem_sdiff_shiftr_find x)
  have hbump : ∀ (n : ℕ) (x : U), x ∈ Kdiff (n + 1) →
      ∃ (b : ContDiffBump x.1) (i : ι),
        Metric.closedBall x.1 b.rOut ⊆ U ∧ Metric.closedBall x.1 b.rOut ⊆ W i ∧
        Disjoint (Metric.closedBall x.1 b.rOut) (Subtype.val '' K n) := by
    intro n x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUW x.2)
    have hx_notKn : x.1 ∉ Subtype.val '' K n := by
      rintro ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx; subst this
      exact hx.2 (K.subset_interior_succ n hy)
    have hKn_closed : IsClosed (Subtype.val '' K n) :=
      ((K.isCompact n).image continuous_subtype_val).isClosed
    have hopen : IsOpen (U ∩ W i ∩ (Subtype.val '' K n)ᶜ) :=
      (hU_open.inter (hW_open i)).inter hKn_closed.isOpen_compl
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp hopen x.1 ⟨⟨x.2, hi⟩, hx_notKn⟩
    let b : ContDiffBump x.1 := ⟨R / 4, R / 2, by positivity, by linarith⟩
    have hcl : Metric.closedBall x.1 b.rOut ⊆ Metric.ball x.1 R :=
      Metric.closedBall_subset_ball (by change R / 2 < R; linarith)
    exact ⟨b, i, hcl.trans (fun z hz ↦ (hR hz).1.1), hcl.trans (fun z hz ↦ (hR hz).1.2),
      Set.disjoint_iff.mpr fun z ⟨hz1, hz2⟩ ↦ (hR (hcl hz1)).2 hz2⟩
  have hfin_cov : ∀ n : ℕ, ∃ (s : Finset (Σ x : X, ContDiffBump x × ι)),
      (∀ p ∈ s, Metric.closedBall p.1 p.2.1.rOut ⊆ U ∧
        Metric.closedBall p.1 p.2.1.rOut ⊆ W p.2.2 ∧
        Disjoint (Metric.closedBall p.1 p.2.1.rOut) (Subtype.val '' K n)) ∧
      Subtype.val '' Kdiff (n + 1) ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2.1.rIn := by
    intro n
    choose b ib hbU hbW hbD using fun x : Kdiff (n + 1) ↦ hbump n x.1 x.2
    have hcomp_img : IsCompact (Subtype.val '' Kdiff (n + 1)) :=
      ((K.isCompact _).diff isOpen_interior).image continuous_subtype_val
    have hcov : Subtype.val '' Kdiff (n + 1) ⊆
        ⋃ x : Kdiff (n + 1), Metric.ball x.1.1 (b x).rIn := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (b ⟨x, hx⟩).rIn_pos⟩
    obtain ⟨t, ht⟩ := hcomp_img.elim_finite_subcover
      (fun x : Kdiff (n + 1) ↦ Metric.ball x.1.1 (b x).rIn) (fun _ ↦ isOpen_ball) hcov
    classical
    refine ⟨t.image fun x ↦ ⟨x.1.1, b x, ib x⟩,
      fun p hp ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨hbU x, hbW x, hbD x⟩,
      fun z hz ↦ by
        obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht hz)
        exact mem_iUnion₂.mpr ⟨⟨x.1.1, b x, ib x⟩, Finset.mem_image_of_mem _ hxt, hzx⟩⟩
  choose s hs_prop hs_cov using hfin_cov
  let α : Type _ := Σ n : ℕ, s n
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat α
  classical
  let ψ : ℕ → X → ℝ := fun k x ↦
    if h : ∃ a : α, e a = k then (h.choose.2.1.2.1 : X → ℝ) x else 0
  have hψ_contDiff : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := fun k ↦ by
    by_cases h : ∃ a : α, e a = k
    · have : ψ k = (h.choose.2.1.2.1 : X → ℝ) := by ext x; simp [ψ, h]
      rw [this]; exact h.choose.2.1.2.1.contDiff
    · have : ψ k = 0 := by ext x; simp [ψ, h]
      rw [this]; exact contDiff_const
  have hψ_nonneg : ∀ k x, 0 ≤ ψ k x := fun k x ↦ by
    by_cases h : ∃ a : α, e a = k
    · simp only [ψ, dite_eq_left, h]; exact h.choose.2.1.2.1.nonneg
    · simp [ψ, h]
  have hψ_tsupp : ∀ k, IsCompact (tsupport (ψ k)) ∧ tsupport (ψ k) ⊆ U ∧
      (tsupport (ψ k) = ∅ ∨ ∃ i, tsupport (ψ k) ⊆ W i) := fun k ↦ by
    by_cases h : ∃ a : α, e a = k
    · have hfun : ψ k = (h.choose.2.1.2.1 : X → ℝ) := by ext x; simp [ψ, h]
      rw [hfun, h.choose.2.1.2.1.tsupport_eq]
      have hprop := hs_prop h.choose.1 h.choose.2.1 h.choose.2.2
      exact ⟨isCompact_closedBall _ _, hprop.1, Or.inr ⟨h.choose.2.1.2.2, hprop.2.1⟩⟩
    · have hfun : ψ k = 0 := by ext x; simp [ψ, h]
      rw [hfun]; simp
  have hψ_lf : ∀ x ∈ U, ∃ N ∈ 𝓝 x, {k | (tsupport (ψ k) ∩ N).Nonempty}.Finite := by
    intro x hx
    let xu : U := ⟨x, hx⟩
    let m : ℕ := K'.find xu + 3
    let N : Set X := Subtype.val '' interior (K m)
    have hN_open : IsOpen N := hU_open.isOpenMap_subtype_val _ isOpen_interior
    refine ⟨N, hN_open.mem_nhds ⟨xu, K.subset_interior_succ (K'.find xu + 2) (hKcov xu).1, rfl⟩, ?_⟩
    refine (Finset.finite_toSet ((Finset.range m).biUnion
      fun n ↦ (s n).attach.image fun p ↦ e ⟨n, p⟩)).subset fun k ⟨z, hz_supp, hzN⟩ ↦ ?_
    by_cases h : ∃ a : α, e a = k
    · set a : α := h.choose
      have hfun : ψ k = (a.2.1.2.1 : X → ℝ) := by ext y; simp [ψ, h, a]
      rw [hfun, a.2.1.2.1.tsupport_eq] at hz_supp
      obtain ⟨y, hy, rfl⟩ := hzN
      have hlt : a.1 < m := by
        by_contra hge; push Not at hge
        have hz_Ka : (y : X) ∈ Subtype.val '' K a.1 := ⟨y, K.subset hge (interior_subset hy), rfl⟩
        exact Set.disjoint_left.mp (hs_prop a.1 a.2.1 a.2.2).2.2 hz_supp hz_Ka
      simp only [Finset.coe_biUnion, Finset.coe_range, Finset.coe_image, mem_iUnion, mem_Iio,
        mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
      exact ⟨a.1, hlt, a.2, h.choose_spec⟩
    · have hfun : ψ k = 0 := by ext y; simp [ψ, h]
      rw [hfun, tsupport_zero] at hz_supp; exact hz_supp.elim
  let S : X → ℝ := fun x ↦ ∑' k, ψ k x
  have hS_pos : ∀ x ∈ U, 0 < S x := fun x hx ↦ by
    let xu : U := ⟨x, hx⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs_cov (K'.find xu) ⟨xu, hKcov xu, rfl⟩)
    let a : α := ⟨K'.find xu, ⟨p, hp⟩⟩
    let k₀ : ℕ := e a
    have hex_k₀ : ∃ b : α, e b = k₀ := ⟨a, rfl⟩
    have hψ_one : ψ k₀ x = 1 := by
      have hfun : ψ k₀ = (hex_k₀.choose.2.1.2.1 : X → ℝ) := by ext y; simp [ψ, hex_k₀]
      rw [hfun, he_inj hex_k₀.choose_spec]
      exact p.2.1.one_of_mem_closedBall (Metric.ball_subset_closedBall hxp)
    obtain ⟨N, hN, hN_fin⟩ := hψ_lf x hx
    have hsupp_fin : (Function.support fun k ↦ ψ k x).Finite :=
      hN_fin.subset fun k hk ↦ ⟨x, subset_closure hk, mem_of_mem_nhds hN⟩
    have hsumm : Summable fun k ↦ ψ k x :=
      summable_of_ne_finset_zero (s := hsupp_fin.toFinset) fun k hk ↦ by
        by_contra hne; exact hk (hsupp_fin.mem_toFinset.mpr hne)
    linarith [Summable.le_tsum hsumm k₀ fun k _ ↦ hψ_nonneg k x]
  have hS_smooth : ContDiffOn ℝ (⊤ : ℕ∞) S U := fun x hx ↦ by
    obtain ⟨N, hN, hN_fin⟩ := hψ_lf x hx
    have heq : S =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ hN_fin.toFinset, ψ k y := by
      filter_upwards [hN] with y hy
      exact tsum_eq_sum fun k hk ↦ by
        by_contra hne; exact hk (hN_fin.mem_toFinset.mpr ⟨y, subset_closure hne, hy⟩)
    exact ((ContDiffAt.sum fun k _ ↦ (hψ_contDiff k).contDiffAt).congr_of_eventuallyEq
      heq).contDiffWithinAt
  let φ : ℕ → X → ℝ := fun k x ↦ if x ∈ U then ψ k x / S x else 0
  have hφ_tsupp_sub : ∀ k, tsupport (φ k) ⊆ tsupport (ψ k) := fun k ↦
    closure_minimal (fun x hx ↦ subset_closure fun hzero ↦ hx (by simp only [φ]; split_ifs <;>
      simp [hzero])) isClosed_closure
  have hφ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) := fun k ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (ψ k)
    · have hxU : x ∈ U := (hψ_tsupp k).2.1 hx
      refine ((hψ_contDiff k).contDiffAt.div (hS_smooth.contDiffAt (hU_open.mem_nhds hxU))
        (hS_pos x hxU).ne').congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hxU] with y hy using by simp [φ, hy]
    · have hzero : φ k =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hψ0 : ψ k y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [φ, Pi.zero_apply]; split_ifs <;> simp [hψ0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hφ_comp : ∀ k, HasCompactSupport (φ k) := fun k ↦
    (hψ_tsupp k).1.of_isClosed_subset isClosed_closure (hφ_tsupp_sub k)
  choose Lφ hLφ using fun k ↦
    (hφ_smooth k).lipschitzWith_of_hasCompactSupport (hφ_comp k) (by simp)
  refine ⟨φ, Lφ, hφ_smooth, hLφ, ?_, ?_, ?_, ?_⟩
  · intro k x; simp only [φ]; split_ifs with hx
    · exact div_nonneg (hψ_nonneg k x) (hS_pos x hx).le
    · exact le_rfl
  · intro k
    refine ⟨hφ_comp k, (hφ_tsupp_sub k).trans (hψ_tsupp k).2.1, ?_⟩
    rcases (hψ_tsupp k).2.2 with hemp | ⟨i, hi⟩
    · exact Or.inl (eq_empty_of_subset ((hφ_tsupp_sub k).trans hemp.subset) rfl)
    · exact Or.inr ⟨i, (hφ_tsupp_sub k).trans hi⟩
  · intro x hx
    obtain ⟨N, hN, hN_fin⟩ := hψ_lf x hx
    exact ⟨N, hN, hN_fin.subset fun k ⟨z, hz1, hz2⟩ ↦ ⟨z, hφ_tsupp_sub k hz1, hz2⟩⟩
  · intro x hx
    obtain ⟨N, hN, hN_fin⟩ := hψ_lf x hx
    let F : Finset ℕ := hN_fin.toFinset
    have hψ_zero : ∀ k ∉ F, ψ k x = 0 := fun k hk ↦ by
      by_contra hne
      exact hk (hN_fin.mem_toFinset.mpr ⟨x, subset_closure hne, mem_of_mem_nhds hN⟩)
    have hφ_sum : ∑' k, φ k x = ∑ k ∈ F, φ k x :=
      tsum_eq_sum fun k hk ↦ by simp [φ, hx, hψ_zero k hk]
    have hS_eq : S x = ∑ k ∈ F, ψ k x := tsum_eq_sum hψ_zero
    have hsum_eq : ∑ k ∈ F, φ k x = (∑ k ∈ F, ψ k x) / S x := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by simp [φ, hx]
    rw [hφ_sum, hsum_eq, ← hS_eq, div_self (hS_pos x hx).ne']

end AppendixC

end Papers.arxiv_2504_04117
