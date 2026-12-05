module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2507_19023.Defs
public import Papers.arxiv_2507_19023.TruncatedReflection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Singular Kernels, Principal-Value Modulus of Continuity, and Fractional Laplacian

Formalizes Theorem `\label{thm:pv_modulus_continuity}` and the fractional Laplacian kernel bridge in
Section 2.2 of Andrews and Chen, *Modulus of continuity for solutions of non-local heat equations*
(`arXiv:2507.19023v5`), building on `Papers.arxiv_2507_19023.TruncatedReflection`.

## Main declarations

* `Papers.arxiv_2507_19023.nonlocal_pv_modulus_of_continuity_Rn`: Theorem
  `\label{thm:pv_modulus_continuity}`.
* `Papers.arxiv_2507_19023.fracKernel`,
  `Papers.arxiv_2507_19023.isRadialNonnegAntitoneSingularKernel_fracKernel`,
  `Papers.arxiv_2507_19023.measurable_fracKernel`,
  `Papers.arxiv_2507_19023.integrable_levy_fracKernel`,
  `Papers.arxiv_2507_19023.integrable_symmDiff_fracKernel_of_isLocC11`,
  `Papers.arxiv_2507_19023.hasPVNonlocalOp_fracKernel_eq_symmetric`,
  `Papers.arxiv_2507_19023.pvNonlocalOp_fracKernel_eq_symmetric`: fractional Laplacian
  kernel $K(r) = C_{n,s} |r|^{-n-2s}$ and symmetric second-difference principal value.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology

section ReflectionHelpers

private def unitDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) : E :=
  ‖y - x‖⁻¹ • (y - x)

private lemma unitDir_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) : ‖unitDir x y‖ = 1 := by
  have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hne]

private lemma unitDir_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) : unitDir x y ≠ 0 := fun h0 ↦ by
  have h1 := unitDir_norm hxy; rw [h0, norm_zero] at h1; norm_num at h1

private lemma sub_eq_norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) : y - x = ‖y - x‖ • unitDir x y := by
  have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  rw [unitDir, smul_smul, mul_inv_cancel₀ hne, one_smul]

private def orthoReflect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ {e})ᗮ.reflection

private lemma orthoReflect_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (r : E) : orthoReflect e r = r - (2 * ⟪r, e⟫) • e := by
  rw [orthoReflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm]
  simp only [he, one_pow, RCLike.ofReal_one, div_one, two_smul]; module

private lemma orthoReflect_sub_eq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) : orthoReflect (unitDir x y) (y - x) = -(y - x) := by
  have he := unitDir_norm hxy
  conv_lhs => rw [sub_eq_norm_smul_unitDir hxy]
  rw [map_smul, orthoReflect_apply he, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
    show unitDir x y - (2 : ℝ) • unitDir x y = -unitDir x y by module, smul_neg,
    ← sub_eq_norm_smul_unitDir hxy]

private def coupleMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : E ≃ᵃⁱ[ℝ] E :=
  (orthoReflect (unitDir x y)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (y - x))

private lemma coupleMap_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y r : E) : coupleMap x y r = (y - x) + orthoReflect (unitDir x y) r := by
  change orthoReflect (unitDir x y) r +ᵥ (y - x) = _; rw [vadd_eq_add, add_comm]

private lemma y_add_orthoReflect_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y r : E) : y + orthoReflect (unitDir x y) r = x + coupleMap x y r := by
  rw [coupleMap_apply]; abel

private lemma x_add_eq_y_add_orthoReflect_coupleMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hxy : x ≠ y) (r : E) :
    x + r = y + orthoReflect (unitDir x y) (coupleMap x y r) := by
  rw [y_add_orthoReflect_eq, coupleMap_apply, coupleMap_apply, map_add,
    orthoReflect_sub_eq_neg hxy, orthoReflect, Submodule.reflection_reflection]; abel

private lemma inner_coupleMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) (r : E) :
    ⟪coupleMap x y r, unitDir x y⟫ = ‖y - x‖ - ⟪r, unitDir x y⟫ := by
  have he := unitDir_norm hxy
  have hyx_inner : ⟪y - x, unitDir x y⟫ = ‖y - x‖ := by
    conv_lhs => rw [sub_eq_norm_smul_unitDir hxy]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  rw [coupleMap_apply, inner_add_left, hyx_inner, orthoReflect_apply he, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  ring

private lemma coupleMap_preimage_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) :
    coupleMap x y ⁻¹' {r : E | ‖y - x‖ / 2 < ⟪r, unitDir x y⟫} =
      {r : E | ⟪r, unitDir x y⟫ < ‖y - x‖ / 2} := by
  ext r; change ‖y - x‖ / 2 < ⟪coupleMap x y r, unitDir x y⟫ ↔ ⟪r, unitDir x y⟫ < ‖y - x‖ / 2
  rw [inner_coupleMap hxy r]; constructor <;> intro h <;> linarith

private lemma norm_coupleMap_ge_of_mem_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y r : E} (hxy : x ≠ y)
    (hr : ⟪r, unitDir x y⟫ < ‖y - x‖ / 2) : ‖r‖ ≤ ‖coupleMap x y r‖ := by
  have hsq : ‖r‖ ^ 2 ≤ ‖coupleMap x y r‖ ^ 2 := by
    have hmap : coupleMap x y r = orthoReflect (unitDir x y) (r - (y - x)) := by
      rw [coupleMap_apply, map_sub, orthoReflect_sub_eq_neg hxy]; abel
    rw [hmap, LinearIsometryEquiv.norm_map, norm_sub_sq_real]
    have hinner : ⟪r, y - x⟫ = ‖y - x‖ * ⟪r, unitDir x y⟫ := by
      conv_lhs => rw [sub_eq_norm_smul_unitDir hxy]; rw [real_inner_smul_right]
    rw [hinner]; nlinarith [norm_nonneg (y - x)]
  nlinarith [norm_nonneg r, norm_nonneg (coupleMap x y r)]

private lemma norm_half_diff_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) (r : E) :
    ‖(y + orthoReflect (unitDir x y) r) - (x + r)‖ / 2 = |‖y - x‖ / 2 - ⟪r, unitDir x y⟫| := by
  have he := unitDir_norm hxy
  have hvec : (y + orthoReflect (unitDir x y) r) - (x + r) =
      (2 * (‖y - x‖ / 2 - ⟪r, unitDir x y⟫)) • unitDir x y := by
    rw [orthoReflect_apply he]
    calc (y + (r - (2 * ⟪r, unitDir x y⟫) • unitDir x y)) - (x + r)
        = (y - x) - (2 * ⟪r, unitDir x y⟫) • unitDir x y := by abel
      _ = ‖y - x‖ • unitDir x y - (2 * ⟪r, unitDir x y⟫) • unitDir x y := by
          rw [← sub_eq_norm_smul_unitDir hxy]
      _ = (2 * (‖y - x‖ / 2 - ⟪r, unitDir x y⟫)) • unitDir x y := by module
  rw [hvec, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma norm_coupleMap_ge_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y r : E) : ‖y - x‖ - ‖r‖ ≤ ‖coupleMap x y r‖ := by
  rw [coupleMap_apply]
  have htri := norm_add_le ((y - x) + orthoReflect (unitDir x y) r) (-orthoReflect (unitDir x y) r)
  rw [add_neg_cancel_right, norm_neg, LinearIsometryEquiv.norm_map] at htri; linarith

private lemma mem_compl_closedBall_of_half_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y r : E} (hxy : x ≠ y) {δ : ℝ} (hδ_lt : δ < ‖y - x‖ / 2)
    (hr : ‖y - x‖ / 2 ≤ ⟪r, unitDir x y⟫) : r ∈ (closedBall (0 : E) δ)ᶜ := by
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  have hle : ⟪r, unitDir x y⟫ ≤ ‖r‖ := by
    simpa [unitDir_norm hxy] using real_inner_le_norm r (unitDir x y)
  linarith

private lemma integrableOn_mul_bounded {E : Type*} [MeasureSpace E]
    {A : Set E} (hA : MeasurableSet A) {K w : E → ℝ}
    (hK_int : IntegrableOn K A) (hK_nn : ∀ r, 0 ≤ K r)
    (hw_meas : AEStronglyMeasurable w (volume.restrict A)) {C : ℝ} (hw_bdd : ∀ r ∈ A, |w r| ≤ C) :
    IntegrableOn (fun r ↦ K r * w r) A := by
  refine Integrable.mono' (hK_int.const_mul C) (hK_int.aestronglyMeasurable.mul hw_meas) ?_
  filter_upwards [ae_restrict_mem hA] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r)]
  exact mul_comm C (K r) ▸ mul_le_mul_of_nonneg_left (hw_bdd r hr) (hK_nn r)

private lemma setIntegral_compl_closedBall_split_LSR {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x y : E} (hxy : x ≠ y) {δ : ℝ} (hδ_lt : δ < ‖y - x‖ / 2)
    {F : E → ℝ} (hF_int : IntegrableOn F (closedBall (0 : E) δ)ᶜ) :
    (∫ r in (closedBall (0 : E) δ)ᶜ, F r) =
      (∫ r in {r : E | ⟪r, unitDir x y⟫ < ‖y - x‖ / 2} \ closedBall (0 : E) δ, F r) +
        ∫ r in {r : E | ‖y - x‖ / 2 < ⟪r, unitDir x y⟫}, F r := by
  let Lset : Set E := {r | ⟪r, unitDir x y⟫ < ‖y - x‖ / 2}
  let Rset : Set E := {r | ‖y - x‖ / 2 < ⟪r, unitDir x y⟫}
  have hR_meas : MeasurableSet Rset :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hR_sub : Rset ⊆ (closedBall (0 : E) δ)ᶜ := fun r hr ↦
    mem_compl_closedBall_of_half_lt hxy hδ_lt hr.le
  have hL_sub : Lset \ closedBall (0 : E) δ ⊆ (closedBall (0 : E) δ)ᶜ := fun _ hr ↦ hr.2
  have hdiff : ((closedBall (0 : E) δ)ᶜ \ ((Lset \ closedBall (0 : E) δ) ∪ Rset)) ⊆
      {r | ⟪r, unitDir x y⟫ = ‖y - x‖ / 2} := fun r ⟨hrB, hrLR⟩ ↦
    le_antisymm (not_lt.mp fun hgt ↦ hrLR (Or.inr hgt))
      (not_lt.mp fun hlt ↦ hrLR (Or.inl ⟨hlt, hrB⟩))
  have hcompl : volume ((closedBall (0 : E) δ)ᶜ \ ((Lset \ closedBall (0 : E) δ) ∪ Rset)) = 0 :=
    measure_mono_null hdiff
      (Measure.addHaar_setOf_inner_eq volume (unitDir_ne_zero hxy) (‖y - x‖ / 2))
  have hunion : (Lset \ closedBall (0 : E) δ) ∪ Rset =ᵐ[volume] (closedBall (0 : E) δ)ᶜ := by
    filter_upwards [compl_mem_ae_iff.mpr hcompl] with r hr
    rw [mem_compl_iff, Set.mem_sdiff, not_and_or, not_not] at hr
    exact ⟨fun h ↦ (union_subset hL_sub hR_sub) h,
      fun h ↦ hr.elim (fun hn ↦ (hn h).elim) id⟩
  have hdisj : Disjoint (Lset \ closedBall (0 : E) δ) Rset :=
    Set.disjoint_left.mpr fun _ hL hR ↦
      not_lt.mpr (show ⟪_, unitDir x y⟫ ≤ ‖y - x‖ / 2 from le_of_lt hL.1) hR
  rw [← setIntegral_congr_set hunion,
    setIntegral_union hdisj hR_meas (hF_int.mono_set hL_sub) (hF_int.mono_set hR_sub)]

private lemma tendsto_closedBall_volume_real_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (C : ℝ) :
    Tendsto (fun δ : ℝ ↦ C * volume.real (closedBall (0 : E) δ)) (𝓝[>] 0) (𝓝 0) := by
  have hball_eq : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      volume.real (closedBall (0 : E) δ) =
        δ ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [Measure.real_def, Measure.addHaar_closedBall volume (0 : E) hδ.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hδ.le _), Measure.real_def]
  have hpow : Tendsto (fun δ : ℝ ↦ δ ^ Module.finrank ℝ E) (𝓝[>] 0) (𝓝 0) := by
    have hd_ne : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
    simpa [zero_pow hd_ne] using
      ((continuous_pow (Module.finrank ℝ E)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hmul : Tendsto (fun δ : ℝ ↦
      C * (δ ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hpow.mul (tendsto_const_nhds (x := volume.real (ball (0 : E) 1)))
    simpa using (tendsto_const_nhds (x := C)).mul h1
  refine hmul.congr' ?_
  filter_upwards [hball_eq] with δ hδ
  rw [hδ]

end ReflectionHelpers

section PVModulusRn

private lemma oddExtension_abs_le_one_of {φ : ℝ → ℝ}
    (hφ_zero : φ 0 = 0) (hφ_mono : StrictMonoOn φ (Ici 0))
    (hφ_lim : Tendsto (oddExtension φ) atTop (𝓝 1)) (w : ℝ) :
    |oddExtension φ w| ≤ 1 := by
  have hnonneg : ∀ r ≥ 0, 0 ≤ φ r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · exact hφ_zero.ge
    · rw [← hφ_zero]; exact (hφ_mono self_mem_Ici hr hpos).le
  have hle_one : ∀ r ≥ 0, φ r ≤ 1 := fun r hr ↦ by
    by_contra! hgt
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hφ_lim ((φ r - 1) / 2) (by linarith))
    have hmono := hφ_mono.monotoneOn hr (le_trans hr (le_max_left r R)) (le_max_left r R)
    have hdist := hR (max r R) (le_max_right r R)
    rw [oddExtension_of_nonneg φ (le_trans hr (le_max_left r R)), Real.dist_eq, abs_lt] at hdist
    linarith
  rcases le_total 0 w with hw | hw
  · rw [oddExtension_of_nonneg φ hw, abs_of_nonneg (hnonneg w hw)]; exact hle_one w hw
  · rcases eq_or_lt_of_le hw with rfl | hlt
    · simp [hφ_zero]
    · rw [oddExtension_of_neg φ hlt, abs_neg, abs_of_nonneg (hnonneg (-w) (neg_nonneg.mpr hw))]
      exact hle_one (-w) (neg_nonneg.mpr hw)

private lemma pv_first_contact_point {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (univ ×ˢ Ici 0))
    (hu_bdd : ∀ x t, 0 ≤ t → |u x t| ≤ 1)
    {φ : ℝ → ℝ → ℝ} (hφ_cont : ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0))
    (hφ_zero : ∀ t ≥ 0, φ 0 t = 0) (hφ_nonneg : ∀ t ≥ 0, ∀ r ≥ 0, 0 ≤ φ r t)
    (hφ_init : IsModulusOfContinuity (fun r ↦ φ r 0) univ (fun x ↦ u x 0))
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hΨ_cont : Continuous Ψ) (hΨ_one : ∀ x, 1 ≤ Ψ x)
    (hΨ_lim : Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) atTop)
    {C ε T : ℝ} (hC_pos : 0 < C) (hε_pos : 0 < ε) (hT : 0 ≤ T)
    {x_star y_star : EuclideanSpace ℝ (Fin (n + 1))}
    (hZ_star_pos : 0 < u y_star T - u x_star T - 2 * φ (‖y_star - x_star‖ / 2) T -
      ε * Real.exp (C * T) * (Ψ x_star + Ψ y_star)) :
    let Z : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ → ℝ :=
      fun p ↦ u p.1.2 p.2 - u p.1.1 p.2 - 2 * φ (‖p.1.2 - p.1.1‖ / 2) p.2 -
        ε * Real.exp (C * p.2) * (Ψ p.1.1 + Ψ p.1.2)
    ∃ (x₀ y₀ : EuclideanSpace ℝ (Fin (n + 1))) (t₀ : ℝ),
      0 < t₀ ∧ t₀ ≤ T ∧ x₀ ≠ y₀ ∧ Z ((x₀, y₀), t₀) = 0 ∧
      (∀ a b, Z ((a, b), t₀) ≤ 0) ∧ IsLocalMaxOn (fun t ↦ Z ((x₀, y₀), t)) (Iic t₀) t₀ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let Z : (E × E) × ℝ → ℝ := fun p ↦
    u p.1.2 p.2 - u p.1.1 p.2 - 2 * φ (‖p.1.2 - p.1.1‖ / 2) p.2 -
      ε * Real.exp (C * p.2) * (Ψ p.1.1 + Ψ p.1.2)
  have hZ_cont : ContinuousOn Z (univ ×ˢ Ici 0) := by
    have hu2 : ContinuousOn (fun p : (E × E) × ℝ ↦ u p.1.2 p.2) (univ ×ˢ Ici 0) :=
      hu_cont.comp (continuousOn_fst.snd.prodMk continuousOn_snd)
        fun _ h ↦ ⟨mem_univ _, (mem_prod.mp h).2⟩
    have hu1 : ContinuousOn (fun p : (E × E) × ℝ ↦ u p.1.1 p.2) (univ ×ˢ Ici 0) :=
      hu_cont.comp (continuousOn_fst.fst.prodMk continuousOn_snd)
        fun _ h ↦ ⟨mem_univ _, (mem_prod.mp h).2⟩
    have hφ_c : ContinuousOn (fun p : (E × E) × ℝ ↦ φ (‖p.1.2 - p.1.1‖ / 2) p.2)
        (univ ×ˢ Ici 0) :=
      hφ_cont.comp (((continuousOn_fst.snd.sub continuousOn_fst.fst).norm.div_const 2).prodMk
        continuousOn_snd) fun _ h ↦ ⟨mem_Ici.mpr (by positivity), (mem_prod.mp h).2⟩
    have hpen_c : Continuous (fun p : (E × E) × ℝ ↦
        ε * Real.exp (C * p.2) * (Ψ p.1.1 + Ψ p.1.2)) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
        ((hΨ_cont.comp continuous_fst.fst).add (hΨ_cont.comp continuous_fst.snd))
    exact (((hu2.sub hu1).sub (hφ_c.const_mul 2)).sub hpen_c.continuousOn)
  obtain ⟨C_c, hC_c_comp, hC_c_sub⟩ := Filter.mem_cocompact.mp
    (Filter.tendsto_atTop.mp hΨ_lim (2 / ε + 1))
  obtain ⟨R₀, hR₀⟩ := hC_c_comp.isBounded.subset_closedBall (0 : E)
  let Rrad : ℝ := max R₀ (max ‖x_star‖ ‖y_star‖)
  let K_sp : Set (E × E) := closedBall (0 : E) Rrad ×ˢ closedBall (0 : E) Rrad
  have hK_sp_compact : IsCompact K_sp := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK3_compact : IsCompact (K_sp ×ˢ Icc (0 : ℝ) T) := hK_sp_compact.prod isCompact_Icc
  have hZ_out_neg : ∀ x y : E, ∀ t ∈ Icc (0 : ℝ) T, (x, y) ∉ K_sp → Z ((x, y), t) < 0 := by
    intro x y t ht hnot_mem
    have hnot_ball : x ∉ closedBall (0 : E) Rrad ∨ y ∉ closedBall (0 : E) Rrad := by
      by_contra! hmem; exact hnot_mem ⟨hmem.1, hmem.2⟩
    have hlarge : 2 / ε + 1 ≤ Ψ x ∨ 2 / ε + 1 ≤ Ψ y := by
      rcases hnot_ball with hx | hy
      · left; exact hC_c_sub fun hxc ↦
          hx (closedBall_subset_closedBall (le_max_left _ _) (hR₀ hxc))
      · right; exact hC_c_sub fun hyc ↦
          hy (closedBall_subset_closedBall (le_max_left _ _) (hR₀ hyc))
    have hsum_gt : 2 / ε + 2 ≤ Ψ x + Ψ y := by
      rcases hlarge with hx | hy <;> linarith [hΨ_one x, hΨ_one y]
    have hpen_gt : 2 < ε * Real.exp (C * t) * (Ψ x + Ψ y) := by
      have h2 : 2 + 2 * ε ≤ ε * (Ψ x + Ψ y) := calc
        2 + 2 * ε = ε * (2 / ε + 2) := by field_simp [hε_pos.ne']
        _ ≤ ε * (Ψ x + Ψ y) := mul_le_mul_of_nonneg_left hsum_gt hε_pos.le
      exact (by linarith : 2 < ε * (Ψ x + Ψ y)).trans_le (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hε_pos.le (Real.one_le_exp (mul_nonneg hC_pos.le ht.1)))
        (by linarith [hΨ_one x, hΨ_one y]))
    dsimp [Z]; linarith [(abs_le.mp (hu_bdd y t ht.1)).2, (abs_le.mp (hu_bdd x t ht.1)).1,
      hφ_nonneg t ht.1 (‖y - x‖ / 2) (by positivity)]
  let S_prod : Set ((E × E) × ℝ) := (K_sp ×ˢ Icc (0 : ℝ) T) ∩ Z ⁻¹' Ici 0
  have hS_prod_closed : IsClosed S_prod :=
    (hZ_cont.mono fun (p : (E × E) × ℝ) (hp : p ∈ K_sp ×ˢ Icc (0 : ℝ) T) ↦
      ⟨mem_univ _, hp.2.1⟩).preimage_isClosed_of_isClosed hK3_compact.isClosed isClosed_Ici
  let S_t : Set ℝ := Prod.snd '' S_prod
  have hS_t_compact : IsCompact S_t :=
    (hK3_compact.of_isClosed_subset hS_prod_closed inter_subset_left).image continuous_snd
  have hstar_sp : (x_star, y_star) ∈ K_sp := ⟨mem_closedBall.mpr
    (by rw [dist_zero_right]; exact (le_max_left _ _).trans (le_max_right _ _)),
    mem_closedBall.mpr (by rw [dist_zero_right]; exact (le_max_right _ _).trans (le_max_right _ _))⟩
  let t₀ : ℝ := sInf S_t
  obtain ⟨⟨⟨x', y'⟩, t'_eq⟩, ⟨⟨⟨hx'_sp, ht'_Icc⟩, hZ'_nn⟩, ht'_snd⟩⟩ := hS_t_compact.sInf_mem
    ⟨T, ⟨⟨x_star, y_star⟩, T⟩, ⟨⟨hstar_sp, ⟨hT, le_rfl⟩⟩, hZ_star_pos.le⟩, rfl⟩
  dsimp only at ht'_snd; rw [ht'_snd] at ht'_Icc hZ'_nn
  obtain ⟨⟨x₀, y₀⟩, _, hp₀_max⟩ := hK_sp_compact.exists_isMaxOn ⟨(x', y'), hx'_sp⟩
    (hZ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨mem_univ _, ht'_Icc.1⟩)
  have hZ₀_nonneg : 0 ≤ Z ((x₀, y₀), t₀) := hZ'_nn.trans (hp₀_max hx'_sp)
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht'_Icc.1 fun ht0 ↦ by
    have hinit := hφ_init.sub_le (mem_univ x₀) (mem_univ y₀)
    have hZ0 : Z ((x₀, y₀), t₀) < 0 := by
      dsimp [Z]; rw [← ht0, mul_zero, Real.exp_zero, mul_one]; nlinarith [hΨ_one x₀, hΨ_one y₀]
    linarith
  have hZ_before_neg : ∀ x y : E, ∀ t ∈ Ico (0 : ℝ) t₀, Z ((x, y), t) < 0 := fun x y t ht ↦ by
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le.trans ht'_Icc.2⟩
    by_cases hmem : (x, y) ∈ K_sp
    · by_contra! hnn; exact absurd (csInf_le hS_t_compact.bddBelow
        ⟨⟨(x, y), t⟩, ⟨⟨hmem, ht_Icc⟩, hnn⟩, rfl⟩) (not_le.mpr ht.2)
    · exact hZ_out_neg x y t ht_Icc hmem
  have hZ₀_nonpos : Z ((x₀, y₀), t₀) ≤ 0 := by
    have htend : Tendsto (fun t ↦ Z ((x₀, y₀), t)) (𝓝[Ioo 0 t₀] t₀) (𝓝 (Z ((x₀, y₀), t₀))) :=
      (((hZ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun (t : ℝ) (ht : t ∈ Ici 0) ↦ ⟨mem_univ _, ht⟩)).continuousWithinAt
          ht'_Icc.1).mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).tendsto
    have : Filter.NeBot (𝓝[Ioo 0 t₀] t₀) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩
    refine le_of_tendsto htend ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hZ_before_neg x₀ y₀ t ⟨(mem_Ioo.mp ht).1.le, (mem_Ioo.mp ht).2⟩).le
  have hZ₀_eq : Z ((x₀, y₀), t₀) = 0 := le_antisymm hZ₀_nonpos hZ₀_nonneg
  have hZ_t₀_global : ∀ a b : E, Z ((a, b), t₀) ≤ 0 := fun a b ↦ by
    by_cases hmem : (a, b) ∈ K_sp
    exacts [(hp₀_max hmem).trans hZ₀_eq.le, (hZ_out_neg a b t₀ ht'_Icc hmem).le]
  have hxy₀ : x₀ ≠ y₀ := fun heq ↦ by
    have hZ_neg : Z ((x₀, y₀), t₀) < 0 := by
      dsimp [Z]; rw [heq, sub_self, sub_self, norm_zero, zero_div, hφ_zero t₀ ht'_Icc.1]
      have hpos1 : 0 < ε * Real.exp (C * t₀) := mul_pos hε_pos (Real.exp_pos _)
      have hpos2 : 0 < Ψ y₀ + Ψ y₀ := by linarith [hΨ_one y₀]
      nlinarith
    linarith
  have hg_max : IsLocalMaxOn (fun t ↦ Z ((x₀, y₀), t)) (Iic t₀) t₀ := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds ht₀_pos] with t ht_pos ht_le
    rw [hZ₀_eq]; rcases eq_or_lt_of_le ht_le with rfl | hlt
    exacts [hZ₀_eq.le, (hZ_before_neg x₀ y₀ t ⟨ht_pos.le, hlt⟩).le]
  exact ⟨x₀, y₀, t₀, ht₀_pos, ht'_Icc.2, hxy₀, hZ₀_eq, hZ_t₀_global, hg_max⟩

private lemma pv_modulus_J_phi_tendsto {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K)
    {ω : ℝ → ℝ} (hω_bdd : ∀ w, |ω w| ≤ 1)
    {x₀ y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hxy₀ : x₀ ≠ y₀) :
    Tendsto (fun δ : ℝ ↦
      2 * ∫ r in {r | ⟪r, unitDir x₀ y₀⟫ < ‖y₀ - x₀‖ / 2} ∩
          closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ,
        K (coupleMap x₀ y₀ r) * ω (‖y₀ - x₀‖ / 2 - ⟪r, unitDir x₀ y₀⟫)) (𝓝[>] 0) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e₁ := unitDir x₀ y₀
  let g := coupleMap x₀ y₀
  let s₀ := ‖y₀ - x₀‖ / 2
  let Lset : Set E := {r | ⟪r, e₁⟫ < s₀}
  have hs₀_pos : 0 < s₀ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm)) (by norm_num)
  have hse_ne : s₀ • e₁ ≠ 0 := smul_ne_zero hs₀_pos.ne' (unitDir_ne_zero hxy₀)
  have hse_norm : ‖s₀ • e₁‖ = s₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos, unitDir_norm hxy₀, mul_one]
  let C_J : ℝ := 2 * K (s₀ • e₁)
  have hJ_bd : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |2 * ∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * ω (s₀ - ⟪r, e₁⟫)| ≤
        C_J * volume.real (closedBall (0 : E) δ) := by
    filter_upwards [Ioo_mem_nhdsGT hs₀_pos] with δ hδ
    have hball_fin : volume (Lset ∩ closedBall (0 : E) δ) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt
        (measure_closedBall_lt_top (x := (0 : E)) (r := δ))
    have hnorm_le : ∀ r ∈ Lset ∩ closedBall (0 : E) δ,
        ‖K (g r) * ω (s₀ - ⟪r, e₁⟫)‖ ≤ K (s₀ • e₁) :=
      fun r hr ↦ by
        have hrB : ‖r‖ ≤ δ := by simpa [mem_closedBall, dist_zero_right] using hr.2
        have hgr_ge : s₀ ≤ ‖g r‖ := by
          have hsub := norm_coupleMap_ge_sub x₀ y₀ r
          have h2s : ‖y₀ - x₀‖ = 2 * s₀ := by dsimp [s₀]; ring
          linarith [hδ.2]
        have hK_le : K (g r) ≤ K (s₀ • e₁) := hK.antitone_norm hse_ne (hse_norm.symm ▸ hgr_ge)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
        nlinarith [hK.nonneg (g r), hω_bdd (s₀ - ⟪r, e₁⟫)]
    rw [abs_mul, abs_of_pos (by norm_num), ← Real.norm_eq_abs]
    calc 2 * ‖∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * ω (s₀ - ⟪r, e₁⟫)‖
        ≤ 2 * (K (s₀ • e₁) * volume.real (Lset ∩ closedBall (0 : E) δ)) :=
          mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hball_fin hnorm_le)
            (by norm_num)
      _ ≤ C_J * volume.real (closedBall (0 : E) δ) := by
          have hvol : volume.real (Lset ∩ closedBall (0 : E) δ) ≤
              volume.real (closedBall (0 : E) δ) :=
            ENNReal.toReal_mono
              (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := δ)).ne
              (measure_mono (inter_subset_right (s := Lset) (t := closedBall (0 : E) δ)))
          dsimp [C_J]; nlinarith [hK.nonneg (s₀ • e₁)]
  exact squeeze_zero_norm' (by simpa using hJ_bd) (tendsto_closedBall_volume_real_zero C_J)

private lemma pv_modulus_A_bound {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hK : IsRadialNonnegAntitoneSingularKernel K) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r))
    {u₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bdd : ∀ z, |u₀ z| ≤ 1)
    {φ₁ : ℝ → ℝ} (hω_cont : Continuous (oddExtension φ₁))
    (hω_bdd : ∀ w, |oddExtension φ₁ w| ≤ 1)
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hΨ_one : ∀ x, 1 ≤ Ψ x)
    (hΨ_int : ∀ x, ∀ δ > 0, IntegrableOn (fun r ↦ K r * (Ψ (x + r) - Ψ x)) (closedBall 0 δ)ᶜ)
    {x₀ y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hxy₀ : x₀ ≠ y₀)
    {E_val φ_t C : ℝ} (hE_pos : 0 < E_val)
    (hZ₀_eq : u₀ y₀ - u₀ x₀ - 2 * φ₁ (‖y₀ - x₀‖ / 2) - E_val * (Ψ x₀ + Ψ y₀) = 0)
    (hZ_global : ∀ a b, u₀ b - u₀ a - 2 * φ₁ (‖b - a‖ / 2) - E_val * (Ψ a + Ψ b) ≤ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      truncatedNonlocalOp K u₀ y₀ δ - truncatedNonlocalOp K u₀ x₀ δ -
          2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀) ≤
        2 * (∫ r in (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ,
            K r * (oddExtension φ₁ (‖y₀ - x₀‖ / 2 - ⟪r, unitDir x₀ y₀⟫) -
              oddExtension φ₁ (‖y₀ - x₀‖ / 2))) +
          E_val * (truncatedNonlocalOp K Ψ y₀ δ + truncatedNonlocalOp K Ψ x₀ δ) -
          2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀) +
          truncatedReflectionRem K u₀ x₀ y₀ δ +
          2 * ∫ r in {r | ⟪r, unitDir x₀ y₀⟫ < ‖y₀ - x₀‖ / 2} ∩
              closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ,
            K (coupleMap x₀ y₀ r) * oddExtension φ₁ (‖y₀ - x₀‖ / 2 - ⟪r, unitDir x₀ y₀⟫) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e₁ : E := unitDir x₀ y₀
  let R : E ≃ₗᵢ[ℝ] E := orthoReflect e₁
  let g : E ≃ᵃⁱ[ℝ] E := coupleMap x₀ y₀
  let s₀ : ℝ := ‖y₀ - x₀‖ / 2
  let ω : ℝ → ℝ := oddExtension φ₁
  let Lset : Set E := {r | ⟪r, e₁⟫ < s₀}
  let Rset : Set E := {r | s₀ < ⟪r, e₁⟫}
  have hs₀_pos : 0 < s₀ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm)) (by norm_num)
  have hinner_cont : Continuous (fun r : E ↦ ⟪r, e₁⟫) := continuous_id.inner continuous_const
  have hL_meas : MeasurableSet Lset := (isOpen_lt hinner_cont continuous_const).measurableSet
  have hL_pre : g ⁻¹' Rset = Lset := coupleMap_preimage_right hxy₀
  filter_upwards [Ioo_mem_nhdsGT (half_pos hs₀_pos)] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt_s : δ < s₀ := lt_trans hδ.2 (half_lt_self hs₀_pos)
  let Bc : Set E := (closedBall (0 : E) δ)ᶜ
  have hB_meas : MeasurableSet (closedBall (0 : E) δ) := isClosed_closedBall.measurableSet
  have hK_compl : IntegrableOn K Bc :=
    integrableOn_compl_closedBall_of_levy hK.nonneg hK_meas.aestronglyMeasurable hK_levy hδ_pos
  have hu₀_trans_meas : ∀ a : E, AEStronglyMeasurable (fun r : E ↦ u₀ (a + r)) volume := fun a ↦ by
    let mapA : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ a
    exact (hu₀_meas.comp_quasiMeasurePreserving
      mapA.measurePreserving.quasiMeasurePreserving).congr
      (Filter.Eventually.of_forall fun r ↦ by
        change u₀ (r +ᵥ a) = u₀ (a + r); rw [vadd_eq_add, _root_.add_comm])
  have hu₀x_int : IntegrableOn (fun r ↦ K r * (u₀ (x₀ + r) - u₀ x₀)) Bc :=
    integrableOn_mul_bounded hB_meas.compl hK_compl hK.nonneg
      ((hu₀_trans_meas x₀).sub aestronglyMeasurable_const).restrict (C := 2)
      fun r _ ↦ (abs_sub _ _).trans (by linarith [hu₀_bdd (x₀ + r), hu₀_bdd x₀])
  have hu₀y_int : IntegrableOn (fun r ↦ K r * (u₀ (y₀ + r) - u₀ y₀)) Bc :=
    integrableOn_mul_bounded hB_meas.compl hK_compl hK.nonneg
      ((hu₀_trans_meas y₀).sub aestronglyMeasurable_const).restrict (C := 2)
      fun r _ ↦ (abs_sub _ _).trans (by linarith [hu₀_bdd (y₀ + r), hu₀_bdd y₀])
  have hid := truncated_reflection_identity hK hxy₀ hδ_pos hδ_lt_s hu₀x_int hu₀y_int hK_compl
  have hR_sub : Rset ⊆ Bc := fun r hr ↦ mem_compl_closedBall_of_half_lt hxy₀ hδ_lt_s hr.le
  have hR_pre_Bc : R ⁻¹' Bc = Bc := by ext r; simp [Bc, mem_closedBall, dist_zero_right]
  have hΨx_int : IntegrableOn (fun r ↦ K r * Ψ (x₀ + r)) Bc :=
    ((hΨ_int x₀ δ hδ_pos).add (hK_compl.mul_const (Ψ x₀))).congr_fun
      (fun r _ ↦ by dsimp [Pi.add_def]; ring) hB_meas.compl
  have hΨy_int : IntegrableOn (fun r ↦ K r * Ψ (y₀ + r)) Bc :=
    ((hΨ_int y₀ δ hδ_pos).add (hK_compl.mul_const (Ψ y₀))).congr_fun
      (fun r _ ↦ by dsimp [Pi.add_def]; ring) hB_meas.compl
  have hΨyR_int : IntegrableOn (fun r ↦ K r * Ψ (y₀ + R r)) Bc := by
    have h := (R.measurePreserving.integrableOn_comp_preimage
      R.toHomeomorph.measurableEmbedding).mpr hΨy_int
    rw [hR_pre_Bc] at h
    exact h.congr_fun (fun r _ ↦ by
      dsimp [Function.comp_apply]; rw [hK.comp_linearIsometryEquiv R r]) hB_meas.compl
  have hΨ_sum_Bc : IntegrableOn (fun r ↦ K r * (Ψ (x₀ + r) + Ψ (y₀ + R r))) Bc :=
    (hΨx_int.add hΨyR_int).congr_fun (fun r _ ↦ by dsimp [Pi.add_def]; ring) hB_meas.compl
  have hΨg_int : IntegrableOn (fun r ↦ K (g r) * (Ψ (x₀ + r) + Ψ (y₀ + R r))) Lset := by
    have hg_R := (g.measurePreserving.integrableOn_comp_preimage
      g.toHomeomorph.measurableEmbedding).mpr (hΨ_sum_Bc.mono_set hR_sub)
    rw [hL_pre] at hg_R
    exact hg_R.congr_fun (fun r _ ↦ by
      dsimp [Function.comp_apply]
      rw [← x_add_eq_y_add_orthoReflect_coupleMap hxy₀ r, ← y_add_orthoReflect_eq,
        _root_.add_comm (Ψ (y₀ + R r))]) hL_meas
  have hω_meas : Measurable (fun r : E ↦ ω (s₀ - ⟪r, e₁⟫)) :=
    hω_cont.measurable.comp (measurable_const.sub hinner_cont.measurable)
  have hω_B_int : IntegrableOn (fun r ↦ K r * ω (s₀ - ⟪r, e₁⟫)) Bc :=
    integrableOn_mul_bounded hB_meas.compl hK_compl hK.nonneg
      hω_meas.aestronglyMeasurable.restrict (C := 1) fun r _ ↦ hω_bdd _
  have hKg_L_int : IntegrableOn (fun r ↦ K (g r)) Lset := by
    have hg := (g.measurePreserving.integrableOn_comp_preimage
      g.toHomeomorph.measurableEmbedding).mpr (hK_compl.mono_set hR_sub)
    rwa [hL_pre] at hg
  have hωg_L_int : IntegrableOn (fun r ↦ K (g r) * ω (s₀ - ⟪r, e₁⟫)) Lset :=
    integrableOn_mul_bounded hL_meas hKg_L_int (fun r ↦ hK.nonneg (g r))
      hω_meas.aestronglyMeasurable.restrict (C := 1) fun r _ ↦ hω_bdd _
  have hL_diff_sub : Lset \ closedBall (0 : E) δ ⊆ Bc := Set.sdiff_subset_compl _ _
  have hL_diff_meas : MeasurableSet (Lset \ closedBall (0 : E) δ) := hL_meas.diff hB_meas
  have hLHS_int : IntegrableOn (fun r ↦
      (K r - K (g r)) * (u₀ (y₀ + R r) - u₀ (x₀ + r))) (Lset \ closedBall (0 : E) δ) := by
    let mapY : E ≃ᵃⁱ[ℝ] E := R.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ y₀)
    let mapX : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ x₀
    have huy_m : AEStronglyMeasurable (fun r : E ↦ u₀ (y₀ + R r)) volume :=
      (hu₀_meas.comp_quasiMeasurePreserving
        mapY.measurePreserving.quasiMeasurePreserving).congr
        (Filter.Eventually.of_forall fun r ↦ by
          change u₀ (R r +ᵥ y₀) = u₀ (y₀ + R r); rw [vadd_eq_add, _root_.add_comm])
    have hux_m : AEStronglyMeasurable (fun r : E ↦ u₀ (x₀ + r)) volume :=
      (hu₀_meas.comp_quasiMeasurePreserving
        mapX.measurePreserving.quasiMeasurePreserving).congr
        (Filter.Eventually.of_forall fun r ↦ by
          change u₀ (r +ᵥ x₀) = u₀ (x₀ + r); rw [vadd_eq_add, _root_.add_comm])
    have hF_meas : AEStronglyMeasurable (fun r ↦ u₀ (y₀ + R r) - u₀ (x₀ + r)) volume :=
      huy_m.sub hux_m
    have h1 := integrableOn_mul_bounded hL_diff_meas (hK_compl.mono_set hL_diff_sub) hK.nonneg
      hF_meas.restrict (C := 2)
      fun r _ ↦ (abs_sub _ _).trans (by linarith [hu₀_bdd (y₀ + R r), hu₀_bdd (x₀ + r)])
    have h2 := integrableOn_mul_bounded hL_diff_meas (hKg_L_int.mono_set Set.sdiff_subset)
      (fun r ↦ hK.nonneg (g r)) hF_meas.restrict (C := 2)
      fun r _ ↦ (abs_sub _ _).trans (by linarith [hu₀_bdd (y₀ + R r), hu₀_bdd (x₀ + r)])
    exact (h1.sub h2).congr_fun (fun r _ ↦ by dsimp [Pi.sub_def]; ring) hL_diff_meas
  have hRHS_φ_int : IntegrableOn (fun r ↦
      2 * ((K r - K (g r)) * ω (s₀ - ⟪r, e₁⟫))) (Lset \ closedBall (0 : E) δ) := by
    have hbase : IntegrableOn (fun r ↦
        2 * (K r * ω (s₀ - ⟪r, e₁⟫) - K (g r) * ω (s₀ - ⟪r, e₁⟫)))
        (Lset \ closedBall (0 : E) δ) :=
      ((hω_B_int.mono_set hL_diff_sub).sub (hωg_L_int.mono_set Set.sdiff_subset)).const_mul 2
    exact hbase.congr_fun (fun r _ ↦ by ring) hL_diff_meas
  have hRHS_Ψ_int : IntegrableOn (fun r ↦
      E_val * ((K r - K (g r)) * (Ψ (x₀ + r) + Ψ (y₀ + R r))))
      (Lset \ closedBall (0 : E) δ) := by
    have hbase : IntegrableOn (fun r ↦
        E_val * (K r * (Ψ (x₀ + r) + Ψ (y₀ + R r)) -
          K (g r) * (Ψ (x₀ + r) + Ψ (y₀ + R r)))) (Lset \ closedBall (0 : E) δ) :=
      ((hΨ_sum_Bc.mono_set hL_diff_sub).sub
        (hΨg_int.mono_set Set.sdiff_subset)).const_mul E_val
    exact hbase.congr_fun (fun r _ ↦ by ring) hL_diff_meas
  have hmono_L : (∫ r in Lset \ closedBall (0 : E) δ,
      (K r - K (g r)) * (u₀ (y₀ + R r) - u₀ (x₀ + r))) ≤
      (2 * ∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * ω (s₀ - ⟪r, e₁⟫)) +
        E_val * ∫ r in Lset \ closedBall (0 : E) δ,
          (K r - K (g r)) * (Ψ (x₀ + r) + Ψ (y₀ + R r)) := by
    have hle_on : ∀ r ∈ Lset \ closedBall (0 : E) δ,
        (K r - K (g r)) * (u₀ (y₀ + R r) - u₀ (x₀ + r)) ≤
          2 * ((K r - K (g r)) * ω (s₀ - ⟪r, e₁⟫)) +
            E_val * ((K r - K (g r)) * (Ψ (x₀ + r) + Ψ (y₀ + R r))) := fun r ⟨hrL, hrB⟩ ↦ by
      have hr_ne : r ≠ 0 := fun h0 ↦ hrB (by simpa [h0] using hδ_pos.le)
      have hker : 0 ≤ K r - K (g r) :=
        sub_nonneg.mpr (hK.antitone_norm hr_ne (norm_coupleMap_ge_of_mem_left hxy₀ hrL))
      have hdiff_nn : 0 ≤ s₀ - ⟪r, e₁⟫ := sub_nonneg.mpr (le_of_lt hrL)
      have hup := hZ_global (x₀ + r) (y₀ + R r)
      have hnorm : ‖(y₀ + R r) - (x₀ + r)‖ / 2 = s₀ - ⟪r, e₁⟫ := by
        rw [norm_half_diff_eq hxy₀ r, abs_of_nonneg hdiff_nn]
      rw [hnorm, ← oddExtension_of_nonneg φ₁ hdiff_nn] at hup
      have hmul := mul_le_mul_of_nonneg_left (show u₀ (y₀ + R r) - u₀ (x₀ + r) ≤
        2 * ω (s₀ - ⟪r, e₁⟫) + E_val * (Ψ (x₀ + r) + Ψ (y₀ + R r)) by dsimp [ω]; linarith) hker
      linarith
    have hle_int := setIntegral_mono_on hLHS_int (hRHS_φ_int.add hRHS_Ψ_int) hL_diff_meas hle_on
    dsimp only [Pi.add_apply] at hle_int
    rw [integral_add hRHS_φ_int hRHS_Ψ_int, integral_const_mul, integral_const_mul] at hle_int
    exact hle_int
  have hIφ_split : (2 * ∫ r in Bc, K r * (ω (s₀ - ⟪r, e₁⟫) - ω s₀)) =
      2 * (∫ r in Lset \ closedBall (0 : E) δ, K r * (ω (s₀ - ⟪r, e₁⟫) - ω s₀)) -
        2 * ∫ r in Lset, K (g r) * (ω (s₀ - ⟪r, e₁⟫) + ω s₀) := by
    have hB_int : IntegrableOn (fun r ↦ K r * (ω (s₀ - ⟪r, e₁⟫) - ω s₀)) Bc :=
      (hω_B_int.sub (hK_compl.mul_const _)).congr_fun
        (fun r _ ↦ by dsimp [Pi.sub_def]; ring) hB_meas.compl
    rw [setIntegral_compl_closedBall_split_LSR hxy₀ hδ_lt_s hB_int]
    have hR_eq : (∫ r in Rset, K r * (ω (s₀ - ⟪r, e₁⟫) - ω s₀)) =
        - ∫ r in Lset, K (g r) * (ω (s₀ - ⟪r, e₁⟫) + ω s₀) := by
      have hmp := g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
        (fun r ↦ K r * (ω (s₀ - ⟪r, e₁⟫) - ω s₀)) Rset
      rw [hL_pre] at hmp
      rw [← hmp, ← integral_neg]
      refine setIntegral_congr_fun hL_meas fun r hr ↦ ?_
      have hg_neg : s₀ - ⟪g r, e₁⟫ = -(s₀ - ⟪r, e₁⟫) := by
        dsimp [g, s₀, e₁]; rw [inner_coupleMap hxy₀ r]; ring
      have hodd_g : ω (s₀ - ⟪g r, e₁⟫) = -ω (s₀ - ⟪r, e₁⟫) := by
        dsimp [ω]; rw [hg_neg, oddExtension_of_neg _ (by linarith [show ⟪r, e₁⟫ < s₀ from hr]),
          oddExtension_of_nonneg _ (sub_pos.mpr hr).le, neg_neg]
      rw [hodd_g]; ring
    rw [hR_eq]; ring
  have hK_split : (∫ r in Bc, K r) =
      (∫ r in Lset \ closedBall (0 : E) δ, K r) + ∫ r in Lset, K (g r) := by
    have hmp :=
      g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding K Rset
    rw [hL_pre] at hmp
    rw [setIntegral_compl_closedBall_split_LSR hxy₀ hδ_lt_s hK_compl, ← hmp]
  have hL_split : (∫ r in Lset, K (g r) * ω (s₀ - ⟪r, e₁⟫)) =
      (∫ r in Lset \ closedBall (0 : E) δ, K (g r) * ω (s₀ - ⟪r, e₁⟫)) +
        ∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * ω (s₀ - ⟪r, e₁⟫) := by
    have hdisj : Disjoint (Lset \ closedBall (0 : E) δ) (Lset ∩ closedBall (0 : E) δ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    conv_lhs => rw [← Set.sdiff_union_inter Lset (closedBall (0 : E) δ)]
    rw [setIntegral_union hdisj (hL_meas.inter hB_meas)
      (hωg_L_int.mono_set Set.sdiff_subset) (hωg_L_int.mono_set inter_subset_left)]
  have hφ_eq : 2 * (∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * ω (s₀ - ⟪r, e₁⟫)) -
      2 * ω s₀ * (∫ r in Bc, K r) =
      2 * (∫ r in Bc, K r * (ω (s₀ - ⟪r, e₁⟫) - ω s₀)) +
        2 * ∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * ω (s₀ - ⟪r, e₁⟫) := by
    have h1 : (∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * ω (s₀ - ⟪r, e₁⟫)) =
        (∫ r in Lset \ closedBall (0 : E) δ, K r * ω (s₀ - ⟪r, e₁⟫)) -
          ∫ r in Lset \ closedBall (0 : E) δ, K (g r) * ω (s₀ - ⟪r, e₁⟫) := by
      rw [← integral_sub (hω_B_int.mono_set hL_diff_sub) (hωg_L_int.mono_set Set.sdiff_subset)]
      exact setIntegral_congr_fun hL_diff_meas fun r _ ↦ by ring
    have h2 : (∫ r in Lset \ closedBall (0 : E) δ, K r * (ω (s₀ - ⟪r, e₁⟫) - ω s₀)) =
        (∫ r in Lset \ closedBall (0 : E) δ, K r * ω (s₀ - ⟪r, e₁⟫)) -
          ω s₀ * ∫ r in Lset \ closedBall (0 : E) δ, K r := by
      rw [← integral_const_mul, ← integral_sub (hω_B_int.mono_set hL_diff_sub)
        ((hK_compl.mono_set hL_diff_sub).const_mul (ω s₀))]
      exact setIntegral_congr_fun hL_diff_meas fun r _ ↦ by ring
    have h3 : (∫ r in Lset, K (g r) * (ω (s₀ - ⟪r, e₁⟫) + ω s₀)) =
        (∫ r in Lset, K (g r) * ω (s₀ - ⟪r, e₁⟫)) + ω s₀ * ∫ r in Lset, K (g r) := by
      rw [← integral_const_mul, ← integral_add hωg_L_int (hKg_L_int.const_mul (ω s₀))]
      exact setIntegral_congr_fun hL_meas fun r _ ↦ by ring
    rw [h1, hIφ_split, h2, h3, hK_split, hL_split]; ring
  have hΨ_mono : E_val * (∫ r in Lset \ closedBall (0 : E) δ,
      (K r - K (g r)) * (Ψ (x₀ + r) + Ψ (y₀ + R r))) -
      E_val * (Ψ x₀ + Ψ y₀) * (∫ r in Bc, K r) ≤
      E_val * (truncatedNonlocalOp K Ψ y₀ δ + truncatedNonlocalOp K Ψ x₀ δ) := by
    have hle1 : (∫ r in Lset \ closedBall (0 : E) δ,
        (K r - K (g r)) * (Ψ (x₀ + r) + Ψ (y₀ + R r))) ≤
        ∫ r in Lset \ closedBall (0 : E) δ, K r * (Ψ (x₀ + r) + Ψ (y₀ + R r)) := by
      refine setIntegral_mono_on
        ((hΨ_sum_Bc.mono_set hL_diff_sub).sub (hΨg_int.mono_set Set.sdiff_subset) |>.congr_fun
          (fun r _ ↦ by dsimp [Pi.sub_def]; ring) hL_diff_meas)
        (hΨ_sum_Bc.mono_set hL_diff_sub) hL_diff_meas fun r _ ↦ ?_
      have hnn : 0 ≤ Ψ (x₀ + r) + Ψ (y₀ + R r) := by linarith [hΨ_one (x₀ + r), hΨ_one (y₀ + R r)]
      nlinarith [hK.nonneg (g r)]
    have hle2 : (∫ r in Lset \ closedBall (0 : E) δ, K r * (Ψ (x₀ + r) + Ψ (y₀ + R r))) ≤
        ∫ r in Bc, K r * (Ψ (x₀ + r) + Ψ (y₀ + R r)) :=
      setIntegral_mono_set hΨ_sum_Bc (Filter.Eventually.of_forall fun r ↦
        mul_nonneg (hK.nonneg r) (by linarith [hΨ_one (x₀ + r), hΨ_one (y₀ + R r)]))
        (Filter.Eventually.of_forall fun _ h ↦ hL_diff_sub h)
    have hIΨ_eq : (∫ r in Bc, K r * (Ψ (x₀ + r) + Ψ (y₀ + R r))) -
        (Ψ x₀ + Ψ y₀) * ∫ r in Bc, K r =
        truncatedNonlocalOp K Ψ y₀ δ + truncatedNonlocalOp K Ψ x₀ δ := by
      have hLy_Ψ : truncatedNonlocalOp K Ψ y₀ δ = ∫ r in Bc, K r * (Ψ (y₀ + R r) - Ψ y₀) := by
        have hmp := R.measurePreserving.setIntegral_preimage_emb
          R.toHomeomorph.measurableEmbedding (fun r ↦ K r * (Ψ (y₀ + r) - Ψ y₀)) Bc
        rw [hR_pre_Bc] at hmp
        rw [truncatedNonlocalOp_def]
        change (∫ r in Bc, K r * (Ψ (y₀ + r) - Ψ y₀)) = _
        rw [← hmp]
        exact setIntegral_congr_fun hB_meas.compl fun r _ ↦ by
          rw [hK.comp_linearIsometryEquiv R r]
      have hsub_y : (∫ r in Bc, K r * (Ψ (y₀ + R r) - Ψ y₀)) =
          (∫ r in Bc, K r * Ψ (y₀ + R r)) - Ψ y₀ * ∫ r in Bc, K r := by
        rw [← integral_const_mul, ← integral_sub hΨyR_int (hK_compl.const_mul (Ψ y₀))]
        exact setIntegral_congr_fun hB_meas.compl fun r _ ↦ by ring
      have hsub_x : truncatedNonlocalOp K Ψ x₀ δ =
          (∫ r in Bc, K r * Ψ (x₀ + r)) - Ψ x₀ * ∫ r in Bc, K r := by
        rw [truncatedNonlocalOp_def, ← integral_const_mul,
          ← integral_sub hΨx_int (hK_compl.const_mul (Ψ x₀))]
        exact setIntegral_congr_fun hB_meas.compl fun r _ ↦ by ring
      have hadd_Bc : (∫ r in Bc, K r * (Ψ (x₀ + r) + Ψ (y₀ + R r))) =
          (∫ r in Bc, K r * Ψ (x₀ + r)) + ∫ r in Bc, K r * Ψ (y₀ + R r) := by
        rw [← integral_add hΨx_int hΨyR_int]
        exact setIntegral_congr_fun hB_meas.compl fun r _ ↦ by ring
      rw [hLy_Ψ, hsub_y, hsub_x, hadd_Bc]; ring
    nlinarith [hE_pos, hle1, hle2, hIΨ_eq]
  have hxy_val : (∫ r in Bc, K r * (u₀ y₀ - u₀ x₀)) =
      (2 * ω s₀ + E_val * (Ψ x₀ + Ψ y₀)) * ∫ r in Bc, K r := by
    rw [integral_mul_const, show u₀ y₀ - u₀ x₀ = 2 * ω s₀ + E_val * (Ψ x₀ + Ψ y₀) by
      dsimp [ω]; rw [oddExtension_of_nonneg _ hs₀_pos.le]; dsimp [s₀]; linarith, mul_comm]
  have hid_lset :
      (∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * (u₀ (y₀ + R r) - u₀ (x₀ + r))) =
        ∫ r in Lset \ closedBall (0 : E) δ,
          (K r - K ((y₀ - x₀) + (Submodule.span ℝ {‖y₀ - x₀‖⁻¹ • (y₀ - x₀)})ᗮ.reflection r)) *
            (u₀ (y₀ + (Submodule.span ℝ {‖y₀ - x₀‖⁻¹ • (y₀ - x₀)})ᗮ.reflection r) -
              u₀ (x₀ + r)) := by
    refine setIntegral_congr_fun hL_diff_meas fun r _ ↦ ?_
    dsimp [g, R, e₁, unitDir]
    rw [coupleMap_apply]
    rfl
  have hid' : truncatedNonlocalOp K u₀ y₀ δ - truncatedNonlocalOp K u₀ x₀ δ =
      (∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * (u₀ (y₀ + R r) - u₀ (x₀ + r))) -
        (∫ r in Bc, K r * (u₀ y₀ - u₀ x₀)) + truncatedReflectionRem K u₀ x₀ y₀ δ := by
    rw [hid_lset]; exact hid
  linarith [hid', hmono_L, hφ_eq, hΨ_mono, hxy_val]

/-- Modulus of continuity preservation for principal-value nonlocal heat equations
$u_t = L_K u$ on $\mathbb{R}^{n+1} \times [0, \infty)$ under the Lévy condition. -/
theorem nonlocal_pv_modulus_of_continuity_Rn {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hK : IsRadialNonnegAntitoneSingularKernel K) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (univ ×ˢ Ici 0))
    (hu_bdd : ∀ x t, 0 ≤ t → |u x t| ≤ 1)
    (hu_c11 : ∀ t > 0, Differentiable ℝ (fun x ↦ u x t) ∧
      LocallyLipschitzOn univ (fderiv ℝ (fun x ↦ u x t)))
    (hu_pde : ∀ x, ∀ t > 0, HasDerivAt (u x) (pvNonlocalOp K (fun z ↦ u z t) x) t)
    {φ : ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0))
    (hφ_zero : ∀ t ≥ 0, φ 0 t = 0)
    (hφ_mono : ∀ t ≥ 0, StrictMonoOn (fun r ↦ φ r t) (Ici 0))
    (hφ_init : IsModulusOfContinuity (fun r ↦ φ r 0) univ (fun x ↦ u x 0))
    (hφ_c11 : ∀ t > 0, Differentiable ℝ (oddExtension (fun ξ ↦ φ ξ t)) ∧
      LocallyLipschitzOn univ (deriv (oddExtension (fun ξ ↦ φ ξ t))))
    (hφ_lim : ∀ t > 0, Tendsto (fun r ↦ oddExtension (fun ξ ↦ φ ξ t) r) atTop (𝓝 1))
    (hφ_pde : ∀ s > 0, ∀ t > 0, ∃ φ_t,
      HasDerivAt (fun τ ↦ φ s τ) φ_t t ∧
      pvNonlocalOp (reducedKernel K) (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) s ≤ φ_t)
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hΨ_cont : Continuous Ψ) (hΨ_one : ∀ x, 1 ≤ Ψ x)
    (hΨ_lim : Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) atTop)
    {K₀ : ℝ}
    (hΨ_int : ∀ x, ∀ δ > 0,
      IntegrableOn (fun r ↦ K r * (Ψ (x + r) - Ψ x)) (closedBall 0 δ)ᶜ)
    (hΨ_pv : ∀ x, ∃ v, HasPVNonlocalOp K Ψ x v ∧ v ≤ K₀) :
    ∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) univ (fun x ↦ u x t) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hφ_nonneg : ∀ t ≥ 0, ∀ r ≥ 0, 0 ≤ φ r t := fun t ht r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · exact (hφ_zero t ht).ge
    · rw [← hφ_zero t ht]; exact (hφ_mono t ht self_mem_Ici hr hpos).le
  have hφ_odd_bdd : ∀ t > 0, ∀ w, |oddExtension (fun ξ ↦ φ ξ t) w| ≤ 1 := fun t ht ↦
    oddExtension_abs_le_one_of (hφ_zero t ht.le) (hφ_mono t ht.le) (hφ_lim t ht)
  have hmain_ineq : ∀ T ≥ 0, ∀ x y : E, u y T - u x T ≤ 2 * φ (‖y - x‖ / 2) T := by
    intro T hT x_star y_star
    by_contra hnot; rw [not_le] at hnot
    let Δ : ℝ := u y_star T - u x_star T - 2 * φ (‖y_star - x_star‖ / 2) T
    have hΔ_pos : 0 < Δ := sub_pos.mpr hnot
    let C : ℝ := max (K₀ + 1) 1
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hC_gt : K₀ < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    let ε : ℝ := Δ / (2 * Real.exp (C * T) * (Ψ x_star + Ψ y_star))
    have hΨ_star_ge : 2 ≤ Ψ x_star + Ψ y_star := by linarith [hΨ_one x_star, hΨ_one y_star]
    have hε_pos : 0 < ε := div_pos hΔ_pos (by positivity)
    have hZ_star_pos : 0 < u y_star T - u x_star T - 2 * φ (‖y_star - x_star‖ / 2) T -
        ε * Real.exp (C * T) * (Ψ x_star + Ψ y_star) := by
      have hval : ε * Real.exp (C * T) * (Ψ x_star + Ψ y_star) = Δ / 2 := by
        dsimp [ε]; field_simp [(Real.exp_pos _).ne', show Ψ x_star + Ψ y_star ≠ 0 by linarith]
      dsimp [Δ] at *; linarith
    obtain ⟨x₀, y₀, t₀, ht₀_pos, _, hxy₀, hZ₀_eq, hZ_t₀_global, hg_max⟩ :=
      pv_first_contact_point hu_cont hu_bdd hφ_cont hφ_zero hφ_nonneg hφ_init
        hΨ_cont hΨ_one hΨ_lim hC_pos hε_pos hT hZ_star_pos
    let s₀ : ℝ := ‖y₀ - x₀‖ / 2
    have hs₀_pos : 0 < s₀ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm)) (by norm_num)
    let E_val : ℝ := ε * Real.exp (C * t₀)
    have hE_pos : 0 < E_val := mul_pos hε_pos (Real.exp_pos _)
    let u₀ : E → ℝ := fun z ↦ u z t₀
    have hu₀_meas : AEStronglyMeasurable u₀ volume :=
      (continuousOn_univ.mp (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨mem_univ _, ht₀_pos.le⟩)).aestronglyMeasurable
    have hu₀_bdd : ∀ z, |u₀ z| ≤ 1 := fun z ↦ hu_bdd z t₀ ht₀_pos.le
    have hu₀_c11 := hu_c11 t₀ ht₀_pos
    let uy_t : ℝ := pvNonlocalOp K u₀ y₀
    let ux_t : ℝ := pvNonlocalOp K u₀ x₀
    have huy_deriv : HasDerivAt (u y₀) uy_t t₀ := hu_pde y₀ t₀ ht₀_pos
    have hux_deriv : HasDerivAt (u x₀) ux_t t₀ := hu_pde x₀ t₀ ht₀_pos
    have huy_pv_ex :=
      hasPVNonlocalOp_of_isLocC11 hK hK_meas hK_levy hu₀_c11.1 hu₀_c11.2 hu₀_bdd y₀
    have hux_pv_ex :=
      hasPVNonlocalOp_of_isLocC11 hK hK_meas hK_levy hu₀_c11.1 hu₀_c11.2 hu₀_bdd x₀
    have huy_pv : HasPVNonlocalOp K u₀ y₀ uy_t := by
      dsimp [uy_t, u₀]; rw [huy_pv_ex.pvNonlocalOp_eq]; exact huy_pv_ex
    have hux_pv : HasPVNonlocalOp K u₀ x₀ ux_t := by
      dsimp [ux_t, u₀]; rw [hux_pv_ex.pvNonlocalOp_eq]; exact hux_pv_ex
    obtain ⟨φ_t, hφ_deriv_t, hφ_ineq⟩ := hφ_pde s₀ hs₀_pos t₀ ht₀_pos
    let ω₀ : ℝ → ℝ := oddExtension (fun ξ ↦ φ ξ t₀)
    let pv : ℝ := pvNonlocalOp (reducedKernel K) ω₀ s₀
    have hω_c11 := hφ_c11 t₀ ht₀_pos
    have hφ_pv_ex := hasPVNonlocalOp_real_of_isLocC11
      (isRadialNonnegAntitoneSingularKernel_reducedKernel hK hK_meas hK_levy)
      (measurable_reducedKernel hK_meas) (integrable_levy_reducedKernel hK.nonneg hK_meas hK_levy)
      hω_c11.1 hω_c11.2 (hφ_odd_bdd t₀ ht₀_pos) s₀
    have hφ_pv : HasPVNonlocalOp (reducedKernel K) ω₀ s₀ pv := by
      dsimp [pv, ω₀]; rw [hφ_pv_ex.pvNonlocalOp_eq]; exact hφ_pv_ex
    obtain ⟨vy_ψ, hvy_pv, hvy_le⟩ := hΨ_pv y₀
    obtain ⟨vx_ψ, hvx_pv, hvx_le⟩ := hΨ_pv x₀
    have hexp_deriv : HasDerivAt (fun t : ℝ ↦ ε * Real.exp (C * t) * (Ψ x₀ + Ψ y₀))
        (C * E_val * (Ψ x₀ + Ψ y₀)) t₀ := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (C * t)) (C * Real.exp (C * t₀)) t₀ := by
        simpa [mul_comm C (Real.exp _)] using ((hasDerivAt_id' t₀).const_mul C).exp
      simpa [E_val, mul_assoc, mul_left_comm] using (hd.const_mul ε).mul_const (Ψ x₀ + Ψ y₀)
    have hdt_nonneg : 0 ≤ uy_t - ux_t - 2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀) :=
      hg_max.hasDerivWithinAt_Iic_nonneg
        (((huy_deriv.sub hux_deriv).sub (hφ_deriv_t.const_mul 2)).sub hexp_deriv).hasDerivWithinAt
    have hA_bound := pv_modulus_A_bound hK hK_meas hK_levy hu₀_meas hu₀_bdd
      hω_c11.1.continuous (hφ_odd_bdd t₀ ht₀_pos) hΨ_one hΨ_int hxy₀ hE_pos
      hZ₀_eq hZ_t₀_global (φ_t := φ_t) (C := C)
    have hA_tend : Tendsto (fun δ ↦ truncatedNonlocalOp K u₀ y₀ δ - truncatedNonlocalOp K u₀ x₀ δ -
        2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀)) (𝓝[>] 0)
        (𝓝 (uy_t - ux_t - 2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀))) :=
      (((huy_pv.sub hux_pv).sub tendsto_const_nhds).sub tendsto_const_nhds)
    have hIφ_tend : Tendsto (fun δ ↦ 2 * ∫ r in (closedBall (0 : E) δ)ᶜ,
        K r * (ω₀ (s₀ - ⟪r, unitDir x₀ y₀⟫) - ω₀ s₀)) (𝓝[>] 0) (𝓝 (2 * pv)) :=
      (pvNonlocalOp_eq_reducedKernel_of_isLocC11 hK hK_meas hK_levy (unitDir_norm hxy₀)
        hω_c11.1 hω_c11.2 (hφ_odd_bdd t₀ ht₀_pos) hφ_pv).const_mul 2
    have hIΨ_tend : Tendsto (fun δ ↦ E_val * (truncatedNonlocalOp K Ψ y₀ δ +
        truncatedNonlocalOp K Ψ x₀ δ)) (𝓝[>] 0) (𝓝 (E_val * (vy_ψ + vx_ψ))) :=
      (hvy_pv.add hvx_pv).const_mul E_val
    have hRem_tend := truncated_reflection_remainder_tendsto_zero hK hK_meas.aestronglyMeasurable
      hu₀_meas hu₀_bdd hxy₀
    have hJ_tend := pv_modulus_J_phi_tendsto hK (hφ_odd_bdd t₀ ht₀_pos) hxy₀
    have hRHS_tend : Tendsto (fun δ ↦
        2 * (∫ r in (closedBall (0 : E) δ)ᶜ, K r * (ω₀ (s₀ - ⟪r, unitDir x₀ y₀⟫) - ω₀ s₀)) +
        E_val * (truncatedNonlocalOp K Ψ y₀ δ + truncatedNonlocalOp K Ψ x₀ δ) -
        2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀) +
        truncatedReflectionRem K u₀ x₀ y₀ δ +
        2 * ∫ r in {r | ⟪r, unitDir x₀ y₀⟫ < s₀} ∩ closedBall (0 : E) δ,
          K (coupleMap x₀ y₀ r) * ω₀ (s₀ - ⟪r, unitDir x₀ y₀⟫))
        (𝓝[>] 0)
        (𝓝 (2 * pv + E_val * (vy_ψ + vx_ψ) - 2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀) + 0 + 0)) :=
      ((((hIφ_tend.add hIΨ_tend).sub tendsto_const_nhds).sub tendsto_const_nhds).add hRem_tend).add
        hJ_tend
    have h_lim_le := le_of_tendsto_of_tendsto hA_tend hRHS_tend hA_bound
    have hΨ_sum_ge : 2 ≤ Ψ x₀ + Ψ y₀ := by linarith [hΨ_one x₀, hΨ_one y₀]
    have hE_vy_vx : E_val * (vy_ψ + vx_ψ) ≤ 2 * E_val * K₀ := by nlinarith [hE_pos, hvy_le, hvx_le]
    have hC_ge_2 : 2 * C * E_val ≤ C * E_val * (Ψ x₀ + Ψ y₀) := by
      nlinarith [mul_pos hC_pos hE_pos, hΨ_sum_ge]
    have hK_lt_C : 2 * E_val * K₀ < 2 * C * E_val := by nlinarith [hE_pos, hC_gt]
    linarith
  intro t ht
  rw [isModulusOfContinuity_iff]
  refine ⟨(hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hr ↦ ⟨hr, ht⟩).continuousWithinAt self_mem_Ici, hφ_zero t ht, hφ_nonneg t ht,
    fun x _ y _ ↦ abs_sub_le_iff.mpr ⟨hmain_ineq t ht x y,
      by simpa [norm_sub_rev] using hmain_ineq t ht y x⟩⟩

end PVModulusRn

section FractionalKernel

/-- Fractional Laplacian singular kernel
$K_{n, s}(r) = C_{n, s} |r|^{-n - 2s}$ on $\mathbb{R}^{n+1}$. -/
@[expose] def fracKernel (n : ℕ) (s : ℝ) (r : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  MeasureTheory.fractionalKernelConst (n + 1) (2 * s) * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))

/-- Definitional expansion of `fracKernel`. -/
theorem fracKernel_def (n : ℕ) (s : ℝ) (r : EuclideanSpace ℝ (Fin (n + 1))) :
    fracKernel n s r =
      MeasureTheory.fractionalKernelConst (n + 1) (2 * s) *
        ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) := rfl

theorem isRadialNonnegAntitoneSingularKernel_fracKernel {n : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    IsRadialNonnegAntitoneSingularKernel (fracKernel n s) := by
  have hc : 0 < MeasureTheory.fractionalKernelConst (n + 1) (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos (n + 1) (by linarith) (by linarith)
  refine ⟨fun r ↦ mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg r) _),
    fun r ↦ by simp [fracKernel_def, norm_neg], fun r₁ r₂ hr₁ hnorm ↦ ?_⟩
  rw [fracKernel_def, fracKernel_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hr₁) hnorm
    (by linarith : -((n + 1 : ℝ) + 2 * s) ≤ 0)) hc.le

theorem measurable_fracKernel (n : ℕ) (s : ℝ) : Measurable (fracKernel n s) :=
  (continuous_norm.measurable.pow_const _).const_mul _

theorem integrable_levy_fracKernel {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦ min 1 (‖r‖ ^ 2) * fracKernel n s r) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let c : ℝ := MeasureTheory.fractionalKernelConst (n + 1) (2 * s)
  have hc : 0 < c := MeasureTheory.fractionalKernelConst_pos (n + 1) (by linarith) (by linarith)
  have hmeas : Measurable (fun r : E ↦ min 1 (‖r‖ ^ 2) * fracKernel n s r) :=
    (measurable_const.min (continuous_norm.measurable.pow_const 2)).mul (measurable_fracKernel n s)
  have hball : IntegrableOn (fun r : E ↦ min 1 (‖r‖ ^ 2) * fracKernel n s r)
      (closedBall (0 : E) 1) := by
    have hpow_ball : IntegrableOn (fun r : E ↦ ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s)))
        (ball (0 : E) 2) :=
      TauCeti.integrableOn_norm_rpow_ball (by
        dsimp [E]; rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    refine Integrable.mono'
      ((hpow_ball.mono_set (closedBall_subset_ball (by norm_num))).const_mul c)
      hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with r hr
    have hhr : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hnn : 0 ≤ min 1 (‖r‖ ^ 2) * fracKernel n s r :=
      mul_nonneg (le_min zero_le_one (sq_nonneg _)) (mul_nonneg hc.le (Real.rpow_nonneg hhr.le _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, fracKernel_def]
    calc min 1 (‖r‖ ^ 2) * (c * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)))
        ≤ ‖r‖ ^ 2 * (c * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))) := by gcongr; exact min_le_right _ _
      _ = c * (‖r‖ ^ (2 : ℝ) * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))) := by rw [Real.rpow_two]; ring
      _ = c * ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s)) := by rw [← Real.rpow_add hhr, sub_eq_add_neg]
  have hcompl : IntegrableOn (fun r : E ↦ min 1 (‖r‖ ^ 2) * fracKernel n s r)
      (closedBall (0 : E) 1)ᶜ := by
    have hpow_compl : IntegrableOn (fun r : E ↦ ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)))
        (closedBall (0 : E) 1)ᶜ :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff one_pos).mpr
        (by dsimp [E]; rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    refine Integrable.mono' (hpow_compl.const_mul c) hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards with r
    have hnn : 0 ≤ min 1 (‖r‖ ^ 2) * fracKernel n s r :=
      mul_nonneg (le_min zero_le_one (sq_nonneg _))
        (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg r) _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, fracKernel_def]
    calc min 1 (‖r‖ ^ 2) * (c * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)))
        ≤ 1 * (c * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))) := by gcongr; exact min_le_left _ _
      _ = c * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) := one_mul _
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1)]
  exact hball.union hcompl

theorem integrable_symmDiff_fracKernel_of_isLocC11 {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu_diff : Differentiable ℝ u)
    (hu_lip : LocallyLipschitzOn univ (fderiv ℝ u)) {M : ℝ} (hu_bdd : ∀ z, |u z| ≤ M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      fracKernel n s r * (u (x + r) + u (x - r) - 2 * u x)) :=
  integrable_symmDiff_of_isLocC11 (isRadialNonnegAntitoneSingularKernel_fracKernel hs0 hs1)
    (measurable_fracKernel n s) (integrable_levy_fracKernel hs0 hs1) hu_diff hu_lip hu_bdd x

/-- Symmetric second-difference principal-value representation of `fracKernel n s` for
bounded $C^{1,1}_{\mathrm{loc}}$ functions. -/
theorem hasPVNonlocalOp_fracKernel_eq_symmetric {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu_diff : Differentiable ℝ u)
    (hu_lip : LocallyLipschitzOn univ (fderiv ℝ u)) {M : ℝ} (hu_bdd : ∀ z, |u z| ≤ M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasPVNonlocalOp (fracKernel n s) u x
      ((1 / 2 : ℝ) * ∫ r : EuclideanSpace ℝ (Fin (n + 1)),
        fracKernel n s r * (u (x + r) + u (x - r) - 2 * u x)) :=
  hasPVNonlocalOp_of_isLocC11 (isRadialNonnegAntitoneSingularKernel_fracKernel hs0 hs1)
    (measurable_fracKernel n s) (integrable_levy_fracKernel hs0 hs1) hu_diff hu_lip hu_bdd x

/-- Evaluation of `pvNonlocalOp (fracKernel n s) u x` as a symmetric second-difference integral
for bounded $C^{1,1}_{\mathrm{loc}}$ functions. -/
theorem pvNonlocalOp_fracKernel_eq_symmetric {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu_diff : Differentiable ℝ u)
    (hu_lip : LocallyLipschitzOn univ (fderiv ℝ u)) {M : ℝ} (hu_bdd : ∀ z, |u z| ≤ M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    pvNonlocalOp (fracKernel n s) u x =
      (1 / 2 : ℝ) * ∫ r : EuclideanSpace ℝ (Fin (n + 1)),
        fracKernel n s r * (u (x + r) + u (x - r) - 2 * u x) :=
  (hasPVNonlocalOp_fracKernel_eq_symmetric hs0 hs1 hu_diff hu_lip hu_bdd x).pvNonlocalOp_eq

end FractionalKernel

end Papers.arxiv_2507_19023
