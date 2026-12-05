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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2507_19023.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Truncated Coupling-by-Reflection Identity and Lévy-Kernel Projection

Formalizes Lemma `\label{lem:truncated_reflection}`, the Lévy-condition integrability and
one-dimensional principal-value projection lemmas, and symmetric principal-value representations for
bounded $C^{1,1}_{\mathrm{loc}}$ functions in Section 2.2 of Andrews and Chen, *Modulus of
continuity for solutions of non-local heat equations* (`arXiv:2507.19023`).

## Main declarations

* `Papers.arxiv_2507_19023.truncatedReflectionRem`,
  `Papers.arxiv_2507_19023.truncatedReflectionRem_def`,
  `Papers.arxiv_2507_19023.truncated_reflection_identity`,
  `Papers.arxiv_2507_19023.truncated_reflection_remainder_tendsto_zero`: Lemma
  `\label{lem:truncated_reflection}`.
* `Papers.arxiv_2507_19023.integrableOn_compl_closedBall_of_levy`,
  `Papers.arxiv_2507_19023.integrable_reducedKernel_slice_of_levy`,
  `Papers.arxiv_2507_19023.measurable_reducedKernel`,
  `Papers.arxiv_2507_19023.isRadialNonnegAntitoneSingularKernel_reducedKernel`,
  `Papers.arxiv_2507_19023.integrable_levy_reducedKernel`,
  `Papers.arxiv_2507_19023.pvNonlocalOp_eq_reducedKernel_of_isLocC11`: Lévy-condition
  integrability and 1D principal-value projection for $C^{1,1}_{\mathrm{loc}}$ functions.
* `Papers.arxiv_2507_19023.integrable_symmDiff_of_isLocC11`,
  `Papers.arxiv_2507_19023.hasPVNonlocalOp_of_isLocC11`,
  `Papers.arxiv_2507_19023.hasPVNonlocalOp_real_of_isLocC11`: symmetric second-difference
  integrability and principal-value existence for bounded $C^{1,1}_{\mathrm{loc}}$ functions.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology

section TruncatedReflection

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

/-- Small-ball reflection remainder $\mathcal R_\delta(K, u, x, y)$ arising in the truncated
coupling-by-reflection identity. -/
@[expose] def truncatedReflectionRem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K u : E → ℝ) (x y : E) (δ : ℝ) : ℝ :=
  - ∫ r in {r : E | ⟪r, ‖y - x‖⁻¹ • (y - x)⟫ < ‖y - x‖ / 2} ∩ closedBall (0 : E) δ,
      K ((y - x) + (Submodule.span ℝ {‖y - x‖⁻¹ • (y - x)})ᗮ.reflection r) *
        (u (y + (Submodule.span ℝ {‖y - x‖⁻¹ • (y - x)})ᗮ.reflection r) - u (x + r))

/-- Definitional expansion of `truncatedReflectionRem`. -/
theorem truncatedReflectionRem_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K u : E → ℝ) (x y : E) (δ : ℝ) :
    truncatedReflectionRem K u x y δ =
      - ∫ r in {r : E | ⟪r, ‖y - x‖⁻¹ • (y - x)⟫ < ‖y - x‖ / 2} ∩ closedBall (0 : E) δ,
          K ((y - x) + (Submodule.span ℝ {‖y - x‖⁻¹ • (y - x)})ᗮ.reflection r) *
            (u (y + (Submodule.span ℝ {‖y - x‖⁻¹ • (y - x)})ᗮ.reflection r) - u (x + r)) := rfl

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

/-- Truncated coupling-by-reflection identity for a radially
symmetric, nonnegative, nonincreasing singular kernel `K` and a function `u` with integrable
outer-ball increments. -/
theorem truncated_reflection_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K u : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K)
    {x y : E} (hxy : x ≠ y) {δ : ℝ} (_ : 0 < δ) (hδ_lt : δ < ‖y - x‖ / 2)
    (hux_int : IntegrableOn (fun r ↦ K r * (u (x + r) - u x)) (closedBall (0 : E) δ)ᶜ)
    (huy_int : IntegrableOn (fun r ↦ K r * (u (y + r) - u y)) (closedBall (0 : E) δ)ᶜ)
    (hK_int : IntegrableOn K (closedBall (0 : E) δ)ᶜ) :
    truncatedNonlocalOp K u y δ - truncatedNonlocalOp K u x δ =
      (∫ r in {r : E | ⟪r, ‖y - x‖⁻¹ • (y - x)⟫ < ‖y - x‖ / 2} \ closedBall (0 : E) δ,
        (K r - K ((y - x) + (Submodule.span ℝ {‖y - x‖⁻¹ • (y - x)})ᗮ.reflection r)) *
          (u (y + (Submodule.span ℝ {‖y - x‖⁻¹ • (y - x)})ᗮ.reflection r) - u (x + r))) -
      (∫ r in (closedBall (0 : E) δ)ᶜ, K r * (u y - u x)) +
      truncatedReflectionRem K u x y δ := by
  let e₁ : E := unitDir x y
  let R : E ≃ₗᵢ[ℝ] E := orthoReflect e₁
  let g : E ≃ᵃⁱ[ℝ] E := coupleMap x y
  let Lset : Set E := {r | ⟪r, e₁⟫ < ‖y - x‖ / 2}
  let Rset : Set E := {r | ‖y - x‖ / 2 < ⟪r, e₁⟫}
  let Bc : Set E := (closedBall (0 : E) δ)ᶜ
  have hL_meas : MeasurableSet Lset :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hB_meas : MeasurableSet (closedBall (0 : E) δ) := isClosed_closedBall.measurableSet
  have hR_pre_Bc : R ⁻¹' Bc = Bc := by ext r; simp [Bc, mem_closedBall, dist_zero_right]
  have hLy : truncatedNonlocalOp K u y δ = ∫ r in Bc, K r * (u (y + R r) - u y) := by
    have hmp := R.measurePreserving.setIntegral_preimage_emb
      R.toHomeomorph.measurableEmbedding (fun r ↦ K r * (u (y + r) - u y)) Bc
    rw [hR_pre_Bc] at hmp
    rw [truncatedNonlocalOp_def]
    change (∫ r in Bc, K r * (u (y + r) - u y)) = _
    rw [← hmp]
    exact setIntegral_congr_fun hB_meas.compl fun r _ ↦ by rw [hK.comp_linearIsometryEquiv R r]
  let F : E → ℝ := fun r ↦ u (y + R r) - u (x + r)
  have hint_uy : IntegrableOn (fun r ↦ K r * (u (y + R r) - u y)) Bc := by
    have h := (R.measurePreserving.integrableOn_comp_preimage
      R.toHomeomorph.measurableEmbedding).mpr huy_int
    rw [hR_pre_Bc] at h
    exact h.congr_fun (fun r _ ↦ by
      dsimp [Function.comp_apply]; rw [hK.comp_linearIsometryEquiv R r]) hB_meas.compl
  have hint_ux : IntegrableOn (fun r ↦ K r * (u (x + r) - u x)) Bc := hux_int
  have hint_KF : IntegrableOn (fun r ↦ K r * F r) Bc :=
    ((hint_uy.sub hint_ux).add (hK_int.mul_const (u y - u x))).congr_fun
      (fun r _ ↦ by dsimp [Pi.add_def, Pi.sub_def, F]; ring) hB_meas.compl
  have hsub_eq : truncatedNonlocalOp K u y δ - truncatedNonlocalOp K u x δ =
      (∫ r in Bc, K r * F r) - ∫ r in Bc, K r * (u y - u x) := by
    rw [hLy, truncatedNonlocalOp_def]
    change (∫ r in Bc, K r * (u (y + R r) - u y)) -
        (∫ r in Bc, K r * (u (x + r) - u x)) = _
    rw [← integral_sub hint_uy hint_ux, ← integral_sub hint_KF (hK_int.mul_const _)]
    exact setIntegral_congr_fun hB_meas.compl fun r _ ↦ by dsimp [F]; ring
  have hL_pre : g ⁻¹' Rset = Lset := coupleMap_preimage_right hxy
  have hFg : ∀ r, F (g r) = -F r := fun r ↦ by
    dsimp [F]; rw [← x_add_eq_y_add_orthoReflect_coupleMap hxy r, ← y_add_orthoReflect_eq]; ring
  have hR_eq : (∫ r in Rset, K r * F r) = - ∫ r in Lset, K (g r) * F r := by
    have hmp := g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
      (fun r ↦ K r * F r) Rset
    rw [hL_pre] at hmp
    rw [← hmp, ← integral_neg]
    exact setIntegral_congr_fun hL_meas fun r _ ↦ by rw [hFg r]; ring
  have hint_KgF_L : IntegrableOn (fun r ↦ K (g r) * F r) Lset := by
    have hR_sub : Rset ⊆ Bc := fun r hr ↦ mem_compl_closedBall_of_half_lt hxy hδ_lt hr.le
    have hg_int : IntegrableOn (fun r ↦ K (g r) * F (g r)) Lset := by
      rw [← hL_pre]
      exact (g.measurePreserving.integrableOn_comp_preimage g.toHomeomorph.measurableEmbedding).mpr
        (hint_KF.mono_set hR_sub)
    refine (hg_int.neg).congr_fun (fun r _ ↦ ?_) hL_meas
    dsimp [Pi.neg_apply]; rw [hFg r]; ring
  have hsplit_L : (∫ r in Lset, K (g r) * F r) =
      (∫ r in Lset \ closedBall (0 : E) δ, K (g r) * F r) +
        ∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * F r := by
    have hdisj : Disjoint (Lset \ closedBall (0 : E) δ) (Lset ∩ closedBall (0 : E) δ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    conv_lhs => rw [← Set.sdiff_union_inter Lset (closedBall (0 : E) δ)]
    rw [setIntegral_union hdisj (hL_meas.inter hB_meas)
      (hint_KgF_L.mono_set Set.sdiff_subset) (hint_KgF_L.mono_set inter_subset_left)]
  have hcombine : (∫ r in Lset \ closedBall (0 : E) δ, K r * F r) -
      (∫ r in Lset \ closedBall (0 : E) δ, K (g r) * F r) =
      ∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * F r := by
    rw [← integral_sub (hint_KF.mono_set (Set.sdiff_subset_compl _ _))
      (hint_KgF_L.mono_set Set.sdiff_subset)]
    exact setIntegral_congr_fun (hL_meas.diff hB_meas) fun r _ ↦ by ring
  have hrem_eq : truncatedReflectionRem K u x y δ =
      - ∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * F r := by
    rw [truncatedReflectionRem_def]; congr 1
    exact setIntegral_congr_fun (hL_meas.inter hB_meas) fun r _ ↦ by rw [coupleMap_apply]; rfl
  have hid_lset : (∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * F r) =
      ∫ r in Lset \ closedBall (0 : E) δ, (K r - K ((y - x) + R r)) * F r :=
    setIntegral_congr_fun (hL_meas.diff hB_meas) fun r _ ↦ by dsimp [g]; rw [coupleMap_apply]
  have hid_main :
      (∫ r in Lset \ closedBall (0 : E) δ, (K r - K (g r)) * F r) -
          (∫ r in Bc, K r * (u y - u x)) + truncatedReflectionRem K u x y δ =
        ((∫ r in Lset \ closedBall (0 : E) δ, K r * F r) + ∫ r in Rset, K r * F r) -
          (∫ r in Bc, K r * (u y - u x)) := by
    rw [hR_eq, hsplit_L, hrem_eq, ← hcombine]; ring
  rw [hid_lset] at hid_main
  change truncatedNonlocalOp K u y δ - truncatedNonlocalOp K u x δ =
    (∫ r in Lset \ closedBall (0 : E) δ, (K r - K ((y - x) + R r)) * F r) -
      (∫ r in Bc, K r * (u y - u x)) + truncatedReflectionRem K u x y δ
  rw [hid_main, hsub_eq]
  congr 1
  exact setIntegral_compl_closedBall_split_LSR hxy hδ_lt hint_KF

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

/-- The small-ball reflection remainder $\mathcal R_\delta(K, u, x, y) \to 0$ as
$\delta \downarrow 0$ whenever $u$ is bounded. -/
theorem truncated_reflection_remainder_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K u : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K)
    (_ : AEStronglyMeasurable K volume) (_ : AEStronglyMeasurable u volume)
    {M : ℝ} (hu_bdd : ∀ z, |u z| ≤ M) {x y : E} (hxy : x ≠ y) :
    Tendsto (truncatedReflectionRem K u x y) (𝓝[>] 0) (𝓝 0) := by
  have hnt : Nontrivial E := ⟨x, y, hxy⟩
  let e₁ : E := unitDir x y
  let R : E ≃ₗᵢ[ℝ] E := orthoReflect e₁
  let g : E ≃ᵃⁱ[ℝ] E := coupleMap x y
  let s : ℝ := ‖y - x‖ / 2
  have hs_pos : 0 < s := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)) (by norm_num)
  let Lset : Set E := {r | ⟪r, e₁⟫ < s}
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hu_bdd 0)
  have hse_ne : s • e₁ ≠ 0 := smul_ne_zero hs_pos.ne' (unitDir_ne_zero hxy)
  have hse_norm : ‖s • e₁‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, unitDir_norm hxy, mul_one]
  let C : ℝ := 2 * M * K (s • e₁)
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hM_nn) (hK.nonneg _)
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |truncatedReflectionRem K u x y δ| ≤ C * volume.real (closedBall (0 : E) δ) := by
    filter_upwards [Ioo_mem_nhdsGT hs_pos] with δ hδ
    have hball_fin : volume (Lset ∩ closedBall (0 : E) δ) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt
        (measure_closedBall_lt_top (x := (0 : E)) (r := δ))
    have hnorm_le : ∀ r ∈ Lset ∩ closedBall (0 : E) δ,
        ‖K (g r) * (u (y + R r) - u (x + r))‖ ≤ C := fun r hr ↦ by
      have hrB : ‖r‖ ≤ δ := by simpa [mem_closedBall, dist_zero_right] using hr.2
      have hgr_ge : s ≤ ‖g r‖ := by
        have hsub := norm_coupleMap_ge_sub x y r
        have h2s : ‖y - x‖ = 2 * s := by dsimp [s]; ring
        linarith [hδ.2]
      have hK_le : K (g r) ≤ K (s • e₁) := hK.antitone_norm hse_ne (hse_norm.symm ▸ hgr_ge)
      have hu_diff : |u (y + R r) - u (x + r)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hu_bdd (y + R r), hu_bdd (x + r)])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
      nlinarith [hK.nonneg (g r), hM_nn]
    have heq_rem : |truncatedReflectionRem K u x y δ| =
        ‖∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * (u (y + R r) - u (x + r))‖ := by
      rw [truncatedReflectionRem_def, abs_neg, ← Real.norm_eq_abs]; congr 1
      refine setIntegral_congr_fun ((isOpen_lt (continuous_id.inner continuous_const)
        continuous_const).measurableSet.inter isClosed_closedBall.measurableSet) fun r _ ↦ ?_
      rw [coupleMap_apply]; rfl
    rw [heq_rem]
    calc ‖∫ r in Lset ∩ closedBall (0 : E) δ, K (g r) * (u (y + R r) - u (x + r))‖
        ≤ C * volume.real (Lset ∩ closedBall (0 : E) δ) :=
          norm_setIntegral_le_of_norm_le_const hball_fin hnorm_le
      _ ≤ C * volume.real (closedBall (0 : E) δ) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_closedBall_lt_top (x := (0 : E)) (r := δ)).ne
              (measure_mono inter_subset_right)) hC_nn
  exact squeeze_zero_norm' (by simpa using hbound) (tendsto_closedBall_volume_real_zero C)

end TruncatedReflection

section LevyAndProjection

private lemma setIntegral_eq_zero_of_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} (hD_symm : ∀ r, -r ∈ D ↔ r ∈ D) {f : E → ℝ} (hf_odd : ∀ r, f (-r) = -f r) :
    (∫ r in D, f r) = 0 := by
  let negMap : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hpre : negMap ⁻¹' D = D := by ext r; exact hD_symm r
  have h1 := negMap.measurePreserving.setIntegral_preimage_emb
    negMap.toHomeomorph.measurableEmbedding f D
  rw [hpre] at h1
  have hcomp : (∫ r in D, f r) = - ∫ r in D, f r := by
    conv_lhs => rw [← h1]
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by simp [negMap, hf_odd r])
  linarith

private lemma setIntegral_compl_closedBall_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : E → ℝ} (hK_neg : ∀ r, K (-r) = K r) (f : E → ℝ) (δ : ℝ) :
    (∫ r in (closedBall (0 : E) δ)ᶜ, K r * f r) =
      ∫ r in (closedBall (0 : E) δ)ᶜ, K r * f (-r) := by
  let negMap : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hpre : negMap ⁻¹' (closedBall (0 : E) δ)ᶜ = (closedBall (0 : E) δ)ᶜ := by
    ext r; simp [negMap, mem_closedBall, dist_zero_right]
  have h1 := negMap.measurePreserving.setIntegral_preimage_emb
    negMap.toHomeomorph.measurableEmbedding (fun r ↦ K r * f r) (closedBall (0 : E) δ)ᶜ
  rw [hpre] at h1; rw [← h1]
  exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun r _ ↦ by
    simp [negMap, hK_neg r]

/-- A nonnegative measurable kernel satisfying the Lévy condition is integrable on the complement
of every positive-radius closed ball around the origin. -/
theorem integrableOn_compl_closedBall_of_levy {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [OpensMeasurableSpace E]
    {K : E → ℝ} (hK_nn : ∀ r, 0 ≤ K r) (hK_meas : AEStronglyMeasurable K volume)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r)) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn K (closedBall (0 : E) δ)ᶜ := by
  let c : ℝ := min 1 (δ ^ 2)
  have hc_pos : 0 < c := lt_min one_pos (sq_pos_of_pos hδ)
  refine Integrable.mono' ((hK_levy.integrableOn (s := (closedBall (0 : E) δ)ᶜ)).const_mul c⁻¹)
    hK_meas.restrict ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with r hr
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hr
  have hmul : c * K r ≤ min 1 (‖r‖ ^ 2) * K r :=
    mul_le_mul_of_nonneg_right (min_le_min le_rfl (by nlinarith)) (hK_nn r)
  rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn r)]
  calc K r = c⁻¹ * (c * K r) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ * (min 1 (‖r‖ ^ 2) * K r) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)

private def prodToEuclid {n : ℕ} :
    ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))

private lemma prodToEuclid_apply {n : ℕ} (wp : ℝ × EuclideanSpace ℝ (Fin n)) :
    prodToEuclid wp = WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) wp.1 fun i ↦ wp.2 i) := by
  change MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        (wp.1, fun i ↦ wp.2 i)) = _
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]; rfl

private lemma norm_sq_prodToEuclid {n : ℕ} (wp : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖prodToEuclid wp‖ ^ 2 = wp.1 ^ 2 + ‖wp.2‖ ^ 2 := by
  rw [prodToEuclid_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]
  simp

private lemma prodToEuclid_ne_zero_of_fst_ne {n : ℕ} {w : ℝ} (hw : w ≠ 0)
    (p : EuclideanSpace ℝ (Fin n)) : prodToEuclid (w, p) ≠ 0 := fun h0 ↦ by
  have hsq : ‖prodToEuclid (w, p)‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  rw [norm_sq_prodToEuclid] at hsq
  exact hw (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w, sq_nonneg ‖p‖]))

private lemma measurePreserving_prodToEuclid (n : ℕ) :
    MeasurePreserving (prodToEuclid (n := n)) (volume.prod volume) volume :=
  (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n + 1))).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm)).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)))

private lemma fin_succ_orthonormal {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let he₁_ne : e₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₁; norm_num at he₁
    let bOrth := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n he₁_ne
    Orthonormal ℝ (Fin.cons e₁ (fun i : Fin n ↦ (bOrth i : EuclideanSpace ℝ (Fin (n + 1))))) := by
  intro _ he₁_ne bOrth; rw [orthonormal_iff_ite]; intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [he₁]
  · simp only [Fin.cons_zero, Fin.cons_succ]
    rw [ite_eq_right_iff.mpr fun h ↦ ((Fin.succ_ne_zero j').symm h).elim]
    exact (bOrth j').2 e₁ (Submodule.mem_span_singleton_self e₁)
  · simp only [Fin.cons_succ, Fin.cons_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ (Fin.succ_ne_zero i' h).elim, real_inner_comm]
    exact (bOrth i').2 e₁ (Submodule.mem_span_singleton_self e₁)
  · simp only [Fin.cons_succ, Fin.succ_inj]
    change ⟪(bOrth i' : EuclideanSpace ℝ (Fin (n + 1))),
      (bOrth j' : EuclideanSpace ℝ (Fin (n + 1)))⟫ = if i' = j' then 1 else 0
    simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp bOrth.orthonormal i' j'

private def orthonormalBasisWithFirst {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1) :
    OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let he₁_ne : e₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₁; norm_num at he₁
  let bOrth := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n he₁_ne
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.cons e₁ (fun i : Fin n ↦ (bOrth i : EuclideanSpace ℝ (Fin (n + 1))))
  have hon : Orthonormal ℝ v := fin_succ_orthonormal he₁
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  OrthonormalBasis.mk hon hsp

private def coordProdEquiv {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1) :
    ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  (prodToEuclid (n := n)).trans ((orthonormalBasisWithFirst he₁).repr.symm.toMeasurableEquiv)

private lemma measurePreserving_coordProdEquiv {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1) :
    MeasurePreserving (coordProdEquiv he₁) (volume.prod volume) volume :=
  ((orthonormalBasisWithFirst he₁).measurePreserving_repr_symm).comp
    (measurePreserving_prodToEuclid n)

private lemma norm_coordProdEquiv {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    (wp : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖coordProdEquiv he₁ wp‖ = ‖prodToEuclid wp‖ := by
  simp only [coordProdEquiv, MeasurableEquiv.trans_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv, LinearIsometryEquiv.norm_map]

private lemma inner_coordProdEquiv {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    (wp : ℝ × EuclideanSpace ℝ (Fin n)) :
    ⟪coordProdEquiv he₁ wp, e₁⟫ = wp.1 := by
  simp only [coordProdEquiv, MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv]
  have h0 : ⟪(orthonormalBasisWithFirst he₁).repr.symm (prodToEuclid wp),
      orthonormalBasisWithFirst he₁ 0⟫ = wp.1 := by
    rw [real_inner_comm, ← OrthonormalBasis.repr_apply_apply,
      LinearIsometryEquiv.apply_symm_apply, prodToEuclid_apply]; rfl
  simpa [orthonormalBasisWithFirst, OrthonormalBasis.coe_mk] using h0

/-- For any nonzero $w \neq 0$, the cross-sectional slice $p \mapsto K(w, p)$ of a radial
nonnegative nonincreasing Lévy kernel is integrable on $\mathbb{R}^n$. -/
theorem integrable_reducedKernel_slice_of_levy {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hK : IsRadialNonnegAntitoneSingularKernel K) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r)) {w : ℝ} (hw : w ≠ 0) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      K (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i))) := by
  let δ : ℝ := |w| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hw)
  have hK_compl : IntegrableOn K (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ :=
    integrableOn_compl_closedBall_of_levy hK.nonneg hK_meas.aestronglyMeasurable hK_levy hδ
  have hmap : Ioo (|w| / 2) |w| ×ˢ univ ⊆
      prodToEuclid ⁻¹' (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ := by
    intro ⟨u, p⟩ ⟨hu, _⟩
    simp only [mem_preimage, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    have hu_pos : δ < u := hu.1
    have hsq : δ ^ 2 < ‖prodToEuclid (u, p)‖ ^ 2 := by
      rw [norm_sq_prodToEuclid]; have : δ ^ 2 < u ^ 2 := by nlinarith
      linarith [sq_nonneg ‖p‖]
    nlinarith [norm_nonneg (prodToEuclid (u, p)), hδ]
  have hslab_int : IntegrableOn (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦ K (prodToEuclid wp))
      (Ioo (|w| / 2) |w| ×ˢ univ) (volume.prod volume) :=
    (((measurePreserving_prodToEuclid n).integrableOn_comp_preimage
      prodToEuclid.measurableEmbedding).mpr hK_compl).mono_set hmap
  have hslab_prod : ∀ᵐ u ∂volume.restrict (Ioo (|w| / 2) |w|),
      Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦ K (prodToEuclid (u, p))) volume := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hslab_int
    exact hslab_int.prod_right_ae.mono fun u hu ↦ by simpa [Measure.restrict_univ] using hu
  have hmem : ∃ u ∈ Ioo (|w| / 2) |w|,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦ K (prodToEuclid (u, p))) volume := by
    by_contra! hno
    have hfalse : ∀ᵐ u ∂volume.restrict (Ioo (|w| / 2) |w|), False := by
      filter_upwards [hslab_prod, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
      exact hno u hu_mem hu
    have hzero : volume (Ioo (|w| / 2) |w|) = 0 := by
      simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
    linarith [abs_pos.mpr hw]
  obtain ⟨u, hu_mem, hu_int⟩ := hmem
  have hmeas_w : Measurable (fun p : EuclideanSpace ℝ (Fin n) ↦ K (prodToEuclid (w, p))) :=
    hK_meas.comp (prodToEuclid.measurable.comp (measurable_const.prodMk measurable_id))
  refine (Integrable.mono' hu_int hmeas_w.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  · have hnorm_le : ‖prodToEuclid (u, p)‖ ≤ ‖prodToEuclid (w, p)‖ := by
      have hsq : ‖prodToEuclid (u, p)‖ ^ 2 ≤ ‖prodToEuclid (w, p)‖ ^ 2 := by
        rw [norm_sq_prodToEuclid, norm_sq_prodToEuclid]
        have hu2 : u ^ 2 ≤ w ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (lt_trans hδ hu_mem.1)]; exact hu_mem.2.le)
        linarith
      nlinarith [norm_nonneg (prodToEuclid (u, p)), norm_nonneg (prodToEuclid (w, p))]
    rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _)]
    exact hK.antitone_norm (prodToEuclid_ne_zero_of_fst_ne (lt_trans hδ hu_mem.1).ne' p) hnorm_le
  · change K (prodToEuclid (w, p)) = _
    rw [prodToEuclid_apply]

/-- Measurability of the 1D projected kernel `reducedKernel K` whenever `K` is measurable. -/
theorem measurable_reducedKernel {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK_meas : Measurable K) :
    Measurable (reducedKernel K) := by
  have hf_meas : Measurable (fun pw : EuclideanSpace ℝ (Fin n) × ℝ ↦
      K (prodToEuclid (pw.2, pw.1))) :=
    hK_meas.comp (prodToEuclid.measurable.comp (measurable_snd.prodMk measurable_fst))
  have hm := (hf_meas.stronglyMeasurable.integral_prod_left
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun p w ↦ K (prodToEuclid (w, p)))).measurable
  have heq : (fun w : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin n), K (prodToEuclid (w, p))) =
      reducedKernel K := funext fun w ↦ by rw [reducedKernel_def]; simp_rw [prodToEuclid_apply]
  rwa [← heq]

/-- Radial nonnegativity, evenness, and monotonicity away from `0` pass from `K` to
`reducedKernel K` under the Lévy condition. -/
theorem isRadialNonnegAntitoneSingularKernel_reducedKernel {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hK : IsRadialNonnegAntitoneSingularKernel K) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r)) :
    IsRadialNonnegAntitoneSingularKernel (reducedKernel K) := by
  refine ⟨reducedKernel_nonneg hK.nonneg, fun w ↦ ?_, fun w₁ w₂ hw₁ hnorm ↦ ?_⟩
  · rw [reducedKernel_def, reducedKernel_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hK.eq_of_norm_eq ?_)
    have hsq : ‖prodToEuclid (-w, p)‖ ^ 2 = ‖prodToEuclid (w, p)‖ ^ 2 := by
      rw [norm_sq_prodToEuclid, norm_sq_prodToEuclid]; ring
    simp only [prodToEuclid_apply] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-w) fun i ↦ p i)),
      norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i))]
  · have hw₂ : w₂ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm
      exact hw₁ (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
    rw [reducedKernel_def, reducedKernel_def]
    refine integral_mono (integrable_reducedKernel_slice_of_levy hK hK_meas hK_levy hw₂)
      (integrable_reducedKernel_slice_of_levy hK hK_meas hK_levy hw₁) fun p ↦ ?_
    have hle : ‖prodToEuclid (w₁, p)‖ ≤ ‖prodToEuclid (w₂, p)‖ := by
      have hsq : ‖prodToEuclid (w₁, p)‖ ^ 2 ≤ ‖prodToEuclid (w₂, p)‖ ^ 2 := by
        rw [norm_sq_prodToEuclid, norm_sq_prodToEuclid]
        have hwsq : w₁ ^ 2 ≤ w₂ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using
            sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using hnorm)
        linarith
      nlinarith [norm_nonneg (prodToEuclid (w₁, p)), norm_nonneg (prodToEuclid (w₂, p))]
    simpa only [prodToEuclid_apply] using
      hK.antitone_norm (prodToEuclid_ne_zero_of_fst_ne hw₁ p) hle

private lemma integrable_prod_min_sq_of_levy {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hK_nn : ∀ r, 0 ≤ K r) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r))
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1) :
    Integrable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      min 1 (wp.1 ^ 2) * K (coordProdEquiv he₁ wp)) (volume.prod volume) := by
  have hcomp : Integrable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      min 1 (‖coordProdEquiv he₁ wp‖ ^ 2) * K (coordProdEquiv he₁ wp)) (volume.prod volume) :=
    ((measurePreserving_coordProdEquiv he₁).integrable_comp_emb
      (coordProdEquiv he₁).measurableEmbedding).mpr hK_levy
  have hmeas : Measurable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      min 1 (wp.1 ^ 2) * K (coordProdEquiv he₁ wp)) :=
    (measurable_const.min (measurable_fst.pow_const 2)).mul
      (hK_meas.comp (coordProdEquiv he₁).measurable)
  refine Integrable.mono' hcomp hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun wp ↦ ?_)
  have hmin : min 1 (wp.1 ^ 2) ≤ min 1 (‖coordProdEquiv he₁ wp‖ ^ 2) :=
    min_le_min le_rfl (by rw [norm_coordProdEquiv he₁ wp,
      norm_sq_prodToEuclid]; linarith [sq_nonneg ‖wp.2‖])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min zero_le_one (sq_nonneg _)) (hK_nn _))]
  exact mul_le_mul_of_nonneg_right hmin (hK_nn _)

/-- The 1D projected kernel `reducedKernel K` satisfies the 1D Lévy condition whenever `K`
satisfies the $(n + 1)$-dimensional Lévy condition. -/
theorem integrable_levy_reducedKernel {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hK_nn : ∀ r, 0 ≤ K r) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r)) :
    Integrable (fun w : ℝ ↦ min 1 (w ^ 2) * reducedKernel K w) := by
  have hcomp : Integrable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      min 1 (‖prodToEuclid wp‖ ^ 2) * K (prodToEuclid wp)) (volume.prod volume) :=
    ((measurePreserving_prodToEuclid n).integrable_comp_emb
      prodToEuclid.measurableEmbedding).mpr hK_levy
  have hmeas : Measurable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      min 1 (wp.1 ^ 2) * K (prodToEuclid wp)) :=
    (measurable_const.min (measurable_fst.pow_const 2)).mul (hK_meas.comp prodToEuclid.measurable)
  have hint : Integrable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      min 1 (wp.1 ^ 2) * K (prodToEuclid wp)) (volume.prod volume) := by
    refine Integrable.mono' hcomp hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun wp ↦ ?_)
    have hmin : min 1 (wp.1 ^ 2) ≤ min 1 (‖prodToEuclid wp‖ ^ 2) :=
      min_le_min le_rfl (by rw [norm_sq_prodToEuclid]; linarith [sq_nonneg ‖wp.2‖])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min zero_le_one (sq_nonneg _)) (hK_nn _))]
    exact mul_le_mul_of_nonneg_right hmin (hK_nn _)
  refine hint.integral_prod_left.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [integral_const_mul, reducedKernel_def]; simp_rw [prodToEuclid_apply]

private lemma locallyLipschitz_deriv_quad_bound {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitzOn univ (deriv f)) (s : ℝ) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w, |w| < ρ → |f (s - w) - f s + deriv f s * w| ≤ L * w ^ 2 := by
  obtain ⟨L, t, ht_mem, hL⟩ := hf_lip (mem_univ s)
  rw [nhdsWithin_univ] at ht_mem
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp ht_mem
  let ρ : ℝ := min ρ₀ (1 / 2)
  refine ⟨ρ, ⟨lt_min hρ₀_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    (L : ℝ), L.coe_nonneg, fun w hw ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ f (s - τ * w)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hf_diff.continuous.comp
      (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn
  have hg_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (deriv f (s - τ * w) * (-w)) τ := fun τ _ ↦
    (hf_diff (s - τ * w)).hasDerivAt.comp τ
      (by simpa using ((hasDerivAt_id' τ).mul_const w).const_sub s)
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_hasDerivAt_eq_slope g (fun τ ↦ deriv f (s - τ * w) * (-w))
    zero_lt_one hg_cont hg_deriv
  rw [show g 1 - g 0 = f (s - w) - f s by simp [g], sub_zero, div_one] at hτ_eq
  have hsub_eq : f (s - w) - f s + deriv f s * w = (deriv f s - deriv f (s - τ * w)) * w := by
    rw [← hτ_eq]; ring
  have hξ_ball : s - τ * w ∈ ball s ρ₀ := by
    rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hτ_mem.1]
    linarith [mul_le_mul_of_nonneg_right hτ_mem.2.le (abs_nonneg w),
      (min_le_left ρ₀ (1 / 2) : ρ ≤ ρ₀)]
  have hlip := hL (hρ₀_sub hξ_ball) (hρ₀_sub (mem_ball_self hρ₀_pos))
  rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul L.coe_nonneg] at hlip
  have hdist_le : dist (deriv f (s - τ * w)) (deriv f s) ≤ (L : ℝ) * dist (s - τ * w) s :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mp hlip
  have hdist_s : dist (s - τ * w) s ≤ |w| := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hτ_mem.1]
    exact mul_le_of_le_one_left (abs_nonneg w) hτ_mem.2.le
  rw [hsub_eq, abs_mul]
  calc |deriv f s - deriv f (s - τ * w)| * |w|
      = dist (deriv f (s - τ * w)) (deriv f s) * |w| := by rw [Real.dist_eq, abs_sub_comm]
    _ ≤ ((L : ℝ) * dist (s - τ * w) s) * |w| := mul_le_mul_of_nonneg_right hdist_le (abs_nonneg w)
    _ ≤ ((L : ℝ) * |w|) * |w| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_s L.coe_nonneg) (abs_nonneg w)
    _ = (L : ℝ) * w ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma tendsto_annulus_setIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {ρ : ℝ} {g : E → ℝ} (hg_int : IntegrableOn g (ball (0 : E) ρ)) :
    Tendsto (fun δ ↦ ∫ r in ball (0 : E) ρ \ closedBall (0 : E) δ, g r)
      (𝓝[>] 0) (𝓝 (∫ r in ball (0 : E) ρ, g r)) := by
  let F : ℝ → E → ℝ := fun δ ↦ (ball (0 : E) ρ \ closedBall (0 : E) δ).indicator g
  let bound : E → ℝ := (ball (0 : E) ρ).indicator (fun r ↦ ‖g r‖)
  have hbound_int : Integrable bound :=
    (integrable_indicator_iff measurableSet_ball).mpr hg_int.norm
  have hF_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F δ) volume :=
    Filter.Eventually.of_forall fun δ ↦
      ((hg_int.mono_set Set.sdiff_subset).integrable_indicator
        (measurableSet_ball.diff isClosed_closedBall.measurableSet)).aestronglyMeasurable
  have h_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ r ∂volume, ‖F δ r‖ ≤ bound r :=
    Filter.Eventually.of_forall fun δ ↦ Filter.Eventually.of_forall fun r ↦ by
      by_cases hr : r ∈ ball (0 : E) ρ \ closedBall (0 : E) δ
      · simp [F, bound, hr, hr.1]
      · simp only [F, bound, indicator_of_notMem hr, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) r
  have h_lim : ∀ᵐ r ∂volume,
      Tendsto (fun δ ↦ F δ r) (𝓝[>] 0) (𝓝 ((ball (0 : E) ρ).indicator g r)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hr)] with δ hδ
    have hr_not : r ∉ closedBall (0 : E) δ := by simp [mem_closedBall, dist_zero_right, hδ.2]
    by_cases hball : r ∈ ball (0 : E) ρ
    · simp [F, hball, hr_not]
    · simp [F, hball]
  have ht := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int h_lim
  have h1 : (fun δ : ℝ ↦ ∫ a : E, F δ a) =
      fun δ ↦ ∫ r in ball (0 : E) ρ \ closedBall (0 : E) δ, g r :=
    funext fun δ ↦ integral_indicator (measurableSet_ball.diff isClosed_closedBall.measurableSet)
  have h2 : (∫ a : E, (ball (0 : E) ρ).indicator g a) = ∫ r in ball (0 : E) ρ, g r :=
    integral_indicator measurableSet_ball
  rwa [h1, h2] at ht

private lemma tendsto_pv_dir_eq_near_eta_add_far {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {K : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K)
    (hK_meas : Measurable K) (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r))
    {e₁ : E} (he₁ : ‖e₁‖ = 1) {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    {M s ρ L : ℝ} (hρ_pos : 0 < ρ) (_ : ρ < 1) (hL_nn : 0 ≤ L) (hf_bdd : ∀ x, |f x| ≤ M)
    (hquad : ∀ w, |w| < ρ → |f (s - w) - f s + deriv f s * w| ≤ L * w ^ 2) :
    IntegrableOn (fun r : E ↦ K r * (f (s - ⟪r, e₁⟫) - f s + deriv f s * ⟪r, e₁⟫))
      (ball (0 : E) ρ) ∧
    IntegrableOn (fun r : E ↦ K r * (f (s - ⟪r, e₁⟫) - f s)) (ball (0 : E) ρ)ᶜ ∧
    Tendsto (fun δ ↦ ∫ r in (closedBall (0 : E) δ)ᶜ, K r * (f (s - ⟪r, e₁⟫) - f s))
      (𝓝[>] 0)
      (𝓝 ((∫ r in ball (0 : E) ρ, K r * (f (s - ⟪r, e₁⟫) - f s + deriv f s * ⟪r, e₁⟫)) +
          ∫ r in (ball (0 : E) ρ)ᶜ, K r * (f (s - ⟪r, e₁⟫) - f s))) := by
  let d : ℝ → ℝ := fun w ↦ f (s - w) - f s
  let η : ℝ → ℝ := fun w ↦ d w + deriv f s * w
  have hd_bdd : ∀ w, |d w| ≤ 2 * M := fun w ↦
    (abs_sub _ _).trans (by linarith [hf_bdd (s - w), hf_bdd s])
  have hinner_cont : Continuous (fun r : E ↦ ⟪r, e₁⟫) := continuous_id.inner continuous_const
  have hd_meas : Measurable d :=
    (hf_diff.continuous.measurable.comp (measurable_const.sub measurable_id)).sub measurable_const
  have hη_meas : Measurable η := hd_meas.add (measurable_const.mul measurable_id)
  have hK_ball_compl : IntegrableOn K (ball (0 : E) ρ)ᶜ :=
    (integrableOn_compl_closedBall_of_levy hK.nonneg hK_meas.aestronglyMeasurable hK_levy
      (half_pos hρ_pos)).mono_set fun r hr ↦ by
        simp only [mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt, not_le] at hr ⊢
        linarith
  have h_eta_int : IntegrableOn (fun r : E ↦ K r * η ⟪r, e₁⟫) (ball (0 : E) ρ) := by
    refine Integrable.mono' ((hK_levy.integrableOn (s := ball (0 : E) ρ)).const_mul L)
      (hK_meas.mul (hη_meas.comp hinner_cont.measurable)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with r hr
    rw [mem_ball, dist_zero_right] at hr
    have hr1 : |⟪r, e₁⟫| < ρ := lt_of_le_of_lt (by simpa [he₁] using abs_real_inner_le_norm r e₁) hr
    have hmin : ‖r‖ ^ 2 = min 1 (‖r‖ ^ 2) := (min_eq_right (by nlinarith [norm_nonneg r])).symm
    have hr1sq : ⟪r, e₁⟫ ^ 2 ≤ ‖r‖ ^ 2 := by
      have h := abs_real_inner_le_norm r e₁; rw [he₁, mul_one] at h
      simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg r)] using h)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg r)]
    calc K r * |η ⟪r, e₁⟫| ≤ K r * (L * ⟪r, e₁⟫ ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad _ hr1) (hK.nonneg r)
      _ ≤ K r * (L * ‖r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1sq hL_nn) (hK.nonneg r)
      _ = L * (min 1 (‖r‖ ^ 2) * K r) := by rw [← hmin]; ring
  have h_far_int : IntegrableOn (fun r : E ↦ K r * d ⟪r, e₁⟫) (ball (0 : E) ρ)ᶜ :=
    integrableOn_mul_bounded measurableSet_ball.compl hK_ball_compl hK.nonneg
      (hd_meas.comp hinner_cont.measurable).aestronglyMeasurable.restrict (C := 2 * M)
      fun r _ ↦ hd_bdd _
  refine ⟨h_eta_int, h_far_int, ?_⟩
  have hsplit : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ r in (closedBall (0 : E) δ)ᶜ, K r * d ⟪r, e₁⟫) =
        (∫ r in ball (0 : E) ρ \ closedBall (0 : E) δ, K r * η ⟪r, e₁⟫) +
          ∫ r in (ball (0 : E) ρ)ᶜ, K r * d ⟪r, e₁⟫ := by
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with δ hδ
    have hK_compl : IntegrableOn K (closedBall (0 : E) δ)ᶜ :=
      integrableOn_compl_closedBall_of_levy hK.nonneg hK_meas.aestronglyMeasurable hK_levy hδ.1
    have hunion : (ball (0 : E) ρ \ closedBall (0 : E) δ) ∪ (ball (0 : E) ρ)ᶜ =
        (closedBall (0 : E) δ)ᶜ := by
      ext r; simp only [mem_union, Set.mem_sdiff, mem_compl_iff, mem_ball, mem_closedBall,
        dist_zero_right, not_lt, not_le]
      constructor
      · rintro (⟨_, h2⟩ | h1); exacts [h2, by linarith [hδ.2]]
      · intro h1; by_cases hr : ‖r‖ < ρ; exacts [Or.inl ⟨hr, h1⟩, Or.inr (not_lt.mp hr)]
    have hint_ann : IntegrableOn (fun r : E ↦ K r * d ⟪r, e₁⟫)
        (ball (0 : E) ρ \ closedBall (0 : E) δ) :=
      integrableOn_mul_bounded (measurableSet_ball.diff isClosed_closedBall.measurableSet)
        (hK_compl.mono_set fun _ h ↦ h.2) hK.nonneg
        (hd_meas.comp hinner_cont.measurable).aestronglyMeasurable.restrict (C := 2 * M)
        fun r _ ↦ hd_bdd _
    have hdisj : Disjoint (ball (0 : E) ρ \ closedBall (0 : E) δ) (ball (0 : E) ρ)ᶜ :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
    rw [← hunion, setIntegral_union hdisj measurableSet_ball.compl hint_ann h_far_int]
    congr 1
    have hint_lin : IntegrableOn (fun r : E ↦ K r * (deriv f s * ⟪r, e₁⟫))
        (ball (0 : E) ρ \ closedBall (0 : E) δ) :=
      integrableOn_mul_bounded (measurableSet_ball.diff isClosed_closedBall.measurableSet)
        (hK_compl.mono_set fun _ h ↦ h.2) hK.nonneg
        (measurable_const.mul hinner_cont.measurable).aestronglyMeasurable.restrict
        (C := |deriv f s| * ρ) fun r hr ↦ by
          rw [abs_mul]
          have h1 : |⟪r, e₁⟫| ≤ ρ := (abs_real_inner_le_norm r e₁).trans
            (by rw [he₁, mul_one]; exact (mem_ball_zero_iff.mp hr.1).le)
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hlin_zero : (∫ r in ball (0 : E) ρ \ closedBall (0 : E) δ,
        K r * (deriv f s * ⟪r, e₁⟫)) = 0 :=
      setIntegral_eq_zero_of_neg
        (fun r ↦ by simp [mem_ball, mem_closedBall, dist_zero_right, norm_neg])
        fun r ↦ by rw [hK.neg r, inner_neg_left]; ring
    have hdiff_eq : (∫ r in ball (0 : E) ρ \ closedBall (0 : E) δ, K r * d ⟪r, e₁⟫) =
        (∫ r in ball (0 : E) ρ \ closedBall (0 : E) δ, K r * η ⟪r, e₁⟫) -
          ∫ r in ball (0 : E) ρ \ closedBall (0 : E) δ, K r * (deriv f s * ⟪r, e₁⟫) := by
      rw [← integral_sub (h_eta_int.mono_set Set.sdiff_subset) hint_lin]
      exact setIntegral_congr_fun (measurableSet_ball.diff isClosed_closedBall.measurableSet)
        fun r _ ↦ by dsimp [η]; ring
    rw [hdiff_eq, hlin_zero, sub_zero]
  exact ((tendsto_annulus_setIntegral h_eta_int).add tendsto_const_nhds).congr'
    (hsplit.mono fun _ h ↦ h.symm)

private lemma fubini_dir_slice_eq {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K)
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    {A : Set ℝ} (hA : MeasurableSet A) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hpre : coordProdEquiv he₁ ⁻¹' S = A ×ˢ univ) {ψ : ℝ → ℝ}
    (hprod : IntegrableOn (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      K (coordProdEquiv he₁ wp) * ψ wp.1) (A ×ˢ univ) (volume.prod volume)) :
    IntegrableOn (fun r ↦ K r * ψ ⟪r, e₁⟫) S ∧
      (∫ w in A, reducedKernel K w * ψ w) = ∫ r in S, K r * ψ ⟪r, e₁⟫ := by
  have hS_int : IntegrableOn (fun r ↦ K r * ψ ⟪r, e₁⟫) S := by
    have h1 : IntegrableOn ((fun r ↦ K r * ψ ⟪r, e₁⟫) ∘ coordProdEquiv he₁)
        (coordProdEquiv he₁ ⁻¹' S) (volume.prod volume) := by
      rw [hpre]
      exact hprod.congr_fun (fun wp _ ↦ by
        dsimp only [Function.comp_apply]; rw [inner_coordProdEquiv]) (hA.prod MeasurableSet.univ)
    exact ((measurePreserving_coordProdEquiv he₁).integrableOn_comp_preimage
      (coordProdEquiv he₁).measurableEmbedding).mp h1
  refine ⟨hS_int, ?_⟩
  have h1 := (measurePreserving_coordProdEquiv he₁).setIntegral_preimage_emb
    (coordProdEquiv he₁).measurableEmbedding (fun r ↦ K r * ψ ⟪r, e₁⟫) S
  rw [hpre] at h1
  rw [← h1, show (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
    K (coordProdEquiv he₁ wp) * ψ ⟪coordProdEquiv he₁ wp, e₁⟫) =
    fun wp ↦ K (coordProdEquiv he₁ wp) * ψ wp.1 from funext fun wp ↦ by rw [inner_coordProdEquiv],
    setIntegral_prod _ hprod]
  refine setIntegral_congr_fun hA fun w _ ↦ ?_
  rw [setIntegral_univ, reducedKernel_def]
  have hK_eq : (∫ p : EuclideanSpace ℝ (Fin n),
      K (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i))) * ψ w =
      (∫ p : EuclideanSpace ℝ (Fin n), K (coordProdEquiv he₁ (w, p))) * ψ w := by
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change K (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i)) = _
    rw [← prodToEuclid_apply (w, p)]; exact hK.eq_of_norm_eq (norm_coordProdEquiv he₁ (w, p)).symm
  change (∫ p : EuclideanSpace ℝ (Fin n),
      K (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i))) * ψ w =
    ∫ p : EuclideanSpace ℝ (Fin n), K (coordProdEquiv he₁ (w, p)) * ψ w
  rw [hK_eq, ← integral_mul_const]

/-- Principal-value projection along any unit direction `e₁` for bounded $C^{1,1}_{\mathrm{loc}}$
functions: if `HasPVNonlocalOp (reducedKernel K) f s v`, then
`∫_{|r| > δ} K(r) (f(s - ⟪r, e₁⟫) - f(s)) dr → v` as `δ ↓ 0`. -/
theorem pvNonlocalOp_eq_reducedKernel_of_isLocC11 {n : ℕ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hK : IsRadialNonnegAntitoneSingularKernel K) (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r))
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_lip : LocallyLipschitzOn univ (deriv f))
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) {s v : ℝ}
    (hf_pv : HasPVNonlocalOp (reducedKernel K) f s v) :
    Tendsto (fun δ ↦ ∫ r in (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ,
      K r * (f (s - ⟪r, e₁⟫) - f s)) (𝓝[>] 0) (𝓝 v) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨ρ, ⟨hρ_pos, hρ_lt_one⟩, L, hL_nn, hquad⟩ :=
    locallyLipschitz_deriv_quad_bound hf_diff hf_lip s
  let d : ℝ → ℝ := fun w ↦ f (s - w) - f s
  let η : ℝ → ℝ := fun w ↦ d w + deriv f s * w
  have hd_bdd : ∀ w, |d w| ≤ 2 * M := fun w ↦
    (abs_sub _ _).trans (by linarith [hf_bdd (s - w), hf_bdd s])
  have hinner_cont : Continuous (fun r : E ↦ ⟪r, e₁⟫) := continuous_id.inner continuous_const
  have hd_meas : Measurable d :=
    (hf_diff.continuous.measurable.comp (measurable_const.sub measurable_id)).sub measurable_const
  have hη_meas : Measurable η := hd_meas.add (measurable_const.mul measurable_id)
  have hK_red := isRadialNonnegAntitoneSingularKernel_reducedKernel hK hK_meas hK_levy
  have hK_red_meas := measurable_reducedKernel hK_meas
  have hK_red_levy : Integrable (fun r : ℝ ↦ min 1 (‖r‖ ^ 2) * reducedKernel K r) :=
    (integrable_levy_reducedKernel hK.nonneg hK_meas hK_levy).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [Real.norm_eq_abs, sq_abs])
  obtain ⟨hE_eta_int, hE_far_int, hE_tend⟩ := tendsto_pv_dir_eq_near_eta_add_far
    hK hK_meas hK_levy he₁ hf_diff hρ_pos hρ_lt_one hL_nn hf_bdd hquad
  obtain ⟨_, _, h1_tend⟩ := tendsto_pv_dir_eq_near_eta_add_far (E := ℝ)
    hK_red hK_red_meas hK_red_levy (e₁ := 1) (by simp) hf_diff hρ_pos hρ_lt_one hL_nn hf_bdd hquad
  have hv_eq_L1 : v = (∫ w in ball (0 : ℝ) ρ, reducedKernel K w * η w) +
      ∫ w in (ball (0 : ℝ) ρ)ᶜ, reducedKernel K w * d w := by
    have hpv_neg : Tendsto (fun δ ↦ ∫ w in (closedBall (0 : ℝ) δ)ᶜ, reducedKernel K w * d w)
        (𝓝[>] 0) (𝓝 v) := hf_pv.congr' (Filter.Eventually.of_forall fun δ ↦ by
      rw [truncatedNonlocalOp_def, setIntegral_compl_closedBall_neg hK_red.neg]
      exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun w _ ↦ by
        simp [d, sub_eq_add_neg])
    exact tendsto_nhds_unique hpv_neg (by simpa [d, η] using h1_tend)
  have hprod_min := integrable_prod_min_sq_of_levy hK.nonneg hK_meas hK_levy he₁
  let S_near : Set E := {r : E | |⟪r, e₁⟫| < ρ}
  let S_far : Set E := {r : E | ρ ≤ |⟪r, e₁⟫|}
  have hS_near_meas : MeasurableSet S_near :=
    (isOpen_lt hinner_cont.abs continuous_const).measurableSet
  have hpre_near : coordProdEquiv he₁ ⁻¹' S_near = ball (0 : ℝ) ρ ×ˢ univ := by
    ext ⟨w, p⟩; change |⟪coordProdEquiv he₁ (w, p), e₁⟫| < ρ ↔ _
    rw [inner_coordProdEquiv]; simp [mem_ball, dist_zero_right]
  have hpre_far : coordProdEquiv he₁ ⁻¹' S_far = (ball (0 : ℝ) ρ)ᶜ ×ˢ univ := by
    ext ⟨w, p⟩; change ρ ≤ |⟪coordProdEquiv he₁ (w, p), e₁⟫| ↔ _
    rw [inner_coordProdEquiv]; simp [mem_ball, dist_zero_right]
  have hprod_near : IntegrableOn (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      K (coordProdEquiv he₁ wp) * η wp.1) (ball (0 : ℝ) ρ ×ˢ univ) (volume.prod volume) := by
    refine Integrable.mono' ((hprod_min.integrableOn (s := ball (0 : ℝ) ρ ×ˢ univ)).const_mul L)
      ((hK_meas.comp (coordProdEquiv he₁).measurable).mul
        (hη_meas.comp measurable_fst)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with ⟨w, p⟩
      ⟨hw, _⟩
    have hw1 : |w| < ρ := by simpa [mem_ball, dist_zero_right] using hw
    have hsq1 : w ^ 2 ≤ 1 := by rw [← sq_abs w]; nlinarith [hw1, hρ_lt_one, abs_nonneg w]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
    calc K (coordProdEquiv he₁ (w, p)) * |η w|
        ≤ K (coordProdEquiv he₁ (w, p)) * (L * w ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad w hw1) (hK.nonneg _)
      _ = L * (min 1 (w ^ 2) * K (coordProdEquiv he₁ (w, p))) := by
          rw [min_eq_right hsq1]; ring
  have hprod_far : IntegrableOn (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
      K (coordProdEquiv he₁ wp) * d wp.1) ((ball (0 : ℝ) ρ)ᶜ ×ˢ univ) (volume.prod volume) := by
    refine Integrable.mono' ((hprod_min.integrableOn (s := (ball (0 : ℝ) ρ)ᶜ ×ˢ univ)).const_mul
      (2 * M / ρ ^ 2)) ((hK_meas.comp (coordProdEquiv he₁).measurable).mul
        (hd_meas.comp measurable_fst)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.compl.prod MeasurableSet.univ)] with
      ⟨w, p⟩ ⟨hw, _⟩
    have hw1 : ρ ≤ |w| := by simpa [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hw
    have hmin_ge : ρ ^ 2 ≤ min 1 (w ^ 2) :=
      le_min (by nlinarith) (by rw [← sq_abs w]; nlinarith [hw1])
    have hK_nn := hK.nonneg (coordProdEquiv he₁ (w, p))
    have hmul_c : (2 * M / ρ ^ 2) * ρ ^ 2 = 2 * M := div_mul_cancel₀ _ (pow_ne_zero 2 hρ_pos.ne')
    have hsub_le : (2 * M / ρ ^ 2) * ρ ^ 2 * K (coordProdEquiv he₁ (w, p)) ≤
        (2 * M / ρ ^ 2) * min 1 (w ^ 2) * K (coordProdEquiv he₁ (w, p)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_ge
        (div_nonneg (by linarith [(abs_nonneg _).trans (hf_bdd 0)]) (sq_nonneg ρ))) hK_nn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
    calc K (coordProdEquiv he₁ (w, p)) * |d w|
        ≤ K (coordProdEquiv he₁ (w, p)) * (2 * M) := mul_le_mul_of_nonneg_left (hd_bdd w) hK_nn
      _ = (2 * M / ρ ^ 2) * ρ ^ 2 * K (coordProdEquiv he₁ (w, p)) := by rw [hmul_c]; ring
      _ ≤ (2 * M / ρ ^ 2) * (min 1 (w ^ 2) * K (coordProdEquiv he₁ (w, p))) := by
          linarith [mul_assoc (2 * M / ρ ^ 2) (min 1 (w ^ 2)) (K (coordProdEquiv he₁ (w, p)))]
  obtain ⟨hS_near_int, hnear_fubini⟩ :=
    fubini_dir_slice_eq hK he₁ measurableSet_ball hpre_near hprod_near
  obtain ⟨hS_far_int, hfar_fubini⟩ :=
    fubini_dir_slice_eq hK he₁ measurableSet_ball.compl hpre_far hprod_far
  let D : Set E := S_near ∩ (ball (0 : E) ρ)ᶜ
  have hD_meas : MeasurableSet D := hS_near_meas.inter measurableSet_ball.compl
  have hnear_split : (∫ r in S_near, K r * η ⟪r, e₁⟫) =
      (∫ r in ball (0 : E) ρ, K r * η ⟪r, e₁⟫) + ∫ r in D, K r * η ⟪r, e₁⟫ := by
    have hunion : ball (0 : E) ρ ∪ D = S_near := by
      ext r; simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ball, dist_zero_right,
        D, S_near, mem_ofPred_eq]
      constructor
      · rintro (hr | ⟨hr1, _⟩)
        · exact (abs_real_inner_le_norm r e₁).trans_lt (by simpa [he₁] using hr)
        · exact hr1
      · intro hr1; by_cases hr : ‖r‖ < ρ; exacts [Or.inl hr, Or.inr ⟨hr1, hr⟩]
    have hdisj : Disjoint (ball (0 : E) ρ) D :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
    rw [← hunion,
      setIntegral_union hdisj hD_meas hE_eta_int (hS_near_int.mono_set inter_subset_left)]
  have hfar_split : (∫ r in (ball (0 : E) ρ)ᶜ, K r * d ⟪r, e₁⟫) =
      (∫ r in S_far, K r * d ⟪r, e₁⟫) + ∫ r in D, K r * d ⟪r, e₁⟫ := by
    have hunion : S_far ∪ D = (ball (0 : E) ρ)ᶜ := by
      ext r; simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ball, dist_zero_right,
        D, S_far, S_near, mem_ofPred_eq, not_lt]
      constructor
      · rintro (hr1 | ⟨_, hr⟩)
        · exact le_trans hr1 ((abs_real_inner_le_norm r e₁).trans_eq (by simp [he₁]))
        · exact hr
      · intro hr; by_cases h1 : ρ ≤ |⟪r, e₁⟫|; exacts [Or.inl h1, Or.inr ⟨lt_of_not_ge h1, hr⟩]
    have hdisj : Disjoint S_far D :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (show ρ ≤ |⟪_, e₁⟫| from h1) h2.1
    rw [← hunion, setIntegral_union hdisj hD_meas hS_far_int
      (hE_far_int.mono_set inter_subset_right)]
  have hD_lin_zero : (∫ r in D, K r * (deriv f s * ⟪r, e₁⟫)) = 0 :=
    setIntegral_eq_zero_of_neg
      (fun r ↦ by simp [D, S_near, mem_ball, dist_zero_right, inner_neg_left, abs_neg, norm_neg])
      fun r ↦ by rw [hK.neg r, inner_neg_left]; ring
  have hD_eq : (∫ r in D, K r * η ⟪r, e₁⟫) = ∫ r in D, K r * d ⟪r, e₁⟫ := by
    have hsub : (∫ r in D, K r * η ⟪r, e₁⟫) - (∫ r in D, K r * d ⟪r, e₁⟫) =
        ∫ r in D, K r * (deriv f s * ⟪r, e₁⟫) := by
      rw [← integral_sub (hS_near_int.mono_set inter_subset_left)
        (hE_far_int.mono_set inter_subset_right)]
      exact setIntegral_congr_fun hD_meas fun r _ ↦ by dsimp [η]; ring
    linarith [hD_lin_zero]
  rw [show v = (∫ r in ball (0 : E) ρ, K r * η ⟪r, e₁⟫) +
    ∫ r in (ball (0 : E) ρ)ᶜ, K r * d ⟪r, e₁⟫ by
    rw [hv_eq_L1, hnear_fubini, hfar_fubini, hnear_split, hfar_split, hD_eq]; ring]
  exact hE_tend

/-- Symmetric second-difference integrability for any nonnegative, radially symmetric Lévy kernel
`K` and any bounded $C^{1,1}_{\mathrm{loc}}$ function `f`. -/
theorem integrable_symmDiff_of_isLocC11 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [OpensMeasurableSpace E]
    {K f : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K)
    (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r))
    (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitzOn univ (fderiv ℝ f))
    {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) (x : E) :
    Integrable (fun r : E ↦ K r * (f (x + r) + f (x - r) - 2 * f x)) := by
  obtain ⟨L, t, ht_mem, hL⟩ := hf_lip (mem_univ x)
  rw [nhdsWithin_univ] at ht_mem
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp ht_mem
  let ρ : ℝ := min ρ₀ (1 / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos (by norm_num)
  have hρ_lt_one : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let C : ℝ := max (2 * (L : ℝ)) (4 * M / ρ ^ 2)
  have hmeas : Measurable (fun r : E ↦ K r * (f (x + r) + f (x - r) - 2 * f x)) :=
    hK_meas.mul (((hf_diff.continuous.comp (continuous_const.add continuous_id)).add
      (hf_diff.continuous.comp
        (continuous_const.sub continuous_id))).sub continuous_const).measurable
  refine Integrable.mono' (hK_levy.const_mul C) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  have hlevy_nn : 0 ≤ min 1 (‖r‖ ^ 2) * K r :=
    mul_nonneg (le_min zero_le_one (sq_nonneg _)) (hK.nonneg r)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg r)]
  by_cases hr : ‖r‖ < ρ
  · let g : ℝ → ℝ := fun τ ↦ f (x + τ • r) + f (x - τ • r) - 2 * f x
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      have h1 : Continuous (fun τ : ℝ ↦ x + τ • r) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h2 : Continuous (fun τ : ℝ ↦ x - τ • r) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      exact (((hf_diff.continuous.comp h1).add
        (hf_diff.continuous.comp h2)).sub continuous_const).continuousOn
    let g' : ℝ → ℝ := fun τ ↦ fderiv ℝ f (x + τ • r) r - fderiv ℝ f (x - τ • r) r
    have hg_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • r) r τ := by
        simpa using ((hasDerivAt_id' τ).smul_const r).const_add x
      have h2 : HasDerivAt (fun t : ℝ ↦ x - t • r) (-r) τ := by
        simpa using ((hasDerivAt_id' τ).smul_const r).const_sub x
      have hf1 := (hf_diff (x + τ • r)).hasFDerivAt.comp_hasDerivAt τ h1
      have hf2 := (hf_diff (x - τ • r)).hasFDerivAt.comp_hasDerivAt τ h2
      exact ((hf1.add hf2).sub_const (2 * f x)).congr_deriv
        (by dsimp [g']; simp only [map_neg]; ring)
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_deriv
    rw [show g 1 - g 0 = f (x + r) + f (x - r) - 2 * f x by simp [g]; ring,
      sub_zero, div_one] at hτ_eq
    have hx_plus : x + τ • r ∈ ball x ρ₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hτ_mem.1]
      linarith [mul_le_of_le_one_left (norm_nonneg r) hτ_mem.2.le, (min_le_left ρ₀ (1 / 2) : ρ ≤
        ρ₀)]
    have hx_minus : x - τ • r ∈ ball x ρ₀ := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hτ_mem.1]
      linarith [mul_le_of_le_one_left (norm_nonneg r) hτ_mem.2.le, (min_le_left ρ₀ (1 / 2) : ρ ≤
        ρ₀)]
    have hlip := hL (hρ₀_sub hx_plus) (hρ₀_sub hx_minus)
    rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul L.coe_nonneg] at hlip
    have hdist_le : ‖fderiv ℝ f (x + τ • r) - fderiv ℝ f (x - τ • r)‖ ≤
        (L : ℝ) * ‖(x + τ • r) - (x - τ • r)‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mp hlip
    have hdiff_norm : ‖(x + τ • r) - (x - τ • r)‖ ≤ 2 * ‖r‖ := by
      rw [show (x + τ • r) - (x - τ • r) = (2 * τ) • r by module, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by norm_num) hτ_mem.1)]
      exact mul_le_mul_of_nonneg_right (by linarith [hτ_mem.2]) (norm_nonneg r)
    have hquad_f : |f (x + r) + f (x - r) - 2 * f x| ≤ 2 * (L : ℝ) * ‖r‖ ^ 2 := by
      rw [← hτ_eq]; dsimp [g']
      calc |(fderiv ℝ f (x + τ • r)) r - (fderiv ℝ f (x - τ • r)) r|
          = ‖(fderiv ℝ f (x + τ • r) - fderiv ℝ f (x - τ • r)) r‖ := rfl
        _ ≤ ‖fderiv ℝ f (x + τ • r) - fderiv ℝ f (x - τ • r)‖ * ‖r‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((L : ℝ) * (2 * ‖r‖)) * ‖r‖ :=
            mul_le_mul_of_nonneg_right (hdist_le.trans (mul_le_mul_of_nonneg_left hdiff_norm
              L.coe_nonneg)) (norm_nonneg r)
        _ = 2 * (L : ℝ) * ‖r‖ ^ 2 := by ring
    have hmin : ‖r‖ ^ 2 = min 1 (‖r‖ ^ 2) := (min_eq_right (by nlinarith [norm_nonneg r])).symm
    calc K r * |f (x + r) + f (x - r) - 2 * f x|
        ≤ K r * (2 * (L : ℝ) * ‖r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_f (hK.nonneg r)
      _ = 2 * (L : ℝ) * (min 1 (‖r‖ ^ 2) * K r) := by rw [← hmin]; ring
      _ ≤ C * (min 1 (‖r‖ ^ 2) * K r) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlevy_nn
  · have hr_ge : ρ ≤ ‖r‖ := not_lt.mp hr
    have hbdd_4M : |f (x + r) + f (x - r) - 2 * f x| ≤ 4 * M := by
      have h1 := (abs_add_le _ _).trans (add_le_add (hf_bdd (x + r)) (hf_bdd (x - r)))
      have h2 := abs_sub (f (x + r) + f (x - r)) (2 * f x)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith [hf_bdd x]
    have hmin_ge : ρ ^ 2 ≤ min 1 (‖r‖ ^ 2) := le_min (by nlinarith) (by nlinarith)
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0)
    have hmul_c : (4 * M / ρ ^ 2) * ρ ^ 2 = 4 * M := div_mul_cancel₀ _ (pow_ne_zero 2 hρ_pos.ne')
    calc K r * |f (x + r) + f (x - r) - 2 * f x|
        ≤ K r * (4 * M) := mul_le_mul_of_nonneg_left hbdd_4M (hK.nonneg r)
      _ = (4 * M / ρ ^ 2) * ρ ^ 2 * K r := by rw [hmul_c]; ring
      _ ≤ (4 * M / ρ ^ 2) * (min 1 (‖r‖ ^ 2) * K r) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin_ge (hK.nonneg r))
            (div_nonneg (by positivity) (sq_nonneg ρ))
      _ ≤ C * (min 1 (‖r‖ ^ 2) * K r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlevy_nn

/-- Principal-value existence and symmetric second-difference formula for any Lévy kernel `K`
and any bounded $C^{1,1}_{\mathrm{loc}}$ function `f`. -/
theorem hasPVNonlocalOp_of_isLocC11 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K f : E → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K)
    (hK_meas : Measurable K)
    (hK_levy : Integrable (fun r ↦ min 1 (‖r‖ ^ 2) * K r))
    (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitzOn univ (fderiv ℝ f))
    {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) (x : E) :
    HasPVNonlocalOp K f x
      ((1 / 2 : ℝ) * ∫ r : E, K r * (f (x + r) + f (x - r) - 2 * f x)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have : Subsingleton E := hsub
    have hF_zero : ∀ r : E, K r * (f (x + r) + f (x - r) - 2 * f x) = 0 := fun r ↦ by
      rw [Subsingleton.elim r 0]; simp [add_zero, sub_zero, two_mul]
    have htrunc_zero : ∀ δ > 0, truncatedNonlocalOp K f x δ = 0 := fun δ hδ ↦ by
      rw [truncatedNonlocalOp_def]
      have hemp : (closedBall (0 : E) δ)ᶜ = ∅ := by
        ext r; simp [Subsingleton.elim r 0, mem_closedBall, hδ.le]
      rw [hemp, setIntegral_empty]
    simp_rw [hF_zero, integral_zero, mul_zero]
    rw [hasPVNonlocalOp_iff]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact (htrunc_zero δ hδ).symm)
  · have : Nontrivial E := hnt
    have hF_int := integrable_symmDiff_of_isLocC11 hK hK_meas hK_levy hf_diff hf_lip hf_bdd x
    let F : E → ℝ := fun r ↦ K r * (f (x + r) + f (x - r) - 2 * f x)
    have htrunc_eq : ∀ δ > 0, truncatedNonlocalOp K f x δ =
        (1 / 2 : ℝ) * ∫ r in (closedBall (0 : E) δ)ᶜ, F r := fun δ hδ ↦ by
      have hK_compl : IntegrableOn K (closedBall (0 : E) δ)ᶜ :=
        integrableOn_compl_closedBall_of_levy hK.nonneg hK_meas.aestronglyMeasurable hK_levy hδ
      have hf_plus : IntegrableOn (fun r ↦ K r * (f (x + r) - f x)) (closedBall (0 : E) δ)ᶜ :=
        integrableOn_mul_bounded isClosed_closedBall.measurableSet.compl hK_compl hK.nonneg
          ((hf_diff.continuous.comp (continuous_const.add continuous_id)).sub
            continuous_const).measurable.aestronglyMeasurable.restrict (C := 2 * M)
          fun r _ ↦ (abs_sub (f (x + r)) (f x)).trans (by linarith [hf_bdd (x + r), hf_bdd x])
      have hf_minus : IntegrableOn (fun r ↦ K r * (f (x - r) - f x)) (closedBall (0 : E) δ)ᶜ :=
        integrableOn_mul_bounded isClosed_closedBall.measurableSet.compl hK_compl hK.nonneg
          ((hf_diff.continuous.comp (continuous_const.sub continuous_id)).sub
            continuous_const).measurable.aestronglyMeasurable.restrict (C := 2 * M)
          fun r _ ↦ (abs_sub (f (x - r)) (f x)).trans (by linarith [hf_bdd (x - r), hf_bdd x])
      have hneg_eq : truncatedNonlocalOp K f x δ =
          ∫ r in (closedBall (0 : E) δ)ᶜ, K r * (f (x - r) - f x) := by
        rw [truncatedNonlocalOp_def, setIntegral_compl_closedBall_neg hK.neg]
        exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun r _ ↦ by
          simp [sub_eq_add_neg]
      have hsum : 2 * truncatedNonlocalOp K f x δ = ∫ r in (closedBall (0 : E) δ)ᶜ, F r := by
        calc 2 * truncatedNonlocalOp K f x δ
            = truncatedNonlocalOp K f x δ + truncatedNonlocalOp K f x δ := by ring
          _ = (∫ r in (closedBall (0 : E) δ)ᶜ, K r * (f (x + r) - f x)) +
                (∫ r in (closedBall (0 : E) δ)ᶜ, K r * (f (x - r) - f x)) := by
              conv_lhs => lhs; rw [truncatedNonlocalOp_def]
              conv_lhs => rhs; rw [hneg_eq]
          _ = ∫ r in (closedBall (0 : E) δ)ᶜ, F r := by
              rw [← integral_add hf_plus hf_minus]
              exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun r _ ↦ by
                dsimp [F]; ring
      linarith
    have htend_F : Tendsto (fun δ : ℝ ↦ ∫ r in (closedBall (0 : E) δ)ᶜ, F r)
        (𝓝[>] 0) (𝓝 (∫ r : E, F r)) := by
      let G : ℝ → E → ℝ := fun δ ↦ (closedBall (0 : E) δ)ᶜ.indicator F
      have hG_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G δ) volume :=
        Filter.Eventually.of_forall fun δ ↦
          (hF_int.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
      have h_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ r ∂volume, ‖G δ r‖ ≤ ‖F r‖ :=
        Filter.Eventually.of_forall fun δ ↦ Filter.Eventually.of_forall fun r ↦ by
          by_cases hr : r ∈ (closedBall (0 : E) δ)ᶜ <;> simp [G, hr]
      have h_lim : ∀ᵐ r ∂volume, Tendsto (fun δ ↦ G δ r) (𝓝[>] 0) (𝓝 (F r)) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with r hr
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hr)] with δ hδ
        have hmem : r ∈ (closedBall (0 : E) δ)ᶜ := by simp [mem_closedBall, dist_zero_right, hδ.2]
        simp [G, hmem]
      have ht := tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖F r‖) hG_meas h_bound
        hF_int.norm h_lim
      have h1 : (fun δ : ℝ ↦ ∫ r : E, G δ r) = fun δ ↦ ∫ r in (closedBall (0 : E) δ)ᶜ, F r :=
        funext fun δ ↦ integral_indicator isClosed_closedBall.measurableSet.compl
      rwa [h1] at ht
    rw [hasPVNonlocalOp_iff]
    refine (htend_F.const_mul (1 / 2 : ℝ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (htrunc_eq δ hδ).symm

/-- One-dimensional specialization of `hasPVNonlocalOp_of_isLocC11` using `deriv f` instead of
`fderiv ℝ f`. -/
theorem hasPVNonlocalOp_real_of_isLocC11
    {K₁ f : ℝ → ℝ} (hK : IsRadialNonnegAntitoneSingularKernel K₁)
    (hK_meas : Measurable K₁)
    (hK_levy : Integrable (fun w : ℝ ↦ min 1 (w ^ 2) * K₁ w))
    (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitzOn univ (deriv f))
    {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) (s : ℝ) :
    HasPVNonlocalOp K₁ f s
      ((1 / 2 : ℝ) * ∫ w : ℝ, K₁ w * (f (s + w) + f (s - w) - 2 * f s)) := by
  have hf_lip_fderiv : LocallyLipschitzOn univ (fderiv ℝ f) := by
    intro x hx
    obtain ⟨L, t, ht, hL⟩ := hf_lip hx
    refine ⟨L, t, ht, fun a ha b hb ↦ ?_⟩
    rw [(hf_diff a).hasDerivAt.hasFDerivAt.fderiv,
      (hf_diff b).hasDerivAt.hasFDerivAt.fderiv]
    change edist (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (deriv f a))
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (deriv f b)) ≤ L * edist a b
    rw [(ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).isometry.edist_eq]
    exact hL ha hb
  have hK_levy' : Integrable (fun w : ℝ ↦ min 1 (‖w‖ ^ 2) * K₁ w) :=
    hK_levy.congr (Filter.Eventually.of_forall fun w ↦ by simp [Real.norm_eq_abs, sq_abs])
  exact hasPVNonlocalOp_of_isLocC11 hK hK_meas hK_levy' hf_diff hf_lip_fderiv hf_bdd s

end LevyAndProjection

end Papers.arxiv_2507_19023
