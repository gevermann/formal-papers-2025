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

public import Papers.arxiv_2507_19023.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Non-local Modulus of Continuity on Euclidean Space

Proves the Euclidean nonlocal modulus-of-continuity theorem and its
one-dimensional sharpness remark of Andrews and Chen,
*Modulus of continuity for solutions of non-local heat equations* (`arXiv:2507.19023v5`): any
bounded continuous solution of the nonlocal heat equation $u_t = L u$ on
$\mathbb{R}^{n+1} \times (0, \infty)$ with a radially symmetric, nonnegative, nonincreasing
integrable kernel $\rho$ and a regularisation barrier $\Psi \ge 1$ with $\Psi(x) \to \infty$ and
$L\Psi \le K$ preserves a time-evolving modulus of continuity $\varphi(\cdot, t)$ solving the
one-dimensional reduced nonlocal heat inequality.

## Main declarations

* `Papers.arxiv_2507_19023.continuous_oddExtension`: global continuity of `oddExtension ω`
  from continuity of `ω` on `[0, ∞)` and `ω 0 = 0`.
* `Papers.arxiv_2507_19023.oddExtension_abs_le`: pointwise bound on `oddExtension ω` from a
  bound on `[0, ∞)`.
* `Papers.arxiv_2507_19023.sqrt_one_add_norm_sq_add_sub_le`: `1`-Lipschitz increment bound for
  `√(1 + ‖z‖ ^ 2)`.
* `Papers.arxiv_2507_19023.integrable_reducedKernel`: integrability of `reducedKernel ρ` from
  integrability of `ρ`.
* `Papers.arxiv_2507_19023.integrable_reducedKernel_mul_sub_of_bdd`: integrability of the 1D
  difference against `reducedKernel ρ` for bounded measurable functions.
* `Papers.arxiv_2507_19023.integrable_mul_sub_of_reducedKernel`: lifting integrability from
  `reducedKernel ρ` to `ℝⁿ⁺¹`.
* `Papers.arxiv_2507_19023.integral_mul_sub_eq_nonlocalOp_reducedKernel` and
  `Papers.arxiv_2507_19023.integral_mul_sub_eq_nonlocalOp_reducedKernel'`: 1D projection
  identities along a unit direction `e₁`.
* `Papers.arxiv_2507_19023.coupling_by_reflection_nonlocalOp_sub_le` and
  `Papers.arxiv_2507_19023.coupling_by_reflection_nonlocalOp_sub_le_barrier`: reusable
  coupling-by-reflection estimates bounding `nonlocalOp Set.univ ρ v y - nonlocalOp Set.univ ρ v x`.
* `Papers.arxiv_2507_19023.nonlocal_modulus_of_continuity_Rn`: modulus-of-continuity
  preservation on $\mathbb{R}^{n+1}$.
* `Papers.arxiv_2507_19023.planarExtension`,
  `Papers.arxiv_2507_19023.planarExtension_solves_nonlocal_heat`,
  `Papers.arxiv_2507_19023.planarExtension_isModulusOfContinuity`, and
  `Papers.arxiv_2507_19023.planarExtension_modulus_attained`: one-dimensional sharpness.

## Source correspondence

* `main.tex` (`\label{sec_fractionalheat_Rn}`, lines 303–613):
  * Reflection geometry:
    `coupling_by_reflection_nonlocalOp_sub_le`, `coupling_by_reflection_nonlocalOp_sub_le_barrier`.
  * 1D reduction: `integrable_reducedKernel`,
    `integral_mul_sub_eq_nonlocalOp_reducedKernel`, `integral_mul_sub_eq_nonlocalOp_reducedKernel'`.
  * `\label{thm_modulus_Rn}` — `nonlocal_modulus_of_continuity_Rn`.
  * `\label{rem:one_dimensional_sharpness}` — `planarExtension`,
    `planarExtension_solves_nonlocal_heat`, `planarExtension_isModulusOfContinuity`,
    `planarExtension_modulus_attained`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

section OddExtensionAndPenalty

/-- Global continuity of `oddExtension ω` from continuity of `ω` on `[0, ∞)` and `ω 0 = 0`. -/
theorem continuous_oddExtension {ω : ℝ → ℝ}
    (hcont : ContinuousOn ω (Ici 0)) (h0 : ω 0 = 0) :
    Continuous (oddExtension ω) := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hmem : -r ∈ Ioi (0 : ℝ) := neg_pos.mpr hr
    have hcont_neg : ContinuousAt ω (-r) :=
      (hcont.continuousWithinAt (Ioi_subset_Ici_self hmem)).continuousAt (Ici_mem_nhds hmem)
    refine ((hcont_neg.comp continuous_neg.continuousAt).neg).congr ?_
    filter_upwards [Iio_mem_nhds hr] with x hx
    exact (oddExtension_of_neg ω hx).symm
  · exact continuousAt_oddExtension (hcont.continuousWithinAt self_mem_Ici) h0
  · have hcont_pos : ContinuousAt ω r :=
      (hcont.continuousWithinAt (Ioi_subset_Ici_self hr)).continuousAt (Ici_mem_nhds hr)
    refine hcont_pos.congr ?_
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (oddExtension_of_nonneg ω (le_of_lt hx)).symm

/-- Pointwise bound on `oddExtension ω` from a bound on `ω` on `[0, ∞)`. -/
theorem oddExtension_abs_le {ω : ℝ → ℝ} {M : ℝ} (hω : ∀ r, 0 ≤ r → |ω r| ≤ M) (r : ℝ) :
    |oddExtension ω r| ≤ M := by
  rcases le_total 0 r with hr | hr
  · rw [oddExtension_of_nonneg ω hr]; exact hω r hr
  · rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [oddExtension_zero]; exact hω 0 le_rfl
    · rw [oddExtension_of_neg ω hlt, abs_neg]; exact hω (-r) (neg_nonneg.mpr hr)

/-- `1`-Lipschitz increment bound `√(1 + ‖a + b‖ ^ 2) - √(1 + ‖a‖ ^ 2) ≤ ‖b‖` in an inner
product space. -/
theorem sqrt_one_add_norm_sq_add_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    √(1 + ‖a + b‖ ^ 2) - √(1 + ‖a‖ ^ 2) ≤ ‖b‖ := by
  have ha : ‖a‖ ≤ √(1 + ‖a‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg a)).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖a‖]))
  have hinner : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 1 + ‖a + b‖ ^ 2 ≤ (√(1 + ‖a‖ ^ 2) + ‖b‖) ^ 2 := by
    rw [norm_add_sq_real, add_sq, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg b]
  linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩]

private lemma oddExtension_neg_of_ne_zero {φ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    oddExtension φ (-r) = -oddExtension φ r := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [oddExtension_of_neg φ h, oddExtension_of_nonneg φ (neg_pos.mpr h).le, neg_neg]
  · rw [oddExtension_of_nonneg φ h.le, oddExtension_of_neg φ (neg_lt_zero.mpr h), neg_neg]

end OddExtensionAndPenalty

section ReflectionGeometry

private def unitDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : E :=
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

private lemma inner_sub_unitDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) : ⟪y - x, unitDir x y⟫ = ‖y - x‖ := by
  conv_lhs => rw [sub_eq_norm_smul_unitDir hxy]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, unitDir_norm hxy, one_pow, mul_one]

private def orthoReflect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ {e})ᗮ.reflection

private lemma orthoReflect_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (r : E) : orthoReflect e r = r - (2 * ⟪r, e⟫) • e := by
  rw [orthoReflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm]
  simp only [he, one_pow, RCLike.ofReal_one, div_one, two_smul]; module

private lemma inner_orthoReflect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (r : E) : ⟪orthoReflect e r, e⟫ = -⟪r, e⟫ := by
  rw [orthoReflect_apply he, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]; ring

private lemma orthoReflect_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) : orthoReflect e e = -e := by
  rw [orthoReflect_apply he, real_inner_self_eq_norm_sq, he, one_pow, mul_one]; module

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

private lemma orthoReflect_sub_eq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) : orthoReflect (unitDir x y) (y - x) = -(y - x) := by
  conv_lhs => rw [sub_eq_norm_smul_unitDir hxy]
  rw [map_smul, orthoReflect_self (unitDir_norm hxy), smul_neg, ← sub_eq_norm_smul_unitDir hxy]

private lemma coupleMap_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) (r : E) : coupleMap x y (coupleMap x y r) = r := by
  rw [coupleMap_apply, coupleMap_apply, map_add, orthoReflect_sub_eq_neg hxy, orthoReflect,
    Submodule.reflection_reflection]; abel

private lemma x_add_eq_y_add_orthoReflect_coupleMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hxy : x ≠ y) (r : E) :
    x + r = y + orthoReflect (unitDir x y) (coupleMap x y r) := by
  rw [y_add_orthoReflect_eq, coupleMap_involutive hxy]

private lemma inner_coupleMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) (r : E) :
    ⟪coupleMap x y r, unitDir x y⟫ = ‖y - x‖ - ⟪r, unitDir x y⟫ := by
  rw [coupleMap_apply, inner_add_left, inner_sub_unitDir hxy,
    inner_orthoReflect (unitDir_norm hxy)]; ring

private lemma norm_coupleMap_ge_of_mem_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y r : E} (hxy : x ≠ y)
    (hr : ⟪r, unitDir x y⟫ < ‖y - x‖ / 2) : ‖r‖ ≤ ‖coupleMap x y r‖ := by
  have hsq : ‖r‖ ^ 2 ≤ ‖coupleMap x y r‖ ^ 2 := by
    have hmap : coupleMap x y r = orthoReflect (unitDir x y) (r - (y - x)) := by
      rw [coupleMap_apply, map_sub, orthoReflect_sub_eq_neg hxy]; abel
    rw [hmap, LinearIsometryEquiv.norm_map, norm_sub_sq_real]
    have hinner : ⟪r, y - x⟫ = ‖y - x‖ * ⟪r, unitDir x y⟫ := by
      conv_lhs => rw [sub_eq_norm_smul_unitDir hxy]
      rw [real_inner_smul_right]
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
      _ = (‖y - x‖ - 2 * ⟪r, unitDir x y⟫) • unitDir x y := by
          conv_lhs => lhs; rw [sub_eq_norm_smul_unitDir hxy]
          rw [← sub_smul]
      _ = (2 * (‖y - x‖ / 2 - ⟪r, unitDir x y⟫)) • unitDir x y := by congr 1; ring
  rw [hvec, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

end ReflectionGeometry

section Projection1D

private lemma fin_succ_orthonormal {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let he₁_ne : e₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₁; norm_num at he₁
    let bOrth := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n he₁_ne
    Orthonormal ℝ (Fin.cons e₁ (fun i : Fin n ↦ (bOrth i : EuclideanSpace ℝ (Fin (n + 1))))) := by
  intro _ he₁_ne bOrth
  rw [orthonormal_iff_ite]
  intro i j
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
    have hcard :
        Module.finrank ℝ (Submodule.span ℝ (Set.range v)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  OrthonormalBasis.mk hon hsp

private lemma orthonormalBasisWithFirst_zero {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1) :
    orthonormalBasisWithFirst he₁ 0 = e₁ := by
  simp [orthonormalBasisWithFirst, OrthonormalBasis.coe_mk]

private def prodToEuclid {n : ℕ} :
    ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))

private lemma prodToEuclid_apply {n : ℕ} (wp : ℝ × EuclideanSpace ℝ (Fin n)) :
    prodToEuclid wp =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) wp.1 fun i ↦ wp.2 i) := by
  change MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        (wp.1, fun i ↦ wp.2 i)) = _
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]; rfl

private lemma measurePreserving_prodToEuclid (n : ℕ) :
    MeasurePreserving (prodToEuclid (n := n)) (volume.prod volume) volume :=
  (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n + 1))).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm)).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)))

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
    ‖coordProdEquiv he₁ wp‖ =
      ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) wp.1 fun i ↦ wp.2 i)‖ := by
  simp only [coordProdEquiv, MeasurableEquiv.trans_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv, LinearIsometryEquiv.norm_map]
  rw [prodToEuclid_apply]

private lemma inner_coordProdEquiv {n : ℕ}
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    (wp : ℝ × EuclideanSpace ℝ (Fin n)) :
    ⟪coordProdEquiv he₁ wp, e₁⟫ = wp.1 := by
  simp only [coordProdEquiv, MeasurableEquiv.trans_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv]
  have h0 : ⟪(orthonormalBasisWithFirst he₁).repr.symm (prodToEuclid wp),
      orthonormalBasisWithFirst he₁ 0⟫ = wp.1 := by
    rw [real_inner_comm, ← OrthonormalBasis.repr_apply_apply,
      LinearIsometryEquiv.apply_symm_apply, prodToEuclid_apply]; rfl
  simpa [orthonormalBasisWithFirst_zero he₁] using h0

/-- Integrability of the 1D projected kernel `reducedKernel ρ` from integrability of `ρ`. -/
theorem integrable_reducedKernel {n : ℕ} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ_int : Integrable ρ) : Integrable (reducedKernel ρ) := by
  have hcomp : Integrable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦ ρ (prodToEuclid wp))
      (volume.prod volume) :=
    ((measurePreserving_prodToEuclid n).integrable_comp_emb
      prodToEuclid.measurableEmbedding).mpr hρ_int
  refine hcomp.integral_prod_left.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [reducedKernel_def]; simp_rw [prodToEuclid_apply]

/-- Integrability of `w ↦ reducedKernel ρ w * (f (s + w) - f s)` when `ρ ∈ L¹` and `f` is
bounded measurable. -/
theorem integrable_reducedKernel_mul_sub_of_bdd {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bdd : ∀ x, |f x| ≤ Mf) (s : ℝ) :
    Integrable (fun w ↦ reducedKernel ρ w * (f (s + w) - f s)) := by
  have hrk_int := integrable_reducedKernel hρ_int
  refine Integrable.mono' (hrk_int.const_mul (2 * Mf)) ?_ (Filter.Eventually.of_forall fun w ↦ ?_)
  · exact hrk_int.aestronglyMeasurable.mul
      ((hf_meas.comp (measurable_const.add measurable_id)).sub
        measurable_const).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reducedKernel_nonneg hρ.nonneg w)]
    have hsub : |f (s + w) - f s| ≤ 2 * Mf :=
      (abs_sub _ _).trans (by linarith [hf_bdd (s + w), hf_bdd s])
    have hM : 0 ≤ Mf := (abs_nonneg _).trans (hf_bdd 0)
    nlinarith [reducedKernel_nonneg hρ.nonneg w]

/-- Integrability of `r ↦ ρ r * (f (s - ⟪r, e₁⟫) - f s)` on $\mathbb{R}^{n+1}$ from
integrability of the 1D projected difference `w ↦ reducedKernel ρ w * (f (s + w) - f s)`. -/
theorem integrable_mul_sub_of_reducedKernel {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (s : ℝ)
    (hf_int : Integrable (fun w ↦ reducedKernel ρ w * (f (s + w) - f s))) :
    Integrable (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦ ρ r * (f (s - ⟪r, e₁⟫) - f s)) := by
  let negMap : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hsub_int : Integrable (fun w ↦ reducedKernel ρ w * (f (s - w) - f s)) := by
    refine ((negMap.measurePreserving.integrable_comp_emb
      negMap.toHomeomorph.measurableEmbedding).mpr hf_int).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hn : negMap w = -w := rfl
    dsimp only [Function.comp_apply]
    rw [hn, reducedKernel_neg hρ w, ← sub_eq_add_neg]
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun wp ↦ ρ (prodToEuclid wp) * (f (s - wp.1) - f s)
  have hcomp_ρ : Integrable (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦ ρ (prodToEuclid wp))
      (volume.prod volume) :=
    ((measurePreserving_prodToEuclid n).integrable_comp_emb
      prodToEuclid.measurableEmbedding).mpr hρ_int
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    hcomp_ρ.aestronglyMeasurable.mul
      ((hf_meas.comp (measurable_const.sub measurable_fst)).sub
        measurable_const).aestronglyMeasurable
  have hF_prod : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hF_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [hcomp_ρ.prod_right_ae] with w hw
      exact hw.mul_const (f (s - w) - f s)
    · refine hsub_int.norm.congr (Filter.Eventually.of_forall fun w ↦ ?_)
      have hrk_nn : 0 ≤ reducedKernel ρ w := reducedKernel_nonneg hρ.nonneg w
      have h_eq : (fun p : EuclideanSpace ℝ (Fin n) ↦ ‖F (w, p)‖) =
          fun p ↦ ρ (prodToEuclid (w, p)) * |f (s - w) - f s| := by
        ext p; dsimp [F]; simp only [abs_mul, abs_of_nonneg (hρ.nonneg _)]
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrk_nn]
      simp_rw [h_eq, integral_mul_const]
      rw [reducedKernel_def]; simp_rw [prodToEuclid_apply]
  have hcomp_eq : ((fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ρ r * (f (s - ⟪r, e₁⟫) - f s)) ∘ coordProdEquiv he₁) = F := by
    ext ⟨w, p⟩; dsimp [F]
    rw [inner_coordProdEquiv he₁ (w, p),
      hρ.eq_of_norm_eq ((norm_coordProdEquiv he₁ (w, p)).trans
        (congrArg norm (prodToEuclid_apply (w, p))).symm)]
  exact ((measurePreserving_coordProdEquiv he₁).integrable_comp_emb
    (coordProdEquiv he₁).measurableEmbedding).mp (hcomp_eq.symm ▸ hF_prod)

/-- One-dimensional reduction along any unit direction `e₁` assuming integrability of the
1D projected difference `w ↦ reducedKernel ρ w * (f (s + w) - f s)`. -/
theorem integral_mul_sub_eq_nonlocalOp_reducedKernel' {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (s : ℝ)
    (hf_int : Integrable (fun w ↦ reducedKernel ρ w * (f (s + w) - f s))) :
    (∫ r : EuclideanSpace ℝ (Fin (n + 1)), ρ r * (f (s - ⟪r, e₁⟫) - f s)) =
      nonlocalOp Set.univ (reducedKernel ρ) f s := by
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun r ↦ ρ r * (f (s - ⟪r, e₁⟫) - f s)
  have hg_int : Integrable g := integrable_mul_sub_of_reducedKernel hρ hρ_int he₁ hf_meas s hf_int
  have hcomp_eq : (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦ g (coordProdEquiv he₁ wp)) =
      fun wp ↦ ρ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) wp.1 fun i ↦ wp.2 i)) *
        (f (s - wp.1) - f s) := by
    ext ⟨w, p⟩; dsimp [g]
    rw [inner_coordProdEquiv he₁ (w, p), hρ.eq_of_norm_eq (norm_coordProdEquiv he₁ (w, p))]
  have hcomp_int : Integrable
      (fun wp : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ρ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) wp.1 fun i ↦ wp.2 i)) *
          (f (s - wp.1) - f s)) (volume.prod volume) := by
    rw [← hcomp_eq]
    exact ((measurePreserving_coordProdEquiv he₁).integrable_comp_emb
      (coordProdEquiv he₁).measurableEmbedding).mpr hg_int
  have h1 : (∫ r, g r) = ∫ wp : ℝ × EuclideanSpace ℝ (Fin n), g (coordProdEquiv he₁ wp) := by
    rw [Measure.volume_eq_prod]
    exact ((measurePreserving_coordProdEquiv he₁).integral_comp' g).symm
  rw [h1, Measure.volume_eq_prod, hcomp_eq, integral_prod _ hcomp_int]
  have h2 : (∫ w : ℝ, ∫ p : EuclideanSpace ℝ (Fin n),
        ρ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) w fun i ↦ p i)) * (f (s - w) - f s)) =
      ∫ w : ℝ, reducedKernel ρ w * (f (s - w) - f s) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [integral_mul_const, reducedKernel_def]
  rw [h2]
  let negMap : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hneg : (∫ w : ℝ, reducedKernel ρ w * (f (s - w) - f s)) =
      ∫ ξ : ℝ, reducedKernel ρ ξ * (f (s + ξ) - f s) := by
    rw [← negMap.measurePreserving.integral_comp negMap.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hneg_val : negMap ξ = -ξ := rfl
    dsimp only; rw [hneg_val, reducedKernel_neg hρ ξ, sub_neg_eq_add]
  rw [hneg, nonlocalOp_def, setIntegral_univ]
  let shift : ℝ ≃ᵃⁱ[ℝ] ℝ := AffineIsometryEquiv.vaddConst ℝ s
  conv_rhs => rw [← shift.measurePreserving.integral_comp shift.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hs_val : shift ξ = s + ξ := by change ξ +ᵥ s = s + ξ; rw [vadd_eq_add, add_comm]
  dsimp only; rw [hs_val, add_sub_cancel_left]

/-- One-dimensional reduction along any unit direction `e₁` for a radially symmetric,
nonnegative, nonincreasing integrable kernel `ρ` and a bounded measurable `f : ℝ → ℝ`. -/
theorem integral_mul_sub_eq_nonlocalOp_reducedKernel {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {e₁ : EuclideanSpace ℝ (Fin (n + 1))} (he₁ : ‖e₁‖ = 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bdd : ∀ x, |f x| ≤ Mf) (s : ℝ) :
    (∫ r : EuclideanSpace ℝ (Fin (n + 1)), ρ r * (f (s - ⟪r, e₁⟫) - f s)) =
      nonlocalOp Set.univ (reducedKernel ρ) f s :=
  integral_mul_sub_eq_nonlocalOp_reducedKernel' hρ hρ_int he₁ hf_meas s
    (integrable_reducedKernel_mul_sub_of_bdd hρ hρ_int hf_meas hf_bdd s)

end Projection1D

section CouplingByReflection

private lemma coupling_by_reflection_core
    {n : ℕ} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv_meas : AEStronglyMeasurable v volume)
    {Mv : ℝ} (hv_bdd : ∀ z, |v z| ≤ Mv)
    {ω : ℝ → ℝ}
    (hω_meas : Measurable (oddExtension ω))
    {P : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hxy : x ≠ y)
    (hω_int : Integrable (fun w ↦ reducedKernel ρ w *
      (oddExtension ω (‖y - x‖ / 2 + w) - oddExtension ω (‖y - x‖ / 2))))
    (hPx_int : Integrable (fun r ↦ ρ r * P (x + r)))
    (hPy_int : Integrable (fun r ↦ ρ r * P (y + orthoReflect (unitDir x y) r)))
    {C ε : ℝ} (hC : 0 ≤ C)
    (h_upper : ∀ a b, v b - v a ≤ 2 * ω (‖b - a‖ / 2) + C + ε * (P a + P b))
    (h_lower : 2 * ω (‖y - x‖ / 2) + C + ε * (P x + P y) ≤ v y - v x)
    {err : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hint_err : Integrable err)
    (hL_err : ∀ r, ε * ((P (x + r) - P x) +
      (P (y + orthoReflect (unitDir x y) r) - P y)) * ρ r ≤ err r)
    (hR_err : ∀ r, -(ε * (P (x + r) +
      P (y + orthoReflect (unitDir x y) r) + P x + P y)) * ρ r ≤ err r) :
    nonlocalOp Set.univ ρ v y - nonlocalOp Set.univ ρ v x ≤
      2 * nonlocalOp Set.univ (reducedKernel ρ) (oddExtension ω) (‖y - x‖ / 2) +
        ∫ r, err r := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e₁ : E := unitDir x y
  let he₁ : ‖e₁‖ = 1 := unitDir_norm hxy
  let R : E ≃ₗᵢ[ℝ] E := orthoReflect e₁
  let g : E ≃ᵃⁱ[ℝ] E := coupleMap x y
  let s : ℝ := ‖y - x‖ / 2
  have hs_nonneg : 0 ≤ s := div_nonneg (norm_nonneg _) (by norm_num)
  have hMv : 0 ≤ Mv := (abs_nonneg _).trans (hv_bdd 0)
  let mapY : E ≃ᵃⁱ[ℝ] E :=
    R.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ y)
  let mapX : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ x
  have hmapY_apply : ∀ r : E, mapY r = y + R r := fun r ↦ by
    change R r +ᵥ y = y + R r; rw [vadd_eq_add]; exact _root_.add_comm _ _
  have hmapX_apply : ∀ r : E, mapX r = x + r := fun r ↦ by
    change r +ᵥ x = x + r; rw [vadd_eq_add]; exact _root_.add_comm _ _
  have hLy : nonlocalOp Set.univ ρ v y = ∫ r : E, ρ r * (v (y + R r) - v y) := by
    rw [nonlocalOp_def, setIntegral_univ,
      ← mapY.measurePreserving.integral_comp mapY.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [hmapY_apply, add_sub_cancel_left, hρ.comp_linearIsometryEquiv R r]
  have hLx : nonlocalOp Set.univ ρ v x = ∫ r : E, ρ r * (v (x + r) - v x) := by
    rw [nonlocalOp_def, setIntegral_univ,
      ← mapX.measurePreserving.integral_comp mapX.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [hmapX_apply, add_sub_cancel_left]
  have hint_v_mk : ∀ {w : E → ℝ}, AEStronglyMeasurable w volume → (∀ r, |w r| ≤ 2 * Mv) →
      Integrable (fun r : E ↦ ρ r * w r) := fun hw_meas hw_bdd ↦ by
    refine Integrable.mono' (hρ_int.const_mul (2 * Mv))
      (hρ_int.aestronglyMeasurable.mul hw_meas) (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg r)]
    exact mul_comm (2 * Mv) (ρ r) ▸ mul_le_mul_of_nonneg_left (hw_bdd r) (hρ.nonneg r)
  have hv_y_meas : AEStronglyMeasurable (fun r : E ↦ v (y + R r)) volume := by
    simpa [Function.comp_def, hmapY_apply] using
      hv_meas.comp_quasiMeasurePreserving mapY.measurePreserving.quasiMeasurePreserving
  have hv_x_meas : AEStronglyMeasurable (fun r : E ↦ v (x + r)) volume := by
    simpa [Function.comp_def, hmapX_apply] using
      hv_meas.comp_quasiMeasurePreserving mapX.measurePreserving.quasiMeasurePreserving
  have hint_vy : Integrable (fun r : E ↦ ρ r * (v (y + R r) - v y)) :=
    hint_v_mk (hv_y_meas.sub aestronglyMeasurable_const) fun r ↦
      (abs_sub _ _).trans (by linarith [hv_bdd (y + R r), hv_bdd y])
  have hint_vx : Integrable (fun r : E ↦ ρ r * (v (x + r) - v x)) :=
    hint_v_mk (hv_x_meas.sub aestronglyMeasurable_const) fun r ↦
      (abs_sub _ _).trans (by linarith [hv_bdd (x + r), hv_bdd x])
  have hint_vdiff : Integrable (fun r : E ↦ ρ r * (v (y + R r) - v (x + r))) :=
    hint_v_mk (hv_y_meas.sub hv_x_meas) fun r ↦
      (abs_sub _ _).trans (by linarith [hv_bdd (y + R r), hv_bdd (x + r)])
  have hint_vxy : Integrable (fun r : E ↦ ρ r * (v y - v x)) := hρ_int.mul_const _
  have hsub_eq : nonlocalOp Set.univ ρ v y - nonlocalOp Set.univ ρ v x =
      (∫ r : E, ρ r * (v (y + R r) - v (x + r))) - ∫ r : E, ρ r * (v y - v x) := by
    rw [hLy, hLx, ← integral_sub hint_vy hint_vx, ← integral_sub hint_vdiff hint_vxy]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by ring)
  let S : Set E := {r | ⟪r, e₁⟫ = s}
  let Lset : Set E := {r | ⟪r, e₁⟫ < s}
  let Rset : Set E := {r | s < ⟪r, e₁⟫}
  have hinner_cont : Continuous (fun r : E ↦ ⟪r, e₁⟫) := continuous_id.inner continuous_const
  have hL_meas : MeasurableSet Lset := (isOpen_lt hinner_cont continuous_const).measurableSet
  have hR_meas : MeasurableSet Rset := (isOpen_lt continuous_const hinner_cont).measurableSet
  have hS_null : volume S = 0 := Measure.addHaar_setOf_inner_eq volume (unitDir_ne_zero hxy) s
  have hL_pre : g ⁻¹' Rset = Lset := by
    ext r; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Rset, Lset, g, e₁, s]
    rw [inner_coupleMap hxy r]; constructor <;> intro hr <;> linarith
  have hsplit_univ : ∀ {F : E → ℝ}, Integrable F →
      (∫ r : E, F r) = (∫ r in Lset, F r) + ∫ r in Rset, F r := fun hF ↦ by
    have hdisj : Disjoint Lset Rset := Set.disjoint_left.mpr fun r hL hR ↦ by
      simp only [Set.mem_ofPred_eq, Lset, Rset] at hL hR; linarith
    have hunion : Lset ∪ Rset =ᵐ[volume] (Set.univ : Set E) := by
      have hcomp : (Lset ∪ Rset)ᶜ = S := by
        ext r; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Lset, Rset, S]
        exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hgt ↦ h (Or.inr hgt))
          (not_lt.mp fun hlt ↦ h (Or.inl hlt)), fun heq h ↦ by rcases h with h | h <;> linarith⟩
      exact ae_eq_univ.mpr <| by rw [hcomp]; exact hS_null
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union hdisj hR_meas hF.integrableOn hF.integrableOn]
  have hmp_g : MeasurePreserving g volume volume := g.measurePreserving
  have hme_g : MeasurableEmbedding g := g.toHomeomorph.measurableEmbedding
  have hR_to_L : ∀ {F : E → ℝ}, (∫ r in Rset, F r) = ∫ r in Lset, F (g r) := fun {F} ↦ by
    rw [← hL_pre]; exact (hmp_g.setIntegral_preimage_emb hme_g F Rset).symm
  have hint_g_vdiff : Integrable (fun r : E ↦ ρ (g r) * (v (y + R r) - v (x + r))) := by
    refine (((hmp_g.integrable_comp_emb hme_g).mpr hint_vdiff).neg).congr
      (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [Pi.neg_apply, Function.comp_apply]
    rw [← x_add_eq_y_add_orthoReflect_coupleMap hxy r, ← y_add_orthoReflect_eq]; ring
  have hcombine_v : (∫ r : E, ρ r * (v (y + R r) - v (x + r))) =
      ∫ r in Lset, (ρ r - ρ (g r)) * (v (y + R r) - v (x + r)) := by
    rw [hsplit_univ hint_vdiff]
    have hR_eq : (∫ r in Rset, ρ r * (v (y + R r) - v (x + r))) =
        - ∫ r in Lset, ρ (g r) * (v (y + R r) - v (x + r)) := by
      rw [hR_to_L, ← integral_neg]
      refine setIntegral_congr_fun hL_meas fun r _ ↦ ?_
      rw [← x_add_eq_y_add_orthoReflect_coupleMap hxy r, ← y_add_orthoReflect_eq]; ring
    rw [hR_eq, ← sub_eq_add_neg, ← integral_sub hint_vdiff.integrableOn hint_g_vdiff.integrableOn]
    exact setIntegral_congr_fun hL_meas fun r _ ↦ by ring
  have h_diff_int : Integrable
      (fun r : E ↦ ρ r * (oddExtension ω (s - ⟪r, e₁⟫) - oddExtension ω s)) :=
    integrable_mul_sub_of_reducedKernel hρ hρ_int he₁ hω_meas s hω_int
  have hint_rho_odd : Integrable (fun r : E ↦ ρ r * oddExtension ω (s - ⟪r, e₁⟫)) :=
    (h_diff_int.add (hρ_int.mul_const (oddExtension ω s))).congr
      (Filter.Eventually.of_forall fun r ↦ by dsimp [Pi.add_def]; ring)
  let Bfn : ℝ → E → ℝ := fun a r ↦
    a * oddExtension ω (s - ⟪r, e₁⟫) + C + ε * (P (x + r) + P (y + R r))
  have hint_Bfn : ∀ a : ℝ, Integrable (fun r : E ↦ ρ r * Bfn a r) := fun a ↦ by
    have h1 : (fun r : E ↦ ρ r * Bfn a r) = fun r : E ↦
        (a * (ρ r * oddExtension ω (s - ⟪r, e₁⟫)) + C * ρ r) +
          ε * (ρ r * P (x + r) + ρ r * P (y + R r)) := by ext r; dsimp [Bfn]; ring
    rw [h1]
    exact ((hint_rho_odd.const_mul a).add (hρ_int.const_mul C)).add
      ((hPx_int.add hPy_int).const_mul ε)
  have hint_rho_B := hint_Bfn 2
  have hint_rho_B_alt := hint_Bfn (-2)
  have hint_g_B : Integrable (fun r : E ↦ ρ (g r) * Bfn 2 r) := by
    have hrho_g : Integrable (fun r : E ↦ ρ (g r)) :=
      (hmp_g.integrable_comp_emb hme_g).mpr hρ_int
    have h_g_odd : Integrable (fun r : E ↦ ρ (g r) * oddExtension ω (s - ⟪r, e₁⟫)) := by
      have hae : ∀ᵐ r ∂volume, r ∉ S := ae_iff.mpr <| by simpa [compl_compl] using hS_null
      refine (((hmp_g.integrable_comp_emb hme_g).mpr hint_rho_odd).neg).congr ?_
      filter_upwards [hae] with r hr
      have hne : s - ⟪r, e₁⟫ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hr h.symm)
      dsimp only [Pi.neg_apply, Function.comp_apply]
      have hgm : s - ⟪g r, e₁⟫ = -(s - ⟪r, e₁⟫) := by
        dsimp [g, s, e₁]; rw [inner_coupleMap hxy r]; ring
      rw [hgm, oddExtension_neg_of_ne_zero hne]; ring
    have h_g_P : Integrable (fun r : E ↦ ρ (g r) * (P (x + r) + P (y + R r))) := by
      have hP_sum : Integrable (fun r : E ↦ ρ r * (P (x + r) + P (y + R r))) :=
        (hPx_int.add hPy_int).congr (Filter.Eventually.of_forall fun r ↦ by
          dsimp [Pi.add_def]; ring)
      refine ((hmp_g.integrable_comp_emb hme_g).mpr hP_sum).congr
        (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [← x_add_eq_y_add_orthoReflect_coupleMap hxy r, ← y_add_orthoReflect_eq, add_comm (P _)]
    have h1 : (fun r : E ↦ ρ (g r) * Bfn 2 r) = fun r : E ↦
        (2 * (ρ (g r) * oddExtension ω (s - ⟪r, e₁⟫)) + C * ρ (g r)) +
          ε * (ρ (g r) * (P (x + r) + P (y + R r))) := by ext r; dsimp [Bfn]; ring
    rw [h1]
    exact ((h_g_odd.const_mul 2).add (hrho_g.const_mul C)).add (h_g_P.const_mul ε)
  have hmono_L : (∫ r in Lset, (ρ r - ρ (g r)) * (v (y + R r) - v (x + r))) ≤
      (∫ r in Lset, ρ r * Bfn 2 r) - ∫ r in Lset, ρ (g r) * Bfn 2 r := by
    have hle_on : ∀ r ∈ Lset,
        (ρ r - ρ (g r)) * (v (y + R r) - v (x + r)) ≤ ρ r * Bfn 2 r - ρ (g r) * Bfn 2 r := by
      intro r hr; simp only [Set.mem_ofPred_eq, Lset] at hr
      have hker : 0 ≤ ρ r - ρ (g r) :=
        sub_nonneg.mpr (hρ.antitone_norm (norm_coupleMap_ge_of_mem_left hxy hr))
      have hdiff_pos : 0 ≤ s - ⟪r, e₁⟫ := sub_nonneg.mpr hr.le
      have hup0 := h_upper (x + r) (y + R r)
      have hnorm : ‖(y + R r) - (x + r)‖ / 2 = s - ⟪r, e₁⟫ := by
        rw [norm_half_diff_eq hxy r, abs_of_nonneg hdiff_pos]
      rw [hnorm, ← oddExtension_of_nonneg ω hdiff_pos] at hup0
      have hmul := mul_le_mul_of_nonneg_left hup0 hker
      dsimp [Bfn] at hmul ⊢; linarith
    have hint_lhs : IntegrableOn
        (fun r : E ↦ (ρ r - ρ (g r)) * (v (y + R r) - v (x + r))) Lset :=
      (hint_vdiff.sub hint_g_vdiff).integrableOn.congr_fun
        (fun r _ ↦ by dsimp [Pi.sub_def]; ring) hL_meas
    calc (∫ r in Lset, (ρ r - ρ (g r)) * (v (y + R r) - v (x + r)))
        ≤ ∫ r in Lset, (ρ r * Bfn 2 r - ρ (g r) * Bfn 2 r) :=
          setIntegral_mono_on hint_lhs (hint_rho_B.sub hint_g_B).integrableOn hL_meas hle_on
      _ = (∫ r in Lset, ρ r * Bfn 2 r) - ∫ r in Lset, ρ (g r) * Bfn 2 r :=
          integral_sub hint_rho_B.integrableOn hint_g_B.integrableOn
  have hL_B_eq_R : (∫ r in Lset, ρ (g r) * Bfn 2 r) = ∫ r in Rset, ρ r * Bfn (-2) r := by
    rw [hR_to_L]
    refine setIntegral_congr_fun hL_meas fun r hr ↦ ?_
    simp only [Set.mem_ofPred_eq, Lset] at hr
    have hg_diff : s - ⟪g r, e₁⟫ = -(s - ⟪r, e₁⟫) := by
      dsimp [g, s, e₁]; rw [inner_coupleMap hxy r]; ring
    have hodd_g : oddExtension ω (s - ⟪g r, e₁⟫) = -oddExtension ω (s - ⟪r, e₁⟫) := by
      rw [oddExtension_of_neg ω (by linarith), oddExtension_of_nonneg ω (sub_pos.mpr hr).le,
        hg_diff, neg_neg]
    dsimp [Bfn]
    rw [hodd_g, ← x_add_eq_y_add_orthoReflect_coupleMap hxy r, ← y_add_orthoReflect_eq,
      add_comm (P (y + R r))]
    ring
  let L0 : ℝ := 2 * oddExtension ω s + C + ε * (P x + P y)
  have hlower_int : ∫ r : E, ρ r * L0 ≤ ∫ r : E, ρ r * (v y - v x) := by
    refine integral_mono (hρ_int.mul_const L0) hint_vxy fun r ↦
      mul_le_mul_of_nonneg_left ?_ (hρ.nonneg r)
    dsimp [L0]; rw [oddExtension_of_nonneg ω hs_nonneg]; exact h_lower
  have hcombine_est : nonlocalOp Set.univ ρ v y - nonlocalOp Set.univ ρ v x ≤
      ((∫ r in Lset, ρ r * Bfn 2 r) - ∫ r in Rset, ρ r * Bfn (-2) r) -
        ((∫ r in Lset, ρ r * L0) + ∫ r in Rset, ρ r * L0) := by
    rw [← hsplit_univ (hρ_int.mul_const L0), hsub_eq, hcombine_v]; linarith
  let target : E → ℝ := fun r ↦
    2 * (ρ r * (oddExtension ω (s - ⟪r, e₁⟫) - oddExtension ω s)) + err r
  have hint_target : Integrable target := (h_diff_int.const_mul 2).add hint_err
  have hL_bound :
      (∫ r in Lset, ρ r * Bfn 2 r) - (∫ r in Lset, ρ r * L0) ≤ ∫ r in Lset, target r := by
    rw [← integral_sub hint_rho_B.integrableOn (hρ_int.mul_const L0).integrableOn]
    refine setIntegral_mono_on (hint_rho_B.sub (hρ_int.mul_const L0)).integrableOn
      hint_target.integrableOn hL_meas fun r _ ↦ ?_
    have hid : ρ r * Bfn 2 r - ρ r * L0 =
        2 * (ρ r * (oddExtension ω (s - ⟪r, e₁⟫) - oddExtension ω s)) +
          ε * ((P (x + r) - P x) + (P (y + R r) - P y)) * ρ r := by
      dsimp [Bfn, L0]; ring
    dsimp [target]; linarith [hL_err r]
  have hR_bound :
      -(∫ r in Rset, ρ r * Bfn (-2) r) - (∫ r in Rset, ρ r * L0) ≤ ∫ r in Rset, target r := by
    have hint_neg : IntegrableOn (fun r : E ↦ -(ρ r * Bfn (-2) r)) Rset :=
      hint_rho_B_alt.neg.integrableOn
    rw [← integral_neg, ← integral_sub hint_neg (hρ_int.mul_const L0).integrableOn]
    refine setIntegral_mono_on (hint_rho_B_alt.neg.sub (hρ_int.mul_const L0)).integrableOn
      hint_target.integrableOn hR_meas fun r _ ↦ ?_
    have hid : -(ρ r * Bfn (-2) r) - ρ r * L0 =
        2 * (ρ r * (oddExtension ω (s - ⟪r, e₁⟫) - oddExtension ω s)) - 2 * C * ρ r -
          ε * (P (x + r) + P (y + R r) + P x + P y) * ρ r := by
      dsimp [Bfn, L0]; ring
    have hC_nn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) (hρ.nonneg r)
    dsimp [target]; linarith [hR_err r]
  have htarget_eq : (∫ r : E, target r) =
      2 * nonlocalOp Set.univ (reducedKernel ρ) (oddExtension ω) s + ∫ r : E, err r := by
    dsimp [target]
    rw [integral_add (h_diff_int.const_mul 2) hint_err, integral_const_mul 2,
      integral_mul_sub_eq_nonlocalOp_reducedKernel' hρ hρ_int he₁ hω_meas s hω_int]
  calc nonlocalOp Set.univ ρ v y - nonlocalOp Set.univ ρ v x
      ≤ ((∫ r in Lset, ρ r * Bfn 2 r) - ∫ r in Rset, ρ r * Bfn (-2) r) -
          ((∫ r in Lset, ρ r * L0) + ∫ r in Rset, ρ r * L0) := hcombine_est
    _ = ((∫ r in Lset, ρ r * Bfn 2 r) - ∫ r in Lset, ρ r * L0) +
          (-(∫ r in Rset, ρ r * Bfn (-2) r) - ∫ r in Rset, ρ r * L0) := by ring
    _ ≤ (∫ r in Lset, target r) + ∫ r in Rset, target r := add_le_add hL_bound hR_bound
    _ = ∫ r : E, target r := (hsplit_univ hint_target).symm
    _ = 2 * nonlocalOp Set.univ (reducedKernel ρ) (oddExtension ω) s + ∫ r : E, err r :=
          htarget_eq

/-- Reusable coupling-by-reflection nonlocal difference estimate on $\mathbb{R}^{n+1}$
with a $1$-Lipschitz spatial penalty `P` and finite first moment of `ρ`. -/
theorem coupling_by_reflection_nonlocalOp_sub_le
    {n : ℕ} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    (hρ_mom : Integrable (fun r ↦ ‖r‖ * ρ r))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv_meas : AEStronglyMeasurable v volume)
    {Mv : ℝ} (hv_bdd : ∀ z, |v z| ≤ Mv)
    {ω : ℝ → ℝ}
    (hω_meas : Measurable (oddExtension ω))
    {Mω : ℝ} (hω_bdd : ∀ r, 0 ≤ r → |ω r| ≤ Mω)
    {P : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hP_nonneg : ∀ z, 0 ≤ P z)
    (hP_lip : ∀ a b, P (a + b) - P a ≤ ‖b‖)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hxy : x ≠ y)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h_upper : ∀ a b, v b - v a ≤ 2 * ω (‖b - a‖ / 2) + C + ε * (P a + P b))
    (h_lower : 2 * ω (‖y - x‖ / 2) + C + ε * (P x + P y) ≤ v y - v x) :
    nonlocalOp Set.univ ρ v y - nonlocalOp Set.univ ρ v x ≤
      2 * nonlocalOp Set.univ (reducedKernel ρ) (oddExtension ω) (‖y - x‖ / 2) +
        2 * ε * ∫ r, ‖r‖ * ρ r := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let R : E ≃ₗᵢ[ℝ] E := orthoReflect (unitDir x y)
  have hP_cont : Continuous P := by
    refine LipschitzWith.of_dist_le_mul (K := 1) (fun a b ↦ ?_) |>.continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨by simpa [sub_add_cancel] using hP_lip b (a - b),
      by simpa [sub_add_cancel, norm_sub_rev] using hP_lip a (b - a)⟩
  have hint_P_iso : ∀ (z : E) (U : E ≃ₗᵢ[ℝ] E), Integrable (fun r : E ↦ ρ r * P (z + U r)) :=
    fun z U ↦ by
      refine Integrable.mono' ((hρ_int.const_mul (P z)).add hρ_mom)
        (hρ_int.aestronglyMeasurable.mul
          (hP_cont.comp (continuous_const.add U.continuous)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg r),
        abs_of_nonneg (hP_nonneg (z + U r))]
      have h1 : P (z + U r) ≤ P z + ‖r‖ := by
        have := hP_lip z (U r); rw [U.norm_map] at this; linarith
      dsimp only [Pi.add_def]; nlinarith [hρ.nonneg r]
  have hω_int := integrable_reducedKernel_mul_sub_of_bdd hρ hρ_int hω_meas
    (oddExtension_abs_le hω_bdd) (‖y - x‖ / 2)
  have hcore := coupling_by_reflection_core hρ hρ_int hv_meas hv_bdd hω_meas hxy hω_int
    (hint_P_iso x (LinearIsometryEquiv.refl ℝ E)) (hint_P_iso y R) hC h_upper h_lower
    (hρ_mom.const_mul (2 * ε))
    (fun r ↦ by
      have hPy : P (y + R r) - P y ≤ ‖r‖ := by simpa [R.norm_map] using hP_lip y (R r)
      nlinarith [mul_le_mul_of_nonneg_left (show P (x + r) - P x + (P (y + R r) - P y) ≤ 2 * ‖r‖
        by linarith [hP_lip x r]) hε, hρ.nonneg r])
    (fun r ↦ by
      have hP_nn := mul_nonneg hε (add_nonneg (add_nonneg (add_nonneg
        (hP_nonneg (x + r)) (hP_nonneg (y + R r))) (hP_nonneg x)) (hP_nonneg y))
      nlinarith [hρ.nonneg r, mul_nonneg (norm_nonneg r) (hρ.nonneg r)])
  simpa [integral_const_mul] using hcore

/-- Coupling-by-reflection nonlocal difference estimate on $\mathbb{R}^{n+1}$ with a general
nonnegative barrier `Ψ` replacing global first-moment and modulus boundedness. -/
theorem coupling_by_reflection_nonlocalOp_sub_le_barrier
    {n : ℕ} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv_meas : AEStronglyMeasurable v volume)
    {Mv : ℝ} (hv_bdd : ∀ z, |v z| ≤ Mv)
    {ω : ℝ → ℝ}
    (hω_meas : Measurable (oddExtension ω))
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hΨ_nonneg : ∀ z, 0 ≤ Ψ z)
    (hΨ_int : ∀ z, Integrable (fun r ↦ ρ (r - z) * (Ψ r - Ψ z)))
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hxy : x ≠ y)
    (hω_int : Integrable (fun w ↦ reducedKernel ρ w *
      (oddExtension ω (‖y - x‖ / 2 + w) - oddExtension ω (‖y - x‖ / 2))))
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h_upper : ∀ a b, v b - v a ≤ 2 * ω (‖b - a‖ / 2) + C + ε * (Ψ a + Ψ b))
    (h_lower : 2 * ω (‖y - x‖ / 2) + C + ε * (Ψ x + Ψ y) ≤ v y - v x) :
    nonlocalOp Set.univ ρ v y - nonlocalOp Set.univ ρ v x ≤
      2 * nonlocalOp Set.univ (reducedKernel ρ) (oddExtension ω) (‖y - x‖ / 2) +
        ε * (nonlocalOp Set.univ ρ Ψ y + nonlocalOp Set.univ ρ Ψ x) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let R : E ≃ₗᵢ[ℝ] E := orthoReflect (unitDir x y)
  let mapX : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ x
  let mapY : E ≃ᵃⁱ[ℝ] E := R.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ y)
  have hmapX : ∀ r : E, mapX r = x + r := fun r ↦ by
    change r +ᵥ x = x + r; rw [vadd_eq_add]; exact _root_.add_comm _ _
  have hmapY : ∀ r : E, mapY r = y + R r := fun r ↦ by
    change R r +ᵥ y = y + R r; rw [vadd_eq_add]; exact _root_.add_comm _ _
  have hΨ_x_diff : Integrable (fun r : E ↦ ρ r * (Ψ (x + r) - Ψ x)) := by
    refine ((mapX.measurePreserving.integrable_comp_emb
      mapX.toHomeomorph.measurableEmbedding).mpr (hΨ_int x)).congr
      (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hmapX, add_sub_cancel_left]
  have hΨ_y_diff : Integrable (fun r : E ↦ ρ r * (Ψ (y + R r) - Ψ y)) := by
    refine ((mapY.measurePreserving.integrable_comp_emb
      mapY.toHomeomorph.measurableEmbedding).mpr (hΨ_int y)).congr
      (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hmapY, add_sub_cancel_left, hρ.comp_linearIsometryEquiv R r]
  have hPx_int : Integrable (fun r : E ↦ ρ r * Ψ (x + r)) :=
    (hΨ_x_diff.add (hρ_int.mul_const (Ψ x))).congr
      (Filter.Eventually.of_forall fun r ↦ by dsimp [Pi.add_def]; ring)
  have hPy_int : Integrable (fun r : E ↦ ρ r * Ψ (y + R r)) :=
    (hΨ_y_diff.add (hρ_int.mul_const (Ψ y))).congr
      (Filter.Eventually.of_forall fun r ↦ by dsimp [Pi.add_def]; ring)
  have hcore := coupling_by_reflection_core hρ hρ_int hv_meas hv_bdd hω_meas hxy hω_int
    hPx_int hPy_int hC h_upper h_lower ((hΨ_x_diff.add hΨ_y_diff).const_mul ε)
    (fun r ↦ le_of_eq (by dsimp [Pi.add_def]; ring))
    (fun r ↦ by
      dsimp only [Pi.add_def]
      have hdiff : ε * (ρ r * (Ψ (x + r) - Ψ x) + ρ r * (Ψ (y + R r) - Ψ y)) -
          (-(ε * (Ψ (x + r) + Ψ (y + R r) + Ψ x + Ψ y)) * ρ r) =
          2 * ε * ρ r * (Ψ (x + r) + Ψ (y + R r)) := by ring
      have hnn : 0 ≤ 2 * ε * ρ r * (Ψ (x + r) + Ψ (y + R r)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε) (hρ.nonneg r))
          (add_nonneg (hΨ_nonneg _) (hΨ_nonneg _))
      linarith)
  have hLx_eq : (∫ r : E, ρ r * (Ψ (x + r) - Ψ x)) = nonlocalOp Set.univ ρ Ψ x := by
    conv_rhs => rw [nonlocalOp_def, setIntegral_univ,
      ← mapX.measurePreserving.integral_comp mapX.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [hmapX, add_sub_cancel_left]
  have hLy_eq : (∫ r : E, ρ r * (Ψ (y + R r) - Ψ y)) = nonlocalOp Set.univ ρ Ψ y := by
    conv_rhs => rw [nonlocalOp_def, setIntegral_univ,
      ← mapY.measurePreserving.integral_comp mapY.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [hmapY, add_sub_cancel_left, hρ.comp_linearIsometryEquiv R r]
  have herr_eq : (∫ r : E, ε * (ρ r * (Ψ (x + r) - Ψ x) + ρ r * (Ψ (y + R r) - Ψ y))) =
      ε * (nonlocalOp Set.univ ρ Ψ y + nonlocalOp Set.univ ρ Ψ x) := by
    rw [integral_const_mul, integral_add hΨ_x_diff hΨ_y_diff, hLx_eq, hLy_eq, add_comm]
  dsimp only [Pi.add_def] at hcore
  linarith

end CouplingByReflection

section MainTheorem

/-- Modulus of continuity preservation for solutions of the nonlocal heat equation
$u_t = L u$ on $\mathbb{R}^{n+1} \times [0, \infty)$ under a radial regularisation barrier `Ψ`. -/
theorem nonlocal_modulus_of_continuity_Rn {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Ici 0))
    (hu_bdd : ∀ x t, 0 ≤ t → |u x t| ≤ 1)
    (hu_pde : ∀ x, ∀ t > 0, HasDerivAt (u x) (nonlocalOp Set.univ ρ (fun z ↦ u z t) x) t)
    {φ : ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0))
    (hφ_zero : ∀ t, 0 ≤ t → φ 0 t = 0)
    (hφ_deriv : ∀ t ≥ 0, ∀ r ≥ 0, ∃ d > 0, HasDerivWithinAt (fun ξ ↦ φ ξ t) d (Ici 0) r)
    (hφ_lim : ∀ t, 0 ≤ t → Tendsto (fun r ↦ oddExtension (fun ξ ↦ φ ξ t) r) atTop (nhds 1))
    (hφ_init : IsModulusOfContinuity (fun r ↦ φ r 0) Set.univ (fun x ↦ u x 0))
    (hφ_pde : ∀ r > 0, ∀ t > 0, ∃ φ_t, HasDerivAt (fun s ↦ φ r s) φ_t t ∧
      nonlocalOp Set.univ (reducedKernel ρ) (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) r ≤ φ_t)
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K : ℝ}
    (hΨ_cont : Continuous Ψ)
    (hΨ_one : ∀ x, 1 ≤ Ψ x)
    (hΨ_lim : Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) atTop)
    (hΨ_int : ∀ x, Integrable (fun z ↦ ρ (z - x) * (Ψ z - Ψ x)))
    (hK_nonneg : 0 ≤ K)
    (hK_bound : ∀ x, nonlocalOp Set.univ ρ Ψ x ≤ K) :
    ∀ t, 0 ≤ t → IsModulusOfContinuity (fun r ↦ φ r t) Set.univ (fun x ↦ u x t) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hφ_mono : ∀ t, 0 ≤ t → StrictMonoOn (fun r ↦ φ r t) (Ici 0) := fun t ht ↦ by
    have hc : ContinuousOn (fun r ↦ φ r t) (Ici 0) :=
      hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr ↦ ⟨hr, ht⟩
    let f' : ℝ → ℝ := fun r ↦ if hr : 0 ≤ r then (hφ_deriv t ht r hr).choose else 1
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hc (f' := f')
      (fun r hr ↦ ?_) fun r hr ↦ ?_
    · rw [interior_Ici] at hr ⊢
      dsimp only [f']
      split_ifs with h
      · exact (hφ_deriv t ht r h).choose_spec.2.mono Ioi_subset_Ici_self
      · exact (h hr.le).elim
    · rw [interior_Ici] at hr
      dsimp only [f']
      split_ifs with h
      · exact (hφ_deriv t ht r h).choose_spec.1
      · exact (h hr.le).elim
  have hφ_lim' : ∀ t, 0 ≤ t → Tendsto (fun r ↦ φ r t) atTop (nhds 1) := fun t ht ↦
    (hφ_lim t ht).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact oddExtension_of_nonneg (fun ξ ↦ φ ξ t) hr)
  have hφ_nonneg : ∀ t, 0 ≤ t → ∀ r, 0 ≤ r → 0 ≤ φ r t := fun t ht r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · exact (hφ_zero t ht).ge
    · rw [← hφ_zero t ht]
      exact (hφ_mono t ht self_mem_Ici hr hpos).le
  have hφ_le_one : ∀ t, 0 ≤ t → ∀ r, 0 ≤ r → φ r t ≤ 1 := fun t ht r hr ↦ by
    by_contra! hgt
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp (hφ_lim' t ht) ((φ r t - 1) / 2) (by linarith))
    have hmono := (hφ_mono t ht).monotoneOn hr (le_trans hr (le_max_left r R)) (le_max_left r R)
    have hdist := hR (max r R) (le_max_right r R)
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  have hmain_ineq : ∀ T, 0 ≤ T → ∀ x y : E, u y T - u x T ≤ 2 * φ (‖y - x‖ / 2) T := by
    intro T hT x_star y_star
    by_contra hnot
    rw [not_le] at hnot
    let Δ : ℝ := u y_star T - u x_star T - 2 * φ (‖y_star - x_star‖ / 2) T
    have hΔ_pos : 0 < Δ := sub_pos.mpr hnot
    have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0 ↦ by
      rw [← h0] at hnot
      linarith [hφ_init.sub_le (mem_univ x_star) (mem_univ y_star)]
    let C : ℝ := K + 1
    have hC_pos : 0 < C := by linarith
    let P_star : ℝ := Real.exp (C * T) * (Ψ x_star + Ψ y_star)
    have hP_star_pos : 0 < P_star := by
      have h2 : (2 : ℝ) ≤ Ψ x_star + Ψ y_star := by linarith [hΨ_one x_star, hΨ_one y_star]
      exact mul_pos (Real.exp_pos _) (by linarith)
    let ε : ℝ := Δ / (2 * P_star)
    have hε_pos : 0 < ε := div_pos hΔ_pos (mul_pos (by norm_num) hP_star_pos)
    let Z : (E × E) × ℝ → ℝ := fun p ↦
      u p.1.2 p.2 - u p.1.1 p.2 - 2 * φ (‖p.1.2 - p.1.1‖ / 2) p.2 -
        ε * Real.exp (C * p.2) * (Ψ p.1.1 + Ψ p.1.2)
    have hZ_cont : ContinuousOn Z (Set.univ ×ˢ Ici 0) := by
      have hu2 : ContinuousOn (fun p : (E × E) × ℝ ↦ u p.1.2 p.2) (Set.univ ×ˢ Ici 0) :=
        hu_cont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
          fun _ h ↦ ⟨mem_univ _, h.2⟩
      have hu1 : ContinuousOn (fun p : (E × E) × ℝ ↦ u p.1.1 p.2) (Set.univ ×ˢ Ici 0) :=
        hu_cont.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
          fun _ h ↦ ⟨mem_univ _, h.2⟩
      have hφ_c : ContinuousOn (fun p : (E × E) × ℝ ↦ φ (‖p.1.2 - p.1.1‖ / 2) p.2)
          (Set.univ ×ˢ Ici 0) :=
        hφ_cont.comp (((continuous_fst.snd.sub continuous_fst.fst).norm.div_const 2).prodMk
          continuous_snd).continuousOn fun _ h ↦ ⟨Set.mem_Ici.mpr (by positivity), h.2⟩
      have hexp : Continuous (fun p : (E × E) × ℝ ↦ Real.exp (C * p.2)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_snd)
      have hΨ_sum : Continuous (fun p : (E × E) × ℝ ↦ Ψ p.1.1 + Ψ p.1.2) :=
        (hΨ_cont.comp continuous_fst.fst).add (hΨ_cont.comp continuous_fst.snd)
      exact ((hu2.sub hu1).sub (hφ_c.const_mul 2)).sub
        ((continuous_const.mul hexp).mul hΨ_sum).continuousOn
    have hZ_star_pos : 0 < Z ((x_star, y_star), T) := by
      have hε_eq : ε * Real.exp (C * T) * (Ψ x_star + Ψ y_star) = Δ / 2 := by
        calc ε * Real.exp (C * T) * (Ψ x_star + Ψ y_star)
            = (Δ / (2 * P_star)) * P_star := by dsimp [ε, P_star]; ring
          _ = Δ / 2 := by field_simp [hP_star_pos.ne']
      dsimp [Z, Δ] at *; linarith
    obtain ⟨K₀, hK₀_comp, hK₀_lim⟩ := Filter.hasBasis_cocompact.mem_iff.mp
      (hΨ_lim.eventually (Filter.eventually_gt_atTop (2 / ε)))
    obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : E)
    let Rrad : ℝ := max R₀ (max ‖x_star‖ ‖y_star‖)
    let K_set : Set ((E × E) × ℝ) :=
      (Metric.closedBall (0 : E) Rrad ×ˢ Metric.closedBall (0 : E) Rrad) ×ˢ Icc 0 T
    have hK_compact : IsCompact K_set := ((isCompact_closedBall (0 : E) Rrad).prod
      (isCompact_closedBall (0 : E) Rrad)).prod isCompact_Icc
    have hstar_mem : ((x_star, y_star), T) ∈ K_set := by
      simp only [K_set, Set.mem_prod, Metric.mem_closedBall, dist_zero_right, Set.mem_Icc]
      exact ⟨⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩, ⟨hT, le_rfl⟩⟩
    obtain ⟨⟨⟨x₀, y₀⟩, t₀⟩, hp₀_mem, hp₀_max⟩ :=
      hK_compact.exists_isMaxOn ⟨_, hstar_mem⟩ (hZ_cont.mono fun _ hp ↦ ⟨mem_univ _, hp.2.1⟩)
    have hZ₀_pos : 0 < Z ((x₀, y₀), t₀) := lt_of_lt_of_le hZ_star_pos (hp₀_max hstar_mem)
    have hZ_global : ∀ x y : E, ∀ t ∈ Icc (0 : ℝ) T, Z ((x, y), t) ≤ Z ((x₀, y₀), t₀) := by
      intro x y t ht
      by_cases hmem : ((x, y), t) ∈ K_set
      · exact hp₀_max hmem
      · have hnorm_gt : Rrad < ‖x‖ ∨ Rrad < ‖y‖ := by
          by_contra! hle
          exact hmem ⟨⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hle.1),
            Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hle.2)⟩, ht⟩
        have hsum_gt : 2 / ε < Ψ x + Ψ y := by
          have hR_ge : R₀ ≤ Rrad := le_max_left _ _
          rcases hnorm_gt with hx | hy
          · have hx0 : x ∉ K₀ := fun hxk ↦ by
              have hb := Metric.mem_closedBall.mp (hR₀ hxk)
              rw [dist_zero_right] at hb; linarith
            have hx_lt : 2 / ε < Ψ x := hK₀_lim hx0
            linarith [hx_lt, hΨ_one y]
          · have hy0 : y ∉ K₀ := fun hyk ↦ by
              have hb := Metric.mem_closedBall.mp (hR₀ hyk)
              rw [dist_zero_right] at hb; linarith
            have hy_lt : 2 / ε < Ψ y := hK₀_lim hy0
            linarith [hy_lt, hΨ_one x]
        have hpen0 : 2 < ε * (Ψ x + Ψ y) := by
          have := mul_lt_mul_of_pos_left hsum_gt hε_pos
          rwa [mul_div_cancel₀ _ hε_pos.ne'] at this
        have hexp_ge : 1 ≤ Real.exp (C * t) := Real.one_le_exp (mul_nonneg hC_pos.le ht.1)
        have hpen_gt : 2 < ε * Real.exp (C * t) * (Ψ x + Ψ y) := by
          calc 2 < ε * (Ψ x + Ψ y) := hpen0
            _ ≤ ε * Real.exp (C * t) * (Ψ x + Ψ y) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (by linarith [hΨ_one x, hΨ_one y]) hexp_ge) hε_pos.le
        exact (show Z ((x, y), t) < 0 by
          dsimp [Z]
          linarith [(abs_le.mp (hu_bdd y t ht.1)).2, (abs_le.mp (hu_bdd x t ht.1)).1,
            hφ_nonneg t ht.1 (‖y - x‖ / 2) (by positivity)]).le.trans hZ₀_pos.le
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne hp₀_mem.2.1 fun ht0 ↦ by
      have hinit := hφ_init.sub_le (mem_univ x₀) (mem_univ y₀)
      have hZ0 : Z ((x₀, y₀), t₀) < 0 := by
        dsimp [Z]; rw [← ht0, mul_zero, Real.exp_zero, mul_one]
        linarith [mul_pos hε_pos (by linarith [hΨ_one x₀, hΨ_one y₀] : 0 < Ψ x₀ + Ψ y₀)]
      linarith
    have hxy₀ : x₀ ≠ y₀ := fun heq ↦ by
      have hφ0 : φ (‖y₀ - x₀‖ / 2) t₀ = 0 := by
        rw [heq, sub_self, norm_zero, zero_div, hφ_zero t₀ hp₀_mem.2.1]
      have hZ_neg : Z ((x₀, y₀), t₀) < 0 := by
        dsimp [Z]; rw [hφ0, heq, sub_self]
        have hpen_pos : 0 < ε * Real.exp (C * t₀) * (Ψ y₀ + Ψ y₀) :=
          mul_pos (mul_pos hε_pos (Real.exp_pos _)) (by linarith [hΨ_one y₀])
        linarith
      linarith
    let g_t : ℝ → ℝ := fun t ↦ Z ((x₀, y₀), t)
    let s₀ : ℝ := ‖y₀ - x₀‖ / 2
    have hs₀_pos : 0 < s₀ :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm)) (by norm_num)
    have hg_max : IsLocalMaxOn g_t (Iic t₀) t₀ := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds ht₀_pos] with t ht_pos ht_le
      exact hZ_global x₀ y₀ t ⟨le_of_lt ht_pos, ht_le.trans hp₀_mem.2.2⟩
    obtain ⟨φ_t, hφ_t_deriv, hφ_t_super⟩ := hφ_pde s₀ hs₀_pos t₀ ht₀_pos
    have hexp_deriv : HasDerivAt (fun t : ℝ ↦ ε * Real.exp (C * t) * (Ψ x₀ + Ψ y₀))
        (C * (ε * Real.exp (C * t₀)) * (Ψ x₀ + Ψ y₀)) t₀ := by
      have hexp := ((hasDerivAt_id' t₀).const_mul C).exp
      refine ((hexp.const_mul ε).mul_const (Ψ x₀ + Ψ y₀)).congr_deriv ?_
      simp only [mul_one]; ring
    have hg_deriv : HasDerivAt g_t
        (nonlocalOp Set.univ ρ (fun z ↦ u z t₀) y₀ -
          nonlocalOp Set.univ ρ (fun z ↦ u z t₀) x₀ - 2 * φ_t -
          C * (ε * Real.exp (C * t₀)) * (Ψ x₀ + Ψ y₀)) t₀ :=
      ((((hu_pde y₀ t₀ ht₀_pos).sub (hu_pde x₀ t₀ ht₀_pos)).sub
        (hφ_t_deriv.const_mul 2)).sub hexp_deriv)
    have hdt_nonneg := hg_max.hasDerivWithinAt_Iic_nonneg hg_deriv.hasDerivWithinAt
    have hu_t₀_meas : AEStronglyMeasurable (fun z : E ↦ u z t₀) volume :=
      (continuousOn_univ.mp (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨mem_univ _, hp₀_mem.2.1⟩)).aestronglyMeasurable
    have hω_t₀_cont : Continuous (oddExtension (fun ξ ↦ φ ξ t₀)) :=
      continuous_oddExtension (hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr ↦ ⟨hr, hp₀_mem.2.1⟩) (hφ_zero t₀ hp₀_mem.2.1)
    let E_val : ℝ := ε * Real.exp (C * t₀)
    have hE_pos : 0 < E_val := mul_pos hε_pos (Real.exp_pos _)
    have hω_int : Integrable (fun w ↦ reducedKernel ρ w *
        (oddExtension (fun ξ ↦ φ ξ t₀) (s₀ + w) - oddExtension (fun ξ ↦ φ ξ t₀) s₀)) :=
      integrable_reducedKernel_mul_sub_of_bdd hρ hρ_int hω_t₀_cont.measurable
        (oddExtension_abs_le fun r hr ↦ by
          rw [abs_of_nonneg (hφ_nonneg t₀ hp₀_mem.2.1 r hr)]
          exact hφ_le_one t₀ hp₀_mem.2.1 r hr) s₀
    let Cbar : ℝ := Z ((x₀, y₀), t₀)
    have hcbr := coupling_by_reflection_nonlocalOp_sub_le_barrier
      (C := Cbar) (ε := E_val) hρ hρ_int
      hu_t₀_meas (fun z ↦ hu_bdd z t₀ hp₀_mem.2.1) hω_t₀_cont.measurable
      (fun z ↦ (by linarith [hΨ_one z] : 0 ≤ Ψ z)) hΨ_int hxy₀ hω_int
      hZ₀_pos.le hE_pos.le
      (fun a b ↦ by
        have hle := hZ_global a b t₀ ⟨hp₀_mem.2.1, hp₀_mem.2.2⟩
        dsimp [Z, Cbar, E_val] at hle ⊢; linarith)
      (by dsimp [Z, Cbar, E_val]; linarith)
    have hΨ_ge_two : 2 ≤ Ψ x₀ + Ψ y₀ := by linarith [hΨ_one x₀, hΨ_one y₀]
    have hpen_ge : 2 * C * E_val ≤ C * E_val * (Ψ x₀ + Ψ y₀) := by
      have := mul_le_mul_of_nonneg_left hΨ_ge_two (mul_nonneg hC_pos.le hE_pos.le)
      linarith
    change 0 ≤ _ at hdt_nonneg
    have hcbr' : nonlocalOp Set.univ ρ (fun z ↦ u z t₀) y₀ -
        nonlocalOp Set.univ ρ (fun z ↦ u z t₀) x₀ ≤ 2 * φ_t + 2 * E_val * K := by
      have hK_sum : E_val * (nonlocalOp Set.univ ρ Ψ y₀ + nonlocalOp Set.univ ρ Ψ x₀) ≤
          2 * E_val * K := by
        nlinarith [hK_bound y₀, hK_bound x₀, hE_pos]
      change _ ≤ 2 * nonlocalOp Set.univ (reducedKernel ρ)
        (fun w ↦ oddExtension (fun ξ ↦ φ ξ t₀) w) s₀ + _ at hcbr
      linarith
    have hcontra : 0 ≤ 2 * E_val * (K - C) := by
      dsimp [E_val] at hcbr' hpen_ge ⊢
      linarith
    have hneg : 2 * E_val * (K - C) < 0 := by
      dsimp [C]; nlinarith [hE_pos]
    linarith
  intro t ht
  rw [isModulusOfContinuity_iff]
  refine ⟨(hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hr ↦ ⟨hr, ht⟩).continuousWithinAt self_mem_Ici, hφ_zero t ht, hφ_nonneg t ht,
    fun x _ y _ ↦ abs_sub_le_iff.mpr ⟨hmain_ineq t ht x y,
      by simpa [norm_sub_rev] using hmain_ineq t ht y x⟩⟩

end MainTheorem

section OneDimensionalSharpness

/-- One-dimensional planar extension `U(x, t) = oddExtension (fun r ↦ φ r t) (x 0)` on
$\mathbb{R}^{n+1} \times \mathbb{R}$. -/
@[expose] def planarExtension {n : ℕ} (φ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) : ℝ :=
  oddExtension (fun r ↦ φ r t) (x 0)

/-- Definitional expansion of `planarExtension`. -/
theorem planarExtension_def {n : ℕ} :
    (planarExtension (n := n)) = fun φ x t ↦ oddExtension (fun r ↦ φ r t) (x 0) := rfl

/-- Evaluation of `planarExtension`. -/
@[simp]
theorem planarExtension_apply {n : ℕ} (φ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    planarExtension φ x t = oddExtension (fun r ↦ φ r t) (x 0) := rfl

/-- A 1D solution `φ` of the reduced nonlocal heat equation lifts via `planarExtension` to a
solution of the $n$-dimensional nonlocal heat equation `U_t = L U` on $\mathbb{R}^{n+1}$. -/
theorem planarExtension_solves_nonlocal_heat {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {φ : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hφ_zero : ∀ t, 0 ≤ t → φ 0 t = 0)
    (hφ_odd_cont : ∀ t > 0, Continuous (oddExtension (fun r ↦ φ r t)))
    (hφ_bdd : ∀ t > 0, ∀ r ≥ 0, |φ r t| ≤ M t)
    (hφ_pde : ∀ r > 0, ∀ t > 0,
      HasDerivAt (fun s ↦ φ r s)
        (nonlocalOp Set.univ (reducedKernel ρ) (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) r) t) :
    ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ∀ t > 0,
      HasDerivAt (planarExtension φ x)
        (nonlocalOp Set.univ ρ (fun z ↦ planarExtension φ z t) x) t := by
  intro x t ht
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin (n + 1) ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  let f : ℝ → ℝ := oddExtension (fun r ↦ φ r t)
  have hf_odd : ∀ r, f (-r) = -f r := oddExtension_neg (hφ_zero t ht.le)
  have hLop_eq : nonlocalOp Set.univ ρ (fun z ↦ planarExtension φ z t) x =
      nonlocalOp Set.univ (reducedKernel ρ) f (x 0) := by
    let mapNegX : E ≃ᵃⁱ[ℝ] E :=
      (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)
    have hmapNegX : ∀ r : E, mapNegX r = x - r := fun r ↦ by
      change (-r) +ᵥ x = x - r; rw [vadd_eq_add, sub_eq_add_neg]; abel
    rw [nonlocalOp_def, setIntegral_univ,
      ← mapNegX.measurePreserving.integral_comp mapNegX.toHomeomorph.measurableEmbedding]
    have h1 : (∫ r : E, ρ (mapNegX r - x) *
          (planarExtension φ (mapNegX r) t - planarExtension φ x t)) =
        ∫ r : E, ρ r * (f (x 0 - ⟪r, e₀⟫) - f (x 0)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only
      rw [hmapNegX, sub_sub_cancel_left, hρ.neg r, planarExtension_apply, planarExtension_apply]
      have hcoord : (x - r) 0 = x 0 - ⟪r, e₀⟫ := by
        dsimp [e₀]
        rw [PiLp.sub_apply, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
          star_trivial]
      rw [hcoord]
    rw [h1]
    exact integral_mul_sub_eq_nonlocalOp_reducedKernel hρ hρ_int he₀
      (hφ_odd_cont t ht).measurable (oddExtension_abs_le (hφ_bdd t ht)) (x 0)
  rw [hLop_eq]
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
  · let r₀ : ℝ := -(x 0)
    have hr₀ : 0 < r₀ := neg_pos.mpr hx0
    have hderiv_r₀ := (hφ_pde r₀ hr₀ t ht).neg
    have hLop_neg : nonlocalOp Set.univ (reducedKernel ρ) f (x 0) =
        -nonlocalOp Set.univ (reducedKernel ρ) f r₀ := by
      let negMap : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
      rw [nonlocalOp_def, setIntegral_univ,
        ← negMap.measurePreserving.integral_comp negMap.toHomeomorph.measurableEmbedding,
        nonlocalOp_def, setIntegral_univ, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hneg : negMap ξ = -ξ := rfl
      have hx_neg : x 0 = -r₀ := by dsimp [r₀]; ring
      dsimp only; rw [hneg, hx_neg, show -ξ - -r₀ = -(ξ - r₀) by ring, reducedKernel_neg hρ,
        hf_odd ξ, hf_odd r₀]
      ring
    rw [hLop_neg]
    refine hderiv_r₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (planarExtension_apply φ x s).trans (oddExtension_of_neg _ hx0)
  · have hLop_zero : nonlocalOp Set.univ (reducedKernel ρ) f (x 0) = 0 := by
      let negMap : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
      have h0 : f 0 = 0 := by dsimp [f]; rw [oddExtension_zero, hφ_zero t ht.le]
      have hI : (∫ w : ℝ, reducedKernel ρ w * f w) = -∫ w : ℝ, reducedKernel ρ w * f w := by
        conv_lhs => rw [← negMap.measurePreserving.integral_comp
          negMap.toHomeomorph.measurableEmbedding]
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        have hneg : negMap w = -w := rfl
        dsimp only; rw [hneg, reducedKernel_neg hρ w, hf_odd w]; ring
      have hI0 : (∫ w : ℝ, reducedKernel ρ w * f w) = 0 := by linarith
      rw [nonlocalOp_def, setIntegral_univ, hx0, h0]
      simpa using hI0
    rw [hLop_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [planarExtension_apply, hx0, oddExtension_zero, hφ_zero s hs.le]
  · refine (hφ_pde (x 0) hx0 t ht).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (planarExtension_apply φ x s).trans (oddExtension_of_nonneg _ hx0.le)

private lemma sub_le_two_mul_half_of_odd_concave {f : ℝ → ℝ}
    (hf_odd : ∀ p, f (-p) = -f p) (hf_conc : ConcaveOn ℝ (Ici 0) f)
    {a b : ℝ} (hab : b ≤ a) : f a - f b ≤ 2 * f ((a - b) / 2) := by
  have hf0 : f 0 = 0 := by have h := hf_odd 0; rw [neg_zero] at h; linarith
  have hsubadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y := fun x y hx hy ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos; · rw [zero_add, hf0, zero_add]
    rcases eq_or_lt_of_le hy with rfl | hy_pos; · rw [add_zero, hf0, add_zero]
    let s : ℝ := x + y; have hs_pos : 0 < s := add_pos hx_pos hy_pos
    have h1 := hf_conc.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs_pos.le)
      (div_nonneg hy_pos.le hs_pos.le) (div_nonneg hx_pos.le hs_pos.le) (by field_simp; ring)
    have h2 := hf_conc.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs_pos.le)
      (div_nonneg hx_pos.le hs_pos.le) (div_nonneg hy_pos.le hs_pos.le) (by field_simp; ring)
    rw [show (y / s) • (0 : ℝ) + (x / s) • s = x by
          simp [smul_eq_mul, div_mul_cancel₀ _ hs_pos.ne'],
      smul_eq_mul, hf0, mul_zero, zero_add, smul_eq_mul] at h1
    rw [show (x / s) • (0 : ℝ) + (y / s) • s = y by
          simp [smul_eq_mul, div_mul_cancel₀ _ hs_pos.ne'],
      smul_eq_mul, hf0, mul_zero, zero_add, smul_eq_mul] at h2
    have hsum : (x / s) * f s + (y / s) * f s = f s := by
      rw [← add_mul, ← add_div, div_self hs_pos.ne', one_mul]
    linarith
  have hmid : ∀ z : ℝ, 0 ≤ z → f z ≤ 2 * f (z / 2) := fun z hz ↦ by
    have h := hf_conc.2 (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr le_rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (0 : ℝ) = z / 2 by simp [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul, hf0, mul_zero, add_zero] at h; linarith
  rcases le_total 0 b with hb0 | hb0
  · have hs := hsubadd b (a - b) hb0 (sub_nonneg.mpr hab); rw [add_sub_cancel] at hs
    linarith [hmid (a - b) (sub_nonneg.mpr hab)]
  · rcases le_total 0 a with ha0 | ha0
    · have h := hf_conc.2 (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr (neg_nonneg.mpr hb0))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b) = (a - b) / 2 by simp [smul_eq_mul]; ring,
        smul_eq_mul, smul_eq_mul, hf_odd b] at h; linarith
    · have hs := hsubadd (-a) (a - b) (neg_nonneg.mpr ha0) (sub_nonneg.mpr hab)
      rw [show -a + (a - b) = -b by ring, hf_odd a, hf_odd b] at hs
      linarith [hmid (a - b) (sub_nonneg.mpr hab)]

/-- If `φ · t` is concave, nondecreasing, vanishes at `0`, and is right-continuous at `0`, then
`φ · t` is a modulus of continuity for the planar extension `planarExtension φ · t` on
$\mathbb{R}^{n+1}$. -/
theorem planarExtension_isModulusOfContinuity {n : ℕ} {φ : ℝ → ℝ → ℝ} {t : ℝ}
    (hφ_cont : ContinuousWithinAt (fun r ↦ φ r t) (Ici 0) 0)
    (hφ_zero : φ 0 t = 0)
    (hφ_mono : MonotoneOn (fun r ↦ φ r t) (Ici 0))
    (hφ_conc : ConcaveOn ℝ (Ici 0) (fun r ↦ φ r t)) :
    IsModulusOfContinuity (fun r ↦ φ r t) Set.univ
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ planarExtension φ x t) := by
  have hφ_nn : ∀ r, 0 ≤ r → 0 ≤ φ r t := fun r hr ↦ by
    rw [← hφ_zero]; exact hφ_mono self_mem_Ici hr hr
  let f : ℝ → ℝ := oddExtension (fun r ↦ φ r t)
  have hf_odd : ∀ p, f (-p) = -f p := oddExtension_neg hφ_zero
  have hf_conc : ConcaveOn ℝ (Ici 0) f := ⟨hφ_conc.1, fun a ha b hb c d hc hd hcd ↦ by
    have hmem : c * a + d * b ∈ Ici (0 : ℝ) := by
      simpa only [smul_eq_mul] using hφ_conc.1 ha hb hc hd hcd
    have hc2 := hφ_conc.2 ha hb hc hd hcd
    simp only [smul_eq_mul] at hc2 ⊢
    dsimp [f]
    rw [oddExtension_of_nonneg _ ha, oddExtension_of_nonneg _ hb, oddExtension_of_nonneg _ hmem]
    exact hc2⟩
  have hf_mono : Monotone f := fun a b hab ↦ by
    rcases le_total 0 a with ha0 | ha0
    · simpa [f, oddExtension_of_nonneg _ ha0, oddExtension_of_nonneg _ (ha0.trans hab)] using
        hφ_mono ha0 (ha0.trans hab) hab
    · rcases le_total 0 b with hb0 | hb0
      · have h1 : f a ≤ 0 := by
          rcases eq_or_lt_of_le ha0 with rfl | hlt
          · simp [f, hφ_zero]
          · dsimp [f]; rw [oddExtension_of_neg _ hlt]; linarith [hφ_nn (-a) (neg_nonneg.mpr ha0)]
        have h2 : 0 ≤ f b := by
          dsimp [f]; rw [oddExtension_of_nonneg _ hb0]; exact hφ_nn b hb0
        linarith
      · have hle : f a ≤ f b := by
          rcases eq_or_lt_of_le hb0 with rfl | hb_lt
          · have h1 : f a ≤ 0 := by
              rcases eq_or_lt_of_le ha0 with rfl | ha_lt
              · simp [f, hφ_zero]
              · dsimp [f]; rw [oddExtension_of_neg _ ha_lt]
                linarith [hφ_nn (-a) (neg_nonneg.mpr ha0)]
            simpa [f, hφ_zero] using h1
          · have ha_lt : a < 0 := lt_of_le_of_lt hab hb_lt
            dsimp [f]
            rw [oddExtension_of_neg _ ha_lt, oddExtension_of_neg _ hb_lt]
            linarith [hφ_mono (neg_pos.mpr hb_lt).le (neg_pos.mpr ha_lt).le (neg_le_neg hab)]
        exact hle
  have h1d : ∀ a b : ℝ, |f b - f a| ≤ 2 * φ (|b - a| / 2) t := fun a b ↦ by
    rcases le_total a b with hab | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr (hf_mono hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
      have h := sub_le_two_mul_half_of_odd_concave hf_odd hf_conc hab
      rwa [show f ((b - a) / 2) = φ ((b - a) / 2) t from
        oddExtension_of_nonneg _ (div_nonneg (sub_nonneg.mpr hab) (by norm_num))] at h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf_mono hab)),
        abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hab)]
      have h := sub_le_two_mul_half_of_odd_concave hf_odd hf_conc hab
      rwa [show f ((a - b) / 2) = φ ((a - b) / 2) t from
        oddExtension_of_nonneg _ (div_nonneg (sub_nonneg.mpr hab) (by norm_num))] at h
  rw [isModulusOfContinuity_iff]
  refine ⟨hφ_cont, hφ_zero, hφ_nn, fun x _ y _ ↦ ?_⟩
  have hcoord : |y 0 - x 0| / 2 ≤ ‖y - x‖ / 2 := by
    have hle := PiLp.norm_apply_le (y - x) 0
    rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
    exact div_le_div_of_nonneg_right hle (by norm_num)
  have hmono_val := hφ_mono (div_nonneg (abs_nonneg _) (by norm_num))
    (div_nonneg (norm_nonneg _) (by norm_num)) hcoord
  calc |planarExtension φ y t - planarExtension φ x t|
      = |f (y 0) - f (x 0)| := rfl
    _ ≤ 2 * φ (|y 0 - x 0| / 2) t := h1d (x 0) (y 0)
    _ ≤ 2 * φ (‖y - x‖ / 2) t := by linarith

/-- The modulus bound in Theorem `nonlocal_modulus_of_continuity_Rn` is attained on
`planarExtension φ` at symmetric pairs `x = -(s • e₀)` and `y = s • e₀` along
`e₀ = EuclideanSpace.single 0 1`. -/
theorem planarExtension_modulus_attained {n : ℕ} (φ : ℝ → ℝ → ℝ) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hφ_zero : φ 0 t = 0) (hφ_nonneg : 0 ≤ φ s t) :
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    ‖s • e₀ - (-(s • e₀))‖ / 2 = s ∧
      |planarExtension φ (s • e₀) t - planarExtension φ (-(s • e₀)) t| =
        2 * φ (‖s • e₀ - (-(s • e₀))‖ / 2) t := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin (n + 1) ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hnorm : ‖s • e₀ - (-(s • e₀))‖ / 2 = s := by
    rw [sub_neg_eq_add, ← two_smul ℝ (s • e₀), smul_smul, norm_smul, he₀, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs)]
    ring
  refine ⟨hnorm, ?_⟩
  rw [hnorm, planarExtension_apply, planarExtension_apply]
  have hpos : (s • e₀) 0 = s := by simp [e₀, EuclideanSpace.single]
  have hneg : (-(s • e₀)) 0 = -s := by simp [e₀, EuclideanSpace.single]
  rw [hpos, hneg, oddExtension_neg hφ_zero, oddExtension_of_nonneg _ hs, sub_neg_eq_add,
    ← two_mul, abs_of_nonneg (mul_nonneg (by norm_num) hφ_nonneg)]

end OneDimensionalSharpness

end Papers.arxiv_2507_19023
