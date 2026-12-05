module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2501_15315.Defs

import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.ClusterSet

/-!
# Harmonic Schwarz Lemma, Interior Gradient Bounds, and Gehring–Martio Hölder Regularity

This module formalizes the interior harmonic gradient estimates and the gradient-to-Hölder
extension machinery on Euclidean domains and the Euclidean upper half-space:

1. **Harmonic Schwarz lemma at the origin**: if `U` is harmonic on the unit ball `𝔹ⁿ` (`n ≥ 1`)
   with `|U(x)| ≤ 1`, then `‖∇U(0)‖ ≤ Kₙ = 2 mₙ₋₁(𝔹ⁿ⁻¹) / mₙ(𝔹ⁿ)`.
2. **Interior gradient and directional derivative bounds on proper open domains**: if `U` is a
   bounded harmonic function on an open set `D ≠ ℝⁿ` (`n ≥ 1`), then for every `x ∈ D` and every
   unit direction `ℓ`, both `‖∇U(x)‖` and `|∂_ℓ U(x)|` are bounded by
   `(Kₙ / dist(x, ∂D)) * sup_{y ∈ D} |U(y)|`.
3. **Vertical-to-full gradient decay on the upper half-space**: for a bounded harmonic function `U`
   on `ℝⁿ₊` (`n ≥ 1`) whose vertical derivative satisfies `|∂_{xₙ} U(x', t)| ≤ C t^(α - 1)` with
   `α ∈ (0, 1)`, the full gradient satisfies
   `‖∇U(x', xₙ)‖ ≤ (4 Kₙ / (1 - α)) C xₙ^(α - 1) ≤ (4 √(n + 2) / (1 - α)) C xₙ^(α - 1)`.
4. **Gehring–Martio gradient-to-Hölder lemma**: if `f ∈ C¹(ℝⁿ₊)` satisfies
   `‖∇f(z', zₙ)‖ ≤ C zₙ^(α - 1)` on `ℝⁿ₊` (`n ≥ 1`, `α ∈ (0, 1)`), then
   `|f(x) - f(y)| ≤ (4 / α) C ‖x - y‖^α` for all `x, y ∈ ℝⁿ₊`, so `f` belongs to `Λ^α(ℝⁿ₊)` and
   admits a continuous extension to `closure(ℝⁿ₊) = cl(ℝⁿ₊)`.

## Main declarations

* `Papers.arxiv_2501_15315.norm_gradient_zero_le_harmonicSchwarzConst`,
  `Papers.arxiv_2501_15315.norm_gradient_zero_le_harmonicSchwarzConst_of_sSup_le`: Schwarz lemma
  at `0`
  for harmonic functions bounded by `1` on the unit ball.
* `Papers.arxiv_2501_15315.norm_gradient_le_of_harmonicOnNhd_ball`: rescaled interior gradient
  bound on
  open Euclidean balls.
* `Papers.arxiv_2501_15315.infDist_frontier_pos_and_ball_subset`: positivity of `infDist x
  (frontier D)`
  and inclusion `ball x (infDist x (frontier D)) ⊆ D` for proper open sets `D ≠ ℝⁿ`.
* `Papers.arxiv_2501_15315.norm_gradient_le_div_infDist_frontier`,
  `Papers.arxiv_2501_15315.abs_lineDeriv_le_div_infDist_frontier`,
  `Papers.arxiv_2501_15315.norm_gradient_and_abs_lineDeriv_le_div_infDist_frontier`: interior
  gradient
  and directional derivative estimates in terms of boundary distance.
* `Papers.arxiv_2501_15315.norm_gradient_le_harmonicSchwarzConst_of_abs_vertical_deriv_le`,
  `Papers.arxiv_2501_15315.norm_gradient_le_of_abs_vertical_deriv_le`: full gradient decay from
  vertical
  derivative decay for bounded harmonic functions on `upperHalfSpace n`.
* `Papers.arxiv_2501_15315.abs_sub_le_of_norm_gradient_le_upperHalfSpace`,
  `Papers.arxiv_2501_15315.memHolderClass_of_norm_gradient_le_upperHalfSpace`,
  `Papers.arxiv_2501_15315.exists_continuousOn_closure_upperHalfSpace_of_norm_gradient_le`,
  `Papers.arxiv_2501_15315.exists_continuousOn_closedUpperHalfSpace_of_norm_gradient_le`:
  Gehring–Martio
  `α`-Hölder estimate and continuous extension up to the boundary.

## Source correspondence

* Section 2 of `arXiv:2501.15315v1`: `\label{PROP.AXLER}` (harmonic Schwarz lemma at the origin),
  `\label{LE.KN}` (interior gradient and directional derivative bound on proper domains),
  `\label{LE.GRAD.ALPHA}` (full gradient bound from vertical derivative decay), and `\label{LE.GM}`
  (Gehring–Martio Hölder estimate and continuous extension).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### Shared gradient and supremum helpers -/

private theorem norm_fderiv_eq_norm_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : E → ℝ) (x : E) :
    ‖fderiv ℝ U x‖ = ‖gradient U x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

private theorem norm_gradient_le_of_forall_unit_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} {x : E} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ℓ : E, ‖ℓ‖ = 1 → |fderiv ℝ U x ℓ| ≤ B) :
    ‖gradient U x‖ ≤ B := by
  set g := gradient U x
  rcases eq_or_ne g 0 with hg | hg
  · simpa [g, hg] using hB
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let ℓ : E := ‖g‖⁻¹ • g
    have hℓ : ‖ℓ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
    have hinner : fderiv ℝ U x ℓ = ‖g‖ := by
      rw [← inner_gradient_left, show gradient U x = g from rfl]
      simp only [ℓ, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    simpa [hinner, abs_of_pos hg_pos] using h ℓ hℓ

private theorem bddAbove_abs_image_of_isBounded {X : Type*} {D : Set X} {U : X → ℝ}
    (hbdd : Bornology.IsBounded (U '' D)) :
    BddAbove ((fun y ↦ |U y|) '' D) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa [mem_closedBall_zero_iff] using hR ⟨y, hy, rfl⟩

private theorem abs_le_sSup_abs_image {X : Type*} {D : Set X} {U : X → ℝ}
    (hbdd : Bornology.IsBounded (U '' D)) {y : X} (hy : y ∈ D) :
    |U y| ≤ sSup ((fun z ↦ |U z|) '' D) :=
  le_csSup (bddAbove_abs_image_of_isBounded hbdd) ⟨y, hy, rfl⟩

private theorem continuousOn_halfSpacePoint_right {n : ℕ}
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ halfSpacePoint x' t) s :=
  (continuous_halfSpacePoint.comp (continuous_const.prodMk continuous_id)).continuousOn

/-! ### Harmonic Schwarz lemma at the origin -/

private theorem norm_integral_chord_indicator_fderiv_le_two {n : ℕ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (ball 0 1))
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |U x| ≤ 1)
    {w ℓ : EuclideanSpace ℝ (Fin n)} {a r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (har : a < r ^ 2)
    (hnorm : ∀ t : ℝ, ‖w + t • ℓ‖ ^ 2 = a + t ^ 2) :
    ‖∫ t : ℝ, {t : ℝ | a + t ^ 2 < r ^ 2}.indicator (fun t ↦ fderiv ℝ U (w + t • ℓ) ℓ) t‖ ≤ 2 := by
  have hdiff_pos : 0 < r ^ 2 - a := sub_pos.mpr har
  let L : ℝ := Real.sqrt (r ^ 2 - a)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hdiff_pos
  have hL_sq : L ^ 2 = r ^ 2 - a := Real.sq_sqrt hdiff_pos.le
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ U x ℓ
  have hv : HarmonicOnNhd v (ball 0 1) := hU.fderiv_apply ℓ
  have hslice : ({t : ℝ | a + t ^ 2 < r ^ 2}.indicator (fun t ↦ v (w + t • ℓ))) =
      (Ioo (-L) L).indicator (fun t ↦ v (w + t • ℓ)) := by
    ext t
    by_cases ht : t ∈ Ioo (-L) L
    · have htS : t ∈ {t : ℝ | a + t ^ 2 < r ^ 2} := by
        rw [mem_ofPred_eq]
        have htabs : |t| < L := abs_lt.mpr ht
        have htsq : t ^ 2 < L ^ 2 := by
          rw [← sq_abs t]
          exact sq_lt_sq₀ (abs_nonneg t) hL_pos.le |>.mpr htabs
        linarith [hL_sq]
      rw [Set.indicator_of_mem htS, Set.indicator_of_mem ht]
    · have htS : t ∉ {t : ℝ | a + t ^ 2 < r ^ 2} := by
        rw [mem_ofPred_eq]
        intro hlt
        apply ht
        have htsq : |t| ^ 2 < L ^ 2 := by rw [sq_abs]; linarith [hL_sq]
        exact abs_lt.mp ((sq_lt_sq₀ (abs_nonneg t) hL_pos.le).mp htsq)
      rw [Set.indicator_of_notMem htS, Set.indicator_of_notMem ht]
  have hmem_ball1 : ∀ t ∈ Icc (-L) L, w + t • ℓ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, hnorm]
    have htabs : |t| ≤ L := abs_le.mpr ht
    have htsq : t ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) htabs 2
    have hr_sq : r ^ 2 < 1 ^ 2 := sq_lt_sq₀ hr0.le zero_le_one |>.mpr hr1
    linarith [hL_sq]
  have hderiv_line : ∀ t ∈ uIcc (-L) L,
      HasDerivAt (fun s ↦ U (w + s • ℓ)) (v (w + t • ℓ)) t := by
    intro t ht
    rw [uIcc_of_le (by linarith : -L ≤ L)] at ht
    have hdU : DifferentiableAt ℝ U (w + t • ℓ) :=
      (hU _ (hmem_ball1 t ht)).1.differentiableAt (by norm_num)
    have hd_aff : HasDerivAt (fun s : ℝ ↦ w + s • ℓ) ℓ t := by
      simpa using ((hasDerivAt_id t).smul_const ℓ).const_add w
    exact hdU.hasFDerivAt.comp_hasDerivAt t hd_aff
  have hcont_line : ContinuousOn (fun s : ℝ ↦ v (w + s • ℓ)) (Icc (-L) L) :=
    hv.contDiffOn.continuousOn.comp (by fun_prop) hmem_ball1
  have hint_line : IntervalIntegrable (fun s : ℝ ↦ v (w + s • ℓ)) volume (-L) L :=
    hcont_line.intervalIntegrable_of_Icc (by linarith)
  have hftc : (∫ t : ℝ, {t : ℝ | a + t ^ 2 < r ^ 2}.indicator (fun s ↦ v (w + s • ℓ)) t) =
      U (w + L • ℓ) - U (w + (-L) • ℓ) := by
    calc
      (∫ t : ℝ, {t : ℝ | a + t ^ 2 < r ^ 2}.indicator (fun s ↦ v (w + s • ℓ)) t)
        = ∫ t, (Ioo (-L) L).indicator (fun s ↦ v (w + s • ℓ)) t := by rw [hslice]
      _ = ∫ t in Ioo (-L) L, v (w + t • ℓ) := integral_indicator measurableSet_Ioo
      _ = ∫ t in (-L)..L, v (w + t • ℓ) := by
        rw [← integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
      _ = U (w + L • ℓ) - U (w + (-L) • ℓ) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_line hint_line
  rw [show (fun t : ℝ ↦ fderiv ℝ U (w + t • ℓ) ℓ) = fun t ↦ v (w + t • ℓ) from rfl,
    hftc, Real.norm_eq_abs]
  have hU_pos : |U (w + L • ℓ)| ≤ 1 := hbdd _ (hmem_ball1 L ⟨by linarith, le_rfl⟩)
  have hU_neg : |U (w + (-L) • ℓ)| ≤ 1 := hbdd _ (hmem_ball1 (-L) ⟨le_rfl, by linarith⟩)
  exact (abs_sub _ _).trans (by linarith)

private theorem abs_fderiv_zero_le_harmonicSchwarzConst {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |U x| ≤ 1)
    {ℓ : EuclideanSpace ℝ (Fin n)} (hℓ : ‖ℓ‖ = 1) :
    |fderiv ℝ U 0 ℓ| ≤ harmonicSchwarzConst n := by
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (lastBasisVec n - ℓ))ᗮ
  have hR_last : R (lastBasisVec n) = ℓ :=
    Submodule.reflection_sub ((norm_lastBasisVec hn).trans hℓ.symm)
  let e : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (halfSpaceSplitEquiv hn).trans R
  let ψ : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)).trans e.toMeasurableEquiv
  have hψ_apply (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
      ψ (x', t) = R (halfSpacePoint x' 0) + t • ℓ := by
    have hsplit : halfSpacePoint x' t = halfSpacePoint x' 0 + t • lastBasisVec n := by
      rw [lastBasisVec_def, ← halfSpacePoint_smul, smul_zero, mul_one, ← halfSpacePoint_add,
        add_zero, zero_add]
    simp only [ψ, e, MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv,
      LinearIsometryEquiv.trans_apply, MeasurableEquiv.coe_toLp, halfSpaceSplitEquiv_apply,
      WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hsplit, map_add, map_smul, hR_last]
  have hψ_norm_sq (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
      ‖ψ (x', t)‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := by
    simp only [ψ, MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv,
      MeasurableEquiv.coe_toLp, e.norm_map, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
      WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  have hmp : MeasurePreserving ψ (volume.prod volume) volume :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ U x ℓ
  have hv : HarmonicOnNhd v (ball 0 1) := hU.fderiv_apply ℓ
  have h_radius : ∀ r ∈ Ioo (0 : ℝ) 1, r * |v 0| ≤ harmonicSchwarzConst n := by
    rintro r ⟨hr0, hr1⟩
    have hv_cl : HarmonicOnNhd v (closedBall 0 r) := hv.mono (closedBall_subset_ball hr1)
    have hmean : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, v x =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) * v 0 := by
      simpa [smul_eq_mul] using hv_cl.setIntegral_ball_eq (μ := volume)
    have hint_ball : IntegrableOn v (ball 0 r) volume :=
      (hv_cl.contDiffOn.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall
    let S : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
      ψ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) r
    have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.preimage ψ.measurable
    have hmem_S (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
        (x', t) ∈ S ↔ ‖x'‖ ^ 2 + t ^ 2 < r ^ 2 := by
      rw [Set.mem_preimage, mem_ball_zero_iff,
        ← sq_lt_sq₀ (norm_nonneg _) hr0.le, hψ_norm_sq]
    have hpull : ∫ p in S, v (ψ p) ∂volume.prod volume =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, v x :=
      hmp.setIntegral_preimage_emb ψ.measurableEmbedding v (ball 0 r)
    have hint_ind : Integrable (S.indicator (v ∘ ψ)) (volume.prod volume) :=
      (integrable_indicator_iff hS_meas).mpr
        ((hmp.integrableOn_comp_preimage ψ.measurableEmbedding).mpr hint_ball)
    let g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
      fun x' ↦ ∫ t, S.indicator (v ∘ ψ) (x', t)
    have hfub : ∫ p in S, v (ψ p) ∂volume.prod volume = ∫ x', g x' := by
      rw [← integral_indicator hS_meas]
      exact MeasureTheory.integral_prod _ hint_ind
    have hg_compl : ∀ x' ∉ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, g x' = 0 := by
      intro x' hx'
      rw [mem_ball_zero_iff, not_lt] at hx'
      have hzero : (fun t : ℝ ↦ S.indicator (v ∘ ψ) (x', t)) = 0 := by
        ext t
        have hnot : (x', t) ∉ S := by
          rw [hmem_S]
          have hsq : r ^ 2 ≤ ‖x'‖ ^ 2 := pow_le_pow_left₀ hr0.le hx' 2
          nlinarith [sq_nonneg t]
        exact Set.indicator_of_notMem hnot _
      simp [g, hzero]
    have hg_eq_set : ∫ x', g x' = ∫ x' in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, g x' :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg_compl).symm
    have hg_bound : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ‖g x'‖ ≤ 2 := by
      intro x' hx'
      rw [mem_ball_zero_iff] at hx'
      have har : ‖x'‖ ^ 2 < r ^ 2 := sq_lt_sq₀ (norm_nonneg _) hr0.le |>.mpr hx'
      have hind_eq : (fun t : ℝ ↦ S.indicator (v ∘ ψ) (x', t)) =
          {t : ℝ | ‖x'‖ ^ 2 + t ^ 2 < r ^ 2}.indicator
            (fun t ↦ fderiv ℝ U (R (halfSpacePoint x' 0) + t • ℓ) ℓ) := by
        ext t
        by_cases ht : ‖x'‖ ^ 2 + t ^ 2 < r ^ 2
        · have htS : (x', t) ∈ S := (hmem_S x' t).mpr ht
          rw [Set.indicator_of_mem htS, Set.indicator_of_mem ht, Function.comp_apply,
            hψ_apply]
        · have htS : (x', t) ∉ S := fun h ↦ ht ((hmem_S x' t).mp h)
          rw [Set.indicator_of_notMem htS, Set.indicator_of_notMem ht]
      dsimp only [g]
      rw [hind_eq]
      exact norm_integral_chord_indicator_fderiv_le_two hU hbdd hr0 hr1 har fun t ↦ by
        rw [← hψ_apply, hψ_norm_sq]
    have hvol_n : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) =
        r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_real_ball_of_pos volume 0 hr0, finrank_euclideanSpace_fin]
    have hvol_nm1 : volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) =
        r ^ (n - 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
      rw [Measure.addHaar_real_ball_of_pos volume 0 hr0, finrank_euclideanSpace_fin]
    have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hint_bound :
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) * |v 0| ≤
          2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) := by
      calc
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) * |v 0|
          = ‖volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) * v 0‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
        _ = ‖∫ x' in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, g x'‖ := by
            rw [← hmean, ← hpull, hfub, hg_eq_set]
        _ ≤ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) :=
            norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hg_bound
    rw [hvol_n, hvol_nm1] at hint_bound
    have hrpow_split : r ^ n = r ^ (n - 1) * r := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [hrpow_split] at hint_bound
    have hcancel :
        r * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * |v 0| ≤
          2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
      have hpos_pow : 0 < r ^ (n - 1) := pow_pos hr0 (n - 1)
      nlinarith
    rw [harmonicSchwarzConst_def, le_div_iff₀ hω_pos]
    linarith
  have htend : Tendsto (fun r : ℝ ↦ r * |v 0|) (𝓝[<] 1) (𝓝 (1 * |v 0|)) :=
    ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto htend
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) h_radius)
  simpa [v] using hlim

/-- **Schwarz lemma for harmonic functions at the origin**: if `U` is harmonic on the open unit
ball in `ℝⁿ` (`1 ≤ n`) and `|U x| ≤ 1` for every `x ∈ ball 0 1`, then
`‖gradient U 0‖ ≤ harmonicSchwarzConst n`. -/
theorem norm_gradient_zero_le_harmonicSchwarzConst {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |U x| ≤ 1) :
    ‖gradient U 0‖ ≤ harmonicSchwarzConst n := by
  have hK : 0 ≤ harmonicSchwarzConst n :=
    zero_le_one.trans (one_le_harmonicSchwarzConst hn)
  exact norm_gradient_le_of_forall_unit_fderiv_le hK fun ℓ hℓ ↦
    abs_fderiv_zero_le_harmonicSchwarzConst hn hU hbdd hℓ

/-- Supremum-form **Schwarz lemma for harmonic functions at the origin**: if `U` is bounded and
harmonic on `ball 0 1` in `ℝⁿ` (`1 ≤ n`) with `sSup ((fun x ↦ |U x|) '' ball 0 1) ≤ 1`, then
`‖gradient U 0‖ ≤ harmonicSchwarzConst n`. -/
theorem norm_gradient_zero_le_harmonicSchwarzConst_of_sSup_le {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hbdd : Bornology.IsBounded (U '' ball 0 1))
    (hsup : sSup ((fun x ↦ |U x|) '' ball 0 1) ≤ 1) :
    ‖gradient U 0‖ ≤ harmonicSchwarzConst n :=
  norm_gradient_zero_le_harmonicSchwarzConst hn hU fun _ hx ↦
    (abs_le_sSup_abs_image hbdd hx).trans hsup

/-! ### Interior gradient and directional derivative bounds on proper open domains -/

/-- Rescaled harmonic Schwarz gradient estimate on an open ball `ball x r` (`0 < r`, `1 ≤ n`):
if `U` is harmonic on `ball x r` and `|U y| ≤ M` on `ball x r`, then
`‖gradient U x‖ ≤ harmonicSchwarzConst n / r * M`. -/
theorem norm_gradient_le_of_harmonicOnNhd_ball {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {r M : ℝ}
    (hr : 0 < r) (hU : HarmonicOnNhd U (ball x r))
    (hbdd : ∀ y ∈ ball x r, |U y| ≤ M) :
    ‖gradient U x‖ ≤ harmonicSchwarzConst n / r * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (U x)).trans (hbdd x (mem_ball_self hr))
  have hK : 0 ≤ harmonicSchwarzConst n :=
    zero_le_one.trans (one_le_harmonicSchwarzConst hn)
  rcases hM0.eq_or_lt with rfl | hM_pos
  · have hev : U =ᶠ[𝓝 x] 0 := by
      filter_upwards [ball_mem_nhds x hr] with y hy
      exact abs_nonpos_iff.mp (hbdd y hy)
    have hgrad0 : gradient U x = 0 := by
      rw [hev.gradient_eq]
      simp [gradient]
    simp [hgrad0]
  · let V : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ M⁻¹ * U (x + r • z)
    have hV_harm : HarmonicOnNhd V (ball 0 1) := by
      have hcomp : HarmonicOnNhd (fun z ↦ U (x + r • z)) (ball 0 1) :=
        (TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff x hr).mpr hU
      simpa [V, Function.comp_def, smul_eq_mul] using
        hcomp.comp_CLM (M⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    have hV_bdd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |V z| ≤ 1 := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      have hmem : x + r • z ∈ ball x r := by
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
        nlinarith
      dsimp [V]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      exact (mul_le_mul_of_nonneg_left (hbdd _ hmem) (inv_nonneg.mpr hM_pos.le)).trans_eq
        (inv_mul_cancel₀ hM_pos.ne')
    have hV_grad : ‖gradient V 0‖ ≤ harmonicSchwarzConst n :=
      norm_gradient_zero_le_harmonicSchwarzConst hn hV_harm hV_bdd
    have hdU : DifferentiableAt ℝ U x :=
      (hU x (mem_ball_self hr)).1.differentiableAt (by norm_num)
    have hgrad_eq : gradient V 0 = (M⁻¹ * r) • gradient U x := by
      have hd_aff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ x + r • z)
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
        simpa using ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).const_smul r).const_add x
      have hdU0 : HasFDerivAt U (fderiv ℝ U x) (x + r • (0 : EuclideanSpace ℝ (Fin n))) := by
        simpa using hdU.hasFDerivAt
      have hdV : HasFDerivAt V
          (M⁻¹ • (fderiv ℝ U x).comp (r • ContinuousLinearMap.id ℝ _)) 0 :=
        (hdU0.comp 0 hd_aff).const_mul M⁻¹
      apply ext_inner_right ℝ
      intro w
      rw [inner_gradient_left, hdV.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, real_inner_smul_left,
        inner_gradient_left]
      ring
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (by positivity)] at hV_grad
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    have hmul := mul_le_mul_of_nonneg_left hV_grad hM_pos.le
    calc
      ‖gradient U x‖ * r = M * (M⁻¹ * r * ‖gradient U x‖) := by
        field_simp [hM_pos.ne']
      _ ≤ M * harmonicSchwarzConst n := hmul
      _ = harmonicSchwarzConst n * M := mul_comm _ _

/-- For a proper open set `D ≠ univ` in `ℝⁿ` and any `x ∈ D`, the frontier of `D` is nonempty,
`0 < infDist x (frontier D)`, and `ball x (infDist x (frontier D)) ⊆ D`. -/
theorem infDist_frontier_pos_and_ball_subset {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D) (hD_ne : D ≠ Set.univ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    (frontier D).Nonempty ∧ 0 < infDist x (frontier D) ∧
      ball x (infDist x (frontier D)) ⊆ D := by
  obtain ⟨y, hy_fr, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hD_ne
  have heq : infDist x (frontier D) = infDist x Dᶜ := by
    apply le_antisymm
    · rw [hyd]
      exact infDist_le_dist_of_mem hy_fr
    · rw [← infDist_closure]
      exact infDist_le_infDist_of_subset
        (frontier_eq_closure_inter_closure.subset.trans inter_subset_right) ⟨y, hy_fr⟩
  have hy_notMem : y ∉ D := by
    rw [hD_open.frontier_eq] at hy_fr
    exact hy_fr.2
  have hxy : x ≠ y := fun h ↦ hy_notMem (h ▸ hx)
  refine ⟨⟨y, hy_fr⟩, ?_, ?_⟩
  · rw [heq, hyd]
    exact dist_pos.mpr hxy
  · rw [heq]
    exact ball_infDist_compl_subset

/-- **Interior gradient bound on proper open domains**: if `U` is a bounded harmonic function on a
proper open set `D ≠ univ` in `ℝⁿ` (`1 ≤ n`), then for every `x ∈ D`,
`‖gradient U x‖ ≤ harmonicSchwarzConst n / infDist x (frontier D) * sSup ((fun y ↦ |U y|) '' D)`. -/
theorem norm_gradient_le_div_infDist_frontier {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D) (hD_ne : D ≠ Set.univ)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U D)
    (hbdd : Bornology.IsBounded (U '' D)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    ‖gradient U x‖ ≤
      harmonicSchwarzConst n / infDist x (frontier D) * sSup ((fun y ↦ |U y|) '' D) := by
  obtain ⟨_, hd_pos, hball_sub⟩ := infDist_frontier_pos_and_ball_subset hD_open hD_ne hx
  exact norm_gradient_le_of_harmonicOnNhd_ball hn hd_pos (hU.mono hball_sub)
    fun _ hy ↦ abs_le_sSup_abs_image hbdd (hball_sub hy)

/-- **Interior directional derivative bound on proper open domains**: for `U` bounded and harmonic
on an open set `D ≠ univ` in `ℝⁿ` (`1 ≤ n`), every `x ∈ D`, and every unit vector `ℓ` (`‖ℓ‖ = 1`),
`|lineDeriv ℝ U x ℓ| ≤ harmonicSchwarzConst n / infDist x (frontier D) * sup_{y ∈ D} |U y|`. -/
theorem abs_lineDeriv_le_div_infDist_frontier {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D) (hD_ne : D ≠ Set.univ)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U D)
    (hbdd : Bornology.IsBounded (U '' D)) {x ℓ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D) (hℓ : ‖ℓ‖ = 1) :
    |lineDeriv ℝ U x ℓ| ≤
      harmonicSchwarzConst n / infDist x (frontier D) * sSup ((fun y ↦ |U y|) '' D) := by
  have hdU : DifferentiableAt ℝ U x := (hU x hx).1.differentiableAt (by norm_num)
  rw [lineDeriv_eq_inner_gradient hdU]
  calc
    |⟪gradient U x, ℓ⟫| ≤ ‖gradient U x‖ * ‖ℓ‖ := abs_real_inner_le_norm _ _
    _ = ‖gradient U x‖ := by rw [hℓ, mul_one]
    _ ≤ harmonicSchwarzConst n / infDist x (frontier D) * sSup ((fun y ↦ |U y|) '' D) :=
      norm_gradient_le_div_infDist_frontier hn hD_open hD_ne hU hbdd hx

/-- Combined **interior gradient and directional derivative bound** on proper open domains `D ≠ ℝⁿ`
(`1 ≤ n`). -/
theorem norm_gradient_and_abs_lineDeriv_le_div_infDist_frontier {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D) (hD_ne : D ≠ Set.univ)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U D)
    (hbdd : Bornology.IsBounded (U '' D)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    ‖gradient U x‖ ≤
        harmonicSchwarzConst n / infDist x (frontier D) *
          sSup ((fun y ↦ |U y|) '' D) ∧
      ∀ ℓ : EuclideanSpace ℝ (Fin n), ‖ℓ‖ = 1 →
        |lineDeriv ℝ U x ℓ| ≤
          harmonicSchwarzConst n / infDist x (frontier D) *
            sSup ((fun y ↦ |U y|) '' D) :=
  ⟨norm_gradient_le_div_infDist_frontier hn hD_open hD_ne hU hbdd hx,
    fun _ hℓ ↦ abs_lineDeriv_le_div_infDist_frontier hn hD_open hD_ne hU hbdd hx hℓ⟩

/-! ### Vertical derivative decay implies full gradient decay on the upper half-space -/

private theorem lastCoord_gt_half_and_mem_upperHalfSpace {n : ℕ} (hn : 1 ≤ n)
    {x' : EuclideanSpace ℝ (Fin (n - 1))} {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball (halfSpacePoint x' t) (t / 2)) :
    t / 2 < lastCoord z ∧ z ∈ upperHalfSpace n := by
  rw [mem_ball, dist_eq_norm] at hz
  have hcoord : |lastCoord z - t| < t / 2 := by
    have hle := abs_lastCoord_le_norm (z - halfSpacePoint x' t)
    rw [lastCoord_sub, lastCoord_halfSpacePoint hn] at hle
    exact hle.trans_lt hz
  have hgt : t / 2 < lastCoord z := by linarith [(abs_lt.mp hcoord).1]
  exact ⟨hgt, mem_upperHalfSpace_iff.mpr ((half_pos ht).trans hgt)⟩

private theorem norm_gradient_vertical_fderiv_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hvert : ∀ (y' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), 0 < t →
      |deriv (fun s ↦ U (halfSpacePoint y' s)) t| ≤ C * t ^ (α - 1))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {t : ℝ} (ht : 0 < t) :
    ‖gradient (fun z ↦ fderiv ℝ U z (lastBasisVec n)) (halfSpacePoint x' t)‖ ≤
      4 * harmonicSchwarzConst n * C * t ^ (α - 2) := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ U z (lastBasisVec n)
  have hw : HarmonicOnNhd w (upperHalfSpace n) := hU.fderiv_apply (lastBasisVec n)
  have hball_sub : ball (halfSpacePoint x' t) (t / 2) ⊆ upperHalfSpace n :=
    fun _ hz ↦ (lastCoord_gt_half_and_mem_upperHalfSpace hn ht hz).2
  have hw_bdd : ∀ z ∈ ball (halfSpacePoint x' t) (t / 2),
      |w z| ≤ C * (t / 2) ^ (α - 1) := by
    intro z hz
    obtain ⟨hgt, hz_mem⟩ := lastCoord_gt_half_and_mem_upperHalfSpace hn ht hz
    have hdU : DifferentiableAt ℝ U z := (hU z hz_mem).1.differentiableAt (by norm_num)
    have hz_eq : halfSpacePoint (initCoords z) (lastCoord z) = z :=
      halfSpacePoint_initCoords_lastCoord hn z
    have hw_eq : w z = deriv (fun s ↦ U (halfSpacePoint (initCoords z) s)) (lastCoord z) := by
      have hdU' : DifferentiableAt ℝ U (halfSpacePoint (initCoords z) (lastCoord z)) := by
        rwa [hz_eq]
      rw [deriv_halfSpacePoint_eq_lineDeriv hn hdU', hdU'.lineDeriv_eq_fderiv, hz_eq]
    rw [hw_eq]
    have h1 := hvert (initCoords z) (lastCoord z) (mem_upperHalfSpace_iff.mp hz_mem)
    have h2 : (lastCoord z) ^ (α - 1) ≤ (t / 2) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (half_pos ht) hgt.le (by linarith [hα.2])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  have hgrad := norm_gradient_le_of_harmonicOnNhd_ball hn (half_pos ht)
    (hw.mono hball_sub) hw_bdd
  have hK : 0 ≤ harmonicSchwarzConst n :=
    zero_le_one.trans (one_le_harmonicSchwarzConst hn)
  refine hgrad.trans ?_
  have hrpow_div : (t / 2) ^ (α - 1) / (t / 2) = (2 : ℝ) ^ (2 - α) * t ^ (α - 2) := by
    have hsub1 : (t / 2) ^ (α - 1) / (t / 2) = (t / 2) ^ (α - 2) := by
      rw [← Real.rpow_sub_one (half_pos ht).ne' (α - 1), show α - 1 - 1 = α - 2 by ring]
    rw [hsub1, show t / 2 = t * (2 : ℝ)⁻¹ by ring,
      Real.mul_rpow ht.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(α - 2) = 2 - α by ring]
    ring
  have h2_le_4 : (2 : ℝ) ^ (2 - α) ≤ 4 := by
    calc
      (2 : ℝ) ^ (2 - α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hα.1])
      _ = 4 := by norm_num
  calc
    harmonicSchwarzConst n / (t / 2) * (C * (t / 2) ^ (α - 1))
      = harmonicSchwarzConst n * C * ((t / 2) ^ (α - 1) / (t / 2)) := by ring
    _ = (2 : ℝ) ^ (2 - α) * harmonicSchwarzConst n * C * t ^ (α - 2) := by
      rw [hrpow_div]; ring
    _ ≤ 4 * harmonicSchwarzConst n * C * t ^ (α - 2) := by
      have ht_nonneg : 0 ≤ t ^ (α - 2) := Real.rpow_nonneg ht.le _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_4 hK) hC) ht_nonneg

/-- Sharp `Kₙ`-form **full gradient estimate from vertical derivative decay**: if `U` is a bounded
harmonic function on `upperHalfSpace n` (`1 ≤ n`) satisfying
`|deriv (fun s ↦ U (halfSpacePoint x' s)) t| ≤ C * t ^ (α - 1)` for all `x'` and `0 < t`
with `α ∈ (0, 1)`, then
`‖gradient U (halfSpacePoint x' xn)‖ ≤ 4 * harmonicSchwarzConst n / (1 - α) * C * xn ^ (α - 1)`
for every `x'` and `0 < xn`. -/
theorem norm_gradient_le_harmonicSchwarzConst_of_abs_vertical_deriv_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), 0 < t →
      |deriv (fun s ↦ U (halfSpacePoint x' s)) t| ≤ C * t ^ (α - 1))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ‖gradient U (halfSpacePoint x' xn)‖ ≤
      4 * harmonicSchwarzConst n / (1 - α) * C * xn ^ (α - 1) := by
  have hC : 0 ≤ C := by
    have h1 := hvert 0 1 one_pos
    rw [Real.one_rpow, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hK : 0 ≤ harmonicSchwarzConst n :=
    zero_le_one.trans (one_le_harmonicSchwarzConst hn)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hB_nonneg : 0 ≤ 4 * harmonicSchwarzConst n / (1 - α) * C * xn ^ (α - 1) := by
    positivity
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hM_bdd : ∀ z ∈ upperHalfSpace n, |U z| ≤ max R 0 := fun z hz ↦
    ( by simpa [mem_closedBall_zero_iff] using hR ⟨z, hz, rfl⟩ : |U z| ≤ R ).trans (le_max_left R 0)
  set M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  refine norm_gradient_le_of_forall_unit_fderiv_le hB_nonneg fun ℓ hℓ ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ U z (lastBasisVec n)
  let φ : ℝ → ℝ := fun s ↦ fderiv ℝ U (halfSpacePoint x' s) ℓ
  have hv_harm : HarmonicOnNhd (fun z ↦ fderiv ℝ U z ℓ) (upperHalfSpace n) :=
    hU.fderiv_apply ℓ
  have hw_harm : HarmonicOnNhd w (upperHalfSpace n) := hU.fderiv_apply (lastBasisVec n)
  have hφ_bound_at (s : ℝ) (hs : xn ≤ s) :
      |φ xn| ≤ 4 * harmonicSchwarzConst n / (1 - α) * C * xn ^ (α - 1) +
        (2 * harmonicSchwarzConst n * M) * s⁻¹ := by
    have hs_pos : 0 < s := hxn.trans_le hs
    have hderiv_φ : ∀ t ∈ uIcc xn s,
        HasDerivAt φ (fderiv ℝ w (halfSpacePoint x' t) ℓ) t := by
      intro t ht
      rw [uIcc_of_le hs] at ht
      have ht_pos : 0 < t := hxn.trans_le ht.1
      have hz_mem : halfSpacePoint x' t ∈ upperHalfSpace n :=
        (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr ht_pos
      have hd_v : DifferentiableAt ℝ (fun z ↦ fderiv ℝ U z ℓ) (halfSpacePoint x' t) :=
        (hv_harm _ hz_mem).1.differentiableAt (by norm_num)
      have hcomm : fderiv ℝ (fun z ↦ fderiv ℝ U z ℓ) (halfSpacePoint x' t) (lastBasisVec n) =
          fderiv ℝ w (halfSpacePoint x' t) ℓ :=
        TauCeti.fderiv_fderiv_apply_comm (hU _ hz_mem).1 (by simp) ℓ (lastBasisVec n)
      rw [← hcomm]
      exact hd_v.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_halfSpacePoint_right hn x' t)
    have hcont_dφ : ContinuousOn (fun t ↦ fderiv ℝ w (halfSpacePoint x' t) ℓ) (Icc xn s) := by
      have h2 := (hw_harm.fderiv_apply ℓ).contDiffOn.continuousOn
      refine h2.comp (continuousOn_halfSpacePoint_right x' (Icc xn s)) fun t ht ↦ ?_
      exact (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr (hxn.trans_le ht.1)
    have hint_dφ : IntervalIntegrable (fun t ↦ fderiv ℝ w (halfSpacePoint x' t) ℓ) volume xn s :=
      hcont_dφ.intervalIntegrable_of_Icc hs
    have hftc : φ s - φ xn = ∫ t in xn..s, fderiv ℝ w (halfSpacePoint x' t) ℓ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_φ hint_dφ).symm
    have hpointwise : ∀ t ∈ Ioc xn s,
        ‖fderiv ℝ w (halfSpacePoint x' t) ℓ‖ ≤
          4 * harmonicSchwarzConst n * C * t ^ (α - 2) := by
      intro t ht
      have ht_pos : 0 < t := hxn.trans ht.1
      rw [Real.norm_eq_abs, ← inner_gradient_left]
      calc
        |⟪gradient w (halfSpacePoint x' t), ℓ⟫|
          ≤ ‖gradient w (halfSpacePoint x' t)‖ * ‖ℓ‖ := abs_real_inner_le_norm _ _
        _ = ‖gradient w (halfSpacePoint x' t)‖ := by rw [hℓ, mul_one]
        _ ≤ 4 * harmonicSchwarzConst n * C * t ^ (α - 2) :=
          norm_gradient_vertical_fderiv_le hn hα hC hU hvert x' ht_pos
    have hzero_notMem : (0 : ℝ) ∉ uIcc xn s := by
      rw [uIcc_of_le hs, mem_Icc]
      intro h0
      linarith [h0.1]
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ 4 * harmonicSchwarzConst n * C * t ^ (α - 2)) volume xn s :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero_notMem)).const_mul _
    have hdiff_le : |φ s - φ xn| ≤
        4 * harmonicSchwarzConst n / (1 - α) * C * xn ^ (α - 1) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hs
        (Filter.Eventually.of_forall fun t ht ↦ hpointwise t ht) hint_rhs
      rw [← hftc, Real.norm_eq_abs, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith [hα.2], hzero_notMem⟩)] at h1
      have hexp : α - 2 + 1 = α - 1 := by ring
      rw [hexp] at h1
      have hrhs_eq : 4 * harmonicSchwarzConst n * C *
          ((s ^ (α - 1) - xn ^ (α - 1)) / (α - 1)) =
            4 * harmonicSchwarzConst n / (1 - α) * C * (xn ^ (α - 1) - s ^ (α - 1)) := by
        have hne1 : α - 1 ≠ 0 := by linarith [hα.2]
        have hne2 : 1 - α ≠ 0 := h1α.ne'
        field_simp [hne1, hne2]
        ring
      rw [hrhs_eq] at h1
      refine h1.trans ?_
      have hs_rpow : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs_pos.le _
      have hcoef : 0 ≤ 4 * harmonicSchwarzConst n / (1 - α) * C := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hcoef
    have hφs_le : |φ s| ≤ (2 * harmonicSchwarzConst n * M) * s⁻¹ := by
      have hball_s : ball (halfSpacePoint x' s) (s / 2) ⊆ upperHalfSpace n :=
        fun _ hz ↦ (lastCoord_gt_half_and_mem_upperHalfSpace hn hs_pos hz).2
      have hgrad_s := norm_gradient_le_of_harmonicOnNhd_ball hn (half_pos hs_pos)
        (hU.mono hball_s) fun z hz ↦ hM_bdd z (hball_s hz)
      have h1 : |φ s| ≤ ‖gradient U (halfSpacePoint x' s)‖ := by
        dsimp [φ]
        rw [← inner_gradient_left]
        simpa [hℓ] using abs_real_inner_le_norm (gradient U (halfSpacePoint x' s)) ℓ
      refine h1.trans (hgrad_s.trans_eq ?_)
      field_simp [hs_pos.ne']
    have htri : |φ xn| ≤ |φ s - φ xn| + |φ s| := by
      have : φ xn = φ s - (φ s - φ xn) := by ring
      conv_lhs => rw [this]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    exact htri.trans (add_le_add hdiff_le hφs_le)
  have htend : Tendsto
      (fun s : ℝ ↦ 4 * harmonicSchwarzConst n / (1 - α) * C * xn ^ (α - 1) +
        (2 * harmonicSchwarzConst n * M) * s⁻¹)
      atTop (𝓝 (4 * harmonicSchwarzConst n / (1 - α) * C * xn ^ (α - 1) + 0)) := by
    refine tendsto_const_nhds.add ?_
    simpa [mul_zero] using Tendsto.const_mul (2 * harmonicSchwarzConst n * M) tendsto_inv_atTop_zero
  have hlim := ge_of_tendsto htend
    (Filter.eventually_ge_atTop xn |>.mono hφ_bound_at)
  simpa [φ] using hlim

/-- **Full gradient estimate from vertical derivative decay** on `upperHalfSpace n` (`1 ≤ n`):
if `U` is a bounded harmonic function on `upperHalfSpace n` satisfying
`|deriv (fun s ↦ U (halfSpacePoint x' s)) t| ≤ C * t ^ (α - 1)` for all `x'` and `0 < t` with
`α ∈ (0, 1)`, then
`‖gradient U (halfSpacePoint x' xn)‖ ≤ 4 * (n + 2) ^ (1 / 2) / (1 - α) * C * xn ^ (α - 1)`
for every `x'` and `0 < xn`. -/
theorem norm_gradient_le_of_abs_vertical_deriv_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), 0 < t →
      |deriv (fun s ↦ U (halfSpacePoint x' s)) t| ≤ C * t ^ (α - 1))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ‖gradient U (halfSpacePoint x' xn)‖ ≤
      4 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) / (1 - α) * C * xn ^ (α - 1) := by
  have hC : 0 ≤ C := by
    have h1 := hvert 0 1 one_pos
    rw [Real.one_rpow, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine (norm_gradient_le_harmonicSchwarzConst_of_abs_vertical_deriv_le hn hα
    hU hbdd hvert x' hxn).trans ?_
  have hK := harmonicSchwarzConst_le_sqrt hn
  have hxn_nonneg : 0 ≤ xn ^ (α - 1) := Real.rpow_nonneg hxn.le _
  gcongr

/-! ### Gehring–Martio gradient-to-Hölder lemma and continuous boundary extension -/

private theorem abs_sub_le_of_lastCoord_ge {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace n))
    (hgrad : ∀ (z' : EuclideanSpace ℝ (Fin (n - 1))) (zn : ℝ), 0 < zn →
      ‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1))
    {h : ℝ} (hh : 0 < h) {p q : EuclideanSpace ℝ (Fin n)}
    (hp : h ≤ lastCoord p) (hq : h ≤ lastCoord q) :
    |f p - f q| ≤ C * h ^ (α - 1) * ‖p - q‖ := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {z | h ≤ lastCoord z}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    simp only [S, mem_ofPred_eq, lastCoord_add, lastCoord_smul] at hu hv ⊢
    nlinarith
  have hS_sub : S ⊆ upperHalfSpace n :=
    fun _ hz ↦ mem_upperHalfSpace_iff.mpr (hh.trans_le hz)
  have hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.differentiableOn one_ne_zero z (hS_sub hz)).differentiableAt
      ((isOpen_upperHalfSpace n).mem_nhds (hS_sub hz))
  have hf_bound : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ C * h ^ (α - 1) := by
    intro z hz
    have hzn_pos : 0 < lastCoord z := hh.trans_le hz
    rw [norm_fderiv_eq_norm_gradient, ← halfSpacePoint_initCoords_lastCoord hn z]
    refine (hgrad (initCoords z) (lastCoord z) hzn_pos).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hh hz (by linarith [hα.2])) hC
  simpa [Real.norm_eq_abs] using
    hS_conv.norm_image_sub_le_of_norm_fderiv_le hf_diff hf_bound hq hp

private theorem abs_sub_vertical_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace n))
    (hgrad : ∀ (z' : EuclideanSpace ℝ (Fin (n - 1))) (zn : ℝ), 0 < zn →
      ‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1))
    (z' : EuclideanSpace ℝ (Fin (n - 1))) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |f (halfSpacePoint z' a) - f (halfSpacePoint z' b)| ≤ C / α * b ^ α := by
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ f (halfSpacePoint z' t) (lastBasisVec n)
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ f (halfSpacePoint z' s)) (g t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hz_mem : halfSpacePoint z' t ∈ upperHalfSpace n :=
      (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr (ha.trans_le ht.1)
    have hdf : DifferentiableAt ℝ f (halfSpacePoint z' t) :=
      (hf.differentiableOn one_ne_zero _ hz_mem).differentiableAt
        ((isOpen_upperHalfSpace n).mem_nhds hz_mem)
    exact hdf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_halfSpacePoint_right hn z' t)
  have hcont_g : ContinuousOn g (Icc a b) := by
    have hcont_fd : ContinuousOn (fderiv ℝ f) (upperHalfSpace n) :=
      hf.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpace n) le_rfl
    refine (hcont_fd.comp (continuousOn_halfSpacePoint_right z' (Icc a b)) fun t ht ↦
      ?_).clm_apply continuousOn_const
    exact (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr (ha.trans_le ht.1)
  have hint_g : IntervalIntegrable g volume a b := hcont_g.intervalIntegrable_of_Icc hab
  have hftc : f (halfSpacePoint z' b) - f (halfSpacePoint z' a) = ∫ t in a..b, g t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g).symm
  have hp_bound : ∀ t ∈ Ioc a b, ‖g t‖ ≤ C * t ^ (α - 1) := by
    intro t ht
    have ht_pos : 0 < t := ha.trans ht.1
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [← inner_gradient_left]
    calc
      |⟪gradient f (halfSpacePoint z' t), lastBasisVec n⟫|
        ≤ ‖gradient f (halfSpacePoint z' t)‖ * ‖lastBasisVec n‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient f (halfSpacePoint z' t)‖ := by rw [norm_lastBasisVec hn, mul_one]
      _ ≤ C * t ^ (α - 1) := hgrad z' t ht_pos
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ C * t ^ (α - 1)) volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.1])).const_mul C
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun t ht ↦ hp_bound t ht) hint_rhs
  rw [← hftc, Real.norm_eq_abs, abs_sub_comm, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [hα.1])), sub_add_cancel] at h1
  refine h1.trans ?_
  have ha_nonneg : 0 ≤ a ^ α := Real.rpow_nonneg ha.le α
  have hα_pos : 0 < α := hα.1
  calc
    C * ((b ^ α - a ^ α) / α) ≤ C * (b ^ α / α) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact div_le_div_of_nonneg_right (by linarith) hα_pos.le
    _ = C / α * b ^ α := by ring

private theorem abs_sub_le_of_norm_gradient_le_of_lastCoord_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace n))
    (hgrad : ∀ (z' : EuclideanSpace ℝ (Fin (n - 1))) (zn : ℝ), 0 < zn →
      ‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n)
    (hy : y ∈ upperHalfSpace n) (hxy_coord : lastCoord x ≤ lastCoord y) :
    |f x - f y| ≤ 4 / α * C * ‖x - y‖ ^ α := by
  have hα_pos : 0 < α := hα.1
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero, norm_zero, Real.zero_rpow hα_pos.ne', mul_zero, le_rfl]
  set d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
  set x' := initCoords x
  set y' := initCoords y
  set xn := lastCoord x
  set yn := lastCoord y
  have hxn_pos : 0 < xn := mem_upperHalfSpace_iff.mp hx
  have hyn_pos : 0 < yn := mem_upperHalfSpace_iff.mp hy
  rcases le_or_gt d xn with hdx | hxd
  · have hseg := abs_sub_le_of_lastCoord_ge hn hα hC hf hgrad hd_pos hdx (hdx.trans hxy_coord)
    have hrpow_mul : d ^ (α - 1) * d = d ^ α := by
      rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
    have h1_le_4α : 1 ≤ 4 / α := (one_le_div hα_pos).mpr (by linarith [hα.2])
    calc
      |f x - f y| ≤ C * (d ^ (α - 1) * d) := by simpa [d, mul_assoc] using hseg
      _ = 1 * C * d ^ α := by rw [hrpow_mul, one_mul]
      _ ≤ 4 / α * C * d ^ α := by
        have hd_nonneg : 0 ≤ d ^ α := Real.rpow_nonneg hd_pos.le α
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le_4α hC) hd_nonneg
  · set H : ℝ := max yn d
    have hdH : d ≤ H := le_max_right yn d
    have hynH : yn ≤ H := le_max_left yn d
    have hxnH : xn ≤ H := hxd.le.trans hdH
    have hH_pos : 0 < H := hd_pos.trans_le hdH
    have hH_le_2d : H ≤ 2 * d := by
      refine max_le ?_ (by linarith)
      have hdiff_coord : |yn - xn| ≤ d := by
        have h := abs_lastCoord_le_norm (y - x)
        rwa [lastCoord_sub, norm_sub_rev] at h
      linarith [(abs_le.mp hdiff_coord).2]
    have hx_eq : x = halfSpacePoint x' xn := (halfSpacePoint_initCoords_lastCoord hn x).symm
    have hy_eq : y = halfSpacePoint y' yn := (halfSpacePoint_initCoords_lastCoord hn y).symm
    have hseg1 : |f (halfSpacePoint x' xn) - f (halfSpacePoint x' H)| ≤
        2 * (C / α * d ^ α) := by
      have hv1 := abs_sub_vertical_le hn hα hC hf hgrad x' hxn_pos hxnH
      have hH_rpow : H ^ α ≤ (2 * d) ^ α :=
        Real.rpow_le_rpow hH_pos.le hH_le_2d hα_pos.le
      have h2_rpow : (2 : ℝ) ^ α ≤ 2 := by
        calc
          (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hα.2.le
          _ = 2 := Real.rpow_one 2
      calc
        |f (halfSpacePoint x' xn) - f (halfSpacePoint x' H)|
          ≤ C / α * H ^ α := hv1
        _ ≤ C / α * (2 * d) ^ α :=
          mul_le_mul_of_nonneg_left hH_rpow (div_nonneg hC hα_pos.le)
        _ = (2 : ℝ) ^ α * (C / α * d ^ α) := by
          rw [Real.mul_rpow (by norm_num) hd_pos.le]
          ring
        _ ≤ 2 * (C / α * d ^ α) :=
          mul_le_mul_of_nonneg_right h2_rpow (by positivity)
    have hseg2 : |f (halfSpacePoint x' H) - f (halfSpacePoint y' H)| ≤ C / α * d ^ α := by
      have hpH : H ≤ lastCoord (halfSpacePoint x' H) := by rw [lastCoord_halfSpacePoint hn]
      have hqH : H ≤ lastCoord (halfSpacePoint y' H) := by rw [lastCoord_halfSpacePoint hn]
      have hh2 := abs_sub_le_of_lastCoord_ge hn hα hC hf hgrad hH_pos hpH hqH
      have hnorm_xy' : ‖halfSpacePoint x' H - halfSpacePoint y' H‖ ≤ d := by
        rw [← halfSpacePoint_sub, sub_self, norm_halfSpacePoint_zero]
        simpa [x', y', d, initCoords_sub] using norm_initCoords_le (x - y)
      have hHrpow_le : H ^ (α - 1) ≤ d ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hd_pos hdH (by linarith [hα.2])
      have hrpow_mul : d ^ (α - 1) * d = d ^ α := by
        rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
      have h1_le_1α : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα.2.le
      calc
        |f (halfSpacePoint x' H) - f (halfSpacePoint y' H)|
          ≤ C * H ^ (α - 1) * ‖halfSpacePoint x' H - halfSpacePoint y' H‖ := hh2
        _ ≤ C * d ^ (α - 1) * d := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hHrpow_le hC) hnorm_xy'
            (norm_nonneg _) ?_
          exact mul_nonneg hC (Real.rpow_nonneg hd_pos.le _)
        _ = 1 * (C * d ^ α) := by rw [mul_assoc, hrpow_mul, one_mul]
        _ ≤ (1 / α) * (C * d ^ α) :=
          mul_le_mul_of_nonneg_right h1_le_1α (mul_nonneg hC (Real.rpow_nonneg hd_pos.le α))
        _ = C / α * d ^ α := by ring
    have hseg3 : |f (halfSpacePoint y' H) - f (halfSpacePoint y' yn)| ≤ C / α * d ^ α := by
      rcases le_or_gt d yn with hdy | hyd
      · have hHeq : H = yn := max_eq_left hdy
        rw [hHeq, sub_self, abs_zero]
        positivity
      · have hHeq : H = d := max_eq_right hyd.le
        rw [hHeq, abs_sub_comm]
        exact abs_sub_vertical_le hn hα hC hf hgrad y' hyn_pos hyd.le
    rw [hx_eq, hy_eq]
    have htri : |f (halfSpacePoint x' xn) - f (halfSpacePoint y' yn)| ≤
        |f (halfSpacePoint x' xn) - f (halfSpacePoint x' H)| +
          |f (halfSpacePoint x' H) - f (halfSpacePoint y' H)| +
          |f (halfSpacePoint y' H) - f (halfSpacePoint y' yn)| := by
      calc
        |f (halfSpacePoint x' xn) - f (halfSpacePoint y' yn)|
          ≤ |f (halfSpacePoint x' xn) - f (halfSpacePoint x' H)| +
              |f (halfSpacePoint x' H) - f (halfSpacePoint y' yn)| :=
            abs_sub_le _ _ _
        _ ≤ |f (halfSpacePoint x' xn) - f (halfSpacePoint x' H)| +
              (|f (halfSpacePoint x' H) - f (halfSpacePoint y' H)| +
                |f (halfSpacePoint y' H) - f (halfSpacePoint y' yn)|) :=
            add_le_add_right (abs_sub_le _ _ _) _
        _ = _ := by ring
    calc
      |f (halfSpacePoint x' xn) - f (halfSpacePoint y' yn)|
        ≤ 2 * (C / α * d ^ α) + C / α * d ^ α + C / α * d ^ α :=
          htri.trans (add_le_add (add_le_add hseg1 hseg2) hseg3)
      _ = 4 / α * C * d ^ α := by ring

/-- **Gehring–Martio gradient-to-Hölder inequality** on `upperHalfSpace n` (`1 ≤ n`):
if `f ∈ C¹(ℝⁿ₊)` satisfies `‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1)` for all `z'`
and `0 < zn` with `α ∈ (0, 1)`, then `|f x - f y| ≤ 4 / α * C * ‖x - y‖ ^ α` for all
`x, y ∈ upperHalfSpace n`. -/
theorem abs_sub_le_of_norm_gradient_le_upperHalfSpace {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace n))
    (hgrad : ∀ (z' : EuclideanSpace ℝ (Fin (n - 1))) (zn : ℝ), 0 < zn →
      ‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n)
    (hy : y ∈ upperHalfSpace n) :
    |f x - f y| ≤ 4 / α * C * ‖x - y‖ ^ α := by
  have hC : 0 ≤ C := by
    have h1 := hgrad 0 1 one_pos
    rw [Real.one_rpow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  rcases le_total (lastCoord x) (lastCoord y) with hle | hge
  · exact abs_sub_le_of_norm_gradient_le_of_lastCoord_le hn hα hC hf hgrad hx hy hle
  · rw [abs_sub_comm, norm_sub_rev]
    exact abs_sub_le_of_norm_gradient_le_of_lastCoord_le hn hα hC hf hgrad hy hx hge

/-- **Gehring–Martio Hölder class membership**: if `f ∈ C¹(ℝⁿ₊)` (`1 ≤ n`) satisfies
`‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1)` for all `z'` and `0 < zn` with
`α ∈ (0, 1)`, then `f` belongs to the Hölder class `MemHolderClass α f (upperHalfSpace n)`. -/
theorem memHolderClass_of_norm_gradient_le_upperHalfSpace {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace n))
    (hgrad : ∀ (z' : EuclideanSpace ℝ (Fin (n - 1))) (zn : ℝ), 0 < zn →
      ‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1)) :
    MemHolderClass α f (upperHalfSpace n) := by
  rw [memHolderClass_iff]
  refine ⟨4 / α * C, fun x hx y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    abs_sub_le_of_norm_gradient_le_upperHalfSpace hn hα hf hgrad hx hy

/-- **Continuous boundary extension from gradient growth** on `upperHalfSpace n` (`1 ≤ n`):
if `f ∈ C¹(ℝⁿ₊)` satisfies `‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1)` for all `z'`
and `0 < zn` with `α ∈ (0, 1)`, then `f` admits a continuous extension to
`closure (upperHalfSpace n)`. -/
theorem exists_continuousOn_closure_upperHalfSpace_of_norm_gradient_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace n))
    (hgrad : ∀ (z' : EuclideanSpace ℝ (Fin (n - 1))) (zn : ℝ), 0 < zn →
      ‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn g (closure (upperHalfSpace n)) ∧ EqOn g f (upperHalfSpace n) := by
  have hmem := memHolderClass_of_norm_gradient_le_upperHalfSpace hn hα hf hgrad
  obtain ⟨K, hK⟩ := (memHolderClass_iff_exists_holderOnWith hα.1.le).mp hmem
  have hα_nn : 0 < α.toNNReal := Real.toNNReal_pos.mpr hα.1
  have huc : UniformContinuousOn f (upperHalfSpace n) := hK.uniformContinuousOn hα_nn
  refine TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists hf.continuousOn
    fun w _ ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ / 2, half_pos hδ_pos, fun x hx y hy ↦ ?_⟩
  have hxy : dist x y < δ := by
    calc
      dist x y ≤ dist x w + dist w y := dist_triangle x w y
      _ = dist x w + dist y w := by rw [dist_comm w y]
      _ < δ / 2 + δ / 2 := add_lt_add hx.2 hy.2
      _ = δ := add_halves δ
  exact (hδ x hx.1 y hy.1 hxy).le

/-- **Continuous extension to `closedUpperHalfSpace n`** (`1 ≤ n`) for any `C¹` function on
`upperHalfSpace n` satisfying `‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1)` with
`α ∈ (0, 1)`. -/
theorem exists_continuousOn_closedUpperHalfSpace_of_norm_gradient_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace n))
    (hgrad : ∀ (z' : EuclideanSpace ℝ (Fin (n - 1))) (zn : ℝ), 0 < zn →
      ‖gradient f (halfSpacePoint z' zn)‖ ≤ C * zn ^ (α - 1)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn g (closedUpperHalfSpace n) ∧ EqOn g f (upperHalfSpace n) := by
  rw [← closure_upperHalfSpace hn]
  exact exists_continuousOn_closure_upperHalfSpace_of_norm_gradient_le hn hα hf hgrad

end Papers.arxiv_2501_15315
