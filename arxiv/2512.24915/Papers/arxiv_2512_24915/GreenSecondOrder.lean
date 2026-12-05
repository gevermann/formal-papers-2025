module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.SobolevNavier

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Second-Order Green's Operators `green0Op` and `greenMOp` on `L¹[0, L]`

This module develops the `L¹[0, L]` regularity, boundary-value inversion, strict positivity,
pointwise bounds, and injectivity theory of the second-order Dirichlet integral operators
`green0Op` and `greenMOp` on `[0, L]`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24915.green0Op_inDomainD0`, `Papers.arxiv_2512_24915.opK0_green0Op_ae`:
  for every `f ∈ L¹[0, L]`, `G₀ f ∈ D(K₀)` and `K₀ (G₀ f) = f` a.e. on `(0, L)`.
* `Papers.arxiv_2512_24915.green0Op_injective_ae`,
  `Papers.arxiv_2512_24915.opK0_injective_on_inDomainD0`: injectivity of `G₀` and `K₀`.
* `Papers.arxiv_2512_24915.eq_greenMOp_opKM`: exact representation
  `y(t) = ∫₀^L G_M(t, s) K_M y(s) ds` for `y ∈ D(K_M)`.
* `Papers.arxiv_2512_24915.greenMOp_inDomainD0`, `Papers.arxiv_2512_24915.opKM_greenMOp_ae`:
  for every `f ∈ L¹[0, L]`, `G_M f ∈ D(K_M)` and `K_M (G_M f) = f` a.e. on `(0, L)`.
* `Papers.arxiv_2512_24915.greenMOp_injective_ae`,
  `Papers.arxiv_2512_24915.opKM_injective_on_inDomainD0`: injectivity of `G_M` and `K_M`.
* `Papers.arxiv_2512_24915.green0Op_pos_of_nonneg`,
  `Papers.arxiv_2512_24915.greenMOp_pos_of_nonneg`: strict positivity and pointwise bounds.

## Source correspondence

* `arXiv:2512.24915v1`, Section 2, equations `(2.1)`–`(2.5)`: `green0Op` and `greenMOp` as
  two-sided inverses of `K₀` and `K_M` on `D(K₀) = D(K_M) = {y ∈ W^{2,1}[0, L] : y(0) = y(L) = 0}`.
* `arXiv:2512.24915v1`, Section 3, equation `(3.1)`: positivity and pointwise bounds of `green0Op`
  and `greenMOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

section SecondOrderGreenInversion

private lemma green0_mul_intervalIntegrable {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) (t : ℝ) :
    IntervalIntegrable (fun s ↦ green0 L t s * f s) volume 0 L := by
  have hcont : ContinuousOn (fun s ↦ green0 L t s) (Icc 0 L) :=
    ((continuous_uncurry_green0 L).comp (Continuous.prodMk_right t)).continuousOn
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
    (hf.continuousOn_mul hcont isCompact_Icc)

private lemma greenM_mul_intervalIntegrable {M L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) (t : ℝ) :
    IntervalIntegrable (fun s ↦ greenM M L t s * f s) volume 0 L := by
  have hcont : ContinuousOn (fun s ↦ greenM M L t s) (Icc 0 L) :=
    ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right t)).continuousOn
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
    (hf.continuousOn_mul hcont isCompact_Icc)

private lemma green0Op_eq_vop {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) :
    EqOn (green0Op L f)
      (fun t ↦ ((L - t) / L) * (fun t ↦ ∫ s in (0 : ℝ)..t, s * f s) t +
        (t / L) * (fun t ↦ ∫ s in t..L, (L - s) * f s) t) (Icc 0 L) := by
  intro t ht
  have hii := green0_mul_intervalIntegrable hL hf t
  have h1 : ∫ s in (0 : ℝ)..t, green0 L t s * f s =
      ((L - t) / L) * ∫ s in (0 : ℝ)..t, s * f s := by
    have heq1 : EqOn (fun s ↦ green0 L t s * f s) (fun s ↦ ((L - t) / L) * (s * f s))
        (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; dsimp only
      rw [green0_def]; split_ifs with h
      · ring
      · exact absurd hs.2 h
    rw [intervalIntegral.integral_congr heq1, intervalIntegral.integral_const_mul]
  have h2 : ∫ s in t..L, green0 L t s * f s = (t / L) * ∫ s in t..L, (L - s) * f s := by
    have heq2 : EqOn (fun s ↦ green0 L t s * f s) (fun s ↦ (t / L) * ((L - s) * f s))
        (uIcc t L) := fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs; dsimp only
      rw [green0_def]; split_ifs with h
      · have : s = t := le_antisymm h hs.1; subst this; ring
      · ring
    rw [intervalIntegral.integral_congr heq2, intervalIntegral.integral_const_mul]
  rw [green0Op_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
    (hii.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht))), h1, h2]

private lemma greenMOp_eq_vop {M L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) :
    let μ := √M
    EqOn (greenMOp M L f)
      (fun t ↦ (Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))) *
          (fun t ↦ ∫ s in (0 : ℝ)..t, Real.sinh (μ * s) * f s) t +
        (Real.sinh (μ * t) / (μ * Real.sinh (μ * L))) *
          (fun t ↦ ∫ s in t..L, Real.sinh (μ * (L - s)) * f s) t) (Icc 0 L) := by
  intro μ t ht
  have hii := greenM_mul_intervalIntegrable (M := M) hL hf t
  have h1 : ∫ s in (0 : ℝ)..t, greenM M L t s * f s =
      (Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))) *
        ∫ s in (0 : ℝ)..t, Real.sinh (μ * s) * f s := by
    have heq1 : EqOn (fun s ↦ greenM M L t s * f s)
        (fun s ↦ (Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))) *
          (Real.sinh (μ * s) * f s)) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; dsimp only
      rw [greenM_symm, greenM_def]; split_ifs with h
      · ring
      · exact absurd hs.2 h
    rw [intervalIntegral.integral_congr heq1, intervalIntegral.integral_const_mul]
  have h2 : ∫ s in t..L, greenM M L t s * f s =
      (Real.sinh (μ * t) / (μ * Real.sinh (μ * L))) *
        ∫ s in t..L, Real.sinh (μ * (L - s)) * f s := by
    have heq2 : EqOn (fun s ↦ greenM M L t s * f s)
        (fun s ↦ (Real.sinh (μ * t) / (μ * Real.sinh (μ * L))) *
          (Real.sinh (μ * (L - s)) * f s)) (uIcc t L) := fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs; dsimp only
      rw [greenM_def]; split_ifs with h
      · ring
      · exact absurd hs.1 h
    rw [intervalIntegral.integral_congr heq2, intervalIntegral.integral_const_mul]
  rw [greenMOp_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
    (hii.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht))), h1, h2]

/-- Variation-of-parameters helper for `z(t) = u(t) ∫₀^t φ₁(s) ds + v(t) ∫_t^L φ₂(s) ds` with
`φ₁, φ₂ ∈ L¹[0, L]` and `u(t) φ₁(t) = v(t) φ₂(t)`. Proves `z ∈ MemW21Icc L`, exact first
derivative `u'(t) A(t) + v'(t) B(t)`, and a.e. second derivative formula on `(0, L)`. -/
private lemma variation_of_parameters_memW21Icc {L : ℝ} (hL : 0 < L)
    {u u' v v' φ₁ φ₂ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu' : ∀ t, HasDerivAt u (u' t) t) (hv' : ∀ t, HasDerivAt v (v' t) t)
    (hφ₁ : IntegrableOn φ₁ (Icc 0 L)) (hφ₂ : IntegrableOn φ₂ (Icc 0 L))
    (hcancel : ∀ t, u t * φ₁ t = v t * φ₂ t) :
    let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ₁ s
    let B : ℝ → ℝ := fun t ↦ ∫ s in t..L, φ₂ s
    let z : ℝ → ℝ := fun t ↦ u t * A t + v t * B t
    let d : ℝ → ℝ := fun t ↦ u' t * A t + v' t * B t
    MemW21Icc L z ∧
      EqOn (derivWithin z (Icc 0 L)) d (Icc 0 L) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 L),
        HasDerivAt d (deriv u' t * A t + deriv v' t * B t + u' t * φ₁ t - v' t * φ₂ t) t := by
  intro A B z d
  have hφ₁_ii : IntervalIntegrable φ₁ volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hφ₁
  have hφ₂_ii : IntervalIntegrable φ₂ volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hφ₂
  have hu'_eq : u' = deriv u := funext fun t ↦ (hu' t).deriv.symm
  have hv'_eq : v' = deriv v := funext fun t ↦ (hv' t).deriv.symm
  have hu'_c1 : ContDiff ℝ 1 u' := by rw [hu'_eq]; exact hu.iterate_deriv' 1 1
  have hv'_c1 : ContDiff ℝ 1 v' := by rw [hv'_eq]; exact hv.iterate_deriv' 1 1
  have hu'_deriv : ∀ t, HasDerivAt u' (deriv u' t) t := fun t ↦
    (hu'_c1.differentiable one_ne_zero t).hasDerivAt
  have hv'_deriv : ∀ t, HasDerivAt v' (deriv v' t) t := fun t ↦
    (hv'_c1.differentiable one_ne_zero t).hasDerivAt
  have h0_uIcc : (0 : ℝ) ∈ uIcc 0 L := by rw [uIcc_of_le hL.le]; exact left_mem_Icc.mpr hL.le
  have hA_ac : AbsolutelyContinuousOnInterval A 0 L :=
    hφ₁_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) h0_uIcc
  let C : ℝ := ∫ s in (0 : ℝ)..L, φ₂ s
  have hB_eq : EqOn B (fun t ↦ C - ∫ s in (0 : ℝ)..t, φ₂ s) (Icc 0 L) := fun t ht ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hφ₂_ii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
      (hφ₂_ii.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht)))
    dsimp only [B, C]; linarith [hsplit]
  have hB_ac : AbsolutelyContinuousOnInterval B 0 L := by
    have hI2_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, φ₂ s) 0 L :=
      hφ₂_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) h0_uIcc
    have hC_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C) 0 L :=
      (contDiffOn_const (c := C)).absolutelyContinuousOnInterval
    refine (hC_ac.sub hI2_ac).congr ?_
    rw [uIcc_of_le hL.le]; exact hB_eq.symm
  have hA_cont : ContinuousOn A (Icc 0 L) := by
    rw [← uIcc_of_le hL.le]; exact hA_ac.continuousOn
  have hB_cont : ContinuousOn B (Icc 0 L) := by
    rw [← uIcc_of_le hL.le]; exact hB_ac.continuousOn
  have hd_cont : ContinuousOn d (Icc 0 L) :=
    (hu'_c1.continuous.continuousOn.mul hA_cont).add (hv'_c1.continuous.continuousOn.mul hB_cont)
  have hd_ac : AbsolutelyContinuousOnInterval d 0 L := by
    have hu'_ac : AbsolutelyContinuousOnInterval u' 0 L :=
      (hu'_c1.contDiffOn (s := uIcc 0 L)).absolutelyContinuousOnInterval
    have hv'_ac : AbsolutelyContinuousOnInterval v' 0 L :=
      (hv'_c1.contDiffOn (s := uIcc 0 L)).absolutelyContinuousOnInterval
    exact (hu'_ac.fun_mul hA_ac).add (hv'_ac.fun_mul hB_ac)
  have hA_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 L), HasDerivAt A (φ₁ t) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hφ₁_ii.ae_hasDerivAt_integral] with t ht htIoo
    exact ht (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self htIoo) 0 h0_uIcc
  have hB_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 L), HasDerivAt B (-φ₂ t) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hφ₂_ii.ae_hasDerivAt_integral] with t ht htIoo
    have hI2 : HasDerivAt (fun x ↦ C - ∫ s in (0 : ℝ)..x, φ₂ s) (-φ₂ t) t := by
      simpa using (ht (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self htIoo) 0 h0_uIcc).const_sub C
    exact hI2.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with x hx
      exact hB_eq (Ioo_subset_Icc_self hx))
  have hd_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
      HasDerivAt d (deriv u' t * A t + deriv v' t * B t + u' t * φ₁ t - v' t * φ₂ t) t := by
    filter_upwards [hA_ae, hB_ae] with t htA htB
    exact (((hu'_deriv t).mul htA).add ((hv'_deriv t).mul htB)).congr_deriv (by ring)
  have hz_diff_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 L), HasDerivAt z (d t) t := by
    filter_upwards [hA_ae, hB_ae] with t htA htB
    have hcan : u' t * A t + u t * φ₁ t + (v' t * B t + v t * -φ₂ t) = d t := by
      dsimp only [d]; linarith [hcancel t]
    exact (((hu' t).mul htA).add ((hv' t).mul htB)).congr_deriv hcan
  have hFTC_z : ∀ x ∈ Icc 0 L, z x = z 0 + ∫ t in (0 : ℝ)..x, d t := fun x hx ↦ by
    have hz_ac : AbsolutelyContinuousOnInterval z 0 L := by
      have hu_ac : AbsolutelyContinuousOnInterval u 0 L :=
        (hu.contDiffOn.of_le (by norm_num)).absolutelyContinuousOnInterval
      have hv_ac : AbsolutelyContinuousOnInterval v 0 L :=
        (hv.contDiffOn.of_le (by norm_num)).absolutelyContinuousOnInterval
      exact (hu_ac.fun_mul hA_ac).add (hv_ac.fun_mul hB_ac)
    have hsub : uIcc 0 x ⊆ uIcc 0 L := by
      rw [uIcc_of_le hx.1, uIcc_of_le hL.le]; exact Icc_subset_Icc_right hx.2
    have hftc := (hz_ac.mono hsub).integral_deriv_eq_sub
    have hcongr : ∫ t in (0 : ℝ)..x, deriv z t = ∫ t in (0 : ℝ)..x, d t := by
      refine intervalIntegral.integral_congr_ae ?_
      have h_ae : ∀ᵐ t, t ∈ Ioo 0 L → HasDerivAt z (d t) t :=
        (ae_restrict_iff' measurableSet_Ioo).mp hz_diff_ae
      filter_upwards [h_ae, volume.ae_ne 0, volume.ae_ne L] with t ht ht0 htL hmem
      have htIcc : t ∈ Icc 0 L := (uIcc_of_le hL.le ▸ hsub) (uIoc_subset_uIcc hmem)
      exact (ht ⟨lt_of_le_of_ne htIcc.1 ht0.symm, lt_of_le_of_ne htIcc.2 htL⟩).deriv
    linarith [hftc, hcongr]
  let dp : ℝ → ℝ := fun t ↦ d (projIcc 0 L hL.le t)
  have hdp_cont : Continuous dp :=
    hd_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc 0 L hL.le t).2
  let Z : ℝ → ℝ := fun x ↦ z 0 + ∫ t in (0 : ℝ)..x, dp t
  have hZ_deriv : ∀ x, HasDerivAt Z (dp x) x := fun x ↦ by
    simpa [Z] using (intervalIntegral.integral_hasDerivAt_right (hdp_cont.intervalIntegrable 0 x)
      (hdp_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hdp_cont.continuousAt).const_add (z 0)
  have hZ_c1 : ContDiff ℝ 1 Z := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hZ_deriv x).differentiableAt, (funext fun x ↦ (hZ_deriv x).deriv) ▸ hdp_cont⟩
  have hEq_Z : EqOn Z z (Icc 0 L) := fun x hx ↦ by
    have hcongr : ∫ t in (0 : ℝ)..x, dp t = ∫ t in (0 : ℝ)..x, d t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx.1] at ht
        simp only [dp, projIcc_of_mem hL.le ⟨ht.1, ht.2.trans hx.2⟩]
    dsimp only [Z]; rw [hcongr, ← hFTC_z x hx]
  have hd_eq : EqOn (derivWithin z (Icc 0 L)) d (Icc 0 L) := fun x hx ↦ by
    rw [hEq_Z.symm.eventuallyEq_nhdsWithin.derivWithin_eq (hEq_Z hx).symm,
      ((hZ_deriv x).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hL x hx)]
    simp only [dp, projIcc_of_mem hL.le hx]
  have hz_ac : AbsolutelyContinuousOnInterval (derivWithin z (Icc 0 L)) 0 L := by
    refine hd_ac.congr ?_; rw [uIcc_of_le hL.le]; exact hd_eq.symm
  exact ⟨(memW21Icc_iff).mpr ⟨hZ_c1.contDiffOn.congr hEq_Z.symm, hz_ac⟩, hd_eq, hd_ae⟩

/-- For `f ∈ L¹[0, L]` (`0 < L`), `green0Op L f` belongs to `InDomainD0 L`. -/
theorem green0Op_inDomainD0 {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L)) :
    InDomainD0 L (green0Op L f) := by
  have hL_ne : L ≠ 0 := hL.ne'
  let u : ℝ → ℝ := fun t ↦ (L - t) / L
  let v : ℝ → ℝ := fun t ↦ t / L
  let φ₁ : ℝ → ℝ := fun s ↦ s * f s
  let φ₂ : ℝ → ℝ := fun s ↦ (L - s) * f s
  have hu : ContDiff ℝ 2 u := (contDiff_const.sub contDiff_id).div_const L
  have hv : ContDiff ℝ 2 v := contDiff_id.div_const L
  have hu' : ∀ t, HasDerivAt u (-1 / L) t := fun t ↦ by
    simpa [u] using ((hasDerivAt_id t).const_sub L).div_const L
  have hv' : ∀ t, HasDerivAt v (1 / L) t := fun t ↦ by
    simpa [v] using (hasDerivAt_id t).div_const L
  have hφ₁ : IntegrableOn φ₁ (Icc 0 L) := hf.continuousOn_mul continuousOn_id isCompact_Icc
  have hφ₂ : IntegrableOn φ₂ (Icc 0 L) :=
    hf.continuousOn_mul (continuous_const.sub continuous_id).continuousOn isCompact_Icc
  have hcancel : ∀ t, u t * φ₁ t = v t * φ₂ t := fun t ↦ by
    dsimp only [u, v, φ₁, φ₂]; field_simp [hL_ne]
  obtain ⟨hz_w21, -, -⟩ := variation_of_parameters_memW21Icc hL hu hv hu' hv' hφ₁ hφ₂ hcancel
  have hEq := green0Op_eq_vop hL hf
  have h0 : green0Op L f 0 = 0 := by
    rw [green0Op_apply]
    have heq0 : EqOn (fun s ↦ green0 L 0 s * f s) (fun _ ↦ (0 : ℝ)) (uIcc 0 L) := fun s hs ↦ by
      rw [uIcc_of_le hL.le] at hs; dsimp only; rw [green0_zero_left L hs, zero_mul]
    rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
  have hR : green0Op L f L = 0 := by
    rw [green0Op_apply]
    have heqR : EqOn (fun s ↦ green0 L L s * f s) (fun _ ↦ (0 : ℝ)) (uIcc 0 L) := fun s hs ↦ by
      rw [uIcc_of_le hL.le] at hs; dsimp only; rw [green0_right_left L hs, zero_mul]
    rw [intervalIntegral.integral_congr heqR, intervalIntegral.integral_zero]
  exact (inDomainD0_iff).mpr ⟨hz_w21.congr hL.le hEq.symm, h0, hR⟩

/-- Almost-everywhere right inversion `K₀ (G₀ f) = f` on `(0, L)` for `f ∈ L¹[0, L]` (`0 < L`). -/
theorem opK0_green0Op_ae {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 L), opK0 L (green0Op L f) t = f t := by
  have hL_ne : L ≠ 0 := hL.ne'
  let u : ℝ → ℝ := fun t ↦ (L - t) / L
  let v : ℝ → ℝ := fun t ↦ t / L
  let φ₁ : ℝ → ℝ := fun s ↦ s * f s
  let φ₂ : ℝ → ℝ := fun s ↦ (L - s) * f s
  let z : ℝ → ℝ :=
    fun t ↦ u t * (fun t ↦ ∫ s in (0 : ℝ)..t, φ₁ s) t + v t * (fun t ↦ ∫ s in t..L, φ₂ s) t
  have hu : ContDiff ℝ 2 u := (contDiff_const.sub contDiff_id).div_const L
  have hv : ContDiff ℝ 2 v := contDiff_id.div_const L
  have hu' : ∀ t, HasDerivAt u (-1 / L) t := fun t ↦ by
    simpa [u] using ((hasDerivAt_id t).const_sub L).div_const L
  have hv' : ∀ t, HasDerivAt v (1 / L) t := fun t ↦ by
    simpa [v] using (hasDerivAt_id t).div_const L
  have hφ₁ : IntegrableOn φ₁ (Icc 0 L) := hf.continuousOn_mul continuousOn_id isCompact_Icc
  have hφ₂ : IntegrableOn φ₂ (Icc 0 L) :=
    hf.continuousOn_mul (continuous_const.sub continuous_id).continuousOn isCompact_Icc
  have hcancel : ∀ t, u t * φ₁ t = v t * φ₂ t := fun t ↦ by
    dsimp only [u, v, φ₁, φ₂]; field_simp [hL_ne]
  obtain ⟨-, hd_eq, hd_ae⟩ := variation_of_parameters_memW21Icc hL hu hv hu' hv' hφ₁ hφ₂ hcancel
  have hEq : EqOn (green0Op L f) z (Icc 0 L) := green0Op_eq_vop hL hf
  filter_upwards [hd_ae, ae_restrict_mem measurableSet_Ioo] with t hdt htIoo
  have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds htIoo.1 htIoo.2
  have hloc_g : derivWithin (green0Op L f) (Icc 0 L) =ᶠ[𝓝 t]
      fun s ↦ (-1 / L) * (fun t ↦ ∫ s in (0 : ℝ)..t, φ₁ s) s +
        (1 / L) * (fun t ↦ ∫ s in t..L, φ₂ s) s := by
    filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
    have hsIcc : s ∈ Icc 0 L := Ioo_subset_Icc_self hs
    have h_ev : green0Op L f =ᶠ[𝓝[Icc 0 L] s] z := by
      filter_upwards [self_mem_nhdsWithin] with r hr; exact hEq hr
    rw [h_ev.derivWithin_eq (hEq hsIcc)]; exact hd_eq hsIcc
  have hd_val : deriv (fun _ : ℝ ↦ (-1 / L : ℝ)) t = 0 := deriv_const t (-1 / L)
  have hd_val2 : deriv (fun _ : ℝ ↦ (1 / L : ℝ)) t = 0 := deriv_const t (1 / L)
  have hderiv_lhs : deriv (derivWithin (green0Op L f) (Icc 0 L)) t =
      deriv (fun _ : ℝ ↦ (-1 / L : ℝ)) t * (∫ s in (0 : ℝ)..t, φ₁ s) +
        deriv (fun _ : ℝ ↦ (1 / L : ℝ)) t * (∫ s in t..L, φ₂ s) +
        (-1 / L) * φ₁ t - (1 / L) * φ₂ t := by
    rw [hloc_g.deriv_eq]; exact hdt.deriv
  rw [opK0_apply, iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
    derivWithin_of_mem_nhds hnhds, hderiv_lhs, hd_val, hd_val2]
  dsimp only [φ₁, φ₂]; field_simp [hL_ne]; ring

/-- `green0Op` is a.e.-injective on `L¹[0, L]` (`0 < L`). -/
theorem green0Op_injective_ae {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) (hg : IntegrableOn g (Icc 0 L))
    (h : ∀ t ∈ Icc 0 L, green0Op L f t = green0Op L g t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 L), f t = g t := by
  have heq : EqOn (green0Op L f) (green0Op L g) (Icc 0 L) := h
  have hK0 : ∀ t ∈ Ioo 0 L, opK0 L (green0Op L f) t = opK0 L (green0Op L g) t := fun t ht ↦ by
    have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hloc1 : derivWithin (green0Op L f) (Icc 0 L) =ᶠ[𝓝 t]
        derivWithin (green0Op L g) (Icc 0 L) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h_ev : green0Op L f =ᶠ[𝓝[Icc 0 L] s] green0Op L g := by
        filter_upwards [self_mem_nhdsWithin] with r hr; exact heq hr
      exact h_ev.derivWithin_eq (heq (Ioo_subset_Icc_self hs))
    rw [opK0_apply, opK0_apply, iteratedDerivWithin_succ (n := 1),
      iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one, iteratedDerivWithin_one,
      derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, hloc1.deriv_eq]
  filter_upwards [opK0_green0Op_ae hL hf, opK0_green0Op_ae hL hg,
    ae_restrict_mem measurableSet_Ioo] with t htf htg ht
  rw [← htf, ← htg, hK0 t ht]

/-- Injectivity of `K₀` on `InDomainD0 L` (`0 < L`): if `K₀ y = 0` a.e. on `(0, L)`, then
`y = 0` on `[0, L]`. -/
theorem opK0_injective_on_inDomainD0 {L : ℝ} (hL : 0 < L) {y : ℝ → ℝ} (hy : InDomainD0 L y)
    (h0 : ∀ᵐ s ∂volume.restrict (Ioo 0 L), opK0 L y s = 0) :
    EqOn y 0 (Icc 0 L) := fun t ht ↦ by
  rw [eq_green0Op_opK0 hL hy ht, green0Op_apply]
  have h_ae : ∀ᵐ s, s ∈ Ioo 0 L → opK0 L y s = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp h0
  have hae_prod : ∀ᵐ s ∂volume.restrict (Ioc 0 L), green0 L t s * opK0 L y s = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_ae, volume.ae_ne L] with s hs hsL hsIoc
    rw [hs ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsL⟩, mul_zero]
  rw [intervalIntegral.integral_of_le hL.le]
  exact integral_eq_zero_of_ae hae_prod

/-- Exact representation `y(t) = ∫₀^L G_M(t, s) K_M y(s) ds` for `y ∈ InDomainD0 L`
(`0 < L`, `0 < M`). -/
theorem eq_greenMOp_opKM {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {y : ℝ → ℝ} (hy : InDomainD0 L y)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    y t = greenMOp M L (opKM M L y) t := by
  have hy_w21 : MemW21Icc L y := ((inDomainD0_iff).mp hy).1
  have hy_bc : y 0 = 0 ∧ y L = 0 := ((inDomainD0_iff).mp hy).2
  have hy_c1 : ContDiffOn ℝ 1 y (Icc 0 L) := ((memW21Icc_iff).mp hy_w21).1
  have hy_ac1 : AbsolutelyContinuousOnInterval (derivWithin y (Icc 0 L)) 0 L :=
    ((memW21Icc_iff).mp hy_w21).2
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hμ_sq : μ ^ 2 = M := Real.sq_sqrt hM.le
  have hshL : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hshL_ne : Real.sinh (μ * L) ≠ 0 := hshL.ne'
  have hy2_int : IntegrableOn (iteratedDerivWithin 2 y (Icc 0 L)) (Icc 0 L) :=
    hy_w21.integrableOn_deriv2 hL.le
  have hy0_cont : ContinuousOn y (Icc 0 L) := hy_c1.continuousOn
  have hby_parts2 : ∀ a b : ℝ, a ∈ Icc 0 L → b ∈ Icc 0 L →
      ∀ (u u' : ℝ → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 u' →
        (∀ s, HasDerivAt u (u' s) s) → (∀ s, HasDerivAt u' (M * u s) s) →
        ∫ s in a..b, u s * opKM M L y s =
          -(u b * derivWithin y (Icc 0 L) b - u a * derivWithin y (Icc 0 L) a) +
            (u' b * y b - u' a * y a) := by
    intro a b ha hb u u' hu hu' hdu hdu'
    have hsub : uIcc a b ⊆ Icc 0 L := uIcc_subset_Icc ha hb
    have hsub' : uIcc a b ⊆ uIcc 0 L := by rw [uIcc_of_le hL.le]; exact hsub
    have hu_ac : AbsolutelyContinuousOnInterval u a b :=
      (hu.contDiffOn.of_le (by norm_num)).absolutelyContinuousOnInterval
    have hu'_ac : AbsolutelyContinuousOnInterval u' a b :=
      (hu'.contDiffOn.of_le (by norm_num)).absolutelyContinuousOnInterval
    have hy_ac : AbsolutelyContinuousOnInterval y a b :=
      (hy_c1.mono hsub).absolutelyContinuousOnInterval
    have hv_ac : AbsolutelyContinuousOnInterval (derivWithin y (Icc 0 L)) a b := hy_ac1.mono hsub'
    have hibp1 := hu_ac.integral_mul_deriv_eq_deriv_mul hv_ac
    have hibp2 := hu'_ac.integral_mul_deriv_eq_deriv_mul hy_ac
    have hlhs1 : ∫ s in a..b, u s * deriv (derivWithin y (Icc 0 L)) s =
        ∫ s in a..b, u s * iteratedDerivWithin 2 y (Icc 0 L) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne 0, volume.ae_ne L] with s hs0 hsL hmem
      have hsIcc : s ∈ Icc 0 L := hsub (uIoc_subset_uIcc hmem)
      have hsIoo : s ∈ Ioo 0 L := ⟨lt_of_le_of_ne hsIcc.1 hs0.symm, lt_of_le_of_ne hsIcc.2 hsL⟩
      rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
        derivWithin_of_mem_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2)]
    have hlhs2 : ∫ s in a..b, u' s * deriv y s = ∫ s in a..b, u' s * derivWithin y (Icc 0 L) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne 0, volume.ae_ne L] with s hs0 hsL hmem
      have hsIcc : s ∈ Icc 0 L := hsub (uIoc_subset_uIcc hmem)
      have hsIoo : s ∈ Ioo 0 L := ⟨lt_of_le_of_ne hsIcc.1 hs0.symm, lt_of_le_of_ne hsIcc.2 hsL⟩
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2)]
    have hrhs1 : ∫ s in a..b, deriv u s * derivWithin y (Icc 0 L) s =
        ∫ s in a..b, u' s * derivWithin y (Icc 0 L) s :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [(hdu s).deriv]
    have hrhs2 : ∫ s in a..b, deriv u' s * y s = ∫ s in a..b, u s * (M * y s) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [(hdu' s).deriv]; ring
    have hii1 : IntervalIntegrable (fun s ↦ u s * (-iteratedDerivWithin 2 y (Icc 0 L) s))
        volume a b := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr ?_ |>.mono_set hsub'
      exact hy2_int.neg.continuousOn_mul hu.continuous.continuousOn isCompact_Icc
    have hii2 : IntervalIntegrable (fun s ↦ u s * (M * y s)) volume a b := by
      have hc : ContinuousOn (fun s ↦ u s * (M * y s)) (uIcc a b) :=
        (hu.continuous.continuousOn.mul (continuousOn_const.mul hy0_cont)).mono hsub
      exact hc.intervalIntegrable
    have hadd_eq : ∫ s in a..b, u s * opKM M L y s =
        ∫ s in a..b, (u s * (-iteratedDerivWithin 2 y (Icc 0 L) s) + u s * (M * y s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [opKM_apply]; ring
    rw [hadd_eq, intervalIntegral.integral_add hii1 hii2]
    have hneg_eq : ∫ s in a..b, u s * (-iteratedDerivWithin 2 y (Icc 0 L) s) =
        -(∫ s in a..b, u s * iteratedDerivWithin 2 y (Icc 0 L) s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hneg_eq, ← hlhs1, hibp1, hrhs1, ← hlhs2, hibp2, hrhs2]
    ring
  let c₁ := Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))
  let c₂ := Real.sinh (μ * t) / (μ * Real.sinh (μ * L))
  let u₁ : ℝ → ℝ := fun s ↦ c₁ * Real.sinh (μ * s)
  let u₁' : ℝ → ℝ := fun s ↦ c₁ * μ * Real.cosh (μ * s)
  let u₂ : ℝ → ℝ := fun s ↦ c₂ * Real.sinh (μ * (L - s))
  let u₂' : ℝ → ℝ := fun s ↦ -c₂ * μ * Real.cosh (μ * (L - s))
  have hu₁_c2 : ContDiff ℝ 2 u₁ :=
    contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
  have hu₁'_c2 : ContDiff ℝ 2 u₁' :=
    contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))
  have hu₂_c2 : ContDiff ℝ 2 u₂ :=
    contDiff_const.mul
      (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hu₂'_c2 : ContDiff ℝ 2 u₂' :=
    contDiff_const.mul
      (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hdu₁ : ∀ s, HasDerivAt u₁ (u₁' s) s := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ c₁ * Real.sinh (μ * x))
        (c₁ * (Real.cosh (μ * s) * (μ * 1))) s :=
      (((hasDerivAt_id s).const_mul μ).sinh).const_mul c₁
    exact hd.congr_deriv (by dsimp only [u₁']; ring)
  have hdu₁' : ∀ s, HasDerivAt u₁' (M * u₁ s) s := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ c₁ * μ * Real.cosh (μ * x))
        (c₁ * μ * (Real.sinh (μ * s) * (μ * 1))) s :=
      (((hasDerivAt_id s).const_mul μ).cosh).const_mul (c₁ * μ)
    refine hd.congr_deriv ?_; dsimp only [u₁]
    calc
      c₁ * μ * (Real.sinh (μ * s) * (μ * 1)) = c₁ * μ ^ 2 * Real.sinh (μ * s) := by ring
      _ = M * (c₁ * Real.sinh (μ * s)) := by rw [hμ_sq]; ring
  have hdu₂ : ∀ s, HasDerivAt u₂ (u₂' s) s := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ c₂ * Real.sinh (μ * (L - x)))
        (c₂ * (Real.cosh (μ * (L - s)) * (μ * -1))) s :=
      ((((hasDerivAt_id s).const_sub L).const_mul μ).sinh).const_mul c₂
    exact hd.congr_deriv (by dsimp only [u₂']; ring)
  have hdu₂' : ∀ s, HasDerivAt u₂' (M * u₂ s) s := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ -c₂ * μ * Real.cosh (μ * (L - x)))
        (-c₂ * μ * (Real.sinh (μ * (L - s)) * (μ * -1))) s :=
      ((((hasDerivAt_id s).const_sub L).const_mul μ).cosh).const_mul (-c₂ * μ)
    refine hd.congr_deriv ?_; dsimp only [u₂]
    calc
      -c₂ * μ * (Real.sinh (μ * (L - s)) * (μ * -1)) = c₂ * μ ^ 2 * Real.sinh (μ * (L - s)) := by
        ring
      _ = M * (c₂ * Real.sinh (μ * (L - s))) := by rw [hμ_sq]; ring
  have h1 : ∫ s in (0 : ℝ)..t, greenM M L t s * opKM M L y s =
      -(u₁ t * derivWithin y (Icc 0 L) t - u₁ 0 * derivWithin y (Icc 0 L) 0) +
        (u₁' t * y t - u₁' 0 * y 0) := by
    have heq : EqOn (fun s ↦ greenM M L t s * opKM M L y s) (fun s ↦ u₁ s * opKM M L y s)
        (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; dsimp only [u₁, c₁]
      rw [greenM_symm, greenM_def]; split_ifs with h
      · ring
      · exact absurd hs.2 h
    rw [intervalIntegral.integral_congr heq]
    exact hby_parts2 0 t (left_mem_Icc.mpr hL.le) ht u₁ u₁' hu₁_c2 hu₁'_c2 hdu₁ hdu₁'
  have h2 : ∫ s in t..L, greenM M L t s * opKM M L y s =
      -(u₂ L * derivWithin y (Icc 0 L) L - u₂ t * derivWithin y (Icc 0 L) t) +
        (u₂' L * y L - u₂' t * y t) := by
    have heq : EqOn (fun s ↦ greenM M L t s * opKM M L y s) (fun s ↦ u₂ s * opKM M L y s)
        (uIcc t L) := fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs; dsimp only [u₂, c₂]
      rw [greenM_def]; split_ifs with h
      · ring
      · exact absurd hs.1 h
    rw [intervalIntegral.integral_congr heq]
    exact hby_parts2 t L ht (right_mem_Icc.mpr hL.le) u₂ u₂' hu₂_c2 hu₂'_c2 hdu₂ hdu₂'
  have hint_prod : IntervalIntegrable (fun s ↦ greenM M L t s * opKM M L y s) volume 0 L := by
    have hop_int : IntegrableOn (opKM M L y) (Icc 0 L) := by
      have hm : IntegrableOn (fun x ↦ M * y x) (Icc 0 L) :=
        (continuousOn_const.mul hy0_cont).integrableOn_Icc
      have hadd_i : IntegrableOn (fun x ↦ -iteratedDerivWithin 2 y (Icc 0 L) x + M * y x)
          (Icc 0 L) := hy2_int.neg.add hm
      exact hadd_i.congr_fun (fun x _ ↦ (opKM_apply M L y x).symm) measurableSet_Icc
    exact greenM_mul_intervalIntegrable hL hop_int t
  rw [greenMOp_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_prod.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
    (hint_prod.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht))), h1, h2]
  have hu₁_0 : u₁ 0 = 0 := by simp [u₁]
  have hu₂_L : u₂ L = 0 := by simp [u₂]
  have hu_t : u₁ t = u₂ t := by dsimp only [u₁, u₂, c₁, c₂]; ring
  have hadd_sinh : Real.sinh (μ * (L - t)) * Real.cosh (μ * t) +
      Real.sinh (μ * t) * Real.cosh (μ * (L - t)) = Real.sinh (μ * L) := by
    have h := (Real.sinh_add (μ * (L - t)) (μ * t)).symm
    rw [show μ * (L - t) + μ * t = μ * L by ring] at h; linarith
  rw [hu₁_0, hu₂_L, hu_t, hy_bc.1, hy_bc.2]
  have hRHS_diff : u₁' t * y t - u₂' t * y t = y t := by
    dsimp only [u₁', u₂', c₁, c₂]; field_simp
    have hstep : y t * (Real.sinh (μ * (L - t)) * Real.cosh (μ * t) +
        Real.sinh (μ * t) * Real.cosh (μ * (L - t))) = Real.sinh (μ * L) * y t := by
      rw [hadd_sinh, mul_comm]
    linarith [hstep]
  linarith [hRHS_diff]

/-- For `f ∈ L¹[0, L]` (`0 < L`, `0 < M`), `greenMOp M L f` belongs to `InDomainD0 L`. -/
theorem greenMOp_inDomainD0 {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) :
    InDomainD0 L (greenMOp M L f) := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hshL : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  let u : ℝ → ℝ := fun t ↦ Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))
  let v : ℝ → ℝ := fun t ↦ Real.sinh (μ * t) / (μ * Real.sinh (μ * L))
  let φ₁ : ℝ → ℝ := fun s ↦ Real.sinh (μ * s) * f s
  let φ₂ : ℝ → ℝ := fun s ↦ Real.sinh (μ * (L - s)) * f s
  have hu : ContDiff ℝ 2 u :=
    (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _
  have hv : ContDiff ℝ 2 v :=
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _
  have hu' : ∀ t, HasDerivAt u (-μ * Real.cosh (μ * (L - t)) / (μ * Real.sinh (μ * L))) t :=
    fun t ↦ by
      have hd : HasDerivAt (fun x ↦ Real.sinh (μ * (L - x)) / (μ * Real.sinh (μ * L)))
          (Real.cosh (μ * (L - t)) * (μ * -1) / (μ * Real.sinh (μ * L))) t :=
        ((((hasDerivAt_id t).const_sub L).const_mul μ).sinh).div_const (μ * Real.sinh (μ * L))
      exact hd.congr_deriv (by ring)
  have hv' : ∀ t, HasDerivAt v (μ * Real.cosh (μ * t) / (μ * Real.sinh (μ * L))) t :=
    fun t ↦ by
      have hd : HasDerivAt (fun x ↦ Real.sinh (μ * x) / (μ * Real.sinh (μ * L)))
          (Real.cosh (μ * t) * (μ * 1) / (μ * Real.sinh (μ * L))) t :=
        (((hasDerivAt_id t).const_mul μ).sinh).div_const (μ * Real.sinh (μ * L))
      exact hd.congr_deriv (by ring)
  have hφ₁ : IntegrableOn φ₁ (Icc 0 L) :=
    hf.continuousOn_mul
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
      isCompact_Icc
  have hφ₂ : IntegrableOn φ₂ (Icc 0 L) :=
    hf.continuousOn_mul
      (Real.continuous_sinh.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn isCompact_Icc
  have hcancel : ∀ t, u t * φ₁ t = v t * φ₂ t := fun t ↦ by
    dsimp only [u, v, φ₁, φ₂]; ring
  obtain ⟨hz_w21, -, -⟩ := variation_of_parameters_memW21Icc hL hu hv hu' hv' hφ₁ hφ₂ hcancel
  have hEq := greenMOp_eq_vop (M := M) hL hf
  have h0 : greenMOp M L f 0 = 0 := by
    rw [greenMOp_apply]
    have heq0 : EqOn (fun s ↦ greenM M L 0 s * f s) (fun _ ↦ (0 : ℝ)) (uIcc 0 L) := fun s hs ↦ by
      rw [uIcc_of_le hL.le] at hs; dsimp only; rw [greenM_zero_left M L hs, zero_mul]
    rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
  have hR : greenMOp M L f L = 0 := by
    rw [greenMOp_apply]
    have heqR : EqOn (fun s ↦ greenM M L L s * f s) (fun _ ↦ (0 : ℝ)) (uIcc 0 L) := fun s hs ↦ by
      rw [uIcc_of_le hL.le] at hs; dsimp only; rw [greenM_right_left M L hs, zero_mul]
    rw [intervalIntegral.integral_congr heqR, intervalIntegral.integral_zero]
  exact (inDomainD0_iff).mpr ⟨hz_w21.congr hL.le hEq.symm, h0, hR⟩

/-- Almost-everywhere right inversion `K_M (G_M f) = f` on `(0, L)` for `f ∈ L¹[0, L]`
(`0 < L`, `0 < M`). -/
theorem opKM_greenMOp_ae {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 L), opKM M L (greenMOp M L f) t = f t := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hμ_sq : μ ^ 2 = M := Real.sq_sqrt hM.le
  have hshL : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hshL_ne : Real.sinh (μ * L) ≠ 0 := hshL.ne'
  let u : ℝ → ℝ := fun t ↦ Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))
  let v : ℝ → ℝ := fun t ↦ Real.sinh (μ * t) / (μ * Real.sinh (μ * L))
  let u' : ℝ → ℝ := fun t ↦ -μ * Real.cosh (μ * (L - t)) / (μ * Real.sinh (μ * L))
  let v' : ℝ → ℝ := fun t ↦ μ * Real.cosh (μ * t) / (μ * Real.sinh (μ * L))
  let φ₁ : ℝ → ℝ := fun s ↦ Real.sinh (μ * s) * f s
  let φ₂ : ℝ → ℝ := fun s ↦ Real.sinh (μ * (L - s)) * f s
  let z : ℝ → ℝ :=
    fun t ↦ u t * (fun t ↦ ∫ s in (0 : ℝ)..t, φ₁ s) t + v t * (fun t ↦ ∫ s in t..L, φ₂ s) t
  have hu : ContDiff ℝ 2 u :=
    (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _
  have hv : ContDiff ℝ 2 v :=
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _
  have hu' : ∀ t, HasDerivAt u (u' t) t := fun t ↦ by
    have hd : HasDerivAt (fun x ↦ Real.sinh (μ * (L - x)) / (μ * Real.sinh (μ * L)))
        (Real.cosh (μ * (L - t)) * (μ * -1) / (μ * Real.sinh (μ * L))) t :=
      ((((hasDerivAt_id t).const_sub L).const_mul μ).sinh).div_const (μ * Real.sinh (μ * L))
    exact hd.congr_deriv (by dsimp only [u']; ring)
  have hv' : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
    have hd : HasDerivAt (fun x ↦ Real.sinh (μ * x) / (μ * Real.sinh (μ * L)))
        (Real.cosh (μ * t) * (μ * 1) / (μ * Real.sinh (μ * L))) t :=
      (((hasDerivAt_id t).const_mul μ).sinh).div_const (μ * Real.sinh (μ * L))
    exact hd.congr_deriv (by dsimp only [v']; ring)
  have hφ₁ : IntegrableOn φ₁ (Icc 0 L) :=
    hf.continuousOn_mul
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
      isCompact_Icc
  have hφ₂ : IntegrableOn φ₂ (Icc 0 L) :=
    hf.continuousOn_mul
      (Real.continuous_sinh.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn isCompact_Icc
  have hcancel : ∀ t, u t * φ₁ t = v t * φ₂ t := fun t ↦ by
    dsimp only [u, v, φ₁, φ₂]; ring
  obtain ⟨-, hd_eq, hd_ae⟩ := variation_of_parameters_memW21Icc hL hu hv hu' hv' hφ₁ hφ₂ hcancel
  have hEq : EqOn (greenMOp M L f) z (Icc 0 L) := greenMOp_eq_vop (M := M) hL hf
  filter_upwards [hd_ae, ae_restrict_mem measurableSet_Ioo] with t hdt htIoo
  have htIcc : t ∈ Icc 0 L := Ioo_subset_Icc_self htIoo
  have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds htIoo.1 htIoo.2
  have hloc_g : derivWithin (greenMOp M L f) (Icc 0 L) =ᶠ[𝓝 t]
      fun s ↦ u' s * (fun t ↦ ∫ s in (0 : ℝ)..t, φ₁ s) s +
        v' s * (fun t ↦ ∫ s in t..L, φ₂ s) s := by
    filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
    have hsIcc : s ∈ Icc 0 L := Ioo_subset_Icc_self hs
    have h_ev : greenMOp M L f =ᶠ[𝓝[Icc 0 L] s] z := by
      filter_upwards [self_mem_nhdsWithin] with r hr; exact hEq hr
    rw [h_ev.derivWithin_eq (hEq hsIcc)]; exact hd_eq hsIcc
  have hdu' : deriv u' t = M * u t := by
    have hd0 : HasDerivAt (fun x ↦ -μ / (μ * Real.sinh (μ * L)) * Real.cosh (μ * (L - x)))
        (-μ / (μ * Real.sinh (μ * L)) * (Real.sinh (μ * (L - t)) * (μ * -1))) t :=
      ((((hasDerivAt_id t).const_sub L).const_mul μ).cosh).const_mul (-μ / (μ * Real.sinh (μ * L)))
    have hd1 : HasDerivAt u' (-μ / (μ * Real.sinh (μ * L)) *
        (Real.sinh (μ * (L - t)) * (μ * -1))) t := by
      refine hd0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [u']; ring
    have hd' : HasDerivAt u' (M * u t) t := by
      refine hd1.congr_deriv ?_; dsimp only [u]
      calc
        -μ / (μ * Real.sinh (μ * L)) * (Real.sinh (μ * (L - t)) * (μ * -1))
          = μ ^ 2 * (Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))) := by
              field_simp [hμ_ne, hshL_ne]
        _ = M * (Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))) := by rw [hμ_sq]
    exact hd'.deriv
  have hdv' : deriv v' t = M * v t := by
    have hd0 : HasDerivAt (fun x ↦ μ / (μ * Real.sinh (μ * L)) * Real.cosh (μ * x))
        (μ / (μ * Real.sinh (μ * L)) * (Real.sinh (μ * t) * (μ * 1))) t :=
      (((hasDerivAt_id t).const_mul μ).cosh).const_mul (μ / (μ * Real.sinh (μ * L)))
    have hd1 : HasDerivAt v' (μ / (μ * Real.sinh (μ * L)) * (Real.sinh (μ * t) * (μ * 1))) t := by
      refine hd0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [v']; ring
    have hd' : HasDerivAt v' (M * v t) t := by
      refine hd1.congr_deriv ?_; dsimp only [v]
      calc
        μ / (μ * Real.sinh (μ * L)) * (Real.sinh (μ * t) * (μ * 1))
          = μ ^ 2 * (Real.sinh (μ * t) / (μ * Real.sinh (μ * L))) := by
              field_simp [hμ_ne, hshL_ne]
        _ = M * (Real.sinh (μ * t) / (μ * Real.sinh (μ * L))) := by rw [hμ_sq]
    exact hd'.deriv
  have hadd_sinh : Real.sinh (μ * (L - t)) * Real.cosh (μ * t) +
      Real.sinh (μ * t) * Real.cosh (μ * (L - t)) = Real.sinh (μ * L) := by
    have h := (Real.sinh_add (μ * (L - t)) (μ * t)).symm
    rw [show μ * (L - t) + μ * t = μ * L by ring] at h; linarith
  have hderiv_lhs : deriv (derivWithin (greenMOp M L f) (Icc 0 L)) t =
      deriv u' t * (∫ s in (0 : ℝ)..t, φ₁ s) + deriv v' t * (∫ s in t..L, φ₂ s) +
        u' t * φ₁ t - v' t * φ₂ t := by
    rw [hloc_g.deriv_eq]; exact hdt.deriv
  rw [opKM_apply, iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
    derivWithin_of_mem_nhds hnhds, hderiv_lhs, hdu', hdv', hEq htIcc]
  set I₁ : ℝ := ∫ s in (0 : ℝ)..t, φ₁ s
  set I₂ : ℝ := ∫ s in t..L, φ₂ s
  change -(M * u t * I₁ + M * v t * I₂ + u' t * φ₁ t - v' t * φ₂ t) +
      M * (u t * I₁ + v t * I₂) = f t
  dsimp only [u, v, u', v', φ₁, φ₂]
  field_simp [hμ_ne, hshL_ne]
  have hstep : -(-(μ * Real.cosh (μ * (L - t)) * (Real.sinh (μ * t) * f t)) -
      μ * Real.cosh (μ * t) * (Real.sinh (μ * (L - t)) * f t)) =
      μ * Real.sinh (μ * L) * f t := by
    calc
      -(-(μ * Real.cosh (μ * (L - t)) * (Real.sinh (μ * t) * f t)) -
          μ * Real.cosh (μ * t) * (Real.sinh (μ * (L - t)) * f t))
        = μ * f t * (Real.sinh (μ * (L - t)) * Real.cosh (μ * t) +
            Real.sinh (μ * t) * Real.cosh (μ * (L - t))) := by ring
      _ = μ * f t * Real.sinh (μ * L) := by rw [hadd_sinh]
      _ = μ * Real.sinh (μ * L) * f t := by ring
  linarith [hstep]

/-- `greenMOp` is a.e.-injective on `L¹[0, L]` (`0 < L`, `0 < M`). -/
theorem greenMOp_injective_ae {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) (hg : IntegrableOn g (Icc 0 L))
    (h : ∀ t ∈ Icc 0 L, greenMOp M L f t = greenMOp M L g t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 L), f t = g t := by
  have heq : EqOn (greenMOp M L f) (greenMOp M L g) (Icc 0 L) := h
  have hKM : ∀ t ∈ Ioo 0 L, opKM M L (greenMOp M L f) t = opKM M L (greenMOp M L g) t :=
    fun t ht ↦ by
      have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hloc1 : derivWithin (greenMOp M L f) (Icc 0 L) =ᶠ[𝓝 t]
          derivWithin (greenMOp M L g) (Icc 0 L) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have h_ev : greenMOp M L f =ᶠ[𝓝[Icc 0 L] s] greenMOp M L g := by
          filter_upwards [self_mem_nhdsWithin] with r hr; exact heq hr
        exact h_ev.derivWithin_eq (heq (Ioo_subset_Icc_self hs))
      rw [opKM_apply, opKM_apply, iteratedDerivWithin_succ (n := 1),
        iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one, iteratedDerivWithin_one,
        derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, hloc1.deriv_eq,
        heq (Ioo_subset_Icc_self ht)]
  filter_upwards [opKM_greenMOp_ae hL hM hf, opKM_greenMOp_ae hL hM hg,
    ae_restrict_mem measurableSet_Ioo] with t htf htg ht
  rw [← htf, ← htg, hKM t ht]

/-- Injectivity of `K_M` on `InDomainD0 L` (`0 < L`, `0 < M`): if `K_M y = 0` a.e. on `(0, L)`,
then `y = 0` on `[0, L]`. -/
theorem opKM_injective_on_inDomainD0 {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {y : ℝ → ℝ}
    (hy : InDomainD0 L y) (h0 : ∀ᵐ s ∂volume.restrict (Ioo 0 L), opKM M L y s = 0) :
    EqOn y 0 (Icc 0 L) := fun t ht ↦ by
  rw [eq_greenMOp_opKM hL hM hy ht, greenMOp_apply]
  have h_ae : ∀ᵐ s, s ∈ Ioo 0 L → opKM M L y s = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp h0
  have hae_prod : ∀ᵐ s ∂volume.restrict (Ioc 0 L), greenM M L t s * opKM M L y s = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_ae, volume.ae_ne L] with s hs hsL hsIoc
    rw [hs ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsL⟩, mul_zero]
  rw [intervalIntegral.integral_of_le hL.le]
  exact integral_eq_zero_of_ae hae_prod

/-- Nonnegativity of `green0Op L f` for `f ≥ 0` on `[0, L]`. -/
theorem green0Op_nonneg_of_nonneg {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_nn : ∀ s ∈ Icc 0 L, 0 ≤ f s) {t : ℝ} (ht : t ∈ Icc 0 L) : 0 ≤ green0Op L f t := by
  rw [green0Op_apply]
  refine intervalIntegral.integral_nonneg hL.le fun s hs ↦ ?_
  exact mul_nonneg (green0_nonneg hL ht hs) (hf_nn s hs)

/-- Pointwise upper bound `0 ≤ (G₀ f)(t) ≤ G₀(t, t) ∫₀^L f(s) ds` for `f ≥ 0` on `[0, L]`. -/
theorem green0Op_le_diag_mul_integral {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) (hf_nn : ∀ s ∈ Icc 0 L, 0 ≤ f s) {t : ℝ}
    (ht : t ∈ Icc 0 L) :
    green0Op L f t ≤ green0 L t t * ∫ s in (0 : ℝ)..L, f s := by
  have hii_f : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hf
  have hii_gf := green0_mul_intervalIntegrable hL hf t
  rw [green0Op_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hL.le hii_gf (hii_f.const_mul _) fun s hs ↦ ?_
  exact mul_le_mul_of_nonneg_right (green0_le_diag hL ht s) (hf_nn s hs)

/-- Strict interior positivity of `green0Op L f` when `f ≥ 0` on `[0, L]` and `0 < ∫₀^L f`. -/
theorem green0Op_pos_of_nonneg {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L))
    (hf_nn : ∀ s ∈ Icc 0 L, 0 ≤ f s) (hf_pos : 0 < ∫ s in (0 : ℝ)..L, f s) {t : ℝ}
    (ht : t ∈ Ioo 0 L) : 0 < green0Op L f t := by
  have hii := green0_mul_intervalIntegrable hL hf t
  rw [green0Op_apply]
  by_contra hle
  push Not at hle
  have h0 : ∫ s in (0 : ℝ)..L, green0 L t s * f s = 0 :=
    le_antisymm hle (intervalIntegral.integral_nonneg hL.le fun s hs ↦
      mul_nonneg (green0_nonneg hL (Ioo_subset_Icc_self ht) hs) (hf_nn s hs))
  have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 L), green0 L t s * f s = 0 := by
    rw [intervalIntegral.integral_of_le hL.le] at h0
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hii.1).mp h0
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (green0_nonneg hL (Ioo_subset_Icc_self ht) (Ioc_subset_Icc_self hs))
      (hf_nn s (Ioc_subset_Icc_self hs))
  have hae_f : ∀ᵐ s ∂volume.restrict (Ioc 0 L), f s = 0 := by
    have hne : ∀ᵐ s ∂volume.restrict (Ioc 0 L), s ≠ L := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne L] with s hs _ ; exact hs
    filter_upwards [hae, hne, ae_restrict_mem measurableSet_Ioc] with s hs hsL hsIoc
    exact (mul_eq_zero.mp hs).resolve_left
      (green0_pos ht ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsL⟩).ne'
  have hf0 : ∫ s in (0 : ℝ)..L, f s = 0 := by
    rw [intervalIntegral.integral_of_le hL.le]; exact integral_eq_zero_of_ae hae_f
  linarith

/-- Nonnegativity of `greenMOp M L f` for `f ≥ 0` on `[0, L]` (`0 < L`, `0 < M`). -/
theorem greenMOp_nonneg_of_nonneg {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {f : ℝ → ℝ}
    (hf_nn : ∀ s ∈ Icc 0 L, 0 ≤ f s) {t : ℝ} (ht : t ∈ Icc 0 L) : 0 ≤ greenMOp M L f t := by
  rw [greenMOp_apply]
  refine intervalIntegral.integral_nonneg hL.le fun s hs ↦ ?_
  exact mul_nonneg (greenM_nonneg hL hM ht hs) (hf_nn s hs)

/-- Sharp lower and upper pointwise bounds
`(√M / sinh(√M L)) G_M(t, t) ∫₀^L G_M(s, s) f(s) ds ≤ (G_M f)(t) ≤ G_M(t, t) ∫₀^L f(s) ds`
for `f ≥ 0` on `[0, L]` (`0 < L`, `0 < M`). -/
theorem greenMOp_bounds_of_nonneg {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) (hf_nn : ∀ s ∈ Icc 0 L, 0 ≤ f s) {t : ℝ}
    (ht : t ∈ Icc 0 L) :
    √M / Real.sinh (√M * L) * greenM M L t t * ∫ s in (0 : ℝ)..L, greenM M L s s * f s ≤
      greenMOp M L f t ∧
      greenMOp M L f t ≤ greenM M L t t * ∫ s in (0 : ℝ)..L, f s := by
  have hcont_d : ContinuousOn (fun s ↦ greenM M L s s) (Icc 0 L) :=
    ((continuous_uncurry_greenM M L).comp (continuous_id.prodMk continuous_id)).continuousOn
  have hii_f : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hf
  have hii_d : IntervalIntegrable (fun s ↦ greenM M L s s * f s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hf.continuousOn_mul hcont_d isCompact_Icc)
  have hii_gf := greenM_mul_intervalIntegrable (M := M) hL hf t
  constructor
  · rw [greenMOp_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le (hii_d.const_mul _) hii_gf fun s hs ↦ ?_
    have hlow := (greenM_lower_prod hL hM ht hs).2
    calc
      √M / Real.sinh (√M * L) * greenM M L t t * (greenM M L s s * f s)
        = (√M / Real.sinh (√M * L) * greenM M L t t * greenM M L s s) * f s := by ring
      _ ≤ greenM M L t s * f s := mul_le_mul_of_nonneg_right hlow (hf_nn s hs)
  · rw [greenMOp_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le hii_gf (hii_f.const_mul _) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_right (greenM_le_diag hL hM ht s) (hf_nn s hs)

/-- Strict interior positivity of `greenMOp M L f` when `f ≥ 0` on `[0, L]` and `0 < ∫₀^L f`. -/
theorem greenMOp_pos_of_nonneg {M L : ℝ} (hL : 0 < L) (hM : 0 < M) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 L)) (hf_nn : ∀ s ∈ Icc 0 L, 0 ≤ f s)
    (hf_pos : 0 < ∫ s in (0 : ℝ)..L, f s) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    0 < greenMOp M L f t := by
  have hii := greenM_mul_intervalIntegrable (M := M) hL hf t
  rw [greenMOp_apply]
  by_contra hle
  push Not at hle
  have h0 : ∫ s in (0 : ℝ)..L, greenM M L t s * f s = 0 :=
    le_antisymm hle (intervalIntegral.integral_nonneg hL.le fun s hs ↦
      mul_nonneg (greenM_nonneg hL hM (Ioo_subset_Icc_self ht) hs) (hf_nn s hs))
  have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 L), greenM M L t s * f s = 0 := by
    rw [intervalIntegral.integral_of_le hL.le] at h0
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hii.1).mp h0
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (greenM_nonneg hL hM (Ioo_subset_Icc_self ht) (Ioc_subset_Icc_self hs))
      (hf_nn s (Ioc_subset_Icc_self hs))
  have hae_f : ∀ᵐ s ∂volume.restrict (Ioc 0 L), f s = 0 := by
    have hne : ∀ᵐ s ∂volume.restrict (Ioc 0 L), s ≠ L := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne L] with s hs _ ; exact hs
    filter_upwards [hae, hne, ae_restrict_mem measurableSet_Ioc] with s hs hsL hsIoc
    exact (mul_eq_zero.mp hs).resolve_left
      (greenM_pos hM ht ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsL⟩).ne'
  have hf0 : ∫ s in (0 : ℝ)..L, f s = 0 := by
    rw [intervalIntegral.integral_of_le hL.le]; exact integral_eq_zero_of_ae hae_f
  linarith

end SecondOrderGreenInversion

end Papers.arxiv_2512_24915

end
