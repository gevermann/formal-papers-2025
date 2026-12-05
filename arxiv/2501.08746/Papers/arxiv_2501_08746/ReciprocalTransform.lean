module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.DirichletColeHopf
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue


/-!
# Reciprocal Transformation `(P_2) → (P_3)` (`arXiv:2501.08746`, Section 2.1)

This module formalizes the forward Bäcklund reciprocal transformation in Section 2.1 of
`arXiv:2501.08746` (`main.tex:286-360`) under standard Lean axioms, without smuggled PDE,
compatibility, or integral hypotheses:

* **Theorem 2.6 (`theorem_2_6_theo_2_3`, `theorem_2_6_theo_2_3_withInit`, `\label{theo_2-3}`)**:
  derives (8a) via Clairaut symmetry `partialSpace_partialTime_eq` (`reciprocal_pde_P3_1`,
  `reciprocal_pde_P3_1_of_compat`, `partialSpace_neg_inv`), proves `X₀(t) < X₁(t)`,
  `IsClassicalReciprocalRegOn Ψ`, (8b), (8c), (8e) (`reciprocal_boundary_X1_P3_2`,
  `reciprocal_boundary_X1_P3_2_withInit`, `reciprocal_boundary_Psi_X1_P3_3`,
  `reciprocal_boundary_X0_P3_5`, `reciprocal_boundary_X0_P3_5_withInit`), and (8d)
  (`reciprocal_log_R_deriv_identity`, `reciprocal_integral_P3_4`, `reciprocal_P2_to_P3_core`).
* **Clarification and disproof for (8d), (8b), and (8e) (`main.tex:300-303`)**: equivalence of
  (8d) at `σ = 2` (`isProblemP3PrintedSolution_iff_isProblemP3Solution_of_sigma_eq_two`), disproof
  for `σ ≠ 2` (`theorem_2_6_printed_P3_4_false_of_sigma_ne_two`), the concrete witness
  `Ψ(x, t) = ((1/2) x^2 + 1)⁻¹` (`isProblemP3Solution_quadInv_model`,
  `theorem_2_6_printed_P3_4_hypotheses_inhabited`), disproof of unshifted `(8e)` when `x(0, 0) ≠ 0`
  (`theorem_2_6_printed_init_false_of_x00_ne_zero`), and the shifted heat-kernel witness
  (`theorem_2_6_withInit_nonzero_witness`).
* **Remark 2.7 (`remark_2_7_signosX0_X1`, `remark_2_7_signosX0_X1_nonneg`,
  `remark_2_7_signosX0_X1_tendsto`, `remark_2_7_signosX0_X1_at_zero`, `\label{signosX0-X1}`,
  `main.tex:357-360`)**: nonnegativity of `X₀(t)` and `X₁(t)` from Lemma 2.1 and `0^+` limits
  (plus `X₀(0) = X₁(0) = 0` under right-continuity) from `(8b)` and `(8e)`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

/-! ### Private Analytical Helpers -/

private theorem partialSpace_neg (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialSpace (fun ξ τ ↦ -f ξ τ) x t = -partialSpace f x t := by
  rw [partialSpace_apply, partialSpace_apply]; exact deriv.neg

private theorem partialSpace2_neg (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialSpace2 (fun ξ τ ↦ -f ξ τ) x t = -partialSpace2 f x t := by
  rw [partialSpace2_apply, partialSpace2_apply,
    show deriv (fun ξ ↦ -f ξ t) = fun ξ ↦ -deriv (fun η ↦ f η t) ξ from
      funext fun _ ↦ deriv.neg]
  exact deriv.neg

private theorem continuousOn_Icc_of_Ioc_of_tendsto {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_oc : ContinuousOn f (Ioc 0 t)) (hf_0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ContinuousOn f (Icc 0 t) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [show Icc (0 : ℝ) t = insert 0 (Ioc 0 t) from Set.ext fun y ↦
        ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm fun h ↦ ⟨h, h2⟩, by
          rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, ht.le⟩
          · exact ⟨h1.le, h2⟩⟩,
      continuousWithinAt_insert_self]
    exact hf_0.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  · exact (hf_oc x ⟨hx_pos, hx.2⟩).mono_left <| nhdsWithin_le_iff.mpr <|
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hx_pos, fun _ hy ↦ ⟨hy.1, hy.2.2⟩⟩

private theorem intervalIntegrable_of_continuousOn_Ioc_of_bound {f : ℝ → ℝ} {t δ C : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hf_cont : ContinuousOn f (Ioc 0 t))
    (hf_bound : ∀ τ, 0 < τ → τ < δ → ‖f τ‖ ≤ C) : IntervalIntegrable f volume 0 t := by
  set m : ℝ := min (δ / 2) t
  have hm_pos : 0 < m := lt_min (half_pos hδ) ht
  have hm_le : m ≤ t := min_le_right _ _
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ι 0 m)) := by
    rw [uIoc_of_le hm_pos.le]
    exact (hf_cont.mono (Ioc_subset_Ioc_right hm_le)).aestronglyMeasurable measurableSet_Ioc
  have hl : IntervalIntegrable f volume 0 m :=
    (intervalIntegrable_const (μ := volume) (c := C)).mono_fun' hmeas
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun τ hτ ↦ by
        rw [uIoc_of_le hm_pos.le] at hτ
        exact le_trans (hf_bound τ hτ.1 (lt_of_le_of_lt hτ.2
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))))
          (by simp)))
  exact hl.trans ((hf_cont.mono (show Icc m t ⊆ Ioc 0 t from
    fun _ hx ↦ ⟨lt_of_lt_of_le hm_pos hx.1, hx.2⟩)).intervalIntegrable_of_Icc hm_le)

private theorem continuousAt_of_eq_integral_Ioi {X f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hint : ∀ T, 0 < T → IntervalIntegrable f volume 0 T ∧
      ∀ τ, 0 < τ → X τ = ∫ ξ in (0 : ℝ)..τ, f ξ) :
    ContinuousAt X t := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' (hint (t + 1) (by linarith)).1
    (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at hcont
  exact (hcont.continuousAt (Icc_mem_nhds ht (lt_add_one t))).congr
    (Filter.Eventually.mono (IsOpen.mem_nhds isOpen_Ioo ⟨ht, lt_add_one t⟩) fun τ hτ ↦
      ((hint (t + 1) (by linarith)).2 τ hτ.1).symm)

private theorem continuousWithinAt_zero_of_eq_integral {X f : ℝ → ℝ} (hX0 : X 0 = 0)
    (hint : IntervalIntegrable f volume 0 1)
    (heq_pos : ∀ τ, 0 < τ → X τ = ∫ ξ in (0 : ℝ)..τ, f ξ) :
    ContinuousWithinAt X (Ici 0) 0 := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  rw [uIcc_of_le zero_le_one] at hcont
  have hle : 𝓝[Ici (0 : ℝ)] 0 ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
    nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
      ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  refine ((hcont 0 ⟨le_rfl, zero_le_one⟩).congr (fun τ hτ ↦ ?_) ?_).mono_left hle
  · rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · rw [hX0]; symm; exact intervalIntegral.integral_same
    · exact heq_pos τ hpos
  · rw [hX0]; symm; exact intervalIntegral.integral_same

private theorem tendsto_zero_of_eq_integral_pos {X f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume 0 1)
    (heq_pos : ∀ τ, 0 < τ → X τ = ∫ ξ in (0 : ℝ)..τ, f ξ) :
    Tendsto X (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ := fun τ ↦ ∫ ξ in (0 : ℝ)..τ, f ξ
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hcont := continuousWithinAt_zero_of_eq_integral hF0 hint fun _ _ ↦ rfl
  rw [ContinuousWithinAt, hF0] at hcont
  refine (hcont.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (heq_pos τ hτ).symm

/-! ### Theorem 2.6: Bäcklund Reciprocal Transformation `(P_2) → (P_3)` (`main.tex:294-355`) -/

/-- First spatial derivative of `ξ ↦ -(Ψ ξ t)⁻¹` equals `Ψ_x(x, t) / Ψ(x, t)^2`. -/
theorem partialSpace_neg_inv (Ψ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hdiff : DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) x) (hne : Ψ x t ≠ 0) :
    partialSpace (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t = partialSpace Ψ x t / (Ψ x t) ^ 2 := by
  rw [partialSpace_apply, partialSpace_apply]
  exact (((hdiff.hasDerivAt.inv hne).neg).deriv).trans (by ring)

/-- Algebraic compatibility helper for (8a) (`\label{P3-1}`, `main.tex:320-324`): from
`Ψ_t = (Ψ_x / Ψ^2 + σ x)_x`, we obtain `Ψ_t = (-Ψ⁻¹)_{xx} + σ`. -/
theorem reciprocal_pde_P3_1_of_compat (σ : ℝ) (Ψ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hΨ_nhds : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ (fun ξ' ↦ Ψ ξ' t) ξ ∧ Ψ ξ t ≠ 0)
    (hquot_diff : DifferentiableAt ℝ (fun ξ ↦ partialSpace Ψ ξ t / (Ψ ξ t) ^ 2) x)
    (hcompat : partialTime Ψ x t =
      partialSpace (fun ξ τ ↦ partialSpace Ψ ξ τ / (Ψ ξ τ) ^ 2 + σ * ξ) x t) :
    partialTime Ψ x t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t + σ := by
  rw [hcompat, partialSpace_apply, partialSpace2_apply]
  have hev : deriv (fun ξ ↦ -(Ψ ξ t)⁻¹) =ᶠ[𝓝 x] fun ξ ↦ partialSpace Ψ ξ t / (Ψ ξ t) ^ 2 :=
    hΨ_nhds.mono fun ξ ⟨hd, hne⟩ ↦ by
      have h := partialSpace_neg_inv Ψ ξ t hd hne
      rwa [partialSpace_apply] at h
  have h1 : HasDerivAt (fun ξ ↦ partialSpace Ψ ξ t / (Ψ ξ t) ^ 2)
      (deriv (deriv (fun ξ ↦ -(Ψ ξ t)⁻¹)) x) x := by
    rw [hev.deriv_eq]; exact hquot_diff.hasDerivAt
  exact (h1.add (by simpa using (hasDerivAt_id x).const_mul σ)).deriv

/-- Component (8a) of Theorem 2.6 (`\label{P3-1}`, `main.tex:320-324`) derived directly from
Clairaut symmetry `partialSpace_partialTime_eq` for `x` and `IsReciprocalBacklundOn`. -/
theorem reciprocal_pde_P3_1 (σ : ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ)
    (z t : ℝ) (ht : 0 < t) (hz0 : 0 < z) (hzs : z < s t)
    (hs_cont : ContinuousAt s t) (hback : IsReciprocalBacklundOn σ x s Ψ)
    (hx_c2 : ContDiffAt ℝ 2 (Function.uncurry x) (z, t))
    (hΨ_diff_at : DifferentiableAt ℝ (Function.uncurry Ψ) (x z t, t))
    (hΨ_nhds : ∀ᶠ u in 𝓝 (x z t), DifferentiableAt ℝ (fun η ↦ Ψ η t) u ∧ Ψ u t ≠ 0)
    (hΨ_inv_diff : DifferentiableAt ℝ (fun η ↦ partialSpace (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) η t)
      (x z t)) :
    partialTime Ψ (x z t) t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) (x z t) t + σ := by
  rcases isReciprocalBacklundOn_iff.mp hback with ⟨hΨ_ne_all, hxz_all, hxt_all⟩
  set x₀ : ℝ := x z t
  have hΨ₀_ne : Ψ x₀ t ≠ 0 := hΨ_ne_all z t ht hz0.le hzs.le
  have hΨ₀_dx : DifferentiableAt ℝ (fun η ↦ Ψ η t) x₀ := hΨ_nhds.self_of_nhds.1
  have hx_diff_pt : DifferentiableAt ℝ (Function.uncurry x) (z, t) :=
    hx_c2.differentiableAt (by simp)
  have hd_xz : HasDerivAt (fun ξ ↦ x ξ t) (1 / Ψ x₀ t) z := by
    rw [← hxz_all z t ht hz0.le hzs.le, partialSpace_apply]
    exact (hx_diff_pt.comp z (differentiableAt_id.prodMk (differentiableAt_const t))).hasDerivAt
  have hd_xt : DifferentiableAt ℝ (fun τ ↦ x z τ) t :=
    hx_diff_pt.comp t ((differentiableAt_const z).prodMk differentiableAt_id)
  let g : ℝ → ℝ := fun u ↦ -(Ψ u t)⁻¹ * (partialSpace (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) u t + σ * u)
  have hg_deriv : HasDerivAt g
      ((partialSpace Ψ x₀ t / (Ψ x₀ t) ^ 2) *
          (partialSpace (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x₀ t + σ * x₀) +
        -(Ψ x₀ t)⁻¹ * (partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x₀ t + σ)) x₀ := by
    have hA : HasDerivAt (fun u ↦ -(Ψ u t)⁻¹) (partialSpace Ψ x₀ t / (Ψ x₀ t) ^ 2) x₀ := by
      refine ((hΨ₀_dx.hasDerivAt.inv hΨ₀_ne).neg).congr_deriv ?_; rw [partialSpace_apply]; ring
    have hB : HasDerivAt (fun u ↦ partialSpace (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) u t + σ * u)
        (partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x₀ t + σ) x₀ := by
      have h1 : HasDerivAt (fun u ↦ partialSpace (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) u t)
          (partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x₀ t) x₀ := by
        have hfn : deriv (fun ξ ↦ -(Ψ ξ t)⁻¹) =
            fun ξ ↦ partialSpace (fun ξ' τ ↦ -(Ψ ξ' τ)⁻¹) ξ t :=
          funext fun ξ ↦ (partialSpace_apply (fun ξ' τ ↦ -(Ψ ξ' τ)⁻¹) ξ t).symm
        rw [partialSpace2_apply, hfn]
        exact hΨ_inv_diff.hasDerivAt
      exact (h1.add ((hasDerivAt_id x₀).const_mul σ)).congr_deriv (by simp)
    exact hA.mul hB
  have h_ev_z : (fun ξ ↦ partialTime x ξ t) =ᶠ[𝓝 z] fun ξ ↦ g (x ξ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, hzs⟩, hd_xz.continuousAt.eventually hΨ_nhds] with
      ξ hξ ⟨hΨξ_dx, hΨξ_ne⟩
    rw [hxt_all ξ t ht hξ.1.le hξ.2.le]
    dsimp only [g]; rw [partialSpace_neg_inv Ψ (x ξ t) t hΨξ_dx hΨξ_ne]; field_simp [hΨξ_ne]; ring
  have h_xtz : partialSpace (partialTime x) z t =
      ((partialSpace Ψ x₀ t / (Ψ x₀ t) ^ 2) * (partialSpace Ψ x₀ t / (Ψ x₀ t) ^ 2 + σ * x₀) +
        -(Ψ x₀ t)⁻¹ * (partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x₀ t + σ)) * (1 / Ψ x₀ t) := by
    rw [partialSpace_apply, ((hg_deriv.comp z hd_xz).congr_of_eventuallyEq h_ev_z).deriv,
      partialSpace_neg_inv Ψ x₀ t hΨ₀_dx hΨ₀_ne]
  have h_ev_t : (fun τ ↦ partialSpace x z τ) =ᶠ[𝓝 t] fun τ ↦ (Ψ (x z τ) τ)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht, hs_cont.eventually (lt_mem_nhds hzs)] with τ hτ hτ_lt
    rw [hxz_all z τ hτ hz0.le hτ_lt.le, one_div]
  have hd_curve : HasDerivAt (fun τ ↦ Ψ (x z τ) τ)
      (partialSpace Ψ x₀ t * partialTime x z t + partialTime Ψ x₀ t) t := by
    simpa [partialTime_apply] using hasDerivAt_comp_curve hΨ_diff_at hd_xt
  have h_xzt : partialTime (partialSpace x) z t =
      -(partialSpace Ψ x₀ t * (-partialSpace Ψ x₀ t / (Ψ x₀ t) ^ 3 - σ * x₀ / Ψ x₀ t) +
        partialTime Ψ x₀ t) / (Ψ x₀ t) ^ 2 := by
    rw [partialTime_apply, ((hd_curve.inv hΨ₀_ne).congr_of_eventuallyEq h_ev_t).deriv,
      hxt_all z t ht hz0.le hzs.le]
  have h_comm := partialSpace_partialTime_eq hx_c2
  rw [h_xtz, h_xzt] at h_comm
  field_simp [hΨ₀_ne] at h_comm
  simp only [one_div] at h_comm
  exact mul_left_cancel₀ (pow_ne_zero 3 hΨ₀_ne) (by linear_combination h_comm)

/-- Component (8e) with arbitrary initial value `x(0, 0)` (`\label{P3-5}`, `main.tex:330-331`). -/
theorem reciprocal_boundary_X0_P3_5_withInit (σ : ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hback : IsReciprocalBacklundOn σ x s Ψ) (hs_nonneg : ∀ τ, 0 < τ → 0 ≤ s τ)
    (hX0_cont : ContinuousOn (reciprocalBoundaryX0 x) (Icc 0 t))
    (hX0_diff : ∀ τ ∈ Ioo (0 : ℝ) t, DifferentiableAt ℝ (reciprocalBoundaryX0 x) τ)
    (hX0_int : IntervalIntegrable (fun τ ↦ -partialSpace Ψ (reciprocalBoundaryX0 x τ) τ /
      (Ψ (reciprocalBoundaryX0 x τ) τ) ^ 3 - σ * reciprocalBoundaryX0 x τ /
      Ψ (reciprocalBoundaryX0 x τ) τ) volume (0 : ℝ) t) :
    reciprocalBoundaryX0 x t = x 0 0 + ∫ τ in (0 : ℝ)..t,
      (-partialSpace Ψ (reciprocalBoundaryX0 x τ) τ / (Ψ (reciprocalBoundaryX0 x τ) τ) ^ 3 -
        σ * reciprocalBoundaryX0 x τ / Ψ (reciprocalBoundaryX0 x τ) τ) := by
  rcases isReciprocalBacklundOn_iff.mp hback with ⟨_, _, hxt⟩
  have hd : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt (reciprocalBoundaryX0 x)
      (-partialSpace Ψ (reciprocalBoundaryX0 x τ) τ / (Ψ (reciprocalBoundaryX0 x τ) τ) ^ 3 -
        σ * reciprocalBoundaryX0 x τ / Ψ (reciprocalBoundaryX0 x τ) τ) τ := fun τ hτ ↦ by
    have h1 := (hX0_diff τ hτ).hasDerivAt
    rw [reciprocalBoundaryX0_def] at h1 ⊢
    rwa [← partialTime_apply, hxt 0 τ hτ.1 le_rfl (hs_nonneg τ hτ.1)] at h1
  linarith [integral_eq_sub_of_hasDerivAt_Ioo ht hX0_cont hd hX0_int,
    reciprocalBoundaryX0_apply x 0]

/-- Component (8e) of Theorem 2.6 (`\label{P3-5}`, `main.tex:330-331`) when `x(0, 0) = 0`. -/
theorem reciprocal_boundary_X0_P3_5 (σ : ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (t : ℝ)
    (ht : 0 < t) (hback : IsReciprocalBacklundOn σ x s Ψ) (hs_nonneg : ∀ τ, 0 < τ → 0 ≤ s τ)
    (hX0_zero : reciprocalBoundaryX0 x 0 = 0)
    (hX0_cont : ContinuousOn (reciprocalBoundaryX0 x) (Icc 0 t))
    (hX0_diff : ∀ τ ∈ Ioo (0 : ℝ) t, DifferentiableAt ℝ (reciprocalBoundaryX0 x) τ)
    (hX0_int : IntervalIntegrable (fun τ ↦ -partialSpace Ψ (reciprocalBoundaryX0 x τ) τ /
      (Ψ (reciprocalBoundaryX0 x τ) τ) ^ 3 - σ * reciprocalBoundaryX0 x τ /
      Ψ (reciprocalBoundaryX0 x τ) τ) volume (0 : ℝ) t) :
    reciprocalBoundaryX0 x t = ∫ τ in (0 : ℝ)..t,
      (-partialSpace Ψ (reciprocalBoundaryX0 x τ) τ / (Ψ (reciprocalBoundaryX0 x τ) τ) ^ 3 -
        σ * reciprocalBoundaryX0 x τ / Ψ (reciprocalBoundaryX0 x τ) τ) := by
  have hx00 : x 0 0 = 0 := by simpa [reciprocalBoundaryX0_apply] using hX0_zero
  simpa [hx00] using reciprocal_boundary_X0_P3_5_withInit σ x s Ψ t ht hback hs_nonneg
    hX0_cont hX0_diff hX0_int

/-- Component (8b) with arbitrary initial value `x(0, 0)` (`\label{P3-2}`, `main.tex:332-339`). -/
theorem reciprocal_boundary_X1_P3_2_withInit (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ)
    (s : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hσ : σ ≠ 0)
    (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hs_pos : ∀ τ, 0 < τ → 0 < s τ) (hs_diff : ∀ τ, 0 < τ → DifferentiableAt ℝ s τ)
    (h3b : ∀ τ, 0 < τ → x (s τ) τ = (2 / σ) * (L τ / w_m τ) * deriv s τ) (hs0 : s 0 = 0)
    (hback : IsReciprocalBacklundOn σ x s Ψ)
    (hX1_cont : ContinuousOn (reciprocalBoundaryX1 x s) (Icc 0 t))
    (hx_diff_s : ∀ τ ∈ Ioo (0 : ℝ) t, DifferentiableAt ℝ (Function.uncurry x) (s τ, τ))
    (hX1_int : IntervalIntegrable (fun τ ↦
      (σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
          (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
          (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3) volume (0 : ℝ) t) :
    reciprocalBoundaryX1 x s t = x 0 0 + ∫ τ in (0 : ℝ)..t,
      ((σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
          (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
          (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3) := by
  rcases isReciprocalBacklundOn_iff.mp hback with ⟨_, hxz, hxt⟩
  have hd : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt (reciprocalBoundaryX1 x s)
      ((σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
          (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
          (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3) τ := fun τ hτ ↦ by
    have hL_ne := hadm.L_ne_zero hτ.1; have hwm_ne := hadm.wm_ne_zero hτ.1
    have hds : deriv s τ = (σ * w_m τ / (2 * L τ)) * x (s τ) τ := by
      have h2 := h3b τ hτ.1; field_simp [hσ, hL_ne, hwm_ne] at h2 ⊢; linarith
    have hcurve : HasDerivAt (fun τ' ↦ x (s τ') τ')
        ((σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
            (w_m τ / (2 * L τ) - 1) -
          partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
            (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3) τ := by
      refine (hasDerivAt_comp_curve (hx_diff_s τ hτ) (hs_diff τ hτ.1)).congr_deriv ?_
      rw [hxz (s τ) τ hτ.1 (hs_pos τ hτ.1).le le_rfl,
        hxt (s τ) τ hτ.1 (hs_pos τ hτ.1).le le_rfl, hds, reciprocalBoundaryX1_apply]
      ring
    rw [reciprocalBoundaryX1_def] at hcurve ⊢
    exact hcurve
  have h0 : reciprocalBoundaryX1 x s 0 = x 0 0 := by rw [reciprocalBoundaryX1_apply, hs0]
  linarith [integral_eq_sub_of_hasDerivAt_Ioo ht hX1_cont hd hX1_int, h0]

/-- Component (8b) of Theorem 2.6 (`\label{P3-2}`, `main.tex:332-339`) when `x(0, 0) = 0`. -/
theorem reciprocal_boundary_X1_P3_2 (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hσ : σ ≠ 0)
    (hadm : IsAdmissibleStefanCoeffs L v w_m) (hp2 : IsProblemP2Solution σ L v w_m x s)
    (hback : IsReciprocalBacklundOn σ x s Ψ) (hX1_zero : reciprocalBoundaryX1 x s 0 = 0)
    (hX1_cont : ContinuousOn (reciprocalBoundaryX1 x s) (Icc 0 t))
    (hx_diff_s : ∀ τ ∈ Ioo (0 : ℝ) t, DifferentiableAt ℝ (Function.uncurry x) (s τ, τ))
    (hX1_int : IntervalIntegrable (fun τ ↦
      (σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
          (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
          (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3) volume (0 : ℝ) t) :
    reciprocalBoundaryX1 x s t = ∫ τ in (0 : ℝ)..t,
      ((σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
          (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
          (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3) := by
  rcases isProblemP2Solution_iff.mp hp2 with ⟨hs_pos, hs_diff, _, _, h3b, _, _, hs0⟩
  have hx00 : x 0 0 = 0 := by simpa [reciprocalBoundaryX1_apply, hs0] using hX1_zero
  simpa [hx00] using reciprocal_boundary_X1_P3_2_withInit σ L v w_m x s Ψ t ht hσ hadm
    hs_pos hs_diff h3b hs0 hback hX1_cont hx_diff_s hX1_int

/-- Component (8c) of Theorem 2.6 (`\label{P3-3}`, `main.tex:340`). -/
theorem reciprocal_boundary_Psi_X1_P3_3 (σ : ℝ) (L w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (h3c : partialSpace x (s t) t =
      -(2 / σ) * (deriv w_m t / w_m t) + (σ / 2) * (x (s t) t) ^ 2 * (1 - w_m t / L t))
    (hback : IsReciprocalBacklundOn σ x s Ψ) (hs_nonneg : ∀ τ, 0 < τ → 0 ≤ s τ) :
    Ψ (reciprocalBoundaryX1 x s t) t =
      (-(2 / σ) * (deriv w_m t / w_m t) +
        (σ * (reciprocalBoundaryX1 x s t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹ := by
  rcases isReciprocalBacklundOn_iff.mp hback with ⟨_, hxz, _⟩
  rw [reciprocalBoundaryX1_apply]
  have h3 : (Ψ (x (s t) t) t)⁻¹ = -(2 / σ) * (deriv w_m t / w_m t) +
      (σ * (x (s t) t) ^ 2 / 2) * (1 - w_m t / L t) := by
    calc (Ψ (x (s t) t) t)⁻¹ = 1 / Ψ (x (s t) t) t := (one_div _).symm
      _ = partialSpace x (s t) t := (hxz (s t) t ht (hs_nonneg t ht) le_rfl).symm
      _ = -(2 / σ) * (deriv w_m t / w_m t) +
            (σ * (x (s t) t) ^ 2 / 2) * (1 - w_m t / L t) := by rw [h3c]; ring
  simpa using congrArg Inv.inv h3

/-- Pointwise logarithmic derivative identity (`main.tex:345-349`) in the proof of (8d). -/
theorem reciprocal_log_R_deriv_identity (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (τ : ℝ) (hτ : 0 < τ) (hσ : σ ≠ 0)
    (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hp2_2 : x (s τ) τ = (2 / σ) * (L τ / w_m τ) * deriv s τ)
    (hp2_3 : partialSpace x (s τ) τ =
      -(2 / σ) * (deriv w_m τ / w_m τ) + (σ / 2) * (x (s τ) τ) ^ 2 * (1 - w_m τ / L τ))
    (hback : IsReciprocalBacklundOn σ x s Ψ) (hs_nonneg : 0 ≤ s τ)
    (hint_xt : (∫ ξ in (0 : ℝ)..(s τ), partialTime x ξ τ) =
      (partialSpace x (s τ) τ - (σ / 2) * (x (s τ) τ) ^ 2) -
        (partialSpace x 0 τ - (σ / 2) * (x 0 τ) ^ 2)) :
    (σ / 2) * (x (s τ) τ * deriv s τ + ∫ ξ in (0 : ℝ)..(s τ), partialTime x ξ τ) =
      -deriv w_m τ / w_m τ +
        ((σ ^ 2 / 4) * (reciprocalBoundaryX0 x τ) ^ 2 -
          (σ / 2) * (1 / Ψ (reciprocalBoundaryX0 x τ) τ)) := by
  rcases isReciprocalBacklundOn_iff.mp hback with ⟨_, hxz, _⟩
  have hL_ne := hadm.L_ne_zero hτ; have hwm_ne := hadm.wm_ne_zero hτ
  have hds : x (s τ) τ * deriv s τ = (σ / 2) * (x (s τ) τ) ^ 2 * (w_m τ / L τ) := by
    have hds_eq : deriv s τ = (σ / 2) * x (s τ) τ * (w_m τ / L τ) := by
      field_simp [hσ, hL_ne, hwm_ne] at hp2_2 ⊢; linarith
    rw [hds_eq]; ring
  rw [hint_xt, hds, hp2_3, hxz 0 τ hτ le_rfl hs_nonneg, reciprocalBoundaryX0_apply]
  field_simp [hσ, hL_ne, hwm_ne]; ring

/-- Component (8d) of Theorem 2.6 (`\label{P3-4}`, `main.tex:342-354`). -/
theorem reciprocal_integral_P3_4 (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hσ : σ ≠ 0)
    (hadm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hp2 : IsProblemP2Solution σ L v w_m x s)
    (hlogR : (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), x ξ t) = Real.log (w_m 0 / w_m t) +
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (reciprocalBoundaryX0 x τ) ^ 2 -
        (σ / 2) * (1 / Ψ (reciprocalBoundaryX0 x τ) τ))) :
    (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (reciprocalBoundaryX0 x τ) ^ 2 -
      (σ / 2) * (1 / Ψ (reciprocalBoundaryX0 x τ) τ))) = Real.log (v t / w_m 0) := by
  rcases isProblemP2Solution_iff.mp hp2 with ⟨_, _, _, _, _, _, hp2_4, _⟩
  have h3d : (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), x ξ t) = Real.log (v t / w_m t) := by
    rw [(hp2_4 t ht).2]; field_simp [hσ]
  rw [h3d] at hlogR
  linarith [Real.log_div (hadm.v_pos ht).ne' (hadm.wm_pos ht).ne',
    Real.log_div hwm0.ne' (hadm.wm_pos ht).ne', Real.log_div (hadm.v_pos ht).ne' hwm0.ne']

/-- Shared core of Theorem 2.6: derives domain positivity, regularity, (8a)–(8c), (8e), and
the `log R` integration identity + `IntervalIntegrable` for `(8d)` without smuggled hypotheses. -/
theorem reciprocal_P2_to_P3_core (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (hσ : σ ≠ 0) (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hwm0 : 0 < w_m 0) (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0)
    (hs_pos : ∀ t, 0 < t → 0 < s t) (hs_diff : ∀ t, 0 < t → DifferentiableAt ℝ s t)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0) (hs0 : s 0 = 0)
    (hx_reg : IsClassicalHeatRegOn x (movingDomain s))
    (h3a : ∀ z t, 0 < t → 0 < z → z < s t →
      partialTime x z t = partialSpace2 x z t - σ * x z t * partialSpace x z t)
    (h3b : ∀ t, 0 < t → x (s t) t = (2 / σ) * (L t / w_m t) * deriv s t)
    (h3c : ∀ t, 0 < t → partialSpace x (s t) t =
      -(2 / σ) * (deriv w_m t / w_m t) + (σ / 2) * (x (s t) t) ^ 2 * (1 - w_m t / L t))
    (hback : IsReciprocalBacklundOn σ x s Ψ)
    (hΨ_pos : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < Ψ (x z t) t)
    (hx_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry x) p)
    (hx_cont_slice : ContinuousOn (Function.uncurry x) (closedMovingSlice s))
    (hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s))
    (hx_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry x) U ∧ ContinuousOn (Function.uncurry (partialTime x)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2)
    (hx_diff_s : ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry x) (s t, t))
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ x 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ x (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖x ξ τ‖ ≤ C) ∧
      (∀ τ, 0 < τ → τ < δ → ‖partialSpace x 0 τ‖ ≤ C ∧ ‖partialTime x 0 τ‖ ≤ C ∧
        ‖partialSpace x (s τ) τ‖ ≤ C ∧ ‖partialTime x (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C))
    (hΨ_diff_at : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (Function.uncurry Ψ) p)
    (hΨx_cont : ContinuousOn (Function.uncurry (partialSpace Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨt_cont : ContinuousOn (Function.uncurry (partialTime Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨxx_diff : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (fun ξ ↦ partialSpace Ψ ξ p.2) p.1)
    (hΨ_diff_bdry : ∀ t, 0 < t →
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX0 x t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX1 x s t)) :
    (∀ t, 0 < t → reciprocalBoundaryX0 x t < reciprocalBoundaryX1 x s t) ∧
    (∀ x' t, 0 < t → reciprocalBoundaryX0 x t ≤ x' → x' ≤ reciprocalBoundaryX1 x s t →
      Ψ x' t ≠ 0) ∧
    IsClassicalReciprocalRegOn Ψ
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)) ∧
    (∀ t, 0 < t →
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX0 x t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX1 x s t)) ∧
    (∀ x' t, 0 < t → reciprocalBoundaryX0 x t < x' → x' < reciprocalBoundaryX1 x s t →
      partialTime Ψ x' t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x' t + σ) ∧
    (∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦
          (σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
            (w_m τ / (2 * L τ) - 1) - partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
          (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3) volume 0 t ∧
      reciprocalBoundaryX1 x s t = x 0 0 + ∫ τ in (0 : ℝ)..t,
        ((σ * reciprocalBoundaryX1 x s τ / Ψ (reciprocalBoundaryX1 x s τ) τ) *
          (w_m τ / (2 * L τ) - 1) - partialSpace Ψ (reciprocalBoundaryX1 x s τ) τ /
          (Ψ (reciprocalBoundaryX1 x s τ) τ) ^ 3)) ∧
    (∀ t, 0 < t → Ψ (reciprocalBoundaryX1 x s t) t =
      (-(2 / σ) * (deriv w_m t / w_m t) +
        (σ * (reciprocalBoundaryX1 x s t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹) ∧
    (∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ (σ ^ 2 / 4) * (reciprocalBoundaryX0 x τ) ^ 2 -
        (σ / 2) * (1 / Ψ (reciprocalBoundaryX0 x τ) τ)) volume 0 t ∧
      (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), x ξ t) = Real.log (w_m 0 / w_m t) +
        ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (reciprocalBoundaryX0 x τ) ^ 2 -
          (σ / 2) * (1 / Ψ (reciprocalBoundaryX0 x τ) τ))) ∧
    (∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ -partialSpace Ψ (reciprocalBoundaryX0 x τ) τ /
        (Ψ (reciprocalBoundaryX0 x τ) τ) ^ 3 - σ * reciprocalBoundaryX0 x τ /
        Ψ (reciprocalBoundaryX0 x τ) τ) volume 0 t ∧
      reciprocalBoundaryX0 x t = x 0 0 + ∫ τ in (0 : ℝ)..t,
        (-partialSpace Ψ (reciprocalBoundaryX0 x τ) τ / (Ψ (reciprocalBoundaryX0 x τ) τ) ^ 3 -
          σ * reciprocalBoundaryX0 x τ / Ψ (reciprocalBoundaryX0 x τ) τ)) := by
  rcases isClassicalHeatRegOn_iff.mp hx_reg with ⟨_, _, _, _, hx_diff_D⟩
  rcases isReciprocalBacklundOn_iff.mp hback with ⟨_, hxz_all, hxt_all⟩
  let X₀ := reciprocalBoundaryX0 x; let X₁ := reciprocalBoundaryX1 x s
  have hx_Icc : ∀ t, 0 < t → ContinuousOn (fun ξ ↦ x ξ t) (Icc 0 (s t)) := fun t ht ↦
    hx_cont_slice.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦
      mem_closedMovingSlice_iff.mpr ⟨ht, hξ.1, hξ.2⟩
  have hX_lt : ∀ t, 0 < t → X₀ t < X₁ t := fun t ht ↦ by
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (fun ξ ↦ x ξ t) (hs_pos t ht) (hx_Icc t ht)
      fun ξ hξ ↦ ((hx_diff_D (ξ, t) (mem_movingDomain_iff.mpr
        ⟨ht, hξ.1, hξ.2⟩)).1).differentiableWithinAt
    have hderiv_pos : 0 < deriv (fun ξ ↦ x ξ t) c := by
      rw [← partialSpace_apply, hxz_all c t ht hc.1.le hc.2.le]
      exact div_pos one_pos (hΨ_pos c t ht hc.1.le hc.2.le)
    rw [hc_eq, sub_zero, lt_div_iff₀ (hs_pos t ht), zero_mul] at hderiv_pos
    dsimp only [X₀, X₁]; rw [reciprocalBoundaryX0_apply, reciprocalBoundaryX1_apply]
    exact sub_pos.mp hderiv_pos
  have h_iv_Icc : ∀ x' t, 0 < t → X₀ t ≤ x' → x' ≤ X₁ t → ∃ z ∈ Icc 0 (s t), x z t = x' :=
    fun x' t ht hx0 hx1 ↦ by
      dsimp only [X₀, X₁] at hx0 hx1
      rw [reciprocalBoundaryX0_apply] at hx0; rw [reciprocalBoundaryX1_apply] at hx1
      exact intermediate_value_Icc (hs_pos t ht).le (hx_Icc t ht) ⟨hx0, hx1⟩
  have hΨ_ne_slice : ∀ x' t, 0 < t → X₀ t ≤ x' → x' ≤ X₁ t → Ψ x' t ≠ 0 :=
    fun x' t ht hx0 hx1 ↦ by
      obtain ⟨z, hz, rfl⟩ := h_iv_Icc x' t ht hx0 hx1; exact (hΨ_pos z t ht hz.1 hz.2).ne'
  have hΨ_nhds : ∀ {p : ℝ × ℝ}, p ∈ reciprocalDomain X₀ X₁ →
      ∀ᶠ u in 𝓝 p.1, DifferentiableAt ℝ (fun η ↦ Ψ η p.2) u ∧ Ψ u p.2 ≠ 0 := fun {p} hp ↦ by
    have hpM := mem_reciprocalDomain_iff.mp hp
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hpM.2.1, hpM.2.2⟩] with u hu
    refine ⟨?_, hΨ_ne_slice u p.2 hpM.1 hu.1.le hu.2.le⟩
    exact DifferentiableAt.comp (f := fun η ↦ (η, p.2)) u
      (hΨ_diff_at (u, p.2) (mem_reciprocalDomain_iff.mpr ⟨hpM.1, hu.1, hu.2⟩))
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hΨ_inv_diff : ∀ {p : ℝ × ℝ}, p ∈ reciprocalDomain X₀ X₁ →
      DifferentiableAt ℝ (fun η ↦ partialSpace (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) η p.2) p.1 := fun {p} hp ↦ by
    have hnh := hΨ_nhds hp
    exact ((hΨxx_diff p hp).div ((hnh.self_of_nhds.1).pow 2)
      (pow_ne_zero 2 hnh.self_of_nhds.2)).congr_of_eventuallyEq
      (hnh.mono fun η ⟨hd, hne⟩ ↦ partialSpace_neg_inv Ψ η p.2 hd hne)
  have h8a : ∀ x' t, 0 < t → X₀ t < x' → x' < X₁ t →
      partialTime Ψ x' t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x' t + σ := by
    intro x' t ht hx0 hx1
    obtain ⟨z, hz, rfl⟩ := h_iv_Icc x' t ht hx0.le hx1.le
    have hz_oo : z ∈ Ioo 0 (s t) :=
      ⟨lt_of_le_of_ne hz.1 (by rintro rfl; exact hx0.ne (reciprocalBoundaryX0_apply x t)),
       lt_of_le_of_ne hz.2 (by rintro rfl; exact hx1.ne' (reciprocalBoundaryX1_apply x s t))⟩
    have hp : (x z t, t) ∈ reciprocalDomain X₀ X₁ := mem_reciprocalDomain_iff.mpr ⟨ht, hx0, hx1⟩
    exact reciprocal_pde_P3_1 σ x s Ψ z t ht hz_oo.1 hz_oo.2 (hs_diff t ht).continuousAt hback
      (hx_c2 (z, t) (mem_movingDomain_iff.mpr ⟨ht, hz_oo.1, hz_oo.2⟩))
      (hΨ_diff_at (x z t, t) hp) (hΨ_nhds hp) (hΨ_inv_diff hp)
  have hreg : IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁) := by
    refine isClassicalReciprocalRegOn_iff.mpr
      ⟨fun p hp ↦ (hΨ_diff_at p hp).continuousAt.continuousWithinAt, hΨx_cont, hΨt_cont,
        ?_, fun p hp ↦ ?_⟩
    · refine (hΨt_cont.neg.add_const σ).congr fun p hp ↦ ?_
      have hpM := mem_reciprocalDomain_iff.mp hp
      have h8 := h8a p.1 p.2 hpM.1 hpM.2.1 hpM.2.2
      rw [partialSpace2_neg] at h8
      change partialSpace2 (fun ξ τ ↦ (Ψ ξ τ)⁻¹) p.1 p.2 = -partialTime Ψ p.1 p.2 + σ
      linarith
    · have hpM := mem_reciprocalDomain_iff.mp hp
      refine ⟨hΨ_ne_slice p.1 p.2 hpM.1 hpM.2.1.le hpM.2.2.le,
        DifferentiableAt.comp (f := fun ξ ↦ (ξ, p.2)) p.1 (hΨ_diff_at p hp)
          (differentiableAt_id.prodMk (differentiableAt_const p.2)),
        DifferentiableAt.comp (f := fun τ ↦ (p.1, τ)) p.2 (hΨ_diff_at p hp)
          ((differentiableAt_const p.1).prodMk differentiableAt_id), ?_⟩
      exact (hΨ_inv_diff hp).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ by
        simp only [Pi.neg_apply, partialSpace_neg, neg_neg])
  rcases hx_bound0 with ⟨δ, C, hδ, hxb, hxdb⟩
  have hX0_diff_Ioi : ∀ τ, 0 < τ → DifferentiableAt ℝ X₀ τ := by
    rw [show X₀ = reciprocalBoundaryX0 x from rfl, reciprocalBoundaryX0_def]
    exact fun τ hτ ↦ (hx_open τ hτ).choose_spec.2.2.2.2 (0, τ)
      ((hx_open τ hτ).choose_spec.2.1 ⟨⟨le_rfl, (hs_pos τ hτ).le⟩, rfl⟩)
  have hX0_cont_Ioi : ContinuousOn X₀ (Ioi 0) := fun τ hτ ↦
    (hX0_diff_Ioi τ hτ).continuousAt.continuousWithinAt
  have hX1_cont_Ioi : ContinuousOn X₁ (Ioi 0) := by
    rw [show X₁ = reciprocalBoundaryX1 x s from rfl, reciprocalBoundaryX1_def]
    exact fun τ hτ ↦
      (hasDerivAt_comp_curve (hx_diff_s τ hτ)
        (hs_diff τ hτ)).differentiableAt.continuousAt.continuousWithinAt
  have hxt_cont_Ioi : ∀ (c : ℝ → ℝ), ContinuousOn c (Ioi 0) →
      (∀ τ, 0 < τ → c τ ∈ Icc 0 (s τ)) →
      ContinuousOn (fun τ ↦ partialTime x (c τ) τ) (Ioi 0) := fun c hc hcm τ hτ ↦ by
    obtain ⟨U, hU_open, hU_sub, _, hxt_U, _⟩ := hx_open τ hτ
    have hmem : (c τ, τ) ∈ U := hU_sub (show (c τ, τ) ∈ Icc 0 (s τ) ×ˢ {τ} from ⟨hcm τ hτ, rfl⟩)
    exact (ContinuousAt.comp (f := fun y ↦ (c y, y))
      (hxt_U.continuousAt (IsOpen.mem_nhds hU_open hmem))
      ((hc.continuousAt (Ioi_mem_nhds hτ)).prodMk continuousAt_id)).continuousWithinAt
  have hxt0_cont_Ioi := hxt_cont_Ioi (fun _ ↦ 0) continuousOn_const fun τ hτ ↦
    ⟨le_rfl, (hs_pos τ hτ).le⟩
  have hxts_cont_Ioi := hxt_cont_Ioi s (fun τ hτ ↦ (hs_diff τ hτ).continuousAt.continuousWithinAt)
    fun τ hτ ↦ ⟨(hs_pos τ hτ).le, le_rfl⟩
  have hxz0_cont_Ioi : ContinuousOn (fun τ ↦ partialSpace x 0 τ) (Ioi 0) :=
    hxz_cont_slice.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦
      mem_closedMovingSlice_iff.mpr ⟨hτ, le_rfl, (hs_pos τ hτ).le⟩
  have hxzs_cont_Ioi : ContinuousOn (fun τ ↦ partialSpace x (s τ) τ) (Ioi 0) :=
    hxz_cont_slice.comp
      ((show ContinuousOn s (Ioi 0) from fun τ hτ ↦
        (hs_diff τ hτ).continuousAt.continuousWithinAt).prodMk continuousOn_id)
      fun τ hτ ↦ mem_closedMovingSlice_iff.mpr ⟨hτ, (hs_pos τ hτ).le, le_rfl⟩
  have hds_cont_Ioi : ContinuousOn (deriv s) (Ioi 0) :=
    ((((continuousOn_const (c := σ)).mul hadm.continuousOn_wm).div
      ((continuousOn_const (c := (2 : ℝ))).mul hadm.continuousOn_L)
      fun τ hτ ↦ mul_ne_zero two_ne_zero (hadm.L_ne_zero hτ)).mul hX1_cont_Ioi).congr
      fun τ hτ ↦ by
        have h := h3b τ hτ; simp only [Pi.mul_apply, Pi.div_apply]
        dsimp only [X₁]; rw [reciprocalBoundaryX1_apply]
        field_simp [hσ, hadm.L_ne_zero hτ, hadm.wm_ne_zero hτ] at h ⊢; linarith
  have h8b : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
      X₁ t = x 0 0 + ∫ τ in (0 : ℝ)..t,
        ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
          partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) := fun t ht ↦ by
    let f₁ : ℝ → ℝ := fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
      partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3
    have hf1_eq : ∀ τ, 0 < τ → f₁ τ = partialSpace x (s τ) τ * deriv s τ + partialTime x (s τ) τ :=
      fun τ hτ ↦ by
        have hds : deriv s τ = (σ * w_m τ / (2 * L τ)) * x (s τ) τ := by
          have h := h3b τ hτ
          field_simp [hσ, hadm.L_ne_zero hτ, hadm.wm_ne_zero hτ] at h ⊢; linarith
        dsimp only [f₁, X₁]
        rw [reciprocalBoundaryX1_apply, hds, hxz_all (s τ) τ hτ (hs_pos τ hτ).le le_rfl,
          hxt_all (s τ) τ hτ (hs_pos τ hτ).le le_rfl]; ring
    have hf1_int := intervalIntegrable_of_continuousOn_Ioc_of_bound ht hδ
      ((((hxzs_cont_Ioi.mul hds_cont_Ioi).add hxts_cont_Ioi).mono Ioc_subset_Ioi_self).congr
        fun τ hτ ↦ hf1_eq τ hτ.1)
      (C := C * C + C) fun τ hτ0 hτδ ↦ by
        rw [hf1_eq τ hτ0, Real.norm_eq_abs]; have hb := hxdb τ hτ0 hτδ
        have hmul : |partialSpace x (s τ) τ * deriv s τ| ≤ C * C := by
          rw [abs_mul]; exact mul_le_mul hb.2.2.1 hb.2.2.2.2 (abs_nonneg _)
            (le_trans (abs_nonneg _) hb.2.2.1)
        exact le_trans (abs_add_le _ _) (add_le_add hmul hb.2.2.2.1)
    have hX1_c0 : Tendsto X₁ (𝓝[>] 0) (𝓝 (X₁ 0)) := by
      rw [show X₁ = reciprocalBoundaryX1 x s from rfl, reciprocalBoundaryX1_def]
      simpa [hs0] using hx_s_cont0.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact ⟨hf1_int, reciprocal_boundary_X1_P3_2_withInit σ L v w_m x s Ψ t ht hσ hadm
      hs_pos hs_diff h3b hs0 hback
      (continuousOn_Icc_of_Ioc_of_tendsto ht (hX1_cont_Ioi.mono Ioc_subset_Ioi_self) hX1_c0)
      (fun τ hτ ↦ hx_diff_s τ hτ.1) hf1_int⟩
  have h8e : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
        σ * X₀ τ / Ψ (X₀ τ) τ) volume 0 t ∧
      X₀ t = x 0 0 + ∫ τ in (0 : ℝ)..t,
        (-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 - σ * X₀ τ / Ψ (X₀ τ) τ) := fun t ht ↦ by
    let f₀ : ℝ → ℝ := fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 - σ * X₀ τ / Ψ (X₀ τ) τ
    have hf0_eq : ∀ τ, 0 < τ → f₀ τ = partialTime x 0 τ := fun τ hτ ↦ by
      dsimp only [f₀, X₀]; rw [reciprocalBoundaryX0_apply, hxt_all 0 τ hτ le_rfl (hs_pos τ hτ).le]
    have hf0_int := intervalIntegrable_of_continuousOn_Ioc_of_bound ht hδ
      ((hxt0_cont_Ioi.mono Ioc_subset_Ioi_self).congr fun τ hτ ↦ hf0_eq τ hτ.1)
      (C := C) fun τ hτ0 hτδ ↦ by rw [hf0_eq τ hτ0]; exact (hxdb τ hτ0 hτδ).2.1
    have hX0_c0 : Tendsto X₀ (𝓝[>] 0) (𝓝 (X₀ 0)) := by
      rw [show X₀ = reciprocalBoundaryX0 x from rfl, reciprocalBoundaryX0_def]
      exact hx_cont0.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact ⟨hf0_int, reciprocal_boundary_X0_P3_5_withInit σ x s Ψ t ht hback
      (fun τ hτ ↦ (hs_pos τ hτ).le)
      (continuousOn_Icc_of_Ioc_of_tendsto ht (hX0_cont_Ioi.mono Ioc_subset_Ioi_self) hX0_c0)
      (fun τ hτ ↦ hX0_diff_Ioi τ hτ.1) hf0_int⟩
  have h8d_core : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))
        volume 0 t ∧
      (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), x ξ t) = Real.log (w_m 0 / w_m t) +
        ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)) := fun t ht ↦ by
    let fd : ℝ → ℝ := fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)
    have hfd_eq : ∀ τ, 0 < τ → fd τ = (σ ^ 2 / 4) * (x 0 τ) ^ 2 - (σ / 2) * partialSpace x 0 τ :=
      fun τ hτ ↦ by dsimp only [fd, X₀]; rw [reciprocalBoundaryX0_apply,
        hxz_all 0 τ hτ le_rfl (hs_pos τ hτ).le]
    have hfd_cont : ContinuousOn fd (Ioc 0 t) := by
      have h_rhs : ContinuousOn (fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 -
          (σ / 2) * partialSpace x 0 τ) (Ioc 0 t) :=
        (((continuousOn_const (c := σ ^ 2 / 4)).mul (hX0_cont_Ioi.pow 2)).sub
          ((continuousOn_const (c := σ / 2)).mul hxz0_cont_Ioi)).mono Ioc_subset_Ioi_self
      exact h_rhs.congr fun τ hτ ↦ by
        rw [hfd_eq τ hτ.1]; dsimp only [X₀]; rw [reciprocalBoundaryX0_apply]
    have hfd_int := intervalIntegrable_of_continuousOn_Ioc_of_bound ht hδ hfd_cont
      (C := (σ ^ 2 / 4) * C ^ 2 + |σ / 2| * C) fun τ hτ0 hτδ ↦ by
        rw [hfd_eq τ hτ0, Real.norm_eq_abs]; have hb := hxdb τ hτ0 hτδ
        have hx0_le : |x 0 τ| ≤ C := by
          simpa [Real.norm_eq_abs] using hxb 0 τ hτ0 hτδ (mem_uIcc.mpr (Or.inl ⟨le_rfl,
            (hs_pos τ hτ0).le⟩))
        have h1 : |(σ ^ 2 / 4) * (x 0 τ) ^ 2| ≤ (σ ^ 2 / 4) * C ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_sq]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg _) hx0_le)
            (by positivity)
        have h2 : |(σ / 2) * partialSpace x 0 τ| ≤ |σ / 2| * C := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hb.1) (abs_nonneg _)
        exact le_trans (abs_sub _ _) (add_le_add h1 h2)
    let G : ℝ → ℝ := fun τ ↦ (σ / 2) * (∫ ξ in (0 : ℝ)..(s τ), x ξ τ) + Real.log (w_m τ)
    have hG0 : G 0 = Real.log (w_m 0) := by simp [G, hs0]
    have hG_Icc : ContinuousOn G (Icc 0 t) := by
      refine continuousOn_Icc_of_Ioc_of_tendsto ht (((continuousOn_const.mul
        (continuousOn_intervalIntegral_moving_total continuousOn_const
          (fun τ hτ ↦ (hs_diff τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ (hs_pos τ hτ).le)
          (hx_cont_slice.mono fun _ hq ↦ mem_closedMovingSlice_iff.mpr hq))).add
        (hadm.continuousOn_wm.log fun τ hτ ↦ hadm.wm_ne_zero hτ)).mono Ioc_subset_Ioi_self) ?_
      rw [hG0]; simpa using (tendsto_const_nhds.mul
        (tendsto_intervalIntegral_zero_of_endpoint_tendsto_zero
          (by simpa [hs0] using hs_cont0.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
          hδ hxb)).add
        ((Real.continuousAt_log hwm0.ne').tendsto.comp
          (hwm_cont0.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)))
    have hG_deriv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt G (fd τ) τ := fun τ hτ ↦ by
      obtain ⟨U, hU_open, hU_sub, hx_U, hxt_U, hxt_diff⟩ := hx_open τ hτ.1
      have h_leib : HasDerivAt (fun τ' ↦ ∫ ξ in (0 : ℝ)..(s τ'), x ξ τ')
          (x (s τ) τ * deriv s τ + ∫ ξ in (0 : ℝ)..(s τ), partialTime x ξ τ) τ := by
        refine (hasDerivAt_intervalIntegral_moving_right hU_open
          (fun q hq ↦ hU_sub ⟨uIcc_subset_Icc ⟨le_rfl, (hs_pos τ hτ.1).le⟩
            ⟨(hs_pos τ hτ.1).le, le_rfl⟩ hq.1, hq.2⟩)
          (hs_diff τ hτ.1).hasDerivAt hx_U hxt_U
          fun q hq ↦ hasDerivAt_partialTime (hxt_diff q hq)).congr_deriv ?_; ring
      have hint_xt : IntervalIntegrable (fun ξ ↦ partialTime x ξ τ) volume 0 (s τ) :=
        (hxt_U.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
          hU_sub ⟨uIcc_subset_Icc ⟨le_rfl, (hs_pos τ hτ.1).le⟩
            ⟨(hs_pos τ hτ.1).le, le_rfl⟩ hξ, rfl⟩).intervalIntegrable
      have h_aux22 := burgers_integral_identity_aux22_Ioo σ x s 0 τ (hs_pos τ hτ.1)
        (hx_Icc τ hτ.1) (hxz_cont_slice.comp (continuousOn_id.prodMk continuousOn_const)
          fun ξ hξ ↦ mem_closedMovingSlice_iff.mpr ⟨hτ.1, hξ.1, hξ.2⟩)
        (fun ξ hξ ↦ h3a ξ τ hτ.1 hξ.1 hξ.2)
        (fun ξ hξ ↦ (hx_diff_D (ξ, τ) (mem_movingDomain_iff.mpr ⟨hτ.1, hξ.1, hξ.2⟩)).1)
        (fun ξ hξ ↦ (hx_diff_D (ξ, τ) (mem_movingDomain_iff.mpr ⟨hτ.1, hξ.1, hξ.2⟩)).2.2) hint_xt
      have h_id := reciprocal_log_R_deriv_identity σ L v w_m x s Ψ τ hτ.1 hσ hadm
        (h3b τ hτ.1) (h3c τ hτ.1) hback (hs_pos τ hτ.1).le (by rw [h_aux22]; ring)
      refine ((h_leib.const_mul (σ / 2)).add
        ((hadm.differentiableAt_wm hτ.1).hasDerivAt.log (hadm.wm_ne_zero hτ.1))).congr_deriv ?_
      rw [h_id]; dsimp only [fd, X₀]; ring
    have h_ftc := integral_eq_sub_of_hasDerivAt_Ioo ht hG_Icc hG_deriv hfd_int
    rw [hG0] at h_ftc; dsimp only [G] at h_ftc
    exact ⟨hfd_int, by linarith [Real.log_div hwm0.ne' (hadm.wm_ne_zero ht), h_ftc]⟩
  refine ⟨hX_lt, hΨ_ne_slice, hreg, hΨ_diff_bdry, h8a, h8b, fun t ht ↦
    reciprocal_boundary_Psi_X1_P3_3 σ L w_m x s Ψ t ht (h3c t ht) hback
      fun τ hτ ↦ (hs_pos τ hτ).le, h8d_core, h8e⟩

/-- **Theorem 2.6** with arbitrary initial boundary value `x(0, 0)` (`\label{theo_2-3}`,
`main.tex:294-355`). -/
theorem theorem_2_6_theo_2_3_withInit (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (hσ : σ ≠ 0) (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hwm0 : 0 < w_m 0) (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0)
    (hp2 : IsProblemP2Solution σ L v w_m x s) (hs_cont0 : ContinuousWithinAt s (Ici 0) 0)
    (hback : IsReciprocalBacklundOn σ x s Ψ)
    (hΨ_pos : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < Ψ (x z t) t)
    (hx_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry x) p)
    (hx_cont_slice : ContinuousOn (Function.uncurry x) (closedMovingSlice s))
    (hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s))
    (hx_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry x) U ∧ ContinuousOn (Function.uncurry (partialTime x)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2)
    (hx_diff_s : ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry x) (s t, t))
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ x 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ x (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖x ξ τ‖ ≤ C) ∧
      (∀ τ, 0 < τ → τ < δ → ‖partialSpace x 0 τ‖ ≤ C ∧ ‖partialTime x 0 τ‖ ≤ C ∧
        ‖partialSpace x (s τ) τ‖ ≤ C ∧ ‖partialTime x (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C))
    (hΨ_diff_at : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (Function.uncurry Ψ) p)
    (hΨx_cont : ContinuousOn (Function.uncurry (partialSpace Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨt_cont : ContinuousOn (Function.uncurry (partialTime Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨxx_diff : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (fun ξ ↦ partialSpace Ψ ξ p.2) p.1)
    (hΨ_diff_bdry : ∀ t, 0 < t →
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX0 x t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX1 x s t)) :
    IsProblemP3SolutionWithInit (x 0 0) (x 0 0) σ L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) := by
  rcases isProblemP2Solution_iff.mp hp2 with ⟨hs_pos, hs_diff, hx_reg, h3a, h3b, h3c, _, hs0⟩
  rcases reciprocal_P2_to_P3_core σ L v w_m x s Ψ hσ hadm hwm0 hwm_cont0 hs_pos hs_diff
    hs_cont0 hs0 hx_reg h3a h3b (fun t ht ↦ (h3c t ht).2) hback hΨ_pos hx_c2 hx_cont_slice
    hxz_cont_slice hx_open hx_diff_s hx_cont0 hx_s_cont0 hx_bound0 hΨ_diff_at hΨx_cont
    hΨt_cont hΨxx_diff hΨ_diff_bdry with
    ⟨hX_lt, hΨ_ne, hreg, hbdry, h8a, h8b, h8c, h8d, h8e⟩
  rw [isProblemP3SolutionWithInit_iff, isProblemP3Core_iff]
  refine ⟨hX_lt, hΨ_ne, hreg, hbdry, h8a, h8b, h8c, fun t ht ↦ ?_, h8e⟩
  exact ⟨(h8d t ht).1, reciprocal_integral_P3_4 σ L v w_m x s Ψ t ht hσ hadm hwm0 hp2 (h8d t ht).2⟩

/-- **Theorem 2.6** (`\label{theo_2-3}`, `main.tex:294-355`): when `x(0, 0) = 0`, maps `(x, s)`
solving `(P_2)` under `IsReciprocalBacklundOn` to the full 9-conjunct `IsProblemP3Solution`. -/
theorem theorem_2_6_theo_2_3 (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (hσ : σ ≠ 0) (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hwm0 : 0 < w_m 0) (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0)
    (hp2 : IsProblemP2Solution σ L v w_m x s) (hs_cont0 : ContinuousWithinAt s (Ici 0) 0)
    (hx00 : x 0 0 = 0) (hback : IsReciprocalBacklundOn σ x s Ψ)
    (hΨ_pos : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < Ψ (x z t) t)
    (hx_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry x) p)
    (hx_cont_slice : ContinuousOn (Function.uncurry x) (closedMovingSlice s))
    (hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s))
    (hx_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry x) U ∧ ContinuousOn (Function.uncurry (partialTime x)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2)
    (hx_diff_s : ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry x) (s t, t))
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ x 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ x (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖x ξ τ‖ ≤ C) ∧
      (∀ τ, 0 < τ → τ < δ → ‖partialSpace x 0 τ‖ ≤ C ∧ ‖partialTime x 0 τ‖ ≤ C ∧
        ‖partialSpace x (s τ) τ‖ ≤ C ∧ ‖partialTime x (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C))
    (hΨ_diff_at : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (Function.uncurry Ψ) p)
    (hΨx_cont : ContinuousOn (Function.uncurry (partialSpace Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨt_cont : ContinuousOn (Function.uncurry (partialTime Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨxx_diff : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (fun ξ ↦ partialSpace Ψ ξ p.2) p.1)
    (hΨ_diff_bdry : ∀ t, 0 < t →
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX0 x t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX1 x s t)) :
    IsProblemP3Solution σ L v w_m Ψ (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) := by
  have h := theorem_2_6_theo_2_3_withInit σ L v w_m x s Ψ hσ hadm hwm0 hwm_cont0 hp2
    hs_cont0 hback hΨ_pos hx_c2 hx_cont_slice hxz_cont_slice hx_open hx_diff_s hx_cont0
    hx_s_cont0 hx_bound0 hΨ_diff_at hΨx_cont hΨt_cont hΨxx_diff hΨ_diff_bdry
  rw [isProblemP3Solution_iff]; rw [isProblemP3SolutionWithInit_iff] at h; rwa [hx00] at h

/-! ### Clarification and Disproof for Printed Equation (8d) (`\label{P3-4}`, `main.tex:302`) -/

/-- When `σ = 2`, `IsProblemP3PrintedSolution` is equivalent to `IsProblemP3Solution`. -/
theorem isProblemP3PrintedSolution_iff_isProblemP3Solution_of_sigma_eq_two
    (L v w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) :
    IsProblemP3PrintedSolution 2 L v w_m Ψ X₀ X₁ ↔
      IsProblemP3Solution 2 L v w_m Ψ X₀ X₁ := by
  rw [isProblemP3PrintedSolution_iff, isProblemP3Solution_iff, isProblemP3Core_iff,
    isProblemP3Core_iff]
  have hlog : ∀ t, Real.log (2 * v t / (2 * w_m 0)) = Real.log (v t / w_m 0) := fun t ↦ by
    congr 1; exact mul_div_mul_left (v t) (w_m 0) two_ne_zero
  simp only [hlog]

/-- Disproof for the literal printed factor `2 / σ` in (8d) (`\label{P3-4}`, `main.tex:302`):
for any `0 < σ` with `σ ≠ 2` and `w_m(0) > 0`, no solution of `(P_3)` satisfies
`IsProblemP3PrintedSolution`. -/
theorem theorem_2_6_printed_P3_4_false_of_sigma_ne_two
    (σ : ℝ) (L v w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ)
    (hadm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hσ_pos : 0 < σ) (hσ_ne_two : σ ≠ 2)
    (hp3 : IsProblemP3Solution σ L v w_m Ψ X₀ X₁) :
    ¬ IsProblemP3PrintedSolution σ L v w_m Ψ X₀ X₁ := by
  intro hprinted
  rcases isProblemP3Core_iff.mp (isProblemP3Solution_iff.mp hp3) with ⟨_, _, _, _, _, _, _, hp3_4,
    _⟩
  rcases isProblemP3Core_iff.mp (isProblemP3PrintedSolution_iff.mp hprinted) with
    ⟨_, _, _, _, _, _, _, hpr_4, _⟩
  have hv1_pos : 0 < v 1 := hadm.v_pos zero_lt_one
  have hlog_eq : Real.log (v 1 / w_m 0) = Real.log (2 * v 1 / (σ * w_m 0)) := by
    rw [← (hp3_4 1 zero_lt_one).2, (hpr_4 1 zero_lt_one).2]
  have hratio_eq : v 1 / w_m 0 = 2 * v 1 / (σ * w_m 0) := Real.log_injOn_pos
    (mem_Ioi.mpr (div_pos hv1_pos hwm0))
    (mem_Ioi.mpr (div_pos (mul_pos zero_lt_two hv1_pos) (mul_pos hσ_pos hwm0))) hlog_eq
  have hv1_ne := hv1_pos.ne'; have hwm0_ne := hwm0.ne'; have hσ_ne := hσ_pos.ne'
  apply hσ_ne_two; field_simp [hv1_ne, hwm0_ne, hσ_ne] at hratio_eq; linarith

/-- Explicit smooth polynomial-reciprocal witness for `(P_3)` at `σ = 1`:
`Ψ(x, t) = ((1/2) x^2 + 1)⁻¹`, `X₀(t) = 0`, `X₁(t) = t`, with full 9-conjunct regularity. -/
theorem isProblemP3Solution_quadInv_model :
    let w_m : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2) * t - (1 / 2) * Real.log ((1 / 2) * t ^ 2 + 1))
    let v : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2) * t)
    let L : ℝ → ℝ := fun t ↦ (1 / 2) * t * ((1 / 2) * t ^ 2 + 1) * w_m t
    let Ψ : ℝ → ℝ → ℝ := fun x _t ↦ ((1 / 2) * x ^ 2 + 1)⁻¹
    let X₀ : ℝ → ℝ := fun _t ↦ 0
    let X₁ : ℝ → ℝ := fun t ↦ t
    IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧ IsProblemP3Solution 1 L v w_m Ψ X₀ X₁ := by
  dsimp only
  let w_m : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2) * t - (1 / 2) * Real.log ((1 / 2) * t ^ 2 + 1))
  let v : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2) * t)
  let L : ℝ → ℝ := fun t ↦ (1 / 2) * t * ((1 / 2) * t ^ 2 + 1) * w_m t
  let Ψ : ℝ → ℝ → ℝ := fun x _t ↦ ((1 / 2) * x ^ 2 + 1)⁻¹
  let X₀ : ℝ → ℝ := fun _t ↦ 0
  let X₁ : ℝ → ℝ := fun t ↦ t
  have hq_pos : ∀ x : ℝ, 0 < (1 / 2) * x ^ 2 + 1 := fun x ↦ by positivity
  have hq_ne : ∀ x : ℝ, (1 / 2) * x ^ 2 + 1 ≠ 0 := fun x ↦ (hq_pos x).ne'
  have hq_d : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ (1 / 2) * ξ ^ 2 + 1) x x := fun x ↦ by
    convert (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).add
      (hasDerivAt_const x (1 : ℝ))) using 1
    ring
  have hΨ_space : ∀ x t : ℝ, partialSpace Ψ x t = -x / ((1 / 2) * x ^ 2 + 1) ^ 2 := fun x t ↦ by
    rw [partialSpace_apply]; exact ((hq_d x).inv (hq_ne x)).deriv
  have hwm_d : ∀ t : ℝ, HasDerivAt w_m
      ((-(1 / 2 : ℝ) - (1 / 2 : ℝ) * (t / ((1 / 2) * t ^ 2 + 1))) * w_m t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(1 / 2 : ℝ) * τ) (-(1 / 2 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))
    simpa [w_m, mul_comm] using (h1.sub (((hq_d t).log (hq_ne t)).const_mul (1 / 2 : ℝ))).exp
  have hadm : IsAdmissibleStefanCoeffs L v w_m := by
    rw [isAdmissibleStefanCoeffs_iff]
    have hwm_cont : Continuous w_m :=
      continuous_iff_continuousAt.mpr fun t ↦ (hwm_d t).differentiableAt.continuousAt
    refine ⟨(Continuous.mul (by fun_prop) hwm_cont).continuousOn,
      (by fun_prop : Continuous v).continuousOn, fun t ht ↦ by
        dsimp [L]; have := Real.exp_pos (-(1 / 2) * t - (1 / 2) * Real.log ((1 / 2) * t ^ 2 + 1))
        have := hq_pos t; positivity,
      fun t _ ↦ (hwm_d t).differentiableAt, fun t ht ↦ ⟨Real.exp_pos _, ?_⟩,
      by dsimp [v, w_m]; norm_num⟩
    dsimp [w_m, v]; rw [Real.exp_lt_exp]
    have hlog_pos : 0 < Real.log ((1 / 2) * t ^ 2 + 1) := by
      apply Real.log_pos; have : (0 : ℝ) < (1 / 2) * t ^ 2 := by positivity
      linarith
    linarith
  have hreg : IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁) := by
    have hinv_eq : (fun ξ τ : ℝ ↦ (Ψ ξ τ)⁻¹) = fun ξ _τ ↦ (1 / 2) * ξ ^ 2 + 1 := by
      ext ξ τ; dsimp [Ψ]; rw [inv_inv]
    refine isClassicalReciprocalRegOn_iff.mpr
      ⟨(Continuous.inv₀ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 / 2) * p.1 ^ 2 + 1)
          fun p ↦ hq_ne p.1).continuousOn,
      Continuous.continuousOn (by
        have hfn : Function.uncurry (partialSpace Ψ) =
            fun p : ℝ × ℝ ↦ -p.1 / ((1 / 2) * p.1 ^ 2 + 1) ^ 2 :=
          funext fun p ↦ hΨ_space p.1 p.2
        rw [hfn]
        exact Continuous.div (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -p.1)
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 / 2) * p.1 ^ 2 + 1) ^ 2)
          fun p ↦ pow_ne_zero 2 (hq_ne p.1)),
      Continuous.continuousOn (by
        have hfn : Function.uncurry (partialTime Ψ) = fun _ : ℝ × ℝ ↦ (0 : ℝ) :=
          funext fun p ↦ by
            dsimp only [Function.uncurry]; rw [partialTime_apply]; exact deriv_const p.2 _
        rw [hfn]; exact continuous_const),
      Continuous.continuousOn (by
        have hfn : Function.uncurry (partialSpace2 (fun ξ τ ↦ (Ψ ξ τ)⁻¹)) =
            fun _ : ℝ × ℝ ↦ (1 : ℝ) := funext fun p ↦ by
          dsimp only [Function.uncurry]
          rw [partialSpace2_apply, show (fun ξ ↦ (Ψ ξ p.2)⁻¹) = fun ξ ↦ (1 / 2) * ξ ^ 2 + 1 from
            funext fun ξ ↦ by dsimp [Ψ]; rw [inv_inv],
            show deriv (fun ξ : ℝ ↦ (1 / 2) * ξ ^ 2 + 1) = id
              from funext fun ξ ↦ (hq_d ξ).deriv]; exact (hasDerivAt_id p.1).deriv
        rw [hfn]; exact continuous_const),
      fun p _ ↦ ⟨inv_ne_zero (hq_ne p.1), ((hq_d p.1).inv (hq_ne p.1)).differentiableAt,
        differentiableAt_const _, by
        have hfn : (fun ξ ↦ partialSpace (fun η τ ↦ (Ψ η τ)⁻¹) ξ p.2) = id := funext fun ξ ↦ by
          rw [partialSpace_apply]
          have h1 : (fun η ↦ (Ψ η p.2)⁻¹) = fun η ↦ (1 / 2) * η ^ 2 + 1 :=
            funext fun η ↦ by dsimp [Ψ]; rw [inv_inv]
          rw [h1]; exact (hq_d ξ).deriv
        rw [hfn]; exact differentiableAt_id⟩⟩
  refine ⟨hadm, Real.exp_pos _, ?_⟩
  rw [isProblemP3Solution_iff, isProblemP3Core_iff]
  refine ⟨fun _ ht ↦ ht, fun x _ _ _ _ ↦ inv_ne_zero (hq_ne x), hreg,
    fun t _ ↦ ⟨((hq_d (X₀ t)).inv (hq_ne _)).differentiableAt,
      ((hq_d (X₁ t)).inv (hq_ne _)).differentiableAt⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _ _ _
    have ht0 : partialTime Ψ x t = 0 := by rw [partialTime_apply]; exact deriv_const t _
    have hd1 : deriv (fun ξ : ℝ ↦ -(Ψ ξ t)⁻¹) = fun ξ : ℝ ↦ -ξ := by
      have hneg : (fun ξ ↦ -(Ψ ξ t)⁻¹) = fun ξ ↦ -((1 / 2) * ξ ^ 2 + 1) :=
        funext fun ξ ↦ by dsimp [Ψ]; rw [inv_inv]
      rw [hneg]; ext ξ; exact (hq_d ξ).neg.deriv
    have h2 : partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t = -1 := by
      rw [partialSpace2_apply, hd1]; exact (hasDerivAt_id x).neg.deriv
    rw [ht0, h2]; ring
  · intro t ht
    have heq : ∀ τ ∈ Ι (0 : ℝ) t, ((1 * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) = (1 : ℝ) := fun τ hτ ↦ by
      rw [uIoc_of_le ht.le] at hτ
      have hτ_ne := hτ.1.ne'; have hq_ne' := hq_ne τ; have hwm_ne : w_m τ ≠ 0 :=
        (Real.exp_pos _).ne'
      rw [hΨ_space (X₁ τ) τ]; dsimp only [X₁, Ψ, L]
      field_simp [hτ_ne, hq_ne', hwm_ne]; ring
    refine ⟨(intervalIntegrable_const (μ := volume) (c := (1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun τ hτ ↦
        (heq τ hτ).symm)), ?_⟩
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  · intro t ht
    have ht_ne := ht.ne'; have hq_ne' := hq_ne t; have hwm_ne : w_m t ≠ 0 := (Real.exp_pos _).ne'
    rw [(hwm_d t).deriv]; dsimp only [Ψ, X₁, L, w_m]; congr 1
    field_simp [ht_ne, hq_ne', hwm_ne]; ring
  · intro t _ht
    have heq : (fun τ : ℝ ↦ ((1 : ℝ) ^ 2 / 4) * (X₀ τ) ^ 2 - ((1 : ℝ) / 2) * (1 / Ψ (X₀ τ) τ)) =
        fun _ ↦ (-(1 / 2 : ℝ)) := by ext τ; dsimp [X₀, Ψ]; norm_num
    rw [heq]; refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num; ring
  · intro t _ht
    have heq : (fun τ : ℝ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 - 1 * X₀ τ / Ψ (X₀ τ) τ) =
        fun _ ↦ (0 : ℝ) := by ext τ; rw [hΨ_space (X₀ τ) τ]; dsimp [X₀, Ψ]; norm_num
    rw [heq]; exact ⟨intervalIntegrable_const, by simp⟩

/-- Public non-vacuity theorem for `theorem_2_6_printed_P3_4_false_of_sigma_ne_two`. -/
theorem theorem_2_6_printed_P3_4_hypotheses_inhabited :
    ∃ (σ : ℝ) (L v w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧ 0 < σ ∧ σ ≠ 2 ∧
      (∀ t, 0 < t → X₀ t < X₁ t) ∧ IsProblemP3Solution σ L v w_m Ψ X₀ X₁ ∧
      ¬ IsProblemP3PrintedSolution σ L v w_m Ψ X₀ X₁ := by
  obtain ⟨hadm, hwm0, hp3⟩ := isProblemP3Solution_quadInv_model
  exact ⟨1, _, _, _, _, _, _, hadm, hwm0, zero_lt_one, by norm_num, fun _ ht ↦ ht, hp3,
    theorem_2_6_printed_P3_4_false_of_sigma_ne_two 1 _ _ _ _ _ _
      hadm hwm0 zero_lt_one (by norm_num) hp3⟩

/-! ### Remark 2.7: Sign and Initial Values of `X₀` and `X₁` (`main.tex:357-360`) -/

/-- First assertion of **Remark 2.7** (`\label{signosX0-X1}`, `main.tex:357-359`): under the
hypotheses of `lemma_2_1_signos` on `[0, T)` and `0 < σ`, the Cole-Hopf boundary curves
`X₀(t) = x(0, t)` and `X₁(t) = x(s(t), t)` are nonnegative for all `0 < t < T`. -/
theorem remark_2_7_signosX0_X1_nonneg {σ T : ℝ} {L v w_m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hσ : 0 < σ) (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont : ContinuousOn s (Ico 0 T)) (hwm0 : 0 < w_m 0) (hw00 : w 0 0 = v 0)
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hwz_cont : ContinuousOn (Function.uncurry (partialSpace w))
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hd_zzz : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1)
    (hd_zt : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2)
    (h_heat_wz : ∀ p ∈ boundedMovingDomain s T,
      partialSpace2 (partialSpace w) p.1 p.2 = partialTime (partialSpace w) p.1 p.2)
    (hwz0 : ∀ t, 0 ≤ t → t < T → partialSpace w 0 t ≤ 0)
    (hwzs : ∀ t, 0 ≤ t → t < T → partialSpace w (s t) t ≤ 0)
    {t : ℝ} (ht : 0 < t) (htT : t < T) :
    0 ≤ reciprocalBoundaryX0 (coleHopfTransform σ w) t ∧
      0 ≤ reciprocalBoundaryX1 (coleHopfTransform σ w) s t := by
  refine ⟨?_, ?_⟩
  · rw [reciprocalBoundaryX0_apply]
    exact remark_2_4_signo_x_on_domain hσ hAdm hP1 hs_cont hwm0 hw00 hw_cont hwz_cont
      hd_zzz hd_zt h_heat_wz hwz0 hwzs
      (Or.inr (mem_parabolicBoundary_iff (p := (0, t)).mpr ⟨ht.le, htT, Or.inl rfl⟩))
  · rw [reciprocalBoundaryX1_apply]
    exact remark_2_4_signo_x_on_domain hσ hAdm hP1 hs_cont hwm0 hw00 hw_cont hwz_cont
      hd_zzz hd_zt h_heat_wz hwz0 hwzs
      (Or.inr (mem_parabolicBoundary_iff (p := (s t, t)).mpr ⟨ht.le, htT, Or.inr rfl⟩))

/-- Second assertion of **Remark 2.7** (`\label{signosX0-X1}`, `main.tex:359-360`): from
equations (8b) and (8e) in `IsProblemP3Solution`, `X₀(t) → 0` and `X₁(t) → 0` as `t → 0^+`. -/
theorem remark_2_7_signosX0_X1_tendsto {σ : ℝ} {L v w_m : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    (hp3 : IsProblemP3Solution σ L v w_m Ψ X₀ X₁) :
    Tendsto X₀ (𝓝[>] 0) (𝓝 0) ∧ Tendsto X₁ (𝓝[>] 0) (𝓝 0) := by
  rcases isProblemP3Core_iff.mp (isProblemP3Solution_iff.mp hp3) with
    ⟨_, _, _, _, _, h8b, _, _, h8e⟩
  refine ⟨tendsto_zero_of_eq_integral_pos (h8e 1 zero_lt_one).1 fun τ hτ ↦ ?_,
    tendsto_zero_of_eq_integral_pos (h8b 1 zero_lt_one).1 fun τ hτ ↦ ?_⟩
  · simpa [zero_add] using (h8e τ hτ).2
  · simpa [zero_add] using (h8b τ hτ).2

/-- Initial-value specialization of **Remark 2.7** (`\label{signosX0-X1}`, `main.tex:359-360`):
if `X₀` and `X₁` solve `(P_3)` and are right-continuous at `0`, then `X₀(0) = 0` and
`X₁(0) = 0`. -/
theorem remark_2_7_signosX0_X1_at_zero {σ : ℝ} {L v w_m : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    (hp3 : IsProblemP3Solution σ L v w_m Ψ X₀ X₁)
    (hX0_cont : ContinuousWithinAt X₀ (Ici 0) 0)
    (hX1_cont : ContinuousWithinAt X₁ (Ici 0) 0) :
    X₀ 0 = 0 ∧ X₁ 0 = 0 := by
  obtain ⟨h0, h1⟩ := remark_2_7_signosX0_X1_tendsto hp3
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ici (0 : ℝ)] 0 := nhdsWithin_mono 0 Ioi_subset_Ici_self
  exact ⟨tendsto_nhds_unique (hX0_cont.tendsto.mono_left hle) h0,
    tendsto_nhds_unique (hX1_cont.tendsto.mono_left hle) h1⟩

/-- **Remark 2.7** (`\label{signosX0-X1}`, `main.tex:357-360`): combines sign nonnegativity of
`X₀(t)` and `X₁(t)` on `(0, T)` from `lemma_2_1_signos` with the `0^+` limits from `(8b)` and
`(8e)` of `(P_3)`. -/
theorem remark_2_7_signosX0_X1 (σ T : ℝ) (L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (hσ : 0 < σ) (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1Solution L v w_m w s)
    (hs_cont : ContinuousOn s (Ico 0 T)) (hwm0 : 0 < w_m 0) (hw00 : w 0 0 = v 0)
    (hw_cont : ContinuousOn (Function.uncurry w)
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hwz_cont : ContinuousOn (Function.uncurry (partialSpace w))
      (boundedMovingDomain s T ∪ parabolicBoundary s T))
    (hd_zzz : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1)
    (hd_zt : ∀ p ∈ boundedMovingDomain s T,
      DifferentiableAt ℝ (fun τ ↦ partialSpace w p.1 τ) p.2)
    (h_heat_wz : ∀ p ∈ boundedMovingDomain s T,
      partialSpace2 (partialSpace w) p.1 p.2 = partialTime (partialSpace w) p.1 p.2)
    (hwz0 : ∀ t, 0 ≤ t → t < T → partialSpace w 0 t ≤ 0)
    (hwzs : ∀ t, 0 ≤ t → t < T → partialSpace w (s t) t ≤ 0)
    (hp3 : IsProblemP3Solution σ L v w_m Ψ
      (reciprocalBoundaryX0 (coleHopfTransform σ w))
      (reciprocalBoundaryX1 (coleHopfTransform σ w) s)) :
    (∀ t, 0 < t → t < T →
      0 ≤ reciprocalBoundaryX0 (coleHopfTransform σ w) t ∧
      0 ≤ reciprocalBoundaryX1 (coleHopfTransform σ w) s t) ∧
    Tendsto (reciprocalBoundaryX0 (coleHopfTransform σ w)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (reciprocalBoundaryX1 (coleHopfTransform σ w) s) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun _ ht htT ↦ remark_2_7_signosX0_X1_nonneg hσ hAdm hP1 hs_cont hwm0 hw00 hw_cont
      hwz_cont hd_zzz hd_zt h_heat_wz hwz0 hwzs ht htT,
    remark_2_7_signosX0_X1_tendsto hp3⟩

/-! ### Clarification and Disproof for Initial Offset `x(0, 0) ≠ 0` in (8b) and (8e) -/

/-- Disproof showing that the unshifted `(8e)` (`\label{P3-5}`, `main.tex:303`) cannot hold when
`x(0, 0) ≠ 0` and `τ ↦ x(0, τ)` is right-continuous at `0`: `(8e)` forces `X₀(t) → 0` as
`t → 0^+`, contradicting `x(0, 0) ≠ 0`. In contrast, `theorem_2_6_theo_2_3_withInit` holds
with initial shift `c₀ = c₁ = x(0, 0)`. -/
theorem theorem_2_6_printed_init_false_of_x00_ne_zero
    (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ)
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ x 0 τ) (Ici 0) 0)
    (hx00 : x 0 0 ≠ 0) :
    ¬ IsProblemP3Solution σ L v w_m Ψ (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) := by
  intro hp3
  obtain ⟨h0, _⟩ := remark_2_7_signosX0_X1_tendsto hp3
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ici (0 : ℝ)] 0 := nhdsWithin_mono 0 Ioi_subset_Ici_self
  have hx0_lim : Tendsto (reciprocalBoundaryX0 x) (𝓝[>] 0) (𝓝 (x 0 0)) := by
    rw [reciprocalBoundaryX0_def]
    exact hx_cont0.tendsto.mono_left hle
  exact hx00 (tendsto_nhds_unique hx0_lim h0)

private noncomputable def shiftedHeatW (z t : ℝ) : ℝ :=
  (t + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z + 1) ^ 2 / (4 * (t + 1)))

private theorem shiftedHeatW_pos {z t : ℝ} (ht : -1 < t) : 0 < shiftedHeatW z t :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)

private theorem hasDerivAt_shiftedHeatW_space {z t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun ξ ↦ shiftedHeatW ξ t)
      ((-(z + 1) / (2 * (t + 1))) * shiftedHeatW z t) z := by
  have hne : t + 1 ≠ 0 := by linarith
  have h_arg : HasDerivAt (fun ξ ↦ -(ξ + 1) ^ 2 / (4 * (t + 1)))
      (-(z + 1) / (2 * (t + 1))) z := by
    have h1 := ((hasDerivAt_id z).add_const 1).pow 2
    refine ((h1.neg).div_const (4 * (t + 1))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq]
    field_simp [hne]; ring
  have hfn : (fun ξ ↦ shiftedHeatW ξ t) =
      fun ξ ↦ (t + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ξ + 1) ^ 2 / (4 * (t + 1))) := rfl
  rw [hfn]
  refine ((h_arg.exp).const_mul ((t + 1) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
  dsimp only [shiftedHeatW]; ring

private theorem shiftedHeatW_coleHopf {z t : ℝ} (ht : -1 < t) :
    coleHopfTransform 1 shiftedHeatW z t = (z + 1) / (t + 1) := by
  have hw_ne := (shiftedHeatW_pos (z := z) ht).ne'
  have h1_ne : t + 1 ≠ 0 := by linarith
  rw [coleHopfTransform_apply, partialSpace_apply, (hasDerivAt_shiftedHeatW_space ht).deriv]
  field_simp [hw_ne, h1_ne]

private theorem hasDerivAt_shiftedHeatW_wm {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun τ ↦ shiftedHeatW τ τ)
      ((-(1 / (2 * (t + 1))) - 1 / 4) * shiftedHeatW t t) t := by
  have hpos : 0 < t + 1 := by linarith
  have hne : t + 1 ≠ 0 := hpos.ne'
  have hrpow : HasDerivAt (fun τ ↦ (τ + 1) ^ (-(1 / 2 : ℝ)))
      (-(1 / (2 * (t + 1))) * (t + 1) ^ (-(1 / 2 : ℝ))) t := by
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl hne) (p := -(1 / 2 : ℝ))).comp t
      ((hasDerivAt_id' t).add_const 1)
    have hpow_eq : (t + 1) ^ (-(1 / 2 : ℝ) - 1) = (t + 1) ^ (-(1 / 2 : ℝ)) / (t + 1) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    refine h1.congr_deriv ?_; rw [hpow_eq]; field_simp [hne]
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-(τ + 1) / 4))
      (-(1 / 4) * Real.exp (-(t + 1) / 4)) t := by
    have h1 : HasDerivAt (fun τ ↦ -(τ + 1) / 4) (-(1 / 4)) t := by
      refine ((((hasDerivAt_id' t).add_const 1).neg).div_const 4).congr_deriv ?_; norm_num
    simpa [mul_comm] using h1.exp
  have hev : (fun τ ↦ shiftedHeatW τ τ) =ᶠ[𝓝 t]
      fun τ ↦ (τ + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(τ + 1) / 4) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have hτ1 : τ + 1 ≠ 0 := by linarith [mem_Ioi.mp hτ]
    dsimp only [shiftedHeatW]; congr 2; field_simp [hτ1]
  refine ((hrpow.mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
  have heq : Real.exp (-(t + 1) / 4) = Real.exp (-(t + 1) ^ 2 / (4 * (t + 1))) := by
    congr 1; field_simp [hne]
  dsimp only [shiftedHeatW]; rw [← heq]; ring

/-- Concrete smooth shifted heat-kernel witness satisfying all hypotheses of
`theorem_2_6_theo_2_3_withInit` with `x(0, 0) = 1 ≠ 0`: `X₀(t) = 1 / (t + 1)` and `X₁(t) = 1`
solve `IsProblemP3SolutionWithInit 1 1` while violating unshifted `IsProblemP3Solution`. -/
theorem theorem_2_6_withInit_nonzero_witness :
    let w : ℝ → ℝ → ℝ := fun z t ↦
      (t + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z + 1) ^ 2 / (4 * (t + 1)))
    let s : ℝ → ℝ := fun t ↦ t
    let L : ℝ → ℝ := fun t ↦ (1 / 2) * w t t
    let v : ℝ → ℝ := fun t ↦ w 0 t
    let w_m : ℝ → ℝ := fun t ↦ w t t
    let x : ℝ → ℝ → ℝ := coleHopfTransform 1 w
    let Ψ : ℝ → ℝ → ℝ := fun _ t ↦ t + 1
    IsAdmissibleStefanCoeffs L v w_m ∧
    0 < w_m 0 ∧
    ContinuousWithinAt w_m (Ici 0) 0 ∧
    IsProblemP2Solution 1 L v w_m x s ∧
    ContinuousWithinAt s (Ici 0) 0 ∧
    IsReciprocalBacklundOn 1 x s Ψ ∧
    (∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < Ψ (x z t) t) ∧
    (∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry x) p) ∧
    ContinuousOn (Function.uncurry x) (closedMovingSlice s) ∧
    ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s) ∧
    (∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry x) U ∧ ContinuousOn (Function.uncurry (partialTime x)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2) ∧
    (∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry x) (s t, t)) ∧
    ContinuousWithinAt (fun τ ↦ x 0 τ) (Ici 0) 0 ∧
    ContinuousWithinAt (fun τ ↦ x (s τ) τ) (Ici 0) 0 ∧
    (∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖x ξ τ‖ ≤ C) ∧
      (∀ τ, 0 < τ → τ < δ → ‖partialSpace x 0 τ‖ ≤ C ∧ ‖partialTime x 0 τ‖ ≤ C ∧
        ‖partialSpace x (s τ) τ‖ ≤ C ∧ ‖partialTime x (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C)) ∧
    (∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (Function.uncurry Ψ) p) ∧
    ContinuousOn (Function.uncurry (partialSpace Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)) ∧
    ContinuousOn (Function.uncurry (partialTime Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)) ∧
    (∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (fun ξ ↦ partialSpace Ψ ξ p.2) p.1) ∧
    (∀ t, 0 < t →
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX0 x t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX1 x s t)) ∧
    x 0 0 = 1 ∧
    (∀ t, 0 ≤ t → reciprocalBoundaryX0 x t = 1 / (t + 1) ∧ reciprocalBoundaryX1 x s t = 1) ∧
    IsProblemP3SolutionWithInit 1 1 1 L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) ∧
    ¬ IsProblemP3Solution 1 L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) := by
  dsimp only
  change IsAdmissibleStefanCoeffs (fun t ↦ (1 / 2) * shiftedHeatW t t)
      (fun t ↦ shiftedHeatW 0 t) (fun t ↦ shiftedHeatW t t) ∧
    0 < shiftedHeatW 0 0 ∧ _
  let s : ℝ → ℝ := fun t ↦ t
  let L : ℝ → ℝ := fun t ↦ (1 / 2) * shiftedHeatW t t
  let v : ℝ → ℝ := fun t ↦ shiftedHeatW 0 t
  let w_m : ℝ → ℝ := fun t ↦ shiftedHeatW t t
  let x : ℝ → ℝ → ℝ := coleHopfTransform 1 shiftedHeatW
  let Ψ : ℝ → ℝ → ℝ := fun _ t ↦ t + 1
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | -1 < q.2}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hx_eq : ∀ z t, -1 < t → x z t = (z + 1) / (t + 1) := fun z t ht ↦
    shiftedHeatW_coleHopf ht
  have hx_dz : ∀ z t, -1 < t → HasDerivAt (fun ξ ↦ x ξ t) (1 / (t + 1)) z := fun z t ht ↦ by
    rw [show (fun ξ ↦ x ξ t) = fun ξ ↦ (ξ + 1) / (t + 1) from funext fun ξ ↦ hx_eq ξ t ht]
    simpa using ((hasDerivAt_id z).add_const 1).div_const (t + 1)
  have hx_space : ∀ z t, -1 < t → partialSpace x z t = 1 / (t + 1) := fun z t ht ↦ by
    rw [partialSpace_apply, (hx_dz z t ht).deriv]
  have hx_space2 : ∀ z t, -1 < t → partialSpace2 x z t = 0 := fun z t ht ↦ by
    rw [partialSpace2_apply,
      show deriv (fun ξ ↦ x ξ t) = fun _ ↦ 1 / (t + 1) from
        funext fun ξ ↦ (hx_dz ξ t ht).deriv, deriv_const]
  have hx_dt : ∀ z t, -1 < t → HasDerivAt (fun τ ↦ x z τ) (-(z + 1) / (t + 1) ^ 2) t :=
    fun z t ht ↦ by
      have h1 : HasDerivAt (fun τ ↦ (z + 1) / (τ + 1)) (-(z + 1) / (t + 1) ^ 2) t := by
        refine ((hasDerivAt_const t (z + 1)).div ((hasDerivAt_id' t).add_const 1)
          (by linarith)).congr_deriv ?_; ring
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      exact hx_eq z τ (mem_Ioi.mp hτ)
  have hx_time : ∀ z t, -1 < t → partialTime x z t = -(z + 1) / (t + 1) ^ 2 := fun z t ht ↦ by
    rw [partialTime_apply, (hx_dt z t ht).deriv]
  have hx_c2_U : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry x) p := fun p hp ↦ by
    have hp1 : -1 < p.2 := mem_ofPred_eq.mp hp
    have hcd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 + 1) / (q.2 + 1)) p :=
      (contDiffAt_fst.add contDiffAt_const).div (contDiffAt_snd.add contDiffAt_const)
        (by linarith)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hp] with q hq
    exact hx_eq q.1 q.2 (mem_ofPred_eq.mp hq)
  have hx_cont_U : ContinuousOn (Function.uncurry x) U := fun p hp ↦
    (hx_c2_U p hp).continuousAt.continuousWithinAt
  have hxz_cont_U : ContinuousOn (Function.uncurry (partialSpace x)) U := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ (1 : ℝ) / (q.2 + 1)) U :=
      continuousOn_const.div (continuousOn_snd.add continuousOn_const) fun q hq ↦ by
        linarith [mem_ofPred_eq.mp hq]
    exact h1.congr fun q hq ↦ by rw [Function.uncurry_apply_pair, hx_space q.1 q.2 hq]
  have hxt_cont_U : ContinuousOn (Function.uncurry (partialTime x)) U := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ -(q.1 + 1) / (q.2 + 1) ^ 2) U :=
      (continuousOn_fst.add continuousOn_const).neg.div
        ((continuousOn_snd.add continuousOn_const).pow 2) fun q hq ↦ by
          have : 0 < q.2 + 1 := by linarith [mem_ofPred_eq.mp hq]
          positivity
    exact h1.congr fun q hq ↦ by rw [Function.uncurry_apply_pair, hx_time q.1 q.2 hq]
  have hxzz_cont_U : ContinuousOn (Function.uncurry (partialSpace2 x)) U :=
    continuousOn_const.congr fun q hq ↦ by rw [Function.uncurry_apply_pair, hx_space2 q.1 q.2 hq]
  have hwm0 : 0 < w_m 0 := shiftedHeatW_pos (by norm_num)
  have hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0 :=
    (hasDerivAt_shiftedHeatW_wm (by norm_num)).differentiableAt.continuousAt.continuousWithinAt
  have hAdm : IsAdmissibleStefanCoeffs L v w_m := by
    rw [isAdmissibleStefanCoeffs_iff]
    have hwm_cont : ContinuousOn w_m (Ioi 0) := fun t ht ↦
      (hasDerivAt_shiftedHeatW_wm (by linarith [mem_Ioi.mp ht])).differentiableAt
        |>.continuousAt.continuousWithinAt
    have hv_cont : ContinuousOn v (Ioi 0) := fun t ht ↦ by
      have ht1 : t + 1 ≠ 0 := by linarith [mem_Ioi.mp ht]
      have hc1 : ContinuousAt (fun τ : ℝ ↦ (τ + 1) ^ (-(1 / 2 : ℝ))) t :=
        (continuousAt_id.add continuousAt_const).rpow continuousAt_const (Or.inl ht1)
      have hc2 : ContinuousAt (fun τ : ℝ ↦ Real.exp (-(0 + 1 : ℝ) ^ 2 / (4 * (τ + 1)))) t :=
        Real.continuous_exp.continuousAt.comp
          ((continuousAt_const (y := -(0 + 1 : ℝ) ^ 2)).div
            (continuousAt_const.mul (continuousAt_id.add continuousAt_const))
            (by linarith [mem_Ioi.mp ht]))
      exact (hc1.mul hc2).continuousWithinAt
    refine ⟨continuousOn_const.mul hwm_cont, hv_cont,
      fun t ht ↦ mul_pos (by norm_num) (shiftedHeatW_pos (by linarith)),
      fun t ht ↦ (hasDerivAt_shiftedHeatW_wm (by linarith)).differentiableAt,
      fun t ht ↦ ⟨shiftedHeatW_pos (by linarith), ?_⟩, rfl⟩
    dsimp only [w_m, v, shiftedHeatW]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
      (Real.rpow_pos_of_pos (by linarith) _)
    exact div_lt_div_of_pos_right (neg_lt_neg (by nlinarith)) (by linarith)
  have hx_reg : IsClassicalHeatRegOn x (movingDomain s) := by
    have hsub : movingDomain s ⊆ U := fun q hq ↦
      mem_ofPred_eq.mpr (by linarith [(mem_movingDomain_iff.mp hq).1])
    refine isClassicalHeatRegOn_iff.mpr ⟨hx_cont_U.mono hsub, hxz_cont_U.mono hsub,
      hxt_cont_U.mono hsub, hxzz_cont_U.mono hsub, fun p hp ↦ ?_⟩
    have hp1 : -1 < p.2 := mem_ofPred_eq.mp (hsub hp)
    refine ⟨(hx_dz p.1 p.2 hp1).differentiableAt, (hx_dt p.1 p.2 hp1).differentiableAt, ?_⟩
    rw [show (fun ξ ↦ partialSpace x ξ p.2) = fun _ ↦ 1 / (p.2 + 1) from
      funext fun ξ ↦ hx_space ξ p.2 hp1]
    exact differentiableAt_const _
  have hp2 : IsProblemP2Solution 1 L v w_m x s := by
    rw [isProblemP2Solution_iff]
    refine ⟨fun _ ht ↦ ht, fun _ _ ↦ differentiableAt_id, hx_reg,
      fun z t ht _ _ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, rfl⟩
    · have h1_ne : t + 1 ≠ 0 := by linarith
      rw [hx_time z t (by linarith), hx_space2 z t (by linarith), hx_space z t (by linarith),
        hx_eq z t (by linarith)]
      field_simp [h1_ne]; ring
    · have hwm_ne := (shiftedHeatW_pos (z := t) (t := t) (by linarith)).ne'
      have h1_ne : t + 1 ≠ 0 := by linarith
      rw [hx_eq (s t) t (by linarith), deriv_id'']
      dsimp only [s, L, w_m]; field_simp [h1_ne, hwm_ne]
    · refine ⟨(hx_dz (s t) t (by linarith)).differentiableAt, ?_⟩
      have hwm_ne := (shiftedHeatW_pos (z := t) (t := t) (by linarith)).ne'
      have h1_ne : t + 1 ≠ 0 := by linarith
      rw [hx_space (s t) t (by linarith), hx_eq (s t) t (by linarith),
        (hasDerivAt_shiftedHeatW_wm (by linarith)).deriv]
      dsimp only [s, L, w_m]; field_simp [h1_ne, hwm_ne]; ring
    · have h1_ne : t + 1 ≠ 0 := by linarith
      have hrpow_ne : (t + 1) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith) _).ne'
      have hint : IntervalIntegrable (fun ξ ↦ x ξ t) volume 0 (s t) := by
        rw [show (fun ξ ↦ x ξ t) = fun ξ ↦ (ξ + 1) / (t + 1) from
          funext fun ξ ↦ hx_eq ξ t (by linarith)]
        exact ((continuous_id.add continuous_const).div_const (t + 1)).continuousOn
          |>.intervalIntegrable
      refine ⟨hint, ?_⟩
      have hder : ∀ ξ ∈ uIcc (0 : ℝ) (s t),
          HasDerivAt (fun η ↦ (η + 1) ^ 2 / (2 * (t + 1))) (x ξ t) ξ := fun ξ _ ↦ by
        rw [hx_eq ξ t (by linarith)]
        have h1 := ((hasDerivAt_id' ξ).add_const 1).pow 2
        refine (h1.div_const (2 * (t + 1))).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
        field_simp [h1_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
      have hratio : v t / w_m t =
          Real.exp (-(0 + 1) ^ 2 / (4 * (t + 1)) - -(t + 1) ^ 2 / (4 * (t + 1))) := by
        dsimp only [v, w_m, shiftedHeatW]
        rw [mul_div_mul_left _ _ hrpow_ne, Real.exp_sub]
      rw [hratio, Real.log_exp]; dsimp only [s]; field_simp [h1_ne]; ring
  have hs_cont0 : ContinuousWithinAt s (Ici 0) 0 := continuous_id.continuousWithinAt
  have hΨ_space : ∀ x' t', partialSpace Ψ x' t' = 0 := fun _ t' ↦ by
    rw [partialSpace_apply]; exact deriv_const _ _
  have hΨ_time : ∀ x' t', partialTime Ψ x' t' = 1 := fun _ t' ↦ by
    rw [partialTime_apply]; exact ((hasDerivAt_id' t').add_const 1).deriv
  have hback : IsReciprocalBacklundOn 1 x s Ψ := by
    rw [isReciprocalBacklundOn_iff]
    refine ⟨fun _ t ht _ _ ↦ by dsimp only [Ψ]; linarith,
      fun z t ht _ _ ↦ by rw [hx_space z t (by linarith)],
      fun z t ht _ _ ↦ by
        have h1_ne : t + 1 ≠ 0 := by linarith
        rw [hx_time z t (by linarith), hx_eq z t (by linarith), hΨ_space]
        dsimp only [Ψ]; field_simp [h1_ne]; ring⟩
  have hΨ_pos : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < Ψ (x z t) t := fun _ t ht _ _ ↦ by
    dsimp only [Ψ]; linarith
  have hx_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry x) p := fun p hp ↦
    hx_c2_U p (mem_ofPred_eq.mpr (by linarith [(mem_movingDomain_iff.mp hp).1]))
  have hx_cont_slice : ContinuousOn (Function.uncurry x) (closedMovingSlice s) :=
    hx_cont_U.mono fun q hq ↦
      mem_ofPred_eq.mpr (by linarith [(mem_closedMovingSlice_iff.mp hq).1])
  have hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s) :=
    hxz_cont_U.mono fun q hq ↦
      mem_ofPred_eq.mpr (by linarith [(mem_closedMovingSlice_iff.mp hq).1])
  have hx_open : ∀ t, 0 < t → ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ V ∧
      ContinuousOn (Function.uncurry x) V ∧ ContinuousOn (Function.uncurry (partialTime x)) V ∧
      ∀ q ∈ V, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2 := fun t ht ↦
    ⟨U, hU_open, fun q hq ↦ mem_ofPred_eq.mpr (by linarith [mem_singleton_iff.mp hq.2]),
      hx_cont_U, hxt_cont_U, fun q hq ↦ (hx_dt q.1 q.2 (mem_ofPred_eq.mp hq)).differentiableAt⟩
  have hx_diff_s : ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry x) (s t, t) := fun t ht ↦
    (hx_c2_U (s t, t) (mem_ofPred_eq.mpr (by linarith))).differentiableAt (by simp)
  have hx_cont0 : ContinuousWithinAt (fun τ ↦ x 0 τ) (Ici 0) 0 :=
    ((hx_cont_U.continuousAt (hU_open.mem_nhds (by simp [U]))).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hx_s_cont0 : ContinuousWithinAt (fun τ ↦ x (s τ) τ) (Ici 0) 0 :=
    (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun τ hτ ↦ by
        have hτ1 : -1 < τ := by linarith [mem_Ici.mp hτ]
        have hne : τ + 1 ≠ 0 := by linarith
        rw [hx_eq (s τ) τ hτ1]; dsimp only [s]; exact div_self hne)
      (by rw [hx_eq (s 0) 0 (by norm_num)]; dsimp only [s]; norm_num)
  have hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖x ξ τ‖ ≤ C) ∧
      (∀ τ, 0 < τ → τ < δ → ‖partialSpace x 0 τ‖ ≤ C ∧ ‖partialTime x 0 τ‖ ≤ C ∧
        ‖partialSpace x (s τ) τ‖ ≤ C ∧ ‖partialTime x (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C) := by
    refine ⟨1, 2, zero_lt_one, fun ξ τ hτ0 hτ1 hξ ↦ ?_, fun τ hτ0 hτ1 ↦ ?_⟩
    · rw [uIcc_of_le (show (0 : ℝ) ≤ s τ from hτ0.le)] at hξ
      rw [hx_eq ξ τ (by linarith), Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith [hξ.1]) (by linarith))]
      rw [div_le_iff₀ (by linarith)]; dsimp only [s] at hξ; linarith [hξ.2]
    · have h1_pos : (0 : ℝ) < τ + 1 := by linarith
      have h1_ge : (1 : ℝ) ≤ τ + 1 := by linarith
      have hsq_ge : (1 : ℝ) ≤ (τ + 1) ^ 2 := by nlinarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hx_space 0 τ (by linarith), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact le_trans ((div_le_one h1_pos).mpr h1_ge) (by norm_num)
      · rw [hx_time 0 τ (by linarith), zero_add, Real.norm_eq_abs, neg_div, abs_neg,
          abs_of_nonneg (by positivity)]
        exact le_trans ((div_le_one (sq_pos_of_pos h1_pos)).mpr hsq_ge) (by norm_num)
      · rw [hx_space (s τ) τ (by linarith), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact le_trans ((div_le_one h1_pos).mpr h1_ge) (by norm_num)
      · rw [hx_time (s τ) τ (by linarith), Real.norm_eq_abs, abs_div,
          abs_of_neg (by dsimp only [s]; linarith), abs_of_pos (sq_pos_of_pos h1_pos)]
        rw [div_le_iff₀ (sq_pos_of_pos h1_pos)]; dsimp only [s]; nlinarith
      · simp [s]
  have hΨ_diff_at : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (Function.uncurry Ψ) p := fun _ _ ↦
    differentiableAt_snd.add (differentiableAt_const 1)
  have hΨx_cont : ContinuousOn (Function.uncurry (partialSpace Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)) := by
    rw [show Function.uncurry (partialSpace Ψ) = fun _ : ℝ × ℝ ↦ (0 : ℝ) from
      funext fun ⟨a, b⟩ ↦ hΨ_space a b]
    exact continuousOn_const
  have hΨt_cont : ContinuousOn (Function.uncurry (partialTime Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)) := by
    rw [show Function.uncurry (partialTime Ψ) = fun _ : ℝ × ℝ ↦ (1 : ℝ) from
      funext fun ⟨a, b⟩ ↦ hΨ_time a b]
    exact continuousOn_const
  have hΨxx_diff : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (fun ξ ↦ partialSpace Ψ ξ p.2) p.1 := fun p _ ↦ by
    rw [show (fun ξ ↦ partialSpace Ψ ξ p.2) = fun _ ↦ (0 : ℝ) from
      funext fun ξ ↦ hΨ_space ξ p.2]
    exact differentiableAt_const _
  have hΨ_diff_bdry : ∀ t, 0 < t →
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX0 x t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX1 x s t) := fun _ _ ↦
    ⟨differentiableAt_const _, differentiableAt_const _⟩
  have hx00 : x 0 0 = 1 := by rw [hx_eq 0 0 (by norm_num)]; norm_num
  have hbdry_vals : ∀ t, 0 ≤ t →
      reciprocalBoundaryX0 x t = 1 / (t + 1) ∧ reciprocalBoundaryX1 x s t = 1 := fun t ht ↦ by
    have h1_ne : t + 1 ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [reciprocalBoundaryX0_apply, hx_eq 0 t (by linarith), zero_add]
    · rw [reciprocalBoundaryX1_apply, hx_eq (s t) t (by linarith)]; dsimp only [s]
      exact div_self h1_ne
  have hp3_init : IsProblemP3SolutionWithInit 1 1 1 L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) := by
    have h := theorem_2_6_theo_2_3_withInit 1 L v w_m x s Ψ one_ne_zero hAdm hwm0 hwm_cont0
      hp2 hs_cont0 hback hΨ_pos hx_c2 hx_cont_slice hxz_cont_slice hx_open hx_diff_s hx_cont0
      hx_s_cont0 hx_bound0 hΨ_diff_at hΨx_cont hΨt_cont hΨxx_diff hΨ_diff_bdry
    rwa [hx00] at h
  have hnot_p3 : ¬ IsProblemP3Solution 1 L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) :=
    theorem_2_6_printed_init_false_of_x00_ne_zero 1 L v w_m x s Ψ hx_cont0
      (by rw [hx00]; exact one_ne_zero)
  exact ⟨hAdm, hwm0, hwm_cont0, hp2, hs_cont0, hback, hΨ_pos, hx_c2, hx_cont_slice,
    hxz_cont_slice, hx_open, hx_diff_s, hx_cont0, hx_s_cont0, hx_bound0, hΨ_diff_at,
    hΨx_cont, hΨt_cont, hΨxx_diff, hΨ_diff_bdry, hx00, hbdry_vals, hp3_init, hnot_p3⟩

end Papers.arxiv_2501_08746

end
