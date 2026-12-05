module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.DiscreteScheme

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

/-!
# Uniform Slab Inverse-Jacobian Bounds Along Characteristics

Formalization in Lean with standard axioms of uniform inverse-Jacobian estimates on compact
parameter slabs `[t', T'] ⊂ (-ℓ, +∞)` for `C¹` incoming velocity fields with bounded Jacobian
on `Φ(Ω_ℓ)`.

## Main declarations

* `Papers.arxiv_2511_08774.norm_le_of_continuousOn_memLp_top`: pointwise supremum bound on an
  open set from `ContinuousOn` and `MemLp · ⊤`.
* `Papers.arxiv_2511_08774.exists_inv_fderiv_charFlow_le`: uniform slab inverse-Jacobian bound
  for `charFlowCoord` and `charPartialHomeomorph.symm`.

## Source correspondence

Supports Lemma `lemma_euler_cv`, Lemma `lemma_x_ball`, and Theorem `th_cv_scheme` in Sections
3.3–4 of R. Bailo, J. Binard, P. Degond, P. Noble,
*A Particle method for stationary transport equations* (`arXiv:2511.08774v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2511_08774

open TauCeti

section SlabInverseJacobian

variable {d : ℕ}

/-- Any continuous function on an open set `V ⊆ ℝⁿ` belonging to `L^∞(V)` satisfies a uniform
pointwise bound `‖f x‖ ≤ M` for all `x ∈ V` with `0 ≤ M`. -/
lemma norm_le_of_continuousOn_memLp_top {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {V : Set (CoordinateSpace n)} (hV : IsOpen V)
    {f : CoordinateSpace n → F} (hfc : ContinuousOn f V)
    (hfm : MemLp f ⊤ (volume.restrict V)) :
    ∃ M ≥ 0, ∀ x ∈ V, ‖f x‖ ≤ M := by
  let M : ℝ := (eLpNorm f ⊤ (volume.restrict V)).toReal
  refine ⟨M, ENNReal.toReal_nonneg, fun x hx ↦ ?_⟩
  by_contra hlt
  have hMlt : M < ‖f x‖ := not_le.mp hlt
  have hW_open : IsOpen (V ∩ f ⁻¹' {w : F | M < ‖w‖}) := by
    refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
    have hcy : ContinuousAt f y := hfc.continuousAt (hV.mem_nhds hy.1)
    exact Filter.inter_mem (hV.mem_nhds hy.1)
      (hcy.preimage_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds hy.2))
  have hres_pos : 0 < volume.restrict V (V ∩ f ⁻¹' {w : F | M < ‖w‖}) := by
    rw [Measure.restrict_apply hW_open.measurableSet, inter_assoc, inter_comm _ V, ← inter_assoc,
      inter_self]
    exact hW_open.measure_pos volume ⟨x, hx, hMlt⟩
  have hae : ∀ᵐ y ∂(volume.restrict V), ‖f y‖ ≤ M := by
    have h1 := MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := volume.restrict V)
    rw [← MeasureTheory.eLpNorm_exponent_top hfm.aestronglyMeasurable] at h1
    have htop : eLpNorm f ⊤ (volume.restrict V) ≠ ⊤ := hfm.eLpNorm_lt_top.ne
    filter_upwards [h1] with y hy
    have heq : ENNReal.ofReal M = eLpNorm f ⊤ (volume.restrict V) := ENNReal.ofReal_toReal htop
    rw [← heq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hy
    exact hy
  have hmeas_zero : volume.restrict V {y | ¬ ‖f y‖ ≤ M} = 0 := ae_iff.mp hae
  have hsub : V ∩ f ⁻¹' {w : F | M < ‖w‖} ⊆ {y | ¬ ‖f y‖ ≤ M} := fun y hy ↦ not_le.mpr hy.2
  exact hres_pos.ne' (le_antisymm ((measure_mono hsub).trans hmeas_zero.le) bot_le)

private lemma norm_toCoord_one_zero (hd : 2 ≤ d) :
    ‖toCoord hd 1 (0 : CoordinateSpace (d - 1))‖ = 1 := by
  have h := norm_sub_toCoord_zero_tailCoord hd (toCoord hd 1 (0 : CoordinateSpace (d - 1)))
  rw [tailCoord_toCoord hd, firstCoord_toCoord hd] at h
  have h0 : toCoord hd 0 (0 : CoordinateSpace (d - 1)) = 0 := map_zero (coordEquiv hd)
  simpa [h0, abs_one] using h

private lemma norm_tailCoord_le (hd : 2 ≤ d) (x : CoordinateSpace d) :
    ‖tailCoord x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let f : Fin (d - 1) ↪ Fin d := ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun i j h ↦
    Fin.ext (by simp only [Fin.ext_iff] at h; omega)⟩
  calc ∑ i : Fin (d - 1), ‖tailCoord x i‖ ^ 2
      = ∑ i : Fin (d - 1), ‖x (f i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tailCoord_apply hd]
        rfl
    _ = ∑ j ∈ Finset.univ.map f, ‖x j‖ ^ 2 := by rw [Finset.sum_map]
    _ ≤ ∑ j : Fin d, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma norm_toCoord_zero (hd : 2 ≤ d) (w : CoordinateSpace (d - 1)) :
    ‖toCoord hd 0 w‖ = ‖w‖ := by
  have hle : ‖w‖ ≤ ‖toCoord hd 0 w‖ := by
    simpa only [tailCoord_toCoord hd] using norm_tailCoord_le hd (toCoord hd 0 w)
  have hge : ‖toCoord hd 0 w‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr (by omega)
    rw [← Equiv.sum_comp e (fun j ↦ ‖toCoord hd 0 w j‖ ^ 2), Fin.sum_univ_succ]
    have h0 : toCoord hd 0 w (e 0) = 0 := by
      change toCoord hd 0 w ⟨0, by omega⟩ = 0
      rw [← firstCoord_apply hd, firstCoord_toCoord hd]
    rw [h0, norm_zero, sq, mul_zero, zero_add]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : toCoord hd 0 w (e i.succ) = w i := by
      change toCoord hd 0 w ⟨i.1 + 1, by omega⟩ = w i
      rw [← tailCoord_apply hd, tailCoord_toCoord hd]
    rw [hi]
  exact le_antisymm hge hle

private lemma norm_coordEquiv_symm_apply_le (hd : 2 ≤ d) (x : CoordinateSpace d) :
    ‖(coordEquiv hd).symm x‖ ≤ ‖x‖ := by
  change ‖splitCoord hd x‖ ≤ ‖x‖
  rw [splitCoord_eq hd x, Prod.norm_def]
  refine max_le ?_ (norm_tailCoord_le hd x)
  rw [Real.norm_eq_abs, firstCoord_apply hd]
  exact PiLp.norm_apply_le x ⟨0, by omega⟩

private lemma gronwall_flowOf_diff_le {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {V : Set (CoordinateSpace d)} (hVU : V ⊆ U) {Mda : ℝ}
    (hMda : ∀ y ∈ V, ‖fderiv ℝ a y‖ ≤ Mda)
    {x₀M y₀M : (⟨U, hU⟩ : Opens (CoordinateSpace d))} {s₀ : ℝ}
    (hdom_x : ∀ r ∈ uIcc 0 s₀, (r, x₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
        (charOpenVec hU a))
    (hdom_y : ∀ r ∈ uIcc 0 s₀, (r, y₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
        (charOpenVec hU a))
    {ρ : ℝ}
    (hball : ∀ r ∈ uIcc 0 s₀,
      dist (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
          (charOpenVec hU a) r x₀M).1
        (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
          (charOpenVec hU a) r y₀M).1 < ρ ∧
      ball (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
          (charOpenVec hU a) r y₀M).1 ρ ⊆ V) :
    ‖(TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
          (charOpenVec hU a) s₀ x₀M).1 -
        (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
          (charOpenVec hU a) s₀ y₀M).1‖ ≤
      ‖x₀M.1 - y₀M.1‖ * Real.exp (Mda * |s₀|) := by
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
  let γx : ℝ → CoordinateSpace d := fun r ↦
    (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) r x₀M).1
  let γy : ℝ → CoordinateSpace d := fun r ↦
    (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) r y₀M).1
  have hdx_open : IsOpen {r | (r, x₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} :=
    (TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM).preimage
      (continuous_id.prodMk continuous_const)
  have hdy_open : IsOpen {r | (r, y₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} :=
    (TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM).preimage
      (continuous_id.prodMk continuous_const)
  have hγx_d : ∀ r ∈ uIcc 0 s₀, HasDerivAt γx (a (γx r)) r := fun r hr ↦
    hasDerivAt_val_of_isMIntegralCurveOn hU hdx_open
      (TauCeti.isMIntegralCurveOn_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM x₀M)
      (hdom_x r hr)
  have hγy_d : ∀ r ∈ uIcc 0 s₀, HasDerivAt γy (a (γy r)) r := fun r hr ↦
    hasDerivAt_val_of_isMIntegralCurveOn hU hdy_open
      (TauCeti.isMIntegralCurveOn_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM y₀M)
      (hdom_y r hr)
  have ha_lip : ∀ r ∈ uIcc 0 s₀, ‖a (γx r) - a (γy r)‖ ≤ Mda * ‖γx r - γy r‖ := by
    intro r hr
    obtain ⟨hdist, hsub⟩ := hball r hr
    have ha_diff : ∀ w ∈ ball (γy r) ρ, DifferentiableAt ℝ a w := fun w hw ↦
      (ha.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hVU (hsub hw)))
    have ha_bd : ∀ w ∈ ball (γy r) ρ, ‖fderiv ℝ a w‖ ≤ Mda := fun w hw ↦ hMda w (hsub hw)
    exact (convex_ball (γy r) ρ).norm_image_sub_le_of_norm_fderiv_le ha_diff ha_bd
      (mem_ball_self (lt_of_le_of_lt dist_nonneg hdist)) (mem_ball.mpr hdist)
  rcases le_total 0 s₀ with hs₀ | hs₀
  · have hsub : Icc 0 s₀ ⊆ uIcc 0 s₀ := by rw [uIcc_of_le hs₀]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun r ↦ γx r - γy r) (f' := fun r ↦ a (γx r) - a (γy r))
      (δ := ‖x₀M.1 - y₀M.1‖) (K := Mda) (ε := 0)
      (fun r hr ↦ ((hγx_d r (hsub hr)).sub (hγy_d r (hsub hr))).continuousAt.continuousWithinAt)
      (fun r hr ↦ ((hγx_d r (hsub ⟨hr.1, hr.2.le⟩)).sub
        (hγy_d r (hsub ⟨hr.1, hr.2.le⟩))).hasDerivWithinAt)
      (by simp [γx, γy])
      (fun r hr ↦ by simpa using ha_lip r (hsub ⟨hr.1, hr.2.le⟩))
      s₀ ⟨hs₀, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero] at hgr
    rw [abs_of_nonneg hs₀]
    exact hgr
  · have hsub : ∀ τ ∈ Icc 0 (-s₀), -τ ∈ uIcc 0 s₀ := fun τ hτ ↦ by
      rw [uIcc_of_ge hs₀]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun τ ↦ γx (-τ) - γy (-τ)) (f' := fun τ ↦ -(a (γx (-τ)) - a (γy (-τ))))
      (δ := ‖x₀M.1 - y₀M.1‖) (K := Mda) (ε := 0)
      (fun τ hτ ↦ (((hγx_d (-τ) (hsub τ hτ)).sub
        (hγy_d (-τ) (hsub τ hτ))).continuousAt.comp continuousAt_id.neg).continuousWithinAt)
      (fun τ hτ ↦
        ((((hγx_d (-τ) (hsub τ ⟨hτ.1, hτ.2.le⟩)).sub
            (hγy_d (-τ) (hsub τ ⟨hτ.1, hτ.2.le⟩))).scomp τ (hasDerivAt_neg τ)).congr_deriv
          (by simp)).hasDerivWithinAt)
      (by simp [γx, γy])
      (fun τ hτ ↦ by
        rw [norm_neg]
        simpa using ha_lip (-τ) (hsub τ ⟨hτ.1, hτ.2.le⟩))
      (-s₀) ⟨neg_nonneg.mpr hs₀, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero, neg_neg] at hgr
    rw [abs_of_nonpos hs₀]
    exact hgr

/-- **Uniform slab inverse-Jacobian bound** (`C¹` velocity field): if `a ∈ C¹(U)`,
`HasIncomingBound hd a α β`, `Ω_ℓ ⊆ charDomain`, and `‖fderiv ℝ a‖ ∈ L^∞(Φ(Ω_ℓ))` (`ℓ > 0`),
then on every compact time slab `Icc t' T' ⊂ (-ℓ, +∞)` there exists `M_inv > 0` bounding
`(fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ))⁻¹` and `‖fderiv ℝ Φ_eph.symm (Φ(s, ξ))‖`
uniformly in `s ∈ Icc t' T'` and `ξ ∈ ℝ^{d-1}`. -/
theorem exists_inv_fderiv_charFlow_le {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hda_mem : MemLp (fderiv ℝ a) ⊤ (volume.restrict (charFlow hd U a '' omegaTube d ℓ)))
    {t' T' : ℝ} (ht'ℓ : -ℓ < t') (ht'T' : t' ≤ T') :
    let Φ_eph := charPartialHomeomorph hU ha hinc (isOpen_omegaTube ℓ) hΩ
    ∃ M_inv > 0, ∀ s ∈ Icc t' T', ∀ ξ : CoordinateSpace (d - 1),
      (∀ v : CoordinateSpace d,
        ‖v‖ ≤ M_inv * ‖fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) v‖) ∧
      ‖fderiv ℝ Φ_eph.symm (charFlow hd U a (s, ξ))‖ ≤ M_inv := by
  classical
  intro Φ_eph
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha hinc (isOpen_omegaTube ℓ) hΩ
  have hVU : V ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact charFlow_mem hU ha (hΩ hp)
  have hfa_cont : ContinuousOn (fderiv ℝ a) V :=
    (ha.continuousOn_fderiv_of_isOpen hU le_rfl).mono hVU
  obtain ⟨Mda, hMda_nn, hMda⟩ := norm_le_of_continuousOn_memLp_top hV_open hfa_cont hda_mem
  let T_max : ℝ := max (-t') T'
  have hT_max_nn : 0 ≤ T_max := by
    dsimp only [T_max]; linarith [le_max_left (-t') T', le_max_right (-t') T']
  let M_inv : ℝ := (1 / α + 1 + β / α) * Real.exp (Mda * T_max)
  have hM_inv_pos : 0 < M_inv := mul_pos
    (by have := hinc.pos_alpha; have := hinc.pos_beta; positivity) (Real.exp_pos _)
  refine ⟨M_inv, hM_inv_pos, fun s hs ξ ↦ ?_⟩
  have hs_tube : (s, ξ) ∈ omegaTube d ℓ := by rw [mem_omegaTube_iff]; exact ht'ℓ.trans_le hs.1
  have hs_dom : (s, ξ) ∈ charDomain hd U a := hΩ hs_tube
  have h0_tube : ((0 : ℝ), ξ) ∈ omegaTube d ℓ := by rw [mem_omegaTube_iff]; linarith
  have h0_dom : ((0 : ℝ), ξ) ∈ charDomain hd U a := hΩ h0_tube
  have hx0U : toCoord hd 0 ξ ∈ U := toCoord_zero_mem_of_mem_charDomain hs_dom
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
  have hflow_open := TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM
  have hflow_md := TauCeti.contMDiffOn_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) le_rfl hvM
  let x₀M : M := ⟨toCoord hd 0 ξ, hx0U⟩
  let z₀ : CoordinateSpace d := charFlow hd U a (s, ξ)
  have hz₀V : z₀ ∈ V := ⟨(s, ξ), hs_tube, rfl⟩
  have hz₀U : z₀ ∈ U := hVU hz₀V
  let y₀M : M := ⟨z₀, hz₀U⟩
  have hy₀_eq : y₀M = TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      (charOpenVec hU a) s x₀M :=
    Subtype.ext (charFlow_eq_flowOf_val hU ha s hx0U)
  have hs_flow : (s, x₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) :=
    (mem_charDomain_iff_mem_flowDomain hU ha hx0U).mp hs_dom
  have hns_flow : (-s, y₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) := by
    rw [hy₀_eq]
    exact TauCeti.neg_mem_flowDomain_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hs_flow
  let Ψ_inv : CoordinateSpace d → CoordinateSpace d := fun z ↦
    if hz : z ∈ U then
      (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) ⟨z, hz⟩).1
    else z
  have hΨinv_cd : ContDiffAt ℝ 1 Ψ_inv z₀ := by
    have hsub : ContMDiffAt 𝓘(ℝ, CoordinateSpace d) 𝓘(ℝ, CoordinateSpace d) 1
        (fun w : M ↦ (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) (-s) w).1) y₀M :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, CoordinateSpace d)) (U := M)).contMDiffAt.comp y₀M
        ((hflow_md.contMDiffAt (hflow_open.mem_nhds hns_flow)).comp y₀M
          (contMDiffAt_const.prodMk contMDiffAt_id))
    refine (contMDiffAt_iff_contDiffAt.mp (hsub.extend_subtypeVal id)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz₀U] with w hw
    dsimp only [Ψ_inv]
    rw [dite_eq_left hw]
    exact (Subtype.val_injective.extend_apply
      (fun w : M ↦ (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) w).1) id (⟨w, hw⟩ : M)).symm
  have hy_flow : ∀ r ∈ uIcc 0 (-s),
      (r, y₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) ∧
      (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) r y₀M).1 = charFlow hd U a (s + r, ξ) ∧
      s + r ∈ Ioi (-ℓ) := by
    intro r hr
    have hr_int : r ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
        (M := M) (charOpenVec hU a) y₀M :=
      ordConnected_maximalIntegralCurveInterval.uIcc_subset
        (zero_mem_maximalIntegralCurveInterval (M := M) hvM.contMDiffAt)
        (TauCeti.mem_flowDomain.mp hns_flow) hr
    have hr_flow : (r, y₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d))
        (M := M) (charOpenVec hU a) := TauCeti.mem_flowDomain.mpr hr_int
    have hsr_mem : s + r ∈ uIcc 0 s := by
      rcases le_total 0 s with hs0 | hs0
      · rw [uIcc_of_ge (neg_nonpos.mpr hs0)] at hr
        rw [uIcc_of_le hs0]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [uIcc_of_le (neg_nonneg.mpr hs0)] at hr
        rw [uIcc_of_ge hs0]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hsr_tube : s + r ∈ Ioi (-ℓ) := by
      have h0ℓ : (0 : ℝ) ∈ Ioi (-ℓ) := by rw [mem_Ioi]; linarith
      exact ordConnected_Ioi.uIcc_subset h0ℓ (mem_omegaTube_iff.mp hs_tube) hsr_mem
    refine ⟨hr_flow, ?_, hsr_tube⟩
    have hr_flow' : (r, TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) s x₀M) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) :=
      hy₀_eq ▸ hr_flow
    rw [hy₀_eq]
    have hadd := (TauCeti.flowOf_add (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      hvM hs_flow hr_flow').2
    rw [hadd, ← charFlow_eq_flowOf_val hU ha (s + r) hx0U]
  let γ_img : Set (CoordinateSpace d) := (fun r ↦ charFlow hd U a (s + r, ξ)) '' uIcc 0 (-s)
  have hγ_sub : γ_img ⊆ V := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨(s + r, ξ), mem_omegaTube_iff.mpr (hy_flow r hr).2.2, rfl⟩
  have hγ_cont : ContinuousOn (fun r ↦ charFlow hd U a (s + r, ξ)) (uIcc 0 (-s)) := by
    intro r hr
    have hsr_dom : (s + r, ξ) ∈ charDomain hd U a :=
      hΩ (mem_omegaTube_iff.mpr (hy_flow r hr).2.2)
    exact ((hasDerivAt_charFlow hU ha hsr_dom).continuousAt.comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hγ_comp : IsCompact γ_img := isCompact_uIcc.image_of_continuousOn hγ_cont
  have hcov : γ_img ⊆ ⋃ p : {x : CoordinateSpace d // x ∈ V},
      ball p.1 ((Classical.choose (Metric.isOpen_iff.mp hV_open p.1 p.2)) / 2) := by
    intro y hy
    have hyV : y ∈ V := hγ_sub hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hyV⟩, mem_ball_self
      (half_pos (Classical.choose_spec (Metric.isOpen_iff.mp hV_open y hyV)).1)⟩
  obtain ⟨S_cov, hS_cov⟩ := hγ_comp.elim_finite_subcover _ (fun _ ↦ isOpen_ball) hcov
  have hS_ne : S_cov.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have h0 := hS_cov ⟨0, left_mem_uIcc, rfl⟩
    simp [hEmp] at h0
  let rad : {x : CoordinateSpace d // x ∈ V} → ℝ := fun p ↦
    (Classical.choose (Metric.isOpen_iff.mp hV_open p.1 p.2)) / 2
  let ρ : ℝ := S_cov.inf' hS_ne rad
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦
    half_pos (Classical.choose_spec (Metric.isOpen_iff.mp hV_open p.1 p.2)).1
  have hball_V : ∀ r ∈ uIcc 0 (-s), ball (charFlow hd U a (s + r, ξ)) ρ ⊆ V := by
    intro r hr z hz
    obtain ⟨p, hpS, hp_ball⟩ := Set.mem_iUnion₂.mp (hS_cov ⟨r, hr, rfl⟩)
    have hspec := Classical.choose_spec (Metric.isOpen_iff.mp hV_open p.1 p.2)
    have hρ_le : ρ ≤ rad p := Finset.inf'_le rad hpS
    have hz_p : z ∈ ball p.1 (Classical.choose (Metric.isOpen_iff.mp hV_open p.1 p.2)) := by
      rw [mem_ball] at hz hp_ball ⊢
      calc dist z p.1 ≤ dist z (charFlow hd U a (s + r, ξ)) +
              dist (charFlow hd U a (s + r, ξ)) p.1 := dist_triangle _ _ _
        _ < ρ + rad p := add_lt_add hz hp_ball
        _ ≤ rad p + rad p := add_le_add hρ_le le_rfl
        _ = _ := add_halves _
    exact hspec.2 hz_p
  let N_tube : Set (ℝ × M) :=
    {q | q ∈ TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) ∧
      (q.1, y₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) ∧
      dist (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) q.1 q.2).1
        (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) q.1 y₀M).1 < ρ}
  have hN_open : IsOpen N_tube := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq1, hq2, hq3⟩
    let F : ℝ × M → CoordinateSpace d := fun p ↦
      (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) p.1 p.2).1
    have hF_cont : ∀ p ∈ TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a), ContinuousAt F p := fun p hp ↦
      continuous_subtype_val.continuousAt.comp
        (hflow_md.continuousOn.continuousAt (hflow_open.mem_nhds hp))
    have hc1 : ContinuousAt (fun p : ℝ × M ↦ F (p.1, p.2)) q := hF_cont q hq1
    have hc2 : ContinuousAt (fun p : ℝ × M ↦ F (p.1, y₀M)) q :=
      (hF_cont (q.1, y₀M) hq2).comp (g := F) (f := fun p : ℝ × M ↦ (p.1, y₀M))
        (continuous_fst.prodMk continuous_const).continuousAt
    have hcd : ContinuousAt (fun p : ℝ × M ↦ dist (F (p.1, p.2)) (F (p.1, y₀M))) q :=
      hc1.dist hc2
    exact Filter.inter_mem (hflow_open.mem_nhds hq1)
      (Filter.inter_mem
        ((continuous_fst.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hflow_open.mem_nhds hq2))
        (hcd.preimage_mem_nhds (Iio_mem_nhds hq3)))
  have hN_sub : uIcc 0 (-s) ×ˢ {y₀M} ⊆ N_tube := by
    rintro ⟨r, w⟩ ⟨hr, rfl⟩
    exact ⟨(hy_flow r hr).1, (hy_flow r hr).1, by simpa using hρ_pos⟩
  obtain ⟨U_r, W_z, _, hW_open, hUr_sub, hy₀W, hUW_sub⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hN_open hN_sub
  have hW_img_open : IsOpen (Subtype.val '' W_z) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap W_z hW_open
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hW_img_open z₀
    ⟨y₀M, hy₀W (mem_singleton y₀M), rfl⟩
  have hΨinv_lip : ∀ᶠ z in 𝓝 z₀,
      ‖Ψ_inv z - Ψ_inv z₀‖ ≤ Real.exp (Mda * T_max) * ‖z - z₀‖ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ₁_pos] with z hz
    obtain ⟨zM, hzM_W, hzM_val⟩ := hδ₁_ball hz
    have hzU : z ∈ U := by rw [← hzM_val]; exact zM.2
    have hgr := gronwall_flowOf_diff_le hU ha hVU hMda (x₀M := zM) (y₀M := y₀M) (s₀ := -s)
      (fun r hr ↦ (hUW_sub ⟨hUr_sub hr, hzM_W⟩).1)
      (fun r hr ↦ (hy_flow r hr).1)
      (fun r hr ↦ by
        have hq : (r, zM) ∈ N_tube := hUW_sub ⟨hUr_sub hr, hzM_W⟩
        dsimp only [N_tube] at hq
        refine ⟨hq.2.2, ?_⟩
        rw [(hy_flow r hr).2.1]
        exact hball_V r hr)
    have hL : Ψ_inv z = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) zM).1 := by
      dsimp only [Ψ_inv]
      rw [dite_eq_left hzU]
      congr 2; exact Subtype.ext hzM_val.symm
    have hR : Ψ_inv z₀ = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) y₀M).1 := by
      dsimp only [Ψ_inv]
      rw [dite_eq_left hz₀U]
    have hs_abs : |(-s)| ≤ T_max := by
      rw [abs_neg, abs_le]
      exact ⟨by linarith [hs.1, le_max_left (-t') T'], hs.2.trans (le_max_right (-t') T')⟩
    rw [hL, hR, ← hzM_val]
    calc ‖(TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
            (charOpenVec hU a) (-s) zM).1 -
          (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
            (charOpenVec hU a) (-s) y₀M).1‖
        ≤ ‖zM.1 - y₀M.1‖ * Real.exp (Mda * |-s|) := hgr
      _ ≤ ‖zM.1 - y₀M.1‖ * Real.exp (Mda * T_max) := by gcongr
      _ = Real.exp (Mda * T_max) * ‖zM.1 - z₀‖ := by ring
  have hΨinv_norm : ‖fderiv ℝ Ψ_inv z₀‖ ≤ Real.exp (Mda * T_max) :=
    norm_fderiv_le_of_lip' ℝ (Real.exp_pos _).le hΨinv_lip
  have ha' : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U := by simpa using ha
  have hφ_diff : DifferentiableAt ℝ (charFlowCoord hd U a) (toCoord hd s ξ) :=
    (charFlowCoord_contDiffAt hU ha' hs_dom).differentiableAt one_ne_zero
  have hcomp_deriv : HasFDerivAt (Ψ_inv ∘ charFlowCoord hd U a)
      ((fderiv ℝ Ψ_inv z₀).comp (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)))
      (toCoord hd s ξ) := by
    have h1 : HasFDerivAt Ψ_inv (fderiv ℝ Ψ_inv z₀) (charFlowCoord hd U a (toCoord hd s ξ)) := by
      rw [charFlowCoord_toCoord]; exact (hΨinv_cd.differentiableAt one_ne_zero).hasFDerivAt
    exact h1.comp (toCoord hd s ξ) hφ_diff.hasFDerivAt
  have hcomp_val : ∀ (τ : ℝ) (η : CoordinateSpace (d - 1)),
      (τ, η) ∈ charDomain hd U a →
      charFlow hd U a (τ, η) ∈ (Subtype.val '' W_z) →
      Ψ_inv (charFlowCoord hd U a (toCoord hd τ η)) = charFlow hd U a (τ - s, η) := by
    intro τ η hdom hW
    obtain ⟨wM, hwM_W, hwM_val⟩ := hW
    have hτU : charFlow hd U a (τ, η) ∈ U := charFlow_mem hU ha hdom
    have hxηU : toCoord hd 0 η ∈ U := toCoord_zero_mem_of_mem_charDomain hdom
    let xηM : M := ⟨toCoord hd 0 η, hxηU⟩
    have hτ_flow : (τ, xηM) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) :=
      (mem_charDomain_iff_mem_flowDomain hU ha hxηU).mp hdom
    have hns_w : (-s, wM) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) :=
      (hUW_sub ⟨hUr_sub right_mem_uIcc, hwM_W⟩).1
    have hwM_eq : wM = TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) τ xηM := Subtype.ext <| by
      rw [hwM_val, charFlow_eq_flowOf_val hU ha τ hxηU]
    rw [hwM_eq] at hns_w
    have hadd := (TauCeti.flowOf_add (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      hvM hτ_flow hns_w).2
    rw [charFlowCoord_toCoord]
    dsimp only [Ψ_inv]
    rw [dite_eq_left hτU]
    have hsub_eq : (⟨charFlow hd U a (τ, η), hτU⟩ : M) =
        TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) τ xηM :=
      Subtype.ext (charFlow_eq_flowOf_val hU ha τ hxηU)
    rw [hsub_eq, hadd, sub_eq_add_neg, ← charFlow_eq_flowOf_val hU ha (τ + -s) hxηU]
  have hcomp_e0 : fderiv ℝ Ψ_inv z₀ (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)
      (toCoord hd 1 (0 : CoordinateSpace (d - 1)))) = a (toCoord hd 0 ξ) := by
    let e₀ := toCoord hd 1 (0 : CoordinateSpace (d - 1))
    have hnear : (fun r : ℝ ↦ Ψ_inv (charFlowCoord hd U a (toCoord hd s ξ + r • e₀))) =ᶠ[𝓝 0]
        fun r ↦ charFlow hd U a (r, ξ) := by
      have hdom_r : {r : ℝ | (s + r, ξ) ∈ charDomain hd U a} ∈ 𝓝 (0 : ℝ) :=
        ((continuous_const.add continuous_id).prodMk
          continuous_const).continuousAt.preimage_mem_nhds
          ((isOpen_charDomain hd hU ha).mem_nhds (by simpa using hs_dom))
      have hW_r : {r : ℝ | charFlow hd U a (s + r, ξ) ∈ Subtype.val '' W_z} ∈ 𝓝 (0 : ℝ) :=
        ((hasDerivAt_charFlow hU ha hs_dom).continuousAt.comp_of_eq
          (continuousAt_const.add continuousAt_id) (add_zero s)).preimage_mem_nhds
          (hW_img_open.mem_nhds ⟨y₀M, hy₀W (mem_singleton y₀M), by simp [y₀M, z₀]⟩)
      filter_upwards [hdom_r, hW_r] with r hr_dom hr_W
      rw [toCoord_add_smul_one_zero hd s r ξ, hcomp_val (s + r) ξ hr_dom hr_W, add_sub_cancel_left]
    have hlin : HasDerivAt (fun r : ℝ ↦ toCoord hd s ξ + r • e₀) e₀ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add (toCoord hd s ξ)
    have hcomp_deriv' : HasFDerivAt (Ψ_inv ∘ charFlowCoord hd U a)
        ((fderiv ℝ Ψ_inv z₀).comp (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)))
        (toCoord hd s ξ + (0 : ℝ) • e₀) := by simpa using hcomp_deriv
    have hd1 := hcomp_deriv'.comp_hasDerivAt (0 : ℝ) hlin
    have hd2 : HasDerivAt (fun r ↦ charFlow hd U a (r, ξ)) (a (toCoord hd 0 ξ)) (0 : ℝ) := by
      simpa [charFlow_zero] using hasDerivAt_charFlow hU ha h0_dom
    exact (hd1.congr_of_eventuallyEq hnear.symm).unique hd2
  have hcomp_tail : ∀ w : CoordinateSpace (d - 1),
      fderiv ℝ Ψ_inv z₀ (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) (toCoord hd 0 w)) =
        toCoord hd 0 w := by
    intro w
    have hnear :
        (fun r : ℝ ↦ Ψ_inv (charFlowCoord hd U a (toCoord hd s ξ + r • toCoord hd 0 w))) =ᶠ[𝓝 0]
          fun r ↦ toCoord hd 0 ξ + r • toCoord hd 0 w := by
      have hdom_r : {r : ℝ | (s, ξ + r • w) ∈ charDomain hd U a} ∈ 𝓝 (0 : ℝ) :=
        (continuous_const.prodMk (continuous_const.add
          (continuous_id.smul continuous_const))).continuousAt.preimage_mem_nhds
          ((isOpen_charDomain hd hU ha).mem_nhds (by simpa using hs_dom))
      have hflow_cont : ContinuousAt (fun r : ℝ ↦ charFlow hd U a (s, ξ + r • w)) 0 := by
        have hcd := (contDiffOn_charFlow hd hU ha').contDiffAt
          ((isOpen_charDomain hd hU ha).mem_nhds hs_dom)
        exact hcd.continuousAt.comp_of_eq
          (continuousAt_const.prodMk (continuousAt_const.add
            (continuousAt_id.smul continuousAt_const))) (by simp)
      have hW_r : {r : ℝ | charFlow hd U a (s, ξ + r • w) ∈ Subtype.val '' W_z} ∈ 𝓝 (0 : ℝ) :=
        hflow_cont.preimage_mem_nhds
          (hW_img_open.mem_nhds ⟨y₀M, hy₀W (mem_singleton y₀M), by simp [y₀M, z₀]⟩)
      filter_upwards [hdom_r, hW_r] with r hr_dom hr_W
      have hsum : toCoord hd s ξ + r • toCoord hd 0 w = toCoord hd s (ξ + r • w) := by
        simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          mul_zero, add_zero]
      have hsum0 : toCoord hd 0 ξ + r • toCoord hd 0 w = toCoord hd 0 (ξ + r • w) := by
        simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          mul_zero, add_zero]
      rw [hsum, hcomp_val s (ξ + r • w) hr_dom hr_W, sub_self, charFlow_zero, hsum0]
    have hlin1 : HasDerivAt (fun r : ℝ ↦ toCoord hd s ξ + r • toCoord hd 0 w)
        (toCoord hd 0 w) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (toCoord hd 0 w)).const_add (toCoord hd s ξ)
    have hlin2 : HasDerivAt (fun r : ℝ ↦ toCoord hd 0 ξ + r • toCoord hd 0 w)
        (toCoord hd 0 w) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (toCoord hd 0 w)).const_add (toCoord hd 0 ξ)
    have hcomp_deriv' : HasFDerivAt (Ψ_inv ∘ charFlowCoord hd U a)
        ((fderiv ℝ Ψ_inv z₀).comp (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)))
        (toCoord hd s ξ + (0 : ℝ) • toCoord hd 0 w) := by simpa using hcomp_deriv
    exact ((hcomp_deriv'.comp_hasDerivAt (0 : ℝ) hlin1).congr_of_eventuallyEq hnear.symm).unique
      hlin2
  have hvec_bound : ∀ v : CoordinateSpace d,
      ‖v‖ ≤ M_inv * ‖fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) v‖ := by
    intro v
    let u := fderiv ℝ Ψ_inv z₀ (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) v)
    have hv_split : v = firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
        toCoord hd 0 (tailCoord v) := by
      have h1 : firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
          toCoord hd 0 (tailCoord v) = toCoord hd (firstCoord v) (tailCoord v) := by
        simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          mul_one, smul_zero, add_zero, zero_add]
      rw [h1, toCoord_firstCoord_tailCoord]
    have hu_eq : u = firstCoord v • a (toCoord hd 0 ξ) + toCoord hd 0 (tailCoord v) := by
      dsimp only [u]
      conv_lhs => rw [hv_split, map_add, map_smul, map_add, map_smul, hcomp_e0, hcomp_tail]
    have ha₁_pos : 0 < firstCoord (a (toCoord hd 0 ξ)) := hinc.firstCoord_pos ξ
    have hu_fc : firstCoord u = firstCoord v * firstCoord (a (toCoord hd 0 ξ)) := by
      rw [hu_eq, firstCoord_apply hd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ← firstCoord_apply hd, ← firstCoord_apply hd, firstCoord_toCoord hd, add_zero]
    have hv_fc_eq : firstCoord v = firstCoord u / firstCoord (a (toCoord hd 0 ξ)) :=
      (eq_div_iff ha₁_pos.ne').mpr hu_fc.symm
    have hu_tc : tailCoord u = firstCoord v • tailCoord (a (toCoord hd 0 ξ)) + tailCoord v := by
      ext i
      rw [hu_eq, tailCoord_apply hd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ← tailCoord_apply hd, ← tailCoord_apply hd, tailCoord_toCoord hd]
      rfl
    have hv_tc_eq : tailCoord v = tailCoord u - firstCoord v • tailCoord (a (toCoord hd 0 ξ)) := by
      rw [hu_tc, add_sub_cancel_left]
    have hfc_u_le : |firstCoord u| ≤ ‖u‖ := by
      rw [firstCoord_apply hd]; exact PiLp.norm_apply_le u ⟨0, by omega⟩
    have hv_fc_le : |firstCoord v| ≤ ‖u‖ / α := by
      rw [hv_fc_eq, abs_div, abs_of_pos ha₁_pos]
      exact div_le_div₀ (norm_nonneg u) hfc_u_le hinc.pos_alpha (hinc.alpha_le_firstCoord ξ)
    have hv_tc_le : ‖tailCoord v‖ ≤ ‖u‖ + (‖u‖ / α) * β := by
      rw [hv_tc_eq]
      calc ‖tailCoord u - firstCoord v • tailCoord (a (toCoord hd 0 ξ))‖
          ≤ ‖tailCoord u‖ + ‖firstCoord v • tailCoord (a (toCoord hd 0 ξ))‖ := norm_sub_le _ _
        _ = ‖tailCoord u‖ + |firstCoord v| * ‖tailCoord (a (toCoord hd 0 ξ))‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖u‖ + (‖u‖ / α) * β := add_le_add (norm_tailCoord_le hd u)
            (mul_le_mul hv_fc_le ((norm_tailCoord_le hd _).trans (hinc.norm_le ξ))
              (norm_nonneg _) (div_nonneg (norm_nonneg _) hinc.pos_alpha.le))
    have hv_norm : ‖v‖ ≤ (1 / α + 1 + β / α) * ‖u‖ := by
      calc ‖v‖ = ‖firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
              toCoord hd 0 (tailCoord v)‖ := by conv_lhs => rw [hv_split]
        _ ≤ ‖firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1))‖ +
              ‖toCoord hd 0 (tailCoord v)‖ := norm_add_le _ _
        _ = |firstCoord v| * 1 + ‖tailCoord v‖ := by
            rw [norm_smul, Real.norm_eq_abs, norm_toCoord_one_zero hd, norm_toCoord_zero hd]
        _ ≤ (‖u‖ / α) * 1 + (‖u‖ + (‖u‖ / α) * β) := add_le_add
            (mul_le_mul_of_nonneg_right hv_fc_le zero_le_one) hv_tc_le
        _ = (1 / α + 1 + β / α) * ‖u‖ := by ring
    have hu_norm : ‖u‖ ≤ Real.exp (Mda * T_max) *
        ‖fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) v‖ :=
      ((fderiv ℝ Ψ_inv z₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hΨinv_norm (norm_nonneg _))
    calc ‖v‖ ≤ (1 / α + 1 + β / α) * ‖u‖ := hv_norm
      _ ≤ (1 / α + 1 + β / α) * (Real.exp (Mda * T_max) *
            ‖fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) v‖) :=
          mul_le_mul_of_nonneg_left hu_norm
            (by have := hinc.pos_alpha; have := hinc.pos_beta; positivity)
      _ = M_inv * ‖fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) v‖ := by ring
  refine ⟨hvec_bound, ?_⟩
  obtain ⟨e, he⟩ := isInvertible_fderiv_charFlowCoord hU ha hinc hs_dom
  let e_full : (ℝ × CoordinateSpace (d - 1)) ≃L[ℝ] CoordinateSpace d := (coordEquiv hd).trans e
  have heq : charFlow hd U a = charFlowCoord hd U a ∘ coordEquiv hd := by
    funext q; simp only [Function.comp_apply, charFlowCoord_def, splitCoord_def,
      ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_fderiv : HasFDerivAt Φ_eph
      (e_full : (ℝ × CoordinateSpace (d - 1)) →L[ℝ] CoordinateSpace d) (s, ξ) := by
    have hcomp_fd : HasFDerivAt (charFlow hd U a)
        (e_full : (ℝ × CoordinateSpace (d - 1)) →L[ℝ] CoordinateSpace d) (s, ξ) := by
      rw [heq]
      have h1 : HasFDerivAt (charFlowCoord hd U a)
          (e : CoordinateSpace d →L[ℝ] CoordinateSpace d) (coordEquiv hd (s, ξ)) := by
        change HasFDerivAt (charFlowCoord hd U a) (e : _ →L[ℝ] _) (toCoord hd s ξ)
        rw [he]
        exact hφ_diff.hasFDerivAt
      exact h1.comp (s, ξ) (coordEquiv hd).hasFDerivAt
    refine hcomp_fd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_omegaTube ℓ).mem_nhds hs_tube] with p _
    exact charPartialHomeomorph_apply hU ha hinc (isOpen_omegaTube ℓ) hΩ p
  have hsymm_cont : ContinuousAt Φ_eph.symm z₀ :=
    Φ_eph.continuousOn_symm.continuousAt (Φ_eph.open_target.mem_nhds hz₀V)
  have hsymm_at : Φ_eph.symm z₀ = (s, ξ) := Φ_eph.left_inv hs_tube
  have hright_inv : ∀ᶠ y in 𝓝 z₀, Φ_eph (Φ_eph.symm y) = y :=
    Filter.eventually_of_mem (Φ_eph.open_target.mem_nhds hz₀V) fun y hy ↦ Φ_eph.right_inv hy
  have hΦ_symm_fd : HasFDerivAt Φ_eph.symm
      (e_full.symm : CoordinateSpace d →L[ℝ] ℝ × CoordinateSpace (d - 1)) z₀ :=
    HasFDerivAt.of_local_left_inverse hsymm_cont (hsymm_at ▸ hΦ_fderiv) hright_inv
  rw [hΦ_symm_fd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hM_inv_pos.le fun w ↦ ?_
  have hle1 : ‖(e_full.symm : CoordinateSpace d →L[ℝ] ℝ × CoordinateSpace (d - 1)) w‖ ≤
      ‖e.symm w‖ := norm_coordEquiv_symm_apply_le hd (e.symm w)
  have hle2 : ‖e.symm w‖ ≤ M_inv * ‖w‖ := by
    have hv := hvec_bound (e.symm w)
    have hew : fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) (e.symm w) = w := by
      rw [← he]; exact e.apply_symm_apply w
    rwa [hew] at hv
  exact hle1.trans hle2

end SlabInverseJacobian

end Papers.arxiv_2511_08774
