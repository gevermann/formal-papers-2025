module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_07453.BilayerProblem

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Nondimensionalization Equivalence for the Bilayer CDRS System

Proves the full equivalence between the dimensional 2D bilayer CDRS problem
(`\eqref{Ec_Parab}`–`\eqref{Cond_Inicial}`) and its dimensionless formulation
(`\eqref{Aux0}`–`\eqref{Par_nuevos}`).

## Main declarations

* `Papers.arxiv_2511_07453.isDimlessBilayerSolution_iff`: full equivalence theorem linking
  `IsDimlessBilayerSolution` and `IsBilayerCDRSSolution` under `α = κ / (ρ * C)` and `T_r ≠ 0`.

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 3 (`\label{Aux0}`–`\label{Par_nuevos}`).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter InnerProductSpace Laplacian Set TopologicalSpace
open scoped Gradient RealInnerProductSpace

/-! ### 1. Scaling Calculus Helpers -/

private theorem smul_mem_openBox_iff {c xL xR w : ℝ} (hc : 0 < c)
    (pBar : EuclideanSpace ℝ (Fin 2)) :
    c • pBar ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, w] ↔
      pBar ∈ TauCeti.PDE.openBox ![xL / c, 0] ![xR / c, w / c] := by
  simp only [TauCeti.PDE.mem_openBox_iff, Fin.forall_fin_two, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨(div_lt_iff₀' hc).mpr h1, (lt_div_iff₀' hc).mpr h2⟩,
      ⟨pos_of_mul_pos_right h3 hc.le, (lt_div_iff₀' hc).mpr h4⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨(div_lt_iff₀' hc).mp h1, (lt_div_iff₀' hc).mp h2⟩,
      ⟨mul_pos hc h3, (lt_div_iff₀' hc).mp h4⟩⟩

private theorem laplacian_comp_smul_div_const {c r : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (c • q)) :
    Δ (fun z ↦ f (c • z) / r) q = (c ^ 2 / r) * Δ f (c • q) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hfc : ContDiffAt ℝ 2 (fun z ↦ f (c • z)) q := hf.comp q L.contDiff.contDiffAt
  have h1 : (fun z ↦ f (c • z) / r) = (1 / r) • (fun z ↦ f (c • z)) := by
    ext z; simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [h1, laplacian_smul (1 / r) hfc, TauCeti.laplacian_comp_smul_right c f]
  simp only [smul_eq_mul]
  ring

private theorem gradient_comp_smul_div_const {c r : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (c • q)) :
    ∇ (fun z ↦ f (c • z) / r) q = (c / r) • ∇ f (c • q) := by
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c • z)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q :=
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ f (c • z))
      ((fderiv ℝ f (c • q)).comp (c • ContinuousLinearMap.id ℝ _)) q :=
    hf.hasFDerivAt.comp q hlin
  have hdiv : HasFDerivAt (fun z ↦ f (c • z) / r)
      ((1 / r) • ((fderiv ℝ f (c • q)).comp (c • ContinuousLinearMap.id ℝ _))) q := by
    simpa [div_eq_mul_inv, mul_comm] using hcomp.const_mul (1 / r)
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, hdiv.fderiv, map_smul, toDual_gradient]
  ext i
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem deriv_comp_mul_div_const {a r : ℝ} (f : ℝ → ℝ) (tau : ℝ) :
    deriv (fun s ↦ f (a * s) / r) tau = (a / r) * deriv f (a * tau) := by
  have h1 : (fun s ↦ f (a * s) / r) = fun s ↦ r⁻¹ * f (a * s) := by
    ext s; ring
  rw [h1, deriv_const_mul_field]
  change r⁻¹ * deriv (fun s ↦ f (a * s)) tau = (a / r) * deriv f (a * tau)
  rw [deriv_comp_mul_left a f tau]
  ring

private theorem differentiableWithinAt_Icc_scale_iff {c r a b x : ℝ} (hc : 0 < c) (hr : r ≠ 0)
    (f : ℝ → ℝ) :
    DifferentiableWithinAt ℝ (fun ξ ↦ f (c * ξ) / r) (Set.Icc (a / c) (b / c)) (x / c) ↔
      DifferentiableWithinAt ℝ f (Set.Icc a b) x := by
  constructor
  · intro hg
    have hmap : Set.MapsTo (fun z : ℝ ↦ z / c) (Set.Icc a b) (Set.Icc (a / c) (b / c)) :=
      fun z hz ↦ ⟨div_le_div_of_nonneg_right hz.1 hc.le, div_le_div_of_nonneg_right hz.2 hc.le⟩
    have hcomp := (hg.comp x (differentiableWithinAt_id.div_const c) hmap).const_mul r
    refine hcomp.congr (fun z _ ↦ ?_) ?_
    · dsimp only [Function.comp_apply]
      rw [mul_div_cancel₀ z hc.ne', mul_div_cancel₀ _ hr]
    · dsimp only [Function.comp_apply]
      rw [mul_div_cancel₀ x hc.ne', mul_div_cancel₀ _ hr]
  · intro hf
    have hmap : Set.MapsTo (fun ξ : ℝ ↦ c * ξ) (Set.Icc (a / c) (b / c)) (Set.Icc a b) :=
      fun ξ hξ ↦ ⟨(div_le_iff₀' hc).mp hξ.1, (le_div_iff₀' hc).mp hξ.2⟩
    have hfc : DifferentiableWithinAt ℝ f (Set.Icc a b) (c * (x / c)) := by
      rwa [mul_div_cancel₀ x hc.ne']
    exact (hfc.comp (x / c) (differentiableWithinAt_id.const_mul c) hmap).div_const r

private theorem derivWithin_Icc_scale {c r a b x : ℝ} (hc : 0 < c) (hab : a < b)
    (hx : x ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : DifferentiableWithinAt ℝ f (Set.Icc a b) x) :
    derivWithin (fun ξ ↦ f (c * ξ) / r) (Set.Icc (a / c) (b / c)) (x / c) =
      (c / r) * derivWithin f (Set.Icc a b) x := by
  have habc : a / c < b / c := div_lt_div_of_pos_right hab hc
  have hxc : x / c ∈ Set.Icc (a / c) (b / c) :=
    ⟨div_le_div_of_nonneg_right hx.1 hc.le, div_le_div_of_nonneg_right hx.2 hc.le⟩
  have hmap : Set.MapsTo (fun ξ : ℝ ↦ c * ξ) (Set.Icc (a / c) (b / c)) (Set.Icc a b) :=
    fun ξ hξ ↦ ⟨(div_le_iff₀' hc).mp hξ.1, (le_div_iff₀' hc).mp hξ.2⟩
  have hdf : HasDerivWithinAt f (derivWithin f (Set.Icc a b) x) (Set.Icc a b) x :=
    hf.hasDerivWithinAt
  have hdphi : HasDerivWithinAt (fun ξ ↦ c * ξ) c (Set.Icc (a / c) (b / c)) (x / c) := by
    simpa using (hasDerivAt_id (x / c)).const_mul c |>.hasDerivWithinAt
  have hdf' : HasDerivWithinAt f (derivWithin f (Set.Icc a b) x) (Set.Icc a b) (c * (x / c)) := by
    rwa [mul_div_cancel₀ x hc.ne']
  have hcomp := (hdf'.comp (x / c) hdphi hmap).div_const r
  change HasDerivWithinAt (fun ξ ↦ f (c * ξ) / r)
      (derivWithin f (Set.Icc a b) x * c / r) (Set.Icc (a / c) (b / c)) (x / c) at hcomp
  rw [hcomp.derivWithin (uniqueDiffOn_Icc habc (x / c) hxc)]
  ring

private theorem contDiffOn_comp_smul_div_const {c r : ℝ} (hc : 0 < c) (hr : r ≠ 0)
    {s : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    ContDiffOn ℝ 2 (fun q ↦ f (c • q) / r) ((fun q ↦ c • q) ⁻¹' s) ↔ ContDiffOn ℝ 2 f s := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let Linv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  constructor
  · intro hg
    have hmap : Set.MapsTo Linv s ((fun q ↦ c • q) ⁻¹' s) := fun p hp ↦ by
      change c • Linv p ∈ s
      simpa [Linv, smul_smul, mul_inv_cancel₀ hc.ne'] using hp
    have hcomp : ContDiffOn ℝ 2 (fun p ↦ r * (f (c • Linv p) / r)) s :=
      (hg.comp Linv.contDiff.contDiffOn hmap).const_smul r
    refine hcomp.congr fun p _ ↦ ?_
    simp only [Linv, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
    field_simp [hr]
  · intro hf
    have hmap : Set.MapsTo L ((fun q ↦ c • q) ⁻¹' s) s := fun _ hq ↦ hq
    exact (hf.comp L.contDiff.contDiffOn hmap).div_const r

private theorem contDiffOn_Ioi_scale_iff {a r : ℝ} (ha : 0 < a) (hr : r ≠ 0) (f : ℝ → ℝ) :
    ContDiffOn ℝ 1 (fun s ↦ f (a * s) / r) (Set.Ioi 0) ↔ ContDiffOn ℝ 1 f (Set.Ioi 0) := by
  constructor
  · intro hg
    have hmap : Set.MapsTo (fun s : ℝ ↦ s / a) (Set.Ioi 0) (Set.Ioi 0) :=
      fun _ hs ↦ div_pos hs ha
    have hdiv : ContDiffOn ℝ 1 (fun s : ℝ ↦ s / a) (Set.Ioi 0) :=
      contDiffOn_id.div_const a
    have hcomp := (hg.comp hdiv hmap).const_smul r
    refine hcomp.congr fun s _ ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul]
    rw [mul_div_cancel₀ s ha.ne', mul_div_cancel₀ _ hr]
  · intro hf
    have hmap : Set.MapsTo (fun s : ℝ ↦ a * s) (Set.Ioi 0) (Set.Ioi 0) :=
      fun _ hs ↦ mul_pos ha hs
    have hmul : ContDiffOn ℝ 1 (fun s : ℝ ↦ a * s) (Set.Ioi 0) :=
      contDiffOn_const.mul contDiffOn_id
    exact (hf.comp hmul hmap).div_const r

private theorem isRegularLayerField_dimless_iff (g : BilayerGeometry) (L2 : ThermalLayer)
    {Tr : ℝ} (hTr : Tr ≠ 0) {xL xR : ℝ}
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsRegularLayerField (xL / g.x2) (xR / g.x2) (g.w / g.x2) (dimlessField g L2 Tr T) ↔
      IsRegularLayerField xL xR g.w T := by
  have hx2 : 0 < g.x2 := g.x2_pos
  have ha2 : 0 < g.x2 ^ 2 / L2.alpha := div_pos (sq_pos_of_pos hx2) L2.alpha_pos
  have hbox : ((fun q : EuclideanSpace ℝ (Fin 2) ↦ g.x2 • q) ⁻¹'
      (TauCeti.PDE.openBox ![xL, 0] ![xR, g.w] : Set (EuclideanSpace ℝ (Fin 2)))) =
      (TauCeti.PDE.openBox ![xL / g.x2, 0] ![xR / g.x2, g.w / g.x2] :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    ext q
    change g.x2 • q ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, g.w] ↔ _
    exact smul_mem_openBox_iff hx2 q
  rw [isRegularLayerField_iff, isRegularLayerField_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun t ht ↦ ?_, fun p hp ↦ ?_, fun y hy t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · have ht' : 0 < t / (g.x2 ^ 2 / L2.alpha) := div_pos ht ha2
      have h1t := h1 _ ht'
      rw [← hbox] at h1t
      have hcd := (contDiffOn_comp_smul_div_const hx2 hTr
        (s := (TauCeti.PDE.openBox ![xL, 0] ![xR, g.w] : Set (EuclideanSpace ℝ (Fin 2))))
        (f := fun q ↦ T (q, t))).mp
      have heq : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t ha2.ne'
      refine hcd (h1t.congr fun q _ ↦ ?_)
      change T (g.x2 • q, t) / Tr =
        T (g.x2 • q, g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha))) / Tr
      rw [heq]
    · have hp' : (g.x2⁻¹ • p) ∈ TauCeti.PDE.openBox ![xL / g.x2, 0] ![xR / g.x2, g.w / g.x2] := by
        change (g.x2⁻¹ • p) ∈ (TauCeti.PDE.openBox ![xL / g.x2, 0] ![xR / g.x2, g.w / g.x2] :
          Set (EuclideanSpace ℝ (Fin 2)))
        rw [← hbox]
        change g.x2 • (g.x2⁻¹ • p) ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, g.w]
        rwa [smul_smul, mul_inv_cancel₀ hx2.ne', one_smul]
      have h2p := h2 _ hp'
      simp only [dimlessField_apply, smul_smul, mul_inv_cancel₀ hx2.ne', one_smul] at h2p
      exact (contDiffOn_Ioi_scale_iff ha2 hTr (fun s ↦ T (p, s))).mp h2p
    · have hy' : y / g.x2 ∈ Set.Ioo 0 (g.w / g.x2) :=
        ⟨div_pos hy.1 hx2, div_lt_div_of_pos_right hy.2 hx2⟩
      obtain ⟨h3L, h3R⟩ := h3 (y / g.x2) hy' (t / (g.x2 ^ 2 / L2.alpha)) (div_pos ht ha2)
      have heq_t : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t ha2.ne'
      have heq_y : g.x2 * (y / g.x2) = y := mul_div_cancel₀ y hx2.ne'
      have hfn :
          (fun ξ ↦ dimlessField g L2 Tr T (pt ξ (y / g.x2), t / (g.x2 ^ 2 / L2.alpha))) =
            fun ξ ↦ T (pt (g.x2 * ξ) y, t) / Tr := by
        ext ξ; simp [heq_t, heq_y]
      rw [hfn] at h3L h3R
      exact ⟨(differentiableWithinAt_Icc_scale_iff hx2 hTr _).mp h3L,
        (differentiableWithinAt_Icc_scale_iff hx2 hTr _).mp h3R⟩
    · have hx' : x / g.x2 ∈ Set.Ioo (xL / g.x2) (xR / g.x2) :=
        ⟨div_lt_div_of_pos_right hx.1 hx2, div_lt_div_of_pos_right hx.2 hx2⟩
      obtain ⟨h40, h4w⟩ := h4 (x / g.x2) hx' (t / (g.x2 ^ 2 / L2.alpha)) (div_pos ht ha2)
      have heq_t : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t ha2.ne'
      have heq_x : g.x2 * (x / g.x2) = x := mul_div_cancel₀ x hx2.ne'
      have hfn :
          (fun η ↦ dimlessField g L2 Tr T (pt (x / g.x2) η, t / (g.x2 ^ 2 / L2.alpha))) =
            fun η ↦ T (pt x (g.x2 * η), t) / Tr := by
        ext η; simp [heq_t, heq_x]
      rw [hfn] at h40
      rw [hfn] at h4w
      exact ⟨(differentiableWithinAt_Icc_scale_iff hx2 hTr _).mp (by simpa using h40),
        (differentiableWithinAt_Icc_scale_iff hx2 hTr _).mp (by simpa [zero_div] using h4w)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun tau htau ↦ ?_, fun pBar hpBar ↦ ?_, fun yBar hyBar tau htau ↦ ?_,
      fun xBar hxBar tau htau ↦ ?_⟩
    · have h1t := h1 (g.x2 ^ 2 / L2.alpha * tau) (mul_pos ha2 htau)
      rw [← hbox]
      exact (contDiffOn_comp_smul_div_const hx2 hTr
        (s := (TauCeti.PDE.openBox ![xL, 0] ![xR, g.w] : Set (EuclideanSpace ℝ (Fin 2))))
        (f := fun q ↦ T (q, g.x2 ^ 2 / L2.alpha * tau))).mpr h1t
    · have hp : g.x2 • pBar ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, g.w] := by
        rwa [smul_mem_openBox_iff hx2]
      exact (contDiffOn_Ioi_scale_iff ha2 hTr (fun s ↦ T (g.x2 • pBar, s))).mpr (h2 _ hp)
    · have hy : g.x2 * yBar ∈ Set.Ioo 0 g.w :=
        ⟨mul_pos hx2 hyBar.1, (lt_div_iff₀' hx2).mp hyBar.2⟩
      obtain ⟨h3L, h3R⟩ := h3 (g.x2 * yBar) hy (g.x2 ^ 2 / L2.alpha * tau) (mul_pos ha2 htau)
      have hL := (differentiableWithinAt_Icc_scale_iff hx2 hTr
        (fun ξ ↦ T (pt ξ (g.x2 * yBar), g.x2 ^ 2 / L2.alpha * tau))).mpr h3L
      have hR := (differentiableWithinAt_Icc_scale_iff hx2 hTr
        (fun ξ ↦ T (pt ξ (g.x2 * yBar), g.x2 ^ 2 / L2.alpha * tau))).mpr h3R
      exact ⟨by simpa [dimlessField_apply, smul_pt] using hL,
        by simpa [dimlessField_apply, smul_pt] using hR⟩
    · have hx : g.x2 * xBar ∈ Set.Ioo xL xR :=
        ⟨(div_lt_iff₀' hx2).mp hxBar.1, (lt_div_iff₀' hx2).mp hxBar.2⟩
      obtain ⟨h40, h4w⟩ := h4 (g.x2 * xBar) hx (g.x2 ^ 2 / L2.alpha * tau) (mul_pos ha2 htau)
      have h0 := (differentiableWithinAt_Icc_scale_iff hx2 hTr
        (fun η ↦ T (pt (g.x2 * xBar) η, g.x2 ^ 2 / L2.alpha * tau))).mpr h40
      have hw := (differentiableWithinAt_Icc_scale_iff hx2 hTr
        (fun η ↦ T (pt (g.x2 * xBar) η, g.x2 ^ 2 / L2.alpha * tau))).mpr h4w
      exact ⟨by simpa [dimlessField_apply, smul_pt] using h0,
        by simpa [dimlessField_apply, smul_pt] using hw⟩

private theorem dimless_derivWithin_x_at_dim (g : BilayerGeometry) (L2 : ThermalLayer)
    {Tr xL xR x y t : ℝ} (hxLR : xL < xR) (hx : x ∈ Set.Icc xL xR)
    {T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hdf : DifferentiableWithinAt ℝ (fun ξ ↦ T (pt ξ y, t)) (Set.Icc xL xR) x) :
    derivWithin
        (fun ξ ↦ dimlessField g L2 Tr T (pt ξ (y / g.x2), t / (g.x2 ^ 2 / L2.alpha)))
        (Set.Icc (xL / g.x2) (xR / g.x2)) (x / g.x2) =
      (g.x2 / Tr) * derivWithin (fun ξ ↦ T (pt ξ y, t)) (Set.Icc xL xR) x := by
  have hx2 : 0 < g.x2 := g.x2_pos
  have ha2 : 0 < g.x2 ^ 2 / L2.alpha := div_pos (sq_pos_of_pos hx2) L2.alpha_pos
  have hs := derivWithin_Icc_scale hx2 hxLR hx hdf (r := Tr)
  have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
    mul_div_cancel₀ t ha2.ne'
  have heqy : g.x2 * (y / g.x2) = y := mul_div_cancel₀ y hx2.ne'
  have hfn :
      (fun ξ ↦ dimlessField g L2 Tr T (pt ξ (y / g.x2), t / (g.x2 ^ 2 / L2.alpha))) =
        fun ξ ↦ T (pt (g.x2 * ξ) y, t) / Tr := by
    ext ξ; simp [heqt, heqy]
  rw [hfn]
  exact hs

private theorem dimless_derivWithin_y_at_dim (g : BilayerGeometry) (L2 : ThermalLayer)
    {Tr x y t : ℝ} (hy : y ∈ Set.Icc 0 g.w)
    {T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hdf : DifferentiableWithinAt ℝ (fun η ↦ T (pt x η, t)) (Set.Icc 0 g.w) y) :
    derivWithin
        (fun η ↦ dimlessField g L2 Tr T (pt (x / g.x2) η, t / (g.x2 ^ 2 / L2.alpha)))
        (Set.Icc 0 (g.w / g.x2)) (y / g.x2) =
      (g.x2 / Tr) * derivWithin (fun η ↦ T (pt x η, t)) (Set.Icc 0 g.w) y := by
  have hx2 : 0 < g.x2 := g.x2_pos
  have ha2 : 0 < g.x2 ^ 2 / L2.alpha := div_pos (sq_pos_of_pos hx2) L2.alpha_pos
  have hs := derivWithin_Icc_scale hx2 g.w_pos hy hdf (r := Tr)
  have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
    mul_div_cancel₀ t ha2.ne'
  have heqx : g.x2 * (x / g.x2) = x := mul_div_cancel₀ x hx2.ne'
  have hfn :
      (fun η ↦ dimlessField g L2 Tr T (pt (x / g.x2) η, t / (g.x2 ^ 2 / L2.alpha))) =
        fun η ↦ T (pt x (g.x2 * η), t) / Tr := by
    ext η; simp [heqt, heqx]
  rw [hfn]
  simpa [zero_div] using hs

private theorem dimless_derivWithin_x_at_dimless (g : BilayerGeometry) (L2 : ThermalLayer)
    {Tr xL xR x yBar tau : ℝ} (hxLR : xL < xR) (hx : x ∈ Set.Icc xL xR)
    {T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hdf : DifferentiableWithinAt ℝ
      (fun ξ ↦ T (pt ξ (g.x2 * yBar), g.x2 ^ 2 / L2.alpha * tau)) (Set.Icc xL xR) x) :
    derivWithin (fun ξ ↦ dimlessField g L2 Tr T (pt ξ yBar, tau))
        (Set.Icc (xL / g.x2) (xR / g.x2)) (x / g.x2) =
      (g.x2 / Tr) * derivWithin
        (fun ξ ↦ T (pt ξ (g.x2 * yBar), g.x2 ^ 2 / L2.alpha * tau)) (Set.Icc xL xR) x := by
  have hs := derivWithin_Icc_scale g.x2_pos hxLR hx hdf (r := Tr)
  have hfn : (fun ξ ↦ dimlessField g L2 Tr T (pt ξ yBar, tau)) =
      fun ξ ↦ T (pt (g.x2 * ξ) (g.x2 * yBar), g.x2 ^ 2 / L2.alpha * tau) / Tr := by
    ext ξ; simp
  rw [hfn]
  exact hs

private theorem dimless_derivWithin_y_at_dimless (g : BilayerGeometry) (L2 : ThermalLayer)
    {Tr xBar y tau : ℝ} (hy : y ∈ Set.Icc 0 g.w)
    {T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hdf : DifferentiableWithinAt ℝ
      (fun η ↦ T (pt (g.x2 * xBar) η, g.x2 ^ 2 / L2.alpha * tau)) (Set.Icc 0 g.w) y) :
    derivWithin (fun η ↦ dimlessField g L2 Tr T (pt xBar η, tau))
        (Set.Icc 0 (g.w / g.x2)) (y / g.x2) =
      (g.x2 / Tr) * derivWithin
        (fun η ↦ T (pt (g.x2 * xBar) η, g.x2 ^ 2 / L2.alpha * tau)) (Set.Icc 0 g.w) y := by
  have hs := derivWithin_Icc_scale g.x2_pos g.w_pos hy hdf (r := Tr)
  have hfn : (fun η ↦ dimlessField g L2 Tr T (pt xBar η, tau)) =
      fun η ↦ T (pt (g.x2 * xBar) (g.x2 * η), g.x2 ^ 2 / L2.alpha * tau) / Tr := by
    ext η; simp
  rw [hfn]
  simpa [zero_div] using hs

/-! ### 2. Nondimensionalization Equivalence Theorem -/

/-- **Nondimensionalization Equivalence Theorem** (`\eqref{Aux0}`–`\eqref{Par_nuevos}`):
The dimensionless fields `(θ₁, θ₂)` solve the dimensionless bilayer CDRS problem if and only if
`(T₁, T₂)` solve the dimensional bilayer CDRS problem (`\eqref{Ec_Parab}`–`\eqref{Cond_Inicial}`).
-/
theorem isDimlessBilayerSolution_iff (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) {Tr : ℝ} (hTr : Tr ≠ 0)
    (s1 s2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (T10 T20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (sol1 sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsDimlessBilayerSolution (mkDimlessCoefficients g L1 L2 bc)
        (dimlessSource g L2 Tr s1) (dimlessSource g L2 Tr s2)
        (dimlessInit g Tr T10) (dimlessInit g Tr T20)
        (dimlessField g L2 Tr sol1) (dimlessField g L2 Tr sol2) ↔
      IsBilayerCDRSSolution g L1 L2 bc s1 s2 T10 T20 sol1 sol2 := by
  set d := mkDimlessCoefficients g L1 L2 bc
  set theta1 := dimlessField g L2 Tr sol1
  set theta2 := dimlessField g L2 Tr sol2
  set s1Bar := dimlessSource g L2 Tr s1
  set s2Bar := dimlessSource g L2 Tr s2
  set theta10 := dimlessInit g Tr T10
  set theta20 := dimlessInit g Tr T20
  have hx2 : 0 < g.x2 := g.x2_pos
  have ha2 : 0 < L2.alpha := L2.alpha_pos
  have hk2 : 0 < L2.kappa := L2.kappa_pos
  have hk1 : 0 < L1.kappa := L1.kappa_pos
  have ha1 : 0 < L1.alpha := L1.alpha_pos
  have htscale : 0 < g.x2 ^ 2 / L2.alpha := div_pos (sq_pos_of_pos hx2) ha2
  have hc_pde : g.x2 ^ 2 / (L2.alpha * Tr) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hx2.ne') (mul_ne_zero ha2.ne' hTr)
  have hrc1 := L1.rho_mul_cHeat_eq_kappa_div_alpha
  have hrc2 := L2.rho_mul_cHeat_eq_kappa_div_alpha
  have hr1 : IsRegularLayerField 0 d.x1Bar d.wBar theta1 ↔
      IsRegularLayerField 0 g.x1 g.w sol1 := by
    simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar, zero_div] using
      isRegularLayerField_dimless_iff g L2 hTr (xL := 0) (xR := g.x1) sol1
  have hr2 : IsRegularLayerField d.x1Bar 1 d.wBar theta2 ↔
      IsRegularLayerField g.x1 g.x2 g.w sol2 := by
    simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar, div_self hx2.ne'] using
      isRegularLayerField_dimless_iff g L2 hTr (xL := g.x1) (xR := g.x2) sol2
  have hcdrs1 : ∀ (hreg1 : IsRegularLayerField 0 g.x1 g.w sol1)
      {pBar : EuclideanSpace ℝ (Fin 2)} (_ : pBar ∈ layer1Box d.x1Bar d.wBar)
      {tau : ℝ} (htau : 0 < tau),
      cdrsOp d.alphaBar d.pe1 d.nu1Bar theta1 pBar tau + s1Bar (pBar, tau) =
        (g.x2 ^ 2 / (L2.alpha * Tr)) *
          (cdrsOp L1.alpha L1.beta L1.nu sol1 (g.x2 • pBar)
              (g.x2 ^ 2 / L2.alpha * tau) +
            s1 (g.x2 • pBar, g.x2 ^ 2 / L2.alpha * tau)) := by
    intro hreg1 pBar hp tau htau
    have hps : g.x2 • pBar ∈ layer1Box g.x1 g.w := by
      rw [layer1Box_def, smul_mem_openBox_iff hx2]
      simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar, zero_div] using hp
    have hts : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
    have hcd : ContDiffAt ℝ 2 (fun q ↦ sol1 (q, g.x2 ^ 2 / L2.alpha * tau)) (g.x2 • pBar) :=
      (((isRegularLayerField_iff _ _ _ _).mp hreg1).1 _ hts).contDiffAt
        ((layer1Box g.x1 g.w).isOpen.mem_nhds hps)
    have hdiff : DifferentiableAt ℝ
        (fun q ↦ sol1 (q, g.x2 ^ 2 / L2.alpha * tau)) (g.x2 • pBar) :=
      hcd.differentiableAt (by simp)
    simp only [cdrsOp_apply, theta1, dimlessField_apply, s1Bar, dimlessSource_apply]
    rw [laplacian_comp_smul_div_const hcd, gradient_comp_smul_div_const hdiff,
      real_inner_smul_right]
    simp only [d, mkDimlessCoefficients_alphaBar, mkDimlessCoefficients_pe1,
      mkDimlessCoefficients_nu1Bar, real_inner_smul_left]
    field_simp [hx2.ne', ha2.ne', hTr]
  have hcdrs2 : ∀ (hreg2 : IsRegularLayerField g.x1 g.x2 g.w sol2)
      {pBar : EuclideanSpace ℝ (Fin 2)} (_ : pBar ∈ layer2Box d.x1Bar 1 d.wBar)
      {tau : ℝ} (htau : 0 < tau),
      cdrsOp 1 d.pe2 d.nu2Bar theta2 pBar tau + s2Bar (pBar, tau) =
        (g.x2 ^ 2 / (L2.alpha * Tr)) *
          (cdrsOp L2.alpha L2.beta L2.nu sol2 (g.x2 • pBar)
              (g.x2 ^ 2 / L2.alpha * tau) +
            s2 (g.x2 • pBar, g.x2 ^ 2 / L2.alpha * tau)) := by
    intro hreg2 pBar hp tau htau
    have hps : g.x2 • pBar ∈ layer2Box g.x1 g.x2 g.w := by
      rw [layer2Box_def, smul_mem_openBox_iff hx2]
      simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar, div_self hx2.ne'] using hp
    have hts : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
    have hcd : ContDiffAt ℝ 2 (fun q ↦ sol2 (q, g.x2 ^ 2 / L2.alpha * tau)) (g.x2 • pBar) :=
      (((isRegularLayerField_iff _ _ _ _).mp hreg2).1 _ hts).contDiffAt
        ((layer2Box g.x1 g.x2 g.w).isOpen.mem_nhds hps)
    have hdiff : DifferentiableAt ℝ
        (fun q ↦ sol2 (q, g.x2 ^ 2 / L2.alpha * tau)) (g.x2 • pBar) :=
      hcd.differentiableAt (by simp)
    simp only [cdrsOp_apply, theta2, dimlessField_apply, s2Bar, dimlessSource_apply]
    rw [laplacian_comp_smul_div_const hcd, gradient_comp_smul_div_const hdiff,
      real_inner_smul_right]
    simp only [d, mkDimlessCoefficients_pe2, mkDimlessCoefficients_nu2Bar, real_inner_smul_left]
    field_simp [hx2.ne', ha2.ne', hTr]
  rw [isDimlessBilayerSolution_spec_iff, isBilayerCDRSSolution_spec_iff]
  constructor
  · rintro ⟨hr1d, hr2d, hpde1, hpde2, hbcA, hbcB, hbc10, hbc1w, hbc20, hbc2w,
      hif1, hif2, hpe_y, hic1, hic2⟩
    have hreg1 : IsRegularLayerField 0 g.x1 g.w sol1 := hr1.mp hr1d
    have hreg2 : IsRegularLayerField g.x1 g.x2 g.w sol2 := hr2.mp hr2d
    refine ⟨hreg1, hreg2, fun p hp t ht ↦ ?_, fun p hp t ht ↦ ?_, fun y hy t ht ↦ ?_,
      fun y hy t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
      fun x hx t ht ↦ ?_, fun y hy t ht ↦ ?_, fun y hy t ht ↦ ?_, ?_,
      fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have hpBar : (g.x2⁻¹ • p) ∈ layer1Box d.x1Bar d.wBar := by
        rw [layer1Box_def]
        have hbox := (smul_mem_openBox_iff hx2 (xL := 0) (xR := g.x1) (w := g.w)
          (g.x2⁻¹ • p)).mp (by simpa [smul_smul, mul_inv_cancel₀ hx2.ne'] using hp)
        simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar, zero_div] using hbox
      have h := hpde1 _ hpBar _ (div_pos ht htscale)
      rw [hcdrs1 hreg1 hpBar (div_pos ht htscale)] at h
      simp only [theta1, dimlessField_apply, smul_smul, mul_inv_cancel₀ hx2.ne', one_smul] at h ⊢
      rw [deriv_comp_mul_div_const (fun s ↦ sol1 (p, s)), mul_div_cancel₀ t htscale.ne'] at h
      rw [div_div] at h
      exact mul_left_cancel₀ hc_pde (by linarith)
    · have hpBar : (g.x2⁻¹ • p) ∈ layer2Box d.x1Bar 1 d.wBar := by
        rw [layer2Box_def]
        have hbox := (smul_mem_openBox_iff hx2 (xL := g.x1) (xR := g.x2) (w := g.w)
          (g.x2⁻¹ • p)).mp (by simpa [smul_smul, mul_inv_cancel₀ hx2.ne'] using hp)
        simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar,
          div_self hx2.ne'] using hbox
      have h := hpde2 _ hpBar _ (div_pos ht htscale)
      rw [hcdrs2 hreg2 hpBar (div_pos ht htscale)] at h
      simp only [theta2, dimlessField_apply, smul_smul, mul_inv_cancel₀ hx2.ne', one_smul] at h ⊢
      rw [deriv_comp_mul_div_const (fun s ↦ sol2 (p, s)), mul_div_cancel₀ t htscale.ne'] at h
      rw [div_div] at h
      exact mul_left_cancel₀ hc_pde (by linarith)
    · have hyBar : y / g.x2 ∈ Set.Ioo 0 d.wBar :=
        ⟨div_pos hy.1 hx2, div_lt_div_of_pos_right hy.2 hx2⟩
      have h := hbcA _ hyBar _ (div_pos ht htscale)
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.1 y hy t ht).1
      have hd := dimless_derivWithin_x_at_dim g L2 g.x1_pos (left_mem_Icc.2 g.x1_pos.le) hdf
        (Tr := Tr)
      simp only [d, mkDimlessCoefficients_x1Bar, zero_div] at h hd
      rw [hd] at h
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta1, dimlessField_apply, smul_pt, mul_zero, heqt,
        mul_div_cancel₀ y hx2.ne', DimlessCoefficients.biAStar_eq,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar,
        mkDimlessCoefficients_biA, mkDimlessCoefficients_kappaBar,
        PiLp.smul_apply, smul_eq_mul] at h
      rw [hrc1]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h ⊢
      linarith
    · have hyBar : y / g.x2 ∈ Set.Ioo 0 d.wBar :=
        ⟨div_pos hy.1 hx2, div_lt_div_of_pos_right hy.2 hx2⟩
      have h := hbcB _ hyBar _ (div_pos ht htscale)
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.1 y hy t ht).2
      have hd := dimless_derivWithin_x_at_dim g L2 g.x1_lt_x2 (right_mem_Icc.2 g.x1_lt_x2.le) hdf
        (Tr := Tr)
      simp only [d, mkDimlessCoefficients_x1Bar, div_self hx2.ne'] at h hd
      rw [hd] at h
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta2, dimlessField_apply, smul_pt, mul_one, heqt,
        mul_div_cancel₀ y hx2.ne', DimlessCoefficients.biBStar_eq,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_biB,
        PiLp.smul_apply, smul_eq_mul] at h
      rw [hrc2]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hTr] at h ⊢
      linarith
    · have hxBar : x / g.x2 ∈ Set.Ioo 0 d.x1Bar :=
        ⟨div_pos hx.1 hx2, div_lt_div_of_pos_right hx.2 hx2⟩
      have h := hbc10 _ hxBar _ (div_pos ht htscale)
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.2 x hx t ht).1
      have hd := dimless_derivWithin_y_at_dim g L2 (left_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
      simp only [d, mkDimlessCoefficients_wBar, zero_div] at h hd
      rw [hd] at h
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta1, dimlessField_apply, smul_pt, mul_zero, heqt,
        mul_div_cancel₀ x hx2.ne', DimlessCoefficients.bi10Star_eq,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar,
        mkDimlessCoefficients_bi1, mkDimlessCoefficients_kappaBar,
        PiLp.smul_apply, smul_eq_mul] at h
      rw [hrc1]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h ⊢
      linarith
    · have hxBar : x / g.x2 ∈ Set.Ioo 0 d.x1Bar :=
        ⟨div_pos hx.1 hx2, div_lt_div_of_pos_right hx.2 hx2⟩
      have h := hbc1w _ hxBar _ (div_pos ht htscale)
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.2 x hx t ht).2
      have hd := dimless_derivWithin_y_at_dim g L2 (right_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
      simp only [d, mkDimlessCoefficients_wBar] at h hd
      rw [hd] at h
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta1, dimlessField_apply, smul_pt, heqt, mul_div_cancel₀ x hx2.ne',
        mul_div_cancel₀ g.w hx2.ne', DimlessCoefficients.bi1wStar_eq,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar,
        mkDimlessCoefficients_bi1, mkDimlessCoefficients_kappaBar,
        PiLp.smul_apply, smul_eq_mul] at h
      rw [hrc1]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h ⊢
      linarith
    · have hxBar : x / g.x2 ∈ Set.Ioo d.x1Bar 1 :=
        ⟨div_lt_div_of_pos_right hx.1 hx2, (div_lt_one hx2).mpr hx.2⟩
      have h := hbc20 _ hxBar _ (div_pos ht htscale)
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.2 x hx t ht).1
      have hd := dimless_derivWithin_y_at_dim g L2 (left_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
      simp only [d, mkDimlessCoefficients_wBar, zero_div] at h hd
      rw [hd] at h
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta2, dimlessField_apply, smul_pt, mul_zero, heqt,
        mul_div_cancel₀ x hx2.ne', DimlessCoefficients.bi20Star_eq,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_bi2,
        PiLp.smul_apply, smul_eq_mul] at h
      rw [hrc2]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hTr] at h ⊢
      linarith
    · have hxBar : x / g.x2 ∈ Set.Ioo d.x1Bar 1 :=
        ⟨div_lt_div_of_pos_right hx.1 hx2, (div_lt_one hx2).mpr hx.2⟩
      have h := hbc2w _ hxBar _ (div_pos ht htscale)
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.2 x hx t ht).2
      have hd := dimless_derivWithin_y_at_dim g L2 (right_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
      simp only [d, mkDimlessCoefficients_wBar] at h hd
      rw [hd] at h
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta2, dimlessField_apply, smul_pt, heqt, mul_div_cancel₀ x hx2.ne',
        mul_div_cancel₀ g.w hx2.ne', DimlessCoefficients.bi2wStar_eq,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_bi2,
        PiLp.smul_apply, smul_eq_mul] at h
      rw [hrc2]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hTr] at h ⊢
      linarith
    · have hyBar : y / g.x2 ∈ Set.Ioo 0 d.wBar :=
        ⟨div_pos hy.1 hx2, div_lt_div_of_pos_right hy.2 hx2⟩
      have h := hif1 _ hyBar _ (div_pos ht htscale)
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.1 y hy t ht).2
      have hd := dimless_derivWithin_x_at_dim g L2 g.x1_pos (right_mem_Icc.2 g.x1_pos.le) hdf
        (Tr := Tr)
      simp only [d, mkDimlessCoefficients_x1Bar, zero_div] at h hd
      rw [hd] at h
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta1, theta2, dimlessField_apply, smul_pt, heqt, mul_div_cancel₀ y hx2.ne',
        mul_div_cancel₀ g.x1 hx2.ne', mkDimlessCoefficients_rBar] at h
      field_simp [hx2.ne', hTr] at h
      linarith
    · have hyBar : y / g.x2 ∈ Set.Ioo 0 d.wBar :=
        ⟨div_pos hy.1 hx2, div_lt_div_of_pos_right hy.2 hx2⟩
      have htau : 0 < t / (g.x2 ^ 2 / L2.alpha) := div_pos ht htscale
      have h1 := hif1 _ hyBar _ htau
      have h2 := hif2 _ hyBar _ htau
      have hdf1 := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.1 y hy t ht).2
      have hdf2 := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.1 y hy t ht).1
      have hd1 := dimless_derivWithin_x_at_dim g L2 g.x1_pos (right_mem_Icc.2 g.x1_pos.le) hdf1
        (Tr := Tr)
      have hd2 := dimless_derivWithin_x_at_dim g L2 g.x1_lt_x2 (left_mem_Icc.2 g.x1_lt_x2.le) hdf2
        (Tr := Tr)
      simp only [d, mkDimlessCoefficients_x1Bar, zero_div, div_self hx2.ne'] at h1 h2 hd1 hd2
      rw [hd1] at h1
      rw [hd1, hd2] at h2
      have heqt : g.x2 ^ 2 / L2.alpha * (t / (g.x2 ^ 2 / L2.alpha)) = t :=
        mul_div_cancel₀ t htscale.ne'
      simp only [theta1, theta2, dimlessField_apply, smul_pt, heqt, mul_div_cancel₀ y hx2.ne',
        mul_div_cancel₀ g.x1 hx2.ne', DimlessCoefficients.gamma_eq, DimlessCoefficients.sigma_eq,
        mkDimlessCoefficients_rBar, mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2,
        mkDimlessCoefficients_kappaBar, mkDimlessCoefficients_alphaBar,
        PiLp.smul_apply, smul_eq_mul] at h1 h2
      rw [hrc1, hrc2]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h1 h2 ⊢
      rw [h1]
      calc
        L2.kappa * L1.alpha *
            (derivWithin (fun ξ ↦ sol2 (pt ξ y, t)) (Set.Icc g.x1 g.x2) g.x1 * L2.alpha -
              (sol1 (pt g.x1 y, t) +
                bc.R * derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) g.x1) *
                  L2.beta 0)
            = derivWithin (fun ξ ↦ sol2 (pt ξ y, t)) (Set.Icc g.x1 g.x2) g.x1 *
                L2.alpha * L2.kappa * L1.alpha -
                L2.kappa * L1.alpha * (sol1 (pt g.x1 y, t) + bc.R *
                  derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) g.x1) * L2.beta 0 := by
              ring
        _ = L2.alpha * L1.kappa *
              (derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) g.x1 * L1.alpha -
                sol1 (pt g.x1 y, t) * L1.beta 0) := by
              rw [h2]; ring
    · simp only [d, mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2,
        mkDimlessCoefficients_alphaBar, PiLp.smul_apply, smul_eq_mul] at hpe_y
      field_simp [hx2.ne', ha2.ne', ha1.ne'] at hpe_y
      linarith
    · have hxBar : x / g.x2 ∈ Set.Icc 0 d.x1Bar :=
        ⟨div_nonneg hx.1 hx2.le, div_le_div_of_nonneg_right hx.2 hx2.le⟩
      have hyBar : y / g.x2 ∈ Set.Icc 0 d.wBar :=
        ⟨div_nonneg hy.1 hx2.le, div_le_div_of_nonneg_right hy.2 hx2.le⟩
      have h := hic1 _ hxBar _ hyBar
      simp only [theta1, theta10, dimlessField_apply, dimlessInit_apply, smul_pt,
        mul_div_cancel₀ x hx2.ne', mul_div_cancel₀ y hx2.ne', mul_zero] at h
      field_simp [hTr] at h
      exact h
    · have hxBar : x / g.x2 ∈ Set.Icc d.x1Bar 1 :=
        ⟨div_le_div_of_nonneg_right hx.1 hx2.le, (div_le_one hx2).mpr hx.2⟩
      have hyBar : y / g.x2 ∈ Set.Icc 0 d.wBar :=
        ⟨div_nonneg hy.1 hx2.le, div_le_div_of_nonneg_right hy.2 hx2.le⟩
      have h := hic2 _ hxBar _ hyBar
      simp only [theta2, theta20, dimlessField_apply, dimlessInit_apply, smul_pt,
        mul_div_cancel₀ x hx2.ne', mul_div_cancel₀ y hx2.ne', mul_zero] at h
      field_simp [hTr] at h
      exact h
  · rintro ⟨hreg1, hreg2, hpde1, hpde2, hbcA, hbcB, hbc10, hbc1w, hbc20, hbc2w,
      hif1, hif2, hpe_y, hic1, hic2⟩
    refine ⟨hr1.mpr hreg1, hr2.mpr hreg2, fun pBar hpBar tau htau ↦ ?_,
      fun pBar hpBar tau htau ↦ ?_, fun yBar hyBar tau htau ↦ ?_,
      fun yBar hyBar tau htau ↦ ?_, fun xBar hxBar tau htau ↦ ?_,
      fun xBar hxBar tau htau ↦ ?_, fun xBar hxBar tau htau ↦ ?_,
      fun xBar hxBar tau htau ↦ ?_, fun yBar hyBar tau htau ↦ ?_,
      fun yBar hyBar tau htau ↦ ?_, ?_, fun xBar hxBar yBar hyBar ↦ ?_,
      fun xBar hxBar yBar hyBar ↦ ?_⟩
    · have hp : g.x2 • pBar ∈ layer1Box g.x1 g.w := by
        rw [layer1Box_def, smul_mem_openBox_iff hx2]
        simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar, zero_div] using hpBar
      rw [hcdrs1 hreg1 hpBar htau]
      simp only [theta1, dimlessField_apply]
      rw [deriv_comp_mul_div_const (fun s ↦ sol1 (g.x2 • pBar, s)),
        hpde1 _ hp _ (mul_pos htscale htau)]
      ring
    · have hp : g.x2 • pBar ∈ layer2Box g.x1 g.x2 g.w := by
        rw [layer2Box_def, smul_mem_openBox_iff hx2]
        simpa [d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar,
          div_self hx2.ne'] using hpBar
      rw [hcdrs2 hreg2 hpBar htau]
      simp only [theta2, dimlessField_apply]
      rw [deriv_comp_mul_div_const (fun s ↦ sol2 (g.x2 • pBar, s)),
        hpde2 _ hp _ (mul_pos htscale htau)]
      ring
    · have hy : g.x2 * yBar ∈ Set.Ioo 0 g.w := ⟨mul_pos hx2 hyBar.1, (lt_div_iff₀' hx2).mp hyBar.2⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.1 _ hy _ ht).1
      have hd := dimless_derivWithin_x_at_dimless g L2 g.x1_pos (left_mem_Icc.2 g.x1_pos.le) hdf
        (Tr := Tr) (yBar := yBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_x1Bar, zero_div] at hd ⊢
      rw [hd]
      have h := hbcA _ hy _ ht
      rw [hrc1] at h
      simp only [theta1, dimlessField_apply, smul_pt, mul_zero, DimlessCoefficients.biAStar_eq,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar,
        mkDimlessCoefficients_biA, mkDimlessCoefficients_kappaBar,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h ⊢
      linarith
    · have hy : g.x2 * yBar ∈ Set.Ioo 0 g.w := ⟨mul_pos hx2 hyBar.1, (lt_div_iff₀' hx2).mp hyBar.2⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.1 _ hy _ ht).2
      have hd := dimless_derivWithin_x_at_dimless g L2 g.x1_lt_x2 (right_mem_Icc.2 g.x1_lt_x2.le)
        hdf (Tr := Tr) (yBar := yBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_x1Bar, div_self hx2.ne'] at hd ⊢
      rw [hd]
      have h := hbcB _ hy _ ht
      rw [hrc2] at h
      simp only [theta2, dimlessField_apply, smul_pt, mul_one, DimlessCoefficients.biBStar_eq,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_biB,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hTr] at h ⊢
      linarith
    · have hx : g.x2 * xBar ∈ Set.Ioo 0 g.x1 :=
        ⟨mul_pos hx2 hxBar.1, (lt_div_iff₀' hx2).mp hxBar.2⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.2 _ hx _ ht).1
      have hd := dimless_derivWithin_y_at_dimless g L2 (left_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
        (xBar := xBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_wBar, zero_div] at hd ⊢
      rw [hd]
      have h := hbc10 _ hx _ ht
      rw [hrc1] at h
      simp only [theta1, dimlessField_apply, smul_pt, mul_zero, DimlessCoefficients.bi10Star_eq,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar,
        mkDimlessCoefficients_bi1, mkDimlessCoefficients_kappaBar,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h ⊢
      linarith
    · have hx : g.x2 * xBar ∈ Set.Ioo 0 g.x1 :=
        ⟨mul_pos hx2 hxBar.1, (lt_div_iff₀' hx2).mp hxBar.2⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.2 _ hx _ ht).2
      have hd := dimless_derivWithin_y_at_dimless g L2 (right_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
        (xBar := xBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_wBar] at hd ⊢
      rw [hd]
      have h := hbc1w _ hx _ ht
      rw [hrc1] at h
      simp only [theta1, dimlessField_apply, smul_pt,
        mul_div_cancel₀ g.w hx2.ne', DimlessCoefficients.bi1wStar_eq,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar,
        mkDimlessCoefficients_bi1, mkDimlessCoefficients_kappaBar,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h ⊢
      linarith
    · have hx : g.x2 * xBar ∈ Set.Ioo g.x1 g.x2 :=
        ⟨(div_lt_iff₀' hx2).mp hxBar.1,
          (lt_div_iff₀' hx2).mp (by simpa [div_self hx2.ne'] using hxBar.2)⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.2 _ hx _ ht).1
      have hd := dimless_derivWithin_y_at_dimless g L2 (left_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
        (xBar := xBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_wBar, zero_div] at hd ⊢
      rw [hd]
      have h := hbc20 _ hx _ ht
      rw [hrc2] at h
      simp only [theta2, dimlessField_apply, smul_pt, mul_zero, DimlessCoefficients.bi20Star_eq,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_bi2,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hTr] at h ⊢
      linarith
    · have hx : g.x2 * xBar ∈ Set.Ioo g.x1 g.x2 :=
        ⟨(div_lt_iff₀' hx2).mp hxBar.1,
          (lt_div_iff₀' hx2).mp (by simpa [div_self hx2.ne'] using hxBar.2)⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.2 _ hx _ ht).2
      have hd := dimless_derivWithin_y_at_dimless g L2 (right_mem_Icc.2 g.w_pos.le) hdf (Tr := Tr)
        (xBar := xBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_wBar] at hd ⊢
      rw [hd]
      have h := hbc2w _ hx _ ht
      rw [hrc2] at h
      simp only [theta2, dimlessField_apply, smul_pt,
        mul_div_cancel₀ g.w hx2.ne', DimlessCoefficients.bi2wStar_eq,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_bi2,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hTr] at h ⊢
      linarith
    · have hy : g.x2 * yBar ∈ Set.Ioo 0 g.w := ⟨mul_pos hx2 hyBar.1, (lt_div_iff₀' hx2).mp hyBar.2⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.1 _ hy _ ht).2
      have hd := dimless_derivWithin_x_at_dimless g L2 g.x1_pos (right_mem_Icc.2 g.x1_pos.le) hdf
        (Tr := Tr) (yBar := yBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_x1Bar, zero_div] at hd ⊢
      rw [hd]
      have h := hif1 _ hy _ ht
      simp only [theta1, theta2, dimlessField_apply, smul_pt,
        mul_div_cancel₀ g.x1 hx2.ne', mkDimlessCoefficients_rBar]
      field_simp [hx2.ne', hTr] at h ⊢
      linarith
    · have hy : g.x2 * yBar ∈ Set.Ioo 0 g.w := ⟨mul_pos hx2 hyBar.1, (lt_div_iff₀' hx2).mp hyBar.2⟩
      have ht : 0 < g.x2 ^ 2 / L2.alpha * tau := mul_pos htscale htau
      have hdf1 := (((isRegularLayerField_iff _ _ _ _).mp hreg1).2.2.1 _ hy _ ht).2
      have hdf2 := (((isRegularLayerField_iff _ _ _ _).mp hreg2).2.2.1 _ hy _ ht).1
      have hd1 := dimless_derivWithin_x_at_dimless g L2 g.x1_pos (right_mem_Icc.2 g.x1_pos.le) hdf1
        (Tr := Tr) (yBar := yBar) (tau := tau)
      have hd2 := dimless_derivWithin_x_at_dimless g L2 g.x1_lt_x2 (left_mem_Icc.2 g.x1_lt_x2.le)
        hdf2 (Tr := Tr) (yBar := yBar) (tau := tau)
      simp only [d, mkDimlessCoefficients_x1Bar, zero_div, div_self hx2.ne'] at hd1 hd2 ⊢
      rw [hd1, hd2]
      have h1 := hif1 _ hy _ ht
      have h2 := hif2 _ hy _ ht
      rw [hrc1, hrc2] at h2
      simp only [theta1, dimlessField_apply, smul_pt,
        mul_div_cancel₀ g.x1 hx2.ne', DimlessCoefficients.gamma_eq, DimlessCoefficients.sigma_eq,
        mkDimlessCoefficients_rBar, mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2,
        mkDimlessCoefficients_kappaBar, mkDimlessCoefficients_alphaBar,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', hk2.ne', hk1.ne', ha1.ne', hTr] at h1 h2 ⊢
      rw [h1] at h2
      calc
        L2.alpha * L2.kappa *
            derivWithin (fun ξ ↦ sol2 (pt ξ (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha))
              (Set.Icc g.x1 g.x2) g.x1 * L1.alpha
            = L2.kappa *
                (L2.alpha *
                  derivWithin (fun ξ ↦ sol2 (pt ξ (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha))
                    (Set.Icc g.x1 g.x2) g.x1 -
                  (sol1 (pt g.x1 (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha) +
                    bc.R * derivWithin
                      (fun ξ ↦ sol1 (pt ξ (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha))
                      (Set.Icc 0 g.x1) g.x1) * L2.beta 0) * L1.alpha +
                L2.kappa * ((sol1 (pt g.x1 (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha) +
                    bc.R * derivWithin
                      (fun ξ ↦ sol1 (pt ξ (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha))
                      (Set.Icc 0 g.x1) g.x1) * L2.beta 0) * L1.alpha := by ring
        _ = sol1 (pt g.x1 (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha) *
              (L2.kappa * L2.beta 0 * L1.alpha - L2.alpha * L1.kappa * L1.beta 0) +
            derivWithin (fun ξ ↦ sol1 (pt ξ (g.x2 * yBar), g.x2 ^ 2 * tau / L2.alpha))
              (Set.Icc 0 g.x1) g.x1 * L1.alpha *
              (L2.alpha * L1.kappa + bc.R * L2.kappa * L2.beta 0) := by
            rw [h2]; ring
    · simp only [d, mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2,
        mkDimlessCoefficients_alphaBar, PiLp.smul_apply, smul_eq_mul]
      field_simp [hx2.ne', ha2.ne', ha1.ne']
      linarith
    · have hx : g.x2 * xBar ∈ Set.Icc 0 g.x1 :=
        ⟨mul_nonneg hx2.le hxBar.1, (le_div_iff₀' hx2).mp hxBar.2⟩
      have hy : g.x2 * yBar ∈ Set.Icc 0 g.w :=
        ⟨mul_nonneg hx2.le hyBar.1, (le_div_iff₀' hx2).mp hyBar.2⟩
      simp [theta1, theta10, dimlessField_apply, dimlessInit_apply, smul_pt, hic1 _ hx _ hy]
    · have hx : g.x2 * xBar ∈ Set.Icc g.x1 g.x2 :=
        ⟨(div_le_iff₀' hx2).mp hxBar.1, (le_div_iff₀' hx2).mp
          (by simpa [div_self hx2.ne'] using hxBar.2)⟩
      have hy : g.x2 * yBar ∈ Set.Icc 0 g.w :=
        ⟨mul_nonneg hx2.le hyBar.1, (le_div_iff₀' hx2).mp hyBar.2⟩
      simp [theta2, theta20, dimlessField_apply, dimlessInit_apply, smul_pt, hic2 _ hx _ hy]

end Papers.arxiv_2511_07453
