module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.PoincareMap
public import PaperLib.Dynamics.Flow.IsochronousAveraging.Bifurcation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Dynamics.Flow.IsochronousAveraging.Volterra
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Global Smooth Poincaré Return Map and Hadamard–Melnikov Convergence

This module patches the local Picard boxes from `PoincareMap` across compact energy intervals
`[h₁, h₂]` (`0 < h₁ ≤ h₂`), constructs the smooth Poincaré return map `poincareH` and orbital
energy map `orbitH`, applies Hadamard divided-slope desingularization to define `melnikovSlope`,
and establishes uniform `C^N` convergence of `melnikovSlope` to `-abelianIntegral a n h` as
`ε → 0`.

## Main declarations

* `poincareDomain`, `poincareEps`, `orbitH`, `poincareH`
* `isOpen_poincareDomain`, `poincareEps_pos`, `poincareDomain_subset`,
  `Icc_subset_poincareDomain`
* `contDiffOn_poincareH`, `orbitH_zero`, `orbitH_two_pi`, `orbitH_pos_and_speed_pos`,
  `orbitH_hasDerivWithinAt`, `orbitH_hasDerivAt`, `orbitH_unique`, `poincareH_zero`,
  `strictMonoOn_poincareH`, `poincareH_eq_of_mem`
* `poincareDisp`, `melnikovSlope`, `contDiffOn_poincareDisp`, `poincareDisp_zero_right`,
  `contDiffOn_melnikovSlope`, `smul_melnikovSlope_eq`, `melnikovSlope_zero_general`,
  `melnikovSlope_zero`, `tendsto_iteratedDeriv_melnikovSlope`,
  `tendsto_iteratedDeriv_le_melnikovSlope`

## Source correspondence

* `main.tex`: Section 1 (`(1.7)`–`(1.8)` and Theorem 1.1).

## Formalization Notes

None for the definitions and convergence theorems in this module.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory PaperLib Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09004

/-! ### 1. Global Picard ODE Uniqueness and Patching on `[h₁, h₂]` -/

section GlobalPoincare

private lemma polar_ode_eqOn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ε a b : ℝ) (_hab : a ≤ b)
    {H₁ H₂ : ℝ → ℝ} (hH₁_cont : ContinuousOn H₁ (Icc a b))
    (hH₂_cont : ContinuousOn H₂ (Icc a b))
    (hH₁_mem : ∀ θ ∈ Ico a b, (θ, H₁ θ, ε) ∈ polarOdeDomain f)
    (hH₁_deriv : ∀ θ ∈ Ico a b, HasDerivWithinAt H₁ (polarHSpeed f θ (H₁ θ) ε) (Ici θ) θ)
    (hH₂_deriv : ∀ θ ∈ Ico a b, HasDerivWithinAt H₂ (polarHSpeed f θ (H₂ θ) ε) (Ici θ) θ)
    (h0 : H₂ a = H₁ a) :
    EqOn H₂ H₁ (Icc a b) := by
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1, q.2, ε) ∈ polarOdeDomain f}
  have hU : IsOpen U := (isOpen_polarOdeDomain hf.continuous).preimage
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  let V : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (1, polarHSpeed f q.2.1 q.2.2 ε)
  have hV : ContDiffOn ℝ 1 V (univ ×ˢ U) := by
    have hmap : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1, q.2.2, ε)) (univ ×ˢ U) :=
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)).contDiffOn
    have hs : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ polarHSpeed f z.1 z.2.1 z.2.2)
        (polarOdeDomain f) := contDiffOn_polarHSpeed (hf.of_le (by simp))
    exact contDiffOn_const.prodMk (hs.comp hmap fun _ hq ↦ hq.2)
  have heq := Dynamics.eqOn_of_hasDerivWithinAt_Ici hU hV (a := a) (b := b)
    (continuousOn_id.prodMk hH₁_cont) (continuousOn_id.prodMk hH₂_cont) hH₁_mem
    (fun θ hθ ↦ (hasDerivAt_id θ).hasDerivWithinAt.prodMk (hH₁_deriv θ hθ))
    (fun θ hθ ↦ (hasDerivAt_id θ).hasDerivWithinAt.prodMk (hH₂_deriv θ hθ)) (Prod.ext rfl h0)
  exact fun θ hθ ↦ congrArg Prod.snd (heq hθ)

private lemma polar_ode_eqOn_backward {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ε θ₀ : ℝ)
    (hθ₀ : θ₀ ∈ Ioc 0 (2 * π)) {H₁ H₂ : ℝ → ℝ}
    (hH₁_cont : ContinuousOn H₁ (Icc 0 (2 * π)))
    (hH₂_cont : ContinuousOn H₂ (Icc 0 (2 * π)))
    (hH₁_mem : ∀ θ ∈ Icc 0 (2 * π), (θ, H₁ θ, ε) ∈ polarOdeDomain f)
    (hH₁_deriv : ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt H₁ (polarHSpeed f θ (H₁ θ) ε) (Icc 0 (2 * π)) θ)
    (hH₂_deriv : ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt H₂ (polarHSpeed f θ (H₂ θ) ε) (Icc 0 (2 * π)) θ)
    (heq : H₂ θ₀ = H₁ θ₀) :
    H₂ 0 = H₁ 0 := by
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1, q.2, ε) ∈ polarOdeDomain f}
  have hU : IsOpen U := (isOpen_polarOdeDomain hf.continuous).preimage
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  let Vb : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (-1, -polarHSpeed f q.2.1 q.2.2 ε)
  have hVb : ContDiffOn ℝ 1 Vb (univ ×ˢ U) := by
    have hmap : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1, q.2.2, ε)) (univ ×ˢ U) :=
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)).contDiffOn
    have hs : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ polarHSpeed f z.1 z.2.1 z.2.2)
        (polarOdeDomain f) := contDiffOn_polarHSpeed (hf.of_le (by simp))
    exact contDiffOn_const.prodMk (hs.comp hmap fun _ hq ↦ hq.2).neg
  let rev : ℝ → ℝ := fun t ↦ θ₀ - t
  have hmaps_full : MapsTo rev (Icc 0 θ₀) (Icc 0 (2 * π)) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1, hθ₀.2]⟩
  have hrev_deriv : ∀ t, HasDerivAt rev (-1) t := fun t ↦
    ((hasDerivAt_const t θ₀).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hrev_comp : ∀ {H : ℝ → ℝ} (hH : ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt H (polarHSpeed f θ (H θ) ε) (Icc 0 (2 * π)) θ),
      ∀ t ∈ Ico 0 θ₀, HasDerivWithinAt (fun s ↦ H (rev s))
        (-polarHSpeed f (rev t) (H (rev t)) ε) (Ici t) t := fun {H} hH t ht ↦ by
    have hmaps : MapsTo rev (Ico t θ₀) (Icc 0 (2 * π)) := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [ht.1, hs.1, hθ₀.2]⟩
    have hscomp : HasDerivWithinAt (fun s ↦ H (rev s))
        ((-1 : ℝ) • polarHSpeed f (rev t) (H (rev t)) ε) (Ico t θ₀) t :=
      (hH (rev t) (hmaps_full ⟨ht.1, ht.2.le⟩)).scomp t
        ((hrev_deriv t).hasDerivWithinAt (s := Ico t θ₀)) hmaps
    have hc : HasDerivWithinAt (fun s ↦ H (rev s))
        (-polarHSpeed f (rev t) (H (rev t)) ε) (Ico t θ₀) t :=
      hscomp.congr_deriv (neg_one_smul ℝ (polarHSpeed f (rev t) (H (rev t)) ε))
    refine hc.mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iio]
    exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)
  have hx_cont : ContinuousOn (fun t ↦ (rev t, H₁ (rev t))) (Icc 0 θ₀) :=
    (continuous_const.sub continuous_id).continuousOn.prodMk (hH₁_cont.comp
      (continuous_const.sub continuous_id).continuousOn hmaps_full)
  have hy_cont : ContinuousOn (fun t ↦ (rev t, H₂ (rev t))) (Icc 0 θ₀) :=
    (continuous_const.sub continuous_id).continuousOn.prodMk (hH₂_cont.comp
      (continuous_const.sub continuous_id).continuousOn hmaps_full)
  have heq_xy := Dynamics.eqOn_of_hasDerivWithinAt_Ici hU hVb hx_cont hy_cont
    (fun t ht ↦ hH₁_mem (rev t) (hmaps_full ⟨ht.1, ht.2.le⟩))
    (fun t ht ↦ (hrev_deriv t).hasDerivWithinAt.prodMk (hrev_comp hH₁_deriv t ht))
    (fun t ht ↦ (hrev_deriv t).hasDerivWithinAt.prodMk (hrev_comp hH₂_deriv t ht))
    (by simp [rev, heq])
  simpa [rev] using congrArg Prod.snd (heq_xy ⟨hθ₀.1.le, le_rfl⟩)

private lemma local_piece_spec {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    {ε₀ : ℝ} {U : Set ℝ} {γ : ℝ × ℝ → C(Icc (0 : ℝ) 1, ℝ)}
    (hγ_prop : ∀ p ∈ U ×ˢ Ioo (-ε₀) ε₀,
      (∀ s : Icc (0 : ℝ) 1, p.1 + γ p s ∈ Ioo (h₁ / 2) (h₂ + 1)) ∧
      (∀ s : Icc (0 : ℝ) 1, 0 < polarThetaSpeed f (2 * π * s.1) (p.1 + γ p s) p.2) ∧
      (∀ s : Icc (0 : ℝ) 1, γ p s = ∫ r in (0 : ℝ)..s, 2 * π *
        polarHSpeed f (2 * π * projIcc 0 1 zero_le_one r)
          (p.1 + γ p (projIcc 0 1 zero_le_one r)) p.2))
    {h ε : ℝ} (hh : h ∈ U) (hε : ε ∈ Ioo (-ε₀) ε₀) :
    let φ : ℝ → ℝ := fun θ ↦ h + γ (h, ε) (projIcc 0 1 zero_le_one (θ / (2 * π)))
    φ 0 = h ∧ Continuous φ ∧
      (∀ θ ∈ Icc 0 (2 * π), φ θ ∈ Ioo (h₁ / 2) (h₂ + 1) ∧
        0 < polarThetaSpeed f θ (φ θ) ε) ∧
      (∀ θ ∈ Icc 0 (2 * π), HasDerivWithinAt φ (polarHSpeed f θ (φ θ) ε) (Icc 0 (2 * π)) θ) ∧
      (∀ θ ∈ Ioo 0 (2 * π), HasDerivAt φ (polarHSpeed f θ (φ θ) ε) θ) := by
  intro φ
  obtain ⟨hbnd, hspd, hint⟩ := hγ_prop (h, ε) ⟨hh, hε⟩
  have hproj0 : projIcc 0 1 zero_le_one (0 / (2 * π)) = ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    rw [zero_div]; exact projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)
  have hφ0 : φ 0 = h := by
    dsimp only [φ]
    rw [hproj0, hint ⟨0, left_mem_Icc.2 zero_le_one⟩]
    simp
  have hφ_cont : Continuous φ := continuous_const.add
    ((γ (h, ε)).continuous.comp (continuous_projIcc.comp (continuous_id.div_const (2 * π))))
  have hmem_Icc : ∀ {θ : ℝ}, θ ∈ Icc 0 (2 * π) → θ / (2 * π) ∈ Icc (0 : ℝ) 1 := fun {θ} hθ ↦
    ⟨div_nonneg hθ.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 hθ.2⟩
  have hφ_prop : ∀ θ ∈ Icc 0 (2 * π), φ θ ∈ Ioo (h₁ / 2) (h₂ + 1) ∧
      0 < polarThetaSpeed f θ (φ θ) ε := fun θ hθ ↦ by
    let s : Icc (0 : ℝ) 1 := ⟨θ / (2 * π), hmem_Icc hθ⟩
    have hproj : projIcc 0 1 zero_le_one (θ / (2 * π)) = s :=
      projIcc_of_mem zero_le_one (hmem_Icc hθ)
    have hφs : φ θ = h + γ (h, ε) s := by simp only [φ, hproj]
    rw [hφs]
    refine ⟨hbnd s, ?_⟩
    simpa only [show 2 * π * s.1 = θ from mul_div_cancel₀ θ Real.two_pi_pos.ne'] using hspd s
  let F : ℝ → ℝ := fun r ↦ 2 * π * polarHSpeed f (2 * π * projIcc 0 1 zero_le_one r)
    (h + γ (h, ε) (projIcc 0 1 zero_le_one r)) ε
  have hF_cont : Continuous F := by
    have hdom : ∀ r : ℝ, (2 * π * (projIcc 0 1 zero_le_one r : ℝ),
        h + γ (h, ε) (projIcc 0 1 zero_le_one r), ε) ∈ polarOdeDomain f := fun r ↦ by
      let s := projIcc 0 1 zero_le_one r
      rw [polarOdeDomain_def]
      exact ⟨(half_pos hh₁).trans (hbnd s).1, (hspd s).ne'⟩
    have hpath : Continuous (fun r : ℝ ↦ (2 * π * (projIcc 0 1 zero_le_one r : ℝ),
        h + γ (h, ε) (projIcc 0 1 zero_le_one r), ε)) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)).prodMk
        ((continuous_const.add ((γ (h, ε)).continuous.comp continuous_projIcc)).prodMk
          continuous_const)
    have hhs : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ polarHSpeed f z.1 z.2.1 z.2.2)
        (polarOdeDomain f) :=
      (contDiffOn_polarHSpeed (m := 0) (contDiff_zero.mpr hf.continuous)).continuousOn
    exact continuous_const.mul (hhs.comp_continuous hpath hdom)
  let ψ : ℝ → ℝ := fun θ ↦ h + ∫ r in (0 : ℝ)..(θ / (2 * π)), F r
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ (F (θ / (2 * π)) * (2 * π)⁻¹) θ := fun θ ↦ by
    have hi : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, F r) (F (θ / (2 * π))) (θ / (2 * π)) :=
      intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 (θ / (2 * π)))
        (hF_cont.stronglyMeasurableAtFilter volume (𝓝 (θ / (2 * π)))) hF_cont.continuousAt
    simpa [ψ] using (hi.comp θ ((hasDerivAt_id θ).div_const (2 * π))).const_add h
  have hφ_eq_ψ : EqOn φ ψ (Icc 0 (2 * π)) := fun α hα ↦ by
    let s : Icc (0 : ℝ) 1 := ⟨α / (2 * π), hmem_Icc hα⟩
    have hproj : projIcc 0 1 zero_le_one (α / (2 * π)) = s :=
      projIcc_of_mem zero_le_one (hmem_Icc hα)
    dsimp only [φ, ψ]
    rw [hproj, hint s]
  have hφ_within : ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt φ (polarHSpeed f θ (φ θ) ε) (Icc 0 (2 * π)) θ := fun θ hθ ↦ by
    have hs_mem := hmem_Icc hθ
    have hproj : projIcc 0 1 zero_le_one (θ / (2 * π)) = ⟨θ / (2 * π), hs_mem⟩ :=
      projIcc_of_mem zero_le_one hs_mem
    have hderiv_val : F (θ / (2 * π)) * (2 * π)⁻¹ = polarHSpeed f θ (φ θ) ε := by
      dsimp only [F, φ]
      rw [hproj]
      have h2pi : 2 * π * (θ / (2 * π)) = θ := mul_div_cancel₀ θ Real.two_pi_pos.ne'
      change 2 * π * polarHSpeed f (2 * π * (θ / (2 * π)))
        (h + γ (h, ε) ⟨θ / (2 * π), hs_mem⟩) ε * (2 * π)⁻¹ = _
      rw [h2pi]
      field_simp [Real.two_pi_pos.ne']
    exact ((hψ_deriv θ).hasDerivWithinAt.congr hφ_eq_ψ (hφ_eq_ψ hθ)).congr_deriv hderiv_val
  refine ⟨hφ0, hφ_cont, hφ_prop, hφ_within, fun θ hθ ↦ ?_⟩
  exact (hφ_within θ ⟨hθ.1.le, hθ.2.le⟩).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)

private lemma exists_picard_cover {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂) :
    ∃ (W : Set ℝ) (εStar : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ),
      IsOpen W ∧ Icc h₁ h₂ ⊆ W ∧ W ⊆ Ioo (h₁ * 3 / 4) (h₂ + 1 / 2) ∧ 0 < εStar ∧
      (∀ h₀ ∈ W, ∃ U ⊆ W, IsOpen U ∧ h₀ ∈ U ∧
        ∃ γ : ℝ × ℝ → C(Icc (0 : ℝ) 1, ℝ),
          ContDiffOn ℝ ∞ γ (U ×ˢ Ioo (-εStar) εStar) ∧
          (∀ h ∈ U, ∀ ε ∈ Ioo (-εStar) εStar, ∀ θ ∈ Icc 0 (2 * π),
            Φ h ε θ = h + γ (h, ε) (projIcc 0 1 zero_le_one (θ / (2 * π))))) ∧
      (∀ h ∈ W, ∀ ε ∈ Ioo (-εStar) εStar,
        Φ h ε 0 = h ∧ Continuous (Φ h ε) ∧
        (∀ θ ∈ Icc 0 (2 * π), Φ h ε θ ∈ Ioo (h₁ / 2) (h₂ + 1)) ∧
        (∀ θ ∈ Icc 0 (2 * π), 0 < polarThetaSpeed f θ (Φ h ε θ) ε) ∧
        (∀ θ ∈ Icc 0 (2 * π), HasDerivWithinAt (Φ h ε)
          (polarHSpeed f θ (Φ h ε θ) ε) (Icc 0 (2 * π)) θ) ∧
        (∀ θ ∈ Ioo 0 (2 * π), HasDerivAt (Φ h ε)
          (polarHSpeed f θ (Φ h ε θ) ε) θ)) := by
  classical
  let box : ∀ x : Icc h₁ h₂, _ := fun x ↦ exists_local_picard_box hf hh₁ x.2
  let U : Icc h₁ h₂ → Set ℝ := fun x ↦ (box x).choose
  let εb : Icc h₁ h₂ → ℝ := fun x ↦ (box x).choose_spec.choose
  let γ : Icc h₁ h₂ → ℝ × ℝ → C(Icc (0 : ℝ) 1, ℝ) :=
    fun x ↦ (box x).choose_spec.choose_spec.choose
  have hbox_spec : ∀ x : Icc h₁ h₂, IsOpen (U x) ∧ x.1 ∈ U x ∧ 0 < εb x ∧
      U x ⊆ Ioo (h₁ * 3 / 4) (h₂ + 1 / 2) ∧
      ContDiffOn ℝ ∞ (γ x) (U x ×ˢ Ioo (-εb x) (εb x)) ∧
      (∀ p ∈ U x ×ˢ Ioo (-εb x) (εb x),
        (∀ s : Icc (0 : ℝ) 1, p.1 + γ x p s ∈ Ioo (h₁ / 2) (h₂ + 1)) ∧
        (∀ s : Icc (0 : ℝ) 1, 0 < polarThetaSpeed f (2 * π * s.1) (p.1 + γ x p s) p.2) ∧
        (∀ s : Icc (0 : ℝ) 1, γ x p s = ∫ r in (0 : ℝ)..s, 2 * π *
          polarHSpeed f (2 * π * projIcc 0 1 zero_le_one r)
            (p.1 + γ x p (projIcc 0 1 zero_le_one r)) p.2)) :=
    fun x ↦ (box x).choose_spec.choose_spec.choose_spec
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover U (fun x ↦ (hbox_spec x).1)
    fun h hh ↦ mem_iUnion.mpr ⟨⟨h, hh⟩, (hbox_spec ⟨h, hh⟩).2.1⟩
  have ht_ne : t.Nonempty := by
    have hh1 : h₁ ∈ ⋃ x ∈ t, U x := ht_cov ⟨le_rfl, hh₁₂⟩
    rw [mem_iUnion₂] at hh1
    exact ⟨hh1.choose, hh1.choose_spec.1⟩
  let W : Set ℝ := ⋃ x ∈ t, U x
  let εStar : ℝ := t.inf' ht_ne εb
  have hW_open : IsOpen W := isOpen_biUnion fun x _ ↦ (hbox_spec x).1
  have hW_sub : W ⊆ Ioo (h₁ * 3 / 4) (h₂ + 1 / 2) :=
    iUnion₂_subset fun x _ ↦ (hbox_spec x).2.2.2.1
  have hεStar_pos : 0 < εStar := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ (hbox_spec x).2.2.1
  have hεStar_le : ∀ x ∈ t, εStar ≤ εb x := fun x hx ↦ Finset.inf'_le εb hx
  let Φ : ℝ → ℝ → ℝ → ℝ := fun h ε θ ↦
    if hh : ∃ x ∈ t, h ∈ U x then
      h + γ (Classical.choose hh) (h, ε) (projIcc 0 1 zero_le_one (θ / (2 * π)))
    else h
  have hpiece : ∀ x ∈ t, ∀ h ∈ U x, ∀ ε ∈ Ioo (-εStar) εStar,
      let φ : ℝ → ℝ := fun θ ↦ h + γ x (h, ε) (projIcc 0 1 zero_le_one (θ / (2 * π)))
      φ 0 = h ∧ Continuous φ ∧
        (∀ θ ∈ Icc 0 (2 * π), φ θ ∈ Ioo (h₁ / 2) (h₂ + 1) ∧
          0 < polarThetaSpeed f θ (φ θ) ε) ∧
        (∀ θ ∈ Icc 0 (2 * π), HasDerivWithinAt φ (polarHSpeed f θ (φ θ) ε) (Icc 0 (2 * π)) θ) ∧
        (∀ θ ∈ Ioo 0 (2 * π), HasDerivAt φ (polarHSpeed f θ (φ θ) ε) θ) := fun x hx h hh ε hε ↦
    local_piece_spec hf hh₁ (hbox_spec x).2.2.2.2.2 hh
      ⟨(neg_le_neg (hεStar_le x hx)).trans_lt hε.1, hε.2.trans_le (hεStar_le x hx)⟩
  have hΦ_eq_piece : ∀ x ∈ t, ∀ h ∈ U x, ∀ ε ∈ Ioo (-εStar) εStar, ∀ θ ∈ Icc 0 (2 * π),
      Φ h ε θ = h + γ x (h, ε) (projIcc 0 1 zero_le_one (θ / (2 * π))) := by
    intro x hx h hh ε hε θ hθ
    have hex : ∃ y ∈ t, h ∈ U y := ⟨x, hx, hh⟩
    dsimp only [Φ]
    rw [dite_eq_left hex]
    let y := Classical.choose hex
    have hy : y ∈ t := (Classical.choose_spec hex).1
    have hhy : h ∈ U y := (Classical.choose_spec hex).2
    obtain ⟨hx0, hx_cont, hx_prop, hx_deriv, _⟩ := hpiece x hx h hh ε hε
    obtain ⟨hy0, hy_cont, _, hy_deriv, _⟩ := hpiece y hy h hhy ε hε
    refine (polar_ode_eqOn hf ε 0 (2 * π) Real.two_pi_pos.le hx_cont.continuousOn
      hy_cont.continuousOn (fun α hα ↦ ?_) (fun α hα ↦ ?_) (fun α hα ↦ ?_)
      (hy0.trans hx0.symm)) hθ
    · have hp := hx_prop α ⟨hα.1, hα.2.le⟩
      rw [polarOdeDomain_def]
      exact ⟨(half_pos hh₁).trans hp.1.1, hp.2.ne'⟩
    · exact (hx_deriv α ⟨hα.1, hα.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ici α) (Iic_mem_nhds hα.2)) fun _ hz ↦ ⟨hα.1.trans hz.1, hz.2⟩)
    · exact (hy_deriv α ⟨hα.1, hα.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ici α) (Iic_mem_nhds hα.2)) fun _ hz ↦ ⟨hα.1.trans hz.1, hz.2⟩)
  refine ⟨W, εStar, Φ, hW_open, ht_cov, hW_sub, hεStar_pos, ?_, ?_⟩
  · intro h₀ hh₀
    have hh₀' : h₀ ∈ ⋃ x ∈ t, U x := hh₀
    rw [mem_iUnion₂] at hh₀'
    obtain ⟨x, hxt, hh₀x⟩ := hh₀'
    refine ⟨U x, subset_biUnion_of_mem hxt, (hbox_spec x).1, hh₀x, γ x, ?_, ?_⟩
    · exact (hbox_spec x).2.2.2.2.1.mono fun p hp ↦ ⟨hp.1,
        ⟨(neg_le_neg (hεStar_le x hxt)).trans_lt hp.2.1, hp.2.2.trans_le (hεStar_le x hxt)⟩⟩
    · exact fun h hh ε hε θ hθ ↦ hΦ_eq_piece x hxt h hh ε hε θ hθ
  · intro h hh ε hε
    have hh' : ∃ x ∈ t, h ∈ U x := by
      change h ∈ ⋃ x ∈ t, U x at hh
      simpa only [mem_iUnion₂, exists_prop] using hh
    have hΦ_fun : Φ h ε = fun θ ↦ h + γ (Classical.choose hh') (h, ε)
        (projIcc 0 1 zero_le_one (θ / (2 * π))) := by
      ext θ; dsimp only [Φ]; exact dite_eq_left hh'
    rw [hΦ_fun]
    rcases hpiece (Classical.choose hh') (Classical.choose_spec hh').1 h
      (Classical.choose_spec hh').2 ε hε with ⟨h0, hc, hprop, hdw, hda⟩
    exact ⟨h0, hc, fun θ hθ ↦ (hprop θ hθ).1, fun θ hθ ↦ (hprop θ hθ).2, hdw, hda⟩

private def picardTriple (f : ℝ → ℝ) (h₁ h₂ : ℝ) : Set ℝ × ℝ × (ℝ → ℝ → ℝ → ℝ) :=
  @dite _ (ContDiff ℝ ∞ f ∧ 0 < h₁ ∧ h₁ ≤ h₂) (Classical.propDecidable _)
    (fun h ↦ let c := exists_picard_cover h.1 h.2.1 h.2.2
      (c.choose, c.choose_spec.choose, c.choose_spec.choose_spec.choose))
    (fun _ ↦ (∅, 1, fun h _ _ ↦ h))

/-- Open energy domain `W` containing `[h₁, h₂]` on which the smooth Poincaré return map
`poincareH f h₁ h₂` is defined. -/
def poincareDomain (f : ℝ → ℝ) (h₁ h₂ : ℝ) : Set ℝ := (picardTriple f h₁ h₂).1

/-- Positive perturbation strip radius `ε* > 0` associated with `poincareDomain f h₁ h₂`. -/
def poincareEps (f : ℝ → ℝ) (h₁ h₂ : ℝ) : ℝ := (picardTriple f h₁ h₂).2.1

/-- Orbital energy `H(θ; h, ε)` solving `dH/dθ = polarHSpeed f θ H ε` with `H(0) = h`. -/
def orbitH (f : ℝ → ℝ) (h₁ h₂ h ε θ : ℝ) : ℝ := (picardTriple f h₁ h₂).2.2 h ε θ

/-- Smooth Poincaré return map `P(h, ε) = orbitH f h₁ h₂ h ε (2 * π)` on `Γ_h` from `θ = 0` to
`θ = 2π`. -/
def poincareH (f : ℝ → ℝ) (h₁ h₂ h ε : ℝ) : ℝ := orbitH f h₁ h₂ h ε (2 * π)

lemma poincareH_def (f : ℝ → ℝ) (h₁ h₂ h ε : ℝ) :
    poincareH f h₁ h₂ h ε = orbitH f h₁ h₂ h ε (2 * π) := by rw [poincareH]

lemma orbitH_two_pi (f : ℝ → ℝ) (h₁ h₂ h ε : ℝ) :
    orbitH f h₁ h₂ h ε (2 * π) = poincareH f h₁ h₂ h ε := by rw [poincareH_def]

private lemma nonempty_poincareDomain_props {f : ℝ → ℝ} {h₁ h₂ h : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) : ContDiff ℝ ∞ f ∧ 0 < h₁ ∧ h₁ ≤ h₂ := by
  classical
  by_contra hnot
  have h_empty : poincareDomain f h₁ h₂ = ∅ := by
    simp only [poincareDomain, picardTriple, dite_eq_right hnot]
  rw [h_empty] at hh
  exact hh

lemma isOpen_poincareDomain (f : ℝ → ℝ) (h₁ h₂ : ℝ) : IsOpen (poincareDomain f h₁ h₂) := by
  classical
  by_cases hcond : ContDiff ℝ ∞ f ∧ 0 < h₁ ∧ h₁ ≤ h₂
  · simp only [poincareDomain, picardTriple, dite_eq_left hcond]
    exact (exists_picard_cover hcond.1 hcond.2.1 hcond.2.2).choose_spec.choose_spec.choose_spec.1
  · simp only [poincareDomain, picardTriple, dite_eq_right hcond, isOpen_empty]

lemma poincareEps_pos (f : ℝ → ℝ) (h₁ h₂ : ℝ) : 0 < poincareEps f h₁ h₂ := by
  classical
  by_cases hcond : ContDiff ℝ ∞ f ∧ 0 < h₁ ∧ h₁ ≤ h₂
  · simp only [poincareEps, picardTriple, dite_eq_left hcond]
    exact (exists_picard_cover hcond.1 hcond.2.1
      hcond.2.2).choose_spec.choose_spec.choose_spec.2.2.2.1
  · simp only [poincareEps, picardTriple, dite_eq_right hcond, zero_lt_one]

lemma poincareDomain_subset (f : ℝ → ℝ) (h₁ h₂ : ℝ) :
    poincareDomain f h₁ h₂ ⊆ Ioo (h₁ * 3 / 4) (h₂ + 1 / 2) := by
  classical
  by_cases hcond : ContDiff ℝ ∞ f ∧ 0 < h₁ ∧ h₁ ≤ h₂
  · simp only [poincareDomain, picardTriple, dite_eq_left hcond]
    exact (exists_picard_cover hcond.1 hcond.2.1
      hcond.2.2).choose_spec.choose_spec.choose_spec.2.2.1
  · simp only [poincareDomain, picardTriple, dite_eq_right hcond, empty_subset]

lemma Icc_subset_poincareDomain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂) : Icc h₁ h₂ ⊆ poincareDomain f h₁ h₂ := by
  have hcond : ContDiff ℝ ∞ f ∧ 0 < h₁ ∧ h₁ ≤ h₂ := ⟨hf, hh₁, hh₁₂⟩
  simp only [poincareDomain, picardTriple, dite_eq_left hcond]
  exact (exists_picard_cover hcond.1 hcond.2.1
    hcond.2.2).choose_spec.choose_spec.choose_spec.2.1

private lemma orbitH_local_box {f : ℝ → ℝ} {h₁ h₂ h₀ : ℝ} (hh₀ : h₀ ∈ poincareDomain f h₁ h₂) :
    ∃ U ⊆ poincareDomain f h₁ h₂, IsOpen U ∧ h₀ ∈ U ∧
      ∃ γ : ℝ × ℝ → C(Icc (0 : ℝ) 1, ℝ),
        ContDiffOn ℝ ∞ γ (U ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) ∧
        ∀ h ∈ U, ∀ ε ∈ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂), ∀ θ ∈ Icc 0 (2 * π),
          orbitH f h₁ h₂ h ε θ = h + γ (h, ε) (projIcc 0 1 zero_le_one (θ / (2 * π))) := by
  have hcond := nonempty_poincareDomain_props hh₀
  simp only [poincareDomain, poincareEps, orbitH, picardTriple, dite_eq_left hcond] at hh₀ ⊢
  exact (exists_picard_cover hcond.1 hcond.2.1
    hcond.2.2).choose_spec.choose_spec.choose_spec.2.2.2.2.1 h₀ hh₀

private lemma orbitH_spec {f : ℝ → ℝ} {h₁ h₂ h ε : ℝ} (hh : h ∈ poincareDomain f h₁ h₂)
    (hε : |ε| < poincareEps f h₁ h₂) :
    orbitH f h₁ h₂ h ε 0 = h ∧ Continuous (orbitH f h₁ h₂ h ε) ∧
      (∀ θ ∈ Icc 0 (2 * π), orbitH f h₁ h₂ h ε θ ∈ Ioo (h₁ / 2) (h₂ + 1)) ∧
      (∀ θ ∈ Icc 0 (2 * π), 0 < polarThetaSpeed f θ (orbitH f h₁ h₂ h ε θ) ε) ∧
      (∀ θ ∈ Icc 0 (2 * π), HasDerivWithinAt (orbitH f h₁ h₂ h ε)
        (polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε) (Icc 0 (2 * π)) θ) ∧
      (∀ θ ∈ Ioo 0 (2 * π), HasDerivAt (orbitH f h₁ h₂ h ε)
        (polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε) θ) := by
  have hcond := nonempty_poincareDomain_props hh
  have hε_mem : ε ∈ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂) := abs_lt.mp hε
  have horb : orbitH f h₁ h₂ h ε = (picardTriple f h₁ h₂).2.2 h ε := by ext θ; rw [orbitH]
  rw [horb]
  simp only [poincareDomain, poincareEps, picardTriple, dite_eq_left hcond] at hh hε_mem ⊢
  exact (exists_picard_cover hcond.1 hcond.2.1
    hcond.2.2).choose_spec.choose_spec.choose_spec.2.2.2.2.2 h hh ε hε_mem

/-- Initial condition `orbitH f h₁ h₂ h ε 0 = h`. -/
theorem orbitH_zero {f : ℝ → ℝ} {h₁ h₂ h ε : ℝ} (hh : h ∈ poincareDomain f h₁ h₂)
    (hε : |ε| < poincareEps f h₁ h₂) : orbitH f h₁ h₂ h ε 0 = h := (orbitH_spec hh hε).1

lemma orbitH_continuous {f : ℝ → ℝ} {h₁ h₂ h ε : ℝ} (hh : h ∈ poincareDomain f h₁ h₂)
    (hε : |ε| < poincareEps f h₁ h₂) : Continuous (orbitH f h₁ h₂ h ε) := (orbitH_spec hh hε).2.1

/-- Energy bounds `orbitH ... θ ∈ (h₁ / 2, h₂ + 1)` and positive angular velocity
`polarThetaSpeed > 0` along the trajectory for `θ ∈ [0, 2π]`. -/
theorem orbitH_pos_and_speed_pos {f : ℝ → ℝ} {h₁ h₂ h ε θ : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) (hε : |ε| < poincareEps f h₁ h₂)
    (hθ : θ ∈ Icc 0 (2 * π)) :
    orbitH f h₁ h₂ h ε θ ∈ Ioo (h₁ / 2) (h₂ + 1) ∧
      0 < polarThetaSpeed f θ (orbitH f h₁ h₂ h ε θ) ε :=
  ⟨(orbitH_spec hh hε).2.2.1 θ hθ, (orbitH_spec hh hε).2.2.2.1 θ hθ⟩

/-- On `[0, 2π]`, `orbitH` satisfies the polar energy ODE within `[0, 2π]`. -/
theorem orbitH_hasDerivWithinAt {f : ℝ → ℝ} {h₁ h₂ h ε θ : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) (hε : |ε| < poincareEps f h₁ h₂)
    (hθ : θ ∈ Icc 0 (2 * π)) :
    HasDerivWithinAt (orbitH f h₁ h₂ h ε)
      (polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε) (Icc 0 (2 * π)) θ :=
  (orbitH_spec hh hε).2.2.2.2.1 θ hθ

/-- On `(0, 2π)`, `orbitH` satisfies `HasDerivAt` for the polar energy ODE. -/
theorem orbitH_hasDerivAt {f : ℝ → ℝ} {h₁ h₂ h ε θ : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) (hε : |ε| < poincareEps f h₁ h₂)
    (hθ : θ ∈ Ioo 0 (2 * π)) :
    HasDerivAt (orbitH f h₁ h₂ h ε) (polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε) θ :=
  (orbitH_spec hh hε).2.2.2.2.2 θ hθ

/-- Smoothness (`ContDiffOn ℝ ∞`) of the patched Poincaré return map `(h, ε) ↦ poincareH h ε` on
`poincareDomain f h₁ h₂ ×ˢ (-poincareEps f h₁ h₂, poincareEps f h₁ h₂)`. -/
theorem contDiffOn_poincareH (f : ℝ → ℝ) (h₁ h₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ poincareH f h₁ h₂ q.1 q.2)
      (poincareDomain f h₁ h₂ ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) := by
  intro q hq
  obtain ⟨U, _, hU_open, hq1U, γ, hγ_cd, hΦ⟩ := orbitH_local_box hq.1
  let s1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hproj1 : projIcc 0 1 zero_le_one (2 * π / (2 * π)) = s1 := by
    rw [div_self Real.two_pi_pos.ne']
    exact projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)
  have hγ_eval : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ γ p s1)
      (U ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) := by
    let ev : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s1
    have heq : (fun p : ℝ × ℝ ↦ γ p s1) = ⇑ev ∘ γ := by
      ext p; simp [ev, ContinuousMap.evalCLM_apply]
    rw [heq]; exact ev.contDiff.comp_contDiffOn hγ_cd
  have hloc_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 + γ p s1)
      (U ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) := contDiffOn_fst.add hγ_eval
  have hO_open : IsOpen (U ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) :=
    hU_open.prod isOpen_Ioo
  have hqO : q ∈ U ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂) := ⟨hq1U, hq.2⟩
  have hev : (fun p : ℝ × ℝ ↦ poincareH f h₁ h₂ p.1 p.2) =ᶠ[𝓝 q]
      (fun p : ℝ × ℝ ↦ p.1 + γ p s1) :=
    Filter.Eventually.mono (hO_open.mem_nhds hqO) fun p hp ↦ by
      dsimp only
      rw [poincareH_def, hΦ p.1 hp.1 p.2 hp.2 (2 * π) ⟨Real.two_pi_pos.le, le_rfl⟩, hproj1]
  exact ((hloc_cd.contDiffAt (hO_open.mem_nhds hqO)).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Global uniqueness on `[0, 2π]` for any continuous right-derivative solution `H` of the polar
energy ODE starting at `H 0 = h`. -/
theorem orbitH_unique {f : ℝ → ℝ} {h₁ h₂ h ε : ℝ} (hh : h ∈ poincareDomain f h₁ h₂)
    (hε : |ε| < poincareEps f h₁ h₂) {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 0 (2 * π))) (hH0 : H 0 = h)
    (hH_deriv : ∀ θ ∈ Ico 0 (2 * π),
      HasDerivWithinAt H (polarHSpeed f θ (H θ) ε) (Ici θ) θ) :
    EqOn H (orbitH f h₁ h₂ h ε) (Icc 0 (2 * π)) := by
  have hcond := nonempty_poincareDomain_props hh
  refine polar_ode_eqOn hcond.1 ε 0 (2 * π) Real.two_pi_pos.le
    (orbitH_continuous hh hε).continuousOn hH_cont (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_) hH_deriv
    (by rw [hH0, orbitH_zero hh hε])
  · have hpos := orbitH_pos_and_speed_pos hh hε ⟨hθ.1, hθ.2.le⟩
    rw [polarOdeDomain_def]
    exact ⟨(half_pos hcond.2.1).trans hpos.1.1, hpos.2.ne'⟩
  · exact (orbitH_hasDerivWithinAt hh hε ⟨hθ.1, hθ.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici θ) (Iic_mem_nhds hθ.2))
        fun _ hz ↦ ⟨hθ.1.trans hz.1, hz.2⟩)

/-- Unperturbed return map identity `poincareH f h₁ h₂ h 0 = h` on `poincareDomain f h₁ h₂`. -/
theorem poincareH_zero {f : ℝ → ℝ} {h₁ h₂ h : ℝ} (hh : h ∈ poincareDomain f h₁ h₂) :
    poincareH f h₁ h₂ h 0 = h := by
  have h0_eps : |(0 : ℝ)| < poincareEps f h₁ h₂ := by rw [abs_zero]; exact poincareEps_pos f h₁ h₂
  have heq := orbitH_unique hh h0_eps (continuousOn_const (c := h)) rfl fun θ _ ↦ by
    simpa only [polarHSpeed_zero] using (hasDerivAt_const θ h).hasDerivWithinAt
  exact (heq ⟨Real.two_pi_pos.le, le_rfl⟩).symm

/-- Strict monotonicity of the Poincaré return map `h ↦ poincareH f h₁ h₂ h ε` on
`poincareDomain f h₁ h₂` for `|ε| < poincareEps f h₁ h₂`. -/
theorem strictMonoOn_poincareH {f : ℝ → ℝ} {h₁ h₂ ε : ℝ}
    (hε : |ε| < poincareEps f h₁ h₂) :
    StrictMonoOn (fun h ↦ poincareH f h₁ h₂ h ε) (poincareDomain f h₁ h₂) := by
  intro ha hha hb hhb hab
  by_contra hle
  have hle' : poincareH f h₁ h₂ hb ε ≤ poincareH f h₁ h₂ ha ε := not_lt.mp hle
  let d : ℝ → ℝ := fun θ ↦ orbitH f h₁ h₂ hb ε θ - orbitH f h₁ h₂ ha ε θ
  have hd_cont : ContinuousOn d (Icc 0 (2 * π)) :=
    ((orbitH_continuous hhb hε).sub (orbitH_continuous hha hε)).continuousOn
  have hd0 : 0 < d 0 := by
    dsimp only [d]; rw [orbitH_zero hhb hε, orbitH_zero hha hε]; exact sub_pos.mpr hab
  have hd2pi : d (2 * π) ≤ 0 := by
    dsimp only [d]; rw [orbitH_two_pi, orbitH_two_pi]; exact sub_nonpos.mpr hle'
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_eq⟩ :=
    intermediate_value_Icc' Real.two_pi_pos.le hd_cont ⟨hd2pi, hd0.le⟩
  have hθ₀_ne0 : θ₀ ≠ 0 := fun h0 ↦ by rw [h0] at hθ₀_eq; linarith
  have hθ₀_Ioc : θ₀ ∈ Ioc 0 (2 * π) := ⟨lt_of_le_of_ne hθ₀_Icc.1 hθ₀_ne0.symm, hθ₀_Icc.2⟩
  have hcond := nonempty_poincareDomain_props hha
  have h0_eq := polar_ode_eqOn_backward hcond.1 ε θ₀ hθ₀_Ioc
    (orbitH_continuous hha hε).continuousOn (orbitH_continuous hhb hε).continuousOn
    (fun θ hθ ↦ by
      have hpos := orbitH_pos_and_speed_pos hha hε hθ
      rw [polarOdeDomain_def]
      exact ⟨(half_pos hcond.2.1).trans hpos.1.1, hpos.2.ne'⟩)
    (fun θ hθ ↦ orbitH_hasDerivWithinAt hha hε hθ)
    (fun θ hθ ↦ orbitH_hasDerivWithinAt hhb hε hθ) (sub_eq_zero.mp hθ₀_eq)
  rw [orbitH_zero hhb hε, orbitH_zero hha hε] at h0_eq
  linarith

/-- Interval independence (gluing) of `orbitH` across overlapping energy boxes. -/
theorem orbitH_eq_of_mem {f : ℝ → ℝ} {h₁ h₂ h₁' h₂' h ε : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) (hh' : h ∈ poincareDomain f h₁' h₂')
    (hε : |ε| < poincareEps f h₁ h₂) (hε' : |ε| < poincareEps f h₁' h₂') :
    EqOn (orbitH f h₁ h₂ h ε) (orbitH f h₁' h₂' h ε) (Icc 0 (2 * π)) :=
  orbitH_unique hh' hε' (orbitH_continuous hh hε).continuousOn (orbitH_zero hh hε)
    fun θ hθ ↦ (orbitH_hasDerivWithinAt hh hε ⟨hθ.1, hθ.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici θ) (Iic_mem_nhds hθ.2))
        fun _ hz ↦ ⟨hθ.1.trans hz.1, hz.2⟩)

/-- Interval independence (gluing) of `poincareH` across overlapping energy boxes. -/
theorem poincareH_eq_of_mem {f : ℝ → ℝ} {h₁ h₂ h₁' h₂' h ε : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) (hh' : h ∈ poincareDomain f h₁' h₂')
    (hε : |ε| < poincareEps f h₁ h₂) (hε' : |ε| < poincareEps f h₁' h₂') :
    poincareH f h₁ h₂ h ε = poincareH f h₁' h₂' h ε :=
  orbitH_eq_of_mem hh hh' hε hε' ⟨Real.two_pi_pos.le, le_rfl⟩

end GlobalPoincare

/-! ### 2. Hadamard Desingularization, Abelian Integral Limit, and Uniform `C^N` Convergence -/

section MelnikovSlope

/-- Poincaré displacement function `R(h, ε) = P(h, ε) - h`. -/
def poincareDisp (f : ℝ → ℝ) (h₁ h₂ : ℝ) (q : ℝ × ℝ) : ℝ :=
  poincareH f h₁ h₂ q.1 q.2 - q.1

lemma poincareDisp_def (f : ℝ → ℝ) (h₁ h₂ : ℝ) (q : ℝ × ℝ) :
    poincareDisp f h₁ h₂ q = poincareH f h₁ h₂ q.1 q.2 - q.1 := by
  rw [poincareDisp]

@[simp]
lemma poincareDisp_apply (f : ℝ → ℝ) (h₁ h₂ h ε : ℝ) :
    poincareDisp f h₁ h₂ (h, ε) = poincareH f h₁ h₂ h ε - h := by
  rw [poincareDisp_def]

/-- Hadamard-desingularized Melnikov slope
`G(h, ε) = ∫₀¹ ∂_ε R(h, τ ε) dτ = Dynamics.hadamardDividedSlope (poincareDisp f h₁ h₂) (h, ε)`. -/
def melnikovSlope (f : ℝ → ℝ) (h₁ h₂ : ℝ) (q : ℝ × ℝ) : ℝ :=
  Dynamics.hadamardDividedSlope (poincareDisp f h₁ h₂) q

lemma melnikovSlope_def (f : ℝ → ℝ) (h₁ h₂ : ℝ) (q : ℝ × ℝ) :
    melnikovSlope f h₁ h₂ q = Dynamics.hadamardDividedSlope (poincareDisp f h₁ h₂) q := by
  rw [melnikovSlope]

theorem contDiffOn_poincareDisp (f : ℝ → ℝ) (h₁ h₂ : ℝ) :
    ContDiffOn ℝ ∞ (poincareDisp f h₁ h₂)
      (poincareDomain f h₁ h₂ ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) :=
  (contDiffOn_poincareH f h₁ h₂).sub contDiffOn_fst

theorem poincareDisp_zero_right {f : ℝ → ℝ} {h₁ h₂ h : ℝ} (hh : h ∈ poincareDomain f h₁ h₂) :
    poincareDisp f h₁ h₂ (h, 0) = 0 := by
  rw [poincareDisp_apply, poincareH_zero hh, sub_self]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `melnikovSlope` on the open product strip
`poincareDomain f h₁ h₂ ×ˢ (-poincareEps f h₁ h₂, poincareEps f h₁ h₂)`. -/
theorem contDiffOn_melnikovSlope (f : ℝ → ℝ) (h₁ h₂ : ℝ) :
    ContDiffOn ℝ ∞ (melnikovSlope f h₁ h₂)
      (poincareDomain f h₁ h₂ ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) := by
  let W := poincareDomain f h₁ h₂
  let δ := poincareEps f h₁ h₂
  let Ω : Set (ℝ × ℝ) := W ×ˢ Ioo (-δ) δ
  have hW : IsOpen W := isOpen_poincareDomain f h₁ h₂
  have hΩ : IsOpen Ω := hW.prod isOpen_Ioo
  have hR : ContDiffOn ℝ ∞ (poincareDisp f h₁ h₂) Ω := contDiffOn_poincareDisp f h₁ h₂
  have hDR : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fderiv ℝ (poincareDisp f h₁ h₂)) Ω :=
    hR.fderiv_of_isOpen hΩ (m := (⊤ : ℕ∞)) (by simp)
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q τ ↦ fderiv ℝ (poincareDisp f h₁ h₂) (q.1, τ * q.2) (0, 1)
  have hmaps : MapsTo (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2 * p.1.2)) (Ω ×ˢ Icc (0 : ℝ) 1) Ω := by
    rintro ⟨⟨h, ε⟩, τ⟩ ⟨⟨hh, hε⟩, hτ⟩
    have hmul : |τ * ε| ≤ |ε| := by
      rw [abs_mul, abs_of_nonneg hτ.1]; exact mul_le_of_le_one_left (abs_nonneg ε) hτ.2
    exact ⟨hh, abs_lt.mp (hmul.trans_lt (abs_lt.mpr hε))⟩
  have hF_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Function.uncurry F) (Ω ×ˢ Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hDR.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn hmaps))
  have h_param : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ ∫ τ in Ioc (0 : ℝ) 1, F q τ) Ω :=
    hF_smooth.parametric_integral hΩ isCompact_Icc Ioc_subset_Icc_self (by simp)
  refine h_param.congr fun q hq ↦ ?_
  rw [melnikovSlope_def,
    Dynamics.hadamardDividedSlope_eq_integral_fderiv hW (hR.differentiableOn (by simp)) hq,
    intervalIntegral.integral_of_le zero_le_one]

/-- `C¹` regularity of `melnikovSlope` on the open product strip. -/
theorem contDiffOn_one_melnikovSlope (f : ℝ → ℝ) (h₁ h₂ : ℝ) :
    ContDiffOn ℝ 1 (melnikovSlope f h₁ h₂)
      (poincareDomain f h₁ h₂ ×ˢ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂)) :=
  (contDiffOn_melnikovSlope f h₁ h₂).of_le (by simp)

/-- Exact Hadamard factorization `ε * melnikovSlope f h₁ h₂ (h, ε) = poincareH f h₁ h₂ h ε - h`. -/
theorem smul_melnikovSlope_eq {f : ℝ → ℝ} {h₁ h₂ h ε : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) (hε : |ε| < poincareEps f h₁ h₂) :
    ε * melnikovSlope f h₁ h₂ (h, ε) = poincareH f h₁ h₂ h ε - h := by
  rw [melnikovSlope_def, ← smul_eq_mul, ← poincareDisp_apply f h₁ h₂ h ε]
  exact Dynamics.smul_hadamardDividedSlope_eq (isOpen_poincareDomain f h₁ h₂)
    (poincareEps_pos f h₁ h₂) ((contDiffOn_poincareDisp f h₁ h₂).of_le (by simp))
    (fun h' hh' ↦ poincareDisp_zero_right hh') hh (abs_lt.mp hε)

/-- General first-order Melnikov integral at `ε = 0` for any smooth perturbation `f`. -/
theorem melnikovSlope_zero_general {f : ℝ → ℝ} {h₁ h₂ h : ℝ}
    (hh : h ∈ poincareDomain f h₁ h₂) :
    melnikovSlope f h₁ h₂ (h, 0) = ∫ θ in (0 : ℝ)..(2 * π), polarHSpeedNorm f θ h 0 := by
  have hcond := nonempty_poincareDomain_props hh
  have hf : ContDiff ℝ ∞ f := hcond.1
  have hh₁ : 0 < h₁ := hcond.2.1
  have hG_cont : ContinuousAt (fun ε ↦ melnikovSlope f h₁ h₂ (h, ε)) 0 :=
    ((contDiffOn_melnikovSlope f h₁ h₂).continuousOn.continuousAt
      (((isOpen_poincareDomain f h₁ h₂).prod isOpen_Ioo).mem_nhds ⟨hh, neg_lt_zero.2
        (poincareEps_pos f h₁ h₂), poincareEps_pos f h₁ h₂⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hlim_lhs : Tendsto (fun ε ↦ melnikovSlope f h₁ h₂ (h, ε)) (𝓝[≠] 0)
      (𝓝 (melnikovSlope f h₁ h₂ (h, 0))) := hG_cont.continuousWithinAt
  obtain ⟨U, _, hU_open, hhU, γ, hγ_cd, hΦ⟩ := orbitH_local_box hh
  have h0_eps : |(0 : ℝ)| < poincareEps f h₁ h₂ := by rw [abs_zero]; exact poincareEps_pos f h₁ h₂
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-poincareEps f h₁ h₂) (poincareEps f h₁ h₂) :=
    ⟨neg_lt_zero.2 (poincareEps_pos f h₁ h₂), poincareEps_pos f h₁ h₂⟩
  have hlim_orbit : ∀ θ ∈ Icc 0 (2 * π),
      Tendsto (fun ε ↦ orbitH f h₁ h₂ h ε θ) (𝓝[≠] 0) (𝓝 h) := fun θ hθ ↦ by
    let s : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one (θ / (2 * π))
    let ev : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s
    have hγ_cont : ContinuousAt (fun ε ↦ h + γ (h, ε) s) 0 := by
      have heq : (fun ε ↦ γ (h, ε) s) = (⇑ev ∘ γ) ∘ fun ε ↦ (h, ε) := by
        ext ε; simp [ev, ContinuousMap.evalCLM_apply]
      refine continuousAt_const.add ?_
      rw [heq]
      exact (ev.continuous.continuousAt.comp (hγ_cd.continuousOn.continuousAt
        ((hU_open.prod isOpen_Ioo).mem_nhds ⟨hhU, h0_Ioo⟩))).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hval0 : h + γ (h, 0) s = h := by
      have heq0 : orbitH f h₁ h₂ h 0 θ = h :=
        (orbitH_unique hh h0_eps (continuousOn_const (c := h)) rfl (fun α _ ↦ by
          simpa only [polarHSpeed_zero] using (hasDerivAt_const α h).hasDerivWithinAt) hθ).symm
      rw [← hΦ h hhU 0 h0_Ioo θ hθ, heq0]
    have hev : (fun ε ↦ orbitH f h₁ h₂ h ε θ) =ᶠ[𝓝[≠] 0] (fun ε ↦ h + γ (h, ε) s) := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds h0_Ioo.1 h0_Ioo.2)] with ε hε
      exact hΦ h hhU ε hε θ hθ
    have ht : Tendsto (fun ε ↦ h + γ (h, ε) s) (𝓝[≠] 0) (𝓝 h) := by
      simpa only [hval0] using hγ_cont.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.congr' hev.symm
  let K_th : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc (h₁ / 2) (h₂ + 1)
  have hpert_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      f (polarPoint p.1 p.2).1 * Real.sin p.1 * Real.cos p.1) K_th := by
    have hpt : ContinuousOn (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) K_th :=
      (contDiffOn_polarPoint (m := 0)).continuousOn.comp
        (continuous_fst.prodMk
          (continuous_snd.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
        fun p hp ↦ ⟨trivial, (half_pos hh₁).trans_le hp.2.1, trivial⟩
    exact (((hf.continuous.comp_continuousOn hpt.fst).mul
      (Real.continuous_sin.comp continuous_fst).continuousOn).mul
      (Real.continuous_cos.comp continuous_fst).continuousOn)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpert_cont
  let δ₀ : ℝ := min (poincareEps f h₁ h₂ / 2) (1 / (4 * (|M| + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos (poincareEps_pos f h₁ h₂)) (by positivity)
  let K_full : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc (h₁ / 2) (h₂ + 1) ×ˢ Icc (-δ₀) δ₀
  have hK_full : IsCompact K_full := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_sub : K_full ⊆ polarOdeDomain f := by
    rintro ⟨θ, H, ε⟩ ⟨hθ, hH, hε⟩
    rw [polarOdeDomain_def]
    refine ⟨(half_pos hh₁).trans_le hH.1, ?_⟩
    rw [polarThetaSpeed_def]
    have hΩ_ge : 1 / 2 ≤ polarOmega0 (polarPoint θ H).1 := half_le_polarOmega0 _
    have hM_le : |f (polarPoint θ H).1 * Real.sin θ * Real.cos θ| ≤ M := by
      simpa [Real.norm_eq_abs] using hM (θ, H) ⟨hθ, hH⟩
    have hε_le : |ε| ≤ 1 / (4 * (|M| + 1)) := (abs_le.2 hε).trans (min_le_right _ _)
    have hprod_le : |ε * f (polarPoint θ H).1 * Real.sin θ * Real.cos θ| ≤ 1 / 4 := by
      rw [show ε * f (polarPoint θ H).1 * Real.sin θ * Real.cos θ =
          ε * (f (polarPoint θ H).1 * Real.sin θ * Real.cos θ) by ring, abs_mul]
      calc |ε| * |f (polarPoint θ H).1 * Real.sin θ * Real.cos θ|
          ≤ (1 / (4 * (|M| + 1))) * (|M| + 1) :=
            mul_le_mul hε_le (hM_le.trans (by linarith [le_abs_self M])) (abs_nonneg _)
              (by positivity)
        _ = 1 / 4 := by
          have hne : (|M| + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne]
    linarith [(abs_le.mp hprod_le).1]
  have hnorm_cont : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ polarHSpeedNorm f z.1 z.2.1 z.2.2) K_full :=
    (contDiffOn_polarHSpeedNorm (m := 0) (contDiff_zero.mpr hf.continuous)).continuousOn.mono hK_sub
  obtain ⟨C, hC⟩ := hK_full.exists_bound_of_continuousOn hnorm_cont
  have hε_to_eps : ∀ {ε : ℝ}, ε ∈ Ioo (-δ₀) δ₀ → |ε| < poincareEps f h₁ h₂ := fun hε ↦
    (abs_lt.mpr hε).trans_le ((min_le_left _ _).trans (half_lt_self (poincareEps_pos f h₁ h₂)).le)
  have hnorm_on : ∀ {ε : ℝ} (hε : ε ∈ Ioo (-δ₀) δ₀),
      ContinuousOn (fun θ ↦ polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε) (Icc 0 (2 * π)) :=
    fun hε ↦ hnorm_cont.comp ((continuous_id.prodMk ((orbitH_continuous hh
      (hε_to_eps hε)).prodMk continuous_const)).continuousOn) fun θ hθ ↦
      ⟨hθ, ⟨(orbitH_pos_and_speed_pos hh (hε_to_eps hε) hθ).1.1.le,
        (orbitH_pos_and_speed_pos hh (hε_to_eps hε) hθ).1.2.le⟩, hε.1.le, hε.2.le⟩
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have : IsFiniteMeasure μ := inferInstance
  have hev_nhds : Ioo (-δ₀) δ₀ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hδ₀_pos) hδ₀_pos
  have hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (fun θ ↦ polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε) μ := by
    filter_upwards [nhdsWithin_le_nhds hev_nhds] with ε hε
    exact ((hnorm_on hε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∃ C', ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᵐ θ ∂μ,
      ‖polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε‖ ≤ C' := by
    refine ⟨C, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hev_nhds] with ε hε
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
      hC (θ, orbitH f h₁ h₂ h ε θ, ε) ⟨Ioc_subset_Icc_self hθ,
        ⟨(orbitH_pos_and_speed_pos hh (hε_to_eps hε) (Ioc_subset_Icc_self hθ)).1.1.le,
          (orbitH_pos_and_speed_pos hh (hε_to_eps hε) (Ioc_subset_Icc_self hθ)).1.2.le⟩,
        hε.1.le, hε.2.le⟩
  have hlim_pt : ∀ᵐ θ ∂μ, Tendsto (fun ε ↦ polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε)
      (𝓝[≠] 0) (𝓝 (polarHSpeedNorm f θ h 0)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_
    have h0_mem : (θ, h, (0 : ℝ)) ∈ polarOdeDomain f := by
      rw [polarOdeDomain_def]
      exact ⟨by linarith [hcond.2.1, (poincareDomain_subset f h₁ h₂ hh).1],
        by rw [polarThetaSpeed_zero]; exact (polarOmega0_pos _).ne'⟩
    have hcont_at : ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ polarHSpeedNorm f z.1 z.2.1 z.2.2)
        (θ, h, 0) :=
      (contDiffOn_polarHSpeedNorm (m := 0)
        (contDiff_zero.mpr hf.continuous)).continuousOn.continuousAt
        ((isOpen_polarOdeDomain hf.continuous).mem_nhds h0_mem)
    have hlim_arg : Tendsto (fun ε ↦ (θ, orbitH f h₁ h₂ h ε θ, ε)) (𝓝[≠] 0) (𝓝 (θ, h, 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk
        ((hlim_orbit θ (Ioc_subset_Icc_self hθ)).prodMk (tendsto_id.mono_left nhdsWithin_le_nhds))
    exact hcont_at.tendsto.comp hlim_arg
  have hlim_int : Tendsto (fun ε ↦ ∫ θ in (0 : ℝ)..(2 * π),
      polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε) (𝓝[≠] 0)
      (𝓝 (∫ θ in (0 : ℝ)..(2 * π), polarHSpeedNorm f θ h 0)) := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact MeasureTheory.tendsto_integral_filter_of_norm_le_const hmeas hbound hlim_pt
  have hev_eq : (fun ε ↦ melnikovSlope f h₁ h₂ (h, ε)) =ᶠ[𝓝[≠] 0]
      (fun ε ↦ ∫ θ in (0 : ℝ)..(2 * π), polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_nhds] with ε hε_ne hε
    have hε_eps := hε_to_eps hε
    have hint_spd_cont : ContinuousOn (fun θ ↦ polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε)
        (Icc 0 (2 * π)) := by
      have heq : (fun θ ↦ polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε) =
          fun θ ↦ ε * polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε := by
        ext θ; exact polarHSpeed_eq_mul f θ (orbitH f h₁ h₂ h ε θ) ε
      rw [heq]; exact continuousOn_const.mul (hnorm_on hε)
    have hftc : ∫ θ in (0 : ℝ)..(2 * π), polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε =
        poincareH f h₁ h₂ h ε - h := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.two_pi_pos.le
        (orbitH_continuous hh hε_eps).continuousOn (fun θ hθ ↦ orbitH_hasDerivAt hh hε_eps hθ)
        (hint_spd_cont.intervalIntegrable_of_Icc Real.two_pi_pos.le),
        orbitH_two_pi, orbitH_zero hh hε_eps]
    have hmul_int : ∫ θ in (0 : ℝ)..(2 * π), polarHSpeed f θ (orbitH f h₁ h₂ h ε θ) ε =
        ε * ∫ θ in (0 : ℝ)..(2 * π), polarHSpeedNorm f θ (orbitH f h₁ h₂ h ε θ) ε := by
      simp_rw [polarHSpeed_eq_mul, intervalIntegral.integral_const_mul]
    rw [hftc, ← smul_melnikovSlope_eq hh hε_eps] at hmul_int
    exact mul_left_cancel₀ hε_ne hmul_int
  exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_int

/-- Value of the Hadamard–Melnikov slope at `ε = 0` for the polynomial perturbation `fPoly a n`:
`melnikovSlope (fPoly a n) h₁ h₂ (h, 0) = -abelianIntegral a n h`. -/
theorem melnikovSlope_zero (a : ℕ → ℝ) (n : ℕ) {h₁ h₂ h : ℝ}
    (hh : h ∈ poincareDomain (fPoly a n) h₁ h₂) :
    melnikovSlope (fPoly a n) h₁ h₂ (h, 0) = -abelianIntegral a n h := by
  have hcond := nonempty_poincareDomain_props hh
  have hh_pos : 0 < h := by linarith [hcond.2.1, (poincareDomain_subset (fPoly a n) h₁ h₂ hh).1]
  rw [melnikovSlope_zero_general hh, abelianIntegral_def]
  have hterm : ∀ i : ℕ, a i * periodIntegral (i : ℤ) 1 h =
      - ∫ θ in (0 : ℝ)..(2 * π),
        a i * ((polarPoint θ h).1 - 1) ^ 2 * (polarPoint θ h).1 ^ (-2 : ℤ) *
          (polarPoint θ h).1 ^ i * (polarPoint θ h).2 ^ 2 / polarOmega0 (polarPoint θ h).1 := by
    intro i
    rw [periodIntegral_def, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_polarPoint_fst hh_pos θ, sys16Unperturbed_def]
    set x := (polarPoint θ h).1; set y := (polarPoint θ h).2
    have hx_ne : x ≠ 0 := (polarPoint_fst_neg hh_pos).ne
    have hΩ_ne : polarOmega0 x ≠ 0 := (polarOmega0_pos x).ne'
    have hpow : x ^ ((i : ℤ) - 3) * x = x ^ (-2 : ℤ) * x ^ i := by
      conv_lhs => rhs; rw [← zpow_one x]
      rw [← zpow_natCast x i, ← zpow_add₀ hx_ne, ← zpow_add₀ hx_ne]; congr 1; ring
    dsimp only
    calc a i * ((x - 1) * x ^ ((i : ℤ) - 3) * y ^ 1 * ((x * y - x ^ 2 * y) / polarOmega0 x))
        = -(a i * (x - 1) ^ 2 * (x ^ ((i : ℤ) - 3) * x) * y ^ 2 / polarOmega0 x) := by ring
      _ = -(a i * (x - 1) ^ 2 * x ^ (-2 : ℤ) * x ^ i * y ^ 2 / polarOmega0 x) := by
            rw [hpow]; ring
  have hint_cont : ∀ i : ℕ, Continuous fun θ ↦
      a i * ((polarPoint θ h).1 - 1) ^ 2 * (polarPoint θ h).1 ^ (-2 : ℤ) *
        (polarPoint θ h).1 ^ i * (polarPoint θ h).2 ^ 2 / polarOmega0 (polarPoint θ h).1 := by
    intro i
    have hx_cont := continuous_polarPoint_fst hh_pos
    have hΩ_cont : Continuous fun θ ↦ polarOmega0 (polarPoint θ h).1 := by
      simp_rw [polarOmega0_eq]; fun_prop
    refine Continuous.div ?_ hΩ_cont fun θ ↦ (polarOmega0_pos _).ne'
    exact ((((continuous_const.mul ((hx_cont.sub continuous_const).pow 2)).mul
      (hx_cont.zpow₀ (-2) fun θ ↦ Or.inl (polarPoint_fst_neg hh_pos).ne)).mul
      (hx_cont.pow i)).mul ((continuous_polarPoint_snd hh_pos).pow 2))
  simp_rw [hterm, Finset.sum_neg_distrib,
    ← intervalIntegral.integral_finsetSum fun i _ ↦ (hint_cont i).intervalIntegrable 0 (2 * π),
    mul_neg, ← intervalIntegral.integral_const_mul, neg_neg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [polarHSpeedNorm_def, polarThetaSpeed_zero, fPoly_def]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma iteratedDeriv_slice_left {G : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hG : ContDiffOn ℝ ∞ G Ω) (ε : ℝ) (k : ℕ) :
    ∀ h : ℝ, (h, ε) ∈ Ω →
      iteratedDeriv k (fun h' ↦ G (h', ε)) h =
        iteratedFDeriv ℝ k G (h, ε) (fun _ ↦ (1, 0)) := by
  induction k with
  | zero => intro h _; rw [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro h hh
    have hUε : IsOpen {h' : ℝ | (h', ε) ∈ Ω} := hΩ.preimage (continuous_id.prodMk continuous_const)
    have hev : iteratedDeriv k (fun h' ↦ G (h', ε)) =ᶠ[𝓝 h]
        fun h' ↦ iteratedFDeriv ℝ k G (h', ε) (fun _ ↦ (1, 0)) :=
      Filter.Eventually.mono (hUε.mem_nhds hh) fun h' hh' ↦ ih h' hh'
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hDF_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) (h, ε) :=
      (hG.contDiffAt (hΩ.mem_nhds hh)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    let ev : ((ℝ × ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ (fun _ ↦ (1, 0))
    let Φ : ℝ × ℝ → ℝ := fun q ↦ iteratedFDeriv ℝ k G q (fun _ ↦ (1, 0))
    have hΦ_diff : DifferentiableAt ℝ Φ (h, ε) := by
      have heq : Φ = fun q ↦ ev (iteratedFDeriv ℝ k G q) := by ext q; simp [Φ, ev]
      rw [heq]; exact ev.differentiableAt.comp (h, ε) hDF_diff
    have hline : HasDerivAt (fun h' : ℝ ↦ (h', ε)) (1, 0) h :=
      HasDerivAt.prodMk (hasDerivAt_id' h) (hasDerivAt_const h ε)
    have hd : HasDerivAt (fun h' : ℝ ↦ Φ (h', ε)) (fderiv ℝ Φ (h, ε) (1, 0)) h :=
      hΦ_diff.hasFDerivAt.comp_hasDerivAt_of_eq h hline rfl
    rw [hd.deriv]
    exact (hDF_diff.iteratedFDeriv_succ_apply_left' (m := fun _ ↦ (1, 0))).symm

/-- Uniform `C^k` convergence of `h ↦ melnikovSlope (fPoly a n) h₁ h₂ (h, ε)` to
`-abelianIntegral a n h` on `[h₁, h₂]` as `ε → 0`. -/
theorem tendsto_iteratedDeriv_melnikovSlope (a : ℕ → ℝ) (n k : ℕ) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂) :
    ∀ η > 0, ∃ δ > 0, ∀ ε, |ε| < δ → ∀ h ∈ Icc h₁ h₂,
      |iteratedDeriv k (fun h' ↦ melnikovSlope (fPoly a n) h₁ h₂ (h', ε)) h -
        iteratedDeriv k (fun h' ↦ -abelianIntegral a n h') h| < η := by
  intro η hη
  let W := poincareDomain (fPoly a n) h₁ h₂
  let εStar := poincareEps (fPoly a n) h₁ h₂
  let G := melnikovSlope (fPoly a n) h₁ h₂
  have hW_open : IsOpen W := isOpen_poincareDomain (fPoly a n) h₁ h₂
  have hIcc_sub : Icc h₁ h₂ ⊆ W := Icc_subset_poincareDomain (contDiff_fPoly a n) hh₁ hh₁₂
  have hεStar_pos : 0 < εStar := poincareEps_pos (fPoly a n) h₁ h₂
  let Ω : Set (ℝ × ℝ) := W ×ˢ Ioo (-εStar) εStar
  have hΩ_open : IsOpen Ω := hW_open.prod isOpen_Ioo
  have hG_cd : ContDiffOn ℝ ∞ G Ω := contDiffOn_melnikovSlope (fPoly a n) h₁ h₂
  have hDF_cont : ContinuousOn (iteratedFDeriv ℝ k G) Ω :=
    ContinuousOn.continuousOn_iteratedFDeriv hG_cd hΩ_open (by simp)
  let ev : ((ℝ × ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ (fun _ ↦ (1, 0))
  let Dk : ℝ × ℝ → ℝ := fun q ↦ iteratedFDeriv ℝ k G q (fun _ ↦ (1, 0))
  have hDk_cont : ContinuousOn Dk Ω := ev.continuous.comp_continuousOn hDF_cont
  let ε₁ : ℝ := εStar / 2
  have hε₁_pos : 0 < ε₁ := half_pos hεStar_pos
  have hε₁_lt : ε₁ < εStar := half_lt_self hεStar_pos
  let K : Set (ℝ × ℝ) := Icc h₁ h₂ ×ˢ Icc (-ε₁) ε₁
  have hK_sub : K ⊆ Ω := fun q hq ↦
    ⟨hIcc_sub hq.1, by linarith [hq.2.1, hε₁_lt], by linarith [hq.2.2, hε₁_lt]⟩
  have hDk_uc : UniformContinuousOn Dk K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hDk_cont.mono hK_sub)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hDk_uc η hη
  refine ⟨min ε₁ δ₀, lt_min hε₁_pos hδ₀_pos, fun ε hε h hh ↦ ?_⟩
  have hqε_K : (h, ε) ∈ K := ⟨hh, abs_le.mp (hε.le.trans (min_le_left _ _))⟩
  have hq0_K : (h, (0 : ℝ)) ∈ K := ⟨hh, neg_nonpos.mpr hε₁_pos.le, hε₁_pos.le⟩
  have hdist : dist (h, ε) (h, (0 : ℝ)) < δ₀ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_lt_of_le hε (min_le_right _ _)
  have hclose := hδ₀ (h, ε) hqε_K (h, (0 : ℝ)) hq0_K hdist
  rw [Real.dist_eq] at hclose
  have h_eq1 : iteratedDeriv k (fun h' ↦ G (h', ε)) h = Dk (h, ε) :=
    iteratedDeriv_slice_left hΩ_open hG_cd ε k h (hK_sub hqε_K)
  have h_eq0 : iteratedDeriv k (fun h' ↦ -abelianIntegral a n h') h = Dk (h, 0) := by
    have heq_on : EqOn (fun h' ↦ G (h', 0)) (fun h' ↦ -abelianIntegral a n h') W :=
      fun h' hh' ↦ melnikovSlope_zero a n hh'
    have hd_eq := (heq_on.iteratedDeriv_of_isOpen hW_open k) (hIcc_sub hh)
    rw [← hd_eq, iteratedDeriv_slice_left hΩ_open hG_cd 0 k h (hK_sub hq0_K)]
  rw [h_eq1, h_eq0]
  exact hclose

/-- Simultaneous uniform `C^N` convergence of `h ↦ melnikovSlope (fPoly a n) h₁ h₂ (h, ε)` to
`-abelianIntegral a n h` on `[h₁, h₂]` for all derivative orders `k ≤ N` as `ε → 0`. -/
theorem tendsto_iteratedDeriv_le_melnikovSlope (a : ℕ → ℝ) (n N : ℕ) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂) :
    ∀ η > 0, ∃ δ > 0, ∀ ε, |ε| < δ → ∀ k ≤ N, ∀ h ∈ Icc h₁ h₂,
      |iteratedDeriv k (fun h' ↦ melnikovSlope (fPoly a n) h₁ h₂ (h', ε)) h -
        iteratedDeriv k (fun h' ↦ -abelianIntegral a n h') h| < η := by
  intro η hη
  let δOf : ℕ → ℝ := fun k ↦ (tendsto_iteratedDeriv_melnikovSlope a n k hh₁ hh₁₂ η hη).choose
  have hδOf_spec : ∀ k : ℕ, 0 < δOf k ∧ ∀ ε, |ε| < δOf k → ∀ h ∈ Icc h₁ h₂,
      |iteratedDeriv k (fun h' ↦ melnikovSlope (fPoly a n) h₁ h₂ (h', ε)) h -
        iteratedDeriv k (fun h' ↦ -abelianIntegral a n h') h| < η :=
    fun k ↦ (tendsto_iteratedDeriv_melnikovSlope a n k hh₁ hh₁₂ η hη).choose_spec
  let s : Finset ℕ := Finset.range (N + 1)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨s.inf' hs_ne δOf, (Finset.lt_inf'_iff hs_ne).mpr fun k _ ↦ (hδOf_spec k).1,
    fun ε hε k hk h hh ↦ (hδOf_spec k).2 ε
      (hε.trans_le (Finset.inf'_le δOf (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))) h hh⟩

end MelnikovSlope

end Papers.arxiv_2503_09004
