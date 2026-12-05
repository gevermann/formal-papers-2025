/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.OrderedSimplices

import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Non-Homogeneous Poisson Process Arrival-Time Densities and Coalescent Time-Reversal

Measure-theoretic theory of non-homogeneous Poisson processes on `(0, t)` driven by smooth
strictly increasing cumulative intensities `Λ : [0, t) → [0, ∞)` with `Λ(0) = 0` and
`Λ(t⁻) = ∞`, together with time-reversal `T_k = t - U_{k-1}` to backward coalescent times and
the ancestral lineage count `A_∞(s) = 1 + N((0, t - s])`, following Burden and Griffiths, *The
Feller diffusion conditioned on a single ancestral founder* (`arXiv:2504.19428`). All results are
proved under standard Lean axioms.

## Main declarations
- Smooth increasing time-change on `(0, t)` (in `Papers.«arxiv-2504.19428»`):
  `nhppIntensityMeasure`, `nhppMarginalDensity`, `nhppJointDensity`, `exists_nhppTimeChange`,
  `hasLaw_nhpp_count`, `measureReal_nhpp_count`, `hasLaw_nhpp_occurrenceTime`,
  `hasLaw_nhpp_occurrenceTimes`.
- Time-reversal to coalescent times `T_k = t - U_{k-1}` and ancestral count `A_∞(s)`:
  `revCoalescentTime`, `revAncestorCount`, `revAncestorCount_law`,
  `revCoalescentTime_cdf_eq_sum`, `hasLaw_revCoalescentTime`, `hasLaw_revCoalescentTimes_joint`.

## Source correspondence
- `paper_SingleFounder_v56_arxiv.tex` (`arXiv:2504.19428`):
  - Eq. `\label{TkFromAn}` (line 278): `revCoalescentTime_cdf_eq_sum`.
  - Proof of Theorem 1 (`\label{theorem:jointCoalescentDistrib}`, lines 398–425):
    `hasLaw_nhpp_count`, `nhppMarginalDensity`, `hasLaw_nhpp_occurrenceTime`,
    `nhppJointDensity`, `hasLaw_nhpp_occurrenceTimes`, `revAncestorCount_law`,
    `hasLaw_revCoalescentTime`, `hasLaw_revCoalescentTimes_joint`.

-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_19428

/-! ### Smooth Increasing Time-Change `Λ : [0, t) → [0, ∞)` -/

/-- The non-homogeneous intensity measure on `ℝ≥0` induced by an intensity function `lam` on
`(0, t)`, defined as the pushforward along `Real.toNNReal` of
`(volume.restrict (Ioo 0 t)).withDensity lam`. -/
def nhppIntensityMeasure (lam : ℝ → ℝ) (t : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Ioo 0 t)).withDensity fun τ ↦ ENNReal.ofReal (lam τ)).map Real.toNNReal

/-- Defining equation for `nhppIntensityMeasure`. -/
theorem nhppIntensityMeasure_def (lam : ℝ → ℝ) (t : ℝ) :
    nhppIntensityMeasure lam t =
      ((volume.restrict (Ioo 0 t)).withDensity fun τ ↦ ENNReal.ofReal (lam τ)).map
        Real.toNNReal := (rfl)

/-- Marginal arrival-time density of the `r`-th event (`1 ≤ r`) of a non-homogeneous Poisson
process on `(0, t)` with cumulative intensity `Λ` and instantaneous rate `lam`. -/
def nhppMarginalDensity (Λ lam : ℝ → ℝ) (t : ℝ) (r : ℕ) (τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ < t then (Λ τ) ^ (r - 1) / ((r - 1)! : ℝ) * lam τ * Real.exp (-Λ τ) else 0

/-- Defining equation for `nhppMarginalDensity`. -/
theorem nhppMarginalDensity_def (Λ lam : ℝ → ℝ) (t : ℝ) (r : ℕ) :
    nhppMarginalDensity Λ lam t r =
      fun τ ↦ if 0 < τ ∧ τ < t then
        (Λ τ) ^ (r - 1) / ((r - 1)! : ℝ) * lam τ * Real.exp (-Λ τ) else 0 := (rfl)

/-- Pointwise evaluation of `nhppMarginalDensity`. -/
@[simp, grind =] theorem nhppMarginalDensity_apply (Λ lam : ℝ → ℝ) (t : ℝ) (r : ℕ) (τ : ℝ) :
    nhppMarginalDensity Λ lam t r τ =
      if 0 < τ ∧ τ < t then
        (Λ τ) ^ (r - 1) / ((r - 1)! : ℝ) * lam τ * Real.exp (-Λ τ) else 0 := (rfl)

/-- Joint arrival-time density of the first `r` events (`1 ≤ r`) of a non-homogeneous Poisson
process on `(0, t)` with cumulative intensity `Λ` and instantaneous rate `lam`. -/
def nhppJointDensity (Λ lam : ℝ → ℝ) (t : ℝ) (r : ℕ) (hr : 1 ≤ r) (τ : Fin r → ℝ) : ℝ :=
  (orderedInterval t r).indicator
    (fun v ↦ (∏ j : Fin r, lam (v j)) * Real.exp (-Λ (v ⟨r - 1, by omega⟩))) τ

/-- Defining equation for `nhppJointDensity`. -/
theorem nhppJointDensity_def (Λ lam : ℝ → ℝ) (t : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    nhppJointDensity Λ lam t r hr =
      (orderedInterval t r).indicator
        (fun v ↦ (∏ j : Fin r, lam (v j)) * Real.exp (-Λ (v ⟨r - 1, by omega⟩))) := (rfl)

/-- Pointwise evaluation of `nhppJointDensity`. -/
@[simp, grind =] theorem nhppJointDensity_apply (Λ lam : ℝ → ℝ) (t : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (τ : Fin r → ℝ) : nhppJointDensity Λ lam t r hr τ =
      (orderedInterval t r).indicator
        (fun v ↦ (∏ j : Fin r, lam (v j)) * Real.exp (-Λ (v ⟨r - 1, by omega⟩))) τ := (rfl)

private lemma strictMonoOn_Ico_of_deriv_pos {Λ lam : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ) :
    StrictMonoOn Λ (Ico 0 t) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ico 0 t := fun x hx ↦ ⟨ha.1.trans hx.1, hx.2.trans_lt hb.2⟩
  have hsub_oo : Ioo a b ⊆ Ioo 0 t := fun x hx ↦ ⟨ha.1.trans_lt hx.1, hx.2.trans hb.2⟩
  exact strictMonoOn_of_deriv_pos (convex_Icc a b) (hcont.mono hsub)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hderiv x (hsub_oo hx)).1.deriv]
      exact (hderiv x (hsub_oo hx)).2)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

private lemma nhpp_image_Ico {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop) : Λ '' Ico 0 t = Ici 0 := by
  have hmono := strictMonoOn_Ico_of_deriv_pos hcont hderiv
  ext y; simp only [mem_image, mem_Ico, mem_Ici]
  constructor
  · rintro ⟨τ, hτ, rfl⟩; rw [← h0]; exact hmono.monotoneOn ⟨le_rfl, ht⟩ hτ hτ.1
  · intro hy
    have hev : ∀ᶠ τ in 𝓝[<] t, y ≤ Λ τ ∧ 0 < τ :=
      (htop.eventually_ge_atTop y).and
        (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht))
    obtain ⟨b, ⟨hyb, hb0⟩, hb_lt⟩ := (hev.and self_mem_nhdsWithin).exists
    have hb_lt' : b < t := hb_lt
    have hsub : Icc 0 b ⊆ Ico 0 t := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb_lt'⟩
    obtain ⟨τ, hτ, hΛτ⟩ := intermediate_value_Icc hb0.le (hcont.mono hsub)
      ⟨by rw [h0]; exact hy, hyb⟩
    exact ⟨τ, hsub hτ, hΛτ⟩

private lemma nhpp_image_Ioo {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop) : Λ '' Ioo 0 t = Ioi 0 := by
  have hmono := strictMonoOn_Ico_of_deriv_pos hcont hderiv
  have himg := nhpp_image_Ico ht h0 hcont hderiv htop
  ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨τ, hτ, rfl⟩; rw [← h0]; exact hmono ⟨le_rfl, ht⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
  · intro hy
    obtain ⟨τ, hτ, rfl⟩ : y ∈ Λ '' Ico 0 t := by rw [himg]; exact hy.le
    exact ⟨τ, ⟨hτ.1.eq_or_lt.elim (fun h ↦ by linarith [h ▸ h0]) id, hτ.2⟩, rfl⟩

/-- Existence of the smooth time-change inverse `g : ℝ≥0 → ℝ≥0` sending `u ↦ Λ⁻¹(u)` from
`[0, ∞)` onto `[0, t)`, strictly increasing, continuous, vanishing at `0`, and pushing `nnvolume`
forward to `nhppIntensityMeasure lam t`. -/
theorem exists_nhppTimeChange {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop) :
    ∃ g : ℝ≥0 → ℝ≥0,
      Continuous g ∧ StrictMono g ∧ g 0 = 0 ∧
      (∀ u : ℝ≥0, (g u : ℝ) < t) ∧
      (∀ u : ℝ≥0, Λ (g u : ℝ) = (u : ℝ)) ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < t → (g (Λ τ).toNNReal : ℝ) = τ) ∧
      nnvolume.map g = nhppIntensityMeasure lam t := by
  classical
  have hmono := strictMonoOn_Ico_of_deriv_pos hcont hderiv
  have himg := nhpp_image_Ico ht h0 hcont hderiv htop
  have himg_oo := nhpp_image_Ioo ht h0 hcont hderiv htop
  have hex : ∀ u : ℝ, 0 ≤ u → ∃ τ ∈ Ico 0 t, Λ τ = u := fun u hu ↦ by
    have : u ∈ Λ '' Ico 0 t := by rw [himg]; exact hu
    exact this
  let ψ : ℝ → ℝ := fun u ↦ if hu : 0 ≤ u then (hex u hu).choose else 0
  have hψ_mem (u : ℝ) (hu : 0 ≤ u) : ψ u ∈ Ico 0 t := by
    simpa [ψ, hu] using (hex u hu).choose_spec.1
  have hψ_right (u : ℝ) (hu : 0 ≤ u) : Λ (ψ u) = u := by
    simpa [ψ, hu] using (hex u hu).choose_spec.2
  have hψ_left (τ : ℝ) (hτ : τ ∈ Ico 0 t) : ψ (Λ τ) = τ := by
    have hΛnn : 0 ≤ Λ τ := by rw [← h0]; exact hmono.monotoneOn ⟨le_rfl, ht⟩ hτ hτ.1
    exact hmono.injOn (hψ_mem (Λ τ) hΛnn) hτ (hψ_right (Λ τ) hΛnn)
  have hψ_mono : StrictMonoOn ψ (Ici 0) := fun u hu v hv huv ↦ by
    by_contra hle
    have := hmono.monotoneOn (hψ_mem v hv) (hψ_mem u hu) (le_of_not_gt hle)
    rw [hψ_right v hv, hψ_right u hu] at this; linarith
  have hψ_cont : ContinuousOn ψ (Ici 0) := fun u hu ↦ by
    let b : ℝ := u + 1; have hb0 : 0 ≤ b := by linarith [mem_Ici.mp hu]
    have hsub : Icc 0 (ψ b) ⊆ Ico 0 t := fun x hx ↦ ⟨hx.1, hx.2.trans_lt (hψ_mem b hb0).2⟩
    have hbij : BijOn Λ (Icc 0 (ψ b)) (Icc 0 b) :=
      ⟨fun x hx ↦ ⟨by rw [← h0]; exact hmono.monotoneOn ⟨le_rfl, ht⟩ (hsub hx) hx.1,
        by rw [← hψ_right b hb0]; exact hmono.monotoneOn (hsub hx) (hψ_mem b hb0) hx.2⟩,
        (hmono.mono hsub).injOn, fun y hy ↦
          ⟨ψ y, ⟨(hψ_mem y hy.1).1, hψ_mono.monotoneOn hy.1 hb0 hy.2⟩, hψ_right y hy.1⟩⟩
    exact (continuousOn_inv_compact (hcont.mono hsub) hbij (fun x hx ↦ hψ_left x (hsub hx))
      u ⟨mem_Ici.mp hu, by linarith⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, by simp [b], fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  let g : ℝ≥0 → ℝ≥0 := fun u ↦ ⟨ψ (u : ℝ), (hψ_mem u u.2).1⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (hψ_cont.comp_continuous NNReal.continuous_coe fun u ↦ u.2) _
  have hg_mono : StrictMono g := fun u v huv ↦ hψ_mono u.2 v.2 huv
  have hg0 : g 0 = 0 := Subtype.ext <| by
    change ψ 0 = 0; have := hψ_left 0 ⟨le_rfl, ht⟩; rwa [h0] at this
  have hg_left (τ : ℝ) (hτ0 : 0 ≤ τ) (hτt : τ < t) : (g (Λ τ).toNNReal : ℝ) = τ := by
    have hΛnn : 0 ≤ Λ τ := by rw [← h0]; exact hmono.monotoneOn ⟨le_rfl, ht⟩ ⟨hτ0, hτt⟩ hτ0
    change ψ ((Λ τ).toNNReal : ℝ) = τ; rw [Real.coe_toNNReal _ hΛnn]; exact hψ_left τ ⟨hτ0, hτt⟩
  have hψ_meas : Measurable ψ := by
    rw [show ψ = (Ici 0).piecewise ψ 0 by
      funext u; by_cases hu : 0 ≤ u <;> simp [ψ, hu, Set.piecewise]]
    exact ContinuousOn.measurable_piecewise hψ_cont continuous_zero.continuousOn measurableSet_Ici
  have hmap : nnvolume.map g = nhppIntensityMeasure lam t := by
    have hmap_real : (volume.restrict (Ioi 0)).map ψ =
        (volume.restrict (Ioo 0 t)).withDensity fun τ ↦ ENNReal.ofReal (lam τ) := by
      have h1 := map_restrict_withDensity_of_inverse (S := Ioi 0) (T := Ioo 0 t)
        (F := Λ) (F' := lam) (G := ψ) measurableSet_Ioo hψ_meas
        (fun τ hτ ↦ (hderiv τ hτ).1.hasDerivWithinAt) ((hmono.mono Ioo_subset_Ico_self).injOn)
        himg_oo (fun τ hτ ↦ hψ_left τ (Ioo_subset_Ico_self hτ)) 1
      rw [withDensity_one] at h1; rw [h1]
      exact withDensity_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ by
        simp only [Pi.one_apply, mul_one, abs_of_pos (hderiv τ hτ).2]
    have h1 : nnvolume.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioi 0) := by
      rw [map_coe_nnvolume, restrict_Ioi_eq_restrict_Ici]
    rw [nhppIntensityMeasure_def, ← hmap_real, ← h1,
      Measure.map_map hψ_meas NNReal.continuous_coe.measurable,
      Measure.map_map measurable_real_toNNReal (hψ_meas.comp NNReal.continuous_coe.measurable)]
    congr 1; funext u; simp only [Function.comp_apply]
    exact NNReal.eq (by rw [Real.coe_toNNReal _ (hψ_mem u u.2).1]; rfl)
  exact ⟨g, hg_cont, hg_mono, hg0, fun u ↦ (hψ_mem u u.2).2, fun u ↦ hψ_right u u.2, hg_left, hmap⟩

private lemma nhppIntensityMeasure_Iic {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ < t) :
    nhppIntensityMeasure lam t (Iic τ.toNNReal) = ENNReal.ofReal (Λ τ) := by
  obtain ⟨g, hg_cont, hg_mono, _, _, _, hg_left, hmap⟩ :=
    exists_nhppTimeChange ht h0 hcont hderiv htop
  rw [← hmap, Measure.map_apply hg_cont.measurable measurableSet_Iic]
  have hpre : g ⁻¹' Iic τ.toNNReal = Iic (Λ τ).toNNReal := by
    ext u; simp only [mem_preimage, mem_Iic]
    have hτ_eq : τ.toNNReal = g (Λ τ).toNNReal :=
      NNReal.eq (by rw [Real.coe_toNNReal _ hτ0, hg_left τ hτ0 hτt])
    rw [hτ_eq, hg_mono.le_iff_le]
  rw [hpre, nnvolume_Iic, ENNReal.ofReal]

/-- Count law of a non-homogeneous Poisson process on `(0, t)`: for `0 ≤ τ < t`, the count
`N((0, τ])` has law `poissonMeasure (Λ τ).toNNReal`. -/
theorem hasLaw_nhpp_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ < t) :
    HasLaw (fun ω ↦ ⌊(N ω (Iic τ.toNNReal)).toNNReal⌋₊) (poissonMeasure (Λ τ).toNNReal) P := by
  have hIic := nhppIntensityMeasure_Iic ht h0 hcont hderiv htop hτ0 hτt
  have hfin : nhppIntensityMeasure lam t (Iic τ.toNNReal) < ∞ := by
    rw [hIic]; exact ENNReal.ofReal_lt_top
  simpa only [hIic, ENNReal.ofReal, ENNReal.toNNReal_coe] using
    hN.hasLaw_natFloor measurableSet_Iic hfin

/-- Explicit Poisson probability mass function of the count `N((0, τ])` for `0 ≤ τ < t`:
`P(N((0, τ]) = m) = Λ(τ)^m / m! * exp (-Λ(τ))`. -/
theorem measureReal_nhpp_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ < t) (m : ℕ) :
    P.real {ω | ⌊(N ω (Iic τ.toNNReal)).toNNReal⌋₊ = m} =
      (Λ τ) ^ m / (m ! : ℝ) * Real.exp (-Λ τ) := by
  have hmono := strictMonoOn_Ico_of_deriv_pos hcont hderiv
  have hΛnn : 0 ≤ Λ τ := by rw [← h0]; exact hmono.monotoneOn ⟨le_rfl, ht⟩ ⟨hτ0, hτt⟩ hτ0
  have hlaw := hasLaw_nhpp_count ht h0 hcont hderiv htop hN hτ0 hτt
  have hsing : {x : ℕ | x = m} = {m} := rfl
  rw [hlaw.measureReal_eq (measurableSet_singleton m), hsing, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ hΛnn]
  ring

private lemma occurrenceTime_map_strictMono_to_Iio (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    {t : ℝ} {g : ℝ≥0 → ℝ≥0} (hcont : Continuous g) (hmono : StrictMono g)
    (ht : ∀ u, (g u : ℝ) < t) (hsurj : ∀ s : ℝ≥0, (s : ℝ) < t → ∃ u, g u = s)
    (n : ℕ) (hfin : μ.occurrenceTime n ≠ ∞) :
    (μ.map g).occurrenceTime n = (g (μ.occurrenceTime n).toNNReal : ℝ≥0∞) := by
  have hfin_Iic (s : ℝ≥0) (hs : (s : ℝ) < t) : (μ.map g) (Iic s) ≠ ∞ := by
    obtain ⟨u, rfl⟩ := hsurj s hs
    rw [Measure.map_apply hcont.measurable measurableSet_Iic,
      show g ⁻¹' Iic (g u) = Iic u by ext x; simp [hmono.le_iff_le]]
    exact measure_Iic_lt_top.ne
  refine ENNReal.eq_of_forall_le_nnreal_iff fun s ↦ ?_
  by_cases hs : (s : ℝ) < t
  · obtain ⟨u, rfl⟩ := hsurj s hs
    have hgt : ∃ w > g u, (μ.map g) (Iic w) ≠ ∞ :=
      ⟨g (u + 1), hmono (lt_add_one u), hfin_Iic _ (ht (u + 1))⟩
    rw [Measure.occurrenceTime_le_iff_of_measure_Iic_ne_top _ n (g u) hgt,
      Measure.map_apply hcont.measurable measurableSet_Iic,
      show g ⁻¹' Iic (g u) = Iic u by ext x; simp [hmono.le_iff_le],
      ← Measure.occurrenceTime_le_iff, ENNReal.coe_le_coe, hmono.le_iff_le,
      ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
  · push Not at hs
    have hle_rhs : (g (μ.occurrenceTime n).toNNReal : ℝ≥0∞) ≤ s := by
      exact_mod_cast (ht _).le.trans hs
    have hle_lhs : (μ.map g).occurrenceTime n ≤ s := by
      refine (Measure.occurrenceTime_le_of_le _ (t := g (μ.occurrenceTime n).toNNReal) ?_).trans
        hle_rhs
      rw [Measure.map_apply hcont.measurable measurableSet_Iic,
        show g ⁻¹' Iic (g (μ.occurrenceTime n).toNNReal) = Iic (μ.occurrenceTime n).toNNReal by
          ext x; simp [hmono.le_iff_le],
        ← Measure.occurrenceTime_le_iff, ENNReal.coe_toNNReal hfin]
    simp [hle_lhs, hle_rhs]

private lemma nhpp_ae_occurrenceTime_eq_comp {Λ : ℝ → ℝ} {t : ℝ}
    {g : ℝ≥0 → ℝ≥0} (hg_cont : Continuous g) (hg_mono : StrictMono g)
    (hg_lt : ∀ u : ℝ≥0, (g u : ℝ) < t)
    (hg_left : ∀ τ : ℝ, 0 ≤ τ → τ < t → (g (Λ τ).toNNReal : ℝ) = τ) :
    ∀ᵐ μ : Measure ℝ≥0 ∂nnvolume.poissonLaw,
      ∀ n, ((μ.map g).occurrenceTime n) = (g (μ.occurrenceTime n).toNNReal : ℝ≥0∞) := by
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  have hM1 : IsPoissonRandomMeasure nnvolume.poissonLaw id (((1 : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
    simpa only [ENNReal.coe_one, one_smul] using hM
  filter_upwards [hM.ae_isLocallyFiniteMeasure,
    hM1.ae_forall_occurrenceTime_pos_lt_top zero_lt_one] with μ hlf hfin n
  have : IsLocallyFiniteMeasure μ := hlf
  have hsurj (s : ℝ≥0) (hs : (s : ℝ) < t) : ∃ u, g u = s :=
    ⟨(Λ s).toNNReal, Subtype.ext (hg_left s s.2 hs)⟩
  exact occurrenceTime_map_strictMono_to_Iio μ hg_cont hg_mono hg_lt hsurj n (hfin n).2.ne

private lemma nhpp_orderedInterval_iff {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    {r : ℕ} {τ : Fin r → ℝ} (hτ_oo : ∀ i, 0 < τ i ∧ τ i < t) :
    (fun i ↦ Λ (τ i)) ∈ orderedPosSimplex r ↔ τ ∈ orderedInterval t r := by
  have hmono := strictMonoOn_Ico_of_deriv_pos hcont hderiv
  rw [mem_orderedPosSimplex_iff, mem_orderedInterval_iff]
  refine ⟨fun ⟨_, hsm⟩ ↦ ⟨hτ_oo, fun a b hab ↦ ?_⟩, fun ⟨_, hsm⟩ ↦ ⟨fun i ↦ ?_, fun a b hab ↦
    hmono ⟨(hτ_oo a).1.le, (hτ_oo a).2⟩ ⟨(hτ_oo b).1.le, (hτ_oo b).2⟩ (hsm hab)⟩⟩
  · by_contra hle
    linarith [hmono.monotoneOn ⟨(hτ_oo b).1.le, (hτ_oo b).2⟩ ⟨(hτ_oo a).1.le, (hτ_oo a).2⟩
      (le_of_not_gt hle), hsm hab]
  · rw [← h0]; exact hmono ⟨le_rfl, ht⟩ ⟨(hτ_oo i).1.le, (hτ_oo i).2⟩ (hτ_oo i).1

/-- Marginal arrival-time density of the `r`-th event (`1 ≤ r`) of a non-homogeneous Poisson
process on `(0, t)`: `occurrenceTime (r - 1)` has Lebesgue density
`nhppMarginalDensity Λ lam t r`. -/
theorem hasLaw_nhpp_occurrenceTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    {r : ℕ} (hr : 1 ≤ r) :
    HasLaw (fun ω ↦ ((N ω).occurrenceTime (r - 1)).toReal)
      (volume.withDensity fun τ ↦ ENNReal.ofReal (nhppMarginalDensity Λ lam t r τ)) P := by
  classical
  obtain ⟨g, hg_cont, hg_mono, _, hg_lt, _, hg_left, hmap⟩ :=
    exists_nhppTimeChange ht h0 hcont hderiv htop
  have hmono := strictMonoOn_Ico_of_deriv_pos hcont hderiv
  let P₀ : Measure (Measure ℝ≥0) := nnvolume.poissonLaw
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  have hM1 : IsPoissonRandomMeasure P₀ id (((1 : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
    simpa only [ENNReal.coe_one, one_smul] using hM
  have hocc_id : IdentDistrib (fun ω ↦ ((N ω).occurrenceTime (r - 1)).toReal)
      (fun μ ↦ ((μ.map g).occurrenceTime (r - 1)).toReal) P P₀ :=
    (hN.identDistrib (hmap ▸ hM.map hg_cont.measurable)).comp
      (ENNReal.measurable_toReal.comp (Measure.measurable_occurrenceTime (r - 1)))
  let G : ℝ → ℝ := fun u ↦ (g u.toNNReal : ℝ)
  have hG_meas : Measurable G :=
    NNReal.continuous_coe.measurable.comp (hg_cont.measurable.comp measurable_real_toNNReal)
  have hae_eq : (fun μ : Measure ℝ≥0 ↦ ((μ.map g).occurrenceTime (r - 1)).toReal) =ᵐ[P₀]
      (fun μ : Measure ℝ≥0 ↦ G ((μ.occurrenceTime (r - 1)).toReal)) :=
    (nhpp_ae_occurrenceTime_eq_comp hg_cont hg_mono hg_lt hg_left).mono fun μ hμ ↦ by
      dsimp only; rw [hμ (r - 1), ENNReal.coe_toReal]
      simp only [G, ← ENNReal.coe_toNNReal_eq_toReal, Real.toNNReal_coe]
  have hgamma : HasLaw (fun μ : Measure ℝ≥0 ↦ (μ.occurrenceTime (r - 1)).toReal)
      (gammaMeasure (r : ℝ) 1) P₀ := by
    have hr_cast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr
    simpa only [id_eq, NNReal.coe_one, hr_cast] using
      hM1.hasLaw_toReal_occurrenceTime zero_lt_one (r - 1)
  have hpush : (gammaMeasure (r : ℝ) 1).map G =
      volume.withDensity fun τ ↦ ENNReal.ofReal (nhppMarginalDensity Λ lam t r τ) := by
    rw [gammaMeasure_nat_one_eq_withDensity hr,
      map_withDensity_of_inverse_1d (S := Ioi 0) (T := Ioo 0 t)
        (F := Λ) (F' := lam) (G := G) measurableSet_Ioi measurableSet_Ioo hG_meas
        (fun τ hτ ↦ (hderiv τ hτ).1.hasDerivWithinAt) ((hmono.mono Ioo_subset_Ico_self).injOn)
        (nhpp_image_Ioo ht h0 hcont hderiv htop) (fun τ hτ ↦ hg_left τ hτ.1.le hτ.2) _
        (fun u hu ↦ by simp [mem_Ioi.not.mp hu])]
    congr 1; funext τ
    by_cases hτ : τ ∈ Ioo 0 t
    · rw [indicator_of_mem hτ, nhppMarginalDensity_apply]
      have hΛpos : 0 < Λ τ := by rw [← h0]; exact hmono ⟨le_rfl, ht⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
      have hlampos : 0 < lam τ := (hderiv τ hτ).2
      simp only [hτ.1, hτ.2, and_self, ↓reduceIte, hΛpos, abs_of_pos hlampos]
      rw [← ENNReal.ofReal_mul hlampos.le]; congr 1; ring
    · rw [indicator_of_notMem hτ, nhppMarginalDensity_apply]; simp [show ¬ (0 < τ ∧ τ < t) from hτ]
  have hcomp := (hasLaw_map (P := gammaMeasure (r : ℝ) 1) hG_meas.aemeasurable).comp hgamma
  rw [hpush] at hcomp
  exact hocc_id.symm.hasLaw (hcomp.congr hae_eq)

/-- Joint arrival-time density of the first `r` events (`1 ≤ r`) of a non-homogeneous Poisson
process on `(0, t)`: `(occurrenceTime 0, ..., occurrenceTime (r - 1))` has Lebesgue density
`nhppJointDensity Λ lam t r hr`. -/
theorem hasLaw_nhpp_occurrenceTimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    {r : ℕ} (hr : 1 ≤ r) :
    HasLaw (fun ω (i : Fin r) ↦ ((N ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun τ : Fin r → ℝ ↦ ENNReal.ofReal (nhppJointDensity Λ lam t r hr τ))
      P := by
  classical
  obtain ⟨g, hg_cont, hg_mono, _, hg_lt, hg_right, hg_left, hmap⟩ :=
    exists_nhppTimeChange ht h0 hcont hderiv htop
  have hmono := strictMonoOn_Ico_of_deriv_pos hcont hderiv
  let P₀ : Measure (Measure ℝ≥0) := nnvolume.poissonLaw
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  have hvec_meas : Measurable (fun (μ : Measure ℝ≥0) (i : Fin r) ↦
      (μ.occurrenceTime i.1).toReal) :=
    measurable_pi_iff.mpr fun i ↦
      ENNReal.measurable_toReal.comp (Measure.measurable_occurrenceTime _)
  have hocc_id : IdentDistrib (fun ω (i : Fin r) ↦ ((N ω).occurrenceTime i.1).toReal)
      (fun μ (i : Fin r) ↦ ((μ.map g).occurrenceTime i.1).toReal) P P₀ :=
    (hN.identDistrib (hmap ▸ hM.map hg_cont.measurable)).comp hvec_meas
  let G : ℝ → ℝ := fun u ↦ (g u.toNNReal : ℝ)
  have hG_meas : Measurable G :=
    NNReal.continuous_coe.measurable.comp (hg_cont.measurable.comp measurable_real_toNNReal)
  have hGpi_meas : Measurable (fun (u : Fin r → ℝ) i ↦ G (u i)) :=
    measurable_pi_iff.mpr fun i ↦ hG_meas.comp (measurable_pi_apply i)
  have hae_eq : (fun (μ : Measure ℝ≥0) (i : Fin r) ↦ ((μ.map g).occurrenceTime i.1).toReal) =ᵐ[P₀]
      (fun (μ : Measure ℝ≥0) (i : Fin r) ↦ G ((μ.occurrenceTime i.1).toReal)) :=
    (nhpp_ae_occurrenceTime_eq_comp hg_cont hg_mono hg_lt hg_left).mono fun μ hμ ↦
      funext fun i ↦ by
        dsimp only; rw [hμ i.1, ENNReal.coe_toReal]
        simp only [G, ← ENNReal.coe_toNNReal_eq_toReal, Real.toNNReal_coe]
  let w : (Fin r → ℝ) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ((orderedPosSimplex r).indicator (fun v ↦ Real.exp (-v ⟨r - 1, by omega⟩)) u)
  have hpush : (volume.withDensity w).map (fun (u : Fin r → ℝ) i ↦ G (u i)) =
      volume.withDensity fun τ : Fin r → ℝ ↦ ENNReal.ofReal (nhppJointDensity Λ lam t r hr τ) := by
    rw [map_withDensity_of_inverse_pi (r := r) (S := Ioi 0) (T := Ioo 0 t)
      (F := Λ) (F' := lam) (G := G) measurableSet_Ioi measurableSet_Ioo hG_meas
      (fun τ hτ ↦ (hderiv τ hτ).1.hasDerivWithinAt) ((hmono.mono Ioo_subset_Ico_self).injOn)
      (nhpp_image_Ioo ht h0 hcont hderiv htop) (fun τ hτ ↦ hg_left τ hτ.1.le hτ.2)
      (fun u hu ↦ by simp only [G, hg_right, Real.coe_toNNReal _ (mem_Ioi.mp hu).le])
      w (unitPoisson_weight_measurable hr) (fun _ ↦ unitPoisson_weight_zero_of_notMem hr)]
    congr 1; funext τ
    by_cases hτ_box : τ ∈ Set.univ.pi fun _ : Fin r ↦ Ioo 0 t
    · rw [indicator_of_mem hτ_box]
      have hτ_oo : ∀ i, 0 < τ i ∧ τ i < t := fun i ↦ hτ_box i (mem_univ i)
      have hΛ_mem := nhpp_orderedInterval_iff ht h0 hcont hderiv hτ_oo
      by_cases hτ_ord : τ ∈ orderedInterval t r
      · rw [nhppJointDensity_apply, indicator_of_mem hτ_ord]
        simp only [w, indicator_of_mem (hΛ_mem.mpr hτ_ord)]
        have hlam_pos : ∀ i : Fin r, 0 < lam (τ i) := fun i ↦ (hderiv (τ i) (hτ_oo i)).2
        rw [show (∏ i : Fin r, ENNReal.ofReal |lam (τ i)|) =
            ENNReal.ofReal (∏ i : Fin r, lam (τ i)) by
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hlam_pos i).le)]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_of_pos (hlam_pos i)],
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (hlam_pos i).le)]
      · rw [nhppJointDensity_apply, indicator_of_notMem hτ_ord, ENNReal.ofReal_zero]
        simp only [w, indicator_of_notMem (hΛ_mem.not.mpr hτ_ord), ENNReal.ofReal_zero, mul_zero]
    · have hnot : τ ∉ orderedInterval t r := fun h ↦
        hτ_box fun i _ ↦ (mem_orderedInterval_iff.mp h).1 i
      rw [indicator_of_notMem hτ_box, nhppJointDensity_apply, indicator_of_notMem hnot,
        ENNReal.ofReal_zero]
  have hcomp := (hasLaw_map (P := volume.withDensity w) hGpi_meas.aemeasurable).comp
    (hasLaw_unitPoisson_occurrenceTimes hM hr)
  rw [hpush] at hcomp
  exact hocc_id.symm.hasLaw (hcomp.congr hae_eq)

/-! ### Time-Reversal to Coalescent Times `T_k = t - U_{k-1}` and `A_∞(s)` -/

/-- Time-reversed coalescent time `T_k(μ) = t - U_{k-1}(μ)` (`k ≥ 2`), where `U_{k-1}` is
`μ.occurrenceTime (k - 2)` (zero-indexed). -/
def revCoalescentTime (t : ℝ) (μ : Measure ℝ≥0) (k : ℕ) : ℝ :=
  t - (μ.occurrenceTime (k - 2)).toReal

/-- Defining equation for `revCoalescentTime`. -/
theorem revCoalescentTime_def (t : ℝ) (μ : Measure ℝ≥0) (k : ℕ) :
    revCoalescentTime t μ k = t - (μ.occurrenceTime (k - 2)).toReal := (rfl)

/-- Time-reversed ancestral count `A_∞(s) = 1 + N((0, t - s])`. -/
def revAncestorCount (t s : ℝ) (μ : Measure ℝ≥0) : ℕ :=
  1 + ⌊(μ (Iic (t - s).toNNReal)).toNNReal⌋₊

/-- Defining equation for `revAncestorCount`. -/
theorem revAncestorCount_def (t s : ℝ) (μ : Measure ℝ≥0) :
    revAncestorCount t s μ = 1 + ⌊(μ (Iic (t - s).toNNReal)).toNNReal⌋₊ := (rfl)

/-- Distribution of the time-reversed ancestral count `A_∞(s)`: for `0 < s < t` and `k ≥ 1`,
`P(A_∞(s) = k) = Λ(t - s)^{k - 1} / (k - 1)! * exp (-Λ(t - s))`. -/
theorem revAncestorCount_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t s : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    (hs0 : 0 < s) (hst : s < t) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | revAncestorCount t s (N ω) = k} =
      (Λ (t - s)) ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-Λ (t - s)) := by
  have heq : {ω | revAncestorCount t s (N ω) = k} =
      {ω | ⌊(N ω (Iic (t - s).toNNReal)).toNNReal⌋₊ = k - 1} := by
    ext ω; simp only [mem_ofPred_eq, revAncestorCount_def]; omega
  rw [heq]
  exact measureReal_nhpp_count ht h0 hcont hderiv htop hN (by linarith) (by linarith) (k - 1)

/-- Cumulative distribution identity relating the `k`-th coalescent time `T_k` to the ancestral
lineage count `A_∞(s)`: for `k ≥ 2` and `0 < s < t`,
`P(T_k ≤ s) = ∑ j ∈ Finset.Icc 1 (k - 1), P(A_∞(s) = j)`. -/
theorem revCoalescentTime_cdf_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t s : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    {k : ℕ} (hk : 2 ≤ k) (hs0 : 0 < s) (hst : s < t) :
    P.real {ω | revCoalescentTime t (N ω) k ≤ s} =
      ∑ j ∈ Finset.Icc 1 (k - 1), P.real {ω | revAncestorCount t s (N ω) = j} := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hts0 : 0 < t - s := by linarith
  let τ₁ : ℝ := (t - s + t) / 2
  have hτ₁_gt : t - s < τ₁ := by dsimp [τ₁]; linarith
  have hτ₁_lt : τ₁ < t := by dsimp [τ₁]; linarith
  have hfin_Iic : nhppIntensityMeasure lam t (Iic τ₁.toNNReal) < ∞ := by
    rw [nhppIntensityMeasure_Iic ht h0 hcont hderiv htop (by linarith) hτ₁_lt]
    exact ENNReal.ofReal_lt_top
  have hfin_ts : nhppIntensityMeasure lam t (Iic (t - s).toNNReal) < ∞ := by
    rw [nhppIntensityMeasure_Iic ht h0 hcont hderiv htop hts0.le (by linarith)]
    exact ENNReal.ofReal_lt_top
  have hU_law := hasLaw_nhpp_occurrenceTime ht h0 hcont hderiv htop hN (r := k - 1) (by omega)
  have hU_meas : Measurable (fun ω ↦ ((N ω).occurrenceTime (k - 2)).toReal) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime (k - 2)).comp hN.measurable)
  have hU_ne : ∀ᵐ ω ∂P, ((N ω).occurrenceTime (k - 2)).toReal ≠ t - s := by
    have hm := hU_law.map_eq; rw [show k - 1 - 1 = k - 2 by omega] at hm
    have h1 : P ((fun ω ↦ ((N ω).occurrenceTime (k - 2)).toReal) ⁻¹' {t - s}) = 0 := by
      rw [← Measure.map_apply hU_meas (measurableSet_singleton _), hm,
        withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
    rw [ae_iff, show {a | ¬ ((N a).occurrenceTime (k - 2)).toReal ≠ t - s} =
      (fun ω ↦ ((N ω).occurrenceTime (k - 2)).toReal) ⁻¹' {t - s} by ext ω; simp, h1]
  have hU_lt_top : ∀ᵐ ω ∂P, (N ω).occurrenceTime (k - 2) ≠ ∞ := by
    obtain ⟨g, hg_cont, hg_mono, _, hg_lt, _, hg_left, hmap⟩ :=
      exists_nhppTimeChange ht h0 hcont hderiv htop
    have hid : IdentDistrib (fun ω ↦ (N ω).occurrenceTime (k - 2))
        (fun μ ↦ (μ.map g).occurrenceTime (k - 2)) P nnvolume.poissonLaw :=
      (hN.identDistrib (hmap ▸ (isPoissonRandomMeasure_poissonLaw nnvolume).map
        hg_cont.measurable)).comp (Measure.measurable_occurrenceTime (k - 2))
    refine hid.symm.ae_snd (measurableSet_singleton ∞).compl ?_
    filter_upwards [nhpp_ae_occurrenceTime_eq_comp hg_cont hg_mono hg_lt hg_left] with μ hμ
    change (μ.map g).occurrenceTime (k - 2) ≠ ∞; rw [hμ (k - 2)]; exact ENNReal.coe_ne_top
  have hevent : {ω | revCoalescentTime t (N ω) k ≤ s} =ᵐ[P]
      ⋃ j ∈ Finset.Icc 1 (k - 1), {ω | revAncestorCount t s (N ω) = j} := by
    filter_upwards [hN.ae_lt_top measurableSet_Iic hfin_Iic,
      hN.ae_natCast_natFloor_eq measurableSet_Iic hfin_ts, hU_ne, hU_lt_top]
      with ω hω_fin hω_nat hω_ne hω_lt
    have hgt : ∃ u > (t - s).toNNReal, N ω (Iic u) ≠ ∞ :=
      ⟨τ₁.toNNReal, (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr hτ₁_gt, hω_fin.ne⟩
    have hnot_le : (t - s < ((N ω).occurrenceTime (k - 2)).toReal) ↔
        ¬ ((N ω).occurrenceTime (k - 2) ≤ (t - s).toNNReal) := by
      rw [← ENNReal.toReal_le_toReal hω_lt ENNReal.coe_ne_top, ENNReal.coe_toReal,
        Real.coe_toNNReal _ hts0.le, not_le]
    have hrev_iff : revCoalescentTime t (N ω) k ≤ s ↔
        t - s < ((N ω).occurrenceTime (k - 2)).toReal :=
      ⟨fun hle ↦ lt_of_le_of_ne (by linarith [revCoalescentTime_def t (N ω) k]) hω_ne.symm,
        fun hlt ↦ by rw [revCoalescentTime_def]; linarith⟩
    rw [hrev_iff, hnot_le, Measure.occurrenceTime_le_iff_of_measure_Iic_ne_top _ _ _ hgt, ← hω_nat]
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_Icc, revAncestorCount_def]
    rw [← Nat.cast_one, ← Nat.cast_add, show k - 2 + 1 = k - 1 by omega, Nat.cast_le, not_le]
    exact ⟨fun hlt ↦ ⟨1 + ⌊(N ω (Iic (t - s).toNNReal)).toNNReal⌋₊, ⟨by omega, by omega⟩, rfl⟩,
      fun ⟨_, ⟨_, hj2⟩, heqj⟩ ↦ by omega⟩
  rw [measureReal_congr hevent]
  exact measureReal_biUnion_finset
    (fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj))
    (fun j _ ↦ (measurable_const.add (((Measure.measurable_coe measurableSet_Iic).comp
      hN.measurable).ennreal_toNNReal.nat_floor)) (measurableSet_singleton j))

/-- Marginal density of the time-reversed coalescent time `T_k` (`k ≥ 2`): `T_k = t - U_{k-1}`
has Lebesgue density `s ↦ Λ(t - s)^{k - 2} / (k - 2)! * lam(t - s) * exp (-Λ(t - s))` on
`(0, t)`. -/
theorem hasLaw_revCoalescentTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    {k : ℕ} (hk : 2 ≤ k) :
    HasLaw (fun ω ↦ revCoalescentTime t (N ω) k)
      (volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (if 0 < s ∧ s < t then
        (Λ (t - s)) ^ (k - 2) / ((k - 2)! : ℝ) * lam (t - s) * Real.exp (-Λ (t - s)) else 0))
      P := by
  have hU := hasLaw_nhpp_occurrenceTime ht h0 hcont hderiv htop hN (r := k - 1) (by omega)
  have hsub_meas : Measurable (fun τ : ℝ ↦ t - τ) := measurable_const.sub measurable_id
  have hcomp := (hasLaw_map (P := volume.withDensity fun τ ↦
    ENNReal.ofReal (nhppMarginalDensity Λ lam t (k - 1) τ)) hsub_meas.aemeasurable).comp hU
  have hmap : (volume.withDensity fun τ ↦
      ENNReal.ofReal (nhppMarginalDensity Λ lam t (k - 1) τ)).map (fun τ : ℝ ↦ t - τ) =
      volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (if 0 < s ∧ s < t then
        (Λ (t - s)) ^ (k - 2) / ((k - 2)! : ℝ) * lam (t - s) * Real.exp (-Λ (t - s)) else 0) := by
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft t)
    have he : (e : ℝ → ℝ) = fun τ ↦ t - τ := by funext τ; simp [e, sub_eq_add_neg]
    have he_symm : (e.symm : ℝ → ℝ) = fun s ↦ t - s := by
      funext s; simp [e, sub_eq_add_neg, add_comm]
    have hvol : (volume : Measure ℝ).map e = volume := by
      rw [he]; exact (Measure.measurePreserving_sub_left volume t).map_eq
    rw [← he, MeasurableEquiv.map_withDensity, hvol, he_symm]
    congr 1; funext s
    have hcond : (0 < t - s ∧ t - s < t) ↔ (0 < s ∧ s < t) := by
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    simp only [nhppMarginalDensity_apply, hcond, show k - 1 - 1 = k - 2 by omega]
  rw [hmap] at hcomp
  simpa only [Function.comp_def, revCoalescentTime_def, show k - 1 - 1 = k - 2 by omega] using hcomp

/-- Joint density of the time-reversed coalescent times `(T_2, ..., T_k)` (`k ≥ 2`):
`i ↦ T_{i+2}` on `Fin (k - 1) → ℝ` has Lebesgue density
`s ↦ (∏ j, lam (t - s j)) * exp (-Λ (t - s_{k-2}))` on `orderedAntiInterval t (k - 1)`. -/
theorem hasLaw_revCoalescentTimes_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : Λ 0 = 0) (hcont : ContinuousOn Λ (Ico 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt Λ (lam τ) τ ∧ 0 < lam τ)
    (htop : Tendsto Λ (𝓝[<] t) atTop)
    (hN : IsPoissonRandomMeasure P N (nhppIntensityMeasure lam t))
    {k : ℕ} (hk : 2 ≤ k) :
    HasLaw (fun ω (i : Fin (k - 1)) ↦ revCoalescentTime t (N ω) (i.1 + 2))
      (volume.withDensity fun s : Fin (k - 1) → ℝ ↦
        ENNReal.ofReal ((orderedAntiInterval t (k - 1)).indicator
          (fun v ↦ (∏ j : Fin (k - 1), lam (t - v j)) *
            Real.exp (-Λ (t - v ⟨k - 2, by omega⟩))) s)) P := by
  have hr : 1 ≤ k - 1 := by omega
  let A : (Fin (k - 1) → ℝ) ≃L[ℝ] (Fin (k - 1) → ℝ) := ContinuousLinearEquiv.neg ℝ
  let c : Fin (k - 1) → ℝ := fun _ ↦ t
  have haff_fun : (fun τ : Fin (k - 1) → ℝ ↦ c + A τ) = fun τ i ↦ t - τ i := by
    funext τ i; simp [c, A, sub_eq_add_neg]
  have haff_meas : Measurable (fun τ : Fin (k - 1) → ℝ ↦ fun i ↦ t - τ i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hcomp := (hasLaw_map (P := volume.withDensity fun τ : Fin (k - 1) → ℝ ↦
    ENNReal.ofReal (nhppJointDensity Λ lam t (k - 1) hr τ)) haff_meas.aemeasurable).comp
    (hasLaw_nhpp_occurrenceTimes ht h0 hcont hderiv htop hN hr)
  have hdet : |LinearMap.det (A : (Fin (k - 1) → ℝ) →ₗ[ℝ] (Fin (k - 1) → ℝ))| = 1 := by
    have hA_eq : (A : (Fin (k - 1) → ℝ) →ₗ[ℝ] (Fin (k - 1) → ℝ)) = (-1 : ℝ) • LinearMap.id := by
      ext τ i; simp [A]
    rw [hA_eq, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, abs_neg, abs_one, one_pow]
  have hmap : (volume.withDensity fun τ : Fin (k - 1) → ℝ ↦
      ENNReal.ofReal (nhppJointDensity Λ lam t (k - 1) hr τ)).map (fun τ i ↦ t - τ i) =
      volume.withDensity fun s : Fin (k - 1) → ℝ ↦
        ENNReal.ofReal ((orderedAntiInterval t (k - 1)).indicator
          (fun v ↦ (∏ j : Fin (k - 1), lam (t - v j)) *
            Real.exp (-Λ (t - v ⟨k - 2, by omega⟩))) s) := by
    rw [← haff_fun, Measure.map_affine_withDensity volume A c]
    simp only [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_mul]
    congr 1; funext s
    rw [show A.symm (s - c) = fun i ↦ t - s i by funext i; simp [A, c], nhppJointDensity_apply]
    have hmem : (fun i ↦ t - s i) ∈ orderedInterval t (k - 1) ↔
        s ∈ orderedAntiInterval t (k - 1) := by
      simp only [mem_orderedInterval_iff, mem_orderedAntiInterval_iff]
      exact ⟨fun ⟨hbd, hsm⟩ ↦ ⟨fun i ↦ ⟨by linarith [(hbd i).2], by linarith [(hbd i).1]⟩,
        fun a b hab ↦ by linarith [hsm hab]⟩,
        fun ⟨hbd, hsa⟩ ↦ ⟨fun i ↦ ⟨by linarith [(hbd i).2], by linarith [(hbd i).1]⟩,
        fun a b hab ↦ by linarith [hsa hab]⟩⟩
    by_cases hs : s ∈ orderedAntiInterval t (k - 1)
    · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]; rfl
    · rw [indicator_of_notMem (hmem.not.mpr hs), indicator_of_notMem hs]
  rw [hmap] at hcomp
  exact hcomp.congr (Filter.Eventually.of_forall fun ω ↦ funext fun i ↦ by
    simp only [Function.comp_apply, revCoalescentTime_def, Nat.add_sub_cancel])

end Papers.arxiv_2504_19428
