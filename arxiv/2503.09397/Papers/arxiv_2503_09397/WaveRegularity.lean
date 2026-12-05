module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.WavePhysicalFTC

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spacetime Second-Order Wave Regularity and Finite Sobolev Constant $b_3$

Joint spacetime measurability of $\tilde w_{tt}$ and $\tilde w_{xx}$, the almost-everywhere
classical second-order telegraph wave regularity theorem (`lemma_wt_regularity`), and finiteness of
the $L^2((0,T))$ Sobolev constant $b_3 = \int_0^T (\int_x^T \|\tilde w_{xx}(x, t)\|\,dt)^2\,dx$
for $q \in L^2([0,T]; \mathbb{M}^n_{\mathbb{C}})$:
* Spacetime strong measurability `aestronglyMeasurable_wtTT` and `aestronglyMeasurable_wtXX`.
* Full four-part regularity and wave-equation theorem `lemma_wt_regularity`.
* Finiteness and integrability of $x \mapsto (\int_x^T \|\tilde w_{xx}(x, t)\|\,dt)^2$
  (`integrableOn_sq_integral_norm_wtXX`).

## Main declarations

* `Papers.arxiv_2503_09397.aestronglyMeasurable_wtTT`,
  `Papers.arxiv_2503_09397.aestronglyMeasurable_wtXX`.
* `Papers.arxiv_2503_09397.lemma_wt_regularity`.
* `Papers.arxiv_2503_09397.integrableOn_sq_integral_norm_wtXX`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3 (Lemma, lines 521--531)
  and Section 5 (lines 768--782).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Topology

private lemma wtTT_eq_unsplit {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wtTT q x t =
      (1 / 4 : ℂ) • (qCLM q ((t - x) / 2)).comp (wOp q ((t - x) / 2) ((t - x) / 2)) -
      (1 / 4 : ℂ) • (qCLM q ((t + x) / 2)).comp (wOp q ((t + x) / 2) ((t + x) / 2)) +
      (1 / 8 : ℂ) •
        ((∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ) - qCLM q ((t - x) / 2))) +
          (∫ τ in (0 : ℝ)..((t - x) / 2),
            (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ) - qCLM q ((t - x) / 2))) +
          (∫ τ in x..((t + x) / 2),
            (qCLM q τ).comp (qCLM q ((t + x) / 2) - qCLM q ((t + x) / 2 - τ)))) +
      wHatOp q x t := by
  have hx' : ((t + x) - (t - x)) / 2 = x := by ring
  have hw_xi : vOp q 0 (t - x) = wOp q ((t - x) / 2) ((t - x) / 2) := by
    rw [wOp_def, sub_self, show (t - x) / 2 + (t - x) / 2 = t - x by ring]
  have hw_eta : vOp q 0 (t + x) = wOp q ((t + x) / 2) ((t + x) / 2) := by
    rw [wOp_def, sub_self, show (t + x) / 2 + (t + x) / 2 = t + x by ring]
  rw [wtTT_def, vtXiXi_def, vtEtaEta_def, vXiEta_def, hx', hw_xi, hw_eta, ← wOp_def, wHatOp_def]
  have hcomb : ∀ W A B C D E F : OpMat n,
      ((1 / 4 : ℂ) • (W + A) + C + E) + ((1 / 4 : ℂ) • (W - B) + D + F) +
        (2 : ℂ) • (-(1 / 4 : ℂ)) • W =
      (1 / 4 : ℂ) • A - (1 / 4 : ℂ) • B + (C + D) + (E + F) := fun _ _ _ _ _ _ _ ↦ by module
  rw [hcomb]; simp only [smul_add]

private lemma ae_affine_notMem_of_null {M : Set ℝ} (hM_meas : MeasurableSet M)
    (hM_null : volume M = 0) {α β : ℝ} (hα : α ≠ 0) :
    ∀ᵐ p : ℝ × ℝ ∂volume, α * p.1 + β * p.2 ∉ M := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | β * p.1 + α * p.2 ∉ M} :=
    (hM_meas.preimage (by fun_prop)).compl
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, β * p.1 + α * p.2 ∉ M := by
    refine (Measure.ae_prod_iff_ae_ae hmeas).mpr
      (Filter.Eventually.of_forall fun t ↦ ae_iff.mpr ?_)
    have heq : {x : ℝ | ¬β * t + α * x ∉ M} = (α * ·) ⁻¹' ((β * t + ·) ⁻¹' M) := by
      ext x; simp [Classical.not_not]
    rw [heq, Real.volume_preimage_mul_left hα,
      (measurePreserving_add_left volume (β * t)).measure_preimage hM_meas.nullMeasurableSet,
      hM_null, mul_zero]
  have hae_swap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hae
  rw [Measure.volume_eq_prod]
  exact hae_swap.mono fun _ hp hmem ↦ hp (by dsimp [Prod.swap]; rwa [add_comm])

private lemma stronglyMeasurable_q0_integral {n : ℕ} {q₀ : ℝ → OpMat n}
    (hq₀ : StronglyMeasurable q₀) {c d : ℝ × ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    {φ₁ φ₂ : (ℝ × ℝ) × ℝ → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦
      ∫ τ, (Ioc (c p) (d p)).indicator
        (fun τ ↦ (q₀ τ).comp (q₀ (φ₁ (p, τ)) - q₀ (φ₂ (p, τ)))) τ) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {z | c z.1 < z.2 ∧ z.2 ≤ d z.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt (hc.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hd.measurable.comp measurable_fst))
  let G : (ℝ × ℝ) × ℝ → OpMat n := fun z ↦ (q₀ z.2).comp (q₀ (φ₁ z) - q₀ (φ₂ z))
  have hG : StronglyMeasurable G :=
    continuous_comp_opMat_left.comp_stronglyMeasurable
      ((hq₀.comp_measurable measurable_snd).prodMk
        ((hq₀.comp_measurable hφ₁.measurable).sub (hq₀.comp_measurable hφ₂.measurable)))
  have hind : (fun p : ℝ × ℝ ↦ ∫ τ, (Ioc (c p) (d p)).indicator (fun τ ↦ G (p, τ)) τ) =
      fun p ↦ ∫ τ, S.indicator G (p, τ) := rfl
  rw [hind]; exact (hG.indicator hS).integral_prod_right'

private lemma measurableSet_spacetimeTri (T : ℝ) : MeasurableSet (spacetimeTri T) :=
  measurableSet_charTri T

/-- Joint almost-everywhere strong measurability of `(x, t) ↦ wtTT q x t` on `spacetimeTri T`. -/
theorem aestronglyMeasurable_wtTT {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (Function.uncurry (wtTT q)) (volume.restrict (spacetimeTri T)) := by
  let fT : ℝ → OpMat n := (Icc 0 T).indicator (qCLM q)
  have hfT : AEStronglyMeasurable fT volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr (hq T hT)).aestronglyMeasurable
  let q₀ : ℝ → OpMat n := hfT.mk fT
  have hq₀ : StronglyMeasurable q₀ := hfT.stronglyMeasurable_mk
  have hq₀_ae : fT =ᵐ[volume] q₀ := hfT.ae_eq_mk
  obtain ⟨M, hSM, hM_meas, hM_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hq₀_ae)
  have hae1 := ae_affine_notMem_of_null hM_meas hM_null (α := -(1 / 2)) (β := 1 / 2) (by norm_num)
  have hae2 := ae_affine_notMem_of_null hM_meas hM_null (α := 1 / 2) (β := 1 / 2) (by norm_num)
  have hsm_I1 := stronglyMeasurable_q0_integral hq₀
    (c := fun _ : ℝ × ℝ ↦ 0) (d := Prod.fst) continuous_const continuous_fst
    (φ₁ := fun z ↦ (z.1.2 - z.1.1) / 2 + z.2) (φ₂ := fun z ↦ (z.1.2 - z.1.1) / 2)
    (by fun_prop) (by fun_prop)
  have hsm_I2 := stronglyMeasurable_q0_integral hq₀
    (c := fun _ : ℝ × ℝ ↦ 0) (d := fun p ↦ (p.2 - p.1) / 2) continuous_const (by fun_prop)
    (φ₁ := fun z ↦ (z.1.2 - z.1.1) / 2 - z.2) (φ₂ := fun z ↦ (z.1.2 - z.1.1) / 2)
    (by fun_prop) (by fun_prop)
  have hsm_I3 := stronglyMeasurable_q0_integral hq₀
    (c := Prod.fst) (d := fun p ↦ (p.2 + p.1) / 2) continuous_fst (by fun_prop)
    (φ₁ := fun z ↦ (z.1.2 + z.1.1) / 2) (φ₂ := fun z ↦ (z.1.2 + z.1.1) / 2 - z.2)
    (by fun_prop) (by fun_prop)
  have hw_meas : ∀ (g : ℝ × ℝ → ℝ), Continuous g →
      (∀ p ∈ spacetimeTri T, (g p, g p) ∈ spacetimeTri T) →
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (q₀ (g p)).comp (wOp q (g p) (g p)))
        (volume.restrict (spacetimeTri T)) := fun g hg hgm ↦
    continuous_comp_opMat_left.comp_aestronglyMeasurable
      ((hq₀.comp_measurable hg.measurable).aestronglyMeasurable.prodMk
        (((continuousOn_wOp hq T).comp (hg.prodMk hg).continuousOn hgm).aestronglyMeasurable
          (measurableSet_spacetimeTri T)))
  have hw1 := hw_meas (fun p ↦ (p.2 - p.1) / 2) (by fun_prop) fun _ hp ↦
    ⟨by linarith [hp.2.1], le_rfl, by linarith [hp.1, hp.2.2]⟩
  have hw2 := hw_meas (fun p ↦ (p.2 + p.1) / 2) (by fun_prop) fun _ hp ↦
    ⟨by linarith [hp.1, hp.2.1], le_rfl, by linarith [hp.2.1, hp.2.2]⟩
  have hhat : AEStronglyMeasurable (Function.uncurry (wHatOp q))
      (volume.restrict (spacetimeTri T)) :=
    (continuousOn_wHatOp hq T).aestronglyMeasurable (measurableSet_spacetimeTri T)
  refine ((((hw1.const_smul (1 / 4 : ℂ)).sub (hw2.const_smul (1 / 4 : ℂ))).add
    (((hsm_I1.aestronglyMeasurable.add hsm_I2.aestronglyMeasurable).add
      hsm_I3.aestronglyMeasurable).const_smul (1 / 8 : ℂ))).add hhat).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_spacetimeTri T),
    ae_restrict_of_ae hae1, ae_restrict_of_ae hae2] with p hp hp1 hp2
  have hfT_eq : ∀ {s : ℝ}, s ∈ Icc 0 T → fT s = q₀ s → qCLM q s = q₀ s := fun hs h ↦ by
    rwa [show fT _ = _ from indicator_of_mem hs _] at h
  have hq_notMem : ∀ s : ℝ, s ∈ Icc 0 T → s ∉ M → qCLM q s = q₀ s := fun s hs hnm ↦
    hfT_eq hs (by_contra fun hne ↦ hnm (hSM hne))
  have hq_m : qCLM q ((p.2 - p.1) / 2) = q₀ ((p.2 - p.1) / 2) :=
    hq_notMem _ ⟨by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩
      (by rwa [show (p.2 - p.1) / 2 = -(1 / 2 : ℝ) * p.1 + (1 / 2 : ℝ) * p.2 by ring])
  have hq_p : qCLM q ((p.2 + p.1) / 2) = q₀ ((p.2 + p.1) / 2) :=
    hq_notMem _ ⟨by linarith [hp.1, hp.2.1], by linarith [hp.2.1, hp.2.2]⟩
      (by rwa [show (p.2 + p.1) / 2 = (1 / 2 : ℝ) * p.1 + (1 / 2 : ℝ) * p.2 by ring])
  have hint_eq : ∀ {a b : ℝ} (hab : a ≤ b) (ψ₁ ψ₂ : ℝ → ℝ)
      (hψ₁ : ∀ᵐ τ ∂volume, τ ∈ Ioc a b → qCLM q (ψ₁ τ) = q₀ (ψ₁ τ))
      (hψ₂ : ∀ᵐ τ ∂volume, τ ∈ Ioc a b → qCLM q (ψ₂ τ) = q₀ (ψ₂ τ))
      (hm : ∀ τ ∈ Ioc a b, τ ∈ Icc 0 T),
      (∫ τ, (Ioc a b).indicator (fun τ ↦ (q₀ τ).comp (q₀ (ψ₁ τ) - q₀ (ψ₂ τ))) τ) =
        ∫ τ in a..b, (qCLM q τ).comp (qCLM q (ψ₁ τ) - qCLM q (ψ₂ τ)) := by
    intro a b hab ψ₁ ψ₂ hψ₁ hψ₂ hm
    rw [MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hq₀_ae, hψ₁, hψ₂] with τ hτ0 hτ1 hτ2 hτ_mem
    rw [hfT_eq (hm τ hτ_mem) hτ0, hτ1 hτ_mem, hτ2 hτ_mem]
  have hae_add : ∀ c : ℝ, ∀ᵐ τ ∂volume, fT (c + τ) = q₀ (c + τ) := fun c ↦
    (measurePreserving_add_left volume c).quasiMeasurePreserving.ae_eq_comp hq₀_ae
  have hae_sub : ∀ c : ℝ, ∀ᵐ τ ∂volume, fT (c - τ) = q₀ (c - τ) := fun c ↦ ae_iff.mpr (by
    have hsub : {τ : ℝ | ¬fT (c - τ) = q₀ (c - τ)} ⊆ ((-1 : ℝ) * ·) ⁻¹' ((c + ·) ⁻¹' M) :=
      fun τ hτ ↦ by simp only [mem_preimage]; convert hSM hτ using 1; ring
    exact measure_mono_null hsub (by
      rw [Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
        (measurePreserving_add_left volume c).measure_preimage hM_meas.nullMeasurableSet,
        hM_null, mul_zero]))
  have hi1 := hint_eq hp.1 (fun τ ↦ (p.2 - p.1) / 2 + τ) (fun _ ↦ (p.2 - p.1) / 2)
    ((hae_add ((p.2 - p.1) / 2)).mono fun _ hτ hm ↦
      hfT_eq ⟨by linarith [hp.2.1, hm.1], by linarith [hp.2.1, hp.2.2, hm.2]⟩ hτ)
    (Filter.Eventually.of_forall fun _ _ ↦ hq_m)
    fun _ hm ↦ ⟨hm.1.le, hm.2.trans (hp.2.1.trans hp.2.2)⟩
  have hi2 := hint_eq (by linarith [hp.2.1] : 0 ≤ (p.2 - p.1) / 2)
    (fun τ ↦ (p.2 - p.1) / 2 - τ) (fun _ ↦ (p.2 - p.1) / 2)
    ((hae_sub ((p.2 - p.1) / 2)).mono fun _ hτ hm ↦
      hfT_eq ⟨by linarith [hm.2], by linarith [hp.1, hp.2.2, hm.1]⟩ hτ)
    (Filter.Eventually.of_forall fun _ _ ↦ hq_m)
    fun _ hm ↦ ⟨hm.1.le, by linarith [hp.1, hp.2.2, hm.2]⟩
  have hi3 := hint_eq (by linarith [hp.2.1] : p.1 ≤ (p.2 + p.1) / 2)
    (fun _ ↦ (p.2 + p.1) / 2) (fun τ ↦ (p.2 + p.1) / 2 - τ)
    (Filter.Eventually.of_forall fun _ _ ↦ hq_p)
    ((hae_sub ((p.2 + p.1) / 2)).mono fun _ hτ hm ↦
      hfT_eq ⟨by linarith [hp.2.1, hm.2], by linarith [hp.1, hp.2.2, hm.1]⟩ hτ)
    fun _ hm ↦ ⟨hp.1.trans hm.1.le, by linarith [hp.2.1, hp.2.2, hm.2]⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.uncurry]
  rw [hi1, hi2, hi3, ← hq_m, ← hq_p]; exact (wtTT_eq_unsplit q p.1 p.2).symm

/-- Joint almost-everywhere strong measurability of `(x, t) ↦ wtXX q x t` on `spacetimeTri T`. -/
theorem aestronglyMeasurable_wtXX {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (Function.uncurry (wtXX q)) (volume.restrict (spacetimeTri T)) := by
  let fT : ℝ → OpMat n := (Icc 0 T).indicator (qCLM q)
  have hfT : AEStronglyMeasurable fT volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr (hq T hT)).aestronglyMeasurable
  have hfT_fst : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fT p.1)
      (volume.restrict (spacetimeTri T)) :=
    (by rw [Measure.volume_eq_prod]; exact hfT.comp_fst :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fT p.1) volume).mono_measure Measure.restrict_le_self
  have hqw : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (qCLM q p.1).comp (wOp q p.1 p.2))
      (volume.restrict (spacetimeTri T)) := by
    refine (continuous_comp_opMat_left.comp_aestronglyMeasurable
      (hfT_fst.prodMk ((continuousOn_wOp hq T).aestronglyMeasurable
        (measurableSet_spacetimeTri T)))).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_spacetimeTri T)] with p hp
    have hmem : p.1 ∈ Icc 0 T := ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have hind : fT p.1 = qCLM q p.1 := indicator_of_mem hmem (qCLM q)
    change (fT p.1).comp (wOp q p.1 p.2) = (qCLM q p.1).comp (wOp q p.1 p.2)
    rw [hind]
  exact ((aestronglyMeasurable_wtTT hq hT).add hqw).congr
    (Filter.Eventually.of_forall fun p ↦ (wtXX_def q p.1 p.2).symm)

private lemma stronglyMeasurable_indicator_of_continuousOn_open {X E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Zero E] {V : Set X} (hV : IsOpen V) {g : X → E}
    (hg : ContinuousOn g V) : StronglyMeasurable (V.indicator g) := by
  rw [stronglyMeasurable_iff_measurable]
  refine measurable_of_isOpen fun W hW ↦ ?_
  by_cases h0 : (0 : E) ∈ W
  · have heq : V.indicator g ⁻¹' W = Vᶜ ∪ (V ∩ g ⁻¹' W) := by
      ext x; by_cases hx : x ∈ V <;> simp [hx, h0]
    rw [heq]
    exact hV.isClosed_compl.measurableSet.union (hg.isOpen_inter_preimage hV hW).measurableSet
  · have heq : V.indicator g ⁻¹' W = V ∩ g ⁻¹' W := by
      ext x; by_cases hx : x ∈ V <;> simp [hx, h0]
    rw [heq]; exact (hg.isOpen_inter_preimage hV hW).measurableSet

private lemma hasDerivAt_iff_rat_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x t : ℝ} (hx : 0 < x) (hxt : x < t)
    (hf : ContinuousOn f (Ioo 0 t)) (L : E) :
    HasDerivAt f L x ↔
      ∀ k : ℕ, ∃ m : ℕ, ∀ r : ℚ, r ≠ 0 → |(r : ℝ)| < 1 / ((m : ℝ) + 1) →
        0 < x + (r : ℝ) → x + (r : ℝ) < t →
          ‖((r : ℝ)⁻¹ • (f (x + (r : ℝ)) - f x)) - L‖ ≤ 1 / ((k : ℝ) + 1) := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h k
    obtain ⟨δ, hδ, hball⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
    refine ⟨m, fun r hr hrm _ _ ↦ ?_⟩
    have hm1 : 1 / ((m : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left (lt_trans hm (by linarith : (m : ℝ) < (m : ℝ) + 1)) hδ
      rwa [mul_inv_cancel₀ hδ.ne'] at hmul
    have hb := hball (Rat.cast_ne_zero.mpr hr)
      (by simpa only [dist_zero_right, Real.norm_eq_abs] using lt_trans hrm hm1)
    rw [dist_eq_norm] at hb; exact hb.le
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hm := mul_lt_mul_of_pos_right (lt_trans hk (by linarith : (k : ℝ) < (k : ℝ) + 1)) hε
      rw [div_mul_cancel₀ 2 hε.ne'] at hm; linarith
    obtain ⟨m, hm⟩ := h k
    let V₀ : Set ℝ :=
      {u : ℝ | u ≠ 0 ∧ |(u : ℝ)| < 1 / ((m : ℝ) + 1) ∧ 0 < x + u ∧ x + u < t}
    have hV₀_open : IsOpen V₀ := isOpen_ne.inter
      ((isOpen_lt continuous_abs continuous_const).inter
        ((isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
          (isOpen_lt (continuous_const.add continuous_id) continuous_const)))
    let g : ℝ → ℝ := fun u ↦ ‖u⁻¹ • (f (x + u) - f x) - L‖
    have hg_cont : ContinuousOn g V₀ := fun u hu ↦
      (((continuousAt_id.inv₀ hu.1).smul (((hf.continuousAt (Ioo_mem_nhds hu.2.2.1 hu.2.2.2)).comp
        (continuous_const.add continuous_id).continuousAt).sub continuousAt_const)).sub
          continuousAt_const).norm.continuousWithinAt
    refine ⟨min (1 / ((m : ℝ) + 1)) (min x (t - x)), by positivity, fun u hu_ne hu_dist ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hu_dist
    have hu_xt : |u| < min x (t - x) := lt_of_lt_of_le hu_dist (min_le_right _ _)
    rw [lt_min_iff, abs_lt, abs_lt] at hu_xt
    have hu_mem : u ∈ V₀ :=
      ⟨hu_ne, lt_of_lt_of_le hu_dist (min_le_left _ _), by linarith, by linarith⟩
    have hle : g u ≤ 1 / ((k : ℝ) + 1) := by
      by_contra hgt; push Not at hgt
      have hopen_gt :=
        hg_cont.isOpen_inter_preimage hV₀_open (isOpen_Ioi (a := 1 / ((k : ℝ) + 1)))
      obtain ⟨δ', _, hsub⟩ := Metric.isOpen_iff.mp hopen_gt u ⟨hu_mem, hgt⟩
      obtain ⟨r, _, _⟩ := exists_rat_btwn (show u - δ' < u + δ' by linarith)
      have hr_mem : (r : ℝ) ∈ V₀ ∩ g ⁻¹' Ioi (1 / ((k : ℝ) + 1)) := hsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩)
      exact not_le.mpr hr_mem.2
        (hm r (Rat.cast_ne_zero.mp hr_mem.1.1) hr_mem.1.2.1 hr_mem.1.2.2.1 hr_mem.1.2.2.2)
    rw [dist_eq_norm]; exact lt_of_le_of_lt hle hk_lt

private lemma ae_sector_hasDerivAt_of_ae_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {F G : ℝ → ℝ → E}
    (hF_cont : ContinuousOn (Function.uncurry F) {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2})
    (hG_meas : AEStronglyMeasurable (Function.uncurry G)
      (volume.restrict {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}))
    (hslice : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂volume.restrict (Ioo 0 t),
      HasDerivAt (fun y ↦ F y t) (G x t) x) :
    ∀ᵐ x ∂volume.restrict (Ici 0), ∀ᵐ t ∂volume.restrict (Ioi x),
      HasDerivAt (fun y ↦ F y t) (G x t) x := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  let W₂ : ℝ × ℝ → E := U.indicator (hG_meas.mk (Function.uncurry G))
  have hW₂_sm : StronglyMeasurable W₂ := hG_meas.stronglyMeasurable_mk.indicator hU_meas
  have hW₂_ae_U : Function.uncurry G =ᵐ[volume.restrict U] W₂ := by
    filter_upwards [ae_restrict_mem hU_meas, hG_meas.ae_eq_mk] with p hp heq
    dsimp only [W₂]; rw [indicator_of_mem hp, heq]
  have hW₂_ae_prod : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p ∈ U → G p.1 p.2 = W₂ p := by
    rw [← Measure.volume_eq_prod]; exact (ae_restrict_iff' hU_meas).mp hW₂_ae_U
  let Vset (m : ℕ) (r : ℚ) : Set (ℝ × ℝ) :=
    U ∩ {p : ℝ × ℝ | r ≠ 0 ∧ |(r : ℝ)| < 1 / ((m : ℝ) + 1) ∧
      0 < p.1 + (r : ℝ) ∧ p.1 + (r : ℝ) < p.2}
  let itemSet (k m : ℕ) (r : ℚ) : Set (ℝ × ℝ) :=
    (U \ Vset m r) ∪ {p ∈ Vset m r |
      ‖((r : ℝ)⁻¹ • (F (p.1 + (r : ℝ)) p.2 - F p.1 p.2)) - W₂ p‖ ≤ 1 / ((k : ℝ) + 1)}
  let Grat : Set (ℝ × ℝ) := U ∩ ⋂ k : ℕ, ⋃ m : ℕ, ⋂ r : ℚ, itemSet k m r
  have hGrat_meas : MeasurableSet Grat := by
    refine hU_meas.inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iInter fun r ↦ ?_)
    have hV_open : IsOpen (Vset m r) := hU_open.inter
      (isOpen_const.inter (isOpen_const.inter
        ((isOpen_lt continuous_const (continuous_fst.add continuous_const)).inter
          (isOpen_lt (continuous_fst.add continuous_const) continuous_snd))))
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦
        (r : ℝ)⁻¹ • (F (p.1 + (r : ℝ)) p.2 - F p.1 p.2)) (Vset m r) :=
      ((hF_cont.comp (s := Vset m r) (f := fun p : ℝ × ℝ ↦ (p.1 + (r : ℝ), p.2)) (by fun_prop)
        fun _ hp ↦ ⟨hp.2.2.2.1, hp.2.2.2.2⟩).sub (hF_cont.mono inter_subset_left)).const_smul _
    have hsm := (stronglyMeasurable_indicator_of_continuousOn_open hV_open hc1).sub
      (hW₂_sm.indicator hV_open.measurableSet)
    have hsub_meas : MeasurableSet {p ∈ Vset m r |
        ‖((r : ℝ)⁻¹ • (F (p.1 + (r : ℝ)) p.2 - F p.1 p.2)) - W₂ p‖ ≤ 1 / ((k : ℝ) + 1)} := by
      have heq : {p ∈ Vset m r |
            ‖((r : ℝ)⁻¹ • (F (p.1 + (r : ℝ)) p.2 - F p.1 p.2)) - W₂ p‖ ≤ 1 / ((k : ℝ) + 1)} =
          Vset m r ∩ {p | ‖(Vset m r).indicator (fun p : ℝ × ℝ ↦
            (r : ℝ)⁻¹ • (F (p.1 + (r : ℝ)) p.2 - F p.1 p.2)) p -
            (Vset m r).indicator W₂ p‖ ≤ 1 / ((k : ℝ) + 1)} := by
        ext p; by_cases hp : p ∈ Vset m r <;> simp [hp]
      rw [heq]
      exact hV_open.measurableSet.inter (measurableSet_le hsm.norm.measurable measurable_const)
    exact (hU_meas.diff hV_open.measurableSet).union hsub_meas
  have hmem_Grat : ∀ p ∈ U, p ∈ Grat ↔ HasDerivAt (fun y ↦ F y p.2) (W₂ p) p.1 := by
    intro p hp
    have hf_slice : ContinuousOn (fun y ↦ F y p.2) (Ioo 0 p.2) :=
      hF_cont.comp (s := Ioo 0 p.2) (f := fun y : ℝ ↦ (y, p.2)) (by fun_prop)
        fun _ hy ↦ ⟨hy.1, hy.2⟩
    have hG_iff : p ∈ Grat ↔ ∀ k : ℕ, ∃ m : ℕ, ∀ r : ℚ, p ∈ itemSet k m r := by
      simp [Grat, hp]
    rw [hasDerivAt_iff_rat_of_continuousOn hp.1 hp.2 hf_slice (W₂ p), hG_iff]
    refine forall_congr' fun k ↦ exists_congr fun m ↦ forall_congr' fun r ↦ ?_
    by_cases hV : p ∈ Vset m r
    · have hit : p ∈ itemSet k m r ↔
          ‖((r : ℝ)⁻¹ • (F (p.1 + (r : ℝ)) p.2 - F p.1 p.2)) - W₂ p‖ ≤ 1 / ((k : ℝ) + 1) := by
        simp [itemSet, hV]
      rw [hit]
      exact ⟨fun h _ _ _ _ ↦ h, fun h ↦ h hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2⟩
    · have hit : p ∈ itemSet k m r := Or.inl ⟨hp, hV⟩
      exact ⟨fun _ hr hrm hpos hlt ↦ (hV ⟨hp, hr, hrm, hpos, hlt⟩).elim, fun _ ↦ hit⟩
  have hW₂_swap := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hW₂_ae_prod)
  have hGrat_swap : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, (q.2, q.1) ∈ U → (q.2, q.1) ∈ Grat := by
    have hm : MeasurableSet {q : ℝ × ℝ | (q.2, q.1) ∈ U → (q.2, q.1) ∈ Grat} := by
      have heq : {q : ℝ × ℝ | (q.2, q.1) ∈ U → (q.2, q.1) ∈ Grat} =
          (Prod.swap ⁻¹' (U \ Grat))ᶜ := by ext q; simp [Prod.swap]
      rw [heq]
      exact ((hU_meas.diff hGrat_meas).preimage measurable_swap).compl
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [hW₂_swap] with t ht_eq
    rcases le_or_gt t 0 with ht0 | ht0
    · exact Filter.Eventually.of_forall fun x hxU ↦ (by linarith [hxU.1, hxU.2] : False).elim
    · have hae_x := (ae_restrict_iff' measurableSet_Ioo).mp (hslice t ht0)
      filter_upwards [hae_x, ht_eq] with x hx1 hx2 hxU
      have hd := hx1 ⟨hxU.1, hxU.2⟩
      dsimp [Prod.swap] at hx2; rw [hx2 hxU] at hd
      exact (hmem_Grat (x, t) hxU).mpr hd
  have hGrat_prod : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p ∈ U → p ∈ Grat :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hGrat_swap
  have hboth := Measure.ae_ae_of_ae_prod (hGrat_prod.and hW₂_ae_prod)
  have hx_ne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hboth, hx_ne0] with x hx_t hx0 hx_nonneg
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hx_t] with t ⟨htG, htW⟩ hxt
  have hpU : (x, t) ∈ U := ⟨hx_pos, hxt⟩
  rw [htW hpU]; exact (hmem_Grat (x, t) hpU).mp (htG hpU)

private lemma ae_spacetime_hasDerivAt_wtX {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    ∀ᵐ x ∂volume.restrict (Ici 0), ∀ᵐ t ∂volume.restrict (Ioi x),
      HasDerivAt (fun y ↦ wtX q y t) (wtXX q x t) x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ wtOp q z t) y) (wtXX q x t) x := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  have hcont_U : ContinuousOn (Function.uncurry (wtX q)) U := fun p hp ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt p.2
    have hmem : spacetimeTri (N : ℝ) ∈ 𝓝 p := by
      filter_upwards [hU_open.mem_nhds hp,
        (isOpen_lt continuous_snd continuous_const).mem_nhds hN] with z hz1 hz2
      exact ⟨hz1.1.le, hz1.2.le, hz2.le⟩
    exact ((continuousOn_wtX hq N).continuousAt hmem).continuousWithinAt
  have hwtXX_meas : AEStronglyMeasurable (Function.uncurry (wtXX q)) (volume.restrict U) := by
    have hcov : U = ⋃ N : ℕ, U ∩ spacetimeTri (N : ℝ) := by
      ext p; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
      obtain ⟨N, hN⟩ := exists_nat_gt p.2; exact ⟨N, hp, hp.1.le, hp.2.le, hN.le⟩
    rw [hcov]
    exact aestronglyMeasurable_iUnion_iff.mpr fun N ↦
      (aestronglyMeasurable_wtXX hq (Nat.cast_nonneg N)).mono_set inter_subset_right
  have hae := ae_sector_hasDerivAt_of_ae_slice hcont_U hwtXX_meas fun t ht ↦ by
    filter_upwards [ae_hasDerivAt_wtX_x hq ht] with x hx using hx.1
  have hx_ne0 : ∀ᵐ x : ℝ ∂volume.restrict (Ici 0), x ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Ici, hx_ne0, hae] with x hx0 hx_ne ht_ae
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_ne)
  rw [ae_restrict_iff' measurableSet_Ioi] at ht_ae ⊢
  filter_upwards [ht_ae] with t hd hxt
  refine ⟨hd hxt, (hd hxt).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hx_pos hxt] with y hy
  exact (hasDerivAt_wtOp_x hq hy.1 hy.2).deriv

/-- Second-order summability and almost-everywhere wave equation for the regular Goursat kernel
$\tilde w(x, t)$ when $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$. -/
theorem lemma_wt_regularity {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x ↦ wtTT q x t) (Icc 0 t) volume) ∧
    (∀ x : ℝ, 0 ≤ x → LocallyIntegrableOn (fun t ↦ wtTT q x t) (Ici x) volume) ∧
    (∀ t : ℝ, 0 < t → ∀ᵐ x ∂volume.restrict (Ioo 0 t),
      HasDerivAt (fun y ↦ deriv (fun z ↦ wtOp q z t) y) (wtXX q x t) x ∧
      wtTT q x t - deriv (fun y ↦ deriv (fun z ↦ wtOp q z t) y) x +
        (qCLM q x).comp (wOp q x t) = 0) ∧
    (∀ᵐ x ∂volume.restrict (Ici 0), ∀ᵐ t ∂volume.restrict (Ioi x),
      HasDerivAt (deriv (wtOp q x)) (wtTT q x t) t ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ wtOp q z t) y) (wtXX q x t) x ∧
      deriv (deriv (wtOp q x)) t - deriv (fun y ↦ deriv (fun z ↦ wtOp q z t) y) x +
        (qCLM q x).comp (wOp q x t) = 0) := by
  refine ⟨fun _ ht ↦ integrableOn_wtTT_x hq ht,
    fun _ hx ↦ locallyIntegrableOn_wtTT_t hq hx, fun t ht ↦ ?_, ?_⟩
  · filter_upwards [ae_hasDerivAt_wtX_x hq ht] with x ⟨_, hd⟩
    exact ⟨hd, by rw [hd.deriv]; exact wtTT_sub_wtXX_add_comp_wOp q x t⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ici, ae_spacetime_hasDerivAt_wtX hq]
      with x hx hae_t
    filter_upwards [ae_hasDerivAt_wtT_t hq hx, hae_t] with t ⟨_, hdt⟩ ⟨_, hdx⟩
    exact ⟨hdt, hdx, by rw [hdt.deriv, hdx.deriv]; exact wtTT_sub_wtXX_add_comp_wOp q x t⟩

/-- Finiteness of the second-derivative $L^2$ constant
$b_3 = \int_0^T (\int_x^T \|\tilde w_{xx}(x, t)\|\,dt)^2\,dx$ when $q \in L^2([0,T])$. -/
theorem integrableOn_sq_integral_norm_wtXX {n : ℕ} {q : ℝ → Mat n} {T : ℝ}
    (hT : 0 ≤ T) (hq : IsLocallySummablePotential q) (hq2 : IsL2PotentialOn T q) :
    IntegrableOn (fun x ↦ (∫ t in x..T, ‖wtXX q x t‖) ^ 2) (Ioo 0 T) volume ∧
    IntegrableOn (fun x ↦ (∫ t in x..T, ‖wtXX q x t‖) ^ 2) (Icc 0 T) volume ∧
    0 ≤ ∫ x in (0 : ℝ)..T, (∫ t in x..T, ‖wtXX q x t‖) ^ 2 := by
  let a₁ : ℝ := (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖qCLM q s‖
  let b₄ : ℝ := sSup ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T)
  let C : ℝ := 2 * a₁ * b₄ + 6 * a₁ ^ 2 + 9 * T * a₁ ^ 2 * b₄
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ ‖wOp q p.1 p.2‖) '' spacetimeTri T) :=
    ((isCompact_spacetimeTri T).image_of_continuousOn ((continuousOn_wOp hq T).norm)).bddAbove
  have hw_le : ∀ y s, (y, s) ∈ spacetimeTri T → ‖wOp q y s‖ ≤ b₄ :=
    fun y s h ↦ le_csSup hbdd ⟨(y, s), h, rfl⟩
  have hb₄_nn : 0 ≤ b₄ := (norm_nonneg (wOp q 0 0)).trans (hw_le 0 0 ⟨le_rfl, le_rfl, hT⟩)
  let ψ (x : ℝ) : ℝ := ∫ t in x..T, ‖wtXX q x t‖
  have hψ_ae : AEStronglyMeasurable ψ (volume.restrict (Ioo 0 T)) := by
    let F_ind := (spacetimeTri T).indicator (fun p : ℝ × ℝ ↦ ‖wtXX q p.1 p.2‖)
    have hF_ind : AEStronglyMeasurable F_ind volume :=
      (aestronglyMeasurable_indicator_iff (measurableSet_spacetimeTri T)).mpr
        (aestronglyMeasurable_wtXX hq hT).norm
    have hae_eq :
        (fun x : ℝ ↦ ∫ t, (hF_ind.mk F_ind) (x, t)) =ᵐ[volume.restrict (Ioo 0 T)] ψ := by
      have hae_prod : hF_ind.mk F_ind =ᵐ[volume.prod volume] F_ind := by
        rw [← Measure.volume_eq_prod]; exact hF_ind.ae_eq_mk.symm
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with x hx_t hx_mem
      dsimp only [ψ]
      rw [intervalIntegral.integral_of_le hx_mem.2.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hx_ne : ∀ᵐ t : ℝ ∂volume, t ≠ x := ae_iff.mpr (by simp)
      filter_upwards [hx_t, hx_ne] with t ht hne
      rw [ht]
      dsimp only [F_ind]
      by_cases ht_ioc : t ∈ Ioc x T
      · rw [indicator_of_mem ht_ioc, indicator_of_mem
          (show (x, t) ∈ spacetimeTri T from ⟨hx_mem.1.le, ht_ioc.1.le, ht_ioc.2⟩)]
      · rw [indicator_of_notMem ht_ioc]
        rw [indicator_of_notMem (fun (h : (x, t) ∈ spacetimeTri T) ↦
          ht_ioc ⟨lt_of_le_of_ne h.2.1 hne.symm, h.2.2⟩)]
    exact hF_ind.stronglyMeasurable_mk.integral_prod_right'.aestronglyMeasurable.congr hae_eq
  have hmaj_int : IntegrableOn (fun x ↦ 2 * C ^ 2 + 2 * (T * b₄) ^ 2 * ‖qCLM q x‖ ^ 2)
      (Ioo 0 T) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
      ((((isL2PotentialOn_iff T q).mp hq2).integrable_norm_pow (p := 2) two_ne_zero).const_mul _)
  have hsq_oo : IntegrableOn (fun x ↦ (ψ x) ^ 2) (Ioo 0 T) volume := by
    refine hmaj_int.mono' (hψ_ae.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_le : x ≤ T := hx.2.le
    have hx_nn : 0 ≤ x := hx.1.le
    have hψ_nn : 0 ≤ ψ x := intervalIntegral.integral_nonneg hx_le fun _ _ ↦ norm_nonneg _
    have h_ii_tt : IntervalIntegrable (fun t ↦ ‖wtTT q x t‖) volume x T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx_le).mpr
        (integrableOn_wtTT_t hq hx_nn hx_le).norm
    have h_ii_qw : IntervalIntegrable (fun t ↦ ‖qCLM q x‖ * ‖wOp q x t‖) volume x T :=
      (((continuousOn_wOp hq T).comp (s := Icc x T) (continuousOn_const.prodMk continuousOn_id)
        fun _ ht ↦ ⟨hx_nn, ht.1, ht.2⟩).norm.const_mul _).intervalIntegrable_of_Icc hx_le
    have h_ii_xx : IntervalIntegrable (fun t ↦ ‖wtXX q x t‖) volume x T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx_le).mpr
        (integrableOn_wtXX_t hq hx_nn hx_le).norm
    have h_pt : (∫ t in x..T, ‖wtXX q x t‖) ≤
        (∫ t in x..T, ‖wtTT q x t‖) + ∫ t in x..T, ‖qCLM q x‖ * ‖wOp q x t‖ := by
      rw [← intervalIntegral.integral_add h_ii_tt h_ii_qw]
      refine intervalIntegral.integral_mono_on hx_le h_ii_xx (h_ii_tt.add h_ii_qw) fun t _ ↦ ?_
      rw [wtXX_def]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le (qCLM q x) (wOp q x t)))
    have h_qw_le : (∫ t in x..T, ‖qCLM q x‖ * ‖wOp q x t‖) ≤ T * b₄ * ‖qCLM q x‖ := by
      have hconst := intervalIntegral.integral_mono_on hx_le h_ii_qw
        (intervalIntegrable_const (c := b₄ * ‖qCLM q x‖)) fun t ht ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hw_le x t ⟨hx_nn, ht.1, ht.2⟩) (norm_nonneg _)
      refine hconst.trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      calc (T - x) * (b₄ * ‖qCLM q x‖) ≤ T * (b₄ * ‖qCLM q x‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T * b₄ * ‖qCLM q x‖ := by ring
    have h_tt_le : (∫ t in x..T, ‖wtTT q x t‖) ≤ C :=
      integral_norm_wtTT_le hq hT ⟨hx_nn, hx_le⟩
    have hψ_le : ψ x ≤ C + T * b₄ * ‖qCLM q x‖ := h_pt.trans (add_le_add h_tt_le h_qw_le)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (ψ x) ^ 2 ≤ (C + T * b₄ * ‖qCLM q x‖) ^ 2 := pow_le_pow_left₀ hψ_nn hψ_le 2
      _ ≤ 2 * C ^ 2 + 2 * (T * b₄) ^ 2 * ‖qCLM q x‖ ^ 2 := by
          nlinarith [sq_nonneg (C - T * b₄ * ‖qCLM q x‖)]
  exact ⟨hsq_oo, hsq_oo.congr_set_ae Ioo_ae_eq_Icc.symm,
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _⟩

end Papers.arxiv_2503_09397
