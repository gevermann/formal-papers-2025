/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.KineticStability

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Kinetic Well-Posedness: Approximation, Global Existence, and Theorem 4

Constructs global-in-time `W₁`-continuous weak solutions to `\eqref{eq: kinet}` for arbitrary
compactly supported `f₀ ∈ P₁(ℝ^d)`, Lipschitz communication weights `ψ`, general population growth
`(b, N)` (`HasPopulationGrowth b N`), and bounded measurable incoming profiles `X(t, N_t)`
(Proposition 7 `\label{proposition: Kinet_Well-posedness}` and Theorem 4
`\label{thm: Well_posedness2}` of `arXiv:2505.19791`), together with a non-Dirac `d = 2` witness.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)
private abbrev W1Euc (d : ℕ) := TauCeti.WassersteinSpace 1 (Euc d)

section PiecewiseEmpiricalApprox

variable {d : ℕ}

private def projClosedBall (R : ℝ) (z : Euc d) : Euc d :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

private lemma measurable_projClosedBall (R : ℝ) : Measurable (projClosedBall (d := d) R) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id ((measurable_const.div continuous_norm.measurable).smul measurable_id)

private lemma norm_projClosedBall_le {R : ℝ} (hR : 0 ≤ R) (z : Euc d) :
    ‖projClosedBall R z‖ ≤ R := by
  dsimp only [projClosedBall]
  split_ifs with hz
  · exact hz
  · have hzpos : 0 < ‖z‖ := hR.trans_lt (not_le.1 hz)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hzpos.le), div_mul_cancel₀ _ hzpos.ne']

private lemma edist_projClosedBall_le {R : ℝ} (hR : 0 ≤ R) {x z : Euc d} (hx : ‖x‖ ≤ R) :
    edist x (projClosedBall R z) ≤ edist x z := by
  dsimp only [projClosedBall]
  split_ifs with hz
  · exact le_rfl
  · have hzpos : 0 < ‖z‖ := hR.trans_lt (not_le.1 hz)
    set t : ℝ := R / ‖z‖
    have ht0 : 0 ≤ t := div_nonneg hR hzpos.le
    have ht1 : t < 1 := (div_lt_one hzpos).2 (not_le.1 hz)
    have hsq : ‖x - t • z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      have hid : ‖x - z‖ ^ 2 - ‖x - t • z‖ ^ 2 =
          (1 - t) * ((1 + t) * ‖z‖ ^ 2 - 2 * @inner ℝ _ _ x z) := by
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht0]
        ring
      have hinner : @inner ℝ _ _ x z ≤ R * ‖z‖ :=
        (le_abs_self _).trans ((abs_real_inner_le_norm x z).trans
          (mul_le_mul_of_nonneg_right hx hzpos.le))
      have htz : (1 + t) * ‖z‖ ^ 2 = ‖z‖ ^ 2 + R * ‖z‖ := by
        dsimp [t]; field_simp [hzpos.ne']
      have hdiff : 0 ≤ ‖x - z‖ ^ 2 - ‖x - t • z‖ ^ 2 := by
        rw [hid, htz]
        refine mul_nonneg (sub_nonneg.2 ht1.le) ?_
        nlinarith [not_le.1 hz, hzpos]
      linarith
    have hn : ‖x - t • z‖ ≤ ‖x - z‖ := by
      nlinarith [norm_nonneg (x - t • z), norm_nonneg (x - z)]
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hn

/-- Any `f₀ ∈ W₁(ℝ^d)` supported in `closedBall 0 Rin` can be `W₁`-approximated within `ε > 0`
by the empirical measure of a piecewise constant measurable profile `x₀ : ℝ → ℝ^d` on `[0, N₀]`
bounded by `Rin`. -/
theorem exists_piecewise_empirical_approx {Rin N₀ ε : ℝ} (hRin : 0 ≤ Rin) (hN₀ : 0 < N₀)
    (hε : 0 < ε) (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0) :
    ∃ (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (hx₀_m : Measurable x₀)
      (hx₀_bd : ∀ s ∈ Ioo (0 : ℝ) N₀, ‖x₀ s‖ ≤ Rin),
      (∀ s, ‖x₀ s‖ ≤ Rin) ∧
      dist (microEmpiricalWasserstein (fun _ ↦ N₀) (fun _ ↦ x₀) 0 hN₀ hx₀_m hx₀_bd) f₀ < ε := by
  classical
  let μ := (f₀ : ProbEuc d).toMeasure
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨s, T, hT_m, hT_s, hT_lp⟩ :=
    TauCeti.exists_eLpNorm_edist_le le_rfl ENNReal.one_ne_top f₀.hasFiniteMoment hε2
  let T' : Euc d → Euc d := fun x ↦ projClosedBall Rin (T x)
  let s' : Finset (Euc d) := s.image (projClosedBall Rin)
  have hT'_m : Measurable T' := (measurable_projClosedBall Rin).comp hT_m
  have hT'_s : ∀ x, T' x ∈ s' := fun x ↦ Finset.mem_image_of_mem _ (hT_s x)
  have hs'_bd : ∀ y ∈ s', ‖y‖ ≤ Rin := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨z, _, rfl⟩
    exact norm_projClosedBall_le hRin z
  have hT'_lp : eLpNorm (fun x ↦ edist x (T' x)) 1 μ ≤ ENNReal.ofReal (ε / 2) := by
    have hfm : AEStronglyMeasurable (fun x ↦ edist x (T' x)) μ :=
      (measurable_edist.comp (measurable_id.prodMk hT'_m)).aestronglyMeasurable
    have hle : eLpNorm (fun x ↦ edist x (T' x)) 1 μ ≤ eLpNorm (fun x ↦ edist x (T x)) 1 μ := by
      refine eLpNorm_mono_eNorm_ae hfm ?_
      filter_upwards [ae_iff.2 hf₀] with x hx
      have hxR : ‖x‖ ≤ Rin := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      simpa only [eNorm_eq_self] using edist_projClosedBall_le hRin hxR
    exact hle.trans hT_lp
  have hs'_ne : s'.Nonempty := ⟨T' 0, hT'_s 0⟩
  let m : ℕ := s'.card
  have hm_pos : 0 < m := Finset.Nonempty.card_pos hs'_ne
  let e : Fin m ≃ s' := s'.equivFin.symm
  let y (i : Fin m) : Euc d := (e i).1
  have hy_inj : Function.Injective y := fun _ _ h ↦ e.injective (Subtype.ext h)
  have hy_bd (i : Fin m) : ‖y i‖ ≤ Rin := hs'_bd _ (e i).2
  let p (i : Fin m) : ℝ := μ.real (T' ⁻¹' {y i})
  have hp_nn (i : Fin m) : 0 ≤ p i := measureReal_nonneg
  have hpre_meas (i : Fin m) : MeasurableSet (T' ⁻¹' {y i}) :=
    hT'_m (measurableSet_singleton _)
  have hpre_disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun i ↦ T' ⁻¹' {y i} := fun i _ j _ hij ↦
    Set.disjoint_left.2 fun x hx1 hx2 ↦ hij (hy_inj (hx1.symm.trans hx2))
  have hpre_univ : (⋃ i ∈ (Finset.univ : Finset (Fin m)), T' ⁻¹' {y i}) = univ := by
    ext x
    simp only [mem_iUnion, Finset.mem_univ, exists_const, mem_preimage,
      mem_singleton_iff, mem_univ, iff_true]
    obtain ⟨i, hi⟩ := e.surjective ⟨T' x, hT'_s x⟩
    exact ⟨i, by simpa [y] using congrArg Subtype.val hi.symm⟩
  have hp_sum : ∑ i : Fin m, p i = 1 := by
    have hμ_u : μ univ = ∑ i : Fin m, μ (T' ⁻¹' {y i}) := by
      rw [← hpre_univ, measure_biUnion_finset hpre_disj fun i _ ↦ hpre_meas i]
    have hp_real : (∑ i : Fin m, p i) = (∑ i : Fin m, μ (T' ⁻¹' {y i})).toReal := by
      simp only [p, measureReal_def]
      exact (ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _).symm
    rw [hp_real, ← hμ_u]
    simp [μ]
  let a (k : ℕ) : ℝ := N₀ * ∑ i : Fin m, if i.1 < k then p i else 0
  have ha0 : a 0 = 0 := by simp [a]
  have ham : a m = N₀ := by
    simp [a, Fin.is_lt, hp_sum]
  have ha_mono : Monotone a := fun j k hjk ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (h1.trans_le hjk))
      · exact hp_nn i
      · exact le_rfl) hN₀.le
  have ha_step (i : Fin m) : a (i.1 + 1) - a i.1 = N₀ * p i := by
    dsimp only [a]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      by_cases hlt : j.1 < i.1
      · simp [hlt, hlt.trans (Nat.lt_succ_self _)]
      · have hngt : ¬ j.1 < i.1 + 1 := fun h ↦ hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 h) hne)
        simp [hlt, hngt]
    · simp
  have hIco_disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun i ↦ Ico (a i.1) (a (i.1 + 1)) := by
    intro i _ j _ hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact Set.disjoint_left.2 fun s hs1 hs2 ↦ not_le.2 hs1.2 ((ha_mono hlt).trans hs2.1)
    · exact False.elim (hij (Fin.ext heq))
    · exact Set.disjoint_left.2 fun s hs1 hs2 ↦ not_le.2 hs2.2 ((ha_mono hgt).trans hs1.1)
  have hIco_union : (⋃ i ∈ (Finset.univ : Finset (Fin m)), Ico (a i.1) (a (i.1 + 1))) =
      Ico 0 N₀ := by
    ext s
    simp only [mem_iUnion, Finset.mem_univ, exists_const, mem_Ico]
    refine ⟨fun ⟨i, hi1, hi2⟩ ↦ ⟨ha0 ▸ ha_mono i.1.zero_le |>.trans hi1,
        hi2.trans_le (ham ▸ ha_mono i.2)⟩, fun ⟨hs0, hsN⟩ ↦ ?_⟩
    have hex : ∃ k : ℕ, k < m ∧ s < a (k + 1) :=
      ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one, by
        rwa [show m - 1 + 1 = m from Nat.sub_add_cancel hm_pos, ham]⟩
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    refine ⟨⟨k, hk.1⟩, ?_, hk.2⟩
    rcases Nat.eq_zero_or_pos k with hkz | hk_pos
    · simpa [hkz, ha0] using hs0
    · have hk1 : k - 1 < k := Nat.sub_lt hk_pos zero_lt_one
      have hnot := Nat.find_min hex hk1
      rw [Nat.sub_add_cancel hk_pos] at hnot
      exact not_lt.1 fun hlt ↦ hnot ⟨hk1.trans hk.1, hlt⟩
  let x₀ (s : ℝ) : Euc d := ∑ i : Fin m, (Ico (a i.1) (a (i.1 + 1))).indicator (fun _ ↦ y i) s
  have hx₀_m : Measurable x₀ :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico
  have hx₀_mem (i : Fin m) {s : ℝ} (hs : s ∈ Ico (a i.1) (a (i.1 + 1))) : x₀ s = y i := by
    dsimp only [x₀]
    rw [Finset.sum_eq_single i]
    · simp [hs]
    · intro j _ hji
      have hnot : s ∉ Ico (a j.1) (a (j.1 + 1)) :=
        Set.disjoint_left.1 (hIco_disj (Finset.mem_univ i) (Finset.mem_univ j) hji.symm) hs
      simp [hnot]
    · simp
  have hx₀_bd_all (s : ℝ) : ‖x₀ s‖ ≤ Rin := by
    by_cases hs : s ∈ Ico 0 N₀
    · rw [← hIco_union, mem_iUnion] at hs
      rcases hs with ⟨i, hi⟩
      simp only [mem_iUnion, exists_prop, Finset.mem_univ, true_and] at hi
      rw [hx₀_mem i hi]
      exact hy_bd i
    · have hx0 : x₀ s = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : s ∉ Ico (a i.1) (a (i.1 + 1)) := fun h ↦ hs (hIco_union ▸
          mem_biUnion (Finset.mem_univ i) h)
        simp [hnot]
      rw [hx0, norm_zero]
      exact hRin
  have hx₀_bd (s : ℝ) (_ : s ∈ Ioo 0 N₀) : ‖x₀ s‖ ≤ Rin := hx₀_bd_all s
  have hmeas_eq : microEmpiricalMeasure (fun _ ↦ N₀) (fun _ ↦ x₀) 0 = μ.map T' := by
    ext A hA
    rw [microEmpiricalMeasure_def, smul_apply, smul_eq_mul, Measure.map_apply hx₀_m hA,
      Measure.map_apply hT'_m hA, Measure.restrict_apply (hx₀_m hA)]
    have hvol_eq : volume (x₀ ⁻¹' A ∩ Ioo 0 N₀) = volume (x₀ ⁻¹' A ∩ Ico 0 N₀) := by
      refine le_antisymm (measure_mono (inter_subset_inter_right _ Ioo_subset_Ico_self)) ?_
      have hsub : x₀ ⁻¹' A ∩ Ico 0 N₀ ⊆ (x₀ ⁻¹' A ∩ Ioo 0 N₀) ∪ {0} := by
        intro s hs
        rcases eq_or_lt_of_le hs.2.1 with rfl | hs_pos
        · exact Or.inr rfl
        · exact Or.inl ⟨hs.1, hs_pos, hs.2.2⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp))
    let F : Finset (Fin m) := Finset.univ.filter (fun i ↦ y i ∈ A)
    have hpart_x : x₀ ⁻¹' A ∩ Ico 0 N₀ = ⋃ i ∈ F, Ico (a i.1) (a (i.1 + 1)) := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop, F, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨hsA, hs0⟩ ↦ ?_, fun ⟨i, hyA, his⟩ ↦
        ⟨(hx₀_mem i his).symm ▸ hyA, hIco_union ▸ mem_biUnion (Finset.mem_univ i) his⟩⟩
      have hs' : s ∈ ⋃ i ∈ (Finset.univ : Finset (Fin m)), Ico (a i.1) (a (i.1 + 1)) :=
        hIco_union.symm ▸ hs0
      simp only [mem_iUnion, exists_prop, Finset.mem_univ, true_and] at hs'
      rcases hs' with ⟨i, his⟩
      exact ⟨i, hx₀_mem i his ▸ hsA, his⟩
    have hpart_T : T' ⁻¹' A = ⋃ i ∈ F, T' ⁻¹' {y i} := by
      ext x
      simp only [mem_preimage, mem_iUnion, exists_prop, F, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun hxA ↦ ?_, fun ⟨i, hyA, hxi⟩ ↦ by
        simp only [mem_singleton_iff] at hxi; exact hxi ▸ hyA⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨T' x, hT'_s x⟩
      have hyx : T' x = y i := congrArg Subtype.val hi |>.symm
      exact ⟨i, hyx ▸ hxA, hyx⟩
    have hvol_sum : volume (x₀ ⁻¹' A ∩ Ico 0 N₀) = ENNReal.ofReal N₀ * μ (T' ⁻¹' A) := by
      rw [hpart_x, measure_biUnion_finset
          (hIco_disj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
          (fun _ _ ↦ measurableSet_Ico),
        hpart_T, measure_biUnion_finset
          (hpre_disj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
          (fun i _ ↦ hpre_meas i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.volume_Ico, ha_step i, ENNReal.ofReal_mul hN₀.le]
      congr 1
      dsimp only [p]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [hvol_eq, hvol_sum, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hN₀).ne' ENNReal.ofReal_ne_top, one_mul]
  refine ⟨x₀, hx₀_m, hx₀_bd, hx₀_bd_all, ?_⟩
  rw [TauCeti.WassersteinSpace.dist_def, microEmpiricalWasserstein_coe, hmeas_eq,
    TauCeti.wassersteinEDist_comm measurable_edist]
  have hw := (TauCeti.wassersteinEDist_map_le measurable_edist hT'_m.aemeasurable 1).trans hT'_lp
  have htoReal : (TauCeti.wassersteinEDist 1 μ (μ.map T')).toReal ≤ ε / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
  linarith

end PiecewiseEmpiricalApprox

section KineticExistence

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma hasPopulationGrowth_expApprox (hN : HasPopulationGrowth b N) (k : ℕ) :
    let δ : ℝ := ((k : ℝ) + 1)⁻¹
    let N_k : ℝ → ℝ := fun t ↦ N t * Real.exp (δ * t)
    let b_k : ℝ → ℝ → ℝ := fun t _ ↦ b t (N t) + δ
    HasPopulationGrowth b_k N_k ∧ (∀ t ≥ (0 : ℝ), 0 < b_k t (N_k t)) ∧ N_k 0 = N 0 := by
  intro δ N_k b_k
  have hδ : 0 < δ := by positivity
  have hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_k p.1 p.2) (Ici 0 ×ˢ univ) :=
    (hN.continuousOn_rate.comp (continuousOn_fst (s := Ici 0 ×ˢ univ))
      fun q hq ↦ by simpa using hq.1).add continuousOn_const
  have hb_nn : ∀ t ≥ (0 : ℝ), ∀ n ≥ (0 : ℝ), 0 ≤ b_k t n :=
    fun t ht _ _ ↦ add_nonneg (hN.rate_nonneg ht) hδ.le
  have hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt N_k (b_k t (N_k t) * N_k t) (Ici 0) t := by
    intro t ht
    have hdN := hN.hasDerivWithinAt t ht
    have hdE : HasDerivWithinAt (fun u ↦ Real.exp (δ * u)) (Real.exp (δ * t) * δ) (Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul δ |>.exp).hasDerivWithinAt
    refine (hdN.mul hdE).congr_deriv ?_
    dsimp [N_k, b_k]; ring
  exact ⟨(hasPopulationGrowth_iff _ _).2 ⟨by simpa [N_k] using hN.zero_pos, hb_cont, hb_nn, hderiv⟩,
    fun t ht ↦ add_pos_of_nonneg_of_pos (hN.rate_nonneg ht) hδ, by simp [N_k]⟩

private lemma exists_mollified_incoming (hX_meas : Measurable (fun t ↦ X t (N t)))
    {XB T : ℝ} (hXB : 0 ≤ XB) (hT : 0 < T) (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) :
    let X_ext : ℝ → Euc d := fun t ↦ if t ∈ Ico 0 T then X t (N t) else 0
    ∃ X_k : ℕ → ℝ → ℝ → Euc d,
      (∀ k, Continuous (Function.uncurry (X_k k))) ∧
      (∀ k t n, X_k k t n = X_k k t 0) ∧
      (∀ k t n, ‖X_k k t n‖ ≤ XB) ∧
      (∀ᵐ t ∂volume, Tendsto (fun k ↦ X_k k t 0) atTop (𝓝 (X_ext t))) ∧
      Tendsto (fun k ↦ ∫ r in (0 : ℝ)..T, ‖X_k k r 0 - X_ext r‖) atTop (𝓝 0) := by
  intro X_ext
  let β (k : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos k
  let clm : ℝ →L[ℝ] Euc d →L[ℝ] Euc d := ContinuousLinearMap.lsmul ℝ ℝ
  let X_k (k : ℕ) (t _ : ℝ) : Euc d := ((β k).normed volume ⋆[clm, volume] X_ext) t
  have hX_ext_m : Measurable X_ext :=
    Measurable.ite (measurableSet_Ico) hX_meas measurable_const
  have hX_ext_bd (t : ℝ) : ‖X_ext t‖ ≤ XB := by
    dsimp only [X_ext]
    split_ifs with ht
    · exact hX_bd t ht
    · rwa [norm_zero]
  have hX_ext_int : Integrable X_ext volume := by
    have hsupp : IntegrableOn X_ext (Ico 0 T) volume :=
      (integrableOn_const (C := XB) (hs := measure_Ico_lt_top.ne)).mono'
        hX_ext_m.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ico).mono fun t _ ↦ hX_ext_bd t)
    have heq : X_ext = (Ico 0 T).indicator X_ext := by
      ext t; dsimp [X_ext]; split_ifs <;> simp_all
    rwa [heq, integrable_indicator_iff measurableSet_Ico]
  have hcont (k : ℕ) : Continuous (Function.uncurry (X_k k)) :=
    ((β k).hasCompactSupport_normed.continuous_convolution_left clm
      (β k).continuous_normed hX_ext_int.locallyIntegrable).comp continuous_fst
  have hbd (k : ℕ) (t n : ℝ) : ‖X_k k t n‖ ≤ XB :=
    MeasureTheory.norm_convolution_lsmul_le_of_forall_norm_le
      (β k).support_normed_eq.subset (β k).nonneg_normed (β k).integral_normed
      fun p _ ↦ hX_ext_bd p
  have hae : ∀ᵐ t ∂volume, Tendsto (fun k ↦ X_k k t 0) atTop (𝓝 (X_ext t)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos k).le)
      hX_ext_int.locallyIntegrable
  have hlim : Tendsto (fun k ↦ ∫ r in (0 : ℝ)..T, ‖X_k k r 0 - X_ext r‖) atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    have hlim0 : Tendsto (fun k ↦ ∫ r in Ioc (0 : ℝ) T, ‖X_k k r 0 - X_ext r‖ ∂volume)
        atTop (𝓝 (∫ _ in Ioc (0 : ℝ) T, (0 : ℝ) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * XB)
        (fun k ↦ (((hcont k).measurable.comp
          (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).sub
          hX_ext_m).norm.aestronglyMeasurable)
        (integrableOn_const (C := 2 * XB) (μ := volume) (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ ?_) ?_
      · filter_upwards with r
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by nlinarith [hbd k r 0, hX_ext_bd r])
      · refine ae_restrict_of_ae (hae.mono fun r hr ↦ ?_)
        simpa [X_k] using (hr.sub_const (X_ext r)).norm
    simpa using hlim0
  exact ⟨X_k, hcont, fun _ _ _ ↦ rfl, hbd, hae, hlim⟩

private lemma continuous_kineticVelocity_measure (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (μ : W1Euc d) :
    Continuous (kineticVelocity ψ (μ : Measure (Euc d))) :=
  (continuous_kineticVelocity_uncurry hψ hψ_bd (continuous_const (y := μ))).comp
    (Continuous.prodMk_right (0 : ℝ))

private lemma weak_form_limit_of_approx
    (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {Rstar B_b T : ℝ} (hB_b : 0 ≤ B_b) (hT : 0 < T)
    {f₀ : W1Euc d} {f_k : ℕ → ℝ → W1Euc d} {f : ℝ → W1Euc d}
    {b_k : ℕ → ℝ → ℝ → ℝ} {N_k : ℕ → ℝ → ℝ} {X_k : ℕ → ℝ → ℝ → Euc d}
    (hf_k : ∀ k, IsKineticConsensusWeakSolution ψ (b_k k) (N_k k) (X_k k) (f_k k 0) (T + 1)
      (f_k k))
    (hsupp_k : ∀ k, ∀ t ∈ Icc 0 T,
      ((f_k k t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0)
    (hsupp_f : ∀ t ∈ Icc 0 T,
      ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0)
    (hf0_lim : Tendsto (fun k ↦ f_k k 0) atTop (𝓝 f₀))
    (hf_lim : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ f_k k t) atTop (𝓝 (f t)))
    (hb_cont : ∀ k, ContinuousOn (fun t ↦ b_k k t (N_k k t)) (Icc 0 T))
    (hb_bd : ∀ k, ∀ t ∈ Icc 0 T, |b_k k t (N_k k t)| ≤ B_b)
    (hb_lim : ∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ b_k k t (N_k k t)) atTop (𝓝 (b t (N t))))
    (hXk_meas : ∀ k, Measurable (fun t ↦ X_k k t (N_k k t)))
    (hXk_lim : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun k ↦ X_k k t (N_k k t)) atTop (𝓝 (X t (N t))))
    {φ : ℝ × Euc d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Iio T ×ˢ univ) :
    (∫ t in Ioo (0 : ℝ) T,
      ∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f t : Measure (Euc d)) x) -
        b t (N t) * φ (t, x) ∂(f t : Measure (Euc d))) =
      -(∫ t in Ioo (0 : ℝ) T, b t (N t) * φ (t, X t (N t))) -
        ∫ x, φ (0, x) ∂(f₀ : Measure (Euc d)) := by
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hLψ0 : 0 ≤ Lψ := hψ.lipConst_nonneg
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hφ_fd : Continuous (fderiv ℝ φ) := (hφ.of_le (by simp)).continuous_fderiv one_ne_zero
  obtain ⟨Cφ, hCφ⟩ := hφ_fd.bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  obtain ⟨Rφ0, hRφ0⟩ := hφc.isCompact.exists_bound_of_continuousOn
    (continuous_norm.comp continuous_snd).continuousOn
  let Rφ := max Rφ0 0
  have hRφ0_nn : 0 ≤ Rφ := le_max_right _ _
  have hφ_supp_ball {t : ℝ} {x : Euc d} (hx : Rφ < ‖x‖) :
      φ (t, x) = 0 ∧ fderiv ℝ φ (t, x) = 0 := by
    have hnot : (t, x) ∉ tsupport φ := fun hm ↦ by
      have h1 := hRφ0 (t, x) hm
      dsimp only [Function.comp_def] at h1
      rw [Real.norm_of_nonneg (norm_nonneg x)] at h1
      linarith [le_max_left Rφ0 0]
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot⟩
  have hb_T_bd {t : ℝ} (ht : t ∈ Ioo 0 T) : |b t (N t)| ≤ B_b :=
    le_of_tendsto (hb_lim t ht).abs
      (Eventually.of_forall fun k ↦ hb_bd k t (Ioo_subset_Icc_self ht))
  let τ (t : ℝ) : ℝ := min (max t 0) T
  have hτ_mem (t : ℝ) : τ t ∈ Icc 0 T := ⟨le_min (le_max_right t 0) hT.le, min_le_right _ _⟩
  have hτ_id {t : ℝ} (ht : t ∈ Icc 0 T) : τ t = t := by simp [τ, ht.1, ht.2]
  have hτ_cont : Continuous τ := (continuous_id.max continuous_const).min continuous_const
  have hRstar0 : 0 ≤ Rstar := by_contra fun h ↦ by
    have hs := hsupp_f 0 (left_mem_Icc.2 hT.le)
    simp [Metric.closedBall_eq_empty.2 (not_le.1 h)] at hs
  let C_F : ℝ := Cφ * (1 + ψM * (Rstar + Rφ)) + B_b * Mφ
  have hC_F0 : 0 ≤ C_F := by dsimp [C_F]; positivity
  let C_V : ℝ := ψM + Lψ * (Rstar + Rφ)
  have hC_V0 : 0 ≤ C_V := by dsimp [C_V]; positivity
  have hsupp_norm {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
      (hμ : μ (Metric.closedBall 0 Rstar)ᶜ = 0) : ∫ y, ‖y‖ ∂μ ≤ Rstar := by
    calc ∫ y, ‖y‖ ∂μ ≤ ∫ _, Rstar ∂μ :=
          integral_mono_ae ((integrable_const Rstar).mono' continuous_norm.aestronglyMeasurable
            ((ae_iff.2 hμ).mono fun y hy ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hy))
            (integrable_const Rstar) ((ae_iff.2 hμ).mono fun y hy ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      _ = Rstar := by simp
  have hF_bd {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
      (hμ1 : TauCeti.HasFiniteMoment 1 μ) (hμ : μ (Metric.closedBall 0 Rstar)ᶜ = 0)
      {bb : ℝ} (hbb : |bb| ≤ B_b) (t : ℝ) (x : Euc d) :
      ‖fderiv ℝ φ (t, x) (1, kineticVelocity ψ μ x) - bb * φ (t, x)‖ ≤ C_F := by
    by_cases hx : ‖x‖ ≤ Rφ
    · have hv : ‖kineticVelocity ψ μ x‖ ≤ ψM * (Rstar + Rφ) :=
        (norm_kineticVelocity_le hψ.nonneg hψ_bd hμ1 x).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hsupp_norm hμ) hx) hψM0)
      have hfd : ‖fderiv ℝ φ (t, x) (1, kineticVelocity ψ μ x)‖ ≤
          Cφ * (1 + ψM * (Rstar + Rφ)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul (hCφ _) (by
          rw [Prod.norm_mk, norm_one]
          exact max_le (le_add_of_nonneg_right (mul_nonneg hψM0 (add_nonneg hRstar0 hRφ0_nn)))
            (le_add_of_nonneg_of_le zero_le_one hv))
          (norm_nonneg _) hCφ0
      have h2 : ‖bb * φ (t, x)‖ ≤ B_b * Mφ := by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hbb (by simpa [Real.norm_eq_abs] using hMφ (t, x)) (abs_nonneg _) hB_b
      exact (norm_sub_le _ _).trans (add_le_add hfd h2)
    · have hz := hφ_supp_ball (t := t) (not_le.1 hx)
      rw [hz.1, hz.2, zero_apply, mul_zero, sub_zero, norm_zero]
      exact hC_F0
  have hweak_k (k : ℕ) :
      (∫ t in Ioo (0 : ℝ) T,
        ∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
          b_k k t (N_k k t) * φ (t, x) ∂(f_k k t : Measure (Euc d))) =
        -(∫ t in Ioo (0 : ℝ) T, b_k k t (N_k k t) * φ (t, X_k k t (N_k k t))) -
          ∫ x, φ (0, x) ∂(f_k k 0 : Measure (Euc d)) := by
    have hw := ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 (hf_k k)).2.2.2 hφ hφc
      (hφs.trans (prod_mono (Iio_subset_Iio (by linarith)) subset_rfl))
    have hsub : Ioo (0 : ℝ) T ⊆ Ioo 0 (T + 1) := Ioo_subset_Ioo le_rfl (by linarith)
    have hzero {t : ℝ} (ht : t ∈ Ioo 0 (T + 1) \ Ioo 0 T) (x : Euc d) :
        φ (t, x) = 0 ∧ fderiv ℝ φ (t, x) = 0 := by
      have hn : (t, x) ∉ tsupport φ := fun hm ↦ ht.2 ⟨ht.1.1, (hφs hm).1⟩
      exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub (fun t ht ↦ by
        simp [fun x ↦ (hzero ht x).1, fun x ↦ (hzero ht x).2]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub (fun t ht ↦ by
        simp [(hzero ht (X_k k t (N_k k t))).1])] at hw
    exact hw
  let L_k (k : ℕ) : ℝ := ∫ t in Ioo (0 : ℝ) T,
    ∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
      b_k k t (N_k k t) * φ (t, x) ∂(f_k k t : Measure (Euc d))
  let L_lim : ℝ := ∫ t in Ioo (0 : ℝ) T,
    ∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f t : Measure (Euc d)) x) -
      b t (N t) * φ (t, x) ∂(f t : Measure (Euc d))
  let R_k (k : ℕ) : ℝ := -(∫ t in Ioo (0 : ℝ) T, b_k k t (N_k k t) * φ (t, X_k k t (N_k k t))) -
    ∫ x, φ (0, x) ∂(f_k k 0 : Measure (Euc d))
  let R_lim : ℝ := -(∫ t in Ioo (0 : ℝ) T, b t (N t) * φ (t, X t (N t))) -
    ∫ x, φ (0, x) ∂(f₀ : Measure (Euc d))
  have hL_tend : Tendsto L_k atTop (𝓝 L_lim) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_F) (fun k ↦ ?_)
      (integrableOn_const (C := C_F) (μ := volume) (hs := measure_Ioo_lt_top.ne))
      (fun k ↦ ?_) ?_
    · have hfk_τ : Continuous fun t ↦ f_k k (τ t) :=
        (((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 (hf_k k)).2.1.mono
          (Icc_subset_Ico_right (by linarith))).comp_continuous hτ_cont hτ_mem
      have hbk_τ : Continuous fun t ↦ b_k k (τ t) (N_k k (τ t)) :=
        (hb_cont k).comp_continuous hτ_cont hτ_mem
      have hF_cont : Continuous fun p : ℝ × Euc d ↦
          fderiv ℝ φ (p.1, p.2) (1, kineticVelocity ψ (f_k k (τ p.1) : Measure (Euc d)) p.2) -
            b_k k (τ p.1) (N_k k (τ p.1)) * φ (p.1, p.2) :=
        ((hφ_fd.clm_apply (continuous_const.prodMk
          (continuous_kineticVelocity_uncurry hψ hψ_bd hfk_τ))).sub
          ((hbk_τ.comp continuous_fst).mul hφ.continuous))
      have hmeas : Measurable fun t ↦ (f_k k (τ t) : Measure (Euc d)) :=
        measurable_subtype_coe.comp (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp
          hfk_τ).measurable_probabilityMeasure
      have haesm : AEStronglyMeasurable (fun t ↦ ∫ x,
          fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f_k k (τ t) : Measure (Euc d)) x) -
            b_k k (τ t) (N_k k (τ t)) * φ (t, x) ∂(f_k k (τ t) : Measure (Euc d)))
          (volume.restrict (Ioo 0 T)) :=
        hF_cont.stronglyMeasurable.aestronglyMeasurable_integral_measure hmeas
          (ae_of_all _ fun _ ↦ measure_ne_top _ _)
      refine haesm.congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      dsimp only
      rw [hτ_id (Ioo_subset_Icc_self ht)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' := Ioo_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦
        hF_bd (f_k k t).hasFiniteMoment (hsupp_k k t ht') (hb_bd k t ht') t x)).trans_eq
        (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' := Ioo_subset_Icc_self ht
      let Ft (x : Euc d) : ℝ :=
        fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f t : Measure (Euc d)) x) -
          b t (N t) * φ (t, x)
      have hFt_cont : Continuous Ft := ((hφ_fd.comp (Continuous.prodMk_right t)).clm_apply
        (continuous_const.prodMk (continuous_kineticVelocity_measure hψ hψ_bd (f t)))).sub
        (continuous_const.mul (hφ.continuous.comp (Continuous.prodMk_right t)))
      have hFt_bd (x : Euc d) : ‖Ft x‖ ≤ C_F :=
        hF_bd (f t).hasFiniteMoment (hsupp_f t ht') (hb_T_bd ht) t x
      let Ft_bcf : Euc d →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup Ft hFt_cont C_F hFt_bd
      have hlim_prob : Tendsto (fun k ↦ ∫ x, Ft x ∂(f_k k t : Measure (Euc d))) atTop
          (𝓝 (∫ x, Ft x ∂(f t : Measure (Euc d)))) :=
        MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
          ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto _).comp
            (hf_lim t ht')) Ft_bcf
      let err (k : ℕ) : ℝ := Cφ * C_V * dist (f_k k t) (f t) +
        |b_k k t (N_k k t) - b t (N t)| * Mφ
      have herr_lim : Tendsto err atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ Cφ * C_V * dist (f_k k t) (f t)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := Cφ * C_V)).mul
            (tendsto_iff_dist_tendsto_zero.1 (hf_lim t ht'))
        have h2 : Tendsto (fun k ↦ |b_k k t (N_k k t) - b t (N t)| * Mφ) atTop (𝓝 0) := by
          simpa using (((hb_lim t ht).sub (tendsto_const_nhds (x := b t (N t)))).abs).mul
            (tendsto_const_nhds (x := Mφ))
        simpa [err] using h1.add h2
      have hdiff_lim : Tendsto (fun k ↦ ∫ x, (fderiv ℝ φ (t, x)
          (1, kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
            b_k k t (N_k k t) * φ (t, x)) ∂(f_k k t : Measure (Euc d)) -
          ∫ x, Ft x ∂(f_k k t : Measure (Euc d))) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (g := err)
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr_lim
        have hi1 : Integrable (fun x ↦ fderiv ℝ φ (t, x)
            (1, kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
              b_k k t (N_k k t) * φ (t, x)) (f_k k t : Measure (Euc d)) :=
          (integrable_const C_F).mono'
            ((((hφ_fd.comp (Continuous.prodMk_right t)).clm_apply (continuous_const.prodMk
              (continuous_kineticVelocity_measure hψ hψ_bd (f_k k t)))).sub
              (continuous_const.mul (hφ.continuous.comp
                (Continuous.prodMk_right t)))).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ hF_bd (f_k k t).hasFiniteMoment (hsupp_k k t ht')
              (hb_bd k t ht') t x)
        have hi2 : Integrable Ft (f_k k t : Measure (Euc d)) :=
          (integrable_const C_F).mono' hFt_cont.aestronglyMeasurable (ae_of_all _ hFt_bd)
        rw [← integral_sub hi1 hi2]
        refine (norm_integral_le_of_norm_le_const (C := err k) (ae_of_all _ fun x ↦ ?_)).trans_eq
          (by simp)
        by_cases hx : ‖x‖ ≤ Rφ
        · have hv := norm_kineticVelocity_sub_measure_le hψ hψ_bd (hsupp_k k t ht') (hsupp_f t ht')
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hx :
              x ∈ Metric.closedBall 0 Rφ)
          have hfd : ‖fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
              fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f t : Measure (Euc d)) x)‖ ≤
              Cφ * C_V * dist (f_k k t) (f t) := by
            rw [← map_sub, show ((1 : ℝ), kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
                ((1 : ℝ), kineticVelocity ψ (f t : Measure (Euc d)) x) =
              ((0 : ℝ), kineticVelocity ψ (f_k k t : Measure (Euc d)) x -
                kineticVelocity ψ (f t : Measure (Euc d)) x) by ext <;> simp]
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), mul_assoc]
            exact mul_le_mul (hCφ _) hv (norm_nonneg _) hCφ0
          have hbdiff : ‖b_k k t (N_k k t) * φ (t, x) - b t (N t) * φ (t, x)‖ ≤
              |b_k k t (N_k k t) - b t (N t)| * Mφ := by
            rw [← sub_mul, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMφ (t, x))
              (abs_nonneg _)
          have hsub_eq : (fderiv ℝ φ (t, x)
                (1, kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
                  b_k k t (N_k k t) * φ (t, x)) - Ft x =
              (fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f_k k t : Measure (Euc d)) x) -
                fderiv ℝ φ (t, x) (1, kineticVelocity ψ (f t : Measure (Euc d)) x)) -
              (b_k k t (N_k k t) * φ (t, x) - b t (N t) * φ (t, x)) := by
            dsimp [Ft]; ring
          rw [hsub_eq]
          exact (norm_sub_le _ _).trans (add_le_add hfd hbdiff)
        · have hz := hφ_supp_ball (t := t) (not_le.1 hx)
          simp only [Ft, hz.1, hz.2, zero_apply, mul_zero, sub_zero, norm_zero]
          dsimp [err]; positivity
      simpa using hdiff_lim.add hlim_prob
  have hR_tend : Tendsto R_k atTop (𝓝 R_lim) := by
    have hbdry :
        Tendsto (fun k ↦ ∫ t in Ioo (0 : ℝ) T, b_k k t (N_k k t) * φ (t, X_k k t (N_k k t)))
          atTop (𝓝 (∫ t in Ioo (0 : ℝ) T, b t (N t) * φ (t, X t (N t)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B_b * Mφ) (fun k ↦ ?_)
        (integrableOn_const (C := B_b * Mφ) (μ := volume) (hs := measure_Ioo_lt_top.ne))
        (fun k ↦ ?_) ?_
      · exact (((hb_cont k).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
          (hφ.continuous.measurable.comp (measurable_id.prodMk (hXk_meas k))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb_bd k t (Ioo_subset_Icc_self ht))
          (by simpa [Real.norm_eq_abs] using hMφ _) (abs_nonneg _) hB_b
      · filter_upwards [ae_restrict_mem measurableSet_Ioo, hXk_lim] with t ht hXt
        have hpt : Tendsto (fun k ↦ (t, X_k k t (N_k k t))) atTop (𝓝 (t, X t (N t))) := by
          rw [nhds_prod_eq]
          exact (tendsto_const_nhds (x := t)).prodMk hXt
        exact (hb_lim t ht).mul ((hφ.continuous.tendsto _).comp hpt)
    let φ₀_fun (x : Euc d) : ℝ := φ (0, x)
    have hφ₀_cont : Continuous φ₀_fun := hφ.continuous.comp (Continuous.prodMk_right 0)
    have hφ₀_bd (x : Euc d) : ‖φ₀_fun x‖ ≤ Mφ := hMφ (0, x)
    let φ₀ : Euc d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ₀_fun hφ₀_cont Mφ hφ₀_bd
    have hinit : Tendsto (fun k ↦ ∫ x, φ (0, x) ∂(f_k k 0 : Measure (Euc d))) atTop
        (𝓝 (∫ x, φ (0, x) ∂(f₀ : Measure (Euc d)))) :=
      MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
        ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto _).comp hf0_lim) φ₀
    exact hbdry.neg.sub hinit
  exact tendsto_nhds_unique (hL_tend.congr fun k ↦ hweak_k k) hR_tend

private lemma kineticApproxSeq
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB T : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB) (hT : 0 < T)
    {f₀ : W1Euc d}
    (hf₀ : ((f₀ : ProbEuc d) : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) :
    let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let X_ext : ℝ → Euc d := fun t ↦ if t ∈ Ico 0 T then X t (N t) else 0
    ∃ (f_k : ℕ → ℝ → W1Euc d) (b_k : ℕ → ℝ → ℝ → ℝ) (N_k : ℕ → ℝ → ℝ)
      (X_k : ℕ → ℝ → ℝ → Euc d),
      (∀ k, IsKineticConsensusWeakSolution ψ (b_k k) (N_k k) (X_k k) (f_k k 0) (T + 1)
        (f_k k)) ∧
      (∀ k, HasPopulationGrowth (b_k k) (N_k k)) ∧
      (∀ k, N_k k 0 = N 0) ∧
      (∀ k t, b_k k t (N_k k t) = b t (N t) + δ k) ∧
      (∀ k t, N_k k t = N t * Real.exp (δ k * t)) ∧
      (∀ k, dist (f_k k 0) f₀ ≤ δ k) ∧
      (∀ k, ∀ t ∈ Icc 0 T, ((f_k k t : ProbEuc d) : Measure (Euc d))
        (Metric.closedBall 0 (max Rin XB))ᶜ = 0) ∧
      (∀ k, Continuous (Function.uncurry (X_k k))) ∧
      (∀ k t n, X_k k t n = X_k k t 0) ∧
      (∀ k t n, ‖X_k k t n‖ ≤ XB) ∧
      (∀ᵐ t ∂volume, Tendsto (fun k ↦ X_k k t 0) atTop (𝓝 (X_ext t))) ∧
      Tendsto (fun k ↦ ∫ r in (0 : ℝ)..T, ‖X_k k r 0 - X_ext r‖) atTop (𝓝 0) := by
  intro δ X_ext
  obtain ⟨X_k, hXk_cont, hXk_const, hXk_bd, hXk_ae, hXk_lim⟩ :=
    exists_mollified_incoming hX_meas hXB hT hX_bd
  let x₀_data (k : ℕ) :=
    exists_piecewise_empirical_approx hRin hN.zero_pos (by positivity : 0 < δ k) f₀ hf₀
  let x₀_raw (k : ℕ) := (x₀_data k).choose
  have hx₀_raw_m (k : ℕ) : Measurable (x₀_raw k) := (x₀_data k).choose_spec.choose
  have hx₀_raw_bd_N0 (k : ℕ) := (x₀_data k).choose_spec.choose_spec.choose
  have hx₀_raw_bd_all (k : ℕ) : ∀ s, ‖x₀_raw k s‖ ≤ Rin :=
    (x₀_data k).choose_spec.choose_spec.choose_spec.1
  have hx₀_raw_dist (k : ℕ) : dist (microEmpiricalWasserstein (fun _ ↦ N 0) (fun _ ↦ x₀_raw k) 0
      hN.zero_pos (hx₀_raw_m k) (hx₀_raw_bd_N0 k)) f₀ < δ k :=
    (x₀_data k).choose_spec.choose_spec.choose_spec.2
  let N_k (k : ℕ) (t : ℝ) : ℝ := N t * Real.exp (δ k * t)
  let b_k (k : ℕ) (t _ : ℝ) : ℝ := b t (N t) + δ k
  have hNk (k : ℕ) : HasPopulationGrowth (b_k k) (N_k k) :=
    (hasPopulationGrowth_expApprox hN k).1
  have hbk_pos (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 < b_k k t (N_k k t) :=
    (hasPopulationGrowth_expApprox hN k).2.1 t ht
  have hNk0 (k : ℕ) : N_k k 0 = N 0 := (hasPopulationGrowth_expApprox hN k).2.2
  let x₀ (k : ℕ) (s : ℝ) : Euc d := if s = N 0 then X_k k 0 (N_k k 0) else x₀_raw k s
  have hx₀_m (k : ℕ) : Measurable (x₀ k) :=
    Measurable.ite (measurableSet_singleton (N 0)) measurable_const (hx₀_raw_m k)
  have hx₀_bd_N0 (k : ℕ) : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ k s‖ ≤ max Rin XB := fun s _ ↦ by
    dsimp only [x₀]
    split_ifs
    · exact (hXk_bd k 0 _).trans (le_max_right Rin XB)
    · exact (hx₀_raw_bd_all k s).trans (le_max_left Rin XB)
  have hx_sol_data (k : ℕ) := existsUnique_isClassicalConsensusSolution_of_pos (hNk k)
    (hbk_pos k) hψ (hx₀_m k) (R₀ := max Rin XB) (fun s hs ↦ hx₀_bd_N0 k s (hNk0 k ▸ hs))
    (hXk_cont k).measurable (XB := XB) (T := T + 1) (fun t _ ↦ hXk_bd k t _) (by linarith)
    (by simp [x₀, hNk0 k])
  let x_k (k : ℕ) := (hx_sol_data k).choose
  have hx_k (k : ℕ) : IsClassicalConsensusSolution ψ (N_k k) (x₀ k) (X_k k) (T + 1) (x_k k) :=
    (hx_sol_data k).choose_spec.1
  let f_k (k : ℕ) := microEmpiricalCurve (hNk k) (by linarith : 0 ≤ T + 1) (hx_k k)
  have hf_k (k : ℕ) : IsKineticConsensusWeakSolution ψ (b_k k) (N_k k) (X_k k) (f_k k 0)
      (T + 1) (f_k k) :=
    isKineticConsensusWeakSolution_microEmpiricalMeasure (hNk k) hψ (by linarith) (hx_k k)
  have hXk_meas (k : ℕ) : Measurable (fun t ↦ X_k k t (N_k k t)) := by
    rw [show (fun t ↦ X_k k t (N_k k t)) = fun t ↦ X_k k t 0 from
      funext fun t ↦ hXk_const k t (N_k k t)]
    exact (hXk_cont k).measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  have hf_k0_eq (k : ℕ) : f_k k 0 =
      microEmpiricalWasserstein (fun _ ↦ N 0) (fun _ ↦ x₀_raw k) 0 hN.zero_pos (hx₀_raw_m k)
        (hx₀_raw_bd_N0 k) := by
    refine TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective ?_
    rw [microEmpiricalCurve_coe_of_mem _ _ _ (left_mem_Icc.2 (by linarith)),
      microEmpiricalWasserstein_coe, microEmpiricalMeasure_def, microEmpiricalMeasure_def, hNk0 k]
    have hcongr : (volume.restrict (Ioo (0 : ℝ) (N 0))).map (x_k k 0) =
        (volume.restrict (Ioo (0 : ℝ) (N 0))).map (x₀_raw k) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs' : s ∈ Icc (0 : ℝ) (N_k k 0) := by rw [hNk0 k]; exact Ioo_subset_Icc_self hs
      rw [((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 (hx_k k)).2.2.1 s hs']
      simp [x₀, hs.2.ne]
    rw [hcongr]
  have hf_k0_supp (k : ℕ) : ((f_k k 0 : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall 0 Rin)ᶜ = 0 := by
    rw [hf_k0_eq k, microEmpiricalWasserstein_coe]
    exact microEmpiricalMeasure_compl_closedBall_eq_zero (hx₀_raw_m k)
      fun s _ ↦ hx₀_raw_bd_all k s
  have hsupp_k (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ((f_k k t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 (max Rin XB))ᶜ = 0 :=
    measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution (hf_k k) (hNk k) hψ hψ_bd
      (hXk_meas k) hRin (hf_k0_supp k) (fun _ _ ↦ hXk_bd k _ _) ⟨ht.1, ht.2.trans_lt (by linarith)⟩
  exact ⟨f_k, b_k, N_k, X_k, hf_k, hNk, hNk0, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun k ↦ by simpa [hf_k0_eq k] using (hx₀_raw_dist k).le, hsupp_k, hXk_cont, hXk_const,
    hXk_bd, hXk_ae, hXk_lim⟩

/-- **Proposition 7 (`\label{proposition: Kinet_Well-posedness}`, existence on `[0, T)` for
bounded Lipschitz weights):** existence of a `W₁`-continuous weak solution supported in
`closedBall 0 (max Rin XB)` on `[0, T)`. -/
theorem exists_isKineticConsensusWeakSolution_of_bddWeight
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB T : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB) (hT : 0 < T)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) :
    ∃ f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)),
      IsKineticConsensusWeakSolution ψ b N X f₀ T f ∧
      ∀ t ∈ Ico 0 T, ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0 := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  let δ (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let X_ext : ℝ → Euc d := fun t ↦ if t ∈ Ico 0 T then X t (N t) else 0
  obtain ⟨f_k, b_k, N_k, X_k, hf_k, hNk, hNk0, hbk_eq, hNk_eq, hf0_dist, hsupp_k,
      hXk_cont, hXk_const, hXk_bd, hXk_ae, hXk_lim⟩ :=
    kineticApproxSeq hN hψ hψ_bd hX_meas hRin hXB hT hf₀ hX_bd
  have hδ_pos (k : ℕ) : 0 < δ k := by positivity
  have hδ_le1 (k : ℕ) : δ k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hXk_meas (k : ℕ) : Measurable (fun t ↦ X_k k t (N_k k t)) := by
    rw [show (fun t ↦ X_k k t (N_k k t)) = fun t ↦ X_k k t 0 from
      funext fun t ↦ hXk_const k t (N_k k t)]
    exact (hXk_cont k).measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  have hf_k0_lim : Tendsto (fun k ↦ f_k k 0) atTop (𝓝 f₀) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) hf0_dist hδ_lim
  have hb_cont_orig : ContinuousOn (fun t ↦ b t (N t)) (Icc 0 T) :=
    hN.continuousOn_rate.mono Icc_subset_Ici_self
  obtain ⟨B_b0, hB_b0⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont_orig
  let B_b := max B_b0 0 + 1
  have hB_b0_le : ∀ t ∈ Icc 0 T, b t (N t) ≤ max B_b0 0 := fun t ht ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB_b0 t ht)).trans (le_max_left _ _)
  have hb_cont_k (k : ℕ) : ContinuousOn (fun t ↦ b_k k t (N_k k t)) (Icc 0 T) :=
    (hb_cont_orig.add (continuousOn_const (c := δ k))).congr fun t _ ↦ by
      dsimp only [Pi.add_apply]; rw [hbk_eq k t]
  have hb_bd_k (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : |b_k k t (N_k k t)| ≤ B_b := by
    have hnn : 0 ≤ b_k k t (N_k k t) := by
      rw [hbk_eq k t]
      exact add_nonneg (hN.rate_nonneg ht.1) (hδ_pos k).le
    rw [abs_of_nonneg hnn, hbk_eq k t]
    exact add_le_add (hB_b0_le t ht) (hδ_le1 k)
  let N_max := N T * Real.exp T
  have hN_min_le : N 0 ≤ N_max := by
    calc N 0 ≤ N T := hN.monotoneOn le_rfl hT.le hT.le
      _ ≤ N T * Real.exp T := le_mul_of_one_le_right (hN.zero_pos.le.trans
          (hN.monotoneOn le_rfl hT.le hT.le)) (Real.one_le_exp hT.le)
  have hNk_le (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : N_k k t ≤ N_max := by
    rw [hNk_eq k t]
    refine mul_le_mul (hN.monotoneOn ht.1 hT.le ht.2) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hN.zero_pos.le.trans (hN.monotoneOn le_rfl hT.le hT.le))
    exact (mul_le_mul (hδ_le1 k) ht.2 ht.1 zero_le_one).trans_eq (one_mul T)
  obtain ⟨K_init, K_src, K_X, _, hK_src0, hK_X0, hcmp⟩ :=
    wasserstein_dist_le_of_two_weak_solutions d ψ hψ hψ_bd hT.le hRstar hN.zero_pos
      hN_min_le (by positivity : 0 ≤ B_b)
  let C_bN : ℝ := max B_b0 0 * N T * Real.exp T * T + N T * Real.exp T
  have hC_bN0 : 0 ≤ C_bN := by
    have hNT0 : 0 ≤ N T := (hN.pos hT.le).le
    dsimp [C_bN]
    positivity
  have hbN_diff (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      |b_k k t (N_k k t) * N_k k t - b t (N t) * N t| ≤ C_bN * δ k := by
    have hexp_sub : |Real.exp (δ k * t) - 1| ≤ Real.exp T * (δ k * T) := by
      have hdt_le : δ k * t ≤ T :=
        (mul_le_mul (hδ_le1 k) ht.2 ht.1 zero_le_one).trans_eq (one_mul T)
      have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp)
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos u).le]
          exact Real.exp_le_exp.2 (hu.2.trans hdt_le))
        (convex_Icc 0 (δ k * t)) (left_mem_Icc.2 (mul_nonneg (hδ_pos k).le ht.1))
        (right_mem_Icc.2 (mul_nonneg (hδ_pos k).le ht.1))
      rw [Real.exp_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
        abs_of_nonneg (mul_nonneg (hδ_pos k).le ht.1)] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 (hδ_pos k).le)
        (Real.exp_pos _).le)
    have hrew : b_k k t (N_k k t) * N_k k t - b t (N t) * N t =
        b t (N t) * N t * (Real.exp (δ k * t) - 1) + δ k * N_k k t := by
      rw [hbk_eq k t, hNk_eq k t]; ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    have h1 : |b t (N t) * N t * (Real.exp (δ k * t) - 1)| ≤
        max B_b0 0 * N T * Real.exp T * T * δ k := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hN.rate_nonneg ht.1) (hN.pos ht.1).le)]
      calc b t (N t) * N t * |Real.exp (δ k * t) - 1|
          ≤ (max B_b0 0 * N T) * (Real.exp T * (δ k * T)) :=
            mul_le_mul (mul_le_mul (hB_b0_le t ht) (hN.monotoneOn ht.1 hT.le ht.2)
              (hN.pos ht.1).le (le_max_right _ _)) hexp_sub (abs_nonneg _)
              (mul_nonneg (le_max_right B_b0 0) (hN.pos hT.le).le)
        _ = max B_b0 0 * N T * Real.exp T * T * δ k := by ring
    have h2 : |δ k * N_k k t| ≤ N T * Real.exp T * δ k := by
      have hNk0_nn : 0 ≤ N_k k t := by
        rw [hNk_eq k t]
        exact mul_nonneg (hN.pos ht.1).le (Real.exp_pos _).le
      rw [abs_of_nonneg (mul_nonneg (hδ_pos k).le hNk0_nn), mul_comm]
      exact mul_le_mul_of_nonneg_right (hNk_le k t ht) (hδ_pos k).le
    exact (add_le_add h1 h2).trans_eq (by dsimp [C_bN]; ring)
  let E (k : ℕ) : ℝ := ∫ r in (0 : ℝ)..T, ‖X_k k r 0 - X_ext r‖
  have hX_diff_cont (k m : ℕ) :
      Continuous (fun r ↦ ‖X_k k r (N_k k r) - X_k m r (N_k m r)‖) :=
    (((hXk_cont k).comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).sub
      ((hXk_cont m).comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))).norm.congr
      fun r ↦ by
        dsimp only [Function.comp_def, Pi.sub_apply, Function.uncurry_apply_pair, id_eq]
        simp only [hXk_const]
  have h_uc : UniformCauchySeqOn f_k atTop (Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let err (k : ℕ) : ℝ := (K_init + K_src * C_bN) * δ k + K_X * E k
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have hE_lim : Tendsto E atTop (𝓝 0) := by
        simpa [E, X_ext] using hXk_lim
      simpa [err] using ((tendsto_const_nhds (x := K_init + K_src * C_bN)).mul hδ_lim).add
        ((tendsto_const_nhds (x := K_X)).mul hE_lim)
    obtain ⟨N_idx, hN_idx⟩ :=
      (herr_lim.eventually (Iio_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N_idx, fun k hk m hm t ht ↦ ?_⟩
    have hpair := hcmp (hf_k k) (hf_k m) (hNk k) (hNk m) (hXk_meas k) (hXk_meas m)
      hT (lt_add_one T) le_rfl (hsupp_k k) (hsupp_k m)
      (fun r _ ↦ (hXk_bd k r _).trans (le_max_right Rin XB))
      (fun r _ ↦ (hXk_bd m r _).trans (le_max_right Rin XB))
      (by rw [hNk0 k, hNk0 m]) (by rw [hNk0 k])
      (fun r hr ↦ ⟨hNk_le k r hr, hNk_le m r hr⟩)
      (fun r hr ↦ ⟨(le_abs_self _).trans (hb_bd_k k r hr),
        (le_abs_self _).trans (hb_bd_k m r hr)⟩)
      (mul_nonneg hC_bN0 (add_nonneg (hδ_pos k).le (hδ_pos m).le))
      (fun r hr ↦ by
        rw [show b_k k r (N_k k r) * N_k k r - b_k m r (N_k m r) * N_k m r =
          (b_k k r (N_k k r) * N_k k r - b r (N r) * N r) -
            (b_k m r (N_k m r) * N_k m r - b r (N r) * N r) by ring]
        exact (abs_sub _ _).trans ((add_le_add (hbN_diff k r hr) (hbN_diff m r hr)).trans_eq
          (by ring)))
      (hX_diff_cont k m) (fun _ _ ↦ le_rfl) t ht
    have hinit : dist (f_k k 0) (f_k m 0) ≤ δ k + δ m :=
      (dist_triangle _ f₀ _).trans (add_le_add (hf0_dist k) (by rw [dist_comm]; exact hf0_dist m))
    have hX_int : ∫ r in (0 : ℝ)..T, ‖X_k k r (N_k k r) - X_k m r (N_k m r)‖ ≤ E k + E m := by
      have hi1 : IntervalIntegrable (fun r ↦ ‖X_k k r 0 - X_ext r‖) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        exact (integrableOn_const (C := 2 * XB) (hs := measure_Ioc_lt_top.ne)).mono'
          ((((hXk_cont k).measurable.comp
              (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).sub
            (Measurable.ite measurableSet_Ico hX_meas measurable_const)).norm.aestronglyMeasurable)
          (ae_of_all _ fun r ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            refine (norm_sub_le _ _).trans ?_
            have hXb : ‖X_ext r‖ ≤ XB := by
              dsimp [X_ext]; split_ifs with hr <;> [exact hX_bd r hr; simpa]
            nlinarith [hXk_bd k r 0])
      have hi2 : IntervalIntegrable (fun r ↦ ‖X_k m r 0 - X_ext r‖) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        exact (integrableOn_const (C := 2 * XB) (hs := measure_Ioc_lt_top.ne)).mono'
          ((((hXk_cont m).measurable.comp
              (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).sub
            (Measurable.ite measurableSet_Ico hX_meas measurable_const)).norm.aestronglyMeasurable)
          (ae_of_all _ fun r ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            refine (norm_sub_le _ _).trans ?_
            have hXb : ‖X_ext r‖ ≤ XB := by
              dsimp [X_ext]; split_ifs with hr <;> [exact hX_bd r hr; simpa]
            nlinarith [hXk_bd m r 0])
      have hi_lhs : IntervalIntegrable (fun r ↦ ‖X_k k r (N_k k r) - X_k m r (N_k m r)‖)
          volume 0 T := (hX_diff_cont k m).intervalIntegrable 0 T
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_mono_on hT.le hi_lhs (hi1.add hi2) fun r _ ↦ ?_
      rw [hXk_const k r _, hXk_const m r _, norm_sub_rev (X_k m r 0) (X_ext r)]
      exact norm_sub_le_norm_sub_add_norm_sub (X_k k r 0) (X_ext r) (X_k m r 0)
    have hle : dist (f_k k t) (f_k m t) ≤ err k + err m := by
      refine hpair.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hinit (by positivity : 0 ≤ K_init)
      have h2 := mul_le_mul_of_nonneg_left hX_int hK_X0
      dsimp only [err]
      linarith
    have hk_lt : err k < ε / 2 := hN_idx k hk
    have hm_lt : err m < ε / 2 := hN_idx m hm
    linarith
  have : Nonempty (W1Euc d) := ⟨f₀⟩
  let f (t : ℝ) : W1Euc d := limUnder atTop (fun k ↦ f_k k t)
  have hf_lim (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun k ↦ f_k k t) atTop (𝓝 (f t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h_uc.cauchySeq ht))
  have hf_unif : TendstoUniformlyOn f_k f atTop (Icc 0 T) :=
    h_uc.tendstoUniformlyOn_of_tendsto hf_lim
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    hf_unif.continuousOn (Frequently.of_forall fun k ↦
      ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 (hf_k k)).2.1.mono
        (Icc_subset_Ico_right (by linarith)))
  have hf_zero : f 0 = f₀ :=
    tendsto_nhds_unique (hf_lim 0 (left_mem_Icc.2 hT.le)) hf_k0_lim
  have hsupp_f (t : ℝ) (ht : t ∈ Icc 0 T) :
      ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0 := by
    have hprob := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto (f t)).comp
      (hf_lim t ht)
    have hle := MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto hprob
      (G := (Metric.closedBall (0 : Euc d) Rstar)ᶜ) Metric.isClosed_closedBall.isOpen_compl
    have hzero : liminf (fun i ↦
        (((TauCeti.WassersteinSpace.toProbabilityMeasure ∘ fun k ↦ f_k k t) i : ProbEuc d) :
          Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rstar)ᶜ) atTop = 0 := by
      have hseq : (fun i ↦
          (((TauCeti.WassersteinSpace.toProbabilityMeasure ∘ fun k ↦ f_k k t) i : ProbEuc d) :
            Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rstar)ᶜ) = fun _ ↦ 0 :=
        funext fun k ↦ hsupp_k k t ht
      rw [hseq]
      exact liminf_const 0
    rw [hzero] at hle
    exact le_bot_iff.1 hle
  have hXk_lim_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun k ↦ X_k k t (N_k k t)) atTop (𝓝 (X t (N t))) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hXk_ae] with t ht ht_mem
    have heq : (if t ∈ Ico 0 T then X t (N t) else 0) = X t (N t) := by
      simp only [Ioo_subset_Ico_self ht_mem, ↓reduceIte]
    rw [heq] at ht
    simpa only [hXk_const _ t _] using ht
  exact ⟨f, (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).2
    ⟨hT, hf_cont.mono Ico_subset_Icc_self, hf_zero, fun φ hφ hφc hφs ↦
      weak_form_limit_of_approx hψ hψ_bd (by positivity : 0 ≤ B_b) hT hf_k hsupp_k hsupp_f
        hf_k0_lim hf_lim hb_cont_k hb_bd_k (fun t _ ↦ by
          simpa [hbk_eq _ t] using tendsto_const_nhds.add hδ_lim)
        hXk_meas hXk_lim_Ioo hφ hφc hφs⟩,
    fun t ht ↦ hsupp_f t (Ico_subset_Icc_self ht)⟩

/-- **Proposition 7 (`\label{proposition: Kinet_Well-posedness}`, local existence for general
Lipschitz weights):** existence of a `W₁`-continuous weak solution on `[0, T)` supported in
`closedBall 0 (max Rin XB)` for any `IsLipschitzCommWeight ψ Lψ`. -/
theorem exists_isKineticConsensusWeakSolution
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB T : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB) (hT : 0 < T)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) :
    ∃ f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)),
      IsKineticConsensusWeakSolution ψ b N X f₀ T f ∧
      ∀ t ∈ Ico 0 T, ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0 := by
  let Rstar := max Rin XB
  let B := 2 * Rstar + 1
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := by positivity
  have hψ_tr := isLipschitzCommWeight_truncatedWeight hψ hB0
  have hbd : ∀ r ≥ (0 : ℝ), ψ (min r B) ≤ ψ 0 + Lψ * B := fun r hr ↦ by
    have h1 := (le_abs_self _).trans (hψ.lip (min r B) (le_min hr hB0) 0 le_rfl)
    rw [sub_zero, abs_of_nonneg (le_min hr hB0)] at h1
    nlinarith [min_le_right r B, hψ.lipConst_nonneg]
  obtain ⟨f, hf_tr, hsupp⟩ := exists_isKineticConsensusWeakSolution_of_bddWeight hN hψ_tr hbd
    hX_meas hRin hXB hT hf₀ hX_bd
  exact ⟨f, isKineticConsensusWeakSolution_of_truncatedWeight hf_tr hsupp
    (by dsimp [B, Rstar]; linarith), hsupp⟩

/-- **Proposition 7 (`\label{proposition: Kinet_Well-posedness}`, global `[0, ∞)` existence):**
existence of a single globally `W₁`-continuous weak solution on `[0, ∞)` supported in
`closedBall 0 (max Rin XB)` for all `t ≥ 0`. -/
theorem exists_isKineticConsensusWeakSolution_global
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) :
    ∃ f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)),
      ContinuousOn f (Ici 0) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      ∀ t ≥ (0 : ℝ), ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0 := by
  let loc (n : ℕ) := exists_isKineticConsensusWeakSolution hN hψ hX_meas hRin hXB
    (show (0 : ℝ) < n + 1 by positivity) hf₀ fun t ht ↦ hX_bd t ht.1
  let g (n : ℕ) := (loc n).choose
  have hg_sol (n : ℕ) : IsKineticConsensusWeakSolution ψ b N X f₀ (n + 1) (g n) :=
    (loc n).choose_spec.1
  have hg_supp (n : ℕ) : ∀ t ∈ Ico (0 : ℝ) (n + 1), ((g n t : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall 0 (max Rin XB))ᶜ = 0 :=
    (loc n).choose_spec.2
  have hg_agree {m n : ℕ} (hmn : m ≤ n) : EqOn (g m) (g n) (Ico 0 (m + 1)) := by
    have hm1 : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hgn := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 (hg_sol n)
    have hgn_m : IsKineticConsensusWeakSolution ψ b N X f₀ (m + 1) (g n) := by
      refine (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).2
        ⟨by positivity, hgn.2.1.mono (Ico_subset_Ico_right hm1), hgn.2.2.1,
        fun φ hφ hφc hφs ↦ ?_⟩
      have hw := hgn.2.2.2 hφ hφc (hφs.trans (prod_mono (Iio_subset_Iio hm1) subset_rfl))
      have hsub : Ioo (0 : ℝ) ((m : ℝ) + 1) ⊆ Ioo (0 : ℝ) ((n : ℝ) + 1) :=
        Ioo_subset_Ioo le_rfl hm1
      have hzero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) \ Ioo (0 : ℝ) ((m : ℝ) + 1))
          (x : Euc d) : φ (t, x) = 0 ∧ fderiv ℝ φ (t, x) = 0 := by
        have hn : (t, x) ∉ tsupport φ := fun hm ↦ ht.2 ⟨ht.1.1, (hφs hm).1⟩
        exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub (fun t ht ↦ by
          simp [fun x ↦ (hzero ht x).1, fun x ↦ (hzero ht x).2]),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub (fun t ht ↦ by
          simp [(hzero ht (X t (N t))).1])] at hw
      exact hw
    exact eqOn_of_isKineticConsensusWeakSolution_of_bddSupport hN hψ hX_meas hRin hXB
      ⟨max Rin XB, hg_supp m⟩
      ⟨max Rin XB, fun t ht ↦ hg_supp n t ⟨ht.1, ht.2.trans_le hm1⟩⟩
      hf₀ (fun t ht ↦ hX_bd t ht.1) (hg_sol m) hgn_m
  let f (t : ℝ) : W1Euc d := g (Nat.floor (max t 0)) t
  have hf_eq (n : ℕ) : EqOn f (g n) (Ico 0 (n + 1)) := fun t ht ↦ by
    let k := Nat.floor (max t 0)
    have hlt : t < (k : ℝ) + 1 := (le_max_left t 0).trans_lt (Nat.lt_floor_add_one _)
    rcases le_total k n with hkn | hnk
    · exact hg_agree hkn ⟨ht.1, hlt⟩
    · exact (hg_agree hnk ht).symm
  have hf_T {T : ℝ} (hT : 0 < T) : IsKineticConsensusWeakSolution ψ b N X f₀ T f := by
    let n := Nat.ceil T
    have hTn : T ≤ (n : ℝ) + 1 := (Nat.le_ceil T).trans (by linarith)
    have hsol := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 (hg_sol n)
    have heq_T : EqOn f (g n) (Ico 0 T) := (hf_eq n).mono (Ico_subset_Ico_right hTn)
    refine (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).2
      ⟨hT, (hsol.2.1.mono (Ico_subset_Ico_right hTn)).congr heq_T,
      by rw [heq_T ⟨le_rfl, hT⟩, hsol.2.2.1], fun φ hφ hφc hφs ↦ ?_⟩
    have hw := hsol.2.2.2 hφ hφc (hφs.trans (prod_mono (Iio_subset_Iio hTn) subset_rfl))
    have hsub : Ioo (0 : ℝ) T ⊆ Ioo (0 : ℝ) ((n : ℝ) + 1) := Ioo_subset_Ioo le_rfl hTn
    have hzero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) \ Ioo 0 T) (x : Euc d) :
        φ (t, x) = 0 ∧ fderiv ℝ φ (t, x) = 0 := by
      have hn : (t, x) ∉ tsupport φ := fun hm ↦ ht.2 ⟨ht.1.1, (hφs hm).1⟩
      exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩
    have h_int_congr :
        (∫ t in Ioo (0 : ℝ) T, ∫ x, fderiv ℝ φ (t, x)
          (1, kineticVelocity ψ (g n t : Measure (Euc d)) x) - b t (N t) * φ (t, x)
            ∂(g n t : Measure (Euc d))) =
          ∫ t in Ioo (0 : ℝ) T, ∫ x, fderiv ℝ φ (t, x)
            (1, kineticVelocity ψ (f t : Measure (Euc d)) x) - b t (N t) * φ (t, x)
              ∂(f t : Measure (Euc d)) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [heq_T (Ioo_subset_Ico_self ht)]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub (fun t ht ↦ by
        simp [fun x ↦ (hzero ht x).1, fun x ↦ (hzero ht x).2]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub (fun t ht ↦ by
        simp [(hzero ht (X t (N t))).1]),
      h_int_congr] at hw
    exact hw
  have hf_cont : ContinuousOn f (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    have hT : 0 < t + 1 := by linarith
    have hc := ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1
      (hf_T hT)).2.1.continuousWithinAt ⟨ht, by linarith⟩
    exact hc.mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin _
      (Iio_mem_nhds (by linarith : t < t + 1))) fun _ hx ↦ ⟨hx.1, hx.2⟩)
  have hf_supp (t : ℝ) (ht : 0 ≤ t) : ((f t : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall 0 (max Rin XB))ᶜ = 0 := by
    let n := Nat.floor (max t 0)
    have hmem : t ∈ Ico (0 : ℝ) (n + 1) := ⟨ht, (le_max_left t 0).trans_lt (Nat.lt_floor_add_one _)⟩
    simpa [hf_eq n hmem] using hg_supp n t hmem
  exact ⟨f, hf_cont, fun _ hT ↦ hf_T hT, hf_supp⟩

/-- **Theorem 4 (`\label{thm: Well_posedness2}`, global existence and unconditional uniqueness for
bounded Lipschitz weights):** -/
theorem existsUnique_isKineticConsensusWeakSolution_of_bddWeight
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) :
    ∃ f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)),
      ContinuousOn f (Ici 0) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      (∀ t ≥ (0 : ℝ), ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0) ∧
      ∀ {T : ℝ} {g : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))},
        0 < T → IsKineticConsensusWeakSolution ψ b N X f₀ T g → EqOn g f (Ico 0 T) := by
  obtain ⟨f, hf_cont, hf_sol, hf_supp⟩ :=
    exists_isKineticConsensusWeakSolution_global hN hψ hX_meas hRin hXB hf₀ hX_bd
  refine ⟨f, hf_cont, hf_sol, hf_supp, fun {T g} hT hg ↦ ?_⟩
  exact eqOn_of_isKineticConsensusWeakSolution hN hψ hψ_bd hX_meas hRin hXB hf₀
    (fun t ht ↦ hX_bd t ht.1) hg (hf_sol T hT)

/-- **Theorem 4 (`\label{thm: Well_posedness2}`, global existence and uniqueness among
bounded-support solutions for general Lipschitz `ψ`):** -/
theorem existsUnique_isKineticConsensusWeakSolution
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) :
    ∃ f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)),
      ContinuousOn f (Ici 0) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      (∀ t ≥ (0 : ℝ), ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0) ∧
      ∀ {T : ℝ} {g : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))},
        0 < T →
        (∃ Rs : ℝ, ∀ t ∈ Ico 0 T, ((g t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall 0 Rs)ᶜ = 0) →
        IsKineticConsensusWeakSolution ψ b N X f₀ T g → EqOn g f (Ico 0 T) := by
  obtain ⟨f, hf_cont, hf_sol, hf_supp⟩ :=
    exists_isKineticConsensusWeakSolution_global hN hψ hX_meas hRin hXB hf₀ hX_bd
  refine ⟨f, hf_cont, hf_sol, hf_supp, fun {T g} hT hg_supp hg ↦ ?_⟩
  exact eqOn_of_isKineticConsensusWeakSolution_of_bddSupport hN hψ hX_meas hRin hXB hg_supp
    ⟨max Rin XB, fun t ht ↦ hf_supp t ht.1⟩ hf₀ (fun t ht ↦ hX_bd t ht.1) hg (hf_sol T hT)

/-- **Theorem 4** specialized to Type II (compactly supported on
`[0, 1]`) communication weights, where boundedness follows automatically from
`IsTypeIICommWeight.le`. -/
theorem IsTypeIICommWeight.existsUnique_isKineticConsensusWeakSolution
    (hN : HasPopulationGrowth b N) (hψ : IsTypeIICommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) :
    ∃ f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)),
      ContinuousOn f (Ici 0) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      (∀ t ≥ (0 : ℝ), ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0) ∧
      ∀ {T : ℝ} {g : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))},
        0 < T → IsKineticConsensusWeakSolution ψ b N X f₀ T g → EqOn g f (Ico 0 T) :=
  existsUnique_isKineticConsensusWeakSolution_of_bddWeight hN hψ.isLipschitz
    (fun _ hr ↦ hψ.le hr) hX_meas hRin hXB hf₀ hX_bd

end KineticExistence

section Witness

/-- Non-Dirac `d = 2` witness (`f₀ = (1/2) δ_{(1,0)} + (1/2) δ_{(-1,0)}`, `N t = 1 + t`,
`X t n = (t / (1 + t²), 0)`, `ψ r = max (1 - r) 0`) inhabiting global existence, uniqueness,
support invariance in `closedBall 0 1`, and Theorem 4 `W₁`-stability on `[0, 1)`. -/
theorem witness_kineticWellPosedness :
    let b : ℝ → ℝ → ℝ := fun t _ ↦ (1 + t)⁻¹
    let N : ℝ → ℝ := fun t ↦ 1 + t
    let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ !₂[t / (1 + t ^ 2), 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac p₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac p₂
    ∃ (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2)))
      (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2))),
      ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) = μ₀ ∧
      0 < kineticVariance (f₀ : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      ContinuousOn f (Ici 0) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      (∀ t ≥ (0 : ℝ), ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0) ∧
      (∃ C₁ > 0, ∀ {f₀' : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2))}
        {f' : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2))},
        ((f₀' : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 →
        IsKineticConsensusWeakSolution ψ b N X f₀' 1 f' →
        ∀ t ∈ Ico 0 1, dist (f t) (f' t) ≤ C₁ * dist f₀ f₀') := by
  intro b N ψ X p₁ p₂ μ₀
  have hp₁ : ‖p₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [p₁]
  have hp₂ : ‖p₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [p₂]
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hsupp₀ : μ₀ (Metric.closedBall (0 : Euc 2) 1)ᶜ = 0 := by
    have hp₁m : p₁ ∈ Metric.closedBall (0 : Euc 2) 1 := by simp [dist_zero_right, hp₁]
    have hp₂m : p₂ ∈ Metric.closedBall (0 : Euc 2) 1 := by simp [dist_zero_right, hp₂]
    simp [μ₀, Measure.dirac_apply' _ measurableSet_closedBall.compl, hp₁m, hp₂m]
  have hfin : TauCeti.HasFiniteMoment 1 μ₀ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc 2) Metric.isBounded_closedBall
      (ae_iff.2 hsupp₀)
  let f₀ : W1Euc 2 := TauCeti.WassersteinSpace.mk (⟨μ₀, hprob⟩ : ProbEuc 2) hfin
  have hf₀_coe : ((f₀ : ProbEuc 2) : Measure (Euc 2)) = μ₀ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hf₀_supp : ((f₀ : ProbEuc 2) : Measure (Euc 2)) (Metric.closedBall 0 1)ᶜ = 0 := by
    rwa [hf₀_coe]
  have hm₁ : kineticMomentOne μ₀ = 0 := by
    have hi1 : Integrable (fun x : Euc 2 ↦ x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₁) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hi2 : Integrable (fun x : Euc 2 ↦ x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₂) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    rw [kineticMomentOne_def, show μ₀ = _ from rfl, integral_add_measure hi1 hi2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ext i
    fin_cases i <;> simp [p₁, p₂]
  have hvar : kineticVariance μ₀ = 1 := by
    have hi1 : Integrable (fun x : Euc 2 ↦ ‖x - (0 : Euc 2)‖ ^ 2)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₁) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hi2 : Integrable (fun x : Euc 2 ↦ ‖x - (0 : Euc 2)‖ ^ 2)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₂) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    rw [kineticVariance_def, hm₁, show μ₀ = _ from rfl, integral_add_measure hi1 hi2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, sub_zero, sub_zero, hp₁, hp₂]
    norm_num
  have hN : HasPopulationGrowth b N := by
    refine (hasPopulationGrowth_iff _ _).2 ⟨by simp [N], ?_, ?_, ?_⟩
    · exact (continuousOn_const.add continuousOn_fst).inv₀ fun q hq ↦ by
        have hq1 : 0 ≤ q.1 := hq.1
        dsimp only [Pi.add_apply]
        linarith
    · intro t ht _ _
      dsimp [b]
      positivity
    · intro t ht
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith
      refine ((hasDerivAt_id t).const_add (1 : ℝ)).hasDerivWithinAt.congr_deriv ?_
      dsimp [b, N]
      field_simp [h1t]
  have hψ : IsTypeIICommWeight ψ 1 :=
    (isTypeIICommWeight_iff _ _).2 ⟨(isLipschitzCommWeight_iff _ _).2
      ⟨zero_le_one, fun _ _ ↦ le_max_right _ _, fun r₁ _ r₂ _ ↦ by
        rw [one_mul]
        rcases le_total 0 (1 - r₁) with h1 | h1 <;> rcases le_total 0 (1 - r₂) with h2 | h2
        · simp [ψ, max_eq_left h1, max_eq_left h2, abs_sub_comm]
        · simp only [ψ, max_eq_left h1, max_eq_right h2, sub_zero]
          exact abs_le.2 ⟨by linarith [abs_nonneg (r₁ - r₂)], by linarith [neg_le_abs (r₁ - r₂)]⟩
        · simp only [ψ, max_eq_right h1, max_eq_left h2, zero_sub]
          exact abs_le.2 ⟨by linarith [le_abs_self (r₁ - r₂)], by linarith [abs_nonneg (r₁ - r₂)]⟩
        · simp [ψ, max_eq_right h1, max_eq_right h2]⟩,
      fun r hr ↦ max_eq_right (by linarith)⟩
  have hX_cont : Continuous fun t : ℝ ↦ X t (N t) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun t ↦ by positivity
      · exact continuous_const)
  have hX_bd (t : ℝ) (_ : 0 ≤ t) : ‖X t (N t)‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [X, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_one (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  obtain ⟨f, hf_cont, hf_sol, hf_supp, _⟩ :=
    IsTypeIICommWeight.existsUnique_isKineticConsensusWeakSolution hN hψ hX_cont.measurable
      zero_le_one zero_le_one hf₀_supp hX_bd
  obtain ⟨C₁, hC₁, hstab⟩ := wasserstein_dist_le_of_isKineticConsensusWeakSolution hN hψ.isLipschitz
    (fun _ hr ↦ hψ.le hr) hX_cont.measurable zero_le_one zero_le_one zero_lt_one
    (fun t ht ↦ hX_bd t ht.1)
  refine ⟨f₀, f, hf₀_coe, ?_, hf_cont, hf_sol,
    fun t ht ↦ by simpa [max_self] using hf_supp t ht,
    ⟨C₁, hC₁, fun hf₀' hf' t ht ↦ hstab hf₀_supp hf₀' (hf_sol 1 zero_lt_one) hf' t ht⟩⟩
  rw [hf₀_coe, hvar]
  exact zero_lt_one

end Witness

end Papers.arxiv_2505_19791
