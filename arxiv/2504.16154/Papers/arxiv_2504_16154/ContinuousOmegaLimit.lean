module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of a
   perturbed one dimensional Mann's process", arXiv:2504.16154 (v2),
   https://arxiv.org/abs/2504.16154v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer
public import PaperLib.Analysis.ODE.OmegaLimitCompact

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Continuous-Time $\omega$-Limit Set Properties and Crossing Times

Characterization and structural properties of the $\omega$-limit set `ODE.omegaLimitSet u` for
continuous functions $u : [0, \infty) \to \mathbb{R}$, together with the intermediate-value crossing
lemma for nontrivial compact interval $\omega$-limit sets.

## Main declarations

- `mem_odeOmegaLimitSet_iff_exists_pos_seq`: sequential characterization via positive diverging
  times.
- `odeOmegaLimitSet_eq_iInter_nat_closure`: intersection of tail closures over natural-number
  cutoffs.
- `exists_Icc_eq_odeOmegaLimitSet_of_isBounded`: compact interval characterization for bounded
  continuous trajectories.
- `tendsto_iff_odeOmegaLimitSet_eq_singleton`: convergence equivalence via singleton $\omega$-limit
  sets.
- `exists_crossing_times_of_odeOmegaLimitSet_eq_Icc`: intermediate-value crossing times across
  subintervals $[c, d] \subset (a, b)$.

## Source correspondence

- `GJM_2026.tex` (`arXiv:2504.16154v2`), Section 3 Definition 3.1
  ($\omega(u(t))$), Lemma 3.1, and Lemma 3.2.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2504_16154

/-- Sequential characterization of the continuous-time ω-limit set using strictly positive
diverging times. -/
theorem mem_odeOmegaLimitSet_iff_exists_pos_seq {u : ℝ → ℝ} {z : ℝ} :
    z ∈ ODE.omegaLimitSet u ↔
      ∃ t : ℕ → ℝ, (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧ Tendsto (u ∘ t) atTop (𝓝 z) := by
  refine ⟨fun hz ↦ ?_, fun ⟨t, _, ht, hlim⟩ ↦ ?_⟩
  · obtain ⟨t, ht₁, ht, hlim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge (1 : ℝ)).mp hz
    exact ⟨t, fun k ↦ zero_lt_one.trans_le (ht₁ k), ht, hlim⟩
  · exact ODE.mem_omegaLimitSet_iff_exists_seq.mpr ⟨t, ht, hlim⟩

/-- Characterization of the continuous-time ω-limit set as the intersection of tail closures
over natural-number cutoffs. -/
theorem odeOmegaLimitSet_eq_iInter_nat_closure (u : ℝ → ℝ) :
    ODE.omegaLimitSet u = ⋂ k : ℕ, closure (u '' Ici (k : ℝ)) := by
  rw [ODE.omegaLimitSet_eq_iInter_closure]
  ext z
  simp only [mem_iInter]
  refine ⟨fun h k ↦ h (k : ℝ), fun h t ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact closure_mono (image_mono (Ici_subset_Ici.mpr hk)) (h k)

/-- If `u` maps `[0, ∞)` into `[0, 1]`, then `ODE.omegaLimitSet u ⊆ [0, 1]`. -/
theorem odeOmegaLimitSet_subset_Icc_of_mapsTo {u : ℝ → ℝ} (hu : MapsTo u (Ici 0) (Icc 0 1)) :
    ODE.omegaLimitSet u ⊆ Icc 0 1 := by
  rw [ODE.omegaLimitSet_eq_iInter_closure]
  exact (iInter_subset _ (0 : ℝ)).trans (closure_minimal hu.image_subset isClosed_Icc)

/-- If `u` maps `[0, ∞)` into `[0, 1]`, then the image `u '' [0, ∞)` is bounded. -/
theorem isBounded_image_Ici_of_mapsTo {u : ℝ → ℝ} (hu : MapsTo u (Ici 0) (Icc 0 1)) :
    Bornology.IsBounded (u '' Ici 0) :=
  (Metric.isBounded_Icc (0 : ℝ) 1).subset hu.image_subset

/-- For a continuous function bounded on `[0, ∞)`, its ω-limit set is a nonempty compact
interval `[a, b]` with `a ≤ b`. -/
theorem exists_Icc_eq_odeOmegaLimitSet_of_isBounded {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Ici 0)) (hbdd : Bornology.IsBounded (u '' Ici 0)) :
    ∃ a b : ℝ, a ≤ b ∧ ODE.omegaLimitSet u = Icc a b := by
  have hne : (ODE.omegaLimitSet u).Nonempty := ODE.nonempty_omegaLimitSet_of_isBounded hbdd
  have hcomp : IsCompact (ODE.omegaLimitSet u) := ODE.isCompact_omegaLimitSet_of_isBounded hbdd
  have hconn : IsConnected (ODE.omegaLimitSet u) :=
    ODE.isConnected_omegaLimitSet_of_isBounded hcont hbdd
  refine ⟨sInf (ODE.omegaLimitSet u), sSup (ODE.omegaLimitSet u),
    csInf_le_csSup hne hcomp.bddBelow hcomp.bddAbove, ?_⟩
  refine Subset.antisymm (fun z hz ↦ ⟨csInf_le hcomp.bddBelow hz, le_csSup hcomp.bddAbove hz⟩) ?_
  exact hconn.isPreconnected.Icc_subset
    (hcomp.isClosed.csInf_mem hne hcomp.bddBelow)
    (hcomp.isClosed.csSup_mem hne hcomp.bddAbove)

/-- If `u` is bounded on `[0, ∞)` and its ω-limit set is the singleton `{u_inf}`, then
`u t → u_inf` as `t → ∞`. -/
theorem tendsto_of_odeOmegaLimitSet_eq_singleton {u : ℝ → ℝ}
    (hbdd : Bornology.IsBounded (u '' Ici 0)) {u_inf : ℝ}
    (hω : ODE.omegaLimitSet u = {u_inf}) : Tendsto u atTop (𝓝 u_inf) := by
  have hdist := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd
  simp only [hω, Metric.infDist_singleton] at hdist
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

/-- A function bounded on `[0, ∞)` converges to a real limit as `t → ∞` if and only if its
ω-limit set is a singleton. -/
theorem tendsto_iff_odeOmegaLimitSet_eq_singleton {u : ℝ → ℝ}
    (hbdd : Bornology.IsBounded (u '' Ici 0)) :
    (∃ u_inf : ℝ, Tendsto u atTop (𝓝 u_inf)) ↔
      ∃ u_inf : ℝ, ODE.omegaLimitSet u = {u_inf} :=
  ⟨fun ⟨u_inf, hu⟩ ↦ ⟨u_inf, ODE.omegaLimitSet_eq_singleton_of_tendsto hu⟩,
    fun ⟨u_inf, hω⟩ ↦ ⟨u_inf, tendsto_of_odeOmegaLimitSet_eq_singleton hbdd hω⟩⟩

private lemma exists_gt_mem_preimage_of_mem_omegaLimitSet {u : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ ODE.omegaLimitSet u) {U : Set ℝ} (hU : U ∈ 𝓝 z) (T : ℝ) :
    ∃ t : ℝ, T < t ∧ u t ∈ U := by
  obtain ⟨t, _, ht_top, hlim⟩ := mem_odeOmegaLimitSet_iff_exists_pos_seq.mp hz
  obtain ⟨k, hkT, hkU⟩ :=
    ((ht_top.eventually (eventually_gt_atTop T)).and (hlim.eventually hU)).exists
  exact ⟨t k, hkT, hkU⟩

private lemma exists_upcrossing_of_continuousOn {u : ℝ → ℝ} (hcont : ContinuousOn u (Ici 0))
    {s₀ τ₀ c d : ℝ} (hs₀ : 0 < s₀) (hst : s₀ < τ₀) (hcd : c < d)
    (hus : u s₀ < c) (huτ : d < u τ₀) :
    ∃ s τ : ℝ, s₀ ≤ s ∧ s < τ ∧ τ ≤ τ₀ ∧
      (∀ t ∈ Icc s τ, u t ∈ Icc c d) ∧ u s = c ∧ u τ = d := by
  let S₁ : Set ℝ := {t ∈ Icc s₀ τ₀ | u t < c}
  have hS₁_ne : S₁.Nonempty := ⟨s₀, ⟨le_rfl, hst.le⟩, hus⟩
  have hS₁_bdd : BddAbove S₁ := ⟨τ₀, fun _ ht ↦ ht.1.2⟩
  set s : ℝ := sSup S₁
  have hs_ge : s₀ ≤ s := le_csSup hS₁_bdd ⟨⟨le_rfl, hst.le⟩, hus⟩
  have hs_le : s ≤ τ₀ := csSup_le hS₁_ne fun _ ht ↦ ht.1.2
  have hs_cont : ContinuousAt u s := hcont.continuousAt (Ici_mem_nhds (hs₀.trans_le hs_ge))
  have hus_eq : u s = c := by
    refine le_antisymm ?_ ?_
    · by_contra! hc_lt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hs_cont.preimage_mem_nhds (Ioi_mem_nhds hc_lt))
      obtain ⟨t, htS, ht_gt⟩ := (lt_csSup_iff hS₁_bdd hS₁_ne).mp (sub_lt_self s hδ)
      have ht_le : t ≤ s := le_csSup hS₁_bdd htS
      have hdist : dist t s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le)]
        linarith
      exact absurd (hball hdist) (not_lt.mpr htS.2.le)
    · by_contra! h_lt
      have hs_lt_τ₀ : s < τ₀ := lt_of_le_of_ne hs_le fun h ↦ by linarith [h ▸ h_lt]
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hs_cont.preimage_mem_nhds (Iio_mem_nhds h_lt))
      set t : ℝ := min (s + δ / 2) τ₀
      have hs_lt_t : s < t := lt_min (by linarith) hs_lt_τ₀
      have hdist : dist t s < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_lt_t)]
        linarith [min_le_left (s + δ / 2) τ₀]
      have htS : t ∈ S₁ := ⟨⟨hs_ge.trans hs_lt_t.le, min_le_right _ _⟩, hball hdist⟩
      exact (le_csSup hS₁_bdd htS).not_gt hs_lt_t
  have hs_ge_c : ∀ t ∈ Icc s τ₀, c ≤ u t := fun t ht ↦ by
    by_contra! h_lt
    have htS : t ∈ S₁ := ⟨⟨hs_ge.trans ht.1, ht.2⟩, h_lt⟩
    have ht_eq : t = s := le_antisymm (le_csSup hS₁_bdd htS) ht.1
    linarith [ht_eq ▸ h_lt]
  have hs_lt_τ₀ : s < τ₀ := lt_of_le_of_ne hs_le fun h ↦ by linarith [h ▸ hus_eq]
  let T₁ : Set ℝ := {t ∈ Icc s τ₀ | d < u t}
  have hT₁_ne : T₁.Nonempty := ⟨τ₀, ⟨hs_lt_τ₀.le, le_rfl⟩, huτ⟩
  have hT₁_bdd : BddBelow T₁ := ⟨s, fun _ ht ↦ ht.1.1⟩
  set τ : ℝ := sInf T₁
  have hτ_ge : s ≤ τ := le_csInf hT₁_ne fun _ ht ↦ ht.1.1
  have hτ_le : τ ≤ τ₀ := csInf_le hT₁_bdd ⟨⟨hs_lt_τ₀.le, le_rfl⟩, huτ⟩
  have hτ_cont : ContinuousAt u τ :=
    hcont.continuousAt (Ici_mem_nhds ((hs₀.trans_le hs_ge).trans_le hτ_ge))
  have huτ_eq : u τ = d := by
    refine le_antisymm ?_ ?_
    · by_contra! hd_lt
      have hs_lt_τ : s < τ := lt_of_le_of_ne hτ_ge fun h ↦ by linarith [h ▸ hd_lt]
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hτ_cont.preimage_mem_nhds (Ioi_mem_nhds hd_lt))
      set t : ℝ := max s (τ - δ / 2)
      have ht_lt_τ : t < τ := max_lt hs_lt_τ (by linarith)
      have hdist : dist t τ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt_τ)]
        linarith [le_max_right s (τ - δ / 2)]
      have htT : t ∈ T₁ := ⟨⟨le_max_left _ _, ht_lt_τ.le.trans hτ_le⟩, hball hdist⟩
      exact (csInf_le hT₁_bdd htT).not_gt ht_lt_τ
    · by_contra! h_lt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hτ_cont.preimage_mem_nhds (Iio_mem_nhds h_lt))
      obtain ⟨t, htT, ht_lt⟩ := (csInf_lt_iff hT₁_bdd hT₁_ne).mp (lt_add_of_pos_right τ hδ)
      have hτ_le_t : τ ≤ t := csInf_le hT₁_bdd htT
      have hdist : dist t τ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_le_t)]
        linarith
      exact absurd (hball hdist) (not_lt.mpr htT.2.le)
  have hs_lt_τ : s < τ := lt_of_le_of_ne hτ_ge fun h ↦ by linarith [h ▸ hus_eq]
  refine ⟨s, τ, hs_ge, hs_lt_τ, hτ_le, fun t ht ↦ ⟨hs_ge_c t ⟨ht.1, ht.2.trans hτ_le⟩, ?_⟩,
    hus_eq, huτ_eq⟩
  by_contra! hd_lt
  have htT : t ∈ T₁ := ⟨⟨ht.1, ht.2.trans hτ_le⟩, hd_lt⟩
  have ht_eq : t = τ := le_antisymm ht.2 (csInf_le hT₁_bdd htT)
  linarith [ht_eq ▸ hd_lt]

/-- Intermediate-value crossing times for a continuous function on `[0, ∞)` whose ω-limit set is
a nontrivial compact interval `[a, b]` with `a < c < d < b`. -/
theorem exists_crossing_times_of_odeOmegaLimitSet_eq_Icc {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Ici 0)) {a b c d T₀ : ℝ}
    (hω : ODE.omegaLimitSet u = Icc a b) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hT₀ : 0 < T₀) :
    ∃ s₁ τ₁ s₂ τ₂ : ℝ,
      T₀ < s₁ ∧ s₁ < τ₁ ∧ T₀ < s₂ ∧ s₂ < τ₂ ∧
      (∀ t ∈ Icc s₁ τ₁, u t ∈ Icc c d) ∧ (∀ t ∈ Icc s₂ τ₂, u t ∈ Icc c d) ∧
      u s₁ = c ∧ u τ₁ = d ∧ u s₂ = d ∧ u τ₂ = c := by
  have ha_mem : a ∈ ODE.omegaLimitSet u := hω ▸ ⟨le_rfl, (hac.trans hcd).le.trans hdb.le⟩
  have hb_mem : b ∈ ODE.omegaLimitSet u := hω ▸ ⟨(hac.trans hcd).le.trans hdb.le, le_rfl⟩
  obtain ⟨s₀, hs₀_gt, hus₀⟩ :=
    exists_gt_mem_preimage_of_mem_omegaLimitSet ha_mem (Iio_mem_nhds hac) T₀
  obtain ⟨τ₀, hτ₀_gt, huτ₀⟩ :=
    exists_gt_mem_preimage_of_mem_omegaLimitSet hb_mem (Ioi_mem_nhds hdb) s₀
  obtain ⟨s₁, τ₁, hs₁_ge, hs₁_lt, _, h₁_in, hus₁, huτ₁⟩ :=
    exists_upcrossing_of_continuousOn hcont (hT₀.trans hs₀_gt) hτ₀_gt hcd hus₀ huτ₀
  obtain ⟨s₀', hs₀'_gt, hus₀'⟩ :=
    exists_gt_mem_preimage_of_mem_omegaLimitSet hb_mem (Ioi_mem_nhds hdb) T₀
  obtain ⟨τ₀', hτ₀'_gt, huτ₀'⟩ :=
    exists_gt_mem_preimage_of_mem_omegaLimitSet ha_mem (Iio_mem_nhds hac) s₀'
  obtain ⟨s₂, τ₂, hs₂_ge, hs₂_lt, _, h₂_in, hus₂, huτ₂⟩ :=
    exists_upcrossing_of_continuousOn hcont.neg (hT₀.trans hs₀'_gt) hτ₀'_gt
      (neg_lt_neg hcd) (neg_lt_neg hus₀') (neg_lt_neg huτ₀')
  refine ⟨s₁, τ₁, s₂, τ₂, hs₀_gt.trans_le hs₁_ge, hs₁_lt, hs₀'_gt.trans_le hs₂_ge, hs₂_lt,
    h₁_in, fun t ht ↦ ?_, hus₁, huτ₁, neg_inj.mp hus₂, neg_inj.mp huτ₂⟩
  have hmem := h₂_in t ht
  simp only [mem_Icc, Pi.neg_apply, neg_le_neg_iff] at hmem
  exact ⟨hmem.2, hmem.1⟩

end Papers.arxiv_2504_16154
