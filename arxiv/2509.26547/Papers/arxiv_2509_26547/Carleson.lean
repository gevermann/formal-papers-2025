module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Continuous and Dyadic Carleson Equivalences for BAUPP and BWGL

Equivalence between continuous multi-scale Carleson conditions (`HasBAUPP`, `HasBWGL`) and
their dyadic David–Semmes cube Carleson counterparts (`IsCarlesonFamilyOn`) for codimension-one
Ahlfors–David regular measures on $\mathbb{R}^{n+1}$.

## Main declarations

* `Papers.«arxiv-2509.26547».hasBAUPP_implies_dyadicCarleson`: continuous `HasBAUPP` implies the
  dyadic bad-$\mathrm{BAUPP}(\varepsilon)$ cube family is Carleson at scale ratio $8$.
* `Papers.«arxiv-2509.26547».isCarlesonFamilyOn_ancestorBad`: Carleson stability under lifting
  to the $m$-step ancestor-bad family $\{Q : \exists j \le m,\; Q^{(j)} \in S\}$.
* `Papers.«arxiv-2509.26547».hasBAUPP_implies_ancestorBad_carleson`: continuous `HasBAUPP` implies
  `dyadicAncestorBadBAUPP n μ D m ε` is Carleson at scale ratio $8 \cdot 2^m$.
* `Papers.«arxiv-2509.26547».dyadicBWGLCarleson_implies_hasBWGL`: dyadic Carleson control on
  `dyadicBadBWGL n μ D δ` for all $\delta > 0$ implies continuous `HasBWGL`.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 2 lines 365–387).

## Formalization notes

See `README.md#formalization-notes` (Items 1–3): continuous predicates carry $C(\varepsilon)$
matching (2.1), `isDyadicBWGL` uses single $n$-planes, and `dyadicFilteredBad`
covers `0 ≤ j ≤ m`.
-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

/-! ### 1. Continuous `HasBAUPP` Implies Dyadic `IsCarlesonFamilyOn` -/

section ContinuousToDyadicBAUPP

private lemma cube_sideLength_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) : Q.sideLength = twoScale Q.level := rfl

private lemma bddAbove_infDist_div {m : ℕ}
    (S H : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (hS : S ⊆ Metric.ball x r) (hH : (H ∩ Metric.ball x r).Nonempty) :
    BddAbove (Set.range (fun y : EuclideanSpace ℝ (Fin m) ↦
      ⨆ (_ : y ∈ S), Metric.infDist y H / r)) := by
  obtain ⟨w₀, hw₀H, hw₀B⟩ := hH
  refine ⟨2, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ S
  · simp only [hy, ciSup_unique]
    refine (div_le_iff₀ hr).mpr ?_
    have hd1 : Metric.infDist y H ≤ dist y w₀ := Metric.infDist_le_dist_of_mem hw₀H
    have hd2 : dist y w₀ ≤ dist y x + dist x w₀ := dist_triangle y x w₀
    have hyx : dist y x < r := Metric.mem_ball.mp (hS hy)
    have hxw : dist x w₀ < r := by rw [dist_comm]; exact Metric.mem_ball.mp hw₀B
    linarith
  · simp [hy]

private lemma iSup_infDist_div_ball_le {m : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin m))}
    {x₁ x₂ : EuclideanSpace ℝ (Fin m)} {r₁ r₂ ε₁ ε₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hε₂ : 0 ≤ ε₂)
    (hsub : Metric.ball x₁ r₁ ⊆ Metric.ball x₂ r₂)
    (hB₂ : (B ∩ Metric.ball x₂ r₂).Nonempty)
    (hsup : (⨆ y ∈ A ∩ Metric.ball x₂ r₂, Metric.infDist y B / r₂) ≤ ε₂)
    (hscale : r₂ / r₁ * ε₂ ≤ ε₁ / 2) :
    (⨆ y ∈ A ∩ Metric.ball x₁ r₁, Metric.infDist y B / r₁) ≤ ε₁ / 2 := by
  have hBdd : BddAbove (Set.range (fun y ↦
      ⨆ (_ : y ∈ A ∩ Metric.ball x₂ r₂), Metric.infDist y B / r₂)) :=
    bddAbove_infDist_div (A ∩ Metric.ball x₂ r₂) B x₂ hr₂ Set.inter_subset_right hB₂
  have hε₁_nn : 0 ≤ ε₁ / 2 := (mul_nonneg (div_nonneg hr₂.le hr₁.le) hε₂).trans hscale
  refine Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ ?_) hε₁_nn) hε₁_nn
  have hy₂ : y ∈ A ∩ Metric.ball x₂ r₂ := ⟨hy.1, hsub hy.2⟩
  have hpt : Metric.infDist y B / r₂ ≤ ε₂ :=
    (by simpa only [hy₂, ciSup_unique] using le_ciSup hBdd y :
      Metric.infDist y B / r₂ ≤ ⨆ z ∈ A ∩ Metric.ball x₂ r₂, Metric.infDist z B / r₂).trans hsup
  calc Metric.infDist y B / r₁
      = (r₂ / r₁) * (Metric.infDist y B / r₂) := by field_simp [hr₁.ne', hr₂.ne']
    _ ≤ (r₂ / r₁) * ε₂ := mul_le_mul_of_nonneg_left hpt (div_nonneg hr₂.le hr₁.le)
    _ ≤ ε₁ / 2 := hscale

private lemma bilateralApproxError_ball_le_of_subset {m : ℕ}
    {E H : Set (EuclideanSpace ℝ (Fin m))}
    {x₁ x₂ : EuclideanSpace ℝ (Fin m)} {r₁ r₂ ε₁ ε₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsub : Metric.ball x₁ r₁ ⊆ Metric.ball x₂ r₂)
    (hE₂ : (E ∩ Metric.ball x₂ r₂).Nonempty)
    (hH₂ : (H ∩ Metric.ball x₂ r₂).Nonempty)
    (herr : bilateralApproxError E x₂ r₂ H ≤ ε₂)
    (hscale : r₂ / r₁ * ε₂ ≤ ε₁ / 2) :
    bilateralApproxError E x₁ r₁ H ≤ ε₁ := by
  have h1_nn : 0 ≤ ⨆ y ∈ E ∩ Metric.ball x₂ r₂, Metric.infDist y H / r₂ :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr₂.le
  have h2_nn : 0 ≤ ⨆ y ∈ H ∩ Metric.ball x₂ r₂, Metric.infDist y E / r₂ :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr₂.le
  rw [bilateralApproxError_def] at herr ⊢
  have h1_le : (⨆ y ∈ E ∩ Metric.ball x₂ r₂, Metric.infDist y H / r₂) ≤ ε₂ := by linarith
  have h2_le : (⨆ y ∈ H ∩ Metric.ball x₂ r₂, Metric.infDist y E / r₂) ≤ ε₂ := by linarith
  have hε₂ : 0 ≤ ε₂ := h1_nn.trans h1_le
  linarith [iSup_infDist_div_ball_le hr₁ hr₂ hε₂ hsub hH₂ h1_le hscale,
    iSup_infDist_div_ball_le hr₁ hr₂ hε₂ hsub hE₂ h2_le hscale]

private lemma infDist_le_of_bilateralApproxError_le {m : ℕ}
    {E H : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε : ℝ} (hr : 0 < r)
    (hH : (H ∩ Metric.ball x r).Nonempty)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ E ∩ Metric.ball x r)
    (herr : bilateralApproxError E x r H ≤ ε) :
    Metric.infDist z H ≤ ε * r := by
  have hBdd : BddAbove (Set.range (fun y ↦
      ⨆ (_ : y ∈ E ∩ Metric.ball x r), Metric.infDist y H / r)) :=
    bddAbove_infDist_div (E ∩ Metric.ball x r) H x hr Set.inter_subset_right hH
  have h2_nn : 0 ≤ ⨆ y ∈ H ∩ Metric.ball x r, Metric.infDist y E / r :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ div_nonneg Metric.infDist_nonneg hr.le
  have h1 : Metric.infDist z H / r ≤ ⨆ y ∈ E ∩ Metric.ball x r, Metric.infDist y H / r := by
    simpa only [hz, ciSup_unique] using le_ciSup hBdd z
  rw [bilateralApproxError_def] at herr
  exact (div_le_iff₀ hr).mp (by linarith)

private lemma not_isBAUPPAt_of_not_isDyadicBAUPP {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {ε : ℝ} (hε : 0 < ε) (hQ : ¬ isDyadicBAUPP n μ Q ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Q.carrier)
    {t : ℝ} (ht : t ∈ Set.Ioo (4 * Q.sideLength) (8 * Q.sideLength)) :
    ¬ IsBAUPPAt n μ.support x t (min (ε / 8) (1 / 8)) := by
  intro hbaupp; apply hQ
  rw [isDyadicBAUPP_iff, isBAUPPAt_iff]
  obtain ⟨I, hI_par, hI_ne, hI_dim, hI_ball, hI_err⟩ := hbaupp
  set ℓ : ℝ := Q.sideLength; set ε' : ℝ := min (ε / 8) (1 / 8)
  have hℓ : 0 < ℓ := Q.sideLength_pos; have ht_pos : 0 < t := lt_trans (by positivity) ht.1
  have hx_dist : dist x Q.center < ℓ / 16 :=
    Metric.mem_ball.mp (Q.carrier_subset_ball_div_sixteen hx)
  have hball_sub : Metric.ball Q.center (2 * ℓ) ⊆ Metric.ball x t := fun y hy ↦ by
    have hyc := Metric.mem_ball.mp hy; have htri := dist_triangle y Q.center x
    rw [dist_comm Q.center x] at htri; exact Metric.mem_ball.mpr (by linarith [ht.1])
  have hc_ball : Q.center ∈ μ.support ∩ Metric.ball x t :=
    ⟨Q.center_mem_set, hball_sub (Metric.mem_ball_self (by positivity))⟩
  have hinf_lt : Metric.infDist Q.center (planeFamilyUnion I) < 2 * ℓ := by
    have h1 := infDist_le_of_bilateralApproxError_le ht_pos hI_ball hc_ball hI_err
    have h2 : ε' * t ≤ (1 / 8) * (8 * ℓ) :=
      mul_le_mul (min_le_right _ _) ht.2.le ht_pos.le (by norm_num)
    linarith
  obtain ⟨p, hpH, hcp⟩ := (Metric.infDist_lt_iff (hI_ball.mono Set.inter_subset_left)).mp hinf_lt
  refine ⟨I, hI_par, hI_ne, hI_dim, ⟨p, hpH, Metric.mem_ball.mpr (dist_comm Q.center p ▸ hcp)⟩,
    bilateralApproxError_ball_le_of_subset (by positivity) ht_pos hball_sub
      ⟨Q.center, hc_ball⟩ hI_ball hI_err ?_⟩
  have hratio : t / (2 * ℓ) ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith [ht.2])
  calc t / (2 * ℓ) * ε' ≤ 4 * (ε / 8) :=
        mul_le_mul hratio (min_le_left _ _) (le_min (by positivity) (by norm_num)) (by norm_num)
    _ = ε / 2 := by ring

private noncomputable def badBAUPPStrip {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  Q.carrier ×ˢ Set.Ioo (4 * Q.sideLength) (8 * Q.sideLength)

private lemma measurableSet_badBAUPPStrip {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) :
    MeasurableSet (badBAUPPStrip Q) := Q.measurableSet_carrier.prod measurableSet_Ioo

private lemma prod_measure_badBAUPPStrip_inter_eq_zero {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q₁ Q₂ : D.Cube} (hne : Q₁ ≠ Q₂) :
    (μ.prod volume) (badBAUPPStrip Q₁ ∩ badBAUPPStrip Q₂) = 0 := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_adr hμ
  rw [badBAUPPStrip, badBAUPPStrip, Set.prod_inter_prod, Measure.prod_prod]
  by_cases hlev : Q₁.level = Q₂.level
  · rw [Q₁.measure_inter_eq_zero (isADRegularMeasureOn_support hμ) hlev hne, zero_mul]
  · have hdisj : Disjoint (Set.Ioo (4 * Q₁.sideLength) (8 * Q₁.sideLength))
        (Set.Ioo (4 * Q₂.sideLength) (8 * Q₂.sideLength)) :=
      Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      rcases lt_or_gt_of_ne hlev with hlt | hgt
      · have h2 : Q₂.sideLength ≤ Q₁.sideLength / 2 := by
          simpa [cube_sideLength_eq, twoScale_succ] using twoScale_anti (Int.add_one_le_iff.mpr hlt)
        linarith [ht₁.1, ht₂.2]
      · have h1 : Q₁.sideLength ≤ Q₂.sideLength / 2 := by
          simpa [cube_sideLength_eq, twoScale_succ] using twoScale_anti (Int.add_one_le_iff.mpr hgt)
        linarith [ht₁.2, ht₂.1]
    rw [hdisj.inter_eq, measure_empty, mul_zero]

private lemma cube_half_measure_le_strip_lintegral {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {ε : ℝ} (hε : 0 < ε) (hQ : ¬ isDyadicBAUPP n μ Q ε) :
    ENNReal.ofReal (1 / 2) * μ Q.carrier ≤
      ∫⁻ z in badBAUPPStrip Q,
        (@ite ℝ≥0∞ (IsBAUPPAt n μ.support z.1 z.2 (min (ε / 8) (1 / 8)))
          (Classical.propDecidable _) 0 1) * ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_adr hμ
  have hℓ : 0 < Q.sideLength := Q.sideLength_pos
  have hpt : ∀ z ∈ badBAUPPStrip Q, ENNReal.ofReal (8 * Q.sideLength)⁻¹ ≤
      (@ite ℝ≥0∞ (IsBAUPPAt n μ.support z.1 z.2 (min (ε / 8) (1 / 8)))
        (Classical.propDecidable _) 0 1) * ENNReal.ofReal z.2⁻¹ := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hnot := not_isBAUPPAt_of_not_isDyadicBAUPP hε hQ hx ht
    simp only [hnot, ↓reduceIte, one_mul]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (lt_trans (by positivity) ht.1) ht.2.le)
  calc ENNReal.ofReal (1 / 2) * μ Q.carrier
      = μ Q.carrier * ENNReal.ofReal ((8 * Q.sideLength)⁻¹ * (4 * Q.sideLength)) := by
        rw [mul_comm]; congr 2; field_simp [hℓ.ne']; ring
    _ = ENNReal.ofReal (8 * Q.sideLength)⁻¹ * (μ.prod volume) (badBAUPPStrip Q) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_left_comm, badBAUPPStrip, Measure.prod_prod,
          Real.volume_Ioo, show 8 * Q.sideLength - 4 * Q.sideLength = 4 * Q.sideLength by ring]
    _ = ∫⁻ _ in badBAUPPStrip Q, ENNReal.ofReal (8 * Q.sideLength)⁻¹ ∂(μ.prod volume) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in badBAUPPStrip Q,
          (@ite ℝ≥0∞ (IsBAUPPAt n μ.support z.1 z.2 (min (ε / 8) (1 / 8)))
            (Classical.propDecidable _) 0 1) * ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume) :=
        setLIntegral_mono' (measurableSet_badBAUPPStrip Q) hpt

/-- Continuous multi-scale `HasBAUPP` implies that the dyadic bad-$\mathrm{BAUPP}(\varepsilon)$
cube family is a Carleson family at scale ratio $8$. -/
theorem hasBAUPP_implies_dyadicCarleson {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    (D : DavidSemmesLattice (n + 1) μ.support)
    (hbaupp : HasBAUPP n μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_car : ℝ, 0 ≤ C_car ∧
      IsCarlesonFamilyOn D μ {Q : D.Cube | ¬ isDyadicBAUPP n μ Q ε} C_car 8 := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_adr hμ; have hC := hμ.pos_constant
  set ε' : ℝ := min (ε / 8) (1 / 8)
  obtain ⟨C_baupp, hC_baupp_nn, hbaupp_bound⟩ := hbaupp ε' (lt_min (by positivity) (by norm_num))
  have hC_car_nn : 0 ≤ 2 * C_baupp * C ^ 2 * (8192 : ℝ) ^ n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC_baupp_nn) (sq_nonneg C))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8192) n)
  refine ⟨2 * C_baupp * C ^ 2 * (8192 : ℝ) ^ n, hC_car_nn, isCarlesonFamilyOn_iff.mpr
    ⟨hC_car_nn, fun R hR ↦ ?_⟩⟩
  have hR_pos : 0 < R.sideLength := R.sideLength_pos
  let S_R := {Q : D.Cube // Q.IsDescendantOf R ∧ ¬ isDyadicBAUPP n μ Q ε}
  let f : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → ℝ≥0∞ := fun z ↦
    (@ite ℝ≥0∞ (IsBAUPPAt n μ.support z.1 z.2 ε') (Classical.propDecidable _) 0 1) *
      ENNReal.ofReal z.2⁻¹
  let B_top : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
    (μ.support ∩ Metric.ball R.center (8 * R.sideLength)) ×ˢ Set.Ioo 0 (8 * R.sideLength)
  have hstrip_sub : ∀ Q : S_R, badBAUPPStrip Q.1 ⊆ B_top := by
    rintro ⟨Q, hQR, _⟩ ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨j, hlev, _⟩ := DavidSemmesLattice.Cube.isDescendantOf_iff.mp hQR
    have hQ_le_R : Q.sideLength ≤ R.sideLength := by
      simpa [cube_sideLength_eq, hlev] using twoScale_anti (by omega : R.level ≤ R.level + j)
    have hxR : x ∈ R.carrier := Q.carrier_subset_of_isDescendantOf hQR hx
    exact ⟨⟨R.carrier_subset_set hxR,
      Metric.ball_subset_ball (by linarith) (R.carrier_subset_ball_div_sixteen hxR)⟩,
      lt_trans (mul_pos (by norm_num : (0 : ℝ) < 4) Q.sideLength_pos) ht.1,
      lt_of_lt_of_le ht.2 (by linarith)⟩
  have htsum_le : (∑' Q : S_R, ENNReal.ofReal (1 / 2) * μ Q.1.carrier) ≤
      ENNReal.ofReal C_baupp * μ (Metric.ball R.center (8 * R.sideLength)) := by
    refine (CompleteLattice.summable (α := ℝ≥0∞)).tsum_le_of_sum_le fun F ↦ ?_
    have hdisj : (↑F : Set S_R).Pairwise
        (Function.onFun (AEDisjoint (μ.prod volume)) (fun Q ↦ badBAUPPStrip Q.1)) :=
      fun Q₁ _ Q₂ _ hne ↦
        prod_measure_badBAUPPStrip_inter_eq_zero hμ (fun h ↦ hne (Subtype.ext h))
    calc ∑ Q ∈ F, ENNReal.ofReal (1 / 2) * μ Q.1.carrier
        ≤ ∑ Q ∈ F, ∫⁻ z in badBAUPPStrip Q.1, f z ∂(μ.prod volume) :=
          Finset.sum_le_sum fun Q _ ↦ cube_half_measure_le_strip_lintegral hμ hε Q.2.2
      _ = ∫⁻ z in (⋃ Q ∈ F, badBAUPPStrip Q.1), f z ∂(μ.prod volume) :=
          (lintegral_biUnion_finset₀ hdisj
            (fun Q _ ↦ (measurableSet_badBAUPPStrip Q.1).nullMeasurableSet) f).symm
      _ ≤ ∫⁻ z in B_top, f z ∂(μ.prod volume) :=
          lintegral_mono_set (Set.iUnion₂_subset fun Q _ ↦ hstrip_sub Q)
      _ = ∫⁻ z, B_top.indicator f z ∂(μ.prod volume) := by
          dsimp only [B_top]
          exact (lintegral_indicator
            ((hμ.isClosed_support.measurableSet.inter measurableSet_ball).prod
              measurableSet_Ioo) f).symm
      _ ≤ ∫⁻ x, ∫⁻ t, B_top.indicator f (x, t) ∂volume ∂μ := lintegral_prod_le _
      _ = ∫⁻ x in μ.support ∩ Metric.ball R.center (8 * R.sideLength),
            ∫⁻ t in Set.Ioo 0 (8 * R.sideLength), f (x, t) ∂volume ∂μ := by
          rw [← lintegral_indicator (hμ.isClosed_support.measurableSet.inter measurableSet_ball)]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ μ.support ∩ Metric.ball R.center (8 * R.sideLength)
          · have h1 : ∀ t, B_top.indicator f (x, t) =
                (Set.Ioo 0 (8 * R.sideLength)).indicator (fun t ↦ f (x, t)) t := fun t ↦ by
              by_cases ht : t ∈ Set.Ioo 0 (8 * R.sideLength)
              · rw [Set.indicator_of_mem (show (x, t) ∈ B_top from ⟨hx, ht⟩),
                  Set.indicator_of_mem ht]
              · rw [Set.indicator_of_notMem (fun h ↦ ht (Set.mem_prod.mp h).2),
                  Set.indicator_of_notMem ht]
            rw [Set.indicator_of_mem hx, lintegral_congr h1, lintegral_indicator measurableSet_Ioo]
          · have h1 : ∀ t, B_top.indicator f (x, t) = 0 := fun t ↦
              Set.indicator_of_notMem (fun h ↦ hx (Set.mem_prod.mp h).1) _
            rw [Set.indicator_of_notMem hx, lintegral_congr h1, lintegral_zero]
      _ ≤ ENNReal.ofReal C_baupp * μ (Metric.ball R.center (8 * R.sideLength)) :=
          hbaupp_bound R.center R.center_mem_set (8 * R.sideLength) (by positivity) hR
  rw [ENNReal.tsum_mul_left] at htsum_le
  have hsum_cubes : (∑' Q : S_R, μ Q.1.carrier) ≤
      ENNReal.ofReal (2 * C_baupp) * μ (Metric.ball R.center (8 * R.sideLength)) := by
    have hmul : ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * ∑' Q : S_R, μ Q.1.carrier) ≤
        ENNReal.ofReal 2 *
          (ENNReal.ofReal C_baupp * μ (Metric.ball R.center (8 * R.sideLength))) := by
      gcongr
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)] at hmul
  obtain ⟨hR_lo, _⟩ := D.measure_cube_bounds (isADRegularMeasureOn_support hμ) R
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans hR)
  have hball_hi : μ (Metric.ball R.center (8 * R.sideLength)) ≤
      ENNReal.ofReal (C * (8 * R.sideLength) ^ n) :=
    hμ.upper_bound R.center_mem_set (by positivity) hR
  refine hsum_cubes.trans ((by gcongr : ENNReal.ofReal (2 * C_baupp) *
      μ (Metric.ball R.center (8 * R.sideLength)) ≤
    ENNReal.ofReal (2 * C_baupp) * ENNReal.ofReal (C * (8 * R.sideLength) ^ n)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hconst_id : (2 * C_baupp) * (C * (8 * R.sideLength) ^ n) =
      (2 * C_baupp * C ^ 2 * (8192 : ℝ) ^ n) * (C⁻¹ * (1 / 1024 : ℝ) ^ n * R.sideLength ^ n) := by
    calc (2 * C_baupp) * (C * (8 * R.sideLength) ^ n)
        = (2 * C_baupp) * (C ^ 2 * C⁻¹) *
            ((8192 : ℝ) * (1 / 1024 : ℝ)) ^ n * R.sideLength ^ n := by
          rw [mul_pow, show (8192 : ℝ) * (1 / 1024 : ℝ) = 8 by norm_num]
          field_simp [hC.ne']
      _ = (2 * C_baupp * C ^ 2 * (8192 : ℝ) ^ n) *
            (C⁻¹ * (1 / 1024 : ℝ) ^ n * R.sideLength ^ n) := by
          rw [mul_pow]; ring
  rw [hconst_id, ENNReal.ofReal_mul hC_car_nn]
  gcongr

end ContinuousToDyadicBAUPP

/-! ### 2. Ancestor-Bad Carleson Lifting -/

section AncestorBadCarleson

private lemma isCarlesonFamilyOn_ancestor_single {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support}
    {S : Set D.Cube} {C_car K_scale : ℝ}
    (hS : IsCarlesonFamilyOn D μ S C_car K_scale) (hK : 2 ≤ K_scale) (j : ℕ) :
    IsCarlesonFamilyOn D μ {Q : D.Cube | Q.ancestor j ∈ S}
      (C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (j * n)) (K_scale * (2 : ℝ) ^ j) := by
  have hC := hμ.pos_constant; obtain ⟨hC_car_nn, hS_bound⟩ := isCarlesonFamilyOn_iff.mp hS
  have hC_single_nn : 0 ≤ C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (j * n) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_car_nn (sq_nonneg C))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2048) n)) (pow_nonneg zero_le_two _)
  rw [isCarlesonFamilyOn_iff]
  refine ⟨hC_single_nn, fun R hR ↦ ?_⟩
  have hanc_len : (R.ancestor j).sideLength = R.sideLength * (2 : ℝ) ^ j := by
    simp [cube_sideLength_eq, twoScale_sub_nat]
  have hR_anc_scale :
      ENNReal.ofReal (K_scale * (R.ancestor j).sideLength) ≤ Metric.ediam μ.support := by
    rw [hanc_len, ← mul_assoc, mul_right_comm K_scale]; exact hR
  have hR_anc_two : ENNReal.ofReal (2 * (R.ancestor j).sideLength) ≤ Metric.ediam μ.support :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK
      (R.ancestor j).sideLength_nonneg)).trans hR_anc_scale
  have hR_two : ENNReal.ofReal (2 * R.sideLength) ≤ Metric.ediam μ.support := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hR_anc_two
    rw [hanc_len]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
    nlinarith [R.sideLength_pos]
  let A_j := {Q : D.Cube // Q.IsDescendantOf R ∧ Q.ancestor j ∈ S}
  let B_j := {P : D.Cube // P.IsDescendantOf (R.ancestor j) ∧ P ∈ S}
  let π : A_j → B_j := fun Q ↦
    ⟨Q.1.ancestor j, ⟨⟨Q.2.1.choose, by
      rw [Q.1.ancestor_add, show j + Q.2.1.choose = Q.2.1.choose + j from Nat.add_comm _ _,
        ← Q.1.ancestor_add, Q.2.1.choose_spec]⟩, Q.2.2⟩⟩
  have hfib : (∑' Q : A_j, μ Q.1.carrier) =
      ∑' P : B_j, ∑' Q : {Q : A_j // π Q = P}, μ Q.1.1.carrier := by
    rw [← (Equiv.sigmaFiberEquiv π).tsum_eq (fun Q ↦ μ Q.1.carrier), tsum_sigma']; rfl
  have hfiber_le : ∀ P : B_j, (∑' Q : {Q : A_j // π Q = P}, μ Q.1.1.carrier) ≤ μ P.1.carrier := by
    intro P
    let ι : {Q : A_j // π Q = P} →
        {Q' : D.Cube // Q'.IsDescendantOf P.1 ∧ Q'.level = P.1.level + j} :=
      fun Q ↦ ⟨Q.1.1, ⟨j, congrArg Subtype.val Q.2⟩, by
        have hlev : (Q.1.1.ancestor j).level = P.1.level :=
          congrArg (fun C' : D.Cube ↦ C'.level) (congrArg Subtype.val Q.2)
        simp only [DavidSemmesLattice.Cube.ancestor_level] at hlev; omega⟩
    have hι_inj : Function.Injective ι := fun a b h ↦ by
      have hval : a.1.1 = b.1.1 :=
        congrArg (fun (Q' : {Q' : D.Cube // Q'.IsDescendantOf P.1 ∧ Q'.level = P.1.level + j}) ↦
          Q'.1) h
      exact Subtype.ext (Subtype.ext hval)
    exact (tsum_comp_le_tsum_of_injective hι_inj
      (fun (Q' : {Q' : D.Cube // Q'.IsDescendantOf P.1 ∧ Q'.level = P.1.level + j}) ↦
        μ Q'.1.carrier)).trans_eq
      (P.1.sum_measure_descendants_level (isADRegularMeasureOn_support hμ) j)
  obtain ⟨hR_lo, _⟩ := D.measure_cube_bounds (isADRegularMeasureOn_support hμ) R hR_two
  obtain ⟨_, hR_anc_hi⟩ :=
    D.measure_cube_bounds (isADRegularMeasureOn_support hμ) (R.ancestor j) hR_anc_two
  have hanc_meas : μ (R.ancestor j).carrier ≤
      ENNReal.ofReal (C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (j * n)) * μ R.carrier := by
    refine hR_anc_hi.trans ?_
    rw [hanc_len, mul_pow, ← pow_mul]
    have hconst : C * (2 : ℝ) ^ n * (R.sideLength ^ n * (2 : ℝ) ^ (j * n)) =
        (C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (j * n)) *
          (C⁻¹ * (1 / 1024 : ℝ) ^ n * R.sideLength ^ n) := by
      calc C * (2 : ℝ) ^ n * (R.sideLength ^ n * (2 : ℝ) ^ (j * n))
          = (C ^ 2 * C⁻¹) * ((2048 : ℝ) * (1 / 1024 : ℝ)) ^ n *
              (2 : ℝ) ^ (j * n) * R.sideLength ^ n := by
            rw [show (2048 : ℝ) * (1 / 1024 : ℝ) = 2 by norm_num]; field_simp [hC.ne']
        _ = (C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (j * n)) *
              (C⁻¹ * (1 / 1024 : ℝ) ^ n * R.sideLength ^ n) := by rw [mul_pow]; ring
    rw [hconst, ENNReal.ofReal_mul (by positivity)]; gcongr
  calc (∑' Q : A_j, μ Q.1.carrier)
      = ∑' P : B_j, ∑' Q : {Q : A_j // π Q = P}, μ Q.1.1.carrier := hfib
    _ ≤ ∑' P : B_j, μ P.1.carrier := tsum_le_tsum hfiber_le
    _ ≤ ENNReal.ofReal C_car * μ (R.ancestor j).carrier := hS_bound (R.ancestor j) hR_anc_scale
    _ ≤ ENNReal.ofReal C_car *
          (ENNReal.ofReal (C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (j * n)) * μ R.carrier) := by gcongr
    _ = ENNReal.ofReal (C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (j * n)) * μ R.carrier := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_car_nn]; ring_nf

/-- Lifting a Carleson family $S$ up to scale ratio $K_{\mathrm{scale}} \ge 2$ to the $m$-step
ancestor-bad family $\{Q \in \mathcal{D} : \exists j \le m,\; Q^{(j)} \in S\}$ yields a Carleson
family at scale ratio $K_{\mathrm{scale}} \cdot 2^m$. -/
theorem isCarlesonFamilyOn_ancestorBad {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support}
    {S : Set D.Cube} {C_car K_scale : ℝ}
    (hS : IsCarlesonFamilyOn D μ S C_car K_scale) (hK : 2 ≤ K_scale) (m : ℕ) :
    IsCarlesonFamilyOn D μ {Q : D.Cube | ∃ j ≤ m, Q.ancestor j ∈ S}
      ((m + 1 : ℝ) * C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (m * n))
      (K_scale * (2 : ℝ) ^ m) := by
  have hC := hμ.pos_constant; have hC_car := (isCarlesonFamilyOn_iff.mp hS).1
  induction m with
  | zero =>
    rw [show {Q : D.Cube | ∃ j ≤ 0, Q.ancestor j ∈ S} = {Q : D.Cube | Q.ancestor 0 ∈ S} by
      ext Q; simp]
    simpa using isCarlesonFamilyOn_ancestor_single hμ hS hK 0
  | succ m ih =>
    have hset : {Q : D.Cube | ∃ j ≤ m + 1, Q.ancestor j ∈ S} =
        {Q : D.Cube | ∃ j ≤ m, Q.ancestor j ∈ S} ∪ {Q : D.Cube | Q.ancestor (m + 1) ∈ S} := by
      ext Q; simp only [Set.mem_ofPred_eq, mem_union]
      exact ⟨fun ⟨j, hj, hQj⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj)).imp
        (fun hlt ↦ ⟨j, Nat.le_of_lt_succ hlt, hQj⟩) (fun (heq : j = m + 1) ↦ heq ▸ hQj),
        fun h ↦ h.elim (fun ⟨j, hj, hQj⟩ ↦ ⟨j, Nat.le_succ_of_le hj, hQj⟩)
          (fun hm1 ↦ ⟨m + 1, le_rfl, hm1⟩)⟩
    rw [hset]
    have hK_mono : K_scale * (2 : ℝ) ^ m ≤ K_scale * (2 : ℝ) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.le_succ m)) (by linarith)
    refine ((ih.mono Subset.rfl le_rfl hK_mono).union
      (isCarlesonFamilyOn_ancestor_single hμ hS hK (m + 1))).mono Subset.rfl ?_ le_rfl
    have hpow_le : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ ((m + 1) * n) :=
      pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right n (Nat.le_succ m))
    have h_nonneg : 0 ≤ C_car * C ^ 2 * (2048 : ℝ) ^ n := by positivity
    calc (m + 1 : ℝ) * C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ (m * n) +
          C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ ((m + 1) * n)
        ≤ (m + 1 : ℝ) * C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ ((m + 1) * n) +
            C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ ((m + 1) * n) := by gcongr
      _ = ((↑(m + 1) : ℝ) + 1) * C_car * C ^ 2 * (2048 : ℝ) ^ n * (2 : ℝ) ^ ((m + 1) * n) := by
          push_cast; ring

/-- Continuous `HasBAUPP` implies that the $m$-step ancestor-bad family
`dyadicAncestorBadBAUPP n μ D m ε` is a Carleson family at scale ratio $8 \cdot 2^m$. -/
theorem hasBAUPP_implies_ancestorBad_carleson {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    (D : DavidSemmesLattice (n + 1) μ.support)
    (hbaupp : HasBAUPP n μ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_anc : ℝ, 0 ≤ C_anc ∧
      IsCarlesonFamilyOn D μ (dyadicAncestorBadBAUPP n μ D m ε) C_anc (8 * (2 : ℝ) ^ m) := by
  obtain ⟨C_car, _, hcar⟩ := hasBAUPP_implies_dyadicCarleson hμ D hbaupp hε
  have hlift := isCarlesonFamilyOn_ancestorBad hμ hcar (by norm_num : (2 : ℝ) ≤ 8) m
  have hset : {Q : D.Cube | ∃ j ≤ m, Q.ancestor j ∈ {Q | ¬ isDyadicBAUPP n μ Q ε}} =
      dyadicAncestorBadBAUPP n μ D m ε := by ext Q; simp
  rw [hset] at hlift
  exact ⟨_, (isCarlesonFamilyOn_iff.mp hlift).1, hlift⟩

end AncestorBadCarleson

/-! ### 3. Dyadic `BWGL` Carleson Implies Continuous `HasBWGL` -/

section DyadicToContinuousBWGL

private lemma exists_twoScale_bracket {u : ℝ} (hu : 0 < u) :
    ∃ k : ℤ, twoScale k ≤ u ∧ u < 2 * twoScale k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; let m : ℤ := ⌊Real.log u / Real.log 2⌋
  refine ⟨-m, ?_, ?_⟩
  · have hm_le : (m : ℝ) * Real.log 2 ≤ Real.log u := (le_div_iff₀ hlog2).mp (Int.floor_le _)
    calc twoScale (-m) = (2 : ℝ) ^ (m : ℝ) := by rw [twoScale_def, neg_neg, Real.rpow_intCast]
      _ = Real.exp (Real.log 2 * (m : ℝ)) := Real.rpow_def_of_pos zero_lt_two _
      _ ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr (by linarith)
      _ = u := Real.exp_log hu
  · have hlt_m : Real.log u < ((m : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
    calc u = Real.exp (Real.log u) := (Real.exp_log hu).symm
      _ < Real.exp (Real.log 2 * ((m : ℝ) + 1)) := Real.exp_lt_exp.mpr (by linarith)
      _ = (2 : ℝ) ^ ((m : ℝ) + 1) := (Real.rpow_def_of_pos zero_lt_two _).symm
      _ = (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add zero_lt_two _ _
      _ = 2 * twoScale (-m) := by
          rw [Real.rpow_intCast, Real.rpow_one, twoScale_def, neg_neg, mul_comm]

private lemma lintegral_inv_Ioo_le {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : b / a ≤ M) :
    ∫⁻ t in Set.Ioo a b, ENNReal.ofReal t⁻¹ ∂volume ≤ ENNReal.ofReal (Real.log M) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hint_on : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc a b) volume :=
    (ContinuousOn.intervalIntegrable_of_Icc hab fun t ht ↦
      (continuousAt_inv₀ (lt_of_lt_of_le ha ht.1).ne').continuousWithinAt).1
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc a b))] fun t : ℝ ↦ t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (ha.trans ht.1).le
  refine (lintegral_mono_set Set.Ioo_subset_Ioc_self).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos hb ha) hM)

private lemma not_isDyadicBWGL_of_not_isBWGLAt {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {k : ℤ} (hlev : Q.level = k - 1)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Q.carrier)
    {t : ℝ} (ht_lo : twoScale k ≤ t) (ht_hi : t < 2 * twoScale k)
    {ε : ℝ} (hε : 0 < ε) (hxt : ¬ IsBWGLAt n μ.support x t ε) :
    Q ∈ dyadicBadBWGL n μ D (min (ε / 8) (1 / 8)) := by
  rw [mem_dyadicBadBWGL_iff, isDyadicBWGL_iff, isBWGLAt_iff]
  rintro ⟨L, hL_ne, hL_dim, hL_ball, hL_err⟩; apply hxt; rw [isBWGLAt_iff]
  set δ : ℝ := min (ε / 8) (1 / 8)
  have ht_pos : 0 < t := lt_of_lt_of_le (twoScale_pos k) ht_lo
  have hQ_len : Q.sideLength = 2 * twoScale k := by
    rw [cube_sideLength_eq, hlev]; simpa [mul_comm] using twoScale_sub_nat k 1
  have hQ_pos : 0 < Q.sideLength := Q.sideLength_pos
  have hx_dist : dist x Q.center < twoScale k / 8 := by
    have h1 := Metric.mem_ball.mp (Q.carrier_subset_ball_div_sixteen hx); linarith
  have hball_sub : Metric.ball x t ⊆ Metric.ball Q.center (2 * Q.sideLength) := fun z hz ↦ by
    have hzx := Metric.mem_ball.mp hz; have htri := dist_triangle z x Q.center
    exact Metric.mem_ball.mpr (by linarith [twoScale_pos k])
  have hx_ballQ : x ∈ μ.support ∩ Metric.ball Q.center (2 * Q.sideLength) :=
    ⟨Q.carrier_subset_set hx, hball_sub (Metric.mem_ball_self ht_pos)⟩
  have hinf_lt : Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) < t := by
    rw [← planeFamilyUnion_singleton]
    have h1 := infDist_le_of_bilateralApproxError_le (by positivity) hL_ball hx_ballQ hL_err
    have h2 : δ * (2 * Q.sideLength) ≤ (1 / 8) * (4 * twoScale k) :=
      mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by norm_num)
    linarith [twoScale_pos k]
  obtain ⟨p, hpL, hxp⟩ :=
    (Metric.infDist_lt_iff (by simpa using hL_ball.mono Set.inter_subset_left)).mp hinf_lt
  refine ⟨L, hL_ne, hL_dim, ?_, ?_⟩
  · rw [planeFamilyUnion_singleton]; exact ⟨p, hpL, Metric.mem_ball.mpr (dist_comm x p ▸ hxp)⟩
  · refine bilateralApproxError_ball_le_of_subset ht_pos (by positivity) hball_sub
      ⟨x, hx_ballQ⟩ hL_ball hL_err ?_
    have hratio : (2 * Q.sideLength) / t ≤ 4 :=
      (div_le_iff₀ ht_pos).mpr (by linarith [twoScale_pos k])
    calc (2 * Q.sideLength) / t * δ ≤ 4 * (ε / 8) :=
          mul_le_mul hratio (min_le_left _ _) (le_min (by positivity) (by norm_num)) (by norm_num)
      _ = ε / 2 := by ring

private noncomputable def badBWGLBand {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  Q.carrier ×ˢ Set.Ico (Q.sideLength / 2) Q.sideLength

private lemma measurableSet_badBWGLBand {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) :
    MeasurableSet (badBWGLBand Q) :=
  Q.measurableSet_carrier.prod measurableSet_Ico

private lemma prod_lintegral_inv_badBWGLBand_le {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) :
    (∫⁻ z in badBWGLBand Q, ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume)) ≤ μ Q.carrier := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_adr hμ
  have hℓ : 0 < Q.sideLength := Q.sideLength_pos
  have hpt : ∀ z ∈ badBWGLBand Q, ENNReal.ofReal z.2⁻¹ ≤ ENNReal.ofReal (2 * Q.sideLength⁻¹) := by
    rintro ⟨_, t⟩ ⟨_, ht⟩
    refine ENNReal.ofReal_le_ofReal ?_
    calc t⁻¹ ≤ (Q.sideLength / 2)⁻¹ := inv_anti₀ (by positivity) ht.1
      _ = 2 * Q.sideLength⁻¹ := by field_simp [hℓ.ne']
  calc (∫⁻ z in badBWGLBand Q, ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume))
      ≤ ∫⁻ _ in badBWGLBand Q, ENNReal.ofReal (2 * Q.sideLength⁻¹) ∂(μ.prod volume) :=
        setLIntegral_mono' (measurableSet_badBWGLBand Q) hpt
    _ = ENNReal.ofReal (2 * Q.sideLength⁻¹) *
          (μ Q.carrier * ENNReal.ofReal (Q.sideLength / 2)) := by
        rw [setLIntegral_const, badBWGLBand, Measure.prod_prod, Real.volume_Ico,
          show Q.sideLength - Q.sideLength / 2 = Q.sideLength / 2 by ring]
    _ = (ENNReal.ofReal (2 * Q.sideLength⁻¹) * ENNReal.ofReal (Q.sideLength / 2)) *
          μ Q.carrier := by ring
    _ = μ Q.carrier := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show 2 * Q.sideLength⁻¹ * (Q.sideLength / 2) = 1 by field_simp [hℓ.ne'],
          ENNReal.ofReal_one, one_mul]

/-- Dyadic Carleson control on `dyadicBadBWGL n μ D δ` for every $\delta > 0$ implies the
continuous multi-scale `HasBWGL` condition. -/
theorem dyadicBWGLCarleson_implies_hasBWGL {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ) (hn : 1 ≤ n)
    (D : DavidSemmesLattice (n + 1) μ.support)
    (hcar : ∀ δ : ℝ, 0 < δ → ∃ C_car K_scale : ℝ,
      0 ≤ C_car ∧ 1 ≤ K_scale ∧
      IsCarlesonFamilyOn D μ (dyadicBadBWGL n μ D δ) C_car K_scale) :
    HasBWGL n μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_adr hμ
  have hC : 0 < C := hμ.pos_constant
  have hgrow := hμ.hasBallUpperGrowth (hμ.ediam_support_pos hn)
  rw [hasBWGL_iff]
  intro ε hε
  set δ : ℝ := min (ε / 8) (1 / 8)
  obtain ⟨C_car, K_scale, hC_car_nn, hK_ge_one, hcar_δ⟩ :=
    hcar δ (lt_min (by positivity) (by norm_num))
  have hK_pos : 0 < K_scale := lt_of_lt_of_le zero_lt_one hK_ge_one
  refine ⟨Real.log (4 * K_scale) + C_car * C ^ 2 * (8 : ℝ) ^ (n + 1) * (3 : ℝ) ^ n,
    add_nonneg (Real.log_nonneg (by linarith)) (by positivity), ?_⟩
  intro x₀ hx₀ r hr hr_diam
  obtain ⟨k₀, hk₀_le, hk₀_lt⟩ :=
    exists_twoScale_bracket (div_pos hr (by positivity : 0 < 2 * K_scale))
  have hk₀_pos := twoScale_pos k₀; have h2K_k₀_le : 2 * K_scale * twoScale k₀ ≤ r :=
    (le_div_iff₀' (by positivity : 0 < 2 * K_scale)).mp hk₀_le
  have hr_lt_4K_k₀ : r < 4 * K_scale * twoScale k₀ := by
    have h1 := (div_lt_iff₀' (by positivity : 0 < 2 * K_scale)).mp hk₀_lt; linarith
  have hk₀_lt_r : twoScale k₀ < r := by nlinarith
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ≥0∞ := fun x t ↦
    (@ite ℝ≥0∞ (IsBWGLAt n μ.support x t ε) (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹
  have hg_le_inv : ∀ x t, g x t ≤ ENNReal.ofReal t⁻¹ := fun x t ↦ by
    dsimp only [g]; split_ifs <;> simp
  have hsplit_inner : ∀ x, (∫⁻ t in Set.Ioo 0 r, g x t ∂volume) ≤
      (∫⁻ t in Set.Ioc 0 (twoScale k₀), g x t ∂volume) +
        (∫⁻ t in Set.Ioo (twoScale k₀) r, ENNReal.ofReal t⁻¹ ∂volume) := by
    intro x
    have hdisj : Disjoint (Set.Ioc 0 (twoScale k₀)) (Set.Ioo (twoScale k₀) r) :=
      Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ not_lt_of_ge ht₁.2 ht₂.1
    rw [← Set.Ioc_union_Ioo_eq_Ioo hk₀_pos.le hk₀_lt_r, lintegral_union measurableSet_Ioo hdisj]
    exact add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ hg_le_inv x t)
  have hlarge :
      (∫⁻ _ in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (twoScale k₀) r, ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤
      ENNReal.ofReal (Real.log (4 * K_scale)) * μ (Metric.ball x₀ r) := by
    rw [setLIntegral_const]
    have hint_inv := lintegral_inv_Ioo_le hk₀_pos hk₀_lt_r.le
      ((div_le_iff₀ hk₀_pos).mpr hr_lt_4K_k₀.le)
    exact mul_le_mul' hint_inv (measure_mono Set.inter_subset_right)
  have hN₀_fin : (D.net (k₀ - 1) ∩ Metric.ball x₀ (2 * r)).Finite :=
    D.finite_net_inter_ball (k₀ - 1) x₀ (2 * r)
  let F₀ : Finset (EuclideanSpace ℝ (Fin (n + 1))) := hN₀_fin.toFinset
  have hF₀_mem : ∀ p, p ∈ F₀ ↔ p ∈ D.net (k₀ - 1) ∧ p ∈ Metric.ball x₀ (2 * r) :=
    fun p ↦ hN₀_fin.mem_toFinset
  let R_of : {p // p ∈ F₀} → D.Cube := fun p ↦ ⟨k₀ - 1, ⟨p.1, (hF₀_mem p.1).mp p.2 |>.1⟩⟩
  let S_of : {p // p ∈ F₀} → Type _ :=
    fun p ↦ {Q' : D.Cube // Q'.IsDescendantOf (R_of p) ∧ Q' ∈ dyadicBadBWGL n μ D δ}
  let B_bad : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
    ⋃ (p : {p // p ∈ F₀}) (Q' : S_of p), badBWGLBand Q'.1
  have hB_bad_meas : MeasurableSet B_bad :=
    MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun Q' ↦ measurableSet_badBWGLBand Q'.1
  have hcover : ∀ z ∈ (μ.support ∩ Metric.ball x₀ r) ×ˢ Set.Ioc 0 (twoScale k₀),
      g z.1 z.2 ≤ B_bad.indicator (fun w ↦ ENNReal.ofReal w.2⁻¹) z := by
    rintro ⟨x, t⟩ ⟨⟨hxS, hxB⟩, ⟨ht_pos, ht_le⟩⟩
    by_cases hbwgl : IsBWGLAt n μ.support x t ε
    · dsimp only [g]
      rw [(@ite_eq_left_iff ℝ≥0∞ (IsBWGLAt n μ.support x t ε) (Classical.propDecidable _) 0 1).mpr
        (fun h ↦ (h hbwgl).elim), zero_mul]; exact bot_le
    · obtain ⟨k, hk_le, hk_lt⟩ := exists_twoScale_bracket ht_pos
      have hk_ge_k₀ : k₀ ≤ k := by by_contra! hlt; linarith [twoScale_strictAnti hlt]
      have hx_cov : x ∈ ⋃ y ∈ D.net k, D.cube k y := by rwa [D.iUnion_cube_eq k]
      obtain ⟨y, hy_net, hxy⟩ := Set.mem_iUnion₂.mp hx_cov
      let Q : D.Cube := ⟨k, ⟨y, hy_net⟩⟩
      let Q' : D.Cube := Q.ancestor 1
      have hQ'_bad : Q' ∈ dyadicBadBWGL n μ D δ :=
        not_isDyadicBWGL_of_not_isBWGLAt rfl (Q.carrier_subset_ancestor 1 hxy) hk_le hk_lt hε hbwgl
      let j_anc : ℕ := ((k - 1) - (k₀ - 1)).toNat
      have hj_anc : (k₀ - 1) + (j_anc : ℤ) = k - 1 := by dsimp only [j_anc]; omega
      let R : D.Cube := Q'.ancestor j_anc
      have hR_lev : R.level = k₀ - 1 := by
        change ((Q.ancestor 1).ancestor j_anc).level = k₀ - 1
        rw [DavidSemmesLattice.Cube.ancestor_level, DavidSemmesLattice.Cube.ancestor_level]
        change k - 1 - j_anc = k₀ - 1; omega
      have hR_len : R.sideLength = 2 * twoScale k₀ := by
        rw [cube_sideLength_eq, hR_lev]; simpa [mul_comm] using twoScale_sub_nat k₀ 1
      have hxR : x ∈ R.carrier :=
        Q'.carrier_subset_ancestor j_anc (Q.carrier_subset_ancestor 1 hxy)
      have hRc_ball : R.center ∈ Metric.ball x₀ (2 * r) := by
        have hxRc := Metric.mem_ball.mp (R.carrier_subset_ball_div_sixteen hxR)
        have hxx₀ := Metric.mem_ball.mp hxB
        have htri := dist_triangle R.center x x₀; rw [dist_comm R.center x] at htri
        exact Metric.mem_ball.mpr (by nlinarith)
      let p : {p // p ∈ F₀} :=
        ⟨R.center, (hF₀_mem R.center).mpr ⟨hR_lev ▸ R.center_mem, hRc_ball⟩⟩
      have hQ'_desc : Q'.IsDescendantOf (R_of p) :=
        (DavidSemmesLattice.Cube.ext hR_lev rfl : R = R_of p) ▸ ⟨j_anc, rfl⟩
      have hQ'_len : Q'.sideLength = 2 * twoScale k := by
        rw [cube_sideLength_eq, Q.ancestor_level]
        change twoScale (k - 1) = 2 * twoScale k; simpa [mul_comm] using twoScale_sub_nat k 1
      have hmem_B : (x, t) ∈ B_bad :=
        Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨⟨Q', hQ'_desc, hQ'_bad⟩,
          ⟨Q.carrier_subset_ancestor 1 hxy,
            ⟨by rw [hQ'_len]; linarith, by rw [hQ'_len]; exact hk_lt⟩⟩⟩⟩
      rw [Set.indicator_of_mem hmem_B]; exact hg_le_inv x t
  have hsmall_prod :
      (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioc 0 (twoScale k₀), g x t ∂volume ∂μ) ≤
      ∫⁻ z in B_bad, ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume) := by
    rw [← lintegral_indicator (hμ.isClosed_support.measurableSet.inter measurableSet_ball)]
    have hpt_outer : ∀ x, (μ.support ∩ Metric.ball x₀ r).indicator
        (fun x ↦ ∫⁻ t in Set.Ioc 0 (twoScale k₀), g x t ∂volume) x ≤
        ∫⁻ t, B_bad.indicator (fun w ↦ ENNReal.ofReal w.2⁻¹) (x, t) ∂volume := by
      intro x
      by_cases hx : x ∈ μ.support ∩ Metric.ball x₀ r
      · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Set.Ioc 0 (twoScale k₀)
        · rw [Set.indicator_of_mem ht]; exact hcover (x, t) ⟨hx, ht⟩
        · rw [Set.indicator_of_notMem ht]; exact bot_le
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    calc (∫⁻ x, (μ.support ∩ Metric.ball x₀ r).indicator
            (fun x ↦ ∫⁻ t in Set.Ioc 0 (twoScale k₀), g x t ∂volume) x ∂μ)
        ≤ ∫⁻ x, ∫⁻ t, B_bad.indicator (fun w ↦ ENNReal.ofReal w.2⁻¹) (x, t) ∂volume ∂μ :=
          lintegral_mono hpt_outer
      _ = ∫⁻ z in B_bad, ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume) := by
          rw [← lintegral_prod (B_bad.indicator (fun w ↦ ENNReal.ofReal w.2⁻¹))
            ((ENNReal.measurable_ofReal.comp
              (measurable_inv.comp measurable_snd)).indicator hB_bad_meas).aemeasurable,
            lintegral_indicator hB_bad_meas]
  have hsmall_cubes :
      (∫⁻ z in B_bad, ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume)) ≤
      ENNReal.ofReal C_car * ∑ p ∈ F₀, μ (D.cube (k₀ - 1) p) := by
    calc (∫⁻ z in B_bad, ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume))
        ≤ ∑' p : {p // p ∈ F₀},
            ∫⁻ z in (⋃ Q' : S_of p, badBWGLBand Q'.1), ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' p : {p // p ∈ F₀},
            ∑' Q' : S_of p, ∫⁻ z in badBWGLBand Q'.1, ENNReal.ofReal z.2⁻¹ ∂(μ.prod volume) :=
          tsum_le_tsum fun p ↦ lintegral_iUnion_le _ _
      _ ≤ ∑' p : {p // p ∈ F₀}, ∑' Q' : S_of p, μ Q'.1.carrier :=
          tsum_le_tsum fun p ↦ tsum_le_tsum fun Q' ↦ prod_lintegral_inv_badBWGLBand_le hμ Q'.1
      _ ≤ ∑' p : {p // p ∈ F₀}, ENNReal.ofReal C_car * μ (R_of p).carrier := by
          refine tsum_le_tsum fun p ↦ (isCarlesonFamilyOn_iff.mp hcar_δ).2 (R_of p) ?_
          have hlen : (R_of p).sideLength = 2 * twoScale k₀ := by
            change twoScale (k₀ - 1) = 2 * twoScale k₀; simpa [mul_comm] using twoScale_sub_nat k₀ 1
          rw [hlen, ← mul_assoc, mul_comm K_scale 2]
          exact (ENNReal.ofReal_le_ofReal h2K_k₀_le).trans hr_diam
      _ = ENNReal.ofReal C_car * ∑ p ∈ F₀, μ (D.cube (k₀ - 1) p) := by
          rw [ENNReal.tsum_mul_left, tsum_fintype]
          change ENNReal.ofReal C_car * ∑ b : {p // p ∈ F₀}, μ (D.cube (k₀ - 1) b.1) = _
          rw [Finset.sum_coe_sort F₀ (fun p ↦ μ (D.cube (k₀ - 1) p))]
  have hF₀_pack : ∑ p ∈ F₀, μ (D.cube (k₀ - 1) p) ≤
      ENNReal.ofReal (C ^ 2 * (8 : ℝ) ^ (n + 1) * (3 : ℝ) ^ n) * μ (Metric.ball x₀ r) := by
    have hdisj : (↑F₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))).Pairwise
        (Function.onFun (AEDisjoint μ) (fun p ↦ D.cube (k₀ - 1) p)) := fun p₁ hp₁ p₂ hp₂ hne ↦
      DavidSemmesLattice.Cube.measure_inter_eq_zero (isADRegularMeasureOn_support hμ)
        (Q₁ := ⟨k₀ - 1, ⟨p₁, (hF₀_mem p₁).mp hp₁ |>.1⟩⟩)
        (Q₂ := ⟨k₀ - 1, ⟨p₂, (hF₀_mem p₂).mp hp₂ |>.1⟩⟩) rfl
        (fun h ↦ hne (congrArg DavidSemmesLattice.Cube.center h))
    have hunion_sub : (⋃ p ∈ F₀, D.cube (k₀ - 1) p) ⊆ Metric.ball x₀ (3 * r) :=
      Set.iUnion₂_subset fun p hp z hz ↦ by
        have hp_ball := Metric.mem_ball.mp ((hF₀_mem p).mp hp).2
        have hzp := Metric.mem_ball.mp (D.cube_subset_ball (k₀ - 1) p hz)
        have hts : twoScale (k₀ - 1) = 2 * twoScale k₀ := by
          simpa [mul_comm] using twoScale_sub_nat k₀ 1
        have htri := dist_triangle z p x₀
        exact Metric.mem_ball.mpr (by nlinarith)
    have hball_3r : μ (Metric.ball x₀ (3 * r)) ≤
        ENNReal.ofReal (C ^ 2 * (8 : ℝ) ^ (n + 1) * (3 : ℝ) ^ n) * μ (Metric.ball x₀ r) := by
      refine (hgrow.measure_ball_le x₀ (by positivity)).trans ?_
      have hconst : (8 : ℝ) ^ (n + 1) * C * (3 * r) ^ n =
          (C ^ 2 * (8 : ℝ) ^ (n + 1) * (3 : ℝ) ^ n) * (C⁻¹ * r ^ n) := by
        rw [mul_pow]; field_simp [hC.ne']
      rw [hconst, ENNReal.ofReal_mul (by positivity)]
      gcongr; exact hμ.lower_bound hx₀ hr hr_diam
    calc ∑ p ∈ F₀, μ (D.cube (k₀ - 1) p)
        = μ (⋃ p ∈ F₀, D.cube (k₀ - 1) p) :=
          (measure_biUnion_finset₀ hdisj
            (fun p _ ↦ (D.measurableSet_cube (k₀ - 1) p).nullMeasurableSet)).symm
      _ ≤ μ (Metric.ball x₀ (3 * r)) := measure_mono hunion_sub
      _ ≤ ENNReal.ofReal (C ^ 2 * (8 : ℝ) ^ (n + 1) * (3 : ℝ) ^ n) * μ (Metric.ball x₀ r) :=
          hball_3r
  have hsmall_tot :
      (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioc 0 (twoScale k₀), g x t ∂volume ∂μ) ≤
      ENNReal.ofReal (C_car * C ^ 2 * (8 : ℝ) ^ (n + 1) * (3 : ℝ) ^ n) * μ (Metric.ball x₀ r) := by
    refine hsmall_prod.trans (hsmall_cubes.trans ((by gcongr : ENNReal.ofReal C_car *
        ∑ p ∈ F₀, μ (D.cube (k₀ - 1) p) ≤ ENNReal.ofReal C_car *
        (ENNReal.ofReal (C ^ 2 * (8 : ℝ) ^ (n + 1) * (3 : ℝ) ^ n) *
          μ (Metric.ball x₀ r))).trans ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC_car_nn]; ring_nf; exact le_rfl
  refine ((lintegral_mono hsplit_inner).trans
    (lintegral_add_right' _ aemeasurable_const).le).trans
    ((add_le_add hsmall_tot hlarge).trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (Real.log_nonneg (by linarith)), add_comm]

end DyadicToContinuousBWGL

end Papers.arxiv_2509_26547
