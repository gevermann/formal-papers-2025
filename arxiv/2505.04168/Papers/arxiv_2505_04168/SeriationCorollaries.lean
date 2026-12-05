module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04168.FiniteReadsAS
public import Papers.arxiv_2505_04168.NonlocalExtensions
public import Papers.arxiv_2505_04168.Seriation
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Discrete-to-Continuum Seriation and Hausdorff Range Corollaries

Section 1 (`main.tex:155-194`) and Section 4.1 (`main.tex:1005-1023`):
1. Hausdorff-distance bounds on curve ranges and `W₂`-pushforward bridge identities.
2. Discrete-to-continuum seriation corollaries (double subsequence for both `ppcDiscrete` and
   `ppcNonlocal`, plus subsequence-free Hausdorff range convergence).
-/

public section

namespace Papers.arxiv_2505_04168

open Filter Function MeasureTheory ProbabilityTheory Set Topology TauCeti
open TauCeti.Probability (empiricalMeasureOfFintype)
open scoped ENNReal NNReal Topology unitInterval

section HausdorffAndBridge

/-- Hausdorff distance between ranges of continuous curves is at most their uniform `dist`. -/
theorem hausdorffDist_range_le_dist {X : Type*} [PseudoMetricSpace X] (γ₁ γ₂ : C(I, X)) :
    Metric.hausdorffDist (Set.range γ₁) (Set.range γ₂) ≤ dist γ₁ γ₂ := by
  refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨γ₂ t, Set.mem_range_self t, ContinuousMap.dist_apply_le_dist t⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨γ₁ t, Set.mem_range_self t, ?_⟩
    rw [dist_comm]
    exact ContinuousMap.dist_apply_le_dist t

/-- Extended Hausdorff distance between ranges of curves in a compact space is finite. -/
theorem hausdorffEDist_range_ne_top {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (γ₁ γ₂ : C(I, X)) : Metric.hausdorffEDist (Set.range γ₁) (Set.range γ₂) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty γ₁) (Set.range_nonempty γ₂)
    (isCompact_univ.isBounded.subset (Set.subset_univ _))
    (isCompact_univ.isBounded.subset (Set.subset_univ _))

/-- `curveDistribution ρ` equals `curvePushforward ρ` in
`ProbabilityMeasure (WassersteinSpace 2 V)`. -/
theorem curveDistribution_eq_curvePushforward {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (ρ : C(I, WassersteinSpace 2 V)) :
    let _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
    curveDistribution ρ = curvePushforward ρ := by
  intro _
  apply ProbabilityMeasure.toMeasure_injective
  rw [curveDistribution_toMeasure, coe_curvePushforward]

/-- Pulling back a `ProbabilityMeasure` along `hW.symm` after pushing forward along `hW` recovers
the original measure. -/
theorem map_homeomorphProbabilityMeasure_symm_map {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (Λ : ProbabilityMeasure (WassersteinSpace 2 V)) :
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    (Λ.map hW).map hW.symm = Λ := by
  intro hW
  have _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
  apply ProbabilityMeasure.toMeasure_injective
  change ((Λ.map hW : ProbabilityMeasure (ProbabilityMeasure V)) : Measure _).map hW.symm =
    (Λ : Measure (WassersteinSpace 2 V))
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hW.symm.continuous.measurable
    hW.continuous.measurable]
  simp [Function.comp_def]

/-- Lifting the doubly empirical measure back along `(homeomorphProbabilityMeasureOfCompact 2 V)`
produces the empirical measure of `W₂`-embedded within-batch empirical distributions
(`main.tex:159-161`). -/
theorem map_symm_doublyEmp_eq {V Ω : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V]
    [BorelSpace V] {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    (doublyEmp hM X N ω).map hW.symm =
      empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (batchEmp hM X N n ω)) := by
  intro hW _
  have _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
  rw [doublyEmp_of_pos hM X hN ω,
    TauCeti.Probability.map_empiricalMeasureOfFintype hW.symm.continuous.measurable]
  rfl

/-- Exact `W₂` discrete objective formula on the lifted doubly empirical measure (`main.tex:165`).
-/
theorem ppcDiscrete_map_symm_doublyEmp {V Ω : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (X : (N : ℕ) → Fin N → Fin (M N) → Ω → V) {N : ℕ} (hN : 0 < N) (ω : Ω) (β : ℝ)
    {K : ℕ} (knots : Fin (K + 1) → WassersteinSpace 2 V) :
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    ppcDiscrete ((doublyEmp hM X N ω).map hW.symm) β knots =
      (N : ℝ)⁻¹ * ∑ k : Fin (K + 1),
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦
          voronoiIndex knots (hW.symm (batchEmp hM X N n ω)) = k),
          dist (hW.symm (batchEmp hM X N n ω)) (knots k) ^ 2 + β * discreteLen knots := by
  intro hW
  have _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [map_symm_doublyEmp_eq hM X hN ω, ppcDiscrete_empirical_eq_voronoi_sum, Fintype.card_fin]

/-- Lifting the noisy three-level empirical measure back along
`homeomorphProbabilityMeasureOfCompact 2 V` produces the empirical measure of `W₂`-embedded noisy
batch distributions (`main.tex:188-193`). -/
theorem map_symm_noisyEmp_eq {V Ω : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V]
    [BorelSpace V] {M : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (Y : (N : ℕ) → Fin N → Fin (M N) → Ω → V) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    let hW := WassersteinCompact.homeomorphProbabilityMeasureOfCompact 2 V ENNReal.ofNat_ne_top
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    (noisyEmp hM Y N ω).map hW.symm =
      empiricalMeasureOfFintype (fun n : Fin N ↦ hW.symm (batchEmp hM Y N n ω)) := by
  intro hW _
  have _ : BorelSpace (WassersteinSpace 2 V) := borelSpace_wassersteinSpace ENNReal.ofNat_ne_top
  rw [noisyEmp_of_pos hM Y hN ω,
    TauCeti.Probability.map_empiricalMeasureOfFintype hW.symm.continuous.measurable]
  rfl

end HausdorffAndBridge

section SeriationCorollaries

private lemma seriation_from_discrete_subseq {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {β : ℕ → ℝ} (hβ_pos : ∀ j, 0 < β j) (hβ_lim : Tendsto β atTop (𝓝 0))
    {γ_disc : ℕ → ℕ → C(I, X)}
    (hstep : ∀ j, ∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ HasConstSpeed γ₀ ∧
      Tendsto (γ_disc j ∘ φ) atTop (𝓝 γ₀) ∧ IsPPCMinimizer (curvePushforward ρ) (β j) γ₀ ∧
      Tendsto (fun k ↦ curveLen (γ_disc j (φ k))) atTop (𝓝 (curveLen γ₀))) :
    ∃ (φ_disc : ℕ → ℕ → ℕ) (γ_beta : ℕ → C(I, X)) (ψ_beta : ℕ → ℕ) (γ_star : C(I, X)),
      (∀ j, StrictMono (φ_disc j)) ∧
      (∀ j, HasConstSpeed (γ_beta j) ∧ IsPPCMinimizer (curvePushforward ρ) (β j) (γ_beta j) ∧
        Tendsto (γ_disc j ∘ φ_disc j) atTop (𝓝 (γ_beta j)) ∧
        Tendsto (fun k ↦ curveLen (γ_disc j (φ_disc j k))) atTop (𝓝 (curveLen (γ_beta j)))) ∧
      StrictMono ψ_beta ∧ Tendsto (γ_beta ∘ ψ_beta) atTop (𝓝 γ_star) ∧ HasConstSpeed γ_star ∧
      (γ_star = constSpeedReparam ρ ∨ γ_star = reverseCurve (constSpeedReparam ρ)) ∧
      (∃ ψ : C(I, I), Bijective ψ ∧ (StrictMono ψ ∨ StrictAnti ψ) ∧ γ_star = ρ.comp ψ) ∧
      (∃ χ : C(I, I), Bijective χ ∧ IsACCurve χ ∧ (StrictMono χ ∨ StrictAnti χ) ∧
        ρ = γ_star.comp χ) := by
  choose φ_disc γ_beta hφ hcs hlim hmin hlen using hstep
  obtain ⟨ψ_beta, γ_star, hψ, hlim_star, hcs_star, _, hforms, hψ_rep, hχ_rep⟩ :=
    seriation_consistency_subseq hρ hρ_inj hβ_pos hβ_lim hmin hcs
  exact ⟨φ_disc, γ_beta, ψ_beta, γ_star, hφ, fun j ↦ ⟨hcs j, hmin j, hlim j, hlen j⟩,
    hψ, hlim_star, hcs_star, hforms, hψ_rep, hχ_rep⟩

/-- Discrete-to-continuum seriation consistency (`sec:seriation` Corollary, `main.tex:1005-1017`):
passing to a subsequence as `N, K → ∞` and then to a subsequence as `β → 0`, piecewise-geodesic
interpolants of `ppcDiscrete` minimizers converge uniformly to an order-preserving or
order-reversing constant-speed reparametrization of `ρ`. -/
theorem discrete_to_continuum_seriation {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [BorelSpace X]
    {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {Λ : ℕ → ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 (curvePushforward ρ)))
    {β : ℕ → ℝ} (hβ_pos : ∀ j, 0 < β j) (hβ_lim : Tendsto β atTop (𝓝 0))
    {N M : ℕ → ℕ → ℕ} (hN : ∀ j, Tendsto (N j) atTop atTop)
    (hM : ∀ j, Tendsto (M j) atTop atTop) {knots_star : ∀ j m, Fin (M j m + 1) → X}
    (hmin : ∀ j m, IsMinOn (ppcDiscrete (Λ (N j m)) (β j)) Set.univ (knots_star j m)) :
    ∃ (φ_disc : ℕ → ℕ → ℕ) (γ_beta : ℕ → C(I, X)) (ψ_beta : ℕ → ℕ) (γ_star : C(I, X)),
      (∀ j, StrictMono (φ_disc j)) ∧
      (∀ j, HasConstSpeed (γ_beta j) ∧ IsPPCMinimizer (curvePushforward ρ) (β j) (γ_beta j) ∧
        Tendsto ((fun m ↦ piecewiseGeodesicConstSpeed (knots_star j m)) ∘ φ_disc j) atTop
          (𝓝 (γ_beta j)) ∧
        Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star j (φ_disc j k))))
          atTop (𝓝 (curveLen (γ_beta j)))) ∧
      StrictMono ψ_beta ∧ Tendsto (γ_beta ∘ ψ_beta) atTop (𝓝 γ_star) ∧ HasConstSpeed γ_star ∧
      (γ_star = constSpeedReparam ρ ∨ γ_star = reverseCurve (constSpeedReparam ρ)) ∧
      (∃ ψ : C(I, I), Bijective ψ ∧ (StrictMono ψ ∨ StrictAnti ψ) ∧ γ_star = ρ.comp ψ) ∧
      (∃ χ : C(I, I), Bijective χ ∧ IsACCurve χ ∧ (StrictMono χ ∨ StrictAnti χ) ∧
        ρ = γ_star.comp χ) :=
  seriation_from_discrete_subseq hρ hρ_inj hβ_pos hβ_lim
    (fun j ↦ (discrete_to_continuum_seq hΛ (hβ_pos j) (hN j) (hM j) (hmin j)).1)

/-- Nonlocal discrete-to-continuum seriation consistency (`main.tex:1019`): same double
subsequential uniform convergence for minimizers of `ppcNonlocal`. -/
theorem discrete_nonlocal_to_continuum_seriation {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [BorelSpace X]
    {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {Λ : ℕ → ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 (curvePushforward ρ)))
    {β : ℕ → ℝ} (hβ_pos : ∀ j, 0 < β j) (hβ_lim : Tendsto β atTop (𝓝 0))
    {w : ℝ → ℝ} (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0)
    (hw_supp : ∀ t ∉ Icc (0 : ℝ) 1, w t = 0)
    {N M : ℕ → ℕ → ℕ} (hN : ∀ j, Tendsto (N j) atTop atTop)
    (hM : ∀ j, Tendsto (M j) atTop atTop) {h : ∀ j m, Fin (M j m + 1) → ℝ}
    (hh_pos : ∀ j m i, 0 < h j m i) {hbar : ℕ → ℕ → ℝ} (hh_le : ∀ j m i, h j m i ≤ hbar j m)
    (hhbar_tend : ∀ j, Tendsto (hbar j) atTop (𝓝 0))
    {knots_star : ∀ j m, Fin (M j m + 1) → X}
    (hmin : ∀ j m, IsMinOn (ppcNonlocal (Λ (N j m)) (β j) w (h j m)) Set.univ (knots_star j m)) :
    ∃ (φ_disc : ℕ → ℕ → ℕ) (γ_beta : ℕ → C(I, X)) (ψ_beta : ℕ → ℕ) (γ_star : C(I, X)),
      (∀ j, StrictMono (φ_disc j)) ∧
      (∀ j, HasConstSpeed (γ_beta j) ∧ IsPPCMinimizer (curvePushforward ρ) (β j) (γ_beta j) ∧
        Tendsto ((fun m ↦ piecewiseGeodesicConstSpeed (knots_star j m)) ∘ φ_disc j) atTop
          (𝓝 (γ_beta j)) ∧
        Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star j (φ_disc j k))))
          atTop (𝓝 (curveLen (γ_beta j)))) ∧
      StrictMono ψ_beta ∧ Tendsto (γ_beta ∘ ψ_beta) atTop (𝓝 γ_star) ∧ HasConstSpeed γ_star ∧
      (γ_star = constSpeedReparam ρ ∨ γ_star = reverseCurve (constSpeedReparam ρ)) ∧
      (∃ ψ : C(I, I), Bijective ψ ∧ (StrictMono ψ ∨ StrictAnti ψ) ∧ γ_star = ρ.comp ψ) ∧
      (∃ χ : C(I, I), Bijective χ ∧ IsACCurve χ ∧ (StrictMono χ ∨ StrictAnti χ) ∧
        ρ = γ_star.comp χ) :=
  seriation_from_discrete_subseq hρ hρ_inj hβ_pos hβ_lim
    (fun j ↦ (discrete_nonlocal_to_continuum (hΛ.comp (hN j)) (hβ_pos j) hw_nonneg hw_zero hw_supp
      (hM j) (hh_pos j) (hh_le j) (hhbar_tend j) (hmin j)).1)

/-- Subsequence-free Hausdorff range convergence for continuum principal curve minimizers as
`β → 0` (holding without `HasConstSpeed` via `constSpeedReparam`). -/
theorem hausdorffDist_seriation_consistency {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ > 0, ∀ β, 0 < β → β < β₀ → ∀ γ : C(I, X),
      IsPPCMinimizer (curvePushforward ρ) β γ →
      Metric.hausdorffDist (Set.range γ) (Set.range ρ) < ε := by
  by_contra! hnot
  have hex : ∀ j : ℕ, ∃ β : ℝ, 0 < β ∧ β < 1 / ((j : ℝ) + 1) ∧ ∃ γ : C(I, X),
      IsPPCMinimizer (curvePushforward ρ) β γ ∧
      ε ≤ Metric.hausdorffDist (Set.range γ) (Set.range ρ) :=
    fun j ↦ hnot (1 / ((j : ℝ) + 1)) (by positivity)
  choose β hβ0 hβ_lt γ_raw hmin_raw hdist_raw using hex
  let γ_cs : ℕ → C(I, X) := fun j ↦ constSpeedReparam (γ_raw j)
  have hcs : ∀ j, HasConstSpeed (γ_cs j) :=
    fun j ↦ constSpeedReparam_hasConstSpeed ((isPPCMinimizer_iff _ _ _).mp (hmin_raw j)).1
  have hmin : ∀ j, IsPPCMinimizer (curvePushforward ρ) (β j) (γ_cs j) := fun j ↦ by
    rw [isPPCMinimizer_iff]
    refine ⟨(hcs j).isACCurve, fun η hη ↦ ?_⟩
    rw [ppc_constSpeedReparam _ _ ((isPPCMinimizer_iff _ _ _).mp (hmin_raw j)).1]
    exact ((isPPCMinimizer_iff _ _ _).mp (hmin_raw j)).2 η hη
  have hβ_lim : Tendsto β atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j ↦ (hβ0 j).le) (fun j ↦ (hβ_lt j).le)
  obtain ⟨φ, γ_star, _, hlim, _, _, hforms, _, _⟩ :=
    seriation_consistency_subseq hρ hρ_inj hβ0 hβ_lim hmin hcs
  have hrange_star : Set.range γ_star = Set.range ρ := by
    rcases hforms with rfl | rfl
    · exact constSpeedReparam_range hρ
    · rw [range_reverseCurve, constSpeedReparam_range hρ]
  obtain ⟨k, hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
  have hle : Metric.hausdorffDist (Set.range (γ_raw (φ k))) (Set.range ρ) < ε := by
    rw [← constSpeedReparam_range ((isPPCMinimizer_iff _ _ _).mp (hmin_raw (φ k))).1,
      ← hrange_star]
    exact (hausdorffDist_range_le_dist (γ_cs (φ k)) γ_star).trans_lt (hk k le_rfl)
  exact (hdist_raw (φ k)).not_gt hle

private lemma hausdorffDist_seriation_from_discrete {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ γ₀ : C(I, X)} {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) (hγ₀_min : IsPPCMinimizer (curvePushforward ρ) β γ₀)
    (h_cont_bound : ∀ γ : C(I, X), IsPPCMinimizer (curvePushforward ρ) β γ →
      Metric.hausdorffDist (Set.range γ) (Set.range ρ) < ε / 2)
    {seq : ℕ → C(I, X)} (hlim : Tendsto seq atTop (𝓝 γ₀)) :
    ∃ k, Metric.hausdorffDist (Set.range (seq k)) (Set.range ρ) < ε := by
  have _ := hβ
  have hhalf := h_cont_bound γ₀ hγ₀_min
  obtain ⟨k, hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  have h1 : Metric.hausdorffDist (Set.range (seq k)) (Set.range γ₀) < ε / 2 :=
    (hausdorffDist_range_le_dist (seq k) γ₀).trans_lt (hk k le_rfl)
  have htri := Metric.hausdorffDist_triangle (s := Set.range (seq k)) (t := Set.range γ₀)
    (u := Set.range ρ) (hausdorffEDist_range_ne_top (seq k) γ₀)
  exact ⟨k, htri.trans_lt (by linarith)⟩

/-- Subsequence-free Hausdorff range convergence for `ppcDiscrete` minimizers
(`main.tex:1019`): for `ε > 0`, there is `β₀ > 0` such that for any `0 < β < β₀`, all
sufficiently large `n` and `K` satisfy `hausdorffDist (Set.range (piecewiseGeodesicConstSpeed
knots)) (Set.range ρ) < ε` for every minimizer `knots` of `ppcDiscrete (Λ n) β`. -/
theorem hausdorffDist_discrete_to_continuum_seriation {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [BorelSpace X]
    {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {Λ : ℕ → ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 (curvePushforward ρ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ > 0, ∀ β, 0 < β → β < β₀ → ∃ N₀ K₀ : ℕ, ∀ n ≥ N₀, ∀ K ≥ K₀,
      ∀ knots : Fin (K + 1) → X, IsMinOn (ppcDiscrete (Λ n) β) Set.univ knots →
      Metric.hausdorffDist (Set.range (piecewiseGeodesicConstSpeed knots)) (Set.range ρ) < ε := by
  obtain ⟨β₀, hβ₀, hcont⟩ := hausdorffDist_seriation_consistency hρ hρ_inj (half_pos hε)
  refine ⟨β₀, hβ₀, fun β hβ hβ_lt ↦ ?_⟩
  by_contra! hnot
  have hex : ∀ m : ℕ, ∃ n ≥ m, ∃ K ≥ m, ∃ knots : Fin (K + 1) → X,
      IsMinOn (ppcDiscrete (Λ n) β) Set.univ knots ∧
      ε ≤ Metric.hausdorffDist (Set.range (piecewiseGeodesicConstSpeed knots)) (Set.range ρ) :=
    fun m ↦ hnot m m
  choose N_seq hN_ge K_seq hK_ge knots_seq hmin hdist using hex
  have hN_top : Tendsto N_seq atTop atTop :=
    tendsto_atTop_mono hN_ge tendsto_id
  have hK_top : Tendsto K_seq atTop atTop :=
    tendsto_atTop_mono hK_ge tendsto_id
  obtain ⟨φ, γ₀, _, _, hlim, hmin₀, _⟩ :=
    (discrete_to_continuum_seq hΛ hβ hN_top hK_top hmin).1
  obtain ⟨k, hk⟩ := hausdorffDist_seriation_from_discrete hβ hε hmin₀ (hcont β hβ hβ_lt) hlim
  exact (hdist (φ k)).not_gt hk

/-- Subsequence-free Hausdorff range convergence for nonlocal discrete minimizers
(`main.tex:1019`). -/
theorem hausdorffDist_discrete_nonlocal_to_continuum_seriation {X : Type*} [MetricSpace X]
    [CompactSpace X] [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [BorelSpace X]
    {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {Λ : ℕ → ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 (curvePushforward ρ)))
    {w : ℝ → ℝ} (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0)
    (hw_supp : ∀ t ∉ Icc (0 : ℝ) 1, w t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ > 0, ∀ β, 0 < β → β < β₀ → ∃ N₀ K₀ : ℕ, ∃ δ₀ > 0, ∀ n ≥ N₀, ∀ K ≥ K₀,
      ∀ (h : Fin (K + 1) → ℝ), (∀ i, 0 < h i ∧ h i ≤ δ₀) → ∀ knots : Fin (K + 1) → X,
      IsMinOn (ppcNonlocal (Λ n) β w h) Set.univ knots →
      Metric.hausdorffDist (Set.range (piecewiseGeodesicConstSpeed knots)) (Set.range ρ) < ε := by
  obtain ⟨β₀, hβ₀, hcont⟩ := hausdorffDist_seriation_consistency hρ hρ_inj (half_pos hε)
  refine ⟨β₀, hβ₀, fun β hβ hβ_lt ↦ ?_⟩
  by_contra! hnot
  have hex : ∀ m : ℕ, ∃ n ≥ m, ∃ K ≥ m, ∃ (h : Fin (K + 1) → ℝ),
      (∀ i, 0 < h i ∧ h i ≤ 1 / ((m : ℝ) + 1)) ∧ ∃ knots : Fin (K + 1) → X,
      IsMinOn (ppcNonlocal (Λ n) β w h) Set.univ knots ∧
      ε ≤ Metric.hausdorffDist (Set.range (piecewiseGeodesicConstSpeed knots)) (Set.range ρ) :=
    fun m ↦ hnot m m (1 / ((m : ℝ) + 1)) (by positivity)
  choose N_seq hN_ge K_seq hK_ge h_seq hh_bnd knots_seq hmin hdist using hex
  have hN_top : Tendsto N_seq atTop atTop := tendsto_atTop_mono hN_ge tendsto_id
  have hK_top : Tendsto K_seq atTop atTop := tendsto_atTop_mono hK_ge tendsto_id
  obtain ⟨φ, γ₀, _, _, hlim, hmin₀, _⟩ :=
    (discrete_nonlocal_to_continuum (hΛ.comp hN_top) hβ hw_nonneg hw_zero hw_supp hK_top
      (fun m i ↦ (hh_bnd m i).1) (hbar := fun m ↦ 1 / ((m : ℝ) + 1))
      (fun m i ↦ (hh_bnd m i).2) tendsto_one_div_add_atTop_nhds_zero_nat hmin).1
  obtain ⟨k, hk⟩ := hausdorffDist_seriation_from_discrete hβ hε hmin₀ (hcont β hβ hβ_lt) hlim
  exact (hdist (φ k)).not_gt hk

end SeriationCorollaries


end Papers.arxiv_2505_04168
