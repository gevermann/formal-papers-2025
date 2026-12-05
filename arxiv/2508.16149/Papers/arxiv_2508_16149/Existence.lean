module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16149.Defs

import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Coercivity and Existence of Population and Sample M-Estimators

Formalizes in Lean with standard axioms the existence of escaping minimizing geodesic rays on
unbounded complete Riemannian manifolds, the coercivity of the population M-estimator objective
(Proposition 1), the existence of population M-estimators (Theorem 1), and the existence of sample
M-estimators (Corollary 1) from Jongmin Lee and Sungkyu Jung, *General M-estimators of location on
Riemannian manifolds: existence and uniqueness* (`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.exists_escaping_geodesicRay`:
  existence of a unit-speed minimizing geodesic ray escaping to infinity from any basepoint on a
  complete, boundaryless, unbounded smooth Riemannian manifold.
- `Papers.arxiv_2508_16149.exists_compact_coercive`:
  Proposition 1, existence of a compact set `K ⊆ M` attaining the global
  infimum of `populationObjective ρ μ` and strictly separating it from `M \ K`.
- `Papers.arxiv_2508_16149.populationMEstimatorSet_subset_of_coercive`:
  containment `populationMEstimatorSet ρ μ ⊆ K` for any compact coercive set `K`.
- `Papers.arxiv_2508_16149.lowerSemicontinuous_populationObjective`:
  lower semicontinuity of `m ↦ populationObjective ρ μ m` under `(C1)`.
- `Papers.arxiv_2508_16149.nonempty_populationMEstimatorSet`:
  Theorem 1, nonemptiness of `populationMEstimatorSet ρ μ` under `(C1)` and
  `(A1)`.
- `Papers.arxiv_2508_16149.nonempty_sampleMEstimatorSet`:
  Corollary 1, nonemptiness of `sampleMEstimatorSet ρ x` under `(C1)` for any nonempty sample.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Proof of Proposition 1 (do Carmo, Exercise 7.6): `exists_escaping_geodesicRay`.
- Section 3, Proposition 1: `exists_compact_coercive`,
  `populationMEstimatorSet_subset_of_coercive`.
- Section 3, Theorem 1: `lowerSemicontinuous_populationObjective`,
  `nonempty_populationMEstimatorSet`.
- Section 3, Corollary 1: `nonempty_sampleMEstimatorSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Escaping Geodesic Rays on Unbounded Complete Riemannian Manifolds -/

section EscapingRay

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I M) in
/-- On a complete, boundaryless, unbounded smooth Riemannian manifold `(M, g)`, every basepoint
`p ∈ M` admits a unit tangent vector `v ∈ T_p M` whose radial geodesic ray `t ↦ exp_p(t v)` is
globally distance-minimizing on `[0, ∞)`, satisfying `dist p (exp_p(t v)) = t` for all `t ≥ 0`. -/
theorem exists_escaping_geodesicRay [CompleteSpace M] [I.Boundaryless]
    (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set M)) (p : M) :
    ∃ v : TangentSpace I p, ‖v‖ = 1 ∧
      ∀ t : ℝ, 0 ≤ t → dist p (riemannianExp I M p (t • v)) = t := by
  have _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have ha : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hexists_q : ∀ n : ℕ, ∃ q : M, (n : ℝ) < dist p q := by
    intro n
    by_contra h
    push Not at h
    exact hunbdd (isBounded_closedBall.subset fun q _ ↦ mem_closedBall_comm.mp (h q))
  choose q hq using hexists_q
  choose w hw_exp hw_norm using fun n : ℕ ↦
    exists_riemannianExp_eq_and_norm_eq_dist ha (q (n + 1))
  have hw_pos : ∀ n : ℕ, 0 < ‖w n‖ := fun n ↦ by
    rw [hw_norm n]
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    exact hn.trans (hq (n + 1))
  let v : ℕ → TangentSpace I p := fun n ↦ ‖w n‖⁻¹ • w n
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦
    norm_smul_inv_norm (norm_ne_zero_iff.mp (hw_pos n).ne')
  obtain ⟨v₀, hv₀_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_sphere (0 : TangentSpace I p) 1).tendsto_subseq
      (fun n ↦ mem_sphere_zero_iff_norm.mpr (hv_norm n))
  have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
  refine ⟨v₀, hv₀_norm, fun t ht ↦ ?_⟩
  have hclosed := isClosed_setOf_dist_riemannianExp_eq_norm ha
  have hev : ∀ᶠ k in atTop,
      t • v (φ k) ∈ {u : TangentSpace I p | dist p (riemannianExp I M p u) = ‖u‖} := by
    have ht_ev : ∀ᶠ k in atTop, t ≤ ((φ k + 1 : ℕ) : ℝ) := by
      refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop ⌈t⌉₊).mono fun k hk ↦ ?_
      exact (Nat.le_ceil t).trans (Nat.cast_le.mpr (hk.trans ((hφ_mono.id_le k).trans
        (Nat.le_succ (φ k)))))
    refine ht_ev.mono fun k hk ↦ ?_
    change dist p (riemannianExp I M p (t • v (φ k))) = ‖t • v (φ k)‖
    have ha_k_ne : ‖w (φ k)‖ ≠ 0 := (hw_pos (φ k)).ne'
    have hw_eq : ‖w (φ k)‖ • v (φ k) = w (φ k) := by
      simp [v, smul_smul, mul_inv_cancel₀ ha_k_ne]
    have hmin_k : dist p (riemannianExp I M p (‖w (φ k)‖ • v (φ k))) =
        ‖‖w (φ k)‖ • v (φ k)‖ := by
      rw [hw_eq, hw_exp (φ k), hw_norm (φ k)]
    have hle : t ≤ ‖w (φ k)‖ := by
      rw [hw_norm (φ k)]
      exact hk.trans (hq (φ k + 1)).le
    exact dist_riemannianExp_smul_eq_norm_of_le hmin_k ht hle
  have hlim : Tendsto (fun k ↦ t • v (φ k)) atTop (𝓝 (t • v₀)) :=
    tendsto_const_nhds.smul hφ_tendsto
  have hmem := hclosed.mem_of_tendsto hlim hev
  change dist p (riemannianExp I M p (t • v₀)) = ‖t • v₀‖ at hmem
  rw [hmem, norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg ht]

end EscapingRay

/-! ### 2. Coercivity of the Population Objective (Proposition 1) -/

section Coercivity

/-- Asymptotic upper bound `U = sup_{t ≥ 0} ρ(t) ∈ [0, ∞]` of a loss function `ρ`. -/
private def lossSup (ρ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (ρ t)

private theorem ofReal_le_lossSup (ρ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (ρ t) ≤ lossSup ρ :=
  le_iSup (fun s : ℝ≥0 ↦ ENNReal.ofReal (ρ s)) ⟨t, ht⟩

private theorem lossSup_pos {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) : 0 < lossSup ρ := by
  obtain ⟨t, ht, hρt⟩ := hC1.exists_pos
  exact (ENNReal.ofReal_pos.mpr hρt).trans_le (ofReal_le_lossSup ρ ht.le)

private theorem populationObjective_le_lossSup {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {ρ : ℝ → ℝ} (μ : Measure M) [IsProbabilityMeasure μ] (m : M) :
    populationObjective ρ μ m ≤ lossSup ρ := by
  rw [populationObjective_def]
  calc
    ∫⁻ x, ENNReal.ofReal (ρ (dist x m)) ∂μ ≤ ∫⁻ _, lossSup ρ ∂μ :=
      lintegral_mono fun x ↦ ofReal_le_lossSup ρ dist_nonneg
    _ = lossSup ρ := by simp

private theorem liminf_ofReal_comp_eq_lossSup {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Filter.liminf (fun n ↦ ENNReal.ofReal (ρ (a n))) atTop = lossSup ρ := by
  refine Tendsto.liminf_eq (tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩)
  · obtain ⟨s, hs⟩ := lt_iSup_iff.mp hb
    refine (ha.eventually_ge_atTop (s : ℝ)).mono fun n hn ↦ ?_
    exact hs.trans_le (ENNReal.ofReal_le_ofReal (hC1.monotoneOn s.2 (s.2.trans hn) hn))
  · refine (ha.eventually_ge_atTop 0).mono fun n hn ↦ ?_
    exact (ofReal_le_lossSup ρ hn).trans_lt hb

private theorem populationObjective_measurable {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (m : M) :
    Measurable (fun x ↦ ENNReal.ofReal (ρ (dist x m))) := by
  have hcont : Continuous (fun x : M ↦ ρ (dist x m)) :=
    hC1.continuousOn.comp_continuous (continuous_id.dist continuous_const) fun _ ↦ dist_nonneg
  exact ENNReal.measurable_ofReal.comp hcont.measurable

private theorem mul_measure_ball_le_populationObjective {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ)
    (μ : Measure M) (m₀ : M) {r t : ℝ} (ht : 0 ≤ t) {m : M}
    (hm : m ∉ closedBall m₀ (r + t)) :
    ENNReal.ofReal (ρ t) * μ (ball m₀ r) ≤ populationObjective ρ μ m := by
  have hdist_m₀ : r + t < dist m₀ m := by
    simpa [mem_closedBall, dist_comm] using hm
  have hpoint : ∀ x ∈ ball m₀ r, ENNReal.ofReal (ρ t) ≤ ENNReal.ofReal (ρ (dist x m)) := by
    intro x hx
    rw [mem_ball] at hx
    have htri : dist m₀ m ≤ dist x m₀ + dist x m := by
      simpa [dist_comm] using dist_triangle m₀ x m
    have htd : t ≤ dist x m := by linarith
    exact ENNReal.ofReal_le_ofReal (hC1.monotoneOn ht (ht.trans htd) htd)
  calc
    ENNReal.ofReal (ρ t) * μ (ball m₀ r)
        = ∫⁻ _ in ball m₀ r, ENNReal.ofReal (ρ t) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in ball m₀ r, ENNReal.ofReal (ρ (dist x m)) ∂μ :=
        setLIntegral_mono' isOpen_ball.measurableSet hpoint
    _ ≤ populationObjective ρ μ m := setLIntegral_le_lintegral _ _

private theorem biInf_eq_iInf_of_le_outside {M : Type*} {f : M → ℝ≥0∞} {K : Set M} {m₁ : M}
    (hm₁ : m₁ ∈ K) (hout : ∀ m ∉ K, f m₁ ≤ f m) :
    (⨅ m ∈ K, f m) = ⨅ m : M, f m := by
  refine le_antisymm (le_iInf fun m ↦ ?_) (le_iInf₂ fun m _ ↦ iInf_le _ m)
  by_cases hm : m ∈ K
  · exact iInf₂_le m hm
  · exact (iInf₂_le m₁ hm₁).trans (hout m hm)

section ManifoldCoercivity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I) in
private theorem exists_populationObjective_ne_of_not_isBounded [CompleteSpace M] [I.Boundaryless]
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set M)) :
    ∃ m₁ m₂ : M, populationObjective ρ μ m₁ ≠ populationObjective ρ μ m₂ := by
  by_contra hconst
  push Not at hconst
  have : Nonempty M := (Filter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ ae μ)).to_type
  obtain ⟨p⟩ := ‹Nonempty M›
  set C := populationObjective ρ μ p
  have hC_eq : ∀ m : M, populationObjective ρ μ m = C := fun m ↦ hconst m p
  have hC_lt_top : C < ⊤ := hA1 p
  obtain ⟨v, _, hv⟩ := exists_escaping_geodesicRay I M hunbdd p
  let γ : ℕ → M := fun n ↦ riemannianExp I M p ((n : ℝ) • v)
  have hliminf : ∀ x : M,
      Filter.liminf (fun n ↦ ENNReal.ofReal (ρ (dist x (γ n)))) atTop = lossSup ρ := by
    intro x
    refine liminf_ofReal_comp_eq_lossSup hC1 ?_
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - dist p x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun n ↦ ?_) hsub
    have htri := dist_triangle p x (γ n)
    have hγn : dist p (γ n) = (n : ℝ) := hv n (Nat.cast_nonneg n)
    linarith
  have hfatou : lossSup ρ ≤ C := by
    have hle := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ))
      (fun n ↦ populationObjective_measurable hC1 (γ n))
    simp_rw [hliminf, ← populationObjective_def, hC_eq] at hle
    simpa [liminf_const] using hle
  have hUC : lossSup ρ = C := le_antisymm hfatou (populationObjective_le_lossSup μ p)
  have hU_pos : 0 < lossSup ρ := lossSup_pos hC1
  have hU_lt_top : lossSup ρ < ⊤ := hUC ▸ hC_lt_top
  have hU_half : lossSup ρ / 2 < lossSup ρ := ENNReal.half_lt_self hU_pos.ne' hU_lt_top.ne
  have hcont0 : ContinuousWithinAt (fun t : ℝ ↦ ENNReal.ofReal (ρ t)) (Ici 0) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hC1.continuousOn 0 self_mem_Ici)
  have hdiv0 : ENNReal.ofReal (ρ 0) < lossSup ρ / 2 := by
    rw [hC1.map_zero, ENNReal.ofReal_zero]
    exact ENNReal.div_pos hU_pos.ne' ENNReal.ofNat_ne_top
  have hev0 : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, ENNReal.ofReal (ρ t) < lossSup ρ / 2 :=
    hcont0.eventually (gt_mem_nhds hdiv0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
  obtain ⟨δ, hδ_pos, hδ⟩ := hev0
  have hρ_small : ∀ {t : ℝ}, 0 ≤ t → t < δ → ENNReal.ofReal (ρ t) ≤ lossSup ρ / 2 := by
    intro t ht htd
    exact (hδ (by simpa [Real.dist_eq, abs_of_nonneg ht] using htd) ht).le
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense M
  obtain ⟨q, hq_eq⟩ := hs_count.exists_eq_range hs_dense.nonempty
  have hunion : (⋃ n : ℕ, ball (q n) δ) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hyx, hy_mem⟩ := hs_dense.inter_open_nonempty (ball x δ) isOpen_ball
      (nonempty_ball.mpr hδ_pos)
    rw [hq_eq, mem_range] at hy_mem
    obtain ⟨n, rfl⟩ := hy_mem
    exact mem_iUnion.mpr ⟨n, mem_ball_comm.mp hyx⟩
  have hexists_ball : ∃ ℓ : ℕ, 0 < μ (ball (q ℓ) δ) := by
    by_contra hzero
    push Not at hzero
    have hμ_univ : μ univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hzero n)
    have h1 : (1 : ℝ≥0∞) = 0 := measure_univ.symm.trans hμ_univ
    exact one_ne_zero h1
  obtain ⟨ℓ, hℓ⟩ := hexists_ball
  set B := ball (q ℓ) δ
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hB_lt_top : μ B < ⊤ := (prob_le_one (μ := μ) (s := B)).trans_lt ENNReal.one_lt_top
  have hBc_lt_top : μ Bᶜ < ⊤ := (prob_le_one (μ := μ) (s := Bᶜ)).trans_lt ENNReal.one_lt_top
  have hsplit : populationObjective ρ μ (q ℓ) ≤
      (lossSup ρ / 2) * μ B + lossSup ρ * μ Bᶜ := by
    rw [populationObjective_def, ← lintegral_add_compl _ hB_meas]
    refine add_le_add ?_ ?_
    · calc
        ∫⁻ x in B, ENNReal.ofReal (ρ (dist x (q ℓ))) ∂μ
            ≤ ∫⁻ _ in B, lossSup ρ / 2 ∂μ :=
            setLIntegral_mono' hB_meas fun x hx ↦ hρ_small dist_nonneg (mem_ball.mp hx)
        _ = (lossSup ρ / 2) * μ B := setLIntegral_const _ _
    · calc
        ∫⁻ x in Bᶜ, ENNReal.ofReal (ρ (dist x (q ℓ))) ∂μ
            ≤ ∫⁻ _ in Bᶜ, lossSup ρ ∂μ :=
            setLIntegral_mono' hB_meas.compl fun _ _ ↦ ofReal_le_lossSup ρ dist_nonneg
        _ = lossSup ρ * μ Bᶜ := setLIntegral_const _ _
  have hstrict : (lossSup ρ / 2) * μ B + lossSup ρ * μ Bᶜ < lossSup ρ := by
    have hmul_lt : (lossSup ρ / 2) * μ B < lossSup ρ * μ B := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_right hℓ.ne' hB_lt_top.ne hU_half
    have hadd_lt := ENNReal.add_lt_add_right
      (ENNReal.mul_ne_top hU_lt_top.ne hBc_lt_top.ne) hmul_lt
    have hsum_eq : lossSup ρ * μ B + lossSup ρ * μ Bᶜ = lossSup ρ := by
      rw [← mul_add, measure_add_measure_compl hB_meas, measure_univ, mul_one]
    rwa [hsum_eq] at hadd_lt
  rw [hC_eq (q ℓ), ← hUC] at hsplit
  exact (hsplit.trans_lt hstrict).false

variable (I) in
/-- **Proposition 1 (Coercivity of the population objective)**: Under `(C1)` and `(A1)` on a
complete, boundaryless smooth Riemannian manifold `(M, g)` equipped with a Borel probability
measure `μ`, there exists a compact set `K ⊆ M` attaining the global infimum of
`populationObjective ρ μ` and strictly separating it from `M \ K`. -/
theorem exists_compact_coercive [CompleteSpace M] [I.Boundaryless]
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) :
    ∃ K : Set M, IsCompact K ∧
      (⨅ m ∈ K, populationObjective ρ μ m) = (⨅ m : M, populationObjective ρ μ m) ∧
      (K ⊂ Set.univ →
        (⨅ m ∈ K, populationObjective ρ μ m) <
          (⨅ m ∈ (Set.univ \ K), populationObjective ρ μ m)) := by
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  by_cases hbdd : Bornology.IsBounded (Set.univ : Set M)
  · refine ⟨univ, isCompact_iff_isClosed_bounded.mpr ⟨isClosed_univ, hbdd⟩, ?_, fun hsub ↦ ?_⟩
    · simp
    · exact absurd hsub (lt_irrefl _)
  · obtain ⟨m₁, m₂, hne⟩ := exists_populationObjective_ne_of_not_isBounded I hC1 hA1 hbdd
    by_cases hUtop : lossSup ρ = ⊤
    · obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M,
          (⨅ m : M, populationObjective ρ μ m) < populationObjective ρ μ m₀ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨m₂, (iInf_le _ m₁).trans_lt hlt⟩
        · exact ⟨m₁, (iInf_le _ m₂).trans_lt hgt⟩
      have hunion : (⋃ n : ℕ, ball m₀ (n + 1 : ℝ)) = univ := by
        refine eq_univ_of_forall fun x ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (dist x m₀)
        exact mem_iUnion.mpr ⟨n, mem_ball.mpr (hn.trans (by linarith))⟩
      obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 0 < μ (ball m₀ (n₀ + 1 : ℝ)) := by
        by_contra hzero
        push Not at hzero
        have hμ_univ : μ univ = 0 := by
          rw [← hunion]
          exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hzero n)
        exact one_ne_zero (measure_univ.symm.trans hμ_univ)
      set r₀ : ℝ := n₀ + 1
      set p₀ := μ (ball m₀ r₀)
      have hp₀_lt_top : p₀ < ⊤ :=
        (prob_le_one (μ := μ) (s := ball m₀ r₀)).trans_lt ENNReal.one_lt_top
      have hdiv_lt : populationObjective ρ μ m₀ / p₀ < lossSup ρ := by
        rw [hUtop]
        exact ENNReal.div_lt_top (hA1 m₀).ne hn₀.ne'
      obtain ⟨s, hs⟩ := lt_iSup_iff.mp hdiv_lt
      set t₀ : ℝ := (s : ℝ)
      have hmul_gt : populationObjective ρ μ m₀ < ENNReal.ofReal (ρ t₀) * p₀ := by
        calc
          populationObjective ρ μ m₀ = (populationObjective ρ μ m₀ / p₀) * p₀ :=
            (ENNReal.div_mul_cancel hn₀.ne' hp₀_lt_top.ne).symm
          _ < ENNReal.ofReal (ρ t₀) * p₀ := by
            simpa only [mul_comm] using ENNReal.mul_lt_mul_right hn₀.ne' hp₀_lt_top.ne hs
      set K := closedBall m₀ (r₀ + t₀)
      have hm₀K : m₀ ∈ K := mem_closedBall_self (by positivity)
      have hout : ∀ m ∉ K,
          ENNReal.ofReal (ρ t₀) * p₀ ≤ populationObjective ρ μ m := fun m hm ↦
        mul_measure_ball_le_populationObjective hC1 μ m₀ s.2 hm
      have hK_inf := biInf_eq_iInf_of_le_outside hm₀K fun m hm ↦ hmul_gt.le.trans (hout m hm)
      refine ⟨K, isCompact_closedBall m₀ (r₀ + t₀), hK_inf, fun _ ↦ ?_⟩
      have hinf_out : ENNReal.ofReal (ρ t₀) * p₀ ≤ ⨅ m ∈ univ \ K, populationObjective ρ μ m :=
        le_iInf₂ fun m hm ↦ hout m hm.2
      exact (iInf₂_le m₀ hm₀K).trans_lt (hmul_gt.trans_le hinf_out)
    · have hU_pos : 0 < lossSup ρ := lossSup_pos hC1
      have hU_lt_top : lossSup ρ < ⊤ := lt_top_iff_ne_top.mpr hUtop
      obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M, populationObjective ρ μ m₀ < lossSup ρ := by
        by_contra hge
        push Not at hge
        have heq₁ := le_antisymm (populationObjective_le_lossSup μ m₁) (hge m₁)
        have heq₂ := le_antisymm (populationObjective_le_lossSup μ m₂) (hge m₂)
        exact hne (heq₁.trans heq₂.symm)
      set u : ℝ := (lossSup ρ).toReal
      set f₀ : ℝ := (populationObjective ρ μ m₀).toReal
      have hu_pos : 0 < u := ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
      have hf₀_lt : f₀ < u :=
        (ENNReal.toReal_lt_toReal (hA1 m₀).ne hU_lt_top.ne).mpr hm₀
      have hcont_g : ContinuousAt (fun ε : ℝ ↦ (1 - ε) * (u - ε)) 0 :=
        ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).continuousAt
      have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ε < 1 ∧ ε < u ∧ f₀ < (1 - ε) * (u - ε) := by
        refine nhdsWithin_le_nhds ?_
        refine (eventually_lt_nhds zero_lt_one).and ((eventually_lt_nhds hu_pos).and ?_)
        exact hcont_g.eventually (lt_mem_nhds (by simpa using hf₀_lt))
      obtain ⟨ε, ⟨hε1, hεu, hf₀_prod⟩, hε_pos⟩ := (hev_ε.and self_mem_nhdsWithin).exists
      have hprod_lt : populationObjective ρ μ m₀ <
          ENNReal.ofReal (1 - ε) * (lossSup ρ - ENNReal.ofReal ε) := by
        have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
        have huε : 0 < u - ε := sub_pos.mpr hεu
        have hU_eq : lossSup ρ = ENNReal.ofReal u := (ENNReal.ofReal_toReal hU_lt_top.ne).symm
        have hf₀_eq : populationObjective ρ μ m₀ = ENNReal.ofReal f₀ :=
          (ENNReal.ofReal_toReal (hA1 m₀).ne).symm
        rw [hf₀_eq, hU_eq, ← ENNReal.ofReal_sub u hε_pos.le, ← ENNReal.ofReal_mul h1ε.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos h1ε huε)).mpr hf₀_prod
      have hmono_ball : Monotone (fun n : ℕ ↦ ball m₀ (n + 1 : ℝ)) := fun a b hab ↦
        ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hab)
      have hunion_ball : (⋃ n : ℕ, ball m₀ (n + 1 : ℝ)) = univ := by
        refine eq_univ_of_forall fun x ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (dist x m₀)
        exact mem_iUnion.mpr ⟨n, mem_ball.mpr (hn.trans (by linarith))⟩
      have htend_μ : Tendsto (fun n : ℕ ↦ μ (ball m₀ (n + 1 : ℝ))) atTop (𝓝 1) := by
        rw [← measure_univ (μ := μ), ← hunion_ball]
        exact tendsto_measure_iUnion_atTop hmono_ball
      have h1ε_lt_one : ENNReal.ofReal (1 - ε) < 1 :=
        ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 hε_pos)
      obtain ⟨n_r, hn_r⟩ := (htend_μ.eventually (lt_mem_nhds h1ε_lt_one)).exists
      set r_ε : ℝ := n_r + 1
      have hsub_lt : lossSup ρ - ENNReal.ofReal ε < lossSup ρ :=
        ENNReal.sub_lt_self hU_lt_top.ne hU_pos.ne' (ENNReal.ofReal_pos.mpr hε_pos).ne'
      obtain ⟨s_t, hs_t⟩ := lt_iSup_iff.mp hsub_lt
      set t_ε : ℝ := (s_t : ℝ)
      set L := ENNReal.ofReal (1 - ε) * (lossSup ρ - ENNReal.ofReal ε)
      have hL_le : L ≤ ENNReal.ofReal (ρ t_ε) * μ (ball m₀ r_ε) := by
        calc
          L = (lossSup ρ - ENNReal.ofReal ε) * ENNReal.ofReal (1 - ε) := mul_comm _ _
          _ ≤ ENNReal.ofReal (ρ t_ε) * μ (ball m₀ r_ε) :=
              mul_le_mul' hs_t.le hn_r.le
      set K := closedBall m₀ (r_ε + t_ε)
      have hm₀K : m₀ ∈ K := mem_closedBall_self (by positivity)
      have hout : ∀ m ∉ K, L ≤ populationObjective ρ μ m := fun m hm ↦
        hL_le.trans (mul_measure_ball_le_populationObjective hC1 μ m₀ s_t.2 hm)
      have hK_inf := biInf_eq_iInf_of_le_outside hm₀K fun m hm ↦ hprod_lt.le.trans (hout m hm)
      refine ⟨K, isCompact_closedBall m₀ (r_ε + t_ε), hK_inf, fun _ ↦ ?_⟩
      have hinf_out : L ≤ ⨅ m ∈ univ \ K, populationObjective ρ μ m :=
        le_iInf₂ fun m hm ↦ hout m hm.2
      exact (iInf₂_le m₀ hm₀K).trans_lt (hprod_lt.trans_le hinf_out)

end ManifoldCoercivity

/-- Any compact set `K ⊆ M` satisfying the coercivity inequalities of Proposition 1 contains the
entire population M-estimator set `populationMEstimatorSet ρ μ`. -/
theorem populationMEstimatorSet_subset_of_coercive {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {ρ : ℝ → ℝ} {μ : Measure M} {K : Set M}
    (h_eq : (⨅ m ∈ K, populationObjective ρ μ m) = (⨅ m : M, populationObjective ρ μ m))
    (h_lt : K ⊂ Set.univ →
      (⨅ m ∈ K, populationObjective ρ μ m) <
        (⨅ m ∈ (Set.univ \ K), populationObjective ρ μ m)) :
    populationMEstimatorSet ρ μ ⊆ K := by
  intro m₀ hm₀
  by_contra hm₀K
  have hm₀_min : populationObjective ρ μ m₀ = ⨅ m : M, populationObjective ρ μ m :=
    le_antisymm (le_iInf fun m' ↦ hm₀ m') (iInf_le _ m₀)
  have hK_sub : K ⊂ univ := ⟨subset_univ K, fun huniv ↦ hm₀K (huniv (mem_univ m₀))⟩
  have hstrict := h_lt hK_sub
  rw [h_eq, ← hm₀_min] at hstrict
  exact (hstrict.trans_le (iInf₂_le m₀ ⟨mem_univ m₀, hm₀K⟩)).false

end Coercivity

/-! ### 3. Existence of Population and Sample M-Estimators (Theorem 1 and Corollary 1) -/

section Existence

/-- Under `(C1)`, the population M-estimator objective `m ↦ populationObjective ρ μ m` is lower
semicontinuous on `M`. -/
theorem lowerSemicontinuous_populationObjective {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (μ : Measure M) :
    LowerSemicontinuous (populationObjective ρ μ) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun y ↦ ?_
  refine isSeqClosed_iff_isClosed.mp fun u m hu hm ↦ ?_
  have hliminf : ∀ x : M,
      Filter.liminf (fun n ↦ ENNReal.ofReal (ρ (dist x (u n)))) atTop =
        ENNReal.ofReal (ρ (dist x m)) := by
    intro x
    have hcont_dist : Tendsto (fun n ↦ dist x (u n)) atTop (𝓝 (dist x m)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hm
    have hcont_within : Tendsto (fun n ↦ dist x (u n)) atTop (𝓝[Ici 0] (dist x m)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont_dist
        (Eventually.of_forall fun _ ↦ dist_nonneg)
    have hcont_ρ : Tendsto (fun n ↦ ρ (dist x (u n))) atTop (𝓝 (ρ (dist x m))) :=
      (hC1.continuousOn (dist x m) dist_nonneg).tendsto.comp hcont_within
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcont_ρ).liminf_eq
  have hfatou := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ))
    (fun n ↦ populationObjective_measurable hC1 (u n))
  simp_rw [hliminf, ← populationObjective_def] at hfatou
  refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
  obtain ⟨n, hbn, hny⟩ := (hb.and (Eventually.of_forall hu)).exists
  exact hbn.trans hny

section ManifoldExistence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I) in
/-- **Theorem 1 (Existence of population M-estimators)**: Under `(C1)` and `(A1)` on a complete,
boundaryless smooth Riemannian manifold `(M, g)` equipped with a Borel probability measure `μ`, the
population M-estimator set `populationMEstimatorSet ρ μ` is nonempty. -/
theorem nonempty_populationMEstimatorSet [CompleteSpace M] [I.Boundaryless]
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) :
    (populationMEstimatorSet ρ μ).Nonempty := by
  obtain ⟨K, hK_compact, hK_inf, _⟩ := exists_compact_coercive I hC1 hA1
  have : Nonempty M := (Filter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ ae μ)).to_type
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have hK_nonempty : K.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have htop : (⨅ m : M, populationObjective ρ μ m) = ⊤ := by
      rw [← hK_inf, hempty]
      simp
    exact ((iInf_le _ m₀).trans_lt (hA1 m₀)).ne htop
  obtain ⟨m_star, hm_starK, hm_star_min⟩ :=
    ((lowerSemicontinuous_populationObjective hC1 μ).lowerSemicontinuousOn K).exists_isMinOn
      hK_nonempty hK_compact
  refine ⟨m_star, fun m' ↦ ?_⟩
  have hle_K : populationObjective ρ μ m_star ≤ ⨅ m ∈ K, populationObjective ρ μ m :=
    le_iInf₂ fun m hm ↦ hm_star_min hm
  exact hle_K.trans (hK_inf.trans_le (iInf_le _ m'))

variable (I) in
/-- **Corollary 1 (Existence of sample M-estimators)**: Under `(C1)` on a complete, boundaryless
smooth Riemannian manifold `(M, g)`, the sample M-estimator set `sampleMEstimatorSet ρ x` is
nonempty for every nonempty finite sample `x : Fin n → M`. -/
theorem nonempty_sampleMEstimatorSet [CompleteSpace M] [I.Boundaryless]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) {n : ℕ} [NeZero n] (x : Fin n → M) :
    (sampleMEstimatorSet ρ x).Nonempty := by
  let _ : MeasurableSpace M := borel M
  have _ : OpensMeasurableSpace M := ⟨le_rfl⟩
  rw [sampleMEstimatorSet_eq_populationMEstimatorSet hC1 x]
  exact nonempty_populationMEstimatorSet I hC1 (isIntegrableLoss_empiricalFiniteMeasure hC1 x)

end ManifoldExistence

end Existence

end

end Papers.arxiv_2508_16149
