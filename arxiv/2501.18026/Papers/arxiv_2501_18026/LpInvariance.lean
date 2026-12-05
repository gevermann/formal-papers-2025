module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.PositivityInvariance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Preservation of $L^p(\lambda)$-Regularity for Mild Solutions

Formalizes Section 4.4 of Hille, Lyons, and Muntean (`arXiv:2501.18026v1`):
- Left-endpoint Riemann-sum approximation `tendsto_riemannSum_measureBochnerIntegral` for
  continuous `FortetMourierMeasure`-valued curves on `[a, b]`;
- Closedness of $L^p_{+, M}(\lambda)$ (`IsAcNonnegLp` with `measureLpENorm ≤ ENNReal.ofReal M`)
  under weak/Fortet–Mourier convergence (`isAcNonnegLp_and_norm_le_of_tendsto`), finite sums, and
  nonnegative scalar multiplication via Corollary 3.3 (`isClosed_ofFiniteMeasure_memLpNonnegBall`);
- Local $L^p_+(\lambda)$ invariance along $c$-dilated Picard iterations
  (`exists_local_lp_invariance`);
- **Theorem 4.9 (`lp_invariance_positive`, `\label{thrm:Lp invariance positive}`)**: existence of
  a maximal $L^p$-existence time $\hat{T}^*_\nu \le T^*_\nu$ such that $\mu_t \in L^p_+(\lambda)$
  for $t \in [t_0, \hat{T}^*_\nu)$, $t \mapsto \|\mu_t\|_{L^p(\lambda)}$ is bounded on every
  $[t_0, T] \subset [t_0, \hat{T}^*_\nu)$, and if $\hat{T}^*_\nu < T^*_\nu$ then
  $\limsup_{t \uparrow \hat{T}^*_\nu} \|\mu_t\|_{L^p(\lambda)} = +\infty$;
- Bundled well-posedness + positivity + $L^p$-invariance theorem
  (`existsUnique_maximal_mildSolution_lp_invariance`).

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section RiemannSums

/-- Uniform left-endpoint Riemann sum of `g : ℝ → FortetMourierMeasure S` on `[a, b]` with `m`
subintervals. -/
@[expose] def fmRiemannSum {S : Type*} [MeasurableSpace S] (g : ℝ → FortetMourierMeasure S)
    (a b : ℝ) (m : ℕ) : FortetMourierMeasure S :=
  ∑ k ∈ Finset.range m, ((b - a) / (m : ℝ)) • g (a + (k : ℝ) * ((b - a) / (m : ℝ)))

theorem fmRiemannSum_def {S : Type*} [MeasurableSpace S] (g : ℝ → FortetMourierMeasure S)
    (a b : ℝ) (m : ℕ) :
    fmRiemannSum g a b m =
      ∑ k ∈ Finset.range m, ((b - a) / (m : ℝ)) • g (a + (k : ℝ) * ((b - a) / (m : ℝ))) :=
  rfl

/-- Convergence in `FortetMourierMeasure S` of uniform Riemann sums `fmRiemannSum g a b m` to
`measureBochnerIntegral (volume.restrict (Set.Ioc a b)) g` for any continuous total-variation
bounded curve `g` on `[a, b]` (`a ≤ b`). -/
theorem tendsto_fmRiemannSum_measureBochnerIntegral {S : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a b M : ℝ} (hab : a ≤ b)
    {g : ℝ → FortetMourierMeasure S} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_tv : ∀ s ∈ Set.Icc a b, (g s).tvNorm ≤ M) :
    Tendsto (fmRiemannSum g a b) atTop
      (𝓝 (measureBochnerIntegral (volume.restrict (Set.Ioc a b)) g)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hzero : fmRiemannSum g a a = fun _ ↦ 0 := by
      ext1 m; simp [fmRiemannSum_def]
    rw [hzero, measureBochnerIntegral_restrict_eq_zero_of_le volume le_rfl g]
    exact tendsto_const_nhds
  let G : ℝ → FortetMourierCompletion S := fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (g s)
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    FortetMourierMeasure.toCompletionₗᵢ.continuous.comp_continuousOn hg_cont
  have hG_unif : UniformContinuousOn G (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hG_cont
  have hprop := measureBochnerIntegral_prop_of_continuousOn_Icc hg_cont
    (fun s hs ↦ hg_tv s (Set.Ioc_subset_Icc_self hs))
  have hint_eq : FortetMourierMeasure.toCompletionₗᵢ
      (measureBochnerIntegral (volume.restrict (Set.Ioc a b)) g) = ∫ s in a..b, G s := by
    rw [hprop.2.1, intervalIntegral.integral_of_le hab]
  rw [FortetMourierMeasure.toCompletionₗᵢ.isometry.tendsto_nhds_iff, Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (2 * (b - a)) := div_pos hε (mul_pos zero_lt_two (sub_pos.mpr hab_lt))
  obtain ⟨δ, hδ, hG_δ⟩ := Metric.uniformContinuousOn_iff.mp hG_unif (ε / (2 * (b - a))) hε'
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N + 1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let h : ℝ := (b - a) / (m : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) hm_pos
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let pts : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hpts_0 : pts 0 = a := by simp [pts]
  have hpts_m : pts m = b := by
    dsimp [pts, h]; rw [mul_div_cancel₀ _ hm_pos.ne']; ring
  have hpts_le : ∀ k, pts k ≤ pts (k + 1) := fun k ↦ by
    dsimp [pts]; push_cast; nlinarith
  have hpts_mem : ∀ k ≤ m, pts k ∈ Set.Icc a b := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hk
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le), ?_⟩
    calc a + (k : ℝ) * h ≤ a + (m : ℝ) * h := by gcongr
      _ = b := by dsimp [h]; rw [mul_div_cancel₀ _ hm_pos.ne']; ring
  have hsum_int :
      ∑ k ∈ Finset.range m, ∫ s in (pts k)..(pts (k + 1)), G s = ∫ s in a..b, G s := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume)
      (a := pts) (n := m) fun k hk ↦
        (hG_cont.mono (Set.Icc_subset_Icc (hpts_mem k hk.le).1 (hpts_mem (k + 1) hk).2)
          ).intervalIntegrable_of_Icc (hpts_le k)
    simpa only [hpts_0, hpts_m] using hadj
  have hsum_riem :
      FortetMourierMeasure.toCompletionₗᵢ (fmRiemannSum g a b m) =
        ∑ k ∈ Finset.range m, ∫ _ in (pts k)..(pts (k + 1)), G (pts k) := by
    rw [fmRiemannSum_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, intervalIntegral.integral_const]
    congr 1
    dsimp [pts, h]; push_cast; ring
  rw [Function.comp_apply, hint_eq, dist_comm, dist_eq_norm, hsum_riem, ← hsum_int,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range m,
      ‖(∫ s in (pts k)..(pts (k + 1)), G s) - ∫ _ in (pts k)..(pts (k + 1)), G (pts k)‖ ≤
        (ε / (2 * (b - a))) * h := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hi1 : IntervalIntegrable G volume (pts k) (pts (k + 1)) :=
      (hG_cont.mono (Set.Icc_subset_Icc (hpts_mem k hk.le).1 (hpts_mem (k + 1) hk).2)
        ).intervalIntegrable_of_Icc (hpts_le k)
    have hi2 : IntervalIntegrable (fun _ ↦ G (pts k)) volume (pts k) (pts (k + 1)) :=
      continuous_const.intervalIntegrable (pts k) (pts (k + 1))
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / (2 * (b - a))) fun s hs ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (hpts_le k)] at hs
      have hs_mem : s ∈ Set.Icc a b :=
        ⟨(hpts_mem k hk.le).1.trans hs.1.le, hs.2.trans (hpts_mem (k + 1) hk).2⟩
      have hdist : dist s (pts k) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        have hdiff : pts (k + 1) - pts k = h := by dsimp [pts]; push_cast; ring
        linarith [hs.2]
      rw [← dist_eq_norm]
      exact (hG_δ s hs_mem (pts k) (hpts_mem k hk.le) hdist).le
    · rw [abs_of_nonneg (sub_nonneg.mpr (hpts_le k))]
      congr 1; dsimp [pts]; push_cast; ring
  have hle_sum := (norm_sum_le (Finset.range m) _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_sum
  have hcalc : (m : ℝ) * ((ε / (2 * (b - a))) * h) = ε / 2 := by
    dsimp [h]
    field_simp [hm_pos.ne', (sub_pos.mpr hab_lt).ne']
  linarith

end RiemannSums

section LpClosednessHelpers

private lemma flowDivLpFactor_mono_right {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (p : ℝ≥0∞) {s t₁ t₂ : ℝ} (hst : s ≤ t₁) (ht : t₁ ≤ t₂) :
    flowDivLpFactor v p s t₁ ≤ flowDivLpFactor v p s t₂ := by
  rw [flowDivLpFactor_def, flowDivLpFactor_def, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact intervalIntegral.integral_mono_interval le_rfl hst ht
    (Eventually.of_forall fun τ ↦ velocityDivNegNorm_nonneg v τ.toNNReal)
    (((continuous_velocityDivNegNorm hv).comp continuous_real_toNNReal).intervalIntegrable s t₂)

private lemma isAcSignedLp_zero (d : ℕ) (k : DomainKind) (p : ℝ≥0∞) :
    IsAcSignedLp d k p 0 :=
  ⟨0, integrable_zero _ _ _, MemLp.zero, by
    apply FortetMourierMeasure.ext
    rw [FortetMourierMeasure.toSignedMeasure_zero,
      FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_zero]⟩

private lemma isAcSignedLp_add {d : ℕ} {k : DomainKind} {p : ℝ≥0∞}
    {μ ν : FortetMourierMeasure (DomainType d k)}
    (hμ : IsAcSignedLp d k p μ) (hν : IsAcSignedLp d k p ν) :
    IsAcSignedLp d k p (μ + ν) := by
  obtain ⟨u, hu_int, hu_lp, rfl⟩ := hμ
  obtain ⟨w, hw_int, hw_lp, rfl⟩ := hν
  refine ⟨u + w, hu_int.add hw_int, hu_lp.add hw_lp, ?_⟩
  apply FortetMourierMeasure.ext
  rw [FortetMourierMeasure.toSignedMeasure_add,
    FortetMourierMeasure.toSignedMeasure_ofSignedMeasure,
    FortetMourierMeasure.toSignedMeasure_ofSignedMeasure,
    FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_add hu_int hw_int]

private lemma isAcSignedLp_smul {d : ℕ} {k : DomainKind} {p : ℝ≥0∞} (c : ℝ)
    {μ : FortetMourierMeasure (DomainType d k)} (hμ : IsAcSignedLp d k p μ) :
    IsAcSignedLp d k p (c • μ) := by
  obtain ⟨u, hu_int, hu_lp, rfl⟩ := hμ
  refine ⟨c • u, hu_int.smul c, hu_lp.const_smul c, ?_⟩
  apply FortetMourierMeasure.ext
  rw [FortetMourierMeasure.toSignedMeasure_smul,
    FortetMourierMeasure.toSignedMeasure_ofSignedMeasure,
    FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_smul]

private lemma isAcNonnegLp_zero (d : ℕ) (k : DomainKind) (p : ℝ≥0∞) :
    IsAcNonnegLp d k p 0 :=
  isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mpr ⟨isAcSignedLp_zero d k p, le_rfl⟩

private lemma isAcNonnegLp_add {d : ℕ} {k : DomainKind} {p : ℝ≥0∞}
    {μ ν : FortetMourierMeasure (DomainType d k)}
    (hμ : IsAcNonnegLp d k p μ) (hν : IsAcNonnegLp d k p ν) :
    IsAcNonnegLp d k p (μ + ν) :=
  isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mpr
    ⟨isAcSignedLp_add (isAcSignedLp_of_isAcNonnegLp hμ) (isAcSignedLp_of_isAcNonnegLp hν),
      FortetMourierMeasure.add_nonneg
        (isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mp hμ).2
        (isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mp hν).2⟩

private lemma isAcNonnegLp_smul {d : ℕ} {k : DomainKind} {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    {μ : FortetMourierMeasure (DomainType d k)} (hμ : IsAcNonnegLp d k p μ) :
    IsAcNonnegLp d k p (c • μ) :=
  isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mpr
    ⟨isAcSignedLp_smul c (isAcSignedLp_of_isAcNonnegLp hμ),
      FortetMourierMeasure.smul_nonneg hc
        (isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mp hμ).2⟩

private lemma isAcNonnegLp_finset_sum {d : ℕ} {k : DomainKind} {p : ℝ≥0∞} {ι : Type*}
    (s : Finset ι) (f : ι → FortetMourierMeasure (DomainType d k))
    (hf : ∀ i ∈ s, IsAcNonnegLp d k p (f i)) :
    IsAcNonnegLp d k p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAcNonnegLp_zero d k p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isAcNonnegLp_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measureLpENorm_finset_sum_le {d : ℕ} {k : DomainKind} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} (s : Finset ι) (f : ι → FortetMourierMeasure (DomainType d k)) :
    measureLpENorm d k p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, measureLpENorm d k p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : FortetMourierMeasure (DomainType d k)) =
        FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ 0) := by
      apply FortetMourierMeasure.ext
      rw [FortetMourierMeasure.toSignedMeasure_zero,
        FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_zero]
    rw [h0, measureLpENorm_ofSignedMeasure_withDensityᵥ p (integrable_zero _ _ _)]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (measureLpENorm_add_le hp _ _).trans (add_le_add le_rfl ih)

private lemma measureLpENorm_smul_le_of_nonneg {d : ℕ} {k : DomainKind} (p : ℝ≥0∞)
    {c : ℝ} (hc : 0 ≤ c) (μ : FortetMourierMeasure (DomainType d k)) :
    measureLpENorm d k p (c • μ) ≤ ENNReal.ofReal c * measureLpENorm d k p μ := by
  simpa only [Real.eNorm_of_nonneg hc] using measureLpENorm_smul_le p c μ

private lemma mem_ofFiniteMeasure_lpNonnegBallMeasures_iff {d : ℕ} {k : DomainKind}
    {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) {μ : FortetMourierMeasure (DomainType d k)} :
    μ ∈ FortetMourierMeasure.ofFiniteMeasure ''
        lpNonnegBallMeasures (domainLebesgue d k) p M ↔
      IsAcNonnegLp d k p μ ∧ measureLpENorm d k p μ ≤ ENNReal.ofReal M := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_lpNonnegBallMeasures_iff.mp hρ
    refine ⟨⟨u, hu.1, rfl⟩, ?_⟩
    rw [measureLpENorm_ofFiniteMeasure_density p hu.1.integrable hu.1.ae_nonneg]
    exact (memLpNonnegBall_iff_eLpNorm_le.mp hu).2.2
  · rintro ⟨⟨u, hu, rfl⟩, hle⟩
    rw [measureLpENorm_ofFiniteMeasure_density p hu.integrable hu.ae_nonneg] at hle
    have hu_ball : MemLpNonnegBall (domainLebesgue d k) p M u :=
      ⟨hu, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)⟩
    exact ⟨densityFiniteMeasure (domainLebesgue d k) u hu.integrable hu.ae_nonneg,
      mem_lpNonnegBallMeasures_iff.mpr ⟨u, hu_ball, rfl⟩, rfl⟩

/-- **Corollary 3.3 limit closure**: if `1 < p`, `0 ≤ M`, `u n → μ` in `FortetMourierMeasure`, and
each `u n` belongs to $L^p_{+, M}(\lambda)$, then `μ` also belongs to $L^p_{+, M}(\lambda)$. -/
theorem isAcNonnegLp_and_norm_le_of_tendsto {d : ℕ} {k : DomainKind} {p : ℝ≥0∞} (hp : 1 < p)
    {M : ℝ} (hM : 0 ≤ M) {u : ℕ → FortetMourierMeasure (DomainType d k)}
    {μ : FortetMourierMeasure (DomainType d k)} (htend : Tendsto u atTop (𝓝 μ))
    (hu : ∀ n, IsAcNonnegLp d k p (u n) ∧ measureLpENorm d k p (u n) ≤ ENNReal.ofReal M) :
    IsAcNonnegLp d k p μ ∧ measureLpENorm d k p μ ≤ ENNReal.ofReal M := by
  have hclosed := isClosed_ofFiniteMeasure_memLpNonnegBall
    (isPositiveRadonMeasure_domainLebesgue d k) hp M
  have hmem := hclosed.mem_of_tendsto htend
    (Eventually.of_forall fun n ↦ (mem_ofFiniteMeasure_lpNonnegBallMeasures_iff hM).mpr (hu n))
  exact (mem_ofFiniteMeasure_lpNonnegBallMeasures_iff hM).mp hmem

end LpClosednessHelpers

/-! ## Section 1: Local $L^p$ Invariance and Theorem 4.9 (`thrm:Lp invariance positive`) -/

/-- Local $L^p_+(\lambda)$ invariance along the $c$-dilated Picard iteration: if `1 < pExp` and
`μ t'` belongs to $L^p_+(\lambda)$ (`t₀ ≤ t'`, `ENNReal.ofReal t' < Tstar`), then there exist
`τ_hat > 0` and `M_hat ≥ 0` such that `ENNReal.ofReal (t' + τ_hat) < Tstar` and for all
`t ∈ Set.Icc t' (t' + τ_hat)`, `μ t` belongs to $L^p_+(\lambda)$ with
`measureLpENorm d k pExp (μ t) ≤ ENNReal.ofReal M_hat`. -/
theorem exists_local_lp_invariance {d : ℕ} {k : DomainKind} {pExp : ℝ≥0∞} (hp_gt : 1 < pExp)
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hf : IsAdmissibleReaction (specificReaction p F)) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_bdd : SatisfiesBoundedRateNonneg k F)
    (hf4 : SatisfiesA4p d k (specificReaction p F) pExp)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)}
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ)
    {t' : ℝ} (ht'₁ : t₀ ≤ t') (ht'₂ : ENNReal.ofReal t' < Tstar)
    (hμt' : IsAcNonnegLp d k pExp (μ t')) :
    ∃ τ_hat M_hat : ℝ, 0 < τ_hat ∧ 0 ≤ M_hat ∧
      ENNReal.ofReal (t' + τ_hat) < Tstar ∧
      ∀ t ∈ Set.Icc t' (t' + τ_hat),
        IsAcNonnegLp d k pExp (μ t) ∧
          measureLpENorm d k pExp (μ t) ≤ ENNReal.ofReal M_hat := by
  have hp_ge1 : 1 ≤ pExp := hp_gt.le
  let qExp := ENNReal.conjExponent pExp
  have _inst : ENNReal.HolderConjugate pExp qExp := ENNReal.HolderConjugate.conjExponent hp_ge1
  have hμt'_nn : 0 ≤ μ t' := (isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mp hμt').2
  have hμt'_lt : measureLpENorm d k pExp (μ t') < ⊤ :=
    measureLpENorm_lt_top_iff.mpr (isAcSignedLp_of_isAcNonnegLp hμt')
  obtain ⟨τ', c, r', hτ', μ_iter, hc_pos, hr'_gt, hT'_lt, hiter₀, hiter_succ, hiter_nonneg_tv,
      hreac_nn, htend_pt⟩ :=
    exists_dilatedPicard_contractive_nonneg hv hf hp_nonneg hF_bdd ht₀ hμ ht'₁ ht'₂ hμt'_nn
  let D : ℝ := flowDivLpFactor v pExp t' (t' + τ')
  have hD_ge1 : 1 ≤ D := one_le_flowDivLpFactor v pExp (le_add_of_nonneg_right hτ'.le)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  let M₀ : ℝ := (measureLpENorm d k pExp (μ t')).toReal
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have hM₀_eq : ENNReal.ofReal M₀ = measureLpENorm d k pExp (μ t') :=
    ENNReal.ofReal_toReal hμt'_lt.ne
  let M₁ : ℝ := max (D * M₀) 1
  have hM₁_ge1 : 1 ≤ M₁ := le_max_right _ _
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁_ge1
  let r : ℝ := 2 * M₁
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have ht'_nn_lt : t'.toNNReal < (t' + τ').toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t' (ht₀.trans ht'₁),
      Real.coe_toNNReal (t' + τ') (by linarith [ht₀.trans ht'₁])]
    linarith
  obtain ⟨B_r, hBr_nn, hBr⟩ := hf4.2 t'.toNNReal (t' + τ').toNNReal r ht'_nn_lt hr_pos
  let denom : ℝ := D * (B_r + c * r) + 1
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let τ_hat : ℝ := min τ' (M₁ / denom)
  have hτ_hat_pos : 0 < τ_hat := lt_min hτ' (div_pos hM₁_pos hdenom_pos)
  have hτ_hat_le_τ' : τ_hat ≤ τ' := min_le_left _ _
  have hτ_hat_mul : τ_hat * (D * (B_r + c * r)) ≤ M₁ := by
    have h1 : τ_hat ≤ M₁ / denom := min_le_right _ _
    have h2 : M₁ / denom * (D * (B_r + c * r)) ≤ M₁ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
      dsimp [denom]; nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hT_hat_lt : ENNReal.ofReal (t' + τ_hat) < Tstar :=
    (ENNReal.ofReal_le_ofReal (by gcongr)).trans_lt hT'_lt
  have hhom_lp : ∀ s : ℝ, t' ≤ s → s ≤ t' + τ' →
      IsAcNonnegLp d k pExp
        (Real.exp (-c * (s - t')) • flowMarkov v hv t' s (μ t')) ∧
      measureLpENorm d k pExp
        (Real.exp (-c * (s - t')) • flowMarkov v hv t' s (μ t')) ≤ ENNReal.ofReal M₁ := by
    intro s hs₁ hs₂
    have hexp_nn : 0 ≤ Real.exp (-c * (s - t')) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-c * (s - t')) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hs₁, hc_pos])
    refine ⟨isAcNonnegLp_smul hexp_nn (isAcNonnegLp_flowMarkov hv hs₁ hp_ge1 hμt'), ?_⟩
    refine (measureLpENorm_smul_le_of_nonneg pExp hexp_nn _).trans ?_
    refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hexp_le) bot_le).trans ?_
    rw [one_mul]
    refine (measureLpENorm_flowMarkov_le hv hs₁ (q := qExp) (μ t')).trans ?_
    have hD_le : flowDivLpFactor v pExp t' s ≤ D :=
      flowDivLpFactor_mono_right hv pExp hs₁ hs₂
    rw [← hM₀_eq, ← ENNReal.ofReal_mul (zero_le_one.trans (one_le_flowDivLpFactor v pExp hs₁))]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right hD_le hM₀_nn).trans (le_max_left _ _))
  have hiter_lp : ∀ n : ℕ, ∀ t : Set.Icc t' (t' + τ'), t.1 ≤ t' + τ_hat →
      IsAcNonnegLp d k pExp (μ_iter n t) ∧
        measureLpENorm d k pExp (μ_iter n t) ≤ ENNReal.ofReal r := by
    intro n
    induction n with
    | zero =>
      intro t _
      rw [hiter₀ t]
      obtain ⟨h1, h2⟩ := hhom_lp t.1 t.2.1 t.2.2
      exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith))⟩
    | succ n ih =>
      intro t ht_hat
      let B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k) :=
        c • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k))
      have hB_neg :
          (-B) = (-c) • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k)) := by
        ext1 m; simp [B]
      have hmem_ball : μ_iter n ∈ picardBall t' τ' hτ'.le (μ t') (r' - (μ t').tvNorm) := by
        refine ⟨?_, fun s ↦ ?_⟩
        · clear ih
          induction n with
          | zero => rw [hiter₀]; simp
          | succ m ihm =>
            rw [hiter_succ m, dilatedPicardOp_apply hv hf B hτ'.le
              ⟨r', fun u ↦ (hiter_nonneg_tv m u).2.trans (by simp)⟩]
            simp [dilatedPicardKernel_def, ihm]
        · simpa only [add_sub_cancel] using (hiter_nonneg_tv n s).2
      rw [hiter_succ n, dilatedPicardOp_apply_of_mem_picardBall hv hf B hτ'.le hmem_ball t,
        dilatedPicardKernel_def, hB_neg, FortetMourierMeasure.opExp_smul_id,
        mul_comm (t.1 - t') (-c)]
      let proj : ℝ → Set.Icc t' (t' + τ') :=
        Set.projIcc t' (t' + τ') (le_add_of_nonneg_right hτ'.le)
      let g : ℝ → FortetMourierMeasure (DomainType d k) := fun s ↦
        Real.exp (-c * (t.1 - s)) • flowMarkov v hv s t.1
          (specificReaction p F s.toNNReal (μ_iter n (proj s)) + c • μ_iter n (proj s))
      have hg_lp : ∀ s ∈ Set.Icc t' t.1,
          IsAcNonnegLp d k pExp (g s) ∧
            measureLpENorm d k pExp (g s) ≤ ENNReal.ofReal (D * (B_r + c * r)) := by
        intro s hs
        have hs_mem : s ∈ Set.Icc t' (t' + τ') := ⟨hs.1, hs.2.trans t.2.2⟩
        have hproj_eq : (proj s).1 = s :=
          congrArg Subtype.val (Set.projIcc_of_mem (le_add_of_nonneg_right hτ'.le) hs_mem)
        have hs_hat : (proj s).1 ≤ t' + τ_hat := by rw [hproj_eq]; exact hs.2.trans ht_hat
        obtain ⟨hih_ac, hih_norm⟩ := ih (proj s) hs_hat
        have hs_nn : 0 ≤ s := ht₀.trans (ht'₁.trans hs.1)
        have hs_ge_t' : t'.toNNReal ≤ s.toNNReal :=
          NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ (ht₀.trans ht'₁),
            Real.coe_toNNReal _ hs_nn]; exact hs.1)
        have hs_le_end : s.toNNReal ≤ (t' + τ').toNNReal :=
          NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hs_nn,
            Real.coe_toNNReal _ (by linarith [ht₀.trans ht'₁])]; exact hs_mem.2)
        have hf_signed : IsAcSignedLp d k pExp
            (specificReaction p F s.toNNReal (μ_iter n (proj s))) :=
          hf4.1 s.toNNReal _ (isAcSignedLp_of_isAcNonnegLp hih_ac)
        have hf_norm : measureLpENorm d k pExp
            (specificReaction p F s.toNNReal (μ_iter n (proj s))) ≤ ENNReal.ofReal B_r :=
          hBr s.toNNReal hs_ge_t' hs_le_end _ (isAcSignedLp_of_isAcNonnegLp hih_ac) hih_norm
        let σ := specificReaction p F s.toNNReal (μ_iter n (proj s)) + c • μ_iter n (proj s)
        have hσ_signed : IsAcSignedLp d k pExp σ :=
          isAcSignedLp_add hf_signed (isAcSignedLp_smul c (isAcSignedLp_of_isAcNonnegLp hih_ac))
        have hσ_nn : 0 ≤ σ := hreac_nn s.toNNReal
          (by rw [Real.coe_toNNReal _ hs_nn]; exact hs_mem.2)
          _ (hiter_nonneg_tv n (proj s)).1 (hiter_nonneg_tv n (proj s)).2
        have hσ_ac : IsAcNonnegLp d k pExp σ :=
          isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mpr ⟨hσ_signed, hσ_nn⟩
        have hσ_norm : measureLpENorm d k pExp σ ≤ ENNReal.ofReal (B_r + c * r) := by
          refine (measureLpENorm_add_le hp_ge1 _ _).trans ?_
          rw [ENNReal.ofReal_add hBr_nn (mul_nonneg hc_pos.le hr_pos.le),
            ENNReal.ofReal_mul hc_pos.le]
          exact add_le_add hf_norm
            ((measureLpENorm_smul_le_of_nonneg pExp hc_pos.le _).trans
              (mul_le_mul_of_nonneg_left hih_norm bot_le))
        have hflow_ac : IsAcNonnegLp d k pExp (flowMarkov v hv s t.1 σ) :=
          isAcNonnegLp_flowMarkov hv hs.2 hp_ge1 hσ_ac
        have hflow_norm : measureLpENorm d k pExp (flowMarkov v hv s t.1 σ) ≤
            ENNReal.ofReal (D * (B_r + c * r)) := by
          refine (measureLpENorm_flowMarkov_le hv hs.2 (q := qExp) σ).trans ?_
          have hD_le : flowDivLpFactor v pExp s t.1 ≤ D :=
            (flowDivLpFactor_mono_left hv pExp t.1 hs.1).trans
              (flowDivLpFactor_mono_right hv pExp t.2.1 t.2.2)
          rw [ENNReal.ofReal_mul hD_pos.le]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hD_le) hσ_norm
        have hexp_nn : 0 ≤ Real.exp (-c * (t.1 - s)) := (Real.exp_pos _).le
        have hexp_le : Real.exp (-c * (t.1 - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hs.2, hc_pos])
        refine ⟨isAcNonnegLp_smul hexp_nn hflow_ac, ?_⟩
        refine (measureLpENorm_smul_le_of_nonneg pExp hexp_nn _).trans ?_
        calc ENNReal.ofReal (Real.exp (-c * (t.1 - s))) *
              measureLpENorm d k pExp (flowMarkov v hv s t.1 σ)
            ≤ 1 * ENNReal.ofReal (D * (B_r + c * r)) :=
              mul_le_mul' (ENNReal.ofReal_le_one.mpr hexp_le) hflow_norm
          _ = ENNReal.ofReal (D * (B_r + c * r)) := one_mul _
      have hg_cont : ContinuousOn g (Set.Icc t' t.1) := by
        have hsub : Set.Icc t' t.1 ⊆ Set.Icc t' (t' + τ') := Set.Icc_subset_Icc_right t.2.2
        have hproj_cont : ContinuousOn (fun s ↦ μ_iter n (proj s)) (Set.Icc t' t.1) :=
          ((μ_iter n).continuous.comp
            (continuous_projIcc (h := le_add_of_nonneg_right hτ'.le))).continuousOn
        have hreac_cont : ContinuousOn
            (fun s ↦ specificReaction p F s.toNNReal (μ_iter n (proj s)) +
              c • μ_iter n (proj s)) (Set.Icc t' t.1) :=
          (hf.1.comp_continuousOn (continuous_real_toNNReal.continuousOn.prodMk hproj_cont)).add
            ((continuousOn_const (c := c)).smul hproj_cont)
        have hflow_cont : ContinuousOn
            (fun s ↦ flowMarkov v hv s t.1
              (specificReaction p F s.toNNReal (μ_iter n (proj s)) + c • μ_iter n (proj s)))
            (Set.Icc t' t.1) :=
          continuousOn_flowMarkov_comp hv continuousOn_id continuousOn_const hreac_cont
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.smul
          hflow_cont
      obtain ⟨C₃, _, hC₃⟩ := hf.2.2 r' ((μ t').tvNorm_nonneg.trans_lt hr'_gt)
      have hg_tv : ∀ s ∈ Set.Icc t' t.1, (g s).tvNorm ≤ C₃ + c * r' := fun s hs ↦ by
        dsimp only [g]
        rw [FortetMourierMeasure.tvNorm_smul, abs_of_pos (Real.exp_pos _), tvNorm_flowMarkov_eq]
        have hexp_le : Real.exp (-c * (t.1 - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hs.2, hc_pos])
        have hσ_tv : (specificReaction p F s.toNNReal (μ_iter n (proj s)) +
            c • μ_iter n (proj s)).tvNorm ≤ C₃ + c * r' := by
          refine (FortetMourierMeasure.tvNorm_add_le _ _).trans ?_
          rw [FortetMourierMeasure.tvNorm_smul, abs_of_pos hc_pos]
          exact add_le_add (hC₃ s.toNNReal _ (hiter_nonneg_tv n (proj s)).2)
            (mul_le_mul_of_nonneg_left (hiter_nonneg_tv n (proj s)).2 hc_pos.le)
        exact (mul_le_mul hexp_le hσ_tv (FortetMourierMeasure.tvNorm_nonneg _) zero_le_one
          ).trans_eq (one_mul _)
      have hriem_tend := tendsto_fmRiemannSum_measureBochnerIntegral t.2.1 hg_cont hg_tv
      have hriem_lp : ∀ m : ℕ,
          IsAcNonnegLp d k pExp (fmRiemannSum g t' t.1 m) ∧
            measureLpENorm d k pExp (fmRiemannSum g t' t.1 m) ≤ ENNReal.ofReal M₁ := by
        intro m
        rw [fmRiemannSum_def]
        rcases eq_zero_or_neZero m with rfl | hm_nz
        · simp only [Finset.range_zero, Finset.sum_empty]
          refine ⟨isAcNonnegLp_zero d k pExp, ?_⟩
          have h0 : (0 : FortetMourierMeasure (DomainType d k)) =
              FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ 0) := by
            apply FortetMourierMeasure.ext
            rw [FortetMourierMeasure.toSignedMeasure_zero,
              FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_zero]
          rw [h0, measureLpENorm_ofSignedMeasure_withDensityᵥ pExp (integrable_zero _ _ _)]
          simp
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
        let h : ℝ := (t.1 - t') / (m : ℝ)
        have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr t.2.1) hm_pos.le
        have hpts_mem : ∀ j ∈ Finset.range m, t' + (j : ℝ) * h ∈ Set.Icc t' t.1 := fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hj_le : (j : ℝ) ≤ m := by exact_mod_cast hj.le
          refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh_nn), ?_⟩
          calc t' + (j : ℝ) * h ≤ t' + (m : ℝ) * h := by gcongr
            _ = t.1 := by dsimp [h]; rw [mul_div_cancel₀ _ hm_pos.ne']; ring
        refine ⟨isAcNonnegLp_finset_sum _ _ fun j hj ↦
          isAcNonnegLp_smul hh_nn (hg_lp _ (hpts_mem j hj)).1, ?_⟩
        refine (measureLpENorm_finset_sum_le hp_ge1 _ _).trans ?_
        have hsum_le : ∑ j ∈ Finset.range m,
              measureLpENorm d k pExp (h • g (t' + (j : ℝ) * h)) ≤
            ∑ _j ∈ Finset.range m, ENNReal.ofReal (h * (D * (B_r + c * r))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [ENNReal.ofReal_mul hh_nn]
          exact (measureLpENorm_smul_le_of_nonneg pExp hh_nn _).trans
            (mul_le_mul_of_nonneg_left (hg_lp _ (hpts_mem j hj)).2 bot_le)
        refine hsum_le.trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul_eq : (m : ℝ) * (h * (D * (B_r + c * r))) =
            (t.1 - t') * (D * (B_r + c * r)) := by
          dsimp [h]; field_simp [hm_pos.ne']
        rw [hmul_eq]
        exact (mul_le_mul_of_nonneg_right (by linarith [ht_hat]) (by positivity)).trans hτ_hat_mul
      obtain ⟨hI_ac, hI_norm⟩ := isAcNonnegLp_and_norm_le_of_tendsto hp_gt hM₁_pos.le
        (hriem_tend.congr fun m ↦ rfl) hriem_lp
      have hcongr_int :
          measureBochnerIntegral (volume.restrict (Set.Ioc t' t.1))
            (fun s ↦ FortetMourierMeasure.opExp
              ((-c) • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k))) (t.1 - s)
              (flowMarkov v hv s t.1
                (specificReaction p F s.toNNReal (μ_iter n (proj s)) +
                  B (μ_iter n (proj s))))) =
          measureBochnerIntegral (volume.restrict (Set.Ioc t' t.1)) g :=
        measureBochnerIntegral_congr fun s ↦ by
          dsimp only [g, B]
          rw [FortetMourierMeasure.opExp_smul_id, smul_apply,
            ContinuousLinearMap.id_apply, mul_comm (t.1 - s) (-c)]
      rw [hcongr_int]
      obtain ⟨hhom_ac, hhom_norm⟩ := hhom_lp t.1 t.2.1 t.2.2
      refine ⟨isAcNonnegLp_add hhom_ac hI_ac, ?_⟩
      refine (measureLpENorm_add_le hp_ge1 _ _).trans ?_
      rw [show r = M₁ + M₁ by dsimp [r]; ring, ENNReal.ofReal_add hM₁_pos.le hM₁_pos.le]
      exact add_le_add hhom_norm hI_norm
  refine ⟨τ_hat, r, hτ_hat_pos, hr_pos.le, hT_hat_lt, fun t ht ↦ ?_⟩
  let t_icc : Set.Icc t' (t' + τ') := ⟨t, ht.1, by linarith [ht.2, hτ_hat_le_τ']⟩
  exact isAcNonnegLp_and_norm_le_of_tendsto hp_gt hr_pos.le (htend_pt t_icc)
    fun n ↦ hiter_lp n t_icc ht.2

/-- **Theorem 4.9 (`thrm:Lp invariance positive`, `main.tex:846-853`)**:
let $f_t(\mu) = p_t(\mu) + F_t(\mu) \cdot \mu$ satisfy `(A1)`–`(A3)` with $0 \le p_t(\mu)$,
the positive-cone bound (4.37) (`SatisfiesBoundedRateNonneg`), and `(A4_p)` (`SatisfiesA4p`) for
some $1 < p \le \infty$. For any initial datum $\nu \in L^p_+(\lambda)$ (`IsAcNonnegLp`) at time
$t_0 \ge 0$, let $\mu_\bullet$ be a mild solution on $[t_0, T^*_\nu)$. Then there exists
$\hat{T}^*_\nu \le T^*_\nu$ (with $\mathrm{ENNReal.ofReal } t_0 < \hat{T}^*_\nu$) such that:
1. $\mu_t \in L^p_+(\lambda)$ (`IsAcNonnegLp d k p (μ t)`) for all $t \in [t_0, \hat{T}^*_\nu)$;
2. for every $T \in (t_0, \hat{T}^*_\nu)$, $\sup_{t_0 \le t \le T} \|\mu_t\|_{L^p(\lambda)} <
\infty$;
3. if $\hat{T}^*_\nu < T^*_\nu$, then
   $\limsup_{t \uparrow \hat{T}^*_\nu} \|\mu_t\|_{L^p(\lambda)} = +\infty$. -/
theorem lp_invariance_positive {d : ℕ} {k : DomainKind} {pExp : ℝ≥0∞} (hp_gt : 1 < pExp)
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hf : IsAdmissibleReaction (specificReaction p F)) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_bdd : SatisfiesBoundedRateNonneg k F)
    (hf4 : SatisfiesA4p d k (specificReaction p F) pExp)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} (hν : IsAcNonnegLp d k pExp ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ) :
    ∃ T_hat : ℝ≥0∞,
      ENNReal.ofReal t₀ < T_hat ∧
      T_hat ≤ Tstar ∧
      (∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < T_hat → IsAcNonnegLp d k pExp (μ t)) ∧
      (∀ T : ℝ, t₀ < T → ENNReal.ofReal T < T_hat →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ T,
          measureLpENorm d k pExp (μ t) ≤ ENNReal.ofReal M) ∧
      (T_hat < Tstar →
        Filter.limsup (fun t ↦ measureLpENorm d k pExp (μ t)) (𝓝[<] T_hat.toReal) = ⊤) := by
  let S : Set ℝ := {T : ℝ | t₀ < T ∧ ENNReal.ofReal T < Tstar ∧
    (∀ t ∈ Set.Icc t₀ T, IsAcNonnegLp d k pExp (μ t)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ T, measureLpENorm d k pExp (μ t) ≤ ENNReal.ofReal M)}
  have hμt₀_eq : μ t₀ = ν := by
    rcases eq_or_ne Tstar ⊤ with rfl | htop
    · exact (hμ.2 (t₀ + 1) (by linarith) ENNReal.ofReal_lt_top).2.1
    · have ht₀_lt : t₀ < Tstar.toReal := by
        by_contra hle; push Not at hle
        exact (ENNReal.ofReal_le_ofReal hle).not_gt ((ENNReal.ofReal_toReal htop).symm ▸ hμ.1)
      have hT_pos : 0 < Tstar.toReal := ht₀.trans_lt ht₀_lt
      have hmid : ENNReal.ofReal ((t₀ + Tstar.toReal) / 2) < Tstar := by
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (by linarith)
      exact (hμ.2 ((t₀ + Tstar.toReal) / 2) (by linarith) hmid).2.1
  let T_hat : ℝ≥0∞ := ⨆ T ∈ S, ENNReal.ofReal T
  have hT_hat_gt : ENNReal.ofReal t₀ < T_hat := by
    obtain ⟨τ₀, M₀, hτ₀, hM₀, hT₀_lt, hloc⟩ :=
      exists_local_lp_invariance hp_gt hv hf hp_nonneg hF_bdd hf4 ht₀ hμ le_rfl hμ.1
        (hμt₀_eq ▸ hν)
    have hmem : t₀ + τ₀ ∈ S := ⟨by linarith, hT₀_lt,
      fun t ht ↦ (hloc t ht).1, ⟨M₀, hM₀, fun t ht ↦ (hloc t ht).2⟩⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le
      (le_iSup₂ (f := fun T (_ : T ∈ S) ↦ ENNReal.ofReal T) (t₀ + τ₀) hmem)
  have hT_hat_le : T_hat ≤ Tstar := iSup₂_le fun _ hT ↦ hT.2.1.le
  have h_bdd_on : ∀ T : ℝ, t₀ < T → ENNReal.ofReal T < T_hat →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ T,
        measureLpENorm d k pExp (μ t) ≤ ENNReal.ofReal M := by
    intro T _ hT_lt
    rcases lt_iSup_iff.mp hT_lt with ⟨T', hlt'⟩
    rcases lt_iSup_iff.mp hlt' with ⟨hT', hlt'⟩
    have hTT' : T ≤ T' := by
      by_contra hnot; push Not at hnot
      exact (ENNReal.ofReal_le_ofReal hnot.le).not_gt hlt'
    obtain ⟨M, hM, hM_le⟩ := hT'.2.2.2
    exact ⟨M, hM, fun t ht ↦ hM_le t ⟨ht.1, ht.2.trans hTT'⟩⟩
  have h_ac_on : ∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < T_hat → IsAcNonnegLp d k pExp (μ t) := by
    intro t ht₀t ht_lt
    rcases lt_iSup_iff.mp ht_lt with ⟨T', hlt'⟩
    rcases lt_iSup_iff.mp hlt' with ⟨hT', hlt'⟩
    have htT' : t ≤ T' := by
      by_contra hnot; push Not at hnot
      exact (ENNReal.ofReal_le_ofReal hnot.le).not_gt hlt'
    exact hT'.2.2.1 t ⟨ht₀t, htT'⟩
  refine ⟨T_hat, hT_hat_gt, hT_hat_le, h_ac_on, h_bdd_on, fun hlt_Tstar ↦ ?_⟩
  by_contra hne_top
  have htop : T_hat ≠ ⊤ := hlt_Tstar.ne_top
  let t_hat : ℝ := T_hat.toReal
  have ht_hat_eq : ENNReal.ofReal t_hat = T_hat := ENNReal.ofReal_toReal htop
  have ht₀_lt : t₀ < t_hat := by
    by_contra hle; push Not at hle
    exact (ENNReal.ofReal_le_ofReal hle).not_gt (ht_hat_eq.symm ▸ hT_hat_gt)
  have ht_hat_pos : 0 < t_hat := ht₀.trans_lt ht₀_lt
  have hlimsup_lt :
      Filter.limsup (fun t ↦ measureLpENorm d k pExp (μ t)) (𝓝[<] t_hat) < ⊤ :=
    lt_top_iff_ne_top.mpr hne_top
  let M_lim : ℝ :=
    (Filter.limsup (fun t ↦ measureLpENorm d k pExp (μ t)) (𝓝[<] t_hat)).toReal + 1
  have hM_lim_pos : 0 < M_lim := by dsimp [M_lim]; positivity
  have hlimsup_lt_ofReal :
      Filter.limsup (fun t ↦ measureLpENorm d k pExp (μ t)) (𝓝[<] t_hat) <
        ENNReal.ofReal M_lim := by
    have hlt_real :
        (Filter.limsup (fun t ↦ measureLpENorm d k pExp (μ t)) (𝓝[<] t_hat)).toReal < M_lim := by
      dsimp [M_lim]; linarith
    conv_lhs => rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_lim_pos).mpr hlt_real
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.eventually_lt_of_limsup_lt hlimsup_lt_ofReal)
  have hμ_cont : ContinuousAt μ t_hat := by
    rcases eq_or_ne Tstar ⊤ with rfl | hTstar_top
    · exact (hμ.2 (t_hat + 1) (by linarith) ENNReal.ofReal_lt_top).1.continuousAt
        (Icc_mem_nhds ht₀_lt (by linarith))
    · have ht_hat_lt_Tstar : t_hat < Tstar.toReal := by
        by_contra hle; push Not at hle
        exact (ENNReal.ofReal_le_ofReal hle).not_gt
          ((ENNReal.ofReal_toReal hTstar_top).symm ▸ (ht_hat_eq.symm ▸ hlt_Tstar))
      have hmid_lt : ENNReal.ofReal ((t_hat + Tstar.toReal) / 2) < Tstar := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hTstar_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht_hat_pos.trans ht_hat_lt_Tstar)).mpr (by linarith)
      exact (hμ.2 ((t_hat + Tstar.toReal) / 2) (by linarith) hmid_lt).1.continuousAt
        (Icc_mem_nhds ht₀_lt (by linarith))
  let t₁ : ℝ := max ((t₀ + t_hat) / 2) (t_hat - δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₁_lt_hat : t₁ < t_hat := max_lt (by linarith) (by linarith)
  have ht₁_sub_lt : t_hat - t₁ < δ := by
    have : t_hat - δ / 2 ≤ t₁ := le_max_right _ _
    linarith
  let s_seq : ℕ → ℝ := fun n ↦ max t₁ (t_hat - 1 / ((n : ℝ) + 1))
  have hs_mem_nhds : ∀ n : ℕ, s_seq n ∈ Metric.ball t_hat δ ∩ Set.Iio t_hat := fun n ↦ by
    have hs_lt : s_seq n < t_hat := max_lt ht₁_lt_hat (sub_lt_self t_hat Nat.one_div_pos_of_nat)
    refine ⟨?_, hs_lt⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
    have ht₁_le : t₁ ≤ s_seq n := le_max_left _ _
    linarith
  have hs_tend : Tendsto s_seq atTop (𝓝 t_hat) := by
    have hsub : Tendsto (fun n : ℕ ↦ t_hat - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t_hat - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [s_seq, max_eq_right ht₁_lt_hat.le] using (tendsto_const_nhds (x := t₁)).max hsub
  have hμt_hat_ac : IsAcNonnegLp d k pExp (μ t_hat) := by
    refine (isAcNonnegLp_and_norm_le_of_tendsto hp_gt hM_lim_pos.le
      (hμ_cont.tendsto.comp hs_tend) fun n ↦ ?_).1
    have hs_mem := hs_mem_nhds n
    have hs_ofReal : ENNReal.ofReal (s_seq n) < T_hat := by
      rw [← ht_hat_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff ht_hat_pos).mpr hs_mem.2
    exact ⟨h_ac_on (s_seq n) (ht₀_lt_t₁.le.trans (le_max_left t₁ _)) hs_ofReal,
      (hδ hs_mem).le⟩
  obtain ⟨τ_ext, M_ext, hτ_ext, hM_ext, hT_ext_lt, hloc_ext⟩ :=
    exists_local_lp_invariance hp_gt hv hf hp_nonneg hF_bdd hf4 ht₀ hμ ht₀_lt.le
      (ht_hat_eq.symm ▸ hlt_Tstar) hμt_hat_ac
  have ht₁_ofReal : ENNReal.ofReal t₁ < T_hat := by
    rw [← ht_hat_eq]; exact (ENNReal.ofReal_lt_ofReal_iff ht_hat_pos).mpr ht₁_lt_hat
  obtain ⟨M_init, hM_init, hinit_le⟩ := h_bdd_on t₁ ht₀_lt_t₁ ht₁_ofReal
  let M_tot : ℝ := max M_init (max M_lim M_ext)
  have hM_tot : 0 ≤ M_tot := le_trans hM_init (le_max_left _ _)
  have hmem_ext : t_hat + τ_ext ∈ S := by
    refine ⟨by linarith, hT_ext_lt, fun t ht ↦ ?_, ⟨M_tot, hM_tot, fun t ht ↦ ?_⟩⟩
    · rcases lt_or_ge t t_hat with ht_lt | ht_ge
      · exact h_ac_on t ht.1 (ht_hat_eq ▸ (ENNReal.ofReal_lt_ofReal_iff ht_hat_pos).mpr ht_lt)
      · exact (hloc_ext t ⟨ht_ge, ht.2⟩).1
    · rcases le_or_gt t t₁ with ht_le1 | ht_gt1
      · exact (hinit_le t ⟨ht.1, ht_le1⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · rcases lt_or_ge t t_hat with ht_lt | ht_ge
        · have ht_ball : t ∈ Metric.ball t_hat δ ∩ Set.Iio t_hat := by
            refine ⟨?_, ht_lt⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
            linarith
          exact (hδ ht_ball).le.trans
            (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))
        · exact (hloc_ext t ⟨ht_ge, ht.2⟩).2.trans
            (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
  have hle_hat : ENNReal.ofReal (t_hat + τ_ext) ≤ T_hat :=
    le_iSup₂ (f := fun T (_ : T ∈ S) ↦ ENNReal.ofReal T) (t_hat + τ_ext) hmem_ext
  have hgt_hat : T_hat < ENNReal.ofReal (t_hat + τ_ext) := by
    rw [← ht_hat_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact hgt_hat.not_ge hle_hat

/-- **Theorem 4.9 (`thrm:Lp invariance positive`, `main.tex:846-853`)** stated directly with
the Proposition 2.4 admissibility hypotheses on `p` and `F`. -/
theorem lp_invariance_positive_of_admissible {d : ℕ} {k : DomainKind} {pExp : ℝ≥0∞}
    (hp_gt : 1 < pExp) {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp : IsAdmissibleReaction p) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_cont : Continuous (Function.uncurry F)) (hF2 : SatisfiesA2Prime F)
    (hF3 : SatisfiesA3Prime F) (hF_bdd : SatisfiesBoundedRateNonneg k F)
    (hf4 : SatisfiesA4p d k (specificReaction p F) pExp)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} (hν : IsAcNonnegLp d k pExp ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ) :
    ∃ T_hat : ℝ≥0∞,
      ENNReal.ofReal t₀ < T_hat ∧
      T_hat ≤ Tstar ∧
      (∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < T_hat → IsAcNonnegLp d k pExp (μ t)) ∧
      (∀ T : ℝ, t₀ < T → ENNReal.ofReal T < T_hat →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ T,
          measureLpENorm d k pExp (μ t) ≤ ENNReal.ofReal M) ∧
      (T_hat < Tstar →
        Filter.limsup (fun t ↦ measureLpENorm d k pExp (μ t)) (𝓝[<] T_hat.toReal) = ⊤) :=
  lp_invariance_positive hp_gt hv (isAdmissibleReaction_specificReaction hp hF_cont hF2 hF3)
    hp_nonneg hF_bdd hf4 ht₀ hν hμ

/-- Combined maximal well-posedness, global positivity preservation (`thrm:positivity`), and
maximal-interval $L^p_+(\lambda)$ invariance (`thrm:Lp invariance positive`) for Problem (P). -/
theorem existsUnique_maximal_mildSolution_lp_invariance {d : ℕ} {k : DomainKind} {pExp : ℝ≥0∞}
    (hp_gt : 1 < pExp) {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp : IsAdmissibleReaction p) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_cont : Continuous (Function.uncurry F)) (hF2 : SatisfiesA2Prime F)
    (hF3 : SatisfiesA3Prime F) (hF_bdd : SatisfiesBoundedRateNonneg k F)
    (hf4 : SatisfiesA4p d k (specificReaction p F) pExp)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {ν : FortetMourierMeasure (DomainType d k)} (hν : IsAcNonnegLp d k pExp ν) :
    ∃ Tstar : ℝ≥0∞, ∃ μ : ℝ → FortetMourierMeasure (DomainType d k),
      IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ ∧
      (∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < Tstar → 0 ≤ μ t) ∧
      ∃ T_hat : ℝ≥0∞,
        ENNReal.ofReal t₀ < T_hat ∧
        T_hat ≤ Tstar ∧
        (∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < T_hat → IsAcNonnegLp d k pExp (μ t)) ∧
        (∀ T : ℝ, t₀ < T → ENNReal.ofReal T < T_hat →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ T,
            measureLpENorm d k pExp (μ t) ≤ ENNReal.ofReal M) ∧
        (T_hat < Tstar →
          Filter.limsup (fun t ↦ measureLpENorm d k pExp (μ t)) (𝓝[<] T_hat.toReal) = ⊤) := by
  have hf := isAdmissibleReaction_specificReaction hp hF_cont hF2 hF3
  obtain ⟨Tstar, μ, hμ, _, _, _⟩ := existsUnique_maximal_mildSolution hv hf ht₀ ν
  have hν_nn : 0 ≤ ν := (isAcNonnegLp_iff_isAcSignedLp_and_nonneg.mp hν).2
  exact ⟨Tstar, μ, hμ, nonneg_of_boundedRateNonneg hv hf hp_nonneg hF_bdd ht₀ hν_nn hμ,
    lp_invariance_positive hp_gt hv hf hp_nonneg hF_bdd hf4 ht₀ hν hμ⟩

end Papers.arxiv_2501_18026

end
