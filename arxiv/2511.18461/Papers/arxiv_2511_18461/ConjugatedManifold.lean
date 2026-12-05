module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_18461.LyapunovPerronTracking

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Conjugated Inertial Manifolds $\widetilde{\mathscr{M}} = T^{-1}(\mathscr{M})$

Extends `LyapunovPerronTracking.lean` with Step 4 of Theorems 4.1–4.2 of Wu and Shu
(`arXiv:2511.18461v1`): the conjugated graph map
$\tilde{\psi}(z_0, \xi) = e^{z_0}\psi(e^{-z_0}\xi)$, Lipschitz constant invariance, random-set
measurability, forward invariance under `expConjugateFlow`, and asymptotic completeness (`3-4.9`)
under right-continuous sublinear driving paths $z$.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Theorem 4.1 Step 4 conjugated manifold (`\label{3-4.9}`, lines 639–668):
    `conjGraphMap`, `lipschitzWith_conjGraphMap`, `randomGraphSet_conjGraphMap`,
    `isRandomSet_conjGraph`, `isInvariantRandomSet_conjGraph`,
    `hasAsymptoticCompleteness_conjGraph`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Step 4: Conjugated Lipschitz Inertial Manifold $\widetilde{\mathscr{M}}$ -/

section ConjugatedManifold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conjugated graph map $\tilde{\psi}(z_0, \xi) = e^{z_0} \psi(e^{-z_0} \xi)$ (Step 4,
line 644). -/
noncomputable def conjGraphMap {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    (z₀ : ℝ) (ψ : lowModeSubspace A σ N → highModeSubspace A σ N)
    (ξ : lowModeSubspace A σ N) : highModeSubspace A σ N :=
  Real.exp z₀ • ψ (Real.exp (-z₀) • ξ)

lemma conjGraphMap_def {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    (z₀ : ℝ) (ψ : lowModeSubspace A σ N → highModeSubspace A σ N)
    (ξ : lowModeSubspace A σ N) :
    conjGraphMap z₀ ψ ξ = Real.exp z₀ • ψ (Real.exp (-z₀) • ξ) := by rfl

theorem lipschitzWith_conjGraphMap {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    (z₀ : ℝ) {ψ : lowModeSubspace A σ N → highModeSubspace A σ N} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) : LipschitzWith K (conjGraphMap z₀ ψ) :=
  LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, conjGraphMap_def, conjGraphMap_def, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos z₀)]
    calc Real.exp z₀ * ‖ψ (Real.exp (-z₀) • ξ₁) - ψ (Real.exp (-z₀) • ξ₂)‖
        ≤ Real.exp z₀ * ((K : ℝ) * ‖Real.exp (-z₀) • ξ₁ - Real.exp (-z₀) • ξ₂‖) :=
          mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hψ.dist_le_mul _ _)
            (Real.exp_nonneg z₀)
      _ = (K : ℝ) * ‖ξ₁ - ξ₂‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-z₀))]
          rw [mul_left_comm, ← mul_assoc (Real.exp z₀), ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, one_mul]

/-- Graph identity $T^{-1}(\omega, \mathscr{M}(\omega)) = \mathrm{graph}(\tilde{\psi}(\omega))$
(Step 4, lines 641–645). -/
theorem randomGraphSet_conjGraphMap {Ω : Type*} {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    (z₀ : Ω → ℝ) (ψ : Ω → lowModeSubspace A σ N → highModeSubspace A σ N) (ω : Ω) :
    randomGraphSet (fun ω' ξ ↦ conjGraphMap (z₀ ω') (ψ ω') ξ) ω =
      (fun x : FractionalPowerSpace A σ ↦ Real.exp (z₀ ω) • x) '' randomGraphSet ψ ω := by
  ext y
  simp only [Set.mem_image, mem_randomGraphSet_iff]
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨(Real.exp (-z₀ ω) • ξ : lowModeSubspace A σ N) +
      (ψ ω (Real.exp (-z₀ ω) • ξ) : FractionalPowerSpace A σ), ⟨Real.exp (-z₀ ω) • ξ, rfl⟩, ?_⟩
    simp only [conjGraphMap_def, SetLike.val_smul, smul_add, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩
    refine ⟨Real.exp (z₀ ω) • ξ, ?_⟩
    simp only [conjGraphMap_def, SetLike.val_smul, smul_add, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul]

theorem isRandomSet_conjGraph {Ω : Type*} [MeasurableSpace Ω]
    {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ} {z₀ : Ω → ℝ}
    {ψ : Ω → lowModeSubspace A σ N → highModeSubspace A σ N}
    (hz₀ : Measurable z₀)
    (hψ_cont : ∀ ω, Continuous (ψ ω))
    (hψ_meas : Measurable (Function.uncurry ψ)) :
    IsRandomSet (randomGraphSet fun ω ξ ↦ conjGraphMap (z₀ ω) (ψ ω) ξ) := by
  have hm_cont : ∀ ω, Continuous (fun ξ ↦ conjGraphMap (z₀ ω) (ψ ω) ξ) := fun ω ↦ by
    simp_rw [conjGraphMap_def]
    exact ((hψ_cont ω).comp (continuous_id.const_smul (Real.exp (-z₀ ω)))).const_smul
      (Real.exp (z₀ ω))
  have hm_meas : ∀ ξ : lowModeSubspace A σ N,
      Measurable (fun ω ↦ (conjGraphMap (z₀ ω) (ψ ω) ξ : FractionalPowerSpace A σ)) := fun ξ ↦ by
    have h1 : Measurable (fun ω ↦ Real.exp (z₀ ω)) := Real.continuous_exp.measurable.comp hz₀
    have h2 : Measurable (fun ω ↦ (ω, Real.exp (-z₀ ω) • ξ)) :=
      measurable_id.prodMk ((Real.continuous_exp.measurable.comp hz₀.neg).smul measurable_const)
    exact continuous_subtype_val.measurable.comp (h1.smul (hψ_meas.comp h2))
  exact
    { nonempty := nonempty_randomGraphSet _
      isClosed := fun ω ↦ isClosed_randomGraphSet (projPSub A σ N) (projPSub_coe_low A σ N)
        (projPSub_coe_high A σ N) hm_cont ω
      measurable_infDist := fun x ↦ measurable_infDist_randomGraphSet hm_cont hm_meas x }

/-- Forward invariance of the conjugated manifold under `expConjugateFlow`
(Step 4, lines 646–652). -/
theorem isInvariantRandomSet_conjGraph {Ω : Type*} [MeasurableSpace Ω]
    {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ} {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → FractionalPowerSpace A σ → FractionalPowerSpace A σ}
    {z₀ : Ω → ℝ} {ψ : Ω → lowModeSubspace A σ N → highModeSubspace A σ N}
    (hz₀ : Measurable z₀) (hψ_cont : ∀ ω, Continuous (ψ ω))
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hinv : IsInvariantRandomSet θ φ (randomGraphSet ψ)) :
    IsInvariantRandomSet θ (expConjugateFlow z₀ φ θ)
      (randomGraphSet fun ω ξ ↦ conjGraphMap (z₀ ω) (ψ ω) ξ) where
  toIsRandomSet := isRandomSet_conjGraph hz₀ hψ_cont hψ_meas
  forward_invariant t ω x hx := by
    rw [randomGraphSet_conjGraphMap] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    refine ⟨φ t ω y, hinv.forward_invariant t ω y hy, ?_⟩
    simp only [expConjugateFlow_def, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul]

/-- Countable rational supremum
$\sup_{q \in \mathbb{Q}_{\ge 0}} \exp(z(q) - z(0) + \int_0^q z - b q)$ for Step 4 asymptotic
completeness under right-continuous sublinear paths $z$. -/
noncomputable def expPathTailBound (b : ℝ) (z : ℝ → ℝ) : ℝ :=
  (⨆ q : {q : ℚ // (0 : ℚ) ≤ q},
    ENNReal.ofReal (Real.exp
      (z (q.1 : ℝ) - z 0 + (∫ r in (0 : ℝ)..(q.1 : ℝ), z r) - b * (q.1 : ℝ)))).toReal

theorem expPathTailBound_pos_and_ge {b : ℝ} (hb : 0 < b) {z : ℝ → ℝ}
    (hz : LocallyIntegrable z volume)
    (hz_rc : ∀ t ≥ 0, ContinuousWithinAt z (Set.Ici t) t)
    (hz_bdd : ∀ T ≥ 0, BddAbove (z '' Set.Icc 0 T))
    (hz_sublin : Tendsto (fun t : ℝ ↦ z t / t) atTop (𝓝 0))
    (hz_avg : Tendsto (fun t : ℝ ↦ (∫ r in (0 : ℝ)..t, z r) / t) atTop (𝓝 0)) :
    0 < expPathTailBound b z ∧
      ∀ t ≥ 0,
        Real.exp (z t - z 0 + (∫ r in (0 : ℝ)..t, z r) - b * t) ≤ expPathTailBound b z := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (z t - z 0 + (∫ r in (0 : ℝ)..t, z r) - b * t)
  have hf_rc : ∀ t ≥ 0, ContinuousWithinAt f (Set.Ici t) t := fun t ht ↦
    ((((hz_rc t ht).sub continuousWithinAt_const).add
      ((intervalIntegral.continuous_primitive
        (fun a c ↦ intervalIntegrable_of_locallyIntegrable hz a c) 0).continuousWithinAt)).sub
      (continuousWithinAt_const.mul continuousWithinAt_id)).rexp
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hz_sublin) (b / 2) (half_pos hb)
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hz_avg) (b / 2) (half_pos hb)
  set T : ℝ := max (max T₁ T₂) 1
  have hT0 : 0 ≤ T := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨Mz, hMz⟩ := hz_bdd T hT0
  obtain ⟨Mi, hMi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn
    (intervalIntegral.continuous_primitive
      (fun a c ↦ intervalIntegrable_of_locallyIntegrable hz a c) 0).continuousOn |>.bddAbove
  set M := max (Real.exp (Mz - z 0 + Mi)) (Real.exp (-z 0))
  have hM_bound : ∀ t ≥ 0, f t ≤ M := fun t ht ↦ by
    by_cases htT : t ≤ T
    · refine le_trans ?_ (le_max_left _ _)
      refine Real.exp_le_exp.mpr ?_
      have h1 : z t ≤ Mz := hMz ⟨t, ⟨ht, htT⟩, rfl⟩
      have h2 : ∫ r in (0 : ℝ)..t, z r ≤ Mi := hMi ⟨t, ⟨ht, htT⟩, rfl⟩
      nlinarith
    · push Not at htT
      have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) htT.le
      have h1 := hT₁ t ((le_max_left T₁ T₂).trans ((le_max_left _ 1).trans htT.le))
      rw [Real.dist_eq, sub_zero] at h1
      have hz1 : z t ≤ (b / 2) * t := (div_le_iff₀ ht_pos).mp ((le_abs_self _).trans h1.le)
      have h2 := hT₂ t ((le_max_right T₁ T₂).trans ((le_max_left _ 1).trans htT.le))
      rw [Real.dist_eq, sub_zero] at h2
      have hi1 : ∫ r in (0 : ℝ)..t, z r ≤ (b / 2) * t :=
        (div_le_iff₀ ht_pos).mp ((le_abs_self _).trans h2.le)
      exact (Real.exp_le_exp.mpr (by linarith)).trans (le_max_right _ _)
  have hsup_ne_top : (⨆ q : {q : ℚ // (0 : ℚ) ≤ q}, ENNReal.ofReal (f q.1)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (hM_bound q.1 (by exact_mod_cast q.2)))
  have hge_q : ∀ q : {q : ℚ // (0 : ℚ) ≤ q}, f q.1 ≤ expPathTailBound b z := fun q ↦ by
    dsimp only [f]
    rw [expPathTailBound, ← ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact ENNReal.toReal_mono hsup_ne_top
      (le_iSup (fun r : {q : ℚ // (0 : ℚ) ≤ q} ↦ ENNReal.ofReal (f r.1)) q)
  have hpos : 0 < expPathTailBound b z := by
    have h0 := hge_q ⟨0, le_rfl⟩
    simp only [f, Rat.cast_zero, sub_self, intervalIntegral.integral_same, add_zero, mul_zero,
      Real.exp_zero] at h0
    linarith
  refine ⟨hpos, fun t ht ↦ ?_⟩
  have hq_ex : ∀ n : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right t (by positivity))
  choose q hq_gt hq_lt using hq_ex
  have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Set.Ici t] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [one_div, add_zero] using
          (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le))
      (Eventually.of_forall fun n ↦ (hq_gt n).le)
  exact le_of_tendsto ((hf_rc t ht).tendsto.comp hq_tend)
    (Eventually.of_forall fun n ↦ hge_q ⟨q n, by exact_mod_cast (ht.trans (hq_gt n).le)⟩)

theorem measurable_expPathTailBound {Ω : Type*} [MeasurableSpace Ω] (b : ℝ)
    {z : Ω → ℝ → ℝ} (hz_meas : Measurable (Function.uncurry z)) :
    Measurable (fun ω ↦ expPathTailBound b (z ω)) :=
  Measurable.ennreal_toReal (Measurable.iSup fun q ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((((hz_meas.comp (measurable_id.prodMk (measurable_const (a := (q.1 : ℝ))))).sub
          (hz_meas.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ)))))).add
        ((measurable_intervalIntegral_zero hz_meas).comp
          (measurable_id.prodMk (measurable_const (a := (q.1 : ℝ)))))).sub
        (measurable_const (a := b * (q.1 : ℝ))))))

/-- Step 4 (`\label{3-4.9}`): asymptotic completeness of the conjugated manifold
$\widetilde{\mathscr{M}} = T^{-1}(\mathscr{M})$ under `expConjugateFlow`, using the exact
time-dependent factor $e^{z(\theta_t \omega) - z(\omega)}$ and right-continuous sublinear $z$. -/
theorem hasAsymptoticCompleteness_conjGraph {Ω : Type*} [MeasurableSpace Ω]
    (A : DiscretePositiveOperator H) {σ L μ' : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
    {β : ℝ} {θ : ℝ → Ω → Ω} {z : Ω → ℝ → ℝ}
    {φ : ℝ≥0 → Ω → FractionalPowerSpace A σ → FractionalPowerSpace A σ}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz_meas : Measurable (Function.uncurry z)) (hz_loc : ∀ ω, LocallyIntegrable (z ω) volume)
    (hz_shift : ∀ (t : ℝ≥0) ω, z (θ (t : ℝ) ω) 0 = z ω (t : ℝ))
    (hz_rc : ∀ ω t, 0 ≤ t → ContinuousWithinAt (z ω) (Set.Ici t) t)
    (hz_bdd : ∀ ω T, 0 ≤ T → BddAbove (z ω '' Set.Icc 0 T))
    (hz_sublin : ∀ ω, Tendsto (fun t : ℝ ↦ z ω t / t) atTop (𝓝 0))
    (hz_avg : ∀ ω, Tendsto (fun t : ℝ ↦ (∫ r in (0 : ℝ)..t, z ω r) / t) atTop (𝓝 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (hle : lpContractionConst A σ L N β ≤ μ') (hμ'1 : μ' < 1)
    (hφ_meas : Measurable (fun p : (ℝ≥0 × Ω) × FractionalPowerSpace A σ ↦ φ p.1.1 p.1.2 p.2))
    (hφ_cont : ∀ ω x, ContinuousOn (fun t : ℝ ↦ φ (Real.toNNReal t) ω x) (Set.Ici 0))
    (hφ_mild : ∀ ω x (t : ℝ), 0 ≤ t →
      φ (Real.toNNReal t) ω x =
        Real.exp (∫ r in (0 : ℝ)..t, z ω r) • expNegAOnFrac A σ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z ω r) •
          expNegAFromH A σ (t - s) (conjDrift (z ω) F s (φ (Real.toNNReal s) ω x)))
    (hφ_int : ∀ ω x (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun s ↦ Real.exp (∫ r in s..t, z ω r) •
        expNegAFromH A σ (t - s) (conjDrift (z ω) F s (φ (Real.toNNReal s) ω x))) volume 0 t)
    (hφ_uniq : ∀ ω (v : ℝ → FractionalPowerSpace A σ), ContinuousOn v (Set.Ici 0) →
      (∀ t ≥ 0, v t = Real.exp (∫ r in (0 : ℝ)..t, z ω r) • expNegAOnFrac A σ t (v 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z ω r) •
          expNegAFromH A σ (t - s) (conjDrift (z ω) F s (v s))) →
      ∀ t : ℝ≥0, v (t : ℝ) = φ t ω (v 0)) :
    HasAsymptoticCompleteness (expConjugateFlow (fun ω ↦ z ω 0) φ θ)
      (randomGraphSet fun ω ξ ↦
        conjGraphMap (z ω 0) (lpGraphMap A hN hF (hz_loc ω) hβ hcontr) ξ) := by
  have hβ_pos : 0 < β := lt_trans (A.eig_pos (N - 1)) hβ.1
  have h1μ_pos : 0 < 1 - μ' := sub_pos.mpr hμ'1
  have hz0_m : Measurable (fun ω ↦ z ω 0) :=
    hz_meas.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  rw [hasAsymptoticCompleteness_iff]
  refine ⟨β / 2, half_pos hβ_pos, fun ω ↦ expPathTailBound (β / 2) (z ω) * (1 - μ')⁻¹,
    (measurable_expPathTailBound (β / 2) hz_meas).mul measurable_const,
    fun ω ↦ mul_pos (expPathTailBound_pos_and_ge (half_pos hβ_pos) (hz_loc ω) (hz_rc ω)
      (hz_bdd ω) (hz_sublin ω) (hz_avg ω)).1 (inv_pos.mpr h1μ_pos),
    fun x ↦ ?_⟩
  let y : Ω → FractionalPowerSpace A σ := fun ω ↦ Real.exp (-z ω 0) • x
  let u_ref : Ω → ℝ → FractionalPowerSpace A σ := fun ω t ↦ φ (Real.toNNReal t) ω (y ω)
  have hu_meas : Measurable (Function.uncurry u_ref) :=
    hφ_meas.comp (((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
      measurable_fst).prodMk
      ((Real.continuous_exp.measurable.comp (hz0_m.comp measurable_fst).neg).smul
        measurable_const))
  let y_tilde : Ω → FractionalPowerSpace A σ :=
    fun ω ↦ lpTrackPoint A hN hF (hz_loc ω) (hφ_cont ω (y ω)) hβ hcontr (y ω)
  let x_tilde : Ω → FractionalPowerSpace A σ := fun ω ↦ Real.exp (z ω 0) • y_tilde ω
  have hy_m : Measurable y := (Real.continuous_exp.measurable.comp hz0_m.neg).smul measurable_const
  have hy_tilde_m : Measurable y_tilde :=
    measurable_lpTrackPoint_map A hN hF hz_meas hz_loc hu_meas (fun ω ↦ hφ_cont ω (y ω)) hy_m
      hβ hcontr
  refine ⟨x_tilde, fun ω ↦ ?_,
    continuous_norm.measurable.comp (measurable_const.sub
      ((Real.continuous_exp.measurable.comp hz0_m).smul hy_tilde_m)),
    fun t ω ↦ ?_⟩
  · rw [randomGraphSet_conjGraphMap]
    exact ⟨y_tilde ω, mem_randomGraphSet_iff.mpr ⟨projPSub A σ N _,
      (lpTrackPoint_properties A hN hF (hz_loc ω) (hφ_cont ω (y ω)) hβ hcontr (y ω)).1⟩, rfl⟩
  · have hprop := lpTrackPoint_properties A hN hF (hz_loc ω) (hφ_cont ω (y ω)) hβ hcontr (y ω)
    set φ_star := (twoSidedFixedPoint A hN hF (hz_loc ω) (hφ_cont ω (y ω)) hβ hcontr (y ω)).2
    set v : ℝ → FractionalPowerSpace A σ := fun r ↦ fromWeightedFwd β (z ω) φ_star r + u_ref ω r
    have hu0 : u_ref ω 0 = y ω := by simpa [u_ref] using hφ_mild ω (y ω) 0 le_rfl
    have hv0 : v 0 = y_tilde ω := by simp only [v, fromWeightedFwd_zero, hu0, hprop.2.1]; abel
    have hv_cont : ContinuousOn v (Set.Ici 0) :=
      (continuousOn_fromWeightedFwd β (hz_loc ω) φ_star).add (hφ_cont ω (y ω))
    have hv_mild : ∀ r ≥ 0, v r = Real.exp (∫ q in (0 : ℝ)..r, z ω q) • expNegAOnFrac A σ r (v 0) +
        ∫ s in (0 : ℝ)..r, Real.exp (∫ q in s..r, z ω q) •
          expNegAFromH A σ (r - s) (conjDrift (z ω) F s (v s)) := by
      intro r hr
      have h0 : φ (Real.toNNReal 0) ω (y ω) = y ω := by simpa [u_ref] using hu0
      have h1 := fwdFixedPoint_add_isMildSol A hN hF (hz_loc ω) (hφ_cont ω (y ω)) hβ hcontr
        (projQ A σ N (y_tilde ω - y ω)) (fun s hs ↦ by rw [h0]; exact hφ_mild ω (y ω) s hs)
        (hφ_int ω (y ω)) r hr
      have heq0 : φ_star ⟨0, le_rfl⟩ + u_ref ω 0 = y_tilde ω := by rw [hu0, hprop.2.1]; abel
      rw [← hprop.2.2, heq0, ← hv0] at h1; exact h1
    have hvt : v (t : ℝ) = φ t ω (y_tilde ω) := by rw [← hv0]; exact hφ_uniq ω v hv_cont hv_mild t
    have hdiff_u : φ t ω (y ω) - φ t ω (y_tilde ω) =
        -(fromWeightedFwd β (z ω) φ_star (t : ℝ)) := by
      have hu_t : u_ref ω (t : ℝ) = φ t ω (y ω) := by simp [u_ref]
      rw [← hvt]; simp only [v, hu_t]; abel
    have hy_norm : ‖y ω - y_tilde ω‖ = Real.exp (-z ω 0) * ‖x - x_tilde ω‖ := by
      have heq : y ω - y_tilde ω = Real.exp (-z ω 0) • (x - x_tilde ω) := by
        simp only [y, x_tilde, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hconj_diff : expConjugateFlow (fun ω' ↦ z ω' 0) φ θ t ω x -
        expConjugateFlow (fun ω' ↦ z ω' 0) φ θ t ω (x_tilde ω) =
        Real.exp (z ω (t : ℝ)) • (φ t ω (y ω) - φ t ω (y_tilde ω)) := by
      simp only [expConjugateFlow_def, hz_shift t ω, y, x_tilde, smul_smul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_smul, smul_sub]
    have htail := (expPathTailBound_pos_and_ge (half_pos hβ_pos) (hz_loc ω) (hz_rc ω) (hz_bdd ω)
      (hz_sublin ω) (hz_avg ω)).2 t t.2
    have hnorm_φ := norm_twoSidedFixedPoint_snd_le A hN hF (hz_loc ω) (hφ_cont ω (y ω))
      hβ hcontr hle hμ'1 (y ω)
    rw [hconj_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hdiff_u, norm_neg]
    calc Real.exp (z ω (t : ℝ)) * ‖fromWeightedFwd β (z ω) φ_star (t : ℝ)‖
        ≤ Real.exp (z ω (t : ℝ)) * ((lpWeight β (z ω) (t : ℝ))⁻¹ * ‖φ_star‖) :=
          mul_le_mul_of_nonneg_left (norm_fromWeightedFwd_le β (z ω) φ_star t.2) (Real.exp_nonneg _)
      _ ≤ Real.exp (z ω (t : ℝ)) *
            ((lpWeight β (z ω) (t : ℝ))⁻¹ *
              ((1 - μ')⁻¹ * (Real.exp (-z ω 0) * ‖x - x_tilde ω‖))) := by
          rw [← hy_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_φ (inv_nonneg.mpr (lpWeight_nonneg _ _ _)))
            (Real.exp_nonneg _)
      _ = (Real.exp (z ω (t : ℝ) - z ω 0 + (∫ r in (0 : ℝ)..(t : ℝ), z ω r) -
              (β / 2) * (t : ℝ)) * Real.exp (-(β / 2) * (t : ℝ))) *
            ((1 - μ')⁻¹ * ‖x - x_tilde ω‖) := by
          rw [lpWeight_def, ← Real.exp_neg]
          have hexp : Real.exp (z ω (t : ℝ)) *
              (Real.exp (-(β * (t : ℝ) - ∫ r in (0 : ℝ)..(t : ℝ), z ω r)) * Real.exp (-z ω 0)) =
              Real.exp (z ω (t : ℝ) - z ω 0 + (∫ r in (0 : ℝ)..(t : ℝ), z ω r) -
                (β / 2) * (t : ℝ)) * Real.exp (-(β / 2) * (t : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (z ω (t : ℝ)) *
                (Real.exp (-(β * (t : ℝ) - ∫ r in (0 : ℝ)..(t : ℝ), z ω r)) *
                  ((1 - μ')⁻¹ * (Real.exp (-z ω 0) * ‖x - x_tilde ω‖)))
              = (Real.exp (z ω (t : ℝ)) *
                  (Real.exp (-(β * (t : ℝ) - ∫ r in (0 : ℝ)..(t : ℝ), z ω r)) *
                    Real.exp (-z ω 0))) * ((1 - μ')⁻¹ * ‖x - x_tilde ω‖) := by ring
            _ = _ := by rw [hexp]
      _ ≤ (expPathTailBound (β / 2) (z ω) * Real.exp (-(β / 2) * (t : ℝ))) *
            ((1 - μ')⁻¹ * ‖x - x_tilde ω‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail (Real.exp_nonneg _))
            (mul_nonneg (inv_nonneg.mpr h1μ_pos.le) (norm_nonneg _))
      _ = (expPathTailBound (β / 2) (z ω) * (1 - μ')⁻¹) * Real.exp (-(β / 2) * (t : ℝ)) *
            ‖x - x_tilde ω‖ := by ring

end ConjugatedManifold

end Papers.arxiv_2511_18461
