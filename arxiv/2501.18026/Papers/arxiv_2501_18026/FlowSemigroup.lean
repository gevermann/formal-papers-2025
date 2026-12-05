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

public import Papers.arxiv_2501_18026.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flow Markov Semigroup, Admissible Reactions, and $L^p$ Invariance

Formalizes Lemma 4.1 (`lem:strong continuity Pt`) on weak and locally Lipschitz strong continuity
of the flow Markov operators $P^v_{s,t}$, Proposition 2.4 on admissible reaction maps of the
form $p_t(\mu) + F_t(\mu)\cdot\mu$, and the Lemma 4.2 / Proposition 4.1 $L^p$ pushforward norm
bridges for `flowMarkov`, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ## Section 1: Continuity of the Flow Markov Semigroup (Lemma 4.1) -/

private theorem integral_boundedContinuous_sub {X : Type*} [MeasurableSpace X]
    (μ : FortetMourierMeasure X) {f g : X → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    μ.integral f - μ.integral g = μ.integral (fun x ↦ f x - g x) := by
  obtain ⟨C, hC⟩ := hg_bdd
  rw [show (fun x ↦ f x - g x) = f + (-g) from rfl,
    μ.integral_add_right hf_meas hf_bdd hg_meas.neg ⟨C, fun x ↦ by simpa using hC x⟩,
    show (-g) = (fun x ↦ -g x) from rfl, μ.integral_neg_right, sub_eq_add_neg]

/-- Weak continuity of `t ↦ flowMarkov v hv t₀ t μ` on `ℝ` against bounded continuous test
functions. -/
theorem flowMarkov_weak_continuous {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (t₀ : ℝ) (μ : FortetMourierMeasure (DomainType d k))
    (g : BoundedContinuousFunction (DomainType d k) ℝ) :
    Continuous fun t ↦ (flowMarkov v hv t₀ t μ).integral g := by
  have heq : (fun t ↦ (flowMarkov v hv t₀ t μ).integral g) = fun t ↦
      ∫ x, g (velocityFlow v hv t₀ t x) ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, g (velocityFlow v hv t₀ t x) ∂μ.toSignedMeasure.toJordanDecomposition.negPart :=
    funext fun t ↦ by
      rw [integral_flowMarkov v hv t₀ t μ g.continuous.measurable ⟨‖g‖, g.norm_coe_le_norm⟩,
        FortetMourierMeasure.integral_def]; rfl
  have hpart : ∀ (ρ : Measure (DomainType d k)) [IsFiniteMeasure ρ],
      Continuous fun t ↦ ∫ x, g (velocityFlow v hv t₀ t x) ∂ρ := fun ρ _ ↦
    continuous_of_dominated (bound := fun _ ↦ ‖g‖)
      (fun t ↦ (g.continuous.comp ((continuous_velocityFlow hv).comp
        ((continuous_const.prodMk continuous_const).prodMk continuous_id))).aestronglyMeasurable)
      (fun _ ↦ Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _) (integrable_const ‖g‖)
      (Eventually.of_forall fun _ ↦ g.continuous.comp ((continuous_velocityFlow hv).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  rw [heq]; exact (hpart _).sub (hpart _)

/-- **Lemma 4.1 (i)**: weak continuity of `t ↦ flowMarkov v hv t₀ t μ` on `Set.Ici t₀` against
bounded continuous test functions. -/
theorem flowMarkov_weak_continuousOn {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (t₀ : ℝ) (μ : FortetMourierMeasure (DomainType d k))
    (g : BoundedContinuousFunction (DomainType d k) ℝ) :
    ContinuousOn (fun t ↦ (flowMarkov v hv t₀ t μ).integral g) (Set.Ici t₀) :=
  (flowMarkov_weak_continuous hv t₀ μ g).continuousOn

/-- Displacement bound in Fortet–Mourier norm for `flowMarkov v hv s t μ - μ`. -/
theorem norm_flowMarkov_sub_self_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (μ : FortetMourierMeasure (DomainType d k)) :
    ‖flowMarkov v hv s t μ - μ‖ ≤
      (∫ τ in min s t..max s t, velocitySupNorm v τ.toNNReal) * μ.tvNorm := by
  have hint_nn : 0 ≤ ∫ τ in min s t..max s t, velocitySupNorm v τ.toNNReal :=
    intervalIntegral.integral_nonneg min_le_max fun τ _ ↦ velocitySupNorm_nonneg v hv τ.toNNReal
  refine (FortetMourierMeasure.norm_le_iff (mul_nonneg hint_nn μ.tvNorm_nonneg)).mpr fun f hf ↦ ?_
  rw [FortetMourierMeasure.integral_sub_boundedLipschitz,
    integral_flowMarkov v hv s t μ f.continuous.measurable ⟨‖f‖, f.norm_apply_le⟩,
    integral_boundedContinuous_sub μ
      (f.continuous.comp (lipschitzWith_velocityFlow_any hv s t).continuous).measurable
      ⟨‖f‖, fun _ ↦ f.norm_apply_le _⟩ f.continuous.measurable ⟨‖f‖, f.norm_apply_le⟩]
  refine (μ.abs_integral_le_tvNorm_mul hint_nn fun x ↦ ?_).trans_eq (mul_comm _ _)
  rw [← Real.dist_eq]
  exact (f.dist_apply_le_lipConst_mul_dist _ _).trans ((mul_le_mul (f.lipConst_le_norm.trans hf)
    (dist_velocityFlow_self_any_le hv s t x) dist_nonneg zero_le_one).trans_eq (one_mul _))

private theorem integral_velocitySupNorm_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a b M : ℝ} (hM : ∀ r ∈ Set.Icc a b, velocitySupNorm v r.toNNReal ≤ M)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ∫ τ in min s t..max s t, velocitySupNorm v τ.toNNReal ≤ M * |t - s| := by
  have hcont : Continuous fun τ : ℝ ↦ velocitySupNorm v τ.toNNReal :=
    (continuous_velocitySupNorm v hv).comp continuous_real_toNNReal
  refine (intervalIntegral.integral_mono_on min_le_max (hcont.intervalIntegrable _ _)
    intervalIntegrable_const fun τ hτ ↦
      hM τ (Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2) hτ)).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, max_sub_min_eq_abs, abs_sub_comm]

private theorem norm_flowMarkov_sub_flowMarkov_le_sharp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (t₀ : ℝ) {a b M : ℝ} (hM : ∀ r ∈ Set.Icc a b, velocitySupNorm v r.toNNReal ≤ M)
    (μ : FortetMourierMeasure (DomainType d k)) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    ‖flowMarkov v hv t₀ t μ - flowMarkov v hv t₀ s μ‖ ≤ M * μ.tvNorm * |t - s| := by
  rw [← flowMarkov_comp_apply v hv t₀ s t μ]
  have h1 := norm_flowMarkov_sub_self_le hv s t (flowMarkov v hv t₀ s μ)
  rw [tvNorm_flowMarkov_eq] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_right
    (integral_velocitySupNorm_le hv hM hs ht) μ.tvNorm_nonneg)).trans_eq (by ring)

/-- **Lemma 4.1 (ii)** (explicit uniform sup-bound `M` form): local Lipschitz estimate for
`t ↦ flowMarkov v hv t₀ t μ` on `[a, b] ⊂ [t₀, ∞)`. -/
theorem norm_flowMarkov_sub_flowMarkov_le_of_bound {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {t₀ a b : ℝ} (ht₀ : t₀ ≤ a) {M : ℝ} (hM : ∀ r ∈ Set.Icc a b, velocitySupNorm v r.toNNReal ≤ M)
    (μ : FortetMourierMeasure (DomainType d k)) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    ‖flowMarkov v hv t₀ t μ - flowMarkov v hv t₀ s μ‖ ≤
      M * velocityFlowLipBound v t₀ b * μ.tvNorm * |t - s| := by
  have hM0 : 0 ≤ M := (velocitySupNorm_nonneg v hv s.toNNReal).trans (hM s hs)
  have hL : 1 ≤ velocityFlowLipBound v t₀ b :=
    one_le_velocityFlowLipBound hv (ht₀.trans (hs.1.trans hs.2))
  refine (norm_flowMarkov_sub_flowMarkov_le_sharp hv t₀ hM μ hs ht).trans ?_
  have := le_mul_of_one_le_right hM0 hL; have := μ.tvNorm_nonneg; gcongr

/-- **Lemma 4.1 (ii)** (explicit `sSup` constant form): local Lipschitz estimate for
`t ↦ flowMarkov v hv t₀ t μ` on `[a, b] ⊂ [t₀, ∞)`. -/
theorem norm_flowMarkov_sub_flowMarkov_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {t₀ a b : ℝ} (ht₀ : t₀ ≤ a) (μ : FortetMourierMeasure (DomainType d k))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ‖flowMarkov v hv t₀ t μ - flowMarkov v hv t₀ s μ‖ ≤
      sSup ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b) *
        velocityFlowLipBound v t₀ b * μ.tvNorm * |t - s| :=
  have hbdd : BddAbove ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b) :=
    (isCompact_Icc.image ((continuous_velocitySupNorm v hv).comp
      continuous_real_toNNReal)).bddAbove
  norm_flowMarkov_sub_flowMarkov_le_of_bound hv ht₀
    (fun r hr ↦ le_csSup hbdd ⟨r, hr, rfl⟩) μ hs ht

/-- **Lemma 4.1 (ii)** (existential constant `C > 0` form): on any compact interval `[a, b]`,
`t ↦ flowMarkov v hv t₀ t μ` is Lipschitz in Fortet–Mourier norm with constant `C * μ.tvNorm`. -/
theorem exists_flowMarkov_lipschitzOn_Icc {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (t₀ a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : FortetMourierMeasure (DomainType d k))
      {s t : ℝ}, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
        ‖flowMarkov v hv t₀ t μ - flowMarkov v hv t₀ s μ‖ ≤ C * μ.tvNorm * |t - s| := by
  have hbdd : BddAbove ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b) :=
    (isCompact_Icc.image ((continuous_velocitySupNorm v hv).comp
      continuous_real_toNNReal)).bddAbove
  refine ⟨max (sSup ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b)) 0 + 1,
    by positivity, fun μ s t hs ht ↦ norm_flowMarkov_sub_flowMarkov_le_sharp hv t₀
      (fun r hr ↦ (le_csSup hbdd ⟨r, hr, rfl⟩).trans ((le_max_left _ _).trans (by linarith)))
      μ hs ht⟩

/-- Joint continuity of `(s, t, μ) ↦ flowMarkov v hv s t μ`. -/
theorem continuous_flowMarkov_uncurry {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) :
    Continuous fun p : (ℝ × ℝ) × FortetMourierMeasure (DomainType d k) ↦
      flowMarkov v hv p.1.1 p.1.2 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨⟨s₀, t₀⟩, μ₀⟩
  let L₀ : ℝ := velocityFlowLipBoundAny v s₀ t₀
  have hL₀ : 0 < L₀ := velocityFlowLipBoundAny_pos v s₀ t₀
  let L_bound : ℝ := Real.exp (∫ τ in min s₀ t₀ - 1..max s₀ t₀ + 1, velocityLipConst v τ.toNNReal)
  have hL_bound_pos : 0 < L_bound := Real.exp_pos _
  have hcont_sup : Continuous fun r : ℝ ↦ velocitySupNorm v r.toNNReal :=
    (continuous_velocitySupNorm v hv).comp continuous_real_toNNReal
  let D : ℝ × ℝ → ℝ := fun q ↦
    (∫ τ in min t₀ q.2..max t₀ q.2, velocitySupNorm v τ.toNNReal) +
      L₀ * ∫ τ in min q.1 s₀..max q.1 s₀, velocitySupNorm v τ.toNNReal
  have hD_cont : Continuous D := by
    have hint : ∀ a : ℝ, Continuous fun b : ℝ ↦
        ∫ τ in min a b..max a b, velocitySupNorm v τ.toNNReal := fun a ↦ by
      rw [show (fun b : ℝ ↦ ∫ τ in min a b..max a b, velocitySupNorm v τ.toNNReal) =
          fun b ↦ |(∫ τ in (0 : ℝ)..b, velocitySupNorm v τ.toNNReal) -
            (∫ τ in (0 : ℝ)..a, velocitySupNorm v τ.toNNReal)| from funext fun b ↦ by
        rcases le_total a b with h | h
        · rw [min_eq_left h, max_eq_right h, intervalIntegral.integral_interval_sub_left
            (hcont_sup.intervalIntegrable 0 b) (hcont_sup.intervalIntegrable 0 a), abs_of_nonneg
            (intervalIntegral.integral_nonneg h fun τ _ ↦ velocitySupNorm_nonneg v hv τ.toNNReal)]
        · rw [min_eq_right h, max_eq_left h, abs_sub_comm,
            intervalIntegral.integral_interval_sub_left
              (hcont_sup.intervalIntegrable 0 a) (hcont_sup.intervalIntegrable 0 b),
            abs_of_nonneg (intervalIntegral.integral_nonneg h
              fun τ _ ↦ velocitySupNorm_nonneg v hv τ.toNNReal)]]
      exact ((intervalIntegral.continuous_primitive (fun a b ↦ hcont_sup.intervalIntegrable a b) 0
        ).sub continuous_const).abs
    exact (hint t₀).comp continuous_snd |>.add (continuous_const.mul
      ((hint s₀).comp continuous_fst |>.congr fun x ↦ by simp [min_comm, max_comm]))
  rw [Metric.continuousAt_iff]; intro ε hε
  have htv0 : 0 ≤ μ₀.tvNorm := μ₀.tvNorm_nonneg
  obtain ⟨δ₁, hδ₁, hD_ball⟩ := Metric.continuousAt_iff.mp
    (hD_cont.continuousAt (x := (s₀, t₀))) (ε / (2 * (μ₀.tvNorm + 1))) (by positivity)
  refine ⟨min (min δ₁ 1) (ε / (2 * L_bound)), by positivity, ?_⟩
  rintro ⟨⟨s, t⟩, μ⟩ hp; rw [Prod.dist_eq, max_lt_iff] at hp
  have hst_1 : dist (s, t) (s₀, t₀) < 1 := hp.1.trans_le (min_le_of_left_le (min_le_right _ _))
  have hs1 := abs_lt.mp
    (by simpa [Prod.dist_eq, Real.dist_eq] using (le_max_left _ _).trans_lt hst_1)
  have ht1 := abs_lt.mp
    (by simpa [Prod.dist_eq, Real.dist_eq] using (le_max_right _ _).trans_lt hst_1)
  have hL_le : velocityFlowLipBoundAny v s t ≤ L_bound := by
    rw [velocityFlowLipBoundAny_def, Real.exp_le_exp]
    exact intervalIntegral.integral_mono_interval
      (le_min (by linarith [min_le_left s₀ t₀, hs1.1]) (by linarith [min_le_right s₀ t₀, ht1.1]))
      min_le_max
      (max_le (by linarith [le_max_left s₀ t₀, hs1.2]) (by linarith [le_max_right s₀ t₀, ht1.2]))
      (Eventually.of_forall fun τ ↦ velocityLipConst_nonneg v hv τ.toNNReal)
      (((continuous_velocityLipConst v hv).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hterm1 : ‖flowMarkov v hv s t μ - flowMarkov v hv s t μ₀‖ < ε / 2 := by
    rw [← ContinuousLinearMap.map_sub]
    exact ((((flowMarkov v hv s t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (opNorm_flowMarkov_le_any v hv s t) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left
        (by simpa [dist_eq_norm] using hp.2.trans_le (min_le_right _ _)) hL_bound_pos).trans_eq
        (by field_simp [hL_bound_pos.ne']))
  have hD_nn : 0 ≤ D (s, t) := add_nonneg
    (intervalIntegral.integral_nonneg min_le_max fun τ _ ↦ velocitySupNorm_nonneg v hv τ.toNNReal)
    (mul_nonneg hL₀.le (intervalIntegral.integral_nonneg min_le_max
      fun τ _ ↦ velocitySupNorm_nonneg v hv τ.toNNReal))
  have hD_lt : D (s, t) < ε / (2 * (μ₀.tvNorm + 1)) := by
    simpa [D, Real.dist_eq, abs_of_nonneg hD_nn] using
      hD_ball (hp.1.trans_le (min_le_of_left_le (min_le_left _ _)))
  have hterm2 : ‖flowMarkov v hv s t μ₀ - flowMarkov v hv s₀ t₀ μ₀‖ < ε / 2 := by
    have hle : ‖flowMarkov v hv s t μ₀ - flowMarkov v hv s₀ t₀ μ₀‖ ≤ D (s, t) * μ₀.tvNorm :=
      calc ‖flowMarkov v hv s t μ₀ - flowMarkov v hv s₀ t₀ μ₀‖
          ≤ ‖flowMarkov v hv t₀ t (flowMarkov v hv s t₀ μ₀) - flowMarkov v hv s t₀ μ₀‖ +
              ‖flowMarkov v hv s₀ t₀ (flowMarkov v hv s s₀ μ₀ - μ₀)‖ := by
            rw [flowMarkov_comp_apply, map_sub, flowMarkov_comp_apply]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (∫ τ in min t₀ t..max t₀ t, velocitySupNorm v τ.toNNReal) * μ₀.tvNorm +
              L₀ * ((∫ τ in min s s₀..max s s₀, velocitySupNorm v τ.toNNReal) * μ₀.tvNorm) :=
            add_le_add (by simpa only [tvNorm_flowMarkov_eq] using
              norm_flowMarkov_sub_self_le hv t₀ t (flowMarkov v hv s t₀ μ₀))
              (((flowMarkov v hv s₀ t₀).le_opNorm _).trans (mul_le_mul
                (opNorm_flowMarkov_le_any v hv s₀ t₀) (norm_flowMarkov_sub_self_le hv s s₀ μ₀)
                (norm_nonneg _) hL₀.le))
        _ = D (s, t) * μ₀.tvNorm := by dsimp only [D]; ring
    exact (hle.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) hD_nn)).trans_lt
      ((mul_lt_mul_of_pos_right hD_lt (add_pos_of_nonneg_of_pos htv0 zero_lt_one)).trans_eq
        (by field_simp [show μ₀.tvNorm + 1 ≠ 0 by positivity]))
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (flowMarkov v hv s t μ₀) _).trans_lt
    ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))

private theorem dist_flowMarkov_lt_of_continuous {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s₀ t₀ : ℝ) (μ₀ : FortetMourierMeasure (DomainType d k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t μ, dist s s₀ < δ → dist t t₀ < δ → dist μ μ₀ < δ →
      dist (flowMarkov v hv s t μ) (flowMarkov v hv s₀ t₀ μ₀) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    ((continuous_flowMarkov_uncurry hv).continuousAt (x := ((s₀, t₀), μ₀))) ε hε
  refine ⟨δ, hδ, fun s t μ hs ht hμ ↦ ?_⟩
  have h1 := @h ((s, t), μ)
    (by rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]; exact ⟨⟨hs, ht⟩, hμ⟩)
  dsimp only at h1; exact h1

/-- Joint continuity of `(t, μ) ↦ flowMarkov v hv t₀ t μ` for fixed initial time `t₀`. -/
theorem continuous_flowMarkov_apply {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (t₀ : ℝ) :
    Continuous fun p : ℝ × FortetMourierMeasure (DomainType d k) ↦
      flowMarkov v hv t₀ p.1 p.2 := by
  rw [Metric.continuous_iff]; rintro ⟨t, μ⟩ ε hε
  obtain ⟨δ, hδ, h⟩ := dist_flowMarkov_lt_of_continuous hv t₀ t μ hε
  refine ⟨δ, hδ, fun ⟨t', μ'⟩ hlt ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  exact h t₀ t' μ' (by simpa using hδ) hlt.1 hlt.2

theorem continuousOn_flowMarkov_comp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {α : Type*} [TopologicalSpace α] {A : Set α} {s t : α → ℝ}
    {σ : α → FortetMourierMeasure (DomainType d k)}
    (hs : ContinuousOn s A) (ht : ContinuousOn t A) (hσ : ContinuousOn σ A) :
    ContinuousOn (fun z ↦ flowMarkov v hv (s z) (t z) (σ z)) A := by
  intro z₀ hz₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, h⟩ := dist_flowMarkov_lt_of_continuous hv (s z₀) (t z₀) (σ z₀) hε
  filter_upwards [(hs z₀ hz₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (s z₀) hδ),
    (ht z₀ hz₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (t z₀) hδ),
    (hσ z₀ hz₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (σ z₀) hδ)] with z hzs hzt hzσ
  exact h (s z) (t z) (σ z) hzs hzt hzσ

private theorem continuousOn_flowMarkov_of_continuousOn {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a b : ℝ} (t : ℝ) {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a b)) :
    ContinuousOn (fun s ↦ flowMarkov v hv s t (σ s)) (Set.Icc a b) :=
  continuousOn_flowMarkov_comp hv continuousOn_id continuousOn_const hσ_cont

theorem aestronglyMeasurable_flowMarkov_of_continuousOn {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a t : ℝ} {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a t)) :
    AEStronglyMeasurable
      (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (flowMarkov v hv s t (σ s)))
      (volume.restrict (Set.Ioc a t)) :=
  aestronglyMeasurable_toCompletion_of_continuousOn_Icc
    (continuousOn_flowMarkov_of_continuousOn hv t hσ_cont)

theorem integrable_tvNorm_flowMarkov_of_continuousOn {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a t M : ℝ} {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a t))
    (hσ_bdd : ∀ s ∈ Set.Icc a t, (σ s).tvNorm ≤ M) :
    Integrable (fun s ↦ (flowMarkov v hv s t (σ s)).tvNorm) (volume.restrict (Set.Ioc a t)) :=
  integrable_tvNorm_of_continuousOn_Icc_bdd (continuousOn_flowMarkov_of_continuousOn hv t hσ_cont)
    fun s hs ↦ by rw [tvNorm_flowMarkov_eq]; exact hσ_bdd s (Set.Ioc_subset_Icc_self hs)

/-- Total variation norm bound on the Duhamel Bochner integral
`∫_{Ioc a t} flowMarkov v hv s t (σ s) ds`. -/
theorem tvNorm_measureBochnerIntegral_flowMarkov_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a b M : ℝ} {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a b))
    (hσ_bdd : ∀ s ∈ Set.Icc a b, (σ s).tvNorm ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (measureBochnerIntegral (volume.restrict (Set.Ioc a t))
        (fun s ↦ flowMarkov v hv s t (σ s))).tvNorm ≤ M * (t - a) := by
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  have hi := integrable_tvNorm_flowMarkov_of_continuousOn hv (hσ_cont.mono hsub)
    fun s hs ↦ hσ_bdd s (hsub hs)
  exact (tvNorm_measureBochnerIntegral_le _ _).trans ((setIntegral_mono_on (g := fun _ ↦ M) hi
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun s hs ↦ by
      rw [tvNorm_flowMarkov_eq]; exact hσ_bdd s (hsub (Set.Ioc_subset_Icc_self hs))).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.1, mul_comm]))

/-- Continuity on `[a, b]` of the Duhamel Bochner integral
`t ↦ measureBochnerIntegral (volume.restrict (Set.Ioc a t)) (fun s ↦ flowMarkov v hv s t (σ s))`.
-/
theorem continuousOn_measureBochnerIntegral_flowMarkov {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a b M : ℝ} {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a b))
    (hσ_bdd : ∀ s ∈ Set.Icc a b, (σ s).tvNorm ≤ M) :
    ContinuousOn (fun t ↦ measureBochnerIntegral (volume.restrict (Set.Ioc a t))
      (fun s ↦ flowMarkov v hv s t (σ s))) (Set.Icc a b) := by
  have hbdd_S : BddAbove ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b) :=
    (isCompact_Icc.image ((continuous_velocitySupNorm v hv).comp
      continuous_real_toNNReal)).bddAbove
  let V_sup : ℝ := max (sSup ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b)) 0
  have hV_sup : ∀ r ∈ Set.Icc a b, velocitySupNorm v r.toNNReal ≤ V_sup := fun r hr ↦
    (le_csSup hbdd_S ⟨r, hr, rfl⟩).trans (le_max_left _ _)
  let K_lip : ℝ := V_sup * (max M 0 * max (b - a) 0) + max M 0
  let I : ℝ → FortetMourierMeasure (DomainType d k) := fun t ↦
    measureBochnerIntegral (volume.restrict (Set.Ioc a t)) (fun s ↦ flowMarkov v hv s t (σ s))
  have hlip_le : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b → t₁ ≤ t₂ →
      ‖I t₂ - I t₁‖ ≤ K_lip * |t₂ - t₁| := fun {t₁ t₂} ht₁ ht₂ ht₁₂ ↦ by
    have hsub2 : Set.Icc a t₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht₂.2
    have hsub1 : Set.Icc a t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht₁.2
    have hsplit := measureBochnerIntegral_Ioc_add (volume : Measure ℝ) ht₁.1 ht₁₂
      (aestronglyMeasurable_flowMarkov_of_continuousOn hv (hσ_cont.mono hsub2))
      (integrable_tvNorm_flowMarkov_of_continuousOn hv (hσ_cont.mono hsub2)
        fun s hs ↦ hσ_bdd s (hsub2 hs))
    have hclm : measureBochnerIntegral (volume.restrict (Set.Ioc a t₁))
          (fun s ↦ flowMarkov v hv s t₂ (σ s)) = flowMarkov v hv t₁ t₂ (I t₁) := by
      rw [measureBochnerIntegral_congr fun s ↦ (flowMarkov_comp_apply v hv s t₁ t₂ (σ s)).symm]
      exact (measureBochnerIntegral_apply_of_clm' (volume.restrict (Set.Ioc a t₁))
        (flowMarkov v hv t₁ t₂)
        (aestronglyMeasurable_flowMarkov_of_continuousOn hv (hσ_cont.mono hsub1))
        (integrable_tvNorm_flowMarkov_of_continuousOn hv (hσ_cont.mono hsub1)
          fun s hs ↦ hσ_bdd s (hsub1 hs))).symm
    have hdiff : I t₂ - I t₁ = (flowMarkov v hv t₁ t₂ (I t₁) - I t₁) +
        measureBochnerIntegral (volume.restrict (Set.Ioc t₁ t₂))
          (fun s ↦ flowMarkov v hv s t₂ (σ s)) := by
      change measureBochnerIntegral (volume.restrict (Set.Ioc a t₂)) _ - _ = _
      rw [hsplit, hclm]; abel
    have htv1 : (I t₁).tvNorm ≤ max M 0 * max (b - a) 0 :=
      (tvNorm_measureBochnerIntegral_flowMarkov_le hv hσ_cont hσ_bdd ht₁).trans
        (mul_le_mul (le_max_left M 0) ((sub_le_sub_right ht₁.2 a).trans (le_max_left _ 0))
          (sub_nonneg.mpr ht₁.1) (le_max_right M 0))
    have hterm1 : ‖flowMarkov v hv t₁ t₂ (I t₁) - I t₁‖ ≤
        V_sup * (max M 0 * max (b - a) 0) * |t₂ - t₁| :=
      ((norm_flowMarkov_sub_self_le hv t₁ t₂ (I t₁)).trans (mul_le_mul
        (integral_velocitySupNorm_le hv hV_sup ht₁ ht₂) htv1 (I t₁).tvNorm_nonneg
        (mul_nonneg (le_max_right _ _) (abs_nonneg _)))).trans_eq (by ring)
    have hterm2 : ‖measureBochnerIntegral (volume.restrict (Set.Ioc t₁ t₂))
          (fun s ↦ flowMarkov v hv s t₂ (σ s))‖ ≤ max M 0 * |t₂ - t₁| :=
      (norm_measureBochnerIntegral_le _ _).trans ((setIntegral_mono_on (g := fun _ ↦ max M 0)
        (((continuousOn_flowMarkov_of_continuousOn hv t₂ hσ_cont).norm.mono
          (Set.Icc_subset_Icc ht₁.1 ht₂.2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun s hs ↦
          ((FortetMourierMeasure.norm_le_tvNorm _).trans_eq (tvNorm_flowMarkov_eq _ _ _ _ _)).trans
            ((hσ_bdd s ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩).trans (le_max_left M 0))).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₁₂,
          abs_of_nonneg (sub_nonneg.mpr ht₁₂), mul_comm]))
    rw [hdiff]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by simp only [K_lip]; ring))
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K_lip, by positivity⟩)
    fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
  rw [dist_eq_norm, Real.dist_eq]; change ‖I t₁ - I t₂‖ ≤ K_lip * |t₁ - t₂|
  rcases le_total t₁ t₂ with h | h
  · rw [norm_sub_rev, abs_sub_comm]; exact hlip_le ht₁ ht₂ h
  · exact hlip_le ht₂ ht₁ h

/-! ## Section 2: Specific Admissible Reaction Maps (Proposition 2.4) -/

private theorem norm_withDensityBoundedCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (g : BoundedLipschitzMap X ℝ) (μ : FortetMourierMeasure X) :
    ‖FortetMourierMeasure.withDensityBoundedCLM g μ‖ ≤ 2 * ‖g‖ * ‖μ‖ :=
  ((FortetMourierMeasure.withDensityBoundedCLM g).le_opNorm μ).trans
    (mul_le_mul_of_nonneg_right (FortetMourierMeasure.opNorm_withDensityBoundedCLM_le g)
      (norm_nonneg μ))

private theorem withDensityBoundedCLM_sub_left {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (g₁ g₂ : BoundedLipschitzMap X ℝ) (μ : FortetMourierMeasure X) :
    FortetMourierMeasure.withDensityBoundedCLM (g₁ - g₂) μ =
      FortetMourierMeasure.withDensityBoundedCLM g₁ μ -
        FortetMourierMeasure.withDensityBoundedCLM g₂ μ := by
  refine sub_eq_zero.mp (FortetMourierMeasure.eq_zero_of_forall_integral_boundedLipschitz_eq_zero
    fun φ ↦ ?_)
  have hbd : ∀ g : BoundedLipschitzMap X ℝ, ∃ C, ∀ x, |g x * φ x| ≤ C := fun g ↦
    ⟨‖g‖ * ‖φ‖, fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (g.norm_apply_le x) (φ.norm_apply_le x) (abs_nonneg _)
        (norm_nonneg _)⟩
  simp only [FortetMourierMeasure.integral_sub_boundedLipschitz,
    FortetMourierMeasure.withDensityBoundedCLM_apply,
    FortetMourierMeasure.integral_withDensityBounded _ _ μ
      φ.continuous.measurable ⟨‖φ‖, φ.norm_apply_le⟩]
  rw [show (fun x ↦ (g₁ - g₂) x * φ x) = fun x ↦ g₁ x * φ x - g₂ x * φ x from funext fun x ↦ by
      simp [BoundedLipschitzMap.sub_apply, sub_mul],
    ← integral_boundedContinuous_sub μ
      (show Measurable fun x ↦ g₁ x * φ x from g₁.continuous.measurable.mul φ.continuous.measurable)
      (hbd g₁)
      (show Measurable fun x ↦ g₂ x * φ x from g₂.continuous.measurable.mul φ.continuous.measurable)
      (hbd g₂), sub_self]

/-- **Proposition 2.4 (`(A1)`)**: `specificReaction p F` inherits joint continuity `(A1)` from `p`
and joint continuity of `F`. -/
theorem specificReaction_satisfiesA1 {d : ℕ} {k : DomainKind}
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp1 : SatisfiesA1 p) (hF_cont : Continuous (Function.uncurry F)) :
    SatisfiesA1 (specificReaction p F) := by
  rw [satisfiesA1_iff] at hp1 ⊢
  refine hp1.add (continuous_iff_continuousAt.mpr fun ⟨t₀, μ₀⟩ ↦ ?_)
  rw [Metric.continuousAt_iff]; intro ε hε
  let B : ℝ := 2 * (‖μ₀‖ + 1); have hB0 : 0 < B := by positivity
  let C : ℝ := 2 * (‖F t₀ μ₀‖ + 1); have hC0 : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁, hF_ball⟩ := Metric.continuousAt_iff.mp
    (hF_cont.continuousAt (x := (t₀, μ₀))) (ε / (2 * B)) (by positivity)
  refine ⟨min δ₁ (min 1 (ε / (2 * C))), by positivity, fun {q} hq ↦ ?_⟩
  rcases q with ⟨t, μ⟩
  have hF_dist : ‖F t μ - F t₀ μ₀‖ < ε / (2 * B) := by
    simpa [dist_eq_norm] using hF_ball (hq.trans_le (min_le_left _ _))
  have hμ_diff : ‖μ - μ₀‖ < min 1 (ε / (2 * C)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt
      (hq.trans_le (min_le_right _ _))
  have hμ_le : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
    linarith [norm_sub_norm_le μ μ₀, hμ_diff.trans_le (min_le_left _ _)]
  have hsplit : FortetMourierMeasure.withDensityBoundedCLM (F t μ) μ -
        FortetMourierMeasure.withDensityBoundedCLM (F t₀ μ₀) μ₀ =
      FortetMourierMeasure.withDensityBoundedCLM (F t μ - F t₀ μ₀) μ +
        FortetMourierMeasure.withDensityBoundedCLM (F t₀ μ₀) (μ - μ₀) := by
    rw [withDensityBoundedCLM_sub_left, map_sub]; abel
  have ht1 : ‖FortetMourierMeasure.withDensityBoundedCLM (F t μ - F t₀ μ₀) μ‖ < ε / 2 :=
    ((norm_withDensityBoundedCLM_le _ μ).trans ((mul_le_mul_of_nonneg_left hμ_le
      (by positivity)).trans_eq (by dsimp [B]; ring))).trans_lt
      ((mul_lt_mul_of_pos_left hF_dist hB0).trans_eq (by field_simp [hB0.ne']))
  have ht2 : ‖FortetMourierMeasure.withDensityBoundedCLM (F t₀ μ₀) (μ - μ₀)‖ < ε / 2 :=
    ((norm_withDensityBoundedCLM_le _ (μ - μ₀)).trans (mul_le_mul_of_nonneg_right
      (by simp only [C]; linarith) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left (hμ_diff.trans_le (min_le_right _ _)) hC0).trans_eq
        (by field_simp [hC0.ne']))
  rw [dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt ((add_lt_add ht1 ht2).trans_eq (add_halves ε))

/-- **Proposition 2.4 (`(A2)`)**: `specificReaction p F` inherits locally uniform Fortet–Mourier
Lipschitz continuity on TV balls from `(A2)` for `p`, joint continuity of `F`, and `(A2')` for `F`.
-/
theorem specificReaction_satisfiesA2 {d : ℕ} {k : DomainKind}
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp2 : SatisfiesA2 p) (hF_cont : Continuous (Function.uncurry F)) (hF2 : SatisfiesA2Prime F) :
    SatisfiesA2 (specificReaction p F) := by
  intro T R hR
  obtain ⟨L_p, _, hLp⟩ := hp2 T R hR; obtain ⟨L_F, _, hLF⟩ := hF2 T R hR
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ≥0), Set.left_mem_Icc.mpr zero_le⟩
    (continuous_norm.comp (hF_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
  let C₀ : ℝ := ‖F s₀ 0‖
  refine ⟨L_p + (4 * L_F * R + 2 * C₀), by positivity, fun t ht μ₁ μ₂ hμ₁ hμ₂ ↦ ?_⟩
  have hFμ₂ : ‖F t μ₂‖ ≤ L_F * R + C₀ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add ((hLF t ht μ₂ 0 hμ₂ (by simp [hR.le])).trans
      (by rw [sub_zero]; gcongr; exact (FortetMourierMeasure.norm_le_tvNorm μ₂).trans hμ₂))
      (hs₀ ⟨zero_le, ht⟩))
  have hsplit : specificReaction p F t μ₁ - specificReaction p F t μ₂ = (p t μ₁ - p t μ₂) +
      FortetMourierMeasure.withDensityBoundedCLM (F t μ₁ - F t μ₂) μ₁ +
      FortetMourierMeasure.withDensityBoundedCLM (F t μ₂) (μ₁ - μ₂) := by
    simp only [specificReaction_apply]; rw [withDensityBoundedCLM_sub_left, map_sub]; abel
  have h2 : ‖FortetMourierMeasure.withDensityBoundedCLM (F t μ₁ - F t μ₂) μ₁‖ ≤
      2 * L_F * R * ‖μ₁ - μ₂‖ :=
    ((norm_withDensityBoundedCLM_le _ μ₁).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hLF t ht μ₁ μ₂ hμ₁ hμ₂) zero_le_two)
      ((FortetMourierMeasure.norm_le_tvNorm μ₁).trans hμ₁)
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have h3 : ‖FortetMourierMeasure.withDensityBoundedCLM (F t μ₂) (μ₁ - μ₂)‖ ≤
      (2 * L_F * R + 2 * C₀) * ‖μ₁ - μ₂‖ :=
    ((norm_withDensityBoundedCLM_le _ (μ₁ - μ₂)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hFμ₂ zero_le_two) (norm_nonneg _))).trans_eq (by ring)
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (hLp t ht μ₁ μ₂ hμ₁ hμ₂) h2) h3).trans_eq (by ring))

/-- **Proposition 2.4 (`(A3)`)**: `specificReaction p F` inherits the uniform TV-norm bound `(A3)`
from `(A3)` for `p` and `(A3')` for `F`. -/
theorem specificReaction_satisfiesA3 {d : ℕ} {k : DomainKind}
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp3 : SatisfiesA3 p) (hF3 : SatisfiesA3Prime F) :
    SatisfiesA3 (specificReaction p F) := by
  intro R hR
  obtain ⟨C_p, _, hp⟩ := hp3 R hR; obtain ⟨C_F, hCF, hF⟩ := hF3 R hR
  refine ⟨C_p + C_F * R, by positivity, fun t μ hμ ↦ ?_⟩
  rw [specificReaction_apply, FortetMourierMeasure.withDensityBoundedCLM_apply]
  have hbd : ∀ x, |(F t μ) x| ≤ C_F := fun x ↦ by
    simpa [Real.norm_eq_abs] using
      ((F t μ).toBoundedContinuousFunction.norm_coe_le_norm x).trans (hF t μ hμ)
  exact (FortetMourierMeasure.tvNorm_add_le _ _).trans (add_le_add (hp t μ hμ)
    ((FortetMourierMeasure.tvNorm_withDensityBounded_le (F t μ).continuous.measurable
      ⟨C_F, hbd⟩ hCF.le hbd μ).trans (mul_le_mul_of_nonneg_left hμ hCF.le)))

/-- **Proposition 2.4 (`prop:example family admissible reaction terms`)**: if `p` satisfies
`(A1)`–`(A3)` and `F` is jointly continuous and satisfies `(A2')`–`(A3')`, then
`specificReaction p F` satisfies `(A1)`–`(A3)`. -/
theorem isAdmissibleReaction_specificReaction {d : ℕ} {k : DomainKind}
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp : IsAdmissibleReaction p) (hF_cont : Continuous (Function.uncurry F))
    (hF2 : SatisfiesA2Prime F) (hF3 : SatisfiesA3Prime F) :
    IsAdmissibleReaction (specificReaction p F) :=
  ⟨specificReaction_satisfiesA1 hp.1 hF_cont,
    specificReaction_satisfiesA2 hp.2.1 hF_cont hF2,
    specificReaction_satisfiesA3 hp.2.2 hF3⟩

/-! ## Section 3: Lemma 4.2 and Proposition 4.4 `flowMarkov` Bridges -/

/-- **Lemma 4.2 (`flowMarkov`, signed density)**: pushforward under `flowMarkov v hv s t` of an
$L^1(\lambda)$-density signed measure is the signed measure with density
`pushforwardDensity v hv s t u₀`. -/
theorem flowMarkov_ofSignedMeasure_withDensityᵥ {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ} (hu₀ : Integrable u₀ (domainLebesgue d k)) :
    flowMarkov v hv s t
        (FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u₀)) =
      FortetMourierMeasure.ofSignedMeasure
        ((domainLebesgue d k).withDensityᵥ (pushforwardDensity v hv s t u₀)) := by
  rw [flowMarkov_apply, pushforward_density_velocityFlow hv s t hu₀]

/-- **Lemma 4.2 (`flowMarkov`, nonnegative `FiniteMeasure`)**: pushforward under
`flowMarkov v hv s t` of a nonnegative `densityFiniteMeasure` is the `densityFiniteMeasure` of
`pushforwardDensity v hv s t u₀`. -/
theorem flowMarkov_ofFiniteMeasure_density {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ} (hu₀ : Integrable u₀ (domainLebesgue d k))
    (hu₀_nonneg : 0 ≤ᵐ[domainLebesgue d k] u₀) :
    flowMarkov v hv s t
        (FortetMourierMeasure.ofFiniteMeasure
          (densityFiniteMeasure (domainLebesgue d k) u₀ hu₀ hu₀_nonneg)) =
      FortetMourierMeasure.ofFiniteMeasure
        (densityFiniteMeasure (domainLebesgue d k) (pushforwardDensity v hv s t u₀)
          (integrable_pushforwardDensity hv s t hu₀)
          (pushforwardDensity_ae_nonneg hv s t hu₀_nonneg)) := by
  rw [flowMarkov_apply, pushforward_densityFiniteMeasure_velocityFlow hv s t hu₀ hu₀_nonneg]

/-- **Proposition 4.1 (`flowMarkov` $L^p$ norm bound)**: for `s ≤ t` and Hölder conjugates `p, q`,
`measureLpENorm d k p (flowMarkov v hv s t μ) ≤ ENNReal.ofReal (flowDivLpFactor v p s t) *
measureLpENorm d k p μ`. -/
theorem measureLpENorm_flowMarkov_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (μ : FortetMourierMeasure (DomainType d k)) :
    measureLpENorm d k p (flowMarkov v hv s t μ) ≤
      ENNReal.ofReal (flowDivLpFactor v p s t) * measureLpENorm d k p μ := by
  rcases eq_or_ne (measureLpENorm d k p μ) ⊤ with hμ | hμ
  · have hpos : ENNReal.ofReal (flowDivLpFactor v p s t) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_flowDivLpFactor v p hst))).ne'
    rw [hμ, ENNReal.mul_top hpos]
    exact le_top
  obtain ⟨u₀, hu₀_int, hu₀_lp, rfl⟩ := measureLpENorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hμ)
  rw [flowMarkov_ofSignedMeasure_withDensityᵥ hv s t hu₀_int,
    measureLpENorm_ofSignedMeasure_withDensityᵥ p (integrable_pushforwardDensity hv s t hu₀_int),
    measureLpENorm_ofSignedMeasure_withDensityᵥ p hu₀_int, flowDivLpFactor_def,
    ‹ENNReal.HolderConjugate p q›.conjExponent_eq]
  exact eLpNorm_pushforwardDensity_le hv hst (p := p) (q := q) hu₀_lp.aestronglyMeasurable

/-- Signed $L^1 \cap L^p$ invariance under `flowMarkov v hv s t` for `s ≤ t` and `1 ≤ p`. -/
theorem isAcSignedLp_flowMarkov {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : FortetMourierMeasure (DomainType d k)} (hμ : IsAcSignedLp d k p μ) :
    IsAcSignedLp d k p (flowMarkov v hv s t μ) := by
  rcases hμ with ⟨u₀, hu₀_int, hu₀_lp, rfl⟩
  exact ⟨pushforwardDensity v hv s t u₀, integrable_pushforwardDensity hv s t hu₀_int,
    memLp_pushforwardDensity_of_memLp hv hst hp hu₀_lp,
    flowMarkov_ofSignedMeasure_withDensityᵥ hv s t hu₀_int⟩

/-- **Proposition 4.1 (`flowMarkov` invariance)**: `IsAcNonnegLp d k p` is invariant under
`flowMarkov v hv s t` for all `s ≤ t` and `1 ≤ p`. -/
theorem isAcNonnegLp_flowMarkov {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : FortetMourierMeasure (DomainType d k)} (hμ : IsAcNonnegLp d k p μ) :
    IsAcNonnegLp d k p (flowMarkov v hv s t μ) := by
  rcases hμ with ⟨u₀, hu₀, rfl⟩
  exact ⟨pushforwardDensity v hv s t u₀,
    ⟨integrable_pushforwardDensity hv s t hu₀.integrable,
      memLp_pushforwardDensity_of_memLp hv hst hp hu₀.memLp,
      pushforwardDensity_ae_nonneg hv s t hu₀.ae_nonneg⟩,
    flowMarkov_ofFiniteMeasure_density hv s t hu₀.integrable hu₀.ae_nonneg⟩


end Papers.arxiv_2501_18026

end
