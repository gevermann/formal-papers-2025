module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15222.SetupAndFragility

/-!
# Fragility Index and Robustness Measure Hierarchy

Formalizes Definition 4, Lemma 2,
Corollary 3, and Appendix C of Gabriel Nixon Raj, *"Stress-Aware Learning
under KL Drift via Trust-Decayed Mirror Descent"* (`arXiv:2510.15222v1`).

## Main declarations

- `Papers.arxiv_2510_15222.fragilityIndex`: extended-real Fragility Index `FI_α(A, T)`.
- `Papers.arxiv_2510_15222.beliefBandwidth_ge_of_fragilityIndex`: `FI_α ≥ c √T` implies
  `BW_δ ≥ δ^2 / 8`.
- `Papers.arxiv_2510_15222.beliefBandwidth_ge_of_fragilityIndex_avg`: convex-subset Cesàro
  average specialization of `beliefBandwidth_ge_of_fragilityIndex` via `ConvexOn.map_sum_le`.
- `Papers.arxiv_2510_15222.IsStronglyConvexRisk`,
  `Papers.arxiv_2510_15222.fragilityIndex_ge_of_beliefBandwidth`: horizon-scaled tolerance
  repair of `\label{prop:bandwidth-to-fi}` requiring `δ ≤ α / √T`.
- `Papers.arxiv_2510_15222.robustness_triad`: unified monotonicity and transfer across
  fragility, belief bandwidth, and Fragility Index.
- `Papers.arxiv_2510_15222.bandwidth_to_fi_counterexample`: counterexample for literal fixed-`δ`
  `\label{prop:bandwidth-to-fi}` (`main.tex:995-1011`).
- `Papers.arxiv_2510_15222.lem_bandwidth_vs_fi_small_T_witness`: witness showing the necessity of
  `α / √T ≤ δ / 2` in `\label{lem:bandwidth-vs-fi}` (`main.tex:346-356`) when `T = 1`.

## Formalization Notes

- **Small-horizon threshold in `\label{lem:bandwidth-vs-fi}` (`main.tex:346-356`)**:
  The source lemma omits the large-horizon requirement `α / √T ≤ δ / 2` needed so that the
  regret guarantee `(1 / T) Reg_T ≤ α / √T` keeps stationary excess risk within `δ / 2`. At
  `T = 1` with `α = 2 > δ / 2 = 1 / 4`, a constant suboptimal action yields `FI_2(A, 1) = ⊤`
  while `BW_{1/2}(xAvg, D₀) = 0`; see `lem_bandwidth_vs_fi_small_T_witness`.
- **Fixed-`δ` counterexample vs. time-scaled repair in `\label{prop:bandwidth-to-fi}`
  (`main.tex:995-1011`)**:
  Proposition C asserts that uniform belief bandwidth `BW_δ(x_t, D_t) ≥ ε_δ` for a fixed `δ > 0`
  (independent of `T`) implies `FI_α(A, T) ≥ c √T` for some `α, c > 0` independent of `T`. In
  fact, fixed `δ > 0` only bounds per-round excess risk by `δ`, so dynamic regret `Θ(δ T)` can
  grow linearly in `T` and exceed `α √T` for `T` sufficiently large, forcing `FI_α(A, T) = 0`
  (disproved on the image of `Convexity.StdSimplex ℝ (Fin 2)` in `Fin 2 → ℝ` in
  `bandwidth_to_fi_counterexample`). Scaling the tolerance to `δ ≤ α / √T` yields the repaired
  theorem `fragilityIndex_ge_of_beliefBandwidth`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-- Definition 4: extended-real Fragility Index `FI_α(A, T)` relative to loss
`ell : 𝓧 → 𝓩 → ℝ` and comparator domain `X : Set 𝓧`, measuring the supremum KL drift budget
`S ≥ 0` such that for every sequence of probability distributions `D_t` with finite consecutive
KL divergence and `klDriftPathLength D T ≤ S`, and every comparator sequence
`xStar_t ∈ argmin_{u ∈ X} E_{z ∼ D_t}[ell(u, z)]`, algorithm `A` satisfies
`Optimization.dynamicRegret f (A f) xStar T ≤ α √T` for `f t x = expectedLoss ell (D t) x`. -/
@[expose] noncomputable def fragilityIndex {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    (ell : 𝓧 → 𝓩 → ℝ) (X : Set 𝓧)
    (A : (ℕ → 𝓧 → ℝ) → ℕ → 𝓧) (α : ℝ) (T : ℕ) : ℝ≥0∞ :=
  sSup { S : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ S = ENNReal.ofReal s ∧
    ∀ (D : ℕ → Measure 𝓩) (_ : ∀ t, IsProbabilityMeasure (D t))
      (_ : ∀ t, klDiv (D (t + 1)) (D t) ≠ ∞)
      (xStar : ℕ → 𝓧) (_ : ∀ t < T, xStar t ∈ X)
      (_ : ∀ t < T, IsMinOn (expectedLoss ell (D t)) X (xStar t)),
      klDriftPathLength D T ≤ s →
      Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
        (A (fun t ↦ expectedLoss ell (D t))) xStar T ≤ α * Real.sqrt (T : ℝ) }

/-- Lemma 2: if algorithm `A` satisfies
`FI_α(A, T) ≥ ENNReal.ofReal (c √T)` (`c > 0`, `T ≥ 1`), then on any reference distribution `D`
for `[0, 1]`-bounded losses where `A`'s time-averaged decision `xAvg` has expected loss at most
the empirical average of `A`'s iterates and `α / √T ≤ δ / 2`, we have
`BW_δ(xAvg, D) ≥ ENNReal.ofReal (δ ^ 2 / 8)`. -/
theorem beliefBandwidth_ge_of_fragilityIndex {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc 0 1)
    {D : Measure 𝓩} [IsProbabilityMeasure D]
    {X : Set 𝓧} (hX : X.Nonempty)
    {A : (ℕ → 𝓧 → ℝ) → ℕ → 𝓧}
    {xAvg xStar : 𝓧} (hxStar : xStar ∈ X)
    (hmin : IsMinOn (expectedLoss ell D) X xStar)
    {T : ℕ} (hT : 1 ≤ T) {α δ c : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hfi : ENNReal.ofReal (c * Real.sqrt (T : ℝ)) ≤ fragilityIndex ell X A α T)
    (havg_le : (T : ℝ) * expectedLoss ell D xAvg ≤
      ∑ t ∈ Finset.range T, expectedLoss ell D (A (fun _ ↦ expectedLoss ell D) t))
    (hT_large : α / Real.sqrt T ≤ δ / 2) :
    ENNReal.ofReal (δ ^ 2 / 8) ≤ beliefBandwidth ell X δ xAvg D := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hfi_pos : 0 < fragilityIndex ell X A α T :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc hsqrtT_pos)) hfi
  have hne_fi :
      { S : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ S = ENNReal.ofReal s ∧
        ∀ (D' : ℕ → Measure 𝓩) (_ : ∀ t, IsProbabilityMeasure (D' t))
          (_ : ∀ t, klDiv (D' (t + 1)) (D' t) ≠ ∞)
          (xStar' : ℕ → 𝓧) (_ : ∀ t < T, xStar' t ∈ X)
          (_ : ∀ t < T, IsMinOn (expectedLoss ell (D' t)) X (xStar' t)),
          klDriftPathLength D' T ≤ s →
          Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D' t))
            (A (fun t ↦ expectedLoss ell (D' t))) xStar' T ≤
              α * Real.sqrt (T : ℝ) }.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [fragilityIndex, hempty] at hfi_pos
  obtain ⟨_, s, hs_nonneg, _, hs_spec⟩ := hne_fi
  have hstat_drift : klDriftPathLength (fun _ : ℕ ↦ D) T ≤ s := by
    rw [klDriftPathLength_def]
    have hzero : ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift (fun _ : ℕ ↦ D) t / 2) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [klDrift_def, klDiv_self]
    rw [hzero]
    exact hs_nonneg
  have hreg_dyn :
      Optimization.dynamicRegret (fun _ ↦ expectedLoss ell D)
        (A (fun _ ↦ expectedLoss ell D)) (fun _ ↦ xStar) T ≤ α * Real.sqrt T :=
    hs_spec (fun _ ↦ D) (fun _ ↦ inferInstance) (fun _ ↦ by simp)
      (fun _ ↦ xStar) (fun _ _ ↦ hxStar) (fun _ _ ↦ hmin) hstat_drift
  have hreg_stat : (T : ℝ) * (expectedLoss ell D xAvg - expectedLoss ell D xStar) ≤
      α * Real.sqrt T := by
    have hsum_eq :
        Optimization.dynamicRegret (fun _ ↦ expectedLoss ell D)
          (A (fun _ ↦ expectedLoss ell D)) (fun _ ↦ xStar) T =
          (∑ t ∈ Finset.range T, expectedLoss ell D (A (fun _ ↦ expectedLoss ell D) t)) -
            (T : ℝ) * expectedLoss ell D xStar := by
      simp [Optimization.dynamicRegret_def, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
    linarith
  have hexcess_D : excessRisk ell X D xAvg ≤ δ / 2 := by
    have h_inf_eq : sInf (expectedLoss ell D '' X) = expectedLoss ell D xStar := by
      refine le_antisymm
        (csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact integral_nonneg fun z ↦ (hell_mem u z).1⟩
          ⟨xStar, hxStar, rfl⟩) ?_
      refine le_csInf (hX.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hmin hu
    have h1 : expectedLoss ell D xAvg - expectedLoss ell D xStar ≤ α / Real.sqrt T := by
      rw [le_div_iff₀ hsqrtT_pos]
      have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      have hmul :
          ((expectedLoss ell D xAvg - expectedLoss ell D xStar) * Real.sqrt T) * Real.sqrt T ≤
            α * Real.sqrt T := by
        calc
          ((expectedLoss ell D xAvg - expectedLoss ell D xStar) * Real.sqrt T) * Real.sqrt T
            = (Real.sqrt T * Real.sqrt T) *
                (expectedLoss ell D xAvg - expectedLoss ell D xStar) := by ring
          _ = (T : ℝ) * (expectedLoss ell D xAvg - expectedLoss ell D xStar) := by rw [hsq]
          _ ≤ α * Real.sqrt T := hreg_stat
      exact le_of_mul_le_mul_right hmul hsqrtT_pos
    have h_er : excessRisk ell X D xAvg =
        expectedLoss ell D xAvg - sInf (expectedLoss ell D '' X) := rfl
    linarith
  refine ofReal_le_beliefBandwidth fun ε hε hε_le ↦ ?_
  have h_set_ne : { r : ℝ | ∃ (D' : Measure 𝓩) (_ : IsProbabilityMeasure D'),
      klDiv D' D ≤ ENNReal.ofReal ε ∧ r = excessRisk ell X D' xAvg }.Nonempty :=
    ⟨excessRisk ell X D xAvg, D, inferInstance, by simp, rfl⟩
  refine csSup_le h_set_ne ?_
  rintro r ⟨D', hD'_prob, hkl, rfl⟩
  have h1 := excessRisk_le_add_sqrt_two_mul hell_meas hell_mem hX hε hkl xAvg
  have hsqrt_le : Real.sqrt (2 : ℝ) * Real.sqrt ε ≤ δ / 2 := by
    have h2ε : 2 * ε ≤ δ ^ 2 / 4 := by linarith
    calc
      Real.sqrt (2 : ℝ) * Real.sqrt ε
        = Real.sqrt (2 * ε) := (Real.sqrt_mul (by norm_num) ε).symm
      _ ≤ Real.sqrt (δ ^ 2 / 4) := Real.sqrt_le_sqrt h2ε
      _ = Real.sqrt ((δ / 2) ^ 2) := by ring_nf
      _ = δ / 2 := Real.sqrt_sq (by positivity)
  linarith

/-- Convex-subset Cesàro average specialization of `beliefBandwidth_ge_of_fragilityIndex`: when
`x ↦ ell x z` is convex on `X` for every `z` and iterates of
`A` remain in `X`, Jensen's inequality (`ConvexOn.map_sum_le`) yields the average-loss condition
automatically for `xAvg = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, A (fun _ ↦ expectedLoss ell D) t`. -/
theorem beliefBandwidth_ge_of_fragilityIndex_avg {E 𝓩 : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace 𝓩]
    {ell : E → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc 0 1)
    {D : Measure 𝓩} [IsProbabilityMeasure D]
    {X : Set E} (hell_conv : ∀ z, ConvexOn ℝ X (fun x ↦ ell x z))
    {A : (ℕ → E → ℝ) → ℕ → E}
    {T : ℕ} (hT : 1 ≤ T)
    (hA_mem : ∀ t < T, A (fun _ ↦ expectedLoss ell D) t ∈ X)
    {xStar : E} (hxStar : xStar ∈ X)
    (hmin : IsMinOn (expectedLoss ell D) X xStar)
    {α δ c : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hfi : ENNReal.ofReal (c * Real.sqrt (T : ℝ)) ≤ fragilityIndex ell X A α T)
    (hT_large : α / Real.sqrt T ≤ δ / 2) :
    ENNReal.ofReal (δ ^ 2 / 8) ≤
      beliefBandwidth ell X δ
        ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, A (fun _ ↦ expectedLoss ell D) t) D := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hT_pos.ne']
  let xSeq : ℕ → E := A (fun _ ↦ expectedLoss ell D)
  let xAvg : E := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, xSeq t
  have hpw_le : ∀ z : 𝓩,
      ell xAvg z ≤ ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * ell (xSeq t) z := by
    intro z
    have h1 := (hell_conv z).map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := xSeq) (fun _ _ ↦ by positivity) hsum_w
      (fun t ht ↦ hA_mem t (Finset.mem_range.mp ht))
    simpa only [xAvg, Finset.smul_sum, smul_eq_mul] using h1
  have hint_t : ∀ t : ℕ, Integrable (fun z ↦ (T : ℝ)⁻¹ * ell (xSeq t) z) D := fun t ↦
    (Integrable.of_mem_Icc 0 1 (hell_meas (xSeq t)).aemeasurable
      (ae_of_all _ (hell_mem (xSeq t)))).const_mul (T : ℝ)⁻¹
  have hint_sum : ∀ n : ℕ,
      Integrable (fun z ↦ ∑ t ∈ Finset.range n, (T : ℝ)⁻¹ * ell (xSeq t) z) D := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        have hsum :
            (fun z ↦ ∑ t ∈ Finset.range (k + 1), (T : ℝ)⁻¹ * ell (xSeq t) z) =
              (fun z ↦ ∑ t ∈ Finset.range k, (T : ℝ)⁻¹ * ell (xSeq t) z) +
                fun z ↦ (T : ℝ)⁻¹ * ell (xSeq k) z := by
          ext z
          exact Finset.sum_range_succ _ k
        rw [hsum]
        exact ih.add (hint_t k)
  have hint_eq : ∀ n : ℕ,
      (∫ z, ∑ t ∈ Finset.range n, (T : ℝ)⁻¹ * ell (xSeq t) z ∂D) =
        ∑ t ∈ Finset.range n, ∫ z, (T : ℝ)⁻¹ * ell (xSeq t) z ∂D := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        simp only [Finset.sum_range_succ]
        rw [integral_add (hint_sum k) (hint_t k), ih]
  have hint_avg : Integrable (fun z ↦ ell xAvg z) D :=
    Integrable.of_mem_Icc 0 1 (hell_meas xAvg).aemeasurable (ae_of_all _ (hell_mem xAvg))
  have h_exp_le :
      expectedLoss ell D xAvg ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedLoss ell D (xSeq t) := by
    calc
      expectedLoss ell D xAvg
        = ∫ z, ell xAvg z ∂D := rfl
      _ ≤ ∫ z, ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * ell (xSeq t) z ∂D :=
          integral_mono hint_avg (hint_sum T) hpw_le
      _ = ∑ t ∈ Finset.range T, ∫ z, (T : ℝ)⁻¹ * ell (xSeq t) z ∂D := hint_eq T
      _ = ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * expectedLoss ell D (xSeq t) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [integral_const_mul, expectedLoss_def]
      _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedLoss ell D (xSeq t) :=
          (Finset.mul_sum _ _ _).symm
  have havg_le :
      (T : ℝ) * expectedLoss ell D xAvg ≤
        ∑ t ∈ Finset.range T, expectedLoss ell D (xSeq t) := by
    have hmul := mul_le_mul_of_nonneg_left h_exp_le hT_pos.le
    simpa [← mul_assoc, mul_inv_cancel₀ hT_pos.ne'] using hmul
  exact beliefBandwidth_ge_of_fragilityIndex hell_meas hell_mem ⟨xStar, hxStar⟩ hxStar hmin
    hT hc hδ hfi havg_le hT_large

private lemma excessRisk_le_one {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc 0 1)
    {X : Set 𝓧} (hX : X.Nonempty)
    (D' : Measure 𝓩) [IsProbabilityMeasure D'] (x : 𝓧) :
    excessRisk ell X D' x ≤ 1 := by
  have hx_le : expectedLoss ell D' x ≤ 1 := by
    have h1 := integral_mono (μ := D')
      (Integrable.of_mem_Icc 0 1 (hell_meas x).aemeasurable (ae_of_all _ (hell_mem x)))
      (integrable_const (1 : ℝ)) fun z ↦ (hell_mem x z).2
    simpa [expectedLoss_def] using h1
  have hinf_ge : 0 ≤ sInf (expectedLoss ell D' '' X) := by
    refine le_csInf (hX.image _) ?_
    rintro _ ⟨u, _, rfl⟩
    exact integral_nonneg fun z ↦ (hell_mem u z).1
  have h_er : excessRisk ell X D' x = expectedLoss ell D' x - sInf (expectedLoss ell D' '' X) := rfl
  linarith

/-- Assumption C (`\label{ass:sc}`, Appendix C): `μ`-strong convexity of `x ↦ f(x; D')` on `X`
with respect to a metric `dist`, guaranteeing `(μ / 2) dist(x, x⋆)^2 ≤ f(x; D') - f(x⋆; D')` at
every minimizer `x⋆ ∈ X`. -/
@[expose] def IsStronglyConvexRisk {𝓧 𝓩 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓩]
    (ell : 𝓧 → 𝓩 → ℝ) (X : Set 𝓧) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ (D' : Measure 𝓩) [IsProbabilityMeasure D'] {x xStar : 𝓧},
    x ∈ X → xStar ∈ X → IsMinOn (expectedLoss ell D') X xStar →
    (μ / 2) * dist x xStar ^ 2 ≤ expectedLoss ell D' x - expectedLoss ell D' xStar

/-- Proposition C (`\label{prop:bandwidth-to-fi}`, Appendix C; horizon-scaled tolerance repair
requiring `δ ≤ α / √T`): under Assumption C (`μ`-strong convexity of `expectedLoss ell D'`), if
algorithm `A` maintains belief bandwidth `BW_δ(x_t, D_t) ≥ ENNReal.ofReal ε_δ` (`ε_δ > 0`)
uniformly across all drift sequences `D` and rounds `t < T` with `δ ≤ α / √T` (`T ≥ 1`), then at
every round `t < T` the decision `x_t` satisfies both `dist(x_t, x⋆_t)^2 ≤ (2 / μ) δ` and
`f(x_t; D_t) - f(x⋆_t; D_t) ≤ δ`, so `FI_α(A, T) ≥ ENNReal.ofReal (c √T)` for every `c ≥ 0`.
(For fixed `δ > 0` independent of `T`, the literal statement fails; see
`bandwidth_to_fi_counterexample`.) -/
theorem fragilityIndex_ge_of_beliefBandwidth {𝓧 𝓩 : Type*} [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc 0 1)
    {X : Set 𝓧} (hX : X.Nonempty)
    {T : ℕ} (hT : 1 ≤ T)
    {A : (ℕ → 𝓧 → ℝ) → ℕ → 𝓧}
    (hA_mem : ∀ (D : ℕ → Measure 𝓩), (∀ t, IsProbabilityMeasure (D t)) →
      ∀ t < T, A (fun s ↦ expectedLoss ell (D s)) t ∈ X)
    {μ : ℝ} (hsc : IsStronglyConvexRisk ell X μ)
    {α δ ε_δ c : ℝ} (hε_δ : 0 < ε_δ) (hc : 0 ≤ c)
    (hbw : ∀ (D : ℕ → Measure 𝓩), (∀ t, IsProbabilityMeasure (D t)) →
      ∀ t < T, ENNReal.ofReal ε_δ ≤
        beliefBandwidth ell X δ (A (fun s ↦ expectedLoss ell (D s)) t) (D t))
    (hδ_le : δ ≤ α / Real.sqrt T) :
    (∀ (D : ℕ → Measure 𝓩) (_ : ∀ t, IsProbabilityMeasure (D t))
      (xStar : ℕ → 𝓧) (_ : ∀ t < T, xStar t ∈ X)
      (_ : ∀ t < T, IsMinOn (expectedLoss ell (D t)) X (xStar t)) (t : ℕ), t < T →
      dist (A (fun s ↦ expectedLoss ell (D s)) t) (xStar t) ^ 2 ≤ (2 / μ) * δ) ∧
    ENNReal.ofReal (c * Real.sqrt (T : ℝ)) ≤ fragilityIndex ell X A α T := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hround : ∀ (D : ℕ → Measure 𝓩), (∀ t, IsProbabilityMeasure (D t)) →
      ∀ (xStar : ℕ → 𝓧), (∀ t < T, xStar t ∈ X) →
      (∀ t < T, IsMinOn (expectedLoss ell (D t)) X (xStar t)) →
      ∀ (t : ℕ), t < T →
      expectedLoss ell (D t) (A (fun s ↦ expectedLoss ell (D s)) t) -
        expectedLoss ell (D t) (xStar t) ≤ δ := by
    intro D hD xStar hxStar hmin t ht
    have : IsProbabilityMeasure (D t) := hD t
    let x_t := A (fun s ↦ expectedLoss ell (D s)) t
    have hlt_sInf : ENNReal.ofReal (ε_δ / 2) < beliefBandwidth ell X δ x_t (D t) := by
      refine lt_of_lt_of_le ?_ (hbw D hD t ht)
      exact (ENNReal.ofReal_lt_ofReal_iff hε_δ).mpr (by linarith)
    have hfrag_le : fragility ell X (ε_δ / 2) x_t (D t) ≤ δ := by
      by_contra! hgt
      have hmem : ENNReal.ofReal (ε_δ / 2) ∈
          { ε : ℝ≥0∞ | ε ≠ ∞ ∧ δ < fragility ell X ε.toReal x_t (D t) } := by
        refine ⟨ENNReal.ofReal_ne_top, ?_⟩
        rwa [ENNReal.toReal_ofReal (by positivity)]
      exact not_lt_of_ge (sInf_le hmem) hlt_sInf
    have h_bdd : BddAbove { r : ℝ | ∃ (D' : Measure 𝓩) (_ : IsProbabilityMeasure D'),
        klDiv D' (D t) ≤ ENNReal.ofReal (ε_δ / 2) ∧ r = excessRisk ell X D' x_t } := by
      refine ⟨1, ?_⟩
      rintro r ⟨D', hD', _, rfl⟩
      exact excessRisk_le_one hell_meas hell_mem hX D' x_t
    have hexcess_le : excessRisk ell X (D t) x_t ≤ fragility ell X (ε_δ / 2) x_t (D t) :=
      le_csSup h_bdd ⟨D t, hD t, by simp, rfl⟩
    have h_inf_eq : sInf (expectedLoss ell (D t) '' X) = expectedLoss ell (D t) (xStar t) := by
      refine le_antisymm
        (csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact integral_nonneg fun z ↦ (hell_mem u z).1⟩
          ⟨xStar t, hxStar t ht, rfl⟩) ?_
      refine le_csInf (hX.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hmin t ht hu
    have h_er : excessRisk ell X (D t) x_t =
        expectedLoss ell (D t) x_t - sInf (expectedLoss ell (D t) '' X) := rfl
    linarith
  refine ⟨?_, ?_⟩
  · intro D hD xStar hxStar hmin t ht
    have : IsProbabilityMeasure (D t) := hD t
    have hsc_t := hsc.2 (D t) (hA_mem D hD t ht) (hxStar t ht) (hmin t ht)
    have hloss_t := hround D hD xStar hxStar hmin t ht
    have hμ_pos := hsc.1
    rw [div_mul_eq_mul_div, le_div_iff₀' hμ_pos]
    linarith
  · refine le_sSup ⟨c * Real.sqrt (T : ℝ), mul_nonneg hc hsqrtT_pos.le, rfl, ?_⟩
    intro D hD _ xStar hxStar hmin _
    calc
      Optimization.dynamicRegret (fun s ↦ expectedLoss ell (D s))
          (A (fun s ↦ expectedLoss ell (D s))) xStar T
        ≤ ∑ _t ∈ Finset.range T, δ :=
          Finset.sum_le_sum fun t ht ↦ hround D hD xStar hxStar hmin t (Finset.mem_range.mp ht)
      _ = (T : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (α / Real.sqrt T) := mul_le_mul_of_nonneg_left hδ_le hT_pos.le
      _ = α * Real.sqrt T := by
          have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
          calc
            (T : ℝ) * (α / Real.sqrt T) = (Real.sqrt T * Real.sqrt T) * (α / Real.sqrt T) := by
              rw [hsq]
            _ = α * Real.sqrt T := by field_simp [hsqrtT_pos.ne']

/-- Corollary 3: unified robustness triad linking fragility, belief
bandwidth, and Fragility Index — smaller `Frag_ε₂(x, D) ≤ δ` implies `Frag_ε₁(x, D) ≤ Frag_ε₂(x, D)`
for `ε₁ ≤ ε₂` and `BW_δ(x, D) ≥ ENNReal.ofReal ε₂`, while `FI_α(A, T) ≥ ENNReal.ofReal (c √T)`
implies `BW_δ(xAvg, D) ≥ ENNReal.ofReal (δ ^ 2 / 8)`. -/
theorem robustness_triad {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc 0 1)
    {X : Set 𝓧} (hX : X.Nonempty)
    {D : Measure 𝓩} [IsProbabilityMeasure D] (x : 𝓧)
    {ε₁ ε₂ δ : ℝ} (hε₁₂ : ε₁ ≤ ε₂) (hδ : 0 < δ)
    (hfrag₂ : fragility ell X ε₂ x D ≤ δ)
    {A : (ℕ → 𝓧 → ℝ) → ℕ → 𝓧}
    {xAvg xStar : 𝓧} (hxStar : xStar ∈ X)
    (hmin : IsMinOn (expectedLoss ell D) X xStar)
    {T : ℕ} (hT : 1 ≤ T) {α c : ℝ} (hc : 0 < c)
    (hfi : ENNReal.ofReal (c * Real.sqrt (T : ℝ)) ≤ fragilityIndex ell X A α T)
    (havg_le : (T : ℝ) * expectedLoss ell D xAvg ≤
      ∑ t ∈ Finset.range T, expectedLoss ell D (A (fun _ ↦ expectedLoss ell D) t))
    (hT_large : α / Real.sqrt T ≤ δ / 2) :
    fragility ell X ε₁ x D ≤ fragility ell X ε₂ x D ∧
      ENNReal.ofReal ε₂ ≤ beliefBandwidth ell X δ x D ∧
      ENNReal.ofReal (δ ^ 2 / 8) ≤ beliefBandwidth ell X δ xAvg D := by
  have h_bdd₂ : BddAbove { r : ℝ | ∃ (D' : Measure 𝓩) (_ : IsProbabilityMeasure D'),
      klDiv D' D ≤ ENNReal.ofReal ε₂ ∧ r = excessRisk ell X D' x } := by
    refine ⟨1, ?_⟩
    rintro r ⟨D', hD', _, rfl⟩
    exact excessRisk_le_one hell_meas hell_mem hX D' x
  have hmono : fragility ell X ε₁ x D ≤ fragility ell X ε₂ x D := by
    have hne₁ : { r : ℝ | ∃ (D' : Measure 𝓩) (_ : IsProbabilityMeasure D'),
        klDiv D' D ≤ ENNReal.ofReal ε₁ ∧ r = excessRisk ell X D' x }.Nonempty :=
      ⟨excessRisk ell X D x, D, inferInstance, by simp, rfl⟩
    refine csSup_le hne₁ ?_
    rintro r ⟨D', hD', hkl₁, rfl⟩
    refine le_csSup h_bdd₂ ⟨D', hD', ?_, rfl⟩
    exact hkl₁.trans (ENNReal.ofReal_le_ofReal hε₁₂)
  have hbw : ENNReal.ofReal ε₂ ≤ beliefBandwidth ell X δ x D := by
    refine ofReal_le_beliefBandwidth fun ε _ hε_le ↦ ?_
    have hne : { r : ℝ | ∃ (D' : Measure 𝓩) (_ : IsProbabilityMeasure D'),
        klDiv D' D ≤ ENNReal.ofReal ε ∧ r = excessRisk ell X D' x }.Nonempty :=
      ⟨excessRisk ell X D x, D, inferInstance, by simp, rfl⟩
    have hle₂ : fragility ell X ε x D ≤ fragility ell X ε₂ x D := by
      refine csSup_le hne ?_
      rintro r ⟨D', hD', hkl, rfl⟩
      exact le_csSup h_bdd₂ ⟨D', hD', hkl.trans (ENNReal.ofReal_le_ofReal hε_le), rfl⟩
    exact hle₂.trans hfrag₂
  have hbw_fi := beliefBandwidth_ge_of_fragilityIndex hell_meas hell_mem hX hxStar hmin
    hT hc hδ hfi havg_le hT_large
  exact ⟨hmono, hbw, hbw_fi⟩

private lemma mem_fin2Simplex_iff (x : Fin 2 → ℝ) :
    x ∈ Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ)) ↔
      (∀ i : Fin 2, 0 ≤ x i) ∧ x 0 + x 1 = 1 := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp [Fin.sum_univ_two]

private lemma mem_Icc_of_mem_fin2Simplex {x : Fin 2 → ℝ}
    (hx : x ∈ Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))) :
    x 0 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, hsum⟩ := (mem_fin2Simplex_iff x).mp hx
  exact ⟨h0 0, by linarith [h0 1]⟩

private lemma convex_fin2Simplex :
    Convex ℝ (Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hxsum⟩ := (mem_fin2Simplex_iff x).mp hx
  obtain ⟨hy0, hysum⟩ := (mem_fin2Simplex_iff y).mp hy
  refine (mem_fin2Simplex_iff _).mpr ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * x 0 + b * y 0 + (a * x 1 + b * y 1)
        = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
      _ = a * 1 + b * 1 := by rw [hxsum, hysum]
      _ = 1 := by linarith

/-- Counterexample to `\label{prop:bandwidth-to-fi}` (`main.tex:995-1011`) as literally stated
when `δ > 0` is fixed independent of `T`: for every `δ > 0`, `μ ∈ (0, 4]`, `ε_δ > 0`, `α > 0`,
and `c > 0`, taking `X ⊆ (Fin 2 → ℝ)` to be the standard `2`-simplex (image of
`Convexity.StdSimplex ℝ (Fin 2)` in `Fin 2 → ℝ`), the quadratic strongly convex loss
`ell x _ := (μ / 2) * (max 0 (min 1 (x 0)) - 1 / 2) ^ 2` (which equals
`(μ / 2) * (x 0 - 1 / 2) ^ 2` on `X`, satisfies `ell x z ∈ Icc 0 1` globally, `IsStronglyConvexRisk`
with parameter `μ`, and `IsConvexLipschitzLoss` on `X` with constant `μ / 2`), and the constant
algorithm `A _ _ := ![1 / 2 + t, 1 / 2 - t]` with `t := min (1 / 4) (Real.sqrt (δ / μ))`, we have
`beliefBandwidth ell X δ (A ... s) (D s) = ⊤ ≥ ENNReal.ofReal ε_δ` uniformly across all `D` and
rounds `s`, yet for `T > (α / ((μ / 2) * t ^ 2)) ^ 2`, `fragilityIndex ell X A α T = 0`, which is
strictly below `ENNReal.ofReal (c * Real.sqrt (T : ℝ))`. -/
theorem bandwidth_to_fi_counterexample
    {δ μ ε_δ α c : ℝ} (hδ : 0 < δ) (hμ0 : 0 < μ) (hμ4 : μ ≤ 4)
    (hε : 0 < ε_δ) (hα : 0 < α) (hc : 0 < c) :
    let X : Set (Fin 2 → ℝ) :=
      Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))
    let t : ℝ := min (1 / 4) (Real.sqrt (δ / μ))
    let ell : (Fin 2 → ℝ) → Unit → ℝ :=
      fun x _ ↦ (μ / 2) * (max 0 (min 1 (x 0)) - 1 / 2) ^ 2
    let A : (ℕ → (Fin 2 → ℝ) → ℝ) → ℕ → (Fin 2 → ℝ) :=
      fun _ _ ↦ ![1 / 2 + t, 1 / 2 - t]
    X.Nonempty ∧
    Convex ℝ X ∧
    (∀ x, Measurable (ell x)) ∧
    (∀ x z, ell x z ∈ Icc 0 1) ∧
    (∀ x ∈ X, ∀ z, ell x z = (μ / 2) * (x 0 - 1 / 2) ^ 2) ∧
    IsStronglyConvexRisk ell X μ ∧
    (∀ (D : ℕ → Measure Unit), (∀ s, IsProbabilityMeasure (D s)) →
      IsConvexLipschitzLoss X (μ / 2) (fun s ↦ expectedLoss ell (D s))) ∧
    (∀ (D : ℕ → Measure Unit), (∀ s, IsProbabilityMeasure (D s)) →
      ∀ s, A (fun r ↦ expectedLoss ell (D r)) s ∈ X) ∧
    (0 < ENNReal.ofReal ε_δ) ∧
    (∀ (D : ℕ → Measure Unit), (∀ s, IsProbabilityMeasure (D s)) → ∀ s,
      beliefBandwidth ell X δ (A (fun r ↦ expectedLoss ell (D r)) s) (D s) = ⊤ ∧
      ENNReal.ofReal ε_δ ≤
        beliefBandwidth ell X δ (A (fun r ↦ expectedLoss ell (D r)) s) (D s)) ∧
    (∃ T : ℕ, 1 ≤ T ∧
      fragilityIndex ell X A α T = 0 ∧
      fragilityIndex ell X A α T < ENNReal.ofReal (c * Real.sqrt (T : ℝ))) := by
  dsimp only
  let X : Set (Fin 2 → ℝ) :=
    Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))
  let t : ℝ := min (1 / 4) (Real.sqrt (δ / μ))
  let ell : (Fin 2 → ℝ) → Unit → ℝ :=
    fun x _ ↦ (μ / 2) * (max 0 (min 1 (x 0)) - 1 / 2) ^ 2
  let a : Fin 2 → ℝ := ![1 / 2 + t, 1 / 2 - t]
  let A : (ℕ → (Fin 2 → ℝ) → ℝ) → ℕ → (Fin 2 → ℝ) := fun _ _ ↦ a
  let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hδ hμ0))
  have ht_le : t ≤ 1 / 4 := min_le_left _ _
  have ht_sqrt : t ≤ Real.sqrt (δ / μ) := min_le_right _ _
  have hx₀_mem : x₀ ∈ X := by
    refine (mem_fin2Simplex_iff x₀).mpr ⟨fun i ↦ ?_, by norm_num [x₀]⟩
    fin_cases i <;> norm_num [x₀]
  have ha_mem : a ∈ X := by
    refine (mem_fin2Simplex_iff a).mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ 1 / 2 + t; linarith
      · change 0 ≤ 1 / 2 - t; linarith
    · simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hell_meas : ∀ x, Measurable (ell x) := fun _ ↦ measurable_const
  have hell_mem : ∀ x z, ell x z ∈ Icc 0 1 := fun x _ ↦ by
    let u := max (0 : ℝ) (min 1 (x 0))
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hsq : (u - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    exact ⟨by positivity, by dsimp [ell, u]; nlinarith⟩
  have hell_on_X : ∀ x ∈ X, ∀ z, ell x z = (μ / 2) * (x 0 - 1 / 2) ^ 2 := by
    intro x hx _
    have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := mem_Icc_of_mem_fin2Simplex hx
    simp only [ell, min_eq_right hx0.2, max_eq_right hx0.1]
  have hexp_eq : ∀ (D' : Measure Unit) [IsProbabilityMeasure D'] (x : Fin 2 → ℝ),
      expectedLoss ell D' x = ell x () := by
    intro D' _ x
    change ∫ _, ell x () ∂D' = ell x ()
    rw [integral_const]
    simp [Measure.real, smul_eq_mul]
  have hmin_x₀ : ∀ (D' : Measure Unit) [IsProbabilityMeasure D'],
      IsMinOn (expectedLoss ell D') X x₀ := by
    intro D' _ u hu
    change expectedLoss ell D' x₀ ≤ expectedLoss ell D' u
    rw [hexp_eq D' x₀, hexp_eq D' u, hell_on_X x₀ hx₀_mem (), hell_on_X u hu ()]
    have h0 : (μ / 2) * (x₀ 0 - 1 / 2) ^ 2 = 0 := by simp [x₀]
    rw [h0]
    positivity
  have hinf_zero : ∀ (D' : Measure Unit) [IsProbabilityMeasure D'],
      sInf (expectedLoss ell D' '' X) = 0 := by
    intro D' _
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀_mem, ?_⟩
      · rintro _ ⟨u, _, rfl⟩
        rw [hexp_eq D' u]
        exact (hell_mem u ()).1
      · rw [hexp_eq D' x₀, hell_on_X x₀ hx₀_mem ()]
        simp [x₀]
    · refine le_csInf ⟨0, ⟨x₀, hx₀_mem, ?_⟩⟩ ?_
      · rw [hexp_eq D' x₀, hell_on_X x₀ hx₀_mem ()]
        simp [x₀]
      · rintro _ ⟨u, _, rfl⟩
        rw [hexp_eq D' u]
        exact (hell_mem u ()).1
  have hdist_le : ∀ {x y : Fin 2 → ℝ}, x ∈ X → y ∈ X → dist x y ≤ |x 0 - y 0| := by
    intro x y hx hy
    rw [dist_pi_le_iff (abs_nonneg _)]
    intro i
    fin_cases i
    · simp [Real.dist_eq]
    · have hx_sum : x 0 + x 1 = 1 := ((mem_fin2Simplex_iff x).mp hx).2
      have hy_sum : y 0 + y 1 = 1 := ((mem_fin2Simplex_iff y).mp hy).2
      have h1 : x 1 - y 1 = -(x 0 - y 0) := by linarith
      rw [Real.dist_eq]
      change |x 1 - y 1| ≤ |x 0 - y 0|
      rw [h1, neg_sub, abs_sub_comm]
  have hsc : IsStronglyConvexRisk ell X μ := by
    refine ⟨hμ0, fun D' hD' x xStar hx hxStar hmin ↦ ?_⟩
    have hxStar_le : expectedLoss ell D' xStar ≤ expectedLoss ell D' x₀ := hmin hx₀_mem
    rw [hexp_eq D' xStar, hexp_eq D' x₀, hell_on_X xStar hxStar (),
      hell_on_X x₀ hx₀_mem ()] at hxStar_le
    have hx₀_val : (μ / 2) * (x₀ 0 - 1 / 2) ^ 2 = 0 := by simp [x₀]
    have hxStar0 : xStar 0 = 1 / 2 := by
      have hsq_le : (xStar 0 - 1 / 2) ^ 2 ≤ 0 := by nlinarith
      nlinarith
    have hd_le : dist x xStar ≤ |x 0 - 1 / 2| := by
      simpa [hxStar0] using hdist_le hx hxStar
    have hd_sq : dist x xStar ^ 2 ≤ (x 0 - 1 / 2) ^ 2 := by
      calc
        dist x xStar ^ 2 ≤ |x 0 - 1 / 2| ^ 2 := pow_le_pow_left₀ dist_nonneg hd_le 2
        _ = (x 0 - 1 / 2) ^ 2 := sq_abs _
    rw [hexp_eq D' x, hexp_eq D' xStar, hell_on_X x hx (), hell_on_X xStar hxStar (), hxStar0]
    have hxStar_val : (μ / 2) * ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 0 := by ring
    rw [hxStar_val, sub_zero]
    exact mul_le_mul_of_nonneg_left hd_sq (by positivity)
  have hcl : ∀ (D : ℕ → Measure Unit), (∀ s, IsProbabilityMeasure (D s)) →
      IsConvexLipschitzLoss X (μ / 2) (fun s ↦ expectedLoss ell (D s)) := by
    intro D hD
    refine ⟨by positivity, fun s ↦ ⟨?_, ?_⟩⟩
    · have : IsProbabilityMeasure (D s) := hD s
      refine convexOn_iff_forall_pos.mpr ⟨convex_fin2Simplex, ?_⟩
      intro x hx y hy p q hp hq hpq
      have hmem : p • x + q • y ∈ X := convex_fin2Simplex hx hy hp.le hq.le hpq
      dsimp only
      rw [hexp_eq (D s) (p • x + q • y), hexp_eq (D s) x, hexp_eq (D s) y,
        hell_on_X _ hmem (), hell_on_X x hx (), hell_on_X y hy ()]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcomb : p * x 0 + q * y 0 - 1 / 2 = p * (x 0 - 1 / 2) + q * (y 0 - 1 / 2) := by
        calc
          p * x 0 + q * y 0 - 1 / 2
            = p * x 0 + q * y 0 - (p + q) * (1 / 2) := by rw [hpq, one_mul]
          _ = p * (x 0 - 1 / 2) + q * (y 0 - 1 / 2) := by ring
      rw [hcomb]
      have hdiff :
          p * ((μ / 2) * (x 0 - 1 / 2) ^ 2) + q * ((μ / 2) * (y 0 - 1 / 2) ^ 2) -
              (μ / 2) * (p * (x 0 - 1 / 2) + q * (y 0 - 1 / 2)) ^ 2 =
            (μ / 2) * p * q * (x 0 - y 0) ^ 2 := by
        calc
          p * ((μ / 2) * (x 0 - 1 / 2) ^ 2) + q * ((μ / 2) * (y 0 - 1 / 2) ^ 2) -
              (μ / 2) * (p * (x 0 - 1 / 2) + q * (y 0 - 1 / 2)) ^ 2
            = (μ / 2) * (p * (1 - p) * (x 0 - 1 / 2) ^ 2 + q * (1 - q) * (y 0 - 1 / 2) ^ 2 -
                2 * p * q * (x 0 - 1 / 2) * (y 0 - 1 / 2)) := by ring
          _ = (μ / 2) * (p * q * (x 0 - 1 / 2) ^ 2 + q * p * (y 0 - 1 / 2) ^ 2 -
                2 * p * q * (x 0 - 1 / 2) * (y 0 - 1 / 2)) := by
              have hp1 : 1 - p = q := by linarith
              have hq1 : 1 - q = p := by linarith
              rw [hp1, hq1]
          _ = (μ / 2) * p * q * (x 0 - y 0) ^ 2 := by ring
      have hnonneg : 0 ≤ (μ / 2) * p * q * (x 0 - y 0) ^ 2 := by positivity
      linarith
    · have : IsProbabilityMeasure (D s) := hD s
      intro x hx y hy
      dsimp only
      rw [hexp_eq (D s) x, hexp_eq (D s) y, hell_on_X x hx (), hell_on_X y hy ()]
      have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := mem_Icc_of_mem_fin2Simplex hx
      have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := mem_Icc_of_mem_fin2Simplex hy
      have hfac :
          |(μ / 2) * (x 0 - 1 / 2) ^ 2 - (μ / 2) * (y 0 - 1 / 2) ^ 2| =
            (μ / 2) * |x 0 + y 0 - 1| * |x 0 - y 0| := by
        have hid :
            (μ / 2) * (x 0 - 1 / 2) ^ 2 - (μ / 2) * (y 0 - 1 / 2) ^ 2 =
              (μ / 2) * ((x 0 + y 0 - 1) * (x 0 - y 0)) := by ring
        rw [hid, abs_mul, abs_mul, abs_of_pos (by positivity), mul_assoc]
      have hmid : |x 0 + y 0 - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx0.1, hx0.2, hy0.1, hy0.2]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) 0
      calc
        |(μ / 2) * (x 0 - 1 / 2) ^ 2 - (μ / 2) * (y 0 - 1 / 2) ^ 2|
          = (μ / 2) * |x 0 + y 0 - 1| * |x 0 - y 0| := hfac
        _ ≤ (μ / 2) * 1 * ‖x - y‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmid (by positivity)) hcoord (abs_nonneg _)
              (by positivity)
        _ = (μ / 2) * ‖x - y‖ := by ring
  have hbw : ∀ (D : ℕ → Measure Unit), (∀ s, IsProbabilityMeasure (D s)) → ∀ s,
      beliefBandwidth ell X δ (A (fun r ↦ expectedLoss ell (D r)) s) (D s) = ⊤ ∧
      ENNReal.ofReal ε_δ ≤
        beliefBandwidth ell X δ (A (fun r ↦ expectedLoss ell (D r)) s) (D s) := by
    intro D _ s
    have h_excess_a : ∀ (D' : Measure Unit) [IsProbabilityMeasure D'],
        excessRisk ell X D' a ≤ δ / 2 := by
      intro D' _
      have her : excessRisk ell X D' a = (μ / 2) * t ^ 2 := by
        have h_er_def : excessRisk ell X D' a =
            expectedLoss ell D' a - sInf (expectedLoss ell D' '' X) := rfl
        rw [h_er_def, hexp_eq D' a, hell_on_X a ha_mem (), hinf_zero D', sub_zero]
        simp [a]
      rw [her]
      have ht_sq : t ^ 2 ≤ δ / μ := by
        calc
          t ^ 2 ≤ Real.sqrt (δ / μ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_sqrt 2
          _ = δ / μ := Real.sq_sqrt (div_nonneg hδ.le hμ0.le)
      calc
        (μ / 2) * t ^ 2 ≤ (μ / 2) * (δ / μ) :=
            mul_le_mul_of_nonneg_left ht_sq (by positivity)
        _ = δ / 2 := by field_simp [hμ0.ne']
    have hfrag_le : ∀ ε : ℝ, 0 ≤ ε → fragility ell X ε a (D s) ≤ δ := by
      intro ε _
      have hne : { r : ℝ | ∃ (D' : Measure Unit) (_ : IsProbabilityMeasure D'),
          klDiv D' (D s) ≤ ENNReal.ofReal ε ∧ r = excessRisk ell X D' a }.Nonempty :=
        ⟨excessRisk ell X (D s) a, D s, inferInstance, by simp, rfl⟩
      refine (csSup_le hne ?_).trans (half_le_self hδ.le)
      rintro r ⟨D', hD', _, rfl⟩
      exact h_excess_a D'
    have htop : beliefBandwidth ell X δ a (D s) = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      have hle := ofReal_le_beliefBandwidth (ell := ell) (X := X) (δ := δ) (ε₀ := (r : ℝ))
        (x := a) (D := D s) fun ε hε0 _ ↦ hfrag_le ε hε0
      simpa using hle
    exact ⟨htop, htop ▸ le_top⟩
  have hfi_zero : ∃ T : ℕ, 1 ≤ T ∧
      fragilityIndex ell X A α T = 0 ∧
      fragilityIndex ell X A α T < ENNReal.ofReal (c * Real.sqrt (T : ℝ)) := by
    let Δ : ℝ := (μ / 2) * t ^ 2
    have hΔ_pos : 0 < Δ := mul_pos (half_pos hμ0) (sq_pos_of_pos ht_pos)
    let T : ℕ := Nat.floor ((α / Δ) ^ 2) + 1
    have hT_ge : 1 ≤ T := Nat.le_add_left 1 _
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hT_gt : (α / Δ) ^ 2 < (T : ℝ) := by
      simpa [T, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((α / Δ) ^ 2)
    have hsqrt_gt : α / Δ < Real.sqrt (T : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hα.le hΔ_pos.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hT_gt
    have hreg_gt : α * Real.sqrt (T : ℝ) < (T : ℝ) * Δ := by
      have hmul1 : α < Δ * Real.sqrt (T : ℝ) := by
        have h1 := (div_lt_iff₀ hΔ_pos).mp hsqrt_gt
        linarith
      have hmul2 := mul_lt_mul_of_pos_right hmul1 hsqrtT_pos
      have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
        Real.mul_self_sqrt hT_pos.le
      calc
        α * Real.sqrt (T : ℝ) < (Δ * Real.sqrt (T : ℝ)) * Real.sqrt (T : ℝ) := hmul2
        _ = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * Δ := by ring
        _ = (T : ℝ) * Δ := by rw [hsq]
    have hempty_fi :
        { S : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ S = ENNReal.ofReal s ∧
          ∀ (D : ℕ → Measure Unit) (_ : ∀ t, IsProbabilityMeasure (D t))
            (_ : ∀ t, klDiv (D (t + 1)) (D t) ≠ ∞)
            (xStar : ℕ → Fin 2 → ℝ) (_ : ∀ t < T, xStar t ∈ X)
            (_ : ∀ t < T, IsMinOn (expectedLoss ell (D t)) X (xStar t)),
            klDriftPathLength D T ≤ s →
            Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
              (A (fun t ↦ expectedLoss ell (D t))) xStar T ≤
                α * Real.sqrt (T : ℝ) } = ∅ := by
      ext S
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨s, hs_nonneg, _, hs_spec⟩
      let D₀ : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
      have hdrift_zero : klDriftPathLength D₀ T ≤ s := by
        have hzero : klDriftPathLength D₀ T = 0 := by
          simp [klDriftPathLength_def, klDrift_def, D₀, klDiv_self]
        linarith
      have hbound := hs_spec D₀ (fun _ ↦ inferInstance) (fun _ ↦ by simp [D₀])
        (fun _ ↦ x₀) (fun _ _ ↦ hx₀_mem) (fun r _ ↦ hmin_x₀ (D₀ r)) hdrift_zero
      have hdyn_eq :
          Optimization.dynamicRegret (fun r ↦ expectedLoss ell (D₀ r))
            (A (fun r ↦ expectedLoss ell (D₀ r))) (fun _ ↦ x₀) T = (T : ℝ) * Δ := by
        rw [Optimization.dynamicRegret_def]
        have hterm : ∀ r ∈ Finset.range T,
            expectedLoss ell (D₀ r) a - expectedLoss ell (D₀ r) x₀ = Δ := by
          intro r _
          rw [hexp_eq (D₀ r) a, hexp_eq (D₀ r) x₀, hell_on_X a ha_mem (),
            hell_on_X x₀ hx₀_mem ()]
          simp [a, x₀, Δ]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hdyn_eq] at hbound
      linarith
    have hfi_eq : fragilityIndex ell X A α T = 0 := by
      simp [fragilityIndex, hempty_fi]
    refine ⟨T, hT_ge, hfi_eq, ?_⟩
    rw [hfi_eq]
    exact ENNReal.ofReal_pos.mpr (mul_pos hc hsqrtT_pos)
  exact ⟨⟨x₀, hx₀_mem⟩, convex_fin2Simplex, hell_meas, hell_mem, hell_on_X,
    hsc, hcl, fun _ _ _ ↦ ha_mem, ENNReal.ofReal_pos.mpr hε, hbw, hfi_zero⟩

/-- Witness illustrating the necessity of `hT_large : α / √T ≤ δ / 2` in
`\label{lem:bandwidth-vs-fi}` (`main.tex:346-356`): for `T = 1`, `α = 2`, and `δ = 1 / 2` (so
`α / √T = 2 > 1 / 4 = δ / 2`), the constant suboptimal algorithm `A _ _ := ![1, 0]` on the
standard `2`-simplex `X ⊆ (Fin 2 → ℝ)` under `ell x _ := max 0 (min 1 (x 0))` (equal to `x 0` on
`X`) satisfies `FI_2(A, 1) = ⊤` (in particular `ENNReal.ofReal (1 * √1) ≤ FI_2(A, 1)`), while
`BW_{1/2}(xAvg, D₀) = 0 < ENNReal.ofReal ((1 / 2)^2 / 8)`. -/
theorem lem_bandwidth_vs_fi_small_T_witness :
    let X : Set (Fin 2 → ℝ) :=
      Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))
    let ell : (Fin 2 → ℝ) → Unit → ℝ := fun x _ ↦ max 0 (min 1 (x 0))
    let A : (ℕ → (Fin 2 → ℝ) → ℝ) → ℕ → (Fin 2 → ℝ) := fun _ _ ↦ ![1, 0]
    let D₀ : Measure Unit := Measure.dirac ()
    let xAvg : Fin 2 → ℝ :=
      (1 : ℝ)⁻¹ • ∑ t ∈ Finset.range 1, A (fun _ ↦ expectedLoss ell D₀) t
    let xStar : Fin 2 → ℝ := ![0, 1]
    X.Nonempty ∧
    (∀ x, Measurable (ell x)) ∧
    (∀ x z, ell x z ∈ Icc 0 1) ∧
    (∀ z, ConvexOn ℝ X (fun x ↦ ell x z)) ∧
    (∀ t < 1, A (fun _ ↦ expectedLoss ell D₀) t ∈ X) ∧
    xStar ∈ X ∧
    IsMinOn (expectedLoss ell D₀) X xStar ∧
    (1 / 2 : ℝ) / 2 < (2 : ℝ) / Real.sqrt (1 : ℝ) ∧
    fragilityIndex ell X A 2 1 = ⊤ ∧
    ENNReal.ofReal (1 * Real.sqrt (1 : ℝ)) ≤ fragilityIndex ell X A 2 1 ∧
    beliefBandwidth ell X (1 / 2) xAvg D₀ = 0 ∧
    beliefBandwidth ell X (1 / 2) xAvg D₀ < ENNReal.ofReal ((1 / 2 : ℝ) ^ 2 / 8) := by
  dsimp only
  let X : Set (Fin 2 → ℝ) :=
    Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))
  let ell : (Fin 2 → ℝ) → Unit → ℝ := fun x _ ↦ max 0 (min 1 (x 0))
  let xBad : Fin 2 → ℝ := ![1, 0]
  let A : (ℕ → (Fin 2 → ℝ) → ℝ) → ℕ → (Fin 2 → ℝ) := fun _ _ ↦ xBad
  let D₀ : Measure Unit := Measure.dirac ()
  let xAvg : Fin 2 → ℝ :=
    (1 : ℝ)⁻¹ • ∑ t ∈ Finset.range 1, A (fun _ ↦ expectedLoss ell D₀) t
  let xStar : Fin 2 → ℝ := ![0, 1]
  have hxStar_mem : xStar ∈ X := by
    refine (mem_fin2Simplex_iff xStar).mpr ⟨fun i ↦ ?_, by norm_num [xStar]⟩
    fin_cases i <;> norm_num [xStar]
  have hxBad_mem : xBad ∈ X := by
    refine (mem_fin2Simplex_iff xBad).mpr ⟨fun i ↦ ?_, by norm_num [xBad]⟩
    fin_cases i <;> norm_num [xBad]
  have hell_mem : ∀ x z, ell x z ∈ Icc 0 1 := fun x _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hell_on_X : ∀ x ∈ X, ∀ z, ell x z = x 0 := by
    intro x hx _
    have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := mem_Icc_of_mem_fin2Simplex hx
    simp only [ell, min_eq_right hx0.2, max_eq_right hx0.1]
  have hexp_eq : ∀ (D' : Measure Unit) [IsProbabilityMeasure D'] (x : Fin 2 → ℝ),
      expectedLoss ell D' x = ell x () := by
    intro D' _ x
    change ∫ _, ell x () ∂D' = ell x ()
    rw [integral_const]
    simp [Measure.real, smul_eq_mul]
  have hell_conv : ∀ z, ConvexOn ℝ X (fun x ↦ ell x z) := by
    intro z
    refine convexOn_iff_forall_pos.mpr ⟨convex_fin2Simplex, ?_⟩
    intro x hx y hy a b ha hb hab
    have hmem : a • x + b • y ∈ X := convex_fin2Simplex hx hy ha.le hb.le hab
    rw [hell_on_X _ hmem z, hell_on_X x hx z, hell_on_X y hy z]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_refl]
  have hmin : IsMinOn (expectedLoss ell D₀) X xStar := by
    intro u hu
    change expectedLoss ell D₀ xStar ≤ expectedLoss ell D₀ u
    rw [hexp_eq D₀ xStar, hexp_eq D₀ u, hell_on_X xStar hxStar_mem (), hell_on_X u hu ()]
    have hx0 : xStar 0 = 0 := by simp [xStar]
    rw [hx0]
    exact (mem_Icc_of_mem_fin2Simplex hu).1
  have hxAvg_eq : xAvg = xBad := by
    simp [xAvg, A]
  have hfi_top : fragilityIndex ell X A 2 1 = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    refine le_sSup ⟨(r : ℝ), r.coe_nonneg, (ENNReal.ofReal_coe_nnreal).symm, ?_⟩
    intro D hD _ xStar' hxStar' _ _
    have : IsProbabilityMeasure (D 0) := hD 0
    rw [Optimization.dynamicRegret_def, Finset.sum_range_one]
    simp only [A, hexp_eq (D 0)]
    have hle1 : ell xBad () ≤ 1 := (hell_mem xBad ()).2
    have hge0 : 0 ≤ ell (xStar' 0) () := (hell_mem (xStar' 0) ()).1
    have hsqrt1 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
    norm_num [hsqrt1] at *
    linarith
  have hbw_zero : beliefBandwidth ell X (1 / 2) xAvg D₀ = 0 := by
    rw [hxAvg_eq]
    have hmem0 : (0 : ℝ≥0∞) ∈
        { ε : ℝ≥0∞ | ε ≠ ∞ ∧ (1 / 2 : ℝ) < fragility ell X ε.toReal xBad D₀ } := by
      refine ⟨ENNReal.zero_ne_top, ?_⟩
      have h_bdd : BddAbove { r : ℝ | ∃ (D' : Measure Unit) (_ : IsProbabilityMeasure D'),
          klDiv D' D₀ ≤ ENNReal.ofReal 0 ∧ r = excessRisk ell X D' xBad } := by
        refine ⟨1, ?_⟩
        rintro r ⟨D', hD', _, rfl⟩
        exact excessRisk_le_one (fun _ ↦ measurable_const) hell_mem ⟨xStar, hxStar_mem⟩ D' xBad
      have h_er_one : excessRisk ell X D₀ xBad = 1 := by
        have hinf0 : sInf (expectedLoss ell D₀ '' X) = 0 := by
          refine le_antisymm ?_ ?_
          · refine csInf_le ⟨0, ?_⟩ ⟨xStar, hxStar_mem, ?_⟩
            · rintro _ ⟨u, _, rfl⟩
              rw [hexp_eq D₀ u]
              exact (hell_mem u ()).1
            · rw [hexp_eq D₀ xStar, hell_on_X xStar hxStar_mem ()]
              simp [xStar]
          · refine le_csInf ⟨0, ⟨xStar, hxStar_mem, by
              rw [hexp_eq D₀ xStar, hell_on_X xStar hxStar_mem ()]; simp [xStar]⟩⟩ ?_
            rintro _ ⟨u, _, rfl⟩
            rw [hexp_eq D₀ u]
            exact (hell_mem u ()).1
        have h_er_def : excessRisk ell X D₀ xBad =
            expectedLoss ell D₀ xBad - sInf (expectedLoss ell D₀ '' X) := rfl
        rw [h_er_def, hexp_eq D₀ xBad, hell_on_X xBad hxBad_mem (), hinf0]
        simp [xBad]
      have hfrag_ge : 1 ≤ fragility ell X (0 : ℝ≥0∞).toReal xBad D₀ := by
        simp only [ENNReal.toReal_zero]
        exact le_csSup h_bdd ⟨D₀, inferInstance, by simp, h_er_one.symm⟩
      linarith
    exact le_antisymm (sInf_le hmem0) bot_le
  refine ⟨⟨xStar, hxStar_mem⟩, fun _ ↦ measurable_const, hell_mem, hell_conv,
    fun _ _ ↦ hxBad_mem, hxStar_mem, hmin, ?_, hfi_top, hfi_top ▸ le_top, hbw_zero, ?_⟩
  · norm_num
  · rw [hbw_zero]
    exact ENNReal.ofReal_pos.mpr (by norm_num)

end Papers.arxiv_2510_15222
