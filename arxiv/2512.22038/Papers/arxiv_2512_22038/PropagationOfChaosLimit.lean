module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22038.PropagationOfChaosEstimate
public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinQuadratic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import TauCeti.Probability.Exchangeability.FiniteDeFinetti

/-!
# Fournier–Guillin Rates, Weak Convergence, and Sznitman Chaoticity

Completion of Proposition `\ref{prop:quant_poc}` (`\eqref{eq:fg_rate}`), weak convergence
`μ_t^N ⇒ μ_t`, and Sznitman `μ_t`-chaoticity in Appendix `\ref{app:propagation_of_chaos}` of
Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking
System* (`arXiv:2512.22038`, `main_1225.tex`), proved under
standard Lean axioms.

## Main declarations (`Papers.arxiv_2512_22038.MeanFieldRating`)

* **Fournier–Guillin rates for `alphaN`**:
  `alphaN_le_of_four_lt`, `alphaN_le_of_eq_four`, `alphaN_le_of_lt_four`, `tendsto_alphaN_zero`.
* **End-to-end Proposition `\ref{prop:quant_poc}`**:
  `quant_propagation_of_chaos_fournier_guillin_rate`,
  `quant_propagation_of_chaos_fournier_guillin_rate_of_four_lt`,
  `quant_propagation_of_chaos_fournier_guillin_rate_of_lt_four`,
  `tendsto_quant_propagation_of_chaos`.
* **Weak convergence `μ_t^N ⇒ μ_t`**:
  `tendsto_prob_levyProkhorovEDist_of_tendsto_w2Dist_sq`,
  `tendsto_empiricalMeasure_law_of_tendsto_w2Dist_sq`,
  `tendsto_empiricalMeasure_law_particleTraj`.
* **Sznitman `μ_t`-chaoticity**:
  `kParticleMarginal`, `kParticleMarginal_def`, `IsSznitmanChaotic`, `isSznitmanChaotic_iff`,
  `isSznitmanChaotic_of_tendsto_w2Dist_sq`, `isSznitmanChaotic_particleTraj`.
* **Sharpness counterexample & joint-hypothesis witness**:
  `not_fournierGuillin_sqrtN_log_of_moment_five_halves`,
  `exists_sznitmanChaotic_particleTraj_witness`.

## Source correspondence

* `main_1225.tex`:
  * Appendix `\ref{app:propagation_of_chaos}`, Assumption `\ref{ass:poc_checklist}` and
    Proposition `\ref{prop:quant_poc}` (`\eqref{eq:quant_poc_bound}`, `\eqref{eq:fg_rate}`,
    lines 1183–1280): `alphaN_le_of_eq_four`, `alphaN_le_of_four_lt`, `alphaN_le_of_lt_four`,
    `tendsto_alphaN_zero`, `quant_propagation_of_chaos_fournier_guillin_rate`,
    `tendsto_quant_propagation_of_chaos`, `tendsto_empiricalMeasure_law_particleTraj`,
    `isSznitmanChaotic_particleTraj`.

## Formalization Notes

* In `main_1225.tex` (lines 1261–1265, Proposition
  `\ref{prop:quant_poc}`, `\eqref{eq:fg_rate}`), the `O(N^{-1/2})` rate up to logarithmic factors
  in dimension `2` requires `δ ≥ 2` (finite fourth moments `q = 2 + δ ≥ 4`). For `0 < δ < 2`, the
  sharp Fournier–Guillin rate is `O(N^{-δ/(2+δ)})` (`alphaN_le_of_lt_four`), and
  `not_fournierGuillin_sqrtN_log_of_moment_five_halves` constructs a law with finite
  `(2 + 1/2)`-th moment for which `α_N(T) ≥ (1 / 24) N^{-1/3}`, refuting any
  `C (log(2 + N))^γ / √N` bound when `0 < δ < 2`. Qualitative convergence `α_N(T) → 0`, weak
  convergence `μ_t^N ⇒ μ_t`, and Sznitman `μ_t`-chaoticity hold for every `δ > 0`.
-/

public section

namespace Papers.arxiv_2512_22038.MeanFieldRating

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Private Helpers -/

private lemma hasFiniteMoment_mono_prob {X : Type*} [MeasurableSpace X] [EDist X]
    {p q : ℝ≥0∞} {μ : Measure X} [IsProbabilityMeasure μ] (hpq : p ≤ q)
    (hμ : TauCeti.HasFiniteMoment q μ) : TauCeti.HasFiniteMoment p μ := by
  rw [TauCeti.hasFiniteMoment_def] at hμ ⊢
  obtain ⟨x, hx⟩ := hμ
  exact ⟨x, hx.mono_exponent hpq⟩

private lemma hasFiniteMoment_two_of_two_add {δ : ℝ} (hδ : 0 < δ)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) μ) :
    TauCeti.HasFiniteMoment 2 μ := by
  refine hasFiniteMoment_mono_prob ?_ hμ
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma empW2SqError_eq_integral_empiricalMeasureOfFintype
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) (N : ℕ) [NeZero N] :
    empW2SqError μ N =
      ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
        (TauCeti.wassersteinEDist 2
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) μ).toReal ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ μ) := by
  rw [empW2SqError_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [w2Dist_def, particleEmpiricalMeasure_eq_empiricalMeasureOfFintype x]

/-- Almost-everywhere measurability of the interacting `N`-particle trajectory `particleTraj`. -/
theorem aemeasurable_particleTraj {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {N T : ℕ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2)}
    {Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2)}
    {ε : Ω → Fin T → Fin N → Ξ}
    (hΦ_emp : ∀ t < T, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2)
    (hZ₀ : AEMeasurable Z₀ P) (hε : AEMeasurable ε P) (t : ℕ) :
    AEMeasurable (fun ω i ↦ particleTraj Φ Z₀ ε t i ω) P := by
  induction t with
  | zero =>
    simpa only [particleTraj_zero] using hZ₀
  | succ t ih =>
    by_cases h : t < T
    · refine AEMeasurable.of_eval fun i ↦ ?_
      have harg : AEMeasurable (fun ω ↦
          ((particleTraj Φ Z₀ ε t i ω, fun j ↦ particleTraj Φ Z₀ ε t j ω), ε ω ⟨t, h⟩ i)) P :=
        (((measurable_pi_apply i).comp_aemeasurable ih).prodMk ih).prodMk
          ((measurable_pi_apply i).comp_aemeasurable
            ((measurable_pi_apply (⟨t, h⟩ : Fin T)).comp_aemeasurable hε))
      have heq : (fun ω ↦ particleTraj Φ Z₀ ε (t + 1) i ω) =
          (fun p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
            Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2) ∘
          (fun ω ↦
            ((particleTraj Φ Z₀ ε t i ω, fun j ↦ particleTraj Φ Z₀ ε t j ω), ε ω ⟨t, h⟩ i)) := by
        funext ω
        exact particleTraj_succ_of_lt Φ Z₀ ε h i ω
      rw [heq]
      exact (hΦ_emp t h).comp_aemeasurable harg
    · have heq : (fun ω i ↦ particleTraj Φ Z₀ ε (t + 1) i ω) =
          (fun ω i ↦ particleTraj Φ Z₀ ε t i ω) := by
        funext ω i
        exact particleTraj_succ_of_ge Φ Z₀ ε (not_lt.mp h) i ω
      rw [heq]
      exact ih

/-! ### 1. Fournier–Guillin Empirical-Rate Bounds for `alphaN` -/

/-- **Supercritical Fournier–Guillin rate (`δ > 2`, i.e., `q = 2 + δ > 4`):**
if `μ t` has finite `(2 + δ)`-th moment for all `t ≤ T`, then `α_N(T) ≤ C / √N` for all `N ≥ 1`. -/
theorem alphaN_le_of_four_lt (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ t, IsProbabilityMeasure (μ t)] (T : ℕ) {δ : ℝ} (hδ : 2 < δ)
    (hμ : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t)) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → alphaN μ T N ≤ C / Real.sqrt N := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    MeasureTheory.exists_integral_wassersteinEDist_two_sq_empirical_le_of_four_lt (q := 2 + δ)
      (by linarith)
  let s : Finset ℕ := Finset.range (T + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
  let M : ℝ := s.sup' hs fun t ↦ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ t)
  have hM_ge : (1 : ℝ) ≤ M := by
    have h0 : (1 : ℝ) ≤ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ 0) :=
      le_add_of_nonneg_right (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)
    exact h0.trans (Finset.le_sup' (fun t ↦ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ t))
      (Finset.mem_range.mpr (Nat.zero_lt_succ T)))
  refine ⟨C₀ * M, by positivity, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  refine alphaN_le fun t ht ↦ ?_
  rw [empW2SqError_eq_integral_empiricalMeasureOfFintype (μ t) N]
  have hle := hC₀ N (μ t) (hμ t ht)
  have hMt : 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ t) ≤ M :=
    Finset.le_sup' (fun k ↦ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact hle.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hMt hC₀_pos.le) (Real.sqrt_nonneg _))

/-- **Critical Fournier–Guillin rate (`δ = 2`, i.e., `q = 4`, `\eqref{eq:fg_rate}`):**
if `μ t` has finite fourth moment for all `t ≤ T`, then
`α_N(T) ≤ C * log(2 + N) / √N` for all `N ≥ 1`. -/
theorem alphaN_le_of_eq_four (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ t, IsProbabilityMeasure (μ t)] (T : ℕ)
    (hμ : ∀ t ≤ T, TauCeti.HasFiniteMoment 4 (μ t)) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      alphaN μ T N ≤ C * Real.log (2 + N) / Real.sqrt N := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    MeasureTheory.exists_integral_wassersteinEDist_two_sq_empirical_le_of_eq_four
  let s : Finset ℕ := Finset.range (T + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
  let M : ℝ := s.sup' hs fun t ↦ 1 + ∫ z, ‖z‖ ^ 4 ∂(μ t)
  have hM_ge : (1 : ℝ) ≤ M := by
    have h0 : (1 : ℝ) ≤ 1 + ∫ z, ‖z‖ ^ 4 ∂(μ 0) :=
      le_add_of_nonneg_right (integral_nonneg fun z ↦ by positivity)
    exact h0.trans (Finset.le_sup' (fun t ↦ 1 + ∫ z, ‖z‖ ^ 4 ∂(μ t))
      (Finset.mem_range.mpr (Nat.zero_lt_succ T)))
  refine ⟨C₀ * M, by positivity, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hlog_nonneg : 0 ≤ Real.log (2 + (N : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith)
  refine alphaN_le fun t ht ↦ ?_
  rw [empW2SqError_eq_integral_empiricalMeasureOfFintype (μ t) N]
  have hle := hC₀ N (μ t) (hμ t ht)
  have hMt : 1 + ∫ z, ‖z‖ ^ 4 ∂(μ t) ≤ M :=
    Finset.le_sup' (fun k ↦ 1 + ∫ z, ‖z‖ ^ 4 ∂(μ k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact hle.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMt hC₀_pos.le) hlog_nonneg)
    (Real.sqrt_nonneg _))

/-- **Subcritical Fournier–Guillin rate (`0 < δ < 2`, i.e., `2 < q < 4`):**
if `μ t` has finite `(2 + δ)`-th moment for all `t ≤ T`, then
`α_N(T) ≤ C * N ^ (-(δ / (2 + δ)))` for all `N ≥ 1`. -/
theorem alphaN_le_of_lt_four (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ t, IsProbabilityMeasure (μ t)] (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hμ : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t)) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      alphaN μ T N ≤ C * (N : ℝ) ^ (-(δ / (2 + δ))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    MeasureTheory.exists_integral_wassersteinEDist_two_sq_empirical_le_of_lt_four
      (q := 2 + δ) (by linarith) (by linarith)
  let s : Finset ℕ := Finset.range (T + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
  let M : ℝ := s.sup' hs fun t ↦ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ t)
  have hM_ge : (1 : ℝ) ≤ M := by
    have h0 : (1 : ℝ) ≤ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ 0) :=
      le_add_of_nonneg_right (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)
    exact h0.trans (Finset.le_sup' (fun t ↦ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ t))
      (Finset.mem_range.mpr (Nat.zero_lt_succ T)))
  refine ⟨C₀ * M, by positivity, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  refine alphaN_le fun t ht ↦ ?_
  rw [empW2SqError_eq_integral_empiricalMeasureOfFintype (μ t) N]
  have hle := hC₀ N (μ t) (hμ t ht)
  rw [show (2 + δ - 2) / (2 + δ) = δ / (2 + δ) by ring] at hle
  have hMt : 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ t) ≤ M :=
    Finset.le_sup' (fun k ↦ 1 + ∫ z, ‖z‖ ^ (2 + δ) ∂(μ k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMt hC₀_pos.le)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- **Qualitative convergence of `alphaN`:** for any `δ > 0`, if `μ t` has finite `(2 + δ)`-th
moment for all `t ≤ T`, then `α_{N+1}(T) → 0` as `N → ∞`. -/
theorem tendsto_alphaN_zero (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ t, IsProbabilityMeasure (μ t)] (T : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hμ : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t)) :
    Tendsto (fun N : ℕ ↦ alphaN μ T (N + 1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun N ↦ alphaN_nonneg μ T (N + 1))
    (fun N ↦ alphaN_le fun t ht ↦
      Finset.single_le_sum (fun k _ ↦ empW2SqError_nonneg (μ k) (N + 1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))) ?_
  have hsum : ∀ k ≤ T,
      Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range (k + 1), empW2SqError (μ t) (N + 1))
        atTop (𝓝 0) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      exact (MeasureTheory.tendsto_integral_wassersteinEDist_two_sq_empirical_zero
        (q := 2 + δ) (by linarith) (μ 0) (hμ 0 (Nat.zero_le T))).congr fun N ↦
          (empW2SqError_eq_integral_empiricalMeasureOfFintype (μ 0) (N + 1)).symm
    | succ k ih =>
      have hterm : Tendsto (fun N : ℕ ↦ empW2SqError (μ (k + 1)) (N + 1)) atTop (𝓝 0) :=
        (MeasureTheory.tendsto_integral_wassersteinEDist_two_sq_empirical_zero
          (q := 2 + δ) (by linarith) (μ (k + 1)) (hμ (k + 1) hk)).congr fun N ↦
            (empW2SqError_eq_integral_empiricalMeasureOfFintype (μ (k + 1)) (N + 1)).symm
      simpa only [Finset.sum_range_succ, add_zero] using (ih (Nat.le_of_succ_le hk)).add hterm
  exact hsum T le_rfl

/-! ### 2. End-to-End Proposition `\ref{prop:quant_poc}` (`\eqref{eq:fg_rate}` and Asymptotics) -/

/-- **Proposition `prop:quant_poc` (`\eqref{eq:fg_rate}`, finite 4th moments):**
under Assumption `\ref{ass:poc_checklist}` with finite fourth moments `μ_t ∈ P_4(ℝ²)` and the
`L²`-Lipschitz condition `\eqref{eq:poc_lipschitz}`, there exist `N`-independent constants
`C_T ≥ 0` and `C_FG > 0` such that for every `N ≥ 1`, every interacting `N`-particle system
`\eqref{eq:poc_update}` with finite initial `W₂²` error, and every `t ≤ T`,
`𝔼[W₂²(μ_t^N, μ_t)] ≤ C_T * (𝔼[W₂²(μ_0^N, μ_0)] + C_FG * log(2 + N) / √N)`. -/
theorem quant_propagation_of_chaos_fournier_guillin_rate.{u, v} (T : ℕ) {C_Φ : ℝ} (hC_Φ : 0 ≤ C_Φ)
    {Ξ : Type v} [MeasurableSpace Ξ]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment 4 (μ t))
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    (hlip : ∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
          ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2))) :
    ∃ C_T ≥ (0 : ℝ), ∃ C_FG > (0 : ℝ),
      ∀ (N : ℕ), 1 ≤ N →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
          (ε : Ω → Fin T → Fin N → Ξ),
          (∀ t < T, Measurable fun
            p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
              Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2) →
          HasLaw (fun ω ↦ (Z₀ ω, ε ω))
            ((P.map Z₀).prod (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε t.1)) P →
          Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2) P →
          ∀ t ≤ T,
            Integrable (fun ω ↦
              w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2) P ∧
            ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2 ∂P
              ≤ C_T * (∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2 ∂P +
                  C_FG * Real.log (2 + N) / Real.sqrt N) := by
  obtain ⟨C_T, hC_T, hbound⟩ := quant_propagation_of_chaos.{u, v} T hC_Φ
  obtain ⟨C_FG, hC_FG, hFG⟩ := alphaN_le_of_eq_four μ T hμ_mom
  have hμ2 : ∀ t ≤ T, TauCeti.HasFiniteMoment 2 (μ t) := fun t ht ↦
    hasFiniteMoment_mono_prob (by norm_num : (2 : ℝ≥0∞) ≤ 4) (hμ_mom t ht)
  refine ⟨C_T, hC_T, C_FG, hC_FG, fun N hN Ω _ P _ Z₀ ε hΦ_emp hLaw hZ0_int t ht ↦ ?_⟩
  obtain ⟨hint, hle⟩ :=
    hbound N (by omega) ν_ε Φ μ Z₀ ε hμ2 hΦ_emp hΦ_nl hμ_rec hLaw hZ0_int hlip t ht
  exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hFG N hN)) hC_T)⟩

/-- **Proposition `prop:quant_poc` (supercritical moments `δ > 2`, e.g., Gaussian laws):**
under Assumption `\ref{ass:poc_checklist}` with `δ > 2`, the empirical error term has the sharp
`O(1 / √N)` rate without logarithmic factors. -/
theorem quant_propagation_of_chaos_fournier_guillin_rate_of_four_lt.{u, v}
    (T : ℕ) {C_Φ δ : ℝ} (hC_Φ : 0 ≤ C_Φ) (hδ : 2 < δ)
    {Ξ : Type v} [MeasurableSpace Ξ]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t))
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    (hlip : ∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
          ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2))) :
    ∃ C_T ≥ (0 : ℝ), ∃ C_FG > (0 : ℝ),
      ∀ (N : ℕ), 1 ≤ N →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
          (ε : Ω → Fin T → Fin N → Ξ),
          (∀ t < T, Measurable fun
            p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
              Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2) →
          HasLaw (fun ω ↦ (Z₀ ω, ε ω))
            ((P.map Z₀).prod (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε t.1)) P →
          Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2) P →
          ∀ t ≤ T,
            Integrable (fun ω ↦
              w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2) P ∧
            ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2 ∂P
              ≤ C_T * (∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2 ∂P +
                  C_FG / Real.sqrt N) := by
  obtain ⟨C_T, hC_T, hbound⟩ := quant_propagation_of_chaos.{u, v} T hC_Φ
  obtain ⟨C_FG, hC_FG, hFG⟩ := alphaN_le_of_four_lt μ T hδ hμ_mom
  have hμ2 : ∀ t ≤ T, TauCeti.HasFiniteMoment 2 (μ t) := fun t ht ↦
    hasFiniteMoment_two_of_two_add (by linarith) (hμ_mom t ht)
  refine ⟨C_T, hC_T, C_FG, hC_FG, fun N hN Ω _ P _ Z₀ ε hΦ_emp hLaw hZ0_int t ht ↦ ?_⟩
  obtain ⟨hint, hle⟩ :=
    hbound N (by omega) ν_ε Φ μ Z₀ ε hμ2 hΦ_emp hΦ_nl hμ_rec hLaw hZ0_int hlip t ht
  exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hFG N hN)) hC_T)⟩

/-- **Proposition `prop:quant_poc` (subcritical heavy-tailed moments `0 < δ < 2`):**
under Assumption `\ref{ass:poc_checklist}` with `0 < δ < 2`, the empirical error term has the sharp
Fournier–Guillin rate `O(N ^ (-(δ / (2 + δ))))`. -/
theorem quant_propagation_of_chaos_fournier_guillin_rate_of_lt_four.{u, v}
    (T : ℕ) {C_Φ δ : ℝ} (hC_Φ : 0 ≤ C_Φ) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    {Ξ : Type v} [MeasurableSpace Ξ]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t))
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    (hlip : ∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
          ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2))) :
    ∃ C_T ≥ (0 : ℝ), ∃ C_FG > (0 : ℝ),
      ∀ (N : ℕ), 1 ≤ N →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
          (ε : Ω → Fin T → Fin N → Ξ),
          (∀ t < T, Measurable fun
            p : (EuclideanSpace ℝ (Fin 2) × (Fin N → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
              Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2) →
          HasLaw (fun ω ↦ (Z₀ ω, ε ω))
            ((P.map Z₀).prod (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν_ε t.1)) P →
          Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2) P →
          ∀ t ≤ T,
            Integrable (fun ω ↦
              w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2) P ∧
            ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ Z₀ ε t i ω)) (μ t) ^ 2 ∂P
              ≤ C_T * (∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ ω)) (μ 0) ^ 2 ∂P +
                  C_FG * (N : ℝ) ^ (-(δ / (2 + δ)))) := by
  obtain ⟨C_T, hC_T, hbound⟩ := quant_propagation_of_chaos.{u, v} T hC_Φ
  obtain ⟨C_FG, hC_FG, hFG⟩ := alphaN_le_of_lt_four μ T hδ0 hδ2 hμ_mom
  have hμ2 : ∀ t ≤ T, TauCeti.HasFiniteMoment 2 (μ t) := fun t ht ↦
    hasFiniteMoment_two_of_two_add hδ0 (hμ_mom t ht)
  refine ⟨C_T, hC_T, C_FG, hC_FG, fun N hN Ω _ P _ Z₀ ε hΦ_emp hLaw hZ0_int t ht ↦ ?_⟩
  obtain ⟨hint, hle⟩ :=
    hbound N (by omega) ν_ε Φ μ Z₀ ε hμ2 hΦ_emp hΦ_nl hμ_rec hLaw hZ0_int hlip t ht
  exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hFG N hN)) hC_T)⟩

/-- **Asymptotic `W₂²` propagation of chaos for any `δ > 0`:**
under Assumption `\ref{ass:poc_checklist}` with any `δ > 0`, if the initial empirical `W₂²`
discrepancy vanishes as `N → ∞`, then `𝔼[W₂²(μ_t^{N+1}, μ_t)] → 0` for every `t ≤ T`. -/
theorem tendsto_quant_propagation_of_chaos.{u, v} (T : ℕ) {C_Φ δ : ℝ} (hC_Φ : 0 ≤ C_Φ)
    (hδ : 0 < δ) {Ξ : Type v} [MeasurableSpace Ξ]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Z₀ : ∀ N, Ω N → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (ε : ∀ N, Ω N → Fin T → Fin (N + 1) → Ξ)
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t))
    (hΦ_emp : ∀ N, ∀ t < T, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin (N + 1) → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2)
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    (hLaw : ∀ N, HasLaw (fun ω ↦ (Z₀ N ω, ε N ω))
      (((P N).map (Z₀ N)).prod
        (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν_ε t.1)) (P N))
    (hZ0_int : ∀ N, Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2) (P N))
    (hZ0_lim : Tendsto (fun N ↦ ∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2 ∂(P N))
      atTop (𝓝 0))
    (hlip : ∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
          ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)))
    {t : ℕ} (ht : t ≤ T) :
    Tendsto
      (fun N ↦ ∫ ω,
        w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω)) (μ t) ^ 2
        ∂(P N))
      atTop (𝓝 0) := by
  obtain ⟨C_T, _, hbound⟩ := quant_propagation_of_chaos.{u, v} T hC_Φ
  have hμ2 : ∀ s ≤ T, TauCeti.HasFiniteMoment 2 (μ s) := fun s hs ↦
    hasFiniteMoment_two_of_two_add hδ (hμ_mom s hs)
  have hα : Tendsto (fun N : ℕ ↦ alphaN μ T (N + 1)) atTop (𝓝 0) :=
    tendsto_alphaN_zero μ T hδ hμ_mom
  refine squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
    (by simpa only [add_zero, mul_zero] using (hZ0_lim.add hα).const_mul C_T)
  exact (hbound (N + 1) (Nat.succ_pos N) ν_ε Φ μ (Z₀ N) (ε N) hμ2 (hΦ_emp N) hΦ_nl hμ_rec
    (hLaw N) (hZ0_int N) hlip t ht).2

/-! ### 3. Weak Convergence `μ_t^N ⇒ μ_t` (in Probability and in Law) -/

/-- **Convergence in probability in the Lévy–Prokhorov distance:**
if `𝔼[W₂²(μ_N, μ)] → 0` for a finite-second-moment law `μ`, then for every `r > 0`,
`P_N(d_{LP}(μ_N, μ) > r) → 0`. -/
theorem tendsto_prob_levyProkhorovEDist_of_tendsto_w2Dist_sq.{u}
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N))
    (X : ∀ N, Ω N → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hX_int : ∀ N, Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2) (P N))
    (hW2 : Tendsto (fun N ↦ ∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N))
      atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun N ↦ (P N) {ω | ENNReal.ofReal r <
        levyProkhorovEDist (particleEmpiricalMeasure (X N ω)) μ})
      atTop (𝓝 0) := by
  have hr4 : 0 < r ^ 4 := pow_pos hr 4
  have hr4_ne : ENNReal.ofReal (r ^ 4) ≠ 0 := (ENNReal.ofReal_pos.mpr hr4).ne'
  have hle : ∀ N, (P N) {ω | ENNReal.ofReal r <
      levyProkhorovEDist (particleEmpiricalMeasure (X N ω)) μ} ≤
      ENNReal.ofReal ((∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N)) / r ^ 4) := by
    intro N
    have hsub : {ω | ENNReal.ofReal r <
        levyProkhorovEDist (particleEmpiricalMeasure (X N ω)) μ} ⊆
        {ω | ENNReal.ofReal (r ^ 4) ≤
          ENNReal.ofReal (w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2)} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hge : ENNReal.ofReal r * ENNReal.ofReal r ≤
          TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (X N ω)) μ := by
        by_contra hlt
        exact not_le_of_gt hω
          (TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
            measurable_edist one_le_two (lt_of_not_ge hlt))
      have hne : TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (X N ω)) μ ≠ ∞ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist (hasFiniteMoment_particleEmpiricalMeasure_two (X N ω))).mp hμ
      have hsq := pow_le_pow_left' hge 2
      rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_pow (mul_nonneg hr.le hr.le),
        show (r * r) ^ 2 = r ^ 4 by ring] at hsq
      refine hsq.trans_eq ?_
      rw [ENNReal.ofReal_pow (w2Dist_nonneg _ _), w2Dist_def, ENNReal.ofReal_toReal hne]
    have hmarkov := meas_ge_le_lintegral_div
      (ENNReal.measurable_ofReal.comp_aemeasurable (hX_int N).aestronglyMeasurable.aemeasurable)
      hr4_ne ENNReal.ofReal_ne_top
    simp only [Function.comp_apply] at hmarkov
    refine (measure_mono hsub).trans (hmarkov.trans_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hX_int N) (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_div_of_pos hr4]
  have hlim : Tendsto
      (fun N ↦ ENNReal.ofReal ((∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N)) /
        r ^ 4))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N ↦ (∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N)) /
        r ^ 4) atTop (𝓝 0) := by
      simpa only [zero_div] using hW2.div_const (r ^ 4)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hle

/-- **Weak convergence of random empirical measures (`μ_N ⇒ μ` in law):**
if `𝔼[W₂²(μ_N, μ)] → 0` for a finite-second-moment law `μ`, then for every bounded continuous
functional `F : ProbabilityMeasure ℝ² →ᵇ ℝ`, `𝔼[F(μ_N)] → F(μ)`. -/
theorem tendsto_empiricalMeasure_law_of_tendsto_w2Dist_sq.{u}
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (X : ∀ N, Ω N → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hX_meas : ∀ N, AEMeasurable (X N) (P N))
    (hX_int : ∀ N, Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2) (P N))
    (hW2 : Tendsto (fun N ↦ ∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N))
      atTop (𝓝 0))
    (F : BoundedContinuousFunction (ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) ℝ) :
    Tendsto
      (fun N ↦ ∫ ω, F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) ∂(P N))
      atTop (𝓝 (F μ.toProbabilityMeasure)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let μ_W : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.WassersteinSpace.mk μ.toProbabilityMeasure (by simpa using hμ)
  have hcont : Continuous
      (fun ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) ↦
        F (TauCeti.WassersteinSpace.toProbabilityMeasure ν)) :=
    F.continuous.comp TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 2) (half_pos hε)
  have hpt : ∀ N (ω : Ω N),
      |F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) - F μ.toProbabilityMeasure| ≤
        ε / 2 + (2 * ‖F‖ / δ ^ 2) * w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 := by
    intro N ω
    by_cases hlt : w2Dist (particleEmpiricalMeasure (X N ω)) μ < δ
    · have hmom_x : TauCeti.HasFiniteMoment 2
          ((TauCeti.Probability.empiricalMeasureOfFintype (X N ω) :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
              Measure (EuclideanSpace ℝ (Fin 2))) := by
        rw [← particleEmpiricalMeasure_eq_empiricalMeasureOfFintype (X N ω)]
        exact hasFiniteMoment_particleEmpiricalMeasure_two (X N ω)
      let ν_x : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
        TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) hmom_x
      have hdist_eq : dist ν_x μ_W = w2Dist (particleEmpiricalMeasure (X N ω)) μ := by
        rw [TauCeti.WassersteinSpace.dist_def, w2Dist_def,
          TauCeti.WassersteinSpace.coe_mk, TauCeti.WassersteinSpace.coe_mk,
          ← particleEmpiricalMeasure_eq_empiricalMeasureOfFintype (X N ω),
          Measure.coe_toProbabilityMeasure]
      have hclose := hδ (by rwa [hdist_eq])
      simp only [Real.dist_eq, ν_x, μ_W, TauCeti.WassersteinSpace.coe_mk] at hclose
      have hterm : 0 ≤ (2 * ‖F‖ / δ ^ 2) * w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 :=
        by positivity
      linarith
    · have hge : δ ≤ w2Dist (particleEmpiricalMeasure (X N ω)) μ := not_lt.mp hlt
      have hsq : δ ^ 2 ≤ w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le hge 2
      have hF_bd :
          |F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) - F μ.toProbabilityMeasure| ≤
            2 * ‖F‖ := by
        have h1 : ‖F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω))‖ ≤ ‖F‖ :=
          F.norm_coe_le_norm _
        have h2 : ‖F μ.toProbabilityMeasure‖ ≤ ‖F‖ := F.norm_coe_le_norm _
        rw [Real.norm_eq_abs] at h1 h2
        calc |F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) -
                F μ.toProbabilityMeasure|
            ≤ |F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω))| +
                |F μ.toProbabilityMeasure| := abs_sub _ _
          _ ≤ ‖F‖ + ‖F‖ := add_le_add h1 h2
          _ = 2 * ‖F‖ := by ring
      have hone : 1 ≤ w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 / δ ^ 2 :=
        (one_le_div (sq_pos_of_pos hδ_pos)).mpr hsq
      have hmul : 2 * ‖F‖ ≤ (2 * ‖F‖ / δ ^ 2) * w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 :=
        (mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 2 * ‖F‖)).trans_eq (by ring)
          |>.trans_eq' (mul_one _)
      linarith
  have hev : ∀ᶠ N in atTop,
      (2 * ‖F‖ / δ ^ 2) * ∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N) < ε / 2 := by
    have hlim : Tendsto
        (fun N ↦ (2 * ‖F‖ / δ ^ 2) *
          ∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hW2.const_mul (2 * ‖F‖ / δ ^ 2)
    exact hlim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hev] with N hN
  have hF_cont : Continuous fun x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) ↦
      F (TauCeti.Probability.empiricalMeasureOfFintype x) :=
    F.continuous.comp TauCeti.Probability.continuous_empiricalMeasureOfFintype
  have hF_meas : AEStronglyMeasurable
      (fun ω ↦ F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω))) (P N) :=
    (hF_cont.measurable.comp_aemeasurable (hX_meas N)).aestronglyMeasurable
  have hF_int : Integrable
      (fun ω ↦ F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω))) (P N) :=
    Integrable.of_bound hF_meas ‖F‖ (Eventually.of_forall fun ω ↦ F.norm_coe_le_norm _)
  have hdiff_int : Integrable
      (fun ω ↦ |F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) -
        F μ.toProbabilityMeasure|) (P N) :=
    (hF_int.sub (integrable_const _)).abs
  have hrhs_int : Integrable
      (fun ω ↦ ε / 2 + (2 * ‖F‖ / δ ^ 2) *
        w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2) (P N) :=
    (integrable_const _).add ((hX_int N).const_mul _)
  rw [Real.dist_eq]
  have hsub_eq :
      (∫ ω, F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) ∂(P N)) -
          F μ.toProbabilityMeasure =
        ∫ ω, (F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) -
          F μ.toProbabilityMeasure) ∂(P N) := by
    rw [integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsub_eq]
  calc |∫ ω, (F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) -
            F μ.toProbabilityMeasure) ∂(P N)|
      ≤ ∫ ω, |F (TauCeti.Probability.empiricalMeasureOfFintype (X N ω)) -
            F μ.toProbabilityMeasure| ∂(P N) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε / 2 + (2 * ‖F‖ / δ ^ 2) *
            w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2) ∂(P N) :=
          integral_mono hdiff_int hrhs_int (hpt N)
    _ = ε / 2 + (2 * ‖F‖ / δ ^ 2) *
          ∫ ω, w2Dist (particleEmpiricalMeasure (X N ω)) μ ^ 2 ∂(P N) := by
          rw [integral_add (integrable_const _) ((hX_int N).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
    _ < ε := by linarith

/-- **Weak convergence `μ_t^N ⇒ μ_t` for the interacting particle trajectory:**
under Assumption `\ref{ass:poc_checklist}` (`δ > 0`) and initial `W₂²` convergence, for every
`t ≤ T` and every bounded continuous functional `F : ProbabilityMeasure ℝ² →ᵇ ℝ`,
`𝔼[F(μ_t^{N+1})] → F(μ_t)`. -/
theorem tendsto_empiricalMeasure_law_particleTraj.{u, v} (T : ℕ) {C_Φ δ : ℝ} (hC_Φ : 0 ≤ C_Φ)
    (hδ : 0 < δ) {Ξ : Type v} [MeasurableSpace Ξ]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Z₀ : ∀ N, Ω N → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (ε : ∀ N, Ω N → Fin T → Fin (N + 1) → Ξ)
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t))
    (hΦ_emp : ∀ N, ∀ t < T, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin (N + 1) → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2)
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    (hLaw : ∀ N, HasLaw (fun ω ↦ (Z₀ N ω, ε N ω))
      (((P N).map (Z₀ N)).prod
        (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν_ε t.1)) (P N))
    (hZ0_int : ∀ N, Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2) (P N))
    (hZ0_lim : Tendsto (fun N ↦ ∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2 ∂(P N))
      atTop (𝓝 0))
    (hlip : ∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
          ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)))
    {t : ℕ} (ht : t ≤ T)
    (F : BoundedContinuousFunction (ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) ℝ) :
    Tendsto
      (fun N ↦ ∫ ω,
        F (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω)) ∂(P N))
      atTop (𝓝 (F (μ t).toProbabilityMeasure)) := by
  obtain ⟨_, _, hbound⟩ := quant_propagation_of_chaos.{u, v} T hC_Φ
  have hμ2 : ∀ s ≤ T, TauCeti.HasFiniteMoment 2 (μ s) := fun s hs ↦
    hasFiniteMoment_two_of_two_add hδ (hμ_mom s hs)
  have hX_meas : ∀ N, AEMeasurable (fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) (P N) :=
    fun N ↦ aemeasurable_particleTraj (hΦ_emp N) (hLaw N).aemeasurable.fst
      (hLaw N).aemeasurable.snd t
  have hX_int : ∀ N, Integrable (fun ω ↦
      w2Dist (particleEmpiricalMeasure (fun i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω)) (μ t) ^ 2)
      (P N) := fun N ↦
    (hbound (N + 1) (Nat.succ_pos N) ν_ε Φ μ (Z₀ N) (ε N) hμ2 (hΦ_emp N) hΦ_nl hμ_rec
      (hLaw N) (hZ0_int N) hlip t ht).1
  have hW2 := tendsto_quant_propagation_of_chaos T hC_Φ hδ ν_ε Φ μ P Z₀ ε hμ_mom hΦ_emp hΦ_nl
    hμ_rec hLaw hZ0_int hZ0_lim hlip ht
  exact tendsto_empiricalMeasure_law_of_tendsto_w2Dist_sq P
    (fun N ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) (μ t) (hμ2 t ht) hX_meas hX_int hW2 F

/-! ### 4. Sznitman `μ_t`-Chaoticity -/

/-- The `l`-particle prefix marginal of an `N`-particle law `ρ` on `Fin N → X`, taking coordinates
`j ↦ j % N` (which equals the first `l` coordinates whenever `l ≤ N`). -/
noncomputable def kParticleMarginal {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    (l : ℕ) (ρ : Measure (Fin N → X)) : Measure (Fin l → X) :=
  ρ.map fun x (j : Fin l) ↦ x ⟨j.1 % N, Nat.mod_lt j.1 (Nat.pos_of_ne_zero (NeZero.ne N))⟩

/-- Definitional unfolding of `kParticleMarginal`. -/
theorem kParticleMarginal_def {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    (l : ℕ) (ρ : Measure (Fin N → X)) :
    kParticleMarginal l ρ =
      ρ.map fun x (j : Fin l) ↦ x ⟨j.1 % N, Nat.mod_lt j.1 (Nat.pos_of_ne_zero (NeZero.ne N))⟩ := by
  rfl

/-- The `l`-particle prefix marginal of a probability measure is a probability measure. -/
instance isProbabilityMeasure_kParticleMarginal {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    (l : ℕ) (ρ : Measure (Fin N → X)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (kParticleMarginal l ρ) := by
  rw [kParticleMarginal_def]
  have hm : Measurable (fun (x : Fin N → X) (j : Fin l) ↦
      x ⟨j.1 % N, Nat.mod_lt j.1 (Nat.pos_of_ne_zero (NeZero.ne N))⟩) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- **Sznitman `μ`-chaoticity** (`\cite{Sznitman1991}`, Definition 2.1): a sequence of
`(N + 1)`-particle probability laws `ρ N` is `μ`-chaotic if each `ρ N` is permutation-invariant
and for every fixed `l : ℕ`, the `l`-particle marginal converges weakly to the `l`-fold product
measure `μ^{⊗ l}`. -/
def IsSznitmanChaotic {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ρ : ∀ N : ℕ, Measure (Fin (N + 1) → X)) [∀ N, IsProbabilityMeasure (ρ N)]
    (μ : Measure X) [IsProbabilityMeasure μ] : Prop :=
  (∀ (N : ℕ) (σ : Equiv.Perm (Fin (N + 1))), (ρ N).map (fun x i ↦ x (σ i)) = ρ N) ∧
    ∀ l : ℕ,
      Tendsto (fun N : ℕ ↦ (kParticleMarginal l (ρ N)).toProbabilityMeasure) atTop
        (𝓝 (Measure.pi fun _ : Fin l ↦ μ).toProbabilityMeasure)

/-- Characterization of `IsSznitmanChaotic`. -/
@[simp]
theorem isSznitmanChaotic_iff {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ρ : ∀ N : ℕ, Measure (Fin (N + 1) → X)) [∀ N, IsProbabilityMeasure (ρ N)]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsSznitmanChaotic ρ μ ↔
      (∀ (N : ℕ) (σ : Equiv.Perm (Fin (N + 1))), (ρ N).map (fun x i ↦ x (σ i)) = ρ N) ∧
      ∀ l : ℕ,
        Tendsto (fun N : ℕ ↦ (kParticleMarginal l (ρ N)).toProbabilityMeasure) atTop
          (𝓝 (Measure.pi fun _ : Fin l ↦ μ).toProbabilityMeasure) :=
  Iff.rfl

private lemma abs_integral_sub_integral_le_of_measure_le_add
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hPQ : ∀ A : Set Y, MeasurableSet A → P A ≤ Q A + c)
    (hQP : ∀ A : Set Y, MeasurableSet A → Q A ≤ P A + c)
    (φ : Y →ᵇ ℝ) :
    |(∫ y, φ y ∂P) - (∫ y, φ y ∂Q)| ≤ 2 * ‖φ‖ * c.toReal := by
  let M : ℝ := ‖φ‖
  have hM : 0 ≤ M := norm_nonneg φ
  let g : Y → ℝ := fun y ↦ φ y + M
  have hg_meas : Measurable g := φ.continuous.measurable.add measurable_const
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    have h1 : |φ y| ≤ M := by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm y
    linarith [neg_abs_le (φ y)]
  have hg_le : ∀ y, g y ≤ 2 * M := fun y ↦ by
    have h1 : |φ y| ≤ M := by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm y
    linarith [le_abs_self (φ y)]
  have hlint_le : ∀ (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      (∀ A : Set Y, MeasurableSet A → μ₁ A ≤ μ₂ A + c) →
      ∫⁻ y, ENNReal.ofReal (g y) ∂μ₁ ≤
        ∫⁻ y, ENNReal.ofReal (g y) ∂μ₂ + ENNReal.ofReal (2 * M) * c := by
    intro μ₁ μ₂ _ _ h12
    rw [lintegral_eq_lintegral_meas_lt μ₁ (Eventually.of_forall hg_nn) hg_meas.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ₂ (Eventually.of_forall hg_nn) hg_meas.aemeasurable]
    have hzero : ∀ (ν : Measure Y) (t : ℝ), 2 * M < t → ν {y | t < g y} = 0 := fun ν t ht ↦ by
      have hempty : {y | t < g y} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hg_le y).trans ht.le
      rw [hempty, measure_empty]
    have hrestrict : ∀ (ν : Measure Y),
        ∫⁻ t in Ioi (0 : ℝ), ν {y | t < g y} = ∫⁻ t in Ioc (0 : ℝ) (2 * M), ν {y | t < g y} :=
      fun ν ↦ by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht1 : 0 < t
        · by_cases ht2 : t ≤ 2 * M
          · simp [ht1, ht2]
          · simp [ht1, ht2, hzero ν t (lt_of_not_ge ht2)]
        · simp [ht1]
    rw [hrestrict μ₁, hrestrict μ₂]
    calc ∫⁻ t in Ioc (0 : ℝ) (2 * M), μ₁ {y | t < g y}
        ≤ ∫⁻ t in Ioc (0 : ℝ) (2 * M), (μ₂ {y | t < g y} + c) :=
          lintegral_mono fun t ↦ h12 _ (measurableSet_lt measurable_const hg_meas)
      _ = (∫⁻ t in Ioc (0 : ℝ) (2 * M), μ₂ {y | t < g y}) +
            ∫⁻ _t in Ioc (0 : ℝ) (2 * M), c :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ t in Ioc (0 : ℝ) (2 * M), μ₂ {y | t < g y}) + ENNReal.ofReal (2 * M) * c := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm c]
  have hg_int : ∀ (ν : Measure Y) [IsProbabilityMeasure ν], Integrable g ν := fun ν _ ↦
    Integrable.of_bound hg_meas.aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]
        exact hg_le y)
  have hreal_le : ∀ (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      (∀ A : Set Y, MeasurableSet A → μ₁ A ≤ μ₂ A + c) →
      (∫ y, g y ∂μ₁) ≤ (∫ y, g y ∂μ₂) + 2 * M * c.toReal := by
    intro μ₁ μ₂ _ _ h12
    have h1 := hlint_le μ₁ μ₂ h12
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int μ₁) (Eventually.of_forall hg_nn),
      ← ofReal_integral_eq_lintegral_ofReal (hg_int μ₂) (Eventually.of_forall hg_nn)] at h1
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc⟩)
      h1
    rw [ENNReal.toReal_ofReal (integral_nonneg hg_nn),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc),
      ENNReal.toReal_ofReal (integral_nonneg hg_nn), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2
  have hshift : ∀ (ν : Measure Y) [IsProbabilityMeasure ν],
      ∫ y, g y ∂ν = (∫ y, φ y ∂ν) + M := fun ν _ ↦ by
    have hφ_int : Integrable φ ν :=
      Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable M
        (Eventually.of_forall fun y ↦ φ.norm_coe_le_norm y)
    rw [show g = fun y ↦ φ y + M from rfl, integral_add hφ_int (integrable_const M),
      integral_const, probReal_univ, one_smul]
  have h1 := hreal_le P Q hPQ
  have h2 := hreal_le Q P hQP
  rw [hshift P, hshift Q] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integral_sampleWithReplacement_eq {N l : ℕ}
    (ρ : Measure (Fin (N + 1) → EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ]
    (φ : (Fin l → EuclideanSpace ℝ (Fin 2)) →ᵇ ℝ) :
    ∫ y, φ y ∂(TauCeti.Probability.sampleWithReplacement (ι := Fin l) ρ) =
      ∫ x, (∫ y, φ y ∂((ProbabilityMeasure.pi fun _ : Fin l ↦
        TauCeti.Probability.empiricalMeasureOfFintype x :
          ProbabilityMeasure (Fin l → EuclideanSpace ℝ (Fin 2))) :
            Measure (Fin l → EuclideanSpace ℝ (Fin 2)))) ∂ρ := by
  let u : Measure (Fin l → Fin (N + 1)) := ProbabilityTheory.uniformOn Set.univ
  have hu_prob : IsProbabilityMeasure u :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [TauCeti.Probability.sampleWithReplacement_eq_samplePopulation_uniformOn,
    TauCeti.Probability.samplePopulation_def]
  have hreidx : Measurable
      (fun p : (Fin l → Fin (N + 1)) × (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) ↦
        fun j : Fin l ↦ p.2 (p.1 j)) :=
    TauCeti.Probability.measurable_reindexPopulation
  rw [integral_map hreidx.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have hint_prod : Integrable
      (fun p : (Fin l → Fin (N + 1)) × (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) ↦
        φ (fun j ↦ p.2 (p.1 j))) (u.prod ρ) :=
    Integrable.of_bound (φ.continuous.measurable.comp hreidx).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun p ↦ φ.norm_coe_le_norm _)
  rw [integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn x,
    integral_map (measurable_of_countable _).aemeasurable
      φ.continuous.measurable.aestronglyMeasurable]

/-- **Sznitman `μ`-chaoticity from vanishing expected `W₂²` empirical error:**
if `ρ N` is a sequence of symmetric `(N + 1)`-particle probability laws on `ℝ²` such that
`𝔼_{ρ N}[W₂²(μ_{N+1}, μ)] → 0` for a finite-second-moment law `μ`, then `ρ` is Sznitman
`μ`-chaotic. -/
theorem isSznitmanChaotic_of_tendsto_w2Dist_sq
    (ρ : ∀ N : ℕ, Measure (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)))
    [∀ N, IsProbabilityMeasure (ρ N)]
    (hSym : ∀ (N : ℕ) (σ : Equiv.Perm (Fin (N + 1))), (ρ N).map (fun x i ↦ x (σ i)) = ρ N)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hInt : ∀ N, Integrable (fun x ↦ w2Dist (particleEmpiricalMeasure x) μ ^ 2) (ρ N))
    (hW2 : Tendsto (fun N ↦ ∫ x, w2Dist (particleEmpiricalMeasure x) μ ^ 2 ∂(ρ N))
      atTop (𝓝 0)) :
    IsSznitmanChaotic ρ μ := by
  refine ⟨hSym, fun l ↦ ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  simp only [Measure.coe_toProbabilityMeasure]
  let G : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ν ↦
    ∫ y, φ y ∂((ProbabilityMeasure.pi fun _ : Fin l ↦ ν :
      ProbabilityMeasure (Fin l → EuclideanSpace ℝ (Fin 2))) :
        Measure (Fin l → EuclideanSpace ℝ (Fin 2)))
  have hG_cont : Continuous G :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp
      (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id))
  have hG_bd : ∀ ν, ‖G ν‖ ≤ ‖φ‖ := fun ν ↦ by
    calc ‖G ν‖
        ≤ ∫ y, ‖φ y‖ ∂((ProbabilityMeasure.pi fun _ : Fin l ↦ ν :
            ProbabilityMeasure (Fin l → EuclideanSpace ℝ (Fin 2))) :
              Measure (Fin l → EuclideanSpace ℝ (Fin 2))) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, ‖φ‖ ∂((ProbabilityMeasure.pi fun _ : Fin l ↦ ν :
            ProbabilityMeasure (Fin l → EuclideanSpace ℝ (Fin 2))) :
              Measure (Fin l → EuclideanSpace ℝ (Fin 2))) :=
          integral_mono (Integrable.of_bound φ.continuous.measurable.norm.aestronglyMeasurable ‖φ‖
            (Eventually.of_forall fun y ↦ by rw [norm_norm]; exact φ.norm_coe_le_norm y))
            (integrable_const _) (fun y ↦ φ.norm_coe_le_norm y)
      _ = ‖φ‖ := by rw [integral_const, probReal_univ, one_smul]
  let F : BoundedContinuousFunction (ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨G, hG_cont⟩ (2 * ‖φ‖) fun ν₁ ν₂ ↦ by
      rw [Real.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      have h1 : |G ν₁| ≤ ‖φ‖ := by simpa only [Real.norm_eq_abs] using hG_bd ν₁
      have h2 : |G ν₂| ≤ ‖φ‖ := by simpa only [Real.norm_eq_abs] using hG_bd ν₂
      linarith [abs_sub (G ν₁) (G ν₂)]
  have hF_lim : Tendsto
      (fun N ↦ ∫ x, F (TauCeti.Probability.empiricalMeasureOfFintype x) ∂(ρ N))
      atTop (𝓝 (F μ.toProbabilityMeasure)) :=
    tendsto_empiricalMeasure_law_of_tendsto_w2Dist_sq ρ (fun _ ↦ id) μ hμ
      (fun _ ↦ aemeasurable_id) hInt hW2 F
  have hF_target : F μ.toProbabilityMeasure = ∫ y, φ y ∂(Measure.pi fun _ : Fin l ↦ μ) := by
    change G μ.toProbabilityMeasure = _
    dsimp only [G]
    rw [ProbabilityMeasure.toMeasure_pi]
    simp only [Measure.coe_toProbabilityMeasure]
  rw [hF_target] at hF_lim
  have hdiff_lim : Tendsto
      (fun N ↦ (∫ y, φ y ∂(kParticleMarginal l (ρ N))) -
        ∫ x, F (TauCeti.Probability.empiricalMeasureOfFintype x) ∂(ρ N))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun N : ℕ ↦ 2 * ‖φ‖ * ((l.choose 2 : ℝ) / ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) by
        have hinv : Tendsto (fun N : ℕ ↦ (l.choose 2 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa only [mul_zero] using hinv.const_mul (2 * ‖φ‖))
    filter_upwards [Filter.eventually_ge_atTop l] with N hNl
    have hlN : l ≤ N + 1 := Nat.le_succ_of_le hNl
    let Y : ℕ → (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun k x ↦ x ⟨k % (N + 1), Nat.mod_lt k (Nat.succ_pos N)⟩
    have hY_meas : ∀ i : Fin (N + 1), AEMeasurable (Y i.val) (ρ N) := fun i ↦ by
      have heq : Y i.val = fun x ↦ x i := by
        funext x; simp [Y, Nat.mod_eq_of_lt i.2]
      rw [heq]
      exact (measurable_pi_apply i).aemeasurable
    have hprefN : TauCeti.Probability.prefixLaw (ρ N) Y (N + 1) = ρ N := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
      have heq : (fun x (i : Fin (N + 1)) ↦ Y i.val x) = id := by
        funext x i; simp [Y, Nat.mod_eq_of_lt i.2]
      rw [heq, Measure.map_id]
    have hprefl : TauCeti.Probability.prefixLaw (ρ N) Y l = kParticleMarginal l (ρ N) := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        kParticleMarginal_def]
    have hexch : TauCeti.Probability.ExchangeableAt (ρ N) Y (N + 1) := by
      intro σ
      rw [hprefN, TauCeti.Probability.blockLaw_def]
      have heq : (fun x (i : Fin (N + 1)) ↦ Y (σ i).val x) = fun x i ↦ x (σ i) := by
        funext x i; simp [Y, Nat.mod_eq_of_lt (σ i).2]
      rw [heq]
      exact hSym N σ
    have hswr_prob : IsProbabilityMeasure
        (TauCeti.Probability.sampleWithReplacement (ι := Fin l) (ρ N)) :=
      TauCeti.Probability.isProbabilityMeasure_sampleWithReplacement (ρ N)
    have h1 : ∀ A : Set (Fin l → EuclideanSpace ℝ (Fin 2)), MeasurableSet A →
        kParticleMarginal l (ρ N) A ≤
          TauCeti.Probability.sampleWithReplacement (ι := Fin l) (ρ N) A +
            (l.choose 2 : ℝ≥0∞) / (N + 1 : ℕ) := fun A _ ↦ by
      have h := hexch.prefixLaw_le_sampleWithReplacement_add hlN hY_meas A
      rwa [hprefl, hprefN] at h
    have h2 : ∀ A : Set (Fin l → EuclideanSpace ℝ (Fin 2)), MeasurableSet A →
        TauCeti.Probability.sampleWithReplacement (ι := Fin l) (ρ N) A ≤
          kParticleMarginal l (ρ N) A + (l.choose 2 : ℝ≥0∞) / (N + 1 : ℕ) := fun A _ ↦ by
      have h := hexch.sampleWithReplacement_le_prefixLaw_add hlN hY_meas A
      rwa [hprefl, hprefN] at h
    have hc_ne : ((l.choose 2 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞)) ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
    have hbd := abs_integral_sub_integral_le_of_measure_le_add hc_ne h1 h2 φ
    rw [integral_sampleWithReplacement_eq (ρ N) φ] at hbd
    have hc_toReal : (((l.choose 2 : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞))).toReal =
        (l.choose 2 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [hc_toReal] at hbd
    have hF_eval : ∀ x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2),
        F (TauCeti.Probability.empiricalMeasureOfFintype x) =
          G (TauCeti.Probability.empiricalMeasureOfFintype x) := fun _ ↦ rfl
    simp_rw [hF_eval]
    simpa only [Real.norm_eq_abs, G] using hbd
  have hsum := hdiff_lim.add hF_lim
  simpa only [zero_add, sub_add_cancel] using hsum

/-- **Sznitman `μ_t`-chaoticity for the interacting particle trajectory (Proposition
`\ref{prop:quant_poc}`):**
under Assumption `\ref{ass:poc_checklist}` (`δ > 0`), permutation-invariant initial laws, and
vanishing initial `W₂²` discrepancy, the `(N + 1)`-particle law at every time step `t ≤ T` is
Sznitman `μ_t`-chaotic. -/
theorem isSznitmanChaotic_particleTraj.{u, v} (T : ℕ) {C_Φ δ : ℝ} (hC_Φ : 0 ≤ C_Φ) (hδ : 0 < δ)
    {Ξ : Type v} [MeasurableSpace Ξ]
    (ν_ε : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν_ε t)]
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) [∀ t, IsProbabilityMeasure (μ t)]
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Z₀ : ∀ N, Ω N → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (ε : ∀ N, Ω N → Fin T → Fin (N + 1) → Ξ)
    (hμ_mom : ∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + δ)) (μ t))
    (hΦ_emp : ∀ N, ∀ t < T, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin (N + 1) → EuclideanSpace ℝ (Fin 2))) × Ξ ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2)
    (hΦ_nl : ∀ t < T, Measurable fun p : EuclideanSpace ℝ (Fin 2) × Ξ ↦ Φ t p.1 (μ t) p.2)
    (hμ_rec : ∀ t < T, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2)
    (hLaw : ∀ N, HasLaw (fun ω ↦ (Z₀ N ω, ε N ω))
      (((P N).map (Z₀ N)).prod
        (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν_ε t.1)) (P N))
    (hSym : ∀ N (σ : Equiv.Perm (Fin (N + 1))),
      ((P N).map (Z₀ N)).map (fun x i ↦ x (σ i)) = (P N).map (Z₀ N))
    (hZ0_int : ∀ N, Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2) (P N))
    (hZ0_lim : Tendsto (fun N ↦ ∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2 ∂(P N))
      atTop (𝓝 0))
    (hlip : ∀ t < T, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
          ENNReal.ofReal (C_Φ * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)))
    {t : ℕ} (ht : t ≤ T) :
    let : ∀ N, IsProbabilityMeasure
        ((P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) := fun N ↦
      (Measure.isProbabilityMeasure_map_iff
        (aemeasurable_particleTraj (hΦ_emp N) (hLaw N).aemeasurable.fst
          (hLaw N).aemeasurable.snd t)).mpr inferInstance
    IsSznitmanChaotic (fun N ↦ (P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) (μ t) := by
  have hX_meas : ∀ N, AEMeasurable (fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) (P N) :=
    fun N ↦ aemeasurable_particleTraj (hΦ_emp N) (hLaw N).aemeasurable.fst
      (hLaw N).aemeasurable.snd t
  let : ∀ N, IsProbabilityMeasure
      ((P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) := fun N ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas N)).mpr inferInstance
  obtain ⟨_, _, hbound⟩ := quant_propagation_of_chaos.{u, v} T hC_Φ
  have hμ2 : ∀ s ≤ T, TauCeti.HasFiniteMoment 2 (μ s) := fun s hs ↦
    hasFiniteMoment_two_of_two_add hδ (hμ_mom s hs)
  have hSym_t : ∀ N (σ : Equiv.Perm (Fin (N + 1))),
      ((P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω).map (fun x i ↦ x (σ i)) =
        (P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω := fun N ↦
    isSymmetricMeasure_map_particleTraj ν_ε Φ (Z₀ N) (ε N) (hΦ_emp N) (hLaw N) (hSym N) t
  have hInt_t : ∀ N, Integrable (fun x ↦ w2Dist (particleEmpiricalMeasure x) (μ t) ^ 2)
      ((P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) := fun N ↦ by
    have hcont : Continuous fun x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) ↦
        w2Dist (particleEmpiricalMeasure x) (μ t) ^ 2 :=
      (continuous_w2Dist_particleEmpiricalMeasure (μ t)).pow 2
    rw [integrable_map_measure hcont.aestronglyMeasurable (hX_meas N)]
    exact (hbound (N + 1) (Nat.succ_pos N) ν_ε Φ μ (Z₀ N) (ε N) hμ2 (hΦ_emp N) hΦ_nl hμ_rec
      (hLaw N) (hZ0_int N) hlip t ht).1
  have hW2_t : Tendsto
      (fun N ↦ ∫ x, w2Dist (particleEmpiricalMeasure x) (μ t) ^ 2
        ∂((P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω))
      atTop (𝓝 0) := by
    have hlim := tendsto_quant_propagation_of_chaos T hC_Φ hδ ν_ε Φ μ P Z₀ ε hμ_mom hΦ_emp hΦ_nl
      hμ_rec hLaw hZ0_int hZ0_lim hlip ht
    refine hlim.congr fun N ↦ ?_
    have hcont : Continuous fun x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) ↦
        w2Dist (particleEmpiricalMeasure x) (μ t) ^ 2 :=
      (continuous_w2Dist_particleEmpiricalMeasure (μ t)).pow 2
    exact (integral_map (hX_meas N) hcont.aestronglyMeasurable).symm
  exact isSznitmanChaotic_of_tendsto_w2Dist_sq
    (fun N ↦ (P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) hSym_t (μ t) (hμ2 t ht)
    hInt_t hW2_t

/-! ### 5. Case-1 Source Counterexample for `\eqref{eq:fg_rate}` When `0 < δ < 2` -/

/-- **Counterexample to `\eqref{eq:fg_rate}` under `0 < δ < 2`:**
for every horizon `T`, there exists a sequence of probability laws `μ t` on `ℝ²` with finite
`(2 + 1 / 2)`-th moment for all `t ≤ T` such that `α_N(T) ≥ (1 / 24) * N ^ (-(1 / 3))` for every
`N ≥ 1`, refuting any `C * (log(2 + N))^γ / √N` rate bound in the subcritical regime `0 < δ < 2`. -/
theorem not_fournierGuillin_sqrtN_log_of_moment_five_halves (T : ℕ) :
    ∃ (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (_ : ∀ t, IsProbabilityMeasure (μ t)),
      (∀ t ≤ T, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + 1 / 2)) (μ t)) ∧
      (∀ N : ℕ, 1 ≤ N → (1 / 24 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ alphaN μ T N) ∧
      ¬ ∃ C γ : ℝ, ∀ N : ℕ, 1 ≤ N →
        alphaN μ T N ≤ C * (Real.log (2 + N)) ^ γ / Real.sqrt N := by
  obtain ⟨μ₀, hprob, hmom, hlow, hnot⟩ :=
    MeasureTheory.exists_not_fournierGuillin_twoDim_sqrtN_log_of_moment_five_halves
  refine ⟨fun _ ↦ μ₀, fun _ ↦ hprob, fun _ _ ↦ by norm_num; exact hmom, ?_, ?_⟩
  · intro N hN
    have : NeZero N := ⟨by omega⟩
    have hle := hlow N
    rw [← empW2SqError_eq_integral_empiricalMeasureOfFintype μ₀ N] at hle
    exact hle.trans (empW2SqError_le_alphaN (fun _ ↦ μ₀) (Nat.zero_le T))
  · rintro ⟨C, γ, hCγ⟩
    apply hnot
    refine ⟨C, γ, fun N hNe ↦ ?_⟩
    have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← empW2SqError_eq_integral_empiricalMeasureOfFintype μ₀ N]
    exact (empW2SqError_le_alphaN (fun _ ↦ μ₀) (Nat.zero_le T)).trans (hCγ N hN)

/-! ### 6. Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate joint-hypothesis witness for `isSznitmanChaotic_particleTraj` and
`quant_propagation_of_chaos_fournier_guillin_rate`: using i.i.d. initial particles from the
symmetric two-point non-Dirac law `ν₀ = (1 / 2) δ_{e₀} + (1 / 2) δ_{-e₀}` and the affine
contraction `Φ t z ν e = (1 / 2) • z + e`, all hypotheses of both theorems hold jointly for `T = 1`
and `C_Φ = 2`, and the interacting `(N + 1)`-particle laws are Sznitman `μ_t`-chaotic at `t = 0`
and `t = 1`. -/
theorem exists_sznitmanChaotic_particleTraj_witness :
    ∃ (ν_ε : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (_ : ∀ t, IsProbabilityMeasure (ν_ε t))
      (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (_ : ∀ t, IsProbabilityMeasure (μ t))
      (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N))
      (P : ∀ N, Measure (Ω N)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (Z₀ : ∀ N, Ω N → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
      (ε : ∀ N, Ω N → Fin 1 → Fin (N + 1) → EuclideanSpace ℝ (Fin 2)),
      (∀ x : EuclideanSpace ℝ (Fin 2), μ 0 ≠ Measure.dirac x) ∧
      (∀ t ≤ 1, TauCeti.HasFiniteMoment 4 (μ t)) ∧
      (∀ N, ∀ t < 1, Measurable fun
        p : (EuclideanSpace ℝ (Fin 2) × (Fin (N + 1) → EuclideanSpace ℝ (Fin 2))) ×
            EuclideanSpace ℝ (Fin 2) ↦
          Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2) ∧
      (∀ t < 1, Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Φ t p.1 (μ t) p.2) ∧
      (∀ t < 1, μ (t + 1) = ((μ t).prod (ν_ε t)).map fun p ↦ Φ t p.1 (μ t) p.2) ∧
      (∀ N, HasLaw (fun ω ↦ (Z₀ N ω, ε N ω))
        (((P N).map (Z₀ N)).prod
          (Measure.pi fun t : Fin 1 ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν_ε t.1)) (P N)) ∧
      (∀ N (σ : Equiv.Perm (Fin (N + 1))),
        ((P N).map (Z₀ N)).map (fun x i ↦ x (σ i)) = (P N).map (Z₀ N)) ∧
      (∀ N, Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2) (P N)) ∧
      Tendsto (fun N ↦ ∫ ω, w2Dist (particleEmpiricalMeasure (Z₀ N ω)) (μ 0) ^ 2 ∂(P N))
        atTop (𝓝 0) ∧
      (∀ t < 1, ∀ z z' : EuclideanSpace ℝ (Fin 2),
        ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
          IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
          TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
          ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂(ν_ε t) ≤
            ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2))) ∧
      ∀ t ≤ 1,
        ∀ (_ : ∀ N, IsProbabilityMeasure
          ((P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω)),
        IsSznitmanChaotic (fun N ↦ (P N).map fun ω i ↦ particleTraj Φ (Z₀ N) (ε N) t i ω) (μ t) :=
  by
  let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv₁_ne : v₁ ≠ -v₁ := fun h ↦ by
    have h0 : v₁ 0 = (-v₁) 0 := congrArg (fun x ↦ x 0) h
    simp [v₁] at h0
    linarith
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v₁)
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, ENNReal.inv_two_add_inv_two]⟩
  have hν₀_ae : ∀ᵐ x ∂ν₀, x ∈ ({v₁, -v₁} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [ae_iff]; simp [ν₀]
  have hν₀_mom4 : TauCeti.HasFiniteMoment 4 ν₀ :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin 2)) hν₀_ae
  have hν₀_mom2 : TauCeti.HasFiniteMoment 2 ν₀ :=
    hasFiniteMoment_mono_prob (by norm_num : (2 : ℝ≥0∞) ≤ 4) hν₀_mom4
  let step : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (1 / 2 : ℝ) • p.1 + p.2
  have hstep_meas : Measurable step := by fun_prop
  let Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ z _ e ↦ (1 / 2 : ℝ) • z + e
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := Nat.rec ν₀ fun _ m ↦ (m.prod ν₀).map step
  have hμ_prob : ∀ t, IsProbabilityMeasure (μ t) := fun t ↦ by
    induction t with
    | zero => exact hν₀_prob
    | succ _ _ =>
      exact (Measure.isProbabilityMeasure_map_iff hstep_meas.aemeasurable).mpr inferInstance
  let Ω : ℕ → Type := fun N ↦
    (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
  let P₀ : ∀ N, Measure (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) :=
    fun N ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν₀
  let P_noise : ∀ N, Measure (Fin 1 → Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) :=
    fun N ↦ Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν₀
  let P : ∀ N, Measure (Ω N) := fun N ↦ (P₀ N).prod (P_noise N)
  have hμ_mom4 : ∀ t ≤ 1, TauCeti.HasFiniteMoment 4 (μ t) := by
    intro t ht
    interval_cases t
    · exact hν₀_mom4
    · have hfst := (measurePreserving_fst (μ := ν₀) (ν := ν₀)).quasiMeasurePreserving.ae hν₀_ae
      have hsnd := (measurePreserving_snd (μ := ν₀) (ν := ν₀)).quasiMeasurePreserving.ae hν₀_ae
      let s₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
        (({v₁, -v₁} ×ˢ {v₁, -v₁} :
          Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).image step)
      have hμ1_ae : ∀ᵐ z ∂((ν₀.prod ν₀).map step), z ∈ s₁ := by
        rw [ae_map_iff hstep_meas.aemeasurable
          (show MeasurableSet {z | z ∈ s₁} from s₁.finite_toSet.measurableSet)]
        filter_upwards [hfst, hsnd] with p hp1 hp2
        exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hp1, hp2⟩, rfl⟩
      have : IsProbabilityMeasure ((ν₀.prod ν₀).map step) := hμ_prob 1
      change TauCeti.HasFiniteMoment 4 ((ν₀.prod ν₀).map step)
      exact TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin 2)) hμ1_ae
  have hΦ_emp : ∀ N, ∀ t < 1, Measurable fun
      p : (EuclideanSpace ℝ (Fin 2) × (Fin (N + 1) → EuclideanSpace ℝ (Fin 2))) ×
          EuclideanSpace ℝ (Fin 2) ↦
        Φ t p.1.1 (particleEmpiricalMeasure p.1.2) p.2 :=
    fun _ _ _ ↦ by dsimp only [Φ]; fun_prop
  have hLaw : ∀ N, HasLaw (fun ω : Ω N ↦ (ω.1, ω.2))
      (((P N).map Prod.fst).prod
        (Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν₀)) (P N) := fun N ↦
    ⟨aemeasurable_id, by
      rw [Measure.map_id', (measurePreserving_fst (μ := P₀ N) (ν := P_noise N)).map_eq]⟩
  have hSym : ∀ N (σ : Equiv.Perm (Fin (N + 1))),
      ((P N).map Prod.fst).map (fun x i ↦ x (σ i)) = (P N).map Prod.fst := fun N σ ↦ by
    rw [(measurePreserving_fst (μ := P₀ N) (ν := P_noise N)).map_eq]
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (N + 1) ↦ ν₀) σ.symm
    convert hmp.map_eq using 2
    funext x i
    simpa [MeasurableEquiv.piCongrLeft] using
      (Equiv.piCongrLeft_apply_apply (fun _ : Fin (N + 1) ↦ EuclideanSpace ℝ (Fin 2))
        σ.symm x (σ i)).symm
  have hZ0_int : ∀ N, Integrable
      (fun ω : Ω N ↦ w2Dist (particleEmpiricalMeasure ω.1) (μ 0) ^ 2) (P N) := fun N ↦ by
    have hint0 := MeasureTheory.integrable_wassersteinEDist_two_sq_empirical
      (ι := Fin (N + 1)) ν₀ hν₀_mom2
    have hcomp := (measurePreserving_fst (μ := P₀ N) (ν := P_noise N)).integrable_comp_of_integrable
      hint0
    refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Function.comp_apply, w2Dist_def,
      particleEmpiricalMeasure_eq_empiricalMeasureOfFintype]
    rfl
  have hZ0_lim : Tendsto
      (fun N ↦ ∫ ω : Ω N, w2Dist (particleEmpiricalMeasure ω.1) (μ 0) ^ 2 ∂(P N))
      atTop (𝓝 0) := by
    have hlim := MeasureTheory.tendsto_integral_wassersteinEDist_two_sq_empirical_zero
      (q := 4) (by norm_num) ν₀ (by simpa using hν₀_mom4)
    refine hlim.congr fun N ↦ ?_
    have hcont : Continuous fun x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) ↦
        w2Dist (particleEmpiricalMeasure x) ν₀ ^ 2 :=
      (continuous_w2Dist_particleEmpiricalMeasure ν₀).pow 2
    change ∫ x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2),
        (TauCeti.wassersteinEDist 2
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) ν₀).toReal ^ 2 ∂(P₀ N) = _
    have hfst_int : ∫ ω : Ω N, w2Dist (particleEmpiricalMeasure ω.1) (μ 0) ^ 2 ∂(P N) =
        ∫ x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2),
          w2Dist (particleEmpiricalMeasure x) ν₀ ^ 2 ∂(P₀ N) := by
      rw [← (measurePreserving_fst (μ := P₀ N) (ν := P_noise N)).map_eq,
        integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable]
      rfl
    rw [hfst_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [w2Dist_def, particleEmpiricalMeasure_eq_empiricalMeasureOfFintype]
  have hlip : ∀ t < 1, ∀ z z' : EuclideanSpace ℝ (Fin 2),
      ∀ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        TauCeti.HasFiniteMoment 2 ν₁ → TauCeti.HasFiniteMoment 2 ν₂ →
        ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂ν₀ ≤
          ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)) := by
    intro t _ z z' ν₁ ν₂ _ _ _ _
    have hpt : ∀ e : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ≤
          ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)) := fun e ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : Φ t z ν₁ e - Φ t z' ν₂ e = (1 / 2 : ℝ) • (z - z') := by
        simp only [Φ, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      nlinarith [sq_nonneg ‖z - z'‖, sq_nonneg (w2Dist ν₁ ν₂)]
    calc ∫⁻ e, ENNReal.ofReal (‖Φ t z ν₁ e - Φ t z' ν₂ e‖ ^ 2) ∂ν₀
        ≤ ∫⁻ _, ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)) ∂ν₀ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) * (‖z - z'‖ ^ 2 + w2Dist ν₁ ν₂ ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  refine ⟨fun _ ↦ ν₀, fun _ ↦ hν₀_prob, Φ, μ, hμ_prob, Ω, fun _ ↦ inferInstance, P,
    fun _ ↦ inferInstance, fun _ ↦ Prod.fst, fun _ ↦ Prod.snd,
    ?_, hμ_mom4, hΦ_emp, fun _ _ ↦ hstep_meas, fun _ _ ↦ rfl, hLaw, hSym, hZ0_int, hZ0_lim,
    hlip, ?_⟩
  · intro x h
    have h1 : ν₀ {v₁} = Measure.dirac x {v₁} := congrArg (fun m ↦ m {v₁}) h
    have h2 : ν₀ {-v₁} = Measure.dirac x {-v₁} := congrArg (fun m ↦ m {-v₁}) h
    simp only [ν₀, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
      mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one] at h1 h2
    by_cases hx : v₁ = x
    · subst hx
      have hne : -v₁ ≠ v₁ := hv₁_ne.symm
      simp [hne] at h1
    · simp [hx, hv₁_ne] at h1
  · intro t ht hprob_t
    have : ∀ s, IsProbabilityMeasure (μ s) := hμ_prob
    have h4 : ENNReal.ofReal (2 + 2) = 4 := by norm_num
    have hmom_d : ∀ s ≤ 1, TauCeti.HasFiniteMoment (ENNReal.ofReal (2 + 2)) (μ s) := fun s hs ↦ by
      rw [h4]; exact hμ_mom4 s hs
    have hch := @isSznitmanChaotic_particleTraj 1 2 2 (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 2) (EuclideanSpace ℝ (Fin 2)) inferInstance
      (fun _ ↦ ν₀) (fun _ ↦ hν₀_prob) Φ μ hμ_prob Ω (fun _ ↦ inferInstance)
      P (fun _ ↦ inferInstance) (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd)
      hmom_d hΦ_emp (fun _ _ ↦ hstep_meas) (fun _ _ ↦ rfl) hLaw hSym hZ0_int hZ0_lim hlip t ht
    simpa only [IsSznitmanChaotic] using hch

end Papers.arxiv_2512_22038.MeanFieldRating
