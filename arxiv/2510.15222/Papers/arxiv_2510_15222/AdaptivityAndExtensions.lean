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

public import Papers.arxiv_2510_15222.RegimeSwitchAndVariation

/-!
# Parameter-Free Adaptivity, Stationarity Trade-Off, Calibration, and Outliers

Formalizes parameter-free adaptivity, stationarity trade-offs, calibrated and plug-in stress,
outlier tolerance, and stress variation of `arXiv:2510.15222v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- Parameter-free Hedge meta-algorithm over candidate stress intensities `Λ`
  (`hedgeMasterWeights`, `hedgeMasterExpectedLoss`, `hedgeMasterPoint`,
  `hedge_over_stress_intensities`, `hedge_convex_master_regret`) and
  oracle-free geometric grid selection (`oracleFree_geometric_grid`).
- Linear `Ω(λ^2 T)` stationarity penalty under persistent over-tilting
  (`overTilting_stationarity_penalty`, `overTilting_stationarity_penalty_sqrtT`).
- Calibrated stress (`IsCalibratedStress`), counterexample to
  `\label{prop:calibrated}` (`calibrated_stress_regret_counterexample`), and repaired plug-in drift
  estimation (`plugin_drift_estimation_static_regret`,
  `plugin_drift_estimation_dynamic_regret_with_path_length`).
- Outlier-robust regret (`outlierRobustRegret`;
  `outlier_tolerance_regret`, `tdmd_static_outlier_regret_le`) and
  stress variation bound (`stressVariation`, `stress_variation_regret`,
  `tdmd_static_regret_with_stress_variation`).

## Source correspondence

- `\label{thm:hedge}`,
  `\label{app:stress-variation}`: parameter-free extensions, outliers, and stress variation.

## Formalization Notes

- **`\label{thm:stationarity}` (`main.tex:488-494`)**: On the probability simplex, multiplicative
  TD-MD updates are invariant under shifts `σ̄ ↦ σ̄ + c · 1`, so `σ̄ ≠ 0` must be strengthened to
  non-uniformity `σPerp ≠ 0` (`σPerp i = σBar i - (∑ j, σBar j) / d`). Moreover, deriving a
  positive `Ω(λ^2 T)` separation `Reg_T(λ) - Reg_T(0)` for actual `tdmdTrajectory` iterates
  uses an interior minimizer `xStar` (`δ ≤ xStar_i`) with `L`-smoothness upper bound at `xStar`,
  `0 < λ ≤ L δ / ‖σPerp‖_∞`, and a sufficiently large horizon `T` to overcome the `O(√(T log d))`
  burn-in (`overTilting_stationarity_penalty`, `overTilting_stationarity_penalty_sqrtT`).
- **`\label{prop:calibrated}` (`main.tex:510-522`, counterexample)**: `IsCalibratedStress`
  (`|f_t(x) - f_{t+1}(x)| ≤ a ⟨σ_{t+1}, x⟩ + b √(ε_t / 2)`) holds trivially with `σ ≡ 0`,
  `a ≥ 0`, `b > 0` on the two-expert single-switch instance of `tdmd_single_switch_loss_regret_lb`
  (since `|f_t(x) - f_{t+1}(x)| ≤ s √(ε_t / 2)` by Pinsker), yet TD-MD incurs `Ω(T)` dynamic
  regret while the claimed bound (with `∑_{1 ≤ t < T} ⟨σ_t, x⋆_t⟩`) is `O(√T)` (missing
  comparator drift `f_t(x⋆_0) - f_t(x⋆_t)`). Proved in `calibrated_stress_regret_counterexample`.
- **`\label{prop:plugin}` (`main.tex:524-536`)**: Bounding the plug-in quadratic term
  `η ∑ (κ √εHat_t)^2 B^2` without external assumptions uses `(√εHat_t)^2 ≤ 2 ε_t + 2 ξ_t^2`,
  yielding the explicit `2 c_η √(log d / T) κ^2 B^2 ∑_{t < T - 1} ε_t` quadratic drift term in
  `plugin_drift_estimation_static_regret` (for a fixed comparator `u`) and
  `plugin_drift_estimation_dynamic_regret_with_path_length` (with explicit comparator `ℓ₁` path
  length), matching `tdmd_static_regret_sqrtT`.
- **`\label{prop:outliers}` (`main.tex:566-570`) and `\label{prop:variation}`
  (`main.tex:572-582`)**: `tdmd_static_outlier_regret_le` combines
  `outlier_tolerance_regret` with `tdmd_static_regret_sqrtT`, and
  `tdmd_static_regret_with_stress_variation` connects `stressVariation σ T` directly to
  `tdmdTrajectory` regret via `discreteKLDiv_self_tdmdStep_le` with `M_t = ‖g_t + λ_t σ_t‖_2`.
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-! ### Parameter-free adaptivity via Hedge over stress intensities -/

/-- Meta-learner weights `w_t ∈ StdSimplex ℝ (Fin M)` produced by exponential weights (`λ_meta ≡ 0`)
over `M` base TD-MD learners `x_j` with per-round meta-losses `j ↦ f_t(x_j(t))`. -/
@[expose] noncomputable def hedgeMasterWeights {d M : ℕ} [NeZero M]
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (x : Fin M → ℕ → StdSimplex ℝ (Fin d))
    (η_meta : ℝ) : ℕ → StdSimplex ℝ (Fin M) :=
  tdmdTrajectory (uniformSimplex M) (fun t j ↦ f t (x j t)) (fun _ _ ↦ 0)
    (fun _ ↦ η_meta) (fun _ ↦ 0)

/-- Expected meta-prediction loss `∑_{j : Fin M} w_{t, j} f_t(x_j(t))` of the Hedge master over
candidate stress intensities. When `f_t` is convex, `f_t(∑_j w_{t, j} x_j(t))` is bounded above by
this quantity. -/
@[expose] noncomputable def hedgeMasterExpectedLoss {d M : ℕ} [NeZero M]
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (x : Fin M → ℕ → StdSimplex ℝ (Fin d))
    (η_meta : ℝ) (t : ℕ) : ℝ :=
  ∑ j : Fin M, (hedgeMasterWeights f x η_meta t).weights j * f t (x j t)

/-- Convex-combination Hedge master point `∑_{j : Fin M} w_{t, j} x_j(t) ∈ StdSimplex ℝ (Fin d)`
of the `M` base TD-MD learners under `hedgeMasterWeights f x η_meta t`. -/
@[expose] noncomputable def hedgeMasterPoint {d M : ℕ} [NeZero M]
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (x : Fin M → ℕ → StdSimplex ℝ (Fin d))
    (η_meta : ℝ) (t : ℕ) : StdSimplex ℝ (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun i ↦ ∑ j : Fin M, (hedgeMasterWeights f x η_meta t).weights j * (x j t).weights i)
  nonneg i := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg ((hedgeMasterWeights f x η_meta t).weights_nonneg j) ((x j t).weights_nonneg i)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun j ↦ (x j t).total_of_fintype, mul_one]
    exact (hedgeMasterWeights f x η_meta t).total_of_fintype

/-- Coordinate formula for `hedgeMasterPoint`. -/
@[simp]
theorem hedgeMasterPoint_weights_apply {d M : ℕ} [NeZero M]
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (x : Fin M → ℕ → StdSimplex ℝ (Fin d))
    (η_meta : ℝ) (t : ℕ) (i : Fin d) :
    (hedgeMasterPoint f x η_meta t).weights i =
      ∑ j : Fin M, (hedgeMasterWeights f x η_meta t).weights j * (x j t).weights i :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ i

private lemma discreteKLDiv_uniform_le_log {d : ℕ} [NeZero d] (u : StdSimplex ℝ (Fin d)) :
    discreteKLDiv u.weights (uniformSimplex d).weights ≤ Real.log d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [discreteKLDiv_eq_sum]
  refine (Finset.sum_le_sum fun i _ ↦ show u.weights i *
      Real.log (u.weights i / (uniformSimplex d).weights i) ≤ u.weights i * Real.log d from by
    rw [uniformSimplex_weights_apply]
    by_cases hi : u.weights i = 0
    · simp [hi]
    · have hip : 0 < u.weights i := lt_of_le_of_ne (u.weights_nonneg i) (Ne.symm hi)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hip (by positivity)) ?_) hip.le
      rw [div_div_eq_mul_div, div_one]
      exact mul_le_of_le_one_left (by positivity) (u.weights_apply_le_one i)).trans_eq
    (by rw [← Finset.sum_mul, u.total_of_fintype, one_mul])

private lemma eta_sqrtT_pos {d T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T) {c_η : ℝ} (hc_η : 0 < c_η) :
    0 < Real.log (d : ℝ) ∧ (0 : ℝ) < (T : ℝ) ∧ 0 < c_η * Real.sqrt (Real.log d / (T : ℝ)) :=
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  ⟨hlog, hTp, mul_pos hc_η (Real.sqrt_pos.mpr (div_pos hlog hTp))⟩

private lemma sqrt_log_balance {d T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    {c_η G : ℝ} (hc_η : 0 < c_η) :
    Real.log d / (c_η * Real.sqrt (Real.log d / (T : ℝ))) +
      (c_η * Real.sqrt (Real.log d / (T : ℝ))) * (∑ _t ∈ Finset.range T, G ^ 2) =
      (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) := by
  obtain ⟨hlog, hTp, _⟩ := eta_sqrtT_pos hd hT hc_η
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_div hlog.le (T : ℝ),
    Real.sqrt_mul hTp.le (Real.log d)]
  field_simp [hc_η.ne', (Real.sqrt_pos.mpr hTp).ne', (Real.sqrt_pos.mpr hlog).ne']
  rw [Real.sq_sqrt hTp.le, Real.sq_sqrt hlog.le]; ring

/-- Exponential-weights master regret over stress intensities: running
exponential weights with step size `η_meta = √(log M / (T L_max^2))` over `M ≥ 2` parallel TD-MD
instances `x_j` whose losses satisfy `|f_t(x_j(t))| ≤ L_max` (`L_max > 0`, `T ≥ 1`) incurs at most
`2 L_max √(T log M)` regret overhead relative to the best candidate `j_star : Fin M`. -/
theorem hedge_over_stress_intensities {d M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {T : ℕ} (hT : 1 ≤ T)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (x : Fin M → ℕ → StdSimplex ℝ (Fin d))
    (xStar : ℕ → StdSimplex ℝ (Fin d))
    {L_max : ℝ} (hL : 0 < L_max) (hf_bound : ∀ t j, |f t (x j t)| ≤ L_max)
    (j_star : Fin M) :
    (∑ t ∈ Finset.range T, (hedgeMasterExpectedLoss f x
      (Real.sqrt (Real.log M / ((T : ℝ) * L_max ^ 2))) t - f t (xStar t))) ≤
      Optimization.dynamicRegret f (x j_star) xStar T +
        2 * L_max * Real.sqrt ((T : ℝ) * Real.log M) := by
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let η : ℝ := Real.sqrt (Real.log M / ((T : ℝ) * L_max ^ 2))
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hlog (mul_pos hTp (sq_pos_of_pos hL)))
  let metaF : ℕ → StdSimplex ℝ (Fin M) → ℝ := fun t w ↦ ∑ j : Fin M, w.weights j * f t (x j t)
  have hmeta_stat := tdmd_static_regret_le (uniformSimplex_weights_pos M)
    metaF (fun t j ↦ f t (x j t)) (fun _ _ ↦ 0) hη (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (G := L_max) (B := 0) le_rfl hf_bound (fun _ _ ↦ by simp) (StdSimplex.single j_star)
    (fun t ↦ by simp only [metaF, ← Finset.sum_sub_distrib, ← sub_mul]
                exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by ring)) T
  have hsingle : ∀ t : ℕ, metaF t (StdSimplex.single j_star) = f t (x j_star t) := fun t ↦ by
    simp [metaF, StdSimplex.weights_single, Finsupp.single_apply]
  have hkl_div :=
    div_le_div_of_nonneg_right (discreteKLDiv_uniform_le_log (StdSimplex.single j_star)) hη.le
  have hquad_sum : η * (∑ _t ∈ Finset.range T, (L_max ^ 2 + (0 : ℝ) ^ 2 * 0 ^ 2)) =
      η * (T : ℝ) * L_max ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h_eta_balance : Real.log M / η + η * (T : ℝ) * L_max ^ 2 =
      2 * L_max * Real.sqrt ((T : ℝ) * Real.log M) := by
    dsimp [η]
    rw [Real.sqrt_div hlog.le, Real.sqrt_mul hTp.le, Real.sqrt_sq hL.le,
      Real.sqrt_mul hTp.le (Real.log M)]
    field_simp [(Real.sqrt_pos.mpr hTp).ne', (Real.sqrt_pos.mpr hlog).ne', hL.ne']
    rw [Real.sq_sqrt hTp.le, Real.sq_sqrt hlog.le]; ring
  have hdecomp : (∑ t ∈ Finset.range T, (hedgeMasterExpectedLoss f x η t - f t (xStar t))) =
      Optimization.dynamicRegret metaF (hedgeMasterWeights f x η)
        (fun _ ↦ StdSimplex.single j_star) T +
        Optimization.dynamicRegret f (x j_star) xStar T := by
    simp only [Optimization.dynamicRegret_def, hedgeMasterExpectedLoss, metaF,
      hedgeMasterWeights, hsingle, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hdecomp]; dsimp [hedgeMasterWeights] at *
  simp only [hquad_sum, mul_zero, zero_mul, add_zero] at hmeta_stat; linarith

/-- Pointwise Jensen bound for `hedgeMasterPoint`: when `f t` agrees on `StdSimplex ℝ (Fin d)`
with a function `F t : (Fin d → ℝ) → ℝ` convex on the simplex image,
`f t (hedgeMasterPoint f x η_meta t) ≤ hedgeMasterExpectedLoss f x η_meta t`. -/
theorem hedgeMasterPoint_loss_le {d M : ℕ} [NeZero M]
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (F : ℕ → (Fin d → ℝ) → ℝ)
    (hf_eq : ∀ t (p : StdSimplex ℝ (Fin d)), f t p = F t p.weights)
    (hf_conv : ∀ t, ConvexOn ℝ
      (Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ))) (F t))
    (x : Fin M → ℕ → StdSimplex ℝ (Fin d)) (η_meta : ℝ) (t : ℕ) :
    f t (hedgeMasterPoint f x η_meta t) ≤ hedgeMasterExpectedLoss f x η_meta t := by
  let w := hedgeMasterWeights f x η_meta t
  have h_pt : (hedgeMasterPoint f x η_meta t).weights =
      ∑ j : Fin M, w.weights j • ((x j t).weights : Fin d → ℝ) := by
    ext i; simp [w, hedgeMasterPoint_weights_apply, Finset.sum_apply, smul_eq_mul]
  have h_jensen := (hf_conv t).map_sum_le
    (t := Finset.univ) (w := fun j ↦ w.weights j) (p := fun j ↦ ((x j t).weights : Fin d → ℝ))
    (fun j _ ↦ w.weights_nonneg j) w.total_of_fintype (fun j _ ↦ ⟨x j t, rfl⟩)
  rw [hf_eq t (hedgeMasterPoint f x η_meta t), h_pt]
  refine h_jensen.trans_eq ?_
  simp only [hedgeMasterExpectedLoss, smul_eq_mul, w]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hf_eq t (x j t)]

/-- Convex-loss master regret: when each `f t` is convex on the simplex
image in `Fin d → ℝ`, the convex-combination prediction `hedgeMasterPoint f x η_meta` with
`η_meta = √(log M / (T L_max^2))` satisfies
`Optimization.dynamicRegret f (hedgeMasterPoint f x η_meta) xStar T ≤`
`Optimization.dynamicRegret f (x j_star) xStar T + 2 * L_max * √(T log M)`. -/
theorem hedge_convex_master_regret {d M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {T : ℕ} (hT : 1 ≤ T)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (F : ℕ → (Fin d → ℝ) → ℝ)
    (hf_eq : ∀ t (p : StdSimplex ℝ (Fin d)), f t p = F t p.weights)
    (hf_conv : ∀ t, ConvexOn ℝ
      (Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ))) (F t))
    (x : Fin M → ℕ → StdSimplex ℝ (Fin d)) (xStar : ℕ → StdSimplex ℝ (Fin d))
    {L_max : ℝ} (hL : 0 < L_max) (hf_bound : ∀ t j, |f t (x j t)| ≤ L_max)
    (j_star : Fin M) :
    Optimization.dynamicRegret f
      (hedgeMasterPoint f x (Real.sqrt (Real.log M / ((T : ℝ) * L_max ^ 2)))) xStar T ≤
      Optimization.dynamicRegret f (x j_star) xStar T +
        2 * L_max * Real.sqrt ((T : ℝ) * Real.log M) := by
  let η : ℝ := Real.sqrt (Real.log M / ((T : ℝ) * L_max ^ 2))
  have hle : Optimization.dynamicRegret f (hedgeMasterPoint f x η) xStar T ≤
      ∑ t ∈ Finset.range T, (hedgeMasterExpectedLoss f x η t - f t (xStar t)) := by
    rw [Optimization.dynamicRegret_def]
    exact Finset.sum_le_sum fun t _ ↦ by linarith [hedgeMasterPoint_loss_le f F hf_eq hf_conv x η t]
  exact hle.trans (hedge_over_stress_intensities hM hT f x xStar hL hf_bound j_star)

/-- Oracle-free geometric stress grid: when the candidate stress grid
`Λ : Fin M → ℝ` has polynomially bounded cardinality `2 ≤ M` and `(M : ℝ) ≤ (T : ℝ) ^ k`
(`T ≥ 1, k ≥ 1`, e.g., a geometric grid on `[0, Λ_max]` with `M = O(log T)` points), Hedge achieves
oracle-free dynamic regret within `2 L_max √(k T log T) = O(√(T log T))` of the best grid point. -/
theorem oracleFree_geometric_grid {d M k : ℕ} [NeZero M] (hM : 2 ≤ M)
    {T : ℕ} (hT : 1 ≤ T) (hM_poly : (M : ℝ) ≤ (T : ℝ) ^ k)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (x : Fin M → ℕ → StdSimplex ℝ (Fin d))
    (xStar : ℕ → StdSimplex ℝ (Fin d))
    {L_max : ℝ} (hL : 0 < L_max) (hf_bound : ∀ t j, |f t (x j t)| ≤ L_max)
    (j_star : Fin M) :
    (∑ t ∈ Finset.range T, (hedgeMasterExpectedLoss f x
      (Real.sqrt (Real.log M / ((T : ℝ) * L_max ^ 2))) t - f t (xStar t))) ≤
      Optimization.dynamicRegret f (x j_star) xStar T +
        2 * L_max * Real.sqrt ((k : ℝ) * (T : ℝ) * Real.log T) := by
  have hlog : Real.log (M : ℝ) ≤ (k : ℝ) * Real.log (T : ℝ) :=
    (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hM_poly).trans_eq (Real.log_pow (T : ℝ) k)
  have h1 := hedge_over_stress_intensities hM hT f x xStar hL hf_bound j_star
  have hsqrt : Real.sqrt ((T : ℝ) * Real.log M) ≤ Real.sqrt ((k : ℝ) * (T : ℝ) * Real.log T) :=
    Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg T)).trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * L_max)]

/-! ### Stationarity trade-off -/

private lemma strongConvexOn_sub_min_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f : E → ℝ} (hf : StrongConvexOn s m f)
    {xStar y : E} (hxStar : xStar ∈ s) (hy : y ∈ s) (hmin : IsMinOn f s xStar) :
    (m / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar := by
  have hdiff_nn : 0 ≤ f y - f xStar := sub_nonneg.mpr (hmin hy)
  by_cases hm : m ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hm (by norm_num))
      (sq_nonneg _)).trans hdiff_nn
  · push Not at hm
    by_cases hyx : ‖y - xStar‖ = 0
    · simpa [hyx] using hdiff_nn
    · have _hnorm_pos : 0 < ‖y - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyx)
      let Δ : ℝ := (m / 2) * ‖y - xStar‖ ^ 2
      have hΔ_pos : 0 < Δ := by positivity
      by_contra! hlt
      let θ : ℝ := min (1 / 2 : ℝ) ((Δ - (f y - f xStar)) / (2 * Δ))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
      have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_lt : θ * Δ < Δ - (f y - f xStar) := by
        have hθ_mul : θ * (2 * Δ) ≤ Δ - (f y - f xStar) :=
          (le_div_iff₀ (mul_pos zero_lt_two hΔ_pos)).mp (min_le_right _ _)
        nlinarith
      have ha0 : 0 ≤ 1 - θ := by linarith
      have hmin_le : f xStar ≤ f ((1 - θ) • xStar + θ • y) :=
        hmin (hf.1 hxStar hy ha0 hθ_pos.le (by ring))
      have hsc := hf.2 hxStar hy ha0 hθ_pos.le (by ring)
      rw [norm_sub_rev xStar y, smul_eq_mul, smul_eq_mul] at hsc
      have hdiv : (1 - θ) * Δ ≤ f y - f xStar :=
        le_of_mul_le_mul_left (by dsimp [Δ]; linarith) hθ_pos
      linarith

private lemma euclidean_simplex_norm_sq_eq {d : ℕ} (x y : StdSimplex ℝ (Fin d)) :
    ‖WithLp.toLp 2 (x.weights : Fin d → ℝ) - WithLp.toLp 2 (y.weights : Fin d → ℝ)‖ ^ 2 =
      ∑ i : Fin d, (x.weights i - y.weights i) ^ 2 := by
  rw [← WithLp.toLp_sub, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma tdmdTrajectory_add_tilt_eq {d : ℕ} (x₀ : StdSimplex ℝ (Fin d))
    (g : ℕ → Fin d → ℝ) (σBar : Fin d → ℝ) (η lam : ℝ) (t : ℕ) :
    tdmdTrajectory x₀ g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam) t =
      tdmdTrajectory x₀ (fun s i ↦ g s i + lam * σBar i) (fun _ _ ↦ 0)
        (fun _ ↦ η) (fun _ ↦ 0) t := by
  induction t with | zero => rfl | succ t ih =>
    rw [tdmdTrajectory_succ, tdmdTrajectory_succ, ih]
    ext i; simp [tdmdStep_weights_apply, tdmdPartition_def]

private lemma two_le_of_sigmaPerp_pos {d : ℕ} [NeZero d] {σBar : Fin d → ℝ}
    (hσ : 0 < ∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2) : 2 ≤ d := by
  by_contra! hd_lt
  have : d = 1 := by have := NeZero.pos d; omega
  subst this; simp at hσ

private lemma overTilt_minimizer_dist_sq_ge {d : ℕ} [NeZero d]
    (f : StdSimplex ℝ (Fin d) → ℝ) (xStar xStar_lam : StdSimplex ℝ (Fin d))
    (σBar : Fin d → ℝ) {L δ M_perp lam : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hM_perp : 0 < M_perp) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ L * δ / M_perp)
    (hmin : ∀ x : StdSimplex ℝ (Fin d), f xStar ≤ f x)
    (hsmooth : ∀ x : StdSimplex ℝ (Fin d),
      f x - f xStar ≤ (L / 2) * ∑ i : Fin d, (x.weights i - xStar.weights i) ^ 2)
    (hxStar_int : ∀ i : Fin d, δ ≤ xStar.weights i)
    (hmin_lam : ∀ x : StdSimplex ℝ (Fin d),
      f xStar_lam + lam * (∑ i : Fin d, σBar i * xStar_lam.weights i) ≤
        f x + lam * (∑ i : Fin d, σBar i * x.weights i))
    (hσPerp_bound : ∀ i : Fin d, |σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)| ≤ M_perp)
    (hσPerp_pos : 0 < ∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2) :
    (lam ^ 2 / (4 * L ^ 2)) *
        ∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2 ≤
      ∑ i : Fin d, (xStar_lam.weights i - xStar.weights i) ^ 2 := by
  let σPerp : Fin d → ℝ := fun i ↦ σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)
  let S_σ : ℝ := ∑ i : Fin d, (σPerp i) ^ 2
  have hσPerp_sum : ∑ i : Fin d, σPerp i = 0 := by
    simp only [σPerp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]; ring
  let u : StdSimplex ℝ (Fin d) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ xStar.weights i - (lam / L) * σPerp i)
      nonneg := fun i ↦ by
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        have h1 : lam / L ≤ δ / M_perp := by
          rw [div_le_div_iff₀ hL hM_perp]; linarith [(le_div_iff₀ hM_perp).mp hlam_le]
        have hstep_le : |(lam / L) * σPerp i| ≤ δ := by
          rw [abs_mul, abs_of_pos (div_pos hlam_pos hL)]
          exact (mul_le_mul h1 (hσPerp_bound i) (abs_nonneg _)
            (div_nonneg hδ.le hM_perp.le)).trans_eq (by field_simp [hM_perp.ne'])
        linarith [le_of_abs_le hstep_le, hxStar_int i]
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hσPerp_sum, mul_zero, sub_zero]
        exact xStar.total_of_fintype }
  have hu_w : ∀ i : Fin d, u.weights i = xStar.weights i - (lam / L) * σPerp i := fun i ↦
    Finsupp.equivFunOnFinite_symm_apply_apply _ i
  have hσ_shift : ∀ p q : StdSimplex ℝ (Fin d), ∑ i : Fin d, σBar i * (p.weights i - q.weights i) =
      ∑ i : Fin d, σPerp i * (p.weights i - q.weights i) := fun p q ↦ by
    have hd0 : ∑ i : Fin d, (p.weights i - q.weights i) = 0 := by
      rw [Finset.sum_sub_distrib, p.total_of_fintype, q.total_of_fintype, sub_self]
    simp_rw [σPerp, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hd0, mul_zero, sub_zero]
  have hlin_u : lam * ∑ i : Fin d, σBar i * u.weights i -
      lam * ∑ i : Fin d, σBar i * xStar.weights i = -(lam ^ 2 / L * S_σ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]; rw [hσ_shift u xStar]
    simp_rw [show ∀ i, σPerp i * (u.weights i - xStar.weights i) = -(lam / L) * (σPerp i) ^ 2 from
      fun i ↦ by rw [hu_w i]; ring, ← Finset.mul_sum]; dsimp [S_σ]; ring
  have hsmooth_u : f u - f xStar ≤ lam ^ 2 / (2 * L) * S_σ := by
    have hs := hsmooth u
    simp_rw [show ∀ i, (u.weights i - xStar.weights i) ^ 2 = (lam / L) ^ 2 * (σPerp i) ^ 2 from
      fun i ↦ by rw [hu_w i]; ring, ← Finset.mul_sum] at hs
    exact hs.trans_eq (by dsimp [S_σ]; field_simp [hL.ne'])
  have hmin_u := hmin_lam u
  have hmin_x := hmin xStar_lam
  have hlin_xx : lam * ∑ i : Fin d, σBar i * xStar.weights i -
      lam * ∑ i : Fin d, σBar i * xStar_lam.weights i =
      lam * ∑ i : Fin d, σPerp i * (xStar.weights i - xStar_lam.weights i) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub, hσ_shift xStar xStar_lam]
  have hdiff_lam : lam ^ 2 / (2 * L) * S_σ = lam ^ 2 / L * S_σ - lam ^ 2 / (2 * L) * S_σ := by ring
  have hlam_inner : lam ^ 2 / (2 * L) * S_σ ≤
      lam * ∑ i : Fin d, σPerp i * (xStar.weights i - xStar_lam.weights i) := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    σPerp (fun i ↦ xStar.weights i - xStar_lam.weights i)
  have hsq_in := pow_le_pow_left₀
    (mul_nonneg (div_nonneg (sq_nonneg lam) (by positivity)) hσPerp_pos.le) hlam_inner 2
  have hdist_eq : ∑ i : Fin d, (xStar.weights i - xStar_lam.weights i) ^ 2 =
      ∑ i : Fin d, (xStar_lam.weights i - xStar.weights i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod_le : (lam ^ 2 / (2 * L) * S_σ) ^ 2 ≤
      (lam ^ 2 * S_σ) * (∑ i : Fin d, (xStar_lam.weights i - xStar.weights i) ^ 2) :=
    (hsq_in.trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hcs (sq_nonneg lam)).trans_eq (by rw [hdist_eq]; ring))
  have hS_ne : S_σ ≠ 0 := hσPerp_pos.ne'
  refine le_trans ?_ ((div_le_iff₀' (mul_pos (sq_pos_of_pos hlam_pos) hσPerp_pos)).mpr hprod_le)
  change (lam ^ 2 / (4 * L ^ 2)) * S_σ ≤ (lam ^ 2 / (2 * L) * S_σ) ^ 2 / (lam ^ 2 * S_σ)
  field_simp [hlam_pos.ne', hS_ne, hL.ne']; exact le_of_eq (by ring)

private lemma overTilt_strongConvex_quad_split {d : ℕ}
    (f : StdSimplex ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_eq : ∀ p : StdSimplex ℝ (Fin d), f p = F (WithLp.toLp 2 (p.weights : Fin d → ℝ)))
    (xStar xStar_lam : StdSimplex ℝ (Fin d)) (σBar : Fin d → ℝ) {μ lam : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn
      (Set.range (fun p : StdSimplex ℝ (Fin d) ↦ WithLp.toLp 2 (p.weights : Fin d → ℝ))) μ F)
    (hmin : ∀ x : StdSimplex ℝ (Fin d), f xStar ≤ f x)
    (hmin_lam : ∀ x : StdSimplex ℝ (Fin d),
      f xStar_lam + lam * (∑ i : Fin d, σBar i * xStar_lam.weights i) ≤
        f x + lam * (∑ i : Fin d, σBar i * x.weights i))
    (p : StdSimplex ℝ (Fin d)) :
    (μ / 4) * ∑ i : Fin d, (xStar_lam.weights i - xStar.weights i) ^ 2 ≤
      ((f p + lam * ∑ i : Fin d, σBar i * p.weights i) -
        (f xStar_lam + lam * ∑ i : Fin d, σBar i * xStar_lam.weights i)) +
        (f p - f xStar) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    Set.range (fun q : StdSimplex ℝ (Fin d) ↦ WithLp.toLp 2 (q.weights : Fin d → ℝ))
  let f_lam : StdSimplex ℝ (Fin d) → ℝ := fun q ↦ f q + lam * ∑ i : Fin d, σBar i * q.weights i
  let F_lam : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ F v + lam * ∑ i : Fin d, σBar i * v i
  have hsc_lam : StrongConvexOn S μ F_lam := ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ by
    have hF := hsc.2 hx hy ha hb hab
    have hlin : lam * ∑ i : Fin d, σBar i * (a • x + b • y) i =
        a * (lam * ∑ i : Fin d, σBar i * x i) + b * (lam * ∑ i : Fin d, σBar i * y i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [F_lam, smul_eq_mul] at *; linarith⟩
  have hf_lam_eq : ∀ q : StdSimplex ℝ (Fin d),
      f_lam q = F_lam (WithLp.toLp 2 (q.weights : Fin d → ℝ)) :=
        fun q ↦ by simp [f_lam, F_lam, hf_eq]
  have hF_min : IsMinOn F S (WithLp.toLp 2 (xStar.weights : Fin d → ℝ)) := by
    rintro _ ⟨q, rfl⟩; change F _ ≤ F _; rw [← hf_eq, ← hf_eq]; exact hmin q
  have hF_lam_min : IsMinOn F_lam S (WithLp.toLp 2 (xStar_lam.weights : Fin d → ℝ)) := by
    rintro _ ⟨q, rfl⟩; change F_lam _ ≤ F_lam _; rw [← hf_lam_eq, ← hf_lam_eq]; exact hmin_lam q
  have h1 := strongConvexOn_sub_min_ge hsc ⟨xStar, rfl⟩ ⟨p, rfl⟩ hF_min
  rw [euclidean_simplex_norm_sq_eq p xStar, ← hf_eq p, ← hf_eq xStar] at h1
  have h2 := strongConvexOn_sub_min_ge hsc_lam ⟨xStar_lam, rfl⟩ ⟨p, rfl⟩ hF_lam_min
  rw [euclidean_simplex_norm_sq_eq p xStar_lam, ← hf_lam_eq p, ← hf_lam_eq xStar_lam] at h2
  have htri : ∑ i : Fin d, (xStar_lam.weights i - xStar.weights i) ^ 2 ≤
      2 * ∑ i : Fin d, (p.weights i - xStar_lam.weights i) ^ 2 +
        2 * ∑ i : Fin d, (p.weights i - xStar.weights i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg ((p.weights i - xStar_lam.weights i) + (p.weights i - xStar.weights i))]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ μ / 4)
  dsimp [f_lam] at h2; linarith

/-- Stationarity penalty of persistent over-tilting: in a stationary
environment where `f` is `μ`-strongly convex on `StdSimplex ℝ (Fin d)`, `L`-smooth at its interior
minimizer `xStar` (`δ ≤ xStar_i`), and `σBar` is non-uniform (`0 < ∑_i (σPerp i)^2`), running TD-MD
with fixed tilt `0 < lam ≤ L δ / M_perp` against tilted minimizer `xStar_lam` incurs explicit
regret gap `((μ * ∑_i σPerp_i^2) / (16 L^2)) * lam^2 * T - burnIn ≤ Reg_T(lam) - Reg_T(0)`. -/
theorem overTilting_stationarity_penalty {d : ℕ} [NeZero d]
    (f : StdSimplex ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_eq : ∀ p : StdSimplex ℝ (Fin d), f p = F (WithLp.toLp 2 (p.weights : Fin d → ℝ)))
    (xStar xStar_lam : StdSimplex ℝ (Fin d))
    (g g₀ : ℕ → Fin d → ℝ) (σBar : Fin d → ℝ)
    {μ L δ B M_perp G η lam : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hδ : 0 < δ) (hM_perp : 0 < M_perp) (hη : 0 < η)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ L * δ / M_perp)
    (hsc : StrongConvexOn
      (Set.range (fun p : StdSimplex ℝ (Fin d) ↦ WithLp.toLp 2 (p.weights : Fin d → ℝ))) μ F)
    (hmin : ∀ x : StdSimplex ℝ (Fin d), f xStar ≤ f x)
    (hsmooth : ∀ x : StdSimplex ℝ (Fin d),
      f x - f xStar ≤ (L / 2) * ∑ i : Fin d, (x.weights i - xStar.weights i) ^ 2)
    (hxStar_int : ∀ i : Fin d, δ ≤ xStar.weights i)
    (hmin_lam : ∀ x : StdSimplex ℝ (Fin d),
      f xStar_lam + lam * (∑ i : Fin d, σBar i * xStar_lam.weights i) ≤
        f x + lam * (∑ i : Fin d, σBar i * x.weights i))
    (hσ_bound : ∀ i : Fin d, |σBar i| ≤ B)
    (hσPerp_bound : ∀ i : Fin d, |σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)| ≤ M_perp)
    (hσPerp_pos : 0 < ∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2)
    (hg_bound : ∀ t i, |g t i| ≤ G) (hg₀_bound : ∀ t i, |g₀ t i| ≤ G)
    (hsubgrad_lam : ∀ t : ℕ,
      f (tdmdTrajectory (uniformSimplex d) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam) t) -
        f xStar_lam ≤
        ∑ i : Fin d, g t i *
          ((tdmdTrajectory (uniformSimplex d) g (fun _ ↦ σBar) (fun _ ↦ η)
            (fun _ ↦ lam) t).weights i - xStar_lam.weights i))
    (hsubgrad_zero : ∀ t : ℕ,
      f (tdmdTrajectory (uniformSimplex d) g₀ (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0) t) -
        f xStar ≤
        ∑ i : Fin d, g₀ t i *
          ((tdmdTrajectory (uniformSimplex d) g₀ (fun _ ↦ σBar) (fun _ ↦ η)
            (fun _ ↦ 0) t).weights i - xStar.weights i))
    (T : ℕ) :
    ((μ * (∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2)) / (16 * L ^ 2)) *
        lam ^ 2 * (T : ℝ) -
      (Real.log d / η + η * (T : ℝ) * (G + lam * B) ^ 2 +
        (Real.log d / η + η * (T : ℝ) * G ^ 2)) ≤
      Optimization.dynamicRegret (fun _ ↦ f)
        (tdmdTrajectory (uniformSimplex d) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam))
        (fun _ ↦ xStar) T -
        Optimization.dynamicRegret (fun _ ↦ f)
          (tdmdTrajectory (uniformSimplex d) g₀ (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0))
          (fun _ ↦ xStar) T := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hσ_bound 0)
  have hsep_sq := overTilt_minimizer_dist_sq_ge f xStar xStar_lam σBar hL hδ hM_perp hlam_pos
    hlam_le hmin hsmooth hxStar_int hmin_lam hσPerp_bound hσPerp_pos
  let σPerp : Fin d → ℝ := fun i ↦ σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)
  let f_lam : StdSimplex ℝ (Fin d) → ℝ := fun p ↦ f p + lam * (∑ i : Fin d, σBar i * p.weights i)
  let x_lam := tdmdTrajectory (uniformSimplex d) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam)
  let x_zero := tdmdTrajectory (uniformSimplex d) g₀ (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0)
  have hround : ∀ t : ℕ, ((μ * ∑ i : Fin d, (σPerp i) ^ 2) / (16 * L ^ 2)) * lam ^ 2 -
      (f_lam (x_lam t) - f_lam xStar_lam) ≤ f (x_lam t) - f xStar := fun t ↦ by
    have hq1 : ((μ * ∑ i : Fin d, (σPerp i) ^ 2) / (16 * L ^ 2)) * lam ^ 2 ≤
        (μ / 4) * ∑ i : Fin d, (xStar_lam.weights i - xStar.weights i) ^ 2 :=
      (mul_le_mul_of_nonneg_left hsep_sq (by positivity : 0 ≤ μ / 4)).trans_eq' (by ring)
    have hq2 := overTilt_strongConvex_quad_split f F hf_eq xStar xStar_lam σBar hμ hsc hmin
      hmin_lam (x_lam t)
    dsimp [f_lam] at *; linarith
  have hlam_traj : x_lam = tdmdTrajectory (uniformSimplex d) (fun s i ↦ g s i + lam * σBar i)
      (fun _ _ ↦ 0) (fun _ ↦ η) (fun _ ↦ 0) :=
    funext fun t ↦ tdmdTrajectory_add_tilt_eq (uniformSimplex d) g σBar η lam t
  have hreg_lam_ub : Optimization.dynamicRegret (fun _ ↦ f_lam) x_lam (fun _ ↦ xStar_lam) T ≤
      Real.log d / η + η * (T : ℝ) * (G + lam * B) ^ 2 := by
    have hsubg : ∀ t : ℕ, f_lam (tdmdTrajectory (uniformSimplex d) (fun s i ↦ g s i + lam * σBar i)
          (fun _ _ ↦ 0) (fun _ ↦ η) (fun _ ↦ 0) t) - f_lam xStar_lam ≤
        ∑ i : Fin d, (g t i + lam * σBar i) * ((tdmdTrajectory (uniformSimplex d)
          (fun s i ↦ g s i + lam * σBar i) (fun _ _ ↦ 0) (fun _ ↦ η) (fun _ ↦ 0) t).weights i -
            xStar_lam.weights i) := fun t ↦ by
      rw [← tdmdTrajectory_add_tilt_eq]; have hg_sub := hsubgrad_lam t; dsimp [f_lam]
      have hadd : ∑ i : Fin d, (g t i + lam * σBar i) *
          ((x_lam t).weights i - xStar_lam.weights i) = (∑ i : Fin d, g t i * ((x_lam t).weights i
          - xStar_lam.weights i)) + (lam * ∑ i : Fin d, σBar i * (x_lam t).weights i -
          lam * ∑ i : Fin d, σBar i * xStar_lam.weights i) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp [x_lam] at *; linarith
    have hstat := tdmd_static_regret_le (uniformSimplex_weights_pos d) (fun _ ↦ f_lam)
      (fun s i ↦ g s i + lam * σBar i) (fun _ _ ↦ 0) hη (fun _ ↦ 0) (fun _ ↦ le_rfl)
      (G := G + lam * B) (B := 0) le_rfl (fun t i ↦ (abs_add_le _ _).trans (add_le_add
        (hg_bound t i) (mul_le_mul_of_nonneg_left (hσ_bound i) hlam_pos.le |> fun h ↦ by
          rw [abs_mul, abs_of_pos hlam_pos]; exact h))) (fun _ _ ↦ by simp) xStar_lam hsubg T
    rw [← hlam_traj] at hstat
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hstat
    linarith [div_le_div_of_nonneg_right (discreteKLDiv_uniform_le_log xStar_lam) hη.le,
      show η * ((T : ℝ) * (G + lam * B) ^ 2) = η * (T : ℝ) * (G + lam * B) ^ 2 by ring]
  have hreg_zero_ub : Optimization.dynamicRegret (fun _ ↦ f) x_zero (fun _ ↦ xStar) T ≤
      Real.log d / η + η * (T : ℝ) * G ^ 2 := by
    have hstat := tdmd_static_regret_le (uniformSimplex_weights_pos d) (fun _ ↦ f) g₀ (fun _ ↦ σBar)
      hη (fun _ ↦ 0) (fun _ ↦ le_rfl) (G := G) (B := B) hB hg₀_bound (fun _ i ↦ hσ_bound i) xStar
      hsubgrad_zero T
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, Finset.sum_const_zero, mul_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstat
    linarith [div_le_div_of_nonneg_right (discreteKLDiv_uniform_le_log xStar) hη.le,
      show η * ((T : ℝ) * G ^ 2) = η * (T : ℝ) * G ^ 2 by ring]
  have hsum_round : ((μ * ∑ i : Fin d, (σPerp i) ^ 2) / (16 * L ^ 2)) * lam ^ 2 * (T : ℝ) -
      Optimization.dynamicRegret (fun _ ↦ f_lam) x_lam (fun _ ↦ xStar_lam) T ≤
      Optimization.dynamicRegret (fun _ ↦ f) x_lam (fun _ ↦ xStar) T := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hround t
    simp only [Optimization.dynamicRegret_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum ⊢
    linarith [show (T : ℝ) * (((μ * ∑ i : Fin d, (σPerp i) ^ 2) / (16 * L ^ 2)) * lam ^ 2) =
      ((μ * ∑ i : Fin d, (σPerp i) ^ 2) / (16 * L ^ 2)) * lam ^ 2 * (T : ℝ) by ring]
  linarith

/-- Stationary over-tilting penalty with `η = c_η √(log d / T)`
for `T ≥ 1` sufficiently large that the `O(√(T log d))` burn-in is at most half the `Ω(λ^2 T)` tilt
penalty: `((μ * ∑_i σPerp_i^2) / (32 L^2)) λ^2 T ≤ Reg_T(λ) - Reg_T(0)`. -/
theorem overTilting_stationarity_penalty_sqrtT {d : ℕ} [NeZero d]
    {T : ℕ} (hT : 1 ≤ T)
    (f : StdSimplex ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_eq : ∀ p : StdSimplex ℝ (Fin d), f p = F (WithLp.toLp 2 (p.weights : Fin d → ℝ)))
    (xStar xStar_lam : StdSimplex ℝ (Fin d))
    (g g₀ : ℕ → Fin d → ℝ) (σBar : Fin d → ℝ)
    {μ L δ B M_perp G c_η lam : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hδ : 0 < δ) (hM_perp : 0 < M_perp) (hc_η : 0 < c_η)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ L * δ / M_perp)
    (hsc : StrongConvexOn
      (Set.range (fun p : StdSimplex ℝ (Fin d) ↦ WithLp.toLp 2 (p.weights : Fin d → ℝ))) μ F)
    (hmin : ∀ x : StdSimplex ℝ (Fin d), f xStar ≤ f x)
    (hsmooth : ∀ x : StdSimplex ℝ (Fin d),
      f x - f xStar ≤ (L / 2) * ∑ i : Fin d, (x.weights i - xStar.weights i) ^ 2)
    (hxStar_int : ∀ i : Fin d, δ ≤ xStar.weights i)
    (hmin_lam : ∀ x : StdSimplex ℝ (Fin d),
      f xStar_lam + lam * (∑ i : Fin d, σBar i * xStar_lam.weights i) ≤
        f x + lam * (∑ i : Fin d, σBar i * x.weights i))
    (hσ_bound : ∀ i : Fin d, |σBar i| ≤ B)
    (hσPerp_bound : ∀ i : Fin d, |σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)| ≤ M_perp)
    (hσPerp_pos : 0 < ∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2)
    (hg_bound : ∀ t i, |g t i| ≤ G) (hg₀_bound : ∀ t i, |g₀ t i| ≤ G)
    (hsubgrad_lam : ∀ t : ℕ,
      f (tdmdTrajectory (uniformSimplex d) g (fun _ ↦ σBar)
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ))) (fun _ ↦ lam) t) - f xStar_lam ≤
        ∑ i : Fin d, g t i *
          ((tdmdTrajectory (uniformSimplex d) g (fun _ ↦ σBar)
            (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ))) (fun _ ↦ lam) t).weights i -
            xStar_lam.weights i))
    (hsubgrad_zero : ∀ t : ℕ,
      f (tdmdTrajectory (uniformSimplex d) g₀ (fun _ ↦ σBar)
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ))) (fun _ ↦ 0) t) - f xStar ≤
        ∑ i : Fin d, g₀ t i *
          ((tdmdTrajectory (uniformSimplex d) g₀ (fun _ ↦ σBar)
            (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ))) (fun _ ↦ 0) t).weights i -
            xStar.weights i))
    (hT_large :
      (2 / c_η + c_η * ((G + lam * B) ^ 2 + G ^ 2)) * Real.sqrt ((T : ℝ) * Real.log d) ≤
        (((μ * (∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2)) / (16 * L ^ 2)) /
          2) * lam ^ 2 * (T : ℝ)) :
    (((μ * (∑ i : Fin d, (σBar i - (∑ j : Fin d, σBar j) / (d : ℝ)) ^ 2)) / (16 * L ^ 2)) /
        2) * lam ^ 2 * (T : ℝ) ≤
      Optimization.dynamicRegret (fun _ ↦ f)
        (tdmdTrajectory (uniformSimplex d) g (fun _ ↦ σBar)
          (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ))) (fun _ ↦ lam))
        (fun _ ↦ xStar) T -
        Optimization.dynamicRegret (fun _ ↦ f)
          (tdmdTrajectory (uniformSimplex d) g₀ (fun _ ↦ σBar)
            (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ))) (fun _ ↦ 0))
          (fun _ ↦ xStar) T := by
  have hd : 2 ≤ d := two_le_of_sigmaPerp_pos hσPerp_pos
  obtain ⟨_, _, hη⟩ := eta_sqrtT_pos hd hT hc_η
  let η : ℝ := c_η * Real.sqrt (Real.log d / (T : ℝ))
  have hmain := overTilting_stationarity_penalty f F hf_eq xStar xStar_lam g g₀ σBar
    hμ hL hδ hM_perp hη hlam_pos hlam_le hsc hmin hsmooth hxStar_int hmin_lam
    hσ_bound hσPerp_bound hσPerp_pos hg_bound hg₀_bound hsubgrad_lam hsubgrad_zero T
  have hb1 := sqrt_log_balance (G := G + lam * B) hd hT hc_η
  have hb2 := sqrt_log_balance (G := G) hd hT hc_η
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb1 hb2
  have hburn : Real.log d / η + η * (T : ℝ) * (G + lam * B) ^ 2 +
      (Real.log d / η + η * (T : ℝ) * G ^ 2) =
      (2 / c_η + c_η * ((G + lam * B) ^ 2 + G ^ 2)) * Real.sqrt ((T : ℝ) * Real.log d) := by
    dsimp [η]
    rw [show Real.log d / (c_η * Real.sqrt (Real.log d / (T : ℝ))) +
        c_η * Real.sqrt (Real.log d / (T : ℝ)) * (T : ℝ) * (G + lam * B) ^ 2 +
        (Real.log d / (c_η * Real.sqrt (Real.log d / (T : ℝ))) +
          c_η * Real.sqrt (Real.log d / (T : ℝ)) * (T : ℝ) * G ^ 2) =
        (Real.log d / (c_η * Real.sqrt (Real.log d / (T : ℝ))) +
          c_η * Real.sqrt (Real.log d / (T : ℝ)) * ((T : ℝ) * (G + lam * B) ^ 2)) +
        (Real.log d / (c_η * Real.sqrt (Real.log d / (T : ℝ))) +
          c_η * Real.sqrt (Real.log d / (T : ℝ)) * ((T : ℝ) * G ^ 2)) by ring, hb1, hb2]; ring
  rw [hburn] at hmain; linarith

/-! ### Calibrated stress and plug-in drift estimation -/

/-- Calibrated stress: stress signals `σ_t` are calibrated with
constants `a, b ≥ 0` and dual bound `‖σ_t‖_∞ ≤ B` if
`|f t x - f (t + 1) x| ≤ a * ⟨σ (t + 1), x⟩ + b * √(klDrift D t / 2)` for all `t` and
`x ∈ StdSimplex ℝ (Fin d)`. -/
@[expose] def IsCalibratedStress {d : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (σ : ℕ → Fin d → ℝ)
    (a b B : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ B ∧
  (∀ t i, |σ t i| ≤ B) ∧
  (∀ t : ℕ, ∀ x : StdSimplex ℝ (Fin d),
    |f t x - f (t + 1) x| ≤
      a * (∑ i : Fin d, σ (t + 1) i * x.weights i) + b * Real.sqrt (klDrift D t / 2))

/-- Counterexample to calibrated-stress dynamic regret:
for every `G > 0`, `B ≥ 0`, `κ ≥ 0`, `c_η > 0`, `a ≥ 0`, `b > 0` (in particular all `b ≥ 1`), and
claimed universal constants `C₀, C₁, C₂, C₃ : ℝ`, there exists a two-expert instance satisfying
`IsCalibratedStress D f σ a b B` (with `σ ≡ 0`), convex `G`-Lipschitz losses, `|g t i| ≤ G`,
`S_T ≤ 1`, and finite KL drift whose TD-MD dynamic regret strictly exceeds
`C₀ √(T log 2) + (C₁ b + C₂ κ B) ∑_{t < T - 1} √ε_{t+1} + C₃ a ∑_{1 ≤ t < T} ⟨σ_t, x⋆_t⟩`. -/
theorem calibrated_stress_regret_counterexample :
    ∀ {G B κ c_η a b : ℝ}, 0 < G → 0 ≤ B → 0 ≤ κ → 0 < c_η → 0 ≤ a → 0 < b →
      ∀ C₀ C₁ C₂ C₃ : ℝ,
        ∃ (T : ℕ) (D : ℕ → Measure Bool) (ell : StdSimplex ℝ (Fin 2) → Bool → ℝ)
          (g σ : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
          1 ≤ T ∧ (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
          IsCalibratedStress D (fun t ↦ expectedLoss ell (D t)) σ a b B ∧
          (∀ x, Measurable (ell x)) ∧ (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
          (∀ t x y, |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
            G * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
          IsConvexLipschitzLoss Set.univ G (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) ∧
          (∀ t (x : StdSimplex ℝ (Fin 2)),
            expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i) ∧
          (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
          (∀ t (x u : StdSimplex ℝ (Fin 2)),
            expectedLoss ell (D t) x - expectedLoss ell (D t) u =
              ∑ i : Fin 2, g t i * (x.weights i - u.weights i)) ∧
          (∀ t i, |g t i| ≤ G) ∧
          C₀ * Real.sqrt ((T : ℝ) * Real.log 2) +
            (C₁ * b + C₂ * κ * B) * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) +
            C₃ * a * (∑ t ∈ Finset.Ico 1 T, ∑ i : Fin 2, σ t i * (xStar t).weights i) <
            Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
              (tdmdTrajectory (uniformSimplex 2) g σ
                (fun _ ↦ c_η * Real.sqrt (Real.log 2 / (T : ℝ)))
                (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))))
              xStar T := by
  intro G B κ c_η a b hG hB hκ hc_η ha hb C₀ C₁ C₂ _C₃
  let s : ℝ := min 1 (min G b)
  have hs_pos : 0 < s := lt_min zero_lt_one (lt_min hG hb)
  have hs1 : s ≤ 1 := min_le_left 1 (min G b)
  have hsG : s ≤ G := (min_le_right 1 (min G b)).trans (min_le_left G b)
  have hsb : s ≤ b := (min_le_right 1 (min G b)).trans (min_le_right G b)
  let A : ℝ := |C₀| * Real.sqrt (2 * Real.log 2)
  let K : ℝ := |C₁ * b + C₂ * κ * B|
  have hA_nn : 0 ≤ A := by positivity
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 * A + 4 * K + 5) / s)
  have hk1 : 1 ≤ k := by
    exact_mod_cast ((one_le_div hs_pos).mpr (by linarith : s ≤ 4 * A + 4 * K + 5)).trans hk.le
  let m : ℕ := k ^ 2
  have hm1 : 1 ≤ m := by dsimp [m]; nlinarith
  let T : ℕ := 2 * m
  obtain ⟨ell, hmeas, hell1, hell_s, hinst⟩ := tdmd_single_switch_loss_regret_lb hs_pos hs1
  obtain ⟨D, g, xStar, hD, hfin, _, hsum_sqrt_le, hlip_exp, hlip_g, hexp, hmin, hsubg, hg_s,
    hreg_lb⟩ := hinst hm1
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  have hcal : IsCalibratedStress D (fun t ↦ expectedLoss ell (D t)) σ a b B := by
    refine ⟨ha, hb.le, hB, fun _ _ ↦ by simpa [σ] using hB, fun t x ↦ ?_⟩
    have hshift := abs_expectedLoss_sub_le_sqrt_klDiv (hfin t) hs_pos.le hmeas hell_s x
    rw [abs_sub_comm] at hshift
    simpa [σ, klDrift_def] using hshift.trans (mul_le_mul_of_nonneg_right hsb (Real.sqrt_nonneg _))
  refine ⟨T, D, ell, g, σ, xStar, by dsimp [T]; omega, hD, hfin, hcal, hmeas, hell1,
    fun t x y ↦ (hlip_exp t x y).trans
      (mul_le_mul_of_nonneg_right hsG (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)),
    ⟨hG.le, fun t ↦ ⟨(hlip_g.2 t).1, fun x hx y hy ↦ ((hlip_g.2 t).2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hsG (norm_nonneg _))⟩⟩,
    hexp, hmin, hsubg, fun t i ↦ (hg_s t i).trans hsG, ?_⟩
  have hreg_T := hreg_lb hc_η hκ
  have hmul_ub : ∀ (u v U : ℝ), 0 ≤ v → v ≤ U → u * v ≤ |u| * U := fun u v U hv0 hvU ↦
    (le_abs_self _).trans
      (by rw [abs_mul, abs_of_nonneg hv0]; exact mul_le_mul_of_nonneg_left hvU (abs_nonneg u))
  have hT_sqrt : Real.sqrt ((T : ℝ) * Real.log 2) = (k : ℝ) * Real.sqrt (2 * Real.log 2) := by
    rw [show (T : ℝ) * Real.log 2 = (k : ℝ) ^ 2 * (2 * Real.log 2) by
        dsimp [T, m]; push_cast; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h0 : C₀ * Real.sqrt ((T : ℝ) * Real.log 2) ≤ A * (k : ℝ) :=
    (hmul_ub C₀ _ _ (by positivity) le_rfl).trans_eq (by rw [hT_sqrt]; dsimp [A]; ring)
  have h1 := hmul_ub (C₁ * b + C₂ * κ * B) _ 1
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_sqrt_le
  have hzero : _C₃ * a * (∑ t ∈ Finset.Ico 1 T, ∑ i : Fin 2, σ t i * (xStar t).weights i) = 0 := by
    simp [σ]
  have hk_mul_s : 4 * A + 4 * K + 5 < (k : ℝ) * s := (div_lt_iff₀ hs_pos).mp hk
  have hm_eq : (m : ℝ) * s / 4 = (k : ℝ) * ((k : ℝ) * s / 4) := by dsimp [m]; push_cast; ring
  have hmul := mul_lt_mul_of_pos_left (show A + K + 1 < (k : ℝ) * s / 4 by linarith)
    (Nat.cast_pos.mpr hk1 : (0 : ℝ) < (k : ℝ))
  have hK_mul : K ≤ (k : ℝ) * K := le_mul_of_one_le_left hK_nn (by exact_mod_cast hk1)
  rw [← hm_eq] at hmul; linarith

/-- Plug-in drift estimation (`\label{prop:plugin}`, static comparator `u`): when plug-in drift
estimates `epsHat t` satisfy `|√ε_t - √(epsHat t)| ≤ ξ t`, running TD-MD with
`η = c_η √(log d / T)` and `λ_0 = 0`, `λ_{s+1} = κ √(epsHat s)` yields an explicit static regret
bound via `(√(epsHat s))^2 ≤ 2 ε_s + 2 ξ_s^2`, retaining the quadratic drift term
`2 c_η √(log d / T) κ^2 B^2 ∑_{t < T - 1} ε_t` with no external sublinear-drift assumption. -/
theorem plugin_drift_estimation_static_regret {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T : ℕ} (hT : 1 ≤ T)
    {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (epsHat ξ : ℕ → ℝ)
    (hplugin_err : ∀ t, |Real.sqrt (klDrift D t) - Real.sqrt (epsHat t)| ≤ ξ t)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (g σ : ℕ → Fin d → ℝ)
    (u : StdSimplex ℝ (Fin d))
    {G B κ c_η : ℝ}
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc_η : 0 < c_η)
    (hg_bound : ∀ t i, |g t i| ≤ G) (hσ_bound : ∀ t i, |σ t i| ≤ B)
    (hsubgrad : ∀ t : ℕ,
      f t (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (epsHat (s - 1))) t) - f t u ≤
        ∑ i : Fin d, g t i *
          ((tdmdTrajectory (uniformSimplex d) g σ
            (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
            (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (epsHat (s - 1))) t).weights i -
            u.weights i)) :
    Optimization.dynamicRegret f
      (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (epsHat (s - 1)))) (fun _ ↦ u) T ≤
      (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) +
        2 * c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) +
        2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) +
        2 * c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), (ξ t) ^ 2) +
        2 * κ * B * (∑ t ∈ Finset.range (T - 1), ξ t) := by
  obtain ⟨_, _, hη⟩ := eta_sqrtT_pos hd hT hc_η
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  let η : ℝ := c_η * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ))
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (epsHat (s - 1))
  have hlam : ∀ t, 0 ≤ lam t := fun t ↦ by
    dsimp [lam]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (Real.sqrt_nonneg _)]
  have hstat := tdmd_static_regret_le (uniformSimplex_weights_pos d) f g σ hη lam hlam
    hB hg_bound hσ_bound u hsubgrad (m + 1)
  have hkl_div := div_le_div_of_nonneg_right (discreteKLDiv_uniform_le_log u) hη.le
  have heps_le : ∀ t : ℕ, Real.sqrt (epsHat t) ≤ Real.sqrt (klDrift D t) + ξ t := fun t ↦ by
    linarith [neg_le_of_abs_le (hplugin_err t)]
  have heps_sq : ∀ t : ℕ, (Real.sqrt (epsHat t)) ^ 2 ≤ 2 * klDrift D t + 2 * (ξ t) ^ 2 := fun t ↦ by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (heps_le t) 2
    have h2 : (Real.sqrt (klDrift D t) + ξ t) ^ 2 ≤
        2 * (Real.sqrt (klDrift D t)) ^ 2 + 2 * (ξ t) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (klDrift D t) - ξ t)]
    rw [Real.sq_sqrt (klDrift_nonneg D t)] at h2; exact h1.trans h2
  have hlam_sum : ∑ t ∈ Finset.range (m + 1), lam t ≤
      κ * ((∑ t ∈ Finset.range m, Real.sqrt (klDrift D t)) + (∑ t ∈ Finset.range m, ξ t)) := by
    rw [Finset.sum_range_succ']
    simp only [lam, ↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one, ← Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ heps_le t) hκ
  have hlam_sq_sum : ∑ t ∈ Finset.range (m + 1), (lam t) ^ 2 * B ^ 2 ≤ κ ^ 2 * B ^ 2 *
      (2 * (∑ t ∈ Finset.range m, klDrift D t) + 2 * (∑ t ∈ Finset.range m, (ξ t) ^ 2)) := by
    rw [Finset.sum_range_succ']
    simp only [lam, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
      Nat.succ_ne_zero, Nat.succ_sub_one, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ by
      rw [mul_pow, show κ ^ 2 * Real.sqrt (epsHat t) ^ 2 * B ^ 2 =
        κ ^ 2 * B ^ 2 * Real.sqrt (epsHat t) ^ 2 by ring,
        show κ ^ 2 * B ^ 2 * (2 * klDrift D t) + κ ^ 2 * B ^ 2 * (2 * ξ t ^ 2) =
        κ ^ 2 * B ^ 2 * (2 * klDrift D t + 2 * ξ t ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (heps_sq t) (by positivity)
  have hquad_tot : η * (∑ t ∈ Finset.range (m + 1), (lam t) ^ 2 * B ^ 2) ≤
      2 * c_η * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ)) * κ ^ 2 * B ^ 2 *
        (∑ t ∈ Finset.range m, klDrift D t) +
      2 * c_η * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ)) * κ ^ 2 * B ^ 2 *
        (∑ t ∈ Finset.range m, (ξ t) ^ 2) :=
    (mul_le_mul_of_nonneg_left hlam_sq_sum hη.le).trans_eq (by dsimp [η]; ring)
  have hsum_split : η * (∑ t ∈ Finset.range (m + 1), (G ^ 2 + (lam t) ^ 2 * B ^ 2)) =
      η * (∑ _t ∈ Finset.range (m + 1), G ^ 2) +
        η * (∑ t ∈ Finset.range (m + 1), (lam t) ^ 2 * B ^ 2) := by
    simp only [Finset.sum_add_distrib, mul_add]
  have h_eta_terms := sqrt_log_balance (G := G) hd (by omega : 1 ≤ m + 1) hc_η
  have h_stress_tot := (mul_le_mul_of_nonneg_left hlam_sum (by positivity : 0 ≤ 2 * B)).trans_eq
    (by ring : 2 * B * (κ * ((∑ t ∈ Finset.range m, Real.sqrt (klDrift D t)) +
      ∑ t ∈ Finset.range m, ξ t)) = 2 * κ * B * (∑ t ∈ Finset.range m, Real.sqrt (klDrift D t)) +
      2 * κ * B * (∑ t ∈ Finset.range m, ξ t))
  simp only [Nat.succ_sub_one]; linarith

private lemma dynamicRegret_le_static_add_path {d : ℕ} (T : ℕ)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (x u : ℕ → StdSimplex ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G)
    (hlip : ∀ (t : ℕ) (a b : StdSimplex ℝ (Fin d)),
      |f t a - f t b| ≤ G * ∑ i : Fin d, |a.weights i - b.weights i|) :
    Optimization.dynamicRegret f x u T ≤ Optimization.dynamicRegret f x (fun _ ↦ u 0) T +
      G * (T : ℝ) *
        (∑ s ∈ Finset.range (T - 1), ∑ i : Fin d, |(u s).weights i - (u (s + 1)).weights i|) := by
  let V : ℝ := ∑ s ∈ Finset.range (T - 1), ∑ i : Fin d, |(u s).weights i - (u (s + 1)).weights i|
  have hcoord : ∀ (t : ℕ) (i : Fin d), |(u 0).weights i - (u t).weights i| ≤
      ∑ s ∈ Finset.range t, |(u s).weights i - (u (s + 1)).weights i| := fun t i ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      exact (abs_sub_le _ ((u t).weights i) _).trans (add_le_add_left ih _)
  have hcomp_term : ∀ t ∈ Finset.range T, f t (u 0) - f t (u t) ≤ G * V := fun t ht ↦ by
    have hl1 : ∑ i : Fin d, |(u 0).weights i - (u t).weights i| ≤ V :=
      ((Finset.sum_le_sum fun i _ ↦ hcoord t i).trans_eq Finset.sum_comm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by have := Finset.mem_range.mp ht; omega))
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact (le_abs_self _).trans ((hlip t (u 0) (u t)).trans (mul_le_mul_of_nonneg_left hl1 hG))
  have hcomp_sum : ∑ t ∈ Finset.range T, (f t (u 0) - f t (u t)) ≤ G * (T : ℝ) * V :=
    (Finset.sum_le_sum hcomp_term).trans_eq (by simp; ring)
  have hdecomp : Optimization.dynamicRegret f x u T =
      Optimization.dynamicRegret f x (fun _ ↦ u 0) T +
        ∑ t ∈ Finset.range T, (f t (u 0) - f t (u t)) := by
    rw [Optimization.dynamicRegret_def, Optimization.dynamicRegret_def,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

/-- Plug-in drift estimation (`\label{prop:plugin}`, dynamic comparator with explicit `ℓ₁` path
length): extends `plugin_drift_estimation_static_regret` to any `u : ℕ → StdSimplex ℝ (Fin d)`
under `G`-Lipschitz losses, adding `G T ∑_{s < T-1} ‖u_{s+1} - u_s‖_1`. -/
theorem plugin_drift_estimation_dynamic_regret_with_path_length {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T : ℕ} (hT : 1 ≤ T)
    {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (epsHat ξ : ℕ → ℝ)
    (hplugin_err : ∀ t, |Real.sqrt (klDrift D t) - Real.sqrt (epsHat t)| ≤ ξ t)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (g σ : ℕ → Fin d → ℝ)
    (u : ℕ → StdSimplex ℝ (Fin d))
    {G B κ c_η : ℝ}
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc_η : 0 < c_η)
    (hg_bound : ∀ t i, |g t i| ≤ G) (hσ_bound : ∀ t i, |σ t i| ≤ B)
    (hlip : ∀ (t : ℕ) (x y : StdSimplex ℝ (Fin d)),
      |f t x - f t y| ≤ G * ∑ i : Fin d, |x.weights i - y.weights i|)
    (hsubgrad : ∀ t : ℕ,
      f t (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (epsHat (s - 1))) t) - f t (u 0) ≤
        ∑ i : Fin d, g t i *
          ((tdmdTrajectory (uniformSimplex d) g σ
            (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
            (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (epsHat (s - 1))) t).weights i -
            (u 0).weights i)) :
    Optimization.dynamicRegret f
      (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (epsHat (s - 1)))) u T ≤
      (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) +
        2 * c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) +
        2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) +
        2 * c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), (ξ t) ^ 2) +
        2 * κ * B * (∑ t ∈ Finset.range (T - 1), ξ t) +
        G * (T : ℝ) *
          (∑ s ∈ Finset.range (T - 1), ∑ i : Fin d, |(u s).weights i - (u (s + 1)).weights i|) :=
  (dynamicRegret_le_static_add_path T f _ u hG hlip).trans (by
    linarith [plugin_drift_estimation_static_regret hd hT D epsHat ξ hplugin_err f g σ (u 0)
      hB hκ hc_η hg_bound hσ_bound hsubgrad])

/-! ### Outliers and stress variation -/

/-- Outlier-robust regret `Reg_T^{(k)}` excluding at most `k` adversarial
rounds from `Finset.range T`. -/
@[expose] noncomputable def outlierRobustRegret {𝓧 : Type*} (k T : ℕ)
    (f : ℕ → 𝓧 → ℝ) (x xStar : ℕ → 𝓧) : ℝ :=
  sInf { r : ℝ | ∃ S : Finset ℕ, S ⊆ Finset.range T ∧ S.card ≤ k ∧
    r = ∑ t ∈ (Finset.range T) \ S, (f t (x t) - f t (xStar t)) }

/-- Outlier tolerance monotonicity: excluding up to `k` rounds from
`Finset.range T` never increases regret (`Reg_T^{(k)} ≤ Reg_T`). -/
theorem outlier_tolerance_regret {𝓧 : Type*} (k T : ℕ)
    (f : ℕ → 𝓧 → ℝ) (x xStar : ℕ → 𝓧) :
    outlierRobustRegret k T f x xStar ≤ Optimization.dynamicRegret f x xStar T := by
  classical
  let F : Finset ℝ :=
    ((Finset.range T).powerset.filter (fun S ↦ S.card ≤ k)).image
      (fun S ↦ ∑ t ∈ (Finset.range T) \ S, (f t (x t) - f t (xStar t)))
  have h_bdd : BddBelow { r : ℝ | ∃ S : Finset ℕ, S ⊆ Finset.range T ∧ S.card ≤ k ∧
      r = ∑ t ∈ (Finset.range T) \ S, (f t (x t) - f t (xStar t)) } :=
    F.finite_toSet.bddBelow.mono fun _ ⟨S, hS, hk, hr⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hk⟩, hr.symm⟩)
  exact csInf_le h_bdd
    ⟨∅, Finset.empty_subset _, by simp, by simp [Optimization.dynamicRegret_def]⟩

/-- TD-MD `√T` static outlier-robust regret bound: combining
`outlier_tolerance_regret` with `tdmd_static_regret_sqrtT` yields the explicit `O(√(T log d) +`
`∑ √ε_t)` upper bound on `outlierRobustRegret k T` for a static comparator `u`. -/
theorem tdmd_static_outlier_regret_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {k T : ℕ} (hT : 1 ≤ T) {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (g σ : ℕ → Fin d → ℝ) (u : StdSimplex ℝ (Fin d))
    {G B κ c_η : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc_η : 0 < c_η)
    (hg_bound : ∀ t i, |g t i| ≤ G) (hσ_bound : ∀ t i, |σ t i| ≤ B)
    (hsubgrad : ∀ t : ℕ, f t (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))) t) - f t u ≤
      ∑ i : Fin d, g t i * ((tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))) t).weights i -
        u.weights i)) :
    outlierRobustRegret k T f (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1)))) (fun _ ↦ u) ≤
      (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) +
        c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) +
        2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) :=
  (outlier_tolerance_regret k T f _ (fun _ ↦ u)).trans
    (tdmd_static_regret_sqrtT hd hT D f g σ u hB hκ hc_η hg_bound hσ_bound hsubgrad)

/-- Squared stress variation `V_T = ∑_{t < T - 1} ∑_i (σ_{t+1, i} - σ_{t, i})^2`. -/
@[expose] noncomputable def stressVariation {d : ℕ} (σ : ℕ → Fin d → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T - 1), ∑ i : Fin d, (σ (t + 1) i - σ t i) ^ 2

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    ∑ i ∈ s, u i * v i ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  have hsq := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s u v)
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact (le_abs_self _).trans (by simpa [Real.sqrt_sq_eq_abs] using hsq)

/-- Stress-gradient cross-term cancellation: with step size `η = c_η √(log d / T)` (`T ≥ 1`),
multiplying the
stress-gradient cross term by `η` cancels `√T` and yields an explicit `O(√V_T · S_T)` bound
(`≤ c_η √(log d) · κ G √V_T · √(∑ ε_t)`). -/
theorem stress_variation_regret {d : ℕ}
    {T : ℕ} (hT : 1 ≤ T)
    {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (g σ : ℕ → Fin d → ℝ)
    {G κ c_η : ℝ} (hG : 0 ≤ G) (hκ : 0 ≤ κ) (hc_η : 0 ≤ c_η)
    (hg_l2 : ∀ t : ℕ, ∑ i : Fin d, (g t i) ^ 2 ≤ G ^ 2) :
    (c_η * Real.sqrt (Real.log d / (T : ℝ))) *
      (∑ t ∈ Finset.range (T - 1),
        (κ * Real.sqrt (klDrift D t)) *
          (∑ i : Fin d, (σ (t + 1) i - σ t i) * g (t + 1) i)) ≤
      c_η * Real.sqrt (Real.log d) * κ * G * Real.sqrt (stressVariation σ T) *
        Real.sqrt (∑ t ∈ Finset.range (T - 1), klDrift D t) := by
  by_cases hT2 : T ≤ 1
  · have hrange : T - 1 = 0 := by omega
    simp only [hrange, Finset.range_zero, Finset.sum_empty, Real.sqrt_zero, mul_zero, le_rfl]
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkl_nn : ∀ t : ℕ, 0 ≤ klDrift D t := fun _ ↦ ENNReal.toReal_nonneg
    have hvar_nn : 0 ≤ stressVariation σ T :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let a : ℕ → ℝ := fun t ↦
      (κ * Real.sqrt (klDrift D t)) * Real.sqrt (∑ i : Fin d, (σ (t + 1) i - σ t i) ^ 2)
    let b : ℕ → ℝ := fun t ↦ Real.sqrt (∑ i : Fin d, (g (t + 1) i) ^ 2)
    have hstep : ∀ t ∈ Finset.range (T - 1),
        (κ * Real.sqrt (klDrift D t)) * (∑ i : Fin d, (σ (t + 1) i - σ t i) * g (t + 1) i) ≤
          a t * b t := fun t _ ↦
      (mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_mul_sqrt Finset.univ _ _)
        (mul_nonneg hκ (Real.sqrt_nonneg _))).trans_eq (by dsimp [a, b]; ring)
    have ha_sq : (∑ t ∈ Finset.range (T - 1), (a t) ^ 2) ≤
        κ ^ 2 * stressVariation σ T * (∑ t ∈ Finset.range (T - 1), klDrift D t) := by
      rw [show κ ^ 2 * stressVariation σ T * ∑ t ∈ Finset.range (T - 1), klDrift D t =
          ∑ t ∈ Finset.range (T - 1), (κ ^ 2 * ∑ s ∈ Finset.range (T - 1), klDrift D s) *
            ∑ i : Fin d, (σ (t + 1) i - σ t i) ^ 2 by rw [stressVariation, ← Finset.mul_sum]; ring]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      dsimp [a]; rw [mul_pow, mul_pow, Real.sq_sqrt (hkl_nn t),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun s _ ↦ hkl_nn s) ht) (sq_nonneg κ)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
        (by ring)
    have hb_sq : (∑ t ∈ Finset.range (T - 1), (b t) ^ 2) ≤ (T : ℝ) * G ^ 2 := by
      have h1 : ∑ t ∈ Finset.range (T - 1), (b t) ^ 2 ≤ ((T - 1 : ℕ) : ℝ) * G ^ 2 :=
        (Finset.sum_le_sum fun t _ ↦ (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _)).trans_le (hg_l2 (t + 1))).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) (sq_nonneg G))
    have h_a_sqrt : Real.sqrt (∑ t ∈ Finset.range (T - 1), (a t) ^ 2) ≤
        κ * Real.sqrt (stressVariation σ T) * Real.sqrt (∑ t ∈ Finset.range (T - 1), klDrift D t) :=
      (Real.sqrt_le_sqrt ha_sq).trans_eq (by rw [Real.sqrt_mul (mul_nonneg (sq_nonneg κ) hvar_nn),
        Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ])
    have h_b_sqrt : Real.sqrt (∑ t ∈ Finset.range (T - 1), (b t) ^ 2) ≤ G * Real.sqrt (T : ℝ) :=
      (Real.sqrt_le_sqrt hb_sq).trans_eq (by rw [Real.sqrt_mul hT_pos.le, Real.sqrt_sq hG]; ring)
    have hsum_le := (Finset.sum_le_sum hstep).trans ((sum_mul_le_sqrt_mul_sqrt _ a b).trans
      (mul_le_mul h_a_sqrt h_b_sqrt (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))))
    refine (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hc_η (Real.sqrt_nonneg _))).trans_eq ?_
    rw [Real.sqrt_div (Real.log_natCast_nonneg d) (T : ℝ)]
    field_simp [(Real.sqrt_pos.mpr hT_pos).ne']

private lemma tdmd_static_l2_raw {d : ℕ} [NeZero d]
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (g σ : ℕ → Fin d → ℝ) {η : ℝ} (hη : 0 < η)
    (lam : ℕ → ℝ) (hlam : ∀ t, 0 ≤ lam t) {B : ℝ} (hB : 0 ≤ B)
    (hσ_bound : ∀ t i, |σ t i| ≤ B) (u : StdSimplex ℝ (Fin d))
    (hsubgrad : ∀ t : ℕ, f t (tdmdTrajectory (uniformSimplex d) g σ (fun _ ↦ η) lam t) - f t u ≤
      ∑ i : Fin d, g t i *
        ((tdmdTrajectory (uniformSimplex d) g σ (fun _ ↦ η) lam t).weights i - u.weights i))
    (T : ℕ) :
    Optimization.dynamicRegret f (tdmdTrajectory (uniformSimplex d) g σ (fun _ ↦ η) lam)
      (fun _ ↦ u) T ≤
      Real.log d / η +
        (η / 2) * ∑ t ∈ Finset.range T, ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2 +
        2 * B * ∑ t ∈ Finset.range T, lam t := by
  let x := tdmdTrajectory (uniformSimplex d) g σ (fun _ ↦ η) lam
  have hx_pos := tdmdTrajectory_weights_pos (uniformSimplex_weights_pos d) g σ (fun _ ↦ η) lam
  let M : ℕ → ℝ := fun t ↦ Real.sqrt (∑ i : Fin d, (g t i + lam t * σ t i) ^ 2)
  have hstep : ∀ t : ℕ, f t (x t) - f t u ≤
      (discreteKLDiv u.weights (x t).weights - discreteKLDiv u.weights (x (t + 1)).weights) / η +
        (η / 2) * (∑ i : Fin d, (g t i + lam t * σ t i) ^ 2) + 2 * B * lam t := fun t ↦ by
    have hkl := discreteKLDiv_self_tdmdStep_le (x t) (g t) (σ t) η (lam t) (M := M t) fun i ↦
      (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (g t j + lam t * σ t j)) (Finset.mem_univ i)))
    have hthree := tdmdStep_three_point_eq (hx_pos t) (g t) (σ t) hη (lam t) u
    have hMsq : M t ^ 2 = ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1step : ∑ i : Fin d, (g t i + lam t * σ t i) * ((x t).weights i - u.weights i) ≤
        (discreteKLDiv u.weights (x t).weights -
          discreteKLDiv u.weights (x (t + 1)).weights) / η + (η / 2) * M t ^ 2 := by
      rw [show x (t + 1) = tdmdStep (x t) (g t) (σ t) η (lam t) from tdmdTrajectory_succ ..,
        hthree, add_div]
      linarith [(div_le_iff₀ hη).mpr (by nlinarith : discreteKLDiv (x t).weights
        (tdmdStep (x t) (g t) (σ t) η (lam t)).weights ≤ (η / 2) * M t ^ 2 * η)]
    have hl1 : ∑ i : Fin d, |u.weights i - (x t).weights i| ≤ 2 :=
      (Finset.sum_le_sum (g := fun i ↦ u.weights i + (x t).weights i) fun i _ ↦
        abs_le.mpr ⟨by linarith [u.weights_nonneg i, (x t).weights_nonneg i],
          by linarith [u.weights_nonneg i, (x t).weights_nonneg i]⟩).trans_eq
        (by rw [Finset.sum_add_distrib, u.total_of_fintype, (x t).total_of_fintype]; norm_num)
    have hs : ∑ i : Fin d, σ t i * (u.weights i - (x t).weights i) ≤ 2 * B :=
      ((Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hσ_bound t i) (abs_nonneg _))).trans_eq
        (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left hl1 hB).trans_eq (by ring))
    have h_stress : lam t * ∑ i : Fin d, σ t i * (u.weights i - (x t).weights i) ≤ 2 * B * lam t :=
      (mul_le_mul_of_nonneg_left hs (hlam t)).trans_eq (by ring)
    have h_split : ∑ i : Fin d, g t i * ((x t).weights i - u.weights i) =
        (∑ i : Fin d, (g t i + lam t * σ t i) * ((x t).weights i - u.weights i)) +
          lam t * ∑ i : Fin d, σ t i * (u.weights i - (x t).weights i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hMsq] at h1step; exact (hsubgrad t).trans (by dsimp [x] at *; linarith)
  have htele : ∑ t ∈ Finset.range T,
      (discreteKLDiv u.weights (x t).weights - discreteKLDiv u.weights (x (t + 1)).weights) =
      discreteKLDiv u.weights (x 0).weights - discreteKLDiv u.weights (x T).weights := by
    induction T with | zero => simp | succ T ih => rw [Finset.sum_range_succ, ih]; ring
  have hkl_end : 0 ≤ discreteKLDiv u.weights (x T).weights :=
    discreteKLDiv_nonneg u.weights_nonneg (fun i ↦ (x T).weights_nonneg i) u.total_of_fintype
      (x T).total_of_fintype fun i hi ↦ absurd hi (hx_pos T i).ne'
  have hkl_div : (∑ t ∈ Finset.range T,
      (discreteKLDiv u.weights (x t).weights - discreteKLDiv u.weights (x (t + 1)).weights)) / η ≤
      Real.log d / η := div_le_div_of_nonneg_right
    (by rw [htele]; dsimp [x]; linarith [discreteKLDiv_uniform_le_log u]) hη.le
  rw [Optimization.dynamicRegret_def]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum; linarith

/-- Static-comparator TD-MD regret bound incorporating `stressVariation σ T`: applying
`discreteKLDiv_self_tdmdStep_le` with `ℓ₂` bound `M_t = √(∑_i (g_{t, i} + λ_t σ_{t, i})^2)` and
`stress_variation_regret` gives the explicit regret bound with halved `(G^2, κ^2 B^2)` quadratic
coefficients and explicit `O(√V_T √(∑ ε_t))` stress-variation term. -/
theorem tdmd_static_regret_with_stress_variation {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T : ℕ} (hT : 1 ≤ T) {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (g σ : ℕ → Fin d → ℝ) (u : StdSimplex ℝ (Fin d))
    {G B κ c_η : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc_η : 0 < c_η)
    (hg_l2 : ∀ t : ℕ, ∑ i : Fin d, (g t i) ^ 2 ≤ G ^ 2)
    (hσ_l2 : ∀ t : ℕ, ∑ i : Fin d, (σ t i) ^ 2 ≤ B ^ 2)
    (hsubgrad : ∀ t : ℕ, f t (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))) t) - f t u ≤
      ∑ i : Fin d, g t i * ((tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))) t).weights i -
        u.weights i)) :
    Optimization.dynamicRegret f (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1)))) (fun _ ↦ u) T ≤
      (1 / c_η + c_η * G ^ 2 / 2) * Real.sqrt ((T : ℝ) * Real.log d) +
        (c_η / 2) * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) +
        (2 * κ * B + c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ * B * G) *
          (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) +
        c_η * Real.sqrt (Real.log d) * κ * G * Real.sqrt (stressVariation σ T) *
          Real.sqrt (∑ t ∈ Finset.range (T - 1), klDrift D t) := by
  obtain ⟨hlog, _, hη⟩ := eta_sqrtT_pos hd hT hc_η
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  let η : ℝ := c_η * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ))
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  have hlam : ∀ t, 0 ≤ lam t := fun t ↦ by
    dsimp [lam]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (Real.sqrt_nonneg _)]
  have hσ_bound : ∀ t i, |σ t i| ≤ B := fun t i ↦ (Real.sqrt_sq_eq_abs _).symm.trans_le
    ((Real.sqrt_le_sqrt ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ t j))
      (Finset.mem_univ i)).trans (hσ_l2 t))).trans_eq (Real.sqrt_sq hB))
  have hraw := tdmd_static_l2_raw f g σ hη lam hlam hB hσ_bound u hsubgrad (m + 1)
  have hM_expand : (η / 2) * ∑ t ∈ Finset.range (m + 1), ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2 =
      (η / 2) * (∑ t ∈ Finset.range (m + 1), ∑ i : Fin d, (g t i) ^ 2) +
        (η / 2) * (∑ s ∈ Finset.range m, (lam (s + 1)) ^ 2 * ∑ i : Fin d, (σ (s + 1) i) ^ 2) +
        η * (∑ s ∈ Finset.range m, (κ * Real.sqrt (klDrift D s)) *
          (∑ i : Fin d, (σ (s + 1) i - σ s i) * g (s + 1) i)) +
        η * (∑ s ∈ Finset.range m,
          (κ * Real.sqrt (klDrift D s)) * (∑ i : Fin d, σ s i * g (s + 1) i)) := by
    rw [Finset.sum_range_succ' (fun t ↦ ∑ i : Fin d, (g t i + lam t * σ t i) ^ 2),
      Finset.sum_range_succ' (fun t ↦ ∑ i : Fin d, (g t i) ^ 2)]
    simp only [lam, ↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.succ_sub_one]
    simp_rw [show ∀ s : ℕ, ∑ i : Fin d, (g (s + 1) i + κ * Real.sqrt (klDrift D s) *
        σ (s + 1) i) ^ 2 = (∑ i : Fin d, (g (s + 1) i) ^ 2) + (κ * Real.sqrt (klDrift D s)) ^ 2 *
        (∑ i : Fin d, (σ (s + 1) i) ^ 2) + 2 * ((κ * Real.sqrt (klDrift D s)) *
        ∑ i : Fin d, (σ (s + 1) i - σ s i) * g (s + 1) i) + 2 * ((κ * Real.sqrt (klDrift D s)) *
        ∑ i : Fin d, σ s i * g (s + 1) i) from fun s ↦ by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hg_tot : (η / 2) * (∑ t ∈ Finset.range (m + 1), ∑ i : Fin d, (g t i) ^ 2) ≤
      (η / 2) * ((m + 1 : ℕ) : ℝ) * G ^ 2 := by
    have hsum : ∑ t ∈ Finset.range (m + 1), ∑ i : Fin d, (g t i) ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * G ^ 2 :=
      (Finset.sum_le_sum fun t _ ↦ hg_l2 t).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ η / 2)).trans_eq (by ring)
  have hkl_eta_bal : Real.log d / η + (η / 2) * ((m + 1 : ℕ) : ℝ) * G ^ 2 =
      (1 / c_η + c_η * G ^ 2 / 2) * Real.sqrt (((m + 1 : ℕ) : ℝ) * Real.log d) := by
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    dsimp [η]; rw [Real.sqrt_div hlog.le, Real.sqrt_mul hm1.le]
    field_simp [hc_η.ne', (Real.sqrt_pos.mpr hm1).ne', (Real.sqrt_pos.mpr hlog).ne']
    rw [Real.sq_sqrt hm1.le, Real.sq_sqrt hlog.le]; ring
  have hσ_tot : (η / 2) * (∑ s ∈ Finset.range m,
        (lam (s + 1)) ^ 2 * ∑ i : Fin d, (σ (s + 1) i) ^ 2) ≤
      (c_η / 2) * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ)) * κ ^ 2 * B ^ 2 *
        (∑ s ∈ Finset.range m, klDrift D s) := by
    rw [show (c_η / 2) * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ)) * κ ^ 2 * B ^ 2 *
        (∑ s ∈ Finset.range m, klDrift D s) = (η / 2) * ∑ s ∈ Finset.range m,
          (κ ^ 2 * B ^ 2) * klDrift D s by dsimp [η]; rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    rw [show (lam (s + 1)) ^ 2 = κ ^ 2 * klDrift D s by
      simp [lam, mul_pow, Real.sq_sqrt (klDrift_nonneg D s)]]
    exact (mul_le_mul_of_nonneg_left (hσ_l2 (s + 1))
      (mul_nonneg (sq_nonneg κ) (klDrift_nonneg D s))).trans_eq (by ring)
  have hcross_tot := stress_variation_regret (by omega : 1 ≤ m + 1) D g σ hG hκ hc_η.le hg_l2
  have hlag_tot : η * (∑ s ∈ Finset.range m, (κ * Real.sqrt (klDrift D s)) *
        (∑ i : Fin d, σ s i * g (s + 1) i)) ≤
      c_η * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ)) * κ * B * G *
        (∑ s ∈ Finset.range m, Real.sqrt (klDrift D s)) := by
    rw [show c_η * Real.sqrt (Real.log d / ((m + 1 : ℕ) : ℝ)) * κ * B * G *
        (∑ s ∈ Finset.range m, Real.sqrt (klDrift D s)) = η * ∑ s ∈ Finset.range m,
          (κ * B * G) * Real.sqrt (klDrift D s) by dsimp [η]; rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hη.le
    have hbd : ∑ i : Fin d, σ s i * g (s + 1) i ≤ B * G :=
      (sum_mul_le_sqrt_mul_sqrt Finset.univ (σ s) (g (s + 1))).trans (mul_le_mul
        ((Real.sqrt_le_sqrt (hσ_l2 s)).trans_eq (Real.sqrt_sq hB))
        ((Real.sqrt_le_sqrt (hg_l2 (s + 1))).trans_eq (Real.sqrt_sq hG)) (Real.sqrt_nonneg _) hB)
    exact (mul_le_mul_of_nonneg_left hbd (mul_nonneg hκ (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hstress_2B : 2 * B * ∑ t ∈ Finset.range (m + 1), lam t =
      2 * κ * B * ∑ t ∈ Finset.range m, Real.sqrt (klDrift D t) := by
    have h := sum_lam_klDrift_eq D κ (by omega : 1 ≤ m + 1)
    simp only [Nat.succ_sub_one] at h; rw [show ∑ t ∈ Finset.range (m + 1), lam t = _ from h]; ring
  simp only [Nat.succ_sub_one] at hcross_tot ⊢; linarith

end Papers.arxiv_2510_15222
