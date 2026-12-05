module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Yu, Shane G. Henderson, Raghu Pasupathy,
   "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces",
   arXiv:2507.09808 (v1), https://arxiv.org/abs/2507.09808. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09808.Differentiability
public import Papers.arxiv_2507_09808.FrankWolfe
public import Papers.arxiv_2507_09808.ManhattanNorm
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# End-to-End OHCA Frank-Wolfe Convergence and Joint Trajectory Existence

Formalizes the end-to-end instantiation of deterministic Frank-Wolfe (Theorem 1) and
fully-corrective Frank-Wolfe (Lemma 1 and Theorem 2) directly on `ohcaObjective`, establishes
joint trajectory existence (`exists_isDFWSequence_ohcaObjective`,
`exists_isFcFWSequence_ohcaObjective`) via weak* compactness of `measureConvexHull` of finite
atom sets, and combines attainment with grid localization for `P(L₁)`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ohcaObjective_dFW_suboptimality_le`, `ohcaObjective_dFW_suboptimality_le_univ`: Theorem 1
  (`O(1 / k)` suboptimality bound) instantiated on `ohcaObjective` for both `(P)` and `(P₀)`.
- `ohcaObjective_fcFW_sufficient_decrease`, `ohcaObjective_fcFW_tendsto_objective`,
  `ohcaObjective_fcFW_tendsto_influence_zero`, `ohcaObjective_fcFW_min_abs_influence_le`,
  `ohcaObjective_fcFW_inf'_abs_influence_le`, `ohcaObjective_fcFW_exists_abs_influence_lt`,
  `ohcaObjective_fcFW_suboptimality_le`: Lemma 1 and Theorem 2 instantiated on `ohcaObjective`.
- `exists_isMinOn_influenceFunction_closedConvexHull`, `exists_isDFWSequence_ohcaObjective`,
  `exists_isMinOn_ohcaObjective_measureConvexHull`, `exists_isFcFWSequence_ohcaObjective`:
  joint non-vacuity and existence of `dFW` and `fc-FW` trajectories on compact nonempty `S`.
- `exists_optimal_ohcaL1Objective_support_subset_gridVertices`: joint existence and grid support
  localization for discrete problem `P(L₁)`.

## Source correspondence

- Section 3.2, Section 4, Section 6.1, and Appendix B: end-to-end OHCA convergence and
  trajectory existence.
- Section 7:
  `exists_optimal_ohcaL1Objective_support_subset_gridVertices`.

## Formalization Notes

- End-to-end OHCA instantiations of Theorem 1 and Theorem 2 carry the sharp `1 / b` scaling factor
  and `O(1 / √k)` / `ℓ²` convergence guarantees documented in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2507_09808

/-! ### End-to-End OHCA Frank-Wolfe Convergence Bounds -/

/-- Theorem 1 instantiated on `ohcaObjective S η β` over `(P)`:
when `0 < b` and `η.real S ≤ 1`, any `dFW` sequence satisfies the `O(1 / k)` suboptimality bound
with `L = 2 * b + 1`. -/
theorem ohcaObjective_dFW_suboptimality_le (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hdfw : IsDFWSequence (closedConvexHull S) b (ohcaObjective S η β) μ x_star)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures (closedConvexHull S) b)
    {k : ℕ} (hk : 1 ≤ k) :
    ohcaObjective S η β (μ k) - ohcaObjective S η β μ_opt ≤
      2 * (2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2 / (b * ((k : ℝ) + 2)) :=
  dFW_suboptimality_le_of_isSmoothFunctional hb (by positivity)
    (hasVonMisesDeriv_ohcaObjective (closedConvexHull S) S b η β)
    (ohcaObjective_isConvexOnMeasures S b η β)
    (ohcaObjective_isSmoothFunctional S hb η hηS β) hdfw hopt hk

/-- Probability-measure specialization of `ohcaObjective_dFW_suboptimality_le` covering `(P₀)`
competitors `ν ∈ fixedMassMeasures univ b` when `S.Nonempty`. -/
theorem ohcaObjective_dFW_suboptimality_le_univ {S : Set Plane2} (hSne : S.Nonempty)
    {b : ℝ} (hb : 0 < b) (η : Measure Plane2) [IsProbabilityMeasure η] (β : DeathFunction)
    {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hdfw : IsDFWSequence (closedConvexHull S) b (ohcaObjective S η β) μ x_star)
    {k : ℕ} (hk : 1 ≤ k) :
    ohcaObjective S η β (μ k) -
        sInf (ohcaObjective S η β '' fixedMassMeasures (univ : Set Plane2) b) ≤
      2 * (2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2 / (b * ((k : ℝ) + 2)) := by
  have hηS : η.real S ≤ 1 :=
    (measureReal_mono (μ := η) (subset_univ S)).trans_eq probReal_univ
  rw [sInf_ohcaObjective_fixedMassMeasures_eq hSne hb.le η β, sub_le_comm]
  have hne : (ohcaObjective S η β '' fixedMassMeasures (closedConvexHull S) b).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hSne
    exact ⟨ohcaObjective S η β (scaledDirac b y₀), scaledDirac b y₀,
      scaledDirac_mem_fixedMassMeasures hb.le (subset_closedConvexHull S hy₀), rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨μ_opt, hopt, rfl⟩
  exact sub_le_comm.mp (ohcaObjective_dFW_suboptimality_le S hb η hηS β hdfw hopt hk)

/-- Lemma 1 instantiated on `ohcaObjective S η β`:
when `0 < b`, `η.real S ≤ 1`, and `μ k ∈ measureConvexHull (A k)`, every fc-FW step achieves
sufficient decrease with `L = 2 * b + 1`. -/
theorem ohcaObjective_fcFW_sufficient_decrease (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (htraj : IsFcFWTrajectory (closedConvexHull S) b (ohcaObjective S η β) A μ x_star)
    {k : ℕ} (hμ_hull : μ k ∈ measureConvexHull (A k))
    (hnonpos : influenceFunction (ohcaObjective S η β) b (μ k) (x_star k) ≤ 0) :
    ohcaObjective S η β (μ (k + 1)) - ohcaObjective S η β (μ k) ≤
      - min ((b / (2 * (2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2)) *
          (influenceFunction (ohcaObjective S η β) b (μ k) (x_star k)) ^ 2)
        ((2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2 / (2 * b)) :=
  fcFW_trajectory_sufficient_decrease hb (ohcaObjective_isLSmooth S hb.le η hηS β) htraj
    hμ_hull hnonpos

/-- Theorem 2 part 1 instantiated on `ohcaObjective S η β`:
objective values along any fc-FW sequence decrease monotonically for `k ≥ 1` and converge. -/
theorem ohcaObjective_fcFW_tendsto_objective (S : Set Plane2) {b : ℝ} (hb : 0 ≤ b)
    (η : Measure Plane2) (β : DeathFunction)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence (closedConvexHull S) b (ohcaObjective S η β) A μ x_star) :
    Antitone (fun k ↦ ohcaObjective S η β (μ (k + 1))) ∧
      Tendsto (fun k ↦ ohcaObjective S η β (μ k)) atTop
        (𝓝 (⨅ k, ohcaObjective S η β (μ (k + 1)))) :=
  fcFW_tendsto_objective hb hfc (fun ν _ ↦ ohcaObjective_nonneg S η β ν)

/-- Theorem 2 part 2 instantiated on `ohcaObjective S η β`:
the influence values `h_{μ_k}(x_star k)` converge to `0` as `k → ∞`. -/
theorem ohcaObjective_fcFW_tendsto_influence_zero (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence (closedConvexHull S) b (ohcaObjective S η β) A μ x_star) :
    Tendsto
      (fun k ↦ influenceFunction (ohcaObjective S η β) b (μ k) (x_star k)) atTop (𝓝 0) :=
  fcFW_tendsto_influence_zero hb (ohcaObjective_isLSmooth S hb.le η hηS β) hfc
    (fun ν _ ↦ ohcaObjective_nonneg S η β ν)

/-- Theorem 2 `O(1 / √k)` minimum-influence bound on `ohcaObjective S η β`. -/
theorem ohcaObjective_fcFW_min_abs_influence_le (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence (closedConvexHull S) b (ohcaObjective S η β) A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      J_lb ≤ ohcaObjective S η β ν)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ i ∈ Finset.Icc 1 k,
      |influenceFunction (ohcaObjective S η β) b (μ i) (x_star i)| ≤
        Real.sqrt (2 * (2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2 *
          (ohcaObjective S η β (μ 1) - J_lb) / (b * (k : ℝ))) :=
  fcFW_min_abs_influence_le hb (ohcaObjective_isLSmooth S hb.le η hηS β) hfc hlb hk

/-- `Finset.inf'` `O(1 / √n)` minimum-influence bound on `ohcaObjective S η β`. -/
theorem ohcaObjective_fcFW_inf'_abs_influence_le (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence (closedConvexHull S) b (ohcaObjective S η β) A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      J_lb ≤ ohcaObjective S η β ν)
    {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ |influenceFunction (ohcaObjective S η β) b (μ k) (x_star k)|) ≤
      (1 / Real.sqrt (n : ℝ)) *
        Real.sqrt ((2 * (2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2 / b) *
          (ohcaObjective S η β (μ 1) - J_lb)) :=
  fcFW_inf'_abs_influence_le hb (ohcaObjective_isLSmooth S hb.le η hηS β) hfc hlb hn

/-- Entry into the quadratic regime `|h_{μ_{k₀}}(x_star k₀)| < (2 b + 1) R² / b` for
`ohcaObjective S η β` when `S.Nontrivial` (so `tvDiam (closedConvexHull S) b = b > 0`). -/
theorem ohcaObjective_fcFW_exists_abs_influence_lt {S : Set Plane2} (hSnt : S.Nontrivial)
    {b : ℝ} (hb : 0 < b) (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1)
    (β : DeathFunction) {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2}
    {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence (closedConvexHull S) b (ohcaObjective S η β) A μ x_star)
    {J_lb : ℝ} (hlb : ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
      J_lb ≤ ohcaObjective S η β ν) :
    ∃ k₀ > 0, |influenceFunction (ohcaObjective S η β) b (μ k₀) (x_star k₀)| <
      (2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2 / b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hSnt
  have hR_pos : 0 < tvDiam (closedConvexHull S) b := by
    rw [tvDiam_eq_of_nontrivial hb.le (subset_closedConvexHull S hx)
      (subset_closedConvexHull S hy) hxy]
    exact hb
  exact fcFW_exists_abs_influence_lt hb (by positivity) hR_pos
    (ohcaObjective_isLSmooth S hb.le η hηS β) hfc hlb

/-- `O(1 / k)` objective convergence rate for `fc-FW` on `ohcaObjective S η β` when global
influence minimizers are chosen at each step. -/
theorem ohcaObjective_fcFW_suboptimality_le (S : Set Plane2) {b : ℝ} (hb : 0 < b)
    (η : Measure Plane2) [IsFiniteMeasure η] (hηS : η.real S ≤ 1) (β : DeathFunction)
    {A : ℕ → Set (Measure Plane2)} {μ : ℕ → Measure Plane2} {x_star : ℕ → Plane2}
    (hfc : IsFcFWSequence (closedConvexHull S) b (ohcaObjective S η β) A μ x_star)
    (hmin_global : ∀ k : ℕ, ∀ x ∈ closedConvexHull S,
      influenceFunction (ohcaObjective S η β) b (μ k) (x_star k) ≤
        influenceFunction (ohcaObjective S η β) b (μ k) x)
    {μ_opt : Measure Plane2} (hopt : μ_opt ∈ fixedMassMeasures (closedConvexHull S) b)
    {k : ℕ} (hk : 1 ≤ k) :
    ohcaObjective S η β (μ k) - ohcaObjective S η β μ_opt ≤
      2 * (2 * b + 1) * (tvDiam (closedConvexHull S) b) ^ 2 / (b * ((k : ℝ) + 2)) :=
  fcFW_suboptimality_le_of_isSmoothFunctional hb (by positivity)
    (hasVonMisesDeriv_ohcaObjective (closedConvexHull S) S b η β)
    (ohcaObjective_isConvexOnMeasures S b η β)
    (ohcaObjective_isSmoothFunctional S hb η hηS β) hfc hmin_global hopt hk

/-! ### Joint Trajectory Existence and Non-Vacuity for `dFW`, `fc-FW`, and `P(L₁)` -/

/-- Attainment of a global influence minimizer over `closedConvexHull S` for compact nonempty
`S`. -/
theorem exists_isMinOn_influenceFunction_closedConvexHull {S : Set Plane2} (hSne : S.Nonempty)
    (hScmp : IsCompact S) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) (μ : Measure Plane2) [IsFiniteMeasure μ] :
    ∃ x_star ∈ closedConvexHull S, ∀ x ∈ closedConvexHull S,
      influenceFunction (ohcaObjective S η β) b μ x_star ≤
        influenceFunction (ohcaObjective S η β) b μ x := by
  have hC_ne : (closedConvexHull S).Nonempty := closedConvexHull_nonempty hSne
  have hC_cmp : IsCompact (closedConvexHull S) := isCompact_closedConvexHull hScmp
  obtain ⟨x_star, hx_mem, hmin⟩ := hC_cmp.exists_isMinOn hC_ne
    (continuous_influenceFunction_ohcaObjective S η β hb μ).continuousOn
  exact ⟨x_star, hx_mem, fun _ hx ↦ hmin hx⟩

/-- Joint non-vacuity for deterministic Frank-Wolfe on `ohcaObjective S η β`: for any compact
nonempty `S ⊆ ℝ²`, `0 < b`, and initial measure `μ₀ ∈ fixedMassMeasures (closedConvexHull S) b`,
there exists a genuine `IsDFWSequence` starting at `μ₀`. -/
theorem exists_isDFWSequence_ohcaObjective {S : Set Plane2} (hSne : S.Nonempty)
    (hScmp : IsCompact S) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {b : ℝ} (hb : 0 < b) {μ₀ : Measure Plane2}
    (hμ₀ : μ₀ ∈ fixedMassMeasures (closedConvexHull S) b) :
    ∃ (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2),
      μ 0 = μ₀ ∧ IsDFWSequence (closedConvexHull S) b (ohcaObjective S η β) μ x_star := by
  let chooseMin : {ν : Measure Plane2 // IsFiniteMeasure ν} → Plane2 := fun ν ↦
    let _ : IsFiniteMeasure ν.1 := ν.2
    (exists_isMinOn_influenceFunction_closedConvexHull hSne hScmp η β hb.le ν.1).choose
  have hchooseMin : ∀ ν : {ν : Measure Plane2 // IsFiniteMeasure ν},
      chooseMin ν ∈ closedConvexHull S ∧ ∀ x ∈ closedConvexHull S,
        influenceFunction (ohcaObjective S η β) b ν.1 (chooseMin ν) ≤
          influenceFunction (ohcaObjective S η β) b ν.1 x := fun ν ↦
    let _ : IsFiniteMeasure ν.1 := ν.2
    (exists_isMinOn_influenceFunction_closedConvexHull hSne hScmp η β hb.le ν.1).choose_spec
  let step : {ν : Measure Plane2 // ν ∈ fixedMassMeasures (closedConvexHull S) b} → ℕ →
      {ν : Measure Plane2 // ν ∈ fixedMassMeasures (closedConvexHull S) b} :=
    fun ν k ↦
      let xk := chooseMin ⟨ν.1, ν.2.1⟩
      ⟨convexCombMeasure (2 / ((k : ℝ) + 2)) ν.1 (scaledDirac b xk),
        convexCombMeasure_mem_fixedMassMeasures ν.2
          (scaledDirac_mem_fixedMassMeasures hb.le (hchooseMin ⟨ν.1, ν.2.1⟩).1)
          ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩
  let state : ℕ → {ν : Measure Plane2 // ν ∈ fixedMassMeasures (closedConvexHull S) b} :=
    Nat.rec ⟨μ₀, hμ₀⟩ (fun k νk ↦ step νk k)
  let μ : ℕ → Measure Plane2 := fun k ↦ (state k).1
  let x_star : ℕ → Plane2 := fun k ↦ chooseMin ⟨μ k, (state k).2.1⟩
  refine ⟨μ, x_star, rfl, (state 0).2, fun k ↦ ?_⟩
  refine ⟨(hchooseMin ⟨μ k, (state k).2.1⟩).1, (hchooseMin ⟨μ k, (state k).2.1⟩).2, rfl⟩

private lemma finiteMeasure_finset_sum_mem {m : ℕ} (ν : Fin m → Measure Plane2)
    [∀ i, IsFiniteMeasure (ν i)] (w : Fin m → ℝ) :
    IsFiniteMeasure (∑ i : Fin m, ENNReal.ofReal (w i) • ν i) := by
  refine ⟨?_⟩
  have hsum_apply : ∀ s : Finset (Fin m),
      (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) univ =
        ∑ i ∈ s, ENNReal.ofReal (w i) * ν i univ := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]; rfl
  rw [hsum_apply Finset.univ]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma integral_finset_sum_smul_measure {m : ℕ} (ν : Fin m → Measure Plane2)
    [∀ i, IsFiniteMeasure (ν i)] {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : BoundedContinuousFunction Plane2 ℝ) :
    ∫ x, f x ∂(∑ i : Fin m, ENNReal.ofReal (w i) • ν i) =
      ∑ i : Fin m, w i * ∫ x, f x ∂(ν i) := by
  have hint : ∀ s : Finset (Fin m),
      Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) ∧
      ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • ν i) =
        ∑ i ∈ s, w i * ∫ x, f x ∂(ν i) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have ha_int : Integrable f (ENNReal.ofReal (w a) • ν a) :=
        (f.integrable (ν a)).smul_measure ENNReal.ofReal_ne_top
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨ha_int.add_measure ih.1, ?_⟩
      rw [integral_add_measure ha_int ih.1, integral_smul_measure, ih.2, smul_eq_mul,
        ENNReal.toReal_ofReal (hw a)]
  exact (hint Finset.univ).2

private lemma continuous_sum_finset_local {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def simplexSet (m : ℕ) : Set (Fin m → ℝ) :=
  {w : Fin m → ℝ | (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, w i = 1}

private lemma isCompact_simplexSet (m : ℕ) : IsCompact (simplexSet m) := by
  have hbox : IsCompact {w : Fin m → ℝ | ∀ i, w i ∈ Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hcl : IsClosed {w : Fin m → ℝ | ∑ i : Fin m, w i = 1} :=
    isClosed_eq
      (continuous_sum_finset_local Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  exact hbox.inter_right hcl

private noncomputable def measureMix {m : ℕ} (ν : Fin m → Measure Plane2)
    [∀ i, IsFiniteMeasure (ν i)] (p : simplexSet m) : FiniteMeasure Plane2 :=
  ⟨∑ i : Fin m, ENNReal.ofReal (p.1 i) • ν i, finiteMeasure_finset_sum_mem ν p.1⟩

private lemma continuous_simplexSet_measureMix {m : ℕ} (ν : Fin m → Measure Plane2)
    [∀ i, IsFiniteMeasure (ν i)] :
    Continuous (measureMix ν) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  change Tendsto (measureMix ν) (𝓝 p₀) (𝓝 (measureMix ν p₀))
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hid : ∀ p : simplexSet m,
      ∫ x, f x ∂(measureMix ν p : Measure Plane2) =
        ∑ i : Fin m, p.1 i * ∫ x, f x ∂(ν i) := fun p ↦
    integral_finset_sum_smul_measure ν (fun i ↦ (p.2.1 i).1) f
  simp_rw [hid]
  have hcont : Continuous (fun q : simplexSet m ↦
      ∑ i : Fin m, q.1 i * ∫ x, f x ∂(ν i)) :=
    continuous_sum_finset_local Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
  exact hcont.continuousAt.tendsto

private lemma measureConvexHull_range_eq_image_simplexSet {m : ℕ}
    (ν : Fin m → Measure Plane2) :
    measureConvexHull (Set.range ν) =
      (fun p : simplexSet m ↦ ∑ i : Fin m, ENNReal.ofReal (p.1 i) • ν i) '' univ := by
  ext μ
  constructor
  · intro hμ
    rw [mem_measureConvexHull_range_iff ν] at hμ
    rcases hμ with ⟨w, hw0, hw1, rfl⟩
    have hw_le : ∀ i, w i ≤ 1 := fun i ↦ by
      have hsingle : w i ≤ ∑ j : Fin m, w j :=
        Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i)
      linarith
    have hp : w ∈ simplexSet m := ⟨fun i ↦ ⟨hw0 i, hw_le i⟩, hw1⟩
    exact ⟨⟨w, hp⟩, mem_univ _, rfl⟩
  · rintro ⟨p, -, rfl⟩
    rw [mem_measureConvexHull_range_iff ν]
    exact ⟨p.1, fun i ↦ (p.2.1 i).1, p.2.2, rfl⟩

/-- Attainment of a minimizer of `ohcaObjective S η β` over `measureConvexHull A` for every
finite nonempty set `A ⊆ fixedMassMeasures (closedConvexHull S) b`. -/
theorem exists_isMinOn_ohcaObjective_measureConvexHull (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} {A : Set (Measure Plane2)}
    (hAfin : A.Finite) (hAne : A.Nonempty)
    (hA_feas : ∀ ν ∈ A, ν ∈ fixedMassMeasures (closedConvexHull S) b) :
    ∃ μ_star ∈ measureConvexHull A, ∀ ν ∈ measureConvexHull A,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν := by
  classical
  let s : Finset (Measure Plane2) := hAfin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨a, hAfin.mem_toFinset.mpr ha⟩
  let m : ℕ := s.card
  have hm : 0 < m := Finset.card_pos.mpr hs_ne
  let e := s.equivFin
  let νf : Fin m → Measure Plane2 := fun i ↦ (e.symm i).1
  have hν_fin : ∀ i : Fin m, IsFiniteMeasure (νf i) := fun i ↦
    (hA_feas _ (hAfin.mem_toFinset.mp (e.symm i).2)).1
  have hrange : Set.range νf = A := by
    ext μ
    simp only [mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact hAfin.mem_toFinset.mp (e.symm i).2
    · intro hμ
      let x : s := ⟨μ, hAfin.mem_toFinset.mpr hμ⟩
      refine ⟨e x, ?_⟩
      change (e.symm (e x)).1 = μ
      rw [Equiv.symm_apply_apply]
  let mix : simplexSet m → FiniteMeasure Plane2 := measureMix νf
  have hmix_cont : Continuous mix := continuous_simplexSet_measureMix νf
  let K : Set (FiniteMeasure Plane2) := mix '' (univ : Set (simplexSet m))
  have hK_cmp : IsCompact K := by
    have : CompactSpace (simplexSet m) := isCompact_iff_compactSpace.mp (isCompact_simplexSet m)
    exact isCompact_univ.image hmix_cont
  have hK_ne : K.Nonempty := by
    let p0 : Fin m → ℝ := fun i ↦ if i = ⟨0, hm⟩ then 1 else 0
    have hp0 : p0 ∈ simplexSet m := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = ⟨0, hm⟩ <;> simp [p0, hi]
      · simp [p0]
    exact ⟨mix ⟨p0, hp0⟩, ⟨⟨p0, hp0⟩, mem_univ _, rfl⟩⟩
  have hlsc := (lowerSemicontinuous_ohcaObjective S η β).lowerSemicontinuousOn K
  obtain ⟨μ_star, hμ_mem, hμ_min⟩ := hlsc.exists_isMinOn hK_ne hK_cmp
  have hhull_eq : measureConvexHull A =
      (fun μ : FiniteMeasure Plane2 ↦ (μ : Measure Plane2)) '' K := by
    rw [← hrange, measureConvexHull_range_eq_image_simplexSet νf]
    ext μ
    simp only [mem_image, mem_univ, true_and, K]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨mix p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨mf, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩
  have hμ_hull : (μ_star : Measure Plane2) ∈ measureConvexHull A :=
    hhull_eq ▸ ⟨μ_star, hμ_mem, rfl⟩
  refine ⟨μ_star, hμ_hull, fun ν hν ↦ ?_⟩
  rw [hhull_eq] at hν
  rcases hν with ⟨νf', hνf'_mem, rfl⟩
  exact hμ_min hνf'_mem

/-- Joint non-vacuity for fully-corrective Frank-Wolfe (`IsFcFWSequence` / Algorithm 1) on
`ohcaObjective S η β`: for any compact nonempty `S ⊆ ℝ²`, `0 ≤ b`, and initial measure
`μ₀ ∈ fixedMassMeasures (closedConvexHull S) b`, there exist `A`, `μ`, `x_star` forming a genuine
`IsFcFWSequence` starting at `μ₀` with `A 0 = {μ₀}` and global influence minimizers `x_star k`
at every step. -/
theorem exists_isFcFWSequence_ohcaObjective {S : Set Plane2} (hSne : S.Nonempty)
    (hScmp : IsCompact S) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) {μ₀ : Measure Plane2}
    (hμ₀ : μ₀ ∈ fixedMassMeasures (closedConvexHull S) b) :
    ∃ (A : ℕ → Set (Measure Plane2)) (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2),
      A 0 = {μ₀} ∧ μ 0 = μ₀ ∧
        IsFcFWSequence (closedConvexHull S) b (ohcaObjective S η β) A μ x_star ∧
        ∀ k x, x ∈ closedConvexHull S →
          influenceFunction (ohcaObjective S η β) b (μ k) (x_star k) ≤
            influenceFunction (ohcaObjective S η β) b (μ k) x := by
  classical
  let pickX : {ν : Measure Plane2 // IsFiniteMeasure ν} → Plane2 := fun ν ↦
    let _ : IsFiniteMeasure ν.1 := ν.2
    (exists_isMinOn_influenceFunction_closedConvexHull hSne hScmp η β hb ν.1).choose
  have hpickX : ∀ ν : {ν : Measure Plane2 // IsFiniteMeasure ν},
      pickX ν ∈ closedConvexHull S ∧ ∀ x ∈ closedConvexHull S,
        influenceFunction (ohcaObjective S η β) b ν.1 (pickX ν) ≤
          influenceFunction (ohcaObjective S η β) b ν.1 x := fun ν ↦
    let _ : IsFiniteMeasure ν.1 := ν.2
    (exists_isMinOn_influenceFunction_closedConvexHull hSne hScmp η β hb ν.1).choose_spec
  let stepArg : Type :=
    {p : Set (Measure Plane2) × Measure Plane2 //
      p.1.Finite ∧ p.1.Nonempty ∧
        (∀ ν ∈ p.1, ν ∈ fixedMassMeasures (closedConvexHull S) b) ∧
        p.2 ∈ fixedMassMeasures (closedConvexHull S) b}
  have pickNext : ∀ (p : stepArg), ∃ μ_next : Measure Plane2,
      let xk := pickX ⟨p.1.2, p.2.2.2.2.1⟩
      let A_next := insert (scaledDirac b xk) p.1.1
      μ_next ∈ measureConvexHull A_next ∧
        ∀ ν ∈ measureConvexHull A_next,
          ohcaObjective S η β μ_next ≤ ohcaObjective S η β ν := by
    intro ⟨⟨Ak, μk⟩, hAfin, _, hA_feas, hμk_feas⟩
    let xk := pickX ⟨μk, hμk_feas.1⟩
    have hx_mem : xk ∈ closedConvexHull S := (hpickX ⟨μk, hμk_feas.1⟩).1
    have hdir_mem : scaledDirac b xk ∈ fixedMassMeasures (closedConvexHull S) b :=
      scaledDirac_mem_fixedMassMeasures hb hx_mem
    refine exists_isMinOn_ohcaObjective_measureConvexHull (b := b) S η β (hAfin.insert _)
      (insert_nonempty _ _) fun ν hν ↦ ?_
    rcases mem_insert_iff.mp hν with rfl | hνA
    · exact hdir_mem
    · exact hA_feas ν hνA
  choose pickMu hpickMu using pickNext
  let step : stepArg → stepArg := fun p ↦
    let xk := pickX ⟨p.1.2, p.2.2.2.2.1⟩
    let A_next := insert (scaledDirac b xk) p.1.1
    let μ_next := pickMu p
    have hx_mem : xk ∈ closedConvexHull S := (hpickX ⟨p.1.2, p.2.2.2.2.1⟩).1
    have hdir_mem : scaledDirac b xk ∈ fixedMassMeasures (closedConvexHull S) b :=
      scaledDirac_mem_fixedMassMeasures hb hx_mem
    have hA_feas' : ∀ ν ∈ A_next, ν ∈ fixedMassMeasures (closedConvexHull S) b := fun ν hν ↦
      (mem_insert_iff.mp hν).elim (fun h ↦ h ▸ hdir_mem) (p.2.2.2.1 ν)
    have hμ_next_mem : μ_next ∈ fixedMassMeasures (closedConvexHull S) b :=
      mem_fixedMassMeasures_of_mem_measureConvexHull hA_feas' (hpickMu p).1
    ⟨(A_next, μ_next), p.2.1.insert _, insert_nonempty _ _, hA_feas', hμ_next_mem⟩
  let init : stepArg :=
    ⟨({μ₀}, μ₀), finite_singleton μ₀, singleton_nonempty μ₀,
      fun ν hν ↦ (mem_singleton_iff.mp hν) ▸ hμ₀, hμ₀⟩
  let seq : ℕ → stepArg := Nat.rec init (fun _ p ↦ step p)
  let A : ℕ → Set (Measure Plane2) := fun k ↦ (seq k).1.1
  let μ : ℕ → Measure Plane2 := fun k ↦ (seq k).1.2
  let x_star : ℕ → Plane2 := fun k ↦ pickX ⟨μ k, (seq k).2.2.2.2.1⟩
  refine ⟨A, μ, x_star, rfl, rfl, ?_, fun k x hx ↦ (hpickX ⟨μ k, (seq k).2.2.2.2.1⟩).2 x hx⟩
  refine ⟨hμ₀, fun ν hν ↦ (mem_singleton_iff.mp hν) ▸ hμ₀, fun k ↦ ?_⟩
  refine ⟨(hpickX ⟨μ k, (seq k).2.2.2.2.1⟩).1, ?_, rfl,
    (hpickMu (seq k)).1, (hpickMu (seq k)).2⟩
  exact influenceFunction_le_zero_of_isMinOn hb
    (hasVonMisesDeriv_ohcaObjective (closedConvexHull S) S b η β)
    (seq k).2.2.2.2 (hpickX ⟨μ k, (seq k).2.2.2.2.1⟩).1 (hpickX ⟨μ k, (seq k).2.2.2.2.1⟩).2

/-- Joint non-vacuity for the discrete Manhattan problem `P(L₁)`: under all standing hypotheses
(`0 < n`, `y : Fin n → Plane2`, nonnegative weights `w` summing to `1`, `β : DeathFunction`,
`0 ≤ b`), there exists an optimal volunteer measure `μ_star` minimizing `ohcaL1Objective`, and its
`ballSupport` is contained in `gridVertices y`. -/
theorem exists_optimal_ohcaL1Objective_support_subset_gridVertices {n : ℕ} (y : Fin n → Plane2)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ μ_star ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b,
      (∀ ν ∈ fixedMassMeasures (closedConvexHull (demandSet y)) b,
        ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β μ_star ≤
          ohcaL1Objective (demandSet y) (discreteIncidentMeasure y w) β ν) ∧
      ballSupport (closedConvexHull (demandSet y)) μ_star ⊆ gridVertices y := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hw_sum
  obtain ⟨μ_star, hμ_mem, hopt⟩ := exists_optimal_ohcaL1Objective (demandSet_nonempty hn_pos y)
    (isCompact_demandSet y) (discreteIncidentMeasure y w) β hb
  exact ⟨μ_star, hμ_mem, hopt,
    support_optimal_ohcaL1Objective_subset_gridVertices y hw hw_sum β hb hμ_mem hopt⟩

end Papers.arxiv_2507_09808
