module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.ErrorBounds
public import Papers.arxiv_2505_03157.GM1Drift
public import Papers.arxiv_2505_03157.RandomWalkModel

/-!
# Section 3 Model Verification: G/M/1 Queue and Reflected Random Walk Bounds

Applies Theorem 1 (`\label{thm1}`), `(10)` (`\eqref{eq28}`), `(22)` (`\eqref{eq220}`), and
Theorem 2 (`\label{thm2}`) from Section 2 to both concrete Markov chain models of Section 3
(`lines 527–598`) in `main.tex` (`arXiv:2505.03157`):

1. **Model 1 (G/M/1 Queue)**: constructs the canonical stationary probability measure
   `gm1StatMeasure`, proves `0 < gm1Matrix a 0 ≤ truncDelta gm1Kernel 0 (Set.finite_Iic a)
   (Set.Iic 200)` (`gm1_truncDelta_pos`), and instantiates Theorem 1, `(10)`, `(22)`, and
   Theorem 2 (including the unadjusted formulas `h₁(0) = h₂(0) = 0`) for all `a ≥ 200` and
   specifically `a = 1000`.
2. **Model 2 (Reflected Random Walk)**: proves `0 < (2 / 3 : ℝ) ^ 300 ≤ truncDelta rwKernel 0
   (Set.finite_Iic a) (Set.Iic 300)` (`rw_truncDelta_pos`) by induction on the downward path
   `x → x - 1 → ⋯ → 0`, and instantiates Theorem 1, `(10)`, `(22)`, and Theorem 2 at the
   explicit stationary distribution `rwStatMeasure` with exact stationary expectation `3 / 4`
   (`rw_thm1_thm2`, `rw_thm2_1000`).

## Main declarations

* `Papers.«arxiv-2505.03157».gm1StatMeasure`,
  `Papers.«arxiv-2505.03157».isProbabilityMeasure_gm1StatMeasure`,
  `Papers.«arxiv-2505.03157».invariant_gm1StatMeasure`,
  `Papers.«arxiv-2505.03157».eq_gm1StatMeasure_of_invariant`: existence and uniqueness of the
  stationary distribution of `gm1Kernel`.
* `Papers.«arxiv-2505.03157».gm1_truncDelta_pos`, `Papers.«arxiv-2505.03157».gm1_thm1_thm2`,
  `Papers.«arxiv-2505.03157».gm1_thm2_1000`: strict positivity of `δ` and full regenerative
  bounds for the G/M/1 model (`200 ≤ a`).
* `Papers.«arxiv-2505.03157».rw_truncDelta_pos`, `Papers.«arxiv-2505.03157».rw_thm1_thm2`,
  `Papers.«arxiv-2505.03157».rw_thm2_1000`: strict positivity of `δ` and full regenerative bounds
  around the exact stationary expectation `3 / 4` for the reflected random walk (`300 ≤ a`).

## Source correspondence

* Section 3, Model 1 (`lines 527–542`), Model 2 (`lines 543–568`), and Table 1 parameterizations
  (`a = 1000, 5000, 10000`, `lines 570–598`) of `main.tex`
  (`arXiv:2505.03157`).

## Formalization notes

* Models 1 and 2 are verified on the repaired truncation set `A = Set.Iic a` (`{0, ..., a}`) and
  repaired G/M/1 matrix `gm1Matrix` matching the paper's stated boundary functions `h_i` and
  Table 1 parameterizations (`200 ≤ a` for G/M/1, `300 ≤ a` for Random Walk).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2505_03157

/-! ### 1. Model 1 (G/M/1 Queue): stationary distribution, `0 < δ`, and error bounds -/

/-- Canonical stationary probability measure of `gm1Kernel` via the regenerative excursion
construction at `0`. -/
noncomputable def gm1StatMeasure : Measure ℕ :=
  gm1Kernel.excursionProbMeasure 0

/-- Definitional expansion of `gm1StatMeasure`. -/
theorem gm1StatMeasure_def : gm1StatMeasure = gm1Kernel.excursionProbMeasure 0 := rfl

/-- `gm1StatMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_gm1StatMeasure : IsProbabilityMeasure gm1StatMeasure :=
  (gm1_isPositiveRecurrent 0).isProbabilityMeasure_excursionProbMeasure

/-- Typeclass instance witnessing that `gm1StatMeasure` is a probability measure. -/
instance instIsProbabilityMeasureGm1StatMeasure : IsProbabilityMeasure gm1StatMeasure :=
  isProbabilityMeasure_gm1StatMeasure

/-- `gm1StatMeasure` is invariant under `gm1Kernel`. -/
theorem invariant_gm1StatMeasure : gm1Kernel.Invariant gm1StatMeasure :=
  (gm1_isPositiveRecurrent 0).invariant_excursionProbMeasure

/-- Uniqueness of the invariant probability measure for `gm1Kernel`. -/
theorem eq_gm1StatMeasure_of_invariant {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : gm1Kernel.Invariant π) : π = gm1StatMeasure :=
  hπ.eq_of_isProbabilityMeasure invariant_gm1StatMeasure

private lemma gm1Matrix_zero_le_of_le {x a : ℕ} (hxa : x ≤ a) :
    gm1Matrix a 0 ≤ gm1Matrix x 0 := by
  rw [gm1Matrix_zero, gm1Matrix_zero]
  have hsum : ∑ i ∈ Finset.range (x + 1), gm1Beta i ≤ ∑ i ∈ Finset.range (a + 1), gm1Beta i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hxa))
      fun i _ _ ↦ gm1Beta_nonneg i
  linarith

/-- Quantitative strict positivity `0 < gm1Matrix a 0 ≤ truncDelta gm1Kernel 0 (Set.finite_Iic a)
(Set.Iic 200)` for every `a ≥ 200`. -/
theorem gm1_truncDelta_pos (a : ℕ) (ha : 200 ≤ a) :
    0 < gm1Matrix a 0 ∧
      gm1Matrix a 0 ≤ truncDelta gm1Kernel 0 (Set.finite_Iic a) (Set.Iic 200) ∧
      0 < truncDelta gm1Kernel 0 (Set.finite_Iic a) (Set.Iic 200) := by
  have hpos_a : 0 < gm1Matrix a 0 := gm1Matrix_zero_pos a
  have hKA : Set.Iic 200 ⊆ Set.Iic a := Set.Iic_subset_Iic.mpr ha
  have hne : (Set.Iic 200 \ ({0} : Set ℕ)).Nonempty := ⟨1, by decide, by decide⟩
  have hle_delta : gm1Matrix a 0 ≤ truncDelta gm1Kernel 0 (Set.finite_Iic a) (Set.Iic 200) := by
    let _ := truncFintype (0 : ℕ) (Set.finite_Iic a)
    rw [truncDelta_eq_sInf gm1Kernel 0 (Set.finite_Iic a) hKA hne]
    refine le_csInf ?_ ?_
    · refine ⟨_, ⟨1, hKA (by decide), by decide⟩, ?_, rfl⟩
      exact show (1 : ℕ) ∈ Set.Iic 200 by decide
    · rintro _ ⟨x, _, rfl⟩
      dsimp only
      rw [truncInvMulVec_eq_add_mul gm1Kernel 0 (Set.finite_Iic a)]
      have hsum_nn : 0 ≤ ∑ y : TruncInterior 0 (Set.Iic a),
          truncMatrix gm1Kernel 0 (Set.Iic a) x y *
            truncInvMulVec gm1Kernel 0 (Set.finite_Iic a) (truncRet gm1Kernel 0 (Set.Iic a)) y :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (truncMatrix_nonneg gm1Kernel 0 (Set.Iic a) x y)
          (truncInvMulVec_nonneg gm1Kernel 0 (Set.finite_Iic a)
            (truncInv_nonneg gm1Kernel 0 (Set.finite_Iic a))
            (fun w ↦ truncRet_apply gm1Kernel 0 (Set.Iic a) w ▸ transProb_nonneg gm1Kernel w.1 0)
            y)
      have hret : gm1Matrix a 0 ≤ truncRet gm1Kernel 0 (Set.Iic a) x := by
        rw [truncRet_apply, transProb_gm1Kernel]
        exact gm1Matrix_zero_le_of_le x.2.1
      linarith
  exact ⟨hpos_a, hle_delta, lt_of_lt_of_le hpos_a hle_delta⟩

/-- Full instantiation of the cycle cost and return-time upper bounds, stationary expectation
ratio bracket, pointwise truncation error bound, and `ProbabilityTheory.weightedTVDist` bound on
`gm1Kernel` for every truncation threshold `a ≥ 200` and invariant probability measure `π`. Because
the boundary exit functions vanish at `0`, both the general and zero-exit forms coincide. -/
theorem gm1_thm1_thm2 (a : ℕ) (ha : 200 ≤ a) {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : gm1Kernel.Invariant π) :
    let A : Set ℕ := Set.Iic a
    let hA : A.Finite := Set.finite_Iic a
    let K : Set ℕ := Set.Iic 200
    let r : ℕ → ℝ := fun x ↦ (x : ℝ)
    let h₁ : ℕ → ℝ := fun x ↦ if x = a then 300 * gm1Beta 0 * ((a + 1 : ℝ) ^ 2) else 0
    let h₂ : ℕ → ℝ := fun x ↦ if x = a then 300 * gm1Beta 0 * (a + 1 : ℝ) else 0
    ∫⁻ ω, cycleCostSum 0 r ω ∂markovChainLaw (Measure.dirac 0) gm1Kernel ≤
        ENNReal.ofReal (r 0 + truncNuInvMul gm1Kernel 0 hA (fun y ↦ r y.1 + h₁ y.1) +
          ((1 - truncBeta gm1Kernel 0 hA) / truncDelta gm1Kernel 0 hA K) *
            kPrimeNorm 0 A K
              (truncInvMulVec gm1Kernel 0 hA fun y ↦ r y.1 + h₁ y.1)) ∧
      gm1Kernel.meanReturnTime 0 ≤
        ENNReal.ofReal (1 + truncNuInvMul gm1Kernel 0 hA (fun y ↦ 1 + h₂ y.1) +
          ((1 - truncBeta gm1Kernel 0 hA) / truncDelta gm1Kernel 0 hA K) *
            kPrimeNorm 0 A K
              (truncInvMulVec gm1Kernel 0 hA fun y ↦ 1 + h₂ y.1)) ∧
      (kappaLower gm1Kernel 0 hA r / kappaUpperTime gm1Kernel 0 hA K h₂ ≤
          ∑' x : ℕ, π.real {x} * r x ∧
        ∑' x : ℕ, π.real {x} * r x ≤
          kappaUpper gm1Kernel 0 hA K r h₁ / kappaLowerTime gm1Kernel 0 hA) ∧
      |∑' x : ℕ, π.real {x} * r x -
          ∑' x : ℕ, (truncMeasure gm1Kernel 0 hA).real {x} * r x| ≤
        errorRatioBound gm1Kernel 0 hA K r h₁ h₂ ∧
      weightedTVDist r π (truncMeasure gm1Kernel 0 hA) ≤
        2 * errorRatioBound gm1Kernel 0 hA K r h₁ h₂ := by
  have hadm := gm1_isLyapunovAdmissible a ha
  have hδ := (gm1_truncDelta_pos a ha).2.2
  have hh₁ : (if (0 : ℕ) = a then 300 * gm1Beta 0 * ((a + 1 : ℝ) ^ 2) else 0) = 0 :=
    ite_eq_right (by omega)
  have hh₂ : (if (0 : ℕ) = a then 300 * gm1Beta 0 * (a + 1 : ℝ) else 0) = 0 :=
    ite_eq_right (by omega)
  exact ⟨thm1_cycle_cost_upper_bound_of_ext_zero gm1Kernel hadm hδ hh₁,
    thm1_cycle_time_upper_bound_of_ext_zero gm1Kernel hadm hδ hh₂,
    eq28_stationary_expectation_bounds gm1Kernel hadm hδ hπ,
    eq220_pointwise_error_bound gm1Kernel hadm hδ hπ,
    thm2_weightedTVDist_bound gm1Kernel hadm hδ hπ⟩

/-- Concrete G/M/1 truncation pointwise and `ProbabilityTheory.weightedTVDist` bounds at truncation
threshold `a = 1000` for the canonical stationary distribution `gm1StatMeasure`. -/
theorem gm1_thm2_1000 :
    let hA : (Set.Iic 1000 : Set ℕ).Finite := Set.finite_Iic 1000
    let r : ℕ → ℝ := fun x ↦ (x : ℝ)
    let h₁ : ℕ → ℝ := fun x ↦ if x = 1000 then 300 * gm1Beta 0 * ((1001 : ℝ) ^ 2) else 0
    let h₂ : ℕ → ℝ := fun x ↦ if x = 1000 then 300 * gm1Beta 0 * (1001 : ℝ) else 0
    |∑' x : ℕ, gm1StatMeasure.real {x} * r x -
        ∑' x : ℕ, (truncMeasure gm1Kernel 0 hA).real {x} * r x| ≤
      errorRatioBound gm1Kernel 0 hA (Set.Iic 200) r h₁ h₂ ∧
    weightedTVDist r gm1StatMeasure (truncMeasure gm1Kernel 0 hA) ≤
      2 * errorRatioBound gm1Kernel 0 hA (Set.Iic 200) r h₁ h₂ := by
  have h := gm1_thm1_thm2 1000 (by decide) invariant_gm1StatMeasure
  have hcast : (((1000 : ℕ) : ℝ) + 1) = (1001 : ℝ) := by norm_num
  dsimp only at h ⊢
  simp only [hcast] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-! ### 2. Model 2 (Reflected Random Walk): `0 < δ`, exact `3 / 4` benchmark, and error bounds -/

private lemma rw_truncInvMulVec_ret_ge_pow (a : ℕ) :
    ∀ n : ℕ, ∀ hn : n ∈ Set.Iic a \ ({0} : Set ℕ),
      (2 / 3 : ℝ) ^ n ≤
        truncInvMulVec rwKernel 0 (Set.finite_Iic a)
          (truncRet rwKernel 0 (Set.Iic a)) ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn
    exact absurd rfl hn.2
  | succ k ih =>
    intro hk
    let _ := truncFintype (0 : ℕ) (Set.finite_Iic a)
    rw [truncInvMulVec_eq_add_mul rwKernel 0 (Set.finite_Iic a)]
    have hterm_nn : ∀ y : TruncInterior 0 (Set.Iic a), 0 ≤
        truncMatrix rwKernel 0 (Set.Iic a) ⟨k + 1, hk⟩ y *
          truncInvMulVec rwKernel 0 (Set.finite_Iic a) (truncRet rwKernel 0 (Set.Iic a)) y :=
      fun y ↦ mul_nonneg (truncMatrix_nonneg rwKernel 0 (Set.Iic a) ⟨k + 1, hk⟩ y)
        (truncInvMulVec_nonneg rwKernel 0 (Set.finite_Iic a)
          (truncInv_nonneg rwKernel 0 (Set.finite_Iic a))
          (fun w ↦ truncRet_apply rwKernel 0 (Set.Iic a) w ▸ transProb_nonneg rwKernel w.1 0) y)
    cases k with
    | zero =>
      have hsum_nn : 0 ≤ ∑ y : TruncInterior 0 (Set.Iic a),
          truncMatrix rwKernel 0 (Set.Iic a) ⟨1, hk⟩ y *
            truncInvMulVec rwKernel 0 (Set.finite_Iic a) (truncRet rwKernel 0 (Set.Iic a)) y :=
        Finset.sum_nonneg fun y _ ↦ hterm_nn y
      rw [truncRet_apply, transProb_rwKernel_succ_self, pow_one]
      linarith
    | succ m =>
      have hm1 : m + 1 ∈ Set.Iic a \ ({0} : Set ℕ) :=
        ⟨le_trans (Nat.le_succ (m + 1)) hk.1, Nat.succ_ne_zero m⟩
      have hsingle : truncMatrix rwKernel 0 (Set.Iic a) ⟨m + 2, hk⟩ ⟨m + 1, hm1⟩ *
            truncInvMulVec rwKernel 0 (Set.finite_Iic a) (truncRet rwKernel 0 (Set.Iic a))
              ⟨m + 1, hm1⟩ ≤
          ∑ y : TruncInterior 0 (Set.Iic a),
            truncMatrix rwKernel 0 (Set.Iic a) ⟨m + 2, hk⟩ y *
              truncInvMulVec rwKernel 0 (Set.finite_Iic a) (truncRet rwKernel 0 (Set.Iic a)) y :=
        Finset.single_le_sum (fun y _ ↦ hterm_nn y)
          (Finset.mem_univ (⟨m + 1, hm1⟩ : TruncInterior 0 (Set.Iic a)))
      have hret_nn : 0 ≤ truncRet rwKernel 0 (Set.Iic a) ⟨m + 2, hk⟩ :=
        truncRet_apply rwKernel 0 (Set.Iic a) _ ▸ transProb_nonneg rwKernel (m + 2) 0
      have hmat : truncMatrix rwKernel 0 (Set.Iic a) ⟨m + 1 + 1, hk⟩ ⟨m + 1, hm1⟩ = 2 / 3 := by
        rw [truncMatrix_apply]
        exact transProb_rwKernel_succ_self (m + 1)
      have hprod : (2 / 3 : ℝ) ^ (m + 1 + 1) ≤
          truncMatrix rwKernel 0 (Set.Iic a) ⟨m + 1 + 1, hk⟩ ⟨m + 1, hm1⟩ *
            truncInvMulVec rwKernel 0 (Set.finite_Iic a) (truncRet rwKernel 0 (Set.Iic a))
              ⟨m + 1, hm1⟩ := by
        rw [pow_succ', hmat]
        exact mul_le_mul_of_nonneg_left (ih hm1) (by norm_num)
      exact hprod.trans (le_trans hsingle (le_add_of_nonneg_left hret_nn))

/-- Quantitative strict positivity `0 < (2 / 3 : ℝ) ^ 300 ≤ truncDelta rwKernel 0
(Set.finite_Iic a) (Set.Iic 300)` for every `a ≥ 300`. -/
theorem rw_truncDelta_pos (a : ℕ) (ha : 300 ≤ a) :
    (0 : ℝ) < (2 / 3 : ℝ) ^ 300 ∧
      (2 / 3 : ℝ) ^ 300 ≤ truncDelta rwKernel 0 (Set.finite_Iic a) (Set.Iic 300) ∧
      0 < truncDelta rwKernel 0 (Set.finite_Iic a) (Set.Iic 300) := by
  have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ 300 := by positivity
  have hKA : Set.Iic 300 ⊆ Set.Iic a := Set.Iic_subset_Iic.mpr ha
  have hne : (Set.Iic 300 \ ({0} : Set ℕ)).Nonempty := ⟨1, by decide, by decide⟩
  have hle_delta : (2 / 3 : ℝ) ^ 300 ≤ truncDelta rwKernel 0 (Set.finite_Iic a) (Set.Iic 300) := by
    rw [truncDelta_eq_sInf rwKernel 0 (Set.finite_Iic a) hKA hne]
    refine le_csInf ?_ ?_
    · refine ⟨_, ⟨1, hKA (by decide), by decide⟩, ?_, rfl⟩
      exact show (1 : ℕ) ∈ Set.Iic 300 by decide
    · rintro _ ⟨x, hxK, rfl⟩
      dsimp only
      have hx300 : x.1 ≤ 300 := hxK
      have hpow_le : (2 / 3 : ℝ) ^ 300 ≤ (2 / 3 : ℝ) ^ x.1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hx300
      exact hpow_le.trans (rw_truncInvMulVec_ret_ge_pow a x.1 x.2)
  exact ⟨hpos, hle_delta, lt_of_lt_of_le hpos hle_delta⟩

/-- Full instantiation of the cycle cost and return-time upper bounds, stationary expectation
ratio bracket, pointwise truncation error bound, and `ProbabilityTheory.weightedTVDist` bound on
`rwKernel` for every truncation threshold `a ≥ 300`, evaluated against the exact stationary
expectation `3 / 4` of `rwStatMeasure`. -/
theorem rw_thm1_thm2 (a : ℕ) (ha : 300 ≤ a) :
    let A : Set ℕ := Set.Iic a
    let hA : A.Finite := Set.finite_Iic a
    let K : Set ℕ := Set.Iic 300
    ∫⁻ ω, cycleCostSum 0 rwCost ω ∂markovChainLaw (Measure.dirac 0) rwKernel ≤
        ENNReal.ofReal (rwCost 0 + truncNuInvMul rwKernel 0 hA (fun y ↦ rwCost y.1 + rwExt a y.1) +
          ((1 - truncBeta rwKernel 0 hA) / truncDelta rwKernel 0 hA K) *
            kPrimeNorm 0 A K
              (truncInvMulVec rwKernel 0 hA fun y ↦ rwCost y.1 + rwExt a y.1)) ∧
      rwKernel.meanReturnTime 0 ≤
        ENNReal.ofReal (1 + truncNuInvMul rwKernel 0 hA (fun y ↦ 1 + rwExt a y.1) +
          ((1 - truncBeta rwKernel 0 hA) / truncDelta rwKernel 0 hA K) *
            kPrimeNorm 0 A K
              (truncInvMulVec rwKernel 0 hA fun y ↦ 1 + rwExt a y.1)) ∧
      (kappaLower rwKernel 0 hA rwCost / kappaUpperTime rwKernel 0 hA K (rwExt a) ≤ 3 / 4 ∧
        3 / 4 ≤ kappaUpper rwKernel 0 hA K rwCost (rwExt a) / kappaLowerTime rwKernel 0 hA) ∧
      |(3 / 4 : ℝ) - ∑' x : ℕ, (truncMeasure rwKernel 0 hA).real {x} * rwCost x| ≤
        errorRatioBound rwKernel 0 hA K rwCost (rwExt a) (rwExt a) ∧
      weightedTVDist rwCost rwStatMeasure (truncMeasure rwKernel 0 hA) ≤
        2 * errorRatioBound rwKernel 0 hA K rwCost (rwExt a) (rwExt a) := by
  have hadm := rw_isLyapunovAdmissible a ha
  have hδ := (rw_truncDelta_pos a ha).2.2
  have hh0 : rwExt a 0 = 0 := rwExt_of_ne (by omega)
  have h28 := eq28_stationary_expectation_bounds rwKernel hadm hδ invariant_rwStatMeasure
  have h220 := eq220_pointwise_error_bound rwKernel hadm hδ invariant_rwStatMeasure
  rw [tsum_rwStatMeasure_mul_rwCost] at h28 h220
  exact ⟨thm1_cycle_cost_upper_bound_of_ext_zero rwKernel hadm hδ hh0,
    thm1_cycle_time_upper_bound_of_ext_zero rwKernel hadm hδ hh0,
    h28, h220, thm2_weightedTVDist_bound rwKernel hadm hδ invariant_rwStatMeasure⟩

/-- Concrete reflected random walk truncation ratio, pointwise, and
`ProbabilityTheory.weightedTVDist` bounds at truncation threshold `a = 1000` around the exact
stationary expectation `3 / 4`. -/
theorem rw_thm2_1000 :
    let hA : (Set.Iic 1000 : Set ℕ).Finite := Set.finite_Iic 1000
    (kappaLower rwKernel 0 hA rwCost /
          kappaUpperTime rwKernel 0 hA (Set.Iic 300) (rwExt 1000) ≤ 3 / 4 ∧
        3 / 4 ≤ kappaUpper rwKernel 0 hA (Set.Iic 300) rwCost (rwExt 1000) /
          kappaLowerTime rwKernel 0 hA) ∧
      |(3 / 4 : ℝ) - ∑' x : ℕ, (truncMeasure rwKernel 0 hA).real {x} * rwCost x| ≤
        errorRatioBound rwKernel 0 hA (Set.Iic 300) rwCost (rwExt 1000) (rwExt 1000) ∧
      weightedTVDist rwCost rwStatMeasure (truncMeasure rwKernel 0 hA) ≤
        2 * errorRatioBound rwKernel 0 hA (Set.Iic 300) rwCost (rwExt 1000) (rwExt 1000) := by
  have h := rw_thm1_thm2 1000 (by decide)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Papers.arxiv_2505_03157
