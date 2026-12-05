module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.EdgeTesterCore

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Monotonicity Testing Upper Bound in the Coordinate Subcube Model

Complete formalization of the monotonicity testing upper bound of Chakrabarty, Chen, Ristic,
Seshadhri, and Waingarten (*Monotonicity Testing of High-Dimensional Distributions with Subcube
Conditioning*, `arXiv:2502.16355v1`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), because `BooleanFunction.directed_talagrand_sensitivity` in
`PaperLib.Analysis.BooleanFunction.SensitivityPillars` is itself proved under standard Lean
axioms: `edgeTesterAlg` (`\ref{fig:alg}`), `isCoordOracleAlg_edgeTesterAlg`,
`edgeTesterQueryBudget_le_of_le_one`, `edgeTesterQueryBudget_le_of_two_le`,
`algAcceptProb_edgeTesterAlg_gt_of_isMonotonePMF`,
`algRejectProb_edgeTesterAlg_gt_of_isEpsFarFromMonotone`, and
`monotonicity_testing_upper_bound` / `monotonicity_testing_upper_bound_all_dim`.

## Source correspondence

- `testing-monotonicity.tex` lines 6–85 (`\label{thm:mon-ub}`, `\ref{fig:alg}`, Query Complexity
  Claim, Completeness Lemma); `intro.tex` lines 27–29, 48–50.
- Uses the repaired symmetric rejection threshold `m * (1 / 2 + √η / 4)` and explicit repetition
  factor `4 * (h + 1) * (W + 1)^2` in `edgeTesterReps`, yielding the same `Õ(n / ε^2)` query
  complexity and strict `> 0.9` completeness/soundness guarantees.

## Formalization notes

- `testing-monotonicity.tex` (lines 25, 28, 64, 74–82, `\ref{fig:alg}` and
  `\label{lem:far-case-reject}`): asserts conditional `-1` probability `≥ 1 / 2 + √η` (actual sharp
  bound `1 / 2 + √η / 2`), sets literal rejection threshold `m * (1 / 2 + √η / 2)` claiming
  non-rejection probability `≤ 0.01`, omits `(h + 1)` and `r` factors from `t` and `1 / 2^γ`, writes
  `h` in `1 / (16 h log n)`, and drops a factor of `2` from `|B_ℓ| ≥ n / (r · 2^{ℓ + 1})`. See
  `README.md` (`## Formalization Notes`) and the standard-Lean-axiom counterexamples
  `literalEdgeQueryTest_condProb_lt_half_add_sqrt`,
  `algAcceptProb_literalEdgeQueryTest_fin_two_four`, and
  `zero_point_zero_one_lt_algAcceptProb_literalEdgeQueryTest_fin_two` in `EdgeTesterCore`.
-/

public section

namespace Papers.arxiv_2502_16355

open ProbabilityTheory
open scoped BigOperators

/-! ### 1. Dyadic Scales and Concrete Edge-Testing Algorithm (`\ref{fig:alg}`) -/

/-- Talagrand edge-expectation lower bound scale `A(n, ε) := (c_T / 4) * (ε / √(log n))`. -/
noncomputable def bucketScale (n : ℕ) (ε : ℝ) : ℝ :=
  (realTalagrandConst / 4) * (ε / Real.sqrt (Real.log n))

lemma bucketScale_def (n : ℕ) (ε : ℝ) :
    bucketScale n ε = (realTalagrandConst / 4) * (ε / Real.sqrt (Real.log n)) := by rfl

lemma bucketScale_pos {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) : 0 < bucketScale n ε := by
  rw [bucketScale_def]
  exact mul_pos (by linarith [realTalagrandConst_pos])
    (div_pos hε (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))))

/-- Outer dyadic bucket index bound `h := ⌈log₂(4 √n / A(n, ε))⌉`. -/
noncomputable def bucketMaxGamma (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (4 * Real.sqrt n / bucketScale n ε) / Real.log 2)

lemma bucketMaxGamma_def (n : ℕ) (ε : ℝ) : bucketMaxGamma n ε =
    Nat.ceil (Real.log (4 * Real.sqrt n / bucketScale n ε) / Real.log 2) := by rfl

/-- Combined dyadic level bound `W := ⌈log₂(8 n / A(n, ε)^2)⌉`. -/
noncomputable def bucketMaxLevel (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (8 * (n : ℝ) / (bucketScale n ε) ^ 2) / Real.log 2)

lemma bucketMaxLevel_def (n : ℕ) (ε : ℝ) : bucketMaxLevel n ε =
    Nat.ceil (Real.log (8 * (n : ℝ) / (bucketScale n ε) ^ 2) / Real.log 2) := by rfl

/-- Threshold parameter `η(w) := 2 ^ w * A(n, ε)^2 / (8 n)` for dyadic level `w`. -/
noncomputable def bucketEta (n : ℕ) (ε : ℝ) (w : ℕ) : ℝ :=
  (2 : ℝ) ^ w * (bucketScale n ε) ^ 2 / (8 * (n : ℝ))

lemma bucketEta_def (n : ℕ) (ε : ℝ) (w : ℕ) :
    bucketEta n ε w = (2 : ℝ) ^ w * (bucketScale n ε) ^ 2 / (8 * (n : ℝ)) := by rfl

lemma bucketEta_pos {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (w : ℕ) :
    0 < bucketEta n ε w := by
  rw [bucketEta_def]; have hA := bucketScale_pos hn hε; positivity

private lemma two_pow_eq_exp (k : ℕ) : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]

private lemma two_pow_ceil_log_div_log_two_gt {z : ℝ} (hz : 0 < z) :
    z < (2 : ℝ) ^ (Nat.ceil (Real.log z / Real.log 2) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log z / Real.log 2))
  rw [two_pow_eq_exp]; refine (Real.exp_log hz).symm.trans_lt (Real.exp_lt_exp.mpr ?_)
  push_cast; linarith

private lemma two_pow_ceil_log_div_log_two_le {z : ℝ} (hz : 0 < z) :
    (2 : ℝ) ^ (Nat.ceil (Real.log z / Real.log 2)) ≤ 2 * max z 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt z 1 with hz1 | hz1
  · rw [Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz.le hz1)
      hlog2.le), pow_zero]; linarith [le_max_right z 1]
  · have h1 := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hz1.le) hlog2.le)) hlog2
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul, ← Real.log_mul hz.ne' (by norm_num)] at h1
    rw [two_pow_eq_exp]
    exact ((Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log (by positivity))).le.trans
      ((mul_le_mul_of_nonneg_right (le_max_left z 1) (by norm_num)).trans_eq (by ring))

/-- Zero-query constant-accept algorithm on the `0`-dimensional hypercube `Fin 0 → Bool`. -/
noncomputable def emptyDimAcceptAlg : RandSubcubeAlg 0 0 := PMF.pure (SubcubeProg.pure true)

lemma emptyDimAcceptAlg_def : emptyDimAcceptAlg = PMF.pure (SubcubeProg.pure true) := by rfl

/-- Sample count for the `1`-dimensional monotonicity test (`n = 1`). -/
noncomputable def oneDimSampleCount (ε : ℝ) : ℕ := Nat.ceil (2 / ε ^ 2 * Real.log 20) + 1

lemma oneDimSampleCount_def (ε : ℝ) :
    oneDimSampleCount ε = Nat.ceil (2 / ε ^ 2 * Real.log 20) + 1 := by rfl

/-- Monotonicity test on `Fin 1 → Bool`: draws `oneDimSampleCount ε` samples from `⊤` and
accepts iff at most `m * (1 / 2 + ε / 2)` samples equal `false` in coordinate `0`. -/
noncomputable def oneDimEdgeTester (ε : ℝ) : RandSubcubeAlg 1 (oneDimSampleCount ε) :=
  PMF.pure ((replicateSubcubeQuery (⊤ : Subcube (Fin 1)) (oneDimSampleCount ε)).map
    (fun S ↦ decide ((coordFalseCount 0 S : ℝ) ≤ (oneDimSampleCount ε : ℝ) * (1 / 2 + ε / 2))))

lemma oneDimEdgeTester_def (ε : ℝ) : oneDimEdgeTester ε = PMF.pure
    ((replicateSubcubeQuery (⊤ : Subcube (Fin 1)) (oneDimSampleCount ε)).map (fun S ↦
      decide ((coordFalseCount 0 S : ℝ) ≤ (oneDimSampleCount ε : ℝ) * (1 / 2 + ε / 2)))) :=
  by rfl

/-- Outer repetition count `t(w)` at dyadic level `w` in `\ref{fig:alg}`. -/
noncomputable def edgeTesterReps (n : ℕ) (ε : ℝ) (w : ℕ) : ℕ :=
  Nat.ceil (4 * ((bucketMaxGamma n ε : ℝ) + 1) * ((bucketMaxLevel n ε : ℝ) + 1) ^ 2 *
    (2 : ℝ) ^ w * Real.log 20) + 1

lemma edgeTesterReps_def (n : ℕ) (ε : ℝ) (w : ℕ) : edgeTesterReps n ε w =
    Nat.ceil (4 * ((bucketMaxGamma n ε : ℝ) + 1) * ((bucketMaxLevel n ε : ℝ) + 1) ^ 2 *
      (2 : ℝ) ^ w * Real.log 20) + 1 := by rfl

/-- Total number of `singleEdgeTest` iterations across levels `w ∈ Fin (W + 1)`. -/
noncomputable def edgeTesterTotalReps (n : ℕ) (ε : ℝ) : ℕ :=
  ∑ w : Fin (bucketMaxLevel n ε + 1), edgeTesterReps n ε w.1

lemma edgeTesterTotalReps_def (n : ℕ) (ε : ℝ) : edgeTesterTotalReps n ε =
    ∑ w : Fin (bucketMaxLevel n ε + 1), edgeTesterReps n ε w.1 := by rfl

/-- Inner conditional sample count `m(w)` per iteration at dyadic level `w`. -/
noncomputable def edgeTesterSampleCount (n : ℕ) (ε : ℝ) (w : ℕ) : ℕ :=
  Nat.ceil (8 * Real.log (20 * (edgeTesterTotalReps n ε : ℝ)) / bucketEta n ε w) + 1

lemma edgeTesterSampleCount_def (n : ℕ) (ε : ℝ) (w : ℕ) : edgeTesterSampleCount n ε w =
    Nat.ceil (8 * Real.log (20 * (edgeTesterTotalReps n ε : ℝ)) / bucketEta n ε w) + 1 := by rfl

/-- Sequence of independent `singleEdgeTest` blocks across all dyadic levels `w ∈ Fin (W + 1)`. -/
@[expose] noncomputable def edgeTesterBlockList (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    List (Σ q : ℕ, RandSubcubeAlg n q) :=
  (List.finRange (bucketMaxLevel n ε + 1)).flatMap (fun w : Fin (bucketMaxLevel n ε + 1) ↦
    List.replicate (edgeTesterReps n ε w.1)
      ⟨1 + edgeTesterSampleCount n ε w.1,
        singleEdgeTest n (by omega) (bucketEta n ε w.1) (edgeTesterSampleCount n ε w.1)⟩)

/-- Exact total query budget of the monotonicity testing algorithm `\ref{fig:alg}`. -/
@[expose] noncomputable def edgeTesterQueryBudget (n : ℕ) (ε : ℝ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => oneDimSampleCount ε
  | n' + 2 => seqQueryBudget (edgeTesterBlockList (n' + 2) (by omega) ε)

/-- Complete monotonicity testing algorithm `\ref{fig:alg}` across all dimensions `n : ℕ`. -/
@[expose] noncomputable def edgeTesterAlg (n : ℕ) (ε : ℝ) :
    RandSubcubeAlg n (edgeTesterQueryBudget n ε) :=
  match n with
  | 0 => emptyDimAcceptAlg
  | 1 => oneDimEdgeTester ε
  | n' + 2 => seqAndList (edgeTesterBlockList (n' + 2) (by omega) ε)

lemma edgeTesterQueryBudget_zero (ε : ℝ) : edgeTesterQueryBudget 0 ε = 0 := by rfl

lemma edgeTesterQueryBudget_one (ε : ℝ) : edgeTesterQueryBudget 1 ε = oneDimSampleCount ε := by rfl

lemma edgeTesterQueryBudget_add_two (k : ℕ) (ε : ℝ) : edgeTesterQueryBudget (k + 2) ε =
    seqQueryBudget (edgeTesterBlockList (k + 2) (by omega) ε) := by rfl

lemma edgeTesterQueryBudget_of_two_le {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    edgeTesterQueryBudget n ε =
      ∑ w : Fin (bucketMaxLevel n ε + 1),
        edgeTesterReps n ε w.1 * (1 + edgeTesterSampleCount n ε w.1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [edgeTesterQueryBudget_add_two, edgeTesterBlockList, seqQueryBudget_flatMap,
    List.map_congr_left (g := fun w : Fin (bucketMaxLevel (k + 2) ε + 1) ↦
      edgeTesterReps (k + 2) ε w.1 * (1 + edgeTesterSampleCount (k + 2) ε w.1))
    fun w _ ↦ seqQueryBudget_replicate _ _ _, ← List.ofFn_eq_map, Fin.sum_ofFn]

/-- `edgeTesterAlg n ε` operates in the weaker coordinate-oracle model. -/
theorem isCoordOracleAlg_edgeTesterAlg (n : ℕ) (ε : ℝ) : IsCoordOracleAlg (edgeTesterAlg n ε) := by
  rcases n with _ | _ | k <;> dsimp only [edgeTesterAlg, edgeTesterQueryBudget]
  · rw [isCoordOracleAlg_iff]; intro T hT
    rw [emptyDimAcceptAlg_def, PMF.support_pure, Set.mem_singleton_iff] at hT; subst hT
    exact isCoordOracleProg_pure true
  · rw [isCoordOracleAlg_iff]; intro T hT
    rw [oneDimEdgeTester_def, PMF.support_pure, Set.mem_singleton_iff] at hT; subst hT
    rw [isCoordOracleProg_map]; exact isCoordOracleProg_replicateSubcubeQuery (Or.inl rfl) _
  · refine isCoordOracleAlg_seqAndList _ fun a ha ↦ ?_
    rw [edgeTesterBlockList, List.mem_flatMap] at ha; obtain ⟨w, _, haw⟩ := ha
    rw [List.mem_replicate] at haw; rcases haw with ⟨_, rfl⟩
    exact isCoordOracleAlg_singleEdgeTest (k + 2) (by omega) _ _

/-! ### 2. Query Complexity Claim (`Õ(n / ε^2)`) -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  have h2 := mul_lt_mul_of_pos_right h (Real.exp_pos (1 / 2 : ℝ))
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h2
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; linarith

private lemma log_div_eps_ge_log_two {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : Real.log 2 ≤ Real.log ((n : ℝ) / ε) :=
  Real.log_le_log (by norm_num) ((by exact_mod_cast hn : (2 : ℝ) ≤ n).trans
    ((le_div_iff₀ hε.1).mpr (mul_le_of_le_one_right (by positivity) hε.2.le)))

private lemma one_le_edgeTesterTotalReps (n : ℕ) (ε : ℝ) :
    (1 : ℝ) ≤ (edgeTesterTotalReps n ε : ℝ) := by
  rw [edgeTesterTotalReps_def, Nat.cast_sum]
  have h0 : 1 ≤ edgeTesterReps n ε 0 := by rw [edgeTesterReps_def]; omega
  exact (by exact_mod_cast h0 : (1 : ℝ) ≤ _).trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (0 : Fin _)))

private lemma ceil_log2_div_add_one_le {M z u : ℝ} (hz : 0 < z) (hM : 1 ≤ M) (hu2 : 2 ≤ u)
    {k : ℕ} (hle : z ≤ M * u ^ k) :
    (Nat.ceil (Real.log z / Real.log 2) : ℝ) + 1 ≤
      ((max (Real.log M / Real.log 2) 0 + ((k : ℝ) + 2)) / Real.log 2) * Real.log u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 1 ≤ Real.log u / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hu2)
  rw [show ((max (Real.log M / Real.log 2) 0 + ((k : ℝ) + 2)) / Real.log 2) * Real.log u =
      (max (Real.log M / Real.log 2) 0 + (k : ℝ)) * (Real.log u / Real.log 2) +
        2 * (Real.log u / Real.log 2) by ring]
  rcases le_or_gt (Real.log z / Real.log 2) 0 with h0 | h0
  · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero, zero_add]
    linarith [mul_nonneg (add_nonneg (le_max_right (Real.log M / Real.log 2) 0)
      (Nat.cast_nonneg k)) (zero_le_one.trans hL)]
  · have hlog_z := (Real.log_le_log hz hle).trans_eq
      (by rw [Real.log_mul (by linarith) (pow_ne_zero k (by linarith)), Real.log_pow])
    have h1 : Real.log z / Real.log 2 ≤
        Real.log M / Real.log 2 + (k : ℝ) * (Real.log u / Real.log 2) :=
      (div_le_div_of_nonneg_right hlog_z hlog2.le).trans_eq (by ring)
    have h2 := (le_max_left (Real.log M / Real.log 2) 0).trans
      (le_mul_of_one_le_right (le_max_right _ _) hL)
    linarith [Nat.ceil_lt_add_one h0.le]

private lemma eight_n_div_bucketScale_sq_eq {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    8 * (n : ℝ) / (bucketScale n ε) ^ 2 =
      (128 / realTalagrandConst ^ 2) * ((n : ℝ) * Real.log n / ε ^ 2) := by
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [bucketScale_def, mul_pow, div_pow, div_pow, Real.sq_sqrt hlog_n_pos.le]
  field_simp [realTalagrandConst_pos.ne', hε.ne']; ring

private lemma eight_n_div_bucketScale_sq_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    max (8 * (n : ℝ) / (bucketScale n ε) ^ 2) 1 ≤
      max (128 / realTalagrandConst ^ 2) 1 * ((n : ℝ) * Real.log ((n : ℝ) / ε) / ε ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_div := half_lt_log_two.trans_le (log_div_eps_ge_log_two hn hε)
  have hge1 : 1 ≤ (n : ℝ) * Real.log ((n : ℝ) / ε) / ε ^ 2 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hε1 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    rw [le_div_iff₀ (sq_pos_of_pos hε.1)]; nlinarith
  have hfirst : 8 * (n : ℝ) / (bucketScale n ε) ^ 2 ≤
      (128 / realTalagrandConst ^ 2) * ((n : ℝ) * Real.log ((n : ℝ) / ε) / ε ^ 2) := by
    rw [eight_n_div_bucketScale_sq_eq hn hε.1]; gcongr
    exact (le_div_iff₀ hε.1).mpr (mul_le_of_le_one_right hn_pos.le hε.2.le)
  exact max_le (hfirst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hge1.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _)))

/-- Query complexity bound for `n ≤ 1` (`O(1 / ε^2)`). -/
theorem edgeTesterQueryBudget_le_of_le_one {n : ℕ} (hn : n ≤ 1) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (edgeTesterQueryBudget n ε : ℝ) ≤ (2 * Real.log 20 + 2) / ε ^ 2 := by
  have hlog20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · rw [edgeTesterQueryBudget_zero, Nat.cast_zero]; positivity
  · rw [edgeTesterQueryBudget_one, oneDimSampleCount_def, Nat.cast_add, Nat.cast_one]
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / ε ^ 2 * Real.log 20)
    have h1 : 1 ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε.1)).mpr (by nlinarith [hε.1, hε.2])
    linarith [show (2 * Real.log 20 + 2) / ε ^ 2 =
      2 / ε ^ 2 * Real.log 20 + 2 * (1 / ε ^ 2) by ring]

/-- **Query Complexity Claim** (`testing-monotonicity.tex:37-44`): for all `n ≥ 2` and
`ε ∈ (0, 1)`, `edgeTesterQueryBudget n ε ≤ C * n * (log (n / ε))^6 / ε^2`. -/
theorem edgeTesterQueryBudget_le_of_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 →
      (edgeTesterQueryBudget n ε : ℝ) ≤ C * (n : ℝ) * (Real.log ((n : ℝ) / ε)) ^ 6 / ε ^ 2 := by
  let K₀ : ℝ := max (16 / realTalagrandConst) 1
  let K₁ : ℝ := max (128 / realTalagrandConst ^ 2) 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Ch : ℝ := (max (Real.log K₀ / Real.log 2) 0 + 3) / Real.log 2
  let CW : ℝ := (max (Real.log K₁ / Real.log 2) 0 + 4) / Real.log 2
  have hlog20_gt1 : 1 < Real.log 20 := by
    have h4 := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ (2 : ℕ) ≤ 20)
    rw [Real.log_pow] at h4; norm_num at h4; linarith [half_lt_log_two]
  have ⟨hCh, hCW⟩ : 0 < Ch ∧ 0 < CW := ⟨by positivity, by positivity⟩
  let P : ℝ := 8 * Ch * CW ^ 2 * Real.log 20; let C_T : ℝ := 40 * CW * P * K₁
  let C_log : ℝ := max (Real.log (max C_T 1) / Real.log 2) 0 + 7
  let C_blk : ℝ := 8 * P * K₁ * C_log + 6 * P * K₁ / Real.log 2
  have h20pos : 0 < Real.log 20 := by linarith
  have ⟨hK₀_nn, hK₁, hP, hC_log, hC_blk⟩ :
      0 ≤ K₀ ∧ 0 < K₁ ∧ 0 < P ∧ 0 < C_log ∧ 0 < C_blk :=
    ⟨by positivity, by positivity, by dsimp [P]; positivity, by positivity, by positivity⟩
  refine ⟨CW * C_blk, mul_pos hCW hC_blk, fun n hn ε hε ↦ ?_⟩
  let M : ℝ := (n : ℝ) / ε; let L : ℝ := Real.log M; let R : ℝ := (n : ℝ) * L / ε ^ 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcT := realTalagrandConst_pos; have hA := bucketScale_pos hn hε.1
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le_n : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hL : 0 < L := by linarith [half_lt_log_two, log_div_eps_ge_log_two hn hε]
  have hL1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).mpr (log_div_eps_ge_log_two hn hε)
  have hne : (2 : ℝ) ≤ M := (by exact_mod_cast hn : (2 : ℝ) ≤ n).trans
    ((le_div_iff₀ hε.1).mpr (mul_le_of_le_one_right hn_pos.le hε.2.le))
  have hlog_le_ne : L ≤ M := (Real.log_le_sub_one_of_pos (div_pos hn_pos hε.1)).trans (by linarith)
  have hh : (bucketMaxGamma n ε : ℝ) + 1 ≤ Ch * L := by
    have hsqrt : Real.sqrt n * Real.sqrt (Real.log n) ≤ n :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le_n) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hn_pos.le)
    have hval : 4 * Real.sqrt n / bucketScale n ε ≤ K₀ * M ^ (1 : ℕ) := by
      have h4eq : 4 * Real.sqrt n / bucketScale n ε =
          (16 / realTalagrandConst) * (Real.sqrt n * Real.sqrt (Real.log n) / ε) := by
        rw [bucketScale_def]; field_simp [hcT.ne', hε.1.ne', (Real.sqrt_pos.mpr hlog_n_pos).ne']
        ring
      rw [h4eq, pow_one]
      exact mul_le_mul (le_max_left _ _) (div_le_div_of_nonneg_right hsqrt hε.1.le)
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hε.1.le) hK₀_nn
    exact (ceil_log2_div_add_one_le (div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hn_pos)) hA)
      (le_max_right _ _) hne hval).trans_eq (by dsimp [Ch, K₀, L]; norm_num)
  have hW : (bucketMaxLevel n ε : ℝ) + 1 ≤ CW * L := by
    have hval : 8 * (n : ℝ) / (bucketScale n ε) ^ 2 ≤ K₁ * M ^ (2 : ℕ) := by
      rw [eight_n_div_bucketScale_sq_eq hn hε.1,
        show M ^ (2 : ℕ) = (n : ℝ) ^ 2 / ε ^ 2 by dsimp [M]; ring]
      exact mul_le_mul (le_max_left _ _) (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hlog_le_n hn_pos.le).trans_eq (sq (n : ℝ)).symm) (sq_nonneg ε))
        (by positivity) hK₁.le
    exact (ceil_log2_div_add_one_le (by positivity) (le_max_right _ _) hne hval).trans_eq
      (by dsimp [CW, K₁, L]; norm_num)
  have h2W : (2 : ℝ) ^ (bucketMaxLevel n ε) ≤ 2 * K₁ * R :=
    (two_pow_ceil_log_div_log_two_le (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (eight_n_div_bucketScale_sq_le hn hε) (by norm_num)).trans_eq
        (by ring))
  have hrep_log (w : ℕ) : (edgeTesterReps n ε w : ℝ) ≤ P * L ^ 3 * (2 : ℝ) ^ w := by
    rw [edgeTesterReps_def, Nat.cast_add, Nat.cast_one]
    let x := 4 * ((bucketMaxGamma n ε : ℝ) + 1) * ((bucketMaxLevel n ε : ℝ) + 1) ^ 2 *
      (2 : ℝ) ^ w * Real.log 20
    have h12 : 1 ≤ ((bucketMaxGamma n ε : ℝ) + 1) * ((bucketMaxLevel n ε : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
    have h34 : 1 ≤ (2 : ℝ) ^ w * Real.log 20 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hlog20_gt1.le
    have hx_ge : 4 ≤ x := by dsimp [x]; nlinarith
    have hceil : (Nat.ceil x : ℝ) + 1 ≤ 2 * x := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
    exact hceil.trans ((mul_le_mul_of_nonneg_left (show x ≤ 4 * (Ch * L) * (CW * L) ^ 2 *
      (2 : ℝ) ^ w * Real.log 20 by dsimp [x]; gcongr) (by norm_num)).trans_eq (by dsimp [P]; ring))
  have h20T_le : 20 * (edgeTesterTotalReps n ε : ℝ) ≤ C_T * M ^ 7 := by
    have h1ε : 1 / ε ≤ M :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ n)) hε.1.le
    have hR_M3 : R ≤ M ^ 3 :=
      ((show R ≤ (n : ℝ) * M / ε ^ 2 by dsimp [R]; gcongr).trans_eq (by dsimp [M]; ring)).trans
        ((mul_le_mul_of_nonneg_left h1ε (sq_nonneg M)).trans_eq (by ring))
    have hterm (w : Fin (bucketMaxLevel n ε + 1)) :
        (edgeTesterReps n ε w.1 : ℝ) ≤ 2 * P * K₁ * M ^ 6 := by
      have h2w := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_succ_iff.mp w.2)).trans
        (h2W.trans (mul_le_mul_of_nonneg_left hR_M3 (mul_nonneg zero_le_two hK₁.le)))
      calc (edgeTesterReps n ε w.1 : ℝ) ≤ P * L ^ 3 * (2 : ℝ) ^ w.1 := hrep_log w.1
        _ ≤ P * M ^ 3 * (2 * K₁ * M ^ 3) := by gcongr
        _ = 2 * P * K₁ * M ^ 6 := by ring
    have hsum : (edgeTesterTotalReps n ε : ℝ) ≤
        ((bucketMaxLevel n ε : ℝ) + 1) * (2 * P * K₁ * M ^ 6) := by
      rw [edgeTesterTotalReps_def, Nat.cast_sum]
      exact (Finset.sum_le_sum fun w _ ↦ hterm w).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add])
    exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right
      (hW.trans (mul_le_mul_of_nonneg_left hlog_le_ne hCW.le)) (by positivity)))
      (by norm_num)).trans_eq (by dsimp [C_T]; ring)
  have hlog20T_le : Real.log (20 * (edgeTesterTotalReps n ε : ℝ)) ≤ C_log * L := by
    have hlog1 := (Real.log_le_log (by linarith [one_le_edgeTesterTotalReps n ε])
      (h20T_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))).trans_eq (by
      rw [Real.log_mul (by linarith [le_max_right C_T 1])
        (pow_ne_zero 7 (div_pos hn_pos hε.1).ne'), Real.log_pow, Nat.cast_ofNat])
    have hdiv : Real.log (max C_T 1) / Real.log 2 ≤
        max (Real.log (max C_T 1) / Real.log 2) 0 * (L / Real.log 2) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hL1)
    have hmul := mul_le_mul_of_nonneg_right hdiv hlog2.le
    rw [div_mul_cancel₀ _ hlog2.ne', mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
    dsimp [C_log]; linarith
  have hinv_eta (w : ℕ) : (bucketEta n ε w)⁻¹ ≤ K₁ * R / (2 : ℝ) ^ w := by
    rw [bucketEta_def, inv_div, div_mul_eq_div_div, div_right_comm]
    exact div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (eight_n_div_bucketScale_sq_le hn hε)) (by positivity)
  have hblk (w : Fin (bucketMaxLevel n ε + 1)) :
      ((edgeTesterReps n ε w.1 * (1 + edgeTesterSampleCount n ε w.1) : ℕ) : ℝ) ≤
        C_blk * (L ^ 4 * R) := by
    have hm_le : (1 + edgeTesterSampleCount n ε w.1 : ℝ) ≤
        8 * C_log * K₁ * (L * R / (2 : ℝ) ^ w.1) + 3 * (L / Real.log 2) := by
      have hη_pos := bucketEta_pos hn hε.1 w.1
      have hceil := Nat.ceil_lt_add_one
        (a := 8 * Real.log (20 * (edgeTesterTotalReps n ε : ℝ)) / bucketEta n ε w.1)
        (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
          linarith [one_le_edgeTesterTotalReps n ε]))) hη_pos.le)
      rw [div_eq_mul_inv] at hceil
      have hmul := (mul_le_mul (mul_le_mul_of_nonneg_left hlog20T_le (by norm_num)) (hinv_eta w.1)
        (inv_nonneg.mpr hη_pos.le) (by positivity)).trans_eq (by ring :
          8 * (C_log * L) * (K₁ * R / (2 : ℝ) ^ w.1) = 8 * C_log * K₁ * (L * R / (2 : ℝ) ^ w.1))
      rw [edgeTesterSampleCount_def, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; linarith
    have h2w : (2 : ℝ) ^ w.1 ≤ 2 * K₁ * R :=
      (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp w.2)).trans h2W
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc (edgeTesterReps n ε w.1 : ℝ) * (1 + edgeTesterSampleCount n ε w.1 : ℝ)
        ≤ (P * L ^ 3 * (2 : ℝ) ^ w.1) *
            (8 * C_log * K₁ * (L * R / (2 : ℝ) ^ w.1) + 3 * (L / Real.log 2)) :=
          mul_le_mul (hrep_log w.1) hm_le (by positivity) (by positivity)
      _ = 8 * P * K₁ * C_log * (L ^ 4 * R) + (3 * P / Real.log 2) * L ^ 4 * (2 : ℝ) ^ w.1 := by
          field_simp [pow_ne_zero w.1 (by norm_num : (2 : ℝ) ≠ 0), hlog2.ne']
      _ ≤ 8 * P * K₁ * C_log * (L ^ 4 * R) + (3 * P / Real.log 2) * L ^ 4 * (2 * K₁ * R) := by
          gcongr
      _ = C_blk * (L ^ 4 * R) := by dsimp [C_blk]; ring
  rw [edgeTesterQueryBudget_of_two_le hn ε, Nat.cast_sum]
  calc ∑ w : Fin (bucketMaxLevel n ε + 1),
          ((edgeTesterReps n ε w.1 * (1 + edgeTesterSampleCount n ε w.1) : ℕ) : ℝ)
      ≤ ((bucketMaxLevel n ε : ℝ) + 1) * (C_blk * (L ^ 4 * R)) :=
        (Finset.sum_le_sum fun w _ ↦ hblk w).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add])
    _ ≤ (CW * L) * (C_blk * (L ^ 4 * R)) := by gcongr
    _ = CW * C_blk * (n : ℝ) * L ^ 6 / ε ^ 2 := by dsimp [R]; ring

/-! ### 3. Completeness Lemma (`algAcceptProb > 0.9` on Monotone Distributions) -/

private lemma ofVertexFinset_singleton_fin_one_eq_top (x : Fin 1 → Bool) :
    Subcube.ofVertexFinset x {0} = (⊤ : Subcube (Fin 1)) := by
  refine Subcube.eq_of_le_of_freeSet_eq le_top ?_
  rw [Subcube.freeSet_ofVertexFinset, Subcube.freeSet_top]; ext i; fin_cases i; simp

private lemma oneDim_exp_bound {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-2 * (oneDimSampleCount ε : ℝ) * (ε / 2) ^ 2) ≤ 1 / 20 := by
  have hceil : 2 / ε ^ 2 * Real.log 20 ≤ (oneDimSampleCount ε : ℝ) := by
    rw [oneDimSampleCount_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (2 / ε ^ 2 * Real.log 20)]
  have h1 := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ ε ^ 2 / 2)
  rw [show 2 / ε ^ 2 * Real.log 20 * (ε ^ 2 / 2) = Real.log 20 by field_simp [hε.ne']] at h1
  have hexp : -2 * (oneDimSampleCount ε : ℝ) * (ε / 2) ^ 2 ≤ -Real.log 20 := by linarith
  exact (Real.exp_le_exp.mpr hexp).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])

private lemma exp_neg_sampleCount_mul_eta_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (w : ℕ) :
    Real.exp (-(edgeTesterSampleCount n ε w : ℝ) * bucketEta n ε w / 8) ≤
      1 / (20 * (edgeTesterTotalReps n ε : ℝ)) := by
  have hη_pos := bucketEta_pos hn hε w; have hT_pos := one_le_edgeTesterTotalReps n ε
  have hceil : 8 * Real.log (20 * (edgeTesterTotalReps n ε : ℝ)) / bucketEta n ε w ≤
      (edgeTesterSampleCount n ε w : ℝ) := by
    rw [edgeTesterSampleCount_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (8 * Real.log (20 * (edgeTesterTotalReps n ε : ℝ)) / bucketEta n ε w)]
  have h1 := mul_le_mul_of_nonneg_right hceil hη_pos.le
  rw [div_mul_cancel₀ _ hη_pos.ne'] at h1
  have hexp : -(edgeTesterSampleCount n ε w : ℝ) * bucketEta n ε w / 8 ≤
      -Real.log (20 * (edgeTesterTotalReps n ε : ℝ)) := by linarith
  exact (Real.exp_le_exp.mpr hexp).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (by linarith), one_div])

/-- **Completeness Lemma** (`testing-monotonicity.tex:46-52`): every monotone hypercube
distribution is accepted by `edgeTesterAlg n ε` with probability strictly greater than `0.9`. -/
theorem algAcceptProb_edgeTesterAlg_gt_of_isMonotonePMF {n : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {p : PMF (Fin n → Bool)} (hp : IsMonotonePMF p) :
    (0.9 : ℝ) < algAcceptProb (edgeTesterAlg n ε) p := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [edgeTesterAlg, edgeTesterQueryBudget]
    rw [algAcceptProb_def, emptyDimAcceptAlg_def, PMF.pure_bind, SubcubeProg.eval_pure,
      PMF.toProbDist_apply, PMF.pure_apply]; norm_num
  · by_cases hn1 : n = 1
    · subst hn1; dsimp only [edgeTesterAlg, edgeTesterQueryBudget]
      have hmargin : ((p.map (fun z : Fin 1 → Bool ↦ !z 0)).toProbDist true) ≤ 1 / 2 := by
        have h0 := toProbDist_map_eval_subcubeCondPMF_singleton_false_le_half hp (fun _ ↦ false) 0
        rw [ofVertexFinset_singleton_fin_one_eq_top, subcubeCondPMF_top,
          toProbDist_map_eq_sum_filter] at h0
        rw [toProbDist_map_eq_sum_filter]; simpa [Bool.not_eq_true'] using h0
      have hrej_eq : algRejectProb (oneDimEdgeTester ε) p =
          ((prodPMF (fun _ : Fin (oneDimSampleCount ε) ↦ p)).map (fun S ↦
            decide ((oneDimSampleCount ε : ℝ) * (1 / 2 + ε / 2) <
              (countPred (fun z : Fin 1 → Bool ↦ !z 0) S : ℝ)))).toProbDist true := by
        rw [algRejectProb_def, oneDimEdgeTester_def, PMF.pure_bind, SubcubeProg.eval_map,
          eval_replicateSubcubeQuery, subcubeCondPMF_top, toProbDist_map_eq_sum_filter,
          toProbDist_map_eq_sum_filter]; congr 1; ext S; simp [coordFalseCount_apply]
      have hrej := hrej_eq ▸ (prob_countPred_gt_le (fun z : Fin 1 → Bool ↦ !z 0) p
        (oneDimSampleCount ε) (δ := ε / 2) (by linarith [hε.1]) hmargin).trans
        (oneDim_exp_bound hε.1)
      rw [algRejectProb_eq_one_sub_algAcceptProb] at hrej; linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
      dsimp only [edgeTesterAlg, edgeTesterQueryBudget]
      have hT_pos := one_le_edgeTesterTotalReps (k + 2) ε
      have hsum : ((edgeTesterBlockList (k + 2) (by omega) ε).map
            (fun a ↦ algRejectProb a.2 p)).sum ≤ 1 / 20 := by
        rw [edgeTesterBlockList, sum_algRejectProb_flatMap_replicate]
        refine (Finset.sum_le_sum fun (w : Fin (bucketMaxLevel (k + 2) ε + 1)) _ ↦
          mul_le_mul_of_nonneg_left ((algRejectProb_singleEdgeTest_le_of_isMonotonePMF
            (n := k + 2) (by omega) (bucketEta_pos (by omega) hε.1 w.1).le _ hp).trans
            (exp_neg_sampleCount_mul_eta_le (by omega) hε.1 w.1)) (Nat.cast_nonneg _)).trans_eq
          ?_
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← edgeTesterTotalReps_def]
        field_simp [(by linarith : (0 : ℝ) < edgeTesterTotalReps (k + 2) ε).ne']
      linarith [one_sub_sum_algRejectProb_le_algAcceptProb_seqAndList p
        (edgeTesterBlockList (k + 2) (by omega) ε)]

/-! ### 4. Soundness Lemma -/

private lemma half_add_eps_le_toProbDist_false_of_isEpsFarFromMonotone {ε : ℝ} (hε : 0 < ε)
    {p : PMF (Fin 1 → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    1 / 2 + ε ≤ (p.map (fun z : Fin 1 → Bool ↦ !z 0)).toProbDist true := by
  let x₀ : Fin 1 → Bool := fun _ ↦ false; let x₁ : Fin 1 → Bool := fun _ ↦ true
  have hx01 : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congr_fun h 0
  have hdec : ∀ z : Fin 1 → Bool, z = x₀ ∨ z = x₁ := fun z ↦ by
    cases hz : z 0 <;> [left; right] <;> ext i <;> fin_cases i <;> simp [x₀, x₁, hz]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {x₀, x₁} := by ext z; simp [hdec z]
  have hsum1 : p.toProbDist x₀ + p.toProbDist x₁ = 1 := by
    simpa [huniv, Finset.sum_pair hx01] using p.isProbDist_toProbDist.sum_eq_one
  have hgt : 1 / 2 < p.toProbDist x₀ := by
    by_contra! hle
    have hmono : IsMonotonePMF p := by
      rw [isMonotonePMF_iff]; intro a b hab
      rcases hdec a with rfl | rfl <;> rcases hdec b with rfl | rfl <;>
        [exact le_rfl; linarith; exact absurd (hab 0) (by decide); exact le_rfl]
    have h0 := isEpsFarFromMonotone_iff.mp hfar p hmono; rw [tvDistPMF_self] at h0; linarith
  have htv : tvDistPMF p (uniformCubePMF 1) = p.toProbDist x₀ - 1 / 2 := by
    rw [tvDistPMF_def, huniv, Finset.sum_pair hx01, toProbDist_uniformCubePMF,
      toProbDist_uniformCubePMF, pow_one, show p.toProbDist x₁ - 1 / 2 =
        -(p.toProbDist x₀ - 1 / 2) by linarith, abs_neg, abs_of_nonneg (by linarith)]; ring
  have hmap : (p.map (fun z : Fin 1 → Bool ↦ !z 0)).toProbDist true = p.toProbDist x₀ := by
    rw [toProbDist_map_eq_sum_filter, huniv, Finset.sum_filter, Finset.sum_pair hx01]
    simp [x₀, x₁]
  linarith [isEpsFarFromMonotone_iff.mp hfar (uniformCubePMF 1) (isMonotonePMF_uniformCubePMF 1)]

private lemma exists_bucket_good_edge_prob {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {p : PMF (Fin n → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    ∃ w₀ : Fin (bucketMaxLevel n ε + 1),
      1 / (4 * ((bucketMaxGamma n ε : ℝ) + 1) * ((bucketMaxLevel n ε : ℝ) + 1) ^ 2 *
          (2 : ℝ) ^ w₀.1) ≤
        ∑ x : Fin n → Bool, p.toProbDist x *
          (((Finset.univ.filter (fun i : Fin n ↦
            x i = false ∧ bucketEta n ε w₀.1 ≤ edgeRatio p x i)).card : ℝ) / (n : ℝ)) := by
  classical
  let A := bucketScale n ε; let h := bucketMaxGamma n ε; let W := bucketMaxLevel n ε
  have hA := bucketScale_pos hn hε.1; have hAne : A ≠ 0 := hA.ne'
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htal : A ≤ ∑ x : Fin n → Bool, p.toProbDist x * edgeGrad p x := by
    simpa [A, bucketScale_def, edgeGrad_def, edgeRatio_def] using
      sum_edge_ratio_ge_of_isEpsFarFromMonotone hn hfar
  have hcut1 : A / 2 ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ A / 2 ≤ edgeGrad p x),
        p.toProbDist x * edgeGrad p x :=
    threshold_discard_sum_ge Finset.univ p.toProbDist (edgeGrad p) (by positivity)
      (fun x _ ↦ p.toProbDist_nonneg x) htal (by rw [p.isProbDist_toProbDist.sum_eq_one, one_mul])
  have hbound1 : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      edgeGrad p x < (2 : ℝ) ^ (h + 1) * (A / 2) := fun x _ ↦ by
    have h1 : 4 * Real.sqrt n < (2 : ℝ) ^ (h + 1) * A := (div_lt_iff₀ hA).mp
      (two_pow_ceil_log_div_log_two_gt (by positivity : 0 < 4 * Real.sqrt n / A))
    linarith [edgeGrad_le_sqrt_dim p x, Real.sqrt_nonneg n,
      show (2 : ℝ) ^ (h + 1) * (A / 2) = (2 : ℝ) ^ (h + 1) * A / 2 by ring]
  obtain ⟨γ, hγ⟩ := dyadic_bucket_pigeonhole Finset.univ p.toProbDist (edgeGrad p) h
    (by positivity) (fun x _ ↦ p.toProbDist_nonneg x) hbound1 hcut1
  let B₁ : Finset (Fin n → Bool) := Finset.univ.filter (fun x ↦
    (2 : ℝ) ^ γ.1 * (A / 2) ≤ edgeGrad p x ∧ edgeGrad p x < (2 : ℝ) ^ (γ.1 + 1) * (A / 2))
  have hB₁_mass : 1 / (2 * ((h : ℝ) + 1) * (2 : ℝ) ^ γ.1) ≤ ∑ x ∈ B₁, p.toProbDist x :=
    (by field_simp [hAne] : 1 / (2 * ((h : ℝ) + 1) * (2 : ℝ) ^ γ.1) =
      (A / 2) / (2 * (A / 2) * ((h : ℝ) + 1) * (2 : ℝ) ^ γ.1)).trans_le hγ
  obtain ⟨x₀, hx₀⟩ : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hmt ↦ by
    rw [hmt, Finset.sum_empty] at hB₁_mass
    linarith [show (0 : ℝ) < 1 / (2 * ((h : ℝ) + 1) * (2 : ℝ) ^ γ.1) by positivity]
  have h8n : 8 * (n : ℝ) / A ^ 2 < (2 : ℝ) ^ (W + 1) :=
    two_pow_ceil_log_div_log_two_gt (by positivity : 0 < 8 * (n : ℝ) / A ^ 2)
  have h2γ_le_W : 2 * γ.1 ≤ W := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (((Finset.mem_filter.mp hx₀).2.1).trans (edgeGrad_le_sqrt_dim p x₀)) 2
    rw [Real.sq_sqrt hn_pos.le] at hsq
    have h4n : (2 : ℝ) ^ (2 * γ.1) ≤ 4 * (n : ℝ) / A ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hA), mul_comm 2, pow_mul]; linarith
    exact Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (h4n.trans_lt ((div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hA)).trans h8n)))
  let r : ℕ := W - 2 * γ.1
  let ξ : ℝ := (2 : ℝ) ^ (2 * γ.1) * A ^ 2 / 4; let a₀ : ℝ := ξ / (2 * (n : ℝ))
  have ha₀_pos : 0 < a₀ := by dsimp [a₀, ξ]; positivity
  let F (x : Fin n → Bool) := Finset.univ.filter (fun i : Fin n ↦ x i = false)
  have hcut2 (x : Fin n → Bool) (hx : x ∈ B₁) :
      a₀ ≤ ∑ i ∈ (F x).filter (fun i ↦ a₀ ≤ edgeRatio p x i), (n : ℝ)⁻¹ * edgeRatio p x i := by
    have hsq' := pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hx).2.1 2
    rw [edgeGrad_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ edgeRatio_nonneg p x _)] at hsq'
    have hsum_ge : ξ / (n : ℝ) ≤ ∑ i ∈ F x, (n : ℝ)⁻¹ * edgeRatio p x i := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((show ξ = ((2 : ℝ) ^ γ.1 * (A / 2)) ^ 2 by
        dsimp [ξ]; rw [mul_pow, ← pow_mul, mul_comm 2]; ring) ▸ hsq') (inv_nonneg.mpr hn_pos.le)
    have hmass : (∑ _ ∈ F x, (n : ℝ)⁻¹) * a₀ ≤ (ξ / (n : ℝ)) / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr
        (by exact_mod_cast (Finset.card_le_univ (F x)).trans_eq (Fintype.card_fin n)))
        ha₀_pos.le).trans_eq (by dsimp [a₀]; ring)
    exact (threshold_discard_sum_ge (F x) (fun _ ↦ (n : ℝ)⁻¹) (edgeRatio p x) ha₀_pos.le
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hsum_ge hmass).trans_eq' (by dsimp [a₀]; ring)
  let S : Finset ((Fin n → Bool) × Fin n) := (B₁ ×ˢ Finset.univ).filter (fun z ↦ z.1 z.2 = false)
  let wfn : (Fin n → Bool) × Fin n → ℝ := fun z ↦ p.toProbDist z.1 * (n : ℝ)⁻¹
  let vfn : (Fin n → Bool) × Fin n → ℝ := fun z ↦ edgeRatio p z.1 z.2
  have hw_nn : ∀ z ∈ S, 0 ≤ wfn z := fun z _ ↦
    mul_nonneg (p.toProbDist_nonneg z.1) (inv_nonneg.mpr hn_pos.le)
  have hbound2 : ∀ z ∈ S, vfn z < (2 : ℝ) ^ (r + 1) * a₀ := fun z _ ↦ by
    rw [show (2 : ℝ) ^ (r + 1) * a₀ =
        ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * γ.1)) * A ^ 2 / (8 * (n : ℝ)) by
      dsimp [a₀, ξ]; ring, ← pow_add, show r + 1 + 2 * γ.1 = W + 1 by dsimp [r]; omega]
    exact (edgeRatio_le_one p z.1 z.2).trans_lt
      ((one_lt_div (by positivity : 0 < 8 * (n : ℝ))).mpr ((div_lt_iff₀ (sq_pos_of_pos hA)).mp h8n))
  let C₂ : ℝ := (1 / (2 * ((h : ℝ) + 1) * (2 : ℝ) ^ γ.1)) * a₀
  have hsum2 : C₂ ≤ ∑ z ∈ S.filter (fun z ↦ a₀ ≤ vfn z), wfn z * vfn z := by
    refine (((mul_le_mul_of_nonneg_right hB₁_mass ha₀_pos.le).trans_eq
      (Finset.sum_mul _ _ _)).trans (Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_left (hcut2 x hx) (p.toProbDist_nonneg x))).trans_eq ?_
    symm; rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hxi : x i = false <;> by_cases ha : a₀ ≤ edgeRatio p x i <;>
        simp [vfn, wfn, hxi, ha, mul_assoc]
  obtain ⟨ℓ, hℓ⟩ := dyadic_bucket_pigeonhole S wfn vfn r ha₀_pos hw_nn hbound2 hsum2
  let w₀ : Fin (W + 1) := ⟨2 * γ.1 + ℓ.1, by dsimp [r] at ℓ; omega⟩
  refine ⟨w₀, ?_⟩
  have heta_eq : (2 : ℝ) ^ ℓ.1 * a₀ = bucketEta n ε w₀.1 := by
    dsimp [a₀, ξ, bucketEta]
    rw [← show (2 : ℝ) ^ ℓ.1 * (2 : ℝ) ^ (2 * γ.1) = (2 : ℝ) ^ w₀.1 by
      rw [← pow_add]; congr 1; simp [w₀]; omega]; ring
  have hrW' : (r : ℝ) + 1 ≤ ((W : ℝ) + 1) ^ 2 :=
    (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le W _) : (r : ℝ) + 1 ≤ (W : ℝ) + 1).trans
      (le_self_pow₀ (by linarith) (by norm_num))
  have h2le : (2 : ℝ) ^ (γ.1 + ℓ.1) ≤ (2 : ℝ) ^ w₀.1 :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [w₀]; omega)
  have hlb : 1 / (4 * ((h : ℝ) + 1) * ((W : ℝ) + 1) ^ 2 * (2 : ℝ) ^ w₀.1) ≤
      C₂ / (2 * a₀ * ((r : ℝ) + 1) * (2 : ℝ) ^ ℓ.1) := by
    rw [show C₂ / (2 * a₀ * ((r : ℝ) + 1) * (2 : ℝ) ^ ℓ.1) =
        1 / (4 * ((h : ℝ) + 1) * ((r : ℝ) + 1) * (2 : ℝ) ^ (γ.1 + ℓ.1)) by
      dsimp [C₂]; rw [pow_add]; field_simp [ha₀_pos.ne']; ring]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  refine hlb.trans (hℓ.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (t := (Finset.univ ×ˢ Finset.univ).filter
      (fun z : (Fin n → Bool) × Fin n ↦ z.1 z.2 = false ∧ bucketEta n ε w₀.1 ≤ vfn z))
    (fun z hz ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ] at hz ⊢
      exact ⟨⟨trivial, trivial⟩, hz.1.2, heta_eq ▸ hz.2.1⟩)
    fun z _ _ ↦ mul_nonneg (p.toProbDist_nonneg z.1) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_))
  rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hxi : x i = false ∧ bucketEta n ε w₀.1 ≤ edgeRatio p x i <;>
      simp [vfn, hxi, div_eq_mul_inv]

private lemma exp_neg_nineteen_twentieths_log_twenty_lt :
    Real.exp (-(19 / 20 : ℝ) * Real.log 20) < 1 / 10 := by
  have hu : (10 : ℝ) ^ (20 : ℕ) < (Real.exp ((19 / 20 : ℝ) * Real.log 20)) ^ (20 : ℕ) := by
    rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * ((19 / 20 : ℝ) * Real.log 20) =
      ((19 : ℕ) : ℝ) * Real.log 20 by push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  simpa [Real.exp_neg, one_div] using
    inv_strictAnti₀ (by norm_num) (lt_of_pow_lt_pow_left₀ 20 (Real.exp_pos _).le hu)

/-- **Soundness Lemma** (`testing-monotonicity.tex:54-85`):
every `ε`-far distribution (`ε ∈ (0, 1)`) is rejected by `edgeTesterAlg n ε` with probability
strictly greater than `0.9`. -/
theorem algRejectProb_edgeTesterAlg_gt_of_isEpsFarFromMonotone {n : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {p : PMF (Fin n → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    (0.9 : ℝ) < algRejectProb (edgeTesterAlg n ε) p := by
  by_cases hn0 : n = 0
  · subst hn0; exfalso
    have hmono : IsMonotonePMF p := by
      rw [isMonotonePMF_iff]; intro x y _; rw [Subsingleton.elim x y]
    have h0 := isEpsFarFromMonotone_iff.mp hfar p hmono; rw [tvDistPMF_self] at h0; linarith [hε.1]
  · by_cases hn1 : n = 1
    · subst hn1; dsimp only [edgeTesterAlg, edgeTesterQueryBudget]
      have hmargin := half_add_eps_le_toProbDist_false_of_isEpsFarFromMonotone hε.1 hfar
      have hacc_eq : algAcceptProb (oneDimEdgeTester ε) p =
          ((prodPMF (fun _ : Fin (oneDimSampleCount ε) ↦ p)).map (fun S ↦
            decide ((countPred (fun z : Fin 1 → Bool ↦ !z 0) S : ℝ) ≤
              (oneDimSampleCount ε : ℝ) * (1 / 2 + ε / 2)))).toProbDist true := by
        rw [algAcceptProb_def, oneDimEdgeTester_def, PMF.pure_bind, SubcubeProg.eval_map,
          eval_replicateSubcubeQuery, subcubeCondPMF_top]; congr 1; ext S
        simp [coordFalseCount_apply]
      have hacc := hacc_eq ▸ (prob_countPred_le_le (fun z : Fin 1 → Bool ↦ !z 0) p
        (oneDimSampleCount ε) (δ := ε / 2) (by linarith [hε.1]) (by linarith)).trans
        (oneDim_exp_bound hε.1)
      rw [algRejectProb_eq_one_sub_algAcceptProb]; linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
      dsimp only [edgeTesterAlg, edgeTesterQueryBudget]
      obtain ⟨w₀, hgood⟩ := exists_bucket_good_edge_prob (by omega : 2 ≤ k + 2) hε hfar
      let η := bucketEta (k + 2) ε w₀.1; let m := edgeTesterSampleCount (k + 2) ε w₀.1
      let t := edgeTesterReps (k + 2) ε w₀.1
      let ρ : ℝ := 1 / (4 * ((bucketMaxGamma (k + 2) ε : ℝ) + 1) *
        ((bucketMaxLevel (k + 2) ε : ℝ) + 1) ^ 2 * (2 : ℝ) ^ w₀.1)
      have hη_pos := bucketEta_pos (by omega : 2 ≤ k + 2) hε.1 w₀.1
      have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
      have h1m : (19 / 20 : ℝ) ≤ 1 - Real.exp (-(m : ℝ) * η / 8) := by
        have hle : 1 / (20 * (edgeTesterTotalReps (k + 2) ε : ℝ)) ≤ 1 / 20 :=
          one_div_le_one_div_of_le (by norm_num)
            (by linarith [one_le_edgeTesterTotalReps (k + 2) ε])
        linarith [(exp_neg_sampleCount_mul_eta_le (by omega : 2 ≤ k + 2) hε.1 w₀.1).trans hle]
      have hacc_single : algAcceptProb (singleEdgeTest (k + 2) (by omega) η m) p ≤
          Real.exp (-(19 / 20 : ℝ) * ρ) := by
        have hrej : (19 / 20 : ℝ) * ρ ≤ algRejectProb (singleEdgeTest (k + 2) (by omega) η m) p :=
          ((mul_le_mul_of_nonneg_left h1m hρ_pos.le).trans
            (algRejectProb_singleEdgeTest_ge_of_good_prob (by omega : 0 < k + 2)
              hη_pos m hgood)).trans_eq' (by ring)
        rw [algRejectProb_eq_one_sub_algAcceptProb] at hrej
        linarith [Real.add_one_le_exp (-(19 / 20 : ℝ) * ρ)]
      have ht_ge : Real.log 20 ≤ (t : ℝ) * ρ := by
        have hceil := Nat.le_ceil (4 * ((bucketMaxGamma (k + 2) ε : ℝ) + 1) *
          ((bucketMaxLevel (k + 2) ε : ℝ) + 1) ^ 2 * (2 : ℝ) ^ w₀.1 * Real.log 20)
        refine (div_le_iff₀ hρ_pos).mp ?_
        dsimp [t, ρ]; rw [edgeTesterReps_def, Nat.cast_add, Nat.cast_one, div_div_eq_mul_div,
          div_one, mul_comm]; linarith
      have hexp_t : (algAcceptProb (singleEdgeTest (k + 2) (by omega) η m) p) ^ t < 1 / 10 :=
        calc (algAcceptProb (singleEdgeTest (k + 2) (by omega) η m) p) ^ t
            ≤ (Real.exp (-(19 / 20 : ℝ) * ρ)) ^ t :=
              pow_le_pow_left₀ (algAcceptProb_nonneg _ _) hacc_single t
          _ = Real.exp (-(t : ℝ) * ((19 / 20 : ℝ) * ρ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(19 / 20 : ℝ) * Real.log 20) := Real.exp_le_exp.mpr (by nlinarith)
          _ < 1 / 10 := exp_neg_nineteen_twentieths_log_twenty_lt
      have hacc_all :
          algAcceptProb (seqAndList (edgeTesterBlockList (k + 2) (by omega) ε)) p < 1 / 10 := by
        dsimp only [edgeTesterBlockList]
        exact (algAcceptProb_seqAndList_flatMap_replicate_le p _ _ _ w₀).trans_lt hexp_t
      rw [algRejectProb_eq_one_sub_algAcceptProb]; linarith

/-! ### 5. Main Theorems -/

theorem isMonotonicityTester_edgeTesterAlg (n : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsMonotonicityTester (edgeTesterAlg n ε) ε 0.9 := isMonotonicityTester_iff.mpr
  ⟨fun _ hp ↦ (algAcceptProb_edgeTesterAlg_gt_of_isMonotonePMF hε hp).le,
   fun _ hfar ↦ (algRejectProb_edgeTesterAlg_gt_of_isEpsFarFromMonotone hε hfar).le⟩

theorem isStrictMonotonicityTester_edgeTesterAlg (n : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictMonotonicityTester (edgeTesterAlg n ε) ε 0.9 := isStrictMonotonicityTester_iff.mpr
  ⟨fun _ hp ↦ algAcceptProb_edgeTesterAlg_gt_of_isMonotonePMF hε hp,
   fun _ hfar ↦ algRejectProb_edgeTesterAlg_gt_of_isEpsFarFromMonotone hε hfar⟩

theorem isStrictMonotonicityTester_two_thirds_edgeTesterAlg (n : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictMonotonicityTester (edgeTesterAlg n ε) ε (2 / 3) := isStrictMonotonicityTester_iff.mpr
  ⟨fun _ hp ↦ by linarith [algAcceptProb_edgeTesterAlg_gt_of_isMonotonePMF hε hp],
   fun _ hfar ↦ by linarith [algRejectProb_edgeTesterAlg_gt_of_isEpsFarFromMonotone hε hfar]⟩

/-- **Theorem `\label{thm:mon-ub}`** (`testing-monotonicity.tex:6-12`) & **Theorem
`\label{thm:intro-ub}`** (`intro.tex:48-50`): for all `n ≥ 2` and `ε ∈ (0, 1)`, there exists a
coordinate-oracle subcube conditioning algorithm using at most `C * n * (log (n / ε))^6 / ε^2`
queries that is both an `(ε, 0.9)`-monotonicity tester and a strict `(ε, 2 / 3)`-monotonicity
tester. -/
theorem monotonicity_testing_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) * (Real.log ((n : ℝ) / ε)) ^ 6 / ε ^ 2 ∧
        ∃ A : RandSubcubeAlg n q, IsCoordOracleAlg A ∧ IsMonotonicityTester A ε 0.9 ∧
          IsStrictMonotonicityTester A ε (2 / 3) := by
  obtain ⟨C, hC, hbd⟩ := edgeTesterQueryBudget_le_of_two_le
  exact ⟨C, hC, fun n hn ε hε ↦ ⟨edgeTesterQueryBudget n ε, hbd n hn ε hε, edgeTesterAlg n ε,
    isCoordOracleAlg_edgeTesterAlg n ε, isMonotonicityTester_edgeTesterAlg n hε,
    isStrictMonotonicityTester_two_thirds_edgeTesterAlg n hε⟩⟩

/-- All-dimension monotonicity testing upper bound valid for every `n : ℕ` (`n = 0, 1` and
`n ≥ 2`) and `ε ∈ (0, 1)`. -/
theorem monotonicity_testing_upper_bound_all_dim :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ q : ℕ, (q : ℝ) ≤
          C * (max (n : ℝ) 1) * (Real.log ((max (n : ℝ) 2) / ε)) ^ 6 / ε ^ 2 ∧
        ∃ A : RandSubcubeAlg n q, IsCoordOracleAlg A ∧ IsMonotonicityTester A ε 0.9 ∧
          IsStrictMonotonicityTester A ε (2 / 3) := by
  obtain ⟨C₀, hC₀, hbd⟩ := edgeTesterQueryBudget_le_of_two_le
  let C : ℝ := max C₀ (64 * (2 * Real.log 20 + 2))
  refine ⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), fun n ε hε ↦
    ⟨edgeTesterQueryBudget n ε, ?_, edgeTesterAlg n ε, isCoordOracleAlg_edgeTesterAlg n ε,
      isMonotonicityTester_edgeTesterAlg n hε,
      isStrictMonotonicityTester_two_thirds_edgeTesterAlg n hε⟩⟩
  by_cases hn : 2 ≤ n
  · rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ n)), max_eq_left (by exact_mod_cast hn)]
    have hpow : 0 ≤ (Real.log ((n : ℝ) / ε)) ^ 6 := Even.pow_nonneg (by decide) _
    exact (hbd n hn ε hε).trans (by gcongr; exact le_max_left _ _)
  · have hn_le : n ≤ 1 := by omega
    rw [max_eq_right (by exact_mod_cast hn_le),
      max_eq_right (by exact_mod_cast (by omega : n ≤ 2)), mul_one]
    have hL := half_lt_log_two.trans_le (log_div_eps_ge_log_two (by omega : 2 ≤ 2) hε)
    have hpow : (1 / 64 : ℝ) ≤ (Real.log ((2 : ℝ) / ε)) ^ 6 :=
      (by norm_num : (1 / 64 : ℝ) = (1 / 2 : ℝ) ^ 6).trans_le
        (pow_le_pow_left₀ (by norm_num) hL.le 6)
    have hlog20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
    calc (edgeTesterQueryBudget n ε : ℝ)
        ≤ (2 * Real.log 20 + 2) / ε ^ 2 := edgeTesterQueryBudget_le_of_le_one hn_le hε
      _ = (64 * (2 * Real.log 20 + 2)) * (1 / 64) / ε ^ 2 := by ring
      _ ≤ C * (Real.log ((2 : ℝ) / ε)) ^ 6 / ε ^ 2 := by gcongr; exact le_max_right _ _

/-! ### 6. High-Confidence (`0.99`) Majority-Vote Amplification -/

private noncomputable def replicateBoolProg {n q : ℕ} (A : RandSubcubeAlg n q) :
    (k : ℕ) → PMF (SubcubeProg n (Fin k → Bool) (k * q))
  | 0 =>
    (PMF.pure (SubcubeProg.pure Fin.elim0)).map
      (SubcubeProg.weaken (Nat.zero_mul q).symm.le)
  | k + 1 =>
    (bindRandSubcubeProg A
      (fun b ↦ (replicateBoolProg A k).map (SubcubeProg.map (Fin.cons b)))).map
      (SubcubeProg.weaken ((Nat.succ_mul k q).trans (Nat.add_comm _ _)).symm.le)

private def majFivePred (v : Fin 5 → Bool) : Bool :=
  decide (3 ≤ (Finset.univ.filter fun j : Fin 5 ↦ v j = true).card)

private noncomputable def majFiveAlg {n q : ℕ} (A : RandSubcubeAlg n q) :
    RandSubcubeAlg n (5 * q) :=
  (replicateBoolProg A 5).map (SubcubeProg.map majFivePred)

private lemma isCoordOracleProg_replicateBoolProg {n q : ℕ} {A : RandSubcubeAlg n q}
    (hA : IsCoordOracleAlg A) :
    ∀ (k : ℕ) (P : SubcubeProg n (Fin k → Bool) (k * q)),
      P ∈ (replicateBoolProg A k).support → IsCoordOracleProg P
  | 0, P, hP => by
    rw [replicateBoolProg, PMF.mem_support_map_iff] at hP
    obtain ⟨P₀, hP₀, rfl⟩ := hP
    rw [PMF.support_pure, Set.mem_singleton_iff] at hP₀
    subst hP₀; rw [isCoordOracleProg_weaken]; exact isCoordOracleProg_pure Fin.elim0
  | k + 1, P, hP => by
    rw [replicateBoolProg, PMF.mem_support_map_iff] at hP
    obtain ⟨P₀, hP₀, rfl⟩ := hP
    rw [isCoordOracleProg_weaken]
    refine isCoordOracleProg_mem_support_bindRandSubcubeProg
      (isCoordOracleAlg_iff.mp hA) (fun b P₂ hP₂ ↦ ?_) P₀ hP₀
    rw [PMF.mem_support_map_iff] at hP₂
    obtain ⟨P₁, hP₁, rfl⟩ := hP₂
    rw [isCoordOracleProg_map]
    exact isCoordOracleProg_replicateBoolProg hA k P₁ hP₁

private lemma isCoordOracleAlg_majFiveAlg {n q : ℕ} {A : RandSubcubeAlg n q}
    (hA : IsCoordOracleAlg A) : IsCoordOracleAlg (majFiveAlg A) := by
  rw [isCoordOracleAlg_iff]; intro T hT
  rw [majFiveAlg, PMF.mem_support_map_iff] at hT
  obtain ⟨P, hP, rfl⟩ := hT
  rw [isCoordOracleProg_map]
  exact isCoordOracleProg_replicateBoolProg hA 5 P hP

private lemma bind_eval_replicateBoolProg {n q : ℕ} (A : RandSubcubeAlg n q)
    (p : PMF (Fin n → Bool)) :
    ∀ k : ℕ, (replicateBoolProg A k).bind (·.eval p) =
      prodPMF (fun _ : Fin k ↦ A.bind (·.eval p))
  | 0 => by
    rw [replicateBoolProg, PMF.bind_map, PMF.pure_bind]
    simp only [Function.comp_def, SubcubeProg.eval_weaken, SubcubeProg.eval_pure,
      prodPMF_fin_zero]
  | k + 1 => by
    rw [replicateBoolProg, PMF.bind_map]
    simp_rw [Function.comp_def, SubcubeProg.eval_weaken]
    rw [bind_eval_bindRandSubcubeProg, prodPMF_fin_succ]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [PMF.bind_map]
    simp_rw [Function.comp_def, SubcubeProg.eval_map]
    rw [← PMF.map_bind, bind_eval_replicateBoolProg A p k]

private lemma bind_eval_majFiveAlg {n q : ℕ} (A : RandSubcubeAlg n q)
    (p : PMF (Fin n → Bool)) :
    (majFiveAlg A).bind (·.eval p) =
      (prodPMF (fun _ : Fin 5 ↦ A.bind (·.eval p))).map majFivePred := by
  rw [majFiveAlg, PMF.bind_map]
  simp_rw [Function.comp_def, SubcubeProg.eval_map]
  rw [← PMF.map_bind, bind_eval_replicateBoolProg]

private lemma sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ v : Fin (n + 1) → Bool, f v) =
      (∑ v : Fin n → Bool, f (Fin.cons true v)) +
        (∑ v : Fin n → Bool, f (Fin.cons false v)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private lemma sum_fin_zero_bool (f : (Fin 0 → Bool) → ℝ) :
    (∑ v : Fin 0 → Bool, f v) = f Fin.elim0 := by
  rw [Fintype.sum_unique]
  rfl

private lemma fin5_cons_prod (Q : PMF Bool) (x₀ x₁ x₂ x₃ x₄ : Bool) (y : Fin 0 → Bool) :
    (prodPMF (fun _ : Fin 5 ↦ Q)).toProbDist
      (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ (Fin.cons x₃ (Fin.cons x₄ y))))) =
      Q.toProbDist x₀ * Q.toProbDist x₁ * Q.toProbDist x₂ *
        Q.toProbDist x₃ * Q.toProbDist x₄ := by
  rw [toProbDist_prodPMF, prodTypeDist_apply, Fin.prod_univ_five]
  rfl

private lemma fin5_cons_maj (x₀ x₁ x₂ x₃ x₄ : Bool) (y : Fin 0 → Bool) :
    majFivePred
      (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ (Fin.cons x₃ (Fin.cons x₄ y))))) =
      decide (3 ≤ (if x₀ then 1 else 0) + (if x₁ then 1 else 0) +
        (if x₂ then 1 else 0) + (if x₃ then 1 else 0) + (if x₄ then 1 else 0)) := by
  rw [majFivePred, Finset.card_filter, Fin.sum_univ_five]
  rfl

private lemma toProbDist_map_majFivePred_prodPMF (Q : PMF Bool) :
    ((prodPMF (fun _ : Fin 5 ↦ Q)).map majFivePred).toProbDist true =
      (Q.toProbDist true) ^ 3 *
        (6 * (Q.toProbDist true) ^ 2 - 15 * (Q.toProbDist true) + 10) := by
  have hf : Q.toProbDist false = 1 - Q.toProbDist true := by
    have h1 : Q.toProbDist true + Q.toProbDist false = 1 := by
      simpa [Fintype.sum_bool] using Q.isProbDist_toProbDist.sum_eq_one
    linarith
  rw [toProbDist_map_eq_sum_filter, Finset.sum_filter, sum_fin_succ_bool]
  simp_rw [sum_fin_succ_bool, sum_fin_zero_bool, fin5_cons_maj, fin5_cons_prod]
  norm_num
  rw [PMF.toProbDist_apply, PMF.toProbDist_apply] at hf
  rw [hf]
  ring

private lemma algAcceptProb_majFiveAlg {n q : ℕ} (A : RandSubcubeAlg n q)
    (p : PMF (Fin n → Bool)) :
    algAcceptProb (majFiveAlg A) p =
      (algAcceptProb A p) ^ 3 *
        (6 * (algAcceptProb A p) ^ 2 - 15 * (algAcceptProb A p) + 10) := by
  rw [algAcceptProb_def, bind_eval_majFiveAlg, toProbDist_map_majFivePred_prodPMF,
    ← algAcceptProb_def]

private lemma algRejectProb_majFiveAlg {n q : ℕ} (A : RandSubcubeAlg n q)
    (p : PMF (Fin n → Bool)) :
    algRejectProb (majFiveAlg A) p =
      (algRejectProb A p) ^ 3 *
        (6 * (algRejectProb A p) ^ 2 - 15 * (algRejectProb A p) + 10) := by
  rw [algRejectProb_eq_one_sub_algAcceptProb, algAcceptProb_majFiveAlg]
  have ha : algAcceptProb A p = 1 - algRejectProb A p := by
    linarith [algRejectProb_eq_one_sub_algAcceptProb A p]
  rw [ha]
  ring

private lemma point99_lt_majFivePoly {x : ℝ} (hx0 : (0.9 : ℝ) < x) (hx1 : x ≤ 1) :
    (0.99 : ℝ) < x ^ 3 * (6 * x ^ 2 - 15 * x + 10) := by
  set t : ℝ := 1 - x
  have ht0 : 0 ≤ t := sub_nonneg.mpr hx1
  have ht10 : t < 1 / 10 := by dsimp [t]; linarith
  have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have ht3_lt : t ^ 3 < 1 / 1000 := by
    calc t ^ 3 < (1 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ ht10 ht0 three_ne_zero
      _ = 1 / 1000 := by norm_num
  have hpoly_le : 10 - 15 * t + 6 * t ^ 2 ≤ 10 := by nlinarith
  have hprod_lt : t ^ 3 * (10 - 15 * t + 6 * t ^ 2) < 1 / 100 := by
    calc t ^ 3 * (10 - 15 * t + 6 * t ^ 2)
        ≤ t ^ 3 * 10 := mul_le_mul_of_nonneg_left hpoly_le ht3_nn
      _ < (1 / 1000) * 10 := by linarith
      _ = 1 / 100 := by norm_num
  have hid :
      x ^ 3 * (6 * x ^ 2 - 15 * x + 10) = 1 - t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := by
    dsimp [t]; ring
  linarith

/-- Intended-domain non-vacuity witness for high-confidence monotonicity testers: for every
dimension `n : ℕ` and proximity parameter `ε ∈ Set.Ioo (0 : ℝ) 1`, there exist a query budget `q`
and a coordinate-oracle algorithm `A : RandSubcubeAlg n q` that is a strict `(ε, 0.99)`-monotonicity
tester (and hence an `(ε, 0.99)`-monotonicity tester). -/
theorem exists_isStrictMonotonicityTester_point99 (n : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (q : ℕ) (A : RandSubcubeAlg n q),
      IsCoordOracleAlg A ∧ IsStrictMonotonicityTester A ε 0.99 ∧
        IsMonotonicityTester A ε 0.99 := by
  have hstrict : IsStrictMonotonicityTester (majFiveAlg (edgeTesterAlg n ε)) ε 0.99 := by
    rw [isStrictMonotonicityTester_iff]
    refine ⟨fun p hp ↦ ?_, fun p hfar ↦ ?_⟩
    · rw [algAcceptProb_majFiveAlg]
      exact point99_lt_majFivePoly (algAcceptProb_edgeTesterAlg_gt_of_isMonotonePMF hε hp)
        (algAcceptProb_le_one _ _)
    · rw [algRejectProb_majFiveAlg]
      exact point99_lt_majFivePoly
        (algRejectProb_edgeTesterAlg_gt_of_isEpsFarFromMonotone hε hfar)
        (by rw [algRejectProb_eq_one_sub_algAcceptProb]
            linarith [algAcceptProb_nonneg (edgeTesterAlg n ε) p])
  exact ⟨5 * edgeTesterQueryBudget n ε, majFiveAlg (edgeTesterAlg n ε),
    isCoordOracleAlg_majFiveAlg (isCoordOracleAlg_edgeTesterAlg n ε),
    hstrict, hstrict.isMonotonicityTester⟩

end Papers.arxiv_2502_16355
