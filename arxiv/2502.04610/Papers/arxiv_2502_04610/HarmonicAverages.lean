module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kwietniak, Jian Li, Habibeh
   Pourmand, "A note on logarithmic mean equicontinuity", arXiv:2502.04610,
   https://arxiv.org/abs/2502.04610, DOI: https://doi.org/10.1007/s10884-025-10457-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.BesicovitchMetric
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Harmonic Averages, Summation by Parts, and Logarithmic Orbit Pseudometrics

Foundational harmonic-averaging infrastructure under standard Lean axioms for
Dominik Kwietniak, Jian Li, and Habibeh Pourmand, *A note on logarithmic mean equicontinuity*
(`arXiv:2502.04610v2`, `Log-mean-equi20250825.tex`):

1. **Real harmonic numbers**: real cast expansion, positivity, monotonicity, divergence to `+∞`,
   and reciprocal convergence to `0` for `harmonic : ℕ → ℚ`.
2. **Harmonic sequence averages and summation by parts**: `harmonicAverage`, exact
   summation-by-parts decomposition in terms of Cesàro averages with unit total weight, Toeplitz
   convergence from Cesàro convergence without boundedness hypotheses on the underlying sequence,
   and `liminf`/`limsup` comparison for bounded real sequences.
3. **Harmonic Birkhoff averages and shift telescoping**: `harmonicBirkhoffAverage`,
   continuity, quantitative shift-difference bound `≤ H_n⁻¹ * 3 * M` for bounded observables,
   uniform shift convergence to `0` (including along arbitrary point and horizon sequences), and
   convergence transfer from `birkhoffAverage`.
4. **Logarithmic Besicovitch and orbit pseudometrics**: `logBesicovitchDist` and
   `orbitLogMeanDist`, pseudometric axioms on bounded spaces, domination by
   `Dynamics.orbitBesicovitchDist`, `liminf` lower bounds for pairwise orbit distances, and shift
   invariance for both `orbitLogMeanDist` and `Dynamics.orbitBesicovitchDist`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2502_04610`:

- **Real harmonic number helpers**:
  `harmonic_cast_eq_sum_range`, `harmonic_cast_succ`, `harmonic_cast_one`,
  `harmonic_cast_nonneg`, `harmonic_cast_pos`, `harmonic_cast_ne_zero`, `harmonic_cast_mono`,
  `harmonic_cast_strictMono`, `tendsto_harmonic_atTop`, `tendsto_inv_harmonic_atTop`.
- **Harmonic sequence averages & summation by parts**:
  `harmonicAverage`, `harmonicAverage_def`, `harmonicAverage_zero`, `harmonicAverage_zero_left`,
  `harmonicAverage_one`, `harmonicAverage_const`, `harmonicAverage_add`, `harmonicAverage_fun_add`,
  `harmonicAverage_neg`, `harmonicAverage_sub`, `harmonicAverage_fun_sub`, `harmonicAverage_smul`,
  `harmonicAverage_mul_left`, `harmonicAverage_nonneg`, `harmonicAverage_mono`,
  `abs_harmonicAverage_le_harmonicAverage_abs`, `abs_harmonicAverage_le`,
  `harmonicAverage_weights_sum_eq_one`, `harmonicAverage_eq_sum_by_parts`,
  `tendsto_harmonicAverage_of_tendsto_cesaro`, `isBounded_range_cesaro_of_isBounded`,
  `isBounded_range_harmonicAverage`, `isBoundedUnder_le_cesaro`, `isCoboundedUnder_le_cesaro`,
  `isBoundedUnder_ge_cesaro`, `isCoboundedUnder_ge_cesaro`, `isBoundedUnder_le_harmonicAverage`,
  `isCoboundedUnder_le_harmonicAverage`, `isBoundedUnder_ge_harmonicAverage`,
  `isCoboundedUnder_ge_harmonicAverage`, `liminf_cesaro_le_liminf_harmonicAverage`,
  `liminf_harmonicAverage_le_limsup_harmonicAverage`, `limsup_harmonicAverage_le_limsup_cesaro`,
  `liminf_cesaro_le_harmonicAverage_le_limsup_cesaro`.
- **Harmonic Birkhoff averages & shift telescoping**:
  `harmonicBirkhoffAverage`, `harmonicBirkhoffAverage_def`, `harmonicBirkhoffAverage_eq_sum`,
  `harmonicBirkhoffAverage_zero`, `harmonicBirkhoffAverage_zero_left`,
  `harmonicBirkhoffAverage_one`, `harmonicBirkhoffAverage_const`,
  `harmonicBirkhoffAverage_comp_apply`,
  `harmonicBirkhoffAverage_of_comp_eq`, `harmonicBirkhoffAverage_add`,
  `harmonicBirkhoffAverage_neg`, `harmonicBirkhoffAverage_sub`, `harmonicBirkhoffAverage_smul`,
  `harmonicBirkhoffAverage_mul_left`, `harmonicBirkhoffAverage_mono`,
  `abs_harmonicBirkhoffAverage_le`, `continuous_harmonicBirkhoffAverage`,
  `harmonicBirkhoffAverage_eq_sum_by_parts`, `abs_harmonicBirkhoffAverage_sub_comp_le`,
  `abs_harmonicBirkhoffAverage_sub_apply_le`,
  `tendstoUniformly_harmonicBirkhoffAverage_sub_comp`,
  `tendsto_harmonicBirkhoffAverage_sub_comp`,
  `tendsto_harmonicBirkhoffAverage_sub_comp_along`,
  `tendsto_harmonicBirkhoffAverage_sub_apply_along`,
  `tendsto_harmonicBirkhoffAverage_of_tendsto_birkhoffAverage`,
  `abs_harmonicBirkhoffAverage_sub_le_of_dist_le`, `harmonicBirkhoffAverage_prodMap_dist`.
- **Logarithmic Besicovitch & orbit pseudometrics**:
  `logBesicovitchDist`, `logBesicovitchDist_def`, `logBesicovitchDist_nonneg`,
  `logBesicovitchDist_self`, `logBesicovitchDist_comm`, `logBesicovitchDist_le_diam`,
  `logBesicovitchDist_triangle`, `logBesicovitchDist_le_besicovitchDist`, `orbitLogMeanDist`,
  `orbitLogMeanDist_def`, `orbitLogMeanDist_eq_limsup`, `orbitLogMeanDist_nonneg`,
  `orbitLogMeanDist_self`, `orbitLogMeanDist_comm`, `orbitLogMeanDist_le_diam`,
  `orbitLogMeanDist_triangle`, `orbitLogMeanDist_le_orbitBesicovitchDist`,
  `liminf_cesaro_dist_le_liminf_harmonic_dist`, `liminf_harmonic_dist_le_orbitLogMeanDist`,
  `orbitLogMeanDist_eq_of_tendsto`, `orbitBesicovitchDist_eq_of_tendsto`,
  `logBesicovitchDist_shift`, `besicovitchDist_shift`, `orbitLogMeanDist_apply`,
  `orbitLogMeanDist_iterate`, `orbitBesicovitchDist_apply`, `orbitBesicovitchDist_iterate`.

## Source correspondence

Corresponds to `Log-mean-equi20250825.tex`:
- Section 1 (`lines 123–135`) & Section 3 (`lines 525–540`): logarithmic mean distance
  `logBesicovitchDist`, `orbitLogMeanDist`, and comparison
  `orbitLogMeanDist_le_orbitBesicovitchDist` (`\label{rem:log-mean-eq}`).
- Section 2 (`lines 288–308`): real harmonic numbers, summation-by-parts identity
  `harmonicAverage_eq_sum_by_parts`, weight normalization
  `harmonicAverage_weights_sum_eq_one`, Toeplitz convergence
  `tendsto_harmonicAverage_of_tendsto_cesaro` (used in `\label{prop:ergodic-log-mean}`),
  and `\label{lem:log-mean-seq}` (`liminf_cesaro_le_liminf_harmonicAverage`,
  `liminf_harmonicAverage_le_limsup_harmonicAverage`,
  `limsup_harmonicAverage_le_limsup_cesaro`,
  `liminf_cesaro_le_harmonicAverage_le_limsup_cesaro`).
- Section 2 (`lines 336–357`, proof of `\label{lem:vlogT-seq}` & Remark on `lines 377–380`):
  `harmonicBirkhoffAverage`, `abs_harmonicBirkhoffAverage_sub_comp_le`,
  `tendstoUniformly_harmonicBirkhoffAverage_sub_comp`, and
  `tendsto_harmonicBirkhoffAverage_sub_comp_along`.
- Section 3 (`lines 553–557`, `\label{ineq:star}`):
  `abs_harmonicBirkhoffAverage_sub_le_of_dist_le`.
- Section 4 (`lines 721–805`, proof of `\label{prop:mu-mean-sen}`):
  `liminf_cesaro_dist_le_liminf_harmonic_dist`,
  `liminf_harmonic_dist_le_orbitLogMeanDist`, and shift invariance
  `orbitLogMeanDist_apply`, `orbitLogMeanDist_iterate`,
  `orbitBesicovitchDist_apply`, `orbitBesicovitchDist_iterate`.
-/

@[expose] public section

namespace Papers.arxiv_2502_04610

open Dynamics Filter
open scoped Topology

/-! ### 1. Real Harmonic Number Helpers -/

section HarmonicHelpers

/-- Real-cast expansion `(harmonic n : ℝ) = ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹`. -/
theorem harmonic_cast_eq_sum_range (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ := by
  unfold harmonic
  push_cast
  rfl

/-- Recurrence `(harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℝ))⁻¹`. -/
theorem harmonic_cast_succ (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℝ))⁻¹ := by
  rw [harmonic_succ]
  push_cast
  rfl

/-- Base evaluation `(harmonic 1 : ℝ) = 1`. -/
theorem harmonic_cast_one : (harmonic 1 : ℝ) = 1 := by
  rw [harmonic_cast_eq_sum_range, Finset.sum_range_one]
  norm_num

/-- Nonnegativity of the real-cast harmonic numbers `(harmonic n : ℝ)`. -/
theorem harmonic_cast_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [harmonic_cast_eq_sum_range]
  exact Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by positivity)

/-- Strict positivity `0 < (harmonic n : ℝ)` for every `0 < n`. -/
theorem harmonic_cast_pos {n : ℕ} (hn : 0 < n) : 0 < (harmonic n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [harmonic_cast_succ]
  exact add_pos_of_nonneg_of_pos (harmonic_cast_nonneg m) (inv_pos.mpr (by positivity))

/-- Nonvanishing `(harmonic n : ℝ) ≠ 0` for every `0 < n`. -/
theorem harmonic_cast_ne_zero {n : ℕ} (hn : 0 < n) : (harmonic n : ℝ) ≠ 0 :=
  (harmonic_cast_pos hn).ne'

/-- Monotonicity of `n ↦ (harmonic n : ℝ)`. -/
theorem harmonic_cast_mono : Monotone (fun n : ℕ ↦ (harmonic n : ℝ)) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [harmonic_cast_succ]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))

/-- Strict monotonicity of `n ↦ (harmonic n : ℝ)`. -/
theorem harmonic_cast_strictMono : StrictMono (fun n : ℕ ↦ (harmonic n : ℝ)) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [harmonic_cast_succ]
    exact lt_add_of_pos_right _ (inv_pos.mpr (by positivity))

/-- Divergence of the harmonic numbers `(harmonic n : ℝ) → +∞` as `n → ∞`. -/
theorem tendsto_harmonic_atTop : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ↑(n + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_atTop_mono log_add_one_le_harmonic hlog

/-- Convergence of the reciprocal harmonic numbers `(harmonic n : ℝ)⁻¹ → 0` as `n → ∞`. -/
theorem tendsto_inv_harmonic_atTop : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_harmonic_atTop

end HarmonicHelpers

/-! ### 2. Harmonic Sequence Averages and Summation by Parts -/

section HarmonicAverage

/-- The `n`-th harmonic (logarithmic) average `(harmonic n)⁻¹ * ∑_{k < n} (k + 1)⁻¹ * x k`
of a real sequence `x : ℕ → ℝ`. -/
noncomputable def harmonicAverage (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * x k

/-- Definitional unfolding of `harmonicAverage`. -/
theorem harmonicAverage_def (x : ℕ → ℝ) (n : ℕ) :
    harmonicAverage x n = (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * x k := rfl

/-- At horizon `n = 0`, `harmonicAverage` vanishes. -/
@[simp, grind =] theorem harmonicAverage_zero (x : ℕ → ℝ) : harmonicAverage x 0 = 0 := by
  simp [harmonicAverage_def]

/-- The harmonic average of the zero sequence `0 : ℕ → ℝ` vanishes for every `n`. -/
@[simp, grind =] theorem harmonicAverage_zero_left (n : ℕ) :
    harmonicAverage (0 : ℕ → ℝ) n = 0 := by
  simp [harmonicAverage_def]

/-- At horizon `n = 1`, `harmonicAverage x 1 = x 0`. -/
@[simp, grind =] theorem harmonicAverage_one (x : ℕ → ℝ) : harmonicAverage x 1 = x 0 := by
  simp [harmonicAverage_def]

/-- For `0 < n`, the harmonic average of a constant sequence `fun _ ↦ c` equals `c`. -/
@[simp] theorem harmonicAverage_const (c : ℝ) {n : ℕ} (hn : 0 < n) :
    harmonicAverage (fun _ ↦ c) n = c := by
  rw [harmonicAverage_def, ← Finset.sum_mul, ← harmonic_cast_eq_sum_range, ← mul_assoc,
    inv_mul_cancel₀ (harmonic_cast_ne_zero hn), one_mul]

/-- Additivity of `harmonicAverage` with respect to `Pi` addition. -/
theorem harmonicAverage_add (x y : ℕ → ℝ) (n : ℕ) :
    harmonicAverage (x + y) n = harmonicAverage x n + harmonicAverage y n := by
  simp only [harmonicAverage_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `harmonicAverage` written in pointwise lambda form. -/
theorem harmonicAverage_fun_add (x y : ℕ → ℝ) (n : ℕ) :
    harmonicAverage (fun k ↦ x k + y k) n = harmonicAverage x n + harmonicAverage y n :=
  harmonicAverage_add x y n

/-- Negation commutes with `harmonicAverage`. -/
theorem harmonicAverage_neg (x : ℕ → ℝ) (n : ℕ) :
    harmonicAverage (-x) n = -harmonicAverage x n := by
  simp only [harmonicAverage_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_neg]

/-- Subtraction distributes through `harmonicAverage`. -/
theorem harmonicAverage_sub (x y : ℕ → ℝ) (n : ℕ) :
    harmonicAverage (x - y) n = harmonicAverage x n - harmonicAverage y n := by
  simp only [harmonicAverage_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Pointwise lambda form of subtraction for `harmonicAverage`. -/
theorem harmonicAverage_fun_sub (x y : ℕ → ℝ) (n : ℕ) :
    harmonicAverage (fun k ↦ x k - y k) n = harmonicAverage x n - harmonicAverage y n :=
  harmonicAverage_sub x y n

/-- Scalar multiplication commutes with `harmonicAverage`. -/
theorem harmonicAverage_smul (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    harmonicAverage (c • x) n = c * harmonicAverage x n := by
  simp only [harmonicAverage_def, Pi.smul_apply, smul_eq_mul]
  calc (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * (c * x k)
      = (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, c * (((k + 1 : ℝ))⁻¹ * x k) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = c * ((harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * x k) := by
          rw [← Finset.mul_sum]; ring

/-- Left multiplication by a constant commutes with `harmonicAverage`. -/
theorem harmonicAverage_mul_left (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    harmonicAverage (fun k ↦ c * x k) n = c * harmonicAverage x n :=
  harmonicAverage_smul c x n

/-- Nonnegativity of `harmonicAverage` for a nonnegative sequence. -/
theorem harmonicAverage_nonneg {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (n : ℕ) :
    0 ≤ harmonicAverage x n := by
  rw [harmonicAverage_def]
  refine mul_nonneg (inv_nonneg.mpr (harmonic_cast_nonneg n)) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hx k)

/-- Monotonicity of `harmonicAverage` under pointwise inequality `∀ k, x k ≤ y k`. -/
theorem harmonicAverage_mono {x y : ℕ → ℝ} (hxy : ∀ k, x k ≤ y k) (n : ℕ) :
    harmonicAverage x n ≤ harmonicAverage y n := by
  have hnn : 0 ≤ harmonicAverage (y - x) n :=
    harmonicAverage_nonneg (fun k ↦ sub_nonneg.mpr (hxy k)) n
  rwa [harmonicAverage_sub, sub_nonneg] at hnn

/-- Triangle inequality `|harmonicAverage x n| ≤ harmonicAverage (fun k ↦ |x k|) n`. -/
theorem abs_harmonicAverage_le_harmonicAverage_abs (x : ℕ → ℝ) (n : ℕ) :
    |harmonicAverage x n| ≤ harmonicAverage (fun k ↦ |x k|) n := by
  rw [harmonicAverage_def, harmonicAverage_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (harmonic_cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (harmonic_cast_nonneg n))
  refine (Finset.abs_sum_le_sum_abs (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹ * x k) (Finset.range n)).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]

/-- Uniform norm bound `|harmonicAverage x n| ≤ M` whenever `∀ k, |x k| ≤ M`. -/
theorem abs_harmonicAverage_le {x : ℕ → ℝ} {M : ℝ} (hx : ∀ k, |x k| ≤ M) (n : ℕ) :
    |harmonicAverage x n| ≤ M := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [harmonicAverage_zero, abs_zero]
    exact (abs_nonneg (x 0)).trans (hx 0)
  · exact (abs_harmonicAverage_le_harmonicAverage_abs x n).trans
      ((harmonicAverage_mono hx n).trans_eq (harmonicAverage_const M (Nat.pos_of_ne_zero hn)))

/-- Exact unit-sum identity for the weights in summation by parts of `harmonicAverage`
for `1 ≤ n`. -/
theorem harmonicAverage_weights_sum_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ)⁻¹ + (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹ = 1 := by
  have hdecomp : (harmonic n : ℝ) = 1 + ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹ := by
    rw [harmonic_cast_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_range_one]
    norm_num
  calc (harmonic n : ℝ)⁻¹ + (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹
      = (harmonic n : ℝ)⁻¹ * (1 + ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹) := by ring
    _ = (harmonic n : ℝ)⁻¹ * (harmonic n : ℝ) := by rw [← hdecomp]
    _ = 1 := inv_mul_cancel₀ (harmonic_cast_ne_zero hn)

private lemma weighted_sum_eq_sum_by_parts (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * x k =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, x i) +
        ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹ * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm2_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_range_succ, ih hm1, Finset.sum_Ico_succ_top hm1,
        Finset.sum_range_succ x (m + 1)]
      set S : ℝ := ∑ i ∈ Finset.range (m + 1), x i
      set T : ℝ := ∑ k ∈ Finset.Ico 1 (m + 1),
        ((k + 1 : ℝ))⁻¹ * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i)
      push_cast at hm_ne hm2_ne ⊢
      field_simp [hm_ne, hm2_ne]
      ring

/-- Summation-by-parts identity expressing `harmonicAverage` as a convex combination of
Cesàro averages `(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i` for `1 ≤ n`. -/
theorem harmonicAverage_eq_sum_by_parts (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    harmonicAverage x n =
      (harmonic n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i) +
        (harmonic n : ℝ)⁻¹ *
          ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹ * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i) := by
  rw [harmonicAverage_def, weighted_sum_eq_sum_by_parts x hn, mul_add]

private lemma harmonicAverage_sub_eq_sum_by_parts (x : ℕ → ℝ) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    harmonicAverage x n - c =
      (harmonic n : ℝ)⁻¹ * (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i) - c) +
        (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n,
          ((k + 1 : ℝ))⁻¹ * (((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i) - c) := by
  have hw := congrArg (· * c) (harmonicAverage_weights_sum_eq_one hn)
  rw [one_mul, add_mul] at hw
  calc harmonicAverage x n - c
      = harmonicAverage x n -
          ((harmonic n : ℝ)⁻¹ * c +
            ((harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹) * c) := by
          nth_rw 1 [← hw]
    _ = (harmonic n : ℝ)⁻¹ * (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i) - c) +
          (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n,
            ((k + 1 : ℝ))⁻¹ * (((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i) - c) := by
          rw [harmonicAverage_eq_sum_by_parts x hn]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring

private lemma eventually_harmonicAverage_le_of_eventually_cesaro_le (x : ℕ → ℝ) {u ε : ℝ}
    (hε : 0 < ε)
    (hu : ∀ᶠ k : ℕ in atTop, (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i ≤ u) :
    ∀ᶠ n : ℕ in atTop, harmonicAverage x n ≤ u + ε := by
  let C : ℕ → ℝ := fun k ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  let K : ℝ := ∑ k ∈ Finset.Ico 1 N, ((k + 1 : ℝ))⁻¹ * max (C k - u) 0
  have hK_tend : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)⁻¹ * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_harmonic_atTop.mul_const K
  filter_upwards [eventually_ge_atTop N, hK_tend.eventually (gt_mem_nhds hε)] with n hnN hKn
  have hn1 : 1 ≤ n := hN1.trans hnN
  have hCn : C n - u ≤ 0 := sub_nonpos.mpr (hN₀ n ((le_max_left N₀ 1).trans hnN))
  have hHn_nn : 0 ≤ (harmonic n : ℝ)⁻¹ := inv_nonneg.mpr (harmonic_cast_nonneg n)
  have hhead : ∑ k ∈ Finset.Ico 1 N, ((k + 1 : ℝ))⁻¹ * (C k - u) ≤ K :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have htail : ∑ k ∈ Finset.Ico N n, ((k + 1 : ℝ))⁻¹ * (C k - u) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (hN₀ k ((le_max_left N₀ 1).trans (Finset.mem_Ico.mp hk).1)))
  have hsub : harmonicAverage x n - u ≤ (harmonic n : ℝ)⁻¹ * K := by
    rw [harmonicAverage_sub_eq_sum_by_parts x u hn1, ← Finset.sum_Ico_consecutive _ hN1 hnN]
    calc (harmonic n : ℝ)⁻¹ * (C n - u) +
            (harmonic n : ℝ)⁻¹ *
              (∑ k ∈ Finset.Ico 1 N, ((k + 1 : ℝ))⁻¹ * (C k - u) +
                ∑ k ∈ Finset.Ico N n, ((k + 1 : ℝ))⁻¹ * (C k - u))
        ≤ 0 + (harmonic n : ℝ)⁻¹ * (K + 0) := by
          refine add_le_add (mul_nonpos_of_nonneg_of_nonpos hHn_nn hCn) ?_
          exact mul_le_mul_of_nonneg_left (add_le_add hhead htail) hHn_nn
      _ = (harmonic n : ℝ)⁻¹ * K := by ring
  linarith

/-- Toeplitz convergence transfer from Cesàro averages to `harmonicAverage`: if
`(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k → c` as `n → ∞`, then `harmonicAverage x n → c` as
`n → ∞`, without requiring `x` itself to be bounded. -/
theorem tendsto_harmonicAverage_of_tendsto_cesaro {x : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop (𝓝 c)) :
    Tendsto (harmonicAverage x) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  have hball := h.eventually (Metric.ball_mem_nhds c hδ)
  have hup : ∀ᶠ k : ℕ in atTop, (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i ≤ c + ε / 3 := by
    refine hball.mono fun k hk ↦ ?_
    rw [Real.dist_eq] at hk
    linarith [(abs_lt.mp hk).2]
  have hlow : ∀ᶠ k : ℕ in atTop, (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (-x) i ≤ -c + ε / 3 := by
    refine hball.mono fun k hk ↦ ?_
    rw [Real.dist_eq] at hk
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]
    linarith [(abs_lt.mp hk).1]
  filter_upwards [eventually_harmonicAverage_le_of_eventually_cesaro_le x hδ hup,
    eventually_harmonicAverage_le_of_eventually_cesaro_le (-x) hδ hlow] with n hn_up hn_low
  rw [harmonicAverage_neg] at hn_low
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma exists_abs_le_of_isBounded_range {α : Type*} {f : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, |f a| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hf
  refine ⟨max M 0, le_max_right M 0, fun a ↦ ?_⟩
  exact (Real.norm_eq_abs (f a)).symm.trans_le ((hM (f a) ⟨a, rfl⟩).trans (le_max_left M 0))

private lemma abs_cesaro_le {x : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hx : ∀ k, |x k| ≤ M) (n : ℕ) :
    |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k| ≤ M := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hM
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_le_iff₀ hn_pos]
    calc |∑ k ∈ Finset.range n, x k|
        ≤ ∑ k ∈ Finset.range n, |x k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, M := Finset.sum_le_sum fun k _ ↦ hx k
      _ = (n : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- If `x : ℕ → ℝ` has bounded range, then its Cesàro averages have bounded range. -/
theorem isBounded_range_cesaro_of_isBounded {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_isBounded_range hx
  rw [isBounded_iff_forall_norm_le]
  exact ⟨M, by rintro _ ⟨n, rfl⟩; simpa only [Real.norm_eq_abs] using abs_cesaro_le hM0 hM n⟩

/-- If `x : ℕ → ℝ` has bounded range, then `harmonicAverage x` has bounded range. -/
theorem isBounded_range_harmonicAverage {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    Bornology.IsBounded (Set.range (harmonicAverage x)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isBounded_range hx
  rw [isBounded_iff_forall_norm_le]
  exact ⟨M, by rintro _ ⟨n, rfl⟩; simpa only [Real.norm_eq_abs] using abs_harmonicAverage_le hM n⟩

/-- Upper filter boundedness of Cesàro averages for a bounded sequence `x : ℕ → ℝ`. -/
theorem isBoundedUnder_le_cesaro {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isBoundedUnder_of ⟨M, fun n ↦ (le_abs_self _).trans (abs_cesaro_le hM0 hM n)⟩

/-- Lower filter coboundedness of Cesàro averages for a bounded sequence `x : ℕ → ℝ`. -/
theorem isCoboundedUnder_le_cesaro {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ neg_le_of_abs_le (abs_cesaro_le hM0 hM n))

/-- Lower filter boundedness of Cesàro averages for a bounded sequence `x : ℕ → ℝ`. -/
theorem isBoundedUnder_ge_cesaro {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isBoundedUnder_of ⟨-M, fun n ↦ neg_le_of_abs_le (abs_cesaro_le hM0 hM n)⟩

/-- Upper filter coboundedness of Cesàro averages for a bounded sequence `x : ℕ → ℝ`. -/
theorem isCoboundedUnder_ge_cesaro {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isCoboundedUnder_ge_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ (le_abs_self _).trans (abs_cesaro_le hM0 hM n))

/-- Upper filter boundedness of `harmonicAverage x` for a bounded sequence `x : ℕ → ℝ`. -/
theorem isBoundedUnder_le_harmonicAverage {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsBoundedUnder (· ≤ ·) atTop (harmonicAverage x) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isBoundedUnder_of ⟨M, fun n ↦ (le_abs_self _).trans (abs_harmonicAverage_le hM n)⟩

/-- Lower filter coboundedness of `harmonicAverage x` for a bounded sequence `x : ℕ → ℝ`. -/
theorem isCoboundedUnder_le_harmonicAverage {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsCoboundedUnder (· ≤ ·) atTop (harmonicAverage x) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ neg_le_of_abs_le (abs_harmonicAverage_le hM n))

/-- Lower filter boundedness of `harmonicAverage x` for a bounded sequence `x : ℕ → ℝ`. -/
theorem isBoundedUnder_ge_harmonicAverage {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsBoundedUnder (· ≥ ·) atTop (harmonicAverage x) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isBoundedUnder_of ⟨-M, fun n ↦ neg_le_of_abs_le (abs_harmonicAverage_le hM n)⟩

/-- Upper filter coboundedness of `harmonicAverage x` for a bounded sequence `x : ℕ → ℝ`. -/
theorem isCoboundedUnder_ge_harmonicAverage {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    IsCoboundedUnder (· ≥ ·) atTop (harmonicAverage x) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isBounded_range hx
  exact isCoboundedUnder_ge_of_eventually_le atTop
    (Eventually.of_forall fun n ↦ (le_abs_self _).trans (abs_harmonicAverage_le hM n))

/-- For any bounded sequence `x : ℕ → ℝ`, the `limsup` of its harmonic averages does not exceed
the `limsup` of its Cesàro averages. -/
theorem limsup_harmonicAverage_le_limsup_cesaro {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    limsup (harmonicAverage x) atTop ≤
      limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set L : ℝ := limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop
  have hev_ces : ∀ᶠ k : ℕ in atTop, (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, x i ≤ L + ε / 2 :=
    (eventually_lt_of_limsup_lt (lt_add_of_pos_right L (half_pos hε))
      (isBoundedUnder_le_cesaro hx)).mono fun _ hk ↦ hk.le
  have hev_harm := eventually_harmonicAverage_le_of_eventually_cesaro_le x (half_pos hε) hev_ces
  refine limsup_le_of_le (isCoboundedUnder_le_harmonicAverage hx) ?_
  exact hev_harm.mono fun _ hn ↦ by linarith

/-- For any bounded sequence `x : ℕ → ℝ`, the `liminf` of its Cesàro averages does not exceed
the `liminf` of its harmonic averages. -/
theorem liminf_cesaro_le_liminf_harmonicAverage {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop ≤
      liminf (harmonicAverage x) atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set l : ℝ := liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop
  have hev_ces : ∀ᶠ k : ℕ in atTop, (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (-x) i ≤ -(l - ε / 2) := by
    have hgt := eventually_lt_of_lt_liminf (sub_lt_self l (half_pos hε))
      (isBoundedUnder_ge_cesaro hx)
    refine hgt.mono fun k hk ↦ ?_
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]
    exact hk.le
  have hev_harm := eventually_harmonicAverage_le_of_eventually_cesaro_le (-x) (half_pos hε) hev_ces
  have hle : l - ε ≤ liminf (harmonicAverage x) atTop := by
    refine le_liminf_of_le (isCoboundedUnder_ge_harmonicAverage hx) ?_
    refine hev_harm.mono fun n hn ↦ ?_
    rw [harmonicAverage_neg] at hn
    linarith
  linarith

/-- For any bounded sequence `x : ℕ → ℝ`, `liminf (harmonicAverage x) ≤ limsup (harmonicAverage x)`.
-/
theorem liminf_harmonicAverage_le_limsup_harmonicAverage {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    liminf (harmonicAverage x) atTop ≤ limsup (harmonicAverage x) atTop :=
  liminf_le_limsup (isBoundedUnder_le_harmonicAverage hx) (isBoundedUnder_ge_harmonicAverage hx)

/-- Full comparison chain between Cesàro and harmonic averages of a bounded real sequence:
`liminf cesaro ≤ liminf harmonicAverage ≤ limsup harmonicAverage ≤ limsup cesaro`. -/
theorem liminf_cesaro_le_harmonicAverage_le_limsup_cesaro {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop ≤
        liminf (harmonicAverage x) atTop ∧
      liminf (harmonicAverage x) atTop ≤ limsup (harmonicAverage x) atTop ∧
      limsup (harmonicAverage x) atTop ≤
        limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop :=
  ⟨liminf_cesaro_le_liminf_harmonicAverage hx,
    liminf_harmonicAverage_le_limsup_harmonicAverage hx,
    limsup_harmonicAverage_le_limsup_cesaro hx⟩

end HarmonicAverage

/-! ### 3. Harmonic Birkhoff Averages and Shift Telescoping -/

section HarmonicBirkhoffAverage

/-- The `n`-th harmonic Birkhoff average `(harmonic n)⁻¹ * ∑_{k < n} (k + 1)⁻¹ * f (T^[k] x)`
of an observable `f : X → ℝ` along the orbit of `x` under `T : X → X`. -/
noncomputable def harmonicBirkhoffAverage {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    ℝ :=
  harmonicAverage (fun k ↦ f (T^[k] x)) n

/-- Definitional unfolding of `harmonicBirkhoffAverage`. -/
theorem harmonicBirkhoffAverage_def {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    harmonicBirkhoffAverage T f n x = harmonicAverage (fun k ↦ f (T^[k] x)) n := rfl

/-- Explicit finite-sum formula for `harmonicBirkhoffAverage`. -/
theorem harmonicBirkhoffAverage_eq_sum {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    harmonicBirkhoffAverage T f n x =
      (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * f (T^[k] x) := rfl

/-- At horizon `n = 0`, `harmonicBirkhoffAverage` vanishes. -/
@[simp, grind =] theorem harmonicBirkhoffAverage_zero {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    harmonicBirkhoffAverage T f 0 x = 0 :=
  harmonicAverage_zero _

/-- For the zero observable `0 : X → ℝ`, `harmonicBirkhoffAverage` vanishes. -/
@[simp, grind =] theorem harmonicBirkhoffAverage_zero_left {X : Type*} (T : X → X) (n : ℕ)
    (x : X) : harmonicBirkhoffAverage T 0 n x = 0 :=
  harmonicAverage_zero_left n

/-- At horizon `n = 1`, `harmonicBirkhoffAverage T f 1 x = f x`. -/
@[simp, grind =] theorem harmonicBirkhoffAverage_one {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    harmonicBirkhoffAverage T f 1 x = f x :=
  harmonicAverage_one _

/-- For `0 < n`, the harmonic Birkhoff average of a constant observable `fun _ ↦ c` equals `c`. -/
@[simp] theorem harmonicBirkhoffAverage_const {X : Type*} (T : X → X) (c : ℝ) {n : ℕ}
    (hn : 0 < n) (x : X) : harmonicBirkhoffAverage T (fun _ ↦ c) n x = c :=
  harmonicAverage_const c hn

/-- Composition with `T` shifts the base point in `harmonicBirkhoffAverage`. -/
theorem harmonicBirkhoffAverage_comp_apply {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    harmonicBirkhoffAverage T (f ∘ T) n x = harmonicBirkhoffAverage T f n (T x) := by
  simp only [harmonicBirkhoffAverage_eq_sum, Function.comp_apply, ← Function.iterate_succ_apply',
    Function.iterate_succ_apply]

/-- If `f` is `T`-invariant (`f ∘ T = f`), then `harmonicBirkhoffAverage T f n x = f x` for `0 < n`.
-/
theorem harmonicBirkhoffAverage_of_comp_eq {X : Type*} {T : X → X} {f : X → ℝ} (hf : f ∘ T = f)
    {n : ℕ} (hn : 0 < n) (x : X) : harmonicBirkhoffAverage T f n x = f x := by
  have hiter : ∀ k : ℕ, f (T^[k] x) = f x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← Function.comp_apply (f := f), hf, ih]
  simpa only [harmonicBirkhoffAverage_def, hiter] using harmonicAverage_const (f x) hn

/-- Additivity of `harmonicBirkhoffAverage` in the observable. -/
theorem harmonicBirkhoffAverage_add {X : Type*} (T : X → X) (f g : X → ℝ) (n : ℕ) (x : X) :
    harmonicBirkhoffAverage T (f + g) n x =
      harmonicBirkhoffAverage T f n x + harmonicBirkhoffAverage T g n x :=
  harmonicAverage_fun_add _ _ n

/-- Negation commutes with `harmonicBirkhoffAverage`. -/
theorem harmonicBirkhoffAverage_neg {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    harmonicBirkhoffAverage T (-f) n x = -harmonicBirkhoffAverage T f n x :=
  harmonicAverage_neg (fun k ↦ f (T^[k] x)) n

/-- Subtraction distributes through `harmonicBirkhoffAverage`. -/
theorem harmonicBirkhoffAverage_sub {X : Type*} (T : X → X) (f g : X → ℝ) (n : ℕ) (x : X) :
    harmonicBirkhoffAverage T (f - g) n x =
      harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T g n x :=
  harmonicAverage_fun_sub _ _ n

/-- Scalar multiplication commutes with `harmonicBirkhoffAverage`. -/
theorem harmonicBirkhoffAverage_smul {X : Type*} (T : X → X) (c : ℝ) (f : X → ℝ) (n : ℕ)
    (x : X) : harmonicBirkhoffAverage T (c • f) n x = c * harmonicBirkhoffAverage T f n x :=
  harmonicAverage_mul_left c (fun k ↦ f (T^[k] x)) n

/-- Pointwise left multiplication by a scalar commutes with `harmonicBirkhoffAverage`. -/
theorem harmonicBirkhoffAverage_mul_left {X : Type*} (T : X → X) (c : ℝ) (f : X → ℝ) (n : ℕ)
    (x : X) :
    harmonicBirkhoffAverage T (fun y ↦ c * f y) n x = c * harmonicBirkhoffAverage T f n x :=
  harmonicAverage_mul_left c (fun k ↦ f (T^[k] x)) n

/-- Monotonicity of `harmonicBirkhoffAverage` in the observable. -/
theorem harmonicBirkhoffAverage_mono {X : Type*} (T : X → X) {f g : X → ℝ}
    (hfg : ∀ y, f y ≤ g y) (n : ℕ) (x : X) :
    harmonicBirkhoffAverage T f n x ≤ harmonicBirkhoffAverage T g n x :=
  harmonicAverage_mono (fun k ↦ hfg (T^[k] x)) n

/-- Uniform norm bound `|harmonicBirkhoffAverage T f n x| ≤ M` when `∀ y, |f y| ≤ M`. -/
theorem abs_harmonicBirkhoffAverage_le {X : Type*} (T : X → X) {f : X → ℝ} {M : ℝ}
    (hf : ∀ y, |f y| ≤ M) (n : ℕ) (x : X) :
    |harmonicBirkhoffAverage T f n x| ≤ M :=
  abs_harmonicAverage_le (fun k ↦ hf (T^[k] x)) n

/-- Continuity of `x ↦ harmonicBirkhoffAverage T f n x` when `T` and `f` are continuous. -/
theorem continuous_harmonicBirkhoffAverage {X : Type*} [TopologicalSpace X] {T : X → X}
    {f : X → ℝ} (hT : Continuous T) (hf : Continuous f) (n : ℕ) :
    Continuous (harmonicBirkhoffAverage T f n) := by
  have hsum : Continuous (fun x ↦ ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * f (T^[k] x)) := by
    induction n with
    | zero => simpa only [Finset.sum_range_zero] using continuous_const
    | succ m ih =>
        have hfm : Continuous (fun x ↦ f (T^[m] x)) := hf.comp (hT.iterate m)
        simp only [Finset.sum_range_succ]
        fun_prop
  change Continuous (fun x ↦ (harmonic n : ℝ)⁻¹ *
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * f (T^[k] x))
  fun_prop

/-- Summation-by-parts decomposition of `harmonicBirkhoffAverage` in terms of
`birkhoffAverage ℝ T f` for `1 ≤ n`. -/
theorem harmonicBirkhoffAverage_eq_sum_by_parts {X : Type*} (T : X → X) (f : X → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (x : X) :
    harmonicBirkhoffAverage T f n x =
      (harmonic n : ℝ)⁻¹ * birkhoffAverage ℝ T f n x +
        (harmonic n : ℝ)⁻¹ *
          ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℝ))⁻¹ * birkhoffAverage ℝ T f k x := by
  simpa only [harmonicBirkhoffAverage_def, birkhoffAverage, birkhoffSum, smul_eq_mul] using
    harmonicAverage_eq_sum_by_parts (fun k ↦ f (T^[k] x)) hn

private lemma sum_Ico_inv_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ = 1 - (n : ℝ)⁻¹ := by
  refine Nat.le_induction (by simp) (fun m hm ih ↦ ?_) n hn
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_Ico_succ_top hm, ih]
  push_cast
  field_simp [hm0, hm1]
  ring

private lemma harmonic_shift_telescoping {X : Type*} (T : X → X) (f : X → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : X) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * (f (T^[k] x) - f (T^[k + 1] x)) =
      f x - (∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x)) -
        (n : ℝ)⁻¹ * f (T^[n] x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm2_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_range_succ, ih hm1, Finset.sum_Ico_succ_top hm1]
      set S : ℝ := ∑ k ∈ Finset.Ico 1 (m + 1), ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x)
      push_cast at hm_ne hm2_ne ⊢
      field_simp [hm_ne, hm2_ne]
      ring

/-- Quantitative shift-difference bound for `harmonicBirkhoffAverage`: if `|f y| ≤ M`
for all `y : X` and `1 ≤ n`, then
`|harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T (f ∘ T) n x| ≤ H_n⁻¹ * 3 * M`. -/
theorem abs_harmonicBirkhoffAverage_sub_comp_le {X : Type*} (T : X → X) {f : X → ℝ} {M : ℝ}
    (hf : ∀ y, |f y| ≤ M) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    |harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T (f ∘ T) n x| ≤
      (harmonic n : ℝ)⁻¹ * 3 * M := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf x)
  have hHn : 0 ≤ (harmonic n : ℝ)⁻¹ := inv_nonneg.mpr (harmonic_cast_nonneg n)
  have hn_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hdiff : harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T (f ∘ T) n x =
      (harmonic n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * (f (T^[k] x) - f (T^[k + 1] x)) := by
    simp only [harmonicBirkhoffAverage_eq_sum, Function.comp_apply, ← Function.iterate_succ_apply',
      ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, harmonic_shift_telescoping T f hn x, abs_mul, abs_of_nonneg hHn]
  have hmid : |∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x)| ≤
      (1 - (n : ℝ)⁻¹) * M := by
    calc |∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x)|
        ≤ ∑ k ∈ Finset.Ico 1 n, |((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * M := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hf (T^[k] x)) (by positivity)
      _ = (1 - (n : ℝ)⁻¹) * M := by rw [← Finset.sum_mul, sum_Ico_inv_mul_succ hn]
  have hnum : |f x - (∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x)) -
      (n : ℝ)⁻¹ * f (T^[n] x)| ≤ 3 * M := by
    have h1 := abs_sub (f x - ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x))
      ((n : ℝ)⁻¹ * f (T^[n] x))
    have h2 := abs_sub (f x) (∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x))
    have h3 : |(n : ℝ)⁻¹ * f (T^[n] x)| ≤ (n : ℝ)⁻¹ * M := by
      rw [abs_mul, abs_of_nonneg hn_nn]
      exact mul_le_mul_of_nonneg_left (hf (T^[n] x)) hn_nn
    linarith [hf x]
  calc (harmonic n : ℝ)⁻¹ *
        |f x - (∑ k ∈ Finset.Ico 1 n, ((k : ℝ) * (k + 1 : ℝ))⁻¹ * f (T^[k] x)) -
          (n : ℝ)⁻¹ * f (T^[n] x)|
      ≤ (harmonic n : ℝ)⁻¹ * (3 * M) := mul_le_mul_of_nonneg_left hnum hHn
    _ = (harmonic n : ℝ)⁻¹ * 3 * M := by ring

/-- Base-point shift form of `abs_harmonicBirkhoffAverage_sub_comp_le`. -/
theorem abs_harmonicBirkhoffAverage_sub_apply_le {X : Type*} (T : X → X) {f : X → ℝ} {M : ℝ}
    (hf : ∀ y, |f y| ≤ M) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    |harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T f n (T x)| ≤
      (harmonic n : ℝ)⁻¹ * 3 * M := by
  rw [← harmonicBirkhoffAverage_comp_apply]
  exact abs_harmonicBirkhoffAverage_sub_comp_le T hf hn x

/-- Uniform convergence on `X` of
`harmonicBirkhoffAverage T f n - harmonicBirkhoffAverage T (f ∘ T) n` to `0` as `n → ∞` for any
bounded observable `f : X → ℝ`. -/
theorem tendstoUniformly_harmonicBirkhoffAverage_sub_comp {X : Type*} (T : X → X) {f : X → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    TendstoUniformly
      (fun n x ↦ harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T (f ∘ T) n x)
      0 atTop := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isBounded_range hf
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)⁻¹ * 3 * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_harmonic_atTop.mul_const 3).mul_const M
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with n hn1 hlt x
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  exact (abs_harmonicBirkhoffAverage_sub_comp_le T hM hn1 x).trans_lt hlt

/-- Pointwise convergence to `0` of
`harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T (f ∘ T) n x` for bounded `f`. -/
theorem tendsto_harmonicBirkhoffAverage_sub_comp {X : Type*} (T : X → X) {f : X → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (x : X) :
    Tendsto (fun n ↦ harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T (f ∘ T) n x)
      atTop (𝓝 0) :=
  (tendstoUniformly_harmonicBirkhoffAverage_sub_comp T hf).tendsto_at x

/-- Along any sequence of points `x_m : ℕ → X` and horizons `n_m : ℕ → ℕ` with `n_m → ∞`,
`harmonicBirkhoffAverage T f (n_m m) (x_m m) - harmonicBirkhoffAverage T (f ∘ T) (n_m m) (x_m m)`
converges to `0` for any bounded observable `f : X → ℝ`. -/
theorem tendsto_harmonicBirkhoffAverage_sub_comp_along {X : Type*} (T : X → X) {f : X → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (x_m : ℕ → X) {n_m : ℕ → ℕ}
    (hn : Tendsto n_m atTop atTop) :
    Tendsto (fun m ↦ harmonicBirkhoffAverage T f (n_m m) (x_m m) -
        harmonicBirkhoffAverage T (f ∘ T) (n_m m) (x_m m))
      atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isBounded_range hf
  have hlim : Tendsto (fun m : ℕ ↦ (harmonic (n_m m) : ℝ)⁻¹ * 3 * M) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)⁻¹ * 3 * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_inv_harmonic_atTop.mul_const 3).mul_const M
    exact h0.comp hn
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hn.eventually_ge_atTop 1] with m hm1
  simpa only [Real.norm_eq_abs] using abs_harmonicBirkhoffAverage_sub_comp_le T hM hm1 (x_m m)

/-- Base-point shift form of `tendsto_harmonicBirkhoffAverage_sub_comp_along`. -/
theorem tendsto_harmonicBirkhoffAverage_sub_apply_along {X : Type*} (T : X → X) {f : X → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (x_m : ℕ → X) {n_m : ℕ → ℕ}
    (hn : Tendsto n_m atTop atTop) :
    Tendsto (fun m ↦ harmonicBirkhoffAverage T f (n_m m) (x_m m) -
        harmonicBirkhoffAverage T f (n_m m) (T (x_m m)))
      atTop (𝓝 0) := by
  simpa only [harmonicBirkhoffAverage_comp_apply] using
    tendsto_harmonicBirkhoffAverage_sub_comp_along T hf x_m hn

/-- If the Cesàro Birkhoff averages `birkhoffAverage ℝ T f n x` converge to `c` as `n → ∞`, then
the harmonic Birkhoff averages `harmonicBirkhoffAverage T f n x` also converge to `c` (without
requiring `f` to be bounded). -/
theorem tendsto_harmonicBirkhoffAverage_of_tendsto_birkhoffAverage {X : Type*} {T : X → X}
    {f : X → ℝ} {x : X} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ harmonicBirkhoffAverage T f n x) atTop (𝓝 c) := by
  apply tendsto_harmonicAverage_of_tendsto_cesaro
  simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul] using h

/-- For a `1`-Lipschitz observable `f` satisfying `|f x - f y| ≤ dist x y`, the difference of
harmonic Birkhoff averages at `x` and `y` is bounded by the harmonic average of orbit distances. -/
theorem abs_harmonicBirkhoffAverage_sub_le_of_dist_le {X : Type*} [PseudoMetricSpace X]
    (T : X → X) {f : X → ℝ} (hf : ∀ x y, |f x - f y| ≤ dist x y) (n : ℕ) (x y : X) :
    |harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T f n y| ≤
      harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y)) n := by
  have heq : harmonicBirkhoffAverage T f n x - harmonicBirkhoffAverage T f n y =
      harmonicAverage (fun k ↦ f (T^[k] x) - f (T^[k] y)) n :=
    (harmonicAverage_fun_sub (fun k ↦ f (T^[k] x)) (fun k ↦ f (T^[k] y)) n).symm
  rw [heq]
  exact (abs_harmonicAverage_le_harmonicAverage_abs _ n).trans
    (harmonicAverage_mono (fun k ↦ hf (T^[k] x) (T^[k] y)) n)

/-- On the product system `Prod.map T T`, the harmonic Birkhoff average of `p ↦ dist p.1 p.2`
at `(x, y)` equals the harmonic average of `k ↦ dist (T^[k] x) (T^[k] y)`. -/
@[simp] theorem harmonicBirkhoffAverage_prodMap_dist {X : Type*} [PseudoMetricSpace X]
    (T : X → X) (n : ℕ) (x y : X) :
    harmonicBirkhoffAverage (Prod.map T T) (fun p : X × X ↦ dist p.1 p.2) n (x, y) =
      harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y)) n := by
  simp only [harmonicBirkhoffAverage_def, Prod.map_iterate, Prod.map_apply]

end HarmonicBirkhoffAverage

/-! ### 4. Logarithmic Besicovitch and Orbit Pseudometrics -/

section LogBesicovitchDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Logarithmic Besicovitch pseudometric on sequences `x y : ℕ → X`:
`limsup_{n → ∞} harmonicAverage (fun k ↦ dist (x k) (y k)) n`. -/
noncomputable def logBesicovitchDist (x y : ℕ → X) : ℝ :=
  limsup (harmonicAverage (fun k ↦ dist (x k) (y k))) atTop

/-- Unfolding lemma for `logBesicovitchDist`. -/
theorem logBesicovitchDist_def (x y : ℕ → X) :
    logBesicovitchDist x y = limsup (harmonicAverage (fun k ↦ dist (x k) (y k))) atTop := rfl

/-- Logarithmic mean orbit pseudometric between `x y : X` under `T : X → X`. -/
noncomputable def orbitLogMeanDist (T : X → X) (x y : X) : ℝ :=
  logBesicovitchDist (fun k ↦ T^[k] x) (fun k ↦ T^[k] y)

/-- Unfolding lemma for `orbitLogMeanDist`. -/
theorem orbitLogMeanDist_def (T : X → X) (x y : X) :
    orbitLogMeanDist T x y = logBesicovitchDist (fun k ↦ T^[k] x) (fun k ↦ T^[k] y) := rfl

/-- Direct `limsup` characterization of `orbitLogMeanDist`. -/
theorem orbitLogMeanDist_eq_limsup (T : X → X) (x y : X) :
    orbitLogMeanDist T x y =
      limsup (harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y))) atTop := rfl

/-- Nonnegativity of `logBesicovitchDist`. -/
theorem logBesicovitchDist_nonneg (x y : ℕ → X) : 0 ≤ logBesicovitchDist x y := by
  rw [logBesicovitchDist_def, Filter.limsup_eq]
  refine Real.sInf_nonneg fun _ ha ↦ ?_
  obtain ⟨n, hn⟩ := ha.exists
  exact (harmonicAverage_nonneg (fun _ ↦ dist_nonneg) n).trans hn

/-- Self-distance vanishes for `logBesicovitchDist`. -/
@[simp] theorem logBesicovitchDist_self (x : ℕ → X) : logBesicovitchDist x x = 0 := by
  have hzero : harmonicAverage (fun k ↦ dist (x k) (x k)) = fun _ ↦ 0 :=
    funext fun n ↦ by simp [harmonicAverage_def]
  rw [logBesicovitchDist_def, hzero]
  simp

/-- Symmetry of `logBesicovitchDist`. -/
theorem logBesicovitchDist_comm (x y : ℕ → X) :
    logBesicovitchDist x y = logBesicovitchDist y x := by
  simp only [logBesicovitchDist_def, dist_comm]

/-- Nonnegativity of `orbitLogMeanDist`. -/
theorem orbitLogMeanDist_nonneg (T : X → X) (x y : X) : 0 ≤ orbitLogMeanDist T x y :=
  logBesicovitchDist_nonneg _ _

/-- Self-distance vanishes for `orbitLogMeanDist`. -/
@[simp] theorem orbitLogMeanDist_self (T : X → X) (x : X) : orbitLogMeanDist T x x = 0 :=
  logBesicovitchDist_self _

/-- Symmetry of `orbitLogMeanDist`. -/
theorem orbitLogMeanDist_comm (T : X → X) (x y : X) :
    orbitLogMeanDist T x y = orbitLogMeanDist T y x :=
  logBesicovitchDist_comm _ _

/-- If the harmonic distance averages along `(x, y)` converge to `c`, then
`orbitLogMeanDist T x y = c`. -/
theorem orbitLogMeanDist_eq_of_tendsto {T : X → X} {x y : X} {c : ℝ}
    (h : Tendsto (harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y))) atTop (𝓝 c)) :
    orbitLogMeanDist T x y = c :=
  h.limsup_eq

/-- If the Cesàro distance averages along `(x, y)` converge to `c`, then
`orbitBesicovitchDist T x y = c`. -/
theorem orbitBesicovitchDist_eq_of_tendsto {T : X → X} {x y : X} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] x) (T^[k] y))
      atTop (𝓝 c)) :
    orbitBesicovitchDist T x y = c := by
  rw [orbitBesicovitchDist_def, besicovitchDist_def]
  exact (h.congr fun n ↦ (div_eq_inv_mul _ _).symm).limsup_eq

end LogBesicovitchDist

section BoundedLogBesicovitchDist

variable {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]

private lemma dist_seq_isBounded (x y : ℕ → X) :
    Bornology.IsBounded (Set.range fun k ↦ dist (x k) (y k)) := by
  have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Metric.diam (Set.univ : Set X), ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact Metric.dist_le_diam_of_mem hbdd (Set.mem_univ _) (Set.mem_univ _)

private lemma dist_le_diam_univ (p q : X) : dist p q ≤ Metric.diam (Set.univ : Set X) :=
  Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X))
    (Set.mem_univ p) (Set.mem_univ q)

/-- On a bounded pseudometric space, `logBesicovitchDist` is bounded above by
`Metric.diam Set.univ`. -/
theorem logBesicovitchDist_le_diam (x y : ℕ → X) :
    logBesicovitchDist x y ≤ Metric.diam (Set.univ : Set X) := by
  rw [logBesicovitchDist_def]
  refine limsup_le_of_le (isCoboundedUnder_le_harmonicAverage (dist_seq_isBounded x y))
    (Eventually.of_forall fun n ↦ ?_)
  exact (le_abs_self _).trans (abs_harmonicAverage_le
    (fun k ↦ by rw [abs_of_nonneg dist_nonneg]; exact dist_le_diam_univ (x k) (y k)) n)

/-- Triangle inequality for `logBesicovitchDist` on a bounded pseudometric space. -/
theorem logBesicovitchDist_triangle (x y z : ℕ → X) :
    logBesicovitchDist x z ≤ logBesicovitchDist x y + logBesicovitchDist y z := by
  let dxy : ℕ → ℝ := fun k ↦ dist (x k) (y k)
  let dyz : ℕ → ℝ := fun k ↦ dist (y k) (z k)
  let dxz : ℕ → ℝ := fun k ↦ dist (x k) (z k)
  have hle : ∀ n : ℕ, harmonicAverage dxz n ≤ harmonicAverage dxy n + harmonicAverage dyz n :=
    fun n ↦ (harmonicAverage_mono (fun k ↦ dist_triangle (x k) (y k) (z k)) n).trans_eq
      (harmonicAverage_fun_add dxy dyz n)
  rw [logBesicovitchDist_def, logBesicovitchDist_def, logBesicovitchDist_def]
  exact (limsup_le_limsup (Eventually.of_forall hle)
      (isCoboundedUnder_le_harmonicAverage (dist_seq_isBounded x z))
      (isBoundedUnder_le_add (isBoundedUnder_le_harmonicAverage (dist_seq_isBounded x y))
        (isBoundedUnder_le_harmonicAverage (dist_seq_isBounded y z)))).trans
    (limsup_add_le (isBoundedUnder_ge_harmonicAverage (dist_seq_isBounded x y))
      (isBoundedUnder_le_harmonicAverage (dist_seq_isBounded x y))
      (isCoboundedUnder_le_harmonicAverage (dist_seq_isBounded y z))
      (isBoundedUnder_le_harmonicAverage (dist_seq_isBounded y z)))

/-- On a bounded pseudometric space, `logBesicovitchDist x y ≤ besicovitchDist x y`. -/
theorem logBesicovitchDist_le_besicovitchDist (x y : ℕ → X) :
    logBesicovitchDist x y ≤ besicovitchDist x y := by
  rw [logBesicovitchDist_def, besicovitchDist_def]
  have h := limsup_harmonicAverage_le_limsup_cesaro (dist_seq_isBounded x y)
  have hcongr : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (x k) (y k)) =
      (fun n : ℕ ↦ (∑ k ∈ Finset.range n, dist (x k) (y k)) / (n : ℝ)) :=
    funext fun n ↦ (div_eq_inv_mul _ _).symm
  rwa [hcongr] at h

/-- On a bounded pseudometric space, `orbitLogMeanDist T x y ≤ Metric.diam Set.univ`. -/
theorem orbitLogMeanDist_le_diam (T : X → X) (x y : X) :
    orbitLogMeanDist T x y ≤ Metric.diam (Set.univ : Set X) :=
  logBesicovitchDist_le_diam _ _

/-- Triangle inequality for `orbitLogMeanDist` on a bounded pseudometric space. -/
theorem orbitLogMeanDist_triangle (T : X → X) (x y z : X) :
    orbitLogMeanDist T x z ≤ orbitLogMeanDist T x y + orbitLogMeanDist T y z :=
  logBesicovitchDist_triangle _ _ _

/-- On a bounded pseudometric space, `orbitLogMeanDist T x y ≤ orbitBesicovitchDist T x y`. -/
theorem orbitLogMeanDist_le_orbitBesicovitchDist (T : X → X) (x y : X) :
    orbitLogMeanDist T x y ≤ orbitBesicovitchDist T x y := by
  rw [orbitLogMeanDist_def, orbitBesicovitchDist_def]
  exact logBesicovitchDist_le_besicovitchDist _ _

/-- On a bounded pseudometric space, the `liminf` of Cesàro orbit-distance averages does not
exceed the `liminf` of harmonic orbit-distance averages. -/
theorem liminf_cesaro_dist_le_liminf_harmonic_dist (T : X → X) (x y : X) :
    liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] x) (T^[k] y)) atTop ≤
      liminf (harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y))) atTop :=
  liminf_cesaro_le_liminf_harmonicAverage (dist_seq_isBounded (fun k ↦ T^[k] x) (fun k ↦ T^[k] y))

/-- On a bounded pseudometric space, the `liminf` of harmonic orbit-distance averages does not
exceed `orbitLogMeanDist T x y`. -/
theorem liminf_harmonic_dist_le_orbitLogMeanDist (T : X → X) (x y : X) :
    liminf (harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y))) atTop ≤
      orbitLogMeanDist T x y :=
  liminf_harmonicAverage_le_limsup_harmonicAverage
    (dist_seq_isBounded (fun k ↦ T^[k] x) (fun k ↦ T^[k] y))

private lemma limsup_le_of_tendsto_sub_zero {u v : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, |u n| ≤ M) (hv : ∀ n, |v n| ≤ M)
    (hsub : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    limsup u atTop ≤ limsup v atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, u n ≤ v n + ε := by
    filter_upwards [hsub.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    linarith [le_abs_self (u n - v n)]
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of ⟨M, fun n ↦ (le_abs_self _).trans (hv n)⟩
  have hv_ge : IsBoundedUnder (· ≥ ·) atTop v :=
    isBoundedUnder_of ⟨-M, fun n ↦ neg_le_of_abs_le (hv n)⟩
  have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n ↦ neg_le_of_abs_le (hu n))
  have hconst : Tendsto (fun _ : ℕ ↦ ε) atTop (𝓝 ε) := tendsto_const_nhds
  rw [← hconst.limsup_eq]
  exact (limsup_le_limsup hev hu_cobdd
      (isBoundedUnder_le_add hv_bdd hconst.isBoundedUnder_le)).trans
    (limsup_add_le hv_ge hv_bdd
      (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ hε.le))
      hconst.isBoundedUnder_le)

private lemma limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, |u n| ≤ M) (hv : ∀ n, |v n| ≤ M)
    (hsub : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    limsup u atTop = limsup v atTop :=
  le_antisymm (limsup_le_of_tendsto_sub_zero hu hv hsub)
    (limsup_le_of_tendsto_sub_zero hv hu (by simpa only [neg_sub, neg_zero] using hsub.neg))

/-- Shift invariance of `logBesicovitchDist` on a bounded pseudometric space. -/
theorem logBesicovitchDist_shift (x y : ℕ → X) :
    logBesicovitchDist (fun k ↦ x (k + 1)) (fun k ↦ y (k + 1)) = logBesicovitchDist x y := by
  let f : ℕ → ℝ := fun k ↦ dist (x k) (y k)
  let D : ℝ := Metric.diam (Set.univ : Set X)
  have hf : ∀ k, |f k| ≤ D := fun k ↦ by
    rw [abs_of_nonneg dist_nonneg]; exact dist_le_diam_univ (x k) (y k)
  have hiter : ∀ k : ℕ, Nat.succ^[k] 0 = k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]
  have hv_eq : ∀ n, harmonicAverage f n = harmonicBirkhoffAverage Nat.succ f n 0 := fun n ↦ by
    simp only [harmonicBirkhoffAverage_def, hiter]
  have hu_eq : harmonicAverage (fun k ↦ dist (x (k + 1)) (y (k + 1))) =
      fun n ↦ harmonicBirkhoffAverage Nat.succ (f ∘ Nat.succ) n 0 := by
    ext n
    simp only [harmonicBirkhoffAverage_def, Function.comp_apply, hiter]
    rfl
  rw [logBesicovitchDist_def, logBesicovitchDist_def, hu_eq]
  have hsub : Tendsto
      (fun n ↦ harmonicBirkhoffAverage Nat.succ (f ∘ Nat.succ) n 0 - harmonicAverage f n)
      atTop (𝓝 0) := by
    have hneg := (tendsto_harmonicBirkhoffAverage_sub_comp Nat.succ (dist_seq_isBounded x y) 0).neg
    simpa only [hv_eq, neg_sub, neg_zero] using hneg
  exact limsup_eq_of_tendsto_sub_zero
    (fun n ↦ abs_harmonicBirkhoffAverage_le Nat.succ (fun k ↦ hf (k + 1)) n 0)
    (fun n ↦ abs_harmonicAverage_le hf n) hsub

/-- Shift invariance of `Dynamics.besicovitchDist` on a bounded pseudometric space. -/
theorem besicovitchDist_shift (x y : ℕ → X) :
    besicovitchDist (fun k ↦ x (k + 1)) (fun k ↦ y (k + 1)) = besicovitchDist x y := by
  let f : ℕ → ℝ := fun k ↦ dist (x k) (y k)
  let D : ℝ := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hf : ∀ k, |f k| ≤ D := fun k ↦ by
    rw [abs_of_nonneg dist_nonneg]; exact dist_le_diam_univ (x k) (y k)
  let u : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.range n, f (k + 1)) / (n : ℝ)
  let v : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.range n, f k) / (n : ℝ)
  have hu_le : ∀ n, |u n| ≤ D := fun n ↦ by
    simpa only [u, div_eq_inv_mul] using abs_cesaro_le hD (fun k ↦ hf (k + 1)) n
  have hv_le : ∀ n, |v n| ≤ D := fun n ↦ by
    simpa only [v, div_eq_inv_mul] using abs_cesaro_le hD hf n
  have hlim : Tendsto (fun n : ℕ ↦ (2 * D) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have htel : ∑ k ∈ Finset.range n, f (k + 1) - ∑ k ∈ Finset.range n, f k = f n - f 0 := by
      have h1 := Finset.sum_range_succ f n
      have h2 := Finset.sum_range_succ' f n
      linarith
    rw [Real.norm_eq_abs]
    dsimp only [u, v]
    rw [← sub_div, htel, abs_div, abs_of_nonneg hn_pos.le]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    linarith [abs_sub (f n) (f 0), hf n, hf 0]
  rw [besicovitchDist_def, besicovitchDist_def]
  exact limsup_eq_of_tendsto_sub_zero hu_le hv_le hsub

/-- Single-step shift invariance `orbitLogMeanDist T (T x) (T y) = orbitLogMeanDist T x y`
on a bounded pseudometric space. -/
theorem orbitLogMeanDist_apply (T : X → X) (x y : X) :
    orbitLogMeanDist T (T x) (T y) = orbitLogMeanDist T x y := by
  simp only [orbitLogMeanDist_def, ← Function.iterate_succ_apply]
  exact logBesicovitchDist_shift (fun k ↦ T^[k] x) (fun k ↦ T^[k] y)

/-- Multi-step shift invariance `orbitLogMeanDist T (T^[m] x) (T^[m] y) = orbitLogMeanDist T x y`
on a bounded pseudometric space. -/
theorem orbitLogMeanDist_iterate (T : X → X) (m : ℕ) (x y : X) :
    orbitLogMeanDist T (T^[m] x) (T^[m] y) = orbitLogMeanDist T x y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      orbitLogMeanDist_apply, ih]

/-- Single-step shift invariance `orbitBesicovitchDist T (T x) (T y) = orbitBesicovitchDist T x y`
on a bounded pseudometric space. -/
theorem orbitBesicovitchDist_apply (T : X → X) (x y : X) :
    orbitBesicovitchDist T (T x) (T y) = orbitBesicovitchDist T x y := by
  simp only [orbitBesicovitchDist_def, ← Function.iterate_succ_apply]
  exact besicovitchDist_shift (fun k ↦ T^[k] x) (fun k ↦ T^[k] y)

/-- Multi-step shift invariance
`orbitBesicovitchDist T (T^[m] x) (T^[m] y) = orbitBesicovitchDist T x y` on a bounded
pseudometric space. -/
theorem orbitBesicovitchDist_iterate (T : X → X) (m : ℕ) (x y : X) :
    orbitBesicovitchDist T (T^[m] x) (T^[m] y) = orbitBesicovitchDist T x y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      orbitBesicovitchDist_apply, ih]

end BoundedLogBesicovitchDist

end Papers.arxiv_2502_04610

end
