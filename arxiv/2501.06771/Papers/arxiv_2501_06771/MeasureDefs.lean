module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Arrival-Time Measure `μ` and Modularity Rate Functions

This module formalizes the arrival-time weight sequence `c_j`, subset indicators `δ_i`, prefix
truncation `prefixSet`, the arrival-time measure `μ` on mini-vertex subsets, and the modularity and
concentration rate functions `gVol`, `gVolBar`, `gEdge`, `fMod`, and `bEps` for preferential
attachment multigraphs, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».coeffC`, `Papers.«arxiv-2501.06771».indDelta`,
  `Papers.«arxiv-2501.06771».prefixSet`, `Papers.«arxiv-2501.06771».muMeasure`:
  arrival-time weights, subset indicators, prefix sets, and measure `μ(S)`.
* `Papers.«arxiv-2501.06771».gVol`, `Papers.«arxiv-2501.06771».gVolBar`,
  `Papers.«arxiv-2501.06771».gEdge`, `Papers.«arxiv-2501.06771».fMod`,
  `Papers.«arxiv-2501.06771».bEps`: rate functions, base-`2` logarithm helpers
  `nat_log_two_le_self` and `floor_logb_two_eq_nat_log`, asymptotic equivalences, and cutoffs
  `fMod_div_sqrt_lt_one` (`h ≥ 810`) and `corMain_bound_lt_one` (`h ≥ 847`).

## Source correspondence

* `modularity_PA.tex`, `\label{def:mu_delta_c}`, `\label{thm:main}`,
  `\label{cor:main}`, and accompanying rate remarks.
-/

public section

open Filter Finset Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2501_06771

/-! ### Arrival-time coefficients `c_j`, indicators `δ_i`, and subset measure `μ` -/

/-- The normalized odd-double-factorial product `c_j = ∏_{i=1}^j (2i - 1) / (2i)` (with `c_0 = 1`)
governing arrival-time weights in the preferential attachment tree. -/
noncomputable def coeffC (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 j, ((2 * (i : ℝ) - 1) / (2 * (i : ℝ)))

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (j : ℕ) :
    coeffC j = ∏ i ∈ Finset.Icc 1 j, ((2 * (i : ℝ) - 1) / (2 * (i : ℝ))) := by rw [coeffC]

/-- At index `0`, `coeffC 0 = 1`. -/
@[simp, grind =] theorem coeffC_zero : coeffC 0 = 1 := by simp [coeffC]

/-- At index `1`, `coeffC 1 = 1 / 2`. -/
@[simp, grind =] theorem coeffC_one : coeffC 1 = 1 / 2 := by simp [coeffC]; norm_num

/-- Multiplicative step recurrence `c_{j+1} = c_j * (2j + 1) / (2j + 2)`. -/
theorem coeffC_succ (j : ℕ) :
    coeffC (j + 1) = coeffC j * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) := by
  rw [coeffC, coeffC, Finset.prod_Icc_succ_top (Nat.le_add_left 1 j)]; push_cast; ring_nf

/-- Every coefficient `coeffC j` is strictly positive. -/
theorem coeffC_pos (j : ℕ) : 0 < coeffC j := by
  induction j with
  | zero => simp
  | succ k ih => rw [coeffC_succ]; exact mul_pos ih (div_pos (by positivity) (by positivity))

/-- Every coefficient `coeffC j` is nonnegative. -/
theorem coeffC_nonneg (j : ℕ) : 0 ≤ coeffC j := (coeffC_pos j).le

/-- The sequence `coeffC` is antitone (`c_{j+1} ≤ c_j`). -/
theorem coeffC_antitone : Antitone coeffC := antitone_nat_of_succ_le fun j ↦ by
  rw [coeffC_succ]
  exact mul_le_of_le_one_right (coeffC_nonneg j) ((div_le_one (by positivity)).mpr (by linarith))

/-- Every coefficient `coeffC j` is at most `1`. -/
theorem coeffC_le_one (j : ℕ) : coeffC j ≤ 1 :=
  (coeffC_antitone (Nat.zero_le j)).trans_eq coeffC_zero

/-- Closed-form central binomial / factorial identity `c_j = (2j)! / (2^{2j} (j!)^2)`. -/
theorem coeffC_eq_factorial (j : ℕ) :
    coeffC j = ((2 * j).factorial : ℝ) / ((2 : ℝ) ^ (2 * j) * (j.factorial : ℝ) ^ 2) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [coeffC_succ, ih, show 2 * (k + 1) = 2 * k + 2 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k, pow_add]
    push_cast
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfk, (by positivity : ((k : ℝ) + 1) ≠ 0), (by positivity : (2 : ℝ) ^ (2 * k) ≠ 0)]
    ring

/-- The `{0, 1}`-valued membership indicator `δ_i^S` of `i : ℕ` in `S : Set ℕ`. -/
noncomputable def indDelta (S : Set ℕ) (i : ℕ) : ℝ := S.indicator 1 i

/-- Definitional unfolding of `indDelta`. -/
theorem indDelta_def (S : Set ℕ) (i : ℕ) : indDelta S i = S.indicator 1 i := by rw [indDelta]

/-- Rewriting `indDelta S i` as `if i ∈ S then 1 else 0` under any `Decidable (i ∈ S)` instance. -/
theorem indDelta_eq_ite (S : Set ℕ) (i : ℕ) [Decidable (i ∈ S)] :
    indDelta S i = if i ∈ S then 1 else 0 := by rw [indDelta, Set.indicator_apply]; rfl

/-- Indicator evaluation when `i ∈ S`. -/
@[simp, grind =] theorem indDelta_of_mem {S : Set ℕ} {i : ℕ} (hi : i ∈ S) : indDelta S i = 1 := by
  simp [indDelta, hi]

/-- Indicator evaluation when `i ∉ S`. -/
@[simp, grind =]
theorem indDelta_of_notMem {S : Set ℕ} {i : ℕ} (hi : i ∉ S) : indDelta S i = 0 := by
  simp [indDelta, hi]

/-- Idempotence `(δ_i^S)^2 = δ_i^S` of the `{0, 1}`-valued indicator. -/
@[simp, grind =] theorem indDelta_sq (S : Set ℕ) (i : ℕ) : (indDelta S i) ^ 2 = indDelta S i := by
  by_cases hi : i ∈ S <;> simp [hi]

/-- Nonnegativity `0 ≤ δ_i^S`. -/
theorem indDelta_nonneg (S : Set ℕ) (i : ℕ) : 0 ≤ indDelta S i := by
  by_cases hi : i ∈ S <;> simp [hi]

/-- Upper bound `δ_i^S ≤ 1`. -/
theorem indDelta_le_one (S : Set ℕ) (i : ℕ) : indDelta S i ≤ 1 := by
  by_cases hi : i ∈ S <;> simp [hi]

/-- Indicator of the empty set vanishes identically. -/
@[grind =] theorem indDelta_empty (i : ℕ) : indDelta ∅ i = 0 := by simp

/-- Complement partition identity for `indDelta` on an ambient interval `Set.Icc 1 M`. -/
theorem indDelta_add_sdiff {M i : ℕ} (hi : i ∈ Set.Icc 1 M) (S : Set ℕ) :
    indDelta S i + indDelta (Set.Icc 1 M \ S) i = indDelta (Set.Icc 1 M) i := by
  rw [indDelta_of_mem hi]
  by_cases hS : i ∈ S
  · simp [hS, show i ∉ Set.Icc 1 M \ S from fun h ↦ h.2 hS]
  · simp [hS, show i ∈ Set.Icc 1 M \ S from ⟨hi, hS⟩]

/-- Prefix truncation `S_t = S ∩ {1, …, t}` of a vertex or mini-vertex subset up to time `t`. -/
def prefixSet (S : Set ℕ) (t : ℕ) : Set ℕ := S ∩ Set.Icc 1 t

/-- Definitional unfolding of `prefixSet`. -/
theorem prefixSet_def (S : Set ℕ) (t : ℕ) : prefixSet S t = S ∩ Set.Icc 1 t := by rw [prefixSet]

/-- Membership characterization for `prefixSet S t`. -/
@[simp, grind =] theorem mem_prefixSet_iff {S : Set ℕ} {t i : ℕ} :
    i ∈ prefixSet S t ↔ i ∈ S ∧ 1 ≤ i ∧ i ≤ t := by simp [prefixSet, Set.mem_Icc]

/-- At time `0`, `prefixSet S 0` is empty. -/
@[simp, grind =] theorem prefixSet_zero (S : Set ℕ) : prefixSet S 0 = ∅ := by
  ext i; simp [prefixSet]

/-- `prefixSet S t` is always contained in `Set.Icc 1 t`. -/
theorem prefixSet_subset_Icc (S : Set ℕ) (t : ℕ) : prefixSet S t ⊆ Set.Icc 1 t :=
  Set.inter_subset_right

/-- If `S ⊆ Set.Icc 1 M`, then `prefixSet S M = S`. -/
theorem prefixSet_eq_self_of_subset {S : Set ℕ} {M : ℕ} (hS : S ⊆ Set.Icc 1 M) :
    prefixSet S M = S := Set.inter_eq_left.mpr hS

/-- Arrival-time measure `μ(S) = (√π / 2) * ∑_{j=1}^M δ_j^S c_{j-1}` on subsets of `{1, …, M}`. -/
noncomputable def muMeasure (M : ℕ) (S : Set ℕ) : ℝ :=
  (Real.sqrt Real.pi / 2) * ∑ j ∈ Finset.Icc 1 M, indDelta S j * coeffC (j - 1)

/-- Definitional unfolding of `muMeasure`. -/
theorem muMeasure_def (M : ℕ) (S : Set ℕ) :
    muMeasure M S =
      (Real.sqrt Real.pi / 2) * ∑ j ∈ Finset.Icc 1 M, indDelta S j * coeffC (j - 1) := by
  rw [muMeasure]

/-- Nonnegativity of `muMeasure M S`. -/
theorem muMeasure_nonneg (M : ℕ) (S : Set ℕ) : 0 ≤ muMeasure M S := by
  rw [muMeasure]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (indDelta_nonneg S j) (coeffC_nonneg _))

/-- Measure of the empty set vanishes. -/
@[simp, grind =] theorem muMeasure_empty (M : ℕ) : muMeasure M ∅ = 0 := by simp [muMeasure]

/-- At horizon `M = 0`, `muMeasure 0 S = 0`. -/
@[simp, grind =] theorem muMeasure_zero (S : Set ℕ) : muMeasure 0 S = 0 := by simp [muMeasure]

/-- Prefix-truncation formula: for `t ≤ M`, `muMeasure M (prefixSet S t)` sums over `1 ≤ j ≤ t`. -/
theorem muMeasure_prefixSet_eq {M t : ℕ} (ht : t ≤ M) (S : Set ℕ) :
    muMeasure M (prefixSet S t) =
      (Real.sqrt Real.pi / 2) * ∑ j ∈ Finset.Icc 1 t, indDelta S j * coeffC (j - 1) := by
  rw [muMeasure]; congr 1
  rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right ht)]
  have hzero : ∑ j ∈ Finset.Icc 1 M \ Finset.Icc 1 t,
      indDelta (prefixSet S t) j * coeffC (j - 1) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
      simp [show j ∉ prefixSet S t by rw [mem_prefixSet_iff]; omega]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  by_cases hS : j ∈ S
  · simp [hS, mem_prefixSet_iff.mpr ⟨hS, hj.1, hj.2⟩]
  · simp [hS, show j ∉ prefixSet S t from fun h ↦ hS (mem_prefixSet_iff.mp h).1]

/-- Horizon-invariance of prefix measure: for `t ≤ M`,
`muMeasure M (prefixSet S t) = muMeasure t S`. -/
theorem muMeasure_prefixSet_eq_muMeasure {M t : ℕ} (ht : t ≤ M) (S : Set ℕ) :
    muMeasure M (prefixSet S t) = muMeasure t S := muMeasure_prefixSet_eq ht S

/-- Monotonicity of `muMeasure` in the time horizon `M`. -/
theorem muMeasure_mono_time {t M : ℕ} (ht : t ≤ M) (S : Set ℕ) :
    muMeasure t S ≤ muMeasure M S := by
  rw [muMeasure, muMeasure]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht) fun j _ _ ↦
      mul_nonneg (indDelta_nonneg S j) (coeffC_nonneg _)) (by positivity)

/-- Monotonicity of `muMeasure` with respect to subset inclusion. -/
theorem muMeasure_mono_set (M : ℕ) {A B : Set ℕ} (hAB : A ⊆ B) :
    muMeasure M A ≤ muMeasure M B := by
  rw [muMeasure, muMeasure]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (coeffC_nonneg _)
  by_cases hj : j ∈ A
  · simp [hj, hAB hj]
  · simp [hj, indDelta_nonneg]

/-- Bilinear off-diagonal expansion of `muMeasure M A * muMeasure M B`. -/
theorem muMeasure_mul_eq (M : ℕ) (A B : Set ℕ) :
    muMeasure M A * muMeasure M B =
      (Real.pi / 4) *
        (∑ i ∈ Finset.Icc 1 M, indDelta A i * indDelta B i * coeffC (i - 1) ^ 2 +
          ∑ i ∈ Finset.Icc 1 M, indDelta A i * coeffC (i - 1) *
            ∑ j ∈ Finset.Icc 1 (i - 1), indDelta B j * coeffC (j - 1) +
          ∑ i ∈ Finset.Icc 1 M, indDelta B i * coeffC (i - 1) *
            ∑ j ∈ Finset.Icc 1 (i - 1), indDelta A j * coeffC (j - 1)) := by
  have hpi : (Real.sqrt Real.pi / 2) * (Real.sqrt Real.pi / 2) = Real.pi / 4 := by
    rw [show (Real.sqrt Real.pi / 2) * (Real.sqrt Real.pi / 2) = (Real.sqrt Real.pi) ^ 2 / 4 by
      ring, Real.sq_sqrt Real.pi_pos.le]
  have hsum : ∀ n : ℕ,
      (∑ i ∈ Finset.Icc 1 n, indDelta A i * coeffC (i - 1)) *
        (∑ i ∈ Finset.Icc 1 n, indDelta B i * coeffC (i - 1)) =
      ∑ i ∈ Finset.Icc 1 n, indDelta A i * indDelta B i * coeffC (i - 1) ^ 2 +
        ∑ i ∈ Finset.Icc 1 n, indDelta A i * coeffC (i - 1) *
          ∑ j ∈ Finset.Icc 1 (i - 1), indDelta B j * coeffC (j - 1) +
        ∑ i ∈ Finset.Icc 1 n, indDelta B i * coeffC (i - 1) *
          ∑ j ∈ Finset.Icc 1 (i - 1), indDelta A j * coeffC (j - 1) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      rw [Finset.sum_Icc_succ_top hk1, Finset.sum_Icc_succ_top hk1,
        Finset.sum_Icc_succ_top hk1, Finset.sum_Icc_succ_top hk1, Finset.sum_Icc_succ_top hk1]
      simp only [Nat.add_sub_cancel]; linear_combination ih
  calc muMeasure M A * muMeasure M B
      = ((Real.sqrt Real.pi / 2) * (Real.sqrt Real.pi / 2)) *
          ((∑ j ∈ Finset.Icc 1 M, indDelta A j * coeffC (j - 1)) *
            (∑ j ∈ Finset.Icc 1 M, indDelta B j * coeffC (j - 1))) := by
        rw [muMeasure, muMeasure]; ring
    _ = _ := by rw [hpi, hsum M]

/-- Diagonal-and-strict-lower-triangular expansion of `muMeasure M S ^ 2`. -/
theorem muMeasure_sq_eq (M : ℕ) (S : Set ℕ) :
    muMeasure M S ^ 2 =
      (Real.pi / 4) *
        (∑ i ∈ Finset.Icc 1 M, (indDelta S i * coeffC (i - 1)) ^ 2 +
          2 * ∑ i ∈ Finset.Icc 1 M, indDelta S i * coeffC (i - 1) *
            ∑ j ∈ Finset.Icc 1 (i - 1), indDelta S j * coeffC (j - 1)) := by
  rw [sq, muMeasure_mul_eq M S S]; congr 1
  rw [show ∑ i ∈ Finset.Icc 1 M, indDelta S i * indDelta S i * coeffC (i - 1) ^ 2 =
      ∑ i ∈ Finset.Icc 1 M, (indDelta S i * coeffC (i - 1)) ^ 2 from
    Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Finite additivity of `muMeasure M` across relative complements inside `Set.Icc 1 M`. -/
theorem muMeasure_add_sdiff (M : ℕ) (S : Set ℕ) :
    muMeasure M S + muMeasure M (Set.Icc 1 M \ S) = muMeasure M (Set.Icc 1 M) := by
  rw [muMeasure, muMeasure, muMeasure, ← mul_add, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [← add_mul, indDelta_add_sdiff (Finset.mem_Icc.mp hj)]

/-- Complement additivity `muMeasure M S + muMeasure M Sᶜ = muMeasure M (Set.Icc 1 M)`. -/
theorem muMeasure_compl_eq (M : ℕ) (S : Set ℕ) :
    muMeasure M S + muMeasure M Sᶜ = muMeasure M (Set.Icc 1 M) := by
  rw [← muMeasure_add_sdiff M S]; congr 1
  rw [muMeasure, muMeasure]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hS : j ∈ S
  · simp [hS, show j ∉ Set.Icc 1 M \ S from fun h ↦ h.2 hS]
  · simp [hS, show j ∈ Set.Icc 1 M \ S from ⟨Finset.mem_Icc.mp hj, hS⟩]

/-- Relative-complement subtraction formula for `muMeasure M`. -/
theorem muMeasure_sdiff_eq_sub (M : ℕ) (S : Set ℕ) :
    muMeasure M (Set.Icc 1 M \ S) = muMeasure M (Set.Icc 1 M) - muMeasure M S :=
  eq_sub_of_add_eq' (muMeasure_add_sdiff M S)

/-! ### Concentration and modularity rate functions -/

/-- Volume concentration rate `g_V(h) = (1/6) √(2 ln 2 (9 ln h + 8 ln 2)) + (2/3) ln 2 + 2`. -/
noncomputable def gVol (h : ℕ) : ℝ :=
  (1 / 6) * Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2)) +
    (2 / 3) * Real.log 2 + 2

/-- Definitional unfolding of `gVol`. -/
theorem gVol_def (h : ℕ) :
    gVol h = (1 / 6) * Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2)) +
      (2 / 3) * Real.log 2 + 2 := by rw [gVol]

/-- Reduced volume martingale rate `ḡ_V(h) = g_V(h) - 2`. -/
noncomputable def gVolBar (h : ℕ) : ℝ := gVol h - 2

/-- Definitional unfolding of `gVolBar`. -/
theorem gVolBar_def (h : ℕ) : gVolBar h = gVol h - 2 := by rw [gVolBar]

/-- Edge concentration rate `g_E(h) = g_V(h) / 2 + √(2 ln 2)`. -/
noncomputable def gEdge (h : ℕ) : ℝ := gVol h / 2 + Real.sqrt (2 * Real.log 2)

/-- Definitional unfolding of `gEdge`. -/
theorem gEdge_def (h : ℕ) : gEdge h = gVol h / 2 + Real.sqrt (2 * Real.log 2) := by rw [gEdge]

/-- Modularity numerator rate `f(h) = 6 g_V(h) + 4 √(2 ln 2) - g_V(h)^2 / √h`. -/
noncomputable def fMod (h : ℕ) : ℝ :=
  6 * gVol h + 4 * Real.sqrt (2 * Real.log 2) - gVol h ^ 2 / Real.sqrt h

/-- Definitional unfolding of `fMod`. -/
theorem fMod_def (h : ℕ) :
    fMod h = 6 * gVol h + 4 * Real.sqrt (2 * Real.log 2) - gVol h ^ 2 / Real.sqrt h := by
  rw [fMod]

/-- Algebraic relation `f(h) = 4 g_E(h) + 4 g_V(h) - g_V(h)^2 / √h`. -/
theorem fMod_eq_four_gEdge_add (h : ℕ) :
    fMod h = 4 * gEdge h + 4 * gVol h - gVol h ^ 2 / Real.sqrt h := by rw [fMod, gEdge]; ring

/-- Azuma edge-martingale threshold coefficient `B_ε = √((1 + ε) 2 ln 2)`. -/
noncomputable def bEps (ε : ℝ) : ℝ := Real.sqrt ((1 + ε) * 2 * Real.log 2)

/-- Definitional unfolding of `bEps`. -/
theorem bEps_def (ε : ℝ) : bEps ε = Real.sqrt ((1 + ε) * 2 * Real.log 2) := by rw [bEps]

/-- Strict positivity of `bEps ε` when `-1 < ε`. -/
theorem bEps_pos {ε : ℝ} (hε : -1 < ε) : 0 < bEps ε := by
  rw [bEps]
  have h1 : 0 < 1 + ε := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Base-`2` integer logarithm bound `Nat.log 2 n ≤ n`. -/
theorem nat_log_two_le_self (n : ℕ) : Nat.log 2 n ≤ n := Nat.log_le_self 2 n

/-- Equality between `⌊Real.logb 2 n⌋₊` and `Nat.log 2 n`. -/
theorem floor_logb_two_eq_nat_log (n : ℕ) : ⌊Real.logb 2 (n : ℝ)⌋₊ = Nat.log 2 n :=
  Real.natFloor_logb_natCast 2 n

/-- Strict positivity `0 < gVolBar h`. -/
theorem gVolBar_pos (h : ℕ) : 0 < gVolBar h := by
  rw [gVolBar, gVol]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2),
    Real.sqrt_nonneg (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2))]

/-- Strict lower bound `2 < gVol h`. -/
theorem two_lt_gVol (h : ℕ) : 2 < gVol h := by linarith [gVolBar_pos h, gVolBar_def h]

/-- Strict positivity `0 < gVol h`. -/
theorem gVol_pos (h : ℕ) : 0 < gVol h := lt_trans zero_lt_two (two_lt_gVol h)

/-- Monotonicity of `gVol` for positive integers `1 ≤ h₁ ≤ h₂`. -/
theorem gVol_mono {h₁ h₂ : ℕ} (hh₁ : 1 ≤ h₁) (hle : h₁ ≤ h₂) : gVol h₁ ≤ gVol h₂ := by
  rw [gVol, gVol]
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog : Real.log h₁ ≤ Real.log h₂ :=
    Real.log_le_log (by exact_mod_cast hh₁) (by exact_mod_cast hle)
  gcongr

/-- Strict positivity `0 < gEdge h`. -/
theorem gEdge_pos (h : ℕ) : 0 < gEdge h := by
  rw [gEdge]
  have hg : 0 < gVol h := gVol_pos h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Exact quadratic equation satisfied by `gVolBar h`:
`gVolBar h ^ 2 = (4 / 3) * Real.log 2 * gVolBar h + (1 / 2) * Real.log 2 * Real.log h`. -/
theorem gVolBar_sq_eq {h : ℕ} (hh : 1 ≤ h) :
    gVolBar h ^ 2 =
      (4 / 3) * Real.log 2 * gVolBar h + (1 / 2) * Real.log 2 * Real.log h := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
  set S := Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2))
  have hS_sq : S ^ 2 = 2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2) :=
    Real.sq_sqrt (by positivity)
  rw [show gVolBar h = (1 / 6) * S + (2 / 3) * Real.log 2 by simp only [gVolBar, gVol, S]; ring]
  linear_combination (1 / 36) * hS_sq

/-- Freedman quadratic exponent bound for `gVolBar h`: for `1 ≤ h` and `0 ≤ ε`,
`(1 + ε / 2) * ln 2 ≤ (1 + ε / 2)^2 * gVolBar h ^ 2 / ((1 / 2) * ln h + (4 / 3) * (1 + ε / 2) *
gVolBar h)`. -/
theorem freedman_gVolBar_quad_le {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 + ε / 2) * Real.log 2 ≤
      (1 + ε / 2) ^ 2 * gVolBar h ^ 2 /
        ((1 / 2) * Real.log h + (4 / 3) * (1 + ε / 2) * gVolBar h) := by
  have hg : 0 < gVolBar h := gVolBar_pos h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
  have hc : 0 < 1 + ε / 2 := by linarith
  rw [le_div_iff₀ (by positivity), ← sub_nonneg, show (1 + ε / 2) ^ 2 * gVolBar h ^ 2 -
      (1 + ε / 2) * Real.log 2 * ((1 / 2) * Real.log h + (4 / 3) * (1 + ε / 2) * gVolBar h) =
    (1 / 4) * ε * (1 + ε / 2) * Real.log 2 * Real.log h by rw [gVolBar_sq_eq hh]; ring]
  positivity

private lemma log_nat_le_two_mul_sqrt_sub_one {h : ℕ} (hh : 1 ≤ h) :
    Real.log h ≤ 2 * (Real.sqrt h - 1) := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
  have h2 : Real.log h = 2 * Real.log (Real.sqrt h) := by rw [Real.log_sqrt hpos.le]; ring
  linarith

/-- For `h ≥ 4`, `gVol h < 2 * √h`. -/
theorem gVol_lt_two_mul_sqrt {h : ℕ} (hh : 4 ≤ h) : gVol h < 2 * Real.sqrt h := by
  have hsqrt_ge : 2 ≤ Real.sqrt h :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hh)
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogh : Real.log h ≤ 2 * (Real.sqrt h - 1) := log_nat_le_two_mul_sqrt_sub_one (by omega)
  have hrad_lt : Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2)) <
      12 * Real.sqrt h - 15 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith [sq_nonneg (Real.sqrt h - 2)]
  rw [gVol]; linarith

/-- For `1 ≤ h ≤ 3`, `1 < fMod h / √h`. -/
theorem one_lt_fMod_div_sqrt {h : ℕ} (hh1 : 1 ≤ h) (hh3 : h ≤ 3) :
    1 < fMod h / Real.sqrt h := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh1
  have hsqrt_ge : 1 ≤ Real.sqrt h := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hh1)
  have hsqrt_lt : Real.sqrt h < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact_mod_cast (by omega : h < 4)
  have hg_gt : 2 < gVol h := two_lt_gVol h
  have hg_lt : gVol h < 4 := by
    have hle : gVol h ≤ gVol 4 := gVol_mono hh1 (by omega)
    have hlt4 := gVol_lt_two_mul_sqrt (le_refl 4)
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hlt4
    linarith
  rw [one_lt_div (by positivity), fMod]
  have hdiv_le : gVol h ^ 2 / Real.sqrt h ≤ gVol h ^ 2 := div_le_self (by positivity) hsqrt_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2 : 0 < Real.sqrt (2 * Real.log 2) := by positivity
  nlinarith [sq_nonneg (gVol h - 3)]

/-- For `h ≥ 1`, `gVol h ≤ 6 * √h`, so `0 < fMod h`. -/
theorem fMod_pos {h : ℕ} (hh : 1 ≤ h) : 0 < fMod h := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hsqrt_ge : 1 ≤ Real.sqrt h := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogh : Real.log h ≤ 2 * (Real.sqrt h - 1) := log_nat_le_two_mul_sqrt_sub_one hh
  have hrad_le : Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2)) ≤
      6 * Real.sqrt h := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt hpos.le]⟩
  have hg_le : gVol h ≤ 6 * Real.sqrt h := by rw [gVol]; linarith
  have hg_pos : 0 < gVol h := gVol_pos h
  have hdiv_le : gVol h ^ 2 / Real.sqrt h ≤ 6 * gVol h := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [fMod]
  have hsqrt2 : 0 < Real.sqrt (2 * Real.log 2) := by positivity
  linarith

private lemma tendsto_sqrt_log_nat_atTop :
    Tendsto (fun h : ℕ ↦ Real.sqrt (Real.log h)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_div_nat_zero :
    Tendsto (fun h : ℕ ↦ Real.log h / (h : ℝ)) atTop (𝓝 0) :=
  ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp [Function.comp_apply]

private lemma tendsto_log_div_sqrt_nat_zero :
    Tendsto (fun h : ℕ ↦ Real.log h / Real.sqrt h) atTop (𝓝 0) := by
  have hreal := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp := (hreal.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with h _
  simp only [Function.comp_apply, pow_one, one_mul, add_zero, div_eq_mul_inv,
    Real.log_sqrt (Nat.cast_nonneg h)]
  ring

/-- Asymptotic equivalence `gVol h ~ (1 / 2) * √(2 ln 2) * √(ln h)` as `h → ∞`. -/
theorem gVol_isEquivalent :
    (fun h : ℕ ↦ gVol h) ~[atTop]
      fun h : ℕ ↦ (1 / 2) * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_ne : (1 / 2 : ℝ) * Real.sqrt (2 * Real.log 2) ≠ 0 := by positivity
  have hinv_log : Tendsto (fun h : ℕ ↦ (Real.log h)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_slog : Tendsto (fun h : ℕ ↦ (Real.sqrt (Real.log h))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_log_nat_atTop
  have hinner : Tendsto (fun h : ℕ ↦ Real.sqrt (1 + (8 * Real.log 2 / 9) * (Real.log h)⁻¹))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun h : ℕ ↦ 1 + (8 * Real.log 2 / 9) * (Real.log h)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv_log.const_mul (8 * Real.log 2 / 9))
    have h2 := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp h1
    rwa [Real.sqrt_one] at h2
  let φ : ℕ → ℝ := fun h ↦
    Real.sqrt (1 + (8 * Real.log 2 / 9) * (Real.log h)⁻¹) +
      (((2 / 3) * Real.log 2 + 2) / ((1 / 2) * Real.sqrt (2 * Real.log 2))) *
        (Real.sqrt (Real.log h))⁻¹
  have hφ : Tendsto φ atTop (𝓝 1) := by simpa [φ] using hinner.add (hinv_slog.const_mul _)
  refine hφ.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with h hh
  have hh_cast : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hslog_pos : 0 < Real.sqrt (Real.log h) := Real.sqrt_pos.mpr hlogh_pos
  have hrad_eq :
      Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2)) =
        3 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h) *
          Real.sqrt (1 + (8 * Real.log 2 / 9) * (Real.log h)⁻¹) := by
    have h9 : 9 * Real.log h + 8 * Real.log 2 =
        9 * Real.log h * (1 + (8 * Real.log 2 / 9) * (Real.log h)⁻¹) := by
      field_simp [hlogh_pos.ne']
    rw [h9, show 2 * Real.log 2 * (9 * Real.log h * (1 + (8 * Real.log 2 / 9) * (Real.log h)⁻¹)) =
      (3 : ℝ) ^ 2 * (2 * Real.log 2) * Real.log h *
        (1 + (8 * Real.log 2 / 9) * (Real.log h)⁻¹) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  simp only [φ, gVol, Pi.div_apply]
  rw [hrad_eq]; field_simp [hc_ne, hslog_pos.ne']; ring

/-- `gVol h ^ 2 / √h → 0` as `h → ∞`. -/
theorem tendsto_gVol_sq_div_sqrt_zero :
    Tendsto (fun h : ℕ ↦ gVol h ^ 2 / Real.sqrt h) atTop (𝓝 0) := by
  have hbigO : (fun h : ℕ ↦ gVol h) =O[atTop] fun h : ℕ ↦ Real.sqrt (Real.log h) :=
    gVol_isEquivalent.isBigO.trans (Asymptotics.isBigO_const_mul_self _ _ _)
  obtain ⟨C, _, hC⟩ := hbigO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun h _ ↦ by positivity⟩) ?_
    (by simpa using tendsto_log_div_sqrt_nat_zero.const_mul (C ^ 2))
  filter_upwards [hC, eventually_ge_atTop 1] with h hh hh1
  have hlogh_nonneg : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh1)
  rw [Real.norm_of_nonneg (gVol_pos h).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  have hsq : gVol h ^ 2 ≤ C ^ 2 * Real.log h := by
    calc gVol h ^ 2 ≤ (C * Real.sqrt (Real.log h)) ^ 2 := pow_le_pow_left₀ (gVol_pos h).le hh 2
      _ = C ^ 2 * (Real.sqrt (Real.log h)) ^ 2 := by ring
      _ = C ^ 2 * Real.log h := by rw [Real.sq_sqrt hlogh_nonneg]
  calc gVol h ^ 2 / Real.sqrt h ≤ (C ^ 2 * Real.log h) / Real.sqrt h := by gcongr
    _ = C ^ 2 * (Real.log h / Real.sqrt h) := by ring

/-- Asymptotic equivalence `fMod h ~ 3 * √(2 ln 2) * √(ln h)` as `h → ∞`. -/
theorem fMod_isEquivalent :
    (fun h : ℕ ↦ fMod h) ~[atTop]
      fun h : ℕ ↦ 3 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_ne : (3 : ℝ) * Real.sqrt (2 * Real.log 2) ≠ 0 := by positivity
  have hg := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 2] with h hh
    have hlogh : 0 < Real.log h := Real.log_pos (by exact_mod_cast hh)
    positivity)).mp gVol_isEquivalent
  have hinv_slog : Tendsto (fun h : ℕ ↦ (Real.sqrt (Real.log h))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_log_nat_atTop
  have hrem : Tendsto (fun h : ℕ ↦
      (4 * Real.sqrt (2 * Real.log 2) - gVol h ^ 2 / Real.sqrt h) /
        (3 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun h : ℕ ↦ 4 * Real.sqrt (2 * Real.log 2) - gVol h ^ 2 / Real.sqrt h)
        atTop (𝓝 (4 * Real.sqrt (2 * Real.log 2))) := by
      simpa using tendsto_const_nhds.sub tendsto_gVol_sq_div_sqrt_zero
    have hden : Tendsto (fun h : ℕ ↦ (3 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h))⁻¹)
        atTop (𝓝 0) := by
      simpa [mul_inv_rev, mul_comm] using hinv_slog.const_mul (3 * Real.sqrt (2 * Real.log 2))⁻¹
    simpa [div_eq_mul_inv] using hnum.mul hden
  have hmain : Tendsto (fun h : ℕ ↦
      gVol h / ((1 / 2) * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h)) +
        (4 * Real.sqrt (2 * Real.log 2) - gVol h ^ 2 / Real.sqrt h) /
          (3 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h))) atTop (𝓝 1) := by
    simpa using hg.add hrem
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with h hh
  have hh_cast : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hslog_pos : 0 < Real.sqrt (Real.log h) := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by linarith)
  simp only [fMod, Pi.div_apply]
  field_simp [hc_ne, hslog_pos.ne', hsh_pos.ne']; ring

/-- The modularity upper-bound rate `fMod h / √h` vanishes as `h → ∞`. -/
theorem tendsto_fMod_div_sqrt_zero :
    Tendsto (fun h : ℕ ↦ fMod h / Real.sqrt h) atTop (𝓝 0) := by
  have hbigO : (fun h : ℕ ↦ fMod h) =O[atTop] fun h : ℕ ↦ Real.sqrt (Real.log h) :=
    fMod_isEquivalent.isBigO.trans (Asymptotics.isBigO_const_mul_self _ _ _)
  obtain ⟨C, _, hC⟩ := hbigO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hsqrt_zero : Tendsto (fun h : ℕ ↦ Real.sqrt (Real.log h) / Real.sqrt h) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp tendsto_log_div_nat_zero
    rw [Real.sqrt_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    simp [Function.comp_apply, Real.sqrt_div (Real.log_nonneg hh1)]
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun h hh ↦
    div_nonneg (fMod_pos hh).le (Real.sqrt_nonneg _)⟩) ?_ (by simpa using hsqrt_zero.const_mul C)
  filter_upwards [hC, eventually_ge_atTop 1] with h hh hh1
  rw [Real.norm_of_nonneg (fMod_pos hh1).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  calc fMod h / Real.sqrt h ≤ (C * Real.sqrt (Real.log h)) / Real.sqrt h := by gcongr
    _ = C * (Real.sqrt (Real.log h) / Real.sqrt h) := by ring

/-- Explicit decimal dominance `6 g_V(h) + 4 √(2 ln 2) < 3.54 √(ln h + 0.62) + 19.49` for all
`h ≥ 1`, bridging the main modularity theorem to its explicit decimal corollary. -/
theorem six_mul_gVol_add_lt_corMain {h : ℕ} (hh : 1 ≤ h) :
    6 * gVol h + 4 * Real.sqrt (2 * Real.log 2) <
      3.54 * Real.sqrt (Real.log h + 0.62) + 19.49 := by
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
  have hsqrt2log2 : Real.sqrt (2 * Real.log 2) < 1.177411 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hrad_eq : Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2)) =
      3 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log h + (8 / 9) * Real.log 2) := by
    rw [show 2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2) =
        (3 : ℝ) ^ 2 * (2 * Real.log 2) * (Real.log h + (8 / 9) * Real.log 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hprod_lt :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith :
      Real.log h + (8 / 9) * Real.log 2 ≤ Real.log h + 0.62))
      (by positivity : 0 ≤ 3 * Real.sqrt (2 * Real.log 2))).trans_lt
      (mul_lt_mul_of_pos_right (by linarith : 3 * Real.sqrt (2 * Real.log 2) < 3.54)
        (Real.sqrt_pos.mpr (by linarith)))
  rw [show 6 * gVol h + 4 * Real.sqrt (2 * Real.log 2) =
    Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2)) +
      (4 * Real.log 2 + 12 + 4 * Real.sqrt (2 * Real.log 2)) by rw [gVol]; ring, hrad_eq]
  linarith

/-- For every `h ≥ 1`, there exists `ε > 0` such that `(1 + ε) * fMod h` is bounded above by the
explicit decimal expression `3.54 * √(ln h + 0.62) + 19.49`. -/
theorem exists_eps_mul_fMod_le_corMain {h : ℕ} (hh : 1 ≤ h) :
    ∃ ε > 0, (1 + ε) * fMod h ≤ 3.54 * Real.sqrt (Real.log h + 0.62) + 19.49 := by
  have hf_pos : 0 < fMod h := fMod_pos hh
  have hstrict : fMod h < 3.54 * Real.sqrt (Real.log h + 0.62) + 19.49 :=
    (by rw [fMod]; linarith [show 0 ≤ gVol h ^ 2 / Real.sqrt h by positivity] :
      fMod h ≤ 6 * gVol h + 4 * Real.sqrt (2 * Real.log 2)).trans_lt
      (six_mul_gVol_add_lt_corMain hh)
  refine ⟨(3.54 * Real.sqrt (Real.log h + 0.62) + 19.49 - fMod h) / fMod h,
    div_pos (sub_pos.mpr hstrict) hf_pos, by field_simp [hf_pos.ne']; linarith⟩

private lemma log_810_bounds : 6.697034 < Real.log 810 ∧ Real.log 810 < 6.697035 := by
  have hlog810 : Real.log 810 = Real.log 2 + Real.log 5 + 4 * Real.log 3 := by
    rw [show (810 : ℝ) = 2 * 5 * (3 : ℝ) ^ 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]⟩

private lemma log_sub_le_two_sqrt_sub_div {h h₀ : ℕ} (hh₀ : 0 < h₀) (hh : h₀ ≤ h) :
    Real.log h - Real.log h₀ ≤ 2 * (Real.sqrt h - Real.sqrt h₀) / Real.sqrt h₀ := by
  have hh0_pos : (0 : ℝ) < h₀ := by exact_mod_cast hh₀
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (lt_of_lt_of_le hh₀ hh)
  have hquot := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt h / Real.sqrt h₀)
  have hlhs : 2 * Real.log (Real.sqrt h / Real.sqrt h₀) = Real.log h - Real.log h₀ := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_sqrt hh_pos.le, Real.log_sqrt hh0_pos.le]; ring
  have hrhs : 2 * (Real.sqrt h / Real.sqrt h₀ - 1) =
      2 * (Real.sqrt h - Real.sqrt h₀) / Real.sqrt h₀ := by field_simp
  linarith

private lemma sqrt_sub_le_div_two_sqrt {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    Real.sqrt a - Real.sqrt b ≤ (a - b) / (2 * Real.sqrt b) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hle : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (hb.le.trans hab), Real.sq_sqrt hb.le]

/-- Explicit threshold `h ≥ 847` where `(3.54 √(ln h + 0.62) + 19.49) / √h < 1`. -/
theorem corMain_bound_lt_one {h : ℕ} (hh : 847 ≤ h) :
    (3.54 * Real.sqrt (Real.log h + 0.62) + 19.49) / Real.sqrt h < 1 := by
  have hh_pos : (0 : ℝ) < h := by positivity
  rw [div_lt_one (Real.sqrt_pos.mpr hh_pos)]
  obtain ⟨hlog810_gt, hlog810_lt⟩ := log_810_bounds
  have hlog847_lt : Real.log 847 < 6.74272 := by
    have heq : Real.log 847 = Real.log 810 + Real.log ((847 : ℝ) / 810) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (847 : ℝ) / 810)]
  have hlog847_gt : 6.697 < Real.log 847 := lt_of_lt_of_le (by linarith)
    (Real.log_le_log (by norm_num : (0 : ℝ) < 810) (by norm_num : (810 : ℝ) ≤ 847))
  have hs847_gt : (29.10326 : ℝ) < Real.sqrt 847 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs0_gt : (2.7 : ℝ) < Real.sqrt (Real.log 847 + 0.62) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hs0_lt : Real.sqrt (Real.log 847 + 0.62) < 2.71344 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hsh_ge : Real.sqrt 847 ≤ Real.sqrt h := Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hlog_diff := log_sub_le_two_sqrt_sub_div (by norm_num : 0 < 847) hh; push_cast at hlog_diff
  have hsqrt_diff : Real.sqrt (Real.log h + 0.62) - Real.sqrt (Real.log 847 + 0.62) ≤
      (Real.log h - Real.log 847) / (2 * Real.sqrt (Real.log 847 + 0.62)) := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 847) (by exact_mod_cast hh : (847 : ℝ) ≤ h)
    simpa only [add_sub_add_right_eq_sub] using sqrt_sub_le_div_two_sqrt
      (a := Real.log h + 0.62) (b := Real.log 847 + 0.62) (by linarith) (by linarith)
  have hstep : 3.54 * (Real.sqrt (Real.log h + 0.62) - Real.sqrt (Real.log 847 + 0.62)) ≤
      Real.sqrt h - Real.sqrt 847 := by
    have hd1 : 0 < Real.sqrt (Real.log 847 + 0.62) := by linarith
    have hd2 : 0 < Real.sqrt 847 := by linarith
    have h1 : Real.sqrt (Real.log h + 0.62) - Real.sqrt (Real.log 847 + 0.62) ≤
        (Real.sqrt h - Real.sqrt 847) / (Real.sqrt 847 * Real.sqrt (Real.log 847 + 0.62)) :=
      hsqrt_diff.trans ((div_le_div_of_nonneg_right hlog_diff (by positivity)).trans_eq
        (by field_simp))
    linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hsh_ge) (by norm_num : (0 : ℝ) < 78)
      (by nlinarith : (78 : ℝ) ≤ Real.sqrt 847 * Real.sqrt (Real.log 847 + 0.62))]
  linarith

/-- Explicit threshold `h ≥ 810` where `fMod h / √h < 1`. -/
theorem fMod_div_sqrt_lt_one {h : ℕ} (hh : 810 ≤ h) : fMod h / Real.sqrt h < 1 := by
  have hh_pos : (0 : ℝ) < h := by positivity
  rw [div_lt_one (Real.sqrt_pos.mpr hh_pos)]
  obtain ⟨hlog810_gt, hlog810_lt⟩ := log_810_bounds
  have hlog2_gt := Real.log_two_gt_d9; have hlog2_lt := Real.log_two_lt_d9
  have hs810_gt : (28.4604989 : ℝ) < Real.sqrt 810 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs810_lt : Real.sqrt 810 < 28.460499 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2log2_lt : Real.sqrt (2 * Real.log 2) < 1.1774101 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hrad0_gt :
      (9.55216 : ℝ) < Real.sqrt (2 * Real.log 2 * (9 * Real.log 810 + 8 * Real.log 2)) := by
    rw [Real.lt_sqrt (by norm_num)]
    calc (9.55216 : ℝ) ^ 2 < 2 * 0.6931471803 * (9 * 6.697034 + 8 * 0.6931471803) := by norm_num
      _ ≤ 2 * Real.log 2 * (9 * Real.log 810 + 8 * Real.log 2) := by gcongr
  have hrad0_lt :
      Real.sqrt (2 * Real.log 2 * (9 * Real.log 810 + 8 * Real.log 2)) < 9.552163 := by
    rw [Real.sqrt_lt' (by norm_num)]
    calc 2 * Real.log 2 * (9 * Real.log 810 + 8 * Real.log 2)
        ≤ 2 * 0.6931471808 * (9 * 6.697035 + 8 * 0.6931471808) := by gcongr
      _ < 9.552163 ^ 2 := by norm_num
  have hg0_gt : (4.054124 : ℝ) < gVol 810 := by rw [gVol]; linarith
  have hg0_lt : gVol 810 < 4.054126 := by rw [gVol]; linarith
  have hf810_lt : fMod 810 < Real.sqrt 810 := by
    rw [fMod]
    linarith [show (0.57749 : ℝ) < gVol 810 ^ 2 / Real.sqrt 810 by
      rw [lt_div_iff₀ (by positivity)]; nlinarith]
  have hsh_ge : Real.sqrt 810 ≤ Real.sqrt h := Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hg_ge : gVol 810 ≤ gVol h := gVol_mono (by norm_num) hh
  have hlog_diff := log_sub_le_two_sqrt_sub_div (by norm_num : 0 < 810) hh; push_cast at hlog_diff
  have hg_diff : gVol h - gVol 810 ≤ 0.14 * (Real.sqrt h - Real.sqrt 810) := by
    set R := Real.sqrt (2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2))
    set R0 := Real.sqrt (2 * Real.log 2 * (9 * Real.log 810 + 8 * Real.log 2))
    have hl : Real.log 810 ≤ Real.log h := Real.log_le_log (by norm_num) (by exact_mod_cast hh)
    have h6diff : 6 * (gVol h - gVol 810) = R - R0 := by simp only [gVol, R, R0]; ring
    have hR_diff : R - R0 ≤ 18 * Real.log 2 * (Real.log h - Real.log 810) / (2 * R0) := by
      have hsub := sqrt_sub_le_div_two_sqrt
        (a := 2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2))
        (b := 2 * Real.log 2 * (9 * Real.log 810 + 8 * Real.log 2)) (by positivity) (by gcongr)
      simpa only [R, R0, show 2 * Real.log 2 * (9 * Real.log h + 8 * Real.log 2) -
          2 * Real.log 2 * (9 * Real.log 810 + 8 * Real.log 2) =
        18 * Real.log 2 * (Real.log h - Real.log 810) by ring] using hsub
    have hR0_pos : 0 < R0 := by linarith
    have hstep1 : gVol h - gVol 810 ≤
        3 * Real.log 2 * (Real.sqrt h - Real.sqrt 810) / (R0 * Real.sqrt 810) := by
      calc gVol h - gVol 810 = (R - R0) / 6 := by linarith
        _ ≤ (18 * Real.log 2 * (Real.log h - Real.log 810) / (2 * R0)) / 6 := by gcongr
        _ = (3 / 2) * Real.log 2 * (Real.log h - Real.log 810) / R0 := by ring
        _ ≤ (3 / 2) * Real.log 2 * (2 * (Real.sqrt h - Real.sqrt 810) / Real.sqrt 810) / R0 := by
            gcongr
        _ = 3 * Real.log 2 * (Real.sqrt h - Real.sqrt 810) / (R0 * Real.sqrt 810) := by field_simp
    have hstep2 : 3 * Real.log 2 * (Real.sqrt h - Real.sqrt 810) / (R0 * Real.sqrt 810) ≤
        2.1 * (Real.sqrt h - Real.sqrt 810) / 270 :=
      (div_le_div_of_nonneg_left (by nlinarith) (by norm_num : (0 : ℝ) < 270)
        (by nlinarith)).trans (by gcongr; linarith)
    linarith
  have hdiv_diff : gVol 810 ^ 2 / Real.sqrt 810 - gVol h ^ 2 / Real.sqrt h ≤
      0.03 * (Real.sqrt h - Real.sqrt 810) := by
    have h1 : gVol 810 ^ 2 / Real.sqrt h ≤ gVol h ^ 2 / Real.sqrt h := by gcongr
    have h2 : gVol 810 ^ 2 / Real.sqrt 810 - gVol 810 ^ 2 / Real.sqrt h =
        gVol 810 ^ 2 * (Real.sqrt h - Real.sqrt 810) / (Real.sqrt 810 * Real.sqrt h) := by
      field_simp
    have hden_ge : (810 : ℝ) ≤ Real.sqrt 810 * Real.sqrt h :=
      (Real.mul_self_sqrt (by norm_num)).symm.trans_le
        (mul_le_mul_of_nonneg_left hsh_ge (by positivity))
    have hg0_sq : gVol 810 ^ 2 ≤ 17 := by nlinarith
    have h3 : gVol 810 ^ 2 * (Real.sqrt h - Real.sqrt 810) / (Real.sqrt 810 * Real.sqrt h) ≤
        17 * (Real.sqrt h - Real.sqrt 810) / 810 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 810) hden_ge).trans
        (by gcongr)
    linarith
  have hexp : fMod h - fMod 810 =
      6 * (gVol h - gVol 810) + (gVol 810 ^ 2 / Real.sqrt 810 - gVol h ^ 2 / Real.sqrt h) := by
    simp only [fMod]; ring
  linarith

end Papers.arxiv_2501_06771
