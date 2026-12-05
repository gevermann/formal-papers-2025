module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_09645.HilbertRecurrence

import PaperLib.Analysis.SpecialFunctions.Polygamma

/-!
# Volterra Kernels, Step Functions, and the Meromorphic Mellin Transform `g*(z)`

This module sets up the Section 2 and Section 4 Volterra--Mellin objects for Benoit Cloitre's
*On the Orthorecursive Expansion of Unity* (`arXiv:2505.09645`), entirely within
`namespace Papers.arxiv_2505_09645`:
1. The 1-indexed sequence `orthorecursiveSeq` (`a_n = c_{n-1}` for `n ≥ 1`, `a_0 = 0`), step sums
   `partialSumStep` (`A(x)`) and `weightedSumStep` (`A_g(x)`), kernel `orthorecursiveKernel`
   (`g(t) = 2 / (1 + t)`), multiplicative Volterra convolution `multConv` (`F ⋆ H`), Volterra
   kernel `volterraKernel` (`k(y) = 2y / (1 + y)²`), and Mellin transforms `modifiedMellin` /
   `halfLineMellin`.
2. The meromorphic normal-form continuation `orthorecursiveMellin` (`g*(z)`), its analyticity on
   `ℂ \ {1, 2, 3, …}`, and its simple poles at `{1, 2, 3, …}` (`meromorphicOrderAt = -1`,
   `MeromorphicNFOn Set.univ`).

## Main declarations

- `Papers.arxiv_2505_09645.orthorecursiveSeq`: 1-indexed sequence `a_n = c_{n - 1}`.
- `Papers.arxiv_2505_09645.partialSumStep`, `weightedSumStep`: step sum `A(x)` and weighted
  sum `A_g(x)`.
- `Papers.arxiv_2505_09645.orthorecursiveKernel`, `volterraKernel`, `multConv`: smoothing kernel
  `g(t) = 2 / (1 + t)`, Volterra kernel `k(y) = 2y / (1 + y)²`, and multiplicative convolution.
- `Papers.arxiv_2505_09645.modifiedMellin`, `halfLineMellin`: modified and half-line Mellin
  transforms.
- `Papers.arxiv_2505_09645.orthorecursiveMellin`,
  `orthorecursiveMellin_zero_eq_orthorecursiveKernel_zero`,
  `tendsto_orthorecursiveKernel_nhdsGT_zero`, `analyticAt_orthorecursiveMellin_iff`,
  `meromorphicNFOn_orthorecursiveMellin`: meromorphic normal form and origin value `g^*(0) = g(0^+)`
  of `g*(z)`.

## Source correspondence

- Section 2: `partialSumStep`, `weightedSumStep`,
  `orthorecursiveKernel`, `multConv`, `volterraKernel`, `modifiedMellin`, `halfLineMellin`,
  `orthorecursiveMellin`, `orthorecursiveMellin_zero_eq_orthorecursiveKernel_zero`,
  `tendsto_orthorecursiveKernel_nhdsGT_zero`.
- Section 4: `orthorecursiveSeq`, `sum_orthorecursiveSeq_div_eq_zero`,
  `partialSumStep_orthorecursiveSeq_succ`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_09645

/-! ### 1. 1-indexed orthorecursive sequence, step sums, and Volterra kernels -/

/-- The 1-indexed complex orthorecursive sequence `a_n := c_{n - 1}` (`n ≥ 1`), with `a_0 = 0`. -/
def orthorecursiveSeq (n : ℕ) : ℂ :=
  if n = 0 then 0 else (orthorecursiveCoeff (n - 1) : ℂ)

/-- Definitional unfolding of `orthorecursiveSeq`. -/
theorem orthorecursiveSeq_def (n : ℕ) :
    orthorecursiveSeq n = if n = 0 then 0 else (orthorecursiveCoeff (n - 1) : ℂ) := (rfl)

@[simp, grind =]
theorem orthorecursiveSeq_zero : orthorecursiveSeq 0 = 0 := by simp [orthorecursiveSeq_def]

@[simp, grind =]
theorem orthorecursiveSeq_succ (n : ℕ) :
    orthorecursiveSeq (n + 1) = (orthorecursiveCoeff n : ℂ) := by simp [orthorecursiveSeq_def]

/-- Evaluation of `orthorecursiveSeq n` for `1 ≤ n`. -/
theorem orthorecursiveSeq_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    orthorecursiveSeq n = (orthorecursiveCoeff (n - 1) : ℂ) := by
  have hne : n ≠ 0 := by omega
  simp [orthorecursiveSeq_def, hne]

/-- 1-indexed form `\sum_{n=1}^{N + 1} a_n / (N + n) = 0` (`N ≥ 1`) of the orthorecursive
recurrence. -/
theorem sum_orthorecursiveSeq_div_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (N + 1), orthorecursiveSeq n / ((N : ℂ) + n) = 0 := by
  have hIcc : Finset.Icc 1 (N + 1) = Finset.Ico 1 (1 + (N + 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hcast :
      (∑ k ∈ Finset.range (N + 1), orthorecursiveSeq (1 + k) / ((N : ℂ) + ↑(1 + k))) =
        ((∑ k ∈ Finset.range (N + 1),
          orthorecursiveCoeff k / ((N : ℝ) + k + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, orthorecursiveSeq_succ]; push_cast; congr 1; ring
  rw [hcast, sum_orthorecursiveCoeff_div_eq_zero hN, Complex.ofReal_zero]

/-- Summatory step function `A(x) := ∑_{1 ≤ n ≤ x} a_n` for `x ≥ 1`, vanishing on `(-∞, 1)`. -/
def partialSumStep (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  if x < 1 then 0 else ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

/-- Definitional unfolding of `partialSumStep`. -/
theorem partialSumStep_def (a : ℕ → ℂ) (x : ℝ) :
    partialSumStep a x = if x < 1 then 0 else ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := (rfl)

@[simp, grind =]
theorem partialSumStep_of_lt_one (a : ℕ → ℂ) {x : ℝ} (hx : x < 1) :
    partialSumStep a x = 0 := by simp [partialSumStep_def, hx]

/-- Evaluation of `partialSumStep` on `[1, ∞)`. -/
theorem partialSumStep_of_one_le {a : ℕ → ℂ} {x : ℝ} (hx : 1 ≤ x) :
    partialSumStep a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by
  have hnot : ¬ x < 1 := not_lt.mpr hx
  simp [partialSumStep_def, hnot]

@[simp, grind =]
theorem partialSumStep_natCast (a : ℕ → ℂ) (N : ℕ) :
    partialSumStep a (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, a n := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    rw [partialSumStep_of_one_le h1, Nat.floor_natCast]

@[simp]
theorem partialSumStep_one (a : ℕ → ℂ) : partialSumStep a 1 = a 1 := by
  simpa using partialSumStep_natCast a 1

/-- Finite-horizon indicator decomposition `A(t) = ∑_{1 ≤ n ≤ ⌊x⌋₊} (if n ≤ t then a_n else 0)`
valid for all `t ≤ x`, allowing Fubini exchanges on `[1, x]` without unfolding `partialSumStep`. -/
theorem partialSumStep_eq_sum_ite (a : ℕ → ℂ) {t x : ℝ} (htx : t ≤ x) :
    partialSumStep a t = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if (n : ℝ) ≤ t then a n else 0 := by
  by_cases ht : t < 1
  · rw [partialSumStep_of_lt_one a ht, Finset.sum_eq_zero]
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnot : ¬ (n : ℝ) ≤ t := by linarith
    simp [hnot]
  · push Not at ht
    rw [partialSumStep_of_one_le ht, ← Finset.sum_filter]
    congr 1; ext n
    simp only [Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun ⟨h1, hn⟩ ↦ ⟨⟨h1, hn.trans (Nat.floor_mono htx)⟩,
      (Nat.le_floor_iff (by linarith)).mp hn⟩,
      fun ⟨⟨h1, _⟩, hnt⟩ ↦ ⟨h1, (Nat.le_floor_iff (by linarith)).mpr hnt⟩⟩

/-- Borel measurability of the step partial sum `partialSumStep a`. -/
@[fun_prop]
theorem measurable_partialSumStep (a : ℕ → ℂ) : Measurable (partialSumStep a) := by
  have hsum : Measurable fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n :=
    (measurable_of_countable fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, a n).comp Nat.floor_mono.measurable
  exact Measurable.ite measurableSet_Iio measurable_const hsum

/-- Local interval integrability of `partialSumStep a` on every real interval. -/
theorem intervalIntegrable_partialSumStep (a : ℕ → ℂ) (u v : ℝ) :
    IntervalIntegrable (partialSumStep a) volume u v := by
  rw [intervalIntegrable_iff]
  let B : ℝ := max (max u v) 1
  have hlt : volume (Set.uIoc u v) < ⊤ := measure_Ioc_lt_top
  refine (MeasureTheory.integrableOn_const (C := ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, ‖a n‖)
    (hs := hlt.ne)).mono' (measurable_partialSumStep a).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
  have htB : t ≤ B := (Set.mem_uIoc.mp ht).elim
    (fun h ↦ h.2.trans ((le_max_right u v).trans (le_max_left _ _)))
    (fun h ↦ h.2.trans ((le_max_left u v).trans (le_max_left _ _)))
  rw [partialSumStep_eq_sum_ite a htB]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  split_ifs <;> simp

/-- Identification `A(N + 1) = C_N` between `partialSumStep orthorecursiveSeq` and
`orthorecursivePartialSum`. -/
@[simp, grind =]
theorem partialSumStep_orthorecursiveSeq_succ (N : ℕ) :
    partialSumStep orthorecursiveSeq ((N : ℝ) + 1) = (orthorecursivePartialSum N : ℂ) := by
  have hcast : ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hIcc : Finset.Icc 1 (N + 1) = Finset.Ico 1 (1 + (N + 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hcast, partialSumStep_natCast, hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    orthorecursivePartialSum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k, orthorecursiveSeq_succ]

/-- Natural-cast form `A(↑(N + 1)) = C_N` of `partialSumStep_orthorecursiveSeq_succ`. -/
theorem partialSumStep_orthorecursiveSeq_natCast_succ (N : ℕ) :
    partialSumStep orthorecursiveSeq ((N + 1 : ℕ) : ℝ) =
      (orthorecursivePartialSum N : ℂ) := by
  push_cast; exact partialSumStep_orthorecursiveSeq_succ N

/-- Weighted `g`-transform `A_g(x) := ∑_{1 ≤ n ≤ x} a_n g(n / x)` for `x ≥ 1`, vanishing on
`(-∞, 1)`. -/
def weightedSumStep (g : ℝ → ℂ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  if x < 1 then 0 else ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * g ((n : ℝ) / x)

/-- Definitional unfolding of `weightedSumStep`. -/
theorem weightedSumStep_def (g : ℝ → ℂ) (a : ℕ → ℂ) (x : ℝ) :
    weightedSumStep g a x =
      if x < 1 then 0 else ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * g ((n : ℝ) / x) := (rfl)

@[simp, grind =]
theorem weightedSumStep_of_lt_one (g : ℝ → ℂ) (a : ℕ → ℂ) {x : ℝ} (hx : x < 1) :
    weightedSumStep g a x = 0 := by simp [weightedSumStep_def, hx]

/-- Evaluation of `weightedSumStep` on `[1, ∞)`. -/
theorem weightedSumStep_of_one_le {g : ℝ → ℂ} {a : ℕ → ℂ} {x : ℝ} (hx : 1 ≤ x) :
    weightedSumStep g a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * g ((n : ℝ) / x) := by
  have hnot : ¬ x < 1 := not_lt.mpr hx
  simp [weightedSumStep_def, hnot]

@[simp, grind =]
theorem weightedSumStep_natCast (g : ℝ → ℂ) (a : ℕ → ℂ) (N : ℕ) :
    weightedSumStep g a (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, a n * g ((n : ℝ) / (N : ℝ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    rw [weightedSumStep_of_one_le h1, Nat.floor_natCast]

@[simp]
theorem weightedSumStep_one (g : ℝ → ℂ) (a : ℕ → ℂ) :
    weightedSumStep g a 1 = a 1 * g 1 := by
  simpa using weightedSumStep_natCast g a 1

/-- The orthorecursive smoothing kernel `g(t) = 2 / (1 + t)`. -/
def orthorecursiveKernel (t : ℝ) : ℂ :=
  ((2 / (1 + t) : ℝ) : ℂ)

/-- Definitional unfolding of `orthorecursiveKernel`. -/
theorem orthorecursiveKernel_def (t : ℝ) :
    orthorecursiveKernel t = ((2 / (1 + t) : ℝ) : ℂ) := (rfl)

@[grind =]
theorem orthorecursiveKernel_apply (t : ℝ) :
    orthorecursiveKernel t = 2 / (1 + (t : ℂ)) := by simp [orthorecursiveKernel_def]

/-- Complex quotient expression `g(t) = 2 / (1 + t)` for `1 + t ≠ 0`. -/
theorem orthorecursiveKernel_eq_div {t : ℝ} (ht : 1 + t ≠ 0) :
    orthorecursiveKernel t = 2 / (1 + (t : ℂ)) := by
  have htc : 1 + (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [orthorecursiveKernel_def, eq_div_iff htc]
  exact_mod_cast div_mul_cancel₀ (2 : ℝ) ht

@[simp, grind =]
theorem orthorecursiveKernel_zero : orthorecursiveKernel 0 = 2 := by
  norm_num [orthorecursiveKernel_def]

@[simp, grind =]
theorem orthorecursiveKernel_one : orthorecursiveKernel 1 = 1 := by
  norm_num [orthorecursiveKernel_def]

/-- Continuity of `orthorecursiveKernel` on `[0, ∞)`. -/
theorem continuousOn_orthorecursiveKernel :
    ContinuousOn orthorecursiveKernel (Set.Ici 0) := by
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht ↦ by
    linarith [Set.mem_Ici.mp ht]

/-- Norm formula `‖g(t)‖ = 2 / (1 + t)` for `t ≥ 0`. -/
theorem norm_orthorecursiveKernel_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ‖orthorecursiveKernel t‖ = 2 / (1 + t) := by
  rw [orthorecursiveKernel_def, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Multiplicative Volterra convolution `(F ⋆ H)(x) := ∫_1^x F(x / y) H(y) dy / y` on `[1, ∞)`,
vanishing for `x < 1`. -/
def multConv (F H : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < 1 then 0 else ∫ y in (1 : ℝ)..x, F (x / y) * H y / (y : ℂ)

/-- Definitional unfolding of `multConv`. -/
theorem multConv_def (F H : ℝ → ℂ) (x : ℝ) :
    multConv F H x = if x < 1 then 0 else ∫ y in (1 : ℝ)..x, F (x / y) * H y / (y : ℂ) := (rfl)

@[simp, grind =]
theorem multConv_of_lt_one (F H : ℝ → ℂ) {x : ℝ} (hx : x < 1) :
    multConv F H x = 0 := by simp [multConv_def, hx]

@[simp, grind =]
theorem multConv_one (F H : ℝ → ℂ) : multConv F H 1 = 0 := by simp [multConv_def]

/-- Interval-integral formula for `multConv` on `[1, ∞)`. -/
theorem multConv_of_one_le {F H : ℝ → ℂ} {x : ℝ} (hx : 1 ≤ x) :
    multConv F H x = ∫ y in (1 : ℝ)..x, F (x / y) * H y / (y : ℂ) := by
  have hnot : ¬ x < 1 := not_lt.mpr hx
  simp [multConv_def, hnot]

/-- Set-integral representation of `multConv` over `Set.Icc 1 x` for `x ≥ 1`. -/
theorem multConv_eq_setIntegral_Icc {F H : ℝ → ℂ} {x : ℝ} (hx : 1 ≤ x) :
    multConv F H x = ∫ y in Set.Icc (1 : ℝ) x, F (x / y) * H y / (y : ℂ) := by
  rw [multConv_of_one_le hx, intervalIntegral.integral_of_le hx,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- The Volterra kernel `k(y) = 2y / (1 + y)²` for `y ≥ 1`, vanishing on `(-∞, 1)`. -/
def volterraKernel (y : ℝ) : ℂ :=
  if y < 1 then 0 else ((2 * y / (1 + y) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `volterraKernel`. -/
theorem volterraKernel_def (y : ℝ) :
    volterraKernel y = if y < 1 then 0 else ((2 * y / (1 + y) ^ 2 : ℝ) : ℂ) := (rfl)

@[simp, grind =]
theorem volterraKernel_of_lt_one {y : ℝ} (hy : y < 1) : volterraKernel y = 0 := by
  simp [volterraKernel_def, hy]

/-- Evaluation of `volterraKernel` on `[1, ∞)`. -/
theorem volterraKernel_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    volterraKernel y = ((2 * y / (1 + y) ^ 2 : ℝ) : ℂ) := by
  have hnot : ¬ y < 1 := not_lt.mpr hy
  simp [volterraKernel_def, hnot]

/-- Complex rational expression for `volterraKernel y` on `[1, ∞)`. -/
theorem volterraKernel_of_one_le_eq_div {y : ℝ} (hy : 1 ≤ y) :
    volterraKernel y = 2 * (y : ℂ) / (1 + (y : ℂ)) ^ 2 := by
  rw [volterraKernel_of_one_le hy]; push_cast; rfl

@[simp, grind =]
theorem volterraKernel_one : volterraKernel 1 = 1 / 2 := by
  rw [volterraKernel_of_one_le le_rfl]; norm_num

/-- Continuity of `volterraKernel` on `[1, ∞)`. -/
theorem continuousOn_volterraKernel : ContinuousOn volterraKernel (Set.Ici 1) := by
  have hc : ContinuousOn (fun y : ℝ ↦ ((2 * y / (1 + y) ^ 2 : ℝ) : ℂ)) (Set.Ici 1) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.add continuousOn_id).pow 2) fun y hy ↦ by
        have hy1 : (1 : ℝ) ≤ y := Set.mem_Ici.mp hy; positivity
  exact hc.congr fun y hy ↦ volterraKernel_of_one_le hy

/-- Borel measurability of `volterraKernel`. -/
@[fun_prop]
theorem measurable_volterraKernel : Measurable volterraKernel :=
  Measurable.ite measurableSet_Iio measurable_const (by fun_prop)

/-- Exact norm formula `‖k(y)‖ = 2y / (1 + y)²` for `y ≥ 1`. -/
theorem norm_volterraKernel_eq {y : ℝ} (hy : 1 ≤ y) :
    ‖volterraKernel y‖ = 2 * y / (1 + y) ^ 2 := by
  rw [volterraKernel_of_one_le hy, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Global pointwise bound `‖k(y)‖ ≤ 2 / y` for `y ≥ 1`. -/
theorem norm_volterraKernel_le_two_div {y : ℝ} (hy : 1 ≤ y) :
    ‖volterraKernel y‖ ≤ 2 / y := by
  rw [norm_volterraKernel_eq hy, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Modified Mellin transform `g^*(z) := -z ∫_{(0, 1)} g(t) t^{-z - 1} dt`. -/
def modifiedMellin (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  -z * ∫ t in Set.Ioo (0 : ℝ) 1, g t * (t : ℂ) ^ (-z - 1)

/-- Definitional unfolding of `modifiedMellin`. -/
theorem modifiedMellin_def (g : ℝ → ℂ) (z : ℂ) :
    modifiedMellin g z = -z * ∫ t in Set.Ioo (0 : ℝ) 1, g t * (t : ℂ) ^ (-z - 1) := (rfl)

@[grind =]
theorem modifiedMellin_apply (g : ℝ → ℂ) (z : ℂ) :
    modifiedMellin g z = -z * ∫ t in Set.Ioo (0 : ℝ) 1, g t * (t : ℂ) ^ (-z - 1) := (rfl)

/-- Half-line Mellin transform `F̃(s) := ∫_{[1, ∞)} F(y) y^{-s - 1} dy`. -/
def halfLineMellin (F : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ici (1 : ℝ), F y * (y : ℂ) ^ (-s - 1)

/-- Definitional unfolding of `halfLineMellin`. -/
theorem halfLineMellin_def (F : ℝ → ℂ) (s : ℂ) :
    halfLineMellin F s = ∫ y in Set.Ici (1 : ℝ), F y * (y : ℂ) ^ (-s - 1) := (rfl)

@[grind =]
theorem halfLineMellin_apply (F : ℝ → ℂ) (s : ℂ) :
    halfLineMellin F s = ∫ y in Set.Ici (1 : ℝ), F y * (y : ℂ) ^ (-s - 1) := (rfl)

/-- When `F` vanishes on `(0, 1)`, its half-line Mellin transform at `s` agrees with Mathlib's
`mellin F (-s)`. -/
theorem halfLineMellin_eq_mellin_neg {F : ℝ → ℂ} (hF : ∀ y ∈ Set.Ioo (0 : ℝ) 1, F y = 0)
    (s : ℂ) : halfLineMellin F s = mellin F (-s) := by
  rw [halfLineMellin_def, mellin, ← integral_indicator measurableSet_Ici,
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext y
  by_cases hy0 : y ≤ 0
  · simp [Set.notMem_Ici.mpr (by linarith : y < 1), Set.notMem_Ioi.mpr hy0]
  · push Not at hy0
    by_cases hy1 : y < 1
    · simp [Set.notMem_Ici.mpr hy1, Set.mem_Ioi.mpr hy0, hF y ⟨hy0, hy1⟩]
    · push Not at hy1
      simp [Set.mem_Ici.mpr hy1, Set.mem_Ioi.mpr hy0, mul_comm]

/-! ### 2. Meromorphic normal-form continuation `g^*(z)` -/

/-- Meromorphic normal-form continuation `g^*(z) = z (ψ(-z / 2) - ψ((1 - z) / 2))` of the modified
Mellin transform of `g(t) = 2 / (1 + t)`, taking the removable value `2` at `z = 0` and the normal
form value `0` at its simple poles `z ∈ {1, 2, 3, …}`. -/
def orthorecursiveMellin (z : ℂ) : ℂ := by
  classical
  exact if z = 0 then 2
    else if ∃ n : ℕ, z = (n : ℂ) + 1 then 0
    else z * (digamma (-z / 2) - digamma ((1 - z) / 2))

/-- Definitional unfolding of `orthorecursiveMellin`. -/
theorem orthorecursiveMellin_def (z : ℂ) :
    orthorecursiveMellin z = by
      classical
      exact if z = 0 then 2
        else if ∃ n : ℕ, z = (n : ℂ) + 1 then 0
        else z * (digamma (-z / 2) - digamma ((1 - z) / 2)) := (rfl)

@[simp, grind =]
theorem orthorecursiveMellin_zero : orthorecursiveMellin 0 = 2 := by
  rw [orthorecursiveMellin_def]; simp

/-- At `z = 0`, `g^*(0) = g(0) = 2` unconditionally. -/
theorem orthorecursiveMellin_zero_eq_orthorecursiveKernel_zero :
    orthorecursiveMellin 0 = orthorecursiveKernel 0 := by
  rw [orthorecursiveMellin_zero, orthorecursiveKernel_zero]

/-- Right-hand limit `lim_{t → 0^+} g(t) = g^*(0)` unconditionally. -/
theorem tendsto_orthorecursiveKernel_nhdsGT_zero :
    Tendsto orthorecursiveKernel (𝓝[>] 0) (𝓝 (orthorecursiveMellin 0)) := by
  rw [orthorecursiveMellin_zero_eq_orthorecursiveKernel_zero]
  exact (continuousOn_orthorecursiveKernel 0 (Set.mem_Ici.mpr le_rfl)).mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

@[simp, grind =]
theorem orthorecursiveMellin_nat_add_one (n : ℕ) :
    orthorecursiveMellin ((n : ℂ) + 1) = 0 := by
  have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [orthorecursiveMellin_def]
  split_ifs with h0 hex
  · exact absurd h0 hne
  · rfl
  · exact absurd ⟨n, rfl⟩ hex

@[simp]
theorem orthorecursiveMellin_one : orthorecursiveMellin 1 = 0 := by
  simpa using orthorecursiveMellin_nat_add_one 0

/-- Digamma representation of `orthorecursiveMellin` off `0` and `{1, 2, 3, …}`. -/
theorem orthorecursiveMellin_eq_digamma {z : ℂ} (hz0 : z ≠ 0)
    (hzn : ∀ n : ℕ, z ≠ (n : ℂ) + 1) :
    orthorecursiveMellin z = z * (digamma (-z / 2) - digamma ((1 - z) / 2)) := by
  rw [orthorecursiveMellin_def]
  split_ifs with h0 hex
  · exact absurd h0 hz0
  · rcases hex with ⟨n, hn⟩; exact absurd hn (hzn n)
  · rfl

/-- The complement `ℂ \ ℕ` of the nonnegative integers is open. -/
theorem isOpen_forall_ne_natCast : IsOpen {z : ℂ | ∀ n : ℕ, z ≠ (n : ℂ)} := by
  have heq : {z : ℂ | ∀ n : ℕ, z ≠ (n : ℂ)} =
      Neg.neg ⁻¹' {u : ℂ | ∀ k : ℕ, u + k ≠ 0} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h k hk ↦ h k (by linear_combination -hk),
      fun h k hk ↦ h k (by linear_combination -hk)⟩
  exact heq ▸ isOpen_forall_add_natCast_ne_zero.preimage continuous_neg

/-- The complement `ℂ \ {1, 2, 3, …}` of the poles of `orthorecursiveMellin` is open. -/
theorem isOpen_forall_ne_natCast_add_one :
    IsOpen {z : ℂ | ∀ n : ℕ, z ≠ (n : ℂ) + 1} := by
  have heq : {z : ℂ | ∀ n : ℕ, z ≠ (n : ℂ) + 1} =
      (fun z : ℂ ↦ z - 1) ⁻¹' {u : ℂ | ∀ n : ℕ, u ≠ (n : ℂ)} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h n hn ↦ h n (by linear_combination hn),
      fun h n hn ↦ h n (by linear_combination hn)⟩
  exact heq ▸ isOpen_forall_ne_natCast.preimage (continuous_id.sub continuous_const)

private theorem analyticAt_digamma {s : ℂ} (hs : ∀ k : ℕ, s + k ≠ 0) :
    AnalyticAt ℂ digamma s := by
  simpa only [funext polygamma_zero] using analyticAt_polygamma 0 hs

/-- `orthorecursiveMellin` is complex analytic at every point `z ∉ {1, 2, 3, …}`, including the
removable singularity at `z = 0`. -/
@[fun_prop]
theorem analyticAt_orthorecursiveMellin {z : ℂ} (hzn : ∀ n : ℕ, z ≠ (n : ℂ) + 1) :
    AnalyticAt ℂ orthorecursiveMellin z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · let f : ℂ → ℂ := fun w ↦ w * (digamma (-w / 2 + 1) - digamma ((1 - w) / 2)) + 2
    have hf_an : AnalyticAt ℂ f 0 := by
      have h1 : AnalyticAt ℂ (fun w : ℂ ↦ digamma (-w / 2 + 1)) 0 := by
        refine (analyticAt_digamma fun k hk ↦ ?_).comp (by fun_prop)
        have hre := congrArg Complex.re hk
        simp only [neg_zero, zero_div, zero_add, add_re, one_re, natCast_re, zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : AnalyticAt ℂ (fun w : ℂ ↦ digamma ((1 - w) / 2)) 0 := by
        refine (analyticAt_digamma fun k hk ↦ ?_).comp (by fun_prop)
        have hre := congrArg Complex.re hk
        simp only [sub_zero, add_re, div_ofNat_re, one_re, natCast_re, zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (analyticAt_id.mul (h1.sub h2)).add analyticAt_const
    refine hf_an.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [f]
    · have hwn (n : ℕ) : w ≠ (n : ℂ) + 1 := fun h ↦ by
        have hre : 1 ≤ w.re := by
          rw [h]; simp only [add_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [Complex.re_le_norm w]
      have hwp (m : ℕ) : -w / 2 ≠ -(m : ℂ) := fun h ↦ by
        have hwm : w = 2 * (m : ℂ) := by linear_combination -2 * h
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [Nat.cast_zero, mul_zero] at hwm; exact hw0 hwm
        · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
          have hnorm : ‖w‖ = 2 * (m : ℝ) := by
            rw [hwm, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
          linarith
      rw [orthorecursiveMellin_eq_digamma hw0 hwn]; dsimp only [f]
      rw [digamma_apply_add_one (-w / 2) hwp]; field_simp [hw0]; ring
  · have hnat : ∀ n : ℕ, z ≠ (n : ℂ) := by
      rintro (_ | n)
      · simpa using hz0
      · simpa using hzn n
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ digamma (-w / 2)) z :=
      (analyticAt_digamma fun k hk ↦ hnat (2 * k) (by push_cast; linear_combination -2 * hk)).comp
        (by fun_prop)
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ digamma ((1 - w) / 2)) z :=
      (analyticAt_digamma fun k hk ↦
        hnat (2 * k + 1) (by push_cast; linear_combination -2 * hk)).comp (by fun_prop)
    refine (analyticAt_id.mul (h1.sub h2)).congr ?_
    filter_upwards [isOpen_forall_ne_natCast.mem_nhds hnat] with w hw
    exact (orthorecursiveMellin_eq_digamma (by simpa using hw 0)
      (fun n ↦ by simpa using hw (n + 1))).symm

private theorem meromorphicNFAt_and_order_of_pole {z₀ : ℂ} {g : ℂ → ℂ} (hg_an : AnalyticAt ℂ g z₀)
    (hg_ne : g z₀ ≠ 0) (hf0 : orthorecursiveMellin z₀ = 0)
    (hev : ∀ z ∈ Metric.ball z₀ (1 / 2), z ≠ z₀ →
      orthorecursiveMellin z = (z - z₀) ^ (-1 : ℤ) • g z) :
    MeromorphicNFAt orthorecursiveMellin z₀ ∧
      meromorphicOrderAt orthorecursiveMellin z₀ = (-1 : ℤ) := by
  have hev' : orthorecursiveMellin =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (-1 : ℤ) • g z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    rcases eq_or_ne z z₀ with rfl | hne
    · rw [hf0, sub_self, zero_zpow _ (by decide), zero_smul]
    · exact hev z hz hne
  have hnf : MeromorphicNFAt orthorecursiveMellin z₀ := Or.inr ⟨-1, g, hg_an, hg_ne, hev'⟩
  exact ⟨hnf, (meromorphicOrderAt_eq_int_iff hnf.meromorphicAt).mpr
    ⟨g, hg_an, hg_ne, hev'.filter_mono nhdsWithin_le_nhds⟩⟩

private theorem meromorphicNFAt_and_order_orthorecursiveMellin_nat_add_one (n : ℕ) :
    MeromorphicNFAt orthorecursiveMellin ((n : ℂ) + 1) ∧
      meromorphicOrderAt orthorecursiveMellin ((n : ℂ) + 1) = (-1 : ℤ) := by
  have hz₀_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hball_nat (z : ℂ) (hz : z ∈ Metric.ball ((n : ℂ) + 1) (1 / 2))
      (hz_ne : z ≠ (n : ℂ) + 1) (m : ℕ) : z ≠ (m : ℂ) := fun hzm ↦ by
    rw [Metric.mem_ball, dist_eq_norm, hzm] at hz
    have hre := (Complex.abs_re_le_norm ((m : ℂ) - ((n : ℂ) + 1))).trans_lt hz
    simp only [sub_re, add_re, natCast_re, one_re] at hre
    rw [abs_lt] at hre
    have hn1 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
    have hn2 : m < n + 2 := by exact_mod_cast (by push_cast; linarith : (m : ℝ) < ↑(n + 2))
    exact hz_ne (by rw [hzm, show m = n + 1 by omega]; push_cast; rfl)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let z₀ : ℂ := ((k + k : ℕ) : ℂ) + 1
    have hz₀_eq : z₀ = 2 * (k : ℂ) + 1 := by dsimp [z₀]; push_cast; ring
    let H : ℂ → ℂ := fun z ↦
      digamma ((1 - z) / 2 + ((k + 1 : ℕ) : ℂ)) - ∑ j ∈ Finset.range k, ((1 - z) / 2 + j)⁻¹
    let g : ℂ → ℂ := fun z ↦ z * (-2 + (z - z₀) * (digamma (-z / 2) - H z))
    have hH_an : AnalyticAt ℂ H z₀ := by
      have hd : AnalyticAt ℂ (fun z : ℂ ↦ digamma ((1 - z) / 2 + ((k + 1 : ℕ) : ℂ))) z₀ := by
        refine (analyticAt_digamma fun m hm ↦ ?_).comp (by fun_prop)
        rw [show (1 - z₀) / 2 + ((k + 1 : ℕ) : ℂ) + (m : ℂ) = ((m + 1 : ℕ) : ℂ) by
          rw [hz₀_eq]; push_cast; ring] at hm
        exact absurd hm (by exact_mod_cast Nat.succ_ne_zero m)
      have hs : AnalyticAt ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range k, ((1 - z) / 2 + j)⁻¹) z₀ := by
        refine Finset.analyticAt_fun_sum (Finset.range k) fun j hj ↦
          AnalyticAt.inv (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z) / 2 + (j : ℂ)) z₀) ?_
        rw [hz₀_eq, show (1 - (2 * (k : ℂ) + 1)) / 2 + (j : ℂ) = (j : ℂ) - (k : ℂ) by ring]
        exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_range.mp hj).ne)
      exact hd.sub hs
    have hd_neg : AnalyticAt ℂ (fun z : ℂ ↦ digamma (-z / 2)) z₀ := by
      refine (analyticAt_digamma fun m hm ↦ ?_).comp (by fun_prop)
      have h2 : ((2 * m : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by
        push_cast; rw [hz₀_eq] at hm; linear_combination 2 * hm
      exact absurd (Nat.cast_injective h2) (by omega)
    refine meromorphicNFAt_and_order_of_pole (z₀ := z₀) (g := g)
      (analyticAt_id.mul (analyticAt_const.add
        ((analyticAt_id.sub analyticAt_const).mul (hd_neg.sub hH_an))))
      (by dsimp [g]; rw [sub_self, zero_mul, add_zero]; exact mul_ne_zero hz₀_ne (by norm_num))
      (orthorecursiveMellin_nat_add_one (k + k)) fun z hz hz_ne ↦ ?_
    have hnat := hball_nat z hz hz_ne
    have hshift := digamma_apply_add_nat (s := (1 - z) / 2)
      (fun m hm ↦ hnat (2 * m + 1) (by push_cast; linear_combination -2 * hm)) (k + 1)
    rw [Finset.sum_range_succ] at hshift
    rw [orthorecursiveMellin_eq_digamma (by simpa using hnat 0)
      (fun m ↦ by simpa using hnat (m + 1)),
      show digamma ((1 - z) / 2) = H z - ((1 - z) / 2 + k)⁻¹ by
        dsimp [H]; linear_combination -hshift,
      show (1 - z) / 2 + (k : ℂ) = -(z - z₀) / 2 by rw [hz₀_eq]; ring]
    dsimp only [g]
    rw [zpow_neg_one, smul_eq_mul]; field_simp [sub_ne_zero.mpr hz_ne]; ring
  · let z₀ : ℂ := ((2 * k + 1 : ℕ) : ℂ) + 1
    have hz₀_eq : z₀ = 2 * ((k + 1 : ℕ) : ℂ) := by dsimp [z₀]; push_cast; ring
    let H : ℂ → ℂ := fun z ↦
      digamma (-z / 2 + ((k + 2 : ℕ) : ℂ)) - ∑ j ∈ Finset.range (k + 1), (-z / 2 + j)⁻¹
    let g : ℂ → ℂ := fun z ↦ z * (2 + (z - z₀) * (H z - digamma ((1 - z) / 2)))
    have hH_an : AnalyticAt ℂ H z₀ := by
      have hd : AnalyticAt ℂ (fun z : ℂ ↦ digamma (-z / 2 + ((k + 2 : ℕ) : ℂ))) z₀ := by
        refine (analyticAt_digamma fun m hm ↦ ?_).comp (by fun_prop)
        rw [show -z₀ / 2 + ((k + 2 : ℕ) : ℂ) + (m : ℂ) = ((m + 1 : ℕ) : ℂ) by
          rw [hz₀_eq]; push_cast; ring] at hm
        exact absurd hm (by exact_mod_cast Nat.succ_ne_zero m)
      have hs : AnalyticAt ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range (k + 1), (-z / 2 + j)⁻¹) z₀ := by
        refine Finset.analyticAt_fun_sum (Finset.range (k + 1)) fun j hj ↦
          AnalyticAt.inv (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ -z / 2 + (j : ℂ)) z₀) ?_
        rw [hz₀_eq,
          show -(2 * ((k + 1 : ℕ) : ℂ)) / 2 + (j : ℂ) = (j : ℂ) - ((k + 1 : ℕ) : ℂ) by ring]
        exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_range.mp hj).ne)
      exact hd.sub hs
    have hd_pos : AnalyticAt ℂ (fun z : ℂ ↦ digamma ((1 - z) / 2)) z₀ := by
      refine (analyticAt_digamma fun m hm ↦ ?_).comp (by fun_prop)
      have h2 : ((2 * m + 1 : ℕ) : ℂ) = ((2 * k + 2 : ℕ) : ℂ) := by
        push_cast; rw [hz₀_eq] at hm; push_cast at hm; linear_combination 2 * hm
      exact absurd (Nat.cast_injective h2) (by omega)
    refine meromorphicNFAt_and_order_of_pole (z₀ := z₀) (g := g)
      (analyticAt_id.mul (analyticAt_const.add
        ((analyticAt_id.sub analyticAt_const).mul (hH_an.sub hd_pos))))
      (by dsimp [g]; rw [sub_self, zero_mul, add_zero]; exact mul_ne_zero hz₀_ne (by norm_num))
      (orthorecursiveMellin_nat_add_one (2 * k + 1)) fun z hz hz_ne ↦ ?_
    have hnat := hball_nat z hz hz_ne
    have hshift := digamma_apply_add_nat (s := -z / 2)
      (fun m hm ↦ hnat (2 * m) (by push_cast; linear_combination -2 * hm)) (k + 2)
    rw [show k + 2 = (k + 1) + 1 by omega, Finset.sum_range_succ] at hshift
    rw [orthorecursiveMellin_eq_digamma (by simpa using hnat 0)
      (fun m ↦ by simpa using hnat (m + 1)),
      show digamma (-z / 2) = H z - (-z / 2 + ((k + 1 : ℕ) : ℂ))⁻¹ by
        dsimp [H]; linear_combination -hshift,
      show -z / 2 + ((k + 1 : ℕ) : ℂ) = -(z - z₀) / 2 by rw [hz₀_eq]; ring]
    dsimp only [g]
    rw [zpow_neg_one, smul_eq_mul]; field_simp [sub_ne_zero.mpr hz_ne]; ring

/-- Every positive integer `n + 1` is a simple pole (`meromorphicOrderAt = -1`) of
`orthorecursiveMellin`. -/
@[simp]
theorem meromorphicOrderAt_orthorecursiveMellin_nat_add_one (n : ℕ) :
    meromorphicOrderAt orthorecursiveMellin ((n : ℂ) + 1) = (-1 : ℤ) :=
  (meromorphicNFAt_and_order_orthorecursiveMellin_nat_add_one n).2

/-- `orthorecursiveMellin` is in Mathlib meromorphic normal form on all of `ℂ`. -/
theorem meromorphicNFOn_orthorecursiveMellin :
    MeromorphicNFOn orthorecursiveMellin Set.univ := by
  intro z _
  by_cases hz : ∃ n : ℕ, z = (n : ℂ) + 1
  · rcases hz with ⟨n, rfl⟩
    exact (meromorphicNFAt_and_order_orthorecursiveMellin_nat_add_one n).1
  · push Not at hz
    exact (analyticAt_orthorecursiveMellin hz).meromorphicNFAt

/-- Exact characterization of the domain of holomorphy of `orthorecursiveMellin`: it is analytic at
`z` if and only if `z ∉ {1, 2, 3, …}`. -/
@[simp, grind =]
theorem analyticAt_orthorecursiveMellin_iff {z : ℂ} :
    AnalyticAt ℂ orthorecursiveMellin z ↔ ∀ n : ℕ, z ≠ (n : ℂ) + 1 := by
  refine ⟨fun han n hzn ↦ ?_, analyticAt_orthorecursiveMellin⟩
  rw [hzn] at han
  have hnf := (meromorphicNFAt_and_order_orthorecursiveMellin_nat_add_one n).1
  have hord := (meromorphicNFAt_and_order_orthorecursiveMellin_nat_add_one n).2
  have hnonneg := hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mpr han
  rw [hord] at hnonneg
  exact absurd hnonneg (by decide)

end Papers.arxiv_2505_09645
