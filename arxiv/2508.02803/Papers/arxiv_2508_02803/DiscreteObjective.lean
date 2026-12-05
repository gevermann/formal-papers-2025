module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Jaech, Alan Joseph, "Further
   Improvements to the Lower Bound for an Autoconvolution Inequality", arXiv:2508.02803 (v2),
   https://arxiv.org/abs/2508.02803v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02803.StepAutoconvolution

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Quadrature Identities and Discrete Objective Functional

This module proves that for any nonnegative equally-spaced step function $f_h$ on $[-1/4, 1/4]$,
the continuous $L^1$, $L^2$, and $L^\infty$ norms of its piecewise-affine autoconvolution
$f_h * f_h$ coincide identically with the Riemann-sum, Simpson-rule, and grid-maximum formulas
of Section 2 (Equation (1)) and Appendix B (Listing 1) of Aaron Jaech and Alan Joseph,
*Further Improvements to the Lower Bound for an Autoconvolution Inequality* (`arXiv:2508.02803v2`).

## Main declarations

- `Papers.«arxiv-2508.02803».gridPoint`: the $k$-th grid point $-1/2 + k \Delta x$ on $[-1/2, 1/2]$.
- `Papers.«arxiv-2508.02803».unscaledGridValue`: unscaled vertex values
  $\tilde{y}_k = (h *_{\mathrm{disc}} h)_{k-1}$ for $1 \le k \le 2N - 1$ and $0$ at the endpoints.
- `Papers.«arxiv-2508.02803».l1DiscreteSum`, `Papers.«arxiv-2508.02803».simpsonDiscreteSum`,
  and `Papers.«arxiv-2508.02803».maxDiscreteConv`: the discrete $L^1$, Simpson $L^2$, and
  $L^\infty$ functionals.
- `Papers.«arxiv-2508.02803».discreteObjective` and
  `Papers.«arxiv-2508.02803».discreteObjectiveRat`: real and rational versions of $C(h)$.
- `Papers.«arxiv-2508.02803».eLpNorm_one_autoconvolution_stepFunc`: exact $L^1$ norm of $f_h * f_h$.
- `Papers.«arxiv-2508.02803».eLpNorm_two_sq_autoconvolution_stepFunc`: exact Simpson formula for
  $\|f_h * f_h\|_{L^2(\mathbb{R})}^2$.
- `Papers.«arxiv-2508.02803».eLpNorm_top_autoconvolution_stepFunc`: exact $L^\infty$ norm of
  $f_h * f_h$.
- `Papers.«arxiv-2508.02803».autoconvolutionRatio_stepFunc_eq_discreteObjective`: exact identity
  `autoconvolutionRatio (stepFunc h) = discreteObjective h`.

## Source correspondence

- Section 2 (`main.tex`, lines 115–123, Equation (1)) and
  Appendix B (Listing 1, lines 349–366): Simpson-rule $L^2$ quadrature, Riemann-sum
  $L^1$ norm, and grid-maximum $L^\infty$ norm.
-/

public section

open MeasureTheory Set Finset intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02803

section GridAndDiscrete

/-- The $k$-th grid point $-1/2 + k \Delta x$ on $[-1/2, 1/2]$. -/
noncomputable def gridPoint (N : ℕ) (k : ℕ) : ℝ :=
  -(1 / 2 : ℝ) + (k : ℝ) * stepWidth N

theorem gridPoint_def (N : ℕ) (k : ℕ) :
    gridPoint N k = -(1 / 2 : ℝ) + (k : ℝ) * stepWidth N := by
  unfold gridPoint
  rfl

@[simp]
theorem gridPoint_zero (N : ℕ) :
    gridPoint N 0 = -(1 / 2 : ℝ) := by
  simp [gridPoint]

theorem gridPoint_succ (N : ℕ) (k : ℕ) :
    gridPoint N (k + 1) = gridPoint N k + stepWidth N := by
  rw [gridPoint_def, gridPoint_def, Nat.cast_add, Nat.cast_one]
  ring

theorem gridPoint_two_mul {N : ℕ} (hN : 0 < N) :
    gridPoint N (2 * N) = (1 / 2 : ℝ) := by
  rw [gridPoint_def, stepWidth_def, Nat.cast_mul, Nat.cast_ofNat]
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp [hN']
  ring

theorem gridPoint_mono (N : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    gridPoint N j ≤ gridPoint N k := by
  rw [gridPoint_def, gridPoint_def]
  have hle : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  have hw : 0 ≤ stepWidth N := by
    rw [stepWidth_def]
    positivity
  nlinarith

/-- Unscaled vertex values $\tilde{y}_0 = \tilde{y}_{2N} = 0$ and
$\tilde{y}_k = (h *_{\mathrm{disc}} h)_{k-1}$ for $1 \le k \le 2N - 1$. -/
def unscaledGridValue {N : ℕ} (h : Fin N → ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ 2 * N ≤ k then 0 else discreteConv h (k - 1)

theorem unscaledGridValue_def {N : ℕ} (h : Fin N → ℝ) (k : ℕ) :
    unscaledGridValue h k = if k = 0 ∨ 2 * N ≤ k then 0 else discreteConv h (k - 1) := by
  unfold unscaledGridValue
  rfl

@[simp]
theorem unscaledGridValue_zero {N : ℕ} (h : Fin N → ℝ) :
    unscaledGridValue h 0 = 0 := by
  simp [unscaledGridValue_def]

@[simp]
theorem unscaledGridValue_two_mul {N : ℕ} (h : Fin N → ℝ) :
    unscaledGridValue h (2 * N) = 0 := by
  simp [unscaledGridValue_def]

theorem convGridValue_eq_stepWidth_mul_unscaled {N : ℕ} (h : Fin N → ℝ) (k : ℕ) :
    convGridValue h k = stepWidth N * unscaledGridValue h k := by
  rw [convGridValue_def, unscaledGridValue_def]
  split_ifs <;> ring

/-- Unscaled discrete $L^1$ sum $\sum_{k=0}^{2N-2} (h *_{\mathrm{disc}} h)_k$. -/
def l1DiscreteSum {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * N - 1), discreteConv h k

theorem l1DiscreteSum_def {N : ℕ} (h : Fin N → ℝ) :
    l1DiscreteSum h = ∑ k ∈ Finset.range (2 * N - 1), discreteConv h k := by
  unfold l1DiscreteSum
  rfl

/-- Unscaled Simpson quadratic sum
$\sum_{k=0}^{2N-1} (\tilde{y}_k^2 + \tilde{y}_k \tilde{y}_{k+1} + \tilde{y}_{k+1}^2)$. -/
def simpsonDiscreteSum {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * N),
    (unscaledGridValue h k ^ 2 +
      unscaledGridValue h k * unscaledGridValue h (k + 1) +
      unscaledGridValue h (k + 1) ^ 2)

theorem simpsonDiscreteSum_def {N : ℕ} (h : Fin N → ℝ) :
    simpsonDiscreteSum h =
      ∑ k ∈ Finset.range (2 * N),
        (unscaledGridValue h k ^ 2 +
          unscaledGridValue h k * unscaledGridValue h (k + 1) +
          unscaledGridValue h (k + 1) ^ 2) := by
  unfold simpsonDiscreteSum
  rfl

/-- Unscaled discrete $L^\infty$ peak $\max_{0 \le k < 2N - 1} (h *_{\mathrm{disc}} h)_k$. -/
def maxDiscreteConv {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  (Finset.range (2 * N - 1)).fold max 0 (discreteConv h)

theorem maxDiscreteConv_def {N : ℕ} (h : Fin N → ℝ) :
    maxDiscreteConv h = (Finset.range (2 * N - 1)).fold max 0 (discreteConv h) := by
  unfold maxDiscreteConv
  rfl

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private lemma le_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | @insert a s' ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact le_max_left _ _
    · exact le_trans (ih hi') (le_max_right _ _)

private lemma exists_eq_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hs : s.Nonempty) :
    ∃ i ∈ s, s.fold max 0 f = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s' ha ih =>
    rw [Finset.fold_insert ha]
    by_cases hs' : s'.Nonempty
    · obtain ⟨j, hj, hfold⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs'
      rw [hfold]
      rcases le_total (f a) (f j) with hle | hge
      · exact ⟨j, Finset.mem_insert_of_mem hj, max_eq_right hle⟩
      · exact ⟨a, Finset.mem_insert_self a s', max_eq_left hge⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simp only [Finset.fold_empty]
      exact ⟨a, Finset.mem_insert_self a ∅,
        max_eq_left (hf a (Finset.mem_insert_self a ∅))⟩

theorem maxDiscreteConv_nonneg {N : ℕ} (h : Fin N → ℝ) :
    0 ≤ maxDiscreteConv h :=
  fold_max_zero_nonneg _ _

theorem discreteConv_le_maxDiscreteConv {N : ℕ} (h : Fin N → ℝ) {k : ℕ}
    (hk : k < 2 * N - 1) :
    discreteConv h k ≤ maxDiscreteConv h :=
  le_fold_max_zero _ _ (Finset.mem_range.mpr hk)

theorem exists_discreteConv_eq_maxDiscreteConv {N : ℕ} (hN : 0 < N) {h : Fin N → ℝ}
    (hh : ∀ i, 0 ≤ h i) :
    ∃ k < 2 * N - 1, maxDiscreteConv h = discreteConv h k := by
  have hne : (Finset.range (2 * N - 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k, hk, heq⟩ := exists_eq_fold_max_zero _ _ (fun k _ ↦ discreteConv_nonneg hh k) hne
  exact ⟨k, Finset.mem_range.mp hk, heq⟩

/-- The discrete autoconvolution objective functional $C(h)$ of Section 2 (Equation (1))
and Appendix B (Listing 1). -/
noncomputable def discreteObjective {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ((1 / 3 : ℝ) * simpsonDiscreteSum h) / (maxDiscreteConv h * l1DiscreteSum h)

theorem discreteObjective_def {N : ℕ} (h : Fin N → ℝ) :
    discreteObjective h =
      ((1 / 3 : ℝ) * simpsonDiscreteSum h) / (maxDiscreteConv h * l1DiscreteSum h) := by
  unfold discreteObjective
  rfl

end GridAndDiscrete

section ExactQuadrature

private lemma integral_unit_affine (a b : ℝ) :
    ∫ s in (0 : ℝ)..1, ((1 - s) * a + s * b) = (a + b) / 2 := by
  have h1 : (fun s : ℝ ↦ (1 - s) * a + s * b) = (fun s : ℝ ↦ a + (b - a) * s) := by
    ext s; ring
  have hint_a : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 1 := intervalIntegrable_const
  have hint_b : IntervalIntegrable (fun s : ℝ ↦ (b - a) * s) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (b - a) * s).intervalIntegrable 0 1
  have hid : ∫ x : ℝ in (0 : ℝ)..1, x = (1 ^ (1 + 1) - 0 ^ (1 + 1)) / ((1 : ℝ) + 1) := by
    simpa using integral_pow (a := (0 : ℝ)) (b := 1) 1
  rw [h1, intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hid]
  norm_num
  ring

private lemma integral_unit_affine_sq (a b : ℝ) :
    ∫ s in (0 : ℝ)..1, ((1 - s) * a + s * b) ^ 2 = (a ^ 2 + a * b + b ^ 2) / 3 := by
  have h1 : (fun s : ℝ ↦ ((1 - s) * a + s * b) ^ 2) =
      (fun s : ℝ ↦ (a ^ 2 + 2 * a * (b - a) * s) + (b - a) ^ 2 * s ^ 2) := by
    ext s; ring
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ a ^ 2 + 2 * a * (b - a) * s) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ a ^ 2 + 2 * a * (b - a) * s).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (b - a) ^ 2 * s ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (b - a) ^ 2 * s ^ 2).intervalIntegrable 0 1
  have hint_a : IntervalIntegrable (fun _ : ℝ ↦ a ^ 2) volume 0 1 := intervalIntegrable_const
  have hint_b : IntervalIntegrable (fun s : ℝ ↦ 2 * a * (b - a) * s) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ 2 * a * (b - a) * s).intervalIntegrable 0 1
  have hid : ∫ x : ℝ in (0 : ℝ)..1, x = (1 ^ (1 + 1) - 0 ^ (1 + 1)) / ((1 : ℝ) + 1) := by
    simpa using integral_pow (a := (0 : ℝ)) (b := 1) 1
  rw [h1, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_add hint_a hint_b,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hid,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private lemma intervalIntegral_affine {u δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∫ t in u..(u + δ), ((1 - (t - u) / δ) * a + ((t - u) / δ) * b) = δ * ((a + b) / 2) := by
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun x : ℝ ↦ (1 - (x - u) / δ) * a + ((x - u) / δ) * b) hδ.ne' u (a := 0) (b := 1)
  have hlhs :
      (fun s : ℝ ↦ (1 - (δ * s + u - u) / δ) * a + ((δ * s + u - u) / δ) * b) =
      (fun s : ℝ ↦ (1 - s) * a + s * b) := by
    ext s
    have hdiv : (δ * s + u - u) / δ = s := by
      have : δ * s + u - u = δ * s := by ring
      rw [this, mul_div_cancel_left₀ _ hδ.ne']
    rw [hdiv]
  rw [hlhs, integral_unit_affine] at hcomp
  simp only [mul_zero, zero_add, mul_one, add_comm δ u, smul_eq_mul] at hcomp
  have hmul := congrArg (fun z : ℝ ↦ δ * z) hcomp
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
  exact hmul.symm

private lemma intervalIntegral_affine_sq {u δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∫ t in u..(u + δ), ((1 - (t - u) / δ) * a + ((t - u) / δ) * b) ^ 2 =
      (δ / 3) * (a ^ 2 + a * b + b ^ 2) := by
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun x : ℝ ↦ ((1 - (x - u) / δ) * a + ((x - u) / δ) * b) ^ 2) hδ.ne' u (a := 0) (b := 1)
  have hlhs :
      (fun s : ℝ ↦ ((1 - (δ * s + u - u) / δ) * a + ((δ * s + u - u) / δ) * b) ^ 2) =
      (fun s : ℝ ↦ ((1 - s) * a + s * b) ^ 2) := by
    ext s
    have hdiv : (δ * s + u - u) / δ = s := by
      have : δ * s + u - u = δ * s := by ring
      rw [this, mul_div_cancel_left₀ _ hδ.ne']
    rw [hdiv]
  rw [hlhs, integral_unit_affine_sq] at hcomp
  simp only [mul_zero, zero_add, mul_one, add_comm δ u, smul_eq_mul] at hcomp
  have hmul := congrArg (fun z : ℝ ↦ δ * z) hcomp
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
  rw [← hmul]
  ring

private lemma integral_eq_intervalIntegral_half {g : ℝ → ℝ}
    (hg_le : ∀ t ≤ -(1 / 2 : ℝ), g t = 0) (hg_ge : ∀ t ≥ (1 / 2 : ℝ), g t = 0) :
    ∫ t, g t = ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), g t := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  have hcompl : ∀ t ∉ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), g t = 0 := by
    intro t ht
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h1 | h2
    · exact hg_le t h1
    · exact hg_ge t h2.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]

private lemma intervalIntegral_grid_split {g : ℝ → ℝ} (hg_cont : Continuous g) (N m : ℕ) :
    ∫ t in (gridPoint N 0)..(gridPoint N m), g t =
      ∑ k ∈ Finset.range m, ∫ t in (gridPoint N k)..(gridPoint N (k + 1)), g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)

private lemma intervalIntegral_autoconvolution_subinterval {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ)
    {k : ℕ} (hk : k < 2 * N) :
    ∫ t in (gridPoint N k)..(gridPoint N (k + 1)), autoconvolution (stepFunc h) t =
      stepWidth N * ((convGridValue h k + convGridValue h (k + 1)) / 2) := by
  have hw : 0 < stepWidth N := stepWidth_pos hN
  rw [gridPoint_succ]
  have hcongr : Set.EqOn (autoconvolution (stepFunc h))
      (fun t ↦ (1 - (t - gridPoint N k) / stepWidth N) * convGridValue h k +
        ((t - gridPoint N k) / stepWidth N) * convGridValue h (k + 1))
      (Set.uIcc (gridPoint N k) (gridPoint N k + stepWidth N)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
    set s := (t - gridPoint N k) / stepWidth N
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hw.le
    have hs1 : s ≤ 1 := (div_le_one hw).mpr (by linarith)
    have ht_eq : t = -(1 / 2 : ℝ) + ((k : ℝ) + s) * stepWidth N := by
      have hmul : s * stepWidth N = t - gridPoint N k := div_mul_cancel₀ _ hw.ne'
      rw [gridPoint_def] at hmul
      linarith
    have hval := autoconvolution_stepFunc_on_interval hN h hk hs0 hs1
    rw [← ht_eq] at hval
    exact hval
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_affine hw]

private lemma intervalIntegral_autoconvolution_sq_subinterval {N : ℕ} (hN : 0 < N)
    (h : Fin N → ℝ) {k : ℕ} (hk : k < 2 * N) :
    ∫ t in (gridPoint N k)..(gridPoint N (k + 1)), (autoconvolution (stepFunc h) t) ^ 2 =
      (stepWidth N / 3) *
        (convGridValue h k ^ 2 + convGridValue h k * convGridValue h (k + 1) +
          convGridValue h (k + 1) ^ 2) := by
  have hw : 0 < stepWidth N := stepWidth_pos hN
  rw [gridPoint_succ]
  have hcongr : Set.EqOn (fun t ↦ (autoconvolution (stepFunc h) t) ^ 2)
      (fun t ↦ ((1 - (t - gridPoint N k) / stepWidth N) * convGridValue h k +
        ((t - gridPoint N k) / stepWidth N) * convGridValue h (k + 1)) ^ 2)
      (Set.uIcc (gridPoint N k) (gridPoint N k + stepWidth N)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
    set s := (t - gridPoint N k) / stepWidth N
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hw.le
    have hs1 : s ≤ 1 := (div_le_one hw).mpr (by linarith)
    have ht_eq : t = -(1 / 2 : ℝ) + ((k : ℝ) + s) * stepWidth N := by
      have hmul : s * stepWidth N = t - gridPoint N k := div_mul_cancel₀ _ hw.ne'
      rw [gridPoint_def] at hmul
      linarith
    have hval := autoconvolution_stepFunc_on_interval hN h hk hs0 hs1
    rw [← ht_eq] at hval
    dsimp only
    rw [hval]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_affine_sq hw]

private lemma sum_avg_gridValues {N : ℕ} (h : Fin N → ℝ) :
    ∑ k ∈ Finset.range (2 * N), ((convGridValue h k + convGridValue h (k + 1)) / 2) =
      stepWidth N * l1DiscreteSum h := by
  have hsplit :
      ∑ k ∈ Finset.range (2 * N), ((convGridValue h k + convGridValue h (k + 1)) / 2) =
      ((∑ k ∈ Finset.range (2 * N), convGridValue h k) +
        (∑ k ∈ Finset.range (2 * N), convGridValue h (k + 1))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have hshift :
      ∑ k ∈ Finset.range (2 * N), convGridValue h k =
      ∑ k ∈ Finset.range (2 * N), convGridValue h (k + 1) := by
    cases h2N : 2 * N with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ, convGridValue_zero, ← h2N,
        convGridValue_two_mul]
  rw [hsplit, ← hshift, add_self_div_two]
  cases h2N : 2 * N with
  | zero =>
    have hN0 : N = 0 := by omega
    subst hN0
    simp [l1DiscreteSum_def]
  | succ m =>
    rw [Finset.sum_range_succ', convGridValue_zero, add_zero, l1DiscreteSum_def]
    have hm : m = 2 * N - 1 := by omega
    rw [hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < 2 * N := by
      rw [Finset.mem_range] at hk
      omega
    exact convGridValue_succ_eq h hk'

/-- Exact $L^1$ norm of `autoconvolution (stepFunc h)` for `0 < N` and `0 ≤ h`. -/
theorem eLpNorm_one_autoconvolution_stepFunc {N : ℕ} (hN : 0 < N) {h : Fin N → ℝ}
    (hh : ∀ i, 0 ≤ h i) :
    (eLpNorm (autoconvolution (stepFunc h)) 1 volume).toReal =
      stepWidth N ^ 2 * l1DiscreteSum h := by
  have hcont := continuous_autoconvolution_stepFunc hN h
  have hnonneg := autoconvolution_stepFunc_nonneg hN hh
  have h1_eq : (eLpNorm (autoconvolution (stepFunc h)) 1 volume).toReal =
      ∫ t, autoconvolution (stepFunc h) t := by
    rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hcont.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg t)]
  rw [h1_eq, integral_eq_intervalIntegral_half
    (fun t ht ↦ autoconvolution_stepFunc_eq_zero_of_le hN h ht)
    (fun t ht ↦ autoconvolution_stepFunc_eq_zero_of_ge hN h ht),
    ← gridPoint_zero N, ← gridPoint_two_mul hN, intervalIntegral_grid_split hcont N (2 * N)]
  have hsum :
      ∑ k ∈ Finset.range (2 * N),
        ∫ t in (gridPoint N k)..(gridPoint N (k + 1)), autoconvolution (stepFunc h) t =
      ∑ k ∈ Finset.range (2 * N),
        stepWidth N * ((convGridValue h k + convGridValue h (k + 1)) / 2) :=
    Finset.sum_congr rfl fun k hk ↦
      intervalIntegral_autoconvolution_subinterval hN h (Finset.mem_range.mp hk)
  rw [hsum, ← Finset.mul_sum, sum_avg_gridValues, sq, mul_assoc]

/-- Exact Simpson-rule formula for $\|f_h * f_h\|_{L^2(\mathbb{R})}^2$ (Equation (1),
Listing 1). -/
theorem eLpNorm_two_sq_autoconvolution_stepFunc {N : ℕ} (hN : 0 < N) {h : Fin N → ℝ}
    (hh : ∀ i, 0 ≤ h i) :
    (eLpNorm (autoconvolution (stepFunc h)) 2 volume).toReal ^ 2 =
      (stepWidth N ^ 3 / 3) * simpsonDiscreteSum h := by
  have hcont := continuous_autoconvolution_stepFunc hN h
  have hnonneg := autoconvolution_stepFunc_nonneg hN hh
  have hsq_cont : Continuous (fun t ↦ (autoconvolution (stepFunc h) t) ^ 2) := hcont.pow 2
  have h2_enorm : eLpNorm (autoconvolution (stepFunc h)) 2 volume ^ 2 =
      ∫⁻ t, ‖autoconvolution (stepFunc h) t‖ₑ ^ (2 : ℝ) ∂volume := by
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.coe_ne_top hcont.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2_eq : (eLpNorm (autoconvolution (stepFunc h)) 2 volume).toReal ^ 2 =
      ∫ t, (autoconvolution (stepFunc h) t) ^ 2 := by
    rw [← ENNReal.toReal_pow, h2_enorm, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_cont.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.rpow_two, sq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg t),
      ← ENNReal.ofReal_mul (hnonneg t), ← sq]
  rw [h2_eq, integral_eq_intervalIntegral_half
    (fun t ht ↦ by rw [autoconvolution_stepFunc_eq_zero_of_le hN h ht]; norm_num)
    (fun t ht ↦ by rw [autoconvolution_stepFunc_eq_zero_of_ge hN h ht]; norm_num),
    ← gridPoint_zero N, ← gridPoint_two_mul hN,
    intervalIntegral_grid_split hsq_cont N (2 * N)]
  have hsum :
      ∑ k ∈ Finset.range (2 * N),
        ∫ t in (gridPoint N k)..(gridPoint N (k + 1)), (autoconvolution (stepFunc h) t) ^ 2 =
      ∑ k ∈ Finset.range (2 * N),
        (stepWidth N / 3) *
          (convGridValue h k ^ 2 + convGridValue h k * convGridValue h (k + 1) +
            convGridValue h (k + 1) ^ 2) :=
    Finset.sum_congr rfl fun k hk ↦
      intervalIntegral_autoconvolution_sq_subinterval hN h (Finset.mem_range.mp hk)
  rw [hsum, simpsonDiscreteSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [convGridValue_eq_stepWidth_mul_unscaled, convGridValue_eq_stepWidth_mul_unscaled]
  ring

private lemma convGridValue_le_stepWidth_mul_max {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ) (k : ℕ) :
    convGridValue h k ≤ stepWidth N * maxDiscreteConv h := by
  have hw : 0 < stepWidth N := stepWidth_pos hN
  rw [convGridValue_def]
  split_ifs with hcond
  · exact mul_nonneg hw.le (maxDiscreteConv_nonneg h)
  · have hk : k - 1 < 2 * N - 1 := by omega
    exact mul_le_mul_of_nonneg_left (discreteConv_le_maxDiscreteConv h hk) hw.le

private lemma autoconvolution_stepFunc_le_max {N : ℕ} (hN : 0 < N) {h : Fin N → ℝ}
    (t : ℝ) :
    autoconvolution (stepFunc h) t ≤ stepWidth N * maxDiscreteConv h := by
  have hw : 0 < stepWidth N := stepWidth_pos hN
  set M := stepWidth N * maxDiscreteConv h
  have hM0 : 0 ≤ M := mul_nonneg hw.le (maxDiscreteConv_nonneg h)
  by_cases hlt : t ≤ -(1 / 2 : ℝ)
  · rw [autoconvolution_stepFunc_eq_zero_of_le hN h hlt]
    exact hM0
  · push Not at hlt
    by_cases hge : (1 / 2 : ℝ) ≤ t
    · rw [autoconvolution_stepFunc_eq_zero_of_ge hN h hge]
      exact hM0
    · push Not at hge
      set x := (t + 1 / 2) / stepWidth N
      have hx0 : 0 ≤ x := div_nonneg (by linarith) hw.le
      have hx_lt : x < ((2 * N : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hw, Nat.cast_mul, Nat.cast_ofNat, stepWidth_def]
        have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
        have h2N : 2 * (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 := by field_simp [hN']
        linarith
      set k := Nat.floor x
      have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hk_lt_real : (k : ℝ) < ((2 * N : ℕ) : ℝ) := lt_of_le_of_lt hk_le hx_lt
      have hk : k < 2 * N := Nat.cast_lt.mp hk_lt_real
      set s := x - (k : ℝ)
      have hs0 : 0 ≤ s := sub_nonneg.mpr hk_le
      have hs1 : s ≤ 1 := by
        have hlt1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
        linarith
      have ht_eq : t = -(1 / 2 : ℝ) + ((k : ℝ) + s) * stepWidth N := by
        have hks : (k : ℝ) + s = x := by ring
        have hxmul : x * stepWidth N = t + 1 / 2 := div_mul_cancel₀ _ hw.ne'
        rw [hks, hxmul]
        ring
      rw [ht_eq, autoconvolution_stepFunc_on_interval hN h hk hs0 hs1]
      have hy1 : convGridValue h k ≤ M := convGridValue_le_stepWidth_mul_max hN h k
      have hy2 : convGridValue h (k + 1) ≤ M := convGridValue_le_stepWidth_mul_max hN h (k + 1)
      nlinarith

/-- Exact $L^\infty$ norm of `autoconvolution (stepFunc h)` (Equation (1), Listing 1). -/
theorem eLpNorm_top_autoconvolution_stepFunc {N : ℕ} (hN : 0 < N) {h : Fin N → ℝ}
    (hh : ∀ i, 0 ≤ h i) :
    (eLpNorm (autoconvolution (stepFunc h)) ⊤ volume).toReal =
      stepWidth N * maxDiscreteConv h := by
  have hcont := continuous_autoconvolution_stepFunc hN h
  have hnonneg := autoconvolution_stepFunc_nonneg hN hh
  have hw : 0 < stepWidth N := stepWidth_pos hN
  set M := stepWidth N * maxDiscreteConv h
  have hM0 : 0 ≤ M := mul_nonneg hw.le (maxDiscreteConv_nonneg h)
  have hle : eLpNorm (autoconvolution (stepFunc h)) ⊤ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg t)]
    exact ENNReal.ofReal_le_ofReal (autoconvolution_stepFunc_le_max hN t)
  have hle_real : (eLpNorm (autoconvolution (stepFunc h)) ⊤ volume).toReal ≤ M := by
    have h := (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) ENNReal.ofReal_ne_top).mpr hle
    rwa [ENNReal.toReal_ofReal hM0] at h
  refine le_antisymm hle_real ?_
  by_cases hM_zero : M = 0
  · rw [hM_zero]
    exact ENNReal.toReal_nonneg
  · have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_zero)
    obtain ⟨k, hk, hmax⟩ := exists_discreteConv_eq_maxDiscreteConv hN hh
    have hk2N : k < 2 * N := by omega
    set t₀ := -(1 / 2 : ℝ) + ((k : ℝ) + 1) * stepWidth N
    have ht₀ : autoconvolution (stepFunc h) t₀ = M := by
      have h1 := autoconvolution_stepFunc_on_interval hN h hk2N zero_le_one le_rfl
      simp only [sub_self, zero_mul, one_mul, zero_add] at h1
      rw [show t₀ = -(1 / 2 : ℝ) + ((k : ℝ) + 1) * stepWidth N from rfl, h1,
        convGridValue_succ_eq h hk2N, ← hmax]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hopen : IsOpen {t : ℝ | M - ε < autoconvolution (stepFunc h) t} :=
      isOpen_lt continuous_const hcont
    have hmem : t₀ ∈ {t : ℝ | M - ε < autoconvolution (stepFunc h) t} := by
      simp only [Set.mem_ofPred_eq, ht₀]
      linarith
    have hvol_pos : 0 < volume {t : ℝ | M - ε < autoconvolution (stepFunc h) t} :=
      hopen.measure_pos volume ⟨t₀, hmem⟩
    by_contra hnot
    push Not at hnot
    have hle_eps : (eLpNorm (autoconvolution (stepFunc h)) ⊤ volume).toReal ≤ M - ε := by
      linarith
    have hae : ∀ᵐ t ∂volume, autoconvolution (stepFunc h) t ≤ M - ε := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup (autoconvolution (stepFunc h)) volume] with t ht
      rw [← eLpNorm_exponent_top hcont.aestronglyMeasurable] at ht
      have ht' := (ENNReal.toReal_le_toReal eNorm_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).mpr ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg t),
        ENNReal.toReal_ofReal (hnonneg t)] at ht'
      linarith
    have hnull : volume {t : ℝ | M - ε < autoconvolution (stepFunc h) t} = 0 := by
      rw [ae_iff] at hae
      simpa only [not_le] using hae
    exact hvol_pos.ne' hnull

/-- Exact equality between the continuous autoconvolution ratio of `stepFunc h` and the
discrete objective `discreteObjective h` (Equation (1), Listing 1). -/
theorem autoconvolutionRatio_stepFunc_eq_discreteObjective {N : ℕ} (hN : 0 < N)
    {h : Fin N → ℝ} (hh : ∀ i, 0 ≤ h i) :
    autoconvolutionRatio (stepFunc h) = discreteObjective h := by
  have hw : 0 < stepWidth N := stepWidth_pos hN
  have hw3 : stepWidth N ^ 3 ≠ 0 := pow_ne_zero 3 hw.ne'
  rw [autoconvolutionRatio_def, l2ToL1LInfRatio_def,
    eLpNorm_two_sq_autoconvolution_stepFunc hN hh,
    eLpNorm_top_autoconvolution_stepFunc hN hh,
    eLpNorm_one_autoconvolution_stepFunc hN hh,
    discreteObjective_def]
  have hnum : (stepWidth N ^ 3 / 3) * simpsonDiscreteSum h =
      stepWidth N ^ 3 * ((1 / 3 : ℝ) * simpsonDiscreteSum h) := by ring
  have hden : (stepWidth N * maxDiscreteConv h) * (stepWidth N ^ 2 * l1DiscreteSum h) =
      stepWidth N ^ 3 * (maxDiscreteConv h * l1DiscreteSum h) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hw3]

end ExactQuadrature

section RationalBridge

/-- Rational discrete autoconvolution $(h *_{\mathrm{disc}} h)_k$ for $h \in \mathbb{Q}^N$. -/
def discreteConvRat {N : ℕ} (h : Fin N → ℚ) (k : ℕ) : ℚ :=
  ∑ i : Fin N, ∑ j : Fin N, if i.1 + j.1 = k then h i * h j else 0

theorem discreteConvRat_def {N : ℕ} (h : Fin N → ℚ) (k : ℕ) :
    discreteConvRat h k = ∑ i : Fin N, ∑ j : Fin N, if i.1 + j.1 = k then h i * h j else 0 := by
  unfold discreteConvRat
  rfl

/-- Rational unscaled grid vertex values on $[-1/2, 1/2]$. -/
def unscaledGridValueRat {N : ℕ} (h : Fin N → ℚ) (k : ℕ) : ℚ :=
  if k = 0 ∨ 2 * N ≤ k then 0 else discreteConvRat h (k - 1)

theorem unscaledGridValueRat_def {N : ℕ} (h : Fin N → ℚ) (k : ℕ) :
    unscaledGridValueRat h k = if k = 0 ∨ 2 * N ≤ k then 0 else discreteConvRat h (k - 1) := by
  unfold unscaledGridValueRat
  rfl

/-- Rational discrete $L^1$ sum. -/
def l1DiscreteSumRat {N : ℕ} (h : Fin N → ℚ) : ℚ :=
  ∑ k ∈ Finset.range (2 * N - 1), discreteConvRat h k

theorem l1DiscreteSumRat_def {N : ℕ} (h : Fin N → ℚ) :
    l1DiscreteSumRat h = ∑ k ∈ Finset.range (2 * N - 1), discreteConvRat h k := by
  unfold l1DiscreteSumRat
  rfl

/-- Rational Simpson quadratic sum. -/
def simpsonDiscreteSumRat {N : ℕ} (h : Fin N → ℚ) : ℚ :=
  ∑ k ∈ Finset.range (2 * N),
    (unscaledGridValueRat h k ^ 2 +
      unscaledGridValueRat h k * unscaledGridValueRat h (k + 1) +
      unscaledGridValueRat h (k + 1) ^ 2)

theorem simpsonDiscreteSumRat_def {N : ℕ} (h : Fin N → ℚ) :
    simpsonDiscreteSumRat h =
      ∑ k ∈ Finset.range (2 * N),
        (unscaledGridValueRat h k ^ 2 +
          unscaledGridValueRat h k * unscaledGridValueRat h (k + 1) +
          unscaledGridValueRat h (k + 1) ^ 2) := by
  unfold simpsonDiscreteSumRat
  rfl

/-- Rational discrete $L^\infty$ peak. -/
def maxDiscreteConvRat {N : ℕ} (h : Fin N → ℚ) : ℚ :=
  (Finset.range (2 * N - 1)).fold max 0 (discreteConvRat h)

theorem maxDiscreteConvRat_def {N : ℕ} (h : Fin N → ℚ) :
    maxDiscreteConvRat h = (Finset.range (2 * N - 1)).fold max 0 (discreteConvRat h) := by
  unfold maxDiscreteConvRat
  rfl

/-- Rational discrete objective functional $C(h) \in \mathbb{Q}$ for $h \in \mathbb{Q}^N$. -/
def discreteObjectiveRat {N : ℕ} (h : Fin N → ℚ) : ℚ :=
  ((1 / 3 : ℚ) * simpsonDiscreteSumRat h) / (maxDiscreteConvRat h * l1DiscreteSumRat h)

theorem discreteObjectiveRat_def {N : ℕ} (h : Fin N → ℚ) :
    discreteObjectiveRat h =
      ((1 / 3 : ℚ) * simpsonDiscreteSumRat h) / (maxDiscreteConvRat h * l1DiscreteSumRat h) := by
  unfold discreteObjectiveRat
  rfl

theorem discreteConvRat_cast {N : ℕ} (h : Fin N → ℚ) (k : ℕ) :
    (discreteConvRat h k : ℝ) = discreteConv (fun i ↦ (h i : ℝ)) k := by
  rw [discreteConvRat, discreteConv_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem unscaledGridValueRat_cast {N : ℕ} (h : Fin N → ℚ) (k : ℕ) :
    (unscaledGridValueRat h k : ℝ) = unscaledGridValue (fun i ↦ (h i : ℝ)) k := by
  unfold unscaledGridValueRat unscaledGridValue
  split_ifs <;> simp [discreteConvRat_cast]

theorem l1DiscreteSumRat_cast {N : ℕ} (h : Fin N → ℚ) :
    (l1DiscreteSumRat h : ℝ) = l1DiscreteSum (fun i ↦ (h i : ℝ)) := by
  unfold l1DiscreteSumRat l1DiscreteSum
  push_cast
  exact Finset.sum_congr rfl fun k _ ↦ discreteConvRat_cast h k

theorem simpsonDiscreteSumRat_cast {N : ℕ} (h : Fin N → ℚ) :
    (simpsonDiscreteSumRat h : ℝ) = simpsonDiscreteSum (fun i ↦ (h i : ℝ)) := by
  unfold simpsonDiscreteSumRat simpsonDiscreteSum
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [unscaledGridValueRat_cast]

theorem maxDiscreteConvRat_cast {N : ℕ} (h : Fin N → ℚ) :
    (maxDiscreteConvRat h : ℝ) = maxDiscreteConv (fun i ↦ (h i : ℝ)) := by
  unfold maxDiscreteConvRat maxDiscreteConv
  induction (Finset.range (2 * N - 1)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.fold_insert ha, Rat.cast_max, discreteConvRat_cast, ih]

theorem discreteObjectiveRat_cast {N : ℕ} (h : Fin N → ℚ) :
    (discreteObjectiveRat h : ℝ) = discreteObjective (fun i ↦ (h i : ℝ)) := by
  unfold discreteObjectiveRat discreteObjective
  push_cast
  rw [simpsonDiscreteSumRat_cast, maxDiscreteConvRat_cast, l1DiscreteSumRat_cast]

end RationalBridge

end Papers.arxiv_2508_02803
