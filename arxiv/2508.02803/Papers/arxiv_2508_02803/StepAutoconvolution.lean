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

public import Papers.arxiv_2508_02803.Inequality

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Piecewise-Affine Autoconvolution of Equally-Spaced Step Functions

This module formalizes equally-spaced step functions $f_h$ supported on $[-1/4, 1/4]$ and
proves that their autoconvolution $f_h * f_h$ is continuous, supported on $[-1/2, 1/2]$,
and piecewise affine on the $2N$ subintervals of width $\Delta x = 1 / (2N)$ with vertex
values determined by the discrete autoconvolution of $h \in \mathbb{R}^N$.

## Main declarations

- `Papers.«arxiv-2508.02803».stepWidth`: subinterval width $\Delta x = 1 / (2N)$.
- `Papers.«arxiv-2508.02803».stepLeft` and `Papers.«arxiv-2508.02803».stepInterval`:
  the $N$ half-open subintervals partitioning $[-1/4, 1/4)$.
- `Papers.«arxiv-2508.02803».stepFunc`: the step function $f_h$ with heights $h \in \mathbb{R}^N$.
- `Papers.«arxiv-2508.02803».tentKernel`: the triangular tent kernel
  $\max(0, \delta - |t - (c + \delta)|)$ arising from convolving two intervals of length $\delta$.
- `Papers.«arxiv-2508.02803».discreteConv` and `Papers.«arxiv-2508.02803».convGridValue`:
  discrete autoconvolution coefficients and grid vertex values $y_0, \dots, y_{2N}$ on
  $[-1/2, 1/2]$.
- `Papers.«arxiv-2508.02803».convolution_indicator_Ico`: exact tent formula for
  $\mathbf{1}_{[a, a+\delta)} * \mathbf{1}_{[b, b+\delta)}$.
- `Papers.«arxiv-2508.02803».autoconvolution_stepFunc_on_interval`: piecewise-affine formula
  $(f_h * f_h)(-\tfrac{1}{2} + (k + s)\Delta x) = (1 - s) y_k + s y_{k+1}$ for $s \in [0, 1]$.
- `Papers.«arxiv-2508.02803».continuous_autoconvolution_stepFunc`: continuity of $f_h * f_h$.

## Source correspondence

- Section 2 (`main.tex`, lines 114–123) and Appendix B
  (Listing 1, lines 349–366): step-function representation on $[-1/4, 1/4]$ and
  piecewise-linear convolution on $[-1/2, 1/2]$.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02803

section StepDefinitions

/-- Width $\Delta x = 1 / (2N)$ of each subinterval in an $N$-interval partition of
$[-1/4, 1/4]$. -/
noncomputable def stepWidth (N : ℕ) : ℝ :=
  1 / (2 * (N : ℝ))

theorem stepWidth_def (N : ℕ) :
    stepWidth N = 1 / (2 * (N : ℝ)) := by
  unfold stepWidth
  rfl

theorem stepWidth_pos {N : ℕ} (hN : 0 < N) :
    0 < stepWidth N := by
  rw [stepWidth_def]
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- Left endpoint $-1/4 + i \cdot \Delta x$ of the $i$-th subinterval. -/
noncomputable def stepLeft (N : ℕ) (i : ℕ) : ℝ :=
  -(1 / 4 : ℝ) + (i : ℝ) * stepWidth N

theorem stepLeft_def (N : ℕ) (i : ℕ) :
    stepLeft N i = -(1 / 4 : ℝ) + (i : ℝ) * stepWidth N := by
  unfold stepLeft
  rfl

@[simp]
theorem stepLeft_zero (N : ℕ) :
    stepLeft N 0 = -(1 / 4 : ℝ) := by
  simp [stepLeft]

theorem stepLeft_succ (N : ℕ) (i : ℕ) :
    stepLeft N (i + 1) = stepLeft N i + stepWidth N := by
  rw [stepLeft_def, stepLeft_def, Nat.cast_add, Nat.cast_one]
  ring

theorem stepLeft_self {N : ℕ} (hN : 0 < N) :
    stepLeft N N = (1 / 4 : ℝ) := by
  rw [stepLeft_def, stepWidth_def]
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp [hN']
  ring

/-- The $i$-th half-open subinterval $[-1/4 + i \Delta x, -1/4 + (i+1) \Delta x)$. -/
noncomputable def stepInterval (N : ℕ) (i : ℕ) : Set ℝ :=
  Set.Ico (stepLeft N i) (stepLeft N (i + 1))

theorem stepInterval_def (N : ℕ) (i : ℕ) :
    stepInterval N i = Set.Ico (stepLeft N i) (stepLeft N (i + 1)) := by
  unfold stepInterval
  rfl

theorem measurableSet_stepInterval (N : ℕ) (i : ℕ) :
    MeasurableSet (stepInterval N i) := by
  rw [stepInterval_def]
  exact measurableSet_Ico

/-- The equally-spaced step function $f_h$ on $[-1/4, 1/4]$ with heights $h \in \mathbb{R}^N$. -/
noncomputable def stepFunc {N : ℕ} (h : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, (stepInterval N i.1).indicator (fun _ ↦ h i) x

theorem stepFunc_def {N : ℕ} (h : Fin N → ℝ) (x : ℝ) :
    stepFunc h x = ∑ i : Fin N, (stepInterval N i.1).indicator (fun _ ↦ h i) x := by
  unfold stepFunc
  rfl

theorem stepFunc_nonneg {N : ℕ} {h : Fin N → ℝ} (hh : ∀ i, 0 ≤ h i) (x : ℝ) :
    0 ≤ stepFunc h x := by
  rw [stepFunc_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact Set.indicator_nonneg (fun _ _ ↦ hh i) x

theorem stepFunc_eq_zero_of_lt {N : ℕ} (h : Fin N → ℝ) {x : ℝ} (hx : x < -(1 / 4 : ℝ)) :
    stepFunc h x = 0 := by
  rw [stepFunc_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : x ∉ stepInterval N i.1 := by
    rw [stepInterval_def, Set.mem_Ico, not_and_or]
    left
    have hi : -(1 / 4 : ℝ) ≤ stepLeft N i.1 := by
      rw [stepLeft_def]
      have h0 : 0 ≤ (i.1 : ℝ) * stepWidth N := by
        rw [stepWidth_def]
        positivity
      linarith
    linarith
  exact Set.indicator_of_notMem hnot _

theorem stepFunc_eq_zero_of_ge {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ) {x : ℝ}
    (hx : (1 / 4 : ℝ) ≤ x) :
    stepFunc h x = 0 := by
  rw [stepFunc_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : x ∉ stepInterval N i.1 := by
    rw [stepInterval_def, Set.mem_Ico, not_and_or]
    right
    have hi : stepLeft N (i.1 + 1) ≤ (1 / 4 : ℝ) := by
      rw [← stepLeft_self hN, stepLeft_def, stepLeft_def]
      have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr i.2
      have hw : 0 ≤ stepWidth N := (stepWidth_pos hN).le
      nlinarith
    linarith
  exact Set.indicator_of_notMem hnot _

theorem measurable_stepFunc {N : ℕ} (h : Fin N → ℝ) :
    Measurable (stepFunc h) := by
  have heq : stepFunc h = fun x ↦ ∑ i : Fin N, (stepInterval N i.1).indicator (fun _ ↦ h i) x := by
    ext x; exact stepFunc_def h x
  rw [heq]
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · simp
  · intro i s hi ih
    simp only [Finset.sum_insert hi]
    exact (measurable_const.indicator (measurableSet_stepInterval N i.1)).add ih

theorem integrable_stepFunc {N : ℕ} (h : Fin N → ℝ) :
    Integrable (stepFunc h) volume := by
  have heq : stepFunc h = fun x ↦ ∑ i : Fin N, (stepInterval N i.1).indicator (fun _ ↦ h i) x := by
    ext x; exact stepFunc_def h x
  rw [heq]
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · simp
  · intro i s hi ih
    simp only [Finset.sum_insert hi]
    have hterm : Integrable ((stepInterval N i.1).indicator (fun _ ↦ h i)) volume := by
      refine (integrableOn_const (hs := ?_)).integrable_indicator (measurableSet_stepInterval N i.1)
      rw [stepInterval_def, Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    exact hterm.add ih

theorem memLp_stepFunc {N : ℕ} (h : Fin N → ℝ) (p : ℝ≥0∞) :
    MemLp (stepFunc h) p volume := by
  have heq : stepFunc h = fun x ↦ ∑ i : Fin N, (stepInterval N i.1).indicator (fun _ ↦ h i) x := by
    ext x; exact stepFunc_def h x
  rw [heq]
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · simp
  · intro i s hi ih
    simp only [Finset.sum_insert hi]
    have hterm : MemLp ((stepInterval N i.1).indicator (fun _ ↦ h i)) p volume := by
      refine memLp_indicator_const p (measurableSet_stepInterval N i.1).nullMeasurableSet (h i)
        (Or.inr ?_)
      rw [stepInterval_def, Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    exact hterm.add ih

end StepDefinitions

section TentKernel

/-- The triangular tent kernel $\max(0, \delta - |t - (c + \delta)|)$ supported on
$[c, c + 2\delta]$. -/
def tentKernel (c δ t : ℝ) : ℝ :=
  max 0 (δ - |t - (c + δ)|)

theorem tentKernel_def (c δ t : ℝ) :
    tentKernel c δ t = max 0 (δ - |t - (c + δ)|) := by
  unfold tentKernel
  rfl

theorem tentKernel_nonneg (c δ t : ℝ) :
    0 ≤ tentKernel c δ t :=
  le_max_left 0 _

theorem continuous_tentKernel (c δ : ℝ) :
    Continuous (tentKernel c δ) := by
  have heq : tentKernel c δ = fun t ↦ max 0 (δ - |t - (c + δ)|) := by
    ext t; exact tentKernel_def c δ t
  rw [heq]
  fun_prop

theorem tentKernel_eq_zero_of_le {c δ t : ℝ} (ht : t ≤ c) :
    tentKernel c δ t = 0 := by
  rw [tentKernel_def, max_eq_left_iff, sub_nonpos]
  rcases abs_cases (t - (c + δ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

theorem tentKernel_eq_zero_of_ge {c δ t : ℝ} (ht : c + 2 * δ ≤ t) :
    tentKernel c δ t = 0 := by
  rw [tentKernel_def, max_eq_left_iff, sub_nonpos]
  rcases abs_cases (t - (c + δ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

theorem tentKernel_rising {c δ t : ℝ} (h1 : c ≤ t) (h2 : t ≤ c + δ) :
    tentKernel c δ t = t - c := by
  rw [tentKernel_def, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

theorem tentKernel_falling {c δ t : ℝ} (h1 : c + δ ≤ t) (h2 : t ≤ c + 2 * δ) :
    tentKernel c δ t = c + 2 * δ - t := by
  rw [tentKernel_def, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  ring

/-- The Lebesgue convolution of two half-open intervals $[a, a+\delta)$ and $[b, b+\delta)$
of equal length $\delta > 0$ is the tent kernel $\max(0, \delta - |t - (a + b + \delta)|)$. -/
theorem convolution_indicator_Ico {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    MeasureTheory.convolution ((Set.Ico a (a + δ)).indicator (fun _ ↦ (1 : ℝ)))
      ((Set.Ico b (b + δ)).indicator (fun _ ↦ (1 : ℝ)))
      (ContinuousLinearMap.mul ℝ ℝ) volume t =
      tentKernel (a + b) δ t := by
  rw [MeasureTheory.convolution_def]
  have hint_eq :
      (fun x ↦ (ContinuousLinearMap.mul ℝ ℝ)
        ((Set.Ico a (a + δ)).indicator (fun _ ↦ (1 : ℝ)) x)
        ((Set.Ico b (b + δ)).indicator (fun _ ↦ (1 : ℝ)) (t - x))) =
      (Set.Ico a (a + δ) ∩ {x | t - x ∈ Set.Ico b (b + δ)}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx1 : x ∈ Set.Ico a (a + δ) <;> by_cases hx2 : t - x ∈ Set.Ico b (b + δ) <;>
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.indicator_apply, hx1, hx2,
        and_self, and_true, and_false, ↓reduceIte, ContinuousLinearMap.mul_apply',
        mul_one, mul_zero]
  have hmeas : MeasurableSet (Set.Ico a (a + δ) ∩ {x | t - x ∈ Set.Ico b (b + δ)}) :=
    measurableSet_Ico.inter (measurableSet_Ico.preimage (measurable_const.sub measurable_id))
  rw [hint_eq, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  set u := max a (t - b - δ)
  set v := min (a + δ) (t - b)
  have hae : (Set.Ico a (a + δ) ∩ {x | t - x ∈ Set.Ico b (b + δ)} : Set ℝ) =ᵐ[volume]
      Set.Ioo u v := by
    have hsub1 : (Set.Ico a (a + δ) ∩ {x | t - x ∈ Set.Ico b (b + δ)} : Set ℝ) \ Set.Ioo u v ⊆
        {a, t - b} := by
      intro x ⟨⟨hx1, hx2⟩, hnot⟩
      simp only [Set.mem_Ico, Set.mem_ofPred_eq] at hx1 hx2
      simp only [Set.mem_Ioo, not_and_or, not_lt, u, v, max_lt_iff, lt_min_iff] at hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hnot with (hle | hle) | (hge | hge)
      · left; linarith
      · exfalso; linarith
      · exfalso; linarith
      · right; linarith
    have hsub2 : Set.Ioo u v \ (Set.Ico a (a + δ) ∩ {x | t - x ∈ Set.Ico b (b + δ)}) = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, u, v, max_lt_iff, lt_min_iff]
      intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ hcontra
      exact hcontra ⟨h1.le, h3⟩ (by linarith) (by linarith)
    rw [ae_eq_set]
    refine ⟨measure_mono_null hsub1 ((Set.toFinite {a, t - b}).measure_zero volume), ?_⟩
    rw [hsub2, measure_empty]
  rw [measureReal_congr hae, Measure.real, Real.volume_Ioo]
  have hv_u : (ENNReal.ofReal (v - u)).toReal = max 0 (v - u) := by
    by_cases hle : v - u ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]
    · push Not at hle
      rw [ENNReal.toReal_ofReal hle.le, max_eq_right hle.le]
  rw [hv_u]
  by_cases ht1 : t ≤ a + b
  · have hu : u = a := max_eq_left (by linarith)
    have hv : v = t - b := min_eq_right (by linarith)
    rw [hu, hv, max_eq_left (by linarith), tentKernel_eq_zero_of_le ht1]
  · push Not at ht1
    by_cases ht2 : t ≤ a + b + δ
    · have hu : u = a := max_eq_left (by linarith)
      have hv : v = t - b := min_eq_right (by linarith)
      rw [hu, hv, max_eq_right (by linarith), tentKernel_rising ht1.le ht2]
      ring
    · push Not at ht2
      by_cases ht3 : t ≤ a + b + 2 * δ
      · have hu : u = t - b - δ := max_eq_right (by linarith)
        have hv : v = a + δ := min_eq_left (by linarith)
        rw [hu, hv, max_eq_right (by linarith), tentKernel_falling ht2.le ht3]
        ring
      · push Not at ht3
        have hu : u = t - b - δ := max_eq_right (by linarith)
        have hv : v = a + δ := min_eq_left (by linarith)
        rw [hu, hv, max_eq_left (by linarith), tentKernel_eq_zero_of_ge ht3.le]

end TentKernel

section PiecewiseAffine

/-- Discrete autoconvolution $(h *_{\mathrm{disc}} h)_k = \sum_{i + j = k} h_i h_j$ for
$h \in \mathbb{R}^N$. -/
def discreteConv {N : ℕ} (h : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i.1 + j.1 = k then h i * h j else 0

theorem discreteConv_def {N : ℕ} (h : Fin N → ℝ) (k : ℕ) :
    discreteConv h k = ∑ i : Fin N, ∑ j : Fin N, if i.1 + j.1 = k then h i * h j else 0 := by
  unfold discreteConv
  rfl

theorem discreteConv_nonneg {N : ℕ} {h : Fin N → ℝ} (hh : ∀ i, 0 ≤ h i) (k : ℕ) :
    0 ≤ discreteConv h k := by
  rw [discreteConv_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hh i) (hh j)
  · exact le_rfl

theorem discreteConv_eq_zero_of_ge {N : ℕ} (h : Fin N → ℝ) {k : ℕ} (hk : 2 * N - 1 ≤ k) :
    discreteConv h k = 0 := by
  rw [discreteConv_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hlt : i.1 + j.1 < k := by omega
  simp [hlt.ne]

/-- Grid vertex values $y_k = (f_h * f_h)(-1/2 + k \Delta x)$ for $k = 0, \dots, 2N$:
$y_0 = y_{2N} = 0$ and $y_k = \Delta x \cdot (h *_{\mathrm{disc}} h)_{k-1}$ for
$1 \le k \le 2N - 1$. -/
noncomputable def convGridValue {N : ℕ} (h : Fin N → ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ 2 * N ≤ k then 0 else stepWidth N * discreteConv h (k - 1)

theorem convGridValue_def {N : ℕ} (h : Fin N → ℝ) (k : ℕ) :
    convGridValue h k = if k = 0 ∨ 2 * N ≤ k then 0 else stepWidth N * discreteConv h (k - 1) := by
  unfold convGridValue
  rfl

@[simp]
theorem convGridValue_zero {N : ℕ} (h : Fin N → ℝ) :
    convGridValue h 0 = 0 := by
  simp [convGridValue_def]

@[simp]
theorem convGridValue_two_mul {N : ℕ} (h : Fin N → ℝ) :
    convGridValue h (2 * N) = 0 := by
  simp [convGridValue_def]

theorem convGridValue_nonneg {N : ℕ} (hN : 0 < N) {h : Fin N → ℝ} (hh : ∀ i, 0 ≤ h i) (k : ℕ) :
    0 ≤ convGridValue h k := by
  rw [convGridValue_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (stepWidth_pos hN).le (discreteConv_nonneg hh _)

theorem convGridValue_succ_eq {N : ℕ} (h : Fin N → ℝ) {k : ℕ} (hk : k < 2 * N) :
    convGridValue h (k + 1) = stepWidth N * discreteConv h k := by
  rw [convGridValue_def]
  by_cases htop : k + 1 = 2 * N
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr htop.ge)))]
    have hk_eq : k = 2 * N - 1 := by omega
    rw [hk_eq, discreteConv_eq_zero_of_ge h le_rfl, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), Nat.add_sub_cancel]

private lemma integrable_stepInterval_prod (N i j : ℕ) (t : ℝ) :
    Integrable (fun x ↦
      (stepInterval N i).indicator (fun _ ↦ (1 : ℝ)) x *
        (stepInterval N j).indicator (fun _ ↦ (1 : ℝ)) (t - x)) volume := by
  have hint_eq :
      (fun x ↦ (stepInterval N i).indicator (fun _ ↦ (1 : ℝ)) x *
        (stepInterval N j).indicator (fun _ ↦ (1 : ℝ)) (t - x)) =
      (stepInterval N i ∩ {x | t - x ∈ stepInterval N j}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx1 : x ∈ stepInterval N i <;> by_cases hx2 : t - x ∈ stepInterval N j <;>
      simp [hx1, hx2]
  rw [hint_eq]
  refine (integrableOn_const (hs := ?_)).integrable_indicator
    ((measurableSet_stepInterval N i).inter
      ((measurableSet_stepInterval N j).preimage (measurable_const.sub measurable_id)))
  refine lt_top_iff_ne_top.mp (lt_of_le_of_lt
    (measure_mono (inter_subset_left (t := {x | t - x ∈ stepInterval N j}))) ?_)
  rw [stepInterval_def, Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) volume := hf a (Finset.mem_insert_self a s')
    have hs'_int : Integrable (fun x ↦ ∑ i ∈ s', f i x) volume :=
      integrable_finset_sum_aux s' f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add ha_int hs'_int, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Expansion of the autoconvolution of `stepFunc h` into a double sum of tent kernels. -/
theorem autoconvolution_stepFunc_eq_sum {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ) (t : ℝ) :
    autoconvolution (stepFunc h) t =
      ∑ i : Fin N, ∑ j : Fin N,
        (h i * h j) *
          tentKernel (-(1 / 2 : ℝ) + ((i.1 + j.1 : ℕ) : ℝ) * stepWidth N) (stepWidth N) t := by
  rw [autoconvolution_def]
  have hexp :
      (fun x ↦ stepFunc h x * stepFunc h (t - x)) =
      (fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
        (h i * h j) *
          ((stepInterval N i.1).indicator (fun _ ↦ (1 : ℝ)) x *
            (stepInterval N j.1).indicator (fun _ ↦ (1 : ℝ)) (t - x))) := by
    ext x
    rw [stepFunc_def, stepFunc_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx1 : x ∈ stepInterval N i.1 <;> by_cases hx2 : t - x ∈ stepInterval N j.1 <;>
      simp [hx1, hx2]
  rw [hexp, integral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hconv := convolution_indicator_Ico (a := stepLeft N i.1) (b := stepLeft N j.1)
        (stepWidth_pos hN) t
      rw [MeasureTheory.convolution_def] at hconv
      have hconv' :
          ∫ x, (stepInterval N i.1).indicator (fun _ ↦ (1 : ℝ)) x *
            (stepInterval N j.1).indicator (fun _ ↦ (1 : ℝ)) (t - x) =
          tentKernel (stepLeft N i.1 + stepLeft N j.1) (stepWidth N) t := by
        simpa [stepInterval_def, stepLeft_succ] using hconv
      rw [hconv']
      congr 1
      rw [stepLeft_def, stepLeft_def, Nat.cast_add]
      ring
    · intro j _
      exact (integrable_stepInterval_prod N i.1 j.1 t).const_mul (h i * h j)
  · intro i _
    exact integrable_finset_sum_aux _ _ fun j _ ↦
      (integrable_stepInterval_prod N i.1 j.1 t).const_mul (h i * h j)

/-- Nonnegativity of `autoconvolution (stepFunc h)` when `0 ≤ h i` for all `i`. -/
theorem autoconvolution_stepFunc_nonneg {N : ℕ} (hN : 0 < N) {h : Fin N → ℝ}
    (hh : ∀ i, 0 ≤ h i) (t : ℝ) :
    0 ≤ autoconvolution (stepFunc h) t := by
  rw [autoconvolution_stepFunc_eq_sum hN]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hh i) (hh j)) (tentKernel_nonneg _ _ _)

/-- Continuity of `autoconvolution (stepFunc h)`. -/
theorem continuous_autoconvolution_stepFunc {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ) :
    Continuous (autoconvolution (stepFunc h)) := by
  have heq : autoconvolution (stepFunc h) =
      fun t ↦ ∑ i : Fin N, ∑ j : Fin N,
        (h i * h j) *
          tentKernel (-(1 / 2 : ℝ) + ((i.1 + j.1 : ℕ) : ℝ) * stepWidth N) (stepWidth N) t := by
    ext t; exact autoconvolution_stepFunc_eq_sum hN h t
  rw [heq]
  refine continuous_finset_sum_aux _ _ fun i _ ↦ ?_
  refine continuous_finset_sum_aux _ _ fun j _ ↦ ?_
  exact continuous_const.mul (continuous_tentKernel _ _)

/-- `autoconvolution (stepFunc h)` vanishes for `t ≤ -1/2`. -/
theorem autoconvolution_stepFunc_eq_zero_of_le {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ) {t : ℝ}
    (ht : t ≤ -(1 / 2 : ℝ)) :
    autoconvolution (stepFunc h) t = 0 := by
  rw [autoconvolution_stepFunc_eq_sum hN]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hc : t ≤ -(1 / 2 : ℝ) + ((i.1 + j.1 : ℕ) : ℝ) * stepWidth N := by
    have h0 : 0 ≤ ((i.1 + j.1 : ℕ) : ℝ) * stepWidth N :=
      mul_nonneg (Nat.cast_nonneg _) (stepWidth_pos hN).le
    linarith
  rw [tentKernel_eq_zero_of_le hc, mul_zero]

/-- `autoconvolution (stepFunc h)` vanishes for `1/2 ≤ t`. -/
theorem autoconvolution_stepFunc_eq_zero_of_ge {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ) {t : ℝ}
    (ht : (1 / 2 : ℝ) ≤ t) :
    autoconvolution (stepFunc h) t = 0 := by
  rw [autoconvolution_stepFunc_eq_sum hN]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hc : -(1 / 2 : ℝ) + ((i.1 + j.1 : ℕ) : ℝ) * stepWidth N + 2 * stepWidth N ≤ t := by
    have hle : ((i.1 + j.1 + 2 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      exact_mod_cast (show i.1 + j.1 + 2 ≤ 2 * N by omega)
    have hw : 0 ≤ stepWidth N := (stepWidth_pos hN).le
    have h2N : ((2 * N : ℕ) : ℝ) * stepWidth N = 1 := by
      rw [stepWidth_def, Nat.cast_mul, Nat.cast_ofNat]
      have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp [hN']
    have hcast : -(1 / 2 : ℝ) + ((i.1 + j.1 : ℕ) : ℝ) * stepWidth N + 2 * stepWidth N =
        -(1 / 2 : ℝ) + ((i.1 + j.1 + 2 : ℕ) : ℝ) * stepWidth N := by
      push_cast; ring
    rw [hcast]
    nlinarith
  rw [tentKernel_eq_zero_of_ge hc, mul_zero]

private lemma tentKernel_grid_eval {N m k : ℕ} (hN : 0 < N) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    tentKernel (-(1 / 2 : ℝ) + (m : ℝ) * stepWidth N) (stepWidth N)
      (-(1 / 2 : ℝ) + ((k : ℝ) + s) * stepWidth N) =
      (if m = k then s * stepWidth N else 0) +
        (if m + 1 = k then (1 - s) * stepWidth N else 0) := by
  have hw : 0 < stepWidth N := stepWidth_pos hN
  by_cases hmk : m = k
  · subst hmk
    have h1 : -(1 / 2 : ℝ) + (m : ℝ) * stepWidth N ≤
        -(1 / 2 : ℝ) + ((m : ℝ) + s) * stepWidth N := by nlinarith
    have h2 : -(1 / 2 : ℝ) + ((m : ℝ) + s) * stepWidth N ≤
        -(1 / 2 : ℝ) + (m : ℝ) * stepWidth N + stepWidth N := by nlinarith
    rw [tentKernel_rising h1 h2, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    ring
  · by_cases hmk1 : m + 1 = k
    · subst hmk1
      have h1 : -(1 / 2 : ℝ) + (m : ℝ) * stepWidth N + stepWidth N ≤
          -(1 / 2 : ℝ) + (((m + 1 : ℕ) : ℝ) + s) * stepWidth N := by
        push_cast; nlinarith
      have h2 : -(1 / 2 : ℝ) + (((m + 1 : ℕ) : ℝ) + s) * stepWidth N ≤
          -(1 / 2 : ℝ) + (m : ℝ) * stepWidth N + 2 * stepWidth N := by
        push_cast; nlinarith
      rw [tentKernel_falling h1 h2, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      push_cast
      ring
    · by_cases hlt : k < m
      · have hle : -(1 / 2 : ℝ) + ((k : ℝ) + s) * stepWidth N ≤
            -(1 / 2 : ℝ) + (m : ℝ) * stepWidth N := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hk1
          nlinarith
        rw [tentKernel_eq_zero_of_le hle, ite_eq_right_iff.mpr (fun h ↦ False.elim (hmk h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hmk1 h)), add_zero]
      · have hgt : m + 2 ≤ k := by omega
        have hge : -(1 / 2 : ℝ) + (m : ℝ) * stepWidth N + 2 * stepWidth N ≤
            -(1 / 2 : ℝ) + ((k : ℝ) + s) * stepWidth N := by
          have hm2 : ((m + 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hgt
          push_cast at hm2
          nlinarith
        rw [tentKernel_eq_zero_of_ge hge, ite_eq_right_iff.mpr (fun h ↦ False.elim (hmk h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hmk1 h)), add_zero]

/-- Exact piecewise-affine formula for `autoconvolution (stepFunc h)` on the $k$-th
subinterval $[-1/2 + k\Delta x, -1/2 + (k+1)\Delta x]$ ($0 \le k < 2N$):
$(f_h * f_h)(-\tfrac{1}{2} + (k + s)\Delta x) = (1 - s) y_k + s y_{k+1}$ for $s \in [0, 1]$. -/
theorem autoconvolution_stepFunc_on_interval {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ)
    {k : ℕ} (hk : k < 2 * N) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    autoconvolution (stepFunc h) (-(1 / 2 : ℝ) + ((k : ℝ) + s) * stepWidth N) =
      (1 - s) * convGridValue h k + s * convGridValue h (k + 1) := by
  rw [autoconvolution_stepFunc_eq_sum hN]
  simp_rw [tentKernel_grid_eval hN hs0 hs1, mul_add, Finset.sum_add_distrib]
  have hsum1 :
      (∑ i : Fin N, ∑ j : Fin N,
        (h i * h j) * if i.1 + j.1 = k then s * stepWidth N else 0) =
      s * convGridValue h (k + 1) := by
    rw [convGridValue_succ_eq h hk, discreteConv_def, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hsum2 :
      (∑ i : Fin N, ∑ j : Fin N,
        (h i * h j) * if i.1 + j.1 + 1 = k then (1 - s) * stepWidth N else 0) =
      (1 - s) * convGridValue h k := by
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk_cond : ¬(k = 0 ∨ 2 * N ≤ k) := by omega
      rw [convGridValue_def, ite_eq_right_iff.mpr (fun hcontra ↦ False.elim (hk_cond hcontra)),
        discreteConv_def, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : (i.1 + j.1 + 1 = k) ↔ (i.1 + j.1 = k - 1) := by omega
      simp only [hiff]
      split_ifs <;> ring
  rw [hsum1, hsum2, add_comm]

end PiecewiseAffine

end Papers.arxiv_2508_02803
