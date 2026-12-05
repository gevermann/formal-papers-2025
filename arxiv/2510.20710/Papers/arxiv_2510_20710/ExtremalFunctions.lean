module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.Characterization

import TauCeti.Analysis.Analytic.OfScalars

/-!
# Alternating-Sign Extremal Functions for $\mathcal{E}S_{\overline{\mathcal{H}}}$

This module defines the repaired alternating-sign extremal functions $h_n$ (`extremalH`) and
$g_n$ (`extremalG`) for the class $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$
from Section 2 of Altınkaya and Yalçın, *On the inclusion properties for harmonic error functions*
(`arXiv:2510.20710`), and proves their Maclaurin coefficient formulas and membership in
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.

## Main declarations

* `Papers.arxiv_2510_20710.extremalH`, `Papers.arxiv_2510_20710.extremalG`: the
  alternating-sign extremal functions $h_n$ and $g_n$.
* `Papers.arxiv_2510_20710.harmonicCoeffA_extremalH`,
  `Papers.arxiv_2510_20710.harmonicCoeffB_extremalH`,
  `Papers.arxiv_2510_20710.harmonicCoeffA_extremalG`,
  `Papers.arxiv_2510_20710.harmonicCoeffB_extremalG`: exact Taylor coefficients on $\mathbb{U}$.
* `Papers.arxiv_2510_20710.isInClassESHBar_extremalH`,
  `Papers.arxiv_2510_20710.isInClassESHBar_extremalG`: membership in
  $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ for all $n \ge 1$ and
  $0 \le \gamma < 1$.

## Source correspondence

Corresponds to the extremal-function definitions in Theorem 4 (lines 396–400) of
`SA_SY_2023_Harmonik.tex` (`arXiv:2510.20710`), repaired to preserve alternating signs `(-1)^n`
and `(-1)^{n-1}` per equation `(\ref{x})`.

## Formalization Notes

In the source preprint, the formulas for $h_n$ and $g_n$ in Theorem 4 use constant signs `−` and
`+` instead of the alternating signs $(-1)^n$ and $(-1)^{n-1}$ required by `(\ref{x})`, so even
indices $n \ge 2$ do not lie in $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.
See `README.md#formalization-notes` and `Papers/arxiv_2510_20710/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

section ExtremalFunctions

private lemma norm_ofReal_neg_one_pow_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖(((-1 : ℝ) ^ n * x : ℝ) : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg hx]

private lemma norm_ofReal_neg_one_pow_div {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ‖(((-1 : ℝ) ^ n / w : ℝ) : ℂ)‖ = 1 / w := by
  rw [div_eq_mul_inv, norm_ofReal_neg_one_pow_mul (inv_nonneg.mpr hw.le), one_div]

/-- Alternating-sign analytic extremal function $h_n$ for
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$:
$h_1(z) = z$ and $h_n(z) = z + \frac{(-1)^n}{W_A(n)} z^n$ for $n \ge 2$. -/
def extremalH (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if n ≤ 1 then z else z + ((((-1 : ℝ) ^ n / coeffWeightA k lam γ n : ℝ) : ℂ) * z ^ n)

/-- Unfolding definition of `extremalH`. -/
theorem extremalH_def (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    extremalH k lam γ n = fun z : ℂ ↦
      if n ≤ 1 then z else z + ((((-1 : ℝ) ^ n / coeffWeightA k lam γ n : ℝ) : ℂ) * z ^ n) := by
  rfl

/-- Pointwise evaluation of `extremalH`. -/
theorem extremalH_apply (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) :
    extremalH k lam γ n z =
      if n ≤ 1 then z else z + ((((-1 : ℝ) ^ n / coeffWeightA k lam γ n : ℝ) : ℂ) * z ^ n) := by
  rfl

/-- `extremalH k lam γ 0 z = z`. -/
@[simp, grind =]
theorem extremalH_zero (k lam : ℕ) (γ : ℝ) (z : ℂ) : extremalH k lam γ 0 z = z := by
  rw [extremalH_apply]; simp

/-- `extremalH k lam γ 1 z = z`. -/
@[simp, grind =]
theorem extremalH_one (k lam : ℕ) (γ : ℝ) (z : ℂ) : extremalH k lam γ 1 z = z := by
  rw [extremalH_apply]; simp

/-- Evaluation of `extremalH` at `m + 2`. -/
@[simp, grind =]
theorem extremalH_add_two (k lam : ℕ) (γ : ℝ) (m : ℕ) (z : ℂ) :
    extremalH k lam γ (m + 2) z =
      z + ((((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ) * z ^ (m + 2)) := by
  rw [extremalH_apply]
  have h : ¬ m + 2 ≤ 1 := by omega
  simp [h]

/-- Alternating-sign co-analytic extremal function $g_n$ for
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$:
$g_n(z) = z + \frac{(-1)^{n-1}}{W_B(n)} \overline{z}^n$ for $n \ge 1$ (and $z$ at $n = 0$). -/
def extremalG (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then z
  else z + ((((-1 : ℝ) ^ (n - 1) / coeffWeightB k lam γ n : ℝ) : ℂ) * starRingEnd ℂ (z ^ n))

/-- Unfolding definition of `extremalG`. -/
theorem extremalG_def (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    extremalG k lam γ n = fun z : ℂ ↦
      if n = 0 then z
      else z +
        ((((-1 : ℝ) ^ (n - 1) / coeffWeightB k lam γ n : ℝ) : ℂ) * starRingEnd ℂ (z ^ n)) := by
  rfl

/-- Pointwise evaluation of `extremalG`. -/
theorem extremalG_apply (k lam : ℕ) (γ : ℝ) (n : ℕ) (z : ℂ) :
    extremalG k lam γ n z =
      if n = 0 then z
      else z +
        ((((-1 : ℝ) ^ (n - 1) / coeffWeightB k lam γ n : ℝ) : ℂ) * starRingEnd ℂ (z ^ n)) := by
  rfl

/-- `extremalG k lam γ 0 z = z`. -/
@[simp, grind =]
theorem extremalG_zero (k lam : ℕ) (γ : ℝ) (z : ℂ) : extremalG k lam γ 0 z = z := by
  rw [extremalG_apply]; simp

/-- Evaluation of `extremalG` at `m + 1`. -/
@[simp, grind =]
theorem extremalG_succ (k lam : ℕ) (γ : ℝ) (m : ℕ) (z : ℂ) :
    extremalG k lam γ (m + 1) z =
      z + ((((-1 : ℝ) ^ m / coeffWeightB k lam γ (m + 1) : ℝ) : ℂ) *
        starRingEnd ℂ (z ^ (m + 1))) := by
  rw [extremalG_apply]; simp

private lemma hasSum_ite_monomial (c z : ℂ) (n : ℕ) :
    HasSum (fun i : ℕ ↦ (if i = n then c else 0) * z ^ i) (c * z ^ n) :=
  (hasSum_ite_eq n (c * z ^ n)).congr_fun fun i ↦ by
    by_cases hi : i = n
    · subst hi; simp
    · simp [hi]

private lemma taylorCoeffZero_monomial (c : ℂ) (n j : ℕ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ c * z ^ n) j = if j = n then c else 0 :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_ite_monomial c z n) j

private lemma taylorCoeffZero_id (j : ℕ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z) j = if j = 1 then 1 else 0 := by
  simpa using taylorCoeffZero_monomial 1 1 j

private lemma taylorCoeffZero_id_add_monomial (c : ℂ) (m j : ℕ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ (m + 2)) j =
      (if j = 1 then (1 : ℂ) else 0) + (if j = m + 2 then c else 0) :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ by
    have h1 : HasSum (fun i : ℕ ↦ (if i = 1 then (1 : ℂ) else 0) * z ^ i) z := by
      simpa using hasSum_ite_monomial 1 z 1
    exact (h1.add (hasSum_ite_monomial c z (m + 2))).congr_fun fun i ↦ by rw [add_mul]) j

private lemma isNormalizedAnalytic_id : Complex.IsNormalizedAnalytic (fun z : ℂ ↦ z) := by
  rw [Complex.isNormalizedAnalytic_iff]
  exact ⟨differentiableOn_id, rfl, (hasDerivAt_id (0 : ℂ)).deriv⟩

private lemma isNormalizedAnalytic_id_add_monomial (c : ℂ) (m : ℕ) :
    Complex.IsNormalizedAnalytic (fun z : ℂ ↦ z + c * z ^ (m + 2)) := by
  rw [Complex.isNormalizedAnalytic_iff]
  refine ⟨(differentiable_id.add ((differentiable_pow (m + 2)).const_mul c)).differentiableOn,
    by simp, ?_⟩
  have h2 : HasDerivAt (fun z : ℂ ↦ c * z ^ (m + 2)) 0 0 := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 2) (0 : ℂ)).const_mul c
  have hd : HasDerivAt (fun z : ℂ ↦ z + c * z ^ (m + 2)) (1 + 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).add h2
  simpa using hd.deriv

/-- Every `extremalH k lam γ n` belongs to $\mathcal{H}$. -/
theorem isInClassH_extremalH (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    IsInClassH (extremalH k lam γ n) := by
  match n with
  | 0 | 1 =>
      exact ⟨fun z ↦ z, 0, isNormalizedAnalytic_id, differentiableOn_const 0, rfl,
        fun z _ ↦ by simp⟩
  | m + 2 =>
      let c : ℂ := (((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ)
      exact ⟨fun z ↦ z + c * z ^ (m + 2), 0, isNormalizedAnalytic_id_add_monomial c m,
        differentiableOn_const 0, rfl, fun z _ ↦ by simp [c]⟩

/-- Analytic Taylor coefficients of `extremalH k lam γ n`. -/
theorem harmonicCoeffA_extremalH (k lam : ℕ) (γ : ℝ) (n j : ℕ) :
    harmonicCoeffA (extremalH k lam γ n) j =
      if n ≤ 1 then (if j = 1 then 1 else 0)
      else (if j = 1 then 1 else 0) +
        (if j = n then ((((-1 : ℝ) ^ n / coeffWeightA k lam γ n : ℝ) : ℂ)) else 0) := by
  match n with
  | 0 =>
      have hA := harmonicCoeffA_eq_of_eqOn isNormalizedAnalytic_id (differentiableOn_const 0) rfl
        (f := extremalH k lam γ 0) (fun z _ ↦ by simp) j
      simpa [taylorCoeffZero_id] using hA
  | 1 =>
      have hA := harmonicCoeffA_eq_of_eqOn isNormalizedAnalytic_id (differentiableOn_const 0) rfl
        (f := extremalH k lam γ 1) (fun z _ ↦ by simp) j
      simpa [taylorCoeffZero_id] using hA
  | m + 2 =>
      let c : ℂ := (((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ)
      have hA := harmonicCoeffA_eq_of_eqOn (isNormalizedAnalytic_id_add_monomial c m)
        (differentiableOn_const 0) rfl (f := extremalH k lam γ (m + 2))
        (fun z _ ↦ by simp [c]) j
      have hle : ¬ m + 2 ≤ 1 := by omega
      simpa [taylorCoeffZero_id_add_monomial, hle, c] using hA

/-- Co-analytic Taylor coefficients of `extremalH k lam γ n` all vanish. -/
@[simp]
theorem harmonicCoeffB_extremalH (k lam : ℕ) (γ : ℝ) (n j : ℕ) :
    harmonicCoeffB (extremalH k lam γ n) j = 0 := by
  match n with
  | 0 =>
      have hB := harmonicCoeffB_eq_of_eqOn isNormalizedAnalytic_id (differentiableOn_const 0) rfl
        (f := extremalH k lam γ 0) (fun z _ ↦ by simp) j
      simpa [Complex.taylorCoeffZero_def] using hB
  | 1 =>
      have hB := harmonicCoeffB_eq_of_eqOn isNormalizedAnalytic_id (differentiableOn_const 0) rfl
        (f := extremalH k lam γ 1) (fun z _ ↦ by simp) j
      simpa [Complex.taylorCoeffZero_def] using hB
  | m + 2 =>
      let c : ℂ := (((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ)
      have hB := harmonicCoeffB_eq_of_eqOn (isNormalizedAnalytic_id_add_monomial c m)
        (differentiableOn_const 0) rfl (f := extremalH k lam γ (m + 2))
        (fun z _ ↦ by simp [c]) j
      simpa [Complex.taylorCoeffZero_def] using hB

/-- Tail analytic Taylor coefficients of `extremalH k lam γ 1` vanish. -/
theorem harmonicCoeffA_extremalH_one_tail (k lam : ℕ) (γ : ℝ) (j : ℕ) :
    harmonicCoeffA (extremalH k lam γ 1) (j + 2) = 0 := by
  have hj1 : j + 2 ≠ 1 := by omega
  simp [harmonicCoeffA_extremalH, hj1]

/-- Tail analytic Taylor coefficients of `extremalH k lam γ (m + 2)`. -/
theorem harmonicCoeffA_extremalH_tail (k lam : ℕ) (γ : ℝ) (m j : ℕ) :
    harmonicCoeffA (extremalH k lam γ (m + 2)) (j + 2) =
      if j = m then (((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ) else 0 := by
  have hj1 : j + 2 ≠ 1 := by omega
  have hle : ¬ m + 2 ≤ 1 := by omega
  rw [harmonicCoeffA_extremalH]; simp [hle, hj1]

/-- Every `extremalH k lam γ n` belongs to
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ for `0 ≤ γ < 1` and `1 ≤ n`. -/
theorem isInClassESHBar_extremalH {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    IsInClassESHBar k lam γ (extremalH k lam γ n) := by
  match n with
  | 0 => omega
  | 1 =>
      have halt : HasAlternatingForm (extremalH k lam γ 1) :=
        ⟨isInClassH_extremalH k lam γ 1, fun j ↦ by simp [harmonicCoeffA_extremalH_one_tail],
          fun _ ↦ by simp⟩
      rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt, coeffSumLeTwo_iff_tail hγ0 hγ1 halt.1]
      simp [harmonicCoeffA_extremalH_one_tail]
  | m + 2 =>
      have hw : 0 < coeffWeightA k lam γ (m + 2) := coeffWeightA_pos k lam hγ1 (by omega)
      have halt : HasAlternatingForm (extremalH k lam γ (m + 2)) := by
        refine ⟨isInClassH_extremalH k lam γ (m + 2), fun j ↦ ?_, fun _ ↦ by simp⟩
        rw [harmonicCoeffA_extremalH_tail]
        by_cases hjm : j = m
        · subst hjm; simp only [↓reduceIte, norm_ofReal_neg_one_pow_div hw]; congr 1; ring
        · simp [hjm]
      rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt, coeffSumLeTwo_iff_tail hγ0 hγ1 halt.1]
      have hA : (fun j : ℕ ↦ coeffWeightA k lam γ (j + 2) *
          ‖harmonicCoeffA (extremalH k lam γ (m + 2)) (j + 2)‖) =
          fun j : ℕ ↦ if j = m then (1 : ℝ) else 0 := by
        ext j; rw [harmonicCoeffA_extremalH_tail]
        by_cases hjm : j = m
        · subst hjm; simp only [↓reduceIte, norm_ofReal_neg_one_pow_div hw]; field_simp [hw.ne']
        · simp [hjm]
      have hB : (fun j : ℕ ↦ coeffWeightB k lam γ (j + 1) *
          ‖harmonicCoeffB (extremalH k lam γ (m + 2)) (j + 1)‖) = fun _ ↦ (0 : ℝ) := by
        ext j; simp
      rw [hA, hB]
      refine ⟨(hasSum_ite_eq m (1 : ℝ)).summable, summable_zero, ?_⟩
      rw [(hasSum_ite_eq m (1 : ℝ)).tsum_eq, tsum_zero, add_zero]

/-- Every `extremalG k lam γ n` belongs to $\mathcal{H}$. -/
theorem isInClassH_extremalG (k lam : ℕ) (γ : ℝ) (n : ℕ) :
    IsInClassH (extremalG k lam γ n) := by
  match n with
  | 0 =>
      exact ⟨fun z ↦ z, 0, isNormalizedAnalytic_id, differentiableOn_const 0, rfl,
        fun z _ ↦ by simp⟩
  | m + 1 =>
      let c : ℂ := (((-1 : ℝ) ^ m / coeffWeightB k lam γ (m + 1) : ℝ) : ℂ)
      exact ⟨fun z ↦ z, fun z ↦ c * z ^ (m + 1), isNormalizedAnalytic_id,
        ((differentiable_pow (m + 1)).const_mul c).differentiableOn,
        by simp [zero_pow (Nat.succ_ne_zero m)],
        fun z _ ↦ by simp [extremalG_succ, map_mul, c]⟩

/-- Analytic Taylor coefficients of `extremalG k lam γ n`. -/
theorem harmonicCoeffA_extremalG (k lam : ℕ) (γ : ℝ) (n j : ℕ) :
    harmonicCoeffA (extremalG k lam γ n) j = if j = 1 then 1 else 0 := by
  match n with
  | 0 =>
      have hA := harmonicCoeffA_eq_of_eqOn isNormalizedAnalytic_id (differentiableOn_const 0) rfl
        (f := extremalG k lam γ 0) (fun z _ ↦ by simp) j
      simpa [taylorCoeffZero_id] using hA
  | m + 1 =>
      let c : ℂ := (((-1 : ℝ) ^ m / coeffWeightB k lam γ (m + 1) : ℝ) : ℂ)
      have hA := harmonicCoeffA_eq_of_eqOn isNormalizedAnalytic_id
        ((differentiable_pow (m + 1)).const_mul c).differentiableOn
        (by simp [zero_pow (Nat.succ_ne_zero m)]) (f := extremalG k lam γ (m + 1))
        (fun z _ ↦ by simp [extremalG_succ, map_mul, c]) j
      simpa [taylorCoeffZero_id] using hA

/-- Co-analytic Taylor coefficients of `extremalG k lam γ n`. -/
theorem harmonicCoeffB_extremalG (k lam : ℕ) (γ : ℝ) (n j : ℕ) :
    harmonicCoeffB (extremalG k lam γ n) j =
      if n = 0 then 0
      else if j = n then ((((-1 : ℝ) ^ (n - 1) / coeffWeightB k lam γ n : ℝ) : ℂ)) else 0 := by
  match n with
  | 0 =>
      have hB := harmonicCoeffB_eq_of_eqOn isNormalizedAnalytic_id (differentiableOn_const 0) rfl
        (f := extremalG k lam γ 0) (fun z _ ↦ by simp) j
      simpa [Complex.taylorCoeffZero_def] using hB
  | m + 1 =>
      let c : ℂ := (((-1 : ℝ) ^ m / coeffWeightB k lam γ (m + 1) : ℝ) : ℂ)
      have hB := harmonicCoeffB_eq_of_eqOn isNormalizedAnalytic_id
        ((differentiable_pow (m + 1)).const_mul c).differentiableOn
        (by simp [zero_pow (Nat.succ_ne_zero m)]) (f := extremalG k lam γ (m + 1))
        (fun z _ ↦ by simp [extremalG_succ, map_mul, c]) j
      simpa [taylorCoeffZero_monomial, c] using hB

/-- Tail analytic Taylor coefficients of `extremalG k lam γ n` vanish. -/
theorem harmonicCoeffA_extremalG_tail (k lam : ℕ) (γ : ℝ) (n j : ℕ) :
    harmonicCoeffA (extremalG k lam γ n) (j + 2) = 0 := by
  have hj1 : j + 2 ≠ 1 := by omega
  simp [harmonicCoeffA_extremalG, hj1]

/-- Co-analytic Taylor coefficients of `extremalG k lam γ (m + 1)` at `j + 1`. -/
theorem harmonicCoeffB_extremalG_tail (k lam : ℕ) (γ : ℝ) (m j : ℕ) :
    harmonicCoeffB (extremalG k lam γ (m + 1)) (j + 1) =
      if j = m then (((-1 : ℝ) ^ m / coeffWeightB k lam γ (m + 1) : ℝ) : ℂ) else 0 := by
  rw [harmonicCoeffB_extremalG]; simp

/-- Every `extremalG k lam γ n` belongs to
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ for `0 ≤ γ < 1` and `1 ≤ n`. -/
theorem isInClassESHBar_extremalG {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    IsInClassESHBar k lam γ (extremalG k lam γ n) := by
  match n with
  | 0 => omega
  | m + 1 =>
      have hw : 0 < coeffWeightB k lam γ (m + 1) :=
        coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos m)
      have halt : HasAlternatingForm (extremalG k lam γ (m + 1)) := by
        refine ⟨isInClassH_extremalG k lam γ (m + 1),
          fun j ↦ by simp [harmonicCoeffA_extremalG_tail], fun j ↦ ?_⟩
        rw [harmonicCoeffB_extremalG_tail]
        by_cases hjm : j = m
        · subst hjm; simp only [↓reduceIte, norm_ofReal_neg_one_pow_div hw]; congr 1; ring
        · simp [hjm]
      rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt, coeffSumLeTwo_iff_tail hγ0 hγ1 halt.1]
      have hA : (fun j : ℕ ↦ coeffWeightA k lam γ (j + 2) *
          ‖harmonicCoeffA (extremalG k lam γ (m + 1)) (j + 2)‖) = fun _ ↦ (0 : ℝ) := by
        ext j; simp [harmonicCoeffA_extremalG_tail]
      have hB : (fun j : ℕ ↦ coeffWeightB k lam γ (j + 1) *
          ‖harmonicCoeffB (extremalG k lam γ (m + 1)) (j + 1)‖) =
          fun j : ℕ ↦ if j = m then (1 : ℝ) else 0 := by
        ext j; rw [harmonicCoeffB_extremalG_tail]
        by_cases hjm : j = m
        · subst hjm; simp only [↓reduceIte, norm_ofReal_neg_one_pow_div hw]; field_simp [hw.ne']
        · simp [hjm]
      rw [hA, hB]
      refine ⟨summable_zero, (hasSum_ite_eq m (1 : ℝ)).summable, ?_⟩
      rw [tsum_zero, zero_add, (hasSum_ite_eq m (1 : ℝ)).tsum_eq]

end ExtremalFunctions

end Papers.arxiv_2510_20710
