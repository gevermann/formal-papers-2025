module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi, Chengjie Yu, "Sharp
   Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices",
   arXiv:2511.00393, https://arxiv.org/abs/2511.00393v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntCuboid

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2511_00393.DirectionalVariation

/-!
# Entropy-Norm Interpolation, Equal-Weight AM-GM, and Slice-Variation Bridges

This module formalizes the three analytic bridges from Section 3 of Yongjie Shi and Chengjie Yu,
*"Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices"*
(`arXiv:2511.00393v1`) connecting the discrete Brascamp-Lieb inequality and one-dimensional
directional variation to the sharp Gagliardo-Nirenberg, Sobolev, and logarithmic Sobolev
inequalities on $\mathbb{Z}^n$:

1. **Counting-measure $L^p$ positivity and normalized indicator helpers**: nonvanishing and strict
   norm positivity for finitely supported functions on $\mathbb{Z}^n$, unit $L^p$ normalization of
   $|A|^{-1/p} \chi_A$, and finiteness/nonemptiness extraction from nonzero scalar multiples of
   indicators.
2. **Discrete Jensen / entropy-norm interpolation**: integrability of $f^p \log(f^p)$ for finitely
   supported functions, the weighted-mean/Jensen bound comparing
   $(1/n + 1/p - 1) \int_{\mathbb{Z}^n} f^p \log(f^p)$ with $\log \|f\|_{n/(n-1)}$ when
   $\|f\|_p = 1$, and exact evaluation identities showing equality on normalized indicators
   $|A|^{-1/p} \chi_A$.
3. **Equal-weight AM-GM and coordinate-slice total-variation bridges**: the $n$-variable arithmetic-
   geometric mean inequality with its strict equality characterization, together with the pointwise
   and $L^1$ bounds comparing the coordinate-omitting slice maximum $|f|_i$ against half the
   discrete partial derivative $\frac{1}{2} \|\partial_i f\|_1$ and the slicewise saturation
   identity under $L^1$ equality.

## Main declarations

- `Papers.arxiv_2511_00393.ne_zero_of_lpNorm_count_eq_one`,
  `Papers.arxiv_2511_00393.lpNorm_count_pos_of_ne_zero`,
  `Papers.arxiv_2511_00393.lpNorm_one_coordMax_pos_of_ne_zero`,
  `Papers.arxiv_2511_00393.lpNorm_rpow_neg_inv_smul_indicator_eq_one`,
  `Papers.arxiv_2511_00393.finite_and_nonempty_of_smul_indicator_ne_zero`: counting-measure $L^p$
  positivity and normalized indicator support lemmas.
- `Papers.arxiv_2511_00393.integrable_rpow_mul_log_rpow_of_support_finite`,
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_log_lpNorm`,
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_smul_indicator_eq`,
  `Papers.arxiv_2511_00393.log_lpNorm_smul_indicator_eq`,
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_log_lpNorm_smul_indicator`:
  discrete entropy-norm interpolation and normalized-indicator attainment identities.
- `Papers.arxiv_2511_00393.prod_rpow_inv_card_le_inv_mul_sum`,
  `Papers.arxiv_2511_00393.prod_rpow_inv_card_eq_inv_mul_sum_iff`:
  equal-weight AM-GM inequality on `Fin n → ℝ` and its equality characterization.
- `Papers.arxiv_2511_00393.coordMax_abs_le_half_integral_latticePartial`,
  `Papers.arxiv_2511_00393.lpNorm_one_coordMax_abs_le_half_lpNorm_one_latticePartial`,
  `Papers.arxiv_2511_00393.coordMax_abs_eq_half_integral_of_lpNorm_eq`:
  coordinate-slice maximum bounds by discrete partial derivatives and slicewise saturation under
  $L^1$ equality.

## Source correspondence

- `Sharp-Gagliardo-Nirenberg-2025-10-30.tex` (`arXiv:2511.00393v1`), Section 1 and Section 3:
  - Counting-measure $L^p$ normalization and indicator extremizer helpers (`\label{cor-log-BL}`,
    lines 163–176, 190–197, 304,
    329–330): `Papers.arxiv_2511_00393.ne_zero_of_lpNorm_count_eq_one`,
    `Papers.arxiv_2511_00393.lpNorm_count_pos_of_ne_zero`,
    `Papers.arxiv_2511_00393.lpNorm_one_coordMax_pos_of_ne_zero`,
    `Papers.arxiv_2511_00393.lpNorm_rpow_neg_inv_smul_indicator_eq_one`,
    `Papers.arxiv_2511_00393.finite_and_nonempty_of_smul_indicator_ne_zero`.
  - Discrete Jensen entropy-norm interpolation and normalized-indicator equality
    (`\label{eq-Jensen}`, lines 320–330 and 370):
    `Papers.arxiv_2511_00393.integrable_rpow_mul_log_rpow_of_support_finite`,
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_log_lpNorm`,
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_smul_indicator_eq`,
    `Papers.arxiv_2511_00393.log_lpNorm_smul_indicator_eq`,
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_log_lpNorm_smul_indicator`.
  - Equal-weight AM-GM step and equality rigidity (`\label{cor-Sobolev}`, lines 147 and 372–377):
    `Papers.arxiv_2511_00393.prod_rpow_inv_card_le_inv_mul_sum`,
    `Papers.arxiv_2511_00393.prod_rpow_inv_card_eq_inv_mul_sum_iff`.
  - Coordinate-slice maximum vs discrete partial-derivative $L^1$ bound and slicewise equality
    (`\label{eq-f}`, lines 334–356):
    `Papers.arxiv_2511_00393.coordMax_abs_le_half_integral_latticePartial`,
    `Papers.arxiv_2511_00393.lpNorm_one_coordMax_abs_le_half_lpNorm_one_latticePartial`,
    `Papers.arxiv_2511_00393.coordMax_abs_eq_half_integral_of_lpNorm_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00393

open Combinatorics.Grid

/-! ### Counting-measure $L^p$ positivity and normalized indicator helpers -/

section PositivityAndIndicators

/-- Any function $f : \mathbb{Z}^n \to \mathbb{R}$ with unit counting-measure $L^p$ norm ($p > 0$)
is nonzero. -/
theorem ne_zero_of_lpNorm_count_eq_one {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : (Fin n → ℤ) → ℝ}
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    f ≠ 0 := by
  rintro rfl
  have hzero :
      MeasureTheory.lpNorm (0 : (Fin n → ℤ) → ℝ) (ENNReal.ofReal p)
        MeasureTheory.Measure.count = 0 :=
    (lpNorm_count_eq_sum_rpow_of_support_subset hp (s := ∅) (by simp)).trans
      (by rw [Finset.sum_empty, one_div, Real.zero_rpow (inv_ne_zero hp.ne')])
  linarith

/-- Any nonzero finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ has strictly positive
counting-measure $L^q$ norm for every $q > 0$. -/
theorem lpNorm_count_pos_of_ne_zero {n : ℕ} {q : ℝ} (hq : 0 < q)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : f ≠ 0) :
    0 < MeasureTheory.lpNorm f (ENNReal.ofReal q) MeasureTheory.Measure.count := by
  classical
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf0
  let S : Finset (Fin n → ℤ) := hf.toFinset
  have hz₀S : z₀ ∈ S := hf.mem_toFinset.mpr (Function.mem_support.mpr hz₀)
  rw [lpNorm_count_eq_sum_rpow_of_support_subset hq (s := S) (by simp [S])]
  have hsum_pos : 0 < ∑ z ∈ S, |f z| ^ q :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hz₀) q)
      (Finset.single_le_sum (fun z _ ↦ Real.rpow_nonneg (abs_nonneg (f z)) q) hz₀S)
  exact Real.rpow_pos_of_pos hsum_pos (1 / q)

/-- For any nonzero nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ and
any coordinate $i : \mathrm{Fin}\,n$, the $L^1$ norm of the coordinate-omitting slice maximum
`coordMax i f` is strictly positive. -/
theorem lpNorm_one_coordMax_pos_of_ne_zero {n : ℕ} (i : Fin n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f) (hne : f ≠ 0) :
    0 < MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count := by
  classical
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hne
  have hfz₀_pos : 0 < f z₀ := lt_of_le_of_ne (hf0 z₀) (Ne.symm hz₀)
  have hcm_pos : 0 < coordMax i f (coordDrop i z₀) :=
    lt_of_lt_of_le hfz₀_pos (le_coordMax_coordDrop i hf z₀)
  have hcfin : (coordMax i f).support.Finite := support_coordMax_finite i hf
  let S : Finset ({j : Fin n // j ≠ i} → ℤ) := hcfin.toFinset
  have hwS : coordDrop i z₀ ∈ S := hcfin.mem_toFinset.mpr (Function.mem_support.mpr hcm_pos.ne')
  rw [← ENNReal.ofReal_one,
    lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one (s := S) (by simp [S])]
  have hsum_pos : 0 < ∑ w ∈ S, |coordMax i f w| ^ (1 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hcm_pos.ne') 1)
      (Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (abs_nonneg _) 1) hwS)
  exact Real.rpow_pos_of_pos hsum_pos (1 / 1)

/-- For $p > 0$ and any finite nonempty set $A \subseteq \mathbb{Z}^n$, the normalized indicator
$|A|^{-1/p} \mathbf{1}_A$ has unit counting-measure $L^p$ norm. -/
theorem lpNorm_rpow_neg_inv_smul_indicator_eq_one {n : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty) :
    MeasureTheory.lpNorm
      (((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ))
      (ENNReal.ofReal p) MeasureTheory.Measure.count = 1 := by
  have hpos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hA).mpr hAne)
  have hc_nonneg : 0 ≤ (A.ncard : ℝ) ^ (-(1 / p)) := Real.rpow_nonneg hpos.le _
  rw [MeasureTheory.lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc_nonneg,
    lpNorm_indicator_one_count hp hA, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]

/-- If a nonzero finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ has the form
$c \cdot \mathbf{1}_A$, then $A$ is finite and nonempty and $c \ne 0$. -/
theorem finite_and_nonempty_of_smul_indicator_ne_zero {n : ℕ} {c : ℝ}
    {A : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (hne : f ≠ 0)
    (hfA : f = c • A.indicator (1 : (Fin n → ℤ) → ℝ)) :
    A.Finite ∧ A.Nonempty ∧ c ≠ 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hfA
    exact hne hfA
  have hAne : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hne (by ext z; simp [hfA])
  have hsub : A ⊆ f.support := fun z hz ↦ by
    rw [Function.mem_support, hfA, Pi.smul_apply, Set.indicator_of_mem hz, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact hc
  exact ⟨hf.subset hsub, hAne, hc⟩

end PositivityAndIndicators

/-! ### Discrete Jensen / entropy-norm interpolation -/

section EntropyInterpolation

/-- For $p > 0$ and any finitely supported $f : \mathbb{Z}^n \to \mathbb{R}$, the entropy density
$z \mapsto f(z)^p \log(f(z)^p)$ is integrable with respect to counting measure. -/
theorem integrable_rpow_mul_log_rpow_of_support_finite {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.Integrable
      (fun z : Fin n → ℤ ↦ (f z ^ p) * Real.log (f z ^ p))
      MeasureTheory.Measure.count := by
  refine integrable_count_of_support_finite (hf.subset fun z hz ↦ ?_)
  rw [Function.mem_support] at hz ⊢
  intro hfz
  exact hz (by simp [hfz, Real.zero_rpow hp.ne'])

/-- Discrete Jensen / entropy-norm interpolation inequality on $\mathbb{Z}^n$ ($n \ge 2$, $p > 0$):
for any nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ with
$\|f\|_p = 1$,
$$(1/n + 1/p - 1) \int_{\mathbb{Z}^n} f(z)^p \log(f(z)^p)\,dz \le \log \|f\|_{n/(n-1)}.$$ -/
theorem mul_integral_rpow_log_le_log_lpNorm {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p)
        ∂MeasureTheory.Measure.count) ≤
      Real.log
        (MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
          MeasureTheory.Measure.count) := by
  classical
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hq : 0 < q := div_pos hn_pos hn1_pos
  let S : Finset (Fin n → ℤ) := hf.toFinset
  have hsupp : f.support ⊆ ↑S := by simp [S]
  have hf_pos : ∀ z ∈ S, 0 < f z := fun z hz ↦
    lt_of_le_of_ne (hf0 z) (Ne.symm (Function.mem_support.mp (hf.mem_toFinset.mp hz)))
  let w : (Fin n → ℤ) → ℝ := fun z ↦ f z ^ p
  have hw_pos : ∀ z ∈ S, 0 < w z := fun z hz ↦ Real.rpow_pos_of_pos (hf_pos z hz) p
  have hw_sum : ∑ z ∈ S, w z = 1 := by
    rw [← Real.one_rpow p, ← hnorm, lpNorm_count_rpow_eq_sum hp hsupp]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [abs_of_nonneg (hf0 z)]
  let α : ℝ := ((n : ℝ) - (n : ℝ) * p + p) / ((n : ℝ) - 1)
  let g : (Fin n → ℤ) → ℝ := fun z ↦ f z ^ α
  have hg_pos : ∀ z ∈ S, 0 < g z := fun z hz ↦ Real.rpow_pos_of_pos (hf_pos z hz) α
  have h_amgm : ∏ z ∈ S, g z ^ w z ≤ ∑ z ∈ S, w z * g z :=
    Real.geom_mean_le_arith_mean_weighted S w g (fun z hz ↦ (hw_pos z hz).le) hw_sum
      (fun z hz ↦ (hg_pos z hz).le)
  have hprod_pos : 0 < ∏ z ∈ S, g z ^ w z :=
    Finset.prod_pos fun z hz ↦ Real.rpow_pos_of_pos (hg_pos z hz) (w z)
  have hwg_eq : ∑ z ∈ S, w z * g z = ∑ z ∈ S, |f z| ^ q := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hexp : p + α = q := by
      dsimp only [α, q]
      field_simp
      ring
    rw [abs_of_nonneg (hf0 z), ← hexp, Real.rpow_add (hf_pos z hz)]
  have hsum_pos : 0 < ∑ z ∈ S, w z * g z := lt_of_lt_of_le hprod_pos h_amgm
  have hlog_le : Real.log (∏ z ∈ S, g z ^ w z) ≤ Real.log (∑ z ∈ S, w z * g z) :=
    Real.log_le_log hprod_pos h_amgm
  have hsupp_ent : (fun z : Fin n → ℤ ↦ (f z ^ p) * Real.log (f z ^ p)).support ⊆ ↑S := by
    intro z hz
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro hfz
    exact hz (by simp [hfz, Real.zero_rpow hp.ne'])
  have hlhs :
      (1 / (n : ℝ) + 1 / p - 1) *
        (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p) ∂MeasureTheory.Measure.count) =
        (1 / q) * Real.log (∏ z ∈ S, g z ^ w z) := by
    rw [integral_count_eq_sum_of_support_subset hsupp_ent, Finset.mul_sum,
      Real.log_prod fun z hz ↦ (Real.rpow_pos_of_pos (hg_pos z hz) (w z)).ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Real.log_rpow (hg_pos z hz), Real.log_rpow (hf_pos z hz), Real.log_rpow (hf_pos z hz)]
    dsimp only [w, q, α]
    field_simp
    ring
  have hrhs :
      Real.log (MeasureTheory.lpNorm f (ENNReal.ofReal q) MeasureTheory.Measure.count) =
        (1 / q) * Real.log (∑ z ∈ S, w z * g z) := by
    rw [lpNorm_count_eq_sum_rpow_of_support_subset hq hsupp, ← hwg_eq, Real.log_rpow hsum_pos]
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hq.le)

/-- Exact evaluation of the scaled entropy functional on a normalized indicator
$|A|^{-1/p} \mathbf{1}_A$ for a finite nonempty set $A \subseteq \mathbb{Z}^n$ and $p > 0$. -/
theorem mul_integral_rpow_log_smul_indicator_eq {n : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ,
        ((((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ)) z ^ p) *
          Real.log
            ((((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ)) z ^ p)
        ∂MeasureTheory.Measure.count) =
      (1 - 1 / (n : ℝ) - 1 / p) * Real.log (A.ncard : ℝ) := by
  classical
  have hpos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hA).mpr hAne)
  let f : (Fin n → ℤ) → ℝ :=
    ((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ)
  let S : Finset (Fin n → ℤ) := hA.toFinset
  have hsupp : (fun z : Fin n → ℤ ↦ (f z ^ p) * Real.log (f z ^ p)).support ⊆ ↑S := by
    intro z hz
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hzA
    exact hz (by simp [f, Set.indicator_of_notMem hzA, Real.zero_rpow hp.ne'])
  change (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p) ∂MeasureTheory.Measure.count) =
      (1 - 1 / (n : ℝ) - 1 / p) * Real.log (A.ncard : ℝ)
  rw [integral_count_eq_sum_of_support_subset hsupp]
  have hterm : ∀ z ∈ S, (f z ^ p) * Real.log (f z ^ p) =
      (A.ncard : ℝ)⁻¹ * (-Real.log (A.ncard : ℝ)) := fun z hz ↦ by
    have hzA : z ∈ A := hA.mem_toFinset.mp hz
    have hfp : f z ^ p = (A.ncard : ℝ)⁻¹ := by
      simp only [f, Pi.smul_apply, Set.indicator_of_mem hzA, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← Real.rpow_mul hpos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
    rw [hfp, Real.log_inv]
  have hcard : (S.card : ℝ) = (A.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card A hA]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  have hint_val :
      (A.ncard : ℝ) * ((A.ncard : ℝ)⁻¹ * -Real.log (A.ncard : ℝ)) = -Real.log (A.ncard : ℝ) := by
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hint_val]
  ring

/-- Exact evaluation of $\log \||A|^{-1/p} \mathbf{1}_A\|_{n/(n-1)}$ for a finite nonempty set
$A \subseteq \mathbb{Z}^n$ in dimension $n \ge 2$ with $p > 0$. -/
theorem log_lpNorm_smul_indicator_eq {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty) :
    Real.log
      (MeasureTheory.lpNorm
        (((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ))
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) MeasureTheory.Measure.count) =
      (1 - 1 / (n : ℝ) - 1 / p) * Real.log (A.ncard : ℝ) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hq : 0 < q := div_pos hn_pos hn1_pos
  have hpos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hA).mpr hAne)
  have hc_nonneg : 0 ≤ (A.ncard : ℝ) ^ (-(1 / p)) := Real.rpow_nonneg hpos.le _
  rw [MeasureTheory.lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc_nonneg,
    lpNorm_indicator_one_count hq hA, ← Real.rpow_add hpos, Real.log_rpow hpos]
  congr 1
  dsimp only [q]
  field_simp
  ring

/-- Normalized indicators $|A|^{-1/p} \mathbf{1}_A$ of finite nonempty sets $A \subseteq
\mathbb{Z}^n$ ($n \ge 2$, $p > 0$) attain equality in `mul_integral_rpow_log_le_log_lpNorm`. -/
theorem mul_integral_rpow_log_eq_log_lpNorm_smul_indicator {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ,
        ((((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ)) z ^ p) *
          Real.log
            ((((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ)) z ^ p)
        ∂MeasureTheory.Measure.count) =
      Real.log
        (MeasureTheory.lpNorm
          (((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ))
          (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) MeasureTheory.Measure.count) := by
  rw [mul_integral_rpow_log_smul_indicator_eq hp hA hAne,
    log_lpNorm_smul_indicator_eq hn hp hA hAne]

end EntropyInterpolation

/-! ### Equal-weight AM-GM with strict equality characterization -/

section EqualWeightAmGm

/-- Equal-weight arithmetic-geometric mean inequality on `Fin n` for $n \ge 1$:
$\prod_{i=1}^n a_i^{1/n} \le \frac{1}{n} \sum_{i=1}^n a_i$ for nonnegative reals $a_i \ge 0$. -/
theorem prod_rpow_inv_card_le_inv_mul_sum {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (∏ i : Fin n, a i ^ (1 / (n : ℝ))) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, a i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let w : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by simp [w, hn_pos.ne']
  calc
    (∏ i : Fin n, a i ^ (1 / (n : ℝ))) = ∏ i ∈ Finset.univ, a i ^ w i := rfl
    _ ≤ ∑ i ∈ Finset.univ, w i * a i :=
        Real.geom_mean_le_arith_mean_weighted Finset.univ w a hw_nonneg hw_sum (fun i _ ↦ ha i)
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, a i := (Finset.mul_sum Finset.univ a (1 / (n : ℝ))).symm

/-- Equality characterization for the equal-weight AM-GM inequality on `Fin n` ($n \ge 1$) for
strictly positive reals $a_i > 0$: $\prod_{i=1}^n a_i^{1/n} = \frac{1}{n} \sum_{i=1}^n a_i$ holds
if and only if $a_i = a_j$ for all $i, j$. -/
theorem prod_rpow_inv_card_eq_inv_mul_sum_iff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    (∏ i : Fin n, a i ^ (1 / (n : ℝ))) = (1 / (n : ℝ)) * ∑ i : Fin n, a i ↔
      ∀ i j : Fin n, a i = a j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let w : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < w i := fun _ _ ↦ one_div_pos.mpr hn_pos
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by simp [w, hn_pos.ne']
  rw [Finset.mul_sum]
  exact (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w a hw_pos hw_sum
    fun i _ ↦ (ha i).le).trans ⟨fun h i j ↦ h i (Finset.mem_univ i) j (Finset.mem_univ j),
    fun h i _ j _ ↦ h i j⟩

end EqualWeightAmGm

/-! ### Coordinate-slice maximum vs discrete partial-derivative $L^1$ bound and rigidity -/

section SliceMaxVsLatticePartial

/-- Pointwise bound $|f|_i(w) \le \frac{1}{2} \int_{\mathbb{Z}} |\partial_i f(\mathrm{coordInsert}
\;i\;w\;t)|\,dt$ along every coordinate line over $w \in \mathbb{Z}^{\{j \ne i\}}$ for any finitely
supported $f : \mathbb{Z}^n \to \mathbb{R}$. -/
theorem coordMax_abs_le_half_integral_latticePartial {n : ℕ} (i : Fin n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (w : {j : Fin n // j ≠ i} → ℤ) :
    coordMax i (fun z ↦ |f z|) w ≤
      (1 / 2 : ℝ) *
        ∫ t : ℤ, |latticePartial i f (coordInsert i w t)| ∂MeasureTheory.Measure.count := by
  have habs_fin : (fun z : Fin n → ℤ ↦ |f z|).support.Finite :=
    hf.subset fun z hz ↦ by simpa using hz
  obtain ⟨t₀, ht₀⟩ := exists_coordInsert_eq_coordMax i habs_fin w
  rw [← ht₀]
  have hinj : Function.Injective (coordInsert i w) := fun t₁ t₂ h ↦ by
    rw [← coordInsert_apply_self i w t₁, ← coordInsert_apply_self i w t₂, h]
  have hg_fin : (fun t : ℤ ↦ f (coordInsert i w t)).support.Finite := hf.preimage hinj.injOn
  have hbound := abs_le_half_integral_abs_sub_succ hg_fin t₀
  have hcongr :
      (fun t : ℤ ↦ |f (coordInsert i w (t + 1)) - f (coordInsert i w t)|) =
        fun t : ℤ ↦ |latticePartial i f (coordInsert i w t)| := by
    ext t
    rw [coordInsert_add_eq_add_single, latticePartial_apply]
  rwa [hcongr] at hbound

private lemma lpNorm_one_coordMax_abs_eq_integral {n : ℕ} (i : Fin n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.lpNorm (coordMax i (fun z ↦ |f z|)) 1 MeasureTheory.Measure.count =
      ∫ w : {j : Fin n // j ≠ i} → ℤ,
        coordMax i (fun z ↦ |f z|) w ∂MeasureTheory.Measure.count := by
  classical
  have habs_fin : (fun z : Fin n → ℤ ↦ |f z|).support.Finite :=
    hf.subset fun z hz ↦ by simpa using hz
  have hc_fin : (coordMax i (fun z ↦ |f z|)).support.Finite :=
    support_coordMax_finite i habs_fin
  let S : Finset ({j : Fin n // j ≠ i} → ℤ) := hc_fin.toFinset
  rw [← ENNReal.ofReal_one,
    lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one (s := S) (by simp [S]),
    integral_count_eq_sum_of_support_subset (s := S) (by simp [S]), div_self one_ne_zero,
    Real.rpow_one]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Real.rpow_one, abs_of_nonneg (coordMax_nonneg i habs_fin w)]

private lemma integrable_prod_abs_latticePartial {n : ℕ} (i : Fin n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.Integrable
      (fun p : ({j : Fin n // j ≠ i} → ℤ) × ℤ ↦
        |latticePartial i f (coordInsert i p.1 p.2)|)
      (MeasureTheory.Measure.count.prod MeasureTheory.Measure.count) := by
  have hp_fin : (fun z : Fin n → ℤ ↦ |latticePartial i f z|).support.Finite :=
    (support_latticePartial_finite i hf).subset fun z hz ↦ by simpa using hz
  have hint : MeasureTheory.Integrable (fun z : Fin n → ℤ ↦ |latticePartial i f z|)
      MeasureTheory.Measure.count :=
    integrable_count_of_support_finite hp_fin
  have hcomp := ((measurePreserving_coordSplitEquiv_symm i).integrable_comp_emb
    (coordSplitMeasurableEquiv i).symm.measurableEmbedding).mpr hint
  simpa only [Function.comp_def, coordSplitEquiv_symm_apply] using hcomp

private lemma lpNorm_one_latticePartial_eq_integral_slice {n : ℕ} (i : Fin n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count =
      ∫ w : {j : Fin n // j ≠ i} → ℤ,
        (∫ t : ℤ, |latticePartial i f (coordInsert i w t)| ∂MeasureTheory.Measure.count)
        ∂MeasureTheory.Measure.count := by
  classical
  have hp_fin : (latticePartial i f).support.Finite := support_latticePartial_finite i hf
  let S : Finset (Fin n → ℤ) := hp_fin.toFinset
  have hsupp_abs : (fun z : Fin n → ℤ ↦ |latticePartial i f z|).support ⊆ ↑S := by
    intro z hz
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    simpa using hz
  have hlp :
      MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count =
        ∫ z : Fin n → ℤ, |latticePartial i f z| ∂MeasureTheory.Measure.count := by
    rw [← ENNReal.ofReal_one,
      lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one (s := S) (by simp [S]),
      integral_count_eq_sum_of_support_subset hsupp_abs, div_self one_ne_zero, Real.rpow_one]
    exact Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _
  rw [hlp,
    ← (measurePreserving_coordSplitEquiv_symm i).integral_comp
      (coordSplitMeasurableEquiv i).symm.measurableEmbedding
      (fun z : Fin n → ℤ ↦ |latticePartial i f z|)]
  simp only [coordSplitEquiv_symm_apply]
  exact MeasureTheory.integral_prod _ (integrable_prod_abs_latticePartial i hf)

/-- Counting-measure $L^1$ bound $\||f|_i\|_1 \le \frac{1}{2} \|\partial_i f\|_1$ for any finitely
supported function $f : \mathbb{Z}^n \to \mathbb{R}$ and coordinate $i : \mathrm{Fin}\,n$. -/
theorem lpNorm_one_coordMax_abs_le_half_lpNorm_one_latticePartial {n : ℕ} (i : Fin n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.lpNorm (coordMax i (fun z ↦ |f z|)) 1 MeasureTheory.Measure.count ≤
      (1 / 2 : ℝ) * MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count := by
  have habs_fin : (fun z : Fin n → ℤ ↦ |f z|).support.Finite :=
    hf.subset fun z hz ↦ by simpa using hz
  have hF_int : MeasureTheory.Integrable (coordMax i (fun z ↦ |f z|))
      MeasureTheory.Measure.count :=
    integrable_count_of_support_finite (support_coordMax_finite i habs_fin)
  have hG_int : MeasureTheory.Integrable
      (fun w : {j : Fin n // j ≠ i} → ℤ ↦
        ∫ t : ℤ, |latticePartial i f (coordInsert i w t)| ∂MeasureTheory.Measure.count)
      MeasureTheory.Measure.count :=
    (integrable_prod_abs_latticePartial i hf).integral_prod_left
  rw [lpNorm_one_coordMax_abs_eq_integral i hf, lpNorm_one_latticePartial_eq_integral_slice i hf,
    ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono hF_int (hG_int.const_mul (1 / 2))
    (coordMax_abs_le_half_integral_latticePartial i hf)

/-- Slicewise saturation under $L^1$ equality: if $\||f|_i\|_1 = \frac{1}{2} \|\partial_i f\|_1$
for a finitely supported $f : \mathbb{Z}^n \to \mathbb{R}$, then along the $i$-th coordinate line
through every $z \in \mathbb{Z}^n$ the slice maximum $|f|_i(\mathrm{coordDrop}\;i\;z)$ equals half
the one-dimensional discrete total variation of $k \mapsto f(\mathrm{update}\;z\;i\;k)$. -/
theorem coordMax_abs_eq_half_integral_of_lpNorm_eq {n : ℕ} (i : Fin n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite)
    (heq :
      MeasureTheory.lpNorm (coordMax i (fun z ↦ |f z|)) 1 MeasureTheory.Measure.count =
        (1 / 2 : ℝ) * MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count)
    (z : Fin n → ℤ) :
    coordMax i (fun x ↦ |f x|) (coordDrop i z) =
      (1 / 2 : ℝ) *
        ∫ k : ℤ,
          |f (Function.update z i (k + 1)) - f (Function.update z i k)|
            ∂MeasureTheory.Measure.count := by
  have habs_fin : (fun x : Fin n → ℤ ↦ |f x|).support.Finite :=
    hf.subset fun x hx ↦ by simpa using hx
  have hF_int : MeasureTheory.Integrable (coordMax i (fun x ↦ |f x|))
      MeasureTheory.Measure.count :=
    integrable_count_of_support_finite (support_coordMax_finite i habs_fin)
  have hG_int : MeasureTheory.Integrable
      (fun w : {j : Fin n // j ≠ i} → ℤ ↦
        ∫ t : ℤ, |latticePartial i f (coordInsert i w t)| ∂MeasureTheory.Measure.count)
      MeasureTheory.Measure.count :=
    (integrable_prod_abs_latticePartial i hf).integral_prod_left
  let H : ({j : Fin n // j ≠ i} → ℤ) → ℝ := fun w ↦
    (1 / 2 : ℝ) *
      ∫ t : ℤ, |latticePartial i f (coordInsert i w t)| ∂MeasureTheory.Measure.count
  have hH_int : MeasureTheory.Integrable H MeasureTheory.Measure.count := hG_int.const_mul (1 / 2)
  have hint_eq :
      (∫ w : {j : Fin n // j ≠ i} → ℤ,
        coordMax i (fun x ↦ |f x|) w ∂MeasureTheory.Measure.count) =
        ∫ w : {j : Fin n // j ≠ i} → ℤ, H w ∂MeasureTheory.Measure.count := by
    rw [← lpNorm_one_coordMax_abs_eq_integral i hf, heq,
      lpNorm_one_latticePartial_eq_integral_slice i hf, ← MeasureTheory.integral_const_mul]
  have hdiff_zero :
      (∫ w : {j : Fin n // j ≠ i} → ℤ,
        (H w - coordMax i (fun x ↦ |f x|) w) ∂MeasureTheory.Measure.count) = 0 := by
    rw [MeasureTheory.integral_sub hH_int hF_int, hint_eq, sub_self]
  have hdiff_nonneg : ∀ w : {j : Fin n // j ≠ i} → ℤ,
      0 ≤ H w - coordMax i (fun x ↦ |f x|) w :=
    fun w ↦ sub_nonneg.mpr (coordMax_abs_le_half_integral_latticePartial i hf w)
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg hdiff_nonneg
    (hH_int.sub hF_int)).mp hdiff_zero
  have hpt : coordMax i (fun x ↦ |f x|) (coordDrop i z) = H (coordDrop i z) :=
    (sub_eq_zero.mp (MeasureTheory.Measure.ae_count_iff.mp hae (coordDrop i z))).symm
  rw [hpt]
  dsimp only [H]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [latticePartial_apply, ← coordInsert_add_eq_add_single, coordInsert_coordDrop_eq_update,
    coordInsert_coordDrop_eq_update]

end SliceMaxVsLatticePartial

end Papers.arxiv_2511_00393
