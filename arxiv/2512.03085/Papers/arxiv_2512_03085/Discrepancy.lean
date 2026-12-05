module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Grieshop, "Explicit constants for
   Fejer-type smoothing on finite cyclic groups", arXiv:2512.03085 (v1),
   https://arxiv.org/abs/2512.03085v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03085.Kernel

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# $L^2 \to L^\infty$ Smoothing Bound and Smoothed Discrepancy on `ZMod N`

Formalizes Section 5 and the concrete parameter regime of Section 6 of Justin Grieshop,
*Explicit constants for Fejér-type smoothing on finite cyclic groups* (`arXiv:2512.03085v1`):

1. **$L^2 \to L^\infty$ estimate**: proves the pointwise and
   $\ell^\infty(\mathbb{Z}/N\mathbb{Z})$ bounds
   $\|f * F_r\|_\infty \le \|f\|_2 \|F_r\|_2 \le \sqrt{\frac{5}{3}}\, r^{-1/2} \|f\|_2$
   for all $1 \le r \le \lfloor N/2 \rfloor$ and $f : \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$.
2. **Mean-zero indicator deviation $f_A$**: defines
   $f_A(n) := \mathbf{1}_A(n) - |A|/N$ for a finite subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$,
   verifies $\sum_{n \in \mathbb{Z}/N\mathbb{Z}} f_A(n) = 0$ (`IsMeanZero`), computes
   $\|f_A\|_2^2 = |A|(1 - |A|/N)^2 + (N - |A|)(|A|/N)^2 = |A|(N - |A|)/N$, and deduces
   $\|f_A\|_2 \le \sqrt{N}/2$.
3. **Smoothed discrepancy bound**: bounds
   $g_A := f_A * F_r$ by
   $|g_A(n)| \le \sqrt{\frac{5}{3}}\, r^{-1/2} \|f_A\|_2 \le \sqrt{\frac{5}{12}}\, r^{-1/2} N^{1/2}$
   and reformulates this in terms of the smoothed local density
   $\sum_{m \in \mathbb{Z}/N\mathbb{Z}} \mathbf{1}_A(n - m) F_r(m) - |A|/N$.
4. **Intended-domain instantiation**: verifies joint satisfiability of all hypotheses on
   $N = 101$, $r \in \{5, 10, 20\}$, and a $50$-element subset $A \subset \mathbb{Z}/101\mathbb{Z}$.

## Main declarations

* `toLInf`: canonical embedding of `ZMod N → ℂ` into `WithLp ⊤ (ZMod N → ℂ)` ($\ell^\infty$).
* `norm_cyclicConv_fejerKernelC_apply_le`, `norm_cyclicConv_fejerKernelC_apply_le_const`,
  `norm_toLInf_cyclicConv_fejerKernelC_le`: Theorem 5.1 $L^2 \to L^\infty$ estimates.
* `indicatorDeviation`, `indicatorDeviationC`, `indicatorDeviationL2`,
  `sum_indicatorDeviation`, `isMeanZero_indicatorDeviationC`,
  `norm_indicatorDeviationL2_sq_eq_split`, `norm_indicatorDeviationL2_sq`,
  `norm_indicatorDeviationL2_le`: mean-zero indicator deviation $f_A$ and its $\ell^2$ norm.
* `smoothedIndicatorDeviation`, `norm_smoothedIndicatorDeviation_le_mul_norm`,
  `norm_smoothedIndicatorDeviation_le`, `smoothedLocalDensity`,
  `abs_smoothedLocalDensity_sub_density_le`: Corollary 5.2 smoothed discrepancy bounds.
* `exampleSubset`, `exampleSubset_card`, `example_smoothedDiscrepancy_bound`,
  `example_smoothedDiscrepancy_regime`: Section 6 parameter regime instantiation.

## Source correspondence

* `main3.tex` (`arXiv:2512.03085v1`):
  - `\label{thm:L2-Linfty}` (`main3.tex:296-302`): `toLInf`,
    `norm_cyclicConv_fejerKernelC_apply_le`, `norm_cyclicConv_fejerKernelC_apply_le_const`,
    `norm_toLInf_cyclicConv_fejerKernelC_le`.
  - Indicator deviation identity and bound (`main3.tex:316-328`): `indicatorDeviation`,
    `indicatorDeviationC`, `indicatorDeviationL2`, `sum_indicatorDeviation`,
    `isMeanZero_indicatorDeviationC`, `norm_indicatorDeviationL2_sq_eq_split`,
    `norm_indicatorDeviationL2_sq`, `norm_indicatorDeviationL2_le`.
  - `\label{cor:smoothed-discrepancy}` (`main3.tex:332-347`): `smoothedIndicatorDeviation`,
    `smoothedIndicatorDeviation_apply`, `norm_smoothedIndicatorDeviation_le_mul_norm`,
    `norm_smoothedIndicatorDeviation_le`, `smoothedLocalDensity`,
    `smoothedLocalDensity_sub_density_eq`, `abs_smoothedLocalDensity_sub_density_le`.
  - Concrete parameter sanity check (`main3.tex:367-372`): `exampleSubset_card`,
    `example_smoothedDiscrepancy_bound`, `example_smoothedDiscrepancy_regime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03085

open scoped BigOperators InnerProductSpace ZMod

/-! ### Section 5: $L^2 \to L^\infty$ Estimate for Smoothing by $F_r$ -/

section L2ToLInf

/-- Canonical embedding of a complex-valued function `g : ZMod N → ℂ` into the $\ell^\infty$
space `WithLp ⊤ (ZMod N → ℂ)`. -/
noncomputable def toLInf {N : ℕ} (g : ZMod N → ℂ) : WithLp ⊤ (ZMod N → ℂ) :=
  WithLp.toLp ⊤ g

/-- Definitional formula for `toLInf`. -/
theorem toLInf_def {N : ℕ} (g : ZMod N → ℂ) :
    toLInf g = WithLp.toLp ⊤ g := by rfl

/-- Pointwise evaluation of `toLInf`. -/
@[simp, grind =]
theorem toLInf_apply {N : ℕ} (g : ZMod N → ℂ) (n : ZMod N) :
    toLInf g n = g n := by rfl

variable {N : ℕ} [NeZero N]

/-- Pointwise Cauchy--Schwarz bound for circular convolution with $F_r$:
$|(f * F_r)(n)| \le \|f\|_2 \|F_r\|_2$ for every $n \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem norm_cyclicConv_fejerKernelC_apply_le (r : ℕ) (f : ZMod N → ℂ) (n : ZMod N) :
    ‖ZMod.cyclicConv f (fejerKernelC N r) n‖ ≤ ‖toL2 f‖ * ‖fejerKernelL2 N r‖ := by
  have hshift_sq : ∑ m : ZMod N, ‖f (n - m)‖ ^ 2 = ∑ m : ZMod N, ‖f m‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.subLeft n) (fun m ↦ ‖f (n - m)‖ ^ 2) (fun m ↦ ‖f m‖ ^ 2)
      fun _ ↦ rfl
  have hcs :
      ∑ m : ZMod N, ‖f (n - m)‖ * ‖fejerKernelC N r m‖ ≤
        Real.sqrt (∑ m : ZMod N, ‖f (n - m)‖ ^ 2) *
          Real.sqrt (∑ m : ZMod N, ‖fejerKernelC N r m‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun m ↦ ‖f (n - m)‖)
      (fun m ↦ ‖fejerKernelC N r m‖)
  calc
    ‖ZMod.cyclicConv f (fejerKernelC N r) n‖
      = ‖∑ m : ZMod N, f (n - m) * fejerKernelC N r m‖ := by
          rw [cyclicConv_eq_sum_sub]
    _ ≤ ∑ m : ZMod N, ‖f (n - m) * fejerKernelC N r m‖ := norm_sum_le _ _
    _ = ∑ m : ZMod N, ‖f (n - m)‖ * ‖fejerKernelC N r m‖ := by
          refine Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
    _ ≤ Real.sqrt (∑ m : ZMod N, ‖f (n - m)‖ ^ 2) *
          Real.sqrt (∑ m : ZMod N, ‖fejerKernelC N r m‖ ^ 2) := hcs
    _ = Real.sqrt (∑ m : ZMod N, ‖f m‖ ^ 2) *
          Real.sqrt (∑ m : ZMod N, ‖fejerKernelC N r m‖ ^ 2) := by
          rw [hshift_sq]
    _ = ‖toL2 f‖ * ‖fejerKernelL2 N r‖ := by
          rw [fejerKernelL2_def, realToL2_def, norm_toL2_eq_sqrt_sum, norm_toL2_eq_sqrt_sum]
          simp only [fejerKernelC_apply]

/-- Pointwise explicit-constant $L^2 \to L^\infty$ bound for smoothing by $F_r$:
$|(f * F_r)(n)| \le \sqrt{\frac{5}{3}}\, r^{-1/2} \|f\|_2$ for $1 \le r \le \lfloor N/2 \rfloor$. -/
theorem norm_cyclicConv_fejerKernelC_apply_le_const {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (f : ZMod N → ℂ) (n : ZMod N) :
    ‖ZMod.cyclicConv f (fejerKernelC N r) n‖ ≤
      Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * ‖toL2 f‖ := by
  calc
    ‖ZMod.cyclicConv f (fejerKernelC N r) n‖
      ≤ ‖toL2 f‖ * ‖fejerKernelL2 N r‖ := norm_cyclicConv_fejerKernelC_apply_le r f n
    _ ≤ ‖toL2 f‖ * (Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (norm_fejerKernelL2_le hr1 hr2) (norm_nonneg _)
    _ = Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * ‖toL2 f‖ := by ring

/-- Explicit $L^2 \to L^\infty$ estimate on `WithLp ⊤ (ZMod N → ℂ)`:
$\|f * F_r\|_\infty \le \|f\|_2 \|F_r\|_2 \le \sqrt{\frac{5}{3}}\, r^{-1/2} \|f\|_2$
for $1 \le r \le \lfloor N/2 \rfloor$. -/
theorem norm_toLInf_cyclicConv_fejerKernelC_le {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (f : ZMod N → ℂ) :
    ‖toLInf (ZMod.cyclicConv f (fejerKernelC N r))‖ ≤ ‖toL2 f‖ * ‖fejerKernelL2 N r‖ ∧
      ‖toL2 f‖ * ‖fejerKernelL2 N r‖ ≤
        Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * ‖toL2 f‖ := by
  refine ⟨?_, ?_⟩
  · rw [toLInf_def, PiLp.norm_eq_ciSup]
    exact ciSup_le fun n ↦ norm_cyclicConv_fejerKernelC_apply_le r f n
  · calc
      ‖toL2 f‖ * ‖fejerKernelL2 N r‖
        ≤ ‖toL2 f‖ * (Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (norm_fejerKernelL2_le hr1 hr2) (norm_nonneg _)
      _ = Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * ‖toL2 f‖ := by ring

end L2ToLInf

/-! ### Mean-Zero Indicator Deviation and Smoothed Discrepancy -/

section SmoothedDiscrepancy

/-- Real-valued mean-zero deviation function $f_A(n) := \mathbf{1}_A(n) - \frac{|A|}{N}$
for a subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def indicatorDeviation {N : ℕ} (A : Finset (ZMod N)) (n : ZMod N) : ℝ :=
  (if n ∈ A then 1 else 0) - (A.card : ℝ) / (N : ℝ)

/-- Definitional formula for `indicatorDeviation`. -/
theorem indicatorDeviation_def {N : ℕ} (A : Finset (ZMod N)) (n : ZMod N) :
    indicatorDeviation A n = (if n ∈ A then 1 else 0) - (A.card : ℝ) / (N : ℝ) := by rfl

/-- Pointwise evaluation of `indicatorDeviation`. -/
@[simp, grind =]
theorem indicatorDeviation_apply {N : ℕ} (A : Finset (ZMod N)) (n : ZMod N) :
    indicatorDeviation A n = (if n ∈ A then 1 else 0) - (A.card : ℝ) / (N : ℝ) := by rfl

/-- Complex-valued mean-zero deviation function $f_A(n) := \mathbf{1}_A(n) - \frac{|A|}{N}$. -/
noncomputable def indicatorDeviationC {N : ℕ} (A : Finset (ZMod N)) (n : ZMod N) : ℂ :=
  (indicatorDeviation A n : ℂ)

/-- Definitional formula for `indicatorDeviationC`. -/
theorem indicatorDeviationC_def {N : ℕ} (A : Finset (ZMod N)) (n : ZMod N) :
    indicatorDeviationC A n = (indicatorDeviation A n : ℂ) := by rfl

/-- Pointwise evaluation of `indicatorDeviationC`. -/
@[simp, grind =]
theorem indicatorDeviationC_apply {N : ℕ} (A : Finset (ZMod N)) (n : ZMod N) :
    indicatorDeviationC A n = (indicatorDeviation A n : ℂ) := by rfl

/-- The indicator deviation $f_A$ viewed in `EuclideanSpace ℂ (ZMod N)`. -/
noncomputable def indicatorDeviationL2 {N : ℕ} (A : Finset (ZMod N)) :
    EuclideanSpace ℂ (ZMod N) :=
  realToL2 (indicatorDeviation A)

/-- Definitional formula for `indicatorDeviationL2`. -/
theorem indicatorDeviationL2_def {N : ℕ} (A : Finset (ZMod N)) :
    indicatorDeviationL2 A = realToL2 (indicatorDeviation A) := by rfl

/-- Pointwise evaluation of `indicatorDeviationL2`. -/
@[simp, grind =]
theorem indicatorDeviationL2_apply {N : ℕ} (A : Finset (ZMod N)) (n : ZMod N) :
    indicatorDeviationL2 A n = (indicatorDeviation A n : ℂ) := by
  rw [indicatorDeviationL2_def, realToL2_apply]

variable {N : ℕ} [NeZero N]

/-- Total sum of $f_A$ vanishes: $\sum_{n \in \mathbb{Z}/N\mathbb{Z}} f_A(n) = 0$. -/
theorem sum_indicatorDeviation (A : Finset (ZMod N)) :
    ∑ n : ZMod N, indicatorDeviation A n = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [indicatorDeviation_apply, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp [hN]
  ring

/-- The complex indicator deviation $f_A$ has mean zero on `ZMod N`. -/
theorem isMeanZero_indicatorDeviationC (A : Finset (ZMod N)) :
    IsMeanZero (indicatorDeviationC A) := by
  rw [isMeanZero_def, cyclicMean_apply]
  simp_rw [indicatorDeviationC_apply, ← Complex.ofReal_sum, sum_indicatorDeviation A,
    Complex.ofReal_zero, mul_zero]

/-- Two-region expansion of the squared $\ell^2$ norm of $f_A$:
$\|f_A\|_2^2 = |A|\left(1 - \frac{|A|}{N}\right)^2 + (N - |A|)\left(\frac{|A|}{N}\right)^2$. -/
theorem norm_indicatorDeviationL2_sq_eq_split (A : Finset (ZMod N)) :
    ‖indicatorDeviationL2 A‖ ^ 2 =
      (A.card : ℝ) * (1 - (A.card : ℝ) / (N : ℝ)) ^ 2 +
        ((N - A.card : ℕ) : ℝ) * ((A.card : ℝ) / (N : ℝ)) ^ 2 := by
  rw [indicatorDeviationL2_def, norm_realToL2_sq_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : ZMod N ↦ n ∈ A)]
  have hmem :
      ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ n ∈ A), indicatorDeviation A n ^ 2 =
        (A.card : ℝ) * (1 - (A.card : ℝ) / (N : ℝ)) ^ 2 := by
    have hcongr :
        ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ n ∈ A), indicatorDeviation A n ^ 2 =
          ∑ _n ∈ Finset.univ.filter (fun n : ZMod N ↦ n ∈ A),
            (1 - (A.card : ℝ) / (N : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      simp [indicatorDeviation_apply, hn]
    rw [hcongr, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
  have hnotmem :
      ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ n ∉ A), indicatorDeviation A n ^ 2 =
        ((N - A.card : ℕ) : ℝ) * ((A.card : ℝ) / (N : ℝ)) ^ 2 := by
    have hcongr :
        ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ n ∉ A), indicatorDeviation A n ^ 2 =
          ∑ _n ∈ Finset.univ.filter (fun n : ZMod N ↦ n ∉ A),
            ((A.card : ℝ) / (N : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      simp only [indicatorDeviation_apply, hn, ↓reduceIte, zero_sub, neg_sq]
    have hcard : (Finset.univ.filter (fun n : ZMod N ↦ n ∉ A)).card = N - A.card := by
      rw [Finset.filter_not, Finset.card_sdiff]
      simp [Finset.card_univ, ZMod.card]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hmem, hnotmem]

/-- Closed-form squared $\ell^2$ norm of $f_A$:
$\|f_A\|_2^2 = \frac{|A|(N - |A|)}{N}$. -/
theorem norm_indicatorDeviationL2_sq (A : Finset (ZMod N)) :
    ‖indicatorDeviationL2 A‖ ^ 2 =
      (A.card : ℝ) * ((N : ℝ) - (A.card : ℝ)) / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcard_le : A.card ≤ N := by
    simpa [ZMod.card] using Finset.card_le_univ A
  rw [norm_indicatorDeviationL2_sq_eq_split, Nat.cast_sub hcard_le]
  field_simp [hN]
  ring

/-- Uniform upper bound $\|f_A\|_2 \le \frac{\sqrt{N}}{2}$ for every subset
$A \subseteq \mathbb{Z}/N\mathbb{Z}$. -/
theorem norm_indicatorDeviationL2_le (A : Finset (ZMod N)) :
    ‖indicatorDeviationL2 A‖ ≤ Real.sqrt (N : ℝ) / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq_le : ‖indicatorDeviationL2 A‖ ^ 2 ≤ (N : ℝ) / 4 := by
    rw [norm_indicatorDeviationL2_sq, div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
    have hquad : 0 ≤ ((N : ℝ) - 2 * (A.card : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hle_sqrt : ‖indicatorDeviationL2 A‖ ≤ Real.sqrt ((N : ℝ) / 4) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsqrt4 : Real.sqrt ((N : ℝ) / 4) = Real.sqrt (N : ℝ) / 2 := by
    rw [Real.sqrt_div (Nat.cast_nonneg N), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rwa [hsqrt4] at hle_sqrt

/-- Smoothed indicator deviation $g_A := f_A * F_r$ on `ZMod N`. -/
noncomputable def smoothedIndicatorDeviation (A : Finset (ZMod N)) (r : ℕ) :
    ZMod N → ℂ :=
  ZMod.cyclicConv (indicatorDeviationC A) (fejerKernelC N r)

/-- Definitional formula for `smoothedIndicatorDeviation`. -/
theorem smoothedIndicatorDeviation_def (A : Finset (ZMod N)) (r : ℕ) :
    smoothedIndicatorDeviation A r =
      ZMod.cyclicConv (indicatorDeviationC A) (fejerKernelC N r) := by rfl

/-- Explicit circular convolution sum for $g_A(n)$:
$g_A(n) = \sum_{m \in \mathbb{Z}/N\mathbb{Z}}
\left(\mathbf{1}_A(n - m) - \frac{|A|}{N}\right) F_r(m)$. -/
theorem smoothedIndicatorDeviation_apply (A : Finset (ZMod N)) (r : ℕ) (n : ZMod N) :
    smoothedIndicatorDeviation A r n =
      ∑ m : ZMod N,
        (((if n - m ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          fejerKernelC N r m := by
  rw [smoothedIndicatorDeviation_def, cyclicConv_eq_sum_sub]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [indicatorDeviationC_apply, indicatorDeviation_apply]

/-- Intermediate smoothed discrepancy bound in terms of $\|f_A\|_2$:
$|g_A(n)| \le \sqrt{\frac{5}{3}}\, r^{-1/2} \|f_A\|_2$ for $1 \le r \le \lfloor N/2 \rfloor$. -/
theorem norm_smoothedIndicatorDeviation_le_mul_norm {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (A : Finset (ZMod N)) (n : ZMod N) :
    ‖smoothedIndicatorDeviation A r n‖ ≤
      Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * ‖indicatorDeviationL2 A‖ := by
  rw [smoothedIndicatorDeviation_def, indicatorDeviationL2_def, realToL2_def]
  exact norm_cyclicConv_fejerKernelC_apply_le_const hr1 hr2 (indicatorDeviationC A) n

/-- Uniform smoothed discrepancy bound for indicator functions:
$|g_A(n)| \le \sqrt{\frac{5}{12}}\, r^{-1/2} N^{1/2}$ for $1 \le r \le \lfloor N/2 \rfloor$. -/
theorem norm_smoothedIndicatorDeviation_le {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (A : Finset (ZMod N)) (n : ZMod N) :
    ‖smoothedIndicatorDeviation A r n‖ ≤
      Real.sqrt (5 / 12) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hfac_nonneg : 0 ≤ Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hconst :
      Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (N : ℝ) / 2) =
        Real.sqrt (5 / 12) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsqrt_div : Real.sqrt (5 / 3) / 2 = Real.sqrt (5 / 12) := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h2, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      norm_num
    rw [Real.sqrt_eq_rpow (N : ℝ)]
    calc
      Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ) / 2)
        = (Real.sqrt (5 / 3) / 2) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = Real.sqrt (5 / 12) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hsqrt_div]
  calc
    ‖smoothedIndicatorDeviation A r n‖
      ≤ Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * ‖indicatorDeviationL2 A‖ :=
          norm_smoothedIndicatorDeviation_le_mul_norm hr1 hr2 A n
    _ ≤ Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (N : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (norm_indicatorDeviationL2_le A) hfac_nonneg
    _ = Real.sqrt (5 / 12) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := hconst

/-- Fejér-smoothed local density $\sum_{m \in \mathbb{Z}/N\mathbb{Z}} \mathbf{1}_A(n - m) F_r(m)$
of a subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ around $n$. -/
noncomputable def smoothedLocalDensity (A : Finset (ZMod N)) (r : ℕ) (n : ZMod N) : ℝ :=
  ∑ m : ZMod N, (if n - m ∈ A then 1 else 0) * fejerKernel N r m

/-- Definitional formula for `smoothedLocalDensity`. -/
theorem smoothedLocalDensity_def (A : Finset (ZMod N)) (r : ℕ) (n : ZMod N) :
    smoothedLocalDensity A r n =
      ∑ m : ZMod N, (if n - m ∈ A then 1 else 0) * fejerKernel N r m := by rfl

/-- Complex cast identity relating the smoothed local density deviation to $g_A(n)$
when $1 \le r \le \lfloor N/2 \rfloor$:
$\sum_{m \in \mathbb{Z}/N\mathbb{Z}} \mathbf{1}_A(n - m) F_r(m) - \frac{|A|}{N} = g_A(n)$. -/
theorem smoothedLocalDensity_sub_density_eq {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (A : Finset (ZMod N)) (n : ZMod N) :
    ((smoothedLocalDensity A r n - (A.card : ℝ) / (N : ℝ) : ℝ) : ℂ) =
      smoothedIndicatorDeviation A r n := by
  have hreal :
      smoothedLocalDensity A r n - (A.card : ℝ) / (N : ℝ) =
        ∑ m : ZMod N,
          ((if n - m ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / (N : ℝ)) * fejerKernel N r m := by
    rw [smoothedLocalDensity_def]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fejerKernel hr1 hr2, mul_one]
  rw [hreal, smoothedIndicatorDeviation_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.ofReal_mul, fejerKernelC_apply]

/-- Deviation of the Fejér-smoothed local density from the global density $|A|/N$:
$\left|\sum_{m \in \mathbb{Z}/N\mathbb{Z}} \mathbf{1}_A(n - m) F_r(m) - \frac{|A|}{N}\right|
\le \sqrt{\frac{5}{12}}\, r^{-1/2} N^{1/2}$ for $1 \le r \le \lfloor N/2 \rfloor$. -/
theorem abs_smoothedLocalDensity_sub_density_le {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (A : Finset (ZMod N)) (n : ZMod N) :
    |smoothedLocalDensity A r n - (A.card : ℝ) / (N : ℝ)| ≤
      Real.sqrt (5 / 12) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hnorm :
      |smoothedLocalDensity A r n - (A.card : ℝ) / (N : ℝ)| =
        ‖smoothedIndicatorDeviation A r n‖ := by
    rw [← smoothedLocalDensity_sub_density_eq hr1 hr2 A n, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact norm_smoothedIndicatorDeviation_le hr1 hr2 A n

end SmoothedDiscrepancy

/-! ### Intended-Domain Instantiation Check (Section 6 Parameter Regime) -/

section ConcreteCheck

/-- Concrete $50$-element subset of $\mathbb{Z}/101\mathbb{Z}$ matching the Section 6 parameter
regime ($N = 101$, $|A| = 50$). -/
def exampleSubset : Finset (ZMod 101) :=
  Finset.univ.filter fun n : ZMod 101 ↦ n.val < 50

/-- Verification that `exampleSubset` has cardinality $50$ inside $\mathbb{Z}/101\mathbb{Z}$. -/
theorem exampleSubset_card : exampleSubset.card = 50 := by
  decide

/-- Concrete instantiation of the smoothed discrepancy bound for $N = 101$, $r = 5$, and
$|A| = 50$, verifying joint satisfiability of all standing hypotheses on a non-degenerate
cyclic group and subset. -/
theorem example_smoothedDiscrepancy_bound (n : ZMod 101) :
    |smoothedLocalDensity exampleSubset 5 n - 50 / 101| ≤
      Real.sqrt (5 / 12) * (5 : ℝ) ^ (-(1 / 2 : ℝ)) * (101 : ℝ) ^ (1 / 2 : ℝ) := by
  have h := abs_smoothedLocalDensity_sub_density_le (N := 101) (r := 5)
    (by decide : 1 ≤ 5) (by decide : 5 ≤ 101 / 2) exampleSubset n
  simpa [exampleSubset_card] using h

/-- Verification of the smoothed discrepancy bound across the full Section 6 parameter regime
$N = 101$, $|A| = 50$, $r \in \{5, 10, 20\}$. -/
theorem example_smoothedDiscrepancy_regime {r : ℕ} (hr : r ∈ ({5, 10, 20} : Finset ℕ))
    (n : ZMod 101) :
    |smoothedLocalDensity exampleSubset r n - 50 / 101| ≤
      Real.sqrt (5 / 12) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (101 : ℝ) ^ (1 / 2 : ℝ) := by
  have hr1 : 1 ≤ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  have hr2 : r ≤ 101 / 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  have h := abs_smoothedLocalDensity_sub_density_le (N := 101) hr1 hr2 exampleSubset n
  simpa [exampleSubset_card] using h

end ConcreteCheck

end Papers.arxiv_2512_03085
