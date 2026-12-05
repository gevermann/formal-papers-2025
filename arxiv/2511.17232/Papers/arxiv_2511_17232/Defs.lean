module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Guo, Wanfeng Qi, "Two kinds of
   parametric piecewise rational interpolation kernels for image magnification",
   arXiv:2511.17232 (v1), https://arxiv.org/abs/2511.17232v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Support

/-!
# Core Definitions and Radial Gluing Machinery for Piecewise Interpolation Kernels

Shared definitions and general analytic tools for the piecewise polynomial and piecewise rational
interpolation kernels studied in `arXiv:2511.17232v1`:

1. **Normalized $\mathrm{sinc}$ function** (`normSinc`): $\mathrm{sinc}_\pi(t) = \frac{\sin(\pi t)}
   {\pi t}$ for $t \ne 0$ and $1$ at $t = 0$, together with cardinal values on $\mathbb{Z}$ and
   slope $-1$ at $t = 1$.
2. **Kernel properties** (`HasSincInterp`, `HasPartitionOfUnity`, `HasAePartitionOfUnity`,
   `HasApproxOrder`): cardinal $\mathrm{sinc}_\pi$ interpolation on $\mathbb{Z}$, pointwise and
   almost-everywhere partition of unity, and polynomial approximation order $L$.
3. **General radial $[-2, 2]$-supported kernels** (`radialKernel`, `radialDeriv`): even piecewise
   kernels from inner ($[0, 1)$) and outer ($[1, 2)$) profiles, stencil sums on $[0, 1]$, Bochner
   integral $= 1$ from partition of unity, global $C^1(\mathbb{R})$ and $C^2(\mathbb{R})$ gluing
   theorems, $C^1$/$C^2$/$C^3$ obstruction lemmas, and approximation-order characterization and
   refutation on $[0, 1]$.

## Main declarations

* `normSinc`, `HasSincInterp`, `HasPartitionOfUnity`, `HasAePartitionOfUnity`, `HasApproxOrder`
* `radialKernel`, `radialDeriv`, `radialKernel_congr`
* `integral_eq_one_of_support_two`, `integral_radialKernel_eq_one_of_partition`
* `continuous_radialKernel`, `hasDerivAt_radialKernel`, `deriv_radialKernel`,
  `contDiff_one_radialKernel`, `hasDerivAt_radialDeriv`, `deriv_radialDeriv`,
  `contDiff_two_radialKernel`
* `not_differentiableAt_radialKernel_one_of_deriv_ne`,
  `not_contDiff_two_of_secondDeriv_jump`, `not_contDiff_three_of_thirdDeriv_jump`,
  `not_contDiff_three_of_even_thirdDeriv_ne_zero`,
  `hasDerivWithinAt_deriv_Iic`, `hasDerivWithinAt_deriv_Ici`,
  `hasDerivWithinAt_iteratedDeriv_two_Iic`, `hasDerivWithinAt_iteratedDeriv_two_Ici`
* `hasApproxOrder_radialKernel_of_moments`, `not_hasApproxOrder_of_moment_ne`,
  `moment_eq_zero_of_hasApproxOrder`

## Source correspondence

`elsarticle-template-numV20241216.tex` (`arXiv:2511.17232v1`):
* Section 1 ($\mathrm{sinc}$ definition) and Section 2 (`eqn:approximation order definition`,
  `eqn:partition of unity`, and Section 4.3 integral identity).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2511_17232

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial

/-! ### 1. Normalized Sinc Function and Kernel Properties -/

/-- The normalized sinc function $\mathrm{sinc}_\pi(t) = \frac{\sin(\pi t)}{\pi t}$ for
$t \ne 0$ and $\mathrm{sinc}_\pi(0) = 1$, defined via `Real.sinc (Real.pi * t)`. -/
noncomputable def normSinc (t : ℝ) : ℝ :=
  Real.sinc (Real.pi * t)

/-- Definitional unfolding of `normSinc`. -/
theorem normSinc_def (t : ℝ) : normSinc t = Real.sinc (Real.pi * t) :=
  by rfl

/-- At the origin, `normSinc 0 = 1`. -/
@[simp]
theorem normSinc_zero : normSinc 0 = 1 := by
  simp [normSinc_def]

/-- Even symmetry of `normSinc`: `normSinc (-t) = normSinc t`. -/
@[simp]
theorem normSinc_neg (t : ℝ) : normSinc (-t) = normSinc t := by
  simp [normSinc_def, mul_neg]

/-- Cardinal interpolation values of `normSinc` at integers: `1` at `0` and `0` at nonzero `k`. -/
@[simp]
theorem normSinc_intCast (k : ℤ) : normSinc (k : ℝ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hne : Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [normSinc_def, Real.sinc_of_ne_zero hne]
    have hsin : Real.sin (Real.pi * (k : ℝ)) = 0 := by
      rw [mul_comm]
      exact Real.sin_int_mul_pi k
    simp [hsin]

/-- Continuity of `normSinc` on $\mathbb{R}$. -/
theorem continuous_normSinc : Continuous normSinc :=
  Real.continuous_sinc.comp (continuous_const.mul continuous_id)

/-- Derivative of `normSinc` at $t = 1$: `HasDerivAt normSinc (-1) 1`. -/
theorem hasDerivAt_normSinc_one : HasDerivAt normSinc (-1) 1 := by
  have hev : (fun t : ℝ ↦ Real.sin (Real.pi * t) / (Real.pi * t)) =ᶠ[𝓝 (1 : ℝ)] normSinc := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have hne : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht.ne'
    rw [normSinc_def, Real.sinc_of_ne_zero hne]
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t)) (-Real.pi) 1 := by
    have h1 := (Real.hasDerivAt_sin (Real.pi * 1)).comp (1 : ℝ)
      ((hasDerivAt_id 1).const_mul Real.pi)
    simpa [Function.comp_def, id_eq, Real.cos_pi] using h1
  have hden : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul Real.pi
  have hq := hnum.div hden (mul_ne_zero Real.pi_ne_zero one_ne_zero)
  have hval : (-Real.pi * (Real.pi * 1) - Real.sin (Real.pi * 1) * Real.pi) /
      (Real.pi * 1) ^ 2 = -1 := by
    rw [mul_one, Real.sin_pi, zero_mul, sub_zero]
    field_simp [Real.pi_ne_zero]
  exact (hq.congr_of_eventuallyEq hev.symm).congr_deriv hval

/-- The derivative of `normSinc` at $t = 1$ equals `-1`. -/
@[simp]
theorem deriv_normSinc_one : deriv normSinc 1 = -1 :=
  hasDerivAt_normSinc_one.deriv

/-- A kernel $\phi : \mathbb{R} \to \mathbb{R}$ interpolates the normalized sinc function at integer
points if $\phi(k) = \mathrm{sinc}_\pi(k)$ for all $k \in \mathbb{Z}$. -/
def HasSincInterp (φ : ℝ → ℝ) : Prop :=
  ∀ k : ℤ, φ (k : ℝ) = normSinc (k : ℝ)

/-- Unfolding identity for `HasSincInterp`. -/
theorem hasSincInterp_def (φ : ℝ → ℝ) :
    HasSincInterp φ ↔ ∀ k : ℤ, φ (k : ℝ) = normSinc (k : ℝ) :=
  Iff.rfl

/-- Characterization of `HasSincInterp`: $\phi(0) = 1$ and $\phi(k) = 0$ for every
$k \ne 0$. -/
theorem hasSincInterp_iff (φ : ℝ → ℝ) :
    HasSincInterp φ ↔ φ 0 = 1 ∧ ∀ k : ℤ, k ≠ 0 → φ (k : ℝ) = 0 := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun k hk ↦ ?_⟩
    simpa [hk] using h k
  · rintro ⟨h0, hne⟩ k
    by_cases hk : k = 0
    · subst hk; simpa using h0
    · simp [hk, hne k hk]

/-- A kernel $\phi : \mathbb{R} \to \mathbb{R}$ satisfies the pointwise partition of unity property
if $\sum_{i \in \mathbb{Z}} \phi(t - i) = 1$ for every $t \in \mathbb{R}$. -/
def HasPartitionOfUnity (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasSum (fun i : ℤ ↦ φ (t - (i : ℝ))) 1

/-- Unfolding identity for `HasPartitionOfUnity`. -/
theorem hasPartitionOfUnity_def (φ : ℝ → ℝ) :
    HasPartitionOfUnity φ ↔ ∀ t : ℝ, HasSum (fun i : ℤ ↦ φ (t - (i : ℝ))) 1 :=
  Iff.rfl

/-- A kernel $\phi : \mathbb{R} \to \mathbb{R}$ satisfies the almost-everywhere partition of
unity property if $\sum_{i \in \mathbb{Z}} \phi(t - i) = 1$ for Lebesgue-almost every $t$. -/
def HasAePartitionOfUnity (φ : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ), HasSum (fun i : ℤ ↦ φ (t - (i : ℝ))) 1

/-- Unfolding identity for `HasAePartitionOfUnity`. -/
theorem hasAePartitionOfUnity_def (φ : ℝ → ℝ) :
    HasAePartitionOfUnity φ ↔
      ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ), HasSum (fun i : ℤ ↦ φ (t - (i : ℝ))) 1 :=
  Iff.rfl

/-- Pointwise partition of unity implies almost-everywhere partition of unity. -/
theorem HasPartitionOfUnity.hasAePartitionOfUnity {φ : ℝ → ℝ} (h : HasPartitionOfUnity φ) :
    HasAePartitionOfUnity φ :=
  ae_of_all _ h

/-- A kernel $\phi : \mathbb{R} \to \mathbb{R}$ has approximation order $L \in \mathbb{N}$ if
$\phi$ is integrable with $\int_{\mathbb{R}} \phi(t)\,\mathrm{d}t \ne 0$, and for every polynomial
$P \in \mathbb{R}[X]$ of degree at most $L - 1$ (`P.natDegree < L`), there exists $C_P \in
\mathbb{R}$ such that $\sum_{i \in \mathbb{Z}} P(t - i)\phi(t - i) = C_P$ holds almost everywhere
on $\mathbb{R}$. -/
def HasApproxOrder (φ : ℝ → ℝ) (L : ℕ) : Prop :=
  Integrable φ ∧ (∫ t : ℝ, φ t ≠ 0) ∧
    ∀ P : ℝ[X], P.natDegree < L →
      ∃ C : ℝ, ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ),
        HasSum (fun i : ℤ ↦ P.eval (t - (i : ℝ)) * φ (t - (i : ℝ))) C

/-- Unfolding identity for `HasApproxOrder`. -/
theorem hasApproxOrder_def (φ : ℝ → ℝ) (L : ℕ) :
    HasApproxOrder φ L ↔
      Integrable φ ∧ (∫ t : ℝ, φ t ≠ 0) ∧
        ∀ P : ℝ[X], P.natDegree < L →
          ∃ C : ℝ, ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ),
            HasSum (fun i : ℤ ↦ P.eval (t - (i : ℝ)) * φ (t - (i : ℝ))) C :=
  Iff.rfl

/-- Monotonicity of approximation order: `HasApproxOrder φ L₂` implies `HasApproxOrder φ L₁`
whenever `L₁ ≤ L₂`. -/
theorem hasApproxOrder_mono {φ : ℝ → ℝ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (h : HasApproxOrder φ L₂) : HasApproxOrder φ L₁ :=
  ⟨h.1, h.2.1, fun P hP ↦ h.2.2 P (lt_of_lt_of_le hP hL)⟩

/-- Any integrable kernel with nonzero integral satisfying almost-everywhere partition of unity has
approximation order at least `1`. -/
theorem hasApproxOrder_one_of_aePartition {φ : ℝ → ℝ} (hint : Integrable φ)
    (hne : ∫ t : ℝ, φ t ≠ 0) (hpu : HasAePartitionOfUnity φ) : HasApproxOrder φ 1 := by
  refine ⟨hint, hne, fun P hP ↦ ?_⟩
  have hdeg : P.natDegree = 0 := Nat.lt_one_iff.mp hP
  have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  refine ⟨P.coeff 0, ?_⟩
  filter_upwards [hpu] with t ht
  have hmul : HasSum (fun i : ℤ ↦ P.coeff 0 * φ (t - (i : ℝ))) (P.coeff 0 * 1) :=
    ht.mul_left (P.coeff 0)
  rw [hPC]
  simpa only [Polynomial.eval_C, Polynomial.coeff_C_zero, mul_one] using hmul

/-! ### 2. General Radial $[-2, 2]$-Supported Kernels and Stencil Sums -/

/-- Even piecewise kernel supported in $[-2, 2]$, evaluated via `p₀ |t|` on $|t| < 1$,
`p₁ |t|` on $1 \le |t| < 2$, and `0` for $|t| \ge 2$. -/
noncomputable def radialKernel (p₀ p₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if |t| < 1 then p₀ |t|
  else if |t| < 2 then p₁ |t|
  else 0

/-- Definitional unfolding of `radialKernel`. -/
theorem radialKernel_def (p₀ p₁ : ℝ → ℝ) (t : ℝ) :
    radialKernel p₀ p₁ t =
      if |t| < 1 then p₀ |t| else if |t| < 2 then p₁ |t| else 0 :=
  by rfl

/-- Evaluation of `radialKernel` on $|t| < 1$. -/
theorem radialKernel_of_abs_lt_one (p₀ p₁ : ℝ → ℝ) {t : ℝ} (ht : |t| < 1) :
    radialKernel p₀ p₁ t = p₀ |t| := by
  rw [radialKernel_def, ite_eq_left ht]

/-- Evaluation of `radialKernel` on $1 \le |t| < 2$. -/
theorem radialKernel_of_one_le_of_abs_lt_two (p₀ p₁ : ℝ → ℝ) {t : ℝ}
    (h1 : 1 ≤ |t|) (h2 : |t| < 2) :
    radialKernel p₀ p₁ t = p₁ |t| := by
  rw [radialKernel_def, ite_eq_right (not_lt.mpr h1), ite_eq_left h2]

/-- Vanishing of `radialKernel` on $|t| \ge 2$. -/
theorem radialKernel_eq_zero_of_two_le (p₀ p₁ : ℝ → ℝ) {t : ℝ} (ht : 2 ≤ |t|) :
    radialKernel p₀ p₁ t = 0 := by
  rw [radialKernel_def, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr ht)]

/-- Extensionality for `radialKernel` from agreement on `[0, 1)` and `[1, 2)`. -/
theorem radialKernel_congr {p₀ p₁ q₀ q₁ : ℝ → ℝ}
    (h₀ : ∀ t ∈ Ico (0 : ℝ) 1, p₀ t = q₀ t)
    (h₁ : ∀ t ∈ Ico (1 : ℝ) 2, p₁ t = q₁ t) :
    radialKernel p₀ p₁ = radialKernel q₀ q₁ := by
  ext t
  rw [radialKernel_def, radialKernel_def]
  split_ifs with hlt1 hlt2
  · exact h₀ |t| ⟨abs_nonneg t, hlt1⟩
  · exact h₁ |t| ⟨not_lt.mp hlt1, hlt2⟩
  · rfl

/-- Evenness of `radialKernel`. -/
@[simp]
theorem radialKernel_neg (p₀ p₁ : ℝ → ℝ) (t : ℝ) :
    radialKernel p₀ p₁ (-t) = radialKernel p₀ p₁ t := by
  simp [radialKernel_def, abs_neg]

/-- Value of `radialKernel` at `0`. -/
@[simp]
theorem radialKernel_zero (p₀ p₁ : ℝ → ℝ) : radialKernel p₀ p₁ 0 = p₀ 0 := by
  rw [radialKernel_of_abs_lt_one p₀ p₁ (by norm_num), abs_zero]

/-- Value of `radialKernel` at `1`. -/
@[simp]
theorem radialKernel_one (p₀ p₁ : ℝ → ℝ) : radialKernel p₀ p₁ 1 = p₁ 1 := by
  rw [radialKernel_of_one_le_of_abs_lt_two p₀ p₁ (by norm_num) (by norm_num), abs_one]

/-- Value of `radialKernel` at `2`. -/
@[simp]
theorem radialKernel_two (p₀ p₁ : ℝ → ℝ) : radialKernel p₀ p₁ 2 = 0 :=
  radialKernel_eq_zero_of_two_le p₀ p₁ (by norm_num)

/-- Compact support of `radialKernel` in $[-2, 2]$. -/
theorem support_radialKernel_subset (p₀ p₁ : ℝ → ℝ) :
    Function.support (radialKernel p₀ p₁) ⊆ Icc (-2 : ℝ) 2 := by
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hmem
  have hge : 2 ≤ |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with h | h
    · exact le_trans (by linarith) (neg_le_abs t)
    · exact le_trans h.le (le_abs_self t)
  exact ht (radialKernel_eq_zero_of_two_le p₀ p₁ hge)

/-- Topological support of `radialKernel` is contained in $[-2, 2]$. -/
theorem tsupport_radialKernel_subset (p₀ p₁ : ℝ → ℝ) :
    tsupport (radialKernel p₀ p₁) ⊆ Icc (-2 : ℝ) 2 :=
  closure_minimal (support_radialKernel_subset p₀ p₁) isClosed_Icc

/-- `radialKernel` has compact support. -/
theorem hasCompactSupport_radialKernel (p₀ p₁ : ℝ → ℝ) :
    HasCompactSupport (radialKernel p₀ p₁) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_radialKernel_subset p₀ p₁)

/-- `radialKernel p₀ p₁` agrees with `p₀` on $[0, 1]$ when `p₀ 1 = p₁ 1`. -/
theorem radialKernel_eq_inner_of_Icc {p₀ p₁ : ℝ → ℝ} (h1 : p₀ 1 = p₁ 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : radialKernel p₀ p₁ t = p₀ t := by
  rcases ht1.eq_or_lt with rfl | hlt
  · simp [h1]
  · rw [radialKernel_of_abs_lt_one p₀ p₁ (by rwa [abs_of_nonneg ht0]), abs_of_nonneg ht0]

/-- `radialKernel p₀ p₁` agrees with `p₁` on $[1, 2]$ when `p₁ 2 = 0`. -/
theorem radialKernel_eq_outer_of_Icc {p₀ p₁ : ℝ → ℝ} (h2 : p₁ 2 = 0) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : radialKernel p₀ p₁ t = p₁ t := by
  have ht0 : 0 ≤ t := by linarith
  rcases ht2.eq_or_lt with rfl | hlt
  · simp [h2]
  · rw [radialKernel_of_one_le_of_abs_lt_two p₀ p₁ (by rwa [abs_of_nonneg ht0])
      (by rwa [abs_of_nonneg ht0]), abs_of_nonneg ht0]

/-- Criterion for `HasSincInterp (radialKernel p₀ p₁)`: `p₀ 0 = 1` and `p₁ 1 = 0`. -/
theorem hasSincInterp_radialKernel {p₀ p₁ : ℝ → ℝ} (h0 : p₀ 0 = 1) (h1 : p₁ 1 = 0) :
    HasSincInterp (radialKernel p₀ p₁) := by
  rw [hasSincInterp_iff]
  refine ⟨by simp [h0], fun k hk ↦ ?_⟩
  by_cases h1k : |k| = 1
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1k with rfl | rfl <;> simp [h1]
  · have hpos : (0 : ℤ) < |k| := abs_pos.mpr hk
    have hge2 : (2 : ℤ) ≤ |k| := by omega
    have hge2R : (2 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hge2
    exact radialKernel_eq_zero_of_two_le p₀ p₁ hge2R

private lemma sum_Icc_neg_one_two (g : ℤ → ℝ) :
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, g m = g (-1) + g 0 + g 1 + g 2 := by
  have hset : Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by decide
  rw [hset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true]
  ring

/-- For any function `g` vanishing on `2 ≤ |r|`, the infinite integer-shift sum
$\sum_{i \in \mathbb{Z}} g(t - i)$ equals the 4-term stencil sum around `⌊t⌋`. -/
theorem hasSum_int_sub_of_support_two {g : ℝ → ℝ} (hg : ∀ r : ℝ, 2 ≤ |r| → g r = 0) (t : ℝ) :
    HasSum (fun i : ℤ ↦ g (t - (i : ℝ)))
      (∑ m ∈ Finset.Icc (-1 : ℤ) 2, g ((t - (⌊t⌋ : ℝ)) - (m : ℝ))) := by
  let S : Finset ℤ := Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 2)
  have hfin : HasSum (fun i : ℤ ↦ g (t - (i : ℝ))) (∑ i ∈ S, g (t - (i : ℝ))) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    simp only [S, Finset.mem_Icc] at hi
    have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hge2 : 2 ≤ |t - (i : ℝ)| := by
      by_cases hleft : i ≤ ⌊t⌋ - 2
      · have hiR : (i : ℝ) ≤ (⌊t⌋ : ℝ) - 2 := by exact_mod_cast hleft
        exact le_trans (by linarith) (le_abs_self _)
      · have hright : ⌊t⌋ + 3 ≤ i := by omega
        have hiR : (⌊t⌋ : ℝ) + 3 ≤ (i : ℝ) := by exact_mod_cast hright
        exact le_trans (by linarith) (neg_le_abs _)
    exact hg _ hge2
  have hbij : (∑ i ∈ S, g (t - (i : ℝ))) =
      ∑ m ∈ Finset.Icc (-1 : ℤ) 2, g ((t - (⌊t⌋ : ℝ)) - (m : ℝ)) := by
    refine Finset.sum_bij (fun i _ ↦ i - ⌊t⌋) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨⌊t⌋ + m, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i _
      congr 1
      push_cast
      ring
  rwa [hbij] at hfin

/-- Stencil expansion of $\sum_{m=-1}^2 (t - m)^k \mathrm{radialKernel}(p_0, p_1)(t - m)$
for $t \in [0, 1]$ when `p₀ 1 = p₁ 1` and `p₁ 2 = 0`. -/
theorem radialKernel_moment_eq {p₀ p₁ : ℝ → ℝ} (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ m ∈ Finset.Icc (-1 : ℤ) 2, (t - (m : ℝ)) ^ k * radialKernel p₀ p₁ (t - (m : ℝ))) =
      (t + 1) ^ k * p₁ (t + 1) + t ^ k * p₀ t + (t - 1) ^ k * p₀ (1 - t) +
        (t - 2) ^ k * p₁ (2 - t) := by
  rw [sum_Icc_neg_one_two]
  have hm1 : radialKernel p₀ p₁ (t - ((-1 : ℤ) : ℝ)) = p₁ (t + 1) := by
    have heq : t - ((-1 : ℤ) : ℝ) = t + 1 := by push_cast; ring
    rw [heq, radialKernel_eq_outer_of_Icc h12 (by linarith) (by linarith)]
  have h0 : radialKernel p₀ p₁ (t - ((0 : ℤ) : ℝ)) = p₀ t := by
    simp only [Int.cast_zero, sub_zero]
    exact radialKernel_eq_inner_of_Icc h01 ht0 ht1
  have h1 : radialKernel p₀ p₁ (t - ((1 : ℤ) : ℝ)) = p₀ (1 - t) := by
    rw [← radialKernel_neg]
    have heq : -(t - ((1 : ℤ) : ℝ)) = 1 - t := by push_cast; ring
    rw [heq, radialKernel_eq_inner_of_Icc h01 (by linarith) (by linarith)]
  have h2 : radialKernel p₀ p₁ (t - ((2 : ℤ) : ℝ)) = p₁ (2 - t) := by
    rw [← radialKernel_neg]
    have heq : -(t - ((2 : ℤ) : ℝ)) = 2 - t := by push_cast; ring
    rw [heq, radialKernel_eq_outer_of_Icc h12 (by linarith) (by linarith)]
  rw [hm1, h0, h1, h2]
  push_cast
  ring

/-- Partition of unity for `radialKernel p₀ p₁` holds on all of $\mathbb{R}$ once the 4-term
stencil sum equals `1` on $[0, 1]$ (assuming `p₀ 1 = p₁ 1` and `p₁ 2 = 0`). -/
theorem hasPartitionOfUnity_radialKernel {p₀ p₁ : ℝ → ℝ} (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hpu : ∀ t ∈ Icc (0 : ℝ) 1, p₁ (t + 1) + p₀ t + p₀ (1 - t) + p₁ (2 - t) = 1) :
    HasPartitionOfUnity (radialKernel p₀ p₁) := by
  intro t
  have hs := hasSum_int_sub_of_support_two
    (fun r hr ↦ radialKernel_eq_zero_of_two_le p₀ p₁ hr) t
  set u := t - (⌊t⌋ : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hmom := radialKernel_moment_eq h01 h12 0 hu.1 hu.2
  simp only [pow_zero, one_mul] at hmom
  have hsum1 : ∑ m ∈ Finset.Icc (-1 : ℤ) 2, radialKernel p₀ p₁ (u - (m : ℝ)) = 1 := by
    rw [hmom]
    exact hpu u hu
  rwa [hsum1] at hs

/-! ### 3. Integration Identity from Partition of Unity -/

/-- Any function $\phi : \mathbb{R} \to \mathbb{R}$ vanishing outside $(-2, 2)$, integrable on
$[-2, 2]$, and whose 4-term stencil sum equals $1$ on $(0, 1)$ is globally integrable on
$\mathbb{R}$ with $\int_{\mathbb{R}} \phi(t)\,\mathrm{d}t = 1$. -/
theorem integral_eq_one_of_support_two {φ : ℝ → ℝ}
    (hsupp : ∀ r : ℝ, 2 ≤ |r| → φ r = 0)
    (hint : IntegrableOn φ (Icc (-2 : ℝ) 2))
    (hpu : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ m ∈ Finset.Icc (-1 : ℤ) 2, φ (t - (m : ℝ)) = 1) :
    Integrable φ ∧ ∫ t : ℝ, φ t = 1 := by
  have hind : (Icc (-2 : ℝ) 2).indicator φ = φ := by
    ext x
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · exact indicator_of_mem hx φ
    · rw [indicator_of_notMem hx]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      symm
      apply hsupp
      rcases hx with h | h
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans h.le (le_abs_self x)
  have hint_glob : Integrable φ := by
    rw [← hind]
    exact hint.integrable_indicator measurableSet_Icc
  refine ⟨hint_glob, ?_⟩
  have hint_eq : ∫ t : ℝ, φ t = ∫ t in (-2 : ℝ)..2, φ t := by
    calc
      ∫ t : ℝ, φ t = ∫ t : ℝ, (Icc (-2 : ℝ) 2).indicator φ t := by rw [hind]
      _ = ∫ t in Icc (-2 : ℝ) 2, φ t := integral_indicator measurableSet_Icc
      _ = ∫ t in Ioc (-2 : ℝ) 2, φ t := MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ t in (-2 : ℝ)..2, φ t := (intervalIntegral.integral_of_le (by norm_num)).symm
  have hi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦ hint_glob.intervalIntegrable
  have hsplit : (∫ t in (-2 : ℝ)..2, φ t) =
      (∫ t in (-2 : ℝ)..(-1), φ t) + (∫ t in (-1 : ℝ)..0, φ t) +
        (∫ t in (0 : ℝ)..1, φ t) + (∫ t in (1 : ℝ)..2, φ t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-2) (-1)) (hi (-1) 0)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-2) 0) (hi 0 1)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (-2) 1) (hi 1 2)
    linarith
  have hm2 : (∫ t in (-2 : ℝ)..(-1), φ t) = ∫ u in (0 : ℝ)..1, φ (u - ((2 : ℤ) : ℝ)) := by
    rw [show (-2 : ℝ) = 0 - 2 by norm_num, show (-1 : ℝ) = 1 - 2 by norm_num,
      ← intervalIntegral.integral_comp_sub_right φ (2 : ℝ)]
    simp only [Int.cast_ofNat]
  have hm1 : (∫ t in (-1 : ℝ)..0, φ t) = ∫ u in (0 : ℝ)..1, φ (u - ((1 : ℤ) : ℝ)) := by
    rw [show (-1 : ℝ) = 0 - 1 by norm_num, show (0 : ℝ) = 1 - 1 by norm_num,
      ← intervalIntegral.integral_comp_sub_right φ (1 : ℝ)]
    simp only [Int.cast_one]
  have h0 : (∫ t in (0 : ℝ)..1, φ t) = ∫ u in (0 : ℝ)..1, φ (u - ((0 : ℤ) : ℝ)) := by
    simp
  have hp1 : (∫ t in (1 : ℝ)..2, φ t) = ∫ u in (0 : ℝ)..1, φ (u - ((-1 : ℤ) : ℝ)) := by
    have h := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := 1) φ (-1 : ℝ)
    rw [show (0 : ℝ) - (-1) = 1 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] at h
    simpa only [Int.cast_neg, Int.cast_one] using h.symm
  have hishift : ∀ m : ℤ, IntervalIntegrable (fun u : ℝ ↦ φ (u - (m : ℝ))) volume 0 1 := fun m ↦
    (hint_glob.comp_sub_right (m : ℝ)).intervalIntegrable
  rw [hint_eq, hsplit, hm2, hm1, h0, hp1]
  have hsum_int : (∫ u in (0 : ℝ)..1, φ (u - ((2 : ℤ) : ℝ))) +
      (∫ u in (0 : ℝ)..1, φ (u - ((1 : ℤ) : ℝ))) +
      (∫ u in (0 : ℝ)..1, φ (u - ((0 : ℤ) : ℝ))) +
      (∫ u in (0 : ℝ)..1, φ (u - ((-1 : ℤ) : ℝ))) =
      ∫ u in (0 : ℝ)..1, ∑ m ∈ Finset.Icc (-1 : ℤ) 2, φ (u - (m : ℝ)) := by
    rw [← intervalIntegral.integral_add (hishift 2) (hishift 1),
      ← intervalIntegral.integral_add ((hishift 2).add (hishift 1)) (hishift 0),
      ← intervalIntegral.integral_add
        (((hishift 2).add (hishift 1)).add (hishift 0)) (hishift (-1))]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [sum_Icc_neg_one_two]
    ring
  rw [hsum_int]
  have hcongr : ∫ u in (0 : ℝ)..1, (∑ m ∈ Finset.Icc (-1 : ℤ) 2, φ (u - (m : ℝ))) =
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne1] with u hu hmem
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
    exact hpu u ⟨hmem.1, hmem.2.lt_of_ne hu⟩
  rw [hcongr]
  simp

/-- A continuous `radialKernel` satisfying partition of unity is globally integrable with
$\int_{\mathbb{R}} \phi(t)\,\mathrm{d}t = 1$. -/
theorem integral_radialKernel_eq_one_of_partition {p₀ p₁ : ℝ → ℝ}
    (hcont : Continuous (radialKernel p₀ p₁)) (hpu : HasPartitionOfUnity (radialKernel p₀ p₁)) :
    Integrable (radialKernel p₀ p₁) ∧ ∫ t : ℝ, radialKernel p₀ p₁ t = 1 := by
  refine integral_eq_one_of_support_two
    (fun r hr ↦ radialKernel_eq_zero_of_two_le p₀ p₁ hr)
    hcont.continuousOn.integrableOn_Icc fun t ht ↦ ?_
  have hs1 := hasSum_int_sub_of_support_two
    (fun r hr ↦ radialKernel_eq_zero_of_two_le p₀ p₁ hr) t
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2⟩
  rw [hfl, Int.cast_zero, sub_zero] at hs1
  exact ((hpu t).unique hs1).symm

/-! ### 4. Continuity, Global $C^1$/$C^2$ Gluing, and Derivative Obstructions -/

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hle : HasDerivWithinAt f f' (Iic x) x)
    (hge : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact hle.union hge

private lemma continuousAt_of_Iic_Ici {f : ℝ → ℝ} {x : ℝ}
    (hle : ContinuousWithinAt f (Iic x) x)
    (hge : ContinuousWithinAt f (Ici x) x) :
    ContinuousAt f x := by
  rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact hle.union hge

private lemma continuousAt_radialKernel_of_nonneg {p₀ p₁ : ℝ → ℝ}
    (hp₀ : ContinuousOn p₀ (Icc 0 1)) (hp₁ : ContinuousOn p₁ (Icc 1 2))
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (radialKernel p₀ p₁) t := by
  rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
  · rcases ht.eq_or_lt with rfl | hpos
    · have hge : ContinuousWithinAt (radialKernel p₀ p₁) (Ici (0 : ℝ)) 0 := by
        refine (hp₀ 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
          (radialKernel_eq_inner_of_Icc h01 le_rfl zero_le_one)
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
            with s hs1 hs0
          exact ⟨hs0, hs1.le⟩
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
            with s hs1 hs0
          exact radialKernel_eq_inner_of_Icc h01 hs0 hs1.le
      have hle : ContinuousWithinAt (radialKernel p₀ p₁) (Iic (0 : ℝ)) 0 := by
        have hge' : ContinuousWithinAt (radialKernel p₀ p₁) (Ici (0 : ℝ)) (-(0 : ℝ)) := by
          simpa only [neg_zero] using hge
        have hmap : MapsTo (Neg.neg : ℝ → ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun _ hs ↦
          mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs))
        have hcomp : ContinuousWithinAt (fun s : ℝ ↦ radialKernel p₀ p₁ (-s)) (Iic (0 : ℝ)) 0 :=
          hge'.comp continuous_neg.continuousWithinAt hmap
        simpa [radialKernel_neg] using hcomp
      exact continuousAt_of_Iic_Ici hle hge
    · refine (hp₀.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hpos hlt1)
        Ioo_subset_Icc_self)).congr ?_
      filter_upwards [Ioo_mem_nhds hpos hlt1] with s hs
      exact (radialKernel_eq_inner_of_Icc h01 hs.1.le hs.2.le).symm
  · refine continuousAt_of_Iic_Ici ?_ ?_
    · refine (hp₀ 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
        (by rw [radialKernel_eq_inner_of_Icc h01 zero_le_one le_rfl])
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with s hs0 hs1
        exact ⟨hs0.le, hs1⟩
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with s hs0 hs1
        exact radialKernel_eq_inner_of_Icc h01 hs0.le hs1
    · refine (hp₁ 1 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
        (by rw [radialKernel_eq_outer_of_Icc h12 le_rfl (by norm_num)])
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs2 hs1
        exact ⟨hs1, hs2.le⟩
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs2 hs1
        exact radialKernel_eq_outer_of_Icc h12 hs1 hs2.le
  · rcases lt_trichotomy t 2 with hlt2 | rfl | hgt2
    · refine (hp₁.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hgt1 hlt2)
        Ioo_subset_Icc_self)).congr ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
      exact (radialKernel_eq_outer_of_Icc h12 hs.1.le hs.2.le).symm
    · refine continuousAt_of_Iic_Ici ?_ ?_
      · refine (hp₁ 2 ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
          (by rw [radialKernel_two, h12])
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨hs1.le, hs2⟩
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact radialKernel_eq_outer_of_Icc h12 hs1.le hs2
      · refine continuousWithinAt_const.congr (fun s hs ↦ ?_) (radialKernel_two p₀ p₁)
        exact radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans hs (le_abs_self s))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hgt2] with s hs
      exact (radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans hs.le (le_abs_self s))).symm

/-- Global continuity of `radialKernel p₀ p₁` from continuity on $[0, 1]$ and $[1, 2]$ and
boundary matching `p₀ 1 = p₁ 1`, `p₁ 2 = 0`. -/
theorem continuous_radialKernel {p₀ p₁ : ℝ → ℝ}
    (hp₀ : ContinuousOn p₀ (Icc 0 1)) (hp₁ : ContinuousOn p₁ (Icc 1 2))
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0) :
    Continuous (radialKernel p₀ p₁) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact continuousAt_radialKernel_of_nonneg hp₀ hp₁ h01 h12 ht
  · have hpos := continuousAt_radialKernel_of_nonneg hp₀ hp₁ h01 h12 (neg_pos.mpr ht).le
    have hcomp : ContinuousAt (fun s : ℝ ↦ radialKernel p₀ p₁ (-s)) t :=
      hpos.comp continuous_neg.continuousAt
    simpa [radialKernel_neg] using hcomp

/-- Odd radial derivative profile associated to inner and outer derivative functions `d₀` on
$[0, 1)$ and `d₁` on $[1, 2)$. -/
noncomputable def radialDeriv (d₀ d₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if |t| < 1 then (if 0 ≤ t then d₀ t else -d₀ (-t))
  else if |t| < 2 then (if 0 ≤ t then d₁ t else -d₁ (-t))
  else 0

/-- Definitional unfolding of `radialDeriv`. -/
theorem radialDeriv_def (d₀ d₁ : ℝ → ℝ) (t : ℝ) :
    radialDeriv d₀ d₁ t =
      if |t| < 1 then (if 0 ≤ t then d₀ t else -d₀ (-t))
      else if |t| < 2 then (if 0 ≤ t then d₁ t else -d₁ (-t))
      else 0 :=
  by rfl

/-- Oddness of `radialDeriv` when `d₀ 0 = 0`. -/
theorem radialDeriv_neg {d₀ d₁ : ℝ → ℝ} (hd0 : d₀ 0 = 0) (t : ℝ) :
    radialDeriv d₀ d₁ (-t) = -radialDeriv d₀ d₁ t := by
  simp only [radialDeriv_def, abs_neg, neg_neg]
  split_ifs with h1 h2 h3 h4 h5 h6
  · have ht0 : t = 0 := by linarith
    subst ht0; simp [hd0]
  · ring
  · ring
  · have ht0 : t = 0 := by linarith
    subst ht0; simp [hd0]
  · have ht0 : t = 0 := by linarith
    subst ht0; norm_num at h1
  · ring
  · ring
  · have ht0 : t = 0 := by linarith
    subst ht0; norm_num at h1
  · ring

/-- At `t = 0`, `radialDeriv d₀ d₁ 0 = d₀ 0`. -/
@[simp]
theorem radialDeriv_zero (d₀ d₁ : ℝ → ℝ) : radialDeriv d₀ d₁ 0 = d₀ 0 := by
  simp [radialDeriv_def]

/-- At `t = 1`, `radialDeriv d₀ d₁ 1 = d₁ 1`. -/
@[simp]
theorem radialDeriv_one (d₀ d₁ : ℝ → ℝ) : radialDeriv d₀ d₁ 1 = d₁ 1 := by
  rw [radialDeriv_def, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    ite_eq_left zero_le_one]

/-- At `t = 2`, `radialDeriv d₀ d₁ 2 = 0`. -/
@[simp]
theorem radialDeriv_two (d₀ d₁ : ℝ → ℝ) : radialDeriv d₀ d₁ 2 = 0 := by
  rw [radialDeriv_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]

/-- Vanishing of `radialDeriv` on $|t| \ge 2$. -/
theorem radialDeriv_eq_zero_of_two_le (d₀ d₁ : ℝ → ℝ) {t : ℝ} (ht : 2 ≤ |t|) :
    radialDeriv d₀ d₁ t = 0 := by
  rw [radialDeriv_def, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr ht)]

/-- `radialDeriv d₀ d₁` agrees with `d₀` on $[0, 1]$ when `d₀ 1 = d₁ 1`. -/
theorem radialDeriv_eq_inner_of_Icc {d₀ d₁ : ℝ → ℝ} (hd1 : d₀ 1 = d₁ 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : radialDeriv d₀ d₁ t = d₀ t := by
  rcases ht1.eq_or_lt with rfl | hlt
  · simp [hd1]
  · rw [radialDeriv_def, ite_eq_left (by rwa [abs_of_nonneg ht0]), ite_eq_left ht0]

/-- `radialDeriv d₀ d₁` agrees with `d₁` on $[1, 2]$ when `d₁ 2 = 0`. -/
theorem radialDeriv_eq_outer_of_Icc {d₀ d₁ : ℝ → ℝ} (hd2 : d₁ 2 = 0) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : radialDeriv d₀ d₁ t = d₁ t := by
  have ht0 : 0 ≤ t := by linarith
  rcases ht2.eq_or_lt with rfl | hlt
  · simp [hd2]
  · rw [radialDeriv_def, ite_eq_right (by rw [abs_of_nonneg ht0]; linarith),
      ite_eq_left (by rwa [abs_of_nonneg ht0]), ite_eq_left ht0]

private lemma continuousAt_radialDeriv_of_nonneg {d₀ d₁ : ℝ → ℝ}
    (hd₀ : ContinuousOn d₀ (Icc 0 1)) (hd₁ : ContinuousOn d₁ (Icc 1 2))
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (radialDeriv d₀ d₁) t := by
  rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
  · rcases ht.eq_or_lt with rfl | hpos
    · have hge : ContinuousWithinAt (radialDeriv d₀ d₁) (Ici (0 : ℝ)) 0 := by
        refine (hd₀ 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
          (radialDeriv_eq_inner_of_Icc hd1 le_rfl zero_le_one)
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
            with s hs1 hs0
          exact ⟨hs0, hs1.le⟩
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
            with s hs1 hs0
          exact radialDeriv_eq_inner_of_Icc hd1 hs0 hs1.le
      have hle : ContinuousWithinAt (radialDeriv d₀ d₁) (Iic (0 : ℝ)) 0 := by
        have hge' : ContinuousWithinAt (radialDeriv d₀ d₁) (Ici (0 : ℝ)) (-(0 : ℝ)) := by
          simpa only [neg_zero] using hge
        have hmap : MapsTo (Neg.neg : ℝ → ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun _ hs ↦
          mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs))
        have hcomp : ContinuousWithinAt (fun s : ℝ ↦ -radialDeriv d₀ d₁ (-s)) (Iic (0 : ℝ)) 0 :=
          (hge'.comp continuous_neg.continuousWithinAt hmap).neg
        refine hcomp.congr (fun s _ ↦ ?_) (by simp [hd0])
        rw [radialDeriv_neg hd0, neg_neg]
      exact continuousAt_of_Iic_Ici hle hge
    · refine (hd₀.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hpos hlt1)
        Ioo_subset_Icc_self)).congr ?_
      filter_upwards [Ioo_mem_nhds hpos hlt1] with s hs
      exact (radialDeriv_eq_inner_of_Icc hd1 hs.1.le hs.2.le).symm
  · refine continuousAt_of_Iic_Ici ?_ ?_
    · refine (hd₀ 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
        (by rw [radialDeriv_eq_inner_of_Icc hd1 zero_le_one le_rfl])
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with s hs0 hs1
        exact ⟨hs0.le, hs1⟩
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with s hs0 hs1
        exact radialDeriv_eq_inner_of_Icc hd1 hs0.le hs1
    · refine (hd₁ 1 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
        (by rw [radialDeriv_eq_outer_of_Icc hd2 le_rfl (by norm_num)])
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs2 hs1
        exact ⟨hs1, hs2.le⟩
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs2 hs1
        exact radialDeriv_eq_outer_of_Icc hd2 hs1 hs2.le
  · rcases lt_trichotomy t 2 with hlt2 | rfl | hgt2
    · refine (hd₁.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hgt1 hlt2)
        Ioo_subset_Icc_self)).congr ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
      exact (radialDeriv_eq_outer_of_Icc hd2 hs.1.le hs.2.le).symm
    · refine continuousAt_of_Iic_Ici ?_ ?_
      · refine (hd₁ 2 ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
          (by rw [radialDeriv_two, hd2])
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨hs1.le, hs2⟩
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact radialDeriv_eq_outer_of_Icc hd2 hs1.le hs2
      · refine continuousWithinAt_const.congr (fun s hs ↦ ?_) (radialDeriv_two d₀ d₁)
        exact radialDeriv_eq_zero_of_two_le d₀ d₁ (le_trans hs (le_abs_self s))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hgt2] with s hs
      exact (radialDeriv_eq_zero_of_two_le d₀ d₁ (le_trans hs.le (le_abs_self s))).symm

/-- Global continuity of `radialDeriv d₀ d₁`. -/
theorem continuous_radialDeriv {d₀ d₁ : ℝ → ℝ}
    (hd₀ : ContinuousOn d₀ (Icc 0 1)) (hd₁ : ContinuousOn d₁ (Icc 1 2))
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0) :
    Continuous (radialDeriv d₀ d₁) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact continuousAt_radialDeriv_of_nonneg hd₀ hd₁ hd0 hd1 hd2 ht
  · have hpos := continuousAt_radialDeriv_of_nonneg hd₀ hd₁ hd0 hd1 hd2 (neg_pos.mpr ht).le
    have hcomp : ContinuousAt (fun s : ℝ ↦ -radialDeriv d₀ d₁ (-s)) t :=
      (hpos.comp continuous_neg.continuousAt).neg
    refine hcomp.congr ?_
    filter_upwards with s
    rw [radialDeriv_neg hd0, neg_neg]

private lemma hasDerivAt_radialKernel_of_pos {p₀ p₁ d₀ d₁ : ℝ → ℝ}
    (hp₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ t) t)
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialKernel p₀ p₁) (radialDeriv d₀ d₁ t) t := by
  rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
  · refine ((hp₀ t ⟨ht.le, hlt1.le⟩).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht hlt1] with s hs
      exact radialKernel_eq_inner_of_Icc h01 hs.1.le hs.2.le
    · rw [radialDeriv_eq_inner_of_Icc hd1 ht.le hlt1.le]
  · refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hp : HasDerivWithinAt p₀ (radialDeriv d₀ d₁ 1) (Iic 1) 1 := by
        simpa [hd1] using (hp₀ 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt (s := Iic 1)
      refine hp.congr_of_eventuallyEq ?_ (radialKernel_eq_inner_of_Icc h01 zero_le_one le_rfl)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs0 hs1
      exact radialKernel_eq_inner_of_Icc h01 hs0.le hs1
    · have hp : HasDerivWithinAt p₁ (radialDeriv d₀ d₁ 1) (Ici 1) 1 := by
        simpa using (hp₁ 1 ⟨le_rfl, by norm_num⟩).hasDerivWithinAt (s := Ici 1)
      refine hp.congr_of_eventuallyEq ?_
        (radialKernel_eq_outer_of_Icc h12 le_rfl (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with s hs2 hs1
      exact radialKernel_eq_outer_of_Icc h12 hs1 hs2.le
  · rcases lt_trichotomy t 2 with hlt2 | rfl | hgt2
    · refine ((hp₁ t ⟨hgt1.le, hlt2.le⟩).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
        exact radialKernel_eq_outer_of_Icc h12 hs.1.le hs.2.le
      · rw [radialDeriv_eq_outer_of_Icc hd2 hgt1.le hlt2.le]
    · refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hp : HasDerivWithinAt p₁ (radialDeriv d₀ d₁ 2) (Iic 2) 2 := by
          simpa [hd2] using (hp₁ 2 ⟨by norm_num, le_rfl⟩).hasDerivWithinAt (s := Iic 2)
        refine hp.congr_of_eventuallyEq ?_
          (radialKernel_eq_outer_of_Icc h12 (by norm_num) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact radialKernel_eq_outer_of_Icc h12 hs1.le hs2
      · have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (radialDeriv d₀ d₁ 2) (Ici 2) 2 := by
          simpa using (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt
        refine hz.congr (fun s hs ↦ ?_) (radialKernel_two p₀ p₁)
        exact radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans hs (le_abs_self s))
    · have hz : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (radialDeriv d₀ d₁ t) t := by
        rw [radialDeriv_eq_zero_of_two_le d₀ d₁ (le_trans hgt2.le (le_abs_self t))]
        exact hasDerivAt_const t (0 : ℝ)
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with s hs
      exact radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans hs.le (le_abs_self s))

/-- Global derivative of `radialKernel p₀ p₁` on $\mathbb{R}$. -/
theorem hasDerivAt_radialKernel {p₀ p₁ d₀ d₁ : ℝ → ℝ}
    (hp₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ t) t)
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0) (t : ℝ) :
    HasDerivAt (radialKernel p₀ p₁) (radialDeriv d₀ d₁ t) t := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · exact hasDerivAt_radialKernel_of_pos hp₀ hp₁ h01 h12 hd1 hd2 ht
  · have hright : HasDerivWithinAt (radialKernel p₀ p₁) 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt p₀ 0 (Ici 0) 0 := by
        simpa [hd0] using (hp₀ 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq ?_ (radialKernel_eq_inner_of_Icc h01 le_rfl zero_le_one)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs1 hs0
      exact radialKernel_eq_inner_of_Icc h01 hs0 hs1.le
    have hleft : HasDerivWithinAt (radialKernel p₀ p₁) 0 (Iic 0) 0 := by
      have hright' : HasDerivWithinAt (radialKernel p₀ p₁) 0 (Ici 0) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hright
      have hcomp := hright'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
      simpa [Function.comp_def, radialKernel_neg] using hcomp
    simpa [hd0] using hasDerivAt_of_Iic_Ici hleft hright
  · have hpos := hasDerivAt_radialKernel_of_pos hp₀ hp₁ h01 h12 hd1 hd2 (neg_pos.mpr ht)
    have hcomp := hpos.comp t (hasDerivAt_neg t)
    simpa [Function.comp_def, radialKernel_neg, radialDeriv_neg hd0] using hcomp

/-- The derivative of `radialKernel p₀ p₁` everywhere equals `radialDeriv d₀ d₁`. -/
theorem deriv_radialKernel {p₀ p₁ d₀ d₁ : ℝ → ℝ}
    (hp₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ t) t)
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0) (t : ℝ) :
    deriv (radialKernel p₀ p₁) t = radialDeriv d₀ d₁ t :=
  (hasDerivAt_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 t).deriv

/-- Global $C^1(\mathbb{R})$ regularity of `radialKernel p₀ p₁`. -/
theorem contDiff_one_radialKernel {p₀ p₁ d₀ d₁ : ℝ → ℝ}
    (hp₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ t) t)
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (hd₀_cont : ContinuousOn d₀ (Icc 0 1)) (hd₁_cont : ContinuousOn d₁ (Icc 1 2))
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0) :
    ContDiff ℝ 1 (radialKernel p₀ p₁) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 t).differentiableAt, ?_⟩
  have heq : deriv (radialKernel p₀ p₁) = radialDeriv d₀ d₁ := funext fun t ↦
    (hasDerivAt_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 t).deriv
  rw [heq]
  exact continuous_radialDeriv hd₀_cont hd₁_cont hd0 hd1 hd2

private lemma hasDerivAt_radialDeriv_of_pos {d₀ d₁ dd₀ dd₁ : ℝ → ℝ}
    (hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d₀ (dd₀ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0)
    (hdd1 : dd₀ 1 = dd₁ 1) (hdd2 : dd₁ 2 = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialDeriv d₀ d₁) (radialKernel dd₀ dd₁ t) t := by
  rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
  · refine ((hd₀ t ⟨ht.le, hlt1.le⟩).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht hlt1] with s hs
      exact radialDeriv_eq_inner_of_Icc hd1 hs.1.le hs.2.le
    · rw [radialKernel_eq_inner_of_Icc hdd1 ht.le hlt1.le]
  · refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hp : HasDerivWithinAt d₀ (radialKernel dd₀ dd₁ 1) (Iic 1) 1 := by
        simpa [hdd1] using (hd₀ 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt (s := Iic 1)
      refine hp.congr_of_eventuallyEq ?_ (radialDeriv_eq_inner_of_Icc hd1 zero_le_one le_rfl)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs0 hs1
      exact radialDeriv_eq_inner_of_Icc hd1 hs0.le hs1
    · have hp : HasDerivWithinAt d₁ (radialKernel dd₀ dd₁ 1) (Ici 1) 1 := by
        simpa using (hd₁ 1 ⟨le_rfl, by norm_num⟩).hasDerivWithinAt (s := Ici 1)
      refine hp.congr_of_eventuallyEq ?_ (radialDeriv_eq_outer_of_Icc hd2 le_rfl (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with s hs2 hs1
      exact radialDeriv_eq_outer_of_Icc hd2 hs1 hs2.le
  · rcases lt_trichotomy t 2 with hlt2 | rfl | hgt2
    · refine ((hd₁ t ⟨hgt1.le, hlt2.le⟩).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
        exact radialDeriv_eq_outer_of_Icc hd2 hs.1.le hs.2.le
      · rw [radialKernel_eq_outer_of_Icc hdd2 hgt1.le hlt2.le]
    · refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hp : HasDerivWithinAt d₁ (radialKernel dd₀ dd₁ 2) (Iic 2) 2 := by
          simpa [hdd2] using (hd₁ 2 ⟨by norm_num, le_rfl⟩).hasDerivWithinAt (s := Iic 2)
        refine hp.congr_of_eventuallyEq ?_
          (radialDeriv_eq_outer_of_Icc hd2 (by norm_num) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact radialDeriv_eq_outer_of_Icc hd2 hs1.le hs2
      · have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (radialKernel dd₀ dd₁ 2) (Ici 2) 2 := by
          simpa using (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt
        refine hz.congr (fun s hs ↦ ?_) (radialDeriv_two d₀ d₁)
        exact radialDeriv_eq_zero_of_two_le d₀ d₁ (le_trans hs (le_abs_self s))
    · have hz : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (radialKernel dd₀ dd₁ t) t := by
        rw [radialKernel_eq_zero_of_two_le dd₀ dd₁ (le_trans hgt2.le (le_abs_self t))]
        exact hasDerivAt_const t (0 : ℝ)
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with s hs
      exact radialDeriv_eq_zero_of_two_le d₀ d₁ (le_trans hs.le (le_abs_self s))

/-- Global derivative of `radialDeriv d₀ d₁` on $\mathbb{R}$ equals `radialKernel dd₀ dd₁`. -/
theorem hasDerivAt_radialDeriv {d₀ d₁ dd₀ dd₁ : ℝ → ℝ}
    (hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d₀ (dd₀ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0)
    (hdd1 : dd₀ 1 = dd₁ 1) (hdd2 : dd₁ 2 = 0) (t : ℝ) :
    HasDerivAt (radialDeriv d₀ d₁) (radialKernel dd₀ dd₁ t) t := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · exact hasDerivAt_radialDeriv_of_pos hd₀ hd₁ hd1 hd2 hdd1 hdd2 ht
  · have hright : HasDerivWithinAt (radialDeriv d₀ d₁) (dd₀ 0) (Ici 0) 0 := by
      have hp : HasDerivWithinAt d₀ (dd₀ 0) (Ici 0) 0 :=
        (hd₀ 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq ?_ (radialDeriv_eq_inner_of_Icc hd1 le_rfl zero_le_one)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs1 hs0
      exact radialDeriv_eq_inner_of_Icc hd1 hs0 hs1.le
    have hleft : HasDerivWithinAt (radialDeriv d₀ d₁) (dd₀ 0) (Iic 0) 0 := by
      have hright' : HasDerivWithinAt (radialDeriv d₀ d₁) (dd₀ 0) (Ici 0) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hright
      have hcomp := (hright'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))).neg
      refine hcomp.congr_deriv (by ring) |>.congr (fun s _ ↦ ?_) (by simp [hd0])
      dsimp only [Pi.neg_apply, Function.comp_def]
      rw [radialDeriv_neg hd0, neg_neg]
    simpa using hasDerivAt_of_Iic_Ici hleft hright
  · have hpos := hasDerivAt_radialDeriv_of_pos hd₀ hd₁ hd1 hd2 hdd1 hdd2 (neg_pos.mpr ht)
    have hcomp := (hpos.comp t (hasDerivAt_neg t)).neg
    refine hcomp.congr_deriv (by rw [radialKernel_neg]; ring) |>.congr_of_eventuallyEq ?_
    filter_upwards with s
    dsimp only [Pi.neg_apply, Function.comp_def]
    rw [radialDeriv_neg hd0, neg_neg]

/-- The derivative of `radialDeriv d₀ d₁` everywhere equals `radialKernel dd₀ dd₁`. -/
theorem deriv_radialDeriv {d₀ d₁ dd₀ dd₁ : ℝ → ℝ}
    (hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d₀ (dd₀ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0)
    (hdd1 : dd₀ 1 = dd₁ 1) (hdd2 : dd₁ 2 = 0) (t : ℝ) :
    deriv (radialDeriv d₀ d₁) t = radialKernel dd₀ dd₁ t :=
  (hasDerivAt_radialDeriv hd₀ hd₁ hd0 hd1 hd2 hdd1 hdd2 t).deriv

/-- Global $C^2(\mathbb{R})$ regularity of `radialKernel p₀ p₁`. -/
theorem contDiff_two_radialKernel {p₀ p₁ d₀ d₁ dd₀ dd₁ : ℝ → ℝ}
    (hp₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ t) t)
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d₀ (dd₀ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (hdd₀_cont : ContinuousOn dd₀ (Icc 0 1)) (hdd₁_cont : ContinuousOn dd₁ (Icc 1 2))
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0)
    (hdd1 : dd₀ 1 = dd₁ 1) (hdd2 : dd₁ 2 = 0) :
    ContDiff ℝ 2 (radialKernel p₀ p₁) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 t).differentiableAt,
    by simp, ?_⟩
  have heq : deriv (radialKernel p₀ p₁) = radialDeriv d₀ d₁ := funext fun t ↦
    (hasDerivAt_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 t).deriv
  rw [heq, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_radialDeriv hd₀ hd₁ hd0 hd1 hd2 hdd1 hdd2 t).differentiableAt, ?_⟩
  have heq2 : deriv (radialDeriv d₀ d₁) = radialKernel dd₀ dd₁ := funext fun t ↦
    (hasDerivAt_radialDeriv hd₀ hd₁ hd0 hd1 hd2 hdd1 hdd2 t).deriv
  rw [heq2]
  exact continuous_radialKernel hdd₀_cont hdd₁_cont hdd1 hdd2

/-- If `radialKernel p₀ p₁` has mismatched one-sided derivatives at `t = 1`, it is not
differentiable at `1` (hence not `C¹`). -/
theorem not_differentiableAt_radialKernel_one_of_deriv_ne {p₀ p₁ : ℝ → ℝ} {m₁ m₂ : ℝ}
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hp₀ : HasDerivAt p₀ m₁ 1) (hp₁ : HasDerivAt p₁ m₂ 1) (hne : m₁ ≠ m₂) :
    ¬ DifferentiableAt ℝ (radialKernel p₀ p₁) 1 := by
  intro hd
  have hL : HasDerivWithinAt (radialKernel p₀ p₁) m₁ (Iic 1) 1 := by
    refine hp₀.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (radialKernel_eq_inner_of_Icc h01 zero_le_one le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with s hs0 hs1
    exact radialKernel_eq_inner_of_Icc h01 hs0.le hs1
  have hR : HasDerivWithinAt (radialKernel p₀ p₁) m₂ (Ici 1) 1 := by
    refine hp₁.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (radialKernel_eq_outer_of_Icc h12 le_rfl (by norm_num))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      self_mem_nhdsWithin] with s hs2 hs1
    exact radialKernel_eq_outer_of_Icc h12 hs1 hs2.le
  have e1 := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
  have e2 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
  exact hne (e1.symm.trans e2)

/-- Obstruction to $C^2(\mathbb{R})$: mismatched left and right derivatives of `deriv φ` at `c`. -/
theorem not_contDiff_two_of_secondDeriv_jump {φ : ℝ → ℝ} {c v₁ v₂ : ℝ}
    (hL : HasDerivWithinAt (deriv φ) v₁ (Iic c) c)
    (hR : HasDerivWithinAt (deriv φ) v₂ (Ici c) c) (hne : v₁ ≠ v₂) :
    ¬ ContDiff ℝ 2 φ := by
  intro h2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2
  have hd : DifferentiableAt ℝ (deriv φ) c := (h2.2.2.differentiable one_ne_zero) c
  have e1 := (uniqueDiffWithinAt_Iic c).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
  have e2 := (uniqueDiffWithinAt_Ici c).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
  exact hne (e1.symm.trans e2)

/-- Obstruction to $C^3(\mathbb{R})$: mismatched left and right derivatives of `iteratedDeriv 2 φ`
at `c`. -/
theorem not_contDiff_three_of_thirdDeriv_jump {φ : ℝ → ℝ} {c v₁ v₂ : ℝ}
    (hL : HasDerivWithinAt (iteratedDeriv 2 φ) v₁ (Iic c) c)
    (hR : HasDerivWithinAt (iteratedDeriv 2 φ) v₂ (Ici c) c) (hne : v₁ ≠ v₂) :
    ¬ ContDiff ℝ 3 φ := by
  intro h3
  have hd : DifferentiableAt ℝ (iteratedDeriv 2 φ) c :=
    (h3.differentiable_iteratedDeriv' 2) c
  have e1 := (uniqueDiffWithinAt_Iic c).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
  have e2 := (uniqueDiffWithinAt_Ici c).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
  exact hne (e1.symm.trans e2)

/-- Obstruction to $C^3(\mathbb{R})$ for an even function: if the right third derivative at `0`
exists and is nonzero, then `φ` cannot be `C³` on $\mathbb{R}$. -/
theorem not_contDiff_three_of_even_thirdDeriv_ne_zero {φ : ℝ → ℝ} {v : ℝ}
    (heven : ∀ t : ℝ, φ (-t) = φ t)
    (hR : HasDerivWithinAt (iteratedDeriv 2 φ) v (Ici 0) 0) (hv : v ≠ 0) :
    ¬ ContDiff ℝ 3 φ := by
  intro h3
  have hd : DifferentiableAt ℝ (iteratedDeriv 2 φ) 0 :=
    (h3.differentiable_iteratedDeriv' 2) 0
  have heven2 : ∀ t : ℝ, iteratedDeriv 2 φ (-t) = iteratedDeriv 2 φ t := by
    intro t
    have hcomp : (fun x : ℝ ↦ φ (-x)) = φ := funext heven
    have hneg := iteratedDeriv_comp_neg 2 φ t
    rw [hcomp] at hneg
    simp only [even_two, Even.neg_one_pow, one_smul] at hneg
    exact hneg.symm
  have hL : HasDerivWithinAt (iteratedDeriv 2 φ) (-v) (Iic 0) 0 := by
    have hR' : HasDerivWithinAt (iteratedDeriv 2 φ) v (Ici 0) (-(0 : ℝ)) := by
      simpa only [neg_zero] using hR
    have hcomp := hR'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
    simpa [Function.comp_def, heven2] using hcomp
  have e1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
  have e2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
  apply hv
  linarith

/-- Left derivative transfer for `deriv φ` from an open interval `(a, b)` to `Iic b`. -/
theorem hasDerivWithinAt_deriv_Iic {φ f f' : ℝ → ℝ} {a b v : ℝ}
    (hab : a < b) (hcont1 : ContinuousAt (deriv φ) b)
    (hφ : ∀ x ∈ Ioo a b, φ x = f x)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : HasDerivWithinAt f' v (Iic b) b) :
    HasDerivWithinAt (deriv φ) v (Iic b) b := by
  have h_eq_Ioo : ∀ x ∈ Ioo a b, deriv φ x = f' x := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hφ
    rw [hev.deriv_eq, (hf x hx).deriv]
  have hlim_φ : Tendsto (deriv φ) (𝓝[Iio b] b) (𝓝 (deriv φ b)) :=
    hcont1.continuousWithinAt.mono Iio_subset_Iic_self
  have hlim_f' : Tendsto f' (𝓝[Iio b] b) (𝓝 (f' b)) :=
    hf'.continuousWithinAt.mono Iio_subset_Iic_self
  have h_eq_b : deriv φ b = f' b := by
    have _ : (𝓝[Iio b] b).NeBot := nhdsWithin_Iio_neBot le_rfl
    refine tendsto_nhds_unique (hlim_φ.congr' ?_) hlim_f'
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact h_eq_Ioo x hx
  refine hf'.congr_of_eventuallyEq ?_ h_eq_b
  filter_upwards [Ioc_mem_nhdsLE hab] with x hx
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact h_eq_b
  · exact h_eq_Ioo x ⟨hx.1, hlt⟩

/-- Right derivative transfer for `deriv φ` from an open interval `(a, b)` to `Ici a`. -/
theorem hasDerivWithinAt_deriv_Ici {φ f f' : ℝ → ℝ} {a b v : ℝ}
    (hab : a < b) (hcont1 : ContinuousAt (deriv φ) a)
    (hφ : ∀ x ∈ Ioo a b, φ x = f x)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : HasDerivWithinAt f' v (Ici a) a) :
    HasDerivWithinAt (deriv φ) v (Ici a) a := by
  have h_eq_Ioo : ∀ x ∈ Ioo a b, deriv φ x = f' x := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hφ
    rw [hev.deriv_eq, (hf x hx).deriv]
  have hlim_φ : Tendsto (deriv φ) (𝓝[Ioi a] a) (𝓝 (deriv φ a)) :=
    hcont1.continuousWithinAt.mono Ioi_subset_Ici_self
  have hlim_f' : Tendsto f' (𝓝[Ioi a] a) (𝓝 (f' a)) :=
    hf'.continuousWithinAt.mono Ioi_subset_Ici_self
  have h_eq_a : deriv φ a = f' a := by
    have _ : (𝓝[Ioi a] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine tendsto_nhds_unique (hlim_φ.congr' ?_) hlim_f'
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact h_eq_Ioo x hx
  refine hf'.congr_of_eventuallyEq ?_ h_eq_a
  filter_upwards [Ico_mem_nhdsGE hab] with x hx
  rcases hx.1.eq_or_lt with hlt | hlt
  · exact hlt ▸ h_eq_a
  · exact h_eq_Ioo x ⟨hlt, hx.2⟩

/-- Left derivative transfer for `iteratedDeriv 2 φ` from an open interval `(a, b)` to `Iic b`. -/
theorem hasDerivWithinAt_iteratedDeriv_two_Iic {φ f f' f'' : ℝ → ℝ} {a b v : ℝ}
    (hab : a < b) (hcont2 : ContinuousAt (iteratedDeriv 2 φ) b)
    (hφ : ∀ x ∈ Ioo a b, φ x = f x)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : HasDerivWithinAt f'' v (Iic b) b) :
    HasDerivWithinAt (iteratedDeriv 2 φ) v (Iic b) b := by
  have h_eq_Ioo : ∀ x ∈ Ioo a b, iteratedDeriv 2 φ x = f'' x := by
    intro x hx
    have hev1 : ∀ y ∈ Ioo a b, deriv φ y = f' y := by
      intro y hy
      have hev : φ =ᶠ[𝓝 y] f := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) hφ
      rw [hev.deriv_eq, (hf y hy).deriv]
    have hev2 : deriv φ =ᶠ[𝓝 x] f' := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hev1
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, show (1 : ℕ) = 0 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_zero, hev2.deriv_eq, (hf' x hx).deriv]
  have hlim_φ : Tendsto (iteratedDeriv 2 φ) (𝓝[Iio b] b) (𝓝 (iteratedDeriv 2 φ b)) :=
    hcont2.continuousWithinAt.mono Iio_subset_Iic_self
  have hlim_f'' : Tendsto f'' (𝓝[Iio b] b) (𝓝 (f'' b)) :=
    hf''.continuousWithinAt.mono Iio_subset_Iic_self
  have h_eq_b : iteratedDeriv 2 φ b = f'' b := by
    have _ : (𝓝[Iio b] b).NeBot := nhdsWithin_Iio_neBot le_rfl
    refine tendsto_nhds_unique (hlim_φ.congr' ?_) hlim_f''
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact h_eq_Ioo x hx
  refine hf''.congr_of_eventuallyEq ?_ h_eq_b
  filter_upwards [Ioc_mem_nhdsLE hab] with x hx
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact h_eq_b
  · exact h_eq_Ioo x ⟨hx.1, hlt⟩

/-- Right derivative transfer for `iteratedDeriv 2 φ` from an open interval `(a, b)` to
`Ici a`. -/
theorem hasDerivWithinAt_iteratedDeriv_two_Ici {φ f f' f'' : ℝ → ℝ} {a b v : ℝ}
    (hab : a < b) (hcont2 : ContinuousAt (iteratedDeriv 2 φ) a)
    (hφ : ∀ x ∈ Ioo a b, φ x = f x)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : HasDerivWithinAt f'' v (Ici a) a) :
    HasDerivWithinAt (iteratedDeriv 2 φ) v (Ici a) a := by
  have h_eq_Ioo : ∀ x ∈ Ioo a b, iteratedDeriv 2 φ x = f'' x := by
    intro x hx
    have hev1 : ∀ y ∈ Ioo a b, deriv φ y = f' y := by
      intro y hy
      have hev : φ =ᶠ[𝓝 y] f := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) hφ
      rw [hev.deriv_eq, (hf y hy).deriv]
    have hev2 : deriv φ =ᶠ[𝓝 x] f' := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hev1
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, show (1 : ℕ) = 0 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_zero, hev2.deriv_eq, (hf' x hx).deriv]
  have hlim_φ : Tendsto (iteratedDeriv 2 φ) (𝓝[Ioi a] a) (𝓝 (iteratedDeriv 2 φ a)) :=
    hcont2.continuousWithinAt.mono Ioi_subset_Ici_self
  have hlim_f'' : Tendsto f'' (𝓝[Ioi a] a) (𝓝 (f'' a)) :=
    hf''.continuousWithinAt.mono Ioi_subset_Ici_self
  have h_eq_a : iteratedDeriv 2 φ a = f'' a := by
    have _ : (𝓝[Ioi a] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine tendsto_nhds_unique (hlim_φ.congr' ?_) hlim_f''
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact h_eq_Ioo x hx
  refine hf''.congr_of_eventuallyEq ?_ h_eq_a
  filter_upwards [Ico_mem_nhdsGE hab] with x hx
  rcases hx.1.eq_or_lt with hlt | hlt
  · exact hlt ▸ h_eq_a
  · exact h_eq_Ioo x ⟨hlt, hx.2⟩

/-! ### 5. Approximation Order Characterization and Refutation on $[0, 1]$ -/

/-- Sufficient criterion for `HasApproxOrder (radialKernel p₀ p₁) L`: if the kernel is integrable
with nonzero integral and every monomial shift sum $\sum_{m=-1}^2 (t - m)^k \phi(t - m)$ is
constant on $[0, 1]$ for `k < L`, then `HasApproxOrder φ L` holds. -/
theorem hasApproxOrder_radialKernel_of_moments {p₀ p₁ : ℝ → ℝ} {L : ℕ}
    (hint : Integrable (radialKernel p₀ p₁))
    (hne : ∫ t : ℝ, radialKernel p₀ p₁ t ≠ 0)
    (hmom : ∀ k : ℕ, k < L → ∃ Ck : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      (∑ m ∈ Finset.Icc (-1 : ℤ) 2, (t - (m : ℝ)) ^ k * radialKernel p₀ p₁ (t - (m : ℝ))) = Ck) :
    HasApproxOrder (radialKernel p₀ p₁) L := by
  refine ⟨hint, hne, fun P hP ↦ ?_⟩
  choose C hC using fun k : {k : ℕ // k < L} ↦ hmom k.1 k.2
  let CP : ℝ := ∑ k ∈ Finset.range L, P.coeff k * if hk : k < L then C ⟨k, hk⟩ else 0
  refine ⟨CP, ae_of_all _ fun t ↦ ?_⟩
  let u : ℝ := t - (⌊t⌋ : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hsum := hasSum_int_sub_of_support_two
    (g := fun x : ℝ ↦ P.eval x * radialKernel p₀ p₁ x)
    (fun r hr ↦ by rw [radialKernel_eq_zero_of_two_le p₀ p₁ hr, mul_zero]) t
  have hval : (∑ m ∈ Finset.Icc (-1 : ℤ) 2,
      P.eval (u - (m : ℝ)) * radialKernel p₀ p₁ (u - (m : ℝ))) = CP := by
    have hP_eval : ∀ x : ℝ, P.eval x = ∑ k ∈ Finset.range L, P.coeff k * x ^ k := by
      intro x
      rw [Polynomial.eval_eq_sum_range' hP]
    simp_rw [hP_eval, Finset.sum_mul, Finset.sum_comm (s := Finset.Icc (-1 : ℤ) 2)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [dite_eq_left hk, hC ⟨k, hk⟩ u hu]
  dsimp only [u] at hval
  rw [hval] at hsum
  exact hsum

/-- Necessary criterion / refutation of approximation order for a continuous cardinal
`radialKernel p₀ p₁`: if `1 ≤ k`, `t₀ ∈ Ioo 0 1`, and the `k`-th shift moment at `t₀` is nonzero,
then `¬ HasApproxOrder (radialKernel p₀ p₁) (k + 1)`. -/
theorem not_hasApproxOrder_of_moment_ne {p₀ p₁ : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hcont : Continuous (radialKernel p₀ p₁))
    (h0 : p₀ 0 = 1) (h1 : p₁ 1 = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hmom_ne : (∑ m ∈ Finset.Icc (-1 : ℤ) 2,
      (t₀ - (m : ℝ)) ^ k * radialKernel p₀ p₁ (t₀ - (m : ℝ))) ≠ 0) :
    ¬ HasApproxOrder (radialKernel p₀ p₁) (k + 1) := by
  intro hao
  let P : ℝ[X] := Polynomial.X ^ k
  have hdeg : P.natDegree < k + 1 := by
    rw [Polynomial.natDegree_X_pow]
    omega
  obtain ⟨C, hC⟩ := hao.2.2 P hdeg
  let g : ℝ → ℝ := fun t ↦
    ∑ m ∈ Finset.Icc (-1 : ℤ) 2, (t - (m : ℝ)) ^ k * radialKernel p₀ p₁ (t - (m : ℝ))
  have hg_cont : Continuous g := by
    have hg_eq : g = fun t : ℝ ↦
        (t - ((-1 : ℤ) : ℝ)) ^ k * radialKernel p₀ p₁ (t - ((-1 : ℤ) : ℝ)) +
        (t - ((0 : ℤ) : ℝ)) ^ k * radialKernel p₀ p₁ (t - ((0 : ℤ) : ℝ)) +
        (t - ((1 : ℤ) : ℝ)) ^ k * radialKernel p₀ p₁ (t - ((1 : ℤ) : ℝ)) +
        (t - ((2 : ℤ) : ℝ)) ^ k * radialKernel p₀ p₁ (t - ((2 : ℤ) : ℝ)) := by
      ext t
      exact sum_Icc_neg_one_two _
    rw [hg_eq]
    fun_prop
  have hg_eq_ae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → g t = C := by
    filter_upwards [hC] with t ht htIoo
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨htIoo.1.le, htIoo.2⟩
    have hs := hasSum_int_sub_of_support_two
      (g := fun x : ℝ ↦ x ^ k * radialKernel p₀ p₁ x)
      (fun r hr ↦ by rw [radialKernel_eq_zero_of_two_le p₀ p₁ hr, mul_zero]) t
    have hP : (fun i : ℤ ↦ P.eval (t - (i : ℝ)) * radialKernel p₀ p₁ (t - (i : ℝ))) =
        fun i : ℤ ↦ (t - (i : ℝ)) ^ k * radialKernel p₀ p₁ (t - (i : ℝ)) := by
      ext i; simp [P]
    rw [hP] at ht
    rw [hfl, Int.cast_zero, sub_zero] at hs
    exact hs.unique ht
  have hg_eq_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, g t = C := by
    intro t ht
    by_contra hne
    have hopen : IsOpen {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ g s ≠ C} :=
      isOpen_Ioo.inter (isOpen_ne.preimage hg_cont)
    have hpos : 0 < volume {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ g s ≠ C} :=
      hopen.measure_pos volume ⟨t, ht, hne⟩
    have hzero : volume {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ g s ≠ C} = 0 := by
      rw [ae_iff] at hg_eq_ae
      simpa only [Classical.not_imp] using hg_eq_ae
    exact hpos.ne' hzero
  have hg_eq_Icc : ∀ t ∈ Icc (0 : ℝ) 1, g t = C := by
    have hcl : closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ioo zero_lt_one.ne
    have hsub : closure (Ioo (0 : ℝ) 1) ⊆ {s : ℝ | g s = C} :=
      (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr hg_eq_Ioo
    intro t ht
    exact hsub (hcl ▸ ht)
  have hC0 : g 0 = 0 := by
    dsimp [g]
    rw [sum_Icc_neg_one_two]
    have h0' : radialKernel p₀ p₁ 0 = 1 := by simp [h0]
    have h1' : radialKernel p₀ p₁ 1 = 0 := by simp [h1]
    have hm1' : radialKernel p₀ p₁ (-1) = 0 := by rw [radialKernel_neg]; exact h1'
    have hm2' : radialKernel p₀ p₁ (-2) = 0 := by
      rw [radialKernel_neg]; exact radialKernel_two p₀ p₁
    have hk0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
    simp [h0', h1', hm1', hm2', hk0]
  have hC_zero : C = 0 := (hg_eq_Icc 0 ⟨le_rfl, zero_le_one⟩).symm.trans hC0
  exact hmom_ne ((hg_eq_Icc t₀ ⟨ht₀.1.le, ht₀.2.le⟩).trans hC_zero)

/-- Necessary vanishing of the `k`-th shift moment on `(0, 1)` for continuous cardinal
`radialKernel` of approximation order `k + 1` (`1 ≤ k`). -/
theorem moment_eq_zero_of_hasApproxOrder {p₀ p₁ : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hcont : Continuous (radialKernel p₀ p₁)) (h0 : p₀ 0 = 1) (h1 : p₁ 1 = 0)
    (hao : HasApproxOrder (radialKernel p₀ p₁) (k + 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∑ m ∈ Finset.Icc (-1 : ℤ) 2,
      (t - (m : ℝ)) ^ k * radialKernel p₀ p₁ (t - (m : ℝ))) = 0 := by
  by_contra hne
  exact not_hasApproxOrder_of_moment_ne hk hcont h0 h1 ht hne hao

end

end Papers.arxiv_2511_17232
