module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2503_23386.LogPeriodicBridge
public import Papers.arxiv_2503_23386.SingleModeLogBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multi-Mode Log-Periodic Series and Mode Condensation

Formalization under standard Lean axioms of the infinite multi-mode Fourier and cosine series,
geometric convergence and stabilization beyond `N = 70`, and closed-form Poisson-kernel mode
condensation in Section 4 (Equations `\label{31}`–`\label{32}` and Figure 6) of Yukalov,
Yukalova, and Sornette, *"Self-Similar Bridge between Regular and Critical Regions"*
(`arXiv:2503.23386v1`).

## Main declarations

- `multiModeTerm`, `multiModeTerm_def`, `multiModeTerm_apply`, `multiModeProfilePartial`,
  `multiModeProfilePartial_def`, `multiModeProfilePartial_apply`, `multiModeProfile`,
  `multiModeProfile_def`, `multiModeProfile_apply`, `multiModeBridgePartial`,
  `multiModeBridgePartial_def`, `multiModeBridgePartial_apply`, `multiModeBridgePartial_pos`,
  `multiModeBridgePartial_at_zero`, `multiModeBridge`, `multiModeBridge_def`,
  `multiModeBridge_apply`, `multiModeBridge_pos`, `multiModeBridge_at_zero`,
  `multiModePair_re_eq`, `multiModeProfile_eq_re_bilateralSeries`: multi-mode cosine terms, partial
  sums, infinite series, self-similar exponential bridge approximants, and equivalence between
  the bilateral Hermitian Fourier pairs and real cosine harmonics.
- `summable_multiModeTerm`, `multiModeProfile_tail_bound`, `multiModeProfile_abs_sub_le`,
  `multiModeProfilePartial_cauchy_bound`, `fig6_to_10_stabilization_N70`: geometric convergence
  of multi-mode log-periodic profiles for `1 < μ`, explicit tail, envelope, and Cauchy error
  bounds, and quantitative stabilization beyond `N = 70` at `μ = 11 / 10`.
- `tsum_geometric_cos_eq_poissonKernel`, `tsum_geometric_succ_cos_eq_poissonKernel`,
  `multiModeProfile_const_phase`, `modeCondensation_resonance_values`: closed-form Poisson-kernel
  summation for equal phases and sharp resonance troughs and anti-resonance peaks.

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 4):
  - Equations `\label{31}`–`\label{32}`: `multiModeTerm`, `multiModeProfilePartial`,
    `multiModeProfile`, `multiModeBridgePartial`, `multiModeBridge`, `multiModePair_re_eq`,
    `multiModeProfile_eq_re_bilateralSeries`.
  - Geometric convergence and stabilization at `N = 70` (Figure 6):
    `summable_multiModeTerm`, `multiModeProfile_tail_bound`, `multiModeProfile_abs_sub_le`,
    `multiModeProfilePartial_cauchy_bound`, `fig6_to_10_stabilization_N70`.
  - Mode condensation at equal phases:
    `tsum_geometric_cos_eq_poissonKernel`, `tsum_geometric_succ_cos_eq_poissonKernel`,
    `multiModeProfile_const_phase`, `modeCondensation_resonance_values`.

## Formalization Notes

None in Equations `\label{31}`–`\label{32}` or Figure 6.
-/

@[expose] public section

open scoped Topology Real

namespace Papers.arxiv_2503_23386

section MultiModeSeriesAndFourier

/-- Harmonic log-periodic cosine mode
`(b / μ ^ n) * cos ((n + 1) * ω * log x + φ n)` indexed by `n : ℕ` (corresponding to the
`(n + 1)`-th harmonic with amplitude `b / μ ^ n`). -/
noncomputable def multiModeTerm (b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x + φ n)

/-- Definitional equality for `multiModeTerm`. -/
theorem multiModeTerm_def (b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    multiModeTerm b μ ω φ x n =
      (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x + φ n) :=
  rfl

/-- Simp lemma unfolding `multiModeTerm`. -/
@[simp, grind =]
theorem multiModeTerm_apply (b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    multiModeTerm b μ ω φ x n =
      (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x + φ n) :=
  rfl

/-- `N`-mode truncated log-periodic modulation profile
`y_N x = a + ∑ n < N, multiModeTerm b μ ω φ x n`. -/
noncomputable def multiModeProfilePartial (N : ℕ) (a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  a + ∑ n ∈ Finset.range N, multiModeTerm b μ ω φ x n

/-- Definitional equality for `multiModeProfilePartial`. -/
theorem multiModeProfilePartial_def (N : ℕ) (a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeProfilePartial N a b μ ω φ x =
      a + ∑ n ∈ Finset.range N, multiModeTerm b μ ω φ x n :=
  rfl

/-- Simp lemma unfolding `multiModeProfilePartial`. -/
@[simp, grind =]
theorem multiModeProfilePartial_apply (N : ℕ) (a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeProfilePartial N a b μ ω φ x =
      a + ∑ n ∈ Finset.range N, multiModeTerm b μ ω φ x n :=
  rfl

/-- Infinite multi-mode log-periodic modulation profile
`y x = a + ∑' n : ℕ, multiModeTerm b μ ω φ x n`. -/
noncomputable def multiModeProfile (a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  a + ∑' n : ℕ, multiModeTerm b μ ω φ x n

/-- Definitional equality for `multiModeProfile`. -/
theorem multiModeProfile_def (a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeProfile a b μ ω φ x = a + ∑' n : ℕ, multiModeTerm b μ ω φ x n :=
  rfl

/-- Simp lemma unfolding `multiModeProfile`. -/
@[simp, grind =]
theorem multiModeProfile_apply (a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeProfile a b μ ω φ x = a + ∑' n : ℕ, multiModeTerm b μ ω φ x n :=
  rfl

/-- Truncated `N`-mode self-similar exponential bridge approximant
`f_N x = exp (x ^ α * multiModeProfilePartial N a b μ ω φ x)`. -/
noncomputable def multiModeBridgePartial (N : ℕ) (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  selfSimilarExpBridge α (multiModeProfilePartial N a b μ ω φ) x

/-- Definitional equality for `multiModeBridgePartial`. -/
theorem multiModeBridgePartial_def (N : ℕ) (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeBridgePartial N α a b μ ω φ x =
      selfSimilarExpBridge α (multiModeProfilePartial N a b μ ω φ) x :=
  rfl

/-- Simp lemma unfolding `multiModeBridgePartial`. -/
@[simp, grind =]
theorem multiModeBridgePartial_apply (N : ℕ) (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeBridgePartial N α a b μ ω φ x =
      selfSimilarExpBridge α (multiModeProfilePartial N a b μ ω φ) x :=
  rfl

/-- Strict positivity of `multiModeBridgePartial` everywhere on `ℝ`. -/
theorem multiModeBridgePartial_pos (N : ℕ) (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    0 < multiModeBridgePartial N α a b μ ω φ x :=
  selfSimilarExpBridge_pos α _ x

/-- Critical-point normalization `f_N 0 = 1` of `multiModeBridgePartial` for `α > 0`. -/
theorem multiModeBridgePartial_at_zero (N : ℕ) {α : ℝ} (hα : 0 < α)
    (a b μ ω : ℝ) (φ : ℕ → ℝ) :
    multiModeBridgePartial N α a b μ ω φ 0 = 1 := by
  rw [multiModeBridgePartial_apply, selfSimilarExpBridge_apply, Real.zero_rpow hα.ne',
    zero_mul, Real.exp_zero]

/-- Full multi-mode self-similar exponential bridge approximant
`f x = exp (x ^ α * multiModeProfile a b μ ω φ x)`. -/
noncomputable def multiModeBridge (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  selfSimilarExpBridge α (multiModeProfile a b μ ω φ) x

/-- Definitional equality for `multiModeBridge`. -/
theorem multiModeBridge_def (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeBridge α a b μ ω φ x =
      selfSimilarExpBridge α (multiModeProfile a b μ ω φ) x :=
  rfl

/-- Simp lemma unfolding `multiModeBridge`. -/
@[simp, grind =]
theorem multiModeBridge_apply (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    multiModeBridge α a b μ ω φ x =
      selfSimilarExpBridge α (multiModeProfile a b μ ω φ) x :=
  rfl

/-- Strict positivity of `multiModeBridge` everywhere on `ℝ`. -/
theorem multiModeBridge_pos (α a b μ ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    0 < multiModeBridge α a b μ ω φ x :=
  selfSimilarExpBridge_pos α _ x

/-- Critical-point normalization `f 0 = 1` of `multiModeBridge` for `α > 0`. -/
theorem multiModeBridge_at_zero {α : ℝ} (hα : 0 < α) (a b μ ω : ℝ) (φ : ℕ → ℝ) :
    multiModeBridge α a b μ ω φ 0 = 1 := by
  rw [multiModeBridge_apply, selfSimilarExpBridge_apply, Real.zero_rpow hα.ne',
    zero_mul, Real.exp_zero]

private lemma cexp_I_mul_ofReal (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

private lemma re_ofReal_mul_exp_I_add_conj (r ψ : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * ψ) +
        (r : ℂ) * Complex.exp (-Complex.I * ψ)).re =
      2 * r * Real.cos ψ := by
  have hneg : Complex.exp (-Complex.I * (ψ : ℂ)) =
      (Real.cos ψ : ℂ) - Complex.I * (Real.sin ψ : ℂ) := by
    have harg : -Complex.I * (ψ : ℂ) = Complex.I * ((-ψ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, cexp_I_mul_ofReal, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [cexp_I_mul_ofReal, hneg]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
  ring

/-- Equivalence of the `(n + 1)`-th Hermitian bilateral Fourier pair
`B_n * exp (2πi (n + 1) z) + star B_n * exp (-2πi (n + 1) z)` with `z = log x / log lam`
and the real cosine mode `multiModeTerm b μ (logPeriodOmega lam) φ x n` for `1 < lam` and
`0 < x`. -/
theorem multiModePair_re_eq {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x)
    (b μ : ℝ) (φ : ℕ → ℝ) (n : ℕ) :
    let B : ℂ := (b / (2 * μ ^ n) : ℂ) * Complex.exp (Complex.I * φ n)
    let z : ℝ := Real.log x / Real.log lam
    (B * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z) +
        star B * Complex.exp (-2 * Real.pi * Complex.I * (n + 1) * z)).re =
      multiModeTerm b μ (logPeriodOmega lam) φ x n := by
  intro B z
  have hlog_lam : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  have hx_eq : x = Real.exp (z * Real.log lam) := by
    dsimp [z]
    rw [div_mul_cancel₀ _ hlog_lam, Real.exp_log hx]
  let θ : ℝ := ((n + 1 : ℕ) : ℝ) * logPeriodOmega lam * Real.log x
  have hreal : 2 * Real.pi * ((n : ℝ) + 1) * z = θ := by
    dsimp [θ]
    conv_rhs => rw [hx_eq, Real.log_exp]
    field_simp [hlog_lam]
    push_cast
    ring
  have hθ : 2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (z : ℂ) = Complex.I * (θ : ℂ) := by
    rw [← hreal]
    push_cast
    ring
  have hnegθ :
      -2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (z : ℂ) = -Complex.I * (θ : ℂ) := by
    calc
      -2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (z : ℂ)
        = -(2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (z : ℂ)) := by ring
      _ = -Complex.I * (θ : ℂ) := by rw [hθ]; ring
  have hB1 :
      B * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z) =
        ((b / (2 * μ ^ n) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + φ n : ℝ) : ℂ)) := by
    dsimp [B]
    rw [hθ, mul_assoc, ← Complex.exp_add]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  have hstarB :
      star B = ((b / (2 * μ ^ n) : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ n : ℂ)) := by
    dsimp [B]
    rw [map_mul, ← Complex.exp_conj]
    have hcast : (b / (2 * μ ^ n) : ℂ) = ((b / (2 * μ ^ n) : ℝ) : ℂ) := by push_cast; rfl
    have hexp : (starRingEnd ℂ) (Complex.I * (φ n : ℂ)) = -Complex.I * (φ n : ℂ) := by
      simp [Complex.conj_ofReal]
    rw [hcast, Complex.conj_ofReal, hexp]
  have hB2 :
      star B * Complex.exp (-2 * Real.pi * Complex.I * (n + 1) * z) =
        ((b / (2 * μ ^ n) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((θ + φ n : ℝ) : ℂ)) := by
    rw [hstarB, hnegθ, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hB1, hB2, re_ofReal_mul_exp_I_add_conj, multiModeTerm_apply]
  have hamp : 2 * (b / (2 * μ ^ n)) = b / μ ^ n := by ring
  rw [hamp]

end MultiModeSeriesAndFourier

section GeometricConvergenceAndStabilization

private lemma norm_multiModeTerm_le (b : ℝ) {μ : ℝ} (hμ : 0 < μ) (ω : ℝ) (φ : ℕ → ℝ)
    (x : ℝ) (n : ℕ) :
    ‖multiModeTerm b μ ω φ x n‖ ≤ |b| * (μ⁻¹) ^ n := by
  rw [Real.norm_eq_abs, multiModeTerm_apply, abs_mul, abs_div,
    abs_of_pos (pow_pos hμ n)]
  calc
    |b| / μ ^ n * |Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x + φ n)|
      ≤ |b| / μ ^ n * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ = |b| * (μ⁻¹) ^ n := by
        rw [mul_one, div_eq_mul_inv, inv_pow]

/-- Geometric majorant summability: for `1 < μ`, the multi-mode cosine series
`multiModeTerm b μ ω φ x` is summable on `ℕ`. -/
theorem summable_multiModeTerm (b : ℝ) {μ : ℝ} (hμ : 1 < μ) (ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    Summable (multiModeTerm b μ ω φ x) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hgeom : Summable (fun n : ℕ ↦ |b| * (μ⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hμ_pos.le)
      (inv_lt_one_of_one_lt₀ hμ)).mul_left |b|
  exact hgeom.of_norm_bounded (norm_multiModeTerm_le b hμ_pos ω φ x)

/-- Series-level equivalence between the Hermitian bilateral Fourier series and
`multiModeProfile` for `1 < lam`, `0 < x`, and `1 < μ`. -/
theorem multiModeProfile_eq_re_bilateralSeries {lam x μ : ℝ} (hlam : 1 < lam) (hx : 0 < x)
    (hμ : 1 < μ) (a b : ℝ) (φ : ℕ → ℝ) :
    let B : ℕ → ℂ := fun n ↦ (b / (2 * μ ^ n) : ℂ) * Complex.exp (Complex.I * φ n)
    let z : ℝ := Real.log x / Real.log lam
    Summable (fun n : ℕ ↦
      (B n * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z) +
        star (B n) * Complex.exp (-2 * Real.pi * Complex.I * (n + 1) * z)).re) ∧
    multiModeProfile a b μ (logPeriodOmega lam) φ x =
      a + ∑' n : ℕ,
        (B n * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z) +
          star (B n) * Complex.exp (-2 * Real.pi * Complex.I * (n + 1) * z)).re := by
  intro B z
  have hterm :
      (fun n : ℕ ↦
        (B n * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z) +
          star (B n) * Complex.exp (-2 * Real.pi * Complex.I * (n + 1) * z)).re) =
        multiModeTerm b μ (logPeriodOmega lam) φ x := by
    ext n
    exact multiModePair_re_eq hlam hx b μ φ n
  refine ⟨hterm ▸ summable_multiModeTerm b hμ (logPeriodOmega lam) φ x, ?_⟩
  rw [multiModeProfile_apply, hterm]

/-- Tail error bound: for `1 < μ`, the truncation error between the infinite multi-mode profile
`multiModeProfile` and its `N`-mode partial sum `multiModeProfilePartial N` is bounded by
`|b| * (μ⁻¹) ^ N / (1 - μ⁻¹)`. -/
theorem multiModeProfile_tail_bound (N : ℕ) (a b : ℝ) {μ : ℝ} (hμ : 1 < μ) (ω : ℝ)
    (φ : ℕ → ℝ) (x : ℝ) :
    |multiModeProfile a b μ ω φ x - multiModeProfilePartial N a b μ ω φ x| ≤
      |b| * (μ⁻¹) ^ N / (1 - μ⁻¹) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hinv_nonneg : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ_pos.le
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hsumm := summable_multiModeTerm b hμ ω φ x
  have hsplit := hsumm.sum_add_tsum_nat_add N
  have hdiff :
      multiModeProfile a b μ ω φ x - multiModeProfilePartial N a b μ ω φ x =
        ∑' n : ℕ, multiModeTerm b μ ω φ x (n + N) := by
    rw [multiModeProfile_apply, multiModeProfilePartial_apply, ← hsplit]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  have hgeom_shift :
      HasSum (fun n : ℕ ↦ |b| * (μ⁻¹) ^ (n + N)) (|b| * (μ⁻¹) ^ N / (1 - μ⁻¹)) := by
    have hbase : HasSum (fun n : ℕ ↦ (μ⁻¹) ^ n) (1 - μ⁻¹)⁻¹ :=
      hasSum_geometric_of_lt_one hinv_nonneg hinv_lt
    have hmul := hbase.mul_left (|b| * (μ⁻¹) ^ N)
    have hfun :
        (fun n : ℕ ↦ |b| * (μ⁻¹) ^ N * (μ⁻¹) ^ n) =
          fun n : ℕ ↦ |b| * (μ⁻¹) ^ (n + N) := by
      ext n
      rw [pow_add]
      ring
    have hval : |b| * (μ⁻¹) ^ N * (1 - μ⁻¹)⁻¹ = |b| * (μ⁻¹) ^ N / (1 - μ⁻¹) := by
      rw [div_eq_mul_inv]
    rwa [hfun, hval] at hmul
  exact tsum_of_norm_bounded hgeom_shift fun n ↦ norm_multiModeTerm_le b hμ_pos ω φ x (n + N)

/-- Uniform deviation bound for `multiModeProfile`: for `1 < μ`,
`|multiModeProfile a b μ ω φ x - a| ≤ |b| * μ / (μ - 1)`. -/
theorem multiModeProfile_abs_sub_le (a b : ℝ) {μ : ℝ} (hμ : 1 < μ) (ω : ℝ)
    (φ : ℕ → ℝ) (x : ℝ) :
    |multiModeProfile a b μ ω φ x - a| ≤ |b| * μ / (μ - 1) := by
  have htail := multiModeProfile_tail_bound 0 a b hμ ω φ x
  have hpart0 : multiModeProfilePartial 0 a b μ ω φ x = a := by
    rw [multiModeProfilePartial_apply, Finset.range_zero, Finset.sum_empty, add_zero]
  rw [hpart0, pow_zero, mul_one] at htail
  have hbound_eq : |b| / (1 - μ⁻¹) = |b| * μ / (μ - 1) := by
    field_simp [(zero_lt_one.trans hμ).ne', (sub_pos.mpr hμ).ne']
  rwa [hbound_eq] at htail

/-- Cauchy truncation error bound: for `N ≤ M` and `1 < μ`,
`|multiModeProfilePartial M a b μ ω φ x - multiModeProfilePartial N a b μ ω φ x| ≤
  |b| * (μ⁻¹) ^ N / (1 - μ⁻¹)`. -/
theorem multiModeProfilePartial_cauchy_bound {N M : ℕ} (hNM : N ≤ M) (a b : ℝ) {μ : ℝ}
    (hμ : 1 < μ) (ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    |multiModeProfilePartial M a b μ ω φ x - multiModeProfilePartial N a b μ ω φ x| ≤
      |b| * (μ⁻¹) ^ N / (1 - μ⁻¹) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hinv_nonneg : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ_pos.le
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hdiff :
      multiModeProfilePartial M a b μ ω φ x - multiModeProfilePartial N a b μ ω φ x =
        ∑ n ∈ Finset.Ico N M, multiModeTerm b μ ω φ x n := by
    rw [multiModeProfilePartial_apply, multiModeProfilePartial_apply,
      add_sub_add_left_eq_sub, Finset.sum_Ico_eq_sub _ hNM]
  rw [hdiff]
  calc
    |∑ n ∈ Finset.Ico N M, multiModeTerm b μ ω φ x n|
      ≤ ∑ n ∈ Finset.Ico N M, |multiModeTerm b μ ω φ x n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ico N M, |b| * (μ⁻¹) ^ n := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        simpa only [Real.norm_eq_abs] using norm_multiModeTerm_le b hμ_pos ω φ x n
    _ = ∑ k ∈ Finset.range (M - N), |b| * (μ⁻¹) ^ (N + k) :=
        Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ ∑' k : ℕ, |b| * (μ⁻¹) ^ (N + k) := by
        have hsumm : Summable (fun k : ℕ ↦ |b| * (μ⁻¹) ^ (N + k)) := by
          have h0 : Summable (fun k : ℕ ↦ (μ⁻¹) ^ k) :=
            summable_geometric_of_lt_one hinv_nonneg hinv_lt
          have h1 := h0.mul_left (|b| * (μ⁻¹) ^ N)
          have hfun :
              (fun k : ℕ ↦ |b| * (μ⁻¹) ^ N * (μ⁻¹) ^ k) =
                fun k : ℕ ↦ |b| * (μ⁻¹) ^ (N + k) := by
            ext k
            rw [pow_add]
            ring
          rwa [hfun] at h1
        exact hsumm.sum_le_tsum (Finset.range (M - N)) fun k _ ↦ by positivity
    _ = |b| * (μ⁻¹) ^ N / (1 - μ⁻¹) := by
        have hfun :
            (fun k : ℕ ↦ |b| * (μ⁻¹) ^ (N + k)) =
              fun k : ℕ ↦ (|b| * (μ⁻¹) ^ N) * (μ⁻¹) ^ k := by
          ext k
          rw [pow_add]
          ring
        rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt, div_eq_mul_inv]

/-- Quantitative stabilization beyond `N = 70`: at `μ = 11 / 10`, for all `70 ≤ N ≤ M`, both
the Cauchy difference `|y_M x - y_N x|` and the infinite tail error `|y x - y_N x|` are bounded
by `11 * |b| * (10 / 11 : ℝ) ^ 70`, with `11 * (10 / 11 : ℝ) ^ 70 < 15 / 1000`. -/
theorem fig6_to_10_stabilization_N70 {N M : ℕ} (h70 : 70 ≤ N) (hNM : N ≤ M)
    (a b ω : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    |multiModeProfilePartial M a b (11 / 10) ω φ x -
        multiModeProfilePartial N a b (11 / 10) ω φ x| ≤
      11 * |b| * (10 / 11 : ℝ) ^ 70 ∧
    |multiModeProfile a b (11 / 10) ω φ x -
        multiModeProfilePartial N a b (11 / 10) ω φ x| ≤
      11 * |b| * (10 / 11 : ℝ) ^ 70 ∧
    (11 : ℝ) * (10 / 11 : ℝ) ^ 70 < 15 / 1000 := by
  have hμ : (1 : ℝ) < 11 / 10 := by norm_num
  have hinv_eq : ((11 / 10 : ℝ)⁻¹) = (10 / 11 : ℝ) := by norm_num
  have hpow_le : (10 / 11 : ℝ) ^ N ≤ (10 / 11 : ℝ) ^ 70 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h70
  have hbound_eq :
      |b| * ((11 / 10 : ℝ)⁻¹) ^ N / (1 - (11 / 10 : ℝ)⁻¹) =
        11 * |b| * (10 / 11 : ℝ) ^ N := by
    rw [hinv_eq]
    ring
  have hmono : 11 * |b| * (10 / 11 : ℝ) ^ N ≤ 11 * |b| * (10 / 11 : ℝ) ^ 70 :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hcauchy :
      |multiModeProfilePartial M a b (11 / 10) ω φ x -
          multiModeProfilePartial N a b (11 / 10) ω φ x| ≤
        11 * |b| * (10 / 11 : ℝ) ^ 70 := by
    have h := multiModeProfilePartial_cauchy_bound hNM a b hμ ω φ x
    rw [hbound_eq] at h
    exact h.trans hmono
  have htail :
      |multiModeProfile a b (11 / 10) ω φ x -
          multiModeProfilePartial N a b (11 / 10) ω φ x| ≤
        11 * |b| * (10 / 11 : ℝ) ^ 70 := by
    have h := multiModeProfile_tail_bound N a b hμ ω φ x
    rw [hbound_eq] at h
    exact h.trans hmono
  refine ⟨hcauchy, htail, ?_⟩
  norm_num

end GeometricConvergenceAndStabilization

section ModeCondensation

/-- Closed-form Poisson-kernel geometric cosine sum starting at `μ⁻¹ ^ 0 = 1`: for `1 < μ` and
any `θ φ₀ : ℝ`,
`∑' n : ℕ, (μ⁻¹ ^ n) * cos ((n + 1) * θ + φ₀) =
  (μ ^ 2 * cos (θ + φ₀) - μ * cos φ₀) / (μ ^ 2 - 2 * μ * cos θ + 1)`. -/
theorem tsum_geometric_cos_eq_poissonKernel {μ : ℝ} (hμ : 1 < μ) (θ φ₀ : ℝ) :
    ∑' n : ℕ, (μ⁻¹ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * θ + φ₀) =
      (μ ^ 2 * Real.cos (θ + φ₀) - μ * Real.cos φ₀) /
        (μ ^ 2 - 2 * μ * Real.cos θ + 1) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  let ξ : ℂ := ((μ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * θ)
  let c₀ : ℂ := Complex.exp (Complex.I * (θ + φ₀))
  have hξ_norm : ‖ξ‖ < 1 := by
    dsimp [ξ]
    rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_pos)]
    exact inv_lt_one_of_one_lt₀ hμ
  have hgeom : ∑' n : ℕ, ξ ^ n = (1 - ξ)⁻¹ := tsum_geometric_of_norm_lt_one hξ_norm
  have hsumm : Summable (fun n : ℕ ↦ c₀ * ξ ^ n) :=
    (summable_geometric_of_norm_lt_one hξ_norm).mul_left c₀
  have htsum_c : ∑' n : ℕ, c₀ * ξ ^ n = c₀ * (1 - ξ)⁻¹ := by
    rw [tsum_mul_left, hgeom]
  have hterm_re :
      ∀ n : ℕ, (c₀ * ξ ^ n).re = (μ⁻¹ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * θ + φ₀) := by
    intro n
    have hpow :
        c₀ * ξ ^ n =
          ((μ⁻¹ ^ n : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((((n + 1 : ℕ) : ℝ) * θ + φ₀ : ℝ) : ℂ)) := by
      dsimp [c₀, ξ]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hcast_pow : ((μ⁻¹ : ℝ) : ℂ) ^ n = ((μ⁻¹ ^ n : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast_pow]
      calc
        Complex.exp (Complex.I * ((θ : ℂ) + (φ₀ : ℂ))) *
            (((μ⁻¹ ^ n : ℝ) : ℂ) * Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))))
          = ((μ⁻¹ ^ n : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((θ : ℂ) + (φ₀ : ℂ))) *
                Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ)))) := by ring
        _ = ((μ⁻¹ ^ n : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ : ℂ) + (φ₀ : ℂ)) +
                (n : ℂ) * (Complex.I * (θ : ℂ))) := by rw [← Complex.exp_add]
        _ = ((μ⁻¹ ^ n : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((((n + 1 : ℕ) : ℝ) * θ + φ₀ : ℝ) : ℂ)) := by
            congr 2
            push_cast
            ring
    rw [hpow, mul_comm Complex.I _, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hre_tsum :
      (∑' n : ℕ, c₀ * ξ ^ n).re =
        ∑' n : ℕ, (μ⁻¹ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * θ + φ₀) := by
    have hmap := Complex.reCLM.map_tsum hsumm
    change (∑' n : ℕ, c₀ * ξ ^ n).re = ∑' n : ℕ, (c₀ * ξ ^ n).re at hmap
    rw [hmap]
    exact tsum_congr hterm_re
  let denom : ℝ := μ ^ 2 - 2 * μ * Real.cos θ + 1
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    nlinarith [Real.cos_le_one θ]
  have hdenom_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
  let zbar : ℂ := (μ : ℂ) - Complex.exp (-Complex.I * θ)
  have hmul_denom : (1 - ξ) * ((μ : ℂ) * zbar) = (denom : ℂ) := by
    have h1ξ : (1 - ξ) * (μ : ℂ) = (μ : ℂ) - Complex.exp (Complex.I * θ) := by
      dsimp [ξ]
      have hinv : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by
        norm_cast
        exact inv_mul_cancel₀ hμ_ne
      calc
        (1 - ((μ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) * (μ : ℂ)
          = (μ : ℂ) - (((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ)) * Complex.exp (Complex.I * θ) := by ring
        _ = (μ : ℂ) - Complex.exp (Complex.I * θ) := by rw [hinv, one_mul]
    have hexp_sum :
        Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) =
          2 * (Real.cos θ : ℂ) := by
      have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
        have harg : -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by
          push_cast
          ring
        rw [harg, cexp_I_mul_ofReal, Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      rw [cexp_I_mul_ofReal, h2]
      ring
    have hexp_prod :
        Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add]
      have hzero : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    calc
      (1 - ξ) * ((μ : ℂ) * zbar)
        = ((1 - ξ) * (μ : ℂ)) * zbar := by ring
      _ = ((μ : ℂ) - Complex.exp (Complex.I * θ)) *
            ((μ : ℂ) - Complex.exp (-Complex.I * θ)) := by rw [h1ξ]
      _ = (μ : ℂ) ^ 2 - (μ : ℂ) * (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) +
            Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) := by ring
      _ = (μ : ℂ) ^ 2 - (μ : ℂ) * (2 * (Real.cos θ : ℂ)) + 1 := by
            rw [hexp_sum, hexp_prod]
      _ = (denom : ℂ) := by
            dsimp [denom]
            push_cast
            ring
  have h1ξ_ne : 1 - ξ ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hmul_denom
    exact hdenom_ne hmul_denom.symm
  have hinv_eq : (1 - ξ)⁻¹ = ((μ : ℂ) * zbar) / (denom : ℂ) := by
    rw [eq_div_iff hdenom_ne]
    calc
      (1 - ξ)⁻¹ * (denom : ℂ)
        = (1 - ξ)⁻¹ * ((1 - ξ) * ((μ : ℂ) * zbar)) := by rw [hmul_denom]
      _ = ((1 - ξ)⁻¹ * (1 - ξ)) * ((μ : ℂ) * zbar) := by ring
      _ = 1 * ((μ : ℂ) * zbar) := by rw [inv_mul_cancel₀ h1ξ_ne]
      _ = (μ : ℂ) * zbar := one_mul _
  have hnum_eq :
      c₀ * ((μ : ℂ) * zbar) =
        (μ ^ 2 : ℂ) * Complex.exp (Complex.I * ((θ + φ₀ : ℝ) : ℂ)) -
          (μ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
    dsimp [c₀, zbar]
    have hprod :
        Complex.exp (Complex.I * ((θ : ℂ) + (φ₀ : ℂ))) * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (φ₀ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      Complex.exp (Complex.I * ((θ : ℂ) + (φ₀ : ℂ))) *
          ((μ : ℂ) * ((μ : ℂ) - Complex.exp (-Complex.I * (θ : ℂ))))
        = (μ ^ 2 : ℂ) * Complex.exp (Complex.I * ((θ : ℂ) + (φ₀ : ℂ))) -
            (μ : ℂ) * (Complex.exp (Complex.I * ((θ : ℂ) + (φ₀ : ℂ))) *
              Complex.exp (-Complex.I * (θ : ℂ))) := by ring
      _ = (μ ^ 2 : ℂ) * Complex.exp (Complex.I * ((θ + φ₀ : ℝ) : ℂ)) -
            (μ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
            rw [hprod]
            push_cast
            rfl
  have hrhs_re :
      (c₀ * (1 - ξ)⁻¹).re =
        (μ ^ 2 * Real.cos (θ + φ₀) - μ * Real.cos φ₀) / denom := by
    rw [hinv_eq, ← mul_div_assoc, hnum_eq, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.re_mul_ofReal, ← div_eq_mul_inv]
    congr 1
    rw [cexp_I_mul_ofReal (θ + φ₀), cexp_I_mul_ofReal φ₀]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im]
    have hpow_re : ((μ : ℂ) ^ 2).re = μ ^ 2 := by norm_cast
    have hpow_im : ((μ : ℂ) ^ 2).im = 0 := by norm_cast
    rw [hpow_re, hpow_im]
    ring
  rw [← hre_tsum, htsum_c, hrhs_re]

/-- Normalized Poisson-kernel geometric cosine sum starting at `μ⁻¹ ^ 1 = μ⁻¹`: for `1 < μ`
and any `θ φ₀ : ℝ`,
`∑' n : ℕ, (μ⁻¹ ^ (n + 1)) * cos ((n + 1) * θ + φ₀) =
  (μ * cos (θ + φ₀) - cos φ₀) / (μ ^ 2 - 2 * μ * cos θ + 1)`. -/
theorem tsum_geometric_succ_cos_eq_poissonKernel {μ : ℝ} (hμ : 1 < μ) (θ φ₀ : ℝ) :
    ∑' n : ℕ, (μ⁻¹ ^ (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * θ + φ₀) =
      (μ * Real.cos (θ + φ₀) - Real.cos φ₀) /
        (μ ^ 2 - 2 * μ * Real.cos θ + 1) := by
  have hμ_ne : μ ≠ 0 := (zero_lt_one.trans hμ).ne'
  have hfun :
      (fun n : ℕ ↦ (μ⁻¹ ^ (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * θ + φ₀)) =
        fun n : ℕ ↦ μ⁻¹ * ((μ⁻¹ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * θ + φ₀)) := by
    ext n
    rw [pow_succ']
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_cos_eq_poissonKernel hμ θ φ₀]
  field_simp [hμ_ne]

/-- Closed-form Poisson-kernel evaluation of `multiModeProfile` for constant phase `φ n = φ₀`
and `1 < μ`. -/
theorem multiModeProfile_const_phase (a b : ℝ) {μ : ℝ} (hμ : 1 < μ) (ω φ₀ x : ℝ) :
    multiModeProfile a b μ ω (fun _ ↦ φ₀) x =
      a + b * (μ ^ 2 * Real.cos (ω * Real.log x + φ₀) - μ * Real.cos φ₀) /
        (μ ^ 2 - 2 * μ * Real.cos (ω * Real.log x) + 1) := by
  rw [multiModeProfile_apply]
  have hfun :
      (fun n : ℕ ↦ multiModeTerm b μ ω (fun _ ↦ φ₀) x n) =
        fun n : ℕ ↦ b * ((μ⁻¹ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * (ω * Real.log x) + φ₀)) := by
    ext n
    rw [multiModeTerm_apply, div_eq_mul_inv, inv_pow]
    ring_nf
  rw [hfun, tsum_mul_left, tsum_geometric_cos_eq_poissonKernel hμ (ω * Real.log x) φ₀,
    mul_div_assoc]

/-- Mode condensation at zero phase (`φ n = 0`) for `1 < μ`:
at resonances `ω * log x = 2 * k * π` (`k : ℤ`), `multiModeProfile` evaluates to
`a + b * μ / (μ - 1)` (`a + 11 * b` at `μ = 11 / 10`, giving `exp (-25 * x ^ α)` at
`a = -3, b = -2`); at anti-resonances `ω * log x = (2 * k + 1) * π`, it evaluates to
`a - b * μ / (μ + 1)` (`a - (11 / 21) * b` at `μ = 11 / 10`); for `b < 0`, every point `x`
lies between the sharp trough minimum `a + b * μ / (μ - 1)` and the broad peak maximum
`a - b * μ / (μ + 1)`. -/
theorem modeCondensation_resonance_values (a b : ℝ) {μ : ℝ} (hμ : 1 < μ) (ω : ℝ) :
    (∀ (k : ℤ) {x : ℝ}, ω * Real.log x = 2 * k * Real.pi →
      multiModeProfile a b μ ω (fun _ ↦ 0) x = a + b * μ / (μ - 1)) ∧
    (∀ (k : ℤ) {x : ℝ}, ω * Real.log x = (2 * k + 1) * Real.pi →
      multiModeProfile a b μ ω (fun _ ↦ 0) x = a - b * μ / (μ + 1)) ∧
    (b < 0 → ∀ x : ℝ,
      a + b * μ / (μ - 1) ≤ multiModeProfile a b μ ω (fun _ ↦ 0) x ∧
        multiModeProfile a b μ ω (fun _ ↦ 0) x ≤ a - b * μ / (μ + 1)) ∧
    (∀ (k : ℤ) {x : ℝ}, ω * Real.log x = 2 * k * Real.pi →
      multiModeProfile a b (11 / 10) ω (fun _ ↦ 0) x = a + 11 * b) ∧
    (∀ (k : ℤ) {x : ℝ}, ω * Real.log x = (2 * k + 1) * Real.pi →
      multiModeProfile a b (11 / 10) ω (fun _ ↦ 0) x = a - (11 / 21) * b) ∧
    (∀ (α : ℝ) (k : ℤ) {x : ℝ}, ω * Real.log x = 2 * k * Real.pi →
      multiModeBridge α (-3) (-2) (11 / 10) ω (fun _ ↦ 0) x = Real.exp (-25 * x ^ α)) := by
  have h11 : (1 : ℝ) < 11 / 10 := by norm_num
  have hres :
      ∀ (a' b' : ℝ) {μ' : ℝ}, 1 < μ' → ∀ (k : ℤ) {x : ℝ}, ω * Real.log x = 2 * k * Real.pi →
        multiModeProfile a' b' μ' ω (fun _ ↦ 0) x = a' + b' * μ' / (μ' - 1) := by
    intro a' b' μ' hμ' k x hx
    have hμ'_sub : μ' - 1 ≠ 0 := (sub_pos.mpr hμ').ne'
    have harg : (2 * (k : ℝ) * Real.pi) = (k : ℝ) * (2 * Real.pi) := by ring
    rw [multiModeProfile_const_phase a' b' hμ' ω 0 x, add_zero, hx, harg,
      Real.cos_int_mul_two_pi, Real.cos_zero]
    have hden : μ' ^ 2 - 2 * μ' * 1 + 1 = (μ' - 1) ^ 2 := by ring
    have hnum : μ' ^ 2 * 1 - μ' * 1 = μ' * (μ' - 1) := by ring
    rw [hden, hnum]
    field_simp [hμ'_sub]
  have hanti :
      ∀ (a' b' : ℝ) {μ' : ℝ}, 1 < μ' → ∀ (k : ℤ) {x : ℝ}, ω * Real.log x = (2 * k + 1) * Real.pi →
        multiModeProfile a' b' μ' ω (fun _ ↦ 0) x = a' - b' * μ' / (μ' + 1) := by
    intro a' b' μ' hμ' k x hx
    have hμ'_add : μ' + 1 ≠ 0 := (by linarith : 0 < μ' + 1).ne'
    have hcos : Real.cos (((2 * (k : ℝ) + 1) * Real.pi)) = -1 := by
      have harg : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    rw [multiModeProfile_const_phase a' b' hμ' ω 0 x, add_zero, hx, hcos, Real.cos_zero]
    have hden : μ' ^ 2 - 2 * μ' * (-1) + 1 = (μ' + 1) ^ 2 := by ring
    have hnum : μ' ^ 2 * (-1) - μ' * 1 = -μ' * (μ' + 1) := by ring
    rw [hden, hnum]
    field_simp [hμ'_add]
    ring
  refine ⟨hres a b hμ, hanti a b hμ, ?_, ?_, ?_, ?_⟩
  · intro hb x
    rw [multiModeProfile_const_phase a b hμ ω 0 x, add_zero, Real.cos_zero, mul_one]
    let u : ℝ := Real.cos (ω * Real.log x)
    have hu_lo : -1 ≤ u := Real.neg_one_le_cos _
    have hu_hi : u ≤ 1 := Real.cos_le_one _
    have hdenom_pos : 0 < μ ^ 2 - 2 * μ * u + 1 := by nlinarith
    have hsub_pos : 0 < μ - 1 := sub_pos.mpr hμ
    have hadd_pos : 0 < μ + 1 := by linarith
    have hupper_k : (μ ^ 2 * u - μ) / (μ ^ 2 - 2 * μ * u + 1) ≤ μ / (μ - 1) := by
      rw [div_le_div_iff₀ hdenom_pos hsub_pos]
      have hnonneg : 0 ≤ μ ^ 2 * (μ + 1) * (1 - u) :=
        mul_nonneg (mul_nonneg (sq_nonneg μ) hadd_pos.le) (sub_nonneg.mpr hu_hi)
      linarith
    have hlower_k : -μ / (μ + 1) ≤ (μ ^ 2 * u - μ) / (μ ^ 2 - 2 * μ * u + 1) := by
      rw [div_le_div_iff₀ hadd_pos hdenom_pos]
      have hnonneg : 0 ≤ μ ^ 2 * (μ - 1) * (u + 1) :=
        mul_nonneg (mul_nonneg (sq_nonneg μ) hsub_pos.le) (by linarith)
      linarith
    have hlo : a + b * μ / (μ - 1) ≤ a + b * (μ ^ 2 * u - μ) / (μ ^ 2 - 2 * μ * u + 1) := by
      have hmul := mul_le_mul_of_nonpos_left hupper_k hb.le
      rw [← mul_div_assoc, ← mul_div_assoc] at hmul
      linarith
    have hhi : a + b * (μ ^ 2 * u - μ) / (μ ^ 2 - 2 * μ * u + 1) ≤ a - b * μ / (μ + 1) := by
      have hmul := mul_le_mul_of_nonpos_left hlower_k hb.le
      rw [← mul_div_assoc, ← mul_div_assoc, mul_neg, neg_div] at hmul
      linarith
    exact ⟨hlo, hhi⟩
  · intro k x hx
    rw [hres a b h11 k hx]
    ring
  · intro k x hx
    rw [hanti a b h11 k hx]
    ring
  · intro α k x hx
    rw [multiModeBridge_apply, selfSimilarExpBridge_apply, hres (-3) (-2) h11 k hx]
    have h25 : (-3 : ℝ) + (-2) * (11 / 10) / (11 / 10 - 1) = -25 := by norm_num
    rw [h25, mul_comm (x ^ α) (-25)]

end ModeCondensation

end Papers.arxiv_2503_23386
