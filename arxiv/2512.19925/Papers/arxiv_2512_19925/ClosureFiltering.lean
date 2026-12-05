module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Probability.Moments.Variance

/-!
# Statistical Noise Filtering of Closures and Initial Conditions

This module formalizes Section 4 of Caleb A. Shaw and Dmitriy Y.
Anistratov, *Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
Calculations* (`arXiv:2512.19925v2`), covering the two grid-function smoothing methods applied to
hybrid low-order second-moment (HLOSM) closures and initial conditions:

1. **Moving Average (MA) Filter**: adaptive boundary-reduced half-width `maHalfWidth`, symmetric
   window averaging `movingAvgFilter`, endpoint fixation, linearity, discrete maximum principle
   (`movingAvgFilter_mem_Icc`), and $1 / (2 k_{\mathrm{eff}} + 1)$ variance reduction for both
   pairwise independent and pairwise uncorrelated second-moment random variables.
2. **Printed 1-Based DFT and Low-Pass Truncation**: exact formalization of `dft1Based`,
   `idft1Based`, `lowPassTruncPrinted`, and `fourierFilterPrinted`, bridged to Mathlib's
   `ZMod.dft` / `ZMod.dft.symm` via the index-shift bijection `finToZModSucc`, establishing exact
   inversion and Parseval's identity (`dft1Based_parseval`).
3. **Printed Low-Pass Truncation Discrepancy and Hermitian Repair**: explicit counterexample
   `fourierFilterPrinted_erratum_counterexample` ($M = 4, \varkappa = 1$) showing that the
   printed 1-based truncation drops the DC mode $j = M$ (zeroing out constants) and breaks
   real-valuedness, paired with the repaired conjugate-symmetric filter `fourierFilterHermitian`
   satisfying constant preservation, sum/mean conservation, real-valuedness preservation, and
   $L^2$ Parseval energy contraction.

## Main declarations

* `maHalfWidth`, `maWindow`, `movingAvgFilter`: adaptive moving-average spatial filter and window.
* `maHalfWidth_eq_of_interior`, `movingAvgFilter_eq_sum_maWindow`, `movingAvgFilter_eq_sum_offset`,
  `movingAvgFilter_zero`, `movingAvgFilter_endpoint_zero`, `movingAvgFilter_endpoint_last`,
  `movingAvgFilter_const`, `movingAvgFilter_add`, `movingAvgFilter_sub`, `movingAvgFilter_smul`,
  `movingAvgFilter_mono`, `movingAvgFilter_nonneg`, `movingAvgFilter_mem_Icc`: stencil forms,
  interior half-width, boundary preservation, linearity, monotonicity, nonnegativity, and discrete
  maximum principle properties.
* `movingAvgFilter_variance_reduction`, `movingAvgFilter_variance_reduction_uncorrelated`,
  `movingAvgFilter_variance_reduction_interior`,
  `movingAvgFilter_variance_reduction_uncorrelated_interior`, `movingAvgFilter_variance_lt`,
  `movingAvgFilter_variance_reduction_witness`: variance reduction by factor
  $(2 k_{\mathrm{eff}} + 1)^{-1}$ and joint probability-space witness.
* `finToZModSucc`, `dft1Based`, `idft1Based`, `lowPassTruncPrinted`, `fourierFilterPrinted`,
  `idft1Based_dft1Based`, `dft1Based_parseval`: 1-based DFT/IDFT bridge to `ZMod.dft`.
* `fourierFilterPrinted_const_eq_zero_of_lt`, `fourierFilterPrinted_erratum_counterexample`:
  discrepancy proof for the printed truncation.
* `lowPassTrunc1BasedRepaired`, `idft1Based_lowPassTrunc1BasedRepaired_eq_hermitian`,
  `lowPassMaskHermitian`, `fourierFilterHermitian`, `fourierFilterHermitian_const`,
  `fourierFilterHermitian_sum`, `fourierFilterHermitian_preserves_real`,
  `fourierFilterHermitian_l2_contraction`: repaired 1-based and Hermitian-symmetric low-pass
  filters.
* `fourierFilterReal`, `fourierFilterReal_coe`, `fourierFilterReal_add`,
  `fourierFilterReal_smul`, `fourierFilterReal_idempotent`,
  `fourierFilterReal_eq_self_of_half_le`, `fourierFilterReal_const`, `fourierFilterReal_sum`,
  `fourierFilterReal_l2_contraction`: real-valued spatial grid filter wrapper for real closures
  and initial conditions.

## Source correspondence

* `arXiv:2512.19925`
  `Shaw-Anistratov-HWW-method-for-global-time-dependent-MC-particle-claculations-arXiv-v2.tex`,
  Section 4 (`\label{sec:filtering}`, lines 405–463):
  - Eq. `\eqref{eqn:moving_average}`: `maHalfWidth`, `maWindow`, `movingAvgFilter`,
    `movingAvgFilter_eq_sum_offset`, `maHalfWidth_eq_of_interior`.
  - Eq. `\eqref{eqn:fft}`: `dft1Based`, `dft1Based_eq_zmodDft`, `dft1Based_parseval`.
  - Unnumbered cutoff equation after Eq. `\eqref{eqn:fft}`: `lowPassTruncPrinted`,
    `fourierFilterPrinted`, `fourierFilterPrinted_erratum_counterexample`.
  - Eq. `\eqref{eqn:ifft}`: `idft1Based`, `idft1Based_eq_zmodInvDFT`, `idft1Based_dft1Based`.
  - Repaired Hermitian-symmetric and real low-pass filters: `lowPassTrunc1BasedRepaired`,
    `idft1Based_lowPassTrunc1BasedRepaired_eq_hermitian`, `lowPassMaskHermitian`,
    `fourierFilterHermitian`, `fourierFilterReal`.

## Formalization Notes

* In Section 4 (`\label{sec:filtering}`, lines 439–458 of `arXiv:2512.19925v2`), the printed
  1-based Fourier filter (`fourierFilterPrinted`) indexes frequencies $j \in \{1, \dots, M\}$ and
  truncates by $j \le \varkappa$. For every $1 \le \varkappa < M$:
  1. The zero-frequency (DC) mode corresponds to $j = M > \varkappa$ and is truncated to $0$, so
     every constant grid function is annihilated (`fourierFilterPrinted_const_eq_zero_of_lt`).
  2. For $1 \le \varkappa < M - 1$, keeping mode $j$ without its conjugate mode $M - j$ destroys
     Hermitian symmetry and maps real-valued signals to complex outputs
     (`fourierFilterPrinted_erratum_counterexample`).
  Both properties are restored by `fourierFilterHermitian` keeping frequencies
  $k \in \mathbb{Z}/M\mathbb{Z}$ with $k.\mathrm{val} \le \varkappa$ or
  $M - k.\mathrm{val} \le \varkappa$.
-/

public section

namespace Papers.arxiv_2512_19925

open scoped BigOperators ProbabilityTheory Real

/-! ### Moving Average (MA) Spatial Filter -/

section MovingAverage

/-- Adaptive moving-average half-width at cell `m : Fin M` for nominal half-width `k`, reduced
near the endpoints `0` and `M - 1` so that `[m - k_m, m + k_m]` remains inside `0 .. M - 1`. -/
def maHalfWidth {M : ℕ} (k : ℕ) (m : Fin M) : ℕ :=
  min k (min m.1 (M - 1 - m.1))

/-- Definitional formula for `maHalfWidth`. -/
theorem maHalfWidth_def {M : ℕ} (k : ℕ) (m : Fin M) :
    maHalfWidth k m = min k (min m.1 (M - 1 - m.1)) := by rfl

/-- The adaptive half-width never exceeds the nominal parameter `k`. -/
theorem maHalfWidth_le {M : ℕ} (k : ℕ) (m : Fin M) : maHalfWidth k m ≤ k :=
  min_le_left _ _

/-- The adaptive half-width never exceeds the index `m.1`. -/
theorem maHalfWidth_le_val {M : ℕ} (k : ℕ) (m : Fin M) : maHalfWidth k m ≤ m.1 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

/-- The adaptive half-width never exceeds `M - 1 - m.1`. -/
theorem maHalfWidth_le_sub {M : ℕ} (k : ℕ) (m : Fin M) : maHalfWidth k m ≤ M - 1 - m.1 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- Adding the adaptive half-width to `m.1` stays strictly below `M`. -/
theorem maHalfWidth_add_lt {M : ℕ} (k : ℕ) (m : Fin M) : m.1 + maHalfWidth k m < M := by
  have hm : m.1 < M := m.isLt
  have hk : maHalfWidth k m ≤ M - 1 - m.1 := maHalfWidth_le_sub k m
  omega

/-- Every natural number in `[m.1 - maHalfWidth k m, m.1 + maHalfWidth k m]` is a valid index
strictly less than `M`. -/
theorem mem_maWindow_lt {M : ℕ} {k : ℕ} {m : Fin M} {j : ℕ}
    (hj : j ∈ Finset.Icc (m.1 - maHalfWidth k m) (m.1 + maHalfWidth k m)) : j < M := by
  rw [Finset.mem_Icc] at hj
  exact lt_of_le_of_lt hj.2 (maHalfWidth_add_lt k m)

/-- Nominal half-width `0` gives adaptive half-width `0`. -/
@[simp]
theorem maHalfWidth_zero {M : ℕ} (m : Fin M) : maHalfWidth 0 m = 0 := by
  simp [maHalfWidth]

/-- At the left boundary `0`, the adaptive half-width collapses to `0`. -/
@[simp]
theorem maHalfWidth_endpoint_zero {M : ℕ} (hM : 0 < M) (k : ℕ) :
    maHalfWidth k ⟨0, hM⟩ = 0 := by
  simp [maHalfWidth]

/-- At the right boundary `M - 1`, the adaptive half-width collapses to `0`. -/
@[simp]
theorem maHalfWidth_endpoint_last {M : ℕ} (hM : 0 < M) (k : ℕ) :
    maHalfWidth k ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ = 0 := by
  simp [maHalfWidth]

/-- At an interior cell `m` (`k ≤ m.1` and `m.1 + k < M`), the adaptive half-width equals `k`. -/
theorem maHalfWidth_eq_of_interior {M k : ℕ} {m : Fin M}
    (hl : k ≤ m.1) (hr : m.1 + k < M) : maHalfWidth k m = k := by
  rw [maHalfWidth_def]
  omega

/-- The symmetric moving-average window around `m : Fin M` with adaptive half-width
`maHalfWidth k m`, viewed as a `Finset (Fin M)`. -/
def maWindow {M : ℕ} (k : ℕ) (m : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun j : Fin M ↦
    m.1 - maHalfWidth k m ≤ j.1 ∧ j.1 ≤ m.1 + maHalfWidth k m

/-- Definitional formula for `maWindow`. -/
theorem maWindow_def {M : ℕ} (k : ℕ) (m : Fin M) :
    maWindow k m = Finset.univ.filter fun j : Fin M ↦
      m.1 - maHalfWidth k m ≤ j.1 ∧ j.1 ≤ m.1 + maHalfWidth k m := by rfl

/-- Membership characterization for `maWindow`. -/
@[simp, grind =]
theorem mem_maWindow {M : ℕ} (k : ℕ) (m j : Fin M) :
    j ∈ maWindow k m ↔ m.1 - maHalfWidth k m ≤ j.1 ∧ j.1 ≤ m.1 + maHalfWidth k m := by
  simp [maWindow]

/-- The center cell `m` always belongs to its moving-average window `maWindow k m`. -/
theorem self_mem_maWindow {M : ℕ} (k : ℕ) (m : Fin M) : m ∈ maWindow k m := by
  rw [mem_maWindow]
  exact ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩

/-- Cardinality of `maWindow k m` equals `2 * maHalfWidth k m + 1`. -/
theorem maWindow_card {M : ℕ} (k : ℕ) (m : Fin M) :
    (maWindow k m).card = 2 * maHalfWidth k m + 1 := by
  have hcard : (maWindow k m).card =
      (Finset.Icc (m.1 - maHalfWidth k m) (m.1 + maHalfWidth k m)).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      rw [mem_maWindow] at hj
      exact Finset.mem_Icc.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro j hj
      refine ⟨⟨j, mem_maWindow_lt hj⟩, ?_, rfl⟩
      rw [mem_maWindow]
      exact Finset.mem_Icc.mp hj
  have hle : maHalfWidth k m ≤ m.1 := maHalfWidth_le_val k m
  rw [hcard, Nat.card_Icc]
  omega

/-- When `maHalfWidth k m = 0`, `maWindow k m` is the singleton `{m}`. -/
theorem maWindow_of_maHalfWidth_eq_zero {M : ℕ} {k : ℕ} {m : Fin M}
    (h : maHalfWidth k m = 0) : maWindow k m = {m} := by
  ext j
  rw [mem_maWindow, h, Nat.sub_zero, add_zero, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Adaptive moving-average (MA) spatial filter applied to a real grid function `χ : Fin M → ℝ`
with nominal half-width `k`, averaging `χ` over `[m - k_m, m + k_m]` where
`k_m = maHalfWidth k m`. -/
noncomputable def movingAvgFilter {M : ℕ} (k : ℕ) (χ : Fin M → ℝ) (m : Fin M) : ℝ :=
  (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
    ∑ j ∈ (Finset.Icc (m.1 - maHalfWidth k m) (m.1 + maHalfWidth k m)).attach,
      χ ⟨j.1, mem_maWindow_lt j.2⟩

/-- Function-level definitional formula for `movingAvgFilter`. -/
theorem movingAvgFilter_def {M : ℕ} (k : ℕ) (χ : Fin M → ℝ) :
    movingAvgFilter k χ = fun m ↦
      (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ (Finset.Icc (m.1 - maHalfWidth k m) (m.1 + maHalfWidth k m)).attach,
          χ ⟨j.1, mem_maWindow_lt j.2⟩ := by rfl

/-- Pointwise evaluation formula for `movingAvgFilter`. -/
@[simp, grind =]
theorem movingAvgFilter_apply {M : ℕ} (k : ℕ) (χ : Fin M → ℝ) (m : Fin M) :
    movingAvgFilter k χ m =
      (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ (Finset.Icc (m.1 - maHalfWidth k m) (m.1 + maHalfWidth k m)).attach,
          χ ⟨j.1, mem_maWindow_lt j.2⟩ := by rfl

/-- Equivalent sum formula for `movingAvgFilter` over the `Finset (Fin M)` stencil
`maWindow k m`. -/
theorem movingAvgFilter_eq_sum_maWindow {M : ℕ} (k : ℕ) (χ : Fin M → ℝ) (m : Fin M) :
    movingAvgFilter k χ m =
      (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) * ∑ j ∈ maWindow k m, χ j := by
  rw [movingAvgFilter_apply]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, mem_maWindow_lt j.2⟩) ?_ ?_ ?_ ?_
  · intro j _
    rw [mem_maWindow]
    exact Finset.mem_Icc.mp j.2
  · intro j₁ _ j₂ _ h
    exact Subtype.ext (congrArg Fin.val h)
  · intro j hj
    rw [mem_maWindow] at hj
    refine ⟨⟨j.1, Finset.mem_Icc.mpr hj⟩, Finset.mem_attach _ _, ?_⟩
    exact Fin.ext rfl
  · intro _ _
    rfl

/-- Every integer offset `ℓ ∈ [-maHalfWidth k m, maHalfWidth k m]` produces a valid cell index
`((m.1 : ℤ) - ℓ).toNat < M`. -/
theorem maOffset_toNat_lt {M : ℕ} {k : ℕ} {m : Fin M} {ℓ : ℤ}
    (hℓ : ℓ ∈ Finset.Icc (-(maHalfWidth k m : ℤ)) (maHalfWidth k m : ℤ)) :
    ((m.1 : ℤ) - ℓ).toNat < M := by
  rw [Finset.mem_Icc] at hℓ
  have hval : maHalfWidth k m ≤ m.1 := maHalfWidth_le_val k m
  have hadd : m.1 + maHalfWidth k m < M := maHalfWidth_add_lt k m
  omega

/-- Symmetric offset-sum formula for `movingAvgFilter`, matching Eq. `\eqref{eqn:moving_average}`
with `ℓ` ranging over `-(maHalfWidth k m) .. maHalfWidth k m` and stencil indices `m - ℓ`. -/
theorem movingAvgFilter_eq_sum_offset {M : ℕ} (k : ℕ) (χ : Fin M → ℝ) (m : Fin M) :
    movingAvgFilter k χ m =
      (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
        ∑ ℓ ∈ (Finset.Icc (-(maHalfWidth k m : ℤ)) (maHalfWidth k m : ℤ)).attach,
          χ ⟨((m.1 : ℤ) - ℓ.1).toNat, maOffset_toNat_lt ℓ.2⟩ := by
  rw [movingAvgFilter_eq_sum_maWindow]
  congr 1
  symm
  refine Finset.sum_bij (fun ℓ _ ↦ ⟨((m.1 : ℤ) - ℓ.1).toNat, maOffset_toNat_lt ℓ.2⟩) ?_ ?_ ?_ ?_
  · intro ℓ _
    have hℓ := Finset.mem_Icc.mp ℓ.2
    have hval := maHalfWidth_le_val k m
    rw [mem_maWindow]
    dsimp only
    omega
  · intro ℓ₁ _ ℓ₂ _ h
    have hℓ₁ := Finset.mem_Icc.mp ℓ₁.2
    have hℓ₂ := Finset.mem_Icc.mp ℓ₂.2
    have hval := maHalfWidth_le_val k m
    have hnat : ((m.1 : ℤ) - ℓ₁.1).toNat = ((m.1 : ℤ) - ℓ₂.1).toNat := congrArg Fin.val h
    apply Subtype.ext
    omega
  · intro j hj
    rw [mem_maWindow] at hj
    have hval := maHalfWidth_le_val k m
    have hmem :
        (m.1 : ℤ) - (j.1 : ℤ) ∈ Finset.Icc (-(maHalfWidth k m : ℤ)) (maHalfWidth k m : ℤ) := by
      rw [Finset.mem_Icc]
      omega
    refine ⟨⟨(m.1 : ℤ) - (j.1 : ℤ), hmem⟩, Finset.mem_attach _ _, ?_⟩
    ext
    dsimp only
    omega
  · intro _ _
    rfl

/-- Whenever the adaptive half-width at `m` is `0`, `movingAvgFilter` fixes the value at `m`. -/
theorem movingAvgFilter_of_maHalfWidth_eq_zero {M : ℕ} {k : ℕ} (χ : Fin M → ℝ) {m : Fin M}
    (h : maHalfWidth k m = 0) : movingAvgFilter k χ m = χ m := by
  rw [movingAvgFilter_eq_sum_maWindow, maWindow_of_maHalfWidth_eq_zero h, h]
  simp

/-- Moving-average filtering with half-width `0` is the identity operator. -/
@[simp]
theorem movingAvgFilter_zero {M : ℕ} (χ : Fin M → ℝ) :
    movingAvgFilter 0 χ = χ := by
  ext m
  exact movingAvgFilter_of_maHalfWidth_eq_zero χ (maHalfWidth_zero m)

/-- The adaptive moving-average filter preserves the left boundary value `χ ⟨0, hM⟩`. -/
theorem movingAvgFilter_endpoint_zero {M : ℕ} (hM : 0 < M) (k : ℕ) (χ : Fin M → ℝ) :
    movingAvgFilter k χ ⟨0, hM⟩ = χ ⟨0, hM⟩ :=
  movingAvgFilter_of_maHalfWidth_eq_zero χ (maHalfWidth_endpoint_zero hM k)

/-- The adaptive moving-average filter preserves the right boundary value at `M - 1`. -/
theorem movingAvgFilter_endpoint_last {M : ℕ} (hM : 0 < M) (k : ℕ) (χ : Fin M → ℝ) :
    movingAvgFilter k χ ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ =
      χ ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ :=
  movingAvgFilter_of_maHalfWidth_eq_zero χ (maHalfWidth_endpoint_last hM k)

/-- The adaptive moving-average filter preserves constant grid functions. -/
@[simp]
theorem movingAvgFilter_const {M : ℕ} (k : ℕ) (c : ℝ) :
    movingAvgFilter k (fun _ : Fin M ↦ c) = fun _ ↦ c := by
  ext m
  rw [movingAvgFilter_eq_sum_maWindow, Finset.sum_const, maWindow_card, nsmul_eq_mul]
  have hpos : ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

/-- Additivity of the moving-average filter. -/
@[simp]
theorem movingAvgFilter_add {M : ℕ} (k : ℕ) (χ₁ χ₂ : Fin M → ℝ) :
    movingAvgFilter k (χ₁ + χ₂) = movingAvgFilter k χ₁ + movingAvgFilter k χ₂ := by
  ext m
  simp only [Pi.add_apply, movingAvgFilter_eq_sum_maWindow, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of the moving-average filter. -/
@[simp]
theorem movingAvgFilter_sub {M : ℕ} (k : ℕ) (χ₁ χ₂ : Fin M → ℝ) :
    movingAvgFilter k (χ₁ - χ₂) = movingAvgFilter k χ₁ - movingAvgFilter k χ₂ := by
  ext m
  simp only [Pi.sub_apply, movingAvgFilter_eq_sum_maWindow, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of the moving-average filter. -/
@[simp]
theorem movingAvgFilter_smul {M : ℕ} (k : ℕ) (a : ℝ) (χ : Fin M → ℝ) :
    movingAvgFilter k (a • χ) = a • movingAvgFilter k χ := by
  ext m
  simp only [Pi.smul_apply, smul_eq_mul, movingAvgFilter_eq_sum_maWindow, ← Finset.mul_sum]
  ring

/-- Pointwise monotonicity of the moving-average filter. -/
theorem movingAvgFilter_mono {M : ℕ} (k : ℕ) {χ₁ χ₂ : Fin M → ℝ}
    (hχ : ∀ i, χ₁ i ≤ χ₂ i) (m : Fin M) :
    movingAvgFilter k χ₁ m ≤ movingAvgFilter k χ₂ m := by
  rw [movingAvgFilter_eq_sum_maWindow, movingAvgFilter_eq_sum_maWindow]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hχ j) (by positivity)

/-- Nonnegativity preservation of the moving-average filter. -/
theorem movingAvgFilter_nonneg {M : ℕ} (k : ℕ) {χ : Fin M → ℝ}
    (hχ : ∀ i, 0 ≤ χ i) (m : Fin M) :
    0 ≤ movingAvgFilter k χ m := by
  have h := movingAvgFilter_mono k (χ₁ := fun _ ↦ (0 : ℝ)) hχ m
  simpa [movingAvgFilter_const] using h

/-- Discrete maximum principle (convexity): if `χ i ∈ Set.Icc lo hi` for every `i : Fin M`,
then `movingAvgFilter k χ m ∈ Set.Icc lo hi` for every `m : Fin M`. -/
theorem movingAvgFilter_mem_Icc {M : ℕ} (k : ℕ) {χ : Fin M → ℝ} {lo hi : ℝ}
    (hχ : ∀ i, χ i ∈ Set.Icc lo hi) (m : Fin M) :
    movingAvgFilter k χ m ∈ Set.Icc lo hi := by
  rw [movingAvgFilter_eq_sum_maWindow]
  have hpos : (0 : ℝ) < ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) := by positivity
  have hinv : (0 : ℝ) ≤ 1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) := by positivity
  have hlo : ((maWindow k m).card : ℝ) * lo ≤ ∑ j ∈ maWindow k m, χ j := by
    calc
      ((maWindow k m).card : ℝ) * lo = ∑ _ ∈ maWindow k m, lo := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ maWindow k m, χ j := Finset.sum_le_sum fun j _ ↦ (hχ j).1
  have hhi : ∑ j ∈ maWindow k m, χ j ≤ ((maWindow k m).card : ℝ) * hi := by
    calc
      ∑ j ∈ maWindow k m, χ j ≤ ∑ _ ∈ maWindow k m, hi :=
        Finset.sum_le_sum fun j _ ↦ (hχ j).2
      _ = ((maWindow k m).card : ℝ) * hi := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [maWindow_card] at hlo hhi
  constructor
  · calc
      lo = (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
          (((2 * maHalfWidth k m + 1 : ℕ) : ℝ) * lo) := by field_simp [hpos.ne']
      _ ≤ (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) * ∑ j ∈ maWindow k m, χ j :=
        mul_le_mul_of_nonneg_left hlo hinv
  · calc
      (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) * ∑ j ∈ maWindow k m, χ j ≤
          (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
            (((2 * maHalfWidth k m + 1 : ℕ) : ℝ) * hi) :=
        mul_le_mul_of_nonneg_left hhi hinv
      _ = hi := by field_simp [hpos.ne']

/-- Variance reduction for the moving-average filter applied to pairwise independent random
variables `X : Fin M → Ω → ℝ` in `L²(μ)` with common variance `σSq`: at cell `m`, the filtered
variance equals `σSq / (2 * maHalfWidth k m + 1)`. -/
theorem movingAvgFilter_variance_reduction {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (k : ℕ) {X : Fin M → Ω → ℝ} {σSq : ℝ}
    (hLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ)
    (hIndep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) μ)
    (hVar : ∀ i, ProbabilityTheory.variance (X i) μ = σSq)
    (m : Fin M) :
    ProbabilityTheory.variance (fun ω ↦ movingAvgFilter k (fun i ↦ X i ω) m) μ =
      σSq / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) := by
  have hfun : (fun ω ↦ movingAvgFilter k (fun i ↦ X i ω) m) =
      fun ω ↦ (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
        (∑ j ∈ maWindow k m, X j) ω := by
    ext ω
    rw [movingAvgFilter_eq_sum_maWindow, Finset.sum_apply]
  rw [hfun, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hLp i) (fun _ _ _ _ hij ↦ hIndep hij)]
  have hsum : ∑ j ∈ maWindow k m, ProbabilityTheory.variance (X j) μ =
      ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) * σSq := by
    simp_rw [hVar, Finset.sum_const, maWindow_card, nsmul_eq_mul]
  have hpos : ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsum]
  field_simp [hpos]

/-- Variance reduction for the moving-average filter applied to pairwise uncorrelated random
variables `X : Fin M → Ω → ℝ` in `L²(μ)` on a finite measure space with common variance `σSq`:
at cell `m`, the filtered variance equals `σSq / (2 * maHalfWidth k m + 1)`. -/
theorem movingAvgFilter_variance_reduction_uncorrelated {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ] (k : ℕ)
    {X : Fin M → Ω → ℝ} {σSq : ℝ}
    (hLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ)
    (hCov : Pairwise fun i j ↦ ProbabilityTheory.covariance (X i) (X j) μ = 0)
    (hVar : ∀ i, ProbabilityTheory.variance (X i) μ = σSq)
    (m : Fin M) :
    ProbabilityTheory.variance (fun ω ↦ movingAvgFilter k (fun i ↦ X i ω) m) μ =
      σSq / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) := by
  have hfun : (fun ω ↦ movingAvgFilter k (fun i ↦ X i ω) m) =
      fun ω ↦ (1 / ((2 * maHalfWidth k m + 1 : ℕ) : ℝ)) *
        (∑ j ∈ maWindow k m, X j) ω := by
    ext ω
    rw [movingAvgFilter_eq_sum_maWindow, Finset.sum_apply]
  rw [hfun, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_sum' (fun i _ ↦ hLp i)]
  have hdiag : ∑ i ∈ maWindow k m, ∑ j ∈ maWindow k m,
      ProbabilityTheory.covariance (X i) (X j) μ =
      ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) * σSq := by
    calc
      ∑ i ∈ maWindow k m, ∑ j ∈ maWindow k m, ProbabilityTheory.covariance (X i) (X j) μ
          = ∑ i ∈ maWindow k m, ProbabilityTheory.covariance (X i) (X i) μ := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            refine Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ hCov (Ne.symm hji)
      _ = ∑ i ∈ maWindow k m, ProbabilityTheory.variance (X i) μ := by
            refine Finset.sum_congr rfl fun i _ ↦
              ProbabilityTheory.covariance_self (hLp i).aemeasurable
      _ = ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) * σSq := by
            simp_rw [hVar, Finset.sum_const, maWindow_card, nsmul_eq_mul]
  have hpos : ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hdiag]
  field_simp [hpos]

/-- Strict variance reduction whenever the effective half-width satisfies `1 ≤ maHalfWidth k m`
and the common pointwise variance `σSq` is positive. -/
theorem movingAvgFilter_variance_lt {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (k : ℕ) {X : Fin M → Ω → ℝ} {σSq : ℝ}
    (hLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ)
    (hIndep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) μ)
    (hVar : ∀ i, ProbabilityTheory.variance (X i) μ = σSq)
    {m : Fin M} (hk : 1 ≤ maHalfWidth k m) (hσ : 0 < σSq) :
    ProbabilityTheory.variance (fun ω ↦ movingAvgFilter k (fun i ↦ X i ω) m) μ < σSq := by
  rw [movingAvgFilter_variance_reduction k hLp hIndep hVar m]
  have hgt : (1 : ℝ) < ((2 * maHalfWidth k m + 1 : ℕ) : ℝ) := by
    have : 1 < 2 * maHalfWidth k m + 1 := by omega
    exact_mod_cast this
  exact div_lt_self hσ hgt

/-- Interior specialization of `movingAvgFilter_variance_reduction` when `k ≤ m.1` and
`m.1 + k < M`, matching Eq. `\eqref{eqn:moving_average}` with factor `1 / (2 * k + 1)`. -/
theorem movingAvgFilter_variance_reduction_interior {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (k : ℕ) {X : Fin M → Ω → ℝ} {σSq : ℝ}
    (hLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ)
    (hIndep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) μ)
    (hVar : ∀ i, ProbabilityTheory.variance (X i) μ = σSq)
    {m : Fin M} (hl : k ≤ m.1) (hr : m.1 + k < M) :
    ProbabilityTheory.variance (fun ω ↦ movingAvgFilter k (fun i ↦ X i ω) m) μ =
      σSq / ((2 * k + 1 : ℕ) : ℝ) := by
  rw [movingAvgFilter_variance_reduction k hLp hIndep hVar m, maHalfWidth_eq_of_interior hl hr]

/-- Interior specialization of `movingAvgFilter_variance_reduction_uncorrelated` when `k ≤ m.1`
and `m.1 + k < M`, yielding variance reduction factor `1 / (2 * k + 1)`. -/
theorem movingAvgFilter_variance_reduction_uncorrelated_interior {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ] (k : ℕ)
    {X : Fin M → Ω → ℝ} {σSq : ℝ}
    (hLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ)
    (hCov : Pairwise fun i j ↦ ProbabilityTheory.covariance (X i) (X j) μ = 0)
    (hVar : ∀ i, ProbabilityTheory.variance (X i) μ = σSq)
    {m : Fin M} (hl : k ≤ m.1) (hr : m.1 + k < M) :
    ProbabilityTheory.variance (fun ω ↦ movingAvgFilter k (fun i ↦ X i ω) m) μ =
      σSq / ((2 * k + 1 : ℕ) : ℝ) := by
  rw [movingAvgFilter_variance_reduction_uncorrelated k hLp hCov hVar m,
    maHalfWidth_eq_of_interior hl hr]

/-- Non-vacuity witness for `movingAvgFilter_variance_reduction` on the fair coin-flip product
space `Fin 3 → Bool` with `X i ω = ±1`, `k = 1`, and interior cell `m = 1`: every coordinate has
variance `1`, and the moving-average filtered variable has variance `1 / 3 < 1`. -/
theorem movingAvgFilter_variance_reduction_witness :
    let ν : MeasureTheory.Measure Bool := (1 / 2 : ENNReal) • MeasureTheory.Measure.count
    let μ : MeasureTheory.Measure (Fin 3 → Bool) := MeasureTheory.Measure.pi fun _ ↦ ν
    let X : Fin 3 → (Fin 3 → Bool) → ℝ := fun i ω ↦ if ω i then 1 else -1
    let m : Fin 3 := ⟨1, by decide⟩
    MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ i, MeasureTheory.MemLp (X i) 2 μ) ∧
      (Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) μ) ∧
      (∀ i, ProbabilityTheory.variance (X i) μ = 1) ∧
      ProbabilityTheory.variance (fun ω ↦ movingAvgFilter 1 (fun i ↦ X i ω) m) μ = 1 / 3 ∧
      ProbabilityTheory.variance (fun ω ↦ movingAvgFilter 1 (fun i ↦ X i ω) m) μ < 1 := by
  intro ν μ X m
  have hν_univ : ν Set.univ = 1 := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MeasureTheory.Measure.count_univ,
      ENat.card_eq_coe_fintype_card]
    simp [ENNReal.inv_mul_cancel]
  have hν_prob : MeasureTheory.IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ := inferInstance
  let f : Bool → ℝ := fun b ↦ if b = true then 1 else -1
  have hf_meas : Measurable f := Measurable.of_discrete
  have hLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ := fun i ↦
    MeasureTheory.MemLp.of_bound
      (hf_meas.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [X]; split_ifs <;> norm_num)
  have hIndep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) μ := by
    have hi : ProbabilityTheory.iIndepFun (fun i ω ↦ f (ω i)) μ :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ hf_meas.aemeasurable
    exact fun i j hij ↦ hi.indepFun hij
  have hVar : ∀ i, ProbabilityTheory.variance (X i) μ = 1 := fun i ↦ by
    have hmap : MeasureTheory.Measure.map (Function.eval i) μ = ν :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ ν) i).map_eq
    have hmean : ∫ ω, X i ω ∂μ = 0 := by
      change ∫ ω, f (Function.eval i ω) ∂μ = 0
      rw [← MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
          hf_meas.aestronglyMeasurable, hmap,
        MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
      simp [ν, f, MeasureTheory.Measure.real]
    rw [ProbabilityTheory.variance_eq_integral (hLp i).aemeasurable, hmean]
    simp_rw [sub_zero]
    let g : Bool → ℝ := fun b ↦ f b ^ 2
    have hg_meas : Measurable g := Measurable.of_discrete
    change ∫ ω, g (Function.eval i ω) ∂μ = 1
    rw [← MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hg_meas.aestronglyMeasurable, hmap,
      MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp [ν, g, f, MeasureTheory.Measure.real]
  have hFilt := movingAvgFilter_variance_reduction_interior 1 hLp hIndep hVar
    (m := m) (by decide) (by decide)
  have hFilt' : ProbabilityTheory.variance (fun ω ↦ movingAvgFilter 1 (fun i ↦ X i ω) m) μ =
      1 / 3 := by
    rw [hFilt]
    norm_num
  exact ⟨hμ_prob, hLp, hIndep, hVar, hFilt', by linarith⟩

end MovingAverage

/-! ### Printed 1-Based Discrete Fourier Transform and Low-Pass Truncation -/

section PrintedDFT

/-- Canonical index-shift bijection `Fin M ≃ ZMod M` sending `0`-based index `i` to the
`1`-based residue `((i.1 + 1 : ℕ) : ZMod M)`. -/
@[expose] def finToZModSucc (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun i := ((i.1 + 1 : ℕ) : ZMod M)
  invFun k := ⟨(k - 1).val, ZMod.val_lt (k - 1)⟩
  left_inv i := by
    ext
    simp [Nat.mod_eq_of_lt i.isLt]
  right_inv k := by
    simp

/-- Evaluation formula for `finToZModSucc`. -/
@[simp, grind =]
theorem finToZModSucc_apply {M : ℕ} [NeZero M] (i : Fin M) :
    finToZModSucc M i = ((i.1 : ZMod M) + 1) := by
  change ((i.1 + 1 : ℕ) : ZMod M) = (i.1 : ZMod M) + 1
  push_cast
  rfl

/-- Inverse evaluation formula for `finToZModSucc`. -/
@[simp, grind =]
theorem finToZModSucc_symm_apply {M : ℕ} [NeZero M] (k : ZMod M) :
    (finToZModSucc M).symm k = ⟨(k - 1).val, ZMod.val_lt (k - 1)⟩ := by rfl

/-- The 1-based discrete Fourier transform from Eq. `(11)` of the paper, mapping
`χ : Fin M → ℂ` to `j ↦ ∑ m, χ m * exp (-2π i (j + 1)(m + 1) / M)`. -/
noncomputable def dft1Based {M : ℕ} (χ : Fin M → ℂ) (j : Fin M) : ℂ :=
  ∑ m : Fin M,
    χ m * Complex.exp
      (-2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ))

/-- Function-level definitional formula for `dft1Based`. -/
theorem dft1Based_def {M : ℕ} (χ : Fin M → ℂ) :
    dft1Based χ = fun j ↦ ∑ m : Fin M,
      χ m * Complex.exp
        (-2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)) := by rfl

/-- Pointwise evaluation formula for `dft1Based`. -/
@[simp, grind =]
theorem dft1Based_apply {M : ℕ} (χ : Fin M → ℂ) (j : Fin M) :
    dft1Based χ j = ∑ m : Fin M,
      χ m * Complex.exp
        (-2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)) := by rfl

/-- The 1-based inverse discrete Fourier transform from Eq. `(13)` of the paper, mapping
`X : Fin M → ℂ` to `m ↦ M⁻¹ * ∑ j, X j * exp (2π i (j + 1)(m + 1) / M)`. -/
noncomputable def idft1Based {M : ℕ} (X : Fin M → ℂ) (m : Fin M) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j : Fin M,
    X j * Complex.exp
      (2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ))

/-- Function-level definitional formula for `idft1Based`. -/
theorem idft1Based_def {M : ℕ} (X : Fin M → ℂ) :
    idft1Based X = fun m ↦ (M : ℂ)⁻¹ * ∑ j : Fin M,
      X j * Complex.exp
        (2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)) := by rfl

/-- Pointwise evaluation formula for `idft1Based`. -/
@[simp, grind =]
theorem idft1Based_apply {M : ℕ} (X : Fin M → ℂ) (m : Fin M) :
    idft1Based X m = (M : ℂ)⁻¹ * ∑ j : Fin M,
      X j * Complex.exp
        (2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)) := by rfl

/-- The printed 1-based low-pass frequency truncation operator keeping modes with `j.1 + 1 ≤ κ`
and zeroing out all modes with `j.1 + 1 > κ`. -/
def lowPassTruncPrinted {M : ℕ} (κ : ℕ) (X : Fin M → ℂ) (j : Fin M) : ℂ :=
  if j.1 + 1 ≤ κ then X j else 0

/-- Function-level definitional formula for `lowPassTruncPrinted`. -/
theorem lowPassTruncPrinted_def {M : ℕ} (κ : ℕ) (X : Fin M → ℂ) :
    lowPassTruncPrinted κ X = fun j ↦ if j.1 + 1 ≤ κ then X j else 0 := by rfl

/-- Pointwise evaluation formula for `lowPassTruncPrinted`. -/
@[simp, grind =]
theorem lowPassTruncPrinted_apply {M : ℕ} (κ : ℕ) (X : Fin M → ℂ) (j : Fin M) :
    lowPassTruncPrinted κ X j = if j.1 + 1 ≤ κ then X j else 0 := by rfl

/-- The printed 1-based Fourier low-pass filter obtained by composing `dft1Based`,
`lowPassTruncPrinted`, and `idft1Based`. -/
noncomputable def fourierFilterPrinted {M : ℕ} (κ : ℕ) (χ : Fin M → ℂ) : Fin M → ℂ :=
  idft1Based (lowPassTruncPrinted κ (dft1Based χ))

/-- Function-level definitional formula for `fourierFilterPrinted`. -/
theorem fourierFilterPrinted_def {M : ℕ} (κ : ℕ) (χ : Fin M → ℂ) :
    fourierFilterPrinted κ χ = idft1Based (lowPassTruncPrinted κ (dft1Based χ)) := by rfl

/-- Pointwise evaluation formula for `fourierFilterPrinted`. -/
theorem fourierFilterPrinted_apply {M : ℕ} (κ : ℕ) (χ : Fin M → ℂ) (m : Fin M) :
    fourierFilterPrinted κ χ m = idft1Based (lowPassTruncPrinted κ (dft1Based χ)) m := by rfl

private lemma stdAddChar_neg_finToZModSucc {M : ℕ} [NeZero M] (m j : Fin M) :
    ZMod.stdAddChar (-(finToZModSucc M m * finToZModSucc M j)) =
      Complex.exp
        (-2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)) := by
  have hcast : -(finToZModSucc M m * finToZModSucc M j) =
      (((-(m.1 + 1 : ℤ) * (j.1 + 1 : ℤ)) : ℤ) : ZMod M) := by
    simp only [finToZModSucc_apply]
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma stdAddChar_finToZModSucc {M : ℕ} [NeZero M] (j m : Fin M) :
    ZMod.stdAddChar (finToZModSucc M j * finToZModSucc M m) =
      Complex.exp
        (2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)) := by
  have hcast : finToZModSucc M j * finToZModSucc M m =
      ((((j.1 + 1 : ℤ) * (m.1 + 1 : ℤ)) : ℤ) : ZMod M) := by
    simp only [finToZModSucc_apply]
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Exact bridge between the 1-based transform `dft1Based` and Mathlib's `ZMod.dft` along the
index-shift equivalence `finToZModSucc`. -/
theorem dft1Based_eq_zmodDft {M : ℕ} [NeZero M] (χ : Fin M → ℂ) (j : Fin M) :
    dft1Based χ j = ZMod.dft (χ ∘ (finToZModSucc M).symm) (finToZModSucc M j) := by
  rw [dft1Based_apply, ZMod.dft_apply]
  symm
  refine Fintype.sum_equiv (finToZModSucc M).symm _
    (fun m ↦ χ m * Complex.exp
      (-2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)))
    fun k ↦ ?_
  obtain ⟨m, rfl⟩ := (finToZModSucc M).surjective k
  rw [Equiv.symm_apply_apply, Function.comp_apply, Equiv.symm_apply_apply, smul_eq_mul, mul_comm,
    stdAddChar_neg_finToZModSucc]

/-- Exact bridge between the 1-based inverse transform `idft1Based` and Mathlib's `ZMod.dft.symm`
along `finToZModSucc`. -/
theorem idft1Based_eq_zmodInvDFT {M : ℕ} [NeZero M] (X : Fin M → ℂ) (m : Fin M) :
    idft1Based X m = ZMod.dft.symm (X ∘ (finToZModSucc M).symm) (finToZModSucc M m) := by
  rw [idft1Based_apply, ZMod.invDFT_apply, smul_eq_mul]
  congr 1
  symm
  refine Fintype.sum_equiv (finToZModSucc M).symm _
    (fun j ↦ X j * Complex.exp
      (2 * ↑π * Complex.I * ((j.1 : ℂ) + 1) * ((m.1 : ℂ) + 1) / (M : ℂ)))
    fun k ↦ ?_
  obtain ⟨j, rfl⟩ := (finToZModSucc M).surjective k
  rw [Equiv.symm_apply_apply, Function.comp_apply, Equiv.symm_apply_apply, smul_eq_mul, mul_comm,
    stdAddChar_finToZModSucc]

/-- Exact Fourier inversion for the 1-based transforms: `idft1Based (dft1Based χ) = χ`. -/
@[simp]
theorem idft1Based_dft1Based {M : ℕ} (χ : Fin M → ℂ) :
    idft1Based (dft1Based χ) = χ := by
  cases M with
  | zero =>
      ext m
      exact m.elim0
  | succ n =>
      ext m
      have hcomp : dft1Based χ ∘ (finToZModSucc (n + 1)).symm =
          ZMod.dft (χ ∘ (finToZModSucc (n + 1)).symm) := by
        ext k
        rw [Function.comp_apply, dft1Based_eq_zmodDft, Equiv.apply_symm_apply]
      rw [idft1Based_eq_zmodInvDFT, hcomp, ZMod.dft.symm_apply_apply, Function.comp_apply,
        Equiv.symm_apply_apply]

/-- Dual Fourier inversion for the 1-based transforms: `dft1Based (idft1Based X) = X`. -/
@[simp]
theorem dft1Based_idft1Based {M : ℕ} (X : Fin M → ℂ) :
    dft1Based (idft1Based X) = X := by
  cases M with
  | zero =>
      ext j
      exact j.elim0
  | succ n =>
      ext j
      have hcomp : idft1Based X ∘ (finToZModSucc (n + 1)).symm =
          ZMod.dft.symm (X ∘ (finToZModSucc (n + 1)).symm) := by
        ext k
        rw [Function.comp_apply, idft1Based_eq_zmodInvDFT, Equiv.apply_symm_apply]
      rw [dft1Based_eq_zmodDft, hcomp, ZMod.dft.apply_symm_apply, Function.comp_apply,
        Equiv.symm_apply_apply]

/-- When the cutoff `κ` is at least the grid size `M`, the printed low-pass filter leaves every
grid function invariant. -/
theorem fourierFilterPrinted_eq_self_of_le {M κ : ℕ} (hκ : M ≤ κ) (χ : Fin M → ℂ) :
    fourierFilterPrinted κ χ = χ := by
  have htrunc : lowPassTruncPrinted κ (dft1Based χ) = dft1Based χ := by
    ext j
    rw [lowPassTruncPrinted_apply]
    split_ifs with h
    · rfl
    · exact absurd (le_trans j.isLt hκ) h
  rw [fourierFilterPrinted_def, htrunc, idft1Based_dft1Based]

/-- Plancherel–Parseval identity for `dft1Based`: the squared $\ell^2$ norm in frequency space is
`M` times the squared $\ell^2$ norm in physical space. -/
theorem dft1Based_parseval {M : ℕ} (χ : Fin M → ℂ) :
    ∑ j : Fin M, ‖dft1Based χ j‖ ^ 2 = (M : ℝ) * ∑ m : Fin M, ‖χ m‖ ^ 2 := by
  cases M with
  | zero => simp
  | succ n =>
      have hLHS : ∑ j : Fin (n + 1), ‖dft1Based χ j‖ ^ 2 =
          ∑ k : ZMod (n + 1), ‖ZMod.dft (χ ∘ (finToZModSucc (n + 1)).symm) k‖ ^ 2 := by
        refine Fintype.sum_equiv (finToZModSucc (n + 1)) _ _ fun j ↦ ?_
        rw [dft1Based_eq_zmodDft]
      have hRHS : ∑ m : Fin (n + 1), ‖χ m‖ ^ 2 =
          ∑ z : ZMod (n + 1), ‖(χ ∘ (finToZModSucc (n + 1)).symm) z‖ ^ 2 := by
        refine Fintype.sum_equiv (finToZModSucc (n + 1)) _ _ fun m ↦ ?_
        rw [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hLHS, ZMod.sum_norm_dft_sq_eq, hRHS]

/-- Plancherel–Parseval identity for `idft1Based`: the squared $\ell^2$ norm in physical space is
`M⁻¹` times the squared $\ell^2$ norm in frequency space. -/
theorem idft1Based_parseval {M : ℕ} (X : Fin M → ℂ) :
    ∑ m : Fin M, ‖idft1Based X m‖ ^ 2 = (M : ℝ)⁻¹ * ∑ j : Fin M, ‖X j‖ ^ 2 := by
  cases M with
  | zero => simp
  | succ n =>
      have h := dft1Based_parseval (idft1Based X)
      rw [dft1Based_idft1Based] at h
      have hM : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc
        ∑ m : Fin (n + 1), ‖idft1Based X m‖ ^ 2
            = ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) *
                ∑ m : Fin (n + 1), ‖idft1Based X m‖ ^ 2) := by
              rw [inv_mul_cancel_left₀ hM]
        _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), ‖X j‖ ^ 2 := by rw [← h]

end PrintedDFT

/-! ### Printed Low-Pass Truncation Discrepancy and Repaired Hermitian Filter -/

section PrintedCutoffAndHermitianFilter

private lemma zmod_dft_const_eq_zero {M : ℕ} [NeZero M] (c : ℂ) {k : ZMod M} (hk : k ≠ 0) :
    ZMod.dft (fun _ : ZMod M ↦ c) k = 0 := by
  rw [ZMod.dft_apply]
  have hsum : ∑ j : ZMod M, ZMod.stdAddChar (-(j * k)) = 0 := by
    have hmul : (fun j : ZMod M ↦ ZMod.stdAddChar (-(j * k))) =
        fun j ↦ ZMod.stdAddCharHom (-k) j := by
      ext j
      rw [ZMod.stdAddCharHom_apply, mul_neg]
    rw [hmul]
    refine AddChar.sum_eq_zero_of_ne_one ?_
    intro htriv
    have hne : (-k : ZMod M) ≠ 0 := neg_ne_zero.mpr hk
    have hinj := ZMod.stdAddCharHom_injective (L := M)
    have h0 : ZMod.stdAddCharHom (-k) = ZMod.stdAddCharHom (0 : ZMod M) := by
      rw [ZMod.stdAddCharHom_zero]
      exact htriv
    exact hne (hinj h0)
  calc
    ∑ j : ZMod M, ZMod.stdAddChar (-(j * k)) • c
        = (∑ j : ZMod M, ZMod.stdAddChar (-(j * k))) * c := by
          simp_rw [smul_eq_mul, Finset.sum_mul]
    _ = 0 := by rw [hsum, zero_mul]

/-- For every cutoff `κ < M`, the printed 1-based filter `fourierFilterPrinted κ` annihilates
every constant grid function because the DC mode `j.1 + 1 = M > κ` is truncated to `0`. -/
theorem fourierFilterPrinted_const_eq_zero_of_lt {M κ : ℕ} (hκ : κ < M) (c : ℂ) :
    fourierFilterPrinted κ (fun _ : Fin M ↦ c) = 0 := by
  cases M with
  | zero => exact absurd hκ (Nat.not_lt_zero _)
  | succ n =>
      have htrunc : lowPassTruncPrinted κ (dft1Based (fun _ : Fin (n + 1) ↦ c)) = 0 := by
        ext j
        rw [lowPassTruncPrinted_apply, Pi.zero_apply]
        split_ifs with hj
        · have hjlt : j.1 + 1 < n + 1 := lt_of_le_of_lt hj hκ
          have hk0 : finToZModSucc (n + 1) j ≠ 0 := by
            intro h0
            have hval := congrArg ZMod.val h0
            change ((j.1 + 1 : ℕ) : ZMod (n + 1)).val = (0 : ZMod (n + 1)).val at hval
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hjlt] at hval
            omega
          rw [dft1Based_eq_zmodDft]
          exact zmod_dft_const_eq_zero c hk0
        · rfl
      rw [fourierFilterPrinted_def, htrunc]
      ext m
      simp [idft1Based_apply]

/-- Concrete $M = 4, \varkappa = 1$ counterexample to the printed 1-based low-pass filter:
1. It maps the nonzero constant signal `fun _ ↦ 1` identically to `0`.
2. It maps the real impulse `fun m ↦ if m = 0 then 1 else 0` to a complex-valued signal whose
   entry at index `1` has imaginary part `1 / 4 ≠ 0`. -/
theorem fourierFilterPrinted_erratum_counterexample :
    fourierFilterPrinted 1 (fun _ : Fin 4 ↦ (1 : ℂ)) = 0 ∧
      (fourierFilterPrinted 1 (fun m : Fin 4 ↦ if m = 0 then (1 : ℂ) else 0) 1).im ≠ 0 := by
  refine ⟨fourierFilterPrinted_const_eq_zero_of_lt (by omega) 1, ?_⟩
  let χ : Fin 4 → ℂ := fun m ↦ if m = 0 then 1 else 0
  have hdft0 : dft1Based χ 0 = -Complex.I := by
    rw [dft1Based_apply, Finset.sum_eq_single (0 : Fin 4)]
    · simp only [χ, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, zero_add, one_mul,
        mul_one, Nat.cast_ofNat]
      have hexp : (-2 * ↑π * Complex.I / 4 : ℂ) = -(↑π / 2 * Complex.I) := by ring
      rw [hexp, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      field_simp
      simp [Complex.I_sq]
    · intro m _ hm
      simp [χ, hm]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin 4)) hmem
  have hval : fourierFilterPrinted 1 χ 1 = (1 / 4 : ℝ) * Complex.I := by
    rw [fourierFilterPrinted_apply, idft1Based_apply, Finset.sum_eq_single (0 : Fin 4)]
    · have h0 : lowPassTruncPrinted 1 (dft1Based χ) 0 = -Complex.I := by
        rw [lowPassTruncPrinted_apply]
        split_ifs with h
        · exact hdft0
        · exact absurd (by omega) h
      rw [h0]
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, mul_one, Fin.val_one, Nat.cast_one,
        Nat.cast_ofNat]
      have hexp : (2 * ↑π * Complex.I * (1 + 1) / 4 : ℂ) = ↑π * Complex.I := by ring
      rw [hexp, Complex.exp_pi_mul_I]
      push_cast
      ring
    · intro j _ hj
      have hj1 : ¬(j.1 + 1 ≤ 1) := by
        intro hle
        apply hj
        ext
        omega
      simp [lowPassTruncPrinted_apply, hj1]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin 4)) hmem
  change (fourierFilterPrinted 1 χ 1).im ≠ 0
  rw [hval]
  norm_num

/-- Hermitian-symmetric low-pass mask on `ZMod M`, retaining frequencies `k` satisfying
`k.val ≤ κ` or `M - k.val ≤ κ` (both the DC mode `0` and conjugate pairs `{k, -k}`). -/
def lowPassMaskHermitian {M : ℕ} (κ : ℕ) (k : ZMod M) : ℂ :=
  if k.val ≤ κ ∨ M - k.val ≤ κ then 1 else 0

/-- Function-level definitional formula for `lowPassMaskHermitian`. -/
theorem lowPassMaskHermitian_def {M : ℕ} (κ : ℕ) :
    lowPassMaskHermitian (M := M) κ = fun k ↦ if k.val ≤ κ ∨ M - k.val ≤ κ then 1 else 0 := by
  rfl

/-- Pointwise evaluation formula for `lowPassMaskHermitian`. -/
@[grind =]
theorem lowPassMaskHermitian_apply {M : ℕ} (κ : ℕ) (k : ZMod M) :
    lowPassMaskHermitian κ k = if k.val ≤ κ ∨ M - k.val ≤ κ then 1 else 0 := by rfl

/-- The Hermitian low-pass mask always preserves the zero-frequency (DC) mode. -/
@[simp]
theorem lowPassMaskHermitian_zero {M : ℕ} (κ : ℕ) :
    lowPassMaskHermitian κ (0 : ZMod M) = 1 := by
  rw [lowPassMaskHermitian_apply]
  simp

/-- Conjugate symmetry of `lowPassMaskHermitian`: the mask takes equal values at `k` and `-k`. -/
theorem lowPassMaskHermitian_neg {M : ℕ} [NeZero M] (κ : ℕ) (k : ZMod M) :
    lowPassMaskHermitian κ (-k) = lowPassMaskHermitian κ k := by
  by_cases hk : k = 0
  · simp [hk]
  · have : NeZero k := ⟨hk⟩
    have hval : (-k).val = M - k.val := ZMod.val_neg_of_ne_zero k
    have hlt : k.val < M := ZMod.val_lt k
    have hsub : M - (M - k.val) = k.val := by omega
    simp only [lowPassMaskHermitian_apply, hval, hsub, or_comm]

/-- `lowPassMaskHermitian` is real-valued (`star`-invariant). -/
@[simp]
theorem lowPassMaskHermitian_star {M : ℕ} (κ : ℕ) (k : ZMod M) :
    star (lowPassMaskHermitian κ k) = lowPassMaskHermitian κ k := by
  rw [lowPassMaskHermitian_apply]
  split_ifs <;> simp

/-- `lowPassMaskHermitian` is idempotent under pointwise multiplication. -/
@[simp]
theorem lowPassMaskHermitian_mul_self {M : ℕ} (κ : ℕ) (k : ZMod M) :
    lowPassMaskHermitian κ k * lowPassMaskHermitian κ k = lowPassMaskHermitian κ k := by
  rw [lowPassMaskHermitian_apply]
  split_ifs <;> simp

/-- Pointwise magnitude bound `‖lowPassMaskHermitian κ k‖ ≤ 1`. -/
theorem norm_lowPassMaskHermitian_le_one {M : ℕ} (κ : ℕ) (k : ZMod M) :
    ‖lowPassMaskHermitian κ k‖ ≤ 1 := by
  rw [lowPassMaskHermitian_apply]
  split_ifs <;> simp

/-- Above the Nyquist cutoff `M / 2 ≤ κ`, `lowPassMaskHermitian` equals `1` everywhere. -/
theorem lowPassMaskHermitian_eq_one_of_half_le {M κ : ℕ} [NeZero M] (hκ : M / 2 ≤ κ)
    (k : ZMod M) : lowPassMaskHermitian κ k = 1 := by
  have hlt : k.val < M := ZMod.val_lt k
  have hcond : k.val ≤ κ ∨ M - k.val ≤ κ := by omega
  rw [lowPassMaskHermitian_apply]
  split_ifs
  rfl

/-- Repaired Hermitian-symmetric Fourier low-pass filter on `ZMod M`, multiplying `ZMod.dft χ`
pointwise by `lowPassMaskHermitian κ` before applying `ZMod.dft.symm`. -/
noncomputable def fourierFilterHermitian {M : ℕ} [NeZero M] (κ : ℕ)
    (χ : ZMod M → ℂ) : ZMod M → ℂ :=
  ZMod.dft.symm (fun k ↦ lowPassMaskHermitian κ k * ZMod.dft χ k)

/-- Function-level definitional formula for `fourierFilterHermitian`. -/
theorem fourierFilterHermitian_def {M : ℕ} [NeZero M] (κ : ℕ) (χ : ZMod M → ℂ) :
    fourierFilterHermitian κ χ =
      ZMod.dft.symm (fun k ↦ lowPassMaskHermitian κ k * ZMod.dft χ k) := by rfl

/-- Pointwise evaluation formula for `fourierFilterHermitian`. -/
@[simp, grind =]
theorem fourierFilterHermitian_apply {M : ℕ} [NeZero M] (κ : ℕ) (χ : ZMod M → ℂ)
    (m : ZMod M) :
    fourierFilterHermitian κ χ m =
      ZMod.dft.symm (fun k ↦ lowPassMaskHermitian κ k * ZMod.dft χ k) m := by rfl

/-- Additivity of `fourierFilterHermitian`. -/
@[simp]
theorem fourierFilterHermitian_add {M : ℕ} [NeZero M] (κ : ℕ) (χ₁ χ₂ : ZMod M → ℂ) :
    fourierFilterHermitian κ (χ₁ + χ₂) =
      fourierFilterHermitian κ χ₁ + fourierFilterHermitian κ χ₂ := by
  rw [fourierFilterHermitian_def, fourierFilterHermitian_def, fourierFilterHermitian_def,
    ZMod.dft.map_add, ← ZMod.dft.symm.map_add]
  congr 1
  ext k
  simp [mul_add]

/-- Complex scalar homogeneity of `fourierFilterHermitian`. -/
@[simp]
theorem fourierFilterHermitian_smul {M : ℕ} [NeZero M] (κ : ℕ) (c : ℂ) (χ : ZMod M → ℂ) :
    fourierFilterHermitian κ (c • χ) = c • fourierFilterHermitian κ χ := by
  rw [fourierFilterHermitian_def, fourierFilterHermitian_def, ZMod.dft.map_smul,
    ← ZMod.dft.symm.map_smul]
  congr 1
  ext k
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Idempotence of the Hermitian Fourier low-pass projection `fourierFilterHermitian κ`. -/
@[simp]
theorem fourierFilterHermitian_idempotent {M : ℕ} [NeZero M] (κ : ℕ) (χ : ZMod M → ℂ) :
    fourierFilterHermitian κ (fourierFilterHermitian κ χ) = fourierFilterHermitian κ χ := by
  rw [fourierFilterHermitian_def, fourierFilterHermitian_def, ZMod.dft.apply_symm_apply]
  congr 1
  ext k
  rw [← mul_assoc, lowPassMaskHermitian_mul_self]

/-- At or above the Nyquist cutoff `M / 2 ≤ κ`, `fourierFilterHermitian κ` is the identity. -/
theorem fourierFilterHermitian_eq_self_of_half_le {M κ : ℕ} [NeZero M] (hκ : M / 2 ≤ κ)
    (χ : ZMod M → ℂ) : fourierFilterHermitian κ χ = χ := by
  rw [fourierFilterHermitian_def]
  have hmask : (fun k : ZMod M ↦ lowPassMaskHermitian κ k * ZMod.dft χ k) = ZMod.dft χ := by
    ext k
    rw [lowPassMaskHermitian_eq_one_of_half_le hκ k, one_mul]
  rw [hmask, ZMod.dft.symm_apply_apply]

/-- `fourierFilterHermitian` preserves every constant grid function. -/
@[simp]
theorem fourierFilterHermitian_const {M : ℕ} [NeZero M] (κ : ℕ) (c : ℂ) :
    fourierFilterHermitian κ (fun _ : ZMod M ↦ c) = fun _ ↦ c := by
  rw [fourierFilterHermitian_def]
  have hspec : (fun k : ZMod M ↦ lowPassMaskHermitian κ k * ZMod.dft (fun _ ↦ c) k) =
      ZMod.dft (fun _ : ZMod M ↦ c) := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    · rw [zmod_dft_const_eq_zero c hk, mul_zero]
  rw [hspec, ZMod.dft.symm_apply_apply]

/-- `fourierFilterHermitian` conserves the total grid sum (and hence the spatial mean). -/
theorem fourierFilterHermitian_sum {M : ℕ} [NeZero M] (κ : ℕ) (χ : ZMod M → ℂ) :
    ∑ m : ZMod M, fourierFilterHermitian κ χ m = ∑ m : ZMod M, χ m := by
  calc
    ∑ m : ZMod M, fourierFilterHermitian κ χ m
        = ZMod.dft (fourierFilterHermitian κ χ) 0 := (ZMod.dft_apply_zero _).symm
    _ = lowPassMaskHermitian κ 0 * ZMod.dft χ 0 := by
        rw [fourierFilterHermitian_def, ZMod.dft.apply_symm_apply]
    _ = ∑ m : ZMod M, χ m := by
        rw [lowPassMaskHermitian_zero, one_mul, ZMod.dft_apply_zero]

private lemma star_stdAddChar {M : ℕ} [NeZero M] (x : ZMod M) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  have hx : ((x.val : ℤ) : ZMod M) = x := by simp
  have hneg : (((-(x.val : ℤ)) : ℤ) : ZMod M) = -x := by
    rw [Int.cast_neg, hx]
  conv_lhs => rw [← hx, ZMod.stdAddChar_coe]
  conv_rhs => rw [← hneg, ZMod.stdAddChar_coe]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Int.cast_neg, Int.cast_natCast, Complex.conj_natCast]
  ring

private lemma star_zmod_dft {M : ℕ} [NeZero M] (χ : ZMod M → ℂ) (k : ZMod M) :
    star (ZMod.dft χ k) = ZMod.dft (fun m ↦ star (χ m)) (-k) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, star_mul, star_stdAddChar, mul_neg, neg_neg, mul_comm]

/-- `fourierFilterHermitian` commutes with pointwise complex conjugation. -/
theorem fourierFilterHermitian_conj {M : ℕ} [NeZero M] (κ : ℕ) (χ : ZMod M → ℂ)
    (m : ZMod M) :
    fourierFilterHermitian κ (fun x ↦ star (χ x)) m =
      star (fourierFilterHermitian κ χ m) := by
  rw [fourierFilterHermitian_apply, fourierFilterHermitian_apply, ZMod.invDFT_apply,
    ZMod.invDFT_apply, smul_eq_mul, smul_eq_mul, star_mul, star_inv₀, star_natCast, star_sum,
    mul_comm _ ((M : ℂ)⁻¹)]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod M)) _
    (fun k ↦ star (ZMod.stdAddChar (k * m) • (lowPassMaskHermitian κ k * ZMod.dft χ k)))
    fun k ↦ ?_
  rw [Equiv.neg_apply, smul_eq_mul, smul_eq_mul, star_mul, star_mul, star_stdAddChar,
    lowPassMaskHermitian_star, lowPassMaskHermitian_neg, star_zmod_dft, neg_mul, neg_neg,
    neg_neg]
  ring

/-- `fourierFilterHermitian` preserves real-valuedness: if every entry of `χ` has zero imaginary
part, then every entry of `fourierFilterHermitian κ χ` also has zero imaginary part. -/
theorem fourierFilterHermitian_preserves_real {M : ℕ} [NeZero M] (κ : ℕ) {χ : ZMod M → ℂ}
    (hχ : ∀ m, (χ m).im = 0) (m : ZMod M) :
    (fourierFilterHermitian κ χ m).im = 0 := by
  have hstar : (fun x ↦ star (χ x)) = χ := by
    ext x
    exact Complex.conj_eq_iff_im.mpr (hχ x)
  have heq : star (fourierFilterHermitian κ χ m) = fourierFilterHermitian κ χ m := by
    rw [← fourierFilterHermitian_conj, hstar]
  exact Complex.conj_eq_iff_im.mp heq

/-- Parseval $\ell^2$ energy contraction: `fourierFilterHermitian` never increases the squared
$\ell^2$ norm of a grid function. -/
theorem fourierFilterHermitian_l2_contraction {M : ℕ} [NeZero M] (κ : ℕ) (χ : ZMod M → ℂ) :
    ∑ m : ZMod M, ‖fourierFilterHermitian κ χ m‖ ^ 2 ≤ ∑ m : ZMod M, ‖χ m‖ ^ 2 := by
  rw [fourierFilterHermitian_def, ZMod.sum_norm_invDFT_sq_eq]
  have hle : ∑ k : ZMod M, ‖lowPassMaskHermitian κ k * ZMod.dft χ k‖ ^ 2 ≤
      ∑ k : ZMod M, ‖ZMod.dft χ k‖ ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, mul_pow]
    have hmask : ‖lowPassMaskHermitian κ k‖ ^ 2 ≤ 1 := by
      have h1 := norm_lowPassMaskHermitian_le_one (M := M) κ k
      nlinarith [norm_nonneg (lowPassMaskHermitian κ k)]
    have hsq : 0 ≤ ‖ZMod.dft χ k‖ ^ 2 := sq_nonneg _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmask hsq
  have hinv : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  calc
    (M : ℝ)⁻¹ * ∑ k : ZMod M, ‖lowPassMaskHermitian κ k * ZMod.dft χ k‖ ^ 2
        ≤ (M : ℝ)⁻¹ * ∑ k : ZMod M, ‖ZMod.dft χ k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hle hinv
    _ = (M : ℝ)⁻¹ * ((M : ℝ) * ∑ m : ZMod M, ‖χ m‖ ^ 2) := by
          rw [ZMod.sum_norm_dft_sq_eq]
    _ = ∑ m : ZMod M, ‖χ m‖ ^ 2 := inv_mul_cancel_left₀ hM _

/-- Repaired 1-based low-pass frequency truncation operator on `j : Fin M` (representing 1-based
frequency index `j.1 + 1 ∈ {1, ..., M}`), retaining modes with `j.1 + 1 ≤ κ` or
`M - (j.1 + 1) ≤ κ` so that both the DC mode `j.1 + 1 = M` (`M - M = 0 ≤ κ`) and conjugate
partners `M - (j.1 + 1)` are preserved. -/
def lowPassTrunc1BasedRepaired {M : ℕ} (κ : ℕ) (X : Fin M → ℂ) (j : Fin M) : ℂ :=
  if j.1 + 1 ≤ κ ∨ M - (j.1 + 1) ≤ κ then X j else 0

/-- Function-level definitional formula for `lowPassTrunc1BasedRepaired`. -/
theorem lowPassTrunc1BasedRepaired_def {M : ℕ} (κ : ℕ) (X : Fin M → ℂ) :
    lowPassTrunc1BasedRepaired κ X = fun j ↦
      if j.1 + 1 ≤ κ ∨ M - (j.1 + 1) ≤ κ then X j else 0 := by rfl

/-- Pointwise evaluation formula for `lowPassTrunc1BasedRepaired`. -/
@[simp, grind =]
theorem lowPassTrunc1BasedRepaired_apply {M : ℕ} (κ : ℕ) (X : Fin M → ℂ) (j : Fin M) :
    lowPassTrunc1BasedRepaired κ X j =
      if j.1 + 1 ≤ κ ∨ M - (j.1 + 1) ≤ κ then X j else 0 := by rfl

private lemma lowPassTrunc1BasedRepaired_eq_mask_mul {M : ℕ} [NeZero M] (κ : ℕ)
    (X : Fin M → ℂ) (j : Fin M) :
    lowPassTrunc1BasedRepaired κ X j =
      lowPassMaskHermitian κ (finToZModSucc M j) * X j := by
  have hj : j.1 < M := j.isLt
  have hval : (finToZModSucc M j).val = (j.1 + 1) % M :=
    ZMod.val_natCast (n := M) (j.1 + 1)
  have hiff :
      ((finToZModSucc M j).val ≤ κ ∨ M - (finToZModSucc M j).val ≤ κ) ↔
        (j.1 + 1 ≤ κ ∨ M - (j.1 + 1) ≤ κ) := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hlt | heq
    · rw [hval, Nat.mod_eq_of_lt hlt]
    · rw [Nat.succ_eq_add_one] at heq
      rw [hval, heq, Nat.mod_self]
      omega
  rw [lowPassTrunc1BasedRepaired_apply, lowPassMaskHermitian_apply]
  split_ifs with h1 h2 h3
  · ring
  · exact absurd (hiff.mpr h1) h2
  · exact absurd (hiff.mp h3) h1
  · ring

/-- Exact equivalence between the repaired 1-based low-pass Fourier filter
`idft1Based ∘ lowPassTrunc1BasedRepaired κ ∘ dft1Based` and the Hermitian-symmetric filter
`fourierFilterHermitian κ` on `ZMod M`. -/
theorem idft1Based_lowPassTrunc1BasedRepaired_eq_hermitian {M : ℕ} [NeZero M] (κ : ℕ)
    (χ : Fin M → ℂ) (m : Fin M) :
    (idft1Based ∘ lowPassTrunc1BasedRepaired κ ∘ dft1Based) χ m =
      fourierFilterHermitian κ (χ ∘ (finToZModSucc M).symm) (finToZModSucc M m) := by
  change idft1Based (lowPassTrunc1BasedRepaired κ (dft1Based χ)) m = _
  rw [idft1Based_eq_zmodInvDFT, fourierFilterHermitian_apply]
  refine congrArg (fun f ↦ ZMod.dft.symm f (finToZModSucc M m)) (funext fun k ↦ ?_)
  rw [Function.comp_apply, lowPassTrunc1BasedRepaired_eq_mask_mul, Equiv.apply_symm_apply,
    dft1Based_eq_zmodDft, Equiv.apply_symm_apply]

/-- Real-valued spatial Fourier low-pass filter on `Fin M → ℝ`, lifting `χ` to `ZMod M → ℂ`
via `finToZModSucc M`, applying `fourierFilterHermitian κ`, and extracting the real part. -/
noncomputable def fourierFilterReal {M : ℕ} [NeZero M] (κ : ℕ) (χ : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  (fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ))
    (finToZModSucc M m)).re

/-- Function-level definitional formula for `fourierFilterReal`. -/
theorem fourierFilterReal_def {M : ℕ} [NeZero M] (κ : ℕ) (χ : Fin M → ℝ) :
    fourierFilterReal κ χ = fun m ↦
      (fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ))
        (finToZModSucc M m)).re := by rfl

/-- Complex coercion of `fourierFilterReal`: since `fourierFilterHermitian` preserves
real-valued signals, lifting `fourierFilterReal κ χ m` to `ℂ` recovers
`fourierFilterHermitian κ` directly without imaginary residual. -/
theorem fourierFilterReal_coe {M : ℕ} [NeZero M] (κ : ℕ) (χ : Fin M → ℝ) (m : Fin M) :
    (fourierFilterReal κ χ m : ℂ) =
      fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ))
        (finToZModSucc M m) := by
  have him :
      (fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ))
        (finToZModSucc M m)).im = 0 :=
    fourierFilterHermitian_preserves_real κ (fun z ↦ Complex.ofReal_im _) _
  exact Complex.ext rfl him.symm

/-- Additivity of the real-valued Fourier low-pass filter `fourierFilterReal`. -/
@[simp]
theorem fourierFilterReal_add {M : ℕ} [NeZero M] (κ : ℕ) (χ₁ χ₂ : Fin M → ℝ) :
    fourierFilterReal κ (χ₁ + χ₂) = fourierFilterReal κ χ₁ + fourierFilterReal κ χ₂ := by
  ext m
  apply Complex.ofReal_injective
  have hlift : (fun z ↦ (((χ₁ + χ₂) ((finToZModSucc M).symm z) : ℝ) : ℂ)) =
      (fun z ↦ (χ₁ ((finToZModSucc M).symm z) : ℂ)) +
        (fun z ↦ (χ₂ ((finToZModSucc M).symm z) : ℂ)) := by
    ext z
    simp
  rw [Pi.add_apply, Complex.ofReal_add, fourierFilterReal_coe, fourierFilterReal_coe,
    fourierFilterReal_coe, hlift, fourierFilterHermitian_add, Pi.add_apply]

/-- Real scalar homogeneity of `fourierFilterReal`. -/
@[simp]
theorem fourierFilterReal_smul {M : ℕ} [NeZero M] (κ : ℕ) (c : ℝ) (χ : Fin M → ℝ) :
    fourierFilterReal κ (c • χ) = c • fourierFilterReal κ χ := by
  ext m
  apply Complex.ofReal_injective
  have hlift : (fun z ↦ (((c • χ) ((finToZModSucc M).symm z) : ℝ) : ℂ)) =
      (c : ℂ) • (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ)) := by
    ext z
    simp [smul_eq_mul]
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, fourierFilterReal_coe, fourierFilterReal_coe,
    hlift, fourierFilterHermitian_smul, Pi.smul_apply, smul_eq_mul]

/-- Idempotence of the real-valued Fourier low-pass projection `fourierFilterReal κ`. -/
@[simp]
theorem fourierFilterReal_idempotent {M : ℕ} [NeZero M] (κ : ℕ) (χ : Fin M → ℝ) :
    fourierFilterReal κ (fourierFilterReal κ χ) = fourierFilterReal κ χ := by
  ext m
  apply Complex.ofReal_injective
  have hlift : (fun z ↦ (fourierFilterReal κ χ ((finToZModSucc M).symm z) : ℂ)) =
      fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ)) := by
    ext z
    rw [fourierFilterReal_coe, Equiv.apply_symm_apply]
  rw [fourierFilterReal_coe, fourierFilterReal_coe, hlift, fourierFilterHermitian_idempotent]

/-- At or above the Nyquist cutoff `M / 2 ≤ κ`, `fourierFilterReal κ` is the identity. -/
theorem fourierFilterReal_eq_self_of_half_le {M κ : ℕ} [NeZero M] (hκ : M / 2 ≤ κ)
    (χ : Fin M → ℝ) : fourierFilterReal κ χ = χ := by
  ext m
  apply Complex.ofReal_injective
  rw [fourierFilterReal_coe, fourierFilterHermitian_eq_self_of_half_le hκ, Equiv.symm_apply_apply]

/-- `fourierFilterReal` preserves every real constant grid function. -/
@[simp]
theorem fourierFilterReal_const {M : ℕ} [NeZero M] (κ : ℕ) (c : ℝ) :
    fourierFilterReal κ (fun _ : Fin M ↦ c) = fun _ ↦ c := by
  ext m
  apply Complex.ofReal_injective
  rw [fourierFilterReal_coe, fourierFilterHermitian_const]

/-- `fourierFilterReal` conserves the total grid sum (and hence the spatial mean). -/
theorem fourierFilterReal_sum {M : ℕ} [NeZero M] (κ : ℕ) (χ : Fin M → ℝ) :
    ∑ m : Fin M, fourierFilterReal κ χ m = ∑ m : Fin M, χ m := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [fourierFilterReal_coe]
  have hLHS :
      ∑ m : Fin M,
          fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ))
            (finToZModSucc M m) =
        ∑ z : ZMod M,
          fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ)) z :=
    Fintype.sum_equiv (finToZModSucc M) _ _ fun _ ↦ rfl
  have hRHS :
      ∑ m : Fin M, (χ m : ℂ) =
        ∑ z : ZMod M, (χ ((finToZModSucc M).symm z) : ℂ) := by
    refine Fintype.sum_equiv (finToZModSucc M) _ _ fun m ↦ ?_
    rw [Equiv.symm_apply_apply]
  rw [hLHS, hRHS, fourierFilterHermitian_sum]

/-- Parseval $\ell^2$ energy contraction for `fourierFilterReal`: filtering never increases the
squared $\ell^2$ norm of a real grid function. -/
theorem fourierFilterReal_l2_contraction {M : ℕ} [NeZero M] (κ : ℕ) (χ : Fin M → ℝ) :
    ∑ m : Fin M, fourierFilterReal κ χ m ^ 2 ≤ ∑ m : Fin M, χ m ^ 2 := by
  have hnorm_eq : ∀ x : ℝ, x ^ 2 = ‖(x : ℂ)‖ ^ 2 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLHS :
      ∑ m : Fin M, fourierFilterReal κ χ m ^ 2 =
        ∑ z : ZMod M,
          ‖fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ)) z‖ ^ 2 := by
    calc
      ∑ m : Fin M, fourierFilterReal κ χ m ^ 2
          = ∑ m : Fin M, ‖(fourierFilterReal κ χ m : ℂ)‖ ^ 2 :=
            Finset.sum_congr rfl fun m _ ↦ hnorm_eq _
      _ = ∑ m : Fin M,
            ‖fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ))
              (finToZModSucc M m)‖ ^ 2 := by
            simp_rw [fourierFilterReal_coe]
      _ = ∑ z : ZMod M,
            ‖fourierFilterHermitian κ (fun z ↦ (χ ((finToZModSucc M).symm z) : ℂ)) z‖ ^ 2 :=
            Fintype.sum_equiv (finToZModSucc M) _ _ fun _ ↦ rfl
  have hRHS :
      ∑ m : Fin M, χ m ^ 2 =
        ∑ z : ZMod M, ‖(χ ((finToZModSucc M).symm z) : ℂ)‖ ^ 2 := by
    calc
      ∑ m : Fin M, χ m ^ 2 = ∑ m : Fin M, ‖(χ m : ℂ)‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ hnorm_eq _
      _ = ∑ z : ZMod M, ‖(χ ((finToZModSucc M).symm z) : ℂ)‖ ^ 2 := by
        refine Fintype.sum_equiv (finToZModSucc M) _ _ fun m ↦ ?_
        rw [Equiv.symm_apply_apply]
  rw [hLHS, hRHS]
  exact fourierFilterHermitian_l2_contraction κ _

end PrintedCutoffAndHermitianFilter

end Papers.arxiv_2512_19925
