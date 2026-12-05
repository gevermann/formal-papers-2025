module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2508_12016.InterventionalFramework

/-!
# Block-Averaged Noise Scaling and Linear Gaussian Channel Lower Bounds

This module formalizes the block-averaging noise-variance law and the linear Gaussian channel
capacity lower bound for per-block effective information from `arXiv:2508.12016v1`:

1. **Block-Averaged Micro-Fluctuations and Noise Averaging**: For a family of random variables
   $z : \mathrm{LatticeBlock}\,d\,\ell \to \Omega \to \mathbb{R}$ on a $d$-dimensional block of
   linear size $\ell \ge 1$, the block-averaged random variable
   $\bar{z}_\ell(\omega) = \ell^{-d} \sum_{i} z_i(\omega)$ preserves the target macroscopic mean
   $\mathbb{E}[\bar{z}_\ell] = m$ whenever $\mathbb{E}[z_i] = m$, and under pairwise independence
   with site variance $\mathrm{Var}(z_i) = \sigma_0^2$, its variance scales as
   $\mathrm{Var}(\bar{z}_\ell) = \sigma_0^2 / \ell^d = \sigma_0^2 \ell^{-d}$.
2. **Macro-Level Noise Variance Scaling**: The continuous scale-dependent noise variance
   $\mathrm{noiseVariance}(\sigma, d, \ell) = \sigma^2 \ell^{-d}$, its exact agreement with
   $\sigma^2 / \ell^d$ at integer block sizes $\ell \ge 1$, strict positivity, strict decrease with
   respect to $\ell \in (0, \infty)$ for $d > 0$, and decay to $0$ as $\ell \to \infty$.
3. **Linear Gaussian Channel Capacity and Reference-KL Bounds**: The Gaussian channel capacity
   formula $\mathrm{gaussianChannelBound}(s_\ell, V_0, N_\ell) =
   \frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$ and the noise-averaged mesoscale formula
   $\mathrm{mesoscaleEILowerBound}(C, d, s, \ell) = \frac{1}{2}\log_2(1 + C s(\ell)^2 \ell^d)$,
   together with the Gaussian conditional relative-entropy integral
   $\int D(\mathcal{N}(s_\ell x, N_\ell) \Vert \mathcal{N}(0, s_\ell^2 V_0 + N_\ell))\,d\mu_M(x)$,
   Csiszár's Gaussian minimum-relative-entropy projection bound (`klDiv_gaussianReal_le_klDiv`),
   and the order isomorphism between $\mathrm{mesoscaleEILowerBound}(C, d, s, \ell)$ and the
   signal-to-noise proxy $f(\ell) = s(\ell)^2 \ell^d$. True mutual-information channel theorems
   (the AWGN capacity upper bound, worst-case additive-noise lower bound under Gaussian input, and
   exact linear Gaussian EI identity) are proved in `Papers.«arxiv-2508.12016».GaussianChannel`.

## Main declarations

- `Papers.«arxiv-2508.12016».blockAvgRV`,
  `Papers.«arxiv-2508.12016».integral_blockAvgRV_eq_target`,
  `Papers.«arxiv-2508.12016».variance_blockAvgRV_eq_div`,
  `Papers.«arxiv-2508.12016».variance_blockAvgRV_eq_mul_rpow_neg`
- `Papers.«arxiv-2508.12016».noiseVariance`,
  `Papers.«arxiv-2508.12016».variance_blockAvgRV_eq_noiseVariance`,
  `Papers.«arxiv-2508.12016».variance_blockAvgRV_of_iIndepFun`,
  `Papers.«arxiv-2508.12016».strictAntiOn_noiseVariance`,
  `Papers.«arxiv-2508.12016».tendsto_noiseVariance_atTop`
- `Papers.«arxiv-2508.12016».snrProxy`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound`,
  `Papers.«arxiv-2508.12016».mesoscaleEILowerBound`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound_eq_mesoscaleEILowerBound`,
  `Papers.«arxiv-2508.12016».integral_toReal_klDiv_gaussianReal_channel_eq`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound_eq_integral_klDiv_div_log_two`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound_le_integral_klDiv_of_moment_matched`,
  `Papers.«arxiv-2508.12016».mesoscaleEILowerBound_le_iff_snrProxy_le`,
  `Papers.«arxiv-2508.12016».mesoscaleEILowerBound_lt_iff_snrProxy_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 3.2, Assumption A1 (line 138) and Assumption A3 (line 140), and Appendix A, Lemma 1
  (lines 292–294): `blockAvgRV`, `integral_blockAvgRV_eq_target`, `variance_blockAvgRV_eq_div`,
  `variance_blockAvgRV_eq_mul_rpow_neg`, `noiseVariance`, `variance_blockAvgRV_eq_noiseVariance`,
  `variance_blockAvgRV_of_iIndepFun`, `strictAntiOn_noiseVariance`, `tendsto_noiseVariance_atTop`.
- Section 3.3, Equations (3)–(4) (lines 148–156): `snrProxy`, `gaussianChannelBound`,
  `mesoscaleEILowerBound`, `gaussianChannelBound_eq_mesoscaleEILowerBound`,
  `integral_toReal_klDiv_gaussianReal_channel_eq`,
  `gaussianChannelBound_eq_integral_klDiv_div_log_two`,
  `gaussianChannelBound_le_integral_klDiv_of_moment_matched`,
  `mesoscaleEILowerBound_le_iff_snrProxy_le`, `mesoscaleEILowerBound_lt_iff_snrProxy_lt`.

## Formalization Notes

See `Papers/arxiv-2508.12016/README.md` (`## Formalization Notes`, Item 3) and
`Papers.«arxiv-2508.12016».GaussianChannel` for the Gaussian-input condition required for
Equation (3) to hold as a mutual-information lower bound.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2508_12016

/-! ### Section 3.2 & Appendix A Lemma 1: Block-Averaged Micro-Fluctuations and Noise Averaging -/

section NoiseAveraging

variable {Ω : Type*}

/-- The block-averaged random variable
$\bar{z}_\ell(\omega) = \ell^{-d} \sum_{i \in \mathrm{LatticeBlock}\,d\,\ell} z_i(\omega)$
obtained by spatial coarse-graining of micro-variables $z_i : \Omega \to \mathbb{R}$ over a
$d$-dimensional block of linear size $\ell$. -/
def blockAvgRV {d l : ℕ} (z : LatticeBlock d l → Ω → ℝ) (ω : Ω) : ℝ :=
  blockMean fun i ↦ z i ω

/-- Definitional unfolding of `blockAvgRV`. -/
theorem blockAvgRV_def {d l : ℕ} (z : LatticeBlock d l → Ω → ℝ) (ω : Ω) :
    blockAvgRV z ω = blockMean fun i ↦ z i ω := by
  rfl

@[simp, grind =]
theorem blockAvgRV_apply {d l : ℕ} (z : LatticeBlock d l → Ω → ℝ) (ω : Ω) :
    blockAvgRV z ω = ((l : ℝ) ^ d)⁻¹ * ∑ i : LatticeBlock d l, z i ω := by
  rw [blockAvgRV_def, blockMean_def]

/-- Function-level representation of `blockAvgRV z` as a scaled finite sum of random variables. -/
theorem blockAvgRV_eq_const_mul_sum {d l : ℕ} (z : LatticeBlock d l → Ω → ℝ) :
    blockAvgRV z = fun ω ↦ ((l : ℝ) ^ d)⁻¹ * (∑ i : LatticeBlock d l, z i) ω := by
  funext ω
  simp [blockAvgRV_apply]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- If every site variable $z_i$ is integrable under $P$, then the block average `blockAvgRV z` is
integrable under $P$. -/
theorem integrable_blockAvgRV {d l : ℕ} {z : LatticeBlock d l → Ω → ℝ}
    (hz : ∀ i : LatticeBlock d l, Integrable (z i) P) :
    Integrable (blockAvgRV z) P := by
  have hfun : blockAvgRV z = fun ω ↦ ((l : ℝ) ^ d)⁻¹ * ∑ i : LatticeBlock d l, z i ω := by
    funext ω; exact blockAvgRV_apply z ω
  rw [hfun]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hz i).const_mul _

/-- If every site variable $z_i$ belongs to $L^p(P)$, then `blockAvgRV z` belongs to $L^p(P)$. -/
theorem memLp_blockAvgRV {d l : ℕ} {p : ℝ≥0∞} {z : LatticeBlock d l → Ω → ℝ}
    (hz : ∀ i : LatticeBlock d l, MemLp (z i) p P) :
    MemLp (blockAvgRV z) p P := by
  have hfun : blockAvgRV z = fun ω ↦ ((l : ℝ) ^ d)⁻¹ * ∑ i : LatticeBlock d l, z i ω := by
    funext ω; exact blockAvgRV_apply z ω
  rw [hfun]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hz i).const_mul _

/-- **Mean preservation under MaxEnt block averaging (Assumption A1)**: if each site variable
$z_i$ in a $d$-dimensional block of linear size $\ell > 0$ has expected value
$\mathbb{E}[z_i] = m$, then the block average $\bar{z}_\ell$ has expected value
$\mathbb{E}[\bar{z}_\ell] = m$. -/
theorem integral_blockAvgRV_eq_target {d l : ℕ} (hl : 0 < l)
    {z : LatticeBlock d l → Ω → ℝ} (hz : ∀ i : LatticeBlock d l, Integrable (z i) P)
    {m : ℝ} (hm : ∀ i : LatticeBlock d l, ∫ ω, z i ω ∂P = m) :
    ∫ ω, blockAvgRV z ω ∂P = m := by
  have hl_ne : (l : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hl.ne')
  simp_rw [blockAvgRV_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hz i]
  simp_rw [hm]
  rw [Finset.sum_const, Finset.card_univ, card_latticeBlock, nsmul_eq_mul, Nat.cast_pow,
    inv_mul_cancel_left₀ hl_ne]

/-- **Noise Averaging Lemma (Assumption A3 & Appendix A Lemma 1, quotient form)**: for pairwise
independent square-integrable micro-variables $\{z_i\}$ on a $d$-dimensional block of linear size
$\ell > 0$ with common site variance $\mathrm{Var}(z_i) = \sigma_0^2$, the variance of the block
average $\bar{z}_\ell$ is $\mathrm{Var}(\bar{z}_\ell) = \sigma_0^2 / \ell^d$. -/
theorem variance_blockAvgRV_eq_div {d l : ℕ} (hl : 0 < l)
    {z : LatticeBlock d l → Ω → ℝ} (hz : ∀ i : LatticeBlock d l, MemLp (z i) 2 P)
    (hindep : Pairwise fun i j ↦ z i ⟂ᵢ[P] z j)
    {σ₀ : ℝ} (hvar : ∀ i : LatticeBlock d l, variance (z i) P = σ₀ ^ 2) :
    variance (blockAvgRV z) P = σ₀ ^ 2 / (l : ℝ) ^ d := by
  have hl_ne : (l : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hl.ne')
  rw [blockAvgRV_eq_const_mul_sum, variance_const_mul,
    IndepFun.variance_sum (fun i _ ↦ hz i) (fun i _ j _ hij ↦ hindep hij)]
  simp_rw [hvar]
  rw [Finset.sum_const, Finset.card_univ, card_latticeBlock, nsmul_eq_mul, Nat.cast_pow]
  field_simp [hl_ne]

/-- **Noise Averaging Lemma (Assumption A3 & Appendix A Lemma 1, negative-power form)**: under the
hypotheses of `variance_blockAvgRV_eq_div`, the variance of the block average scales as
$\mathrm{Var}(\bar{z}_\ell) = \sigma_0^2 \ell^{-d}$. -/
theorem variance_blockAvgRV_eq_mul_rpow_neg {d l : ℕ} (hl : 0 < l)
    {z : LatticeBlock d l → Ω → ℝ} (hz : ∀ i : LatticeBlock d l, MemLp (z i) 2 P)
    (hindep : Pairwise fun i j ↦ z i ⟂ᵢ[P] z j)
    {σ₀ : ℝ} (hvar : ∀ i : LatticeBlock d l, variance (z i) P = σ₀ ^ 2) :
    variance (blockAvgRV z) P = σ₀ ^ 2 * (l : ℝ) ^ (-(d : ℝ)) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  rw [variance_blockAvgRV_eq_div hl hz hindep hvar, Real.rpow_neg hl_pos.le,
    Real.rpow_natCast, div_eq_mul_inv]

/-- The macroscopic noise variance scaling profile
$\mathrm{Var}(\eta_\ell) = \sigma^2 \ell^{-d}$ from Assumption A3 and Lemma 1. -/
def noiseVariance (σ d l : ℝ) : ℝ :=
  σ ^ 2 * l ^ (-d)

/-- Definitional unfolding of `noiseVariance`. -/
theorem noiseVariance_def (σ d l : ℝ) :
    noiseVariance σ d l = σ ^ 2 * l ^ (-d) := by
  rfl

@[simp, grind =]
theorem noiseVariance_apply (σ d l : ℝ) :
    noiseVariance σ d l = σ ^ 2 * l ^ (-d) := by
  rfl

/-- At integer dimension $d \in \mathbb{N}$ and block size $\ell \in \mathbb{N}$ ($\ell > 0$),
$\mathrm{noiseVariance}(\sigma, d, \ell) = \sigma^2 / \ell^d$. -/
theorem noiseVariance_natCast (σ : ℝ) (d : ℕ) {l : ℕ} (hl : 0 < l) :
    noiseVariance σ (d : ℝ) (l : ℝ) = σ ^ 2 / (l : ℝ) ^ d := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  rw [noiseVariance_def, Real.rpow_neg hl_pos.le, Real.rpow_natCast, div_eq_mul_inv]

/-- Direct bridge between the variance of the block-averaged random variable `blockAvgRV z` and
`noiseVariance σ₀ d l`. -/
theorem variance_blockAvgRV_eq_noiseVariance {d l : ℕ} (hl : 0 < l)
    {z : LatticeBlock d l → Ω → ℝ} (hz : ∀ i : LatticeBlock d l, MemLp (z i) 2 P)
    (hindep : Pairwise fun i j ↦ z i ⟂ᵢ[P] z j)
    {σ₀ : ℝ} (hvar : ∀ i : LatticeBlock d l, variance (z i) P = σ₀ ^ 2) :
    variance (blockAvgRV z) P = noiseVariance σ₀ (d : ℝ) (l : ℝ) :=
  variance_blockAvgRV_eq_mul_rpow_neg hl hz hindep hvar

/-- **Noise Averaging Lemma (Assumption A3 & Appendix A Lemma 1, mutually independent form)**:
for mutually independent (`iIndepFun`) square-integrable micro-variables $\{z_i\}$ on a
$d$-dimensional block of linear size $\ell > 0$ with common site variance
$\mathrm{Var}(z_i) = \sigma_0^2$, the variance of the block average $\bar{z}_\ell$ equals
`noiseVariance σ₀ d l`. -/
theorem variance_blockAvgRV_of_iIndepFun {d l : ℕ} (hl : 0 < l)
    {z : LatticeBlock d l → Ω → ℝ} (hz : ∀ i, MemLp (z i) 2 P)
    (hindep : iIndepFun z P) {σ₀ : ℝ} (hvar : ∀ i, variance (z i) P = σ₀ ^ 2) :
    variance (blockAvgRV z) P = noiseVariance σ₀ (d : ℝ) (l : ℝ) :=
  variance_blockAvgRV_eq_noiseVariance hl hz (fun _ _ hij ↦ hindep.indepFun hij) hvar

/-- For $\sigma \ne 0$ and $\ell > 0$, the macro-level noise variance $\sigma^2 \ell^{-d}$ is
strictly positive. -/
theorem noiseVariance_pos {σ : ℝ} (hσ : σ ≠ 0) (d : ℝ) {l : ℝ} (hl : 0 < l) :
    0 < noiseVariance σ d l :=
  mul_pos (sq_pos_of_ne_zero hσ) (Real.rpow_pos_of_pos hl (-d))

/-- For $\sigma \ne 0$ and dimension $d > 0$, the macro-level noise variance
$\ell \mapsto \sigma^2 \ell^{-d}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_noiseVariance {σ : ℝ} (hσ : σ ≠ 0) {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (noiseVariance σ d) (Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  rw [noiseVariance_def, noiseVariance_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg hl₁ hlt (neg_lt_zero.mpr hd)) (sq_pos_of_ne_zero hσ)

/-- For dimension $d > 0$, the macro-level noise variance $\sigma^2 \ell^{-d}$ vanishes in the
macroscopic limit $\ell \to \infty$. -/
theorem tendsto_noiseVariance_atTop (σ : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (noiseVariance σ d) atTop (nhds 0) := by
  rw [show noiseVariance σ d = fun l : ℝ ↦ σ ^ 2 * l ^ (-d) from rfl,
    ← mul_zero (σ ^ 2)]
  exact (tendsto_rpow_neg_atTop hd).const_mul (σ ^ 2)

end NoiseAveraging

/-! ### Section 3.3 Equations (3)–(4): Linear Gaussian Channel Capacity and Mesoscale Bound -/

section LinearGaussianChannel

/-- The signal-to-noise scaling proxy $f(\ell) = s(\ell)^2 \ell^d$ governing the scale dependence
of the per-block effective information lower bound. -/
def snrProxy (d : ℝ) (s : ℝ → ℝ) (l : ℝ) : ℝ :=
  s l ^ 2 * l ^ d

/-- Definitional unfolding of `snrProxy`. -/
theorem snrProxy_def (d : ℝ) (s : ℝ → ℝ) (l : ℝ) :
    snrProxy d s l = s l ^ 2 * l ^ d := by
  rfl

@[simp, grind =]
theorem snrProxy_apply (d : ℝ) (s : ℝ → ℝ) (l : ℝ) :
    snrProxy d s l = s l ^ 2 * l ^ d := by
  rfl

/-- For $\ell \ge 0$, `snrProxy d s l` is nonnegative. -/
theorem snrProxy_nonneg (d : ℝ) (s : ℝ → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ snrProxy d s l :=
  mul_nonneg (sq_nonneg (s l)) (Real.rpow_nonneg hl d)

/-- For $\ell > 0$ and $s(\ell) \ne 0$, `0 < snrProxy d s l`. -/
theorem snrProxy_pos (d : ℝ) {s : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (hsl : s l ≠ 0) :
    0 < snrProxy d s l :=
  mul_pos (sq_pos_of_ne_zero hsl) (Real.rpow_pos_of_pos hl d)

/-- The capacity (in bits) of a scalar linear additive Gaussian channel
$M_{t+\Delta t} = s_\ell M_t + \eta_\ell$ with input variance $V_0 = \mathrm{Var}(M_t)$ and noise
variance $N_\ell = \mathrm{Var}(\eta_\ell)$:
$\mathrm{gaussianChannelBound}(s_\ell, V_0, N_\ell) =
\frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$. -/
def gaussianChannelBound (s_l V₀ N_l : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + s_l ^ 2 * V₀ / N_l)

/-- Definitional unfolding of `gaussianChannelBound`. -/
theorem gaussianChannelBound_def (s_l V₀ N_l : ℝ) :
    gaussianChannelBound s_l V₀ N_l = 2⁻¹ * Real.logb 2 (1 + s_l ^ 2 * V₀ / N_l) := by
  rfl

@[simp, grind =]
theorem gaussianChannelBound_apply (s_l V₀ N_l : ℝ) :
    gaussianChannelBound s_l V₀ N_l = 2⁻¹ * Real.logb 2 (1 + s_l ^ 2 * V₀ / N_l) := by
  rfl

/-- The noise-averaged per-block effective information lower bound (in bits):
$\mathrm{mesoscaleEILowerBound}(C, d, s, \ell) = \frac{1}{2}\log_2(1 + C s(\ell)^2 \ell^d)$,
where $C = V_0 / \sigma^2$. -/
def mesoscaleEILowerBound (C d : ℝ) (s : ℝ → ℝ) (l : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + C * snrProxy d s l)

/-- Definitional unfolding of `mesoscaleEILowerBound`. -/
theorem mesoscaleEILowerBound_def (C d : ℝ) (s : ℝ → ℝ) (l : ℝ) :
    mesoscaleEILowerBound C d s l = 2⁻¹ * Real.logb 2 (1 + C * snrProxy d s l) := by
  rfl

@[simp, grind =]
theorem mesoscaleEILowerBound_apply (C d : ℝ) (s : ℝ → ℝ) (l : ℝ) :
    mesoscaleEILowerBound C d s l = 2⁻¹ * Real.logb 2 (1 + C * (s l ^ 2 * l ^ d)) := by
  rfl

/-- **Derivation of Equation (4) from Equation (3) and Assumption A3**: substituting the
noise-averaging law $N_\ell = \sigma^2 \ell^{-d}$ ($\sigma \ne 0, \ell > 0$) into the linear
Gaussian channel capacity bound yields $\frac{1}{2}\log_2(1 + C s(\ell)^2 \ell^d)$ with
$C = V_0 / \sigma^2$. -/
theorem gaussianChannelBound_eq_mesoscaleEILowerBound {σ : ℝ} (hσ : σ ≠ 0) (V₀ d : ℝ)
    (s : ℝ → ℝ) {l : ℝ} (hl : 0 < l) :
    gaussianChannelBound (s l) V₀ (noiseVariance σ d l) =
      mesoscaleEILowerBound (V₀ / σ ^ 2) d s l := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hpow : (l ^ (-d))⁻¹ = l ^ d := by
    rw [← Real.rpow_neg hl.le, neg_neg]
  rw [gaussianChannelBound_def, mesoscaleEILowerBound_def, noiseVariance_def, snrProxy_def]
  congr 2
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (l ^ (-d)), hpow]
  ring

/-- **Gaussian channel conditional KL integral identity**: for any square-integrable input
distribution $\mu_M$ on $\mathbb{R}$ with second moment $\int x^2\,d\mu_M = V_0$ ($V_0 \ge 0$),
response coefficient $s_\ell \in \mathbb{R}$, and noise variance $N_\ell > 0$, the expected
Kullback–Leibler divergence of the conditional Gaussian output law $\mathcal{N}(s_\ell x, N_\ell)$
against the centered Gaussian output law $\mathcal{N}(0, s_\ell^2 V_0 + N_\ell)$ is
$\frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem integral_toReal_klDiv_gaussianReal_channel_eq {μ_M : Measure ℝ}
    [IsProbabilityMeasure μ_M] (hμ2 : MemLp id 2 μ_M) (s_l : ℝ)
    {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l)
    (hm2 : (∫ x : ℝ, x ^ 2 ∂μ_M) = V₀) :
    (∫ x : ℝ,
        (klDiv (gaussianReal (s_l * x) N_l.toNNReal)
          (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal)).toReal ∂μ_M) =
      2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) := by
  have hOut_pos : 0 < s_l ^ 2 * V₀ + N_l := add_pos_of_nonneg_of_pos (by positivity) hN
  have hvN : N_l.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hvOut : (s_l ^ 2 * V₀ + N_l).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hOut_pos).ne'
  have hpoint : ∀ x : ℝ,
      (klDiv (gaussianReal (s_l * x) N_l.toNNReal)
        (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal)).toReal =
        2⁻¹ * (Real.log ((s_l ^ 2 * V₀ + N_l) / N_l) - 1 +
          N_l / (s_l ^ 2 * V₀ + N_l)) +
          (2⁻¹ * s_l ^ 2 / (s_l ^ 2 * V₀ + N_l)) * x ^ 2 := fun x ↦ by
    rw [toReal_klDiv_gaussianReal (s_l * x) 0 hvN hvOut,
      Real.coe_toNNReal N_l hN.le, Real.coe_toNNReal (s_l ^ 2 * V₀ + N_l) hOut_pos.le]
    have hOut_ne : s_l ^ 2 * V₀ + N_l ≠ 0 := hOut_pos.ne'
    field_simp [hOut_ne]
    ring
  simp_rw [hpoint]
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ_M := hμ2.integrable_sq
  rw [integral_add (integrable_const _) (hint_sq.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hm2]
  have hratio : (s_l ^ 2 * V₀ + N_l) / N_l = 1 + s_l ^ 2 * V₀ / N_l := by
    field_simp [hN.ne']
    ring
  rw [hratio]
  have hOut_ne : s_l ^ 2 * V₀ + N_l ≠ 0 := hOut_pos.ne'
  field_simp [hOut_ne]
  ring

/-- Dividing the expected Gaussian channel KL divergence by $\log 2$ recovers the linear Gaussian
channel bound $\mathrm{gaussianChannelBound}(s_\ell, V_0, N_\ell)$ in bits. -/
theorem gaussianChannelBound_eq_integral_klDiv_div_log_two {μ_M : Measure ℝ}
    [IsProbabilityMeasure μ_M] (hμ2 : MemLp id 2 μ_M) (s_l : ℝ)
    {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l)
    (hm2 : (∫ x : ℝ, x ^ 2 ∂μ_M) = V₀) :
    gaussianChannelBound s_l V₀ N_l =
      (∫ x : ℝ,
        (klDiv (gaussianReal (s_l * x) N_l.toNNReal)
          (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal)).toReal ∂μ_M) / Real.log 2 := by
  rw [integral_toReal_klDiv_gaussianReal_channel_eq hμ2 s_l hV₀ hN hm2,
    gaussianChannelBound_def, Real.logb]
  ring

/-- **Pointwise Gaussian reference-KL projection bound**: for any conditional output probability
measure $P_x$ on $\mathbb{R}$ matching the first and second moments of the linear response model
$M_{t+\Delta t} = s_\ell M_t + \eta_\ell$ ($\mathbb{E}[P_x] = s_\ell x$ and
$\mathrm{Var}(P_x) = N_\ell > 0$), Csiszár's Gaussian minimum-relative-entropy theorem implies
that at every input state $x \in \mathbb{R}$,
$D(\mathcal{N}(s_\ell x, N_\ell) \Vert \mathcal{N}(0, s_\ell^2 V_0 + N_\ell)) \le
D(P_x \Vert \mathcal{N}(0, s_\ell^2 V_0 + N_\ell))$. -/
theorem klDiv_gaussianReal_channel_le_of_moment_matched (s_l : ℝ)
    {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l) (x : ℝ)
    {P_x : Measure ℝ} [IsProbabilityMeasure P_x] (hP2 : MemLp id 2 P_x)
    (hmean : (∫ y : ℝ, y ∂P_x) = s_l * x) (hvar : Var[id; P_x] = N_l) :
    klDiv (gaussianReal (s_l * x) N_l.toNNReal)
        (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal) ≤
      klDiv P_x (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal) := by
  have hOut_pos : 0 < s_l ^ 2 * V₀ + N_l := add_pos_of_nonneg_of_pos (by positivity) hN
  have hvN : N_l.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hvOut : (s_l ^ 2 * V₀ + N_l).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hOut_pos).ne'
  exact klDiv_gaussianReal_le_klDiv hP2 hvN hmean
    (by rw [Real.coe_toNNReal N_l hN.le, hvar]) 0 hvOut

/-- Integrating the pointwise Csiszár Gaussian projection bound over an input distribution
$\mu_M$ with second moment $\int x^2\,d\mu_M = V_0$ shows that the linear Gaussian channel capacity
$\frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$ lower-bounds the expected relative entropy (in bits)
of any moment-matched conditional output family $P_x$ against the fixed Gaussian reference law
$\mathcal{N}(0, s_\ell^2 V_0 + N_\ell)$. Note that by the channel-mutual-information decomposition,
this reference-Gaussian cross-KL exceeds the true mutual information $I(\mu_M, P)$ by
$D(P \circ_m \mu_M \Vert \mathcal{N}(0, s_\ell^2 V_0 + N_\ell))$; see
`Papers.«arxiv-2508.12016».GaussianChannel` for the exact mutual-information upper bound,
worst-case additive noise lower bound under Gaussian input, and exact linear Gaussian EI identity.
-/
theorem gaussianChannelBound_le_integral_klDiv_of_moment_matched {μ_M : Measure ℝ}
    [IsProbabilityMeasure μ_M] (hμ2 : MemLp id 2 μ_M) (s_l : ℝ)
    {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l)
    (hm2 : (∫ x : ℝ, x ^ 2 ∂μ_M) = V₀)
    {P : ℝ → Measure ℝ} [∀ x, IsProbabilityMeasure (P x)]
    (hP2 : ∀ x, MemLp id 2 (P x))
    (hmean : ∀ x, (∫ y : ℝ, y ∂P x) = s_l * x)
    (hvar : ∀ x, Var[id; P x] = N_l)
    (hfin : ∀ x, klDiv (P x) (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal) ≠ ∞)
    (hint : Integrable (fun x ↦
      (klDiv (P x) (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal)).toReal) μ_M) :
    gaussianChannelBound s_l V₀ N_l ≤
      (∫ x : ℝ,
        (klDiv (P x) (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal)).toReal ∂μ_M) /
        Real.log 2 := by
  rw [gaussianChannelBound_eq_integral_klDiv_div_log_two hμ2 s_l hV₀ hN hm2]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  have hOut_pos : 0 < s_l ^ 2 * V₀ + N_l := add_pos_of_nonneg_of_pos (by positivity) hN
  have hvN : N_l.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hvOut : (s_l ^ 2 * V₀ + N_l).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hOut_pos).ne'
  have hint_gauss : Integrable (fun x : ℝ ↦
      (klDiv (gaussianReal (s_l * x) N_l.toNNReal)
        (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal)).toReal) μ_M := by
    have hpoint : (fun x : ℝ ↦
        (klDiv (gaussianReal (s_l * x) N_l.toNNReal)
          (gaussianReal 0 (s_l ^ 2 * V₀ + N_l).toNNReal)).toReal) =
        fun x ↦ 2⁻¹ * (Real.log ((s_l ^ 2 * V₀ + N_l) / N_l) - 1 +
          N_l / (s_l ^ 2 * V₀ + N_l)) +
          (2⁻¹ * s_l ^ 2 / (s_l ^ 2 * V₀ + N_l)) * x ^ 2 := by
      funext x
      rw [toReal_klDiv_gaussianReal (s_l * x) 0 hvN hvOut,
        Real.coe_toNNReal N_l hN.le, Real.coe_toNNReal (s_l ^ 2 * V₀ + N_l) hOut_pos.le]
      have hOut_ne : s_l ^ 2 * V₀ + N_l ≠ 0 := hOut_pos.ne'
      field_simp [hOut_ne]
      ring
    rw [hpoint]
    exact (integrable_const _).add (hμ2.integrable_sq.const_mul _)
  refine integral_mono hint_gauss hint fun x ↦ ?_
  exact ENNReal.toReal_mono (hfin x)
    (klDiv_gaussianReal_channel_le_of_moment_matched s_l hV₀ hN x (hP2 x) (hmean x) (hvar x))

/-- For $C \ge 0$ and $\ell \ge 0$, the mesoscale effective information lower bound
$\mathrm{mesoscaleEILowerBound}(C, d, s, \ell)$ is nonnegative. -/
theorem mesoscaleEILowerBound_nonneg {C : ℝ} (hC : 0 ≤ C) (d : ℝ) (s : ℝ → ℝ)
    {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ mesoscaleEILowerBound C d s l := by
  rw [mesoscaleEILowerBound_def]
  refine mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) ?_)
  linarith [mul_nonneg hC (snrProxy_nonneg d s hl)]

/-- For $C > 0$, $\ell > 0$, and $s(\ell) \ne 0$, the mesoscale effective information lower bound
is strictly positive. -/
theorem mesoscaleEILowerBound_pos {C : ℝ} (hC : 0 < C) (d : ℝ) {s : ℝ → ℝ}
    {l : ℝ} (hl : 0 < l) (hsl : s l ≠ 0) :
    0 < mesoscaleEILowerBound C d s l := by
  rw [mesoscaleEILowerBound_def]
  refine mul_pos (by norm_num) (Real.logb_pos (by norm_num) ?_)
  linarith [mul_pos hC (snrProxy_pos d hl hsl)]

/-- **Monotone equivalence between $\underline{\mathrm{EI}}(\ell)$ and
$f(\ell) = s(\ell)^2 \ell^d$** (weak inequality form): for $C > 0$ and $\ell_1, \ell_2 \ge 0$,
$\mathrm{mesoscaleEILowerBound}(C, d, s, \ell_1) \le
\mathrm{mesoscaleEILowerBound}(C, d, s, \ell_2)$ if and only if
$\mathrm{snrProxy}\,d\,s\,\ell_1 \le \mathrm{snrProxy}\,d\,s\,\ell_2$. -/
theorem mesoscaleEILowerBound_le_iff_snrProxy_le {C : ℝ} (hC : 0 < C) (d : ℝ) (s : ℝ → ℝ)
    {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    mesoscaleEILowerBound C d s l₁ ≤ mesoscaleEILowerBound C d s l₂ ↔
      snrProxy d s l₁ ≤ snrProxy d s l₂ := by
  have h1 : 0 < 1 + C * snrProxy d s l₁ :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC.le (snrProxy_nonneg d s hl₁))
  have h2 : 0 < 1 + C * snrProxy d s l₂ :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC.le (snrProxy_nonneg d s hl₂))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mesoscaleEILowerBound_def, mesoscaleEILowerBound_def, Real.logb, Real.logb,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2⁻¹), div_le_div_iff_of_pos_right hlog2,
    Real.log_le_log_iff h1 h2, add_le_add_iff_left, mul_le_mul_iff_right₀ hC]

/-- **Strict monotone equivalence between $\underline{\mathrm{EI}}(\ell)$ and
$f(\ell) = s(\ell)^2 \ell^d$**: for $C > 0$ and $\ell_1, \ell_2 \ge 0$,
$\mathrm{mesoscaleEILowerBound}(C, d, s, \ell_1) <
\mathrm{mesoscaleEILowerBound}(C, d, s, \ell_2)$ if and only if
$\mathrm{snrProxy}\,d\,s\,\ell_1 < \mathrm{snrProxy}\,d\,s\,\ell_2$. -/
theorem mesoscaleEILowerBound_lt_iff_snrProxy_lt {C : ℝ} (hC : 0 < C) (d : ℝ) (s : ℝ → ℝ)
    {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    mesoscaleEILowerBound C d s l₁ < mesoscaleEILowerBound C d s l₂ ↔
      snrProxy d s l₁ < snrProxy d s l₂ := by
  rw [← not_le, mesoscaleEILowerBound_le_iff_snrProxy_le hC d s hl₂ hl₁, not_le]

end LinearGaussianChannel

end Papers.arxiv_2508_12016
