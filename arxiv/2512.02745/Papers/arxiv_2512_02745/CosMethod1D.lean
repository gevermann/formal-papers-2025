module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralBarron.CosineModes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# One-Dimensional COS Method, Coefficients, and Blockwise Parseval Inequality

This module formalizes the one-dimensional COS definitions from Section 2 of Wang, Shen, and Fang
(`arXiv:2512.02745v1`), including the exact and characteristic-function Fourier-cosine
coefficients $A_k$ and $F_k$, the truncated COS approximation $f_1^N$, the tail cosine energy
$B(L)$, COS-admissibility, and the blockwise one-dimensional Parseval/Bessel inequality on
intervals of length $2L$.

## Main declarations

* `cosExactCoeff`, `cosTruncCharFun`, `cosCharFun`, `cosCharApproxCoeff`, `cosApproxTrunc`:
  exact and characteristic-function-approximated Fourier-cosine coefficients $A_k$, $F_k$ and the
  truncated COS approximation $f_1^N$ on $[a, b]$.
* `cosCharFun_eq_charFun`, `cosExactCoeff_eq_re_truncCharFun`, `cosCharApproxCoeff_eq_integral`,
  `cosCharApproxCoeff_sub_cosExactCoeff`: characteristic-function identities and truncation error
  formula $F_k - A_k$.
* `cosTailEnergy1D`, `SummableCosTailEnergy1D`, `IsCosAdmissible1D`,
  `isCosAdmissible1D_iff_ennreal`: the tail cosine energy functional $B(L)$, modewise summability,
  COS-admissibility predicate $\lim_{L \to \infty} B(L) = 0$, and equivalence with extended-real
  series convergence in `ℝ≥0∞`.
* `tsum_cos_sq_le_two_mul_setIntegral_sq`, `tsum_cos_shift_sq_le_two_mul_setIntegral_sq`:
  blockwise Parseval/Bessel bounds on intervals of length $2L$.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 2):
  * Unlabelled display equations (lines 93–111): `cosExactCoeff`, `cosTruncCharFun`,
    `cosCharFun`, `cosCharApproxCoeff`, `cosApproxTrunc`, `cosExactCoeff_eq_re_truncCharFun`,
    `cosCharApproxCoeff_eq_integral`, `cosCharApproxCoeff_sub_cosExactCoeff`.
  * Definition 1 (lines 118–123): `cosTailEnergy1D`, `IsCosAdmissible1D`.
  * Section 3 blockwise Parseval step (lines 179–181):
    `tsum_cos_sq_le_two_mul_setIntegral_sq`, `tsum_cos_shift_sq_le_two_mul_setIntegral_sq`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2512_02745

section Definitions

/-- Exact $k$-th Fourier-cosine coefficient $A_k$ of $f$ on $[a, b]$. -/
def cosExactCoeff (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  (2 / (b - a)) * ∫ x in Icc a b, f x * Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a)))

/-- Unfolding lemma for `cosExactCoeff`. -/
lemma cosExactCoeff_def (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    cosExactCoeff f a b k =
      (2 / (b - a)) * ∫ x in Icc a b, f x * Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) :=
  (rfl)

/-- Truncated Fourier transform $\phi_1(\omega) = \int_a^b e^{i \omega x} f(x)\,dx$. -/
def cosTruncCharFun (f : ℝ → ℝ) (a b ω : ℝ) : ℂ :=
  ∫ x in Icc a b, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ)

/-- Unfolding lemma for `cosTruncCharFun`. -/
lemma cosTruncCharFun_def (f : ℝ → ℝ) (a b ω : ℝ) :
    cosTruncCharFun f a b ω =
      ∫ x in Icc a b, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ) := (rfl)

/-- Full-line Fourier transform / characteristic function
$\phi(\omega) = \int_{\mathbb{R}} e^{i \omega x} f(x)\,dx$. -/
def cosCharFun (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ)

/-- Unfolding lemma for `cosCharFun`. -/
lemma cosCharFun_def (f : ℝ → ℝ) (ω : ℝ) :
    cosCharFun f ω = ∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ) := (rfl)

/-- Characteristic-function approximation $F_k$ to the $k$-th Fourier-cosine coefficient on
$[a, b]$. -/
def cosCharApproxCoeff (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  (2 / (b - a)) *
    (cosCharFun f ((k : ℝ) * Real.pi / (b - a)) *
      Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ))).re

/-- Unfolding lemma for `cosCharApproxCoeff`. -/
lemma cosCharApproxCoeff_def (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    cosCharApproxCoeff f a b k =
      (2 / (b - a)) *
        (cosCharFun f ((k : ℝ) * Real.pi / (b - a)) *
          Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ))).re := (rfl)

/-- $N$-term truncated COS approximation $f_1^N$ supported on $[a, b]$, where the $k = 0$ term is
weighted by $1/2$. -/
def cosApproxTrunc (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc a b then
    ∑ k ∈ Finset.range N,
      (if k = 0 then (1 / 2 : ℝ) else 1) * cosCharApproxCoeff f a b k *
        Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a)))
  else 0

/-- Unfolding lemma for `cosApproxTrunc`. -/
lemma cosApproxTrunc_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) (x : ℝ) :
    cosApproxTrunc f a b N x =
      if x ∈ Icc a b then
        ∑ k ∈ Finset.range N,
          (if k = 0 then (1 / 2 : ℝ) else 1) * cosCharApproxCoeff f a b k *
            Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a)))
      else 0 := (rfl)

/-- Evaluation of `cosApproxTrunc` inside $[a, b]$. -/
lemma cosApproxTrunc_of_mem {f : ℝ → ℝ} {a b : ℝ} (N : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    cosApproxTrunc f a b N x =
      ∑ k ∈ Finset.range N,
        (if k = 0 then (1 / 2 : ℝ) else 1) * cosCharApproxCoeff f a b k *
          Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) := by
  rw [cosApproxTrunc_def, ite_eq_left hx]

/-- Evaluation of `cosApproxTrunc` outside $[a, b]$. -/
lemma cosApproxTrunc_of_notMem {f : ℝ → ℝ} {a b : ℝ} (N : ℕ) {x : ℝ} (hx : x ∉ Icc a b) :
    cosApproxTrunc f a b N x = 0 := by
  rw [cosApproxTrunc_def, ite_eq_right hx]

/-- Measurability of `cosApproxTrunc`. -/
@[fun_prop]
lemma measurable_cosApproxTrunc (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    Measurable (cosApproxTrunc f a b N) := by
  have heq : cosApproxTrunc f a b N = fun x ↦
      if x ∈ Icc a b then
        ∑ k ∈ Finset.range N,
          (if k = 0 then (1 / 2 : ℝ) else 1) * cosCharApproxCoeff f a b k *
            Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a)))
      else 0 := funext (cosApproxTrunc_def f a b N)
  rw [heq]
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

/-- Tail cosine energy $B(L)$ for symmetric truncation interval $[-L, L]$. -/
def cosTailEnergy1D (f : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / L) *
    (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2

/-- Unfolding lemma for `cosTailEnergy1D`. -/
lemma cosTailEnergy1D_def (f : ℝ → ℝ) (L : ℝ) :
    cosTailEnergy1D f L =
      ∑' k : ℕ, (1 / L) *
        (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 :=
  (rfl)

/-- Nonnegativity of `cosTailEnergy1D` for `0 ≤ L`. -/
lemma cosTailEnergy1D_nonneg (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ cosTailEnergy1D f L := by
  rw [cosTailEnergy1D_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (one_div_nonneg.mpr hL) (sq_nonneg _)

/-- Modewise summability of the one-dimensional tail cosine energy series $B(L)$. -/
def SummableCosTailEnergy1D (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Summable fun k : ℕ ↦ (1 / L) *
    (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2

/-- Characterization of `SummableCosTailEnergy1D`. -/
@[simp, grind =]
lemma summableCosTailEnergy1D_iff {f : ℝ → ℝ} {L : ℝ} :
    SummableCosTailEnergy1D f L ↔
      Summable fun k : ℕ ↦ (1 / L) *
        (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 :=
  Iff.rfl

/-- One-dimensional COS-admissibility: $f \in L^1(\mathbb{R})$, the tail cosine energy series
$B(L)$ is eventually summable for large $L$, and $\lim_{L \to \infty} B(L) = 0$. -/
def IsCosAdmissible1D (f : ℝ → ℝ) : Prop :=
  Integrable f volume ∧
    (∀ᶠ L in atTop, SummableCosTailEnergy1D f L) ∧
    Tendsto (cosTailEnergy1D f) atTop (𝓝 0)

/-- Characterization of `IsCosAdmissible1D`. -/
@[simp, grind =]
lemma isCosAdmissible1D_iff {f : ℝ → ℝ} :
    IsCosAdmissible1D f ↔
      Integrable f volume ∧
        (∀ᶠ L in atTop, SummableCosTailEnergy1D f L) ∧
        Tendsto (cosTailEnergy1D f) atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalence of `IsCosAdmissible1D` with convergence to $0$ in `ℝ≥0∞` of the extended-real tail
cosine energy series, ensuring divergent tail series cannot satisfy admissibility via `tsum`
defaulting to `0`. -/
theorem isCosAdmissible1D_iff_ennreal {f : ℝ → ℝ} :
    IsCosAdmissible1D f ↔
      Integrable f volume ∧
        Tendsto (fun L : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal ((1 / L) *
          (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2))
          atTop (𝓝 0) := by
  rw [isCosAdmissible1D_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hsumm, htend⟩
    have heq : (fun L : ℝ ↦ ENNReal.ofReal (cosTailEnergy1D f L)) =ᶠ[atTop]
        fun L : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal ((1 / L) *
          (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsumm] with L hL hL_sum
      rw [cosTailEnergy1D_def]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
        (summableCosTailEnergy1D_iff.mp hL_sum)
    have hofReal : Tendsto (fun L : ℝ ↦ ENNReal.ofReal (cosTailEnergy1D f L)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htend
    exact hofReal.congr' heq
  · intro htend
    have hlt_top : ∀ᶠ L : ℝ in atTop,
        (∑' k : ℕ, ENNReal.ofReal ((1 / L) *
          (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2)) <
          (1 : ℝ≥0∞) :=
      htend.eventually (Iio_mem_nhds zero_lt_one)
    have hsumm : ∀ᶠ L : ℝ in atTop, SummableCosTailEnergy1D f L := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlt_top] with L hL hlt
      rw [summableCosTailEnergy1D_iff]
      have hne : (∑' k : ℕ, (((1 / L) *
          (∫ x in (Icc (-L) L)ᶜ,
            f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ (lt_trans hlt ENNReal.one_lt_top))
        simp [ENNReal.ofReal]
      have hnn := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne
      exact hnn.congr fun k ↦
        Real.coe_toNNReal _ (mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
    refine ⟨hsumm, ?_⟩
    have htoReal : Tendsto (fun L : ℝ ↦ (∑' k : ℕ, ENNReal.ofReal ((1 / L) *
        (∫ x in (Icc (-L) L)ᶜ,
          f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2)).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    refine htoReal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsumm] with L hL hL_sum
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
        (summableCosTailEnergy1D_iff.mp hL_sum),
      ← cosTailEnergy1D_def, ENNReal.toReal_ofReal (cosTailEnergy1D_nonneg f hL.le)]

end Definitions

section CharacteristicIdentities

private lemma re_exp_mul_ofReal_eq_cos (θ r : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)).re = r * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, mul_comm r]

private lemma integrable_exp_mul_ofReal {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ)) μ := by
  have hm : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ)) μ := by
    refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine Integrable.mono' hf.norm hm (Filter.Eventually.of_forall fun x ↦ ?_)
  have harg : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Agreement of `cosCharFun` with `MeasureTheory.charFun` for nonnegative densities. -/
theorem cosCharFun_eq_charFun {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (ω : ℝ) :
    cosCharFun f ω = MeasureTheory.charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ω := by
  rw [cosCharFun_def, MeasureTheory.charFun_apply_real]
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nn x), Complex.real_smul,
    show (ω : ℂ) * (x : ℂ) * Complex.I = Complex.I * (ω : ℂ) * (x : ℂ) by ring]
  ring

/-- Expression of the exact cosine coefficient $A_k$ via the truncated characteristic function
$\phi_1$. -/
theorem cosExactCoeff_eq_re_truncCharFun {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : IntegrableOn f (Icc a b) volume) (k : ℕ) :
    cosExactCoeff f a b k =
      (2 / (b - a)) *
        (cosTruncCharFun f a b ((k : ℝ) * Real.pi / (b - a)) *
          Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ))).re := by
  rw [cosExactCoeff_def, cosTruncCharFun_def]
  congr 1
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hint := integrable_exp_mul_ofReal hf ((k : ℝ) * Real.pi / (b - a))
  have hint' : IntegrableOn
      (fun x : ℝ ↦ Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ)) *
        (f x : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ)))
      (Icc a b) volume := hint.mul_const _
  rw [← integral_mul_const, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp : Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ)) *
      (f x : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((k : ℝ) * Real.pi * ((x - a) / (b - a)) : ℝ) : ℂ)) *
        (f x : ℂ) := by
    calc
      _ = (Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ))) *
            (f x : ℂ) := by
          ring
      _ = Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ) +
            (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ))) * (f x : ℂ) := by
          rw [← Complex.exp_add]
      _ = Complex.exp (Complex.I * (((k : ℝ) * Real.pi * ((x - a) / (b - a)) : ℝ) : ℂ)) *
            (f x : ℂ) := by
          congr 2; push_cast; field_simp [hsub]; ring
  dsimp only
  rw [Complex.reCLM_apply, hexp, re_exp_mul_ofReal_eq_cos]

/-- Integral representation of the characteristic-function cosine coefficient $F_k$. -/
theorem cosCharApproxCoeff_eq_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : Integrable f volume) (k : ℕ) :
    cosCharApproxCoeff f a b k =
      (2 / (b - a)) * ∫ x : ℝ, f x * Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) := by
  rw [cosCharApproxCoeff_def, cosCharFun_def]
  congr 1
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hint := integrable_exp_mul_ofReal hf ((k : ℝ) * Real.pi / (b - a))
  have hint' : Integrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ)) *
        (f x : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ)))
      volume := hint.mul_const _
  rw [← integral_mul_const, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp : Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ)) *
      (f x : ℂ) * Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((k : ℝ) * Real.pi * ((x - a) / (b - a)) : ℝ) : ℂ)) *
        (f x : ℂ) := by
    calc
      _ = (Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ))) *
            (f x : ℂ) := by
          ring
      _ = Complex.exp (Complex.I * (((k : ℝ) * Real.pi / (b - a) : ℝ) : ℂ) * (x : ℂ) +
            (-Complex.I * (((k : ℝ) * a * Real.pi / (b - a) : ℝ) : ℂ))) * (f x : ℂ) := by
          rw [← Complex.exp_add]
      _ = Complex.exp (Complex.I * (((k : ℝ) * Real.pi * ((x - a) / (b - a)) : ℝ) : ℂ)) *
            (f x : ℂ) := by
          congr 2; push_cast; field_simp [hsub]; ring
  dsimp only
  rw [Complex.reCLM_apply, hexp, re_exp_mul_ofReal_eq_cos]

/-- Truncation error formula $F_k - A_k$ for the COS coefficients on $[a, b]$. -/
theorem cosCharApproxCoeff_sub_cosExactCoeff {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : Integrable f volume) (k : ℕ) :
    cosCharApproxCoeff f a b k - cosExactCoeff f a b k =
      (2 / (b - a)) *
        ∫ x in (Icc a b)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a))) := by
  rw [cosCharApproxCoeff_eq_integral hab hf k, cosExactCoeff_def, ← mul_sub]
  congr 1
  have hint_cos : Integrable
      (fun x : ℝ ↦ f x * Real.cos ((k : ℝ) * Real.pi * ((x - a) / (b - a)))) volume := by
    refine Integrable.mono' hf.norm (hf.aestronglyMeasurable.mul (by fun_prop))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsplit := integral_add_compl (s := Icc a b) measurableSet_Icc hint_cos
  linarith

end CharacteristicIdentities

section UnitRescaleAndParseval

/-- Affine map sending the unit cube coordinate $u \in (0, 1)^1$ to $[a, a + 2L]$. -/
def toUnitCube1D (a L : ℝ) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a + 2 * L * u 0

/-- Unfolding lemma for `toUnitCube1D`. -/
lemma toUnitCube1D_def (a L : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    toUnitCube1D a L u = a + 2 * L * u 0 := (rfl)

/-- Affine map sending $x \in [a, a + 2L]$ to the unit cube $(0, 1)^1$. -/
def fromUnitCube1D (a L : ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (x - a) / (2 * L)

/-- Unfolding lemma for `fromUnitCube1D`. -/
lemma fromUnitCube1D_def (a L : ℝ) (x : ℝ) :
    fromUnitCube1D a L x = WithLp.toLp 2 fun _ ↦ (x - a) / (2 * L) := (rfl)

@[simp, grind =]
lemma toUnitCube1D_fromUnitCube1D {a L : ℝ} (hL : 0 < L) (x : ℝ) :
    toUnitCube1D a L (fromUnitCube1D a L x) = x := by
  rw [toUnitCube1D_def, fromUnitCube1D_def]
  change a + 2 * L * ((x - a) / (2 * L)) = x
  have h2L : 2 * L ≠ 0 := by positivity
  field_simp [h2L]
  ring

@[simp, grind =]
lemma fromUnitCube1D_toUnitCube1D {a L : ℝ} (hL : 0 < L) (u : EuclideanSpace ℝ (Fin 1)) :
    fromUnitCube1D a L (toUnitCube1D a L u) = u := by
  ext i
  fin_cases i
  rw [fromUnitCube1D_def, toUnitCube1D_def]
  change (a + 2 * L * u 0 - a) / (2 * L) = u 0
  have h2L : 2 * L ≠ 0 := by positivity
  field_simp [h2L]
  ring

lemma measurable_fromUnitCube1D (a L : ℝ) : Measurable (fromUnitCube1D a L) := by
  have heq : fromUnitCube1D a L =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘ fun x (_ : Fin 1) ↦ (x - a) / (2 * L) :=
    funext fun x ↦ fromUnitCube1D_def a L x
  rw [heq]
  exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (by fun_prop)

lemma measurable_toUnitCube1D (a L : ℝ) : Measurable (toUnitCube1D a L) := by
  have heq : toUnitCube1D a L = fun u : EuclideanSpace ℝ (Fin 1) ↦ a + 2 * L * u 0 :=
    funext fun u ↦ toUnitCube1D_def a L u
  rw [heq]
  exact measurable_const.add (measurable_const.mul (PiLp.continuous_apply 2 _ 0).measurable)

private def unitCube1DMesEquiv (a L : ℝ) (hL : 0 < L) : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) where
  toFun := fromUnitCube1D a L
  invFun := toUnitCube1D a L
  left_inv := toUnitCube1D_fromUnitCube1D hL
  right_inv := fromUnitCube1D_toUnitCube1D hL
  measurable_toFun := measurable_fromUnitCube1D a L
  measurable_invFun := measurable_toUnitCube1D a L

lemma measurePreserving_fromUnitCube1D {a L : ℝ} (hL : 0 < L) :
    MeasurePreserving (fromUnitCube1D a L)
      (ENNReal.ofReal (2 * L)⁻¹ • volume.restrict (Ioo a (a + 2 * L)))
      (volume.restrict (SpectralBarron.unitOpenCube 1)) := by
  have h2L : 0 < 2 * L := by positivity
  have hmp_sub : MeasurePreserving (fun x : ℝ ↦ x - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
  have hmp_aff : MeasurePreserving (fun x : ℝ ↦ (x - a) / (2 * L))
      (ENNReal.ofReal (2 * L)⁻¹ • volume.restrict (Ioo a (a + 2 * L)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmap_mul : Measure.map (fun y : ℝ ↦ (2 * L)⁻¹ * y) (volume : Measure ℝ) =
        ENNReal.ofReal (2 * L) • (volume : Measure ℝ) := by
      simpa [abs_of_pos h2L, inv_inv] using Real.map_volume_mul_left (inv_ne_zero h2L.ne')
    have hfun : (fun x : ℝ ↦ (x - a) / (2 * L)) =
        (fun y : ℝ ↦ (2 * L)⁻¹ * y) ∘ fun x : ℝ ↦ x - a := by
      ext x; dsimp only [Function.comp_def]; ring
    have hmap_all : Measure.map (fun x : ℝ ↦ (x - a) / (2 * L)) (volume : Measure ℝ) =
        ENNReal.ofReal (2 * L) • (volume : Measure ℝ) := by
      rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hmp_sub.map_eq, hmap_mul]
    have hpre : (fun x : ℝ ↦ (x - a) / (2 * L)) ⁻¹' Ioo (0 : ℝ) 1 = Ioo a (a + 2 * L) := by
      ext x; simp only [mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        rw [lt_div_iff₀ h2L, zero_mul, sub_pos] at h1
        rw [div_lt_one h2L, sub_lt_iff_lt_add'] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨div_pos (sub_pos.mpr h1) h2L, (div_lt_one h2L).mpr (by linarith)⟩
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_smul, ← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ioo,
      hmap_all, Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2L.le),
      inv_mul_cancel₀ h2L.ne', ENNReal.ofReal_one, one_smul]
    exact (by fun_prop : Measurable fun x : ℝ ↦ (x - a) / (2 * L)).aemeasurable
  have hmp_pi : MeasurePreserving (fun x : ℝ ↦ fun _ : Fin 1 ↦ (x - a) / (2 * L))
      (ENNReal.ofReal (2 * L)⁻¹ • volume.restrict (Ioo a (a + 2 * L)))
      ((Measure.pi fun _ : Fin 1 ↦ volume).restrict
        (Set.univ.pi fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1)) := by
    rw [Measure.restrict_pi_pi]
    have huniq_mp : MeasurePreserving (fun y : ℝ ↦ fun _ : Fin 1 ↦ y)
        (volume.restrict (Ioo (0 : ℝ) 1))
        (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine ⟨by fun_prop, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
      have hpre' : (fun y (_ : Fin 1) ↦ y) ⁻¹' Set.univ.pi s = s 0 := by ext y; simp
      rw [hpre']
      simp [Finset.univ_unique]
    exact huniq_mp.comp hmp_aff
  have heq_pi : (volume : Measure (EuclideanSpace ℝ (Fin 1))) =
      Measure.map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) (Measure.pi fun _ : Fin 1 ↦ volume) := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
    exact h.map_eq.symm
  have hpre_cube : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ⁻¹' SpectralBarron.unitOpenCube 1 =
      Set.univ.pi fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1 := by
    ext f; simp [SpectralBarron.mem_unitOpenCube_iff]
  have hfrom_eq : fromUnitCube1D a L =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘ fun x : ℝ ↦ fun _ : Fin 1 ↦ (x - a) / (2 * L) :=
    funext fun x ↦ fromUnitCube1D_def a L x
  refine ⟨measurable_fromUnitCube1D a L, ?_⟩
  rw [hfrom_eq, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable hmp_pi.measurable,
    hmp_pi.map_eq, heq_pi, ← hpre_cube,
    ← Measure.restrict_map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable
      (SpectralBarron.isOpen_unitOpenCube 1).measurableSet]

lemma measurePreserving_toUnitCube1D {a L : ℝ} (hL : 0 < L) :
    MeasurePreserving (toUnitCube1D a L)
      (volume.restrict (SpectralBarron.unitOpenCube 1))
      (ENNReal.ofReal (2 * L)⁻¹ • volume.restrict (Ioo a (a + 2 * L))) :=
  (measurePreserving_fromUnitCube1D hL).symm (unitCube1DMesEquiv a L hL)

lemma memLp_rescaleToUnit1D {f : ℝ → ℝ} {a L : ℝ} (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (Icc a (a + 2 * L)))) :
    MemLp (fun u ↦ f (toUnitCube1D a L u)) 2 (volume.restrict (SpectralBarron.unitOpenCube 1)) := by
  have hf_ioo : MemLp f 2 (volume.restrict (Ioo a (a + 2 * L))) :=
    hf.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hf_smul : MemLp f 2 (ENNReal.ofReal (2 * L)⁻¹ • volume.restrict (Ioo a (a + 2 * L))) :=
    hf_ioo.smul_measure ENNReal.ofReal_ne_top
  exact hf_smul.comp_measurePreserving (measurePreserving_toUnitCube1D hL)

lemma setIntegral_rescaleToUnit1D_eq (g : ℝ → ℝ) {a L : ℝ} (hL : 0 < L) :
    ∫ u in SpectralBarron.unitOpenCube 1, g (toUnitCube1D a L u) =
      (2 * L)⁻¹ * ∫ x in Icc a (a + 2 * L), g x := by
  have hmp := measurePreserving_toUnitCube1D (a := a) hL
  have hemb : MeasurableEmbedding (toUnitCube1D a L) :=
    (unitCube1DMesEquiv a L hL).symm.measurableEmbedding
  rw [← hemb.integral_map, hmp.map_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_Icc_eq_integral_Ioo]

private lemma cosineBasis1D_inner_eq {f : ℝ → ℝ} {a L : ℝ} (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (Icc a (a + 2 * L)))) (k : ℕ) :
    inner ℝ (SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k))
        ((memLp_rescaleToUnit1D hL hf).toLp (fun u ↦ f (toUnitCube1D a L u))) =
      (if k = 0 then 1 else Real.sqrt 2) * (2 * L)⁻¹ *
        ∫ x in Icc a (a + 2 * L), f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L)) := by
  rw [L2.inner_def]
  have h1 := SpectralBarron.coeFn_cosineHilbertBasis (d := 1) (fun _ ↦ k)
  have h2 := (memLp_rescaleToUnit1D hL hf).coeFn_toLp
  have hae : (fun u ↦ inner ℝ (SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k) u)
        ((memLp_rescaleToUnit1D hL hf).toLp (fun u ↦ f (toUnitCube1D a L u)) u)) =ᵐ[
      volume.restrict (SpectralBarron.unitOpenCube 1)]
      fun u ↦ (if k = 0 then 1 else Real.sqrt 2) *
        (f (toUnitCube1D a L u) *
          Real.cos ((k : ℝ) * Real.pi * (toUnitCube1D a L u - a) / (2 * L))) := by
    filter_upwards [h1, h2] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, conj_trivial, SpectralBarron.normCosineMode_eq_prod]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, toUnitCube1D_def]
    have h2L : 2 * L ≠ 0 := by positivity
    have harg : Real.pi * (k : ℝ) * u 0 =
        (k : ℝ) * Real.pi * (a + 2 * L * u 0 - a) / (2 * L) := by
      field_simp [h2L]; ring
    rw [harg]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_rescaleToUnit1D_eq (fun x ↦ f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L)))
      hL, mul_assoc]

/-- Blockwise one-dimensional Parseval/Bessel inequality on an interval $[a, a + 2L]$ of length
$2L$, bounding the weighted sum of squared cosine integrals by $2 \int_a^{a+2L} f(x)^2\,dx$. -/
theorem tsum_cos_sq_le_two_mul_setIntegral_sq {f : ℝ → ℝ} {a L : ℝ} (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (Icc a (a + 2 * L)))) :
    Summable (fun k : ℕ ↦ (1 / L) *
        (∫ x in Icc a (a + 2 * L), f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L))) ^ 2) ∧
      (∑' k : ℕ, (1 / L) *
          (∫ x in Icc a (a + 2 * L), f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L))) ^ 2) ≤
        2 * ∫ x in Icc a (a + 2 * L), f x ^ 2 := by
  let gLp := (memLp_rescaleToUnit1D hL hf).toLp (fun u ↦ f (toUnitCube1D a L u))
  let b := SpectralBarron.cosineHilbertBasis 1
  have hparseval := b.hasSum_inner_mul_inner gLp gLp
  have hparseval_sq : HasSum (fun κ : Fin 1 → ℕ ↦ ‖inner ℝ (b κ) gLp‖ ^ 2) (‖gLp‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine hparseval.congr_fun fun κ ↦ ?_
    rw [real_inner_comm gLp (b κ), ← sq, Real.norm_eq_abs, sq_abs]
  have hnorm_gLp : ‖gLp‖ ^ 2 = (2 * L)⁻¹ * ∫ x in Icc a (a + 2 * L), f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun u ↦ inner ℝ (gLp u) (gLp u)) =ᵐ[volume.restrict (SpectralBarron.unitOpenCube 1)]
        fun u ↦ (f (toUnitCube1D a L u)) ^ 2 := by
      filter_upwards [(memLp_rescaleToUnit1D hL hf).coeFn_toLp] with u hu
      rw [hu, RCLike.inner_apply, conj_trivial, sq]
    rw [integral_congr_ae hae, setIntegral_rescaleToUnit1D_eq (fun x ↦ f x ^ 2) hL]
  let e0 : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := fun k _ ↦ k
      invFun := fun κ ↦ κ 0
      left_inv := fun _ ↦ rfl
      right_inv := fun κ ↦ funext fun i ↦ by fin_cases i; rfl }
  have hsum_nat : Summable (fun k : ℕ ↦ ‖inner ℝ (b (fun _ ↦ k)) gLp‖ ^ 2) :=
    e0.summable_iff.mpr hparseval_sq.summable
  have htsum_le : (∑' k : ℕ, ‖inner ℝ (b (fun _ ↦ k)) gLp‖ ^ 2) ≤
      (2 * L)⁻¹ * ∫ x in Icc a (a + 2 * L), f x ^ 2 := by
    change (∑' k : ℕ, ‖inner ℝ (b (e0 k)) gLp‖ ^ 2) ≤ _
    rw [e0.tsum_eq (fun κ : Fin 1 → ℕ ↦ ‖inner ℝ (b κ) gLp‖ ^ 2), hparseval_sq.tsum_eq, hnorm_gLp]
  have hterm_le : ∀ k : ℕ,
      (1 / L) *
          (∫ x in Icc a (a + 2 * L), f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L))) ^ 2 ≤
        (4 * L) * ‖inner ℝ (b (fun _ ↦ k)) gLp‖ ^ 2 := by
    intro k
    rw [cosineBasis1D_inner_eq hL hf k, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow]
    have hc_sq : 1 ≤ (if k = 0 then (1 : ℝ) else Real.sqrt 2) ^ 2 := by
      split_ifs
      · norm_num
      · rw [Real.sq_sqrt zero_le_two]; norm_num
    have h2L : 0 < 2 * L := by positivity
    calc
      (1 / L) *
          (∫ x in Icc a (a + 2 * L), f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L))) ^ 2
        = (4 * L) * (1 * (2 * L)⁻¹ ^ 2 *
            (∫ x in Icc a (a + 2 * L),
              f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L))) ^ 2) := by
          field_simp [hL.ne']; ring
      _ ≤ (4 * L) * ((if k = 0 then (1 : ℝ) else Real.sqrt 2) ^ 2 * (2 * L)⁻¹ ^ 2 *
            (∫ x in Icc a (a + 2 * L),
              f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L))) ^ 2) := by
          gcongr
  refine ⟨Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
    hterm_le (hsum_nat.mul_left (4 * L)), ?_⟩
  calc
    ∑' k : ℕ, (1 / L) *
        (∫ x in Icc a (a + 2 * L), f x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (2 * L))) ^ 2
      ≤ ∑' k : ℕ, (4 * L) * ‖inner ℝ (b (fun _ ↦ k)) gLp‖ ^ 2 :=
        Summable.tsum_le_tsum hterm_le
          (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
            hterm_le (hsum_nat.mul_left (4 * L)))
          (hsum_nat.mul_left (4 * L))
    _ = (4 * L) * ∑' k : ℕ, ‖inner ℝ (b (fun _ ↦ k)) gLp‖ ^ 2 := tsum_mul_left
    _ ≤ (4 * L) * ((2 * L)⁻¹ * ∫ x in Icc a (a + 2 * L), f x ^ 2) := by gcongr
    _ = 2 * ∫ x in Icc a (a + 2 * L), f x ^ 2 := by field_simp [hL.ne']; norm_num

/-- Shifted blockwise Parseval/Bessel inequality on $I_j = [(2j - 1)L, (2j + 1)L]$ with the
COS phase $(x + L)/(2L)$, bounding the weighted sum of squared cosine integrals by
$2 \int_{I_j} f(x)^2\,dx$. -/
theorem tsum_cos_shift_sq_le_two_mul_setIntegral_sq {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hf : MemLp f 2
      (volume.restrict (Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) + 1) * L)))) :
    Summable (fun k : ℕ ↦ (1 / L) *
        (∫ x in Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) + 1) * L),
          f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2) ∧
      (∑' k : ℕ, (1 / L) *
          (∫ x in Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) + 1) * L),
            f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2) ≤
        2 * ∫ x in Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) + 1) * L), f x ^ 2 := by
  have heq_end : (2 * (j : ℝ) + 1) * L = (2 * (j : ℝ) - 1) * L + 2 * L := by ring
  rw [heq_end] at hf ⊢
  obtain ⟨hsumm, hle⟩ := tsum_cos_sq_le_two_mul_setIntegral_sq hL hf
  have hcos_sq : ∀ k : ℕ,
      (∫ x in Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) - 1) * L + 2 * L),
        f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 =
      (∫ x in Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) - 1) * L + 2 * L),
        f x * Real.cos ((k : ℝ) * Real.pi * (x - (2 * (j : ℝ) - 1) * L) / (2 * L))) ^ 2 := by
    intro k
    have hcos_pt : ∀ x : ℝ,
        Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) =
          (-1 : ℝ) ^ (k * j) *
            Real.cos ((k : ℝ) * Real.pi * (x - (2 * (j : ℝ) - 1) * L) / (2 * L)) := by
      intro x
      have harg : (k : ℝ) * Real.pi * (x + L) / (2 * L) =
          (k : ℝ) * Real.pi * (x - (2 * (j : ℝ) - 1) * L) / (2 * L) +
            ((k * j : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp [hL.ne']; ring
      rw [harg, Real.cos_add_nat_mul_pi, mul_comm]
    have hint_eq :
        ∫ x in Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) - 1) * L + 2 * L),
          f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) =
        (-1 : ℝ) ^ (k * j) *
          ∫ x in Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) - 1) * L + 2 * L),
            f x * Real.cos ((k : ℝ) * Real.pi * (x - (2 * (j : ℝ) - 1) * L) / (2 * L)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [hcos_pt]; ring
    rw [hint_eq, mul_pow, ← pow_mul, mul_comm (k * j) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  simp_rw [hcos_sq]
  exact ⟨hsumm, hle⟩

end UnitRescaleAndParseval

end Papers.arxiv_2512_02745
