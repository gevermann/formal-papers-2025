module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Integer Encoding
   via Integral Balance", arXiv:2505.02259, https://arxiv.org/abs/2505.02259. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Core Definitions and Exact Gaussian Integrals for Smooth Integer Encoding

Defines the coefficient sequence $a_n$, partial sums $S(N)$, discrete and continuous-extension
encoding functions $f_N(t)$, integral maps $I(N)$, sigmoid-smoothed variants, and the separable
multivariate extension from `arXiv:2505.02259`, together with their immediate API lemmas and
exact Gaussian integral evaluations.

## Main declarations

- `Papers.arxiv_2505_02259.coeff`: coefficient sequence $a_n = ((1/2)^n + (-1)^n) / n$ for
  $n \ge 1$ (guarded to $0$ at $n = 0$).
- `Papers.arxiv_2505_02259.partialSum`: partial sum $S(N) = \sum_{n=1}^N a_n$.
- `Papers.arxiv_2505_02259.gaussianBump`: localized Gaussian bump
  $\exp(-(t - c)^2 / (2\delta^2))$.
- `Papers.arxiv_2505_02259.encodingFun`, `Papers.arxiv_2505_02259.integralMap`: discrete
  smooth counter function $f_N(t)$ and its integral map $I(N) = \int_{-\infty}^\infty f_N(t)\,dt$.
- `Papers.arxiv_2505_02259.contEncodingFun`, `Papers.arxiv_2505_02259.contIntegralMap`:
  piecewise-linear continuous extension of $f_N(t)$ and $I(N)$ to $N \in \mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2505_02259.sigmoid`, `Papers.arxiv_2505_02259.smoothEncodingFun`,
  `Papers.arxiv_2505_02259.smoothIntegralMap`: logistic transition weight $\sigma_s(x)$,
  infinite smooth counter function, and smooth integral map.
- `Papers.arxiv_2505_02259.multiEncodingFun`, `Papers.arxiv_2505_02259.multiIntegralMap`:
  multivariate Gaussian encoding on `EuclideanSpace ℝ (Fin d)` and its exact integral identity.

## Source correspondence

Source file: `smooth_integer_encoding.tex` (`arXiv:2505.02259`):

- Section 2.3 (Definition 2.1, `lines 115–121, 149–152`) and Sections 3.1, 3.3 (`lines 176–179,
  218`):
  `coeff`, `partialSum`, `gaussianBump`, `encodingFun`, `integralMap`.
- Section 4.1 Gaussian integral evaluation (`lines 249–256`; see also Sections 4.3, 5, and 7.3):
  `gaussianBump_integral`, `contDiff_encodingFun`, `integrable_encodingFun`,
  `integralMap_eq_mul_partialSum`.
- Sections 8.1–8.2 (`lines 571–591`): `contEncodingFun`, `contIntegralMap`, `contIntegralMap_eq`.
- Section 8.5 and Appendix D (`lines 681–686, 1149–1163`): `sigmoid`, `smoothEncodingFun`,
  `smoothIntegralMap`.
- Section 10.2 (`lines 899–909`): `multiEncodingFun`, `multiIntegralMap`,
  `multiIntegralMap_eq_mul_sum`.

## Notes

Section 4.1 (`lines 253–256`) and Section 10.2 (`lines 907–909`) present
$I(N) = \delta\sqrt{2\pi}\sum_{n=1}^N a_n$ and its multidimensional analogue as small-$\delta$
approximations, whereas linearity of the Lebesgue integral yields exact equality for every
$\delta > 0$.
-/

public section

namespace Papers.arxiv_2505_02259

open MeasureTheory Filter

open scoped ContDiff

/-- Coefficient sequence `a_n = ((1 / 2) ^ n + (-1) ^ n) / n` for `n ≥ 1`, guarded to `0` at
`n = 0`. -/
noncomputable def coeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((1 / 2 : ℝ) ^ n + (-1 : ℝ) ^ n) / (n : ℝ)

lemma coeff_def (n : ℕ) :
    coeff n = if n = 0 then 0 else ((1 / 2 : ℝ) ^ n + (-1 : ℝ) ^ n) / (n : ℝ) := by
  rfl

@[simp]
lemma coeff_zero : coeff 0 = 0 := by simp [coeff_def]

@[simp]
lemma coeff_succ (n : ℕ) :
    coeff (n + 1) = ((1 / 2 : ℝ) ^ (n + 1) + (-1 : ℝ) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
  simp [coeff_def]

lemma coeff_eq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    coeff n = ((1 / 2 : ℝ) ^ n + (-1 : ℝ) ^ n) / (n : ℝ) := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [coeff_def, hne]

/-- Partial sum `S(N) = ∑_{n=1}^N a_n`. -/
noncomputable def partialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, coeff n

lemma partialSum_def (N : ℕ) : partialSum N = ∑ n ∈ Finset.Icc 1 N, coeff n := by rfl

@[simp]
lemma partialSum_zero : partialSum 0 = 0 := by simp [partialSum_def]

@[simp]
lemma partialSum_succ (N : ℕ) : partialSum (N + 1) = partialSum N + coeff (N + 1) := by
  rw [partialSum_def, partialSum_def, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.sum_insert (by simp), add_comm]

/-- Localized Gaussian bump `exp (-((t - c) ^ 2 / (2 * δ ^ 2)))` centered at `c` with width
parameter `δ`. -/
noncomputable def gaussianBump (δ c t : ℝ) : ℝ :=
  Real.exp (-((t - c) ^ 2 / (2 * δ ^ 2)))

lemma gaussianBump_def (δ c t : ℝ) :
    gaussianBump δ c t = Real.exp (-((t - c) ^ 2 / (2 * δ ^ 2))) := by
  rfl

lemma gaussianBump_pos (δ c t : ℝ) : 0 < gaussianBump δ c t := by
  rw [gaussianBump_def]
  exact Real.exp_pos _

lemma gaussianBump_le_one (δ c t : ℝ) : gaussianBump δ c t ≤ 1 := by
  rw [gaussianBump_def, Real.exp_le_one_iff]
  refine neg_nonpos.mpr ?_
  positivity

/-- Smooth discrete encoding function `f_N(t) = ∑_{n=1}^N a_n * exp (-((t - n)^2 / (2 * δ^2)))`. -/
noncomputable def encodingFun (δ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, coeff n * gaussianBump δ (n : ℝ) t

lemma encodingFun_def (δ : ℝ) (N : ℕ) (t : ℝ) :
    encodingFun δ N t = ∑ n ∈ Finset.Icc 1 N, coeff n * gaussianBump δ (n : ℝ) t := by
  rfl

@[simp]
lemma encodingFun_zero (δ t : ℝ) : encodingFun δ 0 t = 0 := by
  simp [encodingFun_def]

@[simp]
lemma encodingFun_succ (δ : ℝ) (N : ℕ) (t : ℝ) :
    encodingFun δ (N + 1) t =
      encodingFun δ N t + coeff (N + 1) * gaussianBump δ ((N + 1 : ℕ) : ℝ) t := by
  rw [encodingFun_def, encodingFun_def,
    ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ N + 1),
    Finset.sum_insert (by simp), add_comm]

/-- Discrete integral map `I(N) = ∫_{-∞}^{∞} f_N(t) dt`. -/
noncomputable def integralMap (δ : ℝ) (N : ℕ) : ℝ :=
  ∫ t : ℝ, encodingFun δ N t

lemma integralMap_def (δ : ℝ) (N : ℕ) : integralMap δ N = ∫ t : ℝ, encodingFun δ N t := by
  rfl

@[simp]
lemma integralMap_zero (δ : ℝ) : integralMap δ 0 = 0 := by
  simp [integralMap_def]

/-- Continuous extension of the encoding function for real `N ≥ 0` via piecewise-linear
interpolation between `⌊N⌋₊` and `⌊N⌋₊ + 1`. -/
noncomputable def contEncodingFun (δ N t : ℝ) : ℝ :=
  encodingFun δ ⌊N⌋₊ t +
    (N - (⌊N⌋₊ : ℝ)) * coeff (⌊N⌋₊ + 1) * gaussianBump δ ((⌊N⌋₊ + 1 : ℕ) : ℝ) t

lemma contEncodingFun_def (δ N t : ℝ) :
    contEncodingFun δ N t =
      encodingFun δ ⌊N⌋₊ t +
        (N - (⌊N⌋₊ : ℝ)) * coeff (⌊N⌋₊ + 1) * gaussianBump δ ((⌊N⌋₊ + 1 : ℕ) : ℝ) t := by
  rfl

@[simp]
lemma contEncodingFun_nat (δ : ℝ) (k : ℕ) (t : ℝ) :
    contEncodingFun δ (k : ℝ) t = encodingFun δ k t := by
  simp [contEncodingFun_def, Nat.floor_natCast]

lemma contEncodingFun_of_mem_Ico {δ : ℝ} {k : ℕ} {N : ℝ}
    (hN : N ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)) (t : ℝ) :
    contEncodingFun δ N t =
      encodingFun δ k t +
        (N - (k : ℝ)) * coeff (k + 1) * gaussianBump δ ((k + 1 : ℕ) : ℝ) t := by
  have hk : ⌊N⌋₊ = k := Nat.floor_eq_on_Ico k N hN
  rw [contEncodingFun_def, hk]

/-- Continuous extension of the integral map `I(N) = ∫_{-∞}^{∞} f_N(t) dt` for `N ∈ ℝ`. -/
noncomputable def contIntegralMap (δ N : ℝ) : ℝ :=
  ∫ t : ℝ, contEncodingFun δ N t

lemma contIntegralMap_def (δ N : ℝ) :
    contIntegralMap δ N = ∫ t : ℝ, contEncodingFun δ N t := by
  rfl

@[simp]
lemma contIntegralMap_nat (δ : ℝ) (k : ℕ) : contIntegralMap δ (k : ℝ) = integralMap δ k := by
  simp [contIntegralMap_def, integralMap_def]

/-- Logistic sigmoid transition weight `σ_s(x) = (1 + exp (s * x))⁻¹`. -/
noncomputable def sigmoid (s x : ℝ) : ℝ :=
  (1 + Real.exp (s * x))⁻¹

lemma sigmoid_def (s x : ℝ) : sigmoid s x = (1 + Real.exp (s * x))⁻¹ := by rfl

/-- Fully smooth infinite-series counter function weighted by `sigmoid s (n - N)`. -/
noncomputable def smoothEncodingFun (s δ N t : ℝ) : ℝ :=
  ∑' n : ℕ, sigmoid s ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t

lemma smoothEncodingFun_def (s δ N t : ℝ) :
    smoothEncodingFun s δ N t =
      ∑' n : ℕ,
        sigmoid s ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t := by
  rfl

/-- Fully smooth integral map `I_smooth(N) = ∫_{-∞}^{∞} f_N^smooth(t) dt`. -/
noncomputable def smoothIntegralMap (s δ N : ℝ) : ℝ :=
  ∫ t : ℝ, smoothEncodingFun s δ N t

lemma smoothIntegralMap_def (s δ N : ℝ) :
    smoothIntegralMap s δ N = ∫ t : ℝ, smoothEncodingFun s δ N t := by
  rfl

/-- Separable multivariate encoding function on `EuclideanSpace ℝ (Fin d)` over a finite multi-index
box `∏ i, Icc 1 (N i)`. -/
noncomputable def multiEncodingFun {d : ℕ} (δ : ℝ) (N : Fin d → ℕ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n ∈ Finset.univ.pi (fun i ↦ Finset.Icc 1 (N i)),
    (∏ i : Fin d, coeff (n i (Finset.mem_univ i))) *
      Real.exp (-((‖t - WithLp.toLp 2 (fun i ↦ (n i (Finset.mem_univ i) : ℝ))‖ ^ 2) /
        (2 * δ ^ 2)))

lemma multiEncodingFun_def {d : ℕ} (δ : ℝ) (N : Fin d → ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    multiEncodingFun δ N t =
      ∑ n ∈ Finset.univ.pi (fun i ↦ Finset.Icc 1 (N i)),
        (∏ i : Fin d, coeff (n i (Finset.mem_univ i))) *
          Real.exp (-((‖t - WithLp.toLp 2 (fun i ↦ (n i (Finset.mem_univ i) : ℝ))‖ ^ 2) /
            (2 * δ ^ 2))) := by
  rfl

/-- Multivariate integral map `I(N_1, ..., N_d) = ∫_{ℝ^d} f(t) dt`. -/
noncomputable def multiIntegralMap {d : ℕ} (δ : ℝ) (N : Fin d → ℕ) : ℝ :=
  ∫ t : EuclideanSpace ℝ (Fin d), multiEncodingFun δ N t

lemma multiIntegralMap_def {d : ℕ} (δ : ℝ) (N : Fin d → ℕ) :
    multiIntegralMap δ N = ∫ t : EuclideanSpace ℝ (Fin d), multiEncodingFun δ N t := by
  rfl

/-- Each Gaussian bump is infinitely differentiable (`C^∞`) in `t`. -/
theorem contDiff_gaussianBump (δ c : ℝ) : ContDiff ℝ ∞ (gaussianBump δ c) := by
  have hfn : gaussianBump δ c = fun t : ℝ ↦ Real.exp (-((t - c) ^ 2 / (2 * δ ^ 2))) := by
    ext t
    rw [gaussianBump_def]
  rw [hfn]
  refine Real.contDiff_exp.comp ?_
  refine ContDiff.neg ?_
  refine ContDiff.div_const ?_ (2 * δ ^ 2)
  exact ((contDiff_id.sub contDiff_const).pow 2)

/-- For every `δ` and `N : ℕ`, the encoding function `t ↦ encodingFun δ N t` is `C^∞`. -/
theorem contDiff_encodingFun (δ : ℝ) (N : ℕ) : ContDiff ℝ ∞ (encodingFun δ N) := by
  have hfn :
      encodingFun δ N =
        fun t ↦ ∑ n ∈ Finset.Icc 1 N, coeff n * gaussianBump δ (n : ℝ) t := by
    ext t
    rw [encodingFun_def]
  rw [hfn]
  refine ContDiff.sum (fun n _ ↦ ?_)
  exact contDiff_const.mul (contDiff_gaussianBump δ (n : ℝ))

/-- Each Gaussian bump is Lebesgue integrable on `ℝ` for `0 < δ`. -/
theorem integrable_gaussianBump {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Integrable (gaussianBump δ c) := by
  have hb : (0 : ℝ) < (2 * δ ^ 2)⁻¹ := by positivity
  have hbase : Integrable (fun t : ℝ ↦ Real.exp (-(2 * δ ^ 2)⁻¹ * t ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hshift := hbase.comp_sub_right c
  refine hshift.congr (Filter.Eventually.of_forall (fun t ↦ ?_))
  have harg : -((t - c) ^ 2 / (2 * δ ^ 2)) = -(2 * δ ^ 2)⁻¹ * (t - c) ^ 2 := by ring
  rw [gaussianBump_def, harg]

/-- Exact integral of a single Gaussian bump: `∫_{-∞}^∞ exp (-(t - c)^2 / (2δ^2)) dt = δ * √(2π)`
for `0 < δ`. -/
theorem gaussianBump_integral {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ∫ t : ℝ, gaussianBump δ c t = δ * √(2 * Real.pi) := by
  have hrewrite :
      (fun t : ℝ ↦ gaussianBump δ c t) =
        fun t : ℝ ↦ Real.exp (-(2 * δ ^ 2)⁻¹ * (t - c) ^ 2) := by
    ext t
    rw [gaussianBump_def]
    congr 1
    ring
  rw [hrewrite, MeasureTheory.integral_sub_right_eq_self
    (fun t : ℝ ↦ Real.exp (-(2 * δ ^ 2)⁻¹ * t ^ 2)) c, integral_gaussian]
  rw [div_inv_eq_mul, mul_comm Real.pi (2 * δ ^ 2), show 2 * δ ^ 2 * Real.pi =
    (2 * Real.pi) * δ ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le, mul_comm]

/-- For every `0 < δ` and `N : ℕ`, `encodingFun δ N` is Lebesgue integrable on `ℝ`. -/
theorem integrable_encodingFun {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    Integrable (encodingFun δ N) := by
  have hfn :
      encodingFun δ N =
        fun t ↦ ∑ n ∈ Finset.Icc 1 N, coeff n * gaussianBump δ (n : ℝ) t := by
    ext t
    rw [encodingFun_def]
  rw [hfn]
  refine MeasureTheory.integrable_finsetSum (Finset.Icc 1 N) (fun n _ ↦ ?_)
  exact (integrable_gaussianBump hδ (n : ℝ)).const_mul (coeff n)

/-- Exact evaluation of the discrete integral map `I(N) = δ * √(2π) * S(N)` for all `0 < δ`
and `N : ℕ`. -/
theorem integralMap_eq_mul_partialSum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    integralMap δ N = δ * √(2 * Real.pi) * partialSum N := by
  rw [integralMap_def]
  simp_rw [encodingFun_def]
  rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 N)
    (fun n _ ↦ (integrable_gaussianBump hδ (n : ℝ)).const_mul (coeff n))]
  simp_rw [MeasureTheory.integral_const_mul, gaussianBump_integral hδ]
  rw [← Finset.sum_mul, ← partialSum_def, mul_comm]

/-- For every `0 < δ` and `N : ℝ`, `contEncodingFun δ N` is Lebesgue integrable on `ℝ`. -/
theorem integrable_contEncodingFun {δ : ℝ} (hδ : 0 < δ) (N : ℝ) :
    Integrable (contEncodingFun δ N) := by
  have hfn :
      contEncodingFun δ N =
        (fun t ↦ encodingFun δ ⌊N⌋₊ t) +
          (fun t ↦
            ((N - (⌊N⌋₊ : ℝ)) * coeff (⌊N⌋₊ + 1)) *
              gaussianBump δ ((⌊N⌋₊ + 1 : ℕ) : ℝ) t) := by
    ext t
    rw [contEncodingFun_def, Pi.add_apply]
  rw [hfn]
  exact (integrable_encodingFun hδ ⌊N⌋₊).add
    ((integrable_gaussianBump hδ ((⌊N⌋₊ + 1 : ℕ) : ℝ)).const_mul _)

/-- Exact piecewise-linear formula for `contIntegralMap δ N` for all `0 < δ` and `N : ℝ`
(in particular for `N ≥ 0`). -/
theorem contIntegralMap_eq {δ : ℝ} (hδ : 0 < δ) (N : ℝ) :
    contIntegralMap δ N =
      δ * √(2 * Real.pi) * (partialSum ⌊N⌋₊ + (N - (⌊N⌋₊ : ℝ)) * coeff (⌊N⌋₊ + 1)) := by
  rw [contIntegralMap_def]
  have hfn :
      (fun t : ℝ ↦ contEncodingFun δ N t) =
        (fun t : ℝ ↦ encodingFun δ ⌊N⌋₊ t +
          ((N - (⌊N⌋₊ : ℝ)) * coeff (⌊N⌋₊ + 1)) *
            gaussianBump δ ((⌊N⌋₊ + 1 : ℕ) : ℝ) t) := by
    ext t
    rw [contEncodingFun_def]
  rw [hfn, MeasureTheory.integral_add (integrable_encodingFun hδ ⌊N⌋₊)
    ((integrable_gaussianBump hδ ((⌊N⌋₊ + 1 : ℕ) : ℝ)).const_mul _)]
  rw [MeasureTheory.integral_const_mul, gaussianBump_integral hδ]
  change integralMap δ ⌊N⌋₊ +
    (N - (⌊N⌋₊ : ℝ)) * coeff (⌊N⌋₊ + 1) * (δ * √(2 * Real.pi)) =
      δ * √(2 * Real.pi) * (partialSum ⌊N⌋₊ + (N - (⌊N⌋₊ : ℝ)) * coeff (⌊N⌋₊ + 1))
  rw [integralMap_eq_mul_partialSum hδ]
  ring

/-- Auxiliary: integral of a separable multidimensional Gaussian bump centered at `c` on
`EuclideanSpace ℝ (Fin d)` equals `(δ * √(2π)) ^ d` for `0 < δ`. -/
private lemma integral_multiGaussianBump {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (c : Fin d → ℝ) :
    (∫ t : EuclideanSpace ℝ (Fin d),
      Real.exp (-(‖t - WithLp.toLp 2 c‖ ^ 2 / (2 * δ ^ 2)))) =
      (δ * √(2 * Real.pi)) ^ d := by
  have hcomp :
      (∫ t : EuclideanSpace ℝ (Fin d),
        Real.exp (-(‖t - WithLp.toLp 2 c‖ ^ 2 / (2 * δ ^ 2)))) =
      ∫ v : Fin d → ℝ, ∏ i : Fin d, gaussianBump δ (c i) (v i) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    congr 1
    ext v
    have hnorm : ‖WithLp.toLp 2 v - WithLp.toLp 2 c‖ ^ 2 = ∑ i : Fin d, (v i - c i) ^ 2 := by
      have hsub : WithLp.toLp 2 v - WithLp.toLp 2 c = WithLp.toLp 2 (fun i ↦ v i - c i) := rfl
      rw [hsub, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    simp_rw [gaussianBump_def]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [hcomp, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i (x : ℝ) ↦ gaussianBump δ (c i) x)]
  simp_rw [gaussianBump_integral hδ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact evaluation of the separable multivariate integral map on `EuclideanSpace ℝ (Fin d)` for
`0 < δ`: `I(N_1, ..., N_d) = (2π)^{d/2} δ^d ∑_{n ≤ N} ∏_i a_{n_i}`. -/
theorem multiIntegralMap_eq_mul_sum {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (N : Fin d → ℕ) :
    multiIntegralMap δ N =
      (δ * √(2 * Real.pi)) ^ d *
        ∑ n ∈ Finset.univ.pi (fun i ↦ Finset.Icc 1 (N i)),
          ∏ i : Fin d, coeff (n i (Finset.mem_univ i)) := by
  rw [multiIntegralMap_def]
  have hint :
      ∀ n ∈ Finset.univ.pi (fun i ↦ Finset.Icc 1 (N i)),
        Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
          (∏ i : Fin d, coeff (n i (Finset.mem_univ i))) *
            Real.exp (-((‖t - WithLp.toLp 2 (fun i ↦ (n i (Finset.mem_univ i) : ℝ))‖ ^ 2) /
              (2 * δ ^ 2)))) := by
    intro n _
    refine Integrable.const_mul ?_ _
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    refine (MeasureTheory.Integrable.fintype_prod
      (fun i ↦ integrable_gaussianBump hδ (n i (Finset.mem_univ i) : ℝ))).congr
      (Filter.Eventually.of_forall (fun v ↦ ?_))
    have hnorm :
        ‖WithLp.toLp 2 v - WithLp.toLp 2 (fun i ↦ (n i (Finset.mem_univ i) : ℝ))‖ ^ 2 =
          ∑ i : Fin d, (v i - (n i (Finset.mem_univ i) : ℝ)) ^ 2 := by
      have hsub :
          WithLp.toLp 2 v - WithLp.toLp 2 (fun i ↦ (n i (Finset.mem_univ i) : ℝ)) =
            WithLp.toLp 2 (fun i ↦ v i - (n i (Finset.mem_univ i) : ℝ)) := rfl
      rw [hsub, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    change ∏ i : Fin d, gaussianBump δ (n i (Finset.mem_univ i)) (v i) =
      Real.exp (-((‖WithLp.toLp 2 v -
        WithLp.toLp 2 (fun i ↦ (n i (Finset.mem_univ i) : ℝ))‖ ^ 2) / (2 * δ ^ 2)))
    rw [hnorm]
    simp_rw [gaussianBump_def]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
  simp_rw [multiEncodingFun_def]
  rw [MeasureTheory.integral_finsetSum _ hint]
  simp_rw [MeasureTheory.integral_const_mul,
    integral_multiGaussianBump hδ, mul_comm _ ((δ * √(2 * Real.pi)) ^ d), ← Finset.mul_sum]

end Papers.arxiv_2505_02259
