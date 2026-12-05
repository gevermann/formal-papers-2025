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

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Triangular Fejér-Type Kernel and Cyclic Discrete Fourier Preliminaries on `ZMod N`

Formalizes Section 2 (circular convolution, discrete Fourier transform normalization, inversion,
Parseval identity, convolution theorem, and mean-zero characterization on
$\ell^2(\mathbb{Z}/N\mathbb{Z})$) and Section 3 (definition, support, symmetry, unit mass, exact
and asymptotic squared $L^2$ norm formulas, and upper $L^2$ norm bounds for the triangular
Fejér-type kernel $F_r$) of Justin Grieshop, *Explicit constants for Fejér-type smoothing on
finite cyclic groups* (`arXiv:2512.03085v1`).

## Main declarations

* `toL2`, `realToL2`: canonical embeddings of functions `ZMod N → ℂ` and `ZMod N → ℝ` into
  `EuclideanSpace ℂ (ZMod N)`.
* `inner_toL2_eq_sum`, `norm_toL2_sq_eq_sum`, `norm_toL2_eq_sqrt_sum`: Hilbert space inner
  product and $\ell^2$ norm formulas on `EuclideanSpace ℂ (ZMod N)`.
* `cyclicConv_eq_sum_sub`, `dft_eq_sum_exp`, `invDFT_eq_sum_exp`, `dft_inversion`,
  `parseval_norm_sq`, `dft_cyclicConv_eq`, `cyclicMean`, `IsMeanZero`, `isMeanZero_iff_dft_zero`:
  Section 2 DFT and circular convolution identities on `ZMod N`.
* `fejerKernel`, `fejerKernelC`, `fejerKernelL2`: triangular Fejér-type smoothing kernel $F_r$
  on `ZMod N` for $1 \le r \le \lfloor N/2 \rfloor$.
* `fejerKernel_nonneg`, `fejerKernel_eq_of_lt`, `fejerKernel_eq_zero_of_le`, `fejerKernel_neg`,
  `sum_fejerKernel`: nonnegativity, piecewise triangular shape, support, even symmetry, and
  unit mass of $F_r$.
* `sum_fejerKernel_sq_eq_sum`, `sum_fejerKernel_sq_eq`, `sum_fejerKernel_sq_le`,
  `norm_fejerKernelL2_sq_eq_sum`, `norm_fejerKernelL2_sq`, `norm_fejerKernelL2_sq_eq_dominant`,
  `norm_fejerKernelL2_sq_le`, `norm_fejerKernelL2_le`: exact formulas, asymptotic decomposition,
  and $\sqrt{5/(3r)}$ upper bound for $\|F_r\|_2$.

## Source correspondence

* `main3.tex` (`arXiv:2512.03085v1`):
  - Section 2 (`main3.tex:51-92`): `toL2`, `realToL2`, `inner_toL2_eq_sum`,
    `norm_toL2_sq_eq_sum`, `norm_toL2_eq_sqrt_sum`, `cyclicConv_eq_sum_sub`, `dft_eq_sum_exp`,
    `invDFT_eq_sum_exp`, `dft_inversion` (`main3.tex:72-75`), `parseval_norm_sq`,
    `dft_cyclicConv_eq` (`main3.tex:82-85`), `cyclicMean`, `IsMeanZero`,
    `isMeanZero_iff_dft_zero`.
  - `\label{eq:Fejer-def}` (`main3.tex:97-107`): `fejerKernel`, `fejerKernelC`, `fejerKernelL2`,
    `fejerKernel_nonneg`, `fejerKernel_eq_of_lt`.
  - `\label{lem:Fejer-basic}` (`main3.tex:111-118`): `fejerKernel_eq_zero_of_le`, `fejerKernel_neg`,
    `sum_fejerKernel`.
  - `\label{lem:Fejer-L2}` (`main3.tex:144-158`): `sum_fejerKernel_sq_eq_sum`,
    `sum_fejerKernel_sq_eq`, `sum_fejerKernel_sq_le`, `norm_fejerKernelL2_sq_eq_sum`,
    `norm_fejerKernelL2_sq`, `norm_fejerKernelL2_sq_le`, `norm_fejerKernelL2_le`.
  - Remark 3.4 (`main3.tex:190-192`): `norm_fejerKernelL2_sq_eq_dominant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03085

open scoped BigOperators InnerProductSpace ZMod

/-! ### Section 2: `ℓ²(ℤ/Nℤ)`, Circular Convolution, and DFT Identities -/

section DiscreteFourier

/-- Canonical embedding of a complex-valued function `f : ZMod N → ℂ` into the Hilbert space
`EuclideanSpace ℂ (ZMod N)`. -/
noncomputable def toL2 {N : ℕ} (f : ZMod N → ℂ) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 f

/-- Definitional formula for `toL2`. -/
theorem toL2_def {N : ℕ} (f : ZMod N → ℂ) :
    toL2 f = WithLp.toLp 2 f := by rfl

/-- Pointwise evaluation of `toL2`. -/
@[simp, grind =]
theorem toL2_apply {N : ℕ} (f : ZMod N → ℂ) (n : ZMod N) :
    toL2 f n = f n := by rfl

/-- Canonical embedding of a real-valued function `f : ZMod N → ℝ` into
`EuclideanSpace ℂ (ZMod N)`. -/
noncomputable def realToL2 {N : ℕ} (f : ZMod N → ℝ) : EuclideanSpace ℂ (ZMod N) :=
  toL2 (fun n ↦ (f n : ℂ))

/-- Definitional formula for `realToL2`. -/
theorem realToL2_def {N : ℕ} (f : ZMod N → ℝ) :
    realToL2 f = toL2 (fun n ↦ (f n : ℂ)) := by rfl

/-- Pointwise evaluation of `realToL2`. -/
@[simp, grind =]
theorem realToL2_apply {N : ℕ} (f : ZMod N → ℝ) (n : ZMod N) :
    realToL2 f n = (f n : ℂ) := by rfl

variable {N : ℕ} [NeZero N]

/-- Inner product formula on `EuclideanSpace ℂ (ZMod N)` (with Mathlib's conjugate-linear first
argument, so the paper's $\sum_{n \in \mathbb{Z}/N\mathbb{Z}} f(n) \overline{g(n)}$ corresponds
to `⟪toL2 g, toL2 f⟫_ℂ`):
$\langle g, f \rangle = \sum_{n \in \mathbb{Z}/N\mathbb{Z}} f(n) \overline{g(n)}$. -/
theorem inner_toL2_eq_sum (f g : ZMod N → ℂ) :
    ⟪toL2 g, toL2 f⟫_ℂ = ∑ n : ZMod N, f n * star (g n) := by
  simp [PiLp.inner_apply]

/-- Squared $\ell^2$ norm formula on `EuclideanSpace ℂ (ZMod N)`:
$\|f\|_2^2 = \sum_{n \in \mathbb{Z}/N\mathbb{Z}} \|f(n)\|^2$. -/
theorem norm_toL2_sq_eq_sum (f : ZMod N → ℂ) :
    ‖toL2 f‖ ^ 2 = ∑ n : ZMod N, ‖f n‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rfl

/-- $\ell^2$ norm formula on `EuclideanSpace ℂ (ZMod N)`:
$\|f\|_2 = \left(\sum_{n \in \mathbb{Z}/N\mathbb{Z}} \|f(n)\|^2\right)^{1/2}$. -/
theorem norm_toL2_eq_sqrt_sum (f : ZMod N → ℂ) :
    ‖toL2 f‖ = Real.sqrt (∑ n : ZMod N, ‖f n‖ ^ 2) :=
  EuclideanSpace.norm_eq (toL2 f)

/-- Squared $\ell^2$ norm formula for a real-valued function embedded in
`EuclideanSpace ℂ (ZMod N)`. -/
theorem norm_realToL2_sq_eq_sum (f : ZMod N → ℝ) :
    ‖realToL2 f‖ ^ 2 = ∑ n : ZMod N, f n ^ 2 := by
  rw [realToL2_def, norm_toL2_sq_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Circular convolution formula
$(f * g)(n) = \sum_{m \in \mathbb{Z}/N\mathbb{Z}} f(n - m) g(m)$. -/
theorem cyclicConv_eq_sum_sub (f g : ZMod N → ℂ) (n : ZMod N) :
    ZMod.cyclicConv f g n = ∑ m : ZMod N, f (n - m) * g m := by
  rw [ZMod.cyclicConv_comm, ZMod.cyclicConv_apply]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Explicit exponential sum formula for the discrete Fourier transform on `ZMod N`:
$\widehat{f}(k) = \sum_{n \in \mathbb{Z}/N\mathbb{Z}} f(n) e^{-2\pi i k n / N}$. -/
theorem dft_eq_sum_exp (f : ZMod N → ℂ) (k : ZMod N) :
    𝓕 f k = ∑ n : ZMod N, f n *
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) := by
  rw [ZMod.dft_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  have hcast : (-(n * k) : ZMod N) = (((-((n.val * k.val : ℕ) : ℤ)) : ℤ) : ZMod N) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Explicit exponential sum formula for the inverse discrete Fourier transform on `ZMod N`:
$f(n) = \frac{1}{N} \sum_{k \in \mathbb{Z}/N\mathbb{Z}} \widehat{f}(k) e^{2\pi i k n / N}$. -/
theorem invDFT_eq_sum_exp (F : ZMod N → ℂ) (n : ZMod N) :
    𝓕⁻ F n = (N : ℂ)⁻¹ * ∑ k : ZMod N, F k *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) := by
  rw [ZMod.invDFT_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  have hcast : (k * n : ZMod N) = (((k.val * n.val : ℕ) : ℤ) : ZMod N) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Discrete Fourier inversion formula on `ZMod N`:
$f(n) = \frac{1}{N} \sum_{k \in \mathbb{Z}/N\mathbb{Z}} \widehat{f}(k) e^{2\pi i k n / N}$. -/
theorem dft_inversion (f : ZMod N → ℂ) (n : ZMod N) :
    f n = (N : ℂ)⁻¹ * ∑ k : ZMod N, 𝓕 f k *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) := by
  rw [← invDFT_eq_sum_exp (𝓕 f) n]
  exact (congrFun (ZMod.dft.symm_apply_apply f) n).symm

/-- Parseval's identity on `ZMod N`:
$\sum_{n \in \mathbb{Z}/N\mathbb{Z}} \|f(n)\|^2 =
\frac{1}{N} \sum_{k \in \mathbb{Z}/N\mathbb{Z}} \|\widehat{f}(k)\|^2$. -/
theorem parseval_norm_sq (f : ZMod N → ℂ) :
    ∑ n : ZMod N, ‖f n‖ ^ 2 = (N : ℝ)⁻¹ * ∑ k : ZMod N, ‖𝓕 f k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [ZMod.sum_norm_dft_sq_eq, inv_mul_cancel_left₀ hN]

/-- Convolution corresponds to pointwise multiplication of discrete Fourier transforms:
$\widehat{f * g}(k) = \widehat{f}(k) \widehat{g}(k)$. -/
theorem dft_cyclicConv_eq (f g : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (ZMod.cyclicConv f g) k = 𝓕 f k * 𝓕 g k :=
  ZMod.dft_cyclicConv_apply f g k

/-- Normalized average $\mathbb{E}_{n \in \mathbb{Z}/N\mathbb{Z}} f(n) :=
\frac{1}{N} \sum_{n \in \mathbb{Z}/N\mathbb{Z}} f(n)$. -/
noncomputable def cyclicMean (f : ZMod N → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n : ZMod N, f n

/-- Definitional formula for `cyclicMean`. -/
theorem cyclicMean_def (f : ZMod N → ℂ) :
    cyclicMean f = (N : ℂ)⁻¹ * ∑ n : ZMod N, f n := by rfl

/-- Evaluation formula for `cyclicMean`. -/
@[simp, grind =]
theorem cyclicMean_apply (f : ZMod N → ℂ) :
    cyclicMean f = (N : ℂ)⁻¹ * ∑ n : ZMod N, f n := by rfl

/-- Predicate asserting that `f : ZMod N → ℂ` has mean zero on `ZMod N`. -/
def IsMeanZero (f : ZMod N → ℂ) : Prop :=
  cyclicMean f = 0

/-- Definitional unfolding of `IsMeanZero`. -/
theorem isMeanZero_def (f : ZMod N → ℂ) :
    IsMeanZero f = (cyclicMean f = 0) := by rfl

/-- A function `f : ZMod N → ℂ` has mean zero if and only if its zeroth Fourier coefficient
$\widehat{f}(0)$ vanishes. -/
@[simp, grind =]
theorem isMeanZero_iff_dft_zero (f : ZMod N → ℂ) :
    IsMeanZero f ↔ 𝓕 f 0 = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [isMeanZero_def, cyclicMean_apply, ZMod.dft_apply_zero, mul_eq_zero, inv_eq_zero]
  simp [hN]

end DiscreteFourier

/-! ### Section 3: The Triangular Fejér-Type Kernel on `ZMod N` -/

section TriangularKernel

/-- The triangular Fejér-type smoothing kernel $F_r : \mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$
defined by $F_r(n) = \frac{1}{r} \max(0, 1 - |n|/r)$, where $|n| = |n.\mathrm{valMinAbs}|$ is the
least absolute value representative of $n$ modulo $N$. -/
noncomputable def fejerKernel (N r : ℕ) (n : ZMod N) : ℝ :=
  (r : ℝ)⁻¹ * max 0 (1 - (n.valMinAbs.natAbs : ℝ) / (r : ℝ))

/-- Definitional formula for `fejerKernel`. -/
theorem fejerKernel_def (N r : ℕ) (n : ZMod N) :
    fejerKernel N r n = (r : ℝ)⁻¹ * max 0 (1 - (n.valMinAbs.natAbs : ℝ) / (r : ℝ)) := by rfl

/-- Pointwise evaluation of `fejerKernel`. -/
@[simp, grind =]
theorem fejerKernel_apply (N r : ℕ) (n : ZMod N) :
    fejerKernel N r n = (r : ℝ)⁻¹ * max 0 (1 - (n.valMinAbs.natAbs : ℝ) / (r : ℝ)) := by rfl

/-- Complex-valued view of the triangular Fejér-type kernel $F_r$. -/
noncomputable def fejerKernelC (N r : ℕ) (n : ZMod N) : ℂ :=
  (fejerKernel N r n : ℂ)

/-- Definitional formula for `fejerKernelC`. -/
theorem fejerKernelC_def (N r : ℕ) (n : ZMod N) :
    fejerKernelC N r n = (fejerKernel N r n : ℂ) := by rfl

/-- Pointwise evaluation of `fejerKernelC`. -/
@[simp, grind =]
theorem fejerKernelC_apply (N r : ℕ) (n : ZMod N) :
    fejerKernelC N r n = (fejerKernel N r n : ℂ) := by rfl

/-- The triangular Fejér-type kernel $F_r$ viewed as an element of
`EuclideanSpace ℂ (ZMod N)`. -/
noncomputable def fejerKernelL2 (N r : ℕ) : EuclideanSpace ℂ (ZMod N) :=
  realToL2 (fejerKernel N r)

/-- Definitional formula for `fejerKernelL2`. -/
theorem fejerKernelL2_def (N r : ℕ) :
    fejerKernelL2 N r = realToL2 (fejerKernel N r) := by rfl

/-- Pointwise evaluation of `fejerKernelL2`. -/
@[simp, grind =]
theorem fejerKernelL2_apply (N r : ℕ) (n : ZMod N) :
    fejerKernelL2 N r n = (fejerKernel N r n : ℂ) := by rfl

/-- Nonnegativity of the triangular Fejér-type kernel $F_r(n) \ge 0$. -/
theorem fejerKernel_nonneg (N r : ℕ) (n : ZMod N) :
    0 ≤ fejerKernel N r n := by
  rw [fejerKernel_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r)) (le_max_left 0 _)

/-- Triangular formula on the support $|n| \le r - 1$:
$F_r(n) = \frac{1}{r}(1 - |n|/r)$. -/
theorem fejerKernel_eq_of_lt {N r : ℕ} (hr : 1 ≤ r) {n : ZMod N}
    (hn : n.valMinAbs.natAbs < r) :
    fejerKernel N r n = (r : ℝ)⁻¹ * (1 - (n.valMinAbs.natAbs : ℝ) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hle : (n.valMinAbs.natAbs : ℝ) / (r : ℝ) ≤ 1 := by
    rw [div_le_one hrpos]
    exact Nat.cast_le.mpr hn.le
  rw [fejerKernel_apply, max_eq_right (sub_nonneg.mpr hle)]

/-- Support property of $F_r$: $F_r(n) = 0$ whenever $|n| \ge r$. -/
theorem fejerKernel_eq_zero_of_le {N r : ℕ} {n : ZMod N}
    (hn : r ≤ n.valMinAbs.natAbs) :
    fejerKernel N r n = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [fejerKernel_apply]
  · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hge : 1 ≤ (n.valMinAbs.natAbs : ℝ) / (r : ℝ) := by
      rw [one_le_div hrpos]
      exact Nat.cast_le.mpr hn
    rw [fejerKernel_apply, max_eq_left (sub_nonpos.mpr hge), mul_zero]

/-- Even symmetry of $F_r$: $F_r(-n) = F_r(n)$ for all $n \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem fejerKernel_neg (N r : ℕ) (n : ZMod N) :
    fejerKernel N r (-n) = fejerKernel N r n := by
  simp [fejerKernel_apply, ZMod.natAbs_valMinAbs_neg]

/-- Any integer `m` with `|m| < (N + 1) / 2` is the `ZMod.valMinAbs` representative of
`(m : ZMod N)`. -/
theorem valMinAbs_intCast_of_abs_lt_half {N : ℕ} [NeZero N] {m : ℤ}
    (hm : m.natAbs < (N + 1) / 2) :
    ((m : ZMod N)).valMinAbs = m := by
  refine (ZMod.valMinAbs_spec (m : ZMod N) m).2 ⟨rfl, ?_, ?_⟩
  · have : -(N : ℤ) < 2 * m := by omega
    linarith
  · have : 2 * m ≤ (N : ℤ) := by omega
    linarith

private lemma sum_fejerKernel_eq_sum_Icc {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r)
    (hr2 : r ≤ N / 2) (φ : ℝ → ℝ) (hφ0 : φ 0 = 0) :
    ∑ n : ZMod N, φ (fejerKernel N r n) =
      ∑ m ∈ Finset.Icc (-(r - 1 : ℤ)) (r - 1 : ℤ),
        φ ((r : ℝ)⁻¹ * (1 - (m.natAbs : ℝ) / (r : ℝ))) := by
  have hsub :
      ∑ n : ZMod N, φ (fejerKernel N r n) =
        ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ n.valMinAbs.natAbs < r),
          φ (fejerKernel N r n) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun n : ZMod N ↦ n.valMinAbs.natAbs < r)]
    have hzero :
        ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ ¬n.valMinAbs.natAbs < r),
          φ (fejerKernel N r n) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
      rw [fejerKernel_eq_zero_of_le hn, hφ0]
    rw [hzero, add_zero]
  rw [hsub]
  refine Finset.sum_nbij (fun n : ZMod N ↦ n.valMinAbs) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    rw [Finset.mem_Icc]
    omega
  · intro n₁ _ n₂ _ h
    exact ZMod.injective_valMinAbs h
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    have hmabs : m.natAbs < r := by omega
    have hmhalf : m.natAbs < (N + 1) / 2 := by omega
    refine ⟨(m : ZMod N), ?_, valMinAbs_intCast_of_abs_lt_half hmhalf⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      valMinAbs_intCast_of_abs_lt_half hmhalf]
    exact hmabs
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    rw [fejerKernel_eq_of_lt hr1 hn]

private lemma sum_Icc_two_mul_natAbs (k : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 0 (2 * k), g ((i : ℤ) - (k : ℤ)).natAbs =
      g 0 + 2 * ∑ j ∈ Finset.Icc 1 k, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hico : Finset.Icc 0 (2 * (k + 1)) = Finset.Ico 0 (2 * k + 3) := by
      ext x; simp [Nat.lt_succ_iff]; omega
    rw [hico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * k + 3)]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * k + 2)]
    have h0 : ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have htop : ((2 * k + 2 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h0, htop, show (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 by omega,
      show (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 by omega]
    have hmid :
        ∑ i ∈ Finset.Ico 1 (2 * k + 2), g ((i : ℤ) - ((k + 1 : ℕ) : ℤ)).natAbs =
          ∑ i ∈ Finset.Icc 0 (2 * k), g ((i : ℤ) - (k : ℤ)).natAbs := by
      have hico2 : Finset.Ico 1 (2 * k + 2) = (Finset.Icc 0 (2 * k)).image (· + 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
        constructor
        · intro hx
          exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩
          omega
      rw [hico2, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      push_cast
      ring
    rw [hmid, ih]
    ring

private lemma sum_Icc_symm_natAbs (k : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), g m.natAbs =
      g 0 + 2 * ∑ j ∈ Finset.Icc 1 k, g j := by
  have hshift :
      ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), g m.natAbs =
        ∑ i ∈ Finset.Icc 0 (2 * k), g ((i : ℤ) - (k : ℤ)).natAbs := by
    refine Finset.sum_nbij (fun m : ℤ ↦ (m + (k : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_Icc] at hi
      refine ⟨(i : ℤ) - (k : ℤ), ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      congr 2
      omega
  rw [hshift, sum_Icc_two_mul_natAbs]

private lemma sum_Icc_eq_sum_range_sub_zero (m : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 m, g j = ∑ j ∈ Finset.range (m + 1), g j - g 0 := by
  have h0 : ∑ j ∈ Finset.range (m + 1), g j = g 0 + ∑ j ∈ Finset.Icc 1 m, g j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m)]
    exact congrArg (g 0 + ·)
      (Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl)
  linarith

private lemma sum_range_natCast_real (r : ℕ) :
    ∑ j ∈ Finset.range r, (j : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_natCast_sq_real (r : ℕ) :
    ∑ j ∈ Finset.range r, (j : ℝ) ^ 2 =
      (r : ℝ) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_Icc_one_sub_div (r : ℕ) (hr1 : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 (r - 1), (1 - (j : ℝ) / (r : ℝ)) = ((r : ℝ) - 1) / 2 := by
  have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr1
  rw [sum_Icc_eq_sum_range_sub_zero, hr1_eq]
  simp only [Nat.cast_zero, zero_div, sub_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_range_natCast_real]
  field_simp [hrpos]
  ring

/-- Unit mass of the triangular Fejér-type kernel:
$\sum_{n \in \mathbb{Z}/N\mathbb{Z}} F_r(n) = 1$ for $1 \le r \le \lfloor N/2 \rfloor$
(so $N \ge 2$). -/
theorem sum_fejerKernel {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ∑ n : ZMod N, fejerKernel N r n = 1 := by
  have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := sum_fejerKernel_eq_sum_Icc hr1 hr2 id rfl
  simp only [id_eq] at h1
  rw [h1, show (r - 1 : ℤ) = ((r - 1 : ℕ) : ℤ) by omega]
  rw [sum_Icc_symm_natAbs (r - 1) (fun j ↦ (r : ℝ)⁻¹ * (1 - (j : ℝ) / (r : ℝ)))]
  simp only [Nat.cast_zero, zero_div, sub_zero, mul_one]
  rw [← Finset.mul_sum, sum_Icc_one_sub_div r hr1]
  field_simp [hrpos]
  ring

/-- Intermediate sum representation for the squared $\ell^2$ norm of $F_r$:
$\|F_r\|_2^2 = \frac{1}{r^2}\left(1 + 2\sum_{n=1}^{r-1} \left(1 - \frac{n}{r}\right)^2\right)$. -/
theorem sum_fejerKernel_sq_eq_sum {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ∑ n : ZMod N, fejerKernel N r n ^ 2 =
      (r : ℝ)⁻¹ ^ 2 * (1 + 2 * ∑ j ∈ Finset.Icc 1 (r - 1), (1 - (j : ℝ) / (r : ℝ)) ^ 2) := by
  rw [sum_fejerKernel_eq_sum_Icc hr1 hr2 (fun x ↦ x ^ 2) (by norm_num)]
  rw [show (r - 1 : ℤ) = ((r - 1 : ℕ) : ℤ) by omega]
  rw [sum_Icc_symm_natAbs (r - 1) (fun j ↦ ((r : ℝ)⁻¹ * (1 - (j : ℝ) / (r : ℝ))) ^ 2)]
  simp only [Nat.cast_zero, zero_div, sub_zero, mul_one, mul_pow, ← Finset.mul_sum]
  ring

/-- Exact closed-form formula for the squared $\ell^2$ norm of $F_r$:
$\|F_r\|_2^2 = \frac{1}{r^2} + \frac{(r - 1)(2r - 1)}{3r^3}$. -/
theorem sum_fejerKernel_sq_eq {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ∑ n : ZMod N, fejerKernel N r n ^ 2 =
      1 / (r : ℝ) ^ 2 + ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / (3 * (r : ℝ) ^ 3) := by
  have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr1
  have hsum_sq :
      ∑ j ∈ Finset.Icc 1 (r - 1), (1 - (j : ℝ) / (r : ℝ)) ^ 2 =
        ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / (6 * (r : ℝ)) := by
    rw [sum_Icc_eq_sum_range_sub_zero, hr1_eq]
    simp only [Nat.cast_zero, zero_div, sub_zero, one_pow]
    have hexp : ∀ j : ℕ,
        (1 - (j : ℝ) / (r : ℝ)) ^ 2 =
          1 - 2 * (r : ℝ)⁻¹ * (j : ℝ) + (r : ℝ)⁻¹ ^ 2 * (j : ℝ) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [sum_range_natCast_real, sum_range_natCast_sq_real]
    field_simp [hrpos]
    ring
  rw [sum_fejerKernel_sq_eq_sum hr1 hr2, hsum_sq]
  field_simp [hrpos]
  ring

/-- Explicit upper bound $\|F_r\|_2^2 \le \frac{5}{3r}$ for $1 \le r \le \lfloor N/2 \rfloor$
(so $N \ge 2$). -/
theorem sum_fejerKernel_sq_le {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ∑ n : ZMod N, fejerKernel N r n ^ 2 ≤ 5 / (3 * (r : ℝ)) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr1_real : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
  rw [sum_fejerKernel_sq_eq hr1 hr2]
  have hnum : ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
  have hdiv1 : ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / (3 * (r : ℝ) ^ 3) ≤
      2 * (r : ℝ) ^ 2 / (3 * (r : ℝ) ^ 3) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hdiv2 : 1 / (r : ℝ) ^ 2 ≤ 1 / (r : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hrpos]
    nlinarith
  have hsimp1 : 2 * (r : ℝ) ^ 2 / (3 * (r : ℝ) ^ 3) = 2 / (3 * (r : ℝ)) := by
    field_simp [hrpos.ne']
  have hsimp2 : 1 / (r : ℝ) + 2 / (3 * (r : ℝ)) = 5 / (3 * (r : ℝ)) := by ring
  linarith

/-- Intermediate sum representation for the squared $\ell^2$ norm of `fejerKernelL2 N r`:
$\|F_r\|_2^2 = \frac{1}{r^2}\left(1 + 2\sum_{n=1}^{r-1} \left(1 - \frac{n}{r}\right)^2\right)$. -/
theorem norm_fejerKernelL2_sq_eq_sum {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ‖fejerKernelL2 N r‖ ^ 2 =
      (r : ℝ)⁻¹ ^ 2 * (1 + 2 * ∑ j ∈ Finset.Icc 1 (r - 1), (1 - (j : ℝ) / (r : ℝ)) ^ 2) := by
  rw [fejerKernelL2_def, norm_realToL2_sq_eq_sum, sum_fejerKernel_sq_eq_sum hr1 hr2]

/-- Exact closed-form formula for the squared $\ell^2$ norm of `fejerKernelL2 N r`:
$\|F_r\|_2^2 = \frac{1}{r^2} + \frac{(r - 1)(2r - 1)}{3r^3}$. -/
theorem norm_fejerKernelL2_sq {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ‖fejerKernelL2 N r‖ ^ 2 =
      1 / (r : ℝ) ^ 2 + ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / (3 * (r : ℝ) ^ 3) := by
  rw [fejerKernelL2_def, norm_realToL2_sq_eq_sum, sum_fejerKernel_sq_eq hr1 hr2]

/-- Asymptotic decomposition of the squared $\ell^2$ norm of `fejerKernelL2 N r`:
$\|F_r\|_2^2 = \frac{2}{3r} + \frac{1}{3r^3}$. -/
theorem norm_fejerKernelL2_sq_eq_dominant {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ‖fejerKernelL2 N r‖ ^ 2 = 2 / (3 * (r : ℝ)) + 1 / (3 * (r : ℝ) ^ 3) := by
  have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_fejerKernelL2_sq hr1 hr2]
  field_simp [hrpos]
  ring

/-- Explicit squared $\ell^2$ norm upper bound $\|F_r\|_2^2 \le \frac{5}{3r}$ on
`EuclideanSpace ℂ (ZMod N)` for $1 \le r \le \lfloor N/2 \rfloor$ (so $N \ge 2$). -/
theorem norm_fejerKernelL2_sq_le {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ‖fejerKernelL2 N r‖ ^ 2 ≤ 5 / (3 * (r : ℝ)) := by
  rw [fejerKernelL2_def, norm_realToL2_sq_eq_sum]
  exact sum_fejerKernel_sq_le hr1 hr2

/-- Explicit $\ell^2$ norm upper bound $\|F_r\|_2 \le \sqrt{\frac{5}{3}}\, r^{-1/2}$ on
`EuclideanSpace ℂ (ZMod N)` for $1 \le r \le \lfloor N/2 \rfloor$ (so $N \ge 2$). -/
theorem norm_fejerKernelL2_le {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    ‖fejerKernelL2 N r‖ ≤ Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hle_sqrt : ‖fejerKernelL2 N r‖ ≤ Real.sqrt (5 / (3 * (r : ℝ))) :=
    Real.le_sqrt_of_sq_le (norm_fejerKernelL2_sq_le hr1 hr2)
  have hrpow : (r : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt r)⁻¹ := by
    rw [Real.rpow_neg hrpos.le, ← Real.sqrt_eq_rpow]
  have hsqrt_eq : Real.sqrt (5 / (3 * (r : ℝ))) = Real.sqrt (5 / 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hrpow, show 5 / (3 * (r : ℝ)) = (5 / 3) * (r : ℝ)⁻¹ by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_inv]
  rwa [hsqrt_eq] at hle_sqrt

end TriangularKernel

end Papers.arxiv_2512_03085
