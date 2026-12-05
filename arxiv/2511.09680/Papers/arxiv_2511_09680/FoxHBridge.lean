module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunyuan Shang, Ziyuan Shi, Mohamed-Slim
   Alouini, "SLIPT for Underwater IoT: System Modeling and Performance Analysis",
   arXiv:2511.09680, https://arxiv.org/abs/2511.09680. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bridge Between `Complex.foxH` and `Hypergeometric.foxHReal`

This module connects the Mellin--Barnes Fox $H$-function and Meijer $G$-function in
`PaperLib.Analysis.SpecialFunctions.FoxH.Basic` (`Complex.foxH`, `Complex.meijerG`, integrating
$z^s$ along $\mathrm{Re}(s) = c$) to the vertical-strip Fox $H$-function theory in
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH` (`Hypergeometric.foxHReal`,
`Hypergeometric.IsFoxHStrip`, `Hypergeometric.IsFoxHOpenStrip`, integrating $x^{-s}$ along
$\mathrm{Re}(s) = c$).

## Main declarations

* `Papers.«arxiv-2511.09680».mellinBarnesKernel_eq_foxHKernel`,
  `Papers.«arxiv-2511.09680».complexFoxH_eq_hypergeometricFoxH`,
  `Papers.«arxiv-2511.09680».complexFoxH_eq_hypergeometricFoxHReal`,
  `Papers.«arxiv-2511.09680».complexMeijerG_eq_hypergeometricFoxHReal`,
  `Papers.«arxiv-2511.09680».complexFoxH_im_eq_zero`, and
  `Papers.«arxiv-2511.09680».complexFoxH_re_ofReal`: kernel reflection, positive-half-line
  identifications, and reality for real parameter vectors.
* `Papers.«arxiv-2511.09680».IsComplexFoxHStrip` (`isComplexFoxHStrip_def`,
  `isComplexFoxHStrip_iff`) and `Papers.«arxiv-2511.09680».IsComplexFoxHOpenStrip`
  (`isComplexFoxHOpenStrip_def`, `isComplexFoxHOpenStrip_iff`,
  `IsComplexFoxHOpenStrip.isComplexFoxHStrip`): strip validity predicates and contour
  independence (`complexFoxH_contour_eq`).
* `Papers.«arxiv-2511.09680».continuousOn_complexFoxH`,
  `Papers.«arxiv-2511.09680».hasMellin_complexFoxH`,
  `Papers.«arxiv-2511.09680».mellin_complexFoxH`,
  `Papers.«arxiv-2511.09680».integral_Ioi_rpow_mul_complexFoxH`,
  `Papers.«arxiv-2511.09680».integral_Ioc_rpow_mul_complexFoxH`, and
  `Papers.«arxiv-2511.09680».integral_Ioi_exp_neg_mul_complexFoxH`: continuity, Mellin transform,
  power moments, incomplete Mellin integrals, and Laplace integrals for `Complex.foxH`.
* `Papers.«arxiv-2511.09680».hasMellin_log_one_add_complex`,
  `Papers.«arxiv-2511.09680».integral_Ioi_log_one_add_mul_complexFoxH`,
  `Papers.«arxiv-2511.09680».neg_gamma_mul_gamma_neg`, and
  `Papers.«arxiv-2511.09680».neg_gamma_mul_gamma_neg_div_scale`: logarithmic Mellin identity and
  Fubini--Gamma cancellation identities for ergodic capacity.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open Real Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Kernel and Value Identities on $(0, \infty)$ -/

section KernelAndReality

/-- Kernel reflection between `Complex.mellinBarnesKernel` and `Hypergeometric.foxHKernel`:
`Complex.mellinBarnesKernel p q m n a b s` equals `Hypergeometric.foxHKernel` evaluated at `-s`
with split real/complex parameter arrays. -/
theorem mellinBarnesKernel_eq_foxHKernel (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (s : ℂ) :
    Complex.mellinBarnesKernel p q m n a b s =
      Hypergeometric.foxHKernel m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-s) := by
  rw [Complex.mellinBarnesKernel_def, Hypergeometric.foxHKernel_def]
  refine congrArg₂ (· / ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_) <;>
    exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring

/-- Inverse kernel reflection: `Hypergeometric.foxHKernel` at `s` equals
`Complex.mellinBarnesKernel` at `-s`. -/
private lemma foxHKernel_eq_mellinBarnesKernel (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (s : ℂ) :
    Hypergeometric.foxHKernel m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) s =
      Complex.mellinBarnesKernel p q m n a b (-s) := by
  rw [mellinBarnesKernel_eq_foxHKernel, neg_neg]

/-- Identification of `Complex.foxH` at contour `c` with `Hypergeometric.foxH` at contour `-c`
on `ℂ`. -/
theorem complexFoxH_eq_hypergeometricFoxH (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ) (z : ℂ) :
    Complex.foxH p q m n a b c z =
      Hypergeometric.foxH m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c) z := by
  rw [Complex.foxH_def, Hypergeometric.foxH_def]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hs : (c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
      -(((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hs, mellinBarnesKernel_eq_foxHKernel, neg_neg]

/-- Identification of `Complex.foxH` on real arguments with `Hypergeometric.foxHReal` at
negated contour `-c`. -/
theorem complexFoxH_eq_hypergeometricFoxHReal (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c x : ℝ) :
    Complex.foxH p q m n a b c (x : ℂ) =
      Hypergeometric.foxHReal m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c) x :=
  complexFoxH_eq_hypergeometricFoxH p q m n a b c (x : ℂ)

/-- Specialization of `complexFoxH_eq_hypergeometricFoxHReal` to `Complex.meijerG`. -/
theorem complexMeijerG_eq_hypergeometricFoxHReal (p q m n : ℕ)
    (a : Fin p → ℂ) (b : Fin q → ℂ) (c x : ℝ) :
    Complex.meijerG p q m n a b c (x : ℂ) =
      Hypergeometric.foxHReal m n a (fun _ ↦ 1) b (fun _ ↦ 1) (-c) x := by
  rw [Complex.meijerG_def, complexFoxH_eq_hypergeometricFoxHReal]

private lemma conj_mellinBarnesKernel {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    (ha : ∀ i, (a i).1.im = 0) (hb : ∀ j, (b j).1.im = 0) (s : ℂ) :
    starRingEnd ℂ (Complex.mellinBarnesKernel p q m n a b s) =
      Complex.mellinBarnesKernel p q m n a b (starRingEnd ℂ s) := by
  have ha' : ∀ i, starRingEnd ℂ (a i).1 = (a i).1 :=
    fun i ↦ Complex.conj_eq_iff_im.2 (ha i)
  have hb' : ∀ j, starRingEnd ℂ (b j).1 = (b j).1 :=
    fun j ↦ Complex.conj_eq_iff_im.2 (hb j)
  rw [Complex.mellinBarnesKernel_def, Complex.mellinBarnesKernel_def]
  simp only [map_div₀, map_mul, map_prod, ← Complex.Gamma_conj, map_sub, map_add, map_one,
    Complex.conj_ofReal, ha', hb']

private lemma conj_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    starRingEnd ℂ ((x : ℂ) ^ s) = (x : ℂ) ^ (starRingEnd ℂ s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0,
    ← Complex.ofReal_log hx.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- Reality of `Complex.foxH` on `(0, ∞)` when all complex parameter parts have zero imaginary
part (unconditional on integrability since `star 0 = 0`). -/
theorem complexFoxH_im_eq_zero {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    (ha : ∀ i, (a i).1.im = 0) (hb : ∀ j, (b j).1.im = 0)
    (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.foxH p q m n a b c (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, Complex.foxH_def]
  rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hs : starRingEnd ℂ ((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
      (c : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [map_mul, conj_mellinBarnesKernel ha hb, conj_ofReal_cpow_of_pos hx, hs]

/-- Real-valued cast identity for `Complex.foxH` on `(0, ∞)` when all parameter entries have zero
imaginary part. -/
theorem complexFoxH_re_ofReal {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    (ha : ∀ i, (a i).1.im = 0) (hb : ∀ j, (b j).1.im = 0)
    (c : ℝ) {x : ℝ} (hx : 0 < x) :
    ((Complex.foxH p q m n a b c (x : ℂ)).re : ℂ) =
      Complex.foxH p q m n a b c (x : ℂ) := by
  apply Complex.ext <;> simp [complexFoxH_im_eq_zero ha hb c hx]

/-- Reality of `Complex.meijerG` on `(0, ∞)` when all parameter entries are real. -/
theorem complexMeijerG_im_eq_zero {p q m n : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ}
    (ha : ∀ i, (a i).im = 0) (hb : ∀ j, (b j).im = 0)
    (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.meijerG p q m n a b c (x : ℂ)).im = 0 :=
  complexFoxH_im_eq_zero ha hb c hx

/-- Real-valued cast identity for `Complex.meijerG` on `(0, ∞)` when all parameter entries are
real. -/
theorem complexMeijerG_re_ofReal {p q m n : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ}
    (ha : ∀ i, (a i).im = 0) (hb : ∀ j, (b j).im = 0)
    (c : ℝ) {x : ℝ} (hx : 0 < x) :
    ((Complex.meijerG p q m n a b c (x : ℂ)).re : ℂ) =
      Complex.meijerG p q m n a b c (x : ℂ) :=
  complexFoxH_re_ofReal ha hb c hx

end KernelAndReality

/-! ### Strip Validity Predicates and Contour Independence -/

section StripTheory

/-- Vertical-line contour validity predicate for `Complex.foxH p q m n a b c`, defined via
`Hypergeometric.IsFoxHStrip` at the reflected abscissa `-c`. -/
def IsComplexFoxHStrip (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (c : ℝ) : Prop :=
  Hypergeometric.IsFoxHStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
    (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c)

/-- Unfolding lemma for `IsComplexFoxHStrip`. -/
theorem isComplexFoxHStrip_def (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (c : ℝ) :
    IsComplexFoxHStrip p q m n a b c =
      Hypergeometric.IsFoxHStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c) := by rfl

/-- Bridge equivalence between `IsComplexFoxHStrip` and `Hypergeometric.IsFoxHStrip`. -/
theorem isComplexFoxHStrip_iff_hypergeometric (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ) :
    IsComplexFoxHStrip p q m n a b c ↔
      Hypergeometric.IsFoxHStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c) := by rfl

private lemma verticalIntegrable_mellinBarnes_iff (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ) :
    Complex.VerticalIntegrable (Complex.mellinBarnesKernel p q m n a b) c ↔
      Complex.VerticalIntegrable
        (Hypergeometric.foxHKernel m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
          (fun j ↦ (b j).1) (fun j ↦ (b j).2)) (-c) := by
  have heq : (fun t : ℝ ↦ Complex.mellinBarnesKernel p q m n a b ((c : ℂ) + t * Complex.I)) =
      (fun t : ℝ ↦
        Hypergeometric.foxHKernel m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
          (fun j ↦ (b j).1) (fun j ↦ (b j).2) (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∘
        (fun t : ℝ ↦ -t) := by
    ext t
    have hs : (c : ℂ) + (t : ℂ) * Complex.I =
        -(((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [Function.comp_apply, hs, mellinBarnesKernel_eq_foxHKernel, neg_neg]
  rw [Complex.VerticalIntegrable, Complex.VerticalIntegrable, heq]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding

/-- Expanded characterization of `IsComplexFoxHStrip`. -/
@[simp]
theorem isComplexFoxHStrip_iff (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (c : ℝ) :
    IsComplexFoxHStrip p q m n a b c ↔
      m ≤ q ∧ n ≤ p ∧ (∀ i, 0 < (a i).2) ∧ (∀ j, 0 < (b j).2) ∧
      (∀ j : Fin q, j.1 < m → 0 < (b j).1.re - (b j).2 * c) ∧
      (∀ i : Fin p, i.1 < n → 0 < 1 - (a i).1.re + (a i).2 * c) ∧
      Complex.VerticalIntegrable (Complex.mellinBarnesKernel p q m n a b) c := by
  rw [isComplexFoxHStrip_iff_hypergeometric, Hypergeometric.isFoxHStrip_iff,
    verticalIntegrable_mellinBarnes_iff]
  simp only [mul_neg, neg_neg, sub_eq_add_neg]

/-- Vertical integrability of `Complex.mellinBarnesKernel` extracted from `IsComplexFoxHStrip`. -/
theorem IsComplexFoxHStrip.verticalIntegrable {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c : ℝ}
    (h : IsComplexFoxHStrip p q m n a b c) :
    Complex.VerticalIntegrable (Complex.mellinBarnesKernel p q m n a b) c :=
  ((isComplexFoxHStrip_iff p q m n a b c).1 h).2.2.2.2.2.2

/-- Vertical-Stirling sufficiency for `IsComplexFoxHStrip` on a single vertical line
`Re(s) = c`. -/
theorem isComplexFoxHStrip_of_foxHConvergenceCoeff_pos {p q : ℕ} (m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c : ℝ)
    (hm : m ≤ q) (hn : n ≤ p) (hA : ∀ i, 0 < (a i).2) (hB : ∀ j, 0 < (b j).2)
    (hconv : 0 < Hypergeometric.foxHConvergenceCoeff m n (fun i ↦ (a i).2) (fun j ↦ (b j).2))
    (hb_num : ∀ j : Fin q, j.1 < m → 0 < (b j).1.re - (b j).2 * c)
    (ha_num : ∀ i : Fin p, i.1 < n → 0 < 1 - (a i).1.re + (a i).2 * c)
    (hb_den : ∀ j : Fin q, m ≤ j.1 → ∀ k : ℕ, 1 - (b j).1.re + (b j).2 * c ≠ -(k : ℝ))
    (ha_den : ∀ i : Fin p, n ≤ i.1 → ∀ k : ℕ, (a i).1.re - (a i).2 * c ≠ -(k : ℝ)) :
    IsComplexFoxHStrip p q m n a b c := by
  rw [isComplexFoxHStrip_iff_hypergeometric]
  refine Hypergeometric.isFoxHStrip_of_foxHConvergenceCoeff_pos m n
    (fun i ↦ (a i).1) (fun i ↦ (a i).2) (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c)
    hm hn hA hB hconv
    (fun j hj ↦ by simpa [mul_neg, sub_eq_add_neg] using hb_num j hj)
    (fun i hi ↦ by simpa [mul_neg, sub_neg_eq_add] using ha_num i hi)
    (fun j hj k ↦ by simpa [mul_neg, sub_neg_eq_add] using hb_den j hj k)
    (fun i hi k ↦ by simpa [mul_neg, sub_eq_add_neg] using ha_den i hi k)

/-- Open vertical-strip validity predicate for `Complex.foxH` on `c₁ < Re(s) < c₂`, defined via
`Hypergeometric.IsFoxHOpenStrip` on `(-c₂, -c₁)`. -/
def IsComplexFoxHOpenStrip (p q m n : ℕ) (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (c₁ c₂ : ℝ) : Prop :=
  Hypergeometric.IsFoxHOpenStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
    (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c₂) (-c₁)

/-- Unfolding lemma for `IsComplexFoxHOpenStrip`. -/
theorem isComplexFoxHOpenStrip_def (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c₁ c₂ : ℝ) :
    IsComplexFoxHOpenStrip p q m n a b c₁ c₂ =
      Hypergeometric.IsFoxHOpenStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c₂) (-c₁) := by rfl

/-- Bridge equivalence between `IsComplexFoxHOpenStrip` and `Hypergeometric.IsFoxHOpenStrip`. -/
theorem isComplexFoxHOpenStrip_iff_hypergeometric (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c₁ c₂ : ℝ) :
    IsComplexFoxHOpenStrip p q m n a b c₁ c₂ ↔
      Hypergeometric.IsFoxHOpenStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c₂) (-c₁) := by rfl

/-- Expanded characterization of `IsComplexFoxHOpenStrip`. -/
@[simp]
theorem isComplexFoxHOpenStrip_iff (p q m n : ℕ)
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (c₁ c₂ : ℝ) :
    IsComplexFoxHOpenStrip p q m n a b c₁ c₂ ↔
      c₁ < c₂ ∧ m ≤ q ∧ n ≤ p ∧ (∀ i, 0 < (a i).2) ∧ (∀ j, 0 < (b j).2) ∧
      0 < Hypergeometric.foxHConvergenceCoeff m n (fun i ↦ (a i).2) (fun j ↦ (b j).2) ∧
      (∀ j : Fin q, j.1 < m → 0 ≤ (b j).1.re - (b j).2 * c₂) ∧
      (∀ i : Fin p, i.1 < n → 0 ≤ 1 - (a i).1.re + (a i).2 * c₁) ∧
      (∀ j : Fin q, m ≤ j.1 → 0 ≤ 1 - (b j).1.re + (b j).2 * c₁) ∧
      (∀ i : Fin p, n ≤ i.1 → 0 ≤ (a i).1.re - (a i).2 * c₂) := by
  rw [isComplexFoxHOpenStrip_iff_hypergeometric, Hypergeometric.isFoxHOpenStrip_iff]
  simp only [neg_lt_neg_iff, mul_neg, neg_neg, sub_eq_add_neg]

/-- Every abscissa `c ∈ Ioo c₁ c₂` inside an open valid strip `IsComplexFoxHOpenStrip`
satisfies `IsComplexFoxHStrip`. -/
theorem IsComplexFoxHOpenStrip.isComplexFoxHStrip {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c₁ c₂ c : ℝ}
    (h : IsComplexFoxHOpenStrip p q m n a b c₁ c₂) (hc : c ∈ Ioo c₁ c₂) :
    IsComplexFoxHStrip p q m n a b c := by
  obtain ⟨_, hm, hn, hA, hB, hconv, hb₁, ha₂, hb₂, ha₁⟩ :=
    (isComplexFoxHOpenStrip_iff p q m n a b c₁ c₂).1 h
  refine isComplexFoxHStrip_of_foxHConvergenceCoeff_pos m n a b c hm hn hA hB hconv
    (fun j hj ↦ by nlinarith [hb₁ j hj, hB j, hc.2])
    (fun i hi ↦ by nlinarith [ha₂ i hi, hA i, hc.1])
    (fun j hj k _ ↦ by
      have hpos : 0 < 1 - (b j).1.re + (b j).2 * c := by nlinarith [hb₂ j hj, hB j, hc.1]
      linarith [Nat.cast_nonneg (α := ℝ) k])
    (fun i hi k _ ↦ by
      have hpos : 0 < (a i).1.re - (a i).2 * c := by nlinarith [ha₁ i hi, hA i, hc.2]
      linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Preservation of `IsComplexFoxHStrip` under the `Ioc` incomplete-Mellin parameter
augmentation `(Fin.cons (1 - w / σ, 1) a, Fin.snoc b (-w / σ, 1))`. -/
theorem IsComplexFoxHStrip.augment_Ioc {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {κ σ : ℝ} {w : ℂ}
    (h : IsComplexFoxHStrip p q m n a b κ) (hσ : 0 < σ) (hw : 0 < w.re + σ * κ) :
    IsComplexFoxHStrip (p + 1) (q + 1) m (n + 1)
      (Fin.cons (1 - w / (σ : ℂ), (1 : ℝ)) a)
      (Fin.snoc b (-w / (σ : ℂ), (1 : ℝ))) κ := by
  obtain ⟨hm, hn, hA, hB, hb_num, ha_num, hvi⟩ :=
    (isComplexFoxHStrip_iff p q m n a b κ).1 h
  have hwσ : 0 < w.re / σ + κ := by
    rw [div_add' _ _ _ hσ.ne']; exact div_pos (by linarith) hσ
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  refine (isComplexFoxHStrip_iff _ _ _ _ _ _ _).2
    ⟨Nat.le_succ_of_le hm, Nat.succ_le_succ hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact (zero_lt_one : (0 : ℝ) < 1)
    | succ i' => exact hA i'
  · intro j
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simpa using hB j'
  · intro j hj
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last] at hj
      exact absurd hj (not_lt.2 hm)
    | cast j' => simpa using hb_num j' (by simpa using hj)
  · intro i hi
    induction i using Fin.cases with
    | zero => simpa [Complex.div_ofReal_re] using hwσ
    | succ i' => exact ha_num i' (Nat.succ_lt_succ_iff.1 (by simpa using hi))
  · have hker : ∀ t : ℝ,
        Complex.mellinBarnesKernel (p + 1) (q + 1) m (n + 1)
          (Fin.cons (1 - w / (σ : ℂ), (1 : ℝ)) a)
          (Fin.snoc b (-w / (σ : ℂ), (1 : ℝ))) ((κ : ℂ) + t * Complex.I) =
        Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + t * Complex.I) *
          (w / (σ : ℂ) + ((κ : ℂ) + t * Complex.I))⁻¹ := by
      intro t
      set s_t : ℂ := (κ : ℂ) + t * Complex.I
      have hs_re : 0 < (w / (σ : ℂ) + s_t).re := by
        simpa [s_t, Complex.div_ofReal_re] using hwσ
      have hs_ne : w / (σ : ℂ) + s_t ≠ 0 := Complex.ne_zero_of_re_pos hs_re
      have hG_ne : Complex.Gamma (w / (σ : ℂ) + s_t) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos hs_re
      have hG_rec : Complex.Gamma (1 + w / (σ : ℂ) + s_t) =
          (w / (σ : ℂ) + s_t) * Complex.Gamma (w / (σ : ℂ) + s_t) := by
        rw [show 1 + w / (σ : ℂ) + s_t = (w / (σ : ℂ) + s_t) + 1 by ring]
        exact Complex.Gamma_add_one _ hs_ne
      rw [Complex.mellinBarnesKernel_def, Complex.mellinBarnesKernel_def]
      let b' : Fin (q + 1) → ℂ × ℝ := Fin.snoc b (-w / (σ : ℂ), (1 : ℝ))
      let a' : Fin (p + 1) → ℂ × ℝ := Fin.cons (1 - w / (σ : ℂ), (1 : ℝ)) a
      have hnum_b :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ (j : ℕ) < m),
            Complex.Gamma ((b' j).1 - ((b' j).2 : ℂ) * s_t)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
            Complex.Gamma ((b j).1 - ((b j).2 : ℂ) * s_t) := by
        simp only [Finset.prod_filter, Fin.prod_univ_castSucc, b', Fin.snoc_castSucc,
          Fin.val_castSucc, Fin.val_last, not_lt.2 hm, ↓reduceIte, mul_one]
      have hden_b :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ m ≤ (j : ℕ)),
            Complex.Gamma (1 - (b' j).1 + ((b' j).2 : ℂ) * s_t)) =
          Complex.Gamma (1 + w / (σ : ℂ) + s_t) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
              Complex.Gamma (1 - (b j).1 + ((b j).2 : ℂ) * s_t) := by
        simp only [Finset.prod_filter, Fin.prod_univ_castSucc, b', Fin.snoc_castSucc,
          Fin.snoc_last, Fin.val_castSucc, Fin.val_last, hm, ↓reduceIte,
          Complex.ofReal_one, one_mul]
        rw [mul_comm _ (Complex.Gamma _)]
        congr 2; ring
      have hnum_a :
          (∏ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ (i : ℕ) < n + 1),
            Complex.Gamma (1 - (a' i).1 + ((a' i).2 : ℂ) * s_t)) =
          Complex.Gamma (w / (σ : ℂ) + s_t) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < n),
              Complex.Gamma (1 - (a i).1 + ((a i).2 : ℂ) * s_t) := by
        simp only [Finset.prod_filter, Fin.prod_univ_succ, a', Fin.cons_zero, Fin.cons_succ]
        simp [sub_sub_cancel]
      have hden_a :
          (∏ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ n + 1 ≤ (i : ℕ)),
            Complex.Gamma ((a' i).1 - ((a' i).2 : ℂ) * s_t)) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ (i : ℕ)),
            Complex.Gamma ((a i).1 - ((a i).2 : ℂ) * s_t) := by
        simp only [Finset.prod_filter, Fin.prod_univ_succ, a', Fin.cons_zero, Fin.cons_succ]
        simp
      rw [hnum_b, hden_b, hnum_a, hden_a, hG_rec]
      generalize (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
        Complex.Gamma ((b j).1 - ((b j).2 : ℂ) * s_t)) = P₁
      generalize (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < n),
        Complex.Gamma (1 - (a i).1 + ((a i).2 : ℂ) * s_t)) = P₂
      generalize (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
        Complex.Gamma (1 - (b j).1 + ((b j).2 : ℂ) * s_t)) = Q₁
      generalize (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ (i : ℕ)),
        Complex.Gamma ((a i).1 - ((a i).2 : ℂ) * s_t)) = Q₂
      generalize Complex.Gamma (w / (σ : ℂ) + s_t) = G₀ at hG_ne ⊢
      field_simp [hs_ne, hG_ne]
    rw [Complex.VerticalIntegrable]
    simp_rw [hker]
    have hcont : Continuous (fun t : ℝ ↦ (w / (σ : ℂ) + ((κ : ℂ) + t * Complex.I))⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun t ↦ Complex.ne_zero_of_re_pos (by
        simpa [Complex.div_ofReal_re] using hwσ)
    refine (hvi.norm.const_mul (w.re / σ + κ)⁻¹).mono'
      (hvi.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_le_inv₀ (norm_pos_iff.2 (Complex.ne_zero_of_re_pos (by
      simpa [Complex.div_ofReal_re] using hwσ))) hwσ]
    have hre := Complex.re_le_norm (w / (σ : ℂ) + ((κ : ℂ) + t * Complex.I))
    simpa [Complex.div_ofReal_re] using hre

/-- **Contour independence of `Complex.foxH`**: inside an open valid strip
`IsComplexFoxHOpenStrip p q m n a b c₁ c₂`, any two vertical contours `κ₁ κ₂ ∈ Ioo c₁ c₂`
yield the exact same value on `(0, ∞)`. -/
theorem complexFoxH_contour_eq {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    {c₁ c₂ κ₁ κ₂ x : ℝ}
    (hstrip : IsComplexFoxHOpenStrip p q m n a b c₁ c₂)
    (hκ₁ : κ₁ ∈ Ioo c₁ c₂) (hκ₂ : κ₂ ∈ Ioo c₁ c₂) (hx : 0 < x) :
    Complex.foxH p q m n a b κ₁ (x : ℂ) = Complex.foxH p q m n a b κ₂ (x : ℂ) := by
  let a₁ := fun i ↦ (a i).1
  let A := fun i ↦ (a i).2
  let b₁ := fun j ↦ (b j).1
  let B := fun j ↦ (b j).2
  have hstripH : Hypergeometric.IsFoxHOpenStrip m n a₁ A b₁ B (-c₂) (-c₁) :=
    (isComplexFoxHOpenStrip_iff_hypergeometric p q m n a b c₁ c₂).1 hstrip
  have hκ₁' : -κ₁ ∈ Ioo (-c₂) (-c₁) := ⟨neg_lt_neg hκ₁.2, neg_lt_neg hκ₁.1⟩
  have hκ₂' : -κ₂ ∈ Ioo (-c₂) (-c₁) := ⟨neg_lt_neg hκ₂.2, neg_lt_neg hκ₂.1⟩
  have hf_conv : MellinConvergent (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₁)) (-κ₁) :=
    (Hypergeometric.hasMellin_foxHReal hstripH hκ₁' hκ₁'.1 hκ₁'.2).1
  have hg_conv : MellinConvergent (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₂)) (-κ₁) :=
    (Hypergeometric.hasMellin_foxHReal hstripH hκ₂' hκ₁'.1 hκ₁'.2).1
  have hvi₁ : Complex.VerticalIntegrable (Hypergeometric.foxHKernel m n a₁ A b₁ B) (-κ₁) :=
    ((Hypergeometric.isFoxHStrip_iff m n a₁ A b₁ B (-κ₁)).1
      ((isComplexFoxHStrip_iff_hypergeometric p q m n a b κ₁).1
        (hstrip.isComplexFoxHStrip hκ₁))).2.2.2.2.2.2
  have hvi₂ : Complex.VerticalIntegrable (Hypergeometric.foxHKernel m n a₁ A b₁ B) (-κ₂) :=
    ((Hypergeometric.isFoxHStrip_iff m n a₁ A b₁ B (-κ₂)).1
      ((isComplexFoxHStrip_iff_hypergeometric p q m n a b κ₂).1
        (hstrip.isComplexFoxHStrip hκ₂))).2.2.2.2.2.2
  have hfc : ContinuousOn (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₁)) (Ioi 0) := by
    refine (continuousOn_mellinInv hvi₁).congr fun t _ ↦ ?_
    exact Hypergeometric.foxHReal_eq_mellinInv m n a₁ A b₁ B (-κ₁) t
  have hgc : ContinuousOn (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₂)) (Ioi 0) := by
    refine (continuousOn_mellinInv hvi₂).congr fun t _ ↦ ?_
    exact Hypergeometric.foxHReal_eq_mellinInv m n a₁ A b₁ B (-κ₂) t
  have heq_mellin : ∀ y : ℝ,
      mellin (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₁)) ((-κ₁ : ℂ) + y * Complex.I) =
      mellin (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₂)) ((-κ₁ : ℂ) + y * Complex.I) := by
    intro y
    have hre₀ : -c₂ < ((-κ₁ : ℂ) + y * Complex.I).re := by simpa using hκ₁'.1
    have hre₁ : ((-κ₁ : ℂ) + y * Complex.I).re < -c₁ := by simpa using hκ₁'.2
    rw [Hypergeometric.mellin_foxHReal hstripH hκ₁' hre₀ hre₁,
      Hypergeometric.mellin_foxHReal hstripH hκ₂' hre₀ hre₁]
  have hf_conv' :
      MellinConvergent (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₁)) ((-κ₁ : ℝ) : ℂ) := by
    simpa using hf_conv
  have hg_conv' :
      MellinConvergent (Hypergeometric.foxHReal m n a₁ A b₁ B (-κ₂)) ((-κ₁ : ℝ) : ℂ) := by
    simpa using hg_conv
  have hEqOn := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq (σ := -κ₁) hf_conv' hg_conv'
    hfc hgc (fun y ↦ by simpa using heq_mellin y)
  rw [complexFoxH_eq_hypergeometricFoxHReal, complexFoxH_eq_hypergeometricFoxHReal]
  exact hEqOn hx

/-- Contour independence specialization for `Complex.meijerG`. -/
theorem complexMeijerG_contour_eq {p q m n : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ} {c₁ c₂ κ₁ κ₂ x : ℝ}
    (hstrip : IsComplexFoxHOpenStrip p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) c₁ c₂)
    (hκ₁ : κ₁ ∈ Ioo c₁ c₂) (hκ₂ : κ₂ ∈ Ioo c₁ c₂) (hx : 0 < x) :
    Complex.meijerG p q m n a b κ₁ (x : ℂ) = Complex.meijerG p q m n a b κ₂ (x : ℂ) :=
  complexFoxH_contour_eq hstrip hκ₁ hκ₂ hx

end StripTheory

/-! ### Continuity, Mellin Transform, and Half-Line Integrals -/

section MellinAndIntegrals

/-- Continuity of `x ↦ Complex.foxH p q m n a b κ (x : ℂ)` on `(0, ∞)` along any valid
contour `IsComplexFoxHStrip p q m n a b κ`. -/
theorem continuousOn_complexFoxH {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {κ : ℝ}
    (hstrip : IsComplexFoxHStrip p q m n a b κ) :
    ContinuousOn (fun x : ℝ ↦ Complex.foxH p q m n a b κ (x : ℂ)) (Ioi 0) := by
  have hvi : Complex.VerticalIntegrable
      (Hypergeometric.foxHKernel m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2)) (-κ) :=
    ((Hypergeometric.isFoxHStrip_iff _ _ _ _ _ _ _).1
      ((isComplexFoxHStrip_iff_hypergeometric p q m n a b κ).1 hstrip)).2.2.2.2.2.2
  refine (continuousOn_mellinInv hvi).congr fun x _ ↦ ?_
  rw [complexFoxH_eq_hypergeometricFoxHReal, Hypergeometric.foxHReal_eq_mellinInv]

/-- **Mellin transform of `Complex.foxH` (`HasMellin` form)**: inside an open valid strip
`IsComplexFoxHOpenStrip p q m n a b c₁ c₂`, for `κ ∈ Ioo c₁ c₂` and `c₁ < -s.re < c₂`,
`x ↦ Complex.foxH p q m n a b κ (x : ℂ)` has Mellin transform
`Complex.mellinBarnesKernel p q m n a b (-s)`. -/
theorem hasMellin_complexFoxH {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c₁ c₂ κ : ℝ} {s : ℂ}
    (hstrip : IsComplexFoxHOpenStrip p q m n a b c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hs₀ : c₁ < -s.re) (hs₁ : -s.re < c₂) :
    HasMellin (fun x : ℝ ↦ Complex.foxH p q m n a b κ (x : ℂ)) s
      (Complex.mellinBarnesKernel p q m n a b (-s)) := by
  have hstripH : Hypergeometric.IsFoxHOpenStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
      (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c₂) (-c₁) :=
    (isComplexFoxHOpenStrip_iff_hypergeometric p q m n a b c₁ c₂).1 hstrip
  have hm := Hypergeometric.hasMellin_foxHReal hstripH
    ⟨neg_lt_neg hκ.2, neg_lt_neg hκ.1⟩ (neg_lt.2 hs₁) (lt_neg.2 hs₀)
  have hcongr : ∀ x : ℝ, Complex.foxH p q m n a b κ (x : ℂ) =
      Hypergeometric.foxHReal m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-κ) x :=
    fun x ↦ complexFoxH_eq_hypergeometricFoxHReal p q m n a b κ x
  rw [← foxHKernel_eq_mellinBarnesKernel]
  have hmeq :
      mellin (fun x : ℝ ↦ Complex.foxH p q m n a b κ (x : ℂ)) s =
      mellin (Hypergeometric.foxHReal m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
        (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-κ)) s := by
    simp only [mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [hcongr x]
  exact ⟨hm.1.congr_fun (fun x _ ↦ by dsimp only; rw [hcongr x]) measurableSet_Ioi,
    hmeq.trans hm.2⟩

/-- **Mellin transform of `Complex.foxH`**: under `IsComplexFoxHOpenStrip`, `κ ∈ Ioo c₁ c₂`,
and `c₁ < -s.re < c₂`, `mellin (fun x ↦ Complex.foxH p q m n a b κ (x : ℂ)) s` equals
`Complex.mellinBarnesKernel p q m n a b (-s)`. -/
theorem mellin_complexFoxH {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c₁ c₂ κ : ℝ} {s : ℂ}
    (hstrip : IsComplexFoxHOpenStrip p q m n a b c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hs₀ : c₁ < -s.re) (hs₁ : -s.re < c₂) :
    mellin (fun x : ℝ ↦ Complex.foxH p q m n a b κ (x : ℂ)) s =
      Complex.mellinBarnesKernel p q m n a b (-s) :=
  (hasMellin_complexFoxH hstrip hκ hs₀ hs₁).2

/-- **Scaled power-law Mellin integral of `Complex.foxH`**: for `0 < α`, `0 < σ`, and
`c₁ < (-w / σ).re < c₂` inside an open valid strip `IsComplexFoxHOpenStrip p q m n a b c₁ c₂`,
`∫ x in Ioi 0, (x : ℂ) ^ (w - 1) * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)` equals
`(σ : ℂ)⁻¹ * (α : ℂ) ^ (-w / (σ : ℂ)) * Complex.mellinBarnesKernel p q m n a b (-w / (σ : ℂ))`. -/
theorem integral_Ioi_rpow_mul_complexFoxH {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c₁ c₂ κ α σ : ℝ} {w : ℂ}
    (hstrip : IsComplexFoxHOpenStrip p q m n a b c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hα : 0 < α) (hσ : 0 < σ)
    (hw₀ : c₁ < (-w / (σ : ℂ)).re) (hw₁ : (-w / (σ : ℂ)).re < c₂) :
    (∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (w - 1) * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) =
      (σ : ℂ)⁻¹ * (α : ℂ) ^ (-w / (σ : ℂ)) *
        Complex.mellinBarnesKernel p q m n a b (-w / (σ : ℂ)) := by
  let κ' : ℝ := (-w / (σ : ℂ)).re
  have hκ' : κ' ∈ Ioo c₁ c₂ := ⟨hw₀, hw₁⟩
  have hcongr : EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ))
      (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) *
        Hypergeometric.foxHReal m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
          (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-κ') (α * x ^ σ))
      (Ioi 0) := fun x (hx : 0 < x) ↦ by
    dsimp only
    rw [complexFoxH_contour_eq hstrip hκ hκ' (mul_pos hα (Real.rpow_pos_of_pos hx σ)),
      complexFoxH_eq_hypergeometricFoxHReal]
  have hstripH : Hypergeometric.IsFoxHOpenStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
      (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-c₂) (-c₁) :=
    (isComplexFoxHOpenStrip_iff_hypergeometric p q m n a b c₁ c₂).1 hstrip
  have hw_eq : (w / (σ : ℂ)).re = -κ' := by
    dsimp [κ']; rw [neg_div, Complex.neg_re, neg_neg]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Hypergeometric.integral_Ioi_rpow_mul_foxHReal hstripH ⟨neg_lt_neg hw₁, neg_lt_neg hw₀⟩
      hα hσ hw_eq,
    foxHKernel_eq_mellinBarnesKernel, neg_div]

private lemma fin_cons_fst {p : ℕ} (u : ℂ) (r : ℝ) (a : Fin p → ℂ × ℝ) :
    (fun i : Fin (p + 1) ↦ ((Fin.cons (u, r) a : Fin (p + 1) → ℂ × ℝ) i).1) =
      Fin.cons u (fun i ↦ (a i).1) := by
  ext i
  induction i using Fin.cases <;> rfl

private lemma fin_cons_snd {p : ℕ} (u : ℂ) (r : ℝ) (a : Fin p → ℂ × ℝ) :
    (fun i : Fin (p + 1) ↦ ((Fin.cons (u, r) a : Fin (p + 1) → ℂ × ℝ) i).2) =
      Fin.cons r (fun i ↦ (a i).2) := by
  ext i
  induction i using Fin.cases <;> rfl

private lemma fin_snoc_fst {q : ℕ} (b : Fin q → ℂ × ℝ) (v : ℂ) (r : ℝ) :
    (fun j : Fin (q + 1) ↦ ((Fin.snoc b (v, r) : Fin (q + 1) → ℂ × ℝ) j).1) =
      Fin.snoc (fun j ↦ (b j).1) v := by
  ext j
  induction j using Fin.lastCases <;> simp

private lemma fin_snoc_snd {q : ℕ} (b : Fin q → ℂ × ℝ) (v : ℂ) (r : ℝ) :
    (fun j : Fin (q + 1) ↦ ((Fin.snoc b (v, r) : Fin (q + 1) → ℂ × ℝ) j).2) =
      Fin.snoc (fun j ↦ (b j).2) r := by
  ext j
  induction j using Fin.lastCases <;> simp

/-- **Incomplete Mellin integral of `Complex.foxH` on `(0, γ]`**: for `0 < γ`, `0 < α`,
`0 < σ`, and `0 < w.re + σ * κ` along `IsComplexFoxHStrip p q m n a b κ`,
`∫ x in Ioc 0 γ, (x : ℂ) ^ (w - 1) * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)` equals
`(γ : ℂ) ^ w * (σ : ℂ)⁻¹` times the augmented `(p + 1, q + 1)` Fox $H$-function of order
`(m, n + 1)`. -/
theorem integral_Ioc_rpow_mul_complexFoxH {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {κ γ α σ : ℝ} {w : ℂ}
    (hstrip : IsComplexFoxHStrip p q m n a b κ)
    (hγ : 0 < γ) (hα : 0 < α) (hσ : 0 < σ) (hw : 0 < w.re + σ * κ) :
    (∫ x in Ioc (0 : ℝ) γ,
        (x : ℂ) ^ (w - 1) * Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) =
      (γ : ℂ) ^ w * (σ : ℂ)⁻¹ *
        Complex.foxH (p + 1) (q + 1) m (n + 1)
          (Fin.cons (1 - w / (σ : ℂ), (1 : ℝ)) a)
          (Fin.snoc b (-w / (σ : ℂ), (1 : ℝ))) κ ((α * γ ^ σ : ℝ) : ℂ) := by
  have hstripH : Hypergeometric.IsFoxHStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
      (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-κ) :=
    (isComplexFoxHStrip_iff_hypergeometric p q m n a b κ).1 hstrip
  have hw' : 0 < w.re - σ * (-κ) := by linarith
  simp_rw [complexFoxH_eq_hypergeometricFoxHReal]
  rw [Hypergeometric.integral_Ioc_rpow_mul_foxHReal hstripH hγ hα hσ hw',
    fin_cons_fst, fin_cons_snd, fin_snoc_fst, fin_snoc_snd]

/-- **Real-parameter Laplace integral of `Complex.foxH` on `(0, ∞)`**: for `0 < s`, `0 < α`,
`0 < σ`, and `0 < w.re + σ * κ` along `IsComplexFoxHStrip p q m n a b κ`,
`∫ x in Ioi 0, (x : ℂ) ^ (w - 1) * Complex.exp (-(s : ℂ) * x) *`
`Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)` equals `(s : ℂ) ^ (-w)` times the augmented
`(p + 1, q)` Fox $H$-function of order `(m, n + 1)` at `α * s ^ (-σ)`. -/
theorem integral_Ioi_exp_neg_mul_complexFoxH {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {κ s α σ : ℝ} {w : ℂ}
    (hstrip : IsComplexFoxHStrip p q m n a b κ)
    (hs : 0 < s) (hα : 0 < α) (hσ : 0 < σ) (hw : 0 < w.re + σ * κ) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) * Complex.exp (-(s : ℂ) * (x : ℂ)) *
        Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)) =
      (s : ℂ) ^ (-w) *
        Complex.foxH (p + 1) q m (n + 1) (Fin.cons (1 - w, σ) a) b κ
          ((α * s ^ (-σ) : ℝ) : ℂ) := by
  have hstripH : Hypergeometric.IsFoxHStrip m n (fun i ↦ (a i).1) (fun i ↦ (a i).2)
      (fun j ↦ (b j).1) (fun j ↦ (b j).2) (-κ) :=
    (isComplexFoxHStrip_iff_hypergeometric p q m n a b κ).1 hstrip
  have hw' : 0 < w.re - σ * (-κ) := by linarith
  simp_rw [complexFoxH_eq_hypergeometricFoxHReal]
  rw [Hypergeometric.integral_Ioi_exp_neg_mul_foxHReal_ofReal hstripH hs hα hσ hw',
    fin_cons_fst, fin_cons_snd]

end MellinAndIntegrals

/-! ### Logarithmic Mellin Transform, Capacity Integral, and Gamma Identities -/

section CapacityAndGamma

/-- **Mellin transform of `log(1 + x)`**: for `-1 < s.re < 0`,
`HasMellin (fun x : ℝ ↦ (Real.log (1 + x) : ℂ)) s (-(Complex.Gamma s * Complex.Gamma (-s)))`. -/
theorem hasMellin_log_one_add_complex {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    HasMellin (fun x : ℝ ↦ (Real.log (1 + x) : ℂ)) s
      (-(Complex.Gamma s * Complex.Gamma (-s))) := by
  have hstrip : Hypergeometric.IsFoxHOpenStrip 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] (-1) 0 := by
    refine ⟨by norm_num, by decide, by decide,
      fun j ↦ by fin_cases j <;> exact zero_lt_one,
      fun j ↦ by fin_cases j <;> exact zero_lt_one,
      by simp [Hypergeometric.foxHConvergenceCoeff_def, Finset.sum_filter, Fin.sum_univ_two],
      fun j hj ↦ by fin_cases j <;> simp at hj ⊢, fun j _ ↦ by fin_cases j <;> simp,
      fun j hj ↦ by fin_cases j <;> simp at hj ⊢, fun j hj ↦ by fin_cases j <;> simp at hj⟩
  have hm := Hypergeometric.hasMellin_foxHReal hstrip
    (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 0) hs₀ hs₁
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs₁; linarith
  have hG_ne : Complex.Gamma (-s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hs₁])
  have hker : Hypergeometric.foxHKernel 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] s =
      -(Complex.Gamma s * Complex.Gamma (-s)) := by
    have h0 : Hypergeometric.foxHKernel 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] s =
        Complex.Gamma (1 + s) * (Complex.Gamma (-s) * Complex.Gamma (-s)) /
          Complex.Gamma (1 - s) := by
      simp [Hypergeometric.foxHKernel_def, Finset.prod_filter, Fin.prod_univ_two]
    rw [h0, show 1 + s = s + 1 by ring, Complex.Gamma_add_one s hs_ne,
      show 1 - s = -s + 1 by ring, Complex.Gamma_add_one (-s) (neg_ne_zero.2 hs_ne)]
    field_simp [hs_ne, hG_ne]
  have hcongr : EqOn (Hypergeometric.foxHReal 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] (-1 / 2))
      (fun x : ℝ ↦ (Real.log (1 + x) : ℂ)) (Ioi 0) := fun x hx ↦
    Hypergeometric.foxH_two_two_one_two_eq_log_one_add hx (by norm_num) (by norm_num)
  have hmeq :
      mellin (fun x : ℝ ↦ (Real.log (1 + x) : ℂ)) s =
      mellin (Hypergeometric.foxHReal 1 2 ![1, 1] ![1, 1] ![1, 0] ![1, 1] (-1 / 2)) s := by
    simp only [mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hcongr hx]
  exact ⟨hm.1.congr_fun (fun x hx ↦ by dsimp only; rw [hcongr hx]) measurableSet_Ioi,
    hmeq.trans (hm.2.trans hker)⟩

/-- **Capacity-type logarithmic integral of `Complex.foxH` on `(0, ∞)`**: for `0 < α`,
`κ ∈ Ioo (-1) 0`, and `IsComplexFoxHStrip p q m n a b κ`, integrating
`(Real.log (1 + x) : ℂ) * ((x : ℂ) ^ (-1 : ℂ) * Complex.foxH p q m n a b κ ((α * x : ℝ) : ℂ))`
over `Ioi 0` swaps with the Mellin--Barnes vertical integral to yield `(2 * π : ℂ)⁻¹ * ∫ t,`
`Complex.mellinBarnesKernel ... (κ + t * I) * α ^ (κ + t * I) *`
`(-(Γ(κ + t * I) Γ(-(κ + t * I))))`. -/
theorem integral_Ioi_log_one_add_mul_complexFoxH {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {κ α : ℝ}
    (hα : 0 < α) (hκ : κ ∈ Ioo (-1) 0) (hstrip : IsComplexFoxHStrip p q m n a b κ) :
    (∫ x in Ioi (0 : ℝ),
        (Real.log (1 + x) : ℂ) *
          ((x : ℂ) ^ (-1 : ℂ) * Complex.foxH p q m n a b κ ((α * x : ℝ) : ℂ))) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ,
          Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
            (α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) *
            (-(Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I) *
              Complex.Gamma (-((κ : ℂ) + (t : ℂ) * Complex.I)))) := by
  have hvi := hstrip.verticalIntegrable
  let Φ : ℝ × ℝ → ℂ := fun pt ↦
    (Real.log (1 + pt.1) : ℂ) * (pt.1 : ℂ) ^ (-1 : ℂ) *
      (Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (pt.2 : ℂ) * Complex.I) *
        ((α * pt.1 : ℝ) : ℂ) ^ ((κ : ℂ) + (pt.2 : ℂ) * Complex.I))
  have hΦ_meas : AEStronglyMeasurable Φ (((volume : Measure ℝ).restrict (Ioi 0)).prod volume) := by
    have h1_cont : ContinuousOn (fun x : ℝ ↦ (Real.log (1 + x) : ℂ) * (x : ℂ) ^ (-1 : ℂ))
        (Ioi 0) := fun x (hx : 0 < x) ↦ by
      have hlog : ContinuousAt (fun u : ℝ ↦ (Real.log (1 + u) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log (by linarith)).comp (by fun_prop))
      have hpow : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (-1 : ℂ)) x :=
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')
      exact (hlog.mul hpow).continuousWithinAt
    have h1 : AEStronglyMeasurable
        (fun pt : ℝ × ℝ ↦ (Real.log (1 + pt.1) : ℂ) * (pt.1 : ℂ) ^ (-1 : ℂ))
        (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ)) :=
      (h1_cont.aestronglyMeasurable measurableSet_Ioi).comp_fst
    have h2 : AEStronglyMeasurable
        (fun pt : ℝ × ℝ ↦
          Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (pt.2 : ℂ) * Complex.I))
        (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ)) :=
      hvi.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable
        (fun pt : ℝ × ℝ ↦ ((α * pt.1 : ℝ) : ℂ) ^ ((κ : ℂ) + (pt.2 : ℂ) * Complex.I))
        (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ)) := by
      have hprod : ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ) =
          ((volume : Measure ℝ).restrict (Ioi 0)).prod
            ((volume : Measure ℝ).restrict (univ : Set ℝ)) := by
        rw [Measure.restrict_univ]
      rw [hprod, Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable (fun pt hp ↦ ?_)
        (measurableSet_Ioi.prod MeasurableSet.univ)
      have hx : 0 < pt.1 := hp.1
      have hbase : ContinuousAt (fun q : ℝ × ℝ ↦ ((α * q.1 : ℝ) : ℂ)) pt :=
        Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_fst)
      exact (hbase.cpow (by fun_prop)
        (Complex.ofReal_mem_slitPlane.2 (mul_pos hα hx))).continuousWithinAt
    exact h1.mul (h2.mul h3)
  have hlog_int : IntegrableOn
      (fun x : ℝ ↦ |Real.log (1 + x)| * x⁻¹ * x ^ κ) (Ioi 0) := by
    have hm : IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ ((κ : ℂ) - 1) • (Real.log (1 + x) : ℂ)) (Ioi 0) :=
      (hasMellin_log_one_add_complex (s := (κ : ℂ))
        (by simpa using hκ.1) (by simpa using hκ.2)).1
    refine IntegrableOn.congr_fun hm.norm (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_real, Real.norm_eq_abs, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
    ring
  have hΦ_prod : Integrable Φ (((volume : Measure ℝ).restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hcpow_t : AEStronglyMeasurable
          (fun t : ℝ ↦ ((α * x : ℝ) : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)) volume :=
        (continuous_const.cpow (by fun_prop) fun _ ↦
          Complex.ofReal_mem_slitPlane.2 (mul_pos hα hx)).aestronglyMeasurable
      have hmeas_t : AEStronglyMeasurable (fun t : ℝ ↦ Φ (x, t)) volume :=
        (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : ℝ ↦ (Real.log (1 + x) : ℂ) * (x : ℂ) ^ (-1 : ℂ))
            volume).mul (hvi.aestronglyMeasurable.mul hcpow_t)
      refine (hvi.norm.const_mul
          (‖(Real.log (1 + x) : ℂ) * (x : ℂ) ^ (-1 : ℂ)‖ * (α ^ κ * x ^ κ))).mono'
        hmeas_t ?_
      filter_upwards with t
      dsimp only [Φ]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hα hx),
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Real.mul_rpow hα.le hx.le]
      ring_nf; rfl
    · refine (hlog_int.const_mul (α ^ κ *
          ∫ t : ℝ, ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖)).mono'
        (AEStronglyMeasurable.integral_prod_right' hΦ_meas.norm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcongr : ∀ t : ℝ, ‖Φ (x, t)‖ =
          (|Real.log (1 + x)| * x⁻¹ * x ^ κ * α ^ κ) *
            ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖ := by
        intro t; dsimp only [Φ]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, Complex.one_re,
          Real.rpow_neg_one, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hα hx),
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Real.mul_rpow hα.le hx.le]
        ring
      rw [integral_congr_ae (.of_forall hcongr), integral_const_mul]
      exact le_of_eq (by ring)
  have hrewrite :
      (∫ x in Ioi (0 : ℝ), (Real.log (1 + x) : ℂ) *
        ((x : ℂ) ^ (-1 : ℂ) * Complex.foxH p q m n a b κ ((α * x : ℝ) : ℂ))) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ), ∫ t : ℝ, Φ (x, t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Complex.foxH_def, ← mul_assoc, ← mul_assoc,
      mul_comm ((Real.log (1 + x) : ℂ) * (x : ℂ) ^ (-1 : ℂ)), mul_assoc, ← integral_const_mul]
  rw [hrewrite, integral_integral_swap hΦ_prod]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  let s_t : ℂ := (κ : ℂ) + (t : ℂ) * Complex.I
  have hcongr_x : EqOn (fun x : ℝ ↦ Φ (x, t))
      (fun x : ℝ ↦ (Complex.mellinBarnesKernel p q m n a b s_t * (α : ℂ) ^ s_t) *
        ((x : ℂ) ^ (s_t - 1) * (Real.log (1 + x) : ℂ))) (Ioi 0) := by
    intro x (hx : 0 < x); dsimp only [Φ, s_t]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hα.le hx.le]
    have hpow : (x : ℂ) ^ (-1 : ℂ) * (x : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) =
        (x : ℂ) ^ (((κ : ℂ) + (t : ℂ) * Complex.I) - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx.ne')]; congr 1; ring
    calc (Real.log (1 + x) : ℂ) * (x : ℂ) ^ (-1 : ℂ) *
          (Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
            ((α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) *
              (x : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)))
        = (Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
            (α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)) *
            (((x : ℂ) ^ (-1 : ℂ) * (x : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)) *
              (Real.log (1 + x) : ℂ)) := by ring
      _ = _ := by rw [hpow]
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_x, integral_const_mul]
  have hm := (hasMellin_log_one_add_complex (s := s_t)
    (by simpa [s_t] using hκ.1) (by simpa [s_t] using hκ.2)).2
  rw [mellin] at hm
  simp only [smul_eq_mul] at hm
  rw [hm]

/-- Gamma identity for capacity integrals:
`-(Complex.Gamma z * Complex.Gamma (-z)) =`
`Complex.Gamma (1 + z) * Complex.Gamma (-z) ^ 2 / Complex.Gamma (1 - z)`
holds unconditionally for all `z : ℂ`. -/
theorem neg_gamma_mul_gamma_neg (z : ℂ) :
    -(Complex.Gamma z * Complex.Gamma (-z)) =
      Complex.Gamma (1 + z) * Complex.Gamma (-z) ^ 2 / Complex.Gamma (1 - z) := by
  by_cases hz : z = 0
  · simp [hz]
  · by_cases hG : Complex.Gamma (-z) = 0
    · simp [hG]
    · have hG1 : Complex.Gamma (1 + z) = z * Complex.Gamma z := by
        rw [add_comm]; exact Complex.Gamma_add_one z hz
      have hG2 : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
        rw [sub_eq_add_neg, add_comm]; exact Complex.Gamma_add_one (-z) (neg_ne_zero.2 hz)
      rw [hG1, hG2]
      field_simp [hz, hG]

/-- Scaled Gamma identity for capacity integrals when `c ≠ 0` and `Complex.Gamma (-z / c) ≠ 0`:
`-(Complex.Gamma z * Complex.Gamma (-z)) = (c : ℂ)⁻¹ * (Complex.Gamma (1 + z) *`
`Complex.Gamma (-z / c) * Complex.Gamma (-z) / Complex.Gamma (1 - z / c))`. -/
theorem neg_gamma_mul_gamma_neg_div_scale_of_gamma_ne_zero {c : ℝ} {z : ℂ}
    (hc : c ≠ 0) (hG : Complex.Gamma (-z / (c : ℂ)) ≠ 0) :
    -(Complex.Gamma z * Complex.Gamma (-z)) =
      (c : ℂ)⁻¹ * (Complex.Gamma (1 + z) * Complex.Gamma (-z / (c : ℂ)) *
        Complex.Gamma (-z) / Complex.Gamma (1 - z / (c : ℂ))) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    have hzc : -z / (c : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.2 hz) hcC
    have hG1 : Complex.Gamma (1 + z) = z * Complex.Gamma z := by
      rw [add_comm]; exact Complex.Gamma_add_one z hz
    have hG2 : Complex.Gamma (1 - z / (c : ℂ)) =
        (-z / (c : ℂ)) * Complex.Gamma (-z / (c : ℂ)) := by
      rw [show 1 - z / (c : ℂ) = (-z / (c : ℂ)) + 1 by ring]
      exact Complex.Gamma_add_one _ hzc
    rw [hG1, hG2]
    rw [neg_div] at hG ⊢
    field_simp [hcC, hz, hG]

/-- Scaled Gamma identity for capacity integrals on the open left half-plane `z.re < 0` with
`0 < c`. -/
theorem neg_gamma_mul_gamma_neg_div_scale {c : ℝ} {z : ℂ} (hc : 0 < c) (hz : z.re < 0) :
    -(Complex.Gamma z * Complex.Gamma (-z)) =
      (c : ℂ)⁻¹ * (Complex.Gamma (1 + z) * Complex.Gamma (-z / (c : ℂ)) *
        Complex.Gamma (-z) / Complex.Gamma (1 - z / (c : ℂ))) :=
  neg_gamma_mul_gamma_neg_div_scale_of_gamma_ne_zero hc.ne' <|
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.div_ofReal_re, Complex.neg_re]
      exact div_pos (neg_pos.2 hz) hc)

end CapacityAndGamma

end Papers.arxiv_2511_09680

end
