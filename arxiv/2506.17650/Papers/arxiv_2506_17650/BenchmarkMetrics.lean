module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Wanyu Zhang, "Enhanced PDHG for
   Linear Programming with Online Preconditioning", arXiv:2506.17650,
   https://arxiv.org/abs/2506.17650. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.NormalEquations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Benchmark Evaluation Metrics and Hyperparameter Grid Selection for Online Preconditioned PDHG

This module formalizes the empirical benchmark evaluation framework, performance metrics,
convergence outcome classification, and AdaGrad online learning-rate selection rules used in the
numerical experiments of Haihao Lu and Wanyu Zhang, *"Enhanced PDHG for Linear Programming with
Online Preconditioning"* (`arXiv:2506.17650`).

## Main declarations

- **Shifted geometric mean, geometric mean, and arithmetic mean**: `shiftedGeomMean`, `sgm10`,
  `geomMean`, `arithMean`, log-exponential equivalence `shiftedGeomMean_eq_exp_sum_log`,
  nonnegativity `shiftedGeomMean_nonneg`, constant evaluation `shiftedGeomMean_const`, weak and
  strict monotonicity (`shiftedGeomMean_mono`, `shiftedGeomMean_lt_of_lt`), weighted AM–GM
  inequality `shiftedGeomMean_le_arithMean` (with specializations `sgm10_le_arithMean` and
  `geomMean_le_arithMean`), shift dominance `geomMean_le_shiftedGeomMean` and `geomMean_le_sgm10`,
  and speedup bridge `sgm10_relativeSpeedup_eq` to `Optimization.relativeSpeedup`.
- **Pairwise case counts and optimal instance sets**: `improvedCases`, `worsenedCases`,
  `tiedCases`, partition identity `card_improvedCases_add_tiedCases_add_worsenedCases`, aggregate
  dominance `sum_lt_of_improvedCases_no_worsened` and `sgm10_lt_of_improvedCases_no_worsened`,
  optimal instance subsets `optimalCases`, `numOpt`, `commonOptimalCases`, large-scale subset
  filtering `largeScaleCases`, convergence regime classification `ConvergenceRegime`, and the four
  algorithmic variants `OnlinePrecondVariant`.
- **Hyperparameter grid selection and benchmark witnesses**: learning-rate grids
  `simplePdlpLrGrid` (`{10⁻¹, 10⁻², 10⁻³}`) and `cuPdlpLrGrid` (`{10⁻⁵, 10⁻⁶, 10⁻⁷}`),
  minimizing learning-rate selectors `selectBestLr` and `selectBestLrSgm10`, per-instance
  learning-rate tuning `perInstanceBestLr` bridged to `Optimization.virtualBestTime`, and
  concrete non-degenerate `Fin 3` benchmark witnesses (`fin3_sgm10_witness`,
  `fin3_geomMean_lt_sgm10_witness`, `fin3_selectBestLr_witness`,
  `fin3_optimalCases_witness`).

## Source correspondence

- `draft.tex`, Section `\label{experiments}`:
  - Subsection `\label{sec:exp-setup}`: performance metrics `#Opt` (`numOpt`),
    `#Iter (SGM10 / Mean)` (`sgm10`, `arithMean` on `commonOptimalCases`), `Time (GM / Mean)`
    (`geomMean`, `arithMean` on `commonOptimalCases`), `#Imp. / Wors. Cases` (`improvedCases`,
    `worsenedCases`), and AdaGrad online learning-rate grids `simplePdlpLrGrid` and
    `cuPdlpLrGrid`.
  - Subsection `\label{sec:exp1}`: convergence outcome classification (`ConvergenceRegime`,
    `classifyConvergenceRegime`) comparing vanilla PDHG against online preconditioning.
  - Subsection `\label{sec:exp2}` and Remark 1: four `cuPDLP.jl` variants (`OnlinePrecondVariant`),
    large-scale instance subset (`largeScaleCases`), and per-instance learning-rate selection
    (`selectBestLr`, `perInstanceBestLr`).
-/

@[expose] public section

namespace Papers.arxiv_2506_17650

/-! ### 1. Shifted geometric mean (SGM10), geometric mean (GM), and arithmetic mean -/

section Means

variable {ι : Type*}

/-- The shifted geometric mean of a real-valued function `f` over a finite index set `s` with
shift parameter `shift`, defined as `(∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) - shift`. -/
noncomputable def shiftedGeomMean (shift : ℝ) (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) - shift

theorem shiftedGeomMean_def (shift : ℝ) (s : Finset ι) (f : ι → ℝ) :
    shiftedGeomMean shift s f = (∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) - shift := rfl

/-- The shift-10 shifted geometric mean (`SGM10`) used to aggregate benchmark iteration counts. -/
noncomputable def sgm10 (s : Finset ι) (f : ι → ℝ) : ℝ :=
  shiftedGeomMean 10 s f

theorem sgm10_def (s : Finset ι) (f : ι → ℝ) :
    sgm10 s f = shiftedGeomMean 10 s f := rfl

/-- The unshifted geometric mean (`GM`) used to aggregate benchmark solving times. -/
noncomputable def geomMean (s : Finset ι) (f : ι → ℝ) : ℝ :=
  shiftedGeomMean 0 s f

theorem geomMean_def (s : Finset ι) (f : ι → ℝ) :
    geomMean s f = shiftedGeomMean 0 s f := rfl

/-- The arithmetic mean `(∑ i ∈ s, f i) / (s.card : ℝ)` over a finite index set `s`. -/
noncomputable def arithMean (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / (s.card : ℝ)

theorem arithMean_def (s : Finset ι) (f : ι → ℝ) :
    arithMean s f = (∑ i ∈ s, f i) / (s.card : ℝ) := rfl

@[simp, grind =] theorem geomMean_eq_prod_rpow (s : Finset ι) (f : ι → ℝ) :
    geomMean s f = (∏ i ∈ s, f i) ^ (1 / (s.card : ℝ)) := by
  simp [geomMean_def, shiftedGeomMean_def]

@[simp, grind =] theorem arithMean_zero (s : Finset ι) :
    arithMean s 0 = 0 := by
  simp [arithMean_def]

@[simp, grind =] theorem arithMean_singleton (i : ι) (f : ι → ℝ) :
    arithMean {i} f = f i := by
  simp [arithMean_def]

/-- Congruence of `shiftedGeomMean` under pointwise equality on `s`. -/
theorem shiftedGeomMean_congr {shift : ℝ} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, f i = g i) :
    shiftedGeomMean shift s f = shiftedGeomMean shift s g := by
  simp only [shiftedGeomMean_def]
  rw [Finset.prod_congr rfl fun i hi ↦ by rw [h i hi]]

theorem sgm10_congr {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) :
    sgm10 s f = sgm10 s g :=
  shiftedGeomMean_congr h

theorem geomMean_congr {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) :
    geomMean s f = geomMean s g :=
  shiftedGeomMean_congr h

theorem arithMean_congr {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) :
    arithMean s f = arithMean s g := by
  simp only [arithMean_def, Finset.sum_congr rfl h]

@[simp, grind =] theorem shiftedGeomMean_singleton (shift : ℝ) (i : ι) (f : ι → ℝ) :
    shiftedGeomMean shift {i} f = f i := by
  simp [shiftedGeomMean_def]

@[simp, grind =] theorem sgm10_singleton (i : ι) (f : ι → ℝ) :
    sgm10 {i} f = f i :=
  shiftedGeomMean_singleton 10 i f

@[grind =] theorem geomMean_singleton (i : ι) (f : ι → ℝ) :
    geomMean {i} f = f i :=
  shiftedGeomMean_singleton 0 i f

/-- Logarithmic-exponential representation of the shifted geometric mean when `s` is nonempty and
every shifted entry `f i + shift` is strictly positive. -/
theorem shiftedGeomMean_eq_exp_sum_log {shift : ℝ} {s : Finset ι} (_hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i + shift) :
    shiftedGeomMean shift s f =
      Real.exp ((∑ i ∈ s, Real.log (f i + shift)) / (s.card : ℝ)) - shift := by
  have hprod : 0 < ∏ i ∈ s, (f i + shift) := Finset.prod_pos hf
  have hne : ∀ i ∈ s, f i + shift ≠ 0 := fun i hi ↦ ne_of_gt (hf i hi)
  rw [shiftedGeomMean_def, Real.rpow_def_of_pos hprod,
    Real.log_prod (f := fun i ↦ f i + shift) hne, mul_one_div]

theorem sgm10_eq_exp_sum_log {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i + 10) :
    sgm10 s f = Real.exp ((∑ i ∈ s, Real.log (f i + 10)) / (s.card : ℝ)) - 10 :=
  shiftedGeomMean_eq_exp_sum_log hs hf

theorem geomMean_eq_exp_sum_log {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) :
    geomMean s f = Real.exp ((∑ i ∈ s, Real.log (f i)) / (s.card : ℝ)) := by
  have h := shiftedGeomMean_eq_exp_sum_log (shift := 0) hs (by simpa using hf)
  simpa only [geomMean_def, add_zero, sub_zero] using h

private theorem rpow_card_inv_self {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_one_div_cancel hnR, Real.rpow_one]

/-- Nonnegativity of `shiftedGeomMean` on a nonempty finite set when `0 ≤ shift` and `f ≥ 0` on
`s`. -/
theorem shiftedGeomMean_nonneg {shift : ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hshift : 0 ≤ shift) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ shiftedGeomMean shift s f := by
  have hcard : s.card ≠ 0 := Nat.ne_of_gt (Finset.Nonempty.card_pos hs)
  have hle : shift ^ s.card ≤ ∏ i ∈ s, (f i + shift) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀
      (fun _ _ ↦ hshift) (fun i hi ↦ le_add_of_nonneg_left (hf i hi))
  have hrpow : shift ≤ (∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) := by
    calc
      shift = (shift ^ s.card) ^ (1 / (s.card : ℝ)) :=
        (rpow_card_inv_self hshift hcard).symm
      _ ≤ (∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hshift _) hle (by positivity)
  rw [shiftedGeomMean_def]
  exact sub_nonneg.mpr hrpow

theorem sgm10_nonneg {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ sgm10 s f :=
  shiftedGeomMean_nonneg hs (by norm_num) hf

theorem geomMean_nonneg {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ geomMean s f :=
  shiftedGeomMean_nonneg hs le_rfl hf

/-- Strict positivity of `shiftedGeomMean` on a nonempty finite set when `0 ≤ shift` and `f > 0`
on `s`. -/
theorem shiftedGeomMean_pos {shift : ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hshift : 0 ≤ shift) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    0 < shiftedGeomMean shift s f := by
  classical
  have hcard_pos : 0 < s.card := Finset.Nonempty.card_pos hs
  have hcard_ne : s.card ≠ 0 := Nat.ne_of_gt hcard_pos
  obtain ⟨i₀, hi₀⟩ := hs
  have hlt : shift ^ s.card < ∏ i ∈ s, (f i + shift) := by
    rcases eq_or_lt_of_le hshift with rfl | hs_pos
    · rw [zero_pow hcard_ne]
      exact Finset.prod_pos fun i hi ↦ by simpa using hf i hi
    · rw [← Finset.prod_const, ← Finset.mul_prod_erase s (fun _ ↦ shift) hi₀,
        ← Finset.mul_prod_erase s (fun i ↦ f i + shift) hi₀]
      have hrest_pos : 0 < ∏ _i ∈ s.erase i₀, shift := Finset.prod_pos fun _ _ ↦ hs_pos
      have hrest_le : ∏ _i ∈ s.erase i₀, shift ≤ ∏ i ∈ s.erase i₀, (f i + shift) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ hshift)
          (fun i hi ↦ le_add_of_nonneg_left (hf i (Finset.erase_subset i₀ s hi)).le)
      exact mul_lt_mul (lt_add_of_pos_left shift (hf i₀ hi₀)) hrest_le hrest_pos
        (add_pos_of_pos_of_nonneg (hf i₀ hi₀) hshift).le
  have hrpow : shift < (∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) := by
    calc
      shift = (shift ^ s.card) ^ (1 / (s.card : ℝ)) :=
        (rpow_card_inv_self hshift hcard_ne).symm
      _ < (∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) :=
        Real.rpow_lt_rpow (pow_nonneg hshift _) hlt
          (one_div_pos.mpr (Nat.cast_pos.mpr hcard_pos))
  rw [shiftedGeomMean_def]
  exact sub_pos.mpr hrpow

theorem sgm10_pos {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    0 < sgm10 s f :=
  shiftedGeomMean_pos hs (by norm_num) hf

theorem geomMean_pos {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    0 < geomMean s f :=
  shiftedGeomMean_pos hs le_rfl hf

/-- Evaluation of `shiftedGeomMean` on a constant function `fun _ ↦ c` over a nonempty set `s`
when `0 ≤ c + shift`. -/
theorem shiftedGeomMean_const {shift : ℝ} {s : Finset ι} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c + shift) :
    shiftedGeomMean shift s (fun _ ↦ c) = c := by
  have hcard : s.card ≠ 0 := Nat.ne_of_gt (Finset.Nonempty.card_pos hs)
  rw [shiftedGeomMean_def, Finset.prod_const, rpow_card_inv_self hc hcard, add_sub_cancel_right]

theorem sgm10_const {s : Finset ι} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c + 10) :
    sgm10 s (fun _ ↦ c) = c :=
  shiftedGeomMean_const hs hc

theorem geomMean_const {s : Finset ι} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    geomMean s (fun _ ↦ c) = c :=
  shiftedGeomMean_const hs (by simpa using hc)

theorem arithMean_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    arithMean s (fun _ ↦ c) = c := by
  have hsR : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.Nonempty.card_pos hs))
  rw [arithMean_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hsR]

/-- Pointwise monotonicity of `shiftedGeomMean` on any finite set `s`. -/
theorem shiftedGeomMean_mono {shift : ℝ} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i + shift) (hle : ∀ i ∈ s, f i ≤ g i) :
    shiftedGeomMean shift s f ≤ shiftedGeomMean shift s g := by
  have hprod : ∏ i ∈ s, (f i + shift) ≤ ∏ i ∈ s, (g i + shift) :=
    Finset.prod_le_prod₀ hf (fun i hi ↦ add_le_add_left (hle i hi) shift)
  have hprod_nonneg : 0 ≤ ∏ i ∈ s, (f i + shift) := Finset.prod_nonneg hf
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  exact sub_le_sub_right (Real.rpow_le_rpow hprod_nonneg hprod (by positivity)) shift

theorem sgm10_mono {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i + 10) (hle : ∀ i ∈ s, f i ≤ g i) :
    sgm10 s f ≤ sgm10 s g :=
  shiftedGeomMean_mono hf hle

theorem geomMean_mono {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    geomMean s f ≤ geomMean s g :=
  shiftedGeomMean_mono (by simpa using hf) hle

theorem arithMean_mono {s : Finset ι} {f g : ι → ℝ} (hle : ∀ i ∈ s, f i ≤ g i) :
    arithMean s f ≤ arithMean s g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum hle) (Nat.cast_nonneg _)

/-- Strict monotonicity of `shiftedGeomMean` when `0 < f i + shift` on `s`, `f ≤ g` on `s`, and
`f i₀ < g i₀` at some index `i₀ ∈ s`. -/
theorem shiftedGeomMean_lt_of_lt {shift : ℝ} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i + shift) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i₀ ∈ s, f i₀ < g i₀) :
    shiftedGeomMean shift s f < shiftedGeomMean shift s g := by
  classical
  obtain ⟨i₀, hi₀, hlt₀⟩ := hlt
  have hcard_pos : 0 < s.card := Finset.Nonempty.card_pos ⟨i₀, hi₀⟩
  have hprod_pos : 0 < ∏ i ∈ s, (f i + shift) := Finset.prod_pos hf
  have hprod_lt : ∏ i ∈ s, (f i + shift) < ∏ i ∈ s, (g i + shift) := by
    rw [← Finset.mul_prod_erase s (fun i ↦ f i + shift) hi₀,
      ← Finset.mul_prod_erase s (fun i ↦ g i + shift) hi₀]
    have herase_pos : 0 < ∏ i ∈ s.erase i₀, (f i + shift) :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.erase_subset i₀ s hi)
    have herase_le : ∏ i ∈ s.erase i₀, (f i + shift) ≤ ∏ i ∈ s.erase i₀, (g i + shift) :=
      Finset.prod_le_prod₀
        (fun i hi ↦ (hf i (Finset.erase_subset i₀ s hi)).le)
        (fun i hi ↦ add_le_add_left (hle i (Finset.erase_subset i₀ s hi)) shift)
    exact mul_lt_mul (add_lt_add_left hlt₀ shift) herase_le herase_pos
      ((hf i₀ hi₀).trans (add_lt_add_left hlt₀ shift)).le
  have hexp_pos : 0 < 1 / (s.card : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hcard_pos)
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  exact sub_lt_sub_right (Real.rpow_lt_rpow hprod_pos.le hprod_lt hexp_pos) shift

theorem sgm10_lt_of_lt {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i + 10) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i₀ ∈ s, f i₀ < g i₀) :
    sgm10 s f < sgm10 s g :=
  shiftedGeomMean_lt_of_lt hf hle hlt

theorem geomMean_lt_of_lt {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i₀ ∈ s, f i₀ < g i₀) :
    geomMean s f < geomMean s g :=
  shiftedGeomMean_lt_of_lt (by simpa using hf) hle hlt

theorem arithMean_lt_of_lt {s : Finset ι} {f g : ι → ℝ}
    (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i₀ ∈ s, f i₀ < g i₀) :
    arithMean s f < arithMean s g := by
  obtain ⟨i₀, hi₀, hlt₀⟩ := hlt
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀⟩)
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum hle ⟨i₀, hi₀, hlt₀⟩) hs_pos

/-- Weighted AM–GM inequality for `shiftedGeomMean`: on any nonempty finite set `s`, for any
real `shift`, if `0 ≤ f i + shift` for all `i ∈ s`, then
`shiftedGeomMean shift s f ≤ arithMean s f`. -/
theorem shiftedGeomMean_le_arithMean {shift : ℝ} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i + shift) :
    shiftedGeomMean shift s f ≤ arithMean s f := by
  have hsR : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.Nonempty.card_pos hs))
  let w : ι → ℝ := fun _ ↦ 1 / (s.card : ℝ)
  have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hsR
  have hamgm := Real.geom_mean_le_arith_mean_weighted s w (fun i ↦ f i + shift) hw_nonneg hw_sum hf
  have hprod :
      ∏ i ∈ s, (f i + shift) ^ w i = (∏ i ∈ s, (f i + shift)) ^ (1 / (s.card : ℝ)) := by
    rw [Real.finsetProd_rpow s (fun i ↦ f i + shift) hf (1 / (s.card : ℝ))]
  have hsum : ∑ i ∈ s, w i * (f i + shift) = arithMean s f + shift := by
    simp only [w, one_div_mul_eq_div, add_div, Finset.sum_add_distrib, Finset.sum_div,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ shift hsR, arithMean_def]
  rw [hprod, hsum] at hamgm
  rw [shiftedGeomMean_def]
  exact sub_le_iff_le_add.mpr hamgm

theorem sgm10_le_arithMean {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i + 10) :
    sgm10 s f ≤ arithMean s f :=
  shiftedGeomMean_le_arithMean hs hf

theorem geomMean_le_arithMean {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    geomMean s f ≤ arithMean s f :=
  shiftedGeomMean_le_arithMean hs (by simpa using hf)

/-- Shift dominance inequality: for `0 ≤ shift` and `0 ≤ f i` on a nonempty finite set `s`, the
unshifted geometric mean is at most the shifted geometric mean,
`geomMean s f ≤ shiftedGeomMean shift s f`. -/
theorem geomMean_le_shiftedGeomMean {shift : ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hshift : 0 ≤ shift) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    geomMean s f ≤ shiftedGeomMean shift s f := by
  rcases eq_or_lt_of_le hshift with rfl | hshift_pos
  · rfl
  have hcard_ne : s.card ≠ 0 := Nat.ne_of_gt (Finset.Nonempty.card_pos hs)
  by_cases hzero : ∃ i₀ ∈ s, f i₀ = 0
  · obtain ⟨i₀, hi₀, hfi₀⟩ := hzero
    have hexp_ne : (1 / (s.card : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hcard_ne)
    have hgm : geomMean s f = 0 := by
      rw [geomMean_eq_prod_rpow, Finset.prod_eq_zero hi₀ hfi₀, Real.zero_rpow hexp_ne]
    rw [hgm]
    exact shiftedGeomMean_nonneg hs hshift hf
  · push Not at hzero
    have hf_pos : ∀ i ∈ s, 0 < f i := fun i hi ↦ lt_of_le_of_ne (hf i hi) (Ne.symm (hzero i hi))
    have hfs_pos : ∀ i ∈ s, 0 < f i + shift := fun i hi ↦ add_pos (hf_pos i hi) hshift_pos
    let r : ℝ := 1 / (s.card : ℝ)
    let P : ℝ := ∏ i ∈ s, (f i + shift)
    have hP_pos : 0 < P := Finset.prod_pos hfs_pos
    have hPr_pos : 0 < P ^ r := Real.rpow_pos_of_pos hP_pos r
    have hgm1 : (∏ i ∈ s, f i) ^ r / P ^ r ≤ arithMean s (fun i ↦ f i / (f i + shift)) := by
      have h1 := geomMean_le_arithMean hs (f := fun i ↦ f i / (f i + shift))
        (fun i hi ↦ div_nonneg (hf i hi) (hfs_pos i hi).le)
      rw [geomMean_eq_prod_rpow, Finset.prod_div_distrib,
        Real.div_rpow (Finset.prod_nonneg hf) hP_pos.le] at h1
      exact h1
    have hgm2 : shift / P ^ r ≤ arithMean s (fun i ↦ shift / (f i + shift)) := by
      have h2 := geomMean_le_arithMean hs (f := fun i ↦ shift / (f i + shift))
        (fun i hi ↦ div_nonneg hshift (hfs_pos i hi).le)
      rw [geomMean_eq_prod_rpow, Finset.prod_div_distrib, Finset.prod_const,
        Real.div_rpow (pow_nonneg hshift _) hP_pos.le,
        rpow_card_inv_self hshift hcard_ne] at h2
      exact h2
    have hsum_one :
        arithMean s (fun i ↦ f i / (f i + shift)) +
          arithMean s (fun i ↦ shift / (f i + shift)) = 1 := by
      rw [arithMean_def, arithMean_def, ← add_div, ← Finset.sum_add_distrib]
      have hterm : ∑ i ∈ s, (f i / (f i + shift) + shift / (f i + shift)) = (s.card : ℝ) := by
        calc
          ∑ i ∈ s, (f i / (f i + shift) + shift / (f i + shift))
              = ∑ _i ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
                  rw [← add_div, div_self (ne_of_gt (hfs_pos i hi))]
          _ = (s.card : ℝ) := by simp
      rw [hterm, div_self (Nat.cast_ne_zero.mpr hcard_ne)]
    have hdiv_le : ((∏ i ∈ s, f i) ^ r + shift) / P ^ r ≤ 1 := by
      rw [add_div]
      exact (add_le_add hgm1 hgm2).trans_eq hsum_one
    have hle_Pr : (∏ i ∈ s, f i) ^ r + shift ≤ P ^ r := (div_le_one hPr_pos).mp hdiv_le
    rw [geomMean_eq_prod_rpow, shiftedGeomMean_def]
    exact le_sub_iff_add_le.mpr hle_Pr

theorem geomMean_le_sgm10 {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    geomMean s f ≤ sgm10 s f :=
  geomMean_le_shiftedGeomMean hs (by norm_num) hf

/-- Bridge between `shiftedGeomMean` and `Optimization.relativeSpeedup`: the ratio of shifted
means `(shiftedGeomMean shift s base + shift) / (shiftedGeomMean shift s cand + shift)` equals
the geometric mean of the pointwise shifted speedups. -/
theorem shiftedGeomMean_relativeSpeedup_eq {shift : ℝ} (s : Finset ι) (base cand : ι → ℝ)
    (hbase : ∀ i ∈ s, 0 ≤ base i + shift) (hcand : ∀ i ∈ s, 0 ≤ cand i + shift) :
    Optimization.relativeSpeedup
        (shiftedGeomMean shift s base + shift) (shiftedGeomMean shift s cand + shift) =
      geomMean s (fun i ↦ Optimization.relativeSpeedup (base i + shift) (cand i + shift)) := by
  simp only [Optimization.relativeSpeedup_def, shiftedGeomMean_def, sub_add_cancel,
    geomMean_eq_prod_rpow, Finset.prod_div_distrib]
  exact (Real.div_rpow (Finset.prod_nonneg hbase) (Finset.prod_nonneg hcand) _).symm

/-- Bridge between `sgm10` and `Optimization.relativeSpeedup`: the relative speedup of shifted
quantities `sgm10 s base + 10` over `sgm10 s cand + 10` equals the geometric mean of the pointwise
shifted speedups `(base i + 10) / (cand i + 10)`. -/
theorem sgm10_relativeSpeedup_eq (s : Finset ι) (base cand : ι → ℝ)
    (hbase : ∀ i ∈ s, 0 ≤ base i + 10) (hcand : ∀ i ∈ s, 0 ≤ cand i + 10) :
    Optimization.relativeSpeedup (sgm10 s base + 10) (sgm10 s cand + 10) =
      geomMean s (fun i ↦ Optimization.relativeSpeedup (base i + 10) (cand i + 10)) :=
  shiftedGeomMean_relativeSpeedup_eq s base cand hbase hcand

/-- Bridge between `geomMean` and `Optimization.relativeSpeedup`: the relative speedup of
unshifted geometric means equals the geometric mean of pointwise speedups. -/
theorem geomMean_relativeSpeedup_eq (s : Finset ι) (base cand : ι → ℝ)
    (hbase : ∀ i ∈ s, 0 ≤ base i) (hcand : ∀ i ∈ s, 0 ≤ cand i) :
    Optimization.relativeSpeedup (geomMean s base) (geomMean s cand) =
      geomMean s (fun i ↦ Optimization.relativeSpeedup (base i) (cand i)) := by
  have h := shiftedGeomMean_relativeSpeedup_eq (shift := 0) s base cand
    (by simpa using hbase) (by simpa using hcand)
  simpa only [geomMean_def, shiftedGeomMean_def, add_zero, sub_zero, geomMean_eq_prod_rpow] using h

/-- When `0 < sgm10 s cand`, the aggregate `SGM10` relative speedup exceeds `1` if and only if
`sgm10 s cand < sgm10 s base`. -/
theorem one_lt_relativeSpeedup_sgm10_iff {s : Finset ι} {base cand : ι → ℝ}
    (hcand : 0 < sgm10 s cand) :
    1 < Optimization.relativeSpeedup (sgm10 s base) (sgm10 s cand) ↔ sgm10 s cand < sgm10 s base :=
  Optimization.one_lt_relativeSpeedup_iff hcand

/-- Logarithmic decomposition of the shifted `SGM10` relative speedup into the arithmetic mean of
pointwise log-speedups. -/
theorem log_relativeSpeedup_sgm10_add_ten {s : Finset ι} (hs : s.Nonempty) {base cand : ι → ℝ}
    (hbase : ∀ i ∈ s, 0 < base i + 10) (hcand : ∀ i ∈ s, 0 < cand i + 10) :
    Real.log (Optimization.relativeSpeedup (sgm10 s base + 10) (sgm10 s cand + 10)) =
      arithMean s
        (fun i ↦ Real.log (Optimization.relativeSpeedup (base i + 10) (cand i + 10))) := by
  rw [sgm10_relativeSpeedup_eq s base cand
    (fun i hi ↦ (hbase i hi).le) (fun i hi ↦ (hcand i hi).le)]
  have hpos : ∀ i ∈ s, 0 < Optimization.relativeSpeedup (base i + 10) (cand i + 10) :=
    fun i hi ↦ Optimization.relativeSpeedup_pos (hbase i hi) (hcand i hi)
  rw [geomMean_eq_exp_sum_log hs hpos, Real.log_exp, arithMean_def]

end Means

/-! ### 2. Improvement, tie, and worsening case counts and optimal instance sets -/

section CaseCounts

variable {ι σ : Type*}

/-- Subset of benchmark instances in `s` where `cand` achieves strictly smaller metric value than
`base` (`#Imp. cases`). -/
noncomputable def improvedCases (s : Finset ι) (base cand : ι → ℝ) : Finset ι :=
  s.filter fun i ↦ cand i < base i

theorem improvedCases_def (s : Finset ι) (base cand : ι → ℝ) :
    improvedCases s base cand = s.filter (fun i ↦ cand i < base i) := rfl

@[simp, grind =] theorem mem_improvedCases_iff {s : Finset ι} {base cand : ι → ℝ} {i : ι} :
    i ∈ improvedCases s base cand ↔ i ∈ s ∧ cand i < base i :=
  Finset.mem_filter

theorem improvedCases_subset (s : Finset ι) (base cand : ι → ℝ) :
    improvedCases s base cand ⊆ s :=
  Finset.filter_subset _ _

@[simp, grind =] theorem improvedCases_self (s : Finset ι) (f : ι → ℝ) :
    improvedCases s f f = ∅ := by
  ext i; simp

@[simp, grind =] theorem improvedCases_empty (base cand : ι → ℝ) :
    improvedCases (∅ : Finset ι) base cand = ∅ := by
  ext i; simp

/-- Subset of benchmark instances in `s` where `cand` has strictly larger metric value than `base`
(`#Wors. cases`). -/
noncomputable def worsenedCases (s : Finset ι) (base cand : ι → ℝ) : Finset ι :=
  s.filter fun i ↦ base i < cand i

theorem worsenedCases_def (s : Finset ι) (base cand : ι → ℝ) :
    worsenedCases s base cand = s.filter (fun i ↦ base i < cand i) := rfl

@[simp, grind =] theorem mem_worsenedCases_iff {s : Finset ι} {base cand : ι → ℝ} {i : ι} :
    i ∈ worsenedCases s base cand ↔ i ∈ s ∧ base i < cand i :=
  Finset.mem_filter

theorem worsenedCases_subset (s : Finset ι) (base cand : ι → ℝ) :
    worsenedCases s base cand ⊆ s :=
  Finset.filter_subset _ _

@[simp, grind =] theorem worsenedCases_self (s : Finset ι) (f : ι → ℝ) :
    worsenedCases s f f = ∅ := by
  ext i; simp

@[simp, grind =] theorem worsenedCases_empty (base cand : ι → ℝ) :
    worsenedCases (∅ : Finset ι) base cand = ∅ := by
  ext i; simp

theorem improvedCases_swap (s : Finset ι) (base cand : ι → ℝ) :
    improvedCases s cand base = worsenedCases s base cand := rfl

/-- Subset of benchmark instances in `s` where `cand` and `base` achieve equal metric values. -/
noncomputable def tiedCases (s : Finset ι) (base cand : ι → ℝ) : Finset ι :=
  s.filter fun i ↦ cand i = base i

theorem tiedCases_def (s : Finset ι) (base cand : ι → ℝ) :
    tiedCases s base cand = s.filter (fun i ↦ cand i = base i) := rfl

@[simp, grind =] theorem mem_tiedCases_iff {s : Finset ι} {base cand : ι → ℝ} {i : ι} :
    i ∈ tiedCases s base cand ↔ i ∈ s ∧ cand i = base i :=
  Finset.mem_filter

theorem tiedCases_subset (s : Finset ι) (base cand : ι → ℝ) :
    tiedCases s base cand ⊆ s :=
  Finset.filter_subset _ _

@[simp, grind =] theorem tiedCases_self (s : Finset ι) (f : ι → ℝ) :
    tiedCases s f f = s := by
  ext i; simp

@[simp, grind =] theorem tiedCases_empty (base cand : ι → ℝ) :
    tiedCases (∅ : Finset ι) base cand = ∅ := by
  ext i; simp

theorem tiedCases_comm (s : Finset ι) (base cand : ι → ℝ) :
    tiedCases s base cand = tiedCases s cand base := by
  ext i; simp [eq_comm]

theorem disjoint_improvedCases_worsenedCases (s : Finset ι) (base cand : ι → ℝ) :
    Disjoint (improvedCases s base cand) (worsenedCases s base cand) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2

theorem disjoint_improvedCases_tiedCases (s : Finset ι) (base cand : ι → ℝ) :
    Disjoint (improvedCases s base cand) (tiedCases s base cand) :=
  Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ ne_of_lt hlt heq

theorem disjoint_tiedCases_worsenedCases (s : Finset ι) (base cand : ι → ℝ) :
    Disjoint (tiedCases s base cand) (worsenedCases s base cand) :=
  Finset.disjoint_filter.mpr fun _ _ heq hlt ↦ ne_of_gt hlt heq

/-- Exact partition identity for benchmark comparisons: every instance in `s` is either improved,
tied, or worsened. -/
theorem card_improvedCases_add_tiedCases_add_worsenedCases
    (s : Finset ι) (base cand : ι → ℝ) :
    (improvedCases s base cand).card + (tiedCases s base cand).card +
        (worsenedCases s base cand).card = s.card := by
  classical
  have hdisj12 : Disjoint (improvedCases s base cand) (tiedCases s base cand) :=
    disjoint_improvedCases_tiedCases s base cand
  have hdisj123 :
      Disjoint (improvedCases s base cand ∪ tiedCases s base cand) (worsenedCases s base cand) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_improvedCases_worsenedCases s base cand,
        disjoint_tiedCases_worsenedCases s base cand⟩
  have hunion :
      improvedCases s base cand ∪ tiedCases s base cand ∪ worsenedCases s base cand = s := by
    ext i
    simp only [Finset.mem_union, mem_improvedCases_iff, mem_tiedCases_iff, mem_worsenedCases_iff]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases lt_trichotomy (cand i) (base i) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hi, hlt⟩)
      · exact Or.inl (Or.inr ⟨hi, heq⟩)
      · exact Or.inr ⟨hi, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123, hunion]

/-- If a candidate method has no worsened instances (`worsenedCases s base cand = ∅`) and at least
one improved instance (`(improvedCases s base cand).Nonempty`), its total metric over `s` is
strictly smaller than the baseline's. -/
theorem sum_lt_of_improvedCases_no_worsened {s : Finset ι} {base cand : ι → ℝ}
    (hwors : worsenedCases s base cand = ∅) (himp : (improvedCases s base cand).Nonempty) :
    ∑ i ∈ s, cand i < ∑ i ∈ s, base i := by
  have hle : ∀ i ∈ s, cand i ≤ base i := by
    intro i hi
    by_contra hnot
    have hmem : i ∈ worsenedCases s base cand := mem_worsenedCases_iff.mpr ⟨hi, not_le.mp hnot⟩
    rw [hwors] at hmem
    exact Finset.notMem_empty i hmem
  obtain ⟨i₀, hi₀⟩ := himp
  obtain ⟨hi₀_s, hlt₀⟩ := mem_improvedCases_iff.mp hi₀
  exact Finset.sum_lt_sum hle ⟨i₀, hi₀_s, hlt₀⟩

/-- Under no worsened instances and at least one improved instance, the candidate achieves a
strictly smaller arithmetic mean over `s`. -/
theorem arithMean_lt_of_improvedCases_no_worsened {s : Finset ι} {base cand : ι → ℝ}
    (hwors : worsenedCases s base cand = ∅) (himp : (improvedCases s base cand).Nonempty) :
    arithMean s cand < arithMean s base := by
  obtain ⟨i₀, hi₀⟩ := himp
  have hs_pos : (0 : ℝ) < s.card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, (mem_improvedCases_iff.mp hi₀).1⟩)
  exact div_lt_div_of_pos_right (sum_lt_of_improvedCases_no_worsened hwors ⟨i₀, hi₀⟩) hs_pos

/-- Under no worsened instances and at least one improved instance, the candidate achieves a
strictly smaller shifted geometric mean when `0 < cand i + shift` on `s`. -/
theorem shiftedGeomMean_lt_of_improvedCases_no_worsened {shift : ℝ} {s : Finset ι}
    {base cand : ι → ℝ} (hwors : worsenedCases s base cand = ∅)
    (himp : (improvedCases s base cand).Nonempty) (hcand : ∀ i ∈ s, 0 < cand i + shift) :
    shiftedGeomMean shift s cand < shiftedGeomMean shift s base := by
  have hle : ∀ i ∈ s, cand i ≤ base i := by
    intro i hi
    by_contra hnot
    have hmem : i ∈ worsenedCases s base cand := mem_worsenedCases_iff.mpr ⟨hi, not_le.mp hnot⟩
    rw [hwors] at hmem
    exact Finset.notMem_empty i hmem
  obtain ⟨i₀, hi₀⟩ := himp
  obtain ⟨hi₀_s, hlt₀⟩ := mem_improvedCases_iff.mp hi₀
  exact shiftedGeomMean_lt_of_lt hcand hle ⟨i₀, hi₀_s, hlt₀⟩

/-- Under no worsened instances and at least one improved instance, the candidate achieves a
strictly smaller `SGM10` when `0 ≤ cand i` on `s`. -/
theorem sgm10_lt_of_improvedCases_no_worsened {s : Finset ι} {base cand : ι → ℝ}
    (hwors : worsenedCases s base cand = ∅) (himp : (improvedCases s base cand).Nonempty)
    (hcand : ∀ i ∈ s, 0 ≤ cand i) :
    sgm10 s cand < sgm10 s base :=
  shiftedGeomMean_lt_of_improvedCases_no_worsened hwors himp
    (fun i hi ↦ add_pos_of_nonneg_of_pos (hcand i hi) (by norm_num))

/-- Under no worsened instances and at least one improved instance, the candidate achieves a
strictly smaller unshifted geometric mean when `0 < cand i` on `s`. -/
theorem geomMean_lt_of_improvedCases_no_worsened {s : Finset ι} {base cand : ι → ℝ}
    (hwors : worsenedCases s base cand = ∅) (himp : (improvedCases s base cand).Nonempty)
    (hcand : ∀ i ∈ s, 0 < cand i) :
    geomMean s cand < geomMean s base :=
  shiftedGeomMean_lt_of_improvedCases_no_worsened hwors himp (by simpa using hcand)

/-- Subset of benchmark instances in `s` solved to `OPTIMAL` status
(`Optimization.IsOptimalOutcome`). -/
noncomputable def optimalCases (s : Finset ι) (out : ι → Optimization.SolverOutcome) :
    Finset ι :=
  @Finset.filter ι (fun i ↦ Optimization.IsOptimalOutcome (out i)) (Classical.decPred _) s

theorem optimalCases_def (s : Finset ι) (out : ι → Optimization.SolverOutcome) :
    optimalCases s out =
      @Finset.filter ι (fun i ↦ Optimization.IsOptimalOutcome (out i)) (Classical.decPred _) s :=
  rfl

@[simp, grind =] theorem mem_optimalCases_iff {s : Finset ι}
    {out : ι → Optimization.SolverOutcome} {i : ι} :
    i ∈ optimalCases s out ↔ i ∈ s ∧ Optimization.IsOptimalOutcome (out i) :=
  @Finset.mem_filter ι (fun i ↦ Optimization.IsOptimalOutcome (out i)) (Classical.decPred _) s i

theorem optimalCases_subset (s : Finset ι) (out : ι → Optimization.SolverOutcome) :
    optimalCases s out ⊆ s :=
  @Finset.filter_subset ι (fun i ↦ Optimization.IsOptimalOutcome (out i)) (Classical.decPred _) s

/-- The `#Opt` metric: number of benchmark instances in `s` reaching `OPTIMAL` termination status.
-/
noncomputable def numOpt (s : Finset ι) (out : ι → Optimization.SolverOutcome) : ℕ :=
  (optimalCases s out).card

theorem numOpt_def (s : Finset ι) (out : ι → Optimization.SolverOutcome) :
    numOpt s out = (optimalCases s out).card := rfl

theorem numOpt_le_card (s : Finset ι) (out : ι → Optimization.SolverOutcome) :
    numOpt s out ≤ s.card :=
  Finset.card_le_card (optimalCases_subset s out)

/-- Subset of instances in `s` where every compared method in `methods` reaches `OPTIMAL` status,
forming the evaluation domain for `#Iter (SGM10 / Mean)`, `Time (GM / Mean)`, and `#Imp. / Wors.`
comparisons. -/
noncomputable def commonOptimalCases (s : Finset ι) (methods : Finset σ)
    (out : σ → ι → Optimization.SolverOutcome) : Finset ι :=
  @Finset.filter ι (fun i ↦ ∀ m ∈ methods, Optimization.IsOptimalOutcome (out m i))
    (Classical.decPred _) s

theorem commonOptimalCases_def (s : Finset ι) (methods : Finset σ)
    (out : σ → ι → Optimization.SolverOutcome) :
    commonOptimalCases s methods out =
      @Finset.filter ι (fun i ↦ ∀ m ∈ methods, Optimization.IsOptimalOutcome (out m i))
        (Classical.decPred _) s :=
  rfl

@[simp, grind =] theorem mem_commonOptimalCases_iff {s : Finset ι} {methods : Finset σ}
    {out : σ → ι → Optimization.SolverOutcome} {i : ι} :
    i ∈ commonOptimalCases s methods out ↔
      i ∈ s ∧ ∀ m ∈ methods, Optimization.IsOptimalOutcome (out m i) :=
  @Finset.mem_filter ι (fun i ↦ ∀ m ∈ methods, Optimization.IsOptimalOutcome (out m i))
    (Classical.decPred _) s i

theorem commonOptimalCases_subset (s : Finset ι) (methods : Finset σ)
    (out : σ → ι → Optimization.SolverOutcome) :
    commonOptimalCases s methods out ⊆ s :=
  @Finset.filter_subset ι (fun i ↦ ∀ m ∈ methods, Optimization.IsOptimalOutcome (out m i))
    (Classical.decPred _) s

theorem commonOptimalCases_subset_optimalCases {s : Finset ι} {methods : Finset σ}
    {out : σ → ι → Optimization.SolverOutcome} {m : σ} (hm : m ∈ methods) :
    commonOptimalCases s methods out ⊆ optimalCases s (out m) := by
  intro i hi
  obtain ⟨his, hall⟩ := mem_commonOptimalCases_iff.mp hi
  exact mem_optimalCases_iff.mpr ⟨his, hall m hm⟩

theorem card_commonOptimalCases_le_numOpt {s : Finset ι} {methods : Finset σ}
    {out : σ → ι → Optimization.SolverOutcome} {m : σ} (hm : m ∈ methods) :
    (commonOptimalCases s methods out).card ≤ numOpt s (out m) :=
  Finset.card_le_card (commonOptimalCases_subset_optimalCases hm)

theorem commonOptimalCases_antitone {s : Finset ι} {methods₁ methods₂ : Finset σ}
    (hsub : methods₁ ⊆ methods₂) (out : σ → ι → Optimization.SolverOutcome) :
    commonOptimalCases s methods₂ out ⊆ commonOptimalCases s methods₁ out := by
  intro i hi
  obtain ⟨his, hall⟩ := mem_commonOptimalCases_iff.mp hi
  exact mem_commonOptimalCases_iff.mpr ⟨his, fun m hm ↦ hall m (hsub hm)⟩

/-- Subset of benchmark instances in `s` where every method in `methods` requires at least
`threshold` iterations (such as `5000` iterations for large-scale MIPLIB instances). -/
noncomputable def largeScaleCases (s : Finset ι) (methods : Finset σ) (iters : σ → ι → ℝ)
    (threshold : ℝ) : Finset ι :=
  s.filter fun i ↦ ∀ m ∈ methods, threshold ≤ iters m i

theorem largeScaleCases_def (s : Finset ι) (methods : Finset σ) (iters : σ → ι → ℝ)
    (threshold : ℝ) :
    largeScaleCases s methods iters threshold =
      s.filter (fun i ↦ ∀ m ∈ methods, threshold ≤ iters m i) := rfl

@[simp, grind =] theorem mem_largeScaleCases_iff {s : Finset ι} {methods : Finset σ}
    {iters : σ → ι → ℝ} {threshold : ℝ} {i : ι} :
    i ∈ largeScaleCases s methods iters threshold ↔
      i ∈ s ∧ ∀ m ∈ methods, threshold ≤ iters m i :=
  Finset.mem_filter

theorem largeScaleCases_subset (s : Finset ι) (methods : Finset σ) (iters : σ → ι → ℝ)
    (threshold : ℝ) :
    largeScaleCases s methods iters threshold ⊆ s :=
  Finset.filter_subset _ _

/-- The four convergence behavior classes when comparing vanilla PDHG (`baseOut`) against online
preconditioned PDHG (`candOut`) under a fixed iteration limit: both reach optimality
(`bothOptimal`), only the baseline reaches optimality (`baseOnlyOptimal`), only the candidate
reaches optimality (`improvedToOptimal`), or neither reaches optimality (`bothHitLimit`). -/
inductive ConvergenceRegime : Type where
  | bothOptimal
  | baseOnlyOptimal
  | improvedToOptimal
  | bothHitLimit
  deriving DecidableEq

instance : Nontrivial ConvergenceRegime :=
  ⟨⟨.bothOptimal, .improvedToOptimal, ConvergenceRegime.noConfusion⟩⟩

/-- Classify a pair `(baseOut, candOut)` of baseline and online-preconditioned solver outcomes
according to whether each reaches `OPTIMAL` termination status (`Optimization.IsOptimalOutcome`).
-/
noncomputable def classifyConvergenceRegime
    (baseOut candOut : Optimization.SolverOutcome) : ConvergenceRegime := by
  classical
  exact if Optimization.IsOptimalOutcome baseOut then
    if Optimization.IsOptimalOutcome candOut then .bothOptimal else .baseOnlyOptimal
  else
    if Optimization.IsOptimalOutcome candOut then .improvedToOptimal else .bothHitLimit

@[simp, grind =] theorem classifyConvergenceRegime_optimal_optimal (t₁ t₂ : ℝ) :
    classifyConvergenceRegime (.optimal t₁) (.optimal t₂) = .bothOptimal := by
  simp [classifyConvergenceRegime]

theorem classifyConvergenceRegime_optimal_not_optimal (t : ℝ)
    {candOut : Optimization.SolverOutcome}
    (hcand : ¬ Optimization.IsOptimalOutcome candOut) :
    classifyConvergenceRegime (.optimal t) candOut = .baseOnlyOptimal := by
  rw [classifyConvergenceRegime]
  split_ifs <;> simp_all

theorem classifyConvergenceRegime_not_optimal_optimal {baseOut : Optimization.SolverOutcome}
    (hbase : ¬ Optimization.IsOptimalOutcome baseOut) (t : ℝ) :
    classifyConvergenceRegime baseOut (.optimal t) = .improvedToOptimal := by
  rw [classifyConvergenceRegime]
  split_ifs <;> simp_all

theorem classifyConvergenceRegime_not_optimal_not_optimal
    {baseOut candOut : Optimization.SolverOutcome}
    (hbase : ¬ Optimization.IsOptimalOutcome baseOut)
    (hcand : ¬ Optimization.IsOptimalOutcome candOut) :
    classifyConvergenceRegime baseOut candOut = .bothHitLimit := by
  rw [classifyConvergenceRegime]
  split_ifs; simp_all

theorem classifyConvergenceRegime_eq_bothOptimal_iff
    (baseOut candOut : Optimization.SolverOutcome) :
    classifyConvergenceRegime baseOut candOut = .bothOptimal ↔
      Optimization.IsOptimalOutcome baseOut ∧ Optimization.IsOptimalOutcome candOut := by
  rw [classifyConvergenceRegime]
  split_ifs <;> simp_all

theorem classifyConvergenceRegime_eq_baseOnlyOptimal_iff
    (baseOut candOut : Optimization.SolverOutcome) :
    classifyConvergenceRegime baseOut candOut = .baseOnlyOptimal ↔
      Optimization.IsOptimalOutcome baseOut ∧ ¬ Optimization.IsOptimalOutcome candOut := by
  rw [classifyConvergenceRegime]
  split_ifs <;> simp_all

theorem classifyConvergenceRegime_eq_improvedToOptimal_iff
    (baseOut candOut : Optimization.SolverOutcome) :
    classifyConvergenceRegime baseOut candOut = .improvedToOptimal ↔
      ¬ Optimization.IsOptimalOutcome baseOut ∧ Optimization.IsOptimalOutcome candOut := by
  rw [classifyConvergenceRegime]
  split_ifs <;> simp_all

theorem classifyConvergenceRegime_eq_bothHitLimit_iff
    (baseOut candOut : Optimization.SolverOutcome) :
    classifyConvergenceRegime baseOut candOut = .bothHitLimit ↔
      ¬ Optimization.IsOptimalOutcome baseOut ∧ ¬ Optimization.IsOptimalOutcome candOut := by
  rw [classifyConvergenceRegime]
  split_ifs <;> simp_all

/-- The four online preconditioning variants formed by toggling normalized online loss and
infrequent preconditioner updates (`NoNorm-Freq`, `Norm-Freq`, `NoNorm-Infreq`, `Norm-Infreq`). -/
inductive OnlinePrecondVariant : Type where
  | noNormFreq
  | normFreq
  | noNormInfreq
  | normInfreq
  deriving DecidableEq

instance : Nontrivial OnlinePrecondVariant :=
  ⟨⟨.noNormFreq, .normInfreq, OnlinePrecondVariant.noConfusion⟩⟩

/-- Whether an `OnlinePrecondVariant` normalizes online feedback gradients. -/
def OnlinePrecondVariant.usesNormalization : OnlinePrecondVariant → Bool
  | .noNormFreq => false
  | .normFreq => true
  | .noNormInfreq => false
  | .normInfreq => true

/-- Whether an `OnlinePrecondVariant` updates preconditioners infrequently (`φ > 1`). -/
def OnlinePrecondVariant.usesInfrequentUpdate : OnlinePrecondVariant → Bool
  | .noNormFreq => false
  | .normFreq => false
  | .noNormInfreq => true
  | .normInfreq => true

theorem onlinePrecondVariant_bijective_flags :
    Function.Bijective
      (fun v : OnlinePrecondVariant ↦ (v.usesNormalization, v.usesInfrequentUpdate)) := by
  refine ⟨fun a b hab ↦ ?_, fun ⟨b1, b2⟩ ↦ ?_⟩
  · cases a <;> cases b <;> simp_all [OnlinePrecondVariant.usesNormalization,
      OnlinePrecondVariant.usesInfrequentUpdate]
  · cases b1 <;> cases b2
    · exact ⟨.noNormFreq, rfl⟩
    · exact ⟨.noNormInfreq, rfl⟩
    · exact ⟨.normFreq, rfl⟩
    · exact ⟨.normInfreq, rfl⟩

end CaseCounts

/-! ### 3. Hyperparameter learning-rate grid selection and benchmark witnesses -/

section HyperparameterSelection

variable {ι κ : Type*}

/-- The candidate online learning-rate grid `{10⁻¹, 10⁻², 10⁻³}` used in vanilla PDHG experiments.
-/
noncomputable def simplePdlpLrGrid : Finset ℝ :=
  {(10 : ℝ)⁻¹ ^ 1, (10 : ℝ)⁻¹ ^ 2, (10 : ℝ)⁻¹ ^ 3}

theorem simplePdlpLrGrid_def :
    simplePdlpLrGrid = {(10 : ℝ)⁻¹ ^ 1, (10 : ℝ)⁻¹ ^ 2, (10 : ℝ)⁻¹ ^ 3} := rfl

theorem simplePdlpLrGrid_nonempty : simplePdlpLrGrid.Nonempty :=
  ⟨(10 : ℝ)⁻¹ ^ 1, Finset.mem_insert_self _ _⟩

theorem card_simplePdlpLrGrid : simplePdlpLrGrid.card = 3 := by
  rw [simplePdlpLrGrid_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> norm_num

/-- The candidate online learning-rate grid `{10⁻⁵, 10⁻⁶, 10⁻⁷}` used in GPU solver experiments.
-/
noncomputable def cuPdlpLrGrid : Finset ℝ :=
  {(10 : ℝ)⁻¹ ^ 5, (10 : ℝ)⁻¹ ^ 6, (10 : ℝ)⁻¹ ^ 7}

theorem cuPdlpLrGrid_def :
    cuPdlpLrGrid = {(10 : ℝ)⁻¹ ^ 5, (10 : ℝ)⁻¹ ^ 6, (10 : ℝ)⁻¹ ^ 7} := rfl

theorem cuPdlpLrGrid_nonempty : cuPdlpLrGrid.Nonempty :=
  ⟨(10 : ℝ)⁻¹ ^ 5, Finset.mem_insert_self _ _⟩

theorem card_cuPdlpLrGrid : cuPdlpLrGrid.card = 3 := by
  rw [cuPdlpLrGrid_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> norm_num

/-- Selects a learning rate from a nonempty finite grid `lrs` minimizing total iteration count
`∑ i ∈ s, iters lr i`. -/
noncomputable def selectBestLr (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) : κ :=
  Classical.choose (Finset.exists_min_image lrs (fun lr ↦ ∑ i ∈ s, iters lr i) hlr)

theorem selectBestLr_mem (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) :
    selectBestLr s lrs hlr iters ∈ lrs :=
  (Classical.choose_spec (Finset.exists_min_image lrs (fun lr ↦ ∑ i ∈ s, iters lr i) hlr)).1

theorem sum_selectBestLr_le (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) {lr : κ} (hlr_mem : lr ∈ lrs) :
    ∑ i ∈ s, iters (selectBestLr s lrs hlr iters) i ≤ ∑ i ∈ s, iters lr i :=
  (Classical.choose_spec
    (Finset.exists_min_image lrs (fun r ↦ ∑ i ∈ s, iters r i) hlr)).2 lr hlr_mem

theorem arithMean_selectBestLr_le (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) {lr : κ} (hlr_mem : lr ∈ lrs) :
    arithMean s (iters (selectBestLr s lrs hlr iters)) ≤ arithMean s (iters lr) :=
  div_le_div_of_nonneg_right (sum_selectBestLr_le s lrs hlr iters hlr_mem) (Nat.cast_nonneg _)

/-- On a single instance `i`, `selectBestLr {i} lrs hlr iters` also minimizes `sgm10` over `lrs`.
-/
theorem sgm10_selectBestLr_le (i : ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) {lr : κ} (hlr_mem : lr ∈ lrs) :
    sgm10 {i} (iters (selectBestLr {i} lrs hlr iters)) ≤ sgm10 {i} (iters lr) := by
  rw [sgm10_singleton, sgm10_singleton]
  simpa using sum_selectBestLr_le {i} lrs hlr iters hlr_mem

/-- Selects a learning rate from a nonempty finite grid `lrs` minimizing `sgm10 s (iters lr)`. -/
noncomputable def selectBestLrSgm10 (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) : κ :=
  Classical.choose (Finset.exists_min_image lrs (fun lr ↦ sgm10 s (iters lr)) hlr)

theorem selectBestLrSgm10_mem (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) :
    selectBestLrSgm10 s lrs hlr iters ∈ lrs :=
  (Classical.choose_spec (Finset.exists_min_image lrs (fun lr ↦ sgm10 s (iters lr)) hlr)).1

theorem sgm10_selectBestLrSgm10_le (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) {lr : κ} (hlr_mem : lr ∈ lrs) :
    sgm10 s (iters (selectBestLrSgm10 s lrs hlr iters)) ≤ sgm10 s (iters lr) :=
  (Classical.choose_spec
    (Finset.exists_min_image lrs (fun r ↦ sgm10 s (iters r)) hlr)).2 lr hlr_mem

/-- Per-instance online learning-rate selection: for each benchmark instance `i`, selects the
learning rate in `lrs` minimizing iteration count on `{i}`. -/
noncomputable def perInstanceBestLr (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) (i : ι) : κ :=
  selectBestLr {i} lrs hlr iters

theorem perInstanceBestLr_def (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) (i : ι) :
    perInstanceBestLr lrs hlr iters i = selectBestLr {i} lrs hlr iters := rfl

theorem perInstanceBestLr_mem (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) (i : ι) :
    perInstanceBestLr lrs hlr iters i ∈ lrs :=
  selectBestLr_mem {i} lrs hlr iters

/-- Per-instance learning-rate tuning attains the virtual best iteration count
`Optimization.virtualBestTime` on every instance `i`. -/
theorem iters_perInstanceBestLr_eq_virtualBestTime (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) (i : ι) :
    iters (perInstanceBestLr lrs hlr iters i) i =
      Optimization.virtualBestTime lrs hlr (fun lr ↦ iters lr i) := by
  refine le_antisymm ?_
    (Optimization.virtualBestTime_le hlr _ (perInstanceBestLr_mem lrs hlr iters i))
  rw [Optimization.le_virtualBestTime_iff hlr]
  intro lr hlr_mem
  simpa [perInstanceBestLr] using sum_selectBestLr_le {i} lrs hlr iters hlr_mem

/-- Per-instance learning-rate tuning achieves total iteration count at most that of any fixed
learning rate `lr ∈ lrs`. -/
theorem sum_perInstanceBestLr_le (s : Finset ι) (lrs : Finset κ) (hlr : lrs.Nonempty)
    (iters : κ → ι → ℝ) {lr : κ} (hlr_mem : lr ∈ lrs) :
    ∑ i ∈ s, iters (perInstanceBestLr lrs hlr iters i) i ≤ ∑ i ∈ s, iters lr i := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [iters_perInstanceBestLr_eq_virtualBestTime lrs hlr iters i]
  exact Optimization.virtualBestTime_le hlr (fun r ↦ iters r i) hlr_mem

/-- When no single learning rate in `lrs` dominates across all instances in `s`, per-instance
learning-rate selection achieves strictly smaller total iterations than every fixed `lr ∈ lrs`. -/
theorem sum_perInstanceBestLr_lt_of_no_dominant {s : Finset ι} {lrs : Finset κ}
    (hlr : lrs.Nonempty) {iters : κ → ι → ℝ}
    (hnd : ∀ lr ∈ lrs, ∃ i ∈ s, ∃ lr' ∈ lrs, iters lr' i < iters lr i)
    {lr : κ} (hlr_mem : lr ∈ lrs) :
    ∑ i ∈ s, iters (perInstanceBestLr lrs hlr iters i) i < ∑ i ∈ s, iters lr i := by
  have hEq :
      ∑ i ∈ s, iters (perInstanceBestLr lrs hlr iters i) i =
        ∑ i ∈ s, Optimization.virtualBestTime lrs hlr (fun r ↦ iters r i) :=
    Finset.sum_congr rfl fun i _ ↦ iters_perInstanceBestLr_eq_virtualBestTime lrs hlr iters i
  rw [hEq]
  exact Optimization.sum_virtualBestTime_lt_sum_of_no_dominant hlr hnd hlr_mem

/-- When no single learning rate in `lrs` dominates across all instances in `s`, per-instance
learning-rate selection achieves strictly smaller `SGM10` than every fixed learning rate
`lr ∈ lrs`. -/
theorem sgm10_perInstanceBestLr_lt_of_no_dominant {s : Finset ι} {lrs : Finset κ}
    (hlr : lrs.Nonempty) {iters : κ → ι → ℝ}
    (hnonneg : ∀ lr ∈ lrs, ∀ i ∈ s, 0 ≤ iters lr i)
    (hnd : ∀ lr ∈ lrs, ∃ i ∈ s, ∃ lr' ∈ lrs, iters lr' i < iters lr i)
    {lr : κ} (hlr_mem : lr ∈ lrs) :
    sgm10 s (fun i ↦ iters (perInstanceBestLr lrs hlr iters i) i) < sgm10 s (iters lr) := by
  have hle : ∀ i ∈ s, iters (perInstanceBestLr lrs hlr iters i) i ≤ iters lr i := by
    intro i _
    rw [iters_perInstanceBestLr_eq_virtualBestTime lrs hlr iters i]
    exact Optimization.virtualBestTime_le hlr (fun r ↦ iters r i) hlr_mem
  have hpos : ∀ i ∈ s, 0 < iters (perInstanceBestLr lrs hlr iters i) i + 10 := by
    intro i hi
    have h0 :=
      hnonneg (perInstanceBestLr lrs hlr iters i) (perInstanceBestLr_mem lrs hlr iters i) i hi
    linarith
  obtain ⟨i₀, hi₀, hlt₀⟩ := Optimization.exists_virtualBestTime_lt_of_no_dominant hlr hnd hlr_mem
  rw [← iters_perInstanceBestLr_eq_virtualBestTime lrs hlr iters i₀] at hlt₀
  exact sgm10_lt_of_lt hpos hle ⟨i₀, hi₀, hlt₀⟩

/-- On two instances, minimizing total iterations (`selectBestLr`) and minimizing `SGM10`
(`selectBestLrSgm10`) can select distinct learning rates. -/
theorem exists_selectBestLr_ne_selectBestLrSgm10_fin_two :
    ∃ (lrs : Finset (Fin 2)) (hlr : lrs.Nonempty) (iters : Fin 2 → Fin 2 → ℝ),
      selectBestLr Finset.univ lrs hlr iters ≠ selectBestLrSgm10 Finset.univ lrs hlr iters := by
  let lrs : Finset (Fin 2) := Finset.univ
  have hlr : lrs.Nonempty := Finset.univ_nonempty
  let iters : Fin 2 → Fin 2 → ℝ := fun lr i ↦
    if lr = 0 then (if i = 0 then 0 else 100) else (if i = 0 then 30 else 69)
  refine ⟨lrs, hlr, iters, fun hEq ↦ ?_⟩
  have hsum := sum_selectBestLr_le (Finset.univ : Finset (Fin 2)) lrs hlr iters (Finset.mem_univ 1)
  have hsgm := sgm10_selectBestLrSgm10_le (Finset.univ : Finset (Fin 2)) lrs hlr iters
    (Finset.mem_univ 0)
  rw [hEq] at hsum
  rcases Fin.exists_fin_two.mp ⟨selectBestLrSgm10 Finset.univ lrs hlr iters, rfl⟩ with h0 | h1
  · rw [h0] at hsum
    simp [iters, Fin.sum_univ_two] at hsum
    norm_num at hsum
  · rw [h1] at hsgm
    have hprod0 : ∏ i : Fin 2, (iters 0 i + 10) = 1100 := by
      simp [iters, Fin.prod_univ_two]; norm_num
    have hprod1 : ∏ i : Fin 2, (iters 1 i + 10) = 3160 := by
      simp [iters, Fin.prod_univ_two]; norm_num
    have hlt_sgm : sgm10 (Finset.univ : Finset (Fin 2)) (iters 0) <
        sgm10 (Finset.univ : Finset (Fin 2)) (iters 1) := by
      rw [sgm10_def, shiftedGeomMean_def, sgm10_def, shiftedGeomMean_def, hprod0, hprod1]
      exact sub_lt_sub_right (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)) 10
    exact not_lt_of_ge hsgm hlt_sgm

private theorem sgm10_fin3_cube_eq {f : Fin 3 → ℝ} {a b c v : ℝ} (hv : 0 ≤ v)
    (h0 : f 0 + 10 = a) (h1 : f 1 + 10 = b) (h2 : f 2 + 10 = c)
    (hprod : a * b * c = v ^ 3) :
    sgm10 Finset.univ f = v - 10 := by
  rw [sgm10_def, shiftedGeomMean_def, Fin.prod_univ_three, h0, h1, h2, hprod]
  have hcard : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
  rw [hcard, ← Real.rpow_natCast v 3, ← Real.rpow_mul hv]
  norm_num

/-- Non-degenerate `Fin 3` benchmark witness showing strict separation
`geomMean s f < sgm10 s f < arithMean s f` with strictly positive entries `f = ![2, 8, 17]`. -/
theorem fin3_geomMean_lt_sgm10_witness :
    ∃ f : Fin 3 → ℝ, (∀ i, 0 < f i) ∧
      geomMean Finset.univ f < sgm10 Finset.univ f ∧
      sgm10 Finset.univ f < arithMean Finset.univ f := by
  let f : Fin 3 → ℝ := ![2, 8, 17]
  have hf_pos : ∀ i, 0 < f i := fun i ↦ by fin_cases i <;> simp [f]
  have hgm : geomMean Finset.univ f < 7 := by
    rw [geomMean_eq_prod_rpow, Fin.prod_univ_three]
    have hcard : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
    have hprod : f 0 * f 1 * f 2 = 272 := by simp [f]; norm_num
    rw [hprod, hcard]
    calc
      (272 : ℝ) ^ (1 / (3 : ℝ)) < ((7 : ℝ) ^ 3) ^ (1 / (3 : ℝ)) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 7 := by rw [← Real.rpow_natCast 7 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsgm : sgm10 Finset.univ f = 8 := by
    have h := sgm10_fin3_cube_eq (f := f) (a := 12) (b := 18) (c := 27) (v := 18) (by norm_num)
      (by simp [f]; norm_num) (by simp [f]; norm_num) (by simp [f]; norm_num) (by norm_num)
    linarith
  have harith : arithMean Finset.univ f = 9 := by
    rw [arithMean_def, Fin.sum_univ_three]; simp [f]; norm_num
  refine ⟨f, hf_pos, ?_, ?_⟩ <;> linarith

/-- Non-degenerate `Fin 3` benchmark comparison witness: comparing baseline `base = ![14, 26, 44]`
(`SGM10 = 26`, `Mean = 28`) against candidate `cand = ![2, 8, 17]` (`SGM10 = 8`, `Mean = 9`),
exhibiting `3` improved cases, `0` tied or worsened cases, strict `SGM10` reduction, and
aggregate relative speedup `> 1`. -/
theorem fin3_sgm10_witness :
    ∃ base cand : Fin 3 → ℝ,
      (∀ i, 0 < base i) ∧ (∀ i, 0 < cand i) ∧
      (improvedCases Finset.univ base cand).card = 3 ∧
      (tiedCases Finset.univ base cand).card = 0 ∧
      (worsenedCases Finset.univ base cand).card = 0 ∧
      sgm10 Finset.univ cand = 8 ∧
      sgm10 Finset.univ base = 26 ∧
      sgm10 Finset.univ cand < sgm10 Finset.univ base ∧
      1 < Optimization.relativeSpeedup (sgm10 Finset.univ base) (sgm10 Finset.univ cand) := by
  let base : Fin 3 → ℝ := ![14, 26, 44]
  let cand : Fin 3 → ℝ := ![2, 8, 17]
  have hbase_pos : ∀ i, 0 < base i := fun i ↦ by fin_cases i <;> simp [base]
  have hcand_pos : ∀ i, 0 < cand i := fun i ↦ by fin_cases i <;> simp [cand]
  have himp_univ : improvedCases Finset.univ base cand = Finset.univ := by
    ext i; fin_cases i <;> simp [base, cand] <;> norm_num
  have himp_card : (improvedCases Finset.univ base cand).card = 3 := by
    rw [himp_univ, Finset.card_fin]
  have hpart := card_improvedCases_add_tiedCases_add_worsenedCases Finset.univ base cand
  rw [himp_card, Finset.card_fin] at hpart
  have htie_card : (tiedCases Finset.univ base cand).card = 0 := by omega
  have hwors_card : (worsenedCases Finset.univ base cand).card = 0 := by omega
  have hsgm_cand : sgm10 Finset.univ cand = 8 := by
    have h := sgm10_fin3_cube_eq (f := cand) (a := 12) (b := 18) (c := 27) (v := 18) (by norm_num)
      (by simp [cand]; norm_num) (by simp [cand]; norm_num) (by simp [cand]; norm_num) (by norm_num)
    linarith
  have hsgm_base : sgm10 Finset.univ base = 26 := by
    have h := sgm10_fin3_cube_eq (f := base) (a := 24) (b := 36) (c := 54) (v := 36) (by norm_num)
      (by simp [base]; norm_num) (by simp [base]; norm_num) (by simp [base]; norm_num) (by norm_num)
    linarith
  have hlt : sgm10 Finset.univ cand < sgm10 Finset.univ base := by linarith
  have hspd : 1 < Optimization.relativeSpeedup (sgm10 Finset.univ base) (sgm10 Finset.univ cand) :=
    (one_lt_relativeSpeedup_sgm10_iff (by linarith)).mpr hlt
  exact ⟨base, cand, hbase_pos, hcand_pos, himp_card, htie_card, hwors_card,
    hsgm_cand, hsgm_base, hlt, hspd⟩

/-- Non-degenerate `Fin 3` witness for learning-rate selection over `cuPdlpLrGrid`
`{10⁻⁵, 10⁻⁶, 10⁻⁷}`: `selectBestLr` selects `10⁻⁶` with strictly smaller total iterations and
`SGM10` than `10⁻⁵` and `10⁻⁷`. -/
theorem fin3_selectBestLr_witness :
    ∃ iters : ℝ → Fin 3 → ℝ,
      let best := selectBestLr Finset.univ cuPdlpLrGrid cuPdlpLrGrid_nonempty iters
      best = (10 : ℝ)⁻¹ ^ 6 ∧
      ∑ i : Fin 3, iters best i = 600 ∧
      sgm10 Finset.univ (iters best) < sgm10 Finset.univ (iters ((10 : ℝ)⁻¹ ^ 5)) ∧
      sgm10 Finset.univ (iters best) < sgm10 Finset.univ (iters ((10 : ℝ)⁻¹ ^ 7)) := by
  let lr5 : ℝ := (10 : ℝ)⁻¹ ^ 5
  let lr6 : ℝ := (10 : ℝ)⁻¹ ^ 6
  let lr7 : ℝ := (10 : ℝ)⁻¹ ^ 7
  let iters : ℝ → Fin 3 → ℝ := fun lr _ ↦
    if lr = lr6 then 200 else if lr = lr5 then 300 else 400
  have hmem :
      selectBestLr Finset.univ cuPdlpLrGrid cuPdlpLrGrid_nonempty iters ∈
        ({lr5, lr6, lr7} : Finset ℝ) :=
    selectBestLr_mem Finset.univ cuPdlpLrGrid cuPdlpLrGrid_nonempty iters
  have h6mem : lr6 ∈ cuPdlpLrGrid := by simp [cuPdlpLrGrid_def, lr6]
  have hsum_le :
      ∑ i : Fin 3, iters (selectBestLr Finset.univ cuPdlpLrGrid cuPdlpLrGrid_nonempty iters) i ≤
        ∑ i : Fin 3, iters lr6 i :=
    sum_selectBestLr_le Finset.univ cuPdlpLrGrid cuPdlpLrGrid_nonempty iters h6mem
  have hbest_eq :
      selectBestLr Finset.univ cuPdlpLrGrid cuPdlpLrGrid_nonempty iters = lr6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exfalso; rw [h] at hsum_le; simp [iters] at hsum_le; norm_num at hsum_le
    · exact h
    · exfalso; rw [h] at hsum_le; simp [iters] at hsum_le; norm_num at hsum_le
  have h6 : sgm10 (Finset.univ : Finset (Fin 3)) (iters lr6) = 200 := by
    simpa [iters] using
      sgm10_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
        (c := 200) (by norm_num)
  dsimp only
  refine ⟨iters, hbest_eq, ?_, ?_, ?_⟩
  · rw [hbest_eq]; simp [iters]; norm_num
  · rw [hbest_eq]
    change sgm10 (Finset.univ : Finset (Fin 3)) (iters lr6) <
      sgm10 (Finset.univ : Finset (Fin 3)) (iters lr5)
    have h5 : sgm10 (Finset.univ : Finset (Fin 3)) (iters lr5) = 300 := by
      have hcongr : sgm10 (Finset.univ : Finset (Fin 3)) (iters lr5) =
          sgm10 (Finset.univ : Finset (Fin 3)) (fun _ ↦ 300) :=
        sgm10_congr fun _ _ ↦ by dsimp only [iters]; split_ifs <;> simp_all [lr5, lr6]
      rw [hcongr]
      exact sgm10_const Finset.univ_nonempty (by norm_num)
    linarith
  · rw [hbest_eq]
    change sgm10 (Finset.univ : Finset (Fin 3)) (iters lr6) <
      sgm10 (Finset.univ : Finset (Fin 3)) (iters lr7)
    have h7 : sgm10 (Finset.univ : Finset (Fin 3)) (iters lr7) = 400 := by
      have hcongr : sgm10 (Finset.univ : Finset (Fin 3)) (iters lr7) =
          sgm10 (Finset.univ : Finset (Fin 3)) (fun _ ↦ 400) :=
        sgm10_congr fun _ _ ↦ by dsimp only [iters]; split_ifs <;> simp_all [lr5, lr6, lr7]
      rw [hcongr]
      exact sgm10_const Finset.univ_nonempty (by norm_num)
    linarith

/-- Non-degenerate `Fin 3` witness for `#Opt`, `commonOptimalCases`, `largeScaleCases`, and
`ConvergenceRegime` across three benchmark instances: one solved by both methods (`bothOptimal`),
one solved only by the online-preconditioned method (`improvedToOptimal`), and one hitting the
iteration limit for both (`bothHitLimit`). -/
theorem fin3_optimalCases_witness :
    ∃ (out : Bool → Fin 3 → Optimization.SolverOutcome) (iters : Bool → Fin 3 → ℝ),
      numOpt Finset.univ (out false) = 1 ∧
      numOpt Finset.univ (out true) = 2 ∧
      (commonOptimalCases Finset.univ Finset.univ out).card = 1 ∧
      (largeScaleCases Finset.univ Finset.univ iters 5000).card = 2 ∧
      classifyConvergenceRegime (out false 0) (out true 0) = .bothOptimal ∧
      classifyConvergenceRegime (out false 1) (out true 1) = .improvedToOptimal ∧
      classifyConvergenceRegime (out false 2) (out true 2) = .bothHitLimit := by
  let out : Bool → Fin 3 → Optimization.SolverOutcome := fun cand i ↦
    if i = 0 then .optimal (if cand then 1.2 else 2.5)
    else if i = 1 then (if cand then .optimal 8.0 else .timeout)
    else .timeout
  let iters : Bool → Fin 3 → ℝ := fun cand i ↦
    if i = 0 then (if cand then 800 else 1200)
    else if i = 1 then (if cand then 6500 else 50000)
    else 50000
  have hopt_base : optimalCases Finset.univ (out false) = {0} := by
    ext i; fin_cases i <;> simp [out]
  have hopt_cand : optimalCases Finset.univ (out true) = {0, 1} := by
    ext i; fin_cases i <;> simp [out]
  have hcomm : commonOptimalCases Finset.univ Finset.univ out = {0} := by
    ext i; fin_cases i <;> simp [out]
  have hlarge : largeScaleCases Finset.univ Finset.univ iters 5000 = {1, 2} := by
    ext i; fin_cases i <;> simp [iters] <;> norm_num
  refine ⟨out, iters, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [numOpt_def, hopt_base, Finset.card_singleton]
  · rw [numOpt_def, hopt_cand]; simp
  · rw [hcomm, Finset.card_singleton]
  · rw [hlarge]; simp
  · simp [classifyConvergenceRegime, out]
  · simp [classifyConvergenceRegime, out]
  · simp [classifyConvergenceRegime, out]

end HyperparameterSelection

end Papers.arxiv_2506_17650
