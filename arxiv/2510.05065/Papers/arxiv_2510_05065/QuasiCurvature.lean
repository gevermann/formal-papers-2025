module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.IntroConservation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathcal{PT}$-Structure of Deformed Curvature and the Square Wilson Loop

Formalizes the introductory part of Section 2 (`\label{Se2}`) and the $\mathcal{PT}$-covariance
of the quasi-KdV equation (`E33`, `E35`) in `arXiv:2510.05065v1`, including Abelian Green's
theorem (`E27A`, `E27B`), the square Wilson loop decomposition (`E77`), and counterexamples to
`E80` (both algebraic and for the genuine KdV Lax pair on a smooth $\mathcal{PT}$-even Gaussian).

## Main declarations

- `ptZeroCurvature_eq_ptField_zeroCurvature`, `ptZeroCurvature_eq_of_ptOdd`,
  `ptField_anomaly_of_ptOdd`: $\mathcal{PT}$-invariance of the curvature anomaly
  $\mathcal{Y}^{\mathcal{PT}} M^{\mathcal{PT}} = \mathcal{Y} M$ for a $\mathcal{PT}$-odd
  deformed Lax pair (`E32`, `Eq8`).
- `squareLoopIntegral_eq_neg_double_integral_zeroCurvature_of_comm`: rectangular Stokes / Green's
  theorem relating $\oint_\Gamma (A\,dx + B\,dt)$ to $-\iint F_{tx}\,dx\,dt$ for commuting
  connections (`E27A`, `E27B`).
- `squareLoopIntegral_eq_half_intervals`, `squareLoopIntegral_eq_zero_of_even_reflection`,
  `exists_ptOdd_squareLoopIntegral_ne_zero`, `exists_kdvLax_ptOdd_squareLoopIntegral_ne_zero`:
  rectangular Wilson loop line integral (`E77`), half-interval decomposition, vanishing under
  space-time reflection symmetry, and counterexamples to `E80` (including the KdV Lax pair for
  $u(x, t) = e^{-x^2}$).
- `ptScalar_quasiKdVResidual`, `isPTOddScalar_anomaly_of_quasiKdV_ptEven`,
  `isPTOddField_M_of_anomaly_ptOdd`: $\mathcal{PT}$-covariance of the quasi-KdV equation and
  $\mathcal{PT}$-oddness of the anomaly $\mathcal{Y}$ and Lie-algebra element $M$ (`E33`, `E35`).

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Section 2
  (`\label{Se2}`, lines 193–230, equations `E32`, `Eq8`, `E27A`, `E27B`, `E77`, `E80`, `E33`,
  `E35`).

## Formalization notes

- `E80` misidentifies $A(-x, -\tau)$ with $A^{\mathcal{PT}}(x, -\tau)$ in the half-interval
  decomposition of the square Wilson loop; `exists_ptOdd_squareLoopIntegral_ne_zero` and
  `exists_kdvLax_ptOdd_squareLoopIntegral_ne_zero` provide explicit $\mathcal{PT}$-odd Lax pairs
  (including the genuine KdV Lax pair for $u(x, t) = e^{-x^2}$) with nonzero loop integral.
-/

namespace Papers.arxiv_2510_05065

open Complex Matrix MeasureTheory intervalIntegral
open scoped ContDiff

public section

/-! ### Algebraic and differential properties of $\mathcal{PT}$ -/

private lemma ptMat_entry (M : Mat2) (i j : Fin 2) :
    ptMat M i j = (if i = j then (1 : ℂ) else -1) * star (M i j) := by
  rw [ptMat_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]

private lemma ptMat_add (A B : Mat2) : ptMat (A + B) = ptMat A + ptMat B := by
  ext i j
  rw [Matrix.add_apply, ptMat_entry, ptMat_entry, ptMat_entry]
  simp [mul_add]

private lemma ptMat_sub (A B : Mat2) : ptMat (A - B) = ptMat A - ptMat B := by
  ext i j
  rw [Matrix.sub_apply, ptMat_entry, ptMat_entry, ptMat_entry]
  simp [mul_sub]

private lemma ptMat_mul (A B : Mat2) : ptMat (A * B) = ptMat A * ptMat B := by
  ext i j
  rw [ptMat_entry, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    ptMat_entry, ptMat_entry, ptMat_entry, ptMat_entry]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma ptMat_lieBracket (A B : Mat2) :
    ptMat (lieBracket A B) = lieBracket (ptMat A) (ptMat B) := by
  rw [lieBracket_def, lieBracket_def, ptMat_sub, ptMat_mul, ptMat_mul]

private lemma ptMat_smul (c : ℂ) (M : Mat2) : ptMat (c • M) = star c • ptMat M := by
  ext i j
  rw [ptMat_entry, Matrix.smul_apply, Matrix.smul_apply, ptMat_entry, smul_eq_mul, smul_eq_mul]
  simp only [star_mul]
  ring

private lemma ptMat_sigmaPlus_local : ptMat sigmaPlus = -sigmaPlus := by
  ext i j
  rw [ptMat_entry]
  fin_cases i <;> fin_cases j <;> simp

private lemma ptMat_sigmaMinus_local : ptMat sigmaMinus = -sigmaMinus := by
  ext i j
  rw [ptMat_entry]
  fin_cases i <;> fin_cases j <;> simp

private lemma ptMat_sigmaZ_local : ptMat sigmaZ = sigmaZ := by
  ext i j
  rw [ptMat_entry]
  fin_cases i <;> fin_cases j <;> simp

private lemma deriv_star_comp_neg_uncond (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ star (f (-y))) x = -star (deriv f (-x)) := by
  have h1 := iteratedDeriv_pt_line 1 f x
  rw [iteratedDeriv_one, iteratedDeriv_one] at h1
  simpa using h1

private lemma fieldDerivX_ptField {B : ℝ → ℝ → Mat2} {x t : ℝ} :
    fieldDerivX (ptField B) x t = -ptMat (fieldDerivX B (-x) (-t)) := by
  ext i j
  have hfun : (fun y ↦ ptField B y t i j) =
      fun y ↦ (if i = j then (1 : ℂ) else -1) * star (B (-y) (-t) i j) := by
    funext y
    rw [ptField_apply, ptMat_entry]
  have hdx := deriv_star_comp_neg_uncond (fun y ↦ B y (-t) i j) x
  rw [fieldDerivX_apply, Matrix.neg_apply, hfun, deriv_const_mul_field, hdx,
    ptMat_entry, fieldDerivX_apply]
  ring

private lemma fieldDerivT_ptField {A : ℝ → ℝ → Mat2} {x t : ℝ} :
    fieldDerivT (ptField A) x t = -ptMat (fieldDerivT A (-x) (-t)) := by
  ext i j
  have hfun : (fun s ↦ ptField A x s i j) =
      fun s ↦ (if i = j then (1 : ℂ) else -1) * star (A (-x) (-s) i j) := by
    funext s
    rw [ptField_apply, ptMat_entry]
  have hdt := deriv_star_comp_neg_uncond (fun s ↦ A (-x) s i j) t
  rw [fieldDerivT_apply, Matrix.neg_apply, hfun, deriv_const_mul_field, hdt,
    ptMat_entry, fieldDerivT_apply]
  ring

/-! ### Quasi-curvature $\mathcal{PT}$-structure (`E32`, `Eq8`) -/

/-- $\mathcal{PT}$-covariance of the zero-curvature form:
$F^{\mathcal{PT}}_{tx} = (F_{tx})^{\mathcal{PT}}$ (`Eq3`, `Eq8`). -/
theorem ptZeroCurvature_eq_ptField_zeroCurvature (A B : ℝ → ℝ → Mat2) (x t : ℝ) :
    ptZeroCurvature A B x t = ptField (zeroCurvature A B) x t := by
  rw [ptZeroCurvature_def, fieldDerivT_ptField, fieldDerivX_ptField,
    ptField_apply, ptField_apply, ← ptMat_lieBracket]
  simp only [ptField_apply, zeroCurvature_def, ptMat_add, ptMat_sub]
  abel

/-- When the Lax pair $(A, B)$ is $\mathcal{PT}$-odd, $F^{\mathcal{PT}}_{tx} = F_{tx}$ (`Eq8`). -/
theorem ptZeroCurvature_eq_of_ptOdd {A B : ℝ → ℝ → Mat2}
    (hA_odd : IsPTOddField A) (hB_odd : IsPTOddField B) (x t : ℝ) :
    ptZeroCurvature A B x t = zeroCurvature A B x t := by
  have hAfun : ptField A = fun y s ↦ -A y s := funext fun y ↦ funext (hA_odd y)
  have hBfun : ptField B = fun y s ↦ -B y s := funext fun y ↦ funext (hB_odd y)
  have hdA : fieldDerivT (ptField A) x t = -fieldDerivT A x t := by
    ext i j
    rw [hAfun, fieldDerivT_apply, Matrix.neg_apply, fieldDerivT_apply]
    have hneg : (fun s ↦ (-A x s) i j) = fun s ↦ (-1 : ℂ) * A x s i j := funext fun _ ↦ by simp
    rw [hneg, deriv_const_mul_field]
    ring
  have hdB : fieldDerivX (ptField B) x t = -fieldDerivX B x t := by
    ext i j
    rw [hBfun, fieldDerivX_apply, Matrix.neg_apply, fieldDerivX_apply]
    have hneg : (fun y ↦ (-B y t) i j) = fun y ↦ (-1 : ℂ) * B y t i j := funext fun _ ↦ by simp
    rw [hneg, deriv_const_mul_field]
    ring
  rw [ptZeroCurvature_def, hdA, hdB, hA_odd x t, hB_odd x t, zeroCurvature_def]
  simp only [lieBracket_def, neg_neg, neg_mul, mul_neg]
  abel

/-- For a $\mathcal{PT}$-odd deformed Lax pair $(A_d, B_d)$ with curvature anomaly
$F_{d,tx} = \mathcal{Y} M$, the anomaly product is $\mathcal{PT}$-even:
$\mathcal{Y}^{\mathcal{PT}} M^{\mathcal{PT}} = \mathcal{Y} M$ (`E32`, `Eq8`). -/
theorem ptField_anomaly_of_ptOdd {Ad Bd M : ℝ → ℝ → Mat2} {Y : ℝ → ℝ → ℂ}
    (hcurv : ∀ x t : ℝ, zeroCurvature Ad Bd x t = Y x t • M x t)
    (hAd_odd : IsPTOddField Ad) (hBd_odd : IsPTOddField Bd)
    (x t : ℝ) :
    ptScalar Y x t • ptField M x t = Y x t • M x t := by
  calc
    ptScalar Y x t • ptField M x t = ptField (fun y s ↦ Y y s • M y s) x t := by
      simp [ptField_apply, ptScalar_apply, ptMat_smul]
    _ = ptField (zeroCurvature Ad Bd) x t := by
      simp [ptField_apply, hcurv (-x) (-t)]
    _ = ptZeroCurvature Ad Bd x t :=
      (ptZeroCurvature_eq_ptField_zeroCurvature Ad Bd x t).symm
    _ = zeroCurvature Ad Bd x t := ptZeroCurvature_eq_of_ptOdd hAd_odd hBd_odd x t
    _ = Y x t • M x t := hcurv x t

/-! ### Abelian rectangular Stokes / Green's theorem (`E27A`, `E27B`) -/

private lemma intervalIntegral_swap_of_joint_continuous {f : ℝ → ℝ → ℂ}
    (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) (a b c d : ℝ) :
    (∫ t in c..d, ∫ x in a..b, f x t) = ∫ x in a..b, ∫ t in c..d, f x t := by
  have h_ioc : ∀ u v : ℝ,
      (∫ t in Set.Ioc u v, ∫ x in a..b, f x t) = ∫ x in a..b, ∫ t in Set.Ioc u v, f x t := by
    intro u v
    let K : Set (ℝ × ℝ) := Set.Icc (min a b) (max a b) ×ˢ Set.Icc (min u v) (max u v)
    have hK_int : IntegrableOn (Function.uncurry f) K (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub : Set.uIoc a b ×ˢ Set.Ioc u v ⊆ K :=
      Set.prod_mono Set.uIoc_subset_uIcc
        fun _ hp ↦ ⟨le_trans (min_le_left u v) hp.1.le, le_trans hp.2 (le_max_right u v)⟩
    have hint : Integrable (Function.uncurry f)
        ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.Ioc u v))) := by
      rw [Measure.prod_restrict]
      exact hK_int.mono_set hsub
    exact (MeasureTheory.intervalIntegral_integral_swap hint).symm
  rw [intervalIntegral, intervalIntegral, h_ioc c d, h_ioc d c]
  have h_int_uv : ∀ u v : ℝ,
      IntervalIntegrable (fun x ↦ ∫ t in Set.Ioc u v, f x t) volume a b := by
    intro u v
    have hcont : Continuous (fun x ↦ ∫ t in u..v, f x t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf u v
    have hsub_cont : Continuous (fun x ↦ ∫ t in Set.Ioc u v, f x t) := by
      rcases le_total u v with huv | huv
      · have heq : (fun x ↦ ∫ t in Set.Ioc u v, f x t) = fun x ↦ ∫ t in u..v, f x t :=
          funext fun x ↦ (intervalIntegral.integral_of_le huv).symm
        rwa [heq]
      · have hemp : Set.Ioc u v = ∅ := Set.Ioc_eq_empty (not_lt.mpr huv)
        have heq : (fun x ↦ ∫ t in Set.Ioc u v, f x t) = fun _ ↦ 0 := by
          ext x
          rw [hemp, setIntegral_empty]
        rw [heq]
        exact continuous_const
    exact hsub_cont.intervalIntegrable a b
  rw [← intervalIntegral.integral_sub (h_int_uv c d) (h_int_uv d c)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rfl

/-- **Abelian rectangular Stokes / Green's theorem (`E27A`, `E27B`)**: when $A, B$ are $C^1$ in
$(x, t)$ and commute pointwise ($[A, B] = 0$), the oriented boundary line integral around
$[-L, L] \times [-\tau, \tau]$ equals minus the double area integral of $F_{tx}$:
$\oint_\Gamma (A\,dx + B\,dt) = -\int_{-\tau}^\tau \int_{-L}^L F_{tx}(x, t)\,dx\,dt$. -/
theorem squareLoopIntegral_eq_neg_double_integral_zeroCurvature_of_comm
    {A B : ℝ → ℝ → Mat2}
    (hA : ∀ i j : Fin 2, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ A p.1 p.2 i j))
    (hB : ∀ i j : Fin 2, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ B p.1 p.2 i j))
    (hcomm : ∀ x t : ℝ, lieBracket (A x t) (B x t) = 0)
    (L tau : ℝ) (i j : Fin 2) :
    squareLoopIntegral A B L tau i j =
      -∫ t in (-tau)..tau, ∫ x in (-L)..L, zeroCurvature A B x t i j := by
  have ha_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ A p.1 p.2 i j) := hA i j
  have hb_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ B p.1 p.2 i j) := hB i j
  have ha_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2 i j) := ha_c1.continuous
  have hb_cont : Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2 i j) := hb_c1.continuous
  have ha_t_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ A p.1 s i j) p.2) :=
    (contDiff_partial_t (w := fun x t ↦ A x t i j) (n := 0) (by simpa using ha_c1)).continuous
  have hb_x_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ B y p.2 i j) p.1) :=
    (contDiff_partial_x (w := fun x t ↦ B x t i j) (n := 0) (by simpa using hb_c1)).continuous
  have h_ftc_A : ∀ x : ℝ,
      (∫ t in (-tau)..tau, deriv (fun s ↦ A x s i j) t) = A x tau i j - A x (-tau) i j := by
    intro x
    have hint : IntervalIntegrable (fun t ↦ deriv (fun s ↦ A x s i j) t) volume (-tau) tau :=
      (ha_t_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-tau) tau
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (differentiableAt_eval_t (w := fun x t ↦ A x t i j)
        ha_c1 one_ne_zero x t).hasDerivAt) hint
  have h_ftc_B : ∀ t : ℝ,
      (∫ x in (-L)..L, deriv (fun y ↦ B y t i j) x) = B L t i j - B (-L) t i j := by
    intro t
    have hint : IntervalIntegrable (fun x ↦ deriv (fun y ↦ B y t i j) x) volume (-L) L :=
      (hb_x_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (differentiableAt_eval_x (w := fun x t ↦ B x t i j)
        hb_c1 one_ne_zero x t).hasDerivAt) hint
  have h_int_A :
      (∫ t in (-tau)..tau, ∫ x in (-L)..L, deriv (fun s ↦ A x s i j) t) =
        (∫ x in (-L)..L, A x tau i j) - ∫ x in (-L)..L, A x (-tau) i j := by
    rw [intervalIntegral_swap_of_joint_continuous ha_t_cont (-L) L (-tau) tau]
    have hcongr : (∫ x in (-L)..L, ∫ t in (-tau)..tau, deriv (fun s ↦ A x s i j) t) =
        ∫ x in (-L)..L, (A x tau i j - A x (-tau) i j) :=
      intervalIntegral.integral_congr fun x _ ↦ h_ftc_A x
    rw [hcongr]
    exact intervalIntegral.integral_sub
      ((ha_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L)
      ((ha_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L)
  have h_int_B :
      (∫ t in (-tau)..tau, ∫ x in (-L)..L, deriv (fun y ↦ B y t i j) x) =
        (∫ t in (-tau)..tau, B L t i j) - ∫ t in (-tau)..tau, B (-L) t i j := by
    have hcongr : (∫ t in (-tau)..tau, ∫ x in (-L)..L, deriv (fun y ↦ B y t i j) x) =
        ∫ t in (-tau)..tau, (B L t i j - B (-L) t i j) :=
      intervalIntegral.integral_congr fun t _ ↦ h_ftc_B t
    rw [hcongr]
    exact intervalIntegral.integral_sub
      ((hb_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-tau) tau)
      ((hb_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-tau) tau)
  have hcurv_eq : ∀ x t : ℝ, zeroCurvature A B x t i j =
      deriv (fun s ↦ A x s i j) t - deriv (fun y ↦ B y t i j) x := by
    intro x t
    simp [zeroCurvature_def, hcomm x t, fieldDerivT_apply, fieldDerivX_apply]
  have h_inner : ∀ t : ℝ, (∫ x in (-L)..L, zeroCurvature A B x t i j) =
      (∫ x in (-L)..L, deriv (fun s ↦ A x s i j) t) -
        ∫ x in (-L)..L, deriv (fun y ↦ B y t i j) x := by
    intro t
    have hcongr : (∫ x in (-L)..L, zeroCurvature A B x t i j) =
        ∫ x in (-L)..L, (deriv (fun s ↦ A x s i j) t - deriv (fun y ↦ B y t i j) x) :=
      intervalIntegral.integral_congr fun x _ ↦ hcurv_eq x t
    rw [hcongr]
    exact intervalIntegral.integral_sub
      ((ha_t_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L)
      ((hb_x_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L)
  have h_outer_congr :
      (∫ t in (-tau)..tau, ∫ x in (-L)..L, zeroCurvature A B x t i j) =
        ∫ t in (-tau)..tau, ((∫ x in (-L)..L, deriv (fun s ↦ A x s i j) t) -
          ∫ x in (-L)..L, deriv (fun y ↦ B y t i j) x) :=
    intervalIntegral.integral_congr fun t _ ↦ h_inner t
  have h_outer_A_cont : Continuous (fun t ↦ ∫ x in (-L)..L, deriv (fun s ↦ A x s i j) t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x ↦ deriv (fun s ↦ A x s i j) t) (ha_t_cont.comp continuous_swap) (-L) L
  have h_outer_B_cont : Continuous (fun t ↦ ∫ x in (-L)..L, deriv (fun y ↦ B y t i j) x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x ↦ deriv (fun y ↦ B y t i j) x) (hb_x_cont.comp continuous_swap) (-L) L
  rw [h_outer_congr,
    intervalIntegral.integral_sub (h_outer_A_cont.intervalIntegrable (-tau) tau)
      (h_outer_B_cont.intervalIntegrable (-tau) tau),
    h_int_A, h_int_B, squareLoopIntegral_apply]
  ring

/-! ### Square Wilson loop line integral (`E77` and `E80` discrepancy) -/

private lemma intervalIntegrable_comp_neg {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ f (-x)) volume (-b) (-a) := by
  have h := hf.comp_mul_left (c := (-1 : ℝ))
  simpa [div_neg, div_one, neg_mul, one_mul] using h.symm

private lemma integral_symm_eq_half {f : ℝ → ℂ} {L : ℝ}
    (hf : IntervalIntegrable f volume (-L) L) :
    (∫ x in (-L)..L, f x) = ∫ x in (0 : ℝ)..L, (f x + f (-x)) := by
  have h0 : (0 : ℝ) ∈ Set.uIcc (-L) L := by
    rcases le_total 0 L with hL | hL
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hL⟩
    · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hL, by linarith⟩
  have h1 : IntervalIntegrable f volume (-L) 0 := hf.mono_set (Set.uIcc_subset_uIcc_left h0)
  have h2 : IntervalIntegrable f volume 0 L := hf.mono_set (Set.uIcc_subset_uIcc_right h0)
  have hneg : (∫ x in (-L)..(0 : ℝ), f x) = ∫ x in (0 : ℝ)..L, f (-x) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := L)
    rw [neg_zero] at hcomp
    exact hcomp.symm
  have hneg_int : IntervalIntegrable (fun x ↦ f (-x)) volume 0 L := by
    simpa using intervalIntegrable_comp_neg h1
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hneg, add_comm,
    ← intervalIntegral.integral_add h2 hneg_int]

/-- Exact half-interval decomposition of the square Wilson loop line integral onto $[0, L]$ and
$[0, \tau]$ (correcting `E80`, which miswrites $A(-x, -\tau)$ as $A^{\mathcal{PT}}(x, -\tau)$). -/
theorem squareLoopIntegral_eq_half_intervals (A B : ℝ → ℝ → Mat2) (L tau : ℝ)
    (hA₁ : ∀ i j : Fin 2, IntervalIntegrable (fun x ↦ A x (-tau) i j) volume (-L) L)
    (hA₂ : ∀ i j : Fin 2, IntervalIntegrable (fun x ↦ A x tau i j) volume (-L) L)
    (hB₁ : ∀ i j : Fin 2, IntervalIntegrable (fun t ↦ B L t i j) volume (-tau) tau)
    (hB₂ : ∀ i j : Fin 2, IntervalIntegrable (fun t ↦ B (-L) t i j) volume (-tau) tau) :
    squareLoopIntegral A B L tau =
      Matrix.of fun i j ↦
        (∫ x in (0 : ℝ)..L,
          ((A x (-tau) i j + A (-x) (-tau) i j) - (A x tau i j + A (-x) tau i j))) +
        (∫ t in (0 : ℝ)..tau,
          ((B L t i j + B L (-t) i j) - (B (-L) t i j + B (-L) (-t) i j))) := by
  ext i j
  have h0L : (0 : ℝ) ∈ Set.uIcc (-L) L := by
    rcases le_total 0 L with hL | hL
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hL⟩
    · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hL, by linarith⟩
  have h0tau : (0 : ℝ) ∈ Set.uIcc (-tau) tau := by
    rcases le_total 0 tau with htau | htau
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, htau⟩
    · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨htau, by linarith⟩
  have hA₁_0L : IntervalIntegrable (fun x ↦ A x (-tau) i j) volume 0 L :=
    (hA₁ i j).mono_set (Set.uIcc_subset_uIcc_right h0L)
  have hA₁_neg : IntervalIntegrable (fun x ↦ A (-x) (-tau) i j) volume 0 L := by
    simpa using intervalIntegrable_comp_neg ((hA₁ i j).mono_set (Set.uIcc_subset_uIcc_left h0L))
  have hA₂_0L : IntervalIntegrable (fun x ↦ A x tau i j) volume 0 L :=
    (hA₂ i j).mono_set (Set.uIcc_subset_uIcc_right h0L)
  have hA₂_neg : IntervalIntegrable (fun x ↦ A (-x) tau i j) volume 0 L := by
    simpa using intervalIntegrable_comp_neg ((hA₂ i j).mono_set (Set.uIcc_subset_uIcc_left h0L))
  have hB₁_0t : IntervalIntegrable (fun t ↦ B L t i j) volume 0 tau :=
    (hB₁ i j).mono_set (Set.uIcc_subset_uIcc_right h0tau)
  have hB₁_neg : IntervalIntegrable (fun t ↦ B L (-t) i j) volume 0 tau := by
    simpa using intervalIntegrable_comp_neg ((hB₁ i j).mono_set (Set.uIcc_subset_uIcc_left h0tau))
  have hB₂_0t : IntervalIntegrable (fun t ↦ B (-L) t i j) volume 0 tau :=
    (hB₂ i j).mono_set (Set.uIcc_subset_uIcc_right h0tau)
  have hB₂_neg : IntervalIntegrable (fun t ↦ B (-L) (-t) i j) volume 0 tau := by
    simpa using intervalIntegrable_comp_neg ((hB₂ i j).mono_set (Set.uIcc_subset_uIcc_left h0tau))
  simp only [squareLoopIntegral_apply, Matrix.of_apply]
  rw [integral_symm_eq_half (hA₁ i j), integral_symm_eq_half (hA₂ i j),
    integral_symm_eq_half (hB₁ i j), integral_symm_eq_half (hB₂ i j)]
  have hsubA := intervalIntegral.integral_sub (hA₁_0L.add hA₁_neg) (hA₂_0L.add hA₂_neg)
  have hsubB := intervalIntegral.integral_sub (hB₁_0t.add hB₁_neg) (hB₂_0t.add hB₂_neg)
  linear_combination -hsubA - hsubB

/-- If $A$ and $B$ are even under joint space-time reflection $(x, t) \mapsto (-x, -t)$, the
square Wilson loop line integral vanishes identically. -/
theorem squareLoopIntegral_eq_zero_of_even_reflection {A B : ℝ → ℝ → Mat2}
    (hA : ∀ x t : ℝ, A (-x) (-t) = A x t)
    (hB : ∀ x t : ℝ, B (-x) (-t) = B x t)
    (L tau : ℝ) :
    squareLoopIntegral A B L tau = 0 := by
  ext i j
  have hA_int : (∫ x in (-L)..L, A x (-tau) i j) = ∫ x in (-L)..L, A x tau i j := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x ↦ A x (-tau) i j) (a := -L) (b := L)
    have heq : (fun x ↦ A (-x) (-tau) i j) = fun x ↦ A x tau i j := by
      ext x
      exact congrFun (congrFun (hA x tau) i) j
    rw [heq] at hcomp
    simpa using hcomp.symm
  have hB_int : (∫ t in (-tau)..tau, B L t i j) = ∫ t in (-tau)..tau, B (-L) t i j := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t ↦ B L t i j) (a := -tau) (b := tau)
    have heq : (fun t ↦ B L (-t) i j) = fun t ↦ B (-L) t i j := by
      ext t
      have h := congrFun (congrFun (hB (-L) t) i) j
      simpa using h
    rw [heq] at hcomp
    simpa using hcomp.symm
  simp [squareLoopIntegral_apply, hA_int, hB_int]

/-- Counterexample to `E80`'s claim that any $\mathcal{PT}$-odd Lax pair makes the square
Wilson loop line integral vanish: $A(x, t) = 0$, $B(x, t) = x \sigma_3$ is $\mathcal{PT}$-odd
yet yields $\oint_\Gamma (A\,dx + B\,dt) = 4 L \tau \sigma_3 \neq 0$ for $L, \tau > 0$. -/
theorem exists_ptOdd_squareLoopIntegral_ne_zero {L tau : ℝ} (hL : 0 < L) (htau : 0 < tau) :
    ∃ A B : ℝ → ℝ → Mat2,
      IsPTOddField A ∧ IsPTOddField B ∧
        squareLoopIntegral A B L tau = ((4 * L * tau : ℝ) : ℂ) • sigmaZ ∧
        squareLoopIntegral A B L tau ≠ 0 := by
  let A : ℝ → ℝ → Mat2 := fun _ _ ↦ 0
  let B : ℝ → ℝ → Mat2 := fun x _ ↦ (x : ℂ) • sigmaZ
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro x t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, ptField_apply, ptMat_def, Matrix.mul_apply, Matrix.vecMul]
  · intro x t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, ptField_apply, ptMat_def, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead,
        Matrix.vecTail, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, squareLoopIntegral_apply, smul_eq_mul] <;>
      ring
  · intro hzero
    have hval : squareLoopIntegral A B L tau = ((4 * L * tau : ℝ) : ℂ) • sigmaZ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, squareLoopIntegral_apply, smul_eq_mul] <;>
        ring
    have h00 := congr_arg (fun M : Mat2 ↦ M 0 0) (hval.symm.trans hzero)
    simp only [Matrix.smul_apply, sigmaZ_eq_of, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
      Matrix.zero_apply, Complex.ofReal_eq_zero] at h00
    exact mul_ne_zero (mul_ne_zero (by norm_num) hL.ne') htau.ne' h00

private lemma isPTOddField_kdvLaxA_of_ptEven {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) :
    IsPTOddField (kdvLaxA u) := by
  intro x t
  have hu_pt : star (u (-x) (-t)) = u x t := hu x t
  have h1 : star (u (-x) (-t) / 6) = u x t / 6 := by
    rw [star_div₀, hu_pt]
    norm_num
  simp only [ptField_apply, kdvLaxA_def, ptMat_sub, ptMat_smul, ptMat_sigmaPlus_local,
    ptMat_sigmaMinus_local, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma isPTOddField_kdvLaxB_of_ptEven {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) :
    IsPTOddField (kdvLaxB u) := by
  intro x t
  have hu_pt : star (u (-x) (-t)) = u x t := hu x t
  have hux : star (deriv (fun y ↦ u y (-t)) (-x)) = -deriv (fun y ↦ u y t) x :=
    isPTOddScalar_deriv_x hu x t
  have huxx : star (iteratedDeriv 2 (fun y ↦ u y (-t)) (-x)) =
      iteratedDeriv 2 (fun y ↦ u y t) x :=
    isPTEvenScalar_iteratedDeriv_even hu 2 (by decide) x t
  have hu2 : star (u (-x) (-t) ^ 2 / 3) = u x t ^ 2 / 3 := by
    rw [star_div₀, star_pow, hu_pt]
    norm_num
  have hsixth : star (1 / 6 : ℂ) = (1 / 6 : ℂ) := by norm_num
  have htwo : star (2 * u (-x) (-t)) = 2 * u x t := by
    rw [star_mul, hu_pt]
    norm_num
    ring
  simp only [ptField_apply, kdvLaxB_def, ptMat_smul, ptMat_add, ptMat_sub,
    ptMat_sigmaZ_local, ptMat_sigmaPlus_local, ptMat_sigmaMinus_local, hsixth, hux, htwo,
    star_add, huxx, hu2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

/-- **Genuine KdV Lax pair counterexample to `E80`**: for the smooth rapidly decaying
$\mathcal{PT}$-even field $u(x, t) = e^{-x^2}$, the genuine KdV Lax pair
`(kdvLaxA u, kdvLaxB u)` is $\mathcal{PT}$-odd (`IsPTOddField`), yet its square Wilson loop
line integral on $[-1, 1]^2$ is nonzero, with $(0, 0)$ entry
$\oint_\Gamma (A\,dx + B\,dt)_{0,0} = -\frac{4}{3} e^{-1} < 0$. -/
theorem exists_kdvLax_ptOdd_squareLoopIntegral_ne_zero :
    ∃ u : ℝ → ℝ → ℂ,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      IsPTEvenScalar u ∧
      IsPTOddField (kdvLaxA u) ∧
      IsPTOddField (kdvLaxB u) ∧
      squareLoopIntegral (kdvLaxA u) (kdvLaxB u) 1 1 ≠ 0 := by
  let u : ℝ → ℝ → ℂ := fun x _ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)
  have hu_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_fst.pow 2).neg)
  have hu_even : IsPTEvenScalar u := by
    intro x t
    simp only [u, ptScalar_apply, Complex.star_def, Complex.conj_ofReal]
    ring_nf
  have hderiv : ∀ x t : ℝ,
      deriv (fun y ↦ u y t) x = ((-2 * x * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
    intro x t
    have hd_real : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
        (-2 * x * Real.exp (-x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
        convert (hasDerivAt_pow 2 x).neg using 1
        ring
      convert h1.exp using 1
      ring
    have hd_cplx := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_real
    have hd_eq : (fun y : ℝ ↦ u y t) = (⇑Complex.ofRealCLM ∘ fun y : ℝ ↦ Real.exp (-y ^ 2)) :=
      rfl
    rw [hd_eq, hd_cplx.deriv]
    simp only [Complex.ofRealCLM_apply]
  refine ⟨u, hu_smooth, hu_even, isPTOddField_kdvLaxA_of_ptEven hu_even,
    isPTOddField_kdvLaxB_of_ptEven hu_even, ?_⟩
  intro hzero
  have h00 := congr_arg (fun M : Mat2 ↦ M 0 0) hzero
  have hA00 : ∀ x t : ℝ, kdvLaxA u x t 0 0 = 0 := by
    intro x t
    simp [kdvLaxA_def]
  have hB00 : ∀ x t : ℝ, kdvLaxB u x t 0 0 = ((-1 / 3 * x * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
    intro x t
    simp only [kdvLaxB_def, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      sigmaZ_eq_of, sigmaPlus_eq_of, sigmaMinus_eq_of, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero,
      sub_zero, add_zero, hderiv x t]
    push_cast
    ring
  simp only [squareLoopIntegral_apply, hA00, hB00, intervalIntegral.integral_zero,
    intervalIntegral.integral_const, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_neg, Matrix.zero_apply] at h00
  have hreal : (-4 / 3 * Real.exp (-1) : ℝ) = 0 := by
    have hre := congrArg Complex.re h00
    simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im] at hre
    norm_num at hre
    linarith
  linarith [Real.exp_pos (-1)]

/-! ### Quasi-KdV $\mathcal{PT}$-symmetry (`E33`, `E35`) -/

/-- $\mathcal{PT}$-transformation of the quasi-KdV residual (`E33`). -/
theorem ptScalar_quasiKdVResidual (u Y : ℝ → ℝ → ℂ) (x t : ℝ) :
    ptScalar (quasiKdVResidual u Y) x t =
      -(deriv (fun s ↦ ptScalar u x s) t -
        ptScalar u x t * deriv (fun y ↦ ptScalar u y t) x -
        iteratedDeriv 3 (fun y ↦ ptScalar u y t) x + ptScalar Y x t) := by
  rw [ptScalar_apply, quasiKdVResidual_def, deriv_t_ptScalar_uncond, ptScalar_apply,
    deriv_x_ptScalar_uncond, iteratedDeriv_x_ptScalar_uncond, ptScalar_apply]
  simp only [star_sub, star_mul, Odd.neg_one_pow (by decide : Odd 3)]
  ring

/-- For a $\mathcal{PT}$-even solution $u_d^{\mathcal{PT}} = u_d$ of the quasi-KdV equation,
the anomaly $\mathcal{Y}$ is $\mathcal{PT}$-odd (`E35`). -/
theorem isPTOddScalar_anomaly_of_quasiKdV_ptEven {u Y : ℝ → ℝ → ℂ}
    (hres : ∀ x t : ℝ, quasiKdVResidual u Y x t = 0)
    (hu_even : IsPTEvenScalar u) :
    IsPTOddScalar Y := by
  intro x t
  have hpt_u : ptScalar u = u := funext fun a ↦ funext (hu_even a)
  have hpt_res : ptScalar (quasiKdVResidual u Y) x t = 0 := by
    simp [ptScalar_apply, hres (-x) (-t)]
  have hcov := ptScalar_quasiKdVResidual u Y x t
  rw [hpt_res, hpt_u] at hcov
  have h0 := hres x t
  rw [quasiKdVResidual_def] at h0
  linear_combination hcov - h0

/-- If $\mathcal{Y}^{\mathcal{PT}} M^{\mathcal{PT}} = \mathcal{Y} M$ with $\mathcal{Y}$
$\mathcal{PT}$-odd and nonzero at $(x, t)$, then $M^{\mathcal{PT}}(x, t) = -M(x, t)$ (`E35`). -/
theorem isPTOddField_M_of_anomaly_ptOdd {Y : ℝ → ℝ → ℂ} {M : ℝ → ℝ → Mat2} {x t : ℝ}
    (hYM : ptScalar Y x t • ptField M x t = Y x t • M x t)
    (hY_odd : IsPTOddScalar Y)
    (hY_ne : Y x t ≠ 0) :
    ptField M x t = -M x t := by
  rw [hY_odd x t, neg_smul] at hYM
  have hsum : Y x t • (ptField M x t + M x t) = 0 := by
    rw [smul_add, ← hYM, add_neg_cancel]
  rcases smul_eq_zero.mp hsum with h0 | hM
  · exact absurd h0 hY_ne
  · exact eq_neg_of_add_eq_zero_left hM

end

end Papers.arxiv_2510_05065
