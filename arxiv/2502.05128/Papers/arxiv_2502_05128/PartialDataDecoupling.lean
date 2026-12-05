module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05128.PartialDataFourierKernel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular Fourier Decoupling for Partial-Data V-Line Tomography

This module formalizes the angular Fourier decoupling of Section 4 of `arXiv:2502.05128` for
smooth compactly supported symmetric $2$-tensor fields
$\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ under standard Lean axioms:

1. **Decoupled radial tensor channels and broken-ray channel integrals**:
   `uPlus`, `uMinusPlus`, `uMinusMinus`, `channelIntegral`, and the V-line data channels
   `decoupledData1`, `decoupledData2`, `decoupledData3`.
2. **Exact Fourier mode expansions (`eq:F_n`, `eq:G_n`, `eq:H_n` repaired) and channel decoupling**:
   `four_mul_dataFourierF_eq`, `four_mul_dataFourierG_eq`, `four_mul_dataFourierH_eq`,
   `decoupledData1_eq_channelIntegral`, `decoupledData2_eq_channelIntegral`,
   `decoupledData3_eq_channelIntegral`, and the repaired Proposition 4.2 identities
   `repaired_fourierCoeff_a`, `repaired_fourierCoeff_b`, `repaired_fourierCoeff_c`.
3. **Counterexample to un-repaired Section 4 equations**:
   `exists_errata_prop_4_1_counterexample` refuting equation `(eq:F_n + G_n)` (eq. `(38)`) and
   Proposition 4.2 equations `(32)` and `(34)` of `main.tex` on a smooth compactly supported
   tensor field in $\mathbb{D}_R$.

## Source correspondence

From `main.tex` (Section 4, Proposition 4.2):
- Fourier mode expansions `(eq:F_n)`, `(eq:G_n)`, `(eq:H_n)`: `four_mul_dataFourierF_eq`,
  `four_mul_dataFourierG_eq`, `four_mul_dataFourierH_eq`.
- Channel decoupling `(eq:F_n + G_n)`, `(F_{n-2} - G_n + 2iH_n)`, `(F_{n+2} - G_n - 2iH_n)`:
  `decoupledData1_eq_channelIntegral`, `decoupledData2_eq_channelIntegral`,
  `decoupledData3_eq_channelIntegral`.
- Proposition 4.2 (`eq:relation between a_n, F_n, G_n and H_n`,
  `eq:relation between b_n, F_n, G_n and H_n`, `eq:relation between c_n, F_n, G_n and H_n`,
  eqs. `(32)`--`(34)`):
  `repaired_fourierCoeff_a`, `repaired_fourierCoeff_b`, `repaired_fourierCoeff_c`.

## Formalization notes

See `Papers/arxiv_2502_05128/README.md` (`## Formalization Notes`, Item 3) for the phase-weight
discrepancies ($1, e^{-2i\theta}, e^{2i\theta}$ vs. uniform $e^{2i\theta}$), the spurious
$e^{in\beta}$ factor inside $\int_t^R$, and the extra factor $i$ on the right-hand side of
equation `(32)` in Proposition 4.2, witnessed by `exists_errata_prop_4_1_counterexample` (and
`exists_errata_prop_4_1_b_counterexample` for `(33)`).
-/

@[expose] public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section FourierDecoupling

/-- Trace-channel radial Fourier coefficient $u^+_n(r) = a_n(r) + c_n(r)$. -/
noncomputable def uPlus (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) : ℂ :=
  tensorFourierA f n r + tensorFourierC f n r

lemma uPlus_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    uPlus f n = fun r : ℝ ↦ tensorFourierA f n r + tensorFourierC f n r := rfl

@[simp, grind =]
theorem uPlus_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (r : ℝ) :
    uPlus f n r = tensorFourierA f n r + tensorFourierC f n r := rfl

/-- Positive-helicity deviatoric radial Fourier coefficient
$u^{-,+}_n(r) = a_n(r) - c_n(r) + 2 i\,b_n(r)$. -/
noncomputable def uMinusPlus (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) : ℂ :=
  tensorFourierA f n r - tensorFourierC f n r + 2 * Complex.I * tensorFourierB f n r

lemma uMinusPlus_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    uMinusPlus f n = fun r : ℝ ↦
      tensorFourierA f n r - tensorFourierC f n r + 2 * Complex.I * tensorFourierB f n r := rfl

@[simp, grind =]
theorem uMinusPlus_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (r : ℝ) :
    uMinusPlus f n r =
      tensorFourierA f n r - tensorFourierC f n r + 2 * Complex.I * tensorFourierB f n r := rfl

/-- Negative-helicity deviatoric radial Fourier coefficient
$u^{-,-}_n(r) = a_n(r) - c_n(r) - 2 i\,b_n(r)$. -/
noncomputable def uMinusMinus (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) : ℂ :=
  tensorFourierA f n r - tensorFourierC f n r - 2 * Complex.I * tensorFourierB f n r

lemma uMinusMinus_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    uMinusMinus f n = fun r : ℝ ↦
      tensorFourierA f n r - tensorFourierC f n r - 2 * Complex.I * tensorFourierB f n r := rfl

@[simp, grind =]
theorem uMinusMinus_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (r : ℝ) :
    uMinusMinus f n r =
      tensorFourierA f n r - tensorFourierC f n r - 2 * Complex.I * tensorFourierB f n r := rfl

theorem uPlus_add_uMinusPlus_add_uMinusMinus
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (r : ℝ) :
    2 * uPlus f n r + uMinusPlus f n r + uMinusMinus f n r = 4 * tensorFourierA f n r := by
  simp only [uPlus_apply, uMinusPlus_apply, uMinusMinus_apply]
  ring

theorem uMinusPlus_sub_uMinusMinus
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (r : ℝ) :
    uMinusPlus f n r - uMinusMinus f n r = 4 * Complex.I * tensorFourierB f n r := by
  simp only [uMinusPlus_apply, uMinusMinus_apply]
  ring

theorem uPlus_sub_uMinusPlus_sub_uMinusMinus
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (r : ℝ) :
    2 * uPlus f n r - uMinusPlus f n r - uMinusMinus f n r = 4 * tensorFourierC f n r := by
  simp only [uPlus_apply, uMinusPlus_apply, uMinusMinus_apply]
  ring

/-- Combined radial-and-scattered broken-ray operator
$\mathcal{C}_{R,\theta,n,\alpha}(u)(t) = \int_t^R u(r)\,dr + \alpha \int_I u(r) e^{in\beta}\,ds$. -/
noncomputable def channelIntegral (R θ : ℝ) (n : ℤ) (α : ℂ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  (∫ r in t..R, u r) + α * brokenRayAngularIntegral θ n u t

lemma channelIntegral_def (R θ : ℝ) (n : ℤ) (α : ℂ) (u : ℝ → ℂ) :
    channelIntegral R θ n α u =
      fun t : ℝ ↦ (∫ r in t..R, u r) + α * brokenRayAngularIntegral θ n u t := rfl

@[simp, grind =]
theorem channelIntegral_apply (R θ : ℝ) (n : ℤ) (α : ℂ) (u : ℝ → ℂ) (t : ℝ) :
    channelIntegral R θ n α u t =
      (∫ r in t..R, u r) + α * brokenRayAngularIntegral θ n u t := rfl

/-- First decoupled data mode $D_{1,n}(t) = F_n(t) + G_n(t)$. -/
noncomputable def decoupledData1 (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) : ℂ :=
  dataFourierF R θ f n t + dataFourierG R θ f n t

lemma decoupledData1_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    decoupledData1 R θ f n =
      fun t : ℝ ↦ dataFourierF R θ f n t + dataFourierG R θ f n t := rfl

@[simp, grind =]
theorem decoupledData1_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) :
    decoupledData1 R θ f n t = dataFourierF R θ f n t + dataFourierG R θ f n t := rfl

/-- Second decoupled data mode $D_{2,n}(t) = F_{n-2}(t) - G_{n-2}(t) + 2 i\,H_{n-2}(t)$. -/
noncomputable def decoupledData2 (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) : ℂ :=
  dataFourierF R θ f (n - 2) t - dataFourierG R θ f (n - 2) t +
    2 * Complex.I * dataFourierH R θ f (n - 2) t

lemma decoupledData2_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    decoupledData2 R θ f n = fun t : ℝ ↦
      dataFourierF R θ f (n - 2) t - dataFourierG R θ f (n - 2) t +
        2 * Complex.I * dataFourierH R θ f (n - 2) t := rfl

@[simp, grind =]
theorem decoupledData2_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) :
    decoupledData2 R θ f n t =
      dataFourierF R θ f (n - 2) t - dataFourierG R θ f (n - 2) t +
        2 * Complex.I * dataFourierH R θ f (n - 2) t := rfl

/-- Third decoupled data mode $D_{3,n}(t) = F_{n+2}(t) - G_{n+2}(t) - 2 i\,H_{n+2}(t)$. -/
noncomputable def decoupledData3 (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) : ℂ :=
  dataFourierF R θ f (n + 2) t - dataFourierG R θ f (n + 2) t -
    2 * Complex.I * dataFourierH R θ f (n + 2) t

lemma decoupledData3_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    decoupledData3 R θ f n = fun t : ℝ ↦
      dataFourierF R θ f (n + 2) t - dataFourierG R θ f (n + 2) t -
        2 * Complex.I * dataFourierH R θ f (n + 2) t := rfl

@[simp, grind =]
theorem decoupledData3_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) :
    decoupledData3 R θ f n t =
      dataFourierF R θ f (n + 2) t - dataFourierG R θ f (n + 2) t -
        2 * Complex.I * dataFourierH R θ f (n + 2) t := rfl

private lemma continuous_comp2 (idx : Fin 2 → Fin 2) :
    Continuous (fun T : SymmetricTensor 2 ↦ T.comp idx) := by
  let L : SymmetricTensor 2 →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ T.comp idx, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hbdd : ∃ C : ℝ, ∀ T : SymmetricTensor 2, ‖L T‖ ≤ C * ‖T‖ := by
    refine ⟨1, fun T ↦ ?_⟩
    rw [one_mul]
    change ‖T (fun k ↦ EuclideanSpace.single (idx k) (1 : ℝ))‖ ≤ ‖T‖
    refine (T.toContinuousMultilinearMap.le_opNorm _).trans_eq ?_
    rw [SymmetricTensor.norm_toContinuousMultilinearMap]
    have h1 : ∀ k : Fin 2, ‖EuclideanSpace.single (idx k) (1 : ℝ)‖ = 1 := fun k ↦ by
      simp [PiLp.norm_single]
    simp [h1]
  exact (L.mkContinuousOfExistsBound hbdd).continuous

private lemma continuous_polarComp_uncurry {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f) (idx : Fin 2 → Fin 2) :
    Continuous (fun p : ℝ × ℝ ↦
      ((f !₂[p.2 * Real.cos p.1, p.2 * Real.sin p.1]).comp idx : ℂ)) :=
  Complex.continuous_ofReal.comp ((continuous_comp2 idx).comp (hf.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop))))

private lemma symmetricTensor2_eval_eq (T : SymmetricTensor 2)
    (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    T w = T.comp ![0, 0] * (w 0 0 * w 1 0) +
      T.comp ![0, 1] * (w 0 0 * w 1 1 + w 0 1 * w 1 0) +
      T.comp ![1, 1] * (w 0 1 * w 1 1) := by
  have h10 : T.comp ![1, 0] = T.comp ![0, 1] := by
    have hswap : (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] := by
      ext k; fin_cases k <;> rfl
    rw [← hswap, SymmetricTensor.comp_perm]
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun f ↦ (f 0, f 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun p ↦ by cases p; rfl }
  rw [T.apply_eq_sum_comp w, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, e, Equiv.coe_fn_symm_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, h10]
  ring

private lemma cexp_two_I_mul (γ : ℝ) :
    Complex.exp (2 * Complex.I * γ) =
      ((Real.cos (2 * γ) : ℝ) : ℂ) + ((Real.sin (2 * γ) : ℝ) : ℂ) * Complex.I := by
  rw [show 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma cexp_neg_two_I_mul (γ : ℝ) :
    Complex.exp (-2 * Complex.I * γ) =
      ((Real.cos (2 * γ) : ℝ) : ℂ) - ((Real.sin (2 * γ) : ℝ) : ℂ) * Complex.I := by
  rw [show -2 * Complex.I * (γ : ℂ) = ((-2 * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (-2 * γ : ℝ) = -(2 * γ) by ring, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma four_mul_cos_sq_eq (γ : ℝ) :
    (4 : ℂ) * ((Real.cos γ : ℂ) ^ 2) =
      2 + Complex.exp (-2 * Complex.I * γ) + Complex.exp (2 * Complex.I * γ) := by
  rw [cexp_two_I_mul, cexp_neg_two_I_mul, Real.cos_two_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_one]
  ring

private lemma four_mul_sin_sq_eq (γ : ℝ) :
    (4 : ℂ) * ((Real.sin γ : ℂ) ^ 2) =
      2 - Complex.exp (-2 * Complex.I * γ) - Complex.exp (2 * Complex.I * γ) := by
  have hsum : (4 : ℂ) * ((Real.cos γ : ℂ) ^ 2) + (4 : ℂ) * ((Real.sin γ : ℂ) ^ 2) = 4 := by
    rw [← mul_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one, mul_one]
  linear_combination hsum - four_mul_cos_sq_eq γ

private lemma four_mul_cos_mul_sin_eq (γ : ℝ) :
    (4 : ℂ) * ((Real.cos γ : ℂ) * (Real.sin γ : ℂ)) =
      Complex.I * Complex.exp (-2 * Complex.I * γ) -
        Complex.I * Complex.exp (2 * Complex.I * γ) := by
  rw [cexp_two_I_mul, cexp_neg_two_I_mul, Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  linear_combination (4 * (Real.sin γ : ℂ) * (Real.cos γ : ℂ)) * Complex.I_sq

private lemma four_mul_inwardRadial_quad (T : SymmetricTensor 2) (γ : ℝ) :
    (4 : ℂ) * (T (fun _ ↦ inwardRadial γ) : ℂ) =
      2 * ((T.comp ![0, 0] : ℂ) + (T.comp ![1, 1] : ℂ)) +
      ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) + 2 * Complex.I * (T.comp ![0, 1] : ℂ)) *
        Complex.exp (-2 * Complex.I * γ) +
      ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) - 2 * Complex.I * (T.comp ![0, 1] : ℂ)) *
        Complex.exp (2 * Complex.I * γ) := by
  rw [symmetricTensor2_eval_eq]
  simp only [inwardRadial_zero, inwardRadial_one, neg_mul_neg, ← sq]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  linear_combination (T.comp ![0, 0] : ℂ) * four_mul_cos_sq_eq γ +
    2 * (T.comp ![0, 1] : ℂ) * four_mul_cos_mul_sin_eq γ +
    (T.comp ![1, 1] : ℂ) * four_mul_sin_sq_eq γ

private lemma four_mul_inwardRadialPerp_quad (T : SymmetricTensor 2) (γ : ℝ) :
    (4 : ℂ) * (T (fun _ ↦ inwardRadialPerp γ) : ℂ) =
      2 * ((T.comp ![0, 0] : ℂ) + (T.comp ![1, 1] : ℂ)) -
      ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) + 2 * Complex.I * (T.comp ![0, 1] : ℂ)) *
        Complex.exp (-2 * Complex.I * γ) -
      ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) - 2 * Complex.I * (T.comp ![0, 1] : ℂ)) *
        Complex.exp (2 * Complex.I * γ) := by
  rw [symmetricTensor2_eval_eq]
  simp only [inwardRadialPerp_zero, inwardRadialPerp_one, mul_neg, ← sq]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  linear_combination (T.comp ![0, 0] : ℂ) * four_mul_sin_sq_eq γ -
    2 * (T.comp ![0, 1] : ℂ) * four_mul_cos_mul_sin_eq γ +
    (T.comp ![1, 1] : ℂ) * four_mul_cos_sq_eq γ

private lemma four_mul_mixed_quad (T : SymmetricTensor 2) (γ : ℝ) :
    (4 : ℂ) * (T (mixedDirVec (inwardRadial γ) (inwardRadialPerp γ) 2 1) : ℂ) =
      -Complex.I * ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) +
        2 * Complex.I * (T.comp ![0, 1] : ℂ)) * Complex.exp (-2 * Complex.I * γ) +
      Complex.I * ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) -
        2 * Complex.I * (T.comp ![0, 1] : ℂ)) * Complex.exp (2 * Complex.I * γ) := by
  have hdir : mixedDirVec (inwardRadial γ) (inwardRadialPerp γ) 2 1 =
      ![inwardRadialPerp γ, inwardRadial γ] := by ext k j; fin_cases k <;> rfl
  rw [hdir, symmetricTensor2_eval_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inwardRadialPerp_zero,
    inwardRadialPerp_one, inwardRadial_zero, inwardRadial_one]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination -(T.comp ![0, 0] : ℂ) * four_mul_cos_mul_sin_eq γ +
    (T.comp ![0, 1] : ℂ) * (four_mul_cos_sq_eq γ - four_mul_sin_sq_eq γ) +
    (T.comp ![1, 1] : ℂ) * four_mul_cos_mul_sin_eq γ +
    (2 * (T.comp ![0, 1] : ℂ) *
      (Complex.exp (-2 * Complex.I * γ) + Complex.exp (2 * Complex.I * γ))) * Complex.I_sq

private lemma scatterPoint_norm_sq (t θ s : ℝ) :
    ‖scatterPoint t θ s‖ ^ 2 = (s - t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [scatterPoint_zero, scatterPoint_one]
  linear_combination (s ^ 2 - t ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma scatterWorldPoint_eq_polar (R θ φ t s : ℝ) :
    circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ =
      !₂[‖scatterPoint t θ s‖ * Real.cos (φ + scatterPolarAngle t θ s),
        ‖scatterPoint t θ s‖ * Real.sin (φ + scatterPolarAngle t θ s)] := by
  let x₀ : ℝ := scatterPoint t θ s 0
  let y₀ : ℝ := scatterPoint t θ s 1
  have hworld : circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ =
      !₂[x₀ * Real.cos φ - y₀ * Real.sin φ, x₀ * Real.sin φ + y₀ * Real.cos φ] := by
    ext i; fin_cases i
    · change circlePoint R φ 0 + (R - t) * inwardRadial φ 0 + s * scatteredDir θ φ 0 =
        x₀ * Real.cos φ - y₀ * Real.sin φ
      rw [circlePoint_zero, inwardRadial_zero, scatteredDir_zero, Real.cos_add]
      dsimp only [x₀, y₀]; rw [scatterPoint_zero, scatterPoint_one]; ring
    · change circlePoint R φ 1 + (R - t) * inwardRadial φ 1 + s * scatteredDir θ φ 1 =
        x₀ * Real.sin φ + y₀ * Real.cos φ
      rw [circlePoint_one, inwardRadial_one, scatteredDir_one, Real.sin_add]
      dsimp only [x₀, y₀]; rw [scatterPoint_zero, scatterPoint_one]; ring
  rw [hworld]
  let z : ℂ := (x₀ : ℂ) + Complex.I * (y₀ : ℂ)
  have harg : scatterPolarAngle t θ s = z.arg := by
    rw [scatterPolarAngle_apply]
    dsimp only [z, x₀, y₀]
    rw [scatterPoint_zero, scatterPoint_one]
    push_cast; rfl
  have hzre : z.re = x₀ := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hzim : z.im = y₀ := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hnorm_sq : ‖z‖ ^ 2 = ‖scatterPoint t θ s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      hzre, hzim]
    simp [x₀, y₀, sq]
  have hnorm : ‖z‖ = ‖scatterPoint t θ s‖ :=
    (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg _)).mp hnorm_sq
  by_cases hz : z = 0
  · have hsp0 : ‖scatterPoint t θ s‖ = 0 := by rw [← hnorm, hz, norm_zero]
    have hx0 : x₀ = 0 := by rw [← hzre, hz, Complex.zero_re]
    have hy0 : y₀ = 0 := by rw [← hzim, hz, Complex.zero_im]
    ext i; fin_cases i <;> simp [hx0, hy0, hsp0]
  · have hsp_ne : ‖scatterPoint t θ s‖ ≠ 0 := by rw [← hnorm]; exact norm_ne_zero_iff.mpr hz
    have hx_eq : x₀ = ‖scatterPoint t θ s‖ * Real.cos z.arg := by
      have hc := Complex.cos_arg hz; rw [hzre, hnorm] at hc
      field_simp [hsp_ne] at hc ⊢; linarith
    have hy_eq : y₀ = ‖scatterPoint t θ s‖ * Real.sin z.arg := by
      have hs := Complex.sin_arg z; rw [hzim, hnorm] at hs
      field_simp [hsp_ne] at hs ⊢; linarith
    rw [harg, Real.cos_add, Real.sin_add, hx_eq, hy_eq]
    ext i; fin_cases i <;> dsimp <;> ring

private lemma radialWorldPoint_eq_polar (R φ s : ℝ) :
    circlePoint R φ + s • inwardRadial φ =
      !₂[(R - s) * Real.cos φ, (R - s) * Real.sin φ] := by
  ext i; fin_cases i <;> simp <;> ring

private lemma scatterPoint_norm_ge_of_ge {R t θ s : ℝ} (hs : max R 0 + |t| + 1 ≤ s) :
    R ≤ ‖scatterPoint t θ s‖ := by
  rcases le_or_gt R 0 with hR0 | hR0
  · exact hR0.trans (norm_nonneg _)
  · have hs_ge : R + |t| < s := by linarith [le_max_left R 0]
    have ht_le : t * Real.cos θ ≤ |t| := by
      calc t * Real.cos θ ≤ |t * Real.cos θ| := le_abs_self _
        _ = |t| * |Real.cos θ| := abs_mul t _
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg t)
        _ = |t| := mul_one _
    have hdiff : R ≤ s - t * Real.cos θ := by linarith
    have hsq : R ^ 2 ≤ ‖scatterPoint t θ s‖ ^ 2 := by
      rw [scatterPoint_norm_sq]
      have h1 : R ^ 2 ≤ (s - t * Real.cos θ) ^ 2 := by nlinarith
      linarith [sq_nonneg (t * Real.sin θ)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma norm_cexp_pure_imag_int (m : ℤ) (φ : ℝ) :
    ‖Complex.exp (-Complex.I * m * φ)‖ = 1 := by
  have hre : (-Complex.I * (m : ℂ) * (φ : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integrable_scatter_prod {R θ : ℝ}
    {P : ℝ → ℝ → ℂ} (hP_cont : Continuous P.uncurry)
    (hP_supp : ∀ β r, R ≤ r → P β r = 0) (m : ℤ) (t : ℝ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        P (p.1 + scatterPolarAngle t θ p.2) ‖scatterPoint t θ p.2‖ *
          Complex.exp (-Complex.I * m * p.1))
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioi 0))) := by
  let B : ℝ := max R 0 + |t| + 1
  have hsp_cont : Continuous (scatterPoint t θ) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        P (p.1 + scatterPolarAngle t θ p.2) ‖scatterPoint t θ p.2‖ *
          Complex.exp (-Complex.I * m * p.1))
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioi 0))) := by
    have hmeas_arg : Measurable (scatterPolarAngle t θ) :=
      Complex.measurable_arg.comp (by fun_prop)
    have hmeas_P : Measurable (fun p : ℝ × ℝ ↦
        P (p.1 + scatterPolarAngle t θ p.2) ‖scatterPoint t θ p.2‖) :=
      hP_cont.measurable.comp
        ((measurable_fst.add (hmeas_arg.comp measurable_snd)).prodMk
          ((continuous_norm.comp hsp_cont).measurable.comp measurable_snd))
    have hexp_cont : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))) := by
      fun_prop
    exact (hmeas_P.mul (hexp_cont.measurable.comp measurable_fst)).aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -2 * Real.pi) (b := 4 * Real.pi) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := ‖scatterPoint t θ 0‖ + B))).exists_bound_of_continuousOn
    hP_cont.continuousOn
  let g₁ : ℝ → ℝ := fun _ ↦ M
  let g₂ : ℝ → ℝ := Set.indicator (Set.Ioc 0 B) (fun _ ↦ 1)
  have hg₁ : Integrable g₁ (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hg₂ : Integrable g₂ (volume.restrict (Set.Ioi 0)) :=
    ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).mono_measure Measure.restrict_le_self
  refine (hg₁.mul_prod hg₂).mono' hmeas ?_
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioi 0)),
      p ∈ Set.uIoc 0 (2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioi)
  filter_upwards [hprod_ae] with p hp
  have hp1 : p.1 ∈ Set.Ioc 0 (2 * Real.pi) := by
    simpa [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hp.1
  have hs_pos : 0 < p.2 := hp.2
  by_cases hsB : p.2 ≤ B
  · have hmemIoc : p.2 ∈ Set.Ioc (0 : ℝ) B := ⟨hs_pos, hsB⟩
    have hind : g₂ p.2 = 1 := Set.indicator_of_mem hmemIoc _
    dsimp only [g₁]
    rw [hind, mul_one, norm_mul, norm_cexp_pure_imag_int, mul_one]
    have harg_mem := Complex.arg_mem_Ioc
      ((t - p.2 * Real.cos θ : ℂ) + Complex.I * (-(p.2 * Real.sin θ) : ℂ))
    have hlo : -Real.pi < scatterPolarAngle t θ p.2 := harg_mem.1
    have hhi : scatterPolarAngle t θ p.2 ≤ Real.pi := harg_mem.2
    have hsp_diff : scatterPoint t θ p.2 - scatterPoint t θ 0 = p.2 • inwardRadial θ := by
      ext i; fin_cases i <;> simp [scatterPoint_zero, scatterPoint_one]
    have hsp_le : ‖scatterPoint t θ p.2‖ ≤ ‖scatterPoint t θ 0‖ + B := by
      have htri := norm_add_le (scatterPoint t θ 0) (scatterPoint t θ p.2 - scatterPoint t θ 0)
      rw [add_sub_cancel, hsp_diff, norm_smul, Real.norm_of_nonneg hs_pos.le,
        norm_inwardRadial, mul_one] at htri
      linarith
    have hmem_box : (p.1 + scatterPolarAngle t θ p.2, ‖scatterPoint t θ p.2‖) ∈
        Set.Icc (-2 * Real.pi) (4 * Real.pi) ×ˢ Set.Icc 0 (‖scatterPoint t θ 0‖ + B) :=
      ⟨⟨by linarith [hp1.1, Real.pi_pos, hlo], by linarith [hp1.2, Real.pi_pos, hhi]⟩,
       ⟨norm_nonneg _, hsp_le⟩⟩
    exact hM _ hmem_box
  · push Not at hsB
    have hnot : p.2 ∉ Set.Ioc (0 : ℝ) B := fun h ↦ hsB.not_ge h.2
    have hind : g₂ p.2 = 0 := Set.indicator_of_notMem hnot _
    dsimp only [g₁]
    rw [hind, mul_zero, hP_supp _ _ (scatterPoint_norm_ge_of_ge hsB.le), zero_mul, norm_zero]

private lemma integrable_scatter_slice {R θ : ℝ}
    {P : ℝ → ℝ → ℂ} (hP_cont : Continuous P.uncurry)
    (hP_supp : ∀ β r, R ≤ r → P β r = 0) (φ t : ℝ) :
    IntegrableOn (fun s : ℝ ↦
      P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) (Set.Ioi 0) := by
  let S : ℝ := max R 0 + |t| + 1
  have hsp_cont : Continuous (scatterPoint t θ) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖)
      (volume.restrict (Set.Ioc 0 S)) :=
    (hP_cont.measurable.comp
      ((measurable_const.add
        (Complex.measurable_arg.comp (by fun_prop))).prodMk
        (continuous_norm.comp hsp_cont).measurable)).aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := φ - 2 * Real.pi) (b := φ + 2 * Real.pi) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := ‖scatterPoint t θ 0‖ + S))).exists_bound_of_continuousOn
    hP_cont.continuousOn
  have hIoc : IntegrableOn
      (fun s : ℝ ↦ P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) (Set.Ioc 0 S) := by
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have harg_mem := Complex.arg_mem_Ioc
      ((t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ))
    have hlo : -Real.pi < scatterPolarAngle t θ s := harg_mem.1
    have hhi : scatterPolarAngle t θ s ≤ Real.pi := harg_mem.2
    have hsp_diff : scatterPoint t θ s - scatterPoint t θ 0 = s • inwardRadial θ := by
      ext i; fin_cases i <;> simp [scatterPoint_zero, scatterPoint_one]
    have hsp_le : ‖scatterPoint t θ s‖ ≤ ‖scatterPoint t θ 0‖ + S := by
      have htri := norm_add_le (scatterPoint t θ 0) (scatterPoint t θ s - scatterPoint t θ 0)
      rw [add_sub_cancel, hsp_diff, norm_smul, Real.norm_of_nonneg hs.1.le,
        norm_inwardRadial, mul_one] at htri
      linarith [hs.2]
    have hmem_box : (φ + scatterPolarAngle t θ s, ‖scatterPoint t θ s‖) ∈
        Set.Icc (φ - 2 * Real.pi) (φ + 2 * Real.pi) ×ˢ Set.Icc 0 (‖scatterPoint t θ 0‖ + S) :=
      ⟨⟨by linarith [Real.pi_pos, hlo], by linarith [Real.pi_pos, hhi]⟩,
       ⟨norm_nonneg _, hsp_le⟩⟩
    exact hM _ hmem_box
  refine (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp
    (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hIoc).congr
      (Filter.Eventually.of_forall fun s ↦ ?_))
  by_cases hs0 : 0 < s
  · by_cases hsS : s ≤ S
    · simp [hs0, hsS]
    · push Not at hsS
      simp [hs0, hsS.not_ge, hP_supp _ _ (scatterPoint_norm_ge_of_ge hsS.le)]
  · simp [hs0]

private lemma intervalIntegrable_radial_mode {R : ℝ}
    {P : ℝ → ℝ → ℂ} (hP_cont : Continuous P.uncurry) (k n : ℤ) (t : ℝ) :
    IntervalIntegrable
      (fun φ : ℝ ↦ (∫ r in t..R, P φ r) * Complex.exp (Complex.I * k * φ) *
        Complex.exp (-Complex.I * n * φ))
      volume 0 (2 * Real.pi) := by
  have hcont_rad : Continuous (fun φ : ℝ ↦ ∫ r in t..R, P φ r) := by
    rw [continuous_iff_continuousAt]
    intro φ₀
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := φ₀ - 1) (b := φ₀ + 1) |>.prod
      (isCompact_uIcc (a := t) (b := R))).exists_bound_of_continuousOn hP_cont.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ : ℝ ↦ M) ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
    · exact Eventually.of_forall fun φ ↦
        (hP_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (sub_one_lt φ₀) (lt_add_one φ₀)] with φ hφ
      filter_upwards with r hr
      exact hM (φ, r) ⟨⟨hφ.1.le, hφ.2.le⟩, Set.Ioc_subset_Icc_self hr⟩
    · exact Eventually.of_forall fun r _ ↦
        (hP_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  exact ((hcont_rad.mul (by fun_prop)).mul (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)

private lemma intervalIntegrable_scatter_mode {R θ : ℝ}
    {P : ℝ → ℝ → ℂ} (hP_cont : Continuous P.uncurry)
    (hP_supp : ∀ β r, R ≤ r → P β r = 0) (k n : ℤ) (t : ℝ) :
    IntervalIntegrable
      (fun φ : ℝ ↦ (∫ s in Set.Ioi (0 : ℝ),
        P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
        Complex.exp (Complex.I * k * (φ + θ)) *
        Complex.exp (-Complex.I * n * φ))
      volume 0 (2 * Real.pi) := by
  have hprod := integrable_scatter_prod (R := R) (θ := θ) hP_cont hP_supp (n - k) t
  have hleft : Integrable
      (fun φ : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ),
        P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ *
          Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * φ))
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    hprod.integral_prod_left
  have hcmul := hleft.const_mul (Complex.exp (Complex.I * k * θ))
  have hcongr : (fun φ : ℝ ↦ Complex.exp (Complex.I * k * θ) *
        ∫ s in Set.Ioi (0 : ℝ),
          P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ *
            Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * φ)) =
      fun φ : ℝ ↦ (∫ s in Set.Ioi (0 : ℝ),
        P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
        Complex.exp (Complex.I * k * (φ + θ)) *
        Complex.exp (-Complex.I * n * φ) := by
    ext φ
    rw [MeasureTheory.integral_mul_const]
    have hexp : Complex.exp (Complex.I * k * θ) *
        Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * φ) =
        Complex.exp (Complex.I * k * (φ + θ)) * Complex.exp (-Complex.I * n * φ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc Complex.exp (Complex.I * k * θ) *
          ((∫ s in Set.Ioi (0 : ℝ), P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
            Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * φ))
        = (∫ s in Set.Ioi (0 : ℝ), P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
            (Complex.exp (Complex.I * k * θ) *
              Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * φ)) := by ring
      _ = (∫ s in Set.Ioi (0 : ℝ), P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
            (Complex.exp (Complex.I * k * (φ + θ)) * Complex.exp (-Complex.I * n * φ)) := by
          rw [hexp]
      _ = _ := by ring
  rw [hcongr] at hcmul
  rw [intervalIntegrable_iff]
  exact hcmul

private lemma radial_mode_integral_eq (R : ℝ)
    {P : ℝ → ℝ → ℂ} (hP_cont : Continuous P.uncurry)
    {u : ℤ → ℝ → ℂ}
    (hu : ∀ (m : ℤ) (r : ℝ), (1 / (2 * Real.pi)) •
      (∫ φ in (0 : ℝ)..(2 * Real.pi), P φ r * Complex.exp (-Complex.I * m * φ)) = u m r)
    (k n : ℤ) (t : ℝ) :
    (1 / (2 * Real.pi)) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (∫ r in t..R, P φ r) * Complex.exp (Complex.I * k * φ) *
        Complex.exp (-Complex.I * n * φ)) =
      ∫ r in t..R, u (n - k) r := by
  have hexp : ∀ φ : ℝ,
      Complex.exp (Complex.I * k * φ) * Complex.exp (-Complex.I * n * φ) =
        Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * φ) := fun φ ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  let Φ : ℝ → ℝ → ℂ := fun φ r ↦ P φ r * Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * φ)
  have hΦ_cont : Continuous Φ.uncurry :=
    hP_cont.mul (Complex.continuous_exp.comp (by fun_prop))
  have hΦ_int : IntegrableOn Φ.uncurry (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc t R) :=
    (hΦ_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hpull : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (∫ r in t..R, P φ r) * Complex.exp (Complex.I * k * φ) *
        Complex.exp (-Complex.I * n * φ)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in t..R, Φ φ r := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [mul_assoc, hexp φ, ← intervalIntegral.integral_mul_const]
  rw [hpull, MeasureTheory.intervalIntegral_intervalIntegral_swap hΦ_int,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun r _ ↦ hu (n - k) r

private lemma scatter_mode_integral_eq {R θ : ℝ}
    {P : ℝ → ℝ → ℂ} (hP_cont : Continuous P.uncurry)
    (hP_per : ∀ β r, P (β + 2 * Real.pi) r = P β r)
    (hP_supp : ∀ β r, R ≤ r → P β r = 0)
    {u : ℤ → ℝ → ℂ}
    (hu : ∀ (m : ℤ) (r : ℝ), (1 / (2 * Real.pi)) •
      (∫ β in (0 : ℝ)..(2 * Real.pi), P β r * Complex.exp (-Complex.I * m * β)) = u m r)
    (k n : ℤ) (t : ℝ) :
    (1 / (2 * Real.pi)) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (∫ s in Set.Ioi (0 : ℝ),
        P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
        Complex.exp (Complex.I * k * (φ + θ)) *
        Complex.exp (-Complex.I * n * φ)) =
      Complex.exp (Complex.I * k * θ) * brokenRayAngularIntegral θ (n - k) (u (n - k)) t := by
  let m : ℤ := n - k
  have hexp_split : ∀ φ : ℝ,
      Complex.exp (Complex.I * k * (φ + θ)) * Complex.exp (-Complex.I * n * φ) =
        Complex.exp (Complex.I * k * θ) * Complex.exp (-Complex.I * m * φ) := fun φ ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [m]; push_cast; ring
  let Ψ : ℝ → ℝ → ℂ := fun φ s ↦
    P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ * Complex.exp (-Complex.I * m * φ)
  have hΨ_int : Integrable Ψ.uncurry
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioi 0))) :=
    integrable_scatter_prod hP_cont hP_supp m t
  have hpull : (1 / (2 * Real.pi)) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (∫ s in Set.Ioi (0 : ℝ),
        P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
        Complex.exp (Complex.I * k * (φ + θ)) *
        Complex.exp (-Complex.I * n * φ)) =
      Complex.exp (Complex.I * k * θ) *
        ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in Set.Ioi (0 : ℝ), Ψ φ s) := by
    have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∫ s in Set.Ioi (0 : ℝ),
          P (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
          Complex.exp (Complex.I * k * (φ + θ)) *
          Complex.exp (-Complex.I * n * φ)) =
        Complex.exp (Complex.I * k * θ) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in Set.Ioi (0 : ℝ), Ψ φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [mul_assoc, hexp_split φ, ← mul_assoc,
        mul_comm _ (Complex.exp (Complex.I * k * θ)), mul_assoc, ← MeasureTheory.integral_mul_const]
    rw [hcongr, Complex.real_smul, Complex.real_smul]; ring
  rw [hpull, MeasureTheory.intervalIntegral_integral_swap hΨ_int, ← MeasureTheory.integral_smul]
  congr 1
  rw [brokenRayAngularIntegral_apply]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  set α : ℝ := scatterPolarAngle t θ s
  set r : ℝ := ‖scatterPoint t θ s‖
  let g : ℝ → ℂ := fun β ↦ P β r * Complex.exp (-Complex.I * m * β)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun β ↦ by
    dsimp only [g]
    have hexp_per : Complex.exp (-Complex.I * m * ((β + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * m * (β : ℂ)) := by
      have hsplit : -Complex.I * (m : ℂ) * ((β + 2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (m : ℂ) * (β : ℂ) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hP_per β r, hexp_per]
  have hshift : (∫ φ in (0 : ℝ)..(2 * Real.pi), Ψ φ s) =
      Complex.exp (Complex.I * m * α) * ∫ β in (0 : ℝ)..(2 * Real.pi), g β := by
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi), Ψ φ s) =
        Complex.exp (Complex.I * m * α) * ∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ + α) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      dsimp only [Ψ, g]
      rw [mul_left_comm (Complex.exp (Complex.I * m * α)), ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h1, intervalIntegral.integral_comp_add_right g α]
    have hper_eq := hg_per.intervalIntegral_add_eq α 0
    rw [zero_add, add_comm (2 * Real.pi) α]
    rw [zero_add] at hper_eq
    rw [hper_eq]
  rw [hshift, Complex.real_smul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ),
    mul_assoc, ← Complex.real_smul, hu m r, mul_comm]

private lemma angular_fourier_linear (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (hf : Continuous f) (c₁ c₂ c₃ : ℂ) (m : ℤ) (r : ℝ) :
    (1 / (2 * Real.pi)) • (∫ β in (0 : ℝ)..(2 * Real.pi),
      (c₁ * (polarComp11 f β r : ℂ) + c₂ * (polarComp12 f β r : ℂ) +
        c₃ * (polarComp22 f β r : ℂ)) *
        Complex.exp (-Complex.I * m * β)) =
      c₁ * tensorFourierA f m r + c₂ * tensorFourierB f m r + c₃ * tensorFourierC f m r := by
  have hcont : ∀ idx : Fin 2 → Fin 2,
      Continuous (fun β : ℝ ↦ ((f !₂[r * Real.cos β, r * Real.sin β]).comp idx : ℂ)) := fun idx ↦
    (continuous_polarComp_uncurry hf idx).comp (continuous_id.prodMk continuous_const)
  have h1 : IntervalIntegrable
      (fun β : ℝ ↦ (polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * m * β))
      volume 0 (2 * Real.pi) :=
    ((hcont ![0, 0]).mul (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
  have h2 : IntervalIntegrable
      (fun β : ℝ ↦ (polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * m * β))
      volume 0 (2 * Real.pi) :=
    ((hcont ![0, 1]).mul (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
  have h3 : IntervalIntegrable
      (fun β : ℝ ↦ (polarComp22 f β r : ℂ) * Complex.exp (-Complex.I * m * β))
      volume 0 (2 * Real.pi) :=
    ((hcont ![1, 1]).mul (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
  have heq : (fun β : ℝ ↦
      (c₁ * (polarComp11 f β r : ℂ) + c₂ * (polarComp12 f β r : ℂ) +
        c₃ * (polarComp22 f β r : ℂ)) *
        Complex.exp (-Complex.I * m * β)) =
      fun β : ℝ ↦
        c₁ * ((polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * m * β)) +
        c₂ * ((polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * m * β)) +
        c₃ * ((polarComp22 f β r : ℂ) * Complex.exp (-Complex.I * m * β)) := by
    ext β; ring
  rw [heq, intervalIntegral.integral_add ((h1.const_mul c₁).add (h2.const_mul c₂))
      (h3.const_mul c₃),
    intervalIntegral.integral_add (h1.const_mul c₁) (h2.const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, Complex.real_smul, tensorFourierA_apply,
    tensorFourierB_apply, tensorFourierC_apply, Complex.real_smul, Complex.real_smul,
    Complex.real_smul]
  ring

private lemma four_mul_vline_mode_master {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (w0 wmp wmm : ℂ)
    (eval : SymmetricTensor 2 → ℝ → ℝ)
    (heval : ∀ (T : SymmetricTensor 2) (γ : ℝ),
      (4 : ℂ) * (eval T γ : ℂ) =
        w0 * ((T.comp ![0, 0] : ℂ) + (T.comp ![1, 1] : ℂ)) +
        wmp * ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) +
          2 * Complex.I * (T.comp ![0, 1] : ℂ)) * Complex.exp (-2 * Complex.I * γ) +
        wmm * ((T.comp ![0, 0] : ℂ) - (T.comp ![1, 1] : ℂ) -
          2 * Complex.I * (T.comp ![0, 1] : ℂ)) * Complex.exp (2 * Complex.I * γ))
    (n : ℤ) (t : ℝ) :
    4 * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (((∫ s in (0 : ℝ)..(R - t),
            eval (f (circlePoint R φ + s • inwardRadial φ)) φ) +
          ∫ s in Set.Ioi (0 : ℝ),
            eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
              (φ + θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * n * φ)) =
      w0 * channelIntegral R θ n 1 (uPlus f n) t +
        wmp * channelIntegral R θ (n + 2) (Complex.exp (-2 * Complex.I * θ))
          (uMinusPlus f (n + 2)) t +
        wmm * channelIntegral R θ (n - 2) (Complex.exp (2 * Complex.I * θ))
          (uMinusMinus f (n - 2)) t := by
  let Pplus : ℝ → ℝ → ℂ := fun β r ↦ (polarComp11 f β r : ℂ) + (polarComp22 f β r : ℂ)
  let Pmp : ℝ → ℝ → ℂ := fun β r ↦
    (polarComp11 f β r : ℂ) - (polarComp22 f β r : ℂ) + 2 * Complex.I * (polarComp12 f β r : ℂ)
  let Pmm : ℝ → ℝ → ℂ := fun β r ↦
    (polarComp11 f β r : ℂ) - (polarComp22 f β r : ℂ) - 2 * Complex.I * (polarComp12 f β r : ℂ)
  have hPplus_cont : Continuous Pplus.uncurry :=
    (continuous_polarComp_uncurry hf.1.continuous ![0, 0]).add
      (continuous_polarComp_uncurry hf.1.continuous ![1, 1])
  have hPmp_cont : Continuous Pmp.uncurry :=
    ((continuous_polarComp_uncurry hf.1.continuous ![0, 0]).sub
      (continuous_polarComp_uncurry hf.1.continuous ![1, 1])).add
      (continuous_const.mul (continuous_polarComp_uncurry hf.1.continuous ![0, 1]))
  have hPmm_cont : Continuous Pmm.uncurry :=
    ((continuous_polarComp_uncurry hf.1.continuous ![0, 0]).sub
      (continuous_polarComp_uncurry hf.1.continuous ![1, 1])).sub
      (continuous_const.mul (continuous_polarComp_uncurry hf.1.continuous ![0, 1]))
  have hPplus_per : ∀ β r, Pplus (β + 2 * Real.pi) r = Pplus β r := fun β r ↦ by
    dsimp only [Pplus]; rw [polarComp11_add_two_pi, polarComp22_add_two_pi]
  have hPmp_per : ∀ β r, Pmp (β + 2 * Real.pi) r = Pmp β r := fun β r ↦ by
    dsimp only [Pmp]; rw [polarComp11_add_two_pi, polarComp12_add_two_pi, polarComp22_add_two_pi]
  have hPmm_per : ∀ β r, Pmm (β + 2 * Real.pi) r = Pmm β r := fun β r ↦ by
    dsimp only [Pmm]; rw [polarComp11_add_two_pi, polarComp12_add_two_pi, polarComp22_add_two_pi]
  have hPplus_supp : ∀ β r, R ≤ r → Pplus β r = 0 := fun β r hr ↦ by
    dsimp only [Pplus]
    rw [polarComp11_eq_zero_of_le hf β hr, polarComp22_eq_zero_of_le hf β hr]; simp
  have hPmp_supp : ∀ β r, R ≤ r → Pmp β r = 0 := fun β r hr ↦ by
    dsimp only [Pmp]
    rw [polarComp11_eq_zero_of_le hf β hr, polarComp12_eq_zero_of_le hf β hr,
      polarComp22_eq_zero_of_le hf β hr]; simp
  have hPmm_supp : ∀ β r, R ≤ r → Pmm β r = 0 := fun β r hr ↦ by
    dsimp only [Pmm]
    rw [polarComp11_eq_zero_of_le hf β hr, polarComp12_eq_zero_of_le hf β hr,
      polarComp22_eq_zero_of_le hf β hr]; simp
  have huPlus : ∀ (m : ℤ) (r : ℝ), (1 / (2 * Real.pi)) •
      (∫ β in (0 : ℝ)..(2 * Real.pi), Pplus β r * Complex.exp (-Complex.I * m * β)) =
      uPlus f m r := fun m r ↦ by
    simpa only [one_mul, zero_mul, add_zero, Pplus, uPlus_apply] using
      angular_fourier_linear f hf.1.continuous 1 0 1 m r
  have huMP : ∀ (m : ℤ) (r : ℝ), (1 / (2 * Real.pi)) •
      (∫ β in (0 : ℝ)..(2 * Real.pi), Pmp β r * Complex.exp (-Complex.I * m * β)) =
      uMinusPlus f m r := fun m r ↦ by
    have h := angular_fourier_linear f hf.1.continuous 1 (2 * Complex.I) (-1) m r
    have hlhs : (fun β : ℝ ↦ Pmp β r * Complex.exp (-Complex.I * m * β)) =
        fun β ↦ (1 * (polarComp11 f β r : ℂ) + (2 * Complex.I) * (polarComp12 f β r : ℂ) +
          (-1) * (polarComp22 f β r : ℂ)) * Complex.exp (-Complex.I * m * β) := by
      ext β; dsimp only [Pmp]; ring
    rw [hlhs, h, uMinusPlus_apply]; ring
  have huMM : ∀ (m : ℤ) (r : ℝ), (1 / (2 * Real.pi)) •
      (∫ β in (0 : ℝ)..(2 * Real.pi), Pmm β r * Complex.exp (-Complex.I * m * β)) =
      uMinusMinus f m r := fun m r ↦ by
    have h := angular_fourier_linear f hf.1.continuous 1 (-2 * Complex.I) (-1) m r
    have hlhs : (fun β : ℝ ↦ Pmm β r * Complex.exp (-Complex.I * m * β)) =
        fun β ↦ (1 * (polarComp11 f β r : ℂ) + (-2 * Complex.I) * (polarComp12 f β r : ℂ) +
          (-1) * (polarComp22 f β r : ℂ)) * Complex.exp (-Complex.I * m * β) := by
      ext β; dsimp only [Pmm]; ring
    rw [hlhs, h, uMinusMinus_apply]; ring
  let g1 : ℝ → ℂ := fun φ ↦
    (∫ r in t..R, Pplus φ r) * Complex.exp (Complex.I * (0 : ℤ) * φ) *
      Complex.exp (-Complex.I * n * φ)
  let g2 : ℝ → ℂ := fun φ ↦
    (∫ r in t..R, Pmp φ r) * Complex.exp (Complex.I * (-2 : ℤ) * φ) *
      Complex.exp (-Complex.I * n * φ)
  let g3 : ℝ → ℂ := fun φ ↦
    (∫ r in t..R, Pmm φ r) * Complex.exp (Complex.I * (2 : ℤ) * φ) *
      Complex.exp (-Complex.I * n * φ)
  let g4 : ℝ → ℂ := fun φ ↦
    (∫ s in Set.Ioi (0 : ℝ), Pplus (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
      Complex.exp (Complex.I * (0 : ℤ) * (φ + θ)) * Complex.exp (-Complex.I * n * φ)
  let g5 : ℝ → ℂ := fun φ ↦
    (∫ s in Set.Ioi (0 : ℝ), Pmp (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
      Complex.exp (Complex.I * (-2 : ℤ) * (φ + θ)) * Complex.exp (-Complex.I * n * φ)
  let g6 : ℝ → ℂ := fun φ ↦
    (∫ s in Set.Ioi (0 : ℝ), Pmm (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
      Complex.exp (Complex.I * (2 : ℤ) * (φ + θ)) * Complex.exp (-Complex.I * n * φ)
  have hv : ∀ φ : ℝ,
      (4 : ℂ) * (((∫ s in (0 : ℝ)..(R - t),
            eval (f (circlePoint R φ + s • inwardRadial φ)) φ) +
          ∫ s in Set.Ioi (0 : ℝ),
            eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
              (φ + θ) : ℝ) : ℂ) =
        w0 * (∫ r in t..R, Pplus φ r) +
        wmp * (∫ r in t..R, Pmp φ r) * Complex.exp (Complex.I * (-2 : ℤ) * φ) +
        wmm * (∫ r in t..R, Pmm φ r) * Complex.exp (Complex.I * (2 : ℤ) * φ) +
        w0 * (∫ s in Set.Ioi (0 : ℝ),
          Pplus (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) +
        wmp * (∫ s in Set.Ioi (0 : ℝ),
          Pmp (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
          Complex.exp (Complex.I * (-2 : ℤ) * (φ + θ)) +
        wmm * (∫ s in Set.Ioi (0 : ℝ),
          Pmm (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
          Complex.exp (Complex.I * (2 : ℤ) * (φ + θ)) := by
    intro φ
    rw [Complex.ofReal_add, mul_add]
    have hrad : (4 : ℂ) * ((∫ s in (0 : ℝ)..(R - t),
          eval (f (circlePoint R φ + s • inwardRadial φ)) φ : ℝ) : ℂ) =
        w0 * (∫ r in t..R, Pplus φ r) +
        wmp * (∫ r in t..R, Pmp φ r) * Complex.exp (Complex.I * (-2 : ℤ) * φ) +
        wmm * (∫ r in t..R, Pmm φ r) * Complex.exp (Complex.I * (2 : ℤ) * φ) := by
      have hsub : (∫ s in (0 : ℝ)..(R - t),
          eval (f (circlePoint R φ + s • inwardRadial φ)) φ) =
          ∫ r in t..R, eval (f !₂[r * Real.cos φ, r * Real.sin φ]) φ := by
        simp_rw [radialWorldPoint_eq_polar]
        rw [intervalIntegral.integral_comp_sub_left
          (fun r ↦ eval (f !₂[r * Real.cos φ, r * Real.sin φ]) φ) R]
        simp only [sub_sub_cancel, sub_zero]
      rw [hsub, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      have hint_p : IntervalIntegrable (fun r ↦ w0 * Pplus φ r) volume t R :=
        (continuous_const.mul
          (hPplus_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable t R
      have hint_mp : IntervalIntegrable
          (fun r ↦ wmp * Pmp φ r * Complex.exp (Complex.I * (-2 : ℤ) * φ)) volume t R :=
        ((continuous_const.mul
          (hPmp_cont.comp (continuous_const.prodMk continuous_id))).mul
          continuous_const).intervalIntegrable t R
      have hint_mm : IntervalIntegrable
          (fun r ↦ wmm * Pmm φ r * Complex.exp (Complex.I * (2 : ℤ) * φ)) volume t R :=
        ((continuous_const.mul
          (hPmm_cont.comp (continuous_const.prodMk continuous_id))).mul
          continuous_const).intervalIntegrable t R
      have hcongr : (∫ r in t..R,
          (4 : ℂ) * (eval (f !₂[r * Real.cos φ, r * Real.sin φ]) φ : ℂ)) =
          ∫ r in t..R,
            (w0 * Pplus φ r +
              wmp * Pmp φ r * Complex.exp (Complex.I * (-2 : ℤ) * φ) +
              wmm * Pmm φ r * Complex.exp (Complex.I * (2 : ℤ) * φ)) := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [heval]
        dsimp only [Pplus, Pmp, Pmm]
        simp only [polarComp11_apply, polarComp12_apply, polarComp22_apply]
        have hneg : Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * φ) =
            Complex.exp (-2 * Complex.I * φ) := by congr 1; push_cast; ring
        have hpos : Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * φ) =
            Complex.exp (2 * Complex.I * φ) := by congr 1; push_cast; ring
        rw [hneg, hpos]
      rw [hcongr, intervalIntegral.integral_add (hint_p.add hint_mp) hint_mm,
        intervalIntegral.integral_add hint_p hint_mp, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have hscat : (4 : ℂ) * ((∫ s in Set.Ioi (0 : ℝ),
          eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
            (φ + θ) : ℝ) : ℂ) =
        w0 * (∫ s in Set.Ioi (0 : ℝ),
          Pplus (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) +
        wmp * (∫ s in Set.Ioi (0 : ℝ),
          Pmp (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
          Complex.exp (Complex.I * (-2 : ℤ) * (φ + θ)) +
        wmm * (∫ s in Set.Ioi (0 : ℝ),
          Pmm (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖) *
          Complex.exp (Complex.I * (2 : ℤ) * (φ + θ)) := by
      have hofR : ((∫ s in Set.Ioi (0 : ℝ),
            eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
              (φ + θ) : ℝ) : ℂ) =
          ∫ s in Set.Ioi (0 : ℝ),
            (eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
              (φ + θ) : ℂ) :=
        (_root_.integral_ofReal (𝕜 := ℂ)).symm
      rw [hofR, ← MeasureTheory.integral_const_mul]
      have hi1 := (integrable_scatter_slice (R := R) (θ := θ)
        hPplus_cont hPplus_supp φ t).const_mul w0
      have hi2 := ((integrable_scatter_slice (R := R) (θ := θ)
        hPmp_cont hPmp_supp φ t).const_mul wmp).mul_const
        (Complex.exp (Complex.I * (-2 : ℤ) * (φ + θ)))
      have hi3 := ((integrable_scatter_slice (R := R) (θ := θ)
        hPmm_cont hPmm_supp φ t).const_mul wmm).mul_const
        (Complex.exp (Complex.I * (2 : ℤ) * (φ + θ)))
      have hcongr : (∫ s in Set.Ioi (0 : ℝ),
          (4 : ℂ) * (eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
            (φ + θ) : ℂ)) =
          ∫ s in Set.Ioi (0 : ℝ),
            (w0 * Pplus (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ +
              wmp * Pmp (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ *
                Complex.exp (Complex.I * (-2 : ℤ) * (φ + θ)) +
              wmm * Pmm (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ *
                Complex.exp (Complex.I * (2 : ℤ) * (φ + θ))) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [scatterWorldPoint_eq_polar, heval]
        dsimp only [Pplus, Pmp, Pmm]
        simp only [polarComp11_apply, polarComp12_apply, polarComp22_apply]
        have hneg' : Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * ((φ : ℂ) + (θ : ℂ))) =
            Complex.exp (-2 * Complex.I * ((φ + θ : ℝ) : ℂ)) := by congr 1; push_cast; ring
        have hpos' : Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * ((φ : ℂ) + (θ : ℂ))) =
            Complex.exp (2 * Complex.I * ((φ + θ : ℝ) : ℂ)) := by congr 1; push_cast; ring
        rw [hneg', hpos']
      rw [hcongr]
      have hi12 : Integrable (fun s ↦
          w0 * Pplus (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ +
            wmp * Pmp (φ + scatterPolarAngle t θ s) ‖scatterPoint t θ s‖ *
              Complex.exp (Complex.I * (-2 : ℤ) * (φ + θ))) (volume.restrict (Set.Ioi 0)) :=
        hi1.add hi2
      rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
        MeasureTheory.integral_const_mul]
    rw [hrad, hscat]; ring
  have hi1 := intervalIntegrable_radial_mode (R := R) hPplus_cont 0 n t
  have hi2 := intervalIntegrable_radial_mode (R := R) hPmp_cont (-2) n t
  have hi3 := intervalIntegrable_radial_mode (R := R) hPmm_cont 2 n t
  have hi4 := intervalIntegrable_scatter_mode (R := R) (θ := θ) hPplus_cont hPplus_supp 0 n t
  have hi5 := intervalIntegrable_scatter_mode (R := R) (θ := θ) hPmp_cont hPmp_supp (-2) n t
  have hi6 := intervalIntegrable_scatter_mode (R := R) (θ := θ) hPmm_cont hPmm_supp 2 n t
  have hcongr : (fun φ : ℝ ↦ (4 : ℂ) * ((((∫ s in (0 : ℝ)..(R - t),
            eval (f (circlePoint R φ + s • inwardRadial φ)) φ) +
          ∫ s in Set.Ioi (0 : ℝ),
            eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
              (φ + θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * n * φ))) =
      fun φ ↦ w0 * g1 φ + wmp * g2 φ + wmm * g3 φ + w0 * g4 φ + wmp * g5 φ + wmm * g6 φ := by
    ext φ; rw [← mul_assoc, hv φ]
    dsimp only [g1, g2, g3, g4, g5, g6]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]; ring
  have hlhs : 4 * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (((∫ s in (0 : ℝ)..(R - t),
            eval (f (circlePoint R φ + s • inwardRadial φ)) φ) +
          ∫ s in Set.Ioi (0 : ℝ),
            eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
              (φ + θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * n * φ)) =
      w0 * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), g1 φ) +
      wmp * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), g2 φ) +
      wmm * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), g3 φ) +
      w0 * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), g4 φ) +
      wmp * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), g5 φ) +
      wmm * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi), g6 φ) := by
    have h4 : 4 * ((1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (((∫ s in (0 : ℝ)..(R - t),
              eval (f (circlePoint R φ + s • inwardRadial φ)) φ) +
            ∫ s in Set.Ioi (0 : ℝ),
              eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
                (φ + θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * n * φ)) =
        (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (4 : ℂ) * ((((∫ s in (0 : ℝ)..(R - t),
              eval (f (circlePoint R φ + s • inwardRadial φ)) φ) +
            ∫ s in Set.Ioi (0 : ℝ),
              eval (f (circlePoint R φ + (R - t) • inwardRadial φ + s • scatteredDir θ φ))
                (φ + θ) : ℝ) : ℂ) * Complex.exp (-Complex.I * n * φ)) := by
      rw [intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul]; ring
    rw [h4, hcongr]
    have ha1 := hi1.const_mul w0; have ha2 := hi2.const_mul wmp; have ha3 := hi3.const_mul wmm
    have ha4 := hi4.const_mul w0; have ha5 := hi5.const_mul wmp; have ha6 := hi6.const_mul wmm
    rw [intervalIntegral.integral_add ((((ha1.add ha2).add ha3).add ha4).add ha5) ha6,
      intervalIntegral.integral_add (((ha1.add ha2).add ha3).add ha4) ha5,
      intervalIntegral.integral_add ((ha1.add ha2).add ha3) ha4,
      intervalIntegral.integral_add (ha1.add ha2) ha3, intervalIntegral.integral_add ha1 ha2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [Complex.real_smul]; ring
  rw [hlhs]
  dsimp only [g1, g2, g3, g4, g5, g6]
  rw [radial_mode_integral_eq R hPplus_cont huPlus 0 n t,
    radial_mode_integral_eq R hPmp_cont huMP (-2) n t,
    radial_mode_integral_eq R hPmm_cont huMM 2 n t,
    scatter_mode_integral_eq (R := R) (θ := θ) hPplus_cont hPplus_per hPplus_supp huPlus 0 n t,
    scatter_mode_integral_eq (R := R) (θ := θ) hPmp_cont hPmp_per hPmp_supp huMP (-2) n t,
    scatter_mode_integral_eq (R := R) (θ := θ) hPmm_cont hPmm_per hPmm_supp huMM 2 n t]
  simp only [sub_zero, sub_neg_eq_add, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, channelIntegral_apply]
  have hexp_neg : Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * θ) =
      Complex.exp (-2 * Complex.I * θ) := by congr 1; push_cast; ring
  have hexp_pos : Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * θ) =
      Complex.exp (2 * Complex.I * θ) := by congr 1; push_cast; ring
  rw [hexp_neg, hexp_pos]; ring

/-- **Exact angular Fourier expansion of $4 F_n(t)$**:
the scattered terms carry the distinct phase weights $1$, $e^{-2i\theta}$, and $e^{2i\theta}$
(and radial integrals over $[t, R]$ have $\beta = 0$, hence no $e^{in\beta}$ factor). -/
theorem four_mul_dataFourierF_eq {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    4 * dataFourierF R θ f n t =
      2 * channelIntegral R θ n 1 (uPlus f n) t +
        channelIntegral R θ (n + 2) (Complex.exp (-2 * Complex.I * θ))
          (uMinusPlus f (n + 2)) t +
        channelIntegral R θ (n - 2) (Complex.exp (2 * Complex.I * θ))
          (uMinusMinus f (n - 2)) t := by
  have h := four_mul_vline_mode_master (R := R) (θ := θ) hf 2 1 1
    (fun T γ ↦ T (fun _ ↦ inwardRadial γ))
    (fun T γ ↦ by simpa only [one_mul] using four_mul_inwardRadial_quad T γ) n t
  simpa only [one_mul, dataFourierF_apply, vLineF_apply, longitudinalVLineTransform_eq_integral,
    scatteredDir_def] using h

/-- **Exact angular Fourier expansion of $4 G_n(t)$** with distinct channel phase weights. -/
theorem four_mul_dataFourierG_eq {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    4 * dataFourierG R θ f n t =
      2 * channelIntegral R θ n 1 (uPlus f n) t -
        channelIntegral R θ (n + 2) (Complex.exp (-2 * Complex.I * θ))
          (uMinusPlus f (n + 2)) t -
        channelIntegral R θ (n - 2) (Complex.exp (2 * Complex.I * θ))
          (uMinusMinus f (n - 2)) t := by
  have h := four_mul_vline_mode_master (R := R) (θ := θ) hf 2 (-1) (-1)
    (fun T γ ↦ T (fun _ ↦ inwardRadialPerp γ))
    (fun T γ ↦ by linear_combination four_mul_inwardRadialPerp_quad T γ) n t
  have hlhs : 4 * dataFourierG R θ f n t =
      2 * channelIntegral R θ n 1 (uPlus f n) t +
        (-1) * channelIntegral R θ (n + 2) (Complex.exp (-2 * Complex.I * θ))
          (uMinusPlus f (n + 2)) t +
        (-1) * channelIntegral R θ (n - 2) (Complex.exp (2 * Complex.I * θ))
          (uMinusMinus f (n - 2)) t := by
    simpa only [dataFourierG_apply, vLineG_apply, transverseVLineTransform_eq_integral,
      scatteredDirPerp_def] using h
  linear_combination hlhs

/-- **Exact angular Fourier expansion of $4 H_n(t)$** with distinct channel phase weights. -/
theorem four_mul_dataFourierH_eq {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    4 * dataFourierH R θ f n t =
      -Complex.I * channelIntegral R θ (n + 2) (Complex.exp (-2 * Complex.I * θ))
          (uMinusPlus f (n + 2)) t +
        Complex.I * channelIntegral R θ (n - 2) (Complex.exp (2 * Complex.I * θ))
          (uMinusMinus f (n - 2)) t := by
  have h := four_mul_vline_mode_master (R := R) (θ := θ) hf 0 (-Complex.I) Complex.I
    (fun T γ ↦ T (mixedDirVec (inwardRadial γ) (inwardRadialPerp γ) 2 1))
    (fun T γ ↦ by linear_combination four_mul_mixed_quad T γ) n t
  have hlhs : 4 * dataFourierH R θ f n t =
      0 * channelIntegral R θ n 1 (uPlus f n) t +
        (-Complex.I) * channelIntegral R θ (n + 2) (Complex.exp (-2 * Complex.I * θ))
          (uMinusPlus f (n + 2)) t +
        Complex.I * channelIntegral R θ (n - 2) (Complex.exp (2 * Complex.I * θ))
          (uMinusMinus f (n - 2)) t := by
    simpa only [dataFourierH_apply, vLineH_apply, mixedVLineTransform_eq_eval,
      scatteredDir_def, scatteredDirPerp_def] using h
  linear_combination hlhs

/-- **First decoupled channel identity** (repaired equation `(eq:F_n + G_n)`):
$F_n(t) + G_n(t) = \int_t^R (a_n(r) + c_n(r))\,dr + \int_I (a_n(r) + c_n(r)) e^{in\beta}\,ds$
(with weight $1$, not $e^{2i\theta}$). -/
theorem decoupledData1_eq_channelIntegral {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    decoupledData1 R θ f n t = channelIntegral R θ n 1 (uPlus f n) t := by
  have hF := four_mul_dataFourierF_eq (R := R) (θ := θ) hf n t
  have hG := four_mul_dataFourierG_eq (R := R) (θ := θ) hf n t
  rw [decoupledData1_apply]
  linear_combination (hF + hG) / 4

/-- **Second decoupled channel identity** (repaired equation `(F_{n-2} - G_n + 2iH_n)`):
$F_{n-2}(t) - G_{n-2}(t) + 2 i H_{n-2}(t) = \int_t^R u^{-,+}_n(r)\,dr + e^{-2i\theta}
\int_I u^{-,+}_n(r) e^{in\beta}\,ds$ (with weight $e^{-2i\theta}$, not $e^{2i\theta}$). -/
theorem decoupledData2_eq_channelIntegral {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    decoupledData2 R θ f n t =
      channelIntegral R θ n (Complex.exp (-2 * Complex.I * θ)) (uMinusPlus f n) t := by
  have hF := four_mul_dataFourierF_eq (R := R) (θ := θ) hf (n - 2) t
  have hG := four_mul_dataFourierG_eq (R := R) (θ := θ) hf (n - 2) t
  have hH := four_mul_dataFourierH_eq (R := R) (θ := θ) hf (n - 2) t
  have hidx : n - 2 + 2 = n := sub_add_cancel n 2
  rw [hidx] at hF hG hH
  rw [decoupledData2_apply]
  have hcomb : (4 * dataFourierF R θ f (n - 2) t - 4 * dataFourierG R θ f (n - 2) t +
        2 * Complex.I * (4 * dataFourierH R θ f (n - 2) t)) =
      4 * channelIntegral R θ n (Complex.exp (-2 * Complex.I * θ)) (uMinusPlus f n) t := by
    rw [hF, hG, hH]
    linear_combination
      (-2 * channelIntegral R θ n (Complex.exp (-2 * Complex.I * θ)) (uMinusPlus f n) t +
        2 * channelIntegral R θ (n - 2 - 2) (Complex.exp (2 * Complex.I * θ))
          (uMinusMinus f (n - 2 - 2)) t) * Complex.I_sq
  linear_combination hcomb / 4

/-- **Third decoupled channel identity** (repaired equation `(F_{n+2} - G_n - 2iH_n)`):
$F_{n+2}(t) - G_{n+2}(t) - 2 i H_{n+2}(t) = \int_t^R u^{-,-}_n(r)\,dr + e^{2i\theta}
\int_I u^{-,-}_n(r) e^{in\beta}\,ds$. -/
theorem decoupledData3_eq_channelIntegral {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    decoupledData3 R θ f n t =
      channelIntegral R θ n (Complex.exp (2 * Complex.I * θ)) (uMinusMinus f n) t := by
  have hF := four_mul_dataFourierF_eq (R := R) (θ := θ) hf (n + 2) t
  have hG := four_mul_dataFourierG_eq (R := R) (θ := θ) hf (n + 2) t
  have hH := four_mul_dataFourierH_eq (R := R) (θ := θ) hf (n + 2) t
  have hidx : n + 2 - 2 = n := add_sub_cancel_right n 2
  rw [hidx] at hF hG hH
  rw [decoupledData3_apply]
  have hcomb : (4 * dataFourierF R θ f (n + 2) t - 4 * dataFourierG R θ f (n + 2) t -
        2 * Complex.I * (4 * dataFourierH R θ f (n + 2) t)) =
      4 * channelIntegral R θ n (Complex.exp (2 * Complex.I * θ)) (uMinusMinus f n) t := by
    rw [hF, hG, hH]
    linear_combination
      (2 * channelIntegral R θ (n + 2 + 2) (Complex.exp (-2 * Complex.I * θ))
          (uMinusPlus f (n + 2 + 2)) t -
        2 * channelIntegral R θ n (Complex.exp (2 * Complex.I * θ)) (uMinusMinus f n) t) *
        Complex.I_sq
  linear_combination hcomb / 4

private lemma intervalIntegrable_uPlus {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t R' : ℝ) :
    IntervalIntegrable (uPlus f n) volume t R' :=
  ((continuous_tensorFourierA hf.1.continuous n).add
    (continuous_tensorFourierC hf.1.continuous n)).intervalIntegrable t R'

private lemma intervalIntegrable_uMinusPlus {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t R' : ℝ) :
    IntervalIntegrable (uMinusPlus f n) volume t R' :=
  (((continuous_tensorFourierA hf.1.continuous n).sub
    (continuous_tensorFourierC hf.1.continuous n)).add
    (continuous_const.mul (continuous_tensorFourierB hf.1.continuous n))).intervalIntegrable t R'

private lemma intervalIntegrable_uMinusMinus {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t R' : ℝ) :
    IntervalIntegrable (uMinusMinus f n) volume t R' :=
  (((continuous_tensorFourierA hf.1.continuous n).sub
    (continuous_tensorFourierC hf.1.continuous n)).sub
    (continuous_const.mul (continuous_tensorFourierB hf.1.continuous n))).intervalIntegrable t R'

/-- **Repaired radial-and-scattered Fourier identity for $a_n$**: expresses the data combination
in terms of the radial part $4 \int_t^R a_n(r)\,dr$ (no factor $i$ and no $e^{in\beta}$) and the
three channel-weighted scattered integrals. -/
theorem repaired_fourierCoeff_a {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    (2 * dataFourierF R θ f n t + dataFourierF R θ f (n + 2) t + dataFourierF R θ f (n - 2) t) +
      (2 * dataFourierG R θ f n t - dataFourierG R θ f (n + 2) t - dataFourierG R θ f (n - 2) t) +
      2 * Complex.I * (dataFourierH R θ f (n - 2) t - dataFourierH R θ f (n + 2) t) =
      4 * (∫ r in t..R, tensorFourierA f n r) +
        2 * brokenRayAngularIntegral θ n (uPlus f n) t +
        Complex.exp (-2 * Complex.I * θ) * brokenRayAngularIntegral θ n (uMinusPlus f n) t +
        Complex.exp (2 * Complex.I * θ) * brokenRayAngularIntegral θ n (uMinusMinus f n) t := by
  have h1 := decoupledData1_eq_channelIntegral (R := R) (θ := θ) hf n t
  have h2 := decoupledData2_eq_channelIntegral (R := R) (θ := θ) hf n t
  have h3 := decoupledData3_eq_channelIntegral (R := R) (θ := θ) hf n t
  have hlhs :
      (2 * dataFourierF R θ f n t + dataFourierF R θ f (n + 2) t + dataFourierF R θ f (n - 2) t) +
        (2 * dataFourierG R θ f n t - dataFourierG R θ f (n + 2) t -
          dataFourierG R θ f (n - 2) t) +
        2 * Complex.I * (dataFourierH R θ f (n - 2) t - dataFourierH R θ f (n + 2) t) =
      2 * decoupledData1 R θ f n t + decoupledData2 R θ f n t + decoupledData3 R θ f n t := by
    simp only [decoupledData1_apply, decoupledData2_apply, decoupledData3_apply]; ring
  have hint_p := intervalIntegrable_uPlus hf n t R
  have hint_mp := intervalIntegrable_uMinusPlus hf n t R
  have hint_mm := intervalIntegrable_uMinusMinus hf n t R
  have hrad_sum : 2 * (∫ r in t..R, uPlus f n r) + (∫ r in t..R, uMinusPlus f n r) +
      (∫ r in t..R, uMinusMinus f n r) = 4 * (∫ r in t..R, tensorFourierA f n r) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint_p.const_mul 2) hint_mp,
      ← intervalIntegral.integral_add ((hint_p.const_mul 2).add hint_mp) hint_mm,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ uPlus_add_uMinusPlus_add_uMinusMinus f n r
  rw [hlhs, h1, h2, h3]
  simp only [channelIntegral_apply, one_mul]
  linear_combination hrad_sum

/-- **Repaired radial-and-scattered Fourier identity for $b_n$**: expresses the data combination
in terms of the radial part $4 i \int_t^R b_n(r)\,dr$ and channel-weighted scattered integrals. -/
theorem repaired_fourierCoeff_b {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    (dataFourierF R θ f (n - 2) t - dataFourierF R θ f (n + 2) t) -
      (dataFourierG R θ f (n - 2) t - dataFourierG R θ f (n + 2) t) +
      2 * Complex.I * (dataFourierH R θ f (n - 2) t + dataFourierH R θ f (n + 2) t) =
      4 * Complex.I * (∫ r in t..R, tensorFourierB f n r) +
        Complex.exp (-2 * Complex.I * θ) * brokenRayAngularIntegral θ n (uMinusPlus f n) t -
        Complex.exp (2 * Complex.I * θ) * brokenRayAngularIntegral θ n (uMinusMinus f n) t := by
  have h2 := decoupledData2_eq_channelIntegral (R := R) (θ := θ) hf n t
  have h3 := decoupledData3_eq_channelIntegral (R := R) (θ := θ) hf n t
  have hlhs :
      (dataFourierF R θ f (n - 2) t - dataFourierF R θ f (n + 2) t) -
        (dataFourierG R θ f (n - 2) t - dataFourierG R θ f (n + 2) t) +
        2 * Complex.I * (dataFourierH R θ f (n - 2) t + dataFourierH R θ f (n + 2) t) =
      decoupledData2 R θ f n t - decoupledData3 R θ f n t := by
    simp only [decoupledData2_apply, decoupledData3_apply]; ring
  have hint_mp := intervalIntegrable_uMinusPlus hf n t R
  have hint_mm := intervalIntegrable_uMinusMinus hf n t R
  have hrad_sum : (∫ r in t..R, uMinusPlus f n r) - (∫ r in t..R, uMinusMinus f n r) =
      4 * Complex.I * (∫ r in t..R, tensorFourierB f n r) := by
    rw [← intervalIntegral.integral_sub hint_mp hint_mm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ uMinusPlus_sub_uMinusMinus f n r
  rw [hlhs, h2, h3]
  simp only [channelIntegral_apply]
  linear_combination hrad_sum

/-- **Repaired radial-and-scattered Fourier identity for $c_n$**: expresses the data combination
in terms of the radial part $4 \int_t^R c_n(r)\,dr$ and channel-weighted scattered integrals. -/
theorem repaired_fourierCoeff_c {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) (t : ℝ) :
    (2 * dataFourierF R θ f n t - dataFourierF R θ f (n - 2) t - dataFourierF R θ f (n + 2) t) +
      (2 * dataFourierG R θ f n t + dataFourierG R θ f (n - 2) t + dataFourierG R θ f (n + 2) t) +
      2 * Complex.I * (dataFourierH R θ f (n + 2) t - dataFourierH R θ f (n - 2) t) =
      4 * (∫ r in t..R, tensorFourierC f n r) +
        2 * brokenRayAngularIntegral θ n (uPlus f n) t -
        Complex.exp (-2 * Complex.I * θ) * brokenRayAngularIntegral θ n (uMinusPlus f n) t -
        Complex.exp (2 * Complex.I * θ) * brokenRayAngularIntegral θ n (uMinusMinus f n) t := by
  have h1 := decoupledData1_eq_channelIntegral (R := R) (θ := θ) hf n t
  have h2 := decoupledData2_eq_channelIntegral (R := R) (θ := θ) hf n t
  have h3 := decoupledData3_eq_channelIntegral (R := R) (θ := θ) hf n t
  have hlhs :
      (2 * dataFourierF R θ f n t - dataFourierF R θ f (n - 2) t - dataFourierF R θ f (n + 2) t) +
        (2 * dataFourierG R θ f n t + dataFourierG R θ f (n - 2) t +
          dataFourierG R θ f (n + 2) t) +
        2 * Complex.I * (dataFourierH R θ f (n + 2) t - dataFourierH R θ f (n - 2) t) =
      2 * decoupledData1 R θ f n t - decoupledData2 R θ f n t - decoupledData3 R θ f n t := by
    simp only [decoupledData1_apply, decoupledData2_apply, decoupledData3_apply]; ring
  have hint_p := intervalIntegrable_uPlus hf n t R
  have hint_mp := intervalIntegrable_uMinusPlus hf n t R
  have hint_mm := intervalIntegrable_uMinusMinus hf n t R
  have hrad_sum : 2 * (∫ r in t..R, uPlus f n r) - (∫ r in t..R, uMinusPlus f n r) -
      (∫ r in t..R, uMinusMinus f n r) = 4 * (∫ r in t..R, tensorFourierC f n r) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_p.const_mul 2) hint_mp,
      ← intervalIntegral.integral_sub ((hint_p.const_mul 2).sub hint_mp) hint_mm,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ uPlus_sub_uMinusPlus_sub_uMinusMinus f n r
  rw [hlhs, h1, h2, h3]
  simp only [channelIntegral_apply, one_mul]
  linear_combination hrad_sum

/-- **Counterexample to uniform $e^{2i\theta}$-weighted channel decoupling**: for $R = 2$,
$\theta = \pi / 6 \in (0, \pi / 2)$, $t = 1 / 4 \in (0, R)$, and $n = 0$, there exists a smooth
compactly supported symmetric $2$-tensor field
$\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ for which the uniform
$e^{2i\theta}$-weighted formulas for $F_n + G_n$, $a_n$, and $c_n$ all fail. -/
theorem exists_errata_prop_4_1_counterexample :
    ∃ (R θ t : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧ 0 < t ∧ t < R ∧
      IsSmoothCompactInDisk R f ∧
      decoupledData1 R θ f 0 t ≠
        (∫ r in t..R, uPlus f 0 r) +
          Complex.exp (2 * Complex.I * θ) * brokenRayAngularIntegral θ 0 (uPlus f 0) t ∧
      (2 * dataFourierF R θ f 0 t + dataFourierF R θ f 2 t + dataFourierF R θ f (-2) t) +
        (2 * dataFourierG R θ f 0 t - dataFourierG R θ f 2 t - dataFourierG R θ f (-2) t) +
        2 * Complex.I * (dataFourierH R θ f (-2) t - dataFourierH R θ f 2 t) ≠
        4 * Complex.I * ((∫ r in t..R, tensorFourierA f 0 r) +
          Complex.exp (2 * Complex.I * θ) *
            brokenRayAngularIntegral θ 0 (tensorFourierA f 0) t) ∧
      (2 * dataFourierF R θ f 0 t - dataFourierF R θ f (-2) t - dataFourierF R θ f 2 t) +
        (2 * dataFourierG R θ f 0 t + dataFourierG R θ f (-2) t + dataFourierG R θ f 2 t) +
        2 * Complex.I * (dataFourierH R θ f 2 t - dataFourierH R θ f (-2) t) ≠
        4 * ((∫ r in t..R, tensorFourierC f 0 r) +
          Complex.exp (2 * Complex.I * θ) *
            brokenRayAngularIntegral θ 0 (tensorFourierC f 0) t) := by
  let R : ℝ := 2
  let θ : ℝ := Real.pi / 6
  let t : ℝ := 1 / 4
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let T₀ : SymmetricTensor 2 := SymmetricTensor.symPow e₀ 2 + SymmetricTensor.symPow e₁ 2
  have he_inner : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x i := fun i x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [EuclideanSpace.single]
  have hT₀_00 : T₀.comp ![0, 0] = 1 := by
    simp [T₀, e₀, e₁, SymmetricTensor.comp_apply, Fin.prod_univ_two, he_inner,
      EuclideanSpace.single]
  have hT₀_01 : T₀.comp ![0, 1] = 0 := by
    simp [T₀, e₀, e₁, SymmetricTensor.comp_apply, Fin.prod_univ_two, he_inner,
      EuclideanSpace.single]
  have hT₀_11 : T₀.comp ![1, 1] = 1 := by
    simp [T₀, e₀, e₁, SymmetricTensor.comp_apply, Fin.prod_univ_two, he_inner,
      EuclideanSpace.single]
  let ρ : ℝ → ℝ := fun r ↦ Real.smoothTransition (2 * (1 - r))
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ρ ‖x‖
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (1 - ‖y‖)) 0 := by
        fun_prop
      have hgt : (1 : ℝ) < (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (1 - ‖y‖)) 0 := by simp
      have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), 1 ≤ 2 * (1 - ‖y‖) :=
        hcont.eventually (le_mem_nhds hgt)
      exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (hev.mono fun _ hy ↦ Real.smoothTransition.one_of_one_le hy)
    · exact Real.smoothTransition.contDiffAt.comp x
        (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.norm ℝ hx)))
  have hφ_zero : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖x‖ → φ x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ_disk : IsSmoothCompactInDisk R φ := by
    have hsupp : tsupport φ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      closure_minimal (fun x hx ↦ by
        by_contra hmem
        rw [mem_closedBall_zero_iff, not_le] at hmem
        exact hx (hφ_zero x hmem.le)) Metric.isClosed_closedBall
    exact ⟨hφ_cd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (subset_closure.trans hsupp), hsupp.trans (Metric.closedBall_subset_ball (by norm_num [R]))⟩
  let f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 := fun x ↦ φ x • T₀
  have hf_disk : IsSmoothCompactInDisk R f := isSmoothCompactInDisk_smul_const hφ_disk T₀
  have hrad_val : ∀ (β r : ℝ), φ !₂[r * Real.cos β, r * Real.sin β] = ρ |r| := fun β r ↦ by
    dsimp only [φ]
    rw [show !₂[r * Real.cos β, r * Real.sin β] = circlePoint r β from rfl, norm_circlePoint]
  have hA0 : ∀ r : ℝ, tensorFourierA f 0 r = (ρ |r| : ℂ) := fun r ↦ by
    rw [tensorFourierA_apply, intervalIntegral.integral_congr (g := fun _ ↦ (ρ |r| : ℂ))
      fun β _ ↦ by simp only [polarComp11_apply, f, SymmetricTensor.comp_smul, hT₀_00, mul_one,
        hrad_val, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero],
      intervalIntegral.integral_const, sub_zero, smul_smul, one_div,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hB0 : ∀ r : ℝ, tensorFourierB f 0 r = 0 := fun r ↦ by
    rw [tensorFourierB_apply, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun β _ ↦ by
      simp [polarComp12_apply, f, SymmetricTensor.comp_smul, hT₀_01],
      intervalIntegral.integral_zero, smul_zero]
  have hC0 : ∀ r : ℝ, tensorFourierC f 0 r = (ρ |r| : ℂ) := fun r ↦ by
    rw [tensorFourierC_apply, intervalIntegral.integral_congr (g := fun _ ↦ (ρ |r| : ℂ))
      fun β _ ↦ by simp only [polarComp22_apply, f, SymmetricTensor.comp_smul, hT₀_11, mul_one,
        hrad_val, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero],
      intervalIntegral.integral_const, sub_zero, smul_smul, one_div,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hMP0 : uMinusPlus f 0 = 0 := by ext r; rw [uMinusPlus_apply, hA0, hB0, hC0]; simp
  have hMM0 : uMinusMinus f 0 = 0 := by ext r; rw [uMinusMinus_apply, hA0, hB0, hC0]; simp
  have hP0 : ∀ r : ℝ, uPlus f 0 r = 2 * (ρ |r| : ℂ) := fun r ↦ by rw [uPlus_apply, hA0, hC0]; ring
  let Iscat : ℝ := ∫ s in Set.Ioi (0 : ℝ), ρ ‖scatterPoint t θ s‖
  have hIscat_pos : 0 < Iscat := by
    let g : ℝ → ℝ := fun s ↦ ρ ‖scatterPoint t θ s‖
    have hg_cont : Continuous g := by
      have hsp : Continuous (scatterPoint t θ) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
      exact Real.smoothTransition.continuous.comp
        (continuous_const.mul (continuous_const.sub (continuous_norm.comp hsp)))
    have hg_zero : ∀ s : ℝ, 3 ≤ s → g s = 0 := fun s hs ↦ by
      have hge : (1 : ℝ) ≤ ‖scatterPoint t θ s‖ :=
        scatterPoint_norm_ge_of_ge (R := 1) (t := t) (θ := θ) (by
          rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), abs_of_pos (by norm_num [t] : 0 < t)]
          dsimp only [t]; linarith)
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
      have hIoc : IntegrableOn g (Set.Ioc 0 3) :=
        hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp
        (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hIoc).congr
          (Filter.Eventually.of_forall fun s ↦ ?_))
      by_cases hs0 : 0 < s
      · by_cases hs3 : s ≤ 3
        · simp [hs0, hs3]
        · push Not at hs3; simp [hs0, hs3.not_ge, hg_zero s hs3.le]
      · simp [hs0]
    have hg_one : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 4), g s = 1 := fun s hs ↦ by
      have hsp_sq : ‖scatterPoint t θ s‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [scatterPoint_norm_sq]
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
          ⟨by dsimp only [θ]; linarith [Real.pi_pos], by dsimp only [θ]; linarith [Real.pi_pos]⟩
        dsimp only [t]
        nlinarith [hs.1, hs.2, Real.cos_le_one θ, Real.cos_sq_add_sin_sq θ]
      exact Real.smoothTransition.one_of_one_le
        (by linarith [le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsp_sq])
    have hmono : (∫ s in Set.Ioc (0 : ℝ) (1 / 4), g s) ≤ Iscat :=
      MeasureTheory.setIntegral_mono_set hg_int
        (Filter.Eventually.of_forall fun _ ↦ Real.smoothTransition.nonneg _)
        (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have hval : (∫ s in Set.Ioc (0 : ℝ) (1 / 4), g s) = 1 / 4 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hg_one,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
    linarith
  have hofR_scat : (∫ s in Set.Ioi (0 : ℝ), (ρ ‖scatterPoint t θ s‖ : ℂ)) = (Iscat : ℂ) :=
    _root_.integral_ofReal (𝕜 := ℂ)
  have hbr_of_eq : ∀ F : ℝ → ℂ, (∀ r, F r = (ρ |r| : ℂ)) →
      brokenRayAngularIntegral θ 0 F t = (Iscat : ℂ) := fun F hF ↦ by
    rw [brokenRayAngularIntegral_apply]
    simp_rw [hF, abs_of_nonneg (norm_nonneg _), Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one]
    exact hofR_scat
  have hbrA := hbr_of_eq _ hA0
  have hbrC := hbr_of_eq _ hC0
  have hbrP : brokenRayAngularIntegral θ 0 (uPlus f 0) t = 2 * (Iscat : ℂ) := by
    rw [brokenRayAngularIntegral_apply]
    simp_rw [hP0, abs_of_nonneg (norm_nonneg _), Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, MeasureTheory.integral_const_mul, hofR_scat]
  have hbrMP : brokenRayAngularIntegral θ 0 (uMinusPlus f 0) t = 0 := by
    simp [brokenRayAngularIntegral_apply, hMP0]
  have hbrMM : brokenRayAngularIntegral θ 0 (uMinusMinus f 0) t = 0 := by
    simp [brokenRayAngularIntegral_apply, hMM0]
  have hexp_eval : Complex.exp (2 * Complex.I * θ) =
      ((Real.cos (Real.pi / 3) : ℝ) : ℂ) + ((Real.sin (Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    rw [show 2 * Complex.I * (θ : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      dsimp only [θ]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_ne_one : Complex.exp (2 * Complex.I * θ) ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    rw [hexp_eval] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, add_zero] at him
    linarith [Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 3) (by positivity)
      (by linarith [Real.pi_pos])]
  have hIrad_nonneg : 0 ≤ ∫ r in t..R, ρ |r| :=
    intervalIntegral.integral_nonneg (by norm_num [t, R]) fun _ _ ↦ Real.smoothTransition.nonneg _
  have hradA : (∫ r in t..R, tensorFourierA f 0 r) = ((∫ r in t..R, ρ |r| : ℝ) : ℂ) := by
    simp_rw [hA0]; exact intervalIntegral.integral_ofReal
  refine ⟨R, θ, t, f, by norm_num [R], by positivity, by dsimp only [θ]; linarith [Real.pi_pos],
    by norm_num [t], by norm_num [t, R], hf_disk, ?_, ?_, ?_⟩
  · rw [decoupledData1_eq_channelIntegral hf_disk 0 t, channelIntegral_apply, one_mul, hbrP]
    intro heq
    have hzero : (1 - Complex.exp (2 * Complex.I * θ)) * (2 * (Iscat : ℂ)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact hexp_ne_one (sub_eq_zero.mp h1).symm
    · exact hIscat_pos.ne'
        (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero))
  · have hrep := repaired_fourierCoeff_a (θ := θ) hf_disk 0 t
    norm_num only at hrep
    rw [hrep, hbrP, hbrMP, hbrMM, hbrA, hradA, mul_zero, mul_zero, add_zero, add_zero]
    intro heq
    have hre := congrArg Complex.re heq
    rw [hexp_eval] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, Complex.add_im] at hre
    nlinarith [Real.sin_pi_div_three, Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  · have hrep := repaired_fourierCoeff_c (θ := θ) hf_disk 0 t
    norm_num only at hrep
    rw [hrep, hbrP, hbrMP, hbrMM, hbrC, mul_zero, mul_zero, sub_zero, sub_zero]
    intro heq
    have hzero : (1 - Complex.exp (2 * Complex.I * θ)) * (4 * (Iscat : ℂ)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact hexp_ne_one (sub_eq_zero.mp h1).symm
    · exact hIscat_pos.ne' (Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp h2).resolve_left (by norm_num)))

end FourierDecoupling
end Papers.arxiv_2502_05128
