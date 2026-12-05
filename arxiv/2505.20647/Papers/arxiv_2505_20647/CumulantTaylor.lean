module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Langmore, "Moment Expansions of the
   Energy Distance", arXiv:2505.20647 (v1), https://arxiv.org/abs/2505.20647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2505_20647.CumulantIdentities

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Radial Taylor Coefficients and Fifth-Order Remainder for Energy Distance

Formalizes the radial Taylor coefficients $\psi_k(\theta)$ (`Lemma 3.3`,
`\label{lemma:psik-values}`) and uniform fifth-order Taylor remainder estimate for
$|e^{W(r\theta)/2} - e^{-W(r\theta)/2}|^2$ supporting `\eqref{align:taylor-expansion-in-proof}` in
Ian Langmore, *Moment Expansions of the Energy Distance*, `arXiv:2505.20647v1`.

## Main declarations

- `Papers.«arxiv-2505.20647».coshDiffSq`, `Papers.«arxiv-2505.20647».psiCoeff`,
  `Papers.«arxiv-2505.20647».psiCoeff_zero`, `Papers.«arxiv-2505.20647».psiCoeff_one`,
  `Papers.«arxiv-2505.20647».psiCoeff_two`, `Papers.«arxiv-2505.20647».psiCoeff_three`,
  `Papers.«arxiv-2505.20647».psiCoeff_four`, `Papers.«arxiv-2505.20647».lemma_psik_values`,
  `Papers.«arxiv-2505.20647».psiCoeff_logCharFun_diff`.
- `Papers.«arxiv-2505.20647».abs_coshDiffSq_sub_taylor4_le`,
  `Papers.«arxiv-2505.20647».abs_coshDiffSq_sub_taylor_le`,
  `Papers.«arxiv-2505.20647».abs_coshDiffSq_sub_taylor_le_of_hermitian`,
  `Papers.«arxiv-2505.20647».abs_coshDiffSq_sub_taylor_le_logCharFun_diff`.
- `Papers.«arxiv-2505.20647».quadLogCharFun`, `Papers.«arxiv-2505.20647».quadLogCharFun_psiCoeff`,
  `Papers.«arxiv-2505.20647».nonvacuity_witness_fin2`.

## Source correspondence

- Section 3.4 (`Lemma 3.3`, `\label{lemma:psik-values}`): `psiCoeff_zero`–`psiCoeff_four`,
  `lemma_psik_values`, `psiCoeff_logCharFun_diff`.
- Section 3.4 Taylor remainder estimate (`\eqref{align:taylor-expansion-in-proof}`):
  `abs_coshDiffSq_sub_taylor4_le`, `abs_coshDiffSq_sub_taylor_le`,
  `abs_coshDiffSq_sub_taylor_le_of_hermitian`, `abs_coshDiffSq_sub_taylor_le_logCharFun_diff`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Nat ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2505_20647

/-! ### Taylor Coefficients of $|e^{W/2} - e^{-W/2}|^2$ -/

section PsiCoefficients

/-- Squared modulus of the hyperbolic-sine exponential difference
$\|e^{W(\omega)/2} - e^{-W(\omega)/2}\|^2$. -/
noncomputable def coshDiffSq {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖Complex.exp (W ω / 2) - Complex.exp (-W ω / 2)‖ ^ 2

/-- Definitional expansion of `coshDiffSq`. -/
theorem coshDiffSq_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    coshDiffSq W ω = ‖Complex.exp (W ω / 2) - Complex.exp (-W ω / 2)‖ ^ 2 := rfl

/-- Nonnegativity of `coshDiffSq`. -/
theorem coshDiffSq_nonneg {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ coshDiffSq W ω := sq_nonneg _

/-- Vanishing of `coshDiffSq` at the origin when `W 0 = 0`. -/
theorem coshDiffSq_zero {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ} (hW0 : W 0 = 0) :
    coshDiffSq W 0 = 0 := by rw [coshDiffSq_def, hW0]; simp

/-- Radial Taylor coefficient $\psi_k(\theta) = \left.\frac{d^k}{dt^k}\right|_{t=0}
\|e^{W(t\theta)/2} - e^{-W(t\theta)/2}\|^2$. -/
noncomputable def psiCoeff {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℂ) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedDeriv k (fun t : ℝ ↦ coshDiffSq W (t • θ)) 0

/-- Definitional expansion of `psiCoeff`. -/
theorem psiCoeff_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℂ) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    psiCoeff W k θ = iteratedDeriv k (fun t : ℝ ↦ coshDiffSq W (t • θ)) 0 := rfl

private lemma iteratedDeriv_re {k : ℕ} {h : ℝ → ℂ} {t : ℝ} (hh : ContDiffAt ℝ k h t) :
    iteratedDeriv k (fun s ↦ (h s).re) t = (iteratedDeriv k h t).re := by
  rw [show (fun s ↦ (h s).re) = Complex.reCLM ∘ h from rfl,
    iteratedDeriv, Complex.reCLM.iteratedFDeriv_comp_left hh le_rfl]; rfl

private lemma iteratedDeriv_star {k : ℕ} {h : ℝ → ℂ} {t : ℝ} (hh : ContDiffAt ℝ k h t) :
    iteratedDeriv k (fun s ↦ star (h s)) t = star (iteratedDeriv k h t) := by
  rw [show (fun s ↦ star (h s)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ h from rfl,
    iteratedDeriv, (Complex.conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_left hh le_rfl]; rfl

private lemma iteratedDeriv_cexp_1d_zero {u : ℝ → ℂ} {k : ℕ} (hu : ContDiffAt ℝ k u 0)
    (hu0 : u 0 = 0) :
    (k = 0 → iteratedDeriv 0 (fun t : ℝ ↦ Complex.exp (u t)) 0 = 1) ∧
    (k ≥ 1 → iteratedDeriv 1 (fun t : ℝ ↦ Complex.exp (u t)) 0 = iteratedDeriv 1 u 0) ∧
    (k ≥ 2 → iteratedDeriv 2 (fun t : ℝ ↦ Complex.exp (u t)) 0 =
      iteratedDeriv 2 u 0 + iteratedDeriv 1 u 0 ^ 2) ∧
    (k ≥ 3 → iteratedDeriv 3 (fun t : ℝ ↦ Complex.exp (u t)) 0 =
      iteratedDeriv 3 u 0 + 3 * iteratedDeriv 1 u 0 * iteratedDeriv 2 u 0 +
        iteratedDeriv 1 u 0 ^ 3) := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (u t)
  have h0 : iteratedDeriv 0 F 0 = 1 := by simp [F, hu0]
  have h1_fn : ∀ {m : ℕ}, 1 ≤ m → ContDiffAt ℝ m u 0 →
      iteratedDeriv 1 F 0 = iteratedDeriv 1 u 0 := by
    intro m hm hum
    have hm0 : (m : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [iteratedDeriv_one, (hum.differentiableAt hm0).hasDerivAt.cexp.deriv]
    simp [hu0, iteratedDeriv_one]
  have h2_fn : ∀ {m : ℕ}, 2 ≤ m → ContDiffAt ℝ m u 0 →
      iteratedDeriv 2 F 0 = iteratedDeriv 2 u 0 + iteratedDeriv 1 u 0 ^ 2 := by
    intro m hm hum
    have hm1 : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm' : (2 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
    have hev : deriv F =ᶠ[𝓝 0] fun t ↦ F t * deriv u t := by
      filter_upwards [(hum.of_le hm').eventually (by simp)] with t ht
      exact (ht.differentiableAt (by norm_num)).hasDerivAt.cexp.deriv
    have hdu1 : ContDiffAt ℝ 1 (deriv u) 0 := by
      have h1 := (hum.of_le hm').iteratedFDeriv_right (i := 1) (m := 1) (by norm_num)
      have h2 : deriv u = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ ![1]) ∘
          iteratedFDeriv ℝ 1 u := funext fun s ↦ by simp
      rw [h2]; exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ
        ![1]).contDiff.contDiffAt.comp 0 h1
    have hF1 : ContDiffAt ℝ 1 F 0 := Complex.contDiff_exp.contDiffAt.comp 0 (hum.of_le hm1)
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq 1, iteratedDeriv_fun_mul hF1 hdu1]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self, Nat.sub_self]
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', h0, h1_fn (by omega) hum]; ring
  refine ⟨fun _ ↦ h0, fun hk1 ↦ h1_fn hk1 hu, fun hk2 ↦ h2_fn hk2 hu, fun hk3 ↦ ?_⟩
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (by omega : 2 ≤ k)
  have hk3' : (3 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk3
  have hev : deriv F =ᶠ[𝓝 0] fun t ↦ F t * deriv u t := by
    filter_upwards [(hu.of_le hk3').eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt.cexp.deriv
  have hdu2 : ContDiffAt ℝ 2 (deriv u) 0 := by
    have h1 := (hu.of_le hk3').iteratedFDeriv_right (i := 1) (m := 2) (by norm_num)
    have h2 : deriv u = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ ![1]) ∘
        iteratedFDeriv ℝ 1 u := funext fun s ↦ by simp
    rw [h2]; exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ
      ![1]).contDiff.contDiffAt.comp 0 h1
  have hF2 : ContDiffAt ℝ 2 F 0 := Complex.contDiff_exp.contDiffAt.comp 0 (hu.of_le hk2)
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq 2, iteratedDeriv_fun_mul hF2 hdu2]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self, Nat.sub_self, Nat.choose_one_right,
    Nat.cast_ofNat]
  rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', ← iteratedDeriv_succ', h0,
    h1_fn (by omega) hu, h2_fn (by omega) hu]; ring

private lemma psiCoeff_1d_values {w : ℝ → ℂ} {k : ℕ} (hw : ContDiffAt ℝ k w 0) (hw0 : w 0 = 0) :
    (iteratedDeriv 0 (fun t : ℝ ↦ ‖Complex.exp (w t / 2) - Complex.exp (-w t / 2)‖ ^ 2) 0 = 0) ∧
    (k ≥ 1 → iteratedDeriv 1
      (fun t : ℝ ↦ ‖Complex.exp (w t / 2) - Complex.exp (-w t / 2)‖ ^ 2) 0 = 0) ∧
    (k ≥ 2 → ∀ a : ℝ, iteratedDeriv 1 w 0 = Complex.I * (a : ℂ) →
      iteratedDeriv 2 (fun t : ℝ ↦ ‖Complex.exp (w t / 2) - Complex.exp (-w t / 2)‖ ^ 2) 0 =
        2 * a ^ 2) ∧
    (k ≥ 3 → ∀ a b : ℝ, iteratedDeriv 1 w 0 = Complex.I * (a : ℂ) →
      iteratedDeriv 2 w 0 = -(b : ℂ) →
      iteratedDeriv 3 (fun t : ℝ ↦ ‖Complex.exp (w t / 2) - Complex.exp (-w t / 2)‖ ^ 2) 0 = 0) ∧
    (k ≥ 4 → ∀ a b c : ℝ, iteratedDeriv 1 w 0 = Complex.I * (a : ℂ) →
      iteratedDeriv 2 w 0 = -(b : ℂ) → iteratedDeriv 3 w 0 = -Complex.I * (c : ℂ) →
      iteratedDeriv 4 (fun t : ℝ ↦ ‖Complex.exp (w t / 2) - Complex.exp (-w t / 2)‖ ^ 2) 0 =
        6 * b ^ 2 - 2 * a ^ 4 - 8 * a * c) := by
  let uPos : ℝ → ℂ := fun t ↦ w t / 2
  let uNeg : ℝ → ℂ := fun t ↦ -w t / 2
  let S : ℝ → ℂ := fun t ↦ Complex.exp (uPos t) - Complex.exp (uNeg t)
  rw [show (fun t : ℝ ↦ ‖Complex.exp (w t / 2) - Complex.exp (-w t / 2)‖ ^ 2) =
      fun t ↦ (S t * star (S t)).re from funext fun t ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]]
  have huPos_cd : ContDiffAt ℝ k uPos 0 := hw.div_const 2
  have huNeg_cd : ContDiffAt ℝ k uNeg 0 := hw.neg.div_const 2
  have hS_cd : ContDiffAt ℝ k S 0 := huPos_cd.cexp.sub huNeg_cd.cexp
  have hS0 : iteratedDeriv 0 S 0 = 0 := by simp [S, uPos, uNeg, hw0]
  have huPos_d : ∀ j : ℕ, iteratedDeriv j uPos 0 = (1 / 2 : ℂ) * iteratedDeriv j w 0 := fun j ↦ by
    rw [show uPos = fun t ↦ (1 / 2 : ℂ) * w t from funext fun t ↦ by
      simp [uPos, div_eq_mul_inv, mul_comm], iteratedDeriv_const_mul_field]
  have huNeg_d : ∀ j : ℕ, iteratedDeriv j uNeg 0 = -(1 / 2 : ℂ) * iteratedDeriv j w 0 := fun j ↦ by
    rw [show uNeg = fun t ↦ -(1 / 2 : ℂ) * w t from funext fun t ↦ by
      simp [uNeg, div_eq_mul_inv, mul_comm], iteratedDeriv_const_mul_field]
  have hS1 : k ≥ 1 → iteratedDeriv 1 S 0 = iteratedDeriv 1 w 0 := fun hk1 ↦ by
    rw [iteratedDeriv_fun_sub (huPos_cd.cexp.of_le (by exact_mod_cast hk1))
      (huNeg_cd.cexp.of_le (by exact_mod_cast hk1)),
      (iteratedDeriv_cexp_1d_zero huPos_cd (by simp [uPos, hw0])).2.1 hk1,
      (iteratedDeriv_cexp_1d_zero huNeg_cd (by simp [uNeg, hw0])).2.1 hk1]
    simp_rw [huPos_d, huNeg_d]; ring
  have hS2 : k ≥ 2 → iteratedDeriv 2 S 0 = iteratedDeriv 2 w 0 := fun hk2 ↦ by
    rw [iteratedDeriv_fun_sub (huPos_cd.cexp.of_le (by exact_mod_cast hk2))
      (huNeg_cd.cexp.of_le (by exact_mod_cast hk2)),
      (iteratedDeriv_cexp_1d_zero huPos_cd (by simp [uPos, hw0])).2.2.1 hk2,
      (iteratedDeriv_cexp_1d_zero huNeg_cd (by simp [uNeg, hw0])).2.2.1 hk2]
    simp_rw [huPos_d, huNeg_d]; ring
  have hS3 : k ≥ 3 → iteratedDeriv 3 S 0 =
      iteratedDeriv 3 w 0 + (1 / 4 : ℂ) * iteratedDeriv 1 w 0 ^ 3 := fun hk3 ↦ by
    rw [iteratedDeriv_fun_sub (huPos_cd.cexp.of_le (by exact_mod_cast hk3))
      (huNeg_cd.cexp.of_le (by exact_mod_cast hk3)),
      (iteratedDeriv_cexp_1d_zero huPos_cd (by simp [uPos, hw0])).2.2.2 hk3,
      (iteratedDeriv_cexp_1d_zero huNeg_cd (by simp [uNeg, hw0])).2.2.2 hk3]
    simp_rw [huPos_d, huNeg_d]; ring
  have hstar_cd : ContDiffAt ℝ k (fun t ↦ star (S t)) 0 :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp 0 hS_cd
  have hprod_eq : ∀ {m : ℕ}, m ≤ k →
      iteratedDeriv m (fun t ↦ (S t * star (S t)).re) 0 =
      (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i S 0 * star (iteratedDeriv (m - i) S 0)).re := by
    intro m hm
    rw [iteratedDeriv_re ((hS_cd.of_le (by exact_mod_cast hm)).mul
        (hstar_cd.of_le (by exact_mod_cast hm))),
      iteratedDeriv_fun_mul (hS_cd.of_le (by exact_mod_cast hm))
        (hstar_cd.of_le (by exact_mod_cast hm))]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_star (hS_cd.of_le (by exact_mod_cast le_trans (Nat.sub_le m i) hm))]
  refine ⟨by simp [S, uPos, uNeg, hw0], fun hk1 ↦ ?_, fun hk2 a ha ↦ ?_,
    fun hk3 a b ha hb ↦ ?_, fun hk4 a b c ha hb hc ↦ ?_⟩
  · rw [hprod_eq hk1]; simp [Finset.sum_range_succ, hS0]
  · rw [hprod_eq hk2]; have h1 := hS1 (by omega); rw [ha] at h1
    simp [Finset.sum_range_succ, hS0, h1, Complex.conj_I]; ring
  · rw [hprod_eq hk3]; have h1 := hS1 (by omega); rw [ha] at h1
    have h2 := hS2 (by omega); rw [hb] at h2
    simp [Finset.sum_range_succ, hS0, h1, h2, Complex.conj_I]
  · rw [hprod_eq hk4]
    have h1 := hS1 (by omega); rw [ha] at h1
    have h2 := hS2 (by omega); rw [hb] at h2
    have h3 := hS3 (by omega); rw [ha, hc] at h3
    have h40 : Nat.choose 4 0 = 1 := by decide
    have h41 : Nat.choose 4 1 = 4 := by decide
    have h42 : Nat.choose 4 2 = 6 := by decide
    have h43 : Nat.choose 4 3 = 4 := by decide
    have h44 : Nat.choose 4 4 = 1 := by decide
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
    rw [hS0, h1, h2, h3, h40, h41, h42, h43, h44]
    simp only [Nat.cast_one, Nat.cast_ofNat, star_zero, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, Complex.star_def, map_add, map_mul, map_neg, map_pow, map_div₀, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have hcalc : (4 : ℂ) * (Complex.I * (a : ℂ)) *
        (Complex.I * (c : ℂ) + 1 / 4 * (-Complex.I * (a : ℂ)) ^ 3) +
        6 * (-(b : ℂ)) * -(b : ℂ) +
        4 * (-Complex.I * (c : ℂ) + 1 / 4 * (Complex.I * (a : ℂ)) ^ 3) *
          (-Complex.I * (a : ℂ)) =
        ((6 * b ^ 2 - 2 * a ^ 4 - 8 * a * c : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq, Complex.I_pow_four]; ring
    rw [hcalc, Complex.ofReal_re]

private lemma contDiffAt_radial_slice {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ} {k : ℕ}
    (hW : ContDiffAt ℝ k W 0) (θ : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ k (fun t : ℝ ↦ W (t • θ)) 0 := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (1 : ℝ →L[ℝ] ℝ).smulRight θ
  have hW0' : ContDiffAt ℝ k W (L 0) := by simpa [L] using hW
  exact hW0'.comp 0 (L.contDiff.contDiffAt.of_le le_top)

/-- Zeroth radial Taylor coefficient $\psi_0(\theta) = 0$ whenever `W 0 = 0`. -/
theorem psiCoeff_zero {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ} (hW0 : W 0 = 0)
    (θ : EuclideanSpace ℝ (Fin d)) : psiCoeff W 0 θ = 0 := by
  rw [psiCoeff_def, iteratedDeriv_zero, zero_smul, coshDiffSq_zero hW0]

/-- First radial Taylor coefficient $\psi_1(\theta) = 0$ whenever `W` is $C^1$ at `0` and
`W 0 = 0`. -/
theorem psiCoeff_one {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ}
    (hW : ContDiffAt ℝ 1 W 0) (hW0 : W 0 = 0) (θ : EuclideanSpace ℝ (Fin d)) :
    psiCoeff W 1 θ = 0 :=
  (psiCoeff_1d_values (contDiffAt_radial_slice hW θ) (by simp [hW0])).2.1 le_rfl

/-- Second radial Taylor coefficient $\psi_2(\theta) = 2 \langle \theta, \mu \rangle^2$ whenever
`W` is $C^2$ at `0`, `W 0 = 0`, and $\partial_n W(0) = i \mu_n$. -/
theorem psiCoeff_two {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ}
    (hW : ContDiffAt ℝ 2 W 0) (hW0 : W 0 = 0) {μ_vec : EuclideanSpace ℝ (Fin d)}
    (hW1 : ∀ n : Fin d, fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * (μ_vec n : ℂ)) (θ : EuclideanSpace ℝ (Fin d)) :
    psiCoeff W 2 θ = 2 * ⟪θ, μ_vec⟫_ℝ ^ 2 :=
  (psiCoeff_1d_values (contDiffAt_radial_slice hW θ) (by simp [hW0])).2.2.1 le_rfl
    ⟪θ, μ_vec⟫_ℝ (radial_deriv_one_of_coords (hW.of_le (by norm_num)) hW1 θ)

/-- Third radial Taylor coefficient $\psi_3(\theta) = 0$ whenever `W` is $C^3$ at `0`, `W 0 = 0`,
$\partial_n W(0) = i \mu_n$, and $\partial_{mn} W(0) = -\Delta_{mn}$. -/
theorem psiCoeff_three {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ}
    (hW : ContDiffAt ℝ 3 W 0) (hW0 : W 0 = 0)
    {μ_vec : EuclideanSpace ℝ (Fin d)} {Δ : Matrix (Fin d) (Fin d) ℝ}
    (hW1 : ∀ n : Fin d, fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * (μ_vec n : ℂ))
    (hW2 : ∀ m n : Fin d, iteratedFDeriv ℝ 2 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] = -(Δ m n : ℂ))
    (θ : EuclideanSpace ℝ (Fin d)) : psiCoeff W 3 θ = 0 :=
  (psiCoeff_1d_values (contDiffAt_radial_slice hW θ) (by simp [hW0])).2.2.2.1 le_rfl
    ⟪θ, μ_vec⟫_ℝ ⟪θ, WithLp.toLp 2 (Δ.mulVec θ)⟫_ℝ
    (radial_deriv_one_of_coords (hW.of_le (by norm_num)) hW1 θ)
    (radial_deriv_two_of_coords (hW.of_le (by norm_num)) hW2 θ)

/-- Fourth radial Taylor coefficient $\psi_4(\theta)$:
$\psi_4(\theta) = 6 \langle \theta, \Delta \theta \rangle^2 - 2 \langle \theta, \mu \rangle^4 -
8 \langle \theta, \mu \rangle \sum_{i,j,k} \kappa_{ijk} \theta_i \theta_j \theta_k$. -/
theorem psiCoeff_four {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ}
    (hW : ContDiffAt ℝ 4 W 0) (hW0 : W 0 = 0)
    {μ_vec : EuclideanSpace ℝ (Fin d)} {Δ : Matrix (Fin d) (Fin d) ℝ}
    {κ : Fin d → Fin d → Fin d → ℝ}
    (hW1 : ∀ n : Fin d, fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * (μ_vec n : ℂ))
    (hW2 : ∀ m n : Fin d, iteratedFDeriv ℝ 2 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] = -(Δ m n : ℂ))
    (hW3 : ∀ m n l : Fin d, iteratedFDeriv ℝ 3 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
        EuclideanSpace.single l (1 : ℝ)] = -Complex.I * (κ m n l : ℂ))
    (θ : EuclideanSpace ℝ (Fin d)) :
    psiCoeff W 4 θ =
      6 * ⟪θ, WithLp.toLp 2 (Δ.mulVec θ)⟫_ℝ ^ 2 - 2 * ⟪θ, μ_vec⟫_ℝ ^ 4 -
        8 * ⟪θ, μ_vec⟫_ℝ * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          κ i j k * θ i * θ j * θ k) :=
  (psiCoeff_1d_values (contDiffAt_radial_slice hW θ) (by simp [hW0])).2.2.2.2 le_rfl
    ⟪θ, μ_vec⟫_ℝ ⟪θ, WithLp.toLp 2 (Δ.mulVec θ)⟫_ℝ
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, κ i j k * θ i * θ j * θ k)
    (radial_deriv_one_of_coords (hW.of_le (by norm_num)) hW1 θ)
    (radial_deriv_two_of_coords (hW.of_le (by norm_num)) hW2 θ)
    (radial_deriv_three_of_coords (hW.of_le (by norm_num)) hW3 θ)

/-- Exact values of the radial Taylor coefficients $\psi_k(\theta)$ for $0 \le k \le 4$ under
$C^4$ regularity at the origin. -/
theorem lemma_psik_values {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ}
    (hW : ContDiffAt ℝ 4 W 0) (hW0 : W 0 = 0)
    {μ_vec : EuclideanSpace ℝ (Fin d)} {Δ : Matrix (Fin d) (Fin d) ℝ}
    {κ : Fin d → Fin d → Fin d → ℝ}
    (hW1 : ∀ n : Fin d, fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * (μ_vec n : ℂ))
    (hW2 : ∀ m n : Fin d, iteratedFDeriv ℝ 2 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] = -(Δ m n : ℂ))
    (hW3 : ∀ m n l : Fin d, iteratedFDeriv ℝ 3 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
        EuclideanSpace.single l (1 : ℝ)] = -Complex.I * (κ m n l : ℂ))
    (θ : EuclideanSpace ℝ (Fin d)) :
    psiCoeff W 0 θ = 0 ∧ psiCoeff W 1 θ = 0 ∧
    psiCoeff W 2 θ = 2 * ⟪θ, μ_vec⟫_ℝ ^ 2 ∧ psiCoeff W 3 θ = 0 ∧
    psiCoeff W 4 θ =
      6 * ⟪θ, WithLp.toLp 2 (Δ.mulVec θ)⟫_ℝ ^ 2 - 2 * ⟪θ, μ_vec⟫_ℝ ^ 4 -
        8 * ⟪θ, μ_vec⟫_ℝ * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          κ i j k * θ i * θ j * θ k) :=
  ⟨psiCoeff_zero hW0 θ, psiCoeff_one (hW.of_le (by norm_num)) hW0 θ,
   psiCoeff_two (hW.of_le (by norm_num)) hW0 hW1 θ,
   psiCoeff_three (hW.of_le (by norm_num)) hW0 hW1 hW2 θ,
   psiCoeff_four hW hW0 hW1 hW2 hW3 θ⟩

/-- Specialization of `lemma_psik_values` to the log-characteristic-function difference
$W = U - V$ of two probability measures $\mu, \nu$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem psiCoeff_logCharFun_diff {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 4 U 0) (hV : ContDiffAt ℝ 4 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) (θ : EuclideanSpace ℝ (Fin d)) :
    psiCoeff (U - V) 0 θ = 0 ∧ psiCoeff (U - V) 1 θ = 0 ∧
    psiCoeff (U - V) 2 θ = 2 * ⟪θ, meanDiff μ ν⟫_ℝ ^ 2 ∧ psiCoeff (U - V) 3 θ = 0 ∧
    psiCoeff (U - V) 4 θ =
      6 * ⟪θ, WithLp.toLp 2 ((covDiff μ ν).mulVec θ)⟫_ℝ ^ 2 - 2 * ⟪θ, meanDiff μ ν⟫_ℝ ^ 4 -
        8 * ⟪θ, meanDiff μ ν⟫_ℝ * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          skewDiff μ ν i j k * θ i * θ j * θ k) := by
  have hU3 : ContDiffAt ℝ 3 U 0 := hU.of_le (by norm_num)
  have hV3 : ContDiffAt ℝ 3 V 0 := hV.of_le (by norm_num)
  exact lemma_psik_values (hU.sub hV) (by simp [hU0, hV0])
    (fderiv_logCharFun_diff_zero μ ν hμ hν hU3 hV3 hU0 hV0 hμU hνV)
    (iteratedFDeriv_logCharFun_diff_zero_two μ ν hμ hν hU3 hV3 hU0 hV0 hμU hνV)
    (iteratedFDeriv_logCharFun_diff_zero_three μ ν hμ hν hU3 hV3 hU0 hV0 hμU hνV) θ

end PsiCoefficients

/-! ### Fifth-Order Taylor Remainder Bound and Concrete Non-Vacuity Witnesses -/

section TaylorRemainderBound

private noncomputable def taylorRemHalfK (M₁ : ℝ) : ℝ :=
  64 * (8 * (16 * M₁ ^ 2)) ^ 10

private lemma taylorRemHalfK_pos {M₁ : ℝ} (hM₁ : 0 < M₁) : 0 < taylorRemHalfK M₁ := by
  unfold taylorRemHalfK; positivity

private lemma norm_exp_half_sq (z : ℂ) : ‖Complex.exp (z / 2)‖ ^ 2 = ‖Complex.exp z‖ := by
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have hre : (z / 2).re = z.re / 2 := by rw [div_eq_mul_inv]; simp [Complex.mul_re, div_eq_mul_inv]
  rw [hre]; ring

private lemma norm_iteratedDeriv_slice_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 5 f) {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1)
    {r t : ℝ} (ht : |t| ≤ r) {k : ℕ} (hk : k ≤ 5) :
    ‖iteratedDeriv k (fun s : ℝ ↦ f (s • θ)) t‖ ≤ c5BallNorm f r := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (1 : ℝ →L[ℝ] ℝ).smulRight θ
  change ‖iteratedDeriv k (f ∘ L) t‖ ≤ _
  rw [iteratedDeriv, L.iteratedFDeriv_comp_right hf t (by exact_mod_cast hk)]
  simp only [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hmem : t • θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hθ, mul_one]; exact ht
  simpa [hθ] using norm_iteratedFDeriv_apply_le_of_c5BallNorm hf hmem hk (fun _ ↦ θ)

private lemma norm_iteratedDeriv_log_slice_le {w : ℝ → ℂ} (hw : ContDiff ℝ 5 w)
    {t M₁ : ℝ} (hM₁ : 1 ≤ M₁)
    (hp : ∀ k ≤ 5, ‖iteratedDeriv k (fun s ↦ Complex.exp (w s)) t‖ ≤ M₁)
    (hq : ∀ k ≤ 5, ‖iteratedDeriv k (fun s ↦ Complex.exp (-w s)) t‖ ≤ M₁)
    {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) : ‖iteratedDeriv k w t‖ ≤ 16 * M₁ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm4 : m ≤ 4 := by omega
  let p : ℝ → ℂ := fun s ↦ Complex.exp (w s)
  let q : ℝ → ℂ := fun s ↦ Complex.exp (-w s)
  have hdw : deriv w = fun s ↦ q s * deriv p s := funext fun s ↦ by
    have hd := (hw.differentiable (by norm_num) s).hasDerivAt.cexp.deriv
    have hqp : q s * p s = 1 := by simp [p, q, ← Complex.exp_add]
    calc deriv w s = (q s * p s) * deriv w s := by rw [hqp, one_mul]
      _ = q s * deriv p s := by rw [hd]; ring
  have hdp4 : ContDiff ℝ 4 (deriv p) := by
    have h1 := (Complex.contDiff_exp.comp hw).iteratedFDeriv_right (i := 1) (m := 4) (by norm_num)
    have h2 : deriv p = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ ![1]) ∘
        iteratedFDeriv ℝ 1 p := funext fun s ↦ by simp [p]
    rw [h2]; exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ ![1]).contDiff.comp h1
  have hm5 : (m : WithTop ℕ∞) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
  have hq_cd : ContDiffAt ℝ m q t := ((Complex.contDiff_exp.comp hw.neg).of_le hm5).contDiffAt
  rw [iteratedDeriv_succ', hdw]
  change ‖iteratedDeriv m (fun s ↦ q s * deriv p s) t‖ ≤ _
  rw [iteratedDeriv_fun_mul hq_cd ((hdp4.of_le (by exact_mod_cast hm4)).contDiffAt)]
  calc
    ‖∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i q t * iteratedDeriv (m - i) (deriv p) t‖
      ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedDeriv i q t‖ * ‖iteratedDeriv (m - i + 1) p t‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← iteratedDeriv_succ', norm_mul, norm_mul, Complex.norm_natCast]
    _ ≤ (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * M₁ ^ 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc (m.choose i : ℝ) * ‖iteratedDeriv i q t‖ * ‖iteratedDeriv (m - i + 1) p t‖
            ≤ (m.choose i : ℝ) * M₁ * M₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hq i (by omega)) (Nat.cast_nonneg _))
                (hp (m - i + 1) (by omega)) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = (m.choose i : ℝ) * M₁ ^ 2 := by ring
    _ ≤ 16 * M₁ ^ 2 := by
        have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [hsum]
        exact mul_le_mul_of_nonneg_right
          (le_trans (pow_le_pow_right₀ (by norm_num) hm4) (by norm_num)) (sq_nonneg _)

private lemma norm_iteratedDeriv_exp_half_le {u : ℝ → ℂ} (hu : ContDiff ℝ 5 u)
    {t B : ℝ} (hB : 16 ≤ B) (huB : ∀ k, 1 ≤ k → k ≤ 5 → ‖iteratedDeriv k u t‖ ≤ B) :
    ∀ k ≤ 5, ‖iteratedDeriv k (fun s ↦ Complex.exp (u s / 2)) t‖ ≤
      (8 * B) ^ k * ‖Complex.exp (u t / 2)‖ := by
  let E : ℝ → ℂ := fun s ↦ Complex.exp (u s / 2)
  have hE5 : ContDiff ℝ 5 E := Complex.contDiff_exp.comp (hu.div_const 2)
  have hdE : deriv E = fun s ↦ E s * (deriv u s / 2) := funext fun s ↦ by
    simpa [E, div_eq_mul_inv] using
      ((hu.differentiable (by norm_num) s).hasDerivAt.div_const 2).cexp.deriv
  have hdu : ContDiff ℝ 4 (deriv u) := by
    have := hu.iteratedFDeriv_right (i := 1) (m := 4) (by norm_num)
    convert (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ ![1]).contDiff.comp this
    ext s; simp
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | m
    · intro _; simp
    · intro hm5
      have hm4 : m ≤ 4 := Nat.lt_succ_iff.mp hm5
      rw [iteratedDeriv_succ', hdE, iteratedDeriv_fun_mul
        (hE5.of_le (by exact_mod_cast (by omega : m ≤ 5))).contDiffAt
        ((hdu.div_const 2).of_le (by exact_mod_cast hm4)).contDiffAt]
      have h8B : 1 ≤ 8 * B := by linarith
      calc
        ‖∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℂ) * iteratedDeriv i E t *
              iteratedDeriv (m - i) (fun s ↦ deriv u s / 2) t‖
          ≤ ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ‖iteratedDeriv i E t‖ *
                (‖iteratedDeriv (m - i + 1) u t‖ / 2) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
            have hdiv : iteratedDeriv (m - i) (fun s ↦ deriv u s / 2) t =
                iteratedDeriv (m - i + 1) u t / 2 := by
              rw [iteratedDeriv_div_const, ← iteratedDeriv_succ']
            rw [hdiv, norm_mul, norm_mul, Complex.norm_natCast, norm_div, Complex.norm_ofNat]
        _ ≤ ((∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (B / 2)) *
              ((8 * B) ^ m * ‖E t‖) := by
            rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hEi : ‖iteratedDeriv i E t‖ ≤ (8 * B) ^ m * ‖E t‖ :=
              le_trans (ih i (Nat.lt_succ_of_le him) (by omega))
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h8B him) (norm_nonneg _))
            calc (m.choose i : ℝ) * ‖iteratedDeriv i E t‖ * (‖iteratedDeriv (m - i + 1) u t‖ / 2)
                ≤ (m.choose i : ℝ) * ((8 * B) ^ m * ‖E t‖) * (B / 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hEi (Nat.cast_nonneg _))
                    (div_le_div_of_nonneg_right (huB (m - i + 1) (by omega) (by omega))
                      (by norm_num))
                    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
              _ = (m.choose i : ℝ) * (B / 2) * ((8 * B) ^ m * ‖E t‖) := by ring
        _ ≤ (8 * B) * ((8 * B) ^ m * ‖E t‖) := by
            have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
              exact_mod_cast Nat.sum_range_choose m
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _))
            calc (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (B / 2)
                = (2 : ℝ) ^ m * (B / 2) := by rw [hsum]
              _ ≤ 2 ^ 4 * (B / 2) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm4) (by positivity)
              _ = 8 * B := by ring
        _ = (8 * B) ^ (m + 1) * ‖E t‖ := by rw [pow_succ']; ring

private lemma norm_iteratedDeriv_coshDiffSq_le {w : ℝ → ℂ} (hw : ContDiff ℝ 5 w)
    {t M₁ : ℝ} (hM₁ : 1 ≤ M₁)
    (hp : ∀ k ≤ 5, ‖iteratedDeriv k (fun s ↦ Complex.exp (w s)) t‖ ≤ M₁)
    (hq : ∀ k ≤ 5, ‖iteratedDeriv k (fun s ↦ Complex.exp (-w s)) t‖ ≤ M₁)
    {k : ℕ} (hk5 : k ≤ 5) :
    ‖iteratedDeriv k (fun s : ℝ ↦ ‖Complex.exp (w s / 2) - Complex.exp (-w s / 2)‖ ^ 2) t‖ ≤
      taylorRemHalfK M₁ * (‖Complex.exp (w t)‖ + ‖Complex.exp (-w t)‖) := by
  set B := 16 * M₁ ^ 2
  have hB : 16 ≤ B := by have : 1 ≤ M₁ ^ 2 := one_le_pow₀ hM₁; linarith
  have hwB : ∀ j, 1 ≤ j → j ≤ 5 → ‖iteratedDeriv j w t‖ ≤ B :=
    fun j hj1 hj5 ↦ norm_iteratedDeriv_log_slice_le hw hM₁ hp hq hj1 hj5
  have hnegwB : ∀ j, 1 ≤ j → j ≤ 5 → ‖iteratedDeriv j (-w) t‖ ≤ B := fun j hj1 hj5 ↦ by
    rw [iteratedDeriv_neg, norm_neg]; exact hwB j hj1 hj5
  let uPos : ℝ → ℂ := fun s ↦ Complex.exp (w s / 2)
  let uNeg : ℝ → ℂ := fun s ↦ Complex.exp (-w s / 2)
  let S : ℝ → ℂ := fun s ↦ uPos s - uNeg s
  have h8B : 1 ≤ 8 * B := by linarith
  have hS5 : ContDiff ℝ 5 S := (Complex.contDiff_exp.comp (hw.div_const 2)).sub
    (Complex.contDiff_exp.comp (hw.neg.div_const 2))
  have hS_le : ∀ j ≤ 5, ‖iteratedDeriv j S t‖ ≤ (8 * B) ^ 5 * (‖uPos t‖ + ‖uNeg t‖) := by
    intro j hj
    have hj5 : (j : WithTop ℕ∞) ≤ (5 : WithTop ℕ∞) := by exact_mod_cast hj
    have h1 := le_trans (norm_iteratedDeriv_exp_half_le hw hB hwB j hj)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h8B hj) (norm_nonneg _))
    have h2 := le_trans (norm_iteratedDeriv_exp_half_le hw.neg hB hnegwB j hj)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h8B hj) (norm_nonneg _))
    have hsub := iteratedDeriv_fun_sub
      ((Complex.contDiff_exp.comp (hw.div_const 2)).of_le hj5).contDiffAt
      ((Complex.contDiff_exp.comp (hw.neg.div_const 2)).of_le hj5).contDiffAt (x := t)
    change iteratedDeriv j S t = iteratedDeriv j uPos t - iteratedDeriv j uNeg t at hsub
    rw [hsub]
    exact le_trans (norm_sub_le _ _) (by linarith)
  rw [show (fun s : ℝ ↦ ‖Complex.exp (w s / 2) - Complex.exp (-w s / 2)‖ ^ 2) =
      fun s ↦ (S s * star (S s)).re from funext fun s ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]]
  have hSk : ContDiffAt ℝ k S t := (hS5.of_le (by exact_mod_cast hk5)).contDiffAt
  have hstark : ContDiffAt ℝ k (fun s ↦ star (S s)) t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp t hSk
  rw [iteratedDeriv_re (hSk.mul hstark)]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  rw [iteratedDeriv_fun_mul hSk hstark]
  set x := ‖uPos t‖; set y := ‖uNeg t‖
  calc
    ‖∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * iteratedDeriv j S t * iteratedDeriv (k - j) (fun s ↦ star (S s)) t‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ‖iteratedDeriv j S t‖ * ‖iteratedDeriv (k - j) S t‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hkj5 : k - j ≤ 5 := by omega
        rw [iteratedDeriv_star (hS5.of_le (by exact_mod_cast hkj5)).contDiffAt,
          norm_mul, norm_mul, Complex.norm_natCast, norm_star]
    _ ≤ (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * ((8 * B) ^ 10 * (x + y) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc (k.choose j : ℝ) * ‖iteratedDeriv j S t‖ * ‖iteratedDeriv (k - j) S t‖
            ≤ (k.choose j : ℝ) * ((8 * B) ^ 5 * (x + y)) * ((8 * B) ^ 5 * (x + y)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hS_le j (by omega)) (Nat.cast_nonneg _))
                (hS_le (k - j) (by omega)) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = (k.choose j : ℝ) * ((8 * B) ^ 10 * (x + y) ^ 2) := by ring
    _ ≤ 32 * ((8 * B) ^ 10 * (2 * x ^ 2 + 2 * y ^ 2)) := by
        have hchoose : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) ≤ 32 := by
          have hsum : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = 2 ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hsum]; exact le_trans (pow_le_pow_right₀ (by norm_num) hk5) (by norm_num)
        have hxy : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
        exact mul_le_mul hchoose (mul_le_mul_of_nonneg_left hxy (by positivity))
          (by positivity) (by norm_num)
    _ = taylorRemHalfK M₁ * (‖Complex.exp (w t)‖ + ‖Complex.exp (-w t)‖) := by
        rw [norm_exp_half_sq (w t), norm_exp_half_sq (-w t), taylorRemHalfK]; ring

private lemma contDiff_coshDiffSq_slice {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ}
    (hW : ContDiff ℝ 5 W) (θ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 5 (fun t : ℝ ↦ coshDiffSq W (t • θ)) := by
  have hw5 : ContDiff ℝ 5 (fun t : ℝ ↦ W (t • θ)) := hW.comp (contDiff_id.smul contDiff_const)
  have hS : ContDiff ℝ 5 (fun t : ℝ ↦
      Complex.exp (W (t • θ) / 2) - Complex.exp (-W (t • θ) / 2)) :=
    (Complex.contDiff_exp.comp (hw5.div_const 2)).sub
      (Complex.contDiff_exp.comp (hw5.neg.div_const 2))
  have hre : (fun t : ℝ ↦ coshDiffSq W (t • θ)) = fun t ↦
      Complex.reCLM (Complex.exp (W (t • θ) / 2) - Complex.exp (-W (t • θ) / 2)) *
        Complex.reCLM (Complex.exp (W (t • θ) / 2) - Complex.exp (-W (t • θ) / 2)) +
      Complex.imCLM (Complex.exp (W (t • θ) / 2) - Complex.exp (-W (t • θ) / 2)) *
        Complex.imCLM (Complex.exp (W (t • θ) / 2) - Complex.exp (-W (t • θ) / 2)) := by
    ext t; rw [coshDiffSq_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
  rw [hre]
  exact ((Complex.reCLM.contDiff.comp hS).mul (Complex.reCLM.contDiff.comp hS)).add
    ((Complex.imCLM.contDiff.comp hS).mul (Complex.imCLM.contDiff.comp hS))

private lemma abs_coshDiffSq_sub_taylor4_le_unit {d : ℕ} {M₁ : ℝ} (hM₁ : 1 ≤ M₁)
    {W : EuclideanSpace ℝ (Fin d) → ℂ} (hW : ContDiff ℝ 5 W) (hW0 : W 0 = 0)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1)
    (hp_unit : ∀ t : ℝ, |t| ≤ 1 → ∀ k ≤ 5,
      ‖iteratedDeriv k (fun s ↦ Complex.exp (W (s • θ))) t‖ ≤ M₁)
    (hq_unit : ∀ t : ℝ, |t| ≤ 1 → ∀ k ≤ 5,
      ‖iteratedDeriv k (fun s ↦ Complex.exp (-W (s • θ))) t‖ ≤ M₁)
    {r : ℝ} (hr_pos : 0 < r) (hr1 : r ≤ 1) :
    |coshDiffSq W (r • θ) -
      ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
        (r ^ 4 / 24) * psiCoeff W 4 θ)| ≤
      (2 + 2 * taylorRemHalfK M₁) * r ^ 5 *
        (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
  have hw5 : ContDiff ℝ 5 (fun t : ℝ ↦ W (t • θ)) := hW.comp (contDiff_id.smul contDiff_const)
  have hg5 := contDiff_coshDiffSq_slice hW θ
  have hrem_bound : ∀ t ∈ Icc (0 : ℝ) r,
      ‖iteratedDerivWithin 5 (fun s : ℝ ↦ coshDiffSq W (s • θ)) (Icc 0 r) t‖ ≤
        taylorRemHalfK M₁ *
          (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hr_pos) hg5.contDiffAt ht,
      ← iteratedDeriv_eq_iteratedFDeriv, Real.norm_eq_abs]
    have ht_abs1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hr1
    have ht_absr : |t| ≤ r := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hdg := norm_iteratedDeriv_coshDiffSq_le hw5 hM₁ (hp_unit t ht_abs1)
      (hq_unit t ht_abs1) (k := 5) le_rfl
    have hpt := norm_iteratedDeriv_slice_le (Complex.contDiff_exp.comp hW) hθ ht_absr
      (k := 0) (by norm_num)
    have hqt := norm_iteratedDeriv_slice_le (Complex.contDiff_exp.comp hW.neg) hθ ht_absr
      (k := 0) (by norm_num)
    change ‖Complex.exp (W (t • θ))‖ ≤ c5BallNorm (Complex.exp ∘ W) r at hpt
    change ‖Complex.exp (-W (t • θ))‖ ≤ c5BallNorm (Complex.exp ∘ (-W)) r at hqt
    change |iteratedDeriv 5 (fun s : ℝ ↦
      ‖Complex.exp (W (s • θ) / 2) - Complex.exp (-W (s • θ) / 2)‖ ^ 2) t| ≤ _
    exact hdg.trans (mul_le_mul_of_nonneg_left (add_le_add hpt hqt)
      (taylorRemHalfK_pos (by positivity)).le)
  have htay := taylor_mean_remainder_bound (n := 4) hg5.contDiffOn
    (right_mem_Icc.mpr hr_pos.le) hrem_bound
  have htay_eq : taylorWithinEval (fun s : ℝ ↦ coshDiffSq W (s • θ)) 4 (Icc 0 r) 0 r =
      (r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
        (r ^ 4 / 24) * psiCoeff W 4 θ := by
    rw [taylor_within_apply]
    have hid : ∀ k ≤ 4, iteratedDerivWithin k (fun s : ℝ ↦ coshDiffSq W (s • θ)) (Icc 0 r) 0 =
        psiCoeff W k θ := fun k hk ↦ by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hr_pos)
          (hg5.contDiffAt.of_le (by exact_mod_cast (by omega : k ≤ 5)))
          (left_mem_Icc.mpr hr_pos.le),
        ← iteratedDeriv_eq_iteratedFDeriv, psiCoeff_def]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, sub_zero, smul_eq_mul]
    rw [hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega), hid 4 (by omega),
      psiCoeff_zero hW0 θ, psiCoeff_one (hW.contDiffAt.of_le (by norm_num)) hW0 θ]
    norm_num; ring
  rw [htay_eq, Real.norm_eq_abs] at htay
  have hfact : ((4 ! : ℕ) : ℝ) = 24 := by norm_num
  rw [sub_zero, hfact, show (4 : ℕ) + 1 = 5 from rfl] at htay
  have hball_nn : 0 ≤ c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r :=
    add_nonneg (c5BallNorm_nonneg _ _) (c5BallNorm_nonneg _ _)
  have hr5_nn : 0 ≤ r ^ 5 := pow_nonneg hr_pos.le 5
  have hK_nn : 0 ≤ taylorRemHalfK M₁ := (taylorRemHalfK_pos (by positivity)).le
  calc
    |coshDiffSq W (r • θ) - ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
        (r ^ 4 / 24) * psiCoeff W 4 θ)|
      ≤ taylorRemHalfK M₁ * (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) *
          r ^ 5 / 24 := htay
    _ ≤ taylorRemHalfK M₁ * (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) *
          r ^ 5 := div_le_self (mul_nonneg (mul_nonneg hK_nn hball_nn) hr5_nn) (by norm_num)
    _ = taylorRemHalfK M₁ * r ^ 5 *
          (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by ring
    _ ≤ (2 + 2 * taylorRemHalfK M₁) * r ^ 5 *
          (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr5_nn) hball_nn

private lemma abs_coshDiffSq_sub_taylor4_le_large {d : ℕ} {M₁ : ℝ} (hM₁ : 1 ≤ M₁)
    {W : EuclideanSpace ℝ (Fin d) → ℂ} (hW : ContDiff ℝ 5 W) (hW0 : W 0 = 0)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1)
    (hp_unit : ∀ t : ℝ, |t| ≤ 1 → ∀ k ≤ 5,
      ‖iteratedDeriv k (fun s ↦ Complex.exp (W (s • θ))) t‖ ≤ M₁)
    (hq_unit : ∀ t : ℝ, |t| ≤ 1 → ∀ k ≤ 5,
      ‖iteratedDeriv k (fun s ↦ Complex.exp (-W (s • θ))) t‖ ≤ M₁)
    {r : ℝ} (hr_ge1 : 1 ≤ r) :
    |coshDiffSq W (r • θ) -
      ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
        (r ^ 4 / 24) * psiCoeff W 4 θ)| ≤
      (2 + 2 * taylorRemHalfK M₁) * r ^ 5 *
        (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
  have hw5 : ContDiff ℝ 5 (fun t : ℝ ↦ W (t • θ)) := hW.comp (contDiff_id.smul contDiff_const)
  have hK_nn : 0 ≤ taylorRemHalfK M₁ := (taylorRemHalfK_pos (by positivity)).le
  have hr_nn : 0 ≤ r := by linarith
  have hr5_nn : 0 ≤ r ^ 5 := pow_nonneg hr_nn 5
  have hball_nn : 0 ≤ c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r :=
    add_nonneg (c5BallNorm_nonneg _ _) (c5BallNorm_nonneg _ _)
  have hpsi_le : ∀ k ≤ 4, |psiCoeff W k θ| ≤ 2 * taylorRemHalfK M₁ := fun k hk ↦ by
    rw [psiCoeff_def, ← Real.norm_eq_abs]
    have hdg := norm_iteratedDeriv_coshDiffSq_le hw5 hM₁ (hp_unit 0 (by norm_num))
      (hq_unit 0 (by norm_num)) (k := k) (by omega)
    have hp0 : ‖Complex.exp (W ((0 : ℝ) • θ))‖ = 1 := by simp [hW0]
    have hq0 : ‖Complex.exp (-W ((0 : ℝ) • θ))‖ = 1 := by simp [hW0]
    rw [hp0, hq0] at hdg
    change ‖iteratedDeriv k (fun s ↦ ‖Complex.exp (W (s • θ) / 2) -
      Complex.exp (-W (s • θ) / 2)‖ ^ 2) 0‖ ≤ _
    linarith
  have hterm : ∀ c : ℝ, 0 ≤ c → ∀ k ≤ 4, |c * psiCoeff W k θ| ≤ c * (2 * taylorRemHalfK M₁) :=
    fun c hc k hk ↦ by
      rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hpsi_le k hk) hc
  have hpoly : |(r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
      (r ^ 4 / 24) * psiCoeff W 4 θ| ≤
      taylorRemHalfK M₁ * r ^ 5 *
        (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
    have hr2 : r ^ 2 ≤ r ^ 5 := pow_le_pow_right₀ hr_ge1 (by norm_num)
    have hr3 : r ^ 3 ≤ r ^ 5 := pow_le_pow_right₀ hr_ge1 (by norm_num)
    have hr4 : r ^ 4 ≤ r ^ 5 := pow_le_pow_right₀ hr_ge1 (by norm_num)
    have ht2 := hterm (r ^ 2 / 2) (by positivity) 2 (by norm_num)
    have ht3 := hterm (r ^ 3 / 6) (by positivity) 3 (by norm_num)
    have ht4 := hterm (r ^ 4 / 24) (by positivity) 4 (by norm_num)
    have htri : |(r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
        (r ^ 4 / 24) * psiCoeff W 4 θ| ≤
        |(r ^ 2 / 2) * psiCoeff W 2 θ| + |(r ^ 3 / 6) * psiCoeff W 3 θ| +
          |(r ^ 4 / 24) * psiCoeff W 4 θ| := by
      linarith [abs_add_le ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ)
        ((r ^ 4 / 24) * psiCoeff W 4 θ),
        abs_add_le ((r ^ 2 / 2) * psiCoeff W 2 θ) ((r ^ 3 / 6) * psiCoeff W 3 θ)]
    have hle2K : |(r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
        (r ^ 4 / 24) * psiCoeff W 4 θ| ≤ 2 * taylorRemHalfK M₁ * r ^ 5 := by nlinarith
    calc |(r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
          (r ^ 4 / 24) * psiCoeff W 4 θ|
        ≤ taylorRemHalfK M₁ * r ^ 5 * 2 := by linarith
      _ ≤ taylorRemHalfK M₁ * r ^ 5 *
            (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) :=
          mul_le_mul_of_nonneg_left (two_le_c5BallNorm_add_exp_neg hW hW0 hr_nn) (by positivity)
  have hgr : |coshDiffSq W (r • θ)| ≤
      2 * r ^ 5 * (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
    rw [abs_of_nonneg (coshDiffSq_nonneg W (r • θ))]
    have hS_sq : coshDiffSq W (r • θ) ≤
        2 * ‖Complex.exp (W (r • θ) / 2)‖ ^ 2 + 2 * ‖Complex.exp (-W (r • θ) / 2)‖ ^ 2 := by
      rw [coshDiffSq_def]
      have hsq1 : ‖Complex.exp (W (r • θ) / 2) - Complex.exp (-W (r • θ) / 2)‖ ^ 2 ≤
          (‖Complex.exp (W (r • θ) / 2)‖ + ‖Complex.exp (-W (r • θ) / 2)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      nlinarith [sq_nonneg (‖Complex.exp (W (r • θ) / 2)‖ - ‖Complex.exp (-W (r • θ) / 2)‖)]
    rw [norm_exp_half_sq, norm_exp_half_sq] at hS_sq
    have hmem : r • θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn, hθ, mul_one]
    have hp_r := norm_le_c5BallNorm (Complex.contDiff_exp.comp hW) hmem
    have hq_r := norm_le_c5BallNorm (Complex.contDiff_exp.comp hW.neg) hmem
    change ‖Complex.exp (W (r • θ))‖ ≤ c5BallNorm (Complex.exp ∘ W) r at hp_r
    change ‖Complex.exp (-W (r • θ))‖ ≤ c5BallNorm (Complex.exp ∘ (-W)) r at hq_r
    calc coshDiffSq W (r • θ)
        ≤ 2 * 1 * (c5BallNorm (Complex.exp ∘ W) r +
            c5BallNorm (Complex.exp ∘ (-W)) r) := by linarith
      _ ≤ 2 * r ^ 5 * (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_le_pow₀ hr_ge1) (by norm_num)) hball_nn
  calc
    |coshDiffSq W (r • θ) - ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
        (r ^ 4 / 24) * psiCoeff W 4 θ)|
      ≤ |coshDiffSq W (r • θ)| +
          |(r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
            (r ^ 4 / 24) * psiCoeff W 4 θ| := abs_sub _ _
    _ ≤ (2 + taylorRemHalfK M₁) * r ^ 5 *
          (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by linarith
    _ ≤ (2 + 2 * taylorRemHalfK M₁) * r ^ 5 *
          (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr5_nn) hball_nn

/-- Unconditional fourth-order Taylor remainder bound for `coshDiffSq W (r • θ)`. -/
theorem abs_coshDiffSq_sub_taylor4_le (d : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ (W : EuclideanSpace ℝ (Fin d) → ℂ),
      ContDiff ℝ 5 W → W 0 = 0 →
      c5BallNorm (Complex.exp ∘ W) 1 + c5BallNorm (Complex.exp ∘ (-W)) 1 ≤ M →
      ∀ {r : ℝ}, 0 ≤ r → ∀ {θ : EuclideanSpace ℝ (Fin d)}, ‖θ‖ = 1 →
        |coshDiffSq W (r • θ) -
          ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 3 / 6) * psiCoeff W 3 θ +
            (r ^ 4 / 24) * psiCoeff W 4 θ)| ≤
          C * r ^ 5 * (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
  have hM₁_pos : 0 < max M 1 := lt_max_of_lt_left hM
  refine ⟨2 + 2 * taylorRemHalfK (max M 1), by linarith [taylorRemHalfK_pos hM₁_pos],
    fun W hW hW0 hM_bound r hr θ hθ ↦ ?_⟩
  have hM₁ : 1 ≤ max M 1 := le_max_right M 1
  have hp_norm : c5BallNorm (Complex.exp ∘ W) 1 ≤ M := by
    linarith [c5BallNorm_nonneg (Complex.exp ∘ (-W)) 1]
  have hq_norm : c5BallNorm (Complex.exp ∘ (-W)) 1 ≤ M := by
    linarith [c5BallNorm_nonneg (Complex.exp ∘ W) 1]
  have hp_unit : ∀ t : ℝ, |t| ≤ 1 → ∀ k ≤ 5,
      ‖iteratedDeriv k (fun s ↦ Complex.exp (W (s • θ))) t‖ ≤ max M 1 := fun t ht k hk ↦
    (norm_iteratedDeriv_slice_le (Complex.contDiff_exp.comp hW) hθ ht hk).trans
      (hp_norm.trans (le_max_left M 1))
  have hq_unit : ∀ t : ℝ, |t| ≤ 1 → ∀ k ≤ 5,
      ‖iteratedDeriv k (fun s ↦ Complex.exp (-W (s • θ))) t‖ ≤ max M 1 := fun t ht k hk ↦
    (norm_iteratedDeriv_slice_le (Complex.contDiff_exp.comp hW.neg) hθ ht hk).trans
      (hq_norm.trans (le_max_left M 1))
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [coshDiffSq_zero hW0]
  rcases le_or_gt r 1 with hr1 | hr1
  · exact abs_coshDiffSq_sub_taylor4_le_unit hM₁ hW hW0 hθ hp_unit hq_unit hr_pos hr1
  · exact abs_coshDiffSq_sub_taylor4_le_large hM₁ hW hW0 hθ hp_unit hq_unit hr1.le

/-- Fifth-order Taylor remainder bound for `coshDiffSq W (r • θ)` under the cumulant-reality
conditions $\mathrm{Re}(\partial_n W(0)) = 0$ and $\mathrm{Im}(\partial_{mn} W(0)) = 0$. -/
theorem abs_coshDiffSq_sub_taylor_le (d : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ (W : EuclideanSpace ℝ (Fin d) → ℂ),
      ContDiff ℝ 5 W → W 0 = 0 →
      (∀ n : Fin d, (fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ))).re = 0) →
      (∀ m n : Fin d, (iteratedFDeriv ℝ 2 W 0
        ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)]).im = 0) →
      c5BallNorm (Complex.exp ∘ W) 1 + c5BallNorm (Complex.exp ∘ (-W)) 1 ≤ M →
      ∀ {r : ℝ}, 0 ≤ r → ∀ {θ : EuclideanSpace ℝ (Fin d)}, ‖θ‖ = 1 →
        |coshDiffSq W (r • θ) -
          ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 4 / 24) * psiCoeff W 4 θ)| ≤
          C * r ^ 5 * (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
  obtain ⟨C, hC, hbound⟩ := abs_coshDiffSq_sub_taylor4_le d hM
  refine ⟨C, hC, fun W hW hW0 hW1_re hW2_im hM_bound r hr θ hθ ↦ ?_⟩
  let μ_vec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun n ↦ (fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ))).im
  let Δ : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun m n ↦ -(iteratedFDeriv ℝ 2 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)]).re
  have hW1 : ∀ n : Fin d, fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * (μ_vec n : ℂ) := fun n ↦ by apply Complex.ext <;> simp [hW1_re n, μ_vec]
  have hW2 : ∀ m n : Fin d, iteratedFDeriv ℝ 2 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] = -(Δ m n : ℂ) :=
    fun m n ↦ by apply Complex.ext <;> simp [Δ, hW2_im m n]
  have hpsi3 : psiCoeff W 3 θ = 0 :=
    psiCoeff_three (hW.contDiffAt.of_le (by norm_num)) hW0 hW1 hW2 θ
  simpa [hpsi3] using hbound W hW hW0 hM_bound hr hθ

/-- Fifth-order Taylor remainder bound for `coshDiffSq W (r • θ)` when `W` satisfies the
Hermitian symmetry `∀ ω, W (-ω) = star (W ω)` of log-characteristic functions. -/
theorem abs_coshDiffSq_sub_taylor_le_of_hermitian (d : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ (W : EuclideanSpace ℝ (Fin d) → ℂ),
      ContDiff ℝ 5 W → W 0 = 0 →
      (∀ ω, W (-ω) = star (W ω)) →
      c5BallNorm (Complex.exp ∘ W) 1 + c5BallNorm (Complex.exp ∘ (-W)) 1 ≤ M →
      ∀ {r : ℝ}, 0 ≤ r → ∀ {θ : EuclideanSpace ℝ (Fin d)}, ‖θ‖ = 1 →
        |coshDiffSq W (r • θ) -
          ((r ^ 2 / 2) * psiCoeff W 2 θ + (r ^ 4 / 24) * psiCoeff W 4 θ)| ≤
          C * r ^ 5 * (c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r) := by
  obtain ⟨C, hC, hbound⟩ := abs_coshDiffSq_sub_taylor4_le d hM
  refine ⟨C, hC, fun W hW hW0 hWherm hM_bound r hr θ hθ ↦ ?_⟩
  have hpsi3 : psiCoeff W 3 θ = 0 := by
    rw [psiCoeff_def]
    have heven : (fun t : ℝ ↦ coshDiffSq W ((-t) • θ)) = fun t : ℝ ↦ coshDiffSq W (t • θ) := by
      ext t; rw [neg_smul, coshDiffSq_def, hWherm (t • θ), coshDiffSq_def]
      have h1 : Complex.exp (star (W (t • θ)) / 2) = star (Complex.exp (W (t • θ) / 2)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; rw [map_div₀, map_ofNat]
      have h2 : Complex.exp (-star (W (t • θ)) / 2) = star (Complex.exp (-W (t • θ) / 2)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; rw [map_div₀, map_neg, map_ofNat]
      rw [h1, h2, ← star_sub, norm_star]
    have hneg := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv 3 f 0) heven
    rw [iteratedDeriv_comp_neg 3 (fun t : ℝ ↦ coshDiffSq W (t • θ)) 0, neg_zero] at hneg
    have hneg1 : ((-1 : ℝ) ^ 3 : ℝ) = -1 := by norm_num
    rw [hneg1, neg_smul, one_smul] at hneg; linarith
  simpa [hpsi3] using hbound W hW hW0 hM_bound hr hθ

/-- Specialization of `abs_coshDiffSq_sub_taylor_le` to the log-characteristic-function
difference $W = U - V$ of two probability measures $\mu, \nu$ on `EuclideanSpace ℝ (Fin d)` with
third moments. -/
theorem abs_coshDiffSq_sub_taylor_le_logCharFun_diff (d : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ →
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν →
      ∀ (U V : EuclideanSpace ℝ (Fin d) → ℂ),
        ContDiff ℝ 5 U → ContDiff ℝ 5 V → U 0 = 0 → V 0 = 0 →
        (charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U) →
        (charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) →
        c5BallNorm (Complex.exp ∘ (U - V)) 1 + c5BallNorm (Complex.exp ∘ (-(U - V))) 1 ≤ M →
        ∀ {r : ℝ}, 0 ≤ r → ∀ {θ : EuclideanSpace ℝ (Fin d)}, ‖θ‖ = 1 →
          |coshDiffSq (U - V) (r • θ) -
            ((r ^ 2 / 2) * psiCoeff (U - V) 2 θ + (r ^ 4 / 24) * psiCoeff (U - V) 4 θ)| ≤
            C * r ^ 5 *
              (c5BallNorm (Complex.exp ∘ (U - V)) r + c5BallNorm (Complex.exp ∘ (-(U - V))) r) := by
  obtain ⟨C, hC, hbound⟩ := abs_coshDiffSq_sub_taylor_le d hM
  refine ⟨C, hC, fun μ ν _ _ hμ hν U V hU hV hU0 hV0 hμU hνV hM_bound r hr θ hθ ↦ ?_⟩
  have hU3 : ContDiffAt ℝ 3 U 0 := hU.contDiffAt.of_le (by norm_num)
  have hV3 : ContDiffAt ℝ 3 V 0 := hV.contDiffAt.of_le (by norm_num)
  have hW1_re : ∀ n : Fin d, (fderiv ℝ (U - V) 0 (EuclideanSpace.single n (1 : ℝ))).re = 0 :=
    fun n ↦ by rw [fderiv_logCharFun_diff_zero μ ν hμ hν hU3 hV3 hU0 hV0 hμU hνV n]; simp
  have hW2_im : ∀ m n : Fin d, (iteratedFDeriv ℝ 2 (U - V) 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)]).im = 0 :=
    fun m n ↦ by
      rw [iteratedFDeriv_logCharFun_diff_zero_two μ ν hμ hν hU3 hV3 hU0 hV0 hμU hνV m n]; simp
  exact hbound (U - V) (hU.sub hV) (by simp [hU0, hV0]) hW1_re hW2_im hM_bound hr hθ

/-! ### Concrete Non-Vacuity Witnesses on `Fin 2` -/

/-- Quadratic log-characteristic model $W(\omega) = i \langle \omega, \mu \rangle -
\frac{1}{2} \langle \omega, \Delta \omega \rangle$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadLogCharFun (μ : EuclideanSpace ℝ (Fin 2))
    (Δ : Matrix (Fin 2) (Fin 2) ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.I * (⟪ω, μ⟫_ℝ : ℂ) - (1 / 2 : ℂ) * (⟪ω, WithLp.toLp 2 (Δ.mulVec ω)⟫_ℝ : ℂ)

/-- Explicit evaluation of `psiCoeff` on `quadLogCharFun μ Δ` for `k = 0, 1, 2, 3, 4`. -/
theorem quadLogCharFun_psiCoeff (μ : EuclideanSpace ℝ (Fin 2))
    (Δ : Matrix (Fin 2) (Fin 2) ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    psiCoeff (quadLogCharFun μ Δ) 0 θ = 0 ∧ psiCoeff (quadLogCharFun μ Δ) 1 θ = 0 ∧
    psiCoeff (quadLogCharFun μ Δ) 2 θ = 2 * ⟪θ, μ⟫_ℝ ^ 2 ∧
    psiCoeff (quadLogCharFun μ Δ) 3 θ = 0 ∧
    psiCoeff (quadLogCharFun μ Δ) 4 θ =
      6 * ⟪θ, WithLp.toLp 2 (Δ.mulVec θ)⟫_ℝ ^ 2 - 2 * ⟪θ, μ⟫_ℝ ^ 4 := by
  let a : ℝ := ⟪θ, μ⟫_ℝ
  let b : ℝ := ⟪θ, WithLp.toLp 2 (Δ.mulVec θ)⟫_ℝ
  let c₁ : ℂ := Complex.I * (a : ℂ)
  let c₂ : ℂ := -(1 / 2 : ℂ) * (b : ℂ)
  have hslice : (fun t : ℝ ↦ quadLogCharFun μ Δ (t • θ)) =
      fun t : ℝ ↦ Complex.ofRealCLM t * c₁ + Complex.ofRealCLM t ^ 2 * c₂ := by
    ext t
    have hmul : WithLp.toLp 2 (Δ.mulVec (t • θ)) = t • WithLp.toLp 2 (Δ.mulVec θ) := by
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.smul_apply]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ⟪t • θ, WithLp.toLp 2 (Δ.mulVec (t • θ))⟫_ℝ = t * t * b := by
      rw [hmul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [quadLogCharFun, real_inner_smul_left θ μ t]
    change Complex.I * ↑(t * ⟪θ, μ⟫_ℝ) - 1 / 2 * ↑⟪t • θ, WithLp.toLp 2 (Δ.mulVec (t • θ))⟫_ℝ = _
    rw [h2]; simp only [Complex.ofRealCLM_apply, a, b, c₁, c₂]; push_cast; ring
  have hw_cd : ContDiff ℝ 4 (fun t : ℝ ↦ quadLogCharFun μ Δ (t • θ)) := by
    rw [hslice]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).add
      ((Complex.ofRealCLM.contDiff.pow 2).mul contDiff_const)
  have hderiv_eq : deriv (fun t : ℝ ↦ quadLogCharFun μ Δ (t • θ)) =
      fun t : ℝ ↦ c₁ + 2 * Complex.ofRealCLM t * c₂ := by
    ext t; rw [hslice]
    have h1 := Complex.ofRealCLM.hasDerivAt.mul_const c₁ (x := t)
    have h2 := (Complex.ofRealCLM.hasDerivAt.pow 2 (x := t)).mul_const c₂
    have h12 := (h1.add h2).deriv
    change deriv (fun y : ℝ ↦ Complex.ofRealCLM y * c₁ + Complex.ofRealCLM y ^ 2 * c₂) t =
      Complex.ofRealCLM 1 * c₁ + ↑2 * Complex.ofRealCLM t ^ (2 - 1) * Complex.ofRealCLM 1 * c₂
      at h12
    rw [h12]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
  have hw1 : iteratedDeriv 1 (fun t : ℝ ↦ quadLogCharFun μ Δ (t • θ)) 0 = Complex.I * (a : ℂ) := by
    rw [iteratedDeriv_one, hderiv_eq]; simp [c₁]
  have hw2 : iteratedDeriv 2 (fun t : ℝ ↦ quadLogCharFun μ Δ (t • θ)) 0 = -(b : ℂ) := by
    rw [iteratedDeriv_succ', hderiv_eq]
    have hd := ((hasDerivAt_const (0 : ℝ) c₁).add
      ((Complex.ofRealCLM.hasDerivAt.const_mul 2).mul_const c₂)).deriv
    simp only [Complex.ofRealCLM_apply] at hd ⊢
    rw [iteratedDeriv_one]; convert hd using 1; simp [c₂]
  have hw3 : iteratedDeriv 3 (fun t : ℝ ↦ quadLogCharFun μ Δ (t • θ)) 0 =
      -Complex.I * ((0 : ℝ) : ℂ) := by
    have hderiv2 : deriv (deriv (fun t : ℝ ↦ quadLogCharFun μ Δ (t • θ))) =
        fun _ : ℝ ↦ 2 * c₂ := by
      rw [hderiv_eq]; ext t
      have hd := ((hasDerivAt_const t c₁).add
        ((Complex.ofRealCLM.hasDerivAt.const_mul 2).mul_const c₂)).deriv
      convert hd using 1; simp
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv2]; simp [iteratedDeriv_one]
  have hvals := psiCoeff_1d_values hw_cd.contDiffAt (by rw [zero_smul]; simp [quadLogCharFun])
  refine ⟨hvals.1, hvals.2.1 (by norm_num), hvals.2.2.1 (by norm_num) a hw1,
    hvals.2.2.2.1 (by norm_num) a b hw1 hw2, ?_⟩
  simpa [psiCoeff_def, coshDiffSq_def, a, b] using hvals.2.2.2.2 (by norm_num) a b 0 hw1 hw2 hw3

/-- Non-vacuity witness on `Fin 2` instantiating `abs_coshDiffSq_sub_taylor_le` on a nontrivial
linear-phase function $W(\omega) = i \omega_0$ and `cumulant_identities` /
`psiCoeff_logCharFun_diff` on two distinct Dirac measures on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonvacuity_witness_fin2 :
    (∃ (W : EuclideanSpace ℝ (Fin 2) → ℂ) (M : ℝ), 0 < M ∧
      ContDiff ℝ 5 W ∧ W 0 = 0 ∧
      (∀ n : Fin 2, (fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ))).re = 0) ∧
      (∀ m n : Fin 2, (iteratedFDeriv ℝ 2 W 0
        ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)]).im = 0) ∧
      c5BallNorm (Complex.exp ∘ W) 1 + c5BallNorm (Complex.exp ∘ (-W)) 1 ≤ M) ∧
    (∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) (U V : EuclideanSpace ℝ (Fin 2) → ℂ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 3) μ ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 3) ν ∧
      ContDiffAt ℝ 4 U 0 ∧ ContDiffAt ℝ 4 V 0 ∧ U 0 = 0 ∧ V 0 = 0 ∧
      (charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U) ∧
      (charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) ∧
      meanDiff μ ν ≠ 0) := by
  refine ⟨?_, ?_⟩
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.I •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    have hW1_re : ∀ n : Fin 2, (fderiv ℝ L 0 (EuclideanSpace.single n (1 : ℝ))).re = 0 :=
      fun n ↦ by rw [L.hasFDerivAt.fderiv]; simp [L]
    have hW2_im : ∀ m n : Fin 2, (iteratedFDeriv ℝ 2 L 0
        ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)]).im = 0 := by
      intro m n
      have hfd : fderiv ℝ (L : EuclideanSpace ℝ (Fin 2) → ℂ) = fun _ ↦ L :=
        funext fun x ↦ L.hasFDerivAt.fderiv
      have h1 : iteratedFDeriv ℝ 1 (L : EuclideanSpace ℝ (Fin 2) → ℂ) =
          fun _ ↦ iteratedFDeriv ℝ 1 (L : EuclideanSpace ℝ (Fin 2) → ℂ) 0 := by
        ext y v; rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, hfd]
      rw [iteratedFDeriv_succ_apply_left, h1, fderiv_const_apply]; simp
    let M := c5BallNorm (Complex.exp ∘ L) 1 + c5BallNorm (Complex.exp ∘ (-L)) 1 + 1
    have hM_pos : 0 < M := by
      linarith [c5BallNorm_nonneg (Complex.exp ∘ L) 1, c5BallNorm_nonneg (Complex.exp ∘ (-L)) 1]
    have hM_le : c5BallNorm (Complex.exp ∘ L) 1 + c5BallNorm (Complex.exp ∘ (-L)) 1 ≤ M := by
      dsimp [M]; linarith
    exact ⟨L, M, hM_pos, L.contDiff.of_le le_top, map_zero L, hW1_re, hW2_im, hM_le⟩
  · let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac x₀
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac y₀
    let fU : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ x₀))
    let fV : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ y₀))
    have hmean_ne : meanDiff μ ν ≠ 0 := fun hzero ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
      simp [μ, ν, x₀, y₀] at h0
    exact ⟨μ, ν, fU, fV, inferInstance, inferInstance,
      integrable_dirac (by simp), integrable_dirac (by simp),
      fU.contDiff.contDiffAt, fV.contDiff.contDiffAt, map_zero fU, map_zero fV,
      Filter.Eventually.of_forall fun ω ↦ by simp [μ, fU, charFun_dirac, real_inner_comm, mul_comm],
      Filter.Eventually.of_forall fun ω ↦ by simp [ν, fV, charFun_dirac, real_inner_comm, mul_comm],
      hmean_ne⟩

end TaylorRemainderBound

end Papers.arxiv_2505_20647
