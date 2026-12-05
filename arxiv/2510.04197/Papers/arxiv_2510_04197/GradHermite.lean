module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussHermite
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Hermite Polynomial Tensors, Gauss--Hermite Weights, and Grad Coefficients

Formalization of Appendix C (`_main.tex:2389-2503`) and the first half of Appendix D
(`_main.tex:2504-2607`) of `arXiv:2510.04197v2`: Gaussian weights, 1D and multivariate Rodrigues
formulas, multivariate Hermite polynomial tensors, multivariate Gaussian orthogonality, the source
discrepancy and Christoffel--Darboux repair for 1D Gauss--Hermite weights, the discrete
Grad--Hermite expansion, and explicit Hermite tensors and arbitrary-moment coefficients up to
order 4 (including contracted forms). See `Papers/arxiv_2510_04197/GradHermiteEquilibria.lean`
for equilibrium Hermite coefficients, the `a^{eq}_{αβγγ}` discrepancy, and the Grad--Hermite
moment exactness theorem.

## Source correspondence

- `_main.tex` (`arXiv:2510.04197v2`):
  - Appendix C (`\label{appendix:Gauss-Hermite}`, lines 2389--2503): Gaussian weights, Rodrigues
    formulas, multivariate orthogonality (`2435`), and 1D Gauss--Hermite weights (`2493`).
  - Appendix D (`\label{appendix:Grad-Hermite}`, lines 2504--2607): Grad expansion (`2507-2512`),
    tensors `H_0..H_4` (`2525-2549`), contracted tensors (`2551-2561`), and arbitrary-moment
    coefficients `a_n` (`2566-2606`).

## Source notes

- Appendix C (`_main.tex:2493`): states `w_i = n! * H_{n-1}(v_i)^{-2}` for 1D Gauss--Hermite
  weights; disproved at `n = 2` (`2 ≠ 1 / 2`) and repaired to `(n - 1)! / (n * H_{n-1}(v_i)^2)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Polynomial

namespace Papers.arxiv_2510_04197

/-! ### 1. Gaussian weights, Rodrigues formulas, and Hermite polynomial tensors -/

/-- Normalized 1D standard Gaussian weight `w(x) = (√(2π))⁻¹ * exp (-x² / 2)`. -/
def gaussWeight1D (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))

theorem gaussWeight1D_def (x : ℝ) :
    gaussWeight1D x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
  gaussWeight1D.eq_1 x

theorem gaussWeight1D_eq_gaussianPDFReal (x : ℝ) :
    gaussWeight1D x = gaussianPDFReal 0 1 x := by
  rw [gaussWeight1D_def, TauCeti.Probability.gaussianPDFReal_zero_one]

theorem gaussWeight1D_pos (x : ℝ) : 0 < gaussWeight1D x := by
  rw [gaussWeight1D_def]; positivity

/-- Normalized `d`-dimensional standard Gaussian weight `w(v) = ∏ α, w(v α)`. -/
def gaussWeight {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ α : Fin d, gaussWeight1D (v α)

theorem gaussWeight_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    gaussWeight v = ∏ α : Fin d, gaussWeight1D (v α) :=
  gaussWeight.eq_1 v

theorem gaussWeight_eq_exp {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    gaussWeight v = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
  rw [gaussWeight_def]
  simp_rw [gaussWeight1D_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hpow : ((Real.sqrt (2 * Real.pi))⁻¹) ^ d = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi, ← Real.rpow_natCast, ← Real.rpow_mul hpi]
    ring_nf
  have hsum : (∑ α : Fin d, -(v α ^ 2 / 2)) = -‖v‖ ^ 2 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  rw [hpow, hsum]

theorem gaussWeight_eq_maxwellian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    gaussWeight v = KineticTransport.maxwellian d 1 0 1 v := by
  rw [gaussWeight_eq_exp, KineticTransport.maxwellian_apply]
  simp only [mul_one, one_div, sub_zero, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    neg_div]

private lemma hermiteℝ_eq_map (n : ℕ) :
    TauCeti.hermiteℝ n = (Polynomial.hermite n).map (Int.castRingHom ℝ) :=
  Polynomial.funext fun x ↦ by
    rw [TauCeti.eval_hermiteℝ, ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]

private lemma hasDerivAt_exp_neg_half_sq_mul_hermiteℝ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval t)
      (-Real.exp (-(x ^ 2 / 2)) * (TauCeti.hermiteℝ (n + 1)).eval x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hdiv := (hsq.div_const 2).neg
    rwa [show -(2 * x / 2) = -x by ring] at hdiv
  have hpoly : TauCeti.hermiteℝ (n + 1) =
      Polynomial.X * TauCeti.hermiteℝ n - (TauCeti.hermiteℝ n).derivative := by
    rw [hermiteℝ_eq_map (n + 1), hermiteℝ_eq_map n, Polynomial.hermite_succ,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.derivative_map]
  refine (h1.exp.mul ((TauCeti.hermiteℝ n).hasDerivAt x)).congr_deriv ?_
  have hev := congrArg (Polynomial.eval x) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hev
  rw [hev]; ring

private lemma iteratedDeriv_exp_neg_half_sq (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) x =
      (-1 : ℝ) ^ n * (TauCeti.hermiteℝ n).eval x * Real.exp (-(x ^ 2 / 2)) := by
  induction n generalizing x with
  | zero => simp [TauCeti.eval_hermiteℝ]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) = fun t ↦
        (-1 : ℝ) ^ n * (Real.exp (-(t ^ 2 / 2)) * (TauCeti.hermiteℝ n).eval t) := by
      ext t; rw [ih t]; ring
    rw [hfun]
    have hd := (hasDerivAt_exp_neg_half_sq_mul_hermiteℝ n x).const_mul ((-1 : ℝ) ^ n)
    rw [hd.deriv, pow_succ]; ring

theorem iteratedDeriv_gaussWeight1D (n : ℕ) (x : ℝ) :
    iteratedDeriv n gaussWeight1D x =
      (-1 : ℝ) ^ n * (TauCeti.hermiteℝ n).eval x * gaussWeight1D x := by
  have hfun : gaussWeight1D = fun t : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) :=
    funext gaussWeight1D_def
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_half_sq,
    ← hfun, gaussWeight1D_def]
  ring

/-- 1D Rodrigues formula: `(-1)^n * iteratedDeriv n gaussWeight1D x / gaussWeight1D x` equals
`(TauCeti.hermiteℝ n).eval x`. -/
theorem rodrigues_gaussWeight1D (n : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ n * iteratedDeriv n gaussWeight1D x / gaussWeight1D x =
      (TauCeti.hermiteℝ n).eval x := by
  rw [iteratedDeriv_gaussWeight1D]
  have hne : gaussWeight1D x ≠ 0 := (gaussWeight1D_pos x).ne'
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (TauCeti.hermiteℝ n).eval x * gaussWeight1D x) /
        gaussWeight1D x
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (TauCeti.hermiteℝ n).eval x *
          (gaussWeight1D x / gaussWeight1D x) := by ring
    _ = (TauCeti.hermiteℝ n).eval x := by rw [hsq, div_self hne]; ring

/-- 1D weighted orthogonality of `TauCeti.hermiteℝ` against `gaussWeight1D`. -/
theorem integral_hermiteℝ_mul_hermiteℝ_gaussWeight1D (m n : ℕ) :
    (∫ x : ℝ, (TauCeti.hermiteℝ m).eval x * gaussWeight1D x * (TauCeti.hermiteℝ n).eval x) =
      if m = n then (n.factorial : ℝ) else 0 := by
  have h := TauCeti.integral_hermite_mul_hermite_gaussianReal m n
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  simp only [smul_eq_mul, ← TauCeti.eval_hermiteℝ] at h
  rw [← h]; congr 1; ext x; rw [gaussWeight1D_eq_gaussianPDFReal]; ring

/-- Coefficient extraction for any finite 1D Hermite expansion against `gaussWeight1D`. -/
theorem hermite1D_coeff_of_sum {N m : ℕ} (hm : m ≤ N) (a : ℕ → ℝ) :
    (m.factorial : ℝ)⁻¹ *
      ∫ x : ℝ, (TauCeti.hermiteℝ m).eval x * gaussWeight1D x *
        (∑ n ∈ Finset.range (N + 1), a n * (TauCeti.hermiteℝ n).eval x) = a m := by
  have hint : ∀ n ∈ Finset.range (N + 1), Integrable (fun x : ℝ ↦
      a n * ((TauCeti.hermiteℝ m).eval x * gaussWeight1D x * (TauCeti.hermiteℝ n).eval x)) := by
    intro n _
    have h0 := TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite m * Polynomial.hermite n)
    have heq : (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite m * Polynomial.hermite n) *
          Real.exp (-(x ^ 2 / 2)))) =
        fun x : ℝ ↦ (TauCeti.hermiteℝ m).eval x * gaussWeight1D x *
          (TauCeti.hermiteℝ n).eval x := by
      ext x; rw [map_mul, ← TauCeti.eval_hermiteℝ, ← TauCeti.eval_hermiteℝ, gaussWeight1D_def]
      ring
    exact ((h0.const_mul _).congr (Filter.Eventually.of_forall fun x ↦ congrFun heq x)).const_mul _
  have hrew : (fun x : ℝ ↦ (TauCeti.hermiteℝ m).eval x * gaussWeight1D x *
      ∑ n ∈ Finset.range (N + 1), a n * (TauCeti.hermiteℝ n).eval x) =
      fun x ↦ ∑ n ∈ Finset.range (N + 1),
        a n * ((TauCeti.hermiteℝ m).eval x * gaussWeight1D x * (TauCeti.hermiteℝ n).eval x) := by
    ext x; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hrew, integral_finsetSum _ hint]
  simp_rw [integral_const_mul, integral_hermiteℝ_mul_hermiteℝ_gaussWeight1D]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]; field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  · intro n _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem

/-- Multivariate Rodrigues raising step `P ↦ X α * P - θref * pderiv α P`. -/
def hermiteStep {d : ℕ} (α : Fin d) (θref : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.X α * P - MvPolynomial.C θref * MvPolynomial.pderiv α P

theorem hermiteStep_def {d : ℕ} (α : Fin d) (θref : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    hermiteStep α θref P = MvPolynomial.X α * P - MvPolynomial.C θref * MvPolynomial.pderiv α P :=
  hermiteStep.eq_1 α θref P

private lemma pderiv_comm {d : ℕ} (α β : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv α (MvPolynomial.pderiv β P) =
      MvPolynomial.pderiv β (MvPolynomial.pderiv α P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e r =>
    simp only [MvPolynomial.pderiv_monomial]
    by_cases hαβ : α = β
    · subst hαβ; rfl
    · have hα : (e - Finsupp.single β (1 : ℕ)) α = e α := by
        simp [Finsupp.tsub_apply, Ne.symm hαβ]
      have hβ : (e - Finsupp.single α (1 : ℕ)) β = e β := by
        simp [Finsupp.tsub_apply, hαβ]
      rw [hα, hβ, tsub_right_comm]
      ring_nf

theorem hermiteStep_comm {d : ℕ} (α β : Fin d) (θref : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    hermiteStep α θref (hermiteStep β θref P) = hermiteStep β θref (hermiteStep α θref P) := by
  simp only [hermiteStep_def, map_sub, Derivation.leibniz, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_X, smul_eq_mul, Pi.single_apply]
  rw [pderiv_comm α β P]
  by_cases h : α = β
  · subst h; ring
  · simp [h, Ne.symm h]; ring

/-- Multivariate Hermite polynomial tensor of order `k` with index tuple `idx : Fin k → Fin d`
and reference variance `θref`. -/
def hermitePolyTensor {d : ℕ} : (k : ℕ) → (Fin k → Fin d) → ℝ → MvPolynomial (Fin d) ℝ
  | 0, _, _ => 1
  | k + 1, idx, θref => hermiteStep (idx 0) θref (hermitePolyTensor k (Fin.tail idx) θref)

@[simp, grind =]
theorem hermitePolyTensor_zero {d : ℕ} (idx : Fin 0 → Fin d) (θref : ℝ) :
    hermitePolyTensor 0 idx θref = 1 :=
  hermitePolyTensor.eq_1 θref idx

@[simp, grind =]
theorem hermitePolyTensor_succ {d k : ℕ} (idx : Fin (k + 1) → Fin d) (θref : ℝ) :
    hermitePolyTensor (k + 1) idx θref =
      hermiteStep (idx 0) θref (hermitePolyTensor k (Fin.tail idx) θref) :=
  hermitePolyTensor.eq_2 θref k idx

private lemma hermitePolyTensor_removeNth {d : ℕ} :
    ∀ (k : ℕ) (i : Fin (k + 1)) (idx : Fin (k + 1) → Fin d) (θref : ℝ),
      hermitePolyTensor (k + 1) idx θref =
        hermiteStep (idx i) θref (hermitePolyTensor k (i.removeNth idx) θref)
  | 0, i, idx, θref => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; rw [hermitePolyTensor_succ]; rfl
  | k + 1, i, idx, θref => by
    induction i using Fin.cases with
    | zero => rw [hermitePolyTensor_succ]; rfl
    | succ j =>
      rw [hermitePolyTensor_succ, hermitePolyTensor_removeNth k j (Fin.tail idx) θref,
        hermiteStep_comm]
      have h0 : idx j.succ = Fin.tail idx j := rfl
      have hhead : (j.succ.removeNth idx) 0 = idx 0 := by
        simp [Fin.removeNth, Fin.succAbove]
      have htail : Fin.tail (j.succ.removeNth idx) = j.removeNth (Fin.tail idx) := by
        ext m; simp [Fin.removeNth, Fin.tail, Fin.succ_succAbove_succ]
      rw [h0]; conv_rhs => rw [hermitePolyTensor_succ, hhead, htail]

private lemma hermitePolyTensor_equiv {d : ℕ} :
    ∀ (k : ℕ) (σ : Fin k ≃ Fin k) (idx : Fin k → Fin d) (θref : ℝ),
      hermitePolyTensor k (idx ∘ σ) θref = hermitePolyTensor k idx θref
  | 0, _, idx, θref => by simp [hermitePolyTensor_zero]
  | k + 1, σ, idx, θref => by
    rw [hermitePolyTensor_succ, hermitePolyTensor_removeNth k (σ 0) idx θref]
    congr 1
    let f₁ : Fin k → {x : Fin (k + 1) // x ≠ σ 0} :=
      fun j ↦ ⟨(σ 0).succAbove j, Fin.succAbove_ne (σ 0) j⟩
    let f₂ : Fin k → {x : Fin (k + 1) // x ≠ σ 0} :=
      fun j ↦ ⟨σ j.succ, fun h ↦ Fin.succ_ne_zero j (σ.injective h)⟩
    have hf₁ : Function.Bijective f₁ :=
      (Fintype.bijective_iff_injective_and_card f₁).mpr
        ⟨fun a b h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h), by simp⟩
    have hf₂ : Function.Bijective f₂ :=
      (Fintype.bijective_iff_injective_and_card f₂).mpr
        ⟨fun a b h ↦ Fin.succ_inj.mp (σ.injective (congrArg Subtype.val h)), by simp⟩
    let τ : Fin k ≃ Fin k := (Equiv.ofBijective f₂ hf₂).trans (Equiv.ofBijective f₁ hf₁).symm
    have hcomp : Fin.tail (idx ∘ σ) = ((σ 0).removeNth idx) ∘ τ := by
      funext j
      have hval : (σ 0).succAbove (τ j) = σ j.succ :=
        congrArg Subtype.val ((Equiv.ofBijective f₁ hf₁).apply_symm_apply (f₂ j))
      exact congrArg idx hval.symm
    rw [hcomp, hermitePolyTensor_equiv k τ]

/-- Symmetry of `hermitePolyTensor` under arbitrary index permutations. -/
theorem hermitePolyTensor_perm {d k : ℕ} (σ : Equiv.Perm (Fin k))
    (idx : Fin k → Fin d) (θref : ℝ) :
    hermitePolyTensor k (idx ∘ σ) θref = hermitePolyTensor k idx θref :=
  hermitePolyTensor_equiv k σ idx θref

/-- Evaluation of `hermitePolyTensor` at a velocity vector `v : EuclideanSpace ℝ (Fin d)`. -/
def hermiteTensor {d : ℕ} (k : ℕ) (idx : Fin k → Fin d) (θref : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval v.ofLp (hermitePolyTensor k idx θref)

theorem hermiteTensor_def {d : ℕ} (k : ℕ) (idx : Fin k → Fin d) (θref : ℝ) :
    hermiteTensor k idx θref =
      fun v ↦ MvPolynomial.eval v.ofLp (hermitePolyTensor k idx θref) :=
  funext fun v ↦ hermiteTensor.eq_1 k idx θref v

@[simp, grind =]
theorem hermiteTensor_apply {d : ℕ} (k : ℕ) (idx : Fin k → Fin d) (θref : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor k idx θref v = MvPolynomial.eval v.ofLp (hermitePolyTensor k idx θref) :=
  hermiteTensor.eq_1 k idx θref v

theorem hermiteTensor_perm {d k : ℕ} (σ : Equiv.Perm (Fin k))
    (idx : Fin k → Fin d) (θref : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor k (idx ∘ σ) θref v = hermiteTensor k idx θref v := by
  simp only [hermiteTensor_apply, hermitePolyTensor_perm]

/-- Number of occurrences of coordinate `c : Fin d` in index tuple `idx : Fin k → Fin d`. -/
def indexCount {k d : ℕ} (c : Fin d) (idx : Fin k → Fin d) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ idx j = c).card

theorem indexCount_def {k d : ℕ} (c : Fin d) (idx : Fin k → Fin d) :
    indexCount c idx = (Finset.univ.filter fun j : Fin k ↦ idx j = c).card :=
  indexCount.eq_1 c idx

theorem sum_indexCount {k d : ℕ} (idx : Fin k → Fin d) :
    ∑ c : Fin d, indexCount c idx = k := by
  simp_rw [indexCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma indexCount_succ {k d : ℕ} (c : Fin d) (idx : Fin (k + 1) → Fin d) :
    indexCount c idx = indexCount c (Fin.tail idx) + if idx 0 = c then 1 else 0 := by
  simp only [indexCount_def, Finset.card_filter, Fin.sum_univ_succ]
  rw [add_comm]; rfl

private lemma hermiteℝ_zero : TauCeti.hermiteℝ 0 = 1 :=
  Polynomial.funext fun x ↦ by simp [TauCeti.eval_hermiteℝ]

private lemma hermiteℝ_one : TauCeti.hermiteℝ 1 = Polynomial.X :=
  Polynomial.funext fun x ↦ by simp [TauCeti.eval_hermiteℝ]

private lemma pderiv_eval₂_X {d : ℕ} (α c : Fin d) (p : ℝ[X]) :
    MvPolynomial.pderiv α (p.eval₂ MvPolynomial.C (MvPolynomial.X c)) =
      if α = c then p.derivative.eval₂ MvPolynomial.C (MvPolynomial.X c) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, hp, hq]
    split_ifs <;> simp
  | monomial n r =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply,
      eq_comm]
    by_cases h : α = c
    · subst h
      simp only [↓reduceIte, mul_one, map_natCast]
      ring
    · simp [h]

private lemma pderiv_prod_eq_zero {d : ℕ} (α : Fin d) (s : Finset (Fin d))
    (f : Fin d → MvPolynomial (Fin d) ℝ) (hf : ∀ c ∈ s, MvPolynomial.pderiv α (f c) = 0) :
    MvPolynomial.pderiv α (∏ c ∈ s, f c) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Derivation.leibniz, hf a (Finset.mem_cons_self _ _),
      ih (fun c hc ↦ hf c (Finset.mem_cons_of_mem hc)), smul_zero, smul_zero, add_zero]

private lemma hermitePolyTensor_one_eq_prod_eval₂ {d : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin d),
      hermitePolyTensor k idx 1 =
        ∏ c : Fin d, (TauCeti.hermiteℝ (indexCount c idx)).eval₂ MvPolynomial.C (MvPolynomial.X c)
  | 0, idx => by
    have hz : ∀ c : Fin d, indexCount c idx = 0 := fun c ↦ by simp [indexCount_def]
    simp [hz, hermiteℝ_zero, hermitePolyTensor_zero]
  | k + 1, idx => by
    rw [hermitePolyTensor_succ, hermitePolyTensor_one_eq_prod_eval₂ k (Fin.tail idx),
      hermiteStep_def, MvPolynomial.C_1, one_mul]
    set α := idx 0
    set f : Fin d → MvPolynomial (Fin d) ℝ := fun c ↦
      (TauCeti.hermiteℝ (indexCount c (Fin.tail idx))).eval₂ MvPolynomial.C (MvPolynomial.X c)
    have hprod_split : ∏ c : Fin d, f c = f α * ∏ c ∈ Finset.univ.erase α, f c :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ α)).symm
    have hpderiv_rest : MvPolynomial.pderiv α (∏ c ∈ Finset.univ.erase α, f c) = 0 :=
      pderiv_prod_eq_zero α _ f fun c hc ↦ by
        simp [f, pderiv_eval₂_X α c, (Finset.mem_erase.mp hc).1.symm]
    rw [hprod_split, Derivation.leibniz, hpderiv_rest, smul_zero, zero_add, smul_eq_mul]
    have hstep : MvPolynomial.X α * (f α * ∏ c ∈ Finset.univ.erase α, f c) -
        (∏ c ∈ Finset.univ.erase α, f c) * MvPolynomial.pderiv α (f α) =
        ((TauCeti.hermiteℝ (indexCount α (Fin.tail idx) + 1)).eval₂
          MvPolynomial.C (MvPolynomial.X α)) * ∏ c ∈ Finset.univ.erase α, f c := by
      have hp : TauCeti.hermiteℝ (indexCount α (Fin.tail idx) + 1) =
          Polynomial.X * TauCeti.hermiteℝ (indexCount α (Fin.tail idx)) -
            (TauCeti.hermiteℝ (indexCount α (Fin.tail idx))).derivative := by
        rw [hermiteℝ_eq_map, hermiteℝ_eq_map, Polynomial.hermite_succ,
          Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.derivative_map]
      have hp_eval : (TauCeti.hermiteℝ (indexCount α (Fin.tail idx) + 1)).eval₂
            MvPolynomial.C (MvPolynomial.X α) =
          MvPolynomial.X α * f α - MvPolynomial.pderiv α (f α) := by
        rw [hp, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, pderiv_eval₂_X,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [hp_eval]; ring
    rw [hstep]
    set g : Fin d → MvPolynomial (Fin d) ℝ := fun c ↦
      (TauCeti.hermiteℝ (indexCount c idx)).eval₂ MvPolynomial.C (MvPolynomial.X c)
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ α)]
    congr 1
    · simp only [g, indexCount_succ α idx, α, ↓reduceIte]
    · refine Finset.prod_congr rfl fun c hc ↦ ?_
      have hne : idx 0 ≠ c := (Finset.mem_erase.mp hc).1.symm
      simp only [g, f, indexCount_succ c idx,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]

private lemma pderiv_scaleVars {d : ℕ} (s : ℝ) (α : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv α
        (MvPolynomial.aeval (fun c ↦ MvPolynomial.C s * MvPolynomial.X c) P) =
      MvPolynomial.C s *
        MvPolynomial.aeval (fun c ↦ MvPolynomial.C s * MvPolynomial.X c)
          (MvPolynomial.pderiv α P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p c hp =>
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_C, smul_eq_mul, hp, Pi.single_apply]
    by_cases h : c = α
    · subst h; simp; ring
    · simp [h]; ring

private lemma eval_aeval_scaleVars {d : ℕ} (s : ℝ) (x : Fin d → ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval x
        (MvPolynomial.aeval (fun c ↦ MvPolynomial.C s * MvPolynomial.X c) P) =
      MvPolynomial.eval (fun c ↦ s * x c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p c hp => simp [map_mul, hp]

private lemma eval_eval₂_C_X {d : ℕ} (x : Fin d → ℝ) (c : Fin d) (p : ℝ[X]) :
    MvPolynomial.eval x (p.eval₂ MvPolynomial.C (MvPolynomial.X c)) = p.eval (x c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, Polynomial.eval_add, hp, hq]
  | monomial n r => simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

private lemma scaleVars_hermitePolyTensor {d : ℕ} (s : ℝ) :
    ∀ (k : ℕ) (idx : Fin k → Fin d),
      MvPolynomial.aeval (fun c ↦ MvPolynomial.C s * MvPolynomial.X c)
          (hermitePolyTensor k idx (s ^ 2)) =
        MvPolynomial.C (s ^ k) * hermitePolyTensor k idx 1
  | 0, idx => by simp [hermitePolyTensor_zero]
  | k + 1, idx => by
    have hcs2 : (MvPolynomial.C (s ^ 2) : MvPolynomial (Fin d) ℝ) =
        MvPolynomial.C s * MvPolynomial.C s := by
      rw [sq, map_mul]
    rw [hermitePolyTensor_succ, hermiteStep_def, map_sub, map_mul, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      hcs2, mul_assoc (MvPolynomial.C s) (MvPolynomial.C s), ← pderiv_scaleVars s,
      scaleVars_hermitePolyTensor s k (Fin.tail idx), MvPolynomial.pderiv_C_mul,
      hermitePolyTensor_succ, hermiteStep_def, MvPolynomial.C_1, one_mul, pow_succ,
      MvPolynomial.C.map_mul]
    ring

private lemma eval_hermitePolyTensor_scale {d : ℕ} (s : ℝ) (k : ℕ) (idx : Fin k → Fin d)
    (x : Fin d → ℝ) :
    MvPolynomial.eval (fun c ↦ s * x c) (hermitePolyTensor k idx (s ^ 2)) =
      s ^ k * MvPolynomial.eval x (hermitePolyTensor k idx 1) := by
  have hev := congrArg (MvPolynomial.eval x) (scaleVars_hermitePolyTensor s k idx)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_aeval_scaleVars] at hev
  exact hev

/-- Connection of `hermiteTensor` at `θref > 0` with products of
`TauCeti.hermiteℝ (indexCount c idx)` scaled by `θref ^ (k / 2)`. -/
theorem hermiteTensor_eq_prod_hermiteℝ {d k : ℕ} (idx : Fin k → Fin d) {θref : ℝ}
    (hθref : 0 < θref) (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor k idx θref v =
      θref ^ ((k : ℝ) / 2) *
        ∏ c : Fin d, (TauCeti.hermiteℝ (indexCount c idx)).eval (v c / Real.sqrt θref) := by
  have hs : Real.sqrt θref ≠ 0 := (Real.sqrt_pos.mpr hθref).ne'
  have hsq : Real.sqrt θref ^ 2 = θref := Real.sq_sqrt hθref.le
  have hv : (fun c ↦ Real.sqrt θref * (v c / Real.sqrt θref)) = v.ofLp := by
    ext c; field_simp [hs]
  have hev := eval_hermitePolyTensor_scale (Real.sqrt θref) k idx (fun c ↦ v c / Real.sqrt θref)
  rw [hv] at hev
  conv at hev => lhs; rhs; rw [hsq]
  rw [hermiteTensor_apply, hev, hermitePolyTensor_one_eq_prod_eval₂, map_prod]
  have hpow : Real.sqrt θref ^ k = θref ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθref.le]; ring_nf
  rw [hpow]
  congr 1
  exact Finset.prod_congr rfl fun c _ ↦ eval_eval₂_C_X _ c _

/-- Multivariate Rodrigues formula at `θref = 1`: `hermiteTensor k idx 1 v` equals the
coordinatewise product of 1D Rodrigues quotients. -/
theorem hermiteTensor_eq_rodrigues_one {d k : ℕ} (idx : Fin k → Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor k idx 1 v =
      ∏ c : Fin d,
        (-1 : ℝ) ^ indexCount c idx *
          iteratedDeriv (indexCount c idx) gaussWeight1D (v c) / gaussWeight1D (v c) := by
  rw [hermiteTensor_eq_prod_hermiteℝ idx one_pos v]
  simp only [Real.sqrt_one, div_one, Real.one_rpow, one_mul]
  exact Finset.prod_congr rfl fun c _ ↦ (rodrigues_gaussWeight1D (indexCount c idx) (v c)).symm

private lemma degreeOf_pderiv_le {d : ℕ} (α c : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.pderiv α P).degreeOf c ≤ P.degreeOf c := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro e he
  have hex : ∃ s ∈ P.support, e = s - Finsupp.single α 1 := by
    by_contra! hnone
    have hcoeff : (MvPolynomial.pderiv α P).coeff e = 0 := by
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hnone s hs)]
    exact (MvPolynomial.mem_support_iff.mp he) hcoeff
  obtain ⟨s, hs, rfl⟩ := hex
  exact le_trans (Nat.sub_le _ _) (Finset.le_sup (f := fun u : Fin d →₀ ℕ ↦ u c) hs)

theorem hermitePolyTensor_degreeOf_le {d : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin d) (θref : ℝ) (c : Fin d),
      (hermitePolyTensor k idx θref).degreeOf c ≤ k
  | 0, _, _, _ => by simp
  | k + 1, idx, θref, c => by
    rw [hermitePolyTensor_succ, hermiteStep_def]
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [MvPolynomial.degreeOf_X]
      have ih := hermitePolyTensor_degreeOf_le k (Fin.tail idx) θref c
      split_ifs <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      exact (degreeOf_pderiv_le (idx 0) c _).trans
        ((hermitePolyTensor_degreeOf_le k (Fin.tail idx) θref c).trans (Nat.le_succ k))

private lemma totalDegree_pderiv_le {d : ℕ} (α : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.pderiv α P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro e he
  have hex : ∃ s ∈ P.support, e = s - Finsupp.single α 1 := by
    by_contra! hnone
    have hcoeff : (MvPolynomial.pderiv α P).coeff e = 0 := by
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hnone s hs)]
    exact (MvPolynomial.mem_support_iff.mp he) hcoeff
  obtain ⟨s, hs, rfl⟩ := hex
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [Finsupp.sum_fintype _ (fun _ (e : ℕ) ↦ e) (fun _ ↦ rfl),
    Finsupp.sum_fintype s (fun _ (e : ℕ) ↦ e) (fun _ ↦ rfl)]
  exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _

theorem hermitePolyTensor_totalDegree_le {d : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin d) (θref : ℝ),
      (hermitePolyTensor k idx θref).totalDegree ≤ k
  | 0, _, _ => by simp
  | k + 1, idx, θref => by
    rw [hermitePolyTensor_succ, hermiteStep_def]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      exact (Nat.add_le_add_left
        (hermitePolyTensor_totalDegree_le k (Fin.tail idx) θref) 1).trans_eq (Nat.add_comm 1 k)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_pderiv_le (idx 0) _).trans
        ((hermitePolyTensor_totalDegree_le k (Fin.tail idx) θref).trans (Nat.le_succ k))

private lemma hermitePolyTensor_integral_pi_aux {d k₁ k₂ : ℕ}
    (idx₁ : Fin k₁ → Fin d) (idx₂ : Fin k₂ → Fin d) :
    ∫ y : Fin d → ℝ,
        MvPolynomial.eval y (hermitePolyTensor k₁ idx₁ 1) *
          MvPolynomial.eval y (hermitePolyTensor k₂ idx₂ 1)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∏ c : Fin d,
        if indexCount c idx₁ = indexCount c idx₂
        then ((indexCount c idx₁).factorial : ℝ) else 0 := by
  have heval : ∀ (k : ℕ) (idx : Fin k → Fin d) (y : Fin d → ℝ),
      MvPolynomial.eval y (hermitePolyTensor k idx 1) =
        ∏ c : Fin d, (TauCeti.hermiteℝ (indexCount c idx)).eval (y c) := fun k idx y ↦ by
    rw [hermitePolyTensor_one_eq_prod_eval₂, map_prod]
    exact Finset.prod_congr rfl fun c _ ↦ eval_eval₂_C_X y c _
  have hfun : (fun y : Fin d → ℝ ↦ MvPolynomial.eval y (hermitePolyTensor k₁ idx₁ 1) *
      MvPolynomial.eval y (hermitePolyTensor k₂ idx₂ 1)) = fun y ↦
      ∏ c : Fin d, (TauCeti.hermiteℝ (indexCount c idx₁)).eval (y c) *
        (TauCeti.hermiteℝ (indexCount c idx₂)).eval (y c) := by
    ext y; rw [heval, heval, ← Finset.prod_mul_distrib]
  rw [hfun, integral_fintype_prod_eq_prod (f := fun c (x : ℝ) ↦
    (TauCeti.hermiteℝ (indexCount c idx₁)).eval x *
      (TauCeti.hermiteℝ (indexCount c idx₂)).eval x)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have h0 := TauCeti.integral_hermite_mul_hermite_gaussianReal (indexCount c idx₁)
    (indexCount c idx₂)
  simp only [← TauCeti.eval_hermiteℝ] at h0
  rw [h0]
  split_ifs with h
  · rw [h]
  · rfl

/-- Multivariate Gaussian orthogonality for unequal tensor orders `k₁ ≠ k₂`. -/
theorem hermitePolyTensor_integral_pi_ne {d k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    (idx₁ : Fin k₁ → Fin d) (idx₂ : Fin k₂ → Fin d) :
    ∫ y : Fin d → ℝ,
        MvPolynomial.eval y (hermitePolyTensor k₁ idx₁ 1) *
          MvPolynomial.eval y (hermitePolyTensor k₂ idx₂ 1)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 0 := by
  rw [hermitePolyTensor_integral_pi_aux]
  by_contra! hne0
  have hall : ∀ c : Fin d, indexCount c idx₁ = indexCount c idx₂ := by
    intro c
    by_contra hc
    have h0 : (∏ x : Fin d, if indexCount x idx₁ = indexCount x idx₂
        then ((indexCount x idx₁).factorial : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
    exact hne0 h0
  have hsum : k₁ = k₂ := by
    rw [← sum_indexCount idx₁, ← sum_indexCount idx₂]
    exact Finset.sum_congr rfl fun c _ ↦ hall c
  exact hne hsum

/-- Multivariate Gaussian orthogonality (`_main.tex:2435`): for equal order `k`, the integral of
`H_k(idx₁) * H_k(idx₂)` against `Measure.pi (fun _ ↦ gaussianReal 0 1)` counts the permutations
matching `idx₁` and `idx₂`. -/
theorem hermitePolyTensor_integral_pi {d k : ℕ}
    (idx₁ idx₂ : Fin k → Fin d) :
    ∫ y : Fin d → ℝ,
        MvPolynomial.eval y (hermitePolyTensor k idx₁ 1) *
          MvPolynomial.eval y (hermitePolyTensor k idx₂ 1)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∑ σ : Equiv.Perm (Fin k), ∏ j : Fin k, if idx₁ j = idx₂ (σ j) then (1 : ℝ) else 0 := by
  rw [hermitePolyTensor_integral_pi_aux]
  have hrhs : (∑ σ : Equiv.Perm (Fin k),
      ∏ j : Fin k, if idx₁ j = idx₂ (σ j) then (1 : ℝ) else 0) =
      (Fintype.card {σ : Equiv.Perm (Fin k) // ∀ j : Fin k, idx₁ j = idx₂ (σ j)} : ℝ) := by
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        (∏ j : Fin k, if idx₁ j = idx₂ (σ j) then (1 : ℝ) else 0) =
          if ∀ j : Fin k, idx₁ j = idx₂ (σ j) then (1 : ℝ) else 0 := fun σ ↦ by
      by_cases h : ∀ j : Fin k, idx₁ j = idx₂ (σ j)
      · simp [h]
      · push Not at h; obtain ⟨j, hj⟩ := h
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd (h' j) hj)]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h' ↦ absurd h' hj)
    simp_rw [hterm]
    rw [Finset.sum_boole, Fintype.card_subtype]
  rw [hrhs]
  by_cases hall : ∀ c : Fin d, indexCount c idx₁ = indexCount c idx₂
  · have hprod : (∏ c : Fin d, if indexCount c idx₁ = indexCount c idx₂
        then ((indexCount c idx₁).factorial : ℝ) else 0) =
        ∏ c : Fin d, ((indexCount c idx₁).factorial : ℝ) :=
      Finset.prod_congr rfl fun c _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall c) h
    rw [hprod]
    let e : {σ : Equiv.Perm (Fin k) // ∀ j : Fin k, idx₁ j = idx₂ (σ j)} ≃
        (∀ c : Fin d, ({j : Fin k // idx₁ j = c} ≃ {j : Fin k // idx₂ j = c})) :=
      { toFun := fun ⟨σ, hσ⟩ c ↦
          { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, (hσ j).symm.trans hj⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by
              have := hσ (σ.symm i)
              simp only [Equiv.apply_symm_apply] at this; exact this.trans hi⟩
            left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.symm_apply_apply j)
            right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.apply_symm_apply i) }
        invFun := fun g ↦
          ⟨{ toFun := fun j ↦ (g (idx₁ j) ⟨j, rfl⟩).1
             invFun := fun i ↦ ((g (idx₂ i)).symm ⟨i, rfl⟩).1
             left_inv := fun j ↦ by
               dsimp only
               let y := g (idx₁ j) ⟨j, rfl⟩
               have hy : idx₂ y.1 = idx₁ j := y.2
               have hcast : ∀ (c₁ c₂ : Fin d) (hc : c₁ = c₂) (z : {i // idx₂ i = c₁}),
                   ((g c₂).symm ⟨z.1, hc ▸ z.2⟩).1 = ((g c₁).symm z).1 := by
                 intro c₁ c₂ hc z; subst hc; rfl
               change ((g (idx₂ y.1)).symm ⟨y.1, rfl⟩).1 = j
               rw [hcast (idx₁ j) (idx₂ y.1) hy.symm y]
               exact congrArg Subtype.val ((g (idx₁ j)).symm_apply_apply ⟨j, rfl⟩)
             right_inv := fun i ↦ by
               dsimp only
               let x := (g (idx₂ i)).symm ⟨i, rfl⟩
               have hx : idx₁ x.1 = idx₂ i := x.2
               have hcast : ∀ (c₁ c₂ : Fin d) (hc : c₁ = c₂) (z : {j // idx₁ j = c₁}),
                   (g c₂ ⟨z.1, hc ▸ z.2⟩).1 = (g c₁ z).1 := by
                 intro c₁ c₂ hc z; subst hc; rfl
               change (g (idx₁ x.1) ⟨x.1, rfl⟩).1 = i
               rw [hcast (idx₂ i) (idx₁ x.1) hx.symm x]
               exact congrArg Subtype.val ((g (idx₂ i)).apply_symm_apply ⟨i, rfl⟩) },
           fun j ↦ (g (idx₁ j) ⟨j, rfl⟩).2.symm⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun g ↦ funext fun c ↦ Equiv.ext fun ⟨j, hj⟩ ↦ Subtype.ext (by
          dsimp only; subst hj; rfl) }
    rw [Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hc1 : Fintype.card {j : Fin k // idx₁ j = c} = indexCount c idx₁ := by
      rw [indexCount_def, Fintype.card_subtype]
    have hc2 : Fintype.card {j : Fin k // idx₂ j = c} = indexCount c idx₂ := by
      rw [indexCount_def, Fintype.card_subtype]
    have hec : {j : Fin k // idx₁ j = c} ≃ {j : Fin k // idx₂ j = c} :=
      Fintype.equivOfCardEq (by rw [hc1, hc2, hall c])
    rw [Fintype.card_equiv hec, hc1]
  · push Not at hall
    obtain ⟨c₀, hc₀⟩ := hall
    have hlhs : (∏ c : Fin d, if indexCount c idx₁ = indexCount c idx₂
        then ((indexCount c idx₁).factorial : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hc₀)
    have hemp : IsEmpty {σ : Equiv.Perm (Fin k) // ∀ j : Fin k, idx₁ j = idx₂ (σ j)} := by
      refine ⟨fun ⟨σ, hσ⟩ ↦ hc₀ ?_⟩
      let e₀ : {j : Fin k // idx₁ j = c₀} ≃ {j : Fin k // idx₂ j = c₀} :=
        { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, (hσ j).symm.trans hj⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by
            have := hσ (σ.symm i)
            simp only [Equiv.apply_symm_apply] at this; exact this.trans hi⟩
          left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.apply_symm_apply i) }
      rw [indexCount_def, indexCount_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr e₀
    rw [hlhs, Fintype.card_eq_zero, Nat.cast_zero]

/-! ### 2. Christoffel--Darboux identity and 1D Gauss--Hermite weight discrepancy -/

/-- Christoffel--Darboux identity for `TauCeti.hermiteℝ` (`n = m + 1`). -/
theorem christoffel_darboux_hermiteℝ (m : ℕ) (y : ℝ) :
    (Polynomial.X - Polynomial.C y) *
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((TauCeti.hermiteℝ k).eval y / (k.factorial : ℝ)) *
            TauCeti.hermiteℝ k =
      Polynomial.C ((TauCeti.hermiteℝ m).eval y / (m.factorial : ℝ)) *
          TauCeti.hermiteℝ (m + 1) -
        Polynomial.C ((TauCeti.hermiteℝ (m + 1)).eval y / (m.factorial : ℝ)) *
          TauCeti.hermiteℝ m := by
  have hrec : ∀ n : ℕ, TauCeti.hermiteℝ (n + 2) =
      Polynomial.X * TauCeti.hermiteℝ (n + 1) -
        Polynomial.C ((n + 1 : ℕ) : ℝ) * TauCeti.hermiteℝ n := fun n ↦ by
    rw [hermiteℝ_eq_map (n + 2), hermiteℝ_eq_map (n + 1), hermiteℝ_eq_map n,
      Polynomial.hermite_add_two, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast, ← Polynomial.C_eq_natCast]
  induction m with
  | zero =>
    simp [hermiteℝ_zero, hermiteℝ_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hev : (TauCeti.hermiteℝ (m + 2)).eval y =
        y * (TauCeti.hermiteℝ (m + 1)).eval y -
          ((m + 1 : ℕ) : ℝ) * (TauCeti.hermiteℝ m).eval y := by
      have h0 := congrArg (Polynomial.eval y) (hrec m)
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] using h0
    set Hm := TauCeti.hermiteℝ m
    set Hm1 := TauCeti.hermiteℝ (m + 1)
    have h1 : Hm.eval y / (m.factorial : ℝ) =
        (Hm.eval y * ((m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))⁻¹ := by
      field_simp [hm_ne, hm1_ne]
    have h2 : Hm1.eval y / (m.factorial : ℝ) =
        (Hm1.eval y * ((m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))⁻¹ := by
      field_simp [hm_ne, hm1_ne]
    rw [hev, hrec m, hfac, h1, h2]
    simp only [div_eq_mul_inv, Polynomial.C_mul, Polynomial.C_sub]
    ring

/-- **Source-discrepancy disproof on Appendix C (`_main.tex:2493`)**: the paper's formula
`n! * He_{n-1}(v_i)^{-2}` fails already at `n = 2`, giving `2` instead of `1 / 2`. -/
theorem gaussHermiteWeight_paper_formula_disproof :
    (Nat.factorial 2 : ℝ) *
        ((TauCeti.hermiteℝ 1).eval (Quadrature.gaussHermiteNodes 2 0)) ^ (-2 : ℤ) = 2 ∧
      Quadrature.gaussHermiteWeight 2 0 = 1 / 2 ∧
      (Nat.factorial 2 : ℝ) *
          ((TauCeti.hermiteℝ 1).eval (Quadrature.gaussHermiteNodes 2 0)) ^ (-2 : ℤ) ≠
        Quadrature.gaussHermiteWeight 2 0 := by
  have h1 : (TauCeti.hermiteℝ 1).eval (Quadrature.gaussHermiteNodes 2 0) = -1 := by
    rw [Quadrature.gaussHermiteNodes_two_zero, TauCeti.eval_hermiteℝ, Polynomial.hermite_one,
      Polynomial.aeval_X]
  have hw : Quadrature.gaussHermiteWeight 2 0 = 1 / 2 := Quadrature.gaussHermiteWeight_two 0
  have hlhs : (Nat.factorial 2 : ℝ) *
      ((TauCeti.hermiteℝ 1).eval (Quadrature.gaussHermiteNodes 2 0)) ^ (-2 : ℤ) = 2 := by
    rw [h1]; norm_num [Nat.factorial]
  exact ⟨hlhs, hw, by rw [hlhs, hw]; norm_num⟩

/-- **Sharp repair of the 1D Gauss--Hermite weight formula (`_main.tex:2493`)**: for every `1 ≤ n`
and `i : Fin n`, `w_i = (n - 1)! / (n * He_{n-1}(v_i)^2)`. -/
theorem gaussHermiteWeight_eq_factorial_div {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Quadrature.gaussHermiteWeight n i =
      ((n - 1).factorial : ℝ) /
        ((n : ℝ) * ((TauCeti.hermiteℝ (n - 1)).eval (Quadrature.gaussHermiteNodes n i)) ^ 2) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    simp only [Nat.add_sub_cancel]
    let v := Quadrature.gaussHermiteNodes (m + 1)
    let Hm := TauCeti.hermiteℝ m
    let Hm1 := TauCeti.hermiteℝ (m + 1)
    let P : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
      Polynomial.C ((TauCeti.hermiteℝ k).eval (v i) / (k.factorial : ℝ)) * TauCeti.hermiteℝ k
    have hCD : (Polynomial.X - Polynomial.C (v i)) * P =
        Polynomial.C (Hm.eval (v i) / (m.factorial : ℝ)) * Hm1 := by
      have h0 := christoffel_darboux_hermiteℝ m (v i)
      have hroot : Hm1.eval (v i) = 0 := Quadrature.eval_hermiteℝ_gaussHermiteNodes (m + 1) i
      simpa [P, Hm, Hm1, hroot] using h0
    have hP_other : ∀ j : Fin (m + 1), j ≠ i → P.eval (v j) = 0 := fun j hji ↦ by
      have hev := congrArg (Polynomial.eval (v j)) hCD
      have hroot : Hm1.eval (v j) = 0 := Quadrature.eval_hermiteℝ_gaussHermiteNodes (m + 1) j
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        hroot, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (sub_ne_zero.mpr ((Quadrature.injective_gaussHermiteNodes (m + 1)).ne hji))
    have hP_vi : P.eval (v i) = ((m + 1 : ℕ) : ℝ) * (Hm.eval (v i)) ^ 2 / (m.factorial : ℝ) := by
      have hder := congrArg Polynomial.derivative hCD
      have hder1 : Polynomial.derivative ((Polynomial.X - Polynomial.C (v i)) * P) =
          P + (Polynomial.X - Polynomial.C (v i)) * P.derivative := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul]
      have hder2 : Polynomial.derivative (Polynomial.C (Hm.eval (v i) / (m.factorial : ℝ)) * Hm1) =
          Polynomial.C (Hm.eval (v i) / (m.factorial : ℝ)) *
            (Polynomial.C ((m + 1 : ℕ) : ℝ) * Hm) := by
        rw [Polynomial.derivative_C_mul]
        congr 1
        dsimp only [Hm1, Hm]
        rw [hermiteℝ_eq_map (m + 1), hermiteℝ_eq_map m, Polynomial.derivative_map,
          Polynomial.derivative_hermite_succ, nsmul_eq_mul, Polynomial.map_mul,
          Polynomial.map_natCast, ← Polynomial.C_eq_natCast]
      rw [hder1, hder2] at hder
      have hev := congrArg (Polynomial.eval (v i)) hder
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      rw [hev]; ring
    have hP_deg : P.natDegree ≤ 2 * (m + 1) - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun k hk ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Quadrature.natDegree_hermiteℝ_eq]
      have hk_lt : k < m + 1 := Finset.mem_range.mp hk
      omega
    have hexact := Quadrature.gaussHermiteEval_poly_eq_integral (Nat.succ_pos m) hP_deg
    have hlhs : Quadrature.gaussHermiteEval (m + 1) (fun x ↦ P.eval x) =
        Quadrature.gaussHermiteWeight (m + 1) i * P.eval (v i) := by
      rw [Quadrature.gaussHermiteEval_apply]
      exact Finset.sum_eq_single i (fun j _ hji ↦ by
        simp only [smul_eq_mul]
        rw [show Quadrature.gaussHermiteNodes (m + 1) j = v j from rfl, hP_other j hji, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h)
    have hrhs : ∫ x, P.eval x ∂(gaussianReal 0 1) = 1 := by
      have hfun : (fun x : ℝ ↦ P.eval x) = fun x ↦ ∑ k ∈ Finset.range (m + 1),
          ((TauCeti.hermiteℝ k).eval (v i) / (k.factorial : ℝ)) *
            ((TauCeti.hermiteℝ k).eval x * (TauCeti.hermiteℝ 0).eval x) := by
        ext x; simp [P, Polynomial.eval_finsetSum, TauCeti.eval_hermiteℝ]
      have hint : ∀ k ∈ Finset.range (m + 1), Integrable (fun x : ℝ ↦
          ((TauCeti.hermiteℝ k).eval (v i) / (k.factorial : ℝ)) *
            ((TauCeti.hermiteℝ k).eval x * (TauCeti.hermiteℝ 0).eval x)) (gaussianReal 0 1) := by
        intro k _
        have h0 := TauCeti.integrable_eval_of_forall_integrable_pow
          (fun r ↦ TauCeti.integrable_pow_gaussianReal 0 1 r)
          (TauCeti.hermiteℝ k * TauCeti.hermiteℝ 0)
        simpa [Polynomial.eval_mul] using h0.const_mul _
      rw [hfun, integral_finsetSum _ hint]
      simp_rw [integral_const_mul]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          ∫ x, (TauCeti.hermiteℝ k).eval x * (TauCeti.hermiteℝ 0).eval x ∂(gaussianReal 0 1) =
            if k = 0 then 1 else 0 := fun k _ ↦ by
        have h := TauCeti.integral_hermite_mul_hermite_gaussianReal k 0
        simpa [← TauCeti.eval_hermiteℝ, hermiteℝ_zero] using h
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hterm k hk]]
      rw [Finset.sum_eq_single 0]
      · simp [TauCeti.eval_hermiteℝ]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
    have hprod_one : Quadrature.gaussHermiteWeight (m + 1) i *
        (((m + 1 : ℕ) : ℝ) * (Hm.eval (v i)) ^ 2 / (m.factorial : ℝ)) = 1 := by
      rw [← hP_vi, ← hlhs, hexact, hrhs]
    have hden_ne : ((m + 1 : ℕ) : ℝ) * (Hm.eval (v i)) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_div, mul_zero] at hprod_one
      exact zero_ne_one hprod_one
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    push_cast at hprod_one hden_ne ⊢
    exact eq_div_of_mul_eq hden_ne (by
      have h2 := (div_eq_iff hm_ne).mp (by simpa [mul_div_assoc'] using hprod_one)
      linarith)

/-! ### 3. Explicit Hermite polynomial tensors and contractions up to order 4 -/

private lemma pderiv_X_eq {d : ℕ} (α β : Fin d) :
    MvPolynomial.pderiv α (MvPolynomial.X β : MvPolynomial (Fin d) ℝ) =
      MvPolynomial.C (if α = β then 1 else 0) := by
  by_cases h : α = β
  · subst h; simp [MvPolynomial.pderiv_X]
  · simp [MvPolynomial.pderiv_X, h, Ne.symm h]

theorem hermitePolyTensor_one {d : ℕ} (α : Fin d) (θref : ℝ) :
    hermitePolyTensor 1 ![α] θref = MvPolynomial.X α := by
  rw [hermitePolyTensor_succ, hermiteStep_def]
  simp [hermitePolyTensor_zero]

theorem hermitePolyTensor_two {d : ℕ} (α β : Fin d) (θref : ℝ) :
    hermitePolyTensor 2 ![α, β] θref =
      MvPolynomial.X α * MvPolynomial.X β -
        MvPolynomial.C θref * MvPolynomial.C (if α = β then 1 else 0) := by
  rw [hermitePolyTensor_succ, show Fin.tail ![α, β] = ![β] from rfl, hermitePolyTensor_one,
    hermiteStep_def, pderiv_X_eq]
  rfl

theorem hermitePolyTensor_three {d : ℕ} (α β γ : Fin d) (θref : ℝ) :
    hermitePolyTensor 3 ![α, β, γ] θref =
      MvPolynomial.X α * MvPolynomial.X β * MvPolynomial.X γ -
        MvPolynomial.C θref *
          (MvPolynomial.X α * MvPolynomial.C (if β = γ then 1 else 0) +
            MvPolynomial.X β * MvPolynomial.C (if α = γ then 1 else 0) +
            MvPolynomial.X γ * MvPolynomial.C (if α = β then 1 else 0)) := by
  rw [hermitePolyTensor_succ, show Fin.tail ![α, β, γ] = ![β, γ] from rfl,
    hermitePolyTensor_two, hermiteStep_def]
  simp only [Matrix.cons_val_zero, map_sub, Derivation.leibniz, MvPolynomial.pderiv_C,
    pderiv_X_eq, smul_eq_mul, mul_zero, add_zero, sub_zero]
  ring

theorem hermitePolyTensor_four {d : ℕ} (α β γ δ : Fin d) (θref : ℝ) :
    hermitePolyTensor 4 ![α, β, γ, δ] θref =
      MvPolynomial.X α * MvPolynomial.X β * MvPolynomial.X γ * MvPolynomial.X δ -
        MvPolynomial.C θref *
          (MvPolynomial.X α * MvPolynomial.X β * MvPolynomial.C (if γ = δ then 1 else 0) +
            MvPolynomial.X α * MvPolynomial.X γ * MvPolynomial.C (if β = δ then 1 else 0) +
            MvPolynomial.X α * MvPolynomial.X δ * MvPolynomial.C (if β = γ then 1 else 0) +
            MvPolynomial.X β * MvPolynomial.X γ * MvPolynomial.C (if α = δ then 1 else 0) +
            MvPolynomial.X β * MvPolynomial.X δ * MvPolynomial.C (if α = γ then 1 else 0) +
            MvPolynomial.X γ * MvPolynomial.X δ * MvPolynomial.C (if α = β then 1 else 0)) +
        MvPolynomial.C (θref ^ 2) *
          (MvPolynomial.C (if α = β then 1 else 0) * MvPolynomial.C (if γ = δ then 1 else 0) +
            MvPolynomial.C (if α = γ then 1 else 0) * MvPolynomial.C (if β = δ then 1 else 0) +
            MvPolynomial.C (if α = δ then 1 else 0) *
              MvPolynomial.C (if β = γ then 1 else 0)) := by
  rw [hermitePolyTensor_succ, show Fin.tail ![α, β, γ, δ] = ![β, γ, δ] from rfl,
    hermitePolyTensor_three, hermiteStep_def]
  simp only [Matrix.cons_val_zero, map_sub, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
    pderiv_X_eq, smul_eq_mul, mul_zero, add_zero, zero_add, sq, MvPolynomial.C.map_mul]
  ring

theorem hermiteTensor_zero {d : ℕ} (idx : Fin 0 → Fin d) (θref : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor 0 idx θref v = 1 := by
  rw [hermiteTensor_apply, hermitePolyTensor_zero, map_one]

theorem hermiteTensor_one {d : ℕ} (α : Fin d) (θref : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor 1 ![α] θref v = v α := by
  rw [hermiteTensor_apply, hermitePolyTensor_one, MvPolynomial.eval_X]

theorem hermiteTensor_two {d : ℕ} (α β : Fin d) (θref : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor 2 ![α, β] θref v = v α * v β - θref * (if α = β then 1 else 0) := by
  rw [hermiteTensor_apply, hermitePolyTensor_two]
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

theorem hermiteTensor_three {d : ℕ} (α β γ : Fin d) (θref : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor 3 ![α, β, γ] θref v =
      v α * v β * v γ -
        θref * (v α * (if β = γ then 1 else 0) + v β * (if α = γ then 1 else 0) +
          v γ * (if α = β then 1 else 0)) := by
  rw [hermiteTensor_apply, hermitePolyTensor_three]
  simp only [map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

theorem hermiteTensor_four {d : ℕ} (α β γ δ : Fin d) (θref : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hermiteTensor 4 ![α, β, γ, δ] θref v =
      v α * v β * v γ * v δ -
        θref * (v α * v β * (if γ = δ then 1 else 0) + v α * v γ * (if β = δ then 1 else 0) +
          v α * v δ * (if β = γ then 1 else 0) + v β * v γ * (if α = δ then 1 else 0) +
          v β * v δ * (if α = γ then 1 else 0) + v γ * v δ * (if α = β then 1 else 0)) +
        θref ^ 2 * ((if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
          (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
          (if α = δ then 1 else 0) * (if β = γ then 1 else 0)) := by
  rw [hermiteTensor_apply, hermitePolyTensor_four]
  simp only [map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- Contracted third-order Hermite tensor (`_main.tex:2552-2554`). -/
theorem sum_hermiteTensor_three_contract {d : ℕ} (α : Fin d) (θref : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ β : Fin d, hermiteTensor 3 ![α, β, β] θref v =
      v α * (‖v‖ ^ 2 - θref * ((d : ℝ) + 2)) := by
  simp only [hermiteTensor_three, ↓reduceIte, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsq : ∑ β : Fin d, v α * v β * v β = v α * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  rw [hsq]; ring

/-- Contracted fourth-order Hermite tensor (`_main.tex:2556-2560`). -/
theorem sum_hermiteTensor_four_contract {d : ℕ} (α β : Fin d) (θref : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ γ : Fin d, hermiteTensor 4 ![α, β, γ, γ] θref v =
      v α * v β * (‖v‖ ^ 2 - θref * ((d : ℝ) + 4)) -
        θref * (if α = β then 1 else 0) * (‖v‖ ^ 2 - θref * ((d : ℝ) + 2)) := by
  simp only [hermiteTensor_four, ↓reduceIte, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have hsq1 : ∑ γ : Fin d, v α * v β * v γ * v γ = v α * v β * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    ring
  have hsq2 : (∑ γ : Fin d, if α = β then v γ * v γ else 0) =
      if α = β then ‖v‖ ^ 2 else 0 := by
    by_cases h : α = β
    · simp only [h, ↓reduceIte, EuclideanSpace.real_norm_sq_eq]; simp_rw [sq]
    · simp [h]
  rw [hsq1, hsq2]
  by_cases h : α = β <;> simp [h] <;> ring

/-! ### 4. Grad--Hermite expansion, arbitrary-moment and equilibrium coefficients -/

/-- Single order-`n` term `(n! * θref^n)⁻¹ * (a_n : H_n(v))` of the Grad expansion. -/
def gradHermiteTerm {d : ℕ} (a : (n : ℕ) → (Fin n → Fin d) → ℝ) (θref : ℝ) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n.factorial : ℝ) * θref ^ n)⁻¹ *
    ∑ idx : Fin n → Fin d, a n idx * hermiteTensor n idx θref v

theorem gradHermiteTerm_def {d : ℕ} (a : (n : ℕ) → (Fin n → Fin d) → ℝ) (θref : ℝ) (n : ℕ) :
    gradHermiteTerm a θref n = fun v ↦
      ((n.factorial : ℝ) * θref ^ n)⁻¹ *
        ∑ idx : Fin n → Fin d, a n idx * hermiteTensor n idx θref v :=
  funext fun v ↦ gradHermiteTerm.eq_1 a θref n v

@[simp, grind =]
theorem gradHermiteTerm_apply {d : ℕ} (a : (n : ℕ) → (Fin n → Fin d) → ℝ) (θref : ℝ) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gradHermiteTerm a θref n v =
      ((n.factorial : ℝ) * θref ^ n)⁻¹ *
        ∑ idx : Fin n → Fin d, a n idx * hermiteTensor n idx θref v :=
  gradHermiteTerm.eq_1 a θref n v

/-- Truncated order-`N` discrete Grad--Hermite expansion (`_main.tex:2507-2512`). -/
def gradHermiteExpansion {d : ℕ} (N : ℕ) (a : (n : ℕ) → (Fin n → Fin d) → ℝ)
    (θref w : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  w * ∑ n ∈ Finset.range (N + 1), gradHermiteTerm a θref n v

theorem gradHermiteExpansion_def {d : ℕ} (N : ℕ) (a : (n : ℕ) → (Fin n → Fin d) → ℝ)
    (θref w : ℝ) :
    gradHermiteExpansion N a θref w = fun v ↦
      w * ∑ n ∈ Finset.range (N + 1), gradHermiteTerm a θref n v :=
  funext fun v ↦ gradHermiteExpansion.eq_1 N a θref w v

@[simp, grind =]
theorem gradHermiteExpansion_apply {d : ℕ} (N : ℕ) (a : (n : ℕ) → (Fin n → Fin d) → ℝ)
    (θref w : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    gradHermiteExpansion N a θref w v =
      w * ∑ n ∈ Finset.range (N + 1), gradHermiteTerm a θref n v :=
  gradHermiteExpansion.eq_1 N a θref w v

/-- Canonical ordered index tuple corresponding to a monomial exponent `e : Fin d →₀ ℕ`. -/
def canonTuple {d : ℕ} (e : Fin d →₀ ℕ) : Fin (∑ c : Fin d, e c) → Fin d :=
  fun j ↦
    ((Fintype.equivFin (Σ c : Fin d, Fin (e c))).symm
      (Fin.cast (by simp [Fintype.card_sigma]) j)).1

theorem canonTuple_def {d : ℕ} (e : Fin d →₀ ℕ) :
    canonTuple e = fun j ↦
      ((Fintype.equivFin (Σ c : Fin d, Fin (e c))).symm
        (Fin.cast (by simp [Fintype.card_sigma]) j)).1 :=
  funext fun j ↦ canonTuple.eq_1 e j

private lemma indexCount_canonTuple {d : ℕ} (e : Fin d →₀ ℕ) (c : Fin d) :
    indexCount c (canonTuple e) = e c := by
  rw [indexCount_def, ← Fintype.card_subtype]
  let e₁ : Fin (∑ c' : Fin d, e c') ≃ (Σ c' : Fin d, Fin (e c')) :=
    (Fin.castOrderIso (by simp [Fintype.card_sigma])).toEquiv.trans
      (Fintype.equivFin (Σ c' : Fin d, Fin (e c'))).symm
  let φ₁ : {j : Fin (∑ c' : Fin d, e c') // canonTuple e j = c} ≃
      {p : Σ c' : Fin d, Fin (e c') // p.1 = c} :=
    Equiv.subtypeEquiv e₁ fun j ↦ by simp [canonTuple_def, e₁]
  let φ₂ : {p : Σ c' : Fin d, Fin (e c') // p.1 = c} ≃ Fin (e c) :=
    { toFun := fun ⟨⟨_, i⟩, hc⟩ ↦ hc ▸ i
      invFun := fun i ↦ ⟨⟨c, i⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hc⟩ ↦ by subst hc; rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr (φ₁.trans φ₂)

private lemma exists_perm_of_indexCount_eq {d k : ℕ} (idx₁ idx₂ : Fin k → Fin d)
    (h : ∀ c : Fin d, indexCount c idx₁ = indexCount c idx₂) :
    ∃ σ : Equiv.Perm (Fin k), idx₂ ∘ σ = idx₁ := by
  let φ : ∀ c : Fin d, {j : Fin k // idx₁ j = c} ≃ {j : Fin k // idx₂ j = c} := fun c ↦
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_subtype, ← indexCount_def] using h c)
  let ψ : Fin k ≃ Fin k :=
    (Equiv.sigmaFiberEquiv idx₁).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv idx₂))
  refine ⟨ψ, funext fun j ↦ ?_⟩
  change idx₂ ((Equiv.sigmaFiberEquiv idx₂) ⟨idx₁ j, φ (idx₁ j) ⟨j, rfl⟩⟩) = idx₁ j
  exact (φ (idx₁ j) ⟨j, rfl⟩).2

/-- Linear moment pairing evaluating a polynomial `P : MvPolynomial (Fin d) ℝ` against moment
tensors `M : (k : ℕ) → (Fin k → Fin d) → ℝ`. -/
def momentEval {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (P : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ e ∈ P.support, P.coeff e * M (∑ c : Fin d, e c) (canonTuple e)

theorem momentEval_def {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    momentEval M P = ∑ e ∈ P.support, P.coeff e * M (∑ c : Fin d, e c) (canonTuple e) :=
  momentEval.eq_1 M P

private lemma momentEval_eq_sum_of_subset {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    {P : MvPolynomial (Fin d) ℝ} {s : Finset (Fin d →₀ ℕ)} (hs : P.support ⊆ s) :
    momentEval M P = ∑ e ∈ s, P.coeff e * M (∑ c : Fin d, e c) (canonTuple e) := by
  rw [momentEval_def]
  exact Finset.sum_subset hs fun e _ he ↦ by
    rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]

@[simp]
theorem momentEval_zero {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ) :
    momentEval M 0 = 0 := by
  simp [momentEval_def]

theorem momentEval_monomial {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (e : Fin d →₀ ℕ) (r : ℝ) :
    momentEval M (MvPolynomial.monomial e r) = r * M (∑ c : Fin d, e c) (canonTuple e) := by
  rw [momentEval_eq_sum_of_subset M MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp]
theorem momentEval_C {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ) (r : ℝ) :
    momentEval M (MvPolynomial.C r) = r * M 0 ![] := by
  rw [MvPolynomial.C_apply, momentEval_monomial]
  have hsum : (∑ c : Fin d, (0 : Fin d →₀ ℕ) c) = 0 := by simp
  have hf : ∀ (k : ℕ) (hk : k = 0) (f : Fin k → Fin d), M k f = M 0 ![] := by
    intro k hk f; subst hk; congr 1; funext i; exact i.elim0
  rw [hf _ hsum]

theorem momentEval_add {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (P Q : MvPolynomial (Fin d) ℝ) :
    momentEval M (P + Q) = momentEval M P + momentEval M Q := by
  rw [momentEval_eq_sum_of_subset M MvPolynomial.support_add,
    momentEval_eq_sum_of_subset M (s := P.support ∪ Q.support) Finset.subset_union_left,
    momentEval_eq_sum_of_subset M (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hc : (P + Q).coeff e = P.coeff e + Q.coeff e :=
    congrArg (fun f : (Fin d →₀ ℕ) →₀ ℝ ↦ f e) (AddMonoidAlgebra.coeff_add P Q)
  rw [hc, add_mul]

theorem momentEval_sub {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (P Q : MvPolynomial (Fin d) ℝ) :
    momentEval M (P - Q) = momentEval M P - momentEval M Q :=
  eq_sub_of_add_eq (by rw [← momentEval_add, sub_add_cancel])

theorem momentEval_C_mul {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ) (r : ℝ)
    (P : MvPolynomial (Fin d) ℝ) :
    momentEval M (MvPolynomial.C r * P) = r * momentEval M P := by
  have hsub : (MvPolynomial.C r * P).support ⊆ P.support := fun e he ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at he
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul he)
  rw [momentEval_eq_sum_of_subset M hsub, momentEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.coeff_C_mul, mul_assoc]

theorem momentEval_sum {d : ℕ} {ι : Type*} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    momentEval M (∑ i ∈ s, f i) = ∑ i ∈ s, momentEval M (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, momentEval_add, ih]

/-- Symmetry of a moment tensor family `M` under index permutations up to order `N`. -/
def IsSymmetricMoments {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ) (N : ℕ) : Prop :=
  ∀ k ≤ N, ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin d), M k (idx ∘ σ) = M k idx

theorem IsSymmetricMoments_def {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ) (N : ℕ) :
    IsSymmetricMoments M N ↔
      ∀ k ≤ N, ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin d), M k (idx ∘ σ) = M k idx := by
  rw [IsSymmetricMoments.eq_1]

private lemma moment_eq_of_indexCount_eq {d k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : ∀ (σ : Equiv.Perm (Fin k₂)) (idx : Fin k₂ → Fin d), M k₂ (idx ∘ σ) = M k₂ idx)
    (idx₁ : Fin k₁ → Fin d) (idx₂ : Fin k₂ → Fin d)
    (hcnt : ∀ c : Fin d, indexCount c idx₁ = indexCount c idx₂) :
    M k₁ idx₁ = M k₂ idx₂ := by
  subst hk
  obtain ⟨σ, hσ⟩ := exists_perm_of_indexCount_eq idx₁ idx₂ hcnt
  rw [← hσ, hM σ idx₂]

theorem momentEval_prod_X {d m N : ℕ} (hm : m ≤ N)
    {M : (k : ℕ) → (Fin k → Fin d) → ℝ} (hM : IsSymmetricMoments M N)
    (idx : Fin m → Fin d) :
    momentEval M (∏ j : Fin m, MvPolynomial.X (idx j)) = M m idx := by
  have hprod : ∀ s : Finset (Fin m),
      (∏ j ∈ s, (MvPolynomial.X (idx j) : MvPolynomial (Fin d) ℝ)) =
        MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (idx j) 1) 1 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, ih, Finset.sum_cons, ← pow_one (MvPolynomial.X (idx a)),
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  let e : Fin d →₀ ℕ := ∑ j : Fin m, Finsupp.single (idx j) 1
  have hsum_apply : ∀ (s : Finset (Fin m)) (c : Fin d),
      (∑ j ∈ s, Finsupp.single (idx j) (1 : ℕ)) c =
        ∑ j ∈ s, if idx j = c then 1 else 0 := fun s c ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
  have he_cnt : ∀ c : Fin d, e c = indexCount c idx := fun c ↦ by
    rw [indexCount_def, Finset.card_filter]
    exact hsum_apply Finset.univ c
  have he_sum : ∑ c : Fin d, e c = m := by simp_rw [he_cnt, sum_indexCount]
  rw [hprod Finset.univ, momentEval_monomial, one_mul]
  exact moment_eq_of_indexCount_eq he_sum (hM m hm) (canonTuple e) idx
    fun c ↦ (indexCount_canonTuple e c).trans (he_cnt c)

/-- Hermite coefficient tensor extracted from moment tensors `M` (`_main.tex:2566-2606`). -/
def hermiteCoeffFromMoments {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (k : ℕ) (idx : Fin k → Fin d) (θref : ℝ) : ℝ :=
  momentEval M (hermitePolyTensor k idx θref)

theorem hermiteCoeffFromMoments_def {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (k : ℕ) (idx : Fin k → Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments M k idx θref = momentEval M (hermitePolyTensor k idx θref) :=
  hermiteCoeffFromMoments.eq_1 M k idx θref

theorem hermiteCoeffFromMoments_perm {d k : ℕ} (M : (n : ℕ) → (Fin n → Fin d) → ℝ)
    (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments M k (idx ∘ σ) θref = hermiteCoeffFromMoments M k idx θref := by
  rw [hermiteCoeffFromMoments_def, hermitePolyTensor_perm, hermiteCoeffFromMoments_def]

theorem hermiteCoeffFromMoments_zero {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (idx : Fin 0 → Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments M 0 idx θref = M 0 ![] := by
  rw [hermiteCoeffFromMoments_def, hermitePolyTensor_zero, ← MvPolynomial.C_1, momentEval_C,
    one_mul]

theorem hermiteCoeffFromMoments_one {d : ℕ} (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (α : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments M 1 ![α] θref = M 1 ![α] := by
  have h1 : IsSymmetricMoments M 1 := by
    intro k hk σ idx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · congr 1; funext i; exact i.elim0
    · rw [Subsingleton.elim σ 1]; rfl
  have hX : (MvPolynomial.X α : MvPolynomial (Fin d) ℝ) =
      ∏ j : Fin 1, MvPolynomial.X (![α] j) := by simp
  rw [hermiteCoeffFromMoments_def, hermitePolyTensor_one, hX]
  exact momentEval_prod_X le_rfl h1 ![α]

theorem hermiteCoeffFromMoments_two {d : ℕ} {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M 2) (α β : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments M 2 ![α, β] θref =
      M 2 ![α, β] - θref * hermiteCoeffFromMoments M 0 ![] θref * (if α = β then 1 else 0) := by
  have hX : (MvPolynomial.X α * MvPolynomial.X β : MvPolynomial (Fin d) ℝ) =
      ∏ j : Fin 2, MvPolynomial.X (![α, β] j) := by simp [Fin.prod_univ_two]
  rw [hermiteCoeffFromMoments_def, hermitePolyTensor_two, momentEval_sub, hX,
    momentEval_prod_X le_rfl hM ![α, β], momentEval_C_mul, momentEval_C,
    hermiteCoeffFromMoments_zero]
  ring

theorem hermiteCoeffFromMoments_three {d : ℕ} {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M 3) (α β γ : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments M 3 ![α, β, γ] θref =
      M 3 ![α, β, γ] -
        θref *
          (hermiteCoeffFromMoments M 1 ![α] θref * (if β = γ then 1 else 0) +
            hermiteCoeffFromMoments M 1 ![β] θref * (if α = γ then 1 else 0) +
            hermiteCoeffFromMoments M 1 ![γ] θref * (if α = β then 1 else 0)) := by
  have hX3 : (MvPolynomial.X α * MvPolynomial.X β * MvPolynomial.X γ : MvPolynomial (Fin d) ℝ) =
      ∏ j : Fin 3, MvPolynomial.X (![α, β, γ] j) := by
    simp [Fin.prod_univ_three, mul_assoc]
  have hX1 : ∀ δ : Fin d, (MvPolynomial.X δ : MvPolynomial (Fin d) ℝ) =
      ∏ j : Fin 1, MvPolynomial.X (![δ] j) := fun δ ↦ by simp
  rw [hermiteCoeffFromMoments_def, hermitePolyTensor_three, momentEval_sub, hX3,
    momentEval_prod_X le_rfl hM ![α, β, γ], momentEval_C_mul, momentEval_add, momentEval_add,
    mul_comm (MvPolynomial.X α), mul_comm (MvPolynomial.X β), mul_comm (MvPolynomial.X γ),
    momentEval_C_mul, momentEval_C_mul, momentEval_C_mul, hX1 α, hX1 β, hX1 γ,
    momentEval_prod_X (by omega) hM ![α], momentEval_prod_X (by omega) hM ![β],
    momentEval_prod_X (by omega) hM ![γ], hermiteCoeffFromMoments_one,
    hermiteCoeffFromMoments_one, hermiteCoeffFromMoments_one]
  ring

theorem hermiteCoeffFromMoments_four {d : ℕ} {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M 4) (α β γ δ : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments M 4 ![α, β, γ, δ] θref =
      M 4 ![α, β, γ, δ] -
        θref *
          (hermiteCoeffFromMoments M 2 ![α, β] θref * (if γ = δ then 1 else 0) +
            hermiteCoeffFromMoments M 2 ![α, γ] θref * (if β = δ then 1 else 0) +
            hermiteCoeffFromMoments M 2 ![α, δ] θref * (if β = γ then 1 else 0) +
            hermiteCoeffFromMoments M 2 ![β, γ] θref * (if α = δ then 1 else 0) +
            hermiteCoeffFromMoments M 2 ![β, δ] θref * (if α = γ then 1 else 0) +
            hermiteCoeffFromMoments M 2 ![γ, δ] θref * (if α = β then 1 else 0)) -
        θref ^ 2 * hermiteCoeffFromMoments M 0 ![] θref *
          ((if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
            (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
            (if α = δ then 1 else 0) * (if β = γ then 1 else 0)) := by
  have hM2 : IsSymmetricMoments M 2 := fun k hk ↦ hM k (by omega)
  have hX4 : (MvPolynomial.X α * MvPolynomial.X β * MvPolynomial.X γ * MvPolynomial.X δ :
      MvPolynomial (Fin d) ℝ) = ∏ j : Fin 4, MvPolynomial.X (![α, β, γ, δ] j) := by
    simp [Fin.prod_univ_four, mul_assoc]
  have hT : ∀ u v : Fin d, ∀ r : ℝ,
      momentEval M (MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.C r) = r * M 2 ![u, v] :=
    fun u v r ↦ by
      have hX2 : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin d) ℝ) =
          ∏ j : Fin 2, MvPolynomial.X (![u, v] j) := by simp [Fin.prod_univ_two]
      rw [mul_comm, momentEval_C_mul, hX2, momentEval_prod_X (by omega) hM ![u, v]]
  rw [hermiteCoeffFromMoments_def, hermitePolyTensor_four, momentEval_add, momentEval_sub, hX4,
    momentEval_prod_X le_rfl hM ![α, β, γ, δ], momentEval_C_mul, momentEval_C_mul]
  simp only [momentEval_add, hT, momentEval_C_mul, momentEval_C]
  simp only [hermiteCoeffFromMoments_two hM2, hermiteCoeffFromMoments_zero]
  ring

/-- Contracted third-order arbitrary-moment Hermite coefficient (`_main.tex:2594`). -/
theorem sum_hermiteCoeffFromMoments_three_contract {d : ℕ} {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M 3) (α : Fin d) (θref : ℝ) :
    ∑ β : Fin d, hermiteCoeffFromMoments M 3 ![α, β, β] θref =
      (∑ β : Fin d, M 3 ![α, β, β]) -
        θref * hermiteCoeffFromMoments M 1 ![α] θref * ((d : ℝ) + 2) := by
  simp_rw [hermiteCoeffFromMoments_three hM]
  simp only [↓reduceIte, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Contracted fourth-order arbitrary-moment Hermite coefficient (`_main.tex:2599-2605`). -/
theorem sum_hermiteCoeffFromMoments_four_contract {d : ℕ} {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M 4) (α β : Fin d) (θref : ℝ) :
    ∑ γ : Fin d, hermiteCoeffFromMoments M 4 ![α, β, γ, γ] θref =
      (∑ γ : Fin d, M 4 ![α, β, γ, γ]) -
        θref * (hermiteCoeffFromMoments M 2 ![α, β] θref * ((d : ℝ) + 4) +
          (∑ γ : Fin d, hermiteCoeffFromMoments M 2 ![γ, γ] θref) *
            (if α = β then 1 else 0)) -
        θref ^ 2 * hermiteCoeffFromMoments M 0 ![] θref *
          (if α = β then 1 else 0) * ((d : ℝ) + 2) := by
  have hsym : hermiteCoeffFromMoments M 2 ![β, α] θref =
      hermiteCoeffFromMoments M 2 ![α, β] θref := by
    have h : ![α, β] ∘ Equiv.swap 0 1 = ![β, α] := by funext i; fin_cases i <;> rfl
    rw [← h, hermiteCoeffFromMoments_perm]
  simp_rw [hermiteCoeffFromMoments_four hM]
  simp only [↓reduceIte, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsym]
  have ha2 : (∑ γ : Fin d, if α = β then hermiteCoeffFromMoments M 2 ![γ, γ] θref else 0) =
      if α = β then ∑ γ : Fin d, hermiteCoeffFromMoments M 2 ![γ, γ] θref else 0 := by
    by_cases h : α = β <;> simp [h]
  rw [ha2]
  by_cases h : α = β <;> simp only [h, ↓reduceIte, mul_zero, add_zero, sub_zero] <;> ring

end Papers.arxiv_2510_04197
