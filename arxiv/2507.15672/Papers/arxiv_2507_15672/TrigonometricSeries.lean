module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import PaperLib.Analysis.Fourier.TrigonometricPolynomial

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Real Trigonometric Series, Laurent Polynomials, and Real Bridges

Section 2.1 foundation of Starovoitov, Kruglikov, and Osnach (`arXiv:2507.15672`), covering
formal real trigonometric series, Hermitian complex Fourier coefficients, trigonometric Laurent
polynomials `ℂ[T;T⁻¹]`, formal and convergent convolution, and the equivalence with
`Real.TrigPoly`.

## Main declarations

* `TrigSeries`, `TrigSeries.term`, `TrigSeries.ConvergesTo`, `TrigSeries.fourierCoeff`:
  real trigonometric series `a_0 / 2 + ∑_{l=1}^∞ (a_l cos(lx) + b_l sin(lx))`, pointwise
  convergence, and complex Fourier coefficients.
* `IsHermitianCoeff`: Hermitian symmetry `c (-l) = conj (c l)` on `ℤ → ℂ`.
* `TrigDegLE`, `laurentPair`, `evalTrig`, `trigMulCoeff`, `laurentOfFun`: degree-bounded
  trigonometric Laurent polynomials, evaluation at `e^{ix}`, and formal convolution.
* `summable_fourierCoeff_exp_of_abs`, `hasSum_fourierCoeff_exp_of_convergesTo`,
  `hasSum_trigMulCoeff_of_convergesTo`: convergent doubly-infinite complex Fourier series and
  termwise Laurent polynomial multiplication.
* `toRealTrigPoly`, `realTrigPolyFourierCoeff`, `ofRealTrigPoly`, `eval_toRealTrigPoly`,
  `isHermitianCoeff_ofRealTrigPoly`, `evalTrig_ofRealTrigPoly`: bridges between Hermitian
  `ℂ[T;T⁻¹]` and `Real.TrigPoly`.
-/

public section

open scoped Polynomial LaurentPolynomial BigOperators ComplexConjugate

namespace Papers.arxiv_2507_15672

section TrigSeriesDefs

/-- A formal trigonometric series `a0/2 + ∑_{l=1}^∞ (a l * cos (l * x) + b l * sin (l * x))`. -/
@[ext]
structure TrigSeries where
  /-- Twice the constant term (`a_0` in `a_0 / 2`). -/
  a0 : ℝ
  /-- Cosine coefficients `a_l` (`l ≥ 1`). -/
  a : ℕ → ℝ
  /-- Sine coefficients `b_l` (`l ≥ 1`). -/
  b : ℕ → ℝ

namespace TrigSeries

/-- The `l`-th term of a trigonometric series `f` evaluated at `x : ℝ`. -/
noncomputable def term (f : TrigSeries) (x : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then f.a0 / 2 else f.a l * Real.cos ((l : ℝ) * x) + f.b l * Real.sin ((l : ℝ) * x)

/-- Definitional equation for `TrigSeries.term`. -/
theorem term_def (f : TrigSeries) (x : ℝ) (l : ℕ) :
    f.term x l = if l = 0 then f.a0 / 2
      else f.a l * Real.cos ((l : ℝ) * x) + f.b l * Real.sin ((l : ℝ) * x) := by rfl

@[simp] theorem term_zero (f : TrigSeries) (x : ℝ) : f.term x 0 = f.a0 / 2 := by simp [term]

@[simp] theorem term_succ (f : TrigSeries) (x : ℝ) (l : ℕ) :
    f.term x (l + 1) = f.a (l + 1) * Real.cos (((l + 1 : ℕ) : ℝ) * x) +
      f.b (l + 1) * Real.sin (((l + 1 : ℕ) : ℝ) * x) := by simp [term]

/-- Pointwise convergence of the trigonometric series `f` to `fn : ℝ → ℝ`. -/
def ConvergesTo (f : TrigSeries) (fn : ℝ → ℝ) : Prop := ∀ x : ℝ, HasSum (f.term x) (fn x)

/-- Definitional equation for `TrigSeries.ConvergesTo`. -/
theorem convergesTo_def (f : TrigSeries) (fn : ℝ → ℝ) :
    f.ConvergesTo fn = ∀ x : ℝ, HasSum (f.term x) (fn x) := by rfl

@[simp] theorem convergesTo_iff (f : TrigSeries) (fn : ℝ → ℝ) :
    f.ConvergesTo fn ↔ ∀ x : ℝ, HasSum (f.term x) (fn x) := by rfl

/-- Complex Fourier coefficient `c_l` associated with `f : TrigSeries`. -/
noncomputable def fourierCoeff (f : TrigSeries) (l : ℤ) : ℂ :=
  if l = 0 then (f.a0 : ℂ) / 2
  else if 0 < l then ((f.a l.toNat : ℂ) - Complex.I * (f.b l.toNat : ℂ)) / 2
  else ((f.a l.natAbs : ℂ) + Complex.I * (f.b l.natAbs : ℂ)) / 2

/-- Definitional equation for `TrigSeries.fourierCoeff`. -/
theorem fourierCoeff_def (f : TrigSeries) (l : ℤ) :
    f.fourierCoeff l =
      if l = 0 then (f.a0 : ℂ) / 2
      else if 0 < l then ((f.a l.toNat : ℂ) - Complex.I * (f.b l.toNat : ℂ)) / 2
      else ((f.a l.natAbs : ℂ) + Complex.I * (f.b l.natAbs : ℂ)) / 2 := by rfl

@[simp] theorem fourierCoeff_zero (f : TrigSeries) : f.fourierCoeff 0 = (f.a0 : ℂ) / 2 := by
  simp [fourierCoeff]

@[simp] theorem fourierCoeff_ofNat_pos (f : TrigSeries) {l : ℕ} (hl : 0 < l) :
    f.fourierCoeff (l : ℤ) = ((f.a l : ℂ) - Complex.I * (f.b l : ℂ)) / 2 := by
  have hne : l ≠ 0 := hl.ne'
  simp [fourierCoeff_def, hne, hl]

/-- Complex Fourier coefficient of `f` at negative index `-(l : ℤ)` for `0 < l`. -/
theorem fourierCoeff_neg_ofNat_pos (f : TrigSeries) {l : ℕ} (hl : 0 < l) :
    f.fourierCoeff (-(l : ℤ)) = ((f.a l : ℂ) + Complex.I * (f.b l : ℂ)) / 2 := by
  have hne : -(l : ℤ) ≠ 0 := by omega
  simp [fourierCoeff_def, hne]

@[simp] theorem fourierCoeff_neg (f : TrigSeries) (l : ℤ) :
    f.fourierCoeff (-l) = starRingEnd ℂ (f.fourierCoeff l) := by
  rcases Int.lt_trichotomy l 0 with hl | rfl | hl
  · have hm : 0 < l.natAbs := Int.natAbs_pos.mpr hl.ne
    rw [show l = -(l.natAbs : ℤ) by omega, neg_neg,
      fourierCoeff_ofNat_pos f hm, fourierCoeff_neg_ofNat_pos f hm]
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  · simp [map_div₀, Complex.conj_ofReal, map_ofNat]
  · have hm : 0 < l.toNat := by omega
    rw [show l = (l.toNat : ℤ) by omega,
      fourierCoeff_neg_ofNat_pos f hm, fourierCoeff_ofNat_pos f hm]
    simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring

end TrigSeries

/-- Hermitian symmetry predicate `c (-l) = conj (c l)` on `ℤ → ℂ`. -/
def IsHermitianCoeff (c : ℤ → ℂ) : Prop := ∀ l : ℤ, c (-l) = starRingEnd ℂ (c l)

/-- Definitional equation for `IsHermitianCoeff`. -/
theorem isHermitianCoeff_def (c : ℤ → ℂ) :
    IsHermitianCoeff c = ∀ l : ℤ, c (-l) = starRingEnd ℂ (c l) := by rfl

@[simp] theorem isHermitianCoeff_iff (c : ℤ → ℂ) :
    IsHermitianCoeff c ↔ ∀ l : ℤ, c (-l) = starRingEnd ℂ (c l) := by rfl

/-- Complex Fourier coefficients of any `TrigSeries` satisfy `IsHermitianCoeff`. -/
theorem TrigSeries.isHermitianCoeff_fourierCoeff (f : TrigSeries) :
    IsHermitianCoeff f.fourierCoeff := fun l ↦ f.fourierCoeff_neg l

private lemma hermitian_pair_eq (u : ℂ) (θ : ℝ) :
    u * Complex.exp ((θ : ℂ) * Complex.I) +
      starRingEnd ℂ u * Complex.exp (-(θ : ℂ) * Complex.I) =
      ((2 * u.re * Real.cos θ - 2 * u.im * Real.sin θ : ℝ) : ℂ) := by
  have hexp1 : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp1, hexp2]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Positive-index term identity expressing `f.term x l` via `f.fourierCoeff (±l)`. -/
theorem TrigSeries.term_eq_fourierCoeff (f : TrigSeries) (x : ℝ) {l : ℕ} (hl : 0 < l) :
    (f.term x l : ℂ) =
      f.fourierCoeff (l : ℤ) * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I) +
        f.fourierCoeff (-(l : ℤ)) * Complex.exp (-(l : ℂ) * (x : ℂ) * Complex.I) := by
  rw [TrigSeries.term_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hl.ne'), f.fourierCoeff_neg,
    show (l : ℂ) * (x : ℂ) * Complex.I = (((l : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(l : ℂ) * (x : ℂ) * Complex.I = -((((l : ℝ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    ← neg_mul, hermitian_pair_eq, f.fourierCoeff_ofNat_pos hl]
  have hre : ((((f.a l : ℂ) - Complex.I * (f.b l : ℂ)) / 2)).re = f.a l / 2 := by
    simp [Complex.mul_re]
  have him : ((((f.a l : ℂ) - Complex.I * (f.b l : ℂ)) / 2)).im = -f.b l / 2 := by
    simp [Complex.mul_im]
  rw [hre, him]; push_cast; ring

end TrigSeriesDefs

section LaurentAndConvolution

/-- Trigonometric degree bound `TrigDegLE Q m`: `Q.coeff p = 0` for `|p| > m`. -/
def TrigDegLE (Q : ℂ[T;T⁻¹]) (m : ℕ) : Prop := ∀ p : ℤ, (m : ℤ) < |p| → Q.coeff p = 0

/-- Definitional equation for `TrigDegLE`. -/
theorem trigDegLE_def (Q : ℂ[T;T⁻¹]) (m : ℕ) :
    TrigDegLE Q m = ∀ p : ℤ, (m : ℤ) < |p| → Q.coeff p = 0 := by rfl

@[simp] theorem trigDegLE_iff (Q : ℂ[T;T⁻¹]) (m : ℕ) :
    TrigDegLE Q m ↔ ∀ p : ℤ, (m : ℤ) < |p| → Q.coeff p = 0 := by rfl

/-- The zero Laurent polynomial satisfies `TrigDegLE 0 m`. -/
theorem trigDegLE_zero (m : ℕ) : TrigDegLE (0 : ℂ[T;T⁻¹]) m := fun _ _ ↦ rfl

/-- Any constant Laurent polynomial satisfies `TrigDegLE _ m`. -/
theorem trigDegLE_C (a : ℂ) (m : ℕ) : TrigDegLE (LaurentPolynomial.C a) m := fun p hp ↦ by
  have hp0 : p ≠ 0 := fun h ↦ by subst h; simp at hp; omega
  simp [hp0]

/-- `T^p` satisfies `TrigDegLE _ m` whenever `|p| ≤ m`. -/
theorem trigDegLE_T (p : ℤ) {m : ℕ} (hp : |p| ≤ m) :
    TrigDegLE (LaurentPolynomial.T p : ℂ[T;T⁻¹]) m := fun q hq ↦ by
  have hne : p ≠ q := fun h ↦ by subst h; omega
  simp [hne]

/-- `TrigDegLE` is closed under addition. -/
theorem trigDegLE_add {P Q : ℂ[T;T⁻¹]} {m : ℕ} (hP : TrigDegLE P m) (hQ : TrigDegLE Q m) :
    TrigDegLE (P + Q) m := fun p hp ↦ by simp [hP p hp, hQ p hp]

/-- `TrigDegLE` is preserved by scalar multiplication via `LaurentPolynomial.C μ`. -/
theorem trigDegLE_C_mul (μ : ℂ) {Q : ℂ[T;T⁻¹]} {m : ℕ} (hQ : TrigDegLE Q m) :
    TrigDegLE (LaurentPolynomial.C μ * Q) m := fun p hp ↦ by
  rw [LaurentPolynomial.coeff_C_mul, hQ p hp, mul_zero]

/-- Two `TrigDegLE _ m` Laurent polynomials agreeing on `|p| ≤ m` are equal. -/
theorem eq_of_trigDegLE_of_coeff_eq {P Q : ℂ[T;T⁻¹]} {m : ℕ}
    (hP : TrigDegLE P m) (hQ : TrigDegLE Q m) (h : ∀ p : ℤ, |p| ≤ m → P.coeff p = Q.coeff p) :
    P = Q := by
  ext p
  by_cases hp : |p| ≤ m
  · exact h p hp
  · rw [hP p (not_le.mp hp), hQ p (not_le.mp hp)]

/-- Support of `Q` satisfying `TrigDegLE Q m` is contained in `Finset.Icc (-m) m`. -/
theorem support_subset_Icc_of_trigDegLE {Q : ℂ[T;T⁻¹]} {m : ℕ} (hdeg : TrigDegLE Q m) :
    Q.coeff.support ⊆ Finset.Icc (-(m : ℤ)) m := by
  intro p hp
  rw [Finset.mem_Icc]
  by_contra hnot
  apply Finsupp.mem_support_iff.mp hp
  refine hdeg p ?_
  rw [lt_abs]; rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2 <;> [exact Or.inr (by omega); exact Or.inl h2]

/-- Bilinear pairing `∑ p ∈ Q.coeff.support, Q.coeff p * g p` of `Q : ℂ[T;T⁻¹]` with `g : ℤ → ℂ`. -/
noncomputable def laurentPair (Q : ℂ[T;T⁻¹]) (g : ℤ → ℂ) : ℂ :=
  ∑ p ∈ Q.coeff.support, Q.coeff p * g p

/-- Definitional equation for `laurentPair`. -/
theorem laurentPair_def (Q : ℂ[T;T⁻¹]) (g : ℤ → ℂ) :
    laurentPair Q g = ∑ p ∈ Q.coeff.support, Q.coeff p * g p := by rfl

/-- `laurentPair Q g` computed over any finite superset `s ⊇ Q.coeff.support`. -/
theorem laurentPair_eq_sum_of_subset {Q : ℂ[T;T⁻¹]} {s : Finset ℤ}
    (hs : Q.coeff.support ⊆ s) (g : ℤ → ℂ) :
    laurentPair Q g = ∑ p ∈ s, Q.coeff p * g p :=
  Finset.sum_subset hs fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, zero_mul]

@[simp] theorem laurentPair_zero (g : ℤ → ℂ) : laurentPair (0 : ℂ[T;T⁻¹]) g = 0 := by
  simp [laurentPair]

@[simp] theorem laurentPair_add (P Q : ℂ[T;T⁻¹]) (g : ℤ → ℂ) :
    laurentPair (P + Q) g = laurentPair P g + laurentPair Q g := by
  have hsub : (P + Q).coeff.support ⊆ P.coeff.support ∪ Q.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [laurentPair_eq_sum_of_subset hsub,
    laurentPair_eq_sum_of_subset (Finset.subset_union_left (s₂ := Q.coeff.support)),
    laurentPair_eq_sum_of_subset (Finset.subset_union_right (s₁ := P.coeff.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [add_mul]

@[simp] theorem laurentPair_C_mul (μ : ℂ) (Q : ℂ[T;T⁻¹]) (g : ℤ → ℂ) :
    laurentPair (LaurentPolynomial.C μ * Q) g = μ * laurentPair Q g := by
  have hsub : (LaurentPolynomial.C μ * Q).coeff.support ⊆ Q.coeff.support := by
    intro p hp; rw [Finsupp.mem_support_iff] at hp ⊢
    intro h0; exact hp (by rw [LaurentPolynomial.coeff_C_mul, h0, mul_zero])
  rw [laurentPair_eq_sum_of_subset hsub, laurentPair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [LaurentPolynomial.coeff_C_mul, mul_assoc]

/-- Pairing with a monomial `C a * T p`. -/
theorem laurentPair_C_mul_T (a : ℂ) (p : ℤ) (g : ℤ → ℂ) :
    laurentPair (LaurentPolynomial.C a * LaurentPolynomial.T p) g = a * g p := by
  rw [laurentPair_eq_sum_of_subset (LaurentPolynomial.support_C_mul_T a p), Finset.sum_singleton]
  simp [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]

@[simp] theorem laurentPair_T (p : ℤ) (g : ℤ → ℂ) :
    laurentPair (LaurentPolynomial.T p : ℂ[T;T⁻¹]) g = g p := by
  simpa using laurentPair_C_mul_T 1 p g

@[simp] theorem laurentPair_C (a : ℂ) (g : ℤ → ℂ) :
    laurentPair (LaurentPolynomial.C a) g = a * g 0 := by
  simpa using laurentPair_C_mul_T a 0 g

@[simp] theorem laurentPair_one (g : ℤ → ℂ) : laurentPair (1 : ℂ[T;T⁻¹]) g = g 0 := by
  simpa using laurentPair_C 1 g

/-- Evaluation of `Q : ℂ[T;T⁻¹]` at `x : ℝ` via `T ↦ exp (i x)`. -/
noncomputable def evalTrig (Q : ℂ[T;T⁻¹]) (x : ℝ) : ℂ :=
  laurentPair Q fun p ↦ Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I)

/-- Definitional equation for `evalTrig`. -/
theorem evalTrig_def (Q : ℂ[T;T⁻¹]) (x : ℝ) :
    evalTrig Q x =
      ∑ p ∈ Q.coeff.support, Q.coeff p * Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) := by rfl

/-- Symmetric `Icc (-m) m` sum formula for `evalTrig Q x` when `TrigDegLE Q m`. -/
theorem evalTrig_eq_sum_Icc {Q : ℂ[T;T⁻¹]} {m : ℕ} (hdeg : TrigDegLE Q m) (x : ℝ) :
    evalTrig Q x = ∑ p ∈ Finset.Icc (-(m : ℤ)) m,
      Q.coeff p * Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) :=
  laurentPair_eq_sum_of_subset (support_subset_Icc_of_trigDegLE hdeg) _

@[simp] theorem evalTrig_zero (x : ℝ) : evalTrig (0 : ℂ[T;T⁻¹]) x = 0 := by
  simp [evalTrig]

/-- Evaluation of a monomial `C a * T p` under `evalTrig`. -/
theorem evalTrig_C_mul_T (a : ℂ) (p : ℤ) (x : ℝ) :
    evalTrig (LaurentPolynomial.C a * LaurentPolynomial.T p) x =
      a * Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) := laurentPair_C_mul_T a p _

@[simp] theorem evalTrig_C (a : ℂ) (x : ℝ) : evalTrig (LaurentPolynomial.C a) x = a := by
  simpa using evalTrig_C_mul_T a 0 x

@[simp] theorem evalTrig_one (x : ℝ) : evalTrig (1 : ℂ[T;T⁻¹]) x = 1 := by
  simpa using evalTrig_C 1 x

@[simp] theorem evalTrig_T (p : ℤ) (x : ℝ) :
    evalTrig (LaurentPolynomial.T p : ℂ[T;T⁻¹]) x =
      Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) := by
  simpa using evalTrig_C_mul_T 1 p x

@[simp] theorem evalTrig_add (P Q : ℂ[T;T⁻¹]) (x : ℝ) :
    evalTrig (P + Q) x = evalTrig P x + evalTrig Q x := laurentPair_add P Q _

@[simp] theorem evalTrig_neg (Q : ℂ[T;T⁻¹]) (x : ℝ) : evalTrig (-Q) x = -evalTrig Q x := by
  apply eq_neg_of_add_eq_zero_left; rw [← evalTrig_add, neg_add_cancel, evalTrig_zero]

@[simp] theorem evalTrig_sub (P Q : ℂ[T;T⁻¹]) (x : ℝ) :
    evalTrig (P - Q) x = evalTrig P x - evalTrig Q x := by
  rw [sub_eq_add_neg, evalTrig_add, evalTrig_neg, ← sub_eq_add_neg]

@[simp] theorem evalTrig_smul (μ : ℂ) (Q : ℂ[T;T⁻¹]) (x : ℝ) :
    evalTrig (μ • Q) x = μ * evalTrig Q x := by
  rw [LaurentPolynomial.smul_eq_C_mul]; exact laurentPair_C_mul μ Q _

@[simp] theorem evalTrig_mul (P Q : ℂ[T;T⁻¹]) (x : ℝ) :
    evalTrig (P * Q) x = evalTrig P x * evalTrig Q x := by
  induction P using LaurentPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [add_mul, evalTrig_add, h₁, h₂]
  | C_mul_T p a =>
    induction Q using LaurentPolynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ => simp only [mul_add, evalTrig_add, h₁, h₂]
    | C_mul_T q b =>
      have hmul : (LaurentPolynomial.C a * LaurentPolynomial.T p) *
          (LaurentPolynomial.C b * LaurentPolynomial.T q) =
          LaurentPolynomial.C (a * b) * LaurentPolynomial.T (p + q) := by
        rw [mul_assoc, mul_left_comm (LaurentPolynomial.T p), ← LaurentPolynomial.T_add,
          ← mul_assoc, ← map_mul]
      rw [hmul, evalTrig_C_mul_T, evalTrig_C_mul_T, evalTrig_C_mul_T,
        show ((p + q : ℤ) : ℂ) * (x : ℂ) * Complex.I =
          (p : ℂ) * (x : ℂ) * Complex.I + (q : ℂ) * (x : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add]
      ring

/-- Formal Laurent convolution coefficient `(Q * f)_l = ∑ p, Q.coeff p * c (l - p)`. -/
noncomputable def trigMulCoeff (Q : ℂ[T;T⁻¹]) (c : ℤ → ℂ) (l : ℤ) : ℂ :=
  laurentPair Q fun p ↦ c (l - p)

/-- Definitional equation for `trigMulCoeff`. -/
theorem trigMulCoeff_def (Q : ℂ[T;T⁻¹]) (c : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff Q c l = ∑ p ∈ Q.coeff.support, Q.coeff p * c (l - p) := by rfl

/-- Symmetric `Icc (-m) m` sum formula for `trigMulCoeff Q c l` when `TrigDegLE Q m`. -/
theorem trigMulCoeff_eq_sum_Icc {Q : ℂ[T;T⁻¹]} {m : ℕ} (hdeg : TrigDegLE Q m) (c : ℤ → ℂ)
    (l : ℤ) :
    trigMulCoeff Q c l = ∑ p ∈ Finset.Icc (-(m : ℤ)) m, Q.coeff p * c (l - p) :=
  laurentPair_eq_sum_of_subset (support_subset_Icc_of_trigDegLE hdeg) _

@[simp] theorem trigMulCoeff_zero (c : ℤ → ℂ) (l : ℤ) : trigMulCoeff (0 : ℂ[T;T⁻¹]) c l = 0 := by
  simp [trigMulCoeff]

@[simp] theorem trigMulCoeff_add (P Q : ℂ[T;T⁻¹]) (c : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff (P + Q) c l = trigMulCoeff P c l + trigMulCoeff Q c l := laurentPair_add P Q _

@[simp] theorem trigMulCoeff_C_mul (μ : ℂ) (Q : ℂ[T;T⁻¹]) (c : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff (LaurentPolynomial.C μ * Q) c l = μ * trigMulCoeff Q c l := laurentPair_C_mul μ Q _

/-- Convolution of a monomial `C a * T p` with `c`. -/
theorem trigMulCoeff_C_mul_T (a : ℂ) (p : ℤ) (c : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff (LaurentPolynomial.C a * LaurentPolynomial.T p) c l = a * c (l - p) :=
  laurentPair_C_mul_T a p _

@[simp] theorem trigMulCoeff_T (p : ℤ) (c : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff (LaurentPolynomial.T p : ℂ[T;T⁻¹]) c l = c (l - p) := by
  simpa using trigMulCoeff_C_mul_T 1 p c l

@[simp] theorem trigMulCoeff_C (a : ℂ) (c : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff (LaurentPolynomial.C a) c l = a * c l := by
  simpa using trigMulCoeff_C_mul_T a 0 c l

@[simp] theorem trigMulCoeff_one (c : ℤ → ℂ) (l : ℤ) :
    trigMulCoeff (1 : ℂ[T;T⁻¹]) c l = c l := by
  simpa using trigMulCoeff_C 1 c l

/-- For two Laurent polynomials `P` and `Q`, `trigMulCoeff Q P.coeff` equals `(Q * P).coeff`. -/
theorem trigMulCoeff_laurent (P Q : ℂ[T;T⁻¹]) (l : ℤ) :
    trigMulCoeff Q P.coeff l = (Q * P).coeff l := by
  induction Q using LaurentPolynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ => simp only [trigMulCoeff_add, add_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply, h₁, h₂]
  | C_mul_T p a =>
    rw [trigMulCoeff_C_mul_T, mul_assoc, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.coeff_T_mul]

/-- If `c` has convergent complex Fourier sum `z` at `x`, then `trigMulCoeff Q c` sums to
`evalTrig Q x * z`. -/
theorem hasSum_trigMulCoeff_exp (Q : ℂ[T;T⁻¹]) (c : ℤ → ℂ) (x : ℝ) (z : ℂ)
    (hz : HasSum (fun l : ℤ ↦ c l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)) z) :
    HasSum (fun l : ℤ ↦ trigMulCoeff Q c l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
      (evalTrig Q x * z) := by
  induction Q using LaurentPolynomial.induction_on' with
  | add P R hP hR =>
    simp only [trigMulCoeff_add, evalTrig_add, add_mul]; exact hP.add hR
  | C_mul_T p a =>
    simp only [trigMulCoeff_C_mul_T, evalTrig_C_mul_T]
    have hshift : HasSum (fun l : ℤ ↦
        (a * Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I)) *
          (c (l - p) * Complex.exp (((l - p : ℤ) : ℂ) * (x : ℂ) * Complex.I)))
        (a * Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) * z) :=
      (Equiv.subRight p).hasSum_iff.mpr (hz.mul_left _)
    refine hshift.congr_fun fun l ↦ ?_
    have hexp : Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) *
        Complex.exp (((l - p : ℤ) : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc a * c (l - p) * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)
        = a * c (l - p) * (Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp (((l - p : ℤ) : ℂ) * (x : ℂ) * Complex.I)) := by rw [hexp]
      _ = a * Complex.exp ((p : ℂ) * (x : ℂ) * Complex.I) *
            (c (l - p) * Complex.exp (((l - p : ℤ) : ℂ) * (x : ℂ) * Complex.I)) := by ring

private lemma norm_exp_int_mul_I (l : ℤ) (x : ℝ) :
    ‖Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
  rw [show (l : ℂ) * (x : ℂ) * Complex.I = (((l : ℝ) * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Absolute summability of `|a_l| + |b_l|` implies `Summable` for the complex Fourier series of
`f` at every `x : ℝ`. -/
theorem summable_fourierCoeff_exp_of_abs (f : TrigSeries)
    (habs : Summable (fun l : ℕ ↦ |f.a l| + |f.b l|)) (x : ℝ) :
    Summable (fun l : ℤ ↦
      f.fourierCoeff l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)) := by
  let g : ℕ → ℝ := fun l ↦ if l = 0 then |f.a0| / 2 else |f.a l| + |f.b l|
  have hg : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr habs).congr fun l ↦ by simp [g]
  have hpos : Summable (fun l : ℕ ↦
      f.fourierCoeff (l : ℤ) * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)) := by
    refine Summable.of_norm_bounded hg fun l ↦ ?_
    have hexp : ‖Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      simpa using norm_exp_int_mul_I (l : ℤ) x
    rw [norm_mul, hexp, mul_one]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [Int.ofNat_zero, f.fourierCoeff_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat]; simp [g]
    · rw [f.fourierCoeff_ofNat_pos hl, norm_div, Complex.norm_ofNat]
      simp only [g, hl.ne', ↓reduceIte]
      calc ‖(f.a l : ℂ) - Complex.I * (f.b l : ℂ)‖ / 2
          ≤ (‖(f.a l : ℂ)‖ + ‖Complex.I * (f.b l : ℂ)‖) / 2 := by gcongr; exact norm_sub_le _ _
        _ = (|f.a l| + |f.b l|) / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |f.a l| + |f.b l| := by linarith [abs_nonneg (f.a l), abs_nonneg (f.b l)]
  have hneg : Summable (fun l : ℕ ↦
      f.fourierCoeff (-(l : ℤ)) * Complex.exp (-(l : ℂ) * (x : ℂ) * Complex.I)) := by
    refine (hpos.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).congr fun l ↦ ?_
    change starRingEnd ℂ (f.fourierCoeff (l : ℤ) * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I)) =
      f.fourierCoeff (-(l : ℤ)) * Complex.exp (-(l : ℂ) * (x : ℂ) * Complex.I)
    rw [map_mul, ← Complex.exp_conj, ← f.fourierCoeff_neg]
    congr 2; simp [Complex.conj_ofReal]
  rw [summable_int_iff_summable_nat_and_neg]; exact ⟨hpos, by simpa using hneg⟩

private lemma sum_Icc_symm_eq (m : ℕ) (g : ℤ → ℂ) :
    ∑ p ∈ Finset.Icc (-(m : ℤ)) m, g p =
      g 0 + ∑ l ∈ Finset.Icc 1 m, (g (l : ℤ) + g (-(l : ℤ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ))
          (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ))
        (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm3 : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [h1, Finset.sum_insert hm1, Finset.sum_insert hm2, ih, h2, Finset.sum_insert hm3]; ring

/-- If `f` converges pointwise to `fn` and `|a_l| + |b_l|` is summable, then the doubly-infinite
complex Fourier series of `f` sums to `(fn x : ℂ)` at every `x : ℝ`. -/
theorem hasSum_fourierCoeff_exp_of_convergesTo (f : TrigSeries) {fn : ℝ → ℝ}
    (hconv : f.ConvergesTo fn) (habs : Summable (fun l : ℕ ↦ |f.a l| + |f.b l|)) (x : ℝ) :
    HasSum (fun l : ℤ ↦ f.fourierCoeff l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
      (fn x : ℂ) := by
  have hsum := summable_fourierCoeff_exp_of_abs f habs x
  have hIcc_tend : Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro s
    exact ⟨s.sup Int.natAbs, fun N hN a ha ↦
      Finset.mem_Icc.mpr (by have := Finset.le_sup (f := Int.natAbs) ha; omega)⟩
  have htend := hsum.hasSum.comp hIcc_tend
  have heq : ∀ N : ℕ, (∑ l ∈ Finset.range (N + 1), (f.term x l : ℂ)) =
      ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
        f.fourierCoeff l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I) := by
    intro N
    rw [sum_Icc_symm_eq, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N),
      show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from rfl]
    simp only [TrigSeries.term_zero, Complex.ofReal_div, Complex.ofReal_ofNat,
      f.fourierCoeff_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    simpa [Int.cast_neg, neg_mul] using f.term_eq_fourierCoeff x hl.1
  have htend2 : Filter.Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
      f.fourierCoeff l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
      Filter.atTop (nhds (fn x : ℂ)) := by
    have htC := Complex.continuous_ofReal.continuousAt.tendsto.comp (hconv x).tendsto_sum_nat
    exact ((Filter.tendsto_add_atTop_iff_nat 1).mpr (by
      simpa only [Function.comp_def, Complex.ofReal_sum] using htC)).congr heq
  exact (tendsto_nhds_unique htend htend2) ▸ hsum.hasSum

/-- Under pointwise convergence and absolute summability of `f`, the Fourier series of
`evalTrig Q x * fn x` is given by `trigMulCoeff Q f.fourierCoeff`. -/
theorem hasSum_trigMulCoeff_of_convergesTo (Q : ℂ[T;T⁻¹]) (f : TrigSeries) {fn : ℝ → ℝ}
    (hconv : f.ConvergesTo fn) (habs : Summable (fun l : ℕ ↦ |f.a l| + |f.b l|)) (x : ℝ) :
    HasSum (fun l : ℤ ↦
        trigMulCoeff Q f.fourierCoeff l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
      (evalTrig Q x * (fn x : ℂ)) :=
  hasSum_trigMulCoeff_exp Q f.fourierCoeff x (fn x : ℂ)
    (hasSum_fourierCoeff_exp_of_convergesTo f hconv habs x)

private lemma coeff_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ℂ[T;T⁻¹]) (p : ℤ) :
    (∑ i ∈ s, g i).coeff p = ∑ i ∈ s, (g i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Construct the symmetric Laurent polynomial `∑ p ∈ Icc (-m) m, v p * T^p` of degree `≤ m`. -/
noncomputable def laurentOfFun (m : ℕ) (v : ℤ → ℂ) : ℂ[T;T⁻¹] :=
  ∑ p ∈ Finset.Icc (-(m : ℤ)) m, LaurentPolynomial.C (v p) * LaurentPolynomial.T p

/-- Definitional equation for `laurentOfFun`. -/
theorem laurentOfFun_def (m : ℕ) (v : ℤ → ℂ) :
    laurentOfFun m v =
      ∑ p ∈ Finset.Icc (-(m : ℤ)) m, LaurentPolynomial.C (v p) * LaurentPolynomial.T p := by rfl

/-- `laurentOfFun m v` always satisfies `TrigDegLE _ m`. -/
theorem trigDegLE_laurentOfFun (m : ℕ) (v : ℤ → ℂ) : TrigDegLE (laurentOfFun m v) m := by
  intro p hp
  rw [laurentOfFun, coeff_sum_apply]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  rw [Finset.mem_Icc] at hq
  have hp' := lt_abs.mp hp
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
    ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]

@[simp] theorem coeff_laurentOfFun (m : ℕ) (v : ℤ → ℂ) {p : ℤ} (hp : |p| ≤ (m : ℤ)) :
    (laurentOfFun m v).coeff p = v p := by
  rw [laurentOfFun, coeff_sum_apply, Finset.sum_eq_single p]
  · simp [LaurentPolynomial.coeff_C_mul]
  · intro q _ hne
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; exact abs_le.mp hp

end LaurentAndConvolution

section RealTrigPolyBridge

/-- Real trigonometric polynomial `Real.TrigPoly m` extracted from a Hermitian Laurent polynomial
`Q : ℂ[T;T⁻¹]` of degree `≤ m`. -/
noncomputable def toRealTrigPoly (Q : ℂ[T;T⁻¹]) (m : ℕ) : Real.TrigPoly m where
  cosCoeff l := if l.1 = 0 then (Q.coeff 0).re else 2 * (Q.coeff (l.1 : ℤ)).re
  sinCoeff l := if l.1 = 0 then 0 else -2 * (Q.coeff (l.1 : ℤ)).im

/-- Definitional equation for `toRealTrigPoly`. -/
theorem toRealTrigPoly_def (Q : ℂ[T;T⁻¹]) (m : ℕ) :
    toRealTrigPoly Q m =
      { cosCoeff := fun l ↦ if l.1 = 0 then (Q.coeff 0).re else 2 * (Q.coeff (l.1 : ℤ)).re
        sinCoeff := fun l ↦ if l.1 = 0 then 0 else -2 * (Q.coeff (l.1 : ℤ)).im } := by rfl

@[simp] theorem toRealTrigPoly_cosCoeff (Q : ℂ[T;T⁻¹]) (m : ℕ) (l : Fin (m + 1)) :
    (toRealTrigPoly Q m).cosCoeff l =
      if l.1 = 0 then (Q.coeff 0).re else 2 * (Q.coeff (l.1 : ℤ)).re := by rfl

@[simp] theorem toRealTrigPoly_sinCoeff (Q : ℂ[T;T⁻¹]) (m : ℕ) (l : Fin (m + 1)) :
    (toRealTrigPoly Q m).sinCoeff l =
      if l.1 = 0 then 0 else -2 * (Q.coeff (l.1 : ℤ)).im := by rfl

/-- Complex Fourier coefficient sequence of `T : Real.TrigPoly m`. -/
noncomputable def realTrigPolyFourierCoeff {m : ℕ} (T : Real.TrigPoly m) (p : ℤ) : ℂ :=
  if p = 0 then (T.cosCoeff 0 : ℂ)
  else if 0 < p then
    if h : p.toNat ≤ m then
      ((T.cosCoeff ⟨p.toNat, by omega⟩ : ℂ) -
        Complex.I * (T.sinCoeff ⟨p.toNat, by omega⟩ : ℂ)) / 2
    else 0
  else
    if h : p.natAbs ≤ m then
      ((T.cosCoeff ⟨p.natAbs, by omega⟩ : ℂ) +
        Complex.I * (T.sinCoeff ⟨p.natAbs, by omega⟩ : ℂ)) / 2
    else 0

/-- Definitional equation for `realTrigPolyFourierCoeff`. -/
theorem realTrigPolyFourierCoeff_def {m : ℕ} (T : Real.TrigPoly m) (p : ℤ) :
    realTrigPolyFourierCoeff T p =
      if p = 0 then (T.cosCoeff 0 : ℂ)
      else if 0 < p then
        if h : p.toNat ≤ m then
          ((T.cosCoeff ⟨p.toNat, by omega⟩ : ℂ) -
            Complex.I * (T.sinCoeff ⟨p.toNat, by omega⟩ : ℂ)) / 2
        else 0
      else
        if h : p.natAbs ≤ m then
          ((T.cosCoeff ⟨p.natAbs, by omega⟩ : ℂ) +
            Complex.I * (T.sinCoeff ⟨p.natAbs, by omega⟩ : ℂ)) / 2
        else 0 := by rfl

/-- Complex Laurent polynomial `ℂ[T;T⁻¹]` associated with `T : Real.TrigPoly m`. -/
noncomputable def ofRealTrigPoly {m : ℕ} (T : Real.TrigPoly m) : ℂ[T;T⁻¹] :=
  laurentOfFun m (realTrigPolyFourierCoeff T)

/-- Definitional equation for `ofRealTrigPoly`. -/
theorem ofRealTrigPoly_def {m : ℕ} (T : Real.TrigPoly m) :
    ofRealTrigPoly T = laurentOfFun m (realTrigPolyFourierCoeff T) := by rfl

/-- Evaluation of `toRealTrigPoly Q m` agrees with `evalTrig Q` when `Q` is Hermitian of degree
`≤ m`. -/
theorem eval_toRealTrigPoly (Q : ℂ[T;T⁻¹]) {m : ℕ} (hdeg : TrigDegLE Q m)
    (hherm : IsHermitianCoeff Q.coeff) (x : ℝ) :
    ((toRealTrigPoly Q m).eval x : ℂ) = evalTrig Q x := by
  rw [Real.TrigPoly.eval_def, evalTrig_eq_sum_Icc hdeg x, sum_Icc_symm_eq]
  have h0real : ((Q.coeff 0).re : ℂ) = Q.coeff 0 := by
    have h0 := hherm 0; rw [neg_zero] at h0
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp h0.symm).symm
  push_cast
  rw [Fin.sum_univ_succ]
  simp only [toRealTrigPoly_cosCoeff, toRealTrigPoly_sinCoeff, Fin.val_zero, ↓reduceIte,
    Nat.cast_zero, zero_mul, Complex.cos_zero, Complex.sin_zero, mul_one, Complex.ofReal_zero,
    mul_zero, add_zero, Fin.val_succ, Nat.succ_ne_zero, h0real, Complex.exp_zero]
  congr 1
  rw [← Finset.sum_bij (fun (l : Fin m) _ ↦ l.1 + 1)
      (fun l _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by omega))
      (fun r hr ↦ ⟨⟨r - 1, by rw [Finset.mem_Icc] at hr; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_Icc] at hr; dsimp; omega⟩) (fun l _ ↦ rfl)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hherm ((l.1 + 1 : ℕ) : ℤ),
    show ((l.1 + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I =
      ((((l.1 + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -((l.1 + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I =
      -((((l.1 + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    hermitian_pair_eq]
  push_cast; ring

/-- Degree bound for `ofRealTrigPoly T`. -/
theorem trigDegLE_ofRealTrigPoly {m : ℕ} (T : Real.TrigPoly m) :
    TrigDegLE (ofRealTrigPoly T) m := trigDegLE_laurentOfFun m _

/-- `ofRealTrigPoly T` always has Hermitian Fourier coefficients. -/
theorem isHermitianCoeff_ofRealTrigPoly {m : ℕ} (T : Real.TrigPoly m) :
    IsHermitianCoeff (ofRealTrigPoly T).coeff := by
  intro p
  by_cases hp : |p| ≤ (m : ℤ)
  · have hnp : |-p| ≤ (m : ℤ) := by simpa [abs_neg] using hp
    rw [ofRealTrigPoly, coeff_laurentOfFun m _ hnp, coeff_laurentOfFun m _ hp]
    rcases Int.lt_trichotomy p 0 with hlt | rfl | hgt
    · have hp' := abs_le.mp hp
      have h1 : -p ≠ 0 := by omega
      have hpos : 0 < -p := by omega
      have h2 : p ≠ 0 := hlt.ne
      have hnot : ¬ (0 < p) := by omega
      have ha : (-p).toNat ≤ m := by omega
      have hb : p.natAbs ≤ m := by omega
      have hfin : (⟨(-p).toNat, by omega⟩ : Fin (m + 1)) = ⟨p.natAbs, by omega⟩ := by
        ext; dsimp; omega
      simp only [realTrigPolyFourierCoeff, h1, ↓reduceIte, hpos, h2, hnot, ha, ↓reduceDIte,
        hb, hfin, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    · simp [realTrigPolyFourierCoeff, Complex.conj_ofReal]
    · have hp' := abs_le.mp hp
      have h1 : -p ≠ 0 := by omega
      have hnot : ¬ (0 < -p) := by omega
      have h2 : p ≠ 0 := hgt.ne'
      have ha : (-p).natAbs ≤ m := by omega
      have hb : p.toNat ≤ m := by omega
      have hfin : (⟨(-p).natAbs, by omega⟩ : Fin (m + 1)) = ⟨p.toNat, by omega⟩ := by
        ext; dsimp; omega
      simp only [realTrigPolyFourierCoeff, h1, ↓reduceIte, hnot, h2, hgt, ha, ↓reduceDIte,
        hb, hfin, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
  · have hlt : (m : ℤ) < |p| := not_le.mp hp
    have hlt' : (m : ℤ) < |-p| := by simpa [abs_neg] using hlt
    rw [trigDegLE_ofRealTrigPoly T (-p) hlt', trigDegLE_ofRealTrigPoly T p hlt, map_zero]

/-- Evaluating `ofRealTrigPoly T` via `evalTrig` recovers `(T.eval x : ℂ)`. -/
theorem evalTrig_ofRealTrigPoly {m : ℕ} (T : Real.TrigPoly m) (x : ℝ) :
    evalTrig (ofRealTrigPoly T) x = (T.eval x : ℂ) := by
  rw [← eval_toRealTrigPoly (ofRealTrigPoly T) (trigDegLE_ofRealTrigPoly T)
    (isHermitianCoeff_ofRealTrigPoly T) x]
  congr 1; rw [Real.TrigPoly.eval_def, Real.TrigPoly.eval_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h0 : l = 0
  · subst h0
    have hcos : (toRealTrigPoly (ofRealTrigPoly T) m).cosCoeff 0 = T.cosCoeff 0 := by
      rw [toRealTrigPoly_cosCoeff, ofRealTrigPoly_def, coeff_laurentOfFun m _ (by simp),
        realTrigPolyFourierCoeff_def]
      simp
    rw [hcos]; simp
  · have hl0 : l.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hl : l.1 ≤ m := Nat.lt_succ_iff.mp l.2
    have hcoeff : (ofRealTrigPoly T).coeff (l.1 : ℤ) =
        ((T.cosCoeff l : ℂ) - Complex.I * (T.sinCoeff l : ℂ)) / 2 := by
      rw [ofRealTrigPoly, coeff_laurentOfFun m _ (by simp [abs_of_nonneg, hl])]
      have hne : (l.1 : ℤ) ≠ 0 := by omega
      have hpos : (0 : ℤ) < (l.1 : ℤ) := by omega
      have hto : (l.1 : ℤ).toNat ≤ m := by omega
      have hfin : (⟨(l.1 : ℤ).toNat, by omega⟩ : Fin (m + 1)) = l := by ext; simp
      simp only [realTrigPolyFourierCoeff, hne, ↓reduceIte, hpos, hto, ↓reduceDIte, hfin]
    have hcos : (toRealTrigPoly (ofRealTrigPoly T) m).cosCoeff l = T.cosCoeff l := by
      simp [toRealTrigPoly_cosCoeff, hl0, hcoeff, Complex.mul_re]; ring
    have hsin : (toRealTrigPoly (ofRealTrigPoly T) m).sinCoeff l = T.sinCoeff l := by
      simp [toRealTrigPoly_sinCoeff, hl0, hcoeff, Complex.mul_im]; ring
    rw [hcos, hsin]

end RealTrigPolyBridge

end Papers.arxiv_2507_15672
