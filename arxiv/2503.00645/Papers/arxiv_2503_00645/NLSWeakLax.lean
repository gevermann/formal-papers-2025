module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.NLSZakharovShabat

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Weak Lax Pairs for the Nonlinear Schrödinger Equation

Formalization of the weak NLS Lax pairs from Section 5 of Adriazola, Zhu, Kevrekidis, and Aceves,
*Computer Assisted Discovery of Integrability via SILO: Sparse Identification of Lax Operators*
(`arXiv:2503.00645v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Coupled linear–nonlinear Schrödinger weak Lax pair (`thm:weakNLS1`)**:
   Pointwise commutator expansion (`nlsWeakOne_commutator_zero`, `nlsWeakOne_commutator_one`),
   reproduction of the decoupled linear and nonlinear Schrödinger equations and their conjugates in
   `H^3(ℝ; ℂ)` (`nlsWeakOne_reproduces_coupled_nls`), and joint Cauchy–Lorentz non-vacuity witness
   `nlsWeakOne_reproduces_coupled_nls_cauchy`.
2. **Sparsest weak Lax pair for the cubic NLS equation (`thm:weakNLS2`)**:
   Pointwise commutator (`nlsWeakTwo_commutator`), Schwartz integration-by-parts identity
   (`nlsWeakTwo_integral_eq`), conjugate and primary PDE reproduction
   (`nlsWeakTwo_reproduces_nls_conj`, `nlsWeakTwo_reproduces_nls`,
   `nlsWeakTwo_reproduces_nls_ae`, `nlsWeakTwo_reproduces_nls_neg`), and joint Cauchy–Lorentz
   non-vacuity witness `nlsWeakTwo_reproduces_nls_cauchy`.

## Source correspondence

- `main.tex`, Section 5, lines 733–791 (`thm:weakNLS1`,
  `thm:weakNLS2`).

## Formalization Notes

- In `thm:weakNLS2` (`main.tex:774`), the printed equation `i ψ_t = -β ψ_{xx} - γ |ψ|^2 ψ` has
  reversed signs on `(β, γ)` relative to the proof identity (`main.tex:788`); the faithful
  formulation `nlsWeakTwo_reproduces_nls` yields `i ψ_t = β ψ_{xx} + γ |ψ|^2 ψ`, while
  `nlsWeakTwo_reproduces_nls_neg` states the negated parametrization `(-β, -γ)`.
-/

namespace Papers.arxiv_2503_00645

open scoped ContDiff SchwartzMap

public section

noncomputable section

/-! ### 1. Coupled Linear–Nonlinear Schrödinger Weak Lax Pair (`thm:weakNLS1`) -/

/-- Spectral operator $L$ of `thm:weakNLS1`. -/
def nlsWeakOneL (a₁ a₂ a₃ a₄ : ℂ) (φ ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![a₁ * star (φ x) * w 0 x + a₂ * ψ x * w 1 x,
    a₃ * star (ψ x) * w 0 x + a₄ * φ x * w 1 x]

/-- Definitional formula for `nlsWeakOneL`. -/
theorem nlsWeakOneL_def (a₁ a₂ a₃ a₄ : ℂ) (φ ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ w x =
      ![a₁ * star (φ x) * w 0 x + a₂ * ψ x * w 1 x,
        a₃ * star (ψ x) * w 0 x + a₄ * φ x * w 1 x] := by rfl

/-- First component of `nlsWeakOneL`. -/
@[simp] theorem nlsWeakOneL_apply_zero (a₁ a₂ a₃ a₄ : ℂ) (φ ψ : ℝ → ℂ)
    (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ w x 0 = a₁ * star (φ x) * w 0 x + a₂ * ψ x * w 1 x := by rfl

/-- Second component of `nlsWeakOneL`. -/
@[simp] theorem nlsWeakOneL_apply_one (a₁ a₂ a₃ a₄ : ℂ) (φ ψ : ℝ → ℂ)
    (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ w x 1 = a₃ * star (ψ x) * w 0 x + a₄ * φ x * w 1 x := by rfl

/-- Auxiliary operator $P$ of `thm:weakNLS1`. -/
def nlsWeakOneP (b₁ b₂ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![b₁ * iteratedDeriv 2 (w 0) x - b₂ * (Complex.normSq (ψ x) : ℂ) * w 0 x,
    -b₁ * iteratedDeriv 2 (w 1) x + b₂ * (Complex.normSq (ψ x) : ℂ) * w 1 x]

/-- Definitional formula for `nlsWeakOneP`. -/
theorem nlsWeakOneP_def (b₁ b₂ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakOneP b₁ b₂ ψ w x =
      ![b₁ * iteratedDeriv 2 (w 0) x - b₂ * (Complex.normSq (ψ x) : ℂ) * w 0 x,
        -b₁ * iteratedDeriv 2 (w 1) x + b₂ * (Complex.normSq (ψ x) : ℂ) * w 1 x] := by rfl

/-- First component of `nlsWeakOneP`. -/
@[simp] theorem nlsWeakOneP_apply_zero (b₁ b₂ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakOneP b₁ b₂ ψ w x 0 =
      b₁ * iteratedDeriv 2 (w 0) x - b₂ * (Complex.normSq (ψ x) : ℂ) * w 0 x := by rfl

/-- Second component of `nlsWeakOneP`. -/
@[simp] theorem nlsWeakOneP_apply_one (b₁ b₂ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakOneP b₁ b₂ ψ w x 1 =
      -b₁ * iteratedDeriv 2 (w 1) x + b₂ * (Complex.normSq (ψ x) : ℂ) * w 1 x := by rfl

/-- First component of `[nlsWeakOneL, nlsWeakOneP] w`. -/
theorem nlsWeakOne_commutator_zero (a₁ a₂ a₃ a₄ b₁ b₂ : ℂ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    {w : Fin 2 → ℝ → ℂ} (hw0 : ContDiff ℝ 2 (w 0)) (hw1 : ContDiff ℝ 2 (w 1)) (x : ℝ) :
    nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ (fun i y ↦ nlsWeakOneP b₁ b₂ ψ w y i) x 0 -
        nlsWeakOneP b₁ b₂ ψ (fun i y ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ w y i) x 0 =
      -a₁ * b₁ * (iteratedDeriv 2 (starRingEnd ℂ ∘ φ) x * w 0 x +
          2 * deriv (starRingEnd ℂ ∘ φ) x * deriv (w 0) x) +
        a₂ * (-b₁ * (2 * ψ x * iteratedDeriv 2 (w 1) x + 2 * deriv ψ x * deriv (w 1) x +
            iteratedDeriv 2 ψ x * w 1 x) +
          2 * b₂ * (Complex.normSq (ψ x) : ℂ) * ψ x * w 1 x) := by
  have hφs : ContDiff ℝ 2 (starRingEnd ℂ ∘ φ) := Complex.conjCLE.contDiff.comp hφ
  have ha : ContDiff ℝ 2 (fun y ↦ a₁ * (starRingEnd ℂ ∘ φ) y * w 0 y) :=
    (contDiff_const.mul hφs).mul hw0
  have hb : ContDiff ℝ 2 (fun y ↦ a₂ * ψ y * w 1 y) := (contDiff_const.mul hψ).mul hw1
  have hsum : (fun y ↦ a₁ * star (φ y) * w 0 y + a₂ * ψ y * w 1 y) =
      (fun y ↦ a₁ * (starRingEnd ℂ ∘ φ) y * w 0 y) + (fun y ↦ a₂ * ψ y * w 1 y) := rfl
  simp only [nlsWeakOneL_apply_zero, nlsWeakOneP_apply_zero, nlsWeakOneP_apply_one]
  rw [hsum, iteratedDeriv_add ha.contDiffAt hb.contDiffAt,
    iteratedDeriv_two_const_mul_mul a₁ hφs hw0 x, iteratedDeriv_two_const_mul_mul a₂ hψ hw1 x]
  dsimp only [Function.comp_apply]; rw [← Complex.star_def]; ring

/-- Second component of `[nlsWeakOneL, nlsWeakOneP] w`. -/
theorem nlsWeakOne_commutator_one (a₁ a₂ a₃ a₄ b₁ b₂ : ℂ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    {w : Fin 2 → ℝ → ℂ} (hw0 : ContDiff ℝ 2 (w 0)) (hw1 : ContDiff ℝ 2 (w 1)) (x : ℝ) :
    nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ (fun i y ↦ nlsWeakOneP b₁ b₂ ψ w y i) x 1 -
        nlsWeakOneP b₁ b₂ ψ (fun i y ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ w y i) x 1 =
      a₃ * (b₁ * (2 * star (ψ x) * iteratedDeriv 2 (w 0) x +
            2 * deriv (starRingEnd ℂ ∘ ψ) x * deriv (w 0) x +
            iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x * w 0 x) -
          2 * b₂ * (Complex.normSq (ψ x) : ℂ) * star (ψ x) * w 0 x) +
        a₄ * b₁ * (iteratedDeriv 2 φ x * w 1 x + 2 * deriv φ x * deriv (w 1) x) := by
  have hψs : ContDiff ℝ 2 (starRingEnd ℂ ∘ ψ) := Complex.conjCLE.contDiff.comp hψ
  have ha : ContDiff ℝ 2 (fun y ↦ a₃ * (starRingEnd ℂ ∘ ψ) y * w 0 y) :=
    (contDiff_const.mul hψs).mul hw0
  have hb : ContDiff ℝ 2 (fun y ↦ a₄ * φ y * w 1 y) := (contDiff_const.mul hφ).mul hw1
  have hsum : (fun y ↦ a₃ * star (ψ y) * w 0 y + a₄ * φ y * w 1 y) =
      (fun y ↦ a₃ * (starRingEnd ℂ ∘ ψ) y * w 0 y) + (fun y ↦ a₄ * φ y * w 1 y) := rfl
  simp only [nlsWeakOneL_apply_one, nlsWeakOneP_apply_zero, nlsWeakOneP_apply_one]
  rw [hsum, iteratedDeriv_add ha.contDiffAt hb.contDiffAt,
    iteratedDeriv_two_const_mul_mul a₃ hψs hw0 x, iteratedDeriv_two_const_mul_mul a₄ hφ hw1 x]
  dsimp only [Function.comp_apply]; rw [← Complex.star_def]; ring

private lemma weak_nls_schwartz_eq_zero {a b c : ℂ} (ha : a ≠ 0) (k : ℂ)
    {g g_t nl : ℝ → ℂ} (hg : MemComplexSobolevOneDim 2 g)
    (hgt : MemComplexSobolevOneDim 0 g_t) (hnl : MemComplexSobolevOneDim 0 nl)
    (h : ∀ u : 𝓢(ℝ, ℂ),
      ∫ x, (a * g_t x * u x -
        Complex.I * (a * (b * (k * g x * iteratedDeriv 2 (u : ℝ → ℂ) x +
            2 * deriv g x * deriv u x + iteratedDeriv 2 g x * u x) +
          c * nl x * u x))) = 0)
    (x : ℝ) : Complex.I * g_t x = -b * (k - 1) * iteratedDeriv 2 g x - c * nl x := by
  have hzero : ∀ u : 𝓢(ℝ, ℂ),
      ∫ y, (Complex.I * g_t y + b * (k - 1) * iteratedDeriv 2 g y + c * nl y) * u y = 0 :=
    fun u ↦ by
    have hu0 := u.memLp 2 MeasureTheory.volume
    have hu1 := schwartz_iteratedDeriv_memLp 1 u; rw [iteratedDeriv_one] at hu1
    have hi_pt : MeasureTheory.Integrable (fun y ↦ a * (g_t y * u y)) MeasureTheory.volume := by
      simpa [mul_assoc] using integrable_mul_fun (hgt.memLp.const_mul a) hu0
    have hi_g2 : MeasureTheory.Integrable
        (fun y ↦ k * (g y * iteratedDeriv 2 (u : ℝ → ℂ) y)) MeasureTheory.volume := by
      simpa [mul_assoc] using integrable_mul_fun (hg.memLp.const_mul k)
        (schwartz_iteratedDeriv_memLp 2 u)
    have hi_g1 : MeasureTheory.Integrable
        (fun y ↦ 2 * (deriv g y * deriv u y)) MeasureTheory.volume := by
      simpa [mul_assoc] using integrable_mul_fun (hg.deriv.memLp.const_mul 2) hu1
    have hi_g0 := integrable_mul_fun (hg.iteratedDeriv 2).memLp hu0
    have hi_nl : MeasureTheory.Integrable (fun y ↦ (Complex.I * a * c) * (nl y * u y))
        MeasureTheory.volume := (integrable_mul_fun hnl.memLp hu0).const_mul _
    have hsplit : (fun y ↦ a * g_t y * u y -
        Complex.I * (a * (b * (k * g y * iteratedDeriv 2 (u : ℝ → ℂ) y +
            2 * deriv g y * deriv u y + iteratedDeriv 2 g y * u y) +
          c * nl y * u y))) =
        fun y ↦ a * (g_t y * u y) - ((Complex.I * a * b) *
          ((k * (g y * iteratedDeriv 2 (u : ℝ → ℂ) y) + 2 * (deriv g y * deriv u y)) +
            iteratedDeriv 2 g y * u y) + (Complex.I * a * c) * (nl y * u y)) :=
      funext fun y ↦ by ring
    have hd2 : deriv (deriv g) = iteratedDeriv 2 g := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hw := h u
    rw [hsplit] at hw
    have hw1 := MeasureTheory.integral_sub
      (f := fun y ↦ a * (g_t y * u y))
      (g := fun y ↦ (Complex.I * a * b) *
        ((k * (g y * iteratedDeriv 2 (u : ℝ → ℂ) y) + 2 * (deriv g y * deriv u y)) +
          iteratedDeriv 2 g y * u y) + (Complex.I * a * c) * (nl y * u y))
      hi_pt (((hi_g2.add hi_g1).add hi_g0).const_mul _ |>.add hi_nl)
    have hw2 := MeasureTheory.integral_add
      (f := fun y ↦ (Complex.I * a * b) *
        ((k * (g y * iteratedDeriv 2 (u : ℝ → ℂ) y) + 2 * (deriv g y * deriv u y)) +
          iteratedDeriv 2 g y * u y))
      (g := fun y ↦ (Complex.I * a * c) * (nl y * u y))
      (((hi_g2.add hi_g1).add hi_g0).const_mul _) hi_nl
    have hw3 := MeasureTheory.integral_add
      (f := fun y ↦ k * (g y * iteratedDeriv 2 (u : ℝ → ℂ) y) + 2 * (deriv g y * deriv u y))
      (g := fun y ↦ iteratedDeriv 2 g y * u y)
      (hi_g2.add hi_g1) hi_g0
    have hw4 := MeasureTheory.integral_add
      (f := fun y ↦ k * (g y * iteratedDeriv 2 (u : ℝ → ℂ) y))
      (g := fun y ↦ 2 * (deriv g y * deriv u y))
      hi_g2 hi_g1
    rw [hw1, hw2, MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) a,
      MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) (Complex.I * a * b),
      hw3, hw4,
      MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) k,
      MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) (2 : ℂ),
      MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) (Complex.I * a * c),
      integral_complex_mul_iteratedDeriv_two_schwartz hg u,
      integral_complex_mul_deriv_schwartz hg.deriv u, hd2] at hw
    have hi_g0' : MeasureTheory.Integrable (fun y ↦ (b * (k - 1)) * (iteratedDeriv 2 g y * u y))
        MeasureTheory.volume := hi_g0.const_mul _
    have hi_gt' : MeasureTheory.Integrable (fun y ↦ Complex.I * (g_t y * u y))
        MeasureTheory.volume :=
      ((hgt.memLp.integrable_mul hu0).const_mul Complex.I)
    have hi_nl' : MeasureTheory.Integrable (fun y ↦ c * (nl y * u y)) MeasureTheory.volume :=
      (hnl.memLp.integrable_mul hu0).const_mul c
    have hsplit_lhs :
        (fun y ↦ (Complex.I * g_t y + b * (k - 1) * iteratedDeriv 2 g y + c * nl y) * u y) =
        fun y ↦ (Complex.I * (g_t y * u y) + (b * (k - 1)) * (iteratedDeriv 2 g y * u y)) +
          c * (nl y * u y) := funext fun y ↦ by ring
    have ha1 := MeasureTheory.integral_add
      (f := fun y ↦ Complex.I * (g_t y * u y) + (b * (k - 1)) * (iteratedDeriv 2 g y * u y))
      (g := fun y ↦ c * (nl y * u y)) (hi_gt'.add hi_g0') hi_nl'
    have ha2 := MeasureTheory.integral_add
      (f := fun y ↦ Complex.I * (g_t y * u y))
      (g := fun y ↦ (b * (k - 1)) * (iteratedDeriv 2 g y * u y)) hi_gt' hi_g0'
    rw [hsplit_lhs, ha1, ha2,
      MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) Complex.I,
      MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) (b * (k - 1)),
      MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) c]
    have hi2sq : Complex.I ^ 2 = -1 := Complex.I_sq
    have hmul := congr_arg (fun z : ℂ ↦ (Complex.I / a) * z) hw
    rw [mul_zero] at hmul
    rw [← hmul]
    field_simp [ha]
    ring_nf
    simp only [hi2sq]
    ring
  have hcont : Continuous
      (fun y ↦ Complex.I * g_t y + b * (k - 1) * iteratedDeriv 2 g y + c * nl y) :=
    ((continuous_const.mul hgt.continuous).add
      (continuous_const.mul (hg.iteratedDeriv 2).continuous)).add
      (continuous_const.mul hnl.continuous)
  linear_combination eq_zero_of_integral_schwartz_mul_eq_zero hcont hzero x

private lemma integral_neg_eq_zero {f : ℝ → ℂ} (h : ∫ x, f x = 0) :
    ∫ x, -f x = 0 := by rw [MeasureTheory.integral_neg, h, neg_zero]

/-- Coupled linear–nonlinear Schrödinger weak Lax reproduction (`thm:weakNLS1`): for
`φ, ψ ∈ H^3(ℝ; ℂ)` and `φ_t, ψ_t ∈ L^2(ℝ; ℂ) ∩ C^0(ℝ; ℂ)`, vanishing of
`∫ (∂_t L - i [L, P]) [u, v]ᵀ dx` for all Schwartz test pairs `[u, v]ᵀ ∈ 𝓢(ℝ, ℂ)²` reproduces the
decoupled linear and nonlinear Schrödinger equations and their conjugate equations everywhere. -/
theorem nlsWeakOne_reproduces_coupled_nls (a₁ a₂ a₃ a₄ b₁ b₂ : ℂ)
    {φ ψ φ_t ψ_t : ℝ → ℂ}
    (hφ : MemComplexSobolevOneDim 3 φ) (hψ : MemComplexSobolevOneDim 3 ψ)
    (hφt : MemComplexSobolevOneDim 0 φ_t) (hψt : MemComplexSobolevOneDim 0 ψ_t)
    (hweak : ∀ (u v : 𝓢(ℝ, ℂ)),
      (∫ x, (nlsWeakOneL a₁ a₂ a₃ a₄ φ_t ψ_t ![u, v] x 0 -
        Complex.I * (nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ
            (fun i y ↦ nlsWeakOneP b₁ b₂ ψ ![u, v] y i) x 0 -
          nlsWeakOneP b₁ b₂ ψ (fun i y ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ ![u, v] y i) x 0)) = 0) ∧
      (∫ x, (nlsWeakOneL a₁ a₂ a₃ a₄ φ_t ψ_t ![u, v] x 1 -
        Complex.I * (nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ
            (fun i y ↦ nlsWeakOneP b₁ b₂ ψ ![u, v] y i) x 1 -
          nlsWeakOneP b₁ b₂ ψ (fun i y ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ ![u, v] y i) x 1)) = 0)) :
    (a₂ ≠ 0 → ∀ x, Complex.I * ψ_t x =
      b₁ * iteratedDeriv 2 ψ x - 2 * b₂ * (Complex.normSq (ψ x) : ℂ) * ψ x) ∧
    (a₄ ≠ 0 → ∀ x, Complex.I * φ_t x = b₁ * iteratedDeriv 2 φ x) ∧
    (a₁ ≠ 0 → ∀ x, -Complex.I * star (φ_t x) =
      b₁ * iteratedDeriv 2 (starRingEnd ℂ ∘ φ) x) ∧
    (a₃ ≠ 0 → ∀ x, -Complex.I * star (ψ_t x) =
      b₁ * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x -
        2 * b₂ * (Complex.normSq (ψ x) : ℂ) * star (ψ x)) := by
  have hφ_cd2 : ContDiff ℝ 2 φ := (hφ.mono (by decide)).contDiff
  have hψ_cd2 : ContDiff ℝ 2 ψ := (hψ.mono (by decide)).contDiff
  have hcubic := memComplexSobolevOneDim_normSq_mul (hψ.mono (by decide))
  have hz2 : ∀ y, iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℂ)) y = 0 := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha₂ x
    have h := weak_nls_schwartz_eq_zero (a := a₂) (b := -b₁) (c := 2 * b₂) ha₂ 2
      (hψ.mono (by decide)) hψt hcubic (fun v ↦ by
      have hw := (hweak 0 v).1
      have hcomm : ∀ y,
          nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ
              (fun i z ↦ nlsWeakOneP b₁ b₂ ψ ![(0 : 𝓢(ℝ, ℂ)), v] z i) y 0 -
            nlsWeakOneP b₁ b₂ ψ
              (fun i z ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ ![(0 : 𝓢(ℝ, ℂ)), v] z i) y 0 =
          a₂ * ((-b₁) * (2 * ψ y * iteratedDeriv 2 (v : ℝ → ℂ) y +
              2 * deriv ψ y * deriv v y + iteratedDeriv 2 ψ y * v y) +
            (2 * b₂) * ((Complex.normSq (ψ y) : ℂ) * ψ y) * v y) := fun y ↦ by
        rw [nlsWeakOne_commutator_zero a₁ a₂ a₃ a₄ b₁ b₂ hφ_cd2 hψ_cd2
          ((0 : 𝓢(ℝ, ℂ)).smooth 2) (v.smooth 2) y]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, FunLike.coe_zero, Pi.zero_def,
          mul_zero, deriv_const, zero_add]; ring
      simp_rw [hcomm] at hw
      convert hw using 2; ext y
      simp only [nlsWeakOneL_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        FunLike.coe_zero, Pi.zero_apply, mul_zero, zero_add]) x
    linear_combination h
  · intro ha₄ x
    have h := weak_nls_schwartz_eq_zero (a := a₄) (b := b₁) (c := 0) ha₄ 0
      (hφ.mono (by decide)) hφt hcubic (fun v ↦ by
      have hw := (hweak 0 v).2
      have hcomm : ∀ y,
          nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ
              (fun i z ↦ nlsWeakOneP b₁ b₂ ψ ![(0 : 𝓢(ℝ, ℂ)), v] z i) y 1 -
            nlsWeakOneP b₁ b₂ ψ
              (fun i z ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ ![(0 : 𝓢(ℝ, ℂ)), v] z i) y 1 =
          a₄ * (b₁ * (0 * φ y * iteratedDeriv 2 (v : ℝ → ℂ) y +
              2 * deriv φ y * deriv v y + iteratedDeriv 2 φ y * v y) +
            0 * ((Complex.normSq (ψ y) : ℂ) * ψ y) * v y) := fun y ↦ by
        rw [nlsWeakOne_commutator_one a₁ a₂ a₃ a₄ b₁ b₂ hφ_cd2 hψ_cd2
          ((0 : 𝓢(ℝ, ℂ)).smooth 2) (v.smooth 2) y]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, FunLike.coe_zero, Pi.zero_def,
          mul_zero, deriv_const, add_zero, hz2]; ring
      simp_rw [hcomm] at hw
      convert hw using 2; ext y
      simp only [nlsWeakOneL_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        FunLike.coe_zero, Pi.zero_apply, mul_zero, zero_add]) x
    linear_combination h
  · intro ha₁ x
    have h := weak_nls_schwartz_eq_zero (a := -a₁) (b := -b₁) (c := 0) (neg_ne_zero.mpr ha₁) 0
      (hφ.star.mono (by decide)) hφt.star hcubic (fun u ↦ by
        have hw := integral_neg_eq_zero (hweak u 0).1
        have hcomm : ∀ y,
            nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ
                (fun i z ↦ nlsWeakOneP b₁ b₂ ψ ![u, (0 : 𝓢(ℝ, ℂ))] z i) y 0 -
              nlsWeakOneP b₁ b₂ ψ
                (fun i z ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ ![u, (0 : 𝓢(ℝ, ℂ))] z i) y 0 =
            (-a₁) * (b₁ * (0 * (starRingEnd ℂ ∘ φ) y * iteratedDeriv 2 (u : ℝ → ℂ) y +
                2 * deriv (starRingEnd ℂ ∘ φ) y * deriv u y +
                iteratedDeriv 2 (starRingEnd ℂ ∘ φ) y * u y) +
              0 * ((Complex.normSq (ψ y) : ℂ) * ψ y) * u y) := fun y ↦ by
          rw [nlsWeakOne_commutator_zero a₁ a₂ a₃ a₄ b₁ b₂ hφ_cd2 hψ_cd2
            (u.smooth 2) ((0 : 𝓢(ℝ, ℂ)).smooth 2) y]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, FunLike.coe_zero, Pi.zero_def,
            mul_zero, deriv_const, add_zero, hz2]; ring
        simp_rw [hcomm] at hw
        convert hw using 2; ext y
        simp only [nlsWeakOneL_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero, Function.comp_apply,
          Complex.star_def]; ring) x
    simp only [Function.comp_apply, Complex.star_def] at h ⊢
    linear_combination -h
  · intro ha₃ x
    have h := weak_nls_schwartz_eq_zero (a := -a₃) (b := b₁) (c := -2 * b₂)
      (neg_ne_zero.mpr ha₃) 2 (hψ.star.mono (by decide)) hψt.star hcubic.star (fun u ↦ by
        have hw := integral_neg_eq_zero (hweak u 0).2
        have hcomm : ∀ y,
            nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ
                (fun i z ↦ nlsWeakOneP b₁ b₂ ψ ![u, (0 : 𝓢(ℝ, ℂ))] z i) y 1 -
              nlsWeakOneP b₁ b₂ ψ
                (fun i z ↦ nlsWeakOneL a₁ a₂ a₃ a₄ φ ψ ![u, (0 : 𝓢(ℝ, ℂ))] z i) y 1 =
            (-a₃) * ((-b₁) * (2 * star (ψ y) * iteratedDeriv 2 (u : ℝ → ℂ) y +
                2 * deriv (starRingEnd ℂ ∘ ψ) y * deriv u y +
                iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y * u y) +
              (2 * b₂) * (starRingEnd ℂ ∘ fun z ↦ (Complex.normSq (ψ z) : ℂ) * ψ z) y * u y) :=
          fun y ↦ by
            rw [nlsWeakOne_commutator_one a₁ a₂ a₃ a₄ b₁ b₂ hφ_cd2 hψ_cd2
              (u.smooth 2) ((0 : 𝓢(ℝ, ℂ)).smooth 2) y]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, FunLike.coe_zero, Pi.zero_def,
              mul_zero, deriv_const, add_zero, Function.comp_apply, map_mul,
              Complex.conj_ofReal, Complex.star_def]; ring
        simp_rw [hcomm] at hw
        convert hw using 2; ext y
        simp only [nlsWeakOneL_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero, Function.comp_apply,
          map_mul, Complex.conj_ofReal, Complex.star_def]; ring) x
    simp only [Function.comp_apply, map_mul, Complex.conj_ofReal, Complex.star_def] at h ⊢
    linear_combination -h

private lemma integral_iteratedDeriv_two_mul_add_deriv_eq_zero {g : ℝ → ℂ}
    (hg : MemComplexSobolevOneDim 2 g) (w : 𝓢(ℝ, ℂ)) :
    ∫ x, (iteratedDeriv 2 g x * w x + deriv g x * deriv w x) = 0 := by
  have hw1 := schwartz_iteratedDeriv_memLp 1 w
  rw [iteratedDeriv_one] at hw1
  have hi1 := integrable_mul_fun (hg.iteratedDeriv 2).memLp (w.memLp 2 MeasureTheory.volume)
  have hi2 := integrable_mul_fun hg.deriv.memLp hw1
  have hd2 : deriv (deriv g) = iteratedDeriv 2 g := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [MeasureTheory.integral_add hi1 hi2, integral_complex_mul_deriv_schwartz hg.deriv w, hd2,
    add_neg_cancel]

private lemma integral_mul_iteratedDeriv_two_add_deriv_eq_zero {g : ℝ → ℂ}
    (hg : MemComplexSobolevOneDim 2 g) (w : 𝓢(ℝ, ℂ)) :
    ∫ x, (g x * iteratedDeriv 2 (w : ℝ → ℂ) x + deriv g x * deriv w x) = 0 := by
  have hw1 := schwartz_iteratedDeriv_memLp 1 w
  rw [iteratedDeriv_one] at hw1
  have hi1 := integrable_mul_fun hg.memLp (schwartz_iteratedDeriv_memLp 2 w)
  have hi2 := integrable_mul_fun hg.deriv.memLp hw1
  have hd2 : deriv (deriv g) = iteratedDeriv 2 g := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [MeasureTheory.integral_add hi1 hi2, integral_complex_mul_iteratedDeriv_two_schwartz hg w,
    integral_complex_mul_deriv_schwartz hg.deriv w, hd2, add_neg_cancel]

/-- Joint non-vacuity witness for `nlsWeakOne_reproduces_coupled_nls` evaluated at the complex
Cauchy–Lorentz profile `complexCauchyProfile ∈ H^3(ℝ; ℂ)` with `(a₁, a₂, a₃, a₄, b₁, b₂) =
(1, 1, 1, 1, 1, 1)`. -/
theorem nlsWeakOne_reproduces_coupled_nls_cauchy :
    let φ : ℝ → ℂ := complexCauchyProfile
    let ψ : ℝ → ℂ := complexCauchyProfile
    let φ_t : ℝ → ℂ := fun x ↦ -Complex.I * iteratedDeriv 2 complexCauchyProfile x
    let ψ_t : ℝ → ℂ := fun x ↦ -Complex.I * (iteratedDeriv 2 complexCauchyProfile x -
      2 * (Complex.normSq (complexCauchyProfile x) : ℂ) * complexCauchyProfile x)
    MemComplexSobolevOneDim 3 φ ∧ MemComplexSobolevOneDim 3 ψ ∧
      MemComplexSobolevOneDim 0 φ_t ∧ MemComplexSobolevOneDim 0 ψ_t ∧
      (φ 0 = 1 ∧ ψ 0 = 1) ∧
      (∀ (u v : 𝓢(ℝ, ℂ)),
        (∫ x, (nlsWeakOneL 1 1 1 1 φ_t ψ_t ![u, v] x 0 -
          Complex.I * (nlsWeakOneL 1 1 1 1 φ ψ
              (fun i y ↦ nlsWeakOneP 1 1 ψ ![u, v] y i) x 0 -
            nlsWeakOneP 1 1 ψ
              (fun i y ↦ nlsWeakOneL 1 1 1 1 φ ψ ![u, v] y i) x 0)) = 0) ∧
        (∫ x, (nlsWeakOneL 1 1 1 1 φ_t ψ_t ![u, v] x 1 -
          Complex.I * (nlsWeakOneL 1 1 1 1 φ ψ
              (fun i y ↦ nlsWeakOneP 1 1 ψ ![u, v] y i) x 1 -
            nlsWeakOneP 1 1 ψ
              (fun i y ↦ nlsWeakOneL 1 1 1 1 φ ψ ![u, v] y i) x 1)) = 0)) ∧
      ((∀ x, Complex.I * ψ_t x =
          iteratedDeriv 2 ψ x - 2 * (Complex.normSq (ψ x) : ℂ) * ψ x) ∧
        (∀ x, Complex.I * φ_t x = iteratedDeriv 2 φ x) ∧
        (∀ x, -Complex.I * star (φ_t x) = iteratedDeriv 2 (starRingEnd ℂ ∘ φ) x) ∧
        (∀ x, -Complex.I * star (ψ_t x) =
          iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x -
            2 * (Complex.normSq (ψ x) : ℂ) * star (ψ x))) := by
  dsimp only
  let φ : ℝ → ℂ := complexCauchyProfile
  let ψ : ℝ → ℂ := complexCauchyProfile
  let φ_t : ℝ → ℂ := fun x ↦ -Complex.I * iteratedDeriv 2 complexCauchyProfile x
  let ψ_t : ℝ → ℂ := fun x ↦ -Complex.I * (iteratedDeriv 2 complexCauchyProfile x -
    2 * (Complex.normSq (complexCauchyProfile x) : ℂ) * complexCauchyProfile x)
  have hφ : MemComplexSobolevOneDim 3 φ := memComplexSobolevOneDim_complexCauchyProfile 3
  have hφ2 : MemComplexSobolevOneDim 2 φ := hφ.mono (by decide)
  have hφs2 : MemComplexSobolevOneDim 2 (starRingEnd ℂ ∘ φ) := hφ2.star
  have hφd2 : MemComplexSobolevOneDim 0 (iteratedDeriv 2 φ) := hφ2.iteratedDeriv 2
  have hφt : MemComplexSobolevOneDim 0 φ_t := hφd2.const_mul (-Complex.I)
  have hcubic := memComplexSobolevOneDim_normSq_mul (hφ.mono (by decide))
  have hψt : MemComplexSobolevOneDim 0 ψ_t := by
    have heq : ψ_t = fun x ↦ -Complex.I * (iteratedDeriv 2 φ x -
        2 * ((Complex.normSq (φ x) : ℂ) * φ x)) := funext fun x ↦ by simp [ψ_t, φ, mul_assoc]
    exact heq ▸ (hφd2.sub (hcubic.const_mul 2)).const_mul (-Complex.I)
  have hφt_s : ∀ x, star (φ_t x) = Complex.I * iteratedDeriv 2 (starRingEnd ℂ ∘ φ) x := fun x ↦ by
    change (starRingEnd ℂ) (-Complex.I * iteratedDeriv 2 φ x) = _
    rw [map_mul, map_neg, Complex.conj_I, neg_neg, iteratedDeriv_two_star hφ2.contDiff x]; rfl
  have hψt_s : ∀ x, star (ψ_t x) = Complex.I * (iteratedDeriv 2 (starRingEnd ℂ ∘ φ) x -
      2 * (Complex.normSq (φ x) : ℂ) * star (φ x)) := fun x ↦ by
    change (starRingEnd ℂ) (-Complex.I * (iteratedDeriv 2 φ x -
      2 * (Complex.normSq (φ x) : ℂ) * φ x)) = _
    rw [map_mul, map_neg, Complex.conj_I, neg_neg, map_sub, map_mul, map_mul, map_ofNat,
      Complex.conj_ofReal, iteratedDeriv_two_star hφ2.contDiff x]; rfl
  have hweak : ∀ (u v : 𝓢(ℝ, ℂ)),
      (∫ x, (nlsWeakOneL 1 1 1 1 φ_t ψ_t ![u, v] x 0 -
        Complex.I * (nlsWeakOneL 1 1 1 1 φ ψ
            (fun i y ↦ nlsWeakOneP 1 1 ψ ![u, v] y i) x 0 -
          nlsWeakOneP 1 1 ψ
            (fun i y ↦ nlsWeakOneL 1 1 1 1 φ ψ ![u, v] y i) x 0)) = 0) ∧
      (∫ x, (nlsWeakOneL 1 1 1 1 φ_t ψ_t ![u, v] x 1 -
        Complex.I * (nlsWeakOneL 1 1 1 1 φ ψ
            (fun i y ↦ nlsWeakOneP 1 1 ψ ![u, v] y i) x 1 -
          nlsWeakOneP 1 1 ψ
            (fun i y ↦ nlsWeakOneL 1 1 1 1 φ ψ ![u, v] y i) x 1)) = 0) := by
    intro u v
    have hu0 := u.memLp 2 MeasureTheory.volume
    have hv0 := v.memLp 2 MeasureTheory.volume
    have hu1 := schwartz_iteratedDeriv_memLp 1 u; rw [iteratedDeriv_one] at hu1
    have hv1 := schwartz_iteratedDeriv_memLp 1 v; rw [iteratedDeriv_one] at hv1
    have hu2 := schwartz_iteratedDeriv_memLp 2 u
    have hv2 := schwartz_iteratedDeriv_memLp 2 v
    constructor
    · have hi_u : MeasureTheory.Integrable
          (fun x ↦ (2 * Complex.I) * (iteratedDeriv 2 (starRingEnd ℂ ∘ φ) x * u x +
            deriv (starRingEnd ℂ ∘ φ) x * deriv u x)) MeasureTheory.volume :=
        ((integrable_mul_fun (hφs2.iteratedDeriv 2).memLp hu0).add
          (integrable_mul_fun hφs2.deriv.memLp hu1)).const_mul _
      have hi_v : MeasureTheory.Integrable
          (fun x ↦ (2 * Complex.I) * (ψ x * iteratedDeriv 2 (v : ℝ → ℂ) x +
            deriv ψ x * deriv v x)) MeasureTheory.volume :=
        ((integrable_mul_fun hφ2.memLp hv2).add
          (integrable_mul_fun hφ2.deriv.memLp hv1)).const_mul _
      have heq : (fun x ↦ nlsWeakOneL 1 1 1 1 φ_t ψ_t ![u, v] x 0 -
          Complex.I * (nlsWeakOneL 1 1 1 1 φ ψ
              (fun i y ↦ nlsWeakOneP 1 1 ψ ![u, v] y i) x 0 -
            nlsWeakOneP 1 1 ψ
              (fun i y ↦ nlsWeakOneL 1 1 1 1 φ ψ ![u, v] y i) x 0)) =
          fun x ↦ (2 * Complex.I) * (iteratedDeriv 2 (starRingEnd ℂ ∘ φ) x * u x +
              deriv (starRingEnd ℂ ∘ φ) x * deriv u x) +
            (2 * Complex.I) * (ψ x * iteratedDeriv 2 (v : ℝ → ℂ) x +
              deriv ψ x * deriv v x) := by
        ext x
        rw [nlsWeakOne_commutator_zero 1 1 1 1 1 1 hφ2.contDiff hφ2.contDiff
          (u.smooth 2) (v.smooth 2) x]
        simp only [nlsWeakOneL_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, hφt_s x]
        dsimp only [ψ_t, ψ, φ]
        ring_nf
      rw [heq, MeasureTheory.integral_add hi_u hi_v,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_iteratedDeriv_two_mul_add_deriv_eq_zero hφs2 u,
        integral_mul_iteratedDeriv_two_add_deriv_eq_zero hφ2 v, mul_zero, add_zero]
    · have hi_u : MeasureTheory.Integrable
          (fun x ↦ (-2 * Complex.I) * ((starRingEnd ℂ ∘ φ) x * iteratedDeriv 2 (u : ℝ → ℂ) x +
            deriv (starRingEnd ℂ ∘ φ) x * deriv u x)) MeasureTheory.volume :=
        ((integrable_mul_fun hφs2.memLp hu2).add
          (integrable_mul_fun hφs2.deriv.memLp hu1)).const_mul _
      have hi_v : MeasureTheory.Integrable
          (fun x ↦ (-2 * Complex.I) * (iteratedDeriv 2 φ x * v x +
            deriv φ x * deriv v x)) MeasureTheory.volume :=
        ((integrable_mul_fun (hφ2.iteratedDeriv 2).memLp hv0).add
          (integrable_mul_fun hφ2.deriv.memLp hv1)).const_mul _
      have heq : (fun x ↦ nlsWeakOneL 1 1 1 1 φ_t ψ_t ![u, v] x 1 -
          Complex.I * (nlsWeakOneL 1 1 1 1 φ ψ
              (fun i y ↦ nlsWeakOneP 1 1 ψ ![u, v] y i) x 1 -
            nlsWeakOneP 1 1 ψ
              (fun i y ↦ nlsWeakOneL 1 1 1 1 φ ψ ![u, v] y i) x 1)) =
          fun x ↦ (-2 * Complex.I) * ((starRingEnd ℂ ∘ φ) x * iteratedDeriv 2 (u : ℝ → ℂ) x +
              deriv (starRingEnd ℂ ∘ φ) x * deriv u x) +
            (-2 * Complex.I) * (iteratedDeriv 2 φ x * v x + deriv φ x * deriv v x) := by
        ext x
        rw [nlsWeakOne_commutator_one 1 1 1 1 1 1 hφ2.contDiff hφ2.contDiff
          (u.smooth 2) (v.smooth 2) x]
        simp only [nlsWeakOneL_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, hψt_s x]
        change _ = (-2 * Complex.I) * (star (φ x) * iteratedDeriv 2 (u : ℝ → ℂ) x +
            deriv (starRingEnd ℂ ∘ φ) x * deriv u x) +
          (-2 * Complex.I) * (iteratedDeriv 2 φ x * v x + deriv φ x * deriv v x)
        dsimp only [φ_t, ψ, φ]
        ring_nf
      rw [heq, MeasureTheory.integral_add hi_u hi_v,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_mul_iteratedDeriv_two_add_deriv_eq_zero hφs2 u,
        integral_iteratedDeriv_two_mul_add_deriv_eq_zero hφ2 v, mul_zero, add_zero]
  have hrepro := nlsWeakOne_reproduces_coupled_nls 1 1 1 1 1 1 hφ hφ hφt hψt hweak
  have he1 := hrepro.1 one_ne_zero
  have he2 := hrepro.2.1 one_ne_zero
  have he3 := hrepro.2.2.1 one_ne_zero
  have he4 := hrepro.2.2.2 one_ne_zero
  dsimp only [φ, ψ, φ_t, ψ_t] at he1 he2 he3 he4
  exact ⟨hφ, hφ, hφt, hψt, ⟨complexCauchyProfile_zero, complexCauchyProfile_zero⟩, hweak,
    by simpa only [one_mul, mul_one] using he1, by simpa only [one_mul] using he2,
    by simpa only [one_mul] using he3, by simpa only [one_mul, mul_one] using he4⟩

/-! ### 2. Sparsest Weak Lax Pair for the NLS Equation (`thm:weakNLS2`) -/

/-- Spectral operator $L = \begin{pmatrix} 0 & 0 \\ \alpha \psi^* & 0 \end{pmatrix}$ of
`thm:weakNLS2`. -/
def nlsWeakTwoL (α : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![0, α * star (ψ x) * w 0 x]

/-- Definitional formula for `nlsWeakTwoL`. -/
theorem nlsWeakTwoL_def (α : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakTwoL α ψ w x = ![0, α * star (ψ x) * w 0 x] := by rfl

/-- First component of `nlsWeakTwoL`. -/
@[simp] theorem nlsWeakTwoL_apply_zero (α : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakTwoL α ψ w x 0 = 0 := by rfl

/-- Second component of `nlsWeakTwoL`. -/
@[simp] theorem nlsWeakTwoL_apply_one (α : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakTwoL α ψ w x 1 = α * star (ψ x) * w 0 x := by rfl

/-- Auxiliary operator $P = \begin{pmatrix} \beta \partial_x^2 + \gamma |\psi|^2 & 0 \\
0 & 0 \end{pmatrix}$ of `thm:weakNLS2`. -/
def nlsWeakTwoP (β γ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![β * iteratedDeriv 2 (w 0) x + γ * (Complex.normSq (ψ x) : ℂ) * w 0 x, 0]

/-- Definitional formula for `nlsWeakTwoP`. -/
theorem nlsWeakTwoP_def (β γ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakTwoP β γ ψ w x =
      ![β * iteratedDeriv 2 (w 0) x + γ * (Complex.normSq (ψ x) : ℂ) * w 0 x, 0] := by rfl

/-- First component of `nlsWeakTwoP`. -/
@[simp] theorem nlsWeakTwoP_apply_zero (β γ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakTwoP β γ ψ w x 0 =
      β * iteratedDeriv 2 (w 0) x + γ * (Complex.normSq (ψ x) : ℂ) * w 0 x := by rfl

/-- Second component of `nlsWeakTwoP`. -/
@[simp] theorem nlsWeakTwoP_apply_one (β γ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakTwoP β γ ψ w x 1 = 0 := by rfl

/-- Pointwise commutator `[nlsWeakTwoL, nlsWeakTwoP] w`. -/
theorem nlsWeakTwo_commutator (α β γ : ℂ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    nlsWeakTwoL α ψ (fun i y ↦ nlsWeakTwoP β γ ψ w y i) x -
        nlsWeakTwoP β γ ψ (fun i y ↦ nlsWeakTwoL α ψ w y i) x =
      ![0, α * β * star (ψ x) * iteratedDeriv 2 (w 0) x +
        α * γ * (Complex.normSq (ψ x) : ℂ) * star (ψ x) * w 0 x] := by
  ext i; fin_cases i
  · simp
  · simp [nlsWeakTwoL_apply_one, nlsWeakTwoP_apply_zero, nlsWeakTwoP_apply_one]; ring

/-- Integration-by-parts identity reducing the weak Lax pairing for
`(nlsWeakTwoL α, nlsWeakTwoP β γ)` to an `L^2` pairing with `u : 𝓢(ℝ, ℂ)`. -/
theorem nlsWeakTwo_integral_eq (α β γ : ℂ)
    {ψ ψ_t : ℝ → ℂ} (hψ : MemComplexSobolevOneDim 2 ψ) (hψt : MemComplexSobolevOneDim 0 ψ_t)
    (u : 𝓢(ℝ, ℂ)) :
    ∫ y, (α * star (ψ_t y) * u y -
      Complex.I * (α * β * star (ψ y) * iteratedDeriv 2 (u : ℝ → ℂ) y +
        α * γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y) * u y)) =
    ∫ y, (α * star (ψ_t y) - Complex.I * α * β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y -
      Complex.I * α * γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) * u y := by
  have hcubic : MemComplexSobolevOneDim 0 (fun y ↦ (Complex.normSq (ψ y) : ℂ) * star (ψ y)) := by
    simpa [Function.comp_apply, map_mul, Complex.conj_ofReal] using
      (memComplexSobolevOneDim_normSq_mul (hψ.mono (by decide))).star
  have hu0 := u.memLp 2 MeasureTheory.volume
  have hi_pt : MeasureTheory.Integrable (fun y ↦ α * (starRingEnd ℂ ∘ ψ_t) y * u y)
      MeasureTheory.volume := by
    simpa [mul_assoc] using integrable_mul_fun (hψt.star.memLp.const_mul α) hu0
  have hi_disp : MeasureTheory.Integrable
      (fun y ↦ (Complex.I * α * β) * ((starRingEnd ℂ ∘ ψ) y * iteratedDeriv 2 (u : ℝ → ℂ) y))
      MeasureTheory.volume := by
    simpa [mul_assoc] using integrable_mul_fun (hψ.star.memLp.const_mul (Complex.I * α * β))
      (schwartz_iteratedDeriv_memLp 2 u)
  have hi_nl : MeasureTheory.Integrable
      (fun y ↦ (Complex.I * α * γ) * ((Complex.normSq (ψ y) : ℂ) * star (ψ y) * u y))
      MeasureTheory.volume := (integrable_mul_fun hcubic.memLp hu0).const_mul _
  have hi_d2 := integrable_mul_fun (hψ.star.iteratedDeriv 2).memLp hu0
  have hsplit : (fun y ↦ α * star (ψ_t y) * u y -
      Complex.I * (α * β * star (ψ y) * iteratedDeriv 2 (u : ℝ → ℂ) y +
        α * γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y) * u y)) =
      fun y ↦ α * (starRingEnd ℂ ∘ ψ_t) y * u y -
        ((Complex.I * α * β) * ((starRingEnd ℂ ∘ ψ) y * iteratedDeriv 2 (u : ℝ → ℂ) y) +
          (Complex.I * α * γ) * ((Complex.normSq (ψ y) : ℂ) * star (ψ y) * u y)) :=
    funext fun y ↦ by dsimp only [Function.comp_apply]; rw [← Complex.star_def]; ring
  rw [hsplit, MeasureTheory.integral_sub (f := fun y ↦ α * (starRingEnd ℂ ∘ ψ_t) y * u y)
        (g := fun y ↦ (Complex.I * α * β) * _ + (Complex.I * α * γ) * _) hi_pt (hi_disp.add hi_nl),
    MeasureTheory.integral_add (f := fun y ↦ (Complex.I * α * β) * _)
      (g := fun y ↦ (Complex.I * α * γ) * _) hi_disp hi_nl,
    MeasureTheory.integral_const_mul, integral_complex_mul_iteratedDeriv_two_schwartz hψ.star u,
    ← MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) (Complex.I * α * β),
    ← MeasureTheory.integral_add (f := fun y ↦ (Complex.I * α * β) * _)
      (g := fun y ↦ (Complex.I * α * γ) * _) (hi_d2.const_mul (Complex.I * α * β)) hi_nl,
    ← MeasureTheory.integral_sub (f := fun y ↦ α * (starRingEnd ℂ ∘ ψ_t) y * u y)
      (g := fun y ↦ (Complex.I * α * β) * _ + (Complex.I * α * γ) * _)
      hi_pt ((hi_d2.const_mul (Complex.I * α * β)).add hi_nl)]
  congr 1; ext y; dsimp only [Function.comp_apply]; rw [← Complex.star_def]; ring

/-- Conjugate-field form of `thm:weakNLS2`. -/
theorem nlsWeakTwo_reproduces_nls_conj {α : ℂ} (hα : α ≠ 0) (β γ : ℂ)
    {ψ ψ_t : ℝ → ℂ} (hψ : MemComplexSobolevOneDim 3 ψ) (hψt : MemComplexSobolevOneDim 0 ψ_t)
    (hweak : ∀ (u v : 𝓢(ℝ, ℂ)),
      ∫ x, (nlsWeakTwoL α ψ_t ![u, v] x 1 -
        Complex.I * (nlsWeakTwoL α ψ (fun i y ↦ nlsWeakTwoP β γ ψ ![u, v] y i) x 1 -
          nlsWeakTwoP β γ ψ (fun i y ↦ nlsWeakTwoL α ψ ![u, v] y i) x 1)) = 0)
    (x : ℝ) :
    -Complex.I * star (ψ_t x) =
      β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x +
        γ * (Complex.normSq (ψ x) : ℂ) * star (ψ x) := by
  have hcubic : MemComplexSobolevOneDim 0 (fun y ↦ (Complex.normSq (ψ y) : ℂ) * star (ψ y)) := by
    simpa [Function.comp_apply, map_mul, Complex.conj_ofReal] using
      (memComplexSobolevOneDim_normSq_mul (hψ.mono (by decide))).star
  have hzero : ∀ u : 𝓢(ℝ, ℂ),
      ∫ y, (-Complex.I * star (ψ_t y) - β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y -
        γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) * u y = 0 := fun u ↦ by
    have hw := hweak u 0
    have hcomm : ∀ y,
        nlsWeakTwoL α ψ (fun i z ↦ nlsWeakTwoP β γ ψ ![u, (0 : 𝓢(ℝ, ℂ))] z i) y 1 -
          nlsWeakTwoP β γ ψ (fun i z ↦ nlsWeakTwoL α ψ ![u, (0 : 𝓢(ℝ, ℂ))] z i) y 1 =
        α * β * star (ψ y) * iteratedDeriv 2 (u : ℝ → ℂ) y +
          α * γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y) * u y := fun y ↦ by
      simpa using congr_fun (nlsWeakTwo_commutator α β γ ψ ![u, (0 : 𝓢(ℝ, ℂ))] y) 1
    simp_rw [hcomm, nlsWeakTwoL_apply_one, Matrix.cons_val_zero] at hw
    rw [nlsWeakTwo_integral_eq α β γ (hψ.mono (by decide)) hψt u] at hw
    have hcomb :
        ∫ y, (-Complex.I * star (ψ_t y) - β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y -
          γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) * u y =
        (-Complex.I / α) *
          ∫ y, (α * star (ψ_t y) - Complex.I * α * β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y -
            Complex.I * α * γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) * u y := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext y; have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hα]; linear_combination (-β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y * u y -
        γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y) * u y) * hi2
    rw [hcomb, hw, mul_zero]
  have hcont : Continuous (fun y ↦ -Complex.I * star (ψ_t y) -
      β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y - γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) := by
    have hfun : (fun y ↦ -Complex.I * star (ψ_t y) -
        β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y - γ * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) =
        fun y ↦ (-Complex.I) * ((starRingEnd ℂ ∘ ψ_t) y) -
          β * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y -
          γ * ((Complex.normSq (ψ y) : ℂ) * star (ψ y)) := by
      ext y; dsimp only [Function.comp_apply]; rw [← Complex.star_def]; ring
    rw [hfun]
    have hstar2 : Continuous (iteratedDeriv 2 (starRingEnd ℂ ∘ ψ)) :=
      ((hψ.mono (by decide : 0 + 2 ≤ 3)).star.iteratedDeriv 2).continuous
    exact ((continuous_const.mul hψt.star.continuous).sub
      (continuous_const.mul hstar2)).sub (continuous_const.mul hcubic.continuous)
  linear_combination eq_zero_of_integral_schwartz_mul_eq_zero hcont hzero x

/-- Weak NLS Lax reproduction (`thm:weakNLS2`): for `ψ ∈ H^3(ℝ; ℂ)`,
`ψ_t ∈ L^2(ℝ; ℂ) ∩ C^0(ℝ; ℂ)`, `α ≠ 0`, and real parameters `β, γ : ℝ`, the weak Lax equation for
`(nlsWeakTwoL α, nlsWeakTwoP β γ)` reproduces `i ψ_t = β ψ_{xx} + γ |ψ|^2 ψ` everywhere. -/
theorem nlsWeakTwo_reproduces_nls {α : ℂ} (hα : α ≠ 0) (β γ : ℝ)
    {ψ ψ_t : ℝ → ℂ} (hψ : MemComplexSobolevOneDim 3 ψ) (hψt : MemComplexSobolevOneDim 0 ψ_t)
    (hweak : ∀ (u v : 𝓢(ℝ, ℂ)),
      ∫ x, (nlsWeakTwoL α ψ_t ![u, v] x 1 -
        Complex.I * (nlsWeakTwoL α ψ (fun i y ↦ nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ ![u, v] y i) x 1 -
          nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ (fun i y ↦ nlsWeakTwoL α ψ ![u, v] y i) x 1)) = 0)
    (x : ℝ) :
    Complex.I * ψ_t x =
      (β : ℂ) * iteratedDeriv 2 ψ x + (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x := by
  have hstar := congr_arg (starRingEnd ℂ)
    (nlsWeakTwo_reproduces_nls_conj hα (β : ℂ) (γ : ℂ) hψ hψt hweak x)
  rw [iteratedDeriv_two_star ((hψ.mono (by decide)).contDiff) x] at hstar
  simpa [map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal] using hstar

/-- Almost-everywhere form of `nlsWeakTwo_reproduces_nls`. -/
theorem nlsWeakTwo_reproduces_nls_ae {α : ℂ} (hα : α ≠ 0) (β γ : ℝ)
    {ψ ψ_t : ℝ → ℂ} (hψ : MemComplexSobolevOneDim 3 ψ) (hψt : MemComplexSobolevOneDim 0 ψ_t)
    (hweak : ∀ (u v : 𝓢(ℝ, ℂ)),
      ∫ x, (nlsWeakTwoL α ψ_t ![u, v] x 1 -
        Complex.I * (nlsWeakTwoL α ψ (fun i y ↦ nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ ![u, v] y i) x 1 -
          nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ (fun i y ↦ nlsWeakTwoL α ψ ![u, v] y i) x 1)) = 0) :
    ∀ᵐ x : ℝ, Complex.I * ψ_t x =
      (β : ℂ) * iteratedDeriv 2 ψ x + (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x :=
  Filter.Eventually.of_forall (nlsWeakTwo_reproduces_nls hα β γ hψ hψt hweak)

/-- Sign-negated parameterization of `nlsWeakTwo_reproduces_nls`
(`i ψ_t = -β ψ_{xx} - γ |ψ|^2 ψ`). -/
theorem nlsWeakTwo_reproduces_nls_neg {α : ℂ} (hα : α ≠ 0) (β γ : ℝ)
    {ψ ψ_t : ℝ → ℂ} (hψ : MemComplexSobolevOneDim 3 ψ) (hψt : MemComplexSobolevOneDim 0 ψ_t)
    (hweak : ∀ (u v : 𝓢(ℝ, ℂ)),
      ∫ x, (nlsWeakTwoL α ψ_t ![u, v] x 1 -
        Complex.I *
          (nlsWeakTwoL α ψ (fun i y ↦ nlsWeakTwoP (-(β : ℂ)) (-(γ : ℂ)) ψ ![u, v] y i) x 1 -
            nlsWeakTwoP (-(β : ℂ)) (-(γ : ℂ)) ψ (fun i y ↦ nlsWeakTwoL α ψ ![u, v] y i) x 1)) =
        0)
    (x : ℝ) :
    Complex.I * ψ_t x =
      -(β : ℂ) * iteratedDeriv 2 ψ x - (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x := by
  have h := nlsWeakTwo_reproduces_nls hα (-β) (-γ) hψ hψt (by simpa using hweak) x
  simpa [sub_eq_add_neg, neg_mul] using h

/-- Joint non-vacuity witness for `nlsWeakTwo_reproduces_nls` evaluated at the complex
Cauchy–Lorentz profile `complexCauchyProfile ∈ H^3(ℝ; ℂ)` with `α = 1`. -/
theorem nlsWeakTwo_reproduces_nls_cauchy (β γ : ℝ) :
    let ψ : ℝ → ℂ := complexCauchyProfile
    let ψ_t : ℝ → ℂ := fun x ↦ -Complex.I * ((β : ℂ) * iteratedDeriv 2 complexCauchyProfile x +
      (γ : ℂ) * (Complex.normSq (complexCauchyProfile x) : ℂ) * complexCauchyProfile x)
    MemComplexSobolevOneDim 3 ψ ∧ MemComplexSobolevOneDim 0 ψ_t ∧ ψ 0 = 1 ∧
      (∀ (u v : 𝓢(ℝ, ℂ)),
        ∫ x, (nlsWeakTwoL 1 ψ_t ![u, v] x 1 -
          Complex.I * (nlsWeakTwoL 1 ψ (fun i y ↦ nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ ![u, v] y i) x 1 -
            nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ (fun i y ↦ nlsWeakTwoL 1 ψ ![u, v] y i) x 1)) = 0) ∧
      (∀ x, Complex.I * ψ_t x =
        (β : ℂ) * iteratedDeriv 2 ψ x + (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x) := by
  dsimp only
  let ψ : ℝ → ℂ := complexCauchyProfile
  let ψ_t : ℝ → ℂ := fun x ↦ -Complex.I * ((β : ℂ) * iteratedDeriv 2 complexCauchyProfile x +
    (γ : ℂ) * (Complex.normSq (complexCauchyProfile x) : ℂ) * complexCauchyProfile x)
  have hψ : MemComplexSobolevOneDim 3 ψ := memComplexSobolevOneDim_complexCauchyProfile 3
  have hψ2 : MemComplexSobolevOneDim 2 ψ := hψ.mono (by decide)
  have hψd2 : MemComplexSobolevOneDim 0 (iteratedDeriv 2 ψ) := hψ2.iteratedDeriv 2
  have hcubic : MemComplexSobolevOneDim 0
      (fun x ↦ (Complex.normSq (ψ x) : ℂ) * ψ x) :=
    memComplexSobolevOneDim_normSq_mul (hψ.mono (by decide))
  have hψt : MemComplexSobolevOneDim 0 ψ_t := by
    have heq : ψ_t = fun x ↦ -Complex.I * ((β : ℂ) * iteratedDeriv 2 ψ x +
        (γ : ℂ) * ((Complex.normSq (ψ x) : ℂ) * ψ x)) := funext fun x ↦ by simp [ψ_t, ψ, mul_assoc]
    rw [heq]
    exact ((hψd2.const_mul (β : ℂ)).add (hcubic.const_mul (γ : ℂ))).const_mul (-Complex.I)
  have hweak : ∀ (u v : 𝓢(ℝ, ℂ)),
      ∫ x, (nlsWeakTwoL 1 ψ_t ![u, v] x 1 -
        Complex.I * (nlsWeakTwoL 1 ψ (fun i y ↦ nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ ![u, v] y i) x 1 -
          nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ (fun i y ↦ nlsWeakTwoL 1 ψ ![u, v] y i) x 1)) = 0 := by
    intro u v
    have hcomm : ∀ x,
        nlsWeakTwoL 1 ψ (fun i y ↦ nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ ![u, v] y i) x 1 -
          nlsWeakTwoP (β : ℂ) (γ : ℂ) ψ (fun i y ↦ nlsWeakTwoL 1 ψ ![u, v] y i) x 1 =
        1 * (β : ℂ) * star (ψ x) * iteratedDeriv 2 (u : ℝ → ℂ) x +
          1 * (γ : ℂ) * (Complex.normSq (ψ x) : ℂ) * star (ψ x) * u x := fun x ↦ by
      simpa using congr_fun (nlsWeakTwo_commutator 1 (β : ℂ) (γ : ℂ) ψ ![u, v] x) 1
    simp_rw [hcomm, nlsWeakTwoL_apply_one, Matrix.cons_val_zero]
    rw [nlsWeakTwo_integral_eq 1 (β : ℂ) (γ : ℂ) hψ2 hψt u]
    have hzero : (fun y ↦ (1 * star (ψ_t y) -
        Complex.I * 1 * (β : ℂ) * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y -
        Complex.I * 1 * (γ : ℂ) * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) * u y) =
        fun _ ↦ 0 := by
      ext y
      have hst : star (ψ_t y) = Complex.I * ((β : ℂ) * iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) y +
          (γ : ℂ) * (Complex.normSq (ψ y) : ℂ) * star (ψ y)) := by
        change (starRingEnd ℂ) (-Complex.I * ((β : ℂ) * iteratedDeriv 2 ψ y +
          (γ : ℂ) * (Complex.normSq (ψ y) : ℂ) * ψ y)) = _
        rw [map_mul, map_neg, Complex.conj_I, neg_neg, map_add, map_mul, map_mul, map_mul,
          iteratedDeriv_two_star hψ2.contDiff y]
        simp only [Complex.conj_ofReal]
        rfl
      rw [hst]; ring
    rw [hzero, MeasureTheory.integral_zero]
  exact ⟨hψ, hψt, complexCauchyProfile_zero, hweak,
    nlsWeakTwo_reproduces_nls one_ne_zero β γ hψ hψt hweak⟩

end

end

end Papers.arxiv_2503_00645
