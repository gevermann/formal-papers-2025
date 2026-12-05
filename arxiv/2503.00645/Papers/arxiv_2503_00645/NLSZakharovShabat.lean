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

public import Papers.arxiv_2503_00645.ComplexSobolev

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Classical Zakharov–Shabat Lax Pair and Focusing NLS Hamiltonian

Formalization of the classical Zakharov–Shabat Lax pair `(eq:ZakShab)` and focusing cubic
nonlinear Schrödinger Hamiltonian `(eq:NLS)`, `(eq:NLSHam)` in Section 5 of Adriazola, Zhu,
Kevrekidis, and Aceves, *Computer Assisted Discovery of Integrability via SILO: Sparse
Identification of Lax Operators* (`arXiv:2503.00645v1`), proved under standard Lean axioms:

1. Pointwise commutator components `zsLax_commutator_zero` and `zsLax_commutator_one` for
   `(zsLaxL, zsLaxP)`.
2. Reproduction of the focusing cubic NLS equation `i ψ_t = -ψ_{xx} + (2 / (p^2 - 1)) |ψ|^2 ψ`
   and its complex conjugate (`zsLax_reproduces_nls`, `zsLax_reproduces_nls_conj`), together
   with the exact plane-wave witness `zsLax_reproduces_nls_planeWave`.
3. Directional Fréchet derivative `hasDerivAt_nlsHamiltonian`, focusing gradient compatibility
   `nlsFocusingHamiltonian_eq_nls`, and Cauchy-profile witness `hasDerivAt_nlsHamiltonian_cauchy`.
-/

namespace Papers.arxiv_2503_00645

open scoped ContDiff SchwartzMap

public section

noncomputable section

private lemma hasDerivAt_mul_fun {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg

private lemma hasDerivAt_add_fun {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg

private lemma hasDerivAt_sub_fun {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg

private lemma hasDerivAt_const_mul_fun (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y ↦ c * f y) (c * f') x := hf.const_mul c

private lemma hasDerivAt_div_const_fun {f : ℝ → ℂ} {f' : ℂ} (c : ℂ) {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y ↦ f y / c) (f' / c) x := hf.div_const c

/-! ### 1. Classical Zakharov–Shabat Lax Pair (`eq:NLS`, `eq:ZakShab`) -/

/-- Spatial operator $L = i \mathrm{diag}(1+p, 1-p)\partial_x + \begin{pmatrix}0 & \psi^* \\
\psi & 0\end{pmatrix}$ of `(eq:ZakShab)`. -/
def zsLaxL (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![Complex.I * (1 + (p : ℂ)) * deriv (w 0) x + star (ψ x) * w 1 x,
    Complex.I * (1 - (p : ℂ)) * deriv (w 1) x + ψ x * w 0 x]

/-- Definitional formula for `zsLaxL`. -/
theorem zsLaxL_def (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    zsLaxL p ψ w x =
      ![Complex.I * (1 + (p : ℂ)) * deriv (w 0) x + star (ψ x) * w 1 x,
        Complex.I * (1 - (p : ℂ)) * deriv (w 1) x + ψ x * w 0 x] := by rfl

/-- First component of `zsLaxL`. -/
@[simp] theorem zsLaxL_apply_zero (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    zsLaxL p ψ w x 0 = Complex.I * (1 + (p : ℂ)) * deriv (w 0) x + star (ψ x) * w 1 x := by rfl

/-- Second component of `zsLaxL`. -/
@[simp] theorem zsLaxL_apply_one (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    zsLaxL p ψ w x 1 = Complex.I * (1 - (p : ℂ)) * deriv (w 1) x + ψ x * w 0 x := by rfl

/-- Temporal partner operator $P$ of `(eq:ZakShab)`. -/
def zsLaxP (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![-(p : ℂ) * iteratedDeriv 2 (w 0) x +
      ((Complex.normSq (ψ x) : ℂ) / (1 + (p : ℂ))) * w 0 x +
      Complex.I * deriv (starRingEnd ℂ ∘ ψ) x * w 1 x,
    -(p : ℂ) * iteratedDeriv 2 (w 1) x -
      Complex.I * deriv ψ x * w 0 x -
      ((Complex.normSq (ψ x) : ℂ) / (1 - (p : ℂ))) * w 1 x]

/-- Definitional formula for `zsLaxP`. -/
theorem zsLaxP_def (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    zsLaxP p ψ w x =
      ![-(p : ℂ) * iteratedDeriv 2 (w 0) x +
          ((Complex.normSq (ψ x) : ℂ) / (1 + (p : ℂ))) * w 0 x +
          Complex.I * deriv (starRingEnd ℂ ∘ ψ) x * w 1 x,
        -(p : ℂ) * iteratedDeriv 2 (w 1) x -
          Complex.I * deriv ψ x * w 0 x -
          ((Complex.normSq (ψ x) : ℂ) / (1 - (p : ℂ))) * w 1 x] := by rfl

/-- First component of `zsLaxP`. -/
@[simp] theorem zsLaxP_apply_zero (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    zsLaxP p ψ w x 0 = -(p : ℂ) * iteratedDeriv 2 (w 0) x +
      ((Complex.normSq (ψ x) : ℂ) / (1 + (p : ℂ))) * w 0 x +
      Complex.I * deriv (starRingEnd ℂ ∘ ψ) x * w 1 x := by rfl

/-- Second component of `zsLaxP`. -/
@[simp] theorem zsLaxP_apply_one (p : ℝ) (ψ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) :
    zsLaxP p ψ w x 1 = -(p : ℂ) * iteratedDeriv 2 (w 1) x -
      Complex.I * deriv ψ x * w 0 x -
      ((Complex.normSq (ψ x) : ℂ) / (1 - (p : ℂ))) * w 1 x := by rfl

/-- First component of the pointwise Zakharov–Shabat commutator `[L, P] w`. -/
theorem zsLax_commutator_zero {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    {w : Fin 2 → ℝ → ℂ} (hw0 : ContDiff ℝ 3 (w 0)) (hw1 : ContDiff ℝ 3 (w 1)) (x : ℝ) :
    zsLaxL p ψ (fun i y ↦ zsLaxP p ψ w y i) x 0 -
        zsLaxP p ψ (fun i y ↦ zsLaxL p ψ w y i) x 0 =
      (-iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x +
        (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * star (ψ x)) * w 1 x := by
  have hp_plus : (1 : ℂ) + (p : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + p ≠ 0 from fun h ↦ hpm1 (by linarith))
  have hp_minus : (1 : ℂ) - (p : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - p ≠ 0 from fun h ↦ hp1 (by linarith))
  have hψ_star : ContDiff ℝ 3 (starRingEnd ℂ ∘ ψ) := Complex.conjCLE.contDiff.comp hψ
  have hψ0 := hasDerivAt_iteratedDeriv_c hψ (by decide : 0 < 3) x
  have hψ1_star := hasDerivAt_iteratedDeriv_c hψ_star (by decide : 1 < 3) x
  have hw00 := hasDerivAt_iteratedDeriv_c hw0 (by decide : 0 < 3) x
  have hw01 := hasDerivAt_iteratedDeriv_c hw0 (by decide : 1 < 3) x
  have hw02 := hasDerivAt_iteratedDeriv_c hw0 (by decide : 2 < 3) x
  have hw10 := hasDerivAt_iteratedDeriv_c hw1 (by decide : 0 < 3) x
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.zero_add] at hψ0 hψ1_star hw00 hw01 hw10
  have hdP0 : deriv (fun y ↦ zsLaxP p ψ w y 0) x =
      -(p : ℂ) * iteratedDeriv (2 + 1) (w 0) x +
        ((deriv ψ x * star (ψ x) + ψ x * star (deriv ψ x)) / (1 + (p : ℂ)) * w 0 x +
          (Complex.normSq (ψ x) : ℂ) / (1 + (p : ℂ)) * deriv (w 0) x) +
        (Complex.I * iteratedDeriv (1 + 1) (starRingEnd ℂ ∘ ψ) x * w 1 x +
          Complex.I * deriv (starRingEnd ℂ ∘ ψ) x * deriv (w 1) x) := by
    simp only [zsLaxP_apply_zero]
    exact (hasDerivAt_add_fun
      (hasDerivAt_add_fun (hasDerivAt_const_mul_fun (-(p : ℂ)) hw02)
        (hasDerivAt_mul_fun (hasDerivAt_div_const_fun (1 + (p : ℂ)) (hasDerivAt_normSq hψ0)) hw00))
      (hasDerivAt_mul_fun (hasDerivAt_const_mul_fun Complex.I hψ1_star) hw10)).deriv
  have hdL0 : deriv (fun y ↦ zsLaxL p ψ w y 0) = fun y ↦
      Complex.I * (1 + (p : ℂ)) * iteratedDeriv 2 (w 0) y +
        (deriv (starRingEnd ℂ ∘ ψ) y * w 1 y + star (ψ y) * deriv (w 1) y) := by
    ext y
    have hy0 := hasDerivAt_iteratedDeriv_c hψ_star (by decide : 0 < 3) y
    have hw01y := hasDerivAt_iteratedDeriv_c hw0 (by decide : 1 < 3) y
    have hw10y := hasDerivAt_iteratedDeriv_c hw1 (by decide : 0 < 3) y
    simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.zero_add] at hy0 hw01y hw10y
    simp only [zsLaxL_apply_zero]
    exact (hasDerivAt_add_fun (hasDerivAt_const_mul_fun (Complex.I * (1 + (p : ℂ))) hw01y)
      (hasDerivAt_mul_fun hy0 hw10y)).deriv
  have hd2L0 : iteratedDeriv 2 (fun y ↦ zsLaxL p ψ w y 0) x =
      Complex.I * (1 + (p : ℂ)) * iteratedDeriv 3 (w 0) x +
        (iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x * w 1 x +
          deriv (starRingEnd ℂ ∘ ψ) x * deriv (w 1) x +
          (deriv (starRingEnd ℂ ∘ ψ) x * deriv (w 1) x +
            star (ψ x) * iteratedDeriv 2 (w 1) x)) := by
    have hψ0_star := hasDerivAt_iteratedDeriv_c hψ_star (by decide : 0 < 3) x
    have hw11 := hasDerivAt_iteratedDeriv_c hw1 (by decide : 1 < 3) x
    simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.zero_add] at hψ0_star hw11
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdL0]
    exact (hasDerivAt_add_fun (hasDerivAt_const_mul_fun (Complex.I * (1 + (p : ℂ))) hw02)
      (hasDerivAt_add_fun (hasDerivAt_mul_fun hψ1_star hw10)
        (hasDerivAt_mul_fun hψ0_star hw11))).deriv
  have hnorm : (Complex.normSq (ψ x) : ℂ) = ψ x * star (ψ x) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  have hstar_d : deriv (starRingEnd ℂ ∘ ψ) x = star (deriv ψ x) :=
    deriv_star_comp (hψ.differentiable (by decide) x)
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hp_sq : (p : ℂ) ^ 2 - 1 ≠ 0 := complex_sq_sub_one_ne_zero hp1 hpm1
  rw [zsLaxL_apply_zero, zsLaxP_apply_zero]
  rw [hdP0, hd2L0]
  simp only [zsLaxL_apply_zero, zsLaxL_apply_one, zsLaxP_apply_one]
  rw [hnorm, hstar_d]
  field_simp [hp_plus, hp_minus, hp_sq]; ring_nf; simp only [hi2]; ring

/-- Second component of the pointwise Zakharov–Shabat commutator `[L, P] w`. -/
theorem zsLax_commutator_one {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    {w : Fin 2 → ℝ → ℂ} (hw0 : ContDiff ℝ 3 (w 0)) (hw1 : ContDiff ℝ 3 (w 1)) (x : ℝ) :
    zsLaxL p ψ (fun i y ↦ zsLaxP p ψ w y i) x 1 -
        zsLaxP p ψ (fun i y ↦ zsLaxL p ψ w y i) x 1 =
      (iteratedDeriv 2 ψ x -
        (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * ψ x) * w 0 x := by
  have hp_plus : (1 : ℂ) + (p : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + p ≠ 0 from fun h ↦ hpm1 (by linarith))
  have hp_minus : (1 : ℂ) - (p : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - p ≠ 0 from fun h ↦ hp1 (by linarith))
  have hψ0 := hasDerivAt_iteratedDeriv_c hψ (by decide : 0 < 3) x
  have hψ1 := hasDerivAt_iteratedDeriv_c hψ (by decide : 1 < 3) x
  have hw00 := hasDerivAt_iteratedDeriv_c hw0 (by decide : 0 < 3) x
  have hw10 := hasDerivAt_iteratedDeriv_c hw1 (by decide : 0 < 3) x
  have hw11 := hasDerivAt_iteratedDeriv_c hw1 (by decide : 1 < 3) x
  have hw12 := hasDerivAt_iteratedDeriv_c hw1 (by decide : 2 < 3) x
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.zero_add] at hψ0 hψ1 hw00 hw10 hw11
  have hdP1 : deriv (fun y ↦ zsLaxP p ψ w y 1) x =
      -(p : ℂ) * iteratedDeriv (2 + 1) (w 1) x -
        (Complex.I * iteratedDeriv (1 + 1) ψ x * w 0 x + Complex.I * deriv ψ x * deriv (w 0) x) -
        ((deriv ψ x * star (ψ x) + ψ x * star (deriv ψ x)) / (1 - (p : ℂ)) * w 1 x +
          (Complex.normSq (ψ x) : ℂ) / (1 - (p : ℂ)) * deriv (w 1) x) := by
    simp only [zsLaxP_apply_one]
    exact (hasDerivAt_sub_fun
      (hasDerivAt_sub_fun (hasDerivAt_const_mul_fun (-(p : ℂ)) hw12)
        (hasDerivAt_mul_fun (hasDerivAt_const_mul_fun Complex.I hψ1) hw00))
      (hasDerivAt_mul_fun (hasDerivAt_div_const_fun (1 - (p : ℂ)) (hasDerivAt_normSq hψ0))
        hw10)).deriv
  have hdL1 : deriv (fun y ↦ zsLaxL p ψ w y 1) = fun y ↦
      Complex.I * (1 - (p : ℂ)) * iteratedDeriv 2 (w 1) y +
        (deriv ψ y * w 0 y + ψ y * deriv (w 0) y) := by
    ext y
    have hy0 := hasDerivAt_iteratedDeriv_c hψ (by decide : 0 < 3) y
    have hw11y := hasDerivAt_iteratedDeriv_c hw1 (by decide : 1 < 3) y
    have hw00y := hasDerivAt_iteratedDeriv_c hw0 (by decide : 0 < 3) y
    simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.zero_add] at hy0 hw11y hw00y
    simp only [zsLaxL_apply_one]
    exact (hasDerivAt_add_fun (hasDerivAt_const_mul_fun (Complex.I * (1 - (p : ℂ))) hw11y)
      (hasDerivAt_mul_fun hy0 hw00y)).deriv
  have hd2L1 : iteratedDeriv 2 (fun y ↦ zsLaxL p ψ w y 1) x =
      Complex.I * (1 - (p : ℂ)) * iteratedDeriv 3 (w 1) x +
        (iteratedDeriv 2 ψ x * w 0 x + deriv ψ x * deriv (w 0) x +
          (deriv ψ x * deriv (w 0) x + ψ x * iteratedDeriv 2 (w 0) x)) := by
    have hw01 := hasDerivAt_iteratedDeriv_c hw0 (by decide : 1 < 3) x
    simp only [iteratedDeriv_one] at hw01
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdL1]
    exact (hasDerivAt_add_fun (hasDerivAt_const_mul_fun (Complex.I * (1 - (p : ℂ))) hw12)
      (hasDerivAt_add_fun (hasDerivAt_mul_fun hψ1 hw00) (hasDerivAt_mul_fun hψ0 hw01))).deriv
  have hnorm : (Complex.normSq (ψ x) : ℂ) = ψ x * star (ψ x) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  have hstar_d : deriv (starRingEnd ℂ ∘ ψ) x = star (deriv ψ x) :=
    deriv_star_comp (hψ.differentiable (by decide) x)
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hp_sq : (p : ℂ) ^ 2 - 1 ≠ 0 := complex_sq_sub_one_ne_zero hp1 hpm1
  rw [zsLaxL_apply_one, zsLaxP_apply_one]
  rw [hdP1, hd2L1]
  simp only [zsLaxL_apply_zero, zsLaxL_apply_one, zsLaxP_apply_zero]
  rw [hnorm, hstar_d]
  field_simp [hp_plus, hp_minus, hp_sq]; ring_nf; simp only [hi2]; ring

/-- Zakharov–Shabat Lax equation `∂_t L = i [L, P]` reproduces `i ψ_t = -ψ_{xx} +
(2 / (p^2 - 1)) |ψ|^2 ψ` `(eq:NLS)`. -/
theorem zsLax_reproduces_nls {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1)
    {ψ ψ_t : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    (hlax : ∀ (w : Fin 2 → ℝ → ℂ), ContDiff ℝ 3 (w 0) → ContDiff ℝ 3 (w 1) → ∀ x,
      ![star (ψ_t x) * w 1 x, ψ_t x * w 0 x] =
        fun i ↦ Complex.I * (zsLaxL p ψ (fun j y ↦ zsLaxP p ψ w y j) x i -
          zsLaxP p ψ (fun j y ↦ zsLaxL p ψ w y j) x i))
    (x : ℝ) :
    Complex.I * ψ_t x =
      -iteratedDeriv 2 ψ x + (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * ψ x := by
  have h1 := congr_fun (hlax ![fun _ ↦ 1, fun _ ↦ 0] contDiff_const contDiff_const x) 1
  rw [zsLax_commutator_one hp1 hpm1 hψ contDiff_const contDiff_const x] at h1
  change ψ_t x * (1 : ℂ) = Complex.I *
    ((iteratedDeriv 2 ψ x -
      (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * ψ x) * (1 : ℂ)) at h1
  rw [mul_one, mul_one] at h1
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [h1]; linear_combination
    (iteratedDeriv 2 ψ x - (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * ψ x) * hi2

/-- Conjugate NLS equation `-i ψ_t^* = -ψ_{xx}^* + (2 / (p^2 - 1)) |ψ|^2 ψ^*` from the first
component of the Zakharov–Shabat Lax equation. -/
theorem zsLax_reproduces_nls_conj {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1)
    {ψ ψ_t : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    (hlax : ∀ (w : Fin 2 → ℝ → ℂ), ContDiff ℝ 3 (w 0) → ContDiff ℝ 3 (w 1) → ∀ x,
      ![star (ψ_t x) * w 1 x, ψ_t x * w 0 x] =
        fun i ↦ Complex.I * (zsLaxL p ψ (fun j y ↦ zsLaxP p ψ w y j) x i -
          zsLaxP p ψ (fun j y ↦ zsLaxL p ψ w y j) x i))
    (x : ℝ) :
    -Complex.I * star (ψ_t x) =
      -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x +
        (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * star (ψ x) := by
  have h0 := congr_fun (hlax ![fun _ ↦ 0, fun _ ↦ 1] contDiff_const contDiff_const x) 0
  rw [zsLax_commutator_zero hp1 hpm1 hψ contDiff_const contDiff_const x] at h0
  change star (ψ_t x) * (1 : ℂ) = Complex.I *
    ((-iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x +
      (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * star (ψ x)) * (1 : ℂ)) at h0
  rw [mul_one, mul_one] at h0
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [h0]; linear_combination (iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x -
    (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * star (ψ x)) * hi2

/-- Non-vacuity witness for `zsLax_reproduces_nls`: the exact plane wave
`ψ(t, x) = exp(i (x + (2 / (1 - p^2) - 1) t))` satisfies `ContDiff ℝ 3` and the full
Zakharov–Shabat Lax operator identity for all `w` at every `(t, x)`. -/
theorem zsLax_reproduces_nls_planeWave {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1) (t x : ℝ) :
    let freq : ℝ := 2 / (1 - p ^ 2) - 1
    let ψ : ℝ → ℝ → ℂ := fun s y ↦ Complex.exp (Complex.I * ((y + freq * s : ℝ) : ℂ))
    let ψ_t : ℝ → ℝ → ℂ := fun s y ↦ Complex.I * (freq : ℂ) * ψ s y
    ContDiff ℝ 3 (ψ t) ∧
      (∀ (w : Fin 2 → ℝ → ℂ), ContDiff ℝ 3 (w 0) → ContDiff ℝ 3 (w 1) → ∀ y,
        ![star (ψ_t t y) * w 1 y, ψ_t t y * w 0 y] =
          fun i ↦ Complex.I * (zsLaxL p (ψ t) (fun j z ↦ zsLaxP p (ψ t) w z j) y i -
            zsLaxP p (ψ t) (fun j z ↦ zsLaxL p (ψ t) w z j) y i)) ∧
      (Complex.I * ψ_t t x =
        -iteratedDeriv 2 (ψ t) x +
          (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ t x) : ℂ) * ψ t x) := by
  dsimp only
  let freq : ℝ := 2 / (1 - p ^ 2) - 1
  let ψ : ℝ → ℝ → ℂ := fun s y ↦ Complex.exp (Complex.I * ((y + freq * s : ℝ) : ℂ))
  let ψ_t : ℝ → ℝ → ℂ := fun s y ↦ Complex.I * (freq : ℂ) * ψ s y
  have hψ_cd : ContDiff ℝ 3 (ψ t) :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)))
  have hd1 : ∀ y : ℝ, HasDerivAt (ψ t) (Complex.I * ψ t y) y := fun y ↦ by
    have haff : HasDerivAt (fun z : ℝ ↦ Complex.I * ((z + freq * t : ℝ) : ℂ)) Complex.I y := by
      simpa using ((hasDerivAt_id y).add_const (freq * t)).ofReal_comp.const_mul Complex.I
    simpa [ψ, Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_exp _).scomp y haff
  have hd2 : ∀ y : ℝ, iteratedDeriv 2 (ψ t) y = -ψ t y := fun y ↦ by
    have hfun : deriv (ψ t) = fun z ↦ Complex.I * ψ t z := funext fun z ↦ (hd1 z).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
    have hd : HasDerivAt (fun z ↦ Complex.I * ψ t z) (Complex.I * (Complex.I * ψ t y)) y :=
      (hd1 y).const_mul Complex.I
    rw [hd.deriv]
    linear_combination ψ t y * Complex.I_sq
  have hnorm : ∀ y : ℝ, (Complex.normSq (ψ t y) : ℂ) = 1 := fun y ↦ by
    have hnz : ‖ψ t y‖ = 1 := by
      dsimp only [ψ]
      rw [mul_comm Complex.I]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [Complex.normSq_eq_norm_sq, hnz, one_pow, Complex.ofReal_one]
  have hp_sq : (p : ℂ) ^ 2 - 1 ≠ 0 := complex_sq_sub_one_ne_zero hp1 hpm1
  have h1p_sq : (1 : ℂ) - (p : ℂ) ^ 2 ≠ 0 := fun h ↦ hp_sq (by linear_combination -h)
  have hfreq_eq : -(freq : ℂ) = 1 + 2 / ((p : ℂ) ^ 2 - 1) := by
    dsimp only [freq]; push_cast; field_simp [hp_sq, h1p_sq]; ring
  have hpde : ∀ y : ℝ, Complex.I * ψ_t t y =
      -iteratedDeriv 2 (ψ t) y +
        (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ t y) : ℂ) * ψ t y := fun y ↦ by
    rw [hd2 y, hnorm y]
    dsimp only [ψ_t]
    linear_combination (freq : ℂ) * ψ t y * Complex.I_sq + ψ t y * hfreq_eq
  have hlax : ∀ (w : Fin 2 → ℝ → ℂ), ContDiff ℝ 3 (w 0) → ContDiff ℝ 3 (w 1) → ∀ y,
      ![star (ψ_t t y) * w 1 y, ψ_t t y * w 0 y] =
        fun i ↦ Complex.I * (zsLaxL p (ψ t) (fun j z ↦ zsLaxP p (ψ t) w z j) y i -
          zsLaxP p (ψ t) (fun j z ↦ zsLaxL p (ψ t) w z j) y i) := by
    intro w hw0 hw1 y
    ext i; fin_cases i
    · change star (ψ_t t y) * w 1 y =
        Complex.I * (zsLaxL p (ψ t) (fun j z ↦ zsLaxP p (ψ t) w z j) y 0 -
          zsLaxP p (ψ t) (fun j z ↦ zsLaxL p (ψ t) w z j) y 0)
      rw [zsLax_commutator_zero hp1 hpm1 hψ_cd hw0 hw1 y]
      have hc := congr_arg (starRingEnd ℂ) (hpde y)
      simp only [map_add, map_mul, map_neg, map_div₀, map_sub, map_pow, map_ofNat, map_one,
        Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def, hnorm y, mul_one] at hc
      rw [← iteratedDeriv_two_star (hψ_cd.of_le (by decide)) y] at hc
      have hpc : -Complex.I * star (ψ_t t y) =
          -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ t) y +
            (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ t y) : ℂ) * star (ψ t y) := by
        rw [hnorm y, mul_one]
        exact hc
      have hdiv : star (ψ_t t y) =
          Complex.I * (-iteratedDeriv 2 (starRingEnd ℂ ∘ ψ t) y +
            (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ t y) : ℂ) * star (ψ t y)) := by
        have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination Complex.I * hpc + star (ψ_t t y) * hi2
      rw [hdiv]
      ring
    · change ψ_t t y * w 0 y =
        Complex.I * (zsLaxL p (ψ t) (fun j z ↦ zsLaxP p (ψ t) w z j) y 1 -
          zsLaxP p (ψ t) (fun j z ↦ zsLaxL p (ψ t) w z j) y 1)
      rw [zsLax_commutator_one hp1 hpm1 hψ_cd hw0 hw1 y]
      have hdiv : ψ_t t y = Complex.I * (iteratedDeriv 2 (ψ t) y -
          (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ t y) : ℂ) * ψ t y) := by
        have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -Complex.I * hpde y + ψ_t t y * hi2
      rw [hdiv]
      ring
  exact ⟨hψ_cd, hlax, zsLax_reproduces_nls hp1 hpm1 hψ_cd hlax x⟩

/-! ### 2. Focusing NLS Hamiltonian and First Variation (`eq:NLSHam`) -/

/-- NLS Hamiltonian functional `H[ψ] = ∫ (|ψ_x|^2 + c |ψ|^4) dx` (`eq:NLSHam` uses `c`
for the quartic potential coefficient). -/
def nlsHamiltonian (c : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  ∫ x : ℝ, (‖deriv ψ x‖ ^ 2 + c * (Complex.normSq (ψ x)) ^ 2)

/-- Definitional formula for `nlsHamiltonian`. -/
theorem nlsHamiltonian_def (c : ℝ) (ψ : ℝ → ℂ) :
    nlsHamiltonian c ψ = ∫ x : ℝ, (‖deriv ψ x‖ ^ 2 + c * (Complex.normSq (ψ x)) ^ 2) := by rfl

/-- Evaluation formula for `nlsHamiltonian`. -/
@[simp]
theorem nlsHamiltonian_apply (c : ℝ) (ψ : ℝ → ℂ) :
    nlsHamiltonian c ψ = ∫ x : ℝ, (‖deriv ψ x‖ ^ 2 + c * (Complex.normSq (ψ x)) ^ 2) := by rfl

/-- Focusing NLS Hamiltonian `H[ψ] = ∫ (|ψ_x|^2 + (1 / (p^2 - 1)) |ψ|^4) dx` compatible with
`eq:NLS` (`main.tex:640, 645, 661`). -/
def nlsFocusingHamiltonian (p : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  nlsHamiltonian (1 / (p ^ 2 - 1)) ψ

/-- Definitional formula for `nlsFocusingHamiltonian`. -/
theorem nlsFocusingHamiltonian_def (p : ℝ) (ψ : ℝ → ℂ) :
    nlsFocusingHamiltonian p ψ = nlsHamiltonian (1 / (p ^ 2 - 1)) ψ := by rfl

/-- Evaluation formula for `nlsFocusingHamiltonian`. -/
@[simp]
theorem nlsFocusingHamiltonian_apply (p : ℝ) (ψ : ℝ → ℂ) :
    nlsFocusingHamiltonian p ψ = nlsHamiltonian (1 / (p ^ 2 - 1)) ψ := by rfl

/-- Variational gradient `δH/δψ^* = -ψ_{xx} + 2 c |ψ|^2 ψ` of `nlsHamiltonian c`. -/
def nlsHamiltonianGradConj (c : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -iteratedDeriv 2 ψ x + 2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x

/-- Definitional formula for `nlsHamiltonianGradConj`. -/
theorem nlsHamiltonianGradConj_def (c : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    nlsHamiltonianGradConj c ψ x =
      -iteratedDeriv 2 ψ x + 2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x := by rfl

/-- Pointwise evaluation formula for `nlsHamiltonianGradConj`. -/
@[simp]
theorem nlsHamiltonianGradConj_apply (c : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    nlsHamiltonianGradConj c ψ x =
      -iteratedDeriv 2 ψ x + 2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x := by rfl

/-- Conjugate variational gradient `δH/δψ = -ψ_{xx}^* + 2 c |ψ|^2 ψ^*` of `nlsHamiltonian c`. -/
def nlsHamiltonianGrad (c : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x + 2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * star (ψ x)

/-- Definitional formula for `nlsHamiltonianGrad`. -/
theorem nlsHamiltonianGrad_def (c : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    nlsHamiltonianGrad c ψ x =
      -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x +
        2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * star (ψ x) := by rfl

/-- Pointwise evaluation formula for `nlsHamiltonianGrad`. -/
@[simp]
theorem nlsHamiltonianGrad_apply (c : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    nlsHamiltonianGrad c ψ x =
      -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x +
        2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * star (ψ x) := by rfl

/-- Directional (Fréchet) derivative of `nlsHamiltonian c` at `ψ ∈ H^2(ℝ; ℂ)` along
`η ∈ 𝓢(ℝ, ℂ)` (`main.tex:647, 661-662`). -/
theorem hasDerivAt_nlsHamiltonian (c : ℝ) {ψ : ℝ → ℂ} (hψ : MemComplexSobolevOneDim 2 ψ)
    (η : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun s : ℝ ↦ nlsHamiltonian c (fun x ↦ ψ x + (s : ℂ) * η x))
      (∫ x : ℝ, (nlsHamiltonianGradConj c ψ x * star (η x) +
        nlsHamiltonianGrad c ψ x * η x).re) 0 := by
  have hψ1 : MemComplexSobolevOneDim 1 ψ := hψ.mono (by decide)
  have hη_sob : MemComplexSobolevOneDim 2 (η : ℝ → ℂ) := memComplexSobolevOneDim_schwartz 2 η
  have hη1 : MemComplexSobolevOneDim 1 (η : ℝ → ℂ) := hη_sob.mono (by decide)
  have hψ_lp : MeasureTheory.MemLp ψ 2 MeasureTheory.volume := hψ.memLp
  have hψ'_lp : MeasureTheory.MemLp (deriv ψ) 2 MeasureTheory.volume := hψ.deriv.memLp
  have hη_lp : MeasureTheory.MemLp (η : ℝ → ℂ) 2 MeasureTheory.volume := hη_sob.memLp
  have hη'_lp : MeasureTheory.MemLp (deriv (η : ℝ → ℂ)) 2 MeasureTheory.volume :=
    hη_sob.deriv.memLp
  have hN0_lp : MeasureTheory.MemLp (fun x ↦ Complex.normSq (ψ x)) 2 MeasureTheory.volume :=
    memLp_two_normSq_of_memComplexSobolev hψ1
  have hN2_lp : MeasureTheory.MemLp (fun x ↦ Complex.normSq (η x)) 2 MeasureTheory.volume :=
    memLp_two_normSq_of_memComplexSobolev hη1
  have hN1_lp : MeasureTheory.MemLp (fun x ↦ 2 * (ψ x * star (η x)).re) 2 MeasureTheory.volume := by
    obtain ⟨M, hM⟩ := hψ1.bddAbove_range_norm le_rfl
    have hbdd : BddAbove (Set.range fun x ↦ |2 * (ψ x).re|) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm (ψ x)).trans (hM ⟨x, rfl⟩)) two_pos.le
    have hbdd_im : BddAbove (Set.range fun x ↦ |2 * (ψ x).im|) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm (ψ x)).trans (hM ⟨x, rfl⟩)) two_pos.le
    have h1 := TauCeti.memLp_two_mul_of_bdd_memLp_two
      (continuous_const.mul (Complex.continuous_re.comp hψ.continuous)).aestronglyMeasurable
      hbdd hη_sob.re_memSobolev.memLp
    have h2 := TauCeti.memLp_two_mul_of_bdd_memLp_two
      (continuous_const.mul (Complex.continuous_im.comp hψ.continuous)).aestronglyMeasurable
      hbdd_im hη_sob.im_memSobolev.memLp
    have heq : (fun x ↦ 2 * (ψ x * star (η x)).re) =
        fun x ↦ (2 * (ψ x).re) * (η x).re + (2 * (ψ x).im) * (η x).im := funext fun x ↦ by
      simp [Complex.mul_re]; ring
    rw [heq]
    exact h1.add h2
  have hi_k0 : MeasureTheory.Integrable (fun x ↦ ‖deriv ψ x‖ ^ 2) MeasureTheory.volume := by
    have heq : (fun x ↦ ‖deriv ψ x‖ ^ 2) = fun x ↦ ‖deriv ψ x‖ * ‖deriv ψ x‖ :=
      funext fun x ↦ sq _
    rw [heq]; exact hψ'_lp.norm.integrable_mul hψ'_lp.norm
  have hi_k1 : MeasureTheory.Integrable (fun x ↦ 2 * (deriv ψ x * star (deriv (η : ℝ → ℂ) x)).re)
      MeasureTheory.volume :=
    (integrable_mul_re_of_memLp hψ'_lp hη'_lp).const_mul 2
  have hi_k2 : MeasureTheory.Integrable (fun x ↦ ‖deriv (η : ℝ → ℂ) x‖ ^ 2)
      MeasureTheory.volume := by
    have heq : (fun x ↦ ‖deriv (η : ℝ → ℂ) x‖ ^ 2) =
        fun x ↦ ‖deriv (η : ℝ → ℂ) x‖ * ‖deriv (η : ℝ → ℂ) x‖ := funext fun x ↦ sq _
    rw [heq]; exact hη'_lp.norm.integrable_mul hη'_lp.norm
  have hi_p0 : MeasureTheory.Integrable (fun x ↦ (Complex.normSq (ψ x)) ^ 2)
      MeasureTheory.volume := by
    have heq : (fun x ↦ (Complex.normSq (ψ x)) ^ 2) =
        fun x ↦ Complex.normSq (ψ x) * Complex.normSq (ψ x) := funext fun x ↦ sq _
    rw [heq]; exact hN0_lp.integrable_mul hN0_lp
  have hi_p1 : MeasureTheory.Integrable
      (fun x ↦ 2 * Complex.normSq (ψ x) * (2 * (ψ x * star (η x)).re)) MeasureTheory.volume := by
    have hmul : MeasureTheory.Integrable
        (fun x ↦ 2 * (Complex.normSq (ψ x) * (2 * (ψ x * star (η x)).re)))
        MeasureTheory.volume :=
      (hN0_lp.integrable_mul hN1_lp).const_mul 2
    simpa only [mul_assoc] using hmul
  have hi_p2 : MeasureTheory.Integrable
      (fun x ↦ (2 * (ψ x * star (η x)).re) ^ 2 +
        2 * Complex.normSq (ψ x) * Complex.normSq (η x)) MeasureTheory.volume := by
    have ha : MeasureTheory.Integrable (fun x ↦ (2 * (ψ x * star (η x)).re) ^ 2)
        MeasureTheory.volume := by
      have heq : (fun x ↦ (2 * (ψ x * star (η x)).re) ^ 2) =
          fun x ↦ (2 * (ψ x * star (η x)).re) * (2 * (ψ x * star (η x)).re) := funext fun x ↦ sq _
      rw [heq]; exact hN1_lp.integrable_mul hN1_lp
    have hb : MeasureTheory.Integrable (fun x ↦ 2 * Complex.normSq (ψ x) * Complex.normSq (η x))
        MeasureTheory.volume := by
      have hmul : MeasureTheory.Integrable
          (fun x ↦ 2 * (Complex.normSq (ψ x) * Complex.normSq (η x))) MeasureTheory.volume :=
        (hN0_lp.integrable_mul hN2_lp).const_mul 2
      simpa only [mul_assoc] using hmul
    exact ha.add hb
  have hi_p3 : MeasureTheory.Integrable
      (fun x ↦ 2 * (2 * (ψ x * star (η x)).re) * Complex.normSq (η x)) MeasureTheory.volume := by
    have hmul : MeasureTheory.Integrable
        (fun x ↦ 2 * ((2 * (ψ x * star (η x)).re) * Complex.normSq (η x))) MeasureTheory.volume :=
      (hN1_lp.integrable_mul hN2_lp).const_mul 2
    simpa only [mul_assoc] using hmul
  have hi_p4 : MeasureTheory.Integrable (fun x ↦ (Complex.normSq (η x)) ^ 2)
      MeasureTheory.volume := by
    have heq : (fun x ↦ (Complex.normSq (η x)) ^ 2) =
        fun x ↦ Complex.normSq (η x) * Complex.normSq (η x) := funext fun x ↦ sq _
    rw [heq]; exact hN2_lp.integrable_mul hN2_lp
  let A0 : ℝ → ℝ := fun x ↦ ‖deriv ψ x‖ ^ 2 + c * (Complex.normSq (ψ x)) ^ 2
  let A1 : ℝ → ℝ := fun x ↦ 2 * (deriv ψ x * star (deriv (η : ℝ → ℂ) x)).re +
    c * (2 * Complex.normSq (ψ x) * (2 * (ψ x * star (η x)).re))
  let A2 : ℝ → ℝ := fun x ↦ ‖deriv (η : ℝ → ℂ) x‖ ^ 2 +
    c * ((2 * (ψ x * star (η x)).re) ^ 2 + 2 * Complex.normSq (ψ x) * Complex.normSq (η x))
  let A3 : ℝ → ℝ := fun x ↦ c * (2 * (2 * (ψ x * star (η x)).re) * Complex.normSq (η x))
  let A4 : ℝ → ℝ := fun x ↦ c * (Complex.normSq (η x)) ^ 2
  have hA0 : MeasureTheory.Integrable A0 MeasureTheory.volume := hi_k0.add (hi_p0.const_mul c)
  have hA1 : MeasureTheory.Integrable A1 MeasureTheory.volume := hi_k1.add (hi_p1.const_mul c)
  have hA2 : MeasureTheory.Integrable A2 MeasureTheory.volume := hi_k2.add (hi_p2.const_mul c)
  have hA3 : MeasureTheory.Integrable A3 MeasureTheory.volume := hi_p3.const_mul c
  have hA4 : MeasureTheory.Integrable A4 MeasureTheory.volume := hi_p4.const_mul c
  have hpoly : ∀ s : ℝ, nlsHamiltonian c (fun x ↦ ψ x + (s : ℂ) * η x) =
      (∫ x, A0 x) + s * (∫ x, A1 x) + s ^ 2 * (∫ x, A2 x) +
        s ^ 3 * (∫ x, A3 x) + s ^ 4 * (∫ x, A4 x) := by
    intro s
    have hderiv : ∀ x : ℝ, deriv (fun y ↦ ψ y + (s : ℂ) * η y) x =
        deriv ψ x + (s : ℂ) * deriv (η : ℝ → ℂ) x := fun x ↦ by
      have h1 := (hψ1.differentiable le_rfl x).hasDerivAt
      have h2 := ((hη1.differentiable le_rfl x).hasDerivAt).const_mul (s : ℂ)
      exact (h1.add h2).deriv
    have hfun : (fun x : ℝ ↦ ‖deriv (fun y ↦ ψ y + (s : ℂ) * η y) x‖ ^ 2 +
        c * (Complex.normSq (ψ x + (s : ℂ) * η x)) ^ 2) =
        fun x ↦ A0 x + s * A1 x + s ^ 2 * A2 x + s ^ 3 * A3 x + s ^ 4 * A4 x := by
      ext x
      dsimp only [A0, A1, A2, A3, A4]
      rw [hderiv x, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq (deriv ψ x),
        ← Complex.normSq_eq_norm_sq (deriv (η : ℝ → ℂ) x),
        normSq_add_real_mul, normSq_add_real_mul]
      ring
    have hA1s : (∫ x, s * A1 x) = s * ∫ x, A1 x := MeasureTheory.integral_const_mul _ _
    have hA2s : (∫ x, s ^ 2 * A2 x) = s ^ 2 * ∫ x, A2 x := MeasureTheory.integral_const_mul _ _
    have hA3s : (∫ x, s ^ 3 * A3 x) = s ^ 3 * ∫ x, A3 x := MeasureTheory.integral_const_mul _ _
    have hA4s : (∫ x, s ^ 4 * A4 x) = s ^ 4 * ∫ x, A4 x := MeasureTheory.integral_const_mul _ _
    rw [nlsHamiltonian_apply, hfun,
      MeasureTheory.integral_add (f := fun x ↦ A0 x + s * A1 x + s ^ 2 * A2 x + s ^ 3 * A3 x)
        (g := fun x ↦ s ^ 4 * A4 x)
        (((hA0.add (hA1.const_mul s)).add (hA2.const_mul (s ^ 2))).add (hA3.const_mul (s ^ 3)))
        (hA4.const_mul (s ^ 4)),
      MeasureTheory.integral_add (f := fun x ↦ A0 x + s * A1 x + s ^ 2 * A2 x)
        (g := fun x ↦ s ^ 3 * A3 x)
        ((hA0.add (hA1.const_mul s)).add (hA2.const_mul (s ^ 2))) (hA3.const_mul (s ^ 3)),
      MeasureTheory.integral_add (f := fun x ↦ A0 x + s * A1 x) (g := fun x ↦ s ^ 2 * A2 x)
        (hA0.add (hA1.const_mul s)) (hA2.const_mul (s ^ 2)),
      MeasureTheory.integral_add (f := fun x ↦ A0 x) (g := fun x ↦ s * A1 x)
        hA0 (hA1.const_mul s),
      hA1s, hA2s, hA3s, hA4s]
  have hd_poly : HasDerivAt
      (fun s : ℝ ↦ (∫ x, A0 x) + s * (∫ x, A1 x) + s ^ 2 * (∫ x, A2 x) +
        s ^ 3 * (∫ x, A3 x) + s ^ 4 * (∫ x, A4 x)) (∫ x, A1 x) 0 := by
    have h0 := hasDerivAt_const (0 : ℝ) (∫ x, A0 x)
    have h1 := (hasDerivAt_id (0 : ℝ)).mul_const (∫ x, A1 x)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, A2 x)
    have h3 := (hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ x, A3 x)
    have h4 := (hasDerivAt_pow 4 (0 : ℝ)).mul_const (∫ x, A4 x)
    refine ((((h0.add h1).add h2).add h3).add h4).congr_deriv ?_
    simp
  have hibp_c : (∫ x : ℝ, deriv ψ x * star (deriv (η : ℝ → ℂ) x)) =
      ∫ x : ℝ, -iteratedDeriv 2 ψ x * star (η x) := by
    let ηStar : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) η
    have hds : ∀ x : ℝ, deriv (ηStar : ℝ → ℂ) x = star (deriv (η : ℝ → ℂ) x) := fun x ↦
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (η.differentiable x).hasDerivAt).deriv
    have h1 := integral_complex_mul_deriv_schwartz hψ.deriv ηStar
    have heq1 : (fun x : ℝ ↦ deriv ψ x * star (deriv (η : ℝ → ℂ) x)) =
        fun x ↦ deriv ψ x * deriv (ηStar : ℝ → ℂ) x := funext fun x ↦ by rw [hds x]
    have heq2 : (fun x : ℝ ↦ -iteratedDeriv 2 ψ x * star (η x)) =
        fun x ↦ -(deriv (deriv ψ) x * (ηStar : ℝ → ℂ) x) := funext fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; dsimp only [ηStar]; simp
    rw [heq1, h1, heq2, MeasureTheory.integral_neg]
  have hint_eq : (∫ x : ℝ, A1 x) = ∫ x : ℝ,
      (nlsHamiltonianGradConj c ψ x * star (η x) + nlsHamiltonianGrad c ψ x * η x).re := by
    have hkin_c : MeasureTheory.Integrable (fun x ↦ deriv ψ x * star (deriv (η : ℝ → ℂ) x))
        MeasureTheory.volume :=
      hψ'_lp.integrable_mul (memLp_star hη'_lp)
    have hlap_c : MeasureTheory.Integrable (fun x ↦ -iteratedDeriv 2 ψ x * star (η x))
        MeasureTheory.volume :=
      ((hψ.iteratedDeriv 2).memLp.neg).integrable_mul (memLp_star hη_lp)
    have hibp_re : (∫ x : ℝ, 2 * (deriv ψ x * star (deriv (η : ℝ → ℂ) x)).re) =
        ∫ x : ℝ, 2 * (-iteratedDeriv 2 ψ x * star (η x)).re := by
      have hre1 : (∫ x : ℝ, (deriv ψ x * star (deriv (η : ℝ → ℂ) x)).re) =
          Complex.reCLM (∫ x : ℝ, deriv ψ x * star (deriv (η : ℝ → ℂ) x)) := by
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hkin_c
      have hre2 : (∫ x : ℝ, (-iteratedDeriv 2 ψ x * star (η x)).re) =
          Complex.reCLM (∫ x : ℝ, -iteratedDeriv 2 ψ x * star (η x)) := by
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hlap_c
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hre1, hre2, hibp_c]
    have hlhs_1 : MeasureTheory.Integrable (fun x ↦ 2 * (-iteratedDeriv 2 ψ x * star (η x)).re)
        MeasureTheory.volume := (Complex.reCLM.integrable_comp hlap_c).const_mul 2
    have hpot_re : (fun x : ℝ ↦ c * (2 * Complex.normSq (ψ x) * (2 * (ψ x * star (η x)).re))) =
        fun x ↦ 2 * (2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x * star (η x)).re := by
      ext x
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hpot_int : MeasureTheory.Integrable
        (fun x ↦ 2 * (2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x * star (η x)).re)
        MeasureTheory.volume := by
      rw [← hpot_re]; exact hi_p1.const_mul c
    have hconj_eq : ∀ x : ℝ,
        (-iteratedDeriv 2 ψ x * star (η x)).re +
          (2 * (c : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x * star (η x)).re =
        (nlsHamiltonianGradConj c ψ x * star (η x)).re := fun x ↦ by
      simp only [nlsHamiltonianGradConj_apply, add_mul, Complex.add_re, neg_mul]
    have hgrad_re : ∀ x : ℝ,
        2 * (nlsHamiltonianGradConj c ψ x * star (η x)).re =
        (nlsHamiltonianGradConj c ψ x * star (η x) + nlsHamiltonianGrad c ψ x * η x).re := by
      intro x
      have hstar_id : nlsHamiltonianGrad c ψ x * η x =
          star (nlsHamiltonianGradConj c ψ x * star (η x)) := by
        rw [nlsHamiltonianGrad_apply, nlsHamiltonianGradConj_apply]
        simp only [Complex.star_def, map_mul, map_add, map_neg, map_ofNat,
          Complex.conj_ofReal, Complex.conj_conj]
        rw [iteratedDeriv_two_star hψ.contDiff x, Complex.star_def]
      rw [hstar_id, Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    dsimp only [A1]
    rw [MeasureTheory.integral_add hi_k1 (hi_p1.const_mul c), hibp_re, hpot_re,
      ← MeasureTheory.integral_add hlhs_1 hpot_int]
    congr 1; ext x
    rw [← mul_add, hconj_eq x, hgrad_re x]
  rw [← hint_eq]
  exact hd_poly.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly)

/-- Focusing Hamiltonian compatibility (`main.tex:640, 645, 661`): for `p ≠ ±1`, the
variational gradients of `nlsFocusingHamiltonian p` equal the RHS of `eq:NLS` and its
conjugate. -/
theorem nlsFocusingHamiltonian_eq_nls {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1)
    (ψ : ℝ → ℂ) (x : ℝ) :
    nlsHamiltonianGradConj (1 / (p ^ 2 - 1)) ψ x =
        -iteratedDeriv 2 ψ x +
          (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (ψ x) : ℂ) * ψ x ∧
      nlsHamiltonianGrad (1 / (p ^ 2 - 1)) ψ x =
        -iteratedDeriv 2 (starRingEnd ℂ ∘ ψ) x -
          (2 / (1 - (p : ℂ) ^ 2)) * (Complex.normSq (ψ x) : ℂ) * star (ψ x) := by
  have hp_sq : (p : ℂ) ^ 2 - 1 ≠ 0 := complex_sq_sub_one_ne_zero hp1 hpm1
  have h1p_sq : (1 : ℂ) - (p : ℂ) ^ 2 ≠ 0 := fun h ↦ hp_sq (by linear_combination -h)
  simp only [nlsHamiltonianGradConj_apply, nlsHamiltonianGrad_apply, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_pow]
  refine ⟨?_, ?_⟩
  · field_simp [hp_sq]
  · field_simp [hp_sq, h1p_sq]
    ring

/-- Non-vacuity witness for `hasDerivAt_nlsHamiltonian` and `nlsFocusingHamiltonian_eq_nls`
evaluated at the complex Cauchy–Lorentz profile `complexCauchyProfile ∈ H^2(ℝ; ℂ)` with
`complexCauchyProfile 0 = 1`. -/
theorem hasDerivAt_nlsHamiltonian_cauchy {p : ℝ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1)
    (η : 𝓢(ℝ, ℂ)) (x : ℝ) :
    MemComplexSobolevOneDim 2 complexCauchyProfile ∧
      complexCauchyProfile 0 = 1 ∧
      HasDerivAt
        (fun s : ℝ ↦
          nlsFocusingHamiltonian p (fun y ↦ complexCauchyProfile y + (s : ℂ) * η y))
        (∫ y : ℝ, (nlsHamiltonianGradConj (1 / (p ^ 2 - 1)) complexCauchyProfile y * star (η y) +
          nlsHamiltonianGrad (1 / (p ^ 2 - 1)) complexCauchyProfile y * η y).re) 0 ∧
      (nlsHamiltonianGradConj (1 / (p ^ 2 - 1)) complexCauchyProfile x =
          -iteratedDeriv 2 complexCauchyProfile x +
            (2 / ((p : ℂ) ^ 2 - 1)) * (Complex.normSq (complexCauchyProfile x) : ℂ) *
              complexCauchyProfile x ∧
        nlsHamiltonianGrad (1 / (p ^ 2 - 1)) complexCauchyProfile x =
          -iteratedDeriv 2 (starRingEnd ℂ ∘ complexCauchyProfile) x -
            (2 / (1 - (p : ℂ) ^ 2)) * (Complex.normSq (complexCauchyProfile x) : ℂ) *
              star (complexCauchyProfile x)) := by
  have hψ := memComplexSobolevOneDim_complexCauchyProfile 2
  refine ⟨hψ, complexCauchyProfile_zero, ?_,
    nlsFocusingHamiltonian_eq_nls hp1 hpm1 complexCauchyProfile x⟩
  simp_rw [nlsFocusingHamiltonian_def]
  exact hasDerivAt_nlsHamiltonian (1 / (p ^ 2 - 1)) hψ η

end

end

end Papers.arxiv_2503_00645
