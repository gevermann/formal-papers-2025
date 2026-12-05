module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.Polynomials

import Mathlib.Algebra.Polynomial.Div

/-!
# Second-Kind Integral Formula and Finite-Rank Nevanlinna Approximants

This module continues Section 1 and Section 2 of `arXiv:2510.04690` (`besz10.tex`):

1. Exact polynomial divided difference `polyDivDiff` and the integral representation of
   $q_n(z)$ for all $\mu \in V(a, b)$ and $z \in \mathbb{C}$.
2. Finite-rank Nevanlinna polynomial approximants `nevAn`, `nevBn`, `nevCn`, `nevDn`,
   Proposition `thm:An-Dn` (Christoffel–Darboux determinant identities via discrete Green's
   identity), the determinant identity $A_n D_n - B_n C_n = 1$, symmetry/composition laws across
   three spectral parameters, and the finite discrete variation-of-parameters formulas for $p_n$
   and $q_n$.

## Main declarations

* `Papers.arxiv_2510_04690.polyDivDiff`,
  `Papers.arxiv_2510_04690.secondKindPoly_aeval_eq_integral`: integral formula for $q_n(z)$.
* `Papers.arxiv_2510_04690.nevAn`, `Papers.arxiv_2510_04690.nevBn`,
  `Papers.arxiv_2510_04690.nevCn`, `Papers.arxiv_2510_04690.nevDn`: finite Nevanlinna
  approximants, determinant $= 1$, composition identities, and Proposition `thm:An-Dn`.
* `Papers.arxiv_2510_04690.orthoPoly_aeval_eq_sum`,
  `Papers.arxiv_2510_04690.secondKindPoly_aeval_eq_sum`: discrete variation-of-parameters
  identities used for locally uniform $L^2$-estimates in `Operators`.

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 1 (`besz10.tex:111-115`): `secondKindPoly_aeval_eq_integral`,
  `secondKindPoly_aeval_eq_integral_div`.
* Proposition `thm:An-Dn` (`besz10.tex:262-279`): `nevAn_eq_det`, `nevBn_eq_det`, `nevCn_eq_det`,
  `nevDn_eq_det`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial

/-! ### Exact Divided Difference and Integral Representation of $q_n(z)$ -/

/-- Exact polynomial divided difference $(P(X) - P(z)) / (X - z) \in \mathbb{C}[X]$, avoiding
division-by-zero artifacts at $x = z$. -/
def polyDivDiff (P : ℂ[X]) (z : ℂ) : ℂ[X] :=
  (P - C (P.eval z)) /ₘ (X - C z)

lemma polyDivDiff_def (P : ℂ[X]) (z : ℂ) :
    polyDivDiff P z = (P - C (P.eval z)) /ₘ (X - C z) := by
  rfl

theorem X_sub_C_mul_polyDivDiff (P : ℂ[X]) (z : ℂ) :
    (X - C z) * polyDivDiff P z = P - C (P.eval z) := by
  have hrem : (P - C (P.eval z)) %ₘ (X - C z) = 0 := by
    rw [modByMonic_X_sub_C_eq_C_eval, eval_sub, eval_C, sub_self, map_zero]
  have hdiv := modByMonic_add_div (P - C (P.eval z)) (X - C z)
  rw [hrem, zero_add, ← polyDivDiff_def] at hdiv
  exact hdiv

theorem eval_polyDivDiff_ne {P : ℂ[X]} {z x : ℂ} (hxz : x ≠ z) :
    (polyDivDiff P z).eval x = (P.eval z - P.eval x) / (z - x) := by
  have h := congrArg (eval x) (X_sub_C_mul_polyDivDiff P z)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  have hne' : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  rw [eq_div_iff hne']
  linear_combination -h

private lemma integrable_eval_complex_of_mem_momentSet {a b : ℕ → ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) (Q : ℂ[X]) :
    Integrable (fun x : ℝ ↦ Q.eval (x : ℂ)) μ := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ => simpa only [eval_add, Pi.add_def] using ih₁.add ih₂
  | monomial n c =>
    have hpow : (fun x : ℝ ↦ (monomial n c).eval (x : ℂ)) = fun x : ℝ ↦ c * ((x ^ n : ℝ) : ℂ) := by
      ext x; simp [eval_monomial]
    rw [hpow]
    exact (((mem_momentSet_iff.mp hμ).integrable_pow n).ofReal).const_mul c

private lemma integral_orthoPoly_eq_zero_of_succ {a : ℕ → ℝ} {b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) :
    ∫ x : ℝ, ((orthoPoly a b (n + 1)).map (algebraMap ℝ ℂ)).eval (x : ℂ) ∂μ = 0 := by
  have h1 : ∀ x : ℝ, ((orthoPoly a b (n + 1)).map (algebraMap ℝ ℂ)).eval (x : ℂ) =
      Complex.ofRealCLM ((orthoPoly a b (n + 1)).eval x * (orthoPoly a b 0).eval x) := fun x ↦ by
    change ((orthoPoly a b (n + 1)).map (algebraMap ℝ ℂ)).eval (x : ℂ) =
      (((orthoPoly a b (n + 1)).eval x * (orthoPoly a b 0).eval x : ℝ) : ℂ)
    rw [eval_map, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval₂_hom, Complex.coe_algebraMap,
      orthoPoly_zero, eval_one, mul_one]
  have hint : Integrable
      (fun x : ℝ ↦ (orthoPoly a b (n + 1)).eval x * (orthoPoly a b 0).eval x) μ := by
    simpa only [eval_mul] using
      (integral_eval_eq_favardFunctional_of_mem_momentSet hμ
        (orthoPoly a b (n + 1) * orthoPoly a b 0)).1
  simp_rw [h1]
  rw [Complex.ofRealCLM.integral_comp_comm hint,
    integral_orthoPoly_mul_orthoPoly ha hμ (n + 1) 0, ite_eq_right (Nat.succ_ne_zero n),
    map_zero]

/-- Integral representation of $q_n(z)$ (`besz10.tex:113`) for all $\mu \in V(a, b)$ and
$z \in \mathbb{C}$, via the exact polynomial divided difference `polyDivDiff`. -/
theorem secondKindPoly_aeval_eq_integral {a : ℕ → ℝ} {b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) (z : ℂ) :
    aeval z (secondKindPoly a b n) =
      ∫ x : ℝ, (polyDivDiff ((orthoPoly a b n).map (algebraMap ℝ ℂ)) z).eval (x : ℂ) ∂μ := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  induction n using Nat.twoStepInduction with
  | zero =>
    have hdd : polyDivDiff ((orthoPoly a b 0).map (algebraMap ℝ ℂ)) z = 0 := by
      refine mul_left_cancel₀ (X_sub_C_ne_zero z) ?_
      rw [X_sub_C_mul_polyDivDiff, orthoPoly_zero, Polynomial.map_one, eval_one, map_one,
        sub_self, mul_zero]
    rw [hdd]
    simp
  | one =>
    have hdd : polyDivDiff ((orthoPoly a b 1).map (algebraMap ℝ ℂ)) z = C ((a 0)⁻¹ : ℂ) := by
      refine mul_left_cancel₀ (X_sub_C_ne_zero z) ?_
      rw [X_sub_C_mul_polyDivDiff, orthoPoly_one]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Complex.coe_algebraMap, eval_mul, eval_C, eval_sub, eval_X, map_sub, map_mul]
      push_cast
      ring
    have := isProbabilityMeasure_of_mem_momentSet hμ
    rw [hdd]
    simp [secondKindPoly_one, aeval_C]
  | more k ih0 ih1 =>
    let Pn : ℕ → ℂ[X] := fun m ↦ (orthoPoly a b m).map (algebraMap ℝ ℂ)
    have hrec_P : C (a (k + 1) : ℂ) * Pn (k + 2) =
        (X - C (b (k + 1) : ℂ)) * Pn (k + 1) - C (a k : ℂ) * Pn k := by
      have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (orthoPoly_threeTerm_succ b ha0 k)
      simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add, Polynomial.map_C,
        Complex.coe_algebraMap] at h
      change X * Pn (k + 1) =
        C (a (k + 1) : ℂ) * Pn (k + 2) + C (b (k + 1) : ℂ) * Pn (k + 1) + C (a k : ℂ) * Pn k at h
      linear_combination (norm := ring) -h
    have hev_P : (a (k + 1) : ℂ) * (Pn (k + 2)).eval z =
        ((X - C (b (k + 1) : ℂ)) * Pn (k + 1) - C (a k : ℂ) * Pn k).eval z := by
      simpa only [eval_mul, eval_C] using congrArg (eval z) hrec_P
    have hdiv_rec : C (a (k + 1) : ℂ) * polyDivDiff (Pn (k + 2)) z =
        (C z - C (b (k + 1) : ℂ)) * polyDivDiff (Pn (k + 1)) z + Pn (k + 1) -
          C (a k : ℂ) * polyDivDiff (Pn k) z := by
      refine mul_left_cancel₀ (X_sub_C_ne_zero z) ?_
      have hpoly : C (a (k + 1) : ℂ) * (Pn (k + 2) - C ((Pn (k + 2)).eval z)) =
          (C z - C (b (k + 1) : ℂ)) * (Pn (k + 1) - C ((Pn (k + 1)).eval z)) +
            (X - C z) * Pn (k + 1) -
            C (a k : ℂ) * (Pn k - C ((Pn k).eval z)) := by
        rw [mul_sub, ← map_mul C, hrec_P, hev_P]
        simp only [eval_sub, eval_mul, eval_X, eval_C, map_sub, map_mul]
        ring
      calc (X - C z) * (C (a (k + 1) : ℂ) * polyDivDiff (Pn (k + 2)) z)
          = C (a (k + 1) : ℂ) * ((X - C z) * polyDivDiff (Pn (k + 2)) z) := by ring
        _ = C (a (k + 1) : ℂ) * (Pn (k + 2) - C ((Pn (k + 2)).eval z)) := by
            rw [X_sub_C_mul_polyDivDiff]
        _ = (C z - C (b (k + 1) : ℂ)) * ((X - C z) * polyDivDiff (Pn (k + 1)) z) +
              (X - C z) * Pn (k + 1) -
              C (a k : ℂ) * ((X - C z) * polyDivDiff (Pn k) z) := by
            rw [hpoly, X_sub_C_mul_polyDivDiff, X_sub_C_mul_polyDivDiff]
        _ = (X - C z) * ((C z - C (b (k + 1) : ℂ)) * polyDivDiff (Pn (k + 1)) z + Pn (k + 1) -
              C (a k : ℂ) * polyDivDiff (Pn k) z) := by
            ring
    have hint1 := integrable_eval_complex_of_mem_momentSet hμ (polyDivDiff (Pn (k + 1)) z)
    have hintP := integrable_eval_complex_of_mem_momentSet hμ (Pn (k + 1))
    have hint0 := integrable_eval_complex_of_mem_momentSet hμ (polyDivDiff (Pn k) z)
    have hInt := congrArg (fun Q : ℂ[X] ↦ ∫ x : ℝ, Q.eval (x : ℂ) ∂μ) hdiv_rec
    have hL : ∫ x : ℝ, (C (a (k + 1) : ℂ) * polyDivDiff (Pn (k + 2)) z).eval (x : ℂ) ∂μ =
        (a (k + 1) : ℂ) *
          ∫ x : ℝ, (polyDivDiff (Pn (k + 2)) z).eval (x : ℂ) ∂μ := by
      simp_rw [eval_mul, eval_C, integral_const_mul]
    have hterm1 : Integrable (fun x : ℝ ↦
        (z - (b (k + 1) : ℂ)) * (polyDivDiff (Pn (k + 1)) z).eval (x : ℂ)) μ :=
      hint1.const_mul _
    have hterm3 : Integrable (fun x : ℝ ↦
        (a k : ℂ) * (polyDivDiff (Pn k) z).eval (x : ℂ)) μ :=
      hint0.const_mul _
    have hR_eq : (fun x : ℝ ↦ ((C z - C (b (k + 1) : ℂ)) * polyDivDiff (Pn (k + 1)) z + Pn (k + 1) -
        C (a k : ℂ) * polyDivDiff (Pn k) z).eval (x : ℂ)) =
        fun x : ℝ ↦ (z - (b (k + 1) : ℂ)) * (polyDivDiff (Pn (k + 1)) z).eval (x : ℂ) +
          (Pn (k + 1)).eval (x : ℂ) - (a k : ℂ) * (polyDivDiff (Pn k) z).eval (x : ℂ) := by
      ext x; simp [eval_sub, eval_add, eval_mul, eval_C]
    have hterm12 : Integrable (fun x : ℝ ↦
        (z - (b (k + 1) : ℂ)) * (polyDivDiff (Pn (k + 1)) z).eval (x : ℂ) +
          (Pn (k + 1)).eval (x : ℂ)) μ :=
      hterm1.add hintP
    have hR : ∫ x : ℝ, ((C z - C (b (k + 1) : ℂ)) * polyDivDiff (Pn (k + 1)) z + Pn (k + 1) -
          C (a k : ℂ) * polyDivDiff (Pn k) z).eval (x : ℂ) ∂μ =
        (z - (b (k + 1) : ℂ)) * aeval z (secondKindPoly a b (k + 1)) -
          (a k : ℂ) * aeval z (secondKindPoly a b k) := by
      rw [hR_eq, integral_sub hterm12 hterm3, integral_add hterm1 hintP,
        integral_const_mul, integral_const_mul, integral_orthoPoly_eq_zero_of_succ ha hμ k,
        add_zero, ← ih1, ← ih0]
    rw [hL, hR] at hInt
    have hq_rec := congrArg (aeval z) (secondKindPoly_add_two a b k)
    simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, mul_one, Complex.ofReal_inv] at hq_rec
    rw [hq_rec]
    have ha_ne : (a (k + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha0 (k + 1))
    rw [← div_eq_inv_mul]
    exact (eq_div_of_mul_eq ha_ne (by rw [mul_comm, hInt])).symm

/-- For nonreal $z \in \mathbb{C} \setminus \mathbb{R}$, $q_n(z)$ is given literally by
$\int_{\mathbb{R}} \frac{p_n(z) - p_n(x)}{z - x}\,d\mu(x)$. -/
theorem secondKindPoly_aeval_eq_integral_div {a : ℕ → ℝ} {b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    aeval z (secondKindPoly a b n) =
      ∫ x : ℝ, (aeval z (orthoPoly a b n) - (((orthoPoly a b n).eval x : ℝ) : ℂ)) /
        (z - (x : ℂ)) ∂μ := by
  rw [secondKindPoly_aeval_eq_integral ha hμ n z]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hxz : (x : ℂ) ≠ z := fun h ↦ hz (by simpa using congrArg Complex.im h.symm)
  rw [eval_polyDivDiff_ne hxz]
  congr 2
  · simp [Polynomial.aeval_def, Polynomial.eval_map]
  · rw [eval_map, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval₂_hom, Complex.coe_algebraMap]

/-! ### Finite-Rank Nevanlinna Approximants and Proposition `thm:An-Dn` -/

/-- Finite-rank Nevanlinna approximant $A_n(u, v) = (u - v) \sum_{k=0}^n q_k(u) q_k(v)$. -/
def nevAn (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) : ℂ :=
  (u - v) * ∑ k ∈ Finset.range (n + 1), aeval u (secondKindPoly a b k) *
    aeval v (secondKindPoly a b k)

/-- Finite-rank Nevanlinna approximant $B_n(u, v) = -1 + (u - v) \sum_{k=0}^n p_k(u) q_k(v)$. -/
def nevBn (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) : ℂ :=
  -1 + (u - v) * ∑ k ∈ Finset.range (n + 1), aeval u (orthoPoly a b k) *
    aeval v (secondKindPoly a b k)

/-- Finite-rank Nevanlinna approximant $C_n(u, v) = 1 + (u - v) \sum_{k=0}^n q_k(u) p_k(v)$. -/
def nevCn (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) : ℂ :=
  1 + (u - v) * ∑ k ∈ Finset.range (n + 1), aeval u (secondKindPoly a b k) *
    aeval v (orthoPoly a b k)

/-- Finite-rank Nevanlinna approximant $D_n(u, v) = (u - v) \sum_{k=0}^n p_k(u) p_k(v)$. -/
def nevDn (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) : ℂ :=
  (u - v) * ∑ k ∈ Finset.range (n + 1), aeval u (orthoPoly a b k) *
    aeval v (orthoPoly a b k)

lemma nevAn_def (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevAn a b n u v = (u - v) * ∑ k ∈ Finset.range (n + 1),
      aeval u (secondKindPoly a b k) * aeval v (secondKindPoly a b k) := by rfl

lemma nevBn_def (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevBn a b n u v = -1 + (u - v) * ∑ k ∈ Finset.range (n + 1),
      aeval u (orthoPoly a b k) * aeval v (secondKindPoly a b k) := by rfl

lemma nevCn_def (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevCn a b n u v = 1 + (u - v) * ∑ k ∈ Finset.range (n + 1),
      aeval u (secondKindPoly a b k) * aeval v (orthoPoly a b k) := by rfl

lemma nevDn_def (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevDn a b n u v = (u - v) * ∑ k ∈ Finset.range (n + 1),
      aeval u (orthoPoly a b k) * aeval v (orthoPoly a b k) := by rfl

@[simp] lemma nevAn_self (a b : ℕ → ℝ) (n : ℕ) (u : ℂ) : nevAn a b n u u = 0 := by
  simp [nevAn_def]

@[simp] lemma nevBn_self (a b : ℕ → ℝ) (n : ℕ) (u : ℂ) : nevBn a b n u u = -1 := by
  simp [nevBn_def]

@[simp] lemma nevCn_self (a b : ℕ → ℝ) (n : ℕ) (u : ℂ) : nevCn a b n u u = 1 := by
  simp [nevCn_def]

@[simp] lemma nevDn_self (a b : ℕ → ℝ) (n : ℕ) (u : ℂ) : nevDn a b n u u = 0 := by
  simp [nevDn_def]

theorem nevAn_swap (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevAn a b n v u = -nevAn a b n u v := by
  rw [nevAn_def, nevAn_def]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      aeval v (secondKindPoly a b k) * aeval u (secondKindPoly a b k) =
      ∑ k ∈ Finset.range (n + 1),
        aeval u (secondKindPoly a b k) * aeval v (secondKindPoly a b k) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]
  ring

theorem nevDn_swap (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevDn a b n v u = -nevDn a b n u v := by
  rw [nevDn_def, nevDn_def]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      aeval v (orthoPoly a b k) * aeval u (orthoPoly a b k) =
      ∑ k ∈ Finset.range (n + 1),
        aeval u (orthoPoly a b k) * aeval v (orthoPoly a b k) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]
  ring

theorem nevBn_swap (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevBn a b n v u = -nevCn a b n u v := by
  simp only [nevBn_def, nevCn_def]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      aeval v (orthoPoly a b k) * aeval u (secondKindPoly a b k) =
      ∑ k ∈ Finset.range (n + 1),
        aeval u (secondKindPoly a b k) * aeval v (orthoPoly a b k) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]
  ring

theorem nevCn_swap (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevCn a b n v u = -nevBn a b n u v := by
  linear_combination nevBn_swap a b n v u

private lemma aeval_orthoPoly_conj (a b : ℕ → ℝ) (n : ℕ) (u : ℂ) :
    aeval (star u) (orthoPoly a b n) = star (aeval u (orthoPoly a b n)) := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]

private lemma aeval_secondKindPoly_conj (a b : ℕ → ℝ) (n : ℕ) (u : ℂ) :
    aeval (star u) (secondKindPoly a b n) = star (aeval u (secondKindPoly a b n)) := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]

theorem nevAn_conj (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevAn a b n (star u) (star v) = star (nevAn a b n u v) := by
  rw [nevAn_def, nevAn_def]
  simp only [star_sub, star_mul, star_sum, aeval_secondKindPoly_conj]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem nevBn_conj (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevBn a b n (star u) (star v) = star (nevBn a b n u v) := by
  rw [nevBn_def, nevBn_def]
  simp only [star_add, star_neg, star_one, star_sub, star_mul, star_sum, aeval_orthoPoly_conj,
    aeval_secondKindPoly_conj]
  congr 1
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem nevCn_conj (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevCn a b n (star u) (star v) = star (nevCn a b n u v) := by
  rw [nevCn_def, nevCn_def]
  simp only [star_add, star_one, star_sub, star_mul, star_sum, aeval_orthoPoly_conj,
    aeval_secondKindPoly_conj]
  congr 1
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem nevDn_conj (a b : ℕ → ℝ) (n : ℕ) (u v : ℂ) :
    nevDn a b n (star u) (star v) = star (nevDn a b n u v) := by
  rw [nevDn_def, nevDn_def]
  simp only [star_sub, star_mul, star_sum, aeval_orthoPoly_conj]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Proposition `thm:An-Dn` (part 1)**: $A_n(u, v) = a_n (q_{n+1}(u) q_n(v) - q_n(u) q_{n+1}(v))$.
-/
theorem nevAn_eq_det {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u v : ℂ) :
    nevAn a b n u v = (a n : ℂ) *
      (aeval u (secondKindPoly a b (n + 1)) * aeval v (secondKindPoly a b n) -
        aeval u (secondKindPoly a b n) * aeval v (secondKindPoly a b (n + 1))) := by
  have hgreen := JacobiOperator.sum_halfLineFormalDiff_sub a b
    (fun k ↦ aeval u (secondKindPoly a b k))
    (fun k ↦ aeval v (secondKindPoly a b k)) n
  have hlhs : ∑ k ∈ Finset.range (n + 1),
      (aeval u (secondKindPoly a b k) *
          JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval v (secondKindPoly a b j)) k -
        JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval u (secondKindPoly a b j)) k *
          aeval v (secondKindPoly a b k)) = -nevAn a b n u v := by
    have hrw : -nevAn a b n u v = (v - u) * ∑ k ∈ Finset.range (n + 1),
        aeval u (secondKindPoly a b k) * aeval v (secondKindPoly a b k) := by
      rw [nevAn_def]; ring
    rw [hrw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [halfLineFormalDiff_secondKindPoly b ha v k, halfLineFormalDiff_secondKindPoly b ha u k]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte, zero_add]; ring
  rw [hlhs, JacobiOperator.halfLineWronskian_apply] at hgreen
  linear_combination (norm := ring) -hgreen

/-- **Proposition `thm:An-Dn` (part 2)**: $B_n(u, v) = a_n (p_{n+1}(u) q_n(v) - p_n(u) q_{n+1}(v))$.
-/
theorem nevBn_eq_det {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u v : ℂ) :
    nevBn a b n u v = (a n : ℂ) *
      (aeval u (orthoPoly a b (n + 1)) * aeval v (secondKindPoly a b n) -
        aeval u (orthoPoly a b n) * aeval v (secondKindPoly a b (n + 1))) := by
  have hgreen := JacobiOperator.sum_halfLineFormalDiff_sub a b
    (fun k ↦ aeval u (orthoPoly a b k))
    (fun k ↦ aeval v (secondKindPoly a b k)) n
  have hlhs : ∑ k ∈ Finset.range (n + 1),
      (aeval u (orthoPoly a b k) *
          JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval v (secondKindPoly a b j)) k -
        JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval u (orthoPoly a b j)) k *
          aeval v (secondKindPoly a b k)) = -nevBn a b n u v := by
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (aeval u (orthoPoly a b k) *
            JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval v (secondKindPoly a b j)) k -
          JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval u (orthoPoly a b j)) k *
            aeval v (secondKindPoly a b k)) =
        ∑ k ∈ Finset.range (n + 1), ((if k = 0 then (1 : ℂ) else 0) +
          (v - u) * (aeval u (orthoPoly a b k) * aeval v (secondKindPoly a b k))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [halfLineFormalDiff_secondKindPoly b ha v k, halfLineFormalDiff_orthoPoly b ha u k]
      by_cases hk : k = 0
      · subst hk; simp [orthoPoly_zero]
      · simp only [hk, ↓reduceIte, zero_add]; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' _ 0,
      ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos n)), ← Finset.mul_sum, nevBn_def]
    ring
  rw [hlhs, JacobiOperator.halfLineWronskian_apply] at hgreen
  linear_combination (norm := ring) -hgreen

/-- **Proposition `thm:An-Dn` (part 3)**: $C_n(u, v) = a_n (q_{n+1}(u) p_n(v) - q_n(u) p_{n+1}(v))$.
-/
theorem nevCn_eq_det {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u v : ℂ) :
    nevCn a b n u v = (a n : ℂ) *
      (aeval u (secondKindPoly a b (n + 1)) * aeval v (orthoPoly a b n) -
        aeval u (secondKindPoly a b n) * aeval v (orthoPoly a b (n + 1))) := by
  have h := nevBn_eq_det b ha n v u
  rw [nevBn_swap] at h
  linear_combination (norm := ring) -h

/-- **Proposition `thm:An-Dn` (part 4)**: $D_n(u, v) = a_n (p_{n+1}(u) p_n(v) - p_n(u) p_{n+1}(v))$.
-/
theorem nevDn_eq_det {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u v : ℂ) :
    nevDn a b n u v = (a n : ℂ) *
      (aeval u (orthoPoly a b (n + 1)) * aeval v (orthoPoly a b n) -
        aeval u (orthoPoly a b n) * aeval v (orthoPoly a b (n + 1))) := by
  have hgreen := JacobiOperator.sum_halfLineFormalDiff_sub a b
    (fun k ↦ aeval u (orthoPoly a b k))
    (fun k ↦ aeval v (orthoPoly a b k)) n
  have hlhs : ∑ k ∈ Finset.range (n + 1),
      (aeval u (orthoPoly a b k) *
          JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval v (orthoPoly a b j)) k -
        JacobiOperator.halfLineFormalDiff a b (fun j ↦ aeval u (orthoPoly a b j)) k *
          aeval v (orthoPoly a b k)) = -nevDn a b n u v := by
    have hrw : -nevDn a b n u v = (v - u) * ∑ k ∈ Finset.range (n + 1),
        aeval u (orthoPoly a b k) * aeval v (orthoPoly a b k) := by
      rw [nevDn_def]; ring
    rw [hrw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [halfLineFormalDiff_orthoPoly b ha v k, halfLineFormalDiff_orthoPoly b ha u k]
    ring
  rw [hlhs, JacobiOperator.halfLineWronskian_apply] at hgreen
  linear_combination (norm := ring) -hgreen

/-- Finite-rank Liouville–Ostrogradsky Wronskian identity:
$a_n (q_{n+1}(u) p_n(u) - q_n(u) p_{n+1}(u)) = 1$. -/
theorem a_mul_wronskian_secondKind_ortho {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ)
    (u : ℂ) :
    (a n : ℂ) * (aeval u (secondKindPoly a b (n + 1)) * aeval u (orthoPoly a b n) -
      aeval u (secondKindPoly a b n) * aeval u (orthoPoly a b (n + 1))) = 1 := by
  rw [← nevCn_eq_det b ha n u u, nevCn_self]

/-- Finite-rank determinant identity `eq:2vardet`: $A_n(u, v) D_n(u, v) - B_n(u, v) C_n(u, v) = 1$.
-/
theorem nevAn_mul_nevDn_sub_nevBn_mul_nevCn {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ)
    (u v : ℂ) :
    nevAn a b n u v * nevDn a b n u v - nevBn a b n u v * nevCn a b n u v = 1 := by
  rw [nevAn_eq_det b ha, nevDn_eq_det b ha, nevBn_eq_det b ha, nevCn_eq_det b ha]
  have hu := a_mul_wronskian_secondKind_ortho b ha n u
  have hv := a_mul_wronskian_secondKind_ortho b ha n v
  set qu1 := aeval u (secondKindPoly a b (n + 1))
  set qu0 := aeval u (secondKindPoly a b n)
  set pu1 := aeval u (orthoPoly a b (n + 1))
  set pu0 := aeval u (orthoPoly a b n)
  set qv1 := aeval v (secondKindPoly a b (n + 1))
  set qv0 := aeval v (secondKindPoly a b n)
  set pv1 := aeval v (orthoPoly a b (n + 1))
  set pv0 := aeval v (orthoPoly a b n)
  calc (a n : ℂ) * (qu1 * qv0 - qu0 * qv1) * ((a n : ℂ) * (pu1 * pv0 - pu0 * pv1)) -
        (a n : ℂ) * (pu1 * qv0 - pu0 * qv1) * ((a n : ℂ) * (qu1 * pv0 - qu0 * pv1))
      = ((a n : ℂ) * (qu1 * pu0 - qu0 * pu1)) * ((a n : ℂ) * (qv1 * pv0 - qv0 * pv1)) := by ring
    _ = 1 * 1 := by rw [hu, hv]
    _ = 1 := one_mul 1

/-- Finite-rank composition law for $A_n$:
$A_n(u_1, u_2) = C_n(u_1, v_0) A_n(v_0, u_2) - A_n(u_1, v_0) B_n(v_0, u_2)$. -/
theorem nevAn_comp {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u₁ v₀ u₂ : ℂ) :
    nevAn a b n u₁ u₂ =
      nevCn a b n u₁ v₀ * nevAn a b n v₀ u₂ - nevAn a b n u₁ v₀ * nevBn a b n v₀ u₂ := by
  rw [nevAn_eq_det b ha, nevCn_eq_det b ha, nevAn_eq_det b ha, nevAn_eq_det b ha,
    nevBn_eq_det b ha]
  have hv := a_mul_wronskian_secondKind_ortho b ha n v₀
  linear_combination (aeval u₁ (secondKindPoly a b (n + 1)) * aeval u₂ (secondKindPoly a b n) -
    aeval u₁ (secondKindPoly a b n) * aeval u₂ (secondKindPoly a b (n + 1))) * (-a n : ℂ) * hv

/-- Finite-rank composition law for $B_n$:
$B_n(u_1, u_2) = D_n(u_1, v_0) A_n(v_0, u_2) - B_n(u_1, v_0) B_n(v_0, u_2)$. -/
theorem nevBn_comp {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u₁ v₀ u₂ : ℂ) :
    nevBn a b n u₁ u₂ =
      nevDn a b n u₁ v₀ * nevAn a b n v₀ u₂ - nevBn a b n u₁ v₀ * nevBn a b n v₀ u₂ := by
  rw [nevBn_eq_det b ha, nevDn_eq_det b ha, nevAn_eq_det b ha, nevBn_eq_det b ha,
    nevBn_eq_det b ha]
  have hv := a_mul_wronskian_secondKind_ortho b ha n v₀
  linear_combination (aeval u₁ (orthoPoly a b (n + 1)) * aeval u₂ (secondKindPoly a b n) -
    aeval u₁ (orthoPoly a b n) * aeval u₂ (secondKindPoly a b (n + 1))) * (-a n : ℂ) * hv

/-- Finite-rank composition law for $C_n$:
$C_n(u_1, u_2) = C_n(u_1, v_0) C_n(v_0, u_2) - A_n(u_1, v_0) D_n(v_0, u_2)$. -/
theorem nevCn_comp {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u₁ v₀ u₂ : ℂ) :
    nevCn a b n u₁ u₂ =
      nevCn a b n u₁ v₀ * nevCn a b n v₀ u₂ - nevAn a b n u₁ v₀ * nevDn a b n v₀ u₂ := by
  rw [nevCn_eq_det b ha, nevCn_eq_det b ha, nevCn_eq_det b ha, nevAn_eq_det b ha,
    nevDn_eq_det b ha]
  have hv := a_mul_wronskian_secondKind_ortho b ha n v₀
  linear_combination (aeval u₁ (secondKindPoly a b (n + 1)) * aeval u₂ (orthoPoly a b n) -
    aeval u₁ (secondKindPoly a b n) * aeval u₂ (orthoPoly a b (n + 1))) * (-a n : ℂ) * hv

/-- Finite-rank composition law for $D_n$:
$D_n(u_1, u_2) = D_n(u_1, v_0) C_n(v_0, u_2) - B_n(u_1, v_0) D_n(v_0, u_2)$. -/
theorem nevDn_comp {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (u₁ v₀ u₂ : ℂ) :
    nevDn a b n u₁ u₂ =
      nevDn a b n u₁ v₀ * nevCn a b n v₀ u₂ - nevBn a b n u₁ v₀ * nevDn a b n v₀ u₂ := by
  rw [nevDn_eq_det b ha, nevDn_eq_det b ha, nevCn_eq_det b ha, nevBn_eq_det b ha,
    nevDn_eq_det b ha]
  have hv := a_mul_wronskian_secondKind_ortho b ha n v₀
  linear_combination (aeval u₁ (orthoPoly a b (n + 1)) * aeval u₂ (orthoPoly a b n) -
    aeval u₁ (orthoPoly a b n) * aeval u₂ (orthoPoly a b (n + 1))) * (-a n : ℂ) * hv

/-- Finite discrete variation-of-parameters formula for $p_n(z)$ relative to base point $w$:
$p_n(z) = p_n(w) + (z - w) \sum_{k < n} (q_n(w) p_k(w) - p_n(w) q_k(w)) p_k(z)$. -/
theorem orthoPoly_aeval_eq_sum {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (z w : ℂ) :
    aeval z (orthoPoly a b n) = aeval w (orthoPoly a b n) +
      (z - w) * ∑ k ∈ Finset.range n,
        (aeval w (secondKindPoly a b n) * aeval w (orthoPoly a b k) -
          aeval w (orthoPoly a b n) * aeval w (secondKindPoly a b k)) *
          aeval z (orthoPoly a b k) := by
  have h1 : nevDn a b n z w * aeval w (secondKindPoly a b n) -
      nevBn a b n z w * aeval w (orthoPoly a b n) = aeval z (orthoPoly a b n) := by
    rw [nevDn_eq_det b ha, nevBn_eq_det b ha]
    have hw := a_mul_wronskian_secondKind_ortho b ha n w
    linear_combination (aeval z (orthoPoly a b n)) * hw
  have hsplit1 : nevDn a b n z w * aeval w (secondKindPoly a b n) =
      (z - w) * (∑ k ∈ Finset.range n, aeval z (orthoPoly a b k) * aeval w (orthoPoly a b k)) *
        aeval w (secondKindPoly a b n) +
      (z - w) * (aeval z (orthoPoly a b n) * aeval w (orthoPoly a b n)) *
        aeval w (secondKindPoly a b n) := by
    rw [nevDn_def, Finset.sum_range_succ]; ring
  have hsplit2 : nevBn a b n z w * aeval w (orthoPoly a b n) =
      -aeval w (orthoPoly a b n) +
      (z - w) * (∑ k ∈ Finset.range n,
          aeval z (orthoPoly a b k) * aeval w (secondKindPoly a b k)) *
        aeval w (orthoPoly a b n) +
      (z - w) * (aeval z (orthoPoly a b n) * aeval w (secondKindPoly a b n)) *
        aeval w (orthoPoly a b n) := by
    rw [nevBn_def, Finset.sum_range_succ]; ring
  have heq : (z - w) *
        (∑ k ∈ Finset.range n, aeval z (orthoPoly a b k) * aeval w (orthoPoly a b k)) *
        aeval w (secondKindPoly a b n) -
      (z - w) * (∑ k ∈ Finset.range n, aeval z (orthoPoly a b k) * aeval w (secondKindPoly a b k)) *
        aeval w (orthoPoly a b n) =
      (z - w) * ∑ k ∈ Finset.range n,
        (aeval w (secondKindPoly a b n) * aeval w (orthoPoly a b k) -
          aeval w (orthoPoly a b n) * aeval w (secondKindPoly a b k)) *
          aeval z (orthoPoly a b k) := by
    calc (z - w) * (∑ k ∈ Finset.range n,
              aeval z (orthoPoly a b k) * aeval w (orthoPoly a b k)) *
            aeval w (secondKindPoly a b n) -
          (z - w) * (∑ k ∈ Finset.range n,
              aeval z (orthoPoly a b k) * aeval w (secondKindPoly a b k)) *
            aeval w (orthoPoly a b n)
        = (z - w) * ((∑ k ∈ Finset.range n,
              aeval z (orthoPoly a b k) * aeval w (orthoPoly a b k)) *
            aeval w (secondKindPoly a b n) -
          (∑ k ∈ Finset.range n,
              aeval z (orthoPoly a b k) * aeval w (secondKindPoly a b k)) *
            aeval w (orthoPoly a b n)) := by ring
      _ = (z - w) * ∑ k ∈ Finset.range n,
            (aeval w (secondKindPoly a b n) * aeval w (orthoPoly a b k) -
              aeval w (orthoPoly a b n) * aeval w (secondKindPoly a b k)) *
              aeval z (orthoPoly a b k) := by
          congr 1
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  linear_combination -h1 + hsplit1 - hsplit2 + heq

/-- Finite discrete variation-of-parameters formula for $q_n(z)$ relative to base point $w$:
$q_n(z) = q_n(w) + (z - w) \sum_{k < n} (q_n(w) p_k(w) - p_n(w) q_k(w)) q_k(z)$. -/
theorem secondKindPoly_aeval_eq_sum {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (n : ℕ)
    (z w : ℂ) :
    aeval z (secondKindPoly a b n) = aeval w (secondKindPoly a b n) +
      (z - w) * ∑ k ∈ Finset.range n,
        (aeval w (secondKindPoly a b n) * aeval w (orthoPoly a b k) -
          aeval w (orthoPoly a b n) * aeval w (secondKindPoly a b k)) *
          aeval z (secondKindPoly a b k) := by
  have h1 : nevCn a b n z w * aeval w (secondKindPoly a b n) -
      nevAn a b n z w * aeval w (orthoPoly a b n) = aeval z (secondKindPoly a b n) := by
    rw [nevCn_eq_det b ha, nevAn_eq_det b ha]
    have hw := a_mul_wronskian_secondKind_ortho b ha n w
    linear_combination (aeval z (secondKindPoly a b n)) * hw
  have hsplit1 : nevCn a b n z w * aeval w (secondKindPoly a b n) =
      aeval w (secondKindPoly a b n) +
      (z - w) * (∑ k ∈ Finset.range n,
          aeval z (secondKindPoly a b k) * aeval w (orthoPoly a b k)) *
        aeval w (secondKindPoly a b n) +
      (z - w) * (aeval z (secondKindPoly a b n) * aeval w (orthoPoly a b n)) *
        aeval w (secondKindPoly a b n) := by
    rw [nevCn_def, Finset.sum_range_succ]; ring
  have hsplit2 : nevAn a b n z w * aeval w (orthoPoly a b n) =
      (z - w) * (∑ k ∈ Finset.range n,
          aeval z (secondKindPoly a b k) * aeval w (secondKindPoly a b k)) *
        aeval w (orthoPoly a b n) +
      (z - w) * (aeval z (secondKindPoly a b n) * aeval w (secondKindPoly a b n)) *
        aeval w (orthoPoly a b n) := by
    rw [nevAn_def, Finset.sum_range_succ]; ring
  have heq : (z - w) * (∑ k ∈ Finset.range n,
          aeval z (secondKindPoly a b k) * aeval w (orthoPoly a b k)) *
        aeval w (secondKindPoly a b n) -
      (z - w) * (∑ k ∈ Finset.range n,
          aeval z (secondKindPoly a b k) * aeval w (secondKindPoly a b k)) *
        aeval w (orthoPoly a b n) =
      (z - w) * ∑ k ∈ Finset.range n,
        (aeval w (secondKindPoly a b n) * aeval w (orthoPoly a b k) -
          aeval w (orthoPoly a b n) * aeval w (secondKindPoly a b k)) *
          aeval z (secondKindPoly a b k) := by
    calc (z - w) * (∑ k ∈ Finset.range n,
              aeval z (secondKindPoly a b k) * aeval w (orthoPoly a b k)) *
            aeval w (secondKindPoly a b n) -
          (z - w) * (∑ k ∈ Finset.range n,
              aeval z (secondKindPoly a b k) * aeval w (secondKindPoly a b k)) *
            aeval w (orthoPoly a b n)
        = (z - w) * ((∑ k ∈ Finset.range n,
              aeval z (secondKindPoly a b k) * aeval w (orthoPoly a b k)) *
            aeval w (secondKindPoly a b n) -
          (∑ k ∈ Finset.range n,
              aeval z (secondKindPoly a b k) * aeval w (secondKindPoly a b k)) *
            aeval w (orthoPoly a b n)) := by ring
      _ = (z - w) * ∑ k ∈ Finset.range n,
            (aeval w (secondKindPoly a b n) * aeval w (orthoPoly a b k) -
              aeval w (orthoPoly a b n) * aeval w (secondKindPoly a b k)) *
              aeval z (secondKindPoly a b k) := by
          congr 1
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  linear_combination -h1 + hsplit1 - hsplit2 + heq

end Papers.arxiv_2510_04690

end
