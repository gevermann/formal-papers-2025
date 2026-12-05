module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Real QSP-Grading Factorization and 2×2 Quantum Signal Processing

This module proves 2×2 Quantum Signal Processing (QSP) unconditionally under standard Lean axioms,
via an elementary algebraic Real QSP-Grading Factorization on `[0, 1]`.

## Main definitions

- `Papers.«arxiv-2502.07571».IsRealQSPGraded`: QSP-graded real polynomial pair `(C, D)`.
- `Papers.«arxiv-2502.07571».qspPhase`: 2×2 phase rotation `diag(e^{iφ}, e^{-iφ})`.
- `Papers.«arxiv-2502.07571».qspSignal`: 2×2 signal operator `W(x)`.
- `Papers.«arxiv-2502.07571».qspMatrix`: `d`-step 2×2 QSP unitary product.
- `Papers.«arxiv-2502.07571».IsQSPPair`: QSP-compatible complex polynomial pair `(A, B)`.

## Main results

- `Papers.«arxiv-2502.07571».real_qsp_factorization`: algebraic factorization on `[0, 1]`.
- `Papers.«arxiv-2502.07571».qsp_exists`: full 2×2 QSP decomposition.
- `Papers.«arxiv-2502.07571».qsp_real_part_exists`: real-part QSP realization for bounded
  parity-definite real polynomials on `[-1, 1]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Polynomial Finset

/-! ### Part 1: Real QSP-Grading Factorization on `[0, 1]` -/

/-- A real pair `(C, D)` is QSP-graded of degree `d` if `deg C ≤ d`, `deg D < d` (with `D = 0`
for `d = 0`), `C(-X) = (-1)^d C(X)`, and `D(-X) = (-1)^(d-1) D(X)`. -/
def IsRealQSPGraded (d : ℕ) (C D : ℝ[X]) : Prop :=
  C.natDegree ≤ d ∧
  (if d = 0 then D = 0 else D.natDegree + 1 ≤ d) ∧
  C.comp (-X) = (-1 : ℝ[X]) ^ d * C ∧
  D.comp (-X) = (-1 : ℝ[X]) ^ (d - 1) * D

private theorem isRealQSPGraded_mul {d₁ d₂ : ℕ} {C₁ D₁ C₂ D₂ : ℝ[X]}
    (h₁ : IsRealQSPGraded d₁ C₁ D₁) (h₂ : IsRealQSPGraded d₂ C₂ D₂) :
    IsRealQSPGraded (d₁ + d₂)
      (C₁ * C₂ - (1 - X ^ 2) * (D₁ * D₂))
      (C₁ * D₂ + D₁ * C₂) := by
  obtain ⟨hC₁, hD₁, hCp₁, hDp₁⟩ := h₁
  obtain ⟨hC₂, hD₂, hCp₂, hDp₂⟩ := h₂
  have h1x2 : ((1 : ℝ[X]) - X ^ 2).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  have h1x2_even : ((1 : ℝ[X]) - X ^ 2).comp (-X) = (1 : ℝ[X]) - X ^ 2 := by
    simp [sub_comp, pow_comp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le).trans (Nat.add_le_add hC₁ hC₂)
    · by_cases hd₁ : d₁ = 0
      · simp only [hd₁, ↓reduceIte] at hD₁
        simp [hD₁]
      · by_cases hd₂ : d₂ = 0
        · simp only [hd₂, ↓reduceIte] at hD₂
          simp [hD₂]
        · simp only [hd₁, ↓reduceIte] at hD₁
          simp only [hd₂, ↓reduceIte] at hD₂
          calc
            ((1 - X ^ 2) * (D₁ * D₂)).natDegree
                ≤ (1 - X ^ 2 : ℝ[X]).natDegree + (D₁ * D₂).natDegree := natDegree_mul_le
            _ ≤ 2 + (D₁.natDegree + D₂.natDegree) :=
              Nat.add_le_add h1x2 natDegree_mul_le
            _ ≤ d₁ + d₂ := by omega
  · by_cases hd : d₁ + d₂ = 0
    · have hd₁ : d₁ = 0 := by omega
      have hd₂ : d₂ = 0 := by omega
      simp only [hd₁, ↓reduceIte] at hD₁
      simp only [hd₂, ↓reduceIte] at hD₂
      simp [hd, hD₁, hD₂]
    · simp only [hd, ↓reduceIte]
      have hterm1 : (C₁ * D₂).natDegree + 1 ≤ d₁ + d₂ ∨ C₁ * D₂ = 0 := by
        by_cases hd₂ : d₂ = 0
        · simp only [hd₂, ↓reduceIte] at hD₂; right; simp [hD₂]
        · simp only [hd₂, ↓reduceIte] at hD₂
          left
          have := natDegree_mul_le (p := C₁) (q := D₂)
          omega
      have hterm2 : (D₁ * C₂).natDegree + 1 ≤ d₁ + d₂ ∨ D₁ * C₂ = 0 := by
        by_cases hd₁ : d₁ = 0
        · simp only [hd₁, ↓reduceIte] at hD₁; right; simp [hD₁]
        · simp only [hd₁, ↓reduceIte] at hD₁
          left
          have := natDegree_mul_le (p := D₁) (q := C₂)
          omega
      rcases hterm1 with h1 | h1 <;> rcases hterm2 with h2 | h2
      · have := natDegree_add_le (C₁ * D₂) (D₁ * C₂)
        omega
      · rw [h2, add_zero]; exact h1
      · rw [h1, zero_add]; exact h2
      · simp [h1, h2]; omega
  · simp only [sub_comp, mul_comp, h1x2_even, hCp₁, hCp₂, hDp₁, hDp₂]
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      simp only [↓reduceIte] at hD₁
      simp [hD₁]
      ring
    · by_cases hd₂ : d₂ = 0
      · subst hd₂
        simp only [↓reduceIte] at hD₂
        simp [hD₂]
        ring
      · have hexp : (-1 : ℝ[X]) ^ (d₁ - 1) * (-1 : ℝ[X]) ^ (d₂ - 1) = (-1 : ℝ[X]) ^ (d₁ + d₂) := by
          rw [← pow_add]
          have heq : d₁ - 1 + (d₂ - 1) + 2 = d₁ + d₂ := by omega
          rw [← heq, pow_add]
          ring
        calc
          (-1 : ℝ[X]) ^ d₁ * C₁ * ((-1) ^ d₂ * C₂) -
              (1 - X ^ 2) * ((-1) ^ (d₁ - 1) * D₁ * ((-1) ^ (d₂ - 1) * D₂))
              = ((-1) ^ d₁ * (-1) ^ d₂) * (C₁ * C₂) -
                ((-1) ^ (d₁ - 1) * (-1) ^ (d₂ - 1)) * ((1 - X ^ 2) * (D₁ * D₂)) := by ring
          _ = (-1) ^ (d₁ + d₂) * (C₁ * C₂ - (1 - X ^ 2) * (D₁ * D₂)) := by
            rw [← pow_add, hexp]; ring
  · simp only [add_comp, mul_comp, hCp₁, hCp₂, hDp₁, hDp₂]
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      simp only [↓reduceIte] at hD₁
      simp [hD₁]
      ring
    · by_cases hd₂ : d₂ = 0
      · subst hd₂
        simp only [↓reduceIte] at hD₂
        simp [hD₂]
        ring
      · have he1 : d₁ + (d₂ - 1) = d₁ + d₂ - 1 := by omega
        have he2 : d₁ - 1 + d₂ = d₁ + d₂ - 1 := by omega
        calc
          (-1 : ℝ[X]) ^ d₁ * C₁ * ((-1) ^ (d₂ - 1) * D₂) +
              (-1) ^ (d₁ - 1) * D₁ * ((-1) ^ d₂ * C₂)
              = ((-1) ^ d₁ * (-1) ^ (d₂ - 1)) * (C₁ * D₂) +
                ((-1) ^ (d₁ - 1) * (-1) ^ d₂) * (D₁ * C₂) := by ring
          _ = (-1) ^ (d₁ + d₂ - 1) * (C₁ * D₂ + D₁ * C₂) := by
            rw [← pow_add, ← pow_add, he1, he2]; ring

private theorem qsp_sq_mul_identity (C₁ D₁ C₂ D₂ : ℝ[X]) :
    (C₁ * C₂ - (1 - X ^ 2) * (D₁ * D₂)) ^ 2 + (1 - X ^ 2) * (C₁ * D₂ + D₁ * C₂) ^ 2 =
      (C₁ ^ 2 + (1 - X ^ 2) * D₁ ^ 2) * (C₂ ^ 2 + (1 - X ^ 2) * D₂ ^ 2) := by
  ring

private theorem real_qsp_pad {d : ℕ} {C D : ℝ[X]} (h : IsRealQSPGraded d C D) (k : ℕ) :
    ∃ C' D' : ℝ[X], IsRealQSPGraded (d + k) C' D' ∧
      C' ^ 2 + (1 - X ^ 2) * D' ^ 2 = C ^ 2 + (1 - X ^ 2) * D ^ 2 := by
  induction k with
  | zero => exact ⟨C, D, h, rfl⟩
  | succ k ih =>
    obtain ⟨C', D', hgr, heq⟩ := ih
    have hstep : IsRealQSPGraded 1 X 1 := by
      refine ⟨by simp, by simp, by simp, by simp⟩
    have hmul := isRealQSPGraded_mul hgr hstep
    refine ⟨C' * X - (1 - X ^ 2) * (D' * 1), C' * 1 + D' * X, ?_, ?_⟩
    · simpa [Nat.add_assoc] using hmul
    · rw [qsp_sq_mul_identity, heq]
      ring

private theorem eval_map_ofReal (p : ℝ[X]) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, hp, hq, Complex.ofReal_add]
  | monomial n a =>
    simp only [Polynomial.map_monomial, eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl

private theorem coeff_neg_one_pow_mul {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) (k : ℕ) :
    (((-1 : R[X]) ^ n) * p).coeff k = (-1 : R) ^ n * p.coeff k := by
  have hC : ((-1 : R[X]) ^ n) = C ((-1 : R) ^ n) := by
    rw [map_pow, map_neg, map_one]
  rw [hC, coeff_C_mul]

private theorem real_div_quadratic_of_complex_root (h : ℝ[X]) {z : ℂ}
    (hz : (h.map (algebraMap ℝ ℂ)).eval z = 0) (him : z.im ≠ 0) :
    ∃ h₁ : ℝ[X], h = ((X - C z.re) ^ 2 + C (z.im ^ 2)) * h₁ := by
  let q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2)
  have hq_monic : q.Monic := by
    have h1 : ((X - C z.re) ^ 2 : ℝ[X]).Monic := (monic_X_sub_C z.re).pow 2
    have hdeg : (C (z.im ^ 2) : ℝ[X]).degree < ((X - C z.re) ^ 2 : ℝ[X]).degree := by
      rw [degree_eq_natDegree h1.ne_zero, natDegree_pow, natDegree_X_sub_C, mul_one]
      exact (degree_C_le).trans_lt (by norm_num)
    exact h1.add_of_left hdeg
  let h₁ := h /ₘ q
  let r := h %ₘ q
  have hdiv : r + q * h₁ = h := modByMonic_add_div h q
  have hr_deg : r.degree < q.degree := degree_modByMonic_lt h hq_monic
  have hq_deg : q.natDegree = 2 := by
    have h1 : ((X - C z.re) ^ 2 : ℝ[X]).natDegree = 2 := by
      rw [natDegree_pow, natDegree_X_sub_C]
    have h2 : (C (z.im ^ 2) : ℝ[X]).natDegree < ((X - C z.re) ^ 2 : ℝ[X]).natDegree := by
      rw [h1, natDegree_C]; norm_num
    rw [← h1]
    exact natDegree_add_eq_left_of_natDegree_lt h2
  have halg : ∀ x : ℝ, (algebraMap ℝ ℂ) x = (x : ℂ) := fun _ ↦ rfl
  have hq_eval : (q.map (algebraMap ℝ ℂ)).eval z = 0 := by
    simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      eval_add, eval_pow, eval_sub, eval_X, eval_C, halg]
    have hz_eq : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hz_eq]
    have : ((z.im : ℂ) * Complex.I) ^ 2 + ((z.im ^ 2 : ℝ) : ℂ) = 0 := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    simpa using this
  have hr_eval : (r.map (algebraMap ℝ ℂ)).eval z = 0 := by
    have hev := congrArg (fun p : ℝ[X] ↦ (p.map (algebraMap ℝ ℂ)).eval z) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hq_eval, zero_mul,
      add_zero, hz] at hev
    exact hev
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_nat : r.natDegree ≤ 1 := by
      have hlt : r.natDegree < q.natDegree := by
        rw [degree_eq_natDegree hr_ne, degree_eq_natDegree hq_monic.ne_zero] at hr_deg
        exact_mod_cast hr_deg
      omega
    have hr_lin : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · have hzero : r.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hzero]
    rw [hr_lin] at hr_eval
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul, eval_C,
      eval_X, halg] at hr_eval
    have him_eq := congrArg Complex.im hr_eval
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, zero_add, Complex.zero_im] at him_eq
    have hc1 : r.coeff 1 = 0 := (mul_eq_zero.mp him_eq).resolve_right him
    have hre_eq := congrArg Complex.re hr_eval
    simp only [hc1, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re,
      Complex.zero_re] at hre_eq
    apply hr_ne
    rw [hr_lin, hc1, hre_eq]
    simp
  exact ⟨h₁, by rw [← hdiv, hr_zero, zero_add]⟩

private theorem eval_nonneg_on_Icc_of_mul_pos {f g : ℝ[X]}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (f * g).eval y)
    {r : ℝ} (hr : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ r → 0 < f.eval y) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g.eval y := by
  intro y hy
  by_cases hyr : y = r
  · subst hyr
    have hlim : Filter.Tendsto (fun t : ℝ ↦ g.eval t) (nhdsWithin y (Set.Icc 0 1 \ {y}))
        (nhds (g.eval y)) :=
      g.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : Filter.NeBot (nhdsWithin y (Set.Icc (0 : ℝ) 1 \ {y})) := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hy1 : y < 1
      · have hmin_gt : y < min (y + ε / 2) 1 := lt_min (by linarith) hy1
        have hmin_ge0 : 0 ≤ min (y + ε / 2) 1 := le_trans hy.1 hmin_gt.le
        have hmin_le : min (y + ε / 2) 1 ≤ y + ε / 2 := min_le_left _ _
        refine ⟨min (y + ε / 2) 1, ⟨⟨hmin_ge0, min_le_right _ _⟩, ?_⟩, ?_⟩
        · intro heq; rw [heq] at hmin_gt; exact lt_irrefl _ hmin_gt
        · rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith
      · have hy_eq : y = 1 := le_antisymm hy.2 (not_lt.mp hy1)
        subst hy_eq
        have hmax_lt : max (1 - ε / 2) 0 < 1 := max_lt (by linarith) zero_lt_one
        have hmax_ge : 1 - ε / 2 ≤ max (1 - ε / 2) 0 := le_max_left _ _
        refine ⟨max (1 - ε / 2) 0, ⟨⟨le_max_right _ _, hmax_lt.le⟩, ?_⟩, ?_⟩
        · intro heq; rw [heq] at hmax_lt; exact lt_irrefl _ hmax_lt
        · rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith
    exact ge_of_tendsto hlim (Filter.eventually_iff.mpr (mem_nhdsWithin.mpr
      ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun t ht ↦ by
        have hpos := hr t ht.2.1 ht.2.2
        have hprod := hfg t ht.2.1
        rw [eval_mul] at hprod
        exact nonneg_of_mul_nonneg_right hprod hpos⟩))
  · have hpos := hr y hy hyr
    have hprod := hfg y hy
    rw [eval_mul] at hprod
    exact nonneg_of_mul_nonneg_right hprod hpos

/-- **Real QSP-Grading Factorization Theorem**: every real polynomial `h ∈ ℝ[Y]` nonnegative on
`[0, 1]` admits a QSP-graded real pair `(C, D)` of degree `h.natDegree` satisfying
`C(X)² + (1 - X²) D(X)² = h(X²)`. -/
theorem real_qsp_factorization (h : ℝ[X]) (hnonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h.eval y) :
    ∃ C D : ℝ[X], IsRealQSPGraded h.natDegree C D ∧
      C ^ 2 + (1 - X ^ 2) * D ^ 2 = h.comp (X ^ 2) := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    by_cases h0 : h = 0
    · subst h0
      have hn0 : n = 0 := by simpa using hn.symm
      subst hn0
      exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · have hc : h = C (h.eval 0) := by
          have := Polynomial.eq_C_of_natDegree_eq_zero hn
          rw [this, eval_C]
        have hval : 0 ≤ h.eval 0 := hnonneg 0 ⟨le_rfl, zero_le_one⟩
        refine ⟨C (Real.sqrt (h.eval 0)), 0,
          ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
        simp only [zero_pow two_ne_zero, mul_zero, add_zero, ← C_pow, Real.sq_sqrt hval]
        conv_rhs => rw [hc]
        simp
      · have hdeg_pos : 0 < (h.map (algebraMap ℝ ℂ)).degree := by
          rw [degree_map_eq_of_injective Complex.ofReal_injective, degree_eq_natDegree h0, hn]
          exact_mod_cast Nat.pos_of_ne_zero hn0
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (h.map (algebraMap ℝ ℂ)) hdeg_pos.ne'
        by_cases him : z.im = 0
        · -- Real root `r = z.re`
          let r : ℝ := z.re
          have hz_eq : z = (r : ℂ) := Complex.ext rfl him
          have hr_root : h.eval r = 0 := by
            have h1 : (h.map (algebraMap ℝ ℂ)).eval (r : ℂ) = 0 := by simpa [hz_eq] using hz
            rw [eval_map_ofReal] at h1
            exact Complex.ofReal_eq_zero.mp h1
          obtain ⟨h₁, hh₁⟩ := dvd_iff_isRoot.mpr hr_root
          have hh₁_ne : h₁ ≠ 0 := by
            intro h10; apply h0; rw [hh₁, h10, mul_zero]
          have hh₁_deg : h₁.natDegree + 1 = n := by
            rw [← hn, hh₁, natDegree_mul (X_sub_C_ne_zero r) hh₁_ne, natDegree_X_sub_C, add_comm]
          by_cases hr0 : r ≤ 0
          · -- Factor `(Y - r) = Y + (-r)` with `-r ≥ 0`
            have h1_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h₁.eval y :=
              eval_nonneg_on_Icc_of_mul_pos (f := X - C r) (by simpa [← hh₁] using hnonneg)
                (r := r) (fun y hy hyr ↦ by
                  simp only [eval_sub, eval_X, eval_C]
                  have : r < y := lt_of_le_of_ne (hr0.trans hy.1) (Ne.symm hyr)
                  linarith)
            obtain ⟨C₁, D₁, hgr₁, heq₁⟩ := ih h₁.natDegree (by omega) h₁ h1_nn rfl
            let a := -r
            have ha : 0 ≤ a := by linarith
            have ha1 : 0 ≤ a + 1 := by linarith
            let Cf : ℝ[X] := C (Real.sqrt (a + 1)) * X
            let Df : ℝ[X] := C (Real.sqrt a)
            have hgr_f : IsRealQSPGraded 1 Cf Df := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · exact (natDegree_C_mul_le _ _).trans (by simp)
              · simp [Df]
              · simp [Cf, mul_comp]
              · simp [Df]
            have hmul := isRealQSPGraded_mul hgr_f hgr₁
            refine ⟨Cf * C₁ - (1 - X ^ 2) * (Df * D₁), Cf * D₁ + Df * C₁, ?_, ?_⟩
            · simpa [hn, ← hh₁_deg, add_comm] using hmul
            · rw [qsp_sq_mul_identity, heq₁, hh₁, mul_comp]
              congr 1
              simp only [Cf, Df, sub_comp, X_comp, C_comp]
              have hsq1 : (C (Real.sqrt (a + 1)) : ℝ[X]) ^ 2 = C (a + 1) := by
                rw [← C_pow, Real.sq_sqrt ha1]
              have hsq2 : (C (Real.sqrt a) : ℝ[X]) ^ 2 = C a := by
                rw [← C_pow, Real.sq_sqrt ha]
              calc
                (C (Real.sqrt (a + 1)) * X) ^ 2 + (1 - X ^ 2) * C (Real.sqrt a) ^ 2
                    = C (a + 1) * X ^ 2 + (1 - X ^ 2) * C a := by
                  rw [mul_pow, hsq1, hsq2]
                _ = X ^ 2 - C r := by
                  simp only [a, map_add, map_neg, map_one]; ring
          · by_cases hr1 : 1 ≤ r
            · -- Factor `(r - Y)` with `r ≥ 1`
              have hh₁' : h = (C r - X) * (-h₁) := by rw [hh₁]; ring
              have h1_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (-h₁).eval y :=
                eval_nonneg_on_Icc_of_mul_pos (f := C r - X) (by simpa [← hh₁'] using hnonneg)
                  (r := r) (fun y hy hyr ↦ by
                    simp only [eval_sub, eval_X, eval_C]
                    have : y < r := lt_of_le_of_ne (hy.2.trans hr1) hyr
                    linarith)
              have hneg_deg : (-h₁).natDegree = h₁.natDegree := natDegree_neg h₁
              obtain ⟨C₁, D₁, hgr₁, heq₁⟩ :=
                ih (-h₁).natDegree (by omega) (-h₁) h1_nn rfl
              have hr_sub : 0 ≤ r - 1 := by linarith
              have hr_pos : 0 ≤ r := by linarith
              let Cf : ℝ[X] := C (Real.sqrt (r - 1)) * X
              let Df : ℝ[X] := C (Real.sqrt r)
              have hgr_f : IsRealQSPGraded 1 Cf Df := by
                refine ⟨(natDegree_C_mul_le _ _).trans (by simp), by simp [Df],
                  by simp [Cf, mul_comp], by simp [Df]⟩
              have hmul := isRealQSPGraded_mul hgr_f hgr₁
              refine ⟨Cf * C₁ - (1 - X ^ 2) * (Df * D₁), Cf * D₁ + Df * C₁, ?_, ?_⟩
              · simpa [hn, hneg_deg, ← hh₁_deg, add_comm] using hmul
              · rw [qsp_sq_mul_identity, heq₁, hh₁', mul_comp]
                congr 1
                simp only [Cf, Df, sub_comp, X_comp, C_comp]
                have hsq1 : (C (Real.sqrt (r - 1)) : ℝ[X]) ^ 2 = C (r - 1) := by
                  rw [← C_pow, Real.sq_sqrt hr_sub]
                have hsq2 : (C (Real.sqrt r) : ℝ[X]) ^ 2 = C r := by
                  rw [← C_pow, Real.sq_sqrt hr_pos]
                calc
                  (C (Real.sqrt (r - 1)) * X) ^ 2 + (1 - X ^ 2) * C (Real.sqrt r) ^ 2
                      = C (r - 1) * X ^ 2 + (1 - X ^ 2) * C r := by
                    rw [mul_pow, hsq1, hsq2]
                  _ = C r - X ^ 2 := by
                    simp only [map_sub, map_one]; ring
            · -- Interior root `r ∈ (0, 1)` must have even multiplicity
              push Not at hr0 hr1
              have hr_root₁ : h₁.eval r = 0 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · -- `h₁(r) < 0` gives `h(y) < 0` slightly right of `r`
                  have hcont := h₁.continuous.continuousAt (x := r)
                  rw [Metric.continuousAt_iff] at hcont
                  obtain ⟨δ, hδ, hball⟩ := hcont (-h₁.eval r / 2) (by linarith)
                  let y := r + min (δ / 2) ((1 - r) / 2)
                  have hy_gt : r < y := by
                    have : 0 < min (δ / 2) ((1 - r) / 2) := lt_min (by linarith) (by linarith)
                    linarith
                  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
                    refine ⟨by linarith, ?_⟩
                    have : min (δ / 2) ((1 - r) / 2) ≤ (1 - r) / 2 := min_le_right _ _
                    linarith
                  have hy_dist : dist y r < δ := by
                    rw [Real.dist_eq, abs_of_pos (by linarith)]
                    have : min (δ / 2) ((1 - r) / 2) ≤ δ / 2 := min_le_left _ _
                    linarith
                  have h1neg : h₁.eval y < 0 := by
                    have hd := hball hy_dist
                    rw [Real.dist_eq] at hd
                    linarith [(abs_lt.mp hd).2]
                  have hneg : h.eval y < 0 := by
                    rw [hh₁, eval_mul, eval_sub, eval_X, eval_C]
                    exact mul_neg_of_pos_of_neg (by linarith) h1neg
                  linarith [hnonneg y hy_mem]
                · -- `h₁(r) > 0` gives `h(y) < 0` slightly left of `r`
                  have hcont := h₁.continuous.continuousAt (x := r)
                  rw [Metric.continuousAt_iff] at hcont
                  obtain ⟨δ, hδ, hball⟩ := hcont (h₁.eval r / 2) (by linarith)
                  let y := r - min (δ / 2) (r / 2)
                  have hy_lt : y < r := by
                    have : 0 < min (δ / 2) (r / 2) := lt_min (by linarith) (by linarith)
                    linarith
                  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
                    refine ⟨?_, by linarith⟩
                    have : min (δ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
                    linarith
                  have hy_dist : dist y r < δ := by
                    rw [Real.dist_eq, abs_of_neg (by linarith)]
                    have : min (δ / 2) (r / 2) ≤ δ / 2 := min_le_left _ _
                    linarith
                  have h1pos : 0 < h₁.eval y := by
                    have hd := hball hy_dist
                    rw [Real.dist_eq] at hd
                    linarith [(abs_lt.mp hd).1]
                  have hneg : h.eval y < 0 := by
                    rw [hh₁, eval_mul, eval_sub, eval_X, eval_C]
                    exact mul_neg_of_neg_of_pos (by linarith) h1pos
                  linarith [hnonneg y hy_mem]
              obtain ⟨h₂, hh₂⟩ := dvd_iff_isRoot.mpr hr_root₁
              have hh₂_eq : h = (X - C r) ^ 2 * h₂ := by
                rw [hh₁, hh₂]; ring
              have hh₂_ne : h₂ ≠ 0 := by
                intro h20; apply h0; rw [hh₂_eq, h20, mul_zero]
              have hh₂_deg : h₂.natDegree + 2 = n := by
                have hd2 : ((X - C r) ^ 2 : ℝ[X]).natDegree = 2 := by
                  rw [natDegree_pow, natDegree_X_sub_C]
                rw [← hn, hh₂_eq, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero r)) hh₂_ne, hd2,
                  add_comm]
              have h2_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h₂.eval y :=
                eval_nonneg_on_Icc_of_mul_pos (f := (X - C r) ^ 2)
                  (by simpa [← hh₂_eq] using hnonneg) (r := r) (fun y _ hyr ↦ by
                    simp only [eval_pow, eval_sub, eval_X, eval_C]
                    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hyr))
              obtain ⟨C₂, D₂, hgr₂, heq₂⟩ := ih h₂.natDegree (by omega) h₂ h2_nn rfl
              let Cf : ℝ[X] := X ^ 2 - C r
              have hgr_f : IsRealQSPGraded 2 Cf 0 := by
                refine ⟨(natDegree_sub_le _ _).trans (by simp), by simp, ?_,
                  by simp⟩
                simp [Cf, sub_comp, pow_comp]
              have hmul := isRealQSPGraded_mul hgr_f hgr₂
              refine ⟨Cf * C₂ - (1 - X ^ 2) * (0 * D₂), Cf * D₂ + 0 * C₂, ?_, ?_⟩
              · simpa [hn, ← hh₂_deg, add_comm] using hmul
              · rw [qsp_sq_mul_identity, heq₂, hh₂_eq, mul_comp]
                congr 1
                simp [Cf, pow_comp, sub_comp]
        · -- Non-real conjugate pair `(z, conj z)`
          obtain ⟨h₁, hh₁⟩ := real_div_quadratic_of_complex_root h hz him
          let q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2)
          have hq_pos : ∀ y : ℝ, 0 < q.eval y := by
            intro y
            simp only [q, eval_add, eval_pow, eval_sub, eval_X, eval_C]
            have : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
            nlinarith [sq_nonneg (y - z.re)]
          have hh₁_ne : h₁ ≠ 0 := by
            intro h10; apply h0; rw [hh₁, h10, mul_zero]
          have hq_deg : q.natDegree = 2 := by
            have h1 : ((X - C z.re) ^ 2 : ℝ[X]).natDegree = 2 := by
              rw [natDegree_pow, natDegree_X_sub_C]
            have h2 : (C (z.im ^ 2) : ℝ[X]).natDegree < ((X - C z.re) ^ 2 : ℝ[X]).natDegree := by
              rw [h1, natDegree_C]; norm_num
            rw [← h1]
            exact natDegree_add_eq_left_of_natDegree_lt h2
          have hq_ne : q ≠ 0 := by
            intro hq0; have := hq_pos 0; simp [hq0] at this
          have hh₁_deg : h₁.natDegree + 2 = n := by
            rw [← hn, hh₁, natDegree_mul hq_ne hh₁_ne, hq_deg, add_comm]
          have h1_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h₁.eval y := fun y hy ↦ by
            have hprod := hnonneg y hy
            rw [hh₁, eval_mul] at hprod
            exact nonneg_of_mul_nonneg_right hprod (hq_pos y)
          obtain ⟨C₁, D₁, hgr₁, heq₁⟩ := ih h₁.natDegree (by omega) h₁ h1_nn rfl
          let a := z.re
          let b := z.im
          let c₀ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
          let c₂ : ℝ := -c₀ - Real.sqrt ((a - 1) ^ 2 + b ^ 2)
          have hc₀_sq : c₀ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
          have hrad1 : 0 ≤ (a - 1) ^ 2 + b ^ 2 := by positivity
          have hc₂_le : c₂ ≤ -1 := by
            have h1 : |a| ≤ c₀ := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
            have h2 : |a - 1| ≤ Real.sqrt ((a - 1) ^ 2 + b ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
            have htri : (1 : ℝ) ≤ |a| + |a - 1| := by
              calc
                (1 : ℝ) = |a - (a - 1)| := by norm_num
                _ ≤ |a - 0| + |0 - (a - 1)| := abs_sub_le _ _ _
                _ = |a| + |a - 1| := by simp [abs_sub_comm]
            linarith
          have hc₂_sq_ge : 1 ≤ c₂ ^ 2 := by nlinarith
          let d₁ : ℝ := Real.sqrt (c₂ ^ 2 - 1)
          have hd₁_sq : d₁ ^ 2 = c₂ ^ 2 - 1 := Real.sq_sqrt (by linarith)
          let Cf : ℝ[X] := C c₂ * X ^ 2 + C c₀
          let Df : ℝ[X] := C d₁ * X
          have hgr_f : IsRealQSPGraded 2 Cf Df := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
              exact (natDegree_C_mul_le _ _).trans (by simp)
            · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
              have hDf : Df.natDegree ≤ 1 :=
                (natDegree_C_mul_le d₁ X).trans (by simp : (X : ℝ[X]).natDegree ≤ 1)
              omega
            · simp [Cf, add_comp, mul_comp, pow_comp]
            · simp [Df, mul_comp]
          have hmul := isRealQSPGraded_mul hgr_f hgr₁
          refine ⟨Cf * C₁ - (1 - X ^ 2) * (Df * D₁), Cf * D₁ + Df * C₁, ?_, ?_⟩
          · simpa [hn, ← hh₁_deg, add_comm] using hmul
          · rw [qsp_sq_mul_identity, heq₁, hh₁, mul_comp]
            congr 1
            have hmid : 2 * c₂ * c₀ + d₁ ^ 2 = -2 * a := by
              have hc2_add : (c₂ + c₀) ^ 2 = (a - 1) ^ 2 + b ^ 2 := by
                have : c₂ + c₀ = -Real.sqrt ((a - 1) ^ 2 + b ^ 2) := by ring
                rw [this, neg_sq, Real.sq_sqrt hrad1]
              nlinarith
            have hcoef : c₂ ^ 2 - d₁ ^ 2 = 1 := by linarith
            have hlhs : Cf ^ 2 + (1 - X ^ 2) * Df ^ 2 =
                C (c₂ ^ 2 - d₁ ^ 2) * X ^ 4 + C (2 * c₂ * c₀ + d₁ ^ 2) * X ^ 2 + C (c₀ ^ 2) := by
              simp only [Cf, Df, map_sub, map_add, map_mul, map_pow, map_ofNat]
              ring
            have hrhs : q.comp (X ^ 2) = X ^ 4 + C (-2 * a) * X ^ 2 + C (a ^ 2 + b ^ 2) := by
              simp only [q, a, b, add_comp, pow_comp, sub_comp, X_comp, C_comp, map_add, map_mul,
                map_neg, map_pow, map_ofNat]
              ring
            rw [hlhs, hrhs, hcoef, hmid, hc₀_sq]
            simp

private theorem coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (m : ℕ) :
    (p.comp (-X)).coeff m = (-1 : R) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq]
    ring
  | monomial n a =>
    rw [monomial_comp, show (-X : R[X]) ^ n = C ((-1 : R) ^ n) * X ^ n by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]]
    rw [← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases hnm : n = m
    · subst hnm; simp [mul_comm]
    · simp [Ne.symm hnm]

/-- Every even real polynomial `g ∈ ℝ[X]` (`g(-X) = g(X)`) equals `h(X²)` for some `h ∈ ℝ[X]`
with `2 * h.natDegree ≤ g.natDegree`. -/
theorem even_poly_comp_sq (g : ℝ[X]) (heven : g.comp (-X) = g) :
    ∃ h : ℝ[X], h.comp (X ^ 2) = g ∧ 2 * h.natDegree ≤ g.natDegree := by
  let h : ℝ[X] := ∑ k ∈ Finset.range (g.natDegree / 2 + 1), C (g.coeff (2 * k)) * X ^ k
  have hcomp : h.comp (X ^ 2) = g := by
    ext m
    rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul,
      coeff_X_pow]
    by_cases hm : Even m
    · obtain ⟨k, rfl⟩ := hm
      by_cases hk : k < g.natDegree / 2 + 1
      · rw [Finset.sum_eq_single k]
        · simp [two_mul]
        · intro j _ hj
          have hne : k + k ≠ 2 * j := by omega
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · rw [Finset.sum_eq_zero]
        · symm
          exact coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          have hne : k + k ≠ 2 * j := by omega
          simp [hne]
    · rw [Finset.sum_eq_zero]
      · have hcoeff_neg : g.coeff m = (-1 : ℝ) ^ m * g.coeff m := by
          have := congrArg (fun p : ℝ[X] ↦ p.coeff m) heven
          rw [coeff_comp_neg_X] at this
          exact this.symm
        rw [Nat.not_even_iff_odd] at hm
        rw [hm.neg_one_pow] at hcoeff_neg
        linarith
      · intro j _
        have hne : m ≠ 2 * j := by
          intro heq
          exact hm ⟨j, by omega⟩
        simp [hne]
  refine ⟨h, hcomp, ?_⟩
  by_cases hg0 : g = 0
  · subst hg0
    have hh0 : h = 0 := by
      ext k; simp [h]
    simp [hh0]
  · have hdeg : h.natDegree ≤ g.natDegree / 2 := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
      have hk' := Finset.mem_range.mp hk
      have hterm : (C (g.coeff (2 * k)) * X ^ k).natDegree ≤ k :=
        (natDegree_C_mul_le _ _).trans (by simp)
      exact hterm.trans (by omega)
    omega

/-! ### Part 2: 2×2 Quantum Signal Processing (QSP) -/

/-- The 2×2 QSP phase rotation `Z(φ) = diag(e^{iφ}, e^{-iφ})`. -/
def qspPhase (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.exp (-(Complex.I * φ)) else Complex.exp (Complex.I * φ)

/-- The 2×2 QSP signal operator `W(x) = [[x, i√(1-x²)], [i√(1-x²), x]]`. -/
def qspSignal (x : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦
    match b₁, b₂ with
    | false, false => (x : ℂ)
    | false, true => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true, false => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true, true => (x : ℂ)

/-- The `d`-step 2×2 QSP unitary product `Z(φ₀) W(x) Z(φ₁) W(x) ⋯ W(x) Z(φ_d)`. -/
def qspMatrix : ∀ {d : ℕ}, (Fin (d + 1) → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, φ, _ => qspPhase (φ 0)
  | _ + 1, φ, x => qspPhase (φ 0) * qspSignal x * qspMatrix (fun i ↦ φ i.succ) x

/-- Entry formula for `qspPhase`. -/
theorem qspPhase_apply (φ : ℝ) (b₁ b₂ : Bool) :
    qspPhase φ b₁ b₂ =
      if b₁ = b₂ then (if b₁ then Complex.exp (-(Complex.I * φ)) else Complex.exp (Complex.I * φ))
      else 0 := by
  simp [qspPhase, Matrix.diagonal_apply]

/-- Entry formula for `qspSignal`. -/
theorem qspSignal_apply (x : ℝ) (b₁ b₂ : Bool) :
    qspSignal x b₁ b₂ =
      if b₁ = b₂ then (x : ℂ) else Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  cases b₁ <;> cases b₂ <;> simp [qspSignal]

/-- Base step of `qspMatrix`. -/
theorem qspMatrix_zero (φ : Fin 1 → ℝ) (x : ℝ) :
    qspMatrix φ x = qspPhase (φ 0) := by
  rw [qspMatrix]

/-- Recursive step of `qspMatrix`. -/
theorem qspMatrix_succ {d : ℕ} (φ : Fin (d + 2) → ℝ) (x : ℝ) :
    qspMatrix φ x = qspPhase (φ 0) * qspSignal x * qspMatrix (fun i ↦ φ i.succ) x := by
  rw [qspMatrix]

/-- Coefficient-wise complex conjugation of a polynomial in `ℂ[X]`. -/
def polyConj (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

private theorem eval_polyConj (P : ℂ[X]) (x : ℝ) :
    (polyConj P).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polyConj, Polynomial.map_add, eval_add, eval_add, star_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a => simp [polyConj]

private theorem polyConj_comp_neg_X (P : ℂ[X]) :
    (polyConj P).comp (-X) = polyConj (P.comp (-X)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polyConj, Polynomial.map_add, add_comp, add_comp, polyConj, Polynomial.map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a => simp [polyConj, monomial_comp]

private theorem natDegree_polyConj (P : ℂ[X]) : (polyConj P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (starRingEnd ℂ).injective _

private theorem coeff_polyConj (P : ℂ[X]) (k : ℕ) : (polyConj P).coeff k = star (P.coeff k) := by
  simp [polyConj, coeff_map]

private theorem qspPhase_add (φ₁ φ₂ : ℝ) :
    qspPhase φ₁ * qspPhase φ₂ = qspPhase (φ₁ + φ₂) := by
  ext i j
  cases i <;> cases j <;>
    simp [qspPhase, Matrix.mul_apply, ← Complex.exp_add] <;> ring_nf

private theorem qspPhase_zero : qspPhase 0 = 1 := by
  ext i j
  cases i <;> cases j <;> simp [qspPhase]

private theorem qspSignal_mul_self_neg (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspSignal x * qspPhase (Real.pi / 2) * qspSignal x * qspPhase (-(Real.pi / 2)) = 1 := by
  have hrad : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hpi1 : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  have hpi2 : Complex.exp (-(Complex.I * (Real.pi / 2 : ℝ))) = -Complex.I := by
    rw [Complex.exp_neg, hpi1, Complex.inv_I]
  have hpi3 : Complex.exp (Complex.I * (-(Real.pi / 2) : ℝ)) = -Complex.I := by
    simpa [Complex.ofReal_neg, mul_neg] using hpi2
  have hpi4 : Complex.exp (-(Complex.I * (-(Real.pi / 2) : ℝ))) = Complex.I := by
    simpa [Complex.ofReal_neg, mul_neg, neg_neg] using hpi1
  have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hrad]; push_cast; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  ext i j
  cases i <;> cases j <;>
    simp only [qspSignal, qspPhase, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply,
      of_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      hpi1, hpi2, hpi3, hpi4]
  · ring_nf; simp only [Complex.I_sq, hI4, hsq]; ring
  · ring
  · ring
  · ring_nf; simp only [Complex.I_sq, hI4, hsq]; ring

/-- A complex pair `(A, B)` is QSP-compatible of degree `d`. -/
def IsQSPPair (d : ℕ) (A B : ℂ[X]) : Prop :=
  A.natDegree ≤ d ∧
  (if d = 0 then B = 0 else B.natDegree + 1 ≤ d) ∧
  A.comp (-X) = (-1 : ℂ[X]) ^ d * A ∧
  B.comp (-X) = (-1 : ℂ[X]) ^ (d - 1) * B ∧
  A * polyConj A + (1 - X ^ 2) * (B * polyConj B) = 1

/-- **2×2 Quantum Signal Processing Decomposition**: every QSP-compatible pair `(A, B)` of degree
`d` is realized by a `d`-step phase sequence `φ : Fin (d + 1) → ℝ`. -/
theorem qsp_exists : ∀ (d : ℕ) (A B : ℂ[X]), IsQSPPair d A B →
    ∃ φ : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      qspMatrix φ x = Matrix.of fun b₁ b₂ ↦
        match b₁, b₂ with
        | false, false => A.eval (x : ℂ)
        | false, true => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * B.eval (x : ℂ)
        | true, false => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (polyConj B).eval (x : ℂ)
        | true, true => (polyConj A).eval (x : ℂ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A B ⟨hAdeg, hBdeg, hApar, hBpar, hnorm⟩
    rcases d with _ | d
    · -- Base case `d = 0`: `A` is a unit-modulus constant, `B = 0`
      simp only [↓reduceIte] at hBdeg
      subst hBdeg
      have hA_eq : A = C (A.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hAdeg
      have hc0 : A.coeff 0 * star (A.coeff 0) = 1 := by
        have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) hnorm
        rw [hA_eq] at h0
        simpa [polyConj, Complex.star_def] using h0
      have hnorm_c : ‖A.coeff 0‖ = 1 := by
        have hsq : (‖A.coeff 0‖ ^ 2 : ℝ) = 1 := by
          have h1 : (A.coeff 0 * starRingEnd ℂ (A.coeff 0)).re = 1 := by
            simpa [Complex.star_def] using congrArg Complex.re hc0
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h1
          exact h1
        nlinarith [norm_nonneg (A.coeff 0)]
      let φ₀ : ℝ := Complex.arg (A.coeff 0)
      have hexp : Complex.exp (Complex.I * φ₀) = A.coeff 0 := by
        have h := Complex.norm_mul_exp_arg_mul_I (A.coeff 0)
        rw [hnorm_c, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h
      have hexp_neg : Complex.exp (-(Complex.I * φ₀)) = star (A.coeff 0) := by
        rw [Complex.exp_neg, hexp]
        have hmul : A.coeff 0 * star (A.coeff 0) = 1 := hc0
        exact inv_eq_of_mul_eq_one_right hmul
      refine ⟨fun _ ↦ φ₀, fun x _ ↦ ?_⟩
      ext i j
      cases i <;> cases j
      · simp only [qspMatrix, qspPhase, Matrix.diagonal_apply, of_apply, ↓reduceIte, hexp]
        conv_rhs => rw [hA_eq]
        simp
      · simp [qspMatrix, qspPhase]
      · simp [qspMatrix, qspPhase, polyConj]
      · simp only [qspMatrix, qspPhase, Matrix.diagonal_apply, of_apply, ↓reduceIte, hexp_neg]
        conv_rhs => rw [hA_eq]
        simp [polyConj]
    · -- Inductive step `d + 1`
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hBdeg
      let a_top := A.coeff (d + 1)
      let b_top := B.coeff d
      -- Compare `X^(2(d+1))` coefficients in `A A* + (1 - X^2) B B* = 1`
      have htop_eq : ‖a_top‖ ^ 2 = ‖b_top‖ ^ 2 := by
        have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * (d + 1))) hnorm
        have hrhs : (1 : ℂ[X]).coeff (2 * (d + 1)) = 0 := by
          rw [coeff_one]; simp
        rw [hrhs] at hcoeff
        have h1 : (A * polyConj A).coeff (2 * (d + 1)) = a_top * star a_top := by
          rw [coeff_mul]
          rw [Finset.sum_eq_single (d + 1, d + 1)]
          · simp [a_top, coeff_polyConj]
          · rintro ⟨i, j⟩ hij hne
            rw [Finset.mem_antidiagonal] at hij
            by_cases hi : d + 1 < i
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hAdeg hi), zero_mul]
            · have hj : d + 1 < j := by
                by_contra hj
                exact hne (Prod.ext (by omega) (by omega))
              rw [coeff_eq_zero_of_natDegree_lt (p := polyConj A)
                (lt_of_le_of_lt (by rw [natDegree_polyConj]; exact hAdeg) hj), mul_zero]
          · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
        have h2 : ((1 - X ^ 2) * (B * polyConj B)).coeff (2 * (d + 1)) = -(b_top * star b_top) := by
          have hBprod_deg : (B * polyConj B).natDegree ≤ 2 * d := by
            have := natDegree_mul_le (p := B) (q := polyConj B)
            rw [natDegree_polyConj] at this
            omega
          have hsub : ((1 - X ^ 2) * (B * polyConj B)).coeff (2 * (d + 1)) =
              (B * polyConj B).coeff (2 * (d + 1)) - (B * polyConj B).coeff (2 * d) := by
            rw [sub_mul, one_mul, coeff_sub, mul_comm (X ^ 2), coeff_mul_X_pow']
            have hge : 2 ≤ 2 * (d + 1) := by omega
            have h2d : 2 * (d + 1) - 2 = 2 * d := by omega
            simp [hge, h2d]
          rw [hsub, coeff_eq_zero_of_natDegree_lt (by omega : (B * polyConj B).natDegree < 2 * (d +
            1)),
            zero_sub]
          congr 1
          rw [coeff_mul]
          rw [Finset.sum_eq_single (d, d)]
          · simp [b_top, coeff_polyConj]
          · rintro ⟨i, j⟩ hij hne
            rw [Finset.mem_antidiagonal] at hij
            by_cases hi : d < i
            · rw [coeff_eq_zero_of_natDegree_lt (p := B) (by omega), zero_mul]
            · have hj : d < j := by
                by_contra hj
                exact hne (Prod.ext (by omega) (by omega))
              rw [coeff_eq_zero_of_natDegree_lt (p := polyConj B)
                (by rw [natDegree_polyConj]; omega), mul_zero]
          · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
        rw [coeff_add, h1, h2] at hcoeff
        have hre := congrArg Complex.re hcoeff
        have ha : (a_top * star a_top).re = ‖a_top‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hb : (b_top * star b_top).re = ‖b_top‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp only [Complex.add_re, Complex.neg_re, ha, hb, Complex.zero_re] at hre
        linarith
      by_cases ha0 : a_top = 0
      · -- Leading coefficients vanish: drop degree by 2!
        have hb0 : b_top = 0 := by
          have : ‖b_top‖ ^ 2 = 0 := by rw [← htop_eq, ha0]; simp
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        rcases d with _ | d'
        · -- `d + 1 = 1`, `a_top = 0`, `b_top = 0` contradicts `A A* + (1 - X^2) B B* = 1`
          have hB0 : B = 0 := by
            ext k
            rcases k with _ | k
            · exact hb0
            · exact coeff_eq_zero_of_natDegree_lt (by omega)
          have hA0 : A = 0 := by
            ext k
            rcases k with _ | _ | k
            · have h0 : A.coeff 0 = -A.coeff 0 := by
                simpa [coeff_comp_neg_X] using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hApar
              have h2 : (2 : ℂ) * A.coeff 0 = 0 := by
                have := congrArg (· + A.coeff 0) h0
                ring_nf at this ⊢; exact this
              exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
            · exact ha0
            · exact coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hA0, hB0] at hnorm
          simp at hnorm
        · -- `d + 1 = d' + 2`: `(A, B)` is QSP-compatible of degree `d'`!
          have hAdeg' : A.natDegree ≤ d' := by
            refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
            by_cases hk1 : k = d' + 1
            · subst hk1
              have hp := congrArg (fun p : ℂ[X] ↦ p.coeff (d' + 1)) hApar
              rw [coeff_comp_neg_X, coeff_neg_one_pow_mul] at hp
              have hsign : (-1 : ℂ) ^ (d' + 1) = -((-1 : ℂ) ^ (d' + 2)) := by
                rw [pow_succ]; ring
              rw [hsign, neg_mul] at hp
              have h2 : (2 : ℂ) * ((-1 : ℂ) ^ (d' + 2) * A.coeff (d' + 1)) = 0 := by
                have := congrArg (· + (-1 : ℂ) ^ (d' + 2) * A.coeff (d' + 1)) hp
                ring_nf at this ⊢; exact this.symm
              have hne : (-1 : ℂ) ^ (d' + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
              exact (mul_eq_zero.mp
                ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left hne
            · by_cases hk2 : k = d' + 2
              · subst hk2; exact ha0
              · exact coeff_eq_zero_of_natDegree_lt (by omega)
          have hBdeg' : if d' = 0 then B = 0 else B.natDegree + 1 ≤ d' := by
            have hBc : ∀ k ≥ d', B.coeff k = 0 := by
              intro k hk
              by_cases hk0 : k = d'
              · subst k
                have hp := congrArg (fun p : ℂ[X] ↦ p.coeff d') hBpar
                rw [coeff_comp_neg_X, coeff_neg_one_pow_mul] at hp
                simp only [Nat.add_sub_cancel] at hp
                have hsign : (-1 : ℂ) ^ (d' + 1) = -((-1 : ℂ) ^ d') := by
                  rw [pow_succ]; ring
                rw [hsign, neg_mul] at hp
                have h2 : (2 : ℂ) * ((-1 : ℂ) ^ d' * B.coeff d') = 0 := by
                  have := congrArg (· + (-1 : ℂ) ^ d' * B.coeff d') hp
                  ring_nf at this ⊢; exact this
                have hne : (-1 : ℂ) ^ d' ≠ 0 := pow_ne_zero _ (by norm_num)
                exact (mul_eq_zero.mp
                ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left hne
              · by_cases hk1 : k = d' + 1
                · subst hk1; exact hb0
                · exact coeff_eq_zero_of_natDegree_lt (by omega)
            by_cases hd0 : d' = 0
            · subst hd0
              simp only [↓reduceIte]
              ext k; exact hBc k (Nat.zero_le k)
            · simp only [hd0, ↓reduceIte]
              have hle : B.natDegree ≤ d' - 1 :=
                natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hBc k (by omega)
              omega
          have hApar' : A.comp (-X) = (-1 : ℂ[X]) ^ d' * A := by
            rw [hApar, pow_succ, pow_succ]; ring
          have hBpar' : B.comp (-X) = (-1 : ℂ[X]) ^ (d' - 1) * B := by
            by_cases hd0 : d' = 0
            · subst hd0
              simp only [↓reduceIte] at hBdeg'
              simp [hBdeg']
            · have heq : d' + 2 - 1 = d' - 1 + 2 := by omega
              rw [hBpar, heq, pow_add]; ring
          obtain ⟨ψ, hψ⟩ := ih d' (by omega) A B ⟨hAdeg', hBdeg', hApar', hBpar', hnorm⟩
          -- Prepend two phases `(0, π/2)` and add `-π/2` to `ψ 0`:
          -- `Z(0) W(x) Z(π/2) W(x) Z(-π/2 + ψ 0) ... = 1 * qspMatrix ψ x`
          let φ : Fin (d' + 3) → ℝ := fun i ↦
            Fin.cases 0 (fun j ↦ Fin.cases (Real.pi / 2)
              (fun k ↦ if k.val = 0 then ψ 0 - Real.pi / 2 else ψ k) j) i
          refine ⟨φ, fun x hx ↦ ?_⟩
          have htail : qspMatrix (fun i : Fin (d' + 1) ↦ φ i.succ.succ) x =
              qspPhase (-(Real.pi / 2)) * qspMatrix ψ x := by
            cases d' with
            | zero =>
              simp only [qspMatrix, φ, Fin.cases_succ, Fin.val_zero, ↓reduceIte]
              rw [qspPhase_add]
              congr 1; ring
            | succ m =>
              simp only [qspMatrix, φ, Fin.cases_succ, Fin.val_zero, ↓reduceIte]
              have hrest : (fun i : Fin (m + 1) ↦
                  if (i.succ : Fin (m + 2)).val = 0 then ψ 0 - Real.pi / 2 else ψ i.succ) =
                  fun i : Fin (m + 1) ↦ ψ i.succ := by
                ext i; simp [Fin.val_succ]
              rw [hrest, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qspPhase_add]
              congr 2
              congr 1; ring
          have hstep : qspMatrix φ x =
              qspPhase 0 * qspSignal x * (qspPhase (Real.pi / 2) * qspSignal x *
                qspMatrix (fun i : Fin (d' + 1) ↦ φ i.succ.succ) x) := by
            simp only [qspMatrix, φ, Fin.cases_zero, Fin.cases_succ]
          rw [hstep, htail, qspPhase_zero, one_mul]
          have hassoc : qspSignal x * (qspPhase (Real.pi / 2) * qspSignal x *
              (qspPhase (-(Real.pi / 2)) * qspMatrix ψ x)) =
              (qspSignal x * qspPhase (Real.pi / 2) * qspSignal x * qspPhase (-(Real.pi / 2))) *
                qspMatrix ψ x := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, qspSignal_mul_self_neg x hx, one_mul]
          exact hψ x hx
      · -- Nonzero leading coefficients `a_top ≠ 0`, `b_top ≠ 0`, `‖a_top‖ = ‖b_top‖`
        have hb0 : b_top ≠ 0 := by
          intro h; apply ha0
          have : ‖a_top‖ ^ 2 = 0 := by rw [htop_eq, h]; simp
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have hratio_norm : ‖a_top / star b_top‖ = 1 := by
          rw [norm_div, norm_star]
          have hnorm_eq : ‖a_top‖ = ‖b_top‖ := by
            nlinarith [norm_nonneg a_top, norm_nonneg b_top]
          rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hb0)]
        let φ₀ : ℝ := Complex.arg (a_top / star b_top) / 2
        have h2φ : Complex.exp (Complex.I * (2 * (φ₀ : ℂ))) = a_top / star b_top := by
          have h := Complex.norm_mul_exp_arg_mul_I (a_top / star b_top)
          rw [hratio_norm, Complex.ofReal_one, one_mul] at h
          have heq : Complex.I * (2 * (φ₀ : ℂ)) = Complex.arg (a_top / star b_top) * Complex.I := by
            simp only [φ₀]; push_cast; ring
          rw [heq]
          exact h
        have hkill : Complex.exp (-(Complex.I * φ₀)) * a_top =
            Complex.exp (Complex.I * φ₀) * star b_top := by
          have hexp_ne : Complex.exp (-(Complex.I * φ₀)) ≠ 0 := Complex.exp_ne_zero _
          have hmul : Complex.exp (Complex.I * (2 * (φ₀ : ℂ))) =
              Complex.exp (Complex.I * φ₀) / Complex.exp (-(Complex.I * φ₀)) := by
            rw [Complex.exp_neg, div_inv_eq_mul, ← Complex.exp_add]
            congr 1; ring
          rw [hmul] at h2φ
          have hsb : star b_top ≠ 0 := star_ne_zero.mpr hb0
          have hcross := (div_eq_div_iff hexp_ne hsb).mp h2φ
          linear_combination -hcross
        have hkill2 : Complex.exp (-(Complex.I * φ₀)) * b_top =
            Complex.exp (Complex.I * φ₀) * star a_top := by
          have hstar := congrArg star hkill
          simp only [star_mul', Complex.star_def] at hstar
          have hconj1 : starRingEnd ℂ (Complex.exp (-(Complex.I * φ₀))) =
              Complex.exp (Complex.I * φ₀) := by
            rw [← Complex.exp_conj]; simp
          have hconj2 : starRingEnd ℂ (Complex.exp (Complex.I * φ₀)) =
              Complex.exp (-(Complex.I * φ₀)) := by
            rw [← Complex.exp_conj]; simp
          rw [hconj1, hconj2] at hstar
          simpa [Complex.star_def, mul_comm] using hstar.symm
        let eMinus : ℂ := Complex.exp (-(Complex.I * φ₀))
        let ePlus : ℂ := Complex.exp (Complex.I * φ₀)
        have he_mul : eMinus * ePlus = 1 := by
          simp only [eMinus, ePlus, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        have he_star1 : star eMinus = ePlus := by
          simp only [eMinus, ePlus, Complex.star_def, ← Complex.exp_conj]; simp
        have he_star2 : star ePlus = eMinus := by
          simp only [eMinus, ePlus, Complex.star_def, ← Complex.exp_conj]; simp
        let A' : ℂ[X] := C eMinus * (X * A) + C ePlus * ((1 - X ^ 2) * polyConj B)
        let B' : ℂ[X] := C eMinus * (X * B) - C ePlus * polyConj A
        have hA'_par : A'.comp (-X) = (-1 : ℂ[X]) ^ d * A' := by
          simp only [A', add_comp, mul_comp, C_comp, X_comp, sub_comp, pow_comp, one_comp,
            hApar, polyConj_comp_neg_X, hBpar, Nat.add_sub_cancel]
          have h1 : (-X : ℂ[X]) * ((-1 : ℂ[X]) ^ (d + 1) * A) = (-1 : ℂ[X]) ^ d * (X * A) := by
            rw [pow_succ]; ring
          have h2 : (1 - (-X) ^ 2 : ℂ[X]) = 1 - X ^ 2 := by ring
          have h3 : polyConj ((-1 : ℂ[X]) ^ d * B) = (-1 : ℂ[X]) ^ d * polyConj B := by
            simp [polyConj]
          rw [h1, h2, h3]; ring
        have hB'_par : B'.comp (-X) = (-1 : ℂ[X]) ^ (d - 1) * B' := by
          by_cases hd0 : d = 0
          · subst hd0
            -- Show `B' = 0` directly when `d = 0`!
            have hA1 : A = C a_top * X := by
              ext k
              rcases k with _ | _ | k
              · have h0 : A.coeff 0 = -A.coeff 0 := by
                  simpa [coeff_comp_neg_X] using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hApar
                have h2 : (2 : ℂ) * A.coeff 0 = 0 := by
                  have := congrArg (· + A.coeff 0) h0
                  ring_nf at this ⊢; exact this
                simp [(mul_eq_zero.mp h2).resolve_left (by norm_num)]
              · simp [a_top]
              · simp [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k + 2)]
            have hB1 : B = C b_top := Polynomial.eq_C_of_natDegree_le_zero (by omega)
            have hB'0 : B' = 0 := by
              have hpa : polyConj A = C (star a_top) * X := by
                rw [hA1]; simp [polyConj]
              simp only [B', hB1, hpa]
              have : C eMinus * (X * C b_top) - C ePlus * (C (star a_top) * X) =
                  C (eMinus * b_top - ePlus * star a_top) * X := by
                simp only [map_sub, map_mul]; ring
              rw [this, show eMinus * b_top - ePlus * star a_top = 0 from sub_eq_zero.mpr hkill2]
              simp
            simp [hB'0]
          · simp only [B', sub_comp, mul_comp, C_comp, X_comp, hBpar, polyConj_comp_neg_X, hApar,
              Nat.add_sub_cancel]
            have hpa : polyConj ((-1 : ℂ[X]) ^ (d + 1) * A) =
              (-1 : ℂ[X]) ^ (d + 1) * polyConj A := by
              simp [polyConj]
            rw [hpa]
            have h1 : (-X : ℂ[X]) * ((-1 : ℂ[X]) ^ d * B) = (-1 : ℂ[X]) ^ (d - 1) * (X * B) := by
              have heq : d = d - 1 + 1 := by omega
              conv_lhs => rw [heq, pow_succ]
              ring
            have h2 : (-1 : ℂ[X]) ^ (d + 1) = (-1 : ℂ[X]) ^ (d - 1) := by
              have heq : d + 1 = d - 1 + 2 := by omega
              rw [heq, pow_add]; ring
            rw [h1, h2]; ring
        have hA'_deg : A'.natDegree ≤ d := by
          refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          by_cases hk1 : k = d + 1
          · subst k
            have hp := congrArg (fun p : ℂ[X] ↦ p.coeff (d + 1)) hA'_par
            rw [coeff_comp_neg_X, coeff_neg_one_pow_mul] at hp
            have hsign : (-1 : ℂ) ^ (d + 1) = -((-1 : ℂ) ^ d) := by rw [pow_succ]; ring
            rw [hsign, neg_mul] at hp
            have h2 : (2 : ℂ) * ((-1 : ℂ) ^ d * A'.coeff (d + 1)) = 0 := by
              have := congrArg (· + (-1 : ℂ) ^ d * A'.coeff (d + 1)) hp
              ring_nf at this ⊢; exact this.symm
            have hne : (-1 : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left hne
          · by_cases hk2 : k = d + 2
            · subst k
              simp only [A', coeff_add, coeff_C_mul, coeff_X_mul, sub_mul, one_mul, coeff_sub,
                mul_comm (X ^ 2), coeff_mul_X_pow']
              have hge : 2 ≤ d + 2 := by omega
              have hB0' : (polyConj B).coeff (d + 2) = 0 :=
                coeff_eq_zero_of_natDegree_lt (by rw [natDegree_polyConj]; omega)
              simp only [hge, ↓reduceIte, hB0', zero_sub, mul_neg, coeff_polyConj]
              exact sub_eq_zero.mpr hkill
            · have hdegA' : A'.natDegree ≤ d + 2 := by
                refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
                · exact (natDegree_C_mul_le _ _).trans
                    ((natDegree_mul_le).trans (by simp; omega))
                · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
                  have h12 : ((1 : ℂ[X]) - X ^ 2).natDegree ≤ 2 :=
                    (natDegree_sub_le _ _).trans (by simp)
                  rw [natDegree_polyConj]; omega
              exact coeff_eq_zero_of_natDegree_lt (by omega)
        have hB'_deg : if d = 0 then B' = 0 else B'.natDegree + 1 ≤ d := by
          have hBc : ∀ k ≥ d, B'.coeff k = 0 := by
            intro k hk
            by_cases hk0 : k = d
            · subst k
              by_cases hd0 : d = 0
              · subst hd0
                simp only [B', coeff_sub, coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_sub,
                  coeff_polyConj]
                have h0 : A.coeff 0 = -A.coeff 0 := by
                  simpa [coeff_comp_neg_X] using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hApar
                have h2 : (2 : ℂ) * A.coeff 0 = 0 := by
                  have := congrArg (· + A.coeff 0) h0
                  ring_nf at this ⊢; exact this
                have ha00 : A.coeff 0 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
                simp [ha00]
              · have hp := congrArg (fun p : ℂ[X] ↦ p.coeff d) hB'_par
                rw [coeff_comp_neg_X, coeff_neg_one_pow_mul] at hp
                have hsign : (-1 : ℂ) ^ d = -((-1 : ℂ) ^ (d - 1)) := by
                  have heq : d = d - 1 + 1 := by omega
                  conv_lhs => rw [heq, pow_succ]
                  ring
                rw [hsign, neg_mul] at hp
                have h2 : (2 : ℂ) * ((-1 : ℂ) ^ (d - 1) * B'.coeff d) = 0 := by
                  have := congrArg (· + (-1 : ℂ) ^ (d - 1) * B'.coeff d) hp
                  ring_nf at this ⊢; exact this.symm
                have hne : (-1 : ℂ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
                exact (mul_eq_zero.mp
                ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left hne
            · by_cases hk1 : k = d + 1
              · subst k
                simp only [B', coeff_sub, coeff_C_mul, coeff_X_mul, coeff_polyConj]
                exact sub_eq_zero.mpr hkill2
              · have hdegB' : B'.natDegree ≤ d + 1 := by
                  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
                  · exact (natDegree_C_mul_le _ _).trans
                      ((natDegree_mul_le).trans (by simp; omega))
                  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_polyConj]; exact hAdeg)
                exact coeff_eq_zero_of_natDegree_lt (by omega)
          by_cases hd0 : d = 0
          · subst hd0
            simp only [↓reduceIte]
            ext k; exact hBc k (Nat.zero_le k)
          · simp only [hd0, ↓reduceIte]
            have hle : B'.natDegree ≤ d - 1 :=
              natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hBc k (by omega)
            omega
        have hnorm' : A' * polyConj A' + (1 - X ^ 2) * (B' * polyConj B') = 1 := by
          have hpA' : polyConj A' = C ePlus * (X * polyConj A) + C eMinus * ((1 - X ^ 2) * B) := by
            have hpp : polyConj (polyConj B) = B := by
              ext k; simp [coeff_polyConj]
            simp only [A', polyConj, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
              Polynomial.map_pow, map_C, map_X, Polynomial.map_one]
            change C (star eMinus) * (X * polyConj A) +
                C (star ePlus) * ((1 - X ^ 2) * polyConj (polyConj B)) =
                C ePlus * (X * polyConj A) + C eMinus * ((1 - X ^ 2) * B)
            rw [he_star1, he_star2, hpp]
          have hpB' : polyConj B' = C ePlus * (X * polyConj B) - C eMinus * A := by
            have hpp : polyConj (polyConj A) = A := by
              ext k; simp [coeff_polyConj]
            simp only [B', polyConj, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X]
            change C (star eMinus) * (X * polyConj B) - C (star ePlus) * polyConj (polyConj A) =
                C ePlus * (X * polyConj B) - C eMinus * A
            rw [he_star1, he_star2, hpp]
          have hCmul : (C eMinus : ℂ[X]) * C ePlus = 1 := by rw [← C_mul, he_mul, map_one]
          rw [hpA', hpB']
          calc
            A' * (C ePlus * (X * polyConj A) + C eMinus * ((1 - X ^ 2) * B)) +
                (1 - X ^ 2) * (B' * (C ePlus * (X * polyConj B) - C eMinus * A))
                = (C eMinus * C ePlus) * (A * polyConj A + (1 - X ^ 2) * (B * polyConj B)) := by
              simp only [A', B']; ring
            _ = 1 := by rw [hCmul, hnorm, mul_one]
        obtain ⟨ψ, hψ⟩ :=
          ih d (Nat.lt_succ_self d) A' B' ⟨hA'_deg, hB'_deg, hA'_par, hB'_par, hnorm'⟩
        let φ : Fin (d + 2) → ℝ := Fin.cons φ₀ ψ
        refine ⟨φ, fun x hx ↦ ?_⟩
        have hstep : qspMatrix φ x = qspPhase φ₀ * qspSignal x * qspMatrix ψ x := by
          simp [qspMatrix, φ]
        rw [hstep, hψ x hx]
        have hrad : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) = 1 - (x : ℂ) ^ 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hrad]; push_cast; ring
        have hAe : A'.eval (x : ℂ) = eMinus * (x : ℂ) * A.eval (x : ℂ) +
            ePlus * (1 - (x : ℂ) ^ 2) * (polyConj B).eval (x : ℂ) := by
          simp [A']; ring
        have hBe : B'.eval (x : ℂ) = eMinus * (x : ℂ) * B.eval (x : ℂ) -
            ePlus * (polyConj A).eval (x : ℂ) := by
          simp [B']; ring
        have hpAe : (polyConj A').eval (x : ℂ) = ePlus * (x : ℂ) * (polyConj A).eval (x : ℂ) +
            eMinus * (1 - (x : ℂ) ^ 2) * B.eval (x : ℂ) := by
          rw [eval_polyConj, hAe]
          simp only [star_add, star_mul', star_sub, star_one, star_pow, Complex.star_def,
            Complex.conj_ofReal]
          have h1 : starRingEnd ℂ eMinus = ePlus := he_star1
          have h2 : starRingEnd ℂ ePlus = eMinus := he_star2
          have h3 : starRingEnd ℂ (A.eval (x : ℂ)) = (polyConj A).eval (x : ℂ) :=
            (eval_polyConj A x).symm
          have h4 : starRingEnd ℂ ((polyConj B).eval (x : ℂ)) = B.eval (x : ℂ) := by
            rw [eval_polyConj]; simp
          rw [h1, h2, h3, h4]
        have hpBe : (polyConj B').eval (x : ℂ) = ePlus * (x : ℂ) * (polyConj B).eval (x : ℂ) -
            eMinus * A.eval (x : ℂ) := by
          rw [eval_polyConj, hBe]
          simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
          have h1 : starRingEnd ℂ eMinus = ePlus := he_star1
          have h2 : starRingEnd ℂ ePlus = eMinus := he_star2
          have h3 : starRingEnd ℂ (B.eval (x : ℂ)) = (polyConj B).eval (x : ℂ) :=
            (eval_polyConj B x).symm
          have h4 : starRingEnd ℂ ((polyConj A).eval (x : ℂ)) = A.eval (x : ℂ) := by
            rw [eval_polyConj]; simp
          rw [h1, h2, h3, h4]
        have he_mul' : ePlus * eMinus = 1 := by
          rw [mul_comm]; exact he_mul
        have heP : Complex.exp (Complex.I * φ₀) = ePlus := rfl
        have heM : Complex.exp (-(Complex.I * φ₀)) = eMinus := rfl
        have hsq2 : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
          rw [sq]; exact hsq
        ext i j
        cases i <;> cases j
        · simp only [qspPhase, qspSignal, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply,
            of_apply, Bool.false_eq_true, ↓reduceIte, hAe, hpBe, heP, heM]
          ring_nf
          simp only [Complex.I_sq, hsq2]
          linear_combination A.eval (x : ℂ) * he_mul'
        · simp only [qspPhase, qspSignal, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply,
            of_apply, Bool.false_eq_true, ↓reduceIte, hBe, hpAe, heP, heM]
          linear_combination
            Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * B.eval (x : ℂ) * he_mul'
        · simp only [qspPhase, qspSignal, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply,
            of_apply, Bool.true_eq_false, ↓reduceIte, hAe, hpBe, heP, heM]
          linear_combination
            Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (polyConj B).eval (x : ℂ) * he_mul
        · simp only [qspPhase, qspSignal, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply,
            of_apply, Bool.true_eq_false, ↓reduceIte, hBe, hpAe, heP, heM]
          ring_nf
          simp only [Complex.I_sq, hsq2]
          linear_combination (polyConj A).eval (x : ℂ) * he_mul

/-- **Real-Part QSP Theorem**: for any real polynomial `P ∈ ℝ[X]` of degree `≤ d`, parity
`d mod 2`, and `|P(x)| ≤ 1` for all `x ∈ [-1, 1]`, there exists a `d`-step QSP phase vector
`φ : Fin (d + 1) → ℝ` such that `Re((qspMatrix φ x) false false) = P.eval x` for all
`x ∈ [-1, 1]`. -/
theorem qsp_real_part_exists {d : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    (hpar : P.comp (-X) = (-1 : ℝ[X]) ^ d * P)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ∃ φ : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ((qspMatrix φ x false false + star (qspMatrix φ x false false)) / 2) =
        ((P.eval x : ℝ) : ℂ) := by
  let g : ℝ[X] := 1 - P ^ 2
  have hg_even : g.comp (-X) = g := by
    simp only [g, sub_comp, one_comp, pow_comp, hpar, mul_pow]
    have : ((-1 : ℝ[X]) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [this, one_mul]
  obtain ⟨h, hh_comp, hh_deg⟩ := even_poly_comp_sq g hg_even
  have hh_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h.eval y := by
    intro y hy
    have hsq : Real.sqrt y ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.mpr hy.2⟩
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval (Real.sqrt y)) hh_comp
    simp only [eval_comp, eval_pow, eval_X, Real.sq_sqrt hy.1, g, eval_sub, eval_one] at hev
    rw [hev]
    have hb := abs_le.mp (hbdd _ hsq)
    nlinarith
  obtain ⟨C₀, D₀, hgr₀, heq₀⟩ := real_qsp_factorization h hh_nn
  have hdeg_le : h.natDegree ≤ d := by
    have hg_deg : g.natDegree ≤ 2 * d := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [natDegree_pow]; omega
    omega
  obtain ⟨C₁, D₁, hgr₁, heq₁⟩ := real_qsp_pad hgr₀ (d - h.natDegree)
  have hadd : h.natDegree + (d - h.natDegree) = d := Nat.add_sub_of_le hdeg_le
  rw [hadd] at hgr₁
  rw [heq₀, hh_comp] at heq₁
  let A : ℂ[X] := P.map (algebraMap ℝ ℂ) + C Complex.I * C₁.map (algebraMap ℝ ℂ)
  let B : ℂ[X] := D₁.map (algebraMap ℝ ℂ)
  obtain ⟨hC₁deg, hD₁deg, hC₁par, hD₁par⟩ := hgr₁
  have hPair : IsQSPPair d A B := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_map_eq_of_injective Complex.ofReal_injective]; exact hdeg
      · exact (natDegree_C_mul_le _ _).trans
          (by rw [natDegree_map_eq_of_injective Complex.ofReal_injective]; exact hC₁deg)
    · by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte] at hD₁deg ⊢
        simp [B, hD₁deg]
      · simp only [hd0, ↓reduceIte] at hD₁deg ⊢
        rw [natDegree_map_eq_of_injective Complex.ofReal_injective]
        exact hD₁deg
    · have h1 : (P.map (algebraMap ℝ ℂ)).comp (-X) =
          (-1 : ℂ[X]) ^ d * P.map (algebraMap ℝ ℂ) := by
        have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hpar
        simpa [Polynomial.map_comp] using this
      have h2 : (C₁.map (algebraMap ℝ ℂ)).comp (-X) =
          (-1 : ℂ[X]) ^ d * C₁.map (algebraMap ℝ ℂ) := by
        have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hC₁par
        simpa [Polynomial.map_comp] using this
      simp only [A, add_comp, mul_comp, C_comp, h1, h2]
      ring
    · have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hD₁par
      simpa [B, Polynomial.map_comp] using this
    · have hp_real : ∀ Q : ℝ[X], polyConj (Q.map (algebraMap ℝ ℂ)) = Q.map (algebraMap ℝ ℂ) := by
        intro Q
        ext k
        simp [coeff_polyConj, coeff_map]
      have hpA : polyConj A = P.map (algebraMap ℝ ℂ) - C Complex.I * C₁.map (algebraMap ℝ ℂ) := by
        simp only [A, polyConj, Polynomial.map_add, Polynomial.map_mul, map_C]
        change polyConj (P.map (algebraMap ℝ ℂ)) +
            C (star Complex.I) * polyConj (C₁.map (algebraMap ℝ ℂ)) = _
        rw [hp_real P, hp_real C₁]
        simp [sub_eq_add_neg]
      have hpB : polyConj B = B := hp_real D₁
      rw [hpA, hpB]
      have hmapped := congrArg (Polynomial.map (algebraMap ℝ ℂ)) heq₁
      simp only [g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_one, map_X] at hmapped
      have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
        rw [← C_pow, Complex.I_sq, map_neg, map_one]
      calc
        A * (P.map (algebraMap ℝ ℂ) - C Complex.I * C₁.map (algebraMap ℝ ℂ)) +
            (1 - X ^ 2) * (B * B)
            = P.map (algebraMap ℝ ℂ) ^ 2 - (C Complex.I) ^ 2 * C₁.map (algebraMap ℝ ℂ) ^ 2 +
              (1 - X ^ 2) * D₁.map (algebraMap ℝ ℂ) ^ 2 := by
          simp only [A, B]; ring
        _ = P.map (algebraMap ℝ ℂ) ^ 2 +
            (C₁.map (algebraMap ℝ ℂ) ^ 2 + (1 - X ^ 2) * D₁.map (algebraMap ℝ ℂ) ^ 2) := by
          rw [hI2]; ring
        _ = 1 := by rw [hmapped]; ring
  obtain ⟨φ, hφ⟩ := qsp_exists d A B hPair
  refine ⟨φ, fun x hx ↦ ?_⟩
  rw [hφ x hx]
  simp only [of_apply, A, eval_add, eval_mul, eval_C, eval_map_ofReal]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring


end Papers.arxiv_2502_07571
