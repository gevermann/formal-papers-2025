module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Papers.arxiv_2504_15841.GaussianDVR
public import Papers.arxiv_2504_15841.JacobiPoly

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_15841.LaguerrePoly

/-!
# Legendre Orthogonal Polynomials and 2-Point Gauss–Legendre DVR (Appendix B.II)

This module formalizes the Legendre specialization (`α = β = 0`, `main.tex:594-602`) of Pliś and
Zak (arXiv:2504.15841), bridging `legendrePoly` to Mathlib's `Polynomial.shiftedLegendre`, and
constructs the concrete 2-point Gauss–Legendre quadrature rule witnessing `GaussianQuadrature`,
the `2 × 2` orthogonal DVR matrix, and the `main.tex:78` weight-formula note.

## Main definitions
* `Papers.arxiv_2504_15841.legendrePoly`: Legendre polynomial `P_n = P_n^{(0,0)} ∈ ℝ[X]`.
* `Papers.arxiv_2504_15841.legendreOrthoSystem`: `OrthogonalPolySystem` on `(-1, 1)`.
* `Papers.arxiv_2504_15841.gaussLegendre2`: concrete 2-point Gauss–Legendre `GaussianQuadrature`.

## Main results
* `Papers.arxiv_2504_15841.legendrePoly_eq_shiftedLegendre`, `legendrePoly_rodrigues`,
  `legendrePoly_eval_recurrence`, `legendrePoly_l2Norm`, `legendrePoly_dvr_recurrence`:
  Legendre Rodrigues formula, Mathlib bridge, three-term recurrence, `L²` norm, and DVR recurrence
  (`main.tex:594-602`).
* `Papers.arxiv_2504_15841.gaussLegendre2_dvrMatrix` and
  `sourceNote_quadrature_weight_missing_sq_counterexample`: concrete `2 × 2` Gauss–Legendre DVR
  matrix and disproof of the un-squared norm typo in `main.tex:78`.
-/

public section

namespace Papers.arxiv_2504_15841

open MeasureTheory Polynomial Set Filter
open scoped Topology ENNReal

/-- Legendre polynomial `P_n = P_n^{(0,0)} ∈ ℝ[X]` (`main.tex:594-598`). -/
noncomputable def legendrePoly (n : ℕ) : Polynomial ℝ := jacobiPoly 0 0 n

/-- `P_0 = 1`. -/
@[simp]
theorem legendrePoly_zero : legendrePoly 0 = 1 := jacobiPoly_zero 0 0

/-- `P_1 = X`. -/
theorem legendrePoly_one : legendrePoly 1 = X := by
  rw [legendrePoly, jacobiPoly_one]
  norm_num

/-- `P_2 = (3/2) X^2 - 1/2`. -/
theorem legendrePoly_two : legendrePoly 2 = C (3 / 2 : ℝ) * X ^ 2 - C (1 / 2 : ℝ) := by
  have h := jacobiPoly_recurrence (α := 0) (β := 0) (by norm_num) (by norm_num) (le_refl 2)
  simp only [Nat.reduceSub, Nat.cast_ofNat, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, map_zero, add_zero] at h
  change C (2 * 2 * 2 * (2 * 2 - 2)) * legendrePoly 2 =
      C (2 * 2 - 1) * (C (2 * 2 * (2 * 2 - 2)) * X) * legendrePoly 1 -
        C (2 * (2 - 1) * (2 - 1) * (2 * 2)) * legendrePoly 0 at h
  rw [legendrePoly_one, legendrePoly_zero] at h
  have h16 : C (16 : ℝ) * legendrePoly 2 = C (24 : ℝ) * X ^ 2 - C (8 : ℝ) := by
    have hnorm : C (2 * 2 * 2 * (2 * 2 - 2) : ℝ) = C (16 : ℝ) := by norm_num
    have hnorm2 : C (2 * 2 - 1 : ℝ) * (C (2 * 2 * (2 * 2 - 2) : ℝ) * X) * X =
        C (24 : ℝ) * X ^ 2 := by
      have ha : (2 * 2 - 1 : ℝ) = 3 := by norm_num
      have hb : (2 * 2 * (2 * 2 - 2) : ℝ) = 8 := by norm_num
      rw [ha, hb]
      calc C (3 : ℝ) * (C (8 : ℝ) * X) * X
          = (C (3 : ℝ) * C (8 : ℝ)) * (X * X) := by ring
        _ = C (24 : ℝ) * X ^ 2 := by rw [← map_mul]; norm_num; ring
    have hnorm3 : C (2 * (2 - 1) * (2 - 1) * (2 * 2) : ℝ) * 1 = C (8 : ℝ) := by norm_num
    rw [hnorm, hnorm2, hnorm3] at h
    exact h
  have hmul := congrArg (fun p : Polynomial ℝ ↦ C ((16 : ℝ)⁻¹) * p) h16
  rw [← mul_assoc, ← map_mul, mul_sub, ← mul_assoc, ← map_mul, ← map_mul] at hmul
  norm_num at hmul
  exact hmul

/-- Rodrigues' formula for Legendre polynomials (`main.tex:598`):
`P_n(x) = (1 / (2^n n!)) * (d/dx)^n ((x^2 - 1)^n)` for all `x : ℝ`. -/
theorem legendrePoly_rodrigues (n : ℕ) (x : ℝ) :
    (legendrePoly n).eval x =
      (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        iteratedDeriv n (fun t : ℝ ↦ (t ^ 2 - 1) ^ n) x := by
  have hpoly : ∀ t : ℝ, (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        iteratedDeriv n (fun s : ℝ ↦ (s ^ 2 - 1) ^ n) t =
      (C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * derivative^[n] ((X ^ 2 - 1) ^ n)).eval t := by
    intro t
    rw [eval_mul, eval_C]
    congr 1
    have hind : ∀ (k : ℕ) (q : Polynomial ℝ),
        iteratedDeriv k (fun s : ℝ ↦ q.eval s) t = (derivative^[k] q).eval t := by
      intro k
      induction k generalizing t with
      | zero => intro q; simp
      | succ k ih =>
        intro q
        rw [iteratedDeriv_succ, Function.iterate_succ_apply']
        have heq : iteratedDeriv k (fun s : ℝ ↦ q.eval s) = fun s ↦ (derivative^[k] q).eval s :=
          funext fun s ↦ ih s q
        rw [heq]
        exact ((derivative^[k] q).hasDerivAt t).deriv
    have hev : (fun s : ℝ ↦ (s ^ 2 - 1) ^ n) =
        fun s : ℝ ↦ ((X ^ 2 - 1 : Polynomial ℝ) ^ n).eval s := by
      ext s; simp
    rw [hev, hind]
  rw [hpoly x]
  suffices hp : legendrePoly n =
      C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * derivative^[n] ((X ^ 2 - 1) ^ n) by
    rw [hp]
  apply Polynomial.funext
  suffices hsub : legendrePoly n -
      C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * derivative^[n] ((X ^ 2 - 1) ^ n) = 0 by
    intro t
    have := congrArg (fun p : Polynomial ℝ ↦ p.eval t) hsub
    simp only [eval_sub, eval_zero] at this
    linarith
  by_contra hne
  have hinf : (Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  have hroot : Ioo (-1 : ℝ) 1 ⊆
      ((legendrePoly n -
        C (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * derivative^[n] ((X ^ 2 - 1) ^ n)).roots.toFinset
        : Set ℝ) := by
    intro t ⟨ht1, ht2⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub]
    rw [← hpoly t, legendrePoly, jacobiPoly_rodrigues 0 0 n ht1 ht2]
    simp only [neg_zero, Real.rpow_zero, mul_one, one_mul]
    have hsign : (fun s : ℝ ↦ (1 - s ^ 2) ^ n) =
        fun s : ℝ ↦ (-1 : ℝ) ^ n * (s ^ 2 - 1) ^ n := by
      ext s; rw [← mul_pow]; congr 1; ring
    rw [hsign, iteratedDeriv_const_mul_field]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hcalc : (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
          ((-1 : ℝ) ^ n * iteratedDeriv n (fun s : ℝ ↦ (s ^ 2 - 1) ^ n) t) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
          iteratedDeriv n (fun s : ℝ ↦ (s ^ 2 - 1) ^ n) t := by ring
    rw [hcalc, hsq, sub_self]
  exact hinf ((Finset.finite_toSet _).subset hroot)

/-- Bridge to Mathlib's `Polynomial.shiftedLegendre`:
`legendrePoly n = ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp ((1 - X) * C (2⁻¹))`. -/
theorem legendrePoly_eq_shiftedLegendre (n : ℕ) :
    legendrePoly n =
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp ((1 - X) * C (2⁻¹ : ℝ)) := by
  have h1 := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast] at h1
  rw [← Polynomial.iterate_derivative_map] at h1
  have hbase : ((X ^ n * (1 - (X : ℤ[X])) ^ n).map (Int.castRingHom ℝ)) =
      X ^ n * (1 - X) ^ n := by simp
  rw [hbase] at h1
  have hchain : ∀ (k : ℕ) (q : Polynomial ℝ) (x : ℝ),
      iteratedDeriv k (fun t : ℝ ↦ q.eval ((1 - t) * 2⁻¹)) x =
        (-2⁻¹ : ℝ) ^ k * (derivative^[k] q).eval ((1 - x) * 2⁻¹) := by
    intro k
    induction k with
    | zero => intro q x; simp
    | succ k ih =>
      intro q x
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv k (fun t : ℝ ↦ q.eval ((1 - t) * 2⁻¹)) =
          fun t : ℝ ↦ (-2⁻¹ : ℝ) ^ k * (derivative^[k] q).eval ((1 - t) * 2⁻¹) :=
        funext fun t ↦ ih q t
      rw [heq]
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * (2⁻¹ : ℝ)) (-2⁻¹ : ℝ) x := by
        simpa only [neg_mul, one_mul] using
          ((hasDerivAt_id' x).const_sub (1 : ℝ)).mul_const (2⁻¹ : ℝ)
      have hcomp := (((derivative^[k] q).hasDerivAt ((1 - x) * 2⁻¹)).comp x hlin).const_mul
        ((-2⁻¹ : ℝ) ^ k)
      have hd : deriv (fun t : ℝ ↦ (-2⁻¹ : ℝ) ^ k * (derivative^[k] q).eval ((1 - t) * 2⁻¹)) x =
          (-2⁻¹ : ℝ) ^ k * ((derivative^[k] q).derivative.eval ((1 - x) * 2⁻¹) * (-2⁻¹ : ℝ)) :=
        hcomp.deriv
      rw [hd, Function.iterate_succ_apply', pow_succ]
      ring
  apply Polynomial.funext
  intro x
  rw [legendrePoly_rodrigues n x]
  have hquad : (fun t : ℝ ↦ (t ^ 2 - 1) ^ n) =
      fun t : ℝ ↦ (-4 : ℝ) ^ n * (X ^ n * (1 - X : Polynomial ℝ) ^ n).eval ((1 - t) * 2⁻¹) := by
    ext t
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  rw [hquad, iteratedDeriv_const_mul_field, hchain]
  have heval1 := congrArg (fun p : Polynomial ℝ ↦ p.eval ((1 - x) * 2⁻¹)) h1
  simp only [eval_mul, eval_natCast] at heval1
  rw [← heval1]
  simp only [eval_comp, eval_mul, eval_sub, eval_one, eval_X, eval_C]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hprod : (-4 : ℝ) ^ n * (-2⁻¹ : ℝ) ^ n = (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  calc 1 / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
        ((-4 : ℝ) ^ n * ((-2⁻¹ : ℝ) ^ n *
          ((n.factorial : ℝ) *
            ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) * 2⁻¹))))
      = ((-4 : ℝ) ^ n * (-2⁻¹ : ℝ) ^ n) * (n.factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) * 2⁻¹) := by ring
    _ = ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) * 2⁻¹) := by
        rw [hprod]; field_simp [h2n, hf]

/-- Legendre three-term recurrence (`main.tex:600`):
`P_n(x) = (2 - 1/n) x P_{n-1}(x) - (1 - 1/n) P_{n-2}(x)` for `n ≥ 2`. -/
theorem legendrePoly_eval_recurrence {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (legendrePoly n).eval x =
      (2 - 1 / (n : ℝ)) * x * (legendrePoly (n - 1)).eval x -
        (1 - 1 / (n : ℝ)) * (legendrePoly (n - 2)).eval x := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
    (jacobiPoly_recurrence (α := 0) (β := 0) (by norm_num) (by norm_num) hn)
  simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  change 2 * (n : ℝ) * (n : ℝ) * (2 * (n : ℝ) - 2) * (legendrePoly n).eval x =
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) * (2 * (n : ℝ) - 2) * x) * (legendrePoly (n - 1)).eval x -
        2 * ((n : ℝ) - 1) * ((n : ℝ) - 1) * (2 * (n : ℝ)) * (legendrePoly (n - 2)).eval x at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n2 : (2 * (n : ℝ) - 2) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfac : 2 * (n : ℝ) * (2 * (n : ℝ) - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hn_pos.ne') h2n2
  field_simp [hn_pos.ne']
  apply mul_left_cancel₀ hfac
  linarith [h]

/-- Legendre `L²([-1, 1])` norm (`main.tex:601`): `‖P_n‖_{L²} = √(2 / (2n + 1))`. -/
theorem legendrePoly_l2Norm (n : ℕ) :
    Real.sqrt (∫ x, (legendrePoly n).eval x ^ 2 ∂(jacobiMeasure 0 0)) =
      Real.sqrt (2 / (2 * (n : ℝ) + 1)) := by
  rw [legendrePoly, jacobiPoly_l2Norm (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)
    (Or.inr (by norm_num))]
  simp only [zero_add, add_zero, Real.rpow_one, Real.Gamma_nat_eq_factorial]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp [hf]

/-- Legendre DVR matrix recurrence (`main.tex:602`):
for `t_k = √((2k + 1)/2) √w P_k(x)` and `q ≥ 2`,
`t_q = (√(4q^2 - 1) / q) x t_{q-1} - ((q - 1) / q) √((2q + 1)/(2q - 3)) t_{q-2}`. -/
theorem legendrePoly_dvr_recurrence (w x : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    let t : ℕ → ℝ :=
      fun k ↦ Real.sqrt ((2 * (k : ℝ) + 1) / 2) * Real.sqrt w * (legendrePoly k).eval x
    t q = (Real.sqrt (4 * (q : ℝ) ^ 2 - 1) / (q : ℝ)) * x * t (q - 1) -
      (((q : ℝ) - 1) / (q : ℝ)) * Real.sqrt ((2 * (q : ℝ) + 1) / (2 * (q : ℝ) - 3)) *
        t (q - 2) := by
  intro t
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsub1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hsub2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub hq, Nat.cast_ofNat]
  dsimp only [t]
  rw [legendrePoly_eval_recurrence hq x, hsub1, hsub2]
  have hp1 : 0 < 2 * (q : ℝ) - 1 := by linarith
  have hp2 : 0 < 2 * (q : ℝ) + 1 := by linarith
  have hp3 : 0 < 2 * (q : ℝ) - 3 := by linarith
  have h4q : 4 * (q : ℝ) ^ 2 - 1 = (2 * (q : ℝ) + 1) * (2 * (q : ℝ) - 1) := by ring
  have hterm1 : Real.sqrt ((2 * (q : ℝ) + 1) / 2) * (2 - 1 / (q : ℝ)) =
      (Real.sqrt (4 * (q : ℝ) ^ 2 - 1) / (q : ℝ)) * Real.sqrt ((2 * ((q : ℝ) - 1) + 1) / 2) := by
    rw [show 2 * ((q : ℝ) - 1) + 1 = 2 * (q : ℝ) - 1 by ring, h4q,
      Real.sqrt_mul hp2.le, Real.sqrt_div hp2.le, Real.sqrt_div hp1.le]
    have hsq : Real.sqrt (2 * (q : ℝ) - 1) * Real.sqrt (2 * (q : ℝ) - 1) = 2 * (q : ℝ) - 1 :=
      Real.mul_self_sqrt hp1.le
    have hqne : (q : ℝ) ≠ 0 := by linarith
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hqne, hs2]
    nlinarith [hsq]
  have hterm2 : Real.sqrt ((2 * (q : ℝ) + 1) / 2) * (1 - 1 / (q : ℝ)) =
      (((q : ℝ) - 1) / (q : ℝ)) * Real.sqrt ((2 * (q : ℝ) + 1) / (2 * (q : ℝ) - 3)) *
        Real.sqrt ((2 * ((q : ℝ) - 2) + 1) / 2) := by
    rw [show 2 * ((q : ℝ) - 2) + 1 = 2 * (q : ℝ) - 3 by ring,
      Real.sqrt_div hp2.le, Real.sqrt_div hp2.le, Real.sqrt_div hp3.le]
    have hqne : (q : ℝ) ≠ 0 := by linarith
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs3 : Real.sqrt (2 * (q : ℝ) - 3) ≠ 0 := (Real.sqrt_pos.mpr hp3).ne'
    field_simp [hqne, hs2, hs3]
  calc Real.sqrt ((2 * (q : ℝ) + 1) / 2) * Real.sqrt w *
        ((2 - 1 / (q : ℝ)) * x * (legendrePoly (q - 1)).eval x -
          (1 - 1 / (q : ℝ)) * (legendrePoly (q - 2)).eval x)
      = (Real.sqrt ((2 * (q : ℝ) + 1) / 2) * (2 - 1 / (q : ℝ))) *
          x * Real.sqrt w * (legendrePoly (q - 1)).eval x -
        (Real.sqrt ((2 * (q : ℝ) + 1) / 2) * (1 - 1 / (q : ℝ))) *
          Real.sqrt w * (legendrePoly (q - 2)).eval x := by ring
    _ = _ := by rw [hterm1, hterm2]; ring

/-! ### Concrete 2-point Gauss–Legendre quadrature & `main.tex:78` source note disproof -/

/-- The `OrthogonalPolySystem` of Legendre polynomials on `(-1, 1)`. -/
noncomputable def legendreOrthoSystem : OrthogonalPolySystem (jacobiMeasure 0 0) where
  poly := legendrePoly
  natDegree_eq := jacobiPoly_natDegree (by norm_num) (by norm_num)
  integrable_poly := (jacobiPoly_orthoPolySystem (by norm_num) (by norm_num)).integrable_poly
  normSq_pos n := by
    rw [legendrePoly, jacobiPoly_l2NormSq (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)
      (Or.inr (by norm_num))]
    simp only [zero_add, add_zero, Real.rpow_one, Real.Gamma_nat_eq_factorial]
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hd : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    positivity
  orthogonal hmn := jacobiPoly_orthogonal (by norm_num) (by norm_num) hmn

private lemma integral_jacobi00_monomial (k : ℕ) :
    ∫ x, x ^ k ∂(jacobiMeasure 0 0) = if Even k then 2 / ((k : ℝ) + 1) else 0 := by
  rw [integral_jacobiMeasure_eq]
  have hcongr : ∫ x in Ioo (-1 : ℝ) 1, x ^ k * ((1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ)) =
      ∫ x in (-1 : ℝ)..1, x ^ k := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp
  rw [hcongr, integral_pow]
  rcases Nat.even_or_odd k with hev | hodd
  · simp only [hev, ite_true]
    have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
      rcases hev with ⟨m, rfl⟩
      rw [show m + m = 2 * m by omega, pow_succ, pow_mul]
      norm_num
    rw [one_pow, hpow]
    ring
  · have hnev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
    simp only [hnev, ite_false]
    have hpow : (-1 : ℝ) ^ (k + 1) = 1 := by
      rcases hodd with ⟨m, rfl⟩
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    rw [one_pow, hpow]
    ring

/-- Concrete 2-point Gauss–Legendre `GaussianQuadrature` with nodes `x_0 = -1/√3`, `x_1 = 1/√3`
and weights `w_0 = w_1 = 1` (exact on all polynomials of degree `≤ 3`). -/
noncomputable def gaussLegendre2 : GaussianQuadrature legendreOrthoSystem 2 where
  node := ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3]
  weight := ![1, 1]
  weight_pos i := by fin_cases i <;> norm_num
  node_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hij
      have hs : 0 < 1 / Real.sqrt 3 := by positivity
      linarith
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hij
      have hs : 0 < 1 / Real.sqrt 3 := by positivity
      linarith
    · rfl
  isRoot_node i := by
    change (legendrePoly 2).eval (![-(1 / Real.sqrt 3), 1 / Real.sqrt 3] i) = 0
    rw [legendrePoly_two]
    fin_cases i <;> simp <;> ring
  quadrature_exact f hdeg := by
    have hsum : f = C (f.coeff 0) + C (f.coeff 1) * X + C (f.coeff 2) * X ^ 2 +
        C (f.coeff 3) * X ^ 3 := by
      ext k
      match k with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | 3 => simp
      | k + 4 =>
        have hlt : f.natDegree < k + 4 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hlt]
        simp
    have hint_mon : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (jacobiMeasure 0 0) := fun k ↦ by
      simpa using legendreOrthoSystem.integrable_poly (X ^ k)
    have hL : ∫ x, f.eval x ∂(jacobiMeasure 0 0) =
        f.coeff 0 * 2 + f.coeff 2 * (2 / 3) := by
      have hev : (fun x : ℝ ↦ f.eval x) =
          fun x ↦ ∑ k ∈ Finset.range 4, f.coeff k * x ^ k := by
        ext x
        conv_lhs => rw [hsum]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          eval_add, eval_mul, eval_C, eval_X, eval_pow, pow_zero, pow_one, mul_one]
      rw [hev, integral_finsetSum _ fun k _ ↦ (hint_mon k).const_mul (f.coeff k)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        integral_const_mul, integral_jacobi00_monomial,
        show Even (0 : ℕ) by decide, show ¬ Even (1 : ℕ) by decide,
        show Even (2 : ℕ) by decide, show ¬ Even (3 : ℕ) by decide, ite_true, ite_false]
      norm_num
    rw [hL, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    conv_rhs => rw [hsum]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hsq' : (-(1 / Real.sqrt 3)) ^ 2 = 1 / 3 := by rw [neg_sq, hsq]
    have hcube : (-(1 / Real.sqrt 3)) ^ 3 = -((1 / Real.sqrt 3) ^ 3) := by ring
    rw [hsq, hsq', hcube]
    ring

/-- The 2-point Gauss–Legendre DVR transformation matrix `T_2` is
`(1 / √2) * [[1, -1], [1, 1]]`, matching the orthogonal `2 × 2` test matrix of Section 4.1. -/
theorem gaussLegendre2_dvrMatrix :
    dvrMatrix gaussLegendre2 =
      Matrix.of fun i j : Fin 2 ↦
        (if i = 0 ∧ j = 1 then (-1 : ℝ) else 1) / Real.sqrt 2 := by
  have hnorm0 : ∫ x, (legendreOrthoSystem.poly 0).eval x *
      (legendreOrthoSystem.poly 0).eval x ∂(jacobiMeasure 0 0) = 2 := by
    change ∫ x, (legendrePoly 0).eval x * (legendrePoly 0).eval x ∂(jacobiMeasure 0 0) = 2
    have h := legendrePoly_l2Norm 0
    have hsq : ∫ x, (legendrePoly 0).eval x ^ 2 ∂(jacobiMeasure 0 0) = 2 := by
      have hnn : 0 ≤ ∫ x, (legendrePoly 0).eval x ^ 2 ∂(jacobiMeasure 0 0) :=
        integral_nonneg fun x ↦ sq_nonneg _
      have := congrArg (fun r ↦ r ^ 2) h
      simp only [Real.sq_sqrt hnn, Nat.cast_zero, mul_zero, zero_add, div_one,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
      exact this
    simpa only [sq] using hsq
  have hnorm1 : ∫ x, (legendreOrthoSystem.poly 1).eval x *
      (legendreOrthoSystem.poly 1).eval x ∂(jacobiMeasure 0 0) = 2 / 3 := by
    change ∫ x, (legendrePoly 1).eval x * (legendrePoly 1).eval x ∂(jacobiMeasure 0 0) = 2 / 3
    have h := legendrePoly_l2Norm 1
    have hsq : ∫ x, (legendrePoly 1).eval x ^ 2 ∂(jacobiMeasure 0 0) = 2 / 3 := by
      have hnn : 0 ≤ ∫ x, (legendrePoly 1).eval x ^ 2 ∂(jacobiMeasure 0 0) :=
        integral_nonneg fun x ↦ sq_nonneg _
      have := congrArg (fun r ↦ r ^ 2) h
      simp only [Real.sq_sqrt hnn, Nat.cast_one,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / (2 * 1 + 1))] at this
      linarith
    simpa only [sq] using hsq
  have hnc0 : legendreOrthoSystem.normConst 0 = (Real.sqrt 2)⁻¹ := by
    rw [OrthogonalPolySystem.normConst_eq_inv_sqrt, hnorm0]
  have hnc1 : legendreOrthoSystem.normConst 1 = (Real.sqrt (2 / 3))⁻¹ := by
    rw [OrthogonalPolySystem.normConst_eq_inv_sqrt, hnorm1]
  have hp0 : legendreOrthoSystem.poly 0 = 1 := legendrePoly_zero
  have hp1 : legendreOrthoSystem.poly 1 = X := legendrePoly_one
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  rw [dvrMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · simp [gaussLegendre2, hnc0, hp0, div_eq_mul_inv]
  · simp only [Fin.zero_eta, Fin.mk_one, hnc1, hp1, eval_X, and_self, ite_true]
    change (Real.sqrt (2 / 3))⁻¹ * Real.sqrt 1 * -(1 / Real.sqrt 3) = -1 / Real.sqrt 2
    rw [Real.sqrt_one, mul_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), inv_div]
    field_simp [hs2, hs3]
  · simp [gaussLegendre2, hnc0, hp0, div_eq_mul_inv]
  · simp only [Fin.mk_one, hnc1, hp1, eval_X, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, false_and, ite_false]
    change (Real.sqrt (2 / 3))⁻¹ * Real.sqrt 1 * (1 / Real.sqrt 3) = 1 / Real.sqrt 2
    rw [Real.sqrt_one, mul_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), inv_div]
    field_simp [hs2, hs3]

/-- Source note disproof (`main.tex:78`): on the concrete 2-point Gauss–Legendre quadrature rule
`gaussLegendre2`, the true weight at `k = 0` is `w_0 = 1` (matching the Christoffel–Darboux
formula with squared norm `‖p_1‖²_{L²(μ)} = 2/3` in `GaussianQuadrature.weight_eq`), whereas the
un-squared formula `(a_2 / a_1) ‖p_1‖_{L²(μ)} / (p_2'(x_0) p_1(x_0))` printed in `main.tex:78`
evaluates to `√(3/2) ≠ 1`. -/
theorem sourceNote_quadrature_weight_missing_sq_counterexample :
    let a2 := (legendreOrthoSystem.poly 2).leadingCoeff
    let a1 := (legendreOrthoSystem.poly 1).leadingCoeff
    let norm1 := Real.sqrt (∫ x, (legendreOrthoSystem.poly 1).eval x ^ 2 ∂(jacobiMeasure 0 0))
    let x0 := gaussLegendre2.node 0
    let paperWeight :=
      (a2 / a1) * norm1 /
        ((legendreOrthoSystem.poly 2).derivative.eval x0 *
          (legendreOrthoSystem.poly 1).eval x0)
    gaussLegendre2.weight 0 = 1 ∧
      paperWeight = Real.sqrt (3 / 2) ∧
      paperWeight ≠ gaussLegendre2.weight 0 := by
  intro a2 a1 norm1 x0 paperWeight
  have ha2 : a2 = 3 / 2 := by
    change (legendrePoly 2).leadingCoeff = 3 / 2
    rw [legendrePoly, jacobiPoly_leadingCoeff (by norm_num) (by norm_num) 2]
    simp only [realChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range,
      Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have ha1 : a1 = 1 := by
    change (legendrePoly 1).leadingCoeff = 1
    rw [legendrePoly_one, leadingCoeff_X]
  have hnorm1 : norm1 = Real.sqrt (2 / 3) := by
    change Real.sqrt (∫ x, (legendrePoly 1).eval x ^ 2 ∂(jacobiMeasure 0 0)) = Real.sqrt (2 / 3)
    rw [legendrePoly_l2Norm 1]
    norm_num
  have hderiv : (legendreOrthoSystem.poly 2).derivative.eval x0 = -Real.sqrt 3 := by
    change (legendrePoly 2).derivative.eval (-(1 / Real.sqrt 3)) = -Real.sqrt 3
    rw [legendrePoly_two]
    simp only [derivative_sub, derivative_C_mul, derivative_pow, derivative_X, derivative_C,
      sub_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one, eval_mul, eval_C, eval_X]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs3]
    nlinarith [hsq]
  have hp1 : (legendreOrthoSystem.poly 1).eval x0 = -(1 / Real.sqrt 3) := by
    change (legendrePoly 1).eval (-(1 / Real.sqrt 3)) = -(1 / Real.sqrt 3)
    rw [legendrePoly_one, eval_X]
  have hpw : paperWeight = Real.sqrt (3 / 2) := by
    dsimp only [paperWeight]
    rw [ha2, ha1, hnorm1, hderiv, hp1]
    have hprod : -Real.sqrt 3 * -(1 / Real.sqrt 3) = 1 := by
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]
    rw [hprod, div_one, div_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs2, hs3]
    nlinarith [hsq2, hsq3]
  refine ⟨rfl, hpw, ?_⟩
  rw [hpw]
  change Real.sqrt (3 / 2) ≠ 1
  intro heq
  have hsq := congrArg (fun r ↦ r ^ 2) heq
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hsq
  norm_num at hsq

end Papers.arxiv_2504_15841
