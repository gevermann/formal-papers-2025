module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Papers.arxiv_2507_22468.GraphRigid
public import Papers.arxiv_2507_22468.PaleyWienerWSK

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit Circulant Reconstruction Algorithm and `PW²_B` WSK Recovery (Algorithm 2)

This module formalizes Algorithm 2 of Section 4 of Cheng, Wu, and Xian
(`arXiv:2507.22468v1`): explicit forward/backward `2 × 2` linear-system reconstruction on the
distance-2 circulant graph over `ℤ`, exactness under adjacent non-collinearity, and full pointwise
and `L²(ℝ, ℂ)` WSK series recovery in `PW²_B`.

## Main declarations

* `Papers.arxiv_2507_22468.pairRealMatrix` and `Papers.arxiv_2507_22468.solvePairLinear`:
  explicit `2 × 2` real matrix and linear solver used at each recursion step.
* `Papers.arxiv_2507_22468.circulantFwdPair`, `Papers.arxiv_2507_22468.circulantBwdPair`, and
  `Papers.arxiv_2507_22468.reconstructCirculant`: bidirectional circulant reconstruction from
  `‖f n‖`, `‖f (n + 1) - f n‖`, and `‖f (n + 2) - f n‖`.
* `Papers.arxiv_2507_22468.reconstructCirculant_exact`: exactness up to global phase and
  conjugation (`ConjugatePhaseEquiv`) for any sequence with non-collinear consecutive entries.
* `Papers.arxiv_2507_22468.reconstructCirculant_paleyWiener_hasSum`,
  `Papers.arxiv_2507_22468.reconstructCirculant_paleyWiener_tsum`, and
  `Papers.arxiv_2507_22468.reconstructCirculant_paleyWiener_hasSum_lp`: full `PW²_B` WSK series
  recovery (pointwise `HasSum`, `tsum`, and `L²(ℝ, ℂ)` convergence).

## Source correspondence

* Section 4, Algorithm 2 in `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2507_22468

/-! ### Two-by-Two Real Linear Solver -/

/-- Auxiliary `2 × 2` real matrix whose rows are `(Re u, Im u)` and `(Re v, Im v)`. -/
def pairRealMatrix (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => u.re
    | 0, 1 => u.im
    | 1, 0 => v.re
    | 1, 1 => v.im

/-- Definitional unfolding of `pairRealMatrix`. -/
lemma pairRealMatrix_def (u v : ℂ) :
    pairRealMatrix u v =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => u.re
        | 0, 1 => u.im
        | 1, 0 => v.re
        | 1, 1 => v.im := by rfl

@[simp, grind =]
lemma pairRealMatrix_apply (u v : ℂ) (i j : Fin 2) :
    pairRealMatrix u v i j =
      match i, j with
      | 0, 0 => u.re
      | 0, 1 => u.im
      | 1, 0 => v.re
      | 1, 1 => v.im := by rfl

private lemma det_pairRealMatrix (u v : ℂ) :
    (pairRealMatrix u v).det = u.re * v.im - u.im * v.re := by
  simp [Matrix.det_fin_two, pairRealMatrix_apply]

/-- Solve the `2 × 2` real system `pairRealMatrix u v * (Re w, Im w)ᵀ = (r₁, r₂)ᵀ` for `w : ℂ`. -/
def solvePairLinear (u v : ℂ) (r₁ r₂ : ℝ) : ℂ :=
  let sol := (pairRealMatrix u v)⁻¹.mulVec ![r₁, r₂]
  ⟨sol 0, sol 1⟩

/-- Definitional unfolding of `solvePairLinear`. -/
lemma solvePairLinear_def (u v : ℂ) (r₁ r₂ : ℝ) :
    solvePairLinear u v r₁ r₂ =
      ⟨((pairRealMatrix u v)⁻¹.mulVec ![r₁, r₂]) 0,
       ((pairRealMatrix u v)⁻¹.mulVec ![r₁, r₂]) 1⟩ := by rfl

private lemma solvePairLinear_eq_of_inner {u v w : ℂ} {r₁ r₂ : ℝ}
    (hdet : u.re * v.im - u.im * v.re ≠ 0)
    (h1 : u.re * w.re + u.im * w.im = r₁)
    (h2 : v.re * w.re + v.im * w.im = r₂) :
    solvePairLinear u v r₁ r₂ = w := by
  have hM : (pairRealMatrix u v).mulVec ![w.re, w.im] = ![r₁, r₂] := by
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pairRealMatrix_apply] using h1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pairRealMatrix_apply] using h2
  have hunit : IsUnit (pairRealMatrix u v).det := by
    rw [det_pairRealMatrix]
    exact hdet.isUnit
  have hsol : (pairRealMatrix u v)⁻¹.mulVec ![r₁, r₂] = ![w.re, w.im] := by
    rw [← hM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  apply Complex.ext
  · simp [solvePairLinear_def, hsol]
  · simp [solvePairLinear_def, hsol]

private lemma norm_exp_I_mul_circ (α : ℝ) : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_arg_mul_eq_circ (z : ℂ) :
    Complex.exp (Complex.I * (-z.arg : ℝ)) * z = (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  calc
    Complex.exp (Complex.I * (-z.arg : ℝ)) * z
        = Complex.exp (-(z.arg * Complex.I)) * (‖z‖ * Complex.exp (z.arg * Complex.I)) := by
          rw [h]
          congr 2
          push_cast
          ring
    _ = (‖z‖ : ℂ) * (Complex.exp (-(z.arg * Complex.I)) * Complex.exp (z.arg * Complex.I)) := by
          ring
    _ = (‖z‖ : ℂ) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma norm_sub_sq_eq_circ (z w : ℂ) :
    ‖z - w‖ ^ 2 - ‖z‖ ^ 2 - ‖w‖ ^ 2 = -2 * (z.re * w.re + z.im * w.im) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-! ### Explicit Circulant Reconstruction -/

/-- Forward pair recursion `(g_k, g_{k+1}) ↦ (g_{k+1}, g_{k+2})` (`n ≥ 0`). -/
def circulantFwdPair (a d1 d2 : ℤ → ℝ) : ℕ → ℂ × ℂ
  | 0 =>
    let g0 : ℝ := a 0
    let reG1 : ℝ := (d1 0 ^ 2 - a 1 ^ 2 - a 0 ^ 2) / (-2 * g0)
    let imG1 : ℝ := Real.sqrt (a 1 ^ 2 - reG1 ^ 2)
    ((g0 : ℂ), ⟨reG1, imG1⟩)
  | k + 1 =>
    let p := circulantFwdPair a d1 d2 k
    let n : ℤ := (k : ℤ) + 2
    let r1 : ℝ := (d1 (n - 1) ^ 2 - a n ^ 2 - a (n - 1) ^ 2) / (-2)
    let r2 : ℝ := (d2 (n - 2) ^ 2 - a n ^ 2 - a (n - 2) ^ 2) / (-2)
    (p.2, solvePairLinear p.2 p.1 r1 r2)

/-- Backward pair recursion `(g_{-k}, g_{1-k}) ↦ (g_{-k-1}, g_{-k})` (`n ≤ 0`). -/
def circulantBwdPair (a d1 d2 : ℤ → ℝ) : ℕ → ℂ × ℂ
  | 0 => circulantFwdPair a d1 d2 0
  | k + 1 =>
    let p := circulantBwdPair a d1 d2 k
    let n : ℤ := -(k : ℤ) - 1
    let r1 : ℝ := (d1 n ^ 2 - a n ^ 2 - a (n + 1) ^ 2) / (-2)
    let r2 : ℝ := (d2 n ^ 2 - a n ^ 2 - a (n + 2) ^ 2) / (-2)
    (solvePairLinear p.1 p.2 r1 r2, p.1)

/-- Explicit circulant-graph reconstruction from `a n = ‖f n‖`, `d1 n = ‖f (n + 1) - f n‖`, and
`d2 n = ‖f (n + 2) - f n‖`. -/
def reconstructCirculant (a d1 d2 : ℤ → ℝ) : ℤ → ℂ := fun n ↦
  if 0 ≤ n then (circulantFwdPair a d1 d2 n.toNat).1
  else (circulantBwdPair a d1 d2 (-n).toNat).1

/-- Definitional unfolding of `reconstructCirculant`. -/
lemma reconstructCirculant_def (a d1 d2 : ℤ → ℝ) (n : ℤ) :
    reconstructCirculant a d1 d2 n =
      if 0 ≤ n then (circulantFwdPair a d1 d2 n.toNat).1
      else (circulantBwdPair a d1 d2 (-n).toNat).1 := by rfl

@[simp, grind =]
lemma reconstructCirculant_zero (a d1 d2 : ℤ → ℝ) :
    reconstructCirculant a d1 d2 0 = (a 0 : ℂ) := by
  simp [reconstructCirculant_def, circulantFwdPair]

@[simp, grind =]
lemma reconstructCirculant_one (a d1 d2 : ℤ → ℝ) :
    reconstructCirculant a d1 d2 1 =
      ⟨(d1 0 ^ 2 - a 1 ^ 2 - a 0 ^ 2) / (-2 * a 0),
       Real.sqrt (a 1 ^ 2 - ((d1 0 ^ 2 - a 1 ^ 2 - a 0 ^ 2) / (-2 * a 0)) ^ 2)⟩ := by
  simp [reconstructCirculant_def, circulantFwdPair]

/-- Exactness of circulant-graph reconstruction: for any `f : ℤ → ℂ` with non-collinear consecutive
entries, `reconstructCirculant a d1 d2` is conjugate-phase equivalent to `f`. -/
theorem reconstructCirculant_exact {f : ℤ → ℂ}
    (hnc : ∀ n : ℤ, NonCollinear (f (n + 1)) (f n))
    {a d1 d2 : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖f n‖)
    (hd1 : ∀ n : ℤ, d1 n = ‖f (n + 1) - f n‖)
    (hd2 : ∀ n : ℤ, d2 n = ‖f (n + 2) - f n‖) :
    ConjugatePhaseEquiv (reconstructCirculant a d1 d2) f := by
  have hf0_ne : f 0 ≠ 0 := (hnc 0).ne_zero_right
  have hf0_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0_ne
  set θ : ℝ := -(f 0).arg
  set h : ℤ → ℂ := fun n ↦ Complex.exp (Complex.I * (θ : ℂ)) * f n
  have hh0 : h 0 = (‖f 0‖ : ℂ) := exp_neg_arg_mul_eq_circ (f 0)
  have hnorm_h : ∀ n : ℤ, ‖h n‖ = ‖f n‖ := fun n ↦ by
    simp [h]
  have hsub_h : ∀ m n : ℤ, ‖h m - h n‖ = ‖f m - f n‖ := fun m n ↦ by
    have : h m - h n = Complex.exp (Complex.I * (θ : ℂ)) * (f m - f n) := by simp [h, mul_sub]
    rw [this, norm_mul, norm_exp_I_mul_circ, one_mul]
  have hreG1 : (d1 0 ^ 2 - a 1 ^ 2 - a 0 ^ 2) / (-2 * a 0) = (h 1).re := by
    rw [hd1 0, ha 1, ha 0, zero_add, ← hsub_h 1 0, ← hnorm_h 1, ← hnorm_h 0,
      norm_sub_sq_eq_circ, hh0]
    simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, add_zero]
    field_simp [hf0_pos.ne']
  have himG1 : Real.sqrt (a 1 ^ 2 - ((d1 0 ^ 2 - a 1 ^ 2 - a 0 ^ 2) / (-2 * a 0)) ^ 2) =
      |(h 1).im| := by
    rw [hreG1, ha 1, ← hnorm_h 1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have : (h 1).re * (h 1).re + (h 1).im * (h 1).im - (h 1).re ^ 2 = (h 1).im ^ 2 := by ring
    rw [this, Real.sqrt_sq_eq_abs]
  have hrun : ∀ (u : ℤ → ℂ),
      (∀ n : ℤ, ‖u n‖ = ‖f n‖) →
      (∀ m n : ℤ, ‖u m - u n‖ = ‖f m - f n‖) →
      (∀ n : ℤ, (u (n + 1)).re * (u n).im - (u (n + 1)).im * (u n).re ≠ 0) →
      circulantFwdPair a d1 d2 0 = (u 0, u 1) →
      ∀ n : ℤ, reconstructCirculant a d1 d2 n = u n := by
    intro u hun husub hudet hinit
    have hfwd : ∀ k : ℕ, circulantFwdPair a d1 d2 k = (u (k : ℤ), u ((k : ℤ) + 1)) := by
      intro k
      induction k with
      | zero => simpa using hinit
      | succ k ih =>
        simp only [circulantFwdPair, ih]
        refine Prod.ext rfl ?_
        have h1 : (u ((k : ℤ) + 1)).re * (u ((k : ℤ) + 2)).re +
            (u ((k : ℤ) + 1)).im * (u ((k : ℤ) + 2)).im =
            (d1 ((k : ℤ) + 2 - 1) ^ 2 - a ((k : ℤ) + 2) ^ 2 -
              a ((k : ℤ) + 2 - 1) ^ 2) / (-2) := by
          have hk1 : (k : ℤ) + 2 - 1 = (k : ℤ) + 1 := by ring
          have hk2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
          rw [hk1, hd1 ((k : ℤ) + 1), ha ((k : ℤ) + 2), ha ((k : ℤ) + 1), hk2,
            ← husub ((k : ℤ) + 2) ((k : ℤ) + 1), ← hun ((k : ℤ) + 2), ← hun ((k : ℤ) + 1),
            norm_sub_sq_eq_circ]
          ring
        have h2 : (u (k : ℤ)).re * (u ((k : ℤ) + 2)).re +
            (u (k : ℤ)).im * (u ((k : ℤ) + 2)).im =
            (d2 ((k : ℤ) + 2 - 2) ^ 2 - a ((k : ℤ) + 2) ^ 2 -
              a ((k : ℤ) + 2 - 2) ^ 2) / (-2) := by
          have hk0 : (k : ℤ) + 2 - 2 = (k : ℤ) := by ring
          rw [hk0, hd2 (k : ℤ), ha ((k : ℤ) + 2), ha (k : ℤ),
            ← husub ((k : ℤ) + 2) (k : ℤ), ← hun ((k : ℤ) + 2), ← hun (k : ℤ),
            norm_sub_sq_eq_circ]
          ring
        have hsol := solvePairLinear_eq_of_inner (hudet (k : ℤ)) h1 h2
        have hcast : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 := by push_cast; ring
        rw [hcast]
        exact hsol
    have hbwd : ∀ k : ℕ, circulantBwdPair a d1 d2 k = (u (-(k : ℤ)), u (1 - (k : ℤ))) := by
      intro k
      induction k with
      | zero => simpa [circulantBwdPair] using hinit
      | succ k ih =>
        simp only [circulantBwdPair, ih]
        refine Prod.ext ?_ ?_
        · have hdet_b : (u (-(k : ℤ))).re * (u (1 - (k : ℤ))).im -
              (u (-(k : ℤ))).im * (u (1 - (k : ℤ))).re ≠ 0 := by
            have hk1 : -(k : ℤ) + 1 = 1 - (k : ℤ) := by ring
            have h0 := hudet (-(k : ℤ))
            rw [hk1] at h0
            intro heq; apply h0; linarith
          have h1 : (u (-(k : ℤ))).re * (u (-(k : ℤ) - 1)).re +
              (u (-(k : ℤ))).im * (u (-(k : ℤ) - 1)).im =
              (d1 (-(k : ℤ) - 1) ^ 2 - a (-(k : ℤ) - 1) ^ 2 -
                a (-(k : ℤ) - 1 + 1) ^ 2) / (-2) := by
            have hm1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
            rw [hd1 (-(k : ℤ) - 1), ha (-(k : ℤ) - 1), ha (-(k : ℤ) - 1 + 1), hm1,
              ← husub (-(k : ℤ)) (-(k : ℤ) - 1), ← hun (-(k : ℤ)), ← hun (-(k : ℤ) - 1),
              norm_sub_rev (u (-(k : ℤ))) (u (-(k : ℤ) - 1)), norm_sub_sq_eq_circ]
            ring
          have h2 : (u (1 - (k : ℤ))).re * (u (-(k : ℤ) - 1)).re +
              (u (1 - (k : ℤ))).im * (u (-(k : ℤ) - 1)).im =
              (d2 (-(k : ℤ) - 1) ^ 2 - a (-(k : ℤ) - 1) ^ 2 -
                a (-(k : ℤ) - 1 + 2) ^ 2) / (-2) := by
            have hm2 : -(k : ℤ) - 1 + 2 = 1 - (k : ℤ) := by ring
            rw [hd2 (-(k : ℤ) - 1), ha (-(k : ℤ) - 1), ha (-(k : ℤ) - 1 + 2), hm2,
              ← husub (1 - (k : ℤ)) (-(k : ℤ) - 1), ← hun (1 - (k : ℤ)), ← hun (-(k : ℤ) - 1),
              norm_sub_rev (u (1 - (k : ℤ))) (u (-(k : ℤ) - 1)), norm_sub_sq_eq_circ]
            ring
          have hsol := solvePairLinear_eq_of_inner hdet_b h1 h2
          have hcast : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
          rw [hcast]; exact hsol
        · have hcast : 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
          rw [hcast]
    intro n
    rw [reconstructCirculant_def]
    by_cases hn : 0 ≤ n
    · simp only [hn, ↓reduceIte, hfwd n.toNat, Int.toNat_of_nonneg hn]
    · simp only [hn, ↓reduceIte, hbwd (-n).toNat]
      have hneg : 0 ≤ -n := by omega
      simp [Int.toNat_of_nonneg hneg]
  have hnc_h : ∀ n : ℤ, (h (n + 1)).re * (h n).im - (h (n + 1)).im * (h n).re ≠ 0 := by
    intro n
    have hdet := (nonCollinear_iff_re_mul_im_ne (h (n + 1)) (h n)).mp ((hnc n).smul_exp θ)
    intro heq
    apply hdet
    linarith
  rw [conjugatePhaseEquiv_iff]
  by_cases him_nonneg : 0 ≤ (h 1).im
  · refine ⟨θ, Or.inl ?_⟩
    refine hrun h hnorm_h hsub_h hnc_h ?_
    dsimp only [circulantFwdPair]
    rw [himG1, hreG1, ha 0, abs_of_nonneg him_nonneg]
    exact Prod.ext hh0.symm rfl
  · refine ⟨-θ, Or.inr ?_⟩
    set u : ℤ → ℂ := fun n ↦ Complex.exp (Complex.I * (-θ : ℝ)) * star (f n)
    have hu_eq : ∀ n : ℤ, u n = star (h n) := fun n ↦ by
      simp only [u, h, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal]
      congr 2; push_cast; ring
    refine hrun u
      (fun n ↦ by rw [hu_eq, norm_star, hnorm_h])
      (fun m n ↦ by rw [hu_eq, hu_eq, ← star_sub, norm_star, hsub_h])
      (fun n ↦ ?_) ?_
    · rw [hu_eq (n + 1), hu_eq n]
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
      intro heq; apply hnc_h n; linarith
    · dsimp only [circulantFwdPair]
      rw [himG1, hreG1, ha 0, abs_of_neg (lt_of_not_ge him_nonneg)]
      refine Prod.ext ?_ ?_
      · rw [hu_eq 0, hh0]; simp
      · rw [hu_eq 1]; apply Complex.ext <;> simp

/-! ### Full `PW²_B` WSK Series Reconstruction -/

/-- Full Paley–Wiener WSK series reconstruction (pointwise `HasSum`) from circulant phaseless
samples on `x₀ + (2B)⁻¹ ℤ` for continuous `f ∈ PW²_B`. -/
theorem reconstructCirculant_paleyWiener_hasSum {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f)
    (hnc : ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))))
    {a d1 d2 : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖f (x₀ + (n : ℝ) / (2 * B))‖)
    (hd1 : ∀ n : ℤ,
      d1 n = ‖f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖)
    (hd2 : ∀ n : ℤ,
      d2 n = ‖f (x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖) :
    ∃ α : ℝ,
      (∀ x : ℝ, HasSum (fun n : ℤ ↦
        reconstructCirculant a d1 d2 n * (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ))
        (Complex.exp (Complex.I * (α : ℂ)) * f x)) ∨
      (∀ x : ℝ, HasSum (fun n : ℤ ↦
        reconstructCirculant a d1 d2 n * (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ))
        (Complex.exp (Complex.I * (α : ℂ)) * star (f x))) := by
  have hcpe :=
    reconstructCirculant_exact (f := fun n : ℤ ↦ f (x₀ + (n : ℝ) / (2 * B))) hnc ha hd1 hd2
  rw [conjugatePhaseEquiv_iff] at hcpe
  obtain ⟨α, hg | hg⟩ := hcpe
  · refine ⟨α, Or.inl fun x ↦ ?_⟩
    have hsum := paleyWiener_hasSum_wsk hB x₀ (continuous_const.mul hf_cont)
      (hf_pw.smul (Complex.exp (Complex.I * (α : ℂ)))) x
    refine hsum.congr_fun fun n ↦ ?_
    rw [hg n]
    rfl
  · refine ⟨α, Or.inr fun x ↦ ?_⟩
    have hsum := paleyWiener_hasSum_wsk hB x₀
      (continuous_const.mul (Complex.continuous_conj.comp hf_cont))
      (hf_pw.conj.smul (Complex.exp (Complex.I * (α : ℂ)))) x
    refine hsum.congr_fun fun n ↦ ?_
    rw [hg n]
    rfl

/-- Full Paley–Wiener WSK series reconstruction (`tsum` form) from circulant phaseless samples on
`x₀ + (2B)⁻¹ ℤ` for continuous `f ∈ PW²_B`. -/
theorem reconstructCirculant_paleyWiener_tsum {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f)
    (hnc : ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))))
    {a d1 d2 : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖f (x₀ + (n : ℝ) / (2 * B))‖)
    (hd1 : ∀ n : ℤ,
      d1 n = ‖f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖)
    (hd2 : ∀ n : ℤ,
      d2 n = ‖f (x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖) :
    ConjugatePhaseEquiv
      (fun x : ℝ ↦ ∑' n : ℤ,
        reconstructCirculant a d1 d2 n * (normalizedSinc (2 * B * (x - x₀) - (n : ℝ)) : ℂ))
      f := by
  rw [conjugatePhaseEquiv_iff]
  obtain ⟨α, h | h⟩ :=
    reconstructCirculant_paleyWiener_hasSum hB x₀ hf_cont hf_pw hnc ha hd1 hd2
  · exact ⟨α, Or.inl fun x ↦ (h x).tsum_eq⟩
  · exact ⟨α, Or.inr fun x ↦ (h x).tsum_eq⟩

/-- Full Paley–Wiener WSK series reconstruction (`L²(ℝ, ℂ)` convergence) from circulant phaseless
samples on `x₀ + (2B)⁻¹ ℤ` for continuous `f ∈ PW²_B`. -/
theorem reconstructCirculant_paleyWiener_hasSum_lp {B : ℝ} (hB : 0 < B) (x₀ : ℝ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f)
    (hnc : ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))))
    {a d1 d2 : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖f (x₀ + (n : ℝ) / (2 * B))‖)
    (hd1 : ∀ n : ℤ,
      d1 n = ‖f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖)
    (hd2 : ∀ n : ℤ,
      d2 n = ‖f (x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖) :
    ∃ α : ℝ,
      HasSum (fun n : ℤ ↦ reconstructCirculant a d1 d2 n • sincShiftLp hB x₀ n)
        (Complex.exp (Complex.I * (α : ℂ)) • hf_pw.memLp_two.toLp f) ∨
      HasSum (fun n : ℤ ↦ reconstructCirculant a d1 d2 n • sincShiftLp hB x₀ n)
        (Complex.exp (Complex.I * (α : ℂ)) • hf_pw.conj.memLp_two.toLp (fun x ↦ star (f x))) := by
  have hcpe :=
    reconstructCirculant_exact (f := fun n : ℤ ↦ f (x₀ + (n : ℝ) / (2 * B))) hnc ha hd1 hd2
  rw [conjugatePhaseEquiv_iff] at hcpe
  obtain ⟨α, hg | hg⟩ := hcpe
  · refine ⟨α, Or.inl ?_⟩
    set c : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hsum := paleyWiener_hasSum_wsk_lp hB x₀ (continuous_const.mul hf_cont) (hf_pw.smul c)
    have hto : (hf_pw.smul c).memLp_two.toLp (c • f) = c • hf_pw.memLp_two.toLp f := by
      refine Lp.ext ?_
      filter_upwards [(hf_pw.smul c).memLp_two.coeFn_toLp,
        Lp.coeFn_smul c (hf_pw.memLp_two.toLp f), hf_pw.memLp_two.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2]
      simp only [Pi.smul_apply, h3]
    have hsum' : HasSum (fun n : ℤ ↦ reconstructCirculant a d1 d2 n • sincShiftLp hB x₀ n)
        ((hf_pw.smul c).memLp_two.toLp (c • f)) := by
      refine hsum.congr_fun fun n ↦ ?_
      rw [hg n]
      rfl
    exact hto ▸ hsum'
  · refine ⟨α, Or.inr ?_⟩
    set c : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hsum := paleyWiener_hasSum_wsk_lp hB x₀
      (continuous_const.mul (Complex.continuous_conj.comp hf_cont)) (hf_pw.conj.smul c)
    have hto : (hf_pw.conj.smul c).memLp_two.toLp (c • fun x ↦ star (f x)) =
        c • hf_pw.conj.memLp_two.toLp (fun x ↦ star (f x)) := by
      refine Lp.ext ?_
      filter_upwards [(hf_pw.conj.smul c).memLp_two.coeFn_toLp,
        Lp.coeFn_smul c (hf_pw.conj.memLp_two.toLp (fun x ↦ star (f x))),
        hf_pw.conj.memLp_two.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2]
      simp only [Pi.smul_apply, h3]
    have hsum' : HasSum (fun n : ℤ ↦ reconstructCirculant a d1 d2 n • sincShiftLp hB x₀ n)
        ((hf_pw.conj.smul c).memLp_two.toLp (c • fun x ↦ star (f x))) := by
      refine hsum.congr_fun fun n ↦ ?_
      rw [hg n]
      rfl
    exact hto ▸ hsum'

end Papers.arxiv_2507_22468

end
