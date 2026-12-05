module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Papers.arxiv_2507_22468.ShiftInvariantBasic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Explicit Two-Reference-Point Reconstruction Algorithm (Algorithm 1)

This module formalizes Algorithm 1 of Section 4 of Cheng, Wu, and Xian
(`arXiv:2507.22468v1`): explicit algebraic reconstruction of a `ℤ`-indexed sequence (and of signals
in `V^p(φ)` on a uniqueness set) from vertex norms and difference norms to two non-collinear
reference entries `f k` and `f l`.

## Main declarations

* `Papers.arxiv_2507_22468.reconstructTwoRef`,
  `Papers.arxiv_2507_22468.reconstructTwoRef_def`,
  `Papers.arxiv_2507_22468.reconstructTwoRef_self_left`, and
  `Papers.arxiv_2507_22468.reconstructTwoRef_self_right`: closed-form two-reference
  reconstruction map and base evaluations.
* `Papers.arxiv_2507_22468.reconstructTwoRef_exact`: exactness up to global unimodular phase
  and conjugation for any sequence `f : ℤ → ℂ` with `NonCollinear (f k) (f l)`.
* `Papers.arxiv_2507_22468.reconstructTwoRef_shiftInvariant_unique`: uniqueness in `V^p(φ)`
  on a uniqueness set.

## Source correspondence

* Section 4, Algorithm 1 in `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2507_22468

private lemma norm_exp_I_mul_twoRef (α : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_arg_mul_eq_twoRef (z : ℂ) :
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

private lemma norm_sub_sq_eq_twoRef (z w : ℂ) :
    ‖z - w‖ ^ 2 - ‖z‖ ^ 2 - ‖w‖ ^ 2 = -2 * (z.re * w.re + z.im * w.im) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Explicit two-reference reconstruction from `a n = ‖f n‖`, `dk n = ‖f n - f k‖`, and
`dl n = ‖f n - f l‖`. -/
def reconstructTwoRef (k l : ℤ) (a dk dl : ℤ → ℝ) : ℤ → ℂ := fun n ↦
  let gk : ℝ := a k
  let reGl : ℝ := (dk l ^ 2 - a l ^ 2 - a k ^ 2) / (-2 * gk)
  let imGl : ℝ := Real.sqrt (a l ^ 2 - reGl ^ 2)
  if n = k then (gk : ℂ)
  else if n = l then ⟨reGl, imGl⟩
  else
    let rhsL : ℝ := dl n ^ 2 - a n ^ 2 - a l ^ 2
    let rhsK : ℝ := dk n ^ 2 - a n ^ 2 - a k ^ 2
    let reGn : ℝ := (-1 / 2) * ((1 / gk) * rhsK)
    let imGn : ℝ := (-1 / 2) * ((1 / imGl) * rhsL - (reGl / (gk * imGl)) * rhsK)
    ⟨reGn, imGn⟩

/-- Definitional unfolding of `reconstructTwoRef`. -/
lemma reconstructTwoRef_def (k l : ℤ) (a dk dl : ℤ → ℝ) (n : ℤ) :
    reconstructTwoRef k l a dk dl n =
      let gk : ℝ := a k
      let reGl : ℝ := (dk l ^ 2 - a l ^ 2 - a k ^ 2) / (-2 * gk)
      let imGl : ℝ := Real.sqrt (a l ^ 2 - reGl ^ 2)
      if n = k then (gk : ℂ)
      else if n = l then ⟨reGl, imGl⟩
      else
        let rhsL : ℝ := dl n ^ 2 - a n ^ 2 - a l ^ 2
        let rhsK : ℝ := dk n ^ 2 - a n ^ 2 - a k ^ 2
        let reGn : ℝ := (-1 / 2) * ((1 / gk) * rhsK)
        let imGn : ℝ := (-1 / 2) * ((1 / imGl) * rhsL - (reGl / (gk * imGl)) * rhsK)
        ⟨reGn, imGn⟩ := by rfl

@[simp, grind =]
lemma reconstructTwoRef_self_left (k l : ℤ) (a dk dl : ℤ → ℝ) :
    reconstructTwoRef k l a dk dl k = (a k : ℂ) := by
  simp [reconstructTwoRef_def]

@[simp, grind =]
lemma reconstructTwoRef_self_right {k l : ℤ} (hkl : l ≠ k) (a dk dl : ℤ → ℝ) :
    reconstructTwoRef k l a dk dl l =
      ⟨(dk l ^ 2 - a l ^ 2 - a k ^ 2) / (-2 * a k),
       Real.sqrt (a l ^ 2 - ((dk l ^ 2 - a l ^ 2 - a k ^ 2) / (-2 * a k)) ^ 2)⟩ := by
  simp [reconstructTwoRef_def, hkl]

/-- Exactness of two-reference reconstruction: for any `f : ℤ → ℂ` with non-collinear reference
entries `f k, f l`, `reconstructTwoRef k l a dk dl` is conjugate-phase equivalent to `f`. -/
theorem reconstructTwoRef_exact {f : ℤ → ℂ} {k l : ℤ}
    (hnc : NonCollinear (f k) (f l))
    {a dk dl : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖f n‖)
    (hdk : ∀ n : ℤ, dk n = ‖f n - f k‖)
    (hdl : ∀ n : ℤ, dl n = ‖f n - f l‖) :
    ConjugatePhaseEquiv (reconstructTwoRef k l a dk dl) f := by
  have hkl : l ≠ k := hnc.ne_of_apply.symm
  have hfk_ne : f k ≠ 0 := hnc.ne_zero_left
  have hfk_pos : 0 < ‖f k‖ := norm_pos_iff.mpr hfk_ne
  set θ : ℝ := -(f k).arg
  set h : ℤ → ℂ := fun n ↦ Complex.exp (Complex.I * (θ : ℂ)) * f n
  have hhk : h k = (‖f k‖ : ℂ) := exp_neg_arg_mul_eq_twoRef (f k)
  have hnorm_h : ∀ n : ℤ, ‖h n‖ = ‖f n‖ := fun n ↦ by
    simp [h]
  have hsub_h : ∀ m n : ℤ, ‖h m - h n‖ = ‖f m - f n‖ := fun m n ↦ by
    have : h m - h n = Complex.exp (Complex.I * (θ : ℂ)) * (f m - f n) := by simp [h, mul_sub]
    rw [this, norm_mul, norm_exp_I_mul_twoRef, one_mul]
  have hreGl : (dk l ^ 2 - a l ^ 2 - a k ^ 2) / (-2 * a k) = (h l).re := by
    rw [hdk l, ha l, ha k, ← hsub_h l k, ← hnorm_h l, ← hnorm_h k, norm_sub_sq_eq_twoRef, hhk]
    simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, add_zero]
    field_simp [hfk_pos.ne']
  have himGl_sq : a l ^ 2 - ((dk l ^ 2 - a l ^ 2 - a k ^ 2) / (-2 * a k)) ^ 2 = (h l).im ^ 2 := by
    rw [hreGl, ha l, ← hnorm_h l, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have himGl : Real.sqrt (a l ^ 2 - ((dk l ^ 2 - a l ^ 2 - a k ^ 2) / (-2 * a k)) ^ 2) =
      |(h l).im| := by
    rw [himGl_sq, Real.sqrt_sq_eq_abs]
  have him_ne : (h l).im ≠ 0 := by
    have hdet := (nonCollinear_iff_re_mul_im_ne (h k) (h l)).mp (hnc.smul_exp θ)
    rw [hhk] at hdet
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero] at hdet
    exact right_ne_zero_of_mul hdet
  have hmain : ∀ (s : ℝ) (u : ℤ → ℂ), (s = 1 ∨ s = -1) →
      (∀ n, u n = ⟨(h n).re, s * (h n).im⟩) →
      |(h l).im| = s * (h l).im →
      ∀ n : ℤ, reconstructTwoRef k l a dk dl n = u n := by
    intro s u hs hu habs n
    by_cases hnk : n = k
    · rw [hnk, reconstructTwoRef_self_left, ha k, hu k, hhk]
      apply Complex.ext <;> simp
    · by_cases hnl : n = l
      · rw [hnl, reconstructTwoRef_self_right hkl, himGl, hreGl, habs, hu l]
      · rw [reconstructTwoRef_def]
        simp only [hnk, hnl, ↓reduceIte]
        rw [himGl, hreGl, habs]
        have hrhsK : dk n ^ 2 - a n ^ 2 - a k ^ 2 = -2 * (‖f k‖ * (h n).re) := by
          rw [hdk n, ha n, ha k, ← hsub_h n k, ← hnorm_h n, ← hnorm_h k,
            norm_sub_sq_eq_twoRef, hhk]
          simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, add_zero]
          ring
        have hrhsL : dl n ^ 2 - a n ^ 2 - a l ^ 2 =
            -2 * ((h n).re * (h l).re + (h n).im * (h l).im) := by
          rw [hdl n, ha n, ha l, ← hsub_h n l, ← hnorm_h n, ← hnorm_h l, norm_sub_sq_eq_twoRef]
        rw [hu n]
        apply Complex.ext
        · dsimp only
          rw [hrhsK, ha k]
          field_simp [hfk_pos.ne']
        · dsimp only
          rw [hrhsK, hrhsL, ha k]
          rcases hs with rfl | rfl <;> field_simp [hfk_pos.ne', him_ne] <;> ring
  rw [conjugatePhaseEquiv_iff]
  by_cases him_nonneg : 0 ≤ (h l).im
  · refine ⟨θ, Or.inl fun n ↦ ?_⟩
    exact hmain 1 h (Or.inl rfl) (fun m ↦ Complex.ext rfl (by simp))
      (by simp [abs_of_nonneg him_nonneg]) n
  · refine ⟨-θ, Or.inr fun n ↦ ?_⟩
    have hconj : ∀ m : ℤ, Complex.exp (Complex.I * (-θ : ℝ)) * star (f m) =
        ⟨(h m).re, -(h m).im⟩ := by
      intro m
      have : Complex.exp (Complex.I * (-θ : ℝ)) * star (f m) = star (h m) := by
        simp only [h, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        congr 2; push_cast; ring
      rw [this]
      apply Complex.ext <;> simp
    exact hmain (-1) (fun m ↦ Complex.exp (Complex.I * (-θ : ℝ)) * star (f m))
      (Or.inr rfl) (fun m ↦ by simpa using hconj m)
      (by simp [abs_of_neg (lt_of_not_ge him_nonneg)]) n

/-- Two-reference reconstruction uniqueness on a uniqueness set for `V^p(φ)`: any signal
`h ∈ V^p(φ)` interpolating `reconstructTwoRef k l a dk dl` on `x` is conjugate-phase equivalent to
`f`. -/
theorem reconstructTwoRef_shiftInvariant_unique {φ : ℝ → ℝ} {p : ℝ≥0∞} {x : ℤ → ℝ}
    (hx : IsUniquenessSet φ p x) {f h : ℝ → ℂ}
    (hf : MemShiftInvariantSpace φ p f) (hh : MemShiftInvariantSpace φ p h)
    {k l : ℤ} (hnc : NonCollinear (f (x k)) (f (x l)))
    {a dk dl : ℤ → ℝ}
    (ha : ∀ n : ℤ, a n = ‖f (x n)‖)
    (hdk : ∀ n : ℤ, dk n = ‖f (x n) - f (x k)‖)
    (hdl : ∀ n : ℤ, dl n = ‖f (x n) - f (x l)‖)
    (hh_samples : ∀ n : ℤ, h (x n) = reconstructTwoRef k l a dk dl n) :
    ConjugatePhaseEquiv h f := by
  have hcpe := reconstructTwoRef_exact (f := fun n ↦ f (x n)) hnc ha hdk hdl
  rw [conjugatePhaseEquiv_iff] at hcpe ⊢
  obtain ⟨α, hg | hg⟩ := hcpe
  · refine ⟨α, Or.inl fun t ↦ ?_⟩
    have hdiff := hh.sub (hf.smul (Complex.exp (Complex.I * (α : ℂ))))
    have h0 := (isUniquenessSet_iff.mp hx) _ hdiff (fun n ↦ by simp [hh_samples n, hg n]) t
    exact sub_eq_zero.mp h0
  · refine ⟨α, Or.inr fun t ↦ ?_⟩
    have hdiff := hh.sub (hf.conj.smul (Complex.exp (Complex.I * (α : ℂ))))
    have h0 := (isUniquenessSet_iff.mp hx) _ hdiff (fun n ↦ by simp [hh_samples n, hg n]) t
    exact sub_eq_zero.mp h0

end Papers.arxiv_2507_22468

end
