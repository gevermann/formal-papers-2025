module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21509.GraphDefs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tridiagonal Characteristic Polynomials, Forbidden Witness Pairs, and Submatrix Contiguity

This module establishes the three-term characteristic polynomial recurrence for zero-diagonal
tridiagonal real matrices, the spectral bridge linking `B.charpoly = q.comp (X ^ 2)` to
distinctness and exact inertia of `complexEigs B`, explicit rational simple-eigenvalue witness
pairs `(B₁, B₂)` with `inertia B₁ ≠ inertia B₂` for all eight forbidden tridiagonal sign
patterns (`P₄, P₄₋, P₆, P₆₋, P₆', P₆'₋, P₈', P₈'₋`) and any irreducible zero-diagonal tridiagonal
pattern sharing their edge signs, and the contiguity lemma for irreducible tridiagonal submatrices.

## Main declarations

* **Tridiagonal recurrence**: `tridiagCharpolyRec`, `tridiagCharpolyRec_zero`,
  `tridiagCharpolyRec_one`, `tridiagCharpolyRec_succ_succ`, `charpoly_eq_tridiagCharpolyRec`,
  `tridiagCharpolyRec_four`, `tridiagCharpolyRec_six`, `tridiagCharpolyRec_eight`.
* **Even-polynomial spectral bridge**: `inertia_and_distinct_of_charpoly_comp_sq`.
* **Forbidden-pattern witness pairs (general edge-sign class)**:
  `exists_distinct_witness_P4`, `exists_distinct_witness_P4Neg`,
  `exists_distinct_witness_P6`, `exists_distinct_witness_P6Neg`,
  `exists_distinct_witness_P6Prime`, `exists_distinct_witness_P6PrimeNeg`,
  `exists_distinct_witness_P8Prime`, `exists_distinct_witness_P8PrimeNeg`.
* **Concrete forbidden-pattern examples**:
  `exists_distinct_witness_patternP4`, `exists_distinct_witness_patternP4Neg`,
  `exists_distinct_witness_patternP6`, `exists_distinct_witness_patternP6Neg`,
  `exists_distinct_witness_patternP6Prime`, `exists_distinct_witness_patternP6PrimeNeg`,
  `exists_distinct_witness_patternP8Prime`, `exists_distinct_witness_patternP8PrimeNeg`,
  and the corresponding `not_requiresUniqueInertia_pattern*` corollaries.
* **Submatrix contiguity**: `isSubmatrix_tridiag_contiguous`.

## Source correspondence

Corresponds to Examples `\label{eg3.1}` (L871–882), `\label{eg2.21}` (L886–889),
`\label{ega21}` (L1008–1020), and `\label{ega11}` (L1022–1033) of `arXiv:2508.21509`, together
with the contiguous-submatrix structural step used in Theorems `\label{nth3.4}` and
`\label{nth3.18}`.

## Formalization Notes

In Examples `\label{eg3.1}` (L881) and `\label{eg2.21}` (L888), invoking Lemma `\label{3.1}`
(multiplication by `i`) on the specific `P₄` and `P₆` witness matrices produces identical inertias
`(2, 2, 0)` and `(3, 3, 0)` on both witnesses rather than distinct inertias; we provide directly
verified rational simple-eigenvalue witness pairs with genuinely distinct inertias for
`(P₄)_-`, `(P₆)_-`, `(P₆')_-`, and `(P₈')_-`.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix Polynomial

/-! ### 1. Three-Term Tridiagonal Characteristic Polynomial Recurrence -/

section TridiagCharpoly

/-- Three-term characteristic polynomial recurrence for a zero-diagonal tridiagonal real matrix
with adjacent edge products `w k = B k (k + 1) * B (k + 1) k`:
`p 0 = 1`, `p 1 = X`, and `p (m + 2) = X * p (m + 1) - C (w m) * p m`. -/
noncomputable def tridiagCharpolyRec (w : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | m + 2 => X * tridiagCharpolyRec w (m + 1) - C (w m) * tridiagCharpolyRec w m

/-- Base case `n = 0` of `tridiagCharpolyRec`. -/
@[simp]
theorem tridiagCharpolyRec_zero (w : ℕ → ℝ) : tridiagCharpolyRec w 0 = 1 := by rfl

/-- Base case `n = 1` of `tridiagCharpolyRec`. -/
@[simp]
theorem tridiagCharpolyRec_one (w : ℕ → ℝ) : tridiagCharpolyRec w 1 = X := by rfl

/-- Step equation `n = m + 2` of `tridiagCharpolyRec`. -/
@[simp]
theorem tridiagCharpolyRec_succ_succ (w : ℕ → ℝ) (m : ℕ) :
    tridiagCharpolyRec w (m + 2) =
      X * tridiagCharpolyRec w (m + 1) - C (w m) * tridiagCharpolyRec w m := by rfl

private theorem isTridiagonal_det_succ_succ {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (hA : A.IsTridiagonal) :
    A.det =
      A (Fin.last (m + 1)) (Fin.last (m + 1)) *
        (A.submatrix Fin.castSucc Fin.castSucc).det -
      A (Fin.last (m + 1)) (Fin.last m).castSucc *
        A (Fin.last m).castSucc (Fin.last (m + 1)) *
        (A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det := by
  rw [Matrix.det_succ_row A (Fin.last (m + 1))]
  have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ (Fin.last m).castSucc := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add (Fin.last (m + 1)) (Fin.last m).castSucc hne
    (fun j _ ⟨hj1, hj2⟩ ↦ by
      have hzero : A (Fin.last (m + 1)) j = 0 := by
        apply hA; right
        have h1 : j.1 ≠ m + 1 := fun h ↦ hj1 (Fin.ext (by simpa using h))
        have h2 : j.1 ≠ m := fun h ↦ hj2 (Fin.ext (by simpa using h))
        simp only [Fin.val_last]; omega
      simp [hzero])
    (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hsign1 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign2 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) = -1 := by
    have hodd : (Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ) = 2 * m + 1 := by
      simp; omega
    rw [hodd, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsub1 : A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
      A.submatrix Fin.castSucc Fin.castSucc := by ext i j; simp [Fin.succAbove_last]
  set S : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    A.submatrix (Fin.last (m + 1)).succAbove ((Fin.last m).castSucc).succAbove
  have hcol_last : ((Fin.last m).castSucc).succAbove (Fin.last m) = Fin.last (m + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _)]; ext; simp
  have hSdet : S.det =
      A (Fin.last m).castSucc (Fin.last (m + 1)) *
        (A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det := by
    rw [Matrix.det_succ_column S (Fin.last m), Finset.sum_eq_single (Fin.last m)
      (fun i _ hi ↦ by
        have hzero : S i (Fin.last m) = 0 := by
          simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, hcol_last]
          apply hA; left
          have hlt : i.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
            (fun h ↦ hi (Fin.ext (by simpa using h)))
          simp only [Fin.val_castSucc, Fin.val_last]; omega
        simp [hzero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hsign3 : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hSval : S (Fin.last m) (Fin.last m) = A (Fin.last m).castSucc (Fin.last (m + 1)) := by
      simp [S, Fin.succAbove_last, hcol_last]
    have hSsub : S.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) := by
      ext r c
      simp only [S, Matrix.submatrix_apply, Function.comp_apply, Fin.succAbove_last]
      congr 1
      rw [Fin.succAbove_of_castSucc_lt]
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact c.2
    rw [hsign3, one_mul, hSval, hSsub]
  rw [hsign1, one_mul, hsub1, hsign2, hSdet]
  ring

private theorem isTridiagonal_charmatrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsTridiagonal) : B.charmatrix.IsTridiagonal := by
  intro i j hij
  have hne : i ≠ j := by intro h; subst h; omega
  rw [Matrix.charmatrix_apply_ne B i j hne, hB i j hij, map_zero, neg_zero]

private theorem charmatrix_submatrix_castSucc {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    B.charmatrix.submatrix Fin.castSucc Fin.castSucc =
      (B.submatrix Fin.castSucc Fin.castSucc).charmatrix := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.charmatrix_apply_eq]
  · have h' : i.castSucc ≠ j.castSucc := fun heq ↦ h (Fin.castSucc_inj.mp heq)
    simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.charmatrix_apply_ne _ _ _ h']

private theorem isTridiagonal_submatrix_castSucc {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsTridiagonal) : (B.submatrix Fin.castSucc Fin.castSucc).IsTridiagonal :=
  fun i j hij ↦ hB i.castSucc j.castSucc (by simpa using hij)

/-- The characteristic polynomial of any zero-diagonal tridiagonal real matrix `B` depends only on
the adjacent edge products `w k = B k (k + 1) * B (k + 1) k` and equals `tridiagCharpolyRec w n`. -/
theorem charpoly_eq_tridiagCharpolyRec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsTridiagonal) (hBzd : ∀ i : Fin n, B i i = 0)
    (w : ℕ → ℝ)
    (hw : ∀ (k : ℕ) (hk : k + 1 < n),
      w k = B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ *
        B ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) :
    B.charpoly = tridiagCharpolyRec w n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [Matrix.charpoly, Matrix.det_isEmpty, tridiagCharpolyRec_zero]
    | 1 =>
      rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, hBzd 0, map_zero,
        sub_zero, tridiagCharpolyRec_one]
    | m + 2 =>
      rw [Matrix.charpoly, isTridiagonal_det_succ_succ (isTridiagonal_charmatrix hB),
        tridiagCharpolyRec_succ_succ]
      have hdiag : B.charmatrix (Fin.last (m + 1)) (Fin.last (m + 1)) = X := by
        rw [Matrix.charmatrix_apply_eq, hBzd _, map_zero, sub_zero]
      have hne1 : (Fin.last (m + 1) : Fin (m + 2)) ≠ (Fin.last m).castSucc := by
        intro h; have := congrArg Fin.val h; simp at this
      have hprod : B.charmatrix (Fin.last (m + 1)) (Fin.last m).castSucc *
          B.charmatrix (Fin.last m).castSucc (Fin.last (m + 1)) = C (w m) := by
        rw [Matrix.charmatrix_apply_ne B _ _ hne1, Matrix.charmatrix_apply_ne B _ _ hne1.symm,
          neg_mul_neg, ← map_mul, mul_comm, hw m (by omega)]
        rfl
      have h1 : (B.charmatrix.submatrix Fin.castSucc Fin.castSucc).det =
          tridiagCharpolyRec w (m + 1) := by
        rw [charmatrix_submatrix_castSucc]
        exact ih (m + 1) (by omega) (isTridiagonal_submatrix_castSucc hB)
          (fun i ↦ hBzd i.castSucc) (fun k hk ↦ hw k (by omega))
      have h2 : (B.charmatrix.submatrix (Fin.castSucc ∘ Fin.castSucc)
          (Fin.castSucc ∘ Fin.castSucc)).det = tridiagCharpolyRec w m := by
        have hsub : B.charmatrix.submatrix (Fin.castSucc ∘ Fin.castSucc)
            (Fin.castSucc ∘ Fin.castSucc) =
            ((B.submatrix Fin.castSucc Fin.castSucc).submatrix
              Fin.castSucc Fin.castSucc).charmatrix := by
          rw [← Matrix.submatrix_submatrix, charmatrix_submatrix_castSucc,
            charmatrix_submatrix_castSucc]
        rw [hsub]
        exact ih m (by omega)
          (isTridiagonal_submatrix_castSucc (isTridiagonal_submatrix_castSucc hB))
          (fun i ↦ hBzd i.castSucc.castSucc) (fun k hk ↦ hw k (by omega))
      rw [hdiag, hprod, h1, h2]

/-- Explicit even-polynomial formula `tridiagCharpolyRec w 4 = q(X ^ 2)`. -/
theorem tridiagCharpolyRec_four (w : ℕ → ℝ) :
    tridiagCharpolyRec w 4 =
      (X ^ 2 + C (-(w 0 + w 1 + w 2)) * X + C (w 0 * w 2)).comp (X ^ 2) := by
  simp only [tridiagCharpolyRec, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  simp only [map_neg, map_add, map_mul]
  ring

/-- Explicit even-polynomial formula `tridiagCharpolyRec w 6 = q(X ^ 2)`. -/
theorem tridiagCharpolyRec_six (w : ℕ → ℝ) :
    tridiagCharpolyRec w 6 =
      (X ^ 3 +
        C (-(w 0 + w 1 + w 2 + w 3 + w 4)) * X ^ 2 +
        C (w 0 * w 2 + w 0 * w 3 + w 0 * w 4 + w 1 * w 3 + w 1 * w 4 + w 2 * w 4) * X +
        C (-(w 0 * w 2 * w 4))).comp (X ^ 2) := by
  simp only [tridiagCharpolyRec, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  simp only [map_neg, map_add, map_mul]
  ring

/-- Explicit even-polynomial formula `tridiagCharpolyRec w 8 = q(X ^ 2)`. -/
theorem tridiagCharpolyRec_eight (w : ℕ → ℝ) :
    tridiagCharpolyRec w 8 =
      (X ^ 4 +
        C (-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)) * X ^ 3 +
        C (w 0 * w 2 + w 0 * w 3 + w 0 * w 4 + w 0 * w 5 + w 0 * w 6 +
           w 1 * w 3 + w 1 * w 4 + w 1 * w 5 + w 1 * w 6 +
           w 2 * w 4 + w 2 * w 5 + w 2 * w 6 +
           w 3 * w 5 + w 3 * w 6 + w 4 * w 6) * X ^ 2 +
        C (-(w 0 * w 2 * w 4 + w 0 * w 2 * w 5 + w 0 * w 2 * w 6 +
             w 0 * w 3 * w 5 + w 0 * w 3 * w 6 + w 0 * w 4 * w 6 +
             w 1 * w 3 * w 5 + w 1 * w 3 * w 6 + w 1 * w 4 * w 6 +
             w 2 * w 4 * w 6)) * X +
        C (w 0 * w 2 * w 4 * w 6)).comp (X ^ 2) := by
  simp only [tridiagCharpolyRec, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  simp only [map_neg, map_add, map_mul]
  ring

end TridiagCharpoly

/-! ### 2. Even-Polynomial `q(X ^ 2)` Spectral Bridge -/

section SpectralBridge

private lemma countP_sum_finset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).countP p = ∑ i ∈ s, (f i).countP p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.countP_add, ih, Finset.sum_insert ha]

private lemma count_pair {α : Type*} [DecidableEq α] (a b z : α) :
    (a ::ₘ b ::ₘ 0).count z = (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
  rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_zero]
  split_ifs <;> omega

private lemma countP_pair {α : Type*} (p : α → Prop) [DecidablePred p] (a b : α) :
    (a ::ₘ b ::ₘ 0).countP p = (if p a then 1 else 0) + (if p b then 1 else 0) := by
  rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
  split_ifs <;> omega

private lemma exists_complex_sq_eq (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  let ρ : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hρ_sq : ρ ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_ge : |z.re| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hplus : 0 ≤ (ρ + z.re) / 2 := by linarith [neg_abs_le z.re]
  have hminus : 0 ≤ (ρ - z.re) / 2 := by linarith [le_abs_self z.re]
  let u : ℝ := Real.sqrt ((ρ + z.re) / 2)
  let v : ℝ := (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((ρ - z.re) / 2)
  refine ⟨⟨u, v⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re, u, v]
    have hu := Real.mul_self_sqrt hplus
    have hv := Real.mul_self_sqrt hminus
    split_ifs <;> nlinarith
  · simp only [sq, Complex.mul_im, u, v]
    have hprod : Real.sqrt ((ρ + z.re) / 2) * Real.sqrt ((ρ - z.re) / 2) = |z.im| / 2 := by
      rw [← Real.sqrt_mul hplus, show (ρ + z.re) / 2 * ((ρ - z.re) / 2) = (z.im / 2) ^ 2 by
        nlinarith, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    split_ifs with him
    · rw [abs_of_nonneg him] at hprod; nlinarith
    · rw [abs_of_neg (lt_of_not_ge him)] at hprod; nlinarith

private lemma sq_re_eq_zero_iff {s r : ℂ} (hs : s ^ 2 = r) (hr : r ≠ 0) :
    s.re = 0 ↔ r.im = 0 ∧ r.re < 0 := by
  have hre : r.re = s.re ^ 2 - s.im ^ 2 := by rw [← hs, sq, Complex.mul_re]; ring
  have him : r.im = 2 * s.re * s.im := by rw [← hs, sq, Complex.mul_im]; ring
  constructor
  · intro hsre
    have hsim : s.im ≠ 0 := fun h0 ↦ hr (by rw [← hs, show s = 0 from Complex.ext hsre h0]; ring)
    exact ⟨by rw [him, hsre]; ring, by rw [hre, hsre]; nlinarith [sq_pos_of_ne_zero hsim]⟩
  · rintro ⟨hrim, hrre⟩
    rcases mul_eq_zero.mp (show s.re * s.im = 0 by linarith) with h | h
    · exact h
    · exfalso; nlinarith

/-- Spectral bridge for even characteristic polynomials `B.charpoly = q.comp (X ^ 2)`:
if `q.map (algebraMap ℝ ℂ)` factors into `k` distinct nonzero linear factors `X - C (r i)`, then
all `2 * k` complex eigenvalues of `B` are algebraically simple and
`inertia B = (k - m, k - m, 2 * m)` where `m` is the number of negative real roots of `q`. -/
theorem inertia_and_distinct_of_charpoly_comp_sq {k : ℕ}
    {B : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} {q : ℝ[X]}
    (hchar : B.charpoly = q.comp (X ^ 2))
    {r : Fin k → ℂ}
    (hfac : q.map (algebraMap ℝ ℂ) = ∏ i : Fin k, (X - C (r i)))
    (hinj : Function.Injective r)
    (hne : ∀ i, r i ≠ 0) :
    (∀ z, (complexEigs B).count z ≤ 1) ∧
      inertia B =
        (k - (Finset.univ.filter fun i : Fin k ↦ (r i).im = 0 ∧ (r i).re < 0).card,
         k - (Finset.univ.filter fun i : Fin k ↦ (r i).im = 0 ∧ (r i).re < 0).card,
         2 * (Finset.univ.filter fun i : Fin k ↦ (r i).im = 0 ∧ (r i).re < 0).card) := by
  classical
  choose s hs using fun i : Fin k ↦ exists_complex_sq_eq (r i)
  have hB : B.charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin k, ((X - C (s i)) * (X - C (-s i))) := by
    rw [hchar, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hfac,
      Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [← hs i, map_pow, map_neg]; ring
  have hprod_ne : (∏ i : Fin k, ((X - C (s i)) * (X - C (-s i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have heigs : complexEigs B = ∑ i : Fin k, (s i ::ₘ (-s i) ::ₘ 0 : Multiset ℂ) := by
    rw [complexEigs_def, hB, Polynomial.roots_prod _ _ hprod_ne]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  constructor
  · intro z
    rw [heigs, Multiset.count_sum']
    by_cases hex : ∃ i : Fin k, r i = z ^ 2
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ by
          have hz1 : z ≠ s i := fun h ↦ hi (hinj (by rw [← hs i, ← h, hi₀]))
          have hz2 : z ≠ -s i := fun h ↦ hi (hinj (by rw [← hs i, ← neg_sq (s i), ← h, hi₀]))
          simp [hz1, hz2])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hsne : s i₀ ≠ -s i₀ := fun h ↦ hne i₀ (by
        have hs0 : s i₀ = 0 :=
          (mul_eq_zero.mp (show (2 : ℂ) * s i₀ = 0 by linear_combination h)).resolve_left
            (by norm_num)
        rw [← hs i₀, hs0]; ring)
      rw [count_pair]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hsne
      · omega
      · omega
      · omega
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ by
        have hz1 : z ≠ s i := fun h ↦ hex i (by rw [← hs i, h])
        have hz2 : z ≠ -s i := fun h ↦ hex i (by rw [← hs i, ← neg_sq (s i), h])
        simp [hz1, hz2]]
      exact Nat.zero_le 1
  · set S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (r i).im = 0 ∧ (r i).re < 0
    have hre0 : ∀ i : Fin k, (s i).re = 0 ↔ i ∈ S := fun i ↦ by
      rw [sq_re_eq_zero_iff (hs i) (hne i)]; simp [S]
    have hcompl : (Finset.univ.filter fun i : Fin k ↦ i ∉ S).card = k - S.card := by
      have h1 : (Finset.univ.filter fun i : Fin k ↦ i ∉ S) = Sᶜ := by ext i; simp
      rw [h1, Finset.card_compl, Fintype.card_fin]
    have hsum_compl : ∀ (p : ℂ → Prop) [DecidablePred p],
        (∀ i : Fin k, Multiset.countP p (s i ::ₘ (-s i) ::ₘ 0) = if i ∈ S then 0 else 1) →
        (complexEigs B).countP p = k - S.card := fun p _ hterm ↦ by
      rw [heigs, countP_sum_finset]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        smul_eq_mul, mul_one, hcompl]
    have hpos : eigPosCount B = k - S.card := by
      rw [eigPosCount_def]
      refine hsum_compl _ fun i ↦ ?_
      rw [countP_pair]; simp only [Complex.neg_re]
      by_cases hi : i ∈ S
      · simp [hi, (hre0 i).mpr hi]
      · rcases lt_or_gt_of_ne (mt (hre0 i).mp hi) with hlt | hgt
        · simp [hi, not_lt_of_gt hlt, hlt]
        · simp [hi, hgt, not_lt_of_gt hgt]
    have hneg : eigNegCount B = k - S.card := by
      rw [eigNegCount_def]
      refine hsum_compl _ fun i ↦ ?_
      rw [countP_pair]; simp only [Complex.neg_re]
      by_cases hi : i ∈ S
      · simp [hi, (hre0 i).mpr hi]
      · rcases lt_or_gt_of_ne (mt (hre0 i).mp hi) with hlt | hgt
        · simp [hi, hlt, not_lt_of_gt hlt]
        · simp [hi, hgt, not_lt_of_gt hgt]
    have hzero : eigZeroReCount B = 2 * S.card := by
      rw [eigZeroReCount_def, heigs, countP_sum_finset]
      have hterm : ∀ i : Fin k,
          Multiset.countP (fun z : ℂ ↦ z.re = 0) (s i ::ₘ (-s i) ::ₘ 0) =
            if i ∈ S then 2 else 0 := fun i ↦ by
        rw [countP_pair]; simp only [Complex.neg_re, neg_eq_zero]
        by_cases hi : i ∈ S
        · simp [hi, (hre0 i).mpr hi]
        · simp [hi, mt (hre0 i).mp hi]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul]
      have h1 : (Finset.univ.filter fun i : Fin k ↦ i ∈ S) = S := by ext i; simp
      rw [h1, mul_comm]
    rw [inertia_def, hpos, hneg, hzero]

end SpectralBridge

/-! ### 3. Polynomial Root Classifiers and Tridiagonal Realization Builder -/

section RootClassifiers

private lemma exists_root_Ioo_of_mul_neg {q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : q.eval a * q.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, q.eval x = 0 := by
  have hcont : ContinuousOn (fun x ↦ q.eval x) (Set.Icc a b) := q.continuous.continuousOn
  rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩

private lemma eq_prod_X_sub_C_of_roots :
    ∀ {k : ℕ} {q : ℝ[X]} (_ : q.Monic) (_ : q.natDegree = k)
      {x : Fin k → ℝ} (_ : Function.Injective x) (_ : ∀ i, q.eval (x i) = 0),
      q = ∏ i : Fin k, (X - C (x i))
  | 0, q, hqm, hqd, _, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact Polynomial.eq_one_of_monic_natDegree_zero hqm hqd
  | k + 1, q, hqm, hqd, x, hinj, hroot => by
    obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr (hroot (Fin.last k))
    have hlin : (X - C (x (Fin.last k))).Monic := Polynomial.monic_X_sub_C _
    have hq'm : q'.Monic := hlin.of_mul_monic_left (hq' ▸ hqm)
    have hq'd : q'.natDegree = k := by
      have := congrArg Polynomial.natDegree hq'
      rw [hqd, Polynomial.natDegree_mul hlin.ne_zero hq'm.ne_zero,
        Polynomial.natDegree_X_sub_C] at this
      omega
    have hq'root : ∀ i : Fin k, q'.eval (x i.castSucc) = 0 := fun i ↦ by
      have h0 : q.eval (x i.castSucc) = 0 := hroot i.castSucc
      rw [hq', Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at h0
      have hne : x i.castSucc - x (Fin.last k) ≠ 0 := fun hsub ↦ by
        have hval := congrArg Fin.val (hinj (sub_eq_zero.mp hsub))
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        exact Nat.ne_of_lt i.2 hval
      exact (mul_eq_zero.mp h0).resolve_left hne
    have ih := eq_prod_X_sub_C_of_roots hq'm hq'd (hinj.comp (Fin.castSucc_injective k)) hq'root
    rw [hq', ih, Fin.prod_univ_castSucc, mul_comm]
    rfl

private lemma card_filter_val_lt (k m : ℕ) (hm : m ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 < m).card = m := by
  have hbij : (Finset.univ.filter fun i : Fin k ↦ i.1 < m) =
      (Finset.univ : Finset (Fin m)).map ⟨fun j : Fin m ↦ ⟨j.1, lt_of_lt_of_le j.2 hm⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma roots_of_signChanges {k : ℕ} {q : ℝ[X]} (hqm : q.Monic) (hqd : q.natDegree = k)
    {t : Fin (k + 1) → ℝ} (ht : StrictMono t)
    (hsign : ∀ i : Fin k, q.eval (t i.castSucc) * q.eval (t i.succ) < 0)
    (j₀ : Fin (k + 1)) (hj₀ : t j₀ = 0) :
    ∃ r : Fin k → ℂ,
      q.map (algebraMap ℝ ℂ) = ∏ i : Fin k, (X - C (r i)) ∧
      Function.Injective r ∧ (∀ i, r i ≠ 0) ∧
      (Finset.univ.filter fun i : Fin k ↦ (r i).im = 0 ∧ (r i).re < 0).card = j₀.1 := by
  choose x hxmem hxroot using fun i : Fin k ↦
    exists_root_Ioo_of_mul_neg (ht (show i.castSucc < i.succ by simp [Fin.lt_def])) (hsign i)
  have hxmono : StrictMono x := fun i j hij ↦
    lt_of_lt_of_le (hxmem i).2
      (le_trans (ht.monotone (show i.succ ≤ j.castSucc by simpa [Fin.le_def] using hij))
        (hxmem j).1.le)
  have hqfac : q = ∏ i : Fin k, (X - C (x i)) :=
    eq_prod_X_sub_C_of_roots hqm hqd hxmono.injective hxroot
  refine ⟨fun i ↦ (x i : ℂ), ?_, Complex.ofReal_injective.comp hxmono.injective, ?_, ?_⟩
  · rw [hqfac, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  · intro i
    refine Complex.ofReal_ne_zero.mpr ?_
    by_cases hi : i.1 < j₀.1
    · have hle : i.succ ≤ j₀ := by simp only [Fin.le_def, Fin.val_succ]; omega
      exact ne_of_lt (lt_of_lt_of_le (hxmem i).2 (hj₀ ▸ ht.monotone hle))
    · have hle : j₀ ≤ i.castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; omega
      exact ne_of_gt (lt_of_le_of_lt (hj₀ ▸ ht.monotone hle) (hxmem i).1)
  · have hfilt : (Finset.univ.filter fun i : Fin k ↦ ((x i : ℂ)).im = 0 ∧ ((x i : ℂ)).re < 0) =
        Finset.univ.filter fun i : Fin k ↦ i.1 < j₀.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.ofReal_im,
        Complex.ofReal_re]
      refine ⟨fun hlt ↦ ?_, fun hi ↦ lt_of_lt_of_le (hxmem i).2
        (hj₀ ▸ ht.monotone (show i.succ ≤ j₀ by simp only [Fin.le_def, Fin.val_succ]; omega))⟩
      by_contra hge
      have hgt : 0 < x i := lt_of_le_of_lt (hj₀ ▸ ht.monotone
        (show j₀ ≤ i.castSucc by simp only [Fin.le_def, Fin.val_castSucc]; omega)) (hxmem i).1
      linarith
    rw [hfilt]
    exact card_filter_val_lt k j₀.1 (Nat.lt_succ_iff.mp j₀.2)

private lemma quad_factor_neg_disc {b c : ℝ} (hdisc : b ^ 2 - 4 * c < 0) :
    ∃ w₁ w₂ : ℂ,
      (X ^ 2 + C b * X + C c).map (algebraMap ℝ ℂ) = (X - C w₁) * (X - C w₂) ∧
      w₁.im ≠ 0 ∧ w₂.im ≠ 0 ∧ w₁ ≠ w₂ := by
  let d : ℝ := Real.sqrt (4 * c - b ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
  let w₁ : ℂ := ⟨-b / 2, d / 2⟩
  let w₂ : ℂ := ⟨-b / 2, -d / 2⟩
  have hsum : w₁ + w₂ = (-b : ℂ) := by
    apply Complex.ext
    · simp [w₁, w₂]
    · simp [w₁, w₂]; ring
  have hmul : w₁ * w₂ = (c : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, w₁, w₂]; nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_im, w₁, w₂]; ring
  refine ⟨w₁, w₂, ?_, by simp [w₁]; linarith, by simp [w₂]; linarith, fun heq ↦ by
    have := congrArg Complex.im heq; simp [w₁, w₂] at this; linarith⟩
  have hmap : (X ^ 2 + C b * X + C c).map (algebraMap ℝ ℂ) =
      X ^ 2 + C (b : ℂ) * X + C (c : ℂ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
  rw [hmap, ← hmul, show C (b : ℂ) = -C (w₁ + w₂) by rw [hsum, map_neg, neg_neg], map_add, map_mul]
  ring

private lemma quad_factor_nonneg_disc {b c : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c) :
    ∃ x₁ x₂ : ℝ, x₁ + x₂ = -b ∧ x₁ * x₂ = c := by
  let d : ℝ := Real.sqrt (b ^ 2 - 4 * c)
  have hd_sq : d ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
  exact ⟨(-b + d) / 2, (-b - d) / 2, by ring, by nlinarith⟩

private def cubicDisc (b c d : ℝ) : ℝ :=
  b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d

private lemma cubicDisc_eq_prod_sq (x₀ x₁ x₂ : ℝ) :
    cubicDisc (-(x₀ + x₁ + x₂)) (x₀ * x₁ + x₀ * x₂ + x₁ * x₂) (-(x₀ * x₁ * x₂)) =
      ((x₀ - x₁) * (x₀ - x₂) * (x₁ - x₂)) ^ 2 := by
  unfold cubicDisc; ring

private lemma roots_cubic_neg_disc {b c d a₀ b₀ : ℝ}
    (hdisc : cubicDisc b c d < 0) (hab : a₀ < b₀)
    (hsign : (X ^ 3 + C b * X ^ 2 + C c * X + C d).eval a₀ *
      (X ^ 3 + C b * X ^ 2 + C c * X + C d).eval b₀ < 0) :
    ∃ (x₀ : ℝ) (w₁ w₂ : ℂ),
      x₀ ∈ Set.Ioo a₀ b₀ ∧
      (X ^ 3 + C b * X ^ 2 + C c * X + C d).map (algebraMap ℝ ℂ) =
        ∏ i : Fin 3, (X - C (![(x₀ : ℂ), w₁, w₂] i)) ∧
      w₁.im ≠ 0 ∧ w₂.im ≠ 0 ∧ w₁ ≠ w₂ := by
  set q : ℝ[X] := X ^ 3 + C b * X ^ 2 + C c * X + C d
  obtain ⟨x₀, hx₀mem, hx₀root⟩ := exists_root_Ioo_of_mul_neg hab hsign
  have hev : x₀ ^ 3 + b * x₀ ^ 2 + c * x₀ + d = 0 := by simpa [q] using hx₀root
  let u : ℝ := b + x₀
  let v : ℝ := c + x₀ * (b + x₀)
  have hfac : q = (X - C x₀) * (X ^ 2 + C u * X + C v) := by
    have hd : d = -x₀ * (c + x₀ * (b + x₀)) := by linarith
    dsimp only [q, u, v]; rw [hd]; simp only [map_add, map_mul, map_neg]; ring
  have hquad_disc : u ^ 2 - 4 * v < 0 := by
    by_contra hge; push Not at hge
    obtain ⟨x₁, x₂, hs, hp⟩ := quad_factor_nonneg_disc hge
    have hb : b = -(x₀ + x₁ + x₂) := by dsimp [u] at hs; linarith
    have hc : c = x₀ * x₁ + x₀ * x₂ + x₁ * x₂ := by
      rw [show c = v - x₀ * u by dsimp [u, v]; ring, show u = -(x₁ + x₂) by linarith, hp.symm]
      ring
    have hd' : d = -(x₀ * x₁ * x₂) := by rw [hb, hc] at hev; linear_combination hev
    rw [hb, hc, hd', cubicDisc_eq_prod_sq] at hdisc
    linarith [sq_nonneg ((x₀ - x₁) * (x₀ - x₂) * (x₁ - x₂))]
  obtain ⟨w₁, w₂, hqfac, hw1, hw2, hwne⟩ := quad_factor_neg_disc hquad_disc
  refine ⟨x₀, w₁, w₂, hx₀mem, ?_, hw1, hw2, hwne⟩
  rw [hfac, Polynomial.map_mul, hqfac, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.coe_algebraMap]
  ring

private def quarticDisc (a b c d : ℝ) : ℝ :=
  cubicDisc (-b) (a * c - 4 * d) (4 * b * d - a ^ 2 * d - c ^ 2)

private lemma quarticDisc_eq_prod_sq (x₀ x₁ x₂ x₃ : ℝ) :
    quarticDisc
      (-(x₀ + x₁ + x₂ + x₃))
      (x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃)
      (-(x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃))
      (x₀ * x₁ * x₂ * x₃) =
      ((x₀ - x₁) * (x₀ - x₂) * (x₀ - x₃) * (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)) ^ 2 := by
  let z₁ : ℝ := x₀ * x₁ + x₂ * x₃
  let z₂ : ℝ := x₀ * x₂ + x₁ * x₃
  let z₃ : ℝ := x₀ * x₃ + x₁ * x₂
  have h1 : -(z₁ + z₂ + z₃) =
      -(x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by dsimp [z₁, z₂, z₃]; ring
  have h2 : z₁ * z₂ + z₁ * z₃ + z₂ * z₃ =
      (-(x₀ + x₁ + x₂ + x₃)) *
        (-(x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃)) -
      4 * (x₀ * x₁ * x₂ * x₃) := by dsimp [z₁, z₂, z₃]; ring
  have h3 : -(z₁ * z₂ * z₃) =
      4 * (x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * (x₀ * x₁ * x₂ * x₃) -
      (-(x₀ + x₁ + x₂ + x₃)) ^ 2 * (x₀ * x₁ * x₂ * x₃) -
      (-(x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃)) ^ 2 := by
    dsimp [z₁, z₂, z₃]; ring
  rw [quarticDisc, ← h1, ← h2, ← h3, cubicDisc_eq_prod_sq]
  dsimp [z₁, z₂, z₃]; ring

private lemma roots_quartic_neg_disc {a b c d t₀ t₁ t₂ : ℝ}
    (hdisc : quarticDisc a b c d < 0) (ht01 : t₀ < t₁) (ht12 : t₁ < t₂)
    (hs0 : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).eval t₀ *
      (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).eval t₁ < 0)
    (hs1 : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).eval t₁ *
      (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).eval t₂ < 0) :
    ∃ (x₀ x₁ : ℝ) (w₁ w₂ : ℂ),
      x₀ ∈ Set.Ioo t₀ t₁ ∧ x₁ ∈ Set.Ioo t₁ t₂ ∧
      (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).map (algebraMap ℝ ℂ) =
        ∏ i : Fin 4, (X - C (![(x₀ : ℂ), (x₁ : ℂ), w₁, w₂] i)) ∧
      w₁.im ≠ 0 ∧ w₂.im ≠ 0 ∧ w₁ ≠ w₂ := by
  set q : ℝ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  obtain ⟨x₀, hx₀mem, hx₀root⟩ := exists_root_Ioo_of_mul_neg ht01 hs0
  obtain ⟨x₁, hx₁mem, hx₁root⟩ := exists_root_Ioo_of_mul_neg ht12 hs1
  have hxlt : x₀ < x₁ := lt_trans hx₀mem.2 hx₁mem.1
  let p : ℝ := -(x₀ + x₁)
  let m : ℝ := x₀ * x₁
  let u : ℝ := a - p
  let v : ℝ := b - m - p * u
  let α : ℝ := c - (p * v + m * u)
  let β : ℝ := d - m * v
  have hrem : ∀ x : ℝ, q.eval x - (x - x₀) * (x - x₁) * (x ^ 2 + u * x + v) = α * x + β :=
    fun x ↦ by
      dsimp only [q, α, β, v, u, m, p]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
  have h0 : α * x₀ + β = 0 := by have := hrem x₀; rw [hx₀root] at this; linarith
  have h1 : α * x₁ + β = 0 := by have := hrem x₁; rw [hx₁root] at this; linarith
  have hα : α = 0 := (mul_eq_zero.mp (show α * (x₁ - x₀) = 0 by linarith)).resolve_right
    (by linarith)
  have hβ : β = 0 := by rw [hα, zero_mul, zero_add] at h0; exact h0
  have hc_eq : c = p * v + m * u := by dsimp [α] at hα; linarith
  have hd_eq : d = m * v := by dsimp [β] at hβ; linarith
  have hfac : q = (X - C x₀) * (X - C x₁) * (X ^ 2 + C u * X + C v) := by
    dsimp only [q]
    rw [show a = p + u by dsimp [u]; ring, show b = m + p * u + v by dsimp [v]; ring,
      hc_eq, hd_eq]
    dsimp only [p, m]; simp only [map_add, map_mul, map_neg]; ring
  have hquad_disc : u ^ 2 - 4 * v < 0 := by
    by_contra hge; push Not at hge
    obtain ⟨x₂, x₃, hs, hp⟩ := quad_factor_nonneg_disc hge
    have hu' : u = -(x₂ + x₃) := by linarith
    have hv' : v = x₂ * x₃ := hp.symm
    have ha' : a = -(x₀ + x₁ + x₂ + x₃) := by
      rw [show a = p + u by dsimp [u]; ring, hu']; dsimp [p]; ring
    have hb' : b = x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃ := by
      rw [show b = m + p * u + v by dsimp [v]; ring, hu', hv']; dsimp [m, p]; ring
    have hc' : c = -(x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃) := by
      rw [hc_eq, hu', hv']; dsimp [m, p]; ring
    have hd' : d = x₀ * x₁ * x₂ * x₃ := by rw [hd_eq, hv']; dsimp [m]; ring
    rw [ha', hb', hc', hd', quarticDisc_eq_prod_sq] at hdisc
    linarith [sq_nonneg ((x₀ - x₁) * (x₀ - x₂) * (x₀ - x₃) * (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃))]
  obtain ⟨w₁, w₂, hqfac, hw1, hw2, hwne⟩ := quad_factor_neg_disc hquad_disc
  refine ⟨x₀, x₁, w₁, w₂, hx₀mem, hx₁mem, ?_, hw1, hw2, hwne⟩
  rw [hfac, Polynomial.map_mul, Polynomial.map_mul, hqfac, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.coe_algebraMap]
  ring

private lemma monic_natDegree_poly2 (b c : ℝ) :
    (X ^ 2 + C b * X + C c).Monic ∧ (X ^ 2 + C b * X + C c).natDegree = 2 := by
  have hlt : (C b * X + C c).degree < ((2 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by decide))
        (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
  refine ⟨by simpa [add_assoc] using Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private lemma monic_natDegree_poly3 (b c d : ℝ) :
    (X ^ 3 + C b * X ^ 2 + C c * X + C d).Monic ∧
      (X ^ 3 + C b * X ^ 2 + C c * X + C d).natDegree = 3 := by
  have hlt : (C b * X ^ 2 + C c * X + C d).degree < ((3 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 b) (by decide))
          (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c) (by decide))))
        (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
  refine ⟨by simpa [add_assoc] using Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [show X ^ 3 + C b * X ^ 2 + C c * X + C d = X ^ 3 + (C b * X ^ 2 + C c * X + C d) by ring,
    Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private lemma monic_natDegree_poly4 (a b c d : ℝ) :
    (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).Monic ∧
      (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).natDegree = 4 := by
  have hlt : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).degree < ((4 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 3 a) (by decide))
            (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 b) (by decide))))
          (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c) (by decide))))
        (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
  refine ⟨by simpa [add_assoc] using Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [show X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d =
      X ^ 4 + (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) by ring,
    Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private def mkTridiagReal {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType)
    (a : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h1 : (i : ℕ) + 1 = j then (P i j : ℝ)
    else if h2 : (j : ℕ) + 1 = i then (P i j : ℝ) * a ⟨j.1, by omega⟩
    else 0

private lemma sign_coe_mul_pos (s : SignType) {c : ℝ} (hc : 0 < c) :
    SignType.sign ((s : ℝ) * c) = s := by
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · rw [SignType.coe_neg_one, neg_one_mul, sign_neg (by linarith)]
  · simp
  · rw [SignType.coe_one, one_mul, sign_pos hc]

private lemma mkTridiagReal_mem {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, 0 < a i) :
    mkTridiagReal P a ∈ qualitativeClass P := by
  rw [mem_qualitativeClass_iff]
  intro i j
  simp only [mkTridiagReal, Matrix.of_apply]
  split_ifs with h1 h2
  · simpa using sign_coe_mul_pos (P i j) zero_lt_one
  · exact sign_coe_mul_pos (P i j) (ha _)
  · by_cases hij : i = j
    · subst hij; simp [hasZeroDiag_iff.mp hPzd i]
    · exact by simp [(isIrreducibleTridiagonal_iff.mp hP).1 i j (by omega)]

private lemma mkTridiagReal_charpoly_vec {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType)
    (a w : Fin (n - 1) → ℝ) (hw : ∀ i, (tridiagEdgeSign P i : ℝ) * a i = w i) :
    (mkTridiagReal P a).charpoly =
      tridiagCharpolyRec (fun k ↦ if h : k < n - 1 then w ⟨k, h⟩ else 0) n := by
  refine charpoly_eq_tridiagCharpolyRec (fun i j hij ↦ ?_) (fun i ↦ by simp [mkTridiagReal])
    (fun k ↦ if h : k < n - 1 then w ⟨k, h⟩ else 0) (fun k hk ↦ ?_)
  · simp only [mkTridiagReal, Matrix.of_apply]
    have h1 : ¬ ((i : ℕ) + 1 = j) := by omega
    have h2 : ¬ ((j : ℕ) + 1 = i) := by omega
    simp [h1, h2]
  · have hlt : k < n - 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have h1 : mkTridiagReal P a ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ =
        (P ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ : ℝ) := by simp [mkTridiagReal]
    have h2 : mkTridiagReal P a ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ =
        (P ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) * a ⟨k, hlt⟩ := by
      simp only [mkTridiagReal, Matrix.of_apply]
      split_ifs with hbad
      · omega
      · rfl
    rw [h1, h2, ← hw ⟨k, hlt⟩, tridiagEdgeSign_def, edgeSign_def, SignType.coe_mul]
    ring

private lemma witness_from_real_roots {k : ℕ} {P : Matrix (Fin (2 * k)) (Fin (2 * k)) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    {a : Fin (2 * k - 1) → ℝ} (ha : ∀ i, 0 < a i)
    {q : ℝ[X]} (hq : q.Monic ∧ q.natDegree = k)
    (hchar : (mkTridiagReal P a).charpoly = q.comp (X ^ 2))
    {t : Fin (k + 1) → ℝ} (ht : ∀ i : Fin k, t i.castSucc < t i.succ)
    (hsign : ∀ i : Fin k, q.eval (t i.castSucc) * q.eval (t i.succ) < 0)
    (j₀ : Fin (k + 1)) (hj₀ : t j₀ = 0) :
    mkTridiagReal P a ∈ qualitativeClass P ∧
      inertia (mkTridiagReal P a) = (k - j₀.1, k - j₀.1, 2 * j₀.1) ∧
      ∀ z, (complexEigs (mkTridiagReal P a)).count z ≤ 1 := by
  obtain ⟨r, hfac, hinj, hne, hcard⟩ :=
    roots_of_signChanges hq.1 hq.2 (Fin.strictMono_iff_lt_succ.mpr ht) hsign j₀ hj₀
  obtain ⟨hdist, hiner⟩ := inertia_and_distinct_of_charpoly_comp_sq hchar hfac hinj hne
  rw [hcard] at hiner
  exact ⟨mkTridiagReal_mem hP hPzd ha, hiner, hdist⟩

private lemma witness_from_cubic_neg_disc {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    {a : Fin 5 → ℝ} (ha : ∀ i, 0 < a i) {b c d a₀ b₀ : ℝ}
    (hchar : (mkTridiagReal P a).charpoly = (X ^ 3 + C b * X ^ 2 + C c * X + C d).comp (X ^ 2))
    (hdisc : cubicDisc b c d < 0) (hab : a₀ < b₀)
    (hsign : (X ^ 3 + C b * X ^ 2 + C c * X + C d).eval a₀ *
      (X ^ 3 + C b * X ^ 2 + C c * X + C d).eval b₀ < 0)
    (hsep : b₀ ≤ 0 ∨ 0 ≤ a₀) :
    mkTridiagReal P a ∈ qualitativeClass P ∧
      inertia (mkTridiagReal P a) = (if b₀ ≤ 0 then (2, 2, 2) else (3, 3, 0)) ∧
      ∀ z, (complexEigs (mkTridiagReal P a)).count z ≤ 1 := by
  obtain ⟨x₀, w₁, w₂, hx₀mem, hfac, hw1, hw2, hwne⟩ := roots_cubic_neg_disc hdisc hab hsign
  let r : Fin 3 → ℂ := ![(x₀ : ℂ), w₁, w₂]
  have hinj : Function.Injective r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [r] at hij ⊢
    · exact absurd (congrArg Complex.im hij).symm (by simpa using hw1)
    · exact absurd (congrArg Complex.im hij).symm (by simpa using hw2)
    · exact absurd (congrArg Complex.im hij) (by simpa using hw1)
    · exact absurd hij hwne
    · exact absurd (congrArg Complex.im hij) (by simpa using hw2)
    · exact absurd hij.symm hwne
  have hne : ∀ i : Fin 3, r i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact Complex.ofReal_ne_zero.mpr (hsep.elim
        (fun h ↦ ne_of_lt (lt_of_lt_of_le hx₀mem.2 h))
        (fun h ↦ ne_of_gt (lt_of_le_of_lt h hx₀mem.1)))
    · exact fun h0 ↦ hw1 (by simpa [r] using congrArg Complex.im h0)
    · exact fun h0 ↦ hw2 (by simpa [r] using congrArg Complex.im h0)
  obtain ⟨hdist, hiner⟩ := inertia_and_distinct_of_charpoly_comp_sq (k := 3) hchar hfac hinj hne
  have hcard : (Finset.univ.filter fun i : Fin 3 ↦ (r i).im = 0 ∧ (r i).re < 0).card =
      if b₀ ≤ 0 then 1 else 0 := by
    split_ifs with hb0
    · have : (Finset.univ.filter fun i : Fin 3 ↦ (r i).im = 0 ∧ (r i).re < 0) = {0} := by
        ext i; fin_cases i
        · simp [r, lt_of_lt_of_le hx₀mem.2 hb0]
        · simp [r, hw1]
        · simp [r, hw2]
      rw [this, Finset.card_singleton]
    · have ha0 := hsep.resolve_left hb0
      have : (Finset.univ.filter fun i : Fin 3 ↦ (r i).im = 0 ∧ (r i).re < 0) = ∅ := by
        ext i; fin_cases i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, not_lt, r]
          intro _; exact le_of_lt (lt_of_le_of_lt ha0 hx₀mem.1)
        · simp [r, hw1]
        · simp [r, hw2]
      rw [this, Finset.card_empty]
  rw [hcard] at hiner
  refine ⟨mkTridiagReal_mem hP hPzd ha, ?_, hdist⟩
  split_ifs at hiner ⊢ <;> simpa using hiner

private lemma witness_from_quartic_neg_disc {P : Matrix (Fin 8) (Fin 8) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    {a : Fin 7 → ℝ} (ha : ∀ i, 0 < a i) {c₃ c₂ c₁ c₀ t₀ t₁ t₂ : ℝ}
    (hchar : (mkTridiagReal P a).charpoly =
      (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).comp (X ^ 2))
    (hdisc : quarticDisc c₃ c₂ c₁ c₀ < 0) (ht01 : t₀ < t₁) (ht12 : t₁ < t₂)
    (hs0 : (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).eval t₀ *
      (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).eval t₁ < 0)
    (hs1 : (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).eval t₁ *
      (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).eval t₂ < 0)
    (hsep : t₂ ≤ 0 ∨ 0 ≤ t₀) :
    mkTridiagReal P a ∈ qualitativeClass P ∧
      inertia (mkTridiagReal P a) = (if t₂ ≤ 0 then (2, 2, 4) else (4, 4, 0)) ∧
      ∀ z, (complexEigs (mkTridiagReal P a)).count z ≤ 1 := by
  obtain ⟨x₀, x₁, w₁, w₂, hx₀mem, hx₁mem, hfac, hw1, hw2, hwne⟩ :=
    roots_quartic_neg_disc hdisc ht01 ht12 hs0 hs1
  let r : Fin 4 → ℂ := ![(x₀ : ℂ), (x₁ : ℂ), w₁, w₂]
  have hxne : x₀ ≠ x₁ := ne_of_lt (lt_trans hx₀mem.2 hx₁mem.1)
  have hinj : Function.Injective r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [r] at hij ⊢
    · exact absurd (Complex.ofReal_injective hij) hxne
    · exact absurd (congrArg Complex.im hij).symm (by simpa using hw1)
    · exact absurd (congrArg Complex.im hij).symm (by simpa using hw2)
    · exact absurd (Complex.ofReal_injective hij).symm hxne
    · exact absurd (congrArg Complex.im hij).symm (by simpa using hw1)
    · exact absurd (congrArg Complex.im hij).symm (by simpa using hw2)
    · exact absurd (congrArg Complex.im hij) (by simpa using hw1)
    · exact absurd (congrArg Complex.im hij) (by simpa using hw1)
    · exact absurd hij hwne
    · exact absurd (congrArg Complex.im hij) (by simpa using hw2)
    · exact absurd (congrArg Complex.im hij) (by simpa using hw2)
    · exact absurd hij.symm hwne
  have hne : ∀ i : Fin 4, r i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact Complex.ofReal_ne_zero.mpr (hsep.elim
        (fun h ↦ ne_of_lt (lt_of_lt_of_le (lt_trans hx₀mem.2 ht12) h))
        (fun h ↦ ne_of_gt (lt_of_le_of_lt h hx₀mem.1)))
    · exact Complex.ofReal_ne_zero.mpr (hsep.elim
        (fun h ↦ ne_of_lt (lt_of_lt_of_le hx₁mem.2 h))
        (fun h ↦ ne_of_gt (lt_of_le_of_lt h (lt_trans ht01 hx₁mem.1))))
    · exact fun h0 ↦ hw1 (by simpa [r] using congrArg Complex.im h0)
    · exact fun h0 ↦ hw2 (by simpa [r] using congrArg Complex.im h0)
  obtain ⟨hdist, hiner⟩ := inertia_and_distinct_of_charpoly_comp_sq (k := 4) hchar hfac hinj hne
  have hcard : (Finset.univ.filter fun i : Fin 4 ↦ (r i).im = 0 ∧ (r i).re < 0).card =
      if t₂ ≤ 0 then 2 else 0 := by
    split_ifs with ht2
    · have : (Finset.univ.filter fun i : Fin 4 ↦ (r i).im = 0 ∧ (r i).re < 0) = {0, 1} := by
        ext i; fin_cases i
        · simp [r, lt_of_lt_of_le (lt_trans hx₀mem.2 ht12) ht2]
        · simp [r, lt_of_lt_of_le hx₁mem.2 ht2]
        · simp [r, hw1]
        · simp [r, hw2]
      rw [this]; decide
    · have ht0 := hsep.resolve_left ht2
      have : (Finset.univ.filter fun i : Fin 4 ↦ (r i).im = 0 ∧ (r i).re < 0) = ∅ := by
        ext i; fin_cases i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, not_lt, r]
          intro _; exact le_of_lt (lt_of_le_of_lt ht0 hx₀mem.1)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, not_lt, r]
          intro _; exact le_of_lt (lt_of_le_of_lt ht0 (lt_trans ht01 hx₁mem.1))
        · simp [r, hw1]
        · simp [r, hw2]
      rw [this, Finset.card_empty]
  rw [hcard] at hiner
  refine ⟨mkTridiagReal_mem hP hPzd ha, ?_, hdist⟩
  split_ifs at hiner ⊢ <;> simpa using hiner

end RootClassifiers

/-! ### 4. Verified Simple-Eigenvalue Witness Pairs for All Eight Forbidden Patterns -/

section ForbiddenWitnessPairs

private lemma distinct_witness_of_inertia {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType}
    {I₁ I₂ : ℕ × ℕ × ℕ} (hne : I₁ ≠ I₂)
    (h : ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = I₁ ∧ inertia B₂ = I₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1)) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hi₁, hi₂, hd₁, hd₂⟩ := h
  exact ⟨B₁, hB₁, B₂, hB₂, by rw [hi₁, hi₂]; exact hne, hd₁, hd₂⟩

private lemma exists_inertia_witness_P4 {P : Matrix (Fin 4) (Fin 4) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, -1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (2, 2, 0) ∧ inertia B₂ = (0, 0, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 3 → ℝ := ![1, 1, 1]
  have ha₁ : ∀ i, 0 < a₁ i := fun i ↦ by fin_cases i <;> norm_num [a₁]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 2 + C (-1 : ℝ) * X + C (1 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![1, -1, 1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_four]
    norm_num
  obtain ⟨w₁, w₂, hfac₁, hw1, hw2, hwne⟩ := quad_factor_neg_disc (b := -1) (c := 1) (by norm_num)
  let r₁ : Fin 2 → ℂ := ![w₁, w₂]
  have hfac₁' : (X ^ 2 + C (-1 : ℝ) * X + C (1 : ℝ)).map (algebraMap ℝ ℂ) =
      ∏ i : Fin 2, (X - C (r₁ i)) := by rw [hfac₁, Fin.prod_univ_two]; rfl
  have hinj₁ : Function.Injective r₁ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [r₁] at hij ⊢
    · exact absurd hij hwne
    · exact absurd hij.symm hwne
  have hne₁ : ∀ i : Fin 2, r₁ i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact fun h0 ↦ hw1 (by simpa [r₁] using congrArg Complex.im h0)
    · exact fun h0 ↦ hw2 (by simpa [r₁] using congrArg Complex.im h0)
  obtain ⟨hd₁, hi₁⟩ := inertia_and_distinct_of_charpoly_comp_sq (k := 2) hchar₁ hfac₁' hinj₁ hne₁
  have hcard₁ : (Finset.univ.filter fun i : Fin 2 ↦ (r₁ i).im = 0 ∧ (r₁ i).re < 0) = ∅ := by
    ext i; fin_cases i <;> simp [r₁, hw1, hw2]
  rw [hcard₁, Finset.card_empty] at hi₁
  let a₂ : Fin 3 → ℝ := ![1, 10, 4]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 2 + C (5 : ℝ) * X + C (4 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![1, -10, 4]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_four]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_real_roots (k := 2) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂]) (monic_natDegree_poly2 5 4) hchar₂
    (t := ![-5, -2, 0]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by omega⟩ rfl
  exact ⟨mkTridiagReal P a₁, mkTridiagReal_mem hP hPzd ha₁, mkTridiagReal P a₂, hm₂,
    by simpa using hi₁, by simpa using hi₂, hd₁, hd₂⟩

/-- Every `4 × 4` zero-diagonal irreducible tridiagonal sign pattern with edge signs `![1, -1, 1]`
(`P₄`) admits two simple-eigenvalue realizations with distinct inertias `(2, 2, 0)` and
`(0, 0, 4)`. -/
theorem exists_distinct_witness_P4 {P : Matrix (Fin 4) (Fin 4) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, -1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P4 hP hPzd hs)

private lemma exists_inertia_witness_P4Neg {P : Matrix (Fin 4) (Fin 4) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, 1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (2, 2, 0) ∧ inertia B₂ = (0, 0, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 3 → ℝ := ![1, 5, 1]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 2 + C (-3 : ℝ) * X + C (1 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![-1, 5, -1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_four]
    norm_num
  obtain ⟨hm₁, hi₁, hd₁⟩ := witness_from_real_roots (k := 2) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₁]) (monic_natDegree_poly2 (-3) 1) hchar₁
    (t := ![0, 1, 3]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨0, by omega⟩ rfl
  let a₂ : Fin 3 → ℝ := ![1, 1 / 2, 4]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 2 + C (9 / 2 : ℝ) * X + C (4 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![-1, 1 / 2, -4]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_four]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_real_roots (k := 2) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂]) (monic_natDegree_poly2 (9 / 2) 4) hchar₂
    (t := ![-4, -2, 0]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by omega⟩ rfl
  exact ⟨mkTridiagReal P a₁, hm₁, mkTridiagReal P a₂, hm₂,
    by simpa using hi₁, by simpa using hi₂, hd₁, hd₂⟩

/-- Every `4 × 4` zero-diagonal irreducible tridiagonal sign pattern with edge signs `![-1, 1, -1]`
(`(P₄)_-`) admits two simple-eigenvalue realizations with distinct inertias `(2, 2, 0)` and
`(0, 0, 4)`. -/
theorem exists_distinct_witness_P4Neg {P : Matrix (Fin 4) (Fin 4) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, 1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P4Neg hP hPzd hs)

private lemma exists_inertia_witness_P6 {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, 1, -1, 1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (0, 0, 6) ∧ inertia B₂ = (2, 2, 2) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 5 → ℝ := ![1 / 20, 5, 20, 5, 1 / 20]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 3 + C (99 / 10 : ℝ) * X ^ 2 + C (9401 / 400 : ℝ) * X + C (1 / 20 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![1 / 20, 5, -20, 5, 1 / 20]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₁, hi₁, hd₁⟩ := witness_from_real_roots (k := 3) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₁])
    (monic_natDegree_poly3 (99 / 10) (9401 / 400) (1 / 20))
    hchar₁ (t := ![-7, -5, -1, 0]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨3, by omega⟩ rfl
  let a₂ : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 3 + C (-3 : ℝ) * X ^ 2 + C (2 : ℝ) * X + C (1 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![1, 1, -1, 1, 1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_cubic_neg_disc hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂]) hchar₂ (by norm_num [cubicDisc])
    (a₀ := -1) (b₀ := 0) (by norm_num) (by norm_num) (Or.inl le_rfl)
  exact ⟨mkTridiagReal P a₁, hm₁, mkTridiagReal P a₂, hm₂,
    by simpa using hi₁, by norm_num at hi₂; exact hi₂, hd₁, hd₂⟩

/-- Every `6 × 6` zero-diagonal irreducible tridiagonal sign pattern with edge signs
`![1, 1, -1, 1, 1]` (`P₆`) admits two simple-eigenvalue realizations with distinct inertias
`(0, 0, 6)` and `(2, 2, 2)`. -/
theorem exists_distinct_witness_P6 {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, 1, -1, 1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P6 hP hPzd hs)

private lemma exists_inertia_witness_P6Neg {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, -1, 1, -1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (3, 3, 0) ∧ inertia B₂ = (1, 1, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 5 → ℝ := ![1, 1, 10, 1, 1]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 3 + C (-6 : ℝ) * X ^ 2 + C (-16 : ℝ) * X + C (-10 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![-1, -1, 10, -1, -1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₁, hi₁, hd₁⟩ := witness_from_cubic_neg_disc hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₁]) hchar₁ (by norm_num [cubicDisc])
    (a₀ := 0) (b₀ := 10) (by norm_num) (by norm_num) (Or.inr le_rfl)
  let a₂ : Fin 5 → ℝ := ![1, 1 / 4, 1, 1 / 4, 4]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 3 + C (9 / 2 : ℝ) * X ^ 2 + C (5 / 16 : ℝ) * X + C (-4 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![-1, -(1 / 4), 1, -(1 / 4), -4]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_real_roots (k := 3) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂]) (monic_natDegree_poly3 (9 / 2) (5 / 16) (-4))
    hchar₂ (t := ![-5, -2, 0, 1]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by omega⟩ rfl
  exact ⟨mkTridiagReal P a₁, hm₁, mkTridiagReal P a₂, hm₂,
    by norm_num at hi₁; exact hi₁, by simpa using hi₂, hd₁, hd₂⟩

/-- Every `6 × 6` zero-diagonal irreducible tridiagonal sign pattern with edge signs
`![-1, -1, 1, -1, -1]` (`(P₆)_-`) admits two simple-eigenvalue realizations with distinct inertias
`(3, 3, 0)` and `(1, 1, 4)`. -/
theorem exists_distinct_witness_P6Neg {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, -1, 1, -1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P6Neg hP hPzd hs)

private lemma exists_inertia_witness_P6Prime {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, -1, -1, -1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (2, 2, 2) ∧ inertia B₂ = (0, 0, 6) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 5 → ℝ := ![10, 1, 1, 1, 1]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 3 + C (-8 : ℝ) * X ^ 2 + C (-11 : ℝ) * X + C (10 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![10, -1, -1, -1, 1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₁, hi₁, hd₁⟩ := witness_from_real_roots (k := 3) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₁]) (monic_natDegree_poly3 (-8) (-11) 10)
    hchar₁ (t := ![-2, 0, 1, 10]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨1, by omega⟩ rfl
  let a₂ : Fin 5 → ℝ := ![1 / 20, 5, 20, 5, 1 / 20]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 3 + C (299 / 10 : ℝ) * X ^ 2 + C (9001 / 400 : ℝ) * X + C (1 / 20 : ℝ)).comp
        (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![1 / 20, -5, -20, -5, 1 / 20]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_real_roots (k := 3) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂])
    (monic_natDegree_poly3 (299 / 10) (9001 / 400) (1 / 20)) hchar₂
    (t := ![-30, -2, -(1 / 2), 0]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨3, by omega⟩ rfl
  exact ⟨mkTridiagReal P a₁, hm₁, mkTridiagReal P a₂, hm₂,
    by simpa using hi₁, by simpa using hi₂, hd₁, hd₂⟩

/-- Every `6 × 6` zero-diagonal irreducible tridiagonal sign pattern with edge signs
`![1, -1, -1, -1, 1]` (`P₆'`) admits two simple-eigenvalue realizations with distinct inertias
`(2, 2, 2)` and `(0, 0, 6)`. -/
theorem exists_distinct_witness_P6Prime {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, -1, -1, -1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P6Prime hP hPzd hs)

private lemma exists_inertia_witness_P6PrimeNeg {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, 1, 1, 1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (3, 3, 0) ∧ inertia B₂ = (1, 1, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 5 → ℝ := ![1, 1, 10, 1, 1]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 3 + C (-10 : ℝ) * X ^ 2 + C (-20 : ℝ) * X + C (-10 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![-1, 1, 10, 1, -1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₁, hi₁, hd₁⟩ := witness_from_cubic_neg_disc hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₁]) hchar₁ (by norm_num [cubicDisc])
    (a₀ := 0) (b₀ := 12) (by norm_num) (by norm_num) (Or.inr le_rfl)
  let a₂ : Fin 5 → ℝ := ![1, 1 / 4, 1, 1 / 4, 4]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 3 + C (7 / 2 : ℝ) * X ^ 2 + C (-35 / 16 : ℝ) * X + C (-4 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![-1, 1 / 4, 1, 1 / 4, -4]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_six]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_real_roots (k := 3) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂]) (monic_natDegree_poly3 (7 / 2) (-35 / 16) (-4))
    hchar₂ (t := ![-4, -2, 0, 2]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by omega⟩ rfl
  exact ⟨mkTridiagReal P a₁, hm₁, mkTridiagReal P a₂, hm₂,
    by norm_num at hi₁; exact hi₁, by simpa using hi₂, hd₁, hd₂⟩

/-- Every `6 × 6` zero-diagonal irreducible tridiagonal sign pattern with edge signs
`![-1, 1, 1, 1, -1]` (`(P₆')_-`) admits two simple-eigenvalue realizations with distinct inertias
`(3, 3, 0)` and `(1, 1, 4)`. -/
theorem exists_distinct_witness_P6PrimeNeg {P : Matrix (Fin 6) (Fin 6) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, 1, 1, 1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P6PrimeNeg hP hPzd hs)

private lemma exists_inertia_witness_P8Prime {P : Matrix (Fin 8) (Fin 8) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, 1, -1, -1, -1, 1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (2, 2, 4) ∧ inertia B₂ = (0, 0, 8) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 7 → ℝ := ![1, 1, 1, 1, 1, 1, 1]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 4 + C (-1 : ℝ) * X ^ 3 + C (-5 : ℝ) * X ^ 2 + C (6 : ℝ) * X + C (1 : ℝ)).comp
        (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![1, 1, -1, -1, -1, 1, 1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_eight]
    norm_num
  obtain ⟨hm₁, hi₁, hd₁⟩ := witness_from_quartic_neg_disc hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₁]) hchar₁ (by norm_num [quarticDisc, cubicDisc])
    (t₀ := -3) (t₁ := -1) (t₂ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl le_rfl)
  let a₂ : Fin 7 → ℝ := ![1 / 20, 5, 20, 5, 20, 5, 1 / 20]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 4 + C (349 / 10 : ℝ) * X ^ 3 + C (68401 / 400 : ℝ) * X ^ 2 +
        C (7809 / 80 : ℝ) * X + C (1 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![1 / 20, 5, -20, -5, -20, 5, 1 / 20]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_eight]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_real_roots (k := 4) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂])
    (monic_natDegree_poly4 (349 / 10) (68401 / 400) (7809 / 80) 1) hchar₂
    (t := ![-30, -10, -2, -(1 / 2), 0]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨4, by omega⟩ rfl
  exact ⟨mkTridiagReal P a₁, hm₁, mkTridiagReal P a₂, hm₂,
    by norm_num at hi₁; exact hi₁, by simpa using hi₂, hd₁, hd₂⟩

/-- Every `8 × 8` zero-diagonal irreducible tridiagonal sign pattern with edge signs
`![1, 1, -1, -1, -1, 1, 1]` (`P₈'`) admits two simple-eigenvalue realizations with distinct
inertias `(2, 2, 4)` and `(0, 0, 8)`. -/
theorem exists_distinct_witness_P8Prime {P : Matrix (Fin 8) (Fin 8) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![1, 1, -1, -1, -1, 1, 1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P8Prime hP hPzd hs)

private lemma exists_inertia_witness_P8PrimeNeg {P : Matrix (Fin 8) (Fin 8) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, -1, 1, 1, 1, -1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = (4, 4, 0) ∧ inertia B₂ = (2, 2, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  let a₁ : Fin 7 → ℝ := ![1, 1, 10, 10, 10, 1, 1]
  have hchar₁ : (mkTridiagReal P a₁).charpoly =
      (X ^ 4 + C (-26 : ℝ) * X ^ 3 + C (4 : ℝ) * X ^ 2 + C (120 : ℝ) * X + C (100 : ℝ)).comp
        (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₁ ![-1, -1, 10, 10, 10, -1, -1]
      (fun i ↦ by fin_cases i <;> simp [hs, a₁]), tridiagCharpolyRec_eight]
    norm_num
  obtain ⟨hm₁, hi₁, hd₁⟩ := witness_from_quartic_neg_disc hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₁]) hchar₁ (by norm_num [quarticDisc, cubicDisc])
    (t₀ := 0) (t₁ := 10) (t₂ := 30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr le_rfl)
  let a₂ : Fin 7 → ℝ := ![1, 1 / 4, 1, 1 / 4, 4, 1 / 4, 9]
  have hchar₂ : (mkTridiagReal P a₂).charpoly =
      (X ^ 4 + C (21 / 4 : ℝ) * X ^ 3 + C (-613 / 16 : ℝ) * X ^ 2 +
        C (-1097 / 64 : ℝ) * X + C (36 : ℝ)).comp (X ^ 2) := by
    rw [mkTridiagReal_charpoly_vec P a₂ ![-1, -(1 / 4), 1, 1 / 4, 4, -(1 / 4), -9]
      (fun i ↦ by fin_cases i <;> simp [hs, a₂]), tridiagCharpolyRec_eight]
    norm_num
  obtain ⟨hm₂, hi₂, hd₂⟩ := witness_from_real_roots (k := 4) hP hPzd
    (fun i ↦ by fin_cases i <;> norm_num [a₂])
    (monic_natDegree_poly4 (21 / 4) (-613 / 16) (-1097 / 64) 36) hchar₂
    (t := ![-10, -2, 0, 2, 5]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by omega⟩ rfl
  exact ⟨mkTridiagReal P a₁, hm₁, mkTridiagReal P a₂, hm₂,
    by norm_num at hi₁; exact hi₁, by simpa using hi₂, hd₁, hd₂⟩

/-- Every `8 × 8` zero-diagonal irreducible tridiagonal sign pattern with edge signs
`![-1, -1, 1, 1, 1, -1, -1]` (`(P₈')_-`) admits two simple-eigenvalue realizations with distinct
inertias `(4, 4, 0)` and `(2, 2, 4)`. -/
theorem exists_distinct_witness_P8PrimeNeg {P : Matrix (Fin 8) (Fin 8) SignType}
    (hP : IsIrreducibleTridiagonal P) (hPzd : HasZeroDiag P)
    (hs : tridiagEdgeSign P = ![-1, -1, 1, 1, 1, -1, -1]) :
    ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ ≠ inertia B₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) :=
  distinct_witness_of_inertia (by decide) (exists_inertia_witness_P8PrimeNeg hP hPzd hs)

/-! #### Concrete Paper-Example Specializations (`P₄, P₄₋, P₆, P₆₋, P₆', P₆'₋, P₈', P₈'₋`) -/

private lemma mkTridiagPattern_spec (n : ℕ) (up lo : Fin (n - 1) → SignType)
    (hup : ∀ i, up i ≠ 0) (hlo : ∀ i, lo i ≠ 0) :
    IsIrreducibleTridiagonal (mkTridiagPattern up lo) ∧
      HasZeroDiag (mkTridiagPattern up lo) ∧
      tridiagEdgeSign (mkTridiagPattern up lo) = fun i ↦ up i * lo i := by
  refine ⟨isIrreducibleTridiagonal_iff.mpr ⟨isTridiagonal_mkTridiagPattern up lo, fun i hi ↦ ?_⟩,
    hasZeroDiag_mkTridiagPattern up lo, ?_⟩
  · simp only [mkTridiagPattern_apply]
    refine ⟨by simpa using hup ⟨i, by omega⟩, ?_⟩
    split_ifs with hbad
    · omega
    · exact hlo ⟨i, by omega⟩
  · funext i
    simp only [tridiagEdgeSign_def, edgeSign_def, mkTridiagPattern_apply, dite_true]
    split_ifs with hbad
    · omega
    · exact congrArg₂ (· * ·) (congrArg up (Fin.ext rfl)) (congrArg lo (Fin.ext rfl))

private lemma negUpperPattern_mkTridiagPattern_spec (n : ℕ) (up lo : Fin (n - 1) → SignType)
    (hup : ∀ i, up i ≠ 0) (hlo : ∀ i, lo i ≠ 0) :
    IsIrreducibleTridiagonal (negUpperPattern (mkTridiagPattern up lo)) ∧
      HasZeroDiag (negUpperPattern (mkTridiagPattern up lo)) ∧
      tridiagEdgeSign (negUpperPattern (mkTridiagPattern up lo)) = fun i ↦ -(up i * lo i) := by
  obtain ⟨hirr, hzd, hsign⟩ := mkTridiagPattern_spec n up lo hup hlo
  rw [isIrreducibleTridiagonal_iff] at hirr
  refine ⟨isIrreducibleTridiagonal_iff.mpr
      ⟨fun i j hij ↦ by simp [negUpperPattern_apply, hirr.1 i j hij], fun i hi ↦ ?_⟩,
    hasZeroDiag_iff.mpr fun i ↦ by simp [negUpperPattern_apply, hasZeroDiag_iff.mp hzd i], ?_⟩
  · rcases hirr.2 i hi with ⟨h1, h2⟩
    exact ⟨by simp [negUpperPattern_apply, show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) < ⟨i + 1, hi⟩
        by simp [Fin.lt_def], h1],
      by simp [negUpperPattern_apply, show ¬ ((⟨i + 1, hi⟩ : Fin n) < ⟨i, Nat.lt_of_succ_lt hi⟩)
        by simp [Fin.lt_def], h2]⟩
  · funext i
    have h1 := congrFun hsign i
    simp only [tridiagEdgeSign_def, edgeSign_def, negUpperPattern_apply, Fin.lt_def] at h1 ⊢
    simp [← h1]

private lemma not_requiresUniqueInertia_of_witness {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType}
    {I₁ I₂ : ℕ × ℕ × ℕ} (hne : I₁ ≠ I₂)
    (hw : ∃ B₁ ∈ qualitativeClass P, ∃ B₂ ∈ qualitativeClass P,
      inertia B₁ = I₁ ∧ inertia B₂ = I₂ ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1)) :
    ¬ RequiresUniqueInertia P := by
  intro h; obtain ⟨B₁, hB₁, B₂, hB₂, hi₁, hi₂, -, -⟩ := hw
  have heq := requiresUniqueInertia_iff.mp h B₁ hB₁ B₂ hB₂; rw [hi₁, hi₂] at heq; exact hne heq

/-- Example `\label{eg3.1}` (`P₄`): `patternP4` admits simple-eigenvalue realizations with
inertias `(2, 2, 0)` and `(0, 0, 4)`. -/
theorem exists_distinct_witness_patternP4 :
    ∃ B₁ ∈ qualitativeClass patternP4, ∃ B₂ ∈ qualitativeClass patternP4,
      inertia B₁ = (2, 2, 0) ∧ inertia B₂ = (0, 0, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP4_def]
  obtain ⟨h1, h2, h3⟩ := mkTridiagPattern_spec 4 ![1, -1, 1] ![1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P4 h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- Example `\label{eg3.1}` (`(P₄)_-`): `patternP4Neg` admits simple-eigenvalue realizations with
inertias `(2, 2, 0)` and `(0, 0, 4)`. -/
theorem exists_distinct_witness_patternP4Neg :
    ∃ B₁ ∈ qualitativeClass patternP4Neg, ∃ B₂ ∈ qualitativeClass patternP4Neg,
      inertia B₁ = (2, 2, 0) ∧ inertia B₂ = (0, 0, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP4Neg_def, patternP4_def]
  obtain ⟨h1, h2, h3⟩ := negUpperPattern_mkTridiagPattern_spec 4 ![1, -1, 1] ![1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P4Neg h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- Example `\label{eg2.21}` (`P₆`): `patternP6` admits simple-eigenvalue realizations with
inertias `(0, 0, 6)` and `(2, 2, 2)`. -/
theorem exists_distinct_witness_patternP6 :
    ∃ B₁ ∈ qualitativeClass patternP6, ∃ B₂ ∈ qualitativeClass patternP6,
      inertia B₁ = (0, 0, 6) ∧ inertia B₂ = (2, 2, 2) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP6_def]
  obtain ⟨h1, h2, h3⟩ := mkTridiagPattern_spec 6 ![1, 1, -1, 1, 1] ![1, 1, 1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P6 h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- Example `\label{eg2.21}` (`(P₆)_-`): `patternP6Neg` admits simple-eigenvalue realizations with
inertias `(3, 3, 0)` and `(1, 1, 4)`. -/
theorem exists_distinct_witness_patternP6Neg :
    ∃ B₁ ∈ qualitativeClass patternP6Neg, ∃ B₂ ∈ qualitativeClass patternP6Neg,
      inertia B₁ = (3, 3, 0) ∧ inertia B₂ = (1, 1, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP6Neg_def, patternP6_def]
  obtain ⟨h1, h2, h3⟩ := negUpperPattern_mkTridiagPattern_spec 6 ![1, 1, -1, 1, 1] ![1, 1, 1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P6Neg h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- Example `\label{ega21}` (`P₆'`): `patternP6Prime` admits simple-eigenvalue realizations with
inertias `(2, 2, 2)` and `(0, 0, 6)`. -/
theorem exists_distinct_witness_patternP6Prime :
    ∃ B₁ ∈ qualitativeClass patternP6Prime, ∃ B₂ ∈ qualitativeClass patternP6Prime,
      inertia B₁ = (2, 2, 2) ∧ inertia B₂ = (0, 0, 6) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP6Prime_def]
  obtain ⟨h1, h2, h3⟩ := mkTridiagPattern_spec 6 ![1, -1, -1, -1, 1] ![1, 1, 1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P6Prime h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- Example `\label{ega21}` (`(P₆')_-`): `patternP6PrimeNeg` admits simple-eigenvalue realizations
with inertias `(3, 3, 0)` and `(1, 1, 4)`. -/
theorem exists_distinct_witness_patternP6PrimeNeg :
    ∃ B₁ ∈ qualitativeClass patternP6PrimeNeg, ∃ B₂ ∈ qualitativeClass patternP6PrimeNeg,
      inertia B₁ = (3, 3, 0) ∧ inertia B₂ = (1, 1, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP6PrimeNeg_def, patternP6Prime_def]
  obtain ⟨h1, h2, h3⟩ :=
    negUpperPattern_mkTridiagPattern_spec 6 ![1, -1, -1, -1, 1] ![1, 1, 1, 1, 1]
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P6PrimeNeg h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- Example `\label{ega11}` (`P₈'`): `patternP8Prime` admits simple-eigenvalue realizations with
inertias `(2, 2, 4)` and `(0, 0, 8)`. -/
theorem exists_distinct_witness_patternP8Prime :
    ∃ B₁ ∈ qualitativeClass patternP8Prime, ∃ B₂ ∈ qualitativeClass patternP8Prime,
      inertia B₁ = (2, 2, 4) ∧ inertia B₂ = (0, 0, 8) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP8Prime_def]
  obtain ⟨h1, h2, h3⟩ := mkTridiagPattern_spec 8 ![1, 1, -1, -1, -1, 1, 1] ![1, 1, 1, 1, 1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P8Prime h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- Example `\label{ega11}` (`(P₈')_-`): `patternP8PrimeNeg` admits simple-eigenvalue realizations
with inertias `(4, 4, 0)` and `(2, 2, 4)`. -/
theorem exists_distinct_witness_patternP8PrimeNeg :
    ∃ B₁ ∈ qualitativeClass patternP8PrimeNeg, ∃ B₂ ∈ qualitativeClass patternP8PrimeNeg,
      inertia B₁ = (4, 4, 0) ∧ inertia B₂ = (2, 2, 4) ∧
      (∀ z, (complexEigs B₁).count z ≤ 1) ∧ (∀ z, (complexEigs B₂).count z ≤ 1) := by
  rw [patternP8PrimeNeg_def, patternP8Prime_def]
  obtain ⟨h1, h2, h3⟩ :=
    negUpperPattern_mkTridiagPattern_spec 8 ![1, 1, -1, -1, -1, 1, 1] ![1, 1, 1, 1, 1, 1, 1]
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  exact exists_inertia_witness_P8PrimeNeg h1 h2 (h3.trans (by funext i; fin_cases i <;> decide))

/-- `patternP4` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP4 : ¬ RequiresUniqueInertia patternP4 :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP4

/-- `patternP4Neg` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP4Neg : ¬ RequiresUniqueInertia patternP4Neg :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP4Neg

/-- `patternP6` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP6 : ¬ RequiresUniqueInertia patternP6 :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP6

/-- `patternP6Neg` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP6Neg : ¬ RequiresUniqueInertia patternP6Neg :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP6Neg

/-- `patternP6Prime` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP6Prime : ¬ RequiresUniqueInertia patternP6Prime :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP6Prime

/-- `patternP6PrimeNeg` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP6PrimeNeg :
    ¬ RequiresUniqueInertia patternP6PrimeNeg :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP6PrimeNeg

/-- `patternP8Prime` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP8Prime : ¬ RequiresUniqueInertia patternP8Prime :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP8Prime

/-- `patternP8PrimeNeg` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternP8PrimeNeg :
    ¬ RequiresUniqueInertia patternP8PrimeNeg :=
  not_requiresUniqueInertia_of_witness (by decide) exists_distinct_witness_patternP8PrimeNeg

end ForbiddenWitnessPairs

/-! ### 5. Submatrix Contiguity for Irreducible Tridiagonal Patterns -/

section SubmatrixContiguity

/-- Every irreducible tridiagonal submatrix `Q = P.submatrix r c` of order `k ≥ 3` inside a
tridiagonal matrix `P` is a contiguous principal submatrix (`r = c` and `r i = r 0 + i`). -/
theorem isSubmatrix_tridiag_contiguous {k n : ℕ} (hk : 3 ≤ k)
    {Q : Matrix (Fin k) (Fin k) SignType} {P : Matrix (Fin n) (Fin n) SignType}
    (hQ : IsIrreducibleTridiagonal Q) (hP : P.IsTridiagonal)
    {r c : Fin k → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    (hsub : P.submatrix r c = Q) :
    r = c ∧ ∀ i : Fin k, (r i : ℕ) = (r ⟨0, by omega⟩ : ℕ) + i.1 := by
  have hQband := (isIrreducibleTridiagonal_iff.mp hQ).2
  have hstep : ∀ (i : ℕ) (hi : i + 1 < k),
      (r ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) = (c ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) ∧
      (r ⟨i + 1, hi⟩ : ℕ) = (r ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) + 1 ∧
      (c ⟨i + 1, hi⟩ : ℕ) = (r ⟨i + 1, hi⟩ : ℕ) := by
    intro i hi
    have hlt_idx : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k) < ⟨i + 1, hi⟩ := by simp [Fin.lt_def]
    have hr_lt : (r ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) < (r ⟨i + 1, hi⟩ : ℕ) := hr hlt_idx
    have hc_lt : (c ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) < (c ⟨i + 1, hi⟩ : ℕ) := hc hlt_idx
    have hne1 : P (r ⟨i, Nat.lt_of_succ_lt hi⟩) (c ⟨i + 1, hi⟩) ≠ 0 := by
      have heq := congrFun (congrFun hsub ⟨i, Nat.lt_of_succ_lt hi⟩) ⟨i + 1, hi⟩
      rw [Matrix.submatrix_apply] at heq; rw [heq]; exact (hQband i hi).1
    have hne2 : P (r ⟨i + 1, hi⟩) (c ⟨i, Nat.lt_of_succ_lt hi⟩) ≠ 0 := by
      have heq := congrFun (congrFun hsub ⟨i + 1, hi⟩) ⟨i, Nat.lt_of_succ_lt hi⟩
      rw [Matrix.submatrix_apply] at heq; rw [heq]; exact (hQband i hi).2
    have hbound1 : (c ⟨i + 1, hi⟩ : ℕ) ≤ (r ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) + 1 := by
      by_contra hgt; exact hne1 (hP _ _ (Or.inl (by omega)))
    have hbound2 : (r ⟨i + 1, hi⟩ : ℕ) ≤ (c ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) + 1 := by
      by_contra hgt; exact hne2 (hP _ _ (Or.inr (by omega)))
    omega
  have hrc : r = c := by
    funext i; apply Fin.ext
    by_cases hi : i.1 + 1 < k
    · exact (hstep i.1 hi).1
    · have hprev := (hstep (i.1 - 1) (by omega)).2.2
      have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
      rw [heq] at hprev; exact hprev.symm
  have hcontig : ∀ (m : ℕ) (hm : m < k), (r ⟨m, hm⟩ : ℕ) = (r ⟨0, by omega⟩ : ℕ) + m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih => intro hm; rw [(hstep m hm).2.1, ih (Nat.lt_of_succ_lt hm)]; omega
  exact ⟨hrc, fun i ↦ hcontig i.1 i.2⟩

end SubmatrixContiguity

end Papers.arxiv_2508_21509
