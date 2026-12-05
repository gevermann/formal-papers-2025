module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2510_25948.AlternantMVOP

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Block Vandermonde Interpolation and Alternant Invertibility

Formalization of the Section 3 block Vandermonde theory (`MVOP_algebrav4.tex`, lines 417–648) of
Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`), under standard Lean axioms:

1. Block Vandermonde matrices `blockVandermonde` and the Vandermonde condition
   `SatisfiesBlockVandermonde` (Definition `\ref{def:vandermonde}`), pairwise distinctness
   `blockVandermonde_pairwise_ne`, and a `2 × 2` counterexample to the converse
   `exists_pairwise_ne_not_blockVandermonde`.
2. Monic matrix polynomial interpolation `monicMatrixPoly_interpolation`
   (Proposition `\ref{thm:interpolation}`), vanishing lemma
   `matrixPoly_eq_zero_of_eval_blockVandermonde`, and existence and uniqueness of MVOPs determined
   by evaluations on spectral parameters (`mvopPoly_unique_eval_of_blockVandermonde`,
   `mvopPoly_existsUnique_of_blockVandermonde`).
3. Alternant determinant formula `alternantL_det_of_poly`, invertibility
   `alternantL_isUnit_of_poly`, block Vandermonde invertibility and `SatisfiesBlockVandermonde`
   for conjugated diagonal powers (`alternant_blockVandermonde_isUnit`,
   `alternant_satisfiesBlockVandermonde`) and for `spectralTheta`
   (`alternant_spectralTheta_blockVandermonde_isUnit`,
   `alternant_spectralTheta_satisfiesBlockVandermonde`, Proposition `\ref{prop:L-R}`, items 1–2),
   and non-constancy of `R_0` (`alternantR_zero_nonconstant_of_deg_one`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped InnerProductSpace

section BlockVandermonde

/-- Block Vandermonde matrix `V(θ_0, …, θ_k)` with `(r, c)`-block equal to `θ_c^r`
(Definition `\ref{def:vandermonde}`). -/
def blockVandermonde {n : ℕ} (θ : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ :=
  Matrix.of fun (r : Fin (k + 1) × Fin n) (c : Fin (k + 1) × Fin n) ↦
    (θ c.1.1 ^ r.1.1) r.2 c.2

/-- Entry evaluation of `blockVandermonde`. -/
@[simp] theorem blockVandermonde_apply {n : ℕ} (θ : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    (r c : Fin (k + 1) × Fin n) :
    blockVandermonde θ k r c = (θ c.1.1 ^ r.1.1) r.2 c.2 := rfl

/-- The `0`-th block Vandermonde matrix `V(θ_0)` is the identity, hence invertible. -/
theorem blockVandermonde_zero_isUnit {n : ℕ} (θ : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    IsUnit (blockVandermonde θ 0) := by
  have h1 : blockVandermonde θ 0 = 1 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    have hr1 : r1 = 0 := Fin.ext (by omega)
    have hc1 : c1 = 0 := Fin.ext (by omega)
    subst hr1; subst hc1
    simp [blockVandermonde, Matrix.one_apply]
  rw [h1]
  exact isUnit_one

/-- Vandermonde condition on `(θ_0, …, θ_N)`: every block Vandermonde matrix `V(θ_0, …, θ_k)` for
`1 ≤ k ≤ N` is invertible (Definition `\ref{def:vandermonde}`). -/
def SatisfiesBlockVandermonde {n : ℕ} (N : ℕ) (θ : ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ N → IsUnit (blockVandermonde θ k)

/-- Under `SatisfiesBlockVandermonde N θ`, `blockVandermonde θ k` is invertible for all `k ≤ N`,
including `k = 0`. -/
theorem satisfiesBlockVandermonde_isUnit {n N : ℕ} {θ : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h : SatisfiesBlockVandermonde N θ) {k : ℕ} (hk : k ≤ N) :
    IsUnit (blockVandermonde θ k) := by
  cases k with
  | zero => exact blockVandermonde_zero_isUnit θ
  | succ m => exact h (m + 1) (Nat.succ_pos m) hk

/-- Remark: invertibility of `V(θ_0, …, θ_k)` implies pairwise distinctness `θ_i ≠ θ_j` for
`i ≠ j`. -/
theorem blockVandermonde_pairwise_ne {n : ℕ} [NeZero n] {θ : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {k : ℕ} (hV : IsUnit (blockVandermonde θ k)) :
    ∀ i j : Fin (k + 1), i ≠ j → θ i.1 ≠ θ j.1 := by
  intro i j hij hθ
  have hdet0 : (blockVandermonde θ k).det = 0 := by
    let z : Fin n := ⟨0, NeZero.pos n⟩
    refine Matrix.det_zero_of_column_eq (i := (i, z)) (j := (j, z))
      (fun h ↦ hij (Prod.mk.inj h).1) fun r ↦ ?_
    simp [blockVandermonde, hθ]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hV |>.ne_zero hdet0

/-- Counterexample to the converse of `blockVandermonde_pairwise_ne`: `diag(0, 1)` and
`diag(0, 2)` are distinct yet `V(θ_0, θ_1)` is singular. -/
theorem exists_pairwise_ne_not_blockVandermonde :
    ∃ θ : ℕ → Matrix (Fin 2) (Fin 2) ℂ,
      θ 0 = Matrix.diagonal ![0, 1] ∧ θ 1 = Matrix.diagonal ![0, 2] ∧
      θ 0 ≠ θ 1 ∧ ¬ IsUnit (blockVandermonde θ 1) := by
  let θ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    if k = 0 then Matrix.diagonal ![0, 1] else Matrix.diagonal ![0, 2]
  have h0 : θ 0 = Matrix.diagonal ![0, 1] := rfl
  have h1 : θ 1 = Matrix.diagonal ![0, 2] := rfl
  have hne : θ 0 ≠ θ 1 := by
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
    norm_num [h0, h1] at h11
  have hnot : ¬ IsUnit (blockVandermonde θ 1) := by
    intro hu
    have hdet0 : (blockVandermonde θ 1).det = 0 := by
      refine Matrix.det_zero_of_column_eq
        (i := ((0 : Fin 2), (0 : Fin 2))) (j := ((1 : Fin 2), (0 : Fin 2)))
        (by decide) fun ⟨r1, r2⟩ ↦ ?_
      fin_cases r1 <;> fin_cases r2 <;> simp [blockVandermonde, h0, h1]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero hdet0
  exact ⟨θ, h0, h1, hne, hnot⟩

private lemma poly_eval_eq_sum_fin {n r : ℕ} (P : Polynomial (Matrix (Fin n) (Fin n) ℂ))
    (hdeg : P.natDegree ≤ r) (x : Matrix (Fin n) (Fin n) ℂ) :
    P.eval x = ∑ m : Fin (r + 1), P.coeff m.1 * x ^ m.1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]

private lemma poly_finset_sum_coeff {α : Type*} {R : Type*} [Semiring R]
    (s : Finset α) (f : α → Polynomial R) (d : ℕ) :
    (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma poly_eval_finset_sum {α : Type*} {R : Type*} [Semiring R]
    (s : Finset α) (f : α → Polynomial R) (x : R) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma vecMul_blockVandermonde_eq {n r : ℕ} (θ : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (M : Fin (r + 1) → Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (j : Fin (r + 1)) (t : Fin n) :
    ((fun p : Fin (r + 1) × Fin n ↦ M p.1 i p.2) ᵥ* blockVandermonde θ r) (j, t) =
      (∑ m : Fin (r + 1), M m * θ j.1 ^ m.1) i t := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_apply]
  rfl

/-- Vanishing lemma: a matrix polynomial of degree at most `r` that vanishes at `θ_0, …, θ_r`
when `V(θ_0, …, θ_r)` is invertible must be the zero polynomial. -/
theorem matrixPoly_eq_zero_of_eval_blockVandermonde {n r : ℕ}
    {θ : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (D : Polynomial (Matrix (Fin n) (Fin n) ℂ)) (hdeg : D.natDegree ≤ r)
    (hV : IsUnit (blockVandermonde θ r))
    (heval : ∀ j : Fin (r + 1), D.eval (θ j.1) = 0) :
    D = 0 := by
  obtain ⟨u, hu⟩ := hV
  let uinv : Matrix (Fin (r + 1) × Fin n) (Fin (r + 1) × Fin n) ℂ :=
    (u⁻¹ : (Matrix _ _ ℂ)ˣ)
  have hcoeff_le : ∀ m : Fin (r + 1), D.coeff m.1 = 0 := by
    have hv0 : ∀ i : Fin n, (fun p : Fin (r + 1) × Fin n ↦ D.coeff p.1.1 i p.2) = 0 := by
      intro i
      let v : Fin (r + 1) × Fin n → ℂ := fun p ↦ D.coeff p.1.1 i p.2
      have hvV : v ᵥ* (u : Matrix (Fin (r + 1) × Fin n) (Fin (r + 1) × Fin n) ℂ) = 0 := by
        ext ⟨j, t⟩
        rw [hu, vecMul_blockVandermonde_eq θ (fun m ↦ D.coeff m.1) i j t,
          ← poly_eval_eq_sum_fin D hdeg (θ j.1), heval j]
        rfl
      calc v = v ᵥ* 1 := (Matrix.vecMul_one v).symm
        _ = v ᵥ* ((u : Matrix _ _ ℂ) * uinv) := by rw [Units.mul_inv]
        _ = (v ᵥ* (u : Matrix _ _ ℂ)) ᵥ* uinv := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hvV, Matrix.zero_vecMul]
    intro m
    ext i t
    exact congrFun (hv0 i) (m, t)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
  by_cases hd : d ≤ r
  · exact hcoeff_le ⟨d, Nat.lt_succ_of_le hd⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp hd))

/-- Proposition `\ref{thm:interpolation}`: given `k` pairs `(θ_i, Y_i)` whose block Vandermonde
matrix `V(θ_0, …, θ_{k-1})` is invertible, there exists a unique monic matrix polynomial `P` of
degree `k` satisfying `P(θ_i) = Y_i` for all `i < k`. -/
theorem monicMatrixPoly_interpolation {n : ℕ} [NeZero n] (k : ℕ)
    (θ Y : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hk : 1 ≤ k → IsUnit (blockVandermonde θ (k - 1))) :
    ∃! P : Polynomial (Matrix (Fin n) (Fin n) ℂ),
      P.Monic ∧ P.natDegree = k ∧ ∀ i : Fin k, P.eval (θ i.1) = Y i.1 := by
  cases k with
  | zero =>
    refine ⟨1, ⟨monic_one, natDegree_one, fun i ↦ Fin.elim0 i⟩, ?_⟩
    rintro Q ⟨hQmonic, hQdeg, -⟩
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    cases d with
    | zero =>
      rw [Polynomial.coeff_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simpa [Polynomial.leadingCoeff, hQdeg] using hQmonic.leadingCoeff
    | succ d =>
      rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero d)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | succ m =>
    have hV : IsUnit (blockVandermonde θ m) := hk (Nat.succ_pos m)
    obtain ⟨u, hu⟩ := hV
    let Vinv : Matrix (Fin (m + 1) × Fin n) (Fin (m + 1) × Fin n) ℂ :=
      (u⁻¹ : (Matrix _ _ ℂ)ˣ)
    let rhs : Fin n → Fin (m + 1) × Fin n → ℂ := fun i p ↦
      (Y p.1.1 - θ p.1.1 ^ (m + 1)) i p.2
    let M : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ := fun r ↦
      Matrix.of fun i l ↦ (rhs i ᵥ* Vinv) (r, l)
    let P : Polynomial (Matrix (Fin n) (Fin n) ℂ) :=
      X ^ (m + 1) + ∑ r : Fin (m + 1), C (M r) * X ^ r.1
    have hPcoeff_top : P.coeff (m + 1) = 1 := by
      simp only [P, coeff_add, coeff_X_pow, ↓reduceIte, poly_finset_sum_coeff, coeff_C_mul_X_pow]
      have hsum0 : ∑ x : Fin (m + 1), (if m + 1 = x.1 then M x else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt x.2)
      rw [hsum0, add_zero]
    have hPcoeff_gt : ∀ d, m + 1 < d → P.coeff d = 0 := by
      intro d hd
      simp only [P, coeff_add, coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hd), zero_add,
        poly_finset_sum_coeff, coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hPdeg : P.natDegree = m + 1 := by
      refine le_antisymm ?_ ?_
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hPcoeff_gt
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hPcoeff_top]
        exact one_ne_zero
    have hPmonic : P.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hPdeg, hPcoeff_top]
    have hPeval : ∀ j : Fin (m + 1), P.eval (θ j.1) = Y j.1 := by
      intro j
      have hPev : P.eval (θ j.1) = θ j.1 ^ (m + 1) + ∑ r : Fin (m + 1), M r * θ j.1 ^ r.1 := by
        simp only [P, eval_add, eval_X_pow, poly_eval_finset_sum, eval_C_mul]
      rw [hPev]
      ext i t
      rw [Matrix.add_apply, ← vecMul_blockVandermonde_eq θ M i j t]
      have hrow : (fun p : Fin (m + 1) × Fin n ↦ M p.1 i p.2) = rhs i ᵥ* Vinv := by
        ext ⟨r, l⟩; rfl
      rw [hrow, ← hu, Matrix.vecMul_vecMul]
      have hmul : Vinv * (u : Matrix _ _ ℂ) = 1 := Units.inv_mul u
      rw [hmul, Matrix.vecMul_one]
      simp [rhs]
    refine ⟨P, ⟨hPmonic, hPdeg, hPeval⟩, ?_⟩
    rintro Q ⟨hQmonic, hQdeg, hQeval⟩
    have hDdeg : (Q - P).natDegree ≤ m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
      rw [Polynomial.coeff_sub]
      by_cases hdm : d = m + 1
      · subst hdm
        have hQc : Q.coeff (m + 1) = 1 := by
          simpa [Polynomial.leadingCoeff, hQdeg] using hQmonic.leadingCoeff
        rw [hQc, hPcoeff_top, sub_self]
      · have hd' : m + 1 < d := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), hPcoeff_gt d hd', sub_self]
    have hDeval : ∀ j : Fin (m + 1), (Q - P).eval (θ j.1) = 0 := fun j ↦ by
      rw [Polynomial.eval_sub, hQeval j, hPeval j, sub_self]
    exact sub_eq_zero.mp
      (matrixPoly_eq_zero_of_eval_blockVandermonde (Q - P) hDdeg ⟨u, hu⟩ hDeval)

private lemma isUnit_conjTranspose_mat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    IsUnit Mᴴ := by
  obtain ⟨u, hu⟩ := hM
  refine ⟨⟨(u : Matrix (Fin n) (Fin n) ℂ)ᴴ,
      ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ, ?_, ?_⟩, ?_⟩
  · rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  · rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  · simp [hu]

/-- Proposition: if `(θ_j)` satisfies the block Vandermonde condition up to `N` and `A_1, …, A_N`
are invertible, then any degree-bounded family of matrix polynomials `Q_k` solving the evaluated
three-term recurrence on `θ_0, …, θ_N` with `Q_0(θ_0) = 1` coincides identically with
`mvopPoly A B`. -/
theorem mvopPoly_unique_eval_of_blockVandermonde {n N : ℕ} [NeZero n]
    (A B θ : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hV : SatisfiesBlockVandermonde N θ)
    (hA : ∀ m, 1 ≤ m → m ≤ N → IsUnit (A m))
    (Q : ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ))
    (hdeg : ∀ k ≤ N, (Q k).natDegree ≤ k)
    (hQ0 : (Q 0).eval (θ 0) = 1)
    (hrec : ∀ k, k < N → ∀ j : Fin (N + 1),
      (A (k + 1))ᴴ * (Q (k + 1)).eval (θ j.1) + B k * (Q k).eval (θ j.1) +
        (if 0 < k then A k * (Q (k - 1)).eval (θ j.1) else 0) =
        (Q k).eval (θ j.1) * θ j.1) :
    ∀ k ≤ N, Q k = mvopPoly A B k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have hDdeg : (Q 0 - mvopPoly A B 0).natDegree ≤ 0 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simpa [mvopPoly_zero, natDegree_one] using hdeg 0 (Nat.zero_le N)
      have hDeval : ∀ j : Fin 1, (Q 0 - mvopPoly A B 0).eval (θ j.1) = 0 := fun j ↦ by
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simp [mvopPoly_zero, hQ0]
      exact sub_eq_zero.mp (matrixPoly_eq_zero_of_eval_blockVandermonde
        (Q 0 - mvopPoly A B 0) hDdeg (blockVandermonde_zero_isUnit θ) hDeval)
    | succ m =>
      have hm : m < N := by omega
      have ihm : Q m = mvopPoly A B m := ih m (Nat.lt_succ_self m) (by omega)
      have hAh : IsUnit (A (m + 1))ᴴ := isUnit_conjTranspose_mat (hA (m + 1) (by omega) hk)
      have hPdeg : (mvopPoly A B (m + 1)).natDegree = m + 1 :=
        (mvopPoly_natDegree_and_leadingCoeff A B (m + 1)
          (fun r hr1 hr2 ↦ hA r hr1 (by omega))).1
      have hDdeg : (Q (m + 1) - mvopPoly A B (m + 1)).natDegree ≤ m + 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        exact max_le (hdeg (m + 1) hk) (le_of_eq hPdeg)
      have hDeval : ∀ j : Fin (m + 2), (Q (m + 1) - mvopPoly A B (m + 1)).eval (θ j.1) = 0 := by
        intro j
        have hrecQ := hrec m hm ⟨j.1, by omega⟩
        have hrecP := congrArg (Polynomial.eval (θ j.1))
          (mvopPoly_recurrence A B m (hA (m + 1) (by omega) hk))
        simp only [eval_add, eval_C_mul, eval_mul_X] at hrecP
        have hifP : (if 0 < m then C (A m) * mvopPoly A B (m - 1) else 0).eval (θ j.1) =
            if 0 < m then A m * (mvopPoly A B (m - 1)).eval (θ j.1) else 0 := by
          split_ifs <;> simp
        rw [hifP] at hrecP
        have htail : (if 0 < m then A m * (Q (m - 1)).eval (θ j.1) else 0) =
            if 0 < m then A m * (mvopPoly A B (m - 1)).eval (θ j.1) else 0 := by
          split_ifs with hm0
          · rw [ih (m - 1) (by omega) (by omega)]
          · rfl
        rw [ihm, htail] at hrecQ
        have hmul : (A (m + 1))ᴴ * (Q (m + 1)).eval (θ j.1) =
            (A (m + 1))ᴴ * (mvopPoly A B (m + 1)).eval (θ j.1) :=
          add_right_cancel (add_right_cancel (hrecQ.trans hrecP.symm))
        have heq : (Q (m + 1)).eval (θ j.1) = (mvopPoly A B (m + 1)).eval (θ j.1) := by
          have hL := congrArg (Ring.inverse (A (m + 1))ᴴ * ·) hmul
          simpa [← mul_assoc, Ring.inverse_mul_cancel _ hAh] using hL
        rw [Polynomial.eval_sub, heq, sub_self]
      exact sub_eq_zero.mp (matrixPoly_eq_zero_of_eval_blockVandermonde
        (Q (m + 1) - mvopPoly A B (m + 1)) hDdeg
        (satisfiesBlockVandermonde_isUnit hV hk) hDeval)

/-- Proposition: if `(θ_j)` satisfies `SatisfiesBlockVandermonde N θ` and `A_1, …, A_N` are
invertible, there exists a unique family `Π_0, …, Π_N` of matrix polynomials with `natDegree = k`,
invertible leading coefficient, `Π_0(θ_0) = 1`, and satisfying the evaluated three-term recurrence
on `θ_0, …, θ_N`. -/
theorem mvopPoly_existsUnique_of_blockVandermonde {n N : ℕ} [NeZero n]
    (A B θ : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hV : SatisfiesBlockVandermonde N θ)
    (hA : ∀ m, 1 ≤ m → m ≤ N → IsUnit (A m)) :
    ∃! Q : Fin (N + 1) → Polynomial (Matrix (Fin n) (Fin n) ℂ),
      (∀ k : Fin (N + 1), (Q k).natDegree = k.1 ∧ IsUnit (Q k).leadingCoeff) ∧
      (Q 0).eval (θ 0) = 1 ∧
      (∀ k : Fin (N + 1), (hk : k.1 < N) → ∀ j : Fin (N + 1),
        (A (k.1 + 1))ᴴ * (Q ⟨k.1 + 1, by omega⟩).eval (θ j.1) + B k.1 * (Q k).eval (θ j.1) +
          (if 0 < k.1 then A k.1 * (Q ⟨k.1 - 1, by omega⟩).eval (θ j.1) else 0) =
          (Q k).eval (θ j.1) * θ j.1) := by
  refine ⟨fun k ↦ mvopPoly A B k.1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    exact mvopPoly_natDegree_and_leadingCoeff A B k.1 fun m hm1 hm2 ↦ hA m hm1 (by omega)
  · simp [mvopPoly_zero]
  · intro k hk j
    have hrecP := congrArg (Polynomial.eval (θ j.1))
      (mvopPoly_recurrence A B k.1 (hA (k.1 + 1) (by omega) (by omega)))
    simp only [eval_add, eval_C_mul, eval_mul_X] at hrecP
    have hifP : (if 0 < k.1 then C (A k.1) * mvopPoly A B (k.1 - 1) else 0).eval (θ j.1) =
        if 0 < k.1 then A k.1 * (mvopPoly A B (k.1 - 1)).eval (θ j.1) else 0 := by
      split_ifs <;> simp
    rwa [hifP] at hrecP
  · rintro Q' ⟨hdeg', hQ0', hrec'⟩
    let Qnat : ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ) :=
      fun k ↦ if hk : k ≤ N then Q' ⟨k, by omega⟩ else 0
    have huniq := mvopPoly_unique_eval_of_blockVandermonde A B θ hV hA Qnat
      (fun k hk ↦ by simp only [Qnat, hk, ↓reduceDIte]; exact le_of_eq (hdeg' ⟨k, by omega⟩).1)
      (by simpa [Qnat] using hQ0')
      (fun k hk j ↦ by
        have hkN : k ≤ N := by omega
        have hk1N : k + 1 ≤ N := by omega
        have hkmN : k - 1 ≤ N := by omega
        simpa [Qnat, hkN, hk1N, hkmN] using hrec' ⟨k, by omega⟩ hk j)
    funext k
    have hkN : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
    simpa [Qnat, hkN] using huniq k.1 hkN

private def polyCoeffMat (n : ℕ) (p : ℕ → Polynomial ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i r ↦ (p i.1).coeff r.1

private lemma polyCoeffMat_isLowerTriangular {n : ℕ} (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i) :
    (polyCoeffMat n p).IsLowerTriangular := by
  intro i r hir
  have hlt : i.1 < r.1 := hir
  change (p i.1).coeff r.1 = 0
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg i.1 i.2]; exact hlt)

private lemma polyCoeffMat_det {n : ℕ} (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i) :
    (polyCoeffMat n p).det = ∏ i : Fin n, (p i.1).leadingCoeff := by
  rw [Matrix.det_of_isLowerTriangular _ (polyCoeffMat_isLowerTriangular p hdeg)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (p i.1).coeff i.1 = (p i.1).leadingCoeff
  rw [Polynomial.leadingCoeff, hdeg i.1 i.2]

private lemma alternantL_eq_polyCoeffMat_mul_vandermonde {n : ℕ} (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i) (μ : ℕ → ℂ) (j : ℕ) :
    alternantL n (fun i s ↦ (p i).eval (μ s)) j =
      polyCoeffMat n p * (Matrix.vandermonde fun ℓ : Fin n ↦ μ (n * j + ℓ.1))ᵀ := by
  ext i ℓ
  rw [alternantL_apply, Matrix.mul_apply]
  rw [Polynomial.eval_eq_sum_range' (by rw [hdeg i.1 i.2]; exact i.2), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [polyCoeffMat, Matrix.vandermonde_apply]

/-- Proposition `\ref{prop:L-R}` (item 1, determinant formula): the determinant of the alternant
matrix `L(j)` equals the product of the leading coefficients of `p_0, …, p_{n-1}` times the
Vandermonde determinant of `μ_{nj}, …, μ_{nj+n-1}`. -/
theorem alternantL_det_of_poly {n : ℕ} (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i) (μ : ℕ → ℂ) (j : ℕ) :
    (alternantL n (fun i s ↦ (p i).eval (μ s)) j).det =
      (∏ i : Fin n, (p i.1).leadingCoeff) *
        (Matrix.vandermonde fun ℓ : Fin n ↦ μ (n * j + ℓ.1)).det := by
  rw [alternantL_eq_polyCoeffMat_mul_vandermonde p hdeg μ j, Matrix.det_mul, Matrix.det_transpose,
    polyCoeffMat_det p hdeg]

/-- Proposition `\ref{prop:L-R}` (item 1, invertibility): `L(j)` is invertible whenever
`deg(p_i) = i`, the leading coefficients are nonzero, and `μ_{nj}, …, μ_{nj+n-1}` are pairwise
distinct. -/
theorem alternantL_isUnit_of_poly {n : ℕ} (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i)
    (hlead : ∀ i < n, (p i).leadingCoeff ≠ 0) (μ : ℕ → ℂ) (j : ℕ)
    (hμ : ∀ a b : Fin n, a ≠ b → μ (n * j + a.1) ≠ μ (n * j + b.1)) :
    IsUnit (alternantL n (fun i s ↦ (p i).eval (μ s)) j) := by
  rw [Matrix.isUnit_iff_isUnit_det, alternantL_det_of_poly p hdeg μ j, isUnit_iff_ne_zero]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlead i.1 i.2) ?_
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro a b hab
  by_contra hne
  exact hμ a b hne hab

private lemma conj_pow_eq {n : ℕ} (L α : Matrix (Fin n) (Fin n) ℂ) (hL : IsUnit L) (r : ℕ) :
    (L * α * L⁻¹) ^ r = L * α ^ r * L⁻¹ := by
  have hLinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  induction r with
  | zero => simp [hLLinv]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    calc L * α ^ m * L⁻¹ * (L * α * L⁻¹)
        = L * α ^ m * (L⁻¹ * L) * α * L⁻¹ := by noncomm_ring
      _ = L * (α ^ m * α) * L⁻¹ := by rw [hLinv]; noncomm_ring

private lemma blockDiag_isUnit_of_each {k n : ℕ}
    (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j : Fin (k + 1), IsUnit (B j)) :
    IsUnit (Matrix.of fun (r c : Fin (k + 1) × Fin n) ↦
      if r.1 = c.1 then B c.1 r.2 c.2 else 0) := by
  let M : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ :=
    Matrix.of fun r c ↦ if r.1 = c.1 then B c.1 r.2 c.2 else 0
  let Minv : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ :=
    Matrix.of fun r c ↦ if r.1 = c.1 then (B c.1)⁻¹ r.2 c.2 else 0
  have hmul : M * Minv = 1 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrc : r1 = c1
    · subst hrc
      rw [Finset.sum_eq_single r1]
      · simp only [M, Minv, Matrix.of_apply, ↓reduceIte]
        have hBB : B r1 * (B r1)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (B r1) ((Matrix.isUnit_iff_isUnit_det _).mp (hB r1))
        have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X r2 c2) hBB
        rw [Matrix.mul_apply] at hentry
        simpa [Matrix.one_apply] using hentry
      · intro x _ hx; simp [M, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ r1) h
    · simp only [Matrix.one_apply, Prod.mk.injEq, hrc, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hrx : r1 = x
      · subst hrx; simp [Minv, hrc]
      · simp [M, hrx]
  have hmul' : Minv * M = 1 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrc : r1 = c1
    · subst hrc
      rw [Finset.sum_eq_single r1]
      · simp only [M, Minv, Matrix.of_apply, ↓reduceIte]
        have hBB : (B r1)⁻¹ * B r1 = 1 :=
          Matrix.nonsing_inv_mul (B r1) ((Matrix.isUnit_iff_isUnit_det _).mp (hB r1))
        have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X r2 c2) hBB
        rw [Matrix.mul_apply] at hentry
        simpa [Matrix.one_apply] using hentry
      · intro x _ hx; simp [Minv, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ r1) h
    · simp only [Matrix.one_apply, Prod.mk.injEq, hrc, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hrx : r1 = x
      · subst hrx; simp [M, hrc]
      · simp [Minv, hrx]
  exact ⟨⟨M, Minv, hmul, hmul'⟩, rfl⟩

/-- Proposition `\ref{prop:L-R}` (item 2): for polynomials `p_0, …, p_{n-1}` with `deg(p_i) = i`
and nonzero leading coefficients, and pairwise distinct spectral nodes
`μ_0, …, μ_{n(N+1)-1}`, the conjugated diagonal powers `θ_j = L(j) α_j L(j)⁻¹` have invertible
block Vandermonde matrices `V(θ_0, …, θ_k)` for every `k ≤ N`. -/
theorem alternant_blockVandermonde_isUnit {n N : ℕ} (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i)
    (hlead : ∀ i < n, (p i).leadingCoeff ≠ 0) (μ : ℕ → ℂ)
    (hμ : ∀ a b : Fin (n * (N + 1)), a ≠ b → μ a.1 ≠ μ b.1) :
    let S := fun i s ↦ (p i).eval (μ s)
    let L := fun j ↦ alternantL n S j
    let α := fun j ↦ Matrix.diagonal fun i : Fin n ↦ μ (n * j + i.1) ^ n
    let θ := fun j ↦ L j * α j * (L j)⁻¹
    ∀ k ≤ N, IsUnit (blockVandermonde θ k) := by
  intro S L α θ k hk
  have hLunit : ∀ j : Fin (k + 1), IsUnit (L j.1) := by
    intro j
    refine alternantL_isUnit_of_poly p hdeg hlead μ j.1 fun a b hab ↦ ?_
    have ha : n * j.1 + a.1 < n * (N + 1) := by nlinarith [j.2, a.2, hk]
    have hb : n * j.1 + b.1 < n * (N + 1) := by nlinarith [j.2, b.2, hk]
    exact hμ ⟨n * j.1 + a.1, ha⟩ ⟨n * j.1 + b.1, hb⟩ fun h ↦
      hab (Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
  have hLinv_unit : ∀ j : Fin (k + 1), IsUnit (L j.1)⁻¹ := by
    intro j
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : IsUnit (L j.1).det := (Matrix.isUnit_iff_isUnit_det _).mp (hLunit j)
    have hmul : (L j.1)⁻¹.det * (L j.1).det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hmul
  let Cblock : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ :=
    Matrix.of fun r s ↦ if r.1 = s.1 then polyCoeffMat n p r.2 s.2 else 0
  let Vfull : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ :=
    Matrix.of fun s c ↦ μ (n * c.1.1 + c.2.1) ^ (n * s.1.1 + s.2.1)
  let Dinv : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) ℂ :=
    Matrix.of fun r c ↦ if r.1 = c.1 then (L c.1.1)⁻¹ r.2 c.2 else 0
  have hC_unit : IsUnit Cblock := by
    refine blockDiag_isUnit_of_each (fun _ : Fin (k + 1) ↦ polyCoeffMat n p) fun _ ↦ ?_
    rw [Matrix.isUnit_iff_isUnit_det, polyCoeffMat_det p hdeg, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlead i.1 i.2
  have hD_unit : IsUnit Dinv :=
    blockDiag_isUnit_of_each (fun j : Fin (k + 1) ↦ (L j.1)⁻¹) hLinv_unit
  have hV_unit : IsUnit Vfull := by
    let e : (Fin (k + 1) × Fin n) ≃ Fin ((k + 1) * n) := finProdFinEquiv
    have he_val : ∀ x : Fin (k + 1) × Fin n, (e x).1 = n * x.1.1 + x.2.1 := fun ⟨a, b⟩ ↦ by
      simp [e, finProdFinEquiv]; ring
    have hre : Vfull.reindex e e =
        (Matrix.vandermonde fun m : Fin ((k + 1) * n) ↦ μ m.1)ᵀ := by
      ext a b
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply]
      change μ (n * (e.symm b).1.1 + (e.symm b).2.1) ^ (n * (e.symm a).1.1 + (e.symm a).2.1) =
        μ b.1 ^ a.1
      rw [← he_val (e.symm b), ← he_val (e.symm a), e.apply_symm_apply, e.apply_symm_apply]
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self e Vfull, hre,
      Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    by_contra hne
    have ha' : a.1 < n * (N + 1) := by nlinarith [a.2, hk]
    have hb' : b.1 < n * (N + 1) := by nlinarith [b.2, hk]
    exact hμ ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ (fun h ↦ hne (Fin.ext (Fin.mk.inj h))) hab
  have hM : Cblock * Vfull =
      Matrix.of fun (r c : Fin (k + 1) × Fin n) ↦ (L c.1.1 * α c.1.1 ^ r.1.1) r.2 c.2 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r1]
    · simp only [Cblock, Vfull, Matrix.of_apply, ↓reduceIte]
      have hαpow : α c1.1 ^ r1.1 =
          Matrix.diagonal fun ℓ : Fin n ↦ μ (n * c1.1 + ℓ.1) ^ (n * r1.1) := by
        simp only [α, Matrix.diagonal_pow]
        ext x y
        by_cases h : x = y <;> simp [h, pow_mul]
      rw [hαpow, Matrix.mul_diagonal]
      change ∑ s : Fin n, (p r2.1).coeff s.1 * μ (n * c1.1 + c2.1) ^ (n * r1.1 + s.1) =
        (p r2.1).eval (μ (n * c1.1 + c2.1)) * μ (n * c1.1 + c2.1) ^ (n * r1.1)
      rw [Polynomial.eval_eq_sum_range' (by rw [hdeg r2.1 r2.2]; exact r2.2),
        ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_add]
      ring
    · intro x _ hx; simp [Cblock, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ r1) h
  have hfact : blockVandermonde θ k = (Cblock * Vfull) * Dinv := by
    rw [hM]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c1]
    · simp only [Dinv, Matrix.of_apply, ↓reduceIte, blockVandermonde_apply]
      rw [conj_pow_eq (L c1.1) (α c1.1) (hLunit c1) r1.1, Matrix.mul_apply]
    · intro x _ hx; simp [Dinv, hx]
    · intro h; exact absurd (Finset.mem_univ c1) h
  rw [hfact]
  exact (hC_unit.mul hV_unit).mul hD_unit

/-- Corollary of `alternant_blockVandermonde_isUnit`: `(θ_j)` satisfies `SatisfiesBlockVandermonde`
up to `N`. -/
theorem alternant_satisfiesBlockVandermonde {n N : ℕ} (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i)
    (hlead : ∀ i < n, (p i).leadingCoeff ≠ 0) (μ : ℕ → ℂ)
    (hμ : ∀ a b : Fin (n * (N + 1)), a ≠ b → μ a.1 ≠ μ b.1) :
    let S := fun i s ↦ (p i).eval (μ s)
    let L := fun j ↦ alternantL n S j
    let α := fun j ↦ Matrix.diagonal fun i : Fin n ↦ μ (n * j + i.1) ^ n
    SatisfiesBlockVandermonde N (fun j ↦ L j * α j * (L j)⁻¹) :=
  fun k _ hk ↦ alternant_blockVandermonde_isUnit p hdeg hlead μ hμ k hk

/-- Proposition `\ref{prop:Vandermonde}` / `\ref{prop:L-R}` (item 2, `lines 558–565`): under
the alternant inner-product factorization `(φ j ℓ, e k i) = p_{nk+i}(μ_{nj+ℓ}) √(w_{nj+ℓ})` with
`deg(p_i) = i`, nonzero leading coefficients, pairwise distinct real nodes `μ`, and positive
weights `w_{nj+ℓ} > 0`, the block Vandermonde matrices `V(θ_0, …, θ_k)` formed from
`θ_j = spectralTheta (e 0) (φ j) α_j` are invertible for all `k ≤ N`. -/
theorem alternant_spectralTheta_blockVandermonde_isUnit {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : Fin (N + 1) → Fin n → V) (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i)
    (hlead : ∀ i < n, (p i).leadingCoeff ≠ 0) (μ : ℕ → ℝ)
    (hμ : ∀ a b : Fin (n * (N + 1)), a ≠ b → μ a.1 ≠ μ b.1)
    (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hinner : ∀ k j : Fin (N + 1), ∀ i ℓ : Fin n,
      ⟪φ j ℓ, e k i⟫_ℂ =
        (p (n * k.1 + i.1)).eval (μ (n * j.1 + ℓ.1) : ℂ) *
          (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ))
    (hwpos : ∀ j : Fin (N + 1), ∀ ℓ : Fin n, 0 < w (n * j.1 + ℓ.1)) :
    let α := fun j : Fin (N + 1) ↦
      Matrix.diagonal fun i : Fin n ↦ ((μ (n * j.1 + i.1) ^ n : ℝ) : ℂ)
    ∀ k ≤ N, IsUnit (blockVandermonde (fun j ↦
      if hj : j ≤ N then
        spectralTheta (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ ⟨j, Nat.lt_succ_of_le hj⟩)
          (α ⟨j, Nat.lt_succ_of_le hj⟩)
      else 0) k) := by
  intro α k hk
  let μC : ℕ → ℂ := fun s ↦ (μ s : ℂ)
  let S : ℕ → ℕ → ℂ := fun i s ↦ (p i).eval (μC s)
  have hμC : ∀ a b : Fin (n * (N + 1)), a ≠ b → μC a.1 ≠ μC b.1 :=
    fun a b hab heq ↦ hμ a b hab (Complex.ofReal_injective heq)
  have hL : ∀ j : Fin (N + 1), IsUnit (alternantL n S j.1) := by
    intro j
    refine alternantL_isUnit_of_poly p hdeg hlead μC j.1 fun a b hab ↦ ?_
    have ha : n * j.1 + a.1 < n * (N + 1) := by nlinarith [j.2, a.2]
    have hb : n * j.1 + b.1 < n * (N + 1) := by nlinarith [j.2, b.2]
    exact hμC ⟨n * j.1 + a.1, ha⟩ ⟨n * j.1 + b.1, hb⟩ fun h ↦
      hab (Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
  have hcongr : blockVandermonde (fun j ↦
        if hj : j ≤ N then
          spectralTheta (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ ⟨j, Nat.lt_succ_of_le hj⟩)
            (α ⟨j, Nat.lt_succ_of_le hj⟩)
        else 0) k =
      blockVandermonde (fun j ↦
        alternantL n S j * (Matrix.diagonal fun i : Fin n ↦ μC (n * j + i.1) ^ n) *
          (alternantL n S j)⁻¹) k := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    have hcN : c1.1 ≤ N := by omega
    simp only [blockVandermonde_apply, hcN, ↓reduceDIte]
    have hθ : spectralTheta (n := n) (e ⟨0, Nat.succ_pos N⟩)
          (φ ⟨c1.1, Nat.lt_succ_of_le hcN⟩) (α ⟨c1.1, Nat.lt_succ_of_le hcN⟩) =
        alternantL n S c1.1 * (Matrix.diagonal fun i : Fin n ↦ μC (n * c1.1 + i.1) ^ n) *
          (alternantL n S c1.1)⁻¹ := by
      have hconj := spectralTheta_eq_alternantL_conj e φ S w hw hinner
        ⟨c1.1, Nat.lt_succ_of_le hcN⟩ (hL ⟨c1.1, Nat.lt_succ_of_le hcN⟩)
        (hwpos ⟨c1.1, Nat.lt_succ_of_le hcN⟩) (fun i ↦ μ (n * c1.1 + i.1) ^ n)
      have hdiag : (Matrix.diagonal fun ℓ : Fin n ↦ ((μ (n * c1.1 + ℓ.1) ^ n : ℝ) : ℂ)) =
          Matrix.diagonal fun ℓ : Fin n ↦ μC (n * c1.1 + ℓ.1) ^ n := by
        ext a b
        by_cases h : a = b <;> simp [μC, h]
      rw [Matrix.nonsing_inv_eq_ringInverse, ← hdiag]
      exact hconj
    rw [hθ]
  rw [hcongr]
  exact alternant_blockVandermonde_isUnit p hdeg hlead μC hμC k hk

/-- Corollary of `alternant_spectralTheta_blockVandermonde_isUnit` (`prop:Vandermonde` /
`prop:L-R` item 2, `lines 558–565`): the spectral parameter family
`θ_j = spectralTheta (e 0) (φ j) α_j` satisfies `SatisfiesBlockVandermonde N`. -/
theorem alternant_spectralTheta_satisfiesBlockVandermonde {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : Fin (N + 1) → Fin n → V) (p : ℕ → Polynomial ℂ)
    (hdeg : ∀ i < n, (p i).natDegree = i)
    (hlead : ∀ i < n, (p i).leadingCoeff ≠ 0) (μ : ℕ → ℝ)
    (hμ : ∀ a b : Fin (n * (N + 1)), a ≠ b → μ a.1 ≠ μ b.1)
    (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hinner : ∀ k j : Fin (N + 1), ∀ i ℓ : Fin n,
      ⟪φ j ℓ, e k i⟫_ℂ =
        (p (n * k.1 + i.1)).eval (μ (n * j.1 + ℓ.1) : ℂ) *
          (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ))
    (hwpos : ∀ j : Fin (N + 1), ∀ ℓ : Fin n, 0 < w (n * j.1 + ℓ.1)) :
    let α := fun j : Fin (N + 1) ↦
      Matrix.diagonal fun i : Fin n ↦ ((μ (n * j.1 + i.1) ^ n : ℝ) : ℂ)
    SatisfiesBlockVandermonde N (fun j ↦
      if hj : j ≤ N then
        spectralTheta (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ ⟨j, Nat.lt_succ_of_le hj⟩)
          (α ⟨j, Nat.lt_succ_of_le hj⟩)
      else 0) :=
  fun k _ hk ↦
    alternant_spectralTheta_blockVandermonde_isUnit e φ p hdeg hlead μ hμ w hw hinner hwpos k hk

/-- Remark (`MVOP_algebrav4.tex:648`): for `n ≥ 2`, when `p_1` has degree `1` and `μ_0 ≠ μ_n`, the
`0`-th block `R_0(j)` is not constant in `j`. -/
theorem alternantR_zero_nonconstant_of_deg_one {n : ℕ} (hn : 2 ≤ n)
    (p : ℕ → Polynomial ℂ) (hdeg : (p 1).natDegree = 1)
    (μ : ℕ → ℂ) (hμ : μ 0 ≠ μ n) :
    alternantR n (fun i s ↦ (p i).eval (μ s)) 0 0 ≠
      alternantR n (fun i s ↦ (p i).eval (μ s)) 0 1 := by
  have hlead : (p 1).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; exact Nat.zero_ne_one hdeg)
  intro heq
  have hentry := congrArg
    (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M ⟨1, by omega⟩ ⟨0, by omega⟩) heq
  simp only [alternantR_apply, mul_zero, zero_add, mul_one, add_zero] at hentry
  have heval_lin : ∀ x : ℂ, (p 1).eval x = (p 1).leadingCoeff * x + (p 1).coeff 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (by omega : (p 1).natDegree < 2),
      Finset.sum_range_succ, Finset.sum_range_one, Polynomial.leadingCoeff, hdeg]
    ring
  rw [heval_lin (μ 0), heval_lin (μ n)] at hentry
  exact hμ (mul_left_cancel₀ hlead (add_right_cancel hentry))

end BlockVandermonde

end Papers.arxiv_2510_25948
