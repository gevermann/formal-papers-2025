module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.SpectralBands

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Floquet Characteristic Polynomial, Discriminant Factorization, and Eigenvalue Simplicity

Section 2.2 and Section 2.3 of Rui Han and Moises Gomez Solis, *On the Ballistic Transport for
limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean axioms:
- Characteristic polynomial identity $\det(z I - \mathfrak{J}_q(\theta)) =
  (\prod_{j=0}^{q-1} a_j)(\Delta_q(z) - 2\cos(2\pi\theta))$ and polynomial factorization of
  $\Delta_q(X) - 2\cos(2\pi\theta)$.
- Simplicity of Floquet eigenvalues $\lambda_{q,0}(\theta) < \dots < \lambda_{q,q-1}(\theta)$
  whenever $\sin(2\pi\theta) \neq 0$, and the discriminant-derivative root-product formula.

## Main declarations

- `det_sub_floquetMatrix_eq_discriminant`: characteristic determinant identity
  $\det(z I - \mathfrak{J}_q(\theta)) = (\prod_{j=0}^{q-1} a_j)(\Delta_q(z) - 2\cos(2\pi\theta))$.
- `floquetDiscriminantPoly_sub_two_cos_eq_prod`, `floquetDiscriminantPoly_eval_floquetEigenvalue`:
  real polynomial factorization of $\Delta_q(X) - 2\cos(2\pi\theta)$ over Floquet eigenvalues.
- `floquetEigenvalue_strictMono`: strict monotonicity $j < k \implies \lambda_{q,j}(\theta) <
  \lambda_{q,k}(\theta)$ away from $\sin(2\pi\theta) = 0$.
- `deriv_floquetDiscriminantPoly_mul_prod`: product identity for $\Delta_q'(\lambda_{q,k}(\theta))$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 2.2: `floquetEigenvalue_strictMono`
  under standard Lean axioms.
- Section 2.3:
  `det_sub_floquetMatrix_eq_discriminant`, `floquetDiscriminantPoly_sub_two_cos_eq_prod`,
  `floquetDiscriminantPoly_eval_floquetEigenvalue`, and `deriv_floquetDiscriminantPoly_mul_prod`
  under standard Lean axioms.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology Complex Polynomial
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Characteristic Polynomial and Discriminant Identity -/

private lemma floquetPhase_add_neg (θ : ℝ) :
    floquetPhase θ + floquetPhase (-θ) = 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) := by
  rw [floquetPhase_def, floquetPhase_def, Complex.ofReal_neg, Complex.cos]
  have h1 : 2 * ↑π * (-↑θ) * Complex.I = -(2 * ↑π * ↑θ * Complex.I) := by ring
  rw [h1]
  ring

private lemma floquetPhase_mul_neg (θ : ℝ) :
    floquetPhase θ * floquetPhase (-θ) = 1 := by
  rw [floquetPhase_def, floquetPhase_def, Complex.ofReal_neg, ← Complex.exp_add]
  have h : 2 * ↑π * ↑θ * Complex.I + 2 * ↑π * (-↑θ) * Complex.I = 0 := by ring
  rw [h, Complex.exp_zero]

private lemma det_of_upperTriangular_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j : Fin n, j < i → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_column M 0, Fin.sum_univ_succ]
    have hzero : ∀ i : Fin n, M i.succ 0 = 0 := fun i ↦ hM i.succ 0 (Fin.succ_pos i)
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hzero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [ih (M.submatrix Fin.succ Fin.succ) fun i j hij ↦
        hM i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij), Fin.prod_univ_succ]
    rfl

private lemma det_of_lowerTriangular_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j : Fin n, i < j → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  rw [← Matrix.det_transpose]
  exact det_of_upperTriangular_fin Mᵀ fun i j hij ↦ hM j i hij

private lemma dirichletPolyP_add_two_of_ne_zero (a b : LInftyReal) (ha : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (N : ℕ) :
    JacobiOperator.dirichletPolyP a b z (N + 2) =
      (z - (b ((N + 1 : ℕ) : ℤ) : ℂ)) * JacobiOperator.dirichletPolyP a b z (N + 1) -
        (a (N : ℤ) : ℂ) ^ 2 * JacobiOperator.dirichletPolyP a b z N := by
  have hstep := congrFun (congrFun (JacobiOperator.transferProd_succ a b z (N + 1)) 0) 0
  rw [JacobiOperator.transferProd_succ_eq_dirichlet b ha z (N + 1),
    Matrix.mul_apply, Fin.sum_univ_two,
    JacobiOperator.transferProd_succ_eq_dirichlet b ha z N] at hstep
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    JacobiOperator.transferStep_apply_zero_zero,
    JacobiOperator.transferStep_apply_zero_one] at hstep
  have hπN : (∏ k ∈ Finset.range N, (a k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr (ha k)
  have haN : (a (N : ℤ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha (N : ℤ))
  have haN1 : (a ((N + 1 : ℕ) : ℤ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha (N + 1 : ℕ))
  have hπN1 : ∏ k ∈ Finset.range (N + 1), (a k : ℂ) =
      (∏ k ∈ Finset.range N, (a k : ℂ)) * (a (N : ℤ) : ℂ) := Finset.prod_range_succ _ N
  have hπN2 : ∏ k ∈ Finset.range (N + 2), (a k : ℂ) =
      (∏ k ∈ Finset.range (N + 1), (a k : ℂ)) * (a ((N + 1 : ℕ) : ℤ) : ℂ) :=
    Finset.prod_range_succ _ (N + 1)
  rw [show N + 1 + 1 = N + 2 from rfl, hπN2, hπN1] at hstep
  field_simp [hπN, haN, haN1] at hstep
  linear_combination hstep

/-- Characteristic polynomial identity:
$\det(z I - \mathfrak{J}_q(\theta)) = (\prod_{j=0}^{q-1} a_j)(\Delta_q(z) - 2\cos(2\pi\theta))$
for all $q \ge 1$ and $z \in \mathbb{C}$. -/
theorem det_sub_floquetMatrix_eq_discriminant {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (ha : ∀ n : ℤ, a n ≠ 0) (θ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ).det =
      (∏ j ∈ Finset.range q, (a j : ℂ)) *
        (floquetDiscriminant q a b z - 2 * Complex.cos (2 * Real.pi * (θ : ℂ))) := by
  have hprod_ne (m : ℕ) : (∏ j ∈ Finset.range m, (a j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (ha j)
  rcases q with _ | _ | _ | N
  · exact absurd hq (lt_irrefl 0)
  · rw [floquetDiscriminant_eq_dirichlet hq a b ha z, Matrix.det_fin_one]
    simp only [Finset.prod_range_one, Nat.cast_zero, Nat.sub_self,
      JacobiOperator.dirichletPolyP_one, JacobiOperator.dirichletPolyQ_zero, mul_zero, sub_zero,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
      floquetMatrix_apply, Fin.val_zero, zero_add, Nat.mod_self, ↓reduceIte]
    have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha 0)
    rw [mul_sub, mul_div_cancel₀ _ ha0, ← floquetPhase_add_neg θ]
    ring
  · rw [floquetDiscriminant_eq_dirichlet hq a b ha z, mul_sub,
      mul_div_cancel₀ _ (hprod_ne 2), ← floquetPhase_add_neg θ]
    have hP2 := dirichletPolyP_add_two_of_ne_zero a b ha z 0
    simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, JacobiOperator.dirichletPolyP_one,
      JacobiOperator.dirichletPolyP_zero, mul_one] at hP2
    have hπ2 : ∏ j ∈ Finset.range 2, (a j : ℂ) = (a 0 : ℂ) * (a 1 : ℂ) := by
      rw [Finset.prod_range_succ, Finset.prod_range_one, Nat.cast_zero, Nat.cast_one]
    rw [hπ2, hP2, show 2 - 1 = 1 from rfl, JacobiOperator.dirichletPolyQ_one, Matrix.det_fin_two]
    simp only [Nat.cast_one, mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_zero, zero_sub,
      floquetMatrix_apply, Fin.val_zero, Fin.val_one, Nat.zero_add,
      show (1 : ℕ) % 2 = 1 from rfl, show 1 + 1 = 2 from rfl, Nat.mod_self,
      show (1 : ℕ) ≠ 2 by decide, Nat.cast_zero]
    have hmul := floquetPhase_mul_neg θ
    linear_combination -(a 1 : ℂ) ^ 2 * hmul
  · let M : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ := z • 1 - floquetMatrix (N + 3) a b θ
    change M.det = _
    have hM_entry (i j : Fin (N + 3)) :
        M i j =
          (if i = j then z - (b (i.1 : ℤ) : ℂ) else 0) -
          (if (i.1 + 1) % (N + 3) = j.1 then
            (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = N + 3 then floquetPhase θ else 1)
          else 0) -
          (if (j.1 + 1) % (N + 3) = i.1 then
            (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = N + 3 then floquetPhase (-θ) else 1)
          else 0) := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, floquetMatrix_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> ring
    let j1 : Fin (N + 2) := Fin.last (N + 1)
    have hj1_ne : j1 ≠ 0 := Fin.ext_iff.not.mpr (by simp [j1])
    have hlast_zero : ∀ j : Fin (N + 2), j ≠ 0 → j ≠ j1 → M (Fin.last (N + 2)) j.castSucc = 0 := by
      intro j hj0 hj1
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      have hj_lt : j.1 < N + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hj1 (Fin.ext h))
      rw [hM_entry]
      have h1 : Fin.last (N + 2) ≠ j.castSucc := Fin.ext_iff.not.mpr (by simp; omega)
      simp only [h1, ↓reduceIte, Fin.val_last, Fin.val_castSucc,
        show N + 2 + 1 = N + 3 from rfl, Nat.mod_self,
        Nat.mod_eq_of_lt (show j.1 + 1 < N + 3 by omega)]
      split_ifs <;> first | omega | ring
    have hC2_eq : M.submatrix Fin.castSucc Fin.castSucc =
        z • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) -
          JacobiOperator.dirichletMatrix a b 0 (N + 2) := by
      ext i j
      have hi : i.1 < N + 2 := i.2
      have hj : j.1 < N + 2 := j.2
      rw [Matrix.submatrix_apply, hM_entry]
      simp only [Fin.ext_iff, Fin.val_castSucc, Nat.mod_eq_of_lt (show i.1 + 1 < N + 3 by omega),
        Nat.mod_eq_of_lt (show j.1 + 1 < N + 3 by omega),
        show i.1 + 1 ≠ N + 3 by omega, show j.1 + 1 ≠ N + 3 by omega, ↓reduceIte, mul_one,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero,
        JacobiOperator.dirichletMatrix_apply, Nat.cast_zero, zero_add]
      split_ifs <;> first | omega | ring
    let C0 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ := M.submatrix Fin.castSucc Fin.succ
    let C1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ := M.submatrix Fin.castSucc j1.castSucc.succAbove
    have hcol_zero : ∀ i : Fin (N + 2), i ≠ 0 → i ≠ Fin.last (N + 1) →
        M i.castSucc (Fin.last (N + 2)) = 0 := by
      intro i hi0 hil
      have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      have hi_lt : i.1 < N + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hil (Fin.ext h))
      rw [hM_entry]
      have h1 : i.castSucc ≠ Fin.last (N + 2) := Fin.ext_iff.not.mpr (by simp; omega)
      simp only [h1, ↓reduceIte, Fin.val_castSucc, Fin.val_last,
        show N + 2 + 1 = N + 3 from rfl, Nat.mod_self,
        Nat.mod_eq_of_lt (show i.1 + 1 < N + 3 by omega)]
      split_ifs <;> first | omega | ring
    have hM_0_last : M 0 (Fin.last (N + 2)) = -(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase (-θ) := by
      rw [hM_entry]
      have h1 : (0 : Fin (N + 3)) ≠ Fin.last (N + 2) := Fin.ext_iff.not.mpr (by simp)
      simp only [h1, ↓reduceIte, Fin.val_zero, Fin.val_last, zero_add,
        show N + 2 + 1 = N + 3 from rfl, Nat.mod_self,
        Nat.mod_eq_of_lt (show 1 < N + 3 by omega)]
      split_ifs <;> first | omega | ring
    have hM_prev_last : M (Fin.last (N + 1)).castSucc (Fin.last (N + 2)) =
        -(a ((N + 1 : ℕ) : ℤ) : ℂ) := by
      rw [hM_entry]
      have h1 : (Fin.last (N + 1)).castSucc ≠ Fin.last (N + 2) :=
        Fin.ext_iff.not.mpr (by simp)
      simp only [h1, ↓reduceIte, Fin.val_castSucc, Fin.val_last,
        show N + 2 + 1 = N + 3 from rfl, Nat.mod_self,
        Nat.mod_eq_of_lt (show N + 1 + 1 < N + 3 by omega)]
      split_ifs <;> first | contradiction | omega | ring
    have hC0_det : C0.det =
        (-1 : ℂ) ^ (N + 1) * (-(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase (-θ)) *
          JacobiOperator.dirichletPolyQ a b z (N + 2) +
        (-(a ((N + 1 : ℕ) : ℤ) : ℂ)) * (-1 : ℂ) ^ (N + 1) *
          ∏ k ∈ Finset.range (N + 1), (a k : ℂ) := by
      rw [Matrix.det_succ_column C0 (Fin.last (N + 1)), Fin.sum_univ_castSucc]
      rw [Finset.sum_eq_single 0]
      · have hC0_0 : C0 0 (Fin.last (N + 1)) =
            -(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase (-θ) := by
          simpa [C0, Fin.succ_last] using hM_0_last
        have hC0_l : C0 (Fin.last (N + 1)) (Fin.last (N + 1)) = -(a ((N + 1 : ℕ) : ℤ) : ℂ) := by
          simpa [C0, Fin.succ_last] using hM_prev_last
        have hQ : (C0.submatrix (0 : Fin (N + 2)).succAbove (Fin.last (N + 1)).succAbove).det =
            JacobiOperator.dirichletPolyQ a b z (N + 2) := by
          rw [JacobiOperator.dirichletPolyQ_succ]
          congr 1
          ext r c
          have hr : r.1 < N + 1 := r.2
          have hc : c.1 < N + 1 := c.2
          simp only [C0, Fin.succAbove_zero, Fin.succAbove_last, Matrix.submatrix_apply,
            hM_entry, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
            Nat.mod_eq_of_lt (show r.1 + 1 + 1 < N + 3 by omega),
            Nat.mod_eq_of_lt (show c.1 + 1 + 1 < N + 3 by omega),
            show r.1 + 1 + 1 ≠ N + 3 by omega, show c.1 + 1 + 1 ≠ N + 3 by omega,
            ↓reduceIte, mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, mul_ite, mul_zero, JacobiOperator.dirichletMatrix_apply]
          have hb_idx : (((r.1 + 1 : ℕ) : ℤ)) = (1 : ℤ) + (r.1 : ℤ) := by push_cast; ring
          have ha_idx2 : (((c.1 + 1 : ℕ) : ℤ)) = (1 : ℤ) + (c.1 : ℤ) := by push_cast; ring
          rw [hb_idx, ha_idx2]
          split_ifs <;> first | omega | ring
        have hL0 : (C0.submatrix (Fin.last (N + 1)).succAbove (Fin.last (N + 1)).succAbove).det =
            (-1 : ℂ) ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), (a k : ℂ) := by
          rw [det_of_lowerTriangular_fin]
          · have hdiag : ∀ r : Fin (N + 1),
                (C0.submatrix (Fin.last (N + 1)).succAbove (Fin.last (N + 1)).succAbove) r r =
                  -(a (r.1 : ℤ) : ℂ) := by
              intro r
              have hr : r.1 < N + 1 := r.2
              simp only [C0, Fin.succAbove_last, Matrix.submatrix_apply, hM_entry, Fin.ext_iff,
                Fin.val_castSucc, Fin.val_succ,
                Nat.mod_eq_of_lt (show r.1 + 1 < N + 3 by omega),
                Nat.mod_eq_of_lt (show r.1 + 1 + 1 < N + 3 by omega),
                show r.1 + 1 ≠ N + 3 by omega, ↓reduceIte, mul_one]
              split_ifs <;> first | omega | ring
            simp_rw [hdiag, ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (a (k : ℤ) : ℂ)) (N + 1)]
            rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
          · intro r c hrc
            have hr : r.1 < c.1 := hrc
            have hc : c.1 < N + 1 := c.2
            simp only [C0, Fin.succAbove_last, Matrix.submatrix_apply, hM_entry, Fin.ext_iff,
              Fin.val_castSucc, Fin.val_succ,
              Nat.mod_eq_of_lt (show r.1 + 1 < N + 3 by omega),
              Nat.mod_eq_of_lt (show c.1 + 1 + 1 < N + 3 by omega)]
            split_ifs <;> first | omega | ring
        simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.castSucc_zero,
          hC0_0, hC0_l, hQ, hL0, Even.neg_one_pow ⟨N + 1, rfl⟩, one_mul]
        ring
      · intro i _ hi0
        have h0 : C0 i.castSucc (Fin.last (N + 1)) = 0 := by
          simpa [C0, Fin.succ_last] using hcol_zero i.castSucc
            (fun h ↦ hi0 (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last i)
        simp [h0]
      · exact fun h ↦ absurd (Finset.mem_univ 0) h
    have hj1_last : j1.castSucc.succAbove (Fin.last (N + 1)) = Fin.last (N + 2) := by
      ext; simp [j1, Fin.succAbove]
    have hC1_det : C1.det =
        (-1 : ℂ) ^ (N + 1) * (-(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase (-θ)) *
          ((-1 : ℂ) ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), (a k : ℂ)) +
        (-(a ((N + 1 : ℕ) : ℤ) : ℂ)) * JacobiOperator.dirichletPolyP a b z (N + 1) := by
      rw [Matrix.det_succ_column C1 (Fin.last (N + 1)), Fin.sum_univ_castSucc]
      rw [Finset.sum_eq_single 0]
      · have hC1_0 : C1 0 (Fin.last (N + 1)) =
            -(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase (-θ) := by
          simpa [C1, hj1_last] using hM_0_last
        have hC1_l : C1 (Fin.last (N + 1)) (Fin.last (N + 1)) = -(a ((N + 1 : ℕ) : ℤ) : ℂ) := by
          simpa [C1, hj1_last] using hM_prev_last
        have hL1 : (C1.submatrix (0 : Fin (N + 2)).succAbove (Fin.last (N + 1)).succAbove).det =
            (-1 : ℂ) ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), (a k : ℂ) := by
          rw [det_of_upperTriangular_fin]
          · have hdiag : ∀ r : Fin (N + 1),
                (C1.submatrix (0 : Fin (N + 2)).succAbove (Fin.last (N + 1)).succAbove) r r =
                  -(a (r.1 : ℤ) : ℂ) := by
              intro r
              have hr : r.1 < N + 1 := r.2
              have hcol_r : j1.castSucc.succAbove r.castSucc = r.castSucc.castSucc := by
                ext; simp [j1, Fin.succAbove]
              simp only [C1, Fin.succAbove_zero, Fin.succAbove_last, Matrix.submatrix_apply,
                hcol_r, hM_entry, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
                Nat.mod_eq_of_lt (show r.1 + 1 + 1 < N + 3 by omega),
                Nat.mod_eq_of_lt (show r.1 + 1 < N + 3 by omega),
                show r.1 + 1 ≠ N + 3 by omega, ↓reduceIte, mul_one]
              split_ifs <;> first | omega | ring
            simp_rw [hdiag, ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (a (k : ℤ) : ℂ)) (N + 1)]
            rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
          · intro r c hcr
            have hlt : c.1 < r.1 := hcr
            have hr : r.1 < N + 1 := r.2
            have hcol_c : j1.castSucc.succAbove c.castSucc = c.castSucc.castSucc := by
              ext; simp [j1, Fin.succAbove]
            simp only [C1, Fin.succAbove_zero, Fin.succAbove_last, Matrix.submatrix_apply,
              hcol_c, hM_entry, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
              Nat.mod_eq_of_lt (show r.1 + 1 + 1 < N + 3 by omega),
              Nat.mod_eq_of_lt (show c.1 + 1 < N + 3 by omega)]
            split_ifs <;> first | omega | ring
        have hP : (C1.submatrix (Fin.last (N + 1)).succAbove (Fin.last (N + 1)).succAbove).det =
            JacobiOperator.dirichletPolyP a b z (N + 1) := by
          rw [JacobiOperator.dirichletPolyP_def]
          congr 1
          ext r c
          have hr : r.1 < N + 1 := r.2
          have hc : c.1 < N + 1 := c.2
          have hcol_c : j1.castSucc.succAbove c.castSucc = c.castSucc.castSucc := by
            ext; simp [j1, Fin.succAbove]
          simp only [C1, Fin.succAbove_last, Matrix.submatrix_apply, hcol_c, hM_entry,
            Fin.ext_iff, Fin.val_castSucc,
            Nat.mod_eq_of_lt (show r.1 + 1 < N + 3 by omega),
            Nat.mod_eq_of_lt (show c.1 + 1 < N + 3 by omega),
            show r.1 + 1 ≠ N + 3 by omega, show c.1 + 1 ≠ N + 3 by omega,
            ↓reduceIte, mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, mul_ite, mul_zero, JacobiOperator.dirichletMatrix_apply, Nat.cast_zero,
            zero_add]
          split_ifs <;> first | omega | ring
        simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.castSucc_zero,
          hC1_0, hC1_l, hL1, hP, Even.neg_one_pow ⟨N + 1, rfl⟩, one_mul]
      · intro i _ hi0
        have h0 : C1 i.castSucc (Fin.last (N + 1)) = 0 := by
          simpa [C1, hj1_last] using hcol_zero i.castSucc
            (fun h ↦ hi0 (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last i)
        simp [h0]
      · exact fun h ↦ absurd (Finset.mem_univ 0) h
    have hM_l0 : M (Fin.last (N + 2)) 0 = -(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase θ := by
      rw [hM_entry]
      have h1 : Fin.last (N + 2) ≠ (0 : Fin (N + 3)) := Fin.ext_iff.not.mpr (by simp)
      simp only [h1, ↓reduceIte, Fin.val_last, Fin.val_zero, zero_add,
        show N + 2 + 1 = N + 3 from rfl, Nat.mod_self,
        Nat.mod_eq_of_lt (show 1 < N + 3 by omega)]
      split_ifs <;> first | omega | ring
    have hM_l1 : M (Fin.last (N + 2)) j1.castSucc = -(a ((N + 1 : ℕ) : ℤ) : ℂ) := by
      rw [hM_entry]
      have h1 : Fin.last (N + 2) ≠ j1.castSucc := Fin.ext_iff.not.mpr (by simp [j1])
      simp only [j1, h1, ↓reduceIte, Fin.val_last, Fin.val_castSucc,
        show N + 2 + 1 = N + 3 from rfl, Nat.mod_self,
        Nat.mod_eq_of_lt (show N + 1 + 1 < N + 3 by omega)]
      split_ifs <;> first | contradiction | omega | ring
    have hM_l2 : M (Fin.last (N + 2)) (Fin.last (N + 2)) = z - (b ((N + 2 : ℕ) : ℤ) : ℂ) := by
      rw [hM_entry]; simp
    rw [Matrix.det_succ_row M (Fin.last (N + 2)), Fin.sum_univ_castSucc]
    simp only [Fin.succAbove_last]
    have hsum2 : (∑ j : Fin (N + 2),
        (-1 : ℂ) ^ ((Fin.last (N + 2) : ℕ) + (j.castSucc : ℕ)) *
          M (Fin.last (N + 2)) j.castSucc *
          (M.submatrix Fin.castSucc j.castSucc.succAbove).det) =
        (-1 : ℂ) ^ (N + 2) * M (Fin.last (N + 2)) 0 * C0.det +
        (-1 : ℂ) ^ ((N + 2) + (N + 1)) * M (Fin.last (N + 2)) j1.castSucc * C1.det := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, j1} : Finset (Fin (N + 2)))),
        Finset.sum_pair hj1_ne.symm]
      · simp [C0, C1, j1, Fin.succAbove_zero]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hlast_zero j hj.1 hj.2]; simp
    rw [hsum2]
    have hpow_odd : (-1 : ℂ) ^ ((N + 2) + (N + 1)) = -1 := Odd.neg_one_pow ⟨N + 1, by ring⟩
    simp only [hC2_eq, ← JacobiOperator.dirichletPolyP_def,
      Fin.val_last, Even.neg_one_pow ⟨N + 2, rfl⟩, hpow_odd,
      one_mul, hM_l0, hM_l1, hM_l2, hC0_det, hC1_det]
    have hpow1 : (-1 : ℂ) ^ (N + 2) * (-1 : ℂ) ^ (N + 1) = -1 := by
      rw [← pow_add]; exact Odd.neg_one_pow ⟨N + 1, by ring⟩
    have hpow2 : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨N + 1, by ring⟩
    have hP3 := dirichletPolyP_add_two_of_ne_zero a b ha z (N + 1)
    rw [show N + 1 + 2 = N + 3 from rfl, show N + 1 + 1 = N + 2 from rfl] at hP3
    have hπ3 : ∏ j ∈ Finset.range (N + 3), (a j : ℂ) =
        (∏ k ∈ Finset.range (N + 1), (a k : ℂ)) * (a ((N + 1 : ℕ) : ℤ) : ℂ) *
          (a ((N + 2 : ℕ) : ℤ) : ℂ) := by
      rw [show N + 3 = (N + 1) + 1 + 1 from rfl, Finset.prod_range_succ, Finset.prod_range_succ]
    rw [floquetDiscriminant_eq_dirichlet hq a b ha z, mul_sub,
      mul_div_cancel₀ _ (hprod_ne (N + 3)), show N + 3 - 1 = N + 2 from rfl,
      ← floquetPhase_add_neg θ, hπ3]
    have hmul := floquetPhase_mul_neg θ
    calc (-1 : ℂ) ^ (N + 2) * (-(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase θ) *
            ((-1 : ℂ) ^ (N + 1) * (-(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase (-θ)) *
                JacobiOperator.dirichletPolyQ a b z (N + 2) +
              -(a ((N + 1 : ℕ) : ℤ) : ℂ) * (-1 : ℂ) ^ (N + 1) *
                ∏ k ∈ Finset.range (N + 1), (a k : ℂ)) +
          -1 * -(a ((N + 1 : ℕ) : ℤ) : ℂ) *
            ((-1 : ℂ) ^ (N + 1) * (-(a ((N + 2 : ℕ) : ℤ) : ℂ) * floquetPhase (-θ)) *
                ((-1 : ℂ) ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), (a k : ℂ)) +
              -(a ((N + 1 : ℕ) : ℤ) : ℂ) * JacobiOperator.dirichletPolyP a b z (N + 1)) +
          (z - (b ((N + 2 : ℕ) : ℤ) : ℂ)) * JacobiOperator.dirichletPolyP a b z (N + 2)
        = ((-1 : ℂ) ^ (N + 2) * (-1 : ℂ) ^ (N + 1)) * (a ((N + 2 : ℕ) : ℤ) : ℂ) ^ 2 *
            (floquetPhase θ * floquetPhase (-θ)) * JacobiOperator.dirichletPolyQ a b z (N + 2) +
          ((-1 : ℂ) ^ (N + 2) * (-1 : ℂ) ^ (N + 1)) *
            ((∏ k ∈ Finset.range (N + 1), (a k : ℂ)) * (a ((N + 1 : ℕ) : ℤ) : ℂ) *
              (a ((N + 2 : ℕ) : ℤ) : ℂ)) * floquetPhase θ -
          ((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1)) *
            ((∏ k ∈ Finset.range (N + 1), (a k : ℂ)) * (a ((N + 1 : ℕ) : ℤ) : ℂ) *
              (a ((N + 2 : ℕ) : ℤ) : ℂ)) * floquetPhase (-θ) +
          ((z - (b ((N + 2 : ℕ) : ℤ) : ℂ)) * JacobiOperator.dirichletPolyP a b z (N + 2) -
            (a ((N + 1 : ℕ) : ℤ) : ℂ) ^ 2 * JacobiOperator.dirichletPolyP a b z (N + 1)) := by
          ring
      _ = _ := by rw [hpow1, hpow2, hmul, ← hP3]; ring

/-- Real polynomial factorization:
$(\prod_{j=0}^{q-1} a_j) (\Delta_q(X) - 2\cos(2\pi\theta)) =
\prod_{k=0}^{q-1} (X - \lambda_{q,k}(\theta))$. -/
theorem floquetDiscriminantPoly_sub_two_cos_eq_prod {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) (θ : ℝ) :
    Polynomial.C (∏ j ∈ Finset.range q, a j) *
        (floquetDiscriminantPoly q a b - Polynomial.C (2 * Real.cos (2 * Real.pi * θ))) =
      ∏ k : Fin q, (Polynomial.X - Polynomial.C (floquetEigenvalue q a b θ k)) := by
  apply Polynomial.funext
  intro x
  have ha_ne : ∀ n : ℤ, a n ≠ 0 := fun n ↦ (ha n).ne'
  have hH := isHermitian_floquetMatrix q a b θ
  let e : Fin q ≃ Fin q :=
    (Fin.castOrderIso (Fintype.card_fin q).symm).toEquiv.trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))))
  have heig_e (k : Fin q) : hH.eigenvalues (e k) = floquetEigenvalue q a b θ k := by
    simp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply,
      floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
    exact hH.eigenvalues_apply_equivOfCardEq ((Fin.cast (Fintype.card_fin q).symm k).rev)
  have hchar : ((x : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ).det =
      ∏ k : Fin q, ((x : ℂ) - (floquetEigenvalue q a b θ k : ℂ)) := by
    have h1 := Matrix.eval_charpoly (floquetMatrix q a b θ) (x : ℂ)
    have hsc : Matrix.scalar (Fin q) (x : ℂ) = (x : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [← hsc, ← h1, hH.charpoly_eq, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [heig_e k]
  have hdet := det_sub_floquetMatrix_eq_discriminant hq a b ha_ne θ (x : ℂ)
  rw [hchar] at hdet
  have hre := congrArg Complex.re hdet
  have hprod_cast : (∏ j ∈ Finset.range q, (a j : ℂ)) = ((∏ j ∈ Finset.range q, a j : ℝ) : ℂ) := by
    push_cast; rfl
  have hcos_cast : 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) =
      ((2 * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
    have harg : 2 * Real.pi * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_cos]; push_cast; rfl
  have hrhs_cast : (∏ k : Fin q, ((x : ℂ) - (floquetEigenvalue q a b θ k : ℂ))) =
      ((∏ k : Fin q, (x - floquetEigenvalue q a b θ k) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hrhs_cast, hprod_cast, hcos_cast, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.sub_re, Complex.ofReal_re, ← floquetDiscriminantPoly_eval hq a b ha_ne x] at hre
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_X]
  exact hre.symm

/-- Each Floquet eigenvalue $\lambda_{q,k}(\theta)$ solves $\Delta_q(\lambda_{q,k}(\theta)) =
2\cos(2\pi\theta)$. -/
lemma floquetDiscriminantPoly_eval_floquetEigenvalue {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) (θ : ℝ) (k : Fin q) :
    (floquetDiscriminantPoly q a b).eval (floquetEigenvalue q a b θ k) =
      2 * Real.cos (2 * Real.pi * θ) := by
  have heq := congrArg (Polynomial.eval (floquetEigenvalue q a b θ k))
    (floquetDiscriminantPoly_sub_two_cos_eq_prod (b := b) hq ha θ)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_X] at heq
  have hrhs : (∏ m : Fin q, (floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  rw [hrhs] at heq
  have hprod_pos : 0 < ∏ j ∈ Finset.range q, a j :=
    Finset.prod_pos fun j _ ↦ ha j
  rcases mul_eq_zero.mp heq with h0 | hsub
  · exact absurd h0 hprod_pos.ne'
  · exact sub_eq_zero.mp hsub

/-! ### Simplicity of Floquet Eigenvalues Away from $\{0, 1/2\} \bmod 1$ -/

private lemma transferProd_im_eq_zero (a b : ℤ → ℝ) (μ : ℝ) (N : ℕ) (i j : Fin 2) :
    (JacobiOperator.transferProd a b (μ : ℂ) N i j).im = 0 := by
  induction N generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [JacobiOperator.transferProd_zero]
  | succ N ih =>
    rw [JacobiOperator.transferProd_succ, Matrix.mul_apply, Fin.sum_univ_two]
    have hstep (r s : Fin 2) : (JacobiOperator.transferStep a b (μ : ℂ) N r s).im = 0 := by
      fin_cases r <;> fin_cases s <;>
        simp [div_eq_mul_inv, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    simp [Complex.add_im, Complex.mul_im, hstep, ih]

/-- Away from $\sin(2\pi\theta) = 0$, the Floquet eigenvalues $\lambda_{q,k}(\theta)$ are strictly
increasing. -/
theorem floquetEigenvalue_strictMono {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) :
    StrictMono (floquetEigenvalue q a b θ) := by
  intro j k hjk
  refine lt_of_le_of_ne (floquetEigenvalue_mono q a b θ hjk.le) fun heq ↦ ?_
  set μ : ℝ := floquetEigenvalue q a b θ j
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  let a_per : ℤ → ℝ := fun n ↦ a (n % (q : ℤ))
  let b_per : ℤ → ℝ := fun n ↦ b (n % (q : ℤ))
  have ha_per_ne : ∀ n : ℤ, a_per n ≠ 0 := fun n ↦ (ha _).ne'
  let uOf : EuclideanSpace ℂ (Fin q) → ℤ → ℂ := fun v n ↦
    floquetPhase (((n / (q : ℤ) : ℤ) : ℝ) * θ) *
      v.ofLp ⟨(n % (q : ℤ)).toNat, by
        have h0 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqZ.ne'
        have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hqZ
        omega⟩
  have hmod_add (x : ℤ) : (x + (q : ℤ)) % (q : ℤ) = x % (q : ℤ) := by
    simp
  have hu_quasi (v : EuclideanSpace ℂ (Fin q)) (n : ℤ) :
      uOf v (n + (q : ℤ)) = floquetPhase θ * uOf v n := by
    have hdiv : (n + (q : ℤ)) / (q : ℤ) = n / (q : ℤ) + 1 := by
      simpa using Int.add_mul_ediv_right n 1 hqZ.ne'
    have hmod : (n + (q : ℤ)) % (q : ℤ) = n % (q : ℤ) := hmod_add n
    simp only [uOf, hdiv, hmod, Int.cast_add, Int.cast_one]
    have hph : floquetPhase ((((n / (q : ℤ) : ℤ) : ℝ) + 1) * θ) =
        floquetPhase θ * floquetPhase (((n / (q : ℤ) : ℤ) : ℝ) * θ) := by
      simp only [floquetPhase_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
      rw [← Complex.exp_add]; congr 1; ring
    rw [hph, mul_assoc]
  have hu_fin (v : EuclideanSpace ℂ (Fin q)) (m : Fin q) : uOf v (m.1 : ℤ) = v.ofLp m := by
    have hm_lt : (m.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr m.2
    have hdiv : (m.1 : ℤ) / (q : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hm_lt
    have hmod : (m.1 : ℤ) % (q : ℤ) = (m.1 : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) hm_lt
    simp [uOf, hdiv, hmod, floquetPhase_def]
  have hu_add (c₁ c₂ : ℂ) (v₁ v₂ : EuclideanSpace ℂ (Fin q)) (n : ℤ) :
      uOf (c₁ • v₁ + c₂ • v₂) n = c₁ * uOf v₁ n + c₂ * uOf v₂ n := by
    simp only [uOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hbase (v : EuclideanSpace ℂ (Fin q))
      (hv : Matrix.toEuclideanLin (floquetMatrix q a b θ) v = (μ : ℂ) • v) (m : Fin q) :
      JacobiOperator.formalDiff a_per b_per (uOf v) (m.1 : ℤ) = (μ : ℂ) * uOf v (m.1 : ℤ) := by
    have hm_lt : (m.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr m.2
    have hrow := congrFun (congrArg WithLp.ofLp hv) m
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, floquetMatrix_apply,
      PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib] at hrow
    have h1 : (∑ r : Fin q, (if m = r then (b (m.1 : ℤ) : ℂ) else 0) * v.ofLp r) =
        (b_per (m.1 : ℤ) : ℂ) * uOf v (m.1 : ℤ) := by
      rw [Finset.sum_eq_single m _ (fun h ↦ absurd (Finset.mem_univ m) h)]
      · simp [b_per, Int.emod_eq_of_lt (Nat.cast_nonneg _) hm_lt, hu_fin]
      · intro r _ hr; simp [Ne.symm hr]
    let m_next : Fin q := ⟨(m.1 + 1) % q, Nat.mod_lt _ hq⟩
    have h2 : (∑ r : Fin q,
        (if (m.1 + 1) % q = r.1 then
          (a (m.1 : ℤ) : ℂ) * (if m.1 + 1 = q then floquetPhase θ else 1)
        else 0) * v.ofLp r) =
        (a_per (m.1 : ℤ) : ℂ) * uOf v ((m.1 : ℤ) + 1) := by
      rw [Finset.sum_eq_single m_next]
      · have ha_eq : a_per (m.1 : ℤ) = a (m.1 : ℤ) := by
          simp [a_per, Int.emod_eq_of_lt (Nat.cast_nonneg _) hm_lt]
        rw [ha_eq]
        by_cases hmq : m.1 + 1 = q
        · have hidx : (m.1 : ℤ) + 1 = 0 + (q : ℤ) :=
            by exact_mod_cast (by omega : m.1 + 1 = 0 + q)
          have hm0 : m_next = ⟨0, hq⟩ := by ext; simp [m_next, hmq]
          rw [hidx, hu_quasi v 0, show (0 : ℤ) = ((⟨0, hq⟩ : Fin q).1 : ℤ) from rfl,
            hu_fin v ⟨0, hq⟩, hm0]
          simp [hmq, mul_assoc]
        · have hmlt1 : m.1 + 1 < q := by omega
          have hidx : (m.1 : ℤ) + 1 = (m_next.1 : ℤ) := by
            simp [m_next, Nat.mod_eq_of_lt hmlt1]
          rw [hidx, hu_fin v m_next]
          simp [m_next, hmq]
      · intro r _ hr
        have hne : (m.1 + 1) % q ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
        simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    let m_prev : Fin q := ⟨(m.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
    have hprev_iff (r : Fin q) : (r.1 + 1) % q = m.1 ↔ r = m_prev := by
      constructor
      · intro h; ext; simp only [m_prev]
        have hr_lt : r.1 < q := r.2
        have hmod1 : (r.1 + 1 + (q - 1)) % q = (m.1 + (q - 1)) % q := by
          rw [Nat.add_mod (r.1 + 1), h, Nat.add_mod_mod]
        rwa [show r.1 + 1 + (q - 1) = r.1 + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hr_lt] at hmod1
      · intro h; subst h; simp only [m_prev]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show m.1 + (q - 1) + 1 = m.1 + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt m.2]
    have h3 : (∑ r : Fin q,
        (if (r.1 + 1) % q = m.1 then
          (a (r.1 : ℤ) : ℂ) * (if r.1 + 1 = q then floquetPhase (-θ) else 1)
        else 0) * v.ofLp r) =
        (a_per ((m.1 : ℤ) - 1) : ℂ) * uOf v ((m.1 : ℤ) - 1) := by
      simp_rw [hprev_iff]
      rw [Finset.sum_eq_single m_prev _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · by_cases hmq : m_prev.1 + 1 = q
        · have hm0 : m.1 = 0 := by
            have h := (hprev_iff m_prev).2 rfl
            rw [hmq, Nat.mod_self] at h; exact h.symm
          have hidx : (m.1 : ℤ) - 1 + (q : ℤ) = (m_prev.1 : ℤ) := by
            have hmp : (m_prev.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hmq
            simp only [hm0, Nat.cast_zero]; linarith
          have ha_eq : a_per ((m.1 : ℤ) - 1) = a (m_prev.1 : ℤ) := by
            dsimp only [a_per]
            rw [← hmod_add ((m.1 : ℤ) - 1), hidx,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr m_prev.2)]
          have hu_m1 : uOf v ((m.1 : ℤ) - 1) = floquetPhase (-θ) * v.ofLp m_prev := by
            have hq_rel := hu_quasi v ((m.1 : ℤ) - 1)
            rw [hidx, hu_fin v m_prev] at hq_rel
            calc uOf v ((m.1 : ℤ) - 1)
                = (floquetPhase θ * floquetPhase (-θ)) * uOf v ((m.1 : ℤ) - 1) := by
                  rw [floquetPhase_mul_neg, one_mul]
              _ = floquetPhase (-θ) * (floquetPhase θ * uOf v ((m.1 : ℤ) - 1)) := by ring
              _ = floquetPhase (-θ) * v.ofLp m_prev := by rw [← hq_rel]
          rw [ha_eq, hu_m1]
          simp [hmq, mul_assoc]
        · have hmp_lt : m_prev.1 + 1 < q := by omega
          have hm_eq : m_prev.1 + 1 = m.1 := by
            have h := (hprev_iff m_prev).2 rfl
            rwa [Nat.mod_eq_of_lt hmp_lt] at h
          have hidx : (m.1 : ℤ) - 1 = (m_prev.1 : ℤ) := by
            have : (m_prev.1 : ℤ) + 1 = (m.1 : ℤ) := by exact_mod_cast hm_eq
            linarith
          have ha_eq : a_per (m_prev.1 : ℤ) = a (m_prev.1 : ℤ) := by
            simp [a_per, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr m_prev.2)]
          rw [hidx, ha_eq, hu_fin v m_prev]
          simp [hmq]
      · intro r _ hr; simp [hr]
    rw [JacobiOperator.formalDiff_apply, ← h1, ← h2, ← h3, hu_fin v m]
    linear_combination hrow
  let Φ : EuclideanSpace ℂ (Fin q) → Fin 2 → ℂ := fun v ↦
    ![uOf v 0, (a_per (-1) : ℂ) * uOf v (-1)]
  have hΦ_prod (v : EuclideanSpace ℂ (Fin q))
      (hv : Matrix.toEuclideanLin (floquetMatrix q a b θ) v = (μ : ℂ) • v) :
      ∀ m : ℕ, m ≤ q →
        ![uOf v (m : ℤ), (a_per ((m : ℤ) - 1) : ℂ) * uOf v ((m : ℤ) - 1)] =
          (JacobiOperator.transferProd a_per b_per (μ : ℂ) m).mulVec (Φ v) := by
    intro m hm
    induction m with
    | zero => simp [Φ, JacobiOperator.transferProd_zero]
    | succ m ih =>
      rw [JacobiOperator.transferProd_succ, ← Matrix.mulVec_mulVec, ← ih (Nat.le_of_succ_le hm)]
      have hfd := hbase v hv ⟨m, hm⟩
      rw [JacobiOperator.formalDiff_apply] at hfd
      have ham : (a_per (m : ℤ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha_per_ne (m : ℤ))
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, JacobiOperator.transferStep_apply_zero_zero,
          JacobiOperator.transferStep_apply_zero_one, Matrix.cons_val_one, Nat.cast_add,
          Nat.cast_one]
        field_simp [ham]
        linear_combination hfd
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Nat.cast_add, Nat.cast_one]
  have hΦ_eig (v : EuclideanSpace ℂ (Fin q))
      (hv : Matrix.toEuclideanLin (floquetMatrix q a b θ) v = (μ : ℂ) • v) :
      (JacobiOperator.transferProd a_per b_per (μ : ℂ) q).mulVec (Φ v) =
        floquetPhase θ • Φ v := by
    rw [← hΦ_prod v hv q le_rfl]
    have h0 := hu_quasi v 0
    have hm1 := hu_quasi v (-1)
    have ha_m1 : a_per ((q : ℤ) - 1) = a_per (-1) := by
      dsimp only [a_per]
      rw [show (q : ℤ) - 1 = -1 + (q : ℤ) by ring, hmod_add (-1)]
    rw [zero_add] at h0
    rw [show (-1 : ℤ) + (q : ℤ) = (q : ℤ) - 1 by ring] at hm1
    ext i; fin_cases i
    · simp [Φ, h0]
    · simp [Φ, ha_m1, hm1, mul_left_comm]
  have hΦ_inj (v : EuclideanSpace ℂ (Fin q))
      (hv : Matrix.toEuclideanLin (floquetMatrix q a b θ) v = (μ : ℂ) • v)
      (h0 : Φ v = 0) : v = 0 := by
    ext m
    rw [PiLp.zero_apply, ← hu_fin v m]
    have hm := congrFun (hΦ_prod v hv m.1 m.2.le) 0
    rw [h0, Matrix.mulVec_zero] at hm
    exact hm
  have hH := isHermitian_floquetMatrix q a b θ
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b_eig := hT.eigenvectorBasis finrank_euclideanSpace
  let r₁ : Fin (Fintype.card (Fin q)) := (Fin.cast (Fintype.card_fin q).symm j).rev
  let r₂ : Fin (Fintype.card (Fin q)) := (Fin.cast (Fintype.card_fin q).symm k).rev
  have hr_ne : r₁ ≠ r₂ := by
    intro hr
    have h1 := Fin.rev_inj.mp hr
    exact hjk.ne ((Fin.cast_injective _) h1)
  let v₁ := b_eig r₁
  let v₂ := b_eig r₂
  have hv₁_eig : Matrix.toEuclideanLin (floquetMatrix q a b θ) v₁ = (μ : ℂ) • v₁ := by
    have h := hT.apply_eigenvectorBasis finrank_euclideanSpace r₁
    have hμ₁ : (hT.eigenvalues finrank_euclideanSpace r₁ : ℝ) = μ := by
      simp [r₁, μ, floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues₀]
    rwa [hμ₁] at h
  have hv₂_eig : Matrix.toEuclideanLin (floquetMatrix q a b θ) v₂ = (μ : ℂ) • v₂ := by
    have h := hT.apply_eigenvectorBasis finrank_euclideanSpace r₂
    have hμ₂ : (hT.eigenvalues finrank_euclideanSpace r₂ : ℝ) = μ := by
      simpa [r₂, floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues₀] using heq.symm
    rwa [hμ₂] at h
  have hlin_zero {c₁ c₂ : ℂ} (hcomb : c₁ • v₁ + c₂ • v₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
    have horth := orthonormal_iff_ite.mp b_eig.orthonormal
    have hi1 := congrArg (fun w ↦ ⟪v₁, w⟫_ℂ) hcomb
    have hi2 := congrArg (fun w ↦ ⟪v₂, w⟫_ℂ) hcomb
    simp only [inner_add_right, inner_smul_right, inner_zero_right, v₁, v₂, horth,
      hr_ne, hr_ne.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hi1 hi2
    exact ⟨hi1, hi2⟩
  have hΦ_lin (c₁ c₂ : ℂ) : Φ (c₁ • v₁ + c₂ • v₂) = c₁ • Φ v₁ + c₂ • Φ v₂ := by
    ext i
    fin_cases i
    · simp [Φ, hu_add]
    · simp [Φ, hu_add]; ring
  have hcomb_eig (c₁ c₂ : ℂ) :
      Matrix.toEuclideanLin (floquetMatrix q a b θ) (c₁ • v₁ + c₂ • v₂) =
        (μ : ℂ) • (c₁ • v₁ + c₂ • v₂) := by
    rw [map_add, map_smul, map_smul, hv₁_eig, hv₂_eig, smul_add, smul_comm c₁, smul_comm c₂]
  set w₁ := Φ v₁
  set w₂ := Φ v₂
  set d : ℂ := w₁ 0 * w₂ 1 - w₂ 0 * w₁ 1
  have hd_ne : d ≠ 0 := by
    intro hd
    by_cases hw10 : w₁ 0 = 0
    · by_cases hw11 : w₁ 1 = 0
      · have hw1_zero : w₁ = 0 := by ext i; fin_cases i <;> assumption
        exact b_eig.orthonormal.ne_zero r₁ (hΦ_inj v₁ hv₁_eig hw1_zero)
      · have hw20 : w₂ 0 = 0 := by
          have : w₂ 0 * w₁ 1 = 0 := by linear_combination -hd + hw10 * w₂ 1
          exact (mul_eq_zero.mp this).resolve_right hw11
        have hΦ0 : Φ (w₂ 1 • v₁ + (-w₁ 1) • v₂) = 0 := by
          rw [hΦ_lin]
          ext i
          fin_cases i
          · simp [w₁, w₂, hw10, hw20]
          · simp [w₁, w₂]; ring
        have hc := hlin_zero (hΦ_inj _ (hcomb_eig _ _) hΦ0)
        exact hw11 (neg_eq_zero.mp hc.2)
    · have hΦ0 : Φ ((-w₂ 0) • v₁ + w₁ 0 • v₂) = 0 := by
        rw [hΦ_lin]
        ext i; fin_cases i
        · simp [w₁, w₂]; ring
        · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply]
          linear_combination hd
      have hc := hlin_zero (hΦ_inj _ (hcomb_eig _ _) hΦ0)
      exact hw10 hc.2
  have he1 : ![1, 0] = d⁻¹ • (w₂ 1 • w₁ - w₁ 1 • w₂) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      rw [show w₂ 1 * w₁ 0 - w₁ 1 * w₂ 0 = d by ring, inv_mul_cancel₀ hd_ne]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  have hM_e1 :
      (JacobiOperator.transferProd a_per b_per (μ : ℂ) q).mulVec ![1, 0] =
        floquetPhase θ • ![1, 0] := by
    rw [he1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hΦ_eig v₁ hv₁_eig, hΦ_eig v₂ hv₂_eig]
    ext i; simp [smul_eq_mul]; ring
  have h00 : JacobiOperator.transferProd a_per b_per (μ : ℂ) q 0 0 = floquetPhase θ := by
    have h := congrFun hM_e1 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have him := congrArg Complex.im h00
  rw [transferProd_im_eq_zero] at him
  have hph_im : (floquetPhase θ).im = Real.sin (2 * Real.pi * θ) := by
    rw [floquetPhase_def,
      show 2 * ↑π * (θ : ℂ) * Complex.I = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re]
    ring
  rw [hph_im] at him
  exact hθ him.symm

/-- Discriminant derivative product formula:
$(\prod_{j=0}^{q-1} a_j) \Delta_q'(\lambda_{q,k}(\theta)) =
\prod_{m \neq k} (\lambda_{q,k}(\theta) - \lambda_{q,m}(\theta))$. -/
theorem deriv_floquetDiscriminantPoly_mul_prod {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) (θ : ℝ) (k : Fin q) :
    (∏ j ∈ Finset.range q, a j) *
        (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k) =
      ∏ m ∈ Finset.univ.erase k,
        (floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m) := by
  have hder := congrArg Polynomial.derivative
    (floquetDiscriminantPoly_sub_two_cos_eq_prod (b := b) hq ha θ)
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_prod_finset] at hder
  have hev := congrArg (Polynomial.evalRingHom (floquetEigenvalue q a b θ k)) hder
  rw [map_mul, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev
  rw [hev, Finset.sum_eq_single k]
  · rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp
  · intro i _ hik
    rw [Polynomial.eval_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) ?_
    simp
  · exact fun h ↦ absurd (Finset.mem_univ k) h

end Papers.arxiv_2509_16787
