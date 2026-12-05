module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmoumene Boulahia, Soheir Belaloui,
   "Reliability of three-state k-out-of-n:G system with non-homogeneous Markov dependent
   components", arXiv:2501.09105 (v1), https://arxiv.org/abs/2501.09105v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09105.Model
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Increasing Three-State $k$-out-of-$n:G$ Systems (Section 2.1)

This module formalizes Section 2.1 of Boulahia and Belaloui (`arXiv:2501.09105v1`), evaluating
the probability generating function $\Psi_{n,j}(t)$ and state distribution $R^j(n)$, $r^j(n)$ of
an increasing three-state $k$-out-of-$n:G$ system ($k_1 \le k_2$) with non-homogeneous Markov
dependent components:

1. **Generating matrices and univariate PGF (`levelIndicator`, `incStepMatrix`, `countPgf`,
   `stdCountPgf`)**: the indicator $\mathcal{I}_j(b)$, the $3 \times 3$ step generating matrix
   $\bm{H}_c^j(t)$ over `Polynomial ℝ`, and the probability generating function
   $\Psi_{n,j}(t) = \sum_{x=0}^n \Pr\{N_{n,j} = x\} t^x$.
2. **Backward conditioning recursion (`backwardCountPgfVec`)**: the suffix PGF vector
   $\bm{\Psi}_{c,j}(t)$ and matrix recursion
   $\bm{\Psi}_{c-1,j}(t) = \bm{H}_c^j(t) \bm{\Psi}_{c,j}(t)$ with terminal condition
   $\bm{\Psi}_{n,j}(t) = \bm{1}$ (Eqs. (4)–(6)).
3. **Closed-form PGF and reliability formulas (Theorem 1 & Proposition 1)**:
   - `stdCountPgf_eq_matrix_prod` / `eval_stdCountPgf_eq_matrix_prod`:
     $\Psi_{n,j}(t) = \bm{\bar{1}} (\prod_{c=0}^{n-1} \bm{H}_c^j(t)) \bm{1}$.
   - `prod_incStepMatrix_eq_sum_powerset` and `stdSystemAboveProb_eq_sum_subset`:
     $R^j(n) = \sum_{S : |S| \ge k_j} \bm{\bar{1}} (\prod_{u=0}^{n-1} \bm{G}_{u,S}^j) \bm{1}$,
     together with $r^2(n) = R^2(n)$, $r^1(n) = R^1(n) - R^2(n)$, and
     $r^0(n) = 1 - R^1(n)$ (Eqs. (8)–(10)).
   - `stdCountPgf_const_eq_pow`: homogeneous Markov chain specialization (Remark 1).

## Main declarations

* `levelIndicator`, `incStepMatrix`, `incStepMatrixEval`, `incStepMatrix_eq_add_smul_X`.
* `countPgf`, `stdCountPgf`, `coeff_countPgf`, `eval_countPgf`, `sum_path_weights_eq_dotProduct`.
* `backwardCountPgfVec`, `backwardCountPgfVec_self`, `backwardCountPgfVec_step`,
  `countPgf_eq_matrix_prod`, `stdCountPgf_eq_matrix_prod`, `eval_stdCountPgf_eq_matrix_prod`.
* `incSubsetMatrix`, `prod_incStepMatrix_eq_sum_powerset`, `systemAboveProb_eq_sum_subset`,
  `stdSystemAboveProb_eq_sum_subset`, `stdSystemStateProb_two_eq_sum_subset`,
  `stdSystemStateProb_one_eq_sum_subset`, `stdSystemStateProb_zero_eq_sum_subset`,
  `stdCountPgf_const_eq_pow`, `eval_stdCountPgf_const_eq_pow`.

## Source correspondence

* `arXiv:2501.09105v1`, Notation (`\mathcal{I}_a(b)`), Section 2.1, Theorem 1,
  Eqs. (4)–(10), Proposition 1, and Remark 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_09105

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Polynomial

/-! ### 1. Indicator Function and Step Generating Matrix `H_c^j(t)` -/

/-- Indicator function `\mathcal{I}_a(b)`: equals `1` if `a ≤ b` and `0` otherwise (Notation). -/
def levelIndicator (a b : ℕ) : ℕ :=
  if a ≤ b then 1 else 0

/-- Definitional unfolding lemma for `levelIndicator`. -/
theorem levelIndicator_def (a b : ℕ) :
    levelIndicator a b = if a ≤ b then 1 else 0 :=
  rfl

theorem levelIndicator_zero_left (b : ℕ) : levelIndicator 0 b = 1 := by
  simp [levelIndicator]

@[simp]
theorem levelIndicator_of_le {a b : ℕ} (h : a ≤ b) : levelIndicator a b = 1 := by
  simp [levelIndicator, h]

@[simp]
theorem levelIndicator_of_gt {a b : ℕ} (h : b < a) : levelIndicator a b = 0 := by
  simp [levelIndicator, not_le.mpr h]

theorem levelIndicator_le_one (a b : ℕ) : levelIndicator a b ≤ 1 := by
  unfold levelIndicator
  split_ifs <;> omega

/-- The `(3 × 3)` step probability generating matrix `\bm{H}_c^j(X)` over `Polynomial ℝ`
(Theorem 1, Eqs. (4)–(6)): entry `(a, b)` is `p_c^{a b} X^{\mathcal{I}_j(b)}`. -/
noncomputable def incStepMatrix (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (j : ℕ) :
    Matrix (Fin 3) (Fin 3) (Polynomial ℝ) :=
  Matrix.of fun a b ↦ Polynomial.C ((P.val a b : ℝ)) * Polynomial.X ^ levelIndicator j b.1

/-- Evaluation of `incStepMatrix P j` at a scalar `t : ℝ`. -/
noncomputable def incStepMatrixEval (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (j : ℕ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (incStepMatrix P j).map (Polynomial.eval t)

@[simp]
theorem incStepMatrix_apply (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (j : ℕ) (a b : Fin 3) :
    incStepMatrix P j a b =
      Polynomial.C ((P.val a b : ℝ)) * Polynomial.X ^ levelIndicator j b.1 :=
  rfl

@[simp]
theorem incStepMatrixEval_apply (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (j : ℕ) (t : ℝ)
    (a b : Fin 3) :
    incStepMatrixEval P j t a b = ((P.val a b : ℝ)) * t ^ levelIndicator j b.1 := by
  simp [incStepMatrixEval, incStepMatrix]

/-- Linear decomposition `\bm{H}_c^j(t) = \bm{H}_c^j(0) + t • (\bm{H}_c^j(1) - \bm{H}_c^j(0))`
(proof of Proposition 1, p. 4). -/
theorem incStepMatrix_eq_add_smul_X (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (j : ℕ) :
    incStepMatrix P j =
      (incStepMatrixEval P j 0).map Polynomial.C +
        (Polynomial.X : Polynomial ℝ) •
          (incStepMatrixEval P j 1 - incStepMatrixEval P j 0).map Polynomial.C := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [incStepMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.sub_apply, incStepMatrixEval_apply, smul_eq_mul]
  have hle : levelIndicator j b.1 ≤ 1 := levelIndicator_le_one j b.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · simp only [h0, pow_zero, mul_one, sub_self, map_zero, mul_zero, add_zero]
  · simp only [h1, pow_one, zero_mul, sub_zero, map_zero, zero_add, mul_comm, one_mul]

/-! ### 2. Univariate PGF `\Psi_{n,j}(t)` and Backward Matrix Recursion -/

/-- Univariate probability generating function `\Psi_{n,j}(t) = \sum_{x=0}^n Pr{N_{n,j} = x} t^x`
in `Polynomial ℝ` (Eq. (3)). -/
noncomputable def countPgf (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) : Polynomial ℝ :=
  ∑ x ∈ Finset.range (n + 1),
    Polynomial.monomial x ((chainLaw μ₀ P).real {ω | aboveStateCount ω n j = x})

/-- Standard univariate PGF `\Psi_{n,j}(t)` under `Pr{X₀ = 0} = 1`. -/
noncomputable def stdCountPgf (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) :
    Polynomial ℝ :=
  countPgf (Measure.dirac 0) P n j

/-- The `x`-th coefficient of `countPgf μ₀ P n j` is `Pr{N_{n,j} = x}` for `x ≤ n` and `0`
otherwise. -/
theorem coeff_countPgf (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j x : ℕ) :
    (countPgf μ₀ P n j).coeff x =
      if x ≤ n then (chainLaw μ₀ P).real {ω | aboveStateCount ω n j = x} else 0 := by
  rw [countPgf, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hx : x ≤ n
  · have hmem : x ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hx)
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact absurd hmem hnot
  · have hnot : x ∉ Finset.range (n + 1) := by
      simp [hx]
    rw [Finset.sum_eq_zero]
    · simp [hx]
    · intro b hb
      have hne : b ≠ x := fun h ↦ hnot (h ▸ hb)
      simp [hne]

/-- Evaluating `countPgf μ₀ P n j` at `t : ℝ` gives `\sum_{x=0}^n Pr{N_{n,j} = x} t^x`
(Eq. (3)). -/
theorem eval_countPgf (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) (t : ℝ) :
    Polynomial.eval t (countPgf μ₀ P n j) =
      ∑ x ∈ Finset.range (n + 1),
        (chainLaw μ₀ P).real {ω | aboveStateCount ω n j = x} * t ^ x := by
  simp [countPgf, Polynomial.eval_finsetSum]

/-- Generic finite-path sum over `Fin (n + 1) → Fin 3` equals the bilinear matrix product
`(v₀ ᵥ* matProd M n) ⬝ᵥ (fun _ ↦ 1)`. -/
theorem sum_path_weights_eq_dotProduct {R : Type*} [CommSemiring R]
    (v₀ : Fin 3 → R) (M : ℕ → Matrix (Fin 3) (Fin 3) R) (n : ℕ) :
    (∑ w : Fin (n + 1) → Fin 3, v₀ (w 0) * ∏ c : Fin n, (M c.1) (w c.castSucc) (w c.succ)) =
      (v₀ ᵥ* matProd M n) ⬝ᵥ (fun _ ↦ 1) := by
  induction n with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm]
    simp [dotProduct, Matrix.vecMul, Matrix.one_apply]
  | succ n ih =>
    let e : ((Fin (n + 1) → Fin 3) × Fin 3) ≃ (Fin (n + 2) → Fin 3) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last (n + 1)))
        left_inv := fun p ↦ by simp
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (v : Fin (n + 1) → Fin 3) (b : Fin 3),
        v₀ (e (v, b) 0) * ∏ c : Fin (n + 1), (M c.1) (e (v, b) c.castSucc) (e (v, b) c.succ) =
          (v₀ (v 0) * ∏ c : Fin n, (M c.1) (v c.castSucc) (v c.succ)) *
            (M n) (v (Fin.last n)) b := by
      intro v b
      rw [Fin.prod_univ_castSucc]
      have h0 : e (v, b) 0 = v 0 := by simp [e, Fin.snoc]
      have hlast : e (v, b) (Fin.last (n + 1)) = b := by simp [e, Fin.snoc]
      have hcastlast : e (v, b) (Fin.last n).castSucc = v (Fin.last n) := by simp [e, Fin.snoc]
      have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
      rw [h0, hsucc, hlast, hcastlast]
      have hprod : ∏ i : Fin n,
          (M i.castSucc.1) (e (v, b) i.castSucc.castSucc) (e (v, b) i.castSucc.succ) =
            ∏ i : Fin n, (M i.1) (v i.castSucc) (v i.succ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : e (v, b) i.castSucc.castSucc = v i.castSucc := by simp [e, Fin.snoc]
        have h2 : e (v, b) i.castSucc.succ = v i.succ := by
          simp [e, Fin.snoc]
          rfl
        rw [h1, h2]
        rfl
      rw [hprod]
      simp only [Fin.val_last]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hgroup : (∑ v : Fin (n + 1) → Fin 3,
          (v₀ (v 0) * ∏ c : Fin n, (M c.1) (v c.castSucc) (v c.succ)) *
            ∑ b : Fin 3, (M n) (v (Fin.last n)) b) =
        ∑ a : Fin 3,
          (∑ v : Fin (n + 1) → Fin 3,
            if v (Fin.last n) = a then
              v₀ (v 0) * ∏ c : Fin n, (M c.1) (v c.castSucc) (v c.succ)
            else 0) * ∑ b : Fin 3, (M n) a b := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp
    have hvec : ∀ a : Fin 3,
        (∑ v : Fin (n + 1) → Fin 3,
          if v (Fin.last n) = a then
            v₀ (v 0) * ∏ c : Fin n, (M c.1) (v c.castSucc) (v c.succ)
          else 0) = (v₀ ᵥ* matProd M n) a := by
      intro a
      clear hgroup hterm e ih
      induction n generalizing a with
      | zero =>
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm]
        simp [Matrix.vecMul, Matrix.one_apply, dotProduct]
      | succ m ihm =>
        let e' : ((Fin (m + 1) → Fin 3) × Fin 3) ≃ (Fin (m + 2) → Fin 3) :=
          { toFun := fun p ↦ Fin.snoc p.1 p.2
            invFun := fun w ↦ (Fin.init w, w (Fin.last (m + 1)))
            left_inv := fun p ↦ by simp
            right_inv := fun w ↦ Fin.snoc_init_self w }
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
        have hterm' : ∀ (u : Fin (m + 1) → Fin 3) (b : Fin 3),
            (if e' (u, b) (Fin.last (m + 1)) = a then
              v₀ (e' (u, b) 0) *
                ∏ c : Fin (m + 1), (M c.1) (e' (u, b) c.castSucc) (e' (u, b) c.succ)
            else 0) =
            if b = a then
              (v₀ (u 0) * ∏ c : Fin m, (M c.1) (u c.castSucc) (u c.succ)) *
                (M m) (u (Fin.last m)) a
            else 0 := by
          intro u b
          have hlast' : e' (u, b) (Fin.last (m + 1)) = b := by simp [e', Fin.snoc]
          rw [hlast']
          split_ifs with hb
          · subst hb
            rw [Fin.prod_univ_castSucc]
            have h0 : e' (u, b) 0 = u 0 := by simp [e', Fin.snoc]
            have hcastlast : e' (u, b) (Fin.last m).castSucc = u (Fin.last m) := by
              simp [e', Fin.snoc]
            have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
            rw [h0, hsucc, hlast', hcastlast]
            have hprod : ∏ i : Fin m,
                (M i.castSucc.1) (e' (u, b) i.castSucc.castSucc) (e' (u, b) i.castSucc.succ) =
                  ∏ i : Fin m, (M i.1) (u i.castSucc) (u i.succ) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              have h1 : e' (u, b) i.castSucc.castSucc = u i.castSucc := by simp [e', Fin.snoc]
              have h2 : e' (u, b) i.castSucc.succ = u i.succ := by
                simp [e', Fin.snoc]
                rfl
              rw [h1, h2]
              rfl
            rw [hprod]
            simp only [Fin.val_last]
            ring
          · rfl
        simp_rw [hterm']
        have hsum_b : ∀ u : Fin (m + 1) → Fin 3,
            (∑ b : Fin 3, if b = a then
              (v₀ (u 0) * ∏ c : Fin m, (M c.1) (u c.castSucc) (u c.succ)) *
                (M m) (u (Fin.last m)) a
            else 0) =
            (v₀ (u 0) * ∏ c : Fin m, (M c.1) (u c.castSucc) (u c.succ)) *
              (M m) (u (Fin.last m)) a := fun u ↦ by simp
        simp_rw [hsum_b]
        have hgroup' : (∑ u : Fin (m + 1) → Fin 3,
              (v₀ (u 0) * ∏ c : Fin m, (M c.1) (u c.castSucc) (u c.succ)) *
                (M m) (u (Fin.last m)) a) =
            ∑ k : Fin 3,
              (∑ u : Fin (m + 1) → Fin 3,
                if u (Fin.last m) = k then
                  v₀ (u 0) * ∏ c : Fin m, (M c.1) (u c.castSucc) (u c.succ)
                else 0) * (M m) k a := by
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp
        rw [hgroup']
        simp_rw [ihm]
        rw [matProd_succ, ← Matrix.vecMul_vecMul]
        rfl
    rw [hgroup]
    simp_rw [hvec]
    rw [matProd_succ, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_one]
    rw [Finset.sum_comm]

/-- Suffix generating polynomial vector
`\bm{\Psi}_{c, j}(X) = (\Psi_{c,j}^0, \Psi_{c,j}^1, \Psi_{c,j}^2)^T`
for components `c + 1, ..., n` conditioned on `X_c = α` (proof of Theorem 1, Eqs. (4)–(6)). -/
noncomputable def backwardCountPgfVec (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (n j c : ℕ) (α : Fin 3) : Polynomial ℝ :=
  ∑ w : Fin (n - c + 1) → Fin 3,
    if w 0 = α then
      (∏ m : Fin (n - c),
        Polynomial.C (((P (c + m.1)).val (w m.castSucc) (w m.succ) : ℝ))) *
          Polynomial.X ^ (∑ m : Fin (n - c), levelIndicator j (w m.succ).1)
    else 0

/-- Terminal boundary condition `\bm{\Psi}_{n,j}(X) = \bm{1}` (proof of Theorem 1, p. 4). -/
@[simp]
theorem backwardCountPgfVec_self (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) :
    backwardCountPgfVec P n j n = fun _ ↦ 1 := by
  funext α
  simp only [backwardCountPgfVec]
  have hprod : ∀ w : Fin (n - n + 1) → Fin 3,
      (∏ m : Fin (n - n),
        Polynomial.C (((P (n + m.1)).val (w m.castSucc) (w m.succ) : ℝ))) = 1 := fun _ ↦
    Finset.prod_eq_one fun m _ ↦ Fin.elim0 (finCongr (Nat.sub_self n) m)
  have hsum : ∀ w : Fin (n - n + 1) → Fin 3,
      (∑ m : Fin (n - n), levelIndicator j (w m.succ).1) = 0 := fun _ ↦
    Finset.sum_eq_zero fun m _ ↦ Fin.elim0 (finCongr (Nat.sub_self n) m)
  simp_rw [hprod, hsum, pow_zero, mul_one]
  have hsub : Subsingleton (Fin (n - n + 1)) :=
    ⟨fun i k ↦ Fin.ext (by have := i.2; have := k.2; omega)⟩
  let e : (Fin (n - n + 1) → Fin 3) ≃ Fin 3 :=
    { toFun := fun w ↦ w 0
      invFun := fun a _ ↦ a
      left_inv := fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim 0 i)
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_bijective e.toFun e.bijective
    (fun w : Fin (n - n + 1) → Fin 3 ↦ if w 0 = α then (1 : Polynomial ℝ) else 0)
    (fun a : Fin 3 ↦ if a = α then (1 : Polynomial ℝ) else 0) (fun _ ↦ rfl)]
  simp

/-- Backward matrix recursion `\bm{\Psi}_{c,j}(X) = \bm{H}_{c+1}^j(X) \bm{\Psi}_{c+1,j}(X)` for
`c < n` (Eqs. (4)–(6)). -/
theorem backwardCountPgfVec_step (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    {n c : ℕ} (hc : c < n) (j : ℕ) :
    backwardCountPgfVec P n j c =
      incStepMatrix (P c) j *ᵥ backwardCountPgfVec P n j (c + 1) := by
  funext α
  have hsub : n - c = (n - (c + 1)) + 1 := by omega
  let m : ℕ := n - (c + 1)
  have hsub' : n - c = m + 1 := hsub
  simp only [backwardCountPgfVec, Matrix.mulVec, dotProduct, incStepMatrix_apply]
  let e : (Fin 3 × (Fin (m + 1) → Fin 3)) ≃ (Fin (n - c + 1) → Fin 3) :=
    { toFun := fun p ↦ (Fin.cons p.1 p.2) ∘ Fin.cast (by omega)
      invFun := fun w ↦ (w 0, fun i : Fin (m + 1) ↦ w ⟨i.1 + 1, by omega⟩)
      left_inv := fun p ↦ by
        ext
        · simp [Fin.cons]
        · simp [Fin.cons]
      right_inv := fun w ↦ by
        ext i
        rcases i with ⟨_ | k, hk⟩
        · simp [Fin.cons]
        · simp [Fin.cons] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have h0_eq : ∀ (a : Fin 3) (u : Fin (m + 1) → Fin 3), e (a, u) 0 = a := by
    intro a u
    simp [e, Fin.cons]
  simp_rw [h0_eq]
  rw [Finset.sum_eq_single α]
  · simp only [↓reduceIte]
    have hsplit_β : ∀ f : (Fin (m + 1) → Fin 3) → Polynomial ℝ,
        (∑ u : Fin (m + 1) → Fin 3, f u) =
          ∑ β : Fin 3, ∑ u : Fin (m + 1) → Fin 3, if u 0 = β then f u else 0 := by
      intro f
      simp_rw [← Finset.sum_filter]
      rw [← Finset.sum_biUnion (s := (Finset.univ : Finset (Fin 3)))
        (t := fun β : Fin 3 ↦ Finset.univ.filter fun u : Fin (m + 1) → Fin 3 ↦ u 0 = β)]
      · congr 1
        ext u
        simp
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
          exact hne (hu₁.symm.trans hu₂)
    rw [hsplit_β]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu0
    · subst hu0
      let idxEquiv : Fin (m + 1) ≃ Fin (n - c) := finCongr hsub'.symm
      rw [← Equiv.prod_comp idxEquiv, ← Equiv.sum_comp idxEquiv]
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hfirst_val : (e (α, u)) (idxEquiv 0).castSucc = α := by
        simp [e, idxEquiv, Fin.cons]
      have hfirst_succ : (e (α, u)) (idxEquiv 0).succ = u 0 := by
        simp [e, idxEquiv, Fin.cons]
        rfl
      have hidx0 : c + (idxEquiv 0).1 = c := by
        simp [idxEquiv]
      rw [hfirst_val, hfirst_succ, hidx0]
      have hrest_prod : (∏ i : Fin m,
          Polynomial.C (((P (c + (idxEquiv i.succ).1)).val
            ((e (α, u)) (idxEquiv i.succ).castSucc) ((e (α, u)) (idxEquiv i.succ).succ) : ℝ))) =
          ∏ i : Fin (n - (c + 1)),
            Polynomial.C (((P (c + 1 + i.1)).val (u i.castSucc) (u i.succ) : ℝ)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : c + (idxEquiv i.succ).1 = c + 1 + i.1 := by
          simp [idxEquiv]; omega
        have h2 : (e (α, u)) (idxEquiv i.succ).castSucc = u i.castSucc := by
          simp [e, idxEquiv, Fin.cons]
        have h3 : (e (α, u)) (idxEquiv i.succ).succ = u i.succ := by
          simp [e, idxEquiv, Fin.cons]
        rw [h1, h2, h3]
      have hrest_sum : (∑ i : Fin m, levelIndicator j ((e (α, u)) (idxEquiv i.succ).succ).1) =
          ∑ i : Fin (n - (c + 1)), levelIndicator j (u i.succ).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h3 : (e (α, u)) (idxEquiv i.succ).succ = u i.succ := by
          simp [e, idxEquiv, Fin.cons]
        rw [h3]
      rw [hrest_prod, hrest_sum, pow_add]
      ring
    · rw [mul_zero]
  · intro a _ ha
    simp [ha]
  · intro hnot
    exact absurd (Finset.mem_univ α) hnot

/-- **Theorem 1 (`\label{th:inc}`, general initial distribution)**: the univariate probability
generating function `\Psi_{n,j}(X)` of `N_{n,j}` equals
`(initDistVec μ₀).map Polynomial.C ᵥ* matProd (fun c ↦ incStepMatrix (P c) j) n ⬝ᵥ 1`. -/
theorem countPgf_eq_matrix_prod (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) :
    countPgf μ₀ P n j =
      ((fun a ↦ Polynomial.C (initDistVec μ₀ a)) ᵥ*
        matProd (fun c ↦ incStepMatrix (P c) j) n) ⬝ᵥ (fun _ ↦ 1) := by
  have hcount_eq : ∀ (ω : ℕ → Fin 3),
      aboveStateCount ω n j = ∑ c : Fin n, levelIndicator j (ω (c.1 + 1)).1 := by
    intro ω
    rw [Fin.sum_univ_eq_sum_range (fun c ↦ levelIndicator j (ω (c + 1)).1)]
    simp only [aboveStateCount_def, levelIndicator, Finset.sum_boole, Nat.cast_id]
  have hpgf_sum : countPgf μ₀ P n j =
      ∑ w : Fin (n + 1) → Fin 3,
        Polynomial.C ((μ₀ {w 0}).toReal) *
          ∏ c : Fin n, (incStepMatrix (P c.1) j) (w c.castSucc) (w c.succ) := by
    simp only [countPgf]
    have hprob : ∀ x ∈ Finset.range (n + 1),
        (chainLaw μ₀ P).real {ω | aboveStateCount ω n j = x} =
          ∑ w : Fin (n + 1) → Fin 3,
            if (∑ c : Fin n, levelIndicator j (w c.succ).1) = x then
              (μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ)
            else 0 := by
      intro x _
      have hev : {ω : ℕ → Fin 3 | aboveStateCount ω n j = x} =
          {ω | (∑ c : Fin n, levelIndicator j (ω (c.1 + 1)).1) = x} := by
        ext ω
        simp [hcount_eq]
      rw [hev]
      exact chainLaw_prefix_event_prob μ₀ P n
        (fun w ↦ (∑ c : Fin n, levelIndicator j (w c.succ).1) = x)
    have hmono : ∀ x ∈ Finset.range (n + 1),
        Polynomial.monomial x ((chainLaw μ₀ P).real {ω | aboveStateCount ω n j = x}) =
          ∑ w : Fin (n + 1) → Fin 3,
            if (∑ c : Fin n, levelIndicator j (w c.succ).1) = x then
              Polynomial.monomial x
                ((μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ))
            else 0 := by
      intro x hx
      rw [hprob x hx, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hmono, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdeg_le : (∑ c : Fin n, levelIndicator j (w c.succ).1) ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      calc
        (∑ c : Fin n, levelIndicator j (w c.succ).1) ≤ ∑ _c : Fin n, 1 :=
          Finset.sum_le_sum fun c _ ↦ levelIndicator_le_one j (w c.succ).1
        _ = n := by simp
        _ < n + 1 := Nat.lt_succ_self n
    rw [Finset.sum_eq_single (∑ c : Fin n, levelIndicator j (w c.succ).1)]
    · simp only [↓reduceIte, incStepMatrix_apply, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
      ring
    · intro x _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd hdeg_le hnot
  rw [hpgf_sum]
  exact sum_path_weights_eq_dotProduct (fun a ↦ Polynomial.C (initDistVec μ₀ a))
    (fun c ↦ incStepMatrix (P c) j) n

/-- **Theorem 1 (`\label{th:inc}`, polynomial form)**: for a three-state $k$-out-of-$n:G$ system
with non-homogeneous Markov dependent components and `Pr{X₀ = 0} = 1`,
`\Psi_{n,j}(X) = \bm{\bar{1}} (\prod_{c=0}^{n-1} \bm{H}_c^j(X)) \bm{1}`. -/
theorem stdCountPgf_eq_matrix_prod (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) :
    stdCountPgf P n j =
      ((fun a ↦ Polynomial.C (stdInitRowVec a)) ᵥ*
        matProd (fun c ↦ incStepMatrix (P c) j) n) ⬝ᵥ (fun _ ↦ 1) := by
  rw [stdCountPgf, countPgf_eq_matrix_prod]
  simp [initDistVec_dirac_zero]

/-- **Theorem 1 (`\label{th:inc}`, evaluated at `t : ℝ`)**:
`\Psi_{n,j}(t) = \bm{\bar{1}} (\prod_{c=0}^{n-1} \bm{H}_c^j(t)) \bm{1}` for every `t : ℝ`. -/
theorem eval_stdCountPgf_eq_matrix_prod (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (n j : ℕ) (t : ℝ) :
    Polynomial.eval t (stdCountPgf P n j) =
      (stdInitRowVec ᵥ* matProd (fun c ↦ incStepMatrixEval (P c) j t) n) ⬝ᵥ onesColVec := by
  rw [stdCountPgf_eq_matrix_prod]
  have heval_prod : ∀ m : ℕ,
      (matProd (fun c ↦ incStepMatrix (P c) j) m).map (Polynomial.eval t) =
        matProd (fun c ↦ incStepMatrixEval (P c) j t) m := by
    intro m
    induction m with
    | zero =>
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Polynomial.eval_one]
    | succ m ih =>
      rw [matProd_succ, matProd_succ, ← ih]
      ext a b
      simp [Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, incStepMatrixEval]
  simp only [dotProduct, Matrix.vecMul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, onesColVec_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_one, mul_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hentry : Polynomial.eval t ((matProd (fun c ↦ incStepMatrix (P c) j) n) a b) =
      (matProd (fun c ↦ incStepMatrixEval (P c) j t) n) a b := by
    rw [← heval_prod n]
    rfl
  rw [hentry]

/-! ### 3. Subset Matrix Expansion and Proposition 1 (`Rʲ(n)` Formula) -/

/-- Subset indicator matrix `\bm{G}_{u, S}^j` for a subset `S ⊆ {0, ..., n - 1}` (Eq. (7)):
equals `\bm{H}_u^j(0)` if `u ∉ S`, and `\bm{H}_u^j(1) - \bm{H}_u^j(0)` if `u ∈ S`. -/
noncomputable def incSubsetMatrix (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (j : ℕ) (S : Finset ℕ) (u : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if u ∈ S then incStepMatrixEval (P u) j 1 - incStepMatrixEval (P u) j 0
  else incStepMatrixEval (P u) j 0

/-- Expansion of the ordered generating matrix product `\prod_{c=0}^{n-1} \bm{H}_c^j(X)` as a
sum over subsets `S ⊆ {0, ..., n - 1}` (proof of Proposition 1, p. 4). -/
theorem prod_incStepMatrix_eq_sum_powerset (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (j n : ℕ) :
    matProd (fun c ↦ incStepMatrix (P c) j) n =
      ∑ S ∈ (Finset.range n).powerset,
        ((Polynomial.X : Polynomial ℝ) ^ #S) •
          (matProd (incSubsetMatrix P j S) n).map Polynomial.C := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [matProd_succ, ih, incStepMatrix_eq_add_smul_X (P n) j,
      Finset.sum_mul]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.range_add_one, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ by
        rcases Finset.mem_image.mp hT₂ with ⟨S, _, rfl⟩
        exact Finset.notMem_range_self (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self n S)))]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hnS : n ∉ S := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS hn)
      rw [matProd_succ]
      have hG : incSubsetMatrix P j S n = incStepMatrixEval (P n) j 0 := by
        simp [incSubsetMatrix, hnS]
      rw [hG]
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hnS : n ∉ S := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS hn)
        have hcard : #(insert n S) = #S + 1 := Finset.card_insert_of_notMem hnS
        have hprod : matProd (incSubsetMatrix P j (insert n S)) (n + 1) =
            matProd (incSubsetMatrix P j S) n *
              (incStepMatrixEval (P n) j 1 - incStepMatrixEval (P n) j 0) := by
          rw [matProd_succ]
          have hpre : matProd (incSubsetMatrix P j (insert n S)) n =
              matProd (incSubsetMatrix P j S) n := by
            refine matProd_congr fun u hu ↦ ?_
            have hne : u ≠ n := ne_of_lt hu
            simp [incSubsetMatrix, hne]
          have hlast : incSubsetMatrix P j (insert n S) n =
              incStepMatrixEval (P n) j 1 - incStepMatrixEval (P n) j 0 := by
            simp [incSubsetMatrix]
          rw [hpre, hlast]
        rw [hprod, hcard, pow_succ]
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          map_sum, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      · intro S₁ hS₁ S₂ hS₂ heq
        have hn₁ : n ∉ S₁ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₁ hn)
        have hn₂ : n ∉ S₂ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₂ hn)
        have h1 := congrArg (fun T ↦ T.erase n) heq
        simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using h1

/-- **Proposition 1 (`\label{pro:inc}`, general initial distribution)**: for an increasing
three-state $k$-out-of-$n:G$ system (`k₁ ≤ k₂`), the reliability `Rʲ(n)` (`j = 1, 2`) equals the
subset sum over `{S ⊆ {0, ..., n - 1} | k_j ≤ #S}` of
`initDistVec μ₀ ᵥ* matProd (G_{·,S}^j) n ⬝ᵥ 1`. -/
theorem systemAboveProb_eq_sum_subset (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (n : ℕ) {j : Fin 3} (hj1 : 1 ≤ j.1) :
    systemAboveProb μ₀ P k₁ k₂ n j =
      ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ (if j = 1 then k₁ else k₂) ≤ #S),
        (initDistVec μ₀ ᵥ* matProd (incSubsetMatrix P j.1 S) n) ⬝ᵥ onesColVec := by
  let kj : ℕ := if j = 1 then k₁ else k₂
  have hrel : systemAboveProb μ₀ P k₁ k₂ n j =
      (chainLaw μ₀ P).real {ω | kj ≤ aboveStateCount ω n j.1} := by
    fin_cases j
    · simp at hj1
    · simpa [kj] using systemAboveProb_one_eq_of_le μ₀ P hk n
    · simpa [kj] using systemAboveProb_two_eq μ₀ P k₁ k₂ n
  rw [hrel]
  have hsum_x : (chainLaw μ₀ P).real {ω | kj ≤ aboveStateCount ω n j.1} =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x ↦ kj ≤ x),
        (countPgf μ₀ P n j.1).coeff x := by
    let E : ℕ → Set (ℕ → Fin 3) := fun x ↦ {ω | aboveStateCount ω n j.1 = x}
    have hmeas : ∀ x ∈ (Finset.range (n + 1)).filter (fun x ↦ kj ≤ x), MeasurableSet (E x) := by
      intro x _
      have hm : Measurable (fun ω : ℕ → Fin 3 ↦ aboveStateCount ω n j.1) := by
        have hcomp : (fun ω : ℕ → Fin 3 ↦ aboveStateCount ω n j.1) =
            (fun v : Fin (n + 1) → Fin 3 ↦
              #(Finset.univ.filter fun c : Fin n ↦ j.1 ≤ (v c.succ).1)) ∘
              (fun ω (i : Fin (n + 1)) ↦ ω i.1) := by
          funext ω
          simp only [Function.comp_apply, aboveStateCount_def]
          symm
          refine Finset.card_bij (fun (c : Fin n) _ ↦ c.1)
            (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ Fin.ext h) (fun c hc ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨c.isLt, hc⟩
          · simp only [Finset.mem_filter, Finset.mem_range] at hc
            refine ⟨⟨c, hc.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hc.2
        rw [hcomp]
        exact Measurable.of_discrete.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
      exact hm (measurableSet_singleton x)
    have hdisj : (((Finset.range (n + 1)).filter (fun x ↦ kj ≤ x) : Finset ℕ) :
        Set ℕ).PairwiseDisjoint E :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
    have hunion : (⋃ x ∈ (Finset.range (n + 1)).filter (fun x ↦ kj ≤ x), E x) =
        {ω | kj ≤ aboveStateCount ω n j.1} := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq, E]
      refine ⟨fun ⟨x, ⟨_, hkj⟩, hx⟩ ↦ hx ▸ hkj, fun hkj ↦ ?_⟩
      exact ⟨aboveStateCount ω n j.1,
        ⟨Nat.lt_succ_of_le (aboveStateCount_le ω n j.1), hkj⟩, rfl⟩
    rw [← hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hle : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    simp [E, coeff_countPgf, hle]
  rw [hsum_x]
  have hcoeff_S : ∀ x ∈ (Finset.range (n + 1)).filter (fun x ↦ kj ≤ x),
      (countPgf μ₀ P n j.1).coeff x =
        ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ #S = x),
          (initDistVec μ₀ ᵥ* matProd (incSubsetMatrix P j.1 S) n) ⬝ᵥ onesColVec := by
    intro x _
    have hfilter : (∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ #S = x),
          (initDistVec μ₀ ᵥ* matProd (incSubsetMatrix P j.1 S) n) ⬝ᵥ onesColVec) =
        ∑ S ∈ (Finset.range n).powerset,
          if #S = x then
            (initDistVec μ₀ ᵥ* matProd (incSubsetMatrix P j.1 S) n) ⬝ᵥ onesColVec
          else 0 := Finset.sum_filter _ _
    rw [hfilter]
    have hlhs : (countPgf μ₀ P n j.1).coeff x =
        ∑ S ∈ (Finset.range n).powerset, ∑ b : Fin 3, ∑ a : Fin 3,
          ((Polynomial.C (initDistVec μ₀ a) *
            (Polynomial.X ^ #S * Polynomial.C ((matProd (incSubsetMatrix P j.1 S) n) a b))) *
            (1 : Polynomial ℝ)).coeff x := by
      rw [countPgf_eq_matrix_prod, prod_incStepMatrix_eq_sum_powerset]
      simp only [dotProduct, Matrix.vecMul, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
        (t := (Finset.range n).powerset)]
    rw [hlhs]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hcard : #S = x
    · subst hcard
      simp only [↓reduceIte, dotProduct, Matrix.vecMul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_one, ← mul_assoc, mul_comm (Polynomial.C (initDistVec μ₀ a)), mul_assoc,
        ← map_mul, Polynomial.X_pow_mul_C, Polynomial.coeff_C_mul_X_pow]
      simp [onesColVec_apply]
    · simp only [hcard, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      rw [mul_one, ← mul_assoc, mul_comm (Polynomial.C (initDistVec μ₀ a)), mul_assoc,
        ← map_mul, Polynomial.X_pow_mul_C, Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hcard]
  rw [Finset.sum_congr rfl hcoeff_S, ← Finset.sum_biUnion]
  · congr 1
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
    refine ⟨fun ⟨x, ⟨_, hkj⟩, hS, hcard⟩ ↦ ⟨hS, hcard ▸ hkj⟩, fun ⟨hS, hkj⟩ ↦ ?_⟩
    refine ⟨#S, ⟨Nat.lt_succ_of_le ?_, hkj⟩, hS, rfl⟩
    calc
      #S ≤ #(Finset.range n) := Finset.card_le_card hS
      _ = n := Finset.card_range n
  · intro x₁ _ x₂ _ hne
    exact Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      simp only [Finset.mem_filter] at hS₁ hS₂
      exact hne (hS₁.2.symm.trans hS₂.2)

/-- **Proposition 1 (`\label{pro:inc}`, standard initial state `Pr{X₀ = 0} = 1`)**:
`Rʲ(n) = \sum_{S : |S| ≥ k_j} \bm{\bar{1}} (\prod_{u=0}^{n-1} \bm{G}_{u, S}^j) \bm{1}` for
`j = 1, 2`. -/
theorem stdSystemAboveProb_eq_sum_subset (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) {j : Fin 3} (hj1 : 1 ≤ j.1) :
    systemAboveProb (Measure.dirac 0) P k₁ k₂ n j =
      ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ (if j = 1 then k₁ else k₂) ≤ #S),
        (stdInitRowVec ᵥ* matProd (incSubsetMatrix P j.1 S) n) ⬝ᵥ onesColVec := by
  rw [systemAboveProb_eq_sum_subset (Measure.dirac 0) P hk n hj1, initDistVec_dirac_zero]

/-- Exact state-2 probability `r²(n) = R²(n)` via subset expansion (Eq. (8)). -/
theorem stdSystemStateProb_two_eq_sum_subset (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    systemStateProb (Measure.dirac 0) P k₁ k₂ n 2 =
      ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ k₂ ≤ #S),
        (stdInitRowVec ᵥ* matProd (incSubsetMatrix P 2 S) n) ⬝ᵥ onesColVec := by
  rw [systemStateProb_two_eq, ← systemAboveProb_two_eq (Measure.dirac 0) P k₁ k₂ n,
    stdSystemAboveProb_eq_sum_subset P hk n (by decide)]
  simp

/-- Exact state-1 probability `r¹(n) = R¹(n) - R²(n)` via subset expansion (Eq. (9)). -/
theorem stdSystemStateProb_one_eq_sum_subset (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    systemStateProb (Measure.dirac 0) P k₁ k₂ n 1 =
      (∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ k₁ ≤ #S),
        (stdInitRowVec ᵥ* matProd (incSubsetMatrix P 1 S) n) ⬝ᵥ onesColVec) -
      (∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ k₂ ≤ #S),
        (stdInitRowVec ᵥ* matProd (incSubsetMatrix P 2 S) n) ⬝ᵥ onesColVec) := by
  rw [systemStateProb_one_eq_sub_of_le (Measure.dirac 0) P hk n,
    stdSystemAboveProb_eq_sum_subset P hk n (by decide),
    stdSystemAboveProb_eq_sum_subset P hk n (by decide)]
  simp

/-- Exact state-0 probability `r⁰(n) = 1 - R¹(n)` via subset expansion (Eq. (10)). -/
theorem stdSystemStateProb_zero_eq_sum_subset (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    systemStateProb (Measure.dirac 0) P k₁ k₂ n 0 =
      1 - ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ k₁ ≤ #S),
        (stdInitRowVec ᵥ* matProd (incSubsetMatrix P 1 S) n) ⬝ᵥ onesColVec := by
  have hsum := systemStateProb_zero_add_one_add_two (Measure.dirac 0) P k₁ k₂ n
  have hr2 := stdSystemStateProb_two_eq_sum_subset P hk n
  have hr1 := stdSystemStateProb_one_eq_sum_subset P hk n
  linarith

/-! ### 4. Homogeneous Markov Chain Specialization (Remark 1) -/

/-- **Remark 1 (homogeneous Markov dependent components)**: when `P_u = P₀` for all `u`,
`\Psi_{n,j}(X) = \bm{\bar{1}} (\bm{H}^j(X))^n \bm{1}`. -/
theorem stdCountPgf_const_eq_pow (P₀ : Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) :
    stdCountPgf (fun _ ↦ P₀) n j =
      ((fun a ↦ Polynomial.C (stdInitRowVec a)) ᵥ* (incStepMatrix P₀ j) ^ n) ⬝ᵥ (fun _ ↦ 1) := by
  rw [stdCountPgf_eq_matrix_prod, matProd_const]

/-- **Remark 1 (evaluated at `t : ℝ`)**: `\Psi_{n,j}(t) = \bm{\bar{1}} (\bm{H}^j(t))^n \bm{1}`. -/
theorem eval_stdCountPgf_const_eq_pow (P₀ : Matrix.rowStochastic ℝ≥0 (Fin 3)) (n j : ℕ) (t : ℝ) :
    Polynomial.eval t (stdCountPgf (fun _ ↦ P₀) n j) =
      (stdInitRowVec ᵥ* (incStepMatrixEval P₀ j t) ^ n) ⬝ᵥ onesColVec := by
  rw [eval_stdCountPgf_eq_matrix_prod, matProd_const]

end Papers.arxiv_2501_09105
