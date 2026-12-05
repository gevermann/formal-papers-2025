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

public import Papers.arxiv_2501_09105.Increasing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Basic

/-!
# Decreasing Three-State $k$-out-of-$n:G$ Systems (Section 2.2)

This module formalizes Section 2.2 of Boulahia and Belaloui (`arXiv:2501.09105v1`), evaluating
the joint probability generating function $\Gamma(t_1, t_2)$ of $(N_{n,1}, N_{n,2})$ and the
state distribution $r^j(n)$ ($j = 0, 1, 2$) of a decreasing three-state $k$-out-of-$n:G$ system
($k_1 \ge k_2$) with non-homogeneous Markov dependent components:

1. **Bivariate generating matrices and joint PGF (`decStepMatrix`, `jointCountPgf`,
   `stdJointCountPgf`)**: the $3 \times 3$ bivariate generating matrix $\bm{H}_c(T_1, T_2)$ over
   `MvPolynomial (Fin 2) ℝ` and the joint probability generating function
   $\Gamma(t_1, t_2) = \sum_{x=0}^n \sum_{y=0}^n \Pr\{N_{n,1} = x, N_{n,2} = y\} t_1^x t_2^y$.
2. **Backward bivariate recursion (`backwardJointPgfVec`)**: the suffix PGF vector
   $\bm{\Phi}_c(T_1, T_2)$ satisfying
   $\bm{\Phi}_{c-1}(T_1, T_2) = \bm{H}_c(T_1, T_2) \bm{\Phi}_c(T_1, T_2)$
   with terminal condition $\bm{\Phi}_n(T_1, T_2) = \bm{1}$ (Eqs. (11)–(13)).
3. **Closed-form bivariate PGF and state distribution formulas (Theorem 2 & Proposition 2)**:
   - `stdJointCountPgf_eq_matrix_prod` / `eval_stdJointCountPgf_eq_matrix_prod`:
     $\Gamma(t_1, t_2) = \bm{\bar{1}} \left(\prod_{c=0}^{n-1} \bm{H}_c(t_1, t_2)\right) \bm{1}$.
   - `prod_decStepMatrix_eq_sum_powerset` and `stdSystemStateProb_two_eq_sum_subset_pair`,
     `stdSystemStateProb_one_eq_sum_subset_pair`, `stdSystemStateProb_zero_eq_sum_subset_pair`:
     closed-form subset-pair expansions of $r^2(n)$, $r^1(n)$, and $r^0(n)$ via
     $\bm{G}_{u, S_1, S_2}$ (`\label{pro:dec}`, Eqs. (14)–(15)).
   - `stdJointCountPgf_const_eq_pow`: homogeneous Markov chain specialization (Remark 2).

## Main declarations

* `decStepMatrix`, `decStepMatrixEval`, `decStepMatrix_eq_decomp`.
* `jointCountPgf`, `stdJointCountPgf`, `coeff_jointCountPgf`, `eval_jointCountPgf`.
* `backwardJointPgfVec`, `backwardJointPgfVec_self`, `backwardJointPgfVec_step`,
  `jointCountPgf_eq_matrix_prod`, `stdJointCountPgf_eq_matrix_prod`,
  `eval_stdJointCountPgf_eq_matrix_prod`.
* `decSubsetMatrix`, `prod_decStepMatrix_eq_sum_powerset`,
  `systemStateProb_two_eq_sum_subset_pair`, `systemStateProb_one_eq_sum_subset_pair`,
  `stdSystemStateProb_two_eq_sum_subset_pair`, `stdSystemStateProb_one_eq_sum_subset_pair`,
  `stdSystemStateProb_zero_eq_sum_subset_pair`, `stdJointCountPgf_const_eq_pow`,
  `eval_stdJointCountPgf_const_eq_pow`.

## Source correspondence

* `arXiv:2501.09105v1`, Section 2.2, Theorem 2 (`\label{th:dec}` / `\label{pgf2}`),
  Eqs. (11)–(15), Proposition 2, and Remark 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_09105

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Bivariate Step Generating Matrix `H_c(t₁, t₂)` -/

/-- The `(3 × 3)` bivariate step probability generating matrix `\bm{H}_c(T_1, T_2)` over
`MvPolynomial (Fin 2) ℝ` (Theorem 2, p. 5): entry `(a, b)` is
`p_c^{a b} T_1^{\mathcal{I}_1(b)} T_2^{\mathcal{I}_2(b)}`. -/
noncomputable def decStepMatrix (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a b ↦
    MvPolynomial.C ((P.val a b : ℝ)) *
      (MvPolynomial.X 0) ^ levelIndicator 1 b.1 *
      (MvPolynomial.X 1) ^ levelIndicator 2 b.1

/-- Evaluation of `decStepMatrix P` at `(t₁, t₂) : ℝ × ℝ`. -/
noncomputable def decStepMatrixEval (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (t₁ t₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (decStepMatrix P).map (MvPolynomial.eval ![t₁, t₂])

@[simp]
theorem decStepMatrix_apply (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (a b : Fin 3) :
    decStepMatrix P a b =
      MvPolynomial.C ((P.val a b : ℝ)) *
        (MvPolynomial.X 0) ^ levelIndicator 1 b.1 *
        (MvPolynomial.X 1) ^ levelIndicator 2 b.1 :=
  rfl

@[simp]
theorem decStepMatrixEval_apply (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (t₁ t₂ : ℝ)
    (a b : Fin 3) :
    decStepMatrixEval P t₁ t₂ a b =
      ((P.val a b : ℝ)) * t₁ ^ levelIndicator 1 b.1 * t₂ ^ levelIndicator 2 b.1 := by
  simp [decStepMatrixEval, decStepMatrix]

/-- Trilinear decomposition
`\bm{H}_u(T_1, T_2) = \bm{H}_u(0, 0) + (\bm{H}_u(1, 0) - \bm{H}_u(0, 0)) T_1 +`
`(\bm{H}_u(1, 1) - \bm{H}_u(1, 0)) T_1 T_2` (proof of Proposition 2, p. 6). -/
theorem decStepMatrix_eq_decomp (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) :
    decStepMatrix P =
      (decStepMatrixEval P 0 0).map MvPolynomial.C +
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) •
          (decStepMatrixEval P 1 0 - decStepMatrixEval P 0 0).map MvPolynomial.C +
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1) •
          (decStepMatrixEval P 1 1 - decStepMatrixEval P 1 0).map MvPolynomial.C := by
  refine Matrix.ext fun a b ↦ ?_
  fin_cases b <;>
    simp [decStepMatrix_apply, decStepMatrixEval_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.sub_apply, smul_eq_mul] <;>
    ring

/-! ### 2. Joint Bivariate PGF `\Gamma(t_1, t_2)` and Backward Recursion -/

private lemma deg_pair_inj {x₁ y₁ x₂ y₂ : ℕ}
    (h : (Finsupp.single (0 : Fin 2) x₁ + Finsupp.single 1 y₁) =
      (Finsupp.single 0 x₂ + Finsupp.single 1 y₂)) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- Joint probability generating function
`\Gamma(T_1, T_2) = \sum_{x=0}^n \sum_{y=0}^n Pr{N_{n,1} = x, N_{n,2} = y} T_1^x T_2^y`
of `(N_{n,1}, N_{n,2})` in `MvPolynomial (Fin 2) ℝ` (Eq. (13)). -/
noncomputable def jointCountPgf (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n + 1),
    MvPolynomial.monomial (Finsupp.single 0 x + Finsupp.single 1 y)
      ((chainLaw μ₀ P).real {ω | aboveStateCount ω n 1 = x ∧ aboveStateCount ω n 2 = y})

/-- Standard joint bivariate PGF `\Gamma(T_1, T_2)` under `Pr{X₀ = 0} = 1`. -/
noncomputable def stdJointCountPgf (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) :
    MvPolynomial (Fin 2) ℝ :=
  jointCountPgf (Measure.dirac 0) P n

/-- Coefficient extraction for `jointCountPgf`: the coefficient of `T_1^x T_2^y` equals
`Pr{N_{n,1} = x, N_{n,2} = y}` for `x, y ≤ n` and `0` otherwise. -/
theorem coeff_jointCountPgf (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n x y : ℕ) :
    (jointCountPgf μ₀ P n).coeff (Finsupp.single 0 x + Finsupp.single 1 y) =
      if x ≤ n ∧ y ≤ n then
        (chainLaw μ₀ P).real {ω | aboveStateCount ω n 1 = x ∧ aboveStateCount ω n 2 = y}
      else 0 := by
  simp only [jointCountPgf, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hxy : x ≤ n ∧ y ≤ n
  · have hx : x ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hxy.1)
    have hy : y ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hxy.2)
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp [hxy]
      · intro b _ hb
        have hne : Finsupp.single (0 : Fin 2) x + Finsupp.single 1 b ≠
            Finsupp.single 0 x + Finsupp.single 1 y := fun h ↦ hb (deg_pair_inj h).2
        simp [hne]
      · intro hnot
        exact absurd hy hnot
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b ≠
          Finsupp.single 0 x + Finsupp.single 1 y := fun h ↦ ha (deg_pair_inj h).1
      simp [hne]
    · intro hnot
      exact absurd hx hnot
  · rw [Finset.sum_eq_zero]
    · simp [hxy]
    · intro a ha
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b ≠
          Finsupp.single 0 x + Finsupp.single 1 y := by
        intro h
        obtain ⟨rfl, rfl⟩ := deg_pair_inj h
        exact hxy ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp ha),
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)⟩
      simp [hne]

/-- Evaluating `jointCountPgf μ₀ P n` at `(t₁, t₂) : ℝ × ℝ` gives
`\sum_{x=0}^n \sum_{y=0}^n Pr{N_{n,1} = x, N_{n,2} = y} t_1^x t_2^y` (Eq. (13)). -/
theorem eval_jointCountPgf (μ₀ : Measure (Fin 3))
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) (t₁ t₂ : ℝ) :
    MvPolynomial.eval ![t₁, t₂] (jointCountPgf μ₀ P n) =
      ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n + 1),
        (chainLaw μ₀ P).real {ω | aboveStateCount ω n 1 = x ∧ aboveStateCount ω n 2 = y} *
          t₁ ^ x * t₂ ^ y := by
  simp only [jointCountPgf, map_sum, MvPolynomial.eval_monomial, Finsupp.prod_add_index',
    pow_zero, implies_true, pow_add, Finsupp.prod_single_index, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Suffix joint PGF vector `\bm{\Phi}_c(T_1, T_2) = (\Phi_c^0, \Phi_c^1, \Phi_c^2)^T` for
components `c + 1, ..., n` conditioned on `X_c = α` (proof of Theorem 2, p. 5). -/
noncomputable def backwardJointPgfVec (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (n c : ℕ) (α : Fin 3) : MvPolynomial (Fin 2) ℝ :=
  ∑ w : Fin (n - c + 1) → Fin 3,
    if w 0 = α then
      (∏ m : Fin (n - c),
        MvPolynomial.C (((P (c + m.1)).val (w m.castSucc) (w m.succ) : ℝ))) *
          (MvPolynomial.X 0) ^ (∑ m : Fin (n - c), levelIndicator 1 (w m.succ).1) *
          (MvPolynomial.X 1) ^ (∑ m : Fin (n - c), levelIndicator 2 (w m.succ).1)
    else 0

/-- Terminal boundary condition `\bm{\Phi}_n(T_1, T_2) = \bm{1}` (proof of Theorem 2, p. 5). -/
@[simp]
theorem backwardJointPgfVec_self (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) :
    backwardJointPgfVec P n n = fun _ ↦ 1 := by
  funext α
  simp only [backwardJointPgfVec]
  have hprod : ∀ w : Fin (n - n + 1) → Fin 3,
      (∏ m : Fin (n - n),
        (MvPolynomial.C (((P (n + m.1)).val (w m.castSucc) (w m.succ) : ℝ)) :
          MvPolynomial (Fin 2) ℝ)) = 1 := fun _ ↦
    Finset.prod_eq_one fun m _ ↦ Fin.elim0 (finCongr (Nat.sub_self n) m)
  have hsum1 : ∀ w : Fin (n - n + 1) → Fin 3,
      (∑ m : Fin (n - n), levelIndicator 1 (w m.succ).1) = 0 := fun _ ↦
    Finset.sum_eq_zero fun m _ ↦ Fin.elim0 (finCongr (Nat.sub_self n) m)
  have hsum2 : ∀ w : Fin (n - n + 1) → Fin 3,
      (∑ m : Fin (n - n), levelIndicator 2 (w m.succ).1) = 0 := fun _ ↦
    Finset.sum_eq_zero fun m _ ↦ Fin.elim0 (finCongr (Nat.sub_self n) m)
  simp_rw [hprod, hsum1, hsum2, pow_zero, mul_one]
  have hsub : Subsingleton (Fin (n - n + 1)) :=
    ⟨fun i k ↦ Fin.ext (by have := i.2; have := k.2; omega)⟩
  let e : (Fin (n - n + 1) → Fin 3) ≃ Fin 3 :=
    { toFun := fun w ↦ w 0
      invFun := fun a _ ↦ a
      left_inv := fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim 0 i)
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_bijective e.toFun e.bijective
    (fun w : Fin (n - n + 1) → Fin 3 ↦ if w 0 = α then (1 : MvPolynomial (Fin 2) ℝ) else 0)
    (fun a : Fin 3 ↦ if a = α then 1 else 0) (fun _ ↦ rfl)]
  simp

/-- Backward bivariate matrix recursion
`\bm{\Phi}_c(T_1, T_2) = \bm{H}_{c+1}(T_1, T_2) \bm{\Phi}_{c+1}(T_1, T_2)` for `c < n`. -/
theorem backwardJointPgfVec_step (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    {n c : ℕ} (hc : c < n) :
    backwardJointPgfVec P n c =
      decStepMatrix (P c) *ᵥ backwardJointPgfVec P n (c + 1) := by
  funext α
  have hsub : n - c = (n - (c + 1)) + 1 := by omega
  let m : ℕ := n - (c + 1)
  have hsub' : n - c = m + 1 := hsub
  simp only [backwardJointPgfVec, Matrix.mulVec, dotProduct, decStepMatrix_apply]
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
  simp only [h0_eq]
  rw [Finset.sum_eq_single α]
  · simp only [↓reduceIte]
    have hsplit_β : ∀ f : (Fin (m + 1) → Fin 3) → MvPolynomial (Fin 2) ℝ,
        (∑ u : Fin (m + 1) → Fin 3, f u) =
          ∑ β : Fin 3, ∑ u : Fin (m + 1) → Fin 3, if u 0 = β then f u else 0 := by
      intro f
      simp_rw [← Finset.sum_filter]
      rw [← Finset.sum_biUnion]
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
      rw [← Equiv.prod_comp idxEquiv, ← Equiv.sum_comp idxEquiv, ← Equiv.sum_comp idxEquiv]
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hfirst_val : (e (α, u)) (idxEquiv 0).castSucc = α := by
        simp [e, idxEquiv, Fin.cons]
      have hfirst_succ : (e (α, u)) (idxEquiv 0).succ = u 0 := rfl
      have hidx0 : c + (idxEquiv 0).1 = c := by
        simp [idxEquiv]
      rw [hfirst_val, hfirst_succ, hidx0]
      have hrest_prod : (∏ i : Fin m,
          (MvPolynomial.C (((P (c + (idxEquiv i.succ).1)).val
            ((e (α, u)) (idxEquiv i.succ).castSucc) ((e (α, u)) (idxEquiv i.succ).succ) : ℝ)) :
            MvPolynomial (Fin 2) ℝ)) =
          ∏ i : Fin (n - (c + 1)),
            (MvPolynomial.C (((P (c + 1 + i.1)).val (u i.castSucc) (u i.succ) : ℝ)) :
              MvPolynomial (Fin 2) ℝ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : c + (idxEquiv i.succ).1 = c + 1 + i.1 := by
          simp [idxEquiv]; omega
        have h2 : (e (α, u)) (idxEquiv i.succ).castSucc = u i.castSucc := by
          simp [e, idxEquiv, Fin.cons]
        have h3 : (e (α, u)) (idxEquiv i.succ).succ = u i.succ := by
          simp [e, idxEquiv, Fin.cons]
        rw [h1, h2, h3]
      have hrest_sum1 : (∑ i : Fin m, levelIndicator 1 ((e (α, u)) (idxEquiv i.succ).succ).1) =
          ∑ i : Fin (n - (c + 1)), levelIndicator 1 (u i.succ).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h3 : (e (α, u)) (idxEquiv i.succ).succ = u i.succ := by
          simp [e, idxEquiv, Fin.cons]
        rw [h3]
      have hrest_sum2 : (∑ i : Fin m, levelIndicator 2 ((e (α, u)) (idxEquiv i.succ).succ).1) =
          ∑ i : Fin (n - (c + 1)), levelIndicator 2 (u i.succ).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h3 : (e (α, u)) (idxEquiv i.succ).succ = u i.succ := by
          simp [e, idxEquiv, Fin.cons]
        rw [h3]
      rw [hrest_prod, hrest_sum1, hrest_sum2, pow_add, pow_add]
      ring
    · rw [mul_zero]
  · intro a _ ha
    simp [ha]
  · intro hnot
    exact absurd (Finset.mem_univ α) hnot

/-- **Theorem 2 (`\label{th:dec}`, general initial distribution)**: the joint probability
generating function `\Gamma(T_1, T_2)` of `(N_{n,1}, N_{n,2})` equals
`(initDistVec μ₀).map MvPolynomial.C ᵥ* matProd (fun c ↦ decStepMatrix (P c)) n ⬝ᵥ 1`. -/
theorem jointCountPgf_eq_matrix_prod (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) :
    jointCountPgf μ₀ P n =
      ((fun a ↦ MvPolynomial.C (initDistVec μ₀ a)) ᵥ*
        matProd (fun c ↦ decStepMatrix (P c)) n) ⬝ᵥ (fun _ ↦ 1) := by
  have hcount_eq : ∀ (ω : ℕ → Fin 3) (j : ℕ),
      aboveStateCount ω n j = ∑ c : Fin n, levelIndicator j (ω (c.1 + 1)).1 := by
    intro ω j
    rw [Fin.sum_univ_eq_sum_range (fun c ↦ levelIndicator j (ω (c + 1)).1)]
    simp only [aboveStateCount_def, levelIndicator_def, Finset.sum_boole, Nat.cast_id]
  have hpgf_sum : jointCountPgf μ₀ P n =
      ∑ w : Fin (n + 1) → Fin 3,
        MvPolynomial.C ((μ₀ {w 0}).toReal) *
          ∏ c : Fin n, (decStepMatrix (P c.1)) (w c.castSucc) (w c.succ) := by
    have hprob : ∀ x ∈ Finset.range (n + 1), ∀ y ∈ Finset.range (n + 1),
        (chainLaw μ₀ P).real {ω | aboveStateCount ω n 1 = x ∧ aboveStateCount ω n 2 = y} =
          ∑ w : Fin (n + 1) → Fin 3,
            if (∑ c : Fin n, levelIndicator 1 (w c.succ).1) = x ∧
                (∑ c : Fin n, levelIndicator 2 (w c.succ).1) = y then
              (μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ)
            else 0 := by
      intro x _ y _
      have hev : {ω : ℕ → Fin 3 | aboveStateCount ω n 1 = x ∧ aboveStateCount ω n 2 = y} =
          {ω | (∑ c : Fin n, levelIndicator 1 (ω (c.1 + 1)).1) = x ∧
            (∑ c : Fin n, levelIndicator 2 (ω (c.1 + 1)).1) = y} := by
        ext ω
        simp [hcount_eq]
      rw [hev]
      exact chainLaw_prefix_event_prob μ₀ P n
        (fun w ↦ (∑ c : Fin n, levelIndicator 1 (w c.succ).1) = x ∧
          (∑ c : Fin n, levelIndicator 2 (w c.succ).1) = y)
    have hmono : ∀ x ∈ Finset.range (n + 1),
        (∑ y ∈ Finset.range (n + 1),
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) x + Finsupp.single 1 y)
            ((chainLaw μ₀ P).real
              {ω | aboveStateCount ω n 1 = x ∧ aboveStateCount ω n 2 = y})) =
          ∑ w : Fin (n + 1) → Fin 3,
            ∑ y ∈ Finset.range (n + 1),
              if (∑ c : Fin n, levelIndicator 1 (w c.succ).1) = x ∧
                  (∑ c : Fin n, levelIndicator 2 (w c.succ).1) = y then
                MvPolynomial.monomial (Finsupp.single (0 : Fin 2) x + Finsupp.single 1 y)
                  ((μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ))
              else 0 := by
      intro x hx
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hprob x hx y hy, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp
    have hsum_x : jointCountPgf μ₀ P n =
        ∑ x ∈ Finset.range (n + 1), ∑ w : Fin (n + 1) → Fin 3,
          ∑ y ∈ Finset.range (n + 1),
            if (∑ c : Fin n, levelIndicator 1 (w c.succ).1) = x ∧
                (∑ c : Fin n, levelIndicator 2 (w c.succ).1) = y then
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) x + Finsupp.single 1 y)
                ((μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ))
            else 0 := by
      rw [jointCountPgf]
      exact Finset.sum_congr rfl hmono
    rw [hsum_x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    let s₁ := ∑ c : Fin n, levelIndicator 1 (w c.succ).1
    let s₂ := ∑ c : Fin n, levelIndicator 2 (w c.succ).1
    have hs₁ : s₁ ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      calc
        s₁ ≤ ∑ _c : Fin n, 1 := Finset.sum_le_sum fun c _ ↦ levelIndicator_le_one 1 (w c.succ).1
        _ = n := by simp
        _ < n + 1 := Nat.lt_succ_self n
    have hs₂ : s₂ ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      calc
        s₂ ≤ ∑ _c : Fin n, 1 := Finset.sum_le_sum fun c _ ↦ levelIndicator_le_one 2 (w c.succ).1
        _ = n := by simp
        _ < n + 1 := Nat.lt_succ_self n
    rw [Finset.sum_eq_single s₁, Finset.sum_eq_single s₂]
    · simp only [s₁, s₂, and_self, ↓reduceIte, decStepMatrix_apply, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hmon : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) s₁ + Finsupp.single 1 s₂)
          ((μ₀ {w 0}).toReal * ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ)) =
          MvPolynomial.C ((μ₀ {w 0}).toReal *
            ∏ c : Fin n, ((P c.1).val (w c.castSucc) (w c.succ) : ℝ)) *
            (MvPolynomial.X 0) ^ s₁ * (MvPolynomial.X 1) ^ s₂ := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon, map_mul, map_prod]
      ring
    · intro y _ hy
      simp [s₁, s₂, Ne.symm hy]
    · intro hnot
      exact absurd hs₂ hnot
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [s₁, Ne.symm hx]
    · intro hnot
      exact absurd hs₁ hnot
  rw [hpgf_sum]
  exact sum_path_weights_eq_dotProduct (fun a ↦ MvPolynomial.C (initDistVec μ₀ a))
    (fun c ↦ decStepMatrix (P c)) n

/-- **Theorem 2 (`\label{th:dec}`, bivariate polynomial form)**: for a three-state
$k$-out-of-$n:G$ system with non-homogeneous Markov dependent components and `Pr{X₀ = 0} = 1`,
`\Gamma(T_1, T_2) = \bm{\bar{1}} (\prod_{c=0}^{n-1} \bm{H}_c(T_1, T_2)) \bm{1}`. -/
theorem stdJointCountPgf_eq_matrix_prod (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) :
    stdJointCountPgf P n =
      ((fun a ↦ MvPolynomial.C (stdInitRowVec a)) ᵥ*
        matProd (fun c ↦ decStepMatrix (P c)) n) ⬝ᵥ (fun _ ↦ 1) := by
  rw [stdJointCountPgf, jointCountPgf_eq_matrix_prod]
  simp [initDistVec_dirac_zero]

/-- **Theorem 2 (`\label{th:dec}`, evaluated at `(t₁, t₂) : ℝ × ℝ`)**:
`\Gamma(t_1, t_2) = \bm{\bar{1}} (\prod_{c=0}^{n-1} \bm{H}_c(t_1, t_2)) \bm{1}`. -/
theorem eval_stdJointCountPgf_eq_matrix_prod (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (n : ℕ) (t₁ t₂ : ℝ) :
    MvPolynomial.eval ![t₁, t₂] (stdJointCountPgf P n) =
      (stdInitRowVec ᵥ* matProd (fun c ↦ decStepMatrixEval (P c) t₁ t₂) n) ⬝ᵥ onesColVec := by
  rw [stdJointCountPgf_eq_matrix_prod]
  have heval_prod : ∀ m : ℕ,
      (matProd (fun c ↦ decStepMatrix (P c)) m).map (MvPolynomial.eval ![t₁, t₂]) =
        matProd (fun c ↦ decStepMatrixEval (P c) t₁ t₂) m := by
    intro m
    induction m with
    | zero =>
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    | succ m ih =>
      rw [matProd_succ, matProd_succ, ← ih]
      ext a b
      simp [Matrix.mul_apply, decStepMatrixEval]
  simp only [dotProduct, Matrix.vecMul, map_sum, map_mul, MvPolynomial.eval_C, map_one,
    onesColVec_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_one, mul_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hentry : MvPolynomial.eval ![t₁, t₂] ((matProd (fun c ↦ decStepMatrix (P c)) n) a b) =
      (matProd (fun c ↦ decStepMatrixEval (P c) t₁ t₂) n) a b := by
    rw [← heval_prod n]
    rfl
  rw [hentry]

/-! ### 3. Subset-Pair Matrix Expansion and Proposition 2 (`rʲ(n)` Formulas) -/

/-- Subset-pair indicator matrix `\bm{G}_{u, S_1, S_2}` for subsets `S_1, S_2 ⊆ {0, ..., n - 1}`
(Eq. (14)):
- `\bm{H}_u(0, 0)` if `u ∉ S_1` and `u ∉ S_2`,
- `\bm{H}_u(1, 0) - \bm{H}_u(0, 0)` if `u ∈ S_1` and `u ∉ S_2`,
- `0` if `u ∉ S_1` and `u ∈ S_2`,
- `\bm{H}_u(1, 1) - \bm{H}_u(1, 0)` if `u ∈ S_1` and `u ∈ S_2`. -/
noncomputable def decSubsetMatrix (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (S₁ S₂ : Finset ℕ) (u : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if u ∈ S₁ then
    if u ∈ S₂ then decStepMatrixEval (P u) 1 1 - decStepMatrixEval (P u) 1 0
    else decStepMatrixEval (P u) 1 0 - decStepMatrixEval (P u) 0 0
  else
    if u ∈ S₂ then 0
    else decStepMatrixEval (P u) 0 0

/-- Expansion of `\prod_{u=0}^{n-1} \bm{H}_u(T_1, T_2)` as a double sum over pairs of subsets
`S_1, S_2 ⊆ {0, ..., n - 1}` (proof of Proposition 2, p. 6). -/
theorem prod_decStepMatrix_eq_sum_powerset (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) :
    matProd (fun u ↦ decStepMatrix (P u)) n =
      ∑ S₁ ∈ (Finset.range n).powerset, ∑ S₂ ∈ (Finset.range n).powerset,
        (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ #S₁ * (MvPolynomial.X 1) ^ #S₂)) •
          (matProd (decSubsetMatrix P S₁ S₂) n).map MvPolynomial.C := by
  have hdisj_ins : ∀ (m : ℕ), Disjoint ((Finset.range m).powerset)
      (((Finset.range m).powerset).image (insert m)) := fun m ↦
    Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ by
      rcases Finset.mem_image.mp hT₂ with ⟨S, _, rfl⟩
      exact Finset.notMem_range_self (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self m S))
  have hinj_ins : ∀ (m : ℕ), Set.InjOn (insert m) ((Finset.range m).powerset : Set (Finset ℕ)) :=
    fun m S₁ hS₁ S₂ hS₂ heq ↦ by
      have hn₁ : m ∉ S₁ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₁ hn)
      have hn₂ : m ∉ S₂ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₂ hn)
      simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using
        congrArg (fun T ↦ T.erase m) heq
  induction n with
  | zero =>
    simp only [matProd_zero, Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton,
      Finset.card_empty, pow_zero, mul_one, one_smul]
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp
  | succ n ih =>
    rw [matProd_succ, ih, decStepMatrix_eq_decomp (P n), add_assoc, Finset.sum_mul]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.range_add_one, Finset.powerset_insert,
      Finset.sum_union (hdisj_ins n), Finset.sum_image (hinj_ins n)]
    congr 1
    · refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
      have hn₁ : n ∉ S₁ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₁ hn)
      rw [Finset.sum_mul, Finset.sum_union (hdisj_ins n), Finset.sum_image (hinj_ins n)]
      symm
      rw [← Finset.sum_add_distrib]
      symm
      refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
      have hn₂ : n ∉ S₂ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₂ hn)
      have hcard₂ : #(insert n S₂) = #S₂ + 1 := Finset.card_insert_of_notMem hn₂
      have hG00 : decSubsetMatrix P S₁ S₂ n = decStepMatrixEval (P n) 0 0 := by
        simp [decSubsetMatrix, hn₁, hn₂]
      have hG01 : decSubsetMatrix P S₁ (insert n S₂) n = 0 := by
        simp [decSubsetMatrix, hn₁]
      rw [matProd_succ, matProd_succ, hG00, hG01, hcard₂, pow_succ]
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.zero_apply, map_zero, mul_zero, add_zero, smul_eq_mul,
        map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
      have hn₁ : n ∉ S₁ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₁ hn)
      have hcard₁ : #(insert n S₁) = #S₁ + 1 := Finset.card_insert_of_notMem hn₁
      rw [Finset.sum_union (hdisj_ins n), Finset.sum_image (hinj_ins n),
        Finset.sum_mul, Finset.sum_mul]
      symm
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      symm
      refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
      have hn₂ : n ∉ S₂ := fun hn ↦ Finset.notMem_range_self (Finset.mem_powerset.mp hS₂ hn)
      have hcard₂ : #(insert n S₂) = #S₂ + 1 := Finset.card_insert_of_notMem hn₂
      have hG10 : decSubsetMatrix P (insert n S₁) S₂ n =
          decStepMatrixEval (P n) 1 0 - decStepMatrixEval (P n) 0 0 := by
        simp [decSubsetMatrix, hn₂]
      have hG11 : decSubsetMatrix P (insert n S₁) (insert n S₂) n =
          decStepMatrixEval (P n) 1 1 - decStepMatrixEval (P n) 1 0 := by
        simp [decSubsetMatrix]
      have hpre10 : matProd (decSubsetMatrix P (insert n S₁) S₂) n =
          matProd (decSubsetMatrix P S₁ S₂) n := by
        refine matProd_congr fun u hu ↦ ?_
        have hne : u ≠ n := ne_of_lt hu
        simp [decSubsetMatrix, hne]
      have hpre11 : matProd (decSubsetMatrix P (insert n S₁) (insert n S₂)) n =
          matProd (decSubsetMatrix P S₁ S₂) n := by
        refine matProd_congr fun u hu ↦ ?_
        have hne : u ≠ n := ne_of_lt hu
        simp [decSubsetMatrix, hne]
      rw [matProd_succ, matProd_succ, hG10, hG11, hpre10, hpre11, hcard₁, hcard₂,
        pow_succ, pow_succ]
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

private lemma coeff_jointCountPgf_eq_sum_subset_pair (μ₀ : Measure (Fin 3))
    [IsProbabilityMeasure μ₀] (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (n x y : ℕ) :
    (jointCountPgf μ₀ P n).coeff (Finsupp.single 0 x + Finsupp.single 1 y) =
      ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ = x),
        ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ = y),
          (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec := by
  have hfilter : (∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ = x),
        ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ = y),
          (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec) =
      ∑ S₁ ∈ (Finset.range n).powerset, ∑ S₂ ∈ (Finset.range n).powerset,
        if #S₁ = x ∧ #S₂ = y then
          (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec
        else 0 := by
    simp only [Finset.sum_filter, ite_and]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    split_ifs <;> simp
  rw [hfilter]
  have hlhs : (jointCountPgf μ₀ P n).coeff (Finsupp.single 0 x + Finsupp.single 1 y) =
      ∑ S₁ ∈ (Finset.range n).powerset, ∑ S₂ ∈ (Finset.range n).powerset,
        ∑ b : Fin 3, ∑ a : Fin 3,
          ((MvPolynomial.C (initDistVec μ₀ a) *
              (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ #S₁ * (MvPolynomial.X 1) ^ #S₂) *
                MvPolynomial.C ((matProd (decSubsetMatrix P S₁ S₂) n) a b))) * 1).coeff
            (Finsupp.single 0 x + Finsupp.single 1 y) := by
    rw [jointCountPgf_eq_matrix_prod, prod_decStepMatrix_eq_sum_powerset]
    simp only [dotProduct, Matrix.vecMul, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, MvPolynomial.coeff_sum]
    have h1 : ∀ b : Fin 3,
        (∑ a : Fin 3, ∑ S₁ ∈ (Finset.range n).powerset, ∑ S₂ ∈ (Finset.range n).powerset,
          ((MvPolynomial.C (initDistVec μ₀ a) *
              (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ #S₁ * (MvPolynomial.X 1) ^ #S₂) *
                MvPolynomial.C ((matProd (decSubsetMatrix P S₁ S₂) n) a b))) * 1).coeff
            (Finsupp.single 0 x + Finsupp.single 1 y)) =
        ∑ S₁ ∈ (Finset.range n).powerset, ∑ S₂ ∈ (Finset.range n).powerset, ∑ a : Fin 3,
          ((MvPolynomial.C (initDistVec μ₀ a) *
              (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ #S₁ * (MvPolynomial.X 1) ^ #S₂) *
                MvPolynomial.C ((matProd (decSubsetMatrix P S₁ S₂) n) a b))) * 1).coeff
            (Finsupp.single 0 x + Finsupp.single 1 y) := by
      intro b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hlhs]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  have hprod_mon : (MvPolynomial.X (0 : Fin 2)) ^ #S₁ * (MvPolynomial.X 1) ^ #S₂ =
      MvPolynomial.monomial (Finsupp.single 0 #S₁ + Finsupp.single 1 #S₂) (1 : ℝ) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  by_cases hxy : #S₁ = x ∧ #S₂ = y
  · obtain ⟨rfl, rfl⟩ := hxy
    simp only [and_self, ↓reduceIte, dotProduct, Matrix.vecMul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hprod_mon, mul_one, ← mul_assoc, mul_comm (MvPolynomial.C (initDistVec μ₀ a)),
      mul_assoc, ← map_mul, mul_comm (MvPolynomial.monomial _ 1), MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.coeff_monomial]
    simp [onesColVec_apply]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hprod_mon, mul_one, ← mul_assoc, mul_comm (MvPolynomial.C (initDistVec μ₀ a)),
      mul_assoc, ← map_mul, mul_comm (MvPolynomial.monomial _ 1), MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (0 : Fin 2) #S₁ + Finsupp.single 1 #S₂ ≠
        Finsupp.single 0 x + Finsupp.single 1 y := fun h ↦ hxy (deg_pair_inj h)
    simp [hne]

private lemma measurableSet_aboveStateCount_pair (n x y : ℕ) :
    MeasurableSet {ω : ℕ → Fin 3 | aboveStateCount ω n 1 = x ∧ aboveStateCount ω n 2 = y} := by
  have hcomp : (fun ω : ℕ → Fin 3 ↦ (aboveStateCount ω n 1, aboveStateCount ω n 2)) =
      (fun v : Fin (n + 1) → Fin 3 ↦
        (#(Finset.univ.filter fun c : Fin n ↦ 1 ≤ (v c.succ).1),
         #(Finset.univ.filter fun c : Fin n ↦ 2 ≤ (v c.succ).1))) ∘
        (fun ω (i : Fin (n + 1)) ↦ ω i.1) := by
    funext ω
    simp only [Function.comp_apply, aboveStateCount_def, Prod.mk.injEq]
    constructor <;>
    · symm
      refine Finset.card_bij (fun (c : Fin n) _ ↦ c.1)
        (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ Fin.ext h) (fun c hc ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨c.isLt, hc⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hc
        refine ⟨⟨c, hc.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc.2
  have hm : Measurable (fun ω : ℕ → Fin 3 ↦ (aboveStateCount ω n 1, aboveStateCount ω n 2)) := by
    rw [hcomp]
    exact Measurable.of_discrete.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
  convert hm (measurableSet_singleton (x, y)) using 1
  ext ω
  simp [Prod.mk.injEq]

/-- **Proposition 2 (`\label{pro:dec}`, state `2`, general initial distribution)**:
`r²(n) = \sum_{S_1 : |S_1| ≤ n} \sum_{S_2 : |S_2| ≥ k_2}`
`initDistVec μ₀ ᵥ* matProd (G_{·, S_1, S_2}) n ⬝ᵥ 1`. -/
theorem systemStateProb_two_eq_sum_subset_pair (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) :
    systemStateProb μ₀ P k₁ k₂ n 2 =
      ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ ≤ n),
        ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ k₂ ≤ #S₂),
          (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec := by
  rw [systemStateProb_two_eq]
  let idxSet : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ k₂ ≤ p.2)
  let E : ℕ × ℕ → Set (ℕ → Fin 3) :=
    fun p ↦ {ω | aboveStateCount ω n 1 = p.1 ∧ aboveStateCount ω n 2 = p.2}
  have hmeas : ∀ p ∈ idxSet, MeasurableSet (E p) :=
    fun p _ ↦ measurableSet_aboveStateCount_pair n p.1 p.2
  have hdisj : (idxSet : Set (ℕ × ℕ)).PairwiseDisjoint E :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦
      hne (Prod.ext (hp₁.1.symm.trans hp₂.1) (hp₁.2.symm.trans hp₂.2))
  have hunion : (⋃ p ∈ idxSet, E p) = {ω | k₂ ≤ aboveStateCount ω n 2} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_ofPred_eq, idxSet, E]
    refine ⟨fun ⟨p, ⟨_, h2⟩, _, hp2⟩ ↦ hp2 ▸ h2, fun h2 ↦ ?_⟩
    exact ⟨(aboveStateCount ω n 1, aboveStateCount ω n 2),
      ⟨⟨Nat.lt_succ_of_le (aboveStateCount_le ω n 1),
        Nat.lt_succ_of_le (aboveStateCount_le ω n 2)⟩, h2⟩, rfl, rfl⟩
  rw [← hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  have hsum_xy : (∑ p ∈ idxSet, (chainLaw μ₀ P).real (E p)) =
      ∑ x ∈ Finset.range (n + 1), ∑ y ∈ (Finset.range (n + 1)).filter (fun y ↦ k₂ ≤ y),
        (jointCountPgf μ₀ P n).coeff (Finsupp.single 0 x + Finsupp.single 1 y) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    split_ifs with h2
    · have hxy : x ≤ n ∧ y ≤ n := ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hx),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)⟩
      simp [E, coeff_jointCountPgf, hxy]
    · rfl
  rw [hsum_xy]
  simp_rw [coeff_jointCountPgf_eq_sum_subset_pair]
  have hswap : ∀ x : ℕ,
      (∑ y ∈ (Finset.range (n + 1)).filter (fun y ↦ k₂ ≤ y),
        ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ = x),
          ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ = y),
            (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec) =
      ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ = x),
        ∑ y ∈ (Finset.range (n + 1)).filter (fun y ↦ k₂ ≤ y),
          ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ = y),
            (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec :=
    fun x ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun S₁ _ ↦ ?_
    · ext S₁
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨x, _, hS₁, _⟩ ↦ ⟨hS₁, ?_⟩, fun ⟨hS₁, _⟩ ↦ ⟨#S₁, Nat.lt_succ_of_le ?_, hS₁, rfl⟩⟩
      · calc
          #S₁ ≤ #(Finset.range n) := Finset.card_le_card hS₁
          _ = n := Finset.card_range n
      · calc
          #S₁ ≤ #(Finset.range n) := Finset.card_le_card hS₁
          _ = n := Finset.card_range n
    · rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext S₂
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
        refine ⟨fun ⟨y, ⟨_, h2⟩, hS₂, hy⟩ ↦ ⟨hS₂, hy ▸ h2⟩, fun ⟨hS₂, h2⟩ ↦ ?_⟩
        refine ⟨#S₂, ⟨Nat.lt_succ_of_le ?_, h2⟩, hS₂, rfl⟩
        calc
          #S₂ ≤ #(Finset.range n) := Finset.card_le_card hS₂
          _ = n := Finset.card_range n
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun S₂ hS₁ hS₂ ↦ by
          simp only [Finset.mem_filter] at hS₁ hS₂
          exact hne (hS₁.2.symm.trans hS₂.2)
  · intro x₁ _ x₂ _ hne
    exact Finset.disjoint_left.mpr fun S₁ hS₁ hS₂ ↦ by
      simp only [Finset.mem_filter] at hS₁ hS₂
      exact hne (hS₁.2.symm.trans hS₂.2)

/-- **Proposition 2 (`\label{pro:dec}`, state `1`, general initial distribution)**:
`r¹(n) = \sum_{S_1 : |S_1| ≥ k_1} \sum_{S_2 : |S_2| < k_2}`
`initDistVec μ₀ ᵥ* matProd (G_{·, S_1, S_2}) n ⬝ᵥ 1`. -/
theorem systemStateProb_one_eq_sum_subset_pair (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)) (k₁ k₂ n : ℕ) :
    systemStateProb μ₀ P k₁ k₂ n 1 =
      ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ k₁ ≤ #S₁),
        ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ < k₂),
          (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec := by
  rw [systemStateProb_one_eq]
  let idxSet : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ k₁ ≤ p.1 ∧ p.2 < k₂)
  let E : ℕ × ℕ → Set (ℕ → Fin 3) :=
    fun p ↦ {ω | aboveStateCount ω n 1 = p.1 ∧ aboveStateCount ω n 2 = p.2}
  have hmeas : ∀ p ∈ idxSet, MeasurableSet (E p) :=
    fun p _ ↦ measurableSet_aboveStateCount_pair n p.1 p.2
  have hdisj : (idxSet : Set (ℕ × ℕ)).PairwiseDisjoint E :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦
      hne (Prod.ext (hp₁.1.symm.trans hp₂.1) (hp₁.2.symm.trans hp₂.2))
  have hunion : (⋃ p ∈ idxSet, E p) =
      {ω | k₁ ≤ aboveStateCount ω n 1 ∧ aboveStateCount ω n 2 < k₂} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_ofPred_eq, idxSet, E]
    refine ⟨fun ⟨p, ⟨_, h1, h2⟩, hp1, hp2⟩ ↦ ⟨hp1 ▸ h1, hp2 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    exact ⟨(aboveStateCount ω n 1, aboveStateCount ω n 2),
      ⟨⟨Nat.lt_succ_of_le (aboveStateCount_le ω n 1),
        Nat.lt_succ_of_le (aboveStateCount_le ω n 2)⟩, h1, h2⟩, rfl, rfl⟩
  rw [← hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  have hsum_xy : (∑ p ∈ idxSet, (chainLaw μ₀ P).real (E p)) =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x ↦ k₁ ≤ x),
        ∑ y ∈ (Finset.range (n + 1)).filter (fun y ↦ y < k₂),
          (jointCountPgf μ₀ P n).coeff (Finsupp.single 0 x + Finsupp.single 1 y) := by
    simp only [idxSet, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases h1 : k₁ ≤ x
    · simp only [h1, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      split_ifs with h2
      · have hxy : x ≤ n ∧ y ≤ n := ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hx),
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)⟩
        simp [E, coeff_jointCountPgf, hxy]
      · rfl
    · simp [h1]
  rw [hsum_xy]
  simp_rw [coeff_jointCountPgf_eq_sum_subset_pair]
  have hswap : ∀ x : ℕ,
      (∑ y ∈ (Finset.range (n + 1)).filter (fun y ↦ y < k₂),
        ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ = x),
          ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ = y),
            (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec) =
      ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ = x),
        ∑ y ∈ (Finset.range (n + 1)).filter (fun y ↦ y < k₂),
          ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ = y),
            (initDistVec μ₀ ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec :=
    fun x ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun S₁ _ ↦ ?_
    · ext S₁
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
        Finset.mem_powerset]
      refine ⟨fun ⟨x, ⟨_, h1⟩, hS₁, hx⟩ ↦ ⟨hS₁, hx ▸ h1⟩, fun ⟨hS₁, h1⟩ ↦ ?_⟩
      refine ⟨#S₁, ⟨Nat.lt_succ_of_le ?_, h1⟩, hS₁, rfl⟩
      calc
        #S₁ ≤ #(Finset.range n) := Finset.card_le_card hS₁
        _ = n := Finset.card_range n
    · rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext S₂
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
          Finset.mem_powerset]
        refine ⟨fun ⟨y, ⟨_, h2⟩, hS₂, hy⟩ ↦ ⟨hS₂, hy ▸ h2⟩, fun ⟨hS₂, h2⟩ ↦ ?_⟩
        refine ⟨#S₂, ⟨Nat.lt_succ_of_le ?_, h2⟩, hS₂, rfl⟩
        calc
          #S₂ ≤ #(Finset.range n) := Finset.card_le_card hS₂
          _ = n := Finset.card_range n
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun S₂ hS₁ hS₂ ↦ by
          simp only [Finset.mem_filter] at hS₁ hS₂
          exact hne (hS₁.2.symm.trans hS₂.2)
  · intro x₁ _ x₂ _ hne
    exact Finset.disjoint_left.mpr fun S₁ hS₁ hS₂ ↦ by
      simp only [Finset.mem_filter] at hS₁ hS₂
      exact hne (hS₁.2.symm.trans hS₂.2)

/-- **Proposition 2 (`\label{pro:dec}`, state `2`, standard initial state `Pr{X₀ = 0} = 1`)**:
`r²(n) = \sum_{S_1 : |S_1| ≤ n} \sum_{S_2 : |S_2| ≥ k_2}`
`\bm{\bar{1}} (\prod_{u=0}^{n-1} \bm{G}_{u, S_1, S_2}) \bm{1}`. -/
theorem stdSystemStateProb_two_eq_sum_subset_pair (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (k₁ k₂ n : ℕ) :
    systemStateProb (Measure.dirac 0) P k₁ k₂ n 2 =
      ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ #S₁ ≤ n),
        ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ k₂ ≤ #S₂),
          (stdInitRowVec ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec := by
  rw [systemStateProb_two_eq_sum_subset_pair (Measure.dirac 0) P k₁ k₂ n, initDistVec_dirac_zero]

/-- **Proposition 2 (`\label{pro:dec}`, state `1`, standard initial state `Pr{X₀ = 0} = 1`)**:
`r¹(n) = \sum_{S_1 : |S_1| ≥ k_1} \sum_{S_2 : |S_2| < k_2}`
`\bm{\bar{1}} (\prod_{u=0}^{n-1} \bm{G}_{u, S_1, S_2}) \bm{1}`. -/
theorem stdSystemStateProb_one_eq_sum_subset_pair (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (k₁ k₂ n : ℕ) :
    systemStateProb (Measure.dirac 0) P k₁ k₂ n 1 =
      ∑ S₁ ∈ (Finset.range n).powerset.filter (fun S₁ ↦ k₁ ≤ #S₁),
        ∑ S₂ ∈ (Finset.range n).powerset.filter (fun S₂ ↦ #S₂ < k₂),
          (stdInitRowVec ᵥ* matProd (decSubsetMatrix P S₁ S₂) n) ⬝ᵥ onesColVec := by
  rw [systemStateProb_one_eq_sum_subset_pair (Measure.dirac 0) P k₁ k₂ n, initDistVec_dirac_zero]

/-- **Proposition 2 (`\label{pro:dec}`, state `0`, standard initial state `Pr{X₀ = 0} = 1`)**:
`r⁰(n) = 1 - (r¹(n) + r²(n))` (Eq. (15)). -/
theorem stdSystemStateProb_zero_eq_sum_subset_pair (P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3))
    (k₁ k₂ n : ℕ) :
    systemStateProb (Measure.dirac 0) P k₁ k₂ n 0 =
      1 - (systemStateProb (Measure.dirac 0) P k₁ k₂ n 1 +
        systemStateProb (Measure.dirac 0) P k₁ k₂ n 2) := by
  have hsum := systemStateProb_zero_add_one_add_two (Measure.dirac 0) P k₁ k₂ n
  linarith

/-! ### 4. Homogeneous Markov Chain Specialization (Remark 2) -/

/-- **Remark 2 (homogeneous Markov dependent components)**: when `P_u = P₀` for all `u`,
`\Gamma(T_1, T_2) = \bm{\bar{1}} (\bm{H}(T_1, T_2))^n \bm{1}`. -/
theorem stdJointCountPgf_const_eq_pow (P₀ : Matrix.rowStochastic ℝ≥0 (Fin 3)) (n : ℕ) :
    stdJointCountPgf (fun _ ↦ P₀) n =
      ((fun a ↦ MvPolynomial.C (stdInitRowVec a)) ᵥ* (decStepMatrix P₀) ^ n) ⬝ᵥ (fun _ ↦ 1) := by
  rw [stdJointCountPgf_eq_matrix_prod, matProd_const]

/-- **Remark 2 (evaluated at `(t₁, t₂) : ℝ × ℝ`)**:
`\Gamma(t_1, t_2) = \bm{\bar{1}} (\bm{H}(t_1, t_2))^n \bm{1}`. -/
theorem eval_stdJointCountPgf_const_eq_pow (P₀ : Matrix.rowStochastic ℝ≥0 (Fin 3))
    (n : ℕ) (t₁ t₂ : ℝ) :
    MvPolynomial.eval ![t₁, t₂] (stdJointCountPgf (fun _ ↦ P₀) n) =
      (stdInitRowVec ᵥ* (decStepMatrixEval P₀ t₁ t₂) ^ n) ⬝ᵥ onesColVec := by
  rw [eval_stdJointCountPgf_eq_matrix_prod, matProd_const]

end Papers.arxiv_2501_09105
