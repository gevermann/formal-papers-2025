module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M. Hernandez-Suarez, Osval A.
   Montesinos-López, "Statistical comparison of Hidden Markov Models via Fragment Analysis",
   arXiv:2504.21046 (v1), https://arxiv.org/abs/2504.21046v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21046.Defs

/-!
# Kronecker and Triple-Kronecker Product Identities for Fragment Likelihoods

This module proves the Kronecker-product representations of expected fragment likelihoods and
fragment-difference moments from Sections 3.1 and 4 of Carlos M. Hernandez-Suarez and Osval A.
Montesinos-López, *Statistical Comparison of Hidden Markov Models via Fragment Analysis*
(`arXiv:2504.21046v1`).

## Main declarations

- `Papers.arxiv_2504_21046.kronVec_vecMul_kronecker`,
  `Papers.arxiv_2504_21046.kronVec_dotProduct_one`,
  `Papers.arxiv_2504_21046.kronecker_list_prod`,
  `Papers.arxiv_2504_21046.kroneckerForwardSum_pow_eq_sum`: mixed-product and power-expansion
  identities for Kronecker products of state vectors and forward step matrices.
- `Papers.arxiv_2504_21046.expectedFragmentLikelihood_eq_kroneckerForwardSum`,
  `Papers.arxiv_2504_21046.kroneckerForwardSum_eq_kroneckerTransitionWeight`,
  `Papers.arxiv_2504_21046.expectedFragmentLikelihood_eq_kroneckerTransitionWeight`: the
  Kronecker factorization of $\mu_j(r)$ and compressed transition matrix
  $\mathbf{W}_j = (\mathbf{P}_0 \otimes \mathbf{P}_j)\,
  \mathrm{Diag}(\mathrm{vec}(\mathbf{S}_j \mathbf{S}_0^\top))$
  from Equations `(3)` and `(4)`.
- `Papers.arxiv_2504_21046.sum_mul_mul_eq_tripleKronecker`,
  `Papers.arxiv_2504_21046.secondMomentDifference_eq_tripleKronecker`: triple Kronecker product
  formula for $\mu_{12}^{(2)}(r)$ in Section 4.
- `Papers.arxiv_2504_21046.varianceDifference_eq_sum_sq`,
  `Papers.arxiv_2504_21046.varianceDifference_nonneg`: central-moment identity and
  nonnegativity of $\sigma_{12}^2(r)$ from Equation `(6)`.

## Source correspondence

`HMM_fragments.tex` (`arXiv:2504.21046v1`):
- Section 3.1: `kronVec_vecMul_kronecker`,
  `kronVec_dotProduct_one`, `kronecker_list_prod`, `kroneckerForwardSum_pow_eq_sum`,
  `expectedFragmentLikelihood_eq_kroneckerForwardSum`,
  `kroneckerForwardSum_eq_kroneckerTransitionWeight`,
  `expectedFragmentLikelihood_eq_kroneckerTransitionWeight`.
- Section 4 (`\label{eq:variance}` and second-moment expansion):
  `sum_mul_mul_eq_tripleKronecker`, `secondMomentDifference_eq_tripleKronecker`,
  `varianceDifference_eq_sum_sq`, `varianceDifference_nonneg`.

## Formalization Notes

None.
-/

public section

open Matrix ProbabilityTheory
open scoped BigOperators Kronecker

namespace Papers.arxiv_2504_21046

section KroneckerAlgebra

variable {ι₀ ι₁ m₀ m₁ κ R : Type*}

/-- Mixed-product property $(u \otimes v)^\top (A \otimes B) = (u^\top A) \otimes (v^\top B)$
for Kronecker products of row vectors and matrices. -/
theorem kronVec_vecMul_kronecker [Fintype ι₀] [Fintype ι₁] [CommSemiring R]
    (u : ι₀ → R) (v : ι₁ → R) (A : Matrix ι₀ m₀ R) (B : Matrix ι₁ m₁ R) :
    kronVec u v ᵥ* (A ⊗ₖ B) = kronVec (u ᵥ* A) (v ᵥ* B) := by
  ext ⟨j₀, j₁⟩
  simp only [vecMul, dotProduct, kronVec_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  have hmul : ∀ (i₀ : ι₀) (i₁ : ι₁),
      (u i₀ * v i₁) * (A i₀ j₀ * B i₁ j₁) = (u i₀ * A i₀ j₀) * (v i₁ * B i₁ j₁) :=
    fun i₀ i₁ ↦ mul_mul_mul_comm (u i₀) (v i₁) (A i₀ j₀) (B i₁ j₁)
  simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Total-mass factorization
$(u \otimes v) \cdot \mathbf{1} = (u \cdot \mathbf{1})(v \cdot \mathbf{1})$
for the Kronecker product of two vectors. -/
theorem kronVec_dotProduct_one [Fintype ι₀] [Fintype ι₁] [NonAssocSemiring R]
    (u : ι₀ → R) (v : ι₁ → R) :
    kronVec u v ⬝ᵥ 1 = (u ⬝ᵥ 1) * (v ⬝ᵥ 1) := by
  simp only [dotProduct, Pi.one_apply, mul_one, kronVec_apply, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- Mixed-product property for finite ordered products of Kronecker matrices:
$\prod_{t < r} (A_t \otimes B_t) = (\prod_{t < r} A_t) \otimes (\prod_{t < r} B_t)$. -/
theorem kronecker_list_prod [Fintype ι₀] [Fintype ι₁] [DecidableEq ι₀] [DecidableEq ι₁]
    [CommSemiring R] (r : ℕ) (A : Fin r → Matrix ι₀ ι₀ R) (B : Fin r → Matrix ι₁ ι₁ R) :
    (List.ofFn fun t : Fin r ↦ A t ⊗ₖ B t).prod =
      (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun t ↦ A t.succ) (fun t ↦ B t.succ),
      ← Matrix.mul_kronecker_mul, ← List.prod_cons, ← List.ofFn_succ,
      ← List.prod_cons, ← List.ofFn_succ]

/-- Expansion of the $r$-th power of a finite sum $(\sum_{m \in \kappa} F(m))^r$ into a sum over
all length-$r$ sequences $s : \mathrm{Fin}\,r \to \kappa$ of ordered products
$\prod_{t < r} F(s_t)$. -/
private lemma sum_pow_eq_sum_pi {M : Type*} [Fintype κ] [Semiring M] (F : κ → M) :
    ∀ r : ℕ, (∑ m : κ, F m) ^ r = ∑ s : Fin r → κ, (List.ofFn fun t : Fin r ↦ F (s t)).prod
  | 0 => by
    simp
  | r + 1 => by
    rw [pow_succ, sum_pow_eq_sum_pi F r, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : (Fin (r + 1) → κ) ≃ (Fin r → κ) × κ :=
      { toFun := fun s ↦ (Fin.init s, s (Fin.last r))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun s ↦ Fin.snoc_init_self s
        right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp e.symm
      (fun s : Fin (r + 1) → κ ↦ (List.ofFn fun t : Fin (r + 1) ↦ F (s t)).prod),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [e, Equiv.coe_fn_symm_mk, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, Fin.snoc_castSucc, Fin.snoc_last]

/-- Expansion of $(\sum_{m \in \kappa} M_0(m) \otimes M_j(m))^r$ over all length-$r$ observation
sequences $s : \mathrm{Fin}\,r \to \kappa$. -/
theorem kroneckerForwardSum_pow_eq_sum [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    [DecidableEq ι₀] [DecidableEq ι₁] [Semiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R)
    (r : ℕ) :
    (kroneckerForwardSum P₀ S₀ Pⱼ Sⱼ) ^ r =
      ∑ s : Fin r → κ,
        (List.ofFn fun t : Fin r ↦
          hmmForwardStep P₀ S₀ (s t) ⊗ₖ hmmForwardStep Pⱼ Sⱼ (s t)).prod := by
  rw [kroneckerForwardSum_def]
  exact sum_pow_eq_sum_pi (fun m ↦ hmmForwardStep P₀ S₀ m ⊗ₖ hmmForwardStep Pⱼ Sⱼ m) r

/-- Expansion of $(\sum_{m \in \kappa} M_0(m) \otimes M_1(m) \otimes M_2(m))^r$ over all
length-$r$ observation sequences $s : \mathrm{Fin}\,r \to \kappa$. -/
private lemma tripleKroneckerForwardSum_pow_eq_sum {ι₂ : Type*}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂] [Semiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    (tripleKroneckerForwardSum P₀ S₀ P₁ S₁ P₂ S₂) ^ r =
      ∑ s : Fin r → κ,
        (List.ofFn fun t : Fin r ↦
          kronecker3 (hmmForwardStep P₀ S₀ (s t)) (hmmForwardStep P₁ S₁ (s t))
            (hmmForwardStep P₂ S₂ (s t))).prod := by
  rw [tripleKroneckerForwardSum_def]
  exact sum_pow_eq_sum_pi
    (fun m ↦ kronecker3 (hmmForwardStep P₀ S₀ m) (hmmForwardStep P₁ S₁ m) (hmmForwardStep P₂ S₂ m))
    r

end KroneckerAlgebra

section PairwiseKronecker

variable {ι₀ ι₁ κ R : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ] [CommSemiring R]

/-- **Kronecker product identity for expected fragment likelihood** (Equation `(3)`, first
equality):
$\mu_j(r) = (\pi_0 \otimes \pi_j)^\top
\bigl(\sum_{m \in \kappa} M_0(m) \otimes M_j(m)\bigr)^r \mathbf{1}$. -/
theorem expectedFragmentLikelihood_eq_kroneckerForwardSum
    [DecidableEq ι₀] [DecidableEq ι₁]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (πⱼ : ι₁ → R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R) (r : ℕ) :
    expectedFragmentLikelihood π₀ P₀ S₀ πⱼ Pⱼ Sⱼ r =
      (kronVec π₀ πⱼ ᵥ* (kroneckerForwardSum P₀ S₀ Pⱼ Sⱼ) ^ r) ⬝ᵥ 1 := by
  rw [kroneckerForwardSum_pow_eq_sum, Matrix.vecMul_sum, sum_dotProduct,
    expectedFragmentLikelihood_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [kronecker_list_prod r (fun t ↦ hmmForwardStep P₀ S₀ (s t))
      (fun t ↦ hmmForwardStep Pⱼ Sⱼ (s t)),
    kronVec_vecMul_kronecker, kronVec_dotProduct_one,
    ← hmmFragmentLikelihood_eq_vecMul_prod, ← hmmFragmentLikelihood_eq_vecMul_prod]

/-- **Compressed Kronecker transition matrix identity** (Equation `(4)`):
$\sum_{m \in \kappa} M_0(m) \otimes M_j(m) =
(P_0 \otimes P_j)\,\mathrm{Diag}(\mathrm{vec}(S_j S_0^\top))$. -/
theorem kroneckerForwardSum_eq_kroneckerTransitionWeight
    [DecidableEq ι₀] [DecidableEq ι₁]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R) :
    kroneckerForwardSum P₀ S₀ Pⱼ Sⱼ = kroneckerTransitionWeight P₀ S₀ Pⱼ Sⱼ := by
  ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩
  rw [kroneckerForwardSum_def, kroneckerTransitionWeight_def, Matrix.sum_apply,
    Matrix.mul_diagonal, Matrix.kronecker_apply, emissionOverlapGram_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.kronecker_apply, hmmForwardStep_apply]
  rw [mul_mul_mul_comm, mul_comm (S₀ j₀ m)]

/-- **Compressed Kronecker formula for expected fragment likelihood** (Equation `(3)`, second
equality):
$\mu_j(r) = (\pi_0 \otimes \pi_j)^\top W_j^r \mathbf{1}$. -/
theorem expectedFragmentLikelihood_eq_kroneckerTransitionWeight
    [DecidableEq ι₀] [DecidableEq ι₁]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (πⱼ : ι₁ → R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R) (r : ℕ) :
    expectedFragmentLikelihood π₀ P₀ S₀ πⱼ Pⱼ Sⱼ r =
      (kronVec π₀ πⱼ ᵥ* (kroneckerTransitionWeight P₀ S₀ Pⱼ Sⱼ) ^ r) ⬝ᵥ 1 := by
  rw [expectedFragmentLikelihood_eq_kroneckerForwardSum,
    kroneckerForwardSum_eq_kroneckerTransitionWeight]

end PairwiseKronecker

section TripleKroneckerAndVariance

variable {ι₀ ι₁ ι₂ κ R : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ]

/-- **Triple Kronecker product trilinear likelihood sum** (Section 4):
$\sum_{s \in \kappa^r} l_0(s)\,l_1(s)\,l_2(s) = (\pi_0 \otimes \pi_1 \otimes \pi_2)^\top
\bigl(\sum_{m \in \kappa} M_0(m) \otimes M_1(m) \otimes M_2(m)\bigr)^r \mathbf{1}$. -/
theorem sum_mul_mul_eq_tripleKronecker [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    [CommSemiring R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    ∑ s : Fin r → κ,
      hmmFragmentLikelihood π₀ P₀ S₀ r s *
        hmmFragmentLikelihood π₁ P₁ S₁ r s *
        hmmFragmentLikelihood π₂ P₂ S₂ r s =
      (kronVec3 π₀ π₁ π₂ ᵥ* (tripleKroneckerForwardSum P₀ S₀ P₁ S₁ P₂ S₂) ^ r) ⬝ᵥ 1 := by
  rw [tripleKroneckerForwardSum_pow_eq_sum, Matrix.vecMul_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [kronecker3_def]
  rw [kronecker_list_prod r
      (fun t ↦ hmmForwardStep P₀ S₀ (s t) ⊗ₖ hmmForwardStep P₁ S₁ (s t))
      (fun t ↦ hmmForwardStep P₂ S₂ (s t)),
    kronecker_list_prod r (fun t ↦ hmmForwardStep P₀ S₀ (s t))
      (fun t ↦ hmmForwardStep P₁ S₁ (s t)),
    kronVec3_def, kronVec_vecMul_kronecker, kronVec_vecMul_kronecker,
    kronVec_dotProduct_one, kronVec_dotProduct_one,
    ← hmmFragmentLikelihood_eq_vecMul_prod, ← hmmFragmentLikelihood_eq_vecMul_prod,
    ← hmmFragmentLikelihood_eq_vecMul_prod]

/-- **Triple Kronecker expansion of the raw second moment** $\mu_{12}^{(2)}(r)$ (Section 4):
$\mu_{12}^{(2)}(r)$ equals the alternating sum of the three triple-Kronecker forward products
associated with $(1, 1)$, $(1, 2)$, and $(2, 2)$. -/
theorem secondMomentDifference_eq_tripleKronecker [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    secondMomentDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r =
      (kronVec3 π₀ π₁ π₁ ᵥ* (tripleKroneckerForwardSum P₀ S₀ P₁ S₁ P₁ S₁) ^ r) ⬝ᵥ 1 -
        2 * ((kronVec3 π₀ π₁ π₂ ᵥ* (tripleKroneckerForwardSum P₀ S₀ P₁ S₁ P₂ S₂) ^ r) ⬝ᵥ 1) +
        (kronVec3 π₀ π₂ π₂ ᵥ* (tripleKroneckerForwardSum P₀ S₀ P₂ S₂ P₂ S₂) ^ r) ⬝ᵥ 1 := by
  rw [secondMomentDifference_def, ← sum_mul_mul_eq_tripleKronecker,
    ← sum_mul_mul_eq_tripleKronecker, ← sum_mul_mul_eq_tripleKronecker,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- **Triple Kronecker formula for the fragment-difference variance** $\sigma_{12}^2(r)$
(Section 4, Equation `(6)`): $\sigma_{12}^2(r) = \mu_{12}^{(2)}(r) - (\mu_1(r) - \mu_2(r))^2$
expressed in terms of triple and pairwise Kronecker forward operators. -/
theorem varianceDifference_eq_tripleKronecker [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r =
      (kronVec3 π₀ π₁ π₁ ᵥ* (tripleKroneckerForwardSum P₀ S₀ P₁ S₁ P₁ S₁) ^ r) ⬝ᵥ 1 -
        2 * ((kronVec3 π₀ π₁ π₂ ᵥ* (tripleKroneckerForwardSum P₀ S₀ P₁ S₁ P₂ S₂) ^ r) ⬝ᵥ 1) +
        (kronVec3 π₀ π₂ π₂ ᵥ* (tripleKroneckerForwardSum P₀ S₀ P₂ S₂ P₂ S₂) ^ r) ⬝ᵥ 1 -
        ((kronVec π₀ π₁ ᵥ* (kroneckerForwardSum P₀ S₀ P₁ S₁) ^ r) ⬝ᵥ 1 -
          (kronVec π₀ π₂ ᵥ* (kroneckerForwardSum P₀ S₀ P₂ S₂) ^ r) ⬝ᵥ 1) ^ 2 := by
  rw [varianceDifference_def, secondMomentDifference_eq_tripleKronecker, meanDifference_def,
    expectedFragmentLikelihood_eq_kroneckerForwardSum,
    expectedFragmentLikelihood_eq_kroneckerForwardSum]

/-- **Central-moment variance identity** (Equation `(6)`): when
$\sum_{s \in \kappa^r} l_0(s) = 1$,
$\sigma_{12}^2(r) = \sum_{s \in \kappa^r} l_0(s)\,(l_1(s) - l_2(s) - \mu_{12}(r))^2$. -/
theorem varianceDifference_eq_sum_sq [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ)
    (hsum0 : ∑ s : Fin r → κ, hmmFragmentLikelihood π₀ P₀ S₀ r s = 1) :
    varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r =
      ∑ s : Fin r → κ,
        hmmFragmentLikelihood π₀ P₀ S₀ r s *
          (hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s -
            meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r) ^ 2 := by
  set μ := meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  have hmean :
      ∑ s : Fin r → κ,
        hmmFragmentLikelihood π₀ P₀ S₀ r s *
          (hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s) = μ := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← expectedFragmentLikelihood_def, ← expectedFragmentLikelihood_def,
      ← meanDifference_def]
  have hexpand : ∀ s : Fin r → κ,
      hmmFragmentLikelihood π₀ P₀ S₀ r s *
        (hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s - μ) ^ 2 =
      hmmFragmentLikelihood π₀ P₀ S₀ r s *
        (hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s) ^ 2 -
        2 * μ *
          (hmmFragmentLikelihood π₀ P₀ S₀ r s *
            (hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s)) +
        μ ^ 2 * hmmFragmentLikelihood π₀ P₀ S₀ r s := fun s ↦ by
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← secondMomentDifference_def, hmean, hsum0, mul_one, varianceDifference_def]
  ring

/-- **Nonnegativity of the fragment-difference variance** $\sigma_{12}^2(r) \ge 0$ when
$(\pi_0, P_0, S_0)$ has nonnegative initial distribution summing to $1$ and row-stochastic
transition and emission matrices. -/
theorem varianceDifference_nonneg [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {π₀ : ι₀ → R} {P₀ : Matrix ι₀ ι₀ R} {S₀ : Matrix ι₀ κ R}
    (hπ₀0 : ∀ i, 0 ≤ π₀ i) (hπ₀1 : ∑ i, π₀ i = 1)
    (hP₀ : IsStochasticMatrix P₀) (hS₀ : IsStochasticMatrix S₀)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    0 ≤ varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r := by
  rw [varianceDifference_eq_sum_sq π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
    (sum_hmmFragmentLikelihood_eq_one hπ₀1 hP₀ hS₀ r)]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hmmFragmentLikelihood_nonneg hπ₀0 hP₀ hS₀ r s) (sq_nonneg _)

/-- Vanishing of the fragment-difference variance $\sigma_{11}^2(r) = 0$ when comparing identical
candidate models $(\pi_1, P_1, S_1)$ and $(\pi_1, P_1, S_1)$. -/
theorem varianceDifference_self_eq_zero [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R) (r : ℕ) :
    varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₁ P₁ S₁ r = 0 := by
  simp [varianceDifference_def, secondMomentDifference_def, meanDifference_def]

end TripleKroneckerAndVariance

end Papers.arxiv_2504_21046
