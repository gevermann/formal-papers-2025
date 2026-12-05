module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import TauCeti.Probability.ProbabilityMassFunction.Finite
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Finite Discounted MDPs, Bellman Operators, Visitation Measures, and Performance Difference

Section 2.1 preliminaries for *Policy Mirror Descent with Temporal Difference Learning: Sample
Complexity under Online Markov Data* (`arXiv:2512.24056v1`), built directly on
`PaperLib.Probability.Decision.MarkovDecisionProcess.Basic` and
`PaperLib.Probability.MarkovChain.FiniteMixing`.

## Main declarations

- `FiniteMDP`: discounted finite-state, finite-action MDP with rewards in `[0, 1]` and discount
  `γ ∈ [0, 1)`.
- `matInfNorm`, `vecL1Norm`: $\ell_\infty$ operator matrix norm and $\ell_1$ vector norm with
  submultiplicativity and Hölder duality bounds.
- `stateTransitionMatrix`, `stateActionTransitionMatrix`, `bellmanVOp`, `bellmanQOp`,
  `optBellmanQOp`, `policyV`, `policyQ`, `optV`, `optQ`, `IsOptimalPolicy`.
- `stateVisitation`, `stateActionVisitation`, `perfDiffV`, `perfDiffQ`, `norm_policyQ_sub_le`.

## Source correspondence

- `manuscript.tex`:
  - Eq. `\label{eq:bounded-policy-values}`: `policyV_nonneg`, `policyV_le_optV`,
    `optV_le_inv_one_sub`, `policyQ_nonneg`, `policyQ_le_optQ`, `optQ_le_inv_one_sub`.
  - Lemma `\label{lem:pdl}`: `perfDiffV`, `perfDiffQ`.
  - Lemma `\label{lem:Lip:Q-value}`: `norm_policyQ_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators Matrix NNReal Topology
open Finset ProbabilityTheory

/-! ### 1. Finite-Dimensional $\ell_1$ and $\ell_\infty$ Norms -/

section Norms

/-- The $\ell_1$ norm $\sum_i |v_i|$ on a finite index type `I`. -/
def vecL1Norm {I : Type*} [Fintype I] (v : I → ℝ) : ℝ := ∑ i : I, |v i|

lemma vecL1Norm_def {I : Type*} [Fintype I] (v : I → ℝ) :
    vecL1Norm v = ∑ i : I, |v i| := rfl

lemma vecL1Norm_nonneg {I : Type*} [Fintype I] (v : I → ℝ) : 0 ≤ vecL1Norm v :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
lemma vecL1Norm_zero {I : Type*} [Fintype I] : vecL1Norm (0 : I → ℝ) = 0 := by
  simp [vecL1Norm]

lemma vecL1Norm_add_le {I : Type*} [Fintype I] (u v : I → ℝ) :
    vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v := by
  simp only [vecL1Norm, Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ abs_add_le _ _

lemma vecL1Norm_sub_le {I : Type*} [Fintype I] (u v : I → ℝ) :
    vecL1Norm (u - v) ≤ vecL1Norm u + vecL1Norm v := by
  simpa [sub_eq_add_neg, vecL1Norm] using vecL1Norm_add_le u (-v)

lemma abs_dotProduct_le_vecL1Norm_mul_norm {I : Type*} [Fintype I]
    (u v : I → ℝ) : |dotProduct u v| ≤ vecL1Norm u * ‖v‖ := by
  calc |dotProduct u v|
      = |∑ i, u i * v i| := rfl
    _ ≤ ∑ i, |u i * v i| := abs_sum_le_sum_abs _ _
    _ = ∑ i, |u i| * |v i| := by simp_rw [abs_mul]
    _ ≤ ∑ i, |u i| * ‖v‖ := by
        refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    _ = vecL1Norm u * ‖v‖ := by rw [← sum_mul, vecL1Norm]

/-- The induced $\ell_\infty$ matrix norm $\max_i \sum_j |A_{ij}|$. -/
def matInfNorm {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] (A : Matrix I J ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i ↦ ∑ j : J, |A i j|)

lemma matInfNorm_def {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] (A : Matrix I J ℝ) :
    matInfNorm A = univ.sup' univ_nonempty (fun i ↦ ∑ j : J, |A i j|) := rfl

lemma row_sum_abs_le_matInfNorm {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (A : Matrix I J ℝ) (i : I) : ∑ j : J, |A i j| ≤ matInfNorm A :=
  le_sup' (fun k ↦ ∑ j : J, |A k j|) (mem_univ i)

lemma matInfNorm_nonneg {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (A : Matrix I J ℝ) : 0 ≤ matInfNorm A := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact (sum_nonneg fun _ _ ↦ abs_nonneg _).trans (row_sum_abs_le_matInfNorm A i₀)

lemma matInfNorm_le_iff {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    {A : Matrix I J ℝ} {c : ℝ} :
    matInfNorm A ≤ c ↔ ∀ i : I, ∑ j : J, |A i j| ≤ c :=
  ⟨fun h i ↦ (row_sum_abs_le_matInfNorm A i).trans h,
   fun h ↦ sup'_le univ_nonempty _ fun i _ ↦ h i⟩

lemma matInfNorm_add_le {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (A B : Matrix I J ℝ) : matInfNorm (A + B) ≤ matInfNorm A + matInfNorm B := by
  rw [matInfNorm_le_iff]
  intro i
  calc ∑ j, |(A + B) i j|
      ≤ ∑ j, (|A i j| + |B i j|) := sum_le_sum fun j _ ↦ abs_add_le _ _
    _ = ∑ j, |A i j| + ∑ j, |B i j| := sum_add_distrib
    _ ≤ matInfNorm A + matInfNorm B :=
        add_le_add (row_sum_abs_le_matInfNorm A i) (row_sum_abs_le_matInfNorm B i)

lemma matInfNorm_sub_le {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (A B : Matrix I J ℝ) : matInfNorm (A - B) ≤ matInfNorm A + matInfNorm B := by
  rw [sub_eq_add_neg]
  refine (matInfNorm_add_le A (-B)).trans_eq ?_
  congr 1
  simp [matInfNorm]

lemma matInfNorm_smul {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (c : ℝ) (A : Matrix I J ℝ) : matInfNorm (c • A) = |c| * matInfNorm A := by
  classical
  refine le_antisymm ?_ ?_
  · rw [matInfNorm_le_iff]
    intro i
    simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (row_sum_abs_le_matInfNorm A i) (abs_nonneg c)
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ ∑ j : J, |A i j|)
    calc |c| * matInfNorm A
        = |c| * ∑ j : J, |A i₀ j| := by rw [matInfNorm_def, hi₀]
      _ = ∑ j : J, |(c • A) i₀ j| := by
          simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]
      _ ≤ matInfNorm (c • A) := row_sum_abs_le_matInfNorm (c • A) i₀

lemma norm_mulVec_le_matInfNorm {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (A : Matrix I J ℝ) (v : J → ℝ) : ‖A *ᵥ v‖ ≤ matInfNorm A * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matInfNorm_nonneg A) (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec]
  calc |dotProduct (A i) v|
      ≤ vecL1Norm (A i) * ‖v‖ := abs_dotProduct_le_vecL1Norm_mul_norm _ _
    _ ≤ matInfNorm A * ‖v‖ :=
        mul_le_mul_of_nonneg_right (row_sum_abs_le_matInfNorm A i) (norm_nonneg v)

lemma vecL1Norm_transpose_mulVec_le {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (A : Matrix I J ℝ) (u : I → ℝ) : vecL1Norm (Aᵀ *ᵥ u) ≤ matInfNorm A * vecL1Norm u := by
  simp only [vecL1Norm, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ j : J, |∑ i : I, A i j * u i|
      ≤ ∑ j : J, ∑ i : I, |A i j| * |u i| :=
        sum_le_sum fun j _ ↦ (abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul])
    _ = ∑ i : I, |u i| * ∑ j : J, |A i j| := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ mul_comm _ _
    _ ≤ ∑ i : I, |u i| * matInfNorm A :=
        sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (row_sum_abs_le_matInfNorm A i) (abs_nonneg _)
    _ = matInfNorm A * ∑ i : I, |u i| := by rw [← sum_mul, mul_comm]

lemma matInfNorm_mul_le {I J K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype K] (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B := by
  rw [matInfNorm_le_iff]
  intro i
  calc ∑ k : K, |(A * B) i k|
      = ∑ k : K, |∑ j : J, A i j * B j k| := by simp [Matrix.mul_apply]
    _ ≤ ∑ k : K, ∑ j : J, |A i j| * |B j k| :=
        sum_le_sum fun k _ ↦ (abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul])
    _ = ∑ j : J, |A i j| * ∑ k : K, |B j k| := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ (mul_sum ..).symm
    _ ≤ ∑ j : J, |A i j| * matInfNorm B :=
        sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (row_sum_abs_le_matInfNorm B j) (abs_nonneg _)
    _ = (∑ j : J, |A i j|) * matInfNorm B := (sum_mul ..).symm
    _ ≤ matInfNorm A * matInfNorm B :=
        mul_le_mul_of_nonneg_right (row_sum_abs_le_matInfNorm A i) (matInfNorm_nonneg B)

lemma matInfNorm_one {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] :
    matInfNorm (1 : Matrix I I ℝ) = 1 := by
  have hrow : ∀ i : I, ∑ j : I, |(1 : Matrix I I ℝ) i j| = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (mem_univ i) hi
  refine le_antisymm (matInfNorm_le_iff.mpr fun i ↦ (hrow i).le) ?_
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact (hrow i₀).symm.trans_le (row_sum_abs_le_matInfNorm (1 : Matrix I I ℝ) i₀)

lemma matInfNorm_pow_le {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (A : Matrix I I ℝ) (k : ℕ) : matInfNorm (A ^ k) ≤ (matInfNorm A) ^ k := by
  induction k with
  | zero => simp [matInfNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (matInfNorm_mul_le (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (matInfNorm_nonneg A))

lemma matInfNorm_of_isStochasticMatrix {I : Type*} [Fintype I] [Nonempty I]
    {P : Matrix I I ℝ} (hP : IsStochasticMatrix P) : matInfNorm P = 1 := by
  refine le_antisymm (matInfNorm_le_iff.mpr fun i ↦ ?_) ?_
  · simp_rw [abs_of_nonneg (hP.nonneg i _), hP.row_sum i, le_rfl]
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    have h := row_sum_abs_le_matInfNorm P i₀
    simp_rw [abs_of_nonneg (hP.nonneg i₀ _), hP.row_sum i₀] at h
    exact h

end Norms

/-! ### 2. Finite Discounted MDPs and Policies -/

/-- A finite-state, finite-action discounted Markov Decision Process $(\mathcal{S}, \mathcal{A},
P, r, \gamma)$ with rewards $r(s, a) \in [0, 1]$ and discount factor $\gamma \in [0, 1)$. -/
structure FiniteMDP (S A : Type*) where
  /-- State transition probability mass function $P(\cdot \mid s, a)$. -/
  P : S → A → PMF S
  /-- Reward function $r(s, a) \in [0, 1]$. -/
  r : S → A → ℝ
  /-- Discount factor $\gamma \in [0, 1)$. -/
  γ : ℝ
  /-- Nonnegativity of rewards $r(s, a) \ge 0$. -/
  r_nonneg : ∀ s a, 0 ≤ r s a
  /-- Upper bound $r(s, a) \le 1$. -/
  r_le_one : ∀ s a, r s a ≤ 1
  /-- Nonnegativity of the discount factor $\gamma \ge 0$. -/
  gamma_nonneg : 0 ≤ γ
  /-- Strict discount contraction condition $\gamma < 1$. -/
  gamma_lt_one : γ < 1

section PolicyProbDefs

variable {S A : Type*}

/-- Probability matrix entry $\pi(a \mid s) \in \mathbb{R}$ of a randomized stationary policy
$\pi : S \to \mathrm{PMF}(A)$. -/
noncomputable def policyProb (π : S → PMF A) (sa : S × A) : ℝ := (π sa.1 sa.2).toReal

lemma policyProb_def (π : S → PMF A) (sa : S × A) :
    policyProb π sa = (π sa.1 sa.2).toReal := rfl

@[simp, grind =]
lemma policyProb_apply (π : S → PMF A) (s : S) (a : A) :
    policyProb π (s, a) = (π s a).toReal := rfl

lemma policyProb_nonneg (π : S → PMF A) (sa : S × A) : 0 ≤ policyProb π sa :=
  ENNReal.toReal_nonneg

lemma policyProb_le_one (π : S → PMF A) (sa : S × A) : policyProb π sa ≤ 1 := by
  rw [policyProb_apply]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((π sa.1).coe_le_one sa.2)

lemma sum_policyProb [Fintype A] (π : S → PMF A) (s : S) : ∑ a : A, policyProb π (s, a) = 1 := by
  simp [policyProb, PMF.sum_toReal_eq_one]

/-- State transition matrix
$P^\pi_{\mathcal{S}}(s, s') = \sum_{a \in A} \pi(a \mid s) P(s' \mid s, a)$. -/
noncomputable def stateTransitionMatrix [Fintype A] (M : FiniteMDP S A) (π : S → PMF A) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (M.P s a s').toReal

lemma stateTransitionMatrix_def [Fintype A] (M : FiniteMDP S A) (π : S → PMF A) :
    stateTransitionMatrix M π =
      Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (M.P s a s').toReal := rfl

@[simp, grind =]
lemma stateTransitionMatrix_apply [Fintype A] (M : FiniteMDP S A) (π : S → PMF A) (s s' : S) :
    stateTransitionMatrix M π s s' = ∑ a : A, (π s a).toReal * (M.P s a s').toReal := rfl

lemma isStochasticMatrix_stateTransitionMatrix [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → PMF A) :
    IsStochasticMatrix (stateTransitionMatrix M π) := by
  refine ⟨fun s s' ↦ sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    fun s ↦ ?_⟩
  simp_rw [stateTransitionMatrix_apply]
  rw [sum_comm]
  simp_rw [← mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]

/-- State-action transition matrix $P^\pi_{\mathcal{S}\times\mathcal{A}}((s,a), (s',a')) =
P(s' \mid s, a) \pi(a' \mid s')$. -/
noncomputable def stateActionTransitionMatrix (M : FiniteMDP S A) (π : S → PMF A) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ (M.P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal

lemma stateActionTransitionMatrix_def (M : FiniteMDP S A) (π : S → PMF A) :
    stateActionTransitionMatrix M π =
      Matrix.of fun sa sa' ↦ (M.P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal := rfl

@[simp, grind =]
lemma stateActionTransitionMatrix_apply (M : FiniteMDP S A) (π : S → PMF A) (sa sa' : S × A) :
    stateActionTransitionMatrix M π sa sa' =
      (M.P sa.1 sa.2 sa'.1).toReal * (π sa'.1 sa'.2).toReal := rfl

lemma isStochasticMatrix_stateActionTransitionMatrix [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → PMF A) :
    IsStochasticMatrix (stateActionTransitionMatrix M π) := by
  refine ⟨fun sa sa' ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun sa ↦ ?_⟩
  simp_rw [stateActionTransitionMatrix_apply, Fintype.sum_prod_type, ← mul_sum,
    PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]

lemma matInfNorm_stateActionTransitionMatrix_sub_le [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] (M : FiniteMDP S A) (π π' : S → PMF A) :
    matInfNorm (stateActionTransitionMatrix M π - stateActionTransitionMatrix M π') ≤
      (Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖ := by
  rw [matInfNorm_le_iff]
  rintro ⟨s, a⟩
  simp only [Matrix.sub_apply, stateActionTransitionMatrix_apply, Fintype.sum_prod_type]
  calc ∑ s' : S, ∑ a' : A, |(M.P s a s').toReal * (π s' a').toReal -
          (M.P s a s').toReal * (π' s' a').toReal|
      = ∑ s' : S, (M.P s a s').toReal * ∑ a' : A, |(π s' a').toReal - (π' s' a').toReal| := by
        refine sum_congr rfl fun s' _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun a' _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, (M.P s a s').toReal *
          ((Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖) := by
        refine sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc ∑ a' : A, |(π s' a').toReal - (π' s' a').toReal|
            ≤ ∑ _a' : A, ‖policyProb π - policyProb π'‖ := by
              refine sum_le_sum fun a' _ ↦ ?_
              simpa [Real.norm_eq_abs, policyProb] using
                norm_le_pi_norm (policyProb π - policyProb π') (s', a')
          _ = (Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖ := by
              simp [sum_const, nsmul_eq_mul]
    _ = (Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖ := by
        rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul]

end PolicyProbDefs

section BellmanAndValueDefs

variable {S A : Type*} [Fintype S] [Fintype A]

/-- State Bellman operator $\mathcal{T}^\pi$ on $S \to \mathbb{R}$, delegating directly to
`ProbabilityTheory.randPolicyBellmanOp`. -/
noncomputable def bellmanVOp (M : FiniteMDP S A) (π : S → PMF A) (V : S → ℝ) : S → ℝ :=
  randPolicyBellmanOp M.P M.r M.γ π V

lemma bellmanVOp_def (M : FiniteMDP S A) (π : S → PMF A) (V : S → ℝ) :
    bellmanVOp M π V = randPolicyBellmanOp M.P M.r M.γ π V := rfl

@[simp, grind =]
lemma bellmanVOp_apply (M : FiniteMDP S A) (π : S → PMF A) (V : S → ℝ) (s : S) :
    bellmanVOp M π V s =
      ∑ a : A, (π s a).toReal * (M.r s a + M.γ * ∑ s' : S, (M.P s a s').toReal * V s') := by
  rw [bellmanVOp, randPolicyBellmanOp_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [bellmanActionVal_def]

/-- State-action Bellman evaluation operator $\mathcal{F}^\pi$ on $S \times A \to \mathbb{R}$:
$[\mathcal{F}^\pi Q](s, a) = r(s, a) + \gamma \sum_{s', a'} P(s' \mid s, a) \pi(a' \mid s')
Q(s', a')$. -/
noncomputable def bellmanQOp (M : FiniteMDP S A) (π : S → PMF A) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
    ∑ a' : A, (π s' a').toReal * Q (s', a')

lemma bellmanQOp_def (M : FiniteMDP S A) (π : S → PMF A) (Q : S × A → ℝ) :
    bellmanQOp M π Q = fun sa ↦ M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
      ∑ a' : A, (π s' a').toReal * Q (s', a') := rfl

@[simp, grind =]
lemma bellmanQOp_apply (M : FiniteMDP S A) (π : S → PMF A) (Q : S × A → ℝ) (sa : S × A) :
    bellmanQOp M π Q sa = M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
      ∑ a' : A, (π s' a').toReal * Q (s', a') := rfl

lemma bellmanQOp_eq_add_mulVec (M : FiniteMDP S A) (π : S → PMF A) (Q : S × A → ℝ) :
    bellmanQOp M π Q =
      (fun sa ↦ M.r sa.1 sa.2) + M.γ • (stateActionTransitionMatrix M π *ᵥ Q) := by
  ext ⟨s, a⟩
  simp only [bellmanQOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, stateActionTransitionMatrix_apply]
  congr 2
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun a' _ ↦ ?_
  ring

lemma bellmanQOp_sub_eq_mulVec (M : FiniteMDP S A) (π : S → PMF A) (Q₁ Q₂ : S × A → ℝ) :
    bellmanQOp M π Q₁ - bellmanQOp M π Q₂ =
      M.γ • (stateActionTransitionMatrix M π *ᵥ (Q₁ - Q₂)) := by
  ext sa
  simp only [Pi.sub_apply, bellmanQOp_eq_add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_sub]
  ring

lemma norm_bellmanQOp_sub_le [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π : S → PMF A) (Q₁ Q₂ : S × A → ℝ) :
    ‖bellmanQOp M π Q₁ - bellmanQOp M π Q₂‖ ≤ M.γ * ‖Q₁ - Q₂‖ := by
  rw [bellmanQOp_sub_eq_mulVec, norm_smul, Real.norm_of_nonneg M.gamma_nonneg]
  calc M.γ * ‖stateActionTransitionMatrix M π *ᵥ (Q₁ - Q₂)‖
      ≤ M.γ * (matInfNorm (stateActionTransitionMatrix M π) * ‖Q₁ - Q₂‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le_matInfNorm _ _) M.gamma_nonneg
    _ = M.γ * ‖Q₁ - Q₂‖ := by
        rw [matInfNorm_of_isStochasticMatrix (isStochasticMatrix_stateActionTransitionMatrix M π),
          one_mul]

/-- Optimal state-action Bellman operator $\mathcal{F}$ on $S \times A \to \mathbb{R}$:
$[\mathcal{F} Q](s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \max_{a'} Q(s', a')$. -/
noncomputable def optBellmanQOp [Nonempty A] (M : FiniteMDP S A) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
    univ.sup' univ_nonempty (fun a' : A ↦ Q (s', a'))

lemma optBellmanQOp_def [Nonempty A] (M : FiniteMDP S A) (Q : S × A → ℝ) :
    optBellmanQOp M Q = fun sa ↦ M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
      univ.sup' univ_nonempty (fun a' : A ↦ Q (s', a')) := rfl

@[simp, grind =]
lemma optBellmanQOp_apply [Nonempty A] (M : FiniteMDP S A) (Q : S × A → ℝ) (sa : S × A) :
    optBellmanQOp M Q sa = M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
      univ.sup' univ_nonempty (fun a' : A ↦ Q (s', a')) := rfl

lemma bellmanQOp_le_optBellmanQOp [Nonempty A]
    (M : FiniteMDP S A) (π : S → PMF A) (Q : S × A → ℝ) :
    bellmanQOp M π Q ≤ optBellmanQOp M Q := by
  intro ⟨s, a⟩
  simp only [bellmanQOp_apply, optBellmanQOp_apply]
  have hinner : ∀ s' : S,
      ∑ a' : A, (π s' a').toReal * Q (s', a') ≤
        univ.sup' univ_nonempty (fun b : A ↦ Q (s', b)) := fun s' ↦ by
    calc ∑ a' : A, (π s' a').toReal * Q (s', a')
        ≤ ∑ a' : A, (π s' a').toReal * univ.sup' univ_nonempty (fun b : A ↦ Q (s', b)) :=
          sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
            (le_sup' (fun b : A ↦ Q (s', b)) (mem_univ a')) ENNReal.toReal_nonneg
      _ = univ.sup' univ_nonempty (fun b : A ↦ Q (s', b)) := by
          rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsum :
      ∑ s' : S, (M.P s a s').toReal * ∑ a' : A, (π s' a').toReal * Q (s', a') ≤
        ∑ s' : S, (M.P s a s').toReal * univ.sup' univ_nonempty (fun b : A ↦ Q (s', b)) :=
    sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hinner s') ENNReal.toReal_nonneg
  have hmul :
      M.γ * ∑ s' : S, (M.P s a s').toReal * ∑ a' : A, (π s' a').toReal * Q (s', a') ≤
        M.γ * ∑ s' : S, (M.P s a s').toReal * univ.sup' univ_nonempty (fun b : A ↦ Q (s', b)) :=
    mul_le_mul_of_nonneg_left hsum M.gamma_nonneg
  linarith

lemma norm_optBellmanQOp_sub_le [Nonempty A] (M : FiniteMDP S A) (Q₁ Q₂ : S × A → ℝ) :
    ‖optBellmanQOp M Q₁ - optBellmanQOp M Q₂‖ ≤ M.γ * ‖Q₁ - Q₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.gamma_nonneg (norm_nonneg _))]
  intro ⟨s, a⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, optBellmanQOp_apply, optBellmanQOp_apply]
  have hsub : M.r s a + M.γ * ∑ s', (M.P s a s').toReal * univ.sup' univ_nonempty (Q₁ ⟨s', ·⟩) -
      (M.r s a + M.γ * ∑ s', (M.P s a s').toReal * univ.sup' univ_nonempty (Q₂ ⟨s', ·⟩)) =
      M.γ * ∑ s', (M.P s a s').toReal *
        (univ.sup' univ_nonempty (Q₁ ⟨s', ·⟩) - univ.sup' univ_nonempty (Q₂ ⟨s', ·⟩)) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl fun s' _ ↦ (mul_sub ..).symm
  rw [hsub, abs_mul, abs_of_nonneg M.gamma_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.gamma_nonneg
  calc |∑ s', (M.P s a s').toReal *
          (univ.sup' univ_nonempty (Q₁ ⟨s', ·⟩) - univ.sup' univ_nonempty (Q₂ ⟨s', ·⟩))|
      ≤ ∑ s', (M.P s a s').toReal *
          |univ.sup' univ_nonempty (Q₁ ⟨s', ·⟩) - univ.sup' univ_nonempty (Q₂ ⟨s', ·⟩)| := by
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        exact sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s', (M.P s a s').toReal * ‖Q₁ - Q₂‖ := by
        refine sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [abs_sub_le_iff]
        constructor
        · rw [sub_le_iff_le_add]
          refine sup'_le univ_nonempty _ fun a' _ ↦ ?_
          have h1 : Q₁ (s', a') - Q₂ (s', a') ≤ ‖Q₁ - Q₂‖ :=
            (le_abs_self _).trans (by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q₁ - Q₂) (s', a'))
          linarith [le_sup' (fun b : A ↦ Q₂ (s', b)) (mem_univ a')]
        · rw [sub_le_iff_le_add]
          refine sup'_le univ_nonempty _ fun a' _ ↦ ?_
          have h1 : Q₂ (s', a') - Q₁ (s', a') ≤ ‖Q₁ - Q₂‖ :=
            (le_abs_self _).trans (by
              rw [abs_sub_comm]
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q₁ - Q₂) (s', a'))
          linarith [le_sup' (fun b : A ↦ Q₁ (s', b)) (mem_univ a')]
    _ = ‖Q₁ - Q₂‖ := by rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- State value function $V^\pi : S \to \mathbb{R}$ induced by policy $\pi$. -/
noncomputable def policyV (M : FiniteMDP S A) (π : S → PMF A) : S → ℝ :=
  randPolicyValue M.P M.r (γ := M.γ) M.gamma_nonneg M.gamma_lt_one π

lemma policyV_def (M : FiniteMDP S A) (π : S → PMF A) :
    policyV M π = randPolicyValue M.P M.r (γ := M.γ) M.gamma_nonneg M.gamma_lt_one π := rfl

/-- Optimal state value function $V^* : S \to \mathbb{R}$. -/
noncomputable def optV [Nonempty A] (M : FiniteMDP S A) : S → ℝ :=
  optValue M.P M.r (γ := M.γ) M.gamma_nonneg M.gamma_lt_one

lemma optV_def [Nonempty A] (M : FiniteMDP S A) :
    optV M = optValue M.P M.r (γ := M.γ) M.gamma_nonneg M.gamma_lt_one := rfl

lemma bellmanVOp_policyV (M : FiniteMDP S A) (π : S → PMF A) :
    bellmanVOp M π (policyV M π) = policyV M π :=
  randPolicyBellmanOp_randPolicyValue M.P M.r M.gamma_nonneg M.gamma_lt_one π

lemma policyV_unique (M : FiniteMDP S A) (π : S → PMF A) {V : S → ℝ}
    (hV : bellmanVOp M π V = V) : V = policyV M π :=
  randPolicyValue_unique M.P M.r M.gamma_nonneg M.gamma_lt_one π hV

/-- Action value function $Q^\pi : S \times A \to \mathbb{R}$ induced by policy $\pi$. -/
noncomputable def policyQ (M : FiniteMDP S A) (π : S → PMF A) : S × A → ℝ :=
  fun sa ↦ bellmanActionVal M.P M.r M.γ (policyV M π) sa.1 sa.2

lemma policyQ_def (M : FiniteMDP S A) (π : S → PMF A) :
    policyQ M π = fun sa ↦ bellmanActionVal M.P M.r M.γ (policyV M π) sa.1 sa.2 := rfl

@[simp, grind =]
lemma policyQ_apply (M : FiniteMDP S A) (π : S → PMF A) (sa : S × A) :
    policyQ M π sa =
      M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal * policyV M π s' := by
  rw [policyQ, bellmanActionVal_def]

lemma policyV_eq_sum_policyQ (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    policyV M π s = ∑ a : A, (π s a).toReal * policyQ M π (s, a) := by
  calc policyV M π s
      = bellmanVOp M π (policyV M π) s := (congrFun (bellmanVOp_policyV M π) s).symm
    _ = ∑ a : A, (π s a).toReal * policyQ M π (s, a) := by
        rw [bellmanVOp_apply]
        exact sum_congr rfl fun a _ ↦ by rw [policyQ_apply]

lemma bellmanQOp_policyQ (M : FiniteMDP S A) (π : S → PMF A) :
    bellmanQOp M π (policyQ M π) = policyQ M π := by
  ext ⟨s, a⟩
  rw [bellmanQOp_apply, policyQ_apply]
  congr 2
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [← policyV_eq_sum_policyQ M π s']

lemma policyQ_unique [Nonempty S] [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A)
    {Q : S × A → ℝ} (hQ : bellmanQOp M π Q = Q) : Q = policyQ M π := by
  by_contra hne
  have hpos : 0 < ‖Q - policyQ M π‖ := norm_sub_pos_iff.mpr hne
  have hcontr := norm_bellmanQOp_sub_le M π Q (policyQ M π)
  rw [hQ, bellmanQOp_policyQ M π] at hcontr
  nlinarith [M.gamma_lt_one]

/-- Optimal action value function $Q^* : S \times A \to \mathbb{R}$. -/
noncomputable def optQ [Nonempty A] (M : FiniteMDP S A) : S × A → ℝ :=
  fun sa ↦ bellmanActionVal M.P M.r M.γ (optV M) sa.1 sa.2

lemma optQ_def [Nonempty A] (M : FiniteMDP S A) :
    optQ M = fun sa ↦ bellmanActionVal M.P M.r M.γ (optV M) sa.1 sa.2 := rfl

@[simp, grind =]
lemma optQ_apply [Nonempty A] (M : FiniteMDP S A) (sa : S × A) :
    optQ M sa = M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal * optV M s' := by
  rw [optQ, bellmanActionVal_def]

lemma optV_eq_sup_optQ [Nonempty A] (M : FiniteMDP S A) (s : S) :
    optV M s = univ.sup' univ_nonempty (fun a : A ↦ optQ M (s, a)) := by
  have hfix := congrFun (optBellmanOp_optValue M.P M.r M.gamma_nonneg M.gamma_lt_one) s
  rw [optBellmanOp_apply] at hfix
  calc optV M s
      = univ.sup' univ_nonempty (fun a ↦ bellmanActionVal M.P M.r M.γ (optV M) s a) := hfix.symm
    _ = univ.sup' univ_nonempty (fun a : A ↦ optQ M (s, a)) := rfl

lemma optBellmanQOp_optQ [Nonempty A] (M : FiniteMDP S A) : optBellmanQOp M (optQ M) = optQ M := by
  ext ⟨s, a⟩
  rw [optBellmanQOp_apply, optQ_apply]
  congr 2
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [← optV_eq_sup_optQ M s']

lemma optQ_unique [Nonempty A] (M : FiniteMDP S A) {Q : S × A → ℝ}
    (hQ : optBellmanQOp M Q = Q) : Q = optQ M := by
  by_contra hne
  have hpos : 0 < ‖Q - optQ M‖ := norm_sub_pos_iff.mpr hne
  have hcontr := norm_optBellmanQOp_sub_le M Q (optQ M)
  rw [hQ, optBellmanQOp_optQ M] at hcontr
  nlinarith [M.gamma_lt_one]

/-- A policy $\pi^* \in \Pi$ is optimal if $V^{\pi^*} = V^*$. -/
def IsOptimalPolicy [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A) : Prop :=
  policyV M π = optV M

lemma isOptimalPolicy_def [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A) :
    IsOptimalPolicy M π = (policyV M π = optV M) := rfl

lemma IsOptimalPolicy.policyV_eq [Nonempty A] (M : FiniteMDP S A) {π : S → PMF A}
    (hπ : IsOptimalPolicy M π) :
    policyV M π = optV M := hπ

lemma IsOptimalPolicy.policyQ_eq [Nonempty A] (M : FiniteMDP S A) {π : S → PMF A}
    (hπ : IsOptimalPolicy M π) :
    policyQ M π = optQ M := by
  ext sa
  simp [policyQ_apply, optQ_apply, hπ.policyV_eq]

lemma exists_isOptimalPolicy [Nonempty A] (M : FiniteMDP S A) :
    ∃ π : S → PMF A, IsOptimalPolicy M π := by
  obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue M.P M.r M.gamma_nonneg M.gamma_lt_one
  refine ⟨fun s ↦ PMF.pure (d s), ?_⟩
  rw [IsOptimalPolicy, policyV_def, optV_def, ← hd]
  exact policyValue_unique M.P M.r M.gamma_nonneg M.gamma_lt_one d
    (by rw [← randPolicyBellmanOp_pure, randPolicyBellmanOp_randPolicyValue])

/-! ### 3. Boundedness of Value Functions (Eq. `\label{eq:bounded-policy-values}`) -/

lemma policyV_nonneg (M : FiniteMDP S A) (π : S → PMF A) (s : S) : 0 ≤ policyV M π s := by
  have hle : (0 : S → ℝ) ≤ randPolicyBellmanOp M.P M.r M.γ π 0 := by
    intro s'
    simp only [Pi.zero_apply, randPolicyBellmanOp_apply, bellmanActionVal_def, mul_zero,
      sum_const_zero, add_zero]
    exact sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.r_nonneg s' a)
  exact le_randPolicyValue_of_le_randPolicyBellmanOp M.P M.r M.gamma_nonneg M.gamma_lt_one π hle s

lemma policyV_le_optV [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    policyV M π s ≤ optV M s :=
  randPolicyValue_le_optValue M.P M.r M.gamma_nonneg M.gamma_lt_one π s

lemma optV_le_inv_one_sub [Nonempty A] (M : FiniteMDP S A) (s : S) :
    optV M s ≤ (1 - M.γ)⁻¹ := by
  let c : ℝ := (1 - M.γ)⁻¹
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hle : optBellmanOp M.P M.r M.γ (Function.const S c) ≤ Function.const S c := by
    intro s'
    rw [optBellmanOp_apply]
    refine sup'_le univ_nonempty _ fun a _ ↦ ?_
    simp only [bellmanActionVal_def, Function.const_apply, ← sum_mul, PMF.sum_toReal_eq_one,
      one_mul]
    have hc : 1 + M.γ * c = c := by simp [c]; field_simp [h1γ.ne']; ring
    linarith [M.r_le_one s' a]
  exact optValue_le_of_optBellmanOp_le M.P M.r M.gamma_nonneg M.gamma_lt_one hle s

lemma policyV_le_inv_one_sub [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    policyV M π s ≤ (1 - M.γ)⁻¹ :=
  (policyV_le_optV M π s).trans (optV_le_inv_one_sub M s)

lemma policyQ_nonneg (M : FiniteMDP S A) (π : S → PMF A) (sa : S × A) :
    0 ≤ policyQ M π sa := by
  rw [policyQ_apply]
  exact add_nonneg (M.r_nonneg _ _) (mul_nonneg M.gamma_nonneg
    (sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (policyV_nonneg M π s')))

lemma policyQ_le_optQ [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A) (sa : S × A) :
    policyQ M π sa ≤ optQ M sa := by
  rw [policyQ_apply, optQ_apply]
  have hsum :
      ∑ s' : S, (M.P sa.1 sa.2 s').toReal * policyV M π s' ≤
        ∑ s' : S, (M.P sa.1 sa.2 s').toReal * optV M s' :=
    sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (policyV_le_optV M π s') ENNReal.toReal_nonneg
  have hmul :
      M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal * policyV M π s' ≤
        M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal * optV M s' :=
    mul_le_mul_of_nonneg_left hsum M.gamma_nonneg
  linarith

lemma optQ_le_inv_one_sub [Nonempty A] (M : FiniteMDP S A) (sa : S × A) :
    optQ M sa ≤ (1 - M.γ)⁻¹ := by
  rw [optQ_apply]
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  calc M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal * optV M s'
      ≤ 1 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal * (1 - M.γ)⁻¹ := by
        refine add_le_add (M.r_le_one _ _) (mul_le_mul_of_nonneg_left (sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (optV_le_inv_one_sub M s') ENNReal.toReal_nonneg)
          M.gamma_nonneg)
    _ = 1 + M.γ * (1 - M.γ)⁻¹ := by rw [← sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ = (1 - M.γ)⁻¹ := by field_simp [h1γ.ne']; ring

lemma policyQ_le_inv_one_sub [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A) (sa : S × A) :
    policyQ M π sa ≤ (1 - M.γ)⁻¹ :=
  (policyQ_le_optQ M π sa).trans (optQ_le_inv_one_sub M sa)

lemma norm_policyQ_le [Nonempty A] (M : FiniteMDP S A) (π : S → PMF A) :
    ‖policyQ M π‖ ≤ (1 - M.γ)⁻¹ := by
  rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_pos.mpr M.gamma_lt_one).le)]
  intro sa
  rw [Real.norm_eq_abs, abs_of_nonneg (policyQ_nonneg M π sa)]
  exact policyQ_le_inv_one_sub M π sa

lemma norm_optQ_le [Nonempty A] (M : FiniteMDP S A) : ‖optQ M‖ ≤ (1 - M.γ)⁻¹ := by
  obtain ⟨π, hπ⟩ := exists_isOptimalPolicy M
  rw [← hπ.policyQ_eq]
  exact norm_policyQ_le M π

/-! ### 4. Visitation Measures and Performance Difference Lemma -/

private lemma iterate_vecMul_isProbDist {I : Type*} [Fintype I] {P : Matrix I I ℝ}
    (hP : IsStochasticMatrix P) {μ : I → ℝ} (hμ : IsProbDist μ) (t : ℕ) :
    IsProbDist ((· ᵥ* P)^[t] μ) := by
  induction t with
  | zero => simpa using hμ
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact hP.vecMul_isProbDist ih

lemma iterate_vecMul_eq_vecMul_pow {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (μ : I → ℝ) (t : ℕ) :
    (· ᵥ* P)^[t] μ = μ ᵥ* P ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, ← Matrix.vecMul_vecMul]

private lemma summable_geom_mul_iterate_vecMul {I : Type*} [Fintype I] {P : Matrix I I ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {μ : I → ℝ} (hμ : IsProbDist μ) (x : I) :
    Summable (fun t : ℕ ↦ γ ^ t * ((· ᵥ* P)^[t] μ) x) := by
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hγ0 t) ((iterate_vecMul_isProbDist hP hμ t).nonneg x))
    (fun t ↦ ?_) (summable_geometric_of_lt_one hγ0 hγ1)
  have hle1 : ((· ᵥ* P)^[t] μ) x ≤ 1 := by
    have hprob := iterate_vecMul_isProbDist hP hμ t
    calc ((· ᵥ* P)^[t] μ) x
        ≤ ∑ y : I, ((· ᵥ* P)^[t] μ) y :=
          Finset.single_le_sum (fun y _ ↦ hprob.nonneg y) (mem_univ x)
      _ = 1 := hprob.sum_eq_one
  simpa using mul_le_mul_of_nonneg_left hle1 (pow_nonneg hγ0 t)

/-- Discounted state visitation measure $d^\pi_\mu(s) = (1-\gamma) \sum_{t=0}^\infty \gamma^t
(\mu^\top (P^\pi_{\mathcal{S}})^t)(s)$. -/
noncomputable def stateVisitation (M : FiniteMDP S A) (π : S → PMF A) (μ : S → ℝ) (s : S) : ℝ :=
  (1 - M.γ) * ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s

lemma stateVisitation_def (M : FiniteMDP S A) (π : S → PMF A) (μ : S → ℝ) (s : S) :
    stateVisitation M π μ s =
      (1 - M.γ) * ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s := rfl

lemma isProbDist_stateVisitation (M : FiniteMDP S A) (π : S → PMF A)
    {μ : S → ℝ} (hμ : IsProbDist μ) : IsProbDist (stateVisitation M π μ) := by
  have hP := isStochasticMatrix_stateTransitionMatrix M π
  have hs : ∀ s, Summable (fun t : ℕ ↦ M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s) :=
    fun s ↦ summable_geom_mul_iterate_vecMul hP M.gamma_nonneg M.gamma_lt_one hμ s
  refine ⟨fun s ↦ mul_nonneg (sub_nonneg.mpr M.gamma_lt_one.le)
      (tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg M.gamma_nonneg t)
        ((iterate_vecMul_isProbDist hP hμ t).nonneg s)), ?_⟩
  simp only [stateVisitation]
  rw [← mul_sum]
  have hswap :
      (∑ s : S, ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s) =
        ∑' t : ℕ, ∑ s : S, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s :=
    (Summable.tsum_finsetSum (fun s _ ↦ hs s)).symm
  rw [hswap]
  have hsum : ∀ t : ℕ,
      ∑ s : S, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s = M.γ ^ t := fun t ↦ by
    rw [← mul_sum, (iterate_vecMul_isProbDist hP hμ t).sum_eq_one, mul_one]
  rw [tsum_congr hsum, tsum_geometric_of_lt_one M.gamma_nonneg M.gamma_lt_one]
  have h1γ : 1 - M.γ ≠ 0 := (sub_pos.mpr M.gamma_lt_one).ne'
  exact mul_inv_cancel₀ h1γ

lemma le_stateVisitation (M : FiniteMDP S A) (π : S → PMF A) {μ : S → ℝ} (hμ : IsProbDist μ)
    (s : S) : (1 - M.γ) * μ s ≤ stateVisitation M π μ s := by
  have hP := isStochasticMatrix_stateTransitionMatrix M π
  have hs := summable_geom_mul_iterate_vecMul hP M.gamma_nonneg M.gamma_lt_one hμ s
  rw [stateVisitation]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr M.gamma_lt_one.le)
  have h0 : μ s = M.γ ^ 0 * ((· ᵥ* stateTransitionMatrix M π)^[0] μ) s := by simp
  rw [h0]
  exact hs.le_tsum 0 (fun t _ ↦ mul_nonneg (pow_nonneg M.gamma_nonneg t)
    ((iterate_vecMul_isProbDist hP hμ t).nonneg s))

private lemma stateVisitation_balance (M : FiniteMDP S A) (π : S → PMF A)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    stateVisitation M π μ - M.γ • (stateVisitation M π μ ᵥ* stateTransitionMatrix M π) =
      (1 - M.γ) • μ := by
  have hP := isStochasticMatrix_stateTransitionMatrix M π
  have hs : ∀ s, Summable (fun t : ℕ ↦ M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s) :=
    fun s ↦ summable_geom_mul_iterate_vecMul hP M.gamma_nonneg M.gamma_lt_one hμ s
  ext s'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stateVisitation, Matrix.vecMul, dotProduct]
  have hshift :
      ∑ s : S, (1 - M.γ) *
          (∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s) *
          stateTransitionMatrix M π s s' =
        (1 - M.γ) *
          ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t + 1] μ) s' := by
    have hpull : ∀ s,
        (1 - M.γ) * (∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s) *
          stateTransitionMatrix M π s s' =
        (1 - M.γ) * ∑' t : ℕ,
          (M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t] μ) s) *
            stateTransitionMatrix M π s s' := by
      intro s
      rw [mul_assoc, ← tsum_mul_right]
    simp_rw [hpull, ← mul_sum]
    rw [← Summable.tsum_finsetSum (fun s _ ↦ (hs s).mul_right _)]
    congr 1
    refine tsum_congr fun t ↦ ?_
    simp_rw [mul_assoc, ← mul_sum, Function.iterate_succ_apply']
    rfl
  rw [hshift]
  have hmul :
      M.γ * ((1 - M.γ) * ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateTransitionMatrix M π)^[t + 1] μ) s') =
      (1 - M.γ) * ∑' t : ℕ, M.γ ^ (t + 1) * ((· ᵥ* stateTransitionMatrix M π)^[t + 1] μ) s' := by
    rw [mul_left_comm, ← tsum_mul_left]
    congr 2
    ext t
    rw [pow_succ']
    ring
  rw [hmul, ← mul_sub]
  congr 1
  have hs1 :
      Summable (fun t : ℕ ↦ M.γ ^ (t + 1) * ((· ᵥ* stateTransitionMatrix M π)^[t + 1] μ) s') :=
    (summable_nat_add_iff 1).mpr (hs s')
  rw [(hs s').tsum_eq_zero_add, pow_zero, Function.iterate_zero_apply, one_mul,
    add_sub_cancel_right]

/-- Discounted state-action visitation measure $v^\pi_\rho(s,a) = (1-\gamma) \sum_{t=0}^\infty
\gamma^t (\rho^\top (P^\pi_{\mathcal{S}\times\mathcal{A}})^t)(s,a)$. -/
noncomputable def stateActionVisitation (M : FiniteMDP S A) (π : S → PMF A)
    (ρ : S × A → ℝ) (sa : S × A) : ℝ :=
  (1 - M.γ) * ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa

lemma stateActionVisitation_def (M : FiniteMDP S A) (π : S → PMF A)
    (ρ : S × A → ℝ) (sa : S × A) :
    stateActionVisitation M π ρ sa =
      (1 - M.γ) * ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa := rfl

lemma isProbDist_stateActionVisitation (M : FiniteMDP S A) (π : S → PMF A)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ) : IsProbDist (stateActionVisitation M π ρ) := by
  have hP := isStochasticMatrix_stateActionTransitionMatrix M π
  have hs : ∀ sa,
      Summable (fun t : ℕ ↦ M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa) :=
    fun sa ↦ summable_geom_mul_iterate_vecMul hP M.gamma_nonneg M.gamma_lt_one hρ sa
  refine ⟨fun sa ↦ mul_nonneg (sub_nonneg.mpr M.gamma_lt_one.le)
      (tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg M.gamma_nonneg t)
        ((iterate_vecMul_isProbDist hP hρ t).nonneg sa)), ?_⟩
  simp only [stateActionVisitation]
  rw [← mul_sum]
  have hswap :
      (∑ sa : S × A, ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa) =
        ∑' t : ℕ, ∑ sa : S × A, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa :=
    (Summable.tsum_finsetSum (fun sa _ ↦ hs sa)).symm
  rw [hswap]
  have hsum : ∀ t : ℕ,
      ∑ sa : S × A, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa = M.γ ^ t :=
    fun t ↦ by rw [← mul_sum, (iterate_vecMul_isProbDist hP hρ t).sum_eq_one, mul_one]
  rw [tsum_congr hsum, tsum_geometric_of_lt_one M.gamma_nonneg M.gamma_lt_one]
  have h1γ : 1 - M.γ ≠ 0 := (sub_pos.mpr M.gamma_lt_one).ne'
  exact mul_inv_cancel₀ h1γ

private lemma stateActionVisitation_balance (M : FiniteMDP S A) (π : S → PMF A)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ) :
    stateActionVisitation M π ρ -
        M.γ • (stateActionVisitation M π ρ ᵥ* stateActionTransitionMatrix M π) =
      (1 - M.γ) • ρ := by
  have hP := isStochasticMatrix_stateActionTransitionMatrix M π
  have hs : ∀ sa,
      Summable (fun t : ℕ ↦ M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa) :=
    fun sa ↦ summable_geom_mul_iterate_vecMul hP M.gamma_nonneg M.gamma_lt_one hρ sa
  ext sa'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stateActionVisitation, Matrix.vecMul,
    dotProduct]
  have hshift :
      ∑ sa : S × A,
          (1 - M.γ) *
            (∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa) *
          stateActionTransitionMatrix M π sa sa' =
        (1 - M.γ) *
          ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t + 1] ρ) sa' := by
    have hpull : ∀ sa,
        (1 - M.γ) * (∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa) *
          stateActionTransitionMatrix M π sa sa' =
        (1 - M.γ) * ∑' t : ℕ,
          (M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t] ρ) sa) *
            stateActionTransitionMatrix M π sa sa' := by
      intro sa
      rw [mul_assoc, ← tsum_mul_right]
    simp_rw [hpull, ← mul_sum, ← Summable.tsum_finsetSum (fun sa _ ↦ (hs sa).mul_right _)]
    congr 1
    refine tsum_congr fun t ↦ ?_
    simp_rw [mul_assoc, ← mul_sum, Function.iterate_succ_apply']
    rfl
  rw [hshift]
  have hmul :
      M.γ * ((1 - M.γ) *
        ∑' t : ℕ, M.γ ^ t * ((· ᵥ* stateActionTransitionMatrix M π)^[t + 1] ρ) sa') =
      (1 - M.γ) *
        ∑' t : ℕ, M.γ ^ (t + 1) * ((· ᵥ* stateActionTransitionMatrix M π)^[t + 1] ρ) sa' := by
    rw [mul_left_comm, ← tsum_mul_left]
    congr 2
    ext t
    rw [pow_succ']
    ring
  rw [hmul, ← mul_sub]
  congr 1
  have hs1 :
      Summable (fun t : ℕ ↦
        M.γ ^ (t + 1) * ((· ᵥ* stateActionTransitionMatrix M π)^[t + 1] ρ) sa') :=
    (summable_nat_add_iff 1).mpr (hs sa')
  rw [(hs sa').tsum_eq_zero_add, pow_zero, Function.iterate_zero_apply, one_mul,
    add_sub_cancel_right]

/-- **Performance Difference Lemma (state values)**:
$[V^\pi - V](\mu) = \frac{1}{1-\gamma} [\mathcal{T}^\pi V - V](d^\pi_\mu)$. -/
theorem perfDiffV (M : FiniteMDP S A) (π : S → PMF A) (V : S → ℝ)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    dotProduct μ (policyV M π - V) =
      (1 - M.γ)⁻¹ * dotProduct (stateVisitation M π μ) (bellmanVOp M π V - V) := by
  have h1γ : 1 - M.γ ≠ 0 := (sub_pos.mpr M.gamma_lt_one).ne'
  have hbal := stateVisitation_balance M π hμ
  have hTV : bellmanVOp M π V - V =
      bellmanVOp M π V - bellmanVOp M π (policyV M π) + (policyV M π - V) := by
    rw [bellmanVOp_policyV M π]; ext s; simp
  have hdiff : ∀ W₁ W₂ : S → ℝ,
      bellmanVOp M π W₁ - bellmanVOp M π W₂ = M.γ • (stateTransitionMatrix M π *ᵥ (W₁ - W₂)) := by
    intro W₁ W₂; ext s
    simp only [Pi.sub_apply, bellmanVOp_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, stateTransitionMatrix_apply]
    rw [← sum_sub_distrib]
    have hterm : ∀ a : A,
        (π s a).toReal * (M.r s a + M.γ * ∑ s', (M.P s a s').toReal * W₁ s') -
          (π s a).toReal * (M.r s a + M.γ * ∑ s', (M.P s a s').toReal * W₂ s') =
          M.γ * ((π s a).toReal * ∑ s', (M.P s a s').toReal * (W₁ s' - W₂ s')) := by
      intro a
      rw [← mul_sub]
      have : M.r s a + M.γ * ∑ s', (M.P s a s').toReal * W₁ s' -
          (M.r s a + M.γ * ∑ s', (M.P s a s').toReal * W₂ s') =
          M.γ * ∑ s', (M.P s a s').toReal * (W₁ s' - W₂ s') := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
        congr 1; exact sum_congr rfl fun s' _ ↦ (mul_sub ..).symm
      rw [this]; ring
    simp_rw [hterm, ← mul_sum]
    congr 1
    calc ∑ a : A, (π s a).toReal * ∑ s' : S, (M.P s a s').toReal * (W₁ s' - W₂ s')
        = ∑ a : A, ∑ s' : S, (π s a).toReal * ((M.P s a s').toReal * (W₁ s' - W₂ s')) :=
          sum_congr rfl fun a _ ↦ mul_sum ..
      _ = ∑ s' : S, ∑ a : A, (π s a).toReal * ((M.P s a s').toReal * (W₁ s' - W₂ s')) :=
          sum_comm
      _ = ∑ s' : S, (∑ a : A, (π s a).toReal * (M.P s a s').toReal) * (W₁ s' - W₂ s') := by
          refine sum_congr rfl fun s' _ ↦ ?_
          rw [sum_mul]
          exact sum_congr rfl fun a _ ↦ (mul_assoc ..).symm
  have hTV2 : bellmanVOp M π V - V =
      (policyV M π - V) - M.γ • (stateTransitionMatrix M π *ᵥ (policyV M π - V)) := by
    rw [hTV, hdiff V (policyV M π)]
    ext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hneg : V - policyV M π = -(policyV M π - V) := by ext; simp
    change M.γ * (stateTransitionMatrix M π *ᵥ (V - policyV M π)) s + (policyV M π s - V s) =
      policyV M π s - V s - M.γ * (stateTransitionMatrix M π *ᵥ (policyV M π - V)) s
    rw [hneg, Matrix.mulVec_neg, Pi.neg_apply]
    ring
  rw [hTV2]
  have hdot : dotProduct (stateVisitation M π μ)
      ((policyV M π - V) - M.γ • (stateTransitionMatrix M π *ᵥ (policyV M π - V))) =
      dotProduct (stateVisitation M π μ -
        M.γ • (stateVisitation M π μ ᵥ* stateTransitionMatrix M π)) (policyV M π - V) := by
    have hsub1 : ∀ x : S,
        stateVisitation M π μ x *
            (policyV M π x - V x - M.γ * (stateTransitionMatrix M π *ᵥ (policyV M π - V)) x) =
          stateVisitation M π μ x * (policyV M π - V) x -
            stateVisitation M π μ x * (M.γ * (stateTransitionMatrix M π *ᵥ (policyV M π - V)) x) :=
      fun x ↦ by simp only [Pi.sub_apply]; ring
    have hsub2 : ∀ x : S,
        (stateVisitation M π μ x -
            M.γ * (stateVisitation M π μ ᵥ* stateTransitionMatrix M π) x) * (policyV M π x - V x) =
          stateVisitation M π μ x * (policyV M π - V) x -
            M.γ * (stateVisitation M π μ ᵥ* stateTransitionMatrix M π) x * (policyV M π - V) x :=
      fun x ↦ by simp only [Pi.sub_apply]; ring
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hsub1, hsub2, sum_sub_distrib]
    congr 1
    calc ∑ s : S, stateVisitation M π μ s *
            (M.γ * ∑ s' : S, stateTransitionMatrix M π s s' * (policyV M π - V) s')
        = ∑ s : S, ∑ s' : S,
            stateVisitation M π μ s *
              (M.γ * (stateTransitionMatrix M π s s' * (policyV M π - V) s')) :=
          sum_congr rfl fun s _ ↦ by
            rw [mul_sum, mul_sum]
      _ = ∑ s' : S, ∑ s : S,
            stateVisitation M π μ s *
              (M.γ * (stateTransitionMatrix M π s s' * (policyV M π - V) s')) :=
          sum_comm
      _ = ∑ s' : S, M.γ * (∑ s : S, stateVisitation M π μ s * stateTransitionMatrix M π s s') *
            (policyV M π - V) s' := by
          refine sum_congr rfl fun s' _ ↦ ?_
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun s _ ↦ by ring
  rw [hdot, hbal]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ s : S, μ s * (policyV M π - V) s
      = (1 - M.γ)⁻¹ * ((1 - M.γ) * ∑ s : S, μ s * (policyV M π - V) s) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1γ, one_mul]
    _ = (1 - M.γ)⁻¹ * ∑ s : S, (1 - M.γ) * μ s * (policyV M π - V) s := by
        congr 1; rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ (mul_assoc ..).symm

/-- **Performance Difference Lemma (action values)**:
$[Q^\pi - Q](\rho) = \frac{1}{1-\gamma} [\mathcal{F}^\pi Q - Q](v^\pi_\rho)$. -/
theorem perfDiffQ (M : FiniteMDP S A) (π : S → PMF A) (Q : S × A → ℝ)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ) :
    dotProduct ρ (policyQ M π - Q) =
      (1 - M.γ)⁻¹ * dotProduct (stateActionVisitation M π ρ) (bellmanQOp M π Q - Q) := by
  have h1γ : 1 - M.γ ≠ 0 := (sub_pos.mpr M.gamma_lt_one).ne'
  have hbal := stateActionVisitation_balance M π hρ
  have hFQ : bellmanQOp M π Q - Q =
      (policyQ M π - Q) - M.γ • (stateActionTransitionMatrix M π *ᵥ (policyQ M π - Q)) := by
    have h1 : bellmanQOp M π Q - Q =
        bellmanQOp M π Q - bellmanQOp M π (policyQ M π) + (policyQ M π - Q) := by
      rw [bellmanQOp_policyQ M π]; ext sa; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [h1, bellmanQOp_sub_eq_mulVec]
    ext sa; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hneg : Q - policyQ M π = -(policyQ M π - Q) := by
      ext sa'; simp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [hneg, Matrix.mulVec_neg, Pi.neg_apply]; ring
  rw [hFQ]
  have hdot : dotProduct (stateActionVisitation M π ρ)
      ((policyQ M π - Q) - M.γ • (stateActionTransitionMatrix M π *ᵥ (policyQ M π - Q))) =
      dotProduct (stateActionVisitation M π ρ -
        M.γ • (stateActionVisitation M π ρ ᵥ* stateActionTransitionMatrix M π))
        (policyQ M π - Q) := by
    have hsub1 : ∀ x : S × A,
        stateActionVisitation M π ρ x *
            (policyQ M π x - Q x -
              M.γ * (stateActionTransitionMatrix M π *ᵥ (policyQ M π - Q)) x) =
          stateActionVisitation M π ρ x * (policyQ M π - Q) x -
            stateActionVisitation M π ρ x *
              (M.γ * (stateActionTransitionMatrix M π *ᵥ (policyQ M π - Q)) x) :=
      fun x ↦ by simp only [Pi.sub_apply]; ring
    have hsub2 : ∀ x : S × A,
        (stateActionVisitation M π ρ x -
            M.γ * (stateActionVisitation M π ρ ᵥ* stateActionTransitionMatrix M π) x) *
            (policyQ M π x - Q x) =
          stateActionVisitation M π ρ x * (policyQ M π - Q) x -
            M.γ * (stateActionVisitation M π ρ ᵥ* stateActionTransitionMatrix M π) x *
              (policyQ M π - Q) x :=
      fun x ↦ by simp only [Pi.sub_apply]; ring
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hsub1, hsub2, sum_sub_distrib]
    congr 1
    calc ∑ sa : S × A, stateActionVisitation M π ρ sa *
            (M.γ * ∑ sa' : S × A,
              stateActionTransitionMatrix M π sa sa' * (policyQ M π - Q) sa')
        = ∑ sa : S × A, ∑ sa' : S × A,
            stateActionVisitation M π ρ sa *
              (M.γ * (stateActionTransitionMatrix M π sa sa' * (policyQ M π - Q) sa')) :=
          sum_congr rfl fun sa _ ↦ by
            rw [mul_sum, mul_sum]
      _ = ∑ sa' : S × A, ∑ sa : S × A,
            stateActionVisitation M π ρ sa *
              (M.γ * (stateActionTransitionMatrix M π sa sa' * (policyQ M π - Q) sa')) :=
          sum_comm
      _ = ∑ sa' : S × A, M.γ *
            (∑ sa : S × A, stateActionVisitation M π ρ sa *
              stateActionTransitionMatrix M π sa sa') *
            (policyQ M π - Q) sa' := by
          refine sum_congr rfl fun sa' _ ↦ ?_
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun sa _ ↦ by ring
  rw [hdot, hbal]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ sa : S × A, ρ sa * (policyQ M π - Q) sa
      = (1 - M.γ)⁻¹ * ((1 - M.γ) * ∑ sa : S × A, ρ sa * (policyQ M π - Q) sa) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1γ, one_mul]
    _ = (1 - M.γ)⁻¹ * ∑ sa : S × A, (1 - M.γ) * ρ sa * (policyQ M π - Q) sa := by
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun sa _ ↦ (mul_assoc ..).symm

/-- Policy-difference evaluation of the state Bellman residual at $V^{\pi'}$:
$[\mathcal{T}^\pi V^{\pi'} - V^{\pi'}](s) = \langle \pi(\cdot \mid s) - \pi'(\cdot \mid s),\,
Q^{\pi'}(s, \cdot) \rangle$. -/
lemma bellmanVOp_policyV_sub_eq_inner (M : FiniteMDP S A) (π π' : S → PMF A) (s : S) :
    bellmanVOp M π (policyV M π') s - policyV M π' s =
      ∑ a : A, ((π s a).toReal - (π' s a).toReal) * policyQ M π' (s, a) := by
  have h1 : bellmanVOp M π (policyV M π') s = ∑ a : A, (π s a).toReal * policyQ M π' (s, a) := by
    rw [bellmanVOp_apply]
    exact sum_congr rfl fun a _ ↦ by rw [policyQ_apply]
  rw [h1, policyV_eq_sum_policyQ M π' s, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ by ring

/-- **Lipschitz continuity of $Q^\pi$ in $\pi$**:
$\|Q^\pi - Q^{\pi'}\|_\infty \le \frac{\gamma |\mathcal{A}|}{(1-\gamma)^2}
\|\pi - \pi'\|_\infty$. -/
theorem norm_policyQ_sub_le [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π π' : S → PMF A) :
    ‖policyQ M π - policyQ M π'‖ ≤
      M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 * ‖policyProb π - policyProb π'‖ := by
  classical
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hstep : ‖bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π')‖ ≤
      M.γ * (Fintype.card A : ℝ) / (1 - M.γ) * ‖policyProb π - policyProb π'‖ := by
    have hnn : 0 ≤ M.γ * (Fintype.card A : ℝ) / (1 - M.γ) * ‖policyProb π - policyProb π'‖ :=
      mul_nonneg (div_nonneg (mul_nonneg M.gamma_nonneg (Nat.cast_nonneg _)) h1γ.le)
        (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro ⟨s, a⟩
    rw [Pi.sub_apply, Real.norm_eq_abs, bellmanQOp_eq_add_mulVec, bellmanQOp_eq_add_mulVec]
    have hdiff : ((fun sa : S × A ↦ M.r sa.1 sa.2) +
          M.γ • (stateActionTransitionMatrix M π *ᵥ policyQ M π')) (s, a) -
        ((fun sa : S × A ↦ M.r sa.1 sa.2) +
          M.γ • (stateActionTransitionMatrix M π' *ᵥ policyQ M π')) (s, a) =
        M.γ * ((stateActionTransitionMatrix M π - stateActionTransitionMatrix M π') *ᵥ
          policyQ M π') (s, a) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply]; ring
    rw [hdiff, abs_mul, abs_of_nonneg M.gamma_nonneg]
    have hnorm : |((stateActionTransitionMatrix M π - stateActionTransitionMatrix M π') *ᵥ
        policyQ M π') (s, a)| ≤
        ‖(stateActionTransitionMatrix M π - stateActionTransitionMatrix M π') *ᵥ
          policyQ M π'‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        ((stateActionTransitionMatrix M π - stateActionTransitionMatrix M π') *ᵥ policyQ M π')
        (s, a)
    calc M.γ * |((stateActionTransitionMatrix M π - stateActionTransitionMatrix M π') *ᵥ
            policyQ M π') (s, a)|
        ≤ M.γ * (matInfNorm (stateActionTransitionMatrix M π -
            stateActionTransitionMatrix M π') * ‖policyQ M π'‖) :=
          mul_le_mul_of_nonneg_left
            (hnorm.trans (norm_mulVec_le_matInfNorm _ _)) M.gamma_nonneg
      _ ≤ M.γ * (((Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖) * (1 - M.γ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (matInfNorm_stateActionTransitionMatrix_sub_le M π π')
              (norm_policyQ_le M π') (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (norm_nonneg _))) M.gamma_nonneg
      _ = M.γ * (Fintype.card A : ℝ) / (1 - M.γ) * ‖policyProb π - policyProb π'‖ := by ring
  have hnn2 :
      0 ≤ M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 * ‖policyProb π - policyProb π'‖ :=
    mul_nonneg (div_nonneg (mul_nonneg M.gamma_nonneg (Nat.cast_nonneg _)) (sq_nonneg _))
      (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hnn2]
  intro ⟨s, a⟩
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hpdl := perfDiffQ M π (policyQ M π') (isProbDist_pi_single (s, a))
  have hsingle : dotProduct (Pi.single (s, a) (1 : ℝ)) (policyQ M π - policyQ M π') =
      policyQ M π (s, a) - policyQ M π' (s, a) := by
    rw [dotProduct, Finset.sum_eq_single (s, a)]
    · simp only [Pi.single_eq_same, one_mul, Pi.sub_apply]
    · intro sa _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact absurd (mem_univ (s, a)) hmem
  have hbell : bellmanQOp M π (policyQ M π') - policyQ M π' =
      bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π') := by
    congr 1; exact (bellmanQOp_policyQ M π').symm
  rw [hsingle, hbell] at hpdl
  rw [hpdl, abs_mul, abs_of_nonneg (inv_nonneg.mpr h1γ.le)]
  have hv := isProbDist_stateActionVisitation M π (isProbDist_pi_single (s, a))
  have hdot : |dotProduct (stateActionVisitation M π (Pi.single (s, a) 1))
      (bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π'))| ≤
      ‖bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π')‖ := by
    calc |dotProduct (stateActionVisitation M π (Pi.single (s, a) 1))
          (bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π'))|
        ≤ vecL1Norm (stateActionVisitation M π (Pi.single (s, a) 1)) *
            ‖bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π')‖ :=
          abs_dotProduct_le_vecL1Norm_mul_norm _ _
      _ = ‖bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π')‖ := by
          have hl1 : vecL1Norm (stateActionVisitation M π (Pi.single (s, a) 1)) = 1 := by
            simp [vecL1Norm, abs_of_nonneg (hv.nonneg _), hv.sum_eq_one]
          rw [hl1, one_mul]
  calc (1 - M.γ)⁻¹ * |dotProduct (stateActionVisitation M π (Pi.single (s, a) 1))
          (bellmanQOp M π (policyQ M π') - bellmanQOp M π' (policyQ M π'))|
      ≤ (1 - M.γ)⁻¹ * (M.γ * (Fintype.card A : ℝ) / (1 - M.γ) *
          ‖policyProb π - policyProb π'‖) :=
        mul_le_mul_of_nonneg_left (hdot.trans hstep) (inv_nonneg.mpr h1γ.le)
    _ = M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 * ‖policyProb π - policyProb π'‖ := by
        field_simp [h1γ.ne']

end BellmanAndValueDefs

end Papers.arxiv_2512_24056
