module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.FiniteSpectralOperator
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Infinite-Horizon Hilbert–Schmidt Kernel Operator and Norm Approximation

This module defines the infinite-horizon Hankel-type Hilbert–Schmidt operator $A$ and compact
self-adjoint positive block kernel operator $Q = A A^*$ under condition `(5)`, proves existence
of a unit eigenvector attaining $\nu^2 = \|Q\|$, establishes compactness and eigenvector attainment
for the finite-horizon truncations $Q_N$ via isometric embedding into `StateSpace`, and proves the
norm convergence $\nu_N^2 = \|Q_N\| \to \|Q\| = \nu^2$.

## Main declarations

- `Papers.arxiv_2510_14033.HasFiniteKernelEnergy`: condition `(5)` requiring
  $\sum_{j=0}^\infty \|\vec{a}_j\| < \infty$ and
  $\sum_{j=0}^\infty (j + 1)\|\vec{a}_j\|^2 < \infty$.
- `Papers.arxiv_2510_14033.infShiftOp`, `Papers.arxiv_2510_14033.infKernelOp`:
  infinite-horizon Hilbert–Schmidt operator $A$ and compact self-adjoint positive operator
  $Q = A A^*$.
- `Papers.arxiv_2510_14033.exists_unit_eigenvector_infKernelOp`,
  `Papers.arxiv_2510_14033.exists_unit_eigenvector_finKernelOp`: existence of unit eigenvectors
  attaining $\nu^2 = \|Q\|$ and $\nu_N^2 = \|Q_N\|$.
- `Papers.arxiv_2510_14033.tendsto_finKernelOp_norm`: norm convergence $\nu_N^2 \to \nu^2$.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033`), Theorem 3.1 (`\label{thm3.1}`, lines 235–258) and Theorem 3.2
(`\label{thm3.2}`, lines 270–288).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal lp
open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2510_14033

section InfiniteHorizon

/-- Condition `(5)` on the coefficient sequence $\{\vec{a}_j\}_{j \ge 0}$:
$\sum_{j=0}^\infty \|\vec{a}_j\| < \infty$ and $\sum_{j=0}^\infty (j + 1)\|\vec{a}_j\|^2 < \infty$.
-/
def HasFiniteKernelEnergy (a : ℕ → SeqL2) : Prop :=
  Summable (fun j : ℕ ↦ ‖a j‖) ∧ Summable (fun j : ℕ ↦ ((j : ℝ) + 1) * ‖a j‖ ^ 2)

private lemma summable_shift_sq {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) (q : ℕ) :
    Summable (fun p : ℕ ↦ ‖a (p + q)‖ ^ 2) := by
  have h1 : Summable (fun j : ℕ ↦ ‖a j‖ ^ 2) := by
    refine ha.2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
    nlinarith [sq_nonneg ‖a j‖]
  exact (summable_nat_add_iff q).mpr h1

/-- The $q$-th column of the infinite-horizon operator $A$ in `StateSpace`. -/
noncomputable def infShiftCol {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) (q : ℕ) :
    StateSpace :=
  ⟨fun p ↦ a (p + q), memℓp_gen (by simpa using summable_shift_sq ha q)⟩

@[simp]
lemma infShiftCol_apply {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) (q p : ℕ) :
    infShiftCol ha q p = a (p + q) :=
  rfl

private lemma norm_sq_infShiftCol {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) (q : ℕ) :
    ‖infShiftCol ha q‖ ^ 2 = ∑' p : ℕ, ‖a (p + q)‖ ^ 2 := by
  have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
  rw [← Real.rpow_two, h2, lp.norm_rpow_eq_tsum (by simp)]
  refine tsum_congr fun p ↦ ?_
  rw [← h2, Real.rpow_two, infShiftCol_apply]

private lemma summable_finite_type {α : Type*} [Finite α] (f : α → ℝ) : Summable f := by
  cases nonempty_fintype α
  exact (hasSum_fintype f).summable

private lemma summable_pair_shift_sq {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    Summable (fun pq : ℕ × ℕ ↦ ‖a (pq.1 + pq.2)‖ ^ 2) := by
  have hbij (j : ℕ) : { pq : ℕ × ℕ // pq.1 + pq.2 = j } ≃ Fin (j + 1) :=
    { toFun := fun pq ↦ ⟨pq.1.1, by omega⟩
      invFun := fun i ↦ ⟨(i.1, j - i.1), by omega⟩
      left_inv := fun ⟨⟨p, q⟩, hpq⟩ ↦ Subtype.ext (Prod.ext rfl (by dsimp at hpq ⊢; omega))
      right_inv := fun i ↦ by ext; rfl }
  have hfin (j : ℕ) : Finite { pq : ℕ × ℕ // pq.1 + pq.2 = j } :=
    Finite.of_equiv _ (hbij j).symm
  have hsum : Summable (fun j : ℕ ↦
      ∑' _ : { pq : ℕ × ℕ // pq.1 + pq.2 = j }, ‖a j‖ ^ 2) := by
    refine ha.2.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun j ↦ ?_
    have hcard : Nat.card { pq : ℕ × ℕ // pq.1 + pq.2 = j } = j + 1 := by
      rw [Nat.card_congr (hbij j), Nat.card_fin]
    rw [tsum_const, hcard, nsmul_eq_mul]
    push_cast
    exact le_rfl
  have hsigma : Summable (fun x : Σ j : ℕ, { pq : ℕ × ℕ // pq.1 + pq.2 = j } ↦ ‖a x.1‖ ^ 2) := by
    exact (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun j ↦ @summable_finite_type _ (hfin j) _, hsum⟩
  let eqv : (Σ j : ℕ, { pq : ℕ × ℕ // pq.1 + pq.2 = j }) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun pq : ℕ × ℕ ↦ pq.1 + pq.2)
  rw [← eqv.summable_iff]
  exact hsigma.congr fun ⟨j, ⟨⟨p, q⟩, hpq⟩⟩ ↦ by
    change ‖a j‖ ^ 2 = ‖a (p + q)‖ ^ 2
    rw [hpq]

private lemma sigma_fin_ext {j₁ j₂ : ℕ} (hj : j₁ = j₂) (i : ℕ) (h₁ : i < j₁ + 1) (h₂ : i < j₂ + 1) :
    (⟨j₁, ⟨i, h₁⟩⟩ : Σ j : ℕ, Fin (j + 1)) = ⟨j₂, ⟨i, h₂⟩⟩ := by
  subst hj; rfl

private def antidiagEquiv : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ where
  toFun ji := (ji.2.1, ji.1 - ji.2.1)
  invFun pq := ⟨pq.1 + pq.2, ⟨pq.1, by omega⟩⟩
  left_inv := fun ⟨j, ⟨i, hi⟩⟩ ↦
    sigma_fin_ext (Nat.add_sub_of_le (Nat.le_of_lt_succ hi)) i _ hi
  right_inv := fun ⟨p, q⟩ ↦ Prod.ext rfl (Nat.add_sub_cancel_left p q)

private lemma summable_norm_sq_infShiftCol {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    Summable (fun q : ℕ ↦ ‖infShiftCol ha q‖ ^ 2) := by
  have hpair_swap : Summable (fun qp : ℕ × ℕ ↦ ‖a (qp.2 + qp.1)‖ ^ 2) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_pair_shift_sq ha)
  have h := (summable_prod_of_nonneg (f := fun qp : ℕ × ℕ ↦ ‖a (qp.2 + qp.1)‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mp hpair_swap
  refine h.2.congr fun q ↦ ?_
  rw [norm_sq_infShiftCol ha q]

/-- The $\ell_2$-family of columns of the infinite-horizon operator $A$. -/
noncomputable def infShiftColFamily {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    lp (fun _ : ℕ => StateSpace) 2 :=
  ⟨infShiftCol ha, memℓp_gen (by simpa using summable_norm_sq_infShiftCol ha)⟩

@[simp]
lemma infShiftColFamily_apply {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) (q : ℕ) :
    infShiftColFamily ha q = infShiftCol ha q :=
  rfl

/-- The infinite-horizon Hilbert–Schmidt operator $A : \mathrm{SeqL2} \toL[\mathbb{C}]
\mathrm{StateSpace}$ with columns $A(p, q) = \vec{a}_{p+q}$. -/
noncomputable def infShiftOp {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    SeqL2 →L[ℂ] StateSpace :=
  stdSeqBasis.columnOperator (infShiftColFamily ha)

lemma isCompactOperator_infShiftOp {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    IsCompactOperator (infShiftOp ha) :=
  stdSeqBasis.isCompactOperator_columnOperator (infShiftColFamily ha)

lemma infShiftOp_apply_single {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) (q : ℕ) :
    infShiftOp ha (stdSeqBasis q) = infShiftCol ha q :=
  stdSeqBasis.columnOperator_apply_self (infShiftColFamily ha) q

lemma infShiftOp_adjoint_apply {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a)
    (y : StateSpace) (r : ℕ) :
    ((infShiftOp ha).adjoint y) r = ∑' p : ℕ, ⟪a (p + r), y p⟫_ℂ := by
  have h1 : ((infShiftOp ha).adjoint y) r = ⟪stdSeqBasis r, (infShiftOp ha).adjoint y⟫_ℂ := by
    rw [stdSeqBasis_apply, lp.inner_single_left]
    simp
  rw [h1, (infShiftOp ha).adjoint_inner_right, infShiftOp_apply_single ha r, lp.inner_eq_tsum]
  rfl

/-- The infinite-horizon self-adjoint compact positive block kernel operator $Q = A A^*$ on
$\mathrm{StateSpace}$. -/
noncomputable def infKernelOp {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    StateSpace →L[ℂ] StateSpace :=
  (infShiftOp ha).comp (infShiftOp ha).adjoint

lemma infKernelOp_def {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    infKernelOp ha = (infShiftOp ha).comp (infShiftOp ha).adjoint := rfl

lemma isCompactOperator_infKernelOp {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    IsCompactOperator (infKernelOp ha) :=
  (isCompactOperator_infShiftOp ha).comp_clm (infShiftOp ha).adjoint

lemma isSelfAdjoint_infKernelOp {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    IsSelfAdjoint (infKernelOp ha) := by
  rw [IsSelfAdjoint, infKernelOp, star_eq_adjoint, adjoint_comp, adjoint_adjoint]

lemma re_inner_infKernelOp_nonneg {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a)
    (y : StateSpace) :
    0 ≤ (⟪infKernelOp ha y, y⟫_ℂ).re := by
  rw [infKernelOp, comp_apply, ← (infShiftOp ha).adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_nonneg ‖(infShiftOp ha).adjoint y‖

lemma norm_infShiftOp_sq {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    ‖infShiftOp ha‖ ^ 2 = ‖infKernelOp ha‖ := by
  have h1 : ‖(infShiftOp ha).adjoint‖ = ‖infShiftOp ha‖ := LinearIsometryEquiv.norm_map _ _
  have h2 : (infShiftOp ha).comp (infShiftOp ha).adjoint =
      (infShiftOp ha).adjoint.adjoint.comp (infShiftOp ha).adjoint := by
    rw [adjoint_adjoint]
  rw [infKernelOp, h2, norm_adjoint_comp_self, h1, sq]

/-- Block-matrix entry formula for $Q$ matching Theorem 3.2:
$$\langle e_{p, k}, Q e_{q, n} \rangle = \sum_{s=0}^{\infty} a_{k, s+p} \overline{a_{n, s+q}}.$$ -/
lemma inner_infKernelOp_basis {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a)
    (p q k n : ℕ) :
    ⟪(lp.single 2 p (stdSeqBasis k) : StateSpace),
      infKernelOp ha (lp.single 2 q (stdSeqBasis n) : StateSpace)⟫_ℂ =
      ∑' s : ℕ, a (s + p) k * star (a (s + q) n) := by
  rw [infKernelOp, comp_apply]
  refine (inner_conj_symm _ _).symm.trans ?_
  refine (congrArg (starRingEnd ℂ)
    ((infShiftOp ha).adjoint_inner_right
      ((infShiftOp ha).adjoint (lp.single 2 q (stdSeqBasis n) : StateSpace))
      (lp.single 2 p (stdSeqBasis k) : StateSpace)).symm).trans ?_
  refine (inner_conj_symm _ _).trans ?_
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun r ↦ ?_
  rw [infShiftOp_adjoint_apply ha, infShiftOp_adjoint_apply ha, RCLike.inner_apply']
  have hp :
      (∑' s : ℕ, ⟪a (s + r), (lp.single 2 p (stdSeqBasis k) : StateSpace) s⟫_ℂ) =
        star (a (r + p) k) := by
    rw [tsum_eq_single p]
    · rw [lp.single_apply, Pi.single_eq_same, stdSeqBasis_apply, lp.inner_single_right, add_comm]
      simp
    · intro s hs; rw [lp.single_apply, Pi.single_eq_of_ne hs, inner_zero_right]
  have hq :
      (∑' s : ℕ, ⟪a (s + r), (lp.single 2 q (stdSeqBasis n) : StateSpace) s⟫_ℂ) =
        star (a (r + q) n) := by
    rw [tsum_eq_single q]
    · rw [lp.single_apply, Pi.single_eq_same, stdSeqBasis_apply, lp.inner_single_right, add_comm]
      simp
    · intro s hs; rw [lp.single_apply, Pi.single_eq_of_ne hs, inner_zero_right]
  rw [hp, hq]
  change star (star (a (r + p) k)) * star (a (r + q) n) = _
  rw [star_star]

/-- Existence of a unit eigenvector of $Q$ corresponding to its largest eigenvalue
$\nu^2 = \|Q\|$. -/
theorem exists_unit_eigenvector_infKernelOp {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    ∃ g : StateSpace, ‖g‖ = 1 ∧ infKernelOp ha g = (‖infKernelOp ha‖ : ℂ) • g := by
  have : Nontrivial StateSpace := by
    refine ⟨⟨(lp.single 2 0 (stdSeqBasis 0) : StateSpace), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun z : StateSpace ↦ z 0 0) h
    simp at h0
  exact exists_unit_eigenvector_of_isCompact_isSelfAdjoint_nonneg
    (isCompactOperator_infKernelOp ha)
    (isSelfAdjoint_infKernelOp ha)
    (re_inner_infKernelOp_nonneg ha)

/-- Finite-horizon truncation of a coefficient sequence at index $N$. -/
noncomputable def truncSeq (N : ℕ) (a : ℕ → SeqL2) (j : ℕ) : SeqL2 :=
  if j ≤ N then a j else 0

lemma hasFiniteKernelEnergy_truncSeq (N : ℕ) (a : ℕ → SeqL2) :
    HasFiniteKernelEnergy (truncSeq N a) := by
  constructor
  · refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj ↦ ?_
    have hj' : ¬ j ≤ N := by simp only [Finset.mem_range, not_lt] at hj; omega
    simp [truncSeq, hj']
  · refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj ↦ ?_
    have hj' : ¬ j ≤ N := by simp only [Finset.mem_range, not_lt] at hj; omega
    simp [truncSeq, hj']

/-- Isometric embedding of `FinSpace N` into `StateSpace` by zero-padding. -/
noncomputable def embedFinSpace (N : ℕ) : FinSpace N →ₗᵢ[ℂ] StateSpace where
  toFun x := ⟨fun p ↦ if h : p < N + 1 then x.ofLp ⟨p, h⟩ else 0, memℓp_gen (by
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun p hp ↦ ?_
    have hp' : ¬ p < N + 1 := by simp only [Finset.mem_range, not_lt] at hp; omega
    simp [hp'])⟩
  map_add' x y := by
    refine lp.ext (funext fun p ↦ ?_)
    change (if h : p < N + 1 then (x + y).ofLp ⟨p, h⟩ else 0) =
      (if h : p < N + 1 then x.ofLp ⟨p, h⟩ else 0) + (if h : p < N + 1 then y.ofLp ⟨p, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    refine lp.ext (funext fun p ↦ ?_)
    change (if h : p < N + 1 then (c • x).ofLp ⟨p, h⟩ else 0) =
      c • (if h : p < N + 1 then x.ofLp ⟨p, h⟩ else 0)
    split_ifs <;> simp
  norm_map' x := by
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two ‖(⟨_, _⟩ : StateSpace)‖,
      h2, lp.norm_rpow_eq_tsum (by simp), PiLp.norm_sq_eq_of_L2]
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun p hp ↦ ?_]
    · refine Finset.sum_bij (fun p hp ↦ ⟨p, Finset.mem_range.mp hp⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩)
        (fun p hp ↦ ?_)
      have hp' : p < N + 1 := Finset.mem_range.mp hp
      change ‖if h : p < N + 1 then x.ofLp ⟨p, h⟩ else 0‖ ^ 2 = ‖x.ofLp ⟨p, hp'⟩‖ ^ 2
      rw [dite_eq_left_of_eq_true (eq_true hp')]
      exact Real.rpow_two _
    · have hp' : ¬ p < N + 1 := by simp only [Finset.mem_range, not_lt] at hp; omega
      change ‖if h : p < N + 1 then x.ofLp ⟨p, h⟩ else 0‖ ^ 2 = 0
      rw [dite_eq_right_of_eq_false (eq_false hp'), norm_zero]
      norm_num

@[simp]
lemma embedFinSpace_apply (N : ℕ) (x : FinSpace N) (p : ℕ) :
    embedFinSpace N x p = if h : p < N + 1 then x.ofLp ⟨p, h⟩ else 0 :=
  rfl

/-- Orthogonal truncation projection from `StateSpace` onto `FinSpace N`. -/
noncomputable def projFinSpace (N : ℕ) : StateSpace →L[ℂ] FinSpace N :=
  (embedFinSpace N).toContinuousLinearMap.adjoint

lemma projFinSpace_apply (N : ℕ) (y : StateSpace) (p : Fin (N + 1)) :
    (projFinSpace N y).ofLp p = y p.1 := by
  let z : FinSpace N := WithLp.toLp 2 (fun q : Fin (N + 1) ↦ y q.1)
  suffices h : projFinSpace N y = z by rw [h]
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [projFinSpace, adjoint_inner_right]
  rw [LinearIsometry.coe_toContinuousLinearMap, lp.inner_eq_tsum, PiLp.inner_apply,
    tsum_eq_sum (s := Finset.range (N + 1))]
  · refine Finset.sum_bij (fun q hq ↦ ⟨q, Finset.mem_range.mp hq⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩)
      (fun q hq ↦ ?_)
    have hq' : q < N + 1 := Finset.mem_range.mp hq
    rw [embedFinSpace_apply, dite_eq_left_of_eq_true (eq_true hq')]
  · intro q hq
    have hq' : ¬ q < N + 1 := by simp only [Finset.mem_range, not_lt] at hq; omega
    rw [embedFinSpace_apply, dite_eq_right_of_eq_false (eq_false hq'), inner_zero_left]

lemma infKernelOp_truncSeq_eq (N : ℕ) (a : ℕ → SeqL2) :
    infKernelOp (hasFiniteKernelEnergy_truncSeq N a) =
      (embedFinSpace N).toContinuousLinearMap.comp
        ((finKernelOp N a).comp (projFinSpace N)) := by
  refine ContinuousLinearMap.ext fun y ↦ lp.ext (funext fun p ↦ ?_)
  have hadj (r : ℕ) :
      ((infShiftOp (hasFiniteKernelEnergy_truncSeq N a)).adjoint y) r =
        if h : r < N + 1 then
          ((finShiftOp N a).adjoint (projFinSpace N y)).ofLp ⟨r, h⟩
        else 0 := by
    rw [infShiftOp_adjoint_apply (hasFiniteKernelEnergy_truncSeq N a)]
    split_ifs with hr
    · rw [finShiftOp_adjoint_apply, tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_bij (fun q hq ↦ ⟨q, Finset.mem_range.mp hq⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Fin.val h)
          (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩)
          (fun q hq ↦ ?_)
        dsimp
        rw [projFinSpace_apply]
        by_cases hqr : q + r ≤ N
        · simp [truncSeq, hqr]
        · have hnot : ¬ q + r ≤ N := hqr
          simp [truncSeq, hnot]
      · intro q hq
        have hq' : ¬ q + r ≤ N := by
          simp only [Finset.mem_range, not_lt] at hq
          omega
        simp [truncSeq, hq']
    · rw [tsum_eq_single 0]
      · have hrN : ¬ r ≤ N := by omega
        have h0 : truncSeq N a (0 + r) = 0 := by simp [truncSeq, hrN]
        rw [h0, inner_zero_left]
      · intro q _
        have hqr : ¬ q + r ≤ N := by omega
        have hq : truncSeq N a (q + r) = 0 := by simp [truncSeq, hqr]
        rw [hq, inner_zero_left]
  have happly (z : SeqL2) (u : ℕ) :
      (infShiftOp (hasFiniteKernelEnergy_truncSeq N a) z) u =
        ∑' q : ℕ, z q • truncSeq N a (u + q) := by
    have hsum : HasSum (fun q ↦
          ⟪stdSeqBasis q, z⟫_ℂ • infShiftCol (hasFiniteKernelEnergy_truncSeq N a) q)
        (infShiftOp (hasFiniteKernelEnergy_truncSeq N a) z) :=
      stdSeqBasis.hasSum_columnOperator_apply
        (infShiftColFamily (hasFiniteKernelEnergy_truncSeq N a)) z
    have heval := (lp.evalCLM ℂ (fun _ : ℕ => SeqL2) 2 u).hasSum hsum
    refine heval.tsum_eq.symm.trans (tsum_congr fun q ↦ ?_)
    have hzq : ⟪stdSeqBasis q, z⟫_ℂ = z q := by
      rw [stdSeqBasis_apply, lp.inner_single_left]; simp
    change ⟪stdSeqBasis q, z⟫_ℂ • truncSeq N a (u + q) = z q • truncSeq N a (u + q)
    rw [hzq]
  rw [infKernelOp, comp_apply, happly, comp_apply, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, embedFinSpace_apply]
  simp_rw [hadj]
  split_ifs with hp
  · rw [finKernelOp_def, comp_apply, finShiftOp_apply, tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_bij (fun q hq ↦ ⟨q, Finset.mem_range.mp hq⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩)
        (fun q hq ↦ ?_)
      have hq' : q < N + 1 := Finset.mem_range.mp hq
      rw [dite_eq_left_of_eq_true (eq_true hq')]
      by_cases hpq : p + q ≤ N
      · simp [truncSeq, hpq]
      · simp [truncSeq, hpq]
    · intro q hq
      have hq' : ¬ q < N + 1 := by simp only [Finset.mem_range, not_lt] at hq; omega
      rw [dite_eq_right_of_eq_false (eq_false hq'), zero_smul]
  · rw [tsum_eq_single 0]
    · have hpN : ¬ p ≤ N := by omega
      have h0 : truncSeq N a (p + 0) = 0 := by simp [truncSeq, hpN]
      rw [h0, smul_zero]
    · intro q _
      have hpq : ¬ p + q ≤ N := by omega
      have hq : truncSeq N a (p + q) = 0 := by simp [truncSeq, hpq]
      rw [hq, smul_zero]

lemma isCompactOperator_finKernelOp (N : ℕ) (a : ℕ → SeqL2) :
    IsCompactOperator (finKernelOp N a) := by
  have heq : finKernelOp N a =
      (projFinSpace N).comp ((infKernelOp (hasFiniteKernelEnergy_truncSeq N a)).comp
        (embedFinSpace N).toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    apply PiLp.ext
    intro p
    rw [comp_apply, comp_apply, infKernelOp_truncSeq_eq, comp_apply, comp_apply,
      projFinSpace_apply]
    have hx : projFinSpace N (embedFinSpace N x) = x := by
      apply PiLp.ext
      intro q
      rw [projFinSpace_apply, embedFinSpace_apply, dite_eq_left_of_eq_true (eq_true q.2)]
    rw [LinearIsometry.coe_toContinuousLinearMap, hx, embedFinSpace_apply,
      dite_eq_left_of_eq_true (eq_true p.2)]
  rw [heq]
  exact ((isCompactOperator_infKernelOp (hasFiniteKernelEnergy_truncSeq N a)).clm_comp
    (projFinSpace N)).comp_clm (embedFinSpace N).toContinuousLinearMap

/-- Existence of a unit eigenvector of $Q_N$ corresponding to its largest eigenvalue
$\nu_N^2 = \|Q_N\|$. -/
theorem exists_unit_eigenvector_finKernelOp (N : ℕ) (a : ℕ → SeqL2) :
    ∃ g : FinSpace N, ‖g‖ = 1 ∧ finKernelOp N a g = (‖finKernelOp N a‖ : ℂ) • g := by
  have : Nontrivial (FinSpace N) := by
    refine ⟨⟨WithLp.toLp 2 (Pi.single 0 (stdSeqBasis 0)), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun z : FinSpace N ↦ z.ofLp 0 0) h
    simp at h0
  exact exists_unit_eigenvector_of_isCompact_isSelfAdjoint_nonneg
    (isCompactOperator_finKernelOp N a)
    (isSelfAdjoint_finKernelOp N a)
    (re_inner_finKernelOp_nonneg N a)

lemma norm_infKernelOp_truncSeq (N : ℕ) (a : ℕ → SeqL2) :
    ‖infKernelOp (hasFiniteKernelEnergy_truncSeq N a)‖ = ‖finKernelOp N a‖ := by
  rw [infKernelOp_truncSeq_eq]
  apply le_antisymm
  · calc
      ‖(embedFinSpace N).toContinuousLinearMap.comp ((finKernelOp N a).comp (projFinSpace N))‖
        ≤ ‖(embedFinSpace N).toContinuousLinearMap‖ *
            ‖(finKernelOp N a).comp (projFinSpace N)‖ :=
          opNorm_comp_le _ _
      _ ≤ 1 * (‖finKernelOp N a‖ * ‖projFinSpace N‖) := by
          gcongr
          · exact (embedFinSpace N).norm_toContinuousLinearMap_le
          · exact opNorm_comp_le _ _
      _ ≤ ‖finKernelOp N a‖ := by
          have hp : ‖projFinSpace N‖ ≤ 1 := by
            rw [projFinSpace, LinearIsometryEquiv.norm_map]
            exact (embedFinSpace N).norm_toContinuousLinearMap_le
          nlinarith [norm_nonneg (finKernelOp N a)]
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : projFinSpace N (embedFinSpace N x) = x := by
      apply PiLp.ext
      intro p
      rw [projFinSpace_apply, embedFinSpace_apply, dite_eq_left_of_eq_true (eq_true p.2)]
    have hnorm : ‖embedFinSpace N ((finKernelOp N a) x)‖ = ‖finKernelOp N a x‖ :=
      (embedFinSpace N).norm_map _
    calc
      ‖finKernelOp N a x‖
        = ‖((embedFinSpace N).toContinuousLinearMap.comp
            ((finKernelOp N a).comp (projFinSpace N))) (embedFinSpace N x)‖ := by
          rw [comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap, hx, hnorm]
      _ ≤ ‖(embedFinSpace N).toContinuousLinearMap.comp
            ((finKernelOp N a).comp (projFinSpace N))‖ * ‖embedFinSpace N x‖ :=
          le_opNorm _ _
      _ = ‖(embedFinSpace N).toContinuousLinearMap.comp
            ((finKernelOp N a).comp (projFinSpace N))‖ * ‖x‖ := by
          rw [(embedFinSpace N).norm_map]

private lemma tsum_pair_shift_eq {f : ℕ → ℝ} (hf0 : ∀ j : ℕ, 0 ≤ f j)
    (hf : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) * f j)) :
    (∑' q : ℕ, ∑' p : ℕ, f (p + q)) = ∑' j : ℕ, ((j : ℝ) + 1) * f j := by
  have hfib (j : ℕ) : (∑' _ : Fin (j + 1), f j) = ((j : ℝ) + 1) * f j := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  have hsum_fib : Summable (fun j : ℕ ↦ ∑' _ : Fin (j + 1), f j) :=
    hf.congr fun j ↦ (hfib j).symm
  have hsigma : Summable (fun ji : Σ j : ℕ, Fin (j + 1) ↦ f ji.1) :=
    (summable_sigma_of_nonneg (fun ji ↦ hf0 ji.1)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hsum_fib⟩
  have hpair : Summable (fun pq : ℕ × ℕ ↦ f (pq.1 + pq.2)) := by
    rw [← Equiv.summable_iff antidiagEquiv]
    exact hsigma.congr fun ⟨j, ⟨i, hi⟩⟩ ↦ by
      change f j = f (i + (j - i))
      congr 1; omega
  have hf_sum : Summable f := by
    refine hf.of_nonneg_of_le hf0 fun j ↦ ?_
    nlinarith [hf0 j]
  have hpair_swap : Summable (fun qp : ℕ × ℕ ↦ f (qp.2 + qp.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hpair
  calc
    (∑' q : ℕ, ∑' p : ℕ, f (p + q))
      = ∑' qp : ℕ × ℕ, f (qp.2 + qp.1) :=
          (hpair_swap.tsum_prod' (fun q ↦ (summable_nat_add_iff q).mpr hf_sum)).symm
    _ = ∑' pq : ℕ × ℕ, f (pq.1 + pq.2) :=
          (Equiv.prodComm ℕ ℕ).tsum_eq (fun pq : ℕ × ℕ ↦ f (pq.1 + pq.2))
    _ = ∑' ji : Σ j : ℕ, Fin (j + 1), f ji.1 := by
          rw [← Equiv.tsum_eq antidiagEquiv]
          exact tsum_congr fun ⟨j, ⟨i, hi⟩⟩ ↦ by
            change f (i + (j - i)) = f j
            congr 1; omega
    _ = ∑' j : ℕ, ∑' _ : Fin (j + 1), f j :=
          hsigma.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)
    _ = ∑' j : ℕ, ((j : ℝ) + 1) * f j := tsum_congr hfib

/-- Norm convergence $\|Q - \tilde{Q}_N\| \to 0$ and $\nu_N^2 = \|Q_N\| \to \|Q\| = \nu^2$
matching equation `(13)`. -/
theorem tendsto_finKernelOp_norm {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    Tendsto (fun N : ℕ ↦ ‖finKernelOp N a‖) atTop (nhds ‖infKernelOp ha‖) := by
  have hshift_sq_tendsto :
      Tendsto (fun N : ℕ ↦
          ‖infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a)‖ ^ 2)
        atTop (nhds 0) := by
    have hdiff_eq (N : ℕ) :
        infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a) =
          stdSeqBasis.columnOperator
            (infShiftColFamily ha - infShiftColFamily (hasFiniteKernelEnergy_truncSeq N a)) := by
      rw [map_sub]; rfl
    have hnorm_le (N : ℕ) :
        ‖infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a)‖ ^ 2 ≤
          ∑' j : ℕ, ((j + (N + 1) : ℕ) + 1 : ℝ) * ‖a (j + (N + 1))‖ ^ 2 := by
      have h1 : ‖infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a)‖ ≤
          ‖infShiftColFamily ha - infShiftColFamily (hasFiniteKernelEnergy_truncSeq N a)‖ := by
        rw [hdiff_eq]
        exact stdSeqBasis.norm_columnOperator_apply_le _
      have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
      calc
        ‖infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a)‖ ^ 2
          ≤ ‖infShiftColFamily ha -
              infShiftColFamily (hasFiniteKernelEnergy_truncSeq N a)‖ ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
        _ = ∑' q : ℕ, ∑' p : ℕ, ‖a (p + q) - truncSeq N a (p + q)‖ ^ 2 := by
            rw [← Real.rpow_two, h2, lp.norm_rpow_eq_tsum (by simp)]
            refine tsum_congr fun q ↦ ?_
            rw [← h2, Real.rpow_two, ← Real.rpow_two, h2, lp.norm_rpow_eq_tsum (by simp)]
            refine tsum_congr fun p ↦ ?_
            rw [← h2, Real.rpow_two]
            rfl
        _ = ∑' j : ℕ, ((j : ℝ) + 1) * ‖a j - truncSeq N a j‖ ^ 2 := by
            refine tsum_pair_shift_eq (fun _ ↦ sq_nonneg _)
              (f := fun j ↦ ‖a j - truncSeq N a j‖ ^ 2) ?_
            refine ha.2.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
            by_cases hj : j ≤ N
            · simp only [truncSeq, hj, ↓reduceIte, sub_self, norm_zero, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
              positivity
            · simp only [truncSeq, hj, ↓reduceIte, sub_zero, le_rfl]
        _ = ∑' j : ℕ, ((j + (N + 1) : ℕ) + 1 : ℝ) * ‖a (j + (N + 1))‖ ^ 2 := by
            have hsum_diff :
                Summable (fun j : ℕ ↦ ((j : ℝ) + 1) * ‖a j - truncSeq N a j‖ ^ 2) := by
              refine ha.2.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
              by_cases hj : j ≤ N
              · simp only [truncSeq, hj, ↓reduceIte, sub_self, norm_zero, ne_eq,
                  OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
                positivity
              · simp only [truncSeq, hj, ↓reduceIte, sub_zero, le_rfl]
            rw [← hsum_diff.sum_add_tsum_nat_add (N + 1)]
            have hzero :
                (∑ i ∈ Finset.range (N + 1),
                  ((i : ℝ) + 1) * ‖a i - truncSeq N a i‖ ^ 2) = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              simp [truncSeq, hi']
            rw [hzero, zero_add]
            refine tsum_congr fun j ↦ ?_
            have hj : ¬ j + (N + 1) ≤ N := by omega
            simp [truncSeq, hj]
    have htail_tendsto :
        Tendsto (fun N : ℕ ↦ ∑' j : ℕ, ((j + (N + 1) : ℕ) + 1 : ℝ) * ‖a (j + (N + 1))‖ ^ 2)
          atTop (nhds 0) := by
      have heq (N : ℕ) :
          (∑' j : ℕ, ((j + (N + 1) : ℕ) + 1 : ℝ) * ‖a (j + (N + 1))‖ ^ 2) =
            (∑' j : ℕ, ((j : ℝ) + 1) * ‖a j‖ ^ 2) -
              ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * ‖a i‖ ^ 2 := by
        linarith [ha.2.sum_add_tsum_nat_add (N + 1)]
      simp_rw [heq]
      have hpartial : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * ‖a i‖ ^ 2)
          atTop (nhds (∑' i : ℕ, ((i : ℝ) + 1) * ‖a i‖ ^ 2)) :=
        ha.2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hsub : Tendsto (fun N : ℕ ↦
          (∑' j : ℕ, ((j : ℝ) + 1) * ‖a j‖ ^ 2) -
            ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * ‖a i‖ ^ 2)
          atTop (nhds ((∑' j : ℕ, ((j : ℝ) + 1) * ‖a j‖ ^ 2) -
            (∑' i : ℕ, ((i : ℝ) + 1) * ‖a i‖ ^ 2))) :=
        tendsto_const_nhds.sub hpartial
      rwa [sub_self] at hsub
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hnorm_le htail_tendsto
  have hshift_tendsto :
      Tendsto (fun N : ℕ ↦ ‖infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a)‖)
        atTop (nhds 0) := by
    have hsqrt := hshift_sq_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hker_tendsto :
      Tendsto (fun N : ℕ ↦
          ‖infKernelOp ha - infKernelOp (hasFiniteKernelEnergy_truncSeq N a)‖)
        atTop (nhds 0) := by
    have hbound (N : ℕ) :
        ‖infKernelOp ha - infKernelOp (hasFiniteKernelEnergy_truncSeq N a)‖ ≤
          (2 * ‖infShiftOp ha‖ +
            ‖infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a)‖) *
            ‖infShiftOp ha - infShiftOp (hasFiniteKernelEnergy_truncSeq N a)‖ := by
      set A := infShiftOp ha
      set AN := infShiftOp (hasFiniteKernelEnergy_truncSeq N a)
      have hdecomp : A.comp A.adjoint - AN.comp AN.adjoint =
          (A - AN).comp A.adjoint + AN.comp (A.adjoint - AN.adjoint) := by
        ext x; simp
      have hadj_diff : ‖A.adjoint - AN.adjoint‖ = ‖A - AN‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      have hAN_norm : ‖AN‖ ≤ ‖A‖ + ‖A - AN‖ := by
        calc
          ‖AN‖ = ‖A - (A - AN)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖A‖ + ‖A - AN‖ := norm_sub_le _ _
      calc
        ‖A.comp A.adjoint - AN.comp AN.adjoint‖
          ≤ ‖(A - AN).comp A.adjoint‖ + ‖AN.comp (A.adjoint - AN.adjoint)‖ := by
              rw [hdecomp]; exact norm_add_le _ _
        _ ≤ ‖A - AN‖ * ‖A.adjoint‖ + ‖AN‖ * ‖A.adjoint - AN.adjoint‖ :=
              add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ ‖A - AN‖ * ‖A‖ + (‖A‖ + ‖A - AN‖) * ‖A - AN‖ := by
              rw [LinearIsometryEquiv.norm_map, hadj_diff]
              gcongr
        _ = (2 * ‖A‖ + ‖A - AN‖) * ‖A - AN‖ := by ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using ((tendsto_const_nhds.add hshift_tendsto).mul hshift_tendsto)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hker_tendsto
  rw [Real.norm_eq_abs, ← norm_infKernelOp_truncSeq N a, norm_sub_rev]
  exact abs_norm_sub_norm_le _ _

end InfiniteHorizon

end Papers.arxiv_2510_14033
