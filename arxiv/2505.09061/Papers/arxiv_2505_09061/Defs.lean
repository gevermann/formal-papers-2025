module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halyun Jeong, Deanna Needell, Chi-Hao Wu,
   "A federated Kaczmarz algorithm", arXiv:2505.09061v1, https://arxiv.org/abs/2505.09061v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Shared Definitions for the Federated Kaczmarz Algorithm

This module defines the Euclidean, linear-algebraic, analytic, and Markov-chain objects used
throughout the formalization of *A federated Kaczmarz algorithm* (`arXiv:2505.09061`):
block-partitioned linear systems and client solution subspaces, finite sampling distributions
including Strohmer–Vershynin row probabilities, orthogonal hyperplane projections and decay
objectives, the local smooth implicit function theorem, and discrete-choice Markov kernels for
classical randomized Kaczmarz.

## Main declarations

* `FedKaczmarz.blockStackMatrix`, `FedKaczmarz.blockStackVec`, `FedKaczmarz.clientAffineSet`,
  `FedKaczmarz.clientSubspace`, `FedKaczmarz.isOverdeterminedZero`: block-partitioned systems,
  client affine solution sets (`\label{introeq2}`), homogeneous client subspaces
  (`\label{introassumption2}`), and overdetermined zero-solution uniqueness
  (`\label{introassumption1}`).
* `FedKaczmarz.probMeasuresWithSupport`, `FedKaczmarz.uniformFinsetPMF`,
  `FedKaczmarz.uniformCardSubsetPMF`, `FedKaczmarz.matrixRowVec`,
  `FedKaczmarz.frobenius_norm_sq_eq_sum_row`, `FedKaczmarz.strohmerVershyninPMF`: probability
  measures supported on a prescribed client subset (`\label{maineq1}`), uniform subset sampling, and
  Strohmer–Vershynin row sampling.
* `FedKaczmarz.orthHyperplaneProj`, `FedKaczmarz.subspaceResidual`, `FedKaczmarz.fedRKAvg`,
  `FedKaczmarz.activeClientSet`, `FedKaczmarz.fedRKSubsetDecay`, `FedKaczmarz.fedRKCardAvg`,
  `FedKaczmarz.fedRKAllSubsetAvg`: orthogonal projections onto `u⊥`, residuals `x - P_{C_s} x`,
  weighted decay objective (`\label{maineq3}`), active client sets `S_x`, scaling-invariant
  fixed-cardinality average, and all-subset expression (`\label{maineq7}`).
* `FedKaczmarz.implicitFunction_local_graph`: local smooth graph parameterization from the
  Implicit Function Theorem.
* `FedKaczmarz.weightedDiracKernel`, `FedKaczmarz.markovChainLaw_integral_norm_sq_le_pow`,
  `FedKaczmarz.rkAffineStep`, `FedKaczmarz.rkMarkovKernel`,
  `FedKaczmarz.integral_rkMarkovKernel_strohmerVershynin_norm_sq`, `FedKaczmarz.rkChainLaw`:
  discrete Markov kernels, multi-step geometric contraction bounds, and classical randomized
  Kaczmarz Markov chains (`\label{maineq4}`).

## Source correspondence

`sn-article.tex`:
* `\label{introeq2}`: `FedKaczmarz.clientAffineSet`, `FedKaczmarz.clientSubspace`.
* `\label{introassumption1}`, `\label{introassumption2}`: `FedKaczmarz.isOverdeterminedZero`.
* `\label{maineq1}`: `FedKaczmarz.probMeasuresWithSupport`.
* `\label{maineq3}`: `FedKaczmarz.orthHyperplaneProj`, `FedKaczmarz.subspaceResidual`,
  `FedKaczmarz.fedRKAvg`.
* Section 2.1 Implicit Function Theorem: `FedKaczmarz.implicitFunction_local_graph`.
* `\label{maineq4}`: `FedKaczmarz.rkAffineStep`, `FedKaczmarz.rkMarkovKernel`,
  `FedKaczmarz.rkChainLaw`.
* `\label{maineq7}`: `FedKaczmarz.activeClientSet`, `FedKaczmarz.fedRKSubsetDecay`,
  `FedKaczmarz.fedRKCardAvg`, `FedKaczmarz.fedRKAllSubsetAvg`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal ContDiff

namespace Papers.arxiv_2505_09061.FedKaczmarz

/-! ### 1. Block-partitioned linear systems and client subspaces -/

section BlockSystems

/-- Vertical stacking of client matrices `A i ∈ ℝ^{m_i × n}` over rows `(i, j)`. -/
def blockStackMatrix {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) :
    Matrix (Σ i : Fin M, Fin (m i)) (Fin n) ℝ :=
  Matrix.of fun r c ↦ A r.1 r.2 c

/-- Definitional expansion of `FedKaczmarz.blockStackMatrix`. -/
theorem blockStackMatrix_def {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) :
    blockStackMatrix A = Matrix.of fun r c ↦ A r.1 r.2 c := by rfl

/-- Entrywise evaluation of `FedKaczmarz.blockStackMatrix`. -/
@[simp, grind =]
theorem blockStackMatrix_apply {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (i : Fin M) (j : Fin (m i)) (c : Fin n) :
    blockStackMatrix A ⟨i, j⟩ c = A i j c := by rfl

/-- Vertical stacking of client right-hand side vectors `b i ∈ ℝ^{m_i}`. -/
def blockStackVec {M : ℕ} {m : Fin M → ℕ} (b : (i : Fin M) → Fin (m i) → ℝ) :
    (Σ i : Fin M, Fin (m i)) → ℝ :=
  fun r ↦ b r.1 r.2

/-- Definitional expansion of `FedKaczmarz.blockStackVec`. -/
theorem blockStackVec_def {M : ℕ} {m : Fin M → ℕ} (b : (i : Fin M) → Fin (m i) → ℝ) :
    blockStackVec b = fun r ↦ b r.1 r.2 := by rfl

/-- Coordinate evaluation of `FedKaczmarz.blockStackVec`. -/
@[simp, grind =]
theorem blockStackVec_apply {M : ℕ} {m : Fin M → ℕ} (b : (i : Fin M) → Fin (m i) → ℝ)
    (i : Fin M) (j : Fin (m i)) :
    blockStackVec b ⟨i, j⟩ = b i j := by rfl

/-- Client affine solution set `{x ∈ ℝ^n : A x = b}`. -/
def clientAffineSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A.toEuclideanLin x = WithLp.toLp 2 b}

/-- Definitional expansion of `FedKaczmarz.clientAffineSet`. -/
theorem clientAffineSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    clientAffineSet A b = {x | A.toEuclideanLin x = WithLp.toLp 2 b} := by rfl

/-- Membership criterion for `FedKaczmarz.clientAffineSet`. -/
@[simp, grind =]
theorem mem_clientAffineSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ clientAffineSet A b ↔ A.toEuclideanLin x = WithLp.toLp 2 b := by rfl

/-- Coordinate-level characterization of `FedKaczmarz.clientAffineSet`. -/
theorem mem_clientAffineSet_iff_mulVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ clientAffineSet A b ↔ A.mulVec x.ofLp = b := by
  rw [mem_clientAffineSet_iff, Matrix.toLpLin_apply]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp 2) h⟩

/-- Intersection of all client affine sets equals the solution set of the stacked system. -/
theorem iInter_clientAffineSet_eq {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (b : (i : Fin M) → Fin (m i) → ℝ) :
    (⋂ i : Fin M, clientAffineSet (A i) (b i)) =
      {x | (blockStackMatrix A).toEuclideanLin x = WithLp.toLp 2 (blockStackVec b)} := by
  ext x
  simp only [Set.mem_iInter, mem_clientAffineSet_iff_mulVec, Set.mem_ofPred_eq,
    Matrix.toLpLin_apply]
  refine ⟨fun hx ↦ congrArg (WithLp.toLp 2) (funext fun r ↦ ?_), fun h i ↦ funext fun j ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct, blockStackMatrix_def, blockStackVec_def] using
      congrFun (hx r.1) r.2
  · have := congrFun (congrArg WithLp.ofLp h) ⟨i, j⟩
    simpa [Matrix.mulVec, dotProduct, blockStackMatrix_def, blockStackVec_def] using this

/-- Client linear subspace `ker A` under the homogeneous zero-solution convention. -/
def clientSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker A.toEuclideanLin

/-- Definitional expansion of `FedKaczmarz.clientSubspace`. -/
theorem clientSubspace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    clientSubspace A = LinearMap.ker A.toEuclideanLin := by rfl

/-- Membership criterion for `FedKaczmarz.clientSubspace`. -/
@[simp, grind =]
theorem mem_clientSubspace_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ clientSubspace A ↔ A.toEuclideanLin x = 0 := by rfl

/-- As a set, `clientSubspace A` coincides with `clientAffineSet A 0`. -/
theorem coe_clientSubspace_eq_clientAffineSet_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (clientSubspace A : Set (EuclideanSpace ℝ (Fin n))) = clientAffineSet A 0 := by
  ext x
  simp [clientAffineSet_def, clientSubspace_def, WithLp.toLp_zero]

/-- Intersection of all client subspaces equals the kernel of `blockStackMatrix A`. -/
theorem iInf_clientSubspace_eq_ker_blockStackMatrix {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) :
    (⨅ i : Fin M, clientSubspace (A i)) = LinearMap.ker (blockStackMatrix A).toEuclideanLin := by
  ext x
  simp only [Submodule.mem_iInf, mem_clientSubspace_iff, LinearMap.mem_ker]
  refine ⟨fun hx ↦ WithLp.ofLp_injective 2 ?_, fun hx i ↦ WithLp.ofLp_injective 2 ?_⟩
  · ext ⟨i, j⟩
    have hi := congrFun (congrArg WithLp.ofLp (hx i)) j
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hi
  · ext j
    have hij := congrFun (congrArg WithLp.ofLp hx) ⟨i, j⟩
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hij

/-- Overdetermined zero-solution property: the stacked matrix `blockStackMatrix A` is injective
on `ℝ^n` (so `0` is the unique homogeneous solution). -/
def isOverdeterminedZero {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) : Prop :=
  Function.Injective (blockStackMatrix A).toEuclideanLin

/-- Definitional expansion of `FedKaczmarz.isOverdeterminedZero`. -/
theorem isOverdeterminedZero_def {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) :
    isOverdeterminedZero A ↔ Function.Injective (blockStackMatrix A).toEuclideanLin := by rfl

/-- Characterization of `isOverdeterminedZero` via trivial intersection of client subspaces. -/
theorem isOverdeterminedZero_iff_iInf_eq_bot {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) :
    isOverdeterminedZero A ↔ (⨅ i : Fin M, clientSubspace (A i)) = ⊥ := by
  rw [isOverdeterminedZero_def, ← LinearMap.ker_eq_bot,
    iInf_clientSubspace_eq_ker_blockStackMatrix]

/-- An overdetermined zero-solution block system automatically has total row count at least
the ambient dimension `n`. -/
theorem card_le_sum_of_isOverdeterminedZero {M n : ℕ} {m : Fin M → ℕ}
    {A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ} (hA : isOverdeterminedZero A) :
    n ≤ ∑ i : Fin M, m i := by
  have hker : LinearMap.ker (blockStackMatrix A).toEuclideanLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hA
  have hrank := LinearMap.finrank_range_add_finrank_ker (blockStackMatrix A).toEuclideanLin
  rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hrank
  have hle : Module.finrank ℝ (LinearMap.range (blockStackMatrix A).toEuclideanLin) ≤
      ∑ i : Fin M, m i := by
    calc Module.finrank ℝ (LinearMap.range (blockStackMatrix A).toEuclideanLin)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Σ i : Fin M, Fin (m i))) :=
          Submodule.finrank_le _
      _ = Fintype.card (Σ i : Fin M, Fin (m i)) := finrank_euclideanSpace
      _ = ∑ i : Fin M, m i := by simp
  linarith

end BlockSystems

/-! ### 2. Sampling distributions on clients and Strohmer–Vershynin rows -/

section SamplingLaws

/-- Set of probability mass functions on `Fin M` whose support equals `S`. -/
def probMeasuresWithSupport {M : ℕ} (S : Finset (Fin M)) : Set (PMF (Fin M)) :=
  {p : PMF (Fin M) | p.support = (S : Set (Fin M))}

/-- Definitional expansion of `FedKaczmarz.probMeasuresWithSupport`. -/
theorem probMeasuresWithSupport_def {M : ℕ} (S : Finset (Fin M)) :
    probMeasuresWithSupport S = {p : PMF (Fin M) | p.support = (S : Set (Fin M))} := by rfl

/-- Membership criterion for `FedKaczmarz.probMeasuresWithSupport`. -/
@[simp, grind =]
theorem mem_probMeasuresWithSupport_iff {M : ℕ} {S : Finset (Fin M)} {p : PMF (Fin M)} :
    p ∈ probMeasuresWithSupport S ↔ p.support = (S : Set (Fin M)) := by rfl

/-- Every `p ∈ probMeasuresWithSupport S` assigns strictly positive weight to every `s ∈ S`. -/
theorem apply_pos_of_mem_probMeasuresWithSupport {M : ℕ} {S : Finset (Fin M)}
    {p : PMF (Fin M)} (hp : p ∈ probMeasuresWithSupport S) {s : Fin M} (hs : s ∈ S) :
    0 < (p s).toReal := by
  have hsupp : s ∈ p.support := hp.symm ▸ hs
  have hne : p s ≠ 0 := (PMF.mem_support_iff p s).mp hsupp
  exact ENNReal.toReal_pos hne (PMF.apply_ne_top p s)

/-- The set of `p ∈ probMeasuresWithSupport S` is empty whenever `S` is empty. -/
@[simp]
theorem probMeasuresWithSupport_empty {M : ℕ} :
    probMeasuresWithSupport (∅ : Finset (Fin M)) = ∅ := by
  ext p
  simp only [mem_probMeasuresWithSupport_iff, Finset.coe_empty, Set.mem_empty_iff_false,
    iff_false]
  intro h
  obtain ⟨s, hs⟩ := p.support_nonempty
  rw [h] at hs
  exact hs

/-- Uniform probability mass function supported on a nonempty finite subset `S ⊆ Fin M`. -/
def uniformFinsetPMF {M : ℕ} (S : Finset (Fin M)) (hS : S.Nonempty) : PMF (Fin M) :=
  PMF.ofFinset (fun s ↦ if s ∈ S then ((S.card : ℝ≥0∞))⁻¹ else 0) S
    (by
      rw [Finset.sum_congr rfl fun s hs ↦ ite_eq_left hs, Finset.sum_const, nsmul_eq_mul]
      have hcard0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
      exact ENNReal.mul_inv_cancel hcard0 (ENNReal.natCast_ne_top S.card))
    (fun _ hs ↦ ite_eq_right hs)

/-- Definitional pointwise evaluation of `FedKaczmarz.uniformFinsetPMF`. -/
theorem uniformFinsetPMF_apply {M : ℕ} (S : Finset (Fin M)) (hS : S.Nonempty) (s : Fin M) :
    uniformFinsetPMF S hS s = if s ∈ S then ((S.card : ℝ≥0∞))⁻¹ else 0 := by rfl

/-- Real-valued weight of `uniformFinsetPMF S hS` at a member `s ∈ S`. -/
theorem uniformFinsetPMF_toReal_of_mem {M : ℕ} {S : Finset (Fin M)} (hS : S.Nonempty)
    {s : Fin M} (hs : s ∈ S) :
    (uniformFinsetPMF S hS s).toReal = (S.card : ℝ)⁻¹ := by
  rw [uniformFinsetPMF_apply, ite_eq_left hs, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `uniformFinsetPMF S hS` belongs to `probMeasuresWithSupport S`. -/
theorem uniformFinsetPMF_mem_probMeasuresWithSupport {M : ℕ} (S : Finset (Fin M))
    (hS : S.Nonempty) :
    uniformFinsetPMF S hS ∈ probMeasuresWithSupport S := by
  rw [mem_probMeasuresWithSupport_iff]
  ext s
  rw [PMF.mem_support_iff, Finset.mem_coe, uniformFinsetPMF_apply]
  by_cases hs : s ∈ S
  · simp [hs, ENNReal.natCast_ne_top]
  · simp [hs]

/-- Uniform distribution over all `N`-element subsets of `Fin M` (`N ≤ M`). -/
def uniformCardSubsetPMF (M N : ℕ) (hN : N ≤ M) : PMF (Finset (Fin M)) :=
  PMF.ofFinset
    (fun S ↦ if S ∈ (Finset.univ : Finset (Fin M)).powersetCard N
      then ((Nat.choose M N : ℝ≥0∞))⁻¹ else 0)
    ((Finset.univ : Finset (Fin M)).powersetCard N)
    (by
      have hcard : ((Finset.univ : Finset (Fin M)).powersetCard N).card = Nat.choose M N := by
        simp
      have hpos : 0 < Nat.choose M N := Nat.choose_pos hN
      rw [Finset.sum_congr rfl fun S hS ↦ ite_eq_left hS, Finset.sum_const, nsmul_eq_mul, hcard]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _))
    (fun _ hS ↦ ite_eq_right hS)

/-- Pointwise probability mass of `FedKaczmarz.uniformCardSubsetPMF`. -/
theorem uniformCardSubsetPMF_apply {M N : ℕ} (hN : N ≤ M) (S : Finset (Fin M)) :
    uniformCardSubsetPMF M N hN S =
      if S.card = N then ((Nat.choose M N : ℝ≥0∞))⁻¹ else 0 := by
  change (if S ∈ (Finset.univ : Finset (Fin M)).powersetCard N
    then ((Nat.choose M N : ℝ≥0∞))⁻¹ else 0) = _
  simp

/-- Real-valued weight of `uniformCardSubsetPMF M N hN` on any `N`-subset `S`. -/
theorem uniformCardSubsetPMF_toReal_of_card_eq {M N : ℕ} (hN : N ≤ M)
    {S : Finset (Fin M)} (hS : S.card = N) :
    (uniformCardSubsetPMF M N hN S).toReal = (Nat.choose M N : ℝ)⁻¹ := by
  rw [uniformCardSubsetPMF_apply, ite_eq_left hS, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Support characterization for `FedKaczmarz.uniformCardSubsetPMF`. -/
theorem mem_support_uniformCardSubsetPMF_iff {M N : ℕ} (hN : N ≤ M) (S : Finset (Fin M)) :
    S ∈ (uniformCardSubsetPMF M N hN).support ↔ S.card = N := by
  rw [PMF.mem_support_iff, uniformCardSubsetPMF_apply]
  by_cases hS : S.card = N
  · simp [hS, ENNReal.natCast_ne_top]
  · simp [hS]

/-- The `j`-th row of `A : Matrix (Fin m) (Fin n) ℝ` viewed in `EuclideanSpace ℝ (Fin n)`. -/
def matrixRowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.row j)

/-- Definitional expansion of `FedKaczmarz.matrixRowVec`. -/
theorem matrixRowVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    matrixRowVec A j = WithLp.toLp 2 (A.row j) := by rfl

/-- Coordinate evaluation of `FedKaczmarz.matrixRowVec`. -/
@[simp, grind =]
theorem matrixRowVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) (c : Fin n) :
    matrixRowVec A j c = A j c := by rfl

/-- Inner product with `matrixRowVec A j` equals coordinate `j` of `A.toEuclideanLin x`. -/
theorem inner_matrixRowVec_eq_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪matrixRowVec A j, x⟫_ℝ = A.toEuclideanLin x j := by
  simp only [PiLp.inner_apply, matrixRowVec_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm equals the sum of squared Euclidean row norms. -/
theorem frobenius_norm_sq_eq_sum_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin m, ‖matrixRowVec A j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [matrixRowVec_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- Sum of squared inner products `⟪matrixRowVec A j, x⟫^2` equals `‖A.toEuclideanLin x‖^2`. -/
theorem sum_sq_inner_matrixRowVec_eq_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin m, ⟪matrixRowVec A j, x⟫_ℝ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_matrixRowVec_eq_toEuclideanLin]

open scoped Matrix.Norms.Frobenius in
/-- Strohmer–Vershynin row sampling PMF `p_j = ‖a_j‖^2 / ‖A‖_F^2` for a nonzero matrix `A`. -/
def strohmerVershyninPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    PMF (Fin m) :=
  PMF.ofFinset
    (fun j ↦ ENNReal.ofReal (‖matrixRowVec A j‖ ^ 2 / ‖A‖ ^ 2))
    Finset.univ
    (by
      have hAnorm : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hA)
      have hsum : (∑ j : Fin m, ‖matrixRowVec A j‖ ^ 2 / ‖A‖ ^ 2) = 1 := by
        rw [← Finset.sum_div, ← frobenius_norm_sq_eq_sum_row A, div_self hAnorm.ne']
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity), hsum, ENNReal.ofReal_one])
    (fun j hj ↦ (hj (Finset.mem_univ j)).elim)

open scoped Matrix.Norms.Frobenius in
/-- Pointwise probability mass of `FedKaczmarz.strohmerVershyninPMF`. -/
theorem strohmerVershyninPMF_apply {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (j : Fin m) :
    strohmerVershyninPMF A hA j = ENNReal.ofReal (‖matrixRowVec A j‖ ^ 2 / ‖A‖ ^ 2) := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Real-valued weight of `FedKaczmarz.strohmerVershyninPMF`. -/
theorem strohmerVershyninPMF_toReal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (j : Fin m) :
    (strohmerVershyninPMF A hA j).toReal = ‖matrixRowVec A j‖ ^ 2 / ‖A‖ ^ 2 := by
  rw [strohmerVershyninPMF_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Support characterization for `FedKaczmarz.strohmerVershyninPMF`. -/
theorem mem_support_strohmerVershyninPMF_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (j : Fin m) :
    j ∈ (strohmerVershyninPMF A hA).support ↔ matrixRowVec A j ≠ 0 := by
  open scoped Matrix.Norms.Frobenius in
  have hAnorm : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hA)
  rw [PMF.mem_support_iff, strohmerVershyninPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right hAnorm, sq_pos_iff, norm_ne_zero_iff]

/-- Every matrix with nonzero rows has Strohmer–Vershynin support equal to `Set.univ`. -/
theorem strohmerVershyninPMF_support_eq_univ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (hrows : ∀ j : Fin m, matrixRowVec A j ≠ 0) :
    (strohmerVershyninPMF A hA).support = Set.univ := by
  ext j
  simp [mem_support_strohmerVershyninPMF_iff hA j, hrows j]

end SamplingLaws

/-! ### 3. Orthogonal hyperplane projections and federated Kaczmarz decay objectives -/

section HyperplaneProjections

/-- Orthogonal projection `(I - u u^T / ‖u‖^2) y` of `y` onto `u⊥` (evaluated to `y` when
`u = 0`). -/
def orthHyperplaneProj {n : ℕ} (u y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y - (⟪u, y⟫_ℝ / ‖u‖ ^ 2) • u

/-- Definitional expansion of `FedKaczmarz.orthHyperplaneProj`. -/
theorem orthHyperplaneProj_def {n : ℕ} (u y : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj u y = y - (⟪u, y⟫_ℝ / ‖u‖ ^ 2) • u := by rfl

/-- When `u = 0`, `orthHyperplaneProj 0 y = y`. -/
@[simp, grind =]
theorem orthHyperplaneProj_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj (0 : EuclideanSpace ℝ (Fin n)) y = y := by
  simp [orthHyperplaneProj]

/-- `orthHyperplaneProj` is linear in its second argument. -/
theorem orthHyperplaneProj_add {n : ℕ} (u y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj u (y₁ + y₂) =
      orthHyperplaneProj u y₁ + orthHyperplaneProj u y₂ := by
  simp only [orthHyperplaneProj, inner_add_right, add_div, add_smul]
  abel

/-- `orthHyperplaneProj` is homogeneous in its second argument. -/
theorem orthHyperplaneProj_smul_right {n : ℕ} (c : ℝ) (u y : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj u (c • y) = c • orthHyperplaneProj u y := by
  simp only [orthHyperplaneProj, inner_smul_right, mul_div_assoc, smul_sub, smul_smul]

/-- For nonzero `u`, `orthHyperplaneProj u y` is orthogonal to `u`. -/
theorem inner_orthHyperplaneProj_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪u, orthHyperplaneProj u y⟫_ℝ = 0 := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [orthHyperplaneProj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hu2, sub_self]

/-- Exact Pythagorean norm-squared identity for `orthHyperplaneProj` (valid for all `u`,
including `u = 0` where both sides equal `‖y‖^2`). -/
theorem norm_sq_orthHyperplaneProj {n : ℕ} (u y : EuclideanSpace ℝ (Fin n)) :
    ‖orthHyperplaneProj u y‖ ^ 2 = ‖y‖ ^ 2 - ⟪u, y⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu
    simp [orthHyperplaneProj]
  · have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [orthHyperplaneProj, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      div_pow, inner_smul_right, real_inner_comm y u]
    field_simp [hu2]
    ring

/-- Pointwise norm contraction for `orthHyperplaneProj`. -/
theorem norm_orthHyperplaneProj_le {n : ℕ} (u y : EuclideanSpace ℝ (Fin n)) :
    ‖orthHyperplaneProj u y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_orthHyperplaneProj]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Pointwise squared-norm contraction for `orthHyperplaneProj`. -/
theorem norm_sq_orthHyperplaneProj_le {n : ℕ} (u y : EuclideanSpace ℝ (Fin n)) :
    ‖orthHyperplaneProj u y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_orthHyperplaneProj_le u y) 2

/-- Scale invariance of `orthHyperplaneProj` in a nonzero normal `u`. -/
theorem orthHyperplaneProj_smul_left {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u y : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj (c • u) y = orthHyperplaneProj u y := by
  simp only [orthHyperplaneProj, inner_smul_left, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, smul_smul]
  congr 1
  congr 1
  field_simp [hc]

/-- Sign invariance of `orthHyperplaneProj` in `u`. -/
theorem orthHyperplaneProj_neg_left {n : ℕ} (u y : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj (-u) y = orthHyperplaneProj u y := by
  simpa using orthHyperplaneProj_smul_left (c := (-1 : ℝ)) (by norm_num) u y

/-- Projection along `u` fixes vectors already orthogonal to `u` added on the right. -/
theorem orthHyperplaneProj_add_orthogonal {n : ℕ} (u y z : EuclideanSpace ℝ (Fin n))
    (hz : ⟪u, z⟫_ℝ = 0) :
    orthHyperplaneProj u (y + z) = orthHyperplaneProj u y + z := by
  rw [orthHyperplaneProj_add, orthHyperplaneProj_def u z, hz, zero_div, zero_smul, sub_zero]

/-- Projection along `u` fixes vectors orthogonal to `u`. -/
theorem orthHyperplaneProj_eq_self_of_inner_eq_zero {n : ℕ} {u y : EuclideanSpace ℝ (Fin n)}
    (hy : ⟪u, y⟫_ℝ = 0) :
    orthHyperplaneProj u y = y := by
  rw [orthHyperplaneProj_def, hy, zero_div, zero_smul, sub_zero]

/-- Joint continuity of `orthHyperplaneProj` on `{p : E × E | p.1 ≠ 0}`. -/
theorem continuousOn_orthHyperplaneProj {n : ℕ} :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      orthHyperplaneProj p.1 p.2) {p | p.1 ≠ 0} := by
  intro p hp
  have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪q.1, q.2⟫_ℝ / ‖q.1‖ ^ 2) p := by
    refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
    · exact (continuous_fst.inner continuous_snd).continuousAt
    · exact ((continuous_norm.comp continuous_fst).pow 2).continuousAt
  exact (continuousAt_snd.sub (h1.smul continuousAt_fst)).continuousWithinAt

/-- Measurability of `orthHyperplaneProj` on `E × E`. -/
@[fun_prop]
theorem measurable_orthHyperplaneProj {n : ℕ} :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      orthHyperplaneProj p.1 p.2 := by
  change Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    p.2 - (⟪p.1, p.2⟫_ℝ / ‖p.1‖ ^ 2) • p.1
  fun_prop

/-- Subspace normal residual `x - P_C x`. -/
def subspaceResidual {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - C.starProjection x

/-- Definitional expansion of `FedKaczmarz.subspaceResidual`. -/
theorem subspaceResidual_def {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    subspaceResidual C x = x - C.starProjection x := by rfl

/-- `subspaceResidual C x` equals the orthogonal projection of `x` onto `Cᗮ`. -/
theorem subspaceResidual_eq_starProjection_orthogonal {n : ℕ}
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    subspaceResidual C x = Cᗮ.starProjection x :=
  (C.starProjection_orthogonal_val x).symm

/-- `subspaceResidual C x = 0` iff `x ∈ C`. -/
@[simp, grind =]
theorem subspaceResidual_eq_zero_iff {n : ℕ} {C : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    subspaceResidual C x = 0 ↔ x ∈ C := by
  rw [subspaceResidual_def, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- `subspaceResidual C` is invariant under translation by vectors in `C`. -/
theorem subspaceResidual_add_mem {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {x z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ C) :
    subspaceResidual C (x + z) = subspaceResidual C x := by
  simp only [subspaceResidual_def, map_add, Submodule.starProjection_eq_self_iff.mpr hz]
  abel

/-- `subspaceResidual C` is homogeneous. -/
@[simp, grind =]
theorem subspaceResidual_smul {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    subspaceResidual C (c • x) = c • subspaceResidual C x := by
  simp only [subspaceResidual_def, map_smul, smul_sub]

/-- `subspaceResidual C` is additive. -/
theorem subspaceResidual_add {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    subspaceResidual C (x + y) = subspaceResidual C x + subspaceResidual C y := by
  simp only [subspaceResidual_def, map_add]
  abel

/-- `subspaceResidual C x` is orthogonal to every element of `C`. -/
theorem inner_subspaceResidual_eq_zero_of_mem {n : ℕ}
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ C) :
    ⟪subspaceResidual C x, z⟫_ℝ = 0 :=
  C.starProjection_inner_eq_zero x z hz

/-- `⟪subspaceResidual C x, x⟫ = ‖subspaceResidual C x‖^2`. -/
theorem inner_subspaceResidual_self {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪subspaceResidual C x, x⟫_ℝ = ‖subspaceResidual C x‖ ^ 2 := by
  have horth : ⟪subspaceResidual C x, C.starProjection x⟫_ℝ = 0 :=
    inner_subspaceResidual_eq_zero_of_mem C x (C.starProjection_apply_mem x)
  have hdecomp : x = subspaceResidual C x + C.starProjection x := by
    rw [subspaceResidual_def]; abel
  conv_lhs => rhs; rw [hdecomp]
  rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]

/-- Pythagorean identity `‖C.starProjection x‖^2 + ‖subspaceResidual C x‖^2 = ‖x‖^2`. -/
theorem norm_sq_add_norm_sq_subspaceResidual {n : ℕ}
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖C.starProjection x‖ ^ 2 + ‖subspaceResidual C x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [subspaceResidual_eq_starProjection_orthogonal,
    ← C.norm_sq_eq_add_norm_sq_starProjection x]

/-- `‖subspaceResidual C x‖ ≤ ‖x‖`. -/
theorem norm_subspaceResidual_le {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖subspaceResidual C x‖ ≤ ‖x‖ := by
  rw [subspaceResidual_eq_starProjection_orthogonal]
  exact Cᗮ.norm_starProjection_apply_le x

/-- Continuity of `subspaceResidual C`. -/
@[continuity, fun_prop]
theorem continuous_subspaceResidual {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Continuous (subspaceResidual C) := by
  rw [show subspaceResidual C = fun x ↦ x - C.starProjection x
    from funext (subspaceResidual_def C)]
  fun_prop

/-- Weighted average squared-norm decay
`∑ s ∈ S, (p s).toReal * ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖^2`. -/
def fedRKAvg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (p : PMF (Fin M)) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ s ∈ S, (p s).toReal * ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2

/-- Definitional expansion of `FedKaczmarz.fedRKAvg`. -/
theorem fedRKAvg_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (p : PMF (Fin M)) (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKAvg C S p x y =
      ∑ s ∈ S, (p s).toReal * ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 := by rfl

/-- Nonnegativity of `FedKaczmarz.fedRKAvg`. -/
theorem fedRKAvg_nonneg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (p : PMF (Fin M)) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fedRKAvg C S p x y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Upper bound `fedRKAvg C S p x y ≤ ‖y‖^2` whenever `p ∈ probMeasuresWithSupport S`. -/
theorem fedRKAvg_le_norm_sq {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {S : Finset (Fin M)} {p : PMF (Fin M)} (hp : p ∈ probMeasuresWithSupport S)
    (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKAvg C S p x y ≤ ‖y‖ ^ 2 := by
  have hsum_one : ∑ s ∈ S, (p s).toReal = 1 := by
    have htsum : ∑ s : Fin M, p s = 1 := by
      have h := PMF.tsum_coe p
      rwa [tsum_fintype] at h
    have hsum_univ : ∑ s : Fin M, (p s).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top p s), htsum, ENNReal.toReal_one]
    rw [← hsum_univ]
    refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_
    have hsupp : p.support = (S : Set (Fin M)) := mem_probMeasuresWithSupport_iff.mp hp
    have hns : s ∉ p.support := fun hmem ↦ hs (by simpa [hsupp] using hmem)
    rw [PMF.mem_support_iff, not_ne_iff] at hns
    simp [hns]
  calc fedRKAvg C S p x y
      ≤ ∑ s ∈ S, (p s).toReal * ‖y‖ ^ 2 := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (norm_sq_orthHyperplaneProj_le _ _) ENNReal.toReal_nonneg
    _ = (∑ s ∈ S, (p s).toReal) * ‖y‖ ^ 2 := (Finset.sum_mul S _ _).symm
    _ = ‖y‖ ^ 2 := by rw [hsum_one, one_mul]

/-- Invariance of `fedRKAvg` under nonzero scaling of `x`. -/
theorem fedRKAvg_smul_left {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (p : PMF (Fin M)) {c : ℝ} (hc : c ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKAvg C S p (c • x) y = fedRKAvg C S p x y := by
  simp only [fedRKAvg_def, subspaceResidual_smul, orthHyperplaneProj_smul_left hc]

/-- Quadratic homogeneity of `fedRKAvg` in `y`. -/
theorem fedRKAvg_smul_right {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (p : PMF (Fin M)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    fedRKAvg C S p x (c • y) = c ^ 2 * fedRKAvg C S p x y := by
  simp only [fedRKAvg_def, orthHyperplaneProj_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Joint continuity of `(x, y) ↦ fedRKAvg C S p x y` on `{q | ∀ s ∈ S, q.1 ∉ C s}`. -/
theorem continuousOn_fedRKAvg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (p : PMF (Fin M)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fedRKAvg C S p q.1 q.2)
      {q | ∀ s ∈ S, q.1 ∉ C s} := by
  unfold fedRKAvg
  refine continuousOn_finsetSum S fun s hs ↦ ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
  have hcomp : ContinuousOn
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          orthHyperplaneProj z.1 z.2) ∘
        fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (subspaceResidual (C s) q.1, q.2))
      {q | ∀ s ∈ S, q.1 ∉ C s} := by
    refine continuousOn_orthHyperplaneProj.comp ?_ fun q hq ↦ ?_
    · exact ((continuous_subspaceResidual (C s)).comp continuous_fst).continuousOn.prodMk
        continuousOn_snd
    · simp only [Set.mem_ofPred_eq, ne_eq, subspaceResidual_eq_zero_iff]
      exact hq s hs
  exact hcomp

/-- Active client subset `S_x = {s ∈ S | x ∉ C s}` excluding clients whose subspace already
contains `x`. -/
def activeClientSet {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin M) := by
  classical exact S.filter fun s ↦ x ∉ C s

/-- Definitional expansion of `FedKaczmarz.activeClientSet`. -/
theorem activeClientSet_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    activeClientSet C S x = by classical exact S.filter fun s ↦ x ∉ C s := by rfl

/-- Membership criterion for `FedKaczmarz.activeClientSet`. -/
@[simp, grind =]
theorem mem_activeClientSet_iff {M n : ℕ} {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {S : Finset (Fin M)} {x : EuclideanSpace ℝ (Fin n)} {s : Fin M} :
    s ∈ activeClientSet C S x ↔ s ∈ S ∧ x ∉ C s := by
  classical simp [activeClientSet]

/-- Inclusion `activeClientSet C S x ⊆ S`. -/
theorem activeClientSet_subset {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    activeClientSet C S x ⊆ S := by
  intro s hs
  exact (mem_activeClientSet_iff.mp hs).1

/-- Active client set is invariant under nonzero scaling of `x`. -/
@[simp]
theorem activeClientSet_smul {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    activeClientSet C S (c • x) = activeClientSet C S x := by
  ext s
  simp only [mem_activeClientSet_iff, Submodule.smul_mem_iff _ hc]

/-- Subset-normalized decay average over the active subset `S_x` (returning `‖y‖^2` when
`S_x = ∅`, matching `1` on `S^{n-1}` and quadratic homogeneity on `ℝ^n`). -/
def fedRKSubsetDecay {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if hS : (activeClientSet C S x).Nonempty then
    fedRKAvg C (activeClientSet C S x) (uniformFinsetPMF (activeClientSet C S x) hS) x y
  else ‖y‖ ^ 2

/-- Evaluation of `fedRKSubsetDecay` when `S_x` is nonempty. -/
theorem fedRKSubsetDecay_of_nonempty {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {S : Finset (Fin M)} {x : EuclideanSpace ℝ (Fin n)}
    (hS : (activeClientSet C S x).Nonempty) (y : EuclideanSpace ℝ (Fin n)) :
    fedRKSubsetDecay C S x y =
      fedRKAvg C (activeClientSet C S x) (uniformFinsetPMF (activeClientSet C S x) hS) x y := by
  classical
  change (if h : (activeClientSet C S x).Nonempty then
      fedRKAvg C (activeClientSet C S x) (uniformFinsetPMF (activeClientSet C S x) h) x y
    else ‖y‖ ^ 2) = _
  exact dite_eq_left hS

/-- Evaluation of `fedRKSubsetDecay` when `S_x` is empty (`1` on the unit sphere). -/
theorem fedRKSubsetDecay_of_not_nonempty {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {S : Finset (Fin M)}
    {x : EuclideanSpace ℝ (Fin n)} (hS : ¬ (activeClientSet C S x).Nonempty)
    (y : EuclideanSpace ℝ (Fin n)) :
    fedRKSubsetDecay C S x y = ‖y‖ ^ 2 := by
  classical
  change (if h : (activeClientSet C S x).Nonempty then
      fedRKAvg C (activeClientSet C S x) (uniformFinsetPMF (activeClientSet C S x) h) x y
    else ‖y‖ ^ 2) = _
  exact dite_eq_right hS

/-- Nonnegativity of `FedKaczmarz.fedRKSubsetDecay`. -/
theorem fedRKSubsetDecay_nonneg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fedRKSubsetDecay C S x y := by
  by_cases hS : (activeClientSet C S x).Nonempty
  · rw [fedRKSubsetDecay_of_nonempty C hS]
    exact fedRKAvg_nonneg _ _ _ _ _
  · rw [fedRKSubsetDecay_of_not_nonempty C hS]
    exact sq_nonneg _

/-- Upper bound `fedRKSubsetDecay C S x y ≤ ‖y‖^2`. -/
theorem fedRKSubsetDecay_le_norm_sq {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKSubsetDecay C S x y ≤ ‖y‖ ^ 2 := by
  by_cases hS : (activeClientSet C S x).Nonempty
  · rw [fedRKSubsetDecay_of_nonempty C hS]
    exact fedRKAvg_le_norm_sq C (uniformFinsetPMF_mem_probMeasuresWithSupport _ hS) x y
  · rw [fedRKSubsetDecay_of_not_nonempty C hS]

/-- Invariance of `fedRKSubsetDecay` under nonzero scaling of `x`. -/
theorem fedRKSubsetDecay_smul_left {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) {c : ℝ} (hc : c ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKSubsetDecay C S (c • x) y = fedRKSubsetDecay C S x y := by
  by_cases hS : (activeClientSet C S x).Nonempty
  · have hSc : (activeClientSet C S (c • x)).Nonempty := by
      simpa [activeClientSet_smul C S hc x] using hS
    rw [fedRKSubsetDecay_of_nonempty C hSc, fedRKSubsetDecay_of_nonempty C hS]
    have heq : activeClientSet C S (c • x) = activeClientSet C S x :=
      activeClientSet_smul C S hc x
    simp only [fedRKAvg_def, heq, subspaceResidual_smul, orthHyperplaneProj_smul_left hc]
  · have hSc : ¬ (activeClientSet C S (c • x)).Nonempty := by
      simpa [activeClientSet_smul C S hc x] using hS
    rw [fedRKSubsetDecay_of_not_nonempty C hSc, fedRKSubsetDecay_of_not_nonempty C hS]

/-- Quadratic homogeneity of `fedRKSubsetDecay` in `y`. -/
theorem fedRKSubsetDecay_smul_right {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    fedRKSubsetDecay C S x (c • y) = c ^ 2 * fedRKSubsetDecay C S x y := by
  by_cases hS : (activeClientSet C S x).Nonempty
  · rw [fedRKSubsetDecay_of_nonempty C hS, fedRKSubsetDecay_of_nonempty C hS, fedRKAvg_smul_right]
  · rw [fedRKSubsetDecay_of_not_nonempty C hS, fedRKSubsetDecay_of_not_nonempty C hS, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]

/-- Fixed-cardinality subset average `g_N(x, y) = \binom{M}{N}^{-1} \sum_{|S|=N} g(S, x, y)`. -/
def fedRKCardAvg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (N : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Nat.choose M N : ℝ)⁻¹) *
    ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N, fedRKSubsetDecay C S x y

/-- Definitional expansion of `FedKaczmarz.fedRKCardAvg`. -/
theorem fedRKCardAvg_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (N : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKCardAvg C N x y = ((Nat.choose M N : ℝ)⁻¹) *
      ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N, fedRKSubsetDecay C S x y := by rfl

/-- Invariance of `fedRKCardAvg` under nonzero scaling of `x`. -/
theorem fedRKCardAvg_smul_left {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (N : ℕ) {c : ℝ} (hc : c ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKCardAvg C N (c • x) y = fedRKCardAvg C N x y := by
  simp only [fedRKCardAvg_def]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ fedRKSubsetDecay_smul_left C S hc x y

/-- Quadratic homogeneity of `fedRKCardAvg` in `y`. -/
theorem fedRKCardAvg_smul_right {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    fedRKCardAvg C N x (c • y) = c ^ 2 * fedRKCardAvg C N x y := by
  simp only [fedRKCardAvg_def]
  calc ((Nat.choose M N : ℝ)⁻¹) *
        ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N, fedRKSubsetDecay C S x (c • y)
      = ((Nat.choose M N : ℝ)⁻¹) *
          ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N,
            c ^ 2 * fedRKSubsetDecay C S x y := by
        congr 1
        exact Finset.sum_congr rfl fun S _ ↦ fedRKSubsetDecay_smul_right C S x c y
    _ = c ^ 2 * (((Nat.choose M N : ℝ)⁻¹) *
          ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N, fedRKSubsetDecay C S x y) := by
        rw [← Finset.mul_sum]; ring

/-- Nonnegativity of `FedKaczmarz.fedRKCardAvg`. -/
theorem fedRKCardAvg_nonneg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (N : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fedRKCardAvg C N x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ fedRKSubsetDecay_nonneg _ _ _ _)

/-- Upper bound `fedRKCardAvg C N x y ≤ ‖y‖^2` for `N ≤ M`. -/
theorem fedRKCardAvg_le_norm_sq {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {N : ℕ} (hN : N ≤ M) (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKCardAvg C N x y ≤ ‖y‖ ^ 2 := by
  have hpos : (0 : ℝ) < Nat.choose M N := Nat.cast_pos.mpr (Nat.choose_pos hN)
  have hcard : ((Finset.univ : Finset (Fin M)).powersetCard N).card = Nat.choose M N := by simp
  rw [fedRKCardAvg_def]
  calc ((Nat.choose M N : ℝ)⁻¹) *
        ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N, fedRKSubsetDecay C S x y
      ≤ ((Nat.choose M N : ℝ)⁻¹) *
          ∑ _S ∈ (Finset.univ : Finset (Fin M)).powersetCard N, ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun S _ ↦ fedRKSubsetDecay_le_norm_sq C S x y)
          (inv_nonneg.mpr hpos.le)
    _ = ‖y‖ ^ 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Unnormalized all-subset sum `∑ S, (choose M S.card)⁻¹ * fedRKSubsetDecay C S x y` across all
subsets `S ⊆ Fin M`. -/
def fedRKAllSubsetAvg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ S : Finset (Fin M), (Nat.choose M S.card : ℝ)⁻¹ * fedRKSubsetDecay C S x y

/-- Definitional expansion of `FedKaczmarz.fedRKAllSubsetAvg`. -/
theorem fedRKAllSubsetAvg_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    fedRKAllSubsetAvg C x y =
      ∑ S : Finset (Fin M), (Nat.choose M S.card : ℝ)⁻¹ * fedRKSubsetDecay C S x y := by rfl

/-- Nonnegativity of `FedKaczmarz.fedRKAllSubsetAvg`. -/
theorem fedRKAllSubsetAvg_nonneg {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fedRKAllSubsetAvg C x y :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (fedRKSubsetDecay_nonneg _ _ _ _)

end HyperplaneProjections

/-! ### 4. Smooth local Implicit Function Theorem graph (`sn-article.tex`, Section 2.1) -/

section ImplicitFunction

/-- Local smooth graph parameterization (Implicit Function Theorem): given an open set
`U ⊆ E₁ × E₂`, a `C^∞` map `f : E₁ × E₂ → F` with `f (x₀, y₀) = 0` and invertible vertical
derivative `D_y f(x₀, y₀)`, there exist open neighborhoods `V ∋ x₀`, `W ∋ (x₀, y₀)` inside `U`, and
a smooth map `g : E₁ → E₂` on `V` such that on `W` the zero locus `{f = 0}` coincides with
the graph `{(x, g x) | x ∈ V}`. -/
theorem implicitFunction_local_graph {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (E₁ × E₂)} (hU : IsOpen U) {f : E₁ × E₂ → F} (hf : ContDiffOn ℝ ⊤ f U)
    {x₀ : E₁} {y₀ : E₂} (hu : (x₀, y₀) ∈ U) (hf0 : f (x₀, y₀) = 0)
    (hi : (fderiv ℝ f (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    ∃ (V : Set E₁) (W : Set (E₁ × E₂)) (g : E₁ → E₂),
      IsOpen V ∧ IsOpen W ∧ x₀ ∈ V ∧ (x₀, y₀) ∈ W ∧ W ⊆ U ∧
        ContDiffOn ℝ ⊤ g V ∧ g x₀ = y₀ ∧
        ∀ p ∈ W, f p = 0 ↔ p.1 ∈ V ∧ p.2 = g p.1 := by
  let hfa : ContDiffAt ℝ ⊤ f (x₀, y₀) := hf.contDiffAt (hU.mem_nhds hu)
  let hstrict := hfa.hasStrictFDerivAt_fderiv (by simp)
  let φ := hstrict.implicitFunctionDataOfProdDomain hi
  let e₀ := φ.hasStrictFDerivAt.toOpenPartialHomeomorph φ.prodFun
  let e := e₀.restrOpen U hU
  let V : Set E₁ := (fun x ↦ ((0 : F), x)) ⁻¹' e.target
  let W : Set (E₁ × E₂) := e.source ∩ (V ×ˢ Set.univ)
  let g : E₁ → E₂ := fun x ↦ (e.symm ((0 : F), x)).2
  have hV_open : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hW_open : IsOpen W := e.open_source.inter (hV_open.prod isOpen_univ)
  have hu_e₀ : (x₀, y₀) ∈ e₀.source := by
    simpa only [e₀, φ, HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using
      φ.hasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
  have hu_e : (x₀, y₀) ∈ e.source := ⟨hu_e₀, hu⟩
  have hx₀V : x₀ ∈ V := by
    change ((0 : F), x₀) ∈ e.target
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen, e₀, φ,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe, ImplicitFunctionData.prodFun_apply,
      HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain, hf0] using e.map_source hu_e
  have hu_W : (x₀, y₀) ∈ W := ⟨hu_e, ⟨hx₀V, trivial⟩⟩
  have hW_sub : W ⊆ U := fun _ hp ↦ hp.1.2
  have hg₀ : g x₀ = y₀ := by
    have he_val : e (x₀, y₀) = ((0 : F), x₀) := by
      simp [e, e₀, φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, hf0]
    have hinv := e.left_inv hu_e
    rw [he_val] at hinv
    exact congrArg Prod.snd hinv
  have hinv_smooth : ContDiffOn ℝ ⊤ e.symm e.target := by
    intro y hy
    have hxe : e.symm y ∈ e.source := e.map_target hy
    have hy₀ : y ∈ e₀.target := by
      rw [← e.right_inv hy]
      exact e₀.map_source hxe.1
    have hprodAt : ContDiffAt ℝ ⊤ φ.prodFun (e₀.symm y) := by
      have hfAt : ContDiffAt ℝ ⊤ f (e₀.symm y) := by
        apply hf.contDiffAt (hU.mem_nhds ?_)
        simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hxe.2
      convert hfAt.prodMk contDiffAt_fst using 1
      funext p
      simp [ImplicitFunctionData.prodFun_apply, φ]
    have hiAt : ContDiffAt ℝ ⊤ e₀.symm y :=
      φ.hasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm hy₀ hprodAt
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hiAt.contDiffWithinAt
  have hg_smooth : ContDiffOn ℝ ⊤ g V :=
    (hinv_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ hx).snd
  refine ⟨V, W, g, hV_open, hW_open, hx₀V, hu_W, hW_sub, hg_smooth, hg₀, fun p hpW ↦ ?_⟩
  rcases hpW with ⟨hp_e, hpV, -⟩
  have he_val : e p = (f p, p.1) := by
    simp [e, e₀, φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  refine ⟨fun hfp0 ↦ ⟨hpV, ?_⟩, fun ⟨hxV, hpy⟩ ↦ ?_⟩
  · have hinv := e.left_inv hp_e
    rw [he_val, hfp0] at hinv
    exact (congrArg Prod.snd hinv).symm
  · have hr := e.right_inv hxV
    dsimp only at hr
    have he_fst : (e.symm ((0 : F), p.1)).1 = p.1 := by
      have hm := e.map_target hxV
      have he_symm : e (e.symm ((0 : F), p.1)) =
          (f (e.symm ((0 : F), p.1)), (e.symm ((0 : F), p.1)).1) := by
        simp [e, e₀, φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
      rw [hr] at he_symm
      exact (congrArg Prod.snd he_symm).symm
    have hpeq : p = e.symm ((0 : F), p.1) := by
      ext
      · exact he_fst.symm
      · exact hpy
    have her : e p = ((0 : F), p.1) := (congrArg e hpeq).trans hr
    rw [he_val] at her
    exact congrArg Prod.fst her

end ImplicitFunction

/-! ### 5. Finite-choice Markov kernels and classical randomized Kaczmarz -/

section MarkovKernels

/-- Markov kernel on `E` stepping by `step a` with finite-type weight `p a`. -/
def weightedDiracKernel {α E : Type*} [MeasurableSpace E] [Finite α]
    (p : α → ℝ) (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) : Kernel E E where
  toFun x := Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac (step a x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have : Fintype α := Fintype.ofFinite α
    simp_rw [Measure.sum_apply _ hs, tsum_fintype, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    exact Finset.measurable_sum _ fun a _ ↦
      measurable_const.mul ((measurable_const.indicator hs).comp (hstep a))

/-- Definitional evaluation formula for `FedKaczmarz.weightedDiracKernel`. -/
theorem weightedDiracKernel_apply {α E : Type*} [MeasurableSpace E] [Fintype α]
    (p : α → ℝ) (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) (x : E) :
    weightedDiracKernel p step hstep x =
      ∑ a : α, ENNReal.ofReal (p a) • Measure.dirac (step a x) :=
  Measure.sum_fintype _

/-- When `p` is nonnegative and sums to `1`, `weightedDiracKernel p step hstep` is a Markov
kernel. -/
theorem isMarkovKernel_weightedDiracKernel {α E : Type*} [MeasurableSpace E] [Fintype α]
    {p : α → ℝ} (hp : ∀ a : α, 0 ≤ p a) (hsum : ∑ a : α, p a = 1)
    (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) :
    IsMarkovKernel (weightedDiracKernel p step hstep) where
  isProbabilityMeasure x := ⟨by
    change (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac (step a x)) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp a), hsum, ENNReal.ofReal_one]⟩

/-- Any function `f : E → F` is integrable under `weightedDiracKernel p step hstep x`. -/
theorem integrable_weightedDiracKernel {α E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Finite α] [NormedAddCommGroup F] {p : α → ℝ}
    (step : α → E → E) (hstep : ∀ a : α, Measurable (step a)) (f : E → F) (x : E) :
    Integrable f (weightedDiracKernel p step hstep x) := by
  have : Fintype α := Fintype.ofFinite α
  rw [weightedDiracKernel_apply]
  refine integrable_finsetSum_measure.2 fun a _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Integral of `f : E → F` under `weightedDiracKernel p step hstep x` when `p ≥ 0`. -/
theorem integral_weightedDiracKernel {α E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : α → ℝ} (hp : ∀ a : α, 0 ≤ p a) (step : α → E → E)
    (hstep : ∀ a : α, Measurable (step a)) (f : E → F) (x : E) :
    ∫ y, f y ∂(weightedDiracKernel p step hstep x) = ∑ a : α, p a • f (step a x) := by
  rw [weightedDiracKernel_apply, integral_finsetSum_measure fun a _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp a)]

/-- Lebesgue integral under `weightedDiracKernel p step hstep x`. -/
theorem lintegral_weightedDiracKernel {α E : Type*} [MeasurableSpace E] [Fintype α]
    (p : α → ℝ) (step : α → E → E) (hstep : ∀ a : α, Measurable (step a))
    {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂(weightedDiracKernel p step hstep x) =
      ∑ a : α, ENNReal.ofReal (p a) * f (step a x) := by
  rw [weightedDiracKernel_apply, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

/-- Almost-everywhere invariance under `weightedDiracKernel`: a measurable predicate holding at
`step a x` for all `a` with `0 < p a` holds a.e. under `weightedDiracKernel p step hstep x`. -/
theorem ae_weightedDiracKernel {α E : Type*} [MeasurableSpace E] [Finite α]
    {p : α → ℝ} (step : α → E → E) (hstep : ∀ a : α, Measurable (step a))
    {P : E → Prop} (hP : MeasurableSet {y | P y}) (x : E)
    (hPx : ∀ a : α, 0 < p a → P (step a x)) :
    ∀ᵐ y ∂(weightedDiracKernel p step hstep x), P y := by
  have : Fintype α := Fintype.ofFinite α
  rw [weightedDiracKernel_apply, ae_finsetSum_measure_iff]
  intro a _
  by_cases ha : 0 < p a
  · have hPc : MeasurableSet {y : E | ¬ P y} := hP.compl
    rw [ae_iff, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hPc,
      Set.indicator_of_notMem (by simp [hPx a ha]), mul_zero]
  · simp [ENNReal.ofReal_of_nonpos (not_lt.mp ha)]

/-- Iterated geometric contraction along any Markov chain `markovChainLaw (Measure.dirac x₀) κ`
satisfying a one-step squared-norm contraction `∫ y, ‖y‖^2 ∂κ x ≤ α * ‖x‖^2` and uniform
pointwise norm growth `∀ᵐ y ∂κ x, ‖y‖ ≤ C * ‖x‖` (giving unconditional `L^2` integrability). -/
theorem markovChainLaw_integral_norm_sq_le_pow {n : ℕ}
    (κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel κ]
    {C : ℝ} (hC : 0 ≤ C)
    (h_ae_le : ∀ x : EuclideanSpace ℝ (Fin n), ∀ᵐ y ∂(κ x), ‖y‖ ≤ C * ‖x‖)
    {α : ℝ} (hα : 0 ≤ α)
    (h_step : ∀ x : EuclideanSpace ℝ (Fin n), ∫ y, ‖y‖ ^ 2 ∂(κ x) ≤ α * ‖x‖ ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w k‖ ^ 2)
        (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ) ∧
      ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w k‖ ^ 2
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ) ≤ α ^ k * ‖x₀‖ ^ 2 := by
  have h_ae_bound : ∀ m : ℕ,
      ∀ᵐ w ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ), ‖w m‖ ≤ C ^ m * ‖x₀‖ := by
    intro m
    induction m with
    | zero =>
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀] with w hw
      simp [hw]
    | succ m ih =>
      let ν := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ
      have hpair : ν.map (fun w ↦ (w m, w (m + 1))) = (ν.map (fun w ↦ w m)) ⊗ₘ κ :=
        TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac x₀) κ m
      have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ‖p.2‖ ≤ C * ‖p.1‖} :=
        measurableSet_le (continuous_norm.comp continuous_snd).measurable
          (continuous_const.mul (continuous_norm.comp continuous_fst)).measurable
      have hset : ((ν.map fun w ↦ w m) ⊗ₘ κ) {p : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) | ¬ ‖p.2‖ ≤ C * ‖p.1‖} = 0 := by
        rw [← ae_iff, Measure.ae_compProd_iff hmeas]
        exact Eventually.of_forall fun x ↦ h_ae_le x
      have h_step_ae : ∀ᵐ w ∂ν, ‖w (m + 1)‖ ≤ C * ‖w m‖ := by
        have hmeasc : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            ¬ ‖p.2‖ ≤ C * ‖p.1‖} := hmeas.compl
        rw [ae_iff]
        have heq : ν {w | ¬ ‖w (m + 1)‖ ≤ C * ‖w m‖} =
            (ν.map fun w ↦ (w m, w (m + 1)))
              {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
                ¬ ‖p.2‖ ≤ C * ‖p.1‖} := by
          rw [Measure.map_apply ((measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1)))
            hmeasc]
          rfl
        rw [heq, hpair]
        exact hset
      filter_upwards [ih, h_step_ae] with w hwm hwstep
      calc ‖w (m + 1)‖ ≤ C * ‖w m‖ := hwstep
        _ ≤ C * (C ^ m * ‖x₀‖) := mul_le_mul_of_nonneg_left hwm hC
        _ = (C * C ^ m) * ‖x₀‖ := (mul_assoc _ _ _).symm
        _ = C ^ (m + 1) * ‖x₀‖ := by rw [← pow_succ']
  have hint_m : ∀ m : ℕ, Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w m‖ ^ 2)
      (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ) := by
    intro m
    refine Integrable.of_bound
      (Continuous.aestronglyMeasurable (by fun_prop))
      ((C ^ m * ‖x₀‖) ^ 2) ?_
    filter_upwards [h_ae_bound m] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hbound : ∀ m : ℕ, ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w m‖ ^ 2
      ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ) ≤ α ^ m * ‖x₀‖ ^ 2 := by
    intro m
    induction m with
    | zero =>
      have hcongr : (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w 0‖ ^ 2) =ᵐ[
          TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ] fun _ ↦ ‖x₀‖ ^ 2 := by
        filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x₀] with w hw
        simp [hw]
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, probReal_univ,
        one_mul, pow_zero, one_mul]
    | succ m ih =>
      let ν := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ
      have hm0 : Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ w m) := measurable_pi_apply m
      have hm1 : Measurable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ w (m + 1)) :=
        measurable_pi_apply (m + 1)
      have hsucc : ν.map (fun w ↦ w (m + 1)) = κ ∘ₘ (ν.map (fun w ↦ w m)) :=
        TauCeti.Probability.markovChainLaw_map_eval_succ (Measure.dirac x₀) κ m
      have hcont : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
          (ν.map fun w ↦ w m) := Continuous.aestronglyMeasurable (by fun_prop)
      have hcont1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
          (ν.map fun w ↦ w (m + 1)) := Continuous.aestronglyMeasurable (by fun_prop)
      have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
          (ν.map fun w ↦ w m) :=
        (integrable_map_measure hcont hm0.aemeasurable).mpr (hint_m m)
      have hint_sq1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
          (κ ∘ₘ (ν.map fun w ↦ w m)) := by
        rw [← hsucc]
        exact (integrable_map_measure hcont1 hm1.aemeasurable).mpr (hint_m (m + 1))
      calc ∫ w, ‖w (m + 1)‖ ^ 2 ∂ν
          = ∫ x, ‖x‖ ^ 2 ∂(ν.map fun w ↦ w (m + 1)) :=
            (integral_map hm1.aemeasurable hcont1).symm
        _ = ∫ x, ‖x‖ ^ 2 ∂(κ ∘ₘ (ν.map fun w ↦ w m)) := by rw [hsucc]
        _ = ∫ x, (∫ y, ‖y‖ ^ 2 ∂(κ x)) ∂(ν.map fun w ↦ w m) :=
            Measure.integral_bind κ.measurable.aemeasurable hint_sq1
        _ ≤ ∫ x, α * ‖x‖ ^ 2 ∂(ν.map fun w ↦ w m) := by
            refine integral_mono ?_ (hint_sq.const_mul α) h_step
            exact Measure.integrable_integral_bind κ.measurable hint_sq1
        _ = α * ∫ x, ‖x‖ ^ 2 ∂(ν.map fun w ↦ w m) := integral_const_mul _ _
        _ = α * ∫ w, ‖w m‖ ^ 2 ∂ν := by
            rw [integral_map hm0.aemeasurable hcont]
        _ ≤ α * (α ^ m * ‖x₀‖ ^ 2) := mul_le_mul_of_nonneg_left ih hα
        _ = (α * α ^ m) * ‖x₀‖ ^ 2 := (mul_assoc _ _ _).symm
        _ = α ^ (m + 1) * ‖x₀‖ ^ 2 := by rw [← pow_succ']
  exact ⟨hint_m k, hbound k⟩

/-- Single affine randomized Kaczmarz projection step onto `⟨a_j, x⟩ = b_j`:
`x + ((b_j - ⟨a_j, x⟩) / ‖a_j‖^2) a_j`. -/
def rkAffineStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + ((b j - ⟪matrixRowVec A j, x⟫_ℝ) / ‖matrixRowVec A j‖ ^ 2) • matrixRowVec A j

/-- Definitional expansion of `FedKaczmarz.rkAffineStep`. -/
theorem rkAffineStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    rkAffineStep A b j x =
      x + ((b j - ⟪matrixRowVec A j, x⟫_ℝ) / ‖matrixRowVec A j‖ ^ 2) • matrixRowVec A j := by
  rfl

/-- At `b = 0`, `rkAffineStep A 0 j x` equals `orthHyperplaneProj (matrixRowVec A j) x`. -/
@[simp]
theorem rkAffineStep_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    rkAffineStep A 0 j x = orthHyperplaneProj (matrixRowVec A j) x := by
  simp only [rkAffineStep_def, Pi.zero_apply, orthHyperplaneProj_def, sub_eq_add_neg]
  rw [zero_add, neg_div, neg_smul]

/-- Measurability of `rkAffineStep A b j`. -/
@[fun_prop]
theorem measurable_rkAffineStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin m) :
    Measurable (rkAffineStep A b j) := by
  change Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
    x + ((b j - ⟪matrixRowVec A j, x⟫_ℝ) / ‖matrixRowVec A j‖ ^ 2) • matrixRowVec A j
  fun_prop

/-- If `x₀` solves `A x = b`, `rkAffineStep A b j x - x₀` reduces to
`orthHyperplaneProj (matrixRowVec A j) (x - x₀)`. -/
theorem rkAffineStep_sub_of_mem_clientAffineSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ clientAffineSet A b)
    (j : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    rkAffineStep A b j x - x₀ = orthHyperplaneProj (matrixRowVec A j) (x - x₀) := by
  have hbj : b j = ⟪matrixRowVec A j, x₀⟫_ℝ := by
    rw [inner_matrixRowVec_eq_toEuclideanLin, mem_clientAffineSet_iff.mp hx₀]
  rw [rkAffineStep_def, hbj, orthHyperplaneProj_def, inner_sub_right]
  rw [show ⟪matrixRowVec A j, x₀⟫_ℝ - ⟪matrixRowVec A j, x⟫_ℝ =
      -(⟪matrixRowVec A j, x⟫_ℝ - ⟪matrixRowVec A j, x₀⟫_ℝ) by ring,
    neg_div, neg_smul]
  abel

/-- Classical randomized Kaczmarz Markov transition kernel with row distribution `p`. -/
def rkMarkovKernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  weightedDiracKernel (fun j ↦ (p j).toReal) (rkAffineStep A b) (measurable_rkAffineStep A b)

/-- Evaluation of `FedKaczmarz.rkMarkovKernel`. -/
theorem rkMarkovKernel_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rkMarkovKernel A b p x =
      ∑ j : Fin m, ENNReal.ofReal (p j).toReal • Measure.dirac (rkAffineStep A b j x) := by
  exact weightedDiracKernel_apply _ _ _ x

/-- `FedKaczmarz.rkMarkovKernel` is a Markov kernel. -/
instance {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (p : PMF (Fin m)) :
    IsMarkovKernel (rkMarkovKernel A b p) := by
  refine isMarkovKernel_weightedDiracKernel (fun _ ↦ ENNReal.toReal_nonneg) ?_ _ _
  have htsum : ∑ j : Fin m, p j = 1 := by
    have h := PMF.tsum_coe p
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top p j), htsum, ENNReal.toReal_one]

/-- Integrability under `FedKaczmarz.rkMarkovKernel`. -/
theorem integrable_rkMarkovKernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) {F : Type*} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable f (rkMarkovKernel A b p x) :=
  integrable_weightedDiracKernel _ _ f x

/-- One-step expectation formula for `FedKaczmarz.rkMarkovKernel`. -/
theorem integral_rkMarkovKernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, f y ∂(rkMarkovKernel A b p x) =
      ∑ j : Fin m, (p j).toReal • f (rkAffineStep A b j x) :=
  integral_weightedDiracKernel (fun _ ↦ ENNReal.toReal_nonneg) _ _ f x

/-- Almost-everywhere property transfer across one step of `FedKaczmarz.rkMarkovKernel`. -/
theorem ae_rkMarkovKernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) {P : EuclideanSpace ℝ (Fin n) → Prop} (hP : MeasurableSet {y | P y})
    (x : EuclideanSpace ℝ (Fin n))
    (hPx : ∀ j : Fin m, j ∈ p.support → P (rkAffineStep A b j x)) :
    ∀ᵐ y ∂(rkMarkovKernel A b p x), P y :=
  ae_weightedDiracKernel _ _ hP x fun j hj ↦
    hPx j ((PMF.mem_support_iff p j).mpr fun h0 ↦ hj.ne' (by simp [h0]))

/-- One-step expected squared error relative to a consistent solution `x₀ ∈ clientAffineSet A b`. -/
theorem integral_rkMarkovKernel_norm_sq_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ clientAffineSet A b)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ‖y - x₀‖ ^ 2 ∂(rkMarkovKernel A b p x) =
      ∑ j : Fin m,
        (p j).toReal * ‖orthHyperplaneProj (matrixRowVec A j) (x - x₀)‖ ^ 2 := by
  rw [integral_rkMarkovKernel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, rkAffineStep_sub_of_mem_clientAffineSet hx₀ j x]

open scoped Matrix.Norms.Frobenius in
/-- Exact one-step squared-error decrease for Strohmer–Vershynin randomized Kaczmarz on a
consistent system `A x₀ = b`. -/
theorem integral_rkMarkovKernel_strohmerVershynin_norm_sq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {b : Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ clientAffineSet A b)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ‖y - x₀‖ ^ 2 ∂(rkMarkovKernel A b (strohmerVershyninPMF A hA) x) =
      ‖x - x₀‖ ^ 2 - ‖A.toEuclideanLin (x - x₀)‖ ^ 2 / ‖A‖ ^ 2 := by
  rw [integral_rkMarkovKernel_norm_sq_sub A b (strohmerVershyninPMF A hA) hx₀ x]
  have hAnorm : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hA)
  have hterm : ∀ j : Fin m,
      (strohmerVershyninPMF A hA j).toReal *
          ‖orthHyperplaneProj (matrixRowVec A j) (x - x₀)‖ ^ 2 =
        (strohmerVershyninPMF A hA j).toReal * ‖x - x₀‖ ^ 2 -
          ⟪matrixRowVec A j, x - x₀⟫_ℝ ^ 2 / ‖A‖ ^ 2 := by
    intro j
    rw [strohmerVershyninPMF_toReal hA j, norm_sq_orthHyperplaneProj]
    by_cases hj : matrixRowVec A j = 0
    · simp [hj]
    · have hj2 : ‖matrixRowVec A j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
      field_simp [hj2, hAnorm.ne']
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have hsum_sv : ∑ j : Fin m, (strohmerVershyninPMF A hA j).toReal = 1 := by
    simp_rw [strohmerVershyninPMF_toReal hA]
    rw [← Finset.sum_div, ← frobenius_norm_sq_eq_sum_row A, div_self hAnorm.ne']
  rw [hsum_sv, one_mul, sum_sq_inner_matrixRowVec_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
/-- Exact one-step squared-norm decrease for homogeneous Strohmer–Vershynin randomized
Kaczmarz (`b = 0`). -/
theorem integral_rkMarkovKernel_strohmerVershynin_norm_sq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ‖y‖ ^ 2 ∂(rkMarkovKernel A 0 (strohmerVershyninPMF A hA) x) =
      ‖x‖ ^ 2 - ‖A.toEuclideanLin x‖ ^ 2 / ‖A‖ ^ 2 := by
  have hx0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ clientAffineSet A 0 := by
    simp [WithLp.toLp_zero]
  simpa using integral_rkMarkovKernel_strohmerVershynin_norm_sq hA hx0 x

/-- Path law on `ℕ → EuclideanSpace ℝ (Fin n)` of the classical randomized Kaczmarz chain started
at `x₀`. -/
def rkChainLaw {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (p : PMF (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Measure (ℕ → EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (rkMarkovKernel A b p)

/-- Definitional expansion of `FedKaczmarz.rkChainLaw`. -/
theorem rkChainLaw_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : PMF (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    rkChainLaw A b p x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (rkMarkovKernel A b p) := by rfl

/-- `FedKaczmarz.rkChainLaw` is a probability measure. -/
instance {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (p : PMF (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (rkChainLaw A b p x₀) := by
  rw [rkChainLaw_def]
  infer_instance

end MarkovKernels

end Papers.arxiv_2505_09061.FedKaczmarz

end
