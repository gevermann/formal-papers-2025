module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14916.NNLSStability

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Measure-Level Stability and Permutation Invariance of Full Lawson-Hanson NNLS

This module formalizes the measure-level full Lawson-Hanson non-negative least squares (NNLS)
pruning operator, permutation invariance under node reindexing, the admissible fixed-support
perturbation family $P_{\mathrm{NNLS}}(\mu_M)$, nondegeneracy and full-density trace validity
assumptions, and the local Lipschitz total-variation stability theorem for full Lawson-Hanson NNLS
pruning, proved under standard Lean axioms following Section 4 and Supplementary Section S4
(`supp_content.tex:171`) of `arXiv:2510.14916` (v3). (The simplified Lawson-Hanson theorem
`\label{thm:muM-perturbation-nnls}` is formalized in `SimplifiedNNLSStability`.)

## Main declarations

* `nnlsPrune`, `nnlsPerturbations`: measure-level full Lawson-Hanson NNLS pruning operator and the
  fixed-support perturbation family $P_{\mathrm{NNLS}}(\mu_M)$.
* `NNLSInnerValid`, `NNLSOuterValid`, `NNLSAssumptions`: inductive execution-trace validity for
  the inner and outer loops of full Lawson-Hanson NNLS.
* `nnlsPrune_perm`, `nnlsPrune_perm_of_unique_globalMin`: exact permutation invariance of
  `nnlsPrune` under `NNLSAssumptions` (with active-set equivariance) and under uniqueness of the
  global nonnegative NNLS minimizer.
* `lawsonHansonNNLS_activeSet_stable`, `nnls_tv_stability_weights`, `nnls_tv_stability`:
  multi-iteration active-set persistence, Euclidean weight Lipschitz stability, and normalized
  total-variation local Lipschitz stability for fixed-support perturbations under full
  Lawson-Hanson NNLS.
* `nnlsAssumptions_witness`: concrete $M = 3$, $N = 2$ polynomial-basis witness satisfying
  `NNLSAssumptions` jointly.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916` v3):
  - Section `\label{sec:stability}` (lines 389–395): `nnlsPerturbations`, `nnlsPrune_perm`,
    `nnls_tv_stability`.
* `supp_content.tex` (`arXiv:2510.14916` v3):
  - Section `\label{app:nnls_stability}`: `nnlsPrune`, `nnlsPerturbations`.
  - Full Lawson-Hanson extension (`supp_content.tex:171`): `NNLSInnerValid`, `NNLSOuterValid`,
    `NNLSAssumptions`, `lawsonHansonNNLS_activeSet_stable`, `nnls_tv_stability_weights`,
    `nnls_tv_stability`.
-/

public section

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

section MeasureOperatorAndPerturbations

/-- Measure-level Lawson-Hanson NNLS pruning operator returning the pruned discrete measure
$\sum_m u_m \delta_{x_m}$ with weights produced by `lawsonHansonNNLS`. -/
noncomputable def nnlsPrune {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) : Measure X :=
  discreteMeasure x (lawsonHansonNNLS (vandermondeMatrix v x) (momentVec v x w)).2

/-- Definitional unfolding of `nnlsPrune`. -/
theorem nnlsPrune_def {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    nnlsPrune v x w =
      discreteMeasure x (lawsonHansonNNLS (vandermondeMatrix v x) (momentVec v x w)).2 := by
  rfl

/-- Every measure produced by `nnlsPrune` is finite. -/
instance isFiniteMeasure_nnlsPrune {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    IsFiniteMeasure (nnlsPrune v x w) := by
  rw [nnlsPrune_def]
  infer_instance

/-- Every measure produced by `nnlsPrune` is finitely supported with nonnegative weights. -/
theorem isFinitelySupportedMeasure_nnlsPrune {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    IsFinitelySupportedMeasure (nnlsPrune v x w) := by
  rw [nnlsPrune_def]
  exact isFinitelySupportedMeasure_discreteMeasure x
    (lawsonHansonNNLS_nonneg (vandermondeMatrix v x) (momentVec v x w))

/-- Admissible fixed-support NNLS perturbations
$P_{\mathrm{NNLS}}(\mu) = \{\nu \in P_+ \mid \mathrm{supp}(\nu) = \mathrm{supp}(\mu)\}$. -/
def nnlsPerturbations {X : Type*} [MeasurableSpace X] (μ : Measure X) : Set (Measure X) :=
  {ν : Measure X | IsFinitelySupportedMeasure ν ∧ discreteSupport ν = discreteSupport μ}

/-- Membership characterization for `nnlsPerturbations`. -/
@[simp, grind =]
theorem mem_nnlsPerturbations_iff {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    ν ∈ nnlsPerturbations μ ↔
      IsFinitelySupportedMeasure ν ∧ discreteSupport ν = discreteSupport μ := by
  rfl

/-- Any admissible perturbation in `nnlsPerturbations (discreteMeasure x w)` with injective nodes
and positive weights is reconstructed as `discreteMeasure x` with strictly positive weights
`m ↦ μ̃.real {x m}`. -/
theorem eq_discreteMeasure_of_mem_nnlsPerturbations {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {M : ℕ} {x : Fin M → X} (hx : Function.Injective x)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {μtilde : Measure X}
    (hμ : μtilde ∈ nnlsPerturbations (discreteMeasure x w)) :
    (∀ m : Fin M, 0 < μtilde.real {x m}) ∧
      μtilde = discreteMeasure x (fun m ↦ μtilde.real {x m}) := by
  classical
  have hsupp_eq : discreteSupport (discreteMeasure x w) = Finset.univ.image x := by
    ext z
    rw [mem_discreteSupport_discreteMeasure_iff x hw z, Finset.mem_image]
    simp [Set.mem_range]
  have hpos : ∀ m : Fin M, 0 < μtilde.real {x m} := fun m ↦ by
    apply discreteSupport_pos hμ.1
    rw [hμ.2, mem_discreteSupport_discreteMeasure_iff x hw]
    exact ⟨m, rfl⟩
  refine ⟨hpos, ?_⟩
  calc μtilde
      = discreteFinsetMeasure (discreteSupport μtilde) (fun z ↦ μtilde.real {z}) :=
          eq_discreteFinsetMeasure_discreteSupport hμ.1
    _ = discreteFinsetMeasure (Finset.univ.image x) (fun z ↦ μtilde.real {z}) := by
          rw [hμ.2, hsupp_eq]
    _ = discreteMeasure x (fun m ↦ μtilde.real {x m}) := by
          rw [discreteFinsetMeasure_def, discreteMeasure_def,
            Finset.sum_image (fun a _ b _ hab ↦ hx hab)]

end MeasureOperatorAndPerturbations

section TraceValidityAndAssumptions

/-- Inductive validity of `nnlsInnerLoop V η P w`: every intermediate active set visited in the
inner loop has full density (`∀ i ∈ P, s i ≠ 0`) and, whenever $Q = \{i \in P \mid s_i \leq 0\}$
is nonempty, a unique minimizer `iRem ∈ Q` of `nnlsStepRatio w s`. -/
inductive NNLSInnerValid {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : Finset ι → (ι → ℝ) → Prop
  | done (P : Finset ι) (w : ι → ℝ)
      (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) :
      NNLSInnerValid V η P w
  | step (P : Finset ι) (w : ι → ℝ) (iRem : ι)
      (hnz : ∀ i ∈ P, nnlsSubproblemVec V P η i ≠ 0)
      (hiRemP : iRem ∈ P)
      (hiRem_le : nnlsSubproblemVec V P η iRem ≤ 0)
      (huniq : ∀ j ∈ P, nnlsSubproblemVec V P η j ≤ 0 → j ≠ iRem →
        nnlsStepRatio w (nnlsSubproblemVec V P η) iRem <
          nnlsStepRatio w (nnlsSubproblemVec V P η) j)
      (hnext : NNLSInnerValid V η (P.erase iRem)
        (fun i ↦ if i = iRem then 0 else
          w i + nnlsStepRatio w (nnlsSubproblemVec V P η) iRem *
            (nnlsSubproblemVec V P η i - w i))) :
      NNLSInnerValid V η P w

/-- Inductive validity of `nnlsOuterLoop V η P`: starting from an active set `P` with strictly
positive subproblem weights, either the dual vector is nonpositive and $|P| = N$ (termination),
or the dual vector has a unique positive maximizer `m`, the inner loop from `insert m P` satisfies
`NNLSInnerValid`, and the subsequent outer-loop state satisfies `NNLSOuterValid`. -/
inductive NNLSOuterValid {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : Finset ι → Prop
  | done (P : Finset ι)
      (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i)
      (hd : ∀ i : ι, nnlsDualVec V η (nnlsSubproblemVec V P η) i ≤ 0)
      (hcard : P.card = N) :
      NNLSOuterValid V η P
  | step (P : Finset ι) (m : ι)
      (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i)
      (hm_pos : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m)
      (huniq : ∀ j : ι, j ≠ m →
        nnlsDualVec V η (nnlsSubproblemVec V P η) j <
          nnlsDualVec V η (nnlsSubproblemVec V P η) m)
      (hinner : NNLSInnerValid V η (insert m P) (nnlsSubproblemVec V P η))
      (hnext : NNLSOuterValid V η
        (nnlsInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)).1) :
      NNLSOuterValid V η P

/-- Nondegeneracy and uniqueness assumptions for NNLS stability: injective nodes, strictly positive
weights, and a valid Lawson-Hanson execution trace from `∅` with unique outer dual maximizers,
unique inner removal minimizers, full density on all visited active sets, and final active-set
cardinality `N`. -/
structure NNLSAssumptions {X : Type*} {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) : Prop where
  nodes_injective : Function.Injective x
  weights_pos : ∀ m : Fin M, 0 < w m
  outer_valid : NNLSOuterValid (vandermondeMatrix v x) (momentVec v x w) ∅

private lemma nnlsInnerLoop_eq_step_of_unique_dec {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) {iRem : ι}
    (hiRemP : iRem ∈ P) (hiRem_le : nnlsSubproblemVec V P η iRem ≤ 0)
    (huniq : ∀ j ∈ P, nnlsSubproblemVec V P η j ≤ 0 → j ≠ iRem →
      nnlsStepRatio w (nnlsSubproblemVec V P η) iRem <
        nnlsStepRatio w (nnlsSubproblemVec V P η) j) :
    nnlsInnerLoop V η P w =
      nnlsInnerLoop V η (P.erase iRem)
        (fun i ↦ if i = iRem then 0 else
          w i + nnlsStepRatio w (nnlsSubproblemVec V P η) iRem *
            (nnlsSubproblemVec V P η i - w i)) := by
  have h := nnlsInnerLoop_eq_step_of_unique V η P w hiRemP hiRem_le huniq
  dsimp only at h
  rw [h]
  congr 1
  · exact congrArg (fun d ↦ @Finset.erase ι d P iRem) (Subsingleton.elim _ _)
  · funext i
    exact congrArg (fun d ↦ @ite ℝ (i = iRem) d 0 _) (Subsingleton.elim _ _)

/-- A valid outer-loop trace terminates at an active set of cardinality `N`. -/
theorem NNLSOuterValid.outerLoop_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} {P : Finset ι}
    (hV : NNLSOuterValid V η P) (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) :
    (nnlsOuterLoop V η P hpos).1.card = N := by
  induction hV with
  | done P _ hd hcard =>
    rw [nnlsOuterLoop_eq_self_of_dual_nonpos V η P hpos hd]
    exact hcard
  | step P m _ hm_pos huniq _ _ ih =>
    rw [nnlsOuterLoop_eq_step_of_unique V η P hpos hm_pos huniq]
    exact ih _

/-- Under `NNLSAssumptions`, the active set returned by `lawsonHansonNNLS` has cardinality `N`. -/
theorem NNLSAssumptions.output_card_eq {X : Type*} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : NNLSAssumptions v x w) :
    (lawsonHansonNNLS (vandermondeMatrix v x) (momentVec v x w)).1.card = N := by
  rw [lawsonHansonNNLS_eq_nnlsOuterLoop]
  exact hA.outer_valid.outerLoop_card_eq _

end TraceValidityAndAssumptions

section PermutationInvariance

private lemma moorePenroseInverse_comp_perm {α β : Type*} [Fintype α] [Fintype β]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : α ≃ β) (A : EuclideanSpace ℝ β →ₗ[ℝ] F) :
    let U : EuclideanSpace ℝ α ≃ₗ[ℝ] EuclideanSpace ℝ β :=
      { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
        invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ by ext i; simp
        right_inv := fun y ↦ by ext j; simp }
    (A ∘ₗ U.toLinearMap).moorePenroseInverse = U.symm.toLinearMap ∘ₗ A.moorePenroseInverse := by
  intro U
  have hMP := A.isMoorePenroseInverse_moorePenroseInverse
  have hU_inner : ∀ (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β),
      inner ℝ (U x) y = inner ℝ x (U.symm y) := by
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ j : β, y.ofLp j * x.ofLp (e.symm j)) = ∑ i : α, y.ofLp (e i) * x.ofLp i
    rw [← Equiv.sum_comp e fun j ↦ y.ofLp j * x.ofLp (e.symm j)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp [LinearMap.comp_apply, hMP.apply_apply_apply]
  · ext y; simp [LinearMap.comp_apply, hMP.apply_apply_apply']
  · intro y₁ y₂
    have hcomp : (A ∘ₗ U.toLinearMap) ∘ₗ (U.symm.toLinearMap ∘ₗ A.moorePenroseInverse) =
        A ∘ₗ A.moorePenroseInverse := by
      ext z; simp [LinearMap.comp_apply]
    rw [hcomp]
    exact hMP.isSymmetric_comp y₁ y₂
  · intro x₁ x₂
    have hsym := hMP.isSymmetric_comp' (U x₁) (U x₂)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsym ⊢
    calc inner ℝ (U.symm (A.moorePenroseInverse (A (U x₁)))) x₂
        = inner ℝ x₂ (U.symm (A.moorePenroseInverse (A (U x₁)))) := real_inner_comm _ _
      _ = inner ℝ (U x₂) (A.moorePenroseInverse (A (U x₁))) := (hU_inner x₂ _).symm
      _ = inner ℝ (A.moorePenroseInverse (A (U x₁))) (U x₂) := real_inner_comm _ _
      _ = inner ℝ (U x₁) (A.moorePenroseInverse (A (U x₂))) := hsym
      _ = inner ℝ x₁ (U.symm (A.moorePenroseInverse (A (U x₂)))) := hU_inner x₁ _

private lemma nnlsSubproblemVec_perm {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η i =
      nnlsSubproblemVec V P η (σ i) := by
  classical
  by_cases hi : i ∈ P.map σ.symm.toEmbedding
  · have hσi : σ i ∈ P := by
      rcases Finset.mem_map.mp hi with ⟨j, hj, hji⟩
      have : j = σ i := by simpa [Equiv.symm_apply_eq] using hji
      exact this ▸ hj
    rw [nnlsSubproblemVec_mem_eq _ _ _ hi, nnlsSubproblemVec_mem_eq _ _ _ hσi]
    let P' := P.map σ.symm.toEmbedding
    let e : P' ≃ P :=
      { toFun := fun p ↦ ⟨σ p.1, by
          rcases Finset.mem_map.mp p.2 with ⟨j, hj, hjp⟩
          have : j = σ p.1 := by simpa [Equiv.symm_apply_eq] using hjp
          exact this ▸ hj⟩
        invFun := fun q ↦ ⟨σ.symm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
        left_inv := fun p ↦ Subtype.ext (σ.symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext (σ.apply_symm_apply q.1) }
    set A := (V.submatrix (Subtype.val : P → ι) id)ᵀ.toEuclideanLin
    set B := ((V.submatrix σ id).submatrix (Subtype.val : P' → ι) id)ᵀ.toEuclideanLin
    have hB : B = A ∘ₗ
        ({ toFun := fun x : EuclideanSpace ℝ P' ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
           invFun := fun y : EuclideanSpace ℝ P ↦ WithLp.toLp 2 (y.ofLp ∘ e)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl
           left_inv := fun x ↦ by ext p; simp
           right_inv := fun y ↦ by ext q; simp } :
            EuclideanSpace ℝ P' ≃ₗ[ℝ] EuclideanSpace ℝ P).toLinearMap := by
      ext x n
      change (((V.submatrix σ id).submatrix (Subtype.val : P' → ι) id)ᵀ *ᵥ x.ofLp) n =
        ((V.submatrix (Subtype.val : P → ι) id)ᵀ *ᵥ (x.ofLp ∘ e.symm)) n
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Function.comp_apply]
      rw [← Equiv.sum_comp e fun q ↦ V q.1 n * x.ofLp (e.symm q)]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [e]
    rw [hB, moorePenroseInverse_comp_perm e A]
    rfl
  · have hσi : σ i ∉ P := fun h ↦ hi (Finset.mem_map.mpr ⟨σ i, h, σ.symm_apply_apply i⟩)
    rw [nnlsSubproblemVec_outside _ _ _ hi, nnlsSubproblemVec_outside _ _ _ hσi]

private lemma nnlsDualVec_perm {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (u : ι → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    nnlsDualVec (V.submatrix σ id) η (u ∘ σ) i = nnlsDualVec V η u (σ i) := by
  have hmv : (V.submatrix σ id)ᵀ *ᵥ (u ∘ σ) = Vᵀ *ᵥ u := by
    ext n
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact Equiv.sum_comp σ fun j ↦ V j n * u j
  rw [nnlsDualVec_apply, nnlsDualVec_apply, hmv]
  simp

private lemma nnlsInnerLoop_perm_of_valid {ι : Type*} [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} {P : Finset ι} {w : ι → ℝ}
    (hV : NNLSInnerValid V η P w) (σ : Equiv.Perm ι) :
    (nnlsInnerLoop (V.submatrix σ id) η (P.map σ.symm.toEmbedding) (w ∘ σ)).1 =
        (nnlsInnerLoop V η P w).1.map σ.symm.toEmbedding ∧
      (nnlsInnerLoop (V.submatrix σ id) η (P.map σ.symm.toEmbedding) (w ∘ σ)).2 =
        (nnlsInnerLoop V η P w).2 ∘ σ := by
  induction hV with
  | done P w hpos =>
    have hpos' : ∀ i ∈ P.map σ.symm.toEmbedding,
        0 < nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η i := by
      intro i hi
      rw [nnlsSubproblemVec_perm]
      rcases Finset.mem_map.mp hi with ⟨j, hj, hji⟩
      have : j = σ i := by simpa [Equiv.symm_apply_eq] using hji
      exact hpos (σ i) (this ▸ hj)
    rw [nnlsInnerLoop_eq_self_of_pos _ _ _ _ hpos', nnlsInnerLoop_eq_self_of_pos _ _ _ _ hpos]
    exact ⟨rfl, funext fun i ↦ nnlsSubproblemVec_perm V P η σ i⟩
  | step P w iRem _ hiRemP hiRem_le huniq _ ih =>
    have hiRemP' : σ.symm iRem ∈ P.map σ.symm.toEmbedding :=
      Finset.mem_map.mpr ⟨iRem, hiRemP, rfl⟩
    have hiRem_le' :
        nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η (σ.symm iRem) ≤ 0 := by
      simpa [nnlsSubproblemVec_perm] using hiRem_le
    have huniq' : ∀ j ∈ P.map σ.symm.toEmbedding,
        nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η j ≤ 0 →
        j ≠ σ.symm iRem →
        nnlsStepRatio (w ∘ σ)
            (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) (σ.symm iRem) <
          nnlsStepRatio (w ∘ σ)
            (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) j := by
      intro j hj hle hne
      rcases Finset.mem_map.mp hj with ⟨k, hk, hkj⟩
      have hσj : σ j ∈ P := by
        have : k = σ j := by simpa [Equiv.symm_apply_eq] using hkj
        exact this ▸ hk
      have hle' : nnlsSubproblemVec V P η (σ j) ≤ 0 := by
        simpa [nnlsSubproblemVec_perm] using hle
      have hne' : σ j ≠ iRem := fun h ↦ hne (by rw [← h, σ.symm_apply_apply])
      have hr := huniq (σ j) hσj hle' hne'
      simpa [nnlsStepRatio_apply, nnlsSubproblemVec_perm] using hr
    rw [nnlsInnerLoop_eq_step_of_unique_dec _ _ _ _ hiRemP' hiRem_le' huniq',
      nnlsInnerLoop_eq_step_of_unique_dec _ _ _ _ hiRemP hiRem_le huniq]
    have herase : (P.map σ.symm.toEmbedding).erase (σ.symm iRem) =
        (P.erase iRem).map σ.symm.toEmbedding := by
      ext j
      simp [Finset.mem_erase]
    have hw' : (fun i ↦ if i = σ.symm iRem then 0 else
        (w ∘ σ) i + nnlsStepRatio (w ∘ σ)
          (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) (σ.symm iRem) *
          (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η i - (w ∘ σ) i)) =
        (fun i ↦ if i = iRem then 0 else
          w i + nnlsStepRatio w (nnlsSubproblemVec V P η) iRem *
            (nnlsSubproblemVec V P η i - w i)) ∘ σ := by
      ext i
      have hiff : i = σ.symm iRem ↔ σ i = iRem := by
        constructor <;> intro h
        · rw [h, σ.apply_symm_apply]
        · rw [← h, σ.symm_apply_apply]
      by_cases h : i = σ.symm iRem
      · simp [h]
      · simp [h, hiff.not.mp h, nnlsStepRatio_apply, nnlsSubproblemVec_perm]
    rw [herase, hw']
    exact ih

private lemma nnlsOuterLoop_perm_of_valid {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} {P : Finset ι}
    (hV : NNLSOuterValid V η P) (σ : Equiv.Perm ι)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i)
    (hpos' : ∀ i ∈ P.map σ.symm.toEmbedding,
      0 < nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η i) :
    (nnlsOuterLoop (V.submatrix σ id) η (P.map σ.symm.toEmbedding) hpos').1 =
        (nnlsOuterLoop V η P hpos).1.map σ.symm.toEmbedding ∧
      (nnlsOuterLoop (V.submatrix σ id) η (P.map σ.symm.toEmbedding) hpos').2 =
        (nnlsOuterLoop V η P hpos).2 ∘ σ := by
  induction hV with
  | done P _ hd _ =>
    have hd' : ∀ i : ι, nnlsDualVec (V.submatrix σ id) η
        (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) i ≤ 0 := by
      intro i
      have hsub : nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η =
          nnlsSubproblemVec V P η ∘ σ := funext fun j ↦ nnlsSubproblemVec_perm V P η σ j
      rw [hsub, nnlsDualVec_perm]
      exact hd (σ i)
    rw [nnlsOuterLoop_eq_self_of_dual_nonpos _ _ _ hpos' hd',
      nnlsOuterLoop_eq_self_of_dual_nonpos _ _ _ hpos hd]
    exact ⟨rfl, funext fun i ↦ nnlsSubproblemVec_perm V P η σ i⟩
  | step P m _ hm_pos huniq hinner _ ih =>
    have hsub : nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η =
        nnlsSubproblemVec V P η ∘ σ := funext fun j ↦ nnlsSubproblemVec_perm V P η σ j
    have hm_pos' : 0 < nnlsDualVec (V.submatrix σ id) η
        (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) (σ.symm m) := by
      rw [hsub, nnlsDualVec_perm, σ.apply_symm_apply]
      exact hm_pos
    have huniq' : ∀ j : ι, j ≠ σ.symm m →
        nnlsDualVec (V.submatrix σ id) η
            (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) j <
          nnlsDualVec (V.submatrix σ id) η
            (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) (σ.symm m) := by
      intro j hj
      rw [hsub, nnlsDualVec_perm, nnlsDualVec_perm, σ.apply_symm_apply]
      exact huniq (σ j) (fun h ↦ hj (by rw [← h, σ.symm_apply_apply]))
    rw [nnlsOuterLoop_eq_step_of_unique _ _ _ hpos' hm_pos' huniq',
      nnlsOuterLoop_eq_step_of_unique _ _ _ hpos hm_pos huniq]
    have hins : insert (σ.symm m) (P.map σ.symm.toEmbedding) =
        (insert m P).map σ.symm.toEmbedding := by
      ext j
      simp [Finset.mem_insert]
    have hres_eq : (nnlsInnerLoop (V.submatrix σ id) η (insert (σ.symm m)
          (P.map σ.symm.toEmbedding))
          (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η)).1 =
        (nnlsInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)).1.map σ.symm.toEmbedding := by
      rw [hins, hsub]
      exact (nnlsInnerLoop_perm_of_valid hinner σ).1
    have hcongr : ∀ {Q₁ Q₂ : Finset ι} (hQ : Q₁ = Q₂)
        (hp₁ : ∀ i ∈ Q₁, 0 < nnlsSubproblemVec (V.submatrix σ id) Q₁ η i)
        (hp₂ : ∀ i ∈ Q₂, 0 < nnlsSubproblemVec (V.submatrix σ id) Q₂ η i),
        nnlsOuterLoop (V.submatrix σ id) η Q₁ hp₁ =
          nnlsOuterLoop (V.submatrix σ id) η Q₂ hp₂ := by
      intro Q₁ Q₂ hQ hp₁ hp₂
      subst hQ
      rfl
    have hpos_res' : ∀ i ∈ (nnlsInnerLoop V η (insert m P)
        (nnlsSubproblemVec V P η)).1.map σ.symm.toEmbedding,
        0 < nnlsSubproblemVec (V.submatrix σ id)
          ((nnlsInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)).1.map σ.symm.toEmbedding)
          η i := by
      intro i hi
      rw [nnlsSubproblemVec_perm]
      rcases Finset.mem_map.mp hi with ⟨j, hj, hji⟩
      have : j = σ i := by simpa [Equiv.symm_apply_eq] using hji
      have hspec := nnlsInnerLoop_spec V η (insert m P) (nnlsSubproblemVec V P η)
      exact hspec.2.1 ▸ hspec.2.2 (σ i) (this ▸ hj)
    rw [hcongr hres_eq _ hpos_res']
    exact ih _ hpos_res'

/-- Exact permutation invariance of `nnlsPrune` under `NNLSAssumptions`: reindexing nodes and
weights by any permutation `σ : Equiv.Perm (Fin M)` leaves the pruned measure invariant. -/
theorem nnlsPrune_perm {X : Type*} [MeasurableSpace X] {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : NNLSAssumptions v x w) (σ : Equiv.Perm (Fin M)) :
    nnlsPrune v (x ∘ σ) (w ∘ σ) = nnlsPrune v x w := by
  have hV : vandermondeMatrix v (x ∘ σ) = (vandermondeMatrix v x).submatrix σ id := by
    ext m n
    simp
  have hη : momentVec v (x ∘ σ) (w ∘ σ) = momentVec v x w := by
    ext n
    simp only [momentVec_apply, Function.comp_apply]
    exact Equiv.sum_comp σ fun m ↦ w m * v n (x m)
  rw [nnlsPrune_def, nnlsPrune_def, hV, hη, lawsonHansonNNLS_eq_nnlsOuterLoop,
    lawsonHansonNNLS_eq_nnlsOuterLoop]
  have hmap0 : (∅ : Finset (Fin M)).map σ.symm.toEmbedding = ∅ := Finset.map_empty _
  have hperm := nnlsOuterLoop_perm_of_valid hA.outer_valid σ
    (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))
    (fun _ hi ↦ False.elim (Finset.notMem_empty _ (hmap0 ▸ hi)))
  have hw_eq : (nnlsOuterLoop ((vandermondeMatrix v x).submatrix σ id) (momentVec v x w) ∅
      (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))).2 =
      (nnlsOuterLoop (vandermondeMatrix v x) (momentVec v x w) ∅
        (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))).2 ∘ σ := by
    simpa [hmap0] using hperm.2
  rw [hw_eq, discreteMeasure_def, discreteMeasure_def]
  exact Equiv.sum_comp σ fun m ↦
    ENNReal.ofReal ((nnlsOuterLoop (vandermondeMatrix v x) (momentVec v x w) ∅
      (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))).2 m) • Measure.dirac (x m)

/-- Unconditional permutation invariance of `nnlsPrune` whenever the underlying NNLS problem has a
unique nonnegative global minimizer. -/
theorem nnlsPrune_perm_of_unique_globalMin {X : Type*} [MeasurableSpace X] {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (huniq : ∀ u : Fin M → ℝ, (∀ m, 0 ≤ u m) →
      nnlsObjective (vandermondeMatrix v x) (momentVec v x w) u ≤
        nnlsObjective (vandermondeMatrix v x) (momentVec v x w)
          (lawsonHansonNNLS (vandermondeMatrix v x) (momentVec v x w)).2 →
      u = (lawsonHansonNNLS (vandermondeMatrix v x) (momentVec v x w)).2)
    (σ : Equiv.Perm (Fin M)) :
    nnlsPrune v (x ∘ σ) (w ∘ σ) = nnlsPrune v x w := by
  let V := vandermondeMatrix v x
  let η := momentVec v x w
  have hV : vandermondeMatrix v (x ∘ σ) = V.submatrix σ id := by
    ext m n
    simp [V]
  have hη : momentVec v (x ∘ σ) (w ∘ σ) = η := by
    ext n
    simp only [momentVec_apply, Function.comp_apply, η]
    exact Equiv.sum_comp σ fun m ↦ w m * v n (x m)
  let u' := (lawsonHansonNNLS (V.submatrix σ id) η).2
  have hobj_eq : ∀ z : Fin M → ℝ,
      nnlsObjective (V.submatrix σ id) η z = nnlsObjective V η (z ∘ σ.symm) := fun z ↦ by
    simp only [nnlsObjective_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmv : ((V.submatrix σ id)ᵀ *ᵥ z) n = (Vᵀ *ᵥ (z ∘ σ.symm)) n := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Function.comp_apply]
      rw [← Equiv.sum_comp σ fun m ↦ V m n * z (σ.symm m)]
      exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [hmv]
  have hle : nnlsObjective V η (u' ∘ σ.symm) ≤ nnlsObjective V η (lawsonHansonNNLS V η).2 := by
    have hmin := lawsonHansonNNLS_isGlobalMin (V.submatrix σ id) η
      (v := (lawsonHansonNNLS V η).2 ∘ σ) (fun m ↦ lawsonHansonNNLS_nonneg V η (σ m))
    rw [hobj_eq u', hobj_eq ((lawsonHansonNNLS V η).2 ∘ σ)] at hmin
    have hcomp : ((lawsonHansonNNLS V η).2 ∘ σ) ∘ σ.symm = (lawsonHansonNNLS V η).2 := by
      ext m; simp
    rwa [hcomp] at hmin
  have heq : u' ∘ σ.symm = (lawsonHansonNNLS V η).2 :=
    huniq (u' ∘ σ.symm) (fun m ↦ lawsonHansonNNLS_nonneg _ _ (σ.symm m)) hle
  have hu' : u' = (lawsonHansonNNLS V η).2 ∘ σ := by
    ext m
    have := congrFun heq (σ m)
    simpa using this
  rw [nnlsPrune_def, nnlsPrune_def, hV, hη]
  change discreteMeasure (x ∘ σ) u' = discreteMeasure x (lawsonHansonNNLS V η).2
  rw [hu', discreteMeasure_def, discreteMeasure_def]
  exact Equiv.sum_comp σ fun m ↦
    ENNReal.ofReal ((lawsonHansonNNLS V η).2 m) • Measure.dirac (x m)

end PermutationInvariance

section ActiveSetStability

private lemma exists_pos_forall_mem_lt {α : Type*} (S : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ S, 0 < f a) : ∃ ε > 0, ∀ a ∈ S, ε < f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s _ ih =>
    obtain ⟨ε, hε, hlt⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have ha : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min (f a / 2) ε, lt_min (half_pos ha) hε, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha)
    · exact lt_of_le_of_lt (min_le_right _ _) (hlt b hbs)

/-- Linear map sending weight perturbations $\Delta\mathbf{w} \in \mathbb{R}^M$ to the active-set
least-squares perturbation $(\mathbf{V}_{P*}^T)^\dagger \mathbf{V}^T \Delta\mathbf{w}$. -/
noncomputable def nnlsWeightOp {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun x := WithLp.toLp 2 (nnlsSubproblemLinearMap V P (Vᵀ *ᵥ x.ofLp))
  map_add' x y := by
    ext i
    have hadd : (x + y).ofLp = x.ofLp + y.ofLp := rfl
    rw [hadd, Matrix.mulVec_add, map_add]
    rfl
  map_smul' c x := by
    ext i
    have hsmul : (c • x).ofLp = c • x.ofLp := rfl
    rw [hsmul, Matrix.mulVec_smul, map_smul]
    rfl

/-- Application of `nnlsWeightOp` reduces to `nnlsSubproblemVec`. -/
@[simp]
theorem nnlsWeightOp_apply_ofLp {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M))
    (x : EuclideanSpace ℝ (Fin M)) :
    (nnlsWeightOp V P x).ofLp = nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp) := by
  exact nnlsSubproblemLinearMap_apply V P (Vᵀ *ᵥ x.ofLp)

/-- Linear map sending weight perturbations $\Delta\mathbf{w} \in \mathbb{R}^M$ to the active-set
dual perturbation $\mathbf{V}(\mathbf{I} - \mathbf{V}_{P*}^T(\mathbf{V}_{P*}^T)^\dagger)
\mathbf{V}^T \Delta\mathbf{w}$. -/
noncomputable def nnlsDualOp {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun x := WithLp.toLp 2 (nnlsDualVec V (Vᵀ *ᵥ x.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)))
  map_add' x y := by
    ext i
    have hadd : (x + y).ofLp = x.ofLp + y.ofLp := rfl
    have hsub : nnlsSubproblemVec V P (Vᵀ *ᵥ (x.ofLp + y.ofLp)) =
        nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp) + nnlsSubproblemVec V P (Vᵀ *ᵥ y.ofLp) := by
      have hm := (nnlsSubproblemLinearMap V P).map_add (Vᵀ *ᵥ x.ofLp) (Vᵀ *ᵥ y.ofLp)
      simp only [nnlsSubproblemLinearMap_apply] at hm
      rw [Matrix.mulVec_add, hm]
    change nnlsDualVec V (Vᵀ *ᵥ (x + y).ofLp)
        (nnlsSubproblemVec V P (Vᵀ *ᵥ (x + y).ofLp)) i =
      nnlsDualVec V (Vᵀ *ᵥ x.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)) i +
        nnlsDualVec V (Vᵀ *ᵥ y.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ y.ofLp)) i
    rw [hadd, hsub, Matrix.mulVec_add, nnlsDualVec_apply, nnlsDualVec_apply,
      nnlsDualVec_apply, Matrix.mulVec_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    ext i
    have hsmul : (c • x).ofLp = c • x.ofLp := rfl
    have hsub : nnlsSubproblemVec V P (Vᵀ *ᵥ (c • x.ofLp)) =
        c • nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp) := by
      have hm := (nnlsSubproblemLinearMap V P).map_smul c (Vᵀ *ᵥ x.ofLp)
      simp only [nnlsSubproblemLinearMap_apply] at hm
      rw [Matrix.mulVec_smul, hm]
    change nnlsDualVec V (Vᵀ *ᵥ (c • x).ofLp)
        (nnlsSubproblemVec V P (Vᵀ *ᵥ (c • x).ofLp)) i =
      c * nnlsDualVec V (Vᵀ *ᵥ x.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)) i
    rw [hsmul, hsub, Matrix.mulVec_smul, nnlsDualVec_apply, nnlsDualVec_apply,
      Matrix.mulVec_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private lemma subproblemVec_diff_norm_le {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (w wtilde : Fin M → ℝ) :
    ‖WithLp.toLp 2 (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w))‖ ≤
      ‖(nnlsWeightOp V P).toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ := by
  have heq : WithLp.toLp 2
      (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w)) =
      (nnlsWeightOp V P).toContinuousLinearMap (WithLp.toLp 2 (wtilde - w)) := by
    ext i
    change (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w)) i =
      (nnlsWeightOp V P (WithLp.toLp 2 (wtilde - w))).ofLp i
    rw [nnlsWeightOp_apply_ofLp]
    have hsub : nnlsSubproblemVec V P (Vᵀ *ᵥ (WithLp.toLp 2 (wtilde - w)).ofLp) =
        nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w) := by
      have hm := (nnlsSubproblemLinearMap V P).map_sub (Vᵀ *ᵥ wtilde) (Vᵀ *ᵥ w)
      simp only [nnlsSubproblemLinearMap_apply] at hm
      change nnlsSubproblemVec V P (Vᵀ *ᵥ (wtilde - w)) = _
      rw [Matrix.mulVec_sub, hm]
    rw [hsub]
  rw [heq]
  exact (nnlsWeightOp V P).toContinuousLinearMap.le_opNorm _

private lemma subproblemVec_diff_abs_le {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (w wtilde : Fin M → ℝ) (i : Fin M) :
    |nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i - nnlsSubproblemVec V P (Vᵀ *ᵥ w) i| ≤
      ‖(nnlsWeightOp V P).toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ := by
  have h1 : |nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i - nnlsSubproblemVec V P (Vᵀ *ᵥ w) i| ≤
      ‖WithLp.toLp 2 (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) -
        nnlsSubproblemVec V P (Vᵀ *ᵥ w))‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
      (WithLp.toLp 2 (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w))) i
  exact h1.trans (subproblemVec_diff_norm_le V P w wtilde)

private lemma dualVec_diff_abs_le {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (w wtilde : Fin M → ℝ) (i : Fin M) :
    |nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) i -
        nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)) i| ≤
      ‖(nnlsDualOp V P).toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ := by
  have heq : WithLp.toLp 2
      (nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) -
        nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w))) =
      (nnlsDualOp V P).toContinuousLinearMap (WithLp.toLp 2 (wtilde - w)) := by
    have hmap := (nnlsDualOp V P).map_sub (WithLp.toLp 2 wtilde) (WithLp.toLp 2 w)
    have hdiff : WithLp.toLp 2 wtilde - WithLp.toLp 2 w = WithLp.toLp 2 (wtilde - w) := rfl
    rw [hdiff] at hmap
    exact hmap.symm
  have h1 : |nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) i -
        nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)) i| ≤
      ‖WithLp.toLp 2 (nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) -
        nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)))‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2
      (nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) -
        nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)))) i
  exact h1.trans (heq ▸ (nnlsDualOp V P).toContinuousLinearMap.le_opNorm _)

private lemma stepRatio_perturbation_bound {u u' s s' C_u L_s r : ℝ}
    (hu_pos : 0 < u) (hs_neg : s < 0) (_hr : 0 ≤ r)
    (hdu : |u' - u| ≤ C_u * r) (hds : |s' - s| ≤ L_s * r)
    (hden_small : (C_u + L_s) * r ≤ (u - s) / 2) :
    |-u' / (s' - u') - (-u / (s - u))| ≤
      (2 * (C_u * |s| + |u| * L_s) / (u - s) ^ 2) * r := by
  have hD : 0 < u - s := by linarith
  have hdiff_den : |(u' - s') - (u - s)| ≤ (u - s) / 2 := by
    have h1 : (u' - s') - (u - s) = (u' - u) - (s' - s) := by ring
    rw [h1]
    calc |(u' - u) - (s' - s)|
        ≤ |u' - u| + |s' - s| := abs_sub _ _
      _ ≤ C_u * r + L_s * r := add_le_add hdu hds
      _ = (C_u + L_s) * r := by ring
      _ ≤ (u - s) / 2 := hden_small
  have hD' : (u - s) / 2 ≤ u' - s' := by linarith [(abs_le.mp hdiff_den).1]
  have hD'_pos : 0 < u' - s' := lt_of_lt_of_le (half_pos hD) hD'
  have hsimp : -u' / (s' - u') - (-u / (s - u)) =
      (-(u' - u) * s + u * (s' - s)) / ((u' - s') * (u - s)) := by
    have h1 : s' - u' = -(u' - s') := by ring
    have h2 : s - u = -(u - s) := by ring
    rw [h1, h2, neg_div_neg_eq, neg_div_neg_eq]
    field_simp [hD'_pos.ne', hD.ne']
    ring
  rw [hsimp, abs_div, abs_of_pos (mul_pos hD'_pos hD)]
  have hnum : |-(u' - u) * s + u * (s' - s)| ≤ (C_u * |s| + |u| * L_s) * r := by
    calc |-(u' - u) * s + u * (s' - s)|
        ≤ |-(u' - u) * s| + |u * (s' - s)| := abs_add_le _ _
      _ = |u' - u| * |s| + |u| * |s' - s| := by rw [abs_mul, abs_neg, abs_mul]
      _ ≤ (C_u * r) * |s| + |u| * (L_s * r) :=
          add_le_add (mul_le_mul_of_nonneg_right hdu (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hds (abs_nonneg _))
      _ = (C_u * |s| + |u| * L_s) * r := by ring
  have hden_prod : (u - s) ^ 2 / 2 ≤ (u' - s') * (u - s) := by nlinarith
  have hdiv : |-(u' - u) * s + u * (s' - s)| / ((u' - s') * (u - s)) ≤
      ((C_u * |s| + |u| * L_s) * r) / ((u - s) ^ 2 / 2) := by
    have hstep1 : |-(u' - u) * s + u * (s' - s)| / ((u' - s') * (u - s)) ≤
        ((C_u * |s| + |u| * L_s) * r) / ((u' - s') * (u - s)) :=
      div_le_div_of_nonneg_right hnum (mul_pos hD'_pos hD).le
    have hnonneg : 0 ≤ (C_u * |s| + |u| * L_s) * r := by
      have : 0 ≤ |u' - u| * |s| + |u| * |s' - s| := by positivity
      have hle : |u' - u| * |s| + |u| * |s' - s| ≤ (C_u * |s| + |u| * L_s) * r := by
        calc |u' - u| * |s| + |u| * |s' - s|
            ≤ (C_u * r) * |s| + |u| * (L_s * r) :=
              add_le_add (mul_le_mul_of_nonneg_right hdu (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hds (abs_nonneg _))
          _ = (C_u * |s| + |u| * L_s) * r := by ring
      exact this.trans hle
    exact hstep1.trans (div_le_div_of_nonneg_left hnonneg (half_pos (sq_pos_of_pos hD)) hden_prod)
  refine hdiv.trans_eq ?_
  field_simp [hD.ne']

private lemma nnlsInnerLoop_stable_of_valid {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ} {P : Finset (Fin M)} {u : Fin M → ℝ}
    (hV : NNLSInnerValid V (Vᵀ *ᵥ w) P u)
    (hu_nn : ∀ i ∈ P, 0 ≤ u i)
    (hu_pos_on_Q : ∀ i ∈ P, nnlsSubproblemVec V P (Vᵀ *ᵥ w) i ≤ 0 → 0 < u i)
    (C_u : ℝ) (hCu : 0 ≤ C_u) :
    ∃ ε > 0, ∀ (wtilde u' : Fin M → ℝ),
      ‖WithLp.toLp 2 (wtilde - w)‖ < ε →
      (∀ i : Fin M, |u' i - u i| ≤ C_u * ‖WithLp.toLp 2 (wtilde - w)‖) →
      nnlsInnerLoop V (Vᵀ *ᵥ wtilde) P u' =
        ((nnlsInnerLoop V (Vᵀ *ᵥ w) P u).1,
          nnlsSubproblemVec V (nnlsInnerLoop V (Vᵀ *ᵥ w) P u).1 (Vᵀ *ᵥ wtilde)) := by
  induction hV generalizing C_u with
  | done P u hpos =>
    let L_s := ‖(nnlsWeightOp V P).toContinuousLinearMap‖
    have hLs_nn : 0 ≤ L_s := norm_nonneg _
    obtain ⟨ε, hε, hε_lt⟩ := exists_pos_forall_mem_lt P
      (fun i hi ↦ div_pos (hpos i hi) (by linarith : 0 < L_s + 1))
    refine ⟨ε, hε, fun wtilde u' hr _ ↦ ?_⟩
    have hpos' : ∀ i ∈ P, 0 < nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i := fun i hi ↦ by
      have hdiff := subproblemVec_diff_abs_le V P w wtilde i
      have hlt : L_s * ‖WithLp.toLp 2 (wtilde - w)‖ < nnlsSubproblemVec V P (Vᵀ *ᵥ w) i := by
        have h1 : ‖WithLp.toLp 2 (wtilde - w)‖ < nnlsSubproblemVec V P (Vᵀ *ᵥ w) i / (L_s + 1) :=
          hr.trans (hε_lt i hi)
        have h2 : (L_s + 1) * ‖WithLp.toLp 2 (wtilde - w)‖ < nnlsSubproblemVec V P (Vᵀ *ᵥ w) i :=
          (lt_div_iff₀' (by linarith : 0 < L_s + 1)).mp h1
        nlinarith [norm_nonneg (WithLp.toLp 2 (wtilde - w))]
      linarith [(abs_le.mp hdiff).1]
    rw [nnlsInnerLoop_eq_self_of_pos _ _ _ _ hpos', nnlsInnerLoop_eq_self_of_pos _ _ _ _ hpos]
  | step P u iRem hnz hiRemP hiRem_le huniq _ ih =>
    let s := nnlsSubproblemVec V P (Vᵀ *ᵥ w)
    let Q := P.filter (fun i ↦ s i ≤ 0)
    let α := nnlsStepRatio u s iRem
    let u_next : Fin M → ℝ := fun i ↦ if i = iRem then 0 else u i + α * (s i - u i)
    let L_s := ‖(nnlsWeightOp V P).toContinuousLinearMap‖
    have hLs_nn : 0 ≤ L_s := norm_nonneg _
    have hu_iRem_pos : 0 < u iRem := hu_pos_on_Q iRem hiRemP hiRem_le
    have hs_iRem_neg : s iRem < 0 := lt_of_le_of_ne hiRem_le (hnz iRem hiRemP)
    have hα_pos : 0 < α := by
      have : α = u iRem / (u iRem - s iRem) := by
        simp only [α, nnlsStepRatio_apply]
        have hneg : s iRem - u iRem = -(u iRem - s iRem) := by ring
        rw [hneg, neg_div_neg_eq]
      rw [this]
      exact div_pos hu_iRem_pos (by linarith)
    have hα_lt_one : α < 1 := by
      have : α = u iRem / (u iRem - s iRem) := by
        simp only [α, nnlsStepRatio_apply]
        have hneg : s iRem - u iRem = -(u iRem - s iRem) := by ring
        rw [hneg, neg_div_neg_eq]
      rw [this, div_lt_one (by linarith)]
      linarith
    have hu_next_pos : ∀ j ∈ P.erase iRem, 0 < u_next j := fun j hj ↦ by
      obtain ⟨hj_ne, hjP⟩ := Finset.mem_erase.mp hj
      simp only [u_next, hj_ne, ↓reduceIte]
      by_cases hsj : s j ≤ 0
      · have hlt := huniq j hjP hsj hj_ne
        have huj : 0 < u j := hu_pos_on_Q j hjP hsj
        have hden : 0 < u j - s j := by linarith
        have hrat : nnlsStepRatio u s j = u j / (u j - s j) := by
          simp only [nnlsStepRatio_apply]
          have hneg : s j - u j = -(u j - s j) := by ring
          rw [hneg, neg_div_neg_eq]
        rw [hrat, lt_div_iff₀ hden] at hlt
        linarith
      · push Not at hsj
        have hconv : u j + α * (s j - u j) = (1 - α) * u j + α * s j := by ring
        rw [hconv]
        have h1 : 0 ≤ (1 - α) * u j := mul_nonneg (by linarith) (hu_nn j hjP)
        have h2 : 0 < α * s j := mul_pos hα_pos hsj
        linarith
    let L_rat : Fin M → ℝ := fun i ↦ 2 * (C_u * |s i| + |u i| * L_s) / (u i - s i) ^ 2
    have hLrat_nn : ∀ i : Fin M, 0 ≤ L_rat i := fun i ↦ by
      dsimp [L_rat]
      positivity
    let C_next : ℝ := 2 * C_u + 2 * L_s + L_rat iRem * ∑ i : Fin M, |s i - u i|
    have hCnext_nn : 0 ≤ C_next := by
      have hsum_nn : 0 ≤ ∑ i : Fin M, |s i - u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have := hLrat_nn iRem
      dsimp [C_next]
      nlinarith
    obtain ⟨ε_next, hε_next, hih⟩ := ih (fun j hj ↦ (hu_next_pos j hj).le)
      (fun j hj _ ↦ hu_next_pos j hj) C_next hCnext_nn
    obtain ⟨ε_sign, hε_sign, hsign_lt⟩ := exists_pos_forall_mem_lt P
      (fun i hi ↦ div_pos (abs_pos.mpr (hnz i hi)) (by linarith : 0 < L_s + 1))
    obtain ⟨ε_den, hε_den, hden_lt⟩ := exists_pos_forall_mem_lt Q fun i hi ↦ by
      have hiP := (Finset.mem_filter.mp hi).1
      have hsi := (Finset.mem_filter.mp hi).2
      have hD : 0 < u i - s i := by linarith [hu_pos_on_Q i hiP hsi]
      exact div_pos (half_pos hD) (by linarith : 0 < C_u + L_s + 1)
    let ε_alpha : ℝ := 1 / (L_rat iRem + 1)
    have hε_alpha : 0 < ε_alpha := div_pos one_pos (by linarith [hLrat_nn iRem])
    obtain ⟨ε_gap, hε_gap, hgap_lt⟩ := exists_pos_forall_mem_lt (Q.erase iRem) fun j hj ↦ by
      obtain ⟨hne, hjQ⟩ := Finset.mem_erase.mp hj
      have hgap : 0 < nnlsStepRatio u s j - α :=
        sub_pos.mpr (huniq j (Finset.mem_filter.mp hjQ).1 (Finset.mem_filter.mp hjQ).2 hne)
      exact div_pos hgap (by linarith [hLrat_nn iRem, hLrat_nn j] :
        0 < L_rat iRem + L_rat j + 1)
    refine ⟨min ε_next (min ε_sign (min ε_den (min ε_alpha ε_gap))),
      lt_min hε_next (lt_min hε_sign (lt_min hε_den (lt_min hε_alpha hε_gap))),
      fun wtilde u' hr hdu ↦ ?_⟩
    set r := ‖WithLp.toLp 2 (wtilde - w)‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_next : r < ε_next := lt_of_lt_of_le hr (min_le_left _ _)
    have hr_sign : r < ε_sign := lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_left _ _))
    have hr_den : r < ε_den := lt_of_lt_of_le hr
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_alpha : r < ε_alpha := lt_of_lt_of_le hr
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hr_gap : r < ε_gap := lt_of_lt_of_le hr
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    let s' := nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)
    have hs_same_sign : ∀ i ∈ P, (s' i ≤ 0 ↔ s i ≤ 0) := fun i hi ↦ by
      have hds := subproblemVec_diff_abs_le V P w wtilde i
      have hlt : L_s * r < |s i| := by
        have h1 : (L_s + 1) * r < |s i| :=
          (lt_div_iff₀' (by linarith : 0 < L_s + 1)).mp (hr_sign.trans (hsign_lt i hi))
        nlinarith
      constructor
      · intro hle
        by_contra hpos
        push Not at hpos
        rw [abs_of_pos hpos] at hlt
        linarith [(abs_le.mp hds).1]
      · intro hle
        have hneg : s i < 0 := lt_of_le_of_ne hle (hnz i hi)
        rw [abs_of_neg hneg] at hlt
        linarith [(abs_le.mp hds).2]
    have hrat_bound : ∀ i ∈ Q, |nnlsStepRatio u' s' i - nnlsStepRatio u s i| ≤ L_rat i * r := by
      intro i hiQ
      have hiP := (Finset.mem_filter.mp hiQ).1
      have hsi := (Finset.mem_filter.mp hiQ).2
      have hden_s : (C_u + L_s) * r ≤ (u i - s i) / 2 := by
        have h1 : (C_u + L_s + 1) * r < (u i - s i) / 2 :=
          (lt_div_iff₀' (by linarith : 0 < C_u + L_s + 1)).mp (hr_den.trans (hden_lt i hiQ))
        nlinarith
      rw [nnlsStepRatio_apply, nnlsStepRatio_apply]
      exact stepRatio_perturbation_bound (hu_pos_on_Q i hiP hsi)
        (lt_of_le_of_ne hsi (hnz i hiP)) hr_nn (hdu i)
        (subproblemVec_diff_abs_le V P w wtilde i) hden_s
    have hiRemQ : iRem ∈ Q := Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩
    have hiRem_le' : s' iRem ≤ 0 := (hs_same_sign iRem hiRemP).mpr hiRem_le
    have huniq' : ∀ j ∈ P, s' j ≤ 0 → j ≠ iRem →
        nnlsStepRatio u' s' iRem < nnlsStepRatio u' s' j := by
      intro j hjP hj_le' hj_ne
      have hj_le : s j ≤ 0 := (hs_same_sign j hjP).mp hj_le'
      have hjQ : j ∈ Q := Finset.mem_filter.mpr ⟨hjP, hj_le⟩
      have hj_er : j ∈ Q.erase iRem := Finset.mem_erase.mpr ⟨hj_ne, hjQ⟩
      have h1 := hrat_bound iRem hiRemQ
      have h2 := hrat_bound j hjQ
      have hlt : (L_rat iRem + L_rat j) * r < nnlsStepRatio u s j - α := by
        have hg : (L_rat iRem + L_rat j + 1) * r < nnlsStepRatio u s j - α :=
          (lt_div_iff₀' (by linarith [hLrat_nn iRem, hLrat_nn j] :
            0 < L_rat iRem + L_rat j + 1)).mp (hr_gap.trans (hgap_lt j hj_er))
        nlinarith
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    rw [nnlsInnerLoop_eq_step_of_unique_dec V (Vᵀ *ᵥ wtilde) P u' hiRemP hiRem_le' huniq',
      nnlsInnerLoop_eq_step_of_unique_dec V (Vᵀ *ᵥ w) P u hiRemP hiRem_le huniq]
    let α' := nnlsStepRatio u' s' iRem
    have hα_diff : |α' - α| ≤ L_rat iRem * r := hrat_bound iRem hiRemQ
    have hα_small : |α' - α| ≤ 1 := by
      have h1 : (L_rat iRem + 1) * r < 1 :=
        (lt_div_iff₀' (by linarith [hLrat_nn iRem] : 0 < L_rat iRem + 1)).mp hr_alpha
      nlinarith
    have hα'_abs : |α'| ≤ 2 := by
      have h1 : |α| ≤ 1 := by rw [abs_of_pos hα_pos]; exact hα_lt_one.le
      calc |α'| = |(α' - α) + α| := by ring_nf
        _ ≤ |α' - α| + |α| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add hα_small h1
        _ = 2 := by norm_num
    have h1mα'_abs : |1 - α'| ≤ 2 := by
      have h1 : |1 - α| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      calc |1 - α'| = |(1 - α) - (α' - α)| := by ring_nf
        _ ≤ |1 - α| + |α' - α| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 hα_small
        _ = 2 := by norm_num
    refine hih wtilde _ hr_next fun i ↦ ?_
    by_cases hi : i = iRem
    · simp only [hi, ↓reduceIte, sub_self, abs_zero]
      exact mul_nonneg hCnext_nn hr_nn
    · simp only [hi, ↓reduceIte]
      have hdecomp : (u' i + α' * (s' i - u' i)) - (u i + α * (s i - u i)) =
          (1 - α') * (u' i - u i) + α' * (s' i - s i) + (α' - α) * (s i - u i) := by ring
      rw [hdecomp]
      have hterm1 : |(1 - α') * (u' i - u i)| ≤ 2 * C_u * r := by
        rw [abs_mul]
        calc |1 - α'| * |u' i - u i|
            ≤ 2 * (C_u * r) := mul_le_mul h1mα'_abs (hdu i) (abs_nonneg _) (by norm_num)
          _ = 2 * C_u * r := by ring
      have hterm2 : |α' * (s' i - s i)| ≤ 2 * L_s * r := by
        rw [abs_mul]
        calc |α'| * |s' i - s i|
            ≤ 2 * (L_s * r) :=
              mul_le_mul hα'_abs (subproblemVec_diff_abs_le V P w wtilde i)
                (abs_nonneg _) (by norm_num)
          _ = 2 * L_s * r := by ring
      have hterm3 : |(α' - α) * (s i - u i)| ≤
          (L_rat iRem * ∑ j : Fin M, |s j - u j|) * r := by
        rw [abs_mul]
        have hsingle : |s i - u i| ≤ ∑ j : Fin M, |s j - u j| :=
          Finset.single_le_sum (f := fun j ↦ |s j - u j|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
        calc |α' - α| * |s i - u i|
            ≤ (L_rat iRem * r) * (∑ j : Fin M, |s j - u j|) :=
              mul_le_mul hα_diff hsingle (abs_nonneg _) (mul_nonneg (hLrat_nn iRem) hr_nn)
          _ = (L_rat iRem * ∑ j : Fin M, |s j - u j|) * r := by ring
      calc |(1 - α') * (u' i - u i) + α' * (s' i - s i) + (α' - α) * (s i - u i)|
          ≤ |(1 - α') * (u' i - u i) + α' * (s' i - s i)| + |(α' - α) * (s i - u i)| :=
            abs_add_le _ _
        _ ≤ |(1 - α') * (u' i - u i)| + |α' * (s' i - s i)| + |(α' - α) * (s i - u i)| :=
            add_le_add (abs_add_le ((1 - α') * (u' i - u i)) (α' * (s' i - s i))) le_rfl
        _ ≤ 2 * C_u * r + 2 * L_s * r + (L_rat iRem * ∑ j : Fin M, |s j - u j|) * r :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = C_next * r := by dsimp [C_next]; ring

private lemma nnlsOuterLoop_stable_of_valid {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ} {P : Finset (Fin M)}
    (hV : NNLSOuterValid V (Vᵀ *ᵥ w) P)
    (hLI : LinearIndependent ℝ (fun p : P ↦ V p.1))
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P (Vᵀ *ᵥ w) i) :
    ∃ ε > 0, ∀ wtilde : Fin M → ℝ, ‖WithLp.toLp 2 (wtilde - w)‖ < ε →
      ∃ hpos' : ∀ i ∈ P, 0 < nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i,
        nnlsOuterLoop V (Vᵀ *ᵥ wtilde) P hpos' =
          ((nnlsOuterLoop V (Vᵀ *ᵥ w) P hpos).1,
            nnlsSubproblemVec V (nnlsOuterLoop V (Vᵀ *ᵥ w) P hpos).1 (Vᵀ *ᵥ wtilde)) := by
  induction hV with
  | done P _ hd hcard =>
    let L_s := ‖(nnlsWeightOp V P).toContinuousLinearMap‖
    have hLs_nn : 0 ≤ L_s := norm_nonneg _
    obtain ⟨ε, hε, hε_lt⟩ := exists_pos_forall_mem_lt P
      (fun i hi ↦ div_pos (hpos i hi) (by linarith : 0 < L_s + 1))
    refine ⟨ε, hε, fun wtilde hr ↦ ?_⟩
    have hpos' : ∀ i ∈ P, 0 < nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i := fun i hi ↦ by
      have hdiff := subproblemVec_diff_abs_le V P w wtilde i
      have hlt : L_s * ‖WithLp.toLp 2 (wtilde - w)‖ < nnlsSubproblemVec V P (Vᵀ *ᵥ w) i := by
        have h1 : (L_s + 1) * ‖WithLp.toLp 2 (wtilde - w)‖ < nnlsSubproblemVec V P (Vᵀ *ᵥ w) i :=
          (lt_div_iff₀' (by linarith : 0 < L_s + 1)).mp (hr.trans (hε_lt i hi))
        nlinarith [norm_nonneg (WithLp.toLp 2 (wtilde - w))]
      linarith [(abs_le.mp hdiff).1]
    refine ⟨hpos', ?_⟩
    have hd' : ∀ i : Fin M,
        nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) i ≤ 0 := fun i ↦ by
      rw [nnlsDualVec_nnlsSubproblemVec_eq_zero_of_card_eq V P hLI hcard (Vᵀ *ᵥ wtilde)]
      exact le_rfl
    rw [nnlsOuterLoop_eq_self_of_dual_nonpos _ _ _ hpos' hd',
      nnlsOuterLoop_eq_self_of_dual_nonpos _ _ _ hpos hd]
  | step P m _ hm_pos huniq hinner _ ih =>
    let sP := nnlsSubproblemVec V P (Vᵀ *ᵥ w)
    let dP := nnlsDualVec V (Vᵀ *ᵥ w) sP
    let res := nnlsInnerLoop V (Vᵀ *ᵥ w) (insert m P) sP
    have hspec := nnlsInnerLoop_spec V (Vᵀ *ᵥ w) (insert m P) sP
    have hLI_ins : LinearIndependent ℝ (fun p : ↥(insert m P) ↦ V p.1) :=
      linearIndependent_insert_of_nnlsDualVec_pos V P (Vᵀ *ᵥ w) hLI hm_pos
    have hLI_res : LinearIndependent ℝ (fun p : res.1 ↦ V p.1) := by
      let emb : res.1 → ↥(insert m P) := fun p ↦ ⟨p.1, hspec.1 p.2⟩
      exact hLI_ins.comp emb (fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))
    obtain ⟨ε_next, hε_next, hih⟩ := ih hLI_res (fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi)
    have hmP : m ∉ P := notMem_of_nnlsDualVec_pos V P (Vᵀ *ᵥ w) hm_pos
    have hsP_nn : ∀ i ∈ insert m P, 0 ≤ sP i := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiP
      · simp [sP, nnlsSubproblemVec_outside V P _ hmP]
      · exact (hpos i hiP).le
    have hsP_posQ : ∀ i ∈ insert m P,
        nnlsSubproblemVec V (insert m P) (Vᵀ *ᵥ w) i ≤ 0 → 0 < sP i := fun i hi hle ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiP
      · exact False.elim
          ((nnlsSubproblemVec_insert_pos_of_dual_pos V P (Vᵀ *ᵥ w) hm_pos).not_ge hle)
      · exact hpos i hiP
    let L_s := ‖(nnlsWeightOp V P).toContinuousLinearMap‖
    let L_d := ‖(nnlsDualOp V P).toContinuousLinearMap‖
    have hLs_nn : 0 ≤ L_s := norm_nonneg _
    have hLd_nn : 0 ≤ L_d := norm_nonneg _
    obtain ⟨ε_inner, hε_inner, hinner_stab⟩ :=
      nnlsInnerLoop_stable_of_valid hinner hsP_nn hsP_posQ L_s hLs_nn
    obtain ⟨ε_posP, hε_posP, hposP_lt⟩ := exists_pos_forall_mem_lt P
      (fun i hi ↦ div_pos (hpos i hi) (by linarith : 0 < L_s + 1))
    let ε₀ : ℝ := dP m / (L_d + 1)
    have hε₀ : 0 < ε₀ := div_pos hm_pos (by linarith : 0 < L_d + 1)
    obtain ⟨ε₁, hε₁, hε₁_lt⟩ := exists_pos_forall_mem_lt (Finset.univ.erase m) fun j hj ↦
      div_pos (sub_pos.mpr (huniq j (Finset.mem_erase.mp hj).1))
        (by linarith : 0 < 2 * (L_d + 1))
    refine ⟨min ε_next (min ε_inner (min ε_posP (min ε₀ ε₁))),
      lt_min hε_next (lt_min hε_inner (lt_min hε_posP (lt_min hε₀ hε₁))),
      fun wtilde hr ↦ ?_⟩
    set r := ‖WithLp.toLp 2 (wtilde - w)‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_next : r < ε_next := lt_of_lt_of_le hr (min_le_left _ _)
    have hr_inner : r < ε_inner := lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_left _ _))
    have hr_posP : r < ε_posP := lt_of_lt_of_le hr
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_0 : r < ε₀ := lt_of_lt_of_le hr
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hr_1 : r < ε₁ := lt_of_lt_of_le hr
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hpos' : ∀ i ∈ P, 0 < nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i := fun i hi ↦ by
      have hdiff := subproblemVec_diff_abs_le V P w wtilde i
      have h1 : (L_s + 1) * r < sP i :=
        (lt_div_iff₀' (by linarith : 0 < L_s + 1)).mp (hr_posP.trans (hposP_lt i hi))
      have hlt : L_s * r < sP i := by nlinarith
      linarith [(abs_le.mp hdiff).1]
    refine ⟨hpos', ?_⟩
    have hm_pos' : 0 < nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) m := by
      have hdiff := dualVec_diff_abs_le V P w wtilde m
      have h1 : (L_d + 1) * r < dP m := (lt_div_iff₀' (by linarith : 0 < L_d + 1)).mp hr_0
      have hlt : L_d * r < dP m := by nlinarith
      linarith [(abs_le.mp hdiff).1]
    have huniq' : ∀ j : Fin M, j ≠ m →
        nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) j <
          nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) m := by
      intro j hj
      have hj_er : j ∈ (Finset.univ : Finset (Fin M)).erase m :=
        Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hdm := dualVec_diff_abs_le V P w wtilde m
      have hdj := dualVec_diff_abs_le V P w wtilde j
      have h1 : 2 * (L_d + 1) * r < dP m - dP j :=
        (lt_div_iff₀' (by linarith : 0 < 2 * (L_d + 1))).mp (hr_1.trans (hε₁_lt j hj_er))
      have hlt : 2 * L_d * r < dP m - dP j := by nlinarith
      linarith [(abs_le.mp hdm).1, (abs_le.mp hdj).2]
    have hinner_eq := hinner_stab wtilde (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) hr_inner
      (fun i ↦ subproblemVec_diff_abs_le V P w wtilde i)
    have hres1_eq : (nnlsInnerLoop V (Vᵀ *ᵥ wtilde) (insert m P)
        (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde))).1 = res.1 := by
      rw [hinner_eq]
    obtain ⟨hpos_res', hih_eq⟩ := hih wtilde hr_next
    have hcongr : ∀ {Q₁ Q₂ : Finset (Fin M)} (hQ : Q₁ = Q₂)
        (hp₁ : ∀ i ∈ Q₁, 0 < nnlsSubproblemVec V Q₁ (Vᵀ *ᵥ wtilde) i)
        (hp₂ : ∀ i ∈ Q₂, 0 < nnlsSubproblemVec V Q₂ (Vᵀ *ᵥ wtilde) i),
        nnlsOuterLoop V (Vᵀ *ᵥ wtilde) Q₁ hp₁ = nnlsOuterLoop V (Vᵀ *ᵥ wtilde) Q₂ hp₂ := by
      intro Q₁ Q₂ hQ hp₁ hp₂
      subst hQ
      rfl
    rw [nnlsOuterLoop_eq_step_of_unique V (Vᵀ *ᵥ wtilde) P hpos' hm_pos' huniq',
      nnlsOuterLoop_eq_step_of_unique V (Vᵀ *ᵥ w) P hpos hm_pos huniq,
      hcongr hres1_eq _ hpos_res']
    exact hih_eq

/-- Multi-iteration active-set persistence and Euclidean weight stability of Lawson-Hanson NNLS:
under a valid unperturbed execution trace `NNLSOuterValid V (Vᵀ *ᵥ w) ∅`, sufficiently small
weight perturbations leave the final active set invariant and satisfy the exact operator-norm
bound $\lVert \widetilde{\mathbf{u}} - \mathbf{u} \rVert_2 \leq
\lVert (\mathbf{V}_{P_0*}^T)^\dagger \mathbf{V}^T \rVert_2 \lVert \widetilde{\mathbf{w}} -
\mathbf{w} \rVert_2$. -/
theorem lawsonHansonNNLS_activeSet_stable {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    (hV : NNLSOuterValid V (Vᵀ *ᵥ w) ∅) :
    ∃ ε > 0, ∀ wtilde : Fin M → ℝ, ‖WithLp.toLp 2 (wtilde - w)‖ < ε →
      (lawsonHansonNNLS V (Vᵀ *ᵥ wtilde)).1 = (lawsonHansonNNLS V (Vᵀ *ᵥ w)).1 ∧
      (lawsonHansonNNLS V (Vᵀ *ᵥ wtilde)).2 =
        nnlsSubproblemVec V (lawsonHansonNNLS V (Vᵀ *ᵥ w)).1 (Vᵀ *ᵥ wtilde) ∧
      ‖WithLp.toLp 2
          ((lawsonHansonNNLS V (Vᵀ *ᵥ wtilde)).2 - (lawsonHansonNNLS V (Vᵀ *ᵥ w)).2)‖ ≤
        ‖(nnlsWeightOp V (lawsonHansonNNLS V (Vᵀ *ᵥ w)).1).toContinuousLinearMap‖ *
          ‖WithLp.toLp 2 (wtilde - w)‖ := by
  have hLI0 : LinearIndependent ℝ (fun p : (∅ : Finset (Fin M)) ↦ V p.1) :=
    Fintype.linearIndependent_iff.mpr fun _ _ p ↦ False.elim (Finset.notMem_empty p.1 p.2)
  obtain ⟨ε, hε, hstab⟩ := nnlsOuterLoop_stable_of_valid hV hLI0
    (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))
  refine ⟨ε, hε, fun wtilde hr ↦ ?_⟩
  obtain ⟨_, heq⟩ := hstab wtilde hr
  have hlaw : lawsonHansonNNLS V (Vᵀ *ᵥ wtilde) =
      ((lawsonHansonNNLS V (Vᵀ *ᵥ w)).1,
        nnlsSubproblemVec V (lawsonHansonNNLS V (Vᵀ *ᵥ w)).1 (Vᵀ *ᵥ wtilde)) := by
    simpa only [lawsonHansonNNLS_eq_nnlsOuterLoop] using heq
  have h1 : (lawsonHansonNNLS V (Vᵀ *ᵥ wtilde)).1 = (lawsonHansonNNLS V (Vᵀ *ᵥ w)).1 := by
    rw [hlaw]
  have h2 : (lawsonHansonNNLS V (Vᵀ *ᵥ wtilde)).2 =
      nnlsSubproblemVec V (lawsonHansonNNLS V (Vᵀ *ᵥ w)).1 (Vᵀ *ᵥ wtilde) := by
    rw [hlaw]
  refine ⟨h1, h2, ?_⟩
  rw [h2, lawsonHansonNNLS_snd_eq V (Vᵀ *ᵥ w)]
  exact subproblemVec_diff_norm_le V (lawsonHansonNNLS V (Vᵀ *ᵥ w)).1 w wtilde

end ActiveSetStability

section TotalVariationStability

private lemma euclidean_norm_le_sum_abs {M : ℕ} (z : Fin M → ℝ) :
    ‖WithLp.toLp 2 z‖ ≤ ∑ m : Fin M, |z m| := by
  rw [EuclideanSpace.norm_eq]
  have hsum_nn : 0 ≤ ∑ m : Fin M, |z m| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  have hsq : ∑ m : Fin M, ‖z m‖ ^ 2 = ∑ m : Fin M, |z m| ^ 2 := by
    simp [Real.norm_eq_abs]
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private lemma sum_abs_le_sqrt_mul_euclidean_norm {M : ℕ} (z : Fin M → ℝ) :
    ∑ m : Fin M, |z m| ≤ Real.sqrt M * ‖WithLp.toLp 2 z‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin M))
    (fun _ ↦ (1 : ℝ)) (fun m ↦ |z m|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [EuclideanSpace.norm_eq]
  simpa [Real.norm_eq_abs] using hcs

/-- Weight-vector total-variation stability of NNLS pruning: under `NNLSAssumptions`, the operator
`nnlsPrune` is locally Lipschitz in `dTV` for fixed-support positive weight perturbations. -/
theorem nnls_tv_stability_weights {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : NNLSAssumptions v x w) :
    ∃ δ₀ > 0, ∃ C > 0, ∀ wtilde : Fin M → ℝ, (∀ m, 0 < wtilde m) →
      dTV (discreteMeasure x w) (discreteMeasure x wtilde) < δ₀ →
      dTV (nnlsPrune v x w) (nnlsPrune v x wtilde) ≤
        C * dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
  let V := vandermondeMatrix v x
  let η := momentVec v x w
  let P₀ := (lawsonHansonNNLS V η).1
  let u := (lawsonHansonNNLS V η).2
  have hV_eq : Vᵀ *ᵥ w = η := vandermondeMatrix_transpose_mulVec_eq_momentVec v x w
  by_cases hN : N = 0
  · refine ⟨1, one_pos, 1, one_pos, fun wtilde _ _ ↦ ?_⟩
    have hP₀ : P₀ = ∅ := Finset.card_eq_zero.mp (hN ▸ hA.output_card_eq)
    have hPtilde : (lawsonHansonNNLS V (momentVec v x wtilde)).1 = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp (hN ▸ lawsonHansonNNLS_card_le V _))
    have hu0 : u = 0 := by
      change (lawsonHansonNNLS V η).2 = 0
      rw [lawsonHansonNNLS_snd_eq, show (lawsonHansonNNLS V η).1 = ∅ from hP₀,
        nnlsSubproblemVec_empty]
    have hutilde0 : (lawsonHansonNNLS V (momentVec v x wtilde)).2 = 0 := by
      rw [lawsonHansonNNLS_snd_eq, hPtilde, nnlsSubproblemVec_empty]
    have hsame : nnlsPrune v x w = nnlsPrune v x wtilde := by
      rw [nnlsPrune_def, nnlsPrune_def]
      change discreteMeasure x u = discreteMeasure x (lawsonHansonNNLS V _).2
      rw [hu0, hutilde0]
    have hdiff0 : tvDiffNorm (nnlsPrune v x w) (nnlsPrune v x wtilde) = 0 := by
      rw [tvDiffNorm_def, Measure.toSignedMeasure_congr hsame, sub_self,
        SignedMeasure.totalVariation_zero]
      simp
    have hd0 : dTV (nnlsPrune v x w) (nnlsPrune v x wtilde) = 0 := by
      rw [dTV_def, hdiff0, zero_div, ite_self]
    rw [hd0, one_mul]
    exact dTV_nonneg _ _
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hP₀_ne : P₀.Nonempty := Finset.card_pos.mp (hA.output_card_eq.symm ▸ hN_pos)
    obtain ⟨m₀, hm₀⟩ := hP₀_ne
    have hμ_pos : 0 < tvNorm (discreteMeasure x w) := by
      rw [tvNorm_discreteMeasure x (fun m ↦ (hA.weights_pos m).le)]
      exact Finset.sum_pos (fun m _ ↦ hA.weights_pos m) ⟨m₀, Finset.mem_univ m₀⟩
    have hν_pos : 0 < tvNorm (nnlsPrune v x w) := by
      rw [nnlsPrune_def, tvNorm_discreteMeasure x (lawsonHansonNNLS_nonneg V η)]
      exact lt_of_lt_of_le (lawsonHansonNNLS_pos_on_active V η hm₀)
        (Finset.single_le_sum (fun m _ ↦ lawsonHansonNNLS_nonneg V η m) (Finset.mem_univ m₀))
    have houter : NNLSOuterValid V (Vᵀ *ᵥ w) ∅ := hV_eq.symm ▸ hA.outer_valid
    obtain ⟨ε, hε, hstab⟩ := lawsonHansonNNLS_activeSet_stable houter
    let L := ‖(nnlsWeightOp V P₀).toContinuousLinearMap‖
    have hL_nn : 0 ≤ L := norm_nonneg _
    let δ₀ : ℝ := min (1 / 3) (ε / (3 * tvNorm (discreteMeasure x w)))
    have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (div_pos hε (by linarith))
    let C : ℝ := (Real.sqrt M * L + 1) * (3 * tvNorm (discreteMeasure x w)) /
      tvNorm (nnlsPrune v x w)
    have hC : 0 < C := by
      have h1 : 0 < Real.sqrt M * L + 1 := by positivity
      exact div_pos (mul_pos h1 (by linarith)) hν_pos
    refine ⟨δ₀, hδ₀, C, hC, fun wtilde hwtilde hd_lt ↦ ?_⟩
    have hμ_fs := isFinitelySupportedMeasure_discreteMeasure x (fun m ↦ (hA.weights_pos m).le)
    have hμt_fs := isFinitelySupportedMeasure_discreteMeasure x (fun m ↦ (hwtilde m).le)
    have hd_third : dTV (discreteMeasure x w) (discreteMeasure x wtilde) < 1 / 3 :=
      lt_of_lt_of_le hd_lt (min_le_left _ _)
    have htv_w : ∑ m : Fin M, |w m - wtilde m| ≤
        3 * tvNorm (discreteMeasure x w) *
          dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
      rw [← tvDiffNorm_discreteMeasure_of_injective hA.nodes_injective
        (fun m ↦ (hA.weights_pos m).le) (fun m ↦ (hwtilde m).le)]
      exact tvDiffNorm_le_three_mul hμ_fs hμt_fs hd_third
    have hnorm_w : ‖WithLp.toLp 2 (wtilde - w)‖ ≤
        3 * tvNorm (discreteMeasure x w) *
          dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
      calc ‖WithLp.toLp 2 (wtilde - w)‖
          ≤ ∑ m : Fin M, |wtilde m - w m| := euclidean_norm_le_sum_abs (wtilde - w)
        _ = ∑ m : Fin M, |w m - wtilde m| :=
            Finset.sum_congr rfl fun m _ ↦ abs_sub_comm _ _
        _ ≤ 3 * tvNorm (discreteMeasure x w) *
              dTV (discreteMeasure x w) (discreteMeasure x wtilde) := htv_w
    have hnorm_lt : ‖WithLp.toLp 2 (wtilde - w)‖ < ε := by
      have hd_eps : dTV (discreteMeasure x w) (discreteMeasure x wtilde) <
          ε / (3 * tvNorm (discreteMeasure x w)) :=
        lt_of_lt_of_le hd_lt (min_le_right _ _)
      have hmul : 3 * tvNorm (discreteMeasure x w) *
          dTV (discreteMeasure x w) (discreteMeasure x wtilde) < ε :=
        (lt_div_iff₀' (by linarith : 0 < 3 * tvNorm (discreteMeasure x w))).mp hd_eps
      exact lt_of_le_of_lt hnorm_w hmul
    have hlip := (hstab wtilde hnorm_lt).2.2
    have hVtilde_eq : Vᵀ *ᵥ wtilde = momentVec v x wtilde :=
      vandermondeMatrix_transpose_mulVec_eq_momentVec v x wtilde
    have hlip' : ‖WithLp.toLp 2
        ((lawsonHansonNNLS V (momentVec v x wtilde)).2 - u)‖ ≤
        L * ‖WithLp.toLp 2 (wtilde - w)‖ := by
      simpa only [hV_eq, hVtilde_eq, u, L, P₀] using hlip
    have htv_u : tvDiffNorm (nnlsPrune v x w) (nnlsPrune v x wtilde) ≤
        (Real.sqrt M * L + 1) * (3 * tvNorm (discreteMeasure x w)) *
          dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
      have htv_eq : tvDiffNorm (nnlsPrune v x w) (nnlsPrune v x wtilde) =
          tvDiffNorm (discreteMeasure x u)
            (discreteMeasure x (lawsonHansonNNLS V (momentVec v x wtilde)).2) := by
        rw [tvDiffNorm_def, tvDiffNorm_def]
        conv_lhs =>
          rw [Measure.toSignedMeasure_congr (nnlsPrune_def v x w),
            Measure.toSignedMeasure_congr (nnlsPrune_def v x wtilde)]
      rw [htv_eq, tvDiffNorm_discreteMeasure_of_injective hA.nodes_injective
        (lawsonHansonNNLS_nonneg V η) (lawsonHansonNNLS_nonneg V (momentVec v x wtilde))]
      have hsum_comm : (∑ m : Fin M, |u m - (lawsonHansonNNLS V (momentVec v x wtilde)).2 m|) =
          ∑ m : Fin M, |(lawsonHansonNNLS V (momentVec v x wtilde)).2 m - u m| :=
        Finset.sum_congr rfl fun m _ ↦ abs_sub_comm _ _
      change ∑ m : Fin M, |u m - (lawsonHansonNNLS V (momentVec v x wtilde)).2 m| ≤ _
      rw [hsum_comm]
      have h1 := sum_abs_le_sqrt_mul_euclidean_norm
        ((lawsonHansonNNLS V (momentVec v x wtilde)).2 - u)
      have h2 : Real.sqrt M * ‖WithLp.toLp 2
            ((lawsonHansonNNLS V (momentVec v x wtilde)).2 - u)‖ ≤
          Real.sqrt M * L * (3 * tvNorm (discreteMeasure x w) *
            dTV (discreteMeasure x w) (discreteMeasure x wtilde)) := by
        calc Real.sqrt M * ‖WithLp.toLp 2
                ((lawsonHansonNNLS V (momentVec v x wtilde)).2 - u)‖
            ≤ Real.sqrt M * (L * ‖WithLp.toLp 2 (wtilde - w)‖) :=
              mul_le_mul_of_nonneg_left hlip' (Real.sqrt_nonneg _)
          _ = Real.sqrt M * L * ‖WithLp.toLp 2 (wtilde - w)‖ := by ring
          _ ≤ Real.sqrt M * L * (3 * tvNorm (discreteMeasure x w) *
                dTV (discreteMeasure x w) (discreteMeasure x wtilde)) :=
              mul_le_mul_of_nonneg_left hnorm_w (mul_nonneg (Real.sqrt_nonneg _) hL_nn)
      have hd_nn : 0 ≤ dTV (discreteMeasure x w) (discreteMeasure x wtilde) := dTV_nonneg _ _
      have h3 : Real.sqrt M * L * (3 * tvNorm (discreteMeasure x w) *
            dTV (discreteMeasure x w) (discreteMeasure x wtilde)) ≤
          (Real.sqrt M * L + 1) * (3 * tvNorm (discreteMeasure x w)) *
            dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
        nlinarith
      exact (h1.trans h2).trans h3
    have hden_pos : 0 < tvNorm (nnlsPrune v x w) + tvNorm (nnlsPrune v x wtilde) :=
      lt_of_lt_of_le hν_pos (le_add_of_nonneg_right (tvNorm_nonneg _))
    rw [dTV_eq_div hden_pos]
    calc tvDiffNorm (nnlsPrune v x w) (nnlsPrune v x wtilde) /
          (tvNorm (nnlsPrune v x w) + tvNorm (nnlsPrune v x wtilde))
        ≤ tvDiffNorm (nnlsPrune v x w) (nnlsPrune v x wtilde) / tvNorm (nnlsPrune v x w) :=
          div_le_div_of_nonneg_left (tvDiffNorm_nonneg _ _) hν_pos
            (le_add_of_nonneg_right (tvNorm_nonneg _))
      _ ≤ ((Real.sqrt M * L + 1) * (3 * tvNorm (discreteMeasure x w)) *
            dTV (discreteMeasure x w) (discreteMeasure x wtilde)) /
          tvNorm (nnlsPrune v x w) :=
          div_le_div_of_nonneg_right htv_u hν_pos.le
      _ = C * dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
          dsimp [C]; ring

/-- Measure-level total-variation stability of NNLS pruning: under `NNLSAssumptions`, there exist
constants $\delta_0 > 0$ and $C > 0$ such that every fixed-support perturbation
$\widetilde{\mu}_M \in P_{\mathrm{NNLS}}(\mu_M)$ with $d_{\mathrm{TV}}(\mu_M, \widetilde{\mu}_M)
< \delta_0$ satisfies
$d_{\mathrm{TV}}(\mathrm{NNLS}(\mu_M, V), \mathrm{NNLS}(\widetilde{\mu}_M, V)) \leq
C \, d_{\mathrm{TV}}(\mu_M, \widetilde{\mu}_M)$. -/
theorem nnls_tv_stability {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : NNLSAssumptions v x w) :
    ∃ δ₀ > 0, ∃ C > 0, ∀ (μtilde : Measure X) [IsFiniteMeasure μtilde],
      μtilde ∈ nnlsPerturbations (discreteMeasure x w) →
      dTV (discreteMeasure x w) μtilde < δ₀ →
      dTV (nnlsPrune v x w) (nnlsPrune v x (fun m ↦ μtilde.real {x m})) ≤
        C * dTV (discreteMeasure x w) μtilde := by
  obtain ⟨δ₀, hδ₀, C, hC, hstab⟩ := nnls_tv_stability_weights hA
  refine ⟨δ₀, hδ₀, C, hC, fun μtilde _ hmem hd_lt ↦ ?_⟩
  obtain ⟨hw_pos, hμ_eq⟩ := eq_discreteMeasure_of_mem_nnlsPerturbations
    hA.nodes_injective hA.weights_pos hmem
  have htv_eq : tvNorm μtilde = tvNorm (discreteMeasure x (fun m ↦ μtilde.real {x m})) := by
    rw [tvNorm_def, tvNorm_def]
    conv_lhs => rw [hμ_eq]
  have hdiff_eq : tvDiffNorm (discreteMeasure x w) μtilde =
      tvDiffNorm (discreteMeasure x w) (discreteMeasure x (fun m ↦ μtilde.real {x m})) := by
    rw [tvDiffNorm_def, tvDiffNorm_def]
    conv_lhs => rw [Measure.toSignedMeasure_congr hμ_eq]
  have hd_eq : dTV (discreteMeasure x w) μtilde =
      dTV (discreteMeasure x w) (discreteMeasure x (fun m ↦ μtilde.real {x m})) := by
    rw [dTV_def, dTV_def, htv_eq, hdiff_eq]
  rw [hd_eq] at hd_lt ⊢
  exact hstab (fun m ↦ μtilde.real {x m}) hw_pos hd_lt

end TotalVariationStability

section NonVacuityWitness

/-- Concrete $M = 3$, $N = 2$ non-vacuity witness for `NNLSAssumptions` using the linear
polynomial basis $\{1, t\}$ on nodes $\{0, 1, 2\}$ with strictly positive weights $(1, 1, 2)$. -/
theorem nnlsAssumptions_witness :
    NNLSAssumptions
      (![(fun _ : ℝ ↦ (1 : ℝ)), (fun t : ℝ ↦ t)] : Fin 2 → ℝ → ℝ)
      (![(0 : ℝ), 1, 2] : Fin 3 → ℝ)
      (![(1 : ℝ), 1, 2] : Fin 3 → ℝ) := by
  let v : Fin 2 → ℝ → ℝ := ![(fun _ ↦ 1), (fun t ↦ t)]
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let w : Fin 3 → ℝ := ![1, 1, 2]
  let V := vandermondeMatrix v x
  let η := momentVec v x w
  have hx_inj : Function.Injective x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [x] at hab)
  have hw_pos : ∀ m : Fin 3, 0 < w m := by
    intro m
    fin_cases m <;> norm_num [w]
  have hη0 : η 0 = 4 := by
    simp [η, momentVec_apply, Fin.sum_univ_three, v, x, w]
    norm_num
  have hη1 : η 1 = 5 := by
    simp [η, momentVec_apply, Fin.sum_univ_three, v, x, w]
    norm_num
  have hV_val : V 0 0 = 1 ∧ V 0 1 = 0 ∧ V 1 0 = 1 ∧ V 1 1 = 1 ∧ V 2 0 = 1 ∧ V 2 1 = 2 := by
    simp [V, vandermondeMatrix_apply, v, x]
  have hd0_val : ∀ i : Fin 3, nnlsDualVec V η (nnlsSubproblemVec V ∅ η) i =
      (![(4 : ℝ), 9, 14] : Fin 3 → ℝ) i := by
    intro i
    rw [nnlsSubproblemVec_empty, nnlsDualVec_apply]
    fin_cases i <;>
      simp [Fin.sum_univ_two, Matrix.mulVec_zero, hη0, hη1, hV_val] <;> norm_num
  let P1 : Finset (Fin 3) := {2}
  have hs1_0 : nnlsSubproblemVec V P1 η 0 = 0 := nnlsSubproblemVec_outside V P1 η (by decide)
  have hs1_1 : nnlsSubproblemVec V P1 η 1 = 0 := nnlsSubproblemVec_outside V P1 η (by decide)
  have hs1_2 : nnlsSubproblemVec V P1 η 2 = 14 / 5 := by
    have h0 := nnlsDualVec_nnlsSubproblemVec_eq_zero V P1 η (by decide : (2 : Fin 3) ∈ P1)
    rw [nnlsDualVec_apply] at h0
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_three, hs1_0, hs1_1, hη0, hη1, hV_val] at h0
    linarith
  have hpos1 : ∀ i ∈ P1, 0 < nnlsSubproblemVec V P1 η i := by
    intro i hi
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    rw [hi2, hs1_2]
    norm_num
  have hd1_val : ∀ i : Fin 3, nnlsDualVec V η (nnlsSubproblemVec V P1 η) i =
      (![(6 / 5 : ℝ), 3 / 5, 0] : Fin 3 → ℝ) i := by
    intro i
    rw [nnlsDualVec_apply]
    fin_cases i <;>
      simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_three, hs1_0, hs1_1, hs1_2, hη0, hη1, hV_val] <;> norm_num
  let P2 : Finset (Fin 3) := insert 0 P1
  have hP2_card : P2.card = 2 := by decide
  have hLI2 : LinearIndependent ℝ (fun p : P2 ↦ V p.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hsum : ∀ n : Fin 2, ∑ p : P2, c p * V p.1 n =
        c ⟨0, by decide⟩ * V 0 n + c ⟨2, by decide⟩ * V 2 n := fun n ↦ by
      have hfin : (Finset.univ : Finset P2) = {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hfin, Finset.sum_pair (by decide)]
    rw [hsum 0, hV_val.1, hV_val.2.2.2.2.1] at h0
    rw [hsum 1, hV_val.2.1, hV_val.2.2.2.2.2] at h1
    have hc2 : c ⟨2, by decide⟩ = 0 := by linarith
    have hc0 : c ⟨0, by decide⟩ = 0 := by linarith
    intro ⟨i, hi⟩
    fin_cases i
    · exact hc0
    · exfalso; exact absurd hi (by decide)
    · exact hc2
  have hs2_1 : nnlsSubproblemVec V P2 η 1 = 0 := nnlsSubproblemVec_outside V P2 η (by decide)
  have hmv2 := mulVec_nnlsSubproblemVec_eq_of_card_eq V P2 hLI2 hP2_card η
  have hs2_0_and_2 : nnlsSubproblemVec V P2 η 0 = 3 / 2 ∧ nnlsSubproblemVec V P2 η 2 = 5 / 2 := by
    have hm0 := congrFun hmv2 0
    have hm1 := congrFun hmv2 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
      hs2_1, hη0, hη1, hV_val] at hm0 hm1
    constructor <;> linarith
  have hpos2 : ∀ i ∈ P2, 0 < nnlsSubproblemVec V P2 η i := by
    intro i hi
    fin_cases i
    · change 0 < nnlsSubproblemVec V P2 η 0; rw [hs2_0_and_2.1]; norm_num
    · exfalso; exact absurd hi (by decide)
    · change 0 < nnlsSubproblemVec V P2 η 2; rw [hs2_0_and_2.2]; norm_num
  have hd2_le : ∀ i : Fin 3, nnlsDualVec V η (nnlsSubproblemVec V P2 η) i ≤ 0 := fun i ↦ by
    rw [nnlsDualVec_nnlsSubproblemVec_eq_zero_of_card_eq V P2 hLI2 hP2_card η]
    exact le_rfl
  refine ⟨hx_inj, hw_pos, ?_⟩
  refine NNLSOuterValid.step ∅ 2 (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) ?_ ?_ ?_ ?_
  · rw [hd0_val 2]; norm_num
  · intro j hj
    rw [hd0_val j, hd0_val 2]
    fin_cases j <;> simp at hj ⊢ <;> norm_num
  · exact NNLSInnerValid.done P1 _ hpos1
  · have hres1 : (nnlsInnerLoop V η (insert 2 ∅) (nnlsSubproblemVec V ∅ η)).1 = P1 := by
      change (nnlsInnerLoop V η P1 _).1 = P1
      rw [nnlsInnerLoop_eq_self_of_pos V η P1 _ hpos1]
    rw [hres1]
    refine NNLSOuterValid.step P1 0 hpos1 ?_ ?_ ?_ ?_
    · rw [hd1_val 0]; norm_num
    · intro j hj
      rw [hd1_val j, hd1_val 0]
      fin_cases j <;> simp at hj ⊢
      norm_num
    · exact NNLSInnerValid.done P2 _ hpos2
    · have hres2 : (nnlsInnerLoop V η (insert 0 P1) (nnlsSubproblemVec V P1 η)).1 = P2 := by
        change (nnlsInnerLoop V η P2 _).1 = P2
        rw [nnlsInnerLoop_eq_self_of_pos V η P2 _ hpos2]
      rw [hres2]
      exact NNLSOuterValid.done P2 hpos2 hd2_le hP2_card

end NonVacuityWitness

end Papers.arxiv_2510_14916
