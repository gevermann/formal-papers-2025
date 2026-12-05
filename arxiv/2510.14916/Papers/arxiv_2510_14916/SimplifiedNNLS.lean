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

public import Papers.arxiv_2510_14916.NNLSMeasureStability

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Simplified Lawson-Hanson NNLS Algorithm, KKT Optimality, and Permutation Invariance

Formalizes the v3 simplified Lawson-Hanson NNLS algorithm (`alg:nnls`), conditional KKT and
global optimality upon termination, the measure-level pruning operator `simplifiedNNLSPrune`,
v3 nondegeneracy assumptions (`assum:nnls`) with outer-trace invariants, and exact permutation
invariance from Supplementary Section 4 of `arXiv:2510.14916` (v3). Active-set stability and
Theorem `\label{thm:muM-perturbation-nnls}` live in `SimplifiedNNLSStability`.

## Main declarations

* `isNNLSKKT`, `isNNLSMinimizer`, `isNNLSMinimizer_of_isNNLSKKT`: KKT optimality and sufficiency.
* `simplifiedNNLSInnerLoop`, `simplifiedNNLSOuterStep`, `simplifiedNNLSStateAt`,
  `IsSimplifiedNNLSDone`, `SimplifiedNNLSTerminates`, `simplifiedNNLS`: simplified Lawson-Hanson
  algorithm (`w_{i_rem} ← 0`), with `simplifiedNNLS_kkt_of_terminates` and
  `simplifiedNNLS_minimizer_of_terminates`.
* `simplifiedNNLSPrune`, `simplifiedNNLSPrune_perm`: measure-level pruning operator and exact
  permutation invariance under node reindexing.
* `SimplifiedNNLSInnerValid`, `SimplifiedNNLSOuterValid`, `SimplifiedNNLSAssumptions`,
  `SimplifiedNNLSOuterStepOk`, `SimplifiedNNLSOuterValid.trace_props`: v3 assumptions
  (`assum:nnls`), outer-step invariants, termination, and exact support size $N$.

## Source correspondence

* `supp_content.tex` (`app:nnls_stability`, lines 61--103):
  `alg:nnls` (61--88), `assum:nnls` (93--103); active-set stability and Theorem
  `\label{thm:muM-perturbation-nnls}` (lines 105--170) live in `SimplifiedNNLSStability`.
* `contents.tex` (`sec:stability`, line 390): node-ordering
  invariance (`simplifiedNNLSPrune_perm`).
-/

public section

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

section KKTAndAlgorithm

/-- KKT conditions for
$\min_{\mathbf{w} \geq 0} \lVert \mathbf{V}^T \mathbf{w} - \boldsymbol{\eta} \rVert_2^2$. -/
def isNNLSKKT {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, nnlsDualVec V η w i ≤ 0) ∧
    (∀ i, 0 < w i → nnlsDualVec V η w i = 0)

/-- Definitional unfolding of `isNNLSKKT`. -/
theorem isNNLSKKT_def {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) :
    isNNLSKKT V η w ↔ (∀ i, 0 ≤ w i) ∧ (∀ i, nnlsDualVec V η w i ≤ 0) ∧
      (∀ i, 0 < w i → nnlsDualVec V η w i = 0) := by rfl

/-- Complementary slackness product form in `isNNLSKKT`: $w_i \, d_i = 0$ for all $i$. -/
theorem isNNLSKKT_iff_mul_eq_zero {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) :
    isNNLSKKT V η w ↔ (∀ i, 0 ≤ w i) ∧ (∀ i, nnlsDualVec V η w i ≤ 0) ∧
      (∀ i, w i * nnlsDualVec V η w i = 0) := by
  rw [isNNLSKKT_def]
  refine and_congr_right fun hw ↦ and_congr_right fun _ ↦ ⟨fun hcs i ↦ ?_, fun hm i hi ↦ ?_⟩
  · rcases (hw i).eq_or_lt with h0 | hp <;> [rw [← h0, zero_mul]; rw [hcs i hp, mul_zero]]
  · exact (mul_eq_zero.mp (hm i)).resolve_left hi.ne'

/-- Global NNLS minimizer predicate on $\mathbb{R}^M_+$. -/
def isNNLSMinimizer {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → nnlsObjective V η w ≤ nnlsObjective V η v

/-- Definitional unfolding of `isNNLSMinimizer`. -/
theorem isNNLSMinimizer_def {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (w : ι → ℝ) :
    isNNLSMinimizer V η w ↔ (∀ i, 0 ≤ w i) ∧
      ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → nnlsObjective V η w ≤ nnlsObjective V η v := by rfl

/-- Any KKT point `w` for `(V, η)` is a global nonnegative minimizer of `nnlsObjective V η`. -/
theorem isNNLSMinimizer_of_isNNLSKKT {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) {w : ι → ℝ} (hkkt : isNNLSKKT V η w) :
    isNNLSMinimizer V η w := by
  rw [isNNLSKKT_iff_mul_eq_zero] at hkkt; rcases hkkt with ⟨hw, hd, hcs⟩
  refine ⟨hw, fun v hv ↦ ?_⟩
  have hdot : (∑ n : Fin N, (Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n)) =
      ∑ i : ι, (v i - w i) * nnlsDualVec V η w i := by
    simp only [nnlsDualVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, Pi.sub_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  have hcross : ∑ n : Fin N, (Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n) ≤ 0 := by
    rw [hdot]; refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [sub_mul, hcs i, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hv i) (hd i)
  have hexp : nnlsObjective V η v = nnlsObjective V η w +
      (∑ n : Fin N, ((Vᵀ *ᵥ (v - w)) n) ^ 2) -
      2 * ∑ n : Fin N, (Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n) := by
    simp only [nnlsObjective_def]
    rw [show ∑ n : Fin N, ((Vᵀ *ᵥ v) n - η n) ^ 2 = ∑ n : Fin N, (((Vᵀ *ᵥ w) n - η n) ^ 2 +
        ((Vᵀ *ᵥ (v - w)) n) ^ 2 - 2 * ((Vᵀ *ᵥ (v - w)) n * (η n - (Vᵀ *ᵥ w) n))) from
      Finset.sum_congr rfl fun n _ ↦ by
        have hs := congrFun (Matrix.mulVec_sub Vᵀ v w) n; simp only [Pi.sub_apply] at hs
        rw [show (Vᵀ *ᵥ v) n - η n = ((Vᵀ *ᵥ w) n - η n) + (Vᵀ *ᵥ (v - w)) n by
          linarith only [hs]]; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hsq : 0 ≤ ∑ n : Fin N, ((Vᵀ *ᵥ (v - w)) n) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [hcross, hsq, hexp]

private noncomputable def sFinsetArgmax {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hS : S.Nonempty) : ι := (S.exists_max_image f hS).choose
private lemma sFinsetArgmax_eq_of_unique {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hS : S.Nonempty) {m₀ : ι} (hm₀ : m₀ ∈ S) (huniq : ∀ j ∈ S, j ≠ m₀ → f j < f m₀) :
    sFinsetArgmax S f hS = m₀ := by
  by_contra hne
  exact (huniq _ (S.exists_max_image f hS).choose_spec.1 hne).not_ge
    ((S.exists_max_image f hS).choose_spec.2 m₀ hm₀)

private noncomputable def sFinsetArgmin {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hS : S.Nonempty) : ι := (S.exists_min_image f hS).choose
private lemma sFinsetArgmin_eq_of_unique {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hS : S.Nonempty) {i₀ : ι} (hi₀ : i₀ ∈ S) (huniq : ∀ j ∈ S, j ≠ i₀ → f i₀ < f j) :
    sFinsetArgmin S f hS = i₀ := by
  by_contra hne
  exact (huniq _ (S.exists_min_image f hS).choose_spec.1 hne).not_ge
    ((S.exists_min_image f hS).choose_spec.2 i₀ hi₀)

/-- Inner downdate loop of Simplified Lawson-Hanson NNLS (`alg:nnls`, lines 6--13): removes
$i_{\mathrm{rem}} \in \arg\min_{Q} (-w_i / (s_i - w_i))$ and sets $w_{i_{\mathrm{rem}}} \gets 0$
without convex interpolation. -/
noncomputable def simplifiedNNLSInnerLoop {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) :
    Finset ι × (ι → ℝ) := by
  classical
  let s := nnlsSubproblemVec V P η; let Q := P.filter (fun i ↦ s i ≤ 0)
  exact if hQ : Q.Nonempty then
    let iRem := sFinsetArgmin Q (nnlsStepRatio w s) hQ
    simplifiedNNLSInnerLoop V η (P.erase iRem) (fun i ↦ if i = iRem then 0 else w i)
  else (P, s)
termination_by P.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem
    (Finset.mem_of_mem_filter _ (Q.exists_min_image _ hQ).choose_spec.1)

/-- Specification of `simplifiedNNLSInnerLoop`: returns `P' ⊆ P` with
`w' = nnlsSubproblemVec V P' η` strictly positive on `P'`. -/
theorem simplifiedNNLSInnerLoop_spec {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) :
    (simplifiedNNLSInnerLoop V η P w).1 ⊆ P ∧
      (simplifiedNNLSInnerLoop V η P w).2 =
        nnlsSubproblemVec V (simplifiedNNLSInnerLoop V η P w).1 η ∧
      ∀ i ∈ (simplifiedNNLSInnerLoop V η P w).1, 0 < (simplifiedNNLSInnerLoop V η P w).2 i := by
  classical
  suffices ∀ k : ℕ, ∀ P w, P.card = k → (simplifiedNNLSInnerLoop V η P w).1 ⊆ P ∧
      (simplifiedNNLSInnerLoop V η P w).2 =
        nnlsSubproblemVec V (simplifiedNNLSInnerLoop V η P w).1 η ∧
      ∀ i ∈ (simplifiedNNLSInnerLoop V η P w).1, 0 < (simplifiedNNLSInnerLoop V η P w).2 i from
    this P.card P w rfl
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P w hk; rw [simplifiedNNLSInnerLoop]; dsimp only; split_ifs with hQ
    · let iRem := sFinsetArgmin (P.filter fun i ↦ nnlsSubproblemVec V P η i ≤ 0)
        (nnlsStepRatio w (nnlsSubproblemVec V P η)) hQ
      have hiP : iRem ∈ P :=
        (Finset.mem_filter.mp ((P.filter _).exists_min_image _ hQ).choose_spec.1).1
      obtain ⟨hsub, heq, hpos⟩ := ih _ (hk ▸ Finset.card_erase_lt_of_mem hiP) (P.erase iRem) _ rfl
      exact ⟨hsub.trans (Finset.erase_subset iRem P), heq, hpos⟩
    · exact ⟨Finset.Subset.refl P, rfl, fun i hi ↦ by
        by_contra hle; push Not at hle; exact hQ ⟨i, Finset.mem_filter.mpr ⟨hi, hle⟩⟩⟩

/-- Termination equation for `simplifiedNNLSInnerLoop` when `s > 0` on `P`. -/
theorem simplifiedNNLSInnerLoop_eq_self_of_pos {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) :
    simplifiedNNLSInnerLoop V η P w = (P, nnlsSubproblemVec V P η) := by
  classical
  rw [simplifiedNNLSInnerLoop]
  have hQ : ¬ (P.filter (fun i ↦ nnlsSubproblemVec V P η i ≤ 0)).Nonempty := fun ⟨i, hi⟩ ↦
    (hpos i (Finset.mem_filter.mp hi).1).not_ge (Finset.mem_filter.mp hi).2
  simp [hQ]

/-- One-step unfolding of `simplifiedNNLSInnerLoop` when `iRem` uniquely minimizes
`nnlsStepRatio`. -/
theorem simplifiedNNLSInnerLoop_eq_step_of_unique {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) {iRem : ι}
    (hiRemP : iRem ∈ P) (hiRem_le : nnlsSubproblemVec V P η iRem ≤ 0)
    (huniq : ∀ j ∈ P, nnlsSubproblemVec V P η j ≤ 0 → j ≠ iRem →
      nnlsStepRatio w (nnlsSubproblemVec V P η) iRem <
        nnlsStepRatio w (nnlsSubproblemVec V P η) j) :
    simplifiedNNLSInnerLoop V η P w =
      simplifiedNNLSInnerLoop V η (P.erase iRem) (fun i ↦ if i = iRem then 0 else w i) := by
  classical
  let s := nnlsSubproblemVec V P η; rw [simplifiedNNLSInnerLoop]; dsimp only; split_ifs with hQ'
  · rw [sFinsetArgmin_eq_of_unique _ (nnlsStepRatio w s) hQ'
      (Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩) fun j hj hne ↦
      huniq j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2 hne]
    congr 1
    · exact congrArg (fun d ↦ @Finset.erase ι d P iRem) (Subsingleton.elim _ _)
    · funext i; exact congrArg (fun d ↦ @ite ℝ (i = iRem) d 0 (w i)) (Subsingleton.elim _ _)
  · exact False.elim (hQ' ⟨iRem, Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩⟩)

/-- Termination predicate for the outer `while max(d) > 0` condition of `alg:nnls`. -/
def IsSimplifiedNNLSDone {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) : Prop :=
  ∀ i : ι, nnlsDualVec V η (nnlsSubproblemVec V P η) i ≤ 0

@[simp, grind =] theorem isSimplifiedNNLSDone_iff {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) :
    IsSimplifiedNNLSDone V η P ↔ ∀ i : ι, nnlsDualVec V η (nnlsSubproblemVec V P η) i ≤ 0 := by
  rfl

/-- `IsSimplifiedNNLSDone V η P` holds iff `d ≤ 0` on $[M] \setminus P$. -/
theorem isSimplifiedNNLSDone_iff_compl {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) :
    IsSimplifiedNNLSDone V η P ↔ ∀ i ∉ P, nnlsDualVec V η (nnlsSubproblemVec V P η) i ≤ 0 := by
  rw [isSimplifiedNNLSDone_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩; classical
  by_cases hi : i ∈ P <;> [rw [nnlsDualVec_nnlsSubproblemVec_eq_zero V P η hi]; exact h i hi]

private noncomputable def sArgmaxUniv {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty) : ι :=
  sFinsetArgmax Finset.univ d ⟨hD.choose, Finset.mem_univ _⟩

private lemma sArgmaxUniv_eq_of_unique {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty) {m : ι}
    (huniq : ∀ j : ι, j ≠ m → d j < d m) : sArgmaxUniv d hD = m :=
  sFinsetArgmax_eq_of_unique Finset.univ d _ (Finset.mem_univ m) fun j _ ↦ huniq j

/-- Single outer-loop transition of Simplified Lawson-Hanson NNLS (`alg:nnls`, lines 3--14). -/
noncomputable def simplifiedNNLSOuterStep {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) : Finset ι := by
  classical
  let w := nnlsSubproblemVec V P η; let d := nnlsDualVec V η w
  exact if hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty then
    (simplifiedNNLSInnerLoop V η (insert (sArgmaxUniv d hD) P) w).1
  else P

/-- Outer step fixes `P` when `IsSimplifiedNNLSDone V η P` holds. -/
theorem simplifiedNNLSOuterStep_eq_self_of_done {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι)
    (hd : IsSimplifiedNNLSDone V η P) : simplifiedNNLSOuterStep V η P = P := by
  classical
  have hD : ¬ (Finset.univ.filter
      (fun i : ι ↦ 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) i)).Nonempty := fun ⟨i, hi⟩ ↦
    (hd i).not_gt (Finset.mem_filter.mp hi).2
  rw [simplifiedNNLSOuterStep]; simp only [hD, ↓reduceDIte]

/-- One-step unfolding of `simplifiedNNLSOuterStep` at a unique positive dual maximizer `m`. -/
theorem simplifiedNNLSOuterStep_eq_of_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) {m : ι}
    (hm_pos : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m)
    (huniq : ∀ j : ι, j ≠ m → nnlsDualVec V η (nnlsSubproblemVec V P η) j <
      nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    simplifiedNNLSOuterStep V η P =
      (simplifiedNNLSInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)).1 := by
  classical
  rw [simplifiedNNLSOuterStep]; split_ifs with hD'
  · rw [sArgmaxUniv_eq_of_unique _ hD' huniq]
    congr 2; exact congrArg (fun d ↦ @insert ι (Finset ι) (@Finset.instInsert ι d) m P)
      (Subsingleton.elim _ _)
  · exact False.elim (hD' ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_pos⟩⟩)

/-- Active set visited by Simplified Lawson-Hanson NNLS after `k` outer iterations from `∅`. -/
noncomputable def simplifiedNNLSStateAt {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : ℕ → Finset ι
  | 0 => ∅ | k + 1 => simplifiedNNLSOuterStep V η (simplifiedNNLSStateAt V η k)

@[simp] theorem simplifiedNNLSStateAt_zero {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : simplifiedNNLSStateAt V η 0 = ∅ := by
  rw [simplifiedNNLSStateAt]

@[simp] theorem simplifiedNNLSStateAt_succ {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (k : ℕ) :
    simplifiedNNLSStateAt V η (k + 1) =
      simplifiedNNLSOuterStep V η (simplifiedNNLSStateAt V η k) := by rw [simplifiedNNLSStateAt]

/-- Termination predicate at outer step `k`. -/
def SimplifiedNNLSTerminatesAt {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (k : ℕ) : Prop :=
  IsSimplifiedNNLSDone V η (simplifiedNNLSStateAt V η k)

@[simp, grind =] theorem simplifiedNNLSTerminatesAt_iff {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (k : ℕ) :
    SimplifiedNNLSTerminatesAt V η k ↔ IsSimplifiedNNLSDone V η (simplifiedNNLSStateAt V η k) := by
  rfl

/-- Termination predicate for Simplified Lawson-Hanson NNLS on `(V, η)`. -/
def SimplifiedNNLSTerminates {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : Prop := ∃ k : ℕ, SimplifiedNNLSTerminatesAt V η k

theorem simplifiedNNLSTerminates_iff {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) :
    SimplifiedNNLSTerminates V η ↔ ∃ k : ℕ, SimplifiedNNLSTerminatesAt V η k := by rfl

/-- First outer iteration index at which `simplifiedNNLS` terminates (`0` if non-terminating). -/
noncomputable def simplifiedNNLSSteps {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : ℕ := by
  classical
  exact if h : SimplifiedNNLSTerminates V η then
    Nat.find ((simplifiedNNLSTerminates_iff V η).mp h) else 0

/-- Output `(P, w)` of Simplified Lawson-Hanson NNLS (`alg:nnls`) when `SimplifiedNNLSTerminates`
holds (`(∅, 0)` otherwise). -/
noncomputable def simplifiedNNLS {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : Finset ι × (ι → ℝ) := by
  classical
  exact if _ : SimplifiedNNLSTerminates V η then
    let P := simplifiedNNLSStateAt V η (simplifiedNNLSSteps V η); (P, nnlsSubproblemVec V P η)
  else (∅, 0)

/-- At `simplifiedNNLSSteps V η`, `SimplifiedNNLSTerminatesAt` holds minimally. -/
theorem simplifiedNNLSSteps_spec {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (hTerm : SimplifiedNNLSTerminates V η) :
    SimplifiedNNLSTerminatesAt V η (simplifiedNNLSSteps V η) ∧
      ∀ j < simplifiedNNLSSteps V η, ¬ SimplifiedNNLSTerminatesAt V η j := by
  classical
  rw [show simplifiedNNLSSteps V η = Nat.find ((simplifiedNNLSTerminates_iff V η).mp hTerm) by
    rw [simplifiedNNLSSteps]; simp only [hTerm, ↓reduceDIte]]
  exact ⟨Nat.find_spec _, fun j hj ↦ Nat.find_min _ hj⟩

/-- Characterization of `simplifiedNNLSSteps V η` by the unique earliest stopping step. -/
theorem simplifiedNNLSSteps_eq_of_first {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) {k : ℕ} (hk : SimplifiedNNLSTerminatesAt V η k)
    (hfirst : ∀ j < k, ¬ SimplifiedNNLSTerminatesAt V η j) : simplifiedNNLSSteps V η = k := by
  obtain ⟨hdone, hmin⟩ := simplifiedNNLSSteps_spec V η ⟨k, hk⟩
  exact le_antisymm (not_lt.mp fun h ↦ hmin k h hk) (not_lt.mp fun h ↦ hfirst _ h hdone)

/-- At every outer iteration `k`, all active-set weights are strictly positive. -/
theorem simplifiedNNLSStateAt_pos {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (k : ℕ) :
    ∀ i ∈ simplifiedNNLSStateAt V η k,
      0 < nnlsSubproblemVec V (simplifiedNNLSStateAt V η k) η i := by
  classical
  induction k with
  | zero => intro i hi; exact False.elim (Finset.notMem_empty i hi)
  | succ k ih =>
    let d := nnlsDualVec V η (nnlsSubproblemVec V (simplifiedNNLSStateAt V η k) η)
    rw [simplifiedNNLSStateAt_succ, simplifiedNNLSOuterStep]; split_ifs with hD
    · have hspec := simplifiedNNLSInnerLoop_spec V η
        (insert (sArgmaxUniv d hD) (simplifiedNNLSStateAt V η k))
        (nnlsSubproblemVec V (simplifiedNNLSStateAt V η k) η)
      exact fun i hi ↦ hspec.2.1 ▸ hspec.2.2 i hi
    · exact ih

/-- At every outer iteration `k`, active rows `{V p | p ∈ simplifiedNNLSStateAt V η k}` are
linearly independent. -/
theorem simplifiedNNLSStateAt_linearIndependent {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (k : ℕ) :
    LinearIndependent ℝ (fun p : simplifiedNNLSStateAt V η k ↦ V p.1) := by
  classical
  induction k with
  | zero =>
    exact Fintype.linearIndependent_iff.mpr fun _ _ p ↦ False.elim (Finset.notMem_empty p.1 p.2)
  | succ k ih =>
    let d := nnlsDualVec V η (nnlsSubproblemVec V (simplifiedNNLSStateAt V η k) η)
    by_cases hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty
    · let m := sArgmaxUniv d hD
      let res := simplifiedNNLSInnerLoop V η (insert m (simplifiedNNLSStateAt V η k))
        (nnlsSubproblemVec V (simplifiedNNLSStateAt V η k) η)
      have hstep : simplifiedNNLSStateAt V η (k + 1) = res.1 := by
        rw [simplifiedNNLSStateAt_succ, simplifiedNNLSOuterStep]; simp only [d, hD, ↓reduceDIte, m,
          res]
      have hm_pos : 0 < d m := lt_of_lt_of_le (Finset.mem_filter.mp hD.choose_spec).2
        ((Finset.univ.exists_max_image d ⟨hD.choose, Finset.mem_univ _⟩).choose_spec.2
          hD.choose (Finset.mem_univ _))
      have hspec := simplifiedNNLSInnerLoop_spec V η (insert m (simplifiedNNLSStateAt V η k))
        (nnlsSubproblemVec V (simplifiedNNLSStateAt V η k) η)
      rw [hstep]
      exact (linearIndependent_insert_of_nnlsDualVec_pos V _ η ih hm_pos).comp
        (fun p : res.1 ↦ ⟨p.1, hspec.1 p.2⟩) fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
    · have hstep : simplifiedNNLSStateAt V η (k + 1) = simplifiedNNLSStateAt V η k := by
        rw [simplifiedNNLSStateAt_succ, simplifiedNNLSOuterStep]; split_ifs with hD'
        · exact False.elim (hD ⟨hD'.choose,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hD'.choose_spec).2⟩⟩)
        · rfl
      exact hstep.symm ▸ ih

/-- Characterization of `simplifiedNNLS V η` whenever `SimplifiedNNLSTerminates V η` holds. -/
theorem simplifiedNNLS_eq_of_terminates {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (hTerm : SimplifiedNNLSTerminates V η) :
    simplifiedNNLS V η = (simplifiedNNLSStateAt V η (simplifiedNNLSSteps V η),
      nnlsSubproblemVec V (simplifiedNNLSStateAt V η (simplifiedNNLSSteps V η)) η) := by
  classical
  rw [simplifiedNNLS]; simp only [hTerm, ↓reduceDIte]

/-- Whenever `simplifiedNNLS` terminates, weights equal `nnlsSubproblemVec` on its active set. -/
theorem simplifiedNNLS_snd_eq_of_terminates {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (hTerm : SimplifiedNNLSTerminates V η) :
    (simplifiedNNLS V η).2 = nnlsSubproblemVec V (simplifiedNNLS V η).1 η := by
  rw [simplifiedNNLS_eq_of_terminates V η hTerm]

/-- Whenever `simplifiedNNLS` terminates, every active index has strictly positive weight. -/
theorem simplifiedNNLS_pos_on_active_of_terminates {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (hTerm : SimplifiedNNLSTerminates V η)
    {i : ι} (hi : i ∈ (simplifiedNNLS V η).1) : 0 < (simplifiedNNLS V η).2 i := by
  rw [simplifiedNNLS_eq_of_terminates V η hTerm] at hi ⊢
  exact simplifiedNNLSStateAt_pos V η (simplifiedNNLSSteps V η) i hi

/-- Conditional KKT optimality (`supp_content.tex:63`): whenever Simplified Lawson-Hanson
terminates, its output satisfies `isNNLSKKT V η`. -/
theorem simplifiedNNLS_kkt_of_terminates {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (hTerm : SimplifiedNNLSTerminates V η) :
    isNNLSKKT V η (simplifiedNNLS V η).2 := by
  classical
  rw [simplifiedNNLS_eq_of_terminates V η hTerm]
  set P₀ := simplifiedNNLSStateAt V η (simplifiedNNLSSteps V η); dsimp only
  refine ⟨fun i ↦ ?_, fun i ↦ (simplifiedNNLSSteps_spec V η hTerm).1 i, fun i hi ↦ ?_⟩
  · by_cases hi : i ∈ P₀
    · exact (simplifiedNNLSStateAt_pos V η _ i hi).le
    · rw [nnlsSubproblemVec_outside V P₀ η hi]
  · refine nnlsDualVec_nnlsSubproblemVec_eq_zero V P₀ η ?_
    by_contra hnot; rw [nnlsSubproblemVec_outside V P₀ η hnot] at hi; exact lt_irrefl 0 hi

/-- Conditional global optimality (`supp_content.tex:63`): whenever Simplified Lawson-Hanson
terminates, its output minimizes `nnlsObjective V η` over all nonnegative weight vectors. -/
theorem simplifiedNNLS_minimizer_of_terminates {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (hTerm : SimplifiedNNLSTerminates V η) :
    isNNLSMinimizer V η (simplifiedNNLS V η).2 :=
  isNNLSMinimizer_of_isNNLSKKT V η (simplifiedNNLS_kkt_of_terminates V η hTerm)

/-- Whenever `simplifiedNNLS` terminates, `|(simplifiedNNLS V η).1| ≤ N`. -/
theorem simplifiedNNLS_card_le_of_terminates {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (hTerm : SimplifiedNNLSTerminates V η) :
    (simplifiedNNLS V η).1.card ≤ N := by
  rw [simplifiedNNLS_eq_of_terminates V η hTerm]
  have hli := simplifiedNNLSStateAt_linearIndependent V η (simplifiedNNLSSteps V η)
  simpa [Fintype.card_coe, Module.finrank_fin_fun] using hli.fintype_card_le_finrank

end KKTAndAlgorithm

section MeasureOperatorAndAssumptions

/-- Measure-level Simplified Lawson-Hanson NNLS pruning operator $\sum_m u_m \delta_{x_m}$. -/
noncomputable def simplifiedNNLSPrune {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) : Measure X :=
  discreteMeasure x (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).2

/-- Definitional unfolding of `simplifiedNNLSPrune`. -/
theorem simplifiedNNLSPrune_def {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    simplifiedNNLSPrune v x w =
      discreteMeasure x (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).2 := by
  rfl

instance isFiniteMeasure_simplifiedNNLSPrune {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    IsFiniteMeasure (simplifiedNNLSPrune v x w) := by
  rw [simplifiedNNLSPrune_def]; infer_instance

/-- Every measure produced by `simplifiedNNLSPrune` is finitely supported. -/
theorem isFinitelySupportedMeasure_simplifiedNNLSPrune {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) :
    IsFinitelySupportedMeasure (simplifiedNNLSPrune v x w) := by
  rw [simplifiedNNLSPrune_def]
  by_cases hTerm : SimplifiedNNLSTerminates (vandermondeMatrix v x) (momentVec v x w)
  · exact isFinitelySupportedMeasure_discreteMeasure x fun m ↦
      (simplifiedNNLS_kkt_of_terminates _ _ hTerm).1 m
  · have hzero : (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).2 = 0 := by
      classical
      rw [simplifiedNNLS]; simp only [hTerm, ↓reduceDIte]
    rw [hzero]; exact isFinitelySupportedMeasure_discreteMeasure x fun _ ↦ le_rfl

/-- Inductive validity of `simplifiedNNLSInnerLoop` (`assum:nnls`, bullets 2 and 3). -/
inductive SimplifiedNNLSInnerValid {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : Finset ι → (ι → ℝ) → Prop
  | done (P : Finset ι) (w : ι → ℝ) (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) :
      SimplifiedNNLSInnerValid V η P w
  | step (P : Finset ι) (w : ι → ℝ) (iRem : ι)
      (hnz : ∀ i ∈ P, nnlsSubproblemVec V P η i ≠ 0) (hiRemP : iRem ∈ P)
      (hiRem_le : nnlsSubproblemVec V P η iRem ≤ 0)
      (huniq : ∀ j ∈ P, nnlsSubproblemVec V P η j ≤ 0 → j ≠ iRem →
        nnlsStepRatio w (nnlsSubproblemVec V P η) iRem <
          nnlsStepRatio w (nnlsSubproblemVec V P η) j)
      (hnext : SimplifiedNNLSInnerValid V η (P.erase iRem) (fun i ↦ if i = iRem then 0 else w i)) :
      SimplifiedNNLSInnerValid V η P w

/-- Inductive validity of `simplifiedNNLS` outer iterations (`assum:nnls`, bullets 2--4). -/
inductive SimplifiedNNLSOuterValid {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) : Finset ι → Prop
  | done (P : Finset ι) (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i)
      (hd : ∀ i : ι, nnlsDualVec V η (nnlsSubproblemVec V P η) i ≤ 0) (hcard : P.card = N) :
      SimplifiedNNLSOuterValid V η P
  | step (P : Finset ι) (m : ι) (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i)
      (hm_pos : 0 < nnlsDualVec V η (nnlsSubproblemVec V P η) m)
      (huniq : ∀ j : ι, j ≠ m →
        nnlsDualVec V η (nnlsSubproblemVec V P η) j <
          nnlsDualVec V η (nnlsSubproblemVec V P η) m)
      (hinner : SimplifiedNNLSInnerValid V η (insert m P) (nnlsSubproblemVec V P η))
      (hnext : SimplifiedNNLSOuterValid V η
        (simplifiedNNLSInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)).1) :
      SimplifiedNNLSOuterValid V η P

/-- Assumptions for Simplified Lawson-Hanson NNLS stability (`assum:nnls`,
`supp_content.tex:95-103`). -/
structure SimplifiedNNLSAssumptions {X : Type*} {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) : Prop where
  nodes_injective : Function.Injective x
  weights_pos : ∀ m : Fin M, 0 < w m
  outer_valid : SimplifiedNNLSOuterValid (vandermondeMatrix v x) (momentVec v x w) ∅

/-- Single outer-step nondegeneracy and inner-validity invariant along a
`SimplifiedNNLSOuterValid` trace: unique positive dual maximizer `mt`, strictly positive
active weights on `Pt`, and `SimplifiedNNLSInnerValid` after inserting `mt`. -/
def SimplifiedNNLSOuterStepOk {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (Pt : Finset ι) : Prop :=
  ∃ mt, 0 < nnlsDualVec V η (nnlsSubproblemVec V Pt η) mt ∧
    (∀ j, j ≠ mt → nnlsDualVec V η (nnlsSubproblemVec V Pt η) j <
      nnlsDualVec V η (nnlsSubproblemVec V Pt η) mt) ∧
    (∀ j ∈ Pt, 0 < nnlsSubproblemVec V Pt η j) ∧
    SimplifiedNNLSInnerValid V η (insert mt Pt) (nnlsSubproblemVec V Pt η)

/-- Definitional unfolding of `SimplifiedNNLSOuterStepOk`. -/
theorem simplifiedNNLSOuterStepOk_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (Pt : Finset ι) :
    SimplifiedNNLSOuterStepOk V η Pt ↔
      ∃ mt, 0 < nnlsDualVec V η (nnlsSubproblemVec V Pt η) mt ∧
        (∀ j, j ≠ mt → nnlsDualVec V η (nnlsSubproblemVec V Pt η) j <
          nnlsDualVec V η (nnlsSubproblemVec V Pt η) mt) ∧
        (∀ j ∈ Pt, 0 < nnlsSubproblemVec V Pt η j) ∧
        SimplifiedNNLSInnerValid V η (insert mt Pt) (nnlsSubproblemVec V Pt η) := by
  rfl

private lemma sOuterValid_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} {P : Finset ι}
    (hV : SimplifiedNNLSOuterValid V η P) :
    ∀ k : ℕ, simplifiedNNLSStateAt V η k = P →
      (∀ j < k, ¬ SimplifiedNNLSTerminatesAt V η j) →
      (∀ t < k, SimplifiedNNLSOuterStepOk V η (simplifiedNNLSStateAt V η t)) →
      let K := simplifiedNNLSSteps V η; let P₀ := simplifiedNNLSStateAt V η K
      SimplifiedNNLSTerminates V η ∧ k ≤ K ∧ (∀ i ∈ P₀, 0 < nnlsSubproblemVec V P₀ η i) ∧
      (∀ i, nnlsDualVec V η (nnlsSubproblemVec V P₀ η) i ≤ 0) ∧ P₀.card = N ∧
      ∀ t < K, SimplifiedNNLSOuterStepOk V η (simplifiedNNLSStateAt V η t) := by
  induction hV with
  | done P hpos hd hcard =>
    intro k hk hnot hprev
    have hdone : SimplifiedNNLSTerminatesAt V η k := by
      rw [simplifiedNNLSTerminatesAt_iff, hk]; exact hd
    have hK := simplifiedNNLSSteps_eq_of_first V η hdone hnot
    exact ⟨⟨k, hdone⟩, hK.ge, hK ▸ hk ▸ hpos, hK ▸ hk ▸ hd, hK ▸ hk ▸ hcard, hK ▸ hprev⟩
  | step P m hpos hm_pos huniq hinner _ ih =>
    intro k hk hnot hprev
    have hnotk : ¬ SimplifiedNNLSTerminatesAt V η k := fun hd ↦ by
      rw [simplifiedNNLSTerminatesAt_iff, hk, isSimplifiedNNLSDone_iff] at hd
      exact hm_pos.not_ge (hd m)
    have hk1 : simplifiedNNLSStateAt V η (k + 1) =
        (simplifiedNNLSInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)).1 := by
      rw [simplifiedNNLSStateAt_succ, hk, simplifiedNNLSOuterStep_eq_of_unique V η P hm_pos huniq]
    obtain ⟨hT, hle, h1, h2, h3, h4⟩ := ih (k + 1) hk1
      (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hnot j) (· ▸ hnotk))
      (fun t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (hprev t)
        (· ▸ hk ▸ ⟨m, hm_pos, huniq, hpos, hinner⟩))
    exact ⟨hT, Nat.le_of_succ_le hle, h1, h2, h3, h4⟩

/-- Outer-trace termination, terminal positivity/duality, exact cardinality `N`, and
per-iteration `SimplifiedNNLSOuterStepOk` invariants from an empty initial active set. -/
theorem SimplifiedNNLSOuterValid.trace_props {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} (hV : SimplifiedNNLSOuterValid V η ∅) :
    let K := simplifiedNNLSSteps V η; let P₀ := simplifiedNNLSStateAt V η K
    SimplifiedNNLSTerminates V η ∧ (∀ i ∈ P₀, 0 < nnlsSubproblemVec V P₀ η i) ∧
      (∀ i, nnlsDualVec V η (nnlsSubproblemVec V P₀ η) i ≤ 0) ∧ P₀.card = N ∧
      ∀ t < K, SimplifiedNNLSOuterStepOk V η (simplifiedNNLSStateAt V η t) :=
  let h := sOuterValid_trace hV 0 rfl (fun _ ↦ (Nat.not_lt_zero _ · |>.elim))
    (fun _ ↦ (Nat.not_lt_zero _ · |>.elim))
  ⟨h.1, h.2.2⟩

/-- Any valid outer trace starting from `∅` guarantees termination of `simplifiedNNLS`. -/
theorem SimplifiedNNLSOuterValid.terminates {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} (hV : SimplifiedNNLSOuterValid V η ∅) :
    SimplifiedNNLSTerminates V η := (SimplifiedNNLSOuterValid.trace_props hV).1

/-- Under `SimplifiedNNLSAssumptions`, `simplifiedNNLS` terminates. -/
theorem SimplifiedNNLSAssumptions.terminates {X : Type*} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) :
    SimplifiedNNLSTerminates (vandermondeMatrix v x) (momentVec v x w) :=
  hA.outer_valid.terminates

/-- Under `SimplifiedNNLSAssumptions`, the returned active set has cardinality `N`. -/
theorem SimplifiedNNLSAssumptions.output_card_eq {X : Type*} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) :
    (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).1.card = N := by
  rw [simplifiedNNLS_eq_of_terminates _ _ hA.terminates]
  exact (SimplifiedNNLSOuterValid.trace_props hA.outer_valid).2.2.2.1

/-- Under `SimplifiedNNLSAssumptions`, the returned weight vector has `N` nonzero entries
(`assum:nnls`, bullet 4). -/
theorem SimplifiedNNLSAssumptions.output_nonzero_card_eq {X : Type*} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) :
    (Finset.univ.filter (fun m : Fin M ↦
      (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).2 m ≠ 0)).card = N := by
  classical
  set V := vandermondeMatrix v x; set η := momentVec v x w; have hTerm := hA.terminates
  have heq : Finset.univ.filter (fun m : Fin M ↦ (simplifiedNNLS V η).2 m ≠ 0) =
      (simplifiedNNLS V η).1 := by
    ext m; rw [Finset.mem_filter]
    refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun hm ↦ ⟨Finset.mem_univ m,
      (simplifiedNNLS_pos_on_active_of_terminates V η hTerm hm).ne'⟩⟩
    by_contra hnot
    rw [simplifiedNNLS_snd_eq_of_terminates V η hTerm, nnlsSubproblemVec_outside V _ η hnot] at hm
    exact hm rfl
  rw [heq]; exact hA.output_card_eq

/-- Under `SimplifiedNNLSAssumptions`, active rows at termination are linearly independent. -/
theorem SimplifiedNNLSAssumptions.active_linearIndependent {X : Type*} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) :
    LinearIndependent ℝ (fun p : (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).1 ↦
      vandermondeMatrix v x p.1) := by
  rw [simplifiedNNLS_eq_of_terminates _ _ hA.terminates]
  exact simplifiedNNLSStateAt_linearIndependent _ _ _

end MeasureOperatorAndAssumptions

section PermutationInvariance

private lemma sMem_map_perm {ι : Type*} (P : Finset ι) (σ : Equiv.Perm ι) (i : ι) :
    i ∈ P.map σ.symm.toEmbedding ↔ σ i ∈ P :=
  ⟨fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨j, hj, hji⟩
    exact (show j = σ i by simpa [Equiv.symm_apply_eq] using hji) ▸ hj,
   fun h ↦ Finset.mem_map.mpr ⟨σ i, h, σ.symm_apply_apply i⟩⟩

private def sPermEquiv {α β : Type*} (e : α ≃ β) :
    EuclideanSpace ℝ α ≃ₗ[ℝ] EuclideanSpace ℝ β where
  toFun x := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  invFun y := WithLp.toLp 2 (y.ofLp ∘ e)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp

private lemma moorePenroseInverse_comp_perm' {α β : Type*} [Fintype α] [Fintype β]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : α ≃ β) (A : EuclideanSpace ℝ β →ₗ[ℝ] F) :
    (A ∘ₗ (sPermEquiv e).toLinearMap).moorePenroseInverse =
      (sPermEquiv e).symm.toLinearMap ∘ₗ A.moorePenroseInverse := by
  let U := sPermEquiv e; have hMP := A.isMoorePenroseInverse_moorePenroseInverse
  have hU_inner : ∀ x y, inner ℝ (U x) y = inner ℝ x (U.symm y) := fun x y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ j : β, y.ofLp j * x.ofLp (e.symm j)) = ∑ i : α, y.ofLp (e i) * x.ofLp i
    rw [← Equiv.sum_comp e fun j ↦ y.ofLp j * x.ofLp (e.symm j)]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [U, sPermEquiv]; simp
  symm; rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨by ext x; simp [LinearMap.comp_apply, hMP.apply_apply_apply],
    by ext y; simp [LinearMap.comp_apply, hMP.apply_apply_apply'], fun y₁ y₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hcomp : (A ∘ₗ U.toLinearMap) ∘ₗ (U.symm.toLinearMap ∘ₗ A.moorePenroseInverse) =
        A ∘ₗ A.moorePenroseInverse := by ext z; simp [LinearMap.comp_apply]
    exact hcomp ▸ hMP.isSymmetric_comp y₁ y₂
  · have hsym := hMP.isSymmetric_comp' (U x₁) (U x₂)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsym ⊢
    calc inner ℝ (U.symm (A.moorePenroseInverse (A (U x₁)))) x₂
        = inner ℝ x₂ (U.symm (A.moorePenroseInverse (A (U x₁)))) := real_inner_comm _ _
      _ = inner ℝ (U x₂) (A.moorePenroseInverse (A (U x₁))) := (hU_inner _ _).symm
      _ = inner ℝ (A.moorePenroseInverse (A (U x₁))) (U x₂) := real_inner_comm _ _
      _ = inner ℝ (U x₁) (A.moorePenroseInverse (A (U x₂))) := hsym
      _ = inner ℝ x₁ (U.symm (A.moorePenroseInverse (A (U x₂)))) := hU_inner _ _

private lemma sNnlsSubproblemVec_perm {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (P : Finset ι) (η : Fin N → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η i =
      nnlsSubproblemVec V P η (σ i) := by
  classical
  by_cases hi : i ∈ P.map σ.symm.toEmbedding
  · have hσi : σ i ∈ P := (sMem_map_perm P σ i).mp hi
    rw [nnlsSubproblemVec_mem_eq _ _ _ hi, nnlsSubproblemVec_mem_eq _ _ _ hσi]
    let P' := P.map σ.symm.toEmbedding
    let e : P' ≃ P :=
      { toFun := fun p ↦ ⟨σ p.1, (sMem_map_perm P σ p.1).mp p.2⟩
        invFun := fun q ↦ ⟨σ.symm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
        left_inv := fun p ↦ Subtype.ext (σ.symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext (σ.apply_symm_apply q.1) }
    set A := (V.submatrix (Subtype.val : P → ι) id)ᵀ.toEuclideanLin
    have hB : ((V.submatrix σ id).submatrix (Subtype.val : P' → ι) id)ᵀ.toEuclideanLin =
        A ∘ₗ (sPermEquiv e).toLinearMap := by
      ext x n
      change (((V.submatrix σ id).submatrix (Subtype.val : P' → ι) id)ᵀ *ᵥ x.ofLp) n =
        ((V.submatrix (Subtype.val : P → ι) id)ᵀ *ᵥ (x.ofLp ∘ e.symm)) n
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Function.comp_apply]
      rw [← Equiv.sum_comp e fun q ↦ V q.1 n * x.ofLp (e.symm q)]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [e]
    rw [hB, moorePenroseInverse_comp_perm' e A]; rfl
  · rw [nnlsSubproblemVec_outside _ _ _ hi,
      nnlsSubproblemVec_outside _ _ _ (mt (sMem_map_perm P σ i).mpr hi)]

private lemma sNnlsDualVec_perm {ι : Type*} [Fintype ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (u : ι → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    nnlsDualVec (V.submatrix σ id) η (u ∘ σ) i = nnlsDualVec V η u (σ i) := by
  have hmv : (V.submatrix σ id)ᵀ *ᵥ (u ∘ σ) = Vᵀ *ᵥ u := by
    ext n; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Function.comp_apply]; exact Equiv.sum_comp σ fun j ↦ V j n * u j
  rw [nnlsDualVec_apply, nnlsDualVec_apply, hmv]; simp

private lemma simplifiedNNLSInnerLoop_perm_of_valid {ι : Type*} [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} {P : Finset ι} {w : ι → ℝ}
    (hV : SimplifiedNNLSInnerValid V η P w) (σ : Equiv.Perm ι) :
    (simplifiedNNLSInnerLoop (V.submatrix σ id) η (P.map σ.symm.toEmbedding) (w ∘ σ)).1 =
        (simplifiedNNLSInnerLoop V η P w).1.map σ.symm.toEmbedding ∧
      (simplifiedNNLSInnerLoop (V.submatrix σ id) η (P.map σ.symm.toEmbedding) (w ∘ σ)).2 =
        (simplifiedNNLSInnerLoop V η P w).2 ∘ σ := by
  induction hV with
  | done P w hpos =>
    have hpos' : ∀ i ∈ P.map σ.symm.toEmbedding,
        0 < nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η i := fun i hi ↦ by
      rw [sNnlsSubproblemVec_perm]; exact hpos (σ i) ((sMem_map_perm P σ i).mp hi)
    rw [simplifiedNNLSInnerLoop_eq_self_of_pos _ _ _ _ hpos',
      simplifiedNNLSInnerLoop_eq_self_of_pos _ _ _ _ hpos]
    exact ⟨rfl, funext fun i ↦ sNnlsSubproblemVec_perm V P η σ i⟩
  | step P w iRem _ hiRemP hiRem_le huniq _ ih =>
    have hiRemP' : σ.symm iRem ∈ P.map σ.symm.toEmbedding := Finset.mem_map.mpr ⟨iRem, hiRemP, rfl⟩
    have hiRem_le' : nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η
        (σ.symm iRem) ≤ 0 := by simpa [sNnlsSubproblemVec_perm] using hiRem_le
    have huniq' : ∀ j ∈ P.map σ.symm.toEmbedding,
        nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η j ≤ 0 →
        j ≠ σ.symm iRem → nnlsStepRatio (w ∘ σ) (nnlsSubproblemVec (V.submatrix σ id)
          (P.map σ.symm.toEmbedding) η) (σ.symm iRem) < nnlsStepRatio (w ∘ σ)
            (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) j := by
      intro j hj hle hne
      simpa [nnlsStepRatio_apply, sNnlsSubproblemVec_perm] using huniq (σ j)
        ((sMem_map_perm P σ j).mp hj) (by simpa [sNnlsSubproblemVec_perm] using hle)
        fun h ↦ hne (by rw [← h, σ.symm_apply_apply])
    rw [simplifiedNNLSInnerLoop_eq_step_of_unique _ _ _ _ hiRemP' hiRem_le' huniq',
      simplifiedNNLSInnerLoop_eq_step_of_unique _ _ _ _ hiRemP hiRem_le huniq]
    have herase : (P.map σ.symm.toEmbedding).erase (σ.symm iRem) =
        (P.erase iRem).map σ.symm.toEmbedding := by ext j; simp [Finset.mem_erase]
    have hw' : (fun i ↦ if i = σ.symm iRem then 0 else (w ∘ σ) i) =
        (fun i ↦ if i = iRem then 0 else w i) ∘ σ := by
      ext i; by_cases h : i = σ.symm iRem
      · simp [h]
      · simp [h, show σ i ≠ iRem from fun hσ ↦ h (hσ ▸ (σ.symm_apply_apply i).symm)]
    rw [herase, hw']; exact ih

private lemma simplifiedNNLS_perm_of_valid {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {V : Matrix ι (Fin N) ℝ} {η : Fin N → ℝ} {P : Finset ι}
    (hV : SimplifiedNNLSOuterValid V η P) (σ : Equiv.Perm ι) :
    ∀ k : ℕ, simplifiedNNLSStateAt V η k = P →
      (∀ j < k, ¬ SimplifiedNNLSTerminatesAt V η j) →
      simplifiedNNLSStateAt (V.submatrix σ id) η k = P.map σ.symm.toEmbedding →
      (∀ j < k, ¬ SimplifiedNNLSTerminatesAt (V.submatrix σ id) η j) →
      SimplifiedNNLSTerminates (V.submatrix σ id) η ∧
        (simplifiedNNLS (V.submatrix σ id) η).1 = (simplifiedNNLS V η).1.map σ.symm.toEmbedding ∧
        (simplifiedNNLS (V.submatrix σ id) η).2 = (simplifiedNNLS V η).2 ∘ σ := by
  induction hV with
  | done P _ hd _ =>
    intro k hk hnot hk' hnot'
    have hdone : SimplifiedNNLSTerminatesAt V η k := by
      rw [simplifiedNNLSTerminatesAt_iff, hk]; exact hd
    have hsub : nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η =
        nnlsSubproblemVec V P η ∘ σ := funext fun j ↦ sNnlsSubproblemVec_perm V P η σ j
    have hdone' : SimplifiedNNLSTerminatesAt (V.submatrix σ id) η k := by
      rw [simplifiedNNLSTerminatesAt_iff, hk']; intro i; rw [hsub,
        sNnlsDualVec_perm]; exact hd (σ i)
    refine ⟨⟨k, hdone'⟩, ?_, ?_⟩ <;> rw [simplifiedNNLS_eq_of_terminates _ _ ⟨k, hdone'⟩,
      simplifiedNNLS_eq_of_terminates _ _ ⟨k, hdone⟩,
        simplifiedNNLSSteps_eq_of_first _ _ hdone' hnot',
      simplifiedNNLSSteps_eq_of_first _ _ hdone hnot, hk', hk]
    exact funext fun i ↦ sNnlsSubproblemVec_perm V P η σ i
  | step P m _ hm_pos huniq hinner _ ih =>
    intro k hk hnot hk' hnot'
    have hsub : nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η =
        nnlsSubproblemVec V P η ∘ σ := funext fun j ↦ sNnlsSubproblemVec_perm V P η σ j
    have hm_pos' : 0 < nnlsDualVec (V.submatrix σ id) η
        (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) (σ.symm m) := by
      rw [hsub, sNnlsDualVec_perm, σ.apply_symm_apply]; exact hm_pos
    have huniq' : ∀ j : ι, j ≠ σ.symm m → nnlsDualVec (V.submatrix σ id) η
          (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) j <
        nnlsDualVec (V.submatrix σ id) η
          (nnlsSubproblemVec (V.submatrix σ id) (P.map σ.symm.toEmbedding) η) (σ.symm m) := by
      intro j hj; rw [hsub, sNnlsDualVec_perm, sNnlsDualVec_perm, σ.apply_symm_apply]
      exact huniq (σ j) fun h ↦ hj (h ▸ (σ.symm_apply_apply j).symm)
    have hnotk : ¬ SimplifiedNNLSTerminatesAt V η k := fun hd ↦ by
      rw [simplifiedNNLSTerminatesAt_iff, hk, isSimplifiedNNLSDone_iff] at hd
      exact hm_pos.not_ge (hd m)
    have hnotk' : ¬ SimplifiedNNLSTerminatesAt (V.submatrix σ id) η k := fun hd ↦ by
      rw [simplifiedNNLSTerminatesAt_iff, hk', isSimplifiedNNLSDone_iff] at hd
      exact hm_pos'.not_ge (hd (σ.symm m))
    have hk1 : simplifiedNNLSStateAt V η (k + 1) =
        (simplifiedNNLSInnerLoop V η (insert m P) (nnlsSubproblemVec V P η)).1 := by
      rw [simplifiedNNLSStateAt_succ, hk, simplifiedNNLSOuterStep_eq_of_unique V η P hm_pos huniq]
    have hins : insert (σ.symm m) (P.map σ.symm.toEmbedding) =
        (insert m P).map σ.symm.toEmbedding := by ext j; simp [Finset.mem_insert]
    have hk1' : simplifiedNNLSStateAt (V.submatrix σ id) η (k + 1) =
        (simplifiedNNLSInnerLoop V η (insert m P)
          (nnlsSubproblemVec V P η)).1.map σ.symm.toEmbedding := by
      rw [simplifiedNNLSStateAt_succ, hk',
        simplifiedNNLSOuterStep_eq_of_unique _ _ _ hm_pos' huniq', hins, hsub]
      exact (simplifiedNNLSInnerLoop_perm_of_valid hinner σ).1
    refine ih (k + 1) hk1 (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hnot j) (· ▸ hnotk))
      hk1' (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hnot' j) (· ▸ hnotk'))

/-- Exact permutation invariance of `simplifiedNNLSPrune` under `SimplifiedNNLSAssumptions`. -/
theorem simplifiedNNLSPrune_perm {X : Type*} [MeasurableSpace X] {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) (σ : Equiv.Perm (Fin M)) :
    simplifiedNNLSPrune v (x ∘ σ) (w ∘ σ) = simplifiedNNLSPrune v x w := by
  have hV : vandermondeMatrix v (x ∘ σ) = (vandermondeMatrix v x).submatrix σ id := by ext m n; simp
  have hη : momentVec v (x ∘ σ) (w ∘ σ) = momentVec v x w := by
    ext n; simp only [momentVec_apply, Function.comp_apply]
    exact Equiv.sum_comp σ fun m ↦ w m * v n (x m)
  rw [simplifiedNNLSPrune_def, simplifiedNNLSPrune_def, hV, hη]
  have hperm := simplifiedNNLS_perm_of_valid hA.outer_valid σ 0 rfl
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) (by simp)
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h))
  rw [hperm.2.2, discreteMeasure_def, discreteMeasure_def]
  exact Equiv.sum_comp σ fun m ↦
    ENNReal.ofReal ((simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).2 m) •
      Measure.dirac (x m)

end PermutationInvariance

end Papers.arxiv_2510_14916
