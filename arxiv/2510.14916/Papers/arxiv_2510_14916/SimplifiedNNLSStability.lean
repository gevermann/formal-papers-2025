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

public import Papers.arxiv_2510_14916.SimplifiedNNLS

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stability of Simplified Lawson-Hanson NNLS (thm:muM-perturbation-nnls)

Formalizes multi-iteration active-set persistence, Euclidean weight Lipschitz stability, and
measure-level total-variation local Lipschitz stability for
the simplified Lawson-Hanson NNLS pruning operator `simplifiedNNLSPrune`, together with an explicit
$M = 3$, $N = 2$ non-vacuity and strict perturbation witness, proved under standard Lean axioms from
Supplementary Section 4 (`supp_content.tex`, lines 105--170) of `arXiv:2510.14916` (v3).

## Main declarations

* `nnlsWeightInfOp`, `simplifiedNNLSDualOp`: bounded linear sensitivity operators for active-set
  weights and dual residuals under weight perturbations.
* `simplifiedNNLSInnerWeights`, `simplifiedNNLSInnerTrace`, `simplifiedNNLSOuterGap`,
  `simplifiedNNLSInnerGap`: inner-loop weight trajectories and outer/inner optimality gaps.
* `simplifiedNNLSEps0`–`simplifiedNNLSEps4`, `simplifiedNNLSEps`, `simplifiedNNLSEps_pos`:
  explicit Euclidean stability radii and strict positivity under `SimplifiedNNLSOuterValid`.
* `simplifiedNNLS_activeSet_stable`: multi-iteration active-set persistence and $\ell^2$ weight
  stability under perturbations strictly within `simplifiedNNLSEps`.
* `simplifiedNNLSStabilityRadius`, `simplifiedNNLSStabilityLipConst`,
  `simplifiedNNLS_tv_stability_with_const`, `simplifiedNNLS_tv_stability_weights`,
  `simplifiedNNLS_tv_stability`: explicit radius $\delta_0$ and local Lipschitz constant $C$ for
  total-variation stability.
* `simplifiedNNLSAssumptions_witness`, `simplifiedNNLS_stability_joint_witness`: concrete $M = 3$,
  $N = 2$ non-vacuity and strict perturbation witnesses.

## Source correspondence

* `supp_content.tex` (`app:nnls_stability`, lines 105--170):
  Theorem `\label{thm:muM-perturbation-nnls}` (`simplifiedNNLS_tv_stability`), outer/inner gaps and
  stability thresholds (`simplifiedNNLSEps0`–`simplifiedNNLSEps4`, `simplifiedNNLSEps`), and
  multi-iteration active-set persistence (`simplifiedNNLS_activeSet_stable`).
-/

public section

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

section ActiveSetStability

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

private noncomputable def sArgmaxUniv {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty) : ι :=
  sFinsetArgmax Finset.univ d ⟨hD.choose, Finset.mem_univ _⟩

private lemma sArgmaxUniv_eq_of_unique {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hD : (Finset.univ.filter (fun i : ι ↦ 0 < d i)).Nonempty) {m : ι}
    (huniq : ∀ j : ι, j ≠ m → d j < d m) : sArgmaxUniv d hD = m :=
  sFinsetArgmax_eq_of_unique Finset.univ d _ (Finset.mem_univ m) fun j _ ↦ huniq j

private lemma sSubproblemVec_add {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (P : Finset (Fin M)) (x y : Fin M → ℝ) :
    nnlsSubproblemVec V P (Vᵀ *ᵥ (x + y)) =
      nnlsSubproblemVec V P (Vᵀ *ᵥ x) + nnlsSubproblemVec V P (Vᵀ *ᵥ y) := by
  have hm := (nnlsSubproblemLinearMap V P).map_add (Vᵀ *ᵥ x) (Vᵀ *ᵥ y)
  simp only [nnlsSubproblemLinearMap_apply] at hm; rw [Matrix.mulVec_add, hm]

private lemma sSubproblemVec_sub {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (P : Finset (Fin M)) (x y : Fin M → ℝ) :
    nnlsSubproblemVec V P (Vᵀ *ᵥ x) - nnlsSubproblemVec V P (Vᵀ *ᵥ y) =
      nnlsSubproblemVec V P (Vᵀ *ᵥ (x - y)) := by
  have hm := (nnlsSubproblemLinearMap V P).map_sub (Vᵀ *ᵥ x) (Vᵀ *ᵥ y)
  simp only [nnlsSubproblemLinearMap_apply] at hm; rw [Matrix.mulVec_sub, hm]

private lemma sSubproblemVec_smul {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (P : Finset (Fin M)) (c : ℝ) (x : Fin M → ℝ) :
    nnlsSubproblemVec V P (Vᵀ *ᵥ (c • x)) = c • nnlsSubproblemVec V P (Vᵀ *ᵥ x) := by
  have hm := (nnlsSubproblemLinearMap V P).map_smul c (Vᵀ *ᵥ x)
  simp only [nnlsSubproblemLinearMap_apply] at hm; rw [Matrix.mulVec_smul, hm]

/-- Linear map sending $\Delta\mathbf{w} \in \mathbb{R}^M$ ($\ell^2$) to
$(\mathbf{V}_{P*}^T)^\dagger \mathbf{V}^T \Delta\mathbf{w}$ ($\ell^\infty$;
`0` when `P = ∅`, `supp_content.tex:119`). -/
noncomputable def nnlsWeightInfOp {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] (Fin M → ℝ) where
  toFun x := nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)
  map_add' x y := sSubproblemVec_add V P x.ofLp y.ofLp
  map_smul' c x := sSubproblemVec_smul V P c x.ofLp

@[simp] theorem nnlsWeightInfOp_apply {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    nnlsWeightInfOp V P x = nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp) := by rfl

/-- When $P = \emptyset$, $\lVert (\mathbf{V}_{P*}^T)^\dagger \mathbf{V}^T \rVert_\infty = 0$. -/
theorem nnlsWeightInfOp_empty_norm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) :
    ‖(nnlsWeightInfOp V ∅).toContinuousLinearMap‖ = 0 := by
  have h0 : (nnlsWeightInfOp V ∅).toContinuousLinearMap = 0 := by ext x i; simp
  rw [h0, norm_zero]

/-- Linear map sending $\Delta\mathbf{w} \in \mathbb{R}^M$ to
$\mathbf{V}(\mathbf{I} - \mathbf{V}_{P*}^T(\mathbf{V}_{P*}^T)^\dagger)
\mathbf{V}^T \Delta\mathbf{w}$. -/
noncomputable def simplifiedNNLSDualOp {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun x := WithLp.toLp 2 (nnlsDualVec V (Vᵀ *ᵥ x.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)))
  map_add' x y := by
    ext i
    change nnlsDualVec V (Vᵀ *ᵥ (x.ofLp + y.ofLp))
        (nnlsSubproblemVec V P (Vᵀ *ᵥ (x.ofLp + y.ofLp))) i =
      nnlsDualVec V (Vᵀ *ᵥ x.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)) i +
        nnlsDualVec V (Vᵀ *ᵥ y.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ y.ofLp)) i
    rw [sSubproblemVec_add, Matrix.mulVec_add, nnlsDualVec_apply, nnlsDualVec_apply,
      nnlsDualVec_apply, Matrix.mulVec_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' c x := by
    ext i
    change nnlsDualVec V (Vᵀ *ᵥ (c • x.ofLp)) (nnlsSubproblemVec V P (Vᵀ *ᵥ (c • x.ofLp))) i =
      c * nnlsDualVec V (Vᵀ *ᵥ x.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)) i
    rw [sSubproblemVec_smul, Matrix.mulVec_smul, nnlsDualVec_apply, nnlsDualVec_apply,
      Matrix.mulVec_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem simplifiedNNLSDualOp_apply_ofLp {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    (simplifiedNNLSDualOp V P x).ofLp =
      nnlsDualVec V (Vᵀ *ᵥ x.ofLp) (nnlsSubproblemVec V P (Vᵀ *ᵥ x.ofLp)) := by rfl

private lemma sSubproblemVec_diff_norm_le {M N : ℕ}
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
    exact congrFun (sSubproblemVec_sub V P wtilde w) i
  exact heq ▸ (nnlsWeightOp V P).toContinuousLinearMap.le_opNorm _

private lemma sSubproblemVec_diff_abs_le_two {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (w wtilde : Fin M → ℝ) (i : Fin M) :
    |nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i - nnlsSubproblemVec V P (Vᵀ *ᵥ w) i| ≤
      ‖(nnlsWeightOp V P).toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ :=
  le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2
    (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w))) i)
    (sSubproblemVec_diff_norm_le V P w wtilde)

private lemma sSubproblemVec_diff_abs_le_inf {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (w wtilde : Fin M → ℝ) (i : Fin M) :
    |nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i - nnlsSubproblemVec V P (Vᵀ *ᵥ w) i| ≤
      ‖(nnlsWeightInfOp V P).toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ := by
  have heq : nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w) =
      (nnlsWeightInfOp V P).toContinuousLinearMap (WithLp.toLp 2 (wtilde - w)) :=
    (sSubproblemVec_sub V P wtilde w).trans (nnlsWeightInfOp_apply V P _).symm
  refine le_trans ?_ (heq ▸ (nnlsWeightInfOp V P).toContinuousLinearMap.le_opNorm _)
  simpa [Real.norm_eq_abs] using norm_le_pi_norm
    (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) - nnlsSubproblemVec V P (Vᵀ *ᵥ w)) i

private lemma sDualVec_diff_abs_le {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (P : Finset (Fin M)) (w wtilde : Fin M → ℝ) (i : Fin M) :
    |nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) i -
        nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)) i| ≤
      ‖(simplifiedNNLSDualOp V P).toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ := by
  have heq : WithLp.toLp 2
      (nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) -
        nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w))) =
      (simplifiedNNLSDualOp V P).toContinuousLinearMap (WithLp.toLp 2 (wtilde - w)) := by
    ext j; exact (congrFun (congrArg WithLp.ofLp ((simplifiedNNLSDualOp V P).map_sub
      (WithLp.toLp 2 wtilde) (WithLp.toLp 2 w))) j).symm
  exact le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2
    (nnlsDualVec V (Vᵀ *ᵥ wtilde) (nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)) -
      nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)))) i)
    (heq ▸ (simplifiedNNLSDualOp V P).toContinuousLinearMap.le_opNorm _)

/-- Inner-loop weight vector $\mathbf{w}(P)$ (`supp_content.tex:119`). -/
noncomputable def simplifiedNNLSInnerWeights {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P' P : Finset ι) : ι → ℝ :=
  fun i ↦ if i ∈ P ∩ P' then nnlsSubproblemVec V P' η i else 0

@[simp] theorem simplifiedNNLSInnerWeights_apply {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P' P : Finset ι) (i : ι) :
    simplifiedNNLSInnerWeights V η P' P i =
      if i ∈ P ∩ P' then nnlsSubproblemVec V P' η i else 0 := by rfl

/-- Sequence of active sets visited on line 7 of `alg:nnls` (`supp_content.tex:116`). -/
noncomputable def simplifiedNNLSInnerTrace {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) : List (Finset ι) := by
  classical
  let s := nnlsSubproblemVec V P η; let Q := P.filter (fun i ↦ s i ≤ 0)
  exact if hQ : Q.Nonempty then
    let iRem := sFinsetArgmin Q (nnlsStepRatio w s) hQ
    P :: simplifiedNNLSInnerTrace V η (P.erase iRem) (fun i ↦ if i = iRem then 0 else w i)
  else [P]
termination_by P.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem
    (Finset.mem_of_mem_filter _ (Q.exists_min_image _ hQ).choose_spec.1)

/-- Outer dual optimality gap $\delta_1(P)$ (`supp_content.tex:122`). -/
noncomputable def simplifiedNNLSOuterGap {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset (Fin M)) : ℝ := by
  classical
  let d := nnlsDualVec V η (nnlsSubproblemVec V P η)
  exact if hU : (Finset.univ : Finset (Fin M)).Nonempty then
    let m := sFinsetArgmax Finset.univ d hU
    if hE : (Finset.univ.erase m).Nonempty then
      (Finset.univ.erase m).inf' hE (fun j ↦ d m - d j) else 1
  else 1

/-- Inner ratio optimality gap $\delta_2(P)$ (`supp_content.tex:122`, `133`). -/
noncomputable def simplifiedNNLSInnerGap {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (η : Fin N → ℝ) (P' P : Finset (Fin M)) : ℝ := by
  classical
  let s := nnlsSubproblemVec V P η; let wP := simplifiedNNLSInnerWeights V η P' P
  let Q := P.filter (fun i ↦ s i ≤ 0)
  exact if hQ : Q.Nonempty then
    let iRem := sFinsetArgmin Q (nnlsStepRatio wP s) hQ
    if hE : (Q.erase iRem).Nonempty then
      (Q.erase iRem).inf' hE (fun j ↦ nnlsStepRatio wP s j - nnlsStepRatio wP s iRem) else 1
  else 1

private noncomputable def safePosDiv (num den : ℝ) : ℝ := if 0 < den then num / den else 1
private lemma safePosDiv_pos {a b : ℝ} (ha : 0 < a) : 0 < safePosDiv a b := by
  by_cases hb : 0 < b <;> simp [safePosDiv, hb, ha]
private lemma mul_lt_num_of_lt_safePosDiv {num den r : ℝ} (hnum : 0 < num) (hden : 0 ≤ den)
    (hr : r < safePosDiv num den) : den * r < num := by
  by_cases hp : 0 < den
  · rw [safePosDiv, ite_eq_left_iff.mpr fun hc ↦ absurd hp hc] at hr; exact (lt_div_iff₀' hp).mp hr
  · rw [le_antisymm (not_lt.mp hp) hden, zero_mul]; exact hnum

private noncomputable def listMinPos : List ℝ → ℝ
  | [] => 1 | [a] => a | a :: b :: t => min a (listMinPos (b :: t))
private lemma listMinPos_pos : ∀ {l : List ℝ}, (∀ x ∈ l, 0 < x) → 0 < listMinPos l
  | [], _ => one_pos | [a], h => h a (by simp)
  | a :: b :: t, h => lt_min (h a (by simp)) (listMinPos_pos fun x hx ↦ h x (by simp [hx]))
private lemma listMinPos_le_of_mem : ∀ {l : List ℝ} {x : ℝ}, x ∈ l → listMinPos l ≤ x
  | [], _, hx => by simp at hx
  | [_], _, hx => (List.mem_singleton.mp hx) ▸ le_rfl
  | _ :: _ :: _, _, hx => (List.mem_cons.mp hx).elim
      (· ▸ min_le_left _ _) fun h ↦ (min_le_right _ _).trans (listMinPos_le_of_mem h)

private noncomputable def sOuterSets {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) : List (Finset (Fin M)) :=
  (List.range (simplifiedNNLSSteps V (Vᵀ *ᵥ w))).map (simplifiedNNLSStateAt V (Vᵀ *ᵥ w))

private noncomputable def sInnerPairs {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) : List (Finset (Fin M) × Finset (Fin M)) :=
  (sOuterSets V w).flatMap fun P' ↦
    let η := Vᵀ *ᵥ w; let d := nnlsDualVec V η (nnlsSubproblemVec V P' η)
    if hU : (Finset.univ : Finset (Fin M)).Nonempty then
      (simplifiedNNLSInnerTrace V η (insert (sFinsetArgmax Finset.univ d hU) P')
        (nnlsSubproblemVec V P' η)).map (P', ·)
    else []

private noncomputable def sEps0Item {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (P : Finset (Fin M)) : ℝ :=
  let d := nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w))
  if hU : (Finset.univ : Finset (Fin M)).Nonempty then
    safePosDiv (d (sFinsetArgmax Finset.univ d hU))
      ‖(simplifiedNNLSDualOp V P).toContinuousLinearMap‖
  else 1
private noncomputable def sEps1Item {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (P : Finset (Fin M)) : ℝ :=
  safePosDiv (simplifiedNNLSOuterGap V (Vᵀ *ᵥ w) P / 2)
    ‖(simplifiedNNLSDualOp V P).toContinuousLinearMap‖
private noncomputable def sEps2Item {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (p : Finset (Fin M) × Finset (Fin M)) : ℝ :=
  if hP : p.2.Nonempty then
    safePosDiv (p.2.inf' hP fun i ↦ |nnlsSubproblemVec V p.2 (Vᵀ *ᵥ w) i|)
      ‖(nnlsWeightOp V p.2).toContinuousLinearMap‖
  else 1
private noncomputable def sEps3Item {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (p : Finset (Fin M) × Finset (Fin M)) : ℝ :=
  let η := Vᵀ *ᵥ w; let s := nnlsSubproblemVec V p.2 η
  let wP := simplifiedNNLSInnerWeights V η p.1 p.2; let Q := p.2.filter (fun i ↦ s i ≤ 0)
  if hQ : Q.Nonempty then Q.inf' hQ fun i ↦ safePosDiv (wP i - s i)
    (2 * (‖(nnlsWeightInfOp V p.1).toContinuousLinearMap‖ +
      ‖(nnlsWeightInfOp V p.2).toContinuousLinearMap‖)) else 1
private noncomputable def sEps4Item {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (p : Finset (Fin M) × Finset (Fin M)) : ℝ :=
  let η := Vᵀ *ᵥ w; let s := nnlsSubproblemVec V p.2 η
  let wP := simplifiedNNLSInnerWeights V η p.1 p.2; let Q := p.2.filter (fun i ↦ s i ≤ 0)
  if hQ : Q.Nonempty then if _ : 2 ≤ Q.card then Q.inf' hQ fun i ↦
    safePosDiv (simplifiedNNLSInnerGap V η p.1 p.2 * (wP i - s i) ^ 2)
      (4 * (‖(nnlsWeightInfOp V p.1).toContinuousLinearMap‖ * (-s i) +
        wP i * ‖(nnlsWeightInfOp V p.2).toContinuousLinearMap‖)) else 1 else 1

/-- Stability threshold $\epsilon_0$ (`supp_content.tex:126`). -/
noncomputable def simplifiedNNLSEps0 {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) :
    ℝ := listMinPos ((sOuterSets V w).map (sEps0Item V w))
/-- Stability threshold $\epsilon_1$ (`supp_content.tex:127`). -/
noncomputable def simplifiedNNLSEps1 {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) :
    ℝ := listMinPos ((sOuterSets V w).map (sEps1Item V w))
/-- Stability threshold $\epsilon_2$ (`supp_content.tex:128`). -/
noncomputable def simplifiedNNLSEps2 {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) :
    ℝ := listMinPos ((sInnerPairs V w).map (sEps2Item V w))
/-- Stability threshold $\epsilon_3$ (`supp_content.tex:129`). -/
noncomputable def simplifiedNNLSEps3 {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) :
    ℝ := listMinPos ((sInnerPairs V w).map (sEps3Item V w))
/-- Stability threshold $\epsilon_4$ (`supp_content.tex:130`). -/
noncomputable def simplifiedNNLSEps4 {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) :
    ℝ := listMinPos ((sInnerPairs V w).map (sEps4Item V w))

/-- Combined active-set stability radius $\epsilon = \min\{\epsilon_0,\dots,\epsilon_4\}$
(`supp_content.tex:131`). -/
noncomputable def simplifiedNNLSEps {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) : ℝ :=
  min (simplifiedNNLSEps0 V w) (min (simplifiedNNLSEps1 V w)
    (min (simplifiedNNLSEps2 V w) (min (simplifiedNNLSEps3 V w) (simplifiedNNLSEps4 V w))))

private lemma simplifiedNNLSInnerWeights_step_eq {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P' P : Finset ι) (iRem : ι) :
    (fun i ↦ if i = iRem then 0 else simplifiedNNLSInnerWeights V η P' P i) =
      simplifiedNNLSInnerWeights V η P' (P.erase iRem) := by
  ext i; by_cases h : i = iRem <;> simp [h, Finset.mem_erase]

private lemma simplifiedNNLSInnerWeights_init {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P' : Finset ι) (m : ι) :
    nnlsSubproblemVec V P' η = simplifiedNNLSInnerWeights V η P' (insert m P') := by
  ext i; by_cases hi : i ∈ P'
  · simp [hi]
  · simp only [simplifiedNNLSInnerWeights_apply, Finset.mem_inter, hi, and_false, ↓reduceIte]
    exact nnlsSubproblemVec_outside V P' η hi

private lemma simplifiedNNLSInnerTrace_step_eq {ι : Type*} [DecidableEq ι] {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ) {iRem : ι}
    (hiRemP : iRem ∈ P) (hiRem_le : nnlsSubproblemVec V P η iRem ≤ 0)
    (huniq : ∀ j ∈ P, nnlsSubproblemVec V P η j ≤ 0 → j ≠ iRem →
      nnlsStepRatio w (nnlsSubproblemVec V P η) iRem <
        nnlsStepRatio w (nnlsSubproblemVec V P η) j) :
    simplifiedNNLSInnerTrace V η P w =
      P :: simplifiedNNLSInnerTrace V η (P.erase iRem) (fun i ↦ if i = iRem then 0 else w i) := by
  classical
  let s := nnlsSubproblemVec V P η; rw [simplifiedNNLSInnerTrace]; dsimp only; split_ifs with hQ'
  · rw [sFinsetArgmin_eq_of_unique _ (nnlsStepRatio w s) hQ'
      (Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩) fun j hj hne ↦
      huniq j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2 hne]
    congr 2
    · exact congrArg (fun d ↦ @Finset.erase ι d P iRem) (Subsingleton.elim _ _)
    · funext i; exact congrArg (fun d ↦ @ite ℝ (i = iRem) d 0 (w i)) (Subsingleton.elim _ _)
  · exact False.elim (hQ' ⟨iRem, Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩⟩)

private lemma simplifiedNNLSInnerTrace_eq_self_of_pos {ι : Type*} {N : ℕ}
    (V : Matrix ι (Fin N) ℝ) (η : Fin N → ℝ) (P : Finset ι) (w : ι → ℝ)
    (hpos : ∀ i ∈ P, 0 < nnlsSubproblemVec V P η i) :
    simplifiedNNLSInnerTrace V η P w = [P] := by
  classical
  rw [simplifiedNNLSInnerTrace]
  have hQ : ¬ (P.filter (fun i ↦ nnlsSubproblemVec V P η i ≤ 0)).Nonempty := fun ⟨i, hi⟩ ↦
    (hpos i (Finset.mem_filter.mp hi).1).not_ge (Finset.mem_filter.mp hi).2
  simp [hQ]

private lemma simplifiedNNLSOuterGap_spec_of_unique {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {η : Fin N → ℝ} {P : Finset (Fin M)} {m : Fin M}
    (huniq : ∀ j : Fin M, j ≠ m →
      nnlsDualVec V η (nnlsSubproblemVec V P η) j <
        nnlsDualVec V η (nnlsSubproblemVec V P η) m) :
    0 < simplifiedNNLSOuterGap V η P ∧ ∀ j ≠ m, simplifiedNNLSOuterGap V η P ≤
      nnlsDualVec V η (nnlsSubproblemVec V P η) m -
        nnlsDualVec V η (nnlsSubproblemVec V P η) j := by
  classical
  rw [simplifiedNNLSOuterGap]; dsimp only; split_ifs with hU hE
  · have harg := sFinsetArgmax_eq_of_unique Finset.univ _ hU (Finset.mem_univ m) (fun a _ ↦ huniq a)
    refine ⟨(Finset.lt_inf'_iff _).mpr fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [harg] at hj ⊢; exact sub_pos.mpr (huniq j (Finset.mem_erase.mp hj).1)
    · suffices ∀ a, a = m → ∀ hEa, (Finset.univ.erase a).inf' hEa (fun k ↦
          nnlsDualVec V η (nnlsSubproblemVec V P η) a -
            nnlsDualVec V η (nnlsSubproblemVec V P η) k) ≤ _ from this _ harg hE
      rintro _ rfl hEa; exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  · refine ⟨one_pos, fun j hj ↦ ?_⟩; exfalso; apply hE
    refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩⟩
    rwa [sFinsetArgmax_eq_of_unique Finset.univ _ hU (Finset.mem_univ m) (fun a _ ↦ huniq a)]
  · exact absurd ⟨m, Finset.mem_univ m⟩ hU

private lemma simplifiedNNLSInnerGap_spec_of_unique {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {η : Fin N → ℝ} {P' P : Finset (Fin M)} {iRem : Fin M}
    (hiP : iRem ∈ P) (hi_le : nnlsSubproblemVec V P η iRem ≤ 0)
    (huniq : ∀ k ∈ P, nnlsSubproblemVec V P η k ≤ 0 → k ≠ iRem →
      nnlsStepRatio (simplifiedNNLSInnerWeights V η P' P) (nnlsSubproblemVec V P η) iRem <
        nnlsStepRatio (simplifiedNNLSInnerWeights V η P' P) (nnlsSubproblemVec V P η) k) :
    0 < simplifiedNNLSInnerGap V η P' P ∧ ∀ j ∈ P, nnlsSubproblemVec V P η j ≤ 0 → j ≠ iRem →
      simplifiedNNLSInnerGap V η P' P ≤
        nnlsStepRatio (simplifiedNNLSInnerWeights V η P' P) (nnlsSubproblemVec V P η) j -
          nnlsStepRatio (simplifiedNNLSInnerWeights V η P' P) (nnlsSubproblemVec V P η) iRem := by
  classical
  rw [simplifiedNNLSInnerGap]; dsimp only; split_ifs with hQ hE
  · have harg := sFinsetArgmin_eq_of_unique _
      (nnlsStepRatio (simplifiedNNLSInnerWeights V η P' P) (nnlsSubproblemVec V P η)) hQ
      (Finset.mem_filter.mpr ⟨hiP, hi_le⟩) fun k hk hne ↦
      huniq k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2 hne
    refine ⟨(Finset.lt_inf'_iff _).mpr fun j hj ↦ ?_, fun j hjP hj_le hj_ne ↦ ?_⟩
    · rw [harg] at hj ⊢; obtain ⟨hjne, hjQ⟩ := Finset.mem_erase.mp hj
      exact sub_pos.mpr (huniq j (Finset.mem_filter.mp hjQ).1 (Finset.mem_filter.mp hjQ).2 hjne)
    · suffices ∀ a, a = iRem → ∀ hEa,
          ((P.filter (fun i ↦ nnlsSubproblemVec V P η i ≤ 0)).erase a).inf' hEa (fun k ↦
            nnlsStepRatio (simplifiedNNLSInnerWeights V η P' P) (nnlsSubproblemVec V P η) k -
              nnlsStepRatio (simplifiedNNLSInnerWeights V η P' P) (nnlsSubproblemVec V P η) a) ≤
            _ from this _ harg hE
      rintro _ rfl hEa
      exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr ⟨hjP, hj_le⟩⟩)
  · refine ⟨one_pos, fun j hjP hj_le hj_ne ↦ ?_⟩; exfalso; apply hE
    refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hjP, hj_le⟩⟩⟩
    rwa [sFinsetArgmin_eq_of_unique _ _ hQ (Finset.mem_filter.mpr ⟨hiP, hi_le⟩) fun k hk hne ↦
      huniq k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2 hne]
  · exact absurd ⟨iRem, Finset.mem_filter.mpr ⟨hiP, hi_le⟩⟩ hQ

private def sInnerPairOk {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (η : Fin N → ℝ)
    (P' R : Finset (Fin M)) : Prop :=
  (∀ i ∈ R, nnlsSubproblemVec V R η i ≠ 0) ∧
  (∀ i ∈ R, nnlsSubproblemVec V R η i ≤ 0 →
    0 < simplifiedNNLSInnerWeights V η P' R i - nnlsSubproblemVec V R η i) ∧
  (2 ≤ (R.filter (fun i ↦ nnlsSubproblemVec V R η i ≤ 0)).card →
    0 < simplifiedNNLSInnerGap V η P' R)

private lemma sInnerValid_trace_props {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {η : Fin N → ℝ} {P' P : Finset (Fin M)}
    (hP'_pos : ∀ j ∈ P', 0 < nnlsSubproblemVec V P' η j)
    (hV : SimplifiedNNLSInnerValid V η P (simplifiedNNLSInnerWeights V η P' P)) :
    ∀ R ∈ simplifiedNNLSInnerTrace V η P (simplifiedNNLSInnerWeights V η P' P),
      sInnerPairOk V η P' R := by
  suffices ∀ (P : Finset (Fin M)) (u : Fin M → ℝ), SimplifiedNNLSInnerValid V η P u →
      u = simplifiedNNLSInnerWeights V η P' P →
      ∀ R ∈ simplifiedNNLSInnerTrace V η P u, sInnerPairOk V η P' R from this P _ hV rfl
  intro P u hV'; induction hV' with
  | done P u hpos =>
    intro _; rw [simplifiedNNLSInnerTrace_eq_self_of_pos V η P u hpos]; intro R hR
    obtain rfl := List.mem_singleton.mp hR
    refine ⟨fun i hi ↦ (hpos i hi).ne', fun i hi hle ↦ False.elim ((hpos i hi).not_ge hle),
      fun hc ↦ ?_⟩
    rw [Finset.filter_eq_empty_iff.mpr fun i hi ↦ not_le.mpr (hpos i hi), Finset.card_empty] at hc
    omega
  | step P u iRem hnz hiRemP hiRem_le huniq _ ih =>
    intro hu; subst hu; rw [simplifiedNNLSInnerTrace_step_eq V η P _ hiRemP hiRem_le huniq]
    have ih' := ih (simplifiedNNLSInnerWeights_step_eq V η P' P iRem)
    intro R hR; rcases List.mem_cons.mp hR with rfl | hR'
    · refine ⟨hnz, fun i hi hle ↦ ?_,
        fun _ ↦ (simplifiedNNLSInnerGap_spec_of_unique hiRemP hiRem_le huniq).1⟩
      have hlt0 := lt_of_le_of_ne hle (hnz i hi)
      have hw_nn : 0 ≤ simplifiedNNLSInnerWeights V η P' R i := by
        simp only [simplifiedNNLSInnerWeights_apply]; split_ifs with hm
        · exact (hP'_pos i (Finset.mem_inter.mp hm).2).le
        · exact le_rfl
      linarith only [hlt0, hw_nn]
    · exact ih' R hR'

private lemma sTrace_mem_props {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    (hV : SimplifiedNNLSOuterValid V (Vᵀ *ᵥ w) ∅) :
    (∀ P ∈ sOuterSets V w, SimplifiedNNLSOuterStepOk V (Vᵀ *ᵥ w) P) ∧
    (∀ p ∈ sInnerPairs V w, sInnerPairOk V (Vᵀ *ᵥ w) p.1 p.2) := by
  classical
  have houter : ∀ P ∈ sOuterSets V w, SimplifiedNNLSOuterStepOk V (Vᵀ *ᵥ w) P := fun P hP ↦ by
    rcases List.mem_map.mp hP with ⟨t, ht, rfl⟩
    exact hV.trace_props.2.2.2.2 t (List.mem_range.mp ht)
  refine ⟨houter, fun p hp ↦ ?_⟩
  rcases List.mem_flatMap.mp hp with ⟨P', hP', hp'⟩
  obtain ⟨m, _, huniq, hP'_pos, hinner⟩ :=
    (simplifiedNNLSOuterStepOk_iff _ _ _).mp (houter P' hP')
  have hU : (Finset.univ : Finset (Fin M)).Nonempty := ⟨m, Finset.mem_univ m⟩
  simp only [hU, ↓reduceDIte, List.mem_map] at hp'; rcases hp' with ⟨R, hR, rfl⟩
  rw [sFinsetArgmax_eq_of_unique Finset.univ _ hU (Finset.mem_univ m) (fun j _ ↦ huniq j),
    simplifiedNNLSInnerWeights_init] at hR
  exact sInnerValid_trace_props hP'_pos
    (simplifiedNNLSInnerWeights_init V (Vᵀ *ᵥ w) P' m ▸ hinner) R hR

/-- Strict positivity `0 < simplifiedNNLSEps V w` under
`SimplifiedNNLSOuterValid V (Vᵀ *ᵥ w) ∅`. -/
theorem simplifiedNNLSEps_pos {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    (hV : SimplifiedNNLSOuterValid V (Vᵀ *ᵥ w) ∅) : 0 < simplifiedNNLSEps V w := by
  classical
  obtain ⟨houter, hinner⟩ := sTrace_mem_props hV
  have h0 : 0 < simplifiedNNLSEps0 V w := listMinPos_pos fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨P, hP, rfl⟩
    obtain ⟨m, hm, hu, _⟩ := (simplifiedNNLSOuterStepOk_iff _ _ _).mp (houter P hP)
    dsimp only [sEps0Item]; split_ifs with hU
    · rw [sFinsetArgmax_eq_of_unique Finset.univ _ hU (Finset.mem_univ m) (fun j _ ↦ hu j)]
      exact safePosDiv_pos hm
    · exact one_pos
  have h1 : 0 < simplifiedNNLSEps1 V w := listMinPos_pos fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨P, hP, rfl⟩
    obtain ⟨_, _, hu, _⟩ := (simplifiedNNLSOuterStepOk_iff _ _ _).mp (houter P hP)
    exact safePosDiv_pos (half_pos (simplifiedNNLSOuterGap_spec_of_unique hu).1)
  have h2 : 0 < simplifiedNNLSEps2 V w := listMinPos_pos fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; obtain ⟨ha, _, _⟩ := hinner p hp
    dsimp only [sEps2Item]; split_ifs with hP
    · exact safePosDiv_pos ((Finset.lt_inf'_iff _).mpr fun i hi ↦ abs_pos.mpr (ha i hi))
    · exact one_pos
  have h3 : 0 < simplifiedNNLSEps3 V w := listMinPos_pos fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; obtain ⟨_, hb, _⟩ := hinner p hp
    dsimp only [sEps3Item]; split_ifs with hQ
    · exact (Finset.lt_inf'_iff _).mpr fun i hi ↦
        safePosDiv_pos (hb i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    · exact one_pos
  have h4 : 0 < simplifiedNNLSEps4 V w := listMinPos_pos fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; obtain ⟨_, hb, hc⟩ := hinner p hp
    dsimp only [sEps4Item]; split_ifs with hQ hQ2
    · exact (Finset.lt_inf'_iff _).mpr fun i hi ↦ safePosDiv_pos (mul_pos (hc hQ2)
        (sq_pos_of_pos (hb i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)))
    · exact one_pos
    · exact one_pos
  exact lt_min h0 (lt_min h1 (lt_min h2 (lt_min h3 h4)))

private lemma sLt_eps0 {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    {P : Finset (Fin M)} {m : Fin M} {r : ℝ} (hP : P ∈ sOuterSets V w)
    (hm : 0 < nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)) m)
    (huniq : ∀ j, j ≠ m → nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)) j <
      nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)) m)
    (hr : r < simplifiedNNLSEps0 V w) :
    ‖(simplifiedNNLSDualOp V P).toContinuousLinearMap‖ * r <
      nnlsDualVec V (Vᵀ *ᵥ w) (nnlsSubproblemVec V P (Vᵀ *ᵥ w)) m := by
  have hle := listMinPos_le_of_mem (List.mem_map_of_mem (f := sEps0Item V w) hP)
  dsimp only [sEps0Item] at hle; split_ifs at hle with hU
  · rw [sFinsetArgmax_eq_of_unique Finset.univ _ hU (Finset.mem_univ m) (fun j _ ↦ huniq j)] at hle
    exact mul_lt_num_of_lt_safePosDiv hm (norm_nonneg _) (hr.trans_le hle)
  · exact absurd ⟨m, Finset.mem_univ m⟩ hU

private lemma sLt_eps1 {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    {P : Finset (Fin M)} {r : ℝ} (hP : P ∈ sOuterSets V w)
    (hgap : 0 < simplifiedNNLSOuterGap V (Vᵀ *ᵥ w) P) (hr : r < simplifiedNNLSEps1 V w) :
    ‖(simplifiedNNLSDualOp V P).toContinuousLinearMap‖ * r <
      simplifiedNNLSOuterGap V (Vᵀ *ᵥ w) P / 2 :=
  mul_lt_num_of_lt_safePosDiv (half_pos hgap) (norm_nonneg _)
    (hr.trans_le (listMinPos_le_of_mem (List.mem_map_of_mem hP)))

private lemma sLt_eps2 {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    {P' R : Finset (Fin M)} {i : Fin M} {r : ℝ} (hp : (P', R) ∈ sInnerPairs V w) (hi : i ∈ R)
    (hne : ∀ a ∈ R, nnlsSubproblemVec V R (Vᵀ *ᵥ w) a ≠ 0) (hr : r < simplifiedNNLSEps2 V w) :
    ‖(nnlsWeightOp V R).toContinuousLinearMap‖ * r < |nnlsSubproblemVec V R (Vᵀ *ᵥ w) i| := by
  have hle := listMinPos_le_of_mem (List.mem_map_of_mem (f := sEps2Item V w) hp)
  dsimp only [sEps2Item] at hle; split_ifs at hle with hRne
  · exact (mul_lt_num_of_lt_safePosDiv ((Finset.lt_inf'_iff _).mpr fun a ha ↦ abs_pos.mpr
      (hne a ha)) (norm_nonneg _) (hr.trans_le hle)).trans_le (Finset.inf'_le _ hi)
  · exact absurd ⟨i, hi⟩ hRne

private lemma sLt_eps3 {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    {P' R : Finset (Fin M)} {i : Fin M} {r : ℝ} (hp : (P', R) ∈ sInnerPairs V w) (hi : i ∈ R)
    (hle : nnlsSubproblemVec V R (Vᵀ *ᵥ w) i ≤ 0)
    (hdiff : 0 < simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' R i - nnlsSubproblemVec V R (Vᵀ *ᵥ w) i)
    (hr : r < simplifiedNNLSEps3 V w) :
    (‖(nnlsWeightInfOp V P').toContinuousLinearMap‖ +
      ‖(nnlsWeightInfOp V R).toContinuousLinearMap‖) * r <
      (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' R i - nnlsSubproblemVec V R (Vᵀ *ᵥ w) i) / 2 := by
  have hle3 := listMinPos_le_of_mem (List.mem_map_of_mem (f := sEps3Item V w) hp)
  dsimp only [sEps3Item] at hle3; split_ifs at hle3 with hQ
  · have hlt := mul_lt_num_of_lt_safePosDiv hdiff (by positivity)
      (hr.trans_le (hle3.trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hi, hle⟩))))
    linarith only [hlt]
  · exact absurd ⟨i, Finset.mem_filter.mpr ⟨hi, hle⟩⟩ hQ

private lemma sLt_eps4 {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    {P' R : Finset (Fin M)} {i : Fin M} {r : ℝ} (hp : (P', R) ∈ sInnerPairs V w)
    (hQ2 : 2 ≤ (R.filter fun a ↦ nnlsSubproblemVec V R (Vᵀ *ᵥ w) a ≤ 0).card) (hi : i ∈ R)
    (hle : nnlsSubproblemVec V R (Vᵀ *ᵥ w) i ≤ 0)
    (hw_nn : 0 ≤ simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' R i)
    (hdiff : 0 < simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' R i - nnlsSubproblemVec V R (Vᵀ *ᵥ w) i)
    (hgap : 0 < simplifiedNNLSInnerGap V (Vᵀ *ᵥ w) P' R) (hr : r < simplifiedNNLSEps4 V w) :
    (2 * (‖(nnlsWeightInfOp V P').toContinuousLinearMap‖ * (-nnlsSubproblemVec V R (Vᵀ *ᵥ w) i) +
        simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' R i *
          ‖(nnlsWeightInfOp V R).toContinuousLinearMap‖) /
      (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' R i - nnlsSubproblemVec V R (Vᵀ *ᵥ w) i) ^ 2) *
      r < simplifiedNNLSInnerGap V (Vᵀ *ᵥ w) P' R / 2 := by
  have hle4 := listMinPos_le_of_mem (List.mem_map_of_mem (f := sEps4Item V w) hp)
  dsimp only [sEps4Item] at hle4; split_ifs at hle4 with hQ
  · have hs_nn : 0 ≤ -nnlsSubproblemVec V R (Vᵀ *ᵥ w) i := neg_nonneg.mpr hle
    have hlt := mul_lt_num_of_lt_safePosDiv (mul_pos hgap (sq_pos_of_pos hdiff)) (by positivity)
      (hr.trans_le (hle4.trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hi, hle⟩))))
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (sq_pos_of_pos hdiff) two_pos]; linarith only [hlt]
  · exact absurd ⟨i, Finset.mem_filter.mpr ⟨hi, hle⟩⟩ hQ

private lemma sStepRatio_perturbation_bound {u u' s s' C_u L_s r : ℝ}
    (hu_pos : 0 < u) (hs_neg : s < 0) (hdu : |u' - u| ≤ C_u * r) (hds : |s' - s| ≤ L_s * r)
    (hden_small : (C_u + L_s) * r ≤ (u - s) / 2) :
    |-u' / (s' - u') - (-u / (s - u))| ≤ (2 * (C_u * (-s) + u * L_s) / (u - s) ^ 2) * r := by
  have hD : 0 < u - s := by linarith only [hu_pos, hs_neg]
  have hdiff_den : |(u' - s') - (u - s)| ≤ (u - s) / 2 := by
    rw [show (u' - s') - (u - s) = (u' - u) - (s' - s) by ring]
    exact (abs_sub _ _).trans (by linarith only [hdu, hds, hden_small])
  have hD'_pos : 0 < u' - s' := by linarith only [hD, (abs_le.mp hdiff_den).1]
  rw [show -u' / (s' - u') - (-u / (s - u)) =
      (-(u' - u) * s + u * (s' - s)) / ((u' - s') * (u - s)) by
    rw [show s' - u' = -(u' - s') by ring, show s - u = -(u - s) by ring,
      neg_div_neg_eq, neg_div_neg_eq]; field_simp [hD'_pos.ne', hD.ne']; ring,
    abs_div, abs_of_pos (mul_pos hD'_pos hD)]
  have hnum : |-(u' - u) * s + u * (s' - s)| ≤ (C_u * (-s) + u * L_s) * r :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_neg, abs_mul, abs_of_neg hs_neg, abs_of_pos hu_pos]
      exact (add_le_add (mul_le_mul_of_nonneg_right hdu (by linarith only [hs_neg]))
        (mul_le_mul_of_nonneg_left hds hu_pos.le)).trans_eq (by ring)
  have hnum_nn : 0 ≤ (C_u * (-s) + u * L_s) * r := (abs_nonneg _).trans hnum
  exact ((div_le_div_of_nonneg_right hnum (mul_pos hD'_pos hD).le).trans
    (div_le_div_of_nonneg_left hnum_nn (half_pos (sq_pos_of_pos hD))
      (by nlinarith [(abs_le.mp hdiff_den).1]))).trans_eq (by field_simp [hD.ne'])

private lemma simplifiedNNLSInnerLoop_stable_of_eps {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {w wtilde : Fin M → ℝ} {P' P : Finset (Fin M)} {m : Fin M}
    (hmP' : m ∉ P') (hP'_pos : ∀ j ∈ P', 0 < nnlsSubproblemVec V P' (Vᵀ *ᵥ w) j)
    (hP'_pos' : ∀ j ∈ P', 0 < nnlsSubproblemVec V P' (Vᵀ *ᵥ wtilde) j) (hPsub : P ⊆ insert m P')
    (hV : SimplifiedNNLSInnerValid V (Vᵀ *ᵥ w) P (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' P))
    (hPair : ∀ R ∈ simplifiedNNLSInnerTrace V (Vᵀ *ᵥ w) P
        (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' P), (P', R) ∈ sInnerPairs V w)
    (hInner : ∀ p ∈ sInnerPairs V w, sInnerPairOk V (Vᵀ *ᵥ w) p.1 p.2)
    (hr2 : ‖WithLp.toLp 2 (wtilde - w)‖ < simplifiedNNLSEps2 V w)
    (hr3 : ‖WithLp.toLp 2 (wtilde - w)‖ < simplifiedNNLSEps3 V w)
    (hr4 : ‖WithLp.toLp 2 (wtilde - w)‖ < simplifiedNNLSEps4 V w) :
    simplifiedNNLSInnerLoop V (Vᵀ *ᵥ wtilde) P (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ wtilde) P' P) =
      ((simplifiedNNLSInnerLoop V (Vᵀ *ᵥ w) P (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' P)).1,
        nnlsSubproblemVec V
          (simplifiedNNLSInnerLoop V (Vᵀ *ᵥ w) P (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' P)).1
          (Vᵀ *ᵥ wtilde)) := by
  suffices ∀ (P : Finset (Fin M)) (u : Fin M → ℝ), SimplifiedNNLSInnerValid V (Vᵀ *ᵥ w) P u →
      P ⊆ insert m P' → u = simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' P →
      (∀ R ∈ simplifiedNNLSInnerTrace V (Vᵀ *ᵥ w) P u, (P', R) ∈ sInnerPairs V w) →
      simplifiedNNLSInnerLoop V (Vᵀ *ᵥ wtilde) P
          (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ wtilde) P' P) =
        ((simplifiedNNLSInnerLoop V (Vᵀ *ᵥ w) P u).1,
          nnlsSubproblemVec V (simplifiedNNLSInnerLoop V (Vᵀ *ᵥ w) P u).1 (Vᵀ *ᵥ wtilde)) from
    this P _ hV hPsub rfl hPair
  intro P u hV'; induction hV' with
  | done P u hpos =>
    intro _ _ hP
    have hp := hP P (simplifiedNNLSInnerTrace_eq_self_of_pos V (Vᵀ *ᵥ w) P u hpos ▸
      List.mem_singleton_self P)
    have hpos' : ∀ i ∈ P, 0 < nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde) i := fun i hi ↦ by
      have hlt := sLt_eps2 hp hi (hInner _ hp).1 hr2; rw [abs_of_pos (hpos i hi)] at hlt
      linarith only [hlt, (abs_le.mp (sSubproblemVec_diff_abs_le_two V P w wtilde i)).1]
    rw [simplifiedNNLSInnerLoop_eq_self_of_pos _ _ _ _ hpos',
      simplifiedNNLSInnerLoop_eq_self_of_pos _ _ _ _ hpos]
  | step P u iRem hnz hiRemP hiRem_le huniq _ ih =>
    intro hsub hu hP; subst hu
    let s := nnlsSubproblemVec V P (Vᵀ *ᵥ w); let s' := nnlsSubproblemVec V P (Vᵀ *ᵥ wtilde)
    let wP := simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) P' P
    let wP' := simplifiedNNLSInnerWeights V (Vᵀ *ᵥ wtilde) P' P
    let Q := P.filter (fun i ↦ s i ≤ 0)
    have htr := simplifiedNNLSInnerTrace_step_eq V (Vᵀ *ᵥ w) P wP hiRemP hiRem_le huniq
    have hp := hP P (htr ▸ List.mem_cons_self)
    have hs_same : ∀ i ∈ P, (s' i ≤ 0 ↔ s i ≤ 0) := fun i hi ↦ by
      have hds := sSubproblemVec_diff_abs_le_two V P w wtilde i; have hlt := sLt_eps2 hp hi hnz hr2
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · by_contra hpos; push Not at hpos; rw [abs_of_pos hpos] at hlt
        linarith only [hlt, (abs_le.mp hds).1, hle]
      · rw [abs_of_neg (lt_of_le_of_ne hle (hnz i hi))] at hlt; linarith only [hlt,
        (abs_le.mp hds).2]
    have huniq' : ∀ j ∈ P, s' j ≤ 0 → j ≠ iRem →
        nnlsStepRatio wP' s' iRem < nnlsStepRatio wP' s' j := fun j hjP hj_le' hj_ne ↦ by
      have hj_le : s j ≤ 0 := (hs_same j hjP).mp hj_le'
      by_cases hmQ : m ∈ Q
      · have hm_eq : iRem = m := by
          by_contra hm_ne
          have hiRemP' := (Finset.mem_insert.mp (hsub hiRemP)).resolve_left hm_ne
          have hw : 0 < wP iRem := by
            simp [wP, Finset.mem_inter.mpr ⟨hiRemP, hiRemP'⟩, hP'_pos iRem hiRemP']
          have hri : 0 < nnlsStepRatio wP s iRem := by
            rw [nnlsStepRatio_apply, show s iRem - wP iRem = -(wP iRem - s iRem) by ring,
              neg_div_neg_eq]
            exact div_pos hw (by linarith only [hw, lt_of_le_of_ne hiRem_le (hnz iRem hiRemP)])
          have hrm0 : nnlsStepRatio wP s m = 0 := by simp [nnlsStepRatio_apply, wP, hmP']
          exact (huniq m (Finset.mem_filter.mp hmQ).1 (Finset.mem_filter.mp hmQ).2
            (Ne.symm hm_ne)).not_gt (by linarith only [hri, hrm0])
        subst hm_eq
        have hjP' := (Finset.mem_insert.mp (hsub hjP)).resolve_left hj_ne
        have hrm0' : nnlsStepRatio wP' s' iRem = 0 := by simp [nnlsStepRatio_apply, wP', hmP']
        have hw' : 0 < wP' j := by simp [wP', Finset.mem_inter.mpr ⟨hjP, hjP'⟩, hP'_pos' j hjP']
        have hs'j : s' j < 0 := by
          have hlt := sLt_eps2 hp hjP hnz hr2
          rw [abs_of_neg (lt_of_le_of_ne hj_le (hnz j hjP))] at hlt
          linarith only [hlt, (abs_le.mp (sSubproblemVec_diff_abs_le_two V P w wtilde j)).2]
        have hrj' : 0 < nnlsStepRatio wP' s' j := by
          rw [nnlsStepRatio_apply, show s' j - wP' j = -(wP' j - s' j) by ring, neg_div_neg_eq]
          exact div_pos hw' (by linarith only [hw', hs'j])
        linarith only [hrm0', hrj']
      · have hQ_sub : ∀ k ∈ P, s k ≤ 0 → k ∈ P' := fun k hkP hkle ↦ (Finset.mem_insert.mp
          (hsub hkP)).resolve_left fun h ↦ hmQ (Finset.mem_filter.mpr ⟨h ▸ hkP, h ▸ hkle⟩)
        have hQ2 : 2 ≤ Q.card := (Finset.card_pair hj_ne.symm) ▸ Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk1
          · exact Finset.mem_filter.mpr ⟨hiRemP, hiRem_le⟩
          · exact (Finset.mem_singleton.mp hk1) ▸ Finset.mem_filter.mpr ⟨hjP, hj_le⟩
        have hrat : ∀ k ∈ P, s k ≤ 0 → |nnlsStepRatio wP' s' k - nnlsStepRatio wP s k| <
            simplifiedNNLSInnerGap V (Vᵀ *ᵥ w) P' P / 2 := fun k hkP hkle ↦ by
          have hkP' := hQ_sub k hkP hkle
          have huk : 0 < wP k := by simp [wP, Finset.mem_inter.mpr ⟨hkP, hkP'⟩, hP'_pos k hkP']
          have hdu : |wP' k - wP k| ≤
              ‖(nnlsWeightInfOp V P').toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ := by
            simp only [wP', wP, simplifiedNNLSInnerWeights_apply,
              Finset.mem_inter.mpr ⟨hkP, hkP'⟩, ↓reduceIte]
            exact sSubproblemVec_diff_abs_le_inf V P' w wtilde k
          have hdiff := (hInner _ hp).2.1 k hkP hkle
          rw [nnlsStepRatio_apply, nnlsStepRatio_apply]
          exact (sStepRatio_perturbation_bound huk (lt_of_le_of_ne hkle (hnz k hkP)) hdu
            (sSubproblemVec_diff_abs_le_inf V P w wtilde k)
            (sLt_eps3 hp hkP hkle hdiff hr3).le).trans_lt
            (sLt_eps4 hp hQ2 hkP hkle huk.le hdiff ((hInner _ hp).2.2 hQ2) hr4)
        have hgap := (simplifiedNNLSInnerGap_spec_of_unique hiRemP hiRem_le huniq).2
          j hjP hj_le hj_ne
        change simplifiedNNLSInnerGap V (Vᵀ *ᵥ w) P' P ≤
          nnlsStepRatio wP s j - nnlsStepRatio wP s iRem at hgap
        linarith only [hgap, (abs_lt.mp (hrat iRem hiRemP hiRem_le)).2,
          (abs_lt.mp (hrat j hjP hj_le)).1]
    rw [simplifiedNNLSInnerLoop_eq_step_of_unique _ _ _ _ hiRemP
        ((hs_same iRem hiRemP).mpr hiRem_le) huniq',
      simplifiedNNLSInnerLoop_eq_step_of_unique _ _ _ _ hiRemP hiRem_le huniq,
      simplifiedNNLSInnerWeights_step_eq V (Vᵀ *ᵥ wtilde) P' P iRem]
    exact ih ((Finset.erase_subset iRem P).trans hsub)
      (simplifiedNNLSInnerWeights_step_eq V (Vᵀ *ᵥ w) P' P iRem)
      fun R hR ↦ hP R (htr ▸ List.mem_cons_of_mem P hR)

/-- Multi-iteration active-set persistence and Euclidean weight stability of Simplified
Lawson-Hanson NNLS (`thm:muM-perturbation-nnls`, `supp_content.tex:113-170`). -/
theorem simplifiedNNLS_activeSet_stable {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    (hV : SimplifiedNNLSOuterValid V (Vᵀ *ᵥ w) ∅) :
    ∀ wtilde : Fin M → ℝ, ‖WithLp.toLp 2 (wtilde - w)‖ < simplifiedNNLSEps V w →
      SimplifiedNNLSTerminates V (Vᵀ *ᵥ wtilde) ∧
      (simplifiedNNLS V (Vᵀ *ᵥ wtilde)).1 = (simplifiedNNLS V (Vᵀ *ᵥ w)).1 ∧
      (simplifiedNNLS V (Vᵀ *ᵥ wtilde)).2 =
        nnlsSubproblemVec V (simplifiedNNLS V (Vᵀ *ᵥ w)).1 (Vᵀ *ᵥ wtilde) ∧
      nnlsDualVec V (Vᵀ *ᵥ wtilde) (simplifiedNNLS V (Vᵀ *ᵥ wtilde)).2 = 0 ∧
      ‖WithLp.toLp 2
          ((simplifiedNNLS V (Vᵀ *ᵥ wtilde)).2 - (simplifiedNNLS V (Vᵀ *ᵥ w)).2)‖ ≤
        ‖(nnlsWeightOp V (simplifiedNNLS V (Vᵀ *ᵥ w)).1).toContinuousLinearMap‖ *
          ‖WithLp.toLp 2 (wtilde - w)‖ := by
  intro wtilde hr; classical
  let η := Vᵀ *ᵥ w; let η' := Vᵀ *ᵥ wtilde; let K := simplifiedNNLSSteps V η
  have htr := hV.trace_props; obtain ⟨_, hinner_p⟩ := sTrace_mem_props hV
  rw [simplifiedNNLSEps, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hr
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := hr
  have hrun : ∀ k ≤ K, simplifiedNNLSStateAt V η' k = simplifiedNNLSStateAt V η k ∧
      (∀ j < k, ¬ SimplifiedNNLSTerminatesAt V η' j) ∧
      (∀ i ∈ simplifiedNNLSStateAt V η k,
        0 < nnlsSubproblemVec V (simplifiedNNLSStateAt V η k) η' i) := by
    intro k hk; induction k with
    | zero => exact ⟨(simplifiedNNLSStateAt_zero V η').trans (simplifiedNNLSStateAt_zero V η).symm,
        fun _ ↦ (Nat.not_lt_zero _ · |>.elim),
        fun _ hi ↦ (Finset.notMem_empty _ (by rwa [simplifiedNNLSStateAt_zero] at hi)).elim⟩
    | succ k ih =>
      have hk_lt : k < K := hk; obtain ⟨hstate_k, hnot_k, hpos'_k⟩ := ih hk_lt.le
      obtain ⟨m, hm_pos, huniq, hpos_k, hinner⟩ :=
        (simplifiedNNLSOuterStepOk_iff _ _ _).mp (htr.2.2.2.2 k hk_lt)
      let Pk := simplifiedNNLSStateAt V η k
      have hPk_out : Pk ∈ sOuterSets V w := List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩
      have hdm_lt := sLt_eps0 hPk_out hm_pos huniq hr0
      have hm_pos' : 0 < nnlsDualVec V η' (nnlsSubproblemVec V Pk η') m :=
        by linarith only [hdm_lt, (abs_le.mp (sDualVec_diff_abs_le V Pk w wtilde m)).1]
      have huniq' : ∀ j : Fin M, j ≠ m → nnlsDualVec V η' (nnlsSubproblemVec V Pk η') j <
          nnlsDualVec V η' (nnlsSubproblemVec V Pk η') m := fun j hj ↦ by
        obtain ⟨hgap_pos, hgap_le⟩ := simplifiedNNLSOuterGap_spec_of_unique huniq
        have hgap_lt := sLt_eps1 hPk_out hgap_pos hr1
        have hdm := sDualVec_diff_abs_le V Pk w wtilde m
        have hdj := sDualVec_diff_abs_le V Pk w wtilde j
        linarith only [hgap_lt, (abs_le.mp hdm).1, (abs_le.mp hdj).2, hgap_le j hj]
      have hnot_succ : ∀ j < k + 1, ¬ SimplifiedNNLSTerminatesAt V η' j := fun j hj ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hnot_k j) fun e hd ↦ by
          rw [e, simplifiedNNLSTerminatesAt_iff, hstate_k, isSimplifiedNNLSDone_iff] at hd
          exact hm_pos'.not_ge (hd m)
      have htr_sub : ∀ R ∈ simplifiedNNLSInnerTrace V (Vᵀ *ᵥ w) (insert m Pk)
            (simplifiedNNLSInnerWeights V (Vᵀ *ᵥ w) Pk (insert m Pk)),
          (Pk, R) ∈ sInnerPairs V w := fun R hR ↦ by
        rw [← simplifiedNNLSInnerWeights_init] at hR
        refine List.mem_flatMap.mpr ⟨Pk, hPk_out, ?_⟩; dsimp only; split_ifs with hU'
        · rw [sFinsetArgmax_eq_of_unique Finset.univ _ hU' (Finset.mem_univ m) (fun a _ ↦ huniq a)]
          exact List.mem_map.mpr ⟨R, hR, rfl⟩
        · exact absurd ⟨m, Finset.mem_univ m⟩ hU'
      have hinner_eq := simplifiedNNLSInnerLoop_stable_of_eps
        (notMem_of_nnlsDualVec_pos V Pk η hm_pos) hpos_k hpos'_k Finset.Subset.rfl
        (simplifiedNNLSInnerWeights_init V η Pk m ▸ hinner) htr_sub hinner_p hr2 hr3 hr4
      simp only [← simplifiedNNLSInnerWeights_init] at hinner_eq
      have hstate_succ : simplifiedNNLSStateAt V η' (k + 1) =
          simplifiedNNLSStateAt V η (k + 1) := by
        rw [simplifiedNNLSStateAt_succ, simplifiedNNLSStateAt_succ, hstate_k,
          simplifiedNNLSOuterStep_eq_of_unique V η' Pk hm_pos' huniq',
          simplifiedNNLSOuterStep_eq_of_unique V η Pk hm_pos huniq, hinner_eq]
      exact ⟨hstate_succ, hnot_succ, fun i hi ↦ by
        rw [← hstate_succ] at hi ⊢; exact simplifiedNNLSStateAt_pos V η' (k + 1) i hi⟩
  obtain ⟨hstate_K, hnot_K, _⟩ := hrun K le_rfl
  have hdone_K : SimplifiedNNLSTerminatesAt V η' K := by
    rw [simplifiedNNLSTerminatesAt_iff, hstate_K, isSimplifiedNNLSDone_iff,
      nnlsDualVec_nnlsSubproblemVec_eq_zero_of_card_eq V _
        (simplifiedNNLSStateAt_linearIndependent V η K) htr.2.2.2.1 η']
    exact fun _ ↦ le_rfl
  have hTerm' : SimplifiedNNLSTerminates V η' :=
    (simplifiedNNLSTerminates_iff _ _).mpr ⟨K, hdone_K⟩
  have hS : simplifiedNNLS V η = (simplifiedNNLSStateAt V η K,
      nnlsSubproblemVec V (simplifiedNNLSStateAt V η K) η) :=
    simplifiedNNLS_eq_of_terminates V η hV.terminates
  have hS' : simplifiedNNLS V η' = (simplifiedNNLSStateAt V η K,
      nnlsSubproblemVec V (simplifiedNNLSStateAt V η K) η') := by
    rw [simplifiedNNLS_eq_of_terminates V η' hTerm',
      simplifiedNNLSSteps_eq_of_first V η' hdone_K hnot_K, hstate_K]
  refine ⟨hTerm', by rw [hS, hS'], by rw [hS, hS'], ?_, ?_⟩
  · rw [hS']; exact nnlsDualVec_nnlsSubproblemVec_eq_zero_of_card_eq V _
      (simplifiedNNLSStateAt_linearIndependent V η K) htr.2.2.2.1 η'
  · rw [hS, hS']; exact sSubproblemVec_diff_norm_le V (simplifiedNNLSStateAt V η K) w wtilde

end ActiveSetStability

section TotalVariationStability

private lemma sEuclidean_norm_le_sum_abs {M : ℕ} (z : Fin M → ℝ) :
    ‖WithLp.toLp 2 z‖ ≤ ∑ m : Fin M, |z m| := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [show ∑ m : Fin M, ‖z m‖ ^ 2 = ∑ m : Fin M, |z m| ^ 2 by simp only [Real.norm_eq_abs]]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private lemma sSum_abs_le_sqrt_mul_norm {M : ℕ} (z : Fin M → ℝ) :
    ∑ m : Fin M, |z m| ≤ Real.sqrt M * ‖WithLp.toLp 2 z‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin M)) (fun _ ↦ 1)
    (fun m ↦ |z m|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [EuclideanSpace.norm_eq]; simpa only [Real.norm_eq_abs] using hcs

private lemma sTvDiffNorm_prune {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w wtilde : Fin M → ℝ) :
    tvDiffNorm (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) =
      tvDiffNorm (discreteMeasure x (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x w)).2)
        (discreteMeasure x (simplifiedNNLS (vandermondeMatrix v x) (momentVec v x wtilde)).2) := by
  rw [tvDiffNorm_def, tvDiffNorm_def]; conv_lhs =>
    rw [Measure.toSignedMeasure_congr (simplifiedNNLSPrune_def v x w),
      Measure.toSignedMeasure_congr (simplifiedNNLSPrune_def v x wtilde)]

/-- Explicit total-variation perturbation radius $\delta_0$ (`thm:muM-perturbation-nnls`). -/
noncomputable def simplifiedNNLSStabilityRadius {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) : ℝ :=
  if N = 0 then 1 else if 0 < tvNorm (discreteMeasure x w) then
    min (1 / 3) (simplifiedNNLSEps (vandermondeMatrix v x) w / (3 * tvNorm (discreteMeasure x w)))
  else 1

/-- Explicit local total-variation Lipschitz constant $C$ (`thm:muM-perturbation-nnls`). -/
noncomputable def simplifiedNNLSStabilityLipConst {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (w : Fin M → ℝ) : ℝ :=
  let V := vandermondeMatrix v x; let P₀ := (simplifiedNNLS V (momentVec v x w)).1
  if 0 < tvNorm (simplifiedNNLSPrune v x w) then
    (Real.sqrt M * ‖(nnlsWeightOp V P₀).toContinuousLinearMap‖ + 1) *
      (3 * tvNorm (discreteMeasure x w)) / tvNorm (simplifiedNNLSPrune v x w)
  else 1

/-- Explicit-constant weight-vector total-variation stability (`thm:muM-perturbation-nnls`). -/
theorem simplifiedNNLS_tv_stability_with_const
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) :
    0 < simplifiedNNLSStabilityRadius v x w ∧ 0 < simplifiedNNLSStabilityLipConst v x w ∧
    ∀ wtilde : Fin M → ℝ, (∀ m, 0 < wtilde m) →
      dTV (discreteMeasure x w) (discreteMeasure x wtilde) < simplifiedNNLSStabilityRadius v x w →
      dTV (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) ≤
        simplifiedNNLSStabilityLipConst v x w *
          dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
  let V := vandermondeMatrix v x; let η := momentVec v x w
  let P₀ := (simplifiedNNLS V η).1; let u := (simplifiedNNLS V η).2
  have hV_eq : Vᵀ *ᵥ w = η := vandermondeMatrix_transpose_mulVec_eq_momentVec v x w
  by_cases hN : N = 0
  · subst hN
    have hzero : ∀ η₀ : Fin 0 → ℝ, (simplifiedNNLS V η₀).2 = 0 := fun η₀ ↦ by
      have hd : SimplifiedNNLSTerminatesAt V η₀ 0 := by
        rw [simplifiedNNLSTerminatesAt_iff, isSimplifiedNNLSDone_iff]
        intro i; rw [nnlsDualVec_apply]; simp
      rw [simplifiedNNLS_eq_of_terminates V η₀ ((simplifiedNNLSTerminates_iff _ _).mpr ⟨0, hd⟩),
        simplifiedNNLSSteps_eq_of_first V η₀ hd (fun _ ↦ (Nat.not_lt_zero _ · |>.elim))]; simp
    have hν0 : tvNorm (simplifiedNNLSPrune v x w) = 0 := by
      rw [simplifiedNNLSPrune_def, hzero η, discreteMeasure_def]; simp [tvNorm_def]
    refine ⟨by simp [simplifiedNNLSStabilityRadius], by simp [simplifiedNNLSStabilityLipConst, hν0],
      fun wtilde _ _ ↦ ?_⟩
    have hsame : simplifiedNNLSPrune v x w = simplifiedNNLSPrune v x wtilde := by
      rw [simplifiedNNLSPrune_def, simplifiedNNLSPrune_def, hzero η, hzero _]
    have hd0 : dTV (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) = 0 := by
      rw [dTV_def, tvDiffNorm_def, Measure.toSignedMeasure_congr hsame, sub_self,
        SignedMeasure.totalVariation_zero]; simp
    rw [hd0]; exact mul_nonneg (by simp [simplifiedNNLSStabilityLipConst, hν0]) (dTV_nonneg _ _)
  · obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (hA.output_card_eq.symm ▸ Nat.pos_of_ne_zero hN)
    have hu_nn :=
      ((isNNLSKKT_def _ _ _).mp (simplifiedNNLS_kkt_of_terminates V η hA.terminates)).1
    have hμ_pos : 0 < tvNorm (discreteMeasure x w) := by
      rw [tvNorm_discreteMeasure x fun m ↦ (hA.weights_pos m).le]
      exact Finset.sum_pos (fun m _ ↦ hA.weights_pos m) ⟨m₀, Finset.mem_univ m₀⟩
    have hν_pos : 0 < tvNorm (simplifiedNNLSPrune v x w) := by
      rw [simplifiedNNLSPrune_def, tvNorm_discreteMeasure x hu_nn]
      exact lt_of_lt_of_le (simplifiedNNLS_pos_on_active_of_terminates V η hA.terminates hm₀)
        (Finset.single_le_sum (fun m _ ↦ hu_nn m) (Finset.mem_univ m₀))
    have houter : SimplifiedNNLSOuterValid V (Vᵀ *ᵥ w) ∅ := hV_eq.symm ▸ hA.outer_valid
    have hε := simplifiedNNLSEps_pos houter
    refine ⟨?_, ?_, fun wtilde hwtilde hd_lt ↦ ?_⟩
    · rw [simplifiedNNLSStabilityRadius]; split_ifs
      exact lt_min (by norm_num) (div_pos hε (mul_pos three_pos hμ_pos))
    · rw [simplifiedNNLSStabilityLipConst]; split_ifs
      exact div_pos (mul_pos (by positivity) (mul_pos three_pos hμ_pos)) hν_pos
    rw [simplifiedNNLSStabilityRadius] at hd_lt; split_ifs at hd_lt
    have htv_w : ∑ m : Fin M, |w m - wtilde m| ≤
        3 * tvNorm (discreteMeasure x w) * dTV (discreteMeasure x w) (discreteMeasure x wtilde) :=
      by rw [← tvDiffNorm_discreteMeasure_of_injective hA.nodes_injective
        (fun m ↦ (hA.weights_pos m).le) (fun m ↦ (hwtilde m).le)]
         exact tvDiffNorm_le_three_mul (isFinitelySupportedMeasure_discreteMeasure x fun m ↦
           (hA.weights_pos m).le) (isFinitelySupportedMeasure_discreteMeasure x fun m ↦
           (hwtilde m).le) (lt_of_lt_of_le hd_lt (min_le_left _ _))
    have hnorm_w : ‖WithLp.toLp 2 (wtilde - w)‖ ≤
        3 * tvNorm (discreteMeasure x w) * dTV (discreteMeasure x w) (discreteMeasure x wtilde) :=
      (sEuclidean_norm_le_sum_abs _).trans
        ((Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _).trans_le htv_w)
    have hnorm_lt : ‖WithLp.toLp 2 (wtilde - w)‖ < simplifiedNNLSEps V w :=
      lt_of_le_of_lt hnorm_w ((lt_div_iff₀' (mul_pos three_pos hμ_pos)).mp
        (lt_of_lt_of_le hd_lt (min_le_right _ _)))
    obtain ⟨hTerm', _, _, _, hlip⟩ := simplifiedNNLS_activeSet_stable houter wtilde hnorm_lt
    have hVt : Vᵀ *ᵥ wtilde = momentVec v x wtilde :=
      vandermondeMatrix_transpose_mulVec_eq_momentVec v x wtilde
    have hlip' : ‖WithLp.toLp 2 ((simplifiedNNLS V (momentVec v x wtilde)).2 - u)‖ ≤
        ‖(nnlsWeightOp V P₀).toContinuousLinearMap‖ * ‖WithLp.toLp 2 (wtilde - w)‖ := by
      simpa only [hV_eq, hVt, u, P₀] using hlip
    have htv_u : tvDiffNorm (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) ≤
        (Real.sqrt M * ‖(nnlsWeightOp V P₀).toContinuousLinearMap‖ + 1) *
          (3 * tvNorm (discreteMeasure x w)) *
          dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
      rw [sTvDiffNorm_prune, tvDiffNorm_discreteMeasure_of_injective hA.nodes_injective hu_nn
        ((isNNLSKKT_def _ _ _).mp (simplifiedNNLS_kkt_of_terminates V _ (hVt ▸ hTerm'))).1]
      change ∑ m : Fin M, |u m - (simplifiedNNLS V (momentVec v x wtilde)).2 m| ≤ _
      rw [Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _]
      have h1 := sSum_abs_le_sqrt_mul_norm ((simplifiedNNLS V (momentVec v x wtilde)).2 - u)
      have h2 : Real.sqrt M *
          ‖WithLp.toLp 2 ((simplifiedNNLS V (momentVec v x wtilde)).2 - u)‖ ≤
          Real.sqrt M * ‖(nnlsWeightOp V P₀).toContinuousLinearMap‖ *
            (3 * tvNorm (discreteMeasure x w) *
              dTV (discreteMeasure x w) (discreteMeasure x wtilde)) :=
        (mul_le_mul_of_nonneg_left hlip' (Real.sqrt_nonneg _)).trans <|
          (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hnorm_w (by positivity))
      have h3 : 0 ≤ 3 * tvNorm (discreteMeasure x w) *
          dTV (discreteMeasure x w) (discreteMeasure x wtilde) :=
        mul_nonneg (by positivity) (dTV_nonneg _ _)
      exact (h1.trans h2).trans <| by
        calc
          _ ≤ Real.sqrt M * ‖(nnlsWeightOp V P₀).toContinuousLinearMap‖ *
                (3 * tvNorm (discreteMeasure x w) *
                  dTV (discreteMeasure x w) (discreteMeasure x wtilde)) +
              3 * tvNorm (discreteMeasure x w) *
                dTV (discreteMeasure x w) (discreteMeasure x wtilde) :=
            le_add_of_le_of_nonneg le_rfl h3
          _ = _ := by ring
    have hden : 0 < tvNorm (simplifiedNNLSPrune v x w) +
        tvNorm (simplifiedNNLSPrune v x wtilde) :=
      lt_of_lt_of_le hν_pos (le_add_of_nonneg_right (tvNorm_nonneg _))
    rw [dTV_eq_div hden, simplifiedNNLSStabilityLipConst]; split_ifs
    exact ((div_le_div_of_nonneg_left (tvDiffNorm_nonneg _ _) hν_pos
      (le_add_of_nonneg_right (tvNorm_nonneg _))).trans
      (div_le_div_of_nonneg_right htv_u hν_pos.le)).trans_eq (by ring)

/-- Weight-vector total-variation stability of Simplified Lawson-Hanson NNLS pruning. -/
theorem simplifiedNNLS_tv_stability_weights
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) :
    ∃ δ₀ > 0, ∃ C > 0, ∀ wtilde : Fin M → ℝ, (∀ m, 0 < wtilde m) →
      dTV (discreteMeasure x w) (discreteMeasure x wtilde) < δ₀ →
      dTV (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) ≤
        C * dTV (discreteMeasure x w) (discreteMeasure x wtilde) :=
  let ⟨hδ, hC, h⟩ := simplifiedNNLS_tv_stability_with_const hA; ⟨_, hδ, _, hC, h⟩

/-- Measure-level total-variation stability of Simplified Lawson-Hanson NNLS pruning
(`thm:muM-perturbation-nnls`, `supp_content.tex:105-111`). -/
theorem simplifiedNNLS_tv_stability
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {w : Fin M → ℝ}
    (hA : SimplifiedNNLSAssumptions v x w) :
    ∃ δ₀ > 0, ∃ C > 0, ∀ (μtilde : Measure X) [IsFiniteMeasure μtilde],
      μtilde ∈ nnlsPerturbations (discreteMeasure x w) → dTV (discreteMeasure x w) μtilde < δ₀ →
      dTV (simplifiedNNLSPrune v x w)
          (simplifiedNNLSPrune v x (fun m ↦ μtilde.real {x m})) ≤
        C * dTV (discreteMeasure x w) μtilde := by
  obtain ⟨δ₀, hδ₀, C, hC, hstab⟩ := simplifiedNNLS_tv_stability_weights hA
  refine ⟨δ₀, hδ₀, C, hC, fun μtilde _ hmem hd_lt ↦ ?_⟩
  obtain ⟨hw_pos, hμ_eq⟩ := eq_discreteMeasure_of_mem_nnlsPerturbations
    hA.nodes_injective hA.weights_pos hmem
  have hd_eq : dTV (discreteMeasure x w) μtilde =
      dTV (discreteMeasure x w) (discreteMeasure x (fun m ↦ μtilde.real {x m})) := by
    have hcongr : ∀ (ν : Measure X) [IsFiniteMeasure ν], μtilde = ν →
        dTV (discreteMeasure x w) μtilde = dTV (discreteMeasure x w) ν := by
      rintro ν _ rfl; rfl
    exact hcongr _ hμ_eq
  rw [hd_eq] at hd_lt ⊢; exact hstab (fun m ↦ μtilde.real {x m}) hw_pos hd_lt

end TotalVariationStability

section NonVacuityWitness

private lemma sWitness_facts :
    let v : Fin 2 → ℝ → ℝ := ![(fun _ ↦ 1), (fun t ↦ t)]
    let x : Fin 3 → ℝ := ![0, 1, 2]; let w : Fin 3 → ℝ := ![1, 1, 2]
    let V := vandermondeMatrix v x; let η := momentVec v x w
    let P2 : Finset (Fin 3) := insert 0 {2}
    SimplifiedNNLSAssumptions v x w ∧ LinearIndependent ℝ (fun p : P2 ↦ V p.1) ∧
    P2.card = 2 ∧ (simplifiedNNLS V η).1 = P2 ∧ (simplifiedNNLS V η).2 2 = 5 / 2 := by
  intro v x w V η P2
  have hx_inj : Function.Injective x := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [x] at h)
  have hw_pos : ∀ m : Fin 3, 0 < w m := fun m ↦ by fin_cases m <;> norm_num [w]
  have hη : η 0 = 4 ∧ η 1 = 5 := by
    constructor <;> simp [η, momentVec_apply, Fin.sum_univ_three, v, x, w] <;> norm_num
  have hV : V 0 0 = 1 ∧ V 0 1 = 0 ∧ V 1 0 = 1 ∧ V 1 1 = 1 ∧ V 2 0 = 1 ∧ V 2 1 = 2 := by
    simp [V, vandermondeMatrix_apply, v, x]
  have hd0 : ∀ i : Fin 3, nnlsDualVec V η (nnlsSubproblemVec V ∅ η) i =
      (![(4 : ℝ), 9, 14] : Fin 3 → ℝ) i := fun i ↦ by
    rw [nnlsSubproblemVec_empty, nnlsDualVec_apply]
    fin_cases i <;> simp [Fin.sum_univ_two, Matrix.mulVec_zero, hη.1, hη.2, hV] <;> norm_num
  let P1 : Finset (Fin 3) := {2}
  have hs1_0 := nnlsSubproblemVec_outside V P1 η (by decide : (0 : Fin 3) ∉ P1)
  have hs1_1 := nnlsSubproblemVec_outside V P1 η (by decide : (1 : Fin 3) ∉ P1)
  have hs1_2 : nnlsSubproblemVec V P1 η 2 = 14 / 5 := by
    have h0 := nnlsDualVec_nnlsSubproblemVec_eq_zero V P1 η (by decide : (2 : Fin 3) ∈ P1)
    rw [nnlsDualVec_apply] at h0; simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_three, hs1_0, hs1_1, hη.1, hη.2, hV] at h0
    linarith only [h0]
  have hpos1 : ∀ i ∈ P1, 0 < nnlsSubproblemVec V P1 η i := fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi, hs1_2]; norm_num
  have hd1 : ∀ i : Fin 3, nnlsDualVec V η (nnlsSubproblemVec V P1 η) i =
      (![(6 / 5 : ℝ), 3 / 5, 0] : Fin 3 → ℝ) i := fun i ↦ by
    rw [nnlsDualVec_apply]; fin_cases i <;> simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_three, hs1_0, hs1_1, hs1_2, hη.1, hη.2, hV] <;>
      norm_num
  have hP2_card : P2.card = 2 := by decide
  have hLI2 : LinearIndependent ℝ (fun p : P2 ↦ V p.1) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hsum : ∀ n : Fin 2, ∑ p : P2, c p * V p.1 n =
        c ⟨0, by decide⟩ * V 0 n + c ⟨2, by decide⟩ * V 2 n := fun n ↦ by
      rw [show (Finset.univ : Finset P2) = {⟨0, by decide⟩, ⟨2, by decide⟩} by decide,
        Finset.sum_pair (by decide)]
    rw [hsum 0, hV.1, hV.2.2.2.2.1] at h0; rw [hsum 1, hV.2.1, hV.2.2.2.2.2] at h1
    have hc2 : c ⟨2, by decide⟩ = 0 := by linarith only [h1]
    have hc0 : c ⟨0, by decide⟩ = 0 := by linarith only [h0, hc2]
    intro ⟨i, hi⟩; fin_cases i <;> [exact hc0; exact absurd hi (by decide); exact hc2]
  have hs2_1 := nnlsSubproblemVec_outside V P2 η (by decide : (1 : Fin 3) ∉ P2)
  have hs2_02 : nnlsSubproblemVec V P2 η 0 = 3 / 2 ∧ nnlsSubproblemVec V P2 η 2 = 5 / 2 := by
    have hm := mulVec_nnlsSubproblemVec_eq_of_card_eq V P2 hLI2 hP2_card η
    have h0 := congrFun hm 0; have h1 := congrFun hm 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three, hs2_1,
      hη.1, hη.2, hV] at h0 h1; exact ⟨by linarith only [h0, h1], by linarith only [h1]⟩
  have hpos2 : ∀ i ∈ P2, 0 < nnlsSubproblemVec V P2 η i := fun i hi ↦ by
    fin_cases i
    · change 0 < nnlsSubproblemVec V P2 η 0; rw [hs2_02.1]; norm_num
    · exact absurd hi (by decide)
    · change 0 < nnlsSubproblemVec V P2 η 2; rw [hs2_02.2]; norm_num
  have hd2_le : ∀ i : Fin 3, nnlsDualVec V η (nnlsSubproblemVec V P2 η) i ≤ 0 := fun i ↦ by
    rw [nnlsDualVec_nnlsSubproblemVec_eq_zero_of_card_eq V P2 hLI2 hP2_card η]; exact le_rfl
  have hd0_u : ∀ j ≠ (2 : Fin 3), nnlsDualVec V η (nnlsSubproblemVec V ∅ η) j <
      nnlsDualVec V η (nnlsSubproblemVec V ∅ η) 2 := fun j hj ↦ by
    rw [hd0 j, hd0 2]; fin_cases j <;> simp at hj ⊢ <;> norm_num
  have hd1_u : ∀ j ≠ (0 : Fin 3), nnlsDualVec V η (nnlsSubproblemVec V P1 η) j <
      nnlsDualVec V η (nnlsSubproblemVec V P1 η) 0 := fun j hj ↦ by
    rw [hd1 j, hd1 0]; fin_cases j <;> simp at hj ⊢; norm_num
  have hA : SimplifiedNNLSAssumptions v x w := by
    refine ⟨hx_inj, hw_pos, .step ∅ 2 (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (by rw [hd0 2]; norm_num) hd0_u (.done P1 _ hpos1) ?_⟩
    change SimplifiedNNLSOuterValid V η (simplifiedNNLSInnerLoop V η P1 _).1
    rw [simplifiedNNLSInnerLoop_eq_self_of_pos V η P1 _ hpos1]
    refine .step P1 0 hpos1 (by rw [hd1 0]; norm_num) hd1_u (.done P2 _ hpos2) ?_
    change SimplifiedNNLSOuterValid V η (simplifiedNNLSInnerLoop V η P2 _).1
    rw [simplifiedNNLSInnerLoop_eq_self_of_pos V η P2 _ hpos2]; exact .done P2 hpos2 hd2_le hP2_card
  have hst1 : simplifiedNNLSStateAt V η 1 = P1 := by
    rw [simplifiedNNLSStateAt_succ, simplifiedNNLSStateAt_zero,
      simplifiedNNLSOuterStep_eq_of_unique V η ∅ (m := 2) (by rw [hd0 2]; norm_num) hd0_u]
    exact congrArg Prod.fst (simplifiedNNLSInnerLoop_eq_self_of_pos V η P1 _ hpos1)
  have hst2 : simplifiedNNLSStateAt V η 2 = P2 := by
    rw [simplifiedNNLSStateAt_succ, hst1,
      simplifiedNNLSOuterStep_eq_of_unique V η P1 (m := 0) (by rw [hd1 0]; norm_num) hd1_u]
    exact congrArg Prod.fst (simplifiedNNLSInnerLoop_eq_self_of_pos V η P2 _ hpos2)
  have hK : simplifiedNNLSSteps V η = 2 := by
    refine simplifiedNNLSSteps_eq_of_first V η
      (by rw [simplifiedNNLSTerminatesAt_iff, hst2, isSimplifiedNNLSDone_iff]; exact hd2_le)
      fun j hj ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h0 | rfl
    · intro h
      rw [Nat.lt_one_iff.mp h0, simplifiedNNLSTerminatesAt_iff,
        simplifiedNNLSStateAt_zero, isSimplifiedNNLSDone_iff] at h
      have := h 2; rw [hd0 2] at this; norm_num at this
    · intro h
      rw [simplifiedNNLSTerminatesAt_iff, hst1, isSimplifiedNNLSDone_iff] at h
      have := h 0; rw [hd1 0] at this; norm_num at this
  have hP0 : (simplifiedNNLS V η).1 = P2 := by
    rw [simplifiedNNLS_eq_of_terminates V η hA.terminates, hK, hst2]
  exact ⟨hA, hLI2, hP2_card, hP0,
    by rw [simplifiedNNLS_snd_eq_of_terminates V η hA.terminates, hP0]; exact hs2_02.2⟩

/-- Concrete $M = 3$, $N = 2$ non-vacuity witness for `SimplifiedNNLSAssumptions`. -/
theorem simplifiedNNLSAssumptions_witness : SimplifiedNNLSAssumptions
    (![(fun _ : ℝ ↦ (1 : ℝ)), (fun t : ℝ ↦ t)] : Fin 2 → ℝ → ℝ)
    (![(0 : ℝ), 1, 2] : Fin 3 → ℝ) (![(1 : ℝ), 1, 2] : Fin 3 → ℝ) := sWitness_facts.1

/-- Concrete joint non-vacuity and strict perturbation witness for Simplified NNLS stability
(`thm:muM-perturbation-nnls`) on $M = 3$, $N = 2$. -/
theorem simplifiedNNLS_stability_joint_witness :
    let v : Fin 2 → ℝ → ℝ := ![(fun _ ↦ 1), (fun t ↦ t)]
    let x : Fin 3 → ℝ := ![0, 1, 2]; let w : Fin 3 → ℝ := ![1, 1, 2]
    ∃ _ : SimplifiedNNLSAssumptions v x w,
      0 < simplifiedNNLSStabilityRadius v x w ∧ 0 < simplifiedNNLSStabilityLipConst v x w ∧
      ∃ wtilde : Fin 3 → ℝ, (∀ m, 0 < wtilde m) ∧
        dTV (discreteMeasure x w) (discreteMeasure x wtilde) <
          simplifiedNNLSStabilityRadius v x w ∧
        0 < dTV (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) ∧
        dTV (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) ≤
          simplifiedNNLSStabilityLipConst v x w *
            dTV (discreteMeasure x w) (discreteMeasure x wtilde) := by
  intro v x w; obtain ⟨hA, hLI2, hP2_card, hP0, hu2⟩ := sWitness_facts
  obtain ⟨hδ₀, hC, hstab⟩ := simplifiedNNLS_tv_stability_with_const hA
  let δ := 4 * simplifiedNNLSStabilityRadius v x w; have hδ : 0 < δ := mul_pos (by norm_num) hδ₀
  let wtilde : Fin 3 → ℝ := ![1, 1, 2 + δ]
  have hwtilde : ∀ m : Fin 3, 0 < wtilde m := fun m ↦ by
    fin_cases m <;> [exact zero_lt_one; exact zero_lt_one; (dsimp [wtilde]; linarith only [hδ])]
  have hμ : tvNorm (discreteMeasure x w) = 4 := by
    rw [tvNorm_discreteMeasure x fun m ↦ (hA.weights_pos m).le]; simp [Fin.sum_univ_three]; norm_num
  have hμt : tvNorm (discreteMeasure x wtilde) = 4 + δ := by
    rw [tvNorm_discreteMeasure x fun m ↦ (hwtilde m).le]; simp [Fin.sum_univ_three, wtilde]; ring
  have hdiff : tvDiffNorm (discreteMeasure x w) (discreteMeasure x wtilde) = δ := by
    rw [tvDiffNorm_discreteMeasure_of_injective hA.nodes_injective
      (fun m ↦ (hA.weights_pos m).le) (fun m ↦ (hwtilde m).le)]
    simp [Fin.sum_univ_three, wtilde, abs_of_pos hδ]
  have hd_lt : dTV (discreteMeasure x w) (discreteMeasure x wtilde) <
      simplifiedNNLSStabilityRadius v x w := by
    have hden : 0 < tvNorm (discreteMeasure x w) + tvNorm (discreteMeasure x wtilde) := by
      rw [hμ, hμt]; linarith only [hδ]
    rw [dTV_eq_div hden, hdiff, hμ, hμt]
    calc
      δ / (4 + (4 + δ)) < δ / 4 := div_lt_div_of_pos_left hδ (by norm_num) (by linarith only [hδ])
      _ = simplifiedNNLSStabilityRadius v x w := by dsimp [δ]; ring
  let V := vandermondeMatrix v x; let η := momentVec v x w
  have hV_eq : Vᵀ *ᵥ w = η := vandermondeMatrix_transpose_mulVec_eq_momentVec v x w
  have houter : SimplifiedNNLSOuterValid V (Vᵀ *ᵥ w) ∅ := hV_eq.symm ▸ hA.outer_valid
  have hnorm_lt : ‖WithLp.toLp 2 (wtilde - w)‖ < simplifiedNNLSEps V w := by
    have hnw : ‖WithLp.toLp 2 (wtilde - w)‖ = δ := by
      rw [EuclideanSpace.norm_eq, show ∑ m : Fin 3, ‖(wtilde - w) m‖ ^ 2 = δ ^ 2 by
        simp [Fin.sum_univ_three, w, wtilde, Real.norm_eq_abs], Real.sqrt_sq hδ.le]
    have hrad : simplifiedNNLSStabilityRadius v x w ≤ simplifiedNNLSEps V w / 12 := by
      rw [simplifiedNNLSStabilityRadius, hμ]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte,
        show (0 : ℝ) < 4 by norm_num, V]
      simp only [show (3 : ℝ) * 4 = 12 by norm_num]; exact min_le_right _ _
    rw [hnw]; have h1 : δ ≤ simplifiedNNLSEps V w / 3 := by dsimp [δ]; linarith only [hrad]
    linarith only [h1, simplifiedNNLSEps_pos houter]
  obtain ⟨hTerm', _, h2, _, _⟩ := simplifiedNNLS_activeSet_stable houter wtilde hnorm_lt
  have hVt : Vᵀ *ᵥ wtilde = momentVec v x wtilde :=
    vandermondeMatrix_transpose_mulVec_eq_momentVec v x wtilde
  have hu2' : (simplifiedNNLS V (momentVec v x wtilde)).2 2 = 5 / 2 + δ := by
    have hm1 := congrFun (mulVec_nnlsSubproblemVec_eq_of_card_eq V (insert 0 {2})
      hLI2 hP2_card (momentVec v x wtilde)) 1
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, momentVec_apply,
      Fin.sum_univ_three, V, vandermondeMatrix_apply, v, x, wtilde] at hm1
    rw [hV_eq, hVt, hP0] at h2; rw [h2]; linarith only [hm1]
  have hu_nn :=
    ((isNNLSKKT_def _ _ _).mp (simplifiedNNLS_kkt_of_terminates V η hA.terminates)).1
  have hdp : 0 < tvDiffNorm (simplifiedNNLSPrune v x w) (simplifiedNNLSPrune v x wtilde) := by
    rw [sTvDiffNorm_prune, tvDiffNorm_discreteMeasure_of_injective hA.nodes_injective hu_nn
      ((isNNLSKKT_def _ _ _).mp (simplifiedNNLS_kkt_of_terminates V _ (hVt ▸ hTerm'))).1]
    have h2p : 0 < |(simplifiedNNLS V η).2 2 - (simplifiedNNLS V (momentVec v x wtilde)).2 2| := by
      rw [hu2, hu2', show (5 / 2 : ℝ) - (5 / 2 + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hδ
    exact lt_of_lt_of_le h2p (Finset.single_le_sum (f := fun m ↦
      |(simplifiedNNLS V η).2 m - (simplifiedNNLS V (momentVec v x wtilde)).2 m|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ 2))
  have hν : 0 < tvNorm (simplifiedNNLSPrune v x w) + tvNorm (simplifiedNNLSPrune v x wtilde) := by
    rw [simplifiedNNLSPrune_def, tvNorm_discreteMeasure x hu_nn]
    have hpos := lt_of_lt_of_le (simplifiedNNLS_pos_on_active_of_terminates V η hA.terminates
      (hP0 ▸ by decide : (2 : Fin 3) ∈ (simplifiedNNLS V η).1))
      (Finset.single_le_sum (fun m _ ↦ hu_nn m) (Finset.mem_univ 2))
    linarith only [hpos, tvNorm_nonneg (simplifiedNNLSPrune v x wtilde)]
  exact ⟨hA, hδ₀, hC, wtilde, hwtilde, hd_lt,
    by rw [dTV_eq_div hν]; exact div_pos hdp hν, hstab wtilde hwtilde hd_lt⟩

end NonVacuityWitness

end Papers.arxiv_2510_14916
