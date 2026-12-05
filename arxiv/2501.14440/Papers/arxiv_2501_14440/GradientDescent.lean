module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhiraj Patel, Anton Savostianov, Michael T.
   Schaub, "Convergence of gradient based training for linear Graph Neural Networks",
   arXiv:2501.14440 (v1), https://arxiv.org/abs/2501.14440. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14440.MatrixPreliminaries

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import PaperLib.Optimization.FirstOrder.LocalPLBall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Discrete-Time Gradient Descent Convergence and Iteration Complexity

Formalization of Section 5 of *Convergence of gradient based training
for linear Graph Neural Networks* (`arXiv:2501.14440v1`):

1. **Ball local Polyak–Łojasiewicz inequality**: On the closed Euclidean ball of radius
   `initRadius W₀` around `weightsVecEquiv H d W₀`, every layer `W j.succ` (`2 ≤ j + 2 ≤ H + 1`)
   remains full rank with `minSingularValue (W j.succ) ≥ minSingularValue (W₀ j.succ) / 2`, so the
   relative loss `relativeLoss X S ι Y` satisfies the local PŁ bound with constant
   `α = initBeta W₀ / m * smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2`.
2. **Gradient descent convergence (`gradDescent_convergence`)**: Under sufficiently small stepsize
   `η ∈ Set.Ioo 0 η₀`, iterates `gradDescentIter X S ι Y η W₀` remain in the closed ball of
   radius `initRadius W₀`, decay geometrically at rate `1 - α * η / 2`, drive `trainingLoss` to
   `optimalTrainingLoss`, and converge geometrically to a global minimizer `WStar`.
3. **Iteration complexity (`relativeLoss_lt_of_log_lt`, `gradDescent_iter_complexity`)**:
   Logarithmic bound on the number of iterations needed to guarantee `relativeLoss < ε` for any
   `ε > 0`.
4. **Intended-domain witness (`gradDescent_convergence_witness`)**: Joint verification of all
   hypotheses on a 3-node path graph with self-loop shift operator, 2 hidden layers,
   rank-deficient projected feature matrix, and positive initial relative loss.

## Main declarations

- `Papers.arxiv_2501_14440.gradDescent_convergence`
- `Papers.arxiv_2501_14440.gradDescent_convergence_of_zero_first_layer`
- `Papers.arxiv_2501_14440.relativeLoss_lt_of_log_lt`
- `Papers.arxiv_2501_14440.gradDescent_iter_complexity`
- `Papers.arxiv_2501_14440.gradDescent_convergence_witness`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`):
- Section 5 (`\label{sec:grad_desc}`, lines 682–787): Theorem 5.1: `gradDescent_convergence`.
- Section 5 (lines 793–795): Remark 5.2: `relativeLoss_lt_of_log_lt`,
  `gradDescent_iter_complexity`.
-/

public section

namespace Papers.arxiv_2501_14440

open Matrix Filter
open scoped InnerProductSpace Topology

/-! ### 1. Ball Local Polyak–Łojasiewicz Inequality and Iterate Coupling -/

section LocalPLHelpers

private lemma isFullRank_transpose {m n : Type*} [Fintype m] [Fintype n] {P : Matrix m n ℝ}
    (hP : IsFullRank P) : IsFullRank Pᵀ := by
  rw [isFullRank_iff] at hP ⊢
  rw [Matrix.rank_transpose, hP, min_comm]

private lemma minSingularValue_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (P : Matrix m n ℝ) :
    minSingularValue Pᵀ = minSingularValue P := by
  rw [minSingularValue_def, minSingularValue_def, min_comm, Matrix.singularValue_transpose]

private lemma minSingularValue_pos_of_isFullRank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {P : Matrix m n ℝ} (hP : IsFullRank P)
    (hpos : 0 < min (Fintype.card m) (Fintype.card n)) :
    0 < minSingularValue P := by
  rw [isFullRank_iff] at hP
  rw [minSingularValue_def, Matrix.singularValue_pos_iff, hP]
  exact Nat.sub_lt hpos Nat.one_pos

private lemma minSingularValue_layer_pos {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : IsNonIncreasingHidden d) (hd_last : 0 < d (Fin.last (H + 1)))
    {W₀ : Weights H d} (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ)) (j : Fin H) :
    0 < minSingularValue (W₀ j.succ) := by
  have h1 : d (Fin.last (H + 1)) ≤ d j.succ.succ :=
    (isNonIncreasingHidden_iff_forall_le.mp hd) j.succ.succ (Fin.last (H + 1))
      (by simp) (Fin.le_last _)
  have h2 : d j.succ.succ ≤ d j.succ.castSucc := isNonIncreasingHidden_iff.mp hd j
  have hmin : 0 < min (Fintype.card (Fin (d j.succ.succ)))
      (Fintype.card (Fin (d j.succ.castSucc))) := by
    simp only [Fintype.card_fin]; omega
  exact minSingularValue_pos_of_isFullRank (hW₀_full j) hmin

private lemma initRadius_pos {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ}
    (hd : IsNonIncreasingHidden d) (hd_last : 0 < d (Fin.last (H + 1)))
    {W₀ : Weights H d} (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ)) :
    0 < initRadius W₀ := by
  rw [initRadius_def]
  split_ifs
  exact (Finset.lt_inf'_iff _).mpr fun j _ ↦
    half_pos (minSingularValue_layer_pos hd hd_last hW₀_full j)

private lemma initBeta_pos {H : ℕ} {d : Fin (H + 2) → ℕ} (hd : IsNonIncreasingHidden d)
    (hd_last : 0 < d (Fin.last (H + 1))) {W₀ : Weights H d}
    (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ)) :
    0 < initBeta W₀ := by
  rw [initBeta_def]
  exact mul_pos (by positivity) (Finset.prod_pos fun j _ ↦
    sq_pos_of_pos (minSingularValue_layer_pos hd hd_last hW₀_full j))

private lemma matrixFrobNorm_layer_sub_le {H : ℕ} {d : Fin (H + 2) → ℕ}
    {W W₀ : Weights H d} {r : ℝ} (hr : 0 ≤ r)
    (hw : weightsVecEquiv H d W ∈ Metric.closedBall (weightsVecEquiv H d W₀) r)
    (ℓ : Fin (H + 1)) :
    Matrix.matrixFrobNorm (W ℓ - W₀ ℓ) ≤ r := by
  have hdist : ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hsq : Matrix.matrixFrobNorm (W ℓ - W₀ ℓ) ^ 2 ≤ r ^ 2 := by
    calc Matrix.matrixFrobNorm (W ℓ - W₀ ℓ) ^ 2
        = Matrix.matrixFrobNorm ((W - W₀) ℓ) ^ 2 := rfl
      _ ≤ ∑ j : Fin (H + 1), Matrix.matrixFrobNorm ((W - W₀) j) ^ 2 :=
            Finset.single_le_sum
              (f := fun j : Fin (H + 1) ↦ Matrix.matrixFrobNorm ((W - W₀) j) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      _ = ‖weightsVecEquiv H d (W - W₀)‖ ^ 2 := (norm_weightsVecEquiv_sq (W - W₀)).symm
      _ = ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ ^ 2 := by rw [map_sub]
      _ ≤ r ^ 2 := by nlinarith [norm_nonneg (weightsVecEquiv H d W - weightsVecEquiv H d W₀)]
  exact le_of_sq_le_sq hsq hr

private lemma suffixWeightProduct_last_castSucc {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : Weights H d) :
    suffixWeightProduct W (Fin.last H).castSucc = W (Fin.last H) := by
  ext i j
  rw [suffixWeightProduct_castSucc, Matrix.mul_apply]
  have h1 : ∀ b : Fin (d (Fin.last H).succ),
      suffixWeightProduct W (Fin.last H).succ i b =
        if (i : ℕ) = (b : ℕ) then 1 else 0 := fun b ↦ by
    change suffixWeightProduct W (Fin.last (H + 1)) i b = _
    rw [suffixWeightProduct_last]; simp [Matrix.one_apply, Fin.ext_iff]
  simp_rw [h1, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨i.1, i.2⟩]
  · simp
  · intro b _ hb; simp [show (i : ℕ) ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)]
  · simp

private lemma layer_bound_cast {H : ℕ} {d : Fin (H + 2) → ℕ} (W W₀ : Weights H d)
    {a b : Fin (H + 1)} (hab : a = b)
    (h : IsFullRank (W a)ᵀ ∧ minSingularValue (W₀ a) / 2 ≤ minSingularValue (W a)ᵀ) :
    IsFullRank (W b)ᵀ ∧ minSingularValue (W₀ a) / 2 ≤ minSingularValue (W b)ᵀ := by
  subst hab; exact h

private lemma suffix_goal_congr {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (b : ℝ) {k₁ k₂ : Fin (H + 2)} (hk : k₁ = k₂)
    (h : IsFullRank (suffixWeightProduct W k₂)ᵀ ∧
      b ≤ minSingularValue (suffixWeightProduct W k₂)ᵀ) :
    IsFullRank (suffixWeightProduct W k₁)ᵀ ∧
      b ≤ minSingularValue (suffixWeightProduct W k₁)ᵀ := by
  subst hk; exact h

private lemma minSingularValue_suffixWeightProduct_transpose_ge {H : ℕ} (hH : 0 < H)
    {d : Fin (H + 2) → ℕ} (hd : IsNonIncreasingHidden d) (hd_last : 0 < d (Fin.last (H + 1)))
    {W₀ : Weights H d} (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ))
    {w : WeightVec H d}
    (hw : w ∈ Metric.closedBall (weightsVecEquiv H d W₀) (initRadius W₀)) :
    let W := (weightsVecEquiv H d).symm w
    IsFullRank (suffixWeightProduct W 1)ᵀ ∧
      ∏ j : Fin H, (minSingularValue (W₀ j.succ) / 2) ≤
        minSingularValue (suffixWeightProduct W 1)ᵀ := by
  intro W
  have hr : 0 < initRadius W₀ := initRadius_pos hH hd hd_last hW₀_full
  have hw' : weightsVecEquiv H d W ∈
      Metric.closedBall (weightsVecEquiv H d W₀) (initRadius W₀) := by
    simpa [W] using hw
  have hlayer : ∀ j : Fin H,
      IsFullRank (W j.succ)ᵀ ∧
        minSingularValue (W₀ j.succ) / 2 ≤ minSingularValue (W j.succ)ᵀ := fun j ↦ by
    have hσ₀ : 0 < minSingularValue (W₀ j.succ) :=
      minSingularValue_layer_pos hd hd_last hW₀_full j
    have hrad_le : initRadius W₀ ≤ minSingularValue (W₀ j.succ) / 2 := by
      rw [initRadius_def]; split_ifs; exact Finset.inf'_le _ (Finset.mem_univ j)
    have hfrob_le : Matrix.matrixFrobNorm (W j.succ - W₀ j.succ) ≤
        minSingularValue (W₀ j.succ) / 2 :=
      (matrixFrobNorm_layer_sub_le hr.le hw' j.succ).trans hrad_le
    have hlt : Matrix.matrixFrobNorm (W j.succ - W₀ j.succ) < minSingularValue (W₀ j.succ) :=
      lt_of_le_of_lt hfrob_le (half_lt_self hσ₀)
    have hpert := isFullRank_of_matrixFrobNorm_sub_lt hlt
    rw [add_sub_cancel] at hpert
    refine ⟨isFullRank_transpose hpert.1, ?_⟩
    rw [minSingularValue_transpose]; linarith [hpert.2]
  have hind : ∀ t : ℕ, 1 ≤ t → t ≤ H → ∀ k : Fin (H + 2), (k : ℕ) = H + 1 - t →
      IsFullRank (suffixWeightProduct W k)ᵀ ∧
        ∏ j ∈ Finset.univ.filter (fun j : Fin H ↦ H - t ≤ (j : ℕ)),
            (minSingularValue (W₀ j.succ) / 2) ≤
          minSingularValue (suffixWeightProduct W k)ᵀ := by
    intro t
    induction t with
    | zero => intro ht1; omega
    | succ t ih =>
      intro _ htH k hk
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · let j₀ : Fin H := ⟨H - 1, by omega⟩
        have hk_eq : k = (Fin.last H).castSucc := Fin.ext (by simp [hk])
        have hj₀ : j₀.succ = Fin.last H := Fin.ext (by simp [j₀]; omega)
        have hfilt : Finset.univ.filter (fun j : Fin H ↦ H - 1 ≤ (j : ℕ)) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, j₀]
          omega
        refine suffix_goal_congr W _ hk_eq ?_
        rw [suffixWeightProduct_last_castSucc, hfilt, Finset.prod_singleton]
        exact layer_bound_cast W W₀ hj₀ (hlayer j₀)
      · let j₀ : Fin H := ⟨H - (t + 1), by omega⟩
        have hk_eq : k = j₀.succ.castSucc := Fin.ext (by simp [j₀, hk]; omega)
        have ih' := ih ht_pos (by omega) j₀.succ.succ (by simp [j₀]; omega)
        have hmp : Fintype.card (Fin (d j₀.succ.succ)) ≤
            Fintype.card (Fin (d j₀.succ.castSucc)) := by
          simp only [Fintype.card_fin]; exact isNonIncreasingHidden_iff.mp hd j₀
        have hpn : Fintype.card (Fin (d (Fin.last (H + 1)))) ≤
            Fintype.card (Fin (d j₀.succ.succ)) := by
          simp only [Fintype.card_fin]
          exact (isNonIncreasingHidden_iff_forall_le.mp hd) j₀.succ.succ (Fin.last (H + 1))
            (by simp) (Fin.le_last _)
        have hmul := minSingularValue_mul_ge hmp hpn (hlayer j₀).1 ih'.1
        have hfilt : Finset.univ.filter (fun j : Fin H ↦ H - (t + 1) ≤ (j : ℕ)) =
            insert j₀ (Finset.univ.filter (fun j : Fin H ↦ H - t ≤ (j : ℕ))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]
          omega
        have hj₀_nm : j₀ ∉ Finset.univ.filter (fun j : Fin H ↦ H - t ≤ (j : ℕ)) := by
          simp [j₀]; omega
        refine suffix_goal_congr W _ hk_eq ?_
        rw [suffixWeightProduct_castSucc, Matrix.transpose_mul, hfilt, Finset.prod_insert hj₀_nm]
        refine ⟨hmul.1, le_trans ?_ hmul.2⟩
        have hnn : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin H ↦ H - t ≤ (j : ℕ)),
            (minSingularValue (W₀ j.succ) / 2) :=
          Finset.prod_nonneg fun j _ ↦
            half_pos (minSingularValue_layer_pos hd hd_last hW₀_full j) |>.le
        have hW_nn : 0 ≤ minSingularValue (W j₀.succ)ᵀ := by
          rw [minSingularValue_transpose, minSingularValue_def]
          exact (W j₀.succ).singularValue_nonneg _
        exact mul_le_mul (hlayer j₀).2 ih'.2 hnn hW_nn
  have hH_res := hind H hH le_rfl 1 (by simp [Nat.mod_eq_of_lt (by omega : 1 < H + 2)])
  have hfilt_univ : Finset.univ.filter (fun j : Fin H ↦ H - H ≤ (j : ℕ)) = Finset.univ := by
    ext j; simp
  rwa [hfilt_univ] at hH_res

private lemma gradient_relativeLoss_eq {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (w : WeightVec H d) :
    gradient (fun v ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm v)) w =
      gradient (lossOnWeightVec X S ι Y) w := by
  have hsmooth : DifferentiableAt ℝ (lossOnWeightVec X S ι Y) w :=
    (contDiff_lossOnWeightVec X S ι Y).differentiable (by decide) w
  have hF_eq : (fun v ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm v)) =
      fun v ↦ lossOnWeightVec X S ι Y v - optimalTrainingLoss X S ι Y :=
    funext fun v ↦ by rw [relativeLoss_def, lossOnWeightVec_def]
  have hgrad : HasGradientAt (fun v ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm v))
      (gradient (lossOnWeightVec X S ι Y) w) w := by
    rw [hF_eq, hasGradientAt_iff_hasFDerivAt]
    exact hsmooth.hasGradientAt.hasFDerivAt.sub_const _
  exact hgrad.gradient

private lemma localPL_relativeLoss_on_closedBall {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ}
    (hd : IsNonIncreasingHidden d) (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    {W₀ : Weights H d} (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ)) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let α : ℝ := initBeta W₀ / m * smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2
    let F : WeightVec H d → ℝ := fun w ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm w)
    ∀ w ∈ Metric.closedBall (weightsVecEquiv H d W₀) (initRadius W₀),
      α * F w ≤ ‖gradient F w‖ ^ 2 := by
  intro m α F w hw
  have hd_last : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hd1y : d (Fin.last (H + 1)) ≤ d 1 :=
    (isNonIncreasingHidden_iff_forall_le.mp hd) 1 (Fin.last (H + 1))
      (by simp [Nat.mod_eq_of_lt (by omega : 1 < H + 2)]) (Fin.le_last _)
  have hd_hidden : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ :=
    fun ℓ ↦ le_trans (min_le_right _ _)
      ((isNonIncreasingHidden_iff_forall_le.mp hd) ℓ.castSucc.succ (Fin.last (H + 1))
        (by simp) (Fin.le_last _))
  let W : Weights H d := (weightsVecEquiv H d).symm w
  have hsuf := (minSingularValue_suffixWeightProduct_transpose_ge hH hd hd_last hW₀_full hw).2
  have hprod_nn : 0 ≤ ∏ j : Fin H, (minSingularValue (W₀ j.succ) / 2) :=
    Finset.prod_nonneg fun j _ ↦ by
      rw [minSingularValue_def]
      exact div_nonneg ((W₀ j.succ).singularValue_nonneg _) (by norm_num)
  have hsq_suf : (1 / (4 : ℝ) ^ H) * (∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2) ≤
      minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 := by
    have hsq := pow_le_pow_left₀ hprod_nn hsuf 2
    have hrew : (∏ j : Fin H, (minSingularValue (W₀ j.succ) / 2)) ^ 2 =
        (1 / (4 : ℝ) ^ H) * (∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2) := by
      rw [← Finset.prod_pow Finset.univ 2 (fun j : Fin H ↦ minSingularValue (W₀ j.succ) / 2)]
      simp_rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      ring
    exact hrew ▸ hsq
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hfour_H : (4 / m) * (1 / (4 : ℝ) ^ H) = (1 / (4 : ℝ) ^ (H - 1)) / m := by
    rcases Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hH) with ⟨H', rfl⟩
    rw [add_comm 1 H', Nat.add_sub_cancel, pow_succ]; field_simp [hm_pos'.ne']
  have hpl_first := norm_partialGradLoss_first_sq_ge X S ι Y hd1y hm_pos hd_hidden W
  have hα_le : α * F w ≤ Matrix.matrixFrobNorm (partialGradLoss X S ι Y W 0) ^ 2 := by
    have hrel_nn : 0 ≤ relativeLoss X S ι Y W := relativeLoss_nonneg X S ι Y W
    have hR_nn : 0 ≤ smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2 := sq_nonneg _
    calc α * F w
        = ((4 / m) * ((1 / (4 : ℝ) ^ H) * (∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2))) *
            smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2 *
            relativeLoss X S ι Y W := by
            dsimp [α, F, W]; rw [initBeta_def, mul_div_right_comm, ← hfour_H]; ring
      _ ≤ (4 / m) * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 *
            smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2 *
            relativeLoss X S ι Y W := by gcongr
      _ ≤ Matrix.matrixFrobNorm (partialGradLoss X S ι Y W 0) ^ 2 := hpl_first
  have hgrad_norm : Matrix.matrixFrobNorm (partialGradLoss X S ι Y W 0) ^ 2 ≤
      ‖gradient F w‖ ^ 2 := by
    rw [gradient_relativeLoss_eq X S ι Y w, PiLp.norm_sq_eq_of_L2]
    refine le_trans ?_
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (H + 1))))
    rw [gradient_lossOnWeightVec, norm_matrixVecEquiv]
  exact hα_le.trans hgrad_norm

private lemma gradDescentIter_eq_natRec {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (η : ℝ) (W₀ : Weights H d) (k : ℕ) :
    let F : WeightVec H d → ℝ := fun w ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm w)
    Nat.rec (weightsVecEquiv H d W₀) (fun _ x ↦ x - η • gradient F x) k =
      weightsVecEquiv H d (gradDescentIter X S ι Y η W₀ k) := by
  intro F
  induction k with
  | zero => rw [gradDescentIter_zero]; rfl
  | succ k ih =>
    change Nat.rec (weightsVecEquiv H d W₀) (fun _ x ↦ x - η • gradient F x) k -
        η • gradient F (Nat.rec (weightsVecEquiv H d W₀) (fun _ x ↦ x - η • gradient F x) k) =
      weightsVecEquiv H d (gradDescentIter X S ι Y η W₀ (k + 1))
    rw [ih, gradDescentIter_succ]
    set Wk : Weights H d := gradDescentIter X S ι Y η W₀ k
    ext ℓ j
    rw [PiLp.sub_apply, PiLp.smul_apply,
      gradient_relativeLoss_eq X S ι Y (weightsVecEquiv H d Wk), gradient_lossOnWeightVec,
      weightsVecEquiv_apply, weightsVecEquiv_apply, gradDescentStep_apply,
      LinearEquiv.symm_apply_apply, map_sub, map_smul]

end LocalPLHelpers

/-! ### 2. Main Convergence Theorem and Iteration Complexity -/

section MainTheorems

/-- Discrete-time gradient descent convergence for an `H`-layer linear
GNN with non-increasing hidden dimensions and full-rank initial upper layers `W₀ j.succ`, assuming
`0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι)` and the local-PŁ radius condition
`16 * relativeLoss X S ι Y W₀ ≤ initRadius W₀ ^ 2 * α`. For every stepsize `η ∈ Set.Ioo 0 η₀`,
the iterates stay within `initRadius W₀` of `W₀`, decay geometrically in excess loss at rate
`1 - α * η / 2`, drive `trainingLoss` to `optimalTrainingLoss`, and converge geometrically to a
global minimizer `WStar`. (Generalizes the paper's `W₀ 0 = 0` and `IsGraphShiftOperator G S`
hypotheses to arbitrary `W₀ 0` and arbitrary `S : Matrix V V ℝ`.) -/
theorem gradDescent_convergence
    {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ} (hd : IsNonIncreasingHidden d)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ))
    (hsuff : 16 * relativeLoss X S ι Y W₀ ≤
      initRadius W₀ ^ 2 *
        (initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2)) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let α : ℝ := initBeta W₀ / m * smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      let W := gradDescentIter X S ι Y η W₀
      (∀ k : ℕ, ‖weightsVecEquiv H d (W k) - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
        relativeLoss X S ι Y (W k) ≤ (1 - α * η / 2) ^ k * relativeLoss X S ι Y W₀) ∧
      (Tendsto (fun k ↦ trainingLoss X S ι Y (W k)) atTop (𝓝 (optimalTrainingLoss X S ι Y))) ∧
      ∃ WStar : Weights H d,
        ‖weightsVecEquiv H d WStar - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
        relativeLoss X S ι Y WStar = 0 ∧
        Tendsto (fun k ↦ weightsVecEquiv H d (W k)) atTop (𝓝 (weightsVecEquiv H d WStar)) ∧
        ∀ k : ℕ, ‖weightsVecEquiv H d (W k) - weightsVecEquiv H d WStar‖ ≤
          initRadius W₀ * (1 - α * η / 2) ^ ((k : ℝ) / 2) := by
  intro m α
  have hd_last : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hr : 0 < initRadius W₀ := initRadius_pos hH hd hd_last hW₀_full
  have hβ : 0 < initBeta W₀ := initBeta_pos hd hd_last hW₀_full
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hα : 0 < α := mul_pos (div_pos hβ hm_pos') (sq_pos_of_pos hR_nz)
  let F : WeightVec H d → ℝ := fun w ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm w)
  have hF_eq : F = fun w ↦ lossOnWeightVec X S ι Y w - optimalTrainingLoss X S ι Y :=
    funext fun w ↦ by rw [show F w = relativeLoss X S ι Y ((weightsVecEquiv H d).symm w) from rfl,
      relativeLoss_def, lossOnWeightVec_def]
  have hF_contDiff : ContDiff ℝ ⊤ F := by
    rw [hF_eq]
    exact (contDiff_lossOnWeightVec X S ι Y).sub contDiff_const
  have hF_smooth : ContDiffOn ℝ 2 F (Metric.ball (weightsVecEquiv H d W₀) (3 * initRadius W₀)) :=
    (hF_contDiff.of_le (by simp)).contDiffOn
  have hF_nn : ∀ w ∈ Metric.ball (weightsVecEquiv H d W₀) (3 * initRadius W₀), 0 ≤ F w :=
    fun w _ ↦ relativeLoss_nonneg X S ι Y ((weightsVecEquiv H d).symm w)
  have hpl : ∀ w ∈ Metric.closedBall (weightsVecEquiv H d W₀) (initRadius W₀),
      α * F w ≤ ‖gradient F w‖ ^ 2 :=
    localPL_relativeLoss_on_closedBall hH hd X S ι Y hm_pos hW₀_full
  have hrad : 16 * F (weightsVecEquiv H d W₀) ≤ initRadius W₀ ^ 2 * α := by
    simpa [F, m, α, Nat.cast_mul] using hsuff
  obtain ⟨η₀, hη₀, hgd⟩ := Optimization.localPolyakLojasiewicz_gradientDescent
    hr hα hF_smooth hF_nn hpl hrad
  refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
  obtain ⟨hiter, xStar, hxStar_mem, hxStar_zero, hxStar_tend, hxStar_rate⟩ := hgd η hη
  have hxs_eq : ∀ k : ℕ,
      Nat.rec (weightsVecEquiv H d W₀) (fun _ x ↦ x - η • gradient F x) k =
        weightsVecEquiv H d (gradDescentIter X S ι Y η W₀ k) :=
    fun k ↦ gradDescentIter_eq_natRec X S ι Y η W₀ k
  have htend_loss : Tendsto (fun k ↦ trainingLoss X S ι Y (gradDescentIter X S ι Y η W₀ k))
      atTop (𝓝 (optimalTrainingLoss X S ι Y)) := by
    have htend_F : Tendsto (fun k ↦ F (weightsVecEquiv H d (gradDescentIter X S ι Y η W₀ k)))
        atTop (𝓝 (F xStar)) :=
      hF_contDiff.continuous.continuousAt.tendsto.comp
        (by simpa only [← hxs_eq] using hxStar_tend)
    have htend_rel :
        Tendsto (fun k ↦ relativeLoss X S ι Y (gradDescentIter X S ι Y η W₀ k)) atTop (𝓝 0) := by
      simpa [F, hxStar_zero] using htend_F
    simpa [relativeLoss_def] using htend_rel.add_const (optimalTrainingLoss X S ι Y)
  refine ⟨fun k ↦ ?_, htend_loss, (weightsVecEquiv H d).symm xStar, ?_, ?_, ?_, fun k ↦ ?_⟩
  · have hk := hiter k; dsimp only at hk; rw [hxs_eq k] at hk
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hk.1,
      by simpa [F, mul_comm η α] using hk.2⟩
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hxStar_mem
  · simpa [F] using hxStar_zero
  · simpa only [← hxs_eq, LinearEquiv.apply_symm_apply] using hxStar_tend
  · have hrk := hxStar_rate k; dsimp only at hrk; rw [hxs_eq k] at hrk
    simpa [mul_comm η α] using hrk

/-- Theorem 5.1 (`\label{thm:grad_desc}`, literal `W₁(0) = 0` specialization): when the first
layer is initialized at `W₀ 0 = 0`, `relativeLoss X S ι Y W₀ = ‖Y‖_F² / m - optimalTrainingLoss`,
and full-rank upper layers `W₀ j.succ` with `minSingularValue (W₀ (Fin.last H))` sufficiently large
ensure that for every sufficiently small stepsize `η ∈ Set.Ioo 0 η₀`, gradient descent stays
within `initRadius W₀`, decays geometrically in excess loss at rate `1 - α * η / 2`, drives
`trainingLoss` to `optimalTrainingLoss`, and converges geometrically to a global minimizer. -/
theorem gradDescent_convergence_of_zero_first_layer
    {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ} (hd : IsNonIncreasingHidden d)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_zero : W₀ 0 = 0)
    (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ))
    (hsuff : 16 * (Matrix.matrixFrobNorm Y ^ 2 /
        ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) - optimalTrainingLoss X S ι Y) ≤
      initRadius W₀ ^ 2 *
        (initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2)) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let α : ℝ := initBeta W₀ / m * smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      let W := gradDescentIter X S ι Y η W₀
      (∀ k : ℕ, ‖weightsVecEquiv H d (W k) - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
        relativeLoss X S ι Y (W k) ≤ (1 - α * η / 2) ^ k * relativeLoss X S ι Y W₀) ∧
      (Tendsto (fun k ↦ trainingLoss X S ι Y (W k)) atTop (𝓝 (optimalTrainingLoss X S ι Y))) ∧
      ∃ WStar : Weights H d,
        ‖weightsVecEquiv H d WStar - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
        relativeLoss X S ι Y WStar = 0 ∧
        Tendsto (fun k ↦ weightsVecEquiv H d (W k)) atTop (𝓝 (weightsVecEquiv H d WStar)) ∧
        ∀ k : ℕ, ‖weightsVecEquiv H d (W k) - weightsVecEquiv H d WStar‖ ≤
          initRadius W₀ * (1 - α * η / 2) ^ ((k : ℝ) / 2) := by
  have hprod0 : weightProduct W₀ = 0 := by
    rw [weightProduct_eq_suffix_mul_mul_prefix W₀ 0, hW₀_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hrel0 : relativeLoss X S ι Y W₀ =
      Matrix.matrixFrobNorm Y ^ 2 / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) -
        optimalTrainingLoss X S ι Y := by
    rw [relativeLoss_def, trainingLoss_def, submatrix_linearGNN, hprod0, Matrix.zero_mul,
      zero_sub, Matrix.matrixFrobNorm_neg]
  exact gradDescent_convergence hH hd X S ι Y hm_pos hR_nz hW₀_full (hrel0 ▸ hsuff)

/-- Algebraic iteration-complexity bound: for any stepsize `η > 0` satisfying
`0 < α * η < 2` and geometric relative-loss decay
`relativeLoss (W k) ≤ (1 - α * η / 2) ^ k * relativeLoss W₀`, if
`k > log(relativeLoss W₀ / ε) / log(2 * m / (2 * m - β * σ_small^2 * η))`, then
`relativeLoss (W k) < ε`. -/
theorem relativeLoss_lt_of_log_lt
    {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    {W₀ : Weights H d} {η ε : ℝ} {k : ℕ}
    (hε : 0 < ε)
    (hαη_pos : 0 < initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
      smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2 * η)
    (hαη_lt : initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
      smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2 * η < 2)
    (hdecay : relativeLoss X S ι Y (gradDescentIter X S ι Y η W₀ k) ≤
      (1 - initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
        smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2 * η / 2) ^ k *
        relativeLoss X S ι Y W₀)
    (hk : Real.log (relativeLoss X S ι Y W₀ / ε) /
      Real.log (2 * ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) /
        (2 * ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) -
          initBeta W₀ * smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2 * η)) <
        (k : ℝ)) :
    relativeLoss X S ι Y (gradDescentIter X S ι Y η W₀ k) < ε := by
  let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
  let σ : ℝ := smallestPosSingularValue ((X * S ^ H).submatrix id ι)
  let α : ℝ := initBeta W₀ / m * σ ^ 2
  let q : ℝ := 1 - α * η / 2
  let L₀ : ℝ := relativeLoss X S ι Y W₀
  change relativeLoss X S ι Y (gradDescentIter X S ι Y η W₀ k) ≤ q ^ k * L₀ at hdecay
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  rcases eq_or_lt_of_le (relativeLoss_nonneg X S ι Y W₀) with hL₀_zero | hL₀_pos
  · rw [show L₀ = 0 from hL₀_zero.symm, mul_zero] at hdecay
    exact hdecay.trans_lt hε
  · have hq_pos : 0 < q := by dsimp [q, α]; linarith
    have hq_lt : q < 1 := by dsimp [q, α]; linarith
    have hdenom_eq : 2 * m - initBeta W₀ * σ ^ 2 * η = 2 * m * q := by
      dsimp [q, α]; field_simp [hm_pos'.ne']
    have hlog_denom : Real.log (2 * m / (2 * m - initBeta W₀ * σ ^ 2 * η)) = -Real.log q := by
      rw [hdenom_eq, show 2 * m / (2 * m * q) = q⁻¹ by field_simp [hm_pos'.ne', hq_pos.ne'],
        Real.log_inv]
    have hneg_logq_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos hq_lt)
    have hlog_lt : Real.log (L₀ / ε) < (k : ℝ) * (-Real.log q) := by
      change Real.log (L₀ / ε) /
        Real.log (2 * m / (2 * m - initBeta W₀ * σ ^ 2 * η)) < (k : ℝ) at hk
      rw [hlog_denom] at hk; exact (div_lt_iff₀ hneg_logq_pos).mp hk
    have hprod_pos : 0 < q ^ k * (L₀ / ε) := mul_pos (pow_pos hq_pos k) (div_pos hL₀_pos hε)
    have hlog_prod : Real.log (q ^ k * (L₀ / ε)) < 0 := by
      rw [Real.log_mul (pow_ne_zero k hq_pos.ne') (div_pos hL₀_pos hε).ne', Real.log_pow]
      linarith
    have hprod_lt : q ^ k * (L₀ / ε) < 1 :=
      (Real.log_lt_log_iff hprod_pos zero_lt_one).mp (Real.log_one.symm ▸ hlog_prod)
    have hqk_lt : q ^ k * L₀ < ε :=
      (div_lt_one hε).mp (by simpa only [mul_div_assoc'] using hprod_lt)
    exact hdecay.trans_lt hqk_lt

/-- Existence of a positive stepsize threshold `η₀ > 0` satisfying both the geometric loss decay
of `gradDescent_convergence` and the explicit logarithmic iteration-complexity bound of
`relativeLoss_lt_of_log_lt` for every `η ∈ Set.Ioo 0 η₀`, `ε > 0`, and `k : ℕ`. -/
theorem gradDescent_iter_complexity
    {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ} (hd : IsNonIncreasingHidden d)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ))
    (hsuff : 16 * relativeLoss X S ι Y W₀ ≤
      initRadius W₀ ^ 2 *
        (initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2)) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let σ : ℝ := smallestPosSingularValue ((X * S ^ H).submatrix id ι)
    let α : ℝ := initBeta W₀ / m * σ ^ 2
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      0 < 2 * m - initBeta W₀ * σ ^ 2 * η ∧
      (∀ k : ℕ, relativeLoss X S ι Y (gradDescentIter X S ι Y η W₀ k) ≤
        (1 - α * η / 2) ^ k * relativeLoss X S ι Y W₀) ∧
      ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
        Real.log (relativeLoss X S ι Y W₀ / ε) /
            Real.log (2 * m / (2 * m - initBeta W₀ * σ ^ 2 * η)) < (k : ℝ) →
          relativeLoss X S ι Y (gradDescentIter X S ι Y η W₀ k) < ε := by
  intro m σ α
  have hd_last : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hβ : 0 < initBeta W₀ := initBeta_pos hd hd_last hW₀_full
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hα : 0 < α := mul_pos (div_pos hβ hm_pos') (sq_pos_of_pos hR_nz)
  obtain ⟨η₀, hη₀, hconv⟩ :=
    gradDescent_convergence hH hd X S ι Y hm_pos hR_nz hW₀_full hsuff
  refine ⟨min η₀ (2 / α), lt_min hη₀ (div_pos two_pos hα), fun η hη ↦ ?_⟩
  have hη_mem : η ∈ Set.Ioo 0 η₀ := ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩
  have hη_lt : η < 2 / α := lt_of_lt_of_le hη.2 (min_le_right _ _)
  have hαη_pos : 0 < α * η := mul_pos hα hη.1
  have hαη_lt : α * η < 2 := mul_comm η α ▸ (lt_div_iff₀ hα).mp hη_lt
  have hdenom_pos : 0 < 2 * m - initBeta W₀ * σ ^ 2 * η := by
    have heq : 2 * m - initBeta W₀ * σ ^ 2 * η = m * (2 - α * η) := by
      dsimp [α]
      field_simp [hm_pos'.ne']
    rw [heq]
    exact mul_pos hm_pos' (sub_pos.mpr hαη_lt)
  have hdecay : ∀ k : ℕ, relativeLoss X S ι Y (gradDescentIter X S ι Y η W₀ k) ≤
      (1 - α * η / 2) ^ k * relativeLoss X S ι Y W₀ :=
    fun k ↦ ((hconv η hη_mem).1 k).2
  refine ⟨hdenom_pos, hdecay, fun ε hε k hk ↦ ?_⟩
  exact relativeLoss_lt_of_log_lt X S ι Y hm_pos hε hαη_pos hαη_lt (hdecay k) hk

end MainTheorems

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma norm_toLp_single_fin {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    ‖(WithLp.toLp 2 (Pi.single i₀ c) : EuclideanSpace ℝ (Fin n))‖ = |c| := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single i₀ c) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = |c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (abs_nonneg c))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma minSingularValue_one_fin {r : ℕ} (hr : 0 < r) :
    minSingularValue (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  let A : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin
  have hA_apply : ∀ x : EuclideanSpace ℝ (Fin r), A x = x := fun x ↦ by
    ext i
    change ((1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ x.ofLp) i = x.ofLp i
    rw [Matrix.one_mulVec]
  have hfin : Module.finrank ℝ (LinearMap.range A.toLinearMap) = r := by
    change Module.finrank ℝ (LinearMap.range (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin) = r
    rw [← (1 : Matrix (Fin r) (Fin r) ℝ).rank_eq_finrank_range_toEuclideanLin, Matrix.rank_one,
      Fintype.card_fin]
  have hsm :
      minSingularValue (1 : Matrix (Fin r) (Fin r) ℝ) = A.smallestNonzeroSingularValue := by
    rw [minSingularValue_def, min_self, Fintype.card_fin,
      ContinuousLinearMap.smallestNonzeroSingularValue_def, hfin, ite_eq_right]
    · rfl
    · intro h0; exact absurd h0 hr.ne'
  have hAne : A ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) ↦
      f (WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)))) h0
    simp [hA_apply] at h1
  obtain ⟨v, _, hv_norm, hv_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hAne
  rw [hsm, ← hv_eq, hA_apply, hv_norm]

private lemma diagOne_rank_and_sv {m n : ℕ} (hm : 0 < m) (hmn : m = n) :
    let P : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
    IsFullRank P ∧ minSingularValue P = 1 := by
  subst hmn
  intro P
  have hP : P = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j; simp [P, Matrix.one_apply, Fin.ext_iff]
  rw [hP]
  refine ⟨?_, minSingularValue_one_fin hm⟩
  rw [isFullRank_iff, Matrix.rank_one, Fintype.card_fin, min_self]

private lemma singleEntry_rank_and_sv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) :
    let M : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c else 0
    M.rank = 1 ∧ smallestPosSingularValue M = c := by
  intro M
  have hrank_le : M.rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun i (_ : Fin 1) ↦ if (i : ℕ) = 0 then c else 0,
      Matrix.of fun (_ : Fin 1) j ↦ if (j : ℕ) = 0 then 1 else 0, ?_⟩
    ext i j
    simp only [M, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]
  have hrank_pos : 0 < M.rank := by
    by_contra h0
    have hr0 : M.rank = 0 := Nat.eq_zero_of_not_pos h0
    have hlin0 : M.mulVecLin = 0 := by
      have hfin0 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 0 := by
        simpa [Matrix.rank] using hr0
      rwa [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hfin0
    have h00 : M ⟨0, hm⟩ ⟨0, hn⟩ = 0 := by
      have h1 := congrFun (LinearMap.congr_fun hlin0 (Pi.single ⟨0, hn⟩ 1)) ⟨0, hm⟩
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using h1
    simp only [M, Matrix.of_apply, and_self, ↓reduceIte] at h00
    exact hc.ne' h00
  have hrank : M.rank = 1 := le_antisymm hrank_le hrank_pos
  have hsv : smallestPosSingularValue M = c := by
    rw [smallestPosSingularValue_def]
    split_ifs with hr0
    · omega
    · rw [hrank, Nat.sub_self, Matrix.singularValue_zero_eq_spectralNorm]
      refine le_antisymm ?_ ?_
      · rw [Matrix.spectralNorm_le_iff hc.le]
        intro x
        have hMx : M.toEuclideanLin x =
            WithLp.toLp 2 (Pi.single ⟨0, hm⟩ (c * x.ofLp ⟨0, hn⟩)) := by
          ext i
          change (M *ᵥ x.ofLp) i =
            (Pi.single (⟨0, hm⟩ : Fin m) (c * x.ofLp ⟨0, hn⟩) : Fin m → ℝ) i
          rw [Matrix.mulVec, dotProduct]
          by_cases hi : i = ⟨0, hm⟩
          · subst hi
            rw [Pi.single_eq_same, Finset.sum_eq_single ⟨0, hn⟩]
            · simp [M]
            · intro b _ hb
              have hbn : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
              simp [M, hbn]
            · simp
          · have hin : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
            rw [Pi.single_eq_of_ne hi]
            exact Finset.sum_eq_zero fun b _ ↦ by simp [M, hin]
        rw [hMx, norm_toLp_single_fin, abs_mul, abs_of_pos hc]
        have hx0 : |x.ofLp ⟨0, hn⟩| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x ⟨0, hn⟩
        exact mul_le_mul_of_nonneg_left hx0 hc.le
      · let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
        have he₀_norm : ‖e₀‖ = 1 := by rw [norm_toLp_single_fin, abs_one]
        have hMe₀ : M.toEuclideanLin e₀ = WithLp.toLp 2 (Pi.single ⟨0, hm⟩ c) := by
          ext i
          change (M *ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) i =
            (Pi.single (⟨0, hm⟩ : Fin m) c : Fin m → ℝ) i
          rw [Matrix.mulVec_single]
          by_cases hi : i = ⟨0, hm⟩
          · subst hi; simp [M]
          · have hin : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
            simp [M, hi, hin]
        have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm M e₀
        rwa [hMe₀, he₀_norm, mul_one, norm_toLp_single_fin, abs_of_pos hc] at hbd
  exact ⟨hrank, hsv⟩

private lemma sum_fin1 {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by
  subst hn; simp

private lemma matrix_mul_apply_fin2 {n : ℕ} (hn : n = 2) {l p : Type*}
    (A : Matrix l (Fin n) ℝ) (B : Matrix (Fin n) p ℝ) (i : l) (j : p) :
    (A * B) i j = A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j +
      A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j := by
  subst hn; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_mul_apply_fin3 {n : ℕ} (hn : n = 3) {l p : Type*}
    (A : Matrix l (Fin n) ℝ) (B : Matrix (Fin n) p ℝ) (i : l) (j : p) :
    (A * B) i j = A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j +
      A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j +
      A i ⟨2, by omega⟩ * B ⟨2, by omega⟩ j := by
  subst hn; simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Intended-domain joint satisfiability witness on a 3-node path graph `G` with self-loop shift
operator `S = selfLoopAdjMatrix G`, 2 layers `d = ![3, 2, 2, 1]`, rank-deficient projected
feature matrix `(X * S ^ 2).submatrix id ι` of rank `1`, positive initial relative loss `1 / 2`,
and active instantiation of both `gradDescent_convergence` and `gradDescent_iter_complexity`. -/
theorem gradDescent_convergence_witness :
    let d : Fin 4 → ℕ := ![3, 2, 2, 1]
    ∃ (G : SimpleGraph (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
      (X : Matrix (Fin (d 0)) (Fin 3) ℝ) (ι : Fin 2 → Fin 3)
      (Y : Matrix (Fin (d (Fin.last 3))) (Fin 2) ℝ) (W₀ : Weights 2 d),
      IsGraphShiftOperator G S ∧
      IsNonIncreasingHidden d ∧
      0 < Fintype.card (Fin 2) * d (Fin.last 3) ∧
      ((X * S ^ 2).submatrix id ι).rank = 1 ∧
      0 < smallestPosSingularValue ((X * S ^ 2).submatrix id ι) ∧
      (∀ j : Fin 2, IsFullRank (W₀ j.succ)) ∧
      0 < relativeLoss X S ι Y W₀ ∧
      16 * relativeLoss X S ι Y W₀ ≤
        initRadius W₀ ^ 2 *
          (initBeta W₀ / ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ) *
            smallestPosSingularValue ((X * S ^ 2).submatrix id ι) ^ 2) ∧
      ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
        let m : ℝ := ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ)
        let σ : ℝ := smallestPosSingularValue ((X * S ^ 2).submatrix id ι)
        let α : ℝ := initBeta W₀ / m * σ ^ 2
        let W := gradDescentIter X S ι Y η W₀
        (∀ k : ℕ, ‖weightsVecEquiv 2 d (W k) - weightsVecEquiv 2 d W₀‖ ≤ initRadius W₀ ∧
          relativeLoss X S ι Y (W k) ≤ (1 - α * η / 2) ^ k * relativeLoss X S ι Y W₀) ∧
        (Tendsto (fun k ↦ trainingLoss X S ι Y (W k)) atTop (𝓝 (optimalTrainingLoss X S ι Y))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
          Real.log (relativeLoss X S ι Y W₀ / ε) /
              Real.log (2 * m / (2 * m - initBeta W₀ * σ ^ 2 * η)) < (k : ℝ) →
            relativeLoss X S ι Y (W k) < ε) ∧
        ∃ WStar : Weights 2 d,
          ‖weightsVecEquiv 2 d WStar - weightsVecEquiv 2 d W₀‖ ≤ initRadius W₀ ∧
          relativeLoss X S ι Y WStar = 0 ∧
          Tendsto (fun k ↦ weightsVecEquiv 2 d (W k)) atTop (𝓝 (weightsVecEquiv 2 d WStar)) := by
  classical
  intro d
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let S : Matrix (Fin 3) (Fin 3) ℝ := selfLoopAdjMatrix G
  let X : Matrix (Fin (d 0)) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 then (![(2 : ℝ), -1, 0] : Fin 3 → ℝ) j else 0
  let ι : Fin 2 → Fin 3 := ![0, 2]
  let Y : Matrix (Fin (d (Fin.last 3))) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0
  let W₀ : Weights 2 d := fun ℓ ↦
    if (ℓ : ℕ) = 0 then 0
    else if (ℓ : ℕ) = 1 then
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
    else
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (10 : ℝ) else 0
  have hS : IsGraphShiftOperator G S := isGraphShiftOperator_selfLoopAdjMatrix G
  have hd : IsNonIncreasingHidden d := by
    rw [isNonIncreasingHidden_iff]
    intro ℓ; fin_cases ℓ <;> decide
  have hm_pos : 0 < Fintype.card (Fin 2) * d (Fin.last 3) := by decide
  have hR_eq : (X * S ^ 2).submatrix id ι =
      Matrix.of fun (i : Fin (d 0)) (j : Fin 2) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (2 : ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, S, ι, pow_two, selfLoopAdjMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three, G] <;> norm_num
  have hR_prop := singleEntry_rank_and_sv (by decide : 0 < d 0) (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 2)
  have hR_rank : ((X * S ^ 2).submatrix id ι).rank = 1 := hR_eq ▸ hR_prop.1
  have hR_sv : smallestPosSingularValue ((X * S ^ 2).submatrix id ι) = 2 := hR_eq ▸ hR_prop.2
  have hR_nz : 0 < smallestPosSingularValue ((X * S ^ 2).submatrix id ι) := by
    rw [hR_sv]; norm_num
  have hW1_eq : W₀ (0 : Fin 2).succ =
      Matrix.of fun (i : Fin (d (0 : Fin 2).succ.succ))
          (j : Fin (d (0 : Fin 2).succ.castSucc)) ↦
        if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0 := by
    ext i j; simp [W₀]
  have hW1_prop := diagOne_rank_and_sv (by decide : 0 < d (0 : Fin 2).succ.succ)
    (by decide : d (0 : Fin 2).succ.succ = d (0 : Fin 2).succ.castSucc)
  have hW2_eq : W₀ (1 : Fin 2).succ =
      Matrix.of fun (i : Fin (d (1 : Fin 2).succ.succ))
          (j : Fin (d (1 : Fin 2).succ.castSucc)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (10 : ℝ) else 0 := by
    ext i j; simp [W₀]
  have hW2_prop := singleEntry_rank_and_sv (by decide : 0 < d (1 : Fin 2).succ.succ)
    (by decide : 0 < d (1 : Fin 2).succ.castSucc) (by norm_num : (0 : ℝ) < 10)
  have hW₀_full : ∀ j : Fin 2, IsFullRank (W₀ j.succ) := by
    rw [Fin.forall_fin_two]
    refine ⟨hW1_eq ▸ hW1_prop.1, ?_⟩
    rw [hW2_eq, isFullRank_iff, hW2_prop.1]; decide
  have hW1_sv : minSingularValue (W₀ (0 : Fin 2).succ) = 1 := hW1_eq ▸ hW1_prop.2
  have hW2_sv : minSingularValue (W₀ (1 : Fin 2).succ) = 10 := by
    rw [hW2_eq, minSingularValue_def, Fintype.card_fin, Fintype.card_fin,
      show min (d (1 : Fin 2).succ.succ) (d (1 : Fin 2).succ.castSucc) - 1 = 0 by decide]
    have h2 := hW2_prop.2
    rw [smallestPosSingularValue_def] at h2
    split_ifs at h2 with hr0
    · omega
    · rwa [hW2_prop.1, Nat.sub_self] at h2
  have hr_eq : initRadius W₀ = 1 / 2 := by
    have h02 : 0 < 2 := by decide
    rw [initRadius_def]
    split_ifs
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (fun j : Fin 2 ↦ minSingularValue (W₀ j.succ) / 2)
        (Finset.mem_univ (0 : Fin 2))
      rw [hW1_sv] at hle; linarith
    · exact (Finset.le_inf'_iff _ _).mpr fun j _ ↦ by
        fin_cases j
        · change 1 / 2 ≤ minSingularValue (W₀ (0 : Fin 2).succ) / 2; rw [hW1_sv]
        · change 1 / 2 ≤ minSingularValue (W₀ (1 : Fin 2).succ) / 2; rw [hW2_sv]; norm_num
  have hβ_eq : initBeta W₀ = 25 := by
    rw [initBeta_def, Fin.prod_univ_two, hW1_sv, hW2_sv]; norm_num
  have hopt : optimalTrainingLoss X S ι Y = 0 := by
    let W_sol : Weights 2 d := fun ℓ ↦
      if (ℓ : ℕ) = 0 then
        Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 2 : ℝ) else 0
      else if (ℓ : ℕ) = 1 then
        Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
      else
        Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0
    have hp1 : ∀ (i : Fin (d (0 : Fin 3).succ)) (j : Fin (d 0)),
        prefixWeightProduct W_sol (0 : Fin 3).succ i j =
          if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 2 : ℝ) else 0 := fun i j ↦ by
      rw [prefixWeightProduct_succ,
        matrix_mul_apply_fin3 (by decide : d (0 : Fin 3).castSucc = 3)]
      have hp0 : ∀ b : Fin (d (0 : Fin 3).castSucc),
          prefixWeightProduct W_sol (0 : Fin 3).castSucc b j =
            if (b : ℕ) = (j : ℕ) then 1 else 0 := fun b ↦ by
        change prefixWeightProduct W_sol 0 b j = _
        rw [prefixWeightProduct_zero]; simp [Matrix.one_apply, Fin.ext_iff]
      rw [hp0, hp0, hp0]
      fin_cases i <;> fin_cases j <;> simp [W_sol]
    have hp2 : ∀ (i : Fin (d (1 : Fin 3).succ)) (j : Fin (d 0)),
        prefixWeightProduct W_sol (1 : Fin 3).succ i j =
          if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 2 : ℝ) else 0 := fun i j ↦ by
      rw [prefixWeightProduct_succ,
        matrix_mul_apply_fin2 (by decide : d (1 : Fin 3).castSucc = 2)]
      change W_sol 1 i ⟨0, by decide⟩ *
          prefixWeightProduct W_sol (0 : Fin 3).succ ⟨0, by decide⟩ j +
        W_sol 1 i ⟨1, by decide⟩ *
          prefixWeightProduct W_sol (0 : Fin 3).succ ⟨1, by decide⟩ j = _
      rw [hp1, hp1]
      fin_cases i <;> fin_cases j <;> simp [W_sol]
    have hprod_sol : weightProduct W_sol =
        Matrix.of fun (_ : Fin (d (Fin.last 3))) (j : Fin (d 0)) ↦
          if (j : ℕ) = 0 then (1 / 2 : ℝ) else 0 := by
      ext i j; rw [weightProduct_def]
      change prefixWeightProduct W_sol (2 : Fin 3).succ i j = _
      rw [prefixWeightProduct_succ,
        matrix_mul_apply_fin2 (by decide : d (2 : Fin 3).castSucc = 2)]
      change W_sol 2 i ⟨0, by decide⟩ *
          prefixWeightProduct W_sol (1 : Fin 3).succ ⟨0, by decide⟩ j +
        W_sol 2 i ⟨1, by decide⟩ *
          prefixWeightProduct W_sol (1 : Fin 3).succ ⟨1, by decide⟩ j = _
      rw [hp2, hp2]
      fin_cases i; fin_cases j <;> simp [W_sol]
    have hsub_sol : (linearGNN S W_sol X).submatrix id ι = Y := by
      rw [submatrix_linearGNN, hprod_sol, hR_eq]
      ext i j
      rw [matrix_mul_apply_fin3 (by decide : d 0 = 3)]
      fin_cases i; fin_cases j <;> simp [Y]
    have hloss_sol : trainingLoss X S ι Y W_sol = 0 := by
      rw [trainingLoss_def, hsub_sol, sub_self, Matrix.matrixFrobNorm_zero]; norm_num
    exact le_antisymm (hloss_sol ▸ optimalTrainingLoss_le X S ι Y W_sol)
      (optimalTrainingLoss_nonneg X S ι Y)
  have hW₀_prod : weightProduct W₀ = 0 := by
    rw [weightProduct_eq_suffix_mul_mul_prefix W₀ 0,
      show W₀ 0 = 0 from by ext a b; simp [W₀], Matrix.mul_zero, Matrix.zero_mul]
  have hd3 : d (Fin.last 3) = 1 := rfl
  have hloss₀ : trainingLoss X S ι Y W₀ = 1 / 2 := by
    have hY : ∀ i : Fin (d (Fin.last 3)), ‖Y i 0‖ ^ 2 + ‖Y i 1‖ ^ 2 = 1 := fun _ ↦ by simp [Y]
    rw [trainingLoss_def, submatrix_linearGNN, hW₀_prod, Matrix.zero_mul, zero_sub,
      Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_sq,
      sum_fin1 (by decide : d (Fin.last 3) = 1), Fin.sum_univ_two, hY, Fintype.card_fin, hd3]
    norm_num
  have hrel₀ : relativeLoss X S ι Y W₀ = 1 / 2 := by
    rw [relativeLoss_def, hloss₀, hopt, sub_zero]
  have hrel₀_pos : 0 < relativeLoss X S ι Y W₀ := by rw [hrel₀]; norm_num
  have hsuff : 16 * relativeLoss X S ι Y W₀ ≤
      initRadius W₀ ^ 2 *
        (initBeta W₀ / ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ 2).submatrix id ι) ^ 2) := by
    rw [hrel₀, hr_eq, hβ_eq, hR_sv, Fintype.card_fin, hd3]; norm_num
  obtain ⟨η₀₁, hη₀₁, hgd⟩ :=
    gradDescent_convergence (by decide : 0 < 2) hd X S ι Y hm_pos hR_nz hW₀_full hsuff
  obtain ⟨η₀₂, hη₀₂, hcomp⟩ :=
    gradDescent_iter_complexity (by decide : 0 < 2) hd X S ι Y hm_pos hR_nz hW₀_full hsuff
  refine ⟨G, S, X, ι, Y, W₀, hS, hd, hm_pos, hR_rank, hR_nz, hW₀_full, hrel₀_pos, hsuff,
    min η₀₁ η₀₂, lt_min hη₀₁ hη₀₂, fun η hη ↦ ?_⟩
  have hη1 : η ∈ Set.Ioo 0 η₀₁ := ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩
  have hη2 : η ∈ Set.Ioo 0 η₀₂ := ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_right _ _)⟩
  obtain ⟨hiter, htend, WStar, hWStar_ball, hWStar_zero, hWStar_tend, _⟩ := hgd η hη1
  obtain ⟨_, _, hlog⟩ := hcomp η hη2
  exact ⟨hiter, htend, hlog, WStar, hWStar_ball, hWStar_zero, hWStar_tend⟩

end Witness

end Papers.arxiv_2501_14440
