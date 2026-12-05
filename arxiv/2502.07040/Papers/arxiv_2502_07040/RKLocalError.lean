module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.ButcherLocalError

import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Runge–Kutta Local Truncation Error Bound (Proposition 5)

Formalization of Proposition 5 (`\label{theo:P5}`, `main.tex:903-913`) of
*High-order BUG dynamical low-rank integrators based on explicit Runge--Kutta methods*
(`arXiv:2502.07040v7`) under `HasLipschitzRHS` and `HasSmoothFlowRHS`.

## Main declarations

- `rk_local_error_le` (Proposition 5 on `Metric.closedBall 0 R`).
- `rk_local_error_le_closedBall` (Proposition 5 on `Metric.closedBall Y₀ R`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Papers.arxiv_2502_07040

/-! ### 1. Stage-Uniform Bounds for Autonomized Smooth ODEs -/

section StageUniformBounds

private noncomputable def stageNormBound {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ℕ}
    (T_rk : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (T_end L h₀ R : ℝ) : Fin s → ℝ
  | ⟨0, _⟩ => R
  | ⟨n + 1, hn⟩ => R + h₀ * ∑ j : Fin s,
      if j.1 < n + 1 then
        |T_rk.matrix ⟨n + 1, hn⟩ j| *
          (L * stageNormBound T_rk F T_end L h₀ R j + rhsNormAtInit F T_end 0)
      else 0
termination_by i => i.1
decreasing_by omega

private lemma stageNormBound_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ℕ}
    (T_rk : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (T_end L h₀ R : ℝ) (i : Fin s) :
    stageNormBound T_rk F T_end L h₀ R i = R + h₀ * ∑ j : Fin s,
      if j.1 < i.1 then
        |T_rk.matrix i j| *
          (L * stageNormBound T_rk F T_end L h₀ R j + rhsNormAtInit F T_end 0)
      else 0 := by
  rcases i with ⟨_ | n, hn⟩
  · simp [stageNormBound]
  · rw [stageNormBound]

private lemma stageNormBound_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {s : ℕ}
    (T_rk : ButcherTableau s) (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    {T_end L h₀ R : ℝ} (hL : 0 ≤ L) (hh₀ : 0 ≤ h₀) (hR : 0 ≤ R) (i : Fin s) :
    0 ≤ stageNormBound T_rk F T_end L h₀ R i := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stageNormBound_eq]
    exact add_nonneg hR (mul_nonneg hh₀ (Finset.sum_nonneg fun j _ ↦ by
      split_ifs with hj
      · exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hL (ih j.1 hj j.2))
          (rhsNormAtInit_nonneg F T_end 0))
      · exact le_rfl))

private lemma norm_explicitStagesNonauto_le_stageNormBound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s : ℕ} (T_rk : ButcherTableau s) {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ}
    {T_end L h₀ R : ℝ} (hF : HasLipschitzRHS F T_end L)
    {t_k u : ℝ} (hu : 0 ≤ u) (hu_le : u ≤ h₀)
    (hnodes : ∀ j : Fin s, t_k + u * T_rk.nodes j ∈ Set.Icc 0 T_end)
    {Z : Matrix ι κ ℝ} (hZ : Z ∈ Metric.closedBall (0 : Matrix ι κ ℝ) R) (i : Fin s) :
    ‖T_rk.explicitStagesNonauto F t_k u Z i‖ ≤ stageNormBound T_rk F T_end L h₀ R i := by
  rw [Metric.mem_closedBall, dist_zero_right] at hZ
  have hh₀ : 0 ≤ h₀ := hu.trans hu_le
  rcases i with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [T_rk.explicitStagesNonauto_apply, stageNormBound_eq]
    refine (norm_add_le _ _).trans (add_le_add hZ ?_)
    rw [norm_smul, Real.norm_of_nonneg hu]
    refine mul_le_mul hu_le ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      (norm_nonneg _) hh₀
    split_ifs with hj
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hlip := hF.lipschitz (hnodes j) (T_rk.explicitStagesNonauto F t_k u Z j) 0
      rw [sub_zero] at hlip
      have htri := (norm_le_norm_sub_add _ (F (t_k + u * T_rk.nodes j) 0)).trans
        (add_le_add hlip (norm_eval_le_rhsNormAtInit hF 0 (hnodes j)))
      exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left (ih j.1 hj j.2) hF.pos_L.le) le_rfl)
    · simp

private lemma explicitStage_mem_Icc_prod_closedBall {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s : ℕ} (T_rk : ButcherTableau s) (hT : T_rk.IsExplicit) (hnode : T_rk.IsNodeConsistent)
    (hnodes : ∀ j, T_rk.nodes j ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ R : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hR : 0 ≤ R)
    {t_k h u : ℝ} (ht_k : t_k ∈ Set.Icc 0 T_end) (hh : 0 < h) (hh₀ : h ≤ h₀)
    (hth : t_k + h ≤ T_end) (hu : u ∈ Set.Icc 0 h)
    {Z : Matrix ι κ ℝ} (hZ : Z ∈ Metric.closedBall (0 : Matrix ι κ ℝ) R) (i : Fin s) :
    T_rk.explicitStages (fun tx : ℝ × Matrix ι κ ℝ ↦ (1, F tx.1 tx.2)) u (t_k, Z) i ∈
      Set.Icc 0 T_end ×ˢ Metric.closedBall (0 : Matrix ι κ ℝ)
        (R + ∑ l : Fin s, stageNormBound T_rk F T_end L h₀ R l) := by
  rw [T_rk.explicitStages_autonomize hT hnode F t_k u Z i]
  have hnodes_u : ∀ j : Fin s, t_k + u * T_rk.nodes j ∈ Set.Icc 0 T_end := fun j ↦
    ⟨by nlinarith [ht_k.1, hu.1, (hnodes j).1], by nlinarith [hth, hu.1, hu.2, (hnodes j).2]⟩
  refine ⟨hnodes_u i, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hb :=
    norm_explicitStagesNonauto_le_stageNormBound T_rk hF hu.1 (hu.2.trans hh₀) hnodes_u hZ i
  have hsum := Finset.single_le_sum (f := stageNormBound T_rk F T_end L h₀ R)
    (fun l _ ↦ stageNormBound_nonneg T_rk F hF.pos_L.le (hh.le.trans hh₀) hR l) (Finset.mem_univ i)
  linarith

mutual
private noncomputable def stageSlopeBound {s : ℕ} (T_rk : ButcherTableau s) (M_F h₀ : ℝ)
    (i : Fin s) (r : ℕ) : ℝ :=
  match r with
  | 0 => M_F
  | k + 1 => ∑ c : OrderedFinpartition (k + 1),
      M_F * ∏ j : Fin c.length, stageDerivBound T_rk M_F h₀ i (c.partSize j)
termination_by (i.1, 2 * r + 1)
decreasing_by exact Prod.Lex.right _ (by have := c.partSize_le j; omega)

private noncomputable def stageDerivBound {s : ℕ} (T_rk : ButcherTableau s) (M_F h₀ : ℝ)
    (i : Fin s) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 =>
    h₀ * (∑ l : Fin s,
      if l.1 < i.1 then |T_rk.matrix i l| * stageSlopeBound T_rk M_F h₀ l (m + 1) else 0) +
      ((m + 1 : ℕ) : ℝ) * (∑ l : Fin s,
        if l.1 < i.1 then |T_rk.matrix i l| * stageSlopeBound T_rk M_F h₀ l m else 0)
termination_by (i.1, 2 * k)
decreasing_by
  · exact Prod.Lex.left _ _ (by assumption)
  · exact Prod.Lex.left _ _ (by assumption)
end

private lemma stageSlopeBound_nonneg {s : ℕ} (T_rk : ButcherTableau s) {M_F h₀ : ℝ}
    (hM : 0 ≤ M_F) (hh₀ : 0 ≤ h₀) (n : ℕ) :
    (∀ i : Fin s, i.1 ≤ n → ∀ r : ℕ, 0 ≤ stageSlopeBound T_rk M_F h₀ i r) ∧
      (∀ i : Fin s, i.1 ≤ n → ∀ k : ℕ, 0 ≤ stageDerivBound T_rk M_F h₀ i k) := by
  induction n with
  | zero =>
    have hD : ∀ i : Fin s, i.1 ≤ 0 → ∀ k : ℕ, 0 ≤ stageDerivBound T_rk M_F h₀ i k := fun i hi k ↦ by
      cases k with
      | zero => rw [stageDerivBound]
      | succ m =>
        rw [stageDerivBound]
        have hz1 : ∑ l : Fin s, (if l.1 < i.1 then
            |T_rk.matrix i l| * stageSlopeBound T_rk M_F h₀ l (m + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
        have hz2 : ∑ l : Fin s, (if l.1 < i.1 then
            |T_rk.matrix i l| * stageSlopeBound T_rk M_F h₀ l m else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
        rw [hz1, hz2, mul_zero, mul_zero, add_zero]
    have hS : ∀ i : Fin s, i.1 ≤ 0 → ∀ r : ℕ, 0 ≤ stageSlopeBound T_rk M_F h₀ i r := fun i hi r ↦ by
      cases r with
      | zero => simpa [stageSlopeBound] using hM
      | succ k =>
        rw [stageSlopeBound]
        exact Finset.sum_nonneg fun c _ ↦
          mul_nonneg hM (Finset.prod_nonneg fun j _ ↦ hD i hi (c.partSize j))
    exact ⟨hS, hD⟩
  | succ n ih =>
    have hD : ∀ i : Fin s, i.1 ≤ n + 1 → ∀ k : ℕ, 0 ≤ stageDerivBound T_rk M_F h₀ i k :=
      fun i hi k ↦ by
        cases k with
        | zero => rw [stageDerivBound]
        | succ m =>
          rw [stageDerivBound]
          refine add_nonneg (mul_nonneg hh₀ (Finset.sum_nonneg fun l _ ↦ ?_))
            (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ ↦ ?_)) <;>
          · split_ifs with hl
            exacts [mul_nonneg (abs_nonneg _) (ih.1 l (by omega) _), le_rfl]
    have hS : ∀ i : Fin s, i.1 ≤ n + 1 → ∀ r : ℕ, 0 ≤ stageSlopeBound T_rk M_F h₀ i r :=
      fun i hi r ↦ by
        cases r with
        | zero => simpa [stageSlopeBound] using hM
        | succ k =>
          rw [stageSlopeBound]
          exact Finset.sum_nonneg fun c _ ↦
            mul_nonneg hM (Finset.prod_nonneg fun j _ ↦ hD i hi (c.partSize j))
    exact ⟨hS, hD⟩

private lemma norm_iteratedDerivWithin_stage_and_slope_le {s p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T_rk : ButcherTableau s)
    {G : E → E} {s_t : Set E} (hG : ContDiffOn ℝ p G s_t) (hs_t : UniqueDiffOn ℝ s_t)
    {h h₀ M_F : ℝ} (hh : 0 < h) (hh₀ : h ≤ h₀) (hM_nn : 0 ≤ M_F) (y₀ : E)
    (hmaps : ∀ i : Fin s, Set.MapsTo (fun u : ℝ ↦ T_rk.explicitStages G u y₀ i) (Set.Icc 0 h) s_t)
    (hM_F : ∀ i : Fin s, ∀ u ∈ Set.Icc 0 h, ∀ j ≤ p,
      ‖iteratedFDerivWithin ℝ j G s_t (T_rk.explicitStages G u y₀ i)‖ ≤ M_F) :
    ∀ n : ℕ,
      (∀ i : Fin s, i.1 ≤ n → ∀ r ≤ p, ∀ u ∈ Set.Icc 0 h,
        ‖iteratedDerivWithin r (fun u' ↦ G (T_rk.explicitStages G u' y₀ i)) (Set.Icc 0 h) u‖ ≤
          stageSlopeBound T_rk M_F h₀ i r) ∧
      (∀ i : Fin s, i.1 ≤ n → ∀ k ≤ p, ∀ u ∈ Set.Icc 0 h, 1 ≤ k →
        ‖iteratedDerivWithin k (fun u' ↦ T_rk.explicitStages G u' y₀ i) (Set.Icc 0 h) u‖ ≤
          stageDerivBound T_rk M_F h₀ i k) := by
  have hs_u : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) h) := uniqueDiffOn_Icc hh
  have hh₀_nn : 0 ≤ h₀ := hh.le.trans hh₀
  have hstage_cd := contDiffOn_explicitStages_within T_rk hG y₀ hmaps
  have hK_cd : ∀ i : Fin s, ContDiffOn ℝ p (fun u : ℝ ↦ G (T_rk.explicitStages G u y₀ i))
      (Set.Icc 0 h) := fun i ↦ hG.comp (hstage_cd i) (hmaps i)
  have hderiv_step : ∀ (i : Fin s),
      (∀ l : Fin s, l.1 < i.1 → ∀ r ≤ p, ∀ u ∈ Set.Icc 0 h,
        ‖iteratedDerivWithin r (fun u' ↦ G (T_rk.explicitStages G u' y₀ l)) (Set.Icc 0 h) u‖ ≤
          stageSlopeBound T_rk M_F h₀ l r) →
      ∀ k ≤ p, ∀ u ∈ Set.Icc 0 h, 1 ≤ k →
        ‖iteratedDerivWithin k (fun u' ↦ T_rk.explicitStages G u' y₀ i) (Set.Icc 0 h) u‖ ≤
          stageDerivBound T_rk M_F h₀ i k := by
    intro i ih_prev k hkp u hu hk1
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    let g_i : ℝ → E := fun u' ↦ ∑ l : Fin s,
      if l.1 < i.1 then T_rk.matrix i l • G (T_rk.explicitStages G u' y₀ l) else 0
    have hfk_cd : ∀ l : Fin s, ContDiffOn ℝ p
        (fun u' ↦ if l.1 < i.1 then T_rk.matrix i l • G (T_rk.explicitStages G u' y₀ l) else 0)
        (Set.Icc 0 h) := fun l ↦ by
      by_cases hl : l.1 < i.1
      · simp only [hl, ↓reduceIte]; exact contDiffOn_const.smul (hK_cd l)
      · simp only [hl, ↓reduceIte]; exact contDiffOn_const
    have hg_cd : ContDiffOn ℝ p g_i (Set.Icc 0 h) := ContDiffOn.sum fun l _ ↦ hfk_cd l
    have hY_eq : (fun u' : ℝ ↦ T_rk.explicitStages G u' y₀ i) = fun u' : ℝ ↦ y₀ + u' • g_i u' := by
      ext u'; exact T_rk.explicitStages_apply G u' y₀ i
    rw [hY_eq, iteratedDerivWithin_const_add (Nat.succ_pos m),
      iteratedDerivWithin_id_smul hu hs_u ((hg_cd.of_le (by exact_mod_cast hkp)) u hu)]
    have hg_bound : ∀ q ≤ m + 1,
        ‖iteratedDerivWithin q g_i (Set.Icc 0 h) u‖ ≤ ∑ l : Fin s,
          if l.1 < i.1 then |T_rk.matrix i l| * stageSlopeBound T_rk M_F h₀ l q else 0 := by
      intro q hqm; have hqp : q ≤ p := hqm.trans hkp
      rw [iteratedDerivWithin_fun_sum hu hs_u fun l _ ↦
        ((hfk_cd l).of_le (by exact_mod_cast hqp)) u hu]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      by_cases hl : l.1 < i.1
      · simp only [hl, ↓reduceIte, iteratedDerivWithin_fun_const_smul_field, norm_smul,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih_prev l hl q hqp u hu) (abs_nonneg _)
      · simp only [hl, ↓reduceIte, iteratedDerivWithin_const]; simp
    have htri : ‖u • iteratedDerivWithin (m + 1) g_i (Set.Icc 0 h) u +
          ((m + 1 : ℕ) : ℝ) • iteratedDerivWithin m g_i (Set.Icc 0 h) u‖ ≤
        h₀ * ‖iteratedDerivWithin (m + 1) g_i (Set.Icc 0 h) u‖ +
          ((m + 1 : ℕ) : ℝ) * ‖iteratedDerivWithin m g_i (Set.Icc 0 h) u‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg hu.1]
        exact mul_le_mul_of_nonneg_right (hu.2.trans hh₀) (norm_nonneg _)
      · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [stageDerivBound]
    exact htri.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hg_bound (m + 1) le_rfl) hh₀_nn)
      (mul_le_mul_of_nonneg_left (hg_bound m (Nat.le_succ m)) (Nat.cast_nonneg _)))
  have hslope_step : ∀ (i : Fin s),
      (∀ k ≤ p, ∀ u ∈ Set.Icc 0 h, 1 ≤ k →
        ‖iteratedDerivWithin k (fun u' ↦ T_rk.explicitStages G u' y₀ i) (Set.Icc 0 h) u‖ ≤
          stageDerivBound T_rk M_F h₀ i k) →
      ∀ r ≤ p, ∀ u ∈ Set.Icc 0 h,
        ‖iteratedDerivWithin r (fun u' ↦ G (T_rk.explicitStages G u' y₀ i)) (Set.Icc 0 h) u‖ ≤
          stageSlopeBound T_rk M_F h₀ i r := by
    intro i hD_i r hrp u hu
    cases r with
    | zero =>
      rw [iteratedDerivWithin_zero, stageSlopeBound]
      simpa only [norm_iteratedFDerivWithin_zero] using hM_F i u hu 0 (Nat.zero_le p)
    | succ k =>
      have hfaa := iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
        (t := s_t) (n := (p : ℕ∞ω)) (i := k + 1)
        (hG (T_rk.explicitStages G u y₀ i) (hmaps i hu))
        ((hstage_cd i) u hu) hs_t hs_u hu (hmaps i) (by exact_mod_cast hrp)
      change ‖iteratedDerivWithin (k + 1)
        (G ∘ fun u' ↦ T_rk.explicitStages G u' y₀ i) (Set.Icc 0 h) u‖ ≤ _
      rw [hfaa, stageSlopeBound]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul (hM_F i u hu c.length (c.length_le.trans hrp)) ?_
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM_nn
      exact Finset.prod_le_prod₀ (fun (_ : Fin c.length) _ ↦ norm_nonneg _) fun j _ ↦
        hD_i (c.partSize j) ((c.partSize_le j).trans hrp) u hu (c.partSize_pos j)
  intro n
  induction n with
  | zero =>
    have hD : ∀ i : Fin s, i.1 ≤ 0 → ∀ k ≤ p, ∀ u ∈ Set.Icc 0 h, 1 ≤ k →
        ‖iteratedDerivWithin k (fun u' ↦ T_rk.explicitStages G u' y₀ i) (Set.Icc 0 h) u‖ ≤
          stageDerivBound T_rk M_F h₀ i k :=
      fun i hi ↦ hderiv_step i fun l hl ↦ absurd hl (by omega)
    exact ⟨fun i hi ↦ hslope_step i (hD i hi), hD⟩
  | succ n ih =>
    have hD : ∀ i : Fin s, i.1 ≤ n + 1 → ∀ k ≤ p, ∀ u ∈ Set.Icc 0 h, 1 ≤ k →
        ‖iteratedDerivWithin k (fun u' ↦ T_rk.explicitStages G u' y₀ i) (Set.Icc 0 h) u‖ ≤
          stageDerivBound T_rk M_F h₀ i k :=
      fun i hi ↦ hderiv_step i fun l hl ↦ ih.1 l (by omega)
    exact ⟨fun i hi ↦ hslope_step i (hD i hi), hD⟩

end StageUniformBounds

/-! ### 2. Proposition 5: RK Local Truncation Error -/

section Proposition5

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Proposition 5 (`\label{theo:P5}`, `main.tex:903-913`)**: under Assumption 1
(`HasLipschitzRHS`) and localized Assumption 2 (`HasSmoothFlowRHS`), the local truncation error
of an explicit Runge–Kutta method of order `p ≥ 1` with stage nodes in `[0, 1]` satisfies
`‖Z_{k+1} - Φ^{t_k → t_k + h}_F(Z_k)‖_F ≤ C_L h^{p+1}` uniformly for all `t_k ∈ [0, T_end]`,
`h ∈ (0, h₀]` with `t_k + h ≤ T_end`, and `Z ∈ closedBall 0 R`. -/
theorem rk_local_error_le {s p : ℕ} {T_rk : ButcherTableau s}
    (hT : T_rk.IsExplicit) (hord : T_rk.HasFaaButcherOrder p) (hp : 1 ≤ p)
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ R : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hF_smooth : HasSmoothFlowRHS p T_end F)
    (hh₀ : 0 < h₀) (hR : 0 ≤ R) :
    ∃ C_L > 0, ∀ t_k ∈ Set.Icc 0 T_end, ∀ h ∈ Set.Ioc 0 h₀, t_k + h ≤ T_end →
      ∀ Z ∈ Metric.closedBall (0 : Matrix ι κ ℝ) R,
        ‖T_rk.explicitStepNonauto F t_k h Z - exactFlow F T_end t_k (t_k + h) Z‖ ≤
          C_L * h ^ (p + 1) := by
  by_cases hT_pos : 0 < T_end
  · let F_aut : ℝ × Matrix ι κ ℝ → ℝ × Matrix ι κ ℝ := fun tx ↦ (1, F tx.1 tx.2)
    let S_aut : Set (ℝ × Matrix ι κ ℝ) := Set.Icc 0 T_end ×ˢ Set.univ
    have hS_aut_ud : UniqueDiffOn ℝ S_aut := (uniqueDiffOn_Icc hT_pos).prod uniqueDiffOn_univ
    have hF_aut_cd : ContDiffOn ℝ p F_aut S_aut := contDiffOn_const.prodMk hF_smooth.contDiffOn
    let R_stage : ℝ := R + ∑ i : Fin s, stageNormBound T_rk F T_end L h₀ R i
    have hR_stage_nn : 0 ≤ R_stage :=
      add_nonneg hR (Finset.sum_nonneg fun i _ ↦
        stageNormBound_nonneg T_rk F hF.pos_L.le hh₀.le hR i)
    let K_stage : Set (ℝ × Matrix ι κ ℝ) :=
      Set.Icc 0 T_end ×ˢ Metric.closedBall (0 : Matrix ι κ ℝ) R_stage
    have hKs_comp : IsCompact K_stage := isCompact_Icc.prod (isCompact_closedBall 0 R_stage)
    have hKs_ne : K_stage.Nonempty :=
      ⟨(0, 0), ⟨le_rfl, hT_pos.le⟩, Metric.mem_closedBall_self hR_stage_nn⟩
    have hKs_sub : K_stage ⊆ S_aut := fun _ hx ↦ ⟨hx.1, Set.mem_univ _⟩
    have hF_deriv_bnd : ∀ j ≤ p, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K_stage,
        ‖iteratedFDerivWithin ℝ j F_aut S_aut y‖ ≤ M := fun j hj ↦ by
      have hcont : ContinuousOn (fun y ↦ ‖iteratedFDerivWithin ℝ j F_aut S_aut y‖) K_stage :=
        ((hF_aut_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          hS_aut_ud).mono hKs_sub).norm
      obtain ⟨y_m, _, hy_m⟩ := hKs_comp.exists_isMaxOn hKs_ne hcont
      exact ⟨‖iteratedFDerivWithin ℝ j F_aut S_aut y_m‖, norm_nonneg _, fun y hy ↦
        isMaxOn_iff.mp hy_m y hy⟩
    choose M_arr hM_arr_nn hM_arr_bnd using fun j : Fin (p + 1) ↦
      hF_deriv_bnd j.1 (Nat.le_of_lt_succ j.2)
    let M_F : ℝ := ∑ j : Fin (p + 1), M_arr j
    have hM_F_nn : 0 ≤ M_F := Finset.sum_nonneg fun j _ ↦ hM_arr_nn j
    have hM_F_bnd : ∀ j ≤ p, ∀ y ∈ K_stage,
        ‖iteratedFDerivWithin ℝ j F_aut S_aut y‖ ≤ M_F := fun j hj y hy ↦
      (hM_arr_bnd ⟨j, Nat.lt_succ_of_le hj⟩ y hy).trans
        (Finset.single_le_sum (fun k _ ↦ hM_arr_nn k)
          (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (p + 1))))
    let M_num : ℝ := ∑ i : Fin s, |T_rk.weights i| * stageSlopeBound T_rk M_F h₀ i p
    let R_exact : ℝ := (R + rhsNormAtInit F T_end 0 * T_end) * Real.exp (L * T_end)
    have hR_exact_nn : 0 ≤ R_exact :=
      mul_nonneg (add_nonneg hR (mul_nonneg (rhsNormAtInit_nonneg F T_end 0) hT_pos.le))
        (Real.exp_pos _).le
    let K_orb : Set (ℝ × Matrix ι κ ℝ) :=
      Set.Icc 0 T_end ×ˢ Metric.closedBall (0 : Matrix ι κ ℝ) R_exact
    have hKo_comp : IsCompact K_orb := isCompact_Icc.prod (isCompact_closedBall 0 R_exact)
    have hKo_ne : K_orb.Nonempty :=
      ⟨(0, 0), ⟨le_rfl, hT_pos.le⟩, Metric.mem_closedBall_self hR_exact_nn⟩
    have hKo_sub : K_orb ⊆ S_aut := fun _ hx ↦ ⟨hx.1, Set.mem_univ _⟩
    let maj : ℝ × Matrix ι κ ℝ → ℝ :=
      fun y ↦ ∑ τ : ButcherTableau.FaaTree (p + 1), elemDiffWithinMajorant F_aut S_aut τ y
    have hmaj_cont : ContinuousOn maj K_orb :=
      (continuousOn_finsetSum Finset.univ fun τ _ ↦
        continuousOn_elemDiffWithinMajorant hF_aut_cd hS_aut_ud τ le_rfl).mono hKo_sub
    obtain ⟨y_max, _, hmax_exact⟩ := hKo_comp.exists_isMaxOn hKo_ne hmaj_cont
    let M_exact : ℝ := max 0 (maj y_max)
    let C_L : ℝ := M_num / (p.factorial : ℝ) + M_exact / ((p + 1).factorial : ℝ) + 1
    have hM_num_nn : 0 ≤ M_num := Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
      ((stageSlopeBound_nonneg T_rk hM_F_nn hh₀.le s).1 i (Nat.le_of_lt i.isLt) p)
    have hM_exact_nn : 0 ≤ M_exact := le_max_left _ _
    refine ⟨C_L, by positivity, fun t_k ht_k h hh hth Z hZ ↦ ?_⟩
    let γ : ℝ → ℝ × Matrix ι κ ℝ := fun τ ↦ (t_k + τ, exactFlow F T_end t_k (t_k + τ) Z)
    have hγ0 : γ 0 = (t_k, Z) := by simp [γ, exactFlow_self F ht_k Z]
    have hmaps_t : Set.MapsTo (fun τ : ℝ ↦ t_k + τ) (Set.Icc 0 h) (Set.Icc 0 T_end) :=
      fun τ hτ ↦ ⟨by linarith [ht_k.1, hτ.1], by linarith [hτ.2, hth]⟩
    have hγ_maps : Set.MapsTo γ (Set.Icc 0 h) S_aut := fun τ hτ ↦ ⟨hmaps_t hτ, Set.mem_univ _⟩
    have hγ_ode : ∀ τ ∈ Set.Icc 0 h, HasDerivWithinAt γ (F_aut (γ τ)) (Set.Icc 0 h) τ :=
      fun τ hτ ↦ by
        have hshift : HasDerivWithinAt (fun s : ℝ ↦ t_k + s) 1 (Set.Icc 0 h) τ :=
          (hasDerivWithinAt_id τ (Set.Icc 0 h)).const_add t_k
        exact hshift.prodMk (((hasDerivWithinAt_exactFlow hF ht_k Z (hmaps_t hτ)).scomp τ
          hshift hmaps_t).congr_deriv (one_smul ℝ _))
    have huncurry : ContDiffOn ℝ ((p : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun _ : ℝ ↦ F_aut)
        (Set.Icc 0 h ×ˢ S_aut) := hF_aut_cd.comp contDiffOn_snd fun _ hx ↦ hx.2
    have hγ_cd : ContDiffOn ℝ p γ (Set.Icc 0 h) :=
      ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (p : ℕ∞)) huncurry hγ_ode hγ_maps
    have hstage_K : ∀ i : Fin s, ∀ u ∈ Set.Icc 0 h,
        T_rk.explicitStages F_aut u (γ 0) i ∈ K_stage := fun i u hu ↦ by
      rw [hγ0]
      exact explicitStage_mem_Icc_prod_closedBall T_rk hT hord.isNodeConsistent hnodes hF hR
        ht_k hh.1 hh.2 hth hu hZ i
    have hmaps_stage : ∀ i : Fin s,
        Set.MapsTo (fun u : ℝ ↦ T_rk.explicitStages F_aut u (γ 0) i) (Set.Icc 0 h) S_aut :=
      fun i u hu ↦ hKs_sub (hstage_K i u hu)
    have hγ_orb : Set.MapsTo γ (Set.Icc 0 h) K_orb := fun τ hτ ↦ by
      refine ⟨hmaps_t hτ, ?_⟩; rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_exactFlow_le_gronwall hF ht_k (hmaps_t hτ) (by linarith [hτ.1]) hZ
    have hslope_bnd := (norm_iteratedDerivWithin_stage_and_slope_le T_rk hF_aut_cd hS_aut_ud
      hh.1 hh.2 hM_F_nn (γ 0) hmaps_stage
      (fun i u hu j hj ↦ hM_F_bnd j hj _ (hstage_K i u hu)) s).1
    have hcd_i := contDiffOn_explicitStages_within T_rk hF_aut_cd (γ 0) hmaps_stage
    have hM_num_bnd : ∀ u ∈ Set.Icc 0 h, ‖iteratedDerivWithin p
        (fun u' ↦ ∑ i : Fin s, T_rk.weights i • F_aut (T_rk.explicitStages F_aut u' (γ 0) i))
        (Set.Icc 0 h) u‖ ≤ M_num := fun u hu ↦ by
      have hterm_cd : ∀ i : Fin s, ContDiffWithinAt ℝ (p : ℕ∞ω)
          (fun u' : ℝ ↦ T_rk.weights i • F_aut (T_rk.explicitStages F_aut u' (γ 0) i))
          (Set.Icc 0 h) u := fun i ↦
        (contDiffOn_const (c := T_rk.weights i)).smul
          (hF_aut_cd.comp (hcd_i i) (hmaps_stage i)) u hu
      rw [iteratedDerivWithin_fun_sum hu (uniqueDiffOn_Icc hh.1) fun i _ ↦ hterm_cd i]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [iteratedDerivWithin_fun_const_smul_field, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hslope_bnd i (Nat.le_of_lt i.isLt) p le_rfl u hu)
        (abs_nonneg _)
    have hM_exact_bnd : ∀ τ ∈ Set.Icc 0 h,
        ‖∑ t : ButcherTableau.FaaTree (p + 1), elemDiffWithin F_aut S_aut t (γ τ)‖ ≤ M_exact :=
      fun τ hτ ↦ (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun t _ ↦ norm_elemDiffWithin_le_majorant F_aut S_aut t (γ τ)).trans
          ((isMaxOn_iff.mp hmax_exact (γ τ) (hγ_orb hτ)).trans (le_max_right _ _)))
    have herr := norm_explicitStep_local_error_within_le hT hord hp hF_aut_cd hS_aut_ud hh.1
      hmaps_stage hγ_maps hγ_cd hγ_ode hM_num_bnd hM_exact_bnd
    rw [hγ0, T_rk.explicitStep_autonomize hT hord.isNodeConsistent (hord.isOrderOne hp)
      F t_k h Z] at herr
    refine (norm_snd_le (((t_k + h, T_rk.explicitStepNonauto F t_k h Z) :
      ℝ × Matrix ι κ ℝ) - γ h)).trans (herr.trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg hh.1.le (p + 1))))
    dsimp only [C_L]; linarith
  · exact ⟨1, zero_lt_one, fun t_k ht_k h hh hth Z _ ↦ by exfalso; linarith [ht_k.1, hh.1]⟩

/-- Arbitrary-center variant of Proposition 5: local truncation error on
`Metric.closedBall Y₀ R`. -/
theorem rk_local_error_le_closedBall {s p : ℕ} {T_rk : ButcherTableau s}
    (hT : T_rk.IsExplicit) (hord : T_rk.HasFaaButcherOrder p) (hp : 1 ≤ p)
    (hnodes : ∀ i, T_rk.nodes i ∈ Set.Icc 0 1)
    {F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ} {T_end L h₀ : ℝ}
    (hF : HasLipschitzRHS F T_end L) (hF_smooth : HasSmoothFlowRHS p T_end F)
    (hh₀ : 0 < h₀) (Y₀ : Matrix ι κ ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_L > 0, ∀ t_k ∈ Set.Icc 0 T_end, ∀ h ∈ Set.Ioc 0 h₀, t_k + h ≤ T_end →
      ∀ Z ∈ Metric.closedBall Y₀ R,
        ‖T_rk.explicitStepNonauto F t_k h Z - exactFlow F T_end t_k (t_k + h) Z‖ ≤
          C_L * h ^ (p + 1) := by
  obtain ⟨C_L, hCL_pos, hCL⟩ :=
    rk_local_error_le hT hord hp hnodes hF hF_smooth hh₀ (by positivity : 0 ≤ ‖Y₀‖ + R)
  refine ⟨C_L, hCL_pos, fun t_k ht_k h hh hth Z hZ ↦ hCL t_k ht_k h hh hth Z ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hZ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_norm_sub_add Z Y₀).trans (add_le_add hZ le_rfl |>.trans_eq (add_comm _ _))

end Proposition5

end Papers.arxiv_2502_07040
