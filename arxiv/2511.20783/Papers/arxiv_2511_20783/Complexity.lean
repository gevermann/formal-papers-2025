/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson E. Schwertner, Francisco N. C.
   Sobral, "A derivative-free trust-region approach for Low Order-Value Optimization problems",
   arXiv:2511.20783, https://arxiv.org/abs/2511.20783. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20783.Convergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Worst-Case Iteration Complexity for Derivative-Free LOVO

Formalizes Sections 4.1–4.2 of Schwertner and Sobral (*A derivative-free trust-region approach for
Low Order-Value Optimization problems*, `arXiv:2511.20783v2`):

- Stationarity measure bridges (`lema_medidas_estacionaridade`, `lema_pi_lim_inferior`) and the
  `πf`-prefix lower bound on `Δ_k` (`corolario_Delta_min_piF_prefix`).
- Iteration partition (`finset_range_partition`), successful iteration bound
  (`teorema_limitante_bem_sucedidas`), and sharp repaired non-successful iteration bound
  (`card_accAdjFinset_le`, `teorema_limitante_outras_iteracoes`).
- Explicit iteration bound `iterComplexityBound`, monotonicity (`iterComplexityBound_mono`), and
  `O(max{κ_g, L} κ_g^2 ε^{-2})` worst-case iteration complexity (`teorema_pior_caso_explicit`,
  `teorema_pior_caso`, with exponent compatibility `zpow_neg_two_eq_inv_sq` and
  `zpow_neg_two_eq_rpow`).

Model gradient accuracy bridges and Section 4.3 function-evaluation complexity (Theorem 4.8) live
in `Papers.«arxiv-2511.20783».EvalComplexity`.

All theorems hold under standard Lean axioms.
-/

public section

open Filter Asymptotics
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_20783

section StationarityAndPrefix

variable {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}

/-- Discrepancy bound `|π_k - π_k^f| ≤ κ_g * δ_k` between model stationarity `π_k` and objective
stationarity `π_k^f`. -/
theorem lema_medidas_estacionaridade {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (k : ℕ) :
    |run.π k - run.πf k| ≤ asm.κ_g * run.δ k :=
  abs_pi_sub_piF_le asm k

/-- At any non-criticality iteration `k`, `ε ≤ π_k^f` implies `c₂ * ε ≤ π_k` where
`c₂ = 1 / (1 + κ_g * β)`. -/
theorem lema_pi_lim_inferior {run : LowderRun P params} (asm : LovoAssumptions P params run)
    {k : ℕ} (hncrit : run.isNonCrit k) {ε : ℝ} (hπf : ε ≤ run.πf k) :
    asm.c₂ * ε ≤ run.π k := by
  rw [LowderRun.isNonCrit_def] at hncrit
  have hdiff : run.πf k - run.π k ≤ asm.κ_g * run.δ k :=
    (abs_le.mp (by simpa only [abs_sub_comm] using lema_medidas_estacionaridade asm k)).2
  have hden_pos : 0 < 1 + asm.κ_g * params.β := by nlinarith [asm.κ_g_pos, params.β_pos]
  have hκδ := mul_le_mul_of_nonneg_left hncrit asm.κ_g_pos.le
  rw [asm.c₂_def, one_div]
  exact (inv_mul_le_iff₀ hden_pos).mpr (by linarith)

private lemma noncrit_radii_cases (run : LowderRun P params) {k : ℕ}
    (hncrit : run.isNonCrit k) :
    (run.Γ_mid k ≤ params.Γ_max ∧ params.η ≤ run.ρ k ∧ run.idx (k + 1) ≠ run.idx k ∧
      run.δ (k + 1) = params.τ₄ * run.δ k ∧ run.Δ (k + 1) = params.τ₄ * run.Δ k ∧
      run.Γ (k + 1) = run.Γ_mid k + 1) ∨
    (run.Γ (k + 1) = run.Γ_mid k ∧
      ((run.ρ k < params.η₁ ∧
          run.δ (k + 1) = params.τ₁ * run.δ k ∧ run.Δ (k + 1) = params.τ₁ * run.Δ k) ∨
       (params.η₁ ≤ run.ρ k ∧ params.η₂ < run.ρ k ∧ ‖run.d k‖ = run.Δ k ∧
          run.δ (k + 1) = params.τ₃ * run.δ k ∧ run.Δ (k + 1) = params.τ₃ * run.Δ k) ∨
       (params.η₁ ≤ run.ρ k ∧ ¬(params.η₂ < run.ρ k ∧ ‖run.d k‖ = run.Δ k) ∧
          run.δ (k + 1) = run.δ k ∧ run.Δ (k + 1) = run.Δ k))) := by
  rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hncrit
  obtain ⟨_, _, _, _, hadj⟩ := run.step_noncriticality k hncrit
  dsimp only at hadj; rw [← LowderRun.Γ_mid_def] at hadj
  split_ifs at hadj with ha hρ1 hρ2
  · exact Or.inl ⟨ha.2.2, ha.1, ha.2.1, hadj⟩
  · exact Or.inr ⟨hadj.1, Or.inl ⟨hρ1, hadj.2⟩⟩
  · exact Or.inr ⟨hadj.1, Or.inr (Or.inl ⟨not_lt.mp hρ1, hρ2.1, hρ2.2, hadj.2⟩)⟩
  · exact Or.inr ⟨hadj.1, Or.inr (Or.inr ⟨not_lt.mp hρ1, hρ2, hadj.2⟩)⟩

private lemma isNonCrit_of_mem_succSetAll {run : LowderRun P params} {k : ℕ}
    (hk : k ∈ run.succSetAll) : run.isNonCrit k := by
  rw [LowderRun.isNonCrit_def, LowderRun.π_def]
  by_contra hlt; push Not at hlt
  have hρ := (run.step_criticality k hlt).2.2.1
  have hη₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  rw [LowderRun.mem_succSetAll_iff] at hk; linarith

private lemma Δ_le_Δ_succ_of_succ (run : LowderRun P params) {j : ℕ}
    (hj : j ∈ run.succSetAll) : run.Δ j ≤ run.Δ (j + 1) := by
  have hΔj := (run.Δ_pos j).le
  have hnc := isNonCrit_of_mem_succSetAll hj
  rw [LowderRun.mem_succSetAll_iff] at hj
  rcases noncrit_radii_cases run hnc with
    ⟨_, _, _, _, hΔ, _⟩ | ⟨_, ⟨hρ1, _⟩ | ⟨_, _, _, _, hΔ⟩ | ⟨_, _, _, hΔ⟩⟩
  · rw [hΔ]; exact le_mul_of_one_le_left hΔj (params.one_le_τ₃.trans params.τ₃_le_τ₄)
  · exact absurd hρ1 (not_lt.mpr hj)
  · rw [hΔ]; exact le_mul_of_one_le_left hΔj params.one_le_τ₃
  · rw [hΔ]

private lemma τ₁_mul_Δ_le_Δ_succ (run : LowderRun P params) (j : ℕ) :
    params.τ₁ * run.Δ j ≤ run.Δ (j + 1) := by
  have hΔj := (run.Δ_pos j).le
  have hτ₁_one : params.τ₁ ≤ 1 := params.τ₁_le_τ₂.trans params.τ₂_lt_one.le
  have hτ₁_τ₃ : params.τ₁ ≤ params.τ₃ := hτ₁_one.trans params.one_le_τ₃
  by_cases hcrit : run.δ j > params.β * run.π j
  · exact (run.step_criticality j hcrit).2.2.2.2.2.1
  · rcases noncrit_radii_cases run (not_lt.mp hcrit) with
      ⟨_, _, _, _, hΔ, _⟩ | ⟨_, ⟨_, _, hΔ⟩ | ⟨_, _, _, _, hΔ⟩ | ⟨_, _, _, hΔ⟩⟩
    · rw [hΔ]; exact mul_le_mul_of_nonneg_right (hτ₁_τ₃.trans params.τ₃_le_τ₄) hΔj
    · rw [hΔ]
    · rw [hΔ]; exact mul_le_mul_of_nonneg_right hτ₁_τ₃ hΔj
    · rw [hΔ]; exact mul_le_of_le_one_left hΔj hτ₁_one

/-- Prefix lower bound on `Δ_k` in terms of `π_j^f`: if `ε ≤ π_j^f` for all `j < k`, then
`asm.Δ_min (asm.c₂ * ε) ≤ run.Δ k`. -/
theorem corolario_Delta_min_piF_prefix {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {ε : ℝ} (_hε : 0 < ε) {k : ℕ}
    (hπf : ∀ j < k, ε ≤ run.πf j) :
    asm.Δ_min (asm.c₂ * ε) ≤ run.Δ k := by
  let ε₂ : ℝ := asm.c₂ * ε
  let T : ℝ :=
    min (ε₂ / asm.κ_H) (min ((1 - params.η₁) * ε₂ / asm.c₁) (min (params.β * ε₂) 1))
  have hT_κ : T ≤ ε₂ / asm.κ_H := min_le_left _ _
  have hT_c₁ : T ≤ (1 - params.η₁) * ε₂ / asm.c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hT_β : T ≤ params.β * ε₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_one : T ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΔmin_le : asm.Δ_min ε₂ ≤ params.τ₁ * T := by rw [asm.Δ_min_def]; exact min_le_right _ _
  induction k with
  | zero => rw [asm.Δ_min_def, run.Δ_zero]; exact min_le_left _ _
  | succ j ih =>
      have hj_lt : j < j + 1 := Nat.lt_succ_self j
      have hπfj : ε ≤ run.πf j := hπf j hj_lt
      have ih' := ih fun m hm ↦ hπf m (hm.trans hj_lt)
      by_cases hcrit : run.δ j > params.β * run.π j
      · have hδ1 := (run.step_criticality j hcrit).2.2.2.2.1
        have hdiff : run.πf j - run.π j ≤ asm.κ_g * run.δ j :=
          (abs_le.mp (by simpa only [abs_sub_comm] using lema_medidas_estacionaridade asm j)).2
        have hπ_lt : run.π j < run.δ j / params.β := (lt_div_iff₀ params.β_pos).mpr (by linarith)
        have hε_lt : ε * params.β < (1 + asm.κ_g * params.β) * run.δ j := by
          have h1 : ε < run.δ j / params.β + asm.κ_g * run.δ j := by linarith
          have h2 := mul_lt_mul_of_pos_right h1 params.β_pos
          nlinarith [div_mul_cancel₀ (run.δ j) params.β_pos.ne']
        have hδ_gt : params.β * ε₂ < run.δ j := by
          have hden : 0 < 1 + asm.κ_g * params.β := by nlinarith [asm.κ_g_pos, params.β_pos]
          calc params.β * ε₂ = (ε * params.β) / (1 + asm.κ_g * params.β) := by
                dsimp only [ε₂]; rw [asm.c₂_def]; ring
            _ < run.δ j := (div_lt_iff₀' hden).mpr hε_lt
        have h1 : params.τ₁ * T ≤ run.δ (j + 1) := by
          rw [hδ1]; exact mul_le_mul_of_nonneg_left (hT_β.trans_lt hδ_gt).le params.τ₁_pos.le
        exact hΔmin_le.trans (h1.trans (run.δ_le_Δ (j + 1)))
      · have hnc : run.isNonCrit j := by rw [LowderRun.isNonCrit_def]; exact not_lt.mp hcrit
        have hπj := lema_pi_lim_inferior asm hnc hπfj
        by_cases hΔj : run.Δ j ≤ T
        · have hκ : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
          have h1η₁ : 0 ≤ 1 - params.η₁ := sub_nonneg.mpr params.η₁_lt_one.le
          exact ih'.trans (Δ_le_Δ_succ_of_succ run (lema_Delta_sucesso asm <|
            le_min (hΔj.trans (hT_κ.trans (div_le_div_of_nonneg_right hπj hκ.le)))
              (le_min (hΔj.trans (hT_c₁.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hπj h1η₁) asm.c₁_pos.le)))
              (le_min (hΔj.trans (hT_β.trans (mul_le_mul_of_nonneg_left hπj params.β_pos.le)))
                (hΔj.trans hT_one)))))
        · push Not at hΔj
          exact hΔmin_le.trans ((mul_le_mul_of_nonneg_left hΔj.le params.τ₁_pos.le).trans
            (τ₁_mul_Δ_le_Δ_succ run j))

end StationarityAndPrefix

section PartitionAndSuccessful

variable {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}

/-- Partition and disjointness properties of the iteration classification finsets on
`Finset.range k_ε`. -/
theorem finset_range_partition (run : LowderRun P params) (k_ε : ℕ) :
    (succFinset run k_ε ∪ nonSuccFinset run k_ε = Finset.range k_ε) ∧
    Disjoint (succFinset run k_ε) (nonSuccFinset run k_ε) ∧
    Disjoint (succAdjFinset run k_ε) (succNonAdjFinset run k_ε) ∧
    Disjoint (unsuccFinset run k_ε) (accNonAdjFinset run k_ε) ∧
    Disjoint (critFinset run k_ε) (redFinset run k_ε) ∧
    Disjoint (critFinset run k_ε) (accAdjFinset run k_ε) ∧
    Disjoint (redFinset run k_ε) (accAdjFinset run k_ε) ∧
    k_ε = (succFinset run k_ε).card + (nonSuccFinset run k_ε).card := by
  have hη := params.η_lt_η₁
  have h1 : Disjoint (succAdjFinset run k_ε) (succNonAdjFinset run k_ε) :=
    Finset.disjoint_left.mpr fun k hA hB ↦ by
      simp only [mem_succAdjFinset_iff, mem_succNonAdjFinset_iff] at hA hB; exact hB.2.2.2 hA.2.2.2
  have h2 : Disjoint (unsuccFinset run k_ε) (accNonAdjFinset run k_ε) :=
    Finset.disjoint_left.mpr fun k hA hB ↦ by
      simp only [mem_unsuccFinset_iff, mem_accNonAdjFinset_iff] at hA hB; linarith
  have h3 : Disjoint (critFinset run k_ε) (redFinset run k_ε) :=
    Finset.disjoint_left.mpr fun k hA hB ↦ by
      simp only [mem_critFinset_iff, mem_redFinset_iff, mem_unsuccFinset_iff,
        mem_accNonAdjFinset_iff, LowderRun.isNonCrit_def] at hA hB
      rcases hB with ⟨_, hle, _⟩ | ⟨_, hle, _⟩ <;> linarith
  have h4 : Disjoint (critFinset run k_ε) (accAdjFinset run k_ε) :=
    Finset.disjoint_left.mpr fun k hA hB ↦ by
      simp only [mem_critFinset_iff, mem_accAdjFinset_iff, LowderRun.isNonCrit_def] at hA hB
      linarith
  have h5 : Disjoint (redFinset run k_ε) (accAdjFinset run k_ε) :=
    Finset.disjoint_left.mpr fun k hA hB ↦ by
      simp only [mem_redFinset_iff, mem_unsuccFinset_iff, mem_accNonAdjFinset_iff,
        mem_accAdjFinset_iff] at hA hB
      rcases hA with ⟨_, _, hlt⟩ | ⟨_, _, _, _, hnot⟩
      · linarith
      · exact hnot hB.2.2.2.2
  have hdisj : Disjoint (succFinset run k_ε) (nonSuccFinset run k_ε) :=
    Finset.disjoint_left.mpr fun k hS hN ↦ by
      simp only [mem_succFinset_iff, mem_succAdjFinset_iff, mem_succNonAdjFinset_iff,
        mem_nonSuccFinset_iff, mem_critFinset_iff, mem_redFinset_iff, mem_unsuccFinset_iff,
        mem_accNonAdjFinset_iff, mem_accAdjFinset_iff, LowderRun.isNonCrit_def] at hS hN
      rcases hS with ⟨_, _, hρ1, _⟩ | ⟨_, _, hρ1, _⟩ <;>
        rcases hN with ⟨_, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _, _, _⟩) | ⟨_, _, _, _, _⟩ <;> linarith
  have hunion : succFinset run k_ε ∪ nonSuccFinset run k_ε = Finset.range k_ε := by
    ext k
    simp only [Finset.mem_union, mem_succFinset_iff, mem_succAdjFinset_iff,
      mem_succNonAdjFinset_iff, mem_nonSuccFinset_iff, mem_critFinset_iff, mem_redFinset_iff,
      mem_unsuccFinset_iff, mem_accNonAdjFinset_iff, mem_accAdjFinset_iff, Finset.mem_range,
      LowderRun.isNonCrit_def]
    refine ⟨?_, fun hk ↦ ?_⟩
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩ | (⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    · by_cases hcrit : run.δ k > params.β * run.π k
      · exact Or.inr (Or.inl ⟨hk, hcrit⟩)
      · have hnc := not_lt.mp hcrit
        by_cases hρ : run.ρ k < params.η
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hk, hnc, hρ⟩)))
        · by_cases hρ1 : run.ρ k < params.η₁
          · by_cases ha : run.isAdjust k
            · exact Or.inr (Or.inr (Or.inr ⟨hk, hnc, not_lt.mp hρ, hρ1, ha⟩))
            · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hk, hnc, not_lt.mp hρ, hρ1, ha⟩)))
          · by_cases ha : run.isAdjust k
            · exact Or.inl (Or.inl ⟨hk, hnc, not_lt.mp hρ1, ha⟩)
            · exact Or.inl (Or.inr ⟨hk, hnc, not_lt.mp hρ1, ha⟩)
  have hcard : k_ε = (succFinset run k_ε).card + (nonSuccFinset run k_ε).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  exact ⟨hunion, hdisj, h1, h2, h3, h4, h5, hcard⟩

private lemma fmin_step_drop_succ {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {k : ℕ} (hnc : run.isNonCrit k)
    (hρ1 : params.η₁ ≤ run.ρ k) {ε D : ℝ} (hε : 0 ≤ ε) (hπ : ε ≤ run.π k)
    (hD : 0 ≤ D) (hΔ : D ≤ run.Δ k) :
    params.η₁ * (asm.θ * ε * min (ε / asm.κ_H) (min D 1)) ≤
      fmin P.f (run.x k) - fmin P.f (run.x (k + 1)) := by
  have hη₁ : 0 < params.η₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  have hnc' := hnc
  rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hnc'
  obtain ⟨_, _, hρ_eq, hstep, _⟩ := run.step_noncriticality k hnc'
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd (params.η_lt_η₁.le.trans hρ1) hn] at hstep
  have hdrop_pos := (run.model_drop_pos asm hnc').2
  have hρ_eq' : run.ρ k = (fmin P.f (run.x k) - fmin P.f (run.x k + run.d k)) /
      (run.model k (run.x k) - run.model k (run.x k + run.d k)) := by
    simpa only [LowderRun.model_def] using hρ_eq
  have hκ : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
  have hdiv_le : run.π k / asm.κ_H ≤ run.π k / (1 + ‖run.H k‖) :=
    div_le_div_of_nonneg_left (run.π_nonneg k) (by linarith [norm_nonneg (run.H k)])
      (by linarith [lema_hessiana_limitada asm k])
  have hmodel_ge : asm.θ * run.π k * min (run.π k / asm.κ_H) (min (run.Δ k) 1) ≤
      run.model k (run.x k) - run.model k (run.x k + run.d k) :=
    (mul_le_mul_of_nonneg_left (min_le_min hdiv_le le_rfl)
      (mul_nonneg asm.θ_pos.le (run.π_nonneg k))).trans (asm.sufficient_decrease k hnc)
  have hθ_ge : asm.θ * ε * min (ε / asm.κ_H) (min D 1) ≤
      asm.θ * run.π k * min (run.π k / asm.κ_H) (min (run.Δ k) 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hπ asm.θ_pos.le)
      (min_le_min (div_le_div_of_nonneg_right hπ hκ.le) (min_le_min hΔ le_rfl))
      (le_min (div_nonneg hε hκ.le) (le_min hD zero_le_one))
      (mul_nonneg asm.θ_pos.le (run.π_nonneg k))
  have h1 := mul_le_mul hρ1 (hθ_ge.trans hmodel_ge)
    (mul_nonneg (mul_nonneg asm.θ_pos.le hε)
      (le_min (div_nonneg hε hκ.le) (le_min hD zero_le_one)))
    (hη₁.le.trans hρ1)
  rw [hstep.1, show fmin P.f (run.x k) - fmin P.f (run.x k + run.d k) =
      run.ρ k * (run.model k (run.x k) - run.model k (run.x k + run.d k)) by
    rw [hρ_eq', div_mul_cancel₀ _ hdrop_pos.ne']]
  exact h1

/-- Upper bound on the number of successful iterations before `π_k^f < ε` is reached. -/
theorem teorema_limitante_bem_sucedidas {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {ε : ℝ} (hε : 0 < ε) {k_ε : ℕ}
    (hπf : ∀ k < k_ε, ε ≤ run.πf k) :
    ((succFinset run k_ε).card : ℝ) ≤
      ((fmin P.f (run.x 0) - asm.M_inf) / (asm.θ * params.η₁ * asm.c₂)) *
        (asm.Δ_min (asm.c₂ * ε))⁻¹ * ε⁻¹ := by
  let ε₂ : ℝ := asm.c₂ * ε
  let D : ℝ := asm.Δ_min ε₂
  have hε₂_pos : 0 < ε₂ := mul_pos asm.c₂_pos hε
  have hD_pos : 0 < D := asm.Δ_min_pos hε₂_pos
  have hη₁_pos : 0 < params.η₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  have hκ_pos : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
  have hD_le_T : D ≤ min (ε₂ / asm.κ_H) (min ((1 - params.η₁) * ε₂ / asm.c₁)
      (min (params.β * ε₂) 1)) := by
    dsimp only [D]; rw [asm.Δ_min_def]
    refine (min_le_right _ _).trans (mul_le_of_le_one_left ?_
      (params.τ₁_le_τ₂.trans params.τ₂_lt_one.le))
    exact le_min (div_nonneg hε₂_pos.le hκ_pos.le) (le_min
      (div_nonneg (mul_nonneg (sub_nonneg.mpr params.η₁_lt_one.le) hε₂_pos.le) asm.c₁_pos.le)
      (le_min (mul_nonneg params.β_pos.le hε₂_pos.le) zero_le_one))
  have hD_le_κ : D ≤ ε₂ / asm.κ_H := hD_le_T.trans (min_le_left _ _)
  have hD_le_one : D ≤ 1 :=
    hD_le_T.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hstep : ∀ k ∈ succFinset run k_ε,
      params.η₁ * (asm.θ * ε₂ * D) ≤ fmin P.f (run.x k) - fmin P.f (run.x (k + 1)) := by
    intro k hk
    rw [mem_succFinset_iff, mem_succAdjFinset_iff, mem_succNonAdjFinset_iff] at hk
    have hk_lt : k < k_ε := by rcases hk with h | h <;> exact h.1
    have hnc : run.isNonCrit k := by rcases hk with h | h <;> exact h.2.1
    have hρ1 : params.η₁ ≤ run.ρ k := by rcases hk with h | h <;> exact h.2.2.1
    have hmin_eq : min (ε₂ / asm.κ_H) (min D 1) = D := by
      rw [min_eq_left hD_le_one, min_eq_right hD_le_κ]
    simpa only [hmin_eq] using fmin_step_drop_succ asm hnc hρ1 hε₂_pos.le
      (lema_pi_lim_inferior asm hnc (hπf k hk_lt)) hD_pos.le
      (corolario_Delta_min_piF_prefix asm hε fun j hj ↦ hπf j (hj.trans hk_lt))
  have hsub : succFinset run k_ε ⊆ Finset.range k_ε := fun k hk ↦ by
    rw [mem_succFinset_iff, mem_succAdjFinset_iff, mem_succNonAdjFinset_iff] at hk
    exact Finset.mem_range.mpr (by rcases hk with h | h <;> exact h.1)
  have hsum_le : ((succFinset run k_ε).card : ℝ) * (params.η₁ * (asm.θ * ε₂ * D)) ≤
      fmin P.f (run.x 0) - asm.M_inf := by
    calc ((succFinset run k_ε).card : ℝ) * (params.η₁ * (asm.θ * ε₂ * D))
        = ∑ _k ∈ succFinset run k_ε, params.η₁ * (asm.θ * ε₂ * D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ succFinset run k_ε, (fmin P.f (run.x k) - fmin P.f (run.x (k + 1))) :=
          Finset.sum_le_sum hstep
      _ ≤ ∑ k ∈ Finset.range k_ε, (fmin P.f (run.x k) - fmin P.f (run.x (k + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun k _ _ ↦ sub_nonneg.mpr (run.fmin_antitone_step asm k)
      _ = fmin P.f (run.x 0) - fmin P.f (run.x k_ε) :=
          Finset.sum_range_sub' (fun k ↦ fmin P.f (run.x k)) k_ε
      _ ≤ fmin P.f (run.x 0) - asm.M_inf := by linarith [asm.M_inf_le_fmin (run.x_mem k_ε)]
  have hden_pos : 0 < params.η₁ * (asm.θ * ε₂ * D) :=
    mul_pos hη₁_pos (mul_pos (mul_pos asm.θ_pos hε₂_pos) hD_pos)
  refine ((le_div_iff₀ hden_pos).mpr hsum_le).trans_eq ?_
  dsimp only [ε₂, D]
  field_simp [asm.θ_pos.ne', hη₁_pos.ne', asm.c₂_pos.ne', hD_pos.ne', hε.ne']

end PartitionAndSuccessful

section NonSuccessfulAndSharpRepair

variable {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}

private lemma finset_card_zero {S : ℕ → Finset ℕ} {Q : ℕ → Prop}
    (hS : ∀ m k, k ∈ S m ↔ k < m ∧ Q k) : (S 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk; exact Nat.not_lt_zero k ((hS 0 k).mp hk).1

private lemma finset_card_pos {S : ℕ → Finset ℕ} {Q : ℕ → Prop}
    (hS : ∀ m k, k ∈ S m ↔ k < m ∧ Q k) {m : ℕ} (hm : Q m) :
    (S (m + 1)).card = (S m).card + 1 := by
  have heq : S (m + 1) = insert m (S m) := by
    ext k; simp only [Finset.mem_insert, hS, Nat.lt_succ_iff_lt_or_eq]
    exact ⟨fun ⟨hk, hq⟩ ↦ hk.elim (fun h ↦ Or.inr ⟨h, hq⟩) Or.inl,
      by rintro (rfl | ⟨h, hq⟩); exacts [⟨Or.inr rfl, hm⟩, ⟨Or.inl h, hq⟩]⟩
  rw [heq, Finset.card_insert_of_notMem fun h ↦ Nat.lt_irrefl m ((hS m m).mp h).1]

private lemma finset_card_neg {S : ℕ → Finset ℕ} {Q : ℕ → Prop}
    (hS : ∀ m k, k ∈ S m ↔ k < m ∧ Q k) {m : ℕ} (hm : ¬ Q m) :
    (S (m + 1)).card = (S m).card := by
  have heq : S (m + 1) = S m := by
    ext k; simp only [hS, Nat.lt_succ_iff_lt_or_eq]
    exact ⟨fun ⟨hk, hq⟩ ↦ ⟨hk.elim id fun h ↦ absurd (h ▸ hq) hm, hq⟩,
      fun ⟨hk, hq⟩ ↦ ⟨Or.inl hk, hq⟩⟩
  rw [heq]

private lemma mem_succFinset_iff' (run : LowderRun P params) (m k : ℕ) :
    k ∈ succFinset run m ↔ k < m ∧ run.isNonCrit k ∧ params.η₁ ≤ run.ρ k := by
  simp only [mem_succFinset_iff, mem_succAdjFinset_iff, mem_succNonAdjFinset_iff]
  refine ⟨by rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  by_cases ha : run.isAdjust k
  · exact Or.inl ⟨h1, h2, h3, ha⟩
  · exact Or.inr ⟨h1, h2, h3, ha⟩

private lemma mem_redFinset_iff' (run : LowderRun P params) (m k : ℕ) :
    k ∈ redFinset run m ↔
      k < m ∧ run.isNonCrit k ∧ run.ρ k < params.η₁ ∧ ¬ run.isAdjust k := by
  simp only [mem_redFinset_iff, mem_unsuccFinset_iff, mem_accNonAdjFinset_iff,
    LowderRun.isNonCrit_def]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, _, h4, h5⟩)
    · refine ⟨h1, h2, h3.trans params.η_lt_η₁, fun ha ↦ ?_⟩
      rw [LowderRun.isAdjust_def] at ha; linarith
    · exact ⟨h1, h2, h4, h5⟩
  · by_cases hρ : run.ρ k < params.η
    · exact Or.inl ⟨h1, h2, hρ⟩
    · exact Or.inr ⟨h1, h2, not_lt.mp hρ, h3, h4⟩

private lemma accAdjFinset_card_invariant (run : LowderRun P params) (m : ℕ) :
    (accAdjFinset run m).card ≤ run.Γ m + (params.Γ_max + 1) * (succFinset run m).card ∧
      run.Γ m ≤ params.Γ_max + 1 := by
  induction m with
  | zero =>
      rw [finset_card_zero (mem_accAdjFinset_iff run),
        finset_card_zero (mem_succFinset_iff' run), run.Γ_zero]
      simp
  | succ m ih =>
      obtain ⟨ih_card, ih_Γ⟩ := ih
      by_cases hcrit : run.δ m > params.β * run.π m
      · have hnc : ¬ run.isNonCrit m := by rw [LowderRun.isNonCrit_def]; exact not_le.mpr hcrit
        rw [finset_card_neg (mem_succFinset_iff' run) fun h ↦ hnc h.1,
          finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ hnc h.1,
          (run.step_criticality m hcrit).2.2.2.2.2.2.2]
        exact ⟨ih_card, ih_Γ⟩
      · have hnc : run.isNonCrit m := by rw [LowderRun.isNonCrit_def]; exact not_lt.mp hcrit
        by_cases hρ1 : params.η₁ ≤ run.ρ m
        · have hΓ_mid : run.Γ_mid m = 0 := by
            rw [LowderRun.Γ_mid_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hρ1 hn
          have hΓ1_le : run.Γ (m + 1) ≤ 1 := by
            rcases noncrit_radii_cases run hnc with ⟨_, _, _, _, _, hΓ⟩ | ⟨hΓ, _⟩ <;> omega
          rw [finset_card_pos (mem_succFinset_iff' run) ⟨hnc, hρ1⟩,
            finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ not_lt.mpr hρ1 h.2.2.1]
          refine ⟨?_, hΓ1_le.trans (by omega)⟩
          calc (accAdjFinset run m).card
              ≤ run.Γ m + (params.Γ_max + 1) * (succFinset run m).card := ih_card
            _ ≤ (params.Γ_max + 1) * ((succFinset run m).card + 1) := by nlinarith
            _ ≤ run.Γ (m + 1) + (params.Γ_max + 1) * ((succFinset run m).card + 1) :=
                Nat.le_add_left _ _
        · have hρ1_lt := not_le.mp hρ1
          have hΓ_mid : run.Γ_mid m = run.Γ m := by
            rw [LowderRun.Γ_mid_def]; exact ite_eq_right_iff.mpr fun hn ↦ absurd hn hρ1
          rw [finset_card_neg (mem_succFinset_iff' run) fun h ↦ hρ1 h.2]
          have hnc' := hnc; rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hnc'
          obtain ⟨_, _, _, _, htail⟩ := run.step_noncriticality m hnc'
          dsimp only at htail; rw [← LowderRun.Γ_mid_def] at htail
          by_cases hadj : run.isAdjust m
          · have hadj' := hadj; rw [LowderRun.isAdjust_def] at hadj'
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hadj'.2.1, hadj'.2.2⟩ hn] at htail
            rw [finset_card_pos (mem_accAdjFinset_iff run) ⟨hnc, hadj'.2.1, hρ1_lt, hadj⟩,
              htail.2.2, hΓ_mid]
            exact ⟨by omega, by have := hadj'.2.2.2; rw [hΓ_mid] at this; omega⟩
          · have hnot : ¬ (params.η ≤ run.ρ m ∧ run.idx (m + 1) ≠ run.idx m ∧
                run.Γ_mid m ≤ params.Γ_max) := fun hc ↦
              hadj (by rw [LowderRun.isAdjust_def]; exact ⟨hnc, hc⟩)
            rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot] at htail
            rw [finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ hadj h.2.2.2, htail.1, hΓ_mid]
            exact ⟨ih_card, ih_Γ⟩

/-- Sharp bound on the number of acceptable-adjusted iterations up to `k_ε`, accounting for at
most `Γ_max + 1` adjustments before the first successful iteration and between consecutive
successful iterations. -/
theorem card_accAdjFinset_le (run : LowderRun P params) (k_ε : ℕ) :
    (accAdjFinset run k_ε).card ≤
      (params.Γ_max + 1) + (params.Γ_max + 1) * (succFinset run k_ε).card := by
  obtain ⟨h1, h2⟩ := accAdjFinset_card_invariant run k_ε; omega

private lemma Δ_le_prod_pow (run : LowderRun P params) (m : ℕ) :
    run.Δ m ≤ params.Δ₀ * params.τ₂ ^ ((critFinset run m).card + (redFinset run m).card) *
        params.τ₄ ^ ((accAdjFinset run m).card + (succFinset run m).card) := by
  induction m with
  | zero =>
      rw [finset_card_zero (mem_critFinset_iff run), finset_card_zero (mem_redFinset_iff' run),
        finset_card_zero (mem_accAdjFinset_iff run), finset_card_zero (mem_succFinset_iff' run),
        run.Δ_zero]
      simp
  | succ m ih =>
      have hτ₂ : 0 < params.τ₂ := lt_of_lt_of_le params.τ₁_pos params.τ₁_le_τ₂
      have h1τ₄ : 1 ≤ params.τ₄ := params.one_le_τ₃.trans params.τ₃_le_τ₄
      have step_τ₂ : run.Δ (m + 1) ≤ params.τ₂ * run.Δ m → run.Δ (m + 1) ≤
          params.Δ₀ * params.τ₂ ^ ((critFinset run m).card + (redFinset run m).card + 1) *
          params.τ₄ ^ ((accAdjFinset run m).card + (succFinset run m).card) := fun h ↦ by
        calc run.Δ (m + 1) ≤ params.τ₂ * run.Δ m := h
          _ ≤ params.τ₂ * _ := mul_le_mul_of_nonneg_left ih hτ₂.le
          _ = _ := by rw [pow_succ']; ring
      have step_τ₄ : run.Δ (m + 1) ≤ params.τ₄ * run.Δ m → run.Δ (m + 1) ≤
          params.Δ₀ * params.τ₂ ^ ((critFinset run m).card + (redFinset run m).card) *
          params.τ₄ ^ ((accAdjFinset run m).card + (succFinset run m).card + 1) := fun h ↦ by
        calc run.Δ (m + 1) ≤ params.τ₄ * run.Δ m := h
          _ ≤ params.τ₄ * _ := mul_le_mul_of_nonneg_left ih (zero_le_one.trans h1τ₄)
          _ = _ := by rw [pow_succ']; ring
      by_cases hcrit : run.δ m > params.β * run.π m
      · have hnc : ¬ run.isNonCrit m := by rw [LowderRun.isNonCrit_def]; exact not_le.mpr hcrit
        rw [finset_card_pos (mem_critFinset_iff run) hcrit,
          finset_card_neg (mem_redFinset_iff' run) fun h ↦ hnc h.1,
          finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ hnc h.1,
          finset_card_neg (mem_succFinset_iff' run) fun h ↦ hnc h.1,
          Nat.add_right_comm]
        exact step_τ₂ (run.step_criticality m hcrit).2.2.2.2.2.2.1
      · have hnc : run.isNonCrit m := by rw [LowderRun.isNonCrit_def]; exact not_lt.mp hcrit
        rw [finset_card_neg (mem_critFinset_iff run) hcrit]
        rcases noncrit_radii_cases run hnc with
          ⟨hΓm, hρ, hidx, _, hΔ1, _⟩ |
          ⟨_, ⟨hρ1, _, hΔ1⟩ | ⟨hρ1, _, _, _, hΔ1⟩ | ⟨hρ1, _, _, hΔ1⟩⟩
        · have hadj : run.isAdjust m := by
            rw [LowderRun.isAdjust_def]; exact ⟨hnc, hρ, hidx, hΓm⟩
          rw [finset_card_neg (mem_redFinset_iff' run) fun h ↦ h.2.2 hadj]
          by_cases hρ1 : params.η₁ ≤ run.ρ m
          · rw [finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ not_lt.mpr hρ1 h.2.2.1,
              finset_card_pos (mem_succFinset_iff' run) ⟨hnc, hρ1⟩, ← Nat.add_assoc]
            exact step_τ₄ hΔ1.le
          · rw [finset_card_pos (mem_accAdjFinset_iff run) ⟨hnc, hρ, not_le.mp hρ1, hadj⟩,
              finset_card_neg (mem_succFinset_iff' run) fun h ↦ hρ1 h.2, Nat.add_right_comm]
            exact step_τ₄ hΔ1.le
        · have hnot_adj : ¬ run.isAdjust m := fun hadj ↦ by
            rw [LowderRun.isAdjust_def] at hadj
            have hnc' := hnc; rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hnc'
            obtain ⟨_, _, _, _, htail⟩ := run.step_noncriticality m hnc'
            dsimp only at htail
            rw [← LowderRun.Γ_mid_def,
              ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hadj.2.1, hadj.2.2⟩ hn] at htail
            have h1 := htail.2.1; rw [hΔ1] at h1
            have hne : params.τ₁ ≠ params.τ₄ := by
              linarith [params.τ₁_le_τ₂, params.τ₂_lt_one, params.one_le_τ₃, params.τ₃_le_τ₄]
            exact hne (mul_right_cancel₀ (run.Δ_pos m).ne' h1)
          rw [finset_card_pos (mem_redFinset_iff' run) ⟨hnc, hρ1, hnot_adj⟩,
            finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ hnot_adj h.2.2.2,
            finset_card_neg (mem_succFinset_iff' run) fun h ↦ not_le.mpr hρ1 h.2,
            ← Nat.add_assoc]
          exact step_τ₂ (hΔ1 ▸ mul_le_mul_of_nonneg_right params.τ₁_le_τ₂ (run.Δ_pos m).le)
        · rw [finset_card_neg (mem_redFinset_iff' run) fun h ↦ not_le.mpr h.2.1 hρ1,
            finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ not_le.mpr h.2.2.1 hρ1,
            finset_card_pos (mem_succFinset_iff' run) ⟨hnc, hρ1⟩, ← Nat.add_assoc]
          exact step_τ₄ (hΔ1 ▸ mul_le_mul_of_nonneg_right params.τ₃_le_τ₄ (run.Δ_pos m).le)
        · rw [finset_card_neg (mem_redFinset_iff' run) fun h ↦ not_le.mpr h.2.1 hρ1,
            finset_card_neg (mem_accAdjFinset_iff run) fun h ↦ not_le.mpr h.2.2.1 hρ1,
            finset_card_pos (mem_succFinset_iff' run) ⟨hnc, hρ1⟩, ← Nat.add_assoc]
          exact step_τ₄ (by rw [hΔ1]; exact le_mul_of_one_le_left (run.Δ_pos m).le h1τ₄)

/-- Sharp upper bound on the number of non-successful iterations up to `k_ε` with the exact
`+ 1` and `+ 2` adjustment-counter offsets. -/
theorem teorema_limitante_outras_iteracoes {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {ε : ℝ} (hε : 0 < ε) {k_ε : ℕ}
    (hπf : ∀ k < k_ε, ε ≤ run.πf k) :
    ((nonSuccFinset run k_ε).card : ℝ) ≤
      (Real.log params.Δ₀ - Real.log (asm.Δ_min (asm.c₂ * ε))) / |Real.log params.τ₂| +
        ((params.Γ_max : ℝ) + 1) * (1 + Real.log params.τ₄ / |Real.log params.τ₂|) +
        (((params.Γ_max : ℝ) + 1) +
          ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|)) *
          ((succFinset run k_ε).card : ℝ) := by
  have hΔmin := asm.Δ_min_pos (mul_pos asm.c₂_pos hε)
  have hΔ₀ : 0 < params.Δ₀ := lt_of_lt_of_le params.δ₀_pos params.δ₀_le_Δ₀
  have hτ₂ : 0 < params.τ₂ := lt_of_lt_of_le params.τ₁_pos params.τ₁_le_τ₂
  have h1τ₄ : 1 ≤ params.τ₄ := params.one_le_τ₃.trans params.τ₃_le_τ₄
  have hτ₄ : 0 < params.τ₄ := zero_lt_one.trans_le h1τ₄
  have hlog := Real.log_le_log hΔmin
    ((corolario_Delta_min_piF_prefix asm hε hπf).trans (Δ_le_prod_pow run k_ε))
  rw [Real.log_mul (mul_ne_zero hΔ₀.ne' (pow_ne_zero _ hτ₂.ne')) (pow_ne_zero _ hτ₄.ne'),
    Real.log_mul hΔ₀.ne' (pow_ne_zero _ hτ₂.ne'), Real.log_pow, Real.log_pow] at hlog
  have hlogτ₂ : Real.log params.τ₂ < 0 := Real.log_neg hτ₂ params.τ₂_lt_one
  have habs_pos : 0 < |Real.log params.τ₂| := abs_pos.mpr hlogτ₂.ne
  have hCR_mul : (((critFinset run k_ε).card + (redFinset run k_ε).card : ℕ) : ℝ) *
      |Real.log params.τ₂| ≤
      (Real.log params.Δ₀ - Real.log (asm.Δ_min (asm.c₂ * ε))) +
        (((accAdjFinset run k_ε).card + (succFinset run k_ε).card : ℕ) : ℝ) *
          Real.log params.τ₄ := by
    rw [abs_of_neg hlogτ₂]; push_cast at hlog ⊢; linarith
  have hCR_le : (((critFinset run k_ε).card + (redFinset run k_ε).card : ℕ) : ℝ) ≤
      (Real.log params.Δ₀ - Real.log (asm.Δ_min (asm.c₂ * ε))) / |Real.log params.τ₂| +
        (((accAdjFinset run k_ε).card + (succFinset run k_ε).card : ℕ) : ℝ) *
          (Real.log params.τ₄ / |Real.log params.τ₂|) := by
    have h1 := div_le_div_of_nonneg_right hCR_mul habs_pos.le
    rw [mul_div_cancel_right₀ _ habs_pos.ne'] at h1
    exact h1.trans_eq (by ring)
  have hacc : ((accAdjFinset run k_ε).card : ℝ) ≤
      ((params.Γ_max : ℝ) + 1) + ((params.Γ_max : ℝ) + 1) * ((succFinset run k_ε).card : ℝ) := by
    exact_mod_cast card_accAdjFinset_le run k_ε
  obtain ⟨_, _, _, _, hcr, hca, hra, _⟩ := finset_range_partition run k_ε
  have hnonSucc : ((nonSuccFinset run k_ε).card : ℝ) =
      (((critFinset run k_ε).card + (redFinset run k_ε).card : ℕ) : ℝ) +
        ((accAdjFinset run k_ε).card : ℝ) := by
    have hns : nonSuccFinset run k_ε =
        critFinset run k_ε ∪ redFinset run k_ε ∪ accAdjFinset run k_ε := by
      ext k; simp only [mem_nonSuccFinset_iff, Finset.mem_union, or_assoc]
    exact_mod_cast (by
      rw [hns, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hca, hra⟩),
        Finset.card_union_of_disjoint hcr])
  have hratio_nn : 0 ≤ Real.log params.τ₄ / |Real.log params.τ₂| :=
    div_nonneg (Real.log_nonneg h1τ₄) habs_pos.le
  have hAS : (((accAdjFinset run k_ε).card + (succFinset run k_ε).card : ℕ) : ℝ) ≤
      ((params.Γ_max : ℝ) + 1) + ((params.Γ_max : ℝ) + 2) * ((succFinset run k_ε).card : ℝ) := by
    push_cast; linarith
  rw [hnonSucc]
  calc (((critFinset run k_ε).card + (redFinset run k_ε).card : ℕ) : ℝ) +
        ((accAdjFinset run k_ε).card : ℝ)
      ≤ ((Real.log params.Δ₀ - Real.log (asm.Δ_min (asm.c₂ * ε))) / |Real.log params.τ₂| +
          (((accAdjFinset run k_ε).card + (succFinset run k_ε).card : ℕ) : ℝ) *
            (Real.log params.τ₄ / |Real.log params.τ₂|)) + _ := add_le_add hCR_le hacc
    _ ≤ ((Real.log params.Δ₀ - Real.log (asm.Δ_min (asm.c₂ * ε))) / |Real.log params.τ₂| +
          (((params.Γ_max : ℝ) + 1) + ((params.Γ_max : ℝ) + 2) * ((succFinset run k_ε).card : ℝ)) *
            (Real.log params.τ₄ / |Real.log params.τ₂|)) + _ := by gcongr
    _ = _ := by ring

end NonSuccessfulAndSharpRepair

section WorstCaseIteration

/-- Explicit worst-case iteration complexity upper bound as a function of algorithm parameters
`params`, uniform Lipschitz constant `L`, sufficient-decrease constant `θ`, initial optimality
gap `ΔF`, model gradient accuracy constant `κ_g`, and target stationarity tolerance `ε`. -/
@[expose] noncomputable def iterComplexityBound (params : LowderParams)
    (L θ ΔF κ_g ε : ℝ) : ℝ :=
  let κ_H_ub := 2 * κ_g + L + 1
  let c₁_ub := (L + κ_g + κ_H_ub / 2) / θ
  let c₂_inv := 1 + κ_g * params.β
  let Δ_min_inv := max params.Δ₀⁻¹
    (max (κ_H_ub * c₂_inv / (params.τ₁ * ε))
      (max (c₁_ub * c₂_inv / (params.τ₁ * (1 - params.η₁) * ε))
        (max (c₂_inv / (params.τ₁ * params.β * ε)) params.τ₁⁻¹)))
  let S_ub := (ΔF / (θ * params.η₁)) * c₂_inv * Δ_min_inv * ε⁻¹
  let c₃_ub := (params.Γ_max : ℝ) + 1 +
    ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|)
  (1 + c₃_ub) * S_ub +
    (Real.log params.Δ₀ + Real.log Δ_min_inv) / |Real.log params.τ₂| +
    ((params.Γ_max : ℝ) + 1) * (1 + Real.log params.τ₄ / |Real.log params.τ₂|)

lemma iterComplexityBound_def (params : LowderParams) (L θ ΔF κ_g ε : ℝ) :
    iterComplexityBound params L θ ΔF κ_g ε =
      let κ_H_ub := 2 * κ_g + L + 1
      let c₁_ub := (L + κ_g + κ_H_ub / 2) / θ
      let c₂_inv := 1 + κ_g * params.β
      let Δ_min_inv := max params.Δ₀⁻¹
        (max (κ_H_ub * c₂_inv / (params.τ₁ * ε))
          (max (c₁_ub * c₂_inv / (params.τ₁ * (1 - params.η₁) * ε))
            (max (c₂_inv / (params.τ₁ * params.β * ε)) params.τ₁⁻¹)))
      let S_ub := (ΔF / (θ * params.η₁)) * c₂_inv * Δ_min_inv * ε⁻¹
      let c₃_ub := (params.Γ_max : ℝ) + 1 +
        ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|)
      (1 + c₃_ub) * S_ub +
        (Real.log params.Δ₀ + Real.log Δ_min_inv) / |Real.log params.τ₂| +
        ((params.Γ_max : ℝ) + 1) * (1 + Real.log params.τ₄ / |Real.log params.τ₂|) := rfl

private lemma inv_Δ_min_eq {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}
    {run : LowderRun P params} (asm : LovoAssumptions P params run) {ε : ℝ} (hε : 0 < ε) :
    (asm.Δ_min (asm.c₂ * ε))⁻¹ =
      max params.Δ₀⁻¹
        (max (asm.κ_H * (1 + asm.κ_g * params.β) / (params.τ₁ * ε))
          (max (asm.c₁ * (1 + asm.κ_g * params.β) / (params.τ₁ * (1 - params.η₁) * ε))
            (max ((1 + asm.κ_g * params.β) / (params.τ₁ * params.β * ε)) params.τ₁⁻¹))) := by
  let ε₂ : ℝ := asm.c₂ * ε
  have hε₂ := mul_pos asm.c₂_pos hε
  have hΔ₀ := lt_of_lt_of_le params.δ₀_pos params.δ₀_le_Δ₀
  have h1 := div_pos hε₂ (by linarith [asm.one_lt_κ_H] : 0 < asm.κ_H)
  have h2 := div_pos (mul_pos (sub_pos.mpr params.η₁_lt_one) hε₂) asm.c₁_pos
  have h3 := mul_pos params.β_pos hε₂
  have hmin_inv : ∀ {a b : ℝ}, 0 < a → 0 < b → (min a b)⁻¹ = max a⁻¹ b⁻¹ := fun {a b} ha hb ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left ((inv_le_inv₀ hb ha).mpr h)]
    · rw [min_eq_right h, max_eq_right ((inv_le_inv₀ ha hb).mpr h)]
  have hc₂ : asm.c₂⁻¹ = 1 + asm.κ_g * params.β := by rw [asm.c₂_def, one_div, inv_inv]
  have hτ₁_ne := params.τ₁_pos.ne'; have h1η₁_ne := (sub_pos.mpr params.η₁_lt_one).ne'
  have hβ_ne := params.β_pos.ne'; have hε_ne := hε.ne'; have hc₂_ne := asm.c₂_pos.ne'
  rw [asm.Δ_min_def]
  change (min params.Δ₀ (params.τ₁ * min (ε₂ / asm.κ_H)
    (min ((1 - params.η₁) * ε₂ / asm.c₁) (min (params.β * ε₂) 1))))⁻¹ = _
  rw [hmin_inv hΔ₀ (mul_pos params.τ₁_pos (lt_min h1 (lt_min h2 (lt_min h3 zero_lt_one)))),
    mul_min_of_nonneg _ _ params.τ₁_pos.le, mul_min_of_nonneg _ _ params.τ₁_pos.le,
    mul_min_of_nonneg _ _ params.τ₁_pos.le,
    hmin_inv (mul_pos params.τ₁_pos h1) (lt_min (mul_pos params.τ₁_pos h2)
      (lt_min (mul_pos params.τ₁_pos h3) (mul_pos params.τ₁_pos zero_lt_one))),
    hmin_inv (mul_pos params.τ₁_pos h2)
      (lt_min (mul_pos params.τ₁_pos h3) (mul_pos params.τ₁_pos zero_lt_one)),
    hmin_inv (mul_pos params.τ₁_pos h3) (mul_pos params.τ₁_pos zero_lt_one),
    show (params.τ₁ * (ε₂ / asm.κ_H))⁻¹ = asm.κ_H * (1 + asm.κ_g * params.β) / (params.τ₁ * ε) by
      dsimp only [ε₂]; rw [← hc₂]; field_simp,
    show (params.τ₁ * ((1 - params.η₁) * ε₂ / asm.c₁))⁻¹ =
        asm.c₁ * (1 + asm.κ_g * params.β) / (params.τ₁ * (1 - params.η₁) * ε) by
      dsimp only [ε₂]; rw [← hc₂]; field_simp,
    show (params.τ₁ * (params.β * ε₂))⁻¹ = (1 + asm.κ_g * params.β) / (params.τ₁ * params.β * ε) by
      dsimp only [ε₂]; rw [← hc₂]; field_simp,
    mul_one]

/-- Explicit worst-case iteration bound: any iteration horizon `k_ε` preceding `π_k^f < ε`
satisfies `(k_ε : ℝ) ≤ iterComplexityBound ...`. -/
theorem teorema_pior_caso_explicit {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {ε : ℝ} (hε : 0 < ε) {k_ε : ℕ}
    (hπf : ∀ k < k_ε, ε ≤ run.πf k) :
    (k_ε : ℝ) ≤ iterComplexityBound params asm.L asm.θ (fmin P.f (run.x 0) - asm.M_inf)
      asm.κ_g ε := by
  have hk_real :
      (k_ε : ℝ) = ((succFinset run k_ε).card : ℝ) + ((nonSuccFinset run k_ε).card : ℝ) := by
    exact_mod_cast (finset_range_partition run k_ε).2.2.2.2.2.2.2
  have hS := teorema_limitante_bem_sucedidas asm hε hπf
  have hN := teorema_limitante_outras_iteracoes asm hε hπf
  have hc₂_inv : asm.c₂⁻¹ = 1 + asm.κ_g * params.β := by rw [asm.c₂_def, one_div, inv_inv]
  have hS_eq : ((fmin P.f (run.x 0) - asm.M_inf) / (asm.θ * params.η₁ * asm.c₂)) *
      (asm.Δ_min (asm.c₂ * ε))⁻¹ * ε⁻¹ =
      (fmin P.f (run.x 0) - asm.M_inf) / (asm.θ * params.η₁) *
        (1 + asm.κ_g * params.β) * (asm.Δ_min (asm.c₂ * ε))⁻¹ * ε⁻¹ := by
    rw [← hc₂_inv]
    field_simp [asm.θ_pos.ne', (lt_of_le_of_lt params.η_nonneg params.η_lt_η₁).ne', asm.c₂_pos.ne']
  have h1c₃_nn : 0 ≤ 1 + ((params.Γ_max : ℝ) + 1 +
      ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|)) := by
    have := div_nonneg (Real.log_nonneg (params.one_le_τ₃.trans params.τ₃_le_τ₄))
      (abs_nonneg (Real.log params.τ₂))
    positivity
  rw [iterComplexityBound_def]; dsimp only
  rw [← asm.κ_H_def, ← asm.c₁_def, ← inv_Δ_min_eq asm hε]
  calc (k_ε : ℝ)
      = ((succFinset run k_ε).card : ℝ) + ((nonSuccFinset run k_ε).card : ℝ) := hk_real
    _ ≤ ((succFinset run k_ε).card : ℝ) +
          ((Real.log params.Δ₀ - Real.log (asm.Δ_min (asm.c₂ * ε))) / |Real.log params.τ₂| +
            ((params.Γ_max : ℝ) + 1) * (1 + Real.log params.τ₄ / |Real.log params.τ₂|) +
            (((params.Γ_max : ℝ) + 1) +
              ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|)) *
              ((succFinset run k_ε).card : ℝ)) := add_le_add le_rfl hN
    _ = (1 + ((params.Γ_max : ℝ) + 1 +
            ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|))) *
          ((succFinset run k_ε).card : ℝ) +
          (Real.log params.Δ₀ + Real.log (asm.Δ_min (asm.c₂ * ε))⁻¹) / |Real.log params.τ₂| +
          ((params.Γ_max : ℝ) + 1) * (1 + Real.log params.τ₄ / |Real.log params.τ₂|) := by
        rw [sub_eq_add_neg, (Real.log_inv _).symm]; ring
    _ ≤ _ := by rw [← hS_eq]; gcongr

/-- Nonnegativity of `iterComplexityBound` for all valid parameters. -/
theorem iterComplexityBound_nonneg (params : LowderParams) {L θ ΔF κ_g ε : ℝ}
    (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hκ : 0 ≤ κ_g) (hε : 0 < ε) :
    0 ≤ iterComplexityBound params L θ ΔF κ_g ε := by
  rw [iterComplexityBound_def]; dsimp only
  have hΔ₀ := lt_of_lt_of_le params.δ₀_pos params.δ₀_le_Δ₀
  have hη₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  set Δ_inv := max params.Δ₀⁻¹
    (max ((2 * κ_g + L + 1) * (1 + κ_g * params.β) / (params.τ₁ * ε))
      (max ((L + κ_g + (2 * κ_g + L + 1) / 2) / θ * (1 + κ_g * params.β) /
          (params.τ₁ * (1 - params.η₁) * ε))
        (max ((1 + κ_g * params.β) / (params.τ₁ * params.β * ε)) params.τ₁⁻¹)))
  have hΔ_inv_ge : params.Δ₀⁻¹ ≤ Δ_inv := le_max_left _ _
  have hΔ_inv_pos := (inv_pos.mpr hΔ₀).trans_le hΔ_inv_ge
  have hprod : 1 ≤ params.Δ₀ * Δ_inv := by
    calc (1 : ℝ) = params.Δ₀ * params.Δ₀⁻¹ := (mul_inv_cancel₀ hΔ₀.ne').symm
      _ ≤ params.Δ₀ * Δ_inv := mul_le_mul_of_nonneg_left hΔ_inv_ge hΔ₀.le
  have hlog_sum : 0 ≤ Real.log params.Δ₀ + Real.log Δ_inv := by
    rw [← Real.log_mul hΔ₀.ne' hΔ_inv_pos.ne']; exact Real.log_nonneg hprod
  have hlogτ₄ := Real.log_nonneg (params.one_le_τ₃.trans params.τ₃_le_τ₄)
  have hc₂ : 0 ≤ 1 + κ_g * params.β := by nlinarith [params.β_pos]
  positivity

/-- Monotonicity of `iterComplexityBound`: monotone in `L`, `ΔF`, and `κ_g`, and antitone in
`θ`. -/
theorem iterComplexityBound_mono (params : LowderParams)
    {L₁ L₂ θ₁ θ₂ ΔF₁ ΔF₂ κ₁ κ₂ ε : ℝ}
    (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) (hθ₂ : 0 < θ₂) (hθ : θ₂ ≤ θ₁)
    (hΔF₁ : 0 ≤ ΔF₁) (hΔF : ΔF₁ ≤ ΔF₂) (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hε : 0 < ε) :
    iterComplexityBound params L₁ θ₁ ΔF₁ κ₁ ε ≤
      iterComplexityBound params L₂ θ₂ ΔF₂ κ₂ ε := by
  rw [iterComplexityBound_def, iterComplexityBound_def]; dsimp only
  have hL₂ := hL₁.trans hL; have hΔF₂ := hΔF₁.trans hΔF; have hκ₂ := hκ₁.trans hκ
  have hθ₁ := hθ₂.trans_le hθ
  have hΔ₀ := lt_of_lt_of_le params.δ₀_pos params.δ₀_le_Δ₀
  have hη₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  have h1η₁ := sub_pos.mpr params.η₁_lt_one
  set Δ_inv₁ := max params.Δ₀⁻¹
    (max ((2 * κ₁ + L₁ + 1) * (1 + κ₁ * params.β) / (params.τ₁ * ε))
      (max ((L₁ + κ₁ + (2 * κ₁ + L₁ + 1) / 2) / θ₁ * (1 + κ₁ * params.β) /
          (params.τ₁ * (1 - params.η₁) * ε))
        (max ((1 + κ₁ * params.β) / (params.τ₁ * params.β * ε)) params.τ₁⁻¹)))
  set Δ_inv₂ := max params.Δ₀⁻¹
    (max ((2 * κ₂ + L₂ + 1) * (1 + κ₂ * params.β) / (params.τ₁ * ε))
      (max ((L₂ + κ₂ + (2 * κ₂ + L₂ + 1) / 2) / θ₂ * (1 + κ₂ * params.β) /
          (params.τ₁ * (1 - params.η₁) * ε))
        (max ((1 + κ₂ * params.β) / (params.τ₁ * params.β * ε)) params.τ₁⁻¹)))
  have hc₁_le : (L₁ + κ₁ + (2 * κ₁ + L₁ + 1) / 2) / θ₁ ≤
      (L₂ + κ₂ + (2 * κ₂ + L₂ + 1) / 2) / θ₂ :=
    (div_le_div_of_nonneg_right (by linarith) hθ₁.le).trans
      (div_le_div_of_nonneg_left (by linarith) hθ₂ hθ)
  have hc₂_le : 1 + κ₁ * params.β ≤ 1 + κ₂ * params.β := by gcongr; exact params.β_pos.le
  have hc₂_nn : 0 ≤ 1 + κ₁ * params.β := by nlinarith [params.β_pos]
  have hΔ_le : Δ_inv₁ ≤ Δ_inv₂ := by
    refine max_le_max le_rfl (max_le_max ?_ (max_le_max ?_ (max_le_max ?_ le_rfl)))
    · exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) hc₂_le hc₂_nn (by linarith))
        (mul_nonneg params.τ₁_pos.le hε.le)
    · exact div_le_div_of_nonneg_right (mul_le_mul hc₁_le hc₂_le hc₂_nn (by positivity))
        (mul_nonneg (mul_nonneg params.τ₁_pos.le h1η₁.le) hε.le)
    · exact div_le_div_of_nonneg_right hc₂_le
        (mul_nonneg (mul_nonneg params.τ₁_pos.le params.β_pos.le) hε.le)
  have hlog_le := Real.log_le_log ((inv_pos.mpr hΔ₀).trans_le (le_max_left _ _)) hΔ_le
  have hΔFθ : ΔF₁ / (θ₁ * params.η₁) ≤ ΔF₂ / (θ₂ * params.η₁) :=
    (div_le_div_of_nonneg_right hΔF (mul_pos hθ₁ hη₁).le).trans
      (div_le_div_of_nonneg_left hΔF₂ (mul_pos hθ₂ hη₁)
        (mul_le_mul_of_nonneg_right hθ hη₁.le))
  have hS_le : ΔF₁ / (θ₁ * params.η₁) * (1 + κ₁ * params.β) * Δ_inv₁ * ε⁻¹ ≤
      ΔF₂ / (θ₂ * params.η₁) * (1 + κ₂ * params.β) * Δ_inv₂ * ε⁻¹ := by
    have hΔ₁_nn : 0 ≤ ΔF₁ / (θ₁ * params.η₁) := div_nonneg hΔF₁ (mul_pos hθ₁ hη₁).le
    have hΔ₂_nn : 0 ≤ ΔF₂ / (θ₂ * params.η₁) := div_nonneg hΔF₂ (mul_pos hθ₂ hη₁).le
    have hc₂₂_nn : 0 ≤ 1 + κ₂ * params.β := hc₂_nn.trans hc₂_le
    have hΔ₁_pos : 0 ≤ Δ_inv₁ := ((inv_pos.mpr hΔ₀).trans_le (le_max_left _ _)).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hΔFθ hc₂_le hc₂_nn hΔ₂_nn) hΔ_le hΔ₁_pos
        (mul_nonneg hΔ₂_nn hc₂₂_nn)) (inv_pos.mpr hε).le
  have h1c₃_nn : 0 ≤ 1 + ((params.Γ_max : ℝ) + 1 +
      ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|)) := by
    have := div_nonneg (Real.log_nonneg (params.one_le_τ₃.trans params.τ₃_le_τ₄))
      (abs_nonneg (Real.log params.τ₂))
    positivity
  gcongr

lemma zpow_neg_two_eq_inv_sq (ε : ℝ) : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by simp

lemma zpow_neg_two_eq_rpow (ε : ℝ) : ε ^ (-2 : ℤ) = ε ^ (-2 : ℝ) := by simp

/-- Uniform upper bound on `iterComplexityBound` of order `max κ L * κ ^ 2 * ε ^ (-2 : ℤ)` for
`κ₀ ≤ κ`, `0 < L`, and `0 < ε ≤ 1`. -/
lemma exists_bound_iterComplexityBound (params : LowderParams) {θ ΔF κ₀ : ℝ}
    (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hκ₀ : 0 < κ₀) :
    ∃ C > 0, ∀ {κ L ε : ℝ}, κ₀ ≤ κ → 0 < L → 0 < ε → ε ≤ 1 →
      iterComplexityBound params L θ ΔF κ ε ≤ C * (max κ L * κ ^ 2 * ε ^ (-2 : ℤ)) := by
  have hΔ₀ := lt_of_lt_of_le params.δ₀_pos params.δ₀_le_Δ₀
  have hη₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  have h1η₁ := sub_pos.mpr params.η₁_lt_one
  have hτ₂_neg := Real.log_neg (lt_of_lt_of_le params.τ₁_pos params.τ₁_le_τ₂) params.τ₂_lt_one
  have habs_pos : 0 < |Real.log params.τ₂| := abs_pos.mpr hτ₂_neg.ne
  have hlogτ₄ := Real.log_nonneg (params.one_le_τ₃.trans params.τ₃_le_τ₄)
  let c₃_ub : ℝ := (params.Γ_max : ℝ) + 1 +
    ((params.Γ_max : ℝ) + 2) * (Real.log params.τ₄ / |Real.log params.τ₂|)
  have hc₃_nn : 0 ≤ c₃_ub := by
    have := div_nonneg hlogτ₄ habs_pos.le; positivity
  let A_H : ℝ := 3 + κ₀⁻¹
  let A_c₁ : ℝ := (7 / 2 + (2 * κ₀)⁻¹) / θ
  let A_c₂ : ℝ := κ₀⁻¹ + params.β
  let M_Δ : ℝ := max (params.Δ₀⁻¹ / κ₀ ^ 2)
    (max (A_H * A_c₂ / params.τ₁)
      (max (A_c₁ * A_c₂ / (params.τ₁ * (1 - params.η₁)))
        (max (A_c₂ / (params.τ₁ * params.β * κ₀)) (params.τ₁⁻¹ / κ₀ ^ 2))))
  have hM_Δ : 0 < M_Δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_const : ℝ := ((params.Γ_max : ℝ) + 1) * (1 + Real.log params.τ₄ / |Real.log params.τ₂|)
  have hC_const : 0 ≤ C_const := by positivity
  let C : ℝ := (1 + c₃_ub) * (ΔF / (θ * params.η₁) * A_c₂ * M_Δ) +
    (|Real.log params.Δ₀| / κ₀ ^ 3 + M_Δ / κ₀) / |Real.log params.τ₂| + C_const / κ₀ ^ 3 + 1
  have hA_c₂ : 0 < A_c₂ := by dsimp only [A_c₂]; positivity [params.β_pos]
  have hC_pos : 0 < C := by
    have : 0 ≤ (1 + c₃_ub) * (ΔF / (θ * params.η₁) * A_c₂ * M_Δ) := by positivity
    have : 0 ≤ (|Real.log params.Δ₀| / κ₀ ^ 3 + M_Δ / κ₀) / |Real.log params.τ₂| := by positivity
    have : 0 ≤ C_const / κ₀ ^ 3 := by positivity
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun {κ L ε} hκ hL hε hε1 ↦ ?_⟩
  set M := max κ L
  have hκ_pos : 0 < κ := hκ₀.trans_le hκ
  have hκM : κ ≤ M := le_max_left κ L
  have hLM : L ≤ M := le_max_right κ L
  have hκ₀M : κ₀ ≤ M := hκ.trans hκM
  have hM_pos : 0 < M := hκ₀.trans_le hκ₀M
  have h1_κ : 1 ≤ κ₀⁻¹ * κ := by rw [inv_mul_eq_div]; exact (one_le_div hκ₀).mpr hκ
  have h1_M : 1 ≤ κ₀⁻¹ * M := by rw [inv_mul_eq_div]; exact (one_le_div hκ₀).mpr hκ₀M
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hεinv_sq : ε⁻¹ ≤ ε ^ (-2 : ℤ) := by
    rw [zpow_neg_two_eq_inv_sq, sq, mul_inv]
    exact le_mul_of_one_le_right (inv_pos.mpr hε).le hεinv
  have hε2 : 1 ≤ ε ^ (-2 : ℤ) := hεinv.trans hεinv_sq
  have h1_2 : 1 ≤ (M * κ * ε⁻¹) / κ₀ ^ 2 := by
    rw [one_le_div (pow_pos hκ₀ 2)]
    have hMκ : κ₀ ^ 2 ≤ M * κ := by nlinarith
    exact hMκ.trans (le_mul_of_one_le_right (by positivity) hεinv)
  have h1_3 : 1 ≤ (M * κ ^ 2 * ε ^ (-2 : ℤ)) / κ₀ ^ 3 := by
    rw [one_le_div (pow_pos hκ₀ 3)]
    have hMκ2 : κ₀ ^ 3 ≤ M * κ ^ 2 := by
      calc κ₀ ^ 3 = κ₀ * κ₀ ^ 2 := by ring
        _ ≤ M * κ ^ 2 := mul_le_mul hκ₀M (pow_le_pow_left₀ hκ₀.le hκ 2) (sq_nonneg κ₀) hM_pos.le
    exact hMκ2.trans (le_mul_of_one_le_right (by positivity) hε2)
  have hκH_le : 2 * κ + L + 1 ≤ A_H * M := by dsimp only [A_H]; linarith
  have hc₁_le : (L + κ + (2 * κ + L + 1) / 2) / θ ≤ A_c₁ * M := by
    have hhalf : (2 * κ₀)⁻¹ = 1 / 2 * κ₀⁻¹ := by rw [mul_inv]; ring
    calc (L + κ + (2 * κ + L + 1) / 2) / θ
        = (3 / 2 * L + 2 * κ + 1 / 2) / θ := by ring
      _ ≤ (3 / 2 * M + 2 * M + 1 / 2 * (κ₀⁻¹ * M)) / θ :=
          div_le_div_of_nonneg_right (by linarith) hθ.le
      _ = A_c₁ * M := by dsimp only [A_c₁]; rw [hhalf]; ring
  have hc₂_le : 1 + κ * params.β ≤ A_c₂ * κ := by dsimp only [A_c₂]; linarith
  have hc₂_nn : 0 ≤ 1 + κ * params.β := by nlinarith [params.β_pos]
  rw [iterComplexityBound_def]; dsimp only
  set Δ_inv := max params.Δ₀⁻¹
    (max ((2 * κ + L + 1) * (1 + κ * params.β) / (params.τ₁ * ε))
      (max ((L + κ + (2 * κ + L + 1) / 2) / θ * (1 + κ * params.β) /
          (params.τ₁ * (1 - params.η₁) * ε))
        (max ((1 + κ * params.β) / (params.τ₁ * params.β * ε)) params.τ₁⁻¹)))
  have hΔ_le : Δ_inv ≤ M_Δ * (M * κ * ε⁻¹) := by
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · calc params.Δ₀⁻¹ ≤ params.Δ₀⁻¹ * ((M * κ * ε⁻¹) / κ₀ ^ 2) :=
            le_mul_of_one_le_right (inv_pos.mpr hΔ₀).le h1_2
        _ = (params.Δ₀⁻¹ / κ₀ ^ 2) * (M * κ * ε⁻¹) := by ring
        _ ≤ M_Δ * (M * κ * ε⁻¹) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hm := mul_le_mul hκH_le hc₂_le hc₂_nn (by dsimp only [A_H]; positivity)
      have h1 : (2 * κ + L + 1) * (1 + κ * params.β) / (params.τ₁ * ε) ≤
          (A_H * A_c₂ / params.τ₁) * (M * κ * ε⁻¹) := by
        calc _ ≤ (A_H * M * (A_c₂ * κ)) / (params.τ₁ * ε) :=
              div_le_div_of_nonneg_right hm (mul_nonneg params.τ₁_pos.le hε.le)
          _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · have hm := mul_le_mul hc₁_le hc₂_le hc₂_nn (by dsimp only [A_c₁]; positivity)
      have h1 : (L + κ + (2 * κ + L + 1) / 2) / θ * (1 + κ * params.β) /
          (params.τ₁ * (1 - params.η₁) * ε) ≤
          (A_c₁ * A_c₂ / (params.τ₁ * (1 - params.η₁))) * (M * κ * ε⁻¹) := by
        calc _ ≤ (A_c₁ * M * (A_c₂ * κ)) / (params.τ₁ * (1 - params.η₁) * ε) :=
              div_le_div_of_nonneg_right hm
                (mul_nonneg (mul_nonneg params.τ₁_pos.le h1η₁.le) hε.le)
          _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity))
    · have h1 : (1 + κ * params.β) / (params.τ₁ * params.β * ε) ≤
          (A_c₂ / (params.τ₁ * params.β * κ₀)) * (M * κ * ε⁻¹) := by
        have hcoeff : 0 ≤ A_c₂ / (params.τ₁ * params.β * κ₀) :=
          div_nonneg hA_c₂.le (by positivity [params.τ₁_pos, params.β_pos])
        calc _ ≤ (A_c₂ * κ) / (params.τ₁ * params.β * ε) :=
              div_le_div_of_nonneg_right hc₂_le
                (mul_nonneg (mul_nonneg params.τ₁_pos.le params.β_pos.le) hε.le)
          _ = (A_c₂ / (params.τ₁ * params.β * κ₀)) * (κ₀ * κ * ε⁻¹) := by
              field_simp [hκ₀.ne', params.τ₁_pos.ne', params.β_pos.ne', hε.ne']
          _ ≤ (A_c₂ / (params.τ₁ * params.β * κ₀)) * (M * κ * ε⁻¹) := by gcongr
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)) (by positivity))
    · calc params.τ₁⁻¹ ≤ params.τ₁⁻¹ * ((M * κ * ε⁻¹) / κ₀ ^ 2) :=
            le_mul_of_one_le_right (inv_pos.mpr params.τ₁_pos).le h1_2
        _ = (params.τ₁⁻¹ / κ₀ ^ 2) * (M * κ * ε⁻¹) := by ring
        _ ≤ M_Δ * (M * κ * ε⁻¹) := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity)
  have hS_le : ΔF / (θ * params.η₁) * (1 + κ * params.β) * Δ_inv * ε⁻¹ ≤
      (ΔF / (θ * params.η₁) * A_c₂ * M_Δ) * (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by
    have hΔF_nn : 0 ≤ ΔF / (θ * params.η₁) := div_nonneg hΔF (mul_pos hθ hη₁).le
    calc ΔF / (θ * params.η₁) * (1 + κ * params.β) * Δ_inv * ε⁻¹
        ≤ ΔF / (θ * params.η₁) * (A_c₂ * κ) * (M_Δ * (M * κ * ε⁻¹)) * ε⁻¹ := by gcongr
      _ = (ΔF / (θ * params.η₁) * A_c₂ * M_Δ) * (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by
          rw [zpow_neg_two_eq_inv_sq, ← inv_pow]; ring
  have hΔ_pos : 0 < Δ_inv := (inv_pos.mpr hΔ₀).trans_le (le_max_left _ _)
  have hlog_Δ : (Real.log params.Δ₀ + Real.log Δ_inv) / |Real.log params.τ₂| ≤
      ((|Real.log params.Δ₀| / κ₀ ^ 3 + M_Δ / κ₀) / |Real.log params.τ₂|) *
        (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by
    have hlog_x : Real.log Δ_inv ≤ Δ_inv := by linarith [Real.log_le_sub_one_of_pos hΔ_pos]
    have hMκ_le : M * κ * ε⁻¹ ≤ κ₀⁻¹ * (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by
      calc M * κ * ε⁻¹ = M * κ * 1 * ε⁻¹ := by ring
        _ ≤ M * κ * (κ₀⁻¹ * κ) * ε ^ (-2 : ℤ) := by gcongr
        _ = κ₀⁻¹ * (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by ring
    have hnum : Real.log params.Δ₀ + Real.log Δ_inv ≤
        (|Real.log params.Δ₀| / κ₀ ^ 3 + M_Δ / κ₀) * (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by
      calc Real.log params.Δ₀ + Real.log Δ_inv
          ≤ |Real.log params.Δ₀| + M_Δ * (M * κ * ε⁻¹) :=
            add_le_add (le_abs_self _) (hlog_x.trans hΔ_le)
        _ ≤ |Real.log params.Δ₀| * ((M * κ ^ 2 * ε ^ (-2 : ℤ)) / κ₀ ^ 3) +
              M_Δ * (κ₀⁻¹ * (M * κ ^ 2 * ε ^ (-2 : ℤ))) :=
            add_le_add (le_mul_of_one_le_right (abs_nonneg _) h1_3)
              (mul_le_mul_of_nonneg_left hMκ_le hM_Δ.le)
        _ = (|Real.log params.Δ₀| / κ₀ ^ 3 + M_Δ / κ₀) * (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by
            rw [div_eq_mul_inv M_Δ κ₀]; ring
    exact (div_le_div_of_nonneg_right hnum habs_pos.le).trans_eq (by ring)
  have hconst_le : C_const ≤ (C_const / κ₀ ^ 3) * (M * κ ^ 2 * ε ^ (-2 : ℤ)) :=
    (le_mul_of_one_le_right hC_const h1_3).trans_eq (by ring)
  calc (1 + c₃_ub) * (ΔF / (θ * params.η₁) * (1 + κ * params.β) * Δ_inv * ε⁻¹) +
        (Real.log params.Δ₀ + Real.log Δ_inv) / |Real.log params.τ₂| + C_const
      ≤ (1 + c₃_ub) * ((ΔF / (θ * params.η₁) * A_c₂ * M_Δ) * (M * κ ^ 2 * ε ^ (-2 : ℤ))) +
          ((|Real.log params.Δ₀| / κ₀ ^ 3 + M_Δ / κ₀) / |Real.log params.τ₂|) *
            (M * κ ^ 2 * ε ^ (-2 : ℤ)) +
          (C_const / κ₀ ^ 3) * (M * κ ^ 2 * ε ^ (-2 : ℤ)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS_le (by linarith)) hlog_Δ) hconst_le
    _ ≤ C * (M * κ ^ 2 * ε ^ (-2 : ℤ)) := by
        dsimp only [C]
        nlinarith [mul_nonneg (mul_nonneg hM_pos.le (sq_nonneg κ))
          (by positivity : 0 ≤ ε ^ (-2 : ℤ))]

private lemma eventually_Ioi_zero_le_one : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ≤ 1 :=
  ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le

/-- Worst-case iteration complexity is `O(max{κ_g, L} κ_g^2 ε^{-2})` uniformly for `κ_g ≥ κ₀`,
`L > 0`, and `ε → 0^+` (for any positive cutoff `κ₀ > 0`). -/
theorem teorema_pior_caso (params : LowderParams) {θ ΔF κ₀ : ℝ}
    (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hκ₀ : 0 < κ₀) :
    (fun p : (ℝ × ℝ) × ℝ ↦ iterComplexityBound params p.1.2 θ ΔF p.1.1 p.2)
      =O[(Filter.principal (Set.Ici κ₀) ×ˢ Filter.principal (Set.Ioi (0 : ℝ))) ×ˢ
          nhdsWithin 0 (Set.Ioi 0)]
      (fun p : (ℝ × ℝ) × ℝ ↦ max p.1.1 p.1.2 * p.1.1 ^ 2 * p.2 ^ (-2 : ℤ)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_iterComplexityBound params hθ hΔF hκ₀
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inl _).prod_inl _,
    ((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inr _).prod_inl _,
    (eventually_nhdsWithin_of_forall fun _ hx ↦ hx).prod_inr _,
    eventually_Ioi_zero_le_one.prod_inr _] with p hpκ hpL hpε0 hpε1
  have hκ_pos : 0 < p.1.1 := hκ₀.trans_le hpκ
  have hM_nn : 0 ≤ max p.1.1 p.1.2 := hκ_pos.le.trans (le_max_left _ _)
  have hnn := iterComplexityBound_nonneg (L := p.1.2) params hθ hΔF hκ_pos.le hpε0
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  exact hC hpκ hpL hpε0 hpε1

end WorstCaseIteration

end Papers.arxiv_2511_20783
