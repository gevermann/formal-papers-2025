module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20927.PolytopeHausdorff

/-!
# Counterexamples for Polytope Hausdorff Bounds (`arXiv:2505.20927v1`)

This module constructs genuine, non-degenerate, bounded-cell compact-polytope counterexamples
documenting the two algebraic/geometric discrepancies in the raw statement and proof of Lemma 5
(`\label{lemma:Hdist_polytopes}`, p. 5, Appendix E, p. 11) of Francesco Cordiano, Matin Jafarian,
and Bart De Schutter, *"Uncertainty Partitioning with Probabilistic Feasibility and Performance
Guarantees for Chance-Constrained Optimization"* (`arXiv:2505.20927v1`), under standard Lean
axioms:

1. `exists_counterexample_polytope_hausdorff_sub_sign`: exhibits a 1D symmetric-cell instance where
   `γ = τ`, so `‖γ - τ‖₂ / σ(C₀) = 0` while `Metric.hausdorffDist F_PP F_RP = 2`.
2. `exists_counterexample_stacked_polytope_singular_value`: exhibits a 2D two-mode stacked-piece
   instance where `1 ≤ σ(C₀)` and `1 ≤ σ(C₁)` with disjoint bounded uncertainty cells, while
   mixing active constraints across modes yields `Metric.hausdorffDist P_PP P_RP ≥ 16 > 2`.
3. `exists_counterexample_cartesian_vs_modeSelection`: exhibits a 1D two-mode, two-cell instance
   (`Z = 2, K = 2, ε = 0`) where `0 ∈ affinePPFeasibleSet` via per-cell mode selection yet the
   Cartesian `H_k × J_k` union fails both when `H_k.Nonempty` (union is empty) and when `H_k = ∅`
   (union admits infeasible points in `𝒳`).

## Main declarations

* `Papers.arxiv_2505_20927.exists_counterexample_polytope_hausdorff_sub_sign`.
* `Papers.arxiv_2505_20927.exists_counterexample_stacked_polytope_singular_value`.
* `Papers.arxiv_2505_20927.exists_counterexample_cartesian_vs_modeSelection`.

## Source correspondence

* Equations `\eqref{proof:hdist_bound:tFcal}`–`\eqref{proof:hdist_bound:tF_RP_k}`, Lemma 5
  (`\label{lemma:Hdist_polytopes}`, p. 5), and Appendix E (`\label{proof:vertex_1}`, p. 11).

## Formalization notes

Documents and provides explicit Lean witnesses for the Cartesian-product vs. per-cell
mode-selection discrepancy in `\eqref{proof:hdist_bound:tFcal}`–`\eqref{proof:hdist_bound:tF_RP_k}`
and the two Lemma 5 discrepancies resolved in `Papers.arxiv_2505_20927.PolytopeHausdorff`
(`affinePPFeasibleSet_eq_biUnion_modeSelection`, `hausdorffDist_polytope_tight_relax_le`,
`hausdorffDist_singleMode_uniform_le`, `hausdorffDist_singleMode_general_le`).
-/

@[expose] public section

noncomputable section

open Bornology Metric Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2505_20927

/-- **Counterexample 1 (Sign discrepancy `‖γ - τ‖₂` vs `‖γ + τ‖₂` in polytope Hausdorff bounds).**
For `n_x = 1, n_θ = 1, K = 1, Z = 1, n_c = 2` with `C₀ = !![1; -1]`, `D₀ = !![1; 1]`,
`b₀ = ![-2, -2]`, symmetric uncertainty cell `Dcell 0 = {θ | θ 0 ∈ [-1, 1]}` centered at
`htheta 0 = 0`, `hp 0 = 1`, and `ε = 0`: `F_PP = [-1, 1]` and `F_RP = [-3, 3]` are nonempty
compact polytopes with `Metric.hausdorffDist F_PP F_RP = 2`, while `γ = τ = ![1, 1]` makes
`‖γ - τ‖₂ / minSubmatrixSingularValue (C 0) = 0 < 2`. -/
theorem exists_counterexample_polytope_hausdorff_sub_sign :
    ∃ (C : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (D : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
      (b : Fin 1 → Fin 2 → ℝ) (Dcell : Fin 1 → Set (Fin 1 → ℝ))
      (htheta : Fin 1 → Fin 1 → ℝ) (hp : Fin 1 → ℝ),
      (∀ j, 0 ≤ hp j) ∧ (∑ j, hp j = 1) ∧
      (∀ j, htheta j ∈ Dcell j) ∧ (∀ j, (Dcell j).Nonempty) ∧ (∀ j, IsBounded (Dcell j)) ∧
      let F_PP := affinePPFeasibleSet Set.univ Dcell C D b htheta hp 0
      let F_RP := affineRPFeasibleSet Set.univ Dcell C D b htheta hp 0
      F_PP.Nonempty ∧ F_RP.Nonempty ∧ IsCompact F_PP ∧ IsCompact F_RP ∧
      minSubmatrixSingularValue (C 0) = 1 ∧
      ‖WithLp.toLp 2 (affineRelaxation Dcell D htheta 0 0 -
        affineTightening Dcell D htheta 0 0)‖ / minSubmatrixSingularValue (C 0) = 0 ∧
      Metric.hausdorffDist F_PP F_RP = 2 ∧
      ‖WithLp.toLp 2 (affineRelaxation Dcell D htheta 0 0 -
        affineTightening Dcell D htheta 0 0)‖ / minSubmatrixSingularValue (C 0) <
        Metric.hausdorffDist F_PP F_RP := by
  let C : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![1; -1]
  let D : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![1; 1]
  let b : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-2, -2]
  let Dcell : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ {θ | -1 ≤ θ 0 ∧ θ 0 ≤ 1}
  let htheta : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let hp : Fin 1 → ℝ := fun _ ↦ 1
  have hmem0 : htheta 0 ∈ Dcell 0 := by simp [htheta, Dcell]
  have hbdd0 : IsBounded (Dcell 0) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun θ hθ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]; exact abs_le.mpr hθ
  have hD_eval (θ : Fin 1 → ℝ) (l : Fin 2) : (D 0 *ᵥ (θ - htheta 0)) l = θ 0 := by
    fin_cases l <;> simp [D, htheta, Matrix.mulVec, dotProduct]
  have hD_eval' (θ : Fin 1 → ℝ) (l : Fin 2) : (D 0 *ᵥ (htheta 0 - θ)) l = -θ 0 := by
    fin_cases l <;> simp [D, htheta, Matrix.mulVec, dotProduct]
  have hτ_eq : affineTightening Dcell D htheta 0 0 = fun _ ↦ 1 := by
    ext l; rw [affineTightening_def]
    have himg : ((fun θ ↦ (D 0 *ᵥ (θ - htheta 0)) l) '' Dcell 0) = Set.Icc (-1) 1 := by
      ext v; simp only [mem_image, Dcell, Set.mem_ofPred_eq, Set.mem_Icc, hD_eval]
      exact ⟨fun ⟨θ, hθ, hv⟩ ↦ hv ▸ hθ, fun hv ↦ ⟨fun _ ↦ v, hv, rfl⟩⟩
    rw [himg, csSup_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have hγ_eq : affineRelaxation Dcell D htheta 0 0 = fun _ ↦ 1 := by
    ext l; rw [affineRelaxation_def]
    have himg : ((fun θ ↦ (D 0 *ᵥ (htheta 0 - θ)) l) '' Dcell 0) = Set.Icc (-1) 1 := by
      ext v; simp only [mem_image, Dcell, Set.mem_ofPred_eq, Set.mem_Icc, hD_eval']
      exact ⟨fun ⟨θ, hθ, hv⟩ ↦ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
        fun hv ↦ ⟨fun _ ↦ -v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, neg_neg v⟩⟩
    rw [himg, csSup_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have hrow0 (x : EuclideanSpace ℝ (Fin 1)) :
      (C 0 *ᵥ x.ofLp + D 0 *ᵥ htheta 0 + b 0) 0 = x.ofLp 0 - 2 := by
    simp [C, D, b, htheta, dotProduct]; ring
  have hrow1 (x : EuclideanSpace ℝ (Fin 1)) :
      (C 0 *ᵥ x.ofLp + D 0 *ᵥ htheta 0 + b 0) 1 = -x.ofLp 0 - 2 := by
    simp [C, D, b, htheta, dotProduct]; ring
  have hball_iff (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r ↔ -r ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ r := by
    simp only [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
  have hPP_ball : affinePPFeasibleSet Set.univ Dcell C D b htheta hp 0 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    classical
    ext x; rw [hball_iff 1, mem_affinePPFeasibleSet_iff]
    simp only [mem_univ, true_and, sub_zero, Fin.sum_univ_one, Fin.exists_fin_one, hp, hτ_eq]
    split_ifs with hc
    · exact ⟨fun _ ↦ ⟨by have h := hc 1; rw [hrow1] at h; simp at h; linarith,
        by have h := hc 0; rw [hrow0] at h; simp at h; linarith⟩, fun _ ↦ le_rfl⟩
    · refine ⟨fun h ↦ by norm_num at h, fun hx ↦ (hc fun l ↦ ?_).elim⟩
      fin_cases l
      · change (C 0 *ᵥ x.ofLp + D 0 *ᵥ htheta 0 + b 0) 0 ≤ -1; rw [hrow0]; linarith [hx.2]
      · change (C 0 *ᵥ x.ofLp + D 0 *ᵥ htheta 0 + b 0) 1 ≤ -1; rw [hrow1]; linarith [hx.1]
  have hRP_ball : affineRPFeasibleSet Set.univ Dcell C D b htheta hp 0 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
    classical
    ext x; rw [hball_iff 3, mem_affineRPFeasibleSet_iff]
    simp only [mem_univ, true_and, sub_zero, Fin.sum_univ_one, Fin.exists_fin_one, hp, hγ_eq]
    split_ifs with hc
    · exact ⟨fun _ ↦ ⟨by have h := hc 1; rw [hrow1] at h; linarith,
        by have h := hc 0; rw [hrow0] at h; linarith⟩, fun _ ↦ le_rfl⟩
    · refine ⟨fun h ↦ by norm_num at h, fun hx ↦ (hc fun l ↦ ?_).elim⟩
      fin_cases l
      · change (C 0 *ᵥ x.ofLp + D 0 *ᵥ htheta 0 + b 0) 0 ≤ 1; rw [hrow0]; linarith [hx.2]
      · change (C 0 *ᵥ x.ofLp + D 0 *ᵥ htheta 0 + b 0) 1 ≤ 1; rw [hrow1]; linarith [hx.1]
  have hσC : minSubmatrixSingularValue (C 0) = 1 := by
    classical
    rw [minSubmatrixSingularValue_def]; dsimp only
    let e₀ : Fin 1 → Fin 2 := fun _ ↦ 0
    have he0 : IsUnit ((C 0).submatrix e₀ id).det := by rw [Matrix.det_fin_one]; simp [C, e₀]
    split_ifs with hS
    · refine le_antisymm
        ((Finset.inf'_le (fun e ↦ ((C 0).submatrix e id).minSingularValue)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he0⟩)).trans_eq
          (by rw [matrix_minSingularValue_finOne]; simp [C, e₀]))
        ((Finset.le_inf'_iff hS _).mpr fun e _ ↦ ?_)
      rw [matrix_minSingularValue_finOne]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases hfin2 (e 0) with h | h <;> simp [C, h]
    · exact (hS ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he0⟩⟩).elim
  have hdist_eq : Metric.hausdorffDist
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3) = 2 := by
    refine le_antisymm ?_ ?_
    · refine Metric.hausdorffDist_le_of_mem_dist (by norm_num)
        (fun x hx ↦ ⟨x, Metric.closedBall_subset_closedBall (by norm_num) hx, by simp⟩) ?_
      intro y hy; rw [hball_iff 3] at hy
      let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ max (-1) (min 1 (y.ofLp 0)))
      have hp_mem : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
        (hball_iff 1 p).mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      refine ⟨p, hp_mem, ?_⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
      change |y.ofLp 0 - max (-1) (min 1 (y.ofLp 0))| ≤ 2
      rcases lt_trichotomy (y.ofLp 0) (-1) with hlt | heq | hgt
      · rw [min_eq_right (by linarith), max_eq_left hlt.le, abs_le]
        exact ⟨by linarith [hy.1], by linarith⟩
      · rw [heq]; norm_num
      · rcases le_or_gt (y.ofLp 0) 1 with hle1 | hgt1
        · rw [min_eq_right hle1, max_eq_right hgt.le, sub_self, abs_zero]; norm_num
        · rw [min_eq_left hgt1.le, max_eq_right (by norm_num), abs_le]
          exact ⟨by linarith, by linarith [hy.2]⟩
    · let y₃ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
      have hy₃ : y₃ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 :=
        (hball_iff 3 y₃).mpr (by simp [y₃])
      have hfin : Metric.hausdorffEDist
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (Metric.nonempty_closedBall.mpr (by norm_num : (0 : ℝ) ≤ 3))
          (Metric.nonempty_closedBall.mpr (by norm_num : (0 : ℝ) ≤ 1))
          Metric.isBounded_closedBall Metric.isBounded_closedBall
      refine le_trans ?_
        (Metric.hausdorffDist_comm
          (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (t := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3) ▸
          Metric.infDist_le_hausdorffDist_of_mem hy₃ hfin)
      rw [Metric.le_infDist (Metric.nonempty_closedBall.mpr (by norm_num))]
      intro x hx; rw [hball_iff 1] at hx
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
      change 2 ≤ |3 - x.ofLp 0|; rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2]
  refine ⟨C, D, b, Dcell, htheta, hp, fun _ ↦ by simp [hp], by simp [hp],
    fun j ↦ by fin_cases j; exact hmem0, fun j ↦ ⟨htheta j, by fin_cases j; exact hmem0⟩,
    fun j ↦ by fin_cases j; exact hbdd0, ?_⟩
  dsimp only; rw [hPP_ball, hRP_ball, hσC, hγ_eq, hτ_eq, sub_self]
  have hzero : ‖WithLp.toLp 2 (0 : Fin 2 → ℝ)‖ / (1 : ℝ) = 0 := by simp
  exact ⟨Metric.nonempty_closedBall.mpr (by norm_num),
    Metric.nonempty_closedBall.mpr (by norm_num),
    isCompact_closedBall 0 1, isCompact_closedBall 0 3, rfl, hzero, hdist_eq,
    by rw [hzero, hdist_eq]; norm_num⟩

/-- **Counterexample 2 (Stacked-block singular value discrepancy `σ(A^k)` vs `σ(C_h)`).**
For `n_x = 2, n_θ = 2, K = 2, Z = 2, n_c = 2`, let `C 0 = !![-1, 0; 0, -1]` (`σ(C 0) = 1`) and
`C 1 = !![1, 1/4; -1/4, 1]` (`σ(C 1) = √(17/16) > 1`), with disjoint compact cells
`Dcell 0 = [-1, 1] × [0, 1]` (`htheta 0 = ![0, 1/2]`) and `Dcell 1 = [-1, 1] × [2, 3]`
(`htheta 1 = ![0, 5/2]`). On the stacked piece `P_PP ⊆ P_RP` (`H_k = univ, J_k = univ`), both
polytopes are nonempty and compact, and `Metric.hausdorffDist P_PP P_RP ≥ 16 > 2 ≥ max_{h, j} ...`.
-/
theorem exists_counterexample_stacked_polytope_singular_value :
    ∃ (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → Fin 2 → ℝ) (Dcell : Fin 2 → Set (Fin 2 → ℝ))
      (htheta : Fin 2 → Fin 2 → ℝ),
      Disjoint (Dcell 0) (Dcell 1) ∧
      (∀ j, htheta j ∈ Dcell j) ∧ (∀ j, (Dcell j).Nonempty) ∧ (∀ j, IsBounded (Dcell j)) ∧
      1 ≤ minSubmatrixSingularValue (C 0) ∧ 1 ≤ minSubmatrixSingularValue (C 1) ∧
      let P_PP := affineStackedPPPiece Dcell C D b htheta Finset.univ Finset.univ
      let P_RP := affineStackedRPPiece Dcell C D b htheta Finset.univ Finset.univ
      P_PP.Nonempty ∧ P_RP.Nonempty ∧ IsCompact P_PP ∧ IsCompact P_RP ∧
      (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
        ‖WithLp.toLp 2 (affineRelaxation Dcell D htheta p.2 p.1 +
          affineTightening Dcell D htheta p.2 p.1)‖ /
          minSubmatrixSingularValue (C p.1)) <
        Metric.hausdorffDist P_PP P_RP := by
  classical
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![-1, 0; 0, -1], !![1, (1 / 4 : ℝ); -(1 / 4 : ℝ), 1]]
  let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]
  let b : Fin 2 → Fin 2 → ℝ := ![![0, -10], ![-4, -100]]
  let Dcell : Fin 2 → Set (Fin 2 → ℝ) := fun j ↦
    if j = 0 then {θ | -1 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ 0 ≤ θ 1 ∧ θ 1 ≤ 1}
    else {θ | -1 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ 2 ≤ θ 1 ∧ θ 1 ≤ 3}
  let htheta : Fin 2 → Fin 2 → ℝ := fun j ↦ if j = 0 then ![0, 1 / 2] else ![0, 5 / 2]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hD0 (θ : Fin 2 → ℝ) :
      θ ∈ Dcell 0 ↔ -1 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ 0 ≤ θ 1 ∧ θ 1 ≤ 1 := by simp [Dcell]
  have hD1 (θ : Fin 2 → ℝ) :
      θ ∈ Dcell 1 ↔ -1 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ 2 ≤ θ 1 ∧ θ 1 ≤ 3 := by simp [Dcell]
  have hdisj : Disjoint (Dcell 0) (Dcell 1) := by
    rw [Set.disjoint_left]; intro θ h0 h1
    rw [hD0] at h0; rw [hD1] at h1; linarith
  have hmem (j : Fin 2) : htheta j ∈ Dcell j := by
    rcases hfin2 j with rfl | rfl
    · rw [hD0]; simp [htheta]; norm_num
    · rw [hD1]; simp [htheta]; norm_num
  have hbdd (j : Fin 2) : IsBounded (Dcell j) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨3, fun θ hθ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    rcases hfin2 j with rfl | rfl
    · rw [hD0] at hθ; rcases hfin2 i with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rw [hD1] at hθ; rcases hfin2 i with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hD_htheta0 (j : Fin 2) : htheta j 0 = 0 := by
    rcases hfin2 j with rfl | rfl <;> simp [htheta]
  have hD_sub0 (j h : Fin 2) (θ : Fin 2 → ℝ) : (D h *ᵥ (θ - htheta j)) 0 = θ 0 := by
    simp [D, Matrix.mulVec, dotProduct, hD_htheta0 j]
  have hD_sub0' (j h : Fin 2) (θ : Fin 2 → ℝ) : (D h *ᵥ (htheta j - θ)) 0 = -θ 0 := by
    simp [D, Matrix.mulVec, dotProduct, hD_htheta0 j]
  have hD_sub1 (j h : Fin 2) (θ : Fin 2 → ℝ) : (D h *ᵥ (θ - htheta j)) 1 = 0 := by
    simp [D, Matrix.mulVec, dotProduct]
  have hD_sub1' (j h : Fin 2) (θ : Fin 2 → ℝ) : (D h *ᵥ (htheta j - θ)) 1 = 0 := by
    simp [D, Matrix.mulVec, dotProduct]
  have hDcell_x0 (j : Fin 2) {θ : Fin 2 → ℝ} (hθ : θ ∈ Dcell j) : -1 ≤ θ 0 ∧ θ 0 ≤ 1 := by
    rcases hfin2 j with rfl | rfl
    · rw [hD0] at hθ; exact ⟨hθ.1, hθ.2.1⟩
    · rw [hD1] at hθ; exact ⟨hθ.1, hθ.2.1⟩
  have hτ_eq (j h : Fin 2) : affineTightening Dcell D htheta j h = ![1, 0] := by
    ext l; rw [affineTightening_def]
    rcases hfin2 l with rfl | rfl
    · have himg : ((fun θ ↦ (D h *ᵥ (θ - htheta j)) 0) '' Dcell j) = Set.Icc (-1) 1 := by
        ext v; simp only [mem_image, Set.mem_Icc, hD_sub0]
        refine ⟨fun ⟨θ, hθ, hv⟩ ↦ hv ▸ hDcell_x0 j hθ, fun hv ↦ ?_⟩
        rcases hfin2 j with rfl | rfl
        · refine ⟨![v, 1 / 2], (hD0 _).mpr ?_, rfl⟩; norm_num [hv.1, hv.2]
        · refine ⟨![v, 5 / 2], (hD1 _).mpr ?_, rfl⟩; norm_num [hv.1, hv.2]
      simp [himg]
    · have himg : ((fun θ ↦ (D h *ᵥ (θ - htheta j)) 1) '' Dcell j) = {0} := by
        ext v; simp only [mem_image, mem_singleton_iff, hD_sub1]
        exact ⟨fun ⟨_, _, hv⟩ ↦ hv.symm, fun hv ↦ ⟨htheta j, hmem j, hv.symm⟩⟩
      simp [himg]
  have hγ_eq (j h : Fin 2) : affineRelaxation Dcell D htheta j h = ![1, 0] := by
    ext l; rw [affineRelaxation_def]
    rcases hfin2 l with rfl | rfl
    · have himg : ((fun θ ↦ (D h *ᵥ (htheta j - θ)) 0) '' Dcell j) = Set.Icc (-1) 1 := by
        ext v; simp only [mem_image, Set.mem_Icc, hD_sub0']
        refine ⟨fun ⟨θ, hθ, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
        · have hx := hDcell_x0 j hθ; rw [← hv]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · rcases hfin2 j with rfl | rfl
          · refine ⟨![-v, 1 / 2], (hD0 _).mpr ?_, neg_neg v⟩
            refine ⟨by simp; linarith [hv.2], by simp; linarith [hv.1],
              by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num,
              by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num⟩
          · refine ⟨![-v, 5 / 2], (hD1 _).mpr ?_, neg_neg v⟩
            refine ⟨by simp; linarith [hv.2], by simp; linarith [hv.1],
              by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num,
              by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num⟩
      simp [himg]
    · have himg : ((fun θ ↦ (D h *ᵥ (htheta j - θ)) 1) '' Dcell j) = {0} := by
        ext v; simp only [mem_image, mem_singleton_iff, hD_sub1']
        exact ⟨fun ⟨_, _, hv⟩ ↦ hv.symm, fun hv ↦ ⟨htheta j, hmem j, hv.symm⟩⟩
      simp [himg]
  have hsub_perm (M : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → Fin 2)
      (he : IsUnit (M.submatrix e id).det) :
      ∃ U : Matrix.unitaryGroup (Fin 2) ℝ,
        M.submatrix e id = (U : Matrix (Fin 2) (Fin 2) ℝ) * M := by
    have hinj : Function.Injective e := injective_of_isUnit_det_submatrix M he
    let π : Equiv.Perm (Fin 2) := Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj)
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if π i = j then 1 else 0
    have hP_unit : P ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (π i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hπne : π i ≠ π j := fun h ↦ hij (π.injective h)
          simp only [ite_true, hij, ite_false, mul_ite, mul_one, mul_zero]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hπne
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨⟨P, hP_unit⟩, ?_⟩
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (π i)]
    · simp [π]
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hσ_perm (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : IsUnit M.det) :
      minSubmatrixSingularValue M = M.minSingularValue := by
    rw [minSubmatrixSingularValue_def]; dsimp only
    have hid : IsUnit (M.submatrix id id).det := by simpa using hdet
    split_ifs with hS
    · refine le_antisymm
        ((Finset.inf'_le (fun e ↦ (M.submatrix e id).minSingularValue)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ id, hid⟩)).trans_eq (by simp))
        ((Finset.le_inf'_iff hS _).mpr fun e he ↦ ?_)
      obtain ⟨U, hU⟩ := hsub_perm M e (Finset.mem_filter.mp he).2
      rw [hU, matrix_minSingularValue_unitary_mul]
    · exact (hS ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ id, hid⟩⟩).elim
  have hC0_unit : C 0 ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hσC0 : minSubmatrixSingularValue (C 0) = 1 := by
    rw [hσ_perm (C 0) (Matrix.UnitaryGroup.det_isUnit ⟨C 0, hC0_unit⟩)]
    exact matrix_minSingularValue_of_mem_unitaryGroup (by norm_num) ⟨C 0, hC0_unit⟩
  let r : ℝ := Real.sqrt (17 / 16)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 17 / 16 := Real.sq_sqrt (by norm_num)
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := r⁻¹ • C 1
  have hU1_unit : U₁ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hr_inv : r⁻¹ ^ 2 * (17 / 16) = 1 := by
      rw [← hr_sq]; field_simp [hr_pos.ne']
    ext i j; rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      simp [U₁, C, Matrix.mul_apply, Fin.sum_univ_two]
    · ring_nf; exact hr_inv
    · ring
    · ring
    · ring_nf; exact hr_inv
  have hC1_eq : C 1 = r • U₁ := by simp [U₁, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  have hσC1 : 1 ≤ minSubmatrixSingularValue (C 1) := by
    have hdet1 : IsUnit (C 1).det := by rw [Matrix.det_fin_two]; simp [C]; norm_num
    rw [hσ_perm (C 1) hdet1, hC1_eq, matrix_minSingularValue_smul,
      matrix_minSingularValue_of_mem_unitaryGroup (by norm_num) ⟨U₁, hU1_unit⟩, mul_one,
      abs_of_pos hr_pos]
    exact (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (by norm_num))
  have hD_zero (j h : Fin 2) : D h *ᵥ htheta j = 0 := by
    ext l; fin_cases l <;> fin_cases j <;> simp [D, htheta, Matrix.mulVec, dotProduct]
  have hr00 (x : EuclideanSpace ℝ (Fin 2)) : (C 0 *ᵥ x.ofLp + b 0) 0 = -x.ofLp 0 := by
    simp [C, b, dotProduct]
  have hr01 (x : EuclideanSpace ℝ (Fin 2)) : (C 0 *ᵥ x.ofLp + b 0) 1 = -x.ofLp 1 - 10 := by
    simp [C, b, dotProduct]; ring
  have hr10 (x : EuclideanSpace ℝ (Fin 2)) :
      (C 1 *ᵥ x.ofLp + b 1) 0 = x.ofLp 0 + x.ofLp 1 / 4 - 4 := by
    simp [C, b, dotProduct]; ring
  have hr11 (x : EuclideanSpace ℝ (Fin 2)) :
      (C 1 *ᵥ x.ofLp + b 1) 1 = -x.ofLp 0 / 4 + x.ofLp 1 - 100 := by
    simp [C, b, dotProduct]; ring
  let P_PP := affineStackedPPPiece Dcell C D b htheta Finset.univ Finset.univ
  let P_RP := affineStackedRPPiece Dcell C D b htheta Finset.univ Finset.univ
  have hPP_iff (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ P_PP ↔ 1 ≤ x.ofLp 0 ∧ -10 ≤ x.ofLp 1 ∧
        x.ofLp 0 + x.ofLp 1 / 4 ≤ 3 ∧ -x.ofLp 0 / 4 + x.ofLp 1 ≤ 100 := by
    simp only [P_PP, mem_affineStackedPPPiece_iff, Finset.mem_univ, forall_true_left,
      hD_zero, add_zero, hτ_eq]
    constructor
    · intro hx
      have h00 := hx 0 0 0; rw [hr00] at h00; simp at h00
      have h01 := hx 0 0 1; rw [hr01] at h01; simp at h01
      have h10 := hx 1 0 0; rw [hr10] at h10; simp at h10
      have h11 := hx 1 0 1; rw [hr11] at h11; simp at h11
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hx1, hx2, hx3, hx4⟩ h _ l
      rcases hfin2 h with rfl | rfl <;> rcases hfin2 l with rfl | rfl
      · change (C 0 *ᵥ x.ofLp + b 0) 0 ≤ -1; rw [hr00]; linarith
      · change (C 0 *ᵥ x.ofLp + b 0) 1 ≤ -0; rw [hr01]; linarith
      · change (C 1 *ᵥ x.ofLp + b 1) 0 ≤ -1; rw [hr10]; linarith
      · change (C 1 *ᵥ x.ofLp + b 1) 1 ≤ -0; rw [hr11]; linarith
  have hRP_iff (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ P_RP ↔ -1 ≤ x.ofLp 0 ∧ -10 ≤ x.ofLp 1 ∧
        x.ofLp 0 + x.ofLp 1 / 4 ≤ 5 ∧ -x.ofLp 0 / 4 + x.ofLp 1 ≤ 100 := by
    simp only [P_RP, mem_affineStackedRPPiece_iff, Finset.mem_univ, forall_true_left,
      hD_zero, add_zero, hγ_eq]
    constructor
    · intro hx
      have h00 := hx 0 0 0; rw [hr00] at h00; simp at h00
      have h01 := hx 0 0 1; rw [hr01] at h01; simp at h01
      have h10 := hx 1 0 0; rw [hr10] at h10; simp at h10
      have h11 := hx 1 0 1; rw [hr11] at h11; simp at h11
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hx1, hx2, hx3, hx4⟩ h _ l
      rcases hfin2 h with rfl | rfl <;> rcases hfin2 l with rfl | rfl
      · change (C 0 *ᵥ x.ofLp + b 0) 0 ≤ 1; rw [hr00]; linarith
      · change (C 0 *ᵥ x.ofLp + b 0) 1 ≤ 0; rw [hr01]; linarith
      · change (C 1 *ᵥ x.ofLp + b 1) 0 ≤ 1; rw [hr10]; linarith
      · change (C 1 *ᵥ x.ofLp + b 1) 1 ≤ 0; rw [hr11]; linarith
  have hx₀_PP : WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ) ∈ P_PP := by rw [hPP_iff]; norm_num
  have hy₀_RP : WithLp.toLp 2 (![-1, 24] : Fin 2 → ℝ) ∈ P_RP := by rw [hRP_iff]; norm_num
  have hsub_P : P_PP ⊆ P_RP := fun x hx ↦ by
    rw [hPP_iff] at hx; rw [hRP_iff]
    exact ⟨by linarith [hx.1], hx.2.1, by linarith [hx.2.2.1], hx.2.2.2⟩
  have hRP_bdd : IsBounded P_RP := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨30, fun x hx ↦ ?_⟩; rw [hRP_iff] at hx
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    have hx0_hi : x.ofLp 0 ≤ 8 := by linarith [hx.2.1, hx.2.2.1]
    have hx1_hi : x.ofLp 1 ≤ 24 := by linarith [hx.1, hx.2.2.1]
    have h0_sq : x.ofLp 0 ^ 2 ≤ 64 := by nlinarith [hx.1, hx0_hi]
    have h1_sq : x.ofLp 1 ^ 2 ≤ 576 := by nlinarith [hx.2.1, hx1_hi]
    calc Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
        ≤ Real.sqrt ((30 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 30 := Real.sqrt_sq (by norm_num)
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
    (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
    (EuclideanSpace.proj 1).continuous
  have hPP_cl : IsClosed P_PP := by
    have heq : P_PP =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) ⁻¹' Set.Ici 1 ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) ⁻¹' Set.Ici (-10) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 + x.ofLp 1 / 4) ⁻¹' Set.Iic 3 ∩
         (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x.ofLp 0 / 4 + x.ofLp 1) ⁻¹' Set.Iic 100)) := by
      ext x; simp [hPP_iff]
    rw [heq]
    exact (isClosed_Ici.preimage hc0).inter ((isClosed_Ici.preimage hc1).inter
      ((isClosed_Iic.preimage (hc0.add (hc1.div_const 4))).inter
        (isClosed_Iic.preimage ((hc0.neg.div_const 4).add hc1))))
  have hRP_cl : IsClosed P_RP := by
    have heq : P_RP =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) ⁻¹' Set.Ici (-1) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) ⁻¹' Set.Ici (-10) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 + x.ofLp 1 / 4) ⁻¹' Set.Iic 5 ∩
         (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x.ofLp 0 / 4 + x.ofLp 1) ⁻¹' Set.Iic 100)) := by
      ext x; simp [hRP_iff]
    rw [heq]
    exact (isClosed_Ici.preimage hc0).inter ((isClosed_Ici.preimage hc1).inter
      ((isClosed_Iic.preimage (hc0.add (hc1.div_const 4))).inter
        (isClosed_Iic.preimage ((hc0.neg.div_const 4).add hc1))))
  have hdist_ge : 16 ≤ Metric.hausdorffDist P_PP P_RP := by
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 24]
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨y₀, hy₀_RP⟩ ⟨_, hx₀_PP⟩ hRP_bdd (hRP_bdd.subset hsub_P)
    refine le_trans ?_
      (Metric.hausdorffDist_comm (s := P_PP) (t := P_RP) ▸
        Metric.infDist_le_hausdorffDist_of_mem hy₀_RP hfin)
    rw [Metric.le_infDist ⟨_, hx₀_PP⟩]; intro x hx; rw [hPP_iff] at hx
    have hx1_le : x.ofLp 1 ≤ 8 := by linarith [hx.1, hx.2.2.1]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    have h1 : (24 - x.ofLp 1) ^ 2 ≤ (y₀ - x).ofLp 0 ^ 2 + (y₀ - x).ofLp 1 ^ 2 := by
      have hy1 : (y₀ - x).ofLp 1 = 24 - x.ofLp 1 := by simp [y₀]
      rw [hy1]; linarith [sq_nonneg ((y₀ - x).ofLp 0)]
    calc (16 : ℝ) = Real.sqrt ((16 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((24 - x.ofLp 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ ≤ Real.sqrt ((y₀ - x).ofLp 0 ^ 2 + (y₀ - x).ofLp 1 ^ 2) := Real.sqrt_le_sqrt h1
  have hsup_le :
      (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
        ‖WithLp.toLp 2 (affineRelaxation Dcell D htheta p.2 p.1 +
          affineTightening Dcell D htheta p.2 p.1)‖ /
          minSubmatrixSingularValue (C p.1)) ≤ 2 := by
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun p _ ↦ ?_
    rw [hγ_eq p.2 p.1, hτ_eq p.2 p.1]
    have hnorm2 : ‖WithLp.toLp 2 (![1, 0] + ![1, 0] : Fin 2 → ℝ)‖ = 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq4 : ‖(![1, 0] + ![1, 0] : Fin 2 → ℝ) 0‖ ^ 2 +
          ‖(![1, 0] + ![1, 0] : Fin 2 → ℝ) 1‖ ^ 2 = (2 : ℝ) ^ 2 := by norm_num
      rw [hsq4, Real.sqrt_sq (by norm_num)]
    rw [hnorm2]
    have hσ1 : 1 ≤ minSubmatrixSingularValue (C p.1) := by
      rcases p with ⟨h, _⟩; fin_cases h
      · exact hσC0.symm.le
      · exact hσC1
    exact div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)
  exact ⟨C, D, b, Dcell, htheta, hdisj, hmem, fun j ↦ ⟨htheta j, hmem j⟩, hbdd,
    hσC0.symm.le, hσC1, ⟨_, hx₀_PP⟩, ⟨_, hy₀_RP⟩,
    Metric.isCompact_of_isClosed_isBounded hPP_cl (hRP_bdd.subset hsub_P),
    Metric.isCompact_of_isClosed_isBounded hRP_cl hRP_bdd, by linarith⟩

/-- **Counterexample 3 (Cartesian `H_k × J_k` pieces vs. per-cell mode selection `(J, h_sel)`)**.
For `n_x = 1, n_θ = 1, K = 2, Z = 2, n_c = 1`, `𝒳 = [-1/2, 1/2]`, `Dcell = ![[-1, 0], [0, 1]]`,
`g₀(x, θ) = x + θ`, `g₁(x, θ) = x - θ`, `hp = ![1/2, 1/2]`, and `ε = 0`:
`0 ∈ affinePPFeasibleSet` (using mode `0` on `Dcell 0` and mode `1` on `Dcell 1`), whereas the
Cartesian union over `H_k.Nonempty` and `1 - ε ≤ ∑_{j ∈ J_k} hp j` is empty (so strictly smaller
than `affinePPFeasibleSet`) and the unrestricted Cartesian union including `H_k = ∅` contains
`1/2 ∉ affinePPFeasibleSet`. -/
theorem exists_counterexample_cartesian_vs_modeSelection :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (Dcell : Fin 2 → Set (Fin 1 → ℝ))
      (C : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (D : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (b : Fin 2 → Fin 1 → ℝ) (htheta : Fin 2 → Fin 1 → ℝ) (hp : Fin 2 → ℝ),
      IsCompact 𝒳 ∧ (∀ j, 0 < hp j) ∧ (∑ j, hp j = 1) ∧
      (∀ j, htheta j ∈ Dcell j) ∧ (∀ j, (Dcell j).Nonempty) ∧ (∀ j, IsBounded (Dcell j)) ∧
      (affinePPFeasibleSet 𝒳 Dcell C D b htheta hp 0).Nonempty ∧
      (⋃ (H_k : Finset (Fin 2)) (_ : H_k.Nonempty) (J_k : Finset (Fin 2))
          (_ : 1 - (0 : ℝ) ≤ ∑ j ∈ J_k, hp j),
        𝒳 ∩ affineStackedPPPiece Dcell C D b htheta H_k J_k) ≠
        affinePPFeasibleSet 𝒳 Dcell C D b htheta hp 0 ∧
      (⋃ (H_k : Finset (Fin 2)) (J_k : Finset (Fin 2))
          (_ : 1 - (0 : ℝ) ≤ ∑ j ∈ J_k, hp j),
        𝒳 ∩ affineStackedPPPiece Dcell C D b htheta H_k J_k) ≠
        affinePPFeasibleSet 𝒳 Dcell C D b htheta hp 0 := by
  classical
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  let Dcell : Fin 2 → Set (Fin 1 → ℝ) :=
    ![{θ | -1 ≤ θ 0 ∧ θ 0 ≤ 0}, {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}]
  let C : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
  let D : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![!![1], !![-1]]
  let b : Fin 2 → Fin 1 → ℝ := 0
  let htheta : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1 / 2, fun _ ↦ 1 / 2]
  let hp : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hmem : ∀ j, htheta j ∈ Dcell j := fun j ↦ by
    fin_cases j <;> simp [htheta, Dcell] <;> norm_num
  have hbdd : ∀ j, IsBounded (Dcell j) := fun j ↦ by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun θ hθ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
    fin_cases j
    · change -1 ≤ θ 0 ∧ θ 0 ≤ 0 at hθ; exact abs_le.mpr ⟨hθ.1, by linarith [hθ.2]⟩
    · change 0 ≤ θ 0 ∧ θ 0 ≤ 1 at hθ; exact abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
  have h0_PP : (0 : EuclideanSpace ℝ (Fin 1)) ∈ affinePPFeasibleSet 𝒳 Dcell C D b htheta hp 0 := by
    rw [affinePPFeasibleSet_eq_robust 𝒳 C D b htheta hp 0 (fun j ↦ ⟨htheta j, hmem j⟩) hbdd]
    refine ⟨by simp [𝒳], ?_⟩
    have hsat : ∀ j : Fin 2, ∃ h : Fin 2, ∀ θ ∈ Dcell j, affineBranchVec C D b h 0 θ ≤ 0 := by
      intro j; fin_cases j
      · refine ⟨0, fun θ hθ l ↦ ?_⟩
        change -1 ≤ θ 0 ∧ θ 0 ≤ 0 at hθ
        rw [Subsingleton.elim l 0]
        simp only [affineBranchVec_apply, C, D, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply, add_zero]
        linarith [hθ.2, show (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 from rfl]
      · refine ⟨1, fun θ hθ l ↦ ?_⟩
        change 0 ≤ θ 0 ∧ θ 0 ≤ 1 at hθ
        rw [Subsingleton.elim l 0]
        simp only [affineBranchVec_apply, C, D, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, add_zero]
        linarith [hθ.1, show (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 from rfl]
    simp only [hsat, ↓reduceIte, Fin.sum_univ_two, hp]
    norm_num
  have hJk_univ : ∀ J_k : Finset (Fin 2), 1 - (0 : ℝ) ≤ ∑ j ∈ J_k, hp j → J_k = Finset.univ := by
    intro J_k hsum; ext j; simp only [Finset.mem_univ, iff_true]
    by_contra hj
    have hle : ∑ k ∈ J_k, hp k ≤ hp (1 - j) := by
      fin_cases j
      · have hsub : J_k ⊆ ({1} : Finset (Fin 2)) := fun k hk ↦ by
          have hk2 := k.isLt; fin_cases k <;> simp_all
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ by
          fin_cases k <;> norm_num [hp])).trans_eq (by simp [hp])
      · have hsub : J_k ⊆ ({0} : Finset (Fin 2)) := fun k hk ↦ by
          have hk2 := k.isLt; fin_cases k <;> simp_all
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ by
          fin_cases k <;> norm_num [hp])).trans_eq (by simp [hp])
    have hj_val : hp (1 - j) = 1 / 2 := by fin_cases j <;> norm_num [hp]
    linarith
  have hnonempty_empty :
      (0 : EuclideanSpace ℝ (Fin 1)) ∉
        ⋃ (H_k : Finset (Fin 2)) (_ : H_k.Nonempty) (J_k : Finset (Fin 2))
            (_ : 1 - (0 : ℝ) ≤ ∑ j ∈ J_k, hp j),
          𝒳 ∩ affineStackedPPPiece Dcell C D b htheta H_k J_k := by
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    rintro ⟨H_k, ⟨h, hh⟩, J_k, hJ_sum, _, hx⟩
    have hJu := hJk_univ J_k hJ_sum
    subst hJu
    fin_cases h
    · have hp1 := hx 0 hh 1 (Finset.mem_univ 1)
      have hrob := forall_affineBranchVec_le_zero_iff C D b htheta
        ⟨htheta 1, hmem 1⟩ (hbdd 1) 0 0
      have hθ1 : affineBranchVec C D b 0 0 (fun _ ↦ (1 : ℝ)) ≤ 0 :=
        (hrob.mpr hp1) (fun _ ↦ 1) (by change 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1; norm_num)
      have h0 := hθ1 0
      simp [C, D, b, Matrix.mulVec, dotProduct] at h0; norm_num at h0
    · have hp0 := hx 1 hh 0 (Finset.mem_univ 0)
      have hrob := forall_affineBranchVec_le_zero_iff C D b htheta
        ⟨htheta 0, hmem 0⟩ (hbdd 0) 1 0
      have hθ0 : affineBranchVec C D b 1 0 (fun _ ↦ (-1 : ℝ)) ≤ 0 :=
        (hrob.mpr hp0) (fun _ ↦ -1) (by change -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 0; norm_num)
      have h0 := hθ0 0
      simp [C, D, b, Matrix.mulVec, dotProduct] at h0; norm_num at h0
  let x_bad : EuclideanSpace ℝ (Fin 1) := !₂[(1 / 2 : ℝ)]
  have hx_bad_X : x_bad ∈ 𝒳 := by
    simp [𝒳, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, x_bad]
  have hx_bad_in :
      x_bad ∈ ⋃ (H_k : Finset (Fin 2)) (J_k : Finset (Fin 2))
          (_ : 1 - (0 : ℝ) ≤ ∑ j ∈ J_k, hp j),
        𝒳 ∩ affineStackedPPPiece Dcell C D b htheta H_k J_k := by
    refine mem_iUnion.mpr ⟨∅, mem_iUnion.mpr ⟨Finset.univ, mem_iUnion.mpr
      ⟨by simp [Fin.sum_univ_two, hp]; norm_num, hx_bad_X, fun _ hh ↦ absurd hh (by simp)⟩⟩⟩
  have hx_bad_not_PP : x_bad ∉ affinePPFeasibleSet 𝒳 Dcell C D b htheta hp 0 := by
    rw [affinePPFeasibleSet_eq_robust 𝒳 C D b htheta hp 0 (fun j ↦ ⟨htheta j, hmem j⟩) hbdd]
    rintro ⟨_, hsum⟩
    have hfail : ¬ ∃ h : Fin 2, ∀ θ ∈ Dcell 0, affineBranchVec C D b h x_bad θ ≤ 0 := by
      rintro ⟨h, hh⟩
      have h0 := hh (fun _ ↦ 0) (by change -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0; norm_num) 0
      fin_cases h <;> simp [C, D, b, x_bad, Matrix.mulVec, dotProduct] at h0 <;> norm_num at h0
    have hle : (∑ j : Fin 2,
        if ∃ h : Fin 2, ∀ θ ∈ Dcell j, affineBranchVec C D b h x_bad θ ≤ 0 then hp j else 0) ≤
        1 / 2 := by
      rw [Fin.sum_univ_two, ite_eq_right hfail, zero_add]
      split_ifs <;> norm_num [hp]
    linarith
  refine ⟨𝒳, Dcell, C, D, b, htheta, hp, isCompact_closedBall 0 (1 / 2),
    fun j ↦ by fin_cases j <;> norm_num [hp], by simp [Fin.sum_univ_two, hp]; norm_num,
    hmem, fun j ↦ ⟨htheta j, hmem j⟩, hbdd, ⟨0, h0_PP⟩,
    fun heq ↦ hnonempty_empty (heq.symm ▸ h0_PP), fun heq ↦ hx_bad_not_PP (heq ▸ hx_bad_in)⟩

end Papers.arxiv_2505_20927

