module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.ClusterLPSolution
public import Papers.arxiv_2507_15417.TriangleAnalysis
public import Papers.arxiv_2507_15417.ClusterRounding
public import Papers.arxiv_2507_15417.PreclusteringCounterexamples
public import Papers.arxiv_2507_15417.Lemma72Counterexample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Approximation Theorems for Chromatic Correlation Clustering (`arXiv:2507.15417`)

This module combines the Chromatic Cluster LP solver (`ClusterLPSolution.lean`, Theorem
`thm:solution`) with the randomized rounding algorithms (`ClusterRounding.lean`, Algorithm 1;
`PivotRounding.lean` and `TriangleAnalysis.lean`, Algorithms 2–3) to establish the headline
approximation guarantees of Dahoon Lee, Chenglin Fan, and Euiwoong Lee, *1.64-Approximation for
Chromatic Correlation Clustering via Chromatic Cluster LP* (`arXiv:2507.15417`):

- `main_approximation_theorem` (**Theorem `thm:final`**, `main.tex:107-110`): `(18 / 11 + ε)`-
  approximation in expectation via Algorithm 3 (`clusterPivotMix`) applied to the near-optimal
  Chromatic Cluster LP solution `z` from `exists_near_optimal_clusterLP`.
- `main_approximation_1_64`: literal `1.64`-approximation (`18 / 11 < 1.64`).
- `clusterBasedRounding_two_add_eps_approx` (`main.tex:292-294`): `(2 + ε)`-approximation in
  expectation via Algorithm 1 (`clusterBasedRounding`).
- `main_theorems_nonvacuous`: unconditional joint non-vacuity witness on a concrete non-degenerate
  frustrated 3-vertex, 2-color instance (`opt φ = 1 > 0`).
-/

public section

namespace Papers.arxiv_2507_15417

section MainTheorems

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- **Theorem `thm:final`** (`main.tex:107-110`): for every finite Chromatic Correlation Clustering
instance `φ` with nonempty finite color set `L` and every `ε > 0`, there exists a feasible
Chromatic Cluster LP solution `z` on which Algorithm 3 (`clusterPivotMix` with `α = 18 / 11` and
`greedyRoundingFuncs`) achieves expected disagreement cost at most `(18 / 11 + ε) * opt(φ)`. -/
theorem main_approximation_theorem [Nonempty L] (φ : CCCInstance V L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ClusterLPSol V L) (hz : z.Feasible),
      pmfExpect (clusterPivotMix φ z hz greedyRoundingFuncs (18 / 11)
          (by norm_num) (by norm_num))
        (fun Φ ↦ (obj φ Φ : ℝ)) ≤ (18 / 11 + ε) * (opt φ : ℝ) := by
  have hε' : 0 < (11 / 18 : ℝ) * ε := by positivity
  obtain ⟨z, hz, hobj⟩ := exists_near_optimal_clusterLP φ hε'
  refine ⟨z, hz, ?_⟩
  have hround := clusterPivotMix_expect_obj_le_eighteen_elevenths φ z hz
  have hmul : (18 / 11 : ℝ) * z.obj φ ≤ (18 / 11 : ℝ) * ((1 + (11 / 18 : ℝ) * ε) * (opt φ : ℝ)) :=
    mul_le_mul_of_nonneg_left hobj (by norm_num)
  have heq : (18 / 11 : ℝ) * ((1 + (11 / 18 : ℝ) * ε) * (opt φ : ℝ)) =
      (18 / 11 + ε) * (opt φ : ℝ) := by ring
  linarith

/-- Literal `1.64`-approximation corollary of Theorem `thm:final` (`main.tex:107-110`): since
`18 / 11 = 1.6363... < 1.64`, taking `ε = 1 / 500` yields expected cost at most `1.64 * opt(φ)`. -/
theorem main_approximation_1_64 [Nonempty L] (φ : CCCInstance V L) :
    ∃ (z : ClusterLPSol V L) (hz : z.Feasible),
      pmfExpect (clusterPivotMix φ z hz greedyRoundingFuncs (18 / 11)
          (by norm_num) (by norm_num))
        (fun Φ ↦ (obj φ Φ : ℝ)) ≤ (164 / 100 : ℝ) * (opt φ : ℝ) := by
  obtain ⟨z, hz, h⟩ := main_approximation_theorem φ (ε := 1 / 500) (by norm_num)
  refine ⟨z, hz, h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩

omit [DecidableEq V] [Fintype L] in
/-- Deterministic existence corollary of Theorem `thm:final`: for every `ε > 0`, there is a
clustering in the support of Algorithm 3 achieving cost at most `(18 / 11 + ε) * opt(φ)`. -/
theorem exists_clustering_obj_le_eighteen_elevenths_add [Finite L] [Nonempty L]
    (φ : CCCInstance V L) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ChromaticClustering V L, (obj φ Φ : ℝ) ≤ (18 / 11 + ε) * (opt φ : ℝ) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  obtain ⟨z, hz, hexp⟩ := main_approximation_theorem φ hε
  obtain ⟨Φ, _, hΦ⟩ := exists_mem_support_le_pmfExpect
    (clusterPivotMix φ z hz greedyRoundingFuncs (18 / 11) (by norm_num) (by norm_num))
    (fun Φ ↦ (obj φ Φ : ℝ))
  exact ⟨Φ, hΦ.trans hexp⟩

/-- **Theorem (`main.tex:292-294`)**: combining Algorithm 1 (`clusterBasedRounding`) with the
near-optimal Chromatic Cluster LP solution `z` yields a `(2 + ε)`-approximation in expectation
for every `ε > 0`. -/
theorem clusterBasedRounding_two_add_eps_approx [Nonempty L] (φ : CCCInstance V L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ClusterLPSol V L) (hz : z.Feasible),
      pmfExpect (clusterBasedRounding z hz) (fun Φ ↦ (obj φ Φ : ℝ)) ≤ (2 + ε) * (opt φ : ℝ) := by
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨z, hz, hobj⟩ := exists_near_optimal_clusterLP φ hε'
  refine ⟨z, hz, ?_⟩
  have hround := clusterBasedRounding_expect_obj_le φ z hz
  have hmul : 2 * z.obj φ ≤ 2 * ((1 + ε / 2) * (opt φ : ℝ)) :=
    mul_le_mul_of_nonneg_left hobj (by norm_num)
  linarith

end MainTheorems

/-! ### Unconditional Joint Non-Vacuity Witness -/

/-- Non-degenerate frustrated 3-vertex, 2-color witness instance: edges `(0, 1)` and `(0, 2)` have
color `0`, while `(1, 2)` has color `1`, giving `opt φ = 1 > 0`. -/
private def witnessInstance : CCCInstance (Fin 3) (Fin 2) where
  edge u v :=
    if u = v then CCCLabel.diag
    else if (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) then CCCLabel.color 1
    else CCCLabel.color 0
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have hc : (u.val = 1 ∧ v.val = 2 ∨ u.val = 2 ∧ v.val = 1) ↔
          (v.val = 1 ∧ u.val = 2 ∨ v.val = 2 ∧ u.val = 1) := by omega
      simp only [h, Ne.symm h, ↓reduceIte, hc]
  eq_diag_iff u v := by
    by_cases h : u = v
    · simp [h]
    · simp only [h, ↓reduceIte]; split_ifs <;> simp

private def witnessClustering : ChromaticClustering (Fin 3) (Fin 2) where
  val u v := if u = v then CCCLabel.diag else CCCLabel.color 0
  symm u v := by by_cases h : u = v <;> simp [h, Ne.symm]
  eq_diag_iff u v := by by_cases h : u = v <;> simp [h]
  color_trans u v c h w hwu hwv := by
    have huv : u ≠ v := by rintro rfl; simp at h
    simp only [huv, ↓reduceIte] at h
    injection h with hc; subst hc
    simp [Ne.symm hwu, Ne.symm hwv]

/-- Joint non-vacuity witness on a concrete non-degenerate instance (`V = Fin 3`, `L = Fin 2`,
`opt φ = 1 > 0`): simultaneously exhibits an optimal clustering, a feasible `ClusterLPSol`, a
feasible `BSCLPSol`, and the `(18 / 11 + 1 / 100)` expected approximation guarantee. -/
theorem main_theorems_nonvacuous :
    ∃ (φ : CCCInstance (Fin 3) (Fin 2)) (Φ : ChromaticClustering (Fin 3) (Fin 2))
      (z : ClusterLPSol (Fin 3) (Fin 2)) (hz : z.Feasible)
      (y : BSCLPSol (Fin 3) (Fin 2)),
      opt φ = 1 ∧
      IsOptimal φ Φ ∧
      BSCLPFeasible φ Φ (1 / 10) (1 / 1000) 2 y ∧
      pmfExpect (clusterPivotMix φ z hz greedyRoundingFuncs (18 / 11)
          (by norm_num) (by norm_num))
        (fun Ψ ↦ (obj φ Ψ : ℝ)) ≤ (18 / 11 + 1 / 100 : ℝ) * (opt φ : ℝ) := by
  have hobj1 : obj witnessInstance witnessClustering = 1 := by
    have h2 : 2 * obj witnessInstance witnessClustering = 2 := by
      rw [two_mul_obj]
      have hd0 : ∀ u : Fin 3, d0 (witnessInstance.row u) (witnessClustering.row u) =
          if u = 0 then 0 else 1 := by
        intro u
        fin_cases u
        · have h0 : Finset.univ.filter
              (fun v : Fin 3 ↦ witnessInstance.row 0 v ≠ witnessClustering.row 0 v) = ∅ := by
            ext v; fin_cases v <;> simp [witnessInstance, witnessClustering,
              CCCInstance.row_apply, ChromaticClustering.row_apply]
          simp [d0_eq_card_filter, h0]
        · have h1 : Finset.univ.filter
              (fun v : Fin 3 ↦ witnessInstance.row 1 v ≠ witnessClustering.row 1 v) = {2} := by
            ext v; fin_cases v <;> simp [witnessInstance, witnessClustering,
              CCCInstance.row_apply, ChromaticClustering.row_apply]
          simp [d0_eq_card_filter, h1]
        · have h2 : Finset.univ.filter
              (fun v : Fin 3 ↦ witnessInstance.row 2 v ≠ witnessClustering.row 2 v) = {1} := by
            ext v; fin_cases v <;> simp [witnessInstance, witnessClustering,
              CCCInstance.row_apply, ChromaticClustering.row_apply]
          simp [d0_eq_card_filter, h2]
      simp_rw [hd0]; decide
    omega
  have hopt_ge1 : ∀ Ψ : ChromaticClustering (Fin 3) (Fin 2), 1 ≤ obj witnessInstance Ψ := by
    intro Ψ
    by_contra h0
    have hobj0 : obj witnessInstance Ψ = 0 := by omega
    have h2 : 2 * obj witnessInstance Ψ = 0 := by omega
    rw [two_mul_obj] at h2
    have hrow : ∀ u v : Fin 3, witnessInstance.edge u v = Ψ.val u v := by
      intro u v
      have hd0 := (Finset.sum_eq_zero_iff.1 h2) u (Finset.mem_univ u)
      rw [d0_eq_sum_ite_nat] at hd0
      have hpt := (Finset.sum_eq_zero_iff.1 hd0) v (Finset.mem_univ v)
      by_contra hne
      simp [CCCInstance.row_apply, ChromaticClustering.row_apply, hne] at hpt
    have h01 : Ψ.val 0 1 = CCCLabel.color 0 := by rw [← hrow 0 1]; rfl
    have h02 : Ψ.val 0 2 = CCCLabel.color 0 := by rw [← hrow 0 2]; rfl
    have h12 : Ψ.val 1 2 = CCCLabel.color 1 := by rw [← hrow 1 2]; rfl
    have htr := (Ψ.color_trans 0 1 0 h01 2 (by decide) (by decide)).1
    rw [h02, h12] at htr
    exact color0_ne_color1 htr
  have hopt : IsOptimal witnessInstance witnessClustering := fun Ψ ↦ by
    rw [hobj1]; exact hopt_ge1 Ψ
  have hopt_eq : opt witnessInstance = 1 := by
    rw [← hopt.obj_eq_opt, hobj1]
  have hy_feas : BSCLPFeasible witnessInstance witnessClustering (1 / 10) (1 / 1000) 2
      (bsclpOfClustering 0 witnessClustering 2) :=
    bsclpOfClustering_feasible 0 witnessInstance witnessClustering witnessClustering (by omega)
      le_rfl (fun u v c hval hv ↦ by
        exfalso; apply hv
        rw [witnessClustering.mem_clusterOf, witnessClustering.sameCluster_iff, hval]; simp)
      (fun u ↦ Or.inl rfl)
  obtain ⟨z, hz, happrox⟩ := main_approximation_theorem witnessInstance (ε := 1 / 100) (by norm_num)
  exact ⟨witnessInstance, witnessClustering, z, hz, bsclpOfClustering 0 witnessClustering 2,
    hopt_eq, hopt, hy_feas, happrox⟩

end Papers.arxiv_2507_15417
