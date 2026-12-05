module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19989.GeneralCycleExamples

/-!
# Directed Ricci Flow on $2$-Cycles, $3$-Cycles, and Higher Cycles

This module formalizes the uniform-balancing directed cycle Ricci flow analysis of Section 6 of
Bai, Li, Liu, and Lai (*Ricci Flow on Weighted Digraphs with Balancing
Factor*, `arXiv:2509.19989v1`), building on `GeneralCycleExamples`:

1. **Directed $2$-cycle (`cycleTwoDigraph`)**:
   exact lazy transition distributions, $1$-Wasserstein distance $2\alpha - 1$ for
   $\alpha \in [1/2, 1]$, $\alpha$-Ricci curvature $2(1 - \alpha)$, Lin–Lu–Yau curvature $2$,
   and stationary continuous and discrete $\sigma$-normalized Ricci flows.
2. **Directed $3$-cycle (`cycleThreeDigraph`, uniform balancing $\beta_0 \in [0, 1]$)**:
   primal-dual Kantorovich–Rubinstein transport witness verification (`c3_wasserstein_of_witness`),
   exact $1$-Wasserstein distances, $\alpha$-Ricci curvatures, and Lin–Lu–Yau curvatures across
   all three balancing regimes ($0 \le \beta_0 < 1/2$, $\beta_0 = 1/2$, $1/2 < \beta_0 \le 1$),
   and stationary continuous and discrete flows for general $\sigma > 0$ and unit edge weights.
3. **General directed $n$-cycle for $n \ge 4$ (`cycleDigraph n`)**:
   explicit lazy distributions, primal shift coupling and dual $1$-Lipschitz witness proving
   $W_1(\mu_i^\alpha, \mu_{i+1}^\alpha) = 1$, vanishing $\alpha$-Ricci and Lin–Lu–Yau
   curvatures, and stationary continuous and discrete $\sigma$-normalized Ricci flows.

The non-uniform node-wise balancing evolution on `cycleThreeDigraph`
is formalized in `Papers.arxiv_2509_19989.VaryBetaCycle`.

## Main declarations

- `Papers.arxiv_2509_19989.cycleTwo_probWassersteinDist`,
  `Papers.arxiv_2509_19989.cycleTwo_alphaRicciCurvature`,
  `Papers.arxiv_2509_19989.cycleTwo_llyCurvature`,
  `Papers.arxiv_2509_19989.cycleTwo_stationary_flows`
- `Papers.arxiv_2509_19989.cycleThreeCurvatureVal`,
  `Papers.arxiv_2509_19989.c3_wasserstein_of_witness`,
  `Papers.arxiv_2509_19989.cycleThree_alphaRicciCurvature_eq`,
  `Papers.arxiv_2509_19989.cycleThree_probWassersteinDist_lower`,
  `Papers.arxiv_2509_19989.cycleThree_probWassersteinDist_half`,
  `Papers.arxiv_2509_19989.cycleThree_probWassersteinDist_upper`,
  `Papers.arxiv_2509_19989.cycleThree_llyCurvature_eq`,
  `Papers.arxiv_2509_19989.cycleThree_llyCurvature_cases`,
  `Papers.arxiv_2509_19989.cycleThree_stationary_flows`,
  `Papers.arxiv_2509_19989.cycleThree_stationary_flows_unit`
- `Papers.arxiv_2509_19989.cycleFourPlus_probWassersteinDist`,
  `Papers.arxiv_2509_19989.cycleFourPlus_alphaRicciCurvature`,
  `Papers.arxiv_2509_19989.cycleFourPlus_llyCurvature`,
  `Papers.arxiv_2509_19989.cycleFourPlus_stationary_flows`

## Source correspondence

- `main.tex` (`arXiv:2509.19989v1`, Section 6, Example 6.1).

## Formalization Notes

None.
-/

public section

open Digraph Filter Finset Function MeasureTheory ProbabilityTheory Relation Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2509_19989

/-! ### 1. Directed $2$-Cycle (`cycleTwoDigraph`) -/

section TwoCycle

/-- `cycleTwoDigraph` is strongly connected. -/
theorem cycleTwoDigraph_isStronglyConnected : cycleTwoDigraph.IsStronglyConnected :=
  cycleDigraph_isStronglyConnected 2

/-- `cycleTwoDigraph` is loopless. -/
theorem cycleTwoDigraph_isLoopless : cycleTwoDigraph.IsLoopless :=
  cycleDigraph_isLoopless (by omega)

/-- Exact unit shortest-path distances on `cycleTwoDigraph`. -/
theorem cycleTwo_directedDistance (i j : Fin 2) :
    directedDistance cycleTwoDigraph (fun _ _ ↦ 1) i j = if i = j then 0 else 1 := by
  rw [cycleTwoDigraph_def, cycleDigraph_directedDistance (by omega)]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact lazy probability distribution on `cycleTwoDigraph`. -/
theorem cycleTwo_lazyProbDist {w : Fin 2 → Fin 2 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleTwoDigraph.Adj u v → w u v = c) (hc : c ≠ 0)
    (β₀ α : ℝ) (x z : Fin 2) :
    lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) x α z = if z = x then α else 1 - α := by
  rw [cycleDigraph_lazyProbDist_const (by omega) hw hc β₀ α x z]
  fin_cases x <;> fin_cases z <;> simp [Fin.ext_iff]

/-- Exact directed $1$-Wasserstein distance `W₁(μ_x^α, μ_y^α) = 2 * α - 1` on `cycleTwoDigraph`
for `x ≠ y` and `α ∈ [1/2, 1]`. -/
theorem cycleTwo_probWassersteinDist {w : Fin 2 → Fin 2 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleTwoDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    {x y : Fin 2} (hxy : x ≠ y) :
    probWassersteinDist (directedDistance cycleTwoDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) x α)
        (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) y α) = 2 * α - 1 := by
  let d := directedDistance cycleTwoDigraph (fun _ _ ↦ 1)
  obtain ⟨hd_met, _, hP_nn, hP_sum⟩ :=
    cycleDigraph_balancingProbKernel_props (n := 2) (by omega) hw hc hβ₀
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have h01 : probWassersteinDist d
      (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 0 α)
      (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 1 α) = 2 * α - 1 := by
    let μ := lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 0 α
    let ν := lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 1 α
    have hμ_prob := isProbDist_lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀)
      (hP_nn 0) (hP_sum 0) hα01
    have hν_prob := isProbDist_lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀)
      (hP_nn 1) (hP_sum 1) hα01
    refine le_antisymm ?_ ?_
    · let π : Fin 2 → Fin 2 → ℝ := fun u v ↦
        if u = 0 ∧ v = 0 then 1 - α
        else if u = 0 ∧ v = 1 then 2 * α - 1
        else if u = 1 ∧ v = 1 then 1 - α else 0
      have hπ : IsDiscreteCoupling μ ν π := by
        refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
        · fin_cases u <;> fin_cases v <;> simp only [π] <;> norm_num <;> linarith [hα.1, hα.2]
        · fin_cases u <;>
            simp [μ, Fin.sum_univ_two, cycleTwo_lazyProbDist hw hc.ne' β₀ α, π]
          ring
        · fin_cases v <;>
            simp [ν, Fin.sum_univ_two, cycleTwo_lazyProbDist hw hc.ne' β₀ α, π]
          ring
      have hcost : ∑ u : Fin 2, ∑ v : Fin 2, π u v * d u v = 2 * α - 1 := by
        simp only [Fin.sum_univ_two, π, d, cycleTwo_directedDistance]; norm_num
      exact (probWassersteinDist_le_of_isDiscreteCoupling d (IsDirectedMetric.nonneg d) hπ).trans_eq
        hcost
    · let f : Fin 2 → ℝ := fun z ↦ if z = 0 then 0 else 1
      have hf : DirectedLipschitz d 1 f := fun u v ↦ by
        fin_cases u <;> fin_cases v <;> simp only [f, d, cycleTwo_directedDistance] <;> norm_num
      have hval : ∑ z : Fin 2, f z * (ν z - μ z) = 2 * α - 1 := by
        simp only [Fin.sum_univ_two, f, μ, ν, cycleTwo_lazyProbDist hw hc.ne' β₀ α]; norm_num; ring
      exact hval ▸ le_probWassersteinDist_of_directedLipschitz d hμ_prob hν_prob hf
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact h01
  · have hshift := cycleDigraph_probWassersteinDist_shift (n := 2) (by omega) hw hc hβ₀ hα01 1 0
    have hshift' : probWassersteinDist d
        (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 1 α)
        (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 0 α) =
        probWassersteinDist d
          (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 0 α)
          (lazyProbDist cycleTwoDigraph w (fun _ ↦ β₀) 1 α) := by
      simpa only [Fin.reduceAdd] using hshift.symm
    exact hshift'.trans h01
  · exact absurd rfl hxy

/-- Exact directed `α`-Ricci curvature `κ_α(x, y) = 2 * (1 - α)` on `cycleTwoDigraph` for `x ≠ y`
and `α ∈ [1/2, 1]`. -/
theorem cycleTwo_alphaRicciCurvature {w : Fin 2 → Fin 2 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleTwoDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    {x y : Fin 2} (hxy : x ≠ y) :
    alphaRicciCurvature cycleTwoDigraph w (fun _ ↦ β₀)
        (directedDistance cycleTwoDigraph (fun _ _ ↦ 1)) x y α = 2 * (1 - α) := by
  let d := directedDistance cycleTwoDigraph (fun _ _ ↦ 1)
  obtain ⟨_, _, hP_nn, hP_sum⟩ :=
    cycleDigraph_balancingProbKernel_props (n := 2) (by omega) hw hc hβ₀
  rw [alphaRicciCurvature_eq_prob cycleTwoDigraph w (fun _ ↦ β₀) d x y
      (hP_nn _) (hP_sum _) (hP_nn _) (hP_sum _) ⟨by linarith [hα.1], hα.2⟩,
    cycleTwo_probWassersteinDist hw hc hβ₀ hα hxy]
  have hd1 : d x y = 1 := by dsimp [d]; rw [cycleTwo_directedDistance, ite_eq_right hxy]
  rw [hd1, div_one]; ring

/-- Exact directed Lin–Lu–Yau Ricci curvature `κ(x, y) = 2` on `cycleTwoDigraph` for `x ≠ y`. -/
theorem cycleTwo_llyCurvature {w : Fin 2 → Fin 2 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleTwoDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) {x y : Fin 2} (hxy : x ≠ y) :
    llyCurvature cycleTwoDigraph w (fun _ ↦ β₀)
        (directedDistance cycleTwoDigraph (fun _ _ ↦ 1)) x y = 2 := by
  let d := directedDistance cycleTwoDigraph (fun _ _ ↦ 1)
  obtain ⟨hd_met, _, hP_nn, hP_sum⟩ :=
    cycleDigraph_balancingProbKernel_props (n := 2) (by omega) hw hc hβ₀
  have hlim := tendsto_alphaRicciCurvature_div cycleTwoDigraph w (fun _ ↦ β₀) d hxy
    (hP_nn _) (hP_sum _) (hP_nn _) (hP_sum _)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two] with α hα hlt1
  dsimp only [d]; rw [cycleTwo_alphaRicciCurvature hw hc hβ₀ ⟨hα.1.le, hlt1.le⟩ hxy]
  have hne : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 hlt1.ne'
  field_simp

/-- Exact average curvature, vanishing flow field, and stationary continuous & discrete Ricci flows
on `cycleTwoDigraph` with uniform edge weights `σ / 2` (`σ > 0`) and constant `β₀ ∈ [0, 1]`. -/
theorem cycleTwo_stationary_flows {σ : ℝ} (hσ : 0 < σ) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) :
    let d := directedDistance cycleTwoDigraph (fun _ _ ↦ 1)
    let w₀ : DigraphEdge cycleTwoDigraph → ℝ := fun _ ↦ σ / 2
    (sigmaAvgCurvature cycleTwoDigraph (fun _ ↦ β₀) d σ w₀ = 2) ∧
    (sigmaRicciFlowField cycleTwoDigraph (fun _ ↦ β₀) d σ w₀ = 0) ∧
    (IsSigmaRicciFlowSolution cycleTwoDigraph (fun _ ↦ β₀) d σ w₀ (fun _ ↦ w₀) ∧
      ∀ w', IsSigmaRicciFlowSolution cycleTwoDigraph (fun _ ↦ β₀) d σ w₀ w' →
        Set.EqOn w' (fun _ ↦ w₀) (Set.Ici 0)) ∧
    (∀ t : ℕ, sigmaDiscreteFlowIter cycleTwoDigraph σ (fun _ ↦ β₀) d s w₀ t = w₀) := by
  intro d w₀
  have hκ : llyCurvature cycleTwoDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d 0 1 = 2 :=
    cycleTwo_llyCurvature (fun _ _ _ ↦ rfl) zero_lt_one hβ₀ (by decide : (0 : Fin 2) ≠ 1)
  have havg : sigmaAvgCurvature cycleTwoDigraph (fun _ ↦ β₀) d σ w₀ = 2 := by
    rw [← hκ]; exact cycleDigraph_sigmaAvgCurvature_const (by omega : 2 ≤ 2) hσ hβ₀
  have hfield : sigmaRicciFlowField cycleTwoDigraph (fun _ ↦ β₀) d σ w₀ = 0 :=
    cycleDigraph_sigmaRicciFlowField_const (by omega : 2 ≤ 2) hσ hβ₀
  have hcont := cycleDigraph_isSigmaRicciFlowSolution_const (by omega : 2 ≤ 2) hσ hβ₀
  obtain ⟨_, _, hditer⟩ := cycleDigraph_sigmaDiscreteFlowIter_const (by omega : 2 ≤ 2) hσ hβ₀ s
  exact ⟨havg, hfield, hcont, hditer⟩

end TwoCycle

/-! ### 2. Directed $3$-Cycle (`cycleThreeDigraph`, Uniform Balancing) -/

section ThreeCycle

/-- Piecewise Lin–Lu–Yau curvature value `κ(β₀)` on the directed $3$-cycle across the three
balancing regimes: `3 * β₀` for `β₀ < 1/2`, `3 / 2` for `β₀ = 1/2`, and `3 * (1 - β₀)` for
`β₀ > 1/2`. -/
noncomputable def cycleThreeCurvatureVal (β₀ : ℝ) : ℝ :=
  if β₀ < 1 / 2 then 3 * β₀ else if β₀ = 1 / 2 then 3 / 2 else 3 * (1 - β₀)

/-- Definitional unfolding of `cycleThreeCurvatureVal`. -/
theorem cycleThreeCurvatureVal_def (β₀ : ℝ) :
    cycleThreeCurvatureVal β₀ =
      if β₀ < 1 / 2 then 3 * β₀ else if β₀ = 1 / 2 then 3 / 2 else 3 * (1 - β₀) := by rfl

/-- Evaluation of `cycleThreeCurvatureVal` in the lower regime `β₀ < 1/2`. -/
theorem cycleThreeCurvatureVal_of_lt {β₀ : ℝ} (h : β₀ < 1 / 2) :
    cycleThreeCurvatureVal β₀ = 3 * β₀ := by
  rw [cycleThreeCurvatureVal_def, ite_eq_left h]

/-- Evaluation of `cycleThreeCurvatureVal` at the balanced midpoint `β₀ = 1/2`. -/
theorem cycleThreeCurvatureVal_of_eq {β₀ : ℝ} (h : β₀ = 1 / 2) :
    cycleThreeCurvatureVal β₀ = 3 / 2 := by
  subst h; rw [cycleThreeCurvatureVal_def]; norm_num

/-- Evaluation of `cycleThreeCurvatureVal` in the upper regime `1/2 < β₀`. -/
theorem cycleThreeCurvatureVal_of_gt {β₀ : ℝ} (h : 1 / 2 < β₀) :
    cycleThreeCurvatureVal β₀ = 3 * (1 - β₀) := by
  rw [cycleThreeCurvatureVal_def]; split_ifs <;> linarith

/-- Evaluation of `cycleThreeCurvatureVal` for `β₀ ≤ 1/2`. -/
theorem cycleThreeCurvatureVal_eq_lower {β₀ : ℝ} (h : β₀ ≤ 1 / 2) :
    cycleThreeCurvatureVal β₀ = 3 * β₀ := by
  rw [cycleThreeCurvatureVal_def]; split_ifs <;> linarith

/-- Evaluation of `cycleThreeCurvatureVal` for `1/2 ≤ β₀`. -/
theorem cycleThreeCurvatureVal_eq_upper {β₀ : ℝ} (h : 1 / 2 ≤ β₀) :
    cycleThreeCurvatureVal β₀ = 3 * (1 - β₀) := by
  rw [cycleThreeCurvatureVal_def]; split_ifs <;> linarith

/-- `cycleThreeDigraph` is strongly connected. -/
theorem cycleThreeDigraph_isStronglyConnected : cycleThreeDigraph.IsStronglyConnected :=
  cycleDigraph_isStronglyConnected 3

/-- `cycleThreeDigraph` is loopless. -/
theorem cycleThreeDigraph_isLoopless : cycleThreeDigraph.IsLoopless :=
  cycleDigraph_isLoopless (by omega)

/-- Exact unit shortest-path distances on `cycleThreeDigraph`. -/
theorem cycleThree_directedDistance (i j : Fin 3) :
    directedDistance cycleThreeDigraph (fun _ _ ↦ 1) i j =
      (((j.val + 3 - i.val) % 3 : ℕ) : ℝ) :=
  cycleDigraph_directedDistance (by omega) i j

private lemma cycleThree_balancingProbKernel_general {w : Fin 3 → Fin 3 → ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v ≠ 0) (β : Fin 3 → ℝ) (x z : Fin 3) :
    balancingProbKernel cycleThreeDigraph w β x z =
      β x * (if z = x + 1 then 1 else 0) + (1 - β x) * (if z = x - 1 then 1 else 0) := by
  rw [balancingProbKernel_eq_of_isStronglyConnected cycleThreeDigraph
    cycleThreeDigraph_isStronglyConnected]
  have hout_sum : outWeightSum cycleThreeDigraph w x = w x (x + 1) := by
    rw [outWeightSum_def, cycleDigraph_outNeighbors, Finset.sum_singleton]
  have hin_sum : inWeightSum cycleThreeDigraph w x = w (x - 1) x := by
    rw [inWeightSum_def, cycleDigraph_inNeighbors, Finset.sum_singleton]
  have hout : outProbKernel cycleThreeDigraph w x z = if z = x + 1 then 1 else 0 := by
    rw [outProbKernel_def, hout_sum]
    split_ifs with hadj hz hz
    · have hzx : z = x + 1 := (cycleDigraph_adj 3 x z).1 hadj
      subst hzx; exact div_self (hw x (x + 1) hadj)
    · exact absurd ((cycleDigraph_adj 3 x z).1 hadj) hz
    · exact absurd ((cycleDigraph_adj 3 x z).2 hz) hadj
    · rfl
  have hin : inProbKernel cycleThreeDigraph w x z = if z = x - 1 then 1 else 0 := by
    rw [inProbKernel_def, hin_sum]
    split_ifs with hadj hz hz
    · have hzx : z = x - 1 := eq_sub_of_add_eq ((cycleDigraph_adj 3 z x).1 hadj).symm
      subst hzx; exact div_self (hw (x - 1) x hadj)
    · exact absurd (eq_sub_of_add_eq ((cycleDigraph_adj 3 z x).1 hadj).symm) hz
    · exact absurd ((cycleDigraph_adj 3 z x).2 (by rw [hz, sub_add_cancel])) hadj
    · rfl
  rw [hout, hin]

/-- Exact lazy probability distribution `μ_x^α` on `cycleThreeDigraph` for arbitrary nonzero
edge weights `w` and node-wise balancing factor `β`. -/
theorem cycleThree_lazyProbDist_general {w : Fin 3 → Fin 3 → ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v ≠ 0) (β : Fin 3 → ℝ) (α : ℝ) (x z : Fin 3) :
    lazyProbDist cycleThreeDigraph w β x α z =
      if z = x then α
      else if z = x + 1 then (1 - α) * β x
      else (1 - α) * (1 - β x) := by
  by_cases hzx : z = x
  · subst hzx; rw [lazyProbDist_self cycleThreeDigraph cycleThreeDigraph_isLoopless]
    exact (ite_eq_left rfl).symm
  · rw [lazyProbDist_ne cycleThreeDigraph w β hzx α,
      cycleThree_balancingProbKernel_general hw β x z, ite_eq_right hzx]
    fin_cases x <;> fin_cases z <;> simp [Fin.ext_iff] at hzx ⊢

/-- Exact lazy probability distribution `μ_x^α` on `cycleThreeDigraph` with constant positive
weights and constant balancing factor `β₀`. -/
theorem cycleThree_lazyProbDist {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : c ≠ 0)
    (β₀ α : ℝ) (x z : Fin 3) :
    lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) x α z =
      if z = x then α
      else if z = x + 1 then (1 - α) * β₀
      else (1 - α) * (1 - β₀) :=
  cycleThree_lazyProbDist_general (fun u v h ↦ (hw u v h).symm ▸ hc) (fun _ ↦ β₀) α x z

/-- Rotational invariance of `lazyProbDist` on `cycleThreeDigraph`. -/
theorem cycleThree_lazyProbDist_shift {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : c ≠ 0)
    (β₀ α : ℝ) (x z : Fin 3) :
    lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) (x + 1) α (z + 1) =
      lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) x α z :=
  cycleDigraph_lazyProbDist_shift (by omega) hw hc β₀ α x z

/-- Rotational invariance of unit shortest-path distances on `cycleThreeDigraph`. -/
theorem cycleThree_directedDistance_shift (i j : Fin 3) :
    directedDistance cycleThreeDigraph (fun _ _ ↦ 1) (i + 1) (j + 1) =
      directedDistance cycleThreeDigraph (fun _ _ ↦ 1) i j :=
  cycleDigraph_directedDistance_shift (by omega) i j

/-- Rotational invariance of directed $1$-Wasserstein distance on `cycleThreeDigraph`. -/
theorem cycleThree_probWassersteinDist_shift {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (x y : Fin 3) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) (x + 1) α)
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) (y + 1) α) =
      probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) x α)
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) y α) :=
  cycleDigraph_probWassersteinDist_shift (by omega) hw hc hβ₀ hα x y

/-- Directed metric, balancing-kernel nonnegativity, and row stochasticity on `cycleThreeDigraph`
for arbitrary positive edge weights `w` and node-wise balancing factor `β` valued in `[0, 1]`. -/
theorem cycleThree_balancingProbKernel_props {w : Fin 3 → Fin 3 → ℝ}
    (hwpos : ∀ u v, cycleThreeDigraph.Adj u v → 0 < w u v)
    {β : Fin 3 → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) :
    IsDirectedMetric (directedDistance cycleThreeDigraph (fun _ _ ↦ 1)) ∧
      (∀ z u, 0 ≤ balancingProbKernel cycleThreeDigraph w β z u) ∧
      (∀ z, ∑ u : Fin 3, balancingProbKernel cycleThreeDigraph w β z u = 1) :=
  ⟨isDirectedMetric_directedDistance cycleThreeDigraph cycleThreeDigraph_isStronglyConnected
      (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_lt_one),
    fun z ↦ balancingProbKernel_nonneg cycleThreeDigraph (fun u v h ↦ (hwpos u v h).le) (hβ z),
    fun z ↦ sum_balancingProbKernel_eq_one cycleThreeDigraph
      cycleThreeDigraph_isStronglyConnected hwpos β z⟩

private def c3Plan (p00 p01 p02 p10 p11 p12 p20 p21 p22 : ℝ) (u v : Fin 3) : ℝ :=
  if u = 0 ∧ v = 0 then p00 else if u = 0 ∧ v = 1 then p01
  else if u = 0 ∧ v = 2 then p02 else if u = 1 ∧ v = 0 then p10
  else if u = 1 ∧ v = 1 then p11 else if u = 1 ∧ v = 2 then p12
  else if u = 2 ∧ v = 0 then p20 else if u = 2 ∧ v = 1 then p21 else p22

private def c3Pot (v0 v1 v2 : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then v0 else if i = 1 then v1 else v2

/-- Primal-dual Kantorovich–Rubinstein certificate on `cycleThreeDigraph`: a feasible $3 \times 3$
transport plan of cost `val` together with a $1$-Lipschitz potential achieving dual value `val`
certifies `probWassersteinDist d μ ν = val`. -/
theorem c3_wasserstein_of_witness {μ ν : Fin 3 → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {μ0 μ1 μ2 ν0 ν1 ν2 val : ℝ}
    (hμ_eq : μ 0 = μ0 ∧ μ 1 = μ1 ∧ μ 2 = μ2) (hν_eq : ν 0 = ν0 ∧ ν 1 = ν1 ∧ ν 2 = ν2)
    (p00 p01 p02 p10 p11 p12 p20 p21 p22 : ℝ)
    (hpos : 0 ≤ p00 ∧ 0 ≤ p01 ∧ 0 ≤ p02 ∧ 0 ≤ p10 ∧ 0 ≤ p11 ∧ 0 ≤ p12 ∧
      0 ≤ p20 ∧ 0 ≤ p21 ∧ 0 ≤ p22)
    (hmarg : p00 + p01 + p02 = μ0 ∧ p10 + p11 + p12 = μ1 ∧ p20 + p21 + p22 = μ2 ∧
      p00 + p10 + p20 = ν0 ∧ p01 + p11 + p21 = ν1 ∧ p02 + p12 + p22 = ν2 ∧
      p01 + 2 * p02 + 2 * p10 + p12 + p20 + 2 * p21 = val)
    (v0 v1 v2 : ℝ)
    (hlip : v1 - v0 ≤ 1 ∧ v2 - v1 ≤ 1 ∧ v0 - v2 ≤ 1 ∧
      v2 - v0 ≤ 2 ∧ v0 - v1 ≤ 2 ∧ v1 - v2 ≤ 2)
    (hdual : v0 * (ν0 - μ0) + v1 * (ν1 - μ1) + v2 * (ν2 - μ2) = val) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1)) μ ν = val := by
  let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
  have hd_met : IsDirectedMetric d :=
    isDirectedMetric_directedDistance cycleThreeDigraph cycleThreeDigraph_isStronglyConnected
      (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_lt_one)
  rcases hμ_eq with ⟨hμ0, hμ1, hμ2⟩
  rcases hν_eq with ⟨hν0, hν1, hν2⟩
  rcases hpos with ⟨hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22⟩
  rcases hmarg with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hcost_eq⟩
  rcases hlip with ⟨hl01, hl12, hl20, hl02, hl10, hl21⟩
  refine le_antisymm ?_ ?_
  · let π := c3Plan p00 p01 p02 p10 p11 p12 p20 p21 p22
    have hπ : IsDiscreteCoupling μ ν π := by
      refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
      · fin_cases u <;> fin_cases v <;>
          simp [π, c3Plan, hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22]
      · fin_cases u <;> rw [Fin.sum_univ_three] <;>
          simp [π, c3Plan, hμ0, hμ1, hμ2, ← hr0, ← hr1, ← hr2, add_assoc]
      · fin_cases v <;> rw [Fin.sum_univ_three] <;>
          simp [π, c3Plan, hν0, hν1, hν2, ← hc0, ← hc1, ← hc2, add_assoc]
    have hcost : ∑ u : Fin 3, ∑ v : Fin 3, π u v * d u v = val := by
      simp only [Fin.sum_univ_three, π, c3Plan, d, cycleThree_directedDistance,
        Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, and_false, false_and]
      norm_num at hcost_eq ⊢; linarith
    exact (probWassersteinDist_le_of_isDiscreteCoupling d (IsDirectedMetric.nonneg d) hπ).trans_eq
      hcost
  · let f := c3Pot v0 v1 v2
    have hf : DirectedLipschitz d 1 f := fun u v ↦ by
      rw [one_mul]
      fin_cases u <;> fin_cases v <;> simp [f, c3Pot, d, cycleThree_directedDistance] <;> linarith
    have hval : ∑ z : Fin 3, f z * (ν z - μ z) = val := by
      rw [Fin.sum_univ_three]
      simp only [f, c3Pot, Fin.isValue, Fin.reduceEq, ↓reduceIte, hμ0, hμ1, hμ2, hν0, hν1, hν2]
      exact hdual
    exact hval ▸ le_probWassersteinDist_of_directedLipschitz d hμ hν hf

private lemma cycleThree_probWassersteinDist_01_lower {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) (1 / 2)) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α)
        (lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α) =
      1 - 3 * β₀ * (1 - α) := by
  have hβ01 : β₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ₀.1, by linarith [hβ₀.2]⟩
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨_, hP_nn, hP_sum⟩ :=
    cycleThree_balancingProbKernel_props (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ hβ01)
  have hμ := isProbDist_lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀)
    (hP_nn 0) (hP_sum 0) hα01
  have hν := isProbDist_lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀)
    (hP_nn 1) (hP_sum 1) hα01
  have hμ_eq : lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α 0 = α ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α 1 = (1 - α) * β₀ ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α 2 = (1 - α) * (1 - β₀) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [cycleThree_lazyProbDist (fun _ _ _ ↦ rfl) one_ne_zero] <;> simp
  have hν_eq : lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α 0 =
        (1 - α) * (1 - β₀) ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α 1 = α ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α 2 = (1 - α) * β₀ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [cycleThree_lazyProbDist (fun _ _ _ ↦ rfl) one_ne_zero] <;> simp
  exact c3_wasserstein_of_witness hμ hν hμ_eq hν_eq
    ((1 - α) * (1 - β₀)) (α - (1 - α) * (1 - β₀)) 0
    0 ((1 - α) * β₀) 0
    0 ((1 - α) * (1 - 2 * β₀)) ((1 - α) * β₀)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hβ₀.1, hβ₀.2, hα.1, hα.2])
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)
    0 1 (-1) (by norm_num) (by ring)

private lemma cycleThree_probWassersteinDist_01_upper {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Icc (1 / 2 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α)
        (lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α) =
      1 - 3 * (1 - β₀) * (1 - α) := by
  have hβ01 : β₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ₀.1], hβ₀.2⟩
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨_, hP_nn, hP_sum⟩ :=
    cycleThree_balancingProbKernel_props (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ hβ01)
  have hμ := isProbDist_lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀)
    (hP_nn 0) (hP_sum 0) hα01
  have hν := isProbDist_lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀)
    (hP_nn 1) (hP_sum 1) hα01
  have hμ_eq : lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α 0 = α ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α 1 = (1 - α) * β₀ ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 0 α 2 = (1 - α) * (1 - β₀) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [cycleThree_lazyProbDist (fun _ _ _ ↦ rfl) one_ne_zero] <;> simp
  have hν_eq : lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α 0 =
        (1 - α) * (1 - β₀) ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α 1 = α ∧
      lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) 1 α 2 = (1 - α) * β₀ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [cycleThree_lazyProbDist (fun _ _ _ ↦ rfl) one_ne_zero] <;> simp
  exact c3_wasserstein_of_witness hμ hν hμ_eq hν_eq
    ((1 - α) * (1 - β₀)) (α - (1 - α) * (1 - β₀)) 0
    0 ((1 - α) * (1 - β₀)) ((1 - α) * (2 * β₀ - 1))
    0 0 ((1 - α) * (1 - β₀))
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hβ₀.1, hβ₀.2, hα.1, hα.2])
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)
    0 1 2 (by norm_num) (by ring)

/-- Exact directed `α`-Ricci curvature on `cycleThreeDigraph` for constant positive edge
weights `w`, balancing factor `β₀ ∈ [0, 1]`, `α ∈ [1/2, 1]`, and any directed edge `(x, y)`. -/
theorem cycleThree_alphaRicciCurvature_eq {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    {x y : Fin 3} (hxy : cycleThreeDigraph.Adj x y) :
    alphaRicciCurvature cycleThreeDigraph w (fun _ ↦ β₀)
        (directedDistance cycleThreeDigraph (fun _ _ ↦ 1)) x y α =
      cycleThreeCurvatureVal β₀ * (1 - α) := by
  let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
  have hwpos : ∀ u v, cycleThreeDigraph.Adj u v → 0 < w u v := fun u v h ↦ (hw u v h).symm ▸ hc
  obtain ⟨_, hP_nn, hP_sum⟩ := cycleThree_balancingProbKernel_props hwpos (fun _ ↦ hβ₀)
  obtain ⟨_, hP1_nn, hP1_sum⟩ :=
    cycleThree_balancingProbKernel_props (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ hβ₀)
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have h_eq_unit : alphaRicciCurvature cycleThreeDigraph w (fun _ ↦ β₀) d x y α =
      alphaRicciCurvature cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d x y α := by
    rw [alphaRicciCurvature_eq_prob cycleThreeDigraph w (fun _ ↦ β₀) d x y
        (hP_nn _) (hP_sum _) (hP_nn _) (hP_sum _) hα01,
      alphaRicciCurvature_eq_prob cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d x y
        (hP1_nn _) (hP1_sum _) (hP1_nn _) (hP1_sum _) hα01]
    have hlazy : ∀ z, lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) z α =
        lazyProbDist cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) z α := fun z ↦ by
      ext q; rw [cycleThree_lazyProbDist hw hc.ne' β₀ α z q,
        cycleThree_lazyProbDist (fun _ _ _ ↦ rfl) one_ne_zero β₀ α z q]
    rw [hlazy x, hlazy y]
  have hd01 : d 0 1 = 1 := by simp [d, cycleThree_directedDistance]
  have h01 : alphaRicciCurvature cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d 0 1 α =
      cycleThreeCurvatureVal β₀ * (1 - α) := by
    rw [alphaRicciCurvature_eq_prob cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d 0 1
      (hP1_nn 0) (hP1_sum 0) (hP1_nn 1) (hP1_sum 1) hα01, hd01, div_one]
    rcases le_total β₀ (1 / 2) with hle | hge
    · rw [cycleThreeCurvatureVal_eq_lower hle,
        cycleThree_probWassersteinDist_01_lower ⟨hβ₀.1, hle⟩ hα]
      ring
    · rw [cycleThreeCurvatureVal_eq_upper hge,
        cycleThree_probWassersteinDist_01_upper ⟨hge, hβ₀.2⟩ hα]
      ring
  have hshift : ∀ u v : Fin 3,
      alphaRicciCurvature cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d (u + 1) (v + 1) α =
        alphaRicciCurvature cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d u v α :=
    cycleDigraph_alphaRicciCurvature_shift (by omega) (fun _ _ _ ↦ rfl) zero_lt_one hβ₀ hα01
  rw [h_eq_unit, (cycleDigraph_adj 3 x y).1 hxy]
  fin_cases x
  · exact h01
  · exact (hshift 0 1).trans h01
  · exact (hshift 1 2).trans ((hshift 0 1).trans h01)

private lemma cycleThree_probWassersteinDist_eq {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    {x y : Fin 3} (hxy : cycleThreeDigraph.Adj x y) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) x α)
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) y α) =
      1 - cycleThreeCurvatureVal β₀ * (1 - α) := by
  let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
  have hwpos : ∀ u v, cycleThreeDigraph.Adj u v → 0 < w u v := fun u v h ↦ (hw u v h).symm ▸ hc
  obtain ⟨_, hP_nn, hP_sum⟩ := cycleThree_balancingProbKernel_props hwpos (fun _ ↦ hβ₀)
  have hκ := cycleThree_alphaRicciCurvature_eq hw hc hβ₀ hα hxy
  rw [alphaRicciCurvature_eq_prob cycleThreeDigraph w (fun _ ↦ β₀) d x y
      (hP_nn _) (hP_sum _) (hP_nn _) (hP_sum _) ⟨by linarith [hα.1], hα.2⟩] at hκ
  have hd1 : d x y = 1 := by
    rw [(cycleDigraph_adj 3 x y).1 hxy]
    fin_cases x <;> simp [d, cycleThree_directedDistance]
  rw [hd1, div_one] at hκ; linarith

/-- Exact directed $1$-Wasserstein distance on `cycleThreeDigraph` for `0 ≤ β₀ < 1/2`. -/
theorem cycleThree_probWassersteinDist_lower {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀_nonneg : 0 ≤ β₀) (hβ₀_lt : β₀ < 1 / 2)
    {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) {x y : Fin 3} (hxy : cycleThreeDigraph.Adj x y) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) x α)
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) y α) =
      1 - 3 * β₀ * (1 - α) := by
  rw [cycleThree_probWassersteinDist_eq hw hc ⟨hβ₀_nonneg, by linarith⟩ hα hxy,
    cycleThreeCurvatureVal_of_lt hβ₀_lt]

/-- Exact directed $1$-Wasserstein distance on `cycleThreeDigraph` for `β₀ = 1/2`. -/
theorem cycleThree_probWassersteinDist_half {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) {x y : Fin 3} (hxy : cycleThreeDigraph.Adj x y) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ (1 / 2 : ℝ)) x α)
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ (1 / 2 : ℝ)) y α) =
      α - (1 / 2) * (1 - α) := by
  rw [cycleThree_probWassersteinDist_eq hw hc (by norm_num) hα hxy,
    cycleThreeCurvatureVal_of_eq rfl]; ring

/-- Exact directed $1$-Wasserstein distance on `cycleThreeDigraph` for `1/2 < β₀ ≤ 1`. -/
theorem cycleThree_probWassersteinDist_upper {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀_gt : 1 / 2 < β₀) (hβ₀_le : β₀ ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) {x y : Fin 3} (hxy : cycleThreeDigraph.Adj x y) :
    probWassersteinDist (directedDistance cycleThreeDigraph (fun _ _ ↦ 1))
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) x α)
        (lazyProbDist cycleThreeDigraph w (fun _ ↦ β₀) y α) =
      α + (1 - α) * (3 * β₀ - 2) := by
  rw [cycleThree_probWassersteinDist_eq hw hc ⟨by linarith, hβ₀_le⟩ hα hxy,
    cycleThreeCurvatureVal_of_gt hβ₀_gt]; ring

/-- Exact directed Lin–Lu–Yau Ricci curvature on `cycleThreeDigraph` for constant positive edge
weights `w`, balancing factor `β₀ ∈ [0, 1]`, and any directed edge `(x, y)`. -/
theorem cycleThree_llyCurvature_eq {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c)
    {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) {x y : Fin 3} (hxy : cycleThreeDigraph.Adj x y) :
    llyCurvature cycleThreeDigraph w (fun _ ↦ β₀)
        (directedDistance cycleThreeDigraph (fun _ _ ↦ 1)) x y =
      cycleThreeCurvatureVal β₀ := by
  let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
  have hwpos : ∀ u v, cycleThreeDigraph.Adj u v → 0 < w u v := fun u v h ↦ (hw u v h).symm ▸ hc
  obtain ⟨hd_met, hP_nn, hP_sum⟩ := cycleThree_balancingProbKernel_props hwpos (fun _ ↦ hβ₀)
  have hne : x ≠ y := fun h ↦ cycleThreeDigraph_isLoopless x (h ▸ hxy)
  have hlim := tendsto_alphaRicciCurvature_div cycleThreeDigraph w (fun _ ↦ β₀) d hne
    (hP_nn _) (hP_sum _) (hP_nn _) (hP_sum _)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two] with α hα hlt1
  dsimp only [d]; rw [cycleThree_alphaRicciCurvature_eq hw hc hβ₀ ⟨hα.1.le, hlt1.le⟩ hxy]
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 hlt1.ne'
  field_simp

/-- Explicit three-case directed Lin–Lu–Yau curvature on `cycleThreeDigraph` across all three
directed edges `(0, 1)`, `(1, 2)`, `(2, 0)`. -/
theorem cycleThree_llyCurvature_cases {w : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (hw : ∀ u v, cycleThreeDigraph.Adj u v → w u v = c) (hc : 0 < c) :
    let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
    (∀ β₀, 0 ≤ β₀ → β₀ < 1 / 2 →
      llyCurvature cycleThreeDigraph w (fun _ ↦ β₀) d 0 1 = 3 * β₀ ∧
      llyCurvature cycleThreeDigraph w (fun _ ↦ β₀) d 1 2 = 3 * β₀ ∧
      llyCurvature cycleThreeDigraph w (fun _ ↦ β₀) d 2 0 = 3 * β₀) ∧
    (llyCurvature cycleThreeDigraph w (fun _ ↦ (1 / 2 : ℝ)) d 0 1 = 3 / 2 ∧
      llyCurvature cycleThreeDigraph w (fun _ ↦ (1 / 2 : ℝ)) d 1 2 = 3 / 2 ∧
      llyCurvature cycleThreeDigraph w (fun _ ↦ (1 / 2 : ℝ)) d 2 0 = 3 / 2) ∧
    (∀ β₀, 1 / 2 < β₀ → β₀ ≤ 1 →
      llyCurvature cycleThreeDigraph w (fun _ ↦ β₀) d 0 1 = 3 * (1 - β₀) ∧
      llyCurvature cycleThreeDigraph w (fun _ ↦ β₀) d 1 2 = 3 * (1 - β₀) ∧
      llyCurvature cycleThreeDigraph w (fun _ ↦ β₀) d 2 0 = 3 * (1 - β₀)) := by
  intro d
  have h01 : cycleThreeDigraph.Adj 0 1 := by decide
  have h12 : cycleThreeDigraph.Adj 1 2 := by decide
  have h20 : cycleThreeDigraph.Adj 2 0 := by decide
  refine ⟨fun β₀ h0 h12lt ↦ ?_, ?_, fun β₀ h12gt h1 ↦ ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      rw [cycleThree_llyCurvature_eq hw hc ⟨h0, by linarith⟩ (by assumption),
        cycleThreeCurvatureVal_of_lt h12lt]
  · refine ⟨?_, ?_, ?_⟩ <;>
      rw [cycleThree_llyCurvature_eq hw hc (by norm_num) (by assumption),
        cycleThreeCurvatureVal_of_eq rfl]
  · refine ⟨?_, ?_, ?_⟩ <;>
      rw [cycleThree_llyCurvature_eq hw hc ⟨by linarith, h1⟩ (by assumption),
        cycleThreeCurvatureVal_of_gt h12gt]

/-- Exact average curvature, vanishing flow field, and stationary continuous & discrete Ricci flows
on `cycleThreeDigraph` for general `σ > 0` (`w₀ = σ / 3`) and constant `β₀ ∈ [0, 1]`. -/
theorem cycleThree_stationary_flows {σ : ℝ} (hσ : 0 < σ) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) :
    let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
    let w₀ : DigraphEdge cycleThreeDigraph → ℝ := fun _ ↦ σ / 3
    (sigmaAvgCurvature cycleThreeDigraph (fun _ ↦ β₀) d σ w₀ = cycleThreeCurvatureVal β₀) ∧
    (sigmaRicciFlowField cycleThreeDigraph (fun _ ↦ β₀) d σ w₀ = 0) ∧
    (IsSigmaRicciFlowSolution cycleThreeDigraph (fun _ ↦ β₀) d σ w₀ (fun _ ↦ w₀) ∧
      ∀ w', IsSigmaRicciFlowSolution cycleThreeDigraph (fun _ ↦ β₀) d σ w₀ w' →
        Set.EqOn w' (fun _ ↦ w₀) (Set.Ici 0)) ∧
    (∀ t : ℕ, sigmaDiscreteFlowIter cycleThreeDigraph σ (fun _ ↦ β₀) d s w₀ t = w₀) := by
  intro d w₀
  have hκ : llyCurvature cycleThreeDigraph (fun _ _ ↦ 1) (fun _ ↦ β₀) d 0 1 =
      cycleThreeCurvatureVal β₀ :=
    cycleThree_llyCurvature_eq (fun _ _ _ ↦ rfl) zero_lt_one hβ₀ (by decide)
  have havg : sigmaAvgCurvature cycleThreeDigraph (fun _ ↦ β₀) d σ w₀ =
      cycleThreeCurvatureVal β₀ := by
    rw [← hκ]; exact cycleDigraph_sigmaAvgCurvature_const (by omega : 2 ≤ 3) hσ hβ₀
  have hfield : sigmaRicciFlowField cycleThreeDigraph (fun _ ↦ β₀) d σ w₀ = 0 :=
    cycleDigraph_sigmaRicciFlowField_const (by omega : 2 ≤ 3) hσ hβ₀
  have hcont := cycleDigraph_isSigmaRicciFlowSolution_const (by omega : 2 ≤ 3) hσ hβ₀
  obtain ⟨_, _, hditer⟩ := cycleDigraph_sigmaDiscreteFlowIter_const (by omega : 2 ≤ 3) hσ hβ₀ s
  exact ⟨havg, hfield, hcont, hditer⟩

/-- Stationary continuous and discrete Ricci flows on `cycleThreeDigraph` for unit initial edge
weights (`σ = 3`, `w₀ ≡ 1`) across all three balancing regimes `0 ≤ β₀ < 1/2`, `β₀ = 1/2`, and
`1/2 < β₀ ≤ 1`. -/
theorem cycleThree_stationary_flows_unit {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
    let w₀ : DigraphEdge cycleThreeDigraph → ℝ := fun _ ↦ 1
    IsSigmaRicciFlowSolution cycleThreeDigraph (fun _ ↦ β₀) d 3 w₀ (fun _ ↦ w₀) ∧
    (∀ w', IsSigmaRicciFlowSolution cycleThreeDigraph (fun _ ↦ β₀) d 3 w₀ w' →
      Set.EqOn w' (fun _ ↦ w₀) (Set.Ici 0)) ∧
    (∀ t : ℕ, sigmaDiscreteFlowIter cycleThreeDigraph 3 (fun _ ↦ β₀) d s w₀ t = w₀) := by
  intro d w₀
  obtain ⟨_, _, ⟨hsol, huniq⟩, hditer⟩ :=
    cycleThree_stationary_flows (by norm_num : (0 : ℝ) < 3) hβ₀ s
  have hw3 : (fun _ : DigraphEdge cycleThreeDigraph ↦ (3 : ℝ) / 3) = w₀ := by
    ext; dsimp [w₀]; norm_num
  rw [hw3] at hsol huniq hditer
  exact ⟨hsol, huniq, hditer⟩

end ThreeCycle

/-! ### 3. Directed $n$-Cycle for $n \ge 4$ (`cycleDigraph n`) -/

section FourPlusCycle

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := fun h ↦ by
  have hval := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval

private lemma fin_two_ne_zero_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (1 + 1 : Fin n) ≠ 0 := fun h ↦ by
  have hval := congrArg Fin.val h
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval

private lemma fin_neg_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (-1 : Fin n).val = n - 1 := by
  have hne : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn
  rw [Fin.val_neg]
  simp [hne, Nat.mod_eq_of_lt (by omega : 1 < n)]

private noncomputable def cycleFourPlusDual (n : ℕ) [NeZero n] (z : Fin n) : ℝ :=
  if z = -1 then -1 else if z = 0 then 0 else if z = 1 then 1 else 2

private lemma cycleFourPlusDual_bounds (n : ℕ) [NeZero n] (z : Fin n) :
    -1 ≤ cycleFourPlusDual n z ∧ cycleFourPlusDual n z ≤ 2 := by
  dsimp only [cycleFourPlusDual]; split_ifs <;> norm_num

private lemma cycleFourPlusDual_vals {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ((-1 : Fin n) ≠ 0 ∧ (-1 : Fin n) ≠ 1 ∧ (1 : Fin n) ≠ 0) ∧
    (cycleFourPlusDual n (-1) = -1 ∧ cycleFourPlusDual n 0 = 0 ∧
      cycleFourPlusDual n 1 = 1 ∧ cycleFourPlusDual n (1 + 1) = 2) := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn10 : (-1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [fin_neg_one_val hn2, Fin.val_zero] at hv; omega
  have hn11 : (-1 : Fin n) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [fin_neg_one_val hn2] at hv; simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv; omega
  have h10 : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn2
  have h2n1 : (1 + 1 : Fin n) ≠ -1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [fin_neg_one_val hn2] at hv; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
    omega
  have h20 : (1 + 1 : Fin n) ≠ 0 := fin_two_ne_zero_of_three_le hn3
  have h21 : (1 + 1 : Fin n) ≠ 1 := fun h ↦
    h10 (add_left_cancel (h.trans (add_zero (1 : Fin n)).symm))
  refine ⟨⟨hn10, hn11, h10⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [cycleFourPlusDual]; exact ite_eq_left rfl
  · dsimp only [cycleFourPlusDual]; rw [ite_eq_right hn10.symm, ite_eq_left rfl]
  · dsimp only [cycleFourPlusDual]
    rw [ite_eq_right hn11.symm, ite_eq_right h10, ite_eq_left rfl]
  · dsimp only [cycleFourPlusDual]; rw [ite_eq_right h2n1, ite_eq_right h20, ite_eq_right h21]

private lemma cycleFourPlusDual_lipschitz {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    DirectedLipschitz (directedDistance (cycleDigraph n) (fun _ _ ↦ 1)) 1
      (cycleFourPlusDual n) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, hf_n1, hf_0, hf_1, hf_2⟩ := cycleFourPlusDual_vals hn
  let d := directedDistance (cycleDigraph n) (fun _ _ ↦ 1)
  intro u v
  change cycleFourPlusDual n v - cycleFourPlusDual n u ≤ 1 * d u v
  rw [one_mul]
  set k := (v - u).val
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk_gt1
  · have huv : v = u := sub_eq_zero.1 (Fin.ext (by change k = 0; omega))
    subst huv
    have hd0 : d v v = 0 := by
      dsimp [d]
      rw [cycleDigraph_directedDistance_eq_sub_val hn2, sub_self, Fin.val_zero, Nat.cast_zero]
    rw [hd0, sub_self]
  · have huv : v = u + 1 := eq_add_of_sub_eq' (Fin.ext (by
      simp [k, hk1, Nat.mod_eq_of_lt (by omega : 1 < n)]))
    have hd1 : d u v = 1 := by
      dsimp [d]; rw [cycleDigraph_directedDistance_eq_sub_val hn2]; change (k : ℝ) = 1
      rw [hk1, Nat.cast_one]
    rw [hd1, huv]
    by_cases hu1 : u = -1
    · subst hu1; rw [neg_add_cancel, hf_0, hf_n1]; norm_num
    · by_cases hu0 : u = 0
      · subst hu0; rw [zero_add, hf_1, hf_0]; norm_num
      · by_cases hu2 : u = 1
        · subst hu2; rw [hf_2, hf_1]; norm_num
        · have hfu : cycleFourPlusDual n u = 2 := by
            dsimp only [cycleFourPlusDual]
            rw [ite_eq_right hu1, ite_eq_right hu0, ite_eq_right hu2]
          linarith [(cycleFourPlusDual_bounds n (u + 1)).2]
  · rcases Nat.lt_trichotomy k 2 with _ | hk2 | _
    · omega
    · have huv : v = u + (1 + 1) := eq_add_of_sub_eq' (Fin.ext (by
        simp [k, hk2, Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)]))
      have hd2 : d u v = 2 := by
        dsimp [d]; rw [cycleDigraph_directedDistance_eq_sub_val hn2]; change (k : ℝ) = 2
        rw [hk2]; norm_num
      rw [hd2, huv]
      by_cases hu1 : u = -1
      · subst hu1
        have hadd : (-1 : Fin n) + (1 + 1) = 1 := by rw [← add_assoc, neg_add_cancel, zero_add]
        rw [hadd, hf_1, hf_n1]; norm_num
      · by_cases hu0 : u = 0
        · subst hu0; rw [zero_add, hf_2, hf_0]; norm_num
        · by_cases hu2 : u = 1
          · subst hu2; rw [hf_1]; linarith [(cycleFourPlusDual_bounds n (1 + (1 + 1))).2]
          · have hfu : cycleFourPlusDual n u = 2 := by
              dsimp only [cycleFourPlusDual]
              rw [ite_eq_right hu1, ite_eq_right hu0, ite_eq_right hu2]
            linarith [(cycleFourPlusDual_bounds n (u + (1 + 1))).2]
    · have hd3 : (3 : ℝ) ≤ d u v := by
        dsimp [d]; rw [cycleDigraph_directedDistance_eq_sub_val hn2]
        exact_mod_cast (by omega : 3 ≤ k)
      linarith [(cycleFourPlusDual_bounds n u).1, (cycleFourPlusDual_bounds n v).2]

/-- Exact lazy probability distribution `μ_i^α` on `cycleDigraph n` for `n ≥ 4` with constant
positive edge weights and constant balancing factor `β₀`. -/
theorem cycleFourPlus_lazyProbDist {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {w : Fin n → Fin n → ℝ} {c : ℝ} (hw : ∀ u v, (cycleDigraph n).Adj u v → w u v = c)
    (hc : c ≠ 0) (β₀ α : ℝ) (i z : Fin n) :
    lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) i α z =
      if z = i then α
      else if z = i + 1 then (1 - α) * β₀
      else if z = i - 1 then (1 - α) * (1 - β₀)
      else 0 := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [cycleDigraph_lazyProbDist_const hn2 hw hc β₀ α i z]
  have h10 : i + 1 ≠ i := fun h ↦
    fin_one_ne_zero hn2 (add_left_cancel (h.trans (add_zero i).symm))
  have h20 : i - 1 ≠ i := fun h ↦
    fin_one_ne_zero hn2
      (add_left_cancel ((eq_add_of_sub_eq h).symm.trans (add_zero i).symm))
  have h21 : i - 1 ≠ i + 1 := fun h ↦ by
    have hsum : i + 0 = i + (1 + 1) := by
      calc i + 0 = (i - 1) + 1 := by rw [add_zero, sub_add_cancel]
        _ = (i + 1) + 1 := by rw [h]
        _ = i + (1 + 1) := add_assoc i 1 1
    exact fin_two_ne_zero_of_three_le hn3 (add_left_cancel hsum).symm
  by_cases hz0 : z = i
  · subst hz0; simp [h10.symm, h20.symm]
  · by_cases hz1 : z = i + 1
    · subst hz1; simp [hz0, h21.symm]
    · by_cases hz2 : z = i - 1
      · subst hz2; simp [hz0, hz1]
      · simp [hz0, hz1, hz2]

/-- Exact directed $1$-Wasserstein distance `W₁(μ_i^α, μ_{i+1}^α) = 1` on `cycleDigraph n` for
`n ≥ 4`, constant positive weights `w`, `β₀ ∈ [0, 1]`, and `α ∈ [0, 1]`. -/
theorem cycleFourPlus_probWassersteinDist {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {w : Fin n → Fin n → ℝ} {c : ℝ} (hw : ∀ u v, (cycleDigraph n).Adj u v → w u v = c)
    (hc : 0 < c) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    probWassersteinDist (directedDistance (cycleDigraph n) (fun _ _ ↦ 1))
        (lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) i α)
        (lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) (i + 1) α) = 1 := by
  have hn2 : 2 ≤ n := by omega
  let d := directedDistance (cycleDigraph n) (fun _ _ ↦ 1)
  obtain ⟨hd_met, _, hP_nn, hP_sum⟩ := cycleDigraph_balancingProbKernel_props hn2 hw hc hβ₀
  suffices h01 : probWassersteinDist d
      (lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) 0 α)
      (lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) 1 α) = 1 by
    have hk : ∀ k : ℕ,
        probWassersteinDist d
            (lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) (finAddNat n 0 k) α)
            (lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) (finAddNat n 1 k) α) = 1 := fun k ↦ by
      induction k with
      | zero => simpa only [finAddNat_zero] using h01
      | succ k ih =>
        rw [finAddNat_succ, finAddNat_succ,
          cycleDigraph_probWassersteinDist_shift hn2 hw hc hβ₀ hα, ih]
    have hi0 : finAddNat n 0 i.val = i := by ext; simp [Nat.mod_eq_of_lt i.isLt]
    have hi1 : finAddNat n 1 i.val = i + 1 := by ext; simp [Fin.val_add, add_comm]
    simpa only [hi0, hi1] using hk i.val
  let μ := lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) 0 α
  let ν := lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) 1 α
  have hμ_prob := isProbDist_lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) (hP_nn 0) (hP_sum 0) hα
  have hν_prob := isProbDist_lazyProbDist (cycleDigraph n) w (fun _ ↦ β₀) (hP_nn 1) (hP_sum 1) hα
  refine le_antisymm ?_ ?_
  · let π : Fin n → Fin n → ℝ := fun u v ↦ if v = u + 1 then μ u else 0
    have hπ : IsDiscreteCoupling μ ν π := by
      refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
      · dsimp only [π]; split_ifs
        · exact hμ_prob.1 u
        · exact le_rfl
      · simp [π]
      · have heq : (fun u : Fin n ↦ if v = u + 1 then μ u else 0) =
            fun u : Fin n ↦ if u = v - 1 then μ u else 0 := by
          ext u; congr 1
          exact propext ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
        rw [heq, Finset.sum_ite_eq' Finset.univ (v - 1) μ, ite_eq_left (Finset.mem_univ _)]
        have hsh := (cycleDigraph_lazyProbDist_shift hn2 hw hc.ne' β₀ α 0 (v - 1)).symm
        simpa only [μ, ν, zero_add, sub_add_cancel] using hsh
    have hcost : ∑ u : Fin n, ∑ v : Fin n, π u v * d u v = 1 := by
      have hrow : ∀ u : Fin n, ∑ v : Fin n, π u v * d u v = μ u := fun u ↦ by
        have hite : (fun v : Fin n ↦ π u v * d u v) =
            fun v : Fin n ↦ if v = u + 1 then μ u * d u (u + 1) else 0 := by
          ext v; dsimp only [π]; split_ifs with hv
          · rw [hv]
          · rw [zero_mul]
        rw [hite, Finset.sum_ite_eq' Finset.univ (u + 1) _, ite_eq_left (Finset.mem_univ _)]
        have hd1 : d u (u + 1) = 1 := by
          dsimp [d]; rw [cycleDigraph_directedDistance_eq_sub_val hn2, add_sub_cancel_left]
          simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [hd1, mul_one]
      simp_rw [hrow]; exact hμ_prob.2
    exact (probWassersteinDist_le_of_isDiscreteCoupling d (IsDirectedMetric.nonneg d) hπ).trans_eq
      hcost
  · obtain ⟨_, hf_n1, hf_0, hf_1, hf_2⟩ := cycleFourPlusDual_vals hn
    have hval : ∑ z : Fin n, cycleFourPlusDual n z * (ν z - μ z) = 1 := by
      have hν_eq : ∀ z : Fin n, ν z = μ (z - 1) := fun z ↦ by
        have hsh := cycleDigraph_lazyProbDist_shift hn2 hw hc.ne' β₀ α 0 (z - 1)
        simpa only [μ, ν, zero_add, sub_add_cancel] using hsh
      simp_rw [hν_eq, mul_sub, Finset.sum_sub_distrib]
      have hshift_sum : ∑ z : Fin n, cycleFourPlusDual n z * μ (z - 1) =
          ∑ u : Fin n, cycleFourPlusDual n (u + 1) * μ u := by
        simpa only [Equiv.subRight_apply, sub_add_cancel] using
          Equiv.sum_comp (Equiv.subRight (1 : Fin n))
            (fun u ↦ cycleFourPlusDual n (u + 1) * μ u)
      rw [hshift_sum, ← Finset.sum_sub_distrib]
      have hpt : ∀ u : Fin n,
          cycleFourPlusDual n (u + 1) * μ u - cycleFourPlusDual n u * μ u = μ u := fun u ↦ by
        by_cases hu1 : u = -1
        · subst hu1; rw [neg_add_cancel, hf_0, hf_n1]; ring
        · by_cases hu0 : u = 0
          · subst hu0; rw [zero_add, hf_1, hf_0]; ring
          · by_cases hu2 : u = 1
            · subst hu2; rw [hf_2, hf_1]; ring
            · have hμ0 : μ u = 0 := by
                dsimp only [μ]; rw [cycleFourPlus_lazyProbDist hn hw hc.ne' β₀ α 0 u]
                rw [ite_eq_right hu0, ite_eq_right (by simpa only [zero_add] using hu2),
                  ite_eq_right (by simpa only [zero_sub] using hu1)]
              rw [hμ0, mul_zero, mul_zero, sub_zero]
      rw [Finset.sum_congr rfl fun u _ ↦ hpt u]; exact hμ_prob.2
    exact hval ▸ le_probWassersteinDist_of_directedLipschitz d hμ_prob hν_prob
      (cycleFourPlusDual_lipschitz hn)

/-- Exact directed `α`-Ricci curvature `κ_α(i, i + 1) = 0` on `cycleDigraph n` for `n ≥ 4`,
constant positive weights `w`, `β₀ ∈ [0, 1]`, and `α ∈ [0, 1]`. -/
theorem cycleFourPlus_alphaRicciCurvature {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {w : Fin n → Fin n → ℝ} {c : ℝ} (hw : ∀ u v, (cycleDigraph n).Adj u v → w u v = c)
    (hc : 0 < c) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    alphaRicciCurvature (cycleDigraph n) w (fun _ ↦ β₀)
        (directedDistance (cycleDigraph n) (fun _ _ ↦ 1)) i (i + 1) α = 0 := by
  have hn2 : 2 ≤ n := by omega
  let d := directedDistance (cycleDigraph n) (fun _ _ ↦ 1)
  obtain ⟨_, _, hP_nn, hP_sum⟩ := cycleDigraph_balancingProbKernel_props hn2 hw hc hβ₀
  change alphaRicciCurvature (cycleDigraph n) w (fun _ ↦ β₀) d i (i + 1) α = 0
  rw [alphaRicciCurvature_eq_prob (cycleDigraph n) w (fun _ ↦ β₀) d i (i + 1)
      (hP_nn _) (hP_sum _) (hP_nn _) (hP_sum _) hα]
  dsimp only [d]; rw [cycleFourPlus_probWassersteinDist hn hw hc hβ₀ hα i]
  have hd1 : directedDistance (cycleDigraph n) (fun _ _ ↦ 1) i (i + 1) = 1 := by
    rw [cycleDigraph_directedDistance_eq_sub_val hn2, add_sub_cancel_left]
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [hd1, div_one, sub_self]

/-- Exact directed Lin–Lu–Yau Ricci curvature `κ(i, i + 1) = 0` on `cycleDigraph n` for `n ≥ 4`,
constant positive weights `w`, and `β₀ ∈ [0, 1]`. -/
theorem cycleFourPlus_llyCurvature {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {w : Fin n → Fin n → ℝ} {c : ℝ} (hw : ∀ u v, (cycleDigraph n).Adj u v → w u v = c)
    (hc : 0 < c) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    llyCurvature (cycleDigraph n) w (fun _ ↦ β₀)
        (directedDistance (cycleDigraph n) (fun _ _ ↦ 1)) i (i + 1) = 0 := by
  have hn2 : 2 ≤ n := by omega
  let d := directedDistance (cycleDigraph n) (fun _ _ ↦ 1)
  obtain ⟨hd_met, _, hP_nn, hP_sum⟩ := cycleDigraph_balancingProbKernel_props hn2 hw hc hβ₀
  have hne : i ≠ i + 1 := fun h ↦
    fin_one_ne_zero hn2 (add_left_cancel (h.symm.trans (add_zero i).symm))
  have hlim := tendsto_alphaRicciCurvature_div (cycleDigraph n) w (fun _ ↦ β₀) d hne
    (hP_nn _) (hP_sum _) (hP_nn _) (hP_sum _)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two] with α hα hlt1
  dsimp only [d]
  rw [cycleFourPlus_alphaRicciCurvature hn hw hc hβ₀ ⟨by linarith [hα.1], hlt1.le⟩ i, zero_div]

/-- Exact zero average curvature, vanishing flow field, and stationary continuous & discrete Ricci
flows on `cycleDigraph n` for `n ≥ 4`, `σ > 0` (`w₀ = σ / n`), and constant `β₀ ∈ [0, 1]`. -/
theorem cycleFourPlus_stationary_flows {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {σ : ℝ} (hσ : 0 < σ) {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    let d := directedDistance (cycleDigraph n) (fun _ _ ↦ 1)
    let w₀ : DigraphEdge (cycleDigraph n) → ℝ := fun _ ↦ σ / n
    (sigmaAvgCurvature (cycleDigraph n) (fun _ ↦ β₀) d σ w₀ = 0) ∧
    (sigmaRicciFlowField (cycleDigraph n) (fun _ ↦ β₀) d σ w₀ = 0) ∧
    (IsSigmaRicciFlowSolution (cycleDigraph n) (fun _ ↦ β₀) d σ w₀ (fun _ ↦ w₀) ∧
      ∀ w', IsSigmaRicciFlowSolution (cycleDigraph n) (fun _ ↦ β₀) d σ w₀ w' →
        Set.EqOn w' (fun _ ↦ w₀) (Set.Ici 0)) ∧
    (∀ t : ℕ, sigmaDiscreteFlowIter (cycleDigraph n) σ (fun _ ↦ β₀) d s w₀ t = w₀) := by
  intro d w₀
  have hn2 : 2 ≤ n := by omega
  have hκ : llyCurvature (cycleDigraph n) (fun _ _ ↦ 1) (fun _ ↦ β₀) d 0 1 = 0 := by
    simpa only [zero_add] using cycleFourPlus_llyCurvature hn (fun _ _ _ ↦ rfl) zero_lt_one hβ₀ 0
  have havg : sigmaAvgCurvature (cycleDigraph n) (fun _ ↦ β₀) d σ w₀ = 0 := by
    rw [← hκ]; exact cycleDigraph_sigmaAvgCurvature_const hn2 hσ hβ₀
  have hfield : sigmaRicciFlowField (cycleDigraph n) (fun _ ↦ β₀) d σ w₀ = 0 :=
    cycleDigraph_sigmaRicciFlowField_const hn2 hσ hβ₀
  have hcont := cycleDigraph_isSigmaRicciFlowSolution_const hn2 hσ hβ₀
  obtain ⟨_, _, hditer⟩ := cycleDigraph_sigmaDiscreteFlowIter_const hn2 hσ hβ₀ s
  exact ⟨havg, hfield, hcont, hditer⟩

end FourPlusCycle

end Papers.arxiv_2509_19989
