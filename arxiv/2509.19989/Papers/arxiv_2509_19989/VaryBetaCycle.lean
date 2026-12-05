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

public import Papers.arxiv_2509_19989.CycleExamples

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Non-Uniform Balancing Ricci Flow on the Directed $3$-Cycle

This module formalizes the exact global continuous Ricci flow trajectory on the directed $3$-cycle
`cycleThreeDigraph` under the non-uniform node-wise balancing factor
$\beta = (0.2, 0.4, 0.7) = (1/5, 2/5, 7/10)$ (`\label{fig:3cycle_varybeta}` in Section 6 of Bai,
Li, Liu, and Lai, *Ricci Flow on Weighted Digraphs with Balancing Factor*, `arXiv:2509.19989v1`):

1. **Weight-independent Wasserstein distances and edge curvatures**: for arbitrary positive edge
   weights, $W_1(\mu_0^\alpha, \mu_1^\alpha) = 1 - \frac{4}{5}(1-\alpha)$,
   $W_1(\mu_1^\alpha, \mu_2^\alpha) = 1 - \frac{6}{5}(1-\alpha)$, and
   $W_1(\mu_2^\alpha, \mu_0^\alpha) = 1 - \frac{8}{5}(1-\alpha)$ on $\alpha \in [1/2, 1]$, yielding
   constant directed Lin–Lu–Yau edge curvatures $(\kappa_{e_1}, \kappa_{e_2}, \kappa_{e_3}) =
   (4/5, 6/5, 8/5)$ (`cycleThree_varyBeta_edgeCurvature`).
2. **Closed-form global Ricci flow evolution (`varyBetaFlow`, `cycleThree_varyBeta_flow`)**:
   starting from uniform initial weights $w_0 \equiv 1$ ($\sigma = 3$), proves that `varyBetaFlow`
   is the unique global $\sigma$-normalized continuous Ricci flow solution on $[0, +\infty)$, with
   initial average curvature $6/5$, initial vector field $(2/5, 0, -2/5)$, strict monotonicity
   $w_{e_1}(t) \uparrow$, $w_{e_2}(t) \downarrow$, $w_{e_3}(t) \downarrow$ on $[0, +\infty)$, and
   strict ordering $w_{e_3}(t) < w_{e_2}(t) < 1 < w_{e_1}(t)$ for all $t > 0$.

## Main declarations

- `Papers.arxiv_2509_19989.varyBeta`, `Papers.arxiv_2509_19989.varyBeta_mem_Icc`
- `Papers.arxiv_2509_19989.c3Edge1`, `Papers.arxiv_2509_19989.c3Edge2`,
  `Papers.arxiv_2509_19989.c3Edge3`, `Papers.arxiv_2509_19989.eq_c3Edge`,
  `Papers.arxiv_2509_19989.sum_digraphEdge_cycleThree`
- `Papers.arxiv_2509_19989.cycleThree_varyBeta_wasserstein`,
  `Papers.arxiv_2509_19989.cycleThree_varyBeta_edgeCurvature`,
  `Papers.arxiv_2509_19989.varyBetaFlow`,
  `Papers.arxiv_2509_19989.cycleThree_varyBeta_flow`

## Source correspondence

- `main.tex` (`arXiv:2509.19989v1`, Section 6, Example 6.1).

## Formalization Notes

None.
-/

public section

open Digraph Filter Finset Function ProbabilityTheory Relation Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2509_19989

section VaryBetaThreeCycle

/-- Node-wise balancing factor `β = (1/5, 2/5, 7/10)` (`(0.2, 0.4, 0.7)`) on
`cycleThreeDigraph`. -/
noncomputable def varyBeta (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 5 else if i = 1 then 2 / 5 else 7 / 10

/-- Definitional unfolding of `varyBeta`. -/
theorem varyBeta_def (i : Fin 3) :
    varyBeta i = if i = 0 then 1 / 5 else if i = 1 then 2 / 5 else 7 / 10 := by rfl

/-- Evaluation of `varyBeta` at vertex `0`. -/
@[simp] theorem varyBeta_zero : varyBeta 0 = 1 / 5 := by rfl

/-- Evaluation of `varyBeta` at vertex `1`. -/
@[simp] theorem varyBeta_one : varyBeta 1 = 2 / 5 := by rfl

/-- Evaluation of `varyBeta` at vertex `2`. -/
@[simp] theorem varyBeta_two : varyBeta 2 = 7 / 10 := by rfl

/-- `varyBeta` takes values in `[0, 1]` at every vertex. -/
theorem varyBeta_mem_Icc (i : Fin 3) : varyBeta i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp [varyBeta_def] <;> norm_num

/-- First directed edge `(0, 1)` of `cycleThreeDigraph`. -/
@[expose] def c3Edge1 : DigraphEdge cycleThreeDigraph := ⟨(0, 1), rfl⟩

/-- Second directed edge `(1, 2)` of `cycleThreeDigraph`. -/
@[expose] def c3Edge2 : DigraphEdge cycleThreeDigraph := ⟨(1, 2), rfl⟩

/-- Third directed edge `(2, 0)` of `cycleThreeDigraph`. -/
@[expose] def c3Edge3 : DigraphEdge cycleThreeDigraph := ⟨(2, 0), rfl⟩

/-- Source vertex of `c3Edge1`. -/
@[simp] theorem c3Edge1_fst : c3Edge1.1.1 = 0 := by rfl

/-- Target vertex of `c3Edge1`. -/
@[simp] theorem c3Edge1_snd : c3Edge1.1.2 = 1 := by rfl

/-- Source vertex of `c3Edge2`. -/
@[simp] theorem c3Edge2_fst : c3Edge2.1.1 = 1 := by rfl

/-- Target vertex of `c3Edge2`. -/
@[simp] theorem c3Edge2_snd : c3Edge2.1.2 = 2 := by rfl

/-- Source vertex of `c3Edge3`. -/
@[simp] theorem c3Edge3_fst : c3Edge3.1.1 = 2 := by rfl

/-- Target vertex of `c3Edge3`. -/
@[simp] theorem c3Edge3_snd : c3Edge3.1.2 = 0 := by rfl

/-- Every directed edge of `cycleThreeDigraph` is `c3Edge1`, `c3Edge2`, or `c3Edge3`. -/
theorem eq_c3Edge (e : DigraphEdge cycleThreeDigraph) :
    e = c3Edge1 ∨ e = c3Edge2 ∨ e = c3Edge3 := by
  rcases e with ⟨⟨i, j⟩, h⟩
  have hj : j = i + 1 := (cycleDigraph_adj 3 i j).1 h
  subst hj
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Sum over all three directed edges of `cycleThreeDigraph`. -/
theorem sum_digraphEdge_cycleThree (g : DigraphEdge cycleThreeDigraph → ℝ) :
    ∑ e : DigraphEdge cycleThreeDigraph, g e = g c3Edge1 + g c3Edge2 + g c3Edge3 := by
  have huniv :
      (Finset.univ : Finset (DigraphEdge cycleThreeDigraph)) = {c3Edge1, c3Edge2, c3Edge3} := by
    ext e; simp [eq_c3Edge e]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Exact weight-independent $1$-Wasserstein distances along all three edges of `cycleThreeDigraph`
under `varyBeta = (1/5, 2/5, 7/10)` for any positive edge weights `W` and `α ∈ [1/2, 1]`. -/
theorem cycleThree_varyBeta_wasserstein {W : Fin 3 → Fin 3 → ℝ}
    (hW : ∀ u v, cycleThreeDigraph.Adj u v → 0 < W u v)
    {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
    let μ := lazyProbDist cycleThreeDigraph W varyBeta
    probWassersteinDist d (μ 0 α) (μ 1 α) = 1 - 4 / 5 * (1 - α) ∧
    probWassersteinDist d (μ 1 α) (μ 2 α) = 1 - 6 / 5 * (1 - α) ∧
    probWassersteinDist d (μ 2 α) (μ 0 α) = 1 - 8 / 5 * (1 - α) := by
  intro d μ
  obtain ⟨_, hP_nn, hP_sum⟩ := cycleThree_balancingProbKernel_props hW varyBeta_mem_Icc
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have hprob : ∀ x, IsProbDist (μ x α) :=
    fun x ↦ isProbDist_lazyProbDist cycleThreeDigraph W varyBeta (hP_nn x) (hP_sum x) hα01
  have hW_ne : ∀ u v, cycleThreeDigraph.Adj u v → W u v ≠ 0 := fun u v h ↦ (hW u v h).ne'
  have hμ_eval : ∀ x z, μ x α z =
      if z = x then α else if z = x + 1 then (1 - α) * varyBeta x
      else (1 - α) * (1 - varyBeta x) :=
    cycleThree_lazyProbDist_general hW_ne varyBeta α
  have hμ0 : μ 0 α 0 = α ∧ μ 0 α 1 = 1 / 5 * (1 - α) ∧ μ 0 α 2 = 4 / 5 * (1 - α) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hμ_eval] <;> simp <;> ring
  have hμ1 : μ 1 α 0 = 3 / 5 * (1 - α) ∧ μ 1 α 1 = α ∧ μ 1 α 2 = 2 / 5 * (1 - α) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hμ_eval] <;> simp <;> ring
  have hμ2 : μ 2 α 0 = 7 / 10 * (1 - α) ∧ μ 2 α 1 = 3 / 10 * (1 - α) ∧ μ 2 α 2 = α := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hμ_eval] <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · exact c3_wasserstein_of_witness (hprob 0) (hprob 1) hμ0 hμ1
      (3 / 5 * (1 - α)) (α - 3 / 5 * (1 - α)) 0 0 (1 / 5 * (1 - α)) 0 0
      (2 / 5 * (1 - α)) (2 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 1 (-1) (by norm_num) (by ring)
  · exact c3_wasserstein_of_witness (hprob 1) (hprob 2) hμ1 hμ2
      (3 / 5 * (1 - α)) 0 0 (1 / 10 * (1 - α)) (3 / 10 * (1 - α)) (α - 2 / 5 * (1 - α)) 0 0
      (2 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 2 0 1 (by norm_num) (by ring)
  · exact c3_wasserstein_of_witness (hprob 2) (hprob 0) hμ2 hμ0
      (7 / 10 * (1 - α)) 0 0 (1 / 10 * (1 - α)) (1 / 5 * (1 - α)) 0 (α - 4 / 5 * (1 - α)) 0
      (4 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 2 0 1 (by norm_num) (by ring)

/-- Weight-independent edge curvatures `(4/5, 6/5, 8/5)` on `cycleThreeDigraph` under
`varyBeta = (1/5, 2/5, 7/10)` for arbitrary positive edge weights `w`. -/
theorem cycleThree_varyBeta_edgeCurvature {w : DigraphEdge cycleThreeDigraph → ℝ}
    (hw : ∀ e, 0 < w e) :
    let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
    edgeCurvature cycleThreeDigraph varyBeta d w c3Edge1 = 4 / 5 ∧
    edgeCurvature cycleThreeDigraph varyBeta d w c3Edge2 = 6 / 5 ∧
    edgeCurvature cycleThreeDigraph varyBeta d w c3Edge3 = 8 / 5 := by
  intro d
  let W := edgeWeightMatrix cycleThreeDigraph w
  have hW : ∀ u v, cycleThreeDigraph.Adj u v → 0 < W u v := fun u v huv ↦ by
    dsimp [W]; rw [edgeWeightMatrix_adj _ _ huv]; exact hw ⟨(u, v), huv⟩
  obtain ⟨hd_met, hP_nn, hP_sum⟩ := cycleThree_balancingProbKernel_props hW varyBeta_mem_Icc
  have hcurv_of : ∀ (e : DigraphEdge cycleThreeDigraph) (κ₀ : ℝ),
      (∀ α ∈ Set.Icc (1 / 2 : ℝ) 1,
        probWassersteinDist d (lazyProbDist cycleThreeDigraph W varyBeta e.1.1 α)
          (lazyProbDist cycleThreeDigraph W varyBeta e.1.2 α) = 1 - κ₀ * (1 - α)) →
      edgeCurvature cycleThreeDigraph varyBeta d w e = κ₀ := fun e κ₀ hW_eq ↦ by
    have hne : e.1.1 ≠ e.1.2 := DigraphEdge.ne_of_isLoopless cycleThreeDigraph_isLoopless e
    have hd1 : d e.1.1 e.1.2 = 1 := by
      rcases eq_c3Edge e with rfl | rfl | rfl <;>
        simp [d, cycleThree_directedDistance]
    have hlim := tendsto_alphaRicciCurvature_div cycleThreeDigraph W varyBeta d hne
      (hP_nn e.1.1) (hP_sum e.1.1) (hP_nn e.1.2) (hP_sum e.1.2)
    rw [edgeCurvature_def]
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two] with α hα hlt1
    rw [alphaRicciCurvature_eq_prob cycleThreeDigraph W varyBeta d e.1.1 e.1.2
      (hP_nn e.1.1) (hP_sum e.1.1) (hP_nn e.1.2) (hP_sum e.1.2) ⟨by linarith [hα.1], hlt1.le⟩,
      hW_eq α ⟨hα.1.le, hlt1.le⟩, hd1]
    have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 hlt1.ne'
    field_simp; ring
  exact ⟨hcurv_of c3Edge1 (4 / 5) fun α hα ↦ (cycleThree_varyBeta_wasserstein hW hα).1,
    hcurv_of c3Edge2 (6 / 5) fun α hα ↦ (cycleThree_varyBeta_wasserstein hW hα).2.1,
    hcurv_of c3Edge3 (8 / 5) fun α hα ↦ (cycleThree_varyBeta_wasserstein hW hα).2.2⟩

/-- Explicit non-uniform $3$-cycle evolution trajectory for `varyBeta = (1/5, 2/5, 7/10)` and
`w₀ ≡ 1` (`σ = 3`). -/
noncomputable def varyBetaFlow (t : ℝ) (e : DigraphEdge cycleThreeDigraph) : ℝ :=
  let Z := Real.exp (-(4 / 5) * t) + Real.exp (-(6 / 5) * t) + Real.exp (-(8 / 5) * t)
  3 * (if e = c3Edge1 then Real.exp (-(4 / 5) * t)
       else if e = c3Edge2 then Real.exp (-(6 / 5) * t)
       else Real.exp (-(8 / 5) * t)) / Z

/-- Definitional unfolding of `varyBetaFlow`. -/
theorem varyBetaFlow_def (t : ℝ) (e : DigraphEdge cycleThreeDigraph) :
    varyBetaFlow t e =
      3 * (if e = c3Edge1 then Real.exp (-(4 / 5) * t)
           else if e = c3Edge2 then Real.exp (-(6 / 5) * t)
           else Real.exp (-(8 / 5) * t)) /
        (Real.exp (-(4 / 5) * t) + Real.exp (-(6 / 5) * t) + Real.exp (-(8 / 5) * t)) := by rfl

/-- **Exact global Ricci flow evolution on `cycleThreeDigraph` under `varyBeta`**:
for `varyBeta = (1/5, 2/5, 7/10)` and uniform initial weights `w₀ ≡ 1` (`σ = 3`) on
`cycleThreeDigraph`, `varyBetaFlow` is the unique global `σ`-normalized continuous Ricci flow
solution on `[0, +∞)`, with constant curvatures `(4/5, 6/5, 8/5)`, initial vector field
`(2/5, 0, -2/5)`, strict monotonicity `w_{e₁}(t) ↑`, `w_{e₂}(t) ↓`, `w_{e₃}(t) ↓` on `[0, +∞)`,
and strict ordering `w_{e₃}(t) < w_{e₂}(t) < 1 < w_{e₁}(t)` for all `t > 0`. -/
theorem cycleThree_varyBeta_flow :
    let d := directedDistance cycleThreeDigraph (fun _ _ ↦ 1)
    let w₀ : DigraphEdge cycleThreeDigraph → ℝ := fun _ ↦ 1
    (sigmaAvgCurvature cycleThreeDigraph varyBeta d 3 w₀ = 6 / 5 ∧
      sigmaRicciFlowField cycleThreeDigraph varyBeta d 3 w₀ c3Edge1 = 2 / 5 ∧
      sigmaRicciFlowField cycleThreeDigraph varyBeta d 3 w₀ c3Edge2 = 0 ∧
      sigmaRicciFlowField cycleThreeDigraph varyBeta d 3 w₀ c3Edge3 = -(2 / 5)) ∧
    IsSigmaRicciFlowSolution cycleThreeDigraph varyBeta d 3 w₀ varyBetaFlow ∧
    (∀ w', IsSigmaRicciFlowSolution cycleThreeDigraph varyBeta d 3 w₀ w' →
      Set.EqOn w' varyBetaFlow (Set.Ici 0)) ∧
    StrictMonoOn (fun t ↦ varyBetaFlow t c3Edge1) (Set.Ici 0) ∧
    StrictAntiOn (fun t ↦ varyBetaFlow t c3Edge2) (Set.Ici 0) ∧
    StrictAntiOn (fun t ↦ varyBetaFlow t c3Edge3) (Set.Ici 0) ∧
    (∀ t : ℝ, 0 < t →
      varyBetaFlow t c3Edge3 < varyBetaFlow t c3Edge2 ∧
      varyBetaFlow t c3Edge2 < 1 ∧ 1 < varyBetaFlow t c3Edge1) := by
  intro d w₀
  have hconn := cycleThreeDigraph_isStronglyConnected
  have hloop := cycleThreeDigraph_isLoopless
  have hd_met : IsDirectedMetric d :=
    isDirectedMetric_directedDistance cycleThreeDigraph hconn (fun _ _ ↦ 1)
      (fun _ _ _ ↦ zero_lt_one)
  rcases cycleThree_varyBeta_edgeCurvature (w := w₀) (fun _ ↦ zero_lt_one) with ⟨hk1, hk2, hk3⟩
  change edgeCurvature cycleThreeDigraph varyBeta d w₀ c3Edge1 = 4 / 5 at hk1
  change edgeCurvature cycleThreeDigraph varyBeta d w₀ c3Edge2 = 6 / 5 at hk2
  change edgeCurvature cycleThreeDigraph varyBeta d w₀ c3Edge3 = 8 / 5 at hk3
  have havg0 : sigmaAvgCurvature cycleThreeDigraph varyBeta d 3 w₀ = 6 / 5 := by
    rw [sigmaAvgCurvature_def, avgCurvature_def, sum_digraphEdge_cycleThree, hk1, hk2, hk3]
    simp only [w₀]; norm_num
  have hinit_stats :
      sigmaAvgCurvature cycleThreeDigraph varyBeta d 3 w₀ = 6 / 5 ∧
      sigmaRicciFlowField cycleThreeDigraph varyBeta d 3 w₀ c3Edge1 = 2 / 5 ∧
      sigmaRicciFlowField cycleThreeDigraph varyBeta d 3 w₀ c3Edge2 = 0 ∧
      sigmaRicciFlowField cycleThreeDigraph varyBeta d 3 w₀ c3Edge3 = -(2 / 5) := by
    refine ⟨havg0, ?_, ?_, ?_⟩
    · rw [sigmaRicciFlowField_eq_mul_sigmaAvgCurvature, havg0, hk1]; simp only [w₀]; norm_num
    · rw [sigmaRicciFlowField_eq_mul_sigmaAvgCurvature, havg0, hk2]; simp only [w₀]; norm_num
    · rw [sigmaRicciFlowField_eq_mul_sigmaAvgCurvature, havg0, hk3]; simp only [w₀]; norm_num
  let κ : DigraphEdge cycleThreeDigraph → ℝ := fun e ↦
    if e = c3Edge1 then 4 / 5 else if e = c3Edge2 then 6 / 5 else 8 / 5
  let wTilde : ℝ → DigraphEdge cycleThreeDigraph → ℝ := fun t e ↦ Real.exp (-κ e * t)
  have hwTilde_pos : ∀ t : ℝ, ∀ e, 0 < wTilde t e := fun t e ↦ Real.exp_pos _
  have hwTilde_curv : ∀ t : ℝ, ∀ e, edgeCurvature cycleThreeDigraph varyBeta d (wTilde t) e = κ e :=
    fun t e ↦ by
      rcases cycleThree_varyBeta_edgeCurvature (hwTilde_pos t) with ⟨hc1, hc2, hc3⟩
      rcases eq_c3Edge e with rfl | rfl | rfl
      · simpa [κ] using hc1
      · simpa [κ, show c3Edge2 ≠ c3Edge1 from by decide] using hc2
      · simpa [κ, show c3Edge3 ≠ c3Edge1 from by decide,
          show c3Edge3 ≠ c3Edge2 from by decide] using hc3
  have hwTilde_sol : IsUnnormRicciFlowSolution cycleThreeDigraph varyBeta d w₀ wTilde := by
    refine ⟨fun t _ e ↦ hwTilde_pos t e, ?_, fun t _ ↦ hasDerivWithinAt_pi.2 fun e ↦ ?_⟩
    · ext e; simp [wTilde, w₀]
    · have hd : HasDerivAt (fun τ ↦ Real.exp (-κ e * τ)) (Real.exp (-κ e * t) * (-κ e)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-κ e)).exp
      rw [unnormRicciFlowField_def, hwTilde_curv t e]
      simpa [wTilde, mul_comm] using hd.hasDerivWithinAt
  obtain ⟨hsol_raw, _, _⟩ := sigmaRicciFlow_of_unnormRicciFlow cycleThreeDigraph hconn varyBeta d
    (by norm_num : (0 : ℝ) < 3) hwTilde_sol
  have hvol0 : graphVolume cycleThreeDigraph w₀ = 3 := by
    rw [graphVolume_def, sum_digraphEdge_cycleThree]; simp [w₀]; norm_num
  have hsmul0 : ((3 / graphVolume cycleThreeDigraph w₀) • w₀) = w₀ := by
    rw [hvol0, div_self (by norm_num), one_smul]
  have hflow_eq : (fun t e ↦ (3 / graphVolume cycleThreeDigraph (wTilde t)) * wTilde t e) =
      varyBetaFlow := by
    ext t e
    rw [varyBetaFlow_def, graphVolume_def, sum_digraphEdge_cycleThree]
    rcases eq_c3Edge e with rfl | rfl | rfl <;>
      (simp [wTilde, κ, show c3Edge2 ≠ c3Edge1 from by decide,
        show c3Edge3 ≠ c3Edge1 from by decide, show c3Edge3 ≠ c3Edge2 from by decide]; ring)
  rw [hsmul0, hflow_eq] at hsol_raw
  have huniq : ∀ w', IsSigmaRicciFlowSolution cycleThreeDigraph varyBeta d 3 w₀ w' →
      Set.EqOn w' varyBetaFlow (Set.Ici 0) := fun w' hw' t ht ↦ by
    obtain ⟨_, _, hw_uniq⟩ := existsUnique_sigmaRicciFlowSolution cycleThreeDigraph hconn hloop
      varyBeta varyBeta_mem_Icc d (by norm_num : (0 : ℝ) < 3) w₀ (fun _ ↦ zero_lt_one)
      (by rw [← graphVolume_def, hvol0])
    exact (hw_uniq w' hw' ht).symm.trans (hw_uniq varyBetaFlow hsol_raw ht)
  have h1_form : ∀ t : ℝ, varyBetaFlow t c3Edge1 =
      3 / (1 + Real.exp (-(2 / 5) * t) + Real.exp (-(4 / 5) * t)) := fun t ↦ by
    have hZ : Real.exp (-(4 / 5) * t) + Real.exp (-(6 / 5) * t) + Real.exp (-(8 / 5) * t) =
        Real.exp (-(4 / 5) * t) * (1 + Real.exp (-(2 / 5) * t) + Real.exp (-(4 / 5) * t)) := by
      rw [mul_add, mul_add, mul_one, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> [congr 1; skip] <;> ring_nf
    rw [varyBetaFlow_def, ite_eq_left rfl, hZ, mul_comm 3,
      mul_div_mul_left 3 _ (Real.exp_pos _).ne']
  have h2_form : ∀ t : ℝ, varyBetaFlow t c3Edge2 =
      3 / (Real.exp ((2 / 5) * t) + 1 + Real.exp (-(2 / 5) * t)) := fun t ↦ by
    have hZ : Real.exp (-(4 / 5) * t) + Real.exp (-(6 / 5) * t) + Real.exp (-(8 / 5) * t) =
        Real.exp (-(6 / 5) * t) * (Real.exp ((2 / 5) * t) + 1 + Real.exp (-(2 / 5) * t)) := by
      rw [mul_add, mul_add, mul_one, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> [congr 1; skip] <;> ring_nf
    rw [varyBetaFlow_def, ite_eq_right (by decide), ite_eq_left rfl, hZ, mul_comm 3,
      mul_div_mul_left 3 _ (Real.exp_pos _).ne']
  have h3_form : ∀ t : ℝ, varyBetaFlow t c3Edge3 =
      3 / (Real.exp ((4 / 5) * t) + Real.exp ((2 / 5) * t) + 1) := fun t ↦ by
    have hZ : Real.exp (-(4 / 5) * t) + Real.exp (-(6 / 5) * t) + Real.exp (-(8 / 5) * t) =
        Real.exp (-(8 / 5) * t) * (Real.exp ((4 / 5) * t) + Real.exp ((2 / 5) * t) + 1) := by
      rw [mul_add, mul_add, mul_one, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> [congr 1; skip] <;> ring_nf
    rw [varyBetaFlow_def, ite_eq_right (by decide), ite_eq_right (by decide), hZ,
      mul_comm 3, mul_div_mul_left 3 _ (Real.exp_pos _).ne']
  have hcosh_lt : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      Real.exp a + Real.exp (-a) < Real.exp b + Real.exp (-b) := fun {a b} ha hab ↦ by
    have hdiff : (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) =
        (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) := by
      have h1 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [h1, h2,
        show (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) =
          Real.exp b - Real.exp a - Real.exp b * Real.exp (-(a + b)) +
            Real.exp a * Real.exp (-(a + b)) by ring]
    have hexp_lt : Real.exp a < Real.exp b := Real.exp_lt_exp.2 hab
    have hexp_neg : Real.exp (-(a + b)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith [mul_pos (sub_pos.2 hexp_lt) (sub_pos.2 hexp_neg)]
  have hmono1 : StrictMonoOn (fun t ↦ varyBetaFlow t c3Edge1) (Set.Ici 0) := fun s hs t ht hst ↦ by
    dsimp only; rw [h1_form s, h1_form t]
    have hd_pos : 0 < 1 + Real.exp (-(2 / 5) * t) + Real.exp (-(4 / 5) * t) := by
      linarith [Real.exp_pos (-(2 / 5) * t), Real.exp_pos (-(4 / 5) * t)]
    have hd_lt : 1 + Real.exp (-(2 / 5) * t) + Real.exp (-(4 / 5) * t) <
        1 + Real.exp (-(2 / 5) * s) + Real.exp (-(4 / 5) * s) := by
      linarith [Real.exp_lt_exp.2 (by linarith : -(2 / 5) * t < -(2 / 5) * s),
        Real.exp_lt_exp.2 (by linarith : -(4 / 5) * t < -(4 / 5) * s)]
    exact div_lt_div_of_pos_left (by norm_num) hd_pos hd_lt
  have hanti2 : StrictAntiOn (fun t ↦ varyBetaFlow t c3Edge2) (Set.Ici 0) := fun s hs t ht hst ↦ by
    dsimp only; rw [h2_form s, h2_form t]
    have hd_pos : 0 < Real.exp ((2 / 5) * s) + 1 + Real.exp (-(2 / 5) * s) := by
      linarith [Real.exp_pos ((2 / 5) * s), Real.exp_pos (-(2 / 5) * s)]
    have hc := hcosh_lt (a := (2 / 5) * s) (b := (2 / 5) * t)
      (mul_nonneg (by norm_num) hs) (by linarith)
    have hneg_s : -((2 / 5) * s) = -(2 / 5) * s := by ring
    have hneg_t : -((2 / 5) * t) = -(2 / 5) * t := by ring
    rw [hneg_s, hneg_t] at hc
    exact div_lt_div_of_pos_left (by norm_num) hd_pos (by linarith)
  have hanti3 : StrictAntiOn (fun t ↦ varyBetaFlow t c3Edge3) (Set.Ici 0) := fun s hs t ht hst ↦ by
    dsimp only; rw [h3_form s, h3_form t]
    have hd_pos : 0 < Real.exp ((4 / 5) * s) + Real.exp ((2 / 5) * s) + 1 := by
      linarith [Real.exp_pos ((4 / 5) * s), Real.exp_pos ((2 / 5) * s)]
    have hd_lt : Real.exp ((4 / 5) * s) + Real.exp ((2 / 5) * s) + 1 <
        Real.exp ((4 / 5) * t) + Real.exp ((2 / 5) * t) + 1 := by
      linarith [Real.exp_lt_exp.2 (by linarith : (4 / 5) * s < (4 / 5) * t),
        Real.exp_lt_exp.2 (by linarith : (2 / 5) * s < (2 / 5) * t)]
    exact div_lt_div_of_pos_left (by norm_num) hd_pos hd_lt
  refine ⟨hinit_stats, hsol_raw, huniq, hmono1, hanti2, hanti3, fun t ht ↦ ?_⟩
  have h0_1 : varyBetaFlow 0 c3Edge1 = 1 := by rw [h1_form 0]; norm_num
  have h0_2 : varyBetaFlow 0 c3Edge2 = 1 := by rw [h2_form 0]; norm_num
  have hlt32 : varyBetaFlow t c3Edge3 < varyBetaFlow t c3Edge2 := by
    rw [varyBetaFlow_def, varyBetaFlow_def,
      ite_eq_right (by decide : c3Edge3 ≠ c3Edge1),
      ite_eq_right (by decide : c3Edge3 ≠ c3Edge2),
      ite_eq_right (by decide : c3Edge2 ≠ c3Edge1),
      ite_eq_left rfl]
    have hZ_pos : 0 < Real.exp (-(4 / 5) * t) + Real.exp (-(6 / 5) * t) +
        Real.exp (-(8 / 5) * t) := by
      linarith [Real.exp_pos (-(4 / 5) * t), Real.exp_pos (-(6 / 5) * t),
        Real.exp_pos (-(8 / 5) * t)]
    refine div_lt_div_of_pos_right ?_ hZ_pos
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by norm_num)
  exact ⟨hlt32, h0_2 ▸ hanti2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht,
    h0_1 ▸ hmono1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht⟩

end VaryBetaThreeCycle

end Papers.arxiv_2509_19989
