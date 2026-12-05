module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcílio Ferreira dos Santos, Cleiton de
   Lima Ricardo, Andreza dos Santos Rodrigues de Melo, "Correlation-Weighted Communicability
   Curvature as a Structural Driver of Dengue Spread: A Bayesian Spatial Analysis of Recife
   (2015-2024)", arXiv:2512.00315 (v3), https://arxiv.org/abs/2512.00315, DOI:
   https://doi.org/10.1016/j.chaos.2026.118089. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00315.SpectralAndThreshold

/-! # Three-Vertex Correlation Counterexamples and Non-Vacuity Witnesses

Concrete three-vertex time-series realization, spatial-pruning invariance under $600\,\mathrm{m}$
and $800\,\mathrm{m}$ cutoffs (for both strict $\rho > \tau$ and non-strict $\rho \ge \tau$
thresholds), all-regime spectral bounds, giant-component percolation transitions, piecewise-constant
step behavior of $\lambda_{\max}(G_\tau)$, standing-hypothesis Case-2 disproof of Section 3.1.3
Conjecture 1, and joint standing-hypothesis non-vacuity witnesses for
Section 2.1, Section 3.1.3, Appendix A.2, and Appendix B of
dos Santos, Ricardo, and de Melo (`arXiv:2512.00315v3`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_00315.threeVertexTimeSeries`,
  `Papers.arxiv_2512_00315.threeVertexTimeSeries_pos`,
  `Papers.arxiv_2512_00315.threeVertexTimeSeries_mean`,
  `Papers.arxiv_2512_00315.threeVertexTimeSeries_sum_sq_dev`, and
  `Papers.arxiv_2512_00315.threeVertexTimeSeries_pearsonCorr`: strictly positive $6$-step time
  series realizing `threeVertexCorr` as its exact sample Pearson correlation matrix.
- `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraph_threeVertexCorr_eq`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraph_threeVertexCorr_expanded_eq`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraphGe_threeVertexCorr_eq`, and
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraphGe_threeVertexCorr_expanded_eq`:
  invariance of strict and non-strict threshold graphs of `threeVertexCorr` under
  `recifeSpatialPruningRadius` ($600\,\mathrm{m}$) and `recifeExpandedSpatialPruningRadius`
  ($800\,\mathrm{m}$) pruning at positions `![0, 100, 200]`.
- `Papers.arxiv_2512_00315.threeVertexCorr_giantComponentSize_lt_half`,
  `Papers.arxiv_2512_00315.threeVertexCorr_giantComponentSize_ge_half`,
  `Papers.arxiv_2512_00315.threeVertexCorr_thresholdGraphGe_giantComponentSize_le_half`,
  `Papers.arxiv_2512_00315.threeVertexCorr_thresholdGraphGe_giantComponentSize_gt_half`,
  `Papers.arxiv_2512_00315.threeVertexCorr_maxEigenvalue_ge_two`,
  `Papers.arxiv_2512_00315.threeVertexCorr_maxEigenvalue_ge_four_thirds`,
  `Papers.arxiv_2512_00315.threeVertexCorr_maxEigenvalue_mem_Icc`,
  `Papers.arxiv_2512_00315.threeVertexCorr_maxEigenvalue_eq_one`, and
  `Papers.arxiv_2512_00315.threeVertexCorr_maxEigenvalue_eq_zero`: giant-component percolation
  transitions at $\tau_c = 1/2$ and all-regime spectral bounds for `threeVertexCorr`.
- `Papers.arxiv_2512_00315.thresholdGraph_threeVertex_counterexample`,
  `Papers.arxiv_2512_00315.threeVertexCorr_maxEigenvalue_step_behavior`, and
  `Papers.arxiv_2512_00315.conjecture1_critical_maximization_disproof`: piecewise-constant
  step/jump characterization of $\lambda_{\max}(G_\tau)$ and full standing-hypothesis Case-2
  disproofs of Section 3.1.3 Conjecture 1 under both strict
  ($\rho > \tau$) and Appendix A.2 non-strict ($\rho \ge \tau$) thresholding.
- `Papers.arxiv_2512_00315.threshold_spectral_nonvacuity`: unconditional joint
  standing-hypothesis non-vacuity witness for Section 2.1, Section 3.1.3, and Appendix A.2
  (including the strict $600\,\mathrm{m} < 800\,\mathrm{m}$ densification witness).

## Source correspondence

- `arXiv:2512.00315v3` (`main.tex`):
  - Section 2.1 (`main.tex:278-332`): strict correlation threshold ($\rho > \tau$) and spatial
    pruning $< 600\,\mathrm{m}$.
  - Section 3.1.3 (`main.tex:548-589`), Conjecture 1 (`\label{conj:critical}`, `main.tex:550-558`),
    and Appendix B (`\label{app:spectral_support}`, `main.tex:1472-1589`): critical maximization
    of $\bar{C}(\tau)$ and $\sum_k e^{\beta \lambda_k(\tau)}$, spectral concentration, and
    percolation-threshold spectral behavior.
  - Appendix A.2 (`main.tex:1394-1433`): non-strict correlation threshold ($\rho \ge \tau$) and
    spatial cutoffs $< 600\,\mathrm{m}$ vs. $< 800\,\mathrm{m}$ (`main.tex:1412-1415`).
-/

public section

namespace Papers.arxiv_2512_00315

open scoped Matrix

section ThreeVertexTimeSeriesAndPruning

/-- Strictly positive $6$-step time series on `Fin 3` constructed from unit vectors
$v_0 = (1, 0, 0)$, $v_1 = (4/5, 3/5, 0)$, $v_2 = (1/5, 17/30, \sqrt{23}/6)$ via
$k \mapsto 2 \pm v_{i,c}$ across coordinate pairs. -/
@[expose] noncomputable def threeVertexTimeSeries (i : Fin 3) (k : Fin 6) : ℝ :=
  let v : Fin 3 → ℝ :=
    match i with
    | 0 => ![1, 0, 0]
    | 1 => ![4 / 5, 3 / 5, 0]
    | 2 => ![1 / 5, 17 / 30, Real.sqrt 23 / 6]
  match k with
  | 0 => 2 + v 0
  | 1 => 2 - v 0
  | 2 => 2 + v 1
  | 3 => 2 - v 1
  | 4 => 2 + v 2
  | 5 => 2 - v 2

/-- Every entry of `threeVertexTimeSeries` is strictly positive. -/
theorem threeVertexTimeSeries_pos (i : Fin 3) (k : Fin 6) :
    0 < threeVertexTimeSeries i k := by
  have hsqrt_nn : 0 ≤ Real.sqrt 23 := Real.sqrt_nonneg 23
  have hsqrt_lt : Real.sqrt 23 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  fin_cases i <;> fin_cases k <;> simp only [threeVertexTimeSeries] <;> norm_num <;> linarith

/-- Every vertex's time series in `threeVertexTimeSeries` has exact sample mean `2`. -/
theorem threeVertexTimeSeries_mean (i : Fin 3) :
    (∑ k : Fin 6, threeVertexTimeSeries i k) / 6 = 2 := by
  rw [Fin.sum_univ_six]
  fin_cases i <;> simp only [threeVertexTimeSeries] <;> ring

/-- Every vertex's time series in `threeVertexTimeSeries` has centered sum of squares `2`. -/
theorem threeVertexTimeSeries_sum_sq_dev (i : Fin 3) :
    ∑ k : Fin 6, (threeVertexTimeSeries i k - 2) ^ 2 = 2 := by
  rw [Fin.sum_univ_six]
  have hsq : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp [threeVertexTimeSeries] <;>
    nlinarith [hsq]

/-- The sample Pearson correlation matrix of `threeVertexTimeSeries` equals `threeVertexCorr`
entrywise. -/
theorem threeVertexTimeSeries_pearsonCorr (i j : Fin 3) :
    (∑ k : Fin 6, (threeVertexTimeSeries i k - 2) * (threeVertexTimeSeries j k - 2)) /
        (Real.sqrt (∑ k : Fin 6, (threeVertexTimeSeries i k - 2) ^ 2) *
          Real.sqrt (∑ k : Fin 6, (threeVertexTimeSeries j k - 2) ^ 2)) =
      threeVertexCorr i j := by
  rw [threeVertexTimeSeries_sum_sq_dev i, threeVertexTimeSeries_sum_sq_dev j,
    Real.mul_self_sqrt (by norm_num), Fin.sum_univ_six]
  have hdiv : Real.sqrt 23 / 6 * (Real.sqrt 23 / 6) = 23 / 36 := by
    calc
      Real.sqrt 23 / 6 * (Real.sqrt 23 / 6) = Real.sqrt 23 ^ 2 / 36 := by ring
      _ = 23 / 36 := by rw [Real.sq_sqrt (by norm_num)]
  fin_cases i <;> fin_cases j <;>
    simp [threeVertexTimeSeries, threeVertexCorr_apply]
  all_goals norm_num [hdiv]

private lemma dist_100_200_lt_600 (i j : Fin 3) (_ : i ≠ j) :
    |(![(0 : ℝ), 100, 200] : Fin 3 → ℝ) i - ![0, 100, 200] j| <
      recifeSpatialPruningRadius := by
  rw [recifeSpatialPruningRadius_def]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma dist_100_200_lt_800 (i j : Fin 3) (hij : i ≠ j) :
    |(![(0 : ℝ), 100, 200] : Fin 3 → ℝ) i - ![0, 100, 200] j| <
      recifeExpandedSpatialPruningRadius :=
  lt_of_lt_of_le (dist_100_200_lt_600 i j hij) recifeSpatialPruningRadius_le_expanded

/-- Spatial pruning at `recifeSpatialPruningRadius` ($600\,\mathrm{m}$) leaves every strict
threshold graph `thresholdGraph threeVertexCorr τ` unchanged when vertices lie at positions
`![0, 100, 200]` (Section 2.1, `main.tex:321-326`, and Appendix A.2, `main.tex:1394-1433`). -/
theorem spatiallyPrunedThresholdGraph_threeVertexCorr_eq :
    let pos : Fin 3 → ℝ := ![0, 100, 200]
    let dist : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraph threeVertexCorr dist τ recifeSpatialPruningRadius =
        thresholdGraph threeVertexCorr τ := by
  dsimp only
  intro τ
  exact spatiallyPrunedThresholdGraph_eq_thresholdGraph_of_dist_lt dist_100_200_lt_600 τ

/-- Spatial pruning at `recifeExpandedSpatialPruningRadius` ($800\,\mathrm{m}$) leaves every strict
threshold graph `thresholdGraph threeVertexCorr τ` unchanged when vertices lie at positions
`![0, 100, 200]` (Appendix A.2, `main.tex:1394-1433`). -/
theorem spatiallyPrunedThresholdGraph_threeVertexCorr_expanded_eq :
    let pos : Fin 3 → ℝ := ![0, 100, 200]
    let dist : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraph threeVertexCorr dist τ recifeExpandedSpatialPruningRadius =
        thresholdGraph threeVertexCorr τ := by
  dsimp only
  intro τ
  exact spatiallyPrunedThresholdGraph_eq_thresholdGraph_of_dist_lt dist_100_200_lt_800 τ

/-- Spatial pruning at `recifeSpatialPruningRadius` ($600\,\mathrm{m}$) leaves every Appendix A.2
non-strict threshold graph `thresholdGraphGe threeVertexCorr τ` ($\rho \ge \tau$) unchanged when
vertices lie at positions `![0, 100, 200]` (`main.tex:1394-1433`). -/
theorem spatiallyPrunedThresholdGraphGe_threeVertexCorr_eq :
    let pos : Fin 3 → ℝ := ![0, 100, 200]
    let dist : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraphGe threeVertexCorr dist τ recifeSpatialPruningRadius =
        thresholdGraphGe threeVertexCorr τ := by
  dsimp only
  intro τ
  exact spatiallyPrunedThresholdGraphGe_eq_thresholdGraphGe_of_dist_lt dist_100_200_lt_600 τ

/-- Spatial pruning at `recifeExpandedSpatialPruningRadius` ($800\,\mathrm{m}$) leaves every
Appendix A.2 non-strict threshold graph `thresholdGraphGe threeVertexCorr τ` ($\rho \ge \tau$)
unchanged when vertices lie at positions `![0, 100, 200]` (`main.tex:1394-1433`). -/
theorem spatiallyPrunedThresholdGraphGe_threeVertexCorr_expanded_eq :
    let pos : Fin 3 → ℝ := ![0, 100, 200]
    let dist : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraphGe threeVertexCorr dist τ recifeExpandedSpatialPruningRadius =
        thresholdGraphGe threeVertexCorr τ := by
  dsimp only
  intro τ
  exact spatiallyPrunedThresholdGraphGe_eq_thresholdGraphGe_of_dist_lt dist_100_200_lt_800 τ

end ThreeVertexTimeSeriesAndPruning

section ThreeVertexSpectralRegimes

private lemma threeVertexCorr_01 : threeVertexCorr 0 1 = 4 / 5 := by
  simp [threeVertexCorr_apply]
private lemma threeVertexCorr_10 : threeVertexCorr 1 0 = 4 / 5 := by
  simp [threeVertexCorr_apply]
private lemma threeVertexCorr_12 : threeVertexCorr 1 2 = 1 / 2 := by
  simp [threeVertexCorr_apply]
private lemma threeVertexCorr_21 : threeVertexCorr 2 1 = 1 / 2 := by
  simp [threeVertexCorr_apply]
private lemma threeVertexCorr_02 : threeVertexCorr 0 2 = 1 / 5 := by
  simp [threeVertexCorr_apply]
private lemma threeVertexCorr_20 : threeVertexCorr 2 0 = 1 / 5 := by
  simp [threeVertexCorr_apply]

private lemma threeVertexCorr_adj_01 {τ : ℝ} (hτ : τ < 4 / 5) :
    (thresholdGraph threeVertexCorr τ).Adj 0 1 := by
  rw [thresholdGraph_adj_iff, threeVertexCorr_01, threeVertexCorr_10]
  exact ⟨by decide, hτ, hτ⟩

private lemma threeVertexCorr_adj_12 {τ : ℝ} (hτ : τ < 1 / 2) :
    (thresholdGraph threeVertexCorr τ).Adj 1 2 := by
  rw [thresholdGraph_adj_iff, threeVertexCorr_12, threeVertexCorr_21]
  exact ⟨by decide, hτ, hτ⟩

private lemma threeVertexCorr_adj_02 {τ : ℝ} (hτ : τ < 1 / 5) :
    (thresholdGraph threeVertexCorr τ).Adj 0 2 := by
  rw [thresholdGraph_adj_iff, threeVertexCorr_02, threeVertexCorr_20]
  exact ⟨by decide, hτ, hτ⟩

private lemma threeVertexCorr_not_adj_02 {τ : ℝ} (hτ : 1 / 5 ≤ τ) :
    ¬ (thresholdGraph threeVertexCorr τ).Adj 0 2 := by
  intro h
  rw [thresholdGraph_adj_iff, threeVertexCorr_02] at h
  linarith

private lemma threeVertexCorr_not_adj_2_of_ge_half {τ : ℝ} (hτ : 1 / 2 ≤ τ) (u : Fin 3) :
    ¬ (thresholdGraph threeVertexCorr τ).Adj 2 u := by
  intro h
  rw [thresholdGraph_adj_iff] at h
  have hu : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
  rcases hu with rfl | rfl | rfl
  · rw [threeVertexCorr_20] at h; linarith
  · rw [threeVertexCorr_21] at h; linarith
  · exact h.1 rfl

private lemma threeVertexCorr_eq_top {τ : ℝ} (hτ : τ < 1 / 5) :
    thresholdGraph threeVertexCorr τ = ⊤ := by
  refine thresholdGraph_eq_top_of_lt fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | (simp [threeVertexCorr_apply]; linarith)

private lemma threeVertexCorr_eq_bot {τ : ℝ} (hτ : 4 / 5 ≤ τ) :
    thresholdGraph threeVertexCorr τ = ⊥ := by
  refine thresholdGraph_eq_bot_of_ge fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | (simp [threeVertexCorr_apply]; linarith)

private lemma threeVertexCorr_ge_adj_01 {τ : ℝ} (hτ : τ ≤ 4 / 5) :
    (thresholdGraphGe threeVertexCorr τ).Adj 0 1 := by
  rw [thresholdGraphGe_adj_iff, threeVertexCorr_01, threeVertexCorr_10]
  exact ⟨by decide, hτ, hτ⟩

private lemma threeVertexCorr_ge_adj_12 {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    (thresholdGraphGe threeVertexCorr τ).Adj 1 2 := by
  rw [thresholdGraphGe_adj_iff, threeVertexCorr_12, threeVertexCorr_21]
  exact ⟨by decide, hτ, hτ⟩

private lemma threeVertexCorr_ge_not_adj_02 {τ : ℝ} (hτ : 1 / 5 < τ) :
    ¬ (thresholdGraphGe threeVertexCorr τ).Adj 0 2 := by
  intro h
  rw [thresholdGraphGe_adj_iff, threeVertexCorr_02] at h
  linarith

private lemma threeVertexCorr_ge_not_adj_2_of_gt_half {τ : ℝ} (hτ : 1 / 2 < τ) (u : Fin 3) :
    ¬ (thresholdGraphGe threeVertexCorr τ).Adj 2 u := by
  intro h
  rw [thresholdGraphGe_adj_iff] at h
  have hu : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
  rcases hu with rfl | rfl | rfl
  · rw [threeVertexCorr_20] at h; linarith
  · rw [threeVertexCorr_21] at h; linarith
  · exact h.1 rfl

private lemma threeVertexCorr_ge_eq_top {τ : ℝ} (hτ : τ ≤ 1 / 5) :
    thresholdGraphGe threeVertexCorr τ = ⊤ := by
  refine thresholdGraphGe_eq_top_of_le fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | (simp [threeVertexCorr_apply]; linarith)

private lemma connected_fin3_of_adj_01_12 {G : SimpleGraph (Fin 3)}
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) : G.Connected := by
  have hr0 : ∀ v : Fin 3, G.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

private lemma giantComponentSize_le_two_of_isolated_two {G : SimpleGraph (Fin 3)}
    (hiso2 : ∀ u : Fin 3, ¬ G.Adj 2 u) :
    giantComponentSize G ≤ 2 := by
  classical
  change G.giantComponentSize ≤ 2
  rw [SimpleGraph.giantComponentSize_def]
  refine Finset.sup_le fun v _ ↦ ?_
  have hiso : ∀ u : Fin 3, G.Reachable 2 u → u = 2 := by
    intro u hru
    obtain ⟨w⟩ := hru
    cases w with
    | nil => rfl
    | cons hadj _ => exact False.elim (hiso2 _ hadj)
  by_cases hv : v = 2
  · subst hv
    have hsub :
        (Finset.univ.filter fun u : Fin 3 ↦ G.Reachable 2 u) ⊆ ({2} : Finset (Fin 3)) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_singleton]
      exact hiso u hu.2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · have hsub :
        (Finset.univ.filter fun u : Fin 3 ↦ G.Reachable v u) ⊆
          (Finset.univ.erase 2 : Finset (Fin 3)) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ u⟩
      intro hu2
      subst hu2
      exact hv (hiso v hu.2.symm)
    have hcard : (Finset.univ.erase (2 : Fin 3)).card = 2 := by decide
    exact le_trans (Finset.card_le_card hsub) hcard.le

private lemma threeVertexCorr_connected_lt_half {τ : ℝ} (hτ : τ < 1 / 2) :
    (thresholdGraph threeVertexCorr τ).Connected :=
  connected_fin3_of_adj_01_12 (threeVertexCorr_adj_01 (by linarith)) (threeVertexCorr_adj_12 hτ)

private lemma threeVertexCorr_ge_connected_le_half {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    (thresholdGraphGe threeVertexCorr τ).Connected :=
  connected_fin3_of_adj_01_12
    (threeVertexCorr_ge_adj_01 (by linarith)) (threeVertexCorr_ge_adj_12 hτ)

/-- Below the percolation threshold $\tau_c = 1/2$, the strict threshold graph of `threeVertexCorr`
is connected, so its giant component has size $3$. -/
theorem threeVertexCorr_giantComponentSize_lt_half {τ : ℝ} (hτ : τ < 1 / 2) :
    giantComponentSize (thresholdGraph threeVertexCorr τ) = 3 := by
  change (thresholdGraph threeVertexCorr τ).giantComponentSize = Fintype.card (Fin 3)
  rw [SimpleGraph.giantComponentSize_eq_card_iff_connected]
  exact threeVertexCorr_connected_lt_half hτ

/-- At and above the percolation threshold $\tau_c = 1/2$, vertex `2` is isolated in the strict
threshold graph of `threeVertexCorr`, so the giant component has size at most $2$. -/
theorem threeVertexCorr_giantComponentSize_ge_half {τ : ℝ} (hτ : 1 / 2 ≤ τ) :
    giantComponentSize (thresholdGraph threeVertexCorr τ) ≤ 2 :=
  giantComponentSize_le_two_of_isolated_two (threeVertexCorr_not_adj_2_of_ge_half hτ)

/-- At and below the percolation threshold $\tau_c = 1/2$, the Appendix A.2 non-strict threshold
graph `thresholdGraphGe threeVertexCorr τ` ($\rho \ge \tau$) is connected, so its giant component
has size $3$. -/
theorem threeVertexCorr_thresholdGraphGe_giantComponentSize_le_half {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    giantComponentSize (thresholdGraphGe threeVertexCorr τ) = 3 := by
  change (thresholdGraphGe threeVertexCorr τ).giantComponentSize = Fintype.card (Fin 3)
  rw [SimpleGraph.giantComponentSize_eq_card_iff_connected]
  exact threeVertexCorr_ge_connected_le_half hτ

/-- Strictly above the percolation threshold $\tau_c = 1/2$, vertex `2` is isolated in the Appendix
A.2 non-strict threshold graph `thresholdGraphGe threeVertexCorr τ`, so the giant component has size
at most $2$. -/
theorem threeVertexCorr_thresholdGraphGe_giantComponentSize_gt_half {τ : ℝ} (hτ : 1 / 2 < τ) :
    giantComponentSize (thresholdGraphGe threeVertexCorr τ) ≤ 2 :=
  giantComponentSize_le_two_of_isolated_two (threeVertexCorr_ge_not_adj_2_of_gt_half hτ)

/-- In the complete-graph regime $\tau < 1/5$, the largest adjacency eigenvalue of
`thresholdGraph threeVertexCorr τ` is at least $2$. -/
theorem threeVertexCorr_maxEigenvalue_ge_two (τ : ℝ)
    [DecidableRel (thresholdGraph threeVertexCorr τ).Adj] (hτ : τ < 1 / 5) :
    (2 : ℝ) ≤ maxEigenvalue (thresholdGraph threeVertexCorr τ) := by
  let G := thresholdGraph threeVertexCorr τ
  let x : Fin 3 → ℝ := fun _ ↦ 1
  have h01 : G.Adj 0 1 := threeVertexCorr_adj_01 (by linarith)
  have h12 : G.Adj 1 2 := threeVertexCorr_adj_12 (by linarith)
  have h02 : G.Adj 0 2 := threeVertexCorr_adj_02 hτ
  have hdot : x ⬝ᵥ x = 3 := by
    simp [x, dotProduct]
  have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 6 := by
    simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_three, one_mul, mul_one,
      SimpleGraph.adjMatrix_apply]
    simp only [G.loopless.irrefl 0, G.loopless.irrefl 1, G.loopless.irrefl 2, h01, h01.symm,
      h12, h12.symm, h02, h02.symm, ↓reduceIte]
    norm_num
  have hray := G.dotProduct_adjMatrix_mulVec_le_maxEigenvalue x
  rw [hdot, hquad] at hray
  change (2 : ℝ) ≤ G.maxEigenvalue
  linarith

/-- Below the percolation threshold $\tau_c = 1/2$, the largest adjacency eigenvalue of
`thresholdGraph threeVertexCorr τ` is at least $4/3$. -/
theorem threeVertexCorr_maxEigenvalue_ge_four_thirds (τ : ℝ)
    [DecidableRel (thresholdGraph threeVertexCorr τ).Adj] (hτ : τ < 1 / 2) :
    (4 / 3 : ℝ) ≤ maxEigenvalue (thresholdGraph threeVertexCorr τ) := by
  let G := thresholdGraph threeVertexCorr τ
  let x : Fin 3 → ℝ := fun _ ↦ 1
  have h01 : G.Adj 0 1 := threeVertexCorr_adj_01 (by linarith)
  have h12 : G.Adj 1 2 := threeVertexCorr_adj_12 hτ
  have hdot : x ⬝ᵥ x = 3 := by
    simp [x, dotProduct]
  have hquad : (4 : ℝ) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_three, one_mul, mul_one,
      SimpleGraph.adjMatrix_apply]
    simp only [h01, h01.symm, h12, h12.symm, G.loopless.irrefl 0, G.loopless.irrefl 1,
      G.loopless.irrefl 2, ↓reduceIte]
    have h02_nn : 0 ≤ if G.Adj 0 2 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have h20_nn : 0 ≤ if G.Adj 2 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  have hray := G.dotProduct_adjMatrix_mulVec_le_maxEigenvalue x
  rw [hdot] at hray
  change (4 / 3 : ℝ) ≤ G.maxEigenvalue
  linarith

/-- In the connected path regime $1/5 \le \tau < 1/2$, the largest adjacency eigenvalue of
`thresholdGraph threeVertexCorr τ` satisfies $4/3 \le \lambda_{\max} \le 3/2$. -/
theorem threeVertexCorr_maxEigenvalue_mem_Icc (τ : ℝ)
    [DecidableRel (thresholdGraph threeVertexCorr τ).Adj] (hlo : 1 / 5 ≤ τ) (hhi : τ < 1 / 2) :
    (4 / 3 : ℝ) ≤ maxEigenvalue (thresholdGraph threeVertexCorr τ) ∧
      maxEigenvalue (thresholdGraph threeVertexCorr τ) ≤ 3 / 2 := by
  refine ⟨threeVertexCorr_maxEigenvalue_ge_four_thirds τ hhi, ?_⟩
  let G := thresholdGraph threeVertexCorr τ
  have h01 : G.Adj 0 1 := threeVertexCorr_adj_01 (by linarith)
  have h12 : G.Adj 1 2 := threeVertexCorr_adj_12 hhi
  have h02 : ¬ G.Adj 0 2 := threeVertexCorr_not_adj_02 hlo
  have h20 : ¬ G.Adj 2 0 := fun h ↦ h02 h.symm
  obtain ⟨y, hy_norm, hy_eig⟩ := G.exists_unit_eigenvector_maxEigenvalue
  have hquad : G.maxEigenvalue = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
    rw [hy_eig, dotProduct_smul, hy_norm, smul_eq_mul, mul_one]
  have hcalc : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 2 * y 1 * (y 0 + y 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]
    simp only [G.loopless.irrefl 0, G.loopless.irrefl 1, G.loopless.irrefl 2, h01, h01.symm,
      h12, h12.symm, h02, h20, ↓reduceIte, zero_mul, add_zero, zero_add]
    ring
  have hnorm : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hy_norm
  have hbound : 2 * y 1 * (y 0 + y 2) ≤ (3 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    nlinarith [sq_nonneg (3 * y 1 - 2 * (y 0 + y 2)), sq_nonneg (y 0 - y 2),
      sq_nonneg (y 0), sq_nonneg (y 2)]
  change G.maxEigenvalue ≤ 3 / 2
  linarith

/-- In the single-edge regime $1/2 \le \tau < 4/5$, the largest adjacency eigenvalue of
`thresholdGraph threeVertexCorr τ` equals $1$. -/
theorem threeVertexCorr_maxEigenvalue_eq_one (τ : ℝ)
    [DecidableRel (thresholdGraph threeVertexCorr τ).Adj] (hlo : 1 / 2 ≤ τ) (hhi : τ < 4 / 5) :
    maxEigenvalue (thresholdGraph threeVertexCorr τ) = 1 := by
  let G := thresholdGraph threeVertexCorr τ
  have h01 : G.Adj 0 1 := threeVertexCorr_adj_01 hhi
  have h2u : ∀ u : Fin 3, ¬ G.Adj 2 u := threeVertexCorr_not_adj_2_of_ge_half hlo
  have hu2 : ∀ u : Fin 3, ¬ G.Adj u 2 := fun u hu ↦ h2u u hu.symm
  change G.maxEigenvalue = 1
  apply le_antisymm
  · obtain ⟨y, hy_norm, hy_eig⟩ := G.exists_unit_eigenvector_maxEigenvalue
    have hquad : G.maxEigenvalue = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
      rw [hy_eig, dotProduct_smul, hy_norm, smul_eq_mul, mul_one]
    have hcalc : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 2 * y 0 * y 1 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]
      simp only [G.loopless.irrefl 0, G.loopless.irrefl 1, G.loopless.irrefl 2, h01, h01.symm,
        h2u 0, h2u 1, hu2 0, hu2 1, ↓reduceIte, zero_mul, add_zero, zero_add]
      ring
    have hnorm : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hy_norm
    have hsq01 : 2 * y 0 * y 1 ≤ y 0 ^ 2 + y 1 ^ 2 := by
      nlinarith [sq_nonneg (y 0 - y 1)]
    have hsq2 : 0 ≤ y 2 ^ 2 := sq_nonneg (y 2)
    linarith
  · let x : Fin 3 → ℝ := ![1, 1, 0]
    have hdot : x ⬝ᵥ x = 2 := by
      simp [x, dotProduct, Fin.sum_univ_three]
      norm_num
    have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 := by
      simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, SimpleGraph.adjMatrix_apply]
      simp only [G.loopless.irrefl 0, G.loopless.irrefl 1, G.loopless.irrefl 2, h01, h01.symm,
        h2u 0, h2u 1, hu2 0, hu2 1, ↓reduceIte]
      norm_num
    have hray := G.dotProduct_adjMatrix_mulVec_le_maxEigenvalue x
    rw [hdot, hquad] at hray
    linarith

/-- In the edgeless regime $4/5 \le \tau$, the largest adjacency eigenvalue of
`thresholdGraph threeVertexCorr τ` equals $0$. -/
theorem threeVertexCorr_maxEigenvalue_eq_zero (τ : ℝ)
    [DecidableRel (thresholdGraph threeVertexCorr τ).Adj] (hτ : 4 / 5 ≤ τ) :
    maxEigenvalue (thresholdGraph threeVertexCorr τ) = 0 := by
  let G := thresholdGraph threeVertexCorr τ
  have hbot : G = ⊥ := threeVertexCorr_eq_bot hτ
  have hnot : ∀ u v : Fin 3, ¬ G.Adj u v := fun u v h ↦ by rw [hbot] at h; exact h
  change G.maxEigenvalue = 0
  apply le_antisymm
  · obtain ⟨y, hy_norm, hy_eig⟩ := G.exists_unit_eigenvector_maxEigenvalue
    have hquad : G.maxEigenvalue = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
      rw [hy_eig, dotProduct_smul, hy_norm, smul_eq_mul, mul_one]
    have hzero : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
        hnot, ↓reduceIte]
      ring
    linarith
  · let x : Fin 3 → ℝ := ![1, 0, 0]
    have hdot : x ⬝ᵥ x = 1 := by simp [x, dotProduct, Fin.sum_univ_three]
    have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 0 := by
      simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
        hnot, ↓reduceIte]
      ring
    have hray := G.dotProduct_adjMatrix_mulVec_le_maxEigenvalue x
    rw [hdot, hquad, mul_one] at hray
    exact hray

end ThreeVertexSpectralRegimes

section ThreeVertexDisproofsAndWitness

/-- Counterexample relevant to Section 3.1.3 Conjecture 1 (`\label{conj:critical}`,
`main.tex:550-558`) and Appendix B (`\label{app:spectral_support}`, `main.tex:1472-1589`): for
`threeVertexCorr`, the threshold graph $G_{2/5}$ is connected (every pair of vertices is joined by
a walk along $0 - 1 - 2$) yet strictly sparser than $G_{1/10} = K_3$, so at $\beta = 1 > 0$ the
walk count $S_1$, total communicability $T$, and mean communicability $\bar{C}$ are all strictly
larger at $\tau_1 = 1/10$ than at $\tau_2 = 2/5$. -/
theorem thresholdGraph_threeVertex_counterexample :
    (∀ i j : Fin 3, Relation.ReflTransGen (thresholdGraph threeVertexCorr (2 / 5)).Adj i j) ∧
      thresholdGraph threeVertexCorr (2 / 5) < thresholdGraph threeVertexCorr (1 / 10) ∧
      ∀ [DecidableRel (thresholdGraph threeVertexCorr (2 / 5)).Adj]
        [DecidableRel (thresholdGraph threeVertexCorr (1 / 10)).Adj],
        walkCountSum (thresholdGraph threeVertexCorr (2 / 5)) 1 <
          walkCountSum (thresholdGraph threeVertexCorr (1 / 10)) 1 ∧
        totalCommunicability (thresholdGraph threeVertexCorr (2 / 5)) 1 <
          totalCommunicability (thresholdGraph threeVertexCorr (1 / 10)) 1 ∧
        meanCommunicability (thresholdGraph threeVertexCorr (2 / 5)) 1 <
          meanCommunicability (thresholdGraph threeVertexCorr (1 / 10)) 1 := by
  have hadj01 : (thresholdGraph threeVertexCorr (2 / 5)).Adj 0 1 :=
    threeVertexCorr_adj_01 (by norm_num)
  have hadj12 : (thresholdGraph threeVertexCorr (2 / 5)).Adj 1 2 :=
    threeVertexCorr_adj_12 (by norm_num)
  have hconn :
      ∀ i j : Fin 3, Relation.ReflTransGen (thresholdGraph threeVertexCorr (2 / 5)).Adj i j := by
    have hr0 :
        ∀ v : Fin 3, Relation.ReflTransGen (thresholdGraph threeVertexCorr (2 / 5)).Adj 0 v := by
      intro v
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single hadj01
      · exact (Relation.ReflTransGen.single hadj01).trans (Relation.ReflTransGen.single hadj12)
    have hsymm :
        ∀ u v : Fin 3,
          Relation.ReflTransGen (thresholdGraph threeVertexCorr (2 / 5)).Adj u v →
            Relation.ReflTransGen (thresholdGraph threeVertexCorr (2 / 5)).Adj v u := by
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih
    exact fun i j ↦ (hsymm 0 i (hr0 i)).trans (hr0 j)
  have hsub : thresholdGraph threeVertexCorr (2 / 5) < thresholdGraph threeVertexCorr (1 / 10) := by
    refine lt_iff_le_and_ne.mpr ⟨thresholdGraph_anti threeVertexCorr (by norm_num), fun heq ↦ ?_⟩
    have hadj02_hi : (thresholdGraph threeVertexCorr (1 / 10)).Adj 0 2 :=
      threeVertexCorr_adj_02 (by norm_num)
    rw [← heq] at hadj02_hi
    exact threeVertexCorr_not_adj_02 (by norm_num) hadj02_hi
  refine ⟨hconn, hsub, fun [DecidableRel (thresholdGraph threeVertexCorr (2 / 5)).Adj]
      [DecidableRel (thresholdGraph threeVertexCorr (1 / 10)).Adj] ↦ ?_⟩
  exact ⟨walkCountSum_strictMono_graph hsub le_rfl,
    totalCommunicability_strictMono_graph hsub zero_lt_one,
    meanCommunicability_strictMono_graph hsub zero_lt_one⟩

private lemma threeVertexCorr_offDiag_mem {i j : Fin 3} (hij : i ≠ j) :
    threeVertexCorr i j ∈ ({1 / 5, 1 / 2, 4 / 5} : Set ℝ) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | (simp [threeVertexCorr_apply])

private lemma dist_sub_min_lt {a δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    dist (a - min (δ / 2) c) a < δ := by
  rw [Real.dist_eq]
  have h1 : 0 < min (δ / 2) c := lt_min (half_pos hδ) hc
  have h2 : min (δ / 2) c ≤ δ / 2 := min_le_left _ _
  have hsub : a - min (δ / 2) c - a = -min (δ / 2) c := by ring
  rw [hsub, abs_neg, abs_of_pos h1]
  linarith

/-- Piecewise-constant step/jump behavior of $\lambda_{\max}(G_\tau)$ relevant to Section 3.1.3
(Conjecture 1, `main.tex:550-558`) and Appendix B.3
(`\label{app:spectral_support}`, `main.tex:1540-1563`) on `threeVertexCorr`:
1. At every $\tau_0 \notin \{1/5, 1/2, 4/5\}$, $\lambda_{\max}(G_\tau)$ has derivative $0$;
2. At every threshold jump $\tau_0 \in \{1/5, 1/2, 4/5\}$ (including $\tau_c = 1/2$),
   $\lambda_{\max}(G_\tau)$ is neither continuous nor differentiable;
3. Everywhere on $\mathbb{R}$, `deriv` of $\tau \mapsto \lambda_{\max}(G_\tau)$ is identically $0$;
4. $\tau \mapsto \lambda_{\max}(G_\tau)$ is antitone; and
5. The giant component size drops from $3$ for $\tau < 1/2$ to at most $2$ for $\tau \ge 1/2$. -/
theorem threeVertexCorr_maxEigenvalue_step_behavior :
    (∀ [∀ τ, DecidableRel (thresholdGraph threeVertexCorr τ).Adj],
      let f : ℝ → ℝ := fun τ ↦ maxEigenvalue (thresholdGraph threeVertexCorr τ)
      (∀ τ₀ : ℝ, τ₀ ∉ ({1 / 5, 1 / 2, 4 / 5} : Set ℝ) → HasDerivAt f 0 τ₀) ∧
      (∀ τ₀ ∈ ({1 / 5, 1 / 2, 4 / 5} : Set ℝ),
        ¬ ContinuousAt f τ₀ ∧ ¬ DifferentiableAt ℝ f τ₀) ∧
      (∀ τ₀ : ℝ, deriv f τ₀ = 0) ∧
      Antitone f) ∧
    (∀ τ : ℝ, τ < 1 / 2 → giantComponentSize (thresholdGraph threeVertexCorr τ) = 3) ∧
    (∀ τ : ℝ, 1 / 2 ≤ τ → giantComponentSize (thresholdGraph threeVertexCorr τ) ≤ 2) := by
  refine ⟨?_, fun τ hτ ↦ threeVertexCorr_giantComponentSize_lt_half hτ,
    fun τ hτ ↦ threeVertexCorr_giantComponentSize_ge_half hτ⟩
  intro _
  let f : ℝ → ℝ := fun τ ↦ maxEigenvalue (thresholdGraph threeVertexCorr τ)
  have hderiv : ∀ τ₀ : ℝ, τ₀ ∉ ({1 / 5, 1 / 2, 4 / 5} : Set ℝ) → HasDerivAt f 0 τ₀ := by
    intro τ₀ hτ₀
    exact hasDerivAt_maxEigenvalue_thresholdGraph_zero threeVertexCorr
      (fun i j hij hEq ↦ hτ₀ (hEq ▸ threeVertexCorr_offDiag_mem hij))
  have hnot_cont : ∀ τ₀ ∈ ({1 / 5, 1 / 2, 4 / 5} : Set ℝ), ¬ ContinuousAt f τ₀ := by
    intro τ₀ hτ₀ hcont
    rcases hτ₀ with rfl | rfl | rfl
    · have hf_at : f (1 / 5) ≤ 3 / 2 :=
        (threeVertexCorr_maxEigenvalue_mem_Icc (1 / 5) le_rfl (by norm_num)).2
      have hnhds : f ⁻¹' Set.Iio (7 / 4 : ℝ) ∈ nhds (1 / 5 : ℝ) :=
        hcont (Iio_mem_nhds (by linarith))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hm : 0 < min (δ / 2) (1 / 4 : ℝ) := lt_min (half_pos hδ) (by norm_num)
      have hlt_val : f (1 / 5 - min (δ / 2) (1 / 4)) < 7 / 4 :=
        hball (dist_sub_min_lt hδ (by norm_num))
      have hge_val : (2 : ℝ) ≤ f (1 / 5 - min (δ / 2) (1 / 4)) :=
        threeVertexCorr_maxEigenvalue_ge_two _ (by linarith)
      linarith
    · have hf_at : f (1 / 2) = 1 :=
        threeVertexCorr_maxEigenvalue_eq_one (1 / 2) le_rfl (by norm_num)
      have hnhds : f ⁻¹' Set.Iio (7 / 6 : ℝ) ∈ nhds (1 / 2 : ℝ) :=
        hcont (Iio_mem_nhds (by rw [hf_at]; norm_num))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hm : 0 < min (δ / 2) (1 / 4 : ℝ) := lt_min (half_pos hδ) (by norm_num)
      have hlt_val : f (1 / 2 - min (δ / 2) (1 / 4)) < 7 / 6 :=
        hball (dist_sub_min_lt hδ (by norm_num))
      have hge_val : (4 / 3 : ℝ) ≤ f (1 / 2 - min (δ / 2) (1 / 4)) :=
        threeVertexCorr_maxEigenvalue_ge_four_thirds _ (by linarith)
      linarith
    · have hf_at : f (4 / 5) = 0 := threeVertexCorr_maxEigenvalue_eq_zero (4 / 5) le_rfl
      have hnhds : f ⁻¹' Set.Iio (1 / 2 : ℝ) ∈ nhds (4 / 5 : ℝ) :=
        hcont (Iio_mem_nhds (by rw [hf_at]; norm_num))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hm1 : 0 < min (δ / 2) (1 / 10 : ℝ) := lt_min (half_pos hδ) (by norm_num)
      have hm2 : min (δ / 2) (1 / 10 : ℝ) ≤ 1 / 10 := min_le_right _ _
      have hlt_val : f (4 / 5 - min (δ / 2) (1 / 10)) < 1 / 2 :=
        hball (dist_sub_min_lt hδ (by norm_num))
      have heq_val : f (4 / 5 - min (δ / 2) (1 / 10)) = 1 :=
        threeVertexCorr_maxEigenvalue_eq_one _ (by linarith) (by linarith)
      linarith
  have hnot_jump :
      ∀ τ₀ ∈ ({1 / 5, 1 / 2, 4 / 5} : Set ℝ),
        ¬ ContinuousAt f τ₀ ∧ ¬ DifferentiableAt ℝ f τ₀ :=
    fun τ₀ hτ₀ ↦ ⟨hnot_cont τ₀ hτ₀, fun hd ↦ hnot_cont τ₀ hτ₀ hd.continuousAt⟩
  have hderiv_all : ∀ τ₀ : ℝ, deriv f τ₀ = 0 := by
    intro τ₀
    by_cases hmem : τ₀ ∈ ({1 / 5, 1 / 2, 4 / 5} : Set ℝ)
    · exact deriv_zero_of_not_differentiableAt (hnot_jump τ₀ hmem).2
    · exact (hderiv τ₀ hmem).deriv
  exact ⟨hderiv, hnot_jump, hderiv_all, fun _ _ h ↦ maxEigenvalue_thresholdGraph_anti _ h⟩

private lemma metrics_lt_of_graph_lt {G₁ G₂ : SimpleGraph (Fin 3)} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₂ < G₁) :
    (∀ m : ℕ, 1 ≤ m → walkCountSum G₂ m < walkCountSum G₁ m) ∧
    (∀ β : ℝ, 0 < β → totalCommunicability G₂ β < totalCommunicability G₁ β) ∧
    (∀ β : ℝ, 0 < β → meanCommunicability G₂ β < meanCommunicability G₁ β) ∧
    (∀ β : ℝ, 0 < β → meanDiagonalCommunicability G₂ β < meanDiagonalCommunicability G₁ β) :=
  ⟨fun _ hm ↦ walkCountSum_strictMono_graph h hm,
   fun _ hβ ↦ totalCommunicability_strictMono_graph h hβ,
   fun _ hβ ↦ meanCommunicability_strictMono_graph h hβ,
   fun _ hβ ↦ meanDiagonalCommunicability_strictMono_graph h hβ⟩

private lemma thresholdGraph_threeVertex_lt_top {τ₀ τ : ℝ} (hτ₀ : τ₀ < 1 / 5) (hτ : 1 / 5 ≤ τ) :
    thresholdGraph threeVertexCorr τ < thresholdGraph threeVertexCorr τ₀ := by
  rw [threeVertexCorr_eq_top hτ₀]
  refine lt_iff_le_and_ne.mpr ⟨le_top, fun heq ↦ ?_⟩
  have hadj : (thresholdGraph threeVertexCorr τ).Adj 0 2 := by rw [heq]; decide
  exact threeVertexCorr_not_adj_02 hτ hadj

private lemma thresholdGraph_threeVertex_lt_half {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ < 1 / 2)
    (hτ₂ : 1 / 2 ≤ τ₂) :
    thresholdGraph threeVertexCorr τ₂ < thresholdGraph threeVertexCorr τ₁ := by
  refine lt_iff_le_and_ne.mpr ⟨thresholdGraph_anti threeVertexCorr (by linarith), fun heq ↦ ?_⟩
  have hadj : (thresholdGraph threeVertexCorr τ₁).Adj 1 2 := threeVertexCorr_adj_12 hτ₁
  rw [← heq] at hadj
  exact threeVertexCorr_not_adj_2_of_ge_half hτ₂ 1 hadj.symm

private lemma thresholdGraphGe_threeVertex_lt_top {τ₀ τ : ℝ} (hτ₀ : τ₀ ≤ 1 / 5)
    (hτ : 1 / 5 < τ) :
    thresholdGraphGe threeVertexCorr τ < thresholdGraphGe threeVertexCorr τ₀ := by
  rw [threeVertexCorr_ge_eq_top hτ₀]
  refine lt_iff_le_and_ne.mpr ⟨le_top, fun heq ↦ ?_⟩
  have hadj : (thresholdGraphGe threeVertexCorr τ).Adj 0 2 := by rw [heq]; decide
  exact threeVertexCorr_ge_not_adj_02 hτ hadj

private lemma thresholdGraphGe_threeVertex_lt_half {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≤ 1 / 2)
    (hτ₂ : 1 / 2 < τ₂) :
    thresholdGraphGe threeVertexCorr τ₂ < thresholdGraphGe threeVertexCorr τ₁ := by
  refine lt_iff_le_and_ne.mpr ⟨thresholdGraphGe_anti threeVertexCorr (by linarith), fun heq ↦ ?_⟩
  have hadj : (thresholdGraphGe threeVertexCorr τ₁).Adj 1 2 := threeVertexCorr_ge_adj_12 hτ₁
  rw [← heq] at hadj
  exact threeVertexCorr_ge_not_adj_2_of_gt_half hτ₂ 1 hadj.symm

/-- **Standing-hypothesis Case-2 disproof of Section 3.1.3 Conjecture 1
(`\label{conj:critical}`, `main.tex:550-558`) and Appendix B (`\label{app:spectral_support}`,
`main.tex:1472-1589`, `arXiv:2512.00315v3`):**
On `threeVertexCorr`:
1. Standing hypotheses hold: `threeVertexCorr` is symmetric, unit-diagonal, entrywise in `[0, 1]`,
   and strictly positive definite (and realized by `threeVertexTimeSeries` and invariant under
   $600\,\mathrm{m}$ and $800\,\mathrm{m}$ pruning);
2. Giant-component percolation transitions occur at $\tau_c = 1/2$ for both strict `thresholdGraph`
   ($L(\tau) = 3$ for $\tau < 1/2$, $L(\tau) \le 2$ for $\tau \ge 1/2$) and Appendix A.2 non-strict
   `thresholdGraphGe` ($L(\tau) = 3$ for $\tau \le 1/2$, $L(\tau) \le 2$ for $\tau > 1/2$);
3. For both strict `thresholdGraph` (across $\tau_0 < 1/5 \le \tau$ and across
   $1/5 \le \tau_1 < 1/2 \le \tau_2$) and non-strict `thresholdGraphGe` (across
   $\tau_0 \le 1/5 < \tau$ and across $1/5 < \tau_1 \le 1/2 < \tau_2$), $S_m(\tau)$ ($m \ge 1$),
   $T(\tau, \beta)$ ($\beta > 0$), $\bar{C}(\tau, \beta)$ ($\beta > 0$), and
   $\bar{C}_{\mathrm{diag}}(\tau, \beta) = \frac{1}{|V|^2}\sum_k e^{\beta \lambda_k(\tau)}$
   ($\beta > 0$) all strictly decrease; and
4. Neither $S_m$, $T$, $\bar{C}$, nor $\bar{C}_{\mathrm{diag}}$ attains a global maximum on
   $[0, 1]$ at any $\tau^* \ge 1/5$ under strict `thresholdGraph` (including $\tau_c = 1/2$) or at
   any $\tau^* > 1/5$ under Appendix A.2 non-strict `thresholdGraphGe` (including $\tau_c = 1/2$).
-/
theorem conjecture1_critical_maximization_disproof :
    (∀ i j, threeVertexCorr i j = threeVertexCorr j i) ∧
      (∀ i, threeVertexCorr i i = 1) ∧
      (∀ i j, threeVertexCorr i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (threeVertexCorr *ᵥ x)) ∧
      (∀ τ : ℝ, τ < 1 / 2 → giantComponentSize (thresholdGraph threeVertexCorr τ) = 3) ∧
      (∀ τ : ℝ, 1 / 2 ≤ τ → giantComponentSize (thresholdGraph threeVertexCorr τ) ≤ 2) ∧
      (∀ τ : ℝ, τ ≤ 1 / 2 → giantComponentSize (thresholdGraphGe threeVertexCorr τ) = 3) ∧
      (∀ τ : ℝ, 1 / 2 < τ → giantComponentSize (thresholdGraphGe threeVertexCorr τ) ≤ 2) ∧
      (∀ [∀ τ, DecidableRel (thresholdGraph threeVertexCorr τ).Adj],
        (∀ {τ₀ τ : ℝ}, τ₀ < 1 / 5 → 1 / 5 ≤ τ →
          (∀ m : ℕ, 1 ≤ m →
            walkCountSum (thresholdGraph threeVertexCorr τ) m <
              walkCountSum (thresholdGraph threeVertexCorr τ₀) m) ∧
          (∀ β : ℝ, 0 < β →
            totalCommunicability (thresholdGraph threeVertexCorr τ) β <
              totalCommunicability (thresholdGraph threeVertexCorr τ₀) β) ∧
          (∀ β : ℝ, 0 < β →
            meanCommunicability (thresholdGraph threeVertexCorr τ) β <
              meanCommunicability (thresholdGraph threeVertexCorr τ₀) β) ∧
          (∀ β : ℝ, 0 < β →
            meanDiagonalCommunicability (thresholdGraph threeVertexCorr τ) β <
              meanDiagonalCommunicability (thresholdGraph threeVertexCorr τ₀) β)) ∧
        (∀ {τ₁ τ₂ : ℝ}, 1 / 5 ≤ τ₁ → τ₁ < 1 / 2 → 1 / 2 ≤ τ₂ →
          (∀ m : ℕ, 1 ≤ m →
            walkCountSum (thresholdGraph threeVertexCorr τ₂) m <
              walkCountSum (thresholdGraph threeVertexCorr τ₁) m) ∧
          (∀ β : ℝ, 0 < β →
            totalCommunicability (thresholdGraph threeVertexCorr τ₂) β <
              totalCommunicability (thresholdGraph threeVertexCorr τ₁) β) ∧
          (∀ β : ℝ, 0 < β →
            meanCommunicability (thresholdGraph threeVertexCorr τ₂) β <
              meanCommunicability (thresholdGraph threeVertexCorr τ₁) β) ∧
          (∀ β : ℝ, 0 < β →
            meanDiagonalCommunicability (thresholdGraph threeVertexCorr τ₂) β <
              meanDiagonalCommunicability (thresholdGraph threeVertexCorr τ₁) β)) ∧
        (∀ m : ℕ, 1 ≤ m → ¬ ∃ τStar ∈ Set.Ici (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          walkCountSum (thresholdGraph threeVertexCorr s) m ≤
            walkCountSum (thresholdGraph threeVertexCorr τStar) m) ∧
        (∀ β : ℝ, 0 < β → ¬ ∃ τStar ∈ Set.Ici (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          totalCommunicability (thresholdGraph threeVertexCorr s) β ≤
            totalCommunicability (thresholdGraph threeVertexCorr τStar) β) ∧
        (∀ β : ℝ, 0 < β → ¬ ∃ τStar ∈ Set.Ici (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          meanCommunicability (thresholdGraph threeVertexCorr s) β ≤
            meanCommunicability (thresholdGraph threeVertexCorr τStar) β) ∧
        (∀ β : ℝ, 0 < β → ¬ ∃ τStar ∈ Set.Ici (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          meanDiagonalCommunicability (thresholdGraph threeVertexCorr s) β ≤
            meanDiagonalCommunicability (thresholdGraph threeVertexCorr τStar) β)) ∧
      (∀ [∀ τ, DecidableRel (thresholdGraphGe threeVertexCorr τ).Adj],
        (∀ {τ₀ τ : ℝ}, τ₀ ≤ 1 / 5 → 1 / 5 < τ →
          (∀ m : ℕ, 1 ≤ m →
            walkCountSum (thresholdGraphGe threeVertexCorr τ) m <
              walkCountSum (thresholdGraphGe threeVertexCorr τ₀) m) ∧
          (∀ β : ℝ, 0 < β →
            totalCommunicability (thresholdGraphGe threeVertexCorr τ) β <
              totalCommunicability (thresholdGraphGe threeVertexCorr τ₀) β) ∧
          (∀ β : ℝ, 0 < β →
            meanCommunicability (thresholdGraphGe threeVertexCorr τ) β <
              meanCommunicability (thresholdGraphGe threeVertexCorr τ₀) β) ∧
          (∀ β : ℝ, 0 < β →
            meanDiagonalCommunicability (thresholdGraphGe threeVertexCorr τ) β <
              meanDiagonalCommunicability (thresholdGraphGe threeVertexCorr τ₀) β)) ∧
        (∀ {τ₁ τ₂ : ℝ}, 1 / 5 < τ₁ → τ₁ ≤ 1 / 2 → 1 / 2 < τ₂ →
          (∀ m : ℕ, 1 ≤ m →
            walkCountSum (thresholdGraphGe threeVertexCorr τ₂) m <
              walkCountSum (thresholdGraphGe threeVertexCorr τ₁) m) ∧
          (∀ β : ℝ, 0 < β →
            totalCommunicability (thresholdGraphGe threeVertexCorr τ₂) β <
              totalCommunicability (thresholdGraphGe threeVertexCorr τ₁) β) ∧
          (∀ β : ℝ, 0 < β →
            meanCommunicability (thresholdGraphGe threeVertexCorr τ₂) β <
              meanCommunicability (thresholdGraphGe threeVertexCorr τ₁) β) ∧
          (∀ β : ℝ, 0 < β →
            meanDiagonalCommunicability (thresholdGraphGe threeVertexCorr τ₂) β <
              meanDiagonalCommunicability (thresholdGraphGe threeVertexCorr τ₁) β)) ∧
        (∀ m : ℕ, 1 ≤ m → ¬ ∃ τStar ∈ Set.Ioi (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          walkCountSum (thresholdGraphGe threeVertexCorr s) m ≤
            walkCountSum (thresholdGraphGe threeVertexCorr τStar) m) ∧
        (∀ β : ℝ, 0 < β → ¬ ∃ τStar ∈ Set.Ioi (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          totalCommunicability (thresholdGraphGe threeVertexCorr s) β ≤
            totalCommunicability (thresholdGraphGe threeVertexCorr τStar) β) ∧
        (∀ β : ℝ, 0 < β → ¬ ∃ τStar ∈ Set.Ioi (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          meanCommunicability (thresholdGraphGe threeVertexCorr s) β ≤
            meanCommunicability (thresholdGraphGe threeVertexCorr τStar) β) ∧
        (∀ β : ℝ, 0 < β → ¬ ∃ τStar ∈ Set.Ioi (1 / 5 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          meanDiagonalCommunicability (thresholdGraphGe threeVertexCorr s) β ≤
            meanDiagonalCommunicability (thresholdGraphGe threeVertexCorr τStar) β)) := by
  refine ⟨threeVertexCorr_symm, threeVertexCorr_diag, threeVertexCorr_mem_Icc,
    threeVertexCorr_posDef,
    fun τ hτ ↦ threeVertexCorr_giantComponentSize_lt_half hτ,
    fun τ hτ ↦ threeVertexCorr_giantComponentSize_ge_half hτ,
    fun τ hτ ↦ threeVertexCorr_thresholdGraphGe_giantComponentSize_le_half hτ,
    fun τ hτ ↦ threeVertexCorr_thresholdGraphGe_giantComponentSize_gt_half hτ, ?_, ?_⟩
  · intro _
    refine ⟨fun hτ₀ hτ ↦ metrics_lt_of_graph_lt (thresholdGraph_threeVertex_lt_top hτ₀ hτ),
      fun _ hτ₁ hτ₂ ↦ metrics_lt_of_graph_lt (thresholdGraph_threeVertex_lt_half hτ₁ hτ₂),
      ?_, ?_, ?_, ?_⟩
    · rintro m hm ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraph_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).1 m hm
      linarith
    · rintro β hβ ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraph_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).2.1 β hβ
      linarith
    · rintro β hβ ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraph_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).2.2.1 β hβ
      linarith
    · rintro β hβ ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraph_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).2.2.2 β hβ
      linarith
  · intro _
    refine ⟨fun hτ₀ hτ ↦ metrics_lt_of_graph_lt (thresholdGraphGe_threeVertex_lt_top hτ₀ hτ),
      fun _ hτ₁ hτ₂ ↦ metrics_lt_of_graph_lt (thresholdGraphGe_threeVertex_lt_half hτ₁ hτ₂),
      ?_, ?_, ?_, ?_⟩
    · rintro m hm ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraphGe_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).1 m hm
      linarith
    · rintro β hβ ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraphGe_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).2.1 β hβ
      linarith
    · rintro β hβ ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraphGe_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).2.2.1 β hβ
      linarith
    · rintro β hβ ⟨τStar, hτStar, hmax⟩
      have hle := hmax 0 ⟨le_rfl, zero_le_one⟩
      have hlt := (metrics_lt_of_graph_lt
        (thresholdGraphGe_threeVertex_lt_top (τ₀ := 0) (by norm_num) hτStar)).2.2.2 β hβ
      linarith

/-- Unconditional non-degenerate standing-hypothesis witness for Section 2.1 (`main.tex:278-332`),
Section 3.1.3 (`main.tex:548-589`), and Appendix A.2 (`main.tex:1394-1433`, specifically
`main.tex:1412-1415`) on `threeVertexCorr` with metric street-centroid positions `![0, 350, 700]`
(in meters) and spatial pruning cutoffs `recifeSpatialPruningRadius = 600` and
`recifeExpandedSpatialPruningRadius = 800`:
- `threeVertexCorr` is symmetric, unit-diagonal, entrywise in `[0, 1]`, and strictly positive
  definite;
- `dist` is a symmetric nonnegative metric with `dist i i = 0`;
- at $\tau = 2/5$ and $d_{\max} = 600$, the spatially pruned graph `G` has giant component size
  `3` (connected along $0 - 1 - 2$), at least one edge, $\lambda_{\max}(G) \ge 4/3$, strictly
  larger mean communicability than its trace formula at $\beta = 1$, and satisfies the spectral
  upper bound $\bar{C}(G, 1) \le e^{\lambda_{\max}(G)} / 3$;
- at $\tau = 1/10$, $600\,\mathrm{m}$ spatial pruning strictly removes the $700\,\mathrm{m}$ edge
  $(0, 2)$ relative to both the unpruned threshold graph and the $800\,\mathrm{m}$ expanded cutoff
  ($600\,\mathrm{m} < 800\,\mathrm{m}$ densification witness). -/
theorem threshold_spectral_nonvacuity :
    let pos : Fin 3 → ℝ := ![0, 350, 700]
    let dist : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pos i - pos j|
    let G := spatiallyPrunedThresholdGraph threeVertexCorr dist (2 / 5) recifeSpatialPruningRadius
    (∀ i j, threeVertexCorr i j = threeVertexCorr j i) ∧
      (∀ i, threeVertexCorr i i = 1) ∧
      (∀ i j, threeVertexCorr i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (threeVertexCorr *ᵥ x)) ∧
      (∀ i j, dist i j = dist j i) ∧
      (∀ i, dist i i = 0) ∧
      (∀ i j k, dist i k ≤ dist i j + dist j k) ∧
      giantComponentSize G = 3 ∧
      (∃ u v, G.Adj u v) ∧
      (∀ [DecidableRel G.Adj],
        (4 / 3 : ℝ) ≤ maxEigenvalue G ∧
        meanDiagonalCommunicability G 1 < meanCommunicability G 1 ∧
        meanCommunicability G 1 ≤ Real.exp (1 * maxEigenvalue G) / 3) ∧
      spatiallyPrunedThresholdGraph threeVertexCorr dist (1 / 10) recifeSpatialPruningRadius <
        thresholdGraph threeVertexCorr (1 / 10) ∧
      spatiallyPrunedThresholdGraph threeVertexCorr dist (1 / 10) recifeSpatialPruningRadius <
        spatiallyPrunedThresholdGraph threeVertexCorr dist (1 / 10)
          recifeExpandedSpatialPruningRadius := by
  dsimp only
  let pos : Fin 3 → ℝ := ![0, 350, 700]
  let dist : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pos i - pos j|
  let G := spatiallyPrunedThresholdGraph threeVertexCorr dist (2 / 5) recifeSpatialPruningRadius
  have hdist_symm : ∀ i j, dist i j = dist j i := fun i j ↦ abs_sub_comm (pos i) (pos j)
  have hdist_diag : ∀ i, dist i i = 0 := fun i ↦ by simp [dist]
  have hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k :=
    fun i j k ↦ abs_sub_le (pos i) (pos j) (pos k)
  have hG01 : G.Adj 0 1 := by
    rw [spatiallyPrunedThresholdGraph_adj_iff]
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · rw [threeVertexCorr_01]; norm_num
    · rw [threeVertexCorr_10]; norm_num
    · simp only [dist, pos, recifeSpatialPruningRadius_def]; norm_num
    · simp only [dist, pos, recifeSpatialPruningRadius_def]; norm_num
  have hG12 : G.Adj 1 2 := by
    rw [spatiallyPrunedThresholdGraph_adj_iff]
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · rw [threeVertexCorr_12]; norm_num
    · rw [threeVertexCorr_21]; norm_num
    · simp only [dist, pos, recifeSpatialPruningRadius_def]; norm_num
    · simp only [dist, pos, recifeSpatialPruningRadius_def]; norm_num
  have hG_conn : G.Connected := connected_fin3_of_adj_01_12 hG01 hG12
  have hgiant : giantComponentSize G = 3 := by
    change G.giantComponentSize = Fintype.card (Fin 3)
    rw [SimpleGraph.giantComponentSize_eq_card_iff_connected]
    exact hG_conn
  have hpruned_lt :
      spatiallyPrunedThresholdGraph threeVertexCorr dist (1 / 10) recifeSpatialPruningRadius <
        thresholdGraph threeVertexCorr (1 / 10) := by
    refine lt_iff_le_and_ne.mpr
      ⟨spatiallyPrunedThresholdGraph_le_thresholdGraph _ _ _ _, fun heq ↦ ?_⟩
    have hadj02 : (thresholdGraph threeVertexCorr (1 / 10)).Adj 0 2 :=
      threeVertexCorr_adj_02 (by norm_num)
    rw [← heq, spatiallyPrunedThresholdGraph_adj_iff] at hadj02
    have hdist02 := hadj02.2.2.2.1
    simp only [dist, pos, recifeSpatialPruningRadius_def] at hdist02
    norm_num at hdist02
  have h600_lt_800 :
      spatiallyPrunedThresholdGraph threeVertexCorr dist (1 / 10) recifeSpatialPruningRadius <
        spatiallyPrunedThresholdGraph threeVertexCorr dist (1 / 10)
          recifeExpandedSpatialPruningRadius := by
    refine lt_iff_le_and_ne.mpr
      ⟨spatiallyPrunedThresholdGraph_600_le_800 _ _ _, fun heq ↦ ?_⟩
    have hadj02 :
        (spatiallyPrunedThresholdGraph threeVertexCorr dist (1 / 10)
          recifeExpandedSpatialPruningRadius).Adj 0 2 := by
      rw [spatiallyPrunedThresholdGraph_adj_iff]
      refine ⟨by decide, ?_, ?_, ?_, ?_⟩
      · rw [threeVertexCorr_02]; norm_num
      · rw [threeVertexCorr_20]; norm_num
      · simp only [dist, pos, recifeExpandedSpatialPruningRadius_def]; norm_num
      · simp only [dist, pos, recifeExpandedSpatialPruningRadius_def]; norm_num
    rw [← heq, spatiallyPrunedThresholdGraph_adj_iff] at hadj02
    have hdist02 := hadj02.2.2.2.1
    simp only [dist, pos, recifeSpatialPruningRadius_def] at hdist02
    norm_num at hdist02
  refine ⟨threeVertexCorr_symm, threeVertexCorr_diag, threeVertexCorr_mem_Icc,
    threeVertexCorr_posDef, hdist_symm, hdist_diag, hdist_tri, hgiant, ⟨0, 1, hG01⟩,
    fun [DecidableRel G.Adj] ↦ ?_, hpruned_lt, h600_lt_800⟩
  have hGe : G = thresholdGraph threeVertexCorr (2 / 5) := by
    ext i j
    change (spatiallyPrunedThresholdGraph threeVertexCorr dist (2 / 5)
      recifeSpatialPruningRadius).Adj i j ↔ (thresholdGraph threeVertexCorr (2 / 5)).Adj i j
    rw [spatiallyPrunedThresholdGraph_adj_iff, thresholdGraph_adj_iff]
    fin_cases i <;> fin_cases j <;>
      simp only [threeVertexCorr_apply, dist, pos, recifeSpatialPruningRadius_def] <;> norm_num
  have hGeig : (4 / 3 : ℝ) ≤ maxEigenvalue G := by
    let _inst : DecidableRel (thresholdGraph threeVertexCorr (2 / 5)).Adj :=
      fun i j ↦ decidable_of_iff (G.Adj i j) (by rw [hGe])
    have hval := threeVertexCorr_maxEigenvalue_ge_four_thirds (2 / 5) (by norm_num)
    convert hval using 2
  have hdiag_lt : meanDiagonalCommunicability G 1 < meanCommunicability G 1 :=
    meanDiagonalCommunicability_lt_meanCommunicability G ⟨0, 1, hG01⟩ zero_lt_one
  have hspec_ub : meanCommunicability G 1 ≤ Real.exp (1 * maxEigenvalue G) / 3 := by
    have hle := G.meanCommunicability_le_exp_maxEigenvalue (β := 1) zero_le_one
    simpa [Fintype.card_fin] using hle
  exact ⟨hGeig, hdiag_lt, hspec_ub⟩

end ThreeVertexDisproofsAndWitness

end Papers.arxiv_2512_00315
