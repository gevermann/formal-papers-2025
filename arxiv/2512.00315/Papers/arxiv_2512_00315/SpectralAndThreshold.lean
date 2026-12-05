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

public import Papers.arxiv_2512_00315.Communicability
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Spectral Representation and Threshold Monotonicity of Mean Communicability

Formalization of strict and non-strict thresholded correlation graphs (Section 2.1 and Appendix
A.2), the spectral representation of mean communicability $\bar{C}(\tau)$ (Section 3.1.2, Eq. (3)
and Lemma 2 `\label{lem:spectral}`), and threshold antitonicity results related to Conjecture 1
(Section 3.1.3, and Appendix B) of dos
Santos, Ricardo, and de Melo (`arXiv:2512.00315v3`).

## Main declarations

- `Papers.arxiv_2512_00315.thresholdGraph`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraph`,
  `Papers.arxiv_2512_00315.recifeSpatialPruningRadius`, and
  `Papers.arxiv_2512_00315.recifeExpandedSpatialPruningRadius`: strict ($\rho > \tau$)
  correlation-thresholded simple graphs $G_\tau$ and $600\,\mathrm{m}$/$800\,\mathrm{m}$ spatially
  pruned correlation graphs (Section 2.1, Appendix A.2), together with `_adj_iff`/`_def` APIs,
  invariance under small distances (`spatiallyPrunedThresholdGraph_eq_thresholdGraph_of_dist_lt`),
  and the $600\,\mathrm{m} \le 800\,\mathrm{m}$ inclusion
  `spatiallyPrunedThresholdGraph_600_le_800`.
- `Papers.arxiv_2512_00315.thresholdGraphGe` and
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraphGe`: non-strict ($\rho \ge \tau$)
  thresholded and spatially pruned correlation graphs (Appendix A.2), including `_adj_iff` APIs,
  antitonicity in $\tau$, monotonicity in $d_{\max}$, top/bottom regimes, coincidence with the
  strict graph off threshold crossings (`thresholdGraphGe_eq_thresholdGraph_of_ne`), and the
  $600\,\mathrm{m} \le 800\,\mathrm{m}$ inclusion
  `spatiallyPrunedThresholdGraphGe_600_le_800`.
- `Papers.arxiv_2512_00315.meanCommunicability`,
  `Papers.arxiv_2512_00315.meanDiagonalCommunicability`,
  `Papers.arxiv_2512_00315.maxEigenvalue`, and
  `Papers.arxiv_2512_00315.giantComponentSize`: normalized mean communicability, mean return
  (spectral trace) communicability, largest adjacency eigenvalue $\lambda_{\max}$, and
  giant-component size $L(\tau)$, reused from
  `PaperLib.Combinatorics.SpectralGraph.Communicability`, together with monotonicity and strict
  monotonicity of `meanDiagonalCommunicability` under subgraph inclusion.
- `Papers.arxiv_2512_00315.meanDiagonalCommunicability_eq_sum_exp_eigenvalues` and
  `Papers.arxiv_2512_00315.meanCommunicability_eq_spectral_quadratic`: exact spectral
  identities repairing Section 3.1.2, Eq. (3) and Lemma 2.
- `Papers.arxiv_2512_00315.walkCountSum_thresholdGraph_anti`,
  `Papers.arxiv_2512_00315.totalCommunicability_thresholdGraph_anti`,
  `Papers.arxiv_2512_00315.meanCommunicability_thresholdGraph_anti`,
  `Papers.arxiv_2512_00315.meanDiagonalCommunicability_thresholdGraph_anti`,
  `Papers.arxiv_2512_00315.maxEigenvalue_thresholdGraph_anti`,
  `Papers.arxiv_2512_00315.giantComponentSize_thresholdGraph_anti`,
  `Papers.arxiv_2512_00315.hasDerivAt_eigenvalues_thresholdGraph_zero`, and
  `Papers.arxiv_2512_00315.hasDerivAt_maxEigenvalue_thresholdGraph_zero` (plus their
  `thresholdGraphGe` and `spatiallyPrunedThresholdGraph` counterparts and
  `meanCommunicability_spatiallyPruned_600_le_800`): antitonicity in $\tau$, left-endpoint
  maximization, $600\,\mathrm{m}$ vs. $800\,\mathrm{m}$ monotonicity, and piecewise-constant zero
  derivative away from threshold crossings.
- `Papers.arxiv_2512_00315.threeVertexCorr`: concrete positive-definite $3\times 3$
  correlation matrix used for threshold counterexamples and non-vacuity witnesses, with
  `threeVertexCorr_apply`.

## Source correspondence

- `arXiv:2512.00315v3` (`main.tex`):
  - Section 2.1 (`main.tex:278-332`): strict correlation threshold ($\rho > \tau$) and spatial
    pruning $< 600\,\mathrm{m}$ (`recifeSpatialPruningRadius`).
  - Section 3.1.2 (`main.tex:511-545`): Eq. (3) (`main.tex:517-520`) and Lemma 2
    (`\label{lem:spectral}`, `main.tex:522-541`).
  - Section 3.1.3 (`main.tex:548-589`) and Appendix B (`\label{app:spectral_support}`,
    `main.tex:1472-1589`): Conjecture 1 (`\label{conj:critical}`, `main.tex:550-558`).
  - Appendix A.2 (`main.tex:1394-1433`): non-strict correlation threshold ($\rho \ge \tau$,
    specifically $\rho \ge 0.4$) and spatial cutoffs $< 600\,\mathrm{m}$ and $< 800\,\mathrm{m}$
    (`recifeExpandedSpatialPruningRadius`).

## Formalization notes

- **Lemma 2 (`\label{lem:spectral}`, `main.tex:522-541`)**: The proof identifies the all-pairs sum
  $\sum_{i,j} (e^{\beta A_\tau})_{ij} = \mathbf{1}^\top e^{\beta A_\tau} \mathbf{1}$ with the
  matrix trace $\mathrm{tr}(e^{\beta A_\tau}) = \sum_k e^{\beta \lambda_k(\tau)}$. The trace
  formula equals $\sum_i C_{ii}(\beta)$ (`meanDiagonalCommunicability_eq_sum_exp_eigenvalues`),
  whereas $\bar{C}(\tau)$ weights $e^{\beta \lambda_k}$ by $(\sum_i u_k(i))^2 / |V|^2$ for an
  orthonormal eigenbasis $\{u_k\}$ (`meanCommunicability_eq_spectral_quadratic`).
- **Conjecture 1 (`\label{conj:critical}`, `main.tex:550-558`) & Appendix B
  (`\label{app:spectral_support}`, `main.tex:1472-1589`)**: Under both strict ($\rho > \tau$) and
  non-strict ($\rho \ge \tau$) correlation thresholding (and under spatial pruning), $G_\tau$ is
  antitone in $\tau$, so $S_m(\tau)$, $T(\tau)$, $\bar{C}(\tau)$,
  $\bar{C}_{\mathrm{diag}}(\tau)$, $\lambda_{\max}(\tau)$, and $L(\tau)$ are monotonically
  non-increasing in $\tau$, with $\bar{C}(\tau)$ and $\bar{C}_{\mathrm{diag}}(\tau)$ attaining
  their global maxima at the leftmost threshold $\tau_{\min}$ (and strictly decreasing whenever an
  edge is dropped for $\beta > 0$) rather than at an interior percolation threshold; moreover,
  $\lambda_k(\tau)$ and $\lambda_{\max}(\tau)$ are locally constant with derivative $0$ off the
  finite set of pairwise correlation thresholds.
-/

public section

namespace Papers.arxiv_2512_00315

open scoped Matrix

section ThresholdGraphs

variable {V : Type*}

/-- Thresholded correlation graph $G_\tau$ on vertex set `V` (Section 2.1, `main.tex:278-332`):
two distinct vertices `i` and `j` are adjacent iff their pairwise correlation exceeds $\tau$
($\rho_{ij} > \tau$). Symmetrized so that `SimpleGraph` symmetry holds unconditionally, and
equivalent to `i ≠ j ∧ τ < ρ i j` whenever `ρ` is symmetric. -/
@[expose] def thresholdGraph (ρ : V → V → ℝ) (τ : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ τ < ρ i j ∧ τ < ρ j i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization for `thresholdGraph`. -/
theorem thresholdGraph_adj_iff (ρ : V → V → ℝ) (τ : ℝ) (i j : V) :
    (thresholdGraph ρ τ).Adj i j ↔ i ≠ j ∧ τ < ρ i j ∧ τ < ρ j i :=
  Iff.rfl

/-- Adjacency characterization for `thresholdGraph` when the correlation matrix `ρ` is
symmetric. -/
@[simp]
theorem thresholdGraph_adj_iff_of_symm {ρ : V → V → ℝ} (hρ : ∀ i j, ρ i j = ρ j i)
    (τ : ℝ) (i j : V) :
    (thresholdGraph ρ τ).Adj i j ↔ i ≠ j ∧ τ < ρ i j := by
  simp only [thresholdGraph, hρ j i, and_self]

/-- Spatially pruned thresholded correlation graph (Section 2.1, `main.tex:321-326`): edges
require both correlation strictly above $\tau$ and pairwise distance strictly below `dMax`
(e.g. `600` meters). -/
@[expose] def spatiallyPrunedThresholdGraph (ρ dist : V → V → ℝ) (τ dMax : ℝ) :
    SimpleGraph V where
  Adj i j := i ≠ j ∧ τ < ρ i j ∧ τ < ρ j i ∧ dist i j < dMax ∧ dist j i < dMax
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization for `spatiallyPrunedThresholdGraph`. -/
theorem spatiallyPrunedThresholdGraph_adj_iff (ρ dist : V → V → ℝ) (τ dMax : ℝ) (i j : V) :
    (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj i j ↔
      i ≠ j ∧ τ < ρ i j ∧ τ < ρ j i ∧ dist i j < dMax ∧ dist j i < dMax :=
  Iff.rfl

/-- Adjacency characterization for `spatiallyPrunedThresholdGraph` when `ρ` and `dist` are
symmetric. -/
@[simp]
theorem spatiallyPrunedThresholdGraph_adj_iff_of_symm {ρ dist : V → V → ℝ}
    (hρ : ∀ i j, ρ i j = ρ j i) (hdist : ∀ i j, dist i j = dist j i)
    (τ dMax : ℝ) (i j : V) :
    (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj i j ↔
      i ≠ j ∧ τ < ρ i j ∧ dist i j < dMax := by
  simp only [spatiallyPrunedThresholdGraph, hρ j i, hdist j i]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.1, h.2.2, h.2.2⟩⟩

/-- Recife spatial pruning radius of `600` meters (approximately three times the typical flight
range of *Aedes aegypti*, Section 2.1, `main.tex:321-326`, and Appendix A.2,
`main.tex:1394-1433`). -/
@[expose] def recifeSpatialPruningRadius : ℝ := 600

/-- Definitional unfolding of `recifeSpatialPruningRadius`. -/
theorem recifeSpatialPruningRadius_def : recifeSpatialPruningRadius = 600 := rfl

/-- Recife expanded meso-urban spatial pruning radius of `800` meters (Appendix A.2,
`main.tex:1394-1433`). -/
@[expose] def recifeExpandedSpatialPruningRadius : ℝ := 800

/-- Definitional unfolding of `recifeExpandedSpatialPruningRadius`. -/
theorem recifeExpandedSpatialPruningRadius_def : recifeExpandedSpatialPruningRadius = 800 := rfl

/-- The primary `600` m spatial cutoff is at most the expanded `800` m cutoff. -/
theorem recifeSpatialPruningRadius_le_expanded :
    recifeSpatialPruningRadius ≤ recifeExpandedSpatialPruningRadius := by
  rw [recifeSpatialPruningRadius_def, recifeExpandedSpatialPruningRadius_def]
  norm_num

/-- Spatial distance pruning produces a spanning subgraph of the unpruned threshold graph. -/
theorem spatiallyPrunedThresholdGraph_le_thresholdGraph (ρ dist : V → V → ℝ) (τ dMax : ℝ) :
    spatiallyPrunedThresholdGraph ρ dist τ dMax ≤ thresholdGraph ρ τ := by
  intro i j h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Raising the correlation threshold removes edges: if $\tau_1 \le \tau_2$, then
$G_{\tau_2} \le G_{\tau_1}$. -/
theorem thresholdGraph_anti (ρ : V → V → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    thresholdGraph ρ τ₂ ≤ thresholdGraph ρ τ₁ := by
  intro i j h
  exact ⟨h.1, lt_of_le_of_lt hτ h.2.1, lt_of_le_of_lt hτ h.2.2⟩

/-- Raising the correlation threshold removes edges in the spatially pruned graph: if
$\tau_1 \le \tau_2$, then `spatiallyPrunedThresholdGraph` at $\tau_2$ is a subgraph of that at
$\tau_1$. -/
theorem spatiallyPrunedThresholdGraph_anti_tau (ρ dist : V → V → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (dMax : ℝ) :
    spatiallyPrunedThresholdGraph ρ dist τ₂ dMax ≤
      spatiallyPrunedThresholdGraph ρ dist τ₁ dMax := by
  intro i j h
  exact ⟨h.1, lt_of_le_of_lt hτ h.2.1, lt_of_le_of_lt hτ h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Increasing the spatial pruning radius `dMax` adds edges: if $d_1 \le d_2$, then
`spatiallyPrunedThresholdGraph` at $d_1$ is a subgraph of that at $d_2$. -/
theorem spatiallyPrunedThresholdGraph_mono_dMax (ρ dist : V → V → ℝ) (τ : ℝ) {d₁ d₂ : ℝ}
    (hd : d₁ ≤ d₂) :
    spatiallyPrunedThresholdGraph ρ dist τ d₁ ≤ spatiallyPrunedThresholdGraph ρ dist τ d₂ := by
  intro i j h
  exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2.1 hd, lt_of_lt_of_le h.2.2.2.2 hd⟩

/-- For strict correlation thresholding, the `600` m pruned network is a spanning subgraph of
the `800` m pruned network (Appendix A.2, `main.tex:1394-1433`). -/
theorem spatiallyPrunedThresholdGraph_600_le_800 (ρ dist : V → V → ℝ) (τ : ℝ) :
    spatiallyPrunedThresholdGraph ρ dist τ recifeSpatialPruningRadius ≤
      spatiallyPrunedThresholdGraph ρ dist τ recifeExpandedSpatialPruningRadius :=
  spatiallyPrunedThresholdGraph_mono_dMax ρ dist τ recifeSpatialPruningRadius_le_expanded

/-- When every pair of distinct vertices lies strictly within `dMax`, spatial pruning leaves the
threshold graph unchanged. -/
theorem spatiallyPrunedThresholdGraph_eq_thresholdGraph_of_dist_lt {ρ dist : V → V → ℝ}
    {dMax : ℝ} (h : ∀ i j, i ≠ j → dist i j < dMax) (τ : ℝ) :
    spatiallyPrunedThresholdGraph ρ dist τ dMax = thresholdGraph ρ τ := by
  ext i j
  simp only [spatiallyPrunedThresholdGraph, thresholdGraph]
  exact ⟨fun h' ↦ ⟨h'.1, h'.2.1, h'.2.2.1⟩,
    fun h' ↦ ⟨h'.1, h'.2.1, h'.2.2, h i j h'.1, h j i h'.1.symm⟩⟩

/-- Above all off-diagonal correlations, the threshold graph is empty ($\bot$). -/
theorem thresholdGraph_eq_bot_of_ge {ρ : V → V → ℝ} {τ : ℝ}
    (h : ∀ i j, i ≠ j → ρ i j ≤ τ) :
    thresholdGraph ρ τ = ⊥ := by
  ext i j
  simp only [thresholdGraph, SimpleGraph.bot_adj, iff_false, not_and]
  intro hij hlt _
  exact not_lt_of_ge (h i j hij) hlt

/-- Below all off-diagonal correlations, the threshold graph is complete ($\top$). -/
theorem thresholdGraph_eq_top_of_lt {ρ : V → V → ℝ} {τ : ℝ}
    (h : ∀ i j, i ≠ j → τ < ρ i j) :
    thresholdGraph ρ τ = ⊤ := by
  ext i j
  simp only [thresholdGraph, SimpleGraph.top_adj]
  exact ⟨fun h' ↦ h'.1, fun hij ↦ ⟨hij, h i j hij, h j i hij.symm⟩⟩

/-- On a finite vertex set `V`, `thresholdGraph ρ τ` is locally constant in $\tau$ away from the
finite set of pairwise correlation values $\{\rho(i, j) \mid i \ne j\}$. -/
theorem exists_delta_thresholdGraph_eq [Finite V] (ρ : V → V → ℝ) {τ₀ : ℝ}
    (hτ₀ : ∀ i j, i ≠ j → ρ i j ≠ τ₀) :
    ∃ δ > 0, ∀ τ : ℝ, |τ - τ₀| < δ → thresholdGraph ρ τ = thresholdGraph ρ τ₀ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let offDiag : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
  by_cases hoff : offDiag.Nonempty
  · let gaps : Finset ℝ := offDiag.image fun p : V × V ↦ |ρ p.1 p.2 - τ₀|
    have hgaps : gaps.Nonempty := hoff.image _
    refine ⟨gaps.min' hgaps, ?_, ?_⟩
    · change 0 < gaps.min' hgaps
      rw [Finset.lt_min'_iff]
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      exact abs_pos.mpr (sub_ne_zero.mpr (hτ₀ p.1 p.2 hp.2))
    · intro τ hτ
      ext i j
      simp only [thresholdGraph]
      refine and_congr_right fun hij ↦ ?_
      have hpij : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hpji : (j, i) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
      have hd1 : |τ - τ₀| < |ρ i j - τ₀| :=
        lt_of_lt_of_le hτ (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpij))
      have hd2 : |τ - τ₀| < |ρ j i - τ₀| :=
        lt_of_lt_of_le hτ (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpji))
      rw [abs_lt] at hd1 hd2
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra hle
          have habs : |ρ i j - τ₀| = -(ρ i j - τ₀) :=
            abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hle))
          linarith
        · by_contra hle
          have habs : |ρ j i - τ₀| = -(ρ j i - τ₀) :=
            abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hle))
          linarith
      · rintro ⟨h1, h2⟩
        have habs1 : |ρ i j - τ₀| = ρ i j - τ₀ := abs_of_pos (sub_pos.mpr h1)
        have habs2 : |ρ j i - τ₀| = ρ j i - τ₀ := abs_of_pos (sub_pos.mpr h2)
        refine ⟨by linarith, by linarith⟩
  · refine ⟨1, zero_lt_one, fun τ _ ↦ ?_⟩
    ext i j
    simp only [thresholdGraph]
    refine ⟨fun h ↦ False.elim (hoff ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩),
      fun h ↦ False.elim (hoff ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩)⟩

/-- On a finite vertex set `V`, `spatiallyPrunedThresholdGraph ρ dist τ dMax` is locally constant
in $\tau$ away from $\{\rho(i, j) \mid i \ne j\}$. -/
theorem exists_delta_spatiallyPrunedThresholdGraph_eq [Finite V] (ρ dist : V → V → ℝ) {τ₀ : ℝ}
    (hτ₀ : ∀ i j, i ≠ j → ρ i j ≠ τ₀) (dMax : ℝ) :
    ∃ δ > 0, ∀ τ : ℝ, |τ - τ₀| < δ →
      spatiallyPrunedThresholdGraph ρ dist τ dMax =
        spatiallyPrunedThresholdGraph ρ dist τ₀ dMax := by
  obtain ⟨δ, hδpos, hconst⟩ := exists_delta_thresholdGraph_eq ρ hτ₀
  refine ⟨δ, hδpos, fun τ hτ ↦ ?_⟩
  ext i j
  have hadj : (thresholdGraph ρ τ).Adj i j ↔ (thresholdGraph ρ τ₀).Adj i j :=
    congr_arg (fun G : SimpleGraph V ↦ G.Adj i j) (hconst τ hτ) |> Iff.of_eq
  simpa [spatiallyPrunedThresholdGraph, thresholdGraph, and_assoc] using
    and_congr_left (fun _ ↦ hadj)

/-- Non-strict thresholded correlation graph (Appendix A.2, `main.tex:1394-1433`): two distinct
vertices `i` and `j` are adjacent iff their pairwise correlation satisfies $\rho_{ij} \ge \tau$
(in Appendix A.2, specifically $\rho \ge 0.4$). -/
@[expose] def thresholdGraphGe (ρ : V → V → ℝ) (τ : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ τ ≤ ρ i j ∧ τ ≤ ρ j i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization for `thresholdGraphGe`. -/
theorem thresholdGraphGe_adj_iff (ρ : V → V → ℝ) (τ : ℝ) (i j : V) :
    (thresholdGraphGe ρ τ).Adj i j ↔ i ≠ j ∧ τ ≤ ρ i j ∧ τ ≤ ρ j i :=
  Iff.rfl

/-- Adjacency characterization for `thresholdGraphGe` when the correlation matrix `ρ` is
symmetric. -/
@[simp]
theorem thresholdGraphGe_adj_iff_of_symm {ρ : V → V → ℝ} (hρ : ∀ i j, ρ i j = ρ j i)
    (τ : ℝ) (i j : V) :
    (thresholdGraphGe ρ τ).Adj i j ↔ i ≠ j ∧ τ ≤ ρ i j := by
  simp only [thresholdGraphGe, hρ j i, and_self]

/-- Strict correlation thresholding yields a spanning subgraph of non-strict thresholding at the
same level $\tau$. -/
theorem thresholdGraph_le_thresholdGraphGe (ρ : V → V → ℝ) (τ : ℝ) :
    thresholdGraph ρ τ ≤ thresholdGraphGe ρ τ := by
  intro i j h
  exact ⟨h.1, h.2.1.le, h.2.2.le⟩

/-- Raising the correlation threshold removes edges in `thresholdGraphGe`: if $\tau_1 \le \tau_2$,
then `thresholdGraphGe ρ τ₂ ≤ thresholdGraphGe ρ τ₁`. -/
theorem thresholdGraphGe_anti (ρ : V → V → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    thresholdGraphGe ρ τ₂ ≤ thresholdGraphGe ρ τ₁ := by
  intro i j h
  exact ⟨h.1, le_trans hτ h.2.1, le_trans hτ h.2.2⟩

/-- At or below all off-diagonal correlations, `thresholdGraphGe` is complete ($\top$). -/
theorem thresholdGraphGe_eq_top_of_le {ρ : V → V → ℝ} {τ : ℝ}
    (h : ∀ i j, i ≠ j → τ ≤ ρ i j) :
    thresholdGraphGe ρ τ = ⊤ := by
  ext i j
  simp only [thresholdGraphGe, SimpleGraph.top_adj]
  exact ⟨fun h' ↦ h'.1, fun hij ↦ ⟨hij, h i j hij, h j i hij.symm⟩⟩

/-- Strictly above all off-diagonal correlations, `thresholdGraphGe` is empty ($\bot$). -/
theorem thresholdGraphGe_eq_bot_of_lt {ρ : V → V → ℝ} {τ : ℝ}
    (h : ∀ i j, i ≠ j → ρ i j < τ) :
    thresholdGraphGe ρ τ = ⊥ := by
  ext i j
  simp only [thresholdGraphGe, SimpleGraph.bot_adj, iff_false, not_and]
  intro hij hle _
  exact not_le_of_gt (h i j hij) hle

/-- Away from the off-diagonal correlation entries $\{\rho(i, j) \mid i \ne j\}$, the non-strict
and strict threshold graphs coincide. -/
theorem thresholdGraphGe_eq_thresholdGraph_of_ne {ρ : V → V → ℝ} {τ : ℝ}
    (hτ : ∀ i j, i ≠ j → ρ i j ≠ τ) :
    thresholdGraphGe ρ τ = thresholdGraph ρ τ := by
  ext i j
  simp only [thresholdGraphGe_adj_iff, thresholdGraph_adj_iff]
  refine and_congr_right fun hij ↦ ?_
  have h1 : τ ≤ ρ i j ↔ τ < ρ i j :=
    ⟨fun hle ↦ lt_of_le_of_ne hle (hτ i j hij).symm, le_of_lt⟩
  have h2 : τ ≤ ρ j i ↔ τ < ρ j i :=
    ⟨fun hle ↦ lt_of_le_of_ne hle (hτ j i hij.symm).symm, le_of_lt⟩
  exact and_congr h1 h2

/-- Spatially pruned non-strict thresholded correlation graph (Appendix A.2, `main.tex:1394-1433`):
edges require both $\rho_{ij} \ge \tau$ (specifically $\rho \ge 0.4$) and pairwise distance
strictly below `dMax` (specifically `600` m or `800` m). -/
@[expose] def spatiallyPrunedThresholdGraphGe (ρ dist : V → V → ℝ) (τ dMax : ℝ) :
    SimpleGraph V where
  Adj i j := i ≠ j ∧ τ ≤ ρ i j ∧ τ ≤ ρ j i ∧ dist i j < dMax ∧ dist j i < dMax
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization for `spatiallyPrunedThresholdGraphGe`. -/
theorem spatiallyPrunedThresholdGraphGe_adj_iff (ρ dist : V → V → ℝ) (τ dMax : ℝ) (i j : V) :
    (spatiallyPrunedThresholdGraphGe ρ dist τ dMax).Adj i j ↔
      i ≠ j ∧ τ ≤ ρ i j ∧ τ ≤ ρ j i ∧ dist i j < dMax ∧ dist j i < dMax :=
  Iff.rfl

/-- Adjacency characterization for `spatiallyPrunedThresholdGraphGe` when `ρ` and `dist` are
symmetric. -/
@[simp]
theorem spatiallyPrunedThresholdGraphGe_adj_iff_of_symm {ρ dist : V → V → ℝ}
    (hρ : ∀ i j, ρ i j = ρ j i) (hdist : ∀ i j, dist i j = dist j i)
    (τ dMax : ℝ) (i j : V) :
    (spatiallyPrunedThresholdGraphGe ρ dist τ dMax).Adj i j ↔
      i ≠ j ∧ τ ≤ ρ i j ∧ dist i j < dMax := by
  simp only [spatiallyPrunedThresholdGraphGe, hρ j i, hdist j i]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.1, h.2.2, h.2.2⟩⟩

/-- Spatial distance pruning on `thresholdGraphGe` produces a spanning subgraph of the unpruned
non-strict threshold graph. -/
theorem spatiallyPrunedThresholdGraphGe_le_thresholdGraphGe (ρ dist : V → V → ℝ)
    (τ dMax : ℝ) :
    spatiallyPrunedThresholdGraphGe ρ dist τ dMax ≤ thresholdGraphGe ρ τ := by
  intro i j h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Raising the correlation threshold removes edges in `spatiallyPrunedThresholdGraphGe`. -/
theorem spatiallyPrunedThresholdGraphGe_anti_tau (ρ dist : V → V → ℝ) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) (dMax : ℝ) :
    spatiallyPrunedThresholdGraphGe ρ dist τ₂ dMax ≤
      spatiallyPrunedThresholdGraphGe ρ dist τ₁ dMax := by
  intro i j h
  exact ⟨h.1, le_trans hτ h.2.1, le_trans hτ h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Increasing the spatial pruning radius `dMax` adds edges in `spatiallyPrunedThresholdGraphGe`.
-/
theorem spatiallyPrunedThresholdGraphGe_mono_dMax (ρ dist : V → V → ℝ) (τ : ℝ) {d₁ d₂ : ℝ}
    (hd : d₁ ≤ d₂) :
    spatiallyPrunedThresholdGraphGe ρ dist τ d₁ ≤
      spatiallyPrunedThresholdGraphGe ρ dist τ d₂ := by
  intro i j h
  exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2.1 hd, lt_of_lt_of_le h.2.2.2.2 hd⟩

/-- Under non-strict correlation thresholding (Appendix A.2, `main.tex:1394-1433`), the `600` m
pruned network is a spanning subgraph of the `800` m pruned network. -/
theorem spatiallyPrunedThresholdGraphGe_600_le_800 (ρ dist : V → V → ℝ) (τ : ℝ) :
    spatiallyPrunedThresholdGraphGe ρ dist τ recifeSpatialPruningRadius ≤
      spatiallyPrunedThresholdGraphGe ρ dist τ recifeExpandedSpatialPruningRadius :=
  spatiallyPrunedThresholdGraphGe_mono_dMax ρ dist τ recifeSpatialPruningRadius_le_expanded

/-- When every pair of distinct vertices lies strictly within `dMax`, spatial pruning leaves
`thresholdGraphGe` unchanged. -/
theorem spatiallyPrunedThresholdGraphGe_eq_thresholdGraphGe_of_dist_lt {ρ dist : V → V → ℝ}
    {dMax : ℝ} (h : ∀ i j, i ≠ j → dist i j < dMax) (τ : ℝ) :
    spatiallyPrunedThresholdGraphGe ρ dist τ dMax = thresholdGraphGe ρ τ := by
  ext i j
  simp only [spatiallyPrunedThresholdGraphGe, thresholdGraphGe]
  exact ⟨fun h' ↦ ⟨h'.1, h'.2.1, h'.2.2.1⟩,
    fun h' ↦ ⟨h'.1, h'.2.1, h'.2.2, h i j h'.1, h j i h'.1.symm⟩⟩

end ThresholdGraphs

section SpectralAndMeans

section GraphSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total number of walks of length $m \ge 0$ in `G`:
$S_m(G) = \sum_{i,j \in V} (A^m)_{ij}$. -/
noncomputable abbrev walkCountSum (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : ℝ :=
  G.walkCountSum m

/-- Definitional unfolding of `walkCountSum`. -/
theorem walkCountSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    walkCountSum G m = ∑ i : V, ∑ j : V, (G.adjMatrix ℝ ^ m) i j :=
  G.walkCountSum_def m

/-- Every walk-count sum $S_m(G)$ is nonnegative. -/
theorem walkCountSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    0 ≤ walkCountSum G m :=
  G.walkCountSum_nonneg m

/-- Walk-count sum $S_m(G)$ is monotone under graph inclusion $G_1 \le G_2$. -/
theorem walkCountSum_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (m : ℕ) :
    walkCountSum G₁ m ≤ walkCountSum G₂ m :=
  G₁.walkCountSum_mono_graph h m

/-- Strict monotonicity of $S_m(G)$ under strict subgraph inclusion $G_1 < G_2$ for $m \ge 1$. -/
theorem walkCountSum_strictMono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ < G₂) {m : ℕ} (hm : 1 ≤ m) :
    walkCountSum G₁ m < walkCountSum G₂ m :=
  G₁.walkCountSum_strictMono_graph h hm

/-- Total all-pairs communicability $T(G, \beta) = \sum_{i,j \in V} C_{ij}(\beta)$. -/
noncomputable abbrev totalCommunicability (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) : ℝ :=
  G.totalCommunicability β

/-- Definitional unfolding of `totalCommunicability`. -/
theorem totalCommunicability_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    totalCommunicability G β = ∑ i : V, ∑ j : V, communicability G β i j :=
  G.totalCommunicability_def β

/-- For $\beta \ge 0$, total communicability $T(G, \beta)$ is nonnegative. -/
theorem totalCommunicability_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ totalCommunicability G β :=
  G.totalCommunicability_nonneg hβ

/-- Series expansion $T(G, \beta) = \sum_{k=0}^\infty \frac{\beta^k}{k!} S_k(G)$ (from Eq. (2),
`main.tex:447-455`). -/
theorem totalCommunicability_eq_tsum (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    totalCommunicability G β =
      ∑' k : ℕ, (β ^ k / (Nat.factorial k : ℝ)) * walkCountSum G k :=
  G.totalCommunicability_eq_tsum β

/-- Total communicability $T(G, \beta)$ is monotone under graph inclusion $G_1 \le G_2$ for
$\beta \ge 0$. -/
theorem totalCommunicability_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β) :
    totalCommunicability G₁ β ≤ totalCommunicability G₂ β :=
  G₁.totalCommunicability_mono_graph h hβ

/-- Strict monotonicity of total communicability under strict subgraph inclusion $G_1 < G_2$ when
$\beta > 0$: adding at least one edge strictly increases $T(G, \beta)$. -/
theorem totalCommunicability_strictMono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ < G₂) {β : ℝ} (hβ : 0 < β) :
    totalCommunicability G₁ β < totalCommunicability G₂ β :=
  G₁.totalCommunicability_strictMono_graph h hβ

/-- Normalized mean communicability
$\bar{C}(G, \beta) = \frac{1}{|V|^2} \sum_{i,j \in V} C_{ij}(\beta)$
(Section 3.1.2, Eq. (3), `main.tex:517-520`). -/
noncomputable abbrev meanCommunicability (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) : ℝ :=
  G.meanCommunicability β

/-- Definitional unfolding of `meanCommunicability`. -/
theorem meanCommunicability_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    meanCommunicability G β = (1 / ((Fintype.card V : ℝ) ^ 2)) * totalCommunicability G β :=
  G.meanCommunicability_def β

/-- For $\beta \ge 0$, mean communicability $\bar{C}(G, \beta)$ is nonnegative. -/
theorem meanCommunicability_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ meanCommunicability G β :=
  G.meanCommunicability_nonneg hβ

/-- Mean communicability $\bar{C}(G, \beta)$ is monotone under graph inclusion $G_1 \le G_2$ for
$\beta \ge 0$. -/
theorem meanCommunicability_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β) :
    meanCommunicability G₁ β ≤ meanCommunicability G₂ β :=
  G₁.meanCommunicability_mono_graph h hβ

/-- Strict monotonicity of mean communicability under strict subgraph inclusion $G_1 < G_2$ when
$\beta > 0$. -/
theorem meanCommunicability_strictMono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ < G₂) {β : ℝ} (hβ : 0 < β) :
    meanCommunicability G₁ β < meanCommunicability G₂ β :=
  G₁.meanCommunicability_strictMono_graph h hβ

/-- Normalized mean diagonal (return) communicability
$\bar{C}_{\mathrm{diag}}(G, \beta) = \frac{1}{|V|^2} \sum_{i \in V} C_{ii}(\beta)
= \frac{1}{|V|^2} \mathrm{tr}(e^{\beta A})$ (cf. Section 3.1.2, Lemma 2,
`main.tex:522-541`). -/
noncomputable abbrev meanDiagonalCommunicability (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) : ℝ :=
  G.meanDiagonalCommunicability β

/-- Definitional unfolding of `meanDiagonalCommunicability`. -/
theorem meanDiagonalCommunicability_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    meanDiagonalCommunicability G β =
      (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ i : V, communicability G β i i := by
  rw [meanDiagonalCommunicability, G.meanDiagonalCommunicability_def, G.estradaIndexWith_def]

/-- Mean diagonal communicability $\bar{C}_{\mathrm{diag}}(G, \beta)
= \frac{1}{|V|^2} \sum_k e^{\beta \lambda_k}$ is monotone under graph inclusion $G_1 \le G_2$ for
$\beta \ge 0$. -/
theorem meanDiagonalCommunicability_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β) :
    meanDiagonalCommunicability G₁ β ≤ meanDiagonalCommunicability G₂ β := by
  rw [meanDiagonalCommunicability_def, meanDiagonalCommunicability_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ ↦ communicability_mono_graph h hβ i i

omit [Fintype V] [DecidableEq V] in
private lemma exists_adj_of_lt {G₁ G₂ : SimpleGraph V} (h : G₁ < G₂) :
    ∃ u v, ¬ G₁.Adj u v ∧ G₂.Adj u v := by
  by_contra hall
  push Not at hall
  exact lt_irrefl G₁ (lt_of_lt_of_le h fun u v huv ↦ by by_contra hn; exact hall u v hn huv)

/-- Strict monotonicity of mean diagonal communicability
$\bar{C}_{\mathrm{diag}}(G, \beta) = \frac{1}{|V|^2} \sum_k e^{\beta \lambda_k}$ under strict
subgraph inclusion $G_1 < G_2$ when $\beta > 0$: adding an edge $(u, v)$ creates new length-$2$
closed walks $u \to v \to u$, strictly increasing $C_{uu}(\beta)$. -/
theorem meanDiagonalCommunicability_strictMono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ < G₂) {β : ℝ} (hβ : 0 < β) :
    meanDiagonalCommunicability G₁ β < meanDiagonalCommunicability G₂ β := by
  obtain ⟨u, v, hn1, h2⟩ := exists_adj_of_lt h
  have : Nonempty V := ⟨u⟩
  have hcard_pos : 0 < 1 / ((Fintype.card V : ℝ) ^ 2) := by positivity
  have hadj2_lt : (G₁.adjMatrix ℝ ^ 2) u u < (G₂.adjMatrix ℝ ^ 2) u u := by
    rw [sq, sq, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
    · exact mul_le_mul (SimpleGraph.adjMatrix_entry_le_of_le h.le u w)
        (SimpleGraph.adjMatrix_entry_le_of_le h.le w u)
        (G₁.adjMatrix_entry_nonneg w u) (G₂.adjMatrix_entry_nonneg u w)
    · have hn1' : ¬ G₁.Adj v u := fun hvu ↦ hn1 hvu.symm
      simp [SimpleGraph.adjMatrix_apply, hn1, hn1', h2, h2.symm]
  have hcomm_lt : communicability G₁ β u u < communicability G₂ β u u := by
    rw [communicability_eq_tsum, communicability_eq_tsum]
    refine (summable_communicability_term G₁ β u u).tsum_lt_tsum (fun k ↦ ?_) (i := 2) ?_
      (summable_communicability_term G₂ β u u)
    · exact mul_le_mul_of_nonneg_left (SimpleGraph.adjMatrix_pow_entry_le_of_le h.le k u u)
        (div_nonneg (pow_nonneg hβ.le k) (Nat.cast_nonneg _))
    · have hcoeff : 0 < β ^ 2 / (Nat.factorial 2 : ℝ) := by positivity
      exact mul_lt_mul_of_pos_left hadj2_lt hcoeff
  rw [meanDiagonalCommunicability_def, meanDiagonalCommunicability_def]
  refine mul_lt_mul_of_pos_left ?_ hcard_pos
  exact Finset.sum_lt_sum (fun i _ ↦ communicability_mono_graph h.le hβ.le i i)
    ⟨u, Finset.mem_univ u, hcomm_lt⟩

/-- **Repaired Lemma 2, Part I (Trace / Diagonal Spectral Identity, Section 3.1.2,
`main.tex:522-541`).**
The normalized trace $\frac{1}{|V|^2} \sum_{k \in V} e^{\beta \lambda_k}$ equals the mean
diagonal (return) communicability $\frac{1}{|V|^2} \sum_{i \in V} C_{ii}(\beta)$, rather than
the all-pairs mean communicability $\bar{C}(\beta)$. -/
theorem meanDiagonalCommunicability_eq_sum_exp_eigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) :
    meanDiagonalCommunicability G β =
      (1 / ((Fintype.card V : ℝ) ^ 2)) *
        ∑ k : V, Real.exp (β *
          (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues k) :=
  G.meanDiagonalCommunicability_eq_sum_exp_eigenvalues β

/-- Whenever `G` has at least one edge and $\beta > 0$, all-pairs mean communicability strictly
exceeds mean diagonal (trace) communicability, refuting Lemma 2 (`\label{lem:spectral}`,
`main.tex:522-541`) for every non-edgeless graph. -/
theorem meanDiagonalCommunicability_lt_meanCommunicability (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∃ u v, G.Adj u v) {β : ℝ} (hβ : 0 < β) :
    meanDiagonalCommunicability G β < meanCommunicability G β :=
  G.meanDiagonalCommunicability_lt_meanCommunicability h hβ

/-- Spectral diagonalization of the matrix exponential $e^{\beta A}$ via the orthogonal
eigenbasis `hA.eigenvectorUnitary` of $A = G.\mathrm{adjMatrix}\ \mathbb{R}$:
$e^{\beta A} = U \mathrm{diag}(e^{\beta \lambda_k}) U^\top$. -/
theorem exp_smul_adjMatrix_eq_conj_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    NormedSpace.exp (β • G.adjMatrix ℝ) =
      (hA.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (fun k ↦ Real.exp (β * hA.eigenvalues k)) *
        star (hA.eigenvectorUnitary : Matrix V V ℝ) :=
  G.exp_smul_adjMatrix_eq_conj_diagonal β

/-- **Repaired Lemma 2, Part II (Exact Spectral Representation of Mean Communicability,
Section 3.1.2, Eq. (3) and `\label{lem:spectral}`, `main.tex:517-541`).**
Expanding $\mathbf{1}^\top e^{\beta A} \mathbf{1}$ in the orthonormal eigenbasis
$\{u_k\}_{k \in V}$ of $A = G.\mathrm{adjMatrix}\ \mathbb{R}$ gives
$$\bar{C}(G, \beta) = \frac{1}{|V|^2} \sum_{k \in V} \Big(\sum_{i \in V} u_k(i)\Big)^2
e^{\beta \lambda_k}.$$ -/
theorem meanCommunicability_eq_spectral_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    meanCommunicability G β =
      (1 / ((Fintype.card V : ℝ) ^ 2)) *
        ∑ k : V, (∑ i : V, hA.eigenvectorBasis k i) ^ 2 *
          Real.exp (β * hA.eigenvalues k) := by
  simpa [mul_comm] using G.meanCommunicability_eq_spectral_quadratic β

/-- Parseval identity for the all-ones vector in the orthonormal eigenbasis of the adjacency
matrix: $\sum_{k \in V} \big(\sum_{i \in V} u_k(i)\big)^2 = |V|$. -/
theorem sum_sq_eigenvectorBasis_sum_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    ∑ k : V, (∑ i : V, hA.eigenvectorBasis k i) ^ 2 =
      (Fintype.card V : ℝ) :=
  G.sum_sq_eigenvectorBasis_sum_eq_card

/-- Largest eigenvalue $\lambda_{\max}(G)$ of the real adjacency matrix of a nonempty finite
simple graph `G`. -/
noncomputable abbrev maxEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] : ℝ :=
  G.maxEigenvalue

/-- Spectral upper bound on mean communicability: if $\lambda_k \le \lambda_{\max}$ for every
eigenvalue of $A$ and $\beta \ge 0$, then
$\bar{C}(G, \beta) \le \frac{1}{|V|} e^{\beta \lambda_{\max}}$. -/
theorem meanCommunicability_le_exp_max_eigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    {β lambdaMax : ℝ} (hβ : 0 ≤ β)
    (heig : ∀ k : V,
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues k ≤
        lambdaMax) :
    meanCommunicability G β ≤ (1 / (Fintype.card V : ℝ)) * Real.exp (β * lambdaMax) := by
  by_cases hV : Nonempty V
  · have hmax : maxEigenvalue G ≤ lambdaMax := by
      rw [maxEigenvalue, SimpleGraph.maxEigenvalue_def]
      exact Finset.sup'_le _ _ fun k _ ↦ heig k
    have hle := G.meanCommunicability_le_exp_maxEigenvalue hβ
    have hexp : Real.exp (β * maxEigenvalue G) ≤ Real.exp (β * lambdaMax) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax hβ)
    calc
      meanCommunicability G β
        ≤ Real.exp (β * maxEigenvalue G) / (Fintype.card V : ℝ) := hle
      _ ≤ Real.exp (β * lambdaMax) / (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right hexp (Nat.cast_nonneg _)
      _ = (1 / (Fintype.card V : ℝ)) * Real.exp (β * lambdaMax) := by
          rw [one_div, inv_mul_eq_div]
  · rw [not_nonempty_iff] at hV
    simp [meanCommunicability_def, totalCommunicability_def]

end GraphSpectral

section GiantComponent

variable {V : Type*} [Fintype V]

/-- Size (maximum vertex cardinality) $L(G)$ of a connected component of a finite simple graph
`G`. -/
noncomputable abbrev giantComponentSize (G : SimpleGraph V) : ℕ :=
  G.giantComponentSize

end GiantComponent

section ThresholdSpectralResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Walk-count antitonicity in correlation threshold (cf. Section 3.1.3, `main.tex:548-589`):
for any $m \ge 0$, $S_m(\tau) = \sum_{i,j} (A_\tau^m)_{ij}$ is monotonically non-increasing in
$\tau$: if $\tau_1 \le \tau_2$, then $S_m(\tau_2) \le S_m(\tau_1)$. -/
theorem walkCountSum_thresholdGraph_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj]
    (m : ℕ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    walkCountSum (thresholdGraph ρ τ₂) m ≤ walkCountSum (thresholdGraph ρ τ₁) m :=
  walkCountSum_mono_graph (thresholdGraph_anti ρ hτ) m

/-- Total communicability antitonicity in correlation threshold (cf. Section 3.1.3,
`main.tex:548-589`): for $\beta \ge 0$, $T(\tau) = \sum_{i,j} (e^{\beta A_\tau})_{ij}$ is
monotonically non-increasing in $\tau$: if $\tau_1 \le \tau_2$, then $T(\tau_2) \le T(\tau_1)$. -/
theorem totalCommunicability_thresholdGraph_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    totalCommunicability (thresholdGraph ρ τ₂) β ≤
      totalCommunicability (thresholdGraph ρ τ₁) β :=
  totalCommunicability_mono_graph (thresholdGraph_anti ρ hτ) hβ

/-- Threshold antitonicity of mean communicability $\bar{C}(\tau)$ (relevant to Section 3.1.3,
Conjecture 1, `main.tex:550-558`, and Appendix B, `main.tex:1472-1589`): for $\beta \ge 0$,
$\bar{C}(\tau)$ is
monotonically non-increasing in $\tau$. -/
theorem meanCommunicability_thresholdGraph_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    meanCommunicability (thresholdGraph ρ τ₂) β ≤
      meanCommunicability (thresholdGraph ρ τ₁) β :=
  meanCommunicability_mono_graph (thresholdGraph_anti ρ hτ) hβ

/-- Global maximization of $\bar{C}(\tau)$ at the minimal threshold $\tau_{\min}$ of
$[\tau_{\min}, \tau_{\max}]$ (Section 3.1.3, Conjecture 1,
`main.tex:550-558`). -/
theorem meanCommunicability_thresholdGraph_le_at_min (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] {β τMin τMax τ : ℝ}
    (hβ : 0 ≤ β) (hτ : τ ∈ Set.Icc τMin τMax) :
    meanCommunicability (thresholdGraph ρ τ) β ≤
      meanCommunicability (thresholdGraph ρ τMin) β :=
  meanCommunicability_thresholdGraph_anti ρ hβ hτ.1

/-- Threshold antitonicity of mean diagonal communicability
$\bar{C}_{\mathrm{diag}}(\tau) = \frac{1}{|V|^2} \sum_k e^{\beta \lambda_k(\tau)}$ for
$\beta \ge 0$ (relevant to Section 3.1.3, Conjecture 1,
`main.tex:550-577`, and Appendix B, `main.tex:1472-1589`). -/
theorem meanDiagonalCommunicability_thresholdGraph_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    meanDiagonalCommunicability (thresholdGraph ρ τ₂) β ≤
      meanDiagonalCommunicability (thresholdGraph ρ τ₁) β :=
  meanDiagonalCommunicability_mono_graph (thresholdGraph_anti ρ hτ) hβ

/-- Global maximization of $\bar{C}_{\mathrm{diag}}(\tau) = \frac{1}{|V|^2} \sum_k
e^{\beta \lambda_k(\tau)}$ at the minimal threshold $\tau_{\min}$ of $[\tau_{\min}, \tau_{\max}]$
(Section 3.1.3, Conjecture 1, `main.tex:550-577`, and Appendix B, `main.tex:1472-1589`). -/
theorem meanDiagonalCommunicability_thresholdGraph_le_at_min (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] {β τMin τMax τ : ℝ}
    (hβ : 0 ≤ β) (hτ : τ ∈ Set.Icc τMin τMax) :
    meanDiagonalCommunicability (thresholdGraph ρ τ) β ≤
      meanDiagonalCommunicability (thresholdGraph ρ τMin) β :=
  meanDiagonalCommunicability_thresholdGraph_anti ρ hβ hτ.1

/-- Antitonicity of the largest adjacency eigenvalue $\lambda_{\max}(G_\tau)$ in the threshold
$\tau$: if $\tau_1 \le \tau_2$, then $\lambda_{\max}(G_{\tau_2}) \le \lambda_{\max}(G_{\tau_1})$. -/
theorem maxEigenvalue_thresholdGraph_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] [Nonempty V]
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    maxEigenvalue (thresholdGraph ρ τ₂) ≤ maxEigenvalue (thresholdGraph ρ τ₁) :=
  SimpleGraph.maxEigenvalue_mono_graph (thresholdGraph_anti ρ hτ)

private lemma eigenvalues_congr_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ = G₂) (k : V) :
    (Matrix.isHermitian_iff_isSymm.mpr (G₁.isSymm_adjMatrix (α := ℝ))).eigenvalues k =
      (Matrix.isHermitian_iff_isSymm.mpr (G₂.isSymm_adjMatrix (α := ℝ))).eigenvalues k := by
  subst h
  congr

private lemma maxEigenvalue_congr_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [Nonempty V] (h : G₁ = G₂) :
    maxEigenvalue G₁ = maxEigenvalue G₂ := by
  subst h
  congr

/-- Piecewise-constant zero derivative of adjacency eigenvalues away from thresholds: on a finite
vertex set `V`, at every threshold $\tau_0 \notin \{\rho(i, j) \mid i \ne j\}$, each eigenvalue
$\lambda_k(\tau)$ of $G_\tau$ is locally constant and has derivative $0$. -/
theorem hasDerivAt_eigenvalues_thresholdGraph_zero (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] {τ₀ : ℝ}
    (hτ₀ : ∀ i j, i ≠ j → ρ i j ≠ τ₀) (k : V) :
    HasDerivAt
      (fun τ : ℝ ↦
        (Matrix.isHermitian_iff_isSymm.mpr
          ((thresholdGraph ρ τ).isSymm_adjMatrix (α := ℝ))).eigenvalues k)
      0 τ₀ := by
  obtain ⟨δ, hδpos, hconst⟩ := exists_delta_thresholdGraph_eq ρ hτ₀
  have hev :
      (fun τ : ℝ ↦
        (Matrix.isHermitian_iff_isSymm.mpr
          ((thresholdGraph ρ τ).isSymm_adjMatrix (α := ℝ))).eigenvalues k) =ᶠ[nhds τ₀]
      fun _ : ℝ ↦
        (Matrix.isHermitian_iff_isSymm.mpr
          ((thresholdGraph ρ τ₀).isSymm_adjMatrix (α := ℝ))).eigenvalues k := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball τ₀ δ, Metric.ball_mem_nhds τ₀ hδpos, fun τ hτ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    exact eigenvalues_congr_graph (hconst τ hτ) k
  exact (hasDerivAt_const τ₀ _).congr_of_eventuallyEq hev

/-- Piecewise-constant zero derivative of the largest adjacency eigenvalue away from thresholds: on
a nonempty finite vertex set `V`, at every $\tau_0 \notin \{\rho(i, j) \mid i \ne j\}$,
$\lambda_{\max}(G_\tau)$ is locally constant and has derivative $0$. -/
theorem hasDerivAt_maxEigenvalue_thresholdGraph_zero (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] [Nonempty V] {τ₀ : ℝ}
    (hτ₀ : ∀ i j, i ≠ j → ρ i j ≠ τ₀) :
    HasDerivAt (fun τ : ℝ ↦ maxEigenvalue (thresholdGraph ρ τ)) 0 τ₀ := by
  obtain ⟨δ, hδpos, hconst⟩ := exists_delta_thresholdGraph_eq ρ hτ₀
  have hev :
      (fun τ : ℝ ↦ maxEigenvalue (thresholdGraph ρ τ)) =ᶠ[nhds τ₀]
        fun _ : ℝ ↦ maxEigenvalue (thresholdGraph ρ τ₀) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball τ₀ δ, Metric.ball_mem_nhds τ₀ hδpos, fun τ hτ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    exact maxEigenvalue_congr_graph (hconst τ hτ)
  exact (hasDerivAt_const τ₀ _).congr_of_eventuallyEq hev

/-- Walk-count antitonicity in correlation threshold for `spatiallyPrunedThresholdGraph`. -/
theorem walkCountSum_spatiallyPrunedThresholdGraph_anti_tau (ρ dist : V → V → ℝ) (dMax : ℝ)
    [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    (m : ℕ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    walkCountSum (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) m ≤
      walkCountSum (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) m :=
  walkCountSum_mono_graph (spatiallyPrunedThresholdGraph_anti_tau ρ dist hτ dMax) m

/-- Total communicability antitonicity in correlation threshold for
`spatiallyPrunedThresholdGraph` when $\beta \ge 0$. -/
theorem totalCommunicability_spatiallyPrunedThresholdGraph_anti_tau (ρ dist : V → V → ℝ)
    (dMax : ℝ) [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    {β : ℝ} (hβ : 0 ≤ β) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    totalCommunicability (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) β ≤
      totalCommunicability (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) β :=
  totalCommunicability_mono_graph (spatiallyPrunedThresholdGraph_anti_tau ρ dist hτ dMax) hβ

/-- Mean communicability antitonicity in correlation threshold for `spatiallyPrunedThresholdGraph`
when $\beta \ge 0$. -/
theorem meanCommunicability_spatiallyPrunedThresholdGraph_anti_tau (ρ dist : V → V → ℝ)
    (dMax : ℝ) [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    {β : ℝ} (hβ : 0 ≤ β) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    meanCommunicability (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) β ≤
      meanCommunicability (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) β :=
  meanCommunicability_mono_graph (spatiallyPrunedThresholdGraph_anti_tau ρ dist hτ dMax) hβ

/-- Mean diagonal communicability antitonicity in correlation threshold for
`spatiallyPrunedThresholdGraph` when $\beta \ge 0$. -/
theorem meanDiagonalCommunicability_spatiallyPrunedThresholdGraph_anti_tau (ρ dist : V → V → ℝ)
    (dMax : ℝ) [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    {β : ℝ} (hβ : 0 ≤ β) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    meanDiagonalCommunicability (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) β ≤
      meanDiagonalCommunicability (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) β :=
  meanDiagonalCommunicability_mono_graph
    (spatiallyPrunedThresholdGraph_anti_tau ρ dist hτ dMax) hβ

/-- Largest adjacency eigenvalue antitonicity in correlation threshold for
`spatiallyPrunedThresholdGraph`. -/
theorem maxEigenvalue_spatiallyPrunedThresholdGraph_anti_tau (ρ dist : V → V → ℝ) (dMax : ℝ)
    [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj] [Nonempty V]
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    maxEigenvalue (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) ≤
      maxEigenvalue (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) :=
  SimpleGraph.maxEigenvalue_mono_graph (spatiallyPrunedThresholdGraph_anti_tau ρ dist hτ dMax)

/-- Spatial pruning cannot increase mean communicability $\bar{C}(\tau)$ when $\beta \ge 0$. -/
theorem meanCommunicability_spatiallyPrunedThresholdGraph_le_thresholdGraph (ρ dist : V → V → ℝ)
    (τ dMax : ℝ) [DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    [DecidableRel (thresholdGraph ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β) :
    meanCommunicability (spatiallyPrunedThresholdGraph ρ dist τ dMax) β ≤
      meanCommunicability (thresholdGraph ρ τ) β :=
  meanCommunicability_mono_graph (spatiallyPrunedThresholdGraph_le_thresholdGraph ρ dist τ dMax) hβ

/-- Expanding the spatial pruning cutoff from `600` m (`recifeSpatialPruningRadius`) to `800` m
(`recifeExpandedSpatialPruningRadius`) cannot decrease mean communicability when $\beta \ge 0$
(Appendix A.2, `main.tex:1394-1433`). -/
theorem meanCommunicability_spatiallyPruned_600_le_800 (ρ dist : V → V → ℝ) (τ : ℝ)
    [DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ recifeSpatialPruningRadius).Adj]
    [DecidableRel
      (spatiallyPrunedThresholdGraph ρ dist τ recifeExpandedSpatialPruningRadius).Adj]
    {β : ℝ} (hβ : 0 ≤ β) :
    meanCommunicability
        (spatiallyPrunedThresholdGraph ρ dist τ recifeSpatialPruningRadius) β ≤
      meanCommunicability
        (spatiallyPrunedThresholdGraph ρ dist τ recifeExpandedSpatialPruningRadius) β :=
  meanCommunicability_mono_graph (spatiallyPrunedThresholdGraph_600_le_800 ρ dist τ) hβ

/-- Under non-strict correlation thresholding (Appendix A.2, `main.tex:1394-1433`), expanding the
spatial cutoff from `600` m to `800` m cannot decrease mean communicability when $\beta \ge 0$. -/
theorem meanCommunicability_spatiallyPrunedThresholdGraphGe_600_le_800 (ρ dist : V → V → ℝ)
    (τ : ℝ)
    [DecidableRel (spatiallyPrunedThresholdGraphGe ρ dist τ recifeSpatialPruningRadius).Adj]
    [DecidableRel
      (spatiallyPrunedThresholdGraphGe ρ dist τ recifeExpandedSpatialPruningRadius).Adj]
    {β : ℝ} (hβ : 0 ≤ β) :
    meanCommunicability
        (spatiallyPrunedThresholdGraphGe ρ dist τ recifeSpatialPruningRadius) β ≤
      meanCommunicability
        (spatiallyPrunedThresholdGraphGe ρ dist τ recifeExpandedSpatialPruningRadius) β :=
  meanCommunicability_mono_graph (spatiallyPrunedThresholdGraphGe_600_le_800 ρ dist τ) hβ

/-- On a finite vertex set `V`, at every $\tau_0 \notin \{\rho(i, j) \mid i \ne j\}$, each
adjacency eigenvalue $\lambda_k(\tau)$ of `spatiallyPrunedThresholdGraph ρ dist τ dMax` is locally
constant and has derivative $0$. -/
theorem hasDerivAt_eigenvalues_spatiallyPrunedThresholdGraph_zero (ρ dist : V → V → ℝ)
    (dMax : ℝ) [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    {τ₀ : ℝ} (hτ₀ : ∀ i j, i ≠ j → ρ i j ≠ τ₀) (k : V) :
    HasDerivAt
      (fun τ : ℝ ↦
        (Matrix.isHermitian_iff_isSymm.mpr
          ((spatiallyPrunedThresholdGraph ρ dist τ dMax).isSymm_adjMatrix
            (α := ℝ))).eigenvalues k)
      0 τ₀ := by
  obtain ⟨δ, hδpos, hconst⟩ := exists_delta_spatiallyPrunedThresholdGraph_eq ρ dist hτ₀ dMax
  have hev :
      (fun τ : ℝ ↦
        (Matrix.isHermitian_iff_isSymm.mpr
          ((spatiallyPrunedThresholdGraph ρ dist τ dMax).isSymm_adjMatrix
            (α := ℝ))).eigenvalues k) =ᶠ[nhds τ₀]
      fun _ : ℝ ↦
        (Matrix.isHermitian_iff_isSymm.mpr
          ((spatiallyPrunedThresholdGraph ρ dist τ₀ dMax).isSymm_adjMatrix
            (α := ℝ))).eigenvalues k := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball τ₀ δ, Metric.ball_mem_nhds τ₀ hδpos, fun τ hτ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    exact eigenvalues_congr_graph (hconst τ hτ) k
  exact (hasDerivAt_const τ₀ _).congr_of_eventuallyEq hev

/-- On a nonempty finite vertex set `V`, at every $\tau_0 \notin \{\rho(i, j) \mid i \ne j\}$,
$\lambda_{\max}$ of `spatiallyPrunedThresholdGraph ρ dist τ dMax` is locally constant and has
derivative $0$. -/
theorem hasDerivAt_maxEigenvalue_spatiallyPrunedThresholdGraph_zero (ρ dist : V → V → ℝ)
    (dMax : ℝ) [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    [Nonempty V] {τ₀ : ℝ} (hτ₀ : ∀ i j, i ≠ j → ρ i j ≠ τ₀) :
    HasDerivAt
      (fun τ : ℝ ↦ maxEigenvalue (spatiallyPrunedThresholdGraph ρ dist τ dMax)) 0 τ₀ := by
  obtain ⟨δ, hδpos, hconst⟩ := exists_delta_spatiallyPrunedThresholdGraph_eq ρ dist hτ₀ dMax
  have hev :
      (fun τ : ℝ ↦ maxEigenvalue (spatiallyPrunedThresholdGraph ρ dist τ dMax)) =ᶠ[nhds τ₀]
        fun _ : ℝ ↦ maxEigenvalue (spatiallyPrunedThresholdGraph ρ dist τ₀ dMax) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball τ₀ δ, Metric.ball_mem_nhds τ₀ hδpos, fun τ hτ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    exact maxEigenvalue_congr_graph (hconst τ hτ)
  exact (hasDerivAt_const τ₀ _).congr_of_eventuallyEq hev

/-- Mean communicability antitonicity in $\tau$ for the non-strict threshold graph
`thresholdGraphGe` when $\beta \ge 0$ (Appendix A.2, `main.tex:1394-1433`). -/
theorem meanCommunicability_thresholdGraphGe_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraphGe ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    meanCommunicability (thresholdGraphGe ρ τ₂) β ≤
      meanCommunicability (thresholdGraphGe ρ τ₁) β :=
  meanCommunicability_mono_graph (thresholdGraphGe_anti ρ hτ) hβ

/-- Global maximization of mean communicability on `thresholdGraphGe` at the minimal threshold
$\tau_{\min}$ of $[\tau_{\min}, \tau_{\max}]$ when $\beta \ge 0$. -/
theorem meanCommunicability_thresholdGraphGe_le_at_min (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraphGe ρ τ).Adj] {β τMin τMax τ : ℝ}
    (hβ : 0 ≤ β) (hτ : τ ∈ Set.Icc τMin τMax) :
    meanCommunicability (thresholdGraphGe ρ τ) β ≤
      meanCommunicability (thresholdGraphGe ρ τMin) β :=
  meanCommunicability_thresholdGraphGe_anti ρ hβ hτ.1

/-- Mean diagonal communicability antitonicity in $\tau$ for `thresholdGraphGe` when $\beta \ge 0$.
-/
theorem meanDiagonalCommunicability_thresholdGraphGe_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraphGe ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    meanDiagonalCommunicability (thresholdGraphGe ρ τ₂) β ≤
      meanDiagonalCommunicability (thresholdGraphGe ρ τ₁) β :=
  meanDiagonalCommunicability_mono_graph (thresholdGraphGe_anti ρ hτ) hβ

/-- Global maximization of mean diagonal communicability on `thresholdGraphGe` at the minimal
threshold $\tau_{\min}$ of $[\tau_{\min}, \tau_{\max}]$ when $\beta \ge 0$. -/
theorem meanDiagonalCommunicability_thresholdGraphGe_le_at_min (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraphGe ρ τ).Adj] {β τMin τMax τ : ℝ}
    (hβ : 0 ≤ β) (hτ : τ ∈ Set.Icc τMin τMax) :
    meanDiagonalCommunicability (thresholdGraphGe ρ τ) β ≤
      meanDiagonalCommunicability (thresholdGraphGe ρ τMin) β :=
  meanDiagonalCommunicability_thresholdGraphGe_anti ρ hβ hτ.1

end ThresholdSpectralResults

/-- Antitonicity of the giant-component size $L(\tau)$ in the threshold $\tau$: if
$\tau_1 \le \tau_2$, then $L(\tau_2) \le L(\tau_1)$. -/
theorem giantComponentSize_thresholdGraph_anti {V : Type*} [Fintype V] (ρ : V → V → ℝ)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    giantComponentSize (thresholdGraph ρ τ₂) ≤ giantComponentSize (thresholdGraph ρ τ₁) :=
  SimpleGraph.giantComponentSize_mono_graph (thresholdGraph_anti ρ hτ)

/-- Antitonicity of the giant-component size $L(\tau)$ for the non-strict threshold graph
`thresholdGraphGe` in the threshold $\tau$. -/
theorem giantComponentSize_thresholdGraphGe_anti {V : Type*} [Fintype V] (ρ : V → V → ℝ)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    giantComponentSize (thresholdGraphGe ρ τ₂) ≤ giantComponentSize (thresholdGraphGe ρ τ₁) :=
  SimpleGraph.giantComponentSize_mono_graph (thresholdGraphGe_anti ρ hτ)

/-- Antitonicity of the giant-component size $L(\tau)$ for `spatiallyPrunedThresholdGraph` in
the correlation threshold $\tau$. -/
theorem giantComponentSize_spatiallyPrunedThresholdGraph_anti_tau {V : Type*} [Fintype V]
    (ρ dist : V → V → ℝ) (dMax : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    giantComponentSize (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) ≤
      giantComponentSize (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) :=
  SimpleGraph.giantComponentSize_mono_graph (spatiallyPrunedThresholdGraph_anti_tau ρ dist hτ dMax)

end SpectralAndMeans

section ThreeVertexCorrelation

/-- Concrete 3-vertex symmetric correlation matrix with unit diagonal and off-diagonal values
$\rho_{01} = 4/5$, $\rho_{12} = 1/2$, $\rho_{02} = 1/5$. -/
@[expose] noncomputable def threeVertexCorr (i j : Fin 3) : ℝ :=
  if i = j then 1
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 4 / 5
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 2
  else 1 / 5

/-- Entrywise unfolding of `threeVertexCorr`. -/
theorem threeVertexCorr_apply (i j : Fin 3) :
    threeVertexCorr i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 4 / 5
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 2
      else 1 / 5 :=
  rfl

/-- Symmetry of `threeVertexCorr`. -/
theorem threeVertexCorr_symm (i j : Fin 3) : threeVertexCorr i j = threeVertexCorr j i := by
  fin_cases i <;> fin_cases j <;> simp [threeVertexCorr]

/-- Unit diagonal of `threeVertexCorr`. -/
theorem threeVertexCorr_diag (i : Fin 3) : threeVertexCorr i i = 1 := by
  fin_cases i <;> simp [threeVertexCorr]

/-- All entries of `threeVertexCorr` lie in $[0, 1]$ (hence in $[-1, 1]$). -/
theorem threeVertexCorr_mem_Icc (i j : Fin 3) : threeVertexCorr i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [threeVertexCorr] <;> norm_num

/-- `threeVertexCorr` is strictly positive definite, witnessing that it is a genuine nonsingular
correlation matrix. -/
theorem threeVertexCorr_posDef (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (threeVertexCorr *ᵥ x) := by
  have hsq :
      x ⬝ᵥ (threeVertexCorr *ᵥ x) =
        (x 0 + (4 / 5 : ℝ) * x 1 + (1 / 5 : ℝ) * x 2) ^ 2 +
          (9 / 25 : ℝ) * (x 1 + (17 / 18 : ℝ) * x 2) ^ 2 +
          (23 / 36 : ℝ) * x 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, threeVertexCorr]
    norm_num
    ring
  rw [hsq]
  have h1 : 0 ≤ (x 0 + (4 / 5 : ℝ) * x 1 + (1 / 5 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (9 / 25 : ℝ) * (x 1 + (17 / 18 : ℝ) * x 2) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have h3 : 0 ≤ (23 / 36 : ℝ) * x 2 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have ht3 : x 2 = 0 := by
    have : (23 / 36 : ℝ) * x 2 ^ 2 = 0 := by linarith
    have hx2sq : x 2 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hx2sq
  have ht2 : x 1 = 0 := by
    have : (9 / 25 : ℝ) * (x 1 + (17 / 18 : ℝ) * x 2) ^ 2 = 0 := by linarith
    have hsq1 : (x 1 + (17 / 18 : ℝ) * x 2) ^ 2 = 0 := by linarith
    have hlin : x 1 + (17 / 18 : ℝ) * x 2 = 0 := sq_eq_zero_iff.mp hsq1
    rw [ht3, mul_zero, add_zero] at hlin
    exact hlin
  have ht1 : x 0 = 0 := by
    have : (x 0 + (4 / 5 : ℝ) * x 1 + (1 / 5 : ℝ) * x 2) ^ 2 = 0 := by linarith
    have hlin : x 0 + (4 / 5 : ℝ) * x 1 + (1 / 5 : ℝ) * x 2 = 0 := sq_eq_zero_iff.mp this
    rw [ht2, ht3] at hlin
    linarith
  apply hx
  ext i
  fin_cases i <;> assumption

end ThreeVertexCorrelation

end Papers.arxiv_2512_00315
