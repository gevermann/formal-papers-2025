module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.WeightedConnectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Graph Laplacian, Fiedler Value, and Node Reliability (`arXiv:2505.00658v1`)

This module formalizes the graph-theoretic network model, weighted graph Laplacian, Courant-Fischer
algebraic connectivity (Fiedler value) $\lambda_2$, rank-1 RIS-assisted link updates, node
reliability metrics, and canonical bridges to `SimpleGraph`, `Matrix.fiedlerValue`, and
`ElectricalNetwork.ResistorNetwork` from Sections III-A, III-B, and III-D of Mohammed Saif and
Shahrokh Valaee, *"RIS Partitioning and User Clustering for Resilient Non-Orthogonal Multiple
Access UAV Networks"* (`arXiv:2505.00658v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The Section IV Linear Sum Assignment (LSA) and multi-round UE
NOMA clustering foundations live in `Papers.arxiv_2505_00658.LinearSumAssignment`.

## Main declarations

* `Papers.arxiv_2505_00658.uavPathLossDB`, `Papers.arxiv_2505_00658.uavSNR_dB`,
  `Papers.arxiv_2505_00658.uavSNRLinear`: free-space LoS UAV-UAV path loss and SNR in decibels
  and linear scale, with logarithmic equivalence `uavSNR_dB_eq_ten_log10_uavSNRLinear` and
  monotonicity with respect to inter-UAV distance.
* `Papers.arxiv_2505_00658.ueUavSNR`: direct UE-UAV link SNR and its simplified form
  `ueUavSNR_eq`.
* `Papers.arxiv_2505_00658.edgeIndicator`, `Papers.arxiv_2505_00658.thresholdedEdgeWeight`:
  SNR/SINR-thresholded graph edge indicator and link weight functions.
* `Papers.arxiv_2505_00658.incidenceVec`, `Papers.arxiv_2505_00658.incidenceMatrix`,
  `Papers.arxiv_2505_00658.edgeLaplacian`: edge incidence vector $\mathbf{a}_l$, incidence matrix
  $\mathbf{A}$, and rank-1 edge Laplacian $\omega_l \mathbf{a}_l \mathbf{a}_l^T$, with the matrix
  product identity $\mathbf{A}\,\mathrm{diag}(\mathbf{w})\,\mathbf{A}^T = \sum_l \omega_l
  \mathbf{a}_l \mathbf{a}_l^T$.
* `Papers.arxiv_2505_00658.graphLaplacian`: entrywise weighted graph Laplacian $\mathbf{L}$,
  proved equal to $\mathbf{A}\,\mathrm{diag}(\mathbf{w})\,\mathbf{A}^T$ and to the sum of rank-1
  edge outer products via `incidenceMatrix_mul_diagonal_mul_transpose_eq_graphLaplacian`,
  `sum_edgeLaplacian_eq_two_smul_graphLaplacian`, and
  `sum_edgeLaplacian_eq_graphLaplacian_edgeList`, with quadratic form identity
  `laplacianQuadraticForm_graphLaplacian` and positive semidefiniteness.
* `Papers.arxiv_2505_00658.FiedlerSphere`, `Papers.arxiv_2505_00658.algebraicConnectivity`:
  the Fiedler test-vector sphere $\{x \in \mathbb{R}^V \mid \mathbf{1}^T x = 0,\ \|x\|_2^2 = 1\}$
  and canonical Courant-Fischer algebraic connectivity $\lambda_2(\mathbf{L})$ reusing
  `Matrix.fiedlerValue`, with Rayleigh quotient bounds, Fiedler eigenvector existence, and Weyl
  monotonicity `algebraicConnectivity_mono`.
* `Papers.arxiv_2505_00658.modifiedLaplacianSingle`,
  `Papers.arxiv_2505_00658.modifiedLaplacian`: rank-1 and multi-link RIS-aided Laplacian updates
  $\mathbf{L}_{\mathrm{mod}}$, with network connectivity gain
  `algebraicConnectivity_le_modifiedLaplacian` and weight monotonicity
  `algebraicConnectivity_modifiedLaplacian_mono_weights`.
* `Papers.arxiv_2505_00658.deletedGraphWeights`,
  `Papers.arxiv_2505_00658.deletedGraphLaplacian`, `Papers.arxiv_2505_00658.nodeReliability`,
  `Papers.arxiv_2505_00658.IsMoreReliable`: vertex-deleted subgraph Laplacian
  $\mathcal{G}_{\mathrm{org}}^{-v}$ and node reliability metric
  $C_v = \lambda_2(\mathcal{G}_{\mathrm{org}}^{-v})$.
* `Papers.arxiv_2505_00658.graphLaplacian_adj_eq_lapMatrix`,
  `Papers.arxiv_2505_00658.algebraicConnectivity_graphLaplacian_eq_simpleGraph`,
  `Papers.arxiv_2505_00658.nodeReliability_adj_eq_induce`,
  `Papers.arxiv_2505_00658.graphLaplacian_conductance_eq_laplacianMatrix`,
  `Papers.arxiv_2505_00658.algebraicConnectivity_conductance_eq_resistorNetwork`: canonical
  bridges identifying `graphLaplacian`, `algebraicConnectivity`, and `nodeReliability` with
  `SimpleGraph.lapMatrix`, `SimpleGraph.algebraicConnectivity`, induced vertex-deleted subgraphs,
  and `ElectricalNetwork.ResistorNetwork.{laplacianMatrix, algebraicConnectivity}`.

## Source correspondence

* Section III-A (, lines 426–487):
  * Line 440 (UAV-UAV LoS path loss $\mathrm{PL}_{a,a'}$ and SNR $\gamma^{(\mathrm{UAV})}_{a,a'}$)
    $\leftrightarrow$ `uavPathLossDB`, `uavSNR_dB`, `uavSNRLinear`,
    `uavSNR_dB_eq_ten_log10_uavSNRLinear`.
  * Line 443 (UE-UAV link SNR $\gamma^{(\mathrm{UA})}_{u,a}$) $\leftrightarrow$ `ueUavSNR`,
    `ueUavSNR_eq`.
  * Equations (10), (11), (14), (15) $\leftrightarrow$ `edgeIndicator`,
    `thresholdedEdgeWeight`.
  * Equation (12) and Equation (13) (lines 455–466) $\leftrightarrow$
    `incidenceVec`, `incidenceMatrix`, `edgeLaplacian`, `graphLaplacian`,
    `incidenceMatrix_mul_diagonal_mul_transpose`,
    `incidenceMatrix_mul_diagonal_mul_transpose_eq_graphLaplacian`,
    `sum_edgeLaplacian_eq_two_smul_graphLaplacian`,
    `sum_edgeLaplacian_eq_graphLaplacian_edgeList`, `laplacianQuadraticForm_graphLaplacian`,
    `graphLaplacian_adj_eq_lapMatrix`, `graphLaplacian_conductance_eq_laplacianMatrix`.
  * Lines 467 and 485 (algebraic connectivity $\lambda_2(\mathbf{L}_{\mathrm{mod}}) \ge
    \lambda_2(\mathbf{L}_{\mathrm{org}})$) $\leftrightarrow$ `FiedlerSphere`,
    `algebraicConnectivity`, `algebraicConnectivity_graphLaplacian_eq_simpleGraph`,
    `algebraicConnectivity_conductance_eq_resistorNetwork`,
    `algebraicConnectivity_le_modifiedLaplacian`.
* Section III-B (, lines 493–504):
  * Equation (16) (, $C_v = \lambda_2(\mathcal{G}_{\mathrm{org}}^{-v})$) and line 503
    ($C_v > C_{v'}$) $\leftrightarrow$ `deletedGraphWeights`, `deletedGraphWeights_def`,
    `deletedGraphLaplacian`, `nodeReliability`, `nodeReliability_adj_eq_induce`, `IsMoreReliable`,
    `nodeReliability_nonneg`, `nodeReliability_mono`.
* Section III-D (, lines 545–578):
  * Equation (18) and Equation (19) $\leftrightarrow$
    `modifiedLaplacianSingle`, `modifiedLaplacian`,
    `laplacianQuadraticForm_modifiedLaplacianSingle`, `laplacianQuadraticForm_modifiedLaplacian`,
    `algebraicConnectivity_modifiedLaplacian_mono_weights`.

## Statement Discrepancies and Repairs

No statement discrepancies arise in the graph Laplacian, Fiedler value, or node reliability
formulations of Sections III-A, III-B, and III-D (see `## Formalization Notes` in
`Papers/arxiv_2505_00658/README.md`).
-/

public section

namespace Papers.arxiv_2505_00658

open scoped BigOperators

/-! ### Section III-A: Original and Modified Graph Link SNR and Thresholding Models -/

/-- Free-space line-of-sight (LoS) path loss in decibels between two UAVs at distance $d$ with
carrier frequency $f_c$ and speed of light $c$:
$\mathrm{PL}_{a,a'} = 20 \log_{10}(4 \pi f_c d / c)$. -/
noncomputable def uavPathLossDB (f_c d c : ℝ) : ℝ :=
  20 * Real.log (4 * Real.pi * f_c * d / c) / Real.log 10
/-- Definitional unfolding of `uavPathLossDB`. -/
theorem uavPathLossDB_def (f_c d c : ℝ) :
    uavPathLossDB f_c d c = 20 * Real.log (4 * Real.pi * f_c * d / c) / Real.log 10 := by rfl

/-- The free-space UAV-UAV path loss in decibels is strictly increasing in the inter-UAV distance
$d > 0$ for $f_c > 0$ and $c > 0$. -/
theorem uavPathLossDB_strictMono_dist {f_c d₁ d₂ c : ℝ}
    (hf : 0 < f_c) (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    uavPathLossDB f_c d₁ c < uavPathLossDB f_c d₂ c := by
  unfold uavPathLossDB
  have hpi : 0 < 4 * Real.pi * f_c := by positivity
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have harg₁ : 0 < 4 * Real.pi * f_c * d₁ / c := by positivity
  have harg_lt : 4 * Real.pi * f_c * d₁ / c < 4 * Real.pi * f_c * d₂ / c :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hd hpi) hc
  have hlog_lt := Real.log_lt_log harg₁ harg_lt
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlog_lt (by norm_num)) hlog10

/-- The free-space UAV-UAV path loss in decibels is monotonically nondecreasing in distance
$d > 0$ for $f_c > 0$ and $c > 0$. -/
theorem uavPathLossDB_mono_dist {f_c d₁ d₂ c : ℝ}
    (hf : 0 < f_c) (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    uavPathLossDB f_c d₁ c ≤ uavPathLossDB f_c d₂ c := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (uavPathLossDB_strictMono_dist hf hc hd₁ hlt)

/-- UAV-UAV signal-to-noise ratio (SNR) in decibels:
$\gamma^{(\mathrm{UAV})}_{a,a'} = 10 \log_{10} P - \mathrm{PL}_{a,a'} - 10 \log_{10} N_0$. -/
noncomputable def uavSNR_dB (P f_c d c N₀ : ℝ) : ℝ :=
  10 * Real.log P / Real.log 10 - uavPathLossDB f_c d c - 10 * Real.log N₀ / Real.log 10
/-- Definitional unfolding of `uavSNR_dB`. -/
theorem uavSNR_dB_def (P f_c d c N₀ : ℝ) :
    uavSNR_dB P f_c d c N₀ =
      10 * Real.log P / Real.log 10 - uavPathLossDB f_c d c - 10 * Real.log N₀ / Real.log 10 := by
  rfl

/-- UAV-UAV signal-to-noise ratio (SNR) in linear scale:
$\gamma^{(\mathrm{UAV,lin})}_{a,a'} = \frac{P}{N_0} \left(\frac{c}{4 \pi f_c d}\right)^2$. -/
noncomputable def uavSNRLinear (P f_c d c N₀ : ℝ) : ℝ :=
  (P / N₀) * (c / (4 * Real.pi * f_c * d)) ^ 2
/-- Definitional unfolding of `uavSNRLinear`. -/
theorem uavSNRLinear_def (P f_c d c N₀ : ℝ) :
    uavSNRLinear P f_c d c N₀ = (P / N₀) * (c / (4 * Real.pi * f_c * d)) ^ 2 := by rfl
/-- The linear UAV-UAV SNR is strictly positive for positive transmit power, carrier frequency,
distance, speed of light, and noise variance. -/
theorem uavSNRLinear_pos {P f_c d c N₀ : ℝ}
    (hP : 0 < P) (hf : 0 < f_c) (hd : 0 < d) (hc : 0 < c) (hN : 0 < N₀) :
    0 < uavSNRLinear P f_c d c N₀ := by
  unfold uavSNRLinear; positivity

/-- Logarithmic equivalence between the decibel UAV-UAV SNR `uavSNR_dB` and the linear UAV-UAV SNR
`uavSNRLinear`:
$\gamma^{(\mathrm{UAV})}_{a,a'} = 10 \log_{10}(\gamma^{(\mathrm{UAV,lin})}_{a,a'})$. -/
theorem uavSNR_dB_eq_ten_log10_uavSNRLinear {P f_c d c N₀ : ℝ}
    (hP : 0 < P) (hf : 0 < f_c) (hd : 0 < d) (hc : 0 < c) (hN : 0 < N₀) :
    uavSNR_dB P f_c d c N₀ = 10 * Real.log (uavSNRLinear P f_c d c N₀) / Real.log 10 := by
  unfold uavSNR_dB uavPathLossDB uavSNRLinear
  have hpi : 0 < 4 * Real.pi * f_c * d := by positivity
  have hPN : 0 < P / N₀ := div_pos hP hN
  have hratio : 0 < c / (4 * Real.pi * f_c * d) := div_pos hc hpi
  have hsq : 0 < (c / (4 * Real.pi * f_c * d)) ^ 2 := sq_pos_of_pos hratio
  rw [Real.log_mul (ne_of_gt hPN) (ne_of_gt hsq),
    Real.log_div (ne_of_gt hP) (ne_of_gt hN), Real.log_pow, Nat.cast_ofNat,
    Real.log_div (ne_of_gt hc) (ne_of_gt hpi),
    Real.log_div (ne_of_gt hpi) (ne_of_gt hc)]
  ring

/-- The UAV-UAV SNR in decibels is strictly decreasing in the inter-UAV distance $d > 0$. -/
theorem uavSNR_dB_strictAnti_dist (P : ℝ) {f_c d₁ d₂ c : ℝ} (N₀ : ℝ)
    (hf : 0 < f_c) (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    uavSNR_dB P f_c d₂ c N₀ < uavSNR_dB P f_c d₁ c N₀ := by
  unfold uavSNR_dB; linarith [uavPathLossDB_strictMono_dist hf hc hd₁ hd]
/-- The UAV-UAV SNR in decibels is monotonically nonincreasing in the inter-UAV distance $d > 0$. -/
theorem uavSNR_dB_anti_dist (P : ℝ) {f_c d₁ d₂ c : ℝ} (N₀ : ℝ)
    (hf : 0 < f_c) (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    uavSNR_dB P f_c d₂ c N₀ ≤ uavSNR_dB P f_c d₁ c N₀ := by
  unfold uavSNR_dB; linarith [uavPathLossDB_mono_dist hf hc hd₁ hd]

/-- The linear UAV-UAV SNR is monotonically nonincreasing in the inter-UAV distance $d > 0$. -/
theorem uavSNRLinear_anti_dist {P f_c d₁ d₂ c N₀ : ℝ}
    (hP : 0 ≤ P) (hf : 0 < f_c) (hc : 0 < c) (hN : 0 < N₀) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    uavSNRLinear P f_c d₂ c N₀ ≤ uavSNRLinear P f_c d₁ c N₀ := by
  unfold uavSNRLinear
  have hpi : 0 < 4 * Real.pi * f_c := by positivity
  have hden₁ : 0 < 4 * Real.pi * f_c * d₁ := mul_pos hpi hd₁
  have hden_le : 4 * Real.pi * f_c * d₁ ≤ 4 * Real.pi * f_c * d₂ :=
    mul_le_mul_of_nonneg_left hd (le_of_lt hpi)
  have hdiv_le : c / (4 * Real.pi * f_c * d₂) ≤ c / (4 * Real.pi * f_c * d₁) :=
    div_le_div_of_nonneg_left (le_of_lt hc) hden₁ hden_le
  have hdiv_nonneg : 0 ≤ c / (4 * Real.pi * f_c * d₂) := by
    have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd
    positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiv_nonneg hdiv_le 2)
    (div_nonneg hP (le_of_lt hN))

/-- Direct UE-UAV link signal-to-noise ratio (SNR):
$\gamma^{(\mathrm{UA})}_{u,a} =
\frac{p |\sqrt{\beta^{\mathrm{UA}}_{u,a}} h^{\mathrm{UA}}_{u,a}|^2}{N_0}$. -/
noncomputable def ueUavSNR (p β_ua : ℝ) (h_ua : ℂ) (N₀ : ℝ) : ℝ :=
  p * ‖(Real.sqrt β_ua : ℂ) * h_ua‖ ^ 2 / N₀
/-- Definitional unfolding of `ueUavSNR`. -/
theorem ueUavSNR_def (p β_ua : ℝ) (h_ua : ℂ) (N₀ : ℝ) :
    ueUavSNR p β_ua h_ua N₀ = p * ‖(Real.sqrt β_ua : ℂ) * h_ua‖ ^ 2 / N₀ := by rfl
/-- For a nonnegative path-loss factor $\beta^{\mathrm{UA}}_{u,a} \ge 0$, the direct UE-UAV link
SNR simplifies to $\frac{p \beta^{\mathrm{UA}}_{u,a} \|h^{\mathrm{UA}}_{u,a}\|^2}{N_0}$. -/
@[simp]
theorem ueUavSNR_eq {p β_ua : ℝ} (hβ : 0 ≤ β_ua) (h_ua : ℂ) (N₀ : ℝ) :
    ueUavSNR p β_ua h_ua N₀ = p * β_ua * ‖h_ua‖ ^ 2 / N₀ := by
  unfold ueUavSNR
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg β_ua), mul_pow,
    Real.sq_sqrt hβ, ← mul_assoc]
/-- The direct UE-UAV link SNR is nonnegative whenever the transmit power $p$ and noise variance
$N_0$ are nonnegative. -/
theorem ueUavSNR_nonneg {p : ℝ} (hp : 0 ≤ p) (β_ua : ℝ) (h_ua : ℂ) {N₀ : ℝ} (hN : 0 ≤ N₀) :
    0 ≤ ueUavSNR p β_ua h_ua N₀ := by
  unfold ueUavSNR; positivity

/-- Binary thresholded graph edge indicator: equals $1$ if the link SNR/SINR $\gamma$ meets or
exceeds the threshold $\gamma_{\mathrm{th}}$, and $0$ otherwise. -/
noncomputable def edgeIndicator (γ γ_th : ℝ) : ℝ := if γ_th ≤ γ then 1 else 0
/-- Definitional unfolding of `edgeIndicator`. -/
theorem edgeIndicator_def (γ γ_th : ℝ) :
    edgeIndicator γ γ_th = if γ_th ≤ γ then 1 else 0 := by rfl
/-- When $\gamma_{\mathrm{th}} \le \gamma$, the edge indicator equals $1$. -/
@[simp]
theorem edgeIndicator_of_ge {γ γ_th : ℝ} (h : γ_th ≤ γ) :
    edgeIndicator γ γ_th = 1 := by simp [edgeIndicator, h]
/-- When $\gamma < \gamma_{\mathrm{th}}$, the edge indicator equals $0$. -/
@[simp]
theorem edgeIndicator_of_lt {γ γ_th : ℝ} (h : γ < γ_th) :
    edgeIndicator γ γ_th = 0 := by simp [edgeIndicator, not_le_of_gt h]
/-- The edge indicator takes values in $\{0, 1\}$. -/
theorem edgeIndicator_eq_zero_or_one (γ γ_th : ℝ) :
    edgeIndicator γ γ_th = 0 ∨ edgeIndicator γ γ_th = 1 := by
  unfold edgeIndicator; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
/-- The edge indicator is always nonnegative. -/
theorem edgeIndicator_nonneg (γ γ_th : ℝ) : 0 ≤ edgeIndicator γ γ_th := by
  unfold edgeIndicator; split_ifs <;> norm_num
/-- The edge indicator is bounded above by $1$. -/
theorem edgeIndicator_le_one (γ γ_th : ℝ) : edgeIndicator γ γ_th ≤ 1 := by
  unfold edgeIndicator; split_ifs <;> norm_num

/-- Thresholded graph edge weight: equals $\gamma$ if the link SNR/SINR $\gamma$ meets or exceeds
the threshold $\gamma_{\mathrm{th}}$, and $0$ otherwise. -/
noncomputable def thresholdedEdgeWeight (γ γ_th : ℝ) : ℝ := if γ_th ≤ γ then γ else 0
/-- Definitional unfolding of `thresholdedEdgeWeight`. -/
theorem thresholdedEdgeWeight_def (γ γ_th : ℝ) :
    thresholdedEdgeWeight γ γ_th = if γ_th ≤ γ then γ else 0 := by rfl
/-- When $\gamma_{\mathrm{th}} \le \gamma$, the thresholded edge weight equals $\gamma$. -/
@[simp]
theorem thresholdedEdgeWeight_of_ge {γ γ_th : ℝ} (h : γ_th ≤ γ) :
    thresholdedEdgeWeight γ γ_th = γ := by simp [thresholdedEdgeWeight, h]
/-- When $\gamma < \gamma_{\mathrm{th}}$, the thresholded edge weight equals $0$. -/
@[simp]
theorem thresholdedEdgeWeight_of_lt {γ γ_th : ℝ} (h : γ < γ_th) :
    thresholdedEdgeWeight γ γ_th = 0 := by simp [thresholdedEdgeWeight, not_le_of_gt h]
/-- The thresholded edge weight factors as $\gamma$ times the binary edge indicator. -/
theorem thresholdedEdgeWeight_eq_mul_edgeIndicator (γ γ_th : ℝ) :
    thresholdedEdgeWeight γ γ_th = γ * edgeIndicator γ γ_th := by
  unfold thresholdedEdgeWeight edgeIndicator; split_ifs <;> ring
/-- For a nonnegative threshold $\gamma_{\mathrm{th}} \ge 0$, the thresholded edge weight is
nonnegative. -/
theorem thresholdedEdgeWeight_nonneg {γ γ_th : ℝ} (hth : 0 ≤ γ_th) :
    0 ≤ thresholdedEdgeWeight γ γ_th := by
  unfold thresholdedEdgeWeight
  split_ifs with h
  · exact le_trans hth h
  · exact le_rfl
/-- For a nonnegative threshold $\gamma_{\mathrm{th}} \ge 0$, the thresholded edge weight is
monotonically nondecreasing in the link SNR/SINR $\gamma$. -/
theorem thresholdedEdgeWeight_mono {γ₁ γ₂ γ_th : ℝ} (hth : 0 ≤ γ_th) (hγ : γ₁ ≤ γ₂) :
    thresholdedEdgeWeight γ₁ γ_th ≤ thresholdedEdgeWeight γ₂ γ_th := by
  unfold thresholdedEdgeWeight
  by_cases h₁ : γ_th ≤ γ₁
  · have h₂ : γ_th ≤ γ₂ := le_trans h₁ hγ
    simp only [h₁, h₂, ↓reduceIte]
    exact hγ
  · by_cases h₂ : γ_th ≤ γ₂
    · simp only [h₁, h₂, ↓reduceIte]
      exact le_trans hth h₂
    · simp only [h₁, h₂, ↓reduceIte, le_rfl]

/-! ### Section III-A: Incidence Vectors, Rank-1 Edge Laplacians, and Weighted Graph Laplacian -/

/-- Incidence vector $\mathbf{a}_{u,v} \in \mathbb{R}^V$ of an oriented edge from vertex $u$ to
vertex $v$: equals $+1$ at $u$, $-1$ at $v$ (when $u \ne v$), and $0$ elsewhere. -/
def incidenceVec {V : Type*} [DecidableEq V] (u v : V) (x : V) : ℝ :=
  (if x = u then 1 else 0) - (if x = v then 1 else 0)
/-- Definitional unfolding of `incidenceVec`. -/
theorem incidenceVec_def {V : Type*} [DecidableEq V] (u v x : V) :
    incidenceVec u v x = (if x = u then 1 else 0) - (if x = v then 1 else 0) := by rfl
/-- The incidence vector of a self-loop $(u, u)$ is identically zero. -/
@[simp]
theorem incidenceVec_self {V : Type*} [DecidableEq V] (u x : V) : incidenceVec u u x = 0 := by
  unfold incidenceVec; ring
/-- For $u \ne v$, the incidence vector $\mathbf{a}_{u,v}$ evaluates to $1$ at $u$. -/
theorem incidenceVec_fst {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) :
    incidenceVec u v u = 1 := by simp [incidenceVec, h]
/-- For $u \ne v$, the incidence vector $\mathbf{a}_{u,v}$ evaluates to $-1$ at $v$. -/
theorem incidenceVec_snd {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) :
    incidenceVec u v v = -1 := by simp [incidenceVec, Ne.symm h]
/-- At any vertex $x \notin \{u, v\}$, the incidence vector $\mathbf{a}_{u,v}$ evaluates to $0$. -/
theorem incidenceVec_other {V : Type*} [DecidableEq V] {u v x : V} (hu : x ≠ u) (hv : x ≠ v) :
    incidenceVec u v x = 0 := by simp [incidenceVec, hu, hv]
/-- Reversing the orientation of an edge negates its incidence vector. -/
theorem incidenceVec_swap {V : Type*} [DecidableEq V] (u v x : V) :
    incidenceVec v u x = -incidenceVec u v x := by
  unfold incidenceVec; ring
/-- Every edge incidence vector is orthogonal to the all-ones vector:
$\sum_{x \in V} a_{u,v}(x) = 0$. -/
@[simp]
theorem sum_incidenceVec {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    ∑ x : V, incidenceVec u v x = 0 := by simp [incidenceVec]
/-- Inner product of an edge incidence vector $\mathbf{a}_{u,v}$ with any vertex function
$f : V \to \mathbb{R}$ equals the potential difference $f(u) - f(v)$. -/
theorem sum_incidenceVec_mul {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (f : V → ℝ) :
    ∑ x : V, incidenceVec u v x * f x = f u - f v := by
  have h1 :
      (∑ x : V, incidenceVec u v x * f x) =
        (∑ x : V, if x = u then f x else 0) - (∑ x : V, if x = v then f x else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold incidenceVec; split_ifs <;> ring
  simp [h1]

/-- Rank-1 edge Laplacian matrix
$\omega \mathbf{a}_{u,v} \mathbf{a}_{u,v}^T \in \mathbb{R}^{V \times V}$ associated with an edge
connecting $u$ and $v$ of weight $\omega$. -/
def edgeLaplacian {V : Type*} [DecidableEq V] (u v : V) (ω : ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ ω * incidenceVec u v x * incidenceVec u v y
/-- Definitional unfolding of `edgeLaplacian`. -/
theorem edgeLaplacian_def {V : Type*} [DecidableEq V] (u v : V) (ω : ℝ) :
    edgeLaplacian u v ω = Matrix.of fun x y ↦ ω * incidenceVec u v x * incidenceVec u v y := by
  rfl
/-- Entrywise evaluation of `edgeLaplacian`. -/
@[simp]
theorem edgeLaplacian_apply {V : Type*} [DecidableEq V] (u v : V) (ω : ℝ) (x y : V) :
    edgeLaplacian u v ω x y = ω * incidenceVec u v x * incidenceVec u v y := by rfl
/-- The rank-1 edge Laplacian of a self-loop $(u, u)$ is the zero matrix. -/
@[simp]
theorem edgeLaplacian_self {V : Type*} [DecidableEq V] (u : V) (ω : ℝ) :
    edgeLaplacian u u ω = 0 := by ext x y; simp
/-- The rank-1 edge Laplacian with weight $0$ is the zero matrix. -/
@[simp]
theorem edgeLaplacian_zero {V : Type*} [DecidableEq V] (u v : V) : edgeLaplacian u v 0 = 0 := by
  ext x y; simp
/-- The rank-1 edge Laplacian is independent of edge orientation:
$\omega \mathbf{a}_{v,u} \mathbf{a}_{v,u}^T = \omega \mathbf{a}_{u,v} \mathbf{a}_{u,v}^T$. -/
theorem edgeLaplacian_swap {V : Type*} [DecidableEq V] (u v : V) (ω : ℝ) :
    edgeLaplacian v u ω = edgeLaplacian u v ω := by
  ext x y
  rw [edgeLaplacian_apply, edgeLaplacian_apply, incidenceVec_swap v u x,
    incidenceVec_swap v u y]
  ring
/-- Linearity of `edgeLaplacian` in the edge weight $\omega$ (addition). -/
theorem edgeLaplacian_add {V : Type*} [DecidableEq V] (u v : V) (ω₁ ω₂ : ℝ) :
    edgeLaplacian u v (ω₁ + ω₂) = edgeLaplacian u v ω₁ + edgeLaplacian u v ω₂ := by
  ext x y; simp only [edgeLaplacian_apply, Matrix.add_apply]; ring
/-- Linearity of `edgeLaplacian` in the edge weight $\omega$ (scalar multiplication). -/
theorem edgeLaplacian_smul {V : Type*} [DecidableEq V] (u v : V) (c ω : ℝ) :
    edgeLaplacian u v (c * ω) = c • edgeLaplacian u v ω := by
  ext x y; simp only [edgeLaplacian_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- For $u \ne v$, the $(u, u)$ diagonal entry of `edgeLaplacian u v ω` is $\omega$. -/
theorem edgeLaplacian_diag_fst {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) (ω : ℝ) :
    edgeLaplacian u v ω u u = ω := by simp [incidenceVec_fst h]
/-- For $u \ne v$, the $(v, v)$ diagonal entry of `edgeLaplacian u v ω` is $\omega$. -/
theorem edgeLaplacian_diag_snd {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) (ω : ℝ) :
    edgeLaplacian u v ω v v = ω := by simp [incidenceVec_snd h]
/-- For $u \ne v$, the $(u, v)$ off-diagonal entry of `edgeLaplacian u v ω` is $-\omega$. -/
theorem edgeLaplacian_offDiag_fst_snd {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) (ω : ℝ) :
    edgeLaplacian u v ω u v = -ω := by simp [incidenceVec_fst h, incidenceVec_snd h]
/-- For $u \ne v$, the $(v, u)$ off-diagonal entry of `edgeLaplacian u v ω` is $-\omega$. -/
theorem edgeLaplacian_offDiag_snd_fst {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) (ω : ℝ) :
    edgeLaplacian u v ω v u = -ω := by simp [incidenceVec_fst h, incidenceVec_snd h]
/-- If $x \notin \{u, v\}$, row $x$ of `edgeLaplacian u v ω` vanishes identically. -/
theorem edgeLaplacian_eq_zero_of_ne_left {V : Type*} [DecidableEq V] {u v x : V}
    (hx₁ : x ≠ u) (hx₂ : x ≠ v) (ω : ℝ) (y : V) : edgeLaplacian u v ω x y = 0 := by
  simp [incidenceVec_other hx₁ hx₂]
/-- If $y \notin \{u, v\}$, column $y$ of `edgeLaplacian u v ω` vanishes identically. -/
theorem edgeLaplacian_eq_zero_of_ne_right {V : Type*} [DecidableEq V] {u v y : V}
    (hy₁ : y ≠ u) (hy₂ : y ≠ v) (ω : ℝ) (x : V) : edgeLaplacian u v ω x y = 0 := by
  simp [incidenceVec_other hy₁ hy₂]
/-- Every rank-1 edge Laplacian matrix is symmetric. -/
@[simp]
theorem edgeLaplacian_transpose {V : Type*} [DecidableEq V] (u v : V) (ω : ℝ) :
    (edgeLaplacian u v ω).transpose = edgeLaplacian u v ω := by
  ext x y; simp only [Matrix.transpose_apply, edgeLaplacian_apply]; ring
/-- Every row of a rank-1 edge Laplacian sums to zero. -/
theorem sum_edgeLaplacian_row {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (ω : ℝ) (x : V) :
    ∑ y : V, edgeLaplacian u v ω x y = 0 := by
  simp only [edgeLaplacian_apply, ← Finset.mul_sum, sum_incidenceVec, mul_zero]
/-- Every column of a rank-1 edge Laplacian sums to zero. -/
theorem sum_edgeLaplacian_col {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (ω : ℝ) (y : V) :
    ∑ x : V, edgeLaplacian u v ω x y = 0 := by
  have h :
      (∑ x : V, edgeLaplacian u v ω x y) =
        (ω * incidenceVec u v y) * (∑ x : V, incidenceVec u v x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [edgeLaplacian_apply]; ring
  rw [h, sum_incidenceVec, mul_zero]

/-- Quadratic form $x^T \mathbf{L} x = \sum_{u \in V} \sum_{v \in V} x(u) L(u, v) x(v)$ of a
matrix $\mathbf{L} \in \mathbb{R}^{V \times V}$ evaluated on a vertex vector
$x : V \to \mathbb{R}$. -/
def laplacianQuadraticForm {V : Type*} [Fintype V] (L : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, x u * L u v * x v
/-- Definitional unfolding of `laplacianQuadraticForm`. -/
theorem laplacianQuadraticForm_def {V : Type*} [Fintype V] (L : Matrix V V ℝ) (x : V → ℝ) :
    laplacianQuadraticForm L x = ∑ u : V, ∑ v : V, x u * L u v * x v := by rfl
/-- The quadratic form of the zero matrix vanishes identically. -/
@[simp]
theorem laplacianQuadraticForm_zero {V : Type*} [Fintype V] (x : V → ℝ) :
    laplacianQuadraticForm (0 : Matrix V V ℝ) x = 0 := by simp [laplacianQuadraticForm]
/-- Additivity of `laplacianQuadraticForm` in the matrix argument. -/
theorem laplacianQuadraticForm_add {V : Type*} [Fintype V] (L₁ L₂ : Matrix V V ℝ) (x : V → ℝ) :
    laplacianQuadraticForm (L₁ + L₂) x =
      laplacianQuadraticForm L₁ x + laplacianQuadraticForm L₂ x := by
  unfold laplacianQuadraticForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.add_apply]; ring
/-- Homogeneity of `laplacianQuadraticForm` under scalar multiplication of the matrix. -/
theorem laplacianQuadraticForm_smul {V : Type*} [Fintype V] (c : ℝ) (L : Matrix V V ℝ)
    (x : V → ℝ) :
    laplacianQuadraticForm (c • L) x = c * laplacianQuadraticForm L x := by
  unfold laplacianQuadraticForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]; ring
/-- Linearity of `laplacianQuadraticForm` over finite sums of matrices. -/
theorem laplacianQuadraticForm_sum {V ι : Type*} [Fintype V] (s : Finset ι)
    (L : ι → Matrix V V ℝ) (x : V → ℝ) :
    laplacianQuadraticForm (∑ i ∈ s, L i) x =
      ∑ i ∈ s, laplacianQuadraticForm (L i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, laplacianQuadraticForm_add, ih, Finset.sum_insert ha]
/-- The quadratic form of a rank-1 edge Laplacian $\omega \mathbf{a}_{u,v} \mathbf{a}_{u,v}^T$
evaluated on $f : V \to \mathbb{R}$ equals $\omega (f(u) - f(v))^2$. -/
theorem laplacianQuadraticForm_edgeLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (ω : ℝ) (f : V → ℝ) :
    laplacianQuadraticForm (edgeLaplacian u v ω) f = ω * (f u - f v) ^ 2 := by
  unfold laplacianQuadraticForm
  have hinner (x : V) :
      (∑ y : V, f x * edgeLaplacian u v ω x y * f y) =
        ω * (incidenceVec u v x * f x) * (∑ y : V, incidenceVec u v y * f y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [edgeLaplacian_apply]; ring
  simp_rw [hinner, sum_incidenceVec_mul]
  have houter :
      (∑ x : V, ω * (incidenceVec u v x * f x) * (f u - f v)) =
        ω * (f u - f v) * (∑ x : V, incidenceVec u v x * f x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [houter, sum_incidenceVec_mul]
  ring
/-- A rank-1 edge Laplacian with nonnegative weight $\omega \ge 0$ has a nonnegative quadratic
form. -/
theorem laplacianQuadraticForm_edgeLaplacian_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {ω : ℝ} (hω : 0 ≤ ω) (f : V → ℝ) :
    0 ≤ laplacianQuadraticForm (edgeLaplacian u v ω) f := by
  rw [laplacianQuadraticForm_edgeLaplacian]
  exact mul_nonneg hω (sq_nonneg (f u - f v))

/-- Entrywise weighted graph Laplacian matrix $\mathbf{L}(W) \in \mathbb{R}^{V \times V}$ of a
weighted graph with edge weight function $W : V \to V \to \mathbb{R}$:
$L(u, u) = \sum_{s \ne u} W(u, s)$ on the diagonal, and $L(u, v) = -W(u, v)$ off the diagonal. -/
def graphLaplacian {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = v then ∑ s ∈ Finset.univ.erase u, W u s else -W u v
/-- Definitional unfolding of `graphLaplacian`. -/
theorem graphLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) :
    graphLaplacian W =
      Matrix.of fun u v ↦ if u = v then ∑ s ∈ Finset.univ.erase u, W u s else -W u v := by rfl
/-- Entrywise evaluation of `graphLaplacian`. -/
@[simp]
theorem graphLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (u v : V) :
    graphLaplacian W u v = if u = v then ∑ s ∈ Finset.univ.erase u, W u s else -W u v := by rfl
/-- Diagonal entry of `graphLaplacian`. -/
theorem graphLaplacian_diag {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (u : V) :
    graphLaplacian W u u = ∑ s ∈ Finset.univ.erase u, W u s := by simp [graphLaplacian]
/-- Off-diagonal entry of `graphLaplacian` for $u \ne v$. -/
theorem graphLaplacian_offDiag {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    {u v : V} (h : u ≠ v) :
    graphLaplacian W u v = -W u v := by simp [graphLaplacian, h]
/-- Linearity of `graphLaplacian` with respect to pointwise addition of weight functions. -/
theorem graphLaplacian_add {V : Type*} [Fintype V] [DecidableEq V] (W₁ W₂ : V → V → ℝ) :
    graphLaplacian (fun u v ↦ W₁ u v + W₂ u v) = graphLaplacian W₁ + graphLaplacian W₂ := by
  ext u v
  simp only [graphLaplacian_apply, Matrix.add_apply]
  split_ifs
  · rw [Finset.sum_add_distrib]
  · ring
/-- Linearity of `graphLaplacian` over finite sums of weight functions. -/
theorem graphLaplacian_sum {V ι : Type*} [Fintype V] [DecidableEq V] (s : Finset ι)
    (W : ι → V → V → ℝ) :
    graphLaplacian (fun u v ↦ ∑ i ∈ s, W i u v) = ∑ i ∈ s, graphLaplacian (W i) := by
  ext u v
  rw [graphLaplacian_apply, Matrix.sum_apply]
  by_cases h : u = v
  · subst h
    simp only [↓reduceIte, graphLaplacian_diag]
    exact Finset.sum_comm
  · simp only [h, ↓reduceIte, graphLaplacian_offDiag _ h, Finset.sum_neg_distrib]
/-- For a symmetric weight function $W(u, v) = W(v, u)$, the weighted graph Laplacian is
symmetric. -/
theorem graphLaplacian_transpose {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hW : ∀ u v, W u v = W v u) :
    (graphLaplacian W).transpose = graphLaplacian W := by
  ext u v
  simp only [Matrix.transpose_apply, graphLaplacian_apply]
  by_cases h : u = v
  · subst h; simp
  · have hvu : v ≠ u := Ne.symm h
    simp [h, hvu, hW v u]
/-- Every row of the weighted graph Laplacian sums to zero: $\mathbf{L} \mathbf{1} = \mathbf{0}$. -/
theorem sum_graphLaplacian_row {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (u : V) :
    ∑ v : V, graphLaplacian W u v = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), graphLaplacian_diag]
  have hrest :
      ∑ v ∈ Finset.univ.erase u, graphLaplacian W u v =
        -(∑ s ∈ Finset.univ.erase u, W u s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact graphLaplacian_offDiag W (Finset.ne_of_mem_erase hv).symm
  rw [hrest, add_neg_cancel]
/-- Fundamental row-incidence identity: for any weight function $W : V \to V \to \mathbb{R}$ and
vertices $x, y \in V$, $\sum_{v \in V} W(x, v) a_{x,v}(y) = L(W)(x, y)$. -/
theorem sum_mul_incidenceVec_eq_graphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (x y : V) :
    ∑ v : V, W x v * incidenceVec x v y = graphLaplacian W x y := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), incidenceVec_self, mul_zero,
    zero_add, graphLaplacian_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [incidenceVec_fst (Finset.ne_of_mem_erase hv).symm, mul_one]
  · simp only [hxy, ↓reduceIte]
    have hyx : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase x) _ hyx, incidenceVec_snd hxy, mul_neg_one]
    have hzero :
        ∑ v ∈ (Finset.univ.erase x).erase y, W x v * incidenceVec x v y = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvy : y ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
      rw [incidenceVec_other (Ne.symm hxy) hvy, mul_zero]
    rw [hzero, add_zero]
/-- Each rank-1 edge Laplacian for $u \ne v$ coincides with the entrywise `graphLaplacian` of the
single undirected edge $\{u, v\}$ with weight $\omega$. -/
theorem edgeLaplacian_eq_graphLaplacian_single {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (ω : ℝ) :
    edgeLaplacian u v ω =
      graphLaplacian (fun x y ↦ if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then ω else 0) := by
  ext x y
  rw [← sum_mul_incidenceVec_eq_graphLaplacian, edgeLaplacian_apply]
  have hsplit (z : V) :
      (if (u = x ∧ v = z) ∨ (u = z ∧ v = x) then ω else 0) * incidenceVec x z y =
        (if z = v then if x = u then ω * incidenceVec u v y else 0 else 0) +
          (if z = u then if x = v then -ω * incidenceVec u v y else 0 else 0) := by
    by_cases hxu : x = u
    · subst hxu
      by_cases hzv : z = v
      · subst hzv
        simp only [huv, huv.symm, and_self, true_or, ↓reduceIte]
        ring
      · simp only [hzv, Ne.symm hzv, huv, huv.symm, and_false, or_self, ↓reduceIte,
          ite_self, zero_mul, add_zero]
    · by_cases hxv : x = v
      · subst hxv
        by_cases hzu : z = u
        · subst hzu
          rw [incidenceVec_swap x z y]
          simp only [huv, huv.symm, and_self, or_true, ↓reduceIte]
          ring
        · simp only [hzu, Ne.symm hzu, hxu, Ne.symm hxu, false_and, or_self, ↓reduceIte,
            ite_self, zero_mul, add_zero]
      · simp only [hxu, Ne.symm hxu, hxv, Ne.symm hxv, false_and, and_false, or_self,
          ↓reduceIte, ite_self, zero_mul, add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [incidenceVec_def u v x]
  split_ifs <;> ring
/-- Undirected edge-weight function induced by an indexed list of edges $E$ with endpoints
$\mathrm{src}(l), \mathrm{dst}(l)$ and weights $\omega(l)$. -/
def edgeListWeight {V ι : Type*} [DecidableEq V] (E : Finset ι) (src dst : ι → V)
    (ω : ι → ℝ) (u v : V) : ℝ :=
  ∑ l ∈ E, if (src l = u ∧ dst l = v) ∨ (src l = v ∧ dst l = u) then ω l else 0
/-- Definitional unfolding of `edgeListWeight`. -/
theorem edgeListWeight_def {V ι : Type*} [DecidableEq V] (E : Finset ι) (src dst : ι → V)
    (ω : ι → ℝ) (u v : V) :
    edgeListWeight E src dst ω u v =
      ∑ l ∈ E, if (src l = u ∧ dst l = v) ∨ (src l = v ∧ dst l = u) then ω l else 0 := by rfl
/-- For any finite list of non-loop edges $E$, the sum of rank-1 edge Laplacians
$\sum_{l \in E} \omega_l \mathbf{a}_l \mathbf{a}_l^T$ equals the entrywise `graphLaplacian` of
the induced undirected weight function `edgeListWeight E src dst ω`. -/
theorem sum_edgeLaplacian_eq_graphLaplacian_edgeList {V ι : Type*} [Fintype V] [DecidableEq V]
    (E : Finset ι) (src dst : ι → V) (ω : ι → ℝ) (hE : ∀ l ∈ E, src l ≠ dst l) :
    ∑ l ∈ E, edgeLaplacian (src l) (dst l) (ω l) =
      graphLaplacian (edgeListWeight E src dst ω) := by
  unfold edgeListWeight
  rw [graphLaplacian_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  exact edgeLaplacian_eq_graphLaplacian_single (hE l hl) (ω l)
/-- Incidence matrix $\mathbf{A} \in \mathbb{R}^{V \times E}$ whose column $l$ is the edge
incidence vector $\mathbf{a}_l = \mathrm{incidenceVec}(\mathrm{src}(l), \mathrm{dst}(l))$. -/
def incidenceMatrix {V E : Type*} [DecidableEq V] (src dst : E → V) : Matrix V E ℝ :=
  Matrix.of fun v l ↦ incidenceVec (src l) (dst l) v
/-- Entrywise evaluation of `incidenceMatrix`. -/
@[simp]
theorem incidenceMatrix_apply {V E : Type*} [DecidableEq V] (src dst : E → V) (v : V) (l : E) :
    incidenceMatrix src dst v l = incidenceVec (src l) (dst l) v := by rfl
/-- Explicit matrix-product form of Equation (12):
$\mathbf{A}\,\mathrm{diag}(\mathbf{w})\,\mathbf{A}^T = \sum_{l \in E} \omega_l \mathbf{a}_l
\mathbf{a}_l^T$. -/
theorem incidenceMatrix_mul_diagonal_mul_transpose {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) (ω : E → ℝ) :
    incidenceMatrix src dst * Matrix.diagonal ω * (incidenceMatrix src dst).transpose =
      ∑ l : E, edgeLaplacian (src l) (dst l) (ω l) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
    incidenceMatrix_apply, edgeLaplacian_apply]
  have hrow (l : E) :
      (∑ k : E, incidenceVec (src k) (dst k) x * (if k = l then ω k else 0)) =
        incidenceVec (src l) (dst l) x * ω l := by
    simp
  simp_rw [hrow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring
/-- Equation (12): for any finite non-loop edge set $E$,
$\mathbf{A}\,\mathrm{diag}(\mathbf{w})\,\mathbf{A}^T = \mathbf{L}(\mathrm{edgeListWeight})$. -/
theorem incidenceMatrix_mul_diagonal_mul_transpose_eq_graphLaplacian {V E : Type*} [Fintype V]
    [Fintype E] [DecidableEq V] [DecidableEq E] (src dst : E → V) (ω : E → ℝ)
    (hE : ∀ l : E, src l ≠ dst l) :
    incidenceMatrix src dst * Matrix.diagonal ω * (incidenceMatrix src dst).transpose =
      graphLaplacian (edgeListWeight Finset.univ src dst ω) := by
  rw [incidenceMatrix_mul_diagonal_mul_transpose,
    sum_edgeLaplacian_eq_graphLaplacian_edgeList Finset.univ src dst ω (fun l _ ↦ hE l)]
/-- For any symmetric weight function $W : V \to V \to \mathbb{R}$, summing the rank-1 edge
Laplacians over all ordered vertex pairs $(u, v) \in V \times V$ equals twice the weighted graph
Laplacian: $\sum_{u, v \in V} W(u, v) \mathbf{a}_{u,v} \mathbf{a}_{u,v}^T = 2 \mathbf{L}(W)$. -/
theorem sum_edgeLaplacian_eq_two_smul_graphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ u v, W u v = W v u) :
    (∑ u : V, ∑ v : V, edgeLaplacian u v (W u v)) = (2 : ℝ) • graphLaplacian W := by
  ext x y
  simp only [Matrix.sum_apply, edgeLaplacian_apply, Matrix.smul_apply, smul_eq_mul]
  have hsplit (u v : V) :
      W u v * incidenceVec u v x * incidenceVec u v y =
        (if x = u then W u v * incidenceVec u v y else 0) +
          (if x = v then W v u * incidenceVec v u y else 0) := by
    rw [incidenceVec_swap v u y, hW v u, incidenceVec_def u v x]
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 :
      (∑ u : V, ∑ v : V, if x = u then W u v * incidenceVec u v y else 0) =
        graphLaplacian W x y := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_mul_incidenceVec_eq_graphLaplacian W x y
  have h2 :
      (∑ u : V, ∑ v : V, if x = v then W v u * incidenceVec v u y else 0) =
        graphLaplacian W x y := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_mul_incidenceVec_eq_graphLaplacian W x y
  rw [h1, h2, two_mul]
/-- The entrywise weighted graph Laplacian equals one-half the sum of rank-1 edge Laplacians
over all ordered vertex pairs $(u, v) \in V \times V$. -/
theorem graphLaplacian_eq_half_sum_edgeLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ u v, W u v = W v u) :
    graphLaplacian W = (1 / 2 : ℝ) • ∑ u : V, ∑ v : V, edgeLaplacian u v (W u v) := by
  rw [sum_edgeLaplacian_eq_two_smul_graphLaplacian hW, smul_smul]; norm_num
/-- Fundamental quadratic form identity for the weighted graph Laplacian: for any symmetric weight
function $W$ and vertex potential $x : V \to \mathbb{R}$,
$x^T \mathbf{L}(W) x = \frac{1}{2} \sum_{u \in V} \sum_{v \in V} W(u, v) (x(u) - x(v))^2$. -/
theorem laplacianQuadraticForm_graphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ u v, W u v = W v u) (x : V → ℝ) :
    laplacianQuadraticForm (graphLaplacian W) x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 := by
  rw [graphLaplacian_eq_half_sum_edgeLaplacian hW, laplacianQuadraticForm_smul]
  congr 1
  rw [laplacianQuadraticForm_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [laplacianQuadraticForm_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact laplacianQuadraticForm_edgeLaplacian u v (W u v) x
/-- For any symmetric nonnegative weight function $W(u, v) \ge 0$, the weighted graph Laplacian
is positive semidefinite: $x^T \mathbf{L}(W) x \ge 0$ for all $x : V \to \mathbb{R}$. -/
theorem laplacianQuadraticForm_graphLaplacian_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW_symm : ∀ u v, W u v = W v u) (hW_nonneg : ∀ u v, 0 ≤ W u v)
    (x : V → ℝ) :
    0 ≤ laplacianQuadraticForm (graphLaplacian W) x := by
  rw [laplacianQuadraticForm_graphLaplacian hW_symm]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  exact mul_nonneg (hW_nonneg u v) (sq_nonneg (x u - x v))
/-- The quadratic form of the weighted graph Laplacian vanishes on every constant vector
$x(v) = c$. -/
@[simp]
theorem laplacianQuadraticForm_graphLaplacian_const {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (c : ℝ) :
    laplacianQuadraticForm (graphLaplacian W) (fun _ ↦ c) = 0 := by
  rw [laplacianQuadraticForm_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have h1 :
      (∑ v : V, c * graphLaplacian W u v * c) =
        c * c * (∑ v : V, graphLaplacian W u v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h1, sum_graphLaplacian_row, mul_zero]

/-! ### Section III-A & III-B: Algebraic Connectivity (Fiedler Value) $\lambda_2$ -/

/-- The Fiedler test-vector sphere of unit vectors orthogonal to the all-ones vector $\mathbf{1}$:
$\{x : V \to \mathbb{R} \mid \sum_{v \in V} x(v) = 0 \text{ and } \sum_{v \in V} x(v)^2 = 1\}$. -/
def FiedlerSphere (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x : V → ℝ | (∑ v : V, x v = 0) ∧ (∑ v : V, (x v) ^ 2 = 1)}
/-- Membership characterization for `FiedlerSphere`. -/
@[simp]
theorem mem_FiedlerSphere_iff {V : Type*} [Fintype V] (x : V → ℝ) :
    x ∈ FiedlerSphere V ↔ (∑ v : V, x v = 0) ∧ (∑ v : V, (x v) ^ 2 = 1) := by rfl
/-- Canonical unit test vector supported on a pair of distinct vertices $(u, v)$:
equals $+\frac{1}{\sqrt{2}}$ at $u$, $-\frac{1}{\sqrt{2}}$ at $v$, and $0$ elsewhere. -/
noncomputable def fiedlerPairVec {V : Type*} [DecidableEq V] (u v : V) (x : V) : ℝ :=
  if x = u then 1 / Real.sqrt 2 else if x = v then -1 / Real.sqrt 2 else 0
/-- Definitional unfolding of `fiedlerPairVec`. -/
theorem fiedlerPairVec_def {V : Type*} [DecidableEq V] (u v x : V) :
    fiedlerPairVec u v x =
      if x = u then 1 / Real.sqrt 2 else if x = v then -1 / Real.sqrt 2 else 0 := by rfl
/-- Note that `fiedlerPairVec u v` is $(1 / \sqrt{2})$ times the edge incidence vector
`incidenceVec u v` whenever $u \ne v$. -/
theorem fiedlerPairVec_eq_div_sqrt_two_mul_incidenceVec {V : Type*} [DecidableEq V]
    {u v : V} (huv : u ≠ v) (x : V) :
    fiedlerPairVec u v x = (1 / Real.sqrt 2) * incidenceVec u v x := by
  unfold fiedlerPairVec incidenceVec
  by_cases hxu : x = u
  · subst hxu; simp only [↓reduceIte, huv]; ring
  · by_cases hxv : x = v
    · subst hxv; simp only [hxu, ↓reduceIte]; ring
    · simp only [hxu, hxv, ↓reduceIte]; ring
/-- For any pair of distinct vertices $u \ne v$, `fiedlerPairVec u v` lies in `FiedlerSphere V`. -/
theorem fiedlerPairVec_mem_FiedlerSphere {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    fiedlerPairVec u v ∈ FiedlerSphere V := by
  rw [mem_FiedlerSphere_iff]
  constructor
  · have h1 :
        (∑ x : V, fiedlerPairVec u v x) =
          (1 / Real.sqrt 2) * (∑ x : V, incidenceVec u v x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact fiedlerPairVec_eq_div_sqrt_two_mul_incidenceVec huv x
    rw [h1, sum_incidenceVec, mul_zero]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hvu : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase u) _ hvu]
    have hu_val : fiedlerPairVec u v u = 1 / Real.sqrt 2 := by simp [fiedlerPairVec]
    have hv_val : fiedlerPairVec u v v = -1 / Real.sqrt 2 := by simp [fiedlerPairVec, huv.symm]
    have hrest :
        ∑ x ∈ (Finset.univ.erase u).erase v, (fiedlerPairVec u v x) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [fiedlerPairVec, hxu, hxv]
    rw [hu_val, hv_val, hrest, add_zero, div_pow, div_pow, neg_sq, one_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
/-- Whenever there exist two distinct vertices $u \ne v$ in $V$, `FiedlerSphere V` is nonempty. -/
theorem fiedlerSphere_nonempty_of_ne {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    (FiedlerSphere V).Nonempty := by
  classical
  exact ⟨fiedlerPairVec u v, fiedlerPairVec_mem_FiedlerSphere huv⟩
/-- Whenever $|V| \ge 2$, the Fiedler test-vector sphere `FiedlerSphere V` is nonempty. -/
theorem fiedlerSphere_nonempty {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    (FiedlerSphere V).Nonempty := by
  have h1 : 1 < Fintype.card V := by omega
  rcases Fintype.one_lt_card_iff.mp h1 with ⟨u, v, huv⟩
  exact fiedlerSphere_nonempty_of_ne huv
/-- Identification of `laplacianQuadraticForm L x` with the standard matrix bilinear form
$x \cdot (\mathbf{L} x)$. -/
theorem laplacianQuadraticForm_eq_dotProduct_mulVec {V : Type*} [Fintype V]
    (L : Matrix V V ℝ) (x : V → ℝ) :
    laplacianQuadraticForm L x = x ⬝ᵥ L.mulVec x := by
  rw [laplacianQuadraticForm_def, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by ring
/-- Canonical Courant-Fischer algebraic connectivity (Fiedler value) $\lambda_2(\mathbf{L})$ of a
matrix $\mathbf{L} \in \mathbb{R}^{V \times V}$, reusing `Matrix.fiedlerValue`. -/
noncomputable abbrev algebraicConnectivity {V : Type*} [Fintype V] (L : Matrix V V ℝ) : ℝ :=
  Matrix.fiedlerValue L
/-- Equivalence of `algebraicConnectivity` with the `FiedlerSphere` Rayleigh infimum. -/
theorem algebraicConnectivity_def {V : Type*} [Fintype V] (L : Matrix V V ℝ) :
    algebraicConnectivity L = sInf (laplacianQuadraticForm L '' FiedlerSphere V) := by
  rw [algebraicConnectivity, Matrix.fiedlerValue_def]
  congr 1
  ext r
  simp only [Set.mem_image, mem_FiedlerSphere_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hsq, hsum, rfl⟩
    exact ⟨u, ⟨hsum, hsq⟩, laplacianQuadraticForm_eq_dotProduct_mulVec L u⟩
  · rintro ⟨u, ⟨hsum, hsq⟩, rfl⟩
    exact ⟨u, hsq, hsum, laplacianQuadraticForm_eq_dotProduct_mulVec L u⟩
/-- If the quadratic form of $\mathbf{L}$ is nonnegative on `FiedlerSphere V`, its image on
`FiedlerSphere V` is bounded below by $0$. -/
theorem bddBelow_fiedlerSphere_of_psd {V : Type*} [Fintype V] {L : Matrix V V ℝ}
    (hL : ∀ x ∈ FiedlerSphere V, 0 ≤ laplacianQuadraticForm L x) :
    BddBelow (laplacianQuadraticForm L '' FiedlerSphere V) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hL x hx
/-- For any symmetric nonnegative weight function $W$, the quadratic form of `graphLaplacian W` is
bounded below on `FiedlerSphere V`. -/
theorem bddBelow_graphLaplacian_fiedlerSphere {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW_symm : ∀ u v, W u v = W v u) (hW_nonneg : ∀ u v, 0 ≤ W u v) :
    BddBelow (laplacianQuadraticForm (graphLaplacian W) '' FiedlerSphere V) :=
  bddBelow_fiedlerSphere_of_psd fun x _ ↦
    laplacianQuadraticForm_graphLaplacian_nonneg hW_symm hW_nonneg x
/-- Rayleigh quotient upper bound: for every vector $x \in \mathrm{FiedlerSphere}(V)$, if the
quadratic form of $\mathbf{L}$ is bounded below on `FiedlerSphere V`, then
$\lambda_2(\mathbf{L}) \le x^T \mathbf{L} x$. -/
theorem algebraicConnectivity_le_laplacianQuadraticForm {V : Type*} [Fintype V]
    {L : Matrix V V ℝ} (hBdd : BddBelow (laplacianQuadraticForm L '' FiedlerSphere V))
    {x : V → ℝ} (hx : x ∈ FiedlerSphere V) :
    algebraicConnectivity L ≤ laplacianQuadraticForm L x := by
  rw [algebraicConnectivity_def]
  exact csInf_le hBdd ⟨x, hx, rfl⟩
/-- Greatest-lower-bound characterization of `algebraicConnectivity`: when $|V| \ge 2$ and
$\mathbf{L}$ is bounded below on `FiedlerSphere V`, $c \le \lambda_2(\mathbf{L})$ if and only if
$c \le x^T \mathbf{L} x$ for all $x \in \mathrm{FiedlerSphere}(V)$. -/
theorem le_algebraicConnectivity_iff {V : Type*} [Fintype V] {L : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L '' FiedlerSphere V)) {c : ℝ} :
    c ≤ algebraicConnectivity L ↔ ∀ x ∈ FiedlerSphere V, c ≤ laplacianQuadraticForm L x := by
  constructor
  · intro hc x hx
    exact le_trans hc (algebraicConnectivity_le_laplacianQuadraticForm hBdd hx)
  · intro h
    rw [algebraicConnectivity_def]
    refine le_csInf ((fiedlerSphere_nonempty hcard).image (laplacianQuadraticForm L)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- If $\mathbf{L}$ is positive semidefinite on `FiedlerSphere V`, then its algebraic connectivity
is nonnegative: $\lambda_2(\mathbf{L}) \ge 0$. -/
theorem algebraicConnectivity_nonneg_of_psd {V : Type*} [Fintype V] {L : Matrix V V ℝ}
    (hL : ∀ x ∈ FiedlerSphere V, 0 ≤ laplacianQuadraticForm L x) :
    0 ≤ algebraicConnectivity L := by
  rw [algebraicConnectivity_def]
  rcases Set.eq_empty_or_nonempty (FiedlerSphere V) with hemp | hne
  · simp [hemp]
  · refine le_csInf (hne.image (laplacianQuadraticForm L)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hL x hx
/-- For any symmetric nonnegative weight function $W$, the algebraic connectivity of the weighted
graph Laplacian is nonnegative: $\lambda_2(\mathbf{L}(W)) \ge 0$. -/
theorem algebraicConnectivity_graphLaplacian_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW_symm : ∀ u v, W u v = W v u) (hW_nonneg : ∀ u v, 0 ≤ W u v) :
    0 ≤ algebraicConnectivity (graphLaplacian W) :=
  algebraicConnectivity_nonneg_of_psd fun x _ ↦
    laplacianQuadraticForm_graphLaplacian_nonneg hW_symm hW_nonneg x
/-- **Weyl Monotonicity Theorem for Algebraic Connectivity**: if $|V| \ge 2$, $\mathbf{L}_1$ is
bounded below on `FiedlerSphere V`, and $x^T \mathbf{L}_1 x \le x^T \mathbf{L}_2 x$ for all
$x \in \mathrm{FiedlerSphere}(V)$, then $\lambda_2(\mathbf{L}_1) \le \lambda_2(\mathbf{L}_2)$. -/
theorem algebraicConnectivity_mono {V : Type*} [Fintype V] {L₁ L₂ : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L₁ '' FiedlerSphere V))
    (hle : ∀ x ∈ FiedlerSphere V, laplacianQuadraticForm L₁ x ≤ laplacianQuadraticForm L₂ x) :
    algebraicConnectivity L₁ ≤ algebraicConnectivity L₂ := by
  rw [algebraicConnectivity_def L₂]
  refine le_csInf ((fiedlerSphere_nonempty hcard).image (laplacianQuadraticForm L₂)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_trans (algebraicConnectivity_le_laplacianQuadraticForm hBdd hx) (hle x hx)

/-! ### Section III-A & III-D: Modified Graph Laplacian Rank-1 Updates -/

/-- Single RIS-assisted link rank-1 update to the original graph Laplacian:
$\mathbf{L}_{\mathrm{mod}} = \mathbf{L}_{\mathrm{org}} + z^{(r)}_u x^{(r)}_a \omega^o_{u,a}
\mathbf{a}_{u,a} \mathbf{a}_{u,a}^T$. -/
def modifiedLaplacianSingle {V : Type*} [DecidableEq V] (L_org : Matrix V V ℝ)
    (z_ru x_ra ω_ua : ℝ) (u a : V) : Matrix V V ℝ :=
  L_org + edgeLaplacian u a (z_ru * x_ra * ω_ua)
/-- Definitional unfolding of `modifiedLaplacianSingle`. -/
theorem modifiedLaplacianSingle_def {V : Type*} [DecidableEq V] (L_org : Matrix V V ℝ)
    (z_ru x_ra ω_ua : ℝ) (u a : V) :
    modifiedLaplacianSingle L_org z_ru x_ra ω_ua u a =
      L_org + edgeLaplacian u a (z_ru * x_ra * ω_ua) := by rfl
/-- Quadratic form of the single-link modified Laplacian `modifiedLaplacianSingle`:
$f^T \mathbf{L}_{\mathrm{mod}} f = f^T \mathbf{L}_{\mathrm{org}} f +
z^{(r)}_u x^{(r)}_a \omega^o_{u,a} (f(u) - f(a))^2$. -/
theorem laplacianQuadraticForm_modifiedLaplacianSingle {V : Type*} [Fintype V] [DecidableEq V]
    (L_org : Matrix V V ℝ) (z_ru x_ra ω_ua : ℝ) (u a : V) (f : V → ℝ) :
    laplacianQuadraticForm (modifiedLaplacianSingle L_org z_ru x_ra ω_ua u a) f =
      laplacianQuadraticForm L_org f + z_ru * x_ra * ω_ua * (f u - f a) ^ 2 := by
  unfold modifiedLaplacianSingle
  rw [laplacianQuadraticForm_add, laplacianQuadraticForm_edgeLaplacian]
/-- Adding a single RIS-assisted UE-UAV link with nonnegative weight and assignment indicators
does not decrease the algebraic connectivity:
$\lambda_2(\mathbf{L}_{\mathrm{org}}) \le \lambda_2(\mathbf{L}_{\mathrm{mod}})$. -/
theorem algebraicConnectivity_le_modifiedLaplacianSingle {V : Type*} [Fintype V] [DecidableEq V]
    {L_org : Matrix V V ℝ} (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L_org '' FiedlerSphere V))
    {z_ru x_ra ω_ua : ℝ} (hz : 0 ≤ z_ru) (hx : 0 ≤ x_ra) (hω : 0 ≤ ω_ua) (u a : V) :
    algebraicConnectivity L_org ≤
      algebraicConnectivity (modifiedLaplacianSingle L_org z_ru x_ra ω_ua u a) := by
  refine algebraicConnectivity_mono hcard hBdd fun f _ ↦ ?_
  rw [laplacianQuadraticForm_modifiedLaplacianSingle]
  have hnonneg : 0 ≤ z_ru * x_ra * ω_ua * (f u - f a) ^ 2 := by positivity
  linarith

/-- Multi-link RIS-assisted modified graph Laplacian:
$\mathbf{L}_{\mathrm{mod}}(\mathbf{Z}, \mathbf{X}, \boldsymbol{\alpha}) =
\mathbf{L}_{\mathrm{org}} + \sum_{r \in \mathcal{R}} \sum_{a \in \mathcal{A}}
\sum_{u \in \mathcal{U}_r} z^{(r)}_u x^{(r)}_a \omega^o_{r,u,a}
\mathbf{a}_{u,a} \mathbf{a}_{u,a}^T$. -/
def modifiedLaplacian {V ρ : Type*} [DecidableEq V] (L_org : Matrix V V ℝ) (R_set : Finset ρ)
    (U_set : ρ → Finset V) (A_set : Finset V) (Z : ρ → V → ℝ) (X : ρ → V → ℝ)
    (ω : ρ → V → V → ℝ) : Matrix V V ℝ :=
  L_org + ∑ r ∈ R_set, ∑ a ∈ A_set, ∑ u ∈ U_set r,
    edgeLaplacian u a (Z r u * X r a * ω r u a)
/-- Definitional unfolding of `modifiedLaplacian`. -/
theorem modifiedLaplacian_def {V ρ : Type*} [DecidableEq V] (L_org : Matrix V V ℝ)
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z : ρ → V → ℝ) (X : ρ → V → ℝ) (ω : ρ → V → V → ℝ) :
    modifiedLaplacian L_org R_set U_set A_set Z X ω =
      L_org + ∑ r ∈ R_set, ∑ a ∈ A_set, ∑ u ∈ U_set r,
        edgeLaplacian u a (Z r u * X r a * ω r u a) := by rfl
/-- Quadratic form of the multi-link RIS-assisted modified Laplacian `modifiedLaplacian`:
$f^T \mathbf{L}_{\mathrm{mod}} f = f^T \mathbf{L}_{\mathrm{org}} f +
\sum_{r \in \mathcal{R}} \sum_{a \in \mathcal{A}} \sum_{u \in \mathcal{U}_r}
z^{(r)}_u x^{(r)}_a \omega^o_{r,u,a} (f(u) - f(a))^2$. -/
theorem laplacianQuadraticForm_modifiedLaplacian {V ρ : Type*} [Fintype V] [DecidableEq V]
    (L_org : Matrix V V ℝ) (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z : ρ → V → ℝ) (X : ρ → V → ℝ) (ω : ρ → V → V → ℝ) (f : V → ℝ) :
    laplacianQuadraticForm (modifiedLaplacian L_org R_set U_set A_set Z X ω) f =
      laplacianQuadraticForm L_org f +
        ∑ r ∈ R_set, ∑ a ∈ A_set, ∑ u ∈ U_set r,
          Z r u * X r a * ω r u a * (f u - f a) ^ 2 := by
  unfold modifiedLaplacian
  rw [laplacianQuadraticForm_add]
  congr 1
  rw [laplacianQuadraticForm_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [laplacianQuadraticForm_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [laplacianQuadraticForm_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact laplacianQuadraticForm_edgeLaplacian u a (Z r u * X r a * ω r u a) f
/-- **Network Connectivity Gain Theorem**: adding RIS-assisted UE-UAV links with nonnegative
assignment indicators $Z, X \ge 0$ and nonnegative link weights $\omega \ge 0$ guarantees
$\lambda_2(\mathbf{L}_{\mathrm{org}}) \le \lambda_2(\mathbf{L}_{\mathrm{mod}})$. -/
theorem algebraicConnectivity_le_modifiedLaplacian {V ρ : Type*} [Fintype V] [DecidableEq V]
    {L_org : Matrix V V ℝ} (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L_org '' FiedlerSphere V))
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    {Z : ρ → V → ℝ} {X : ρ → V → ℝ} {ω : ρ → V → V → ℝ}
    (hZ : ∀ r ∈ R_set, ∀ u ∈ U_set r, 0 ≤ Z r u)
    (hX : ∀ r ∈ R_set, ∀ a ∈ A_set, 0 ≤ X r a)
    (hω : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ ω r u a) :
    algebraicConnectivity L_org ≤
      algebraicConnectivity (modifiedLaplacian L_org R_set U_set A_set Z X ω) := by
  refine algebraicConnectivity_mono hcard hBdd fun f _ ↦ ?_
  rw [laplacianQuadraticForm_modifiedLaplacian]
  have hsum :
      0 ≤ ∑ r ∈ R_set, ∑ a ∈ A_set, ∑ u ∈ U_set r,
        Z r u * X r a * ω r u a * (f u - f a) ^ 2 := by
    refine Finset.sum_nonneg fun r hr ↦ Finset.sum_nonneg fun a ha ↦
      Finset.sum_nonneg fun u hu ↦ ?_
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hZ r hr u hu) (hX r hr a ha)) (hω r hr a ha u hu))
      (sq_nonneg (f u - f a))
  linarith
/-- **Monotonicity of Modified Algebraic Connectivity in RIS Link Weights**: if
$\mathbf{L}_{\mathrm{org}}$ is bounded below on `FiedlerSphere V`, $Z, X \ge 0$, and
$0 \le \omega_1 \le \omega_2$ pointwise on all active RIS-assisted links, then
$\lambda_2(\mathbf{L}_{\mathrm{mod}}(\omega_1)) \le
\lambda_2(\mathbf{L}_{\mathrm{mod}}(\omega_2))$. -/
theorem algebraicConnectivity_modifiedLaplacian_mono_weights
    {V ρ : Type*} [Fintype V] [DecidableEq V] {L_org : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L_org '' FiedlerSphere V))
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    {Z : ρ → V → ℝ} {X : ρ → V → ℝ} {ω₁ ω₂ : ρ → V → V → ℝ}
    (hZ : ∀ r ∈ R_set, ∀ u ∈ U_set r, 0 ≤ Z r u)
    (hX : ∀ r ∈ R_set, ∀ a ∈ A_set, 0 ≤ X r a)
    (hω₁ : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ ω₁ r u a)
    (hω_le : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, ω₁ r u a ≤ ω₂ r u a) :
    algebraicConnectivity (modifiedLaplacian L_org R_set U_set A_set Z X ω₁) ≤
      algebraicConnectivity (modifiedLaplacian L_org R_set U_set A_set Z X ω₂) := by
  rcases hBdd with ⟨m, hm⟩
  have hBdd₁ :
      BddBelow
        (laplacianQuadraticForm (modifiedLaplacian L_org R_set U_set A_set Z X ω₁) ''
          FiedlerSphere V) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hmf : m ≤ laplacianQuadraticForm L_org f := hm ⟨f, hf, rfl⟩
    rw [laplacianQuadraticForm_modifiedLaplacian]
    have hsum :
        0 ≤ ∑ r ∈ R_set, ∑ a ∈ A_set, ∑ u ∈ U_set r,
          Z r u * X r a * ω₁ r u a * (f u - f a) ^ 2 := by
      refine Finset.sum_nonneg fun r hr ↦ Finset.sum_nonneg fun a ha ↦
        Finset.sum_nonneg fun u hu ↦ ?_
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hZ r hr u hu) (hX r hr a ha)) (hω₁ r hr a ha u hu))
        (sq_nonneg (f u - f a))
    linarith
  refine algebraicConnectivity_mono hcard hBdd₁ fun f _ ↦ ?_
  rw [laplacianQuadraticForm_modifiedLaplacian, laplacianQuadraticForm_modifiedLaplacian]
  refine add_le_add_right ?_ _
  refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun a ha ↦
    Finset.sum_le_sum fun u hu ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (f u - f a))
  exact mul_le_mul_of_nonneg_left (hω_le r hr a ha u hu)
    (mul_nonneg (hZ r hr u hu) (hX r hr a ha))

/-! ### Section III-B: Vertex-Deleted Subgraph and Node Reliability $C_v$ -/

/-- Edge weight function of the vertex-deleted subgraph $\mathcal{G}_{\mathrm{org}}^{-v}$ obtained
by removing vertex $v \in V$ and all its incident edges. -/
def deletedGraphWeights {V : Type*} (W : V → V → ℝ) (v : V) (x y : {w : V // w ≠ v}) : ℝ :=
  W x.val y.val
/-- Definitional unfolding of `deletedGraphWeights`. -/
theorem deletedGraphWeights_def {V : Type*} (W : V → V → ℝ) (v : V) :
    deletedGraphWeights W v = fun x y ↦ W x.val y.val := by rfl
/-- Entrywise evaluation of `deletedGraphWeights`. -/
@[simp]
theorem deletedGraphWeights_apply {V : Type*} (W : V → V → ℝ) (v : V)
    (x y : {w : V // w ≠ v}) :
    deletedGraphWeights W v x y = W x.val y.val := by rfl
/-- Symmetry of `deletedGraphWeights` inherited from symmetry of $W$. -/
theorem deletedGraphWeights_symm {V : Type*} {W : V → V → ℝ}
    (hW : ∀ x y, W x y = W y x) (v : V) (x y : {w : V // w ≠ v}) :
    deletedGraphWeights W v x y = deletedGraphWeights W v y x :=
  hW x.val y.val
/-- Nonnegativity of `deletedGraphWeights` inherited from nonnegativity of $W$. -/
theorem deletedGraphWeights_nonneg {V : Type*} {W : V → V → ℝ}
    (hW : ∀ x y, 0 ≤ W x y) (v : V) (x y : {w : V // w ≠ v}) :
    0 ≤ deletedGraphWeights W v x y :=
  hW x.val y.val

/-- Weighted graph Laplacian of the vertex-deleted subgraph $\mathcal{G}_{\mathrm{org}}^{-v}$ on
the remaining vertex type $\{w : V // w \ne v\}$. -/
def deletedGraphLaplacian {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (v : V) :
    Matrix {w : V // w ≠ v} {w : V // w ≠ v} ℝ :=
  graphLaplacian (deletedGraphWeights W v)
/-- Definitional unfolding of `deletedGraphLaplacian`. -/
theorem deletedGraphLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (v : V) :
    deletedGraphLaplacian W v = graphLaplacian (deletedGraphWeights W v) := by rfl
/-- Node reliability metric $C_v = \lambda_2(\mathcal{G}_{\mathrm{org}}^{-v})$, defined as the
algebraic connectivity (Fiedler value) of the vertex-deleted subgraph Laplacian after removing
node $v \in V$. -/
noncomputable def nodeReliability {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (v : V) : ℝ :=
  algebraicConnectivity (deletedGraphLaplacian W v)
/-- Definitional unfolding of `nodeReliability`. -/
theorem nodeReliability_def {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (v : V) :
    nodeReliability W v = algebraicConnectivity (deletedGraphLaplacian W v) := by rfl
/-- Strict node reliability comparison: node $v$ is strictly more reliable (less critical upon
removal) than node $v'$ when $C_v > C_{v'}$. -/
def IsMoreReliable {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (v v' : V) : Prop :=
  nodeReliability W v' < nodeReliability W v
/-- Unfolding equivalence for `IsMoreReliable`. -/
@[simp]
theorem isMoreReliable_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (v v' : V) :
    IsMoreReliable W v v' ↔ nodeReliability W v' < nodeReliability W v := by rfl
/-- For any symmetric nonnegative weight function $W$, the node reliability $C_v$ of every vertex
$v \in V$ is nonnegative: $C_v \ge 0$. -/
theorem nodeReliability_nonneg {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hW_symm : ∀ x y, W x y = W y x) (hW_nonneg : ∀ x y, 0 ≤ W x y) (v : V) :
    0 ≤ nodeReliability W v := by
  unfold nodeReliability deletedGraphLaplacian
  exact algebraicConnectivity_graphLaplacian_nonneg
    (deletedGraphWeights_symm hW_symm v) (deletedGraphWeights_nonneg hW_nonneg v)
/-- For $|V| \ge 3$, the node reliability metric $C_v$ is monotonically nondecreasing with respect
to the undirected graph edge weights $W$. -/
theorem nodeReliability_mono {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : V → V → ℝ} (v : V)
    (hcard : 3 ≤ Fintype.card V)
    (hW₁_symm : ∀ x y, W₁ x y = W₁ y x)
    (hW₂_symm : ∀ x y, W₂ x y = W₂ y x)
    (hW₁_nonneg : ∀ x y, 0 ≤ W₁ x y)
    (hle : ∀ x y, W₁ x y ≤ W₂ x y) :
    nodeReliability W₁ v ≤ nodeReliability W₂ v := by
  unfold nodeReliability deletedGraphLaplacian
  have hsub_card : 2 ≤ Fintype.card {w : V // w ≠ v} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  refine algebraicConnectivity_mono hsub_card
    (bddBelow_graphLaplacian_fiedlerSphere
      (deletedGraphWeights_symm hW₁_symm v) (deletedGraphWeights_nonneg hW₁_nonneg v))
    fun f _ ↦ ?_
  rw [laplacianQuadraticForm_graphLaplacian (deletedGraphWeights_symm hW₁_symm v),
    laplacianQuadraticForm_graphLaplacian (deletedGraphWeights_symm hW₂_symm v)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hle x.val y.val) (sq_nonneg (f x - f y))

/-! ### Canonical Spectral Graph and Electrical Network Bridges -/

/-- Canonical unweighted graph Laplacian bridge: for any finite simple graph `G : SimpleGraph V`,
the entrywise `graphLaplacian` of its $\{0, 1\}$-adjacency weight function coincides with the
combinatorial Laplacian matrix `G.lapMatrix ℝ`. -/
theorem graphLaplacian_adj_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphLaplacian (fun u v : V ↦ if G.Adj u v then (1 : ℝ) else 0) = G.lapMatrix ℝ := by
  ext u v
  rw [graphLaplacian_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hloop : ¬ G.Adj u u := G.loopless.irrefl u
    simp only [↓reduceIte, hloop, sub_zero, G.degree_eq_sum_if_adj u]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun s : V ↦ if G.Adj u s then (1 : ℝ) else 0) (Finset.mem_univ u)
    simp only [hloop, ↓reduceIte, zero_add] at hsplit
    exact hsplit
  · simp [huv]

/-- Canonical algebraic connectivity bridge: for any finite simple graph `G : SimpleGraph V`,
the Courant-Fischer `algebraicConnectivity` of its $\{0, 1\}$-adjacency `graphLaplacian` equals
`G.algebraicConnectivity`. -/
theorem algebraicConnectivity_graphLaplacian_eq_simpleGraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    algebraicConnectivity (graphLaplacian (fun u v : V ↦ if G.Adj u v then (1 : ℝ) else 0)) =
      G.algebraicConnectivity := by
  rw [algebraicConnectivity_def, SimpleGraph.algebraicConnectivity_def]
  have hsymm : ∀ u v : V,
      (if G.Adj u v then (1 : ℝ) else 0) = (if G.Adj v u then (1 : ℝ) else 0) := by
    intro u v
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
      simp [h, h']
  congr 1
  ext r
  simp only [Set.mem_image, mem_FiedlerSphere_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hsum, hsq⟩, rfl⟩
    refine ⟨u, hsq, hsum, ?_⟩
    rw [laplacianQuadraticForm_graphLaplacian hsymm]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  · rintro ⟨u, hsq, hsum, rfl⟩
    refine ⟨u, ⟨hsum, hsq⟩, ?_⟩
    rw [laplacianQuadraticForm_graphLaplacian hsymm]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring

/-- Canonical vertex-deleted node reliability bridge: for any finite simple graph
`G : SimpleGraph V` and vertex `v : V`, `nodeReliability` on the $\{0, 1\}$-adjacency weights of
`G` equals the algebraic connectivity of the induced subgraph `G.induce {w : V | w ≠ v}`. -/
theorem nodeReliability_adj_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    nodeReliability (fun x y : V ↦ if G.Adj x y then (1 : ℝ) else 0) v =
      (G.induce {w : V | w ≠ v}).algebraicConnectivity := by
  rw [nodeReliability_def, deletedGraphLaplacian_def, deletedGraphWeights_def]
  exact algebraicConnectivity_graphLaplacian_eq_simpleGraph (G.induce {w : V | w ≠ v})

/-- Canonical resistor-network Laplacian bridge: for any finite undirected resistor network
`N : ElectricalNetwork.ResistorNetwork V`, the entrywise `graphLaplacian` of `N.conductance`
coincides with `N.laplacianMatrix`. -/
theorem graphLaplacian_conductance_eq_laplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) :
    graphLaplacian N.conductance = N.laplacianMatrix := by
  ext u v
  rw [graphLaplacian_apply, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply]
  split_ifs with huv
  · subst huv
    have hsplit := Finset.add_sum_erase Finset.univ (N.conductance u) (Finset.mem_univ u)
    rw [N.conductance_self u, zero_add] at hsplit
    exact hsplit
  · rfl

/-- Canonical resistor-network algebraic connectivity bridge: for any finite undirected resistor
network `N : ElectricalNetwork.ResistorNetwork V`, `algebraicConnectivity` of its weighted
`graphLaplacian` equals `N.algebraicConnectivity`. -/
theorem algebraicConnectivity_conductance_eq_resistorNetwork {V : Type*} [Fintype V]
    [DecidableEq V] (N : ElectricalNetwork.ResistorNetwork V) :
    algebraicConnectivity (graphLaplacian N.conductance) = N.algebraicConnectivity := by
  rw [graphLaplacian_conductance_eq_laplacianMatrix, algebraicConnectivity,
    ElectricalNetwork.ResistorNetwork.algebraicConnectivity_eq_fiedlerValue]

end Papers.arxiv_2505_00658
