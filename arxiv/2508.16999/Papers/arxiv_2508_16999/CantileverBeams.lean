module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Gong, Yida He, Yue Mei, Xiaoying
   Zhuang, Fei Qin, Timon Rabczuk, "Physics-Informed Kolmogorov-Arnold Networks for
   multi-material elasticity problems in electronic packaging", arXiv:2508.16999,
   https://arxiv.org/abs/2508.16999v1, DOI: https://doi.org/10.1016/j.apm.2026.116793. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.SplineLayer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_16999.ElasticityEnergy

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Cantilever Beam Interface Benchmarks and CENN Interface-Penalty Comparison

Formalization of Section 5.1 (`\label{sec:cantilever_beam_analysis}`, lines 496–833) from
Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang, Fei Qin, and Timon Rabczuk,
*Physics-Informed Kolmogorov-Arnold Networks for multi-material elasticity problems in electronic
packaging* (`PIKAN_manuscritp.tex`, `arXiv:2508.16999`,
*Applied Mathematical Modelling* **156** (2026), 116793):

1. **Cantilever beam domain, clamped distance evaluation, grids, and benchmark parameters**:
   rectangular beam domain `cantileverDomain`, left clamped boundary `cantileverLeftEdge`, right
   traction boundary `cantileverRightEdge`, compactness and nonemptiness of `cantileverLeftEdge`,
   exact analytical boundary distance `boundaryDistance (cantileverLeftEdge twoH) x = x 0` on
   `cantileverDomain L twoH`, admissible displacement reduction `scalarAdmissibleDisp 0 ... F x =
   (x 0) • F x`, uniform right-boundary (`101` points) and domain (`40501` points) grids at spacing
   `0.02`, benchmark material moduli (`E₁ = 8500`, `E₂ = 43000`, `ν = 0.3`), and `[2, 5, 5, 5, 2]`
   KAN parameter count `1050`.
2. **Straight, wavy, stepped, and three-layer composite interface geometries**:
   - **Straight interface** (`y = 1`, `fig_cantilever_straight_interface.pdf`): exact Lebesgue
     measure `8` of lower `[0, 8] × [0, 1]` and upper `[0, 8] × [1, 2]` subdomains
     (`straightInterface_partition`), two-material moduli `twoLayerCantileverModuli` (`E₂ = 43000`
     below, `E₁ = 8500` above), and potential energy additivity
     (`straightCantileverPotentialEnergy_eq_sum`).
   - **Wavy interface** (`wavyInterfaceHeight`, two circular arcs of radius `√85` centered at
     `(2, -8)` and `(6, 10)`, `fig_cantilever_wavy_interface.pdf`): circle-arc equations,
     endpoint/midpoint values `1`, exact point-reflection antisymmetry
     `wavyInterfaceHeight (8 - x) = 2 - wavyInterfaceHeight x` about `(4, 1)`, strict interior
     bounds `0 < wavyInterfaceHeight x < 2`, $C^1$ smoothness across the junction `x = 4`
     (`HasDerivAt wavyInterfaceHeight (-2 / 9) 4` and
     `ContDiffOn ℝ 1 wavyInterfaceHeight (Set.Icc 0 8)`), exact subdomain partition
     (`wavyInterface_partition`), equal subdomain Lebesgue measure `8` via
     `∫ x in (0 : ℝ)..8, wavyInterfaceHeight x = 8`, and two-material potential energy additivity
     (`wavyCantileverPotentialEnergy_eq_sum`).
   - **Stepped interface** (`steppedInterfaceHeight`, parameters `a = 1.2, b = 0.8, d = 4,
     e = 0.4`, `fig_cantilever_stepped_interface.pdf`): step-height and midpoint relations, exact
     subdomain partition (`steppedInterface_partition`), equal subdomain Lebesgue measure `8`,
     and two-material potential energy additivity (`steppedCantileverPotentialEnergy_eq_sum`).
   - **Three-layer composite cantilever beam** (`L = 8`, `3H = 1.8`, `fig_cantilever_three.pdf`,
     bottom-to-top Material 3 `E₃ = 100000`, Material 2 `E₂ = 20000`, Material 1 `E₁ = 3000`,
     `ν = 0.3`): admissibility, modulus contrast `100 / 3 > 33`, equal layer area `4.8`, and
     three-layer potential energy additivity via `multiMaterialPotentialEnergy_eq_sum`.
3. **Conservative Energy Neural Network (CENN) interface-penalty comparison**:
   `cennInterfacePenalty`, `cennLoss`, and `cennPenaltyBeta` /
   `cennPenaltyBetaReal`, proving strict positivity, strict
   antitonicity in the interface-to-domain sample ratio, asymptotic limits `0⁺ → +∞` and
   `+∞ → 0`, exact single-network zero-penalty consistency versus positive jump penalty on
   discontinuous subdomain fields, and exact `5`-hidden-layer width-`20` MLP parameter count
   (`1782` per subdomain, `3564` two-subdomain total vs `1050` for PIKAN).

## Main declarations

- **Cantilever domain, exact distance & sampling grids**:
  `Papers.arxiv_2508_16999.cantileverDomain`, `Papers.arxiv_2508_16999.cantileverLeftEdge`,
  `Papers.arxiv_2508_16999.cantileverRightEdge`,
  `Papers.arxiv_2508_16999.isCompact_cantileverLeftEdge`,
  `Papers.arxiv_2508_16999.nonempty_cantileverLeftEdge`,
  `Papers.arxiv_2508_16999.boundaryDistance_cantileverLeftEdge_eq`,
  `Papers.arxiv_2508_16999.scalarAdmissibleDisp_cantileverLeftEdge_eq`,
  `Papers.arxiv_2508_16999.scalarAdmissibleDisp_cantileverLeftEdge_eq_zero`,
  `Papers.arxiv_2508_16999.cantileverShearTraction`,
  `Papers.arxiv_2508_16999.cantileverRightGrid`,
  `Papers.arxiv_2508_16999.cantileverUniformGrid`,
  `Papers.arxiv_2508_16999.card_cantileverRightGrid`,
  `Papers.arxiv_2508_16999.card_cantileverUniformGrid`,
  `Papers.arxiv_2508_16999.cantileverMat1`,
  `Papers.arxiv_2508_16999.cantileverMat2`,
  `Papers.arxiv_2508_16999.twoLayerCantileverModuli`,
  `Papers.arxiv_2508_16999.cantilever_kanChainParams`.
- **Straight, wavy, stepped & three-layer interfaces**:
  `Papers.arxiv_2508_16999.straightLowerDomain`, `Papers.arxiv_2508_16999.straightUpperDomain`,
  `Papers.arxiv_2508_16999.straightInterface_partition`,
  `Papers.arxiv_2508_16999.volume_straightLowerDomain`,
  `Papers.arxiv_2508_16999.volume_straightUpperDomain`,
  `Papers.arxiv_2508_16999.straightCantileverPotentialEnergy_eq_sum`,
  `Papers.arxiv_2508_16999.wavyInterfaceHeight`,
  `Papers.arxiv_2508_16999.wavyInterfaceHeight_left_circle`,
  `Papers.arxiv_2508_16999.wavyInterfaceHeight_right_circle`,
  `Papers.arxiv_2508_16999.wavyInterfaceHeight_antisymm`,
  `Papers.arxiv_2508_16999.wavyInterfaceHeight_mem_Ioo`,
  `Papers.arxiv_2508_16999.hasDerivAt_wavyInterfaceHeight_four`,
  `Papers.arxiv_2508_16999.contDiffOn_wavyInterfaceHeight`,
  `Papers.arxiv_2508_16999.intervalIntegral_wavyInterfaceHeight`,
  `Papers.arxiv_2508_16999.wavyLowerDomain`, `Papers.arxiv_2508_16999.wavyUpperDomain`,
  `Papers.arxiv_2508_16999.wavyInterface_partition`,
  `Papers.arxiv_2508_16999.volume_wavyLowerDomain`,
  `Papers.arxiv_2508_16999.volume_wavyUpperDomain`,
  `Papers.arxiv_2508_16999.wavyCantileverPotentialEnergy_eq_sum`,
  `Papers.arxiv_2508_16999.steppedInterfaceHeight`,
  `Papers.arxiv_2508_16999.steppedLowerDomain`, `Papers.arxiv_2508_16999.steppedUpperDomain`,
  `Papers.arxiv_2508_16999.steppedInterface_partition`,
  `Papers.arxiv_2508_16999.volume_steppedLowerDomain`,
  `Papers.arxiv_2508_16999.volume_steppedUpperDomain`,
  `Papers.arxiv_2508_16999.steppedCantileverPotentialEnergy_eq_sum`,
  `Papers.arxiv_2508_16999.threeLayerModuli`,
  `Papers.arxiv_2508_16999.isAdmissible_and_contrast_threeLayerModuli`,
  `Papers.arxiv_2508_16999.threeLayerSubdomain`,
  `Papers.arxiv_2508_16999.threeLayerSubdomain_partition_and_volume`,
  `Papers.arxiv_2508_16999.threeLayerPotentialEnergy_eq_sum`.
- **CENN interface-penalty functional & parameter comparison**:
  `Papers.arxiv_2508_16999.cennInterfacePenalty`, `Papers.arxiv_2508_16999.cennLoss`,
  `Papers.arxiv_2508_16999.cennPenaltyBetaReal`, `Papers.arxiv_2508_16999.cennPenaltyBeta`,
  `Papers.arxiv_2508_16999.cennPenaltyBeta_pos`,
  `Papers.arxiv_2508_16999.strictAntiOn_cennPenaltyBetaReal`,
  `Papers.arxiv_2508_16999.tendsto_cennPenaltyBetaReal_nhdsGT_zero`,
  `Papers.arxiv_2508_16999.tendsto_cennPenaltyBetaReal_atTop`,
  `Papers.arxiv_2508_16999.cennLoss_singleNetwork_eq`,
  `Papers.arxiv_2508_16999.lt_cennLoss_iff_exists_jump`,
  `Papers.arxiv_2508_16999.cennCantileverSubdomainMLP`,
  `Papers.arxiv_2508_16999.paramCount_cennCantileverSubdomainMLP`,
  `Papers.arxiv_2508_16999.pikan_vs_cenn_cantilever_params`.

## Source correspondence

- `PIKAN_manuscritp.tex`:
  - Section 5.1 (`\label{sec:cantilever_beam_analysis}`, lines 499–504, 567–568):
    cantilever geometry, boundary conditions, sampling grids, benchmark moduli, and KAN architecture
    `[2, 5, 5, 5, 2]` (`G = 10`, `k = 3`, `1050` parameters).
  - Figures `\label{fig:cantilever_straight}` (`fig_cantilever_straight_interface.pdf`),
    `\label{fig:cantilever_wavy}` (`fig_cantilever_wavy_interface.pdf`),
    `\label{fig:cantilever_stepped}` (`fig_cantilever_stepped_interface.pdf`), and
    `\label{fig:three layer beam}` (`fig_cantilever_three.pdf`, lines 499, 534–565, 800–803):
    straight, wavy, stepped, and three-layer composite interface geometries and area decompositions.
  - Equations `\label{eq:cenn_loss}` and `\label{eq:beta_calculation}` (lines 647–659):
    CENN loss functional, interface penalty $\beta = -\lambda \ln(\tanh(N_{\mathrm{inter}} /
    N_{\mathrm{dom}}))$, single-network jump elimination, and MLP parameter count (`3564`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16999

open Filter MeasureTheory Metric NeuralNetwork Set
open PaperLib
open scoped ENNReal Topology

/-! ### 1. Cantilever Beam Domain, Exact Boundary Distance, Grids, and Moduli -/

section CantileverSetup

/-- Planar rectangular cantilever beam domain $[0, L] \times [0, 2h] \subseteq \mathbb{R}^2$. -/
def cantileverDomain (L twoH : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 twoH}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverDomain`. -/
theorem cantileverDomain_def (L twoH : ℝ) :
    cantileverDomain L twoH = {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 twoH} := rfl

/-- Left clamped essential boundary $\Gamma_u = \{0\} \times [0, 2h]$. -/
def cantileverLeftEdge (twoH : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 0 ∧ x 1 ∈ Icc 0 twoH}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverLeftEdge`. -/
theorem cantileverLeftEdge_def (twoH : ℝ) :
    cantileverLeftEdge twoH = {x | x 0 = 0 ∧ x 1 ∈ Icc 0 twoH} := rfl

/-- Right traction natural boundary $\Gamma_\sigma = \{L\} \times [0, 2h]$. -/
def cantileverRightEdge (L twoH : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = L ∧ x 1 ∈ Icc 0 twoH}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverRightEdge`. -/
theorem cantileverRightEdge_def (L twoH : ℝ) :
    cantileverRightEdge L twoH = {x | x 0 = L ∧ x 1 ∈ Icc 0 twoH} := rfl

/-- Nonemptiness of `cantileverLeftEdge twoH` when `0 ≤ twoH`. -/
theorem nonempty_cantileverLeftEdge {twoH : ℝ} (hH : 0 ≤ twoH) :
    (cantileverLeftEdge twoH).Nonempty :=
  ⟨0, by simp [cantileverLeftEdge_def, hH]⟩

/-- Compactness of the clamped left edge `cantileverLeftEdge twoH`. -/
theorem isCompact_cantileverLeftEdge (twoH : ℝ) :
    IsCompact (cantileverLeftEdge twoH) := by
  by_cases hH : 0 ≤ twoH
  · have himg : cantileverLeftEdge twoH =
        (fun t : ℝ ↦ WithLp.toLp 2 ![(0 : ℝ), t]) '' Icc 0 twoH := by
      ext x
      simp only [cantileverLeftEdge_def, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hx0, hx1⟩
        refine ⟨x 1, hx1, ?_⟩
        ext i; fin_cases i
        · simpa using hx0.symm
        · simp
      · rintro ⟨t, ht, rfl⟩
        exact ⟨rfl, ht⟩
    rw [himg]
    have hcont : Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![(0 : ℝ), t] :
        EuclideanSpace ℝ (Fin 2))) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_id
    exact isCompact_Icc.image hcont
  · have hemp : cantileverLeftEdge twoH = ∅ := by
      ext x
      simp only [cantileverLeftEdge_def, mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false,
        not_and]
      intro _ hlo hhi
      linarith
    rw [hemp]
    exact isCompact_empty

/-- `cantileverLeftEdge twoH` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_cantileverLeftEdge (twoH : ℝ) :
    IsClosed (cantileverLeftEdge twoH) :=
  (isCompact_cantileverLeftEdge twoH).isClosed

/-- **Exact Euclidean distance to the clamped left edge**: for every point `x` in
`cantileverDomain L twoH`, the shortest Euclidean distance to `cantileverLeftEdge twoH` equals the
horizontal coordinate `x 0`. -/
theorem boundaryDistance_cantileverLeftEdge_eq {L twoH : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cantileverDomain L twoH) :
    boundaryDistance (cantileverLeftEdge twoH) x = x 0 := by
  rcases hx with ⟨⟨hx0_nonneg, _⟩, hx1_mem⟩
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), x 1]
  have hy₀ : y₀ ∈ cantileverLeftEdge twoH := ⟨rfl, hx1_mem⟩
  have hdist_y₀ : dist x y₀ = x 0 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have h0 : dist (x 0) (y₀ 0) = |x 0| := by simp [y₀]
    have h1 : dist (x 1) (y₀ 1) = 0 := by simp [y₀]
    rw [h0, h1, sq_abs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx0_nonneg]
  apply le_antisymm
  · rw [boundaryDistance_def, ← hdist_y₀]
    exact Metric.infDist_le_dist_of_mem hy₀
  · rw [boundaryDistance_def, Metric.le_infDist ⟨y₀, hy₀⟩]
    intro z hz
    rcases hz with ⟨hz0, _⟩
    have hsq : (x 0) ^ 2 ≤ dist x z ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      have h0 : dist (x 0) (z 0) ^ 2 = (x 0) ^ 2 := by
        rw [hz0, Real.dist_eq, sub_zero, sq_abs]
      rw [h0]
      linarith [sq_nonneg (dist (x 1) (z 1))]
    nlinarith [dist_nonneg (x := x) (y := z)]

/-- On `cantileverDomain L twoH`, the scalar-distance admissible displacement field with zero
boundary function reduces to `(x 0) • F x`. -/
theorem scalarAdmissibleDisp_cantileverLeftEdge_eq {L twoH : ℝ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cantileverDomain L twoH) :
    scalarAdmissibleDisp (fun _ ↦ 0) (boundaryDistance (cantileverLeftEdge twoH)) F x =
      (x 0) • F x := by
  rw [scalarAdmissibleDisp_def, boundaryDistance_cantileverLeftEdge_eq hx, zero_add]

/-- Exact vanishing of `scalarAdmissibleDisp` on the clamped edge `cantileverLeftEdge twoH`. -/
theorem scalarAdmissibleDisp_cantileverLeftEdge_eq_zero {twoH : ℝ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cantileverLeftEdge twoH) :
    scalarAdmissibleDisp (fun _ ↦ 0) (boundaryDistance (cantileverLeftEdge twoH)) F x = 0 :=
  scalarAdmissibleDisp_boundaryDistance_eq_of_mem (fun _ ↦ 0) F hx

/-- Right-boundary downward shear traction vector $(0, -\bar{T})$ with benchmark $\bar{T} = 6$. -/
def cantileverShearTraction (Tbar : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(0 : ℝ), -Tbar]

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverShearTraction`. -/
theorem cantileverShearTraction_def (Tbar : ℝ) :
    cantileverShearTraction Tbar = WithLp.toLp 2 ![(0 : ℝ), -Tbar] := rfl

/-- Euclidean norm of `cantileverShearTraction Tbar` equals `|Tbar|` (`6` for `Tbar = 6`). -/
theorem norm_cantileverShearTraction (Tbar : ℝ) :
    ‖cantileverShearTraction Tbar‖ = |Tbar| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, cantileverShearTraction_def]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Uniform right-boundary collocation grid of `101` points on `{8} × [0, 2]` with spacing
`dy = 0.02`. -/
def cantileverRightGrid (k : Fin 101) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(8 : ℝ), (0.02 : ℝ) * (k.1 : ℝ)]

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverRightGrid`. -/
theorem cantileverRightGrid_def (k : Fin 101) :
    cantileverRightGrid k = WithLp.toLp 2 ![(8 : ℝ), (0.02 : ℝ) * (k.1 : ℝ)] := rfl

/-- Exact grid-spacing relation `2 / 100 = 0.02` and cardinality `101` for `cantileverRightGrid`,
lying inside `cantileverRightEdge 8 2`. -/
theorem card_cantileverRightGrid :
    Fintype.card (Fin 101) = 101 ∧ (2 : ℝ) / (100 : ℝ) = (0.02 : ℝ) ∧
      cantileverRightGrid ⟨0, by omega⟩ = WithLp.toLp 2 ![(8 : ℝ), 0] ∧
      cantileverRightGrid ⟨100, by omega⟩ = WithLp.toLp 2 ![(8 : ℝ), 2] ∧
      ∀ k : Fin 101, cantileverRightGrid k ∈ cantileverRightEdge 8 2 := by
  refine ⟨Fintype.card_fin 101, by norm_num, ?_, ?_, fun k ↦ ?_⟩
  · ext i; fin_cases i <;> simp [cantileverRightGrid_def]
  · ext i; fin_cases i
    · simp [cantileverRightGrid_def]
    · simp [cantileverRightGrid_def]; norm_num
  · refine ⟨rfl, ?_, ?_⟩
    · change (0 : ℝ) ≤ (0.02 : ℝ) * (k.1 : ℝ)
      positivity
    · change (0.02 : ℝ) * (k.1 : ℝ) ≤ 2
      have hk : (k.1 : ℝ) ≤ 100 := by exact_mod_cast Nat.le_of_lt_succ k.2
      linarith

/-- Uniform domain sampling grid of `401 × 101 = 40501` points on `[0, 8] × [0, 2]` with spacing
`0.02` in both coordinate directions. -/
def cantileverUniformGrid (p : Fin 401 × Fin 101) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(0.02 : ℝ) * (p.1.1 : ℝ), (0.02 : ℝ) * (p.2.1 : ℝ)]

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverUniformGrid`. -/
theorem cantileverUniformGrid_def (p : Fin 401 × Fin 101) :
    cantileverUniformGrid p =
      WithLp.toLp 2 ![(0.02 : ℝ) * (p.1.1 : ℝ), (0.02 : ℝ) * (p.2.1 : ℝ)] := rfl

/-- Exact point count `401 * 101 = 40501` and containment of `cantileverUniformGrid` in
`cantileverDomain 8 2`. -/
theorem card_cantileverUniformGrid :
    Fintype.card (Fin 401 × Fin 101) = 40501 ∧ (8 : ℝ) / (400 : ℝ) = (0.02 : ℝ) ∧
      ∀ p : Fin 401 × Fin 101, cantileverUniformGrid p ∈ cantileverDomain 8 2 := by
  refine ⟨by simp, by norm_num, fun p ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · change (0 : ℝ) ≤ (0.02 : ℝ) * (p.1.1 : ℝ); positivity
  · change (0.02 : ℝ) * (p.1.1 : ℝ) ≤ 8
    have hp1 : (p.1.1 : ℝ) ≤ 400 := by exact_mod_cast Nat.le_of_lt_succ p.1.2
    linarith
  · change (0 : ℝ) ≤ (0.02 : ℝ) * (p.2.1 : ℝ); positivity
  · change (0.02 : ℝ) * (p.2.1 : ℝ) ≤ 2
    have hp2 : (p.2.1 : ℝ) ≤ 100 := by exact_mod_cast Nat.le_of_lt_succ p.2.2
    linarith

/-- Benchmark Material 1 (`E₁ = 8500`, `ν = 0.3`) for the two-material cantilever beams. -/
def cantileverMat1 : IsotropicModuli := ⟨8500, 0.3⟩

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverMat1`. -/
theorem cantileverMat1_def : cantileverMat1 = ⟨8500, 0.3⟩ := rfl

/-- Benchmark Material 2 (`E₂ = 43000`, `ν = 0.3`) for the two-material cantilever beams. -/
def cantileverMat2 : IsotropicModuli := ⟨43000, 0.3⟩

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cantileverMat2`. -/
theorem cantileverMat2_def : cantileverMat2 = ⟨43000, 0.3⟩ := rfl

/-- Both benchmark cantilever materials satisfy plane-stress and three-dimensional / plane-strain
thermodynamic admissibility. -/
theorem isAdmissible_cantileverModuli :
    cantileverMat1.IsPlaneStressAdmissible ∧ cantileverMat1.IsThreeDimAdmissible ∧
      cantileverMat2.IsPlaneStressAdmissible ∧ cantileverMat2.IsThreeDimAdmissible := by
  simp only [IsotropicModuli.isPlaneStressAdmissible_iff,
    IsotropicModuli.isThreeDimAdmissible_iff, cantileverMat1_def, cantileverMat2_def]
  norm_num

/-- Parameter count of the `[2, 5, 5, 5, 2]` KAN architecture with grid size `G = 10` and B-spline
order `k = 3` equals `1050`. -/
theorem cantilever_kanChainParams :
    NeuralNetwork.kanChainParams 2 2 [5, 5, 5] 10 3 = 1050 :=
  NeuralNetwork.kanChainParams_two_five_ten_three

end CantileverSetup

/-! ### 2. Straight, Wavy, Stepped, and Three-Layer Cantilever Interface Geometries -/

section InterfaceGeometries

private lemma measurePreserving_euclidFinTwoToProd :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) volume volume := by
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      MeasurableEquiv.finTwoArrow ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm := rfl
  rw [hcomp]
  exact (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma volume_coord_box (s₀ s₁ : Set ℝ) (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x 0 ∈ s₀ ∧ x 1 ∈ s₁} =
      volume s₀ * volume s₁ := by
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ⁻¹' (s₀ ×ˢ s₁) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s₀ ∧ x 1 ∈ s₁} := rfl
  rw [← hpre,
    measurePreserving_euclidFinTwoToProd.measure_preimage (hs₀.prod hs₁).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]

private lemma volume_graph_zero (f : ℝ → ℝ) (hf : Measurable f) (s : Set ℝ)
    (hs : MeasurableSet s) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x | x 0 ∈ s ∧ x 1 = f (x 0)} = 0 := by
  let G : Set (ℝ × ℝ) := {p | p.1 ∈ s ∧ p.2 = f p.1}
  have hG_meas : MeasurableSet G :=
    (measurable_fst hs).inter (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ⁻¹' G =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 = f (x 0)} := rfl
  rw [← hpre, measurePreserving_euclidFinTwoToProd.measure_preimage hG_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hG_meas]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' G) = 0 := by
    intro x
    by_cases hx : x ∈ s
    · have h1 : Prod.mk x ⁻¹' G = {f x} := by ext y; simp [G, hx]
      rw [h1, Real.volume_singleton]
    · have h0 : Prod.mk x ⁻¹' G = ∅ := by ext y; simp [G, hx]
      rw [h0, measure_empty]
  simp [hsec]

private lemma measurableSet_closed_band {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ Icc (f (x 0)) (g (x 0))} := by
  have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _) |>.measurable
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _) |>.measurable
  have heq : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ Icc (f (x 0)) (g (x 0))} =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' s ∩
        ({x | f (x 0) ≤ x 1} ∩ {x | x 1 ≤ g (x 0)}) := by
    ext x; simp [Icc]
  rw [heq]
  exact (hm0 hs).inter
    ((measurableSet_le (hf.comp hm0) hm1).inter (measurableSet_le hm1 (hg.comp hm0)))

private lemma volume_closed_band_eq_setIntegral {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {s : Set ℝ} (hs : MeasurableSet s)
    (hf_int : IntegrableOn f s volume) (hg_int : IntegrableOn g s volume)
    (hfg : ∀ x ∈ s, f x ≤ g x) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x | x 0 ∈ s ∧ x 1 ∈ Icc (f (x 0)) (g (x 0))} =
        ENNReal.ofReal (∫ x in s, (g x - f x)) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ s ∧ x 1 ∈ Icc (f (x 0)) (g (x 0))}
  let Bo : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ s ∧ x 1 ∈ Ioo (f (x 0)) (g (x 0))}
  let Gf : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ s ∧ x 1 = f (x 0)}
  let Gg : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ s ∧ x 1 = g (x 0)}
  have hsub : B ⊆ Bo ∪ Gf ∪ Gg := by
    intro x ⟨hxs, hy1, hy2⟩
    rcases eq_or_lt_of_le hy1 with h1 | h1
    · exact Or.inl (Or.inr ⟨hxs, h1.symm⟩)
    · rcases eq_or_lt_of_le hy2 with h2 | h2
      · exact Or.inr ⟨hxs, h2⟩
      · exact Or.inl (Or.inl ⟨hxs, h1, h2⟩)
  have hsup : Bo ⊆ B := fun x ⟨hxs, hy1, hy2⟩ ↦ ⟨hxs, hy1.le, hy2.le⟩
  have hle : volume B ≤ volume Bo := by
    calc volume B ≤ volume (Bo ∪ Gf ∪ Gg) := measure_mono hsub
      _ ≤ volume Bo + volume Gf + volume Gg := by
          exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = volume Bo := by rw [volume_graph_zero f hf s hs, volume_graph_zero g hg s hs]; simp
  have hBo_eq : volume B = volume Bo := le_antisymm hle (measure_mono hsup)
  rw [hBo_eq]
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ⁻¹' regionBetween f g s = Bo := rfl
  rw [← hpre, measurePreserving_euclidFinTwoToProd.measure_preimage
    (measurableSet_regionBetween hf hg hs).nullMeasurableSet,
    Measure.volume_eq_prod, volume_regionBetween_eq_integral hf_int hg_int hs hfg]
  rfl

private lemma graph_band_partition (f : ℝ → ℝ) (hf : Measurable f)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 8, f x ∈ Icc (0 : ℝ) 2) :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (f (x 0))} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (f (x 0)) 2} =
      cantileverDomain 8 2 ∧
    AEDisjoint volume
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (f (x 0))}
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (f (x 0)) 2} := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [cantileverDomain_def, mem_union, mem_ofPred_eq, mem_Icc]
    refine ⟨?_, fun ⟨hx0, hy0, hy2⟩ ↦ ?_⟩
    · rintro (⟨hx0, hy0, hyh⟩ | ⟨hx0, hyh, hy2⟩)
      · exact ⟨hx0, hy0, hyh.trans (hmem _ hx0).2⟩
      · exact ⟨hx0, (hmem _ hx0).1.trans hyh, hy2⟩
    · rcases le_total (x 1) (f (x 0)) with hle | hge
      · exact Or.inl ⟨hx0, hy0, hle⟩
      · exact Or.inr ⟨hx0, hge, hy2⟩
  · change volume ({x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (f (x 0))} ∩
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (f (x 0)) 2}) = 0
    have hinter :
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (f (x 0))} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (f (x 0)) 2} =
          {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 = f (x 0)} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
      refine ⟨fun ⟨⟨hx0, _, hle⟩, ⟨_, hge, _⟩⟩ ↦ ⟨hx0, le_antisymm hle hge⟩,
        fun ⟨hx0, hy⟩ ↦ ?_⟩
      have hh := hmem _ hx0
      exact ⟨⟨hx0, hy ▸ hh.1, le_of_eq hy⟩, ⟨hx0, ge_of_eq hy, hy ▸ hh.2⟩⟩
    rw [hinter]
    exact volume_graph_zero f hf (Icc 0 8) measurableSet_Icc

/-! #### 2.1 Straight Interface (`y = 1`) -/

/-- Lower material subdomain `[0, 8] × [0, 1]` for the straight-interface cantilever beam. -/
def straightLowerDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (0 : ℝ) 1}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.straightLowerDomain`. -/
theorem straightLowerDomain_def :
    straightLowerDomain = {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (0 : ℝ) 1} := rfl

/-- Upper material subdomain `[0, 8] × [1, 2]` for the straight-interface cantilever beam. -/
def straightUpperDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (1 : ℝ) 2}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.straightUpperDomain`. -/
theorem straightUpperDomain_def :
    straightUpperDomain = {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (1 : ℝ) 2} := rfl

/-- Exact union and `AEDisjoint` partition of `cantileverDomain 8 2` by `straightLowerDomain` and
`straightUpperDomain`. -/
theorem straightInterface_partition :
    straightLowerDomain ∪ straightUpperDomain = cantileverDomain 8 2 ∧
      AEDisjoint volume straightLowerDomain straightUpperDomain :=
  graph_band_partition (fun _ ↦ 1) measurable_const fun _ _ ↦ ⟨by norm_num, by norm_num⟩

/-- `straightLowerDomain` has exact Lebesgue area `8`. -/
theorem volume_straightLowerDomain :
    volume straightLowerDomain = 8 := by
  rw [straightLowerDomain_def, volume_coord_box _ _ measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc]
  norm_num

/-- `straightUpperDomain` has exact Lebesgue area `8`. -/
theorem volume_straightUpperDomain :
    volume straightUpperDomain = 8 := by
  rw [straightUpperDomain_def, volume_coord_box _ _ measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc]
  norm_num

/-- Layer-indexed isotropic moduli for the two-material cantilever beams
(`fig_cantilever_straight_interface.pdf`, `fig_cantilever_wavy_interface.pdf`,
`fig_cantilever_stepped_interface.pdf`): lower region `i = 0` is Material 2 (`E₂ = 43000`,
`ν = 0.3`) and upper region `i = 1` is Material 1 (`E₁ = 8500`, `ν = 0.3`). -/
def twoLayerCantileverModuli : Fin 2 → IsotropicModuli
  | 0 => cantileverMat2
  | 1 => cantileverMat1

/-- Admissibility and Young's-modulus contrast (`43000 / 8500 = 86 / 17 > 5`) of
`twoLayerCantileverModuli`. -/
theorem isAdmissible_and_contrast_twoLayerCantileverModuli :
    (∀ i : Fin 2, (twoLayerCantileverModuli i).IsPlaneStressAdmissible ∧
      (twoLayerCantileverModuli i).IsThreeDimAdmissible) ∧
      (twoLayerCantileverModuli 0).youngModulus /
        (twoLayerCantileverModuli 1).youngModulus = 86 / 17 ∧
      (5 : ℝ) < (twoLayerCantileverModuli 0).youngModulus /
        (twoLayerCantileverModuli 1).youngModulus := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨isAdmissible_cantileverModuli.2.2.1, isAdmissible_cantileverModuli.2.2.2⟩
    · exact ⟨isAdmissible_cantileverModuli.1, isAdmissible_cantileverModuli.2.1⟩
  · simp only [twoLayerCantileverModuli, cantileverMat2_def, cantileverMat1_def]; norm_num
  · simp only [twoLayerCantileverModuli, cantileverMat2_def, cantileverMat1_def]; norm_num

private lemma twoDomainCantileverPotentialEnergy_eq_sum
    {Ω₀ Ω₁ : Set (EuclideanSpace ℝ (Fin 2))}
    (hmeas₀ : NullMeasurableSet Ω₀ volume) (hmeas₁ : NullMeasurableSet Ω₁ volume)
    (hpart : Ω₀ ∪ Ω₁ = cantileverDomain 8 2 ∧ AEDisjoint volume Ω₀ Ω₁)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    {lamField muField : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γσ : Set (EuclideanSpace ℝ (Fin 2))}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hint₀ : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      Ω₀ volume)
    (hint₁ : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      Ω₁ volume) :
    potentialEnergyLoss volume ν lamField muField pBar (cantileverDomain 8 2) Γσ u =
      internalStrainEnergy volume lamField muField Ω₀ u +
        internalStrainEnergy volume lamField muField Ω₁ u -
        externalWork ν pBar Γσ u := by
  let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![Ω₀, Ω₁]
  have hunion : (⋃ i : Fin 2, Ωs i) = cantileverDomain 8 2 := by
    rw [← hpart.1]; ext x; simp [Ωs, Fin.exists_fin_two]
  have hmeas : ∀ i : Fin 2, NullMeasurableSet (Ωs i) volume := fun i ↦ by fin_cases i <;> assumption
  have hdisj : Pairwise (fun i j : Fin 2 ↦ AEDisjoint volume (Ωs i) (Ωs j)) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hpart.2
    · exact hpart.2.symm
    · exact absurd rfl hij
  have hint : ∀ i : Fin 2, IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      (Ωs i) volume := fun i ↦ by fin_cases i <;> assumption
  rw [← hunion, multiMaterialPotentialEnergy_eq_sum hmeas hdisj u hint, Fin.sum_univ_two]; rfl

/-- **Straight-interface two-material potential energy additivity**
(`fig_cantilever_straight_interface.pdf`): on `cantileverDomain 8 2`, `potentialEnergyLoss` under
Lebesgue volume measure splits into the sum of the lower and upper layer strain energies minus
external traction work. -/
theorem straightCantileverPotentialEnergy_eq_sum
    {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    {lamField muField : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γσ : Set (EuclideanSpace ℝ (Fin 2))}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hintL : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      straightLowerDomain volume)
    (hintU : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      straightUpperDomain volume) :
    potentialEnergyLoss volume ν lamField muField pBar (cantileverDomain 8 2) Γσ u =
      internalStrainEnergy volume lamField muField straightLowerDomain u +
        internalStrainEnergy volume lamField muField straightUpperDomain u -
        externalWork ν pBar Γσ u :=
  twoDomainCantileverPotentialEnergy_eq_sum
    (measurableSet_closed_band measurable_const measurable_const
      measurableSet_Icc).nullMeasurableSet
    (measurableSet_closed_band measurable_const measurable_const
      measurableSet_Icc).nullMeasurableSet
    straightInterface_partition u hintL hintU

/-! #### 2.2 Wavy Interface (Two Antisymmetric Circular Arcs of Radius `√85`) -/

/-- Wavy interface height function on `[0, 8]`, consisting of the upper circular arc centered at
`(2, -8)` of radius `√85` on `[0, 4]` and the lower circular arc centered at `(6, 10)` of radius
`√85` on `(4, 8]`. -/
noncomputable def wavyInterfaceHeight (x : ℝ) : ℝ :=
  if x ≤ 4 then -8 + Real.sqrt (85 - (x - 2) ^ 2) else 10 - Real.sqrt (85 - (x - 6) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2508_16999.wavyInterfaceHeight`. -/
theorem wavyInterfaceHeight_def (x : ℝ) :
    wavyInterfaceHeight x =
      if x ≤ 4 then -8 + Real.sqrt (85 - (x - 2) ^ 2)
      else 10 - Real.sqrt (85 - (x - 6) ^ 2) := rfl

private lemma sqrt_81_eq : Real.sqrt 81 = 9 := by
  rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact left endpoint, midpoint, and right endpoint values of `wavyInterfaceHeight`:
`wavyInterfaceHeight 0 = 1`, `wavyInterfaceHeight 4 = 1`, and `wavyInterfaceHeight 8 = 1`. -/
theorem wavyInterfaceHeight_endpoints :
    wavyInterfaceHeight 0 = 1 ∧ wavyInterfaceHeight 4 = 1 ∧ wavyInterfaceHeight 8 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wavyInterfaceHeight_def, ite_eq_left (by norm_num)]
    norm_num [sqrt_81_eq]
  · rw [wavyInterfaceHeight_def, ite_eq_left le_rfl]
    norm_num [sqrt_81_eq]
  · rw [wavyInterfaceHeight_def, ite_eq_right (by norm_num)]
    norm_num [sqrt_81_eq]

/-- Right-arc expression of `wavyInterfaceHeight` holds on the entire right half `x ∈ Icc 4 8`
(including the junction `x = 4`). -/
theorem wavyInterfaceHeight_eq_right_of_ge {x : ℝ} (hx : 4 ≤ x) :
    wavyInterfaceHeight x = 10 - Real.sqrt (85 - (x - 6) ^ 2) := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [wavyInterfaceHeight_endpoints.2.1]
    norm_num [sqrt_81_eq]
  · rw [wavyInterfaceHeight_def, ite_eq_right (not_le.mpr hgt)]

/-- Left circular-arc identity: for `x ∈ Icc 0 4`,
`(x - 2)^2 + (wavyInterfaceHeight x + 8)^2 = 85`. -/
theorem wavyInterfaceHeight_left_circle {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 4) :
    (x - 2) ^ 2 + (wavyInterfaceHeight x + 8) ^ 2 = 85 := by
  rcases hx with ⟨hx0, hx4⟩
  rw [wavyInterfaceHeight_def, ite_eq_left hx4]
  have hrad : 0 ≤ 85 - (x - 2) ^ 2 := by nlinarith
  have hcancel : -8 + Real.sqrt (85 - (x - 2) ^ 2) + 8 = Real.sqrt (85 - (x - 2) ^ 2) := by ring
  rw [hcancel, Real.sq_sqrt hrad]
  ring

/-- Right circular-arc identity: for `x ∈ Icc 4 8`,
`(x - 6)^2 + (wavyInterfaceHeight x - 10)^2 = 85`. -/
theorem wavyInterfaceHeight_right_circle {x : ℝ} (hx : x ∈ Icc (4 : ℝ) 8) :
    (x - 6) ^ 2 + (wavyInterfaceHeight x - 10) ^ 2 = 85 := by
  rcases hx with ⟨hx4, hx8⟩
  rw [wavyInterfaceHeight_eq_right_of_ge hx4]
  have hrad : 0 ≤ 85 - (x - 6) ^ 2 := by nlinarith
  have hcancel : (10 - Real.sqrt (85 - (x - 6) ^ 2) - 10) ^ 2 =
      (Real.sqrt (85 - (x - 6) ^ 2)) ^ 2 := by ring
  rw [hcancel, Real.sq_sqrt hrad]
  ring

/-- **Point-reflection antisymmetry about `(4, 1)`**: for every `x`,
`wavyInterfaceHeight (8 - x) = 2 - wavyInterfaceHeight x`. -/
theorem wavyInterfaceHeight_antisymm (x : ℝ) :
    wavyInterfaceHeight (8 - x) = 2 - wavyInterfaceHeight x := by
  rcases lt_trichotomy x 4 with hlt | rfl | hgt
  · have h8x : ¬ (8 - x ≤ 4) := by linarith
    rw [wavyInterfaceHeight_def, ite_eq_right h8x, wavyInterfaceHeight_def, ite_eq_left hlt.le]
    have hsq : (8 - x - 6) ^ 2 = (x - 2) ^ 2 := by ring
    rw [hsq]
    ring
  · norm_num [wavyInterfaceHeight_endpoints.2.1]
  · have h8x : 8 - x ≤ 4 := by linarith
    rw [wavyInterfaceHeight_def, ite_eq_left h8x, wavyInterfaceHeight_def,
      ite_eq_right (not_le.mpr hgt)]
    have hsq : (8 - x - 2) ^ 2 = (x - 6) ^ 2 := by ring
    rw [hsq]
    ring

/-- Strict interior containment: for all `x ∈ Icc 0 8`, `0 < wavyInterfaceHeight x < 2`. -/
theorem wavyInterfaceHeight_mem_Ioo {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 8) :
    wavyInterfaceHeight x ∈ Ioo (0 : ℝ) 2 := by
  rcases hx with ⟨hx0, hx8⟩
  by_cases hx4 : x ≤ 4
  · rw [wavyInterfaceHeight_def, ite_eq_left hx4]
    have hlo : (8 : ℝ) < Real.sqrt (85 - (x - 2) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    have hhi : Real.sqrt (85 - (x - 2) ^ 2) < 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    exact ⟨by linarith, by linarith⟩
  · push Not at hx4
    rw [wavyInterfaceHeight_def, ite_eq_right (not_le.mpr hx4)]
    have hlo : (8 : ℝ) < Real.sqrt (85 - (x - 6) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    have hhi : Real.sqrt (85 - (x - 6) ^ 2) < 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_leftArc {x : ℝ} (hrad : 85 - (x - 2) ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ -8 + Real.sqrt (85 - (t - 2) ^ 2))
      (-(x - 2) / Real.sqrt (85 - (x - 2) ^ 2)) x := by
  have hquad : HasDerivAt (fun t : ℝ ↦ 85 - (t - 2) ^ 2) (-2 * (x - 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 2) ^ 2) (2 * (x - 2) ^ 1 * 1) x :=
      ((hasDerivAt_id x).sub_const 2).pow 2
    have h2 := (hasDerivAt_const x (85 : ℝ)).sub h1
    exact h2.congr_deriv (by ring)
  have hsq := (Real.hasDerivAt_sqrt hrad).comp x hquad
  have hadd := (hasDerivAt_const x (-8 : ℝ)).add hsq
  exact hadd.congr_deriv (by ring)

private lemma hasDerivAt_rightArc {x : ℝ} (hrad : 85 - (x - 6) ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ 10 - Real.sqrt (85 - (t - 6) ^ 2))
      ((x - 6) / Real.sqrt (85 - (x - 6) ^ 2)) x := by
  have hquad : HasDerivAt (fun t : ℝ ↦ 85 - (t - 6) ^ 2) (-2 * (x - 6)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 6) ^ 2) (2 * (x - 6) ^ 1 * 1) x :=
      ((hasDerivAt_id x).sub_const 6).pow 2
    have h2 := (hasDerivAt_const x (85 : ℝ)).sub h1
    exact h2.congr_deriv (by ring)
  have hsq := (Real.hasDerivAt_sqrt hrad).comp x hquad
  have hsub := (hasDerivAt_const x (10 : ℝ)).sub hsq
  exact hsub.congr_deriv (by ring)

/-- **$C^1$ tangent continuity at the junction `x = 4`**: the left and right circular arcs meet at
`(4, 1)` with common derivative `-2 / 9`. -/
theorem hasDerivAt_wavyInterfaceHeight_four :
    HasDerivAt wavyInterfaceHeight (-2 / 9) 4 := by
  have hleft : HasDerivWithinAt wavyInterfaceHeight (-2 / 9) (Iic 4) 4 := by
    have hd := (hasDerivAt_leftArc (x := 4) (by norm_num)).hasDerivWithinAt (s := Iic 4)
    have hval : -((4 : ℝ) - 2) / Real.sqrt (85 - (4 - 2) ^ 2) = -2 / 9 := by
      norm_num [sqrt_81_eq]
    rw [hval] at hd
    exact hd.congr (fun x (hx : x ≤ 4) ↦ by rw [wavyInterfaceHeight_def, ite_eq_left hx])
      (by rw [wavyInterfaceHeight_def, ite_eq_left le_rfl])
  have hright : HasDerivWithinAt wavyInterfaceHeight (-2 / 9) (Ici 4) 4 := by
    have hd := (hasDerivAt_rightArc (x := 4) (by norm_num)).hasDerivWithinAt (s := Ici 4)
    have hval : ((4 : ℝ) - 6) / Real.sqrt (85 - (4 - 6) ^ 2) = -2 / 9 := by
      norm_num [sqrt_81_eq]
    rw [hval] at hd
    exact hd.congr (fun x hx ↦ wavyInterfaceHeight_eq_right_of_ge hx)
      (wavyInterfaceHeight_eq_right_of_ge le_rfl)
  have hunion := hleft.union hright
  rw [Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

/-- Explicit piecewise derivative formula for `wavyInterfaceHeight` on `Icc 0 8`. -/
noncomputable def wavyInterfaceSlope (x : ℝ) : ℝ :=
  if x ≤ 4 then -(x - 2) / Real.sqrt (85 - (x - 2) ^ 2)
  else (x - 6) / Real.sqrt (85 - (x - 6) ^ 2)

private lemma hasDerivAt_wavyInterfaceHeight_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 8) :
    HasDerivAt wavyInterfaceHeight (wavyInterfaceSlope x) x := by
  rcases hx with ⟨hx0, hx8⟩
  rcases lt_trichotomy x 4 with hlt | rfl | hgt
  · have hrad : 85 - (x - 2) ^ 2 ≠ 0 := by nlinarith
    have hd := hasDerivAt_leftArc hrad
    have hev : wavyInterfaceHeight =ᶠ[𝓝 x] fun t ↦ -8 + Real.sqrt (85 - (t - 2) ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [wavyInterfaceHeight_def, ite_eq_left (le_of_lt ht)]
    rw [wavyInterfaceSlope, ite_eq_left hlt.le]
    exact hd.congr_of_eventuallyEq hev
  · have hs4 : wavyInterfaceSlope 4 = -2 / 9 := by
      rw [wavyInterfaceSlope, ite_eq_left le_rfl]
      norm_num [sqrt_81_eq]
    rw [hs4]
    exact hasDerivAt_wavyInterfaceHeight_four
  · have hrad : 85 - (x - 6) ^ 2 ≠ 0 := by nlinarith
    have hd := hasDerivAt_rightArc hrad
    have hev : wavyInterfaceHeight =ᶠ[𝓝 x] fun t ↦ 10 - Real.sqrt (85 - (t - 6) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact wavyInterfaceHeight_eq_right_of_ge (le_of_lt ht)
    rw [wavyInterfaceSlope, ite_eq_right (not_le.mpr hgt)]
    exact hd.congr_of_eventuallyEq hev

/-- **$C^1$ smoothness of the wavy interface**: `wavyInterfaceHeight` is `ContDiffOn ℝ 1` on
`Icc 0 8`. -/
theorem contDiffOn_wavyInterfaceHeight :
    ContDiffOn ℝ 1 wavyInterfaceHeight (Icc 0 8) := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 8) := uniqueDiffOn_Icc (by norm_num)
  rw [contDiffOn_one_iff_derivWithin huniq]
  refine ⟨fun x hx ↦
    (hasDerivAt_wavyInterfaceHeight_of_mem hx).differentiableAt.differentiableWithinAt, ?_⟩
  have hderiv_eq :
      EqOn (derivWithin wavyInterfaceHeight (Icc 0 8)) wavyInterfaceSlope (Icc 0 8) := by
    intro x hx
    exact (hasDerivAt_wavyInterfaceHeight_of_mem hx).hasDerivWithinAt.derivWithin (huniq x hx)
  refine ContinuousOn.congr ?_ hderiv_eq
  have hsub : Icc (0 : ℝ) 8 = Icc 0 4 ∪ Icc 4 8 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hsub]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have h1 : ContinuousOn (fun x : ℝ ↦ -(x - 2) / Real.sqrt (85 - (x - 2) ^ 2)) (Icc 0 4) := by
      refine ContinuousOn.div (by fun_prop) ?_ (fun x hx ↦ ?_)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Real.sqrt_ne_zero'.mpr (by nlinarith [hx.1, hx.2])
    refine h1.congr fun x hx ↦ ?_
    rw [wavyInterfaceSlope, ite_eq_left hx.2]
  · have h2 : ContinuousOn (fun x : ℝ ↦ (x - 6) / Real.sqrt (85 - (x - 6) ^ 2)) (Icc 4 8) := by
      refine ContinuousOn.div (by fun_prop) ?_ (fun x hx ↦ ?_)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Real.sqrt_ne_zero'.mpr (by nlinarith [hx.1, hx.2])
    refine h2.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · rw [wavyInterfaceSlope, ite_eq_left le_rfl]
      norm_num [sqrt_81_eq]
    · rw [wavyInterfaceSlope, ite_eq_right (not_le.mpr hgt)]

/-- Continuity of `wavyInterfaceHeight` on `ℝ`. -/
theorem continuous_wavyInterfaceHeight : Continuous wavyInterfaceHeight := by
  refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    subst hx
    norm_num [sqrt_81_eq]

/-- **Equal-area integral identity via antisymmetry**:
`∫ x in (0 : ℝ)..8, wavyInterfaceHeight x = 8`. -/
theorem intervalIntegral_wavyInterfaceHeight :
    ∫ x in (0 : ℝ)..8, wavyInterfaceHeight x = 8 := by
  have hint : IntervalIntegrable wavyInterfaceHeight volume 0 8 :=
    continuous_wavyInterfaceHeight.intervalIntegrable 0 8
  have hrefl : ∫ x in (0 : ℝ)..8, wavyInterfaceHeight (8 - x) =
      ∫ x in (0 : ℝ)..8, wavyInterfaceHeight x := by
    rw [intervalIntegral.integral_comp_sub_left wavyInterfaceHeight 8]
    simp
  have hanti : ∫ x in (0 : ℝ)..8, wavyInterfaceHeight (8 - x) =
      16 - ∫ x in (0 : ℝ)..8, wavyInterfaceHeight x := by
    have hcongr : ∫ x in (0 : ℝ)..8, wavyInterfaceHeight (8 - x) =
        ∫ x in (0 : ℝ)..8, (2 - wavyInterfaceHeight x) :=
      intervalIntegral.integral_congr fun x _ ↦ wavyInterfaceHeight_antisymm x
    rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_const) hint,
      intervalIntegral.integral_const]
    norm_num
  linarith

/-- Lower material subdomain under the wavy interface on `[0, 8] × [0, 2]`. -/
def wavyLowerDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (wavyInterfaceHeight (x 0))}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.wavyLowerDomain`. -/
theorem wavyLowerDomain_def :
    wavyLowerDomain = {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (wavyInterfaceHeight (x 0))} := rfl

/-- Upper material subdomain above the wavy interface on `[0, 8] × [0, 2]`. -/
def wavyUpperDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (wavyInterfaceHeight (x 0)) 2}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.wavyUpperDomain`. -/
theorem wavyUpperDomain_def :
    wavyUpperDomain = {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (wavyInterfaceHeight (x 0)) 2} := rfl

/-- Exact Lebesgue area `8` of `wavyLowerDomain`. -/
theorem volume_wavyLowerDomain :
    volume wavyLowerDomain = 8 := by
  rw [wavyLowerDomain_def,
    volume_closed_band_eq_setIntegral measurable_const continuous_wavyInterfaceHeight.measurable
      measurableSet_Icc (continuousOn_const.integrableOn_Icc)
      (continuous_wavyInterfaceHeight.continuousOn.integrableOn_Icc)
      (fun x hx ↦ (wavyInterfaceHeight_mem_Ioo hx).1.le)]
  have hint : ∫ x in Icc (0 : ℝ) 8, (wavyInterfaceHeight x - 0) =
      ∫ x in (0 : ℝ)..8, wavyInterfaceHeight x := by
    simp only [sub_zero]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 8),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hint, intervalIntegral_wavyInterfaceHeight]
  norm_num

/-- Exact Lebesgue area `8` of `wavyUpperDomain`. -/
theorem volume_wavyUpperDomain :
    volume wavyUpperDomain = 8 := by
  rw [wavyUpperDomain_def,
    volume_closed_band_eq_setIntegral continuous_wavyInterfaceHeight.measurable measurable_const
      measurableSet_Icc (continuous_wavyInterfaceHeight.continuousOn.integrableOn_Icc)
      (continuousOn_const.integrableOn_Icc)
      (fun x hx ↦ (wavyInterfaceHeight_mem_Ioo hx).2.le)]
  have hint : ∫ x in Icc (0 : ℝ) 8, (2 - wavyInterfaceHeight x) =
      ∫ x in (0 : ℝ)..8, (2 - wavyInterfaceHeight x) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 8),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hint, intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_wavyInterfaceHeight.intervalIntegrable 0 8),
    intervalIntegral.integral_const, intervalIntegral_wavyInterfaceHeight]
  norm_num

/-- Exact union and `AEDisjoint` partition of `cantileverDomain 8 2` by `wavyLowerDomain` and
`wavyUpperDomain` (`fig_cantilever_wavy_interface.pdf`). -/
theorem wavyInterface_partition :
    wavyLowerDomain ∪ wavyUpperDomain = cantileverDomain 8 2 ∧
      AEDisjoint volume wavyLowerDomain wavyUpperDomain :=
  graph_band_partition wavyInterfaceHeight continuous_wavyInterfaceHeight.measurable fun _ hx ↦
    ⟨(wavyInterfaceHeight_mem_Ioo hx).1.le, (wavyInterfaceHeight_mem_Ioo hx).2.le⟩

/-- **Wavy-interface two-material potential energy additivity**
(`fig_cantilever_wavy_interface.pdf`): on `cantileverDomain 8 2`, `potentialEnergyLoss` under
Lebesgue volume measure splits into the sum of the lower and upper layer strain energies minus
external traction work. -/
theorem wavyCantileverPotentialEnergy_eq_sum
    {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    {lamField muField : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γσ : Set (EuclideanSpace ℝ (Fin 2))}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hintL : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      wavyLowerDomain volume)
    (hintU : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      wavyUpperDomain volume) :
    potentialEnergyLoss volume ν lamField muField pBar (cantileverDomain 8 2) Γσ u =
      internalStrainEnergy volume lamField muField wavyLowerDomain u +
        internalStrainEnergy volume lamField muField wavyUpperDomain u -
        externalWork ν pBar Γσ u :=
  twoDomainCantileverPotentialEnergy_eq_sum
    (measurableSet_closed_band measurable_const continuous_wavyInterfaceHeight.measurable
      measurableSet_Icc).nullMeasurableSet
    (measurableSet_closed_band continuous_wavyInterfaceHeight.measurable measurable_const
      measurableSet_Icc).nullMeasurableSet
    wavyInterface_partition u hintL hintU

/-! #### 2.3 Stepped Interface (`a = 1.2, b = 0.8, d = 4, e = 0.4`) -/

/-- Stepped interface height function (`b = 0.8` on `x ≤ 4`, `a = 1.2` on `x > 4`). -/
noncomputable def steppedInterfaceHeight (x : ℝ) : ℝ :=
  if x ≤ 4 then 0.8 else 1.2

/-- Definitional unfolding of `Papers.arxiv_2508_16999.steppedInterfaceHeight`. -/
theorem steppedInterfaceHeight_def (x : ℝ) :
    steppedInterfaceHeight x = if x ≤ 4 then 0.8 else 1.2 := rfl

/-- Exact geometric parameter relations for the stepped interface:
step jump `1.2 - 0.8 = 0.4`, midpoint `8 / 2 = 4`, and equal rectangular sub-areas
`4 * 0.8 + 4 * 1.2 = 8` and `16 - 8 = 8`. -/
theorem steppedInterface_params :
    (1.2 : ℝ) - 0.8 = 0.4 ∧ (8 : ℝ) / 2 = 4 ∧
      (4 : ℝ) * 0.8 + 4 * 1.2 = 8 ∧ (16 : ℝ) - (4 * 0.8 + 4 * 1.2) = 8 := by
  norm_num

/-- Lower material subdomain under the stepped interface on `[0, 8] × [0, 2]`. -/
def steppedLowerDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (steppedInterfaceHeight (x 0))}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.steppedLowerDomain`. -/
theorem steppedLowerDomain_def :
    steppedLowerDomain =
      {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc 0 (steppedInterfaceHeight (x 0))} := rfl

/-- Upper material subdomain above the stepped interface on `[0, 8] × [0, 2]`. -/
def steppedUpperDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (steppedInterfaceHeight (x 0)) 2}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.steppedUpperDomain`. -/
theorem steppedUpperDomain_def :
    steppedUpperDomain =
      {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc (steppedInterfaceHeight (x 0)) 2} := rfl

private lemma measurable_steppedInterfaceHeight : Measurable steppedInterfaceHeight :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma steppedInterfaceHeight_mem_Icc (x : ℝ) :
    steppedInterfaceHeight x ∈ Icc (0 : ℝ) 2 := by
  rw [steppedInterfaceHeight_def]
  split_ifs <;> constructor <;> norm_num

/-- Exact union and `AEDisjoint` partition of `cantileverDomain 8 2` by `steppedLowerDomain` and
`steppedUpperDomain` (`fig_cantilever_stepped_interface.pdf`). -/
theorem steppedInterface_partition :
    steppedLowerDomain ∪ steppedUpperDomain = cantileverDomain 8 2 ∧
      AEDisjoint volume steppedLowerDomain steppedUpperDomain :=
  graph_band_partition steppedInterfaceHeight measurable_steppedInterfaceHeight fun x _ ↦
    steppedInterfaceHeight_mem_Icc x

private lemma volume_stepped_band (y₁ y₂ z₁ z₂ : ℝ) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂)
    (harea : 4 * (y₂ - y₁) + 4 * (z₂ - z₁) = 8) :
    volume {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (0 : ℝ) 8 ∧
        x 1 ∈ Icc (if x 0 ≤ 4 then y₁ else z₁) (if x 0 ≤ 4 then y₂ else z₂)} = 8 := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (0 : ℝ) 4 ∧ x 1 ∈ Icc y₁ y₂}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ioc (4 : ℝ) 8 ∧ x 1 ∈ Icc z₁ z₂}
  have hunion :
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Icc (0 : ℝ) 8 ∧
          x 1 ∈ Icc (if x 0 ≤ 4 then y₁ else z₁) (if x 0 ≤ 4 then y₂ else z₂)} = S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_Icc, mem_Ioc]
    by_cases hx4 : x 0 ≤ 4
    · rw [ite_eq_left hx4, ite_eq_left hx4]
      exact ⟨fun ⟨⟨hx0, _⟩, h⟩ ↦ Or.inl ⟨⟨hx0, hx4⟩, h⟩,
        fun h ↦ h.elim (fun ⟨⟨hx0, _⟩, h⟩ ↦ ⟨⟨hx0, by linarith⟩, h⟩)
          (fun ⟨⟨hgt, _⟩, _⟩ ↦ by linarith)⟩
    · have hgt : 4 < x 0 := not_le.mp hx4
      rw [ite_eq_right hx4, ite_eq_right hx4]
      exact ⟨fun ⟨⟨_, hx8⟩, h⟩ ↦ Or.inr ⟨⟨hgt, hx8⟩, h⟩,
        fun h ↦ h.elim (fun ⟨⟨_, hle⟩, _⟩ ↦ by linarith)
          (fun ⟨⟨_, hx8⟩, h⟩ ↦ ⟨⟨by linarith, hx8⟩, h⟩)⟩
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.1.2 hx2.1.1
  have hm2 : MeasurableSet S₂ :=
    measurableSet_closed_band measurable_const measurable_const measurableSet_Ioc
  rw [hunion, measure_union hdisj hm2,
    volume_coord_box _ _ measurableSet_Icc measurableSet_Icc,
    volume_coord_box _ _ measurableSet_Ioc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Ioc, Real.volume_Icc]
  have hcalc : ENNReal.ofReal (4 - 0) * ENNReal.ofReal (y₂ - y₁) +
      ENNReal.ofReal (8 - 4) * ENNReal.ofReal (z₂ - z₁) = ENNReal.ofReal 8 := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (sub_nonneg.mpr hy))
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hz))]
    congr 1; linarith
  rw [hcalc]; norm_num

/-- Exact Lebesgue area `8` of `steppedLowerDomain`. -/
theorem volume_steppedLowerDomain :
    volume steppedLowerDomain = 8 := by
  have heq : steppedLowerDomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (0 : ℝ) 8 ∧
        x 1 ∈ Icc (if x 0 ≤ 4 then (0 : ℝ) else 0) (if x 0 ≤ 4 then 0.8 else 1.2)} := by
    ext x; simp only [steppedLowerDomain_def, steppedInterfaceHeight_def, mem_ofPred_eq]
    split_ifs <;> rfl
  rw [heq]
  exact volume_stepped_band 0 0.8 0 1.2 (by norm_num) (by norm_num) (by norm_num)

/-- Exact Lebesgue area `8` of `steppedUpperDomain`. -/
theorem volume_steppedUpperDomain :
    volume steppedUpperDomain = 8 := by
  have heq : steppedUpperDomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (0 : ℝ) 8 ∧
        x 1 ∈ Icc (if x 0 ≤ 4 then (0.8 : ℝ) else 1.2) (if x 0 ≤ 4 then 2 else 2)} := by
    ext x; simp only [steppedUpperDomain_def, steppedInterfaceHeight_def, mem_ofPred_eq]
    split_ifs <;> rfl
  rw [heq]
  exact volume_stepped_band 0.8 2 1.2 2 (by norm_num) (by norm_num) (by norm_num)

/-- **Stepped-interface two-material potential energy additivity**
(`fig_cantilever_stepped_interface.pdf`): on `cantileverDomain 8 2`, `potentialEnergyLoss` under
Lebesgue volume measure splits into the sum of the lower and upper layer strain energies minus
external traction work. -/
theorem steppedCantileverPotentialEnergy_eq_sum
    {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    {lamField muField : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γσ : Set (EuclideanSpace ℝ (Fin 2))}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hintL : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      steppedLowerDomain volume)
    (hintU : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      steppedUpperDomain volume) :
    potentialEnergyLoss volume ν lamField muField pBar (cantileverDomain 8 2) Γσ u =
      internalStrainEnergy volume lamField muField steppedLowerDomain u +
        internalStrainEnergy volume lamField muField steppedUpperDomain u -
        externalWork ν pBar Γσ u :=
  twoDomainCantileverPotentialEnergy_eq_sum
    (measurableSet_closed_band measurable_const measurable_steppedInterfaceHeight
      measurableSet_Icc).nullMeasurableSet
    (measurableSet_closed_band measurable_steppedInterfaceHeight measurable_const
      measurableSet_Icc).nullMeasurableSet
    steppedInterface_partition u hintL hintU

/-! #### 2.4 Three-Layer Composite Cantilever Beam (`L = 8, 3H = 1.8`) -/

/-- Layer-indexed isotropic moduli from bottom (`i = 0`) to top (`i = 2`) for the three-layer
composite cantilever beam (`fig_cantilever_three.pdf`):
bottom layer `i = 0` (`[0, 8] × [0, 0.6]`) is Material 3 (`E₃ = 100000`, `ν = 0.3`),
middle layer `i = 1` (`[0, 8] × [0.6, 1.2]`) is Material 2 (`E₂ = 20000`, `ν = 0.3`), and
top layer `i = 2` (`[0, 8] × [1.2, 1.8]`) is Material 1 (`E₁ = 3000`, `ν = 0.3`). -/
def threeLayerModuli : Fin 3 → IsotropicModuli
  | 0 => ⟨100000, 0.3⟩
  | 1 => ⟨20000, 0.3⟩
  | 2 => ⟨3000, 0.3⟩

/-- Admissibility and high Young's-modulus contrast (`100000 / 3000 = 100 / 3 > 33` between bottom
Material 3 and top Material 1 in `fig_cantilever_three.pdf`) of the three-layer composite
cantilever beam. -/
theorem isAdmissible_and_contrast_threeLayerModuli :
    (∀ i : Fin 3, (threeLayerModuli i).IsPlaneStressAdmissible ∧
      (threeLayerModuli i).IsThreeDimAdmissible) ∧
      (threeLayerModuli 0).youngModulus / (threeLayerModuli 2).youngModulus = 100 / 3 ∧
      (33 : ℝ) < (threeLayerModuli 0).youngModulus / (threeLayerModuli 2).youngModulus := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;>
      · simp only [IsotropicModuli.isPlaneStressAdmissible_iff,
          IsotropicModuli.isThreeDimAdmissible_iff, threeLayerModuli]
        norm_num
  · simp only [threeLayerModuli]; norm_num
  · simp only [threeLayerModuli]; norm_num

/-- Horizontal layer subdomain `[0, 8] × [0.6 * i, 0.6 * (i + 1)]` of the three-layer composite
cantilever beam (`3 * 0.6 = 1.8`). -/
def threeLayerSubdomain (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 ∈ Icc ((0.6 : ℝ) * (i.1 : ℝ)) ((0.6 : ℝ) * ((i.1 : ℝ) + 1))}

/-- Definitional unfolding of `Papers.arxiv_2508_16999.threeLayerSubdomain`. -/
theorem threeLayerSubdomain_def (i : Fin 3) :
    threeLayerSubdomain i =
      {x | x 0 ∈ Icc (0 : ℝ) 8 ∧
        x 1 ∈ Icc ((0.6 : ℝ) * (i.1 : ℝ)) ((0.6 : ℝ) * ((i.1 : ℝ) + 1))} := rfl

/-- Exact union `⋃ i, threeLayerSubdomain i = cantileverDomain 8 1.8`, pairwise `AEDisjoint`ness,
and equal layer Lebesgue measure `4.8`. -/
theorem threeLayerSubdomain_partition_and_volume :
    (⋃ i : Fin 3, threeLayerSubdomain i) = cantileverDomain 8 1.8 ∧
      Pairwise (fun i j : Fin 3 ↦ AEDisjoint volume (threeLayerSubdomain i)
        (threeLayerSubdomain j)) ∧
      ∀ i : Fin 3, volume (threeLayerSubdomain i) = ENNReal.ofReal 4.8 := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, threeLayerSubdomain_def, cantileverDomain_def, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨i, hx0, hy1, hy2⟩
      fin_cases i <;>
        exact ⟨hx0, by norm_num at hy1 hy2; linarith, by norm_num at hy1 hy2; linarith⟩
    · rintro ⟨hx0, hy0, hy18⟩
      by_cases h1 : x 1 ≤ 0.6
      · refine ⟨0, hx0, ?_, ?_⟩ <;> simp <;> linarith
      · by_cases h2 : x 1 ≤ 1.2
        · refine ⟨1, hx0, ?_, ?_⟩ <;> simp <;> linarith
        · refine ⟨2, hx0, ?_, ?_⟩ <;> simp <;> linarith
  · intro i j hij
    change volume (threeLayerSubdomain i ∩ threeLayerSubdomain j) = 0
    have hsub : threeLayerSubdomain i ∩ threeLayerSubdomain j ⊆
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 = 0.6} ∪
          {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 = 1.2} := by
      intro x ⟨hxi, hxj⟩
      simp only [threeLayerSubdomain_def, mem_ofPred_eq, mem_Icc] at hxi hxj
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · norm_num at hxi hxj; exact Or.inl ⟨hxi.1, by linarith⟩
      · norm_num at hxi hxj; exfalso; linarith
      · norm_num at hxi hxj; exact Or.inl ⟨hxi.1, by linarith⟩
      · exact absurd rfl hij
      · norm_num at hxi hxj; exact Or.inr ⟨hxi.1, by linarith⟩
      · norm_num at hxi hxj; exfalso; linarith
      · norm_num at hxi hxj; exact Or.inr ⟨hxi.1, by linarith⟩
      · exact absurd rfl hij
    refine le_antisymm ?_ bot_le
    calc volume (threeLayerSubdomain i ∩ threeLayerSubdomain j)
        ≤ volume ({x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 = 0.6} ∪
            {x | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 = 1.2}) := measure_mono hsub
      _ ≤ volume {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 = 0.6} +
            volume {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 8 ∧ x 1 = 1.2} :=
          measure_union_le _ _
      _ = 0 := by
          rw [volume_graph_zero (fun _ ↦ 0.6) measurable_const _ measurableSet_Icc,
            volume_graph_zero (fun _ ↦ 1.2) measurable_const _ measurableSet_Icc, add_zero]
  · rw [threeLayerSubdomain_def, volume_coord_box _ _ measurableSet_Icc measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc]
    fin_cases i <;>
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- **Three-layer composite potential energy additivity**: on `cantileverDomain 8 1.8`,
`potentialEnergyLoss` under Lebesgue volume measure splits into the sum of the three layer strain
energies minus external traction work. -/
theorem threeLayerPotentialEnergy_eq_sum
    {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    {lamField muField : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γσ : Set (EuclideanSpace ℝ (Fin 2))}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hint : ∀ i : Fin 3, IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      (threeLayerSubdomain i) volume) :
    potentialEnergyLoss volume ν lamField muField pBar (cantileverDomain 8 1.8) Γσ u =
      (∑ i : Fin 3, internalStrainEnergy volume lamField muField (threeLayerSubdomain i) u) -
        externalWork ν pBar Γσ u := by
  rw [← threeLayerSubdomain_partition_and_volume.1]
  refine multiMaterialPotentialEnergy_eq_sum (fun i ↦ ?_)
    threeLayerSubdomain_partition_and_volume.2.1 u hint
  exact (measurableSet_closed_band measurable_const measurable_const
    measurableSet_Icc).nullMeasurableSet

end InterfaceGeometries

/-! ### 3. Conservative Energy Neural Network (CENN) Comparison -/

section CENNComparison

/-- Interface displacement-jump penalty
$\sum_{j \in \iota} \|\mathbf{u}^+(\mathbf{x}_j) - \mathbf{u}^-(\mathbf{x}_j)\|^2$ across
finite interface sample points `pts`. -/
noncomputable def cennInterfacePenalty {d : ℕ} {ι : Type*} [Fintype ι]
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (uPlus uMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : ι, ‖uPlus (pts j) - uMinus (pts j)‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cennInterfacePenalty`. -/
theorem cennInterfacePenalty_def {d : ℕ} {ι : Type*} [Fintype ι]
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (uPlus uMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    cennInterfacePenalty pts uPlus uMinus =
      ∑ j : ι, ‖uPlus (pts j) - uMinus (pts j)‖ ^ 2 := rfl

/-- Nonnegativity of `cennInterfacePenalty`. -/
theorem cennInterfacePenalty_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (uPlus uMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ cennInterfacePenalty pts uPlus uMinus :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact vanishing of `cennInterfacePenalty` when `uPlus = uMinus` (single-network PIKAN). -/
@[simp, grind =]
theorem cennInterfacePenalty_self {d : ℕ} {ι : Type*} [Fintype ι]
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    cennInterfacePenalty pts u u = 0 := by
  simp [cennInterfacePenalty_def]

/-- `cennInterfacePenalty` vanishes if and only if `uPlus` and `uMinus` agree at every sampled
interface point. -/
theorem cennInterfacePenalty_eq_zero_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (uPlus uMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    cennInterfacePenalty pts uPlus uMinus = 0 ↔ ∀ j : ι, uPlus (pts j) = uMinus (pts j) := by
  rw [cennInterfacePenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Conservative Energy Neural Network (CENN) domain-decomposition loss functional
$\mathcal{L}_{\mathrm{CENN}} = \sum_{i=1}^n \Psi_{\mathrm{in}}^i - \Psi_{\mathrm{ex}} +
\beta \sum_j \|\mathbf{u}^+(\mathbf{x}_j) - \mathbf{u}^-(\mathbf{x}_j)\|^2$. -/
noncomputable def cennLoss {n d : ℕ} {ι : Type*} [Fintype ι]
    (subdomainEnergy : Fin n → ℝ) (extWork beta : ℝ)
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (uPlus uMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, subdomainEnergy i) - extWork + beta * cennInterfacePenalty pts uPlus uMinus

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cennLoss`. -/
theorem cennLoss_def {n d : ℕ} {ι : Type*} [Fintype ι]
    (subdomainEnergy : Fin n → ℝ) (extWork beta : ℝ)
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (uPlus uMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    cennLoss subdomainEnergy extWork beta pts uPlus uMinus =
      (∑ i : Fin n, subdomainEnergy i) - extWork +
        beta * cennInterfacePenalty pts uPlus uMinus := rfl

/-- **Single-network consistency**: when both sides of the interface come from a single network
(`uPlus = uMinus`), `cennLoss` reduces identically to `(∑ i, subdomainEnergy i) - extWork`
independently of the penalty parameter `beta`. -/
@[simp, grind =]
theorem cennLoss_singleNetwork_eq {n d : ℕ} {ι : Type*} [Fintype ι]
    (subdomainEnergy : Fin n → ℝ) (extWork beta : ℝ)
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    cennLoss subdomainEnergy extWork beta pts u u =
      (∑ i : Fin n, subdomainEnergy i) - extWork := by
  simp [cennLoss_def]

/-- **Strict penalty inflation under subdomain jump**: for `0 < beta`, `cennLoss` strictly exceeds
the physical potential energy `(∑ i, subdomainEnergy i) - extWork` if and only if there exists a
sampled interface point with `uPlus (pts j) ≠ uMinus (pts j)`. -/
theorem lt_cennLoss_iff_exists_jump {n d : ℕ} {ι : Type*} [Fintype ι]
    (subdomainEnergy : Fin n → ℝ) (extWork : ℝ) {beta : ℝ} (hbeta : 0 < beta)
    (pts : ι → EuclideanSpace ℝ (Fin d))
    (uPlus uMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin n, subdomainEnergy i) - extWork <
        cennLoss subdomainEnergy extWork beta pts uPlus uMinus ↔
      ∃ j : ι, uPlus (pts j) ≠ uMinus (pts j) := by
  rw [cennLoss_def, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hbeta]
  have hnn := cennInterfacePenalty_nonneg pts uPlus uMinus
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, Ne, cennInterfacePenalty_eq_zero_iff]
  push Not
  rfl

/-- Real-ratio CENN penalty formula $\beta(\lambda, r) = -\lambda \ln(\tanh r)$. -/
noncomputable def cennPenaltyBetaReal (lam r : ℝ) : ℝ :=
  -lam * Real.log (Real.tanh r)

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cennPenaltyBetaReal`. -/
theorem cennPenaltyBetaReal_def (lam r : ℝ) :
    cennPenaltyBetaReal lam r = -lam * Real.log (Real.tanh r) := rfl

/-- CENN interface penalty hyperparameter
$\beta = -\lambda \ln(\tanh(N_{\mathrm{inter}} / N_{\mathrm{dom}}))$ (benchmark $\lambda = 1000$).
-/
noncomputable def cennPenaltyBeta (lam : ℝ) (nInter nDom : ℕ) : ℝ :=
  cennPenaltyBetaReal lam ((nInter : ℝ) / (nDom : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2508_16999.cennPenaltyBeta`. -/
theorem cennPenaltyBeta_def (lam : ℝ) (nInter nDom : ℕ) :
    cennPenaltyBeta lam nInter nDom =
      -lam * Real.log (Real.tanh ((nInter : ℝ) / (nDom : ℝ))) := rfl

private lemma tanh_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh r := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos r)

private lemma strictMono_real_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hd : HasDerivAt Real.tanh ((Real.cosh x ^ 2 - Real.sinh x ^ 2) / Real.cosh x ^ 2) x := by
    have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    have hq := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    exact hq.congr_deriv (by ring)
  rw [hd.deriv, Real.cosh_sq_sub_sinh_sq]
  exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos x))

private lemma tendsto_real_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun x : ℝ ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
    ext x
    rw [Real.tanh_eq]
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hneg : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hneg]
    field_simp [hexp]
  rw [heq]
  have hzero : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have hnum : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-(2 * x))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-(2 * x))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hzero
  have hdiv := hnum.div hden (by norm_num)
  norm_num at hdiv
  exact hdiv

/-- **Strict positivity of `cennPenaltyBetaReal`** when `0 < lam` and `0 < r`. -/
theorem cennPenaltyBetaReal_pos {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    0 < cennPenaltyBetaReal lam r := by
  rw [cennPenaltyBetaReal_def]
  have hlog : Real.log (Real.tanh r) < 0 :=
    Real.log_neg (tanh_pos_of_pos hr) (Real.tanh_lt_one r)
  nlinarith

/-- **Strict positivity of `cennPenaltyBeta`** when `0 < lam`, `0 < nInter`, and `0 < nDom`. -/
theorem cennPenaltyBeta_pos {lam : ℝ} {nInter nDom : ℕ}
    (hlam : 0 < lam) (hInter : 0 < nInter) (hDom : 0 < nDom) :
    0 < cennPenaltyBeta lam nInter nDom :=
  cennPenaltyBetaReal_pos hlam
    (div_pos (Nat.cast_pos.mpr hInter) (Nat.cast_pos.mpr hDom))

/-- **Strict antitonicity of `cennPenaltyBetaReal`** in the sample ratio `r > 0` for `0 < lam`. -/
theorem strictAntiOn_cennPenaltyBetaReal {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (cennPenaltyBetaReal lam) (Ioi 0) := by
  intro r₁ hr₁ r₂ _ hr₁₂
  rw [cennPenaltyBetaReal_def, cennPenaltyBetaReal_def]
  have htanh : Real.tanh r₁ < Real.tanh r₂ := strictMono_real_tanh hr₁₂
  have hlog : Real.log (Real.tanh r₁) < Real.log (Real.tanh r₂) :=
    Real.log_lt_log (tanh_pos_of_pos hr₁) htanh
  nlinarith

/-- **Small-ratio blowup (`r → 0⁺`)**: as the interface-to-domain sample ratio tends to `0⁺`,
`cennPenaltyBetaReal lam r → +∞` for `0 < lam`. -/
theorem tendsto_cennPenaltyBetaReal_nhdsGT_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (cennPenaltyBetaReal lam) (𝓝[>] 0) atTop := by
  have hcont_tanh : Continuous Real.tanh := by
    have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have htanh_gt : Tendsto Real.tanh (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 : ContinuousAt Real.tanh 0 := hcont_tanh.continuousAt
      simpa [Real.tanh_zero] using hc0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact tanh_pos_of_pos hr
  have hlog : Tendsto (fun r ↦ Real.log (Real.tanh r)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp htanh_gt
  have hneg : Tendsto (fun r ↦ -Real.log (Real.tanh r)) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp hlog
  have hmul : Tendsto (fun r ↦ lam * (-Real.log (Real.tanh r))) (𝓝[>] 0) atTop :=
    hneg.const_mul_atTop hlam
  refine hmul.congr fun r ↦ ?_
  rw [cennPenaltyBetaReal_def]; ring

/-- **Large-ratio decay (`r → +∞`)**: as `r → +∞`, `cennPenaltyBetaReal lam r → 0`. -/
theorem tendsto_cennPenaltyBetaReal_atTop (lam : ℝ) :
    Tendsto (cennPenaltyBetaReal lam) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r ↦ Real.log (Real.tanh r)) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_real_tanh_atTop
  rw [Real.log_one] at hlog
  have hm := hlog.const_mul (-lam)
  rw [mul_zero] at hm
  exact hm.congr fun r ↦ by rw [cennPenaltyBetaReal_def]

/-- CENN subdomain multilayer perceptron architecture `[2, 20, 20, 20, 20, 20, 2]` (`5` hidden
layers of `20` neurons per layer). -/
def cennCantileverSubdomainMLP : NeuralNetwork.ANN :=
  ⟨2, 2,
    ANNChain.cons (⟨0, 0⟩ : AffineLayer 2 20)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 20 20)
        (ANNChain.cons (⟨0, 0⟩ : AffineLayer 20 20)
          (ANNChain.cons (⟨0, 0⟩ : AffineLayer 20 20)
            (ANNChain.cons (⟨0, 0⟩ : AffineLayer 20 20)
              (ANNChain.single (⟨0, 0⟩ : AffineLayer 20 2))))))⟩

/-- Architecture dimensions `[2, 20, 20, 20, 20, 20, 2]` and hidden-layer count `5` of
`cennCantileverSubdomainMLP`. -/
theorem dims_cennCantileverSubdomainMLP :
    cennCantileverSubdomainMLP.dims = [2, 20, 20, 20, 20, 20, 2] ∧
      cennCantileverSubdomainMLP.hiddenLength = 5 ∧
      cennCantileverSubdomainMLP.HasPosDims := by
  refine ⟨rfl, rfl, ?_⟩
  rw [ANN.hasPosDims_def]
  decide

/-- Single-subdomain parameter count of `cennCantileverSubdomainMLP` equals `1782`. -/
theorem paramCount_cennCantileverSubdomainMLP :
    cennCantileverSubdomainMLP.paramCount = 1782 := rfl

/-- **PIKAN vs CENN parameter comparison**: two subdomain MLPs in CENN require
`2 * 1782 = 3564` trainable parameters, whereas the single-network PIKAN architecture
`[2, 5, 5, 5, 2]` (`G = 10, k = 3`) uses `1050 < 3564` (`< 30%` as many parameters). -/
theorem pikan_vs_cenn_cantilever_params :
    2 * cennCantileverSubdomainMLP.paramCount = 3564 ∧
      NeuralNetwork.kanChainParams 2 2 [5, 5, 5] 10 3 = 1050 ∧
      NeuralNetwork.kanChainParams 2 2 [5, 5, 5] 10 3 <
        2 * cennCantileverSubdomainMLP.paramCount ∧
      10 * NeuralNetwork.kanChainParams 2 2 [5, 5, 5] 10 3 <
        3 * (2 * cennCantileverSubdomainMLP.paramCount) := by
  refine ⟨rfl, NeuralNetwork.kanChainParams_two_five_ten_three, ?_, ?_⟩ <;> decide

end CENNComparison

end Papers.arxiv_2508_16999

