module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.IntervalMesh1D
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2512_19925.Defs
public import Papers.arxiv_2512_19925.TransportLOSM

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AZURV1 Benchmark Parameters, Spatial Mesh, Wavefront Position, and Supercritical Growth

Formalization of the AZURV1 one-dimensional multiplying slab transport benchmark problem,
201-cell uniform spatial mesh on `[-20.5, 20.5]`, HWW simulation parameters, Monte Carlo wavefront
position, supercritical multiplication factor `k_\infty = 23/20 > 1`, HLOSM time-step diagonal
stability margins, and supercritical exponential total-flux growth from Sections 5.1–5.5 of Shaw
and Anistratov (`arXiv:2512.19925v2`).

## Main declarations

* **AZURV1 material, mesh, and HWW parameters**: `azurv1SigmaS`, `azurv1SigmaF`, `azurv1SigmaT`,
  `azurv1NuF`, `azurv1Speed`, `azurv1NumCells`, `azurv1DomainWidth`, `azurv1Dx`, `azurv1Dt`,
  `azurv1NumSteps`, `azurv1Histories`, `azurv1Rho`, `azurv1EpsMin`, `azurv1Updates`,
  `azurv1UpdateFrac`, `azurv1MAHalfWidth`, `azurv1FourierCutoff`, `azurv1Mesh`,
  `azurv1Mesh_cellWidth`, `azurv1Mesh_endpoints`, `azurv1Mesh_center_cellMid`.
* **Wavefront position (Section 5.5, Figure `fig:wave_position`)**: `cellOuterEdge`,
  `cellOuterEdge_def`, `cellOuterEdge_nonneg`, `cellOuterEdge_le_domain`, `wavefrontPos`,
  `wavefrontPos_def`, `wavefrontPos_nonneg`, `wavefrontPos_eq_zero_of_nonpos`,
  `cellOuterEdge_le_wavefrontPos`, `wavefrontPos_le_domain`, `wavefrontPos_azurv1Mesh_le`,
  `wavefrontPos_mono_support`, `wavefrontPos_single_cell`, `wavefrontPos_azurv1Mesh_center_cell`.
* **Transport problem, supercriticality, and diagonal margins**: `azurv1Problem`,
  `azurv1_isAdmissible`, `kInf`, `azurv1_kInf_eq`, `azurv1_kInf_gt_one`,
  `azurv1_net_absorption_eq`, `azurv1_net_absorption_neg`, `azurv1_hlosm_diag_eq`,
  `azurv1_hlosm_diag_ge`, `azurv1_hlosm_diag_pos`, `azurv1_hlosm_diag_cn_be`.
* **Exponential flux growth and exact supercritical mode**: `azurv1_total_flux_exp_growth`,
  `azurv1InfProblem`, `azurv1InfProblem_isAdmissible`, `azurv1InfProblem_total_flux_exp_growth`,
  `azurv1InfPsi`, `azurv1InfPsiT`, `azurv1InfPsiX`, `azurv1InfPsi_scalarFlux`,
  `azurv1InfPsi_current`, `azurv1Inf_isClassicalTransportSol`, `azurv1_exp_growth_witness`.

## Source correspondence

* Section 5.1 (lines 472–498): AZURV1 cross sections (`\Sigma_s = 1/3`, `\Sigma_f = 1/3`,
  `\Sigma_t = 1`, `\nu_f = 2.3`), particle speed (`v = 1`), 201-cell uniform spatial mesh on
  `[-20.5, 20.5]` centered at `x = 0`, time step `\Delta t = 1` over `0 \le t \le 20`, and
  supercritical multiplying medium dynamics.
* Section 5.2 (lines 502–534): Crank–Nicolson (`\theta = 1/2`) and Backward Euler (`\theta = 1`)
  time integration comparison for HLOSM closures computed with `H^n = 10^4` particle histories.
* Section 5.3 (lines 537–738): HWW parameter study (`u_{ww}^n`, `f_p = p / (u_{ww}^n + 1)`,
  `\rho = 1.25`, `\varepsilon_{\min} = 10^{-3}`, `H^n = 10^4`).
* Section 5.4 (lines 741–873): filtered HLOSM closures (`u_{ww}^n = 3`, `f_p = p / (u_{ww}^n + 1)`,
  `\rho = 1.25`, `\varepsilon_{\min} = 10^{-3}`, `H^n = 10^4`, MA half-width `k = 3`, Fourier
  cutoff `\varkappa = 30`).
* Section 5.5 (lines 877–992): Monte Carlo HWW comparison (`H_p^n = 10^4`, `k = 3`,
  `\varkappa = 30`, `\rho = 1.25`, `\varepsilon_{\min} = 10^{-3}`, `u_{ww}^n = 3`) and wavefront
  position (`line 952`, Figure `fig:wave_position`, lines 986–992).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_19925

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-! ### AZURV1 Benchmark Parameters and Uniform Spatial Mesh -/

section AZURV1ParametersAndMesh

/-- Scattering cross section `\Sigma_s = 1/3\ \mathrm{cm}^{-1}` for the AZURV1 benchmark. -/
def azurv1SigmaS : ℝ := 1 / 3
/-- Fission cross section `\Sigma_f = 1/3\ \mathrm{cm}^{-1}` for the AZURV1 benchmark. -/
def azurv1SigmaF : ℝ := 1 / 3
/-- Total cross section `\Sigma_t = 1\ \mathrm{cm}^{-1}` for the AZURV1 benchmark. -/
def azurv1SigmaT : ℝ := 1
/-- Mean neutrons per fission `\nu_f = 2.3 = 23/10` for the AZURV1 benchmark. -/
def azurv1NuF : ℝ := 23 / 10
/-- Particle speed `v = 1\ \mathrm{cm}/\mathrm{s}` for the AZURV1 benchmark. -/
def azurv1Speed : ℝ := 1
/-- Number of uniform spatial cells `I = 201` in the AZURV1 mesh. -/
abbrev azurv1NumCells : ℕ := 201
/-- Spatial slab width `41\ \mathrm{cm}` covering `[-20.5, 20.5]` in the AZURV1 benchmark. -/
def azurv1DomainWidth : ℝ := 41
/-- Uniform spatial cell width `\Delta x = 41 / 201\ \mathrm{cm}` for the AZURV1 mesh. -/
def azurv1Dx : ℝ := azurv1DomainWidth / (azurv1NumCells : ℝ)
/-- Time step size `\Delta t = 1\ \mathrm{s}` for the AZURV1 benchmark. -/
def azurv1Dt : ℝ := 1
/-- Number of time steps (`20` steps over `0 \le t \le 20\ \mathrm{s}`) for AZURV1. -/
def azurv1NumSteps : ℕ := 20
/-- Number of Monte Carlo particle histories per time step `H^n = 10^4`. -/
def azurv1Histories : ℕ := 10000
/-- Default HWW weight window width parameter `\rho = 1.25 = 5/4`. -/
def azurv1Rho : ℝ := 5 / 4
/-- Default HWW minimum weight window center `\varepsilon_{\min} = 10^{-3}`. -/
def azurv1EpsMin : ℝ := 1 / 1000
/-- Default number of weight window updates per time step `u_{ww}^n = 3`. -/
def azurv1Updates : ℕ := 3
/-- History fraction `f_p = p / (u_{ww}^n + 1)` for the `p`-th weight window update
(`azurv1UpdateFrac (p.1 + 1)` matches `uniformUpdateFrac azurv1Updates p` for `p : Fin 3`).
-/
def azurv1UpdateFrac (p : ℕ) : ℝ := (p : ℝ) / ((azurv1Updates : ℝ) + 1)
/-- Default moving-average filter half-width `k = 3`. -/
def azurv1MAHalfWidth : ℕ := 3
/-- Default Fourier low-pass cutoff `\varkappa = 30`. -/
def azurv1FourierCutoff : ℕ := 30

theorem azurv1SigmaS_def : azurv1SigmaS = 1 / 3 := by rfl
theorem azurv1SigmaF_def : azurv1SigmaF = 1 / 3 := by rfl
theorem azurv1SigmaT_def : azurv1SigmaT = 1 := by rfl
theorem azurv1NuF_def : azurv1NuF = 23 / 10 := by rfl
theorem azurv1Speed_def : azurv1Speed = 1 := by rfl
theorem azurv1DomainWidth_def : azurv1DomainWidth = 41 := by rfl
theorem azurv1Dx_def : azurv1Dx = azurv1DomainWidth / (azurv1NumCells : ℝ) := by rfl
theorem azurv1Dt_def : azurv1Dt = 1 := by rfl
theorem azurv1NumSteps_def : azurv1NumSteps = 20 := by rfl
theorem azurv1Histories_def : azurv1Histories = 10000 := by rfl
theorem azurv1Rho_def : azurv1Rho = 5 / 4 := by rfl
theorem azurv1EpsMin_def : azurv1EpsMin = 1 / 1000 := by rfl
theorem azurv1Updates_def : azurv1Updates = 3 := by rfl
theorem azurv1UpdateFrac_def (p : ℕ) :
    azurv1UpdateFrac p = (p : ℝ) / ((azurv1Updates : ℝ) + 1) := by rfl
theorem azurv1MAHalfWidth_def : azurv1MAHalfWidth = 3 := by rfl
theorem azurv1FourierCutoff_def : azurv1FourierCutoff = 30 := by rfl

theorem azurv1Dx_pos : 0 < azurv1Dx := by
  unfold azurv1Dx azurv1DomainWidth azurv1NumCells; norm_num
theorem azurv1NumCells_mul_dx : (azurv1NumCells : ℝ) * azurv1Dx = azurv1DomainWidth := by
  unfold azurv1Dx azurv1DomainWidth azurv1NumCells; norm_num
theorem azurv1Dt_mul_numSteps : (azurv1NumSteps : ℝ) * azurv1Dt = 20 := by
  unfold azurv1NumSteps azurv1Dt; norm_num
theorem azurv1Rho_gt_one : 1 < azurv1Rho := by unfold azurv1Rho; norm_num
theorem azurv1EpsMin_pos : 0 < azurv1EpsMin := by unfold azurv1EpsMin; norm_num
theorem azurv1EpsMin_lt_one : azurv1EpsMin < 1 := by unfold azurv1EpsMin; norm_num

theorem azurv1UpdateFrac_values :
    azurv1UpdateFrac 1 = 1 / 4 ∧
      azurv1UpdateFrac 2 = 1 / 2 ∧
      azurv1UpdateFrac 3 = 3 / 4 := by
  unfold azurv1UpdateFrac azurv1Updates; norm_num

/-- Formula for `azurv1UpdateFrac (p.1 + 1)` indexed by `p : Fin azurv1Updates`, matching the
uniform update schedule `(p + 1) / (u_{ww}^n + 1)`. -/
theorem azurv1UpdateFrac_succ_val (p : Fin azurv1Updates) :
    azurv1UpdateFrac (p.1 + 1) = ((p.1 : ℝ) + 1) / ((azurv1Updates : ℝ) + 1) := by
  simp [azurv1UpdateFrac]

/-- Every indexed AZURV1 weight-window update fraction lies strictly inside `(0, 1)`. -/
theorem azurv1UpdateFrac_succ_mem_Ioo (p : Fin azurv1Updates) :
    azurv1UpdateFrac (p.1 + 1) ∈ Set.Ioo 0 1 := by
  rw [azurv1UpdateFrac_succ_val, Set.mem_Ioo]
  have hpos : (0 : ℝ) < (azurv1Updates : ℝ) + 1 := by unfold azurv1Updates; norm_num
  have hlt : (p.1 : ℝ) + 1 < (azurv1Updates : ℝ) + 1 := by
    exact_mod_cast Nat.succ_lt_succ p.isLt
  exact ⟨div_pos (by positivity) hpos, (div_lt_one hpos).mpr hlt⟩

/-- Uniform 201-cell spatial mesh covering `[-20.5, 20.5]` (`[-41/2, 41/2]`) for the AZURV1
benchmark. -/
def azurv1Mesh : NumericalAnalysis.FiniteVolume.IntervalMesh1D azurv1NumCells :=
  NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform (-41 / 2) (41 / 2) (by norm_num)
    azurv1NumCells

theorem azurv1Mesh_def :
    azurv1Mesh = NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform (-41 / 2) (41 / 2)
      (by norm_num) azurv1NumCells := by rfl

/-- Every primal cell of `azurv1Mesh` has width equal to `azurv1Dx = 41 / 201`. -/
theorem azurv1Mesh_cellWidth (k : Fin azurv1NumCells) :
    azurv1Mesh.cellWidth k = azurv1Dx := by
  rw [azurv1Mesh_def, NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform_cellWidth]
  unfold azurv1Dx azurv1DomainWidth azurv1NumCells
  norm_num

/-- The left and right endpoints of `azurv1Mesh` are `-41 / 2` (`-20.5`) and `41 / 2` (`20.5`).
-/
theorem azurv1Mesh_endpoints :
    azurv1Mesh.x 0 = -41 / 2 ∧ azurv1Mesh.x (Fin.last 201) = 41 / 2 := by
  rw [azurv1Mesh_def, NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform_x,
    NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform_x]
  have h0 : ((0 : Fin (azurv1NumCells + 1)).1 : ℝ) = 0 := by simp
  have hlast : ((Fin.last 201 : Fin (azurv1NumCells + 1)).1 : ℝ) = 201 := by simp
  rw [h0, hlast]
  unfold azurv1NumCells
  constructor <;> norm_num

/-- The midpoint of the central cell (`k = 100`, 0-indexed out of `201` cells) lies at the
domain center `x = 0`. -/
theorem azurv1Mesh_center_cellMid :
    azurv1Mesh.cellMid ⟨100, by decide⟩ = 0 := by
  rw [azurv1Mesh_def, NumericalAnalysis.FiniteVolume.IntervalMesh1D.cellMid_def,
    NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform_x,
    NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform_x]
  have hcs : ((⟨100, by decide⟩ : Fin azurv1NumCells).castSucc.1 : ℝ) = 100 := by simp
  have hsc : ((⟨100, by decide⟩ : Fin azurv1NumCells).succ.1 : ℝ) = 101 := by simp
  rw [hcs, hsc]
  unfold azurv1NumCells
  norm_num

end AZURV1ParametersAndMesh

/-! ### Wavefront Position -/

section WavefrontPosition

/-- Outer edge distance `max |x_k| |x_{k+1}|` of primal cell `k` from the origin `x = 0`. -/
def cellOuterEdge {I : ℕ} [NeZero I] (m : SpatialMesh I) (k : Fin I) : ℝ :=
  max |m.x k.castSucc| |m.x k.succ|

/-- Definitional unfolding of `cellOuterEdge`. -/
theorem cellOuterEdge_def {I : ℕ} [NeZero I] (m : SpatialMesh I) (k : Fin I) :
    cellOuterEdge m k = max |m.x k.castSucc| |m.x k.succ| := by
  unfold cellOuterEdge; rfl

/-- The outer edge distance of every primal cell is nonnegative. -/
theorem cellOuterEdge_nonneg {I : ℕ} [NeZero I] (m : SpatialMesh I) (k : Fin I) :
    0 ≤ cellOuterEdge m k := by
  rw [cellOuterEdge_def]
  exact le_max_of_le_left (abs_nonneg _)

private lemma abs_meshNode_le_domain {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (i : Fin (I + 1)) : |m.x i| ≤ max |m.x 0| |m.x (Fin.last I)| := by
  have h0 : m.x 0 ≤ m.x i := m.strictMono_x.monotone (Fin.zero_le i)
  have hI : m.x i ≤ m.x (Fin.last I) := m.strictMono_x.monotone (Fin.le_last i)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (m.x 0), le_max_left |m.x 0| |m.x (Fin.last I)|]
  · linarith [le_abs_self (m.x (Fin.last I)), le_max_right |m.x 0| |m.x (Fin.last I)|]

/-- Every cell's outer edge distance is bounded by the maximum absolute domain endpoint. -/
theorem cellOuterEdge_le_domain {I : ℕ} [NeZero I] (m : SpatialMesh I) (k : Fin I) :
    cellOuterEdge m k ≤ max |m.x 0| |m.x (Fin.last I)| := by
  rw [cellOuterEdge_def]
  exact max_le (abs_meshNode_le_domain m k.castSucc) (abs_meshNode_le_domain m k.succ)

/-- Wavefront position for a cellwise scalar flux profile `φ`: the outer edge of the furthest
cell containing particles (`0 < φ k`), or `0` if no cell has positive flux. -/
def wavefrontPos {I : ℕ} [NeZero I] (m : SpatialMesh I) (φ : Fin I → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun k : Fin I ↦ 0 < φ k).Nonempty then
    (Finset.univ.filter fun k : Fin I ↦ 0 < φ k).sup' h (cellOuterEdge m)
  else 0

/-- Definitional unfolding of `wavefrontPos`. -/
theorem wavefrontPos_def {I : ℕ} [NeZero I] (m : SpatialMesh I) (φ : Fin I → ℝ) :
    wavefrontPos m φ = by
      classical
      exact if h : (Finset.univ.filter fun k : Fin I ↦ 0 < φ k).Nonempty then
        (Finset.univ.filter fun k : Fin I ↦ 0 < φ k).sup' h (cellOuterEdge m)
      else 0 := by
  unfold wavefrontPos; rfl

/-- The wavefront position is always nonnegative. -/
theorem wavefrontPos_nonneg {I : ℕ} [NeZero I] (m : SpatialMesh I) (φ : Fin I → ℝ) :
    0 ≤ wavefrontPos m φ := by
  rw [wavefrontPos_def]
  classical
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact (cellOuterEdge_nonneg m k).trans (Finset.le_sup' (cellOuterEdge m) hk)
  · exact le_rfl

/-- If no cell has strictly positive flux, the wavefront position is `0`. -/
theorem wavefrontPos_eq_zero_of_nonpos {I : ℕ} [NeZero I] (m : SpatialMesh I)
    {φ : Fin I → ℝ} (hφ : ∀ k, φ k ≤ 0) : wavefrontPos m φ = 0 := by
  rw [wavefrontPos_def]
  classical
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    linarith [hφ k]
  · rfl

/-- Every cell with strictly positive flux has outer edge at most the wavefront position. -/
theorem cellOuterEdge_le_wavefrontPos {I : ℕ} [NeZero I] (m : SpatialMesh I)
    {φ : Fin I → ℝ} {k : Fin I} (hk : 0 < φ k) : cellOuterEdge m k ≤ wavefrontPos m φ := by
  rw [wavefrontPos_def]
  classical
  have hk_mem : k ∈ Finset.univ.filter fun j : Fin I ↦ 0 < φ j := by simp [hk]
  split_ifs with hne
  · exact Finset.le_sup' (cellOuterEdge m) hk_mem
  · exact False.elim (hne ⟨k, hk_mem⟩)

/-- The wavefront position cannot exceed the maximum absolute domain endpoint. -/
theorem wavefrontPos_le_domain {I : ℕ} [NeZero I] (m : SpatialMesh I) (φ : Fin I → ℝ) :
    wavefrontPos m φ ≤ max |m.x 0| |m.x (Fin.last I)| := by
  rw [wavefrontPos_def]
  classical
  split_ifs with h
  · exact Finset.sup'_le h _ fun k _ ↦ cellOuterEdge_le_domain m k
  · exact le_max_of_le_left (abs_nonneg _)

/-- On the AZURV1 mesh `[-20.5, 20.5]`, the wavefront position is always at most `41 / 2`. -/
theorem wavefrontPos_azurv1Mesh_le (φ : Fin azurv1NumCells → ℝ) :
    wavefrontPos azurv1Mesh φ ≤ 41 / 2 := by
  refine (wavefrontPos_le_domain azurv1Mesh φ).trans ?_
  have hend := azurv1Mesh_endpoints
  rw [hend.1, hend.2]
  norm_num

/-- Monotonicity of wavefront position under inclusion of positive-flux cell supports. -/
theorem wavefrontPos_mono_support {I : ℕ} [NeZero I] (m : SpatialMesh I)
    {φ₁ φ₂ : Fin I → ℝ} (hsub : ∀ k, 0 < φ₁ k → 0 < φ₂ k) :
    wavefrontPos m φ₁ ≤ wavefrontPos m φ₂ := by
  conv_lhs => rw [wavefrontPos_def]
  classical
  split_ifs with h₁
  · refine Finset.sup'_le h₁ _ fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact cellOuterEdge_le_wavefrontPos m (hsub k hk)
  · exact wavefrontPos_nonneg m φ₂

/-- If `k₀` is the unique cell with strictly positive flux, then the wavefront position equals
`cellOuterEdge m k₀`. -/
theorem wavefrontPos_single_cell {I : ℕ} [NeZero I] (m : SpatialMesh I)
    {φ : Fin I → ℝ} {k₀ : Fin I} (hk₀ : 0 < φ k₀) (hzero : ∀ k, k ≠ k₀ → φ k ≤ 0) :
    wavefrontPos m φ = cellOuterEdge m k₀ := by
  refine le_antisymm ?_ (cellOuterEdge_le_wavefrontPos m hk₀)
  rw [wavefrontPos_def]
  classical
  split_ifs with h
  · refine Finset.sup'_le h _ fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkeq : k = k₀ := by
      by_contra hne
      linarith [hzero k hne]
    rw [hkeq]
  · exact cellOuterEdge_nonneg m k₀

/-- When only the central source cell `k = 100` of `azurv1Mesh` has strictly positive flux, the
wavefront position equals `azurv1Dx / 2`. -/
theorem wavefrontPos_azurv1Mesh_center_cell {φ : Fin azurv1NumCells → ℝ}
    (hpos : 0 < φ ⟨100, by decide⟩)
    (hzero : ∀ k : Fin azurv1NumCells, k ≠ ⟨100, by decide⟩ → φ k ≤ 0) :
    wavefrontPos azurv1Mesh φ = azurv1Dx / 2 := by
  rw [wavefrontPos_single_cell azurv1Mesh hpos hzero, cellOuterEdge_def, azurv1Mesh_def,
    NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform_x,
    NumericalAnalysis.FiniteVolume.IntervalMesh1D.uniform_x]
  have hcs : ((⟨100, by decide⟩ : Fin azurv1NumCells).castSucc.1 : ℝ) = 100 := by simp
  have hsc : ((⟨100, by decide⟩ : Fin azurv1NumCells).succ.1 : ℝ) = 101 := by simp
  rw [hcs, hsc]
  unfold azurv1Dx azurv1DomainWidth azurv1NumCells
  norm_num

end WavefrontPosition

/-! ### Supercriticality, HLOSM Diagonal Margins, and Exponential Flux Growth -/

section AZURV1Supercriticality

/-- Homogeneous AZURV1-medium transport problem shifted from `[-20.5, 20.5]` to `[0, 41]`,
with zero incoming boundary fluxes and zero background source/initial data (modeling the bulk
material parameters; the distributional point-impulse source `\delta(x)\delta(t)` is outside
classical `TransportProblem`). -/
def azurv1Problem : TransportProblem where
  v := azurv1Speed
  X := azurv1DomainWidth
  sigmaT := fun _ _ ↦ azurv1SigmaT
  sigmaS := fun _ _ ↦ azurv1SigmaS
  sigmaF := fun _ _ ↦ azurv1SigmaF
  nuF := fun _ _ ↦ azurv1NuF
  q := fun _ _ ↦ 0
  psiL := fun _ _ ↦ 0
  psiR := fun _ _ ↦ 0
  psiIni := fun _ _ ↦ 0

@[simp, grind =] theorem azurv1Problem_v : azurv1Problem.v = 1 := by rfl
@[simp, grind =] theorem azurv1Problem_X : azurv1Problem.X = 41 := by rfl
@[simp, grind =] theorem azurv1Problem_sigmaT (x t : ℝ) : azurv1Problem.sigmaT x t = 1 := by rfl
@[simp, grind =]
theorem azurv1Problem_sigmaS (x t : ℝ) : azurv1Problem.sigmaS x t = 1 / 3 := by rfl
@[simp, grind =]
theorem azurv1Problem_sigmaF (x t : ℝ) : azurv1Problem.sigmaF x t = 1 / 3 := by rfl
@[simp, grind =]
theorem azurv1Problem_nuF (x t : ℝ) : azurv1Problem.nuF x t = 23 / 10 := by rfl
@[simp, grind =] theorem azurv1Problem_q (x t : ℝ) : azurv1Problem.q x t = 0 := by rfl
@[simp, grind =] theorem azurv1Problem_psiL (μ t : ℝ) : azurv1Problem.psiL μ t = 0 := by rfl
@[simp, grind =] theorem azurv1Problem_psiR (μ t : ℝ) : azurv1Problem.psiR μ t = 0 := by rfl
@[simp, grind =] theorem azurv1Problem_psiIni (x μ : ℝ) : azurv1Problem.psiIni x μ = 0 := by rfl

/-- The AZURV1 benchmark transport problem satisfies all physical admissibility conditions. -/
theorem azurv1_isAdmissible : IsAdmissible azurv1Problem where
  v_pos := by norm_num [azurv1Problem, azurv1Speed]
  X_pos := by norm_num [azurv1Problem, azurv1DomainWidth]
  sigmaT_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1Problem, azurv1SigmaT]
  sigmaS_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1Problem, azurv1SigmaS]
  sigmaF_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1Problem, azurv1SigmaF]
  nuF_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1Problem, azurv1NuF]
  q_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1Problem]

/-- Infinite-medium multiplication factor `k_\infty = (\nu_f \Sigma_f) / (\Sigma_t - \Sigma_s)`
for a homogeneous multiplying medium. -/
def kInf (sigmaT sigmaS sigmaF nuF : ℝ) : ℝ := (nuF * sigmaF) / (sigmaT - sigmaS)

theorem kInf_def (sigmaT sigmaS sigmaF nuF : ℝ) :
    kInf sigmaT sigmaS sigmaF nuF = (nuF * sigmaF) / (sigmaT - sigmaS) := by rfl

/-- Exact infinite-medium multiplication factor `k_\infty = 23/20 = 1.15` for AZURV1. -/
theorem azurv1_kInf_eq : kInf azurv1SigmaT azurv1SigmaS azurv1SigmaF azurv1NuF = 23 / 20 := by
  rw [kInf_def, azurv1SigmaT, azurv1SigmaS, azurv1SigmaF, azurv1NuF]; norm_num

/-- AZURV1 is supercritical: `k_\infty = 23/20 > 1`. -/
theorem azurv1_kInf_gt_one : 1 < kInf azurv1SigmaT azurv1SigmaS azurv1SigmaF azurv1NuF := by
  rw [azurv1_kInf_eq]; norm_num

/-- Net absorption/removal cross section `\Sigma_t - \Sigma_s - \nu_f \Sigma_f = -1/10`
for the AZURV1 medium. -/
theorem azurv1_net_absorption_eq :
    azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF = -(1 / 10) := by
  rw [azurv1SigmaT, azurv1SigmaS, azurv1SigmaF, azurv1NuF]; norm_num

/-- AZURV1 has strictly negative net absorption (`-1/10 < 0`), indicating net fission
production. -/
theorem azurv1_net_absorption_neg :
    azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF < 0 := by
  rw [azurv1_net_absorption_eq]; norm_num

/-- Closed-form HLOSM time-step diagonal coefficient
`1 / (v \Delta t) + \theta (\Sigma_t - \Sigma_s - \nu_f \Sigma_f) = 1 - \theta / 10` on AZURV1. -/
theorem azurv1_hlosm_diag_eq (θ : ℝ) :
    1 / (azurv1Speed * azurv1Dt) +
        θ * (azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF) = 1 - θ / 10 := by
  rw [azurv1Speed, azurv1Dt, azurv1_net_absorption_eq]; ring

/-- Lower bound `9/10` on the AZURV1 HLOSM time-step diagonal coefficient for all
`\theta \in [0, 1]`. -/
theorem azurv1_hlosm_diag_ge {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (9 / 10 : ℝ) ≤ 1 / (azurv1Speed * azurv1Dt) +
      θ * (azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF) := by
  rw [azurv1_hlosm_diag_eq]; linarith [hθ.2]

/-- Strict positivity of the AZURV1 HLOSM time-step diagonal stability margin for all
`\theta \in [0, 1]`. -/
theorem azurv1_hlosm_diag_pos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    0 < 1 / (azurv1Speed * azurv1Dt) +
      θ * (azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF) :=
  lt_of_lt_of_le (by norm_num) (azurv1_hlosm_diag_ge hθ)

/-- Crank–Nicolson (`\theta = 1/2`) and Backward Euler (`\theta = 1`) HLOSM diagonal margins on
AZURV1 equal `19/20` and `9/10`, respectively. -/
theorem azurv1_hlosm_diag_cn_be :
    (1 / (azurv1Speed * azurv1Dt) +
        (1 / 2 : ℝ) * (azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF) = 19 / 20) ∧
      (1 / (azurv1Speed * azurv1Dt) +
        (1 : ℝ) * (azurv1SigmaT - azurv1SigmaS - azurv1NuF * azurv1SigmaF) = 9 / 10) := by
  rw [azurv1_hlosm_diag_eq, azurv1_hlosm_diag_eq]; norm_num

private lemma total_flux_damped_deriv {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    (hX : 0 ≤ P.X) (hv : P.v = azurv1Speed)
    (hσT : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.sigmaT x s = azurv1SigmaT)
    (hσS : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.sigmaS x s = azurv1SigmaS)
    (hσF : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.sigmaF x s = azurv1SigmaF)
    (hνF : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.nuF x s = azurv1NuF)
    (hq : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.q x s = 0)
    (hφt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ μ in (-1 : ℝ)..1, ψ_t p.1 μ p.2)
      (Set.Icc 0 P.X ×ˢ Set.Ici 0))
    {t : ℝ} (ht : 0 < t)
    (hJx_int : ∀ s ∈ Set.Icc 0 t,
      IntervalIntegrable (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ s) volume 0 P.X) :
    let g : ℝ → ℝ := fun s ↦
      (∫ x in (0 : ℝ)..P.X, scalarFlux ψ x s) * Real.exp (-(1 / 10 : ℝ) * s)
    let g' : ℝ → ℝ := fun s ↦
      -((current ψ P.X s - current ψ 0 s) * Real.exp (-(1 / 10 : ℝ) * s))
    ContinuousOn g (Set.Icc 0 t) ∧ ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (g' s) s := by
  let φ_t : ℝ → ℝ → ℝ := fun x s ↦ ∫ μ in (-1 : ℝ)..1, ψ_t x μ s
  have hcont_sub : ContinuousOn (fun p : ℝ × ℝ ↦ φ_t p.1 p.2)
      (Set.Icc 0 P.X ×ˢ Set.Icc 0 t) :=
    hφt_cont.mono (Set.prod_mono_right Set.Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_sub
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (φ_t 0 0)).trans (hM (0, 0) ⟨⟨le_rfl, hX⟩, ⟨le_rfl, ht.le⟩⟩)
  have hφ_int : ∀ s, 0 ≤ s → IntervalIntegrable (fun x ↦ scalarFlux ψ x s) volume 0 P.X := by
    intro s hs
    have hc : ContinuousOn (fun x ↦ scalarFlux ψ x s) (Set.Icc 0 P.X) := fun x hx ↦
      (scalarFlux_hasDerivAt_x hsol hx hs).continuousAt.continuousWithinAt
    rw [← Set.uIcc_of_le hX] at hc
    exact hc.intervalIntegrable
  have hlip_pt : ∀ x ∈ Set.Icc 0 P.X, ∀ s₁ ∈ Set.Icc 0 t, ∀ s₂ ∈ Set.Icc 0 t,
      ‖scalarFlux ψ x s₂ - scalarFlux ψ x s₁‖ ≤ M * ‖s₂ - s₁‖ := by
    intro x hx s₁ hs₁ s₂ hs₂
    have hder : ∀ r ∈ Set.Icc 0 t,
        HasDerivWithinAt (fun τ ↦ scalarFlux ψ x τ) (φ_t x r) (Set.Icc 0 t) r :=
      fun r hr ↦ (scalarFlux_hasDerivAt_t hsol hx hr.1).hasDerivWithinAt
    exact (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun r hr ↦ hM (x, r) ⟨hx, hr⟩) hs₁ hs₂
  have hcont_Phi : ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..P.X, scalarFlux ψ x s)
      (Set.Icc 0 t) := by
    rw [Metric.continuousOn_iff]
    intro s₁ hs₁ ε hε
    refine ⟨ε / (P.X * M + 1), div_pos hε (by positivity), fun s₂ hs₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P.X)
      (C := M * |s₂ - s₁|) (f := fun x ↦ scalarFlux ψ x s₂ - scalarFlux ψ x s₁) fun x hx ↦ by
      rw [Set.uIoc_of_le hX] at hx
      simpa [Real.norm_eq_abs] using hlip_pt x ⟨hx.1.le, hx.2⟩ s₁ hs₁ s₂ hs₂
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_sub (hφ_int s₂ hs₂.1) (hφ_int s₁ hs₁.1)]
    have habsX : |P.X - 0| = P.X := by rw [sub_zero, abs_of_nonneg hX]
    rw [habsX] at hle_int
    have hden : P.X * M + 1 ≠ 0 := by positivity
    calc
      ‖∫ x in (0 : ℝ)..P.X, scalarFlux ψ x s₂ - scalarFlux ψ x s₁‖
          ≤ P.X * M * |s₂ - s₁| := by linarith
      _ < P.X * M * (ε / (P.X * M + 1)) + ε / (P.X * M + 1) := by
          have hpm : 0 ≤ P.X * M := mul_nonneg hX hM_nonneg
          nlinarith [div_pos hε (by positivity : 0 < P.X * M + 1)]
      _ = ε := by field_simp [hden]
  have hPhi_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..P.X, scalarFlux ψ x r)
        (∫ x in (0 : ℝ)..P.X, φ_t x s) s := by
    intro s hs
    have hIoo_mem : Set.Ioo 0 t ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
    have h_uIoc : Ι (0 : ℝ) P.X ⊆ Set.Icc 0 P.X :=
      Set.uIoc_of_le hX ▸ Set.Ioc_subset_Icc_self
    have hφt_cont_x : ContinuousOn (fun x ↦ φ_t x s) (Set.Icc 0 P.X) :=
      hcont_sub.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hs.1.le, hs.2.le⟩
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (E := ℝ) (F := fun r x ↦ scalarFlux ψ x r) (F' := fun r x ↦ φ_t x r)
      hIoo_mem ?_ (hφ_int s hs.1.le) ?_ ?_ (intervalIntegrable_const :
        IntervalIntegrable (fun _ ↦ M) volume 0 P.X) ?_).2
    · refine Filter.Eventually.mono hIoo_mem fun r hr ↦ ?_
      have hcont_r : ContinuousOn (fun x ↦ scalarFlux ψ x r) (Set.Icc 0 P.X) := fun x hx ↦
        (scalarFlux_hasDerivAt_x hsol hx hr.1.le).continuousAt.continuousWithinAt
      exact (hcont_r.mono h_uIoc).aestronglyMeasurable measurableSet_uIoc
    · exact (hφt_cont_x.mono h_uIoc).aestronglyMeasurable measurableSet_uIoc
    · exact Filter.Eventually.of_forall fun x hx r hr ↦ hM (x, r) ⟨h_uIoc hx, hr.1.le, hr.2.le⟩
    · exact Filter.Eventually.of_forall fun x hx r hr ↦
        scalarFlux_hasDerivAt_t hsol (h_uIoc hx) hr.1.le
  refine ⟨hcont_Phi.mul (Continuous.continuousOn (by fun_prop)), fun s hs ↦ ?_⟩
  have hs_icc : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.le⟩
  have h_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 / 10 : ℝ) * r))
      (Real.exp (-(1 / 10 : ℝ) * s) * (-(1 / 10 : ℝ))) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(1 / 10 : ℝ) * r) (-(1 / 10 : ℝ)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(1 / 10 : ℝ))
    exact (Real.hasDerivAt_exp _).comp s hlin
  have h_prod := (hPhi_deriv s hs).mul h_exp
  have h_eq : (∫ x in (0 : ℝ)..P.X, φ_t x s) = ∫ x in (0 : ℝ)..P.X,
      ((1 / 10 : ℝ) * scalarFlux ψ x s - (∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ s)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hX] at hx
    have hbal := losm_balance_of_transport hsol hx hs.1.le
    rw [hv, azurv1Speed, hσT x hx s hs.1.le, hσS x hx s hs.1.le, hσF x hx s hs.1.le,
      hνF x hx s hs.1.le, hq x hx s hs.1.le, azurv1_net_absorption_eq] at hbal
    linarith
  have h_ftc : (∫ x in (0 : ℝ)..P.X, ∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ s) =
      current ψ P.X s - current ψ 0 s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ current ψ x s)
      (fun x hx ↦ current_hasDerivAt_x hsol (Set.uIcc_of_le hX ▸ hx) hs.1.le) (hJx_int s hs_icc)
  have h_bal : (∫ x in (0 : ℝ)..P.X, φ_t x s) =
      (1 / 10 : ℝ) * (∫ x in (0 : ℝ)..P.X, scalarFlux ψ x s) -
        (current ψ P.X s - current ψ 0 s) := by
    rw [h_eq, intervalIntegral.integral_sub ((hφ_int s hs.1.le).const_mul _) (hJx_int s hs_icc),
      intervalIntegral.integral_const_mul, h_ftc]
  convert h_prod using 1
  rw [h_bal]; ring

/-- Supercritical exponential growth of the spatially integrated scalar flux at rate `1/10`
for any classical transport solution in an AZURV1 multiplying slab `[0, P.X]` with vanishing net
current leakage `J(P.X, s) = J(0, s)`. -/
theorem azurv1_total_flux_exp_growth {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    (hX : 0 ≤ P.X) (hv : P.v = azurv1Speed)
    (hσT : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.sigmaT x s = azurv1SigmaT)
    (hσS : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.sigmaS x s = azurv1SigmaS)
    (hσF : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.sigmaF x s = azurv1SigmaF)
    (hνF : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.nuF x s = azurv1NuF)
    (hq : ∀ x ∈ Set.Icc 0 P.X, ∀ s, 0 ≤ s → P.q x s = 0)
    (hφt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ μ in (-1 : ℝ)..1, ψ_t p.1 μ p.2)
      (Set.Icc 0 P.X ×ˢ Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hJx_int : ∀ s ∈ Set.Icc 0 t,
      IntervalIntegrable (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ s) volume 0 P.X)
    (h_leak : ∀ s ∈ Set.Icc 0 t, current ψ P.X s = current ψ 0 s) :
    (∫ x in (0 : ℝ)..P.X, scalarFlux ψ x t) =
      (∫ x in (0 : ℝ)..P.X, scalarFlux ψ x 0) * Real.exp ((1 / 10 : ℝ) * t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · obtain ⟨hg_cont, hg_deriv⟩ := total_flux_damped_deriv hsol hX hv hσT hσS hσF hνF hq
      hφt_cont ht_pos hJx_int
    have hg0 : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦
        (∫ x in (0 : ℝ)..P.X, scalarFlux ψ x r) * Real.exp (-(1 / 10 : ℝ) * r)) 0 s :=
      fun s hs ↦ by
      have h := hg_deriv s hs
      dsimp only at h
      rwa [h_leak s ⟨hs.1.le, hs.2.le⟩, sub_self, zero_mul, neg_zero] at h
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope _ (fun _ ↦ 0) ht_pos hg_cont hg0
    have hgt : (∫ x in (0 : ℝ)..P.X, scalarFlux ψ x t) * Real.exp (-(1 / 10 : ℝ) * t) =
        ∫ x in (0 : ℝ)..P.X, scalarFlux ψ x 0 := by
      have hsub := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
      simp only [mul_zero, Real.exp_zero, mul_one] at hsub
      linarith
    calc
      ∫ x in (0 : ℝ)..P.X, scalarFlux ψ x t
          = ((∫ x in (0 : ℝ)..P.X, scalarFlux ψ x t) * Real.exp (-(1 / 10 : ℝ) * t)) *
              Real.exp ((1 / 10 : ℝ) * t) := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = (∫ x in (0 : ℝ)..P.X, scalarFlux ψ x 0) * Real.exp ((1 / 10 : ℝ) * t) := by rw [hgt]

/-- Homogeneous AZURV1-medium transport problem with matching isotropic exponentially growing
boundary and initial data `\psi(x, \mu, t) = \frac{1}{2} e^{t / 10}`. -/
def azurv1InfProblem : TransportProblem where
  v := azurv1Speed
  X := azurv1DomainWidth
  sigmaT := fun _ _ ↦ azurv1SigmaT
  sigmaS := fun _ _ ↦ azurv1SigmaS
  sigmaF := fun _ _ ↦ azurv1SigmaF
  nuF := fun _ _ ↦ azurv1NuF
  q := fun _ _ ↦ 0
  psiL := fun _ t ↦ (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * t)
  psiR := fun _ t ↦ (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * t)
  psiIni := fun _ _ ↦ 1 / 2

theorem azurv1InfProblem_v : azurv1InfProblem.v = 1 := by rfl
theorem azurv1InfProblem_X : azurv1InfProblem.X = 41 := by rfl
theorem azurv1InfProblem_sigmaT (x t : ℝ) : azurv1InfProblem.sigmaT x t = 1 := by rfl
theorem azurv1InfProblem_sigmaS (x t : ℝ) : azurv1InfProblem.sigmaS x t = 1 / 3 := by rfl
theorem azurv1InfProblem_sigmaF (x t : ℝ) : azurv1InfProblem.sigmaF x t = 1 / 3 := by rfl
theorem azurv1InfProblem_nuF (x t : ℝ) : azurv1InfProblem.nuF x t = 23 / 10 := by rfl
theorem azurv1InfProblem_q (x t : ℝ) : azurv1InfProblem.q x t = 0 := by rfl
theorem azurv1InfProblem_psiL (μ t : ℝ) :
    azurv1InfProblem.psiL μ t = (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * t) := by rfl
theorem azurv1InfProblem_psiR (μ t : ℝ) :
    azurv1InfProblem.psiR μ t = (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * t) := by rfl
theorem azurv1InfProblem_psiIni (x μ : ℝ) : azurv1InfProblem.psiIni x μ = 1 / 2 := by rfl

theorem azurv1InfProblem_isAdmissible : IsAdmissible azurv1InfProblem where
  v_pos := by norm_num [azurv1InfProblem, azurv1Speed]
  X_pos := by norm_num [azurv1InfProblem, azurv1DomainWidth]
  sigmaT_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1InfProblem, azurv1SigmaT]
  sigmaS_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1InfProblem, azurv1SigmaS]
  sigmaF_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1InfProblem, azurv1SigmaF]
  nuF_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1InfProblem, azurv1NuF]
  q_nonneg := fun _ _ _ _ ↦ by norm_num [azurv1InfProblem]

/-- Exact supercritical isotropic mode `\psi_{\infty}(x, \mu, t) = \frac{1}{2} e^{t / 10}` for
the AZURV1 material medium. -/
def azurv1InfPsi (_ _ t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * t)
/-- Time derivative of `azurv1InfPsi`. -/
def azurv1InfPsiT (_ _ t : ℝ) : ℝ := (1 / 20 : ℝ) * Real.exp ((1 / 10 : ℝ) * t)
/-- Spatial derivative of `azurv1InfPsi`. -/
def azurv1InfPsiX (_ _ _ : ℝ) : ℝ := 0

theorem azurv1InfPsi_def :
    azurv1InfPsi = fun _ _ t ↦ (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * t) := by rfl
theorem azurv1InfPsiT_def :
    azurv1InfPsiT = fun _ _ t ↦ (1 / 20 : ℝ) * Real.exp ((1 / 10 : ℝ) * t) := by rfl
theorem azurv1InfPsiX_def : azurv1InfPsiX = fun _ _ _ ↦ (0 : ℝ) := by rfl

theorem azurv1InfPsi_scalarFlux (x t : ℝ) :
    scalarFlux azurv1InfPsi x t = Real.exp ((1 / 10 : ℝ) * t) := by
  rw [scalarFlux_def]
  simp only [azurv1InfPsi, intervalIntegral.integral_const, smul_eq_mul]; ring

theorem azurv1InfPsi_current (x t : ℝ) : current azurv1InfPsi x t = 0 := by
  rw [current_def]
  have h_eq : (fun μ : ℝ ↦ μ * azurv1InfPsi x μ t) =
      fun μ : ℝ ↦ ((1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * t)) * μ := by
    ext μ; simp only [azurv1InfPsi]; ring
  rw [h_eq, intervalIntegral.integral_const_mul, integral_id]; norm_num

theorem azurv1Inf_isClassicalTransportSol :
    IsClassicalTransportSol azurv1InfProblem azurv1InfPsi azurv1InfPsiT azurv1InfPsiX where
  integrable := fun _ _ _ _ ↦ intervalIntegrable_const
  time_reg := by
    intro x _ t _
    let M : ℝ := (1 / 20 : ℝ) * Real.exp ((1 / 10 : ℝ) * (t + 1))
    refine ⟨Set.Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith),
      fun _ _ ↦ continuous_const.aestronglyMeasurable, continuous_const.aestronglyMeasurable,
      fun _ ↦ M, intervalIntegrable_const, fun μ _ τ hτ ↦ ⟨?_, ?_⟩⟩
    · have hle : (1 / 10 : ℝ) * τ ≤ (1 / 10 : ℝ) * (t + 1) := by linarith [hτ.2]
      have hpos : 0 ≤ azurv1InfPsiT x μ τ := by unfold azurv1InfPsiT; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      unfold azurv1InfPsiT
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)
    · have hlin : HasDerivAt (fun r : ℝ ↦ (1 / 10 : ℝ) * r) (1 / 10 : ℝ) τ := by
        simpa using (hasDerivAt_id τ).const_mul (1 / 10 : ℝ)
      rw [show (fun r ↦ azurv1InfPsi x μ r) = fun r ↦ (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * r)
          from rfl,
        show azurv1InfPsiT x μ τ = (1 / 2 : ℝ) * (Real.exp ((1 / 10 : ℝ) * τ) * (1 / 10 : ℝ)) by
          unfold azurv1InfPsiT; ring]
      exact ((Real.hasDerivAt_exp _).comp τ hlin).const_mul (1 / 2 : ℝ)
  space_reg := fun _ _ _ _ ↦
    ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ continuous_const.aestronglyMeasurable,
      continuous_const.aestronglyMeasurable, fun _ ↦ 0, intervalIntegrable_const,
      fun _ _ y _ ↦ ⟨by norm_num [azurv1InfPsiX], hasDerivAt_const y _⟩⟩
  pde := by
    intro x _ μ _ t _; rw [azurv1InfPsi_scalarFlux]
    simp only [azurv1InfProblem, azurv1Speed, azurv1SigmaT, azurv1SigmaS, azurv1SigmaF,
      azurv1NuF, azurv1InfPsi, azurv1InfPsiT, azurv1InfPsiX]; ring
  bc_left := fun _ _ _ _ ↦ rfl
  bc_right := fun _ _ _ _ ↦ rfl
  ic := fun _ _ _ _ ↦ by simp [azurv1InfPsi, azurv1InfProblem]

/-- Direct specialization of `azurv1_total_flux_exp_growth` to `azurv1InfProblem`. -/
theorem azurv1InfProblem_total_flux_exp_growth {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol azurv1InfProblem ψ ψ_t ψ_x)
    (hφt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ μ in (-1 : ℝ)..1, ψ_t p.1 μ p.2)
      (Set.Icc 0 azurv1InfProblem.X ×ˢ Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hJx_int : ∀ s ∈ Set.Icc 0 t,
      IntervalIntegrable (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ s) volume 0
        azurv1InfProblem.X)
    (h_leak : ∀ s ∈ Set.Icc 0 t, current ψ azurv1InfProblem.X s = current ψ 0 s) :
    (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux ψ x t) =
      (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux ψ x 0) * Real.exp ((1 / 10 : ℝ) * t) :=
  azurv1_total_flux_exp_growth hsol (by norm_num [azurv1InfProblem, azurv1DomainWidth]) rfl
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) hφt_cont ht hJx_int h_leak

/-- Non-vacuity witness for supercritical AZURV1 flux growth: `azurv1InfPsi` is a strictly
positive classical transport solution on `[0, 41]` with zero net leakage whose integrated scalar
flux equals `41 * exp(t / 10) > 0` for all `t \ge 0`. -/
theorem azurv1_exp_growth_witness (t : ℝ) (ht : 0 ≤ t) :
    0 < (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux azurv1InfPsi x 0) ∧
      (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux azurv1InfPsi x t) =
        (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux azurv1InfPsi x 0) *
          Real.exp ((1 / 10 : ℝ) * t) ∧
      (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux azurv1InfPsi x t) =
        41 * Real.exp ((1 / 10 : ℝ) * t) := by
  have h0 : (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux azurv1InfPsi x 0) = 41 := by
    simp [azurv1InfPsi_scalarFlux, azurv1InfProblem, azurv1DomainWidth]
  have ht_val : (∫ x in (0 : ℝ)..azurv1InfProblem.X, scalarFlux azurv1InfPsi x t) =
      41 * Real.exp ((1 / 10 : ℝ) * t) := by
    simp [azurv1InfPsi_scalarFlux, azurv1InfProblem, azurv1DomainWidth]
  have hφt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ μ in (-1 : ℝ)..1, azurv1InfPsiT p.1 μ p.2)
      (Set.Icc 0 azurv1InfProblem.X ×ˢ Set.Ici 0) := by
    have h_eq : (fun p : ℝ × ℝ ↦ ∫ μ in (-1 : ℝ)..1, azurv1InfPsiT p.1 μ p.2) =
        fun p : ℝ × ℝ ↦ (1 / 10 : ℝ) * Real.exp ((1 / 10 : ℝ) * p.2) := by
      ext p; simp only [azurv1InfPsiT, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h_eq]; exact Continuous.continuousOn (by fun_prop)
  have hJx : ∀ s ∈ Set.Icc 0 t, IntervalIntegrable
      (fun x ↦ ∫ μ in (-1 : ℝ)..1, μ * azurv1InfPsiX x μ s) volume 0 azurv1InfProblem.X := by
    intro _ _; simp only [azurv1InfPsiX, mul_zero, intervalIntegral.integral_zero]
    exact intervalIntegrable_const
  have hgrow := azurv1InfProblem_total_flux_exp_growth azurv1Inf_isClassicalTransportSol
    hφt_cont ht hJx (fun s _ ↦ by rw [azurv1InfPsi_current, azurv1InfPsi_current])
  exact ⟨by linarith, hgrow, ht_val⟩

end AZURV1Supercriticality

end

end Papers.arxiv_2512_19925
