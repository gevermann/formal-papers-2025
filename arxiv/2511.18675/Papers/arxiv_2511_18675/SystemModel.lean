module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, D. A. Riofrío Almeida, D. P. Moya Osorio, "Exploring Spatial Flexibility
   and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security
   Perspective", arXiv:2511.18675 (v1), https://arxiv.org/abs/2511.18675. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18675/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Set.Card
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# FRIS System and Channel Models

This module formalizes Section II of Vega-Sánchez et al. (`arXiv:2511.18675v1`), establishing the
spatial aperture geometry, subarea partitioning, Jakes spatial correlation matrix, end-to-end
reflected signal and SNR models, coherent phase-shift alignment, and correlated proper complex
Gaussian Rayleigh fading channel laws for a Fluid Reconfigurable Intelligent Surface (FRIS)-assisted
wiretap communication link.

## Main declarations

- `FrisGeometry`, `FrisGeometry.totalCandidates`, `FrisGeometry.activeElements`,
  `FrisGeometry.unitArea`, `FrisGeometry.totalArea`, `FrisGeometry.presetCoord`,
  `FrisGeometry.presetCoord_injective`, `FrisGeometry.subareaOf`, `FrisGeometry.subareaEquiv`,
  `FrisGeometry.subareaOf_nonempty`, `FrisGeometry.subareaOf_disjoint`,
  `FrisGeometry.iUnion_subareaOf`, `FrisGeometry.ncard_subareaOf`, `ActiveConfig`,
  `ActiveConfig.activePos`, `ActiveConfig.activePos_injective`: FRIS aperture parameters
  ($A_T = N A_p$, $N = N_v N_h$, $A_p = d_{\mathrm{H}} d_{\mathrm{V}}$), injective 2D preset
  coordinate grid, disjoint partition into $M = M_v M_h$ subareas of size $N / M$, and active
  fluid-element configurations.
- `FrisGeometry.activeGrid3D`, `FrisGeometry.activeGrid3D_injective`, `jakesCorrMatrix`,
  `jakesCorrMatrixC`, `FrisGeometry.gridJakesCorrMatrix`, `FrisGeometry.gridJakesCorrMatrixC`,
  `jakesCorrMatrix_diag`, `jakesCorrMatrix_symm`, `jakesCorrMatrixC_isHermitian`,
  `abs_jakesCorrMatrix_le_one`, `jakesCorrMatrixC_posSemidef`, `jakesCorrMatrix_posSemidef`,
  `channelCov_posSemidef`: 3D active grid coordinates, real and complex Jakes $J_0$ spatial
  correlation matrices, unit diagonal, symmetry/Hermitian and unit-bound properties, and Bochner
  positive semidefiniteness via normalized Haar integration on `Circle`.
- `phaseShiftMatrix`, `phaseShiftMatrix_conjTranspose_mul_self`, `effectiveChannel`,
  `effectiveChannel_eq_dotProduct`, `receivedSignal`, `receivedSNR`, `avgSNR_eq_div`,
  `receivedSNR_eq_power_ratio`, `alignedPhase`, `norm_effectiveChannel_le_sum`,
  `norm_effectiveChannel_eq_sum_of_aligned`, `receivedSNR_le_aligned`: lossless diagonal phase
  matrix, end-to-end cascaded channel and received signal/SNR, and optimality of coherent phase
  alignment.
- `rayleighChannelLaw`, `isProbabilityMeasure_rayleighChannelLaw`,
  `integral_id_rayleighChannelLaw`, `map_linearFunctional_rayleighChannelLaw`,
  `map_sum_mul_rayleighChannelLaw`, `map_norm_sq_sum_mul_rayleighChannelLaw`,
  `linearFunctional_cov_posDef`, `map_sum_mul_rayleighChannelLaw_ne_dirac`: centered proper
  complex Gaussian Rayleigh fading channel distributions and non-degenerate 1D complex Gaussian
  pushforward under linear functionals.
- `sectionVFrisGeometry`, `sectionVActiveConfig`, `sectionVChannelH2`, `sectionVChannelG`,
  `sectionVBeamformer`, `sectionV_receivedSNR_pos`, `sectionV_linearFunctional_cov_posDef`:
  concrete instantiation on the Section V aperture ($48 \times 48$ candidates, $4 \times 4$
  active elements, $A_T = 4\,\mathrm{m}^2$, $\lambda = 0.125\,\mathrm{m}$,
  $d_{\mathrm{H}} = d_{\mathrm{V}} = \lambda / 3$) with strictly positive received SNR and
  non-degenerate Gaussian channel law.

## Source correspondence

Corresponds to Section II (`arXiv:2511.18675v1`, `main.tex`,
lines 177–253) and the numerical parameter specification in Section V (`main.tex`, line 444):
- FRIS aperture geometry, preset grid $\mathcal{C}$, subareas $\{\mathcal{S}_1, \dots,
  \mathcal{S}_M\}$, and active configuration $\mathcal{P}$: `FrisGeometry`,
  `FrisGeometry.presetCoord`, `FrisGeometry.subareaOf`, `ActiveConfig`.
- Received signal model (`\label{eq1}`): `phaseShiftMatrix`, `effectiveChannel`, `receivedSignal`.
- Coherent phase-shift alignment (`\phi_m = -\angle(h_{2,\mathrm{B},m}^{\mathrm{H}}) -
  \angle(\mathbf{g}_m \mathbf{w})`, `main.tex` line 219): `alignedPhase`,
  `norm_effectiveChannel_le_sum`, `norm_effectiveChannel_eq_sum_of_aligned`,
  `receivedSNR_le_aligned`.
- Correlated Rayleigh fading channels and Jakes spatial correlation matrix (`\label{eq4}`):
  `FrisGeometry.activeGrid3D`, `jakesCorrMatrix`, `jakesCorrMatrixC`,
  `FrisGeometry.gridJakesCorrMatrix`, `jakesCorrMatrixC_posSemidef`, `rayleighChannelLaw`,
  `map_linearFunctional_rayleighChannelLaw`.
- Received SNR (`\label{eqsnr}`): `receivedSNR`, `avgSNR_eq_div`, `receivedSNR_eq_power_ratio`.

## Formalization notes

- In `arXiv:2511.18675v1`, Section II (`\label{eq4}`, `main.tex` line 244), the 3D position
  coordinate of the $\zeta$-th active grid element is written as
  $\mathbf{u}_\zeta = [0, \mathrm{mod}(\zeta - 1, M_h) d_{\mathrm{H}},
  \lfloor (\zeta - 1) / M_v \rfloor d_{\rm V}]^{\mathrm{T}}$. When $M_h \neq M_v$ (e.g.,
  $M_v = 3$ and $M_h = 2$, so $M = 6$), dividing by $M_v$ instead of $M_h$ maps distinct indices
  (such as $\zeta = 1$ and $\zeta = 3$) to the same coordinate $[0, 0, 0]^{\mathrm{T}}$ and fails
  to span $\{0, \dots, M_v - 1\} d_{\mathrm{V}}$. `FrisGeometry.activeGrid3D` uses the corrected
  horizontal divisor $M_h$ in $\lfloor (\zeta - 1) / M_h \rfloor d_{\mathrm{V}}$, ensuring
  injectivity (`FrisGeometry.activeGrid3D_injective`) across all $M = M_v M_h$ elements.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_18675

/-! ### 1. FRIS Surface Geometry, Preset Grid, and Subarea Partition -/

/-- Geometric and array parameters of a Fluid Reconfigurable Intelligent Surface (FRIS)
with an $N_v \times N_h$ grid of preset positions partitioned into $M_v \times M_h$ disjoint
subareas, together with an $L$-antenna transmitter. -/
@[ext]
structure FrisGeometry where
  /-- Number of preset candidate locations per column (`N_v`). -/
  nv : ℕ
  /-- Number of preset candidate locations per row (`N_h`). -/
  nh : ℕ
  /-- Number of active fluid elements along the vertical dimension (`M_v`). -/
  mv : ℕ
  /-- Number of active fluid elements along the horizontal dimension (`M_h`). -/
  mh : ℕ
  /-- Number of transmit antennas at Alice (`L`). -/
  antCount : ℕ
  /-- Horizontal width of each FRIS unit cell (`d_H`). -/
  dh : ℝ
  /-- Vertical height of each FRIS unit cell (`d_V`). -/
  dv : ℝ
  /-- Carrier wavelength (`λ`). -/
  wavelength : ℝ
  nv_pos : 0 < nv
  nh_pos : 0 < nh
  mv_pos : 0 < mv
  mh_pos : 0 < mh
  antCount_pos : 0 < antCount
  dh_pos : 0 < dh
  dv_pos : 0 < dv
  wavelength_pos : 0 < wavelength
  mv_dvd : mv ∣ nv
  mh_dvd : mh ∣ nh

namespace FrisGeometry

/-- Total number of preset candidate positions $N = N_v N_h$ across the FRIS aperture. -/
def totalCandidates (g : FrisGeometry) : ℕ := g.nv * g.nh

/-- Defining formula for `FrisGeometry.totalCandidates`. -/
theorem totalCandidates_def (g : FrisGeometry) : g.totalCandidates = g.nv * g.nh := by
  rw [totalCandidates]

/-- The total number of preset candidate positions is strictly positive. -/
@[simp]
theorem totalCandidates_pos (g : FrisGeometry) : 0 < g.totalCandidates := by
  rw [totalCandidates_def]; exact Nat.mul_pos g.nv_pos g.nh_pos

/-- The total number of preset candidate positions is nonzero. -/
theorem totalCandidates_ne_zero (g : FrisGeometry) : g.totalCandidates ≠ 0 :=
  g.totalCandidates_pos.ne'

/-- Total number of active fluid elements $M = M_v M_h$. -/
def activeElements (g : FrisGeometry) : ℕ := g.mv * g.mh

/-- Defining formula for `FrisGeometry.activeElements`. -/
theorem activeElements_def (g : FrisGeometry) : g.activeElements = g.mv * g.mh := by
  rw [activeElements]

/-- The number of active fluid elements is strictly positive. -/
@[simp]
theorem activeElements_pos (g : FrisGeometry) : 0 < g.activeElements := by
  rw [activeElements_def]; exact Nat.mul_pos g.mv_pos g.mh_pos

/-- The number of active fluid elements is nonzero. -/
theorem activeElements_ne_zero (g : FrisGeometry) : g.activeElements ≠ 0 :=
  g.activeElements_pos.ne'

/-- Physical footprint area $A_p = d_{\mathrm{H}} d_{\mathrm{V}}$ of a single FRIS unit cell. -/
def unitArea (g : FrisGeometry) : ℝ := g.dh * g.dv

/-- Defining formula for `FrisGeometry.unitArea`. -/
theorem unitArea_def (g : FrisGeometry) : g.unitArea = g.dh * g.dv := by rw [unitArea]

/-- The unit-cell area $A_p$ is strictly positive. -/
@[simp]
theorem unitArea_pos (g : FrisGeometry) : 0 < g.unitArea := by
  rw [unitArea_def]; exact mul_pos g.dh_pos g.dv_pos

/-- The unit-cell area $A_p$ is nonnegative. -/
theorem unitArea_nonneg (g : FrisGeometry) : 0 ≤ g.unitArea := g.unitArea_pos.le

/-- Total physical aperture area $A_T = N A_p$ of the FRIS surface. -/
def totalArea (g : FrisGeometry) : ℝ := (g.totalCandidates : ℝ) * g.unitArea

/-- Defining formula for `FrisGeometry.totalArea`. -/
theorem totalArea_def (g : FrisGeometry) :
    g.totalArea = (g.totalCandidates : ℝ) * g.unitArea := by rw [totalArea]

/-- The total FRIS aperture area $A_T$ is strictly positive. -/
@[simp]
theorem totalArea_pos (g : FrisGeometry) : 0 < g.totalArea := by
  rw [totalArea_def]; exact mul_pos (Nat.cast_pos.mpr g.totalCandidates_pos) g.unitArea_pos

/-- The total FRIS aperture area $A_T$ is nonnegative. -/
theorem totalArea_nonneg (g : FrisGeometry) : 0 ≤ g.totalArea := g.totalArea_pos.le

/-- Vertical subgrid size $N_v / M_v$ is strictly positive. -/
theorem block_height_pos (g : FrisGeometry) : 0 < g.nv / g.mv := by
  rcases Nat.eq_zero_or_pos (g.nv / g.mv) with h | h
  · have hmul := Nat.mul_div_cancel' g.mv_dvd
    rw [h, mul_zero] at hmul; exact absurd hmul.symm g.nv_pos.ne'
  · exact h

/-- Horizontal subgrid size $N_h / M_h$ is strictly positive. -/
theorem block_width_pos (g : FrisGeometry) : 0 < g.nh / g.mh := by
  rcases Nat.eq_zero_or_pos (g.nh / g.mh) with h | h
  · have hmul := Nat.mul_div_cancel' g.mh_dvd
    rw [h, mul_zero] at hmul; exact absurd hmul.symm g.nh_pos.ne'
  · exact h

/-- Two-dimensional coordinate vector $\mathbf{c}_n = [c_{x,n}, c_{y,n}]^{\mathrm{T}}$ of the
$n$-th preset candidate position on the uniform $N_v \times N_h$ grid. -/
def presetCoord (g : FrisGeometry) (n : Fin g.totalCandidates) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((n.1 % g.nh : ℕ) : ℝ) * g.dh, ((n.1 / g.nh : ℕ) : ℝ) * g.dv]

/-- Defining formula for `FrisGeometry.presetCoord`. -/
theorem presetCoord_def (g : FrisGeometry) (n : Fin g.totalCandidates) :
    g.presetCoord n =
      WithLp.toLp 2 ![((n.1 % g.nh : ℕ) : ℝ) * g.dh, ((n.1 / g.nh : ℕ) : ℝ) * g.dv] := by
  rw [presetCoord]

/-- Horizontal coordinate of `FrisGeometry.presetCoord`. -/
@[simp]
theorem presetCoord_apply_zero (g : FrisGeometry) (n : Fin g.totalCandidates) :
    g.presetCoord n 0 = ((n.1 % g.nh : ℕ) : ℝ) * g.dh := by rw [presetCoord_def]; rfl

/-- Vertical coordinate of `FrisGeometry.presetCoord`. -/
@[simp]
theorem presetCoord_apply_one (g : FrisGeometry) (n : Fin g.totalCandidates) :
    g.presetCoord n 1 = ((n.1 / g.nh : ℕ) : ℝ) * g.dv := by rw [presetCoord_def]; rfl

/-- Distinct preset candidate indices map to distinct 2D coordinates on the FRIS aperture. -/
theorem presetCoord_injective (g : FrisGeometry) : Function.Injective g.presetCoord := by
  intro n₁ n₂ h
  have h0 : ((n₁.1 % g.nh : ℕ) : ℝ) * g.dh = ((n₂.1 % g.nh : ℕ) : ℝ) * g.dh := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : ((n₁.1 / g.nh : ℕ) : ℝ) * g.dv = ((n₂.1 / g.nh : ℕ) : ℝ) * g.dv := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have hmod : n₁.1 % g.nh = n₂.1 % g.nh :=
    Nat.cast_injective (mul_right_cancel₀ g.dh_pos.ne' h0)
  have hdiv : n₁.1 / g.nh = n₂.1 / g.nh :=
    Nat.cast_injective (mul_right_cancel₀ g.dv_pos.ne' h1)
  apply Fin.ext
  rw [← Nat.div_add_mod n₁.1 g.nh, ← Nat.div_add_mod n₂.1 g.nh, hdiv, hmod]

/-- The subarea $\mathcal{S}_m$ of candidate indices assigned to the $m$-th active fluid element,
forming an $(N_v / M_v) \times (N_h / M_h)$ subgrid at row-block `m.1 / g.mh` and column-block
`m.1 % g.mh`. -/
def subareaOf (g : FrisGeometry) (m : Fin g.activeElements) : Set (Fin g.totalCandidates) :=
  {n : Fin g.totalCandidates |
    (n.1 / g.nh) / (g.nv / g.mv) = m.1 / g.mh ∧
    (n.1 % g.nh) / (g.nh / g.mh) = m.1 % g.mh}

/-- Defining formula for `FrisGeometry.subareaOf`. -/
theorem subareaOf_def (g : FrisGeometry) (m : Fin g.activeElements) :
    g.subareaOf m =
      {n : Fin g.totalCandidates |
        (n.1 / g.nh) / (g.nv / g.mv) = m.1 / g.mh ∧
        (n.1 % g.nh) / (g.nh / g.mh) = m.1 % g.mh} := by rw [subareaOf]

/-- Membership characterization for `FrisGeometry.subareaOf`. -/
@[simp]
theorem mem_subareaOf (g : FrisGeometry) (m : Fin g.activeElements)
    (n : Fin g.totalCandidates) :
    n ∈ g.subareaOf m ↔
      (n.1 / g.nh) / (g.nv / g.mv) = m.1 / g.mh ∧
      (n.1 % g.nh) / (g.nh / g.mh) = m.1 % g.mh := by rw [subareaOf_def]; rfl

private lemma mul_add_div_eq {q r d : ℕ} (hd : 0 < d) (hr : r < d) :
    (q * d + r) / d = q := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left r q hd, Nat.div_eq_of_lt hr, Nat.zero_add]

private lemma mul_add_mod_eq {q r d : ℕ} (hr : r < d) :
    (q * d + r) % d = r := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma div_lt_of_lt_mul_right {a b c : ℕ} (h : a < c * b) : a / b < c := by
  by_contra hle; push Not at hle
  have h1 : c * b ≤ (a / b) * b := Nat.mul_le_mul_right b hle
  have h2 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  omega

/-- Explicit bijection between the local $(N_v / M_v) \times (N_h / M_h)$ subgrid coordinates
and the candidate indices in subarea $\mathcal{S}_m$. -/
def subareaEquiv (g : FrisGeometry) (m : Fin g.activeElements) :
    Fin (g.nv / g.mv) × Fin (g.nh / g.mh) ≃ g.subareaOf m where
  toFun p :=
    let bv := g.nv / g.mv
    let bh := g.nh / g.mh
    let row := (m.1 / g.mh) * bv + p.1.1
    let col := (m.1 % g.mh) * bh + p.2.1
    have hrow : row < g.nv := by
      have hm_div : m.1 / g.mh < g.mv := div_lt_of_lt_mul_right (g.activeElements_def ▸ m.2)
      have hnv : g.mv * bv = g.nv := Nat.mul_div_cancel' g.mv_dvd
      have h1 : (m.1 / g.mh + 1) * bv ≤ g.mv * bv := Nat.mul_le_mul_right bv hm_div
      have h2 : (m.1 / g.mh + 1) * bv = (m.1 / g.mh) * bv + bv := Nat.succ_mul _ _
      omega
    have hcol : col < g.nh := by
      have hm_mod : m.1 % g.mh < g.mh := Nat.mod_lt m.1 g.mh_pos
      have hnh : g.mh * bh = g.nh := Nat.mul_div_cancel' g.mh_dvd
      have h1 : (m.1 % g.mh + 1) * bh ≤ g.mh * bh := Nat.mul_le_mul_right bh hm_mod
      have h2 : (m.1 % g.mh + 1) * bh = (m.1 % g.mh) * bh + bh := Nat.succ_mul _ _
      omega
    have hidx : row * g.nh + col < g.totalCandidates := by
      rw [g.totalCandidates_def]
      have h1 : (row + 1) * g.nh ≤ g.nv * g.nh := Nat.mul_le_mul_right g.nh hrow
      have h2 : (row + 1) * g.nh = row * g.nh + g.nh := Nat.succ_mul _ _
      omega
    have hmem : ⟨row * g.nh + col, hidx⟩ ∈ g.subareaOf m := by
      rw [g.mem_subareaOf]
      refine ⟨?_, ?_⟩
      · change ((row * g.nh + col) / g.nh) / bv = m.1 / g.mh
        rw [mul_add_div_eq g.nh_pos hcol]; exact mul_add_div_eq g.block_height_pos p.1.2
      · change ((row * g.nh + col) % g.nh) / bh = m.1 % g.mh
        rw [mul_add_mod_eq hcol]; exact mul_add_div_eq g.block_width_pos p.2.2
    ⟨⟨row * g.nh + col, hidx⟩, hmem⟩
  invFun n :=
    (⟨(n.1.1 / g.nh) % (g.nv / g.mv), Nat.mod_lt _ g.block_height_pos⟩,
     ⟨(n.1.1 % g.nh) % (g.nh / g.mh), Nat.mod_lt _ g.block_width_pos⟩)
  left_inv p := by
    have hcol : (m.1 % g.mh) * (g.nh / g.mh) + p.2.1 < g.nh := by
      have hm_mod : m.1 % g.mh < g.mh := Nat.mod_lt m.1 g.mh_pos
      have hnh : g.mh * (g.nh / g.mh) = g.nh := Nat.mul_div_cancel' g.mh_dvd
      have h1 : (m.1 % g.mh + 1) * (g.nh / g.mh) ≤ g.mh * (g.nh / g.mh) :=
        Nat.mul_le_mul_right _ hm_mod
      have h2 : (m.1 % g.mh + 1) * (g.nh / g.mh) =
          (m.1 % g.mh) * (g.nh / g.mh) + (g.nh / g.mh) := Nat.succ_mul _ _
      omega
    ext
    · dsimp only; rw [mul_add_div_eq g.nh_pos hcol, mul_add_mod_eq p.1.2]
    · dsimp only; rw [mul_add_mod_eq hcol, mul_add_mod_eq p.2.2]
  right_inv n := by
    have hn := (g.mem_subareaOf m n.1).mp n.2
    ext; dsimp only
    rw [← hn.1, ← hn.2, mul_comm _ (g.nv / g.mv), Nat.div_add_mod,
      mul_comm _ (g.nh / g.mh), Nat.div_add_mod, mul_comm _ g.nh, Nat.div_add_mod]

/-- Each subarea $\mathcal{S}_m$ is nonempty. -/
theorem subareaOf_nonempty (g : FrisGeometry) (m : Fin g.activeElements) :
    (g.subareaOf m).Nonempty :=
  let p := g.subareaEquiv m (⟨0, g.block_height_pos⟩, ⟨0, g.block_width_pos⟩)
  ⟨p.1, p.2⟩

/-- Distinct active elements are assigned pairwise disjoint subareas. -/
theorem subareaOf_disjoint (g : FrisGeometry) {m m' : Fin g.activeElements} (h : m ≠ m') :
    Disjoint (g.subareaOf m) (g.subareaOf m') := by
  rw [Set.disjoint_left]; intro n hm hm'; rw [g.mem_subareaOf] at hm hm'
  apply h; apply Fin.ext
  rw [← Nat.div_add_mod m.1 g.mh, ← Nat.div_add_mod m'.1 g.mh,
    ← hm.1, ← hm'.1, ← hm.2, ← hm'.2]

/-- Distinct subareas have empty intersection $\mathcal{S}_m \cap \mathcal{S}_{m'} = \emptyset$. -/
theorem subareaOf_inter_eq_empty (g : FrisGeometry) {m m' : Fin g.activeElements} (h : m ≠ m') :
    g.subareaOf m ∩ g.subareaOf m' = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (g.subareaOf_disjoint h)

/-- The $M$ subareas $\{\mathcal{S}_1, \dots, \mathcal{S}_M\}$ partition the full candidate set
$\mathcal{C}$. -/
theorem iUnion_subareaOf (g : FrisGeometry) :
    (⋃ m : Fin g.activeElements, g.subareaOf m) = Set.univ := by
  ext n; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let bv := g.nv / g.mv; let bh := g.nh / g.mh
  have hn_v : n.1 / g.nh < g.nv := div_lt_of_lt_mul_right (g.totalCandidates_def ▸ n.2)
  have hn_h : n.1 % g.nh < g.nh := Nat.mod_lt n.1 g.nh_pos
  have hr : (n.1 / g.nh) / bv < g.mv :=
    div_lt_of_lt_mul_right ((Nat.mul_div_cancel' g.mv_dvd).symm ▸ hn_v)
  have hc : (n.1 % g.nh) / bh < g.mh :=
    div_lt_of_lt_mul_right ((Nat.mul_div_cancel' g.mh_dvd).symm ▸ hn_h)
  have hm_lt : ((n.1 / g.nh) / bv) * g.mh + (n.1 % g.nh) / bh < g.activeElements := by
    rw [g.activeElements_def]
    have h1 : ((n.1 / g.nh) / bv + 1) * g.mh ≤ g.mv * g.mh := Nat.mul_le_mul_right g.mh hr
    have h2 : ((n.1 / g.nh) / bv + 1) * g.mh = ((n.1 / g.nh) / bv) * g.mh + g.mh :=
      Nat.succ_mul _ _
    omega
  refine ⟨⟨((n.1 / g.nh) / bv) * g.mh + (n.1 % g.nh) / bh, hm_lt⟩, ?_⟩
  rw [g.mem_subareaOf]
  exact ⟨(mul_add_div_eq g.mh_pos hc).symm, (mul_add_mod_eq hc).symm⟩

/-- Each subarea $\mathcal{S}_m$ contains $(N_v / M_v) \times (N_h / M_h)$ preset candidates. -/
theorem ncard_subareaOf (g : FrisGeometry) (m : Fin g.activeElements) :
    (g.subareaOf m).ncard = (g.nv / g.mv) * (g.nh / g.mh) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (g.subareaEquiv m).symm, Nat.card_prod,
    Nat.card_fin, Nat.card_fin]

/-- Each subarea $\mathcal{S}_m$ has cardinality $N / M$. -/
theorem ncard_subareaOf_eq_div (g : FrisGeometry) (m : Fin g.activeElements) :
    (g.subareaOf m).ncard = g.totalCandidates / g.activeElements := by
  rw [g.ncard_subareaOf m, g.totalCandidates_def, g.activeElements_def]
  have hnv : g.nv = g.mv * (g.nv / g.mv) := (Nat.mul_div_cancel' g.mv_dvd).symm
  have hnh : g.nh = g.mh * (g.nh / g.mh) := (Nat.mul_div_cancel' g.mh_dvd).symm
  conv_rhs => rw [hnv, hnh]
  have heq : g.mv * (g.nv / g.mv) * (g.mh * (g.nh / g.mh)) =
      (g.nv / g.mv) * (g.nh / g.mh) * (g.mv * g.mh) := by ring
  rw [heq, Nat.mul_div_cancel _ (Nat.mul_pos g.mv_pos g.mh_pos)]

end FrisGeometry

/-- An active FRIS element placement $\mathcal{P} = [\mathbf{p}_1, \dots, \mathbf{p}_M]$
selecting one candidate position $\mathbf{p}_m \in \mathcal{S}_m$ in each subarea. -/
@[ext]
structure ActiveConfig (g : FrisGeometry) where
  /-- Selected candidate grid index for each active fluid element. -/
  select : Fin g.activeElements → Fin g.totalCandidates
  in_subarea : ∀ m, select m ∈ g.subareaOf m

namespace FrisGeometry

/-- Canonical active configuration placing each fluid element at the initial corner of its
assigned subarea. -/
def defaultActiveConfig (g : FrisGeometry) : ActiveConfig g where
  select m := (g.subareaEquiv m (⟨0, g.block_height_pos⟩, ⟨0, g.block_width_pos⟩)).1
  in_subarea m := (g.subareaEquiv m (⟨0, g.block_height_pos⟩, ⟨0, g.block_width_pos⟩)).2

/-- Defining formula for `FrisGeometry.defaultActiveConfig`. -/
theorem defaultActiveConfig_def (g : FrisGeometry) (m : Fin g.activeElements) :
    g.defaultActiveConfig.select m =
      (g.subareaEquiv m (⟨0, g.block_height_pos⟩, ⟨0, g.block_width_pos⟩)).1 := by
  rw [defaultActiveConfig]

end FrisGeometry

namespace ActiveConfig

variable {g : FrisGeometry}

/-- Two-dimensional coordinate vector $\mathbf{p}_m = [p_{x,m}, p_{y,m}]^{\mathrm{T}}$ of the
$m$-th active fluid element. -/
def activePos (cfg : ActiveConfig g) (m : Fin g.activeElements) : EuclideanSpace ℝ (Fin 2) :=
  g.presetCoord (cfg.select m)

/-- Defining formula for `ActiveConfig.activePos`. -/
theorem activePos_def (cfg : ActiveConfig g) (m : Fin g.activeElements) :
    cfg.activePos m = g.presetCoord (cfg.select m) := by rw [activePos]

/-- Evaluation of `ActiveConfig.activePos` at an active element index. -/
@[simp]
theorem activePos_apply (cfg : ActiveConfig g) (m : Fin g.activeElements) :
    cfg.activePos m = g.presetCoord (cfg.select m) := cfg.activePos_def m

/-- Subarea disjointness ensures distinct active elements select distinct candidate indices. -/
theorem select_injective (cfg : ActiveConfig g) : Function.Injective cfg.select := by
  intro m₁ m₂ h; by_contra hne
  exact Set.disjoint_left.mp (g.subareaOf_disjoint hne)
    (cfg.in_subarea m₁) (h ▸ cfg.in_subarea m₂)

/-- Distinct active fluid elements occupy distinct 2D coordinates on the FRIS aperture. -/
theorem activePos_injective (cfg : ActiveConfig g) : Function.Injective cfg.activePos :=
  g.presetCoord_injective.comp cfg.select_injective

end ActiveConfig

/-! ### 2. Jakes Spatial Correlation Matrix and Bochner Positive Semidefiniteness -/

namespace FrisGeometry

/-- Corrected 3D position coordinate
$\mathbf{u}_\zeta = [0, \mathrm{mod}(\zeta - 1, M_h) d_{\mathrm{H}},
\lfloor (\zeta - 1) / M_h \rfloor d_{\mathrm{V}}]^{\mathrm{T}}$ on the $M_v \times M_h$
active grid. -/
def activeGrid3D (g : FrisGeometry) (ζ : Fin g.activeElements) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, ((ζ.1 % g.mh : ℕ) : ℝ) * g.dh, ((ζ.1 / g.mh : ℕ) : ℝ) * g.dv]

/-- Defining formula for `FrisGeometry.activeGrid3D`. -/
theorem activeGrid3D_def (g : FrisGeometry) (ζ : Fin g.activeElements) :
    g.activeGrid3D ζ =
      WithLp.toLp 2 ![0, ((ζ.1 % g.mh : ℕ) : ℝ) * g.dh, ((ζ.1 / g.mh : ℕ) : ℝ) * g.dv] := by
  rw [activeGrid3D]

/-- Normal ($x$) coordinate of `FrisGeometry.activeGrid3D`. -/
@[simp]
theorem activeGrid3D_apply_zero (g : FrisGeometry) (ζ : Fin g.activeElements) :
    g.activeGrid3D ζ 0 = 0 := by rw [activeGrid3D_def]; rfl

/-- Horizontal ($y$) coordinate of `FrisGeometry.activeGrid3D`. -/
@[simp]
theorem activeGrid3D_apply_one (g : FrisGeometry) (ζ : Fin g.activeElements) :
    g.activeGrid3D ζ 1 = ((ζ.1 % g.mh : ℕ) : ℝ) * g.dh := by rw [activeGrid3D_def]; rfl

/-- Vertical ($z$) coordinate of `FrisGeometry.activeGrid3D`. -/
@[simp]
theorem activeGrid3D_apply_two (g : FrisGeometry) (ζ : Fin g.activeElements) :
    g.activeGrid3D ζ 2 = ((ζ.1 / g.mh : ℕ) : ℝ) * g.dv := by rw [activeGrid3D_def]; simp

/-- Distinct active grid indices map to distinct 3D position vectors $\mathbf{u}_\zeta$. -/
theorem activeGrid3D_injective (g : FrisGeometry) : Function.Injective g.activeGrid3D := by
  intro a b h
  have h1 : ((a.1 % g.mh : ℕ) : ℝ) * g.dh = ((b.1 % g.mh : ℕ) : ℝ) * g.dh := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  have h2 : ((a.1 / g.mh : ℕ) : ℝ) * g.dv = ((b.1 / g.mh : ℕ) : ℝ) * g.dv := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  have hmod : a.1 % g.mh = b.1 % g.mh :=
    Nat.cast_injective (mul_right_cancel₀ g.dh_pos.ne' h1)
  have hdiv : a.1 / g.mh = b.1 / g.mh :=
    Nat.cast_injective (mul_right_cancel₀ g.dv_pos.ne' h2)
  apply Fin.ext
  rw [← Nat.div_add_mod a.1 g.mh, ← Nat.div_add_mod b.1 g.mh, hdiv, hmod]

/-- Planar 2D projection of `FrisGeometry.activeGrid3D` onto the metasurface plane. -/
def activeGrid2D (g : FrisGeometry) (ζ : Fin g.activeElements) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((ζ.1 % g.mh : ℕ) : ℝ) * g.dh, ((ζ.1 / g.mh : ℕ) : ℝ) * g.dv]

/-- Defining formula for `FrisGeometry.activeGrid2D`. -/
theorem activeGrid2D_def (g : FrisGeometry) (ζ : Fin g.activeElements) :
    g.activeGrid2D ζ =
      WithLp.toLp 2 ![((ζ.1 % g.mh : ℕ) : ℝ) * g.dh, ((ζ.1 / g.mh : ℕ) : ℝ) * g.dv] := by
  rw [activeGrid2D]

/-- Horizontal coordinate of `FrisGeometry.activeGrid2D`. -/
@[simp]
theorem activeGrid2D_apply_zero (g : FrisGeometry) (ζ : Fin g.activeElements) :
    g.activeGrid2D ζ 0 = ((ζ.1 % g.mh : ℕ) : ℝ) * g.dh := by rw [activeGrid2D_def]; rfl

/-- Vertical coordinate of `FrisGeometry.activeGrid2D`. -/
@[simp]
theorem activeGrid2D_apply_one (g : FrisGeometry) (ζ : Fin g.activeElements) :
    g.activeGrid2D ζ 1 = ((ζ.1 / g.mh : ℕ) : ℝ) * g.dv := by rw [activeGrid2D_def]; rfl

/-- Euclidean distance between 3D active grid coordinates equals the 2D planar distance. -/
theorem dist_activeGrid3D_eq_dist_activeGrid2D (g : FrisGeometry) (a b : Fin g.activeElements) :
    dist (g.activeGrid3D a) (g.activeGrid3D b) = dist (g.activeGrid2D a) (g.activeGrid2D b) := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp [activeGrid3D_def, activeGrid2D_def]

end FrisGeometry

/-- Real-valued Jakes spatial correlation matrix under rich isotropic scattering, with $(a, b)$
entry $J_0(2 \|\mathbf{p}_a - \mathbf{p}_b\| / \lambda)$. -/
def jakesCorrMatrix {M : ℕ} (wavelength : ℝ) (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ Real.besselJ 0 (2 * dist (pos a) (pos b) / wavelength)

/-- Defining formula for `jakesCorrMatrix`. -/
theorem jakesCorrMatrix_def {M : ℕ} (wavelength : ℝ) (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    jakesCorrMatrix wavelength pos =
      Matrix.of fun a b ↦ Real.besselJ 0 (2 * dist (pos a) (pos b) / wavelength) := by
  rw [jakesCorrMatrix]

/-- Entrywise evaluation of `jakesCorrMatrix`. -/
@[simp]
theorem jakesCorrMatrix_apply {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (a b : Fin M) :
    jakesCorrMatrix wavelength pos a b =
      Real.besselJ 0 (2 * dist (pos a) (pos b) / wavelength) := by
  rw [jakesCorrMatrix_def]; rfl

/-- Every diagonal entry of `jakesCorrMatrix` equals $J_0(0) = 1$. -/
theorem jakesCorrMatrix_diag {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (a : Fin M) :
    jakesCorrMatrix wavelength pos a a = 1 := by simp

/-- `jakesCorrMatrix` is symmetric. -/
theorem jakesCorrMatrix_symm {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrix wavelength pos)ᵀ = jakesCorrMatrix wavelength pos := by
  ext a b; simp [dist_comm]

/-- Every entry of `jakesCorrMatrix` has magnitude at most $1$. -/
theorem abs_jakesCorrMatrix_le_one {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (a b : Fin M) :
    |jakesCorrMatrix wavelength pos a b| ≤ 1 := by
  rw [jakesCorrMatrix_apply]; exact Real.abs_besselJ_zero_le_one _

/-- Complex-valued Jakes spatial correlation matrix $\mathbf{R}_{(\mathcal{P})} \in
\mathbb{C}^{M \times M}$. -/
def jakesCorrMatrixC {M : ℕ} (wavelength : ℝ) (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin M) ℂ :=
  (jakesCorrMatrix wavelength pos).map Complex.ofReal

/-- Defining formula for `jakesCorrMatrixC`. -/
theorem jakesCorrMatrixC_def {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    jakesCorrMatrixC wavelength pos = (jakesCorrMatrix wavelength pos).map Complex.ofReal := by
  rw [jakesCorrMatrixC]

/-- Entrywise evaluation of `jakesCorrMatrixC`. -/
@[simp]
theorem jakesCorrMatrixC_apply {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (a b : Fin M) :
    jakesCorrMatrixC wavelength pos a b = (jakesCorrMatrix wavelength pos a b : ℂ) := by
  rw [jakesCorrMatrixC_def]; rfl

/-- Every diagonal entry of `jakesCorrMatrixC` equals $1$. -/
theorem jakesCorrMatrixC_diag {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (a : Fin M) :
    jakesCorrMatrixC wavelength pos a a = 1 := by simp

/-- `jakesCorrMatrixC` is symmetric. -/
theorem jakesCorrMatrixC_transpose {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrixC wavelength pos)ᵀ = jakesCorrMatrixC wavelength pos := by
  ext a b; simp [dist_comm]

/-- `jakesCorrMatrixC` is Hermitian. -/
theorem jakesCorrMatrixC_isHermitian {M : ℕ} (wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrixC wavelength pos).IsHermitian := by
  ext a b; simp [dist_comm]

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Bochner positive semidefiniteness of Jakes correlation matrices**: for any positive
wavelength $\lambda > 0$ and arbitrary 2D element positions, the complex Jakes correlation matrix
$\mathbf{R}_{(\mathcal{P})}$ is Hermitian positive semidefinite. -/
theorem jakesCorrMatrixC_posSemidef {M : ℕ} {wavelength : ℝ} (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrixC wavelength pos).PosSemidef := by
  have hH : (jakesCorrMatrixC wavelength pos).IsHermitian := jakesCorrMatrixC_isHermitian _ _
  refine .of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  rw [RCLike.nonneg_iff]
  refine ⟨?_, RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm z z)⟩
  let w : Fin M → ℂ := fun a ↦ ⟨pos a 0, pos a 1⟩
  let t : ℝ := 2 / wavelength
  let e : Circle → Fin M → ℂ := fun ω a ↦
    Complex.exp (Complex.I * (t : ℂ) * (((ω : ℂ) * w a).re : ℂ))
  have hw_dist (a b : Fin M) : ‖w a - w b‖ = dist (pos a) (pos b) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
    simp [w, Real.norm_eq_abs, sq_abs]
  have he_cont (a : Fin M) : Continuous (fun ω : Circle ↦ e ω a) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_subtype_val.mul continuous_const))))
  have he_mul (ω : Circle) (a b : Fin M) :
      e ω a * star (e ω b) =
        Complex.exp (Complex.I * (t : ℂ) * (((ω : ℂ) * (w a - w b)).re : ℂ)) := by
    have hstar : star (e ω b) =
        Complex.exp (-Complex.I * (t : ℂ) * (((ω : ℂ) * w b).re : ℂ)) := by
      dsimp only [e]
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    dsimp only [e]
    rw [hstar, ← Complex.exp_add]
    congr 1
    rw [mul_sub, Complex.sub_re, Complex.ofReal_sub]
    ring
  have hint_term (a b : Fin M) :
      Integrable (fun ω : Circle ↦ star (z a) * z b * (e ω a * star (e ω b)))
        (TauCeti.haarProb Circle) :=
    ((continuous_const.mul ((he_cont a).mul (he_cont b).star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hint_inner (a : Fin M) :
      Integrable (fun ω : Circle ↦ ∑ b : Fin M, star (z a) * z b * (e ω a * star (e ω b)))
        (TauCeti.haarProb Circle) :=
    integrable_sum_finset Finset.univ fun b _ ↦ hint_term a b
  have hint_outer :
      Integrable
        (fun ω : Circle ↦
          ∑ a : Fin M, ∑ b : Fin M, star (z a) * z b * (e ω a * star (e ω b)))
        (TauCeti.haarProb Circle) :=
    integrable_sum_finset Finset.univ fun a _ ↦ hint_inner a
  let S : Circle → ℂ := fun ω ↦ ∑ a : Fin M, z a * star (e ω a)
  have hsum_eq (ω : Circle) :
      (∑ a : Fin M, ∑ b : Fin M, star (z a) * z b * (e ω a * star (e ω b))) =
        ((‖S ω‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ((‖S ω‖ ^ 2 : ℝ) : ℂ) = star (S ω) * S ω := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsq]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [star_mul', star_star]
    ring
  have hquad :
      star z ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ z) =
        ∫ ω : Circle, ((‖S ω‖ ^ 2 : ℝ) : ℂ) ∂TauCeti.haarProb Circle := by
    have hswap :
        (∫ ω : Circle,
          (∑ a : Fin M, ∑ b : Fin M, star (z a) * z b * (e ω a * star (e ω b)))
          ∂TauCeti.haarProb Circle) =
        ∑ a : Fin M, ∑ b : Fin M, star (z a) * z b *
          ∫ ω : Circle, e ω a * star (e ω b) ∂TauCeti.haarProb Circle := by
      rw [integral_sum_finset Finset.univ fun a _ ↦ hint_inner a]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_sum_finset Finset.univ fun b _ ↦ hint_term a b]
      exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
    simp_rw [← hsum_eq]
    rw [hswap]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hint_ab : (∫ ω : Circle, e ω a * star (e ω b) ∂TauCeti.haarProb Circle) =
        jakesCorrMatrixC wavelength pos a b := by
      simp_rw [he_mul]
      rw [Circle.integral_exp_I_mul_re_haarProb t (w a - w b), jakesCorrMatrixC_apply,
        jakesCorrMatrix_apply, hw_dist]
      congr 2; dsimp only [t]; field_simp [hw.ne']
    rw [hint_ab]; ring
  have hint_norm : Integrable (fun ω : Circle ↦ ((‖S ω‖ ^ 2 : ℝ) : ℂ))
      (TauCeti.haarProb Circle) := by simpa only [hsum_eq] using hint_outer
  have hre : (star z ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ z)).re =
      ∫ ω : Circle, ‖S ω‖ ^ 2 ∂TauCeti.haarProb Circle := by
    rw [hquad, ← RCLike.re_eq_complex_re, ← integral_re hint_norm]
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  rw [RCLike.re_eq_complex_re, hre]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Positive semidefiniteness of the real-valued Jakes correlation matrix for $\lambda > 0$. -/
theorem jakesCorrMatrix_posSemidef {M : ℕ} {wavelength : ℝ} (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrix wavelength pos).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (jakesCorrMatrix_symm wavelength pos) fun x ↦ ?_
  have hC := (jakesCorrMatrixC_posSemidef hw pos).dotProduct_mulVec_nonneg (fun a ↦ (x a : ℂ))
  rw [RCLike.nonneg_iff] at hC
  have hre : (star (fun a ↦ (x a : ℂ)) ⬝ᵥ
      (jakesCorrMatrixC wavelength pos *ᵥ fun a ↦ (x a : ℂ))).re =
      x ⬝ᵥ (jakesCorrMatrix wavelength pos *ᵥ x) := by
    simp [dotProduct, Matrix.mulVec, jakesCorrMatrixC_apply]
  rw [star_trivial, ← hre]
  exact hC.1

/-- Any nonnegative real scaling of the complex Jakes correlation matrix is positive
semidefinite. -/
theorem channelCov_posSemidef {M : ℕ} {scale wavelength : ℝ} (hs : 0 ≤ scale)
    (hw : 0 < wavelength) (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    ((scale : ℂ) • jakesCorrMatrixC wavelength pos).PosSemidef := by
  have heq : (scale : ℂ) • jakesCorrMatrixC wavelength pos =
      scale • jakesCorrMatrixC wavelength pos := by ext a b; simp [Complex.real_smul]
  rw [heq]; exact (jakesCorrMatrixC_posSemidef hw pos).smul hs

namespace FrisGeometry

/-- Real-valued Jakes spatial correlation matrix evaluated on the 3D active grid coordinates
$\mathbf{u}_\zeta$ of `FrisGeometry`. -/
def gridJakesCorrMatrix (g : FrisGeometry) :
    Matrix (Fin g.activeElements) (Fin g.activeElements) ℝ :=
  jakesCorrMatrix g.wavelength g.activeGrid2D

/-- Defining formula for `FrisGeometry.gridJakesCorrMatrix`. -/
theorem gridJakesCorrMatrix_def (g : FrisGeometry) :
    g.gridJakesCorrMatrix = jakesCorrMatrix g.wavelength g.activeGrid2D := by
  rw [gridJakesCorrMatrix]

/-- Entrywise evaluation of `FrisGeometry.gridJakesCorrMatrix` in terms of 3D grid distances
$J_0(2 \|\mathbf{u}_a - \mathbf{u}_b\| / \lambda)$. -/
@[simp]
theorem gridJakesCorrMatrix_apply (g : FrisGeometry) (a b : Fin g.activeElements) :
    g.gridJakesCorrMatrix a b =
      Real.besselJ 0 (2 * dist (g.activeGrid3D a) (g.activeGrid3D b) / g.wavelength) := by
  rw [gridJakesCorrMatrix_def, jakesCorrMatrix_apply, g.dist_activeGrid3D_eq_dist_activeGrid2D]

/-- Complex-valued Jakes spatial correlation matrix evaluated on the active grid of
`FrisGeometry`. -/
def gridJakesCorrMatrixC (g : FrisGeometry) :
    Matrix (Fin g.activeElements) (Fin g.activeElements) ℂ :=
  jakesCorrMatrixC g.wavelength g.activeGrid2D

/-- Defining formula for `FrisGeometry.gridJakesCorrMatrixC`. -/
theorem gridJakesCorrMatrixC_def (g : FrisGeometry) :
    g.gridJakesCorrMatrixC = jakesCorrMatrixC g.wavelength g.activeGrid2D := by
  rw [gridJakesCorrMatrixC]

/-- Entrywise evaluation of `FrisGeometry.gridJakesCorrMatrixC`. -/
@[simp]
theorem gridJakesCorrMatrixC_apply (g : FrisGeometry) (a b : Fin g.activeElements) :
    g.gridJakesCorrMatrixC a b = (g.gridJakesCorrMatrix a b : ℂ) := by
  rw [gridJakesCorrMatrixC_def, gridJakesCorrMatrix_def]; rfl

/-- The grid-indexed complex Jakes correlation matrix `g.gridJakesCorrMatrixC` is positive
semidefinite. -/
theorem gridJakesCorrMatrixC_posSemidef (g : FrisGeometry) :
    g.gridJakesCorrMatrixC.PosSemidef :=
  jakesCorrMatrixC_posSemidef g.wavelength_pos g.activeGrid2D

end FrisGeometry

/-! ### 3. End-to-End Signal, Coherent Phase Alignment, and Received SNR -/

/-- Diagonal lossless FRIS phase-shift matrix
$\mathbf{\Psi}_{(\mathcal{P})} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_M})$. -/
def phaseShiftMatrix {M : ℕ} (φ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (fun m ↦ Complex.exp (Complex.I * (φ m : ℂ)))

/-- Defining formula for `phaseShiftMatrix`. -/
theorem phaseShiftMatrix_def {M : ℕ} (φ : Fin M → ℝ) :
    phaseShiftMatrix φ = Matrix.diagonal (fun m ↦ Complex.exp (Complex.I * (φ m : ℂ))) := by
  rw [phaseShiftMatrix]

/-- Diagonal entries of `phaseShiftMatrix`. -/
@[simp]
theorem phaseShiftMatrix_apply_same {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) :
    phaseShiftMatrix φ m m = Complex.exp (Complex.I * (φ m : ℂ)) := by
  rw [phaseShiftMatrix_def]; exact Matrix.diagonal_apply_eq _ m

/-- Off-diagonal entries of `phaseShiftMatrix` vanish. -/
@[simp]
theorem phaseShiftMatrix_apply_of_ne {M : ℕ} (φ : Fin M → ℝ) {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    phaseShiftMatrix φ m₁ m₂ = 0 := by
  rw [phaseShiftMatrix_def]; exact Matrix.diagonal_apply_ne _ h

/-- Lossless reflection property: $\mathbf{\Psi}_{(\mathcal{P})}^{\mathrm{H}}
\mathbf{\Psi}_{(\mathcal{P})} = \mathbf{I}_M$. -/
theorem phaseShiftMatrix_conjTranspose_mul_self {M : ℕ} (φ : Fin M → ℝ) :
    (phaseShiftMatrix φ)ᴴ * phaseShiftMatrix φ = 1 := by
  ext m₁ m₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseShiftMatrix_def,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : m₁ = m₂
  · subst h; simp only [↓reduceIte]
    rw [Finset.sum_eq_single m₁]
    · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have hexp :
          (starRingEnd ℂ) (Complex.I * (φ m₁ : ℂ)) + Complex.I * (φ m₁ : ℂ) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [hexp, Complex.exp_zero]
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (Finset.mem_univ m₁) hmem
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = m₁
    · subst hb; simp [h]
    · simp [hb]

/-- Noiseless cascaded end-to-end channel gain
$\mathbf{h}_{2,i}^{\mathrm{H}} \mathbf{\Psi}_{(\mathcal{P})} \mathbf{G}_{(\mathcal{P})} \mathbf{w}
= \sum_{m=1}^M h_{2,i,m}^* e^{j\phi_m} (\mathbf{G}_{(\mathcal{P})} \mathbf{w})_m$. -/
def effectiveChannel {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) : ℂ :=
  ∑ m : Fin M, star (h2 m) * Complex.exp (Complex.I * (φ m : ℂ)) * (G *ᵥ w) m

/-- Defining formula for `effectiveChannel`. -/
theorem effectiveChannel_def {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h2 φ G w =
      ∑ m : Fin M, star (h2 m) * Complex.exp (Complex.I * (φ m : ℂ)) * (G *ᵥ w) m := by
  rw [effectiveChannel]

/-- Matrix-vector quadratic form identity
`effectiveChannel h2 φ G w = star h2 ⬝ᵥ (phaseShiftMatrix φ *ᵥ (G *ᵥ w))`. -/
theorem effectiveChannel_eq_dotProduct {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h2 φ G w = star h2 ⬝ᵥ (phaseShiftMatrix φ *ᵥ (G *ᵥ w)) := by
  rw [effectiveChannel_def, dotProduct, phaseShiftMatrix_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.star_apply, Matrix.mulVec_diagonal, mul_assoc]

/-- Zero receiver channel yields zero effective channel. -/
@[simp]
theorem effectiveChannel_zero_left {M L : ℕ} (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel 0 φ G w = 0 := by simp [effectiveChannel_def]

/-- Zero transmit beamformer yields zero effective channel. -/
@[simp]
theorem effectiveChannel_zero_right {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) :
    effectiveChannel h2 φ G 0 = 0 := by simp [effectiveChannel_def]

/-- Zero Alice-to-FRIS channel matrix yields zero effective channel. -/
@[simp]
theorem effectiveChannel_zero_mat {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (w : Fin L → ℂ) :
    effectiveChannel h2 φ 0 w = 0 := by simp [effectiveChannel_def]

/-- Received baseband signal
$y_{i,(\mathcal{P})} = \sqrt{P}\,\mathbf{h}_{2,i}^{\mathrm{H}}
\mathbf{\Psi}_{(\mathcal{P})} \mathbf{G}_{(\mathcal{P})} \mathbf{w} x + n_i$. -/
def receivedSignal {M L : ℕ} (P : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (x n : ℂ) : ℂ :=
  Real.sqrt P * effectiveChannel h2 φ G w * x + n

/-- Defining formula for `receivedSignal`. -/
theorem receivedSignal_def {M L : ℕ} (P : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (x n : ℂ) :
    receivedSignal P h2 φ G w x n =
      Real.sqrt P * effectiveChannel h2 φ G w * x + n := by rw [receivedSignal]

/-- Noiseless received signal simplification. -/
@[simp]
theorem receivedSignal_zero_noise {M L : ℕ} (P : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (x : ℂ) :
    receivedSignal P h2 φ G w x 0 = Real.sqrt P * effectiveChannel h2 φ G w * x := by
  simp [receivedSignal_def]

/-- Zero transmit power yields pure additive noise. -/
@[simp]
theorem receivedSignal_zero_power {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (x n : ℂ) :
    receivedSignal 0 h2 φ G w x n = n := by simp [receivedSignal_def]

/-- Zero transmitted symbol yields pure additive noise. -/
@[simp]
theorem receivedSignal_zero_signal {M L : ℕ} (P : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (n : ℂ) :
    receivedSignal P h2 φ G w 0 n = n := by simp [receivedSignal_def]

/-- Instantaneous received SNR
$\gamma_{i,(\mathcal{P})} = \overline{\gamma}_i |\mathbf{h}_{2,i}^{\mathrm{H}}
\mathbf{\Psi}_{(\mathcal{P})} \mathbf{G}_{(\mathcal{P})} \mathbf{w}|^2$. -/
def receivedSNR {M L : ℕ} (avgSNR : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) : ℝ :=
  avgSNR * ‖effectiveChannel h2 φ G w‖ ^ 2

/-- Defining formula for `receivedSNR`. -/
theorem receivedSNR_def {M L : ℕ} (avgSNR : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR avgSNR h2 φ G w = avgSNR * ‖effectiveChannel h2 φ G w‖ ^ 2 := by
  rw [receivedSNR]

/-- Zero average transmit SNR yields zero received SNR. -/
@[simp]
theorem receivedSNR_zero_avgSNR {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR 0 h2 φ G w = 0 := by simp [receivedSNR_def]

/-- Zero receiver channel yields zero received SNR. -/
@[simp]
theorem receivedSNR_zero_left {M L : ℕ} (avgSNR : ℝ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR avgSNR 0 φ G w = 0 := by simp [receivedSNR_def]

/-- Zero transmit beamformer yields zero received SNR. -/
@[simp]
theorem receivedSNR_zero_right {M L : ℕ} (avgSNR : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) :
    receivedSNR avgSNR h2 φ G 0 = 0 := by simp [receivedSNR_def]

/-- Received SNR is nonnegative whenever the average transmit SNR is nonnegative. -/
theorem receivedSNR_nonneg {M L : ℕ} {avgSNR : ℝ} (hsnr : 0 ≤ avgSNR)
    (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    0 ≤ receivedSNR avgSNR h2 φ G w := mul_nonneg hsnr (sq_nonneg _)

/-- Average transmit SNR identification $\overline{\gamma} = P / \sigma^2$ from signal-to-noise
power balance when $\mathbb{E}[|x|^2] = 1$ and $\sigma^2 > 0$. -/
theorem avgSNR_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P σ_sq avgSNR : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq)
    {x n : Ω → ℂ}
    (hx : ∫ ω, ‖x ω‖ ^ 2 ∂μ = 1)
    (hn : ∫ ω, ‖n ω‖ ^ 2 ∂μ = σ_sq)
    (hbal : avgSNR * (∫ ω, ‖n ω‖ ^ 2 ∂μ) = ∫ ω, ‖Real.sqrt P * x ω‖ ^ 2 ∂μ) :
    avgSNR = P / σ_sq := by
  have hsig : ∫ ω, ‖Real.sqrt P * x ω‖ ^ 2 ∂μ = P := by
    have hfun : (fun ω : Ω ↦ ‖Real.sqrt P * x ω‖ ^ 2) = fun ω : Ω ↦ P * ‖x ω‖ ^ 2 := by
      ext ω
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
        Real.sq_sqrt hP]
    rw [hfun, integral_const_mul, hx, mul_one]
  rw [hn, hsig] at hbal
  exact (eq_div_iff hσ.ne').mpr hbal

/-- Ratio of expected received signal power to noise power equals `receivedSNR (P / σ^2)` when
$\mathbb{E}[|x|^2] = 1$ and $\sigma^2 > 0$. -/
theorem receivedSNR_eq_power_ratio {M L : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq)
    {h2 : Fin M → ℂ} {φ : Fin M → ℝ} {G : Matrix (Fin M) (Fin L) ℂ} {w : Fin L → ℂ}
    {x n : Ω → ℂ}
    (hx : ∫ ω, ‖x ω‖ ^ 2 ∂μ = 1)
    (hn : ∫ ω, ‖n ω‖ ^ 2 ∂μ = σ_sq) :
    (∫ ω, ‖Real.sqrt P * effectiveChannel h2 φ G w * x ω‖ ^ 2 ∂μ) /
      (∫ ω, ‖n ω‖ ^ 2 ∂μ) =
    receivedSNR (P / σ_sq) h2 φ G w := by
  have hsig : ∫ ω, ‖Real.sqrt P * effectiveChannel h2 φ G w * x ω‖ ^ 2 ∂μ =
      P * ‖effectiveChannel h2 φ G w‖ ^ 2 := by
    have hfun : (fun ω : Ω ↦ ‖Real.sqrt P * effectiveChannel h2 φ G w * x ω‖ ^ 2) =
        fun ω : Ω ↦ (P * ‖effectiveChannel h2 φ G w‖ ^ 2) * ‖x ω‖ ^ 2 := by
      ext ω
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg P), Real.sq_sqrt hP]
    rw [hfun, integral_const_mul, hx, mul_one]
  rw [hsig, hn, receivedSNR_def]
  field_simp [hσ.ne']

/-- Coherent FRIS phase alignment $\phi_m = -\angle(h_{2,m}^*) - \angle((\mathbf{G}\mathbf{w})_m)$
that co-phases every reflected path toward the target receiver. -/
def alignedPhase {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ)
    (m : Fin M) : ℝ :=
  -Complex.arg (star (h2 m)) - Complex.arg ((G *ᵥ w) m)

/-- Defining formula for `alignedPhase`. -/
theorem alignedPhase_def {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) (m : Fin M) :
    alignedPhase h2 G w m = -Complex.arg (star (h2 m)) - Complex.arg ((G *ᵥ w) m) := by
  rw [alignedPhase]

/-- Entrywise evaluation of `alignedPhase`. -/
@[simp]
theorem alignedPhase_apply {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) (m : Fin M) :
    alignedPhase h2 G w m = -Complex.arg (star (h2 m)) - Complex.arg ((G *ᵥ w) m) :=
  alignedPhase_def h2 G w m

/-- Triangle-inequality upper bound on the cascaded channel amplitude for arbitrary FRIS phase
shifts $\phi$. -/
theorem norm_effectiveChannel_le_sum {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    ‖effectiveChannel h2 φ G w‖ ≤ ∑ m : Fin M, ‖h2 m‖ * ‖(G *ᵥ w) m‖ := by
  rw [effectiveChannel_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_star,
    show Complex.I * (φ m : ℂ) = ((φ m : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Coherent phase alignment renders the effective channel real, nonnegative, and equal to
the coherent sum of path amplitudes. -/
theorem effectiveChannel_aligned_eq_ofReal_sum {M L : ℕ} (h2 : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h2 (alignedPhase h2 G w) G w =
      ((∑ m : Fin M, ‖h2 m‖ * ‖(G *ᵥ w) m‖ : ℝ) : ℂ) := by
  rw [effectiveChannel_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set u : ℂ := star (h2 m)
  set v : ℂ := (G *ᵥ w) m
  have hu : u = (‖u‖ : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have hv : v = (‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I v).symm
  have hexp_sum :
      Complex.exp ((Complex.arg u : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (alignedPhase h2 G w m : ℂ)) *
        Complex.exp ((Complex.arg v : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hzero :
        (Complex.arg u : ℂ) * Complex.I + Complex.I * (alignedPhase h2 G w m : ℂ) +
          (Complex.arg v : ℂ) * Complex.I = 0 := by
      simp only [alignedPhase_apply, Complex.ofReal_sub, Complex.ofReal_neg]
      change (Complex.arg u : ℂ) * Complex.I +
        Complex.I * (-(Complex.arg u : ℂ) - (Complex.arg v : ℂ)) +
        (Complex.arg v : ℂ) * Complex.I = 0
      ring
    rw [hzero, Complex.exp_zero]
  calc u * Complex.exp (Complex.I * (alignedPhase h2 G w m : ℂ)) * v
      = ((‖u‖ : ℂ) * (‖v‖ : ℂ)) *
          (Complex.exp ((Complex.arg u : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (alignedPhase h2 G w m : ℂ)) *
            Complex.exp ((Complex.arg v : ℂ) * Complex.I)) := by
        conv_lhs => rw [hu, hv]
        ring
    _ = ((‖h2 m‖ * ‖(G *ᵥ w) m‖ : ℝ) : ℂ) := by
        rw [hexp_sum, mul_one, Complex.ofReal_mul]; simp [u, v]

/-- Coherent phase alignment achieves the exact triangle-inequality maximum of the cascaded
channel amplitude. -/
theorem norm_effectiveChannel_eq_sum_of_aligned {M L : ℕ} (h2 : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    ‖effectiveChannel h2 (alignedPhase h2 G w) G w‖ =
      ∑ m : Fin M, ‖h2 m‖ * ‖(G *ᵥ w) m‖ := by
  rw [effectiveChannel_aligned_eq_ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **Global phase-alignment optimality**: for any nonnegative average SNR and any phase vector
$\phi$, the received SNR is maximized by `alignedPhase h2 G w`. -/
theorem receivedSNR_le_aligned {M L : ℕ} {avgSNR : ℝ} (hsnr : 0 ≤ avgSNR)
    (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR avgSNR h2 φ G w ≤ receivedSNR avgSNR h2 (alignedPhase h2 G w) G w := by
  rw [receivedSNR_def, receivedSNR_def, norm_effectiveChannel_eq_sum_of_aligned]
  refine mul_le_mul_of_nonneg_left ?_ hsnr
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_effectiveChannel_le_sum h2 φ G w) 2

/-! ### 4. Proper Complex Gaussian Rayleigh Channel Laws -/

/-- Correlated Rayleigh fading channel distribution
$\mathcal{C}\mathcal{N}(\mathbf{0}_M, A_p \beta \mathbf{R}_{(\mathcal{P})})$ on $\mathbb{C}^M$. -/
def rayleighChannelLaw {M : ℕ} (unitArea pathLoss wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) : Measure (Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    (((unitArea * pathLoss : ℝ) : ℂ) • jakesCorrMatrixC wavelength pos)

/-- Defining formula for `rayleighChannelLaw`. -/
theorem rayleighChannelLaw_def {M : ℕ} (unitArea pathLoss wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    rayleighChannelLaw unitArea pathLoss wavelength pos =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (((unitArea * pathLoss : ℝ) : ℂ) • jakesCorrMatrixC wavelength pos) := by
  rw [rayleighChannelLaw]

/-- `rayleighChannelLaw` is a probability measure for all parameters. -/
instance isProbabilityMeasure_rayleighChannelLaw {M : ℕ} (unitArea pathLoss wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (rayleighChannelLaw unitArea pathLoss wavelength pos) := by
  rw [rayleighChannelLaw_def]; infer_instance

/-- The Bochner mean of `rayleighChannelLaw` vanishes identically. -/
@[simp]
theorem integral_id_rayleighChannelLaw {M : ℕ} (unitArea pathLoss wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) :
    ∫ h, h ∂rayleighChannelLaw unitArea pathLoss wavelength pos = 0 := by
  rw [rayleighChannelLaw_def, TauCeti.Probability.integral_id_properComplexGaussianMeasure]

private lemma linearFunctional_cov_eq {M : ℕ} (unitArea pathLoss wavelength : ℝ)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ) :
    (Matrix.of fun (_ : Fin 1) m ↦ v m) *
      (((unitArea * pathLoss : ℝ) : ℂ) • jakesCorrMatrixC wavelength pos) *
      (Matrix.of fun (_ : Fin 1) m ↦ v m)ᴴ =
    Matrix.of fun _ _ : Fin 1 ↦
      ((unitArea * pathLoss : ℝ) : ℂ) *
        (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply]
  have hsymm (m k : Fin M) :
      jakesCorrMatrixC wavelength pos m k = jakesCorrMatrixC wavelength pos k m := by
    simp [jakesCorrMatrixC_apply, jakesCorrMatrix_apply, dist_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hsymm m k]; ring

/-- Pushforward of `rayleighChannelLaw` under a complex linear functional $h \mapsto \sum_m v_m h_m$
(represented as a 1-coordinate vector) is a centered 1D proper complex Gaussian with variance
$A_p \beta \, \mathbf{v}^{\mathrm{H}} \mathbf{R}_{(\mathcal{P})} \mathbf{v}$. -/
theorem map_linearFunctional_rayleighChannelLaw {M : ℕ} {unitArea pathLoss wavelength : ℝ}
    (ha : 0 < unitArea) (hb : 0 < pathLoss) (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ) :
    (rayleighChannelLaw unitArea pathLoss wavelength pos).map
        (fun h (_ : Fin 1) ↦ ∑ m : Fin M, v m * h m) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦
          ((unitArea * pathLoss : ℝ) : ℂ) *
            (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v))) := by
  let L : Matrix (Fin 1) (Fin M) ℂ := Matrix.of fun _ m ↦ v m
  have hC : (((unitArea * pathLoss : ℝ) : ℂ) • jakesCorrMatrixC wavelength pos).PosSemidef :=
    channelCov_posSemidef (mul_pos ha hb).le hw pos
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hC L 0
  have hfun : (fun z : Fin M → ℂ ↦ L *ᵥ z + 0) =
      (fun h (_ : Fin 1) ↦ ∑ m : Fin M, v m * h m) := by
    ext z i; simp [L, Matrix.mulVec, dotProduct]
  rw [rayleighChannelLaw_def, ← hfun, haff, Matrix.mulVec_zero, add_zero,
    linearFunctional_cov_eq]

/-- Scalar complex-valued pushforward of `rayleighChannelLaw` under $h \mapsto \sum_m v_m h_m$. -/
theorem map_sum_mul_rayleighChannelLaw {M : ℕ} {unitArea pathLoss wavelength : ℝ}
    (ha : 0 < unitArea) (hb : 0 < pathLoss) (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ) :
    (rayleighChannelLaw unitArea pathLoss wavelength pos).map
        (fun h : Fin M → ℂ ↦ ∑ m : Fin M, v m * h m) =
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦
          ((unitArea * pathLoss : ℝ) : ℂ) *
            (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)))).map
        (fun y : Fin 1 → ℂ ↦ y 0) := by
  rw [← map_linearFunctional_rayleighChannelLaw ha hb hw pos v,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma quadForm_jakes_im_eq_zero {M : ℕ} {wavelength : ℝ}
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ) :
    (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)).im = 0 :=
  RCLike.conj_eq_iff_im.mp
    ((jakesCorrMatrixC_isHermitian wavelength pos).star_dotProduct_mulVec_comm v v)

private lemma quadForm_jakes_re_pos {M : ℕ} {wavelength : ℝ} (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ)
    (hv : star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v) ≠ 0) :
    0 < (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)).re := by
  have hnn := (jakesCorrMatrixC_posSemidef hw pos).dotProduct_mulVec_nonneg v
  rw [RCLike.nonneg_iff] at hnn
  rcases eq_or_lt_of_le hnn.1 with heq | hpos
  · exfalso; exact hv (Complex.ext heq.symm (quadForm_jakes_im_eq_zero pos v))
  · exact hpos

/-- Squared-modulus exponential law of a linear functional of `rayleighChannelLaw`:
$\|\sum_m v_m h_m\|^2$ has the exponential distribution with mean
$A_p \beta \, \mathrm{Re}(\mathbf{v}^{\mathrm{H}} \mathbf{R}_{(\mathcal{P})} \mathbf{v})$. -/
theorem map_norm_sq_sum_mul_rayleighChannelLaw {M : ℕ} {unitArea pathLoss wavelength : ℝ}
    (ha : 0 < unitArea) (hb : 0 < pathLoss) (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ) :
    (rayleighChannelLaw unitArea pathLoss wavelength pos).map
        (fun h : Fin M → ℂ ↦ ‖∑ m : Fin M, v m * h m‖ ^ 2) =
      (ProbabilityTheory.expMeasure 1).map
        (fun x : ℝ ↦
          ((unitArea * pathLoss) *
            (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)).re) * x) := by
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ :=
    Matrix.of fun _ _ : Fin 1 ↦
      ((unitArea * pathLoss : ℝ) : ℂ) *
        (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v))
  have hC₁ : C₁.PosSemidef := by
    have hC : (((unitArea * pathLoss : ℝ) : ℂ) • jakesCorrMatrixC wavelength pos).PosSemidef :=
      channelCov_posSemidef (mul_pos ha hb).le hw pos
    rw [show C₁ = _ from (linearFunctional_cov_eq unitArea pathLoss wavelength pos v).symm]
    exact hC.mul_mul_conjTranspose_same _
  have h1 := congrArg (fun ν : Measure (Fin 1 → ℂ) ↦ ν.map (fun y : Fin 1 → ℂ ↦ ‖y 0‖ ^ 2))
    (map_linearFunctional_rayleighChannelLaw ha hb hw pos v)
  have hcomp :
      ((fun y : Fin 1 → ℂ ↦ ‖y 0‖ ^ 2) ∘ fun h (_ : Fin 1) ↦ ∑ m : Fin M, v m * h m) =
        fun h : Fin M → ℂ ↦ ‖∑ m : Fin M, v m * h m‖ ^ 2 := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp] at h1
  have h2 := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC₁ 0
  simp only [Pi.zero_apply, sub_zero, C₁, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2
  exact h1.trans h2

/-- When the Hermitian quadratic form $\mathbf{v}^{\mathrm{H}} \mathbf{R}_{(\mathcal{P})}
\mathbf{v}$ is nonzero, the pushed-forward 1D covariance matrix is positive definite. -/
theorem linearFunctional_cov_posDef {M : ℕ} {unitArea pathLoss wavelength : ℝ}
    (ha : 0 < unitArea) (hb : 0 < pathLoss) (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ)
    (hv : star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v) ≠ 0) :
    (Matrix.of fun _ _ : Fin 1 ↦
      ((unitArea * pathLoss : ℝ) : ℂ) *
        (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v))).PosDef := by
  have hq_im : (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)).im = 0 :=
    quadForm_jakes_im_eq_zero pos v
  have hq_re : 0 < (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)).re :=
    quadForm_jakes_re_pos hw pos v hv
  let σ2 : ℝ := (unitArea * pathLoss) * (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v)).re
  have hσ2 : 0 < σ2 := mul_pos (mul_pos ha hb) hq_re
  have hC₁_eq :
      (Matrix.of fun _ _ : Fin 1 ↦
        ((unitArea * pathLoss : ℝ) : ℂ) *
          (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v))) =
      Matrix.of fun _ _ : Fin 1 ↦ (σ2 : ℂ) := by
    ext i j
    simp only [Matrix.of_apply, σ2, Complex.ofReal_mul]
    congr 1
    exact Complex.ext rfl hq_im
  rw [hC₁_eq]
  have hH : (Matrix.of fun _ _ : Fin 1 ↦ (σ2 : ℂ)).IsHermitian := by ext i j; simp
  refine .of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := by intro h0; apply hx; ext i; fin_cases i; exact h0
  have hquad : star x ⬝ᵥ ((Matrix.of fun _ _ : Fin 1 ↦ (σ2 : ℂ)) *ᵥ x) =
      ((σ2 * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Pi.star_apply,
      Complex.ofReal_mul, Complex.ofReal_pow]
    have hconj : star (x 0) * x 0 = ((‖x 0‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    calc star (x 0) * ((σ2 : ℂ) * x 0)
        = (σ2 : ℂ) * (star (x 0) * x 0) := by ring
      _ = (σ2 : ℂ) * (‖x 0‖ : ℂ) ^ 2 := by rw [hconj]
  rw [hquad]
  exact RCLike.ofReal_pos.mpr (mul_pos hσ2 (sq_pos_of_pos (norm_pos_iff.mpr hx0)))

/-- **Non-degeneracy of the pushed-forward 1D Gaussian law**: whenever
$\mathbf{v}^{\mathrm{H}} \mathbf{R}_{(\mathcal{P})} \mathbf{v} \neq 0$, the distribution of
$\sum_m v_m h_m$ under `rayleighChannelLaw` is not a Dirac point mass at any $c \in \mathbb{C}$. -/
theorem map_sum_mul_rayleighChannelLaw_ne_dirac {M : ℕ} {unitArea pathLoss wavelength : ℝ}
    (ha : 0 < unitArea) (hb : 0 < pathLoss) (hw : 0 < wavelength)
    (pos : Fin M → EuclideanSpace ℝ (Fin 2)) (v : Fin M → ℂ)
    (hv : star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v) ≠ 0) (c : ℂ) :
    (rayleighChannelLaw unitArea pathLoss wavelength pos).map
        (fun h : Fin M → ℂ ↦ ∑ m : Fin M, v m * h m) ≠ Measure.dirac c := by
  intro hdir
  let μ := rayleighChannelLaw unitArea pathLoss wavelength pos
  let f : (Fin M → ℂ) → ℂ := fun h ↦ ∑ m : Fin M, v m * h m
  have hf_meas : Measurable f := by fun_prop
  have hcoord_int (m : Fin M) : Integrable (fun h : Fin M → ℂ ↦ h m) μ :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ m 2 (by simp)).integrable
      one_le_two
  have hmean_eq : ∫ z : ℂ, z ∂(μ.map f) = 0 := by
    change ∫ z : ℂ, id z ∂(μ.map f) = 0
    rw [integral_map hf_meas.aemeasurable aestronglyMeasurable_id]
    dsimp only [id_eq, f]
    rw [integral_sum_finset Finset.univ fun m _ ↦ (hcoord_int m).const_mul (v m)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_const_mul]
    have hproj : ∫ h : Fin M → ℂ, h m ∂μ = (∫ h : Fin M → ℂ, h ∂μ) m := by
      have hid : Integrable id μ := by
        have hfun : (id : (Fin M → ℂ) → Fin M → ℂ) =
            fun h ↦ ∑ k : Fin M, ContinuousLinearMap.single ℝ (fun _ : Fin M ↦ ℂ) k (h k) := by
          ext h k; simp [Finset.sum_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
        rw [hfun]
        exact integrable_sum_finset Finset.univ fun k _ ↦
          (ContinuousLinearMap.single ℝ (fun _ : Fin M ↦ ℂ) k).integrable_comp (hcoord_int k)
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℂ) m).integral_comp_comm hid
    rw [hproj, integral_id_rayleighChannelLaw, Pi.zero_apply, mul_zero]
  have hc0 : c = 0 := by
    have h1 := congrArg (fun ν : Measure ℂ ↦ ∫ z : ℂ, z ∂ν) hdir
    rw [hmean_eq, integral_dirac] at h1; exact h1.symm
  subst hc0
  have hsq_dir : ∫ z : ℂ, ‖z‖ ^ 2 ∂(μ.map f) = 0 := by rw [hdir, integral_dirac]; simp
  have hsq_map : ∫ z : ℂ, ‖z‖ ^ 2 ∂(μ.map f) = ∫ h : Fin M → ℂ, ‖f h‖ ^ 2 ∂μ :=
    integral_map hf_meas.aemeasurable (by fun_prop)
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ :=
    Matrix.of fun _ _ : Fin 1 ↦
      ((unitArea * pathLoss : ℝ) : ℂ) *
        (star v ⬝ᵥ (jakesCorrMatrixC wavelength pos *ᵥ v))
  have hC₁ : C₁.PosSemidef := (linearFunctional_cov_posDef ha hb hw pos v hv).posSemidef
  have hsq_pos : 0 < ∫ h : Fin M → ℂ, ‖f h‖ ^ 2 ∂μ := by
    have h1 := congrArg (fun ν : Measure (Fin 1 → ℂ) ↦ ∫ y : Fin 1 → ℂ, ‖y 0‖ ^ 2 ∂ν)
      (map_linearFunctional_rayleighChannelLaw ha hb hw pos v)
    have hmeas1 : AEMeasurable (fun h (_ : Fin 1) ↦ ∑ m : Fin M, v m * h m) μ :=
      (Measurable.of_eval fun _ ↦ hf_meas).aemeasurable
    have hmeas2 : AEStronglyMeasurable (fun y : Fin 1 → ℂ ↦ ‖y 0‖ ^ 2)
        (μ.map (fun h (_ : Fin 1) ↦ ∑ m : Fin M, v m * h m)) :=
      (by fun_prop : Continuous fun y : Fin 1 → ℂ ↦ ‖y 0‖ ^ 2).aestronglyMeasurable
    rw [integral_map hmeas1 hmeas2] at h1
    have h2 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      0 hC₁ 0
    simp only [Pi.zero_apply, sub_zero] at h2
    rw [h1, h2]
    dsimp only [C₁]
    simp only [Matrix.of_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_pos (mul_pos ha hb) (quadForm_jakes_re_pos hw pos v hv)
  linarith [hsq_dir.symm.trans hsq_map]

/-- Universal non-degeneracy witness: on any `FrisGeometry`, the first unit coordinate vector
yields unit Jakes quadratic form $\mathbf{e}_0^{\mathrm{H}} \mathbf{R}_{(\mathcal{P})}
\mathbf{e}_0 = 1 \neq 0$. -/
theorem exists_linearFunctional_nondegenerate (g : FrisGeometry)
    (pos : Fin g.activeElements → EuclideanSpace ℝ (Fin 2)) :
    ∃ v : Fin g.activeElements → ℂ,
      star v ⬝ᵥ (jakesCorrMatrixC g.wavelength pos *ᵥ v) = 1 := by
  let m₀ : Fin g.activeElements := ⟨0, g.activeElements_pos⟩
  refine ⟨Pi.single m₀ 1, ?_⟩
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-! ### 5. Concrete Section V Parameter Instantiation -/

/-- Concrete FRIS geometry from the numerical evaluation setup: $48 \times 48$ preset positions
($N = 2304$), $4 \times 4$ active elements ($M = 16$), $L = 4$ transmit antennas, carrier
wavelength $\lambda = 0.125\,\mathrm{m}$ ($2.4\,\mathrm{GHz}$), and element spacing
$d_{\mathrm{H}} = d_{\mathrm{V}} = \lambda / 3$. -/
def sectionVFrisGeometry : FrisGeometry :=
  { nv := 48, nh := 48, mv := 4, mh := 4, antCount := 4,
    dh := 0.125 / 3, dv := 0.125 / 3, wavelength := 0.125,
    nv_pos := by norm_num, nh_pos := by norm_num, mv_pos := by norm_num, mh_pos := by norm_num,
    antCount_pos := by norm_num, dh_pos := by norm_num, dv_pos := by norm_num,
    wavelength_pos := by norm_num, mv_dvd := by norm_num, mh_dvd := by norm_num }

/-- Defining formula for `sectionVFrisGeometry`. -/
theorem sectionVFrisGeometry_def :
    sectionVFrisGeometry =
      { nv := 48, nh := 48, mv := 4, mh := 4, antCount := 4,
        dh := 0.125 / 3, dv := 0.125 / 3, wavelength := 0.125,
        nv_pos := by norm_num, nh_pos := by norm_num, mv_pos := by norm_num, mh_pos := by norm_num,
        antCount_pos := by norm_num, dh_pos := by norm_num, dv_pos := by norm_num,
        wavelength_pos := by norm_num, mv_dvd := by norm_num, mh_dvd := by norm_num } := by
  rw [sectionVFrisGeometry]

@[simp] theorem sectionVFrisGeometry_nv : sectionVFrisGeometry.nv = 48 := by
  rw [sectionVFrisGeometry]
@[simp] theorem sectionVFrisGeometry_nh : sectionVFrisGeometry.nh = 48 := by
  rw [sectionVFrisGeometry]
@[simp] theorem sectionVFrisGeometry_mv : sectionVFrisGeometry.mv = 4 := by
  rw [sectionVFrisGeometry]
@[simp] theorem sectionVFrisGeometry_mh : sectionVFrisGeometry.mh = 4 := by
  rw [sectionVFrisGeometry]
@[simp] theorem sectionVFrisGeometry_antCount : sectionVFrisGeometry.antCount = 4 := by
  rw [sectionVFrisGeometry]
@[simp] theorem sectionVFrisGeometry_dh : sectionVFrisGeometry.dh = 0.125 / 3 := by
  rw [sectionVFrisGeometry]
@[simp] theorem sectionVFrisGeometry_dv : sectionVFrisGeometry.dv = 0.125 / 3 := by
  rw [sectionVFrisGeometry]
@[simp] theorem sectionVFrisGeometry_wavelength : sectionVFrisGeometry.wavelength = 0.125 := by
  rw [sectionVFrisGeometry]

/-- Total candidate count $N = 2304$ for `sectionVFrisGeometry`. -/
theorem sectionVFrisGeometry_totalCandidates : sectionVFrisGeometry.totalCandidates = 2304 := by
  norm_num [FrisGeometry.totalCandidates_def]

/-- Active fluid element count $M = 16$ for `sectionVFrisGeometry`. -/
theorem sectionVFrisGeometry_activeElements : sectionVFrisGeometry.activeElements = 16 := by
  norm_num [FrisGeometry.activeElements_def]

/-- Total physical aperture area $A_T = 4\,\mathrm{m}^2$ ($2\,\mathrm{m} \times 2\,\mathrm{m}$)
for `sectionVFrisGeometry`. -/
theorem sectionVFrisGeometry_totalArea : sectionVFrisGeometry.totalArea = 4 := by
  norm_num [FrisGeometry.totalArea_def, FrisGeometry.unitArea_def,
    FrisGeometry.totalCandidates_def]

/-- Concrete active element configuration on `sectionVFrisGeometry`. -/
def sectionVActiveConfig : ActiveConfig sectionVFrisGeometry :=
  sectionVFrisGeometry.defaultActiveConfig

/-- Defining formula for `sectionVActiveConfig`. -/
theorem sectionVActiveConfig_def :
    sectionVActiveConfig = sectionVFrisGeometry.defaultActiveConfig := by
  rw [sectionVActiveConfig]

/-- Concrete FRIS-to-receiver channel realization on `sectionVFrisGeometry`. -/
def sectionVChannelH2 : Fin sectionVFrisGeometry.activeElements → ℂ := fun _ ↦ 1

/-- Defining formula for `sectionVChannelH2`. -/
theorem sectionVChannelH2_def :
    sectionVChannelH2 = fun _ : Fin sectionVFrisGeometry.activeElements ↦ (1 : ℂ) := by
  funext m; rw [sectionVChannelH2]

/-- Entrywise evaluation of `sectionVChannelH2`. -/
@[simp] theorem sectionVChannelH2_apply (m : Fin sectionVFrisGeometry.activeElements) :
    sectionVChannelH2 m = 1 := by rw [sectionVChannelH2]

/-- Concrete transmitter-to-FRIS channel matrix on `sectionVFrisGeometry`. -/
def sectionVChannelG :
    Matrix (Fin sectionVFrisGeometry.activeElements) (Fin sectionVFrisGeometry.antCount) ℂ :=
  fun _ _ ↦ 1

/-- Defining formula for `sectionVChannelG`. -/
theorem sectionVChannelG_def :
    sectionVChannelG =
      fun (_ : Fin sectionVFrisGeometry.activeElements) (_ : Fin sectionVFrisGeometry.antCount) ↦
        (1 : ℂ) := by
  funext m l; rw [sectionVChannelG]

/-- Entrywise evaluation of `sectionVChannelG`. -/
@[simp] theorem sectionVChannelG_apply (m : Fin sectionVFrisGeometry.activeElements)
    (l : Fin sectionVFrisGeometry.antCount) : sectionVChannelG m l = 1 := by
  rw [sectionVChannelG]

/-- Concrete unit-norm transmit beamforming vector $\mathbf{w} = \mathbf{1}_4 / 2$ on
`sectionVFrisGeometry`. -/
def sectionVBeamformer : Fin sectionVFrisGeometry.antCount → ℂ := fun _ ↦ (1 / 2 : ℂ)

/-- Defining formula for `sectionVBeamformer`. -/
theorem sectionVBeamformer_def :
    sectionVBeamformer = fun _ : Fin sectionVFrisGeometry.antCount ↦ (1 / 2 : ℂ) := by
  funext l; rw [sectionVBeamformer]

/-- Entrywise evaluation of `sectionVBeamformer`. -/
@[simp] theorem sectionVBeamformer_apply (l : Fin sectionVFrisGeometry.antCount) :
    sectionVBeamformer l = (1 / 2 : ℂ) := by rw [sectionVBeamformer]

/-- Concrete average transmit SNR $\overline{\gamma} = 10$ ($10\,\mathrm{dB}$). -/
def sectionVAvgSNR : ℝ := 10

/-- Defining formula for `sectionVAvgSNR`. -/
theorem sectionVAvgSNR_def : sectionVAvgSNR = 10 := by rw [sectionVAvgSNR]

/-- Exact coherently aligned received SNR on the concrete numerical benchmark configuration. -/
theorem sectionV_receivedSNR_eq :
    receivedSNR sectionVAvgSNR sectionVChannelH2
      (alignedPhase sectionVChannelH2 sectionVChannelG sectionVBeamformer)
      sectionVChannelG sectionVBeamformer = 10240 := by
  rw [receivedSNR_def, norm_effectiveChannel_eq_sum_of_aligned, sectionVAvgSNR_def]
  have hmulVec (m : Fin sectionVFrisGeometry.activeElements) :
      (sectionVChannelG *ᵥ sectionVBeamformer) m = 2 := by
    simp only [Matrix.mulVec, dotProduct, sectionVChannelG_apply, sectionVBeamformer_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, sectionVFrisGeometry_antCount]
    norm_num
  have hsum :
      (∑ m : Fin sectionVFrisGeometry.activeElements,
        ‖sectionVChannelH2 m‖ * ‖(sectionVChannelG *ᵥ sectionVBeamformer) m‖) = 32 := by
    simp only [sectionVChannelH2_apply, norm_one, one_mul, hmulVec, Complex.norm_ofNat,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, sectionVFrisGeometry_activeElements]
    norm_num
  rw [hsum]; norm_num

/-- Strict positivity of the received SNR on the concrete numerical benchmark configuration. -/
theorem sectionV_receivedSNR_pos :
    0 < receivedSNR sectionVAvgSNR sectionVChannelH2
      (alignedPhase sectionVChannelH2 sectionVChannelG sectionVBeamformer)
      sectionVChannelG sectionVBeamformer := by
  rw [sectionV_receivedSNR_eq]; norm_num

/-- Non-degeneracy of the Rayleigh channel pushforward on `sectionVFrisGeometry` with path-loss
factor $\beta = 10^{-4}$ ($-40\,\mathrm{dB}$) and active positions
`sectionVActiveConfig.activePos`. -/
theorem sectionV_linearFunctional_cov_posDef :
    ∃ v : Fin sectionVFrisGeometry.activeElements → ℂ,
      (Matrix.of fun _ _ : Fin 1 ↦
        ((sectionVFrisGeometry.unitArea * (1 / 10000 : ℝ) : ℝ) : ℂ) *
          (star v ⬝ᵥ (jakesCorrMatrixC sectionVFrisGeometry.wavelength
            sectionVActiveConfig.activePos *ᵥ v))).PosDef := by
  obtain ⟨v, hv⟩ := exists_linearFunctional_nondegenerate sectionVFrisGeometry
    sectionVActiveConfig.activePos
  refine ⟨v, linearFunctional_cov_posDef sectionVFrisGeometry.unitArea_pos (by norm_num)
    sectionVFrisGeometry.wavelength_pos sectionVActiveConfig.activePos v ?_⟩
  rw [hv]; exact one_ne_zero

end Papers.arxiv_2511_18675
