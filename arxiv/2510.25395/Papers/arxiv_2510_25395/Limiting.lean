module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Nathaniel Morgan, Dmitri
   Kuzmin, Jacob Moore, "A structure-preserving Lagrangian discontinuous Galerkin method using
   flux and slope limiting", arXiv:2510.25395, https://arxiv.org/abs/2510.25395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.FluxCorrectedTransport
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.SlopeLimiter
public import Papers.arxiv_2510_25395.Discretization
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Flux-Corrected Transport, Flux Limiting, and Slope Limiting

Formalizes Sections 5.2, 5.3, and 5.4 of Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, and
Jacob Moore, *A structure-preserving Lagrangian discontinuous Galerkin method using flux and
slope limiting* (`arXiv:2510.25395`, 2025):

- Low-order and high-order temporal average velocities and normals (`hoTemporalAvgVel`,
  `hoTemporalAvgNormal`, eqs. `(15)`–`(16)`), nodal antidiffusive fluxes
  (`nodalAntidiffusiveFlux`), linking of high- and low-order element averages
  (`fvCellAvg_high_eq_low_add_antidiffusive`), nodal flux conservation
  (`nodalAntidiffusiveFlux_sum_eq_zero`), and the flux-corrected cell-average update
  (`fctCellAvgUpdate`, eq. `(17)`).
- Elemental and nodal Zalesak correction factors computed from specific volume
  (`zalesakSpecVolElemFactor`, `zalesakSpecVolNodalFactor`, eqs. `(18)`–`(21)`), global
  non-negativity and positivity preservation (`fctCellAvgUpdate_specVol_nonneg`,
  `fctCellAvgUpdate_specVol_pos`), and equivalence with the limited mesh velocity
  (`limitedMeshVelocity`, eq. `(22)`, `fctCellAvgUpdate_specVol_eq_limitedMeshVelocity`).
- Conservative clip-and-scale slope limiting (`nodalFluctuation`, `clipAndScaleSpecVolFactor`,
  `clipAndScaleStateUpdate`, eqs. `(23)`–`(27)`), local bound preservation on specific volume
  (`clipAndScaleStateUpdate_specVol_mem_Icc`), and cell-average conservation
  (`clipAndScaleStateUpdate_weighted_avg`).

## Main declarations

- `Papers.arxiv_2510_25395.nodalAntidiffusiveFlux`: nodal antidiffusive flux $\mathbb{H}_{cp}^B$.
- `Papers.arxiv_2510_25395.fvCellAvg_high_eq_low_add_antidiffusive`: exact decomposition
  $m_c \bar{\mathbb{U}}_{h,c}^H = m_c \bar{\mathbb{U}}_{h,c}^L + \Delta t \sum_p \mathbb{H}_{cp}^B$.
- `Papers.arxiv_2510_25395.fctCellAvgUpdate`: flux-corrected cell-average update (eq. `(17)`).
- `Papers.arxiv_2510_25395.fctCellAvgUpdate_global_conservation`: discrete global conservation
  of mass-weighted conserved states across all components.
- `Papers.arxiv_2510_25395.fctCellAvgUpdate_specVol_nonneg`: non-negativity preservation for
  element-averaged specific volume.
- `Papers.arxiv_2510_25395.fctCellAvgUpdate_specVol_eq_limitedMeshVelocity`: equivalence between
  the FCT specific-volume update and moving nodes with $\mathbf{u}_{p,\mathrm{lim}}$ (eq. `(22)`).
- `Papers.arxiv_2510_25395.clipAndScaleStateUpdate_specVol_mem_Icc`: local bound preservation
  for clip-and-scale slope limiting.
- `Papers.arxiv_2510_25395.literalSlopeBounds_violates_Icc`: counterexample showing that the
  literal bounds printed in `\label{eq:locbounds}` fail to preserve $[u^{\min}, u^{\max}]$.

## Source correspondence

- `lanl_paper_new.tex`: Section 5.2, Section 5.3 (`\label{eq:zal1}`–`\label{eq:zal4}`), and
  Section 5.4.

## Formalization Notes

- Equation `\label{eq:locbounds}` (`lanl_paper_new.tex:457`) prints the local specific-volume
  bounds as $\gamma_{c,j}(\mathbb{U}_{c,j}^{\min}|_{1/\varrho} - \mathbb{U}_j|_{1/\varrho})$ and
  $\gamma_{c,j}(\mathbb{U}_{c,j}^{\max}|_{1/\varrho} - \mathbb{U}_j|_{1/\varrho})$ with
  $\gamma_{c,j} = m_{c,j}/\Delta t$ instead of the cell-average-centered fluctuation bounds
  $m_{c,j}(\mathbb{U}_{c,j}^{\min}|_{1/\varrho} - \bar{\mathbb{U}}_{h,c}|_{1/\varrho})$ and
  $m_{c,j}(\mathbb{U}_{c,j}^{\max}|_{1/\varrho} - \bar{\mathbb{U}}_{h,c}|_{1/\varrho})$.
  `literalSlopeBounds_violates_Icc` exhibits a two-node cell with $\Delta t = 1/2$ where the
  printed formula produces $u_0^* = 3 \notin [3/2, 5/2]$ and $u_1^* = 1 \notin [3/2, 5/2]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_25395

open NumericalAnalysis.DiscontinuousGalerkin

private lemma sum_smul_const {d : ℕ} {ι : Type*} (s : Finset ι) (mass : ι → ℝ)
    (u : ConservedState d) :
    (∑ j ∈ s, mass j) • u = ∑ j ∈ s, mass j • u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [add_smul, ih]

section FluxCorrectedTransport

/-- High-order temporal average nodal velocity
$\mathbf{u}_p^H = \frac{1}{2}(\mathbf{u}_p^{n+1} + \mathbf{u}_p^n)$
(Section 5.2, eq. `\label{eq:fctho}`). -/
@[expose] def hoTemporalAvgVel {d : ℕ} (uOld uNew : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (uOld k + uNew k) / 2

@[simp]
theorem hoTemporalAvgVel_def {d : ℕ} (uOld uNew : Fin d → ℝ) :
    hoTemporalAvgVel uOld uNew = fun k ↦ (uOld k + uNew k) / 2 :=
  rfl

@[simp]
theorem hoTemporalAvgVel_apply {d : ℕ} (uOld uNew : Fin d → ℝ) (k : Fin d) :
    hoTemporalAvgVel uOld uNew k = (uOld k + uNew k) / 2 :=
  rfl

theorem hoTemporalAvgVel_self {d : ℕ} (u : Fin d → ℝ) :
    hoTemporalAvgVel u u = u := by
  funext k
  simp [hoTemporalAvgVel_apply]

/-- High-order temporal average subface normal
$\mathbf{n}_{cps_f}^H = \frac{1}{2}(\mathbf{n}_{cps_f}^{n+1} + \mathbf{n}_{cps_f}^n)$
(Section 5.2, eq. `\label{eq:fctho}`). -/
@[expose] def hoTemporalAvgNormal {d : ℕ} (nOld nNew : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (nOld k + nNew k) / 2

theorem hoTemporalAvgNormal_def {d : ℕ} (nOld nNew : Fin d → ℝ) :
    hoTemporalAvgNormal nOld nNew = fun k ↦ (nOld k + nNew k) / 2 :=
  rfl

@[simp]
theorem hoTemporalAvgNormal_apply {d : ℕ} (nOld nNew : Fin d → ℝ) (k : Fin d) :
    hoTemporalAvgNormal nOld nNew k = (nOld k + nNew k) / 2 :=
  rfl

theorem hoTemporalAvgNormal_self {d : ℕ} (n : Fin d → ℝ) :
    hoTemporalAvgNormal n n = n := by
  funext k
  simp [hoTemporalAvgNormal_apply]

/-- Nodal antidiffusive flux
$\mathbb{H}_{cp}^B = \sum_{s_f \in \mathcal{SF}(c,p)} a_{cps_f}
(\mathbb{H}_{cps_f}^L \cdot \mathbf{n}_{cps_f}^L -
\mathbb{H}_{cps_f}^H \cdot \mathbf{n}_{cps_f}^H)$
(Section 5.2, line 373). -/
@[expose] def nodalAntidiffusiveFlux {d : ℕ} {SF : Type*} (subfaces : Finset SF)
    (area : SF → ℝ) (fluxLow fluxHigh : SF → ConservedState d) : ConservedState d :=
  ∑ sf ∈ subfaces, area sf • (fluxLow sf - fluxHigh sf)

@[simp]
theorem nodalAntidiffusiveFlux_def {d : ℕ} {SF : Type*} (subfaces : Finset SF)
    (area : SF → ℝ) (fluxLow fluxHigh : SF → ConservedState d) :
    nodalAntidiffusiveFlux subfaces area fluxLow fluxHigh =
      ∑ sf ∈ subfaces, area sf • (fluxLow sf - fluxHigh sf) :=
  rfl

/-- Linking identity between low-order and high-order element averages (Section 5.2, line 369):
$m_c \bar{\mathbb{U}}_{h,c}^H = m_c \bar{\mathbb{U}}_{h,c}^L +
\Delta t \sum_{p \in \mathcal{P}(c)} \mathbb{H}_{cp}^B$. -/
theorem fvCellAvg_high_eq_low_add_antidiffusive {d : ℕ} {P SF : Type*}
    (nodes : Finset P) (subfaces : P → Finset SF)
    (m_c dt : ℝ) (uAvgOld uAvgLow uAvgHigh : ConservedState d)
    (area : P → SF → ℝ) (fluxLow fluxHigh : P → SF → ConservedState d)
    (hLow : m_c • (uAvgLow - uAvgOld) +
      dt • ∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf • fluxLow p sf = 0)
    (hHigh : m_c • (uAvgHigh - uAvgOld) +
      dt • ∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf • fluxHigh p sf = 0) :
    m_c • uAvgHigh = m_c • uAvgLow +
      dt • ∑ p ∈ nodes,
        nodalAntidiffusiveFlux (subfaces p) (area p) (fluxLow p) (fluxHigh p) := by
  have hLowEq : m_c • uAvgLow =
      m_c • uAvgOld - dt • ∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf • fluxLow p sf := by
    rw [smul_sub] at hLow
    exact sub_eq_iff_eq_add'.mp (eq_neg_of_add_eq_zero_left hLow)
  have hHighEq : m_c • uAvgHigh =
      m_c • uAvgOld - dt • ∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf • fluxHigh p sf := by
    rw [smul_sub] at hHigh
    exact sub_eq_iff_eq_add'.mp (eq_neg_of_add_eq_zero_left hHigh)
  have hsum : ∑ p ∈ nodes, nodalAntidiffusiveFlux (subfaces p) (area p) (fluxLow p) (fluxHigh p) =
      (∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf • fluxLow p sf) -
        ∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf • fluxHigh p sf := by
    simp only [nodalAntidiffusiveFlux_def, smul_sub, Finset.sum_sub_distrib]
  rw [hHighEq, hLowEq, hsum, smul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    add_assoc, neg_add_cancel_left]

/-- Nodal conservation of antidiffusive fluxes (Section 5.2, line 377): if both the low-order
and high-order subcell fluxes around node $p$ sum to zero across incident cells
$\omega_c \in \mathcal{C}(p)$, then $\sum_{\omega_c \in \mathcal{C}(p)} \mathbb{H}_{cp}^B = 0$. -/
theorem nodalAntidiffusiveFlux_sum_eq_zero {d : ℕ} {C SF : Type*}
    (cellsAtNode : Finset C) (subfaces : C → Finset SF)
    (area : C → SF → ℝ) (fluxLow fluxHigh : C → SF → ConservedState d)
    (hLowCons : ∑ c ∈ cellsAtNode, ∑ sf ∈ subfaces c, area c sf • fluxLow c sf = 0)
    (hHighCons : ∑ c ∈ cellsAtNode, ∑ sf ∈ subfaces c, area c sf • fluxHigh c sf = 0) :
    ∑ c ∈ cellsAtNode,
      nodalAntidiffusiveFlux (subfaces c) (area c) (fluxLow c) (fluxHigh c) = 0 := by
  simp only [nodalAntidiffusiveFlux_def, smul_sub, Finset.sum_sub_distrib, hLowCons, hHighCons,
    sub_self]

/-- Flux-corrected cell-average update
$\bar{\mathbb{U}}_{h,c}^{n+1} = \bar{\mathbb{U}}_{h,c}^L +
\frac{\Delta t}{m_c} \sum_{p \in \mathcal{P}(c)} \alpha_p \mathbb{H}_{cp}^B$
(Section 5.2, eq. `\label{eq:fct}`). -/
@[expose] def fctCellAvgUpdate {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (α : P → ℝ)
    (hB : P → ConservedState d) : ConservedState d :=
  uAvgLow + (dt / m_c) • ∑ p ∈ nodes, α p • hB p

@[simp]
theorem fctCellAvgUpdate_def {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (α : P → ℝ)
    (hB : P → ConservedState d) :
    fctCellAvgUpdate nodes m_c dt uAvgLow α hB =
      uAvgLow + (dt / m_c) • ∑ p ∈ nodes, α p • hB p :=
  rfl

/-- Mass-weighted form of the flux-corrected cell-average update (eq. `\label{eq:fct}`):
$m_c \bar{\mathbb{U}}_{h,c}^{n+1} = m_c \bar{\mathbb{U}}_{h,c}^L +
\Delta t \sum_{p \in \mathcal{P}(c)} \alpha_p \mathbb{H}_{cp}^B$. -/
theorem smul_fctCellAvgUpdate {d : ℕ} {P : Type*} (nodes : Finset P)
    {m_c : ℝ} (hm : m_c ≠ 0) (dt : ℝ) (uAvgLow : ConservedState d) (α : P → ℝ)
    (hB : P → ConservedState d) :
    m_c • fctCellAvgUpdate nodes m_c dt uAvgLow α hB =
      m_c • uAvgLow + dt • ∑ p ∈ nodes, α p • hB p := by
  rw [fctCellAvgUpdate_def, smul_add, smul_smul, mul_div_cancel₀ _ hm]

/-- On the specific-volume component, `fctCellAvgUpdate` reduces directly to the scalar Zalesak
FCT update `fctUpdate` with $\gamma_c = m_c / \Delta t$. -/
theorem fctCellAvgUpdate_specVol_eq_fctUpdate {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (α : P → ℝ)
    (hB : P → ConservedState d) :
    (fctCellAvgUpdate nodes m_c dt uAvgLow α hB).specVol =
      fctUpdate uAvgLow.specVol (m_c / dt) nodes α (fun p ↦ (hB p).specVol) := by
  rw [fctCellAvgUpdate_def, fctUpdate_def, ConservedState.add_specVol,
    ConservedState.smul_specVol, ConservedState.sum_specVol, inv_div]
  simp [ConservedState.smul_specVol]

/-- Setting $\alpha_p = 0$ recovers the low-order cell average $\bar{\mathbb{U}}_{h,c}^L$. -/
theorem fctCellAvgUpdate_zero_eq_low {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (α : P → ℝ)
    (hB : P → ConservedState d) (hα : ∀ p ∈ nodes, α p = 0) :
    fctCellAvgUpdate nodes m_c dt uAvgLow α hB = uAvgLow := by
  rw [fctCellAvgUpdate_def]
  have hzero : ∑ p ∈ nodes, α p • hB p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by rw [hα p hp, zero_smul]
  rw [hzero, smul_zero, add_zero]

/-- Setting $\alpha_p = 1$ recovers the high-order cell average $\bar{\mathbb{U}}_{h,c}^H$
when $m_c \bar{\mathbb{U}}_{h,c}^H = m_c \bar{\mathbb{U}}_{h,c}^L +
\Delta t \sum_{p \in \mathcal{P}(c)} \mathbb{H}_{cp}^B$. -/
theorem fctCellAvgUpdate_one_eq_high {d : ℕ} {P : Type*} (nodes : Finset P)
    {m_c : ℝ} (hm : m_c ≠ 0) (dt : ℝ) (uAvgLow uAvgHigh : ConservedState d) (α : P → ℝ)
    (hB : P → ConservedState d) (hα : ∀ p ∈ nodes, α p = 1)
    (hHighRel : m_c • uAvgHigh = m_c • uAvgLow + dt • ∑ p ∈ nodes, hB p) :
    fctCellAvgUpdate nodes m_c dt uAvgLow α hB = uAvgHigh := by
  have hone : ∑ p ∈ nodes, α p • hB p = ∑ p ∈ nodes, hB p :=
    Finset.sum_congr rfl fun p hp ↦ by rw [hα p hp, one_smul]
  have hsmul : m_c • fctCellAvgUpdate nodes m_c dt uAvgLow α hB = m_c • uAvgHigh := by
    rw [smul_fctCellAvgUpdate nodes hm, hone, hHighRel]
  calc
    fctCellAvgUpdate nodes m_c dt uAvgLow α hB
        = (1 : ℝ) • fctCellAvgUpdate nodes m_c dt uAvgLow α hB :=
          Eq.symm (one_smul ℝ _)
    _ = (m_c⁻¹ * m_c) • fctCellAvgUpdate nodes m_c dt uAvgLow α hB := by
        rw [inv_mul_cancel₀ hm]
    _ = m_c⁻¹ • (m_c • fctCellAvgUpdate nodes m_c dt uAvgLow α hB) := by
        rw [mul_smul]
    _ = m_c⁻¹ • (m_c • uAvgHigh) := by rw [hsmul]
    _ = (m_c⁻¹ * m_c) • uAvgHigh := by rw [← mul_smul]
    _ = uAvgHigh := by rw [inv_mul_cancel₀ hm, one_smul]

/-- Global discrete conservation for the flux-corrected cell-average update (Section 5.2,
lines 384–388): when $\sum_{\omega_c \in \mathcal{C}(p)} \mathbb{H}_{cp}^B = 0$ and each node $p$
uses a single cell-independent correction factor $\alpha_p$, the total mass-weighted state
$\sum_c m_c \bar{\mathbb{U}}_{h,c}^{n+1} = \sum_c m_c \bar{\mathbb{U}}_{h,c}^L$ is conserved
across specific volume, momentum, and specific total energy. -/
theorem fctCellAvgUpdate_global_conservation {d : ℕ} {C P : Type*} [DecidableEq P]
    (cells : Finset C) (nodes : C → Finset P) (allNodes : Finset P)
    (hsub : ∀ c ∈ cells, ∀ p ∈ nodes c, p ∈ allNodes)
    (m : C → ℝ) (dt : ℝ) (uAvgLow : C → ConservedState d)
    (hm : ∀ c ∈ cells, m c ≠ 0)
    (α : P → ℝ) (hB : C → P → ConservedState d)
    (hcons : ∀ p ∈ allNodes, ∑ c ∈ cells with p ∈ nodes c, hB c p = 0) :
    ∑ c ∈ cells, m c • fctCellAvgUpdate (nodes c) (m c) dt (uAvgLow c) α (hB c) =
      ∑ c ∈ cells, m c • uAvgLow c := by
  ext
  · simp only [ConservedState.sum_specVol, ConservedState.smul_specVol,
      fctCellAvgUpdate_specVol_eq_fctUpdate]
    refine sum_fctUpdate_eq_of_nodal_zero cells nodes allNodes hsub m
      (fun c ↦ (uAvgLow c).specVol) dt hm α (fun c p ↦ (hB c p).specVol) fun p hp ↦ ?_
    have h0 := congrArg ConservedState.specVol (hcons p hp)
    simpa [ConservedState.sum_specVol] using h0
  · next k =>
    simp only [ConservedState.sum_vel, ConservedState.smul_vel]
    have hcomp : ∀ c ∈ cells,
        (fctCellAvgUpdate (nodes c) (m c) dt (uAvgLow c) α (hB c)).vel k =
          fctUpdate ((uAvgLow c).vel k) (m c / dt) (nodes c) α (fun p ↦ (hB c p).vel k) := by
      intro c _
      rw [fctCellAvgUpdate_def, fctUpdate_def, ConservedState.add_vel,
        ConservedState.smul_vel, ConservedState.sum_vel, inv_div]
      simp only [ConservedState.smul_vel]
    have hsum_eq :
        (∑ c ∈ cells, m c * (fctCellAvgUpdate (nodes c) (m c) dt (uAvgLow c) α (hB c)).vel k) =
          ∑ c ∈ cells, m c *
            fctUpdate ((uAvgLow c).vel k) (m c / dt) (nodes c) α (fun p ↦ (hB c p).vel k) :=
      Finset.sum_congr rfl fun c hc ↦ by rw [hcomp c hc]
    rw [hsum_eq]
    refine sum_fctUpdate_eq_of_nodal_zero cells nodes allNodes hsub m
      (fun c ↦ (uAvgLow c).vel k) dt hm α (fun c p ↦ (hB c p).vel k) fun p hp ↦ ?_
    have h0 := congrArg (fun U : ConservedState d ↦ U.vel k) (hcons p hp)
    simpa [ConservedState.sum_vel] using h0
  · simp only [ConservedState.sum_specEnergy, ConservedState.smul_specEnergy]
    have hcomp : ∀ c ∈ cells,
        (fctCellAvgUpdate (nodes c) (m c) dt (uAvgLow c) α (hB c)).specEnergy =
          fctUpdate ((uAvgLow c).specEnergy) (m c / dt) (nodes c) α
            (fun p ↦ (hB c p).specEnergy) := by
      intro c _
      rw [fctCellAvgUpdate_def, fctUpdate_def, ConservedState.add_specEnergy,
        ConservedState.smul_specEnergy, ConservedState.sum_specEnergy, inv_div]
      simp only [ConservedState.smul_specEnergy]
    have hsum_eq :
        (∑ c ∈ cells, m c *
          (fctCellAvgUpdate (nodes c) (m c) dt (uAvgLow c) α (hB c)).specEnergy) =
          ∑ c ∈ cells, m c *
            fctUpdate ((uAvgLow c).specEnergy) (m c / dt) (nodes c) α
              (fun p ↦ (hB c p).specEnergy) :=
      Finset.sum_congr rfl fun c hc ↦ by rw [hcomp c hc]
    rw [hsum_eq]
    refine sum_fctUpdate_eq_of_nodal_zero cells nodes allNodes hsub m
      (fun c ↦ (uAvgLow c).specEnergy) dt hm α (fun c p ↦ (hB c p).specEnergy) fun p hp ↦ ?_
    have h0 := congrArg ConservedState.specEnergy (hcons p hp)
    simpa [ConservedState.sum_specEnergy] using h0

end FluxCorrectedTransport

section FluxLimiting

/-- Elemental Zalesak correction factor $\alpha_{cp}$ computed from the specific-volume component
with global lower bound $\mathbb{U}_c^{\min}|_{1/\varrho} = 0$, upper bound
$\mathbb{U}_c^{\max}|_{1/\varrho} = +\infty$ (giving $R_c^+ = 1$), and
$\gamma_c = m_c / \Delta t$ (Section 5.3, eqs. `\label{eq:zal1}`–`\label{eq:zal4}`). -/
@[expose] def zalesakSpecVolElemFactor {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (hB : P → ConservedState d) (p : P) : ℝ :=
  let f := fun q ↦ (hB q).specVol
  zalesakFactor nodes f (zalesakPosSum nodes f) ((m_c / dt) * (0 - uAvgLow.specVol)) p

@[simp]
theorem zalesakSpecVolElemFactor_def {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (hB : P → ConservedState d) (p : P) :
    zalesakSpecVolElemFactor nodes m_c dt uAvgLow hB p =
      let f := fun q ↦ (hB q).specVol
      zalesakFactor nodes f (zalesakPosSum nodes f) ((m_c / dt) * (0 - uAvgLow.specVol)) p :=
  rfl

/-- When $\mathbb{H}_{cp}^B|_{1/\varrho} \ge 0$, the upper bound $\mathbb{U}_c^{\max}|_{1/\varrho} =
+\infty$ yields $R_c^+ = 1$, so $\alpha_{cp} = 1$. -/
theorem zalesakSpecVolElemFactor_of_nonneg {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (hB : P → ConservedState d) {p : P}
    (hp : 0 ≤ (hB p).specVol) :
    zalesakSpecVolElemFactor nodes m_c dt uAvgLow hB p = 1 := by
  rw [zalesakSpecVolElemFactor_def]
  dsimp only
  rw [zalesakFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h, zalesakBoundRatioPos_def]
  split_ifs with hsum
  · rfl
  · push Not at hsum
    rw [div_self (ne_of_gt hsum), min_self]

/-- When $\mathbb{H}_{cp}^B|_{1/\varrho} < 0$, $\alpha_{cp} = R_c^-$ with
$Q_c^- = (m_c / \Delta t)(0 - \bar{\nu}_{h,c}^L)$. -/
theorem zalesakSpecVolElemFactor_of_neg {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (hB : P → ConservedState d) {p : P}
    (hp : (hB p).specVol < 0) :
    zalesakSpecVolElemFactor nodes m_c dt uAvgLow hB p =
      zalesakBoundRatioNeg nodes (fun q ↦ (hB q).specVol)
        ((m_c / dt) * (0 - uAvgLow.specVol)) := by
  rw [zalesakSpecVolElemFactor_def]
  dsimp only
  rw [zalesakFactor_def]
  split_ifs with h0
  · linarith
  · rfl

theorem zalesakSpecVolElemFactor_nonneg {d : ℕ} {P : Type*} (nodes : Finset P)
    {m_c dt : ℝ} (hm : 0 < m_c) (hdt : 0 < dt) {uAvgLow : ConservedState d}
    (hu : 0 ≤ uAvgLow.specVol) (hB : P → ConservedState d) (p : P) :
    0 ≤ zalesakSpecVolElemFactor nodes m_c dt uAvgLow hB p := by
  rw [zalesakSpecVolElemFactor_def]
  dsimp only
  refine zalesakFactor_nonneg (zalesakPosSum_nonneg _ _) ?_ p
  have hγ : 0 ≤ m_c / dt := div_nonneg (le_of_lt hm) (le_of_lt hdt)
  exact mul_nonpos_of_nonneg_of_nonpos hγ (by linarith)

theorem zalesakSpecVolElemFactor_le_one {d : ℕ} {P : Type*} (nodes : Finset P)
    (m_c dt : ℝ) (uAvgLow : ConservedState d) (hB : P → ConservedState d) (p : P) :
    zalesakSpecVolElemFactor nodes m_c dt uAvgLow hB p ≤ 1 := by
  rw [zalesakSpecVolElemFactor_def]
  exact zalesakFactor_le_one _ _ _ _ p

/-- Nodal Zalesak correction factor $\alpha_p = \min_{\omega_c \in \mathcal{C}(p)} \alpha_{cp}$
(Section 5.2, line 386). -/
@[expose] def zalesakSpecVolNodalFactor {C P : Type*} (cellsAtNode : Finset C)
    (hne : cellsAtNode.Nonempty) (elemFactor : C → P → ℝ) (p : P) : ℝ :=
  cellsAtNode.inf' hne fun c ↦ elemFactor c p

@[simp]
theorem zalesakSpecVolNodalFactor_def {C P : Type*} (cellsAtNode : Finset C)
    (hne : cellsAtNode.Nonempty) (elemFactor : C → P → ℝ) (p : P) :
    zalesakSpecVolNodalFactor cellsAtNode hne elemFactor p =
      cellsAtNode.inf' hne fun c ↦ elemFactor c p :=
  rfl

theorem zalesakSpecVolNodalFactor_le {C P : Type*} (cellsAtNode : Finset C)
    (hne : cellsAtNode.Nonempty) (elemFactor : C → P → ℝ) {c : C} (hc : c ∈ cellsAtNode)
    (p : P) :
    zalesakSpecVolNodalFactor cellsAtNode hne elemFactor p ≤ elemFactor c p :=
  Finset.inf'_le _ hc

theorem zalesakSpecVolNodalFactor_nonneg {C P : Type*} (cellsAtNode : Finset C)
    (hne : cellsAtNode.Nonempty) (elemFactor : C → P → ℝ) (p : P)
    (h0 : ∀ c ∈ cellsAtNode, 0 ≤ elemFactor c p) :
    0 ≤ zalesakSpecVolNodalFactor cellsAtNode hne elemFactor p := by
  rw [zalesakSpecVolNodalFactor_def, Finset.le_inf'_iff]
  exact h0

/-- Global non-negativity preservation for element-averaged specific volume (Section 5.3,
line 418): when $\bar{\nu}_{h,c}^L \ge 0$ and $0 \le \alpha_p \le \alpha_{cp}$, the updated
cell-averaged specific volume satisfies $\bar{\nu}_{h,c}^{n+1} \ge 0$. -/
theorem fctCellAvgUpdate_specVol_nonneg {d : ℕ} {P : Type*} (nodes : Finset P)
    {m_c dt : ℝ} (hm : 0 < m_c) (hdt : 0 < dt) {uAvgLow : ConservedState d}
    (hu : 0 ≤ uAvgLow.specVol) (α : P → ℝ) (hB : P → ConservedState d)
    (hα0 : ∀ p ∈ nodes, 0 ≤ α p)
    (hα : ∀ p ∈ nodes, α p ≤ zalesakSpecVolElemFactor nodes m_c dt uAvgLow hB p) :
    0 ≤ (fctCellAvgUpdate nodes m_c dt uAvgLow α hB).specVol := by
  rw [fctCellAvgUpdate_specVol_eq_fctUpdate]
  refine fctUpdate_nonneg (div_pos hm hdt) hu hα0 fun p hp hfp ↦ ?_
  have hle := hα p hp
  rwa [zalesakSpecVolElemFactor_of_neg nodes m_c dt uAvgLow hB hfp] at hle

/-- Strict positivity preservation for element-averaged specific volume (Section 5.3, line 418):
given any positive floor $0 < \nu_{\min} \le \bar{\nu}_{h,c}^L$ and nodal factors bounded by the
corresponding negative Zalesak ratio, $\bar{\nu}_{h,c}^{n+1} > 0$. -/
theorem fctCellAvgUpdate_specVol_pos {d : ℕ} {P : Type*} (nodes : Finset P)
    {m_c dt uMin : ℝ} (hm : 0 < m_c) (hdt : 0 < dt) (huMin : 0 < uMin)
    {uAvgLow : ConservedState d} (hu : uMin ≤ uAvgLow.specVol)
    (α : P → ℝ) (hB : P → ConservedState d)
    (hα0 : ∀ p ∈ nodes, 0 ≤ α p)
    (hα : ∀ p ∈ nodes, (hB p).specVol < 0 →
      α p ≤ zalesakBoundRatioNeg nodes (fun q ↦ (hB q).specVol)
        ((m_c / dt) * (uMin - uAvgLow.specVol))) :
    0 < (fctCellAvgUpdate nodes m_c dt uAvgLow α hB).specVol := by
  rw [fctCellAvgUpdate_specVol_eq_fctUpdate]
  exact fctUpdate_pos (div_pos hm hdt) huMin hu hα0 hα

/-- Limited nodal mesh velocity $\mathbf{u}_{p,\mathrm{lim}} = \alpha_p \mathbf{u}_p^H +
(1 - \alpha_p) \mathbf{u}_p^L$ (Section 5.3, Remark 1, eq. `\label{eq:meshvel}`). -/
@[expose] def limitedMeshVelocity {d : ℕ} (α : ℝ) (uLow uHigh : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ α * uHigh k + (1 - α) * uLow k

@[simp]
theorem limitedMeshVelocity_def {d : ℕ} (α : ℝ) (uLow uHigh : Fin d → ℝ) :
    limitedMeshVelocity α uLow uHigh = fun k ↦ α * uHigh k + (1 - α) * uLow k :=
  rfl

@[simp]
theorem limitedMeshVelocity_apply {d : ℕ} (α : ℝ) (uLow uHigh : Fin d → ℝ) (k : Fin d) :
    limitedMeshVelocity α uLow uHigh k = α * uHigh k + (1 - α) * uLow k :=
  rfl

/-- Equivalence with the limited mesh velocity (Section 5.3, Remark 1, eq. `\label{eq:meshvel}`):
when $\mathbf{n}_{cps_f}^L = \mathbf{n}_{cps_f}^H = \mathbf{n}_{cps_f}$, the FCT specific-volume
update $m_c \bar{\nu}_{h,c}^{n+1}$ coincides with evolving $m_c \bar{\nu}_{h,c}^n$ using
$\mathbf{u}_{p,\mathrm{lim}} = \alpha_p \mathbf{u}_p^H + (1 - \alpha_p) \mathbf{u}_p^L$. -/
theorem fctCellAvgUpdate_specVol_eq_limitedMeshVelocity {d : ℕ} {P SF : Type*}
    (nodes : Finset P) (subfaces : P → Finset SF)
    {m_c : ℝ} (hm : m_c ≠ 0) (dt : ℝ) (uAvgOld uAvgLow : ConservedState d)
    (area : P → SF → ℝ) (uLow uHigh : P → Fin d → ℝ)
    (pLow pHigh : P → SF → ℝ) (normal : P → SF → Fin d → ℝ) (α : P → ℝ)
    (hLowStep : m_c • (uAvgLow - uAvgOld) +
      dt • ∑ p ∈ nodes, ∑ sf ∈ subfaces p,
        area p sf • subcellNormalFlux (uLow p) (pLow p sf) (normal p sf) = 0) :
    let hB := fun p ↦ nodalAntidiffusiveFlux (subfaces p) (area p)
      (fun sf ↦ subcellNormalFlux (uLow p) (pLow p sf) (normal p sf))
      (fun sf ↦ subcellNormalFlux (uHigh p) (pHigh p sf) (normal p sf))
    m_c * (fctCellAvgUpdate nodes m_c dt uAvgLow α hB).specVol =
      m_c * uAvgOld.specVol +
        dt * ∑ p ∈ nodes, ∑ sf ∈ subfaces p,
          area p sf * ∑ k : Fin d,
            normal p sf k * limitedMeshVelocity (α p) (uLow p) (uHigh p) k := by
  intro hB
  have hLowEq := fvElementAvgStep_eq nodes subfaces m_c dt uAvgOld uAvgLow area uLow pLow normal
    hLowStep
  have hLowSpec := congrArg ConservedState.specVol hLowEq
  simp only [ConservedState.smul_specVol, ConservedState.sub_specVol,
    ConservedState.sum_specVol, subcellNormalFlux_specVol, mul_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add] at hLowSpec
  have hFctSpec := congrArg ConservedState.specVol (smul_fctCellAvgUpdate nodes hm dt uAvgLow α hB)
  simp only [ConservedState.smul_specVol, ConservedState.add_specVol,
    ConservedState.sum_specVol] at hFctSpec
  have hBSpec : ∀ p ∈ nodes, (hB p).specVol =
      ∑ sf ∈ subfaces p, area p sf *
        ∑ k : Fin d, normal p sf k * (uHigh p k - uLow p k) := by
    intro p _
    dsimp only [hB]
    rw [nodalAntidiffusiveFlux_def, ConservedState.sum_specVol]
    refine Finset.sum_congr rfl fun sf _ ↦ ?_
    rw [ConservedState.smul_specVol, ConservedState.sub_specVol, subcellNormalFlux_specVol,
      subcellNormalFlux_specVol]
    congr 1
    rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hFctSpec, hLowSpec, add_assoc, ← mul_add]
  congr 2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [hBSpec p hp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun sf _ ↦ ?_
  rw [← mul_assoc, mul_comm (α p) (area p sf), mul_assoc, ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [limitedMeshVelocity_apply]
  ring

end FluxLimiting

section SlopeLimiting

/-- Nodal fluctuation $\mathbb{H}_{c,j} = m_{c,j}(\mathbb{U}_j - \bar{\mathbb{U}}_{h,c})$
within element $\omega_c$ (Section 5.4, line 438). -/
@[expose] def nodalFluctuation {d : ℕ} (m_j : ℝ) (uNode uAvg : ConservedState d) :
    ConservedState d :=
  m_j • (uNode - uAvg)

@[simp]
theorem nodalFluctuation_def {d : ℕ} (m_j : ℝ) (uNode uAvg : ConservedState d) :
    nodalFluctuation m_j uNode uAvg = m_j • (uNode - uAvg) :=
  rfl

@[simp]
theorem nodalFluctuation_specVol {d : ℕ} (m_j : ℝ) (uNode uAvg : ConservedState d) :
    (nodalFluctuation m_j uNode uAvg).specVol = m_j * (uNode.specVol - uAvg.specVol) :=
  rfl

/-- Zero-sum property $\sum_{j \in s} \mathbb{H}_{c,j} = 0$ when
$\bar{\mathbb{U}}_{h,c} = m_c^{-1} \sum_{j \in s} m_{c,j} \mathbb{U}_j$ and
$\sum_{j \in s} m_{c,j} = m_c$ (Section 5.4, line 440). -/
theorem sum_nodalFluctuation_eq_zero {d : ℕ} {ι : Type*} (s : Finset ι)
    {m_c : ℝ} (hm : m_c ≠ 0) (mass : ι → ℝ) (uNode : ι → ConservedState d)
    (uAvg : ConservedState d)
    (hm_sum : ∑ j ∈ s, mass j = m_c)
    (havg : uAvg = m_c⁻¹ • ∑ j ∈ s, mass j • uNode j) :
    ∑ j ∈ s, nodalFluctuation (mass j) (uNode j) uAvg = 0 := by
  have hsum_u : ∑ j ∈ s, mass j • uNode j = m_c • uAvg := by
    rw [havg, ← mul_smul, mul_inv_cancel₀ hm, one_smul]
  have hsum_avg : ∑ j ∈ s, mass j • uAvg = m_c • uAvg := by
    rw [← sum_smul_const, hm_sum]
  simp only [nodalFluctuation_def, smul_sub, Finset.sum_sub_distrib, hsum_u, hsum_avg, sub_self]

/-- Scalar slope-limiting correction factor $\beta_{c,j}$ computed from the specific-volume
clip-and-scale fluctuation $\mathbb{H}_{c,j}^*|_{1/\varrho}$ (set to $1$ when
$\mathbb{H}_{c,j}|_{1/\varrho} = 0$) (Section 5.4, lines 449–474). -/
@[expose] def clipAndScaleSpecVolFactor {d : ℕ} {ι : Type*} (s : Finset ι)
    (mass uMin uMax : ι → ℝ) (uAvg : ConservedState d) (uNode : ι → ConservedState d)
    (j : ι) : ℝ :=
  let hRaw := fun i ↦ (nodalFluctuation (mass i) (uNode i) uAvg).specVol
  let hTilde := fun i ↦
    clipInterval (mass i * (uMin i - uAvg.specVol)) (mass i * (uMax i - uAvg.specVol)) (hRaw i)
  if hRaw j = 0 then 1 else clipAndScaleFlux s hTilde j / hRaw j

@[simp]
theorem clipAndScaleSpecVolFactor_def {d : ℕ} {ι : Type*} (s : Finset ι)
    (mass uMin uMax : ι → ℝ) (uAvg : ConservedState d) (uNode : ι → ConservedState d)
    (j : ι) :
    clipAndScaleSpecVolFactor s mass uMin uMax uAvg uNode j =
      let hRaw := fun i ↦ (nodalFluctuation (mass i) (uNode i) uAvg).specVol
      let hTilde := fun i ↦
        clipInterval (mass i * (uMin i - uAvg.specVol))
          (mass i * (uMax i - uAvg.specVol)) (hRaw i)
      if hRaw j = 0 then 1 else clipAndScaleFlux s hTilde j / hRaw j :=
  rfl

/-- Multiplying the raw specific-volume fluctuation $\mathbb{H}_{c,j}|_{1/\varrho}$ by
$\beta_{c,j}$ reproduces the clip-and-scale limited fluctuation $\mathbb{H}_{c,j}^*|_{1/\varrho}$
whenever $m_{c,j} > 0$ and $u_{c,j}^{\min} \le \bar{\nu}_{h,c} \le u_{c,j}^{\max}$. -/
theorem clipAndScaleSpecVolFactor_mul_specVol {d : ℕ} {ι : Type*} (s : Finset ι)
    {mass uMin uMax : ι → ℝ} {uAvg : ConservedState d} {uNode : ι → ConservedState d}
    {j : ι} (hm_j : 0 < mass j)
    (hu_j : uMin j ≤ uAvg.specVol ∧ uAvg.specVol ≤ uMax j) :
    let hRaw := fun i ↦ (nodalFluctuation (mass i) (uNode i) uAvg).specVol
    let hTilde := fun i ↦
      clipInterval (mass i * (uMin i - uAvg.specVol)) (mass i * (uMax i - uAvg.specVol)) (hRaw i)
    clipAndScaleSpecVolFactor s mass uMin uMax uAvg uNode j * hRaw j =
      clipAndScaleFlux s hTilde j := by
  intro hRaw hTilde
  rw [clipAndScaleSpecVolFactor_def]
  dsimp only
  split_ifs with h0
  · dsimp only [hRaw] at h0 ⊢
    rw [h0, mul_zero]
    have hMin0 : mass j * (uMin j - uAvg.specVol) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hm_j) (sub_nonpos.mpr hu_j.1)
    have hMax0 : 0 ≤ mass j * (uMax j - uAvg.specVol) :=
      mul_nonneg (le_of_lt hm_j) (sub_nonneg.mpr hu_j.2)
    have hTilde0 : hTilde j = 0 := by
      dsimp only [hTilde, hRaw]
      rw [h0, clipInterval_def, min_eq_left hMax0, max_eq_right hMin0]
    rw [clipAndScaleFlux_def]
    dsimp only
    split_ifs with h1 h2
    · linarith [h1.1]
    · linarith [h2.1]
    · exact hTilde0.symm
  · exact div_mul_cancel₀ _ h0

/-- Reconstructed limited nodal state $\mathbb{U}_j^* = \bar{\mathbb{U}}_{h,c} +
\frac{\beta_{c,j} \mathbb{H}_{c,j}}{m_{c,j}}$ applying the specific-volume slope factor
$\beta_{c,j}$ across all components (Section 5.4, eq. `\label{eq:slapprox}`). -/
@[expose] def clipAndScaleStateUpdate {d : ℕ} (m_j : ℝ) (uAvg : ConservedState d)
    (β : ℝ) (hFluct : ConservedState d) : ConservedState d :=
  uAvg + (β / m_j) • hFluct

theorem clipAndScaleStateUpdate_def {d : ℕ} (m_j : ℝ) (uAvg : ConservedState d)
    (β : ℝ) (hFluct : ConservedState d) :
    clipAndScaleStateUpdate m_j uAvg β hFluct = uAvg + (β / m_j) • hFluct :=
  rfl

@[simp]
theorem clipAndScaleStateUpdate_specVol {d : ℕ} (m_j : ℝ) (uAvg : ConservedState d)
    (β : ℝ) (hFluct : ConservedState d) :
    (clipAndScaleStateUpdate m_j uAvg β hFluct).specVol =
      clipAndScaleNode uAvg.specVol m_j (β * hFluct.specVol) := by
  rw [clipAndScaleStateUpdate_def, clipAndScaleNode_def, ConservedState.add_specVol,
    ConservedState.smul_specVol]
  ring

/-- Local bound preservation on specific volume (Section 5.4, line 442): when
$u_{c,j}^{\min} \le \bar{\nu}_{h,c} \le u_{c,j}^{\max}$ and $m_{c,j} > 0$, the reconstructed
nodal specific volume satisfies $u_{c,j}^{\min} \le \mathbb{U}_j^*.\mathrm{specVol} \le
u_{c,j}^{\max}$. -/
theorem clipAndScaleStateUpdate_specVol_mem_Icc {d : ℕ} {ι : Type*} (s : Finset ι)
    {mass uMin uMax : ι → ℝ} {uAvg : ConservedState d} {uNode : ι → ConservedState d}
    (hm_pos : ∀ j ∈ s, 0 < mass j)
    (hu_bounds : ∀ j ∈ s, uMin j ≤ uAvg.specVol ∧ uAvg.specVol ≤ uMax j)
    {j : ι} (hj : j ∈ s) :
    let β := clipAndScaleSpecVolFactor s mass uMin uMax uAvg uNode j
    let hFluct := nodalFluctuation (mass j) (uNode j) uAvg
    uMin j ≤ (clipAndScaleStateUpdate (mass j) uAvg β hFluct).specVol ∧
      (clipAndScaleStateUpdate (mass j) uAvg β hFluct).specVol ≤ uMax j := by
  intro β hFluct
  rw [clipAndScaleStateUpdate_specVol,
    clipAndScaleSpecVolFactor_mul_specVol s (hm_pos j hj) (hu_bounds j hj)]
  exact clipAndScaleNode_mem_Icc hm_pos hu_bounds hj

/-- Cell-average conservation for `clipAndScaleStateUpdate` across all components (Section 5.4,
eq. `\label{eq:slapprox}`): whenever the scaled fluctuations sum to zero
($\sum_{j \in s} \beta_{c,j} \mathbb{H}_{c,j} = 0$), the mass-weighted cell average satisfies
$m_c^{-1} \sum_{j \in s} m_{c,j} \mathbb{U}_j^* = \bar{\mathbb{U}}_{h,c}$. -/
theorem clipAndScaleStateUpdate_weighted_avg {d : ℕ} {ι : Type*} (s : Finset ι)
    (uAvg : ConservedState d) {m_c : ℝ} (hm : m_c ≠ 0)
    (mass β : ι → ℝ) (hFluct : ι → ConservedState d)
    (hm_sum : ∑ j ∈ s, mass j = m_c) (hm_ne : ∀ j ∈ s, mass j ≠ 0)
    (hzero : ∑ j ∈ s, β j • hFluct j = 0) :
    m_c⁻¹ • ∑ j ∈ s, mass j • clipAndScaleStateUpdate (mass j) uAvg (β j) (hFluct j) =
      uAvg := by
  have hterm : ∀ j ∈ s,
      mass j • clipAndScaleStateUpdate (mass j) uAvg (β j) (hFluct j) =
        mass j • uAvg + β j • hFluct j := by
    intro j hj
    rw [clipAndScaleStateUpdate_def, smul_add, smul_smul, mul_div_cancel₀ _ (hm_ne j hj)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← sum_smul_const, hm_sum, hzero,
    add_zero, ← mul_smul, inv_mul_cancel₀ hm, one_smul]

/-- Unconditional conservation of the mass-weighted cell-averaged specific volume under the
clip-and-scale specific-volume factor $\beta_{c,j}$. -/
theorem clipAndScaleStateUpdate_weighted_avg_specVol {d : ℕ} {ι : Type*} (s : Finset ι)
    (uAvg : ConservedState d) {m_c : ℝ} (hm : m_c ≠ 0)
    (mass uMin uMax : ι → ℝ) (uNode : ι → ConservedState d)
    (hm_sum : ∑ j ∈ s, mass j = m_c) (hm_pos : ∀ j ∈ s, 0 < mass j)
    (hu_bounds : ∀ j ∈ s, uMin j ≤ uAvg.specVol ∧ uAvg.specVol ≤ uMax j) :
    m_c⁻¹ * ∑ j ∈ s, mass j *
        (clipAndScaleStateUpdate (mass j) uAvg
          (clipAndScaleSpecVolFactor s mass uMin uMax uAvg uNode j)
          (nodalFluctuation (mass j) (uNode j) uAvg)).specVol =
      uAvg.specVol := by
  have hterm : ∀ j ∈ s,
      mass j *
        (clipAndScaleStateUpdate (mass j) uAvg
          (clipAndScaleSpecVolFactor s mass uMin uMax uAvg uNode j)
          (nodalFluctuation (mass j) (uNode j) uAvg)).specVol =
      mass j * clipAndScaleNode uAvg.specVol (mass j)
        (clipAndScaleFlux s
          (fun i ↦ clipInterval (mass i * (uMin i - uAvg.specVol))
            (mass i * (uMax i - uAvg.specVol))
            (nodalFluctuation (mass i) (uNode i) uAvg).specVol) j) := by
    intro j hj
    rw [clipAndScaleStateUpdate_specVol,
      clipAndScaleSpecVolFactor_mul_specVol s (hm_pos j hj) (hu_bounds j hj)]
  rw [Finset.sum_congr rfl hterm]
  exact weighted_avg_clipAndScaleNode s uAvg.specVol m_c mass _ hm_sum hm
    fun j hj ↦ ne_of_gt (hm_pos j hj)

/-- Literal lower fluctuation bound printed in eq. `\label{eq:locbounds}`
(`lanl_paper_new.tex:457`), $\gamma_{c,j}(u_{c,j}^{\min} - u_j)$ with
$\gamma_{c,j} = m_{c,j}/\Delta t$. -/
@[expose] def literalSlopeBoundMin (m_j dt uMin_j u_j : ℝ) : ℝ :=
  (m_j / dt) * (uMin_j - u_j)

/-- Literal upper fluctuation bound printed in eq. `\label{eq:locbounds}`
(`lanl_paper_new.tex:457`), $\gamma_{c,j}(u_{c,j}^{\max} - u_j)$ with
$\gamma_{c,j} = m_{c,j}/\Delta t$. -/
@[expose] def literalSlopeBoundMax (m_j dt uMax_j u_j : ℝ) : ℝ :=
  (m_j / dt) * (uMax_j - u_j)

/-- Counterexample showing that the literal clipping bounds printed in eq. `\label{eq:locbounds}`
(`lanl_paper_new.tex:457`) violate local bound preservation $u_{c,j}^{\min} \le u_j^* \le
u_{c,j}^{\max}$: on a two-node cell with masses $m_{c,0} = m_{c,1} = 1$, $\Delta t = 1/2$, nodal
specific volumes $(u_0, u_1) = (1, 3)$ (average $\bar{\nu} = 2$), and bounds $[3/2, 5/2]$, the
literal formula yields $u_0^* = 3 \notin [3/2, 5/2]$ and $u_1^* = 1 \notin [3/2, 5/2]$. -/
theorem literalSlopeBounds_violates_Icc :
    let s : Finset (Fin 2) := Finset.univ
    let mass : Fin 2 → ℝ := fun _ ↦ 1
    let dt : ℝ := 1 / 2
    let uNode : Fin 2 → ℝ := ![1, 3]
    let uAvg : ℝ := 2
    let uMin : Fin 2 → ℝ := fun _ ↦ 3 / 2
    let uMax : Fin 2 → ℝ := fun _ ↦ 5 / 2
    let hRaw : Fin 2 → ℝ := fun j ↦ mass j * (uNode j - uAvg)
    let hTildeLit : Fin 2 → ℝ := fun j ↦
      clipInterval
        (literalSlopeBoundMin (mass j) dt (uMin j) (uNode j))
        (literalSlopeBoundMax (mass j) dt (uMax j) (uNode j))
        (hRaw j)
    let uStar0 := clipAndScaleNode uAvg (mass 0) (clipAndScaleFlux s hTildeLit 0)
    let uStar1 := clipAndScaleNode uAvg (mass 1) (clipAndScaleFlux s hTildeLit 1)
    uMax 0 < uStar0 ∧ uStar1 < uMin 1 := by
  intro s mass dt uNode uAvg uMin uMax hRaw hTildeLit uStar0 uStar1
  have ht0 : hTildeLit 0 = 1 := by
    dsimp only [hTildeLit, literalSlopeBoundMin, literalSlopeBoundMax, mass, dt, uMin, uMax,
      uNode, hRaw, uAvg]
    rw [clipInterval_def]
    norm_num
  have ht1 : hTildeLit 1 = -1 := by
    dsimp only [hTildeLit, literalSlopeBoundMin, literalSlopeBoundMax, mass, dt, uMin, uMax,
      uNode, hRaw, uAvg]
    rw [clipInterval_def]
    norm_num
  have hpPos : (∑ i ∈ s, max 0 (hTildeLit i)) = 1 := by
    simp only [s, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reduceLT, ↓reduceDIte, Fin.zero_eta, Fin.mk_one, ht0, ht1]
    norm_num
  have hpNeg : (∑ i ∈ s, min 0 (hTildeLit i)) = -1 := by
    simp only [s, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reduceLT, ↓reduceDIte, Fin.zero_eta, Fin.mk_one, ht0, ht1]
    norm_num
  have hs0 : clipAndScaleFlux s hTildeLit 0 = 1 := by
    rw [clipAndScaleFlux_def]
    dsimp only
    rw [hpPos, hpNeg, ht0]
    norm_num
  have hs1 : clipAndScaleFlux s hTildeLit 1 = -1 := by
    rw [clipAndScaleFlux_def]
    dsimp only
    rw [hpPos, hpNeg, ht1]
    norm_num
  have hu0 : uStar0 = 3 := by
    dsimp only [uStar0]
    rw [clipAndScaleNode_def, hs0]
    norm_num [uAvg, mass]
  have hu1 : uStar1 = 1 := by
    dsimp only [uStar1]
    rw [clipAndScaleNode_def, hs1]
    norm_num [uAvg, mass]
  rw [hu0, hu1]
  norm_num [uMax, uMin]

end SlopeLimiting

end Papers.arxiv_2510_25395
