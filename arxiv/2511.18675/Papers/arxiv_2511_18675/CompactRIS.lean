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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_18675.Optimization
public import Papers.arxiv_2511_18675.SystemModel

/-!
# Compact RIS Baseline Architecture and Spatial Comparison

This module formalizes the analytical **Compact RIS** baseline architecture introduced in
Section V (`main.tex`, line 444) of Vega-Sánchez et al.
(`arXiv:2511.18675v1`) alongside the **Conventional RIS** baseline
(`FrisGeometry.conventionalRISConfig`).

In Section V, the Compact RIS places the same number $M = M_v M_h$ of reflecting elements in a
dense rectangular array with inter-element spacings $d_{\mathrm{H}}^{\mathrm{comp}},
d_{\mathrm{V}}^{\mathrm{comp}} \le \lambda / 2$, resulting in a smaller physical aperture area
and smaller inter-element Euclidean distances (hence stronger Jakes spatial correlation) than
the full-aperture Conventional RIS subarea-center layout.

## Main declarations

- `CompactRISArray`: dense $M_v \times M_h$ rectangular array with positive element spacings
  bounded by $\lambda / 2$.
- `CompactRISArray.unitArea`, `CompactRISArray.apertureArea`, `CompactRISArray.pos`,
  `CompactRISArray.pos_injective`, `CompactRISArray.jakesCorrMatrix`,
  `CompactRISArray.jakesCorrMatrixC`, `CompactRISArray.jakesCorrMatrixC_posSemidef`:
  unit-cell area, physical aperture area, injective 2D element coordinates, and positive
  semidefinite Jakes spatial correlation matrices.
- `CompactRISArray.apertureArea_le_totalArea`, `CompactRISArray.apertureArea_lt_totalArea`,
  `CompactRISArray.dist_pos_le_activeConfig`, `CompactRISArray.dist_pos_le_conventionalRIS`,
  `CompactRISArray.dist_pos_lt_activeConfig`:
  exact physical aperture contraction and pairwise Euclidean spacing contraction of the Compact RIS
  layout relative to any valid active configuration (including
  `FrisGeometry.conventionalRISConfig`).
- `sectionVCompactRIS`, `sectionVCompactRIS_apertureArea`,
  `sectionVCompactRIS_apertureArea_lt_totalArea`, `sectionVCompactRIS_dist_lt_activeConfig`:
  concrete instantiation on the Section V benchmark system ($M = 4 \times 4 = 16$,
  $\lambda = 0.125\,\mathrm{m}$, $d_{\mathrm{H}}^{\mathrm{comp}} = d_{\mathrm{V}}^{\mathrm{comp}}
  = \lambda / 4 \le \lambda / 2$, aperture $0.015625\,\mathrm{m}^2 < 4\,\mathrm{m}^2$).

## Source correspondence

- `main.tex` (`arXiv:2511.18675v1`, Section V, line 444):
  Compact RIS dense rectangular array specification ($M$ elements, spacing $\le \lambda / 2$,
  smaller aperture, stronger spatial correlation).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_18675

/-- Dense $M_v \times M_h$ rectangular **Compact RIS** baseline array with $M = M_v M_h$ elements
and inter-element spacings bounded by $\lambda / 2$. -/
@[ext]
structure CompactRISArray (g : FrisGeometry) where
  /-- Horizontal inter-element spacing $d_{\mathrm{H}}^{\mathrm{comp}} > 0$. -/
  dhComp : ℝ
  /-- Vertical inter-element spacing $d_{\mathrm{V}}^{\mathrm{comp}} > 0$. -/
  dvComp : ℝ
  dhComp_pos : 0 < dhComp
  dvComp_pos : 0 < dvComp
  dhComp_le_half_wavelength : dhComp ≤ g.wavelength / 2
  dvComp_le_half_wavelength : dvComp ≤ g.wavelength / 2

namespace CompactRISArray

variable {g : FrisGeometry}

/-- Unit-cell footprint area $d_{\mathrm{H}}^{\mathrm{comp}} d_{\mathrm{V}}^{\mathrm{comp}}$ of a
Compact RIS element. -/
def unitArea (c : CompactRISArray g) : ℝ := c.dhComp * c.dvComp

/-- Defining formula for `CompactRISArray.unitArea`. -/
theorem unitArea_def (c : CompactRISArray g) : c.unitArea = c.dhComp * c.dvComp := by
  rw [unitArea]

/-- Positivity of `CompactRISArray.unitArea`. -/
@[simp]
theorem unitArea_pos (c : CompactRISArray g) : 0 < c.unitArea := by
  rw [unitArea_def]; exact mul_pos c.dhComp_pos c.dvComp_pos

/-- Total physical aperture area $M d_{\mathrm{H}}^{\mathrm{comp}} d_{\mathrm{V}}^{\mathrm{comp}}$
of the Compact RIS array. -/
def apertureArea (c : CompactRISArray g) : ℝ := (g.activeElements : ℝ) * c.unitArea

/-- Defining formula for `CompactRISArray.apertureArea`. -/
theorem apertureArea_def (c : CompactRISArray g) :
    c.apertureArea = (g.activeElements : ℝ) * c.unitArea := by
  rw [apertureArea]

/-- Positivity of `CompactRISArray.apertureArea`. -/
@[simp]
theorem apertureArea_pos (c : CompactRISArray g) : 0 < c.apertureArea := by
  rw [apertureArea_def]
  exact mul_pos (Nat.cast_pos.mpr g.activeElements_pos) c.unitArea_pos

/-- Two-dimensional coordinate vector of the $m$-th element ($m \in \{0, \dots, M - 1\}$) on the
dense $M_v \times M_h$ Compact RIS rectangular grid. -/
def pos (c : CompactRISArray g) (m : Fin g.activeElements) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((m.1 % g.mh : ℕ) : ℝ) * c.dhComp, ((m.1 / g.mh : ℕ) : ℝ) * c.dvComp]

/-- Defining formula for `CompactRISArray.pos`. -/
theorem pos_def (c : CompactRISArray g) (m : Fin g.activeElements) :
    c.pos m =
      WithLp.toLp 2 ![((m.1 % g.mh : ℕ) : ℝ) * c.dhComp, ((m.1 / g.mh : ℕ) : ℝ) * c.dvComp] := by
  rw [pos]

/-- Horizontal coordinate of `CompactRISArray.pos`. -/
@[simp]
theorem pos_apply_zero (c : CompactRISArray g) (m : Fin g.activeElements) :
    c.pos m 0 = ((m.1 % g.mh : ℕ) : ℝ) * c.dhComp := by rw [pos_def]; rfl

/-- Vertical coordinate of `CompactRISArray.pos`. -/
@[simp]
theorem pos_apply_one (c : CompactRISArray g) (m : Fin g.activeElements) :
    c.pos m 1 = ((m.1 / g.mh : ℕ) : ℝ) * c.dvComp := by rw [pos_def]; rfl

/-- Distinct Compact RIS element indices occupy distinct 2D positions. -/
theorem pos_injective (c : CompactRISArray g) : Function.Injective c.pos := by
  intro m₁ m₂ h
  have h0 : ((m₁.1 % g.mh : ℕ) : ℝ) * c.dhComp = ((m₂.1 % g.mh : ℕ) : ℝ) * c.dhComp := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : ((m₁.1 / g.mh : ℕ) : ℝ) * c.dvComp = ((m₂.1 / g.mh : ℕ) : ℝ) * c.dvComp := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have hmod : m₁.1 % g.mh = m₂.1 % g.mh :=
    Nat.cast_injective (mul_right_cancel₀ c.dhComp_pos.ne' h0)
  have hdiv : m₁.1 / g.mh = m₂.1 / g.mh :=
    Nat.cast_injective (mul_right_cancel₀ c.dvComp_pos.ne' h1)
  apply Fin.ext
  rw [← Nat.div_add_mod m₁.1 g.mh, ← Nat.div_add_mod m₂.1 g.mh, hdiv, hmod]

/-- Real-valued Jakes spatial correlation matrix of the Compact RIS array. -/
def jakesCorrMatrix (c : CompactRISArray g) :
    Matrix (Fin g.activeElements) (Fin g.activeElements) ℝ :=
  Papers.arxiv_2511_18675.jakesCorrMatrix g.wavelength c.pos

/-- Defining formula for `CompactRISArray.jakesCorrMatrix`. -/
theorem jakesCorrMatrix_def (c : CompactRISArray g) :
    c.jakesCorrMatrix = Papers.arxiv_2511_18675.jakesCorrMatrix g.wavelength c.pos := by
  rw [jakesCorrMatrix]

/-- Entrywise evaluation of `CompactRISArray.jakesCorrMatrix`. -/
@[simp]
theorem jakesCorrMatrix_apply (c : CompactRISArray g) (a b : Fin g.activeElements) :
    c.jakesCorrMatrix a b = Real.besselJ 0 (2 * dist (c.pos a) (c.pos b) / g.wavelength) := by
  rw [jakesCorrMatrix_def, Papers.arxiv_2511_18675.jakesCorrMatrix_apply]

/-- Complex-valued Jakes spatial correlation matrix of the Compact RIS array. -/
def jakesCorrMatrixC (c : CompactRISArray g) :
    Matrix (Fin g.activeElements) (Fin g.activeElements) ℂ :=
  Papers.arxiv_2511_18675.jakesCorrMatrixC g.wavelength c.pos

/-- Defining formula for `CompactRISArray.jakesCorrMatrixC`. -/
theorem jakesCorrMatrixC_def (c : CompactRISArray g) :
    c.jakesCorrMatrixC = Papers.arxiv_2511_18675.jakesCorrMatrixC g.wavelength c.pos := by
  rw [jakesCorrMatrixC]

/-- The complex Jakes spatial correlation matrix of the Compact RIS array is positive
semidefinite. -/
theorem jakesCorrMatrixC_posSemidef (c : CompactRISArray g) :
    c.jakesCorrMatrixC.PosSemidef := by
  rw [jakesCorrMatrixC_def]
  exact Papers.arxiv_2511_18675.jakesCorrMatrixC_posSemidef g.wavelength_pos c.pos

private lemma activeElements_mul_subarea_eq (g : FrisGeometry) :
    g.activeElements * ((g.nv / g.mv) * (g.nh / g.mh)) = g.totalCandidates := by
  rw [g.activeElements_def, g.totalCandidates_def]
  have hnv : g.mv * (g.nv / g.mv) = g.nv := Nat.mul_div_cancel' g.mv_dvd
  have hnh : g.mh * (g.nh / g.mh) = g.nh := Nat.mul_div_cancel' g.mh_dvd
  calc g.mv * g.mh * ((g.nv / g.mv) * (g.nh / g.mh))
      = (g.mv * (g.nv / g.mv)) * (g.mh * (g.nh / g.mh)) := by ring
    _ = g.nv * g.nh := by rw [hnv, hnh]

/-- **Smaller physical aperture of Compact RIS**: whenever the Compact RIS unit-cell area is at
most $(N / M) A_p$, its total aperture area is at most the full FRIS aperture area $A_T$. -/
theorem apertureArea_le_totalArea (c : CompactRISArray g)
    (hunit : c.unitArea ≤ (((g.nv / g.mv) * (g.nh / g.mh) : ℕ) : ℝ) * g.unitArea) :
    c.apertureArea ≤ g.totalArea := by
  rw [apertureArea_def, g.totalArea_def]
  calc (g.activeElements : ℝ) * c.unitArea
      ≤ (g.activeElements : ℝ) * ((((g.nv / g.mv) * (g.nh / g.mh) : ℕ) : ℝ) * g.unitArea) :=
        mul_le_mul_of_nonneg_left hunit (Nat.cast_nonneg _)
    _ = ((g.activeElements * ((g.nv / g.mv) * (g.nh / g.mh)) : ℕ) : ℝ) * g.unitArea := by
        push_cast; ring
    _ = (g.totalCandidates : ℝ) * g.unitArea := by rw [activeElements_mul_subarea_eq]

/-- **Strict aperture area reduction of Compact RIS**: whenever the Compact RIS unit-cell area is
strictly less than $(N / M) A_p$, its aperture area is strictly smaller than $A_T$. -/
theorem apertureArea_lt_totalArea (c : CompactRISArray g)
    (hunit : c.unitArea < (((g.nv / g.mv) * (g.nh / g.mh) : ℕ) : ℝ) * g.unitArea) :
    c.apertureArea < g.totalArea := by
  rw [apertureArea_def, g.totalArea_def]
  calc (g.activeElements : ℝ) * c.unitArea
      < (g.activeElements : ℝ) * ((((g.nv / g.mv) * (g.nh / g.mh) : ℕ) : ℝ) * g.unitArea) :=
        mul_lt_mul_of_pos_left hunit (Nat.cast_pos.mpr g.activeElements_pos)
    _ = ((g.activeElements * ((g.nv / g.mv) * (g.nh / g.mh)) : ℕ) : ℝ) * g.unitArea := by
        push_cast; ring
    _ = (g.totalCandidates : ℝ) * g.unitArea := by rw [activeElements_mul_subarea_eq]

private lemma nat_subarea_coord_dist_le {na nb q_a q_b b : ℕ}
    (hb : 1 ≤ b) (ha : na / b = q_a) (hb_eq : nb / b = q_b) :
    |((q_a : ℝ) - (q_b : ℝ))| ≤ |((na : ℝ) - (nb : ℝ))| := by
  have hna : na = q_a * b + na % b := by
    rw [← ha, mul_comm]; exact (Nat.div_add_mod na b).symm
  have hnb : nb = q_b * b + nb % b := by
    rw [← hb_eq, mul_comm]; exact (Nat.div_add_mod nb b).symm
  have hra : na % b < b := Nat.mod_lt na hb
  have hrb : nb % b < b := Nat.mod_lt nb hb
  rcases lt_trichotomy q_a q_b with hlt | rfl | hgt
  · have hmul_b : b ≤ (q_b - q_a) * b := by
      simpa using Nat.mul_le_mul_right b (Nat.sub_pos_of_lt hlt)
    have hmul2 : q_b - q_a - 1 ≤ (q_b - q_a - 1) * b := by
      simpa using Nat.mul_le_mul_left (q_b - q_a - 1) hb
    have hdist : (q_b - q_a) * b + q_a * b = q_b * b := by
      rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right b hlt.le)]
    have hdist2 : (q_b - q_a - 1) * b + b = (q_b - q_a) * b := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel hmul_b]
    have hstep : na + (q_b - q_a) ≤ nb := by omega
    have hcast : (na : ℝ) + ((q_b : ℝ) - (q_a : ℝ)) ≤ (nb : ℝ) := by
      have h1 : ((na + (q_b - q_a) : ℕ) : ℝ) ≤ (nb : ℝ) := Nat.cast_le.mpr hstep
      rw [Nat.cast_add, Nat.cast_sub hlt.le] at h1
      exact h1
    have hq_lt : (q_a : ℝ) < (q_b : ℝ) := Nat.cast_lt.mpr hlt
    rw [abs_of_neg (sub_neg.mpr hq_lt), abs_of_neg (by linarith)]
    linarith
  · simp
  · have hmul_b : b ≤ (q_a - q_b) * b := by
      simpa using Nat.mul_le_mul_right b (Nat.sub_pos_of_lt hgt)
    have hmul2 : q_a - q_b - 1 ≤ (q_a - q_b - 1) * b := by
      simpa using Nat.mul_le_mul_left (q_a - q_b - 1) hb
    have hdist : (q_a - q_b) * b + q_b * b = q_a * b := by
      rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right b hgt.le)]
    have hdist2 : (q_a - q_b - 1) * b + b = (q_a - q_b) * b := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel hmul_b]
    have hstep : nb + (q_a - q_b) ≤ na := by omega
    have hcast : (nb : ℝ) + ((q_a : ℝ) - (q_b : ℝ)) ≤ (na : ℝ) := by
      have h1 : ((nb + (q_a - q_b) : ℕ) : ℝ) ≤ (na : ℝ) := Nat.cast_le.mpr hstep
      rw [Nat.cast_add, Nat.cast_sub hgt.le] at h1
      exact h1
    have hq_lt : (q_b : ℝ) < (q_a : ℝ) := Nat.cast_lt.mpr hgt
    rw [abs_of_pos (sub_pos.mpr hq_lt), abs_of_pos (by linarith)]
    linarith

/-- **Pairwise spacing contraction of Compact RIS relative to any valid FRIS/Conventional RIS
configuration**: whenever $d_{\mathrm{H}}^{\mathrm{comp}} \le d_{\mathrm{H}}$ and
$d_{\mathrm{V}}^{\mathrm{comp}} \le d_{\mathrm{V}}$, every pair of elements in the Compact RIS
array has Euclidean separation at most that of any valid active configuration `cfg : ActiveConfig g`
(in particular `g.conventionalRISConfig`). -/
theorem dist_pos_le_activeConfig (c : CompactRISArray g)
    (hh : c.dhComp ≤ g.dh) (hv : c.dvComp ≤ g.dv)
    (cfg : ActiveConfig g) (a b : Fin g.activeElements) :
    dist (c.pos a) (c.pos b) ≤ dist (cfg.activePos a) (cfg.activePos b) := by
  have ha_sub := (g.mem_subareaOf a (cfg.select a)).mp (cfg.in_subarea a)
  have hb_sub := (g.mem_subareaOf b (cfg.select b)).mp (cfg.in_subarea b)
  have h0_nat :
      |((a.1 % g.mh : ℕ) : ℝ) - ((b.1 % g.mh : ℕ) : ℝ)| ≤
        |(((cfg.select a).1 % g.nh : ℕ) : ℝ) - (((cfg.select b).1 % g.nh : ℕ) : ℝ)| :=
    nat_subarea_coord_dist_le g.block_width_pos ha_sub.2 hb_sub.2
  have h1_nat :
      |((a.1 / g.mh : ℕ) : ℝ) - ((b.1 / g.mh : ℕ) : ℝ)| ≤
        |(((cfg.select a).1 / g.nh : ℕ) : ℝ) - (((cfg.select b).1 / g.nh : ℕ) : ℝ)| :=
    nat_subarea_coord_dist_le g.block_height_pos ha_sub.1 hb_sub.1
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · simp only [PiLp.sub_apply, Real.norm_eq_abs, pos_apply_zero, ActiveConfig.activePos_apply,
      FrisGeometry.presetCoord_apply_zero, ← sub_mul, abs_mul, abs_of_pos c.dhComp_pos,
      abs_of_pos g.dh_pos]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) c.dhComp_pos.le),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) g.dh_pos.le)]
    exact mul_le_mul h0_nat hh c.dhComp_pos.le (abs_nonneg _)
  · simp only [PiLp.sub_apply, Real.norm_eq_abs, pos_apply_one, ActiveConfig.activePos_apply,
      FrisGeometry.presetCoord_apply_one, ← sub_mul, abs_mul, abs_of_pos c.dvComp_pos,
      abs_of_pos g.dv_pos]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) c.dvComp_pos.le),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) g.dv_pos.le)]
    exact mul_le_mul h1_nat hv c.dvComp_pos.le (abs_nonneg _)

/-- Specialization of `CompactRISArray.dist_pos_le_activeConfig` to the Conventional RIS
subarea-center baseline `g.conventionalRISConfig`. -/
theorem dist_pos_le_conventionalRIS (c : CompactRISArray g)
    (hh : c.dhComp ≤ g.dh) (hv : c.dvComp ≤ g.dv)
    (a b : Fin g.activeElements) :
    dist (c.pos a) (c.pos b) ≤
      dist (g.conventionalRISConfig.activePos a) (g.conventionalRISConfig.activePos b) :=
  c.dist_pos_le_activeConfig hh hv g.conventionalRISConfig a b

/-- **Strict pairwise spacing contraction for distinct elements**: when
$d_{\mathrm{H}}^{\mathrm{comp}} < d_{\mathrm{H}}$ and
$d_{\mathrm{V}}^{\mathrm{comp}} < d_{\mathrm{V}}$, every pair of distinct elements is strictly
closer in the Compact RIS array than in any valid active configuration `cfg : ActiveConfig g`
(including `g.conventionalRISConfig`). -/
theorem dist_pos_lt_activeConfig (c : CompactRISArray g)
    (hh : c.dhComp < g.dh) (hv : c.dvComp < g.dv)
    (cfg : ActiveConfig g) {a b : Fin g.activeElements} (hab : a ≠ b) :
    dist (c.pos a) (c.pos b) < dist (cfg.activePos a) (cfg.activePos b) := by
  have ha_sub := (g.mem_subareaOf a (cfg.select a)).mp (cfg.in_subarea a)
  have hb_sub := (g.mem_subareaOf b (cfg.select b)).mp (cfg.in_subarea b)
  have h0_nat :
      |((a.1 % g.mh : ℕ) : ℝ) - ((b.1 % g.mh : ℕ) : ℝ)| ≤
        |(((cfg.select a).1 % g.nh : ℕ) : ℝ) - (((cfg.select b).1 % g.nh : ℕ) : ℝ)| :=
    nat_subarea_coord_dist_le g.block_width_pos ha_sub.2 hb_sub.2
  have h1_nat :
      |((a.1 / g.mh : ℕ) : ℝ) - ((b.1 / g.mh : ℕ) : ℝ)| ≤
        |(((cfg.select a).1 / g.nh : ℕ) : ℝ) - (((cfg.select b).1 / g.nh : ℕ) : ℝ)| :=
    nat_subarea_coord_dist_le g.block_height_pos ha_sub.1 hb_sub.1
  have h0_sq :
      ‖(c.pos a - c.pos b) 0‖ ^ 2 ≤ ‖(cfg.activePos a - cfg.activePos b) 0‖ ^ 2 := by
    simp only [PiLp.sub_apply, Real.norm_eq_abs, pos_apply_zero, ActiveConfig.activePos_apply,
      FrisGeometry.presetCoord_apply_zero, ← sub_mul, abs_mul, abs_of_pos c.dhComp_pos,
      abs_of_pos g.dh_pos]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) c.dhComp_pos.le),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) g.dh_pos.le)]
    exact mul_le_mul h0_nat hh.le c.dhComp_pos.le (abs_nonneg _)
  have h1_sq :
      ‖(c.pos a - c.pos b) 1‖ ^ 2 ≤ ‖(cfg.activePos a - cfg.activePos b) 1‖ ^ 2 := by
    simp only [PiLp.sub_apply, Real.norm_eq_abs, pos_apply_one, ActiveConfig.activePos_apply,
      FrisGeometry.presetCoord_apply_one, ← sub_mul, abs_mul, abs_of_pos c.dvComp_pos,
      abs_of_pos g.dv_pos]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) c.dvComp_pos.le),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) g.dv_pos.le)]
    exact mul_le_mul h1_nat hv.le c.dvComp_pos.le (abs_nonneg _)
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  by_cases hmod : a.1 % g.mh = b.1 % g.mh
  · have hdiv : a.1 / g.mh ≠ b.1 / g.mh := by
      intro hdiv_eq
      apply hab; apply Fin.ext
      rw [← Nat.div_add_mod a.1 g.mh, ← Nat.div_add_mod b.1 g.mh, hdiv_eq, hmod]
    have hpos_q : 0 < |((a.1 / g.mh : ℕ) : ℝ) - ((b.1 / g.mh : ℕ) : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hdiv))
    have h1_lt :
        ‖(c.pos a - c.pos b) 1‖ ^ 2 < ‖(cfg.activePos a - cfg.activePos b) 1‖ ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, pos_apply_one, ActiveConfig.activePos_apply,
        FrisGeometry.presetCoord_apply_one, ← sub_mul, abs_mul, abs_of_pos c.dvComp_pos,
        abs_of_pos g.dv_pos]
      refine sq_lt_sq.mpr ?_
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) c.dvComp_pos.le),
        abs_of_nonneg (mul_nonneg (abs_nonneg _) g.dv_pos.le)]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hv hpos_q)
        (mul_le_mul_of_nonneg_right h1_nat g.dv_pos.le)
    linarith
  · have hpos_q : 0 < |((a.1 % g.mh : ℕ) : ℝ) - ((b.1 % g.mh : ℕ) : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hmod))
    have h0_lt :
        ‖(c.pos a - c.pos b) 0‖ ^ 2 < ‖(cfg.activePos a - cfg.activePos b) 0‖ ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, pos_apply_zero, ActiveConfig.activePos_apply,
        FrisGeometry.presetCoord_apply_zero, ← sub_mul, abs_mul, abs_of_pos c.dhComp_pos,
        abs_of_pos g.dh_pos]
      refine sq_lt_sq.mpr ?_
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) c.dhComp_pos.le),
        abs_of_nonneg (mul_nonneg (abs_nonneg _) g.dh_pos.le)]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hh hpos_q)
        (mul_le_mul_of_nonneg_right h0_nat g.dh_pos.le)
    linarith

end CompactRISArray

/-! ### Section V Compact RIS Benchmark Instantiation -/

/-- Concrete Section V Compact RIS baseline ($M = 16$ elements in a $4 \times 4$ array with
dense sub-half-wavelength spacing $d_{\mathrm{H}}^{\mathrm{comp}} = d_{\mathrm{V}}^{\mathrm{comp}}
= \lambda / 4 = 0.03125\,\mathrm{m} \le \lambda / 2$). -/
def sectionVCompactRIS : CompactRISArray sectionVFrisGeometry where
  dhComp := sectionVFrisGeometry.wavelength / 4
  dvComp := sectionVFrisGeometry.wavelength / 4
  dhComp_pos := by norm_num
  dvComp_pos := by norm_num
  dhComp_le_half_wavelength := by norm_num
  dvComp_le_half_wavelength := by norm_num

/-- Defining formula for `sectionVCompactRIS`. -/
theorem sectionVCompactRIS_def :
    sectionVCompactRIS =
      { dhComp := sectionVFrisGeometry.wavelength / 4,
        dvComp := sectionVFrisGeometry.wavelength / 4,
        dhComp_pos := by norm_num, dvComp_pos := by norm_num,
        dhComp_le_half_wavelength := by norm_num, dvComp_le_half_wavelength := by norm_num } := by
  rw [sectionVCompactRIS]

@[simp] theorem sectionVCompactRIS_dhComp :
    sectionVCompactRIS.dhComp = sectionVFrisGeometry.wavelength / 4 := by rw [sectionVCompactRIS]

@[simp] theorem sectionVCompactRIS_dvComp :
    sectionVCompactRIS.dvComp = sectionVFrisGeometry.wavelength / 4 := by rw [sectionVCompactRIS]

/-- Physical aperture area of `sectionVCompactRIS` equals $0.015625\,\mathrm{m}^2$. -/
theorem sectionVCompactRIS_apertureArea : sectionVCompactRIS.apertureArea = 0.015625 := by
  rw [CompactRISArray.apertureArea_def, CompactRISArray.unitArea_def, sectionVCompactRIS_dhComp,
    sectionVCompactRIS_dvComp, sectionVFrisGeometry_activeElements, sectionVFrisGeometry_wavelength]
  norm_num

/-- `sectionVCompactRIS` has strictly smaller aperture area ($0.015625\,\mathrm{m}^2$) than
`sectionVFrisGeometry.totalArea` ($4\,\mathrm{m}^2$). -/
theorem sectionVCompactRIS_apertureArea_lt_totalArea :
    sectionVCompactRIS.apertureArea < sectionVFrisGeometry.totalArea := by
  rw [sectionVCompactRIS_apertureArea, sectionVFrisGeometry_totalArea]
  norm_num

/-- On Section V parameters, every pair of distinct elements in `sectionVCompactRIS` has
strictly smaller Euclidean spacing than in any valid active configuration `cfg` (including
`sectionVFrisGeometry.conventionalRISConfig`). -/
theorem sectionVCompactRIS_dist_lt_activeConfig
    (cfg : ActiveConfig sectionVFrisGeometry)
    {a b : Fin sectionVFrisGeometry.activeElements} (hab : a ≠ b) :
    dist (sectionVCompactRIS.pos a) (sectionVCompactRIS.pos b) <
      dist (cfg.activePos a) (cfg.activePos b) := by
  refine sectionVCompactRIS.dist_pos_lt_activeConfig ?_ ?_ cfg hab
  · simp only [sectionVCompactRIS_dhComp, sectionVFrisGeometry_dh, sectionVFrisGeometry_wavelength]
    norm_num
  · simp only [sectionVCompactRIS_dvComp, sectionVFrisGeometry_dv, sectionVFrisGeometry_wavelength]
    norm_num

end Papers.arxiv_2511_18675
