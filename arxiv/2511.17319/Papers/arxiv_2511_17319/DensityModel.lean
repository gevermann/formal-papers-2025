module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipan Wang, Tianxiang Zhu, Tianyu Jia,
   Yibo Lin, Runsheng Wang, and Ru Huang,
   "ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC",
   arXiv:2511.17319 (v1), https://arxiv.org/abs/2511.17319v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_17319.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Basic.Sign.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bell-Shaped Density Model for 2.5D-IC Chiplet Placement (`arXiv:2511.17319v1`)

Exact 1D and 2D geometric bin-chiplet overlap, its identification with 1D and 2D Lebesgue
measure, failure of differentiability of the unsmoothed overlap, the `C^1` piecewise-quadratic
bell-shaped potential function (Hsu–Chang 2012), and the smooth bin density `D_b(x, y, θ)` from
Section II-D (`\label{equ:dens}`, `Doc/prelim.tex` lines 113–120) of
Wang–Zhu–Jia–Lin–Wang–Huang (*ATMPlace*, `arXiv:2511.17319v1`).

## Main declarations

* **Exact 1D and 2D geometric overlap**:
  `ChipletPlacement.plainOverlap1D`, `ChipletPlacement.plainOverlap1D_nonneg`,
  `ChipletPlacement.plainOverlap1D_symm`, `ChipletPlacement.plainOverlap1D_translate`,
  `ChipletPlacement.plainOverlap1D_self`, `ChipletPlacement.plainOverlap1D_eq_zero_of_separated`,
  `ChipletPlacement.plainOverlap1D_eq_zero_iff_of_pos`,
  `ChipletPlacement.plainOverlap1D_le_left`, `ChipletPlacement.plainOverlap1D_le_right`,
  `ChipletPlacement.plainOverlap1D_eq_measure`,
  `ChipletPlacement.not_differentiableAt_plainOverlap1D_self`,
  `ChipletPlacement.plainOverlapArea`, `ChipletPlacement.plainOverlapArea_nonneg`,
  `ChipletPlacement.plainOverlapArea_symm`, `ChipletPlacement.plainOverlapArea_le_binArea`,
  `ChipletPlacement.plainOverlapArea_le_chipletArea`, `ChipletPlacement.rectRegion`,
  `ChipletPlacement.plainOverlapArea_eq_volume_prod`,
  `ChipletPlacement.plainOverlapArea_eq_volume_euclideanSpace`.
* **Smooth `C^1` bell-shaped potential function**:
  `ChipletPlacement.bellPotential1D`, `ChipletPlacement.bellPotential1D_zero`,
  `ChipletPlacement.bellPotential1D_at_d1`, `ChipletPlacement.bellPotential1D_at_d2`,
  `ChipletPlacement.bellPotential1D_nonneg`, `ChipletPlacement.bellPotential1D_le_one`,
  `ChipletPlacement.bellPotential1D_even`, `ChipletPlacement.bellPotential1D_pos_iff`,
  `ChipletPlacement.bellPotential1D_eq_zero_iff`,
  `ChipletPlacement.bellPotential1D_antitoneOn_Ici`,
  `ChipletPlacement.hasDerivAt_bellPotential1D`,
  `ChipletPlacement.differentiable_bellPotential1D`,
  `ChipletPlacement.contDiff_bellPotential1D`,
  `ChipletPlacement.continuous_bellPotential1D`,
  `ChipletPlacement.intervalIntegral_bellPotential1D`,
  `ChipletPlacement.integral_bellPotential1D`.
* **Bin overlap and bin density `D_b(x, y, θ)`**:
  `ChipletPlacement.bellOverlapX`, `ChipletPlacement.bellOverlapY`,
  `ChipletPlacement.bellNormFactor`, `ChipletPlacement.binDensity`,
  `ChipletPlacement.binDensity_nonneg`, `ChipletPlacement.binDensity_translate`,
  `ChipletPlacement.binDensity_zero_of_all_separated`,
  `ChipletPlacement.binDensity_le_sum_weights`, `ChipletPlacement.sum_binDensity_bellNormFactor`,
  `ChipletPlacement.differentiable_binDensity_x`, `ChipletPlacement.differentiable_binDensity_y`,
  `ChipletPlacement.contDiff_binDensity_x`, `ChipletPlacement.contDiff_binDensity_y`.
* **Verification on `twoChipletBenchmark`**:
  `ChipletPlacement.twoChipletBinX`, `ChipletPlacement.twoChipletBinY`,
  `ChipletPlacement.twoChipletBenchmark_plainOverlapArea`,
  `ChipletPlacement.binDensity_twoChipletBenchmark`,
  `ChipletPlacement.binDensity_twoChipletBenchmark_normalized`,
  `ChipletPlacement.binDensity_twoChipletBenchmark_separated`.

## Source correspondence

* `Doc/prelim.tex`, Section II-D (`\label{equ:dens}`,
  lines 113–120): smooth bell-shaped overlap functions `P_x(b, C_i)`, `P_y(b, C_i)`,
  normalization factor `D_i`, and bin density `D_b(x, y, θ)` replacing non-differentiable
  exact rectangle overlap.
* `Doc/result.tex`, Table III (`\label{tab:cases}`, line 39) &
  `\label{fig:layouts}` (line 326): `twoChipletBenchmark` verification.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ChipletPlacement

/-! ### 1. Exact 1D and 2D geometric overlap and Lebesgue measure -/

section PlainOverlap

/-- Exact 1D interval overlap length between `[c₁ - w₁ / 2, c₁ + w₁ / 2]` and
`[c₂ - w₂ / 2, c₂ + w₂ / 2]`. -/
def plainOverlap1D (c₁ w₁ c₂ w₂ : ℝ) : ℝ :=
  max 0 (min (c₁ + w₁ / 2) (c₂ + w₂ / 2) - max (c₁ - w₁ / 2) (c₂ - w₂ / 2))

/-- Definitional expansion of `plainOverlap1D`. -/
theorem plainOverlap1D_def (c₁ w₁ c₂ w₂ : ℝ) :
    plainOverlap1D c₁ w₁ c₂ w₂ =
      max 0 (min (c₁ + w₁ / 2) (c₂ + w₂ / 2) - max (c₁ - w₁ / 2) (c₂ - w₂ / 2)) := rfl

/-- Exact 1D overlap length is always nonnegative. -/
theorem plainOverlap1D_nonneg (c₁ w₁ c₂ w₂ : ℝ) : 0 ≤ plainOverlap1D c₁ w₁ c₂ w₂ :=
  le_max_left 0 _

/-- Exact 1D overlap length is symmetric in its two intervals. -/
theorem plainOverlap1D_symm (c₁ w₁ c₂ w₂ : ℝ) :
    plainOverlap1D c₁ w₁ c₂ w₂ = plainOverlap1D c₂ w₂ c₁ w₁ := by
  simp only [plainOverlap1D_def, min_comm, max_comm]

/-- Exact 1D overlap length is invariant under simultaneous translation of both centers. -/
@[simp]
theorem plainOverlap1D_translate (c₁ w₁ c₂ w₂ d : ℝ) :
    plainOverlap1D (c₁ + d) w₁ (c₂ + d) w₂ = plainOverlap1D c₁ w₁ c₂ w₂ := by
  simp only [plainOverlap1D_def]
  rw [show c₁ + d + w₁ / 2 = (c₁ + w₁ / 2) + d by ring,
    show c₂ + d + w₂ / 2 = (c₂ + w₂ / 2) + d by ring,
    show c₁ + d - w₁ / 2 = (c₁ - w₁ / 2) + d by ring,
    show c₂ + d - w₂ / 2 = (c₂ - w₂ / 2) + d by ring,
    min_add_add_right, max_add_add_right]
  ring_nf

/-- Self-overlap of a 1D interval of nonnegative width `w` equals `w`. -/
@[simp]
theorem plainOverlap1D_self (c : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    plainOverlap1D c w c w = w := by
  rw [plainOverlap1D_def, min_self, max_self]
  have hsub : c + w / 2 - (c - w / 2) = w := by ring
  rw [hsub, max_eq_right hw]

/-- When `|c₁ - c₂| ≥ (w₁ + w₂) / 2`, the two 1D intervals are separated (or touch at most at a
point) and `plainOverlap1D` vanishes. -/
theorem plainOverlap1D_eq_zero_of_separated {c₁ w₁ c₂ w₂ : ℝ}
    (hsep : (w₁ + w₂) / 2 ≤ |c₁ - c₂|) :
    plainOverlap1D c₁ w₁ c₂ w₂ = 0 := by
  rw [plainOverlap1D_def, max_eq_left_iff, sub_nonpos]
  rcases le_abs.mp hsep with h1 | h2
  · exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _))
  · exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-- For strictly positive widths `w₁, w₂ > 0`, `plainOverlap1D` vanishes if and only if the
centers are separated by at least `(w₁ + w₂) / 2`. -/
theorem plainOverlap1D_eq_zero_iff_of_pos {c₁ w₁ c₂ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    plainOverlap1D c₁ w₁ c₂ w₂ = 0 ↔ (w₁ + w₂) / 2 ≤ |c₁ - c₂| := by
  constructor
  · intro hzero
    rw [plainOverlap1D_def, max_eq_left_iff, sub_nonpos, min_le_iff] at hzero
    rcases hzero with hle | hle <;> rw [le_max_iff] at hle
    · rcases hle with h | h
      · linarith
      · exact le_abs.mpr (Or.inr (by linarith))
    · rcases hle with h | h
      · exact le_abs.mpr (Or.inl (by linarith))
      · linarith
  · exact plainOverlap1D_eq_zero_of_separated

/-- Exact 1D overlap is bounded above by the left interval width when `0 ≤ w₁`. -/
theorem plainOverlap1D_le_left (c₁ : ℝ) {w₁ : ℝ} (hw₁ : 0 ≤ w₁) (c₂ w₂ : ℝ) :
    plainOverlap1D c₁ w₁ c₂ w₂ ≤ w₁ := by
  rw [plainOverlap1D_def]
  refine max_le hw₁ ?_
  linarith [min_le_left (c₁ + w₁ / 2) (c₂ + w₂ / 2), le_max_left (c₁ - w₁ / 2) (c₂ - w₂ / 2)]

/-- Exact 1D overlap is bounded above by the right interval width when `0 ≤ w₂`. -/
theorem plainOverlap1D_le_right (c₁ w₁ c₂ : ℝ) {w₂ : ℝ} (hw₂ : 0 ≤ w₂) :
    plainOverlap1D c₁ w₁ c₂ w₂ ≤ w₂ := by
  rw [plainOverlap1D_symm]
  exact plainOverlap1D_le_left c₂ hw₂ c₁ w₁

/-- Exact 1D overlap equals the real Lebesgue measure of the intersection of the two closed
intervals `[c₁ - w₁ / 2, c₁ + w₁ / 2]` and `[c₂ - w₂ / 2, c₂ + w₂ / 2]`. -/
theorem plainOverlap1D_eq_measure (c₁ w₁ c₂ w₂ : ℝ) :
    plainOverlap1D c₁ w₁ c₂ w₂ =
      MeasureTheory.volume.real
        (Set.Icc (c₁ - w₁ / 2) (c₁ + w₁ / 2) ∩ Set.Icc (c₂ - w₂ / 2) (c₂ + w₂ / 2)) := by
  rw [Set.Icc_inter_Icc, Real.volume_real_Icc, plainOverlap1D_def, max_comm]

/-- Even for identical positive-width intervals, `x ↦ plainOverlap1D c w x w` fails to be
differentiable at `x = c` (left slope `+1` vs. right slope `-1`), motivating smooth bell-shaped
density smoothing. -/
theorem not_differentiableAt_plainOverlap1D_self (c : ℝ) {w : ℝ} (hw : 0 < w) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ plainOverlap1D c w x w) c := by
  intro hdiff
  have hR : HasDerivWithinAt (fun x : ℝ ↦ plainOverlap1D c w x w) (-1) (Set.Ici c) c := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ c + w - x) (-1) (Set.Ici c) c := by
      simpa using (hasDerivWithinAt_const c (Set.Ici c) (c + w)).fun_sub
        (hasDerivWithinAt_id c (Set.Ici c))
    refine hlin.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
    filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right c hw)] with x hx
    have hmin : min (c + w / 2) (x + w / 2) = c + w / 2 := min_eq_left (by linarith [hx.1])
    have hmax : max (c - w / 2) (x - w / 2) = x - w / 2 := max_eq_right (by linarith [hx.1])
    rw [plainOverlap1D_def, hmin, hmax]
    have hsub : c + w / 2 - (x - w / 2) = c + w - x := by ring
    rw [hsub, max_eq_right (by linarith [hx.2])]
  have hL : HasDerivWithinAt (fun x : ℝ ↦ plainOverlap1D c w x w) 1 (Set.Iic c) c := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ x + w - c) 1 (Set.Iic c) c := by
      simpa using ((hasDerivWithinAt_id c (Set.Iic c)).add_const w).sub_const c
    refine hlin.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self c hw)] with x hx
    have hmin : min (c + w / 2) (x + w / 2) = x + w / 2 := min_eq_right (by linarith [hx.2])
    have hmax : max (c - w / 2) (x - w / 2) = c - w / 2 := max_eq_left (by linarith [hx.2])
    rw [plainOverlap1D_def, hmin, hmax]
    have hsub : x + w / 2 - (c - w / 2) = x + w - c := by ring
    rw [hsub, max_eq_right (by linarith [hx.1])]
  have hR' := hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici c)
  have hL' := hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic c)
  have h1 : deriv (fun x : ℝ ↦ plainOverlap1D c w x w) c = -1 :=
    (hR'.derivWithin (uniqueDiffWithinAt_Ici c)).symm.trans
      (hR.derivWithin (uniqueDiffWithinAt_Ici c))
  have h2 : deriv (fun x : ℝ ↦ plainOverlap1D c w x w) c = 1 :=
    (hL'.derivWithin (uniqueDiffWithinAt_Iic c)).symm.trans
      (hL.derivWithin (uniqueDiffWithinAt_Iic c))
  linarith

/-- Exact 2D axis-aligned rectangular overlap area between a bin centered at `(bx, by_)` of size
`(bw, bh)` and a chiplet centered at `(cx, cy)` of size `(cw, ch)`. -/
def plainOverlapArea (bx bw by_ bh cx cw cy ch : ℝ) : ℝ :=
  plainOverlap1D bx bw cx cw * plainOverlap1D by_ bh cy ch

/-- Definitional expansion of `plainOverlapArea`. -/
theorem plainOverlapArea_def (bx bw by_ bh cx cw cy ch : ℝ) :
    plainOverlapArea bx bw by_ bh cx cw cy ch =
      plainOverlap1D bx bw cx cw * plainOverlap1D by_ bh cy ch := rfl

/-- Exact 2D overlap area is always nonnegative. -/
theorem plainOverlapArea_nonneg (bx bw by_ bh cx cw cy ch : ℝ) :
    0 ≤ plainOverlapArea bx bw by_ bh cx cw cy ch :=
  mul_nonneg (plainOverlap1D_nonneg _ _ _ _) (plainOverlap1D_nonneg _ _ _ _)

/-- Exact 2D overlap area is symmetric between the two rectangles. -/
theorem plainOverlapArea_symm (bx bw by_ bh cx cw cy ch : ℝ) :
    plainOverlapArea bx bw by_ bh cx cw cy ch =
      plainOverlapArea cx cw cy ch bx bw by_ bh := by
  simp only [plainOverlapArea_def, plainOverlap1D_symm]

/-- Exact 2D overlap area is invariant under simultaneous planar translation. -/
@[simp]
theorem plainOverlapArea_translate (bx bw by_ bh cx cw cy ch dx dy : ℝ) :
    plainOverlapArea (bx + dx) bw (by_ + dy) bh (cx + dx) cw (cy + dy) ch =
      plainOverlapArea bx bw by_ bh cx cw cy ch := by
  simp only [plainOverlapArea_def, plainOverlap1D_translate]

/-- Self-overlap area of a rectangle of nonnegative dimensions `(w, h)` equals `w * h`. -/
@[simp]
theorem plainOverlapArea_self (cx cy : ℝ) {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    plainOverlapArea cx w cy h cx w cy h = w * h := by
  rw [plainOverlapArea_def, plainOverlap1D_self cx hw, plainOverlap1D_self cy hh]

/-- Exact 2D overlap area vanishes when the two rectangles are separated along x. -/
theorem plainOverlapArea_eq_zero_of_separated_x {bx bw by_ bh cx cw cy ch : ℝ}
    (hsep : (bw + cw) / 2 ≤ |bx - cx|) :
    plainOverlapArea bx bw by_ bh cx cw cy ch = 0 := by
  rw [plainOverlapArea_def, plainOverlap1D_eq_zero_of_separated hsep, zero_mul]

/-- Exact 2D overlap area vanishes when the two rectangles are separated along y. -/
theorem plainOverlapArea_eq_zero_of_separated_y {bx bw by_ bh cx cw cy ch : ℝ}
    (hsep : (bh + ch) / 2 ≤ |by_ - cy|) :
    plainOverlapArea bx bw by_ bh cx cw cy ch = 0 := by
  rw [plainOverlapArea_def, plainOverlap1D_eq_zero_of_separated hsep, mul_zero]

/-- Exact 2D overlap area never exceeds the bin area `bw * bh` when `0 ≤ bw` and `0 ≤ bh`. -/
theorem plainOverlapArea_le_binArea (bx : ℝ) {bw : ℝ} (hbw : 0 ≤ bw) (by_ : ℝ) {bh : ℝ}
    (hbh : 0 ≤ bh) (cx cw cy ch : ℝ) :
    plainOverlapArea bx bw by_ bh cx cw cy ch ≤ bw * bh := by
  rw [plainOverlapArea_def]
  exact mul_le_mul (plainOverlap1D_le_left bx hbw cx cw)
    (plainOverlap1D_le_left by_ hbh cy ch) (plainOverlap1D_nonneg _ _ _ _) hbw

/-- Exact 2D overlap area never exceeds the chiplet area `cw * ch` when `0 ≤ cw` and `0 ≤ ch`. -/
theorem plainOverlapArea_le_chipletArea (bx bw by_ bh cx : ℝ) {cw : ℝ} (hcw : 0 ≤ cw)
    (cy : ℝ) {ch : ℝ} (hch : 0 ≤ ch) :
    plainOverlapArea bx bw by_ bh cx cw cy ch ≤ cw * ch := by
  rw [plainOverlapArea_symm]
  exact plainOverlapArea_le_binArea cx hcw cy hch bx bw by_ bh

/-- Axis-aligned closed rectangular region in `EuclideanSpace ℝ (Fin 2)` centered at `(cx, cy)`
with width `w` and height `h`. -/
def rectRegion (cx cy w h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (cx - w / 2) (cx + w / 2) ∧ p 1 ∈ Set.Icc (cy - h / 2) (cy + h / 2)}

/-- Definitional expansion of `rectRegion`. -/
theorem rectRegion_def (cx cy w h : ℝ) :
    rectRegion cx cy w h =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (cx - w / 2) (cx + w / 2) ∧
        p 1 ∈ Set.Icc (cy - h / 2) (cy + h / 2)} := rfl

@[simp]
theorem mem_rectRegion {cx cy w h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectRegion cx cy w h ↔
      p 0 ∈ Set.Icc (cx - w / 2) (cx + w / 2) ∧
      p 1 ∈ Set.Icc (cy - h / 2) (cy + h / 2) := Iff.rfl

/-- Exact 2D overlap area equals the 2D Lebesgue measure on `ℝ × ℝ` of the intersection of the
bin rectangle and chiplet rectangle. -/
theorem plainOverlapArea_eq_volume_prod (bx bw by_ bh cx cw cy ch : ℝ) :
    plainOverlapArea bx bw by_ bh cx cw cy ch =
      MeasureTheory.volume.real
        ((Set.Icc (bx - bw / 2) (bx + bw / 2) ×ˢ Set.Icc (by_ - bh / 2) (by_ + bh / 2)) ∩
         (Set.Icc (cx - cw / 2) (cx + cw / 2) ×ˢ Set.Icc (cy - ch / 2) (cy + ch / 2))) := by
  rw [plainOverlapArea_def, plainOverlap1D_eq_measure, plainOverlap1D_eq_measure,
    Set.prod_inter_prod, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
    ENNReal.toReal_mul]

/-- Exact 2D overlap area equals the 2D Lebesgue measure on `EuclideanSpace ℝ (Fin 2)` of the
intersection `rectRegion bx by_ bw bh ∩ rectRegion cx cy cw ch`. -/
theorem plainOverlapArea_eq_volume_euclideanSpace (bx bw by_ bh cx cw cy ch : ℝ) :
    plainOverlapArea bx bw by_ bh cx cw cy ch =
      MeasureTheory.volume.real (rectRegion bx by_ bw bh ∩ rectRegion cx cy cw ch) := by
  let a : Fin 2 → ℝ := fun i ↦
    if i = 0 then max (bx - bw / 2) (cx - cw / 2) else max (by_ - bh / 2) (cy - ch / 2)
  let b : Fin 2 → ℝ := fun i ↦
    if i = 0 then min (bx + bw / 2) (cx + cw / 2) else min (by_ + bh / 2) (cy + ch / 2)
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hpre : rectRegion bx by_ bw bh ∩ rectRegion cx cy cw ch = e ⁻¹' Set.Icc a b := by
    ext p
    simp only [Set.mem_inter_iff, mem_rectRegion, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, Fin.forall_fin_two]
    change (p 0 ∈ Set.Icc (bx - bw / 2) (bx + bw / 2) ∧
        p 1 ∈ Set.Icc (by_ - bh / 2) (by_ + bh / 2)) ∧
      (p 0 ∈ Set.Icc (cx - cw / 2) (cx + cw / 2) ∧
        p 1 ∈ Set.Icc (cy - ch / 2) (cy + ch / 2)) ↔
      (max (bx - bw / 2) (cx - cw / 2) ≤ p 0 ∧ max (by_ - bh / 2) (cy - ch / 2) ≤ p 1) ∧
      (p 0 ≤ min (bx + bw / 2) (cx + cw / 2) ∧ p 1 ≤ min (by_ + bh / 2) (cy + ch / 2))
    simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    tauto
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpres := hmp.measure_preimage (s := Set.Icc a b) measurableSet_Icc.nullMeasurableSet
  have hvol : MeasureTheory.volume (rectRegion bx by_ bw bh ∩ rectRegion cx cy cw ch) =
      MeasureTheory.volume (Set.Icc a b) := by
    rw [hpre]
    exact hpres
  rw [MeasureTheory.measureReal_def, hvol, Real.volume_Icc_pi, ENNReal.toReal_prod,
    Fin.prod_univ_two]
  simp only [a, b, ↓reduceIte, Fin.isValue, one_ne_zero, ENNReal.toReal_ofReal']
  rw [plainOverlapArea_def, plainOverlap1D_def, plainOverlap1D_def, max_comm 0, max_comm 0]

end PlainOverlap

/-! ### 2. Smooth `C^1` bell-shaped potential function -/

section BellPotential

/-- Smooth 1D bell-shaped potential function `p(|d|)` (Hsu–Chang 2012) for a chiplet of width `w`
and a bin of width `wb` at signed center offset `d`, with transition point `d₁ = w / 2 + wb`
and cutoff radius `d₂ = w / 2 + 2 * wb`. -/
def bellPotential1D (w wb d : ℝ) : ℝ :=
  let d1 := w / 2 + wb
  let d2 := w / 2 + 2 * wb
  let a := 4 / ((w + 2 * wb) * (w + 4 * wb))
  let b := 2 / (wb * (w + 4 * wb))
  if |d| ≤ d1 then 1 - a * |d| ^ 2
  else if |d| ≤ d2 then b * (|d| - d2) ^ 2
  else 0

/-- Definitional expansion of `bellPotential1D`. -/
theorem bellPotential1D_def (w wb d : ℝ) :
    bellPotential1D w wb d =
      let d1 := w / 2 + wb
      let d2 := w / 2 + 2 * wb
      let a := 4 / ((w + 2 * wb) * (w + 4 * wb))
      let b := 2 / (wb * (w + 4 * wb))
      if |d| ≤ d1 then 1 - a * |d| ^ 2
      else if |d| ≤ d2 then b * (|d| - d2) ^ 2
      else 0 := rfl

/-- The bell-shaped potential is an even function of the center offset `d`. -/
@[simp]
theorem bellPotential1D_even (w wb d : ℝ) :
    bellPotential1D w wb (-d) = bellPotential1D w wb d := by
  simp only [bellPotential1D_def, abs_neg]

/-- At zero offset (`d = 0`), the bell-shaped potential equals `1`. -/
@[simp]
theorem bellPotential1D_zero {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 ≤ wb) :
    bellPotential1D w wb 0 = 1 := by
  rw [bellPotential1D_def]
  have hd1 : (0 : ℝ) ≤ w / 2 + wb := by linarith
  simp [hd1]

/-- At the transition point `d = w / 2 + wb`, the bell-shaped potential equals
`2 * wb / (w + 4 * wb)`. -/
theorem bellPotential1D_at_d1 {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    bellPotential1D w wb (w / 2 + wb) = 2 * wb / (w + 4 * wb) := by
  have hd1_pos : 0 < w / 2 + wb := by linarith
  have h2_ne : w + 2 * wb ≠ 0 := by linarith
  have h4_ne : w + 4 * wb ≠ 0 := by linarith
  rw [bellPotential1D_def]
  dsimp only
  rw [abs_of_pos hd1_pos, ite_eq_left (by exact le_rfl)]
  field_simp [h2_ne, h4_ne]
  ring

/-- At the support cutoff `d = w / 2 + 2 * wb`, the bell-shaped potential vanishes. -/
theorem bellPotential1D_at_d2 {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    bellPotential1D w wb (w / 2 + 2 * wb) = 0 := by
  have hd2_pos : 0 < w / 2 + 2 * wb := by linarith
  have hnot : ¬ w / 2 + 2 * wb ≤ w / 2 + wb := by linarith
  rw [bellPotential1D_def]
  dsimp only
  rw [abs_of_pos hd2_pos, ite_eq_right hnot, ite_eq_left (by exact le_rfl)]
  ring

/-- Outside the interaction radius `w / 2 + 2 * wb`, the bell-shaped potential vanishes
identically. -/
theorem bellPotential1D_eq_zero_of_le {w wb d : ℝ} (hwb : 0 < wb)
    (hd : w / 2 + 2 * wb ≤ |d|) :
    bellPotential1D w wb d = 0 := by
  rw [bellPotential1D_def]
  dsimp only
  have hnot1 : ¬ |d| ≤ w / 2 + wb := by linarith
  rw [ite_eq_right hnot1]
  rcases eq_or_lt_of_le hd with heq | hlt
  · rw [← heq, ite_eq_left le_rfl]
    ring
  · rw [ite_eq_right hlt.not_ge]

/-- Strict positivity of `bellPotential1D` characterizes the open support `|d| < w / 2 + 2 * wb`. -/
theorem bellPotential1D_pos_iff {w wb d : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    0 < bellPotential1D w wb d ↔ |d| < w / 2 + 2 * wb := by
  have h2_pos : 0 < w + 2 * wb := by linarith
  have h4_pos : 0 < w + 4 * wb := by linarith
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    rw [bellPotential1D_eq_zero_of_le hwb hnot] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt
    rw [bellPotential1D_def]
    dsimp only
    split_ifs with h1 h2
    · have hsq : |d| ^ 2 ≤ (w / 2 + wb) ^ 2 := sq_le_sq' (by linarith [abs_nonneg d]) h1
      have ha_nonneg : 0 ≤ 4 / ((w + 2 * wb) * (w + 4 * wb)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq ha_nonneg
      have hval : 4 / ((w + 2 * wb) * (w + 4 * wb)) * (w / 2 + wb) ^ 2 =
          (w + 2 * wb) / (w + 4 * wb) := by
        field_simp [h2_pos.ne', h4_pos.ne']
        ring
      have hlt1 : (w + 2 * wb) / (w + 4 * wb) < 1 := by
        rw [div_lt_one h4_pos]
        linarith
      linarith
    · have hsq_pos : 0 < (|d| - (w / 2 + 2 * wb)) ^ 2 := sq_pos_of_ne_zero (by linarith)
      have hb_pos : 0 < 2 / (wb * (w + 4 * wb)) := by positivity
      exact mul_pos hb_pos hsq_pos
    · exfalso
      exact h2 hlt.le

/-- The bell-shaped potential is always nonnegative for `0 ≤ w` and `0 < wb`. -/
theorem bellPotential1D_nonneg {w wb d : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    0 ≤ bellPotential1D w wb d := by
  by_cases hd : |d| < w / 2 + 2 * wb
  · exact ((bellPotential1D_pos_iff hw hwb).mpr hd).le
  · rw [bellPotential1D_eq_zero_of_le hwb (not_lt.mp hd)]

/-- Vanishing of `bellPotential1D` characterizes the closed complement `w / 2 + 2 * wb ≤ |d|`. -/
theorem bellPotential1D_eq_zero_iff {w wb d : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    bellPotential1D w wb d = 0 ↔ w / 2 + 2 * wb ≤ |d| := by
  constructor
  · intro hzero
    by_contra hnot
    push Not at hnot
    have hpos := (bellPotential1D_pos_iff hw hwb).mpr hnot
    linarith
  · exact bellPotential1D_eq_zero_of_le hwb

private def bellPotential1DDerivAux (w wb d : ℝ) : ℝ :=
  let d1 := w / 2 + wb
  let d2 := w / 2 + 2 * wb
  let a := 4 / ((w + 2 * wb) * (w + 4 * wb))
  let b := 2 / (wb * (w + 4 * wb))
  if |d| ≤ d1 then -(2 * a * d)
  else if |d| ≤ d2 then 2 * b * (d - SignType.sign d * d2)
  else 0

private lemma bellPotential1D_eq_if_ordered {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) (d : ℝ) :
    bellPotential1D w wb d =
      if d ≤ -(w / 2 + 2 * wb) then 0
      else if d ≤ -(w / 2 + wb) then
        2 / (wb * (w + 4 * wb)) * (d + (w / 2 + 2 * wb)) ^ 2
      else if d ≤ w / 2 + wb then
        1 - 4 / ((w + 2 * wb) * (w + 4 * wb)) * d ^ 2
      else if d ≤ w / 2 + 2 * wb then
        2 / (wb * (w + 4 * wb)) * (d - (w / 2 + 2 * wb)) ^ 2
      else 0 := by
  have h2_ne : w + 2 * wb ≠ 0 := by linarith
  have h4_ne : w + 4 * wb ≠ 0 := by linarith
  rw [bellPotential1D_def]
  dsimp only
  by_cases hA : d ≤ -(w / 2 + 2 * wb)
  · rw [ite_eq_left hA]
    rcases eq_or_lt_of_le hA with rfl | hlt
    · rw [abs_neg, abs_of_pos (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl]
      ring
    · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith),
        ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith)]
  · by_cases hB : d ≤ -(w / 2 + wb)
    · rw [ite_eq_right hA, ite_eq_left hB]
      rcases eq_or_lt_of_le hB with rfl | hlt
      · rw [abs_neg, abs_of_pos (by linarith), ite_eq_left le_rfl]
        field_simp [hwb.ne', h2_ne, h4_ne]; ring
      · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith),
          ite_eq_left (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
        ring
    · by_cases hC : d ≤ w / 2 + wb
      · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC,
          ite_eq_left (abs_le.mpr ⟨by linarith, hC⟩), sq_abs]
      · by_cases hD : d ≤ w / 2 + 2 * wb
        · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_left hD,
            ite_eq_right (by rw [abs_of_pos (by linarith)]; exact hC),
            ite_eq_left (by rw [abs_of_pos (by linarith)]; exact hD), abs_of_pos (by linarith)]
        · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hD,
            ite_eq_right (by rw [abs_of_pos (by linarith)]; exact hC),
            ite_eq_right (by rw [abs_of_pos (by linarith)]; exact hD)]

private lemma bellPotential1DDerivAux_eq_if_ordered {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb)
    (d : ℝ) :
    bellPotential1DDerivAux w wb d =
      if d ≤ -(w / 2 + 2 * wb) then 0
      else if d ≤ -(w / 2 + wb) then
        2 * (2 / (wb * (w + 4 * wb))) * (d + (w / 2 + 2 * wb))
      else if d ≤ w / 2 + wb then
        -(2 * (4 / ((w + 2 * wb) * (w + 4 * wb))) * d)
      else if d ≤ w / 2 + 2 * wb then
        2 * (2 / (wb * (w + 4 * wb))) * (d - (w / 2 + 2 * wb))
      else 0 := by
  have h2_ne : w + 2 * wb ≠ 0 := by linarith
  have h4_ne : w + 4 * wb ≠ 0 := by linarith
  rw [bellPotential1DDerivAux]
  by_cases hA : d ≤ -(w / 2 + 2 * wb)
  · rw [ite_eq_left hA]
    have hs : (SignType.sign d : ℝ) = -1 := by simp [show d < 0 by linarith]
    rcases eq_or_lt_of_le hA with rfl | hlt
    · rw [abs_neg, abs_of_pos (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl, hs]
      ring
    · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith),
        ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith)]
  · by_cases hB : d ≤ -(w / 2 + wb)
    · rw [ite_eq_right hA, ite_eq_left hB]
      have hs : (SignType.sign d : ℝ) = -1 := by simp [show d < 0 by linarith]
      rcases eq_or_lt_of_le hB with rfl | hlt
      · rw [abs_neg, abs_of_pos (by linarith), ite_eq_left le_rfl]
        field_simp [hwb.ne', h2_ne, h4_ne]; ring
      · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith),
          ite_eq_left (by rw [abs_of_neg (by linarith)]; linarith), hs]
        ring
    · by_cases hC : d ≤ w / 2 + wb
      · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC,
          ite_eq_left (abs_le.mpr ⟨by linarith, hC⟩)]
      · by_cases hD : d ≤ w / 2 + 2 * wb
        · have hs : (SignType.sign d : ℝ) = 1 := by simp [show 0 < d by linarith]
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_left hD,
            ite_eq_right (by rw [abs_of_pos (by linarith)]; exact hC),
            ite_eq_left (by rw [abs_of_pos (by linarith)]; exact hD), hs]
          ring
        · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hD,
            ite_eq_right (by rw [abs_of_pos (by linarith)]; exact hC),
            ite_eq_right (by rw [abs_of_pos (by linarith)]; exact hD)]

private lemma continuous_five_pieces {c1 c2 c3 c4 : ℝ} {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (hc12 : c1 ≤ c2) (hc23 : c2 ≤ c3) (hc34 : c3 ≤ c4)
    (hf0 : Continuous f0) (hf1 : Continuous f1) (hf2 : Continuous f2)
    (hf3 : Continuous f3) (hf4 : Continuous f4)
    (hm1 : f0 c1 = f1 c1) (hm2 : f1 c2 = f2 c2) (hm3 : f2 c3 = f3 c3) (hm4 : f3 c4 = f4 c4) :
    Continuous (fun d : ℝ ↦
      if d ≤ c1 then f0 d
      else if d ≤ c2 then f1 d
      else if d ≤ c3 then f2 d
      else if d ≤ c4 then f3 d
      else f4 d) := by
  have p4 : Continuous (fun d : ℝ ↦ if d ≤ c4 then f3 d else f4 d) :=
    Continuous.if_le hf3 hf4 continuous_id continuous_const fun d hd ↦ by rw [hd]; exact hm4
  have p3 : Continuous (fun d : ℝ ↦
      if d ≤ c3 then f2 d else if d ≤ c4 then f3 d else f4 d) :=
    Continuous.if_le hf2 p4 continuous_id continuous_const fun d hd ↦ by
      rw [ite_eq_left (hd.le.trans hc34), hd]; exact hm3
  have p2 : Continuous (fun d : ℝ ↦
      if d ≤ c2 then f1 d else if d ≤ c3 then f2 d else if d ≤ c4 then f3 d else f4 d) :=
    Continuous.if_le hf1 p3 continuous_id continuous_const fun d hd ↦ by
      rw [ite_eq_left (hd.le.trans hc23), hd]; exact hm2
  exact Continuous.if_le hf0 p2 continuous_id continuous_const fun d hd ↦ by
    rw [ite_eq_left (hd.le.trans hc12), hd]; exact hm1

private lemma continuous_bellPotential1D_aux {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    Continuous (bellPotential1D w wb) := by
  have h2_ne : w + 2 * wb ≠ 0 := by linarith
  have h4_ne : w + 4 * wb ≠ 0 := by linarith
  have hc := continuous_five_pieces
    (c1 := -(w / 2 + 2 * wb)) (c2 := -(w / 2 + wb)) (c3 := w / 2 + wb) (c4 := w / 2 + 2 * wb)
    (f0 := fun _ ↦ 0) (f1 := fun d ↦ 2 / (wb * (w + 4 * wb)) * (d + (w / 2 + 2 * wb)) ^ 2)
    (f2 := fun d ↦ 1 - 4 / ((w + 2 * wb) * (w + 4 * wb)) * d ^ 2)
    (f3 := fun d ↦ 2 / (wb * (w + 4 * wb)) * (d - (w / 2 + 2 * wb)) ^ 2) (f4 := fun _ ↦ 0)
    (by linarith) (by linarith) (by linarith)
    continuous_const (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    (by ring) (by field_simp [hwb.ne', h2_ne, h4_ne]; ring)
    (by field_simp [hwb.ne', h2_ne, h4_ne]; ring) (by ring)
  exact hc.congr fun d ↦ (bellPotential1D_eq_if_ordered hw hwb d).symm

private lemma continuous_bellPotential1DDerivAux {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    Continuous (bellPotential1DDerivAux w wb) := by
  have h2_ne : w + 2 * wb ≠ 0 := by linarith
  have h4_ne : w + 4 * wb ≠ 0 := by linarith
  have hc := continuous_five_pieces
    (c1 := -(w / 2 + 2 * wb)) (c2 := -(w / 2 + wb)) (c3 := w / 2 + wb) (c4 := w / 2 + 2 * wb)
    (f0 := fun _ ↦ 0) (f1 := fun d ↦ 2 * (2 / (wb * (w + 4 * wb))) * (d + (w / 2 + 2 * wb)))
    (f2 := fun d ↦ -(2 * (4 / ((w + 2 * wb) * (w + 4 * wb))) * d))
    (f3 := fun d ↦ 2 * (2 / (wb * (w + 4 * wb))) * (d - (w / 2 + 2 * wb))) (f4 := fun _ ↦ 0)
    (by linarith) (by linarith) (by linarith)
    continuous_const (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    (by ring) (by field_simp [hwb.ne', h2_ne, h4_ne]; ring)
    (by field_simp [hwb.ne', h2_ne, h4_ne]; ring) (by ring)
  exact hc.congr fun d ↦ (bellPotential1DDerivAux_eq_if_ordered hw hwb d).symm

private lemma hasDerivAt_bellPotential1D_open {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) {d : ℝ}
    (h1 : d ≠ -(w / 2 + 2 * wb)) (h2 : d ≠ -(w / 2 + wb))
    (h3 : d ≠ w / 2 + wb) (h4 : d ≠ w / 2 + 2 * wb) :
    HasDerivAt (bellPotential1D w wb) (bellPotential1DDerivAux w wb d) d := by
  rcases lt_or_gt_of_ne h1 with hA | hA
  · rw [bellPotential1DDerivAux_eq_if_ordered hw hwb, ite_eq_left hA.le]
    refine (hasDerivAt_const d (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hA] with u hu
    rw [bellPotential1D_eq_if_ordered hw hwb, ite_eq_left hu.le]
  · rcases lt_or_gt_of_ne h2 with hB | hB
    · rw [bellPotential1DDerivAux_eq_if_ordered hw hwb, ite_eq_right hA.not_ge, ite_eq_left hB.le]
      have hp : HasDerivAt
          (fun u : ℝ ↦ 2 / (wb * (w + 4 * wb)) * (u + (w / 2 + 2 * wb)) ^ 2)
          (2 * (2 / (wb * (w + 4 * wb))) * (d + (w / 2 + 2 * wb))) d := by
        have hlin := (hasDerivAt_id d).add_const (w / 2 + 2 * wb)
        refine ((hlin.pow 2).const_mul (2 / (wb * (w + 4 * wb)))).congr_deriv ?_
        dsimp only [id_eq]; ring
      refine hp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hA hB] with u hu
      rw [bellPotential1D_eq_if_ordered hw hwb, ite_eq_right hu.1.not_ge, ite_eq_left hu.2.le]
    · rcases lt_or_gt_of_ne h3 with hC | hC
      · rw [bellPotential1DDerivAux_eq_if_ordered hw hwb, ite_eq_right (by linarith),
          ite_eq_right hB.not_ge, ite_eq_left hC.le]
        have hp : HasDerivAt (fun u : ℝ ↦ 1 - 4 / ((w + 2 * wb) * (w + 4 * wb)) * u ^ 2)
            (-(2 * (4 / ((w + 2 * wb) * (w + 4 * wb))) * d)) d := by
          have hpow := ((hasDerivAt_id d).pow 2).const_mul (4 / ((w + 2 * wb) * (w + 4 * wb)))
          refine (hpow.const_sub 1).congr_deriv (by dsimp only [id_eq]; ring)
        refine hp.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hB hC] with u hu
        rw [bellPotential1D_eq_if_ordered hw hwb, ite_eq_right (by linarith [hu.1]),
          ite_eq_right hu.1.not_ge, ite_eq_left hu.2.le]
      · rcases lt_or_gt_of_ne h4 with hD | hD
        · rw [bellPotential1DDerivAux_eq_if_ordered hw hwb, ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_right hC.not_ge, ite_eq_left hD.le]
          have hp : HasDerivAt
              (fun u : ℝ ↦ 2 / (wb * (w + 4 * wb)) * (u - (w / 2 + 2 * wb)) ^ 2)
              (2 * (2 / (wb * (w + 4 * wb))) * (d - (w / 2 + 2 * wb))) d := by
            have hlin := (hasDerivAt_id d).sub_const (w / 2 + 2 * wb)
            refine ((hlin.pow 2).const_mul (2 / (wb * (w + 4 * wb)))).congr_deriv ?_
            dsimp only [id_eq]; ring
          refine hp.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hC hD] with u hu
          rw [bellPotential1D_eq_if_ordered hw hwb, ite_eq_right (by linarith [hu.1]),
            ite_eq_right (by linarith [hu.1]), ite_eq_right hu.1.not_ge, ite_eq_left hu.2.le]
        · rw [bellPotential1DDerivAux_eq_if_ordered hw hwb, ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hD.not_ge]
          refine (hasDerivAt_const d (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hD] with u hu
          have hu' : w / 2 + 2 * wb < u := Set.mem_Ioi.mp hu
          rw [bellPotential1D_eq_if_ordered hw hwb, ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hu'.not_ge]

private lemma hasDerivAt_of_nhdsNE {f g : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ)
    (hf_diff : ∀ y ∈ Ioo (x - δ) (x + δ), y ≠ x → HasDerivAt f (g y) y)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have A : HasDerivWithinAt f (g x) (Ici x) x := by
    have hs : Ioo x (x + δ) ∈ 𝓝[>] x := Ioo_mem_nhdsGT (lt_add_of_pos_right x hδ)
    have hdiff : DifferentiableOn ℝ f (Ioo x (x + δ)) := fun y hy ↦
      (hf_diff y ⟨by linarith [hy.1], hy.2⟩ hy.1.ne').differentiableAt.differentiableWithinAt
    refine hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hf.continuousWithinAt hs ?_
    refine (tendsto_inf_left hg).congr' ?_
    filter_upwards [hs] with y hy
    exact (hf_diff y ⟨by linarith [hy.1], hy.2⟩ hy.1.ne').deriv.symm
  have B : HasDerivWithinAt f (g x) (Iic x) x := by
    have hs : Ioo (x - δ) x ∈ 𝓝[<] x := Ioo_mem_nhdsLT (sub_lt_self x hδ)
    have hdiff : DifferentiableOn ℝ f (Ioo (x - δ) x) := fun y hy ↦
      (hf_diff y ⟨hy.1, by linarith [hy.2]⟩ hy.2.ne).differentiableAt.differentiableWithinAt
    refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hf.continuousWithinAt hs ?_
    refine (tendsto_inf_left hg).congr' ?_
    filter_upwards [hs] with y hy
    exact (hf_diff y ⟨hy.1, by linarith [hy.2]⟩ hy.2.ne).deriv.symm
  simpa using B.union A

/-- The bell-shaped potential `bellPotential1D w wb` is differentiable everywhere on `ℝ` for
`0 ≤ w` and `0 < wb`, with explicit continuous piecewise derivative. -/
theorem hasDerivAt_bellPotential1D {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) (d : ℝ) :
    HasDerivAt (bellPotential1D w wb)
      (let d1 := w / 2 + wb
       let d2 := w / 2 + 2 * wb
       let a := 4 / ((w + 2 * wb) * (w + 4 * wb))
       let b := 2 / (wb * (w + 4 * wb))
       if |d| ≤ d1 then -(2 * a * d)
       else if |d| ≤ d2 then 2 * b * (d - SignType.sign d * d2)
       else 0) d := by
  change HasDerivAt (bellPotential1D w wb) (bellPotential1DDerivAux w wb d) d
  have hδ : 0 < wb / 2 := by linarith
  have hc1 := continuous_bellPotential1D_aux hw hwb
  have hc2 := continuous_bellPotential1DDerivAux hw hwb
  by_cases h1 : d = -(w / 2 + 2 * wb)
  · subst h1; exact hasDerivAt_of_nhdsNE hδ (fun y hy hne ↦ hasDerivAt_bellPotential1D_open
      hw hwb hne (by linarith [hy.2]) (by linarith [hy.2]) (by linarith [hy.2]))
      hc1.continuousAt hc2.continuousAt
  · by_cases h2 : d = -(w / 2 + wb)
    · subst h2; exact hasDerivAt_of_nhdsNE hδ (fun y hy hne ↦ hasDerivAt_bellPotential1D_open
        hw hwb (by linarith [hy.1]) hne (by linarith [hy.2]) (by linarith [hy.2]))
        hc1.continuousAt hc2.continuousAt
    · by_cases h3 : d = w / 2 + wb
      · subst h3; exact hasDerivAt_of_nhdsNE hδ (fun y hy hne ↦ hasDerivAt_bellPotential1D_open
          hw hwb (by linarith [hy.1]) (by linarith [hy.1]) hne (by linarith [hy.2]))
          hc1.continuousAt hc2.continuousAt
      · by_cases h4 : d = w / 2 + 2 * wb
        · subst h4; exact hasDerivAt_of_nhdsNE hδ (fun y hy hne ↦ hasDerivAt_bellPotential1D_open
            hw hwb (by linarith [hy.1]) (by linarith [hy.1]) (by linarith [hy.1]) hne)
            hc1.continuousAt hc2.continuousAt
        · exact hasDerivAt_bellPotential1D_open hw hwb h1 h2 h3 h4

/-- The bell-shaped potential `bellPotential1D w wb` is globally differentiable on `ℝ` whenever
`0 ≤ w` and `0 < wb`. -/
theorem differentiable_bellPotential1D {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    Differentiable ℝ (bellPotential1D w wb) :=
  fun d ↦ (hasDerivAt_bellPotential1D hw hwb d).differentiableAt

/-- The bell-shaped potential `bellPotential1D w wb` is globally `C^1` on `ℝ` whenever
`0 ≤ w` and `0 < wb`. -/
theorem contDiff_bellPotential1D {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    ContDiff ℝ 1 (bellPotential1D w wb) := by
  refine contDiff_one_iff_deriv.mpr ⟨differentiable_bellPotential1D hw hwb, ?_⟩
  have hderiv : deriv (bellPotential1D w wb) = bellPotential1DDerivAux w wb := by
    ext d; exact (hasDerivAt_bellPotential1D hw hwb d).deriv
  rw [hderiv]
  exact continuous_bellPotential1DDerivAux hw hwb

/-- The bell-shaped potential `bellPotential1D w wb` is globally continuous on `ℝ` whenever
`0 ≤ w` and `0 < wb`. -/
theorem continuous_bellPotential1D {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    Continuous (bellPotential1D w wb) :=
  continuous_bellPotential1D_aux hw hwb

/-- On `[0, ∞)`, `bellPotential1D w wb` is monotonically nonincreasing for `0 ≤ w` and `0 < wb`. -/
theorem bellPotential1D_antitoneOn_Ici {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    AntitoneOn (bellPotential1D w wb) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuous_bellPotential1D hw hwb).continuousOn
    (differentiable_bellPotential1D hw hwb).differentiableOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [(hasDerivAt_bellPotential1D hw hwb x).deriv, abs_of_pos hx0]
  have ha : 0 ≤ 4 / ((w + 2 * wb) * (w + 4 * wb)) := by positivity
  have hs : (SignType.sign x : ℝ) = 1 := by simp [hx0]
  dsimp only
  split_ifs with h1 h2
  · nlinarith
  · rw [hs, one_mul]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h2)
  · exact le_rfl

/-- The bell-shaped potential is bounded above by `1` for `0 ≤ w` and `0 < wb`. -/
theorem bellPotential1D_le_one {w wb d : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    bellPotential1D w wb d ≤ 1 := by
  have heq : bellPotential1D w wb d = bellPotential1D w wb |d| := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]
    · rw [abs_of_nonpos hd, bellPotential1D_even]
  rw [heq, ← bellPotential1D_zero hw hwb.le]
  exact bellPotential1D_antitoneOn_Ici hw hwb (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (abs_nonneg d)) (abs_nonneg d)

/-- Exact integral of the bell-shaped potential over its support `[-(d₂), d₂]` where
`d₂ = w / 2 + 2 * wb`:
`∫ d in (-(w / 2 + 2 * wb))..(w / 2 + 2 * wb), bellPotential1D w wb d = 2 * w / 3 + 2 * wb`. -/
theorem intervalIntegral_bellPotential1D {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    ∫ d in (-(w / 2 + 2 * wb))..(w / 2 + 2 * wb), bellPotential1D w wb d =
      2 * w / 3 + 2 * wb := by
  have h2_ne : w + 2 * wb ≠ 0 := by linarith
  have h4_ne : w + 4 * wb ≠ 0 := by linarith
  have hcont : Continuous (bellPotential1D w wb) := continuous_bellPotential1D hw hwb
  have heven :
      ∫ d in (-(w / 2 + 2 * wb))..0, bellPotential1D w wb d =
        ∫ d in (0 : ℝ)..(w / 2 + 2 * wb), bellPotential1D w wb d := by
    have hneg := intervalIntegral.integral_comp_neg (fun d ↦ bellPotential1D w wb d)
      (a := (0 : ℝ)) (b := w / 2 + 2 * wb)
    simpa [bellPotential1D_even] using hneg.symm
  have htot :
      ∫ d in (-(w / 2 + 2 * wb))..(w / 2 + 2 * wb), bellPotential1D w wb d =
        2 * ∫ d in (0 : ℝ)..(w / 2 + 2 * wb), bellPotential1D w wb d := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-(w / 2 + 2 * wb)) 0)
      (hcont.intervalIntegrable 0 (w / 2 + 2 * wb)), heven]
    ring
  have hsplit :
      ∫ d in (0 : ℝ)..(w / 2 + 2 * wb), bellPotential1D w wb d =
        (∫ d in (0 : ℝ)..(w / 2 + wb), bellPotential1D w wb d) +
          ∫ d in (w / 2 + wb)..(w / 2 + 2 * wb), bellPotential1D w wb d :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hi1 : ∫ d in (0 : ℝ)..(w / 2 + wb), bellPotential1D w wb d =
      (w / 2 + wb) - (4 / ((w + 2 * wb) * (w + 4 * wb)) / 3) * (w / 2 + wb) ^ 3 := by
    have hcongr : ∫ d in (0 : ℝ)..(w / 2 + wb), bellPotential1D w wb d =
        ∫ d in (0 : ℝ)..(w / 2 + wb), (1 - 4 / ((w + 2 * wb) * (w + 4 * wb)) * d ^ 2) := by
      refine intervalIntegral.integral_congr fun d hd ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hd
      rw [bellPotential1D_def]
      dsimp only
      rw [abs_of_nonneg hd.1, ite_eq_left hd.2]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun d : ℝ ↦ d - (4 / ((w + 2 * wb) * (w + 4 * wb)) / 3) * d ^ 3)
      (f' := fun d : ℝ ↦ 1 - 4 / ((w + 2 * wb) * (w + 4 * wb)) * d ^ 2)
      (fun d _ ↦ by
        have hpow := ((hasDerivAt_id d).pow 3).const_mul (4 / ((w + 2 * wb) * (w + 4 * wb)) / 3)
        refine ((hasDerivAt_id d).sub hpow).congr_deriv (by dsimp only [id_eq]; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hi2 : ∫ d in (w / 2 + wb)..(w / 2 + 2 * wb), bellPotential1D w wb d =
      (2 / (wb * (w + 4 * wb)) / 3) * wb ^ 3 := by
    have hcongr : ∫ d in (w / 2 + wb)..(w / 2 + 2 * wb), bellPotential1D w wb d =
        ∫ d in (w / 2 + wb)..(w / 2 + 2 * wb),
          2 / (wb * (w + 4 * wb)) * (d - (w / 2 + 2 * wb)) ^ 2 := by
      refine intervalIntegral.integral_congr fun d hd ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hd
      rw [bellPotential1D_def]
      dsimp only
      rw [abs_of_nonneg (by linarith [hd.1])]
      rcases eq_or_lt_of_le hd.1 with rfl | hgt
      · rw [ite_eq_left le_rfl]
        field_simp [hwb.ne', h2_ne, h4_ne]
        ring
      · rw [ite_eq_right hgt.not_ge, ite_eq_left hd.2]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun d : ℝ ↦ (2 / (wb * (w + 4 * wb)) / 3) * (d - (w / 2 + 2 * wb)) ^ 3)
      (f' := fun d : ℝ ↦ 2 / (wb * (w + 4 * wb)) * (d - (w / 2 + 2 * wb)) ^ 2)
      (fun d _ ↦ by
        have hlin := (hasDerivAt_id d).sub_const (w / 2 + 2 * wb)
        refine ((hlin.pow 3).const_mul (2 / (wb * (w + 4 * wb)) / 3)).congr_deriv ?_
        dsimp only [id_eq]; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      sub_self, show w / 2 + wb - (w / 2 + 2 * wb) = -wb by ring]
    ring
  rw [htot, hsplit, hi1, hi2]
  field_simp [hwb.ne', h2_ne, h4_ne]
  ring

/-- Global Lebesgue integral of the compactly supported bell-shaped potential over `ℝ`:
`∫ d : ℝ, bellPotential1D w wb d = 2 * w / 3 + 2 * wb`. -/
theorem integral_bellPotential1D {w wb : ℝ} (hw : 0 ≤ w) (hwb : 0 < wb) :
    ∫ d : ℝ, bellPotential1D w wb d = 2 * w / 3 + 2 * wb := by
  have hle : -(w / 2 + 2 * wb) ≤ w / 2 + 2 * wb := by linarith
  have hcompl : ∀ d : ℝ, d ∉ Set.Icc (-(w / 2 + 2 * wb)) (w / 2 + 2 * wb) →
      bellPotential1D w wb d = 0 := by
    intro d hd
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hd
    refine bellPotential1D_eq_zero_of_le hwb ?_
    rcases hd with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hgt.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact intervalIntegral_bellPotential1D hw hwb

end BellPotential

/-! ### 3. Bin overlap functions and bin density `D_b(x, y, θ)` -/

section BinDensity

/-- Smooth bell-shaped x-overlap potential `P_x(b, C_i)` between a bin centered at `bx` with
width `bw` and a chiplet centered at `cx` with rotated width `cw`. -/
def bellOverlapX (bx bw cx cw : ℝ) : ℝ :=
  bellPotential1D cw bw (bx - cx)

/-- Definitional expansion of `bellOverlapX`. -/
theorem bellOverlapX_def (bx bw cx cw : ℝ) :
    bellOverlapX bx bw cx cw = bellPotential1D cw bw (bx - cx) := rfl

/-- Smooth bell-shaped y-overlap potential `P_y(b, C_i)` between a bin centered at `by_` with
height `bh` and a chiplet centered at `cy` with rotated height `ch`. -/
def bellOverlapY (by_ bh cy ch : ℝ) : ℝ :=
  bellPotential1D ch bh (by_ - cy)

/-- Definitional expansion of `bellOverlapY`. -/
theorem bellOverlapY_def (by_ bh cy ch : ℝ) :
    bellOverlapY by_ bh cy ch = bellPotential1D ch bh (by_ - cy) := rfl

/-- `bellOverlapX` is symmetric in bin center `bx` and chiplet center `cx`. -/
theorem bellOverlapX_symm_center (bx bw cx cw : ℝ) :
    bellOverlapX bx bw cx cw = bellOverlapX cx bw bx cw := by
  rw [bellOverlapX_def, bellOverlapX_def, ← bellPotential1D_even, neg_sub]

/-- `bellOverlapY` is symmetric in bin center `by_` and chiplet center `cy`. -/
theorem bellOverlapY_symm_center (by_ bh cy ch : ℝ) :
    bellOverlapY by_ bh cy ch = bellOverlapY cy bh by_ ch := by
  rw [bellOverlapY_def, bellOverlapY_def, ← bellPotential1D_even, neg_sub]

/-- `bellOverlapX` is invariant under simultaneous x-translation. -/
@[simp]
theorem bellOverlapX_translate (bx bw cx cw dx : ℝ) :
    bellOverlapX (bx + dx) bw (cx + dx) cw = bellOverlapX bx bw cx cw := by
  rw [bellOverlapX_def, bellOverlapX_def]
  ring_nf

/-- `bellOverlapY` is invariant under simultaneous y-translation. -/
@[simp]
theorem bellOverlapY_translate (by_ bh cy ch dy : ℝ) :
    bellOverlapY (by_ + dy) bh (cy + dy) ch = bellOverlapY by_ bh cy ch := by
  rw [bellOverlapY_def, bellOverlapY_def]
  ring_nf

/-- `bellOverlapX` is nonnegative whenever `0 ≤ cw` and `0 < bw`. -/
theorem bellOverlapX_nonneg (bx : ℝ) {bw : ℝ} (hbw : 0 < bw) (cx : ℝ) {cw : ℝ} (hcw : 0 ≤ cw) :
    0 ≤ bellOverlapX bx bw cx cw :=
  bellPotential1D_nonneg hcw hbw

/-- `bellOverlapY` is nonnegative whenever `0 ≤ ch` and `0 < bh`. -/
theorem bellOverlapY_nonneg (by_ : ℝ) {bh : ℝ} (hbh : 0 < bh) (cy : ℝ) {ch : ℝ} (hch : 0 ≤ ch) :
    0 ≤ bellOverlapY by_ bh cy ch :=
  bellPotential1D_nonneg hch hbh

/-- `bellOverlapX` is at most `1` whenever `0 ≤ cw` and `0 < bw`. -/
theorem bellOverlapX_le_one (bx : ℝ) {bw : ℝ} (hbw : 0 < bw) (cx : ℝ) {cw : ℝ} (hcw : 0 ≤ cw) :
    bellOverlapX bx bw cx cw ≤ 1 :=
  bellPotential1D_le_one hcw hbw

/-- `bellOverlapY` is at most `1` whenever `0 ≤ ch` and `0 < bh`. -/
theorem bellOverlapY_le_one (by_ : ℝ) {bh : ℝ} (hbh : 0 < bh) (cy : ℝ) {ch : ℝ} (hch : 0 ≤ ch) :
    bellOverlapY by_ bh cy ch ≤ 1 :=
  bellPotential1D_le_one hch hbh

/-- `bellOverlapX` vanishes when the center separation satisfies `cw / 2 + 2 * bw ≤ |bx - cx|`. -/
theorem bellOverlapX_eq_zero_of_separated {bx bw cx cw : ℝ} (hbw : 0 < bw)
    (hsep : cw / 2 + 2 * bw ≤ |bx - cx|) :
    bellOverlapX bx bw cx cw = 0 :=
  bellPotential1D_eq_zero_of_le hbw hsep

/-- `bellOverlapY` vanishes when the center separation satisfies `ch / 2 + 2 * bh ≤ |by_ - cy|`. -/
theorem bellOverlapY_eq_zero_of_separated {by_ bh cy ch : ℝ} (hbh : 0 < bh)
    (hsep : ch / 2 + 2 * bh ≤ |by_ - cy|) :
    bellOverlapY by_ bh cy ch = 0 :=
  bellPotential1D_eq_zero_of_le hbh hsep

/-- `bellOverlapX` is globally differentiable in chiplet x-coordinate `cx` whenever `0 ≤ cw` and
`0 < bw`. -/
theorem differentiable_bellOverlapX_cx (bx : ℝ) {bw : ℝ} (hbw : 0 < bw) {cw : ℝ} (hcw : 0 ≤ cw) :
    Differentiable ℝ (fun cx : ℝ ↦ bellOverlapX bx bw cx cw) := by
  simp only [bellOverlapX_def]
  exact (differentiable_bellPotential1D hcw hbw).comp
    ((differentiable_const bx).sub differentiable_id)

/-- `bellOverlapX` is globally `C^1` in chiplet x-coordinate `cx` whenever `0 ≤ cw` and
`0 < bw`. -/
theorem contDiff_bellOverlapX_cx (bx : ℝ) {bw : ℝ} (hbw : 0 < bw) {cw : ℝ} (hcw : 0 ≤ cw) :
    ContDiff ℝ 1 (fun cx : ℝ ↦ bellOverlapX bx bw cx cw) := by
  simp only [bellOverlapX_def]
  exact (contDiff_bellPotential1D hcw hbw).comp
    (ContDiff.sub (contDiff_const (c := bx)) contDiff_id)

/-- `bellOverlapY` is globally differentiable in chiplet y-coordinate `cy` whenever `0 ≤ ch` and
`0 < bh`. -/
theorem differentiable_bellOverlapY_cy (by_ : ℝ) {bh : ℝ} (hbh : 0 < bh) {ch : ℝ} (hch : 0 ≤ ch) :
    Differentiable ℝ (fun cy : ℝ ↦ bellOverlapY by_ bh cy ch) := by
  simp only [bellOverlapY_def]
  exact (differentiable_bellPotential1D hch hbh).comp
    ((differentiable_const by_).sub differentiable_id)

/-- `bellOverlapY` is globally `C^1` in chiplet y-coordinate `cy` whenever `0 ≤ ch` and
`0 < bh`. -/
theorem contDiff_bellOverlapY_cy (by_ : ℝ) {bh : ℝ} (hbh : 0 < bh) {ch : ℝ} (hch : 0 ≤ ch) :
    ContDiff ℝ 1 (fun cy : ℝ ↦ bellOverlapY by_ bh cy ch) := by
  simp only [bellOverlapY_def]
  exact (contDiff_bellPotential1D hch hbh).comp
    (ContDiff.sub (contDiff_const (c := by_)) contDiff_id)

/-- Smooth bin density function `D_b(x, y, θ) = ∑ i, D_i * P_x(b, C_i) * P_y(b, C_i)` using
rotated chiplet dimensions `rotatedWidth` and `rotatedHeight`. -/
def binDensity {ι β : Type*} [Fintype ι] (prob : PlacementProblem ι β)
    (D : ι → ℝ) (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ) (b : β) : ℝ :=
  ∑ i : ι, D i *
    bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
      (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
    bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
      (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i))

/-- Definitional expansion of `binDensity`. -/
theorem binDensity_def {ι β : Type*} [Fintype ι] (prob : PlacementProblem ι β)
    (D : ι → ℝ) (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ) (b : β) :
    binDensity prob D px py po bx by_ b =
      ∑ i : ι, D i *
        bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
          (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
        bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
          (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i)) := rfl

/-- Area-conservation normalization factor `D_i` distributing chiplet `i`'s footprint area across
a finite bin set `bins` so total smoothed density equals total chiplet area. -/
def bellNormFactor {ι β : Type*} (prob : PlacementProblem ι β) (bins : Finset β)
    (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ) (i : ι) : ℝ :=
  (prob.chiplets i).area /
    ∑ b ∈ bins,
      bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
        (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
      bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
        (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i))

/-- Definitional expansion of `bellNormFactor`. -/
theorem bellNormFactor_def {ι β : Type*} (prob : PlacementProblem ι β) (bins : Finset β)
    (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ) (i : ι) :
    bellNormFactor prob bins px py po bx by_ i =
      (prob.chiplets i).area /
        ∑ b ∈ bins,
          bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
            (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
          bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
            (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i)) := rfl

/-- Bin density is nonnegative whenever normalization weights and chiplet dimensions are nonnegative
and bin dimensions are strictly positive. -/
theorem binDensity_nonneg {ι β : Type*} [Fintype ι] (prob : PlacementProblem ι β)
    {D : ι → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hw : ∀ i, 0 ≤ (prob.chiplets i).width) (hh : ∀ i, 0 ≤ (prob.chiplets i).height)
    (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ) {b : β}
    (hwb : 0 < prob.binGrid.binWidth b) (hhb : 0 < prob.binGrid.binHeight b) :
    0 ≤ binDensity prob D px py po bx by_ b := by
  rw [binDensity_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hrw := rotatedWidth_nonneg (hw i) (hh i) (po i)
  have hrh := rotatedHeight_nonneg (hw i) (hh i) (po i)
  exact mul_nonneg (mul_nonneg (hD i) (bellOverlapX_nonneg _ hwb _ hrw))
    (bellOverlapY_nonneg _ hhb _ hrh)

/-- Bin density is invariant under simultaneous rigid planar translation of all chiplet centers and
bin centers. -/
@[simp]
theorem binDensity_translate {ι β : Type*} [Fintype ι] (prob : PlacementProblem ι β)
    (D : ι → ℝ) (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ)
    (dx dy : ℝ) (b : β) :
    binDensity prob D (fun i ↦ px i + dx) (fun i ↦ py i + dy) po
      (fun b' ↦ bx b' + dx) (fun b' ↦ by_ b' + dy) b =
      binDensity prob D px py po bx by_ b := by
  simp only [binDensity_def, bellOverlapX_translate, bellOverlapY_translate]

/-- Bin density vanishes at bin `b` whenever every chiplet center is outside the bell support
cutoff along either the x-axis or the y-axis. -/
theorem binDensity_zero_of_all_separated {ι β : Type*} [Fintype ι] (prob : PlacementProblem ι β)
    (D : ι → ℝ) (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ) {b : β}
    (hwb : 0 < prob.binGrid.binWidth b) (hhb : 0 < prob.binGrid.binHeight b)
    (hsep : ∀ i : ι,
      rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i) / 2 +
        2 * prob.binGrid.binWidth b ≤ |bx b - px i| ∨
      rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i) / 2 +
        2 * prob.binGrid.binHeight b ≤ |by_ b - py i|) :
    binDensity prob D px py po bx by_ b = 0 := by
  rw [binDensity_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hsep i with hx | hy
  · rw [bellOverlapX_eq_zero_of_separated hwb hx, mul_zero, zero_mul]
  · rw [bellOverlapY_eq_zero_of_separated hhb hy, mul_zero]

/-- Bin density at bin `b` is bounded above by the total weight `∑ i, D i` whenever all weights
and chiplet dimensions are nonnegative and bin dimensions are positive. -/
theorem binDensity_le_sum_weights {ι β : Type*} [Fintype ι] (prob : PlacementProblem ι β)
    {D : ι → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hw : ∀ i, 0 ≤ (prob.chiplets i).width) (hh : ∀ i, 0 ≤ (prob.chiplets i).height)
    (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ) {b : β}
    (hwb : 0 < prob.binGrid.binWidth b) (hhb : 0 < prob.binGrid.binHeight b) :
    binDensity prob D px py po bx by_ b ≤ ∑ i : ι, D i := by
  rw [binDensity_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrw := rotatedWidth_nonneg (hw i) (hh i) (po i)
  have hrh := rotatedHeight_nonneg (hw i) (hh i) (po i)
  have hx1 := bellOverlapX_le_one (bx b) hwb (px i) hrw
  have hy0 := bellOverlapY_nonneg (by_ b) hhb (py i) hrh
  have hy1 := bellOverlapY_le_one (by_ b) hhb (py i) hrh
  have hprod : bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
      (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
      bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
        (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul hx1 hy1 hy0 zero_le_one
      _ = 1 := one_mul 1
  rw [mul_assoc]
  simpa using mul_le_mul_of_nonneg_left hprod (hD i)

/-- Under `bellNormFactor`, whenever every chiplet has strictly positive total bell overlap over
`bins`, the sum of bin densities over `bins` equals the total chiplet footprint area. -/
theorem sum_binDensity_bellNormFactor {ι β : Type*} [Fintype ι] (prob : PlacementProblem ι β)
    (bins : Finset β) (px py : ι → ℝ) (po : ι → Orientation) (bx by_ : β → ℝ)
    (hpos : ∀ i : ι, 0 < ∑ b ∈ bins,
      bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
        (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
      bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
        (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i))) :
    ∑ b ∈ bins, binDensity prob (bellNormFactor prob bins px py po bx by_) px py po bx by_ b =
      ∑ i : ι, (prob.chiplets i).area := by
  simp only [binDensity_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ b : β,
      bellNormFactor prob bins px py po bx by_ i *
          bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
            (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
          bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
            (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i)) =
        bellNormFactor prob bins px py po bx by_ i *
          (bellOverlapX (bx b) (prob.binGrid.binWidth b) (px i)
            (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (po i)) *
           bellOverlapY (by_ b) (prob.binGrid.binHeight b) (py i)
            (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (po i))) :=
    fun _ ↦ mul_assoc _ _ _
  simp_rw [hterm, ← Finset.mul_sum, bellNormFactor_def]
  exact div_mul_cancel₀ _ (hpos i).ne'

/-- `binDensity` is differentiable in chiplet `j`'s x-coordinate `px j` whenever chiplet `j`
has nonnegative dimensions and bin `b` has strictly positive width. -/
theorem differentiable_binDensity_x {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (prob : PlacementProblem ι β) (D : ι → ℝ) (px py : ι → ℝ) (po : ι → Orientation)
    (bx by_ : β → ℝ) {b : β} (hwb : 0 < prob.binGrid.binWidth b) {j : ι}
    (hwj : 0 ≤ (prob.chiplets j).width) (hhj : 0 ≤ (prob.chiplets j).height) :
    Differentiable ℝ (fun t : ℝ ↦
      binDensity prob D (Function.update px j t) py po bx by_ b) := by
  simp only [binDensity_def]
  refine Differentiable.fun_sum fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    have hdiff := differentiable_bellOverlapX_cx (bx b) hwb
      (rotatedWidth_nonneg hwj hhj (po i))
    exact (hdiff.const_mul (D i)).mul_const _
  · simp only [Function.update_of_ne hij]
    exact differentiable_const _

/-- `binDensity` is differentiable in chiplet `j`'s y-coordinate `py j` whenever chiplet `j`
has nonnegative dimensions and bin `b` has strictly positive height. -/
theorem differentiable_binDensity_y {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (prob : PlacementProblem ι β) (D : ι → ℝ) (px py : ι → ℝ) (po : ι → Orientation)
    (bx by_ : β → ℝ) {b : β} (hhb : 0 < prob.binGrid.binHeight b) {j : ι}
    (hwj : 0 ≤ (prob.chiplets j).width) (hhj : 0 ≤ (prob.chiplets j).height) :
    Differentiable ℝ (fun t : ℝ ↦
      binDensity prob D px (Function.update py j t) po bx by_ b) := by
  simp only [binDensity_def]
  refine Differentiable.fun_sum fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    have hdiff := differentiable_bellOverlapY_cy (by_ b) hhb
      (rotatedHeight_nonneg hwj hhj (po i))
    exact (differentiable_const _).mul hdiff
  · simp only [Function.update_of_ne hij]
    exact differentiable_const _

/-- `binDensity` is jointly `C^1` on the chiplet x-coordinate space `ι → ℝ` whenever all
chiplets have nonnegative dimensions and bin `b` has strictly positive width. -/
theorem contDiff_binDensity_x {ι β : Type*} [Fintype ι]
    (prob : PlacementProblem ι β) (D : ι → ℝ) (py : ι → ℝ) (po : ι → Orientation)
    (bx by_ : β → ℝ) {b : β} (hwb : 0 < prob.binGrid.binWidth b)
    (hw : ∀ i, 0 ≤ (prob.chiplets i).width) (hh : ∀ i, 0 ≤ (prob.chiplets i).height) :
    ContDiff ℝ 1 (fun px : ι → ℝ ↦ binDensity prob D px py po bx by_ b) := by
  simp only [binDensity_def]
  refine ContDiff.sum fun i _ ↦ ?_
  have hproj : ContDiff ℝ 1 (fun px : ι → ℝ ↦ px i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff
  have hcd := (contDiff_bellOverlapX_cx (bx b) hwb
    (rotatedWidth_nonneg (hw i) (hh i) (po i))).comp hproj
  exact ContDiff.mul (ContDiff.mul contDiff_const hcd) contDiff_const

/-- `binDensity` is jointly `C^1` on the chiplet y-coordinate space `ι → ℝ` whenever all
chiplets have nonnegative dimensions and bin `b` has strictly positive height. -/
theorem contDiff_binDensity_y {ι β : Type*} [Fintype ι]
    (prob : PlacementProblem ι β) (D : ι → ℝ) (px : ι → ℝ) (po : ι → Orientation)
    (bx by_ : β → ℝ) {b : β} (hhb : 0 < prob.binGrid.binHeight b)
    (hw : ∀ i, 0 ≤ (prob.chiplets i).width) (hh : ∀ i, 0 ≤ (prob.chiplets i).height) :
    ContDiff ℝ 1 (fun py : ι → ℝ ↦ binDensity prob D px py po bx by_ b) := by
  simp only [binDensity_def]
  refine ContDiff.sum fun i _ ↦ ?_
  have hproj : ContDiff ℝ 1 (fun py : ι → ℝ ↦ py i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff
  have hcd := (contDiff_bellOverlapY_cy (by_ b) hhb
    (rotatedHeight_nonneg (hw i) (hh i) (po i))).comp hproj
  exact ContDiff.mul contDiff_const hcd

end BinDensity

/-! ### 4. Verification on `twoChipletBenchmark` -/

section BenchmarkVerification

/-- X-centers of the uniform `2 × 2` bin grid over the `39 × 39` interposer of
`twoChipletBenchmark` (with bin width `19.5`). -/
def twoChipletBinX : Fin 4 → ℝ := ![9.75, 29.25, 9.75, 29.25]

/-- Y-centers of the uniform `2 × 2` bin grid over the `39 × 39` interposer of
`twoChipletBenchmark` (with bin height `19.5`). -/
def twoChipletBinY : Fin 4 → ℝ := ![9.75, 9.75, 29.25, 29.25]

/-- Definitional expansion of `twoChipletBinX`. -/
theorem twoChipletBinX_def : twoChipletBinX = ![9.75, 29.25, 9.75, 29.25] := rfl

/-- Definitional expansion of `twoChipletBinY`. -/
theorem twoChipletBinY_def : twoChipletBinY = ![9.75, 9.75, 29.25, 29.25] := rfl

@[simp] theorem twoChipletBinX_0 : twoChipletBinX 0 = 9.75 := rfl
@[simp] theorem twoChipletBinX_1 : twoChipletBinX 1 = 29.25 := rfl
@[simp] theorem twoChipletBinX_2 : twoChipletBinX 2 = 9.75 := rfl
@[simp] theorem twoChipletBinX_3 : twoChipletBinX 3 = 29.25 := rfl

@[simp] theorem twoChipletBinY_0 : twoChipletBinY 0 = 9.75 := rfl
@[simp] theorem twoChipletBinY_1 : twoChipletBinY 1 = 9.75 := rfl
@[simp] theorem twoChipletBinY_2 : twoChipletBinY 2 = 29.25 := rfl
@[simp] theorem twoChipletBinY_3 : twoChipletBinY 3 = 29.25 := rfl

private lemma twoChiplet_width_0 : (twoChipletBenchmark.chiplets 0).width = 9 := rfl
private lemma twoChiplet_height_0 : (twoChipletBenchmark.chiplets 0).height = 8 := rfl
private lemma twoChiplet_width_1 : (twoChipletBenchmark.chiplets 1).width = 9 := rfl
private lemma twoChiplet_height_1 : (twoChipletBenchmark.chiplets 1).height = 9 := rfl
private lemma twoChiplet_binWidth (b : Fin 4) :
    twoChipletBenchmark.binGrid.binWidth b = 19.5 := rfl
private lemma twoChiplet_binHeight (b : Fin 4) :
    twoChipletBenchmark.binGrid.binHeight b = 19.5 := rfl
private lemma twoChiplet_maxBinArea (b : Fin 4) :
    twoChipletBenchmark.binGrid.maxBinArea b = 152.1 := by
  rw [BinGrid.maxBinArea_def, twoChiplet_binWidth b, twoChiplet_binHeight b]
  have ht : twoChipletBenchmark.binGrid.targetDensity = 0.4 := rfl
  rw [ht]
  norm_num

private lemma twoChiplet_x0 : twoChipletPlacement.x 0 = 10 := rfl
private lemma twoChiplet_x1 : twoChipletPlacement.x 1 = 29 := rfl
private lemma twoChiplet_y0 : twoChipletPlacement.y 0 = 10 := rfl
private lemma twoChiplet_y1 : twoChipletPlacement.y 1 = 10 := rfl
private lemma twoChiplet_o0 : twoChipletPlacement.orient 0 = .deg0 := rfl
private lemma twoChiplet_o1 : twoChipletPlacement.orient 1 = .deg90 := rfl

/-- Exact geometric bin-chiplet overlap area summed across the two chiplets of
`twoChipletBenchmark` under `twoChipletPlacement` reproduces the exact bin densities
`![72, 81, 0, 0]`. -/
theorem twoChipletBenchmark_plainOverlapArea (b : Fin 4) :
    ∑ i : Fin 2, plainOverlapArea
      (twoChipletBinX b) (twoChipletBenchmark.binGrid.binWidth b)
      (twoChipletBinY b) (twoChipletBenchmark.binGrid.binHeight b)
      (twoChipletPlacement.x i)
      (rotatedWidth (twoChipletBenchmark.chiplets i).width
        (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i))
      (twoChipletPlacement.y i)
      (rotatedHeight (twoChipletBenchmark.chiplets i).width
        (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)) =
      (![72, 81, 0, 0] : Fin 4 → ℝ) b := by
  rw [Fin.sum_univ_two, plainOverlapArea_def, plainOverlapArea_def, plainOverlap1D_def,
    plainOverlap1D_def, plainOverlap1D_def, plainOverlap1D_def, twoChiplet_width_0,
    twoChiplet_height_0, twoChiplet_width_1, twoChiplet_height_1, twoChiplet_x0, twoChiplet_x1,
    twoChiplet_y0, twoChiplet_y1, twoChiplet_o0, twoChiplet_o1, twoChiplet_binWidth b,
    twoChiplet_binHeight b]
  simp only [rotatedWidth_deg0, rotatedHeight_deg0, rotatedWidth_deg90, rotatedHeight_deg90]
  fin_cases b <;> norm_num

/-- On `twoChipletBenchmark` under `twoChipletPlacement` with area weights
`D i = (chiplets i).area`, every bin density is strictly positive and at most `maxBinArea b`. -/
theorem binDensity_twoChipletBenchmark (b : Fin 4) :
    let D : Fin 2 → ℝ := fun i ↦ (twoChipletBenchmark.chiplets i).area
    0 < binDensity twoChipletBenchmark D twoChipletPlacement.x twoChipletPlacement.y
      twoChipletPlacement.orient twoChipletBinX twoChipletBinY b ∧
    binDensity twoChipletBenchmark D twoChipletPlacement.x twoChipletPlacement.y
      twoChipletPlacement.orient twoChipletBinX twoChipletBinY b ≤
      twoChipletBenchmark.binGrid.maxBinArea b := by
  dsimp only
  rw [binDensity_def, Fin.sum_univ_two, twoChiplet_maxBinArea b]
  simp only [ChipletSpec.area_def, bellOverlapX_def, bellOverlapY_def,
    twoChiplet_width_0, twoChiplet_height_0, twoChiplet_width_1, twoChiplet_height_1,
    twoChiplet_binWidth b, twoChiplet_binHeight b, twoChiplet_x0, twoChiplet_x1,
    twoChiplet_y0, twoChiplet_y1, twoChiplet_o0, twoChiplet_o1,
    rotatedWidth_deg0, rotatedHeight_deg0, rotatedWidth_deg90, rotatedHeight_deg90,
    bellPotential1D_def]
  fin_cases b <;> norm_num

private def twoChipletTerm (i : Fin 2) (b : Fin 4) : ℝ :=
  bellOverlapX (twoChipletBinX b) (twoChipletBenchmark.binGrid.binWidth b)
    (twoChipletPlacement.x i) (rotatedWidth (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)) *
  bellOverlapY (twoChipletBinY b) (twoChipletBenchmark.binGrid.binHeight b)
    (twoChipletPlacement.y i) (rotatedHeight (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i))

private lemma twoChipletTerm_nonneg (i : Fin 2) (b : Fin 4) : 0 ≤ twoChipletTerm i b := by
  have hw := twoChipletBenchmark_isWellPosed
  exact mul_nonneg
    (bellOverlapX_nonneg _ (hw.2.2.1 b).1 _
      (rotatedWidth_nonneg (hw.2.1 i).1.le (hw.2.1 i).2.1.le _))
    (bellOverlapY_nonneg _ (hw.2.2.1 b).2 _
      (rotatedHeight_nonneg (hw.2.1 i).1.le (hw.2.1 i).2.1.le _))

private lemma twoChipletTerm_sum_ge_0 : (1.5 : ℝ) ≤ ∑ b : Fin 4, twoChipletTerm 0 b := by
  have h01 : (1.5 : ℝ) ≤ twoChipletTerm 0 0 + twoChipletTerm 0 1 := by
    simp only [twoChipletTerm, bellOverlapX_def, bellOverlapY_def, bellPotential1D_def,
      twoChiplet_width_0, twoChiplet_height_0, twoChiplet_binWidth 0, twoChiplet_binWidth 1,
      twoChiplet_binHeight 0, twoChiplet_binHeight 1, twoChiplet_x0, twoChiplet_y0,
      twoChiplet_o0, rotatedWidth_deg0, rotatedHeight_deg0]
    norm_num
  rw [Fin.sum_univ_four]
  linarith [twoChipletTerm_nonneg 0 2, twoChipletTerm_nonneg 0 3]

private lemma twoChipletTerm_sum_ge_1 : (1.5 : ℝ) ≤ ∑ b : Fin 4, twoChipletTerm 1 b := by
  have h01 : (1.5 : ℝ) ≤ twoChipletTerm 1 0 + twoChipletTerm 1 1 := by
    simp only [twoChipletTerm, bellOverlapX_def, bellOverlapY_def, bellPotential1D_def,
      twoChiplet_width_1, twoChiplet_height_1, twoChiplet_binWidth 0, twoChiplet_binWidth 1,
      twoChiplet_binHeight 0, twoChiplet_binHeight 1, twoChiplet_x1, twoChiplet_y1,
      twoChiplet_o1, rotatedWidth_deg90, rotatedHeight_deg90]
    norm_num
  rw [Fin.sum_univ_four]
  linarith [twoChipletTerm_nonneg 1 2, twoChipletTerm_nonneg 1 3]

/-- With area-conserving normalization `bellNormFactor` on `twoChipletBenchmark` and
`twoChipletPlacement`, total bin density across the `2 × 2` grid equals the total chiplet area
`153`, and every bin satisfies `0 < D_b ≤ maxBinArea b`. -/
theorem binDensity_twoChipletBenchmark_normalized :
    let D := bellNormFactor twoChipletBenchmark Finset.univ twoChipletPlacement.x
      twoChipletPlacement.y twoChipletPlacement.orient twoChipletBinX twoChipletBinY
    (∑ b : Fin 4, binDensity twoChipletBenchmark D twoChipletPlacement.x
      twoChipletPlacement.y twoChipletPlacement.orient twoChipletBinX twoChipletBinY b = 153) ∧
    (∀ b : Fin 4,
      0 < binDensity twoChipletBenchmark D twoChipletPlacement.x
        twoChipletPlacement.y twoChipletPlacement.orient twoChipletBinX twoChipletBinY b ∧
      binDensity twoChipletBenchmark D twoChipletPlacement.x
        twoChipletPlacement.y twoChipletPlacement.orient twoChipletBinX twoChipletBinY b ≤
        twoChipletBenchmark.binGrid.maxBinArea b) := by
  dsimp only
  have hwell := twoChipletBenchmark_isWellPosed
  have hpos : ∀ i : Fin 2, (0 : ℝ) < ∑ b : Fin 4, twoChipletTerm i b := by
    intro i; fin_cases i
    · exact lt_of_lt_of_le (by norm_num) twoChipletTerm_sum_ge_0
    · exact lt_of_lt_of_le (by norm_num) twoChipletTerm_sum_ge_1
  constructor
  · rw [sum_binDensity_bellNormFactor twoChipletBenchmark Finset.univ
      twoChipletPlacement.x twoChipletPlacement.y twoChipletPlacement.orient
      twoChipletBinX twoChipletBinY hpos]
    rw [Fin.sum_univ_two, ChipletSpec.area_def, ChipletSpec.area_def,
      twoChiplet_width_0, twoChiplet_height_0, twoChiplet_width_1, twoChiplet_height_1]
    norm_num
  · intro b
    have hD_pos : ∀ i : Fin 2,
        0 < bellNormFactor twoChipletBenchmark Finset.univ twoChipletPlacement.x
          twoChipletPlacement.y twoChipletPlacement.orient twoChipletBinX twoChipletBinY i :=
      fun i ↦ by rw [bellNormFactor_def]; exact div_pos ((hwell.2.1 i).area_pos) (hpos i)
    have hxpos : 0 < bellOverlapX (twoChipletBinX b) (twoChipletBenchmark.binGrid.binWidth b)
        (twoChipletPlacement.x 0)
        (rotatedWidth (twoChipletBenchmark.chiplets 0).width
          (twoChipletBenchmark.chiplets 0).height (twoChipletPlacement.orient 0)) := by
      rw [bellOverlapX_def, bellPotential1D_pos_iff
        (rotatedWidth_nonneg (hwell.2.1 0).1.le (hwell.2.1 0).2.1.le _) (hwell.2.2.1 b).1,
        twoChiplet_width_0, twoChiplet_height_0, twoChiplet_binWidth b, twoChiplet_x0,
        twoChiplet_o0, rotatedWidth_deg0]
      fin_cases b <;> norm_num
    have hypos : 0 < bellOverlapY (twoChipletBinY b) (twoChipletBenchmark.binGrid.binHeight b)
        (twoChipletPlacement.y 0)
        (rotatedHeight (twoChipletBenchmark.chiplets 0).width
          (twoChipletBenchmark.chiplets 0).height (twoChipletPlacement.orient 0)) := by
      rw [bellOverlapY_def, bellPotential1D_pos_iff
        (rotatedHeight_nonneg (hwell.2.1 0).1.le (hwell.2.1 0).2.1.le _) (hwell.2.2.1 b).2,
        twoChiplet_width_0, twoChiplet_height_0, twoChiplet_binHeight b, twoChiplet_y0,
        twoChiplet_o0, rotatedHeight_deg0]
      fin_cases b <;> norm_num
    constructor
    · rw [binDensity_def, Fin.sum_univ_two, mul_assoc, mul_assoc]
      exact add_pos_of_pos_of_nonneg (mul_pos (hD_pos 0) (mul_pos hxpos hypos))
        (mul_nonneg (hD_pos 1).le (twoChipletTerm_nonneg 1 b))
    · have hle := binDensity_le_sum_weights twoChipletBenchmark (fun i ↦ (hD_pos i).le)
        (fun i ↦ (hwell.2.1 i).1.le) (fun i ↦ (hwell.2.1 i).2.1.le)
        twoChipletPlacement.x twoChipletPlacement.y twoChipletPlacement.orient
        twoChipletBinX twoChipletBinY (hwell.2.2.1 b).1 (hwell.2.2.1 b).2
      have ha0 : (twoChipletBenchmark.chiplets 0).area = 72 := by
        rw [ChipletSpec.area_def, twoChiplet_width_0, twoChiplet_height_0]; norm_num
      have ha1 : (twoChipletBenchmark.chiplets 1).area = 81 := by
        rw [ChipletSpec.area_def, twoChiplet_width_1, twoChiplet_height_1]; norm_num
      have hD0 : bellNormFactor twoChipletBenchmark Finset.univ twoChipletPlacement.x
          twoChipletPlacement.y twoChipletPlacement.orient twoChipletBinX twoChipletBinY 0 ≤
          72 / 1.5 := by
        rw [bellNormFactor_def, ha0]
        exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 72) (by norm_num)
          twoChipletTerm_sum_ge_0
      have hD1 : bellNormFactor twoChipletBenchmark Finset.univ twoChipletPlacement.x
          twoChipletPlacement.y twoChipletPlacement.orient twoChipletBinX twoChipletBinY 1 ≤
          81 / 1.5 := by
        rw [bellNormFactor_def, ha1]
        exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 81) (by norm_num)
          twoChipletTerm_sum_ge_1
      rw [Fin.sum_univ_two] at hle
      rw [twoChiplet_maxBinArea b]
      linarith

/-- Separated chiplets placed far outside the interposer bin grid yield zero smoothed density
on `twoChipletBenchmark`. -/
theorem binDensity_twoChipletBenchmark_separated (D : Fin 2 → ℝ) (b : Fin 4) :
    binDensity twoChipletBenchmark D ![100, 120] ![100, 120]
      twoChipletPlacement.orient twoChipletBinX twoChipletBinY b = 0 := by
  have hsep0 : rotatedWidth (twoChipletBenchmark.chiplets 0).width
      (twoChipletBenchmark.chiplets 0).height (twoChipletPlacement.orient 0) / 2 +
      2 * twoChipletBenchmark.binGrid.binWidth b ≤
      |twoChipletBinX b - (![100, 120] : Fin 2 → ℝ) 0| := by
    rw [twoChiplet_width_0, twoChiplet_height_0, twoChiplet_binWidth b, twoChiplet_o0,
      rotatedWidth_deg0]
    fin_cases b <;> norm_num
  have hsep1 : rotatedWidth (twoChipletBenchmark.chiplets 1).width
      (twoChipletBenchmark.chiplets 1).height (twoChipletPlacement.orient 1) / 2 +
      2 * twoChipletBenchmark.binGrid.binWidth b ≤
      |twoChipletBinX b - (![100, 120] : Fin 2 → ℝ) 1| := by
    rw [twoChiplet_width_1, twoChiplet_height_1, twoChiplet_binWidth b, twoChiplet_o1,
      rotatedWidth_deg90]
    fin_cases b <;> norm_num
  refine binDensity_zero_of_all_separated twoChipletBenchmark D ![100, 120] ![100, 120]
    twoChipletPlacement.orient twoChipletBinX twoChipletBinY
    (by rw [twoChiplet_binWidth b]; norm_num)
    (by rw [twoChiplet_binHeight b]; norm_num) fun i ↦ ?_
  left
  fin_cases i
  · exact hsep0
  · exact hsep1

end BenchmarkVerification

end ChipletPlacement

end
