module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Limit cycles
   appearing from the perturbation of a cubic isochronous center", arXiv:2503.09014,
   https://arxiv.org/abs/2503.09014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.LimitCycle.Polar
public import PaperLib.Dynamics.PlanarCenter.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.FilledHull

/-!
# Definitions and Planar Center Structure for System $S_2^*$

Core definitions and Section 1 dynamical properties for the cubic isochronous center $S_2^*$ and
its polynomial perturbations from Jihua Yang and Qipeng Zhang, *Limit cycles appearing from the
perturbation of a cubic isochronous center* (`arXiv:2503.09014`):

## Main declarations

1. **Vector fields, first integral, and integrating factor**: `s2StarField` (`S₂*`,
   `main.tex:61`), `perturbedS2StarField` (Eq `(1.3)`), `firstIntegralH` (Eq `(1.4)`),
   `integratingFactorMu`, `s2StarAnnulus`, `s2StarPuncturedAnnulus`.
2. **Polar level-curve parameterization and center structure**: `s2StarRadius` (Eq `(2.2)`),
   `s2StarOrbit`, proof that `s2StarOrbit h` is a `2π`-periodic integral curve of `s2StarField`
   surrounding `(0, 0)` with minimal period `2π`, exact characterization
   `Dynamics.periodAnnulus s2StarField Set.univ (0, 0) = s2StarAnnulus`, and
   `Dynamics.IsNonDegeneratePlanarCenter s2StarField Set.univ (0, 0)`.
3. **Abelian integral and Section 2 auxiliary integrals**: `abelianIntegral` (Eq `(1.5)`),
   `i1Fun`, `coeffTwo`, `greenCoeff`, `cDelta`, `iijIntegral` (`main.tex:118–121`, Eq `(2.4)`),
   `akIntegral` (`main.tex:155`), `lkIntegral` (Eq `(2.7)`), and `IsPlanarLimitCycle`.

## Source correspondence

- `main.tex:61` (`S_2^*`), `main.tex:69-72` (Eq `(1.3)`), `main.tex:74-77` (Eq `(1.4)`),
  `main.tex:80` (Eq `(1.5)`), `main.tex:98` (Eq `(2.2)`), `main.tex:102-121` (Eqs `(2.3)`-`(2.4)`),
  `main.tex:155` (`A_k(h)`), `main.tex:157-159` (Eq `(2.7)`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2503_09014

open PaperLib

/-! ### 1. System $S_2^*$, Perturbation `(1.3)`, First Integral `(1.4)`, and Period Annulus -/

/-- Unperturbed cubic isochronous center vector field $S_2^*$ (`main.tex:61`) on `ℝ × ℝ`:
`(-y + x^3 - x y^2, x + x^2 y - y^3)`. -/
def s2StarField (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 + p.1 ^ 3 - p.1 * p.2 ^ 2, p.1 + p.1 ^ 2 * p.2 - p.2 ^ 3)

/-- Defining equality for `s2StarField`. -/
theorem s2StarField_def : s2StarField = fun p : ℝ × ℝ ↦
    (-p.2 + p.1 ^ 3 - p.1 * p.2 ^ 2, p.1 + p.1 ^ 2 * p.2 - p.2 ^ 3) := by rfl

/-- Pointwise evaluation of `s2StarField`. -/
@[simp, grind =]
theorem s2StarField_apply (p : ℝ × ℝ) :
    s2StarField p = (-p.2 + p.1 ^ 3 - p.1 * p.2 ^ 2, p.1 + p.1 ^ 2 * p.2 - p.2 ^ 3) := by rfl

/-- Evaluation of a bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` at `p : ℝ × ℝ`. -/
def evalTwo (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] f

/-- Defining equality for `evalTwo`. -/
theorem evalTwo_def (f : MvPolynomial (Fin 2) ℝ) :
    evalTwo f = fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] f := by rfl

/-- Pointwise evaluation of `evalTwo`. -/
@[simp, grind =]
theorem evalTwo_apply (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    evalTwo f p = MvPolynomial.eval ![p.1, p.2] f := by rfl

/-- Coefficient `a_{i,j}` of `x^i y^j` in a bivariate polynomial `f : MvPolynomial (Fin 2) ℝ`. -/
def coeffTwo (f : MvPolynomial (Fin 2) ℝ) (i j : ℕ) : ℝ :=
  f.coeff (Finsupp.single 0 i + Finsupp.single 1 j)

/-- Defining equality for `coeffTwo`. -/
theorem coeffTwo_def (f : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    coeffTwo f i j = f.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by rfl

/-- Perturbed cubic system `(1.3)`: `s2StarField p + ε • (f p, g p)`. -/
def perturbedS2StarField (f g : MvPolynomial (Fin 2) ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((s2StarField p).1 + ε * evalTwo f p, (s2StarField p).2 + ε * evalTwo g p)

/-- Defining equality for `perturbedS2StarField`. -/
theorem perturbedS2StarField_def (f g : MvPolynomial (Fin 2) ℝ) (ε : ℝ) :
    perturbedS2StarField f g ε = fun p : ℝ × ℝ ↦
      ((s2StarField p).1 + ε * evalTwo f p, (s2StarField p).2 + ε * evalTwo g p) := by rfl

/-- Pointwise evaluation of `perturbedS2StarField`. -/
@[simp, grind =]
theorem perturbedS2StarField_apply (f g : MvPolynomial (Fin 2) ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    perturbedS2StarField f g ε p =
      ((s2StarField p).1 + ε * evalTwo f p, (s2StarField p).2 + ε * evalTwo g p) := by rfl

/-- At `ε = 0`, the perturbed vector field reduces to the unperturbed center `s2StarField`. -/
theorem perturbedS2StarField_zero (f g : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    perturbedS2StarField f g 0 p = s2StarField p := by
  simp [perturbedS2StarField_apply]

/-- First integral `H(x, y) = (x^2 + y^2) / (1 + 2xy)` of `S_2^*` in `(1.4)`. -/
def firstIntegralH (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2) / (1 + 2 * p.1 * p.2)

/-- Defining equality for `firstIntegralH`. -/
theorem firstIntegralH_def :
    firstIntegralH = fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / (1 + 2 * p.1 * p.2) := by rfl

/-- Pointwise evaluation of `firstIntegralH`. -/
@[simp, grind =]
theorem firstIntegralH_apply (p : ℝ × ℝ) :
    firstIntegralH p = (p.1 ^ 2 + p.2 ^ 2) / (1 + 2 * p.1 * p.2) := by rfl

/-- Integrating factor `μ(x, y) = 2 / (1 + 2xy)^2` of `S_2^*` in `(1.4)`. -/
def integratingFactorMu (p : ℝ × ℝ) : ℝ :=
  2 / (1 + 2 * p.1 * p.2) ^ 2

/-- Defining equality for `integratingFactorMu`. -/
theorem integratingFactorMu_def :
    integratingFactorMu = fun p : ℝ × ℝ ↦ 2 / (1 + 2 * p.1 * p.2) ^ 2 := by rfl

/-- Pointwise evaluation of `integratingFactorMu`. -/
@[simp, grind =]
theorem integratingFactorMu_apply (p : ℝ × ℝ) :
    integratingFactorMu p = 2 / (1 + 2 * p.1 * p.2) ^ 2 := by rfl

/-- Open period annulus (including the center at `(0, 0)`) `{(x, y) | |x - y| < 1}`. -/
def s2StarAnnulus : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| < 1}

/-- Defining equality for `s2StarAnnulus`. -/
theorem s2StarAnnulus_def : s2StarAnnulus = {p : ℝ × ℝ | |p.1 - p.2| < 1} := by rfl

/-- Membership characterization for `s2StarAnnulus`. -/
@[simp, grind =]
theorem mem_s2StarAnnulus_iff {p : ℝ × ℝ} : p ∈ s2StarAnnulus ↔ |p.1 - p.2| < 1 := by
  exact Iff.rfl

/-- Punctured period annulus `{(x, y) ≠ (0, 0) | |x - y| < 1}`. -/
def s2StarPuncturedAnnulus : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ≠ (0, 0) ∧ |p.1 - p.2| < 1}

/-- Defining equality for `s2StarPuncturedAnnulus`. -/
theorem s2StarPuncturedAnnulus_def :
    s2StarPuncturedAnnulus = {p : ℝ × ℝ | p ≠ (0, 0) ∧ |p.1 - p.2| < 1} := by rfl

/-- Membership characterization for `s2StarPuncturedAnnulus`. -/
@[simp, grind =]
theorem mem_s2StarPuncturedAnnulus_iff {p : ℝ × ℝ} :
    p ∈ s2StarPuncturedAnnulus ↔ p ≠ (0, 0) ∧ |p.1 - p.2| < 1 := by exact Iff.rfl

/-- `s2StarAnnulus` is open in `ℝ × ℝ`. -/
theorem isOpen_s2StarAnnulus : IsOpen s2StarAnnulus :=
  isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const

/-- `s2StarPuncturedAnnulus` is open in `ℝ × ℝ`. -/
theorem isOpen_s2StarPuncturedAnnulus : IsOpen s2StarPuncturedAnnulus := by
  have heq : s2StarPuncturedAnnulus = ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ∩ s2StarAnnulus := by
    ext p; simp [s2StarPuncturedAnnulus_def, s2StarAnnulus_def]
  rw [heq]
  exact isOpen_compl_singleton.inter isOpen_s2StarAnnulus

private lemma sq_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : x ^ 2 < 1 := by
  nlinarith [sq_abs x, abs_nonneg x]

private lemma abs_lt_one_of_sq_lt_one {x : ℝ} (hx : x ^ 2 < 1) : |x| < 1 := by
  by_contra hle
  have h1 : 1 ≤ |x| := not_lt.mp hle
  nlinarith [sq_abs x]

/-- On `s2StarAnnulus`, the denominator `1 + 2xy` is strictly positive (in fact `> x^2 + y^2`). -/
theorem one_add_two_mul_pos_of_mem_annulus {p : ℝ × ℝ} (hp : p ∈ s2StarAnnulus) :
    0 < 1 + 2 * p.1 * p.2 := by
  rw [mem_s2StarAnnulus_iff] at hp
  have hsq : (p.1 - p.2) ^ 2 < 1 := sq_lt_one_of_abs_lt_one hp
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- A point lies in `s2StarPuncturedAnnulus` iff `1 + 2xy > 0` and `0 < H(x, y) < 1`. -/
theorem mem_s2StarPuncturedAnnulus_iff_firstIntegralH {p : ℝ × ℝ} :
    p ∈ s2StarPuncturedAnnulus ↔
      0 < 1 + 2 * p.1 * p.2 ∧ firstIntegralH p ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · intro hp
    have hden : 0 < 1 + 2 * p.1 * p.2 := one_add_two_mul_pos_of_mem_annulus hp.2
    have hnum : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : p.1 ^ 2 + p.2 ^ 2 = 0 := le_antisymm hle (by positivity)
      exact hp.1 (Prod.ext (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
        (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
    have hlt1 : firstIntegralH p < 1 := by
      rw [firstIntegralH_apply, div_lt_one hden]
      have hsq : (p.1 - p.2) ^ 2 < 1 := sq_lt_one_of_abs_lt_one hp.2
      linarith
    exact ⟨hden, div_pos hnum hden, hlt1⟩
  · rintro ⟨hden, hpos, hlt⟩
    rw [firstIntegralH_apply] at hpos hlt
    have hnum : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle
      have hle0 : (p.1 ^ 2 + p.2 ^ 2) / (1 + 2 * p.1 * p.2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hden.le
      linarith
    have hne : p ≠ (0, 0) := fun h0 ↦ by simp [h0] at hnum
    have hsq : (p.1 - p.2) ^ 2 < 1 := by
      have h1 := (div_lt_one hden).mp hlt
      linarith
    exact ⟨hne, abs_lt_one_of_sq_lt_one hsq⟩

/-! ### 2. Polar Level Curves `(2.2)` and Non-Degenerate Center Structure -/

/-- Polar radius `r(h, θ) = √(h / (1 - h sin(2θ)))` of the level curve `Γ_h` from `(2.2)`. -/
def s2StarRadius (h θ : ℝ) : ℝ :=
  Real.sqrt (h / (1 - h * Real.sin (2 * θ)))

/-- Defining equality for `s2StarRadius`. -/
theorem s2StarRadius_def (h θ : ℝ) :
    s2StarRadius h θ = Real.sqrt (h / (1 - h * Real.sin (2 * θ))) := by rfl

/-- Pointwise evaluation of `s2StarRadius`. -/
@[simp, grind =]
theorem s2StarRadius_apply (h θ : ℝ) :
    s2StarRadius h θ = Real.sqrt (h / (1 - h * Real.sin (2 * θ))) := by rfl

/-- Counterclockwise polar parameterization of the level curve `Γ_h = {H = h}`. -/
def s2StarOrbit (h θ : ℝ) : ℝ × ℝ :=
  Dynamics.polarCoord (s2StarRadius h θ) θ

/-- Defining equality for `s2StarOrbit`. -/
theorem s2StarOrbit_def (h θ : ℝ) :
    s2StarOrbit h θ = Dynamics.polarCoord (s2StarRadius h θ) θ := by rfl

/-- Pointwise evaluation of `s2StarOrbit`. -/
@[simp, grind =]
theorem s2StarOrbit_apply (h θ : ℝ) :
    s2StarOrbit h θ = Dynamics.polarCoord (s2StarRadius h θ) θ := by rfl

/-- For `h ∈ (0, 1)`, `1 - h sin(2θ) > 0` for all `θ`. -/
theorem one_sub_mul_sin_two_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    0 < 1 - h * Real.sin (2 * θ) := by
  have hle : h * Real.sin (2 * θ) ≤ h := mul_le_of_le_one_right hh.1.le (Real.sin_le_one _)
  linarith [hh.2]

/-- Positivity of `s2StarRadius h θ` for `h ∈ (0, 1)`. -/
theorem s2StarRadius_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    0 < s2StarRadius h θ :=
  Real.sqrt_pos.mpr (div_pos hh.1 (one_sub_mul_sin_two_pos hh θ))

/-- Squared radius formula `r(h, θ)^2 = h / (1 - h sin(2θ))` for `h ∈ (0, 1)`. -/
theorem sq_s2StarRadius {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    s2StarRadius h θ ^ 2 = h / (1 - h * Real.sin (2 * θ)) :=
  Real.sq_sqrt (div_pos hh.1 (one_sub_mul_sin_two_pos hh θ)).le

/-- `2π`-periodicity of `s2StarRadius h` in `θ`. -/
theorem s2StarRadius_periodic (h : ℝ) : Function.Periodic (s2StarRadius h) (2 * Real.pi) := by
  intro θ
  have hsin : Real.sin (2 * (θ + 2 * Real.pi)) = Real.sin (2 * θ) := by
    rw [show 2 * (θ + 2 * Real.pi) = (2 * θ + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  simp only [s2StarRadius_apply, hsin]

/-- `2π`-periodicity of `s2StarOrbit h` in `θ`. -/
theorem s2StarOrbit_periodic (h : ℝ) : Function.Periodic (s2StarOrbit h) (2 * Real.pi) :=
  fun θ ↦ by
    rw [s2StarOrbit_apply, s2StarOrbit_apply, s2StarRadius_periodic h θ,
      Dynamics.polarCoord_add_two_pi]

/-- At `θ = 0`, `s2StarOrbit h 0 = (√h, 0)`. -/
theorem s2StarOrbit_zero (h : ℝ) :
    s2StarOrbit h 0 = (Real.sqrt h, 0) := by
  simp [s2StarOrbit_apply, s2StarRadius_apply, Dynamics.polarCoord_zero_right]

/-- Level-set invariance: `H(s2StarOrbit h θ) = h` for all `h ∈ (0, 1)` and `θ`. -/
theorem firstIntegralH_s2StarOrbit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    firstIntegralH (s2StarOrbit h θ) = h := by
  have hden : 1 - h * Real.sin (2 * θ) ≠ 0 := (one_sub_mul_sin_two_pos hh θ).ne'
  have hr2 : s2StarRadius h θ ^ 2 = h / (1 - h * Real.sin (2 * θ)) := sq_s2StarRadius hh θ
  have hxy : 2 * (s2StarOrbit h θ).1 * (s2StarOrbit h θ).2 =
      s2StarRadius h θ ^ 2 * Real.sin (2 * θ) := by
    simp [s2StarOrbit_apply, Dynamics.polarCoord_def, Real.sin_two_mul]
    ring
  have hsq : (s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2 = s2StarRadius h θ ^ 2 := by
    rw [s2StarOrbit_apply, Dynamics.fst_sq_add_snd_sq_polarCoord]
  rw [firstIntegralH_apply, hsq, hxy, hr2]
  field_simp [hden]
  ring

/-- For `h ∈ (0, 1)`, `s2StarOrbit h θ` lies in `s2StarPuncturedAnnulus` for all `θ`. -/
theorem s2StarOrbit_mem_puncturedAnnulus {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    s2StarOrbit h θ ∈ s2StarPuncturedAnnulus := by
  rw [mem_s2StarPuncturedAnnulus_iff_firstIntegralH]
  have hden : 1 + 2 * (s2StarOrbit h θ).1 * (s2StarOrbit h θ).2 =
      1 / (1 - h * Real.sin (2 * θ)) := by
    have h1 : 2 * (s2StarOrbit h θ).1 * (s2StarOrbit h θ).2 =
        s2StarRadius h θ ^ 2 * Real.sin (2 * θ) := by
      simp [s2StarOrbit_apply, Dynamics.polarCoord_def, Real.sin_two_mul]
      ring
    rw [h1, sq_s2StarRadius hh θ]
    field_simp [(one_sub_mul_sin_two_pos hh θ).ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (one_sub_mul_sin_two_pos hh θ)
  · rw [firstIntegralH_s2StarOrbit hh θ]
    exact hh

/-- Angular derivative of `s2StarRadius h`: `r'(θ) = r(θ)^3 cos(2θ)`. -/
theorem hasDerivAt_s2StarRadius {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (s2StarRadius h) (s2StarRadius h θ ^ 3 * Real.cos (2 * θ)) θ := by
  have hden_pos := one_sub_mul_sin_two_pos hh θ
  have hden_ne : 1 - h * Real.sin (2 * θ) ≠ 0 := hden_pos.ne'
  have hsin : HasDerivAt (fun t ↦ 1 - h * Real.sin (2 * t)) (-2 * h * Real.cos (2 * θ)) θ := by
    have h1 : HasDerivAt (fun t ↦ Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id' θ).const_mul 2)
    convert (hasDerivAt_const θ 1).sub (h1.const_mul h) using 1
    ring
  have hfrac : HasDerivAt (fun t ↦ h / (1 - h * Real.sin (2 * t)))
      (h * (2 * h * Real.cos (2 * θ)) / (1 - h * Real.sin (2 * θ)) ^ 2) θ := by
    have hi := hsin.inv hden_ne
    convert hi.const_mul h using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  have hsq : HasDerivAt (s2StarRadius h)
      ((h * (2 * h * Real.cos (2 * θ)) / (1 - h * Real.sin (2 * θ)) ^ 2) /
        (2 * s2StarRadius h θ)) θ :=
    HasDerivAt.sqrt hfrac (div_pos hh.1 hden_pos).ne'
  refine hsq.congr_deriv ?_
  have hr_ne : s2StarRadius h θ ≠ 0 := (s2StarRadius_pos hh θ).ne'
  have hr2 : s2StarRadius h θ ^ 2 = h / (1 - h * Real.sin (2 * θ)) := sq_s2StarRadius hh θ
  have hr4 : s2StarRadius h θ ^ 4 * (1 - h * Real.sin (2 * θ)) ^ 2 = h ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hr2, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
  field_simp [hr_ne, hden_ne]
  linear_combination -Real.cos (2 * θ) * hr4

/-- `s2StarOrbit h` satisfies the autonomous ODE of `s2StarField` (`dθ/dt = 1`). -/
theorem hasDerivAt_s2StarOrbit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (s2StarOrbit h) (s2StarField (s2StarOrbit h θ)) θ := by
  have hr : HasDerivAt (s2StarRadius h) (s2StarRadius h θ ^ 3 * Real.cos (2 * θ)) θ :=
    hasDerivAt_s2StarRadius hh θ
  have hθ : HasDerivAt (id : ℝ → ℝ) 1 θ := hasDerivAt_id θ
  change HasDerivAt (fun t ↦ Dynamics.polarCoord (s2StarRadius h t) (id t))
    (s2StarField (s2StarOrbit h θ)) θ
  rw [Dynamics.hasDerivAt_polarCoord_iff hr hθ (s2StarRadius_pos hh θ).ne']
  simp only [id_eq, s2StarOrbit_apply, Dynamics.polarRadialVel_apply,
    Dynamics.polarAngularVel_apply, Dynamics.polarCoord_def, s2StarField_apply]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_⟩
  · rw [Real.cos_two_mul']
    calc s2StarRadius h θ ^ 3 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
        = s2StarRadius h θ ^ 3 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) *
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [htrig, mul_one]
      _ = _ := by ring
  · have hr_ne : s2StarRadius h θ ≠ 0 := (s2StarRadius_pos hh θ).ne'
    have hnum : -(-(s2StarRadius h θ * Real.sin θ) + (s2StarRadius h θ * Real.cos θ) ^ 3 -
        s2StarRadius h θ * Real.cos θ * (s2StarRadius h θ * Real.sin θ) ^ 2) * Real.sin θ +
        (s2StarRadius h θ * Real.cos θ + (s2StarRadius h θ * Real.cos θ) ^ 2 *
          (s2StarRadius h θ * Real.sin θ) - (s2StarRadius h θ * Real.sin θ) ^ 3) * Real.cos θ =
        s2StarRadius h θ := by
      linear_combination s2StarRadius h θ * htrig
    rw [hnum, div_self hr_ne]

/-- `s2StarOrbit h` is a global integral curve of `s2StarField` in `s2StarPuncturedAnnulus`. -/
theorem isPlanarIntegralCurveIn_s2StarOrbit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Dynamics.IsPlanarIntegralCurveIn s2StarField s2StarPuncturedAnnulus (Real.sqrt h, 0)
      (s2StarOrbit h) :=
  ⟨s2StarOrbit_zero h, fun t ↦ s2StarOrbit_mem_puncturedAnnulus hh t,
    fun t ↦ hasDerivAt_s2StarOrbit hh t⟩

/-- Minimal positive period of `s2StarOrbit h` is `2π` for every `h ∈ (0, 1)` (isochronicity). -/
theorem orbitMinimalPeriod_s2StarOrbit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Dynamics.orbitMinimalPeriod (s2StarOrbit h) = 2 * Real.pi := by
  refine le_antisymm
    (Dynamics.orbitMinimalPeriod_le_of_periodic Real.two_pi_pos (s2StarOrbit_periodic h))
    (le_csInf ⟨2 * Real.pi, Real.two_pi_pos, s2StarOrbit_periodic h⟩ ?_)
  rintro T ⟨hT_pos, hper⟩
  have hT0 := hper 0
  rw [zero_add, s2StarOrbit_zero h, s2StarOrbit_apply] at hT0
  have hfst := congrArg Prod.fst hT0
  have hsnd := congrArg Prod.snd hT0
  have hr_pos : 0 < s2StarRadius h T := s2StarRadius_pos hh T
  have hsin : Real.sin T = 0 := by
    have hmul : s2StarRadius h T * Real.sin T = 0 := hsnd
    exact (mul_eq_zero.mp hmul).resolve_left hr_pos.ne'
  have hcos_pos : 0 < Real.cos T := by
    have hmul : s2StarRadius h T * Real.cos T = Real.sqrt h := hfst
    have hsq : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh.1
    exact pos_of_mul_pos_right (hmul.symm ▸ hsq) hr_pos.le
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hkeven : Even k := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    obtain ⟨j, hj⟩ := hodd
    have hcos_neg : Real.cos T = -1 := by
      rw [← hk, hj]
      push_cast
      rw [show (2 * (j : ℝ) + 1) * Real.pi = (j : ℝ) * (2 * Real.pi) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_int_mul_two_pi]
    linarith
  obtain ⟨m, rfl⟩ := hkeven
  have hm_pos : 1 ≤ m := by
    by_contra hm_le
    have hle0 : ((m + m : ℤ) : ℝ) * Real.pi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : m + m ≤ 0)) Real.pi_pos.le
    linarith
  have hm_ge : (2 : ℝ) * Real.pi ≤ ((m + m : ℤ) : ℝ) * Real.pi := by
    have h2 : (2 : ℝ) ≤ ((m + m : ℤ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + m)
    exact mul_le_mul_of_nonneg_right h2 Real.pi_pos.le
  linarith

/-- `(0, 0)` is a non-degenerate singular point of `s2StarField`. -/
theorem isNonDegenerateSingularPt_s2StarField_zero :
    Dynamics.IsNonDegenerateSingularPt s2StarField (0, 0) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hdiff : HasFDerivAt s2StarField L (0, 0) := by
    have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 + p.1 ^ 3 - p.1 * p.2 ^ 2)
        (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have h3 := (hfst.fun_mul hfst).fun_mul hfst
      have hm := hfst.fun_mul (hsnd.fun_mul hsnd)
      have hsum := ((hsnd.fun_neg).fun_add h3).fun_sub hm
      have heq : (fun p : ℝ × ℝ ↦ -p.2 + p.1 * p.1 * p.1 - p.1 * (p.2 * p.2)) =
          fun p : ℝ × ℝ ↦ -p.2 + p.1 ^ 3 - p.1 * p.2 ^ 2 := by
        ext p; ring
      rw [heq] at hsum
      simpa using hsum
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + p.1 ^ 2 * p.2 - p.2 ^ 3)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      have hm := (hfst.fun_mul hfst).fun_mul hsnd
      have hc := (hsnd.fun_mul hsnd).fun_mul hsnd
      have hsum := (hfst.fun_add hm).fun_sub hc
      have heq : (fun p : ℝ × ℝ ↦ p.1 + p.1 * p.1 * p.2 - p.2 * p.2 * p.2) =
          fun p : ℝ × ℝ ↦ p.1 + p.1 ^ 2 * p.2 - p.2 ^ 3 := by
        ext p; ring
      rw [heq] at hsum
      simpa using hsum
    rw [s2StarField_def]
    exact h1.prodMk h2
  refine ⟨by simp [s2StarField_apply], ?_⟩
  rw [Dynamics.planarJacobianDet_eq_fderiv, hdiff.fderiv]
  simp [L]

private lemma exists_angle_s2StarOrbit_eq {q : ℝ × ℝ} (hq_ne : q ≠ (0, 0))
    (hq_ann : q ∈ s2StarAnnulus) :
    ∃ θ : ℝ, s2StarOrbit (firstIntegralH q) θ = q := by
  obtain ⟨_, hh⟩ := mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp ⟨hq_ne, hq_ann⟩
  set h := firstIntegralH q
  set r0 := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr <| by
    by_contra hle; push Not at hle
    have h0 : q.1 ^ 2 + q.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hq_ne (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
  let z0 : ℂ := ⟨q.1, q.2⟩
  have hz0_ne : z0 ≠ 0 := fun h0 ↦
    hq_ne (Prod.ext (congrArg Complex.re h0) (congrArg Complex.im h0))
  have hz0_norm : ‖z0‖ = r0 := by
    simp [z0, r0, Complex.norm_def, Complex.normSq_apply, sq]
  let θ := Complex.arg z0
  have hcos : q.1 = r0 * Real.cos θ := by
    have hc := Complex.cos_arg hz0_ne
    simp only [z0, hz0_norm] at hc
    exact ((eq_div_iff hr0_pos.ne').mp hc).symm.trans (mul_comm _ _)
  have hsin : q.2 = r0 * Real.sin θ := by
    have hs := Complex.sin_arg z0
    simp only [z0, hz0_norm] at hs
    exact ((eq_div_iff hr0_pos.ne').mp hs).symm.trans (mul_comm _ _)
  have hr0_eq : s2StarRadius h θ = r0 := by
    have hH : h = r0 ^ 2 / (1 + r0 ^ 2 * Real.sin (2 * θ)) := by
      dsimp [h]
      rw [firstIntegralH_apply, hcos, hsin, Real.sin_two_mul]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hnum : (r0 * Real.cos θ) ^ 2 + (r0 * Real.sin θ) ^ 2 = r0 ^ 2 := by
        linear_combination r0 ^ 2 * hcs
      rw [hnum]; ring_nf
    have hden1 : 0 < 1 + r0 ^ 2 * Real.sin (2 * θ) := by
      have hden0 := one_add_two_mul_pos_of_mem_annulus hq_ann
      have heq : 2 * q.1 * q.2 = r0 ^ 2 * Real.sin (2 * θ) := by
        rw [hcos, hsin, Real.sin_two_mul]; ring
      linarith
    have hden2 : 0 < 1 - h * Real.sin (2 * θ) := one_sub_mul_sin_two_pos hh θ
    have hsq : s2StarRadius h θ ^ 2 = r0 ^ 2 := by
      rw [sq_s2StarRadius hh θ, hH]
      field_simp [hden1.ne', hden2.ne']
      ring
    rw [← Real.sqrt_sq hr0_pos.le, ← hsq, Real.sqrt_sq (s2StarRadius_pos hh θ).le]
  refine ⟨θ, ?_⟩
  rw [s2StarOrbit_apply, hr0_eq]
  exact Prod.ext hcos.symm hsin.symm

private lemma isPeriodicOrbitSurrounding_s2StarOrbit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Dynamics.IsPeriodicOrbitSurrounding (0, 0) (s2StarOrbit h) := by
  refine ⟨⟨2 * Real.pi, Real.two_pi_pos, s2StarOrbit_periodic h⟩, ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · let S_in : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| < 1 ∧ firstIntegralH p < h}
    have hS_in_open : IsOpen S_in := by
      have hcont : ContinuousOn firstIntegralH s2StarAnnulus :=
        (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).continuousOn.div
          (continuous_const.add ((continuous_const.mul continuous_fst).mul
            continuous_snd)).continuousOn
          fun p hp ↦ (one_add_two_mul_pos_of_mem_annulus hp).ne'
      have hopen := hcont.isOpen_inter_preimage isOpen_s2StarAnnulus (isOpen_Iio (a := h))
      have hS_eq : S_in = s2StarAnnulus ∩ firstIntegralH ⁻¹' Iio h := by
        ext p; simp [S_in]
      rw [hS_eq]
      exact hopen
    have hS_in_norm_le : ∀ p ∈ S_in, p.1 ^ 2 + p.2 ^ 2 ≤ h / (1 - h) := by
      intro p hp
      have hp1 : p ∈ s2StarAnnulus := hp.1
      have hp2 : firstIntegralH p < h := hp.2
      have hden : 0 < 1 + 2 * p.1 * p.2 := one_add_two_mul_pos_of_mem_annulus hp1
      have hnum : p.1 ^ 2 + p.2 ^ 2 < h * (1 + 2 * p.1 * p.2) := by
        rw [firstIntegralH_apply, div_lt_iff₀ hden] at hp2
        exact hp2
      have hle : (1 - h) * (p.1 ^ 2 + p.2 ^ 2) < h := by
        nlinarith [sq_nonneg (p.1 - p.2), hh.1]
      rw [le_div_iff₀ (sub_pos.mpr hh.2)]
      linarith
    have hS_in_bdd : IsBounded S_in := by
      rw [Metric.isBounded_iff_subset_closedBall (0, 0)]
      let R : ℝ := Real.sqrt (h / (1 - h))
      refine ⟨R, fun p hp ↦ ?_⟩
      have hR_sq : R ^ 2 = h / (1 - h) :=
        Real.sq_sqrt (div_nonneg hh.1.le (sub_pos.mpr hh.2).le)
      have hsum := hS_in_norm_le p hp
      have hp1 : |p.1| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])
      have hp2 : |p.2| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_le hp1 hp2
    have hfr : frontier S_in ⊆ Set.range (s2StarOrbit h) := by
      intro p hp
      have hp_cl : p ∈ closure S_in := hp.1
      have hp_nint : p ∉ interior S_in := hp.2
      rw [hS_in_open.interior_eq] at hp_nint
      have hp_diff_le : |p.1 - p.2| ≤ 1 := by
        have hsub : S_in ⊆ {q : ℝ × ℝ | |q.1 - q.2| ≤ 1} := fun _ hq ↦ hq.1.le
        have hclosed : IsClosed {q : ℝ × ℝ | |q.1 - q.2| ≤ 1} :=
          isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
        exact closure_minimal hsub hclosed hp_cl
      have hp_ineq : p.1 ^ 2 + p.2 ^ 2 ≤ h * (1 + 2 * p.1 * p.2) := by
        have hsub : S_in ⊆ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ h * (1 + 2 * q.1 * q.2)} := by
          intro q hq
          have hden := one_add_two_mul_pos_of_mem_annulus hq.1
          rw [Set.mem_ofPred_eq]
          exact ((div_lt_iff₀ hden).mp hq.2).le
        have hclosed : IsClosed {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ h * (1 + 2 * q.1 * q.2)} :=
          isClosed_le (continuous_fst.pow 2 |>.add (continuous_snd.pow 2))
            (continuous_const.mul
              (continuous_const.add ((continuous_const.mul continuous_fst).mul continuous_snd)))
        exact closure_minimal hsub hclosed hp_cl
      have hp_ann : |p.1 - p.2| < 1 := by
        refine lt_of_le_of_ne hp_diff_le fun heq ↦ ?_
        have hsq : (p.1 - p.2) ^ 2 = 1 := by
          calc (p.1 - p.2) ^ 2 = |p.1 - p.2| ^ 2 := (sq_abs _).symm
            _ = 1 ^ 2 := by rw [heq]
            _ = 1 := one_pow 2
        have hden : 1 + 2 * p.1 * p.2 = p.1 ^ 2 + p.2 ^ 2 := by linarith
        rw [hden] at hp_ineq
        have hzero : (1 - h) * (p.1 ^ 2 + p.2 ^ 2) ≤ 0 := by linarith
        have hpos_sum : 0 < p.1 ^ 2 + p.2 ^ 2 := by
          by_contra hle
          have h0 : p.1 ^ 2 + p.2 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
          have hp10 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
          have hp20 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
          simp [hp10, hp20] at hsq
        nlinarith [sub_pos.mpr hh.2]
      have hden_pos : 0 < 1 + 2 * p.1 * p.2 := one_add_two_mul_pos_of_mem_annulus hp_ann
      have hH_le : firstIntegralH p ≤ h := by
        rw [firstIntegralH_apply, div_le_iff₀ hden_pos]; exact hp_ineq
      have hH_eq : firstIntegralH p = h := by
        refine le_antisymm hH_le ?_
        by_contra hlt
        exact hp_nint ⟨hp_ann, not_le.mp hlt⟩
      have hp_ne : p ≠ (0, 0) := fun hp0 ↦ by
        simp [hp0, firstIntegralH_apply] at hH_eq
        linarith [hh.1]
      obtain ⟨θ, hθ⟩ := exists_angle_s2StarOrbit_eq hp_ne hp_ann
      exact ⟨θ, by rwa [hH_eq] at hθ⟩
    exact TauCeti.subset_filledHull_of_frontier_subset hS_in_bdd hfr
      ⟨by simp, by simp [firstIntegralH_apply, hh.1]⟩
  · exact (s2StarOrbit_mem_puncturedAnnulus hh t).1 ht

private lemma s2StarOrbit_definesPeriodicOrbit {q : ℝ × ℝ} (hq_ne : q ≠ (0, 0))
    (hq_ann : q ∈ s2StarAnnulus) :
    Dynamics.DefinesPeriodicOrbitSurrounding s2StarField Set.univ (0, 0) q := by
  obtain ⟨_, hh⟩ := mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp ⟨hq_ne, hq_ann⟩
  set h := firstIntegralH q
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_s2StarOrbit_eq hq_ne hq_ann
  refine ⟨fun t ↦ s2StarOrbit h (t + θ₀), ⟨?_, fun _ ↦ Set.mem_univ _, fun t ↦ ?_⟩,
    (isPeriodicOrbitSurrounding_s2StarOrbit hh).shift θ₀⟩
  · dsimp only; rw [zero_add]; exact hθ₀
  · simpa [Function.comp_def] using
      (hasDerivAt_s2StarOrbit hh (t + θ₀)).scomp t ((hasDerivAt_id' t).add_const θ₀)

private lemma diff_ge_one_invariant {γ : ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (hγ : Dynamics.IsPlanarIntegralCurveIn s2StarField Set.univ q γ)
    (hq : 1 ≤ q.1 - q.2) (t : ℝ) : 1 ≤ (γ t).1 - (γ t).2 := by
  let u : ℝ → ℝ := fun s ↦ (γ s).1 - (γ s).2
  let a : ℝ → ℝ := fun s ↦ ((γ s).1 + (γ s).2) * (u s + 1)
  have ha_cont : Continuous a := by
    have hγc : Continuous γ := hγ.continuous
    exact (hγc.fst.add hγc.snd).mul ((hγc.fst.sub hγc.snd).add continuous_const)
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, a r
  have hA : ∀ s, HasDerivAt A (a s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 s)
      (ha_cont.stronglyMeasurableAtFilter _ _) ha_cont.continuousAt
  let w : ℝ → ℝ := fun s ↦ (u s - 1) * Real.exp (-A s)
  have hu : ∀ s, HasDerivAt u (a s * (u s - 1)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun r ↦ (γ r).1) (s2StarField (γ s)).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ.2.2 s)
    have hd2 : HasDerivAt (fun r ↦ (γ r).2) (s2StarField (γ s)).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ.2.2 s)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [s2StarField_apply, a, u]
    ring
  have hw0 : ∀ s, HasDerivAt w 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-A r)) (Real.exp (-A s) * (-a s)) s :=
      (hA s).neg.exp
    refine (((hu s).sub_const 1).mul hexp).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hw0 s).differentiableAt)
    (fun s ↦ (hw0 s).deriv) t 0
  have hw_eq : w t = (u 0 - 1) := by simpa [w, A] using hconst
  have hmul : (u t - 1) * Real.exp (-A t) = (q.1 - q.2 - 1) := by
    simpa [w, u, hγ.1] using hw_eq
  have hnonneg : 0 ≤ (u t - 1) * Real.exp (-A t) := by rw [hmul]; linarith
  have hpos : 0 ≤ u t - 1 :=
    nonneg_of_mul_nonneg_left hnonneg (Real.exp_pos _)
  linarith

private lemma diff_le_neg_one_invariant {γ : ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (hγ : Dynamics.IsPlanarIntegralCurveIn s2StarField Set.univ q γ)
    (hq : q.1 - q.2 ≤ -1) (t : ℝ) : (γ t).1 - (γ t).2 ≤ -1 := by
  let u : ℝ → ℝ := fun s ↦ (γ s).1 - (γ s).2
  let b : ℝ → ℝ := fun s ↦ ((γ s).1 + (γ s).2) * (u s - 1)
  have hb_cont : Continuous b := by
    have hγc : Continuous γ := hγ.continuous
    exact (hγc.fst.add hγc.snd).mul ((hγc.fst.sub hγc.snd).sub continuous_const)
  let B : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, b r
  have hB : ∀ s, HasDerivAt B (b s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable 0 s)
      (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
  let w : ℝ → ℝ := fun s ↦ (u s + 1) * Real.exp (-B s)
  have hu : ∀ s, HasDerivAt u (b s * (u s + 1)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun r ↦ (γ r).1) (s2StarField (γ s)).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ.2.2 s)
    have hd2 : HasDerivAt (fun r ↦ (γ r).2) (s2StarField (γ s)).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ.2.2 s)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [s2StarField_apply, b, u]
    ring
  have hw0 : ∀ s, HasDerivAt w 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-B r)) (Real.exp (-B s) * (-b s)) s :=
      (hB s).neg.exp
    refine (((hu s).add_const 1).mul hexp).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hw0 s).differentiableAt)
    (fun s ↦ (hw0 s).deriv) t 0
  have hw_eq : w t = (u 0 + 1) := by simpa [w, B] using hconst
  have hmul : (u t + 1) * Real.exp (-B t) = (q.1 - q.2 + 1) := by
    simpa [w, u, hγ.1] using hw_eq
  have hnonpos : (u t + 1) * Real.exp (-B t) ≤ 0 := by rw [hmul]; linarith
  have hle : u t + 1 ≤ 0 :=
    nonpos_of_mul_nonpos_left hnonpos (Real.exp_pos _)
  linarith

private lemma zero_notMem_filledHull_of_range_subset_ge {K : Set (ℝ × ℝ)}
    (hK : K ⊆ {p : ℝ × ℝ | 1 ≤ p.1 - p.2}) : (0, 0) ∉ TauCeti.filledHull K := by
  let H : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ p.1 - p.2}
  have hcompl : Hᶜ = {p : ℝ × ℝ | p.1 - p.2 < 1} := by ext p; simp [H]
  have hconv : Convex ℝ Hᶜ := by
    rw [hcompl]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add] at hx hy ⊢
    have hlin : (a * x.1 + b * y.1) - (a * x.2 + b * y.2) =
        a * (x.1 - x.2) + b * (y.1 - y.2) := by ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * (x.1 - x.2) < a * 1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * (y.1 - y.2) ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have h0 : (0, 0) ∈ Hᶜ := by simp [H]
  have hsub_comp : Hᶜ ⊆ connectedComponentIn Hᶜ (0, 0) :=
    (hconv.isPathConnected ⟨(0, 0), h0⟩).isConnected.isPreconnected.subset_connectedComponentIn
      h0 Subset.rfl
  have hunb : ¬ IsBounded (connectedComponentIn Hᶜ (0, 0)) := by
    intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall (0, 0)] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    let M := max R 0 + 1
    have hmem : (-M, (0 : ℝ)) ∈ Hᶜ := by simp [H, M]; linarith [le_max_right R 0]
    have hball := hR (hsub_comp hmem)
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      at hball
    have h1 : |(-M)| ≤ R := (le_max_left _ _).trans hball
    have h2 : M ≤ R := (le_abs_self M).trans (by simpa using h1)
    linarith [le_max_left R 0]
  intro hmem
  exact hunb (TauCeti.mem_filledHull_iff.mp (TauCeti.filledHull_mono hK hmem))

private lemma zero_notMem_filledHull_of_range_subset_le {K : Set (ℝ × ℝ)}
    (hK : K ⊆ {p : ℝ × ℝ | p.1 - p.2 ≤ -1}) : (0, 0) ∉ TauCeti.filledHull K := by
  let H : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - p.2 ≤ -1}
  have hcompl : Hᶜ = {p : ℝ × ℝ | -1 < p.1 - p.2} := by ext p; simp [H]
  have hconv : Convex ℝ Hᶜ := by
    rw [hcompl]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add] at hx hy ⊢
    have hlin : (a * x.1 + b * y.1) - (a * x.2 + b * y.2) =
        a * (x.1 - x.2) + b * (y.1 - y.2) := by ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * (-1) < a * (x.1 - x.2) := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * (-1) ≤ b * (y.1 - y.2) := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have h0 : (0, 0) ∈ Hᶜ := by simp [H]
  have hsub_comp : Hᶜ ⊆ connectedComponentIn Hᶜ (0, 0) :=
    (hconv.isPathConnected ⟨(0, 0), h0⟩).isConnected.isPreconnected.subset_connectedComponentIn
      h0 Subset.rfl
  have hunb : ¬ IsBounded (connectedComponentIn Hᶜ (0, 0)) := by
    intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall (0, 0)] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    let M := max R 0 + 1
    have hmem : (M, (0 : ℝ)) ∈ Hᶜ := by simp [H, M]; linarith [le_max_right R 0]
    have hball := hR (hsub_comp hmem)
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      at hball
    have h1 : |M| ≤ R := (le_max_left _ _).trans hball
    have h2 : M ≤ R := (le_abs_self M).trans h1
    linarith [le_max_left R 0]
  intro hmem
  exact hunb (TauCeti.mem_filledHull_iff.mp (TauCeti.filledHull_mono hK hmem))

/-- Exact period annulus of $S_2^*$ around `(0, 0)` equals `s2StarAnnulus = {|x - y| < 1}`. -/
theorem periodAnnulus_s2StarField_eq :
    Dynamics.periodAnnulus s2StarField Set.univ (0, 0) = s2StarAnnulus := by
  refine Set.Subset.antisymm ?_ ?_
  · intro q hq
    by_cases hq0 : q = (0, 0)
    · simp [hq0, s2StarAnnulus_def]
    · obtain ⟨γ, hγ, hper⟩ := Dynamics.definesPeriodicOrbitSurrounding_of_mem_periodAnnulus hq hq0
      by_contra hnot
      rw [mem_s2StarAnnulus_iff, not_lt, le_abs] at hnot
      rcases hnot with hge | hle
      · have hsub : Set.range γ ⊆ {p : ℝ × ℝ | 1 ≤ p.1 - p.2} := by
          rintro _ ⟨t, rfl⟩; exact diff_ge_one_invariant hγ hge t
        exact zero_notMem_filledHull_of_range_subset_ge hsub hper.2.1
      · have hle' : q.1 - q.2 ≤ -1 := by linarith
        have hsub : Set.range γ ⊆ {p : ℝ × ℝ | p.1 - p.2 ≤ -1} := by
          rintro _ ⟨t, rfl⟩; exact diff_le_neg_one_invariant hγ hle' t
        exact zero_notMem_filledHull_of_range_subset_le hsub hper.2.1
  · exact Dynamics.subset_periodAnnulus_of_isOpen isOpen_s2StarAnnulus (Set.subset_univ _)
      fun r hr ↦ s2StarOrbit_definesPeriodicOrbit hr.2 hr.1

/-- `(0, 0)` is a non-degenerate planar center of `s2StarField` (`S_2^*`). -/
theorem isNonDegeneratePlanarCenter_s2StarField :
    Dynamics.IsNonDegeneratePlanarCenter s2StarField Set.univ (0, 0) := by
  refine ⟨Dynamics.isPlanarCenter_iff_mem_periodAnnulus.mpr ⟨Set.mem_univ _,
    isNonDegenerateSingularPt_s2StarField_zero.1, ?_⟩,
    isNonDegenerateSingularPt_s2StarField_zero⟩
  rw [periodAnnulus_s2StarField_eq]
  simp

/-! ### 3. Abelian Integral `(1.5)`, Auxiliary Integrals, and Limit Cycles -/

/-- Abelian integral `I(h) = ∮_{Γ_h} μ(x,y) g(x,y) dx - μ(x,y) f(x,y) dy` of `(1.5)`. -/
def abelianIntegral (f g : MvPolynomial (Fin 2) ℝ) (h : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi,
    integratingFactorMu (s2StarOrbit h θ) *
      (evalTwo g (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).1) θ -
        evalTwo f (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).2) θ)

/-- Defining equality for `abelianIntegral`. -/
theorem abelianIntegral_def (f g : MvPolynomial (Fin 2) ℝ) (h : ℝ) :
    abelianIntegral f g h =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        integratingFactorMu (s2StarOrbit h θ) *
          (evalTwo g (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).1) θ -
            evalTwo f (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).2) θ) := by rfl

/-- Reduced Abelian integral `I_1(h) = h^(-2) I(h)` from `(2.4)`. -/
def i1Fun (f g : MvPolynomial (Fin 2) ℝ) (h : ℝ) : ℝ :=
  abelianIntegral f g h / h ^ 2

/-- Defining equality for `i1Fun`. -/
theorem i1Fun_def (f g : MvPolynomial (Fin 2) ℝ) (h : ℝ) :
    i1Fun f g h = abelianIntegral f g h / h ^ 2 := by rfl

/-- Monomial coefficient `c_{i,j}` in Green's formula `(2.3)` for `f, g`. -/
def greenCoeff (f g : MvPolynomial (Fin 2) ℝ) (i j : ℕ) : ℝ :=
  (if 2 ≤ i then -2 * ((j : ℝ) + 1) * coeffTwo g (i - 2) (j + 1) else 0) +
    (if 1 ≤ j then 2 * (5 - (j : ℝ)) * coeffTwo g i (j - 1) else 0) +
    (if 2 ≤ j then -2 * ((i : ℝ) + 1) * coeffTwo f (i + 1) (j - 2) else 0) +
    (if 1 ≤ i then 2 * (5 - (i : ℝ)) * coeffTwo f (i - 1) j else 0)

/-- Defining equality for `greenCoeff`. -/
theorem greenCoeff_def (f g : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    greenCoeff f g i j =
      (if 2 ≤ i then -2 * ((j : ℝ) + 1) * coeffTwo g (i - 2) (j + 1) else 0) +
        (if 1 ≤ j then 2 * (5 - (j : ℝ)) * coeffTwo g i (j - 1) else 0) +
        (if 2 ≤ j then -2 * ((i : ℝ) + 1) * coeffTwo f (i + 1) (j - 2) else 0) +
        (if 1 ≤ i then 2 * (5 - (i : ℝ)) * coeffTwo f (i - 1) j else 0) := by rfl

/-- Auxiliary integral `I_{i,j}(h)` from `(2.4)`. -/
def iijIntegral (h : ℝ) (i j : ℕ) : ℝ :=
  if i + j = 4 then
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log (s2StarRadius h θ) * Real.cos θ ^ i * Real.sin θ ^ j
  else
    ((i : ℝ) + j - 4)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        s2StarRadius h θ ^ ((i : ℤ) + j - 4) * Real.cos θ ^ i * Real.sin θ ^ j

/-- Defining equality for `iijIntegral`. -/
theorem iijIntegral_def (h : ℝ) (i j : ℕ) :
    iijIntegral h i j =
      if i + j = 4 then
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.log (s2StarRadius h θ) * Real.cos θ ^ i * Real.sin θ ^ j
      else
        ((i : ℝ) + j - 4)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            s2StarRadius h θ ^ ((i : ℤ) + j - 4) * Real.cos θ ^ i * Real.sin θ ^ j := by rfl

/-- Boundary constant `C_δ` from `(2.3)`. -/
def cDelta (n : ℕ) (f g : MvPolynomial (Fin 2) ℝ) (δ : ℝ) : ℝ :=
  2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k,
      coeffTwo g p.1 p.2 *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 * (-Real.sin θ)) -
    2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k,
      coeffTwo f p.1 p.2 *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 * Real.cos θ) +
    (∑ k ∈ Finset.Icc 1 (n + 1), ∑ p ∈ Finset.antidiagonal k,
      if p.1 + p.2 = 4 then
        greenCoeff f g p.1 p.2 *
          ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log δ * Real.cos θ ^ p.1 * Real.sin θ ^ p.2
      else
        greenCoeff f g p.1 p.2 *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (δ ^ ((p.1 : ℤ) + p.2 - 4) / ((p.1 : ℝ) + p.2 - 4)) *
              Real.cos θ ^ p.1 * Real.sin θ ^ p.2)

/-- Defining equality for `cDelta`. -/
theorem cDelta_def (n : ℕ) (f g : MvPolynomial (Fin 2) ℝ) (δ : ℝ) :
    cDelta n f g δ =
      2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k,
          coeffTwo g p.1 p.2 *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 *
                (-Real.sin θ)) -
        2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k,
          coeffTwo f p.1 p.2 *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 * Real.cos θ) +
        (∑ k ∈ Finset.Icc 1 (n + 1), ∑ p ∈ Finset.antidiagonal k,
          if p.1 + p.2 = 4 then
            greenCoeff f g p.1 p.2 *
              ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log δ * Real.cos θ ^ p.1 * Real.sin θ ^ p.2
          else
            greenCoeff f g p.1 p.2 *
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                (δ ^ ((p.1 : ℤ) + p.2 - 4) / ((p.1 : ℝ) + p.2 - 4)) *
                  Real.cos θ ^ p.1 * Real.sin θ ^ p.2) := by rfl

/-- Logarithmic integral `A_k(h) = ∫_{-π}^{π} sin^k θ ln(1 - h sin θ) dθ` (`main.tex:155`). -/
def akIntegral (k : ℕ) (h : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ k * Real.log (1 - h * Real.sin θ)

/-- Defining equality for `akIntegral`. -/
theorem akIntegral_def (k : ℕ) (h : ℝ) :
    akIntegral k h =
      ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ k * Real.log (1 - h * Real.sin θ) := by rfl

/-- Rational-trig integral `L_k(h) = ∫_0^{2π} (1 - h sin θ)^(-k) dθ` from `(2.7)` (`k ∈ ℤ`). -/
def lkIntegral (k : ℤ) (h : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, (1 - h * Real.sin θ) ^ (-k)

/-- Defining equality for `lkIntegral`. -/
theorem lkIntegral_def (k : ℤ) (h : ℝ) :
    lkIntegral k h = ∫ θ in (0 : ℝ)..2 * Real.pi, (1 - h * Real.sin θ) ^ (-k) := by rfl

/-- A subset `Γ ⊆ ℝ × ℝ` is a non-constant periodic orbit of planar vector field `X` in `Ω` if
`Γ = Set.range γ` for a non-constant periodic integral curve `γ` of `X` in `Ω`. -/
def IsNonConstPeriodicOrbit (X : ℝ × ℝ → ℝ × ℝ) (Ω Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ q γ, Dynamics.IsPlanarIntegralCurveIn X Ω q γ ∧
    (∃ T > 0, Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0) ∧ Γ = Set.range γ

/-- Defining equality for `IsNonConstPeriodicOrbit`. -/
theorem isNonConstPeriodicOrbit_def (X : ℝ × ℝ → ℝ × ℝ) (Ω Γ : Set (ℝ × ℝ)) :
    IsNonConstPeriodicOrbit X Ω Γ =
      (∃ q γ, Dynamics.IsPlanarIntegralCurveIn X Ω q γ ∧
        (∃ T > 0, Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0) ∧ Γ = Set.range γ) := by rfl

/-- Equivalence characterization for `IsNonConstPeriodicOrbit`. -/
@[simp, grind =]
theorem isNonConstPeriodicOrbit_iff {X : ℝ × ℝ → ℝ × ℝ} {Ω Γ : Set (ℝ × ℝ)} :
    IsNonConstPeriodicOrbit X Ω Γ ↔
      ∃ q γ, Dynamics.IsPlanarIntegralCurveIn X Ω q γ ∧
        (∃ T > 0, Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0) ∧ Γ = Set.range γ := by
  exact Iff.rfl

/-- A subset `Γ ⊆ ℝ × ℝ` is a limit cycle of `X` in `Ω` if it is a non-constant periodic orbit
isolated from all other non-constant periodic orbits of `X` in `Ω`. -/
def IsPlanarLimitCycle (X : ℝ × ℝ → ℝ × ℝ) (Ω Γ : Set (ℝ × ℝ)) : Prop :=
  IsNonConstPeriodicOrbit X Ω Γ ∧
    ∃ U ⊆ Ω, IsOpen U ∧ Γ ⊆ U ∧
      ∀ Γ', IsNonConstPeriodicOrbit X Ω Γ' → (Γ' ∩ U).Nonempty → Γ' = Γ

/-- Defining equality for `IsPlanarLimitCycle`. -/
theorem isPlanarLimitCycle_def (X : ℝ × ℝ → ℝ × ℝ) (Ω Γ : Set (ℝ × ℝ)) :
    IsPlanarLimitCycle X Ω Γ = (IsNonConstPeriodicOrbit X Ω Γ ∧
      ∃ U ⊆ Ω, IsOpen U ∧ Γ ⊆ U ∧
        ∀ Γ', IsNonConstPeriodicOrbit X Ω Γ' → (Γ' ∩ U).Nonempty → Γ' = Γ) := by rfl

/-- Equivalence characterization for `IsPlanarLimitCycle`. -/
@[simp, grind =]
theorem isPlanarLimitCycle_iff {X : ℝ × ℝ → ℝ × ℝ} {Ω Γ : Set (ℝ × ℝ)} :
    IsPlanarLimitCycle X Ω Γ ↔ IsNonConstPeriodicOrbit X Ω Γ ∧
      ∃ U ⊆ Ω, IsOpen U ∧ Γ ⊆ U ∧
        ∀ Γ', IsNonConstPeriodicOrbit X Ω Γ' → (Γ' ∩ U).Nonempty → Γ' = Γ := by
  exact Iff.rfl

/-- Every limit cycle is a non-constant periodic orbit. -/
theorem IsPlanarLimitCycle.isNonConstPeriodicOrbit {X : ℝ × ℝ → ℝ × ℝ} {Ω Γ : Set (ℝ × ℝ)}
    (h : IsPlanarLimitCycle X Ω Γ) : IsNonConstPeriodicOrbit X Ω Γ := h.1

end Papers.arxiv_2503_09014

end
