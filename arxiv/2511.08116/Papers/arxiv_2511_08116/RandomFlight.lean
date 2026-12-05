module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "A diffusion model
   of surface soil pollution based on planar finite-velocity stochastic motion with random
   lifetime", arXiv:2511.08116, https://arxiv.org/abs/2511.08116v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Symmetric Markov Random Flight and General Soil Pollution Density

Formalization of Sections 2 and 3 of Alexander D. Kolesnik,
*A diffusion model of surface soil pollution based on planar finite-velocity stochastic motion
with random lifetime* (`arXiv:2511.08116`):

1. **Support geometry of planar finite-velocity motion** (`closedFlightDisk`,
   `flightBoundaryCircle`, `openFlightDisk`): the closed disk `B_{ct}`, boundary circle
   `S_{ct} = ∂B_{ct}`, and open interior disk `int B_{ct}` in `EuclideanSpace ℝ (Fin 2)`.
2. **Absolutely continuous transition density** (`heavisideStep`, `symmetricFlightACDensity`):
   the interior component `p^{(ac)}(x, t)` of the transition probability density for a planar
   symmetric Markov random flight with speed `c > 0` and Poisson direction-change intensity
   `λ > 0`, together with its nonnegativity, strict interior positivity, radial symmetry, and
   exact spatial mass `∫ x, p^{(ac)}(x, t) = 1 - exp (-λ * t)`.
3. **General stationary pollution density** (`generalPollutionDensity`): the lifetime-averaged
   stationary density `p(x)` for a general particle lifetime density `q : ℝ → ℝ`, and the
   equivalence between the `(0, ∞)` Heaviside-weighted integral and the `(‖x‖ / c, ∞)` integral.

## Main declarations

* `Papers.arxiv_2511_08116.closedFlightDisk`,
  `Papers.arxiv_2511_08116.flightBoundaryCircle`,
  `Papers.arxiv_2511_08116.openFlightDisk`: geometric support regions at time `t`.
* `Papers.arxiv_2511_08116.heavisideStep`: Heaviside unit-step function `Θ`.
* `Papers.arxiv_2511_08116.symmetricFlightACDensity`,
  `Papers.arxiv_2511_08116.integral_symmetricFlightACDensity_eq_one_sub_exp`:
  absolutely continuous transition density `p^{(ac)}(x, t)` and its total spatial probability mass.
* `Papers.arxiv_2511_08116.generalPollutionDensity`,
  `Papers.arxiv_2511_08116.generalPollutionDensity_eq_integral_Ioi_zero`:
  general stationary surface pollution density and Heaviside integral representation.

## Source correspondence

* `RandomLifetime.tex`:
  - `\label{3.1.2}`: `closedFlightDisk`, `mem_closedFlightDisk_iff`,
    `mem_closedFlightDisk_iff_norm_le`.
  - `\label{3.1.4}`: `flightBoundaryCircle`, `mem_flightBoundaryCircle_iff`,
    `mem_flightBoundaryCircle_iff_norm_eq`.
  - `\label{3.1.7}`: `openFlightDisk`, `mem_openFlightDisk_iff`, `mem_openFlightDisk_iff_norm_lt`,
    `closedFlightDisk_eq_openFlightDisk_union_boundary`.
  - `\label{3.1.8}`, `\label{AbsCont}`: `heavisideStep`, `symmetricFlightACDensity`,
    `symmetricFlightACDensity_pos`, `integral_symmetricFlightACDensity_eq_one_sub_exp`.
  - `\label{PollutionDensityGeneral}`: `generalPollutionDensity`,
    `generalPollutionDensity_eq_integral_Ioi_zero`.

## Formalization Notes

None for Sections 2–3.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2511_08116

/-! ### Support geometry of the planar symmetric Markov random flight -/

/-- Squared Euclidean norm on `ℝ²` expanded as the sum of the two coordinate squares. -/
theorem norm_sq_eq_sum_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Closed disk `B_{ct} = {x ∈ ℝ² : ‖x‖² ≤ c² t²}` reachable by speed-`c` motion up to
time `t`. -/
def closedFlightDisk (c t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ ^ 2 ≤ c ^ 2 * t ^ 2}

/-- Unfolding formula for `closedFlightDisk`. -/
theorem closedFlightDisk_def (c t : ℝ) :
    closedFlightDisk c t = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ c ^ 2 * t ^ 2} := rfl

/-- Membership characterization for `closedFlightDisk` in terms of squared norm. -/
@[simp, grind =]
theorem mem_closedFlightDisk_iff {c t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedFlightDisk c t ↔ ‖x‖ ^ 2 ≤ c ^ 2 * t ^ 2 := Iff.rfl

/-- Membership characterization for `closedFlightDisk` in terms of Euclidean norm when
`0 ≤ c` and `0 ≤ t`. -/
theorem mem_closedFlightDisk_iff_norm_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedFlightDisk c t ↔ ‖x‖ ≤ c * t := by
  rw [mem_closedFlightDisk_iff, ← mul_pow]
  exact sq_le_sq₀ (norm_nonneg x) (mul_nonneg hc ht)

/-- Boundary circle `S_{ct} = ∂B_{ct} = {x ∈ ℝ² : ‖x‖² = c² t²}` supporting the singular
component of the transition distribution at time `t`. -/
def flightBoundaryCircle (c t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ ^ 2 = c ^ 2 * t ^ 2}

/-- Unfolding formula for `flightBoundaryCircle`. -/
theorem flightBoundaryCircle_def (c t : ℝ) :
    flightBoundaryCircle c t = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 = c ^ 2 * t ^ 2} := rfl

/-- Membership characterization for `flightBoundaryCircle` in terms of squared norm. -/
@[simp, grind =]
theorem mem_flightBoundaryCircle_iff {c t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ flightBoundaryCircle c t ↔ ‖x‖ ^ 2 = c ^ 2 * t ^ 2 := Iff.rfl

/-- Membership characterization for `flightBoundaryCircle` in terms of Euclidean norm when
`0 ≤ c` and `0 ≤ t`. -/
theorem mem_flightBoundaryCircle_iff_norm_eq {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ flightBoundaryCircle c t ↔ ‖x‖ = c * t := by
  rw [mem_flightBoundaryCircle_iff, ← mul_pow]
  constructor
  · intro h
    have hle : ‖x‖ ≤ c * t := (sq_le_sq₀ (norm_nonneg x) (mul_nonneg hc ht)).mp h.le
    have hge : c * t ≤ ‖x‖ := (sq_le_sq₀ (mul_nonneg hc ht) (norm_nonneg x)).mp h.ge
    linarith
  · intro h; rw [h]

/-- Open interior disk `int B_{ct} = {x ∈ ℝ² : ‖x‖² < c² t²}` supporting the absolutely
continuous component of the transition distribution at time `t`. -/
def openFlightDisk (c t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ ^ 2 < c ^ 2 * t ^ 2}

/-- Unfolding formula for `openFlightDisk`. -/
theorem openFlightDisk_def (c t : ℝ) :
    openFlightDisk c t = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 < c ^ 2 * t ^ 2} := rfl

/-- Membership characterization for `openFlightDisk` in terms of squared norm. -/
@[simp, grind =]
theorem mem_openFlightDisk_iff {c t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openFlightDisk c t ↔ ‖x‖ ^ 2 < c ^ 2 * t ^ 2 := Iff.rfl

/-- Membership characterization for `openFlightDisk` in terms of Euclidean norm when
`0 ≤ c` and `0 ≤ t`. -/
theorem mem_openFlightDisk_iff_norm_lt {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openFlightDisk c t ↔ ‖x‖ < c * t := by
  rw [mem_openFlightDisk_iff, ← mul_pow]
  exact sq_lt_sq₀ (norm_nonneg x) (mul_nonneg hc ht)

/-- Decomposition of the closed disk `B_{ct}` into its open interior `int B_{ct}` and its
boundary circle `S_{ct}`. -/
theorem closedFlightDisk_eq_openFlightDisk_union_boundary (c t : ℝ) :
    closedFlightDisk c t = openFlightDisk c t ∪ flightBoundaryCircle c t := by
  ext x
  simp only [mem_closedFlightDisk_iff, mem_union, mem_openFlightDisk_iff,
    mem_flightBoundaryCircle_iff]
  exact le_iff_lt_or_eq

/-- The open interior disk and boundary circle are disjoint. -/
theorem disjoint_openFlightDisk_flightBoundaryCircle (c t : ℝ) :
    Disjoint (openFlightDisk c t) (flightBoundaryCircle c t) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_openFlightDisk_iff] at hx1
  rw [mem_flightBoundaryCircle_iff] at hx2
  linarith

/-! ### Heaviside unit-step function and transition density `p^{(ac)}(x, t)` -/

/-- Heaviside unit-step function `Θ(u)` equal to `1` on `(0, ∞)` and `0` on `(-∞, 0]`,
matching the interior cutoff `Θ(c t - ‖x‖)` in the planar random flight density. -/
def heavisideStep (u : ℝ) : ℝ :=
  if 0 < u then 1 else 0

/-- Unfolding formula for `heavisideStep`. -/
theorem heavisideStep_def (u : ℝ) : heavisideStep u = if 0 < u then 1 else 0 := rfl

/-- `heavisideStep u = 1` for `0 < u`. -/
@[simp, grind =]
theorem heavisideStep_of_pos {u : ℝ} (hu : 0 < u) : heavisideStep u = 1 := by
  simp [heavisideStep_def, hu]

/-- `heavisideStep u = 0` for `u ≤ 0`. -/
@[simp, grind =]
theorem heavisideStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : heavisideStep u = 0 := by
  simp [heavisideStep_def, not_lt.mpr hu]

/-- `heavisideStep` is everywhere nonnegative. -/
theorem heavisideStep_nonneg (u : ℝ) : 0 ≤ heavisideStep u := by
  rw [heavisideStep_def]
  split_ifs <;> norm_num

/-- `heavisideStep` is bounded above by `1`. -/
theorem heavisideStep_le_one (u : ℝ) : heavisideStep u ≤ 1 := by
  rw [heavisideStep_def]
  split_ifs <;> norm_num

/-- Measurability of `heavisideStep`. -/
@[fun_prop]
theorem measurable_heavisideStep : Measurable heavisideStep :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- Absolutely continuous component `p^{(ac)}(x, t)` of the transition probability density of
the planar symmetric Markov random flight with speed `c` and direction-change rate `λ`. -/
def symmetricFlightACDensity (lam c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam / (2 * Real.pi * c)) *
    (Real.exp (-lam * t + (lam / c) * Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) /
      Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) *
    heavisideStep (c * t - ‖x‖)

/-- Unfolding formula for `symmetricFlightACDensity`. -/
theorem symmetricFlightACDensity_def (lam c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    symmetricFlightACDensity lam c t x =
      (lam / (2 * Real.pi * c)) *
        (Real.exp (-lam * t + (lam / c) * Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * t ^ 2 - ‖x‖ ^ 2)) *
        heavisideStep (c * t - ‖x‖) := rfl

/-- `symmetricFlightACDensity` is nonnegative whenever `0 ≤ λ` and `0 ≤ c`. -/
theorem symmetricFlightACDensity_nonneg {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ symmetricFlightACDensity lam c t x := by
  rw [symmetricFlightACDensity_def]
  exact mul_nonneg (mul_nonneg (by positivity)
    (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))) (heavisideStep_nonneg _)

/-- `symmetricFlightACDensity` is strictly positive on the open interior disk `int B_{ct}`
whenever `0 < λ`, `0 < c`, and `0 < t`. -/
theorem symmetricFlightACDensity_pos {lam c t : ℝ} (hlam : 0 < lam) (hc : 0 < c) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openFlightDisk c t) :
    0 < symmetricFlightACDensity lam c t x := by
  have hnorm : ‖x‖ < c * t := (mem_openFlightDisk_iff_norm_lt hc.le ht.le).mp hx
  have hsq : 0 < c ^ 2 * t ^ 2 - ‖x‖ ^ 2 := sub_pos.mpr (mem_openFlightDisk_iff.mp hx)
  rw [symmetricFlightACDensity_def, heavisideStep_of_pos (sub_pos.mpr hnorm), mul_one]
  exact mul_pos (by positivity) (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hsq))

/-- `symmetricFlightACDensity` vanishes outside the open interior disk `int B_{ct}` when
`0 ≤ c` and `0 ≤ t`. -/
theorem symmetricFlightACDensity_eq_zero_of_not_mem_openFlightDisk {c t : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ openFlightDisk c t) (lam : ℝ) :
    symmetricFlightACDensity lam c t x = 0 := by
  have hle : c * t ≤ ‖x‖ := not_lt.mp ((mem_openFlightDisk_iff_norm_lt hc ht).not.mp hx)
  rw [symmetricFlightACDensity_def, heavisideStep_of_nonpos (sub_nonpos.mpr hle), mul_zero]

/-- Radial invariance of `symmetricFlightACDensity`: points at the same Euclidean distance from
the origin share the same transition density value. -/
theorem symmetricFlightACDensity_radial (lam c t : ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : ‖x‖ = ‖y‖) :
    symmetricFlightACDensity lam c t x = symmetricFlightACDensity lam c t y := by
  simp only [symmetricFlightACDensity_def, hxy]

private def radialFlightKernel (lam c t r : ℝ) : ℝ :=
  (lam / (2 * Real.pi * c)) *
    (Real.exp (-lam * t + (lam / c) * Real.sqrt (c ^ 2 * t ^ 2 - r ^ 2)) /
      Real.sqrt (c ^ 2 * t ^ 2 - r ^ 2)) *
    heavisideStep (c * t - r)

private lemma integral_radial_kernel_Ioi {lam c t : ℝ} (hlam : 0 < lam) (hc : 0 < c) (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), r * radialFlightKernel lam c t r) =
      (1 - Real.exp (-lam * t)) / (2 * Real.pi) := by
  have hct : 0 < c * t := mul_pos hc ht
  let R : ℝ := c * t
  let g : ℝ → ℝ := fun r ↦
    -(Real.exp (-lam * t + (lam / c) * Real.sqrt (R ^ 2 - r ^ 2)) / (2 * Real.pi))
  let g' : ℝ → ℝ := fun r ↦
    r * ((lam / (2 * Real.pi * c)) *
      (Real.exp (-lam * t + (lam / c) * Real.sqrt (R ^ 2 - r ^ 2)) /
        Real.sqrt (R ^ 2 - r ^ 2)))
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt g (g' r) r := by
    intro r hr
    have hr2 : 0 < R ^ 2 - r ^ 2 := by
      have : r ^ 2 < R ^ 2 := (sq_lt_sq₀ hr.1.le hct.le).mpr hr.2
      linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ R ^ 2 - s ^ 2) (-(2 * r)) r := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * r ^ (2 - 1) * 1) r :=
        (hasDerivAt_id' r).pow 2
      simpa using (hsq.const_sub (R ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (R ^ 2 - s ^ 2))
        (-(2 * r) / (2 * Real.sqrt (R ^ 2 - r ^ 2))) r :=
      h1.sqrt hr2.ne'
    have h3 : HasDerivAt
        (fun s : ℝ ↦ -lam * t + (lam / c) * Real.sqrt (R ^ 2 - s ^ 2))
        ((lam / c) * (-(2 * r) / (2 * Real.sqrt (R ^ 2 - r ^ 2)))) r :=
      (h2.const_mul (lam / c)).const_add (-lam * t)
    refine ((h3.exp.div_const (2 * Real.pi)).neg).congr_deriv ?_
    dsimp only [g']
    have hsq_ne : Real.sqrt (R ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
    field_simp [hc.ne', Real.pi_ne_zero, hsq_ne]
  have hcont_g : ContinuousOn g (Icc 0 R) := by
    refine ContinuousOn.neg (ContinuousOn.div_const ?_ _)
    refine ContinuousOn.rexp (continuousOn_const.add (continuousOn_const.mul ?_))
    exact ContinuousOn.sqrt (continuousOn_const.sub (continuous_pow 2).continuousOn)
  have hint_g' : IntervalIntegrable g' volume 0 R := by
    have hbound : ∀ r ∈ Ioo (0 : ℝ) R, ‖g' r‖ ≤
        (lam / (2 * Real.pi * c)) * R ^ (1 / 2 : ℝ) * (R - r) ^ (-(1 / 2 : ℝ)) := by
      intro r hr
      have hr2 : 0 < R ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hexp : Real.exp (-lam * t + (lam / c) * Real.sqrt (R ^ 2 - r ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hsqrt_le : Real.sqrt (R ^ 2 - r ^ 2) ≤ R := by
          rw [Real.sqrt_le_left hct.le]; nlinarith [hr.1]
        have hmul_le : (lam / c) * Real.sqrt (R ^ 2 - r ^ 2) ≤ lam * t := by
          calc (lam / c) * Real.sqrt (R ^ 2 - r ^ 2)
              ≤ (lam / c) * R := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
            _ = lam * t := by dsimp [R]; field_simp [hc.ne']
        linarith
      have hfactor : R ^ 2 - r ^ 2 = (R - r) * (R + r) := by ring
      have hsub_pos : 0 < R - r := sub_pos.mpr hr.2
      have hadd_ge : R ≤ R + r := by linarith [hr.1]
      have hpow_le : (R ^ 2 - r ^ 2) ^ (-(1 / 2 : ℝ)) ≤
          R ^ (-(1 / 2 : ℝ)) * (R - r) ^ (-(1 / 2 : ℝ)) := by
        rw [hfactor, Real.mul_rpow hsub_pos.le (by linarith [hr.1]), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hct hadd_ge (by norm_num)) (by positivity)
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hr.1 (mul_pos (by positivity)
        (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hr2)))),
        Real.sqrt_eq_rpow, div_eq_mul_inv (Real.exp _), ← Real.rpow_neg hr2.le]
      have h1 : r * ((lam / (2 * Real.pi * c)) *
          (Real.exp (-lam * t + (lam / c) * (R ^ 2 - r ^ 2) ^ (1 / 2 : ℝ)) *
            (R ^ 2 - r ^ 2) ^ (-(1 / 2 : ℝ)))) ≤
          R * ((lam / (2 * Real.pi * c)) *
            (1 * (R ^ (-(1 / 2 : ℝ)) * (R - r) ^ (-(1 / 2 : ℝ))))) := by
        have hexp' : Real.exp (-lam * t + (lam / c) * (R ^ 2 - r ^ 2) ^ (1 / 2 : ℝ)) ≤ 1 := by
          rwa [← Real.sqrt_eq_rpow]
        gcongr
        exact hr.2.le
      have hR_half : R * R ^ (-(1 / 2 : ℝ)) = R ^ (1 / 2 : ℝ) := by
        calc R * R ^ (-(1 / 2 : ℝ))
            = R ^ (1 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = R ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hct _ _).symm
          _ = R ^ (1 / 2 : ℝ) := by norm_num
      calc r * ((lam / (2 * Real.pi * c)) *
              (Real.exp (-lam * t + (lam / c) * (R ^ 2 - r ^ 2) ^ (1 / 2 : ℝ)) *
                (R ^ 2 - r ^ 2) ^ (-(1 / 2 : ℝ))))
          ≤ R * ((lam / (2 * Real.pi * c)) *
              (1 * (R ^ (-(1 / 2 : ℝ)) * (R - r) ^ (-(1 / 2 : ℝ))))) := h1
        _ = (lam / (2 * Real.pi * c)) * (R * R ^ (-(1 / 2 : ℝ))) * (R - r) ^ (-(1 / 2 : ℝ)) := by
            ring
        _ = (lam / (2 * Real.pi * c)) * R ^ (1 / 2 : ℝ) * (R - r) ^ (-(1 / 2 : ℝ)) := by
            rw [hR_half]
    have hmaj : IntervalIntegrable
        (fun r : ℝ ↦ (lam / (2 * Real.pi * c)) * R ^ (1 / 2 : ℝ) * (R - r) ^ (-(1 / 2 : ℝ)))
        volume 0 R := by
      simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := R) (b := 0)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left R).const_mul
        ((lam / (2 * Real.pi * c)) * R ^ (1 / 2 : ℝ))
    refine hmaj.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [uIoc_of_le hct.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hneR : ∀ᵐ r : ℝ, r ≠ R := compl_mem_ae_iff.mpr (measure_singleton R)
    filter_upwards [hneR] with r hne hr
    exact hbound r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  have hftc : (∫ r in (0 : ℝ)..R, g' r) = (1 - Real.exp (-lam * t)) / (2 * Real.pi) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hct.le hcont_g hderiv hint_g']
    dsimp only [g]
    have hR0 : R ^ 2 - 0 ^ 2 = R ^ 2 := by ring
    have hRR : R ^ 2 - R ^ 2 = 0 := by ring
    rw [hR0, hRR, Real.sqrt_sq hct.le, Real.sqrt_zero, mul_zero, add_zero]
    have hlamt : -lam * t + (lam / c) * R = 0 := by dsimp [R]; field_simp [hc.ne']; ring
    rw [hlamt, Real.exp_zero]
    ring
  have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hct.le).symm
  have hzero_tail : (∫ r in Ioi R, r * radialFlightKernel lam c t r) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    dsimp only [radialFlightKernel, R] at hr ⊢
    rw [heavisideStep_of_nonpos (sub_nonpos.mpr (le_of_lt hr)), mul_zero, mul_zero]
  have hint_Ioc : IntegrableOn (fun r : ℝ ↦ r * radialFlightKernel lam c t r) (Ioc 0 R) := by
    have h1 : IntegrableOn g' (Ioc 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hct.le).mp hint_g'
    refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
    dsimp only [g', radialFlightKernel, R]
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [sub_self, Real.sqrt_zero, div_zero, mul_zero, mul_zero,
        heavisideStep_of_nonpos (sub_nonpos.mpr le_rfl), mul_zero, mul_zero]
    · rw [heavisideStep_of_pos (sub_pos.mpr hlt), mul_one, mul_pow c t 2, ← mul_assoc]
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r * radialFlightKernel lam c t r) (Ioi R) :=
    (integrableOn_zero).congr_fun (fun r hr ↦ by
      dsimp only [radialFlightKernel, R] at hr ⊢
      rw [heavisideStep_of_nonpos (sub_nonpos.mpr (le_of_lt hr)), mul_zero, mul_zero])
      measurableSet_Ioi
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi,
    hzero_tail, add_zero, ← intervalIntegral.integral_of_le hct.le, ← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hct.le]
  have hneR : ∀ᵐ r : ℝ, r ≠ R := compl_mem_ae_iff.mpr (measure_singleton R)
  filter_upwards [hneR] with r hne hr
  dsimp only [g', radialFlightKernel, R]
  rw [heavisideStep_of_pos (sub_pos.mpr (lt_of_le_of_ne hr.2 hne)), mul_one, mul_pow c t 2,
    ← mul_assoc]

/-- Total spatial probability mass of the absolutely continuous transition density
`p^{(ac)}(x, t)` over `ℝ²` equals `1 - exp (-λ * t)`, the probability that at least one Poisson
direction-change event occurs in `(0, t)`. -/
theorem integral_symmetricFlightACDensity_eq_one_sub_exp {lam c t : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (ht : 0 < t) :
    (∫ x : EuclideanSpace ℝ (Fin 2), symmetricFlightACDensity lam c t x) =
      1 - Real.exp (-lam * t) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hnorm_e : ∀ p : ℝ × ℝ, ‖e.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := fun p ↦ by
    rw [norm_sq_eq_sum_coords]
    simp [e, MeasurableEquiv.finTwoArrow_symm_apply]
  rw [← he_mp.symm.integral_comp' (fun x ↦ symmetricFlightACDensity lam c t x)]
  rw [← integral_comp_polarCoord_symm]
  have hpolar_eq : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • symmetricFlightACDensity lam c t (e.symm (polarCoord.symm p)) =
        p.1 * radialFlightKernel lam c t p.1 := by
    intro p hp
    have hr_pos : 0 < p.1 := hp.1
    have hnsq : ‖e.symm (polarCoord.symm p)‖ ^ 2 = p.1 ^ 2 := by
      rw [hnorm_e]
      simp only [polarCoord_symm_apply]
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hnorm_eq : ‖e.symm (polarCoord.symm p)‖ = p.1 := by
      have h1 : ‖e.symm (polarCoord.symm p)‖ ≤ p.1 :=
        (sq_le_sq₀ (norm_nonneg _) hr_pos.le).mp hnsq.le
      have h2 : p.1 ≤ ‖e.symm (polarCoord.symm p)‖ :=
        (sq_le_sq₀ hr_pos.le (norm_nonneg _)).mp hnsq.ge
      linarith
    rw [smul_eq_mul, symmetricFlightACDensity_def, hnorm_eq]
    rfl
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hprod : (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 * radialFlightKernel lam c t p.1) =
      (∫ r in Ioi (0 : ℝ), r * radialFlightKernel lam c t r) *
        ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    simpa [Measure.volume_eq_prod] using
      MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume)
        (fun r : ℝ ↦ r * radialFlightKernel lam c t r)
        (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  rw [htarget, hprod, integral_Ioc_eq_integral_Ioo.symm]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul, mul_one]
  rw [Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]), sub_neg_eq_add, ← two_mul,
    integral_radial_kernel_Ioi hlam hc ht]
  field_simp [Real.pi_ne_zero]

/-! ### General stationary pollution density -/

/-- General stationary surface soil pollution density `p(x)` at `x ∈ ℝ²` induced by a planar
symmetric Markov random flight with speed `c`, direction-change rate `λ`, and particle lifetime
density `q : ℝ → ℝ`. -/
def generalPollutionDensity (lam c : ℝ) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam / (2 * Real.pi * c)) *
    ∫ tau in Ioi (‖x‖ / c),
      Real.exp (-lam * tau) *
        (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
          Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) *
        q tau

/-- Unfolding formula for `generalPollutionDensity`. -/
theorem generalPollutionDensity_def (lam c : ℝ) (q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    generalPollutionDensity lam c q x =
      (lam / (2 * Real.pi * c)) *
        ∫ tau in Ioi (‖x‖ / c),
          Real.exp (-lam * tau) *
            (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
              Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) *
            q tau := rfl

/-- Radial symmetry of the general stationary pollution density `p(x)`. -/
theorem generalPollutionDensity_radial (lam c : ℝ) (q : ℝ → ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : ‖x‖ = ‖y‖) :
    generalPollutionDensity lam c q x = generalPollutionDensity lam c q y := by
  simp only [generalPollutionDensity_def, hxy]

/-- Equivalence between the `(0, ∞)` Heaviside-weighted lifetime integral and the `(‖x‖ / c, ∞)`
integral for `generalPollutionDensity` whenever `0 < c` and `x ≠ 0`. -/
theorem generalPollutionDensity_eq_integral_Ioi_zero {lam c : ℝ} (hc : 0 < c) (q : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    generalPollutionDensity lam c q x =
      (lam / (2 * Real.pi * c)) *
        ∫ tau in Ioi (0 : ℝ),
          (Real.exp (-lam * tau + (lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) *
            heavisideStep (c * tau - ‖x‖) * q tau := by
  have ha_pos : 0 < ‖x‖ / c := div_pos (norm_pos_iff.mpr hx) hc
  let f : ℝ → ℝ := fun tau ↦
    (Real.exp (-lam * tau + (lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
      Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) *
      heavisideStep (c * tau - ‖x‖) * q tau
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (‖x‖ / c) ∪ Ioi (‖x‖ / c) :=
    (Ioc_union_Ioi_eq_Ioi ha_pos.le).symm
  have hzero_left : ∀ tau ∈ Ioc (0 : ℝ) (‖x‖ / c), f tau = 0 := by
    intro tau htau
    dsimp only [f]
    have hle : c * tau - ‖x‖ ≤ 0 := by
      have : c * tau ≤ ‖x‖ := (le_div_iff₀' hc).mp htau.2
      linarith
    rw [heavisideStep_of_nonpos hle, mul_zero, zero_mul]
  have hleft_int : IntegrableOn f (Ioc 0 (‖x‖ / c)) :=
    integrableOn_zero.congr_fun (fun tau htau ↦ (hzero_left tau htau).symm) measurableSet_Ioc
  have hleft_val : (∫ tau in Ioc 0 (‖x‖ / c), f tau) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hzero_left
  have hright_congr : (∫ tau in Ioi (‖x‖ / c), f tau) =
      ∫ tau in Ioi (‖x‖ / c),
        Real.exp (-lam * tau) *
          (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) * q tau := by
    refine setIntegral_congr_fun measurableSet_Ioi fun tau (htau : ‖x‖ / c < tau) ↦ ?_
    dsimp only [f]
    have hgt : 0 < c * tau - ‖x‖ := by
      have : ‖x‖ < c * tau := (div_lt_iff₀' hc).mp htau
      linarith
    rw [heavisideStep_of_pos hgt, mul_one, Real.exp_add, mul_div_assoc]
  by_cases hint : IntegrableOn f (Ioi (‖x‖ / c))
  · rw [generalPollutionDensity_def, hsplit,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hleft_int hint,
      hleft_val, zero_add, hright_congr]
  · have hnot : ¬ IntegrableOn f (Ioi (0 : ℝ)) := fun h ↦
      hint (h.mono_set (Ioi_subset_Ioi ha_pos.le))
    have hnot_rhs : ¬ IntegrableOn
        (fun tau ↦ Real.exp (-lam * tau) *
          (Real.exp ((lam / c) * Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) /
            Real.sqrt (c ^ 2 * tau ^ 2 - ‖x‖ ^ 2)) * q tau)
        (Ioi (‖x‖ / c)) := by
      refine fun h ↦ hint (h.congr_fun (fun tau (htau : ‖x‖ / c < tau) ↦ ?_) measurableSet_Ioi)
      dsimp only [f]
      have hgt : 0 < c * tau - ‖x‖ := by
        have : ‖x‖ < c * tau := (div_lt_iff₀' hc).mp htau
        linarith
      rw [heavisideStep_of_pos hgt, mul_one, Real.exp_add, mul_div_assoc]
    rw [generalPollutionDensity_def, integral_undef hnot_rhs, integral_undef hnot]

end Papers.arxiv_2511_08116
