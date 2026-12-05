module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23391.PartitionFamilies
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import Papers.arxiv_2512_23391.SmallValues
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Generating Series and Overpartition Identities for `F`, `F0`–`F3`, `H`, and `H0`–`H3`

Formal generating series in `R⟦X⟧`, infinite $q$-product representations, Theorem 5 (`F_0`, `F_1`
in terms of `\overline{p}`), and Theorem 6 (`H_0`–`H_3` in terms of `\overline{p}_o`), for
`arXiv:2512.23391` by George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- `fSeries`, `f0Series`–`f3Series`, `hSeries`, `h0Series`–`h3Series`,
  `fSeries_eq_overpartitionSeries`, `hSeries_eq_oddOverpartitionSeries`: generating series
  in `R⟦X⟧`.
- Section 1 & 2 products (`\eqref{Euler}`, `\eqref{gen F}`, `\eqref{F-id}`, `\eqref{gen H}`,
  `\eqref{H-id}`): `euler_tprod_mul_eq_one`, `fSeries_mul_tprod_eq_one`, `fSeries_eq_tprod_inv`,
  `fSeries_eq_overpartition_tprod_inv`, `hSeries_eq_tprod`, `hSeries_mul_tprod_one_sub_odd`,
  `hSeries_eq_tprod_inv`.
- Theorem 5: `f0Series_sub_f1Series_eq_expand_overpartitionSeries`,
  `two_mul_F0_eq`, `two_mul_F1_eq`, `F0_eq_overpartitionCount_add_half`,
  `F1_eq_overpartitionCount_sub_half`.
- Theorem 6 and errata: `h0Series_sub_h1Series_eq_ramanujanPhi`,
  `h2Series_sub_h3Series_eq_rescale_neg_one_ramanujanPhi`,
  `H0_eq_oddOverpartitionCount_add_half`–`H3_eq_oddOverpartitionCount_sub_half`, and disproofs
  `literal_thm_H_wt_a_false`–`literal_thm_H_wt_d_sign_typo_false`.

## Source correspondence (`GEA-MEL_2-color_even1colr.tex`)

- §1 (`\eqref{gen F}`, `\eqref{Euler}`, `\eqref{F-id}`): `fSeries`, `euler_tprod_mul_eq_one`,
  `fSeries_mul_tprod_eq_one`, `fSeries_eq_overpartition_tprod_inv`.
- §2: `f0Series_sub_f1Series_eq_expand_overpartitionSeries`,
  `two_mul_F0_eq`, `two_mul_F1_eq`, `F0_eq_overpartitionCount_add_half`–`sub_half`.
- §2 (`\eqref{gen H}`, `\eqref{H-id}`): `hSeries_eq_tprod`,
  `hSeries_eq_tprod_inv`, `h0Series_sub_h1Series_eq_ramanujanPhi`–
  `H3_eq_oddOverpartitionCount_sub_half`, `literal_thm_H_wt_a_false`–
  `literal_thm_H_wt_d_sign_typo_false`.

## Formalization Notes

In `Theorem \label{thm H-wt}` (`GEA-MEL_2-color_even1colr.tex:290-308`):
1. The constant term of `\varphi(\pm q)` is `1`, so at `n = 0` (`\overline{p}_o(0) = 1`),
   `H_0(0) = 1`, `H_1(0) = 0`, `H_2(0) = 1`, `H_3(0) = 0`, refuting parts `(a)`–`(d)` at `n = 0`.
2. In part `(d)`, `-(1)^n` omits the negative sign inside `(-1)^n`, failing at `n = 1`
   (`H_3(1) = 2`).
-/

public section

namespace Papers.arxiv_2512_23391

open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Generating Series in `R⟦X⟧` -/

section GeneratingSeries

section
variable (R : Type*) [Semiring R]

/-- Ordinary generating series `∑_{n ≥ 0} F(n) X^n ∈ R⟦X⟧`. -/
noncomputable def fSeries : R⟦X⟧ := PowerSeries.mk fun n ↦ (F n : R)
theorem fSeries_def : fSeries R = PowerSeries.mk fun n ↦ (F n : R) := by dsimp [fSeries]
@[simp, grind =] theorem coeff_fSeries (n : ℕ) :
    (fSeries R).coeff n = (F n : R) := by rw [fSeries_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_fSeries :
    (fSeries R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, F_zero]

/-- Ordinary generating series `∑_{n ≥ 0} F_0(n) X^n ∈ R⟦X⟧`. -/
noncomputable def f0Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (F0 n : R)
theorem f0Series_def : f0Series R = PowerSeries.mk fun n ↦ (F0 n : R) := by dsimp [f0Series]
@[simp, grind =] theorem coeff_f0Series (n : ℕ) :
    (f0Series R).coeff n = (F0 n : R) := by rw [f0Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_f0Series :
    (f0Series R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, F0_zero]

/-- Ordinary generating series `∑_{n ≥ 0} F_1(n) X^n ∈ R⟦X⟧`. -/
noncomputable def f1Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (F1 n : R)
theorem f1Series_def : f1Series R = PowerSeries.mk fun n ↦ (F1 n : R) := by dsimp [f1Series]
@[simp, grind =] theorem coeff_f1Series (n : ℕ) :
    (f1Series R).coeff n = (F1 n : R) := by rw [f1Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_f1Series :
    (f1Series R).constantCoeff = 0 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, F1_zero]

/-- Ordinary generating series `∑_{n ≥ 0} F_2(n) X^n ∈ R⟦X⟧`. -/
noncomputable def f2Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (F2 n : R)
theorem f2Series_def : f2Series R = PowerSeries.mk fun n ↦ (F2 n : R) := by dsimp [f2Series]
@[simp, grind =] theorem coeff_f2Series (n : ℕ) :
    (f2Series R).coeff n = (F2 n : R) := by rw [f2Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_f2Series :
    (f2Series R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, F2_zero]

/-- Ordinary generating series `∑_{n ≥ 0} F_3(n) X^n ∈ R⟦X⟧`. -/
noncomputable def f3Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (F3 n : R)
theorem f3Series_def : f3Series R = PowerSeries.mk fun n ↦ (F3 n : R) := by dsimp [f3Series]
@[simp, grind =] theorem coeff_f3Series (n : ℕ) :
    (f3Series R).coeff n = (F3 n : R) := by rw [f3Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_f3Series :
    (f3Series R).constantCoeff = 0 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, F3_zero]

/-- Ordinary generating series `∑_{n ≥ 0} H(n) X^n ∈ R⟦X⟧`. -/
noncomputable def hSeries : R⟦X⟧ := PowerSeries.mk fun n ↦ (H n : R)
theorem hSeries_def : hSeries R = PowerSeries.mk fun n ↦ (H n : R) := by dsimp [hSeries]
@[simp, grind =] theorem coeff_hSeries (n : ℕ) :
    (hSeries R).coeff n = (H n : R) := by rw [hSeries_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_hSeries :
    (hSeries R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, H_zero]

/-- Ordinary generating series `∑_{n ≥ 0} H_0(n) X^n ∈ R⟦X⟧`. -/
noncomputable def h0Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (H0 n : R)
theorem h0Series_def : h0Series R = PowerSeries.mk fun n ↦ (H0 n : R) := by dsimp [h0Series]
@[simp, grind =] theorem coeff_h0Series (n : ℕ) :
    (h0Series R).coeff n = (H0 n : R) := by rw [h0Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_h0Series :
    (h0Series R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, H0_zero]

/-- Ordinary generating series `∑_{n ≥ 0} H_1(n) X^n ∈ R⟦X⟧`. -/
noncomputable def h1Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (H1 n : R)
theorem h1Series_def : h1Series R = PowerSeries.mk fun n ↦ (H1 n : R) := by dsimp [h1Series]
@[simp, grind =] theorem coeff_h1Series (n : ℕ) :
    (h1Series R).coeff n = (H1 n : R) := by rw [h1Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_h1Series :
    (h1Series R).constantCoeff = 0 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, H1_zero]

/-- Ordinary generating series `∑_{n ≥ 0} H_2(n) X^n ∈ R⟦X⟧`. -/
noncomputable def h2Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (H2 n : R)
theorem h2Series_def : h2Series R = PowerSeries.mk fun n ↦ (H2 n : R) := by dsimp [h2Series]
@[simp, grind =] theorem coeff_h2Series (n : ℕ) :
    (h2Series R).coeff n = (H2 n : R) := by rw [h2Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_h2Series :
    (h2Series R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, H2_zero]

/-- Ordinary generating series `∑_{n ≥ 0} H_3(n) X^n ∈ R⟦X⟧`. -/
noncomputable def h3Series : R⟦X⟧ := PowerSeries.mk fun n ↦ (H3 n : R)
theorem h3Series_def : h3Series R = PowerSeries.mk fun n ↦ (H3 n : R) := by dsimp [h3Series]
@[simp, grind =] theorem coeff_h3Series (n : ℕ) :
    (h3Series R).coeff n = (H3 n : R) := by rw [h3Series_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_h3Series :
    (h3Series R).constantCoeff = 0 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff, H3_zero]

end

section
variable {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
@[simp] theorem map_fSeries : PowerSeries.map φ (fSeries R) = fSeries S := by ext; simp
@[simp] theorem map_f0Series : PowerSeries.map φ (f0Series R) = f0Series S := by ext; simp
@[simp] theorem map_f1Series : PowerSeries.map φ (f1Series R) = f1Series S := by ext; simp
@[simp] theorem map_f2Series : PowerSeries.map φ (f2Series R) = f2Series S := by ext; simp
@[simp] theorem map_f3Series : PowerSeries.map φ (f3Series R) = f3Series S := by ext; simp
@[simp] theorem map_hSeries : PowerSeries.map φ (hSeries R) = hSeries S := by ext; simp
@[simp] theorem map_h0Series : PowerSeries.map φ (h0Series R) = h0Series S := by ext; simp
@[simp] theorem map_h1Series : PowerSeries.map φ (h1Series R) = h1Series S := by ext; simp
@[simp] theorem map_h2Series : PowerSeries.map φ (h2Series R) = h2Series S := by ext; simp
@[simp] theorem map_h3Series : PowerSeries.map φ (h3Series R) = h3Series S := by ext; simp
end

/-- Generating-series form of `F(n) = \overline{p}(n)` (`\eqref{F-id}`). -/
theorem fSeries_eq_overpartitionSeries (R : Type*) [Semiring R] :
    fSeries R = Nat.Partition.overpartitionSeries R := by ext n; simp [F_eq_overpartitionCount]
/-- Generating-series form of `H(n) = \overline{p}_o(n)` (`\eqref{H-id}`). -/
theorem hSeries_eq_oddOverpartitionSeries (R : Type*) [Semiring R] :
    hSeries R = Nat.Partition.oddOverpartitionSeries R := by
  ext n; simp [H_eq_oddOverpartitionCount]
/-- Generating-series sum `f0Series R + f1Series R = fSeries R`. -/
theorem f0Series_add_f1Series (R : Type*) [Semiring R] :
    f0Series R + f1Series R = fSeries R := by ext n; simp [← Nat.cast_add, F0_add_F1]
/-- Generating-series sum `f2Series R + f3Series R = fSeries R`. -/
theorem f2Series_add_f3Series (R : Type*) [Semiring R] :
    f2Series R + f3Series R = fSeries R := by ext n; simp [← Nat.cast_add, F2_add_F3]
/-- Generating-series sum `h0Series R + h1Series R = hSeries R`. -/
theorem h0Series_add_h1Series (R : Type*) [Semiring R] :
    h0Series R + h1Series R = hSeries R := by ext n; simp [← Nat.cast_add, H0_add_H1]
/-- Generating-series sum `h2Series R + h3Series R = hSeries R`. -/
theorem h2Series_add_h3Series (R : Type*) [Semiring R] :
    h2Series R + h3Series R = hSeries R := by ext n; simp [← Nat.cast_add, H2_add_H3]

/-- Generating-series form of `\eqref{gen G0pG1}` (`F₀ + F₁` vs. `\overline{p}`). -/
theorem f0Series_add_f1Series_eq_overpartitionSeries (R : Type*) [Semiring R] :
    f0Series R + f1Series R = Nat.Partition.overpartitionSeries R := by
  rw [f0Series_add_f1Series, fSeries_eq_overpartitionSeries]
/-- Generating-series form of `\eqref{H0+H1 0}` (`H₀ + H₁` vs. `\overline{p}_o`). -/
theorem h0Series_add_h1Series_eq_oddOverpartitionSeries (R : Type*) [Semiring R] :
    h0Series R + h1Series R = Nat.Partition.oddOverpartitionSeries R := by
  rw [h0Series_add_h1Series, hSeries_eq_oddOverpartitionSeries]
/-- Generating-series form of `\eqref{H2pH3}` (`H₂ + H₃` vs. `\overline{p}_o`). -/
theorem h2Series_add_h3Series_eq_oddOverpartitionSeries (R : Type*) [Semiring R] :
    h2Series R + h3Series R = Nat.Partition.oddOverpartitionSeries R := by
  rw [h2Series_add_h3Series, hSeries_eq_oddOverpartitionSeries]

end GeneratingSeries

/-! ### Infinite Product Representations in Sections 1 and 2 -/

section InfiniteProducts

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : a = Ring.inverse b := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  rw [← mul_one a, ← Ring.mul_inverse_cancel b hb, ← mul_assoc, h, one_mul]

private theorem eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : a = b⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one fun hc ↦ ?_).mpr h
  have h0 := congrArg PowerSeries.constantCoeff h; simp [hc] at h0

private theorem expand_two_distinctsSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1))) := by
  rw [Nat.Partition.distinctsSeries_eq_tprod, PowerSeries.expand_tprod
    (Nat.Partition.hasProd_distinctsSeries R).multipliable 2 (NeZero.ne 2)]
  congr 1; funext n; rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]

section CommRingProducts
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Euler's identity `\eqref{Euler}` in cleared-denominator form:
`(-X; X)_\infty (X; X^2)_\infty = 1`. -/
theorem euler_tprod_mul_eq_one :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) = 1 :=
  PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd

/-- Euler's identity `\eqref{Euler}` in `Ring.inverse` form. -/
theorem euler_tprod_eq_ringInverse :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) =
      Ring.inverse (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) :=
  eq_ringInverse_of_mul_eq_one (euler_tprod_mul_eq_one R)

/-- Cleared-denominator form of `\eqref{gen F}`:
`fSeries R * ((X; X^2)_\infty^2 (X^2; X^2)_\infty) = 1`. -/
theorem fSeries_mul_tprod_eq_one :
    fSeries R * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) = 1 := by
  rw [fSeries_eq_overpartitionSeries,
    Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries,
    ← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2),
    ← Nat.Partition.oddsSeries_eq_distinctsSeries]
  calc (Nat.Partition.oddsSeries R * Nat.Partition.partitionSeries R) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries R))
      = (Nat.Partition.oddsSeries R * ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (Nat.Partition.partitionSeries R * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R))) := by ring
    _ = 1 := by
        rw [Nat.Partition.oddsSeries_mul_tprod_one_sub_odd, one_mul,
          PowerSeries.tprod_one_sub_odd_mul_expand_two,
          Nat.Partition.partitionSeries_mul_pentagonalSeries]

/-- `Ring.inverse` form of `\eqref{gen F}`. -/
theorem fSeries_eq_tprod_ringInverse :
    fSeries R = Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) :=
  eq_ringInverse_of_mul_eq_one (fSeries_mul_tprod_eq_one R)

/-- `Ring.inverse` form of `\eqref{F-id}`:
`fSeries R = (-X; X)_\infty * Ring.inverse (X; X)_\infty`. -/
theorem fSeries_eq_overpartition_tprod :
    fSeries R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) *
        Ring.inverse (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) := by
  rw [fSeries_eq_overpartitionSeries, Nat.Partition.overpartitionSeries_eq_tprod]

/-- Infinite product identity `\eqref{gen H}`:
`hSeries R = (-X; X^2)_\infty^2 (-X^2; X^2)_\infty`. -/
theorem hSeries_eq_tprod :
    hSeries R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1))) := by
  rw [hSeries_eq_oddOverpartitionSeries,
    Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries,
    ← expand_two_distinctsSeries_eq_tprod, ← Nat.Partition.oddDistinctsSeries_eq_tprod]
  nth_rw 1 [Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand]; ring

/-- Cleared-denominator form of `\eqref{H-id}`:
`hSeries R * (X; X^2)_\infty = (-X; X^2)_\infty`. -/
theorem hSeries_mul_tprod_one_sub_odd :
    hSeries R * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
  rw [hSeries_eq_oddOverpartitionSeries,
    Nat.Partition.oddOverpartitionSeries_mul_tprod_one_sub_odd,
    Nat.Partition.oddDistinctsSeries_eq_tprod]

/-- `Ring.inverse` form of `\eqref{H-id}`:
`hSeries R = (-X; X^2)_\infty * Ring.inverse (X; X^2)_\infty`. -/
theorem hSeries_eq_tprod_ringInverse :
    hSeries R = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        Ring.inverse (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) := by
  rw [hSeries_eq_oddOverpartitionSeries, Nat.Partition.oddOverpartitionSeries_eq_tprod]

end CommRingProducts

section FieldProducts
variable (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]

/-- Euler's identity `\eqref{Euler}` over a field: `(-X; X)_\infty = (X; X^2)_\infty⁻¹`. -/
theorem euler_tprod_eq_inv :
    (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (n + 1))) = (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1)))⁻¹ :=
  eq_inv_of_mul_eq_one (euler_tprod_mul_eq_one K)

/-- Quotient infinite product `\eqref{gen F}` over a field `K`. -/
theorem fSeries_eq_tprod_inv :
    fSeries K = ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1))))⁻¹ :=
  eq_inv_of_mul_eq_one (fSeries_mul_tprod_eq_one K)

/-- Quotient infinite product `\eqref{F-id}` over a field `K`. -/
theorem fSeries_eq_overpartition_tprod_inv :
    fSeries K =
      (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (n + 1))) * (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (n + 1)))⁻¹ := by
  rw [fSeries_eq_overpartitionSeries, Nat.Partition.overpartitionSeries_eq_tprod_inv]

/-- Quotient infinite product `\eqref{H-id}` over a field `K`. -/
theorem hSeries_eq_tprod_inv :
    hSeries K = (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1)))⁻¹ := by
  rw [hSeries_eq_oddOverpartitionSeries, Nat.Partition.oddOverpartitionSeries_eq_tprod_inv]

end FieldProducts

end InfiniteProducts

/-! ### Theorem 5: Overpartition Formulas for `F₀(n)` and `F₁(n)` -/

section TheoremFive

private theorem card_filter_even_sub_odd_eq_sum_ite {α : Type*} (R : Type*) [Ring R]
    (s : Finset α) (f : α → ℕ) :
    ((s.filter fun x ↦ Even (f x)).card : R) - ((s.filter fun x ↦ Odd (f x)).card : R) =
      ∑ x ∈ s, if Even (f x) then (1 : R) else -1 := by
  have hodd : s.filter (fun x ↦ Odd (f x)) = s.filter (fun x ↦ ¬ Even (f x)) :=
    Finset.filter_congr fun x _ ↦ Nat.not_even_iff_odd.symm
  rw [hodd, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : Even (f x) <;> simp [hx]

private theorem ite_even_one_neg_one_eq_neg_one_pow (R : Type*) [Ring R] (m : ℕ) :
    (if Even m then (1 : R) else -1) = (-1 : R) ^ m := by
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm]
  · simp [Nat.not_even_iff_odd.mpr hm, hm.neg_one_pow]

/-- Combinatorial generating-series factorization
`f0Series R - f1Series R = partitionSeries R * rescale (-1) (oddsSeries R)`. -/
theorem f0Series_sub_f1Series_eq_partition_mul_rescale_odds (R : Type*) [CommRing R] :
    f0Series R - f1Series R =
      Nat.Partition.partitionSeries R * rescale (-1) (Nat.Partition.oddsSeries R) := by
  ext n
  rw [map_sub, coeff_f0Series, coeff_f1Series, F0_def, F0Set_def, F1_def, F1Set_def,
    card_filter_even_sub_odd_eq_sum_ite, ← Finset.sum_coe_sort (FSet n)]
  rw [← Fintype.sum_equiv (fSetEquiv n).symm (fun y ↦ (-1 : R) ^ (n - y.1.1))
    (fun x ↦ if Even (oddRedCount x.1) then (1 : R) else -1) fun ⟨k, p, q⟩ ↦ by
      rw [← ite_even_one_neg_one_eq_neg_one_pow]; simp only [even_oddRedCount_fSetEquiv_symm_iff]]
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Fintype.card (Nat.Partition k) : R) *
    (((Nat.Partition.odds (n - k)).card : R) * (-1 : R) ^ (n - k))) (n + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      (Fintype.card (Nat.Partition a) : R) * (((Nat.Partition.odds b).card : R) * (-1 : R) ^ b)),
    PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.Partition.coeff_partitionSeries, PowerSeries.coeff_rescale,
    Nat.Partition.coeff_oddsSeries]; ring

/-- Combinatorial generating-series factorization
`f0Series R - f1Series R = partitionSeries R * rescale (-1) (distinctsSeries R)`. -/
theorem f0Series_sub_f1Series_eq_partition_mul_rescale_distincts (R : Type*) [CommRing R] :
    f0Series R - f1Series R =
      Nat.Partition.partitionSeries R * rescale (-1) (Nat.Partition.distinctsSeries R) := by
  rw [f0Series_sub_f1Series_eq_partition_mul_rescale_odds,
    Nat.Partition.oddsSeries_eq_distinctsSeries]

/-- Generating-series identity `\eqref{G0-G1}`:
`f0Series R - f1Series R = expand 2 (NeZero.ne 2) (overpartitionSeries R)`. -/
theorem f0Series_sub_f1Series_eq_expand_overpartitionSeries (R : Type*) [CommRing R] :
    f0Series R - f1Series R = expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries R) := by
  have hodd : rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) = pentagonalSeries R := by
    simpa [PowerSeries.rescale_expand, PowerSeries.rescale_rescale] using congrArg
      (rescale (-1 : R)) (Nat.Partition.oddDistinctsSeries_mul_expand_two_pentagonalSeries R)
  refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  rw [f0Series_sub_f1Series_eq_partition_mul_rescale_distincts]
  nth_rw 1 [Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand]
  rw [map_mul, PowerSeries.rescale_expand, neg_one_sq, PowerSeries.rescale_one, RingHom.id_apply]
  rw [show (Nat.Partition.partitionSeries R * (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
        expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      (Nat.Partition.partitionSeries R * (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R))) *
        expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) by ring,
    hodd, Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul, ← map_mul,
    Nat.Partition.overpartitionSeries_mul_pentagonalSeries]

section TheoremFiveProducts
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Cleared-denominator product identity `\eqref{G0-G1}`:
`(f0Series R - f1Series R) * ((-X; X^2)_\infty (X; X^2)_\infty (X^2; X^2)_\infty) = 1`. -/
theorem f0Series_sub_f1Series_mul_tprod_eq_one :
    (f0Series R - f1Series R) * ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1))))) = 1 := by
  rw [f0Series_sub_f1Series_eq_expand_overpartitionSeries,
    Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries, map_mul,
    ← Nat.Partition.oddDistinctsSeries_eq_tprod,
    ← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)]
  rw [show (expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R)) *
        (Nat.Partition.oddDistinctsSeries R * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      ((Nat.Partition.oddDistinctsSeries R *
          expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)) *
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        (expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) by ring,
    ← Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand,
    ← Nat.Partition.oddsSeries_eq_distinctsSeries, Nat.Partition.oddsSeries_mul_tprod_one_sub_odd,
    ← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one, mul_one]

/-- `Ring.inverse` product identity `\eqref{G0-G1}`. -/
theorem f0Series_sub_f1Series_eq_tprod_ringInverse :
    f0Series R - f1Series R = Ring.inverse
      ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1))))) :=
  eq_ringInverse_of_mul_eq_one (f0Series_sub_f1Series_mul_tprod_eq_one R)

end TheoremFiveProducts

section TheoremFiveFieldProducts
variable (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]

/-- Quotient product identity `\eqref{G0-G1}` over a field `K`:
`f0Series K - f1Series K = ((-X; X^2)_\infty (X; X^2)_\infty (X^2; X^2)_\infty)⁻¹`. -/
theorem f0Series_sub_f1Series_eq_tprod_inv :
    f0Series K - f1Series K = ((∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))))⁻¹ :=
  eq_inv_of_mul_eq_one (f0Series_sub_f1Series_mul_tprod_eq_one K)

/-- Quotient product identity `\eqref{G0-G1}` in even-argument form over a field `K`:
`f0Series K - f1Series K = (-X^2; X^2)_\infty (X^2; X^2)_\infty⁻¹`. -/
theorem f0Series_sub_f1Series_eq_expand_overpartition_tprod_inv :
    f0Series K - f1Series K = (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1))))⁻¹ := by
  have hexp : expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries K) *
      (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) = 1 := by
    rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := K) (NeZero.ne 2), ← map_mul,
      Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]
  rw [f0Series_sub_f1Series_eq_expand_overpartitionSeries,
    Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries, map_mul,
    expand_two_distinctsSeries_eq_tprod, eq_inv_of_mul_eq_one hexp]

end TheoremFiveFieldProducts

/-- Integer difference `(F_0(n) : ℤ) - (F_1(n) : ℤ) = \overline{p}(n / 2)` for even `n`, and `0`
for odd `n`. -/
theorem F0_sub_F1_int (n : ℕ) :
    (F0 n : ℤ) - (F1 n : ℤ) =
      if Even n then (Nat.Partition.overpartitionCount (n / 2) : ℤ) else 0 := by
  have hc := congrArg (PowerSeries.coeff n)
    (f0Series_sub_f1Series_eq_expand_overpartitionSeries ℤ)
  rw [map_sub, coeff_f0Series, coeff_f1Series, PowerSeries.coeff_expand 2 (NeZero.ne 2)] at hc
  rw [hc]; by_cases hn : Even n
  · simp [hn, even_iff_two_dvd.mp hn]
  · simp [hn, mt even_iff_two_dvd.mpr hn]

private theorem F0_add_F1_int (n : ℕ) :
    (F0 n : ℤ) + (F1 n : ℤ) = (Nat.Partition.overpartitionCount n : ℤ) := by
  exact_mod_cast (F0_add_F1 n).trans (F_eq_overpartitionCount n)

/-- `2 * F_0(n) = \overline{p}(n) + \overline{p}(n/2)` in `ℕ` (where `\overline{p}(n/2) = 0` for
odd `n`). -/
theorem two_mul_F0_eq (n : ℕ) :
    2 * F0 n = Nat.Partition.overpartitionCount n +
      if Even n then Nat.Partition.overpartitionCount (n / 2) else 0 := by
  have hadd := F0_add_F1_int n; have hsub := F0_sub_F1_int n; split_ifs at hsub ⊢ <;> omega

/-- For even `n`, `\overline{p}(n / 2) ≤ \overline{p}(n)`. -/
theorem overpartitionCount_half_le_of_even {n : ℕ} (hn : Even n) :
    Nat.Partition.overpartitionCount (n / 2) ≤ Nat.Partition.overpartitionCount n := by
  have hadd := F0_add_F1_int n; have hsub := F0_sub_F1_int n
  simp only [hn, ↓reduceIte] at hsub; omega

/-- `2 * F_1(n) = \overline{p}(n) - \overline{p}(n/2)` in `ℕ` (where `\overline{p}(n/2) = 0` for
odd `n`). -/
theorem two_mul_F1_eq (n : ℕ) :
    2 * F1 n = Nat.Partition.overpartitionCount n -
      if Even n then Nat.Partition.overpartitionCount (n / 2) else 0 := by
  have hadd := F0_add_F1_int n; have hsub := F0_sub_F1_int n; split_ifs at hsub ⊢ <;> omega

private theorem F0_add_F1_rat (n : ℕ) :
    (F0 n : ℚ) + (F1 n : ℚ) = (Nat.Partition.overpartitionCount n : ℚ) := by
  exact_mod_cast F0_add_F1_int n
private theorem F0_sub_F1_rat (n : ℕ) :
    (F0 n : ℚ) - (F1 n : ℚ) =
      if Even n then (Nat.Partition.overpartitionCount (n / 2) : ℚ) else 0 := by
  exact_mod_cast F0_sub_F1_int n

/-- Theorem 5 (`\eqref{F0-id}`): `F_0(n) = (\overline{p}(n) + \overline{p}(n/2)) / 2` in `ℚ`,
with `\overline{p}(n/2) = 0` when `n` is odd. -/
theorem F0_eq_overpartitionCount_add_half (n : ℕ) :
    (F0 n : ℚ) = ((Nat.Partition.overpartitionCount n : ℚ) +
      if Even n then (Nat.Partition.overpartitionCount (n / 2) : ℚ) else 0) / 2 := by
  have hadd := F0_add_F1_rat n; have hsub := F0_sub_F1_rat n; split_ifs at hsub ⊢ <;> linarith

/-- Theorem 5 (`\eqref{F1-id}`): `F_1(n) = (\overline{p}(n) - \overline{p}(n/2)) / 2` in `ℚ`,
with `\overline{p}(n/2) = 0` when `n` is odd. -/
theorem F1_eq_overpartitionCount_sub_half (n : ℕ) :
    (F1 n : ℚ) = ((Nat.Partition.overpartitionCount n : ℚ) -
      if Even n then (Nat.Partition.overpartitionCount (n / 2) : ℚ) else 0) / 2 := by
  have hadd := F0_add_F1_rat n; have hsub := F0_sub_F1_rat n; split_ifs at hsub ⊢ <;> linarith

end TheoremFive

/-! ### Theorem 6: Ramanujan Theta Identities and Sharp Formulas for `H₀`–`H₃` -/

section TheoremSix

private noncomputable def signedDistinctsSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ e ∈ Nat.Partition.distincts m, (-1 : R) ^ e.parts.card

private theorem signedDistinctsSeries_eq_pentagonalSeries (R : Type*) [CommRing R] :
    signedDistinctsSeries R = pentagonalSeries R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun _ c ↦ if c = 1 then -1 else 0
  have hgf : Nat.Partition.genFun w = pentagonalSeries R := by
    rw [Nat.Partition.genFun_eq_tprod, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]
    congr 1; funext i; rw [tsum_eq_single 0 fun j hj ↦ by simp [w, hj]]; simp [w, sub_eq_add_neg]
  rw [← hgf]; ext m; rw [signedDistinctsSeries, PowerSeries.coeff_mk, Nat.Partition.coeff_genFun]
  have hterm : ∀ p : Nat.Partition m, p.parts.toFinsupp.prod w =
      if p ∈ Nat.Partition.distincts m then (-1 : R) ^ p.parts.card else 0 := fun p ↦ by
    rw [Finsupp.prod, Multiset.toFinsupp_support]; simp only [Multiset.toFinsupp_apply]
    by_cases hp : p ∈ Nat.Partition.distincts m
    · have hnd : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hp
      have hc : ∀ a ∈ p.parts.toFinset, w a (p.parts.count a) = (-1 : R) := fun a ha ↦ by
        have := Multiset.nodup_iff_count_le_one.mp hnd a
        have := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp ha)
        simp [w, show p.parts.count a = 1 by omega]
      simp only [hp, ↓reduceIte]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, Multiset.toFinset_card_of_nodup hnd]
    · have hnot : ¬ p.parts.Nodup := by simpa [Nat.Partition.distincts] using hp
      rw [Multiset.nodup_iff_count_le_one] at hnot; push Not at hnot; obtain ⟨a, ha⟩ := hnot
      have hne : p.parts.count a ≠ 1 := by omega
      have hm : a ∈ p.parts.toFinset :=
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      simp only [hp, ↓reduceIte]; exact Finset.prod_eq_zero hm (by simp [w, hne])
  simp_rw [hterm]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem sum_range_coeff_expand_two_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) (n : ℕ) :
    (expand 2 (NeZero.ne 2) f * g).coeff n =
      ∑ m ∈ Finset.range (n / 2 + 1), f.coeff m * g.coeff (n - 2 * m) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (expand 2 (NeZero.ne 2) f).coeff a * g.coeff b)]
  have hite : (∑ k ∈ Finset.range (n + 1), (expand 2 (NeZero.ne 2) f).coeff k * g.coeff (n - k)) =
      ∑ k ∈ Finset.range (n + 1), if Even k then f.coeff (k / 2) * g.coeff (n - k) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [PowerSeries.coeff_expand 2 (NeZero.ne 2)]
    by_cases hk : Even k
    · simp [hk, even_iff_two_dvd.mp hk]
    · simp [hk, mt even_iff_two_dvd.mpr hk]
  rw [hite, ← Finset.sum_filter]; symm
  refine Finset.sum_nbij (fun m ↦ 2 * m) (fun m hm ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega), even_two_mul m⟩)
    (fun _ _ _ _ h ↦ by dsimp at h; omega) (fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hk.2
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩)
    (fun m _ ↦ by rw [show 2 * m / 2 = m by omega])

private theorem odd_card_iff_odd_sum_of_odd {s : Multiset ℕ} (hs : ∀ a ∈ s, Odd a) :
    Odd s.card ↔ Odd s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hih := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.card_cons, Multiset.sum_cons]; simp only [Nat.odd_iff] at ha hih ⊢; omega

private theorem neg_one_pow_card_eq_of_mem_oddDistincts (R : Type*) [Ring R] {j : ℕ}
    {o : Nat.Partition j} (ho : o ∈ Nat.Partition.oddDistincts j) :
    (-1 : R) ^ o.parts.card = (-1 : R) ^ j := by
  have hodd : ∀ a ∈ o.parts, Odd a := fun a ha ↦ by
    have h1 := (Finset.mem_inter.mp ho).1
    rw [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter] at h1
    exact Nat.not_even_iff_odd.mp (h1.2 a ha)
  have hpar : Even o.parts.card ↔ Even j := by
    simpa only [o.parts_sum, Nat.not_odd_iff_even] using (odd_card_iff_odd_sum_of_odd hodd).not
  rcases Nat.even_or_odd o.parts.card with hc | hc
  · rw [hc.neg_one_pow, (hpar.mp hc).neg_one_pow]
  · have hj : Odd j :=
      Nat.not_even_iff_odd.mp fun he ↦ (Nat.not_even_iff_odd.mpr hc) (hpar.mpr he)
    rw [hc.neg_one_pow, hj.neg_one_pow]

private theorem hSet_sum_eq_coeff_expand_mul_sq {R : Type*} [CommRing R] (n : ℕ)
    (f : TwoColorPartition n → R) (s : R)
    (hf : ∀ (m : Fin (n / 2 + 1)) (j : Fin (n - 2 * m.1 + 1))
        (e : {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1})
        (oB : {oB : Nat.Partition j.1 // oB ∈ Nat.Partition.oddDistincts j.1})
        (oR : {oR : Nat.Partition (n - 2 * m.1 - j.1) //
          oR ∈ Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)}),
      f ((hSetEvenOddEquiv n).symm ⟨m, j, e, oB, oR⟩).1 =
        s ^ j.1 * s ^ (n - 2 * m.1 - j.1) * (-1 : R) ^ e.1.parts.card) :
    (∑ π ∈ HSet n, f π) =
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale s (Nat.Partition.oddDistinctsSeries R) ^ 2).coeff n := by
  rw [← Finset.sum_coe_sort (HSet n), ← Fintype.sum_equiv (hSetEvenOddEquiv n).symm
    (fun y ↦ s ^ y.2.1.1 * s ^ (n - 2 * y.1.1 - y.2.1.1) * (-1 : R) ^ y.2.2.1.1.parts.card)
    (fun x ↦ f x.1) fun ⟨m, j, e, oB, oR⟩ ↦ (hf m j e oB oR).symm, Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [sum_range_coeff_expand_two_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconst (j : Fin (n - 2 * m.1 + 1))
      (e : {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1}) :
      (∑ _ : {oB : Nat.Partition j.1 // oB ∈ Nat.Partition.oddDistincts j.1},
          ∑ _ : {oR : Nat.Partition (n - 2 * m.1 - j.1) //
              oR ∈ Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)},
            s ^ j.1 * s ^ (n - 2 * m.1 - j.1) * (-1 : R) ^ e.1.parts.card) =
        (s ^ j.1 * ((Nat.Partition.oddDistincts j.1).card : R)) *
          (s ^ (n - 2 * m.1 - j.1) *
            ((Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)).card : R)) *
            (-1 : R) ^ e.1.parts.card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  simp_rw [hconst, ← Finset.mul_sum, ← Finset.sum_mul]
  have hA : (∑ e : {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1},
      (-1 : R) ^ e.1.parts.card) = (pentagonalSeries R).coeff m.1 := by
    rw [← signedDistinctsSeries_eq_pentagonalSeries, signedDistinctsSeries, PowerSeries.coeff_mk]
    exact Finset.sum_coe_sort (Nat.Partition.distincts m.1) (fun e ↦ (-1 : R) ^ e.parts.card)
  have hB : (∑ j : Fin (n - 2 * m.1 + 1),
      (s ^ j.1 * ((Nat.Partition.oddDistincts j.1).card : R)) *
        (s ^ (n - 2 * m.1 - j.1) *
          ((Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)).card : R))) =
      (rescale s (Nat.Partition.oddDistinctsSeries R) ^ 2).coeff (n - 2 * m.1) := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (rescale s (Nat.Partition.oddDistinctsSeries R)).coeff a *
        (rescale s (Nat.Partition.oddDistinctsSeries R)).coeff b),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      Nat.Partition.coeff_oddDistinctsSeries, Nat.Partition.coeff_oddDistinctsSeries]
  rw [hA, hB, mul_comm]

/-- Generating-series identity `\eqref{H0-H1 0}`:
`h0Series R - h1Series R = PowerSeries.ramanujanPhi R`. -/
theorem h0Series_sub_h1Series_eq_ramanujanPhi (R : Type*) [CommRing R] :
    h0Series R - h1Series R = PowerSeries.ramanujanPhi R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hseries : h0Series R - h1Series R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * Nat.Partition.oddDistinctsSeries R ^ 2 := by
    ext n; rw [map_sub, coeff_h0Series, coeff_h1Series, H0_def, H0Set_def, H1_def, H1Set_def,
      card_filter_even_sub_odd_eq_sum_ite]
    rw [hSet_sum_eq_coeff_expand_mul_sq n _ (1 : R) fun m j e oB oR ↦ by
      rw [evenPartCount_hSetEvenOddEquiv_symm, ite_even_one_neg_one_eq_neg_one_pow,
        one_pow, one_pow, one_mul, one_mul], PowerSeries.rescale_one, RingHom.id_apply]
  rw [hseries, Nat.Partition.oddDistinctsSeries_eq_tprod, PowerSeries.ramanujanPhi_eq_tprod,
    mul_comm]

/-- Infinite product identity `\eqref{H0-H1 0}`:
`(X^2; X^2)_\infty (-X; X^2)_\infty^2 = PowerSeries.ramanujanPhi R`. -/
theorem tprod_one_sub_even_mul_tprod_one_add_odd_sq_eq_ramanujanPhi (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 =
      PowerSeries.ramanujanPhi R := by
  rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2),
    PowerSeries.ramanujanPhi_eq_tprod, mul_comm]

/-- Infinite product form of `\eqref{H0-H1 0}`:
`h0Series R - h1Series R = (X^2; X^2)_\infty (-X; X^2)_\infty^2`. -/
theorem h0Series_sub_h1Series_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    h0Series R - h1Series R =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 := by
  rw [h0Series_sub_h1Series_eq_ramanujanPhi,
    tprod_one_sub_even_mul_tprod_one_add_odd_sq_eq_ramanujanPhi]

/-- Generating-series identity `\eqref{H2-H3}`:
`h2Series R - h3Series R = rescale (-1) (PowerSeries.ramanujanPhi R)`. -/
theorem h2Series_sub_h3Series_eq_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    h2Series R - h3Series R = rescale (-1) (PowerSeries.ramanujanPhi R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hseries : h2Series R - h3Series R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2 := by
    ext n; rw [map_sub, coeff_h2Series, coeff_h3Series, H2_def, H2Set_def, H3_def, H3Set_def,
      card_filter_even_sub_odd_eq_sum_ite]
    refine hSet_sum_eq_coeff_expand_mul_sq n _ (-1 : R) fun m j e oB oR ↦ ?_
    rw [card_hSetEvenOddEquiv_symm, ite_even_one_neg_one_eq_neg_one_pow, pow_add, pow_add,
      neg_one_pow_card_eq_of_mem_oddDistincts R oB.2,
      neg_one_pow_card_eq_of_mem_oddDistincts R oR.2]; ring
  rw [hseries, ← (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq,
    PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, mul_comm]

/-- Infinite product identity `\eqref{H2-H3}`:
`(X^2; X^2)_\infty (X; X^2)_\infty^2 = rescale (-1) (PowerSeries.ramanujanPhi R)`. -/
theorem tprod_one_sub_even_mul_tprod_one_sub_odd_sq_eq_rescale_neg_one_ramanujanPhi
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 =
      rescale (-1) (PowerSeries.ramanujanPhi R) := by
  rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2),
    PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, mul_comm]

/-- Infinite product form of `\eqref{H2-H3}`:
`h2Series R - h3Series R = (X^2; X^2)_\infty (X; X^2)_\infty^2`. -/
theorem h2Series_sub_h3Series_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    h2Series R - h3Series R =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 := by
  rw [h2Series_sub_h3Series_eq_rescale_neg_one_ramanujanPhi,
    tprod_one_sub_even_mul_tprod_one_sub_odd_sq_eq_rescale_neg_one_ramanujanPhi]

/-- Integer difference `(H_0(n) : ℤ) - (H_1(n) : ℤ)` extracted from `\eqref{H0-H1 0}`. -/
theorem H0_sub_H1_int [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    (H0 n : ℤ) - (H1 n : ℤ) = if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have hc := congrArg (PowerSeries.coeff n) (h0Series_sub_h1Series_eq_ramanujanPhi ℤ)
  rwa [map_sub, coeff_h0Series, coeff_h1Series,
    PowerSeries.coeff_ramanujanPhi_eq_ite_isSquare ℤ n] at hc

/-- Integer difference `(H_2(n) : ℤ) - (H_3(n) : ℤ)` extracted from `\eqref{H2-H3}`. -/
theorem H2_sub_H3_int [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    (H2 n : ℤ) - (H3 n : ℤ) =
      if n = 0 then 1 else if IsSquare n then 2 * (-1 : ℤ) ^ n else 0 := by
  have hc := congrArg (PowerSeries.coeff n)
    (h2Series_sub_h3Series_eq_rescale_neg_one_ramanujanPhi ℤ)
  rw [map_sub, coeff_h2Series, coeff_h3Series, PowerSeries.coeff_rescale,
    PowerSeries.coeff_ramanujanPhi_eq_ite_isSquare ℤ n] at hc
  rw [hc]; split_ifs with hn0 hsq <;> simp [hn0, mul_comm]

private theorem H0_add_H1_int (n : ℕ) : (H0 n : ℤ) + (H1 n : ℤ) =
    (Nat.Partition.oddOverpartitionCount n : ℤ) := by
  exact_mod_cast (H0_add_H1 n).trans (H_eq_oddOverpartitionCount n)
private theorem H2_add_H3_int (n : ℕ) : (H2 n : ℤ) + (H3 n : ℤ) =
    (Nat.Partition.oddOverpartitionCount n : ℤ) := by
  exact_mod_cast (H2_add_H3 n).trans (H_eq_oddOverpartitionCount n)

/-- `2 * H_0(n)` in `ℕ` for all `n : ℕ`. -/
theorem two_mul_H0_eq [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    2 * H0 n = Nat.Partition.oddOverpartitionCount n +
      if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have hadd := H0_add_H1_int n; have hsub := H0_sub_H1_int n; split_ifs at hsub ⊢ <;> omega
/-- `2 * H_1(n)` in `ℕ` for all `n : ℕ`. -/
theorem two_mul_H1_eq [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    2 * H1 n = Nat.Partition.oddOverpartitionCount n -
      if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have hadd := H0_add_H1_int n; have hsub := H0_sub_H1_int n; split_ifs at hsub ⊢ <;> omega
/-- `2 * H_2(n)` in `ℤ` for all `n : ℕ`. -/
theorem two_mul_H2_eq_int [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    2 * (H2 n : ℤ) = (Nat.Partition.oddOverpartitionCount n : ℤ) +
      if n = 0 then 1 else if IsSquare n then 2 * (-1 : ℤ) ^ n else 0 := by
  have hadd := H2_add_H3_int n; have hsub := H2_sub_H3_int n; omega
/-- `2 * H_3(n)` in `ℤ` for all `n : ℕ`. -/
theorem two_mul_H3_eq_int [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    2 * (H3 n : ℤ) = (Nat.Partition.oddOverpartitionCount n : ℤ) -
      if n = 0 then 1 else if IsSquare n then 2 * (-1 : ℤ) ^ n else 0 := by
  have hadd := H2_add_H3_int n; have hsub := H2_sub_H3_int n; omega

private theorem H0_add_H1_rat (n : ℕ) : (H0 n : ℚ) + (H1 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) := by exact_mod_cast H0_add_H1_int n
private theorem H2_add_H3_rat (n : ℕ) : (H2 n : ℚ) + (H3 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) := by exact_mod_cast H2_add_H3_int n
private theorem H0_sub_H1_rat [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) : (H0 n : ℚ) -
    (H1 n : ℚ) = if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  exact_mod_cast H0_sub_H1_int n
private theorem H2_sub_H3_rat [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) : (H2 n : ℚ) -
    (H3 n : ℚ) = if n = 0 then 1 else if IsSquare n then 2 * (-1 : ℚ) ^ n else 0 := by
  exact_mod_cast H2_sub_H3_int n

/-- Repaired Theorem 6 (a): sharp formula for `(H_0 n : ℚ)` valid for all `n : ℕ`. -/
theorem H0_eq_oddOverpartitionCount_add_half [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    (H0 n : ℚ) = (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 +
      if n = 0 then 1 / 2 else if IsSquare n then 1 else 0 := by
  have hadd := H0_add_H1_rat n; have hsub := H0_sub_H1_rat n; split_ifs at hsub ⊢ <;> linarith
/-- Repaired Theorem 6 (b): sharp formula for `(H_1 n : ℚ)` valid for all `n : ℕ`. -/
theorem H1_eq_oddOverpartitionCount_sub_half [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    (H1 n : ℚ) = (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 -
      if n = 0 then 1 / 2 else if IsSquare n then 1 else 0 := by
  have hadd := H0_add_H1_rat n; have hsub := H0_sub_H1_rat n; split_ifs at hsub ⊢ <;> linarith
/-- Repaired Theorem 6 (c): sharp formula for `(H_2 n : ℚ)` valid for all `n : ℕ`. -/
theorem H2_eq_oddOverpartitionCount_add_half [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    (H2 n : ℚ) = (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 +
      if n = 0 then 1 / 2 else if IsSquare n then (-1 : ℚ) ^ n else 0 := by
  have hadd := H2_add_H3_rat n; have hsub := H2_sub_H3_rat n; split_ifs at hsub ⊢ <;> linarith
/-- Repaired Theorem 6 (d): sharp formula for `(H_3 n : ℚ)` valid for all `n : ℕ`. -/
theorem H3_eq_oddOverpartitionCount_sub_half [DecidablePred (IsSquare : ℕ → Prop)] (n : ℕ) :
    (H3 n : ℚ) = (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 -
      if n = 0 then 1 / 2 else if IsSquare n then (-1 : ℚ) ^ n else 0 := by
  have hadd := H2_add_H3_rat n; have hsub := H2_sub_H3_rat n; split_ifs at hsub ⊢ <;> linarith

/-- For `0 < n`, `H_0(n) = \overline{p}_o(n) / 2 + (if IsSquare n then 1 else 0)` in `ℚ`. -/
theorem H0_eq_of_pos [DecidablePred (IsSquare : ℕ → Prop)] {n : ℕ} (hn : 0 < n) : (H0 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 + if IsSquare n then 1 else 0 := by
  simp only [H0_eq_oddOverpartitionCount_add_half, hn.ne', ↓reduceIte]
/-- For `0 < n`, `H_1(n) = \overline{p}_o(n) / 2 - (if IsSquare n then 1 else 0)` in `ℚ`. -/
theorem H1_eq_of_pos [DecidablePred (IsSquare : ℕ → Prop)] {n : ℕ} (hn : 0 < n) : (H1 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 - if IsSquare n then 1 else 0 := by
  simp only [H1_eq_oddOverpartitionCount_sub_half, hn.ne', ↓reduceIte]
/-- For `0 < n`, `H_2(n) = \overline{p}_o(n) / 2 + (if IsSquare n then (-1)^n else 0)` in `ℚ`. -/
theorem H2_eq_of_pos [DecidablePred (IsSquare : ℕ → Prop)] {n : ℕ} (hn : 0 < n) : (H2 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 + if IsSquare n then (-1 : ℚ) ^ n else 0 := by
  simp only [H2_eq_oddOverpartitionCount_add_half, hn.ne', ↓reduceIte]
/-- For `0 < n`, `H_3(n) = \overline{p}_o(n) / 2 - (if IsSquare n then (-1)^n else 0)` in `ℚ`. -/
theorem H3_eq_of_pos [DecidablePred (IsSquare : ℕ → Prop)] {n : ℕ} (hn : 0 < n) : (H3 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 - if IsSquare n then (-1 : ℚ) ^ n else 0 := by
  simp only [H3_eq_oddOverpartitionCount_sub_half, hn.ne', ↓reduceIte]

/-- Disproof of the literal paper statement of Theorem 6 (a)
(`GEA-MEL_2-color_even1colr.tex:294`): at `n = 0`, `H_0(0) = 1 ≠ 1 / 2 + 1 = 3 / 2`. -/
theorem literal_thm_H_wt_a_false [DecidablePred (IsSquare : ℕ → Prop)] : ¬ ∀ n : ℕ, (H0 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 + if IsSquare n then 1 else 0 := by
  intro h; have h0 := h 0; simp only [H0_zero, Nat.Partition.oddOverpartitionCount_zero,
    show IsSquare (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte] at h0; norm_num at h0
/-- Disproof of the literal paper statement of Theorem 6 (b)
(`GEA-MEL_2-color_even1colr.tex:297`): at `n = 0`, `H_1(0) = 0 ≠ 1 / 2 - 1 = -1 / 2`. -/
theorem literal_thm_H_wt_b_false [DecidablePred (IsSquare : ℕ → Prop)] : ¬ ∀ n : ℕ, (H1 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 - if IsSquare n then 1 else 0 := by
  intro h; have h0 := h 0; simp only [H1_zero, Nat.Partition.oddOverpartitionCount_zero,
    show IsSquare (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte] at h0; norm_num at h0
/-- Disproof of the literal paper statement of Theorem 6 (c)
(`GEA-MEL_2-color_even1colr.tex:300`): at `n = 0`, `H_2(0) = 1 ≠ 1 / 2 + (-1)^0 = 3 / 2`. -/
theorem literal_thm_H_wt_c_false [DecidablePred (IsSquare : ℕ → Prop)] : ¬ ∀ n : ℕ, (H2 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 +
      if IsSquare n then (-1 : ℚ) ^ n else 0 := by
  intro h; have h0 := h 0; simp only [H2_zero, Nat.Partition.oddOverpartitionCount_zero,
    show IsSquare (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte] at h0; norm_num at h0
/-- Disproof of the literal paper statement of Theorem 6 (d)
(`GEA-MEL_2-color_even1colr.tex:303`): at `n = 0`, `H_3(0) = 0 ≠ 1 / 2 - (1)^0 = -1 / 2`. -/
theorem literal_thm_H_wt_d_false [DecidablePred (IsSquare : ℕ → Prop)] : ¬ ∀ n : ℕ, (H3 n : ℚ) =
    (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 -
      if IsSquare n then (1 : ℚ) ^ n else 0 := by
  intro h; have h0 := h 0; simp only [H3_zero, Nat.Partition.oddOverpartitionCount_zero,
    show IsSquare (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte] at h0; norm_num at h0
/-- Disproof of the literal sign typo `-(1)^n` in Theorem 6 (d)
(`GEA-MEL_2-color_even1colr.tex:303`) even when restricted to `0 < n`: at `n = 1`, `H_3(1) = 2 ≠
\overline{p}_o(1) / 2 - (1)^1 = 0`. -/
theorem literal_thm_H_wt_d_sign_typo_false [DecidablePred (IsSquare : ℕ → Prop)] :
    ¬ ∀ n : ℕ, 0 < n → (H3 n : ℚ) =
      (Nat.Partition.oddOverpartitionCount n : ℚ) / 2 -
        if IsSquare n then (1 : ℚ) ^ n else 0 := by
  intro h; have h1 := h 1 Nat.one_pos; simp only [H3_one, Nat.Partition.oddOverpartitionCount_one,
    show IsSquare (1 : ℕ) from ⟨1, rfl⟩, ↓reduceIte] at h1; norm_num at h1

end TheoremSix

end Papers.arxiv_2512_23391
