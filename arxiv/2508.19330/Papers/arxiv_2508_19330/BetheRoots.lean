module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.Defs
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bethe Ansatz Equations, Boundary Strings, and Fourier Root Densities

This module formalizes the Bethe Ansatz algebraic reductions, boundary-root/string thresholds,
tower state-counting fractions, Fourier-space root-density integral equations, zero-mode root
counts, two-hole relativistic spinon dispersion limit, YSR bound-state energies, and fixed odd-$N$
energy gaps for the chiral Gross--Neveu boundary-impurity model.

## Main results

- **BAE algebraic identities and boundary-string reductions**:
  `baeRatio_neg_param`, `baePair_imag_eq`, `baePair_imag_eq_baeRatio`,
  `prod_baeScatteringPair_boundaryString`, `satisfiesSpinBAE_insert_boundaryRoot`,
  `satisfiesSpinBAE_insert_boundaryRoot_iff`, `satisfiesSpinBAE_insert_boundaryRoot_witness`,
  `satisfiesSpinBAE_insert_boundaryString1`, `satisfiesSpinBAE_insert_boundaryString1_iff`,
  `satisfiesSpinBAE_insert_boundaryString1_witness`, `boundaryRootPos_threshold_iff`,
  `norm_baePair_boundaryRoot_lt_one_iff`, `boundaryStringLength_eq_ceil`.
- **Tower state-counting fraction sum rules**:
  `ysrI_towerFractions_sum`, `ysrII_towerFractions_sum`, `towerFractions_sum_eq_one`.
- **Fourier transforms and root-density equations**:
  `fourier_cauchyKernelOne_pair`, `fourier_bracketOpTwo`, `fourierRhoKondo_eq`,
  `literal_eqS8_fails_for_fourierRhoKondo`, `fourierRhoU_eq`, `fourierRhoB_eq`,
  `fourierRhoB_sub_fourierRhoU`, `fourierRhoUTilde_eq`, and zero-mode root counts
  `fourierRhoKondo_zero`, `fourierRhoU_zero`, `one_add_fourierRhoB_zero`,
  `two_add_fourierRhoUTilde_zero`, together with `totalSpinZ` and `fermionicParity`.
- **Two-hole spinon dispersion and YSR bound-state energies**:
  `tendsto_twoHoleEnergy`, `tendsto_twoHoleEnergy_of_massGapSinh`, `spinonDispersion_ge_two_mul`,
  `ysrEnergy_neg_of_ysrI`, `ysrEnergy_one`, `ysrEnergy_pos_of_ysrII`,
  `fixedN_energy_gap_ysrI`, `fixedN_energy_gap_ysrII`, `literal_eqS_fixedN_gap_counterexample`.

## Source correspondence

- `main.tex`: Main text (`lines 117--154`) and Section S.1
  (`lines 391--589`, Eqs. (S.2)--(S.20)), plus fixed odd-$N$ sector (`lines 1044--1055`).

## Formalization notes

- Literal Eq. (S.8) (`main.tex:450`) omits a factor of `2` on the integral term; proved in
  `literal_eqS8_fails_for_fourierRhoKondo` and solved in `fourierRhoKondo_eq`.
- Literal `main.tex:523` has `\cosh(b\omega)` for `\cos(b\omega)` (`fourierRhoB` uses `\cos`).
- Literal `main.tex:1047` has `m + m\cos(\pi\delta) > 1`; disproved at `m = 1, \delta = 3/4` in
  `literal_eqS_fixedN_gap_counterexample` and repaired in `fixedN_energy_gap_ysrI`,
  `fixedN_energy_gap_ysrII`.
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter
open scoped BigOperators Convolution FourierTransform Topology

namespace Papers.arxiv_2508_19330

/-! ### Algebraic Bethe Ansatz Identities and Boundary-String Reductions -/

/-- Negating the parameter of a fundamental rational scattering factor inverts it. -/
theorem baeRatio_neg_param (z a : ℂ) :
    baeRatio z (-a) = (baeRatio z a)⁻¹ := by
  rw [baeRatio_def, baeRatio_def, inv_div]
  simp [mul_neg, sub_eq_add_neg]

/-- Non-vanishing of `baeRatio z a` is equivalent to non-vanishing of both linear factors. -/
theorem baeRatio_ne_zero_iff (z a : ℂ) :
    baeRatio z a ≠ 0 ↔ z + Complex.I * a ≠ 0 ∧ z - Complex.I * a ≠ 0 := by
  rw [baeRatio_def, div_ne_zero_iff]

/-- Multiplying `baeRatio z a` by `baeRatio z (-a)` yields `1` when non-vanishing. -/
theorem baeRatio_mul_neg_param {z a : ℂ} (h : baeRatio z a ≠ 0) :
    baeRatio z a * baeRatio z (-a) = 1 := by
  rw [baeRatio_neg_param, mul_inv_cancel₀ h]

/-- Symmetry of the doubled open-boundary factor under parameter negation. -/
theorem baePair_neg_param (z a : ℂ) :
    baePair z (-a) = baePair z a := by
  rw [baePair_def, baePair_def, mul_comm]
  simp [sub_eq_add_neg]

/-- Symmetry of the doubled spin-spin scattering factor under negating the second argument. -/
theorem baeScatteringPair_neg_right (z w : ℂ) :
    baeScatteringPair z (-w) = baeScatteringPair z w := by
  rw [baeScatteringPair_def, baeScatteringPair_def, mul_comm]
  simp [sub_eq_add_neg]

/-- Evaluating the impurity scattering factor at purely imaginary parameter `i * δ`. -/
theorem baePair_imag_eq (z : ℂ) (δ : ℝ) :
    baePair z (Complex.I * (δ : ℂ)) =
      ((z + Complex.I * ((δ : ℂ) + 1 / 2)) / (z + Complex.I * ((δ : ℂ) - 1 / 2))) *
        ((z - Complex.I * ((δ : ℂ) - 1 / 2)) / (z - Complex.I * ((δ : ℂ) + 1 / 2))) := by
  rw [baePair_def, baeRatio_def, baeRatio_def]
  congr 1 <;> congr 1 <;> ring

/-- Rearranging the purely imaginary impurity scattering factor into `baeRatio` factors. -/
theorem baePair_imag_eq_baeRatio (z : ℂ) (δ : ℝ) :
    baePair z (Complex.I * (δ : ℂ)) =
      baeRatio z ((δ : ℂ) + 1 / 2) * baeRatio z (-((δ : ℂ) - 1 / 2)) := by
  rw [baePair_imag_eq, baeRatio_def, baeRatio_def]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (z + Complex.I * ((δ : ℂ) - 1 / 2))]
  congr 1 <;> ring

/-- Spin-spin scattering factor with the fundamental boundary root `λ_δ = i(1/2 - δ)`. -/
theorem baeScatteringPair_boundaryRoot (z : ℂ) (δ : ℝ) :
    baeScatteringPair z (boundaryRoot δ) =
      baeRatio z ((3 / 2 : ℂ) - (δ : ℂ)) * baeRatio z ((δ : ℂ) + 1 / 2) := by
  rw [baeScatteringPair_def, boundaryRoot_def, baeRatio_def, baeRatio_def,
    baeRatio_def, baeRatio_def, div_mul_div_comm, div_mul_div_comm,
    mul_comm (z + Complex.I * ((1 / 2 : ℂ) - (δ : ℂ)) - Complex.I * 1)]
  congr 1 <;> ring

/-- Spin-spin scattering factor with `λ_δ^+ = i(δ - 1/2)` matches that of `λ_δ`. -/
theorem baeScatteringPair_boundaryRootPos (z : ℂ) (δ : ℝ) :
    baeScatteringPair z (boundaryRootPos δ) =
      baeRatio z ((3 / 2 : ℂ) - (δ : ℂ)) * baeRatio z ((δ : ℂ) + 1 / 2) := by
  have hneg : boundaryRootPos δ = -boundaryRoot δ := by
    rw [boundaryRootPos_def, boundaryRoot_def]; ring
  rw [hneg, baeScatteringPair_neg_right, baeScatteringPair_boundaryRoot]

/-- Spin-spin scattering factor with the `l`-th boundary string root `λ_δ + i l`. -/
theorem baeScatteringPair_boundaryString (z : ℂ) (δ : ℝ) (l : ℕ) :
    baeScatteringPair z (boundaryString δ l) =
      baeRatio z ((l : ℂ) + 3 / 2 - (δ : ℂ)) * baeRatio z ((δ : ℂ) + 1 / 2 - (l : ℂ)) := by
  rw [baeScatteringPair_def, boundaryString_def, boundaryRoot_def, baeRatio_def, baeRatio_def,
    baeRatio_def, baeRatio_def, div_mul_div_comm, div_mul_div_comm,
    mul_comm (z + (Complex.I * ((1 / 2 : ℂ) - (δ : ℂ)) + Complex.I * (l : ℂ)) -
      Complex.I * 1)]
  congr 1 <;> ring

/-- Telescoping product over a boundary string of length `p ≥ 1` (indices `0, ..., p`). -/
theorem prod_baeScatteringPair_boundaryString (z : ℂ) (δ : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hnonzero : ∀ l : ℕ, l < p → baeRatio z ((l : ℂ) + 3 / 2 - (δ : ℂ)) ≠ 0) :
    (∏ l ∈ Finset.range (p + 1), baeScatteringPair z (boundaryString δ l)) =
      baeRatio z ((δ : ℂ) + 1 / 2) * baeRatio z ((δ : ℂ) - 1 / 2) *
        baeRatio z ((p : ℂ) + 1 / 2 - (δ : ℂ)) * baeRatio z ((p : ℂ) + 3 / 2 - (δ : ℂ)) := by
  induction p with
  | zero => exact absurd hp (by decide)
  | succ p ih =>
    cases p with
    | zero =>
      simp only [Nat.reduceAdd, Finset.prod_range_succ, Finset.range_one,
        Finset.prod_singleton, baeScatteringPair_boundaryString, Nat.cast_zero, Nat.cast_one]
      have h0 : ((0 : ℂ) + 3 / 2 - (δ : ℂ)) = ((1 : ℂ) + 1 / 2 - (δ : ℂ)) := by ring
      have h1 : ((δ : ℂ) + 1 / 2 - (0 : ℂ)) = (δ : ℂ) + 1 / 2 := by ring
      have h2 : ((δ : ℂ) + 1 / 2 - (1 : ℂ)) = (δ : ℂ) - 1 / 2 := by ring
      rw [h0, h1, h2]; ring
    | succ q =>
      have ih' := ih (by omega) fun l hl ↦ hnonzero l (by omega)
      rw [Finset.prod_range_succ, ih', baeScatteringPair_boundaryString]
      have hne : baeRatio z (((q + 1 : ℕ) : ℂ) + 1 / 2 - (δ : ℂ)) ≠ 0 := by
        convert hnonzero q (by omega) using 2; push_cast; ring
      have hcancel :
          baeRatio z ((δ : ℂ) + 1 / 2 - (((q + 1 : ℕ) + 1 : ℕ) : ℂ)) =
            (baeRatio z (((q + 1 : ℕ) : ℂ) + 1 / 2 - (δ : ℂ)))⁻¹ := by
        rw [← baeRatio_neg_param]; congr 1; push_cast; ring
      have hshift :
          (((q + 1 : ℕ) : ℂ) + 3 / 2 - (δ : ℂ)) =
            ((((q + 1 : ℕ) + 1 : ℕ) : ℂ) + 1 / 2 - (δ : ℂ)) := by
        push_cast; ring
      rw [hcancel, hshift]
      generalize baeRatio z ((δ : ℂ) + 1 / 2) = A
      generalize baeRatio z ((δ : ℂ) - 1 / 2) = B
      generalize baeRatio z (((q + 1 : ℕ) : ℂ) + 1 / 2 - (δ : ℂ)) = C at hne ⊢
      generalize baeRatio z ((((q + 1 : ℕ) + 1 : ℕ) : ℂ) + 1 / 2 - (δ : ℂ)) = D
      generalize baeRatio z ((((q + 1 : ℕ) + 1 : ℕ) : ℂ) + 3 / 2 - (δ : ℂ)) = E
      field_simp [hne]

/-- Dividing the imaginary impurity factor by a length-`p` boundary-string scattering product. -/
theorem baePair_imag_div_prod_boundaryString (z : ℂ) (δ : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hd1 : baeRatio z ((δ : ℂ) + 1 / 2) ≠ 0)
    (hd2 : baeRatio z ((δ : ℂ) - 1 / 2) ≠ 0)
    (hnonzero : ∀ l : ℕ, l ≤ p → baeRatio z ((l : ℂ) + 3 / 2 - (δ : ℂ)) ≠ 0) :
    baePair z (Complex.I * (δ : ℂ)) /
        (∏ l ∈ Finset.range (p + 1), baeScatteringPair z (boundaryString δ l)) =
      baeRatio z (-((p : ℂ) + 3 / 2 - (δ : ℂ))) *
        baeRatio z (-((p : ℂ) + 1 / 2 - (δ : ℂ))) *
        (baeRatio z (-((δ : ℂ) - 1 / 2))) ^ 2 := by
  rw [baePair_imag_eq_baeRatio,
    prod_baeScatteringPair_boundaryString z δ hp fun l hl ↦ hnonzero l (le_of_lt hl)]
  have hp0 : baeRatio z ((p : ℂ) + 1 / 2 - (δ : ℂ)) ≠ 0 := by
    have hprev := hnonzero (p - 1) (Nat.sub_le p 1)
    convert hprev using 2
    have hsub : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    rw [hsub]; ring
  have hp1 : baeRatio z ((p : ℂ) + 3 / 2 - (δ : ℂ)) ≠ 0 := hnonzero p le_rfl
  rw [baeRatio_neg_param z ((p : ℂ) + 3 / 2 - (δ : ℂ)),
    baeRatio_neg_param z ((p : ℂ) + 1 / 2 - (δ : ℂ)),
    baeRatio_neg_param z ((δ : ℂ) - 1 / 2)]
  generalize baeRatio z ((δ : ℂ) + 1 / 2) = A at hd1 ⊢
  generalize baeRatio z ((δ : ℂ) - 1 / 2) = B at hd2 ⊢
  generalize baeRatio z ((p : ℂ) + 1 / 2 - (δ : ℂ)) = D at hp0 ⊢
  generalize baeRatio z ((p : ℂ) + 3 / 2 - (δ : ℂ)) = E at hp1 ⊢
  field_simp [hd1, hd2, hp0, hp1]

private theorem prod_erase_succ_eq {M : ℕ} (α : Fin M) (x : ℂ) (lam : Fin M → ℂ)
    (f : ℂ → ℂ) :
    (∏ β ∈ Finset.univ.erase α.succ, f (Fin.cons (α := fun _ ↦ ℂ) x lam β)) =
      f x * ∏ j ∈ Finset.univ.erase α, f (lam j) := by
  have hset : (Finset.univ : Finset (Fin (M + 1))).erase α.succ =
      insert 0 ((Finset.univ.erase α).image Fin.succ) := by
    ext β
    refine Fin.cases ?_ ?_ β
    · simp [(Fin.succ_ne_zero α).symm]
    · intro j; simp [Fin.succ_inj]
  rw [hset, Finset.prod_insert, Finset.prod_image]
  · simp [Fin.cons_zero, Fin.cons_succ]
  · intro a _ b _ hab; exact Fin.succ_injective _ hab
  · simp [Fin.succ_ne_zero]

/-- Under the non-vanishing conditions, the bulk-root spin BAE with `λ_δ = i(1/2 - δ)` inserted in
the scattering product is equivalent to `SatisfiesSpinBAETower2`. At finite `N`, `λ_δ` sits at the
pole of `baePair · (i δ)` balanced only as `N → ∞` (`norm_baePair_boundaryRoot_lt_one_iff`). -/
theorem satisfiesSpinBAE_insert_boundaryRoot_iff {N M : ℕ} {b : ℂ} {δ : ℝ} {lam : Fin M → ℂ}
    (hnonzero : ∀ α : Fin M,
      baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧ baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0) :
    (∀ α : Fin M,
      (baePair (lam α) b) ^ N * baePair (lam α) (Complex.I * (δ : ℂ)) =
        ∏ β ∈ Finset.univ.erase α.succ,
          baeScatteringPair (lam α) ((Fin.cons (boundaryRoot δ) lam : Fin (M + 1) → ℂ) β)) ↔
      SatisfiesSpinBAETower2 N M b δ lam := by
  rw [satisfiesSpinBAETower2_iff]
  refine forall_congr' fun α ↦ ?_
  rw [prod_erase_succ_eq α (boundaryRoot δ) lam (fun w ↦ baeScatteringPair (lam α) w),
    baePair_imag_eq_baeRatio, baeScatteringPair_boundaryRoot,
    baeRatio_neg_param (lam α) ((3 / 2 : ℂ) - (δ : ℂ))]
  obtain ⟨hd1, hd2⟩ := hnonzero α
  generalize baeRatio (lam α) ((δ : ℂ) + 1 / 2) = A at hd1 ⊢
  generalize baeRatio (lam α) (-((δ : ℂ) - 1 / 2)) = B
  generalize baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) = C at hd2 ⊢
  generalize baePair (lam α) b ^ N = P
  generalize ∏ j ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam j) = R
  constructor <;> intro hα
  · calc C⁻¹ * B * P = (P * (A * B)) * A⁻¹ * C⁻¹ := by field_simp [hd1]
      _ = (C * A * R) * A⁻¹ * C⁻¹ := by rw [hα]
      _ = R := by field_simp [hd1, hd2]
  · calc P * (A * B) = C * A * (C⁻¹ * B * P) := by field_simp [hd1, hd2]
      _ = C * A * R := by rw [hα]

/-- Inserting `λ_δ = i(1/2 - δ)` into the scattering product of the remaining `M` bulk roots
reduces their spin BAE to the tower-2 BAE. At finite `N`, `λ_δ` sits at the pole of
`baePair · (i δ)` balanced only asymptotically as `N → ∞` (`norm_baePair_boundaryRoot_lt_one_iff`),
while the remaining `M` bulk roots satisfy the spin BAE with `λ_δ` in the scattering product. -/
theorem satisfiesSpinBAE_insert_boundaryRoot {N M : ℕ} {b : ℂ} {δ : ℝ} {lam : Fin M → ℂ}
    (hbae : ∀ α : Fin M,
      (baePair (lam α) b) ^ N * baePair (lam α) (Complex.I * (δ : ℂ)) =
        ∏ β ∈ Finset.univ.erase α.succ,
          baeScatteringPair (lam α) ((Fin.cons (boundaryRoot δ) lam : Fin (M + 1) → ℂ) β))
    (hnonzero : ∀ α : Fin M,
      baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧ baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0) :
    SatisfiesSpinBAETower2 N M b δ lam :=
  (satisfiesSpinBAE_insert_boundaryRoot_iff hnonzero).mp hbae

/-- Under the non-vanishing conditions, the bulk-root spin BAE with `λ_δ` and
`λ_{δ,1} = λ_δ + i` inserted in the scattering product is equivalent to `SatisfiesSpinBAETower3`.
At finite `N`, the two boundary roots sit at the impurity/string poles balanced only as `N → ∞`. -/
theorem satisfiesSpinBAE_insert_boundaryString1_iff {N M : ℕ} {b : ℂ} {δ : ℝ} {lam : Fin M → ℂ}
    (hnonzero : ∀ α : Fin M,
      baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧ baeRatio (lam α) ((δ : ℂ) - 1 / 2) ≠ 0 ∧
      baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0 ∧
      baeRatio (lam α) ((5 / 2 : ℂ) - (δ : ℂ)) ≠ 0) :
    (∀ α : Fin M,
      (baePair (lam α) b) ^ N * baePair (lam α) (Complex.I * (δ : ℂ)) =
        ∏ β ∈ Finset.univ.erase α.succ.succ,
          baeScatteringPair (lam α)
            ((Fin.cons (boundaryRoot δ) (Fin.cons (boundaryString δ 1) lam) :
              Fin (M + 2) → ℂ) β)) ↔
      SatisfiesSpinBAETower3 N M b δ lam := by
  rw [satisfiesSpinBAETower3_iff]
  refine forall_congr' fun α ↦ ?_
  rw [prod_erase_succ_eq α.succ (boundaryRoot δ) (Fin.cons (boundaryString δ 1) lam)
      (fun w ↦ baeScatteringPair (lam α) w),
    prod_erase_succ_eq α (boundaryString δ 1) lam (fun w ↦ baeScatteringPair (lam α) w),
    baePair_imag_eq_baeRatio, baeScatteringPair_boundaryRoot, baeScatteringPair_boundaryString]
  have hbs1 : baeRatio (lam α) (((1 : ℕ) : ℂ) + 3 / 2 - (δ : ℂ)) *
        baeRatio (lam α) ((δ : ℂ) + 1 / 2 - ((1 : ℕ) : ℂ)) =
      baeRatio (lam α) ((5 / 2 : ℂ) - (δ : ℂ)) * baeRatio (lam α) ((δ : ℂ) - 1 / 2) := by
    congr 2 <;> push_cast <;> ring
  rw [hbs1]
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hnonzero α
  rw [baeRatio_neg_param (lam α) ((δ : ℂ) - 1 / 2),
    baeRatio_neg_param (lam α) ((5 / 2 : ℂ) - (δ : ℂ)),
    baeRatio_neg_param (lam α) ((3 / 2 : ℂ) - (δ : ℂ))]
  generalize baeRatio (lam α) ((δ : ℂ) + 1 / 2) = A at hd1 ⊢
  generalize baeRatio (lam α) ((δ : ℂ) - 1 / 2) = B at hd2 ⊢
  generalize baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) = C at hd3 ⊢
  generalize baeRatio (lam α) ((5 / 2 : ℂ) - (δ : ℂ)) = D at hd4 ⊢
  generalize baePair (lam α) b ^ N = P
  generalize ∏ j ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam j) = R
  constructor <;> intro hα
  · calc D⁻¹ * C⁻¹ * (B⁻¹) ^ 2 * P
        = (P * (A * B⁻¹)) * A⁻¹ * B⁻¹ * C⁻¹ * D⁻¹ := by field_simp [hd1, hd2, hd3, hd4]
      _ = (C * A * (D * B * R)) * A⁻¹ * B⁻¹ * C⁻¹ * D⁻¹ := by rw [hα]
      _ = R := by field_simp [hd1, hd2, hd3, hd4]
  · rw [← hα]; field_simp [hd1, hd2, hd3, hd4]

/-- Inserting `λ_δ` and `λ_{δ,1} = λ_δ + i` into the scattering product of the remaining `M` bulk
roots reduces their spin BAE to the tower-3 BAE. At finite `N`, the two boundary roots sit at the
impurity and string poles balanced only asymptotically as `N → ∞`, whereas the remaining `M` bulk
roots satisfy the spin BAE with both boundary roots inserted in the scattering product. -/
theorem satisfiesSpinBAE_insert_boundaryString1 {N M : ℕ} {b : ℂ} {δ : ℝ} {lam : Fin M → ℂ}
    (hbae : ∀ α : Fin M,
      (baePair (lam α) b) ^ N * baePair (lam α) (Complex.I * (δ : ℂ)) =
        ∏ β ∈ Finset.univ.erase α.succ.succ,
          baeScatteringPair (lam α)
            ((Fin.cons (boundaryRoot δ) (Fin.cons (boundaryString δ 1) lam) :
              Fin (M + 2) → ℂ) β))
    (hnonzero : ∀ α : Fin M,
      baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧ baeRatio (lam α) ((δ : ℂ) - 1 / 2) ≠ 0 ∧
      baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0 ∧
      baeRatio (lam α) ((5 / 2 : ℂ) - (δ : ℂ)) ≠ 0) :
    SatisfiesSpinBAETower3 N M b δ lam :=
  (satisfiesSpinBAE_insert_boundaryString1_iff hnonzero).mp hbae

private lemma exists_b_baePair_one_sq_eq {z : ℂ} (hz : z.im ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ (baePair 1 (b : ℂ)) ^ 2 = z / starRingEnd ℂ z := by
  set v : ℝ := z.re / z.im
  set u : ℝ := v - Real.sqrt (v ^ 2 + 1)
  have hu_neg : u < 0 := by
    have hsq : |v| < Real.sqrt (v ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
    linarith [le_abs_self v]
  have hpos_arg : 0 < 3 / 4 - u := by linarith
  refine ⟨Real.sqrt (3 / 4 - u), Real.sqrt_pos.mpr hpos_arg, ?_⟩
  set b : ℝ := Real.sqrt (3 / 4 - u)
  have hbc : (b : ℂ) ^ 2 = (3 / 4 : ℂ) - (u : ℂ) := by
    have hb_sq : b ^ 2 = 3 / 4 - u := Real.sq_sqrt hpos_arg.le
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hb_sq
  have hpair : baePair 1 (b : ℂ) = ((u : ℂ) + Complex.I) / ((u : ℂ) - Complex.I) := by
    rw [baePair_def, baeRatio_def, baeRatio_def, div_mul_div_comm]
    congr 1 <;> linear_combination -hbc + (1 / 4 : ℂ) * Complex.I_sq
  have hu_sq : u ^ 2 - 1 = 2 * u * v := by
    have h0 : (u - v) ^ 2 = v ^ 2 + 1 := by
      rw [show u - v = -Real.sqrt (v ^ 2 + 1) by dsimp [u]; ring, neg_sq,
        Real.sq_sqrt (by positivity)]
    linarith
  set c : ℝ := 2 * u / z.im
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero (by linarith) hz)
  have hre : (u : ℂ) ^ 2 - 1 = (c : ℂ) * (z.re : ℂ) := by
    have hr : u ^ 2 - 1 = c * z.re := by
      dsimp [c, v] at hu_sq ⊢; field_simp [hz] at hu_sq ⊢; linarith
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hr
  have him : 2 * (u : ℂ) = (c : ℂ) * (z.im : ℂ) := by
    have hi : 2 * u = c * z.im := by dsimp [c]; field_simp [hz]
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hi
  have hnum_sq : ((u : ℂ) + Complex.I) ^ 2 = (c : ℂ) * z := by
    rw [← Complex.re_add_im z]; linear_combination hre + Complex.I * him + Complex.I_sq
  have hden_sq : ((u : ℂ) - Complex.I) ^ 2 = (c : ℂ) * starRingEnd ℂ z := by
    conv_rhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    linear_combination hre - Complex.I * him + Complex.I_sq
  rw [hpair, div_pow, hnum_sq, hden_sq, mul_div_mul_left _ _ hc_ne]

private lemma baeRatio_neg_left (z a : ℂ) : baeRatio (-z) a = (baeRatio z a)⁻¹ := by
  rw [baeRatio_def, baeRatio_def, inv_div,
    show -z + Complex.I * a = -(z - Complex.I * a) by ring,
    show -z - Complex.I * a = -(z + Complex.I * a) by ring, neg_div_neg_eq]

private lemma baePair_neg_left (z a : ℂ) : baePair (-z) a = (baePair z a)⁻¹ := by
  rw [baePair_def, baePair_def, mul_inv, show -z + a = -(z - a) by ring,
    show -z - a = -(z + a) by ring, baeRatio_neg_left, baeRatio_neg_left, mul_comm]

private lemma baeScatteringPair_neg_left (z w : ℂ) :
    baeScatteringPair (-z) w = (baeScatteringPair z w)⁻¹ := by
  rw [baeScatteringPair_def, baeScatteringPair_def, mul_inv, show -z + w = -(z - w) by ring,
    show -z - w = -(z + w) by ring, baeRatio_neg_left, baeRatio_neg_left, mul_comm]

private lemma baeRatio_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) (a : ℝ) :
    baeRatio z (a : ℂ) ≠ 0 := by
  rw [baeRatio_ne_zero_iff]
  constructor <;> intro h <;> exact hz (by simpa using congrArg Complex.re h)

private lemma baeRatio_one_ofReal (a : ℝ) :
    baeRatio 1 (a : ℂ) =
      (1 + Complex.I * (a : ℂ)) / starRingEnd ℂ (1 + Complex.I * (a : ℂ)) := by
  rw [baeRatio_def]; congr 1; simp [sub_eq_add_neg]

private lemma baeScatteringPair_one_neg_one :
    baeScatteringPair 1 (-1) = (1 - 2 * Complex.I) / starRingEnd ℂ (1 - 2 * Complex.I) := by
  rw [baeScatteringPair_def, baeRatio_def, baeRatio_def,
    show starRingEnd ℂ (1 - 2 * Complex.I) = 1 + 2 * Complex.I by
      simp [sub_eq_add_neg, map_ofNat]]
  have h0 : (1 : ℂ) + (-1) - Complex.I * 1 ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have h1 : (1 : ℂ) - (-1) - Complex.I * 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  have h2 : (1 : ℂ) + 2 * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h0 h1) h2]
  linear_combination 4 * Complex.I * Complex.I_sq

private lemma fin2_erase_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma fin2_erase_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private lemma tower2_witness_of_im_ne_zero (δ : ℝ)
    (hz : ((1 - 2 * Complex.I) * (1 + Complex.I * ((3 / 2 - δ : ℝ) : ℂ)) *
      (1 + Complex.I * ((δ - 1 / 2 : ℝ) : ℂ))).im ≠ 0) :
    ∃ (b : ℝ) (lam : Fin 2 → ℂ),
      0 < b ∧ lam 0 ≠ lam 1 ∧ (∀ α : Fin 2, lam α ≠ 0) ∧
      (∀ α : Fin 2,
        (baePair (lam α) (b : ℂ)) ^ 2 * baePair (lam α) (Complex.I * (δ : ℂ)) =
          ∏ β ∈ Finset.univ.erase α.succ,
            baeScatteringPair (lam α) ((Fin.cons (boundaryRoot δ) lam : Fin 3 → ℂ) β)) ∧
      (∀ α : Fin 2, baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧
        baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0) ∧
      SatisfiesSpinBAETower2 2 2 (b : ℂ) δ lam := by
  obtain ⟨b, hb_pos, hb_eq⟩ := exists_b_baePair_one_sq_eq hz
  let lam : Fin 2 → ℂ := ![1, -1]
  have hnonzero : ∀ α : Fin 2, baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧
      baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0 := fun α ↦ by
    have hre : (lam α).re ≠ 0 := by fin_cases α <;> simp [lam]
    exact ⟨by simpa using baeRatio_ne_zero_of_re_ne_zero hre (δ + 1 / 2),
      by simpa using baeRatio_ne_zero_of_re_ne_zero hre (3 / 2 - δ)⟩
  have h0_eq : baeRatio 1 (-((3 / 2 : ℂ) - (δ : ℂ))) * baeRatio 1 (-((δ : ℂ) - 1 / 2)) *
      (baePair 1 (b : ℂ)) ^ 2 = baeScatteringPair 1 (-1) := by
    have hr1 : baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0 := by
      simpa using baeRatio_ne_zero_of_re_ne_zero (z := (1 : ℂ)) (by simp) (3 / 2 - δ)
    have hr2 : baeRatio 1 ((δ : ℂ) - 1 / 2) ≠ 0 := by
      simpa using baeRatio_ne_zero_of_re_ne_zero (z := (1 : ℂ)) (by simp) (δ - 1 / 2)
    have hprod_rhs : (baePair 1 (b : ℂ)) ^ 2 = baeScatteringPair 1 (-1) *
        baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) * baeRatio 1 ((δ : ℂ) - 1 / 2) := by
      rw [hb_eq, baeScatteringPair_one_neg_one,
        show baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) = (1 + Complex.I * ((3 / 2 - δ : ℝ) : ℂ)) /
          starRingEnd ℂ (1 + Complex.I * ((3 / 2 - δ : ℝ) : ℂ)) by
          simpa using baeRatio_one_ofReal (3 / 2 - δ),
        show baeRatio 1 ((δ : ℂ) - 1 / 2) = (1 + Complex.I * ((δ - 1 / 2 : ℝ) : ℂ)) /
          starRingEnd ℂ (1 + Complex.I * ((δ - 1 / 2 : ℝ) : ℂ)) by
          simpa using baeRatio_one_ofReal (δ - 1 / 2),
        div_mul_div_comm, div_mul_div_comm, ← map_mul, ← map_mul]
    rw [hprod_rhs, baeRatio_neg_param 1 ((3 / 2 : ℂ) - (δ : ℂ)),
      baeRatio_neg_param 1 ((δ : ℂ) - 1 / 2)]
    generalize baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) = A at hr1 ⊢
    generalize baeRatio 1 ((δ : ℂ) - 1 / 2) = B at hr2 ⊢
    field_simp [hr1, hr2]
  have htower2 : SatisfiesSpinBAETower2 2 2 (b : ℂ) δ lam := by
    rw [satisfiesSpinBAETower2_iff]
    intro α; fin_cases α
    · simpa [lam, Fin.zero_eta, fin2_erase_zero] using h0_eq
    · have h1_eq : baeRatio (-1) (-((3 / 2 : ℂ) - (δ : ℂ))) * baeRatio (-1) (-((δ : ℂ) - 1 / 2)) *
          (baePair (-1) (b : ℂ)) ^ 2 = baeScatteringPair (-1) 1 := by
        rw [baeRatio_neg_left, baeRatio_neg_left, baePair_neg_left, inv_pow,
          baeScatteringPair_neg_left, ← baeScatteringPair_neg_right 1 1, ← mul_inv, ← mul_inv,
          h0_eq]
      simpa [lam, Fin.mk_one, fin2_erase_one] using h1_eq
  refine ⟨b, lam, hb_pos, by simp [lam]; norm_num, fun α ↦ by fin_cases α <;> simp [lam],
    (satisfiesSpinBAE_insert_boundaryRoot_iff hnonzero).mpr htower2, hnonzero, htower2⟩

/-- Non-degenerate joint-hypothesis witness for `satisfiesSpinBAE_insert_boundaryRoot` across
YSR phase I (`δ = 3/4`) and YSR phase II (`δ = 5/4`) with `N = 2`, `M = 2`, `b > 0`, and
distinct nonzero real rapidities `lam = ![1, -1]`. -/
theorem satisfiesSpinBAE_insert_boundaryRoot_witness :
    (IsYSRIPhase (3 / 4 : ℝ) ∧
      ∃ (b : ℝ) (lam : Fin 2 → ℂ),
        0 < b ∧ lam 0 ≠ lam 1 ∧ (∀ α : Fin 2, lam α ≠ 0) ∧
        (∀ α : Fin 2,
          (baePair (lam α) (b : ℂ)) ^ 2 * baePair (lam α) (Complex.I * ((3 / 4 : ℝ) : ℂ)) =
            ∏ β ∈ Finset.univ.erase α.succ,
              baeScatteringPair (lam α)
                ((Fin.cons (boundaryRoot (3 / 4 : ℝ)) lam : Fin 3 → ℂ) β)) ∧
        (∀ α : Fin 2, baeRatio (lam α) (((3 / 4 : ℝ) : ℂ) + 1 / 2) ≠ 0 ∧
          baeRatio (lam α) ((3 / 2 : ℂ) - ((3 / 4 : ℝ) : ℂ)) ≠ 0) ∧
        SatisfiesSpinBAETower2 2 2 (b : ℂ) (3 / 4 : ℝ) lam) ∧
    (IsYSRIIPhase (5 / 4 : ℝ) ∧
      ∃ (b : ℝ) (lam : Fin 2 → ℂ),
        0 < b ∧ lam 0 ≠ lam 1 ∧ (∀ α : Fin 2, lam α ≠ 0) ∧
        (∀ α : Fin 2,
          (baePair (lam α) (b : ℂ)) ^ 2 * baePair (lam α) (Complex.I * ((5 / 4 : ℝ) : ℂ)) =
            ∏ β ∈ Finset.univ.erase α.succ,
              baeScatteringPair (lam α)
                ((Fin.cons (boundaryRoot (5 / 4 : ℝ)) lam : Fin 3 → ℂ) β)) ∧
        (∀ α : Fin 2, baeRatio (lam α) (((5 / 4 : ℝ) : ℂ) + 1 / 2) ≠ 0 ∧
          baeRatio (lam α) ((3 / 2 : ℂ) - ((5 / 4 : ℝ) : ℂ)) ≠ 0) ∧
        SatisfiesSpinBAETower2 2 2 (b : ℂ) (5 / 4 : ℝ) lam) := by
  refine ⟨⟨by rw [isYSRIPhase_iff]; norm_num, tower2_witness_of_im_ne_zero (3 / 4) ?_⟩,
    ⟨by rw [isYSRIIPhase_iff]; norm_num, tower2_witness_of_im_ne_zero (5 / 4) ?_⟩⟩ <;>
    · simp; norm_num

private lemma tower3_witness_of_im_ne_zero (δ : ℝ)
    (hz : ((1 - 2 * Complex.I) * (1 + Complex.I * ((5 / 2 - δ : ℝ) : ℂ)) *
      (1 + Complex.I * ((3 / 2 - δ : ℝ) : ℂ)) *
      (1 + Complex.I * ((δ - 1 / 2 : ℝ) : ℂ)) ^ 2).im ≠ 0) :
    ∃ (b : ℝ) (lam : Fin 2 → ℂ),
      0 < b ∧ lam 0 ≠ lam 1 ∧ (∀ α : Fin 2, lam α ≠ 0) ∧
      (∀ α : Fin 2,
        (baePair (lam α) (b : ℂ)) ^ 2 * baePair (lam α) (Complex.I * (δ : ℂ)) =
          ∏ β ∈ Finset.univ.erase α.succ.succ,
            baeScatteringPair (lam α)
              ((Fin.cons (boundaryRoot δ) (Fin.cons (boundaryString δ 1) lam) : Fin 4 → ℂ) β)) ∧
      (∀ α : Fin 2, baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧
        baeRatio (lam α) ((δ : ℂ) - 1 / 2) ≠ 0 ∧ baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0 ∧
        baeRatio (lam α) ((5 / 2 : ℂ) - (δ : ℂ)) ≠ 0) ∧
      SatisfiesSpinBAETower3 2 2 (b : ℂ) δ lam := by
  obtain ⟨b, hb_pos, hb_eq⟩ := exists_b_baePair_one_sq_eq hz
  let lam : Fin 2 → ℂ := ![1, -1]
  have hnonzero : ∀ α : Fin 2, baeRatio (lam α) ((δ : ℂ) + 1 / 2) ≠ 0 ∧
      baeRatio (lam α) ((δ : ℂ) - 1 / 2) ≠ 0 ∧ baeRatio (lam α) ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0 ∧
      baeRatio (lam α) ((5 / 2 : ℂ) - (δ : ℂ)) ≠ 0 := fun α ↦ by
    have hre : (lam α).re ≠ 0 := by fin_cases α <;> simp [lam]
    exact ⟨by simpa using baeRatio_ne_zero_of_re_ne_zero hre (δ + 1 / 2),
      by simpa using baeRatio_ne_zero_of_re_ne_zero hre (δ - 1 / 2),
      by simpa using baeRatio_ne_zero_of_re_ne_zero hre (3 / 2 - δ),
      by simpa using baeRatio_ne_zero_of_re_ne_zero hre (5 / 2 - δ)⟩
  have h0_eq : baeRatio 1 (-((5 / 2 : ℂ) - (δ : ℂ))) * baeRatio 1 (-((3 / 2 : ℂ) - (δ : ℂ))) *
      (baeRatio 1 (-((δ : ℂ) - 1 / 2))) ^ 2 * (baePair 1 (b : ℂ)) ^ 2 =
        baeScatteringPair 1 (-1) := by
    have hr1 : baeRatio 1 ((5 / 2 : ℂ) - (δ : ℂ)) ≠ 0 := by
      simpa using baeRatio_ne_zero_of_re_ne_zero (z := (1 : ℂ)) (by simp) (5 / 2 - δ)
    have hr2 : baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) ≠ 0 := by
      simpa using baeRatio_ne_zero_of_re_ne_zero (z := (1 : ℂ)) (by simp) (3 / 2 - δ)
    have hr3 : baeRatio 1 ((δ : ℂ) - 1 / 2) ≠ 0 := by
      simpa using baeRatio_ne_zero_of_re_ne_zero (z := (1 : ℂ)) (by simp) (δ - 1 / 2)
    have hprod_rhs : (baePair 1 (b : ℂ)) ^ 2 =
        baeScatteringPair 1 (-1) * baeRatio 1 ((5 / 2 : ℂ) - (δ : ℂ)) *
          baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) * (baeRatio 1 ((δ : ℂ) - 1 / 2)) ^ 2 := by
      rw [hb_eq, baeScatteringPair_one_neg_one,
        show baeRatio 1 ((5 / 2 : ℂ) - (δ : ℂ)) = (1 + Complex.I * ((5 / 2 - δ : ℝ) : ℂ)) /
          starRingEnd ℂ (1 + Complex.I * ((5 / 2 - δ : ℝ) : ℂ)) by
          simpa using baeRatio_one_ofReal (5 / 2 - δ),
        show baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) = (1 + Complex.I * ((3 / 2 - δ : ℝ) : ℂ)) /
          starRingEnd ℂ (1 + Complex.I * ((3 / 2 - δ : ℝ) : ℂ)) by
          simpa using baeRatio_one_ofReal (3 / 2 - δ),
        show baeRatio 1 ((δ : ℂ) - 1 / 2) = (1 + Complex.I * ((δ - 1 / 2 : ℝ) : ℂ)) /
          starRingEnd ℂ (1 + Complex.I * ((δ - 1 / 2 : ℝ) : ℂ)) by
          simpa using baeRatio_one_ofReal (δ - 1 / 2),
        div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
        ← map_pow, ← map_mul, ← map_mul, ← map_mul]
    rw [hprod_rhs, baeRatio_neg_param 1 ((5 / 2 : ℂ) - (δ : ℂ)),
      baeRatio_neg_param 1 ((3 / 2 : ℂ) - (δ : ℂ)), baeRatio_neg_param 1 ((δ : ℂ) - 1 / 2)]
    generalize baeRatio 1 ((5 / 2 : ℂ) - (δ : ℂ)) = A at hr1 ⊢
    generalize baeRatio 1 ((3 / 2 : ℂ) - (δ : ℂ)) = B at hr2 ⊢
    generalize baeRatio 1 ((δ : ℂ) - 1 / 2) = C at hr3 ⊢
    field_simp [hr1, hr2, hr3]
  have htower3 : SatisfiesSpinBAETower3 2 2 (b : ℂ) δ lam := by
    rw [satisfiesSpinBAETower3_iff]
    intro α; fin_cases α
    · simpa [lam, Fin.zero_eta, fin2_erase_zero] using h0_eq
    · have h1_eq : baeRatio (-1) (-((5 / 2 : ℂ) - (δ : ℂ))) *
          baeRatio (-1) (-((3 / 2 : ℂ) - (δ : ℂ))) * (baeRatio (-1) (-((δ : ℂ) - 1 / 2))) ^ 2 *
            (baePair (-1) (b : ℂ)) ^ 2 = baeScatteringPair (-1) 1 := by
        rw [baeRatio_neg_left, baeRatio_neg_left, baeRatio_neg_left, baePair_neg_left, inv_pow,
          inv_pow, baeScatteringPair_neg_left, ← baeScatteringPair_neg_right 1 1, ← mul_inv,
          ← mul_inv, ← mul_inv, h0_eq]
      simpa [lam, Fin.mk_one, fin2_erase_one] using h1_eq
  refine ⟨b, lam, hb_pos, by simp [lam]; norm_num, fun α ↦ by fin_cases α <;> simp [lam],
    (satisfiesSpinBAE_insert_boundaryString1_iff hnonzero).mpr htower3, hnonzero, htower3⟩

/-- Non-degenerate joint-hypothesis witness for `satisfiesSpinBAE_insert_boundaryString1` across
YSR phase II (`δ = 5/4`) and the unscreened phase (`δ = 2`) with `N = 2`, `M = 2`, `b > 0`, and
distinct nonzero real rapidities `lam = ![1, -1]`. -/
theorem satisfiesSpinBAE_insert_boundaryString1_witness :
    (IsYSRIIPhase (5 / 4 : ℝ) ∧
      ∃ (b : ℝ) (lam : Fin 2 → ℂ),
        0 < b ∧ lam 0 ≠ lam 1 ∧ (∀ α : Fin 2, lam α ≠ 0) ∧
        (∀ α : Fin 2,
          (baePair (lam α) (b : ℂ)) ^ 2 * baePair (lam α) (Complex.I * ((5 / 4 : ℝ) : ℂ)) =
            ∏ β ∈ Finset.univ.erase α.succ.succ,
              baeScatteringPair (lam α)
                ((Fin.cons (boundaryRoot (5 / 4 : ℝ))
                  (Fin.cons (boundaryString (5 / 4 : ℝ) 1) lam) : Fin 4 → ℂ) β)) ∧
        (∀ α : Fin 2, baeRatio (lam α) (((5 / 4 : ℝ) : ℂ) + 1 / 2) ≠ 0 ∧
          baeRatio (lam α) (((5 / 4 : ℝ) : ℂ) - 1 / 2) ≠ 0 ∧
          baeRatio (lam α) ((3 / 2 : ℂ) - ((5 / 4 : ℝ) : ℂ)) ≠ 0 ∧
          baeRatio (lam α) ((5 / 2 : ℂ) - ((5 / 4 : ℝ) : ℂ)) ≠ 0) ∧
        SatisfiesSpinBAETower3 2 2 (b : ℂ) (5 / 4 : ℝ) lam) ∧
    (IsUnscreenedPhase (2 : ℝ) ∧
      ∃ (b : ℝ) (lam : Fin 2 → ℂ),
        0 < b ∧ lam 0 ≠ lam 1 ∧ (∀ α : Fin 2, lam α ≠ 0) ∧
        (∀ α : Fin 2,
          (baePair (lam α) (b : ℂ)) ^ 2 * baePair (lam α) (Complex.I * ((2 : ℝ) : ℂ)) =
            ∏ β ∈ Finset.univ.erase α.succ.succ,
              baeScatteringPair (lam α)
                ((Fin.cons (boundaryRoot (2 : ℝ))
                  (Fin.cons (boundaryString (2 : ℝ) 1) lam) : Fin 4 → ℂ) β)) ∧
        (∀ α : Fin 2, baeRatio (lam α) (((2 : ℝ) : ℂ) + 1 / 2) ≠ 0 ∧
          baeRatio (lam α) (((2 : ℝ) : ℂ) - 1 / 2) ≠ 0 ∧
          baeRatio (lam α) ((3 / 2 : ℂ) - ((2 : ℝ) : ℂ)) ≠ 0 ∧
          baeRatio (lam α) ((5 / 2 : ℂ) - ((2 : ℝ) : ℂ)) ≠ 0) ∧
        SatisfiesSpinBAETower3 2 2 (b : ℂ) (2 : ℝ) lam) := by
  refine ⟨⟨by rw [isYSRIIPhase_iff]; norm_num, tower3_witness_of_im_ne_zero (5 / 4) ?_⟩,
    ⟨by rw [isUnscreenedPhase_iff]; norm_num, tower3_witness_of_im_ne_zero 2 ?_⟩⟩ <;>
    · simp [sq]; norm_num

/-- Squared modulus of the bulk scattering factor at `boundaryRootPos δ`. -/
theorem normSq_boundaryRootPos_factor (b δ : ℝ) :
    ‖(boundaryRootPos δ + (b : ℂ) + Complex.I / 2) /
        (boundaryRootPos δ + (b : ℂ) - Complex.I / 2)‖ ^ 2 =
      (b ^ 2 + δ ^ 2) / (b ^ 2 + (δ - 1) ^ 2) := by
  have hnum : boundaryRootPos δ + (b : ℂ) + Complex.I / 2 =
      (b : ℂ) + Complex.I * (δ : ℂ) := by rw [boundaryRootPos_def]; ring
  have hden : boundaryRootPos δ + (b : ℂ) - Complex.I / 2 =
      (b : ℂ) + Complex.I * ((δ - 1 : ℝ) : ℂ) := by
    rw [boundaryRootPos_def]; push_cast; ring
  rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hnum, hden,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

/-- Thermodynamic boundary-root existence threshold `δ > 1 / 2` for `b > 0`. -/
theorem boundaryRootPos_threshold_iff {b : ℝ} (hb : 0 < b) (δ : ℝ) :
    1 < ‖(boundaryRootPos δ + (b : ℂ) + Complex.I / 2) /
        (boundaryRootPos δ + (b : ℂ) - Complex.I / 2)‖ ^ 2 ↔ 1 / 2 < δ := by
  rw [normSq_boundaryRootPos_factor b δ, one_lt_div (by positivity)]
  constructor <;> intro h <;> linarith

/-- Squared norm of the bulk `baePair` factor at `boundaryRoot δ`. -/
theorem norm_baePair_boundaryRoot_sq (b δ : ℝ) :
    ‖baePair (boundaryRoot δ) (b : ℂ)‖ ^ 2 =
      ((b ^ 2 + (δ - 1) ^ 2) / (b ^ 2 + δ ^ 2)) ^ 2 := by
  rw [baePair_def, baeRatio_def, baeRatio_def, norm_mul, mul_pow, norm_div, div_pow,
    norm_div, div_pow]
  have h1 : boundaryRoot δ + (b : ℂ) + Complex.I * (1 / 2 : ℂ) =
      (b : ℂ) + Complex.I * ((1 - δ : ℝ) : ℂ) := by rw [boundaryRoot_def]; push_cast; ring
  have h2 : boundaryRoot δ + (b : ℂ) - Complex.I * (1 / 2 : ℂ) =
      (b : ℂ) + Complex.I * ((-δ : ℝ) : ℂ) := by rw [boundaryRoot_def]; push_cast; ring
  have h3 : boundaryRoot δ - (b : ℂ) + Complex.I * (1 / 2 : ℂ) =
      ((-b : ℝ) : ℂ) + Complex.I * ((1 - δ : ℝ) : ℂ) := by rw [boundaryRoot_def]; push_cast; ring
  have h4 : boundaryRoot δ - (b : ℂ) - Complex.I * (1 / 2 : ℂ) =
      ((-b : ℝ) : ℂ) + Complex.I * ((-δ : ℝ) : ℂ) := by rw [boundaryRoot_def]; push_cast; ring
  rw [h1, h2, h3, h4]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

/-- Decay threshold `‖baePair (boundaryRoot δ) b‖ < 1` for `b > 0` holds iff `δ > 1 / 2`. -/
theorem norm_baePair_boundaryRoot_lt_one_iff {b : ℝ} (hb : 0 < b) (δ : ℝ) :
    ‖baePair (boundaryRoot δ) (b : ℂ)‖ < 1 ↔ 1 / 2 < δ := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_baePair_boundaryRoot_sq b δ,
    sq_lt_one_iff₀ (by positivity), div_lt_one (by positivity)]
  constructor <;> intro h <;> linarith

/-- Boundary string length `⌊δ + 1/2⌋` equals `⌈δ - 1/2⌉` off the half-integers. -/
theorem boundaryStringLength_eq_ceil {δ : ℝ} (hδ : ∀ k : ℤ, δ - 1 / 2 ≠ (k : ℝ)) :
    boundaryStringLength δ = Int.ceil (δ - 1 / 2) := by
  rw [boundaryStringLength_def, show δ + 1 / 2 = (δ - 1 / 2) + 1 by ring, Int.floor_add_one]
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  have hlt : (Int.floor (δ - 1 / 2) : ℝ) < δ - 1 / 2 :=
    lt_of_le_of_ne (Int.floor_le _) (hδ (Int.floor (δ - 1 / 2))).symm
  have hlt1 : δ - 1 / 2 < (Int.floor (δ - 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

/-! ### Tower State-Counting Fraction Sum Rules -/

/-- YSR I tower fractions sum to `1`. -/
theorem ysrI_towerFractions_sum : (3 / 4 : ℝ) + 1 / 4 = 1 := by norm_num

/-- At `k = 2` (YSR II), `towerFraction1 2 = 2 / 3`. -/
theorem towerFraction1_two : towerFraction1 2 = 2 / 3 := by
  rw [towerFraction1_def]; norm_num

/-- At `k = 2` (YSR II), `towerFraction2 2 = 1 / 4`. -/
theorem towerFraction2_two : towerFraction2 2 = 1 / 4 := by
  rw [towerFraction2_def]; norm_num

/-- At `k = 2` (YSR II), `towerFraction3 2 = 1 / 12`. -/
theorem towerFraction3_two : towerFraction3 2 = 1 / 12 := by
  rw [towerFraction3_def]; norm_num

/-- YSR II (`k = 2`) tower fractions sum to `1`. -/
theorem ysrII_towerFractions_sum :
    towerFraction1 2 + towerFraction2 2 + towerFraction3 2 = 1 := by
  rw [towerFraction1_two, towerFraction2_two, towerFraction3_two]; norm_num

/-- Tower fraction 1 is strictly positive for all `k`. -/
theorem towerFraction1_pos (k : ℕ) : 0 < towerFraction1 k := by
  rw [towerFraction1_def]; positivity

/-- Tower fraction 2 is nonnegative for `k ≥ 1`. -/
theorem towerFraction2_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ towerFraction2 k := by
  rw [towerFraction2_def]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  positivity

/-- Tower fraction 3 is strictly positive for `k ≥ 1`. -/
theorem towerFraction3_pos {k : ℕ} (hk : 1 ≤ k) : 0 < towerFraction3 k := by
  rw [towerFraction3_def]
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

/-- For every `k ≥ 1`, the three tower state-counting fractions sum to `1`. -/
theorem towerFractions_sum_eq_one {k : ℕ} (hk : 1 ≤ k) :
    towerFraction1 k + towerFraction2 k + towerFraction3 k = 1 := by
  rw [towerFraction1_def, towerFraction2_def, towerFraction3_def]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk0, hk1]
  ring

/-- In YSR phase II (`1 < δ < 3/2`), `⌊2δ⌋ = 2`. -/
theorem floor_two_mul_ysrII {δ : ℝ} (hδ : IsYSRIIPhase δ) : Int.floor (2 * δ) = 2 := by
  rw [isYSRIIPhase_iff] at hδ
  rw [Int.floor_eq_iff]
  norm_num
  constructor <;> linarith

/-- In the unscreened phase (`3/2 < δ`), `3 ≤ ⌊2δ⌋`. -/
theorem floor_two_mul_unscreened {δ : ℝ} (hδ : IsUnscreenedPhase δ) :
    3 ≤ Int.floor (2 * δ) := by
  rw [isUnscreenedPhase_iff] at hδ
  rw [Int.le_floor]
  norm_num
  linarith

/-! ### Fourier Transforms and Root-Density Integral Equations -/

private theorem integrable_cauchyKernel_pos {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ ↦ (cauchyKernel α x : ℂ)) := by
  have ha : α / 2 ≠ 0 := by linarith
  have hinv : Integrable (fun x : ℝ ↦ (x ^ 2 + (α / 2) ^ 2)⁻¹) :=
    TauCeti.integrable_inv_sq_add_sq ha
  refine ((hinv.const_mul ((1 / Real.pi) * (α / 2))).congr (.of_forall fun x ↦ ?_)).ofReal
  simp_rw [cauchyKernel_def]
  ring

private theorem fourier_cauchyKernel_pos {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (cauchyKernel α x : ℂ)) (ω / (2 * Real.pi)) =
      (Real.exp (-((α / 2) * |ω|)) : ℂ) := by
  have ha : 0 < α / 2 := half_pos hα
  let a : ℝ := α / 2
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-(a * |t|)) : ℂ)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_int : Integrable f := (TauCeti.integrable_exp_neg_mul_abs ha).ofReal
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFf_int : Integrable (𝓕 f) := by
    have h1 : Integrable (fun ξ : ℝ ↦ (2 * a) * ((2 * Real.pi * ξ) ^ 2 + a ^ 2)⁻¹) :=
      ((TauCeti.integrable_inv_sq_add_sq ha.ne').comp_mul_left' h2pi).const_mul (2 * a)
    have h2 : Integrable (fun ξ : ℝ ↦ 2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2)) := by
      refine h1.congr (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [div_eq_mul_inv, add_comm (a ^ 2)]
    exact h2.ofReal.congr (.of_forall fun ξ ↦ (TauCeti.fourier_exp_neg_mul_abs ha ξ).symm)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (-ω)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hinv
  have hf_neg : f (-ω) = (Real.exp (-(a * |ω|)) : ℂ) := by dsimp [f]; rw [abs_neg]
  rw [hf_neg] at hinv
  let H : ℝ → ℂ := fun x ↦ Complex.exp (↑(-x * ω) * Complex.I) * (cauchyKernel α x : ℂ)
  have hF_eq :
      𝓕 (fun x : ℝ ↦ (cauchyKernel α x : ℂ)) (ω / (2 * Real.pi)) = ∫ x : ℝ, H x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp [H]
    congr 2
    field_simp [Real.pi_ne_zero]
  have hscale :
      ((2 * Real.pi : ℝ) : ℂ) * ∫ η : ℝ, H (2 * Real.pi * η) = 𝓕 (𝓕 f) ω := by
    rw [← integral_const_mul, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp [H, f]
    rw [TauCeti.fourier_exp_neg_mul_abs ha η, cauchyKernel_def]
    have harg : ((-(2 * Real.pi * η) * ω : ℝ) : ℂ) * Complex.I =
        ((-2 * Real.pi * η * ω : ℝ) : ℂ) * Complex.I := by
      congr 1; push_cast; ring
    have hval : ((2 * Real.pi : ℝ) : ℂ) *
        (((1 / Real.pi) * ((α / 2) / ((α / 2) ^ 2 + (2 * Real.pi * η) ^ 2)) : ℝ) : ℂ) =
        ((2 * a / (a ^ 2 + (2 * Real.pi * η) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp [a]
      field_simp [Real.pi_ne_zero]
    calc
      ((2 * Real.pi : ℝ) : ℂ) *
          (Complex.exp (((-(2 * Real.pi * η) * ω : ℝ) : ℂ) * Complex.I) *
            (((1 / Real.pi) * ((α / 2) / ((α / 2) ^ 2 + (2 * Real.pi * η) ^ 2)) : ℝ) : ℂ))
        = Complex.exp (((-2 * Real.pi * η * ω : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.pi : ℝ) : ℂ) *
              (((1 / Real.pi) * ((α / 2) / ((α / 2) ^ 2 + (2 * Real.pi * η) ^ 2)) : ℝ) : ℂ)) := by
          rw [harg]; ring
      _ = Complex.exp (((-2 * Real.pi * η * ω : ℝ) : ℂ) * Complex.I) *
            ((2 * a / (a ^ 2 + (2 * Real.pi * η) ^ 2) : ℝ) : ℂ) := by rw [hval]
  have hcomp : ∫ η : ℝ, H (2 * Real.pi * η) = (2 * Real.pi)⁻¹ • ∫ x : ℝ, H x := by
    rw [Measure.integral_comp_mul_left H (2 * Real.pi), abs_of_pos (by positivity)]
  rw [hF_eq]
  rw [hcomp, Complex.real_smul, ← mul_assoc] at hscale
  have hcancel : ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ h2pi, Complex.ofReal_one]
  rw [hcancel, one_mul, hinv] at hscale
  dsimp [a] at hscale
  exact hscale

private theorem integrable_cauchyKernel_shift {α : ℝ} (hα : 0 < α) (b : ℝ) :
    Integrable (fun x : ℝ ↦ (cauchyKernel α (x - b) : ℂ)) :=
  (integrable_cauchyKernel_pos hα).comp_sub_right b

private theorem fourier_cauchyKernel_shift {α : ℝ} (hα : 0 < α) (b ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (cauchyKernel α (x - b) : ℂ)) (ω / (2 * Real.pi)) =
      Complex.exp (-Complex.I * (b : ℂ) * (ω : ℂ)) * (Real.exp (-((α / 2) * |ω|)) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (y + b) * (ω / (2 * Real.pi))) * Complex.I) *
      (cauchyKernel α y : ℂ)) b
  have hsub :
      (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * (ω / (2 * Real.pi))) * Complex.I) •
          (cauchyKernel α (x - b) : ℂ)) =
        ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * ((x - b) + b) * (ω / (2 * Real.pi))) *
          Complex.I) * (cauchyKernel α (x - b) : ℂ) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [smul_eq_mul]
  rw [hsub, hshift, ← fourier_cauchyKernel_pos hα ω, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hpi : (-2 * Real.pi * (y + b) * (ω / (2 * Real.pi)) : ℝ) =
      -(b * ω) + (-2 * Real.pi * y * (ω / (2 * Real.pi))) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hpi]; push_cast; ring

private theorem fourier_add_apply {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) : 𝓕 (fun x ↦ f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp_rw [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem fourier_sub_apply {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) : 𝓕 (fun x ↦ f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp_rw [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

/-- Fourier transform of the unit-scale Cauchy kernel at frequency `ω / (2π)`. -/
theorem fourier_cauchyKernelOne (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (cauchyKernel 1 x : ℂ)) (ω / (2 * Real.pi)) =
      (Real.exp (-|ω| / 2) : ℂ) := by
  simpa [neg_div, div_eq_mul_inv, mul_comm] using fourier_cauchyKernel_pos zero_lt_one ω

/-- Exact Fourier transform of the symmetric Cauchy-kernel pair `K_1(x - b) + K_1(x + b)`. -/
theorem fourier_cauchyKernelOne_pair (b ω : ℝ) :
    𝓕 (fun x : ℝ ↦ ((cauchyKernel 1 (x - b) + cauchyKernel 1 (x + b) : ℝ) : ℂ))
        (ω / (2 * Real.pi)) =
      ((2 * Real.cos (b * ω) * Real.exp (-|ω| / 2) : ℝ) : ℂ) := by
  have hrew :
      (fun x : ℝ ↦ ((cauchyKernel 1 (x - b) + cauchyKernel 1 (x + b) : ℝ) : ℂ)) =
        fun x : ℝ ↦ (cauchyKernel 1 (x - b) : ℂ) + (cauchyKernel 1 (x - (-b)) : ℂ) := by
    ext x; simp [sub_neg_eq_add]
  rw [hrew, fourier_add_apply (integrable_cauchyKernel_shift zero_lt_one b)
    (integrable_cauchyKernel_shift zero_lt_one (-b)),
    fourier_cauchyKernel_shift zero_lt_one b ω, fourier_cauchyKernel_shift zero_lt_one (-b) ω]
  have hcos :
      Complex.exp (-Complex.I * (b : ℂ) * (ω : ℂ)) +
        Complex.exp (-Complex.I * ((-b : ℝ) : ℂ) * (ω : ℂ)) =
      ((2 * Real.cos (b * ω) : ℝ) : ℂ) := by
    have h1 : -Complex.I * (b : ℂ) * (ω : ℂ) = -((b * ω : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -Complex.I * ((-b : ℝ) : ℂ) * (ω : ℂ) = ((b * ω : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [← add_mul, hcos]
  push_cast; ring

/-- Fourier transform of the convolution operator `[2]ρ` at frequency `ω / (2π)`. -/
theorem fourier_bracketOpTwo {ρ : ℝ → ℝ} (hρ : Integrable ρ) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ (bracketOp 2 ρ x : ℂ)) (ω / (2 * Real.pi)) =
      (Real.exp (-|ω|) : ℂ) * 𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi)) := by
  have hconv :
      (fun x : ℝ ↦ (bracketOp 2 ρ x : ℂ)) =
        (Complex.ofReal ∘ ρ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (Complex.ofReal ∘ cauchyKernel 2) := by
    ext x
    rw [bracketOp_def, MeasureTheory.convolution_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp [Function.comp_def]
    push_cast; ring
  have hF :
      𝓕 ((Complex.ofReal ∘ ρ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (Complex.ofReal ∘ cauchyKernel 2))
          (ω / (2 * Real.pi)) =
        𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi)) *
          𝓕 (fun x : ℝ ↦ (cauchyKernel 2 x : ℂ)) (ω / (2 * Real.pi)) :=
    Real.fourier_mul_convolution_eq hρ.ofReal (integrable_cauchyKernel_pos zero_lt_two)
      (ω / (2 * Real.pi))
  have hK2 := fourier_cauchyKernel_pos zero_lt_two ω
  rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul] at hK2
  refine (congrFun (congrArg 𝓕 hconv) (ω / (2 * Real.pi))).trans (hF.trans ?_)
  rw [hK2, mul_comm]

private theorem two_mul_cosh_mul_abs (a ω : ℝ) :
    2 * Real.cosh (a * ω) = Real.exp (a * |ω|) + Real.exp (-(a * |ω|)) := by
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, Real.cosh_eq]; ring
  · rw [abs_of_nonpos hω, ← Real.cosh_neg (a * ω), Real.cosh_eq]
    have hn : -(a * ω) = a * -ω := by ring
    rw [hn]; ring

/-- Fourier transform of the YSR I `|U⟩` boundary Cauchy-kernel difference. -/
theorem fourier_ysrI_u_boundary_kernels {δ : ℝ} (hδ : 1 / 2 < δ) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ ((cauchyKernel (2 * (δ + 1 / 2)) x -
        cauchyKernel (2 * (δ - 1 / 2)) x : ℝ) : ℂ)) (ω / (2 * Real.pi)) =
      (((1 - Real.exp |ω|) * Real.exp (-δ * |ω|) * Real.exp (-|ω| / 2) : ℝ) : ℂ) := by
  have ha1 : 0 < 2 * (δ + 1 / 2) := by linarith
  have ha2 : 0 < 2 * (δ - 1 / 2) := by linarith
  have hrew :
      (fun x : ℝ ↦ ((cauchyKernel (2 * (δ + 1 / 2)) x -
          cauchyKernel (2 * (δ - 1 / 2)) x : ℝ) : ℂ)) =
        fun x : ℝ ↦ (cauchyKernel (2 * (δ + 1 / 2)) x : ℂ) -
          (cauchyKernel (2 * (δ - 1 / 2)) x : ℂ) := by
    ext x; simp
  rw [hrew, fourier_sub_apply (integrable_cauchyKernel_pos ha1) (integrable_cauchyKernel_pos ha2),
    fourier_cauchyKernel_pos ha1 ω, fourier_cauchyKernel_pos ha2 ω, ← Complex.ofReal_sub]
  congr 1
  have e1 : -((2 * (δ + 1 / 2) / 2) * |ω|) = -δ * |ω| + (-|ω| / 2) := by ring
  have e2 : -((2 * (δ - 1 / 2) / 2) * |ω|) = |ω| + (-δ * |ω| + (-|ω| / 2)) := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add, Real.exp_add]; ring

/-- Fourier transform of the YSR `|B⟩` boundary Cauchy-kernel sum. -/
theorem fourier_ysr_b_boundary_kernels {δ : ℝ} (hδ₁ : 1 / 2 < δ) (hδ₂ : δ < 3 / 2) (ω : ℝ) :
    𝓕 (fun x : ℝ ↦ ((cauchyKernel (2 * (3 / 2 - δ)) x +
        cauchyKernel (2 * (δ - 1 / 2)) x : ℝ) : ℂ)) (ω / (2 * Real.pi)) =
      ((2 * Real.cosh ((δ - 1) * ω) * Real.exp (-|ω| / 2) : ℝ) : ℂ) := by
  have ha1 : 0 < 2 * (3 / 2 - δ) := by linarith
  have ha2 : 0 < 2 * (δ - 1 / 2) := by linarith
  have hrew :
      (fun x : ℝ ↦ ((cauchyKernel (2 * (3 / 2 - δ)) x +
          cauchyKernel (2 * (δ - 1 / 2)) x : ℝ) : ℂ)) =
        fun x : ℝ ↦ (cauchyKernel (2 * (3 / 2 - δ)) x : ℂ) +
          (cauchyKernel (2 * (δ - 1 / 2)) x : ℂ) := by
    ext x; simp
  rw [hrew, fourier_add_apply (integrable_cauchyKernel_pos ha1) (integrable_cauchyKernel_pos ha2),
    fourier_cauchyKernel_pos ha1 ω, fourier_cauchyKernel_pos ha2 ω, ← Complex.ofReal_add]
  congr 1
  have e1 : -((2 * (3 / 2 - δ) / 2) * |ω|) = (δ - 1) * |ω| + (-|ω| / 2) := by ring
  have e2 : -((2 * (δ - 1 / 2) / 2) * |ω|) = -((δ - 1) * |ω|) + (-|ω| / 2) := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add, two_mul_cosh_mul_abs (δ - 1) ω]; ring

private theorem exp_neg_half_abs_mul_exp_half_abs (ω : ℝ) :
    Real.exp (-|ω| / 2) * Real.exp (|ω| / 2) = 1 := by
  rw [← Real.exp_add, show -|ω| / 2 + |ω| / 2 = 0 by ring, Real.exp_zero]

private theorem one_add_exp_neg_abs_mul_inv_four_cosh (ω : ℝ) :
    (1 + Real.exp (-|ω|)) * (1 / (4 * Real.cosh (ω / 2))) = (1 / 2) * Real.exp (-|ω| / 2) := by
  have hcosh : Real.cosh (ω / 2) = (Real.exp (|ω| / 2) + Real.exp (-|ω| / 2)) / 2 := by
    have h := two_mul_cosh_mul_abs (1 / 2) ω
    rw [show (1 / 2 : ℝ) * ω = ω / 2 by ring, show (1 / 2 : ℝ) * |ω| = |ω| / 2 by ring,
      show -(|ω| / 2) = -|ω| / 2 by ring] at h
    linarith
  have he1 : Real.exp (|ω| / 2) * Real.exp (-|ω| / 2) = 1 := by
    rw [mul_comm, exp_neg_half_abs_mul_exp_half_abs]
  have he2 : Real.exp (-|ω| / 2) * Real.exp (-|ω| / 2) = Real.exp (-|ω|) := by
    rw [← Real.exp_add, show -|ω| / 2 + -|ω| / 2 = -|ω| by ring]
  have hpos : 0 < Real.cosh (ω / 2) := Real.cosh_pos _
  rw [mul_one_div, div_eq_iff (by positivity), hcosh]
  calc
    1 + Real.exp (-|ω|) = Real.exp (|ω| / 2) * Real.exp (-|ω| / 2) +
        Real.exp (-|ω| / 2) * Real.exp (-|ω| / 2) := by rw [he1, he2]
    _ = 1 / 2 * Real.exp (-|ω| / 2) *
        (4 * ((Real.exp (|ω| / 2) + Real.exp (-|ω| / 2)) / 2)) := by ring

/-- Exact Fourier-space integral equation satisfied by `fourierRhoKondo`. -/
theorem fourierRhoKondo_eq (N : ℕ) (b d ω : ℝ) :
    (1 + Real.exp (-|ω|)) * fourierRhoKondo N b d ω =
      (1 / 2) * (2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) +
        2 * Real.cos (d * ω) * Real.exp (-|ω| / 2) + Real.exp (-|ω| / 2) - 1) := by
  rw [fourierRhoKondo_def, ← mul_assoc, one_add_exp_neg_abs_mul_inv_four_cosh]
  linear_combination -(1 / 2) * exp_neg_half_abs_mul_exp_half_abs ω

/-- Doubled form of the Kondo Fourier-space integral equation (matching `2ρ + 2[2]ρ`). -/
theorem two_mul_fourierRhoKondo_eq (N : ℕ) (b d ω : ℝ) :
    2 * (1 + Real.exp (-|ω|)) * fourierRhoKondo N b d ω =
      2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) +
        2 * Real.cos (d * ω) * Real.exp (-|ω| / 2) + Real.exp (-|ω| / 2) - 1 := by
  rw [mul_assoc, fourierRhoKondo_eq]; ring

/-- The Kondo integral equation without the factor of `2` on the integral term fails for
`fourierRhoKondo`. -/
theorem literal_eqS8_fails_for_fourierRhoKondo (N : ℕ) (b d : ℝ) :
    (2 + Real.exp (-|(0 : ℝ)|)) * fourierRhoKondo N b d 0 ≠
      2 * (N : ℝ) * Real.cos (b * 0) * Real.exp (-|(0 : ℝ)| / 2) +
        2 * Real.cos (d * 0) * Real.exp (-|(0 : ℝ)| / 2) + Real.exp (-|(0 : ℝ)| / 2) - 1 := by
  rw [fourierRhoKondo_def]
  simp only [abs_zero, neg_zero, Real.exp_zero, mul_zero, Real.cos_zero, Real.cosh_zero, zero_div]
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Any integrable function satisfying the corrected Kondo integral equation in Fourier space
equals `fourierRhoKondo N b d ω` at frequency `ω / (2π)`. -/
theorem fourier_eq_fourierRhoKondo_of_integral_eq {N : ℕ} {b d : ℝ} {ρ : ℝ → ℝ}
    (hρ : Integrable ρ) (ω : ℝ)
    (heq : 2 * 𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi)) +
        2 * 𝓕 (fun x : ℝ ↦ (bracketOp 2 ρ x : ℂ)) (ω / (2 * Real.pi)) =
      (N : ℂ) * 𝓕 (fun x : ℝ ↦ ((cauchyKernel 1 (x - b) +
          cauchyKernel 1 (x + b) : ℝ) : ℂ)) (ω / (2 * Real.pi)) +
        𝓕 (fun x : ℝ ↦ ((cauchyKernel 1 (x - d) +
          cauchyKernel 1 (x + d) : ℝ) : ℂ)) (ω / (2 * Real.pi)) +
        𝓕 (fun x : ℝ ↦ (cauchyKernel 1 x : ℂ)) (ω / (2 * Real.pi)) - 1) :
    𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi)) = (fourierRhoKondo N b d ω : ℂ) := by
  rw [fourier_bracketOpTwo hρ ω, fourier_cauchyKernelOne_pair b ω,
    fourier_cauchyKernelOne_pair d ω, fourier_cauchyKernelOne ω] at heq
  have hfac : ((2 * (1 + Real.exp (-|ω|)) : ℝ) : ℂ) *
      𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi)) =
      ((2 * (1 + Real.exp (-|ω|)) : ℝ) : ℂ) * (fourierRhoKondo N b d ω : ℂ) := by
    have hsol := congrArg (Complex.ofReal : ℝ → ℂ) (two_mul_fourierRhoKondo_eq N b d ω)
    rw [← Complex.ofReal_mul]
    calc
      ((2 * (1 + Real.exp (-|ω|)) : ℝ) : ℂ) * 𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi))
        = 2 * 𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi)) +
            2 * ((Real.exp (-|ω|) : ℂ) * 𝓕 (fun x : ℝ ↦ (ρ x : ℂ)) (ω / (2 * Real.pi))) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_ofNat]
          ring
      _ = (N : ℂ) * ((2 * Real.cos (b * ω) * Real.exp (-|ω| / 2) : ℝ) : ℂ) +
            ((2 * Real.cos (d * ω) * Real.exp (-|ω| / 2) : ℝ) : ℂ) +
            (Real.exp (-|ω| / 2) : ℂ) - 1 := heq
      _ = ((2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) +
            2 * Real.cos (d * ω) * Real.exp (-|ω| / 2) + Real.exp (-|ω| / 2) - 1 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
            Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
          ring
      _ = ((2 * (1 + Real.exp (-|ω|)) * fourierRhoKondo N b d ω : ℝ) : ℂ) := hsol.symm
  have hne : ((2 * (1 + Real.exp (-|ω|)) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_left_cancel₀ hne hfac

/-- Exact Fourier-space integral equation satisfied by `fourierRhoU`. -/
theorem fourierRhoU_eq (N : ℕ) (b δ ω : ℝ) :
    (1 + Real.exp (-|ω|)) * fourierRhoU N b δ ω =
      (1 / 2) * (2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) +
        (Real.exp (-((δ + 1 / 2) * |ω|)) - Real.exp (-((δ - 1 / 2) * |ω|))) +
        Real.exp (-|ω| / 2) - 1) := by
  rw [fourierRhoU_def, ← mul_assoc, one_add_exp_neg_abs_mul_inv_four_cosh]
  have he1 : Real.exp (-|ω| / 2) * Real.exp (-δ * |ω|) = Real.exp (-((δ + 1 / 2) * |ω|)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-|ω| / 2) * (Real.exp |ω| * Real.exp (-δ * |ω|)) =
      Real.exp (-((δ - 1 / 2) * |ω|)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (1 / 2) * he1 - (1 / 2) * he2 -
    (1 / 2) * exp_neg_half_abs_mul_exp_half_abs ω

/-- Exact Fourier-space integral equation satisfied by `fourierRhoB`. -/
theorem fourierRhoB_eq (N : ℕ) (b δ ω : ℝ) :
    (1 + Real.exp (-|ω|)) * fourierRhoB N b δ ω =
      (1 / 2) * (2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) -
        (Real.exp (-((3 / 2 - δ) * |ω|)) + Real.exp (-((δ - 1 / 2) * |ω|))) +
        Real.exp (-|ω| / 2) - 1) := by
  rw [fourierRhoB_def, ← mul_assoc, one_add_exp_neg_abs_mul_inv_four_cosh]
  have he1 : Real.exp (-|ω| / 2) * Real.exp ((δ - 1) * |ω|) =
      Real.exp (-((3 / 2 - δ) * |ω|)) := by rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-|ω| / 2) * Real.exp (-((δ - 1) * |ω|)) =
      Real.exp (-((δ - 1 / 2) * |ω|)) := by rw [← Real.exp_add]; congr 1; ring
  rw [two_mul_cosh_mul_abs (δ - 1) ω]
  linear_combination -(1 / 2) * he1 - (1 / 2) * he2 -
    (1 / 2) * exp_neg_half_abs_mul_exp_half_abs ω

/-- Difference of Fourier-space root densities between `|B⟩` and `|U⟩`. -/
theorem fourierRhoB_sub_fourierRhoU (N : ℕ) (b δ ω : ℝ) :
    fourierRhoB N b δ ω - fourierRhoU N b δ ω =
      -(1 / (4 * Real.cosh (ω / 2))) * (Real.exp ((δ - 1) * |ω|) + Real.exp (-δ * |ω|)) := by
  rw [fourierRhoB_def, fourierRhoU_def, two_mul_cosh_mul_abs (δ - 1) ω]
  have he : Real.exp |ω| * Real.exp (-δ * |ω|) = Real.exp (-((δ - 1) * |ω|)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsub : (1 - Real.exp |ω|) * Real.exp (-δ * |ω|) =
      Real.exp (-δ * |ω|) - Real.exp |ω| * Real.exp (-δ * |ω|) := by ring
  rw [← mul_sub, hsub, he]; ring

/-- Exact Fourier-space integral equation satisfied by `fourierRhoUTilde`. -/
theorem fourierRhoUTilde_eq (N : ℕ) (b δ ω : ℝ) :
    (1 + Real.exp (-|ω|)) * fourierRhoUTilde N b δ ω =
      (1 / 2) * (2 * (N : ℝ) * Real.cos (b * ω) * Real.exp (-|ω| / 2) -
        Real.exp ((δ - 3) * |ω|) - Real.exp ((δ - 2) * |ω|) -
        2 * Real.exp (-δ * |ω|) + Real.exp (-|ω| / 2) - 1) := by
  rw [fourierRhoUTilde_def, ← mul_assoc, one_add_exp_neg_abs_mul_inv_four_cosh]
  have he1 : Real.exp (-|ω| / 2) * Real.exp ((δ - 5 / 2) * |ω|) = Real.exp ((δ - 3) * |ω|) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-|ω| / 2) * Real.exp ((δ - 3 / 2) * |ω|) = Real.exp ((δ - 2) * |ω|) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-|ω| / 2) * Real.exp (-((δ - 1 / 2) * |ω|)) = Real.exp (-δ * |ω|) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -(1 / 2) * he1 - (1 / 2) * he2 - he3 -
    (1 / 2) * exp_neg_half_abs_mul_exp_half_abs ω

/-! ### Zero-Mode Root Counts, Spin Projection, and Fermionic Parity -/

/-- Zero-mode Kondo root count `M_{|K⟩} = (N + 1) / 2`. -/
theorem fourierRhoKondo_zero (N : ℕ) (b d : ℝ) :
    fourierRhoKondo N b d 0 = ((N : ℝ) + 1) / 2 := by
  rw [fourierRhoKondo_def]
  simp only [mul_zero, Real.cos_zero, abs_zero, zero_div, Real.exp_zero, Real.cosh_zero]
  ring

/-- For odd `N`, the Kondo singlet root count `M = (N + 1) / 2` gives `S^z = 0`. -/
theorem totalSpinZ_kondo {N : ℕ} (hN : Odd N) :
    totalSpinZ N ((N + 1) / 2) = 0 := by
  rw [totalSpinZ_def]
  obtain ⟨k, rfl⟩ := hN
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  push_cast; ring

/-- Odd `N` has fermionic parity `-1`. -/
theorem fermionicParity_of_odd {N : ℕ} (hN : Odd N) :
    fermionicParity N = -1 := by
  rw [fermionicParity_def]; exact hN.neg_one_pow

/-- Even `N` has fermionic parity `1`. -/
theorem fermionicParity_of_even {N : ℕ} (hN : Even N) :
    fermionicParity N = 1 := by
  rw [fermionicParity_def]; exact hN.neg_one_pow

/-- Fermionic parity identity `𝒫 = (-1)^{|2 S^z - 1|}` for all `N, M : ℕ`. -/
theorem fermionicParity_eq_neg_one_pow_two_mul_totalSpinZ (N M : ℕ) :
    fermionicParity N = (-1 : ℤ) ^ (Int.natAbs (Int.floor (2 * totalSpinZ N M - 1))) := by
  rw [fermionicParity_def, totalSpinZ_def]
  have heq : 2 * (((N : ℝ) + 1) / 2 - (M : ℝ)) - 1 = (((N : ℤ) - 2 * (M : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [heq, Int.floor_intCast]
  rcases le_or_gt (2 * M) N with h | h
  · have hsub : (N : ℤ) - 2 * (M : ℤ) = ((N - 2 * M : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_natCast]
    conv_lhs => rw [(Nat.sub_add_cancel h).symm, pow_add, pow_mul]
    simp
  · have hsub : (N : ℤ) - 2 * (M : ℤ) = -((2 * M - N : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    have hsum : N + (2 * M - N) = 2 * M := by omega
    calc
      (-1 : ℤ) ^ N
        = (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (2 * M - N) * (-1 : ℤ) ^ (2 * M - N)) := by
          rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = (-1 : ℤ) ^ (N + (2 * M - N)) * (-1 : ℤ) ^ (2 * M - N) := by
          rw [← mul_assoc, ← pow_add]
      _ = (-1 : ℤ) ^ (2 * M) * (-1 : ℤ) ^ (2 * M - N) := by rw [hsum]
      _ = (-1 : ℤ) ^ (2 * M - N) := by rw [pow_mul]; simp

/-- Zero-mode unscreened doublet root count `M_{|U⟩} = N / 2`. -/
theorem fourierRhoU_zero (N : ℕ) (b δ : ℝ) :
    fourierRhoU N b δ 0 = (N : ℝ) / 2 := by
  rw [fourierRhoU_def]
  simp only [mul_zero, Real.cos_zero, abs_zero, zero_div, Real.exp_zero, Real.cosh_zero]
  ring

/-- For even `N`, the doublet root count `M = N / 2` gives `S^z = 1 / 2`. -/
theorem totalSpinZ_u {N : ℕ} (hN : Even N) :
    totalSpinZ N (N / 2) = 1 / 2 := by
  rw [totalSpinZ_def]
  obtain ⟨k, rfl⟩ := hN
  rw [show (k + k) / 2 = k by omega]
  push_cast; ring

/-- Zero-mode continuous root count of `|B⟩` is `(N - 1) / 2`. -/
theorem fourierRhoB_zero (N : ℕ) (b δ : ℝ) :
    fourierRhoB N b δ 0 = ((N : ℝ) - 1) / 2 := by
  rw [fourierRhoB_def]
  simp only [mul_zero, Real.cos_zero, abs_zero, zero_div, Real.exp_zero, Real.cosh_zero]
  ring

/-- Including the boundary root `λ_δ`, the total root count of `|B⟩` is `(N + 1) / 2`. -/
theorem one_add_fourierRhoB_zero (N : ℕ) (b δ : ℝ) :
    1 + fourierRhoB N b δ 0 = ((N : ℝ) + 1) / 2 := by
  rw [fourierRhoB_zero]; ring

/-- Zero-mode continuous root count of `|Ũ⟩` is `(N - 2) / 2`. -/
theorem fourierRhoUTilde_zero (N : ℕ) (b δ : ℝ) :
    fourierRhoUTilde N b δ 0 = ((N : ℝ) - 2) / 2 := by
  rw [fourierRhoUTilde_def]
  simp only [abs_zero, mul_zero, neg_zero, zero_div, Real.cos_zero, Real.exp_zero, Real.cosh_zero]
  ring

/-- Including the two boundary roots, the total root count of `|Ũ⟩` is `(N + 2) / 2`. -/
theorem two_add_fourierRhoUTilde_zero (N : ℕ) (b δ : ℝ) :
    2 + fourierRhoUTilde N b δ 0 = ((N : ℝ) + 2) / 2 := by
  rw [fourierRhoUTilde_zero]; ring

/-- The total root count of `|Ũ⟩` strictly exceeds `(N + 1) / 2`, so holes must be added. -/
theorem half_add_one_lt_two_add_fourierRhoUTilde_zero (N : ℕ) (b δ : ℝ) :
    ((N : ℝ) + 1) / 2 < 2 + fourierRhoUTilde N b δ 0 := by
  rw [two_add_fourierRhoUTilde_zero]; linarith

/-! ### Two-Hole Spinon Dispersion Limit and YSR Bound-State Energies -/

private theorem tendsto_inv_sinh_pi_mul {ι : Type*} {F : Filter ι} {b : ι → ℝ}
    (hb : Tendsto b F atTop) :
    Tendsto (fun i ↦ 1 / Real.sinh (Real.pi * b i)) F (𝓝 0) ∧
      ∀ᶠ i in F, 0 < 1 / Real.sinh (Real.pi * b i) := by
  have hpi : Tendsto (fun i ↦ Real.pi * b i) F atTop := hb.const_mul_atTop Real.pi_pos
  have hsinh : Tendsto (fun i ↦ Real.sinh (Real.pi * b i)) F atTop := by
    rw [tendsto_atTop]
    intro M
    have hexp := (Real.tendsto_exp_atTop.comp hpi).eventually_ge_atTop (2 * M + 1)
    have hnonneg := hpi.eventually_ge_atTop 0
    filter_upwards [hexp, hnonneg] with i hi1 hi0
    dsimp only [Function.comp_def] at hi1
    have hle1 : Real.exp (-(Real.pi * b i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.sinh_eq]
    linarith
  refine ⟨tendsto_const_nhds.div_atTop hsinh, ?_⟩
  filter_upwards [hsinh.eventually_gt_atTop 0] with i hi
  exact div_pos one_pos hi

private theorem tendsto_arctan_div_nhds_zero :
    Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hslope : Tendsto (slope Real.arctan 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
  simp [slope_def_field, Real.arctan_zero, sub_zero]

private theorem tendsto_sinh_div_nhds_zero :
    Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.sinh 1 0 := by
    simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
  simp [slope_def_field, Real.sinh_zero, sub_zero]

/-- Equivalence between `massGapSinh → m` and `massGapAtan → m` in the scaling limit `b → ∞`. -/
theorem tendsto_massGapAtan_of_tendsto_massGapSinh {ι : Type*} {F : Filter ι} {D b : ι → ℝ}
    {m : ℝ} (hb : Tendsto b F atTop)
    (hm : Tendsto (fun i ↦ massGapSinh (D i) (b i)) F (𝓝 m)) :
    Tendsto (fun i ↦ massGapAtan (D i) (b i)) F (𝓝 m) := by
  obtain ⟨hu0, hupos⟩ := tendsto_inv_sinh_pi_mul hb
  have hu_nhds : Tendsto (fun i ↦ 1 / Real.sinh (Real.pi * b i)) F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, hupos.mono fun i hi ↦ hi.ne'⟩
  have hatan := tendsto_arctan_div_nhds_zero.comp hu_nhds
  have hsinh := tendsto_sinh_div_nhds_zero.comp hu_nhds
  have hratio : Tendsto (fun i ↦ Real.arctan (1 / Real.sinh (Real.pi * b i)) /
      Real.sinh (1 / Real.sinh (Real.pi * b i))) F (𝓝 1) := by
    have hq := hatan.div hsinh one_ne_zero
    rw [div_one] at hq
    refine hq.congr' (hupos.mono fun i hi ↦ ?_)
    simp only [Pi.div_apply, Function.comp_def]
    have hune : 1 / Real.sinh (Real.pi * b i) ≠ 0 := hi.ne'
    have hsne : Real.sinh (Real.pi * b i) ≠ 0 := (one_div_pos.mp hi).ne'
    field_simp [hune, hsne]
  have hprod := hm.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' (hupos.mono fun i hi ↦ ?_)
  dsimp only
  rw [massGapAtan_def, massGapSinh_def]
  have hsne : Real.sinh (1 / Real.sinh (Real.pi * b i)) ≠ 0 := (Real.sinh_pos_iff.mpr hi).ne'
  field_simp [hsne]

/-- Converse scaling equivalence: `massGapAtan → m` implies `massGapSinh → m` as `b → ∞`. -/
theorem tendsto_massGapSinh_of_tendsto_massGapAtan {ι : Type*} {F : Filter ι} {D b : ι → ℝ}
    {m : ℝ} (hb : Tendsto b F atTop)
    (hm : Tendsto (fun i ↦ massGapAtan (D i) (b i)) F (𝓝 m)) :
    Tendsto (fun i ↦ massGapSinh (D i) (b i)) F (𝓝 m) := by
  obtain ⟨hu0, hupos⟩ := tendsto_inv_sinh_pi_mul hb
  have hu_nhds : Tendsto (fun i ↦ 1 / Real.sinh (Real.pi * b i)) F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, hupos.mono fun i hi ↦ hi.ne'⟩
  have hatan := tendsto_arctan_div_nhds_zero.comp hu_nhds
  have hsinh := tendsto_sinh_div_nhds_zero.comp hu_nhds
  have hratio : Tendsto (fun i ↦ Real.sinh (1 / Real.sinh (Real.pi * b i)) /
      Real.arctan (1 / Real.sinh (Real.pi * b i))) F (𝓝 1) := by
    have hq := hsinh.div hatan one_ne_zero
    rw [div_one] at hq
    refine hq.congr' (hupos.mono fun i hi ↦ ?_)
    simp only [Pi.div_apply, Function.comp_def]
    have hune : 1 / Real.sinh (Real.pi * b i) ≠ 0 := hi.ne'
    have hsne : Real.sinh (Real.pi * b i) ≠ 0 := (one_div_pos.mp hi).ne'
    field_simp [hune, hsne]
  have hprod := hm.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' (hupos.mono fun i hi ↦ ?_)
  dsimp only
  rw [massGapAtan_def, massGapSinh_def]
  have hane : Real.arctan (1 / Real.sinh (Real.pi * b i)) ≠ 0 := (Real.arctan_pos.mpr hi).ne'
  field_simp [hane]

/-- When `m > 0` and `b → ∞`, keeping `massGapAtan D b → m` forces the cutoff `D → ∞`. -/
theorem tendsto_cutoff_atTop_of_tendsto_massGapAtan {ι : Type*} {F : Filter ι} {D b : ι → ℝ}
    {m : ℝ} (hm_pos : 0 < m) (hb : Tendsto b F atTop)
    (hm : Tendsto (fun i ↦ massGapAtan (D i) (b i)) F (𝓝 m)) :
    Tendsto D F atTop := by
  obtain ⟨hu0, hupos⟩ := tendsto_inv_sinh_pi_mul hb
  have hat : Tendsto (fun i ↦ Real.arctan (1 / Real.sinh (Real.pi * b i))) F (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [Function.comp_def, Real.arctan_zero] using
         Real.continuous_arctan.continuousAt.tendsto.comp hu0,
       hupos.mono fun i hi ↦ Real.arctan_pos.mpr hi⟩
  have hmul := hm.pos_mul_atTop hm_pos (tendsto_inv_nhdsGT_zero.comp hat)
  refine hmul.congr' (hupos.mono fun i hi ↦ ?_)
  simp only [Function.comp_def, massGapAtan_def]
  have hane : Real.arctan (1 / Real.sinh (Real.pi * b i)) ≠ 0 := (Real.arctan_pos.mpr hi).ne'
  field_simp [hane]

private theorem tendsto_single_hole_energy {ι : Type*} {F : Filter ι} {D b : ι → ℝ} {m : ℝ}
    (hb : Tendsto b F atTop) (hm : Tendsto (fun i ↦ massGapAtan (D i) (b i)) F (𝓝 m))
    (θ : ℝ) :
    Tendsto (fun i ↦ D i * Real.arctan (Real.cosh (Real.pi * θ) / Real.sinh (Real.pi * b i)))
      F (𝓝 (m * Real.cosh (Real.pi * θ))) := by
  obtain ⟨hu0, hupos⟩ := tendsto_inv_sinh_pi_mul hb
  have hcosh_pos : 0 < Real.cosh (Real.pi * θ) := Real.cosh_pos _
  have hu_nhds : Tendsto (fun i ↦ 1 / Real.sinh (Real.pi * b i)) F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, hupos.mono fun i hi ↦ hi.ne'⟩
  have hcu_nhds : Tendsto (fun i ↦ Real.cosh (Real.pi * θ) *
      (1 / Real.sinh (Real.pi * b i))) F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hu0.const_mul (Real.cosh (Real.pi * θ)),
       hupos.mono fun i hi ↦ (mul_pos hcosh_pos hi).ne'⟩
  have hnum := tendsto_arctan_div_nhds_zero.comp hcu_nhds
  have hden := tendsto_arctan_div_nhds_zero.comp hu_nhds
  have hratio : Tendsto
      (fun i ↦ Real.arctan (Real.cosh (Real.pi * θ) / Real.sinh (Real.pi * b i)) /
        Real.arctan (1 / Real.sinh (Real.pi * b i))) F (𝓝 (Real.cosh (Real.pi * θ))) := by
    have hq := (hnum.div hden one_ne_zero).const_mul (Real.cosh (Real.pi * θ))
    rw [div_one, mul_one] at hq
    refine hq.congr' (hupos.mono fun i hi ↦ ?_)
    simp only [Pi.div_apply, Function.comp_def]
    have hune : 1 / Real.sinh (Real.pi * b i) ≠ 0 := hi.ne'
    have hsne : Real.sinh (Real.pi * b i) ≠ 0 := (one_div_pos.mp hi).ne'
    have hcne : Real.cosh (Real.pi * θ) ≠ 0 := hcosh_pos.ne'
    rw [show Real.cosh (Real.pi * θ) * (1 / Real.sinh (Real.pi * b i)) =
      Real.cosh (Real.pi * θ) / Real.sinh (Real.pi * b i) by ring]
    field_simp [hune, hsne, hcne]
  have hprod := hm.mul hratio
  refine hprod.congr' (hupos.mono fun i hi ↦ ?_)
  dsimp only
  rw [massGapAtan_def]
  have hane : Real.arctan (1 / Real.sinh (Real.pi * b i)) ≠ 0 := (Real.arctan_pos.mpr hi).ne'
  field_simp [hane]

/-- Double-scaling limit `twoHoleEnergy → spinonDispersion` holding `massGapAtan → m`. -/
theorem tendsto_twoHoleEnergy {ι : Type*} {F : Filter ι} {D b : ι → ℝ} {m : ℝ}
    (hb : Tendsto b F atTop) (hm : Tendsto (fun i ↦ massGapAtan (D i) (b i)) F (𝓝 m))
    (θ₁ θ₂ : ℝ) :
    Tendsto (fun i ↦ twoHoleEnergy (D i) (b i) θ₁ θ₂) F (𝓝 (spinonDispersion m θ₁ θ₂)) := by
  have hsum := (tendsto_single_hole_energy hb hm θ₁).add (tendsto_single_hole_energy hb hm θ₂)
  refine hsum.congr (fun i ↦ ?_) |>.trans ?_
  · rw [twoHoleEnergy_def]; ring
  · rw [spinonDispersion_def]

/-- Double-scaling limit `twoHoleEnergy → spinonDispersion` holding `massGapSinh → m`. -/
theorem tendsto_twoHoleEnergy_of_massGapSinh {ι : Type*} {F : Filter ι} {D b : ι → ℝ} {m : ℝ}
    (hb : Tendsto b F atTop) (hm : Tendsto (fun i ↦ massGapSinh (D i) (b i)) F (𝓝 m))
    (θ₁ θ₂ : ℝ) :
    Tendsto (fun i ↦ twoHoleEnergy (D i) (b i) θ₁ θ₂) F (𝓝 (spinonDispersion m θ₁ θ₂)) :=
  tendsto_twoHoleEnergy hb (tendsto_massGapAtan_of_tendsto_massGapSinh hb hm) θ₁ θ₂

/-- The two-spinon excitation energy is gapped below by `2m` when `m ≥ 0`. -/
theorem spinonDispersion_ge_two_mul {m : ℝ} (hm : 0 ≤ m) (θ₁ θ₂ : ℝ) :
    2 * m ≤ spinonDispersion m θ₁ θ₂ := by
  rw [spinonDispersion_def]
  have h1 : 1 ≤ Real.cosh (Real.pi * θ₁) := Real.one_le_cosh _
  have h2 : 1 ≤ Real.cosh (Real.pi * θ₂) := Real.one_le_cosh _
  nlinarith

/-- The two-spinon excitation energy is strictly positive when `m > 0`. -/
theorem spinonDispersion_pos {m : ℝ} (hm : 0 < m) (θ₁ θ₂ : ℝ) :
    0 < spinonDispersion m θ₁ θ₂ := by
  linarith [spinonDispersion_ge_two_mul hm.le θ₁ θ₂]

/-- In YSR phase I (`1/2 < δ < 1`), the bound-state energy `E_δ = -m sin(πδ)` is negative. -/
theorem ysrEnergy_neg_of_ysrI {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ) :
    ysrEnergy m δ < 0 := by
  rw [isYSRIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  nlinarith

/-- In YSR phase I (`1/2 < δ < 1`), the bound state lies inside the gap: `-m < E_δ`. -/
theorem neg_lt_ysrEnergy_of_ysrI {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ) :
    -m < ysrEnergy m δ := by
  rw [isYSRIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : Real.sin (Real.pi * δ) = Real.cos (Real.pi * (δ - 1 / 2)) := by
    rw [show Real.pi * δ = Real.pi * (δ - 1 / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have hcos_lt : Real.cos (Real.pi * (δ - 1 / 2)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  rw [Real.cos_zero] at hcos_lt
  nlinarith

/-- On YSR phase I (`1/2 < δ < 1`), `|ysrEnergy m δ| = m * sin (π δ)` for `m ≥ 0`. -/
theorem abs_ysrEnergy_of_ysrI {m δ : ℝ} (hm : 0 ≤ m) (hδ : IsYSRIPhase δ) :
    |ysrEnergy m δ| = m * Real.sin (Real.pi * δ) := by
  rw [isYSRIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : 0 ≤ Real.sin (Real.pi * δ) :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).le
  rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hm hsin)]

/-- At the parity-changing transition `δ = 1`, `ysrEnergy m 1 = 0`. -/
theorem ysrEnergy_one (m : ℝ) : ysrEnergy m 1 = 0 := by
  rw [ysrEnergy_def, mul_one, Real.sin_pi, mul_zero]

/-- In YSR phase II (`1 < δ < 3/2`), the bound-state energy `E_δ = -m sin(πδ)` is positive. -/
theorem ysrEnergy_pos_of_ysrII {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    0 < ysrEnergy m δ := by
  rw [isYSRIIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (δ - 1)) := by
    rw [show Real.pi * δ = Real.pi * (δ - 1) + Real.pi by ring, Real.sin_add_pi]
  have hpos : 0 < Real.sin (Real.pi * (δ - 1)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [hsin]; nlinarith

/-- In YSR phase II (`1 < δ < 3/2`), the bound state lies inside the gap: `E_δ < m`. -/
theorem ysrEnergy_lt_of_ysrII {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    ysrEnergy m δ < m := by
  rw [isYSRIIPhase_iff] at hδ
  rw [ysrEnergy_def]
  have hsin : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (δ - 1)) := by
    rw [show Real.pi * δ = Real.pi * (δ - 1) + Real.pi by ring, Real.sin_add_pi]
  have hlt1 : Real.sin (Real.pi * (δ - 1)) < Real.sin (Real.pi / 2) :=
    Real.strictMonoOn_sin ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], le_rfl⟩ (by nlinarith [Real.pi_pos])
  rw [Real.sin_pi_div_two] at hlt1
  rw [hsin]; nlinarith

/-- Fixed odd-`N` YSR I energy difference `m + |E_δ| = m(1 + sin(πδ)) > m`. -/
theorem fixedN_energy_gap_ysrI {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIPhase δ) :
    m + |ysrEnergy m δ| = m * (1 + Real.sin (Real.pi * δ)) ∧ m < m + |ysrEnergy m δ| := by
  have habs := abs_ysrEnergy_of_ysrI hm.le hδ
  have hpos : 0 < |ysrEnergy m δ| := abs_pos.mpr (ysrEnergy_neg_of_ysrI hm hδ).ne
  refine ⟨by rw [habs]; ring, by linarith⟩

/-- Fixed odd-`N` YSR II energy difference `m - E_δ = m(1 + sin(πδ)) > 0`. -/
theorem fixedN_energy_gap_ysrII {m δ : ℝ} (hm : 0 < m) (hδ : IsYSRIIPhase δ) :
    m - ysrEnergy m δ = m * (1 + Real.sin (Real.pi * δ)) ∧ 0 < m - ysrEnergy m δ := by
  have hlt := ysrEnergy_lt_of_ysrII hm hδ
  refine ⟨by rw [ysrEnergy_def]; ring, by linarith⟩

/-- Counterexample showing literal `m + m cos(πδ) > 1` fails at `m = 1, δ = 3/4`. -/
theorem literal_eqS_fixedN_gap_counterexample :
    ¬ ((1 : ℝ) + 1 * Real.cos (Real.pi * (3 / 4)) > 1) := by
  have hcos : Real.cos (Real.pi * (3 / 4 : ℝ)) = -Real.sin (Real.pi / 4) := by
    rw [show Real.pi * (3 / 4 : ℝ) = Real.pi / 4 + Real.pi / 2 by ring, Real.cos_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hcos, Real.sin_pi_div_four]
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  linarith

end Papers.arxiv_2508_19330

end

end
