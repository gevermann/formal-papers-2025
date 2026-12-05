module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, "Undecidability of Polynomial
   Inequalities in Subset Densities and Additive Energies", arXiv:2505.07378 (v1),
   https://arxiv.org/abs/2505.07378, DOI: https://doi.org/10.1016/j.tcs.2026.115911. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.FourierEnergyBound
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Energy-Region Calculus and Polynomial Penalty Equivalence for Theorem 2

Formalization of the Fourier-analytic additive-energy bounds of Section 3.1 and the real-analytic,
calculus, and finite-abelian-group region-equivalence steps of Section 3.2 of Yaqiao Li,
*Undecidability of Polynomial Inequalities in Subset Densities and Additive Energies*
(`arXiv:2505.07378v1`). All declarations in this module are proved unconditionally under standard
Lean axioms.

## Main declarations

* `sum_norm_subsetFourierCoeff_sq`, `norm_subsetFourierCoeff_sq_le_subsetDensity_sq`,
  `sum_norm_subsetFourierCoeff_pow_four`, `normAddEnergy_le_subsetDensity_cube_sub_fract`,
  `normAddEnergy_le_fractionalEnergyBound`, `normAddEnergy_le_subsetDensity_cube`,
  `intFract_inv_subsetDensity_eq_zero_of_card_dvd`,
  `fractionalEnergyBound_subsetDensity_eq_cube_of_card_dvd`, `normAddEnergy_le_cube_of_card_dvd`,
  `normAddEnergy_singleton_zero_zmod_eq_fractionalEnergyBound`: Section 3.1 Fourier-analytic
  additive-energy identities, Lemma 5, divisibility
  specialization `|A| ∣ |G|`, and tightness at `{0} ⊆ ZMod n`.
* `unitReciprocalSet`, `energyGap`, `energyRegion`,
  `subsetDensity_normAddEnergy_mem_energyRegion`,
  `pair_cube_mem_energyRegion_of_mem_unitReciprocalSet`,
  `exists_mem_energyRegion_nontrivial`: the unit-reciprocal set
  `S = {1 / n : n ≥ 1} ⊆ (0, 1]`, the nonnegative energy gap `δ(α) = α ^ 3 - h(α)` on `[0, 1]`,
  the hypograph region `R = {(α, β) ∈ [0, 1]² : β ≤ h(α)}`, and its
  non-degenerate interior witness `(2 / 3, 2 / 9) ∈ R`.
* `energyGapQuartic`, `energyGapQuarticDeriv1`, `energyGapQuarticDeriv2`,
  `energyGap_eq_energyGapQuartic_of_mem_Icc`, `one_div_twenty_le_energyGapQuarticDeriv1_two`,
  `one_div_twenty_le_energyGapQuarticDeriv1_one`, `energyGapQuarticDeriv2_two_le_neg_half`,
  `energyGapQuarticDeriv2_one_le_neg_half`, `energyGapQuarticDeriv2_le_neg_half_of_three_le`: exact
  quartic representation of `δ(α)` on each interval `I_t = [1 / (t + 1), 1 / t]` and first- and
  second-derivative bounds reducing univariate minimization to `S ∪ {0}`.
* `energyDerivWeight`, `energyPenaltyConst`, `energyReductionPolyWith`, `energyReductionPoly`,
  `forall_unitReciprocalSet_nonneg_iff_energyRegion_of_le`,
  `forall_unitReciprocalSet_nonneg_iff_energyRegion`,
  `forall_energyRegion_nonneg_iff_subsetDensity_normAddEnergy`,
  `forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy_of_le`,
  `forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy`,
  `forall_subsetDensity_normAddEnergy_nonneg_iff_univ`: subadditive derivative-weight
  functional, explicit positive integer penalty `M(p)`, penalized polynomial
  `q(x, y) = p(x) + M ∑_i (x_i ^ 3 - y_i)`, the full three-way equivalence between `p ≥ 0` on
  `S^k`, `q ≥ 0` on `R^k`, and `q(α(A), e(A)) ≥ 0` over all finite abelian groups, and universe
  invariance across `Type u`.

## Source correspondence

Corresponds to Sections 3.1 and 3.2 of
`main.tex` (`arXiv:2505.07378v1`),
in `namespace Papers.arxiv_2505_07378`:

* `eqn:sum-of-Fourier-term`: `sum_norm_subsetFourierCoeff_sq`
* `eqn:Fourier-term-bound`: `norm_subsetFourierCoeff_sq_le_subsetDensity_sq`
* `eqn:addenergy-A`: `sum_norm_subsetFourierCoeff_pow_four`
* `lem:addenergy-upperbound`, `eqn:addenergy-upperbound`:
  `normAddEnergy_le_subsetDensity_cube_sub_fract`, `normAddEnergy_le_fractionalEnergyBound`,
  `normAddEnergy_le_subsetDensity_cube`, `intFract_inv_subsetDensity_eq_zero_of_card_dvd`,
  `fractionalEnergyBound_subsetDensity_eq_cube_of_card_dvd`, `normAddEnergy_le_cube_of_card_dvd`,
  `normAddEnergy_singleton_zero_zmod_eq_fractionalEnergyBound`
* `eq:R_for_Thm2`: `unitReciprocalSet`, `energyGap`, `energyRegion`,
  `subsetDensity_normAddEnergy_mem_energyRegion`,
  `pair_cube_mem_energyRegion_of_mem_unitReciprocalSet`,
  `exists_mem_energyRegion_nontrivial`
* `sec:Pfdetail_Thm2`: `energyGapQuartic`, `energyGapQuarticDeriv1`, `energyGapQuarticDeriv2`,
  `energyGap_eq_energyGapQuartic_of_mem_Icc`, `one_div_twenty_le_energyGapQuarticDeriv1_two`,
  `one_div_twenty_le_energyGapQuarticDeriv1_one`, `energyGapQuarticDeriv2_two_le_neg_half`,
  `energyGapQuarticDeriv2_one_le_neg_half`, `energyGapQuarticDeriv2_le_neg_half_of_three_le`,
  `energyDerivWeight`, `energyPenaltyConst`, `energyReductionPolyWith`, `energyReductionPoly`,
  `forall_unitReciprocalSet_nonneg_iff_energyRegion_of_le`,
  `forall_unitReciprocalSet_nonneg_iff_energyRegion`,
  `forall_energyRegion_nonneg_iff_subsetDensity_normAddEnergy`,
  `forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy_of_le`,
  `forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy`,
  `forall_subsetDensity_normAddEnergy_nonneg_iff_univ`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_07378

open scoped BigOperators Topology

section FourierAndLemma5

open scoped Finset

/-- Parseval's identity for normalized Fourier coefficients of `A : Finset G`
(`main.tex`). -/
theorem sum_norm_subsetFourierCoeff_sq {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖A.subsetFourierCoeff ψ‖ ^ 2 = A.subsetDensity :=
  Finset.sum_norm_subsetFourierCoeff_sq A

/-- Pointwise Fourier coefficient bound `‖A.subsetFourierCoeff ψ‖ ^ 2 ≤ A.subsetDensity ^ 2`
(`main.tex`). -/
theorem norm_subsetFourierCoeff_sq_le_subsetDensity_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    ‖A.subsetFourierCoeff ψ‖ ^ 2 ≤ A.subsetDensity ^ 2 :=
  Finset.norm_subsetFourierCoeff_sq_le_subsetDensity_sq A ψ

/-- Fourth-moment Fourier identity for normalized additive energy
(`main.tex`). -/
theorem sum_norm_subsetFourierCoeff_pow_four {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖A.subsetFourierCoeff ψ‖ ^ 4 = A.normAddEnergy :=
  Finset.sum_norm_subsetFourierCoeff_pow_four A

/-- Fractional additive-energy upper bound for nonempty subsets `A : Finset G`
(`main.tex`, `\label{lem:addenergy-upperbound}` and `\label{eqn:addenergy-upperbound}`). -/
theorem normAddEnergy_le_subsetDensity_cube_sub_fract {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) :
    A.normAddEnergy ≤
      A.subsetDensity ^ 3 -
        A.subsetDensity ^ 4 *
          (Int.fract (1 / A.subsetDensity) - Int.fract (1 / A.subsetDensity) ^ 2) :=
  Finset.normAddEnergy_le_subsetDensity_cube_sub_fract hA

/-- Unconditional piecewise-defined fractional additive-energy upper bound for any `A : Finset G`
(`main.tex`). -/
theorem normAddEnergy_le_fractionalEnergyBound {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    A.normAddEnergy ≤ Finset.fractionalEnergyBound A.subsetDensity :=
  Finset.normAddEnergy_le_fractionalEnergyBound A

/-- Global cubic additive-energy upper bound `A.normAddEnergy ≤ A.subsetDensity ^ 3`
(`main.tex`). -/
theorem normAddEnergy_le_subsetDensity_cube {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    A.normAddEnergy ≤ A.subsetDensity ^ 3 :=
  Finset.normAddEnergy_le_subsetDensity_cube A

/-- When `#A ∣ Fintype.card G`, `1 / A.subsetDensity` is a positive integer, so its fractional part
vanishes (`main.tex`, line 512). -/
theorem intFract_inv_subsetDensity_eq_zero_of_card_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hdvd : #A ∣ Fintype.card G) :
    Int.fract (1 / A.subsetDensity) = 0 := by
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hA_ne : #A ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    omega
  rcases hdvd with ⟨m, hm⟩
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, mul_zero] at hm
    omega
  have hinv : 1 / A.subsetDensity = (m : ℝ) := by
    rw [Finset.subsetDensity_def, one_div_div, hm, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hA_ne)]
  rw [hinv, Int.fract_natCast]

/-- When `#A ∣ Fintype.card G`, `Finset.fractionalEnergyBound A.subsetDensity = A.subsetDensity ^ 3`
(`main.tex`, line 512). -/
theorem fractionalEnergyBound_subsetDensity_eq_cube_of_card_dvd {G : Type*} [AddCommGroup G]
    [Fintype G] {A : Finset G} (hdvd : #A ∣ Fintype.card G) :
    Finset.fractionalEnergyBound A.subsetDensity = A.subsetDensity ^ 3 := by
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hA_pos : 0 < #A := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    omega
  have hpos : 0 < A.subsetDensity := Finset.subsetDensity_pos_iff.mpr (Finset.card_pos.mp hA_pos)
  rw [Finset.fractionalEnergyBound_of_mem_Ioc ⟨hpos, A.subsetDensity_le_one⟩,
    intFract_inv_subsetDensity_eq_zero_of_card_dvd hdvd]
  ring

/-- Divisibility specialization of Lemma 5: when `#A ∣ Fintype.card G`,
`A.normAddEnergy ≤ A.subsetDensity ^ 3` (`main.tex`). -/
theorem normAddEnergy_le_cube_of_card_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hdvd : #A ∣ Fintype.card G) :
    A.normAddEnergy ≤ A.subsetDensity ^ 3 := by
  calc A.normAddEnergy
    _ ≤ Finset.fractionalEnergyBound A.subsetDensity :=
        normAddEnergy_le_fractionalEnergyBound A
    _ = A.subsetDensity ^ 3 :=
        fractionalEnergyBound_subsetDensity_eq_cube_of_card_dvd hdvd

/-- Tightness remark for Lemma 5: `A = {0} ⊆ ZMod n` achieves `Finset.fractionalEnergyBound`
with equality (`main.tex`, line 540). -/
theorem normAddEnergy_singleton_zero_zmod_eq_fractionalEnergyBound (n : ℕ) [NeZero n] :
    ({0} : Finset (ZMod n)).normAddEnergy =
      Finset.fractionalEnergyBound ({0} : Finset (ZMod n)).subsetDensity :=
  Finset.normAddEnergy_singleton_zero_zmod_eq_fractionalEnergyBound n

end FourierAndLemma5

/-! ### Unit Reciprocal Set, Energy Gap, and Hypograph Region -/

/-- The set `S = {1 / n : n ∈ ℕ, 1 ≤ n} ⊆ (0, 1]` of unit reciprocals (`main.tex` line 559). -/
def unitReciprocalSet : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}

/-- Definitional unfolding of `unitReciprocalSet`. -/
theorem unitReciprocalSet_def :
    unitReciprocalSet = {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)} := rfl

@[simp, grind =]
theorem mem_unitReciprocalSet_iff {x : ℝ} :
    x ∈ unitReciprocalSet ↔ ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) := Iff.rfl

/-- For every `1 ≤ n`, `1 / (n : ℝ)` belongs to `unitReciprocalSet`. -/
theorem one_div_natCast_mem_unitReciprocalSet {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ∈ unitReciprocalSet := ⟨n, hn, rfl⟩

/-- `1` belongs to `unitReciprocalSet` (`n = 1`). -/
theorem one_mem_unitReciprocalSet : (1 : ℝ) ∈ unitReciprocalSet := ⟨1, le_rfl, by norm_num⟩

/-- Every element of `unitReciprocalSet` lies in `(0, 1]`. -/
theorem unitReciprocalSet_subset_Ioc : unitReciprocalSet ⊆ Set.Ioc 0 1 := by
  rintro _ ⟨n, hn, rfl⟩; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) hn0.le⟩

/-- Energy gap `δ(α) = α ^ 3 - Finset.fractionalEnergyBound α` on `[0, 1]`
(`main.tex` lines 592–599). -/
noncomputable def energyGap (α : ℝ) : ℝ :=
  if α ∈ Set.Icc 0 1 then α ^ 3 - Finset.fractionalEnergyBound α else 0

/-- Definitional unfolding of `energyGap`. -/
theorem energyGap_def (α : ℝ) :
    energyGap α = if α ∈ Set.Icc 0 1 then α ^ 3 - Finset.fractionalEnergyBound α else 0 := rfl

@[simp, grind =] theorem energyGap_zero : energyGap 0 = 0 := by simp [energyGap]

@[simp, grind =] theorem energyGap_one : energyGap 1 = 0 := by simp [energyGap]

/-- Formula for `energyGap` on `[0, 1]`. -/
theorem energyGap_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    energyGap α = α ^ 3 - Finset.fractionalEnergyBound α := by simp [energyGap, hα]

/-- `energyGap` is nonnegative everywhere on `ℝ`. -/
theorem energyGap_nonneg (α : ℝ) : 0 ≤ energyGap α := by
  by_cases hα : α ∈ Set.Icc 0 1
  · rw [energyGap_of_mem_Icc hα]; exact sub_nonneg.mpr (Finset.fractionalEnergyBound_le_cube hα.1)
  · simp [energyGap, hα]

/-- `energyGap` vanishes at every unit reciprocal `1 / n ∈ S`. -/
theorem energyGap_eq_zero_of_mem_unitReciprocalSet {α : ℝ} (hα : α ∈ unitReciprocalSet) :
    energyGap α = 0 := by
  have hIoc := unitReciprocalSet_subset_Ioc hα; rcases hα with ⟨n, hn, rfl⟩
  rw [energyGap_of_mem_Icc ⟨hIoc.1.le, hIoc.2⟩,
    Finset.fractionalEnergyBound_eq_cube_of_inv_nat hn, sub_self]

/-- `energyGap` vanishes on `insert 0 unitReciprocalSet`. -/
theorem energyGap_eq_zero_of_mem_insert_zero {α : ℝ} (hα : α ∈ insert (0 : ℝ) unitReciprocalSet) :
    energyGap α = 0 :=
  hα.elim (fun h ↦ h ▸ energyGap_zero) energyGap_eq_zero_of_mem_unitReciprocalSet

/-- Feasible density-energy region `R = {(α, β) ∈ [0, 1]² : β ≤ Finset.fractionalEnergyBound α}`
(`main.tex`). -/
def energyRegion : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.2 ≤ Finset.fractionalEnergyBound p.1}

/-- Definitional unfolding of `energyRegion`. -/
theorem energyRegion_def :
    energyRegion =
      {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.2 ≤ Finset.fractionalEnergyBound p.1} :=
  rfl

@[simp, grind =]
theorem mem_energyRegion_iff {p : ℝ × ℝ} :
    p ∈ energyRegion ↔
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.2 ≤ Finset.fractionalEnergyBound p.1 := Iff.rfl

/-- For every finite abelian group `G` and subset `A : Finset G`,
`(A.subsetDensity, A.normAddEnergy) ∈ energyRegion` (`main.tex` line 664). -/
theorem subsetDensity_normAddEnergy_mem_energyRegion {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) : (A.subsetDensity, A.normAddEnergy) ∈ energyRegion :=
  ⟨⟨A.subsetDensity_nonneg, A.subsetDensity_le_one⟩,
    ⟨A.normAddEnergy_nonneg, A.normAddEnergy_le_one⟩,
    Finset.normAddEnergy_le_fractionalEnergyBound A⟩

/-- For every `α ∈ unitReciprocalSet`, `(α, α ^ 3) ∈ energyRegion` (`main.tex` line 622). -/
theorem pair_cube_mem_energyRegion_of_mem_unitReciprocalSet {α : ℝ} (hα : α ∈ unitReciprocalSet) :
    (α, α ^ 3) ∈ energyRegion := by
  have hIoc := unitReciprocalSet_subset_Ioc hα; have hIcc : α ∈ Set.Icc 0 1 := ⟨hIoc.1.le, hIoc.2⟩
  rcases hα with ⟨n, hn, rfl⟩
  exact ⟨hIcc, ⟨by positivity, pow_le_one₀ hIcc.1 hIcc.2⟩,
    (Finset.fractionalEnergyBound_eq_cube_of_inv_nat hn).ge⟩

/-- Non-degenerate non-vacuity witness for `energyRegion`: `A = {0, 1} ⊆ ZMod 3` yields the
interior pair `(2 / 3, 2 / 9) ∈ energyRegion` with `2 / 9 < (2 / 3) ^ 3`. -/
theorem exists_mem_energyRegion_nontrivial :
    (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (2 / 9 : ℝ) < (2 / 3 : ℝ) ^ 3 ∧
      ((2 / 3 : ℝ), (2 / 9 : ℝ)) ∈ energyRegion := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hmem := subsetDensity_normAddEnergy_mem_energyRegion ({0, 1} : Finset (ZMod 3))
  rwa [Finset.subsetDensity_pair_zero_one_zmod_three,
    Finset.normAddEnergy_pair_zero_one_zmod_three] at hmem

/-- For every `(α, β) ∈ energyRegion`, `energyGap α ≤ α ^ 3 - β` (`main.tex` line 630). -/
theorem energyGap_le_cube_sub_of_mem_energyRegion {α β : ℝ} (hp : (α, β) ∈ energyRegion) :
    energyGap α ≤ α ^ 3 - β := by rw [energyGap_of_mem_Icc hp.1]; linarith [hp.2.2]

/-! ### Piecewise Quartic Formula, Derivative Bounds, and 1D Minimization -/

/-- Quartic polynomial `-t (t + 1) α ^ 4 + (2 t + 1) α ^ 3 - α ^ 2` representing `energyGap α` on
`I_t = [1 / (t + 1), 1 / t]` (`main.tex` line 639). -/
def energyGapQuartic (t : ℕ) (α : ℝ) : ℝ :=
  -(t : ℝ) * ((t : ℝ) + 1) * α ^ 4 + (2 * (t : ℝ) + 1) * α ^ 3 - α ^ 2

/-- Definitional unfolding of `energyGapQuartic`. -/
theorem energyGapQuartic_def (t : ℕ) (α : ℝ) :
    energyGapQuartic t α =
      -(t : ℝ) * ((t : ℝ) + 1) * α ^ 4 + (2 * (t : ℝ) + 1) * α ^ 3 - α ^ 2 := rfl

/-- First derivative `-4 t (t + 1) α ^ 3 + 3 (2 t + 1) α ^ 2 - 2 α` of `energyGapQuartic t`
(`main.tex` line 642). -/
def energyGapQuarticDeriv1 (t : ℕ) (α : ℝ) : ℝ :=
  -4 * (t : ℝ) * ((t : ℝ) + 1) * α ^ 3 + 3 * (2 * (t : ℝ) + 1) * α ^ 2 - 2 * α

/-- Definitional unfolding of `energyGapQuarticDeriv1`. -/
theorem energyGapQuarticDeriv1_def (t : ℕ) (α : ℝ) :
    energyGapQuarticDeriv1 t α =
      -4 * (t : ℝ) * ((t : ℝ) + 1) * α ^ 3 + 3 * (2 * (t : ℝ) + 1) * α ^ 2 - 2 * α := rfl

/-- Second derivative `-12 t (t + 1) α ^ 2 + 6 (2 t + 1) α - 2` of `energyGapQuartic t`
(`main.tex` line 644). -/
def energyGapQuarticDeriv2 (t : ℕ) (α : ℝ) : ℝ :=
  -12 * (t : ℝ) * ((t : ℝ) + 1) * α ^ 2 + 6 * (2 * (t : ℝ) + 1) * α - 2

/-- Definitional unfolding of `energyGapQuarticDeriv2`. -/
theorem energyGapQuarticDeriv2_def (t : ℕ) (α : ℝ) :
    energyGapQuarticDeriv2 t α =
      -12 * (t : ℝ) * ((t : ℝ) + 1) * α ^ 2 + 6 * (2 * (t : ℝ) + 1) * α - 2 := rfl

/-- Exact quartic representation of `energyGap` on `I_t = [1 / (t + 1), 1 / t]` for every `1 ≤ t`
(`main.tex` line 639). -/
theorem energyGap_eq_energyGapQuartic_of_mem_Icc {t : ℕ} (ht : 1 ≤ t) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((t : ℝ) + 1)) (1 / (t : ℝ))) :
    energyGap α = energyGapQuartic t α := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα.1
  have hα_le1 : α ≤ 1 := hα.2.trans (div_le_one_of_le₀ (Nat.one_le_cast.mpr ht) ht0.le)
  have hfac : energyGapQuartic t α = -α ^ 2 * ((t : ℝ) * α - 1) * (((t : ℝ) + 1) * α - 1) := by
    rw [energyGapQuartic]; ring
  rcases hα.1.eq_or_lt with hleft | hgt
  · rw [← hleft]
    have hmem : 1 / ((t : ℝ) + 1) ∈ unitReciprocalSet :=
      ⟨t + 1, by omega, by push_cast; rfl⟩
    rw [energyGap_eq_zero_of_mem_unitReciprocalSet hmem, energyGapQuartic]
    field_simp
    ring
  · have hinv_lo : (t : ℝ) ≤ 1 / α := (le_div_iff₀ hα_pos).mpr
      ((mul_le_mul_of_nonneg_left hα.2 ht0.le).trans_eq (mul_one_div_cancel ht0.ne'))
    have hinv_hi : 1 / α < (t : ℝ) + 1 := (div_lt_iff₀ hα_pos).mpr
      (by have hm := mul_lt_mul_of_pos_left hgt ht1
          rwa [mul_one_div_cancel ht1.ne'] at hm)
    have hfloor : ⌊1 / α⌋ = (t : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨hinv_lo, hinv_hi⟩
    have hfract : Int.fract (1 / α) = 1 / α - (t : ℝ) := by
      rw [Int.fract, hfloor, Int.cast_natCast]
    rw [energyGap_of_mem_Icc ⟨hα_pos.le, hα_le1⟩,
      Finset.fractionalEnergyBound_of_mem_Ioc ⟨hα_pos, hα_le1⟩, hfract, hfac]
    have hα_ne : α ≠ 0 := hα_pos.ne'
    field_simp
    ring

/-- First-derivative lower bound `1 / 20 ≤ δ'(α)` on `[1 / 3, 2 / 5]` (`t = 2`, line 647). -/
theorem one_div_twenty_le_energyGapQuarticDeriv1_two {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5)) :
    1 / 20 ≤ energyGapQuarticDeriv1 2 α := by
  have hu : 0 ≤ α - 1 / 3 := sub_nonneg.mpr hα.1
  have hv : 0 ≤ 2 / 5 - α := sub_nonneg.mpr hα.2
  have hw : 0 ≤ 24 * α + 13 / 5 := by linarith
  have hid : energyGapQuarticDeriv1 2 α - 1 / 20 =
      (24 * α + 13 / 5) * ((α - 1 / 3) * (2 / 5 - α)) +
        21 / 100 * (α - 1 / 3) + 11 / 12 * (2 / 5 - α) := by
    rw [energyGapQuarticDeriv1]; norm_num; ring
  have hprod : 0 ≤ (24 * α + 13 / 5) * ((α - 1 / 3) * (2 / 5 - α)) :=
    mul_nonneg hw (mul_nonneg hu hv)
  linarith

/-- First-derivative lower bound `1 / 20 ≤ δ'(α)` on `[1 / 2, 7 / 10]` (`t = 1`, line 647). -/
theorem one_div_twenty_le_energyGapQuarticDeriv1_one {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) (7 / 10)) :
    1 / 20 ≤ energyGapQuarticDeriv1 1 α := by
  have hu : 0 ≤ α - 1 / 2 := sub_nonneg.mpr hα.1
  have hv : 0 ≤ 7 / 10 - α := sub_nonneg.mpr hα.2
  have hw : 0 ≤ 8 * α + 3 / 5 := by linarith
  have hid : energyGapQuarticDeriv1 1 α - 1 / 20 =
      (8 * α + 3 / 5) * ((α - 1 / 2) * (7 / 10 - α)) +
        27 / 25 * (α - 1 / 2) + (7 / 10 - α) := by
    rw [energyGapQuarticDeriv1]; norm_num; ring
  have hprod : 0 ≤ (8 * α + 3 / 5) * ((α - 1 / 2) * (7 / 10 - α)) :=
    mul_nonneg hw (mul_nonneg hu hv)
  linarith

/-- Second-derivative upper bound `δ''(α) ≤ -1 / 2` on `[2 / 5, 1 / 2]` (`t = 2`, line 651). -/
theorem energyGapQuarticDeriv2_two_le_neg_half {α : ℝ}
    (hα : α ∈ Set.Icc (2 / 5 : ℝ) (1 / 2)) :
    energyGapQuarticDeriv2 2 α ≤ -(1 / 2) := by
  have hid : -(1 / 2) - energyGapQuarticDeriv2 2 α =
      72 * (α - 2 / 5) ^ 2 + 138 / 5 * (α - 2 / 5) + 51 / 50 := by
    rw [energyGapQuarticDeriv2]; norm_num; ring
  nlinarith [sq_nonneg (α - 2 / 5), hα.1]

/-- Second-derivative upper bound `δ''(α) ≤ -1 / 2` on `[7 / 10, 1]` (`t = 1`, line 651). -/
theorem energyGapQuarticDeriv2_one_le_neg_half {α : ℝ}
    (hα : α ∈ Set.Icc (7 / 10 : ℝ) 1) :
    energyGapQuarticDeriv2 1 α ≤ -(1 / 2) := by
  have hid : -(1 / 2) - energyGapQuarticDeriv2 1 α =
      24 * (α - 7 / 10) ^ 2 + 78 / 5 * (α - 7 / 10) + 33 / 50 := by
    rw [energyGapQuarticDeriv2]; norm_num; ring
  nlinarith [sq_nonneg (α - 7 / 10), hα.1]

/-- Second-derivative upper bound `δ''(α) ≤ -1 / 2` on `I_t = [1 / (t + 1), 1 / t]` for all
`3 ≤ t` (`main.tex` line 651). -/
theorem energyGapQuarticDeriv2_le_neg_half_of_three_le {t : ℕ} (ht : 3 ≤ t) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((t : ℝ) + 1)) (1 / (t : ℝ))) :
    energyGapQuarticDeriv2 t α ≤ -(1 / 2) := by
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hw : 0 ≤ ((t : ℝ) + 1) * α - 1 := by
    have hm := mul_le_mul_of_nonneg_left hα.1 ht1.le
    rw [mul_one_div_cancel ht1.ne'] at hm
    linarith
  have hid : ((t : ℝ) + 1) * (-(1 / 2) - energyGapQuarticDeriv2 t α) =
      12 * (t : ℝ) * (((t : ℝ) + 1) * α - 1) ^ 2 +
        (12 * (t : ℝ) - 6) * (((t : ℝ) + 1) * α - 1) +
        3 / 2 * ((t : ℝ) - 3) := by
    rw [energyGapQuarticDeriv2]; ring
  have hnonneg : 0 ≤ ((t : ℝ) + 1) * (-(1 / 2) - energyGapQuarticDeriv2 t α) := by
    rw [hid]
    have hsq : 0 ≤ 12 * (t : ℝ) * (((t : ℝ) + 1) * α - 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hlin : 0 ≤ (12 * (t : ℝ) - 6) * (((t : ℝ) + 1) * α - 1) :=
      mul_nonneg (by linarith) hw
    linarith
  have hsub : 0 ≤ -(1 / 2) - energyGapQuarticDeriv2 t α :=
    nonneg_of_mul_nonneg_right hnonneg ht1
  linarith

/-- Polynomial representation of `energyGapQuartic t`. -/
private noncomputable def energyGapQuarticPoly (t : ℕ) : Polynomial ℝ :=
  Polynomial.C (-(t : ℝ) * ((t : ℝ) + 1)) * Polynomial.X ^ 4 +
    Polynomial.C (2 * (t : ℝ) + 1) * Polynomial.X ^ 3 - Polynomial.X ^ 2

private lemma eval_energyGapQuarticPoly (t : ℕ) (α : ℝ) :
    (energyGapQuarticPoly t).eval α = energyGapQuartic t α := by
  simp [energyGapQuarticPoly, energyGapQuartic]

private lemma eval_derivative_energyGapQuarticPoly (t : ℕ) (α : ℝ) :
    (energyGapQuarticPoly t).derivative.eval α = energyGapQuarticDeriv1 t α := by
  simp [energyGapQuarticPoly, energyGapQuarticDeriv1]
  ring

private lemma eval_derivative2_energyGapQuarticPoly (t : ℕ) (α : ℝ) :
    (energyGapQuarticPoly t).derivative.derivative.eval α = energyGapQuarticDeriv2 t α := by
  simp [energyGapQuarticPoly, energyGapQuarticDeriv2]
  ring

private lemma poly_continuousOn (R : Polynomial ℝ) (s : Set ℝ) :
    ContinuousOn (fun x ↦ R.eval x) s :=
  (continuous_iff_continuousAt.mpr fun x ↦ (R.hasDerivAt x).continuousAt).continuousOn

/-- Mean-value monotonicity helper for univariate polynomials on `[a, b]`. -/
private lemma poly_eval_le_of_deriv_nonneg {R : Polynomial ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, 0 ≤ R.derivative.eval x) {α : ℝ} (hα : α ∈ Set.Icc a b) :
    R.eval a ≤ R.eval α := by
  rcases hα.1.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ R.eval x)
      (fun x ↦ R.derivative.eval x) hlt (poly_continuousOn R _) (fun x _ ↦ R.hasDerivAt x)
    have hc_mem : c ∈ Set.Icc a b := ⟨hc.1.le, hc.2.le.trans hα.2⟩
    have hpos : 0 < α - a := sub_pos.mpr hlt
    have hdiff : 0 ≤ R.eval α - R.eval a := by
      have := mul_nonneg (hderiv c hc_mem) hpos.le
      rwa [hslope, div_mul_cancel₀ _ hpos.ne'] at this
    linarith

/-- Mean-value endpoint-minimum helper for univariate polynomials with nonpositive second
derivative on `[a, b]`. -/
private lemma min_le_poly_eval_of_deriv2_nonpos {R : Polynomial ℝ} {a b : ℝ}
    (hderiv2 : ∀ x ∈ Set.Icc a b, R.derivative.derivative.eval x ≤ 0)
    {α : ℝ} (hα : α ∈ Set.Icc a b) :
    min (R.eval a) (R.eval b) ≤ R.eval α := by
  rcases hα.1.eq_or_lt with rfl | hlt_a
  · exact min_le_left _ _
  · rcases hα.2.eq_or_lt with rfl | hlt_b
    · exact min_le_right _ _
    · obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope (fun x ↦ R.eval x)
        (fun x ↦ R.derivative.eval x) hlt_a (poly_continuousOn R _) (fun x _ ↦ R.hasDerivAt x)
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope (fun x ↦ R.eval x)
        (fun x ↦ R.derivative.eval x) hlt_b (poly_continuousOn R _) (fun x _ ↦ R.hasDerivAt x)
      have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
      have hantitone : R.derivative.eval c₂ ≤ R.derivative.eval c₁ := by
        have hneg := poly_eval_le_of_deriv_nonneg (R := -R.derivative) (a := c₁) (b := c₂)
          (fun x hx ↦ by
            rw [Polynomial.derivative_neg, Polynomial.eval_neg, neg_nonneg]
            exact hderiv2 x ⟨hc₁.1.le.trans hx.1, hx.2.trans hc₂.2.le⟩)
          ⟨hc12.le, le_rfl⟩
        simp only [Polynomial.eval_neg, neg_le_neg_iff] at hneg
        exact hneg
      by_cases hd1 : 0 ≤ R.derivative.eval c₁
      · have hpos1 : 0 < α - a := sub_pos.mpr hlt_a
        have : 0 ≤ R.eval α - R.eval a := by
          have := mul_nonneg hd1 hpos1.le
          rwa [hs₁, div_mul_cancel₀ _ hpos1.ne'] at this
        exact (min_le_left _ _).trans (by linarith)
      · have hd2 : R.derivative.eval c₂ ≤ 0 := hantitone.trans (le_of_not_ge hd1)
        have hpos2 : 0 < b - α := sub_pos.mpr hlt_b
        have : R.eval b - R.eval α ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hd2 hpos2.le
          rwa [hs₂, div_mul_cancel₀ _ hpos2.ne'] at this
        exact (min_le_right _ _).trans (by linarith)

/-- Concave endpoint bound for `P(α) + M * energyGap α` on `I_t = [1 / (t + 1), 1 / t]` when
`3 ≤ t` and `|P''| ≤ B₂` with `2 * B₂ ≤ M`. -/
private theorem min_le_penalized_eval_of_three_le (P : Polynomial ℝ) {B₂ M : ℝ}
    (hB₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ B₂)
    (hM : 2 * B₂ ≤ M) {t : ℕ} (ht : 3 ≤ t) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((t : ℝ) + 1)) (1 / (t : ℝ))) :
    min (P.eval (1 / ((t : ℝ) + 1)) + M * energyGap (1 / ((t : ℝ) + 1)))
        (P.eval (1 / (t : ℝ)) + M * energyGap (1 / (t : ℝ))) ≤
      P.eval α + M * energyGap α := by
  have ht1 : 1 ≤ t := by omega
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hlo : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hhi : 1 / (t : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr ht1) ht0.le
  have hlen : 1 / ((t : ℝ) + 1) ≤ 1 / (t : ℝ) :=
    one_div_le_one_div_of_le ht0 (by linarith)
  let R : Polynomial ℝ := P + Polynomial.C M * energyGapQuarticPoly t
  have hR_eq : ∀ x ∈ Set.Icc (1 / ((t : ℝ) + 1)) (1 / (t : ℝ)),
      R.eval x = P.eval x + M * energyGap x := fun x hx ↦ by
    simp [R, eval_energyGapQuarticPoly, energyGap_eq_energyGapQuartic_of_mem_Icc ht1 hx]
  rw [← hR_eq _ ⟨le_rfl, hlen⟩, ← hR_eq _ ⟨hlen, le_rfl⟩, ← hR_eq _ hα]
  refine min_le_poly_eval_of_deriv2_nonpos (fun x hx ↦ ?_) hα
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  have hP2 : P.derivative.derivative.eval x ≤ B₂ := (le_abs_self _).trans (hB₂ x hx01)
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ x hx01)
  have hM0 : 0 ≤ M := by linarith
  have hQ2 := energyGapQuarticDeriv2_le_neg_half_of_three_le ht hx
  have hR2 : R.derivative.derivative.eval x =
      P.derivative.derivative.eval x + M * energyGapQuarticDeriv2 t x := by
    simp [R, Polynomial.derivative_add, Polynomial.derivative_mul,
      eval_derivative2_energyGapQuarticPoly]
  rw [hR2]
  nlinarith

private lemma min_le_poly_eval_of_mono_and_deriv2 {R : Polynomial ℝ} {a m b : ℝ} (ham : a ≤ m)
    (hd1 : ∀ z ∈ Set.Icc a m, 0 ≤ R.derivative.eval z)
    (hd2 : ∀ z ∈ Set.Icc m b, R.derivative.derivative.eval z ≤ 0)
    {α : ℝ} (hα : α ∈ Set.Icc a b) :
    min (R.eval a) (R.eval b) ≤ R.eval α := by
  by_cases hle : α ≤ m
  · exact (min_le_left _ _).trans (poly_eval_le_of_deriv_nonneg hd1 ⟨hα.1, hle⟩)
  · push Not at hle
    exact (min_le_min_right (R.eval b) (poly_eval_le_of_deriv_nonneg hd1 ⟨ham, le_rfl⟩)).trans
      (min_le_poly_eval_of_deriv2_nonpos hd2 ⟨hle.le, hα.2⟩)

/-- Endpoint bound for `P(α) + M * energyGap α` on `[1 / 3, 1 / 2]` when `20 * B₁ ≤ M` and
`2 * B₂ ≤ M`. -/
private theorem min_le_penalized_eval_Icc_third_half (P : Polynomial ℝ) {B₁ B₂ M : ℝ}
    (hB₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.eval x| ≤ B₁)
    (hB₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ B₂)
    (hM1 : 20 * B₁ ≤ M) (hM2 : 2 * B₂ ≤ M) {α : ℝ} (hα : α ∈ Set.Icc (1 / 3 : ℝ) (1 / 2)) :
    min (P.eval (1 / 3) + M * energyGap (1 / 3)) (P.eval (1 / 2) + M * energyGap (1 / 2)) ≤
      P.eval α + M * energyGap α := by
  let R : Polynomial ℝ := P + Polynomial.C M * energyGapQuarticPoly 2
  have hR_eq : ∀ x ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), R.eval x = P.eval x + M * energyGap x :=
    fun x hx ↦ by
      have hq := energyGap_eq_energyGapQuartic_of_mem_Icc (t := 2) (by omega)
        (show x ∈ Set.Icc (1 / (((2 : ℕ) : ℝ) + 1)) (1 / ((2 : ℕ) : ℝ)) by norm_num; exact hx)
      simp [R, eval_energyGapQuarticPoly, hq]
  rw [← hR_eq _ ⟨le_rfl, by norm_num⟩, ← hR_eq _ ⟨by norm_num, le_rfl⟩, ← hR_eq _ hα]
  have hM0 : 0 ≤ M := by have := (abs_nonneg _).trans (hB₁ 0 ⟨le_rfl, zero_le_one⟩); linarith
  refine min_le_poly_eval_of_mono_and_deriv2 (m := 2 / 5) (by norm_num) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) hα
  · have hP1 := neg_le_of_abs_le (hB₁ z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hQ1 := one_div_twenty_le_energyGapQuarticDeriv1_two hz
    simp only [R, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_derivative_energyGapQuarticPoly]
    nlinarith
  · have hP2 := (le_abs_self _).trans (hB₂ z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hQ2 := energyGapQuarticDeriv2_two_le_neg_half hz
    simp only [R, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_derivative2_energyGapQuarticPoly]
    nlinarith

/-- Endpoint bound for `P(α) + M * energyGap α` on `[1 / 2, 1]` when `20 * B₁ ≤ M` and
`2 * B₂ ≤ M`. -/
private theorem min_le_penalized_eval_Icc_half_one (P : Polynomial ℝ) {B₁ B₂ M : ℝ}
    (hB₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.eval x| ≤ B₁)
    (hB₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ B₂)
    (hM1 : 20 * B₁ ≤ M) (hM2 : 2 * B₂ ≤ M) {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    min (P.eval (1 / 2) + M * energyGap (1 / 2)) (P.eval 1 + M * energyGap 1) ≤
      P.eval α + M * energyGap α := by
  let R : Polynomial ℝ := P + Polynomial.C M * energyGapQuarticPoly 1
  have hR_eq : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, R.eval x = P.eval x + M * energyGap x :=
    fun x hx ↦ by
      have hq := energyGap_eq_energyGapQuartic_of_mem_Icc (t := 1) le_rfl
        (show x ∈ Set.Icc (1 / (((1 : ℕ) : ℝ) + 1)) (1 / ((1 : ℕ) : ℝ)) by norm_num; exact hx)
      simp [R, eval_energyGapQuarticPoly, hq]
  rw [← hR_eq _ ⟨le_rfl, by norm_num⟩, ← hR_eq _ ⟨by norm_num, le_rfl⟩, ← hR_eq _ hα]
  have hM0 : 0 ≤ M := by have := (abs_nonneg _).trans (hB₁ 0 ⟨le_rfl, zero_le_one⟩); linarith
  refine min_le_poly_eval_of_mono_and_deriv2 (m := 7 / 10) (by norm_num) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) hα
  · have hP1 := neg_le_of_abs_le (hB₁ z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hQ1 := one_div_twenty_le_energyGapQuarticDeriv1_one hz
    simp only [R, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_derivative_energyGapQuarticPoly]
    nlinarith
  · have hP2 := (le_abs_self _).trans (hB₂ z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hQ2 := energyGapQuarticDeriv2_one_le_neg_half hz
    simp only [R, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_derivative2_energyGapQuarticPoly]
    nlinarith

/-- Global 1D minimization on `[0, 1]`: for any polynomial `P : Polynomial ℝ` with `|P'| ≤ B₁` and
`|P''| ≤ B₂` on `[0, 1]`, if `20 * B₁ ≤ M` and `2 * B₂ ≤ M`, then every `α ∈ [0, 1]` admits
`α* ∈ insert 0 unitReciprocalSet` such that `P.eval α* ≤ P.eval α + M * energyGap α` (and
`energyGap α* = 0`). -/
private theorem exists_mem_insert_zero_unitReciprocalSet_le_penalized_eval (P : Polynomial ℝ)
    {B₁ B₂ M : ℝ} (hB₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.eval x| ≤ B₁)
    (hB₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ B₂)
    (hM1 : 20 * B₁ ≤ M) (hM2 : 2 * B₂ ≤ M) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∃ α₀ ∈ insert (0 : ℝ) unitReciprocalSet,
      P.eval α₀ = P.eval α₀ + M * energyGap α₀ ∧
      P.eval α₀ + M * energyGap α₀ ≤ P.eval α + M * energyGap α := by
  have pick : ∀ {u v : ℝ}, u ∈ unitReciprocalSet → v ∈ unitReciprocalSet →
      min (P.eval u + M * energyGap u) (P.eval v + M * energyGap v) ≤ P.eval α + M * energyGap α →
      ∃ α₀ ∈ insert (0 : ℝ) unitReciprocalSet,
        P.eval α₀ = P.eval α₀ + M * energyGap α₀ ∧
        P.eval α₀ + M * energyGap α₀ ≤ P.eval α + M * energyGap α := by
    intro u v hu hv hmin
    rcases min_cases (P.eval u + M * energyGap u) (P.eval v + M * energyGap v) with
      ⟨heq, _⟩ | ⟨heq, _⟩
    · refine ⟨u, Or.inr hu, ?_, heq ▸ hmin⟩
      rw [energyGap_eq_zero_of_mem_unitReciprocalSet hu, mul_zero, add_zero]
    · refine ⟨v, Or.inr hv, ?_, heq ▸ hmin⟩
      rw [energyGap_eq_zero_of_mem_unitReciprocalSet hv, mul_zero, add_zero]
  rcases hα.1.eq_or_lt with rfl | hpos
  · exact ⟨0, Or.inl rfl, by simp, le_rfl⟩
  · by_cases h12 : 1 / 2 ≤ α
    · exact pick ⟨2, by omega, by norm_num⟩ one_mem_unitReciprocalSet
        (min_le_penalized_eval_Icc_half_one P hB₁ hB₂ hM1 hM2 ⟨h12, hα.2⟩)
    · by_cases h13 : 1 / 3 ≤ α
      · exact pick ⟨3, by omega, by norm_num⟩ ⟨2, by omega, by norm_num⟩
          (min_le_penalized_eval_Icc_third_half P hB₁ hB₂ hM1 hM2 ⟨h13, by linarith⟩)
      · push Not at h13
        have hinv3 : (3 : ℝ) < 1 / α := by
          rw [lt_div_iff₀ hpos]; linarith
        let t : ℕ := ⌊1 / α⌋₊
        have ht3 : 3 ≤ t := Nat.le_floor hinv3.le
        have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
        have ht_le : (t : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
        have ht_gt : 1 / α < (t : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
        have hmem_t : α ∈ Set.Icc (1 / ((t : ℝ) + 1)) (1 / (t : ℝ)) := by
          refine ⟨(div_le_iff₀ (by linarith)).mpr ?_, (le_div_iff₀ ht0).mpr ?_⟩
          · have hm := mul_lt_mul_of_pos_left ht_gt hpos
            rw [mul_one_div_cancel hpos.ne'] at hm
            linarith
          · have hm := mul_le_mul_of_nonneg_left ht_le hpos.le
            rw [mul_one_div_cancel hpos.ne'] at hm
            linarith
        exact pick ⟨t + 1, by omega, by push_cast; rfl⟩ ⟨t, by omega, rfl⟩
          (min_le_penalized_eval_of_three_le P hB₂ hM2 ht3 hmem_t)

/-! ### Explicit Computable Penalty and Complete Three-Way Equivalence for Theorem 2 -/

/-- Subadditive monomial-degree weight bounding first and second partial derivatives on `[0, 1]^k`.
-/
noncomputable def energyDerivWeight {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs * (m.sum fun _ e ↦ e) * ((m.sum fun _ e ↦ e) + 1)

@[simp, grind =]
theorem energyDerivWeight_zero {k : ℕ} : energyDerivWeight (0 : MvPolynomial (Fin k) ℤ) = 0 := by
  simp [energyDerivWeight]

/-- Subadditivity of `energyDerivWeight` under polynomial addition. -/
theorem energyDerivWeight_add_le {k : ℕ} (p q : MvPolynomial (Fin k) ℤ) :
    energyDerivWeight (p + q) ≤ energyDerivWeight p + energyDerivWeight q := by
  classical
  let w (m : Fin k →₀ ℕ) : ℕ := (m.sum fun _ e ↦ e) * ((m.sum fun _ e ↦ e) + 1)
  have hsup : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  have hpq : energyDerivWeight (p + q) =
      ∑ m ∈ p.support ∪ q.support, ((p + q).coeff m).natAbs * w m := by
    dsimp only [energyDerivWeight, w]; simp_rw [Nat.mul_assoc]
    exact Finset.sum_subset hsup fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  have hp1 : energyDerivWeight p = ∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs * w m := by
    dsimp only [energyDerivWeight, w]; simp_rw [Nat.mul_assoc]
    exact Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  have hq1 : energyDerivWeight q = ∑ m ∈ p.support ∪ q.support, (q.coeff m).natAbs * w m := by
    dsimp only [energyDerivWeight, w]; simp_rw [Nat.mul_assoc]
    exact Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  rw [hpq, hp1, hq1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [show (p + q).coeff m = p.coeff m + q.coeff m from rfl, ← Nat.add_mul]
  exact Nat.mul_le_mul_right (w m) (Int.natAbs_add_le _ _)

/-- Exact evaluation of `energyDerivWeight` on a single monomial. -/
theorem energyDerivWeight_monomial {k : ℕ} (m : Fin k →₀ ℕ) (c : ℤ) :
    energyDerivWeight (MvPolynomial.monomial m c) =
      c.natAbs * (m.sum fun _ e ↦ e) * ((m.sum fun _ e ↦ e) + 1) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [energyDerivWeight]
  · simp [energyDerivWeight, MvPolynomial.support_monomial, hc]

/-- Explicit positive integer penalty `M(p)` bounding `30 ‖∇p‖_∞` and `3 ‖∇²p‖_∞` on `[0, 1]^k`
(`main.tex` lines 586–589). -/
noncomputable def energyPenaltyConst {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : ℕ :=
  1 + 30 * energyDerivWeight p

/-- Definitional unfolding of `energyPenaltyConst`. -/
theorem energyPenaltyConst_def {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    energyPenaltyConst p = 1 + 30 * energyDerivWeight p := rfl

/-- `energyPenaltyConst p` is always at least `1`. -/
theorem one_le_energyPenaltyConst {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    1 ≤ energyPenaltyConst p := Nat.le_add_right 1 _

/-- Penalized integer polynomial `q_M(x, y) = p(x) + M ∑_{i=1}^k (x_i ^ 3 - y_i)` with arbitrary
nonnegative integer penalty `M` (`main.tex` line 611). -/
noncomputable def energyReductionPolyWith {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (M : ℕ) :
    MvPolynomial (Fin k ⊕ Fin k) ℤ :=
  p.rename Sum.inl +
    MvPolynomial.C (M : ℤ) *
      ∑ i : Fin k, (MvPolynomial.X (Sum.inl i) ^ 3 - MvPolynomial.X (Sum.inr i))

/-- Penalized integer polynomial `q(x, y) = p(x) + M(p) ∑_{i=1}^k (x_i ^ 3 - y_i)` with canonical
penalty `M(p) = energyPenaltyConst p` (`main.tex` line 611). -/
noncomputable def energyReductionPoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k ⊕ Fin k) ℤ :=
  energyReductionPolyWith p (energyPenaltyConst p)

/-- Definitional unfolding of `energyReductionPoly`. -/
theorem energyReductionPoly_def {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    energyReductionPoly p =
      p.rename Sum.inl +
        MvPolynomial.C (energyPenaltyConst p : ℤ) *
          ∑ i : Fin k, (MvPolynomial.X (Sum.inl i) ^ 3 - MvPolynomial.X (Sum.inr i)) := rfl

/-- Evaluation of `(energyReductionPolyWith p M).map (Int.castRingHom ℝ)` on `(x, y)`. -/
@[grind =]
theorem eval_map_energyReductionPolyWith {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (M : ℕ)
    (x y : Fin k → ℝ) :
    MvPolynomial.eval (Sum.elim x y) ((energyReductionPolyWith p M).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval x (p.map (Int.castRingHom ℝ)) +
        (M : ℝ) * ∑ i : Fin k, (x i ^ 3 - y i) := by
  simp [energyReductionPolyWith, MvPolynomial.eval_map, MvPolynomial.eval₂_rename]

/-- Evaluation of `(energyReductionPoly p).map (Int.castRingHom ℝ)` on `(x, y)`. -/
@[grind =]
theorem eval_map_energyReductionPoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (x y : Fin k → ℝ) :
    MvPolynomial.eval (Sum.elim x y) ((energyReductionPoly p).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval x (p.map (Int.castRingHom ℝ)) +
        (energyPenaltyConst p : ℝ) * ∑ i : Fin k, (x i ^ 3 - y i) :=
  eval_map_energyReductionPolyWith p (energyPenaltyConst p) x y

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (α : ℝ) :
    (∑ a ∈ s, f a).eval α = ∑ a ∈ s, (f a).eval α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Polynomial.eval_add, ih, Finset.sum_insert has]

private noncomputable def slicePoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (x : Fin k → ℝ)
    (i : Fin k) : Polynomial ℝ :=
  ∑ m ∈ p.support,
    Polynomial.monomial (m i) ((p.coeff m : ℝ) * ∏ j ∈ Finset.univ.erase i, x j ^ m j)

private lemma eval_slicePoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (x : Fin k → ℝ) (i : Fin k)
    (α : ℝ) :
    (slicePoly p x i).eval α =
      MvPolynomial.eval (Function.update x i α) (p.map (Int.castRingHom ℝ)) := by
  rw [slicePoly, poly_eval_sum, MvPolynomial.eval_map, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_monomial, Finset.prod_subset (Finset.subset_univ m.support)
    (fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, pow_zero])]
  have hprod : (∏ j : Fin k, Function.update x i α j ^ m j) =
      α ^ m i * ∏ j ∈ Finset.univ.erase i, x j ^ m j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update x i α j ^ m j)
      (Finset.mem_univ i), Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [eq_intCast]; rw [hprod]; ring

private lemma abs_slicePoly_deriv_bounds {k : ℕ} (p : MvPolynomial (Fin k) ℤ) {x : Fin k → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    (∀ z ∈ Set.Icc (0 : ℝ) 1, |(slicePoly p x i).derivative.eval z| ≤ energyDerivWeight p) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1,
      |(slicePoly p x i).derivative.derivative.eval z| ≤ energyDerivWeight p) := by
  have habs_int : ∀ c : ℤ, |(c : ℝ)| = (c.natAbs : ℝ) := fun c ↦ by
    rcases Int.natAbs_eq c with h | h <;> rw [h] <;> simp
  have hprod_le : ∀ m : Fin k →₀ ℕ, |∏ j ∈ Finset.univ.erase i, x j ^ m j| ≤ 1 := fun m ↦ by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j).1 _)]
    have haux : ∀ s : Finset (Fin k), ∏ j ∈ s, x j ^ m j ≤ 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        rw [Finset.prod_insert hjs]
        exact (mul_le_mul (pow_le_one₀ (hx j).1 (hx j).2) ih
          (Finset.prod_nonneg fun r _ ↦ pow_nonneg (hx r).1 _) zero_le_one).trans_eq (one_mul 1)
    exact haux _
  have hdeg : ∀ m : Fin k →₀ ℕ, m i ≤ m.sum fun _ e ↦ e := fun m ↦ by
    rw [Finsupp.sum]
    by_cases hmi : m i = 0
    · omega
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmi)
  rw [energyDerivWeight, Nat.cast_sum]
  constructor
  · intro z hz
    rw [slicePoly, Polynomial.derivative_sum, poly_eval_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, abs_mul, abs_mul, abs_mul,
      habs_int, Nat.abs_cast, abs_of_nonneg (pow_nonneg hz.1 _)]
    have hm_le : (m i : ℝ) ≤ (m.sum fun _ e ↦ e : ℕ) * (((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1) := by
      have hd : (m i : ℝ) ≤ (m.sum fun _ e ↦ e : ℕ) := Nat.cast_le.mpr (hdeg m)
      nlinarith
    have hpz : z ^ (m i - 1) ≤ 1 := pow_le_one₀ hz.1 hz.2
    have h12 : ((p.coeff m).natAbs : ℝ) * |∏ j ∈ Finset.univ.erase i, x j ^ m j| ≤
        (p.coeff m).natAbs :=
      (mul_le_mul_of_nonneg_left (hprod_le m) (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have h34 : (m i : ℝ) * z ^ (m i - 1) ≤
        (m.sum fun _ e ↦ e : ℕ) * (((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1) :=
      (mul_le_mul hm_le hpz (pow_nonneg hz.1 _) (by positivity)).trans_eq (mul_one _)
    rw [mul_assoc (((p.coeff m).natAbs : ℝ) * _)]
    exact (mul_le_mul h12 h34
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.1 _)) (Nat.cast_nonneg _)).trans_eq
        (by push_cast; ring)
  · intro z hz
    rw [slicePoly, Polynomial.derivative_sum, Polynomial.derivative_sum, poly_eval_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [Polynomial.derivative_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial,
      abs_mul, abs_mul, abs_mul, abs_mul, habs_int, Nat.abs_cast, Nat.abs_cast,
      abs_of_nonneg (pow_nonneg hz.1 _)]
    have hm_le : (m i : ℝ) * ((m i - 1 : ℕ) : ℝ) ≤
        (m.sum fun _ e ↦ e : ℕ) * (((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1) := by
      have hd : (m i : ℝ) ≤ (m.sum fun _ e ↦ e : ℕ) := Nat.cast_le.mpr (hdeg m)
      have hd1 : ((m i - 1 : ℕ) : ℝ) ≤ ((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1 := by
        have : m i - 1 ≤ (m.sum fun _ e ↦ e) + 1 := by have := hdeg m; omega
        exact_mod_cast this
      exact mul_le_mul hd hd1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpz : z ^ (m i - 1 - 1) ≤ 1 := pow_le_one₀ hz.1 hz.2
    have h12 : ((p.coeff m).natAbs : ℝ) * |∏ j ∈ Finset.univ.erase i, x j ^ m j| ≤
        (p.coeff m).natAbs :=
      (mul_le_mul_of_nonneg_left (hprod_le m) (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have h34 : (m i : ℝ) * ((m i - 1 : ℕ) : ℝ) * z ^ (m i - 1 - 1) ≤
        (m.sum fun _ e ↦ e : ℕ) * (((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1) :=
      (mul_le_mul hm_le hpz (pow_nonneg hz.1 _) (by positivity)).trans_eq (mul_one _)
    have hassoc : ((p.coeff m).natAbs : ℝ) * |∏ j ∈ Finset.univ.erase i, x j ^ m j| *
        (m i : ℝ) * ((m i - 1 : ℕ) : ℝ) * z ^ (m i - 1 - 1) =
        (((p.coeff m).natAbs : ℝ) * |∏ j ∈ Finset.univ.erase i, x j ^ m j|) *
          ((m i : ℝ) * ((m i - 1 : ℕ) : ℝ) * z ^ (m i - 1 - 1)) := by ring
    rw [hassoc]
    exact (mul_le_mul h12 h34
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hz.1 _))
      (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)

private lemma continuous_eval_real {σ : Type*} (q : MvPolynomial σ ℝ) :
    Continuous fun x : σ → ℝ ↦ MvPolynomial.eval x q := by
  classical
  have hsum : ∀ s : Finset (σ →₀ ℕ),
      Continuous fun x : σ → ℝ ↦ ∑ d ∈ s, q.coeff d * ∏ i ∈ d.support, x i ^ d i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert d s hds ih =>
      simp_rw [Finset.sum_insert hds]; refine Continuous.add (continuous_const.mul ?_) ih
      have hprod : ∀ t : Finset σ, Continuous fun x : σ → ℝ ↦ ∏ i ∈ t, x i ^ d i := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i t hit iht =>
          simp_rw [Finset.prod_insert hit]; exact ((continuous_apply i).pow (d i)).mul iht
      exact hprod d.support
  exact (funext fun x ↦ MvPolynomial.eval_eq x q) ▸ hsum q.support

private lemma eval_nonneg_of_mem_insert_zero {k : ℕ} {p : MvPolynomial (Fin k) ℤ}
    (hp : ∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval x (p.map (Int.castRingHom ℝ)))
    {z : Fin k → ℝ} (hz : ∀ i, z i ∈ insert (0 : ℝ) unitReciprocalSet) :
    0 ≤ MvPolynomial.eval z (p.map (Int.castRingHom ℝ)) := by
  let seq : ℕ → Fin k → ℝ := fun N i ↦ if z i = 0 then 1 / ((N : ℝ) + 1) else z i
  have hmem : ∀ N i, seq N i ∈ unitReciprocalSet := fun N i ↦ by
    dsimp only [seq]; split_ifs with h0
    · exact ⟨N + 1, by omega, by push_cast; rfl⟩
    · exact (hz i).resolve_left h0
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i ↦ by
    dsimp only [seq]; split_ifs with h0
    · rw [h0]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact tendsto_const_nhds
  exact ge_of_tendsto' ((continuous_eval_real _).continuousAt.tendsto.comp htend)
    fun N ↦ hp (seq N) (hmem N)

/-- Equivalence `(i) ↔ (ii)` of Theorem 2 for any penalty `M ≥ energyPenaltyConst p`. -/
theorem forall_unitReciprocalSet_nonneg_iff_energyRegion_of_le {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) {M : ℕ} (hM : energyPenaltyConst p ≤ M) :
    (∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval x (p.map (Int.castRingHom ℝ))) ↔
    (∀ x y : Fin k → ℝ, (∀ i, (x i, y i) ∈ energyRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y)
        ((energyReductionPolyWith p M).map (Int.castRingHom ℝ))) := by
  refine ⟨fun hp x y hxy ↦ ?_, fun hq x hx ↦ ?_⟩
  · let qTilde : (Fin k → ℝ) → ℝ := fun v ↦
      MvPolynomial.eval v (p.map (Int.castRingHom ℝ)) +
        (M : ℝ) * ∑ i : Fin k, energyGap (v i)
    have hMR : (1 : ℝ) + 30 * (energyDerivWeight p : ℝ) ≤ M := by
      have : 1 + 30 * energyDerivWeight p ≤ M := hM
      exact_mod_cast this
    have hstep : ∀ (n : ℕ), n ≤ k → ∀ v : Fin k → ℝ,
        (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) →
        (∀ j : Fin k, j.1 < n → v j ∈ insert (0 : ℝ) unitReciprocalSet) →
        ∃ z : Fin k → ℝ, (∀ j, z j ∈ insert (0 : ℝ) unitReciprocalSet) ∧
          qTilde z ≤ qTilde v := by
      intro n hn; obtain ⟨d, hd⟩ : ∃ d, k = n + d := ⟨k - n, by omega⟩
      induction d generalizing n with
      | zero => intro v _ hvn; exact ⟨v, fun j ↦ hvn j (by omega), le_rfl⟩
      | succ d ih =>
        intro v hv01 hvn; let i : Fin k := ⟨n, by omega⟩
        have hB0 : (0 : ℝ) ≤ energyDerivWeight p := Nat.cast_nonneg _
        obtain ⟨hB1, hB2⟩ := abs_slicePoly_deriv_bounds p hv01 i
        obtain ⟨α₀, hα₀_mem, _, hα₀_le⟩ :=
          exists_mem_insert_zero_unitReciprocalSet_le_penalized_eval (slicePoly p v i)
            (M := (M : ℝ)) hB1 hB2 (by linarith) (by linarith) (hv01 i)
        let v' := Function.update v i α₀
        have hv'01 : ∀ j, v' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
          by_cases hij : j = i
          · subst hij; simp only [v', Function.update_self]
            rcases hα₀_mem with h0 | hS
            · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
            · have hIoc := unitReciprocalSet_subset_Ioc hS; exact ⟨hIoc.1.le, hIoc.2⟩
          · simpa [v', Function.update_of_ne hij] using hv01 j
        have hv'n : ∀ j : Fin k, j.1 < n + 1 → v' j ∈ insert (0 : ℝ) unitReciprocalSet :=
          fun j hj ↦ by
            by_cases hji : j = i
            · subst hji; simpa [v'] using hα₀_mem
            · have hjn : j.1 ≠ n := by simpa [i] using Fin.val_ne_of_ne hji
              simpa [v', Function.update_of_ne hji] using hvn j (by omega)
        have hq_le : qTilde v' ≤ qTilde v := by
          dsimp only [qTilde]; rw [← eval_slicePoly p v i α₀]
          have hev_v : MvPolynomial.eval v (p.map (Int.castRingHom ℝ)) =
              (slicePoly p v i).eval (v i) := by
            conv_lhs => rw [(Function.update_eq_self i v).symm]
            exact (eval_slicePoly p v i (v i)).symm
          rw [hev_v, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j ↦ energyGap (v j)) (Finset.mem_univ i)]
          have herase : ∑ j ∈ Finset.univ.erase i, energyGap (v' j) =
              ∑ j ∈ Finset.univ.erase i, energyGap (v j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [v', Function.update_of_ne (Finset.mem_erase.mp hj).1]
          simp only [v', Function.update_self] at herase ⊢; rw [herase]; linarith
        obtain ⟨z, hz_mem, hz_le⟩ := ih (n + 1) (by omega) (by omega) v' hv'01 hv'n
        exact ⟨z, hz_mem, hz_le.trans hq_le⟩
    obtain ⟨z, hz_mem, hz_le⟩ := hstep 0 (Nat.zero_le k) x (fun i ↦ (hxy i).1)
      (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    have h0_z : 0 ≤ qTilde z := by
      dsimp only [qTilde]
      rw [Finset.sum_eq_zero fun i _ ↦ energyGap_eq_zero_of_mem_insert_zero (hz_mem i),
        mul_zero, add_zero]
      exact eval_nonneg_of_mem_insert_zero hp hz_mem
    have hq_ge : qTilde x ≤
        MvPolynomial.eval (Sum.elim x y)
          ((energyReductionPolyWith p M).map (Int.castRingHom ℝ)) := by
      rw [eval_map_energyReductionPolyWith]; dsimp only [qTilde]
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      gcongr with i; exact energyGap_le_cube_sub_of_mem_energyRegion (hxy i)
    exact (h0_z.trans hz_le).trans hq_ge
  · have h0 := hq x (fun i ↦ x i ^ 3) fun i ↦
      pair_cube_mem_energyRegion_of_mem_unitReciprocalSet (hx i)
    rw [eval_map_energyReductionPolyWith] at h0; simpa using h0

/-- Equivalence `(i) ↔ (ii)` of the proof of Theorem 2 (`main.tex` lines 618–662): `p ≥ 0` on
`S^k` if and only if `energyReductionPoly p ≥ 0` on `R^k`. -/
theorem forall_unitReciprocalSet_nonneg_iff_energyRegion {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    (∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval x (p.map (Int.castRingHom ℝ))) ↔
    (∀ x y : Fin k → ℝ, (∀ i, (x i, y i) ∈ energyRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y) ((energyReductionPoly p).map (Int.castRingHom ℝ))) :=
  forall_unitReciprocalSet_nonneg_iff_energyRegion_of_le p le_rfl

private abbrev transportAddCommGroupAux {A B : Type*} [AddCommGroup A]
    [Zero B] [Add B] [Neg B] [Sub B] [SMul ℕ B] [SMul ℤ B] (e : A ≃ B)
    (h0 : e.symm 0 = 0) (hadd : ∀ x y : B, e.symm (x + y) = e.symm x + e.symm y)
    (hneg : ∀ x : B, e.symm (-x) = -e.symm x)
    (hsub : ∀ x y : B, e.symm (x - y) = e.symm x - e.symm y)
    (hnsmul : ∀ (x : B) (n : ℕ), e.symm (n • x) = n • e.symm x)
    (hzsmul : ∀ (x : B) (n : ℤ), e.symm (n • x) = n • e.symm x) : AddCommGroup B :=
  e.symm.injective.addCommGroup e.symm h0 hadd hneg hsub hnsmul hzsmul

private abbrev transportAddCommGroup {A : Type*} {B : Type*} [AddCommGroup A] (e : A ≃ B) :
    AddCommGroup B :=
  @transportAddCommGroupAux A B _ ⟨e 0⟩ ⟨fun x y ↦ e (e.symm x + e.symm y)⟩
    ⟨fun x ↦ e (-e.symm x)⟩ ⟨fun x y ↦ e (e.symm x - e.symm y)⟩
    ⟨fun n x ↦ e (n • e.symm x)⟩ ⟨fun n x ↦ e (n • e.symm x)⟩ e
    (e.symm_apply_apply 0) (fun _ _ ↦ e.symm_apply_apply _) (fun _ ↦ e.symm_apply_apply _)
    (fun _ _ ↦ e.symm_apply_apply _) (fun _ _ ↦ e.symm_apply_apply _)
    (fun _ _ ↦ e.symm_apply_apply _)

private def transportAddEquiv {A : Type*} {B : Type*} [AddCommGroup A] (e : A ≃ B) :
    @AddEquiv A B _ (transportAddCommGroup e).toAdd :=
  @AddEquiv.mk A B _ (transportAddCommGroup e).toAdd e fun _ _ ↦ congrArg e (by simp)

/-- Universe invariance of finite-abelian-group density-energy polynomial validity across `Type u`.
-/
theorem forall_subsetDensity_normAddEnergy_nonneg_iff_univ.{u} {k : ℕ}
    (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) :
    (∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ (A i).normAddEnergy))
        (q.map (Int.castRingHom ℝ))) ↔
    (∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ (A i).normAddEnergy))
        (q.map (Int.castRingHom ℝ))) := by
  refine ⟨fun hu G _ _ A ↦ ?_, fun h0 G _ _ A ↦ ?_⟩
  · let G' : Fin k → Type u := fun i ↦ ULift.{u} (G i)
    let e : ∀ i, G i ≃ G' i := fun _ ↦ Equiv.ulift.symm
    let instACG : ∀ i, AddCommGroup (G' i) := fun i ↦ transportAddCommGroup (e i)
    let instFin : ∀ i, Fintype (G' i) := fun i ↦ Fintype.ofEquiv (G i) (e i)
    let ae : ∀ i, @AddEquiv (G i) (G' i) _ (instACG i).toAdd := fun i ↦ transportAddEquiv (e i)
    let A' : ∀ i, Finset (G' i) := fun i ↦ (A i).map (ae i).toEmbedding
    have hval := @hu G' instACG instFin A'
    have hdens : (fun i ↦ @Finset.subsetDensity (G' i) (instFin i) (A' i)) =
        fun i ↦ (A i).subsetDensity := funext fun i ↦
      @Finset.subsetDensity_map_addEquiv (G i) (G' i) _ (instACG i).toAdd _ (instFin i) (ae i) (A i)
    have henergy : (fun i ↦ @Finset.normAddEnergy (G' i) (instACG i).toAdd (instFin i) (A' i)) =
        fun i ↦ (A i).normAddEnergy := funext fun i ↦
      @Finset.normAddEnergy_map_addEquiv (G i) (G' i) _ (instACG i).toAdd _ (instFin i) (ae i) (A i)
    rwa [hdens, henergy] at hval
  · let G₀ : Fin k → Type := fun i ↦ Fin (Fintype.card (G i))
    let e : ∀ i, G i ≃ G₀ i := fun i ↦ Fintype.equivFin (G i)
    let instACG : ∀ i, AddCommGroup (G₀ i) := fun i ↦ transportAddCommGroup (e i)
    let instFin : ∀ i, Fintype (G₀ i) := fun i ↦ Fintype.ofEquiv (G i) (e i)
    let ae : ∀ i, @AddEquiv (G i) (G₀ i) _ (instACG i).toAdd := fun i ↦ transportAddEquiv (e i)
    let A₀ : ∀ i, Finset (G₀ i) := fun i ↦ (A i).map (ae i).toEmbedding
    have hval := @h0 G₀ instACG instFin A₀
    have hdens : (fun i ↦ @Finset.subsetDensity (G₀ i) (instFin i) (A₀ i)) =
        fun i ↦ (A i).subsetDensity := funext fun i ↦
      @Finset.subsetDensity_map_addEquiv (G i) (G₀ i) _ (instACG i).toAdd _ (instFin i) (ae i) (A i)
    have henergy : (fun i ↦ @Finset.normAddEnergy (G₀ i) (instACG i).toAdd (instFin i) (A₀ i)) =
        fun i ↦ (A i).normAddEnergy := funext fun i ↦
      @Finset.normAddEnergy_map_addEquiv (G i) (G₀ i) _ (instACG i).toAdd _ (instFin i) (ae i) (A i)
    rwa [hdens, henergy] at hval

/-- Complete equivalence between `p ≥ 0` on `S^k` and `energyReductionPolyWith p M ≥ 0` over all
finite abelian groups for any `M ≥ energyPenaltyConst p`. -/
theorem forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy_of_le.{u} {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) {M : ℕ} (hM : energyPenaltyConst p ≤ M) :
    (∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval x (p.map (Int.castRingHom ℝ))) ↔
    (∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ (A i).normAddEnergy))
        ((energyReductionPolyWith p M).map (Int.castRingHom ℝ))) := by
  rw [forall_subsetDensity_normAddEnergy_nonneg_iff_univ.{u} (energyReductionPolyWith p M),
    forall_unitReciprocalSet_nonneg_iff_energyRegion_of_le p hM]
  refine ⟨fun hR G _ _ A ↦ hR _ _ fun i ↦ subsetDensity_normAddEnergy_mem_energyRegion (A i),
    fun hG x y hxy ↦ ?_⟩
  refine (forall_unitReciprocalSet_nonneg_iff_energyRegion_of_le p hM).mp (fun z hz ↦ ?_) x y hxy
  choose n hn hzeq using hz
  let G : Fin k → Type := fun i ↦ ZMod (n i)
  let instNZ : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
  let instFin : ∀ i, Fintype (G i) := fun i ↦ @ZMod.fintype (n i) (instNZ i)
  let A : ∀ i, Finset (G i) := fun _ ↦ {0}
  have hval := @hG G (fun i ↦ inferInstance) instFin A
  have hdens : (fun i ↦ @Finset.subsetDensity (G i) (instFin i) (A i)) = z := funext fun i ↦ by
    rw [hzeq i]; exact @Finset.subsetDensity_singleton_zero_zmod (n i) (instNZ i)
  have henergy : (fun i ↦ @Finset.normAddEnergy (G i) _ (instFin i) (A i)) =
      fun i ↦ z i ^ 3 := funext fun i ↦ by
    rw [hzeq i]; exact @Finset.normAddEnergy_singleton_zero_zmod (n i) (instNZ i)
  rw [hdens, henergy, eval_map_energyReductionPolyWith] at hval
  simpa using hval

/-- Complete equivalence between `p ≥ 0` on `S^k` and `energyReductionPoly p ≥ 0` over all finite
abelian groups (`main.tex` lines 663–671). -/
theorem forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy.{u} {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) :
    (∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval x (p.map (Int.castRingHom ℝ))) ↔
    (∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ (A i).normAddEnergy))
        ((energyReductionPoly p).map (Int.castRingHom ℝ))) :=
  forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy_of_le.{u} p le_rfl

/-- Equivalence `(ii) ↔ (iii)` between `energyReductionPoly p ≥ 0` on `R^k` and over all finite
abelian groups (`main.tex` lines 663–671). -/
theorem forall_energyRegion_nonneg_iff_subsetDensity_normAddEnergy.{u} {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) :
    (∀ x y : Fin k → ℝ, (∀ i, (x i, y i) ∈ energyRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y) ((energyReductionPoly p).map (Int.castRingHom ℝ))) ↔
    (∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ (A i).normAddEnergy))
        ((energyReductionPoly p).map (Int.castRingHom ℝ))) :=
  (forall_unitReciprocalSet_nonneg_iff_energyRegion p).symm.trans
    (forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy.{u} p)

end Papers.arxiv_2505_07378

end
