module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_02663.SiblingParamSeries

/-!
# Elimination of the Sibling Parity System, Eq. (7), and Specializations at `y = 1, 2`

This module formalizes Subsection 4.2 (and the solved-form equations of Subsection 4.1) of
Section 4 of David Serena and William J Buchanan, *Equivalence Classes Induced by
Binary Tree Isomorphism -- Generating Functions* (`arXiv:2503.02663v1`,
https://arxiv.org/abs/2503.02663), under standard Lean axioms:

1. Formal-inverse (`⁻¹`) and positive formal square-root (`mvPosSqrt`) forms of the coupled parity
   system for `Q`, `R`, `P`, `P₀`, and `P₁`, including common-denominator elimination for `P₀` and
   `P₁` (`((1 - x y R)^2 - x^2 y Q^2)⁻¹`) together with counterexamples at `(2, 0)` and `(3, 0)`
   refuting the unweighted denominator `(1 - x y R)^2 - x^2 Q^2` (see
   `README.md#formalization-notes`).
2. Ten-term expansion of `L(x, y)^2`, matching of squared and cross terms to eliminate `P₀`, `P₁`,
   `Q`, and `R`, derivation of the main bivariate functional equation Eq. (7)
   `L(x, y) = 1 + (x y / 2) L(x, y)^2 + x (1 - y / 2) L(x^2, y^2)` (along with its cleared forms),
   and uniqueness of formal power series solutions to Eq. (7).
3. Row-finite polynomial lift `siblingParamPolySeries : PowerSeries (Polynomial ℚ)` via
   `embedPolyPowerSeries` and formal evaluation `siblingParamEvalY y₀` at arbitrary `y₀ : ℚ`,
   specializing at `y = 1` to Etherington's equation Eq. (2) (`nonIsoBinaryTreeSeries`) and
   at `y = 2` to the Catalan equation Eq. (1) (`orderedBinaryTreeSeries`) and its closed
   radical form.

## Main declarations

* Formal inverses, square-root branch, and common-denominator elimination:
  `Papers.arxiv_2503_02663.siblingOddEvenSeries_eq_div`,
  `Papers.arxiv_2503_02663.sq_one_sub_X_mul_Y_mul_siblingOddOddSeries`,
  `Papers.arxiv_2503_02663.X_mul_Y_mul_siblingOddOddSeries_eq_one_sub_mvPosSqrt`,
  `Papers.arxiv_2503_02663.siblingEvenNodesSeries_eq_inv`,
  `Papers.arxiv_2503_02663.siblingEvenEvenSeries_eq_div`,
  `Papers.arxiv_2503_02663.siblingEvenOddSeries_eq_div`,
  `Papers.arxiv_2503_02663.siblingEvenEvenSeries_eq_elim_div`,
  `Papers.arxiv_2503_02663.siblingEvenOddSeries_eq_elim_div`,
  `Papers.arxiv_2503_02663.coeff_siblingEvenEvenSeries_ne_unweighted_denom_at_two_zero`,
  `Papers.arxiv_2503_02663.coeff_siblingEvenOddSeries_ne_unweighted_denom_at_three_zero`.
* Elimination, main functional equation Eq. (7), and uniqueness:
  `Papers.arxiv_2503_02663.siblingParamSeries_sq_eq`,
  `Papers.arxiv_2503_02663.X_mul_Y_mul_siblingParamSeries_sq_unreduced`,
  `Papers.arxiv_2503_02663.X_mul_Y_mul_siblingParamSeries_sq`,
  `Papers.arxiv_2503_02663.half_X_mul_Y_mul_siblingParamSeries_sq_add_one`,
  `Papers.arxiv_2503_02663.two_mul_siblingParamSeries_functional_eq`,
  `Papers.arxiv_2503_02663.siblingParamSeries_functional_eq`,
  `Papers.arxiv_2503_02663.siblingParamSeries_unique`.
* Row-finite polynomial lift and `y = 1, 2` specializations:
  `Papers.arxiv_2503_02663.siblingParamPolySeries`,
  `Papers.arxiv_2503_02663.embedPolyPowerSeries_siblingParamPolySeries`,
  `Papers.arxiv_2503_02663.siblingParamEvalY`,
  `Papers.arxiv_2503_02663.siblingParamEvalY_functional_eq`,
  `Papers.arxiv_2503_02663.siblingParamEvalY_one_functional_eq`,
  `Papers.arxiv_2503_02663.siblingParamEvalY_one_eq_nonIsoBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.siblingParamEvalY_two_functional_eq`,
  `Papers.arxiv_2503_02663.siblingParamEvalY_two_eq_orderedBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.two_mul_X_mul_siblingParamEvalY_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`), Subsection 4.2
(and solved forms on lines 537–557) of Section 4 (lines 535–675, Eq. (7)).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Local Bidegree and Substitution Helpers -/

section LocalHelpers

private noncomputable abbrev bideg (m k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single 1 k

private lemma bideg_apply_zero (m k : ℕ) : bideg m k 0 = m := by simp [bideg]

private lemma bideg_apply_one (m k : ℕ) : bideg m k 1 = k := by simp [bideg]

private lemma eq_bideg (d : Fin 2 →₀ ℕ) : d = bideg (d 0) (d 1) := by
  ext i; fin_cases i <;> simp [bideg]

private lemma bideg_eq_iff {m₁ k₁ m₂ k₂ : ℕ} :
    bideg m₁ k₁ = bideg m₂ k₂ ↔ m₁ = m₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ⟨by simpa [bideg] using Finsupp.ext_iff.mp h 0,
    by simpa [bideg] using Finsupp.ext_iff.mp h 1⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

private lemma coeff_X_zero_mul (φ : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 0 * φ) =
      if 1 ≤ d 0 then MvPowerSeries.coeff (bideg (d 0 - 1) (d 1)) φ else 0 := by
  rw [MvPowerSeries.X_def 0, MvPowerSeries.coeff_monomial_mul]
  have hle : Finsupp.single (0 : Fin 2) 1 ≤ d ↔ 1 ≤ d 0 := by
    rw [Finsupp.le_def]
    exact ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i <;> simp [h]⟩
  by_cases hd0 : 1 ≤ d 0
  · have h1 : Finsupp.single (0 : Fin 2) 1 ≤ d := hle.mpr hd0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd hd0 h,
      one_mul]
    have hidx : d - Finsupp.single 0 1 = bideg (d 0 - 1) (d 1) := by
      ext i; fin_cases i <;> simp [bideg]
    rw [hidx]
  · have h1 : ¬ Finsupp.single (0 : Fin 2) 1 ≤ d := fun h ↦ hd0 (hle.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h hd0]

private lemma coeff_X_one_mul (φ : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 1 * φ) =
      if 1 ≤ d 1 then MvPowerSeries.coeff (bideg (d 0) (d 1 - 1)) φ else 0 := by
  rw [MvPowerSeries.X_def 1, MvPowerSeries.coeff_monomial_mul]
  have hle : Finsupp.single (1 : Fin 2) 1 ≤ d ↔ 1 ≤ d 1 := by
    rw [Finsupp.le_def]
    exact ⟨fun h ↦ by simpa using h 1, fun h i ↦ by fin_cases i <;> simp [h]⟩
  by_cases hd1 : 1 ≤ d 1
  · have h1 : Finsupp.single (1 : Fin 2) 1 ≤ d := hle.mpr hd1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd hd1 h,
      one_mul]
    have hidx : d - Finsupp.single 1 1 = bideg (d 0) (d 1 - 1) := by
      ext i; fin_cases i <;> simp [bideg]
    rw [hidx]
  · have h1 : ¬ Finsupp.single (1 : Fin 2) 1 ≤ d := fun h ↦ hd1 (hle.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h hd1]

private lemma coeff_X_zero_mul_X_one_mul (φ : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 0 * MvPowerSeries.X 1 * φ) =
      if 1 ≤ d 0 ∧ 1 ≤ d 1 then MvPowerSeries.coeff (bideg (d 0 - 1) (d 1 - 1)) φ else 0 := by
  rw [mul_assoc, coeff_X_zero_mul]
  split_ifs with h0 h01 h01
  · rw [coeff_X_one_mul, bideg_apply_zero, bideg_apply_one,
      ite_eq_left_iff.mpr fun h ↦ absurd h01.2 h]
  · have h1 : ¬ (1 ≤ d 1) := fun h1 ↦ h01 ⟨h0, h1⟩
    rw [coeff_X_one_mul, bideg_apply_one, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  · exact absurd h01.1 h0
  · rfl

private lemma coeff_mul_eq_sum_range (φ ψ : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (φ * ψ) =
      ∑ i ∈ Finset.range (d 0 + 1), ∑ j ∈ Finset.range (d 1 + 1),
        MvPowerSeries.coeff (bideg i j) φ *
          MvPowerSeries.coeff (bideg (d 0 - i) (d 1 - j)) ψ := by
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun ij _ ↦ (bideg ij.1 ij.2, bideg (d 0 - ij.1) (d 1 - ij.2)))
    ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range] at hij
    rw [Finset.mem_antidiagonal]
    ext s; fin_cases s <;> simp [bideg] <;> omega
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    obtain ⟨hi, hj⟩ := bideg_eq_iff.mp (Prod.mk.inj h).1
    exact Prod.ext hi hj
  · rintro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    have hp0 : p₁ 0 + p₂ 0 = d 0 := by simpa using Finsupp.ext_iff.mp hp 0
    have hp1 : p₁ 1 + p₂ 1 = d 1 := by simpa using Finsupp.ext_iff.mp hp 1
    refine ⟨(p₁ 0, p₁ 1), by simp only [Finset.mem_product, Finset.mem_range]; omega, ?_⟩
    refine Prod.ext (eq_bideg p₁).symm ?_
    rw [eq_bideg p₂, show d 0 - p₁ 0 = p₂ 0 by omega, show d 1 - p₁ 1 = p₂ 1 by omega]
  · rintro ⟨i, j⟩ _; rfl

private lemma hasSubst_X_pow_pair {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a, MvPowerSeries.X 1 ^ b] := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ ?_
  fin_cases i <;> simp [ha, hb]

private lemma coeff_prod_X_pow_pair {a b : ℕ} (d e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (d.prod fun s k ↦
          (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a, MvPowerSeries.X 1 ^ b] s) ^ k) =
      if e = bideg (a * d 0) (b * d 1) then 1 else 0 := by
  have hprod :
      (d.prod fun s k ↦
        (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a, MvPowerSeries.X 1 ^ b] s) ^ k) =
      MvPowerSeries.monomial (bideg (a * d 0) (b * d 1)) (1 : ℚ) := by
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← pow_mul, ← pow_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [hprod, MvPowerSeries.coeff_monomial]

private lemma coeff_subst_X_pow_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (φ : MvPowerSeries (Fin 2) ℚ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (φ.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a, MvPowerSeries.X 1 ^ b]) =
      if a ∣ e 0 ∧ b ∣ e 1 then MvPowerSeries.coeff (bideg (e 0 / a) (e 1 / b)) φ else 0 := by
  rw [MvPowerSeries.coeff_subst (hasSubst_X_pow_pair (by omega) (by omega))]
  simp only [smul_eq_mul, coeff_prod_X_pow_pair]
  split_ifs with hdvd
  · rcases hdvd with ⟨⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩⟩
    have hdiv0 : e 0 / a = q₀ := by rw [hq₀, Nat.mul_div_cancel_left _ ha]
    have hdiv1 : e 1 / b = q₁ := by rw [hq₁, Nat.mul_div_cancel_left _ hb]
    rw [hdiv0, hdiv1, finsum_eq_single _ (bideg q₀ q₁)]
    · have he : e = bideg (a * bideg q₀ q₁ 0) (b * bideg q₀ q₁ 1) := by
        rw [eq_bideg e, bideg_apply_zero, bideg_apply_one, hq₀, hq₁]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, mul_one]
    · intro d hd
      have hne : e ≠ bideg (a * d 0) (b * d 1) := by
        intro heq; apply hd; rw [eq_bideg d]
        have h0 : e 0 = a * d 0 := by simpa [bideg] using Finsupp.ext_iff.mp heq 0
        have h1 : e 1 = b * d 1 := by simpa [bideg] using Finsupp.ext_iff.mp heq 1
        rw [hq₀] at h0; rw [hq₁] at h1
        rw [Nat.mul_left_cancel ha h0.symm, Nat.mul_left_cancel hb h1.symm]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    have hne : e ≠ bideg (a * d 0) (b * d 1) := by
      intro heq; apply hdvd
      exact ⟨⟨d 0, by simpa [bideg] using Finsupp.ext_iff.mp heq 0⟩,
        ⟨d 1, by simpa [bideg] using Finsupp.ext_iff.mp heq 1⟩⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

private lemma two_mul_half_smul (φ : MvPowerSeries (Fin 2) ℚ) :
    2 * ((1 / 2 : ℚ) • φ) = φ := by
  rw [MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_ofNat MvPowerSeries.C 2, ← map_mul]
  norm_num

end LocalHelpers

/-! ### Formal Inverses, Square-Root Branch, and Elimination to the Main Functional Equation -/

section SummaryAndElimination

/-- Solved formal-inverse form for `Q(x, y)`:
`Q = (L + y P₀ P₁) * (1 - x y R)⁻¹`. -/
theorem siblingOddEvenSeries_eq_div :
    siblingOddEvenSeries =
      (siblingParamSeries + MvPowerSeries.X 1 * siblingEvenEvenSeries * siblingEvenOddSeries) *
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  linear_combination siblingOddEvenSeries_eq

/-- Squared quadratic relation for `R(x, y)`:
`(1 - x y R)^2 = 1 - x y (-L + x Q^2 + P₀^2 + y P₁^2)`. -/
theorem sq_one_sub_X_mul_Y_mul_siblingOddOddSeries :
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 =
      1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (-siblingParamSeries + MvPowerSeries.X 0 * siblingOddEvenSeries ^ 2 +
          siblingEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingEvenOddSeries ^ 2) := by
  have h2R :
      2 * siblingOddOddSeries =
        -siblingParamSeries +
          MvPowerSeries.X 0 *
            (siblingOddEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingOddOddSeries ^ 2) +
          siblingEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingEvenOddSeries ^ 2 := by
    conv_lhs => rw [siblingOddOddSeries_eq]
    exact two_mul_half_smul _
  linear_combination -MvPowerSeries.X 0 * MvPowerSeries.X 1 * h2R

/-- Positive-branch formal-square-root formula for `x y R(x, y)`:
`x y R = 1 - mvPosSqrt (1 - x y (-L + x Q^2 + P₀^2 + y P₁^2))`. -/
theorem X_mul_Y_mul_siblingOddOddSeries_eq_one_sub_mvPosSqrt :
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries =
      1 - mvPosSqrt
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          (-siblingParamSeries + MvPowerSeries.X 0 * siblingOddEvenSeries ^ 2 +
            siblingEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingEvenOddSeries ^ 2)) := by
  have hsqrt := sub_eq_mvPosSqrt_of_sq_eq
    (A := (1 : MvPowerSeries (Fin 2) ℚ))
    (B := MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries)
    (by simp) (by simp) sq_one_sub_X_mul_Y_mul_siblingOddOddSeries
  linear_combination -hsqrt

/-- Cleared multiplicative form of `P(x, y) = (1 - x y (Q(x, y^2) + y R(x, y^2)))⁻¹`. -/
theorem siblingEvenNodesSeries_mul_one_sub :
    siblingEvenNodesSeries *
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          (siblingOddEvenSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] +
            MvPowerSeries.X 1 *
              siblingOddOddSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2])) =
      1 := by
  let a : Fin 2 → MvPowerSeries (Fin 2) ℚ := ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2]
  have ha : MvPowerSeries.HasSubst a := by
    rw [show a = ![MvPowerSeries.X 0 ^ 1, MvPowerSeries.X 1 ^ 2] by simp [a, pow_one]]
    exact hasSubst_X_pow_pair (by omega) (by omega)
  have hx0 :
      MvPowerSeries.subst a (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.X 0 := by
    simp [MvPowerSeries.subst_X ha, a]
  have hx1 :
      MvPowerSeries.subst a (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) =
        MvPowerSeries.X 1 ^ 2 := by
    simp [MvPowerSeries.subst_X ha, a]
  have hp0 := congrArg (MvPowerSeries.substAlgHom ha) siblingEvenEvenSeries_eq
  have hp1 := congrArg (MvPowerSeries.substAlgHom ha) siblingEvenOddSeries_eq
  simp only [map_add, map_mul, map_one, MvPowerSeries.substAlgHom_apply, hx0, hx1] at hp0 hp1
  have hev : siblingEvenNodesSeries =
      siblingEvenEvenSeries.subst a + MvPowerSeries.X 1 * siblingEvenOddSeries.subst a :=
    siblingEvenNodesSeries_eq
  change (siblingEvenNodesSeries) *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (siblingOddEvenSeries.subst a + MvPowerSeries.X 1 * siblingOddOddSeries.subst a)) = 1
  rw [hev]
  linear_combination hp0 + MvPowerSeries.X 1 * hp1

/-- Formal-inverse formula `P(x, y) = (1 - x y (Q(x, y^2) + y R(x, y^2)))⁻¹`. -/
theorem siblingEvenNodesSeries_eq_inv :
    siblingEvenNodesSeries =
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (siblingOddEvenSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] +
           MvPowerSeries.X 1 *
             siblingOddOddSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2]))⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact siblingEvenNodesSeries_mul_one_sub

/-- Formal-inverse equation `P₀(x, y) = (1 + x y Q P₁) * (1 - x y R)⁻¹`. -/
theorem siblingEvenEvenSeries_eq_div :
    siblingEvenEvenSeries =
      (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddEvenSeries * siblingEvenOddSeries) *
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  linear_combination siblingEvenEvenSeries_eq

/-- Formal-inverse equation `P₁(x, y) = (x P₀ Q) * (1 - x y R)⁻¹`. -/
theorem siblingEvenOddSeries_eq_div :
    siblingEvenOddSeries =
      (MvPowerSeries.X 0 * siblingEvenEvenSeries * siblingOddEvenSeries) *
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  linear_combination siblingEvenOddSeries_eq

/-- Cleared common-denominator elimination for `P₀(x, y)`:
`((1 - x y R)^2 - x^2 y Q^2) * P₀ = 1 - x y R`. -/
theorem siblingEvenEvenSeries_mul_elim_denom :
    ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * siblingOddEvenSeries ^ 2) *
      siblingEvenEvenSeries =
      1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries := by
  linear_combination
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) * siblingEvenEvenSeries_eq +
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddEvenSeries * siblingEvenOddSeries_eq

/-- Cleared common-denominator elimination for `P₁(x, y)`:
`((1 - x y R)^2 - x^2 y Q^2) * P₁ = x Q`. -/
theorem siblingEvenOddSeries_mul_elim_denom :
    ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * siblingOddEvenSeries ^ 2) *
      siblingEvenOddSeries =
      MvPowerSeries.X 0 * siblingOddEvenSeries := by
  linear_combination
    MvPowerSeries.X 0 * siblingOddEvenSeries * siblingEvenEvenSeries_eq +
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) * siblingEvenOddSeries_eq

/-- Eliminated formal-inverse expression for `P₀(x, y)` with common denominator
`(1 - x y R)^2 - x^2 y Q^2`. -/
theorem siblingEvenEvenSeries_eq_elim_div :
    siblingEvenEvenSeries =
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) *
        ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
          MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * siblingOddEvenSeries ^ 2)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  linear_combination siblingEvenEvenSeries_mul_elim_denom

/-- Eliminated formal-inverse expression for `P₁(x, y)` with common denominator
`(1 - x y R)^2 - x^2 y Q^2`. -/
theorem siblingEvenOddSeries_eq_elim_div :
    siblingEvenOddSeries =
      (MvPowerSeries.X 0 * siblingOddEvenSeries) *
        ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
          MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * siblingOddEvenSeries ^ 2)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  linear_combination siblingEvenOddSeries_mul_elim_denom

/-- Counterexample at bidegree `(2, 0)` (`Finsupp.single 0 2`): omitting the factor `y = X 1` in
front of `x^2 Q^2` in the eliminated denominator for `P₀(x, y)` disagrees with
`siblingEvenEvenSeries` at `x^2 y^0`. -/
theorem coeff_siblingEvenEvenSeries_ne_unweighted_denom_at_two_zero :
    MvPowerSeries.coeff (Finsupp.single 0 2) siblingEvenEvenSeries ≠
      MvPowerSeries.coeff (Finsupp.single 0 2)
        ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) *
          ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
            MvPowerSeries.X 0 ^ 2 * siblingOddEvenSeries ^ 2)⁻¹) := by
  let D_bad : MvPowerSeries (Fin 2) ℚ :=
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
      MvPowerSeries.X 0 ^ 2 * siblingOddEvenSeries ^ 2
  have hD_bad0 : MvPowerSeries.constantCoeff D_bad = 1 := by simp [D_bad]
  have hD_inv : D_bad * D_bad⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel D_bad (by rw [hD_bad0]; exact one_ne_zero)
  have hdiff :
      siblingEvenEvenSeries -
          (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) * D_bad⁻¹ =
        -(MvPowerSeries.X 0 ^ 2 *
          ((1 - MvPowerSeries.X 1) * siblingOddEvenSeries ^ 2 * siblingEvenEvenSeries *
            D_bad⁻¹)) := by
    have heq_elim := siblingEvenEvenSeries_mul_elim_denom
    have hD_rel :
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
            MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * siblingOddEvenSeries ^ 2 =
          D_bad + MvPowerSeries.X 0 ^ 2 * (1 - MvPowerSeries.X 1) * siblingOddEvenSeries ^ 2 := by
      dsimp only [D_bad]; ring
    rw [hD_rel] at heq_elim
    linear_combination D_bad⁻¹ * heq_elim - siblingEvenEvenSeries * hD_inv
  intro heq
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 2)) hdiff
  rw [map_sub, heq, sub_self, map_neg, MvPowerSeries.X_pow_eq 0 2,
    MvPowerSeries.coeff_monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, tsub_self,
    one_mul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  simp only [map_mul, map_sub, map_one, map_pow, MvPowerSeries.constantCoeff_X,
    constantCoeff_siblingOddEvenSeries, constantCoeff_siblingEvenEvenSeries,
    MvPowerSeries.constantCoeff_inv, hD_bad0] at hc
  norm_num at hc

/-- Omitting the factor `y = X 1` in front of `x^2 Q^2` fails as an identity for
`siblingEvenEvenSeries`. -/
theorem siblingEvenEvenSeries_ne_unweighted_denom :
    siblingEvenEvenSeries ≠
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) *
        ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
           MvPowerSeries.X 0 ^ 2 * siblingOddEvenSeries ^ 2)⁻¹ :=
  fun h ↦ coeff_siblingEvenEvenSeries_ne_unweighted_denom_at_two_zero (congrArg _ h)

/-- Counterexample at bidegree `(3, 0)` (`Finsupp.single 0 3`): omitting the factor `y = X 1` in
front of `x^2 Q^2` in the eliminated denominator for `P₁(x, y)` disagrees with
`siblingEvenOddSeries` at `x^3 y^0`. -/
theorem coeff_siblingEvenOddSeries_ne_unweighted_denom_at_three_zero :
    MvPowerSeries.coeff (Finsupp.single 0 3) siblingEvenOddSeries ≠
      MvPowerSeries.coeff (Finsupp.single 0 3)
        ((MvPowerSeries.X 0 * siblingOddEvenSeries) *
          ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
            MvPowerSeries.X 0 ^ 2 * siblingOddEvenSeries ^ 2)⁻¹) := by
  let U : MvPowerSeries (Fin 2) ℚ :=
    1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries
  let D_bad : MvPowerSeries (Fin 2) ℚ := U ^ 2 - MvPowerSeries.X 0 ^ 2 * siblingOddEvenSeries ^ 2
  have hU0 : MvPowerSeries.constantCoeff U = 1 := by simp [U]
  have hD_bad0 : MvPowerSeries.constantCoeff D_bad = 1 := by simp [D_bad, hU0]
  have hD_inv : D_bad * D_bad⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel D_bad (by rw [hD_bad0]; exact one_ne_zero)
  have hdiff :
      siblingEvenOddSeries - (MvPowerSeries.X 0 * siblingOddEvenSeries) * D_bad⁻¹ =
        -(MvPowerSeries.X 0 ^ 3 *
          ((1 - MvPowerSeries.X 1) * siblingOddEvenSeries ^ 3 * siblingEvenEvenSeries *
            U⁻¹ * D_bad⁻¹)) := by
    have h1 :
        siblingEvenOddSeries - (MvPowerSeries.X 0 * siblingOddEvenSeries) * D_bad⁻¹ =
          -(MvPowerSeries.X 0 ^ 2 *
            ((1 - MvPowerSeries.X 1) * siblingOddEvenSeries ^ 2 * siblingEvenOddSeries *
              D_bad⁻¹)) := by
      have heq_elim := siblingEvenOddSeries_mul_elim_denom
      have hD_rel :
          (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
              MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * siblingOddEvenSeries ^ 2 =
            D_bad + MvPowerSeries.X 0 ^ 2 * (1 - MvPowerSeries.X 1) *
              siblingOddEvenSeries ^ 2 := by
        dsimp only [D_bad, U]; ring
      rw [hD_rel] at heq_elim
      linear_combination D_bad⁻¹ * heq_elim - siblingEvenOddSeries * hD_inv
    rw [h1, siblingEvenOddSeries_eq_div]
    dsimp only [U]
    ring
  intro heq
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 3)) hdiff
  rw [map_sub, heq, sub_self, map_neg, MvPowerSeries.X_pow_eq 0 3,
    MvPowerSeries.coeff_monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, tsub_self,
    one_mul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  simp only [map_mul, map_sub, map_one, map_pow, MvPowerSeries.constantCoeff_X,
    constantCoeff_siblingOddEvenSeries, constantCoeff_siblingEvenEvenSeries,
    MvPowerSeries.constantCoeff_inv, hU0, hD_bad0] at hc
  norm_num at hc

/-- Omitting the factor `y = X 1` in front of `x^2 Q^2` fails as an identity for
`siblingEvenOddSeries`. -/
theorem siblingEvenOddSeries_ne_unweighted_denom :
    siblingEvenOddSeries ≠
      (MvPowerSeries.X 0 * siblingOddEvenSeries) *
        ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries) ^ 2 -
          MvPowerSeries.X 0 ^ 2 * siblingOddEvenSeries ^ 2)⁻¹ :=
  fun h ↦ coeff_siblingEvenOddSeries_ne_unweighted_denom_at_three_zero (congrArg _ h)

/-- Ten-term squared expansion of `L(x, y)^2` in terms of `P₀, P₁, Q, R` at `(x^2, y^2)`. -/
theorem siblingParamSeries_sq_eq :
    let a : Fin 2 → MvPowerSeries (Fin 2) ℚ := ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]
    siblingParamSeries ^ 2 =
      (siblingEvenEvenSeries.subst a) ^ 2 +
        MvPowerSeries.X 1 ^ 2 * (siblingEvenOddSeries.subst a) ^ 2 +
        MvPowerSeries.X 0 ^ 2 * (siblingOddEvenSeries.subst a) ^ 2 +
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * (siblingOddOddSeries.subst a) ^ 2 +
        2 * MvPowerSeries.X 1 * (siblingEvenEvenSeries.subst a) *
          (siblingEvenOddSeries.subst a) +
        2 * MvPowerSeries.X 0 * (siblingEvenEvenSeries.subst a) *
          (siblingOddEvenSeries.subst a) +
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * (siblingEvenEvenSeries.subst a) *
          (siblingOddOddSeries.subst a) +
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * (siblingEvenOddSeries.subst a) *
          (siblingOddEvenSeries.subst a) +
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * (siblingEvenOddSeries.subst a) *
          (siblingOddOddSeries.subst a) +
        2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * (siblingOddEvenSeries.subst a) *
          (siblingOddOddSeries.subst a) := by
  dsimp only
  conv_lhs => rw [siblingParamSeries_eq_four_parts]
  ring

/-- Cleared squared-and-cross-term substitution identity for `x y L(x, y)^2`:
`x y L(x, y)^2 = 2 x y R(x^2, y^2) + x y L(x^2, y^2) + 2 x (Q(x^2, y^2) - L(x^2, y^2))
  + 2 y P₁(x^2, y^2) + 2 (P₀(x^2, y^2) - 1)`. -/
theorem X_mul_Y_mul_siblingParamSeries_sq_unreduced :
    let a : Fin 2 → MvPowerSeries (Fin 2) ℚ := ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingParamSeries ^ 2 =
      2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries.subst a +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingParamSeries.subst a +
        2 * MvPowerSeries.X 0 * (siblingOddEvenSeries.subst a - siblingParamSeries.subst a) +
        2 * MvPowerSeries.X 1 * siblingEvenOddSeries.subst a +
        2 * (siblingEvenEvenSeries.subst a - 1) := by
  intro a
  have ha : MvPowerSeries.HasSubst a := hasSubst_X_pow_pair (by omega) (by omega)
  have hx0 :
      MvPowerSeries.subst a (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) =
        MvPowerSeries.X 0 ^ 2 := by
    simp [MvPowerSeries.subst_X ha, a]
  have hx1 :
      MvPowerSeries.subst a (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) =
        MvPowerSeries.X 1 ^ 2 := by
    simp [MvPowerSeries.subst_X ha, a]
  have h2R :
      2 * siblingOddOddSeries =
        -siblingParamSeries +
          MvPowerSeries.X 0 *
            (siblingOddEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingOddOddSeries ^ 2) +
          siblingEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingEvenOddSeries ^ 2 := by
    conv_lhs => rw [siblingOddOddSeries_eq]
    exact two_mul_half_smul _
  have hq2 := congrArg (MvPowerSeries.substAlgHom ha) siblingOddEvenSeries_eq
  have hr2 := congrArg (MvPowerSeries.substAlgHom ha) h2R
  have hp02 := congrArg (MvPowerSeries.substAlgHom ha) siblingEvenEvenSeries_eq
  have hp12 := congrArg (MvPowerSeries.substAlgHom ha) siblingEvenOddSeries_eq
  simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat,
    MvPowerSeries.substAlgHom_apply, hx0, hx1] at hq2 hr2 hp02 hp12
  have hl :
      siblingParamSeries =
        siblingEvenEvenSeries.subst a + MvPowerSeries.X 1 * siblingEvenOddSeries.subst a +
          MvPowerSeries.X 0 * siblingOddEvenSeries.subst a +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries.subst a :=
    siblingParamSeries_eq_four_parts
  linear_combination
    MvPowerSeries.X 0 * MvPowerSeries.X 1 *
      (siblingEvenEvenSeries.subst a + MvPowerSeries.X 1 * siblingEvenOddSeries.subst a +
        MvPowerSeries.X 0 * siblingOddEvenSeries.subst a +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddOddSeries.subst a +
        siblingParamSeries) * hl -
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * hr2 -
    2 * MvPowerSeries.X 0 * hq2 - 2 * hp02 - 2 * MvPowerSeries.X 1 * hp12

/-- Cleared cross-term elimination identity:
`x y L(x, y)^2 = 2 L(x, y) + x y L(x^2, y^2) - 2 x L(x^2, y^2) - 2`. -/
theorem X_mul_Y_mul_siblingParamSeries_sq :
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingParamSeries ^ 2 =
      2 * siblingParamSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] -
        2 * MvPowerSeries.X 0 *
          siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] - 2 := by
  have hunred := X_mul_Y_mul_siblingParamSeries_sq_unreduced
  dsimp only at hunred
  linear_combination hunred - 2 * siblingParamSeries_eq_four_parts

/-- Halved rearrangement `(x y / 2) L(x, y)^2 + 1 = L(x, y) + x (y / 2 - 1) L(x^2, y^2)`. -/
theorem half_X_mul_Y_mul_siblingParamSeries_sq_add_one :
    (1 / 2 : ℚ) • (MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingParamSeries ^ 2) + 1 =
      siblingParamSeries +
        MvPowerSeries.X 0 * ((1 / 2 : ℚ) • MvPowerSeries.X 1 - 1) *
          siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  have hhalf : MvPowerSeries.C (1 / 2 : ℚ) * 2 = (1 : MvPowerSeries (Fin 2) ℚ) := by
    rw [← map_ofNat MvPowerSeries.C 2, ← map_mul]
    norm_num
  simp only [MvPowerSeries.smul_eq_C_mul]
  linear_combination
    MvPowerSeries.C (1 / 2 : ℚ) * X_mul_Y_mul_siblingParamSeries_sq +
      (siblingParamSeries -
        MvPowerSeries.X 0 *
          siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] - 1) * hhalf

/-- Expanded form `L(x, y) = 1 + (x y / 2) L(x, y)^2 + x L(x^2, y^2) - (x y / 2) L(x^2, y^2)`. -/
theorem siblingParamSeries_eq_one_add_expanded :
    siblingParamSeries =
      1 + (1 / 2 : ℚ) • (MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingParamSeries ^ 2) +
        MvPowerSeries.X 0 *
          siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] -
        (1 / 2 : ℚ) •
          (MvPowerSeries.X 0 * MvPowerSeries.X 1 *
            siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) := by
  have h := half_X_mul_Y_mul_siblingParamSeries_sq_add_one
  simp only [MvPowerSeries.smul_eq_C_mul] at h ⊢
  linear_combination -h

/-- Cleared integer-coefficient form of the bivariate functional equation:
`2 L(x, y) = 2 + x y L(x, y)^2 + x (2 - y) L(x^2, y^2)`. -/
theorem two_mul_siblingParamSeries_functional_eq :
    2 * siblingParamSeries =
      2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingParamSeries ^ 2 +
        MvPowerSeries.X 0 * (2 - MvPowerSeries.X 1) *
          siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  linear_combination -X_mul_Y_mul_siblingParamSeries_sq

/-- Main bivariate functional equation for `L(x, y)`:
`L(x, y) = 1 + (x y / 2) L(x, y)^2 + x (1 - y / 2) L(x^2, y^2)`. -/
theorem siblingParamSeries_functional_eq :
    siblingParamSeries =
      1 + (1 / 2 : ℚ) • (MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingParamSeries ^ 2) +
        MvPowerSeries.X 0 * (1 - (1 / 2 : ℚ) • MvPowerSeries.X 1) *
          siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  conv_lhs => rw [siblingParamSeries_eq_one_add_expanded]
  simp only [MvPowerSeries.smul_eq_C_mul]
  ring

/-- Uniqueness of formal power series solutions `F : MvPowerSeries (Fin 2) ℚ` to
`F(x, y) = 1 + (x y / 2) F(x, y)^2 + x (1 - y / 2) F(x^2, y^2)`. -/
theorem siblingParamSeries_unique {F : MvPowerSeries (Fin 2) ℚ}
    (hF : F =
      1 + (1 / 2 : ℚ) • (MvPowerSeries.X 0 * MvPowerSeries.X 1 * F ^ 2) +
        MvPowerSeries.X 0 * (1 - (1 / 2 : ℚ) • MvPowerSeries.X 1) *
          F.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) :
    F = siblingParamSeries := by
  have hall : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, d 0 = n →
      MvPowerSeries.coeff d F = MvPowerSeries.coeff d siblingParamSeries := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd0
      have hdF := congrArg (MvPowerSeries.coeff d) hF
      have hdL := congrArg (MvPowerSeries.coeff d) siblingParamSeries_functional_eq
      rw [hdF, hdL]
      cases n with
      | zero =>
        have hnot1 : ¬ (1 ≤ d 0) := by omega
        have hnot11 : ¬ (1 ≤ d 0 ∧ 1 ≤ d 1) := fun h ↦ hnot1 h.1
        rw [map_add, map_add, MvPowerSeries.coeff_smul, coeff_X_zero_mul_X_one_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot11, mul_zero, add_zero, mul_assoc,
          coeff_X_zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, add_zero,
          map_add, map_add, MvPowerSeries.coeff_smul, coeff_X_zero_mul_X_one_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot11, mul_zero, add_zero, mul_assoc,
          coeff_X_zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, add_zero]
      | succ m =>
        have h10 : 1 ≤ d 0 := by omega
        have hsub0 : d 0 - 1 = m := by omega
        rw [map_add, map_add, MvPowerSeries.coeff_smul, coeff_X_zero_mul_X_one_mul,
          mul_assoc, coeff_X_zero_mul, ite_eq_left_iff.mpr fun h ↦ absurd h10 h, hsub0,
          map_add, map_add, MvPowerSeries.coeff_smul, coeff_X_zero_mul_X_one_mul,
          mul_assoc, coeff_X_zero_mul, ite_eq_left_iff.mpr fun h ↦ absurd h10 h, hsub0]
        congr 1
        · congr 2
          split_ifs with h11
          · rw [sq, sq, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
            simp only [bideg_apply_zero, bideg_apply_one]
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [ih i (by omega) _ (bideg_apply_zero _ _),
              ih (m - i) (by omega) _ (bideg_apply_zero _ _)]
          · rfl
        · rw [sub_mul, one_mul, smul_mul_assoc, map_sub, MvPowerSeries.coeff_smul,
            coeff_X_one_mul, sub_mul, one_mul, smul_mul_assoc, map_sub,
            MvPowerSeries.coeff_smul, coeff_X_one_mul]
          have hsub_eq : ∀ k : ℕ,
              MvPowerSeries.coeff (bideg m k)
                  (F.subst
                    ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2]) =
                MvPowerSeries.coeff (bideg m k)
                  (siblingParamSeries.subst
                    ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2,
                      MvPowerSeries.X 1 ^ 2]) := by
            intro k
            rw [coeff_subst_X_pow_pair (by omega) (by omega),
              coeff_subst_X_pow_pair (by omega) (by omega), bideg_apply_zero, bideg_apply_one]
            split_ifs with hdvd
            · exact ih (m / 2) (by omega) _ (bideg_apply_zero _ _)
            · rfl
          rw [hsub_eq]
          congr 2
          split_ifs with hk
          · rw [bideg_apply_zero]; exact hsub_eq _
          · rfl
  ext d
  exact hall (d 0) d rfl

end SummaryAndElimination

/-! ### Row-Finite Specializations at `y = 1` and `y = 2` -/

section Specializations

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℚ k) f s

/-- Row-finite bivariate lift of `L(x, y)` in `PowerSeries (Polynomial ℚ)` (`ℚ[y]⟦x⟧`), with
`n`-th coefficient `∑_{ℓ=0}^n K_{n, ℓ} y^ℓ`. -/
noncomputable def siblingParamPolySeries : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n ↦
    ∑ ℓ ∈ Finset.range (n + 1), Polynomial.monomial ℓ (siblingParamCount n ℓ : ℚ)

/-- Definitional unfolding of `siblingParamPolySeries`. -/
theorem siblingParamPolySeries_def :
    siblingParamPolySeries =
      PowerSeries.mk fun n ↦
        ∑ ℓ ∈ Finset.range (n + 1), Polynomial.monomial ℓ (siblingParamCount n ℓ : ℚ) := by
  rfl

/-- `n`-th coefficient of `siblingParamPolySeries`. -/
@[simp, grind =]
theorem coeff_siblingParamPolySeries (n : ℕ) :
    PowerSeries.coeff n siblingParamPolySeries =
      ∑ ℓ ∈ Finset.range (n + 1), Polynomial.monomial ℓ (siblingParamCount n ℓ : ℚ) := by
  simp [siblingParamPolySeries_def]

/-- `embedPolyPowerSeries` sends `siblingParamPolySeries` to `siblingParamSeries` (`L(x, y)`). -/
@[simp, grind =]
theorem embedPolyPowerSeries_siblingParamPolySeries :
    embedPolyPowerSeries siblingParamPolySeries = siblingParamSeries := by
  ext d
  rw [coeff_embedPolyPowerSeries, coeff_siblingParamPolySeries, coeff_siblingParamSeries,
    poly_coeff_sum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hd : d 1 ≤ d 0
  · rw [Finset.sum_eq_single (d 1)]
    · simp
    · intro ℓ _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      simp [siblingParamCount_eq_zero_of_lt (by omega : d 0 < d 1)]
    · intro ℓ hℓ
      have hne : ℓ ≠ d 1 := by have := Finset.mem_range.mp hℓ; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

private noncomputable def polySubstY2 : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

private lemma coeff_polySubstY2_row (m k : ℕ) :
    (polySubstY2 (PowerSeries.coeff m siblingParamPolySeries)).coeff k =
      if 2 ∣ k then (siblingParamCount m (k / 2) : ℚ) else 0 := by
  rw [coeff_siblingParamPolySeries, map_sum, poly_coeff_sum]
  have hterm : ∀ ℓ : ℕ,
      (polySubstY2 (Polynomial.monomial ℓ (siblingParamCount m ℓ : ℚ))).coeff k =
        if 2 * ℓ = k then (siblingParamCount m ℓ : ℚ) else 0 := by
    intro ℓ
    simp only [polySubstY2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
  simp only [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨l, rfl⟩
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    by_cases hlm : l ≤ m
    · rw [Finset.sum_eq_single l]
      · simp
      · intro ℓ _ hne
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (by omega))
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        simp [siblingParamCount_eq_zero_of_lt (by omega : m < l)]
      · intro ℓ hℓ
        have hlt := Finset.mem_range.mp hℓ
        exact ite_eq_right_iff.mpr fun h ↦ by omega
  · refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hdvd ⟨ℓ, h.symm⟩)

private lemma embedPolyPowerSeries_subst_two_two :
    embedPolyPowerSeries
        ((siblingParamPolySeries.map polySubstY2).subst (PowerSeries.X ^ 2)) =
      siblingParamSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  ext d
  rw [coeff_embedPolyPowerSeries, PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0),
    coeff_subst_X_pow_pair (by omega) (by omega)]
  simp only [bideg_apply_zero, bideg_apply_one, coeff_siblingParamSeries, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coeff_map]
  by_cases h0 : 2 ∣ d 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, coeff_polySubstY2_row]
    by_cases h1 : 2 ∣ d 1
    · have h01 : 2 ∣ d 0 ∧ 2 ∣ d 1 := ⟨h0, h1⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h01 h]
    · have h01 : ¬ (2 ∣ d 0 ∧ 2 ∣ d 1) := fun h ↦ h1 h.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h01]
  · have h01 : ¬ (2 ∣ d 0 ∧ 2 ∣ d 1) := fun h ↦ h0 h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Polynomial.coeff_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h h01]

private lemma siblingParamPolySeries_functional_eq :
    siblingParamPolySeries =
      1 + PowerSeries.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) *
          PowerSeries.X * siblingParamPolySeries ^ 2 +
        PowerSeries.C (1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) *
          PowerSeries.X *
          (siblingParamPolySeries.map polySubstY2).subst (PowerSeries.X ^ 2) := by
  apply embedPolyPowerSeries_injective
  simp only [map_add, map_mul, map_one, map_sub, map_pow, embedPolyPowerSeries_C_C,
    embedPolyPowerSeries_C_X, embedPolyPowerSeries_X, embedPolyPowerSeries_siblingParamPolySeries,
    embedPolyPowerSeries_subst_two_two]
  conv_lhs => rw [siblingParamSeries_functional_eq]
  simp only [MvPowerSeries.smul_eq_C_mul]
  ring

/-- Formal evaluation `L(x, y₀) = ∑_{n ≥ 0} (∑_{ℓ=0}^n K_{n, ℓ} y₀^ℓ) x^n` in `PowerSeries ℚ`
at any parameter `y₀ : ℚ`. -/
noncomputable def siblingParamEvalY (y₀ : ℚ) : PowerSeries ℚ :=
  siblingParamPolySeries.map (Polynomial.evalRingHom y₀)

/-- Definitional unfolding of `siblingParamEvalY`. -/
theorem siblingParamEvalY_def (y₀ : ℚ) :
    siblingParamEvalY y₀ = siblingParamPolySeries.map (Polynomial.evalRingHom y₀) := by
  rfl

/-- `n`-th coefficient of `siblingParamEvalY y₀` is `∑_{ℓ=0}^n K_{n, ℓ} y₀^ℓ`. -/
@[simp, grind =]
theorem coeff_siblingParamEvalY (y₀ : ℚ) (n : ℕ) :
    PowerSeries.coeff n (siblingParamEvalY y₀) =
      ∑ ℓ ∈ Finset.range (n + 1), (siblingParamCount n ℓ : ℚ) * y₀ ^ ℓ := by
  rw [siblingParamEvalY_def, PowerSeries.coeff_map, coeff_siblingParamPolySeries, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

/-- Constant coefficient of `siblingParamEvalY y₀` is `1`. -/
@[simp, grind =]
theorem constantCoeff_siblingParamEvalY (y₀ : ℚ) :
    PowerSeries.constantCoeff (siblingParamEvalY y₀) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_siblingParamEvalY]
  simp

private lemma powerSeries_map_subst_X_sq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : PowerSeries R) :
    PowerSeries.map φ (G.subst (PowerSeries.X ^ 2)) =
      (PowerSeries.map φ G).subst (PowerSeries.X ^ 2) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0),
    PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [PowerSeries.coeff_map]
  · exact map_zero φ

private lemma powerSeries_map_map {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (G : PowerSeries R) :
    PowerSeries.map ψ (PowerSeries.map φ G) = PowerSeries.map (ψ.comp φ) G := by
  ext n
  simp

/-- Specialization of the bivariate functional equation for `L(x, y)` at any `y₀ : ℚ`:
`L(x, y₀) = 1 + (y₀ / 2) x L(x, y₀)^2 + (1 - y₀ / 2) x L(x^2, y₀^2)`. -/
theorem siblingParamEvalY_functional_eq (y₀ : ℚ) :
    siblingParamEvalY y₀ =
      1 + ((y₀ / 2) • PowerSeries.X) * (siblingParamEvalY y₀) ^ 2 +
        ((1 - y₀ / 2) • PowerSeries.X) *
          (siblingParamEvalY (y₀ ^ 2)).subst (PowerSeries.X ^ 2) := by
  have heq := congrArg (PowerSeries.map (Polynomial.evalRingHom y₀))
    siblingParamPolySeries_functional_eq
  have hcomp :
      (Polynomial.evalRingHom y₀).comp polySubstY2 = Polynomial.evalRingHom (y₀ ^ 2) := by
    ext r <;> simp [polySubstY2]
  simp only [map_add, map_mul, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C,
    map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    powerSeries_map_subst_X_sq] at heq
  rw [powerSeries_map_map, hcomp] at heq
  simp only [← siblingParamEvalY_def] at heq
  conv_lhs => rw [heq]
  simp only [PowerSeries.smul_eq_C_mul, show y₀ / 2 = (1 / 2 : ℚ) * y₀ by ring,
    map_sub, map_mul, map_one]

/-- Specialization at `y = 1` recovers Etherington's functional equation:
`L(x, 1) = 1 + (x / 2) (L(x, 1)^2 + L(x^2, 1))`. -/
theorem siblingParamEvalY_one_functional_eq :
    siblingParamEvalY 1 =
      1 + ((1 / 2 : ℚ) • PowerSeries.X) *
        ((siblingParamEvalY 1) ^ 2 + (siblingParamEvalY 1).subst (PowerSeries.X ^ 2)) := by
  have h := siblingParamEvalY_functional_eq 1
  norm_num at h
  conv_lhs => rw [h]
  simp only [PowerSeries.smul_eq_C_mul]
  ring

/-- Evaluating `L(x, y)` at `y = 1` yields `nonIsoBinaryTreeSeries` (`G(x)`). -/
theorem siblingParamEvalY_one_eq_nonIsoBinaryTreeSeries :
    siblingParamEvalY 1 = nonIsoBinaryTreeSeries :=
  nonIsoBinaryTreeSeries_unique siblingParamEvalY_one_functional_eq

/-- Specialization at `y = 2` recovers the Catalan generating-function equation:
`L(x, 2) = 1 + x L(x, 2)^2`. -/
theorem siblingParamEvalY_two_functional_eq :
    siblingParamEvalY 2 = 1 + PowerSeries.X * (siblingParamEvalY 2) ^ 2 := by
  have h := siblingParamEvalY_functional_eq 2
  have h1 : ((2 : ℚ) / 2) = 1 := by norm_num
  rw [h1, one_smul, sub_self, zero_smul, zero_mul, add_zero] at h
  exact h

/-- Evaluating `L(x, y)` at `y = 2` yields `orderedBinaryTreeSeries` (`F(x)`). -/
theorem siblingParamEvalY_two_eq_orderedBinaryTreeSeries :
    siblingParamEvalY 2 = orderedBinaryTreeSeries := by
  refine orderedBinaryTreeSeries_unique ?_
  linear_combination -siblingParamEvalY_two_functional_eq

/-- Closed-form radical identity `2 x L(x, 2) = 1 - posSqrt (1 - 4 x)` for `L(x, 2)`. -/
theorem two_mul_X_mul_siblingParamEvalY_two :
    2 * PowerSeries.X * siblingParamEvalY 2 =
      1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X) := by
  rw [siblingParamEvalY_two_eq_orderedBinaryTreeSeries]
  exact two_mul_X_mul_orderedBinaryTreeSeries

end Specializations

end Papers.arxiv_2503_02663
