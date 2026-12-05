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

public import Papers.arxiv_2503_02663.MvSeries
public import Papers.arxiv_2503_02663.SiblingParam

/-!
# Bivariate Generating Function `L(x, y)` and Coupled Parity System for Sibling Counts

This module formalizes Subsection 4.1 of Section `\label{NNIRBTWNNISG}` of David Serena and
William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism -- Generating
Functions* (`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663), under standard Lean axioms:

1. The bivariate generating function `siblingParamSeries` (`L(x, y)`) in
   `MvPowerSeries (Fin 2) ℚ` and its five parity-slice series `siblingEvenNodesSeries` (`P`),
   `siblingOddEvenSeries` (`Q`), `siblingOddOddSeries` (`R`), `siblingEvenEvenSeries` (`P₀`),
   and `siblingEvenOddSeries` (`P₁`), together with coefficient/constant-term APIs and vanishing
   bounds matching the finite inner sums.
2. Parity decompositions `P(x, y) = P₀(x, y^2) + y P₁(x, y^2)`,
   `L(x, y) = P(x^2, y) + x Q(x^2, y^2) + x y R(x^2, y^2)`, and the four-part decomposition
   `L(x, y) = P₀(x^2, y^2) + y P₁(x^2, y^2) + x Q(x^2, y^2) + x y R(x^2, y^2)`.
3. The coupled polynomial functional equations (`\label{Q}`, `\label{R}`, `\label{P0}`,
   `\label{P1}`) relating `L`, `P₀`, `P₁`, `Q`, and `R`.

For Subsection 4.2 (formal inverses, positive square-root branch, common-denominator elimination,
the main functional equation Eq. (7), uniqueness, and specializations at `y = 1` and
`y = 2`), see `Papers.arxiv_2503_02663.SiblingParamElimination`.

## Main declarations

* Bivariate generating functions and parity decompositions:
  `Papers.arxiv_2503_02663.siblingParamSeries`,
  `Papers.arxiv_2503_02663.siblingEvenNodesSeries`,
  `Papers.arxiv_2503_02663.siblingOddEvenSeries`,
  `Papers.arxiv_2503_02663.siblingOddOddSeries`,
  `Papers.arxiv_2503_02663.siblingEvenEvenSeries`,
  `Papers.arxiv_2503_02663.siblingEvenOddSeries`,
  `Papers.arxiv_2503_02663.siblingEvenNodesSeries_eq`,
  `Papers.arxiv_2503_02663.siblingParamSeries_eq_even_add_odd`,
  `Papers.arxiv_2503_02663.siblingParamSeries_eq_four_parts`.
* Coupled polynomial system (`Q`, `R`, `P₀`, `P₁`):
  `Papers.arxiv_2503_02663.siblingOddEvenSeries_eq`,
  `Papers.arxiv_2503_02663.siblingOddOddSeries_eq`,
  `Papers.arxiv_2503_02663.siblingEvenEvenSeries_eq`,
  `Papers.arxiv_2503_02663.siblingEvenOddSeries_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`), Subsection 4.1
of Section 4 (lines 480–574, plus the four-part decomposition on lines 616–617).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Bidegree and Bivariate `MvPowerSeries` Helpers -/

section BivariateHelpers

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

private lemma sum_range_parity (K : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.range K, g k =
      (∑ i ∈ Finset.range ((K + 1) / 2), g (2 * i)) +
        ∑ i ∈ Finset.range (K / 2), g (2 * i + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd K with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : (K + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (K + 1) / 2 = m := by omega
      have h3 : K / 2 = m := by omega
      rw [h1, h2, h3, Finset.sum_range_succ, show 2 * m = K by omega]
      ring
    · have h1 : (K + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (K + 1) / 2 = m + 1 := by omega
      have h3 : K / 2 = m := by omega
      rw [h1, h2, h3, hm, Finset.sum_range_succ (f := fun i ↦ g (2 * i + 1))]
      ring

private lemma sum_range_double_parity (K V : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ k ∈ Finset.range K, ∑ v ∈ Finset.range V, f k v =
      (∑ i ∈ Finset.range ((K + 1) / 2), ∑ j ∈ Finset.range ((V + 1) / 2), f (2 * i) (2 * j)) +
      (∑ i ∈ Finset.range ((K + 1) / 2), ∑ j ∈ Finset.range (V / 2), f (2 * i) (2 * j + 1)) +
      (∑ i ∈ Finset.range (K / 2), ∑ j ∈ Finset.range ((V + 1) / 2), f (2 * i + 1) (2 * j)) +
      (∑ i ∈ Finset.range (K / 2), ∑ j ∈ Finset.range (V / 2), f (2 * i + 1) (2 * j + 1)) := by
  rw [sum_range_parity]
  have h1 : ∀ i, ∑ v ∈ Finset.range V, f (2 * i) v =
      (∑ j ∈ Finset.range ((V + 1) / 2), f (2 * i) (2 * j)) +
        ∑ j ∈ Finset.range (V / 2), f (2 * i) (2 * j + 1) := fun i ↦ sum_range_parity V _
  have h2 : ∀ i, ∑ v ∈ Finset.range V, f (2 * i + 1) v =
      (∑ j ∈ Finset.range ((V + 1) / 2), f (2 * i + 1) (2 * j)) +
        ∑ j ∈ Finset.range (V / 2), f (2 * i + 1) (2 * j + 1) := fun i ↦ sum_range_parity V _
  simp only [h1, h2, Finset.sum_add_distrib]
  ring

end BivariateHelpers

/-! ### Bivariate Generating Function `L(x, y)` and Parity Components -/

section GeneratingFunctionDefs

/-- The bivariate generating function `L(x, y) = ∑_{n ≥ 0} ∑_{ℓ = 0}^n K_{n, ℓ} x^n y^ℓ` in
`MvPowerSeries (Fin 2) ℚ` (`x = X 0`, `y = X 1`). -/
noncomputable def siblingParamSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (siblingParamCount (d 0) (d 1) : ℚ)

/-- Definitional unfolding of `siblingParamSeries`. -/
theorem siblingParamSeries_def :
    siblingParamSeries = fun d : Fin 2 →₀ ℕ ↦ (siblingParamCount (d 0) (d 1) : ℚ) := by
  rfl

/-- Coefficient of `siblingParamSeries` (`L(x, y)`) at `d` is `K_{d 0, d 1}`. -/
@[simp, grind =]
theorem coeff_siblingParamSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d siblingParamSeries = (siblingParamCount (d 0) (d 1) : ℚ) := by
  rfl

/-- Constant coefficient of `siblingParamSeries` (`L(0, 0) = K_{0, 0} = 1`). -/
@[simp, grind =]
theorem constantCoeff_siblingParamSeries :
    MvPowerSeries.constantCoeff siblingParamSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; simp

/-- Coefficients of `L(x, y)` vanish above the diagonal `d 1 > d 0`. -/
theorem coeff_siblingParamSeries_eq_zero_of_lt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d siblingParamSeries = 0 := by
  simp [siblingParamCount_eq_zero_of_lt hd]

/-- Even-node bivariate series `P(x, y) = ∑_{n ≥ 0} ∑_{ℓ = 0}^{2n} K_{2n, ℓ} x^n y^ℓ`. -/
noncomputable def siblingEvenNodesSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (siblingParamCount (2 * d 0) (d 1) : ℚ)

/-- Definitional unfolding of `siblingEvenNodesSeries`. -/
theorem siblingEvenNodesSeries_def :
    siblingEvenNodesSeries = fun d : Fin 2 →₀ ℕ ↦ (siblingParamCount (2 * d 0) (d 1) : ℚ) := by
  rfl

/-- Coefficient of `siblingEvenNodesSeries` (`P(x, y)`) at `d` is `K_{2 * d 0, d 1}`. -/
@[simp, grind =]
theorem coeff_siblingEvenNodesSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d siblingEvenNodesSeries = (siblingParamCount (2 * d 0) (d 1) : ℚ) := by
  rfl

/-- Constant coefficient of `siblingEvenNodesSeries` (`P(0, 0) = K_{0, 0} = 1`). -/
@[simp, grind =]
theorem constantCoeff_siblingEvenNodesSeries :
    MvPowerSeries.constantCoeff siblingEvenNodesSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; simp

/-- Coefficients of `P(x, y)` vanish beyond the upper bound `d 1 > 2 * d 0`. -/
theorem coeff_siblingEvenNodesSeries_eq_zero_of_lt {d : Fin 2 →₀ ℕ} (hd : 2 * d 0 < d 1) :
    MvPowerSeries.coeff d siblingEvenNodesSeries = 0 := by
  simp [siblingParamCount_eq_zero_of_lt hd]

/-- Odd-node, even-sibling bivariate series
`Q(x, y) = ∑_{n ≥ 0} ∑_{ℓ = 0}^n K_{2n+1, 2ℓ} x^n y^ℓ`. -/
noncomputable def siblingOddEvenSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (siblingParamCount (2 * d 0 + 1) (2 * d 1) : ℚ)

/-- Definitional unfolding of `siblingOddEvenSeries`. -/
theorem siblingOddEvenSeries_def :
    siblingOddEvenSeries =
      fun d : Fin 2 →₀ ℕ ↦ (siblingParamCount (2 * d 0 + 1) (2 * d 1) : ℚ) := by
  rfl

/-- Coefficient of `siblingOddEvenSeries` (`Q(x, y)`) at `d` is `K_{2 * d 0 + 1, 2 * d 1}`. -/
@[simp, grind =]
theorem coeff_siblingOddEvenSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d siblingOddEvenSeries =
      (siblingParamCount (2 * d 0 + 1) (2 * d 1) : ℚ) := by
  rfl

/-- Constant coefficient of `siblingOddEvenSeries` (`Q(0, 0) = K_{1, 0} = 1`). -/
@[simp, grind =]
theorem constantCoeff_siblingOddEvenSeries :
    MvPowerSeries.constantCoeff siblingOddEvenSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_siblingOddEvenSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_add]
  have h1 : siblingParamCount 1 0 = 1 := siblingParamCount_sub_one_of_pos (le_refl 1)
  simp [h1]

/-- Coefficients of `Q(x, y)` vanish beyond `d 1 > d 0`. -/
theorem coeff_siblingOddEvenSeries_eq_zero_of_lt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d siblingOddEvenSeries = 0 := by
  rw [coeff_siblingOddEvenSeries, siblingParamCount_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Odd-node, odd-sibling bivariate series
`R(x, y) = ∑_{n ≥ 0} ∑_{ℓ = 0}^n K_{2n+1, 2ℓ+1} x^n y^ℓ`. -/
noncomputable def siblingOddOddSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (siblingParamCount (2 * d 0 + 1) (2 * d 1 + 1) : ℚ)

/-- Definitional unfolding of `siblingOddOddSeries`. -/
theorem siblingOddOddSeries_def :
    siblingOddOddSeries =
      fun d : Fin 2 →₀ ℕ ↦ (siblingParamCount (2 * d 0 + 1) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Coefficient of `siblingOddOddSeries` (`R(x, y)`) at `d` is `K_{2 * d 0 + 1, 2 * d 1 + 1}`. -/
@[simp, grind =]
theorem coeff_siblingOddOddSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d siblingOddOddSeries =
      (siblingParamCount (2 * d 0 + 1) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Constant coefficient of `siblingOddOddSeries` (`R(0, 0) = K_{1, 1} = 0`). -/
@[simp, grind =]
theorem constantCoeff_siblingOddOddSeries :
    MvPowerSeries.constantCoeff siblingOddOddSeries = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_siblingOddOddSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_add]
  rw [siblingParamCount_eq_zero_of_le (by omega) (le_refl 1), Nat.cast_zero]

/-- Coefficients of `R(x, y)` vanish whenever `d 0 ≤ d 1` (and in particular for `d 0 < d 1`). -/
theorem coeff_siblingOddOddSeries_eq_zero_of_le {d : Fin 2 →₀ ℕ} (hd : d 0 ≤ d 1) :
    MvPowerSeries.coeff d siblingOddOddSeries = 0 := by
  rw [coeff_siblingOddOddSeries, siblingParamCount_eq_zero_of_le (by omega) (by omega),
    Nat.cast_zero]

/-- Coefficients of `R(x, y)` vanish beyond `d 1 > d 0`. -/
theorem coeff_siblingOddOddSeries_eq_zero_of_lt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d siblingOddOddSeries = 0 :=
  coeff_siblingOddOddSeries_eq_zero_of_le (le_of_lt hd)

/-- Even-node, even-sibling bivariate series
`P₀(x, y) = ∑_{n ≥ 0} ∑_{ℓ = 0}^n K_{2n, 2ℓ} x^n y^ℓ`. -/
noncomputable def siblingEvenEvenSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (siblingParamCount (2 * d 0) (2 * d 1) : ℚ)

/-- Definitional unfolding of `siblingEvenEvenSeries`. -/
theorem siblingEvenEvenSeries_def :
    siblingEvenEvenSeries =
      fun d : Fin 2 →₀ ℕ ↦ (siblingParamCount (2 * d 0) (2 * d 1) : ℚ) := by
  rfl

/-- Coefficient of `siblingEvenEvenSeries` (`P₀(x, y)`) at `d` is `K_{2 * d 0, 2 * d 1}`. -/
@[simp, grind =]
theorem coeff_siblingEvenEvenSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d siblingEvenEvenSeries =
      (siblingParamCount (2 * d 0) (2 * d 1) : ℚ) := by
  rfl

/-- Constant coefficient of `siblingEvenEvenSeries` (`P₀(0, 0) = K_{0, 0} = 1`). -/
@[simp, grind =]
theorem constantCoeff_siblingEvenEvenSeries :
    MvPowerSeries.constantCoeff siblingEvenEvenSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; simp

/-- Coefficients of `P₀(x, y)` vanish beyond `d 1 > d 0`. -/
theorem coeff_siblingEvenEvenSeries_eq_zero_of_lt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d siblingEvenEvenSeries = 0 := by
  rw [coeff_siblingEvenEvenSeries, siblingParamCount_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Even-node, odd-sibling bivariate series
`P₁(x, y) = ∑_{n ≥ 0} ∑_{ℓ = 0}^{n - 1} K_{2n, 2ℓ+1} x^n y^ℓ`. -/
noncomputable def siblingEvenOddSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (siblingParamCount (2 * d 0) (2 * d 1 + 1) : ℚ)

/-- Definitional unfolding of `siblingEvenOddSeries`. -/
theorem siblingEvenOddSeries_def :
    siblingEvenOddSeries =
      fun d : Fin 2 →₀ ℕ ↦ (siblingParamCount (2 * d 0) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Coefficient of `siblingEvenOddSeries` (`P₁(x, y)`) at `d` is `K_{2 * d 0, 2 * d 1 + 1}`. -/
@[simp, grind =]
theorem coeff_siblingEvenOddSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d siblingEvenOddSeries =
      (siblingParamCount (2 * d 0) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Constant coefficient of `siblingEvenOddSeries` (`P₁(0, 0) = K_{0, 1} = 0`). -/
@[simp, grind =]
theorem constantCoeff_siblingEvenOddSeries :
    MvPowerSeries.constantCoeff siblingEvenOddSeries = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; simp

/-- Coefficients of `P₁(x, y)` vanish for `d 1 ≥ d 0` (matching the upper summation limit
`ℓ = n - 1`). -/
theorem coeff_siblingEvenOddSeries_eq_zero_of_le {d : Fin 2 →₀ ℕ} (hd : d 0 ≤ d 1) :
    MvPowerSeries.coeff d siblingEvenOddSeries = 0 := by
  rw [coeff_siblingEvenOddSeries, siblingParamCount_eq_zero_of_lt (by omega), Nat.cast_zero]

end GeneratingFunctionDefs

/-! ### Parity Decompositions -/

section ParityDecompositions

/-- Even-node sibling-parity decomposition `P(x, y) = P₀(x, y^2) + y P₁(x, y^2)`. -/
theorem siblingEvenNodesSeries_eq :
    siblingEvenNodesSeries =
      siblingEvenEvenSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 1 *
          siblingEvenOddSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] := by
  ext d
  have hx1 : ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ), MvPowerSeries.X 1 ^ 2] =
      ![MvPowerSeries.X 0 ^ 1, MvPowerSeries.X 1 ^ 2] := by simp [pow_one]
  rw [map_add, coeff_siblingEvenNodesSeries, hx1,
    coeff_subst_X_pow_pair (by omega) (by omega), coeff_X_one_mul]
  rcases Nat.even_or_odd (d 1) with ⟨l, hl⟩ | ⟨l, hl⟩
  · have hd2 : 1 ∣ d 0 ∧ 2 ∣ d 1 := ⟨one_dvd _, ⟨l, by omega⟩⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd2 h, coeff_siblingEvenEvenSeries]
    simp only [bideg_apply_zero, bideg_apply_one, Nat.div_one]
    rw [show d 1 / 2 = l by omega, show 2 * l = d 1 by omega]
    split_ifs with h1
    · rw [coeff_subst_X_pow_pair (by omega) (by omega)]
      have hndvd : ¬ (1 ∣ bideg (d 0) (d 1 - 1) 0 ∧ 2 ∣ bideg (d 0) (d 1 - 1) 1) := by
        rintro ⟨_, ⟨r, hr⟩⟩; rw [bideg_apply_one] at hr; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, add_zero]
    · rw [add_zero]
  · have hndvd : ¬ (1 ∣ d 0 ∧ 2 ∣ d 1) := by rintro ⟨_, ⟨r, hr⟩⟩; omega
    have h1 : 1 ≤ d 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, zero_add,
      ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      coeff_subst_X_pow_pair (by omega) (by omega)]
    have hdvd' : 1 ∣ bideg (d 0) (d 1 - 1) 0 ∧ 2 ∣ bideg (d 0) (d 1 - 1) 1 := by
      simp only [bideg_apply_zero, bideg_apply_one]; exact ⟨one_dvd _, ⟨l, by omega⟩⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd' h, coeff_siblingEvenOddSeries]
    simp only [bideg_apply_zero, bideg_apply_one, Nat.div_one]
    rw [show (d 1 - 1) / 2 = l by omega, hl]

/-- Node-parity decomposition `L(x, y) = P(x^2, y) + x Q(x^2, y^2) + x y R(x^2, y^2)`. -/
theorem siblingParamSeries_eq_even_add_odd :
    siblingParamSeries =
      siblingEvenNodesSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] +
        MvPowerSeries.X 0 *
          siblingOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          siblingOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  ext d
  have hy1 : ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1] =
      ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 1] := by simp [pow_one]
  rw [map_add, map_add, coeff_siblingParamSeries, hy1,
    coeff_subst_X_pow_pair (by omega) (by omega), coeff_X_zero_mul, coeff_X_zero_mul_X_one_mul]
  rcases Nat.even_or_odd (d 0) with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hd0 : 2 ∣ d 0 ∧ 1 ∣ d 1 := ⟨⟨n, by omega⟩, one_dvd _⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd0 h, coeff_siblingEvenNodesSeries]
    simp only [bideg_apply_zero, bideg_apply_one, Nat.div_one]
    rw [show d 0 / 2 = n by omega, show 2 * n = d 0 by omega]
    have ht2 :
        (if 1 ≤ d 0 then
          MvPowerSeries.coeff (bideg (d 0 - 1) (d 1))
            (siblingOddEvenSeries.subst
              ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2])
        else (0 : ℚ)) = 0 := by
      split_ifs with h1
      · rw [coeff_subst_X_pow_pair (by omega) (by omega), bideg_apply_zero, bideg_apply_one]
        have hnot2 : ¬ (2 ∣ d 0 - 1 ∧ 2 ∣ d 1) := fun ⟨⟨r, hr⟩, _⟩ ↦ by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot2
      · rfl
    have ht3 :
        (if 1 ≤ d 0 ∧ 1 ≤ d 1 then
          MvPowerSeries.coeff (bideg (d 0 - 1) (d 1 - 1))
            (siblingOddOddSeries.subst
              ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2])
        else (0 : ℚ)) = 0 := by
      split_ifs with h1
      · rw [coeff_subst_X_pow_pair (by omega) (by omega), bideg_apply_zero, bideg_apply_one]
        have h10 : 1 ≤ d 0 := h1.1
        have hnot2 : ¬ (2 ∣ d 0 - 1 ∧ 2 ∣ d 1 - 1) := fun ⟨⟨r, hr⟩, _⟩ ↦ by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot2
      · rfl
    rw [ht2, ht3, add_zero, add_zero]
  · have hnd0 : ¬ (2 ∣ d 0 ∧ 1 ∣ d 1) := by rintro ⟨⟨r, hr⟩, _⟩; omega
    have h10 : 1 ≤ d 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnd0, zero_add,
      ite_eq_left_iff.mpr fun h ↦ absurd h10 h,
      coeff_subst_X_pow_pair (by omega) (by omega), bideg_apply_zero, bideg_apply_one]
    rcases Nat.even_or_odd (d 1) with ⟨l, hl⟩ | ⟨l, hl⟩
    · have hdvd : 2 ∣ d 0 - 1 ∧ 2 ∣ d 1 := ⟨⟨n, by omega⟩, ⟨l, by omega⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, coeff_siblingOddEvenSeries,
        bideg_apply_zero, bideg_apply_one, show (d 0 - 1) / 2 = n by omega,
        show d 1 / 2 = l by omega]
      have ht3 :
          (if 1 ≤ d 0 ∧ 1 ≤ d 1 then
            MvPowerSeries.coeff (bideg (d 0 - 1) (d 1 - 1))
              (siblingOddOddSeries.subst
                ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2])
          else (0 : ℚ)) = 0 := by
        split_ifs with h11
        · rw [coeff_subst_X_pow_pair (by omega) (by omega), bideg_apply_zero, bideg_apply_one]
          have h1d1 : 1 ≤ d 1 := h11.2
          have hnd : ¬ (2 ∣ d 0 - 1 ∧ 2 ∣ d 1 - 1) := by rintro ⟨_, ⟨r, hr⟩⟩; omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnd
        · rfl
      rw [ht3, add_zero, hn, show 2 * l = d 1 by omega]
    · have hnd : ¬ (2 ∣ d 0 - 1 ∧ 2 ∣ d 1) := by rintro ⟨_, ⟨r, hr⟩⟩; omega
      have h11 : 1 ≤ d 0 ∧ 1 ≤ d 1 := ⟨h10, by omega⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnd, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd h11 h,
        coeff_subst_X_pow_pair (by omega) (by omega), bideg_apply_zero, bideg_apply_one]
      have hdvd : 2 ∣ d 0 - 1 ∧ 2 ∣ d 1 - 1 := ⟨⟨n, by omega⟩, ⟨l, by omega⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, coeff_siblingOddOddSeries,
        bideg_apply_zero, bideg_apply_one, show (d 0 - 1) / 2 = n by omega,
        show (d 1 - 1) / 2 = l by omega, hn, hl]

/-- Full four-component parity decomposition
`L(x, y) = P₀(x^2, y^2) + y P₁(x^2, y^2) + x Q(x^2, y^2) + x y R(x^2, y^2)`. -/
theorem siblingParamSeries_eq_four_parts :
    siblingParamSeries =
      siblingEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 1 *
          siblingEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 0 *
          siblingOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          siblingOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  have ha :
      MvPowerSeries.HasSubst
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ), MvPowerSeries.X 1 ^ 2] := by
    rw [show ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ), MvPowerSeries.X 1 ^ 2] =
      ![MvPowerSeries.X 0 ^ 1, MvPowerSeries.X 1 ^ 2] by simp [pow_one]]
    exact hasSubst_X_pow_pair (by omega) (by omega)
  have hb :
      MvPowerSeries.HasSubst
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1] := by
    rw [show ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1] =
      ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 1] by simp [pow_one]]
    exact hasSubst_X_pow_pair (by omega) (by omega)
  have hcomp :
      (fun s : Fin 2 ↦
        MvPowerSeries.subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1]
          (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ), MvPowerSeries.X 1 ^ 2] s)) =
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] := by
    ext s; fin_cases s <;> simp [MvPowerSeries.subst_pow hb, MvPowerSeries.subst_X hb]
  rw [siblingParamSeries_eq_even_add_odd]
  conv_lhs => arg 1; arg 1; arg 2; rw [siblingEvenNodesSeries_eq]
  rw [MvPowerSeries.subst_add hb, MvPowerSeries.subst_mul hb, MvPowerSeries.subst_X hb 1,
    Matrix.cons_val_one, Matrix.cons_val_zero, MvPowerSeries.subst_comp_subst_apply ha hb,
    MvPowerSeries.subst_comp_subst_apply ha hb, hcomp]

end ParityDecompositions

/-! ### Coupled Functional Equations -/

section CoupledEquations

private lemma sum_quad_eq {M L : ℕ} {φ ψ : MvPowerSeries (Fin 2) ℚ} {f : ℕ → ℕ → ℚ}
    (h : ∀ i ≤ M, ∀ j ≤ L,
      f i j = MvPowerSeries.coeff (bideg i j) φ * MvPowerSeries.coeff (bideg (M - i) (L - j)) ψ) :
    ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (L + 1), f i j =
      MvPowerSeries.coeff (bideg M L) (φ * ψ) := by
  rw [coeff_mul_eq_sum_range, bideg_apply_zero, bideg_apply_one]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Coupled polynomial functional equation for `Q(x, y)`:
`Q(x, y) = L(x, y) + y P₀(x, y) P₁(x, y) + x y Q(x, y) R(x, y)`. -/
theorem siblingOddEvenSeries_eq :
    siblingOddEvenSeries =
      siblingParamSeries +
        MvPowerSeries.X 1 * siblingEvenEvenSeries * siblingEvenOddSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddEvenSeries * siblingOddOddSeries := by
  ext d
  rw [map_add, map_add, coeff_siblingOddEvenSeries, coeff_siblingParamSeries,
    rat_siblingParamCount_two_mul_add_one_two_mul (d 0) (d 1),
    show MvPowerSeries.X 1 * siblingEvenEvenSeries * siblingEvenOddSeries =
      MvPowerSeries.X 1 * (siblingEvenEvenSeries * siblingEvenOddSeries) by ring,
    show MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingOddEvenSeries * siblingOddOddSeries =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (siblingOddEvenSeries * siblingOddOddSeries) by ring,
    coeff_X_one_mul, coeff_X_zero_mul_X_one_mul]
  cases h1 : d 1 with
  | zero => simp
  | succ l =>
    have hl1 : 1 ≤ l + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hl1 h, show l + 1 - 1 = l by omega,
      sum_range_double_parity, show (2 * d 0 + 1 + 1) / 2 = d 0 + 1 by omega,
      show (2 * d 0 + 1) / 2 = d 0 by omega, show (2 * (l + 1) + 1) / 2 = l + 1 by omega,
      show 2 * (l + 1) / 2 = l + 1 by omega,
      sum_quad_eq (φ := siblingEvenEvenSeries) (ψ := siblingEvenOddSeries) (fun i hi j hj ↦ by
        simp only [coeff_siblingEvenEvenSeries, coeff_siblingEvenOddSeries, bideg_apply_zero,
          bideg_apply_one]
        rw [show 2 * d 0 - 2 * i = 2 * (d 0 - i) by omega,
          show 2 * (l + 1) - 1 - 2 * j = 2 * (l - j) + 1 by omega]),
      sum_quad_eq (φ := siblingEvenOddSeries) (ψ := siblingEvenEvenSeries) (fun i hi j hj ↦ by
        simp only [coeff_siblingEvenOddSeries, coeff_siblingEvenEvenSeries, bideg_apply_zero,
          bideg_apply_one]
        rw [show 2 * d 0 - 2 * i = 2 * (d 0 - i) by omega,
          show 2 * (l + 1) - 1 - (2 * j + 1) = 2 * (l - j) by omega]),
      mul_comm siblingEvenOddSeries siblingEvenEvenSeries]
    cases h0 : d 0 with
    | zero => simp; ring
    | succ m =>
      have h11 : 1 ≤ m + 1 ∧ 1 ≤ l + 1 := ⟨by omega, hl1⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h11 h, show m + 1 - 1 = m by omega,
        sum_quad_eq (φ := siblingOddEvenSeries) (ψ := siblingOddOddSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingOddEvenSeries, coeff_siblingOddOddSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - (2 * i + 1) = 2 * (m - i) + 1 by omega,
            show 2 * (l + 1) - 1 - 2 * j = 2 * (l - j) + 1 by omega]),
        sum_quad_eq (φ := siblingOddOddSeries) (ψ := siblingOddEvenSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingOddOddSeries, coeff_siblingOddEvenSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - (2 * i + 1) = 2 * (m - i) + 1 by omega,
            show 2 * (l + 1) - 1 - (2 * j + 1) = 2 * (l - j) by omega]),
        mul_comm siblingOddOddSeries siblingOddEvenSeries]
      ring

/-- Coupled polynomial functional equation for `R(x, y)`:
`R(x, y) = (1 / 2) • (-L(x, y) + x (Q(x, y)^2 + y R(x, y)^2) + P₀(x, y)^2 + y P₁(x, y)^2)`. -/
theorem siblingOddOddSeries_eq :
    siblingOddOddSeries =
      (1 / 2 : ℚ) •
        (-siblingParamSeries +
          MvPowerSeries.X 0 *
            (siblingOddEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingOddOddSeries ^ 2) +
          siblingEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * siblingEvenOddSeries ^ 2) := by
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_siblingOddOddSeries,
    rat_siblingParamCount_two_mul_add_one_two_mul_add_one (d 0) (d 1)]
  congr 1
  rw [mul_add, ← mul_assoc, map_add, map_add, map_add, map_add, map_neg, coeff_siblingParamSeries,
    coeff_X_zero_mul, coeff_X_zero_mul_X_one_mul, coeff_X_one_mul, sq, sq, sq, sq,
    sum_range_double_parity, show (2 * d 0 + 1 + 1) / 2 = d 0 + 1 by omega,
    show (2 * d 0 + 1) / 2 = d 0 by omega, show (2 * d 1 + 1 + 1) / 2 = d 1 + 1 by omega,
    show (2 * d 1 + 1) / 2 = d 1 by omega,
    sum_quad_eq (φ := siblingEvenEvenSeries) (ψ := siblingEvenEvenSeries) (fun i hi j hj ↦ by
      simp only [coeff_siblingEvenEvenSeries, bideg_apply_zero, bideg_apply_one]
      rw [show 2 * d 0 - 2 * i = 2 * (d 0 - i) by omega,
        show 2 * d 1 - 2 * j = 2 * (d 1 - j) by omega]),
    ← eq_bideg d]
  have h01 :
      ∑ i ∈ Finset.range (d 0 + 1), ∑ j ∈ Finset.range (d 1),
        (siblingParamCount (2 * i) (2 * j + 1) : ℚ) *
          (siblingParamCount (2 * d 0 - 2 * i) (2 * d 1 - (2 * j + 1)) : ℚ) =
      if 1 ≤ d 1 then
        MvPowerSeries.coeff (bideg (d 0) (d 1 - 1)) (siblingEvenOddSeries * siblingEvenOddSeries)
      else 0 := by
    cases h1 : d 1 with
    | zero => simp
    | succ l =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ l + 1) h, show l + 1 - 1 = l by omega]
      exact sum_quad_eq (fun i hi j hj ↦ by
        simp only [coeff_siblingEvenOddSeries, bideg_apply_zero, bideg_apply_one]
        rw [show 2 * d 0 - 2 * i = 2 * (d 0 - i) by omega,
          show 2 * (l + 1) - (2 * j + 1) = 2 * (l - j) + 1 by omega])
  have h10 :
      ∑ i ∈ Finset.range (d 0), ∑ j ∈ Finset.range (d 1 + 1),
        (siblingParamCount (2 * i + 1) (2 * j) : ℚ) *
          (siblingParamCount (2 * d 0 - (2 * i + 1)) (2 * d 1 - 2 * j) : ℚ) =
      if 1 ≤ d 0 then
        MvPowerSeries.coeff (bideg (d 0 - 1) (d 1)) (siblingOddEvenSeries * siblingOddEvenSeries)
      else 0 := by
    cases h0 : d 0 with
    | zero => simp
    | succ m =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ m + 1) h, show m + 1 - 1 = m by omega]
      exact sum_quad_eq (fun i hi j hj ↦ by
        simp only [coeff_siblingOddEvenSeries, bideg_apply_zero, bideg_apply_one]
        rw [show 2 * (m + 1) - (2 * i + 1) = 2 * (m - i) + 1 by omega,
          show 2 * d 1 - 2 * j = 2 * (d 1 - j) by omega])
  have h11 :
      ∑ i ∈ Finset.range (d 0), ∑ j ∈ Finset.range (d 1),
        (siblingParamCount (2 * i + 1) (2 * j + 1) : ℚ) *
          (siblingParamCount (2 * d 0 - (2 * i + 1)) (2 * d 1 - (2 * j + 1)) : ℚ) =
      if 1 ≤ d 0 ∧ 1 ≤ d 1 then
        MvPowerSeries.coeff (bideg (d 0 - 1) (d 1 - 1))
          (siblingOddOddSeries * siblingOddOddSeries)
      else 0 := by
    cases h0 : d 0 with
    | zero => simp
    | succ m =>
      cases h1 : d 1 with
      | zero => simp
      | succ l =>
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
          show m + 1 - 1 = m by omega, show l + 1 - 1 = l by omega]
        exact sum_quad_eq (fun i hi j hj ↦ by
          simp only [coeff_siblingOddOddSeries, bideg_apply_zero, bideg_apply_one]
          rw [show 2 * (m + 1) - (2 * i + 1) = 2 * (m - i) + 1 by omega,
            show 2 * (l + 1) - (2 * j + 1) = 2 * (l - j) + 1 by omega])
  rw [h01, h10, h11]
  ring

/-- Coupled polynomial functional equation for `P₀(x, y)`:
`P₀(x, y) = 1 + x y (R(x, y) P₀(x, y) + Q(x, y) P₁(x, y))`. -/
theorem siblingEvenEvenSeries_eq :
    siblingEvenEvenSeries =
      1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (siblingOddOddSeries * siblingEvenEvenSeries +
          siblingOddEvenSeries * siblingEvenOddSeries) := by
  ext d
  rw [map_add, MvPowerSeries.coeff_one, coeff_siblingEvenEvenSeries, coeff_X_zero_mul_X_one_mul]
  cases h0 : d 0 with
  | zero =>
    cases h1 : d 1 with
    | zero =>
      have hd0 : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hd0]
    | succ l =>
      have hdne : d ≠ 0 := fun hd0 ↦ by simpa [h1] using Finsupp.ext_iff.mp hd0 1
      simp [hdne, show 2 * (l + 1) = (2 * l + 1) + 1 by omega]
  | succ m =>
    have hdne : d ≠ 0 := fun hd0 ↦ by simpa [h0] using Finsupp.ext_iff.mp hd0 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdne, zero_add]
    cases h1 : d 1 with
    | zero =>
      rw [rat_siblingParamCount_two_mul (by omega : 1 ≤ m + 1) 0]; simp
    | succ l =>
      have h11 : 1 ≤ m + 1 ∧ 1 ≤ l + 1 := ⟨by omega, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h11 h, show m + 1 - 1 = m by omega,
        show l + 1 - 1 = l by omega,
        rat_siblingParamCount_two_mul (by omega : 1 ≤ m + 1) (2 * (l + 1)),
        sum_range_double_parity, show (2 * (m + 1) + 1) / 2 = m + 1 by omega,
        show 2 * (m + 1) / 2 = m + 1 by omega, show (2 * (l + 1) + 1) / 2 = l + 1 by omega,
        show 2 * (l + 1) / 2 = l + 1 by omega,
        sum_quad_eq (φ := siblingEvenEvenSeries) (ψ := siblingOddOddSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingEvenEvenSeries, coeff_siblingOddOddSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - 1 - 2 * i = 2 * (m - i) + 1 by omega,
            show 2 * (l + 1) - 1 - 2 * j = 2 * (l - j) + 1 by omega]),
        sum_quad_eq (φ := siblingEvenOddSeries) (ψ := siblingOddEvenSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingEvenOddSeries, coeff_siblingOddEvenSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - 1 - 2 * i = 2 * (m - i) + 1 by omega,
            show 2 * (l + 1) - 1 - (2 * j + 1) = 2 * (l - j) by omega]),
        sum_quad_eq (φ := siblingOddEvenSeries) (ψ := siblingEvenOddSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingOddEvenSeries, coeff_siblingEvenOddSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - 1 - (2 * i + 1) = 2 * (m - i) by omega,
            show 2 * (l + 1) - 1 - 2 * j = 2 * (l - j) + 1 by omega]),
        sum_quad_eq (φ := siblingOddOddSeries) (ψ := siblingEvenEvenSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingOddOddSeries, coeff_siblingEvenEvenSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - 1 - (2 * i + 1) = 2 * (m - i) by omega,
            show 2 * (l + 1) - 1 - (2 * j + 1) = 2 * (l - j) by omega]),
        map_add, mul_comm siblingEvenEvenSeries siblingOddOddSeries,
        mul_comm siblingEvenOddSeries siblingOddEvenSeries]
      ring

/-- Coupled polynomial functional equation for `P₁(x, y)`:
`P₁(x, y) = x P₀(x, y) Q(x, y) + x y P₁(x, y) R(x, y)`. -/
theorem siblingEvenOddSeries_eq :
    siblingEvenOddSeries =
      MvPowerSeries.X 0 * siblingEvenEvenSeries * siblingOddEvenSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingEvenOddSeries * siblingOddOddSeries := by
  ext d
  rw [map_add, coeff_siblingEvenOddSeries,
    show MvPowerSeries.X 0 * siblingEvenEvenSeries * siblingOddEvenSeries =
      MvPowerSeries.X 0 * (siblingEvenEvenSeries * siblingOddEvenSeries) by ring,
    show MvPowerSeries.X 0 * MvPowerSeries.X 1 * siblingEvenOddSeries * siblingOddOddSeries =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (siblingEvenOddSeries * siblingOddOddSeries) by ring,
    coeff_X_zero_mul, coeff_X_zero_mul_X_one_mul]
  cases h0 : d 0 with
  | zero => simp
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h, show m + 1 - 1 = m by omega,
      rat_siblingParamCount_two_mul hm1 (2 * d 1 + 1), sum_range_double_parity,
      show (2 * (m + 1) + 1) / 2 = m + 1 by omega, show 2 * (m + 1) / 2 = m + 1 by omega,
      show (2 * d 1 + 1 + 1) / 2 = d 1 + 1 by omega, show (2 * d 1 + 1) / 2 = d 1 by omega,
      sum_quad_eq (φ := siblingEvenEvenSeries) (ψ := siblingOddEvenSeries) (fun i hi j hj ↦ by
        simp only [coeff_siblingEvenEvenSeries, coeff_siblingOddEvenSeries, bideg_apply_zero,
          bideg_apply_one]
        rw [show 2 * (m + 1) - 1 - 2 * i = 2 * (m - i) + 1 by omega,
          show 2 * d 1 + 1 - 1 - 2 * j = 2 * (d 1 - j) by omega]),
      sum_quad_eq (φ := siblingOddEvenSeries) (ψ := siblingEvenEvenSeries) (fun i hi j hj ↦ by
        simp only [coeff_siblingOddEvenSeries, coeff_siblingEvenEvenSeries, bideg_apply_zero,
          bideg_apply_one]
        rw [show 2 * (m + 1) - 1 - (2 * i + 1) = 2 * (m - i) by omega,
          show 2 * d 1 + 1 - 1 - 2 * j = 2 * (d 1 - j) by omega]),
      mul_comm siblingOddEvenSeries siblingEvenEvenSeries]
    cases h1 : d 1 with
    | zero => simp; ring
    | succ l =>
      have h11 : 1 ≤ m + 1 ∧ 1 ≤ l + 1 := ⟨hm1, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h11 h, show l + 1 - 1 = l by omega,
        sum_quad_eq (φ := siblingEvenOddSeries) (ψ := siblingOddOddSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingEvenOddSeries, coeff_siblingOddOddSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - 1 - 2 * i = 2 * (m - i) + 1 by omega,
            show 2 * (l + 1) + 1 - 1 - (2 * j + 1) = 2 * (l - j) + 1 by omega]),
        sum_quad_eq (φ := siblingOddOddSeries) (ψ := siblingEvenOddSeries) (fun i hi j hj ↦ by
          simp only [coeff_siblingOddOddSeries, coeff_siblingEvenOddSeries, bideg_apply_zero,
            bideg_apply_one]
          rw [show 2 * (m + 1) - 1 - (2 * i + 1) = 2 * (m - i) by omega,
            show 2 * (l + 1) + 1 - 1 - (2 * j + 1) = 2 * (l - j) + 1 by omega]),
        mul_comm siblingOddOddSeries siblingEvenOddSeries]
      ring

end CoupledEquations

end Papers.arxiv_2503_02663
