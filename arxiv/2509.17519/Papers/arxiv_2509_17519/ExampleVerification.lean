module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruqaya Hussein, Sergey Kryzhevich, Khosro
   Tajbakhsh, "Residual fertility and delay in sterile insect population dynamics",
   arXiv:2509.17519v1, https://arxiv.org/abs/2509.17519. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2509_17519.BoundaryStability
public import Papers.arxiv_2509_17519.CharEquation
public import Papers.arxiv_2509_17519.Equilibria

/-!
# Section 6 Numerical Example: Rigorous Equilibrium Location and Asymptotic Stability

Formalization of the Section 6 Example (lines 621–628) of the delayed sterile insect population
model with concrete parameters `exampleParameters`:
`a = 18`, `b = 35`, `c = 0.19`, `r = 0.99`, `ξ₁ = 0.02`, `ξ₂ = 1.5`, `ξ₃ = 0.1`.

## Main declarations

* **Coordinate enclosure for `exampleParameters`**:
  `Papers.arxiv_2509_17519.exampleParameters_coord_bounds` — for any positive equilibrium `e`
  of `exampleParameters` with total population `N = e 0 + e 1 + e 2 ∈ (898.9, 899)`,
  `e 0 ∈ (898, 899)`, `e 1 ∈ (0, 1/30)`, and `e 2 ∈ (0, 1/100)` (enclosing the paper's numerical
  values `N ≈ 898.972` and `E^* ≈ (898.943, 0.0259267, 0.00263897)`).
* **Zero-delay Hurwitz stability & `(H2)`**:
  `Papers.arxiv_2509_17519.exampleParameters_isHurwitzStable`,
  `Papers.arxiv_2509_17519.exampleParameters_condH2` — weighted Gershgorin proof
  (`d = ![10, 1, 1]`) that `(sitJac0 exampleParameters e + sitJac1 exampleParameters e)` is
  Hurwitz stable and `CondH2 exampleParameters e` holds.
* **Nonlinear local exponential asymptotic stability**:
  `Papers.arxiv_2509_17519.exampleParameters_ode_localExpDecay`,
  `Papers.arxiv_2509_17519.exampleParameters_dde_zero_localExpDecay` — existence of the positive
  equilibrium `E^*` in `(898, 899) × (0, 1/30) × (0, 1/100)` with `N^* ∈ (898.9, 899)` together
  with local exponential asymptotic stability for the non-delayed ODE system (3.1) (and zero-delay
  DDE).

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1), Section 6 (lines 621–628):
- Example (`a = 18, b = 35, ξ₁ = 0.02, ξ₂ = 1.5, ξ₃ = 0.1, r = 0.99, c = 0.19`):
  `exampleParameters_coord_bounds`, `exampleParameters_isHurwitzStable`,
  `exampleParameters_condH2`, `exampleParameters_ode_localExpDecay`,
  `exampleParameters_dde_zero_localExpDecay`.

## Formalization Notes

None.
-/

public section

open Filter Set

namespace Papers.arxiv_2509_17519

noncomputable section

section ExampleStability

/-- Coordinate enclosure for any positive equilibrium `e` of `exampleParameters` whose total
population `N = e 0 + e 1 + e 2` lies in `(898.9, 899)`:
`e 0 ∈ (898, 899)`, `e 1 ∈ (0, 1 / 30)`, and `e 2 ∈ (0, 1 / 100)`. -/
theorem exampleParameters_coord_bounds {e : Fin 3 → ℝ}
    (he : IsPositiveEq exampleParameters e)
    (hN : e 0 + e 1 + e 2 ∈ Ioo (8989 / 10 : ℝ) 899) :
    e 0 ∈ Ioo (898 : ℝ) 899 ∧ e 1 ∈ Ioo (0 : ℝ) (1 / 30) ∧ e 2 ∈ Ioo (0 : ℝ) (1 / 100) := by
  obtain ⟨hN_pos, _, hbal2, hbal1⟩ := positiveEq_balances he
  have he_pos := (isPositiveEq_iff exampleParameters e).mp he
  have hw_pos : 0 < e 0 := he_pos.2.1
  have hg_pos : 0 < e 1 := he_pos.2.2.1
  have hs_pos : 0 < e 2 := he_pos.2.2.2
  set N : ℝ := e 0 + e 1 + e 2
  have hdenw : 0 < 1 + e 0 := by linarith
  have hfrac_lt : e 0 / (1 + e 0) < 1 := (div_lt_one hdenw).mpr (by linarith)
  have he2_lt : e 2 < 1 / 100 := by
    have h2 : (19 / 100 : ℝ) * (e 0 / (1 + e 0)) = (4 / 50 : ℝ) * N * e 2 := by
      have hb := hbal2
      rw [exampleParameters_def] at hb
      norm_num at hb
      linarith [mul_div_assoc (19 / 100 : ℝ) (e 0) (1 + e 0)]
    have hlt1 : (4 / 50 : ℝ) * N * e 2 < 19 / 100 := by nlinarith [hfrac_lt]
    have hgt1 : (4 / 50 : ℝ) * (8989 / 10) * e 2 < (4 / 50 : ℝ) * N * e 2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hN.1 (by norm_num)) hs_pos
    linarith
  have he1_lt : e 1 < 1 / 30 := by
    have h1 : (35 : ℝ) * (e 0 / (1 + e 0)) = (3 / 2 : ℝ) * N * e 1 := by
      have hb := hbal1
      rw [exampleParameters_def] at hb
      norm_num at hb
      linarith [mul_div_assoc (35 : ℝ) (e 0) (1 + e 0)]
    have hlt1 : (3 / 2 : ℝ) * N * e 1 < 35 := by nlinarith [hfrac_lt]
    have hgt1 : (3 / 2 : ℝ) * (8989 / 10) * e 1 < (3 / 2 : ℝ) * N * e 1 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hN.1 (by norm_num)) hg_pos
    linarith
  have he0_gt : 898 < e 0 := by
    have hsum : e 0 = N - e 1 - e 2 := by dsimp [N]; ring
    linarith [hN.1]
  have he0_lt : e 0 < 899 := by
    have hsum : e 0 = N - e 1 - e 2 := by dsimp [N]; ring
    linarith [hN.2]
  exact ⟨⟨he0_gt, he0_lt⟩, ⟨hg_pos, he1_lt⟩, ⟨hs_pos, he2_lt⟩⟩

private lemma exampleParameters_jac_bounds {e : Fin 3 → ℝ}
    (he : IsPositiveEq exampleParameters e)
    (hN : e 0 + e 1 + e 2 ∈ Ioo (8989 / 10 : ℝ) 899) :
    let M := sitJac0 exampleParameters e + sitJac1 exampleParameters e
    M 0 0 < -17 ∧ |M 0 1| < 37 ∧ |M 0 2| < 38 ∧
      |M 1 0| < 1 ∧ M 1 1 < -1347 ∧ |M 1 2| < 1 ∧
      |M 2 0| < 1 ∧ |M 2 1| < 1 ∧ M 2 2 < -71 := by
  intro M
  obtain ⟨⟨hw_lo, hw_hi⟩, ⟨hg_pos, hg_hi⟩, ⟨hs_pos, hs_hi⟩⟩ := exampleParameters_coord_bounds he hN
  obtain ⟨_, hbal0, _, _⟩ := positiveEq_balances he
  set N : ℝ := e 0 + e 1 + e 2
  have hD_lo : (8999 / 10 : ℝ) < 1 + N := by linarith [hN.1]
  have hD_hi : 1 + N < 900 := by linarith [hN.2]
  have hD_pos : 0 < 1 + N := by linarith
  have hD1_lo : (899 : ℝ) < 1 + e 0 := by linarith
  have hD1_pos : 0 < 1 + e 0 := by linarith
  have hD_eq : 1 + e 0 + e 1 + e 2 = 1 + N := by dsimp [N]; ring
  have hfrac0 : (18 * e 0 + (99 / 100) * e 2) / (1 + N) = (1 / 50) * N := by
    have hb := hbal0
    rw [exampleParameters_def] at hb
    rw [div_eq_iff hD_pos.ne']
    linarith [hb]
  have h_ratio_lt : e 0 / (1 + N) < 1 := (div_lt_one hD_pos).mpr (by linarith)
  have h_ratio_gt : (898 / 900 : ℝ) < e 0 / (1 + N) := by
    rw [div_lt_div_iff₀ (by norm_num) hD_pos]; linarith
  have h_ratio_nn : 0 ≤ e 0 / (1 + N) := div_nonneg (by linarith) hD_pos.le
  -- Entry (0, 0) = coeffA2
  have h00 : M 0 0 < -17 := by
    have heq : M 0 0 = coeffA2 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_zero_zero, sitJac1_zero_zero]
    rw [heq, coeffA2_def, exampleParameters_def, hD_eq]
    have hrew : -(18 * e 0 ^ 2 / (1 + N) ^ 2) + 2 * 18 * e 0 / (1 + N) -
        e 2 * e 0 * (99 / 100) / (1 + N) ^ 2 + e 2 * (99 / 100) / (1 + N) -
        2 * e 0 * (1 / 50) - e 1 * (1 / 50) - e 2 * (1 / 50) =
        ((18 * e 0 + (99 / 100) * e 2) / (1 + N) - (1 / 50) * N) +
        (18 * (e 0 / (1 + N)) -
          ((18 * e 0 + (99 / 100) * e 2) / (1 + N)) * (e 0 / (1 + N)) -
          (1 / 50) * e 0) := by
      have hN_def : N = e 0 + e 1 + e 2 := rfl
      field_simp [hD_pos.ne']
      rw [hN_def]
      ring
    rw [hrew, hfrac0, sub_self, zero_add]
    have hmul_gt : (1 / 50 : ℝ) * (8989 / 10) * (898 / 900) <
        (1 / 50) * N * (e 0 / (1 + N)) :=
      mul_lt_mul' (by linarith [hN.1]) h_ratio_gt (by norm_num) (by linarith [hN.1])
    linarith
  -- Entry (0, 1) = coeffA3
  have h01 : |M 0 1| < 37 := by
    have heq : M 0 1 = coeffA3 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_zero_one, sitJac1_zero_one]
    rw [heq, coeffA3_def, exampleParameters_def, hD_eq]
    have hrew : -(18 * e 0 ^ 2 / (1 + N) ^ 2) - e 2 * e 0 * (99 / 100) / (1 + N) ^ 2 -
        e 0 * (1 / 50) =
        -((18 * e 0 + (99 / 100) * e 2) / (1 + N)) * (e 0 / (1 + N)) - e 0 * (1 / 50) := by
      field_simp [hD_pos.ne']; ring
    rw [hrew, hfrac0, abs_lt]
    have hmul_nn : 0 ≤ (1 / 50 : ℝ) * N * (e 0 / (1 + N)) :=
      mul_nonneg (by linarith [hN.1]) h_ratio_nn
    have hmul_lt : (1 / 50 : ℝ) * N * (e 0 / (1 + N)) < 18 :=
      calc (1 / 50 : ℝ) * N * (e 0 / (1 + N))
          ≤ (1 / 50) * N * 1 := mul_le_mul_of_nonneg_left h_ratio_lt.le (by linarith [hN.1])
        _ < 18 := by linarith [hN.2]
    constructor <;> linarith
  -- Entry (0, 2) = coeffA4
  have h02 : |M 0 2| < 38 := by
    have heq : M 0 2 = coeffA4 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_zero_two, sitJac1_zero_two]
    rw [heq, coeffA4_def, exampleParameters_def, hD_eq]
    have hrew : -(18 * e 0 ^ 2 / (1 + N) ^ 2) + e 0 * (99 / 100) / (1 + N) -
        e 2 * e 0 * (99 / 100) / (1 + N) ^ 2 - e 0 * (1 / 50) =
        (99 / 100 - (18 * e 0 + (99 / 100) * e 2) / (1 + N)) * (e 0 / (1 + N)) -
        e 0 * (1 / 50) := by
      field_simp [hD_pos.ne']; ring
    rw [hrew, hfrac0, abs_lt]
    have hcoef_neg : (99 / 100 : ℝ) - (1 / 50) * N < 0 := by linarith [hN.1]
    have hmul_le : (99 / 100 - (1 / 50) * N) * (e 0 / (1 + N)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef_neg.le h_ratio_nn
    have hmul_gt : -18 < (99 / 100 - (1 / 50) * N) * (e 0 / (1 + N)) := by
      have h1 : (99 / 100 - (1 / 50) * N) * 1 ≤
          (99 / 100 - (1 / 50) * N) * (e 0 / (1 + N)) :=
        mul_le_mul_of_nonpos_left h_ratio_lt.le hcoef_neg.le
      linarith [hN.2]
    constructor <;> linarith
  -- Entry (1, 0) = coeffB4
  have h10 : |M 1 0| < 1 := by
    have heq : M 1 0 = coeffB4 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_one_zero, sitJac1_one_zero]
    rw [heq, coeffB4_def, exampleParameters_def]
    have hrew : 35 / (1 + e 0) - e 0 * 35 / (1 + e 0) ^ 2 - e 1 * (3 / 2) =
        35 / (1 + e 0) ^ 2 - (3 / 2) * e 1 := by
      field_simp [hD1_pos.ne']; ring
    rw [hrew, abs_lt]
    have hsq_gt : (899 : ℝ) ^ 2 < (1 + e 0) ^ 2 :=
      pow_lt_pow_left₀ hD1_lo (by norm_num) (by decide)
    have hdiv_lt : 35 / (1 + e 0) ^ 2 < 35 / 899 ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq_gt
    have hdiv_nn : 0 ≤ 35 / (1 + e 0) ^ 2 := by positivity
    constructor <;> linarith
  -- Entry (1, 1) = coeffB7
  have h11 : M 1 1 < -1347 := by
    have heq : M 1 1 = coeffB7 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_one_one, sitJac1_one_one]
    rw [heq, coeffB7_def, exampleParameters_def]
    linarith
  -- Entry (1, 2) = coeffB6
  have h12 : |M 1 2| < 1 := by
    have heq : M 1 2 = coeffB6 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_one_two, sitJac1_one_two]
    rw [heq, coeffB6_def, exampleParameters_def, abs_lt]
    constructor <;> linarith
  -- Entry (2, 0) = coeffC8 + coeffC4
  have h20 : |M 2 0| < 1 := by
    have heq : M 2 0 = coeffC8 exampleParameters e + coeffC4 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_two_zero, sitJac1_two_zero]
    rw [heq, coeffC8_def, coeffC4_def, exampleParameters_def, hD_eq]
    have hrew1 : (19 / 100 : ℝ) / (1 + e 0) - e 0 * (19 / 100) / (1 + e 0) ^ 2 =
        (19 / 100) / (1 + e 0) ^ 2 := by
      field_simp [hD1_pos.ne']; ring
    have hrew2 : 18 * e 2 / (1 + N) - 18 * e 0 * e 2 / (1 + N) ^ 2 - e 2 * (1 / 10) -
        e 2 ^ 2 * (99 / 100) / (1 + N) ^ 2 =
        e 2 * (18 / (1 + N) - ((18 * e 0 + (99 / 100) * e 2) / (1 + N)) / (1 + N) - 1 / 10) := by
      field_simp [hD_pos.ne']; ring
    rw [hrew1, hrew2, hfrac0, abs_lt]
    have hsq_gt : (899 : ℝ) ^ 2 < (1 + e 0) ^ 2 :=
      pow_lt_pow_left₀ hD1_lo (by norm_num) (by decide)
    have hc8_nn : 0 ≤ (19 / 100 : ℝ) / (1 + e 0) ^ 2 := by positivity
    have hc8_lt : (19 / 100 : ℝ) / (1 + e 0) ^ 2 < (19 / 100) / 899 ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq_gt
    have h18_lt : 18 / (1 + N) < 1 / 40 := by rw [div_lt_iff₀ hD_pos]; linarith
    have h18_nn : 0 ≤ 18 / (1 + N) := by positivity
    have hmid_nn : 0 ≤ (1 / 50 : ℝ) * N / (1 + N) :=
      div_nonneg (by linarith [hN.1]) hD_pos.le
    have hmid_lt : (1 / 50 : ℝ) * N / (1 + N) < 1 / 50 := by
      rw [div_lt_iff₀ hD_pos]; linarith
    set q := 18 / (1 + N) - (1 / 50) * N / (1 + N) - 1 / 10
    have hq_lo : -1 < q := by dsimp [q]; linarith
    have hq_hi : q < 1 := by dsimp [q]; linarith
    have he2q_lo : -1 * e 2 < e 2 * q := by
      have := mul_lt_mul_of_pos_left hq_lo hs_pos
      linarith
    have he2q_hi : e 2 * q < 1 * e 2 := by
      have := mul_lt_mul_of_pos_left hq_hi hs_pos
      linarith
    constructor <;> linarith
  -- Entry (2, 1) = coeffC2
  have h21 : |M 2 1| < 1 := by
    have heq : M 2 1 = coeffC2 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_two_one, sitJac1_two_one]
    rw [heq, coeffC2_def, exampleParameters_def, hD_eq]
    have hrew : -(18 * e 0 * e 2 / (1 + N) ^ 2) - e 2 ^ 2 * (99 / 100) / (1 + N) ^ 2 -
        e 2 * (1 / 10) =
        -e 2 * (((18 * e 0 + (99 / 100) * e 2) / (1 + N)) / (1 + N) + 1 / 10) := by
      field_simp [hD_pos.ne']; ring
    rw [hrew, hfrac0, abs_lt]
    have hmid_nn : 0 ≤ (1 / 50 : ℝ) * N / (1 + N) :=
      div_nonneg (by linarith [hN.1]) hD_pos.le
    have hmid_lt : (1 / 50 : ℝ) * N / (1 + N) < 1 / 50 := by
      rw [div_lt_iff₀ hD_pos]; linarith
    set q := (1 / 50) * N / (1 + N) + 1 / 10
    have hq_nn : 0 ≤ q := by dsimp [q]; linarith
    have hq_lt : q < 1 := by dsimp [q]; linarith
    have he2q_nn : 0 ≤ e 2 * q := mul_nonneg hs_pos.le hq_nn
    have he2q_lt : e 2 * q < e 2 * 1 := mul_lt_mul_of_pos_left hq_lt hs_pos
    constructor <;> linarith
  -- Entry (2, 2) = coeffC3
  have h22 : M 2 2 < -71 := by
    have heq : M 2 2 = coeffC3 exampleParameters e := by
      simp [M, Matrix.add_apply, sitJac0_two_two, sitJac1_two_two]
    rw [heq, coeffC3_def, exampleParameters_def, hD_eq]
    have hrew : -(18 * e 0 * e 2 / (1 + N) ^ 2) + 18 * e 0 / (1 + N) -
        e 2 ^ 2 * (99 / 100) / (1 + N) ^ 2 + 2 * e 2 * (99 / 100) / (1 + N) -
        2 * e 2 * (1 / 10) - e 0 * (1 / 10) - e 1 * (1 / 10) =
        -e 2 * (((18 * e 0 + (99 / 100) * e 2) / (1 + N)) / (1 + N)) +
        (18 * e 0 + (99 / 100) * e 2) / (1 + N) +
        (99 / 100) * e 2 / (1 + N) - (1 / 10) * N - (1 / 10) * e 2 := by
      have hN_def : N = e 0 + e 1 + e 2 := rfl
      field_simp [hD_pos.ne']
      rw [hN_def]
      ring
    rw [hrew, hfrac0]
    have hmid_nn : 0 ≤ (1 / 50 : ℝ) * N / (1 + N) :=
      div_nonneg (by linarith [hN.1]) hD_pos.le
    have h1 : -e 2 * ((1 / 50 * N) / (1 + N)) ≤ 0 := by
      have : 0 ≤ e 2 * ((1 / 50 * N) / (1 + N)) := mul_nonneg hs_pos.le hmid_nn
      linarith
    have h2 : (99 / 100 : ℝ) * e 2 / (1 + N) < 1 / 100 := by
      rw [div_lt_iff₀ hD_pos]; linarith
    linarith [hN.1, hN.2]
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

/-- Hurwitz stability of `sitJac0 exampleParameters e + sitJac1 exampleParameters e` at any
positive equilibrium `e` of `exampleParameters` with `e 0 + e 1 + e 2 ∈ (898.9, 899)`. -/
theorem exampleParameters_isHurwitzStable {e : Fin 3 → ℝ}
    (he : IsPositiveEq exampleParameters e)
    (hN : e 0 + e 1 + e 2 ∈ Ioo (8989 / 10 : ℝ) 899) :
    (sitJac0 exampleParameters e + sitJac1 exampleParameters e).IsHurwitzStable := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := exampleParameters_jac_bounds he hN
  set M := sitJac0 exampleParameters e + sitJac1 exampleParameters e
  let d : Fin 3 → ℝ := ![10, 1, 1]
  have hd : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hsum_all (k : Fin 3) :
      |M k k| * d k + ∑ j ∈ Finset.univ.erase k, |M k j| * d j =
        |M k 0| * d 0 + |M k 1| * d 1 + |M k 2| * d 2 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ |M k j| * d j) (Finset.mem_univ k)
    exact h1.trans (Fin.sum_univ_three _)
  refine Matrix.isHurwitzStable_of_weighted_add_offDiagRowSum_neg hd fun i ↦ ?_
  match i with
  | 0 =>
    have hs := hsum_all 0
    change M 0 0 * 10 + ∑ j ∈ Finset.univ.erase 0, |M 0 j| * d j < 0
    change |M 0 0| * 10 + ∑ j ∈ Finset.univ.erase 0, |M 0 j| * d j =
      |M 0 0| * 10 + |M 0 1| * 1 + |M 0 2| * 1 at hs
    rw [abs_of_neg (by linarith : M 0 0 < 0)] at hs
    linarith
  | 1 =>
    have hs := hsum_all 1
    change M 1 1 * 1 + ∑ j ∈ Finset.univ.erase 1, |M 1 j| * d j < 0
    change |M 1 1| * 1 + ∑ j ∈ Finset.univ.erase 1, |M 1 j| * d j =
      |M 1 0| * 10 + |M 1 1| * 1 + |M 1 2| * 1 at hs
    rw [abs_of_neg (by linarith : M 1 1 < 0)] at hs
    linarith
  | 2 =>
    have hs := hsum_all 2
    change M 2 2 * 1 + ∑ j ∈ Finset.univ.erase 2, |M 2 j| * d j < 0
    change |M 2 2| * 1 + ∑ j ∈ Finset.univ.erase 2, |M 2 j| * d j =
      |M 2 0| * 10 + |M 2 1| * 1 + |M 2 2| * 1 at hs
    rw [abs_of_neg (by linarith : M 2 2 < 0)] at hs
    linarith

/-- Zero-delay Routh–Hurwitz condition `(H2)` holds for any positive equilibrium `e` of
`exampleParameters` with `e 0 + e 1 + e 2 ∈ (898.9, 899)`. -/
theorem exampleParameters_condH2 {e : Fin 3 → ℝ}
    (he : IsPositiveEq exampleParameters e)
    (hN : e 0 + e 1 + e 2 ∈ Ioo (8989 / 10 : ℝ) 899) :
    CondH2 exampleParameters e :=
  (isHurwitzStable_sitJac_iff_condH2 exampleParameters e).mp
    (exampleParameters_isHurwitzStable he hN)

/-- **Section 6 Example (Asymptotic stability for ODE system (3.1))**:
`exampleParameters` satisfies strict parameter positivity and `(H1)` (`ξ₁ < ξ₃`), and admits a
positive equilibrium `e` with `e 0 + e 1 + e 2 ∈ (898.9, 899)`, `e 0 ∈ (898, 899)`,
`e 1 ∈ (0, 1 / 30)`, `e 2 ∈ (0, 1 / 100)` (enclosing `N ≈ 898.972` and
`E^* ≈ (898.943, 0.0259267, 0.00263897)`), `CondH2 exampleParameters e`, and local exponential
asymptotic stability for the non-delayed ODE system `sitOdeField exampleParameters`. -/
theorem exampleParameters_ode_localExpDecay :
    exampleParameters.IsPositive ∧ exampleParameters.ξ₁ < exampleParameters.ξ₃ ∧
      ∃ e : Fin 3 → ℝ,
        IsPositiveEq exampleParameters e ∧
        e 0 + e 1 + e 2 ∈ Ioo (8989 / 10 : ℝ) 899 ∧
        e 0 ∈ Ioo (898 : ℝ) 899 ∧
        e 1 ∈ Ioo (0 : ℝ) (1 / 30) ∧
        e 2 ∈ Ioo (0 : ℝ) (1 / 100) ∧
        CondH2 exampleParameters e ∧
        ∀ {rad : ℝ}, 0 < rad →
          ∃ δ ∈ Ioo (0 : ℝ) rad, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
            ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Ici 0) →
              (∀ t ∈ Ici (0 : ℝ),
                HasDerivWithinAt x (sitOdeField exampleParameters (x t)) (Ici 0) t) →
              ‖x 0 - e‖ < δ →
              ∀ t ≥ (0 : ℝ),
                ‖x t - e‖ < rad ∧ ‖x t - e‖ ≤ K * Real.exp (-α * t) * ‖x 0 - e‖ := by
  obtain ⟨hp, hH1⟩ := exampleParameters_isPositive_and_H1
  obtain ⟨e, he, hN⟩ := exists_exampleParameters_isPositiveEq
  obtain ⟨he0, he1, he2⟩ := exampleParameters_coord_bounds he hN
  have hhurw := exampleParameters_isHurwitzStable he hN
  have hH2 := (isHurwitzStable_sitJac_iff_condH2 exampleParameters e).mp hhurw
  refine ⟨hp, hH1, e, he, hN, he0, he1, he2, hH2, fun {rad} hrad ↦ ?_⟩
  have hD1 : 1 + e 0 ≠ 0 := by linarith [he0.1]
  have hD : 1 + e 0 + e 1 + e 2 ≠ 0 := by linarith [hN.1]
  have he_eq := ((isPositiveEq_iff exampleParameters e).mp he).1
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hrad
    ((isEquilibrium_iff exampleParameters e).mp he_eq)
    (hasFDerivAt_sitOdeField exampleParameters hD1 hD) hhurw

/-- **Section 6 Example (Zero-delay DDE local exponential decay)**:
the positive equilibrium `e` of `exampleParameters` with `e 0 + e 1 + e 2 ∈ (898.9, 899)` is also
locally exponentially asymptotically stable for `IsSitDdeSol exampleParameters 0`. -/
theorem exampleParameters_dde_zero_localExpDecay {e : Fin 3 → ℝ}
    (he : IsPositiveEq exampleParameters e)
    (hN : e 0 + e 1 + e 2 ∈ Ioo (8989 / 10 : ℝ) 899) {rad : ℝ} (hrad : 0 < rad) :
    ∃ δ ∈ Ioo (0 : ℝ) rad, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ {x : ℝ → Fin 3 → ℝ} {M₀ : ℝ},
        IsSitDdeSol exampleParameters 0 x → 0 ≤ M₀ → M₀ < δ →
        (∀ s ∈ Icc (-(0 : ℝ)) 0, ‖x s - e‖ ≤ M₀) →
        ∀ t ≥ (0 : ℝ), ‖x t - e‖ < rad ∧ ‖x t - e‖ ≤ K * M₀ * Real.exp (-α * t) := by
  have he_pos := (isPositiveEq_iff exampleParameters e).mp he
  have hnn : e ∈ nonnegOctant := by
    rw [mem_nonnegOctant]
    exact ⟨he_pos.2.1.le, he_pos.2.2.1.le, he_pos.2.2.2.le⟩
  have hH2 := exampleParameters_condH2 he hN
  have hstab : ∀ z : ℂ,
      ODE.discreteDelayCharFun (sitJac0 exampleParameters e) (sitJac1 exampleParameters e) 0 z =
        0 → z.re < 0 := by
    intro z hz
    rw [discreteDelayCharFun_sitJac_eq] at hz
    exact (forall_re_neg_posCharPoly_zero_iff_condH2 exampleParameters e).mpr hH2 z hz
  exact sitField_localExpDecay_of_spectrallyStable he_pos.1 hnn le_rfl hstab hrad

end ExampleStability

end

end Papers.arxiv_2509_17519
