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
public import Papers.arxiv_2503_02663.TwoColorTrees

/-!
# Bivariate Generating Functions for Two-Colored Non-Isomorphic Binary Trees (`M(x, y)`)

This module formalizes the bivariate generating-function definitions, parity decompositions, `y = 0`
specializations, and coupled polynomial equations in the second half of Section `\label{TCRNIBT}` of
David Serena and William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism --
Generating Functions* (`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663), under standard Lean
axioms (see `Papers.«arxiv-2503.02663».TwoColorElimination` for the quadratic equations, formal
square roots, formal inverses, algebraic elimination chain, and main functional equation
`\label{GEN2}`):

1. Bivariate formal power series in `MvPowerSeries (Fin 2) ℚ` (`x = X 0`, `y = X 1`):
   `twoColorNonIsoSeries` (`M(x, y)`), `twoColorEvenNodesSeries` (`P(x, y)`),
   `twoColorOddEvenSeries` (`Q(x, y)`), `twoColorOddOddSeries` (`R(x, y)`),
   `twoColorEvenEvenSeries` (`P_0(x, y)`), `twoColorEvenOddSeries` (`P_1(x, y)`), and
   `twoColorPosBlackSeries`, with coefficient, constant-term, and out-of-bounds vanishing APIs.
2. Parity decompositions (`P(x, y) = P_0(x, y^2) + y P_1(x, y^2)`,
   `M(x, y) = P(x^2, y) + x Q(x^2, y^2) + x y R(x^2, y^2)`, `\label{MDEF}`, `\label{EQM11}`, and
   `\label{EQM13}`) and `y = 0` specializations (`M(x, 0) = G(x)`, `P_0(x, 0) = H(x)`,
   `Q(x, 0) = I(x)`, `P_0(x, 0) - x P_0(x, 0) Q(x, 0) = 1`, and
   `2 Q(x, 0) = M(x, 0) + x Q(x, 0)^2 + P_0(x, 0)^2`).
3. The four coupled polynomial equations (`\label{EQP0}`, `\label{EQP1}`, `\label{EQQ}`,
   `\label{EQR}`) and simplified `\label{EQP0B}`, `\label{EQP1B}`, proved from the parity
   recurrences in `TwoColorTrees.lean`, together with the repaired identity and literal-display
   refutation for the unnumbered intermediate display on `main.tex` lines 857–859.

## Main declarations

* Generating functions:
  `Papers.«arxiv-2503.02663».twoColorNonIsoSeries`,
  `Papers.«arxiv-2503.02663».twoColorEvenNodesSeries`,
  `Papers.«arxiv-2503.02663».twoColorOddEvenSeries`,
  `Papers.«arxiv-2503.02663».twoColorOddOddSeries`,
  `Papers.«arxiv-2503.02663».twoColorEvenEvenSeries`,
  `Papers.«arxiv-2503.02663».twoColorEvenOddSeries`,
  `Papers.«arxiv-2503.02663».twoColorPosBlackSeries`.
* Parity splits and `y = 0` specializations:
  `Papers.«arxiv-2503.02663».twoColorNonIsoSeries_eq_one_add_posBlack_add_zeroBlack`,
  `Papers.«arxiv-2503.02663».twoColorEvenNodesSeries_eq_even_add_odd`,
  `Papers.«arxiv-2503.02663».twoColorNonIsoSeries_eq_evenNodes_add_odd`,
  `Papers.«arxiv-2503.02663».twoColorNonIsoSeries_eq_split`,
  `Papers.«arxiv-2503.02663».twoColorNonIsoSeries_subst_zero`,
  `Papers.«arxiv-2503.02663».twoColorEvenEvenSeries_subst_zero`,
  `Papers.«arxiv-2503.02663».twoColorOddEvenSeries_subst_zero`,
  `Papers.«arxiv-2503.02663».twoColorEvenEvenSeries_subst_X0_zero_sub_mul_eq_one`,
  `Papers.«arxiv-2503.02663».two_mul_twoColorOddEvenSeries_subst_X0_zero`.
* Coupled polynomial equations and intermediate-display refutation:
  `Papers.«arxiv-2503.02663».twoColorNonIsoSeries_sq_eq_split`,
  `Papers.«arxiv-2503.02663».twoColorEvenEvenSeries_eq`,
  `Papers.«arxiv-2503.02663».twoColorEvenEvenSeries_eq_simplified`,
  `Papers.«arxiv-2503.02663».twoColorEvenOddSeries_eq`,
  `Papers.«arxiv-2503.02663».twoColorOddEvenSeries_eq`,
  `Papers.«arxiv-2503.02663».twoColorOddOddSeries_eq`,
  `Papers.«arxiv-2503.02663».twoColorOddOddSeries_sub_half_nonIso_eq`,
  `Papers.«arxiv-2503.02663».twoColorOddOddSeries_not_literal_unnumbered_display`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`), Section
`\label{TCRNIBT}` (lines 825–880, 896, 943–957, 998–1006, 1020, and 1030–1033).

## Formalization notes

In the unnumbered intermediate display on `main.tex` lines 857–859, the cross term
`2 Q(x, y) R(x, y)` omits the factor `x` (failing at the constant coefficient: `1/2 ≠ 3/2`); the
factor `x` is restored in `\label{EQR}` on line 878 (`twoColorOddOddSeries_sub_half_nonIso_eq` and
`twoColorOddOddSeries_not_literal_unnumbered_display`). See `TwoColorElimination.lean` for the
quadratic and square-root displays in lines 886–915.
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Bivariate Degree, Scaling, and Substitution Helpers on `MvPowerSeries (Fin 2) ℚ` -/

section BivariateHelpers

/-- Doubling `(1 / 2 : ℚ) • f` recovers `f` in `MvPowerSeries σ ℚ`. -/
theorem two_mul_smul_half {σ : Type*} (f : MvPowerSeries σ ℚ) :
    2 * ((1 / 2 : ℚ) • f) = f := by
  ext d
  simp only [two_mul, map_add, MvPowerSeries.coeff_smul]
  ring

/-- Cancellation of `2 * _` on `MvPowerSeries σ ℚ`. -/
theorem eq_of_two_mul_eq {σ : Type*} {f g : MvPowerSeries σ ℚ} (h : 2 * f = 2 * g) :
    f = g := by
  ext d
  have hd := congrArg (MvPowerSeries.coeff d) h
  simp only [two_mul, map_add] at hd
  linarith

/-- Bidegree `n e_0 + k e_1` in `Fin 2 →₀ ℕ` corresponding to the monomial `x^n y^k`. -/
noncomputable def twoColorBideg (n k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 k

/-- Definitional unfolding of `twoColorBideg`. -/
theorem twoColorBideg_def (n k : ℕ) :
    twoColorBideg n k = Finsupp.single 0 n + Finsupp.single 1 k := by
  rfl

/-- First coordinate (`x`-degree) of `twoColorBideg n k`. -/
@[simp, grind =]
theorem twoColorBideg_zero (n k : ℕ) : twoColorBideg n k 0 = n := by
  simp [twoColorBideg_def]

/-- Second coordinate (`y`-degree) of `twoColorBideg n k`. -/
@[simp, grind =]
theorem twoColorBideg_one (n k : ℕ) : twoColorBideg n k 1 = k := by
  simp [twoColorBideg_def]

/-- Decomposition of any `d : Fin 2 →₀ ℕ` as `twoColorBideg (d 0) (d 1)`. -/
theorem eq_twoColorBideg (d : Fin 2 →₀ ℕ) : d = twoColorBideg (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp

/-- `twoColorBideg 0 0` is the zero bidegree. -/
@[simp, grind =]
theorem twoColorBideg_zero_zero : twoColorBideg 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

private lemma twoColorBideg_inj {n₁ k₁ n₂ k₂ : ℕ} :
    twoColorBideg n₁ k₁ = twoColorBideg n₂ k₂ ↔ n₁ = n₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    exact ⟨by simpa using Finsupp.ext_iff.mp h 0, by simpa using Finsupp.ext_iff.mp h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Coefficient of `X 0 * f` (`x * f`) at bidegree `d`. -/
theorem coeff_X0_mul_bideg (f : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 0 * f) =
      if d 0 = 0 then 0 else MvPowerSeries.coeff (twoColorBideg (d 0 - 1) (d 1)) f := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases h0 : d 0 = 0
  · have hle : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ d) := by
      intro h
      have := h 0
      simp [h0] at this
    simp [h0, hle]
  · have hle : Finsupp.single (0 : Fin 2) 1 ≤ d := by
      intro i
      fin_cases i <;> simp
      omega
    have hsub : d - Finsupp.single (0 : Fin 2) 1 = twoColorBideg (d 0 - 1) (d 1) := by
      ext i
      fin_cases i <;> simp [twoColorBideg_def]
    simp [h0, hle, hsub]

/-- Coefficient of `X 1 * f` (`y * f`) at bidegree `d`. -/
theorem coeff_X1_mul_bideg (f : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 1 * f) =
      if d 1 = 0 then 0 else MvPowerSeries.coeff (twoColorBideg (d 0) (d 1 - 1)) f := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases h1 : d 1 = 0
  · have hle : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ d) := by
      intro h
      have := h 1
      simp [h1] at this
    simp [h1, hle]
  · have hle : Finsupp.single (1 : Fin 2) 1 ≤ d := by
      intro i
      fin_cases i <;> simp
      omega
    have hsub : d - Finsupp.single (1 : Fin 2) 1 = twoColorBideg (d 0) (d 1 - 1) := by
      ext i
      fin_cases i <;> simp [twoColorBideg_def]
    simp [h1, hle, hsub]

/-- Cauchy product formula for `f * g` at `twoColorBideg N C`. -/
theorem coeff_mul_twoColorBideg (f g : MvPowerSeries (Fin 2) ℚ) (N C : ℕ) :
    MvPowerSeries.coeff (twoColorBideg N C) (f * g) =
      ∑ l ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (C + 1),
        MvPowerSeries.coeff (twoColorBideg l m) f *
          MvPowerSeries.coeff (twoColorBideg (N - l) (C - m)) g := by
  classical
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij
    (fun lm : ℕ × ℕ ↦ (twoColorBideg lm.1 lm.2, twoColorBideg (N - lm.1) (C - lm.2)))
    (fun lm hlm ↦ ?_) (fun lm₁ _ lm₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_product, Finset.mem_range] at hlm
    rw [Finset.mem_antidiagonal]
    ext i
    fin_cases i <;> simp <;> omega
  · have h1 := (Prod.mk.inj heq).1
    rcases twoColorBideg_inj.mp h1 with ⟨hl, hm⟩
    exact Prod.ext hl hm
  · rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = N := by simpa using Finsupp.ext_iff.mp hp 0
    have h1 : p.1 1 + p.2 1 = C := by simpa using Finsupp.ext_iff.mp hp 1
    refine ⟨(p.1 0, p.1 1), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      omega
    · refine Prod.ext (eq_twoColorBideg p.1).symm ?_
      have h20 : N - p.1 0 = p.2 0 := by omega
      have h21 : C - p.1 1 = p.2 1 := by omega
      dsimp only
      rw [eq_twoColorBideg p.2, h20, h21]

/-- Substitutability of `![X 0 ^ a, X 1 ^ b]` when `a ≠ 0` and `b ≠ 0`. -/
theorem hasSubst_X_pow_pair {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a, MvPowerSeries.X 1 ^ b] := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
  fin_cases s <;> simp [zero_pow ha, zero_pow hb]

private lemma finsupp_prod_fin2 {M : Type*} [CommMonoid M] (e : Fin 2 →₀ ℕ)
    (g : Fin 2 → ℕ → M) (hg0 : ∀ i, g i 0 = 1) :
    e.prod g = g 0 (e 0) * g 1 (e 1) := by
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) g (fun i _ ↦ hg0 i),
    Fin.prod_univ_two]

/-- Coefficient of `f(x^a, y^b)` at bidegree `d` for `a ≠ 0` and `b ≠ 0`. -/
theorem coeff_subst_X_pow_pair {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (f.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a, MvPowerSeries.X 1 ^ b]) =
      if a ∣ d 0 ∧ b ∣ d 1 then MvPowerSeries.coeff (twoColorBideg (d 0 / a) (d 1 / b)) f
      else 0 := by
  have hS := hasSubst_X_pow_pair ha hb
  rw [MvPowerSeries.coeff_subst hS]
  have hterm : ∀ e : Fin 2 →₀ ℕ,
      (e.prod fun s m ↦
          (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a, MvPowerSeries.X 1 ^ b] s) ^ m) =
        MvPowerSeries.monomial (twoColorBideg (a * e 0) (b * e 1)) 1 := by
    intro e
    rw [finsupp_prod_fin2 e _ (fun _ ↦ pow_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← pow_mul, ← pow_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, mul_one, twoColorBideg_def]
  simp_rw [hterm, MvPowerSeries.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  split_ifs with hdiv
  · rcases hdiv with ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
    have hd0 : d 0 / a = q0 := by rw [hq0, Nat.mul_div_cancel_left _ ha0]
    have hd1 : d 1 / b = q1 := by rw [hq1, Nat.mul_div_cancel_left _ hb0]
    rw [finsum_eq_single _ (twoColorBideg q0 q1)]
    · have heq :
          d = twoColorBideg (a * (twoColorBideg q0 q1 0)) (b * (twoColorBideg q0 q1 1)) := by
        rw [eq_twoColorBideg d, twoColorBideg_zero, twoColorBideg_one, hq0, hq1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, hd0, hd1]
    · intro e he
      refine ite_eq_right_iff.mpr fun hde ↦ absurd ?_ he
      rw [eq_twoColorBideg e]
      have h0 : d 0 = a * e 0 := by simpa using Finsupp.ext_iff.mp hde 0
      have h1 : d 1 = b * e 1 := by simpa using Finsupp.ext_iff.mp hde 1
      have he0 : e 0 = q0 := Nat.mul_left_cancel ha0 (by omega)
      have he1 : e 1 = q1 := Nat.mul_left_cancel hb0 (by omega)
      rw [he0, he1]
  · refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    refine ite_eq_right_iff.mpr fun hde ↦ absurd ?_ hdiv
    have h0 : d 0 = a * e 0 := by simpa using Finsupp.ext_iff.mp hde 0
    have h1 : d 1 = b * e 1 := by simpa using Finsupp.ext_iff.mp hde 1
    exact ⟨⟨e 0, h0⟩, ⟨e 1, h1⟩⟩

private lemma coeff_subst_sq_pair (f : MvPowerSeries (Fin 2) ℚ) (N C : ℕ) :
    MvPowerSeries.coeff (twoColorBideg N C)
        (f.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2]) =
      if N % 2 = 0 ∧ C % 2 = 0 then MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2)) f
      else 0 := by
  simp only [coeff_subst_X_pow_pair two_ne_zero two_ne_zero, twoColorBideg_zero,
    twoColorBideg_one, Nat.dvd_iff_mod_eq_zero]

private lemma coeff_X1_mul_subst_sq_pair (f : MvPowerSeries (Fin 2) ℚ) (N C : ℕ) :
    MvPowerSeries.coeff (twoColorBideg N C)
        (MvPowerSeries.X 1 *
          f.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2]) =
      if N % 2 = 0 ∧ C % 2 = 1 then MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2)) f
      else 0 := by
  rw [coeff_X1_mul_bideg, twoColorBideg_zero, twoColorBideg_one]
  cases C with
  | zero => simp
  | succ C =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_subst_sq_pair]
    by_cases hN : N % 2 = 0
    · by_cases hC : C % 2 = 0
      · have hC1 : (C + 1) % 2 = 1 := by omega
        have hdiv : (C + 1) / 2 = C / 2 := by omega
        simp [hN, hC, hC1, hdiv]
      · have hC1 : (C + 1) % 2 ≠ 1 := by omega
        simp [hN, hC, hC1]
    · simp [hN]

private lemma coeff_X0_mul_subst_sq_pair (f : MvPowerSeries (Fin 2) ℚ) (N C : ℕ) :
    MvPowerSeries.coeff (twoColorBideg N C)
        (MvPowerSeries.X 0 *
          f.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2]) =
      if N % 2 = 1 ∧ C % 2 = 0 then MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2)) f
      else 0 := by
  rw [coeff_X0_mul_bideg, twoColorBideg_zero, twoColorBideg_one]
  cases N with
  | zero => simp
  | succ N =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_subst_sq_pair]
    by_cases hC : C % 2 = 0
    · by_cases hN : N % 2 = 0
      · have hN1 : (N + 1) % 2 = 1 := by omega
        have hdiv : (N + 1) / 2 = N / 2 := by omega
        simp [hC, hN, hN1, hdiv]
      · have hN1 : (N + 1) % 2 ≠ 1 := by omega
        simp [hC, hN, hN1]
    · simp [hC]

private lemma coeff_X0_X1_mul_subst_sq_pair (f : MvPowerSeries (Fin 2) ℚ) (N C : ℕ) :
    MvPowerSeries.coeff (twoColorBideg N C)
        (MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          f.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2]) =
      if N % 2 = 1 ∧ C % 2 = 1 then MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2)) f
      else 0 := by
  rw [mul_assoc, coeff_X0_mul_bideg, twoColorBideg_zero, twoColorBideg_one]
  cases N with
  | zero => simp
  | succ N =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_X1_mul_subst_sq_pair]
    by_cases hC : C % 2 = 1
    · by_cases hN : N % 2 = 0
      · have hN1 : (N + 1) % 2 = 1 := by omega
        have hdiv : (N + 1) / 2 = N / 2 := by omega
        simp [hC, hN, hN1, hdiv]
      · have hN1 : (N + 1) % 2 ≠ 1 := by omega
        simp [hC, hN, hN1]
    · simp [hC]

/-- Substitutability of `![PowerSeries.X, 0]` into a bivariate formal power series. -/
theorem hasSubst_ps_X_zero :
    MvPowerSeries.HasSubst (![PowerSeries.X, (0 : PowerSeries ℚ)] : Fin 2 → PowerSeries ℚ) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
  fin_cases s
  · change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℚ) = 0
    simp
  · simp

/-- Coefficient of the `y = 0` univariate specialization `f(x, 0) : PowerSeries ℚ`. -/
theorem coeff_subst_ps_X_zero (f : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    PowerSeries.coeff n (f.subst ![PowerSeries.X, (0 : PowerSeries ℚ)]) =
      MvPowerSeries.coeff (twoColorBideg n 0) f := by
  change MvPowerSeries.coeff (Finsupp.single () n)
    (f.subst ![PowerSeries.X, (0 : PowerSeries ℚ)]) =
      MvPowerSeries.coeff (twoColorBideg n 0) f
  rw [MvPowerSeries.coeff_subst hasSubst_ps_X_zero]
  rw [finsum_eq_single _ (twoColorBideg n 0)]
  · rw [finsupp_prod_fin2 (twoColorBideg n 0) _ (fun _ ↦ pow_zero _), twoColorBideg_zero,
      twoColorBideg_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, smul_eq_mul]
    change MvPowerSeries.coeff (twoColorBideg n 0) f *
      PowerSeries.coeff n (PowerSeries.X ^ n) = _
    simp
  · intro e he
    rw [finsupp_prod_fin2 e _ (fun _ ↦ pow_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    by_cases he1 : e 1 = 0
    · rw [he1, pow_zero, mul_one]
      change MvPowerSeries.coeff e f * PowerSeries.coeff n (PowerSeries.X ^ e 0) = 0
      have he0 : e 0 ≠ n := by
        intro h0
        apply he
        rw [eq_twoColorBideg e, h0, he1]
      rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm he0, mul_zero]
    · rw [zero_pow he1, mul_zero, map_zero, mul_zero]

/-- Coefficient of the bivariate `y = 0` specialization `f(x, 0) : MvPowerSeries (Fin 2) ℚ`. -/
theorem coeff_subst_X0_zero (f : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (f.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) =
      if d 1 = 0 then MvPowerSeries.coeff (twoColorBideg (d 0) 0) f else 0 := by
  rw [MvPowerSeries.coeff_subst MvPowerSeries.HasSubst.X_zero]
  split_ifs with hd1
  · rw [finsum_eq_single _ (twoColorBideg (d 0) 0)]
    · rw [finsupp_prod_fin2 (twoColorBideg (d 0) 0) _ (fun _ ↦ pow_zero _), twoColorBideg_zero,
        twoColorBideg_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, smul_eq_mul,
        MvPowerSeries.coeff_X_pow]
      have hd : d = Finsupp.single 0 (d 0) := by
        ext i
        fin_cases i <;> simp [hd1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, mul_one]
    · intro e he
      rw [finsupp_prod_fin2 e _ (fun _ ↦ pow_zero _)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      by_cases he1 : e 1 = 0
      · rw [he1, pow_zero, mul_one, MvPowerSeries.coeff_X_pow]
        have hne : d ≠ Finsupp.single 0 (e 0) := by
          intro h
          apply he
          have h0 : d 0 = e 0 := by simpa using Finsupp.ext_iff.mp h 0
          rw [eq_twoColorBideg e, h0, he1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · rw [zero_pow he1, mul_zero, map_zero, mul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    rw [finsupp_prod_fin2 e _ (fun _ ↦ pow_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    by_cases he1 : e 1 = 0
    · rw [he1, pow_zero, mul_one, MvPowerSeries.coeff_X_pow]
      have hne : d ≠ Finsupp.single 0 (e 0) := by
        intro h
        exact hd1 (by simpa using Finsupp.ext_iff.mp h 1)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · rw [zero_pow he1, mul_zero, map_zero, mul_zero]

/-- Specializing `y = 0` preserves the constant coefficient. -/
theorem constantCoeff_subst_X0_zero (f : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.constantCoeff
        (f.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) =
      MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_X0_zero]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma subst_X0_zero_eq_toMvPowerSeries (f : MvPowerSeries (Fin 2) ℚ) :
    f.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
      PowerSeries.toMvPowerSeries 0
        (f.subst (![PowerSeries.X, (0 : PowerSeries ℚ)] : Fin 2 → PowerSeries ℚ)) := by
  ext d
  rw [coeff_subst_X0_zero, PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.coeff_subst_single,
    coeff_subst_ps_X_zero]
  by_cases hd1 : d 1 = 0
  · have hds : d = Finsupp.single 0 (d 0) := by
      ext i
      fin_cases i <;> simp [hd1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd1 h, ite_eq_left_iff.mpr fun h ↦ absurd hds h]
  · have hnds : d ≠ Finsupp.single 0 (d 0) := by
      intro h
      exact hd1 (by simpa using Finsupp.ext_iff.mp h 1)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd1, ite_eq_right_iff.mpr fun h ↦ absurd h hnds]

end BivariateHelpers

/-! ### Generating Function Definitions and Coefficient APIs (`main.tex` lines 825–845) -/

section Definitions

/-- Generating function `M(x, y) = ∑_{n ≥ 0} ∑_{k = 0}^n B_{n, k} x^n y^k` of two-colored rooted
non-isomorphic binary trees (`main.tex` line 828). -/
noncomputable def twoColorNonIsoSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (twoColorNonIsoCount (d 0) (d 1) : ℚ)

/-- Definitional unfolding of `twoColorNonIsoSeries`. -/
theorem twoColorNonIsoSeries_def :
    twoColorNonIsoSeries = fun d : Fin 2 →₀ ℕ ↦ (twoColorNonIsoCount (d 0) (d 1) : ℚ) := by
  rfl

/-- Coefficient of `twoColorNonIsoSeries` (`M(x, y)`) at bidegree `d`. -/
@[simp, grind =]
theorem coeff_twoColorNonIsoSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d twoColorNonIsoSeries = (twoColorNonIsoCount (d 0) (d 1) : ℚ) := by
  rfl

/-- Constant coefficient `M(0, 0) = B_{0, 0} = 1`. -/
@[simp, grind =]
theorem constantCoeff_twoColorNonIsoSeries :
    MvPowerSeries.constantCoeff twoColorNonIsoSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twoColorNonIsoSeries]
  simp

/-- Out-of-bounds vanishing `[x^n y^k] M(x, y) = 0` for `k > n`. -/
theorem coeff_twoColorNonIsoSeries_eq_zero_of_gt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d twoColorNonIsoSeries = 0 := by
  rw [coeff_twoColorNonIsoSeries, twoColorNonIsoCount_eq_zero_of_gt hd, Nat.cast_zero]

/-- Generating function `P(x, y) = ∑_{n ≥ 0} ∑_{k = 0}^{2n} B_{2n, k} x^n y^k` (`main.tex` line
835). -/
noncomputable def twoColorEvenNodesSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (twoColorNonIsoCount (2 * d 0) (d 1) : ℚ)

/-- Definitional unfolding of `twoColorEvenNodesSeries`. -/
theorem twoColorEvenNodesSeries_def :
    twoColorEvenNodesSeries = fun d : Fin 2 →₀ ℕ ↦ (twoColorNonIsoCount (2 * d 0) (d 1) : ℚ) := by
  rfl

/-- Coefficient of `twoColorEvenNodesSeries` (`P(x, y)`) at bidegree `d`. -/
@[simp, grind =]
theorem coeff_twoColorEvenNodesSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d twoColorEvenNodesSeries = (twoColorNonIsoCount (2 * d 0) (d 1) : ℚ) := by
  rfl

/-- Constant coefficient `P(0, 0) = B_{0, 0} = 1`. -/
@[simp, grind =]
theorem constantCoeff_twoColorEvenNodesSeries :
    MvPowerSeries.constantCoeff twoColorEvenNodesSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twoColorEvenNodesSeries]
  simp

/-- Out-of-bounds vanishing `[x^n y^k] P(x, y) = 0` for `k > 2n`. -/
theorem coeff_twoColorEvenNodesSeries_eq_zero_of_gt {d : Fin 2 →₀ ℕ} (hd : 2 * d 0 < d 1) :
    MvPowerSeries.coeff d twoColorEvenNodesSeries = 0 := by
  rw [coeff_twoColorEvenNodesSeries, twoColorNonIsoCount_eq_zero_of_gt hd, Nat.cast_zero]

/-- Generating function `Q(x, y) = ∑_{n ≥ 0} ∑_{k = 0}^n B_{2n + 1, 2k} x^n y^k` (`main.tex` line
836). -/
noncomputable def twoColorOddEvenSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (twoColorNonIsoCount (2 * d 0 + 1) (2 * d 1) : ℚ)

/-- Definitional unfolding of `twoColorOddEvenSeries`. -/
theorem twoColorOddEvenSeries_def :
    twoColorOddEvenSeries =
      fun d : Fin 2 →₀ ℕ ↦ (twoColorNonIsoCount (2 * d 0 + 1) (2 * d 1) : ℚ) := by
  rfl

/-- Coefficient of `twoColorOddEvenSeries` (`Q(x, y)`) at bidegree `d`. -/
@[simp, grind =]
theorem coeff_twoColorOddEvenSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d twoColorOddEvenSeries =
      (twoColorNonIsoCount (2 * d 0 + 1) (2 * d 1) : ℚ) := by
  rfl

/-- Constant coefficient `Q(0, 0) = B_{1, 0} = 1`. -/
@[simp, grind =]
theorem constantCoeff_twoColorOddEvenSeries :
    MvPowerSeries.constantCoeff twoColorOddEvenSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twoColorOddEvenSeries]
  simp

/-- Out-of-bounds vanishing `[x^n y^k] Q(x, y) = 0` for `k > n`. -/
theorem coeff_twoColorOddEvenSeries_eq_zero_of_gt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d twoColorOddEvenSeries = 0 := by
  rw [coeff_twoColorOddEvenSeries, twoColorNonIsoCount_eq_zero_of_gt (by omega), Nat.cast_zero]

/-- Generating function `R(x, y) = ∑_{n ≥ 0} ∑_{k = 0}^n B_{2n + 1, 2k + 1} x^n y^k` (`main.tex`
line 837). -/
noncomputable def twoColorOddOddSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (twoColorNonIsoCount (2 * d 0 + 1) (2 * d 1 + 1) : ℚ)

/-- Definitional unfolding of `twoColorOddOddSeries`. -/
theorem twoColorOddOddSeries_def :
    twoColorOddOddSeries =
      fun d : Fin 2 →₀ ℕ ↦ (twoColorNonIsoCount (2 * d 0 + 1) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Coefficient of `twoColorOddOddSeries` (`R(x, y)`) at bidegree `d`. -/
@[simp, grind =]
theorem coeff_twoColorOddOddSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d twoColorOddOddSeries =
      (twoColorNonIsoCount (2 * d 0 + 1) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Constant coefficient `R(0, 0) = B_{1, 1} = 1`. -/
@[simp, grind =]
theorem constantCoeff_twoColorOddOddSeries :
    MvPowerSeries.constantCoeff twoColorOddOddSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twoColorOddOddSeries]
  simp

/-- Out-of-bounds vanishing `[x^n y^k] R(x, y) = 0` for `k > n`. -/
theorem coeff_twoColorOddOddSeries_eq_zero_of_gt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d twoColorOddOddSeries = 0 := by
  rw [coeff_twoColorOddOddSeries, twoColorNonIsoCount_eq_zero_of_gt (by omega), Nat.cast_zero]

/-- Auxiliary generating function `P_0(x, y) = ∑_{n ≥ 0} ∑_{k = 0}^n B_{2n, 2k} x^n y^k`
(`main.tex` line 843). -/
noncomputable def twoColorEvenEvenSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (twoColorNonIsoCount (2 * d 0) (2 * d 1) : ℚ)

/-- Definitional unfolding of `twoColorEvenEvenSeries`. -/
theorem twoColorEvenEvenSeries_def :
    twoColorEvenEvenSeries =
      fun d : Fin 2 →₀ ℕ ↦ (twoColorNonIsoCount (2 * d 0) (2 * d 1) : ℚ) := by
  rfl

/-- Coefficient of `twoColorEvenEvenSeries` (`P_0(x, y)`) at bidegree `d`. -/
@[simp, grind =]
theorem coeff_twoColorEvenEvenSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d twoColorEvenEvenSeries =
      (twoColorNonIsoCount (2 * d 0) (2 * d 1) : ℚ) := by
  rfl

/-- Constant coefficient `P_0(0, 0) = B_{0, 0} = 1`. -/
@[simp, grind =]
theorem constantCoeff_twoColorEvenEvenSeries :
    MvPowerSeries.constantCoeff twoColorEvenEvenSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twoColorEvenEvenSeries]
  simp

/-- Out-of-bounds vanishing `[x^n y^k] P_0(x, y) = 0` for `k > n`. -/
theorem coeff_twoColorEvenEvenSeries_eq_zero_of_gt {d : Fin 2 →₀ ℕ} (hd : d 0 < d 1) :
    MvPowerSeries.coeff d twoColorEvenEvenSeries = 0 := by
  rw [coeff_twoColorEvenEvenSeries, twoColorNonIsoCount_eq_zero_of_gt (by omega), Nat.cast_zero]

/-- Auxiliary generating function `P_1(x, y) = ∑_{n ≥ 1} ∑_{k = 0}^{n - 1} B_{2n, 2k + 1} x^n y^k`
(`main.tex` line 844). -/
noncomputable def twoColorEvenOddSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (twoColorNonIsoCount (2 * d 0) (2 * d 1 + 1) : ℚ)

/-- Definitional unfolding of `twoColorEvenOddSeries`. -/
theorem twoColorEvenOddSeries_def :
    twoColorEvenOddSeries =
      fun d : Fin 2 →₀ ℕ ↦ (twoColorNonIsoCount (2 * d 0) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Coefficient of `twoColorEvenOddSeries` (`P_1(x, y)`) at bidegree `d`. -/
@[simp, grind =]
theorem coeff_twoColorEvenOddSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d twoColorEvenOddSeries =
      (twoColorNonIsoCount (2 * d 0) (2 * d 1 + 1) : ℚ) := by
  rfl

/-- Constant coefficient `P_1(0, 0) = B_{0, 1} = 0`. -/
@[simp, grind =]
theorem constantCoeff_twoColorEvenOddSeries :
    MvPowerSeries.constantCoeff twoColorEvenOddSeries = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twoColorEvenOddSeries]
  simp

/-- Vanishing at `n = 0`: `[x^0 y^k] P_1(x, y) = 0` (`main.tex` line 844 starts at `n = 1`). -/
theorem coeff_twoColorEvenOddSeries_eq_zero_of_zero {d : Fin 2 →₀ ℕ} (hd : d 0 = 0) :
    MvPowerSeries.coeff d twoColorEvenOddSeries = 0 := by
  rw [coeff_twoColorEvenOddSeries, hd]
  simp

/-- Out-of-bounds vanishing `[x^n y^k] P_1(x, y) = 0` for `k ≥ n` (`main.tex` line 844 ends at
`k = n - 1`). -/
theorem coeff_twoColorEvenOddSeries_eq_zero_of_le {d : Fin 2 →₀ ℕ} (hd : d 0 ≤ d 1) :
    MvPowerSeries.coeff d twoColorEvenOddSeries = 0 := by
  rw [coeff_twoColorEvenOddSeries, twoColorNonIsoCount_eq_zero_of_gt (by omega), Nat.cast_zero]

/-- Series of positive-black terms `∑_{n ≥ 1} ∑_{k = 1}^n B_{n, k} x^n y^k` (`main.tex` line
829). -/
noncomputable def twoColorPosBlackSeries : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if 1 ≤ d 0 ∧ 1 ≤ d 1 then (twoColorNonIsoCount (d 0) (d 1) : ℚ) else 0

/-- Definitional unfolding of `twoColorPosBlackSeries`. -/
theorem twoColorPosBlackSeries_def :
    twoColorPosBlackSeries =
      fun d : Fin 2 →₀ ℕ ↦
        if 1 ≤ d 0 ∧ 1 ≤ d 1 then (twoColorNonIsoCount (d 0) (d 1) : ℚ) else 0 := by
  rfl

/-- Coefficient of `twoColorPosBlackSeries` at bidegree `d`. -/
@[simp, grind =]
theorem coeff_twoColorPosBlackSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d twoColorPosBlackSeries =
      if 1 ≤ d 0 ∧ 1 ≤ d 1 then (twoColorNonIsoCount (d 0) (d 1) : ℚ) else 0 := by
  rfl

end Definitions

/-! ### Parity Decompositions and `y = 0` Specializations (`main.tex` lines 829, 848–853, 896,
943–957) -/

section DecompositionsAndSpecializations

/-- Decomposition `M(x, y) = 1 + ∑_{n ≥ 1} ∑_{k = 1}^n B_{n, k} x^n y^k + ∑_{n ≥ 1} B_{n, 0} x^n`
(`main.tex` line 829). -/
theorem twoColorNonIsoSeries_eq_one_add_posBlack_add_zeroBlack :
    twoColorNonIsoSeries =
      1 + twoColorPosBlackSeries +
        (twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, 0] - 1) := by
  ext d
  simp only [map_add, map_sub, MvPowerSeries.coeff_one, coeff_twoColorNonIsoSeries,
    coeff_twoColorPosBlackSeries, coeff_subst_X0_zero, twoColorBideg_zero, twoColorBideg_one]
  by_cases hd0 : d 0 = 0
  · by_cases hd1 : d 1 = 0
    · have hd : d = 0 := by
        ext i
        fin_cases i <;> simp [hd0, hd1]
      simp [hd]
    · have hd : d ≠ 0 := fun h ↦ hd1 (by simpa using Finsupp.ext_iff.mp h 1)
      have hgt : 0 < d 1 := by omega
      rw [hd0, twoColorNonIsoCount_eq_zero_of_gt hgt]
      simp [hd, hd1]
  · have hd : d ≠ 0 := fun h ↦ hd0 (by simpa using Finsupp.ext_iff.mp h 0)
    have hd0' : 1 ≤ d 0 := by omega
    by_cases hd1 : d 1 = 0
    · simp [hd, hd0', hd1]
    · have hd1' : 1 ≤ d 1 := by omega
      simp [hd, hd0', hd1, hd1']

/-- Parity decomposition `P(x, y) = P_0(x, y^2) + y P_1(x, y^2)` (`main.tex` line 848). -/
theorem twoColorEvenNodesSeries_eq_even_add_odd :
    twoColorEvenNodesSeries =
      twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 1 *
          twoColorEvenOddSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] := by
  ext d
  rw [eq_twoColorBideg d]
  set n := d 0
  set c := d 1
  have hx1 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.X 0 ^ 1 :=
    (pow_one _).symm
  rw [map_add, coeff_twoColorEvenNodesSeries, coeff_X1_mul_bideg, hx1,
    coeff_subst_X_pow_pair one_ne_zero two_ne_zero, twoColorBideg_zero, twoColorBideg_one]
  rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hc : c = 2 * k := by omega
    have hdiv : 1 ∣ n ∧ 2 ∣ c := ⟨one_dvd _, ⟨k, hc⟩⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiv h]
    cases k with
    | zero =>
      simp [hc]
    | succ k =>
      have hc0 : c ≠ 0 := by omega
      have hndiv : ¬ (1 ∣ twoColorBideg n (c - 1) 0 ∧ 2 ∣ twoColorBideg n (c - 1) 1) := by
        rw [twoColorBideg_one]
        rintro ⟨_, ⟨r, hr⟩⟩
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc0,
        coeff_subst_X_pow_pair one_ne_zero two_ne_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hndiv]
      simp [hc]
  · have hc : c = 2 * k + 1 := by omega
    have hc0 : c ≠ 0 := by omega
    have hndiv : ¬ (1 ∣ n ∧ 2 ∣ c) := by
      rintro ⟨_, ⟨r, hr⟩⟩
      omega
    have hdiv : 1 ∣ twoColorBideg n (c - 1) 0 ∧ 2 ∣ twoColorBideg n (c - 1) 1 := by
      rw [twoColorBideg_one]
      exact ⟨one_dvd _, ⟨k, by omega⟩⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndiv,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc0,
      coeff_subst_X_pow_pair one_ne_zero two_ne_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hdiv h]
    simp [hc]

/-- Four-way parity decomposition `M(x, y) = P_0(x^2, y^2) + y P_1(x^2, y^2) + x Q(x^2, y^2) +
x y R(x^2, y^2)` (`\label{MDEF}` line 896 and `\label{EQM11}` line 1020). -/
theorem twoColorNonIsoSeries_eq_split :
    twoColorNonIsoSeries =
      twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 1 *
          twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 0 *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  ext d
  rw [eq_twoColorBideg d]
  set N := d 0
  set C := d 1
  simp only [map_add, coeff_twoColorNonIsoSeries, coeff_subst_sq_pair, coeff_X1_mul_subst_sq_pair,
    coeff_X0_mul_subst_sq_pair, coeff_X0_X1_mul_subst_sq_pair, coeff_twoColorEvenEvenSeries,
    coeff_twoColorEvenOddSeries, coeff_twoColorOddEvenSeries, coeff_twoColorOddOddSeries,
    twoColorBideg_zero, twoColorBideg_one]
  rcases Nat.even_or_odd N with ⟨n, hn⟩ | ⟨n, hn⟩ <;>
    rcases Nat.even_or_odd C with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hN0 : N % 2 = 0 := by omega
    have hC0 : C % 2 = 0 := by omega
    have hN2 : 2 * (N / 2) = N := by omega
    have hC2 : 2 * (C / 2) = C := by omega
    simp [hN0, hC0, hN2, hC2]
  · have hN0 : N % 2 = 0 := by omega
    have hC1 : C % 2 = 1 := by omega
    have hN2 : 2 * (N / 2) = N := by omega
    have hC2 : 2 * (C / 2) + 1 = C := by omega
    simp [hN0, hC1, hN2, hC2]
  · have hN1 : N % 2 = 1 := by omega
    have hC0 : C % 2 = 0 := by omega
    have hN2 : 2 * (N / 2) + 1 = N := by omega
    have hC2 : 2 * (C / 2) = C := by omega
    simp [hN1, hC0, hN2, hC2]
  · have hN1 : N % 2 = 1 := by omega
    have hC1 : C % 2 = 1 := by omega
    have hN2 : 2 * (N / 2) + 1 = N := by omega
    have hC2 : 2 * (C / 2) + 1 = C := by omega
    simp [hN1, hC1, hN2, hC2]

/-- Parity decomposition `M(x, y) = P(x^2, y) + x Q(x^2, y^2) + x y R(x^2, y^2)` (`main.tex` line
852). -/
theorem twoColorNonIsoSeries_eq_evenNodes_add_odd :
    twoColorNonIsoSeries =
      twoColorEvenNodesSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] +
        MvPowerSeries.X 0 *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  have h12 : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ), MvPowerSeries.X 1 ^ 2] := by
    simpa using hasSubst_X_pow_pair one_ne_zero two_ne_zero
  have h21 : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1] := by
    simpa using hasSubst_X_pow_pair two_ne_zero one_ne_zero
  have hcomp :
      (fun s ↦ MvPowerSeries.subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1]
          (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ), MvPowerSeries.X 1 ^ 2] s)) =
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] := by
    ext s
    fin_cases s
    · simp [MvPowerSeries.subst_X h21]
    · simp [MvPowerSeries.subst_pow h21, MvPowerSeries.subst_X h21]
  rw [twoColorNonIsoSeries_eq_split, twoColorEvenNodesSeries_eq_even_add_odd,
    MvPowerSeries.subst_add h21, MvPowerSeries.subst_mul h21, MvPowerSeries.subst_X h21,
    MvPowerSeries.subst_comp_subst_apply h12 h21, MvPowerSeries.subst_comp_subst_apply h12 h21,
    hcomp]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Specialization `M(x, 0) = G(x)` in `PowerSeries ℚ` (`main.tex` line 950). -/
theorem twoColorNonIsoSeries_subst_zero :
    twoColorNonIsoSeries.subst ![PowerSeries.X, (0 : PowerSeries ℚ)] =
      nonIsoBinaryTreeSeries := by
  ext n
  rw [coeff_subst_ps_X_zero, coeff_twoColorNonIsoSeries, twoColorBideg_zero, twoColorBideg_one,
    twoColorNonIsoCount_zero_right, coeff_nonIsoBinaryTreeSeries]

/-- Specialization `P_0(x, 0) = H(x)` in `PowerSeries ℚ` (`main.tex` line 950). -/
theorem twoColorEvenEvenSeries_subst_zero :
    twoColorEvenEvenSeries.subst ![PowerSeries.X, (0 : PowerSeries ℚ)] =
      evenNonIsoBinaryTreeSeries := by
  ext n
  rw [coeff_subst_ps_X_zero, coeff_twoColorEvenEvenSeries, twoColorBideg_zero, twoColorBideg_one,
    mul_zero, twoColorNonIsoCount_zero_right, coeff_evenNonIsoBinaryTreeSeries]

/-- Specialization `Q(x, 0) = I(x)` in `PowerSeries ℚ` (`main.tex` line 950). -/
theorem twoColorOddEvenSeries_subst_zero :
    twoColorOddEvenSeries.subst ![PowerSeries.X, (0 : PowerSeries ℚ)] =
      oddNonIsoBinaryTreeSeries := by
  ext n
  rw [coeff_subst_ps_X_zero, coeff_twoColorOddEvenSeries, twoColorBideg_zero, twoColorBideg_one,
    mul_zero, twoColorNonIsoCount_zero_right, coeff_oddNonIsoBinaryTreeSeries]

/-- Specialization `M(x, 0) = G(x)` embedded in `MvPowerSeries (Fin 2) ℚ`. -/
theorem twoColorNonIsoSeries_subst_X0_zero :
    twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
      nonIsoBinaryTreeSeries.toMvPowerSeries 0 := by
  rw [subst_X0_zero_eq_toMvPowerSeries, twoColorNonIsoSeries_subst_zero]

/-- Specialization `P_0(x, 0) = H(x)` embedded in `MvPowerSeries (Fin 2) ℚ`. -/
theorem twoColorEvenEvenSeries_subst_X0_zero :
    twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
      evenNonIsoBinaryTreeSeries.toMvPowerSeries 0 := by
  rw [subst_X0_zero_eq_toMvPowerSeries, twoColorEvenEvenSeries_subst_zero]

/-- Specialization `Q(x, 0) = I(x)` embedded in `MvPowerSeries (Fin 2) ℚ`. -/
theorem twoColorOddEvenSeries_subst_X0_zero :
    twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
      oddNonIsoBinaryTreeSeries.toMvPowerSeries 0 := by
  rw [subst_X0_zero_eq_toMvPowerSeries, twoColorOddEvenSeries_subst_zero]

/-- Specialization identity `P_0(x, 0) - x P_0(x, 0) Q(x, 0) = 1` (`main.tex` line 957, from
`\label{H2}`). -/
theorem twoColorEvenEvenSeries_subst_X0_zero_sub_mul_eq_one :
    twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] -
        MvPowerSeries.X 0 *
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
      1 := by
  have hH := congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) evenNonIsoBinaryTreeSeries_eq
  simp only [map_add, map_one, map_mul, PowerSeries.toMvPowerSeries_X] at hH
  rw [twoColorEvenEvenSeries_subst_X0_zero, twoColorOddEvenSeries_subst_X0_zero]
  linear_combination hH

/-- Specialization identity `2 Q(x, 0) = M(x, 0) + x Q(x, 0)^2 + P_0(x, 0)^2` in
`MvPowerSeries (Fin 2) ℚ` (`\label{I2}` on `main.tex` line 945). -/
theorem two_mul_twoColorOddEvenSeries_subst_X0_zero :
    2 * twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
      twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] +
        MvPowerSeries.X 0 *
          (twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2 +
        (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2 := by
  have hI := congrArg (PowerSeries.toMvPowerSeries (0 : Fin 2)) oddNonIsoBinaryTreeSeries_eq
  simp only [map_smul, map_add, map_mul, map_pow, PowerSeries.toMvPowerSeries_X] at hI
  rw [twoColorOddEvenSeries_subst_X0_zero, twoColorNonIsoSeries_subst_X0_zero,
    twoColorEvenEvenSeries_subst_X0_zero]
  conv_lhs => rw [hI, two_mul_smul_half]

end DecompositionsAndSpecializations

/-! ### Coupled Polynomial Generating-Function Equations (`\label{EQP0}`–`\label{EQR}`,
`\label{EQP0B}`, `\label{EQP1B}`, `\label{EQM13}`) -/

section CoupledEquations

/-- Squaring `\label{EQM11}` / `\label{MDEF}` (`\label{EQM13}` on `main.tex` lines 1030–1033). -/
theorem twoColorNonIsoSeries_sq_eq_split :
    twoColorNonIsoSeries ^ 2 =
      (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) ^ 2 +
        MvPowerSeries.X 1 ^ 2 *
          (twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) ^ 2 +
        MvPowerSeries.X 0 ^ 2 *
          (twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) ^ 2 +
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 *
          (twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) ^ 2 +
        2 * MvPowerSeries.X 1 *
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        2 * MvPowerSeries.X 0 *
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 *
          twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  conv_lhs => rw [twoColorNonIsoSeries_eq_split]
  ring

private lemma twoColorNonIsoSeries_sq_parity_blocks :
    twoColorNonIsoSeries ^ 2 =
      (twoColorEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
          MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2).subst
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] +
      MvPowerSeries.X 1 *
        (2 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
            2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries).subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] +
      MvPowerSeries.X 0 *
        (2 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
            2 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries).subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] +
      MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (2 * twoColorEvenOddSeries * twoColorOddEvenSeries +
            2 * twoColorEvenEvenSeries * twoColorOddOddSeries).subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] := by
  have h22 := hasSubst_X_pow_pair two_ne_zero two_ne_zero
  have h2 : (2 : MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.C 2 := (map_ofNat MvPowerSeries.C 2).symm
  rw [twoColorNonIsoSeries_sq_eq_split]
  simp only [MvPowerSeries.subst_add h22, MvPowerSeries.subst_mul h22, MvPowerSeries.subst_pow h22,
    MvPowerSeries.subst_X h22, Matrix.cons_val_zero, Matrix.cons_val_one, h2,
    MvPowerSeries.subst_C]
  ring

private lemma conv_twoColor_eq_parity_blocks (N C : ℕ) :
    (∑ l ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (C + 1),
      (twoColorNonIsoCount l m : ℚ) * (twoColorNonIsoCount (N - l) (C - m) : ℚ)) =
    (if N % 2 = 0 ∧ C % 2 = 0 then
      MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2))
        (twoColorEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
          MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2)
    else 0) +
    (if N % 2 = 0 ∧ C % 2 = 1 then
      MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2))
        (2 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
          2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries)
    else 0) +
    (if N % 2 = 1 ∧ C % 2 = 0 then
      MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2))
        (2 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
          2 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries)
    else 0) +
    (if N % 2 = 1 ∧ C % 2 = 1 then
      MvPowerSeries.coeff (twoColorBideg (N / 2) (C / 2))
        (2 * twoColorEvenOddSeries * twoColorOddEvenSeries +
          2 * twoColorEvenEvenSeries * twoColorOddOddSeries)
    else 0) := by
  have h := congrArg (MvPowerSeries.coeff (twoColorBideg N C)) twoColorNonIsoSeries_sq_parity_blocks
  rw [sq, coeff_mul_twoColorBideg] at h
  simp only [coeff_twoColorNonIsoSeries, twoColorBideg_zero, twoColorBideg_one] at h
  rw [h]
  simp only [map_add, coeff_subst_sq_pair, coeff_X1_mul_subst_sq_pair, coeff_X0_mul_subst_sq_pair,
    coeff_X0_X1_mul_subst_sq_pair]

private lemma conv_even_even_eq_coeff (n k : ℕ) :
    (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
      (twoColorNonIsoCount l m : ℚ) * (twoColorNonIsoCount (2 * n - l) (2 * k - m) : ℚ)) =
    MvPowerSeries.coeff (twoColorBideg n k)
      (twoColorEvenEvenSeries ^ 2 + MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
        MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2) := by
  rw [conv_twoColor_eq_parity_blocks (2 * n) (2 * k)]
  simp

private lemma conv_even_odd_eq_coeff (n k : ℕ) :
    (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 2),
      (twoColorNonIsoCount l m : ℚ) * (twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m) : ℚ)) =
    MvPowerSeries.coeff (twoColorBideg n k)
      (2 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
        2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega,
    conv_twoColor_eq_parity_blocks (2 * n) (2 * k + 1)]
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [hm, hd]

private lemma conv_odd_even_eq_coeff (n k : ℕ) :
    (∑ l ∈ Finset.range (2 * n + 2), ∑ m ∈ Finset.range (2 * k + 1),
      (twoColorNonIsoCount l m : ℚ) * (twoColorNonIsoCount (2 * n + 1 - l) (2 * k - m) : ℚ)) =
    MvPowerSeries.coeff (twoColorBideg n k)
      (2 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
        2 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries) := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega,
    conv_twoColor_eq_parity_blocks (2 * n + 1) (2 * k)]
  have hn : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [hn, hd]

private lemma conv_odd_odd_eq_coeff (n k : ℕ) :
    (∑ l ∈ Finset.range (2 * n + 2), ∑ m ∈ Finset.range (2 * k + 2),
      (twoColorNonIsoCount l m : ℚ) *
        (twoColorNonIsoCount (2 * n + 1 - l) (2 * k + 1 - m) : ℚ)) =
    MvPowerSeries.coeff (twoColorBideg n k)
      (2 * twoColorEvenOddSeries * twoColorOddEvenSeries +
        2 * twoColorEvenEvenSeries * twoColorOddOddSeries) := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
    conv_twoColor_eq_parity_blocks (2 * n + 1) (2 * k + 1)]
  have hn : (2 * n + 1) % 2 = 1 := by omega
  have hk : (2 * k + 1) % 2 = 1 := by omega
  have hdn : (2 * n + 1) / 2 = n := by omega
  have hdk : (2 * k + 1) / 2 = k := by omega
  simp [hn, hk, hdn, hdk]

private lemma coeff_two_mul {σ : Type*} (g : MvPowerSeries σ ℚ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (2 * g) = 2 * MvPowerSeries.coeff e g := by
  rw [two_mul, map_add, two_mul]

/-- Coupled polynomial equation for `P_0(x, y)` (`\label{EQP0}` on `main.tex` lines 865–870). -/
theorem twoColorEvenEvenSeries_eq :
    twoColorEvenEvenSeries =
      MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddEvenSeries -
        MvPowerSeries.X 0 *
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0] *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0] +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorOddOddSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries +
        twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0] := by
  ext d
  rw [eq_twoColorBideg d]
  set n := d 0
  set k := d 1
  have hz := MvPowerSeries.HasSubst.X_zero (R := ℚ) (i := (0 : Fin 2))
  cases k with
  | zero =>
    have hmul :
        MvPowerSeries.coeff (twoColorBideg n 0)
            (MvPowerSeries.X 0 *
              twoColorEvenEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
              twoColorOddEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) =
          MvPowerSeries.coeff (twoColorBideg n 0)
            (MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries) := by
      have hsub :
          (MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries).subst
              ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
            MvPowerSeries.X 0 *
              twoColorEvenEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
              twoColorOddEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] := by
        simp [MvPowerSeries.subst_mul hz, MvPowerSeries.subst_X hz]
      rw [← hsub, coeff_subst_X0_zero]
      simp
    have hy_zero : ∀ g : MvPowerSeries (Fin 2) ℚ,
        MvPowerSeries.coeff (twoColorBideg n 0)
          (MvPowerSeries.X 0 * (MvPowerSeries.X 1 * g)) = 0 := by
      intro g
      rw [← mul_assoc, mul_comm (MvPowerSeries.X 0) (MvPowerSeries.X 1), mul_assoc,
        coeff_X1_mul_bideg]
      simp
    simp only [map_add, map_sub]
    rw [hmul, coeff_subst_X0_zero]
    simp only [mul_assoc, hy_zero, twoColorBideg_zero, twoColorBideg_one, ↓reduceIte]
    ring
  | succ k' =>
    cases n with
    | zero =>
      have hgt : 2 * 0 < 2 * (k' + 1) := by omega
      simp only [map_add, map_sub, mul_assoc, coeff_X0_mul_bideg, coeff_subst_X0_zero,
        twoColorBideg_zero, twoColorBideg_one, Nat.succ_ne_zero, ↓reduceIte,
        coeff_twoColorEvenEvenSeries, twoColorNonIsoCount_eq_zero_of_gt hgt, Nat.cast_zero]
      ring
    | succ n' =>
      have hrec := rat_twoColorNonIsoCount_even (n := n' + 1) (k := 2 * (k' + 1))
        (by omega) (by omega)
      have h1 := conv_odd_odd_eq_coeff n' k'
      have h2 := conv_odd_even_eq_coeff n' (k' + 1)
      rw [show 2 * (n' + 1) - 1 = 2 * n' + 1 by omega,
        show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega] at hrec
      simp only [show 2 * n' + 2 = 2 * (n' + 1) by omega,
        show 2 * k' + 2 = 2 * (k' + 1) by omega] at h1 h2
      rw [coeff_twoColorEvenEvenSeries, twoColorBideg_zero, twoColorBideg_one, hrec, h1, h2]
      have hsub0 : ∀ g : MvPowerSeries (Fin 2) ℚ,
          MvPowerSeries.coeff (twoColorBideg (n' + 1) (k' + 1))
            (g.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) = 0 := by
        intro g
        rw [coeff_subst_X0_zero]
        simp
      have hprod0 :
          MvPowerSeries.coeff (twoColorBideg (n' + 1) (k' + 1))
            (MvPowerSeries.X 0 *
              twoColorEvenEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
              twoColorOddEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) = 0 := by
        have hs :
            MvPowerSeries.X 0 *
                twoColorEvenEvenSeries.subst
                  ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
                twoColorOddEvenSeries.subst
                  ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
              (MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries).subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] := by
          simp [MvPowerSeries.subst_mul hz, MvPowerSeries.subst_X hz]
        rw [hs, hsub0]
      simp only [map_add, map_sub]
      rw [hprod0, hsub0]
      simp only [mul_assoc, coeff_two_mul, coeff_X0_mul_bideg, coeff_X1_mul_bideg,
        twoColorBideg_zero, twoColorBideg_one, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring

/-- Simplified polynomial equation for `P_0(x, y)` (`\label{EQP0B}` on `main.tex` lines
998–1003). -/
theorem twoColorEvenEvenSeries_eq_simplified :
    twoColorEvenEvenSeries =
      MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddEvenSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorOddOddSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries +
        1 := by
  linear_combination twoColorEvenEvenSeries_eq + twoColorEvenEvenSeries_subst_X0_zero_sub_mul_eq_one

/-- Coupled polynomial equation for `P_1(x, y)` (`\label{EQP1}` on `main.tex` lines 871–872 and
`\label{EQP1B}` on lines 1004–1006). -/
theorem twoColorEvenOddSeries_eq :
    twoColorEvenOddSeries =
      MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
        MvPowerSeries.X 0 * twoColorEvenOddSeries * twoColorOddEvenSeries +
        MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddOddSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries := by
  ext d
  rw [eq_twoColorBideg d]
  set n := d 0
  set k := d 1
  cases n with
  | zero =>
    simp [mul_assoc, coeff_X0_mul_bideg]
  | succ n' =>
    have hrec := rat_twoColorNonIsoCount_even (n := n' + 1) (k := 2 * k + 1)
      (by omega) (by omega)
    have h1 := conv_odd_even_eq_coeff n' k
    have h2 := conv_odd_odd_eq_coeff n' k
    rw [show 2 * (n' + 1) - 1 = 2 * n' + 1 by omega,
      show 2 * k + 1 - 1 = 2 * k by omega] at hrec
    simp only [show 2 * n' + 2 = 2 * (n' + 1) by omega] at h1 h2
    rw [coeff_twoColorEvenOddSeries, twoColorBideg_zero, twoColorBideg_one, hrec, h1, h2]
    simp only [map_add, mul_assoc, coeff_two_mul, coeff_X0_mul_bideg, coeff_X1_mul_bideg,
      twoColorBideg_zero, twoColorBideg_one, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Coupled polynomial equation for `Q(x, y)` (`\label{EQQ}` on `main.tex` lines 874–876). -/
theorem twoColorOddEvenSeries_eq :
    twoColorOddEvenSeries =
      MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddEvenSeries * twoColorOddOddSeries +
        twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0] +
        (1 / 2 : ℚ) •
          (twoColorNonIsoSeries - twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, 0] +
            twoColorEvenEvenSeries ^ 2 -
            (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 +
            MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
            MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
            MvPowerSeries.X 0 * (twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 +
            MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2) := by
  ext d
  rw [eq_twoColorBideg d]
  set n := d 0
  set k := d 1
  have hz := MvPowerSeries.HasSubst.X_zero (R := ℚ) (i := (0 : Fin 2))
  cases k with
  | zero =>
    have hy0 : ∀ g : MvPowerSeries (Fin 2) ℚ,
        MvPowerSeries.coeff (twoColorBideg n 0) (MvPowerSeries.X 1 * g) = 0 := by
      intro g
      rw [coeff_X1_mul_bideg]
      simp
    have hxy0 : ∀ g : MvPowerSeries (Fin 2) ℚ,
        MvPowerSeries.coeff (twoColorBideg n 0)
          (MvPowerSeries.X 0 * (MvPowerSeries.X 1 * g)) = 0 := by
      intro g
      rw [← mul_assoc, mul_comm (MvPowerSeries.X 0) (MvPowerSeries.X 1), mul_assoc, hy0]
    have hp0 :
        MvPowerSeries.coeff (twoColorBideg n 0)
            ((twoColorEvenEvenSeries.subst
              ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2) =
          MvPowerSeries.coeff (twoColorBideg n 0) (twoColorEvenEvenSeries ^ 2) := by
      rw [← MvPowerSeries.subst_pow hz, coeff_subst_X0_zero]
      simp
    have hq0 :
        MvPowerSeries.coeff (twoColorBideg n 0)
            (MvPowerSeries.X 0 *
              (twoColorOddEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2) =
          MvPowerSeries.coeff (twoColorBideg n 0)
            (MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2) := by
      have hs :
          MvPowerSeries.X 0 *
              (twoColorOddEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2 =
            (MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2).subst
              ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] := by
        simp [MvPowerSeries.subst_mul hz, MvPowerSeries.subst_pow hz, MvPowerSeries.subst_X hz]
      rw [hs, coeff_subst_X0_zero]
      simp
    simp only [map_add, map_sub, MvPowerSeries.coeff_smul, mul_assoc]
    rw [hy0, hxy0, hy0, hxy0, hp0, hq0, coeff_subst_X0_zero, coeff_subst_X0_zero]
    simp
  | succ k' =>
    have hrec := rat_twoColorNonIsoCount_odd_even n (k := k' + 1) (by omega)
    have h1 := conv_even_odd_eq_coeff n k'
    have h2 := conv_even_even_eq_coeff n (k' + 1)
    rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega] at hrec
    simp only [show 2 * k' + 2 = 2 * (k' + 1) by omega] at h1
    rw [coeff_twoColorOddEvenSeries, twoColorBideg_zero, twoColorBideg_one, hrec, h1, h2]
    have hsub0 : ∀ g : MvPowerSeries (Fin 2) ℚ,
        MvPowerSeries.coeff (twoColorBideg n (k' + 1))
          (g.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) = 0 := by
      intro g
      rw [coeff_subst_X0_zero]
      simp
    have hp0 :
        MvPowerSeries.coeff (twoColorBideg n (k' + 1))
          ((twoColorEvenEvenSeries.subst
            ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2) = 0 := by
      rw [← MvPowerSeries.subst_pow hz, hsub0]
    have hq0 :
        MvPowerSeries.coeff (twoColorBideg n (k' + 1))
          (MvPowerSeries.X 0 *
            (twoColorOddEvenSeries.subst
              ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2) = 0 := by
      have hs :
          MvPowerSeries.X 0 *
              (twoColorOddEvenSeries.subst
                ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) ^ 2 =
            (MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2).subst
              ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] := by
        simp [MvPowerSeries.subst_mul hz, MvPowerSeries.subst_pow hz, MvPowerSeries.subst_X hz]
      rw [hs, hsub0]
    simp only [map_add, map_sub, MvPowerSeries.coeff_smul]
    rw [hsub0, hsub0, hp0, hq0]
    have hmul_y1 :
        MvPowerSeries.coeff (twoColorBideg n (k' + 1))
            (MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries) =
          MvPowerSeries.coeff (twoColorBideg n k')
            (twoColorEvenEvenSeries * twoColorEvenOddSeries) := by
      rw [mul_assoc, coeff_X1_mul_bideg]
      simp
    have hmul_xy1 :
        MvPowerSeries.coeff (twoColorBideg n (k' + 1))
            (MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddEvenSeries *
              twoColorOddOddSeries) =
          MvPowerSeries.coeff (twoColorBideg n k')
            (MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries) := by
      rw [show MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddEvenSeries *
          twoColorOddOddSeries =
        MvPowerSeries.X 1 * (MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries)
          by ring,
        coeff_X1_mul_bideg]
      simp
    rw [hmul_y1, hmul_xy1, coeff_twoColorNonIsoSeries, twoColorBideg_zero, twoColorBideg_one]
    simp only [mul_assoc, coeff_two_mul]
    ring

/-- Coupled polynomial equation for `R(x, y)` (`\label{EQR}` on `main.tex` lines 878–879). -/
theorem twoColorOddOddSeries_eq :
    twoColorOddOddSeries =
      twoColorEvenEvenSeries * twoColorEvenOddSeries +
        MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries +
        (1 / 2 : ℚ) •
          (twoColorEvenEvenSeries ^ 2 +
            MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
            MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
            MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 +
            twoColorNonIsoSeries) := by
  ext d
  rw [eq_twoColorBideg d]
  set n := d 0
  set k := d 1
  rw [coeff_twoColorOddOddSeries, twoColorBideg_zero, twoColorBideg_one,
    rat_twoColorNonIsoCount_odd_odd, conv_even_even_eq_coeff, conv_even_odd_eq_coeff]
  simp only [map_add, MvPowerSeries.coeff_smul, coeff_twoColorNonIsoSeries, twoColorBideg_zero,
    twoColorBideg_one, mul_assoc, coeff_two_mul]
  ring

/-- Repaired form of the intermediate display on `main.tex` lines 857–859 (restoring `x` on
`2 x Q R`). -/
theorem twoColorOddOddSeries_sub_half_nonIso_eq :
    twoColorOddOddSeries - (1 / 2 : ℚ) • twoColorNonIsoSeries =
      (1 / 2 : ℚ) •
        (twoColorEvenEvenSeries ^ 2 +
          2 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
          MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
          MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 +
          2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries) := by
  refine eq_of_two_mul_eq ?_
  rw [mul_sub, two_mul_smul_half, two_mul_smul_half]
  conv_lhs =>
    lhs; rhs
    rw [twoColorOddOddSeries_eq]
  simp only [mul_add, two_mul_smul_half]
  ring

/-- Refutation of the literal unnumbered display on `main.tex` lines 857–859 (which omits `X 0` on
`2 Q R` and fails at the constant coefficient: `1/2 ≠ 3/2`). -/
theorem twoColorOddOddSeries_not_literal_unnumbered_display :
    twoColorOddOddSeries - (1 / 2 : ℚ) • twoColorNonIsoSeries ≠
      (1 / 2 : ℚ) •
        (twoColorEvenEvenSeries ^ 2 +
          2 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
          MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
          MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 +
          2 * twoColorOddEvenSeries * twoColorOddOddSeries) := by
  intro h
  have hc := congrArg MvPowerSeries.constantCoeff h
  simp only [map_sub, map_add, map_mul, map_pow, MvPowerSeries.constantCoeff_smul, smul_eq_mul,
    constantCoeff_twoColorOddOddSeries, constantCoeff_twoColorNonIsoSeries,
    constantCoeff_twoColorEvenEvenSeries, constantCoeff_twoColorEvenOddSeries,
    constantCoeff_twoColorOddEvenSeries, MvPowerSeries.constantCoeff_X, map_ofNat] at hc
  norm_num at hc

end CoupledEquations

end Papers.arxiv_2503_02663
