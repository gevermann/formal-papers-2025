module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski,
   "Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of
   univalent functions", arXiv:2512.21007 (v1), https://arxiv.org/abs/2512.21007v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21007.Defs

import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Prokhorov–Szynal Lemma and Cayley–Schwarz Subclass Parameterizations

This module formalizes the Prokhorov–Szynal (1981) Schwarz-function coefficient functional bound on
$D_4 \cup D_6 \cup D_7$ and the Cayley–Schwarz parameterizations and Taylor / inverse-Taylor
coefficient identities for $\mathcal{R}$ (`Complex.IsNoshiroWarschawski`), $\mathcal{S}^\star$
(`Complex.IsStarlikeUnivalent`), and $\mathcal{C}$ (`Complex.IsConvexAnalytic`) under standard Lean
axioms for Milutin Obradović and Nikola Tuneski, *"Toeplitz and symmetric Toeplitz
determinants for inverse functions of certain classes of univalent functions"*
(`arXiv:2512.21007v1`, Section 1 and Section 3).

## Main declarations

* `Papers.arxiv_2512_21007.prokhorovRegionD4`, `Papers.arxiv_2512_21007.prokhorovRegionD6`,
  `Papers.arxiv_2512_21007.prokhorovRegionD7`,
  `Papers.arxiv_2512_21007.norm_taylorCoeffZero_two_le_of_isSchwarzMap`,
  `Papers.arxiv_2512_21007.norm_prokhorovSzynal_le`,
  `Papers.arxiv_2512_21007.lemma1_prokhorov_szynal`: Prokhorov–Szynal (1981) Schwarz-function
  coefficient bounds on $D_4 \cup D_6 \cup D_7$ over `Complex.IsSchwarzMap` and
  `Complex.taylorCoeffZero`.
* `Papers.arxiv_2512_21007.exists_isSchwarzMap_of_isNoshiroWarschawski`,
  `Papers.arxiv_2512_21007.exists_isSchwarzMap_of_isStarlikeUnivalent`,
  `Papers.arxiv_2512_21007.exists_isSchwarzMap_of_isConvexAnalytic`: Cayley–Schwarz
  representations for $\mathcal{R}$, $\mathcal{S}^\star$, and $\mathcal{C}$.
* `Papers.arxiv_2512_21007.taylorCoeffZero_of_isNoshiroWarschawski_schwarz`,
  `Papers.arxiv_2512_21007.taylorCoeffZero_of_isStarlikeUnivalent_schwarz`,
  `Papers.arxiv_2512_21007.taylorCoeffZero_of_isConvexAnalytic_schwarz`: Taylor and inverse-Taylor
  coefficient formulas in terms of $c_1, c_2, c_3$ for `Complex.taylorCoeffZero` and
  `Function.invFunOn f (Metric.ball 0 1)`.
* `Papers.arxiv_2512_21007.exists_starlike_eq12_counterexample`: explicit starlike counterexample
  to the printed $-10 / 3$ middle coefficient in `\label{eq-12}`.

## Source correspondence

In `MONT-2025-6-v1.tex`:

* `\label{eq-7}` and `\label{lem-1}` (Section 1, lines 298–315): `Complex.IsSchwarzMap`,
  `prokhorovRegionD4`, `prokhorovRegionD4_def`, `prokhorovRegionD4_iff`, `prokhorovRegionD6`,
  `prokhorovRegionD6_def`, `prokhorovRegionD6_iff`, `prokhorovRegionD7`, `prokhorovRegionD7_def`,
  `prokhorovRegionD7_iff`, `norm_taylorCoeffZero_two_le_of_isSchwarzMap`,
  `norm_prokhorovSzynal_le`, `lemma1_prokhorov_szynal`.
* `\label{eq-8}`, `\label{eq-15}`
  (Section 3, lines 474–492, 550–570, 623–644):
  `exists_isSchwarzMap_of_isNoshiroWarschawski`,
  `taylorCoeffZero_of_isNoshiroWarschawski_schwarz`,
  `exists_isSchwarzMap_of_isStarlikeUnivalent`,
  `taylorCoeffZero_of_isStarlikeUnivalent_schwarz`,
  `exists_isSchwarzMap_of_isConvexAnalytic`,
  `taylorCoeffZero_of_isConvexAnalytic_schwarz`.

## Formalization Notes

In `MONT-2025-6-v1.tex` (`arXiv:2512.21007v1`), equation
`\label{eq-12}` (line 568) prints the middle coefficient inside the parentheses of $A_4$ as
$-\frac{10}{3} c_1 c_2$ rather than $-10 c_1 c_2$ (compare `\label{eq-6}` and `\label{eq-11}`).
Theorem `taylorCoeffZero_of_isStarlikeUnivalent_schwarz` proves the exact algebraic identity
`-10 * c₁ * c₂`, and `exists_starlike_eq12_counterexample` exhibits `f(z) = z / (1 - z / 2)` as an
explicit starlike counterexample to the printed `-10 / 3` formula.
-/

public section

open Complex Filter Function Metric PaperLib Set
open scoped Topology

namespace Papers.arxiv_2512_21007

/-! ### Private origin Taylor-coefficient calculus helpers -/

private lemma taylorCoeffZero_congr_nhds {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (n : ℕ) :
    Complex.taylorCoeffZero f n = Complex.taylorCoeffZero g n := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_mul_eq_sum {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ g z * h z) n =
      ∑ i ∈ Finset.range (n + 1),
        Complex.taylorCoeffZero g i * Complex.taylorCoeffZero h (n - i) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_cd : ContDiffAt ℂ n g 0 :=
    ((hg.analyticOnNhd isOpen_ball 0 h0).contDiffAt).of_le le_top
  have hh_cd : ContDiffAt ℂ n h 0 :=
    ((hh.analyticOnNhd isOpen_ball 0 h0).contDiffAt).of_le le_top
  rw [Complex.taylorCoeffZero_def, iteratedDeriv_fun_mul hg_cd hh_cd, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i * i.factorial * (n - i).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfac2 : ((n - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
  field_simp [hfac, hfac1, hfac2]
  linear_combination iteratedDeriv i g 0 * iteratedDeriv (n - i) h 0 * hchoose

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (deriv f) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 1) := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  push_cast
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

private lemma taylorCoeffZero_id_mul {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (n : ℕ) : Complex.taylorCoeffZero (fun z : ℂ ↦ z * g z) (n + 1) =
      Complex.taylorCoeffZero g n := by
  have hg_cd : ContDiffAt ℂ (1 + n) g 0 :=
    ((hg.analyticOnNhd isOpen_ball 0 (mem_ball_self one_pos)).contDiffAt).of_le le_top
  have h := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 n (a := (0 : ℂ)) hg_cd
  simp only [sub_zero, pow_one, smul_eq_mul, Nat.add_comm 1 n] at h
  simpa only [Complex.taylorCoeffZero_def, div_eq_inv_mul] using h

private lemma taylorCoeffZero_fun_neg (ω : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ -ω z) n = -Complex.taylorCoeffZero ω n := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_fun_neg, neg_div]

private lemma taylorCoeffZero_const_sub_of_pos (c : ℂ) (f : ℂ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    Complex.taylorCoeffZero (fun z ↦ c - f z) k = -Complex.taylorCoeffZero f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hdrv : deriv (fun z ↦ c - f z) = fun z ↦ -deriv f z := funext fun z ↦ deriv_const_sub c
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
    iteratedDeriv_succ', hdrv, iteratedDeriv_fun_neg, neg_div]

private lemma taylorCoeffZero_const_add_of_pos (c : ℂ) (f : ℂ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    Complex.taylorCoeffZero (fun z ↦ c + f z) k = Complex.taylorCoeffZero f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hdrv : deriv (fun z ↦ c + f z) = deriv f := funext fun z ↦ deriv_const_add c
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
    iteratedDeriv_succ', hdrv]

/-! ### Prokhorov–Szynal (1981) Schwarz-function coefficient bounds on $D_4 \cup D_6 \cup D_7$ -/

/-- Prokhorov–Szynal parameter region $D_4 = \{(\mu, \nu) : |\mu| \ge \tfrac{1}{2},\;
\nu \le -\tfrac{2}{3}(|\mu| + 1)\}$. -/
def prokhorovRegionD4 (μ ν : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ |μ| ∧ ν ≤ -(2 / 3 : ℝ) * (|μ| + 1)

/-- Definitional formula for `prokhorovRegionD4`. -/
theorem prokhorovRegionD4_def {μ ν : ℝ} :
    prokhorovRegionD4 μ ν ↔ (1 / 2 : ℝ) ≤ |μ| ∧ ν ≤ -(2 / 3 : ℝ) * (|μ| + 1) := Iff.rfl

/-- Definitional characterization of `prokhorovRegionD4`. -/
@[simp, grind =] theorem prokhorovRegionD4_iff {μ ν : ℝ} :
    prokhorovRegionD4 μ ν ↔ (1 / 2 : ℝ) ≤ |μ| ∧ ν ≤ -(2 / 3 : ℝ) * (|μ| + 1) := Iff.rfl

/-- Prokhorov–Szynal parameter region $D_6 = \{(\mu, \nu) : |\mu| \ge 4,\;
\nu \ge \tfrac{2}{3}(|\mu| - 1)\}$. -/
def prokhorovRegionD6 (μ ν : ℝ) : Prop :=
  (4 : ℝ) ≤ |μ| ∧ (2 / 3 : ℝ) * (|μ| - 1) ≤ ν

/-- Definitional formula for `prokhorovRegionD6`. -/
theorem prokhorovRegionD6_def {μ ν : ℝ} :
    prokhorovRegionD6 μ ν ↔ (4 : ℝ) ≤ |μ| ∧ (2 / 3 : ℝ) * (|μ| - 1) ≤ ν := Iff.rfl

/-- Definitional characterization of `prokhorovRegionD6`. -/
@[simp, grind =] theorem prokhorovRegionD6_iff {μ ν : ℝ} :
    prokhorovRegionD6 μ ν ↔ (4 : ℝ) ≤ |μ| ∧ (2 / 3 : ℝ) * (|μ| - 1) ≤ ν := Iff.rfl

/-- Prokhorov–Szynal parameter region $D_7 = \{(\mu, \nu) : 2 \le |\mu| \le 4,\;
\nu \ge \tfrac{1}{12}(\mu^2 + 8)\}$. -/
def prokhorovRegionD7 (μ ν : ℝ) : Prop :=
  (2 : ℝ) ≤ |μ| ∧ |μ| ≤ 4 ∧ (μ ^ 2 + 8) / 12 ≤ ν

/-- Definitional formula for `prokhorovRegionD7`. -/
theorem prokhorovRegionD7_def {μ ν : ℝ} :
    prokhorovRegionD7 μ ν ↔ (2 : ℝ) ≤ |μ| ∧ |μ| ≤ 4 ∧ (μ ^ 2 + 8) / 12 ≤ ν := Iff.rfl

/-- Definitional characterization of `prokhorovRegionD7`. -/
@[simp, grind =] theorem prokhorovRegionD7_iff {μ ν : ℝ} :
    prokhorovRegionD7 μ ν ↔ (2 : ℝ) ≤ |μ| ∧ |μ| ≤ 4 ∧ (μ ^ 2 + 8) / 12 ≤ ν := Iff.rfl

/-- Second-coefficient bound $|c_2| \le 1 - |c_1|^2$ for $\omega \in \Omega$ expressed via
`Complex.taylorCoeffZero`. -/
theorem norm_taylorCoeffZero_two_le_of_isSchwarzMap {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    ‖Complex.taylorCoeffZero ω 2‖ ≤ 1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 := by
  rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_one]
  exact hω.norm_coeff_two_le

private lemma prokhorovSzynal_norm_neg {ω : ℂ → ℂ} (μ ν : ℝ) :
    ‖Complex.taylorCoeffZero (fun z ↦ -ω z) 3 +
        ((-μ : ℝ) : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
          Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
        (ν : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3‖ =
      ‖Complex.taylorCoeffZero ω 3 +
        (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ := by
  have heq :
      Complex.taylorCoeffZero (fun z ↦ -ω z) 3 +
          ((-μ : ℝ) : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
            Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
          (ν : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3 =
        -(Complex.taylorCoeffZero ω 3 +
          (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3) := by
    simp only [taylorCoeffZero_fun_neg]
    push_cast
    ring
  rw [heq, norm_neg]

private lemma norm_prokhorovSzynal_D7 {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {μ ν : ℝ}
    (hD7 : prokhorovRegionD7 μ ν) :
    ‖Complex.taylorCoeffZero ω 3 +
        (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ |ν| := by
  obtain ⟨hμ_ge, hμ_le, hν⟩ := prokhorovRegionD7_iff.mp hD7
  have hν_nn : 0 ≤ ν := le_trans (by positivity) hν
  rw [abs_of_nonneg hν_nn, Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_one,
    Complex.taylorCoeffZero_two]
  exact hω.norm_prokhorovSzynal_le hμ_ge hμ_le hν

private lemma norm_c1_c2_add_two_thirds_c1_cubed_le {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    ‖Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (2 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ 2 / 3 := by
  set r : ℝ := ‖Complex.taylorCoeffZero ω 1‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 : ‖Complex.taylorCoeffZero ω 2‖ ≤ 1 - r ^ 2 :=
    norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  calc
    ‖Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (2 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖
      ≤ ‖Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2‖ +
          ‖(2 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ := norm_add_le _ _
    _ = r * ‖Complex.taylorCoeffZero ω 2‖ + (2 / 3 : ℝ) * r ^ 3 := by
        rw [norm_mul, norm_mul, norm_pow, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    _ ≤ r * (1 - r ^ 2) + (2 / 3 : ℝ) * r ^ 3 := by gcongr
    _ ≤ 2 / 3 := by
        have hsq : 0 ≤ (r - 1) ^ 2 * (r + 2) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith

private lemma norm_prokhorovSzynal_D6 {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {μ ν : ℝ}
    (hD6 : prokhorovRegionD6 μ ν) :
    ‖Complex.taylorCoeffZero ω 3 +
        (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ |ν| := by
  rcases lt_or_ge μ 0 with hμ_neg | hμ_nn
  · rw [← prokhorovSzynal_norm_neg μ ν]
    obtain ⟨hD6_1, hD6_2⟩ := prokhorovRegionD6_iff.mp hD6
    rw [abs_of_neg hμ_neg] at hD6_1 hD6_2
    have ha4 : 4 ≤ -μ := hD6_1
    have hν_ge : (2 / 3 : ℝ) * (-μ - 1) ≤ ν := hD6_2
    have hν0_nn : 0 ≤ ν := by linarith
    set ν₀ : ℝ := (2 / 3 : ℝ) * (-μ - 1)
    have hc1_pow : ‖Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hω.neg.norm_taylorCoeffZero_le_one 1)
    have h42 := norm_prokhorovSzynal_D7 hω.neg (μ := 4) (ν := 2)
      (by norm_num [prokhorovRegionD7_iff])
    rw [abs_of_nonneg (by norm_num)] at h42
    have haux := norm_c1_c2_add_two_thirds_c1_cubed_le hω.neg
    have hsplit :
        Complex.taylorCoeffZero (fun z ↦ -ω z) 3 +
            ((-μ : ℝ) : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
              Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
            (ν : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3 =
          (Complex.taylorCoeffZero (fun z ↦ -ω z) 3 +
            (4 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
              Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
            (2 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3) +
          ((-μ - 4 : ℝ) : ℂ) *
            (Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
              Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
              (2 / 3 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3) +
          ((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3 := by
      dsimp [ν₀]; push_cast; ring
    rw [abs_of_nonneg hν0_nn, hsplit]
    have hterm1 : ‖Complex.taylorCoeffZero (fun z ↦ -ω z) 3 +
        (4 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
          Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
        (2 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3‖ ≤ 2 := by simpa using h42
    have hterm2 : ‖((-μ - 4 : ℝ) : ℂ) *
        (Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
          Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
          (2 / 3 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3)‖ ≤
        (-μ - 4) * (2 / 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left haux (by linarith)
    have hterm3 : ‖((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3‖ ≤
        (ν - ν₀) * 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hc1_pow (by linarith)
    calc
      ‖_‖ ≤ ‖(Complex.taylorCoeffZero (fun z ↦ -ω z) 3 +
              (4 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
                Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
              (2 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3) +
            ((-μ - 4 : ℝ) : ℂ) *
              (Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
                Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
                (2 / 3 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3)‖ +
          ‖((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3‖ := norm_add_le _ _
      _ ≤ (‖Complex.taylorCoeffZero (fun z ↦ -ω z) 3 +
              (4 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
                Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
              (2 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3‖ +
            ‖((-μ - 4 : ℝ) : ℂ) *
              (Complex.taylorCoeffZero (fun z ↦ -ω z) 1 *
                Complex.taylorCoeffZero (fun z ↦ -ω z) 2 +
                (2 / 3 : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3)‖) +
          ‖((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero (fun z ↦ -ω z) 1 ^ 3‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (2 + (-μ - 4) * (2 / 3)) + (ν - ν₀) * 1 := by linarith [hterm1, hterm2, hterm3]
      _ = ν := by dsimp [ν₀]; ring
  · obtain ⟨hD6_1, hD6_2⟩ := prokhorovRegionD6_iff.mp hD6
    have ha4 : 4 ≤ μ := by rwa [abs_of_nonneg hμ_nn] at hD6_1
    have hν_ge : (2 / 3 : ℝ) * (μ - 1) ≤ ν := by rwa [abs_of_nonneg hμ_nn] at hD6_2
    have hν_nn : 0 ≤ ν := by linarith
    set ν₀ : ℝ := (2 / 3 : ℝ) * (μ - 1)
    have hc1_pow : ‖Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hω.norm_taylorCoeffZero_le_one 1)
    have h42 := norm_prokhorovSzynal_D7 hω (μ := 4) (ν := 2) (by norm_num [prokhorovRegionD7_iff])
    rw [abs_of_nonneg (by norm_num)] at h42
    have haux := norm_c1_c2_add_two_thirds_c1_cubed_le hω
    have hsplit :
        Complex.taylorCoeffZero ω 3 +
            (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
            (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 =
          (Complex.taylorCoeffZero ω 3 +
            (4 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
            (2 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3) +
          ((μ - 4 : ℝ) : ℂ) *
            (Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
              (2 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3) +
          ((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
      dsimp [ν₀]; push_cast; ring
    rw [abs_of_nonneg hν_nn, hsplit]
    have hterm1 : ‖Complex.taylorCoeffZero ω 3 +
        (4 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (2 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ 2 := by simpa using h42
    have hterm2 : ‖((μ - 4 : ℝ) : ℂ) *
        (Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          (2 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3)‖ ≤ (μ - 4) * (2 / 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left haux (by linarith)
    have hterm3 : ‖((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ (ν - ν₀) * 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hc1_pow (by linarith)
    calc
      ‖_‖ ≤ ‖(Complex.taylorCoeffZero ω 3 +
              (4 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
              (2 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3) +
            ((μ - 4 : ℝ) : ℂ) *
              (Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
                (2 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3)‖ +
          ‖((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ := norm_add_le _ _
      _ ≤ (‖Complex.taylorCoeffZero ω 3 +
              (4 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
              (2 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ +
            ‖((μ - 4 : ℝ) : ℂ) *
              (Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
                (2 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3)‖) +
          ‖((ν - ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (2 + (μ - 4) * (2 / 3)) + (ν - ν₀) * 1 := by linarith [hterm1, hterm2, hterm3]
      _ = ν := by dsimp [ν₀]; ring

private lemma prokhorovSzynal_D4_real_bound {r R a : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (ha : 1 / 2 ≤ a) :
    (1 - r ^ 2) * (1 - R ^ 2) +
        r * ((1 - r ^ 2) * (a * R + R ^ 2) + (2 / 3 : ℝ) * (a + 1) * r ^ 2) ≤
      (2 / 3 : ℝ) * (a + 1) := by
  set ν₀ : ℝ := (2 / 3 : ℝ) * (a + 1)
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have ha_coeff : 0 ≤ (2 / 3 : ℝ) * (1 + r + r ^ 2) - r * (1 + r) * R := by
    have hmul : r * (1 + r) * R ≤ r * (1 + r) * 1 :=
      mul_le_mul_of_nonneg_left hR1 (mul_nonneg hr0 (by linarith))
    have hid : (2 / 3 : ℝ) * (1 + r + r ^ 2) - r * (1 + r) * 1 = (1 - r) * (2 + r) / 3 := by ring
    nlinarith only [hmul, hid, h1r, hr0]
  have hq : 0 ≤ 4 * (1 - r ^ 2) * R ^ 2 - 2 * r * (1 + r) * R + 4 * r ^ 2 := by
    rcases le_or_gt r (4 / 5) with hr_le | hr_gt
    · have h1r2 : 0 < 1 - r ^ 2 := by nlinarith only [hr0, hr_le]
      have h15 : 0 ≤ 15 - 17 * r := by linarith only [hr_le]
      have hsos : 4 * (1 - r ^ 2) * (4 * (1 - r ^ 2) * R ^ 2 - 2 * r * (1 + r) * R + 4 * r ^ 2) =
          (4 * (1 - r ^ 2) * R - r * (1 + r)) ^ 2 + r ^ 2 * (1 + r) * (15 - 17 * r) := by ring
      have hpos : 0 ≤ (4 * (1 - r ^ 2) * R - r * (1 + r)) ^ 2 +
          r ^ 2 * (1 + r) * (15 - 17 * r) := by positivity
      exact nonneg_of_mul_nonneg_right (hsos ▸ hpos) (by linarith only [h1r2])
    · have h1R : 0 ≤ 1 - R := sub_nonneg.mpr hR1
      have hsub : 4 * (1 - r ^ 2) * (1 + R) ≤ 2 * r * (1 + r) := by
        have h1 : 4 * (1 - r) * (1 + R) ≤ 2 * r := by nlinarith only [hr_gt, hr1, hR0, hR1]
        have h2 : (1 + r) * (4 * (1 - r) * (1 + R)) ≤ (1 + r) * (2 * r) :=
          mul_le_mul_of_nonneg_left h1 (by linarith only [hr0])
        linarith only [h2]
      have hid : 4 * (1 - r ^ 2) * R ^ 2 - 2 * r * (1 + r) * R + 4 * r ^ 2 =
          2 * (1 - r) * (2 + r) +
            (1 - R) * (2 * r * (1 + r) - 4 * (1 - r ^ 2) * (1 + R)) := by ring
      rw [hid]
      nlinarith only [h1r, hr0, h1R, hsub]
  have hmain_id : ν₀ - ((1 - r ^ 2) * (1 - R ^ 2) +
        r * ((1 - r ^ 2) * (a * R + R ^ 2) + ν₀ * r ^ 2)) =
      (1 - r) * ((a - 1 / 2) * ((2 / 3 : ℝ) * (1 + r + r ^ 2) - r * (1 + r) * R) +
        (4 * (1 - r ^ 2) * R ^ 2 - 2 * r * (1 + r) * R + 4 * r ^ 2) / 4) := by
    dsimp [ν₀]; ring
  have hdiff_nn : 0 ≤ ν₀ - ((1 - r ^ 2) * (1 - R ^ 2) +
      r * ((1 - r ^ 2) * (a * R + R ^ 2) + ν₀ * r ^ 2)) := by
    rw [hmain_id]
    exact mul_nonneg h1r (add_nonneg (mul_nonneg (by linarith) ha_coeff) (by linarith))
  change _ ≤ ν₀
  linarith only [hdiff_nn]

private lemma norm_prokhorovSzynal_D4_threshold_nonneg {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    {a : ℝ} (ha : 1 / 2 ≤ a) :
    ‖Complex.taylorCoeffZero ω 3 +
        (a : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
        (((2 / 3 : ℝ) * (a + 1) : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤
      (2 / 3 : ℝ) * (a + 1) := by
  set ν₀ : ℝ := (2 / 3 : ℝ) * (a + 1)
  have hν₀_nn : 0 ≤ ν₀ := by dsimp [ν₀]; linarith
  have hc1_le : ‖Complex.taylorCoeffZero ω 1‖ ≤ 1 := hω.norm_taylorCoeffZero_le_one 1
  rcases hc1_le.eq_or_lt with h1 | hlt
  · have hc2 : Complex.taylorCoeffZero ω 2 = 0 := by
      have h2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
      rw [h1, one_pow, sub_self] at h2
      exact norm_le_zero_iff.mp h2
    have hc3 : Complex.taylorCoeffZero ω 3 = 0 := by
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
      have hismax : IsMaxOn (norm ∘ dslope ω 0) (Metric.ball 0 1) 0 := fun z hz ↦ by
        change ‖dslope ω 0 z‖ ≤ ‖dslope ω 0 0‖
        rw [dslope_same, ← Complex.taylorCoeffZero_one, h1]
        exact hω.norm_dslope_le_one hz
      have hconst := Complex.eq_const_of_exists_max hψ_diff h0 hismax
      have hev : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv ω 0 * z := by
        filter_upwards [isOpen_ball.mem_nhds h0] with z hz
        have h := sub_smul_dslope ω 0 z
        rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
        rw [← h, hconst hz, Function.const_apply, dslope_same, mul_comm]
      rw [Complex.taylorCoeffZero_three, hev.iteratedDeriv_eq 3, iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_id_zero]
      simp
    rw [hc2, hc3]
    simp only [mul_zero, add_zero, zero_sub, norm_neg, norm_mul, norm_pow, h1, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hν₀_nn, le_refl]
  · set c₁ : ℂ := Complex.taylorCoeffZero ω 1
    set r : ℝ := ‖c₁‖
    have hr0 : 0 ≤ r := norm_nonneg c₁
    let α : ℂ := if c₁ = 0 then 1 else (r : ℂ) / c₁
    have hα_norm : ‖α‖ = 1 := by
      by_cases hc0 : c₁ = 0
      · simp [α, hc0]
      · simp only [α, hc0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact div_self (norm_ne_zero_iff.mpr hc0)
    have hα_mul : α * c₁ = (r : ℂ) := by
      by_cases hc0 : c₁ = 0
      · simp [α, hc0, r]
      · simp [α, hc0, div_mul_cancel₀ _ hc0]
    let ω₁ : ℂ → ℂ := fun z ↦ ω (α * z)
    have hω₁ : Complex.IsSchwarzMap ω₁ := hω.comp_mul hα_norm.le
    have hrew :
        iteratedDeriv 3 ω₁ 0 / 6 + (a : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) -
          (ν₀ : ℂ) * deriv ω₁ 0 ^ 3 =
        α ^ 3 * (Complex.taylorCoeffZero ω 3 +
          (a : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
          (ν₀ : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3) := by
      rw [hω.deriv_comp_mul_zero α, hω.iteratedDeriv_two_comp_mul_zero_div_two α,
        hω.iteratedDeriv_three_comp_mul_zero_div_six α, Complex.taylorCoeffZero_one,
        Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_three]
      ring
    have hnorm_eq :
        ‖iteratedDeriv 3 ω₁ 0 / 6 + (a : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) -
          (ν₀ : ℂ) * deriv ω₁ 0 ^ 3‖ =
        ‖Complex.taylorCoeffZero ω 3 +
          (a : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
          (ν₀ : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ := by
      rw [hrew, norm_mul, norm_pow, hα_norm, one_pow, one_mul]
    rw [← hnorm_eq]
    have hω₁_d : deriv ω₁ 0 = (r : ℂ) := by
      rw [hω.deriv_comp_mul_zero α, ← Complex.taylorCoeffZero_one]
      exact hα_mul
    have hω₁_lt : ‖deriv ω₁ 0‖ < 1 := by
      rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hlt
    obtain ⟨g, _, hd₁_le, hd₂_le, h2_rep, h3_rep⟩ := hω₁.exists_schur_coeff_two_three_repr hω₁_lt
    set d₁ : ℂ := deriv g 0
    set d₂ : ℂ := iteratedDeriv 2 g 0 / 2
    rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0] at h2_rep h3_rep
    simp only [Complex.conj_ofReal, Complex.ofReal_pow] at h2_rep h3_rep
    let Z : ℂ := (1 - (r : ℂ) ^ 2) * ((a : ℂ) * d₁ - d₁ ^ 2) - (ν₀ : ℂ) * (r : ℂ) ^ 2
    have hsplit :
        iteratedDeriv 3 ω₁ 0 / 6 + (a : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) -
          (ν₀ : ℂ) * deriv ω₁ 0 ^ 3 = (1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z := by
      rw [hω₁_d, h2_rep, h3_rep]
      dsimp only [Z]
      ring
    have h1r_nn : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr0, hlt]
    have ha_nn : 0 ≤ a := by linarith
    have hZ_le : ‖Z‖ ≤ (1 - r ^ 2) * (a * ‖d₁‖ + ‖d₁‖ ^ 2) + ν₀ * r ^ 2 := by
      calc
        ‖(1 - (r : ℂ) ^ 2) * ((a : ℂ) * d₁ - d₁ ^ 2) - (ν₀ : ℂ) * (r : ℂ) ^ 2‖
          ≤ ‖(1 - (r : ℂ) ^ 2) * ((a : ℂ) * d₁ - d₁ ^ 2)‖ + ‖(ν₀ : ℂ) * (r : ℂ) ^ 2‖ :=
            norm_sub_le _ _
        _ ≤ (1 - r ^ 2) * (‖(a : ℂ) * d₁‖ + ‖d₁ ^ 2‖) + ν₀ * r ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow,
              show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg h1r_nn,
              Complex.norm_real, Real.norm_of_nonneg hν₀_nn,
              Complex.norm_real, Real.norm_of_nonneg hr0]
            gcongr; exact norm_sub_le _ _
        _ = (1 - r ^ 2) * (a * ‖d₁‖ + ‖d₁‖ ^ 2) + ν₀ * r ^ 2 := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha_nn]
    rw [hsplit]
    calc
      ‖(1 - (r : ℂ) ^ 2) * d₂ + (r : ℂ) * Z‖
        ≤ ‖(1 - (r : ℂ) ^ 2) * d₂‖ + ‖(r : ℂ) * Z‖ := norm_add_le _ _
      _ = (1 - r ^ 2) * ‖d₂‖ + r * ‖Z‖ := by
          rw [norm_mul, norm_mul,
            show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg h1r_nn,
            Complex.norm_real, Real.norm_of_nonneg hr0]
      _ ≤ (1 - r ^ 2) * (1 - ‖d₁‖ ^ 2) +
            r * ((1 - r ^ 2) * (a * ‖d₁‖ + ‖d₁‖ ^ 2) + ν₀ * r ^ 2) := by gcongr
      _ ≤ ν₀ := prokhorovSzynal_D4_real_bound hr0 hlt.le (norm_nonneg d₁) hd₁_le ha

private lemma norm_prokhorovSzynal_D4 {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {μ ν : ℝ}
    (hD4 : prokhorovRegionD4 μ ν) :
    ‖Complex.taylorCoeffZero ω 3 +
        (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ |ν| := by
  obtain ⟨hμ_ge, hν_le⟩ := prokhorovRegionD4_iff.mp hD4
  set ν₀ : ℝ := (2 / 3 : ℝ) * (|μ| + 1)
  have hν_neg : ν ≤ -ν₀ := by dsimp [ν₀]; linarith only [hν_le]
  have hν_lt0 : ν ≤ 0 := by dsimp [ν₀] at hν_neg; linarith [abs_nonneg μ]
  have hthresh : ‖Complex.taylorCoeffZero ω 3 +
      (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
      (ν₀ : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ ν₀ := by
    rcases le_or_gt 0 μ with hμ | hμ
    · have ha : 1 / 2 ≤ μ := by rwa [abs_of_nonneg hμ] at hμ_ge
      have hν0_eq : ν₀ = (2 / 3 : ℝ) * (μ + 1) := by dsimp [ν₀]; rw [abs_of_nonneg hμ]
      rw [hν0_eq]
      exact norm_prokhorovSzynal_D4_threshold_nonneg hω ha
    · have hrew : Complex.taylorCoeffZero ω 3 +
          (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
          (ν₀ : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 =
          Complex.taylorCoeffZero ω 3 +
          (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          ((-ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by push_cast; ring
      rw [hrew, ← prokhorovSzynal_norm_neg μ (-ν₀)]
      have ha : 1 / 2 ≤ -μ := by rwa [abs_of_neg hμ] at hμ_ge
      have hν0_eq : ν₀ = (2 / 3 : ℝ) * (-μ + 1) := by dsimp [ν₀]; rw [abs_of_neg hμ]
      have h0 := norm_prokhorovSzynal_D4_threshold_nonneg hω.neg ha
      rw [← hν0_eq] at h0
      simpa only [sub_eq_add_neg, Complex.ofReal_neg, neg_mul] using h0
  have hc1_pow : ‖Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hω.norm_taylorCoeffZero_le_one 1)
  have hdecomp : Complex.taylorCoeffZero ω 3 +
        (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 =
      (Complex.taylorCoeffZero ω 3 +
        (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
        (ν₀ : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3) +
      ((ν + ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
    push_cast; ring
  rw [abs_of_nonpos hν_lt0, hdecomp]
  have hadd_le : ‖((ν + ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ (-ν - ν₀) * 1 := by
    have hnonpos : ν + ν₀ ≤ 0 := by linarith only [hν_neg]
    have hnn : 0 ≤ -(ν + ν₀) := by linarith only [hν_neg]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos hnonpos]
    have hmul := mul_le_mul_of_nonneg_left hc1_pow hnn
    linarith only [hmul]
  calc
    ‖_‖ ≤ ‖Complex.taylorCoeffZero ω 3 +
            (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
            (ν₀ : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ +
          ‖((ν + ν₀ : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ := norm_add_le _ _
    _ ≤ ν₀ + (-ν - ν₀) * 1 := add_le_add hthresh hadd_le
    _ = -ν := by ring

/-- **Prokhorov–Szynal cubic coefficient inequality:** for $\omega \in \Omega$ and
$(\mu, \nu) \in D_4 \cup D_6 \cup D_7$, $|c_3 + \mu c_1 c_2 + \nu c_1^3| \le |\nu|$. -/
theorem norm_prokhorovSzynal_le {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) {μ ν : ℝ}
    (hreg : prokhorovRegionD4 μ ν ∨ prokhorovRegionD6 μ ν ∨ prokhorovRegionD7 μ ν) :
    ‖Complex.taylorCoeffZero ω 3 +
        (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ |ν| := by
  rcases hreg with h4 | h6 | h7
  · exact norm_prokhorovSzynal_D4 hω h4
  · exact norm_prokhorovSzynal_D6 hω h6
  · exact norm_prokhorovSzynal_D7 hω h7

/-- **Prokhorov–Szynal (1981) Schwarz-class coefficient bounds:** combines $|c_1| \le 1$,
$|c_2| \le 1 - |c_1|^2$, and the cubic estimate $|c_3 + \mu c_1 c_2 + \nu c_1^3| \le |\nu|$ on
$D_4 \cup D_6 \cup D_7$. -/
theorem lemma1_prokhorov_szynal {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    ‖Complex.taylorCoeffZero ω 1‖ ≤ 1 ∧
      ‖Complex.taylorCoeffZero ω 2‖ ≤ 1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 ∧
      ∀ μ ν : ℝ, prokhorovRegionD4 μ ν ∨ prokhorovRegionD6 μ ν ∨ prokhorovRegionD7 μ ν →
        ‖Complex.taylorCoeffZero ω 3 +
            (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
            (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3‖ ≤ |ν| :=
  ⟨hω.norm_taylorCoeffZero_le_one 1, norm_taylorCoeffZero_two_le_of_isSchwarzMap hω,
    fun _ _ hreg ↦ norm_prokhorovSzynal_le hω hreg⟩

/-! ### Cayley–Schwarz parameterizations and Taylor / inverse-Taylor identities -/

private lemma exists_cayley_schwarz_of_re_pos {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 + ω z) / (1 - ω z) := by
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + 1)
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z + 1 ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hp_re z hz]
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := fun z hz ↦
    ((hp_diff z hz).sub (differentiableWithinAt_const 1)).div
      ((hp_diff z hz).add (differentiableWithinAt_const 1)) (hden z hz)
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    dsimp [ω]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden z hz)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    linarith [hp_re z hz]
  refine ⟨ω, Complex.isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, by simp [ω, hp0]⟩, fun z hz ↦ ?_⟩
  have h1ω : 1 - ω z ≠ 0 := by
    have hlt := mem_ball_zero_iff.mp (hω_maps hz)
    exact sub_ne_zero.mpr (by intro h; rw [← h] at hlt; norm_num at hlt)
  dsimp [ω]
  field_simp [hden z hz, h1ω]
  ring

private lemma taylorCoeffZero_of_eq_cayley_schwarz {p ω : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1) (hω : Complex.IsSchwarzMap ω)
    (hp_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 + ω z) / (1 - ω z)) :
    Complex.taylorCoeffZero p 1 = 2 * Complex.taylorCoeffZero ω 1 ∧
      Complex.taylorCoeffZero p 2 =
        2 * (Complex.taylorCoeffZero ω 2 + Complex.taylorCoeffZero ω 1 ^ 2) ∧
      Complex.taylorCoeffZero p 3 =
        2 * (Complex.taylorCoeffZero ω 3 +
          2 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          Complex.taylorCoeffZero ω 1 ^ 3) := by
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω z ≠ 0 := by
      have hlt := mem_ball_zero_iff.mp (hω.mapsTo hz)
      exact sub_ne_zero.mpr (by intro h; rw [← h] at hlt; norm_num at hlt)
    rw [hp_eq z hz, div_mul_cancel₀ _ h1ω]
  have h1ω_diff : DifferentiableOn ℂ (fun z ↦ 1 - ω z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub hω.differentiableOn
  have hm1 := taylorCoeffZero_congr_nhds hrel 1
  have hm2 := taylorCoeffZero_congr_nhds hrel 2
  have hm3 := taylorCoeffZero_congr_nhds hrel 3
  rw [taylorCoeffZero_mul_eq_sum hp_diff h1ω_diff 1, Finset.sum_range_succ,
    Finset.sum_range_one] at hm1
  rw [taylorCoeffZero_mul_eq_sum hp_diff h1ω_diff 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hm2
  rw [taylorCoeffZero_mul_eq_sum hp_diff h1ω_diff 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hm3
  have h0_1ω : Complex.taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero, hω.map_zero, sub_zero]
  have hp_z : Complex.taylorCoeffZero p 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero, hp0]
  simp only [Nat.reduceSub] at hm1 hm2 hm3
  rw [hp_z, h0_1ω, taylorCoeffZero_const_sub_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_add_of_pos 1 ω le_rfl] at hm1
  rw [hp_z, h0_1ω, taylorCoeffZero_const_sub_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω (by decide)] at hm2
  rw [hp_z, h0_1ω, taylorCoeffZero_const_sub_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω (by decide)] at hm3
  have hp1 : Complex.taylorCoeffZero p 1 = 2 * Complex.taylorCoeffZero ω 1 := by
    linear_combination hm1
  have hp2 : Complex.taylorCoeffZero p 2 =
      2 * (Complex.taylorCoeffZero ω 2 + Complex.taylorCoeffZero ω 1 ^ 2) := by
    rw [hp1] at hm2; linear_combination hm2
  have hp3 : Complex.taylorCoeffZero p 3 =
      2 * (Complex.taylorCoeffZero ω 3 +
        2 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        Complex.taylorCoeffZero ω 1 ^ 3) := by
    rw [hp1, hp2] at hm3; linear_combination hm3
  exact ⟨hp1, hp2, hp3⟩

/-- **Cayley–Schwarz representation for $\mathcal{R}$:** every $f \in \mathcal{R}$ satisfies
$f'(z) = (1 + \omega(z)) / (1 - \omega(z))$ on $\mathbb{D}$ for some $\omega \in \Omega$. -/
theorem exists_isSchwarzMap_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = (1 + ω z) / (1 - ω z) := by
  obtain ⟨hnorm, hre⟩ := Complex.isNoshiroWarschawski_iff_deriv_re_pos.mp hf
  exact exists_cayley_schwarz_of_re_pos (hnorm.differentiableOn.deriv isOpen_ball) hnorm.deriv_zero
    hre

/-- **Taylor and inverse-Taylor coefficients for $\mathcal{R}$:** expresses $a_2, a_3, a_4$ and
$A_2, A_3, A_4$ of $f \in \mathcal{R}$ in terms of the Schwarz coefficients $c_1, c_2, c_3$ of
$\omega \in \Omega$ with $f'(z) = (1 + \omega(z)) / (1 - \omega(z))$. -/
theorem taylorCoeffZero_of_isNoshiroWarschawski_schwarz {f ω : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) (hω : Complex.IsSchwarzMap ω)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = (1 + ω z) / (1 - ω z)) :
    let c₁ := Complex.taylorCoeffZero ω 1
    let c₂ := Complex.taylorCoeffZero ω 2
    let c₃ := Complex.taylorCoeffZero ω 3
    Complex.taylorCoeffZero f 2 = c₁ ∧
      Complex.taylorCoeffZero f 3 = (2 / 3 : ℂ) * (c₂ + c₁ ^ 2) ∧
      Complex.taylorCoeffZero f 4 = (1 / 2 : ℂ) * (c₃ + 2 * c₁ * c₂ + c₁ ^ 3) ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2 = -c₁ ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3 =
        -(2 / 3 : ℂ) * c₂ + (4 / 3 : ℂ) * c₁ ^ 2 ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4 =
        -(1 / 2 : ℂ) * (c₃ - (14 / 3 : ℂ) * c₁ * c₂ + (13 / 3 : ℂ) * c₁ ^ 3) := by
  obtain ⟨hnorm, _⟩ := Complex.isNoshiroWarschawski_iff_deriv_re_pos.mp hf
  obtain ⟨h1, h2, h3⟩ := taylorCoeffZero_of_eq_cayley_schwarz
    (hnorm.differentiableOn.deriv isOpen_ball) hnorm.deriv_zero hω hrep
  rw [taylorCoeffZero_deriv] at h1 h2 h3
  push_cast at h1 h2 h3
  have ha2 : Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 := by
    linear_combination h1 / 2
  have ha3 : Complex.taylorCoeffZero f 3 =
      (2 / 3 : ℂ) * (Complex.taylorCoeffZero ω 2 + Complex.taylorCoeffZero ω 1 ^ 2) := by
    linear_combination h2 / 3
  have ha4 : Complex.taylorCoeffZero f 4 =
      (1 / 2 : ℂ) * (Complex.taylorCoeffZero ω 3 +
        2 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        Complex.taylorCoeffZero ω 1 ^ 3) := by
    linear_combination h3 / 4
  have hsch := hf.isSchlicht
  refine ⟨ha2, ha3, ha4, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_invFunOn_two hsch, ha2]
  · rw [taylorCoeffZero_invFunOn_three hsch, ha2, ha3]; ring
  · rw [taylorCoeffZero_invFunOn_four hsch, ha2, ha3, ha4]; ring

/-- **Cayley–Schwarz representation for $\mathcal{S}^\star$:** every $f \in \mathcal{S}^\star$
satisfies $z f'(z) / f(z) = (1 + \omega(z)) / (1 - \omega(z))$ on $\mathbb{D} \setminus \{0\}$
for some $\omega \in \Omega$. -/
theorem exists_isSchwarzMap_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → z * deriv f z / f z = (1 + ω z) / (1 - ω z) := by
  have hnorm := hf.isNormalizedAnalytic
  have hd := isStarlikeUnivalent_iff_dslope.mp hf
  let p : ℂ → ℂ := fun z ↦ deriv f z / dslope f 0 z
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hnorm.differentiableOn.deriv isOpen_ball).div hnorm.differentiableOn_dslope
      fun z hz ↦ (hd.2 z hz).1
  obtain ⟨ω, hω, hrep⟩ := exists_cayley_schwarz_of_re_pos hp_diff
    (by simp [p, hnorm.deriv_zero]) fun z hz ↦ (hd.2 z hz).2
  refine ⟨ω, hω, fun z hz hz0 ↦ ?_⟩
  have hfz : f z ≠ 0 := ne_zero_of_isStarlikeUnivalent hf hz hz0
  have hdsl : dslope f 0 z = f z / z := hnorm.dslope_eq_div hz0
  have hp_eq : p z = z * deriv f z / f z := by
    dsimp [p]; rw [hdsl]; field_simp [hz0, hfz]
  rw [← hp_eq]
  exact hrep z hz

/-- **Taylor and corrected inverse-Taylor coefficients for $\mathcal{S}^\star$:** expresses
$a_2, a_3, a_4$ and $A_2, A_3, A_4$ of $f \in \mathcal{S}^\star$ in terms of the Schwarz
coefficients $c_1, c_2, c_3$ of $\omega \in \Omega$ with
$z f'(z) / f(z) = (1 + \omega(z)) / (1 - \omega(z))$, showing the exact $-10 c_1 c_2$
parenthetical middle term in $A_4$. -/
theorem taylorCoeffZero_of_isStarlikeUnivalent_schwarz {f ω : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) (hω : Complex.IsSchwarzMap ω)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → z * deriv f z / f z = (1 + ω z) / (1 - ω z)) :
    let c₁ := Complex.taylorCoeffZero ω 1
    let c₂ := Complex.taylorCoeffZero ω 2
    let c₃ := Complex.taylorCoeffZero ω 3
    Complex.taylorCoeffZero f 2 = 2 * c₁ ∧
      Complex.taylorCoeffZero f 3 = c₂ + 3 * c₁ ^ 2 ∧
      Complex.taylorCoeffZero f 4 = (2 / 3 : ℂ) * (c₃ + 5 * c₁ * c₂ + 6 * c₁ ^ 3) ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2 = -2 * c₁ ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3 = -c₂ + 5 * c₁ ^ 2 ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4 =
        -(2 / 3 : ℂ) * (c₃ - 10 * c₁ * c₂ + 21 * c₁ ^ 3) := by
  have hnorm := hf.isNormalizedAnalytic
  have hrel : (fun z ↦ (1 - ω z) * (z * deriv f z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (1 + ω z) * f z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hnorm.map_zero]
    · have h1ω : 1 - ω z ≠ 0 := by
        have hlt := mem_ball_zero_iff.mp (hω.mapsTo hz)
        exact sub_ne_zero.mpr (by intro h; rw [← h] at hlt; norm_num at hlt)
      have hfz : f z ≠ 0 := ne_zero_of_isStarlikeUnivalent hf hz hz0
      have hr := hrep z hz hz0
      field_simp [h1ω, hfz] at hr
      linear_combination hr
  have h1m_diff : DifferentiableOn ℂ (fun z ↦ 1 - ω z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub hω.differentiableOn
  have h1p_diff : DifferentiableOn ℂ (fun z ↦ 1 + ω z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).add hω.differentiableOn
  have hdf_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hnorm.differentiableOn.deriv isOpen_ball
  have hzdf_diff : DifferentiableOn ℂ (fun z ↦ z * deriv f z) (Metric.ball 0 1) :=
    differentiableOn_id.mul hdf_diff
  have hm2 := taylorCoeffZero_congr_nhds hrel 2
  have hm3 := taylorCoeffZero_congr_nhds hrel 3
  have hm4 := taylorCoeffZero_congr_nhds hrel 4
  rw [taylorCoeffZero_mul_eq_sum h1m_diff hzdf_diff 2,
    taylorCoeffZero_mul_eq_sum h1p_diff hnorm.differentiableOn 2] at hm2
  rw [taylorCoeffZero_mul_eq_sum h1m_diff hzdf_diff 3,
    taylorCoeffZero_mul_eq_sum h1p_diff hnorm.differentiableOn 3] at hm3
  rw [taylorCoeffZero_mul_eq_sum h1m_diff hzdf_diff 4,
    taylorCoeffZero_mul_eq_sum h1p_diff hnorm.differentiableOn 4] at hm4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub] at hm2 hm3 hm4
  have h0m : Complex.taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero, hω.map_zero, sub_zero]
  have h0p : Complex.taylorCoeffZero (fun z ↦ 1 + ω z) 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero, hω.map_zero, add_zero]
  have hzd0 : Complex.taylorCoeffZero (fun z ↦ z * deriv f z) 0 = 0 := by
    rw [Complex.taylorCoeffZero_zero, zero_mul]
  have hzd : ∀ k : ℕ, Complex.taylorCoeffZero (fun z ↦ z * deriv f z) (k + 1) =
      ((k + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (k + 1) := fun k ↦ by
    rw [taylorCoeffZero_id_mul hdf_diff k, taylorCoeffZero_deriv]
  rw [h0m, h0p, taylorCoeffZero_const_sub_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_add_of_pos 1 ω (by decide),
    hzd0, hzd 0, hzd 1, hnorm.taylorCoeffZero_eq_zero, hnorm.taylorCoeffZero_eq_one] at hm2
  rw [h0m, h0p, taylorCoeffZero_const_sub_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_add_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω (by decide),
    hzd0, hzd 0, hzd 1, hzd 2, hnorm.taylorCoeffZero_eq_zero, hnorm.taylorCoeffZero_eq_one] at hm3
  rw [h0m, h0p, taylorCoeffZero_const_sub_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_sub_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω le_rfl,
    taylorCoeffZero_const_add_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω (by decide),
    taylorCoeffZero_const_add_of_pos 1 ω (by decide),
    hzd0, hzd 0, hzd 1, hzd 2, hzd 3, hnorm.taylorCoeffZero_eq_zero,
    hnorm.taylorCoeffZero_eq_one] at hm4
  push_cast at hm2 hm3 hm4
  have ha2 : Complex.taylorCoeffZero f 2 = 2 * Complex.taylorCoeffZero ω 1 := by
    linear_combination hm2
  have ha3 : Complex.taylorCoeffZero f 3 =
      Complex.taylorCoeffZero ω 2 + 3 * Complex.taylorCoeffZero ω 1 ^ 2 := by
    rw [ha2] at hm3; linear_combination hm3 / 2
  have ha4 : Complex.taylorCoeffZero f 4 = (2 / 3 : ℂ) * (Complex.taylorCoeffZero ω 3 +
      5 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
      6 * Complex.taylorCoeffZero ω 1 ^ 3) := by
    rw [ha2, ha3] at hm4; linear_combination hm4 / 3
  have hsch := hf.isSchlicht
  refine ⟨ha2, ha3, ha4, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_invFunOn_two hsch, ha2]; ring
  · rw [taylorCoeffZero_invFunOn_three hsch, ha2, ha3]; ring
  · rw [taylorCoeffZero_invFunOn_four hsch, ha2, ha3, ha4]; ring

/-- **Cayley–Schwarz representation for $\mathcal{C}$:** every $f \in \mathcal{C}$ satisfies
$1 + z f''(z) / f'(z) = (1 + \omega(z)) / (1 - \omega(z))$ on $\mathbb{D}$ for some
$\omega \in \Omega$. -/
theorem exists_isSchwarzMap_of_isConvexAnalytic {f : ℂ → ℂ} (hf : Complex.IsConvexAnalytic f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = (1 + ω z) / (1 - ω z) := by
  have hnorm := hf.isNormalizedAnalytic
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hnorm.differentiableOn.deriv isOpen_ball
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hf1.deriv isOpen_ball
  let p : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv f) z / deriv f z
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      ((differentiableOn_id.mul hf2).div hf1 fun z hz ↦ hf.deriv_ne_zero hz)
  exact exists_cayley_schwarz_of_re_pos hp_diff (by simp)
    fun _ hz ↦ hf.re_one_add_mul_deriv_div_pos hz

/-- **Taylor and inverse-Taylor coefficients for $\mathcal{C}$:** expresses $a_2, a_3, a_4$ and
$A_2, A_3, A_4$ of $f \in \mathcal{C}$ in terms of the Schwarz coefficients $c_1, c_2, c_3$ of
$\omega \in \Omega$ with $1 + z f''(z) / f'(z) = (1 + \omega(z)) / (1 - \omega(z))$. -/
theorem taylorCoeffZero_of_isConvexAnalytic_schwarz {f ω : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) (hω : Complex.IsSchwarzMap ω)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = (1 + ω z) / (1 - ω z)) :
    let c₁ := Complex.taylorCoeffZero ω 1
    let c₂ := Complex.taylorCoeffZero ω 2
    let c₃ := Complex.taylorCoeffZero ω 3
    Complex.taylorCoeffZero f 2 = c₁ ∧
      Complex.taylorCoeffZero f 3 = (1 / 3 : ℂ) * (c₂ + 3 * c₁ ^ 2) ∧
      Complex.taylorCoeffZero f 4 = (1 / 6 : ℂ) * (c₃ + 5 * c₁ * c₂ + 6 * c₁ ^ 3) ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2 = -c₁ ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3 =
        -(1 / 3 : ℂ) * (c₂ - 3 * c₁ ^ 2) ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4 =
        -(1 / 6 : ℂ) * (c₃ - 5 * c₁ * c₂ + 6 * c₁ ^ 3) := by
  have hnorm := hf.isNormalizedAnalytic
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hdf_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hnorm.differentiableOn.deriv isOpen_ball
  have hgd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv g z = deriv f z + z * deriv (deriv f) z := fun z hz ↦ by
    have hd1 : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      (hdf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hmul := (hasDerivAt_id z).mul hd1
    change deriv (id * deriv f) z = _ at *
    simpa only [one_mul, id_eq] using hmul.deriv
  have hg_norm : Complex.IsNormalizedAnalytic g := Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_id.mul hdf_diff, by simp [g],
      by rw [hgd 0 (mem_ball_self one_pos)]; simp [hnorm.deriv_zero]⟩
  have hg_star : Complex.IsStarlikeUnivalent g := isStarlikeUnivalent_iff_re_pos.mpr
    ⟨hg_norm, fun z hz hz0 ↦ by
      rw [hgd z hz]
      have hdf0 := hf.deriv_ne_zero hz
      have hdiv : z * (deriv f z + z * deriv (deriv f) z) / (z * deriv f z) =
          1 + z * deriv (deriv f) z / deriv f z := by field_simp [hz0, hdf0]
      rw [hdiv]
      exact hf.re_one_add_mul_deriv_div_pos hz⟩
  have hg_rep : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      z * deriv g z / g z = (1 + ω z) / (1 - ω z) := fun z hz hz0 ↦ by
    rw [hgd z hz]
    have hdf0 := hf.deriv_ne_zero hz
    have hdiv : z * (deriv f z + z * deriv (deriv f) z) / (z * deriv f z) =
        1 + z * deriv (deriv f) z / deriv f z := by field_simp [hz0, hdf0]
    rw [hdiv]
    exact hrep z hz
  obtain ⟨hg2, hg3, hg4, -, -, -⟩ :=
    taylorCoeffZero_of_isStarlikeUnivalent_schwarz hg_star hω hg_rep
  have hgk : ∀ k : ℕ, Complex.taylorCoeffZero g (k + 1) =
      ((k + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (k + 1) := fun k ↦ by
    rw [taylorCoeffZero_id_mul hdf_diff k, taylorCoeffZero_deriv]
  have ha2 : Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 := by
    have h := hgk 1; push_cast at h; rw [hg2] at h; linear_combination -h / 2
  have ha3 : Complex.taylorCoeffZero f 3 =
      (1 / 3 : ℂ) * (Complex.taylorCoeffZero ω 2 + 3 * Complex.taylorCoeffZero ω 1 ^ 2) := by
    have h := hgk 2; push_cast at h; rw [hg3] at h; linear_combination -h / 3
  have ha4 : Complex.taylorCoeffZero f 4 = (1 / 6 : ℂ) * (Complex.taylorCoeffZero ω 3 +
      5 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
      6 * Complex.taylorCoeffZero ω 1 ^ 3) := by
    have h := hgk 3; push_cast at h; rw [hg4] at h; linear_combination -h / 4
  have hsch := hf.isSchlicht
  refine ⟨ha2, ha3, ha4, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_invFunOn_two hsch, ha2]
  · rw [taylorCoeffZero_invFunOn_three hsch, ha2, ha3]; ring
  · rw [taylorCoeffZero_invFunOn_four hsch, ha2, ha3, ha4]; ring

/-- Explicit starlike counterexample to the printed `-10 / 3` middle coefficient in $A_4$:
`f(z) = z / (1 - z / 2)` belongs to $\mathcal{S}^\star$ with Schwarz map
`ω(z) = z / (4 - z) ∈ \Omega` and satisfies `A₄ = -1 / 8`, whereas
`-(2 / 3) * (c₃ - (10 / 3) * c₁ * c₂ + 21 * c₁³)` evaluates to `-7 / 36 ≠ -1 / 8`. -/
theorem exists_starlike_eq12_counterexample :
    ∃ f ω : ℂ → ℂ, Complex.IsStarlikeUnivalent f ∧ Complex.IsSchwarzMap ω ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → z * deriv f z / f z = (1 + ω z) / (1 - ω z)) ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4 ≠
        -(2 / 3 : ℂ) * (Complex.taylorCoeffZero ω 3 -
          (10 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          21 * Complex.taylorCoeffZero ω 1 ^ 3) := by
  let f : ℂ → ℂ := fun z ↦ z / (1 - z / 2)
  let ω : ℂ → ℂ := fun z ↦ z / (4 - z)
  have hden_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) - z / 2 ≠ 0 := fun z hz h0 ↦ by
    have := mem_ball_zero_iff.mp hz; have h1 : z = 2 := by linear_combination -2 * h0
    rw [h1] at this; norm_num at this
  have hden_ω : ∀ z ∈ Metric.ball (0 : ℂ) 1, (4 : ℂ) - z ≠ 0 := fun z hz h0 ↦ by
    have := mem_ball_zero_iff.mp hz; have h1 : z = 4 := by linear_combination -h0
    rw [h1] at this; norm_num at this
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz ↦
    differentiableWithinAt_id.div
      ((differentiableWithinAt_const (1 : ℂ)).sub (differentiableWithinAt_id.div_const 2))
      (hden_f z hz)
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = 1 / (1 - z / 2) ^ 2 := fun z hz ↦ by
    have hd : HasDerivAt f
        ((1 * (1 - z / 2) - z * (0 - 1 / 2)) / (1 - z / 2) ^ 2) z := by
      have hsub : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w / 2) (0 - 1 / 2) z :=
        (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const 2)
      exact (hasDerivAt_id z).div hsub (hden_f z hz)
    exact hd.deriv.trans (by ring)
  have hf_star : Complex.IsStarlikeUnivalent f := by
    refine isStarlikeUnivalent_iff_re_pos.mpr
      ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f],
        by simpa using hf_deriv 0 (mem_ball_self one_pos)⟩, fun z hz hz0 ↦ ?_⟩
    have hval : z * deriv f z / f z = (1 - z / 2)⁻¹ := by
      rw [hf_deriv z hz]; dsimp [f]; field_simp [hz0, hden_f z hz]
    rw [hval, Complex.inv_re]
    have hre : 0 < (1 - z / 2).re := by
      have := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
    exact div_pos hre (Complex.normSq_pos.mpr (hden_f z hz))
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := fun z hz ↦
    differentiableWithinAt_id.div
      ((differentiableWithinAt_const (4 : ℂ)).sub differentiableWithinAt_id) (hden_ω z hz)
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    have hz1 := mem_ball_zero_iff.mp hz
    have h4 : 3 < ‖(4 : ℂ) - z‖ := by
      have := norm_sub_norm_le (4 : ℂ) z
      rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at this; linarith
    rw [mem_ball_zero_iff]; dsimp [ω]; rw [norm_div, div_lt_one (by linarith)]
    linarith
  have hω : Complex.IsSchwarzMap ω :=
    Complex.isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, by simp [ω]⟩
  have hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      z * deriv f z / f z = (1 + ω z) / (1 - ω z) := by
    intro z hz hz0
    have hL : z * deriv f z / f z = (1 - z / 2)⁻¹ := by
      rw [hf_deriv z hz]; dsimp [f]; field_simp [hz0, hden_f z hz]
    have h2z : (2 : ℂ) - z ≠ 0 := fun h0 ↦ hden_f z hz (by linear_combination h0 / 2)
    have hR : (1 + ω z) / (1 - ω z) = (1 - z / 2)⁻¹ := by
      dsimp [ω]
      have h42z : (4 : ℂ) - 2 * z ≠ 0 := fun h0 ↦ h2z (by linear_combination h0 / 2)
      calc
        (1 + z / (4 - z)) / (1 - z / (4 - z)) = 4 / (4 - 2 * z) := by
          field_simp [hden_ω z hz, h42z]; ring
        _ = (1 - z / 2)⁻¹ := by
          field_simp [hden_f z hz, h42z]; ring
    rw [hL, hR]
  obtain ⟨-, -, -, -, -, hA4⟩ := taylorCoeffZero_of_isStarlikeUnivalent_schwarz hf_star hω hrep
  have hc_rel : (fun z ↦ (4 - z) * ω z) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    dsimp [ω]; rw [mul_div_cancel₀ _ (hden_ω z hz)]
  have h4z_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 4 - z) (Metric.ball 0 1) :=
    (differentiableOn_const 4).sub differentiableOn_id
  have hm1 := taylorCoeffZero_congr_nhds hc_rel 1
  have hm2 := taylorCoeffZero_congr_nhds hc_rel 2
  have hm3 := taylorCoeffZero_congr_nhds hc_rel 3
  rw [taylorCoeffZero_mul_eq_sum h4z_diff hω.differentiableOn 1, Finset.sum_range_succ,
    Finset.sum_range_one] at hm1
  rw [taylorCoeffZero_mul_eq_sum h4z_diff hω.differentiableOn 2, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hm2
  rw [taylorCoeffZero_mul_eq_sum h4z_diff hω.differentiableOn 3, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm3
  have h40 : Complex.taylorCoeffZero (fun z : ℂ ↦ 4 - z) 0 = 4 := by
    rw [Complex.taylorCoeffZero_zero]; norm_num
  have h41 : Complex.taylorCoeffZero (fun z : ℂ ↦ 4 - z) 1 = -1 := by
    rw [Complex.taylorCoeffZero_one]; simp
  have hdrv_id : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := deriv_id''
  have hid2 : Complex.taylorCoeffZero id 2 = 0 := by
    rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ', hdrv_id, iteratedDeriv_const]; simp
  have hid3 : Complex.taylorCoeffZero id 3 = 0 := by
    rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ', hdrv_id, iteratedDeriv_const]; simp
  have h42 : Complex.taylorCoeffZero (fun z : ℂ ↦ 4 - z) 2 = 0 := by
    rw [taylorCoeffZero_const_sub_of_pos 4 (fun z ↦ z) (by decide)]; exact neg_eq_zero.mpr hid2
  have h43 : Complex.taylorCoeffZero (fun z : ℂ ↦ 4 - z) 3 = 0 := by
    rw [taylorCoeffZero_const_sub_of_pos 4 (fun z ↦ z) (by decide)]; exact neg_eq_zero.mpr hid3
  have hω0 : Complex.taylorCoeffZero ω 0 = 0 := hω.taylorCoeffZero_zero
  have hid1 : Complex.taylorCoeffZero id 1 = 1 := by
    rw [Complex.taylorCoeffZero_one]; simp
  simp only [Nat.reduceSub] at hm1 hm2 hm3
  rw [h40, h41, hω0, hid1] at hm1
  rw [h40, h41, h42, hω0, hid2] at hm2
  rw [h40, h41, h42, h43, hω0, hid3] at hm3
  have hc1 : Complex.taylorCoeffZero ω 1 = 1 / 4 := by linear_combination hm1 / 4
  have hc2 : Complex.taylorCoeffZero ω 2 = 1 / 16 := by rw [hc1] at hm2; linear_combination hm2 / 4
  have hc3 : Complex.taylorCoeffZero ω 3 = 1 / 64 := by
    rw [hc1, hc2] at hm3; linear_combination hm3 / 4
  refine ⟨f, ω, hf_star, hω, hrep, ?_⟩
  rw [hA4, hc1, hc2, hc3]
  norm_num

end Papers.arxiv_2512_21007
