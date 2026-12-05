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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2509_17519.InvariantRegion

import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibria, Algebraic Formula (3.3), and Non-Attractivity Counterexamples

Formalization of the Section 3 equilibrium analysis (ODE system (3.1), origin `(0, 0, 0)`, boundary
equilibrium `E⁰`, positive equilibrium parameterization (3.3), condition `(H1)`, non-attractivity
errata for `paperOmega`, Hopf witness `(hopfWitnessParameters, hopfWitnessEq)`, and the Section 6
Example positive equilibrium `N^* ∈ (898.9, 899.0)`).

## Main declarations

* **Equilibrium characterization & boundary classification**:
  `Papers.arxiv_2509_17519.IsEquilibrium`,
  `Papers.arxiv_2509_17519.isEquilibrium_iff_const_dde`,
  `Papers.arxiv_2509_17519.originEq`, `Papers.arxiv_2509_17519.boundaryEq`,
  `Papers.arxiv_2509_17519.eq_originEq_or_boundaryEq_of_zero`.
* **Positive equilibria & condition `(H1)`**:
  `Papers.arxiv_2509_17519.IsPositiveEq`, `Papers.arxiv_2509_17519.positiveEq_balances`,
  `Papers.arxiv_2509_17519.ξ₁_lt_ξ₃_of_isPositiveEq`,
  `Papers.arxiv_2509_17519.ξ₁_lt_max_a_r_of_isPositiveEq`,
  `Papers.arxiv_2509_17519.exists_H1_no_isPositiveEq`.
* **Explicit equilibrium parameterization eq. (3.3)**:
  `Papers.arxiv_2509_17519.eqAlpha`, `Papers.arxiv_2509_17519.eqWStar`,
  `Papers.arxiv_2509_17519.eqGStar`, `Papers.arxiv_2509_17519.eqSStar`,
  `Papers.arxiv_2509_17519.eqH`, `Papers.arxiv_2509_17519.isPositiveEq_iff_eq33`,
  `Papers.arxiv_2509_17519.isPositiveEq_of_eqH_eq_zero`,
  `Papers.arxiv_2509_17519.continuousOn_eqH`.
* **Box non-attractivity errata & concrete witnesses**:
  `Papers.arxiv_2509_17519.paperOmega_not_attracting_w`,
  `Papers.arxiv_2509_17519.paperOmega_not_attracting_s`,
  `Papers.arxiv_2509_17519.hopfWitnessParameters`, `Papers.arxiv_2509_17519.hopfWitnessEq`,
  `Papers.arxiv_2509_17519.hopfWitnessEq_isPositiveEq`,
  `Papers.arxiv_2509_17519.hopfWitnessEq_mem_boxes`,
  `Papers.arxiv_2509_17519.exampleParameters`,
  `Papers.arxiv_2509_17519.exists_exampleParameters_isPositiveEq`.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1):
- Section 3, eq. `\label{3.1}`–`\label{3.3}` and `\label{h1}` (lines 150–196):
  `IsEquilibrium`, `originEq`, `boundaryEq`, `IsPositiveEq`, `ξ₁_lt_ξ₃_of_isPositiveEq`,
  `eqAlpha`, `eqWStar`, `eqGStar`, `eqSStar`, `eqH`, `isPositiveEq_iff_eq33`.
- Section 6 Example (lines 621–628): `exampleParameters`, `exampleParameters_eqH_pos_at_lower`,
  `exampleParameters_eqH_neg_at_upper`, `exists_exampleParameters_isPositiveEq`.

## Formalization Notes

1. Condition `(H1)` (`ξ₃ > ξ₁`) alone is necessary for a positive equilibrium
   (`ξ₁_lt_ξ₃_of_isPositiveEq`) but not sufficient without `ξ₁ < max a r`
   (`ξ₁_lt_max_a_r_of_isPositiveEq`, `exists_H1_no_isPositiveEq`).
2. `paperOmega` fails to attract all positive equilibrium solutions when `a ≠ r`
   (`paperOmega_not_attracting_w`, `paperOmega_not_attracting_s`).
-/

public section

open Filter Set

namespace Papers.arxiv_2509_17519

noncomputable section

section Equilibria

/-- Equilibrium predicate for the sterile insect model: vanishing of `sitOdeField p e`. -/
def IsEquilibrium (p : Parameters) (e : Fin 3 → ℝ) : Prop := sitOdeField p e = 0

lemma isEquilibrium_def (p : Parameters) (e : Fin 3 → ℝ) :
    IsEquilibrium p e = (sitOdeField p e = 0) := by
  rfl

@[simp, grind =]
lemma isEquilibrium_iff (p : Parameters) (e : Fin 3 → ℝ) :
    IsEquilibrium p e ↔ sitOdeField p e = 0 := by
  rfl

/-- Coordinatewise vanishing characterization of an equilibrium. -/
lemma isEquilibrium_iff_coords (p : Parameters) (e : Fin 3 → ℝ) :
    IsEquilibrium p e ↔
      sitOdeField p e 0 = 0 ∧ sitOdeField p e 1 = 0 ∧ sitOdeField p e 2 = 0 := by
  rw [isEquilibrium_iff, funext_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A constant function `t ↦ e` is a global DDE solution iff `e` is an equilibrium. -/
theorem isEquilibrium_iff_const_dde (p : Parameters) (τ : ℝ) (e : Fin 3 → ℝ) :
    IsSitDdeSol p τ (fun _ ↦ e) ↔ IsEquilibrium p e := by
  rw [isSitDdeSol_iff, isEquilibrium_iff, sitOdeField_apply]
  refine ⟨fun h ↦ (hasDerivAt_const (1 : ℝ) e).unique (h.2 1 zero_lt_one) |>.symm,
    fun h ↦ ⟨continuousOn_const, fun t _ ↦ by simpa [h] using hasDerivAt_const t e⟩⟩

/-- On any nontrivial horizon `0 < T`, `t ↦ e` is a finite-horizon DDE solution iff `e` is an
equilibrium. -/
theorem isEquilibrium_iff_const_ddeOn (p : Parameters) {τ T : ℝ} (hT : 0 < T) (e : Fin 3 → ℝ) :
    IsSitDdeSolOn p τ T (fun _ ↦ e) ↔ IsEquilibrium p e := by
  rw [isSitDdeSolOn_iff, isEquilibrium_iff, sitOdeField_apply]
  refine ⟨fun h ↦ (hasDerivAt_const (T / 2) e).unique
      (h.2 (T / 2) ⟨half_pos hT, half_lt_self hT⟩) |>.symm,
    fun h ↦ ⟨continuousOn_const, fun t _ ↦ by simpa [h] using hasDerivAt_const t e⟩⟩

/-- The trivial extinction equilibrium `(0, 0, 0)`. -/
def originEq : Fin 3 → ℝ := 0

lemma originEq_def : originEq = (0 : Fin 3 → ℝ) := by rfl

@[simp, grind =] lemma originEq_apply (i : Fin 3) : originEq i = 0 := by rfl

/-- The origin `(0, 0, 0)` is always an equilibrium of `sitOdeField p`. -/
theorem isEquilibrium_originEq (p : Parameters) : IsEquilibrium p originEq := by
  rw [isEquilibrium_iff_coords]; simp [originEq_apply]

/-- The origin belongs to `nonnegOctant`. -/
lemma originEq_mem_nonnegOctant : originEq ∈ nonnegOctant := by simp [nonnegOctant_def]

/-- The non-sterile-only boundary equilibrium `E⁰ = (0, 0, (r - ξ₃) / ξ₃)`. -/
def boundaryEq (p : Parameters) : Fin 3 → ℝ := ![0, 0, (p.r - p.ξ₃) / p.ξ₃]

lemma boundaryEq_def (p : Parameters) : boundaryEq p = ![0, 0, (p.r - p.ξ₃) / p.ξ₃] := by rfl

@[simp, grind =] lemma boundaryEq_zero (p : Parameters) : boundaryEq p 0 = 0 := by rfl
@[simp, grind =] lemma boundaryEq_one (p : Parameters) : boundaryEq p 1 = 0 := by rfl
@[simp, grind =] lemma boundaryEq_two (p : Parameters) :
    boundaryEq p 2 = (p.r - p.ξ₃) / p.ξ₃ := by rfl

/-- `boundaryEq p` is an equilibrium whenever `p.r ≠ 0` and `p.ξ₃ ≠ 0`. -/
theorem isEquilibrium_boundaryEq {p : Parameters} (hr : p.r ≠ 0) (hξ₃ : p.ξ₃ ≠ 0) :
    IsEquilibrium p (boundaryEq p) := by
  rw [isEquilibrium_iff_coords]
  refine ⟨by simp, by simp, ?_⟩
  simp only [sitOdeField_two, boundaryEq_zero, boundaryEq_one, boundaryEq_two]
  have hden_eq : 1 + 0 + 0 + (p.r - p.ξ₃) / p.ξ₃ = p.r / p.ξ₃ := by field_simp [hξ₃]; ring
  rw [hden_eq]; field_simp [hr, hξ₃]; ring

/-- Positivity of `boundaryEq p 2` is equivalent to `p.ξ₃ < p.r`. -/
theorem boundaryEq_two_pos_iff {p : Parameters} (hp : p.IsPositive) :
    0 < boundaryEq p 2 ↔ p.ξ₃ < p.r := by
  rw [boundaryEq_two, div_pos_iff_of_pos_right hp.ξ₃_pos, sub_pos]

/-- Complete classification of equilibria with `w = 0` in `nonnegOctant`. -/
theorem eq_originEq_or_boundaryEq_of_zero {p : Parameters} (hp : p.IsPositive)
    {e : Fin 3 → ℝ} (he : IsEquilibrium p e) (hnn : e ∈ nonnegOctant) (hw : e 0 = 0) :
    e = originEq ∨ (p.ξ₃ < p.r ∧ e = boundaryEq p) := by
  rw [isEquilibrium_iff_coords] at he
  rw [mem_nonnegOctant] at hnn
  have hg0 : e 1 = 0 := by
    have h1 := he.2.1
    simp only [sitOdeField_one, hw, mul_zero, zero_div, zero_sub, neg_eq_zero, mul_eq_zero] at h1
    rcases h1 with (hξ2 | hsum) | he1
    · exact absurd hξ2 hp.ξ₂_pos.ne'
    · linarith [hnn.2.1, hnn.2.2]
    · exact he1
  have h2 := he.2.2
  simp only [sitOdeField_two, hw, hg0, mul_zero, zero_div, zero_add, add_zero, mul_eq_zero] at h2
  rcases h2 with hbr | hs0
  · have hden : 0 < 1 + e 2 := by linarith [hnn.2.2]
    by_cases hs : e 2 = 0
    · left; ext i; fin_cases i <;> simp [hw, hg0, hs]
    · right
      have hmul : p.r * e 2 = p.ξ₃ * e 2 * (1 + e 2) :=
        (div_eq_iff hden.ne').mp (sub_eq_zero.mp hbr)
      have hred : p.r = p.ξ₃ * (1 + e 2) := mul_right_cancel₀ hs (by linarith)
      have he2_eq : e 2 = (p.r - p.ξ₃) / p.ξ₃ := by field_simp [hp.ξ₃_pos.ne']; linarith
      have hb_pos : 0 < boundaryEq p 2 := by
        rw [boundaryEq_two, ← he2_eq]; exact lt_of_le_of_ne hnn.2.2 (Ne.symm hs)
      exact ⟨(boundaryEq_two_pos_iff hp).mp hb_pos,
        by ext i; fin_cases i <;> simp [hw, hg0, he2_eq]⟩
  · left; ext i; fin_cases i <;> simp [hw, hg0, hs0]

/-- Strictly positive equilibrium predicate `e 0 > 0, e 1 > 0, e 2 > 0`. -/
def IsPositiveEq (p : Parameters) (e : Fin 3 → ℝ) : Prop :=
  IsEquilibrium p e ∧ 0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2

lemma isPositiveEq_def (p : Parameters) (e : Fin 3 → ℝ) :
    IsPositiveEq p e = (IsEquilibrium p e ∧ 0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2) := by
  rfl

@[simp, grind =]
lemma isPositiveEq_iff (p : Parameters) (e : Fin 3 → ℝ) :
    IsPositiveEq p e ↔ IsEquilibrium p e ∧ 0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2 := by
  rfl

/-- Balance identities satisfied by every strictly positive equilibrium `e`. -/
theorem positiveEq_balances {p : Parameters} {e : Fin 3 → ℝ} (he : IsPositiveEq p e) :
    let N := e 0 + e 1 + e 2
    0 < N ∧ p.a * e 0 + p.r * e 2 = p.ξ₁ * N * (N + 1) ∧
      p.c * e 0 / (1 + e 0) + (p.ξ₁ - p.ξ₃) * N * e 2 = 0 ∧
      p.b * e 0 / (1 + e 0) = p.ξ₂ * N * e 1 := by
  have hc := (isPositiveEq_iff p e).mp he
  have hcoords := (isEquilibrium_iff_coords p e).mp hc.1
  have hw := hc.2.1; have hg := hc.2.2.1; have hs := hc.2.2.2
  have hN : 0 < e 0 + e 1 + e 2 := by linarith
  have hden : 0 < 1 + (e 0 + e 1 + e 2) := by linarith
  have h0 : (p.a * e 0 + p.r * e 2) / (1 + e 0 + e 1 + e 2) = p.ξ₁ * (e 0 + e 1 + e 2) := by
    have h := hcoords.1; rw [sitOdeField_zero, mul_eq_zero] at h
    exact h.elim sub_eq_zero.mp (fun h0 ↦ absurd h0 hw.ne')
  have hlin : p.a * e 0 + p.r * e 2 = p.ξ₁ * (e 0 + e 1 + e 2) * (e 0 + e 1 + e 2 + 1) := by
    have h' : (p.a * e 0 + p.r * e 2) / (1 + (e 0 + e 1 + e 2)) =
        p.ξ₁ * (e 0 + e 1 + e 2) := by simpa [add_assoc] using h0
    linarith [(div_eq_iff hden.ne').mp h']
  have h2 : p.c * e 0 / (1 + e 0) + (p.ξ₁ - p.ξ₃) * (e 0 + e 1 + e 2) * e 2 = 0 := by
    have h := hcoords.2.2; rw [sitOdeField_two, add_comm (p.r * e 2), h0] at h
    convert h using 1; ring
  have h1 : p.b * e 0 / (1 + e 0) = p.ξ₂ * (e 0 + e 1 + e 2) * e 1 := by
    have h := hcoords.2.1; rw [sitOdeField_one] at h; linarith
  exact ⟨hN, hlin, h2, h1⟩

/-- Necessity of condition `(H1)` (`ξ₃ > ξ₁`) for any strictly positive equilibrium. -/
theorem ξ₁_lt_ξ₃_of_isPositiveEq {p : Parameters} (hp : p.IsPositive)
    {e : Fin 3 → ℝ} (he : IsPositiveEq p e) : p.ξ₁ < p.ξ₃ := by
  obtain ⟨hN, _, h2, _⟩ := positiveEq_balances he
  rw [isPositiveEq_iff] at he
  have hpos : 0 < p.c * e 0 / (1 + e 0) := div_pos (mul_pos hp.c_pos he.2.1) (by linarith [he.2.1])
  have hdiff : 0 < (p.ξ₃ - p.ξ₁) * (e 0 + e 1 + e 2) * e 2 := by linarith
  nlinarith [mul_pos hN he.2.2.2]

/-- Additional necessary condition `p.ξ₁ < max p.a p.r` for existence of a positive
equilibrium. -/
theorem ξ₁_lt_max_a_r_of_isPositiveEq {p : Parameters} (hp : p.IsPositive)
    {e : Fin 3 → ℝ} (he : IsPositiveEq p e) : p.ξ₁ < max p.a p.r := by
  obtain ⟨hN, hlin, _, _⟩ := positiveEq_balances he
  rw [isPositiveEq_iff] at he
  set N := e 0 + e 1 + e 2
  have hM : p.a * e 0 + p.r * e 2 < max p.a p.r * N := by
    have hMpos : 0 < max p.a p.r := lt_max_of_lt_left hp.a_pos
    have h1 := mul_le_mul_of_nonneg_right (le_max_left p.a p.r) he.2.1.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_right p.a p.r) he.2.2.2.le
    have h3 : max p.a p.r * (e 0 + e 2) < max p.a p.r * N :=
      mul_lt_mul_of_pos_left (by dsimp [N]; linarith [he.2.2.1]) hMpos
    linarith
  have h1N : p.ξ₁ * N ≤ p.ξ₁ * N * (N + 1) := by
    have hpos : 0 ≤ p.ξ₁ * N := mul_nonneg hp.ξ₁_pos.le hN.le
    nlinarith
  exact (mul_lt_mul_iff_left₀ hN).mp (by linarith)

/-- Condition `(H1)` alone does not guarantee existence of a positive equilibrium. -/
theorem exists_H1_no_isPositiveEq :
    ∃ p : Parameters, p.IsPositive ∧ p.ξ₁ < p.ξ₃ ∧ ¬ ∃ e, IsPositiveEq p e := by
  refine ⟨⟨1, 1, 1, 1, 2, 1, 3⟩, by rw [Parameters.isPositive_iff]; norm_num, by norm_num, ?_⟩
  rintro ⟨e, he⟩
  have hlt := ξ₁_lt_max_a_r_of_isPositiveEq (by rw [Parameters.isPositive_iff]; norm_num) he
  norm_num at hlt

/-- Discriminant `α(N)` from eq. (3.3) of the source paper. -/
def eqAlpha (p : Parameters) (N : ℝ) : ℝ :=
  ((p.ξ₃ - p.ξ₁) * N * (p.a + p.ξ₁ * N * (N + 1)) + p.c * p.r) ^ 2 +
    4 * p.c * p.ξ₁ * (p.ξ₁ - p.ξ₃) * (N + 1) * N ^ 2 * p.r

lemma eqAlpha_def (p : Parameters) (N : ℝ) :
    eqAlpha p N = ((p.ξ₃ - p.ξ₁) * N * (p.a + p.ξ₁ * N * (N + 1)) + p.c * p.r) ^ 2 +
      4 * p.c * p.ξ₁ * (p.ξ₁ - p.ξ₃) * (N + 1) * N ^ 2 * p.r := by
  rfl

/-- Wild-population equilibrium coordinate `w^*(N)` from eq. (3.3). -/
def eqWStar (p : Parameters) (N : ℝ) : ℝ :=
  ((p.ξ₁ - p.ξ₃) * N * (p.ξ₁ * N * (N + 1) - p.a) + p.c * p.r - Real.sqrt (eqAlpha p N)) /
    (2 * p.a * (p.ξ₁ - p.ξ₃) * N)

lemma eqWStar_def (p : Parameters) (N : ℝ) :
    eqWStar p N =
      ((p.ξ₁ - p.ξ₃) * N * (p.ξ₁ * N * (N + 1) - p.a) + p.c * p.r - Real.sqrt (eqAlpha p N)) /
        (2 * p.a * (p.ξ₁ - p.ξ₃) * N) := by
  rfl

/-- Sterile-population equilibrium coordinate `g^*(N)` from eq. (3.3). -/
def eqGStar (p : Parameters) (N : ℝ) : ℝ :=
  (p.b * (p.c * p.r - (p.ξ₁ - p.ξ₃) * N * (p.a + p.ξ₁ * N * (N + 1))) -
      p.b * Real.sqrt (eqAlpha p N)) / (2 * p.c * p.ξ₂ * N * p.r)

lemma eqGStar_def (p : Parameters) (N : ℝ) :
    eqGStar p N =
      (p.b * (p.c * p.r - (p.ξ₁ - p.ξ₃) * N * (p.a + p.ξ₁ * N * (N + 1))) -
          p.b * Real.sqrt (eqAlpha p N)) / (2 * p.c * p.ξ₂ * N * p.r) := by
  rfl

/-- Non-sterile equilibrium coordinate `s^*(N)` from eq. (3.3). -/
def eqSStar (p : Parameters) (N : ℝ) : ℝ :=
  ((p.ξ₁ - p.ξ₃) * N * (p.a + p.ξ₁ * N * (N + 1)) - p.c * p.r + Real.sqrt (eqAlpha p N)) /
    (2 * (p.ξ₁ - p.ξ₃) * N * p.r)

lemma eqSStar_def (p : Parameters) (N : ℝ) :
    eqSStar p N =
      ((p.ξ₁ - p.ξ₃) * N * (p.a + p.ξ₁ * N * (N + 1)) - p.c * p.r + Real.sqrt (eqAlpha p N)) /
        (2 * (p.ξ₁ - p.ξ₃) * N * p.r) := by
  rfl

/-- Equilibrium total-population consistency residual `H(N) = N - (w^*(N) + g^*(N) + s^*(N))`. -/
def eqH (p : Parameters) (N : ℝ) : ℝ := N - (eqWStar p N + eqGStar p N + eqSStar p N)

lemma eqH_def (p : Parameters) (N : ℝ) :
    eqH p N = N - (eqWStar p N + eqGStar p N + eqSStar p N) := by
  rfl

/-- Strict positivity of `eqAlpha p N` whenever `p.IsPositive`, `(H1)` holds, and `0 < N`. -/
theorem eqAlpha_pos_of_ξ₁_lt_ξ₃ {p : Parameters} (hp : p.IsPositive)
    (hH1 : p.ξ₁ < p.ξ₃) {N : ℝ} (hN : 0 < N) : 0 < eqAlpha p N := by
  have hsplit : eqAlpha p N =
      (p.c * p.r + (p.ξ₃ - p.ξ₁) * N * (p.a - p.ξ₁ * N * (N + 1))) ^ 2 +
        4 * p.a * (p.ξ₃ - p.ξ₁) ^ 2 * p.ξ₁ * N ^ 3 * (N + 1) := by rw [eqAlpha_def]; ring
  rw [hsplit]
  have ha := hp.a_pos; have hξ₁ := hp.ξ₁_pos; have hΔ : 0 < p.ξ₃ - p.ξ₁ := sub_pos.mpr hH1
  have hpos : 0 < 4 * p.a * (p.ξ₃ - p.ξ₁) ^ 2 * p.ξ₁ * N ^ 3 * (N + 1) := by positivity
  linarith [sq_nonneg (p.c * p.r + (p.ξ₃ - p.ξ₁) * N * (p.a - p.ξ₁ * N * (N + 1)))]

/-- Strict positivity of `eqWStar p N` under `p.IsPositive`, `(H1)`, and `0 < N`. -/
theorem eqWStar_pos_of_ξ₁_lt_ξ₃ {p : Parameters} (hp : p.IsPositive)
    (hH1 : p.ξ₁ < p.ξ₃) {N : ℝ} (hN : 0 < N) : 0 < eqWStar p N := by
  have ha := hp.a_pos; have hξ₁ := hp.ξ₁_pos
  set Δ := p.ξ₃ - p.ξ₁
  set P := p.ξ₁ * N * (N + 1)
  set B := p.c * p.r + Δ * N * (p.a - P)
  have hΔ : 0 < Δ := sub_pos.mpr hH1
  have hP : 0 < P := mul_pos (mul_pos hξ₁ hN) (by linarith)
  have hlt : B ^ 2 < eqAlpha p N := by
    have hsplit : eqAlpha p N = B ^ 2 + 4 * p.a * Δ ^ 2 * N ^ 2 * P := by
      dsimp [B, P, Δ]; rw [eqAlpha_def]; ring
    rw [hsplit]; linarith [show 0 < 4 * p.a * Δ ^ 2 * N ^ 2 * P by positivity]
  have hB_lt : B < Real.sqrt (eqAlpha p N) := by
    by_cases hB : 0 ≤ B
    · rw [← Real.sqrt_sq hB]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    · exact lt_of_lt_of_le (not_le.mp hB) (Real.sqrt_nonneg _)
  have hrew : eqWStar p N = (Real.sqrt (eqAlpha p N) - B) / (2 * p.a * Δ * N) := by
    rw [eqWStar_def]
    have hΔ' : p.ξ₁ - p.ξ₃ ≠ 0 := sub_ne_zero.mpr hH1.ne
    have hΔ_raw : p.ξ₃ - p.ξ₁ ≠ 0 := hΔ.ne'
    dsimp [B, P, Δ]
    field_simp [ha.ne', hΔ', hΔ_raw, hN.ne']; ring
  rw [hrew]; exact div_pos (sub_pos.mpr hB_lt) (by positivity)

/-- Strict positivity of `eqSStar p N` under `p.IsPositive`, `(H1)`, and `0 < N`. -/
theorem eqSStar_pos_of_ξ₁_lt_ξ₃ {p : Parameters} (hp : p.IsPositive)
    (hH1 : p.ξ₁ < p.ξ₃) {N : ℝ} (hN : 0 < N) : 0 < eqSStar p N := by
  have ha := hp.a_pos; have hc := hp.c_pos; have hr := hp.r_pos; have hξ₁ := hp.ξ₁_pos
  set Δ := p.ξ₃ - p.ξ₁
  set P := p.ξ₁ * N * (N + 1)
  set U := Δ * N * (p.a + P) + p.c * p.r
  have hΔ : 0 < Δ := sub_pos.mpr hH1
  have hP : 0 < P := mul_pos (mul_pos hξ₁ hN) (by linarith)
  have hU : 0 < U := by positivity
  have hlt : eqAlpha p N < U ^ 2 := by
    have hsplit : eqAlpha p N = U ^ 2 - 4 * p.c * p.r * Δ * N * P := by
      dsimp [U, P, Δ]; rw [eqAlpha_def]; ring
    rw [hsplit]; linarith [show 0 < 4 * p.c * p.r * Δ * N * P by positivity]
  have hrew : eqSStar p N = (U - Real.sqrt (eqAlpha p N)) / (2 * Δ * N * p.r) := by
    rw [eqSStar_def]
    have hΔ' : p.ξ₁ - p.ξ₃ ≠ 0 := sub_ne_zero.mpr hH1.ne
    have hΔ_raw : p.ξ₃ - p.ξ₁ ≠ 0 := hΔ.ne'
    dsimp [U, P, Δ]
    field_simp [hΔ', hΔ_raw, hN.ne', hr.ne']; ring
  rw [hrew]; exact div_pos (sub_pos.mpr ((Real.sqrt_lt' hU).mpr hlt)) (by positivity)

private lemma eqGStar_eq_mul_eqSStar {p : Parameters} (hp : p.IsPositive) (hneq : p.ξ₁ ≠ p.ξ₃)
    {N : ℝ} (hN : N ≠ 0) :
    eqGStar p N = (p.b * (p.ξ₃ - p.ξ₁) / (p.c * p.ξ₂)) * eqSStar p N := by
  rw [eqGStar_def, eqSStar_def]
  field_simp [hp.c_pos.ne', hp.ξ₂_pos.ne', hN, hp.r_pos.ne', sub_ne_zero.mpr hneq]; ring

/-- Strict positivity of `eqGStar p N` under `p.IsPositive`, `(H1)`, and `0 < N`. -/
theorem eqGStar_pos_of_ξ₁_lt_ξ₃ {p : Parameters} (hp : p.IsPositive)
    (hH1 : p.ξ₁ < p.ξ₃) {N : ℝ} (hN : 0 < N) : 0 < eqGStar p N := by
  rw [eqGStar_eq_mul_eqSStar hp hH1.ne hN.ne']
  have hΔ : 0 < p.ξ₃ - p.ξ₁ := sub_pos.mpr hH1
  exact mul_pos (div_pos (mul_pos hp.b_pos hΔ) (mul_pos hp.c_pos hp.ξ₂_pos))
    (eqSStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN)

/-- Under `p.IsPositive` and `0 < N`, positivity of `(eqWStar, eqGStar, eqSStar)` is equivalent to
`(H1)` (`p.ξ₁ < p.ξ₃`). -/
theorem eqWStar_pos_and_eqGStar_pos_and_eqSStar_pos_iff {p : Parameters} (hp : p.IsPositive)
    {N : ℝ} (hN : 0 < N) :
    (0 < eqWStar p N ∧ 0 < eqGStar p N ∧ 0 < eqSStar p N) ↔ p.ξ₁ < p.ξ₃ := by
  refine ⟨fun ⟨_, hg, hs⟩ ↦ ?_, fun hH1 ↦
    ⟨eqWStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN, eqGStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN,
      eqSStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN⟩⟩
  by_cases heq : p.ξ₁ = p.ξ₃
  · exfalso; simp [eqSStar_def, heq] at hs
  · rw [eqGStar_eq_mul_eqSStar hp heq hN.ne'] at hg
    have hratio : 0 < p.b * (p.ξ₃ - p.ξ₁) / (p.c * p.ξ₂) := (mul_pos_iff_of_pos_right hs).mp hg
    have hnum : 0 < p.b * (p.ξ₃ - p.ξ₁) :=
      (div_pos_iff_of_pos_right (mul_pos hp.c_pos hp.ξ₂_pos)).mp hratio
    linarith [(mul_pos_iff_of_pos_left hp.b_pos).mp hnum]

private lemma eqWStar_eqSStar_identities {p : Parameters} (hp : p.IsPositive)
    (hH1 : p.ξ₁ < p.ξ₃) {N : ℝ} (hN : 0 < N) :
    p.a * eqWStar p N + p.r * eqSStar p N = p.ξ₁ * N * (N + 1) ∧
      p.c * eqWStar p N / (1 + eqWStar p N) + (p.ξ₁ - p.ξ₃) * N * eqSStar p N = 0 ∧
      p.b * eqWStar p N / (1 + eqWStar p N) - p.ξ₂ * N * eqGStar p N = 0 := by
  have hsq : Real.sqrt (eqAlpha p N) ^ 2 = eqAlpha p N :=
    Real.sq_sqrt (eqAlpha_pos_of_ξ₁_lt_ξ₃ hp hH1 hN).le
  have hΔ : p.ξ₁ - p.ξ₃ ≠ 0 := sub_ne_zero.mpr hH1.ne
  have hlin : p.a * eqWStar p N + p.r * eqSStar p N = p.ξ₁ * N * (N + 1) := by
    rw [eqWStar_def, eqSStar_def]; field_simp [hp.a_pos.ne', hp.r_pos.ne', hΔ, hN.ne']; ring
  have hw_den : 1 + eqWStar p N ≠ 0 := by linarith [eqWStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN]
  have hquad : p.c * eqWStar p N + (p.ξ₁ - p.ξ₃) * N * eqSStar p N * (1 + eqWStar p N) = 0 := by
    rw [eqWStar_def, eqSStar_def]; field_simp [hp.a_pos.ne', hp.r_pos.ne', hΔ, hN.ne']
    nlinarith [hsq, eqAlpha_def p N]
  have hs_eq : p.c * eqWStar p N / (1 + eqWStar p N) + (p.ξ₁ - p.ξ₃) * N * eqSStar p N = 0 := by
    rw [div_add' _ _ _ hw_den, hquad, zero_div]
  have hg_eq : p.b * eqWStar p N / (1 + eqWStar p N) - p.ξ₂ * N * eqGStar p N = 0 := by
    rw [eqGStar_eq_mul_eqSStar hp hH1.ne hN.ne']
    have hfrac : eqWStar p N / (1 + eqWStar p N) = (p.ξ₃ - p.ξ₁) * N * eqSStar p N / p.c := by
      field_simp [hp.c_pos.ne', hw_den]; linarith [hquad]
    rw [show p.b * eqWStar p N / (1 + eqWStar p N) = p.b * (eqWStar p N / (1 + eqWStar p N)) by
      ring, hfrac]
    field_simp [hp.c_pos.ne', hp.ξ₂_pos.ne']; ring
  exact ⟨hlin, hs_eq, hg_eq⟩

/-- Any positive solution `N > 0` of `eqH p N = 0` under `p.IsPositive` and `(H1)` produces a
strictly positive equilibrium `![eqWStar p N, eqGStar p N, eqSStar p N]`. -/
theorem isPositiveEq_of_eqH_eq_zero {p : Parameters} (hp : p.IsPositive)
    (hH1 : p.ξ₁ < p.ξ₃) {N : ℝ} (hN : 0 < N) (hH : eqH p N = 0) :
    IsPositiveEq p ![eqWStar p N, eqGStar p N, eqSStar p N] := by
  have hsum : eqWStar p N + eqGStar p N + eqSStar p N = N := by
    have h := hH; rw [eqH_def] at h; linarith
  have ⟨hlin, hs_eq, hg_eq⟩ := eqWStar_eqSStar_identities hp hH1 hN
  have hden : 1 + N ≠ 0 := by linarith
  let e : Fin 3 → ℝ := ![eqWStar p N, eqGStar p N, eqSStar p N]
  have he0 : e 0 = eqWStar p N := rfl
  have he1 : e 1 = eqGStar p N := rfl
  have he2 : e 2 = eqSStar p N := rfl
  rw [isPositiveEq_iff]
  refine ⟨?_, eqWStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN, eqGStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN,
    eqSStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN⟩
  rw [isEquilibrium_iff_coords]
  simp only [sitOdeField_zero, sitOdeField_one, sitOdeField_two]
  change ((p.a * e 0 + p.r * e 2) / (1 + e 0 + e 1 + e 2) - p.ξ₁ * (e 0 + e 1 + e 2)) * e 0 = 0 ∧
    p.b * e 0 / (1 + e 0) - p.ξ₂ * (e 0 + e 1 + e 2) * e 1 = 0 ∧
    p.c * e 0 / (1 + e 0) +
      ((p.r * e 2 + p.a * e 0) / (1 + e 0 + e 1 + e 2) - p.ξ₃ * (e 0 + e 1 + e 2)) * e 2 = 0
  rw [he0, he1, he2]
  have hfrac_N : (p.a * eqWStar p N + p.r * eqSStar p N) /
      (1 + eqWStar p N + eqGStar p N + eqSStar p N) = p.ξ₁ * N := by
    rw [show 1 + eqWStar p N + eqGStar p N + eqSStar p N = 1 + N by linarith, hlin,
      div_eq_iff hden]
    ring
  refine ⟨by rw [hfrac_N, hsum, sub_self, zero_mul], by rw [hsum]; exact hg_eq, ?_⟩
  rw [show p.r * eqSStar p N + p.a * eqWStar p N = p.a * eqWStar p N + p.r * eqSStar p N by ring,
    hfrac_N, hsum]
  convert hs_eq using 1; ring

private lemma positiveEq_coords_eq {p : Parameters} (hp : p.IsPositive)
    {e : Fin 3 → ℝ} (he : IsPositiveEq p e) :
    let N := e 0 + e 1 + e 2
    e 0 = eqWStar p N ∧ e 1 = eqGStar p N ∧ e 2 = eqSStar p N := by
  have ha := hp.a_pos; have hc := hp.c_pos
  have hr := hp.r_pos; have hξ₁ := hp.ξ₁_pos; have hξ₂ := hp.ξ₂_pos
  have hH1 : p.ξ₁ < p.ξ₃ := ξ₁_lt_ξ₃_of_isPositiveEq hp he
  obtain ⟨hN, hlin, h2, h1⟩ := positiveEq_balances he
  have he_pos := (isPositiveEq_iff p e).mp he
  set N : ℝ := e 0 + e 1 + e 2
  have hw : 0 < e 0 := he_pos.2.1
  have hdenw : 0 < 1 + e 0 := by linarith only [hw]
  have h2' : p.c * e 0 + (p.ξ₁ - p.ξ₃) * N * e 2 * (1 + e 0) = 0 := by
    simpa [div_mul_cancel₀ _ hdenw.ne', add_mul, zero_mul] using congrArg (· * (1 + e 0)) h2
  set Δ := p.ξ₃ - p.ξ₁
  set P := p.ξ₁ * N * (N + 1)
  set A := p.a * Δ * N
  set B := p.c * p.r + Δ * N * (p.a - P)
  set C := -(Δ * P * N)
  have hΔ : 0 < Δ := sub_pos.mpr hH1
  have hP : 0 < P := mul_pos (mul_pos hξ₁ hN) (by linarith only [hN])
  have hA : 0 < A := by positivity
  have hC : C < 0 := neg_lt_zero.mpr (by positivity)
  have hquad : A * e 0 ^ 2 + B * e 0 + C = 0 := by
    have hsub : p.r * e 2 = P - p.a * e 0 := by dsimp [P]; linarith only [hlin]
    have hmul : p.c * p.r * e 0 - Δ * N * (p.r * e 2) * (1 + e 0) = 0 := by
      dsimp [Δ]; linear_combination p.r * h2'
    rw [hsub] at hmul
    have hid : A * e 0 ^ 2 + B * e 0 + C =
        p.c * p.r * e 0 - Δ * N * (P - p.a * e 0) * (1 + e 0) := by dsimp [A, B, C]; ring
    rw [hid]; exact hmul
  have hpos_lin : 0 < 2 * A * e 0 + B := by
    have heq : (2 * A * e 0 + B) * e 0 = A * e 0 ^ 2 - C := by linear_combination hquad
    have hprod : 0 < (2 * A * e 0 + B) * e 0 := by
      rw [heq]; linarith only [mul_pos hA (sq_pos_of_pos hw), hC]
    exact (mul_pos_iff_of_pos_right hw).mp hprod
  have hsqrt_eq : 2 * A * e 0 + B = Real.sqrt (eqAlpha p N) := by
    have hα_id : eqAlpha p N = B ^ 2 - 4 * A * C := by
      dsimp [A, B, C, P, Δ]; rw [eqAlpha_def]; ring
    have hsq_eq : (2 * A * e 0 + B) ^ 2 = B ^ 2 - 4 * A * C := by
      have hcalc : (2 * A * e 0 + B) ^ 2 - (B ^ 2 - 4 * A * C) =
          4 * A * (A * e 0 ^ 2 + B * e 0 + C) := by ring
      rw [hquad, mul_zero] at hcalc
      exact sub_eq_zero.mp hcalc
    rw [hα_id, ← hsq_eq, Real.sqrt_sq hpos_lin.le]
  have hΔ' : p.ξ₁ - p.ξ₃ ≠ 0 := sub_ne_zero.mpr hH1.ne
  have he0 : e 0 = eqWStar p N := by
    have hden0 : 2 * p.a * (p.ξ₁ - p.ξ₃) * N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') hΔ') hN.ne'
    rw [eqWStar_def, eq_div_iff hden0]
    have hnum : e 0 * (2 * p.a * (p.ξ₁ - p.ξ₃) * N) = -(2 * A * e 0) := by dsimp [A, Δ]; ring
    have hrhs : (p.ξ₁ - p.ξ₃) * N * (p.ξ₁ * N * (N + 1) - p.a) + p.c * p.r -
        Real.sqrt (eqAlpha p N) = B - Real.sqrt (eqAlpha p N) := by dsimp [B, P, Δ]; ring
    rw [hnum, hrhs, ← hsqrt_eq]; ring
  have he2 : e 2 = eqSStar p N := by
    have hden2 : 2 * (p.ξ₁ - p.ξ₃) * N * p.r ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΔ') hN.ne') hr.ne'
    rw [eqSStar_def, eq_div_iff hden2]
    have hr_eq : p.r * e 2 = P - p.a * e 0 := by dsimp [P]; linarith only [hlin]
    have hnum : e 2 * (2 * (p.ξ₁ - p.ξ₃) * N * p.r) = -2 * Δ * N * P + 2 * A * e 0 := by
      calc e 2 * (2 * (p.ξ₁ - p.ξ₃) * N * p.r)
          = -2 * Δ * N * (p.r * e 2) := by dsimp [Δ]; ring
        _ = -2 * Δ * N * (P - p.a * e 0) := by rw [hr_eq]
        _ = -2 * Δ * N * P + 2 * A * e 0 := by dsimp [A]; ring
    have hrhs : (p.ξ₁ - p.ξ₃) * N * (p.a + p.ξ₁ * N * (N + 1)) - p.c * p.r +
        Real.sqrt (eqAlpha p N) = -2 * Δ * N * P - B + Real.sqrt (eqAlpha p N) := by
      dsimp [B, P, Δ]; ring
    rw [hnum, hrhs, ← hsqrt_eq]; ring
  have he1 : e 1 = eqGStar p N := by
    rw [eqGStar_eq_mul_eqSStar hp hH1.ne hN.ne', ← he2]
    have hfrac : e 0 / (1 + e 0) = (p.ξ₃ - p.ξ₁) * N * e 2 / p.c := by
      rw [div_eq_div_iff hdenw.ne' hc.ne']; linear_combination h2'
    have h1' : p.b * (e 0 / (1 + e 0)) = p.ξ₂ * N * e 1 := by
      rw [← mul_div_assoc]; exact h1
    rw [hfrac, ← mul_div_assoc, div_eq_iff hc.ne'] at h1'
    have hred : p.b * (p.ξ₃ - p.ξ₁) * e 2 = p.c * p.ξ₂ * e 1 := by
      apply mul_right_cancel₀ hN.ne'
      have hL : p.b * (p.ξ₃ - p.ξ₁) * e 2 * N = p.b * ((p.ξ₃ - p.ξ₁) * N * e 2) := by ring
      have hR : p.c * p.ξ₂ * e 1 * N = p.ξ₂ * N * e 1 * p.c := by ring
      rw [hL, hR]; exact h1'
    have hden_g : p.c * p.ξ₂ ≠ 0 := mul_ne_zero hc.ne' hξ₂.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hden_g]
    linear_combination -hred
  exact ⟨he0, he1, he2⟩

/-- Algebraic equivalence between `IsPositiveEq p e` and eq. (3.3) of the source paper. -/
theorem isPositiveEq_iff_eq33 {p : Parameters} (hp : p.IsPositive) (e : Fin 3 → ℝ) :
    IsPositiveEq p e ↔
      let N := e 0 + e 1 + e 2
      p.ξ₁ < p.ξ₃ ∧ 0 < N ∧ 0 ≤ eqAlpha p N ∧
        e 0 = eqWStar p N ∧ e 1 = eqGStar p N ∧ e 2 = eqSStar p N ∧
        0 < eqWStar p N ∧ 0 < eqGStar p N ∧ 0 < eqSStar p N ∧ eqH p N = 0 := by
  refine ⟨fun he ↦ ?_, fun ⟨hH1, hN, _, hw, hg, hs, _, _, _, hH⟩ ↦ ?_⟩
  · have hH1 := ξ₁_lt_ξ₃_of_isPositiveEq hp he
    have he_pos := (isPositiveEq_iff p e).mp he
    have hN : 0 < e 0 + e 1 + e 2 := by linarith [he_pos.2.1, he_pos.2.2.1, he_pos.2.2.2]
    obtain ⟨he0, he1, he2⟩ := positiveEq_coords_eq hp he
    exact ⟨hH1, hN, (eqAlpha_pos_of_ξ₁_lt_ξ₃ hp hH1 hN).le, he0, he1, he2,
      eqWStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN, eqGStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN,
      eqSStar_pos_of_ξ₁_lt_ξ₃ hp hH1 hN, by rw [eqH_def, ← he0, ← he1, ← he2]; ring⟩
  · have he_eq : ![eqWStar p (e 0 + e 1 + e 2), eqGStar p (e 0 + e 1 + e 2),
        eqSStar p (e 0 + e 1 + e 2)] = e := by
      ext i; fin_cases i
      · exact hw.symm
      · exact hg.symm
      · exact hs.symm
    exact he_eq ▸ isPositiveEq_of_eqH_eq_zero hp hH1 hN hH

/-- Continuity of `eqH p` on `(0, ∞)` under `p.IsPositive` and `(H1)`. -/
theorem continuousOn_eqH {p : Parameters} (hp : p.IsPositive) (hH1 : p.ξ₁ < p.ξ₃) :
    ContinuousOn (eqH p) (Ioi 0) := by
  have hα : Continuous (eqAlpha p) := by
    have heq : eqAlpha p = fun N ↦
        ((p.ξ₃ - p.ξ₁) * N * (p.a + p.ξ₁ * N * (N + 1)) + p.c * p.r) ^ 2 +
          4 * p.c * p.ξ₁ * (p.ξ₁ - p.ξ₃) * (N + 1) * N ^ 2 * p.r :=
      funext (eqAlpha_def p)
    rw [heq]; fun_prop
  have hsqrt : Continuous (fun N ↦ Real.sqrt (eqAlpha p N)) := Real.continuous_sqrt.comp hα
  have hw : ContinuousOn (eqWStar p) (Ioi 0) := by
    have heq : eqWStar p = fun N ↦
        ((p.ξ₁ - p.ξ₃) * N * (p.ξ₁ * N * (N + 1) - p.a) + p.c * p.r - Real.sqrt (eqAlpha p N)) /
          (2 * p.a * (p.ξ₁ - p.ξ₃) * N) := funext (eqWStar_def p)
    rw [heq]
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun N hN ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp.a_pos.ne')
        (sub_ne_zero.mpr hH1.ne)) hN.ne'
  have hg : ContinuousOn (eqGStar p) (Ioi 0) := by
    have heq : eqGStar p = fun N ↦
        (p.b * (p.c * p.r - (p.ξ₁ - p.ξ₃) * N * (p.a + p.ξ₁ * N * (N + 1))) -
            p.b * Real.sqrt (eqAlpha p N)) / (2 * p.c * p.ξ₂ * N * p.r) := funext (eqGStar_def p)
    rw [heq]
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun N hN ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp.c_pos.ne')
        hp.ξ₂_pos.ne') hN.ne') hp.r_pos.ne'
  have hs : ContinuousOn (eqSStar p) (Ioi 0) := by
    have heq : eqSStar p = fun N ↦
        ((p.ξ₁ - p.ξ₃) * N * (p.a + p.ξ₁ * N * (N + 1)) - p.c * p.r + Real.sqrt (eqAlpha p N)) /
          (2 * (p.ξ₁ - p.ξ₃) * N * p.r) := funext (eqSStar_def p)
    rw [heq]
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun N hN ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hH1.ne))
        hN.ne') hp.r_pos.ne'
  have hHeq : eqH p = fun N ↦ N - (eqWStar p N + eqGStar p N + eqSStar p N) := funext (eqH_def p)
  rw [hHeq]
  exact continuousOn_id.sub ((hw.add hg).add hs)

end Equilibria

section CounterexamplesAndWitnesses

/-- Erratum counterexample (non-attractivity of `w ≤ a / ξ₁`): positive equilibrium `w^* = 2 > 1`
gives a constant DDE solution outside `paperOmega`. -/
theorem paperOmega_not_attracting_w :
    let p : Parameters := ⟨1, 6, 6, 18, 1, 1, 2⟩
    let e : Fin 3 → ℝ := ![2, 1, 1]
    p.IsPositive ∧ IsPositiveEq p e ∧ (∀ τ : ℝ, IsSitDdeSol p τ (fun _ ↦ e)) ∧
      e ∉ paperOmega p ∧ p.a / p.ξ₁ < Filter.limsup (fun t ↦ (fun _ : ℝ ↦ e) t 0) atTop := by
  intro p e
  have hp : p.IsPositive := by rw [Parameters.isPositive_iff]; norm_num [p]
  have he : IsPositiveEq p e := by
    rw [isPositiveEq_iff, isEquilibrium_iff_coords]
    refine ⟨⟨?_, ?_, ?_⟩, by norm_num [e], by norm_num [e], by norm_num [e]⟩ <;>
    · simp only [sitOdeField_zero, sitOdeField_one, sitOdeField_two]; norm_num [p, e]
  have hlim : p.a / p.ξ₁ < Filter.limsup (fun t ↦ (fun _ : ℝ ↦ e) t 0) atTop := by
    change p.a / p.ξ₁ < Filter.limsup (fun _ : ℝ ↦ (2 : ℝ)) atTop
    rw [Filter.limsup_const]; norm_num [p]
  exact ⟨hp, he, fun τ ↦ (isEquilibrium_iff_const_dde p τ e).mpr he.1,
    fun hmem ↦ by rw [mem_paperOmega] at hmem; have hle := hmem.1.2; norm_num [p, e] at hle,
    hlim⟩

/-- Erratum counterexample (non-attractivity of the paper's `s` bound): positive equilibrium
`s^* = 2 > (1 + √5) / 2` lies outside `paperOmega`. -/
theorem paperOmega_not_attracting_s :
    let p : Parameters := ⟨67 / 4, 8, 1, 1, 15 / 16, 1, 1⟩
    let e : Fin 3 → ℝ := ![1, 1, 2]
    p.IsPositive ∧ IsPositiveEq p e ∧ (∀ τ : ℝ, IsSitDdeSol p τ (fun _ ↦ e)) ∧
      e ∉ paperOmega p ∧
      (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) <
        Filter.limsup (fun t ↦ (fun _ : ℝ ↦ e) t 2) atTop := by
  intro p e
  have hp : p.IsPositive := by rw [Parameters.isPositive_iff]; norm_num [p]
  have he : IsPositiveEq p e := by
    rw [isPositiveEq_iff, isEquilibrium_iff_coords]
    refine ⟨⟨?_, ?_, ?_⟩, by norm_num [e], by norm_num [e], by norm_num [e]⟩ <;>
    · simp only [sitOdeField_zero, sitOdeField_one, sitOdeField_two]; norm_num [p, e]
  have hlt : (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) < 2 := by
    have hsq : Real.sqrt ((1 : ℝ) ^ 2 + 4 * 1 * 1) < (3 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    change (1 + Real.sqrt ((1 : ℝ) ^ 2 + 4 * 1 * 1)) / (2 * 1) < 2
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 * 1)]; linarith
  have hlim : (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) <
      Filter.limsup (fun t ↦ (fun _ : ℝ ↦ e) t 2) atTop := by
    change _ < Filter.limsup (fun _ : ℝ ↦ (2 : ℝ)) atTop
    rw [Filter.limsup_const]; exact hlt
  have hnot : e ∉ paperOmega p := fun hmem ↦ by
    rw [mem_paperOmega] at hmem
    have hle := hmem.2.2.2
    have he2 : e 2 = 2 := rfl
    linarith
  exact ⟨hp, he, fun τ ↦ (isEquilibrium_iff_const_dde p τ e).mpr he.1, hnot, hlim⟩

/-- Concrete rational parameters admitting the positive equilibrium `(1, 1, 1)`. -/
def hopfWitnessParameters : Parameters := ⟨6, 6, 3 / 2, 6, 1, 1, 5 / 4⟩

lemma hopfWitnessParameters_def :
    hopfWitnessParameters = (⟨6, 6, 3 / 2, 6, 1, 1, 5 / 4⟩ : Parameters) := by rfl

/-- Explicit positive equilibrium `E^* = (1, 1, 1)` for `hopfWitnessParameters`. -/
def hopfWitnessEq : Fin 3 → ℝ := ![1, 1, 1]

lemma hopfWitnessEq_def : hopfWitnessEq = (![1, 1, 1] : Fin 3 → ℝ) := by rfl

/-- `hopfWitnessParameters` satisfies strict parameter positivity and `(H1)`. -/
lemma hopfWitnessParameters_isPositive_and_H1 :
    hopfWitnessParameters.IsPositive ∧ hopfWitnessParameters.ξ₁ < hopfWitnessParameters.ξ₃ := by
  rw [Parameters.isPositive_iff, hopfWitnessParameters_def]; norm_num

/-- `hopfWitnessEq` is a strictly positive equilibrium of `hopfWitnessParameters`. -/
theorem hopfWitnessEq_isPositiveEq : IsPositiveEq hopfWitnessParameters hopfWitnessEq := by
  rw [isPositiveEq_iff, isEquilibrium_iff_coords, hopfWitnessParameters_def, hopfWitnessEq_def]
  refine ⟨⟨?_, ?_, ?_⟩, by norm_num, by norm_num, by norm_num⟩ <;>
  · simp only [sitOdeField_zero, sitOdeField_one, sitOdeField_two]; norm_num

/-- `hopfWitnessEq` lies inside both `repairedOmega hopfWitnessParameters` and
`paperOmega hopfWitnessParameters`. -/
theorem hopfWitnessEq_mem_boxes :
    hopfWitnessEq ∈ repairedOmega hopfWitnessParameters ∧
      hopfWitnessEq ∈ paperOmega hopfWitnessParameters := by
  have har : hopfWitnessParameters.a = hopfWitnessParameters.r := by
    rw [hopfWitnessParameters_def]
  suffices hmem : hopfWitnessEq ∈ paperOmega hopfWitnessParameters by
    rwa [repairedOmega_eq_paperOmega_of_a_eq_r har, and_self]
  rw [mem_paperOmega]
  refine ⟨by norm_num [hopfWitnessParameters_def, hopfWitnessEq_def],
    ⟨by norm_num [hopfWitnessEq_def], by
      rw [hopfWitnessParameters_def, hopfWitnessEq_def]
      exact (Real.le_sqrt' (by norm_num)).mpr (by norm_num)⟩,
    ⟨by norm_num [hopfWitnessEq_def], ?_⟩⟩
  rw [hopfWitnessParameters_def, hopfWitnessEq_def]
  change (1 : ℝ) ≤ (6 + Real.sqrt ((6 : ℝ) ^ 2 + 4 * (5 / 4) * (3 / 2))) / (2 * (5 / 4))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (5 / 4))]
  linarith [Real.sqrt_nonneg ((6 : ℝ) ^ 2 + 4 * (5 / 4) * (3 / 2))]

/-- Parameters from the Section 6 Example of the source paper. -/
def exampleParameters : Parameters := ⟨18, 35, 19 / 100, 99 / 100, 1 / 50, 3 / 2, 1 / 10⟩

lemma exampleParameters_def :
    exampleParameters = (⟨18, 35, 19 / 100, 99 / 100, 1 / 50, 3 / 2, 1 / 10⟩ : Parameters) := by
  rfl

/-- `exampleParameters` satisfies strict parameter positivity and `(H1)`. -/
lemma exampleParameters_isPositive_and_H1 :
    exampleParameters.IsPositive ∧ exampleParameters.ξ₁ < exampleParameters.ξ₃ := by
  rw [Parameters.isPositive_iff, exampleParameters_def]; norm_num

private lemma exampleParameters_eqH_linear {N : ℝ} (hN : N ≠ 0) :
    eqH exampleParameters N =
      N - ((18 * (1 / 10 - 1 / 50) * N * ((1 / 50) * N * (N + 1) - 18) -
            18 * (19 / 100) * (99 / 100)) / (36 * 18 * (1 / 10 - 1 / 50) * N) +
          (35 * ((19 / 100) * (99 / 100) +
              (1 / 10 - 1 / 50) * N * (18 + (1 / 50) * N * (N + 1)))) /
            (2 * (19 / 100) * (3 / 2) * N * (99 / 100)) +
          ((1 / 10 - 1 / 50) * N * (18 + (1 / 50) * N * (N + 1)) + (19 / 100) * (99 / 100)) /
            (2 * (1 / 10 - 1 / 50) * N * (99 / 100))) -
        (1 / (36 * (1 / 10 - 1 / 50) * N) -
            35 / (2 * (19 / 100) * (3 / 2) * N * (99 / 100)) -
            1 / (2 * (1 / 10 - 1 / 50) * N * (99 / 100))) *
          Real.sqrt (eqAlpha exampleParameters N) := by
  simp only [eqH_def, eqWStar_def, eqGStar_def, eqSStar_def, exampleParameters_def]
  field_simp [hN]; ring

/-- At `N = 898.9`, `eqH exampleParameters (8989 / 10)` is strictly positive. -/
theorem exampleParameters_eqH_pos_at_lower : 0 < eqH exampleParameters (8989 / 10) := by
  have hsq : (1164715 : ℝ) < Real.sqrt (eqAlpha exampleParameters (8989 / 10)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1164715), Real.sqrt_lt_sqrt_iff (by norm_num)]
    norm_num [eqAlpha_def, exampleParameters_def]
  have heq := exampleParameters_eqH_linear (N := 8989 / 10) (by norm_num)
  norm_num at heq
  linarith [heq, hsq]

/-- At `N = 899`, `eqH exampleParameters 899` is strictly negative. -/
theorem exampleParameters_eqH_neg_at_upper : eqH exampleParameters 899 < 0 := by
  have hsq : Real.sqrt (eqAlpha exampleParameters 899) < (1165104 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [eqAlpha_def, exampleParameters_def]
  have heq := exampleParameters_eqH_linear (N := 899) (by norm_num)
  norm_num at heq
  linarith [heq, hsq]

/-- Rigorous existence of the positive equilibrium `E^*` for the Section 6 Example parameters,
with total population `N^* ∈ (898.9, 899.0)` bracketing `898.972`. -/
theorem exists_exampleParameters_isPositiveEq :
    ∃ e : Fin 3 → ℝ, IsPositiveEq exampleParameters e ∧
      e 0 + e 1 + e 2 ∈ Ioo (8989 / 10 : ℝ) 899 := by
  have ⟨hp, hH1⟩ := exampleParameters_isPositive_and_H1
  have hcont : ContinuousOn (eqH exampleParameters) (Icc (8989 / 10 : ℝ) 899) :=
    (continuousOn_eqH hp hH1).mono fun N hN ↦ lt_of_lt_of_le (by norm_num) hN.1
  obtain ⟨N, hN_mem, hHN⟩ := intermediate_value_Ioo' (by norm_num : (8989 / 10 : ℝ) ≤ 899) hcont
    ⟨exampleParameters_eqH_neg_at_upper, exampleParameters_eqH_pos_at_lower⟩
  refine ⟨![eqWStar exampleParameters N, eqGStar exampleParameters N, eqSStar exampleParameters N],
    isPositiveEq_of_eqH_eq_zero hp hH1 (lt_trans (by norm_num) hN_mem.1) hHN, ?_⟩
  have hsum : eqWStar exampleParameters N + eqGStar exampleParameters N +
      eqSStar exampleParameters N = N := by
    have h := hHN; rw [eqH_def] at h; linarith
  have heq : (![eqWStar exampleParameters N, eqGStar exampleParameters N,
      eqSStar exampleParameters N] : Fin 3 → ℝ) 0 +
      (![eqWStar exampleParameters N, eqGStar exampleParameters N,
        eqSStar exampleParameters N] : Fin 3 → ℝ) 1 +
      (![eqWStar exampleParameters N, eqGStar exampleParameters N,
        eqSStar exampleParameters N] : Fin 3 → ℝ) 2 = N := hsum
  rwa [heq]

end CounterexamplesAndWitnesses

end

end Papers.arxiv_2509_17519
