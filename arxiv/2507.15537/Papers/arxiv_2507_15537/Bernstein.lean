module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Sünderhauf, Zalán Németh, Adnaan
   Walayat, Andrew Patterson, Bjorn K. Berntson, "Matrix inversion polynomials for the quantum
   singular value transformation", arXiv:2507.15537, https://arxiv.org/abs/2507.15537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2507_15537.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bernstein's Extremal Polynomials, Recurrence, and Equioscillation

Core definitions, algebraic identities, three-term recurrence, degree/monicity analysis, and
trigonometric equioscillation for Bernstein's weighted Chebyshev extremal polynomials from
Appendix A of Sünderhauf, Németh, Walayat, Patterson, and Berntson, *Matrix inversion polynomials
for the quantum singular value transformation* (`arXiv:2507.15537`).

## Main definitions

* `Papers.arxiv_2507_15537.BernsteinPair`: the Joukowsky relation between a pole
  `α ∈ (ℝ \ [-1, 1]) ∪ {∞}` and `β ∈ (-1, 1)`.
* `Papers.arxiv_2507_15537.bernsteinWeight`: the weight `w(x) = ∏_{j=1}^N (1 - x / α_j)`.
* `Papers.arxiv_2507_15537.vPlus`, `Papers.arxiv_2507_15537.vMinus`,
  `Papers.arxiv_2507_15537.omegaPlus`, `Papers.arxiv_2507_15537.omegaMinus`,
  `Papers.arxiv_2507_15537.bernsteinR`, `Papers.arxiv_2507_15537.bernsteinL`,
  `Papers.arxiv_2507_15537.bernsteinLAlt`: the analytic objects in Theorem 2 and Remark.
* `Papers.arxiv_2507_15537.bernsteinLPoly`: the Chebyshev-basis polynomial realization of `L_n`.

## Main results

* `Papers.arxiv_2507_15537.bernsteinL_eq_alt`: Remark (`eq:Pmalt`, `main.tex:420–426`).
* `Papers.arxiv_2507_15537.bernsteinL_recurrence` and
  `Papers.arxiv_2507_15537.bernsteinLPoly_recurrence`: Proposition A.2 (`prop:recurrence`).
* `Papers.arxiv_2507_15537.bernsteinL_eq_eval_bernsteinLPoly`: agreement of the complex
  analytic formula (Eq. (24)) with `bernsteinLPoly` on `[-1, 1]` for even `N`.
* `Papers.arxiv_2507_15537.bernsteinLPoly_monic_and_natDegree`: monicity and degree `n` under
  the sharp condition `1 ≤ n` and `2n > deg w`.
* `Papers.arxiv_2507_15537.bernstein_exists_equiosc_nodes` and
  `Papers.arxiv_2507_15537.bernstein_supNorm_eq`: equioscillation at `n + 1` nodes and exact
  weighted uniform norm `R_n`.
-/

public section

namespace Papers.arxiv_2507_15537

open Polynomial

/-- Relation between a pole `α ∈ (ℝ \ [-1, 1]) ∪ {∞}` and its Joukowsky parameter `β`:
either `α = ⊤` (`∞`) with `β = 0`, or `α = r ∈ ℝ \ [-1, 1]` with `|β| ≤ 1` and
`r = (β + β⁻¹) / 2` (`main.tex`, Appendix A, Theorem 2, `eq:bernstein w`, `eq:alphatobeta`). -/
@[expose] def BernsteinPair (α : WithTop ℝ) (β : ℝ) : Prop :=
  match α with
  | ⊤ => β = 0
  | (r : ℝ) => r ∉ Set.Icc (-1) 1 ∧ |β| ≤ 1 ∧ r = (β + β⁻¹) / 2

/-- Single factor `1 - x / α` in the weight polynomial `w(x)`, with `1 - x / ∞ = 1`
(`main.tex`, Appendix A, `eq:bernstein w`). -/
@[expose] noncomputable def bernsteinWeightFactor (α : WithTop ℝ) (x : ℝ) : ℝ :=
  match α with
  | ⊤ => 1
  | (r : ℝ) => 1 - x / r

/-- The weight polynomial `w(x) := ∏_{j=1}^N (1 - x / α_j)` (`main.tex`, Appendix A,
`eq:bernstein w`). -/
@[expose] noncomputable def bernsteinWeight {N : ℕ} (α : Fin N → WithTop ℝ) (x : ℝ) : ℝ :=
  ∏ j : Fin N, bernsteinWeightFactor (α j) x

/-- `v_+(x) := x + √(x² - 1)` using the principal complex square root
(`main.tex`, Appendix A, Theorem 2). -/
@[expose] noncomputable def vPlus (x : ℝ) : ℂ :=
  (x : ℂ) + (((x : ℂ) ^ 2 - 1) ^ (2⁻¹ : ℂ))

/-- `v_-(x) := x - √(x² - 1)` using the principal complex square root
(`main.tex`, Appendix A, Theorem 2). -/
@[expose] noncomputable def vMinus (x : ℝ) : ℂ :=
  (x : ℂ) - (((x : ℂ) ^ 2 - 1) ^ (2⁻¹ : ℂ))

/-- `Ω_+(x) := ∏_{j=1}^N √(v_+(x) - β_j)` (`main.tex`, Appendix A, Theorem 2). -/
@[expose] noncomputable def omegaPlus {N : ℕ} (β : Fin N → ℝ) (x : ℝ) : ℂ :=
  ∏ j : Fin N, (vPlus x - (β j : ℂ)) ^ (2⁻¹ : ℂ)

/-- `Ω_-(x) := ∏_{j=1}^N √(v_-(x) - β_j)` (`main.tex`, Appendix A, Theorem 2). -/
@[expose] noncomputable def omegaMinus {N : ℕ} (β : Fin N → ℝ) (x : ℝ) : ℂ :=
  ∏ j : Fin N, (vMinus x - (β j : ℂ)) ^ (2⁻¹ : ℂ)

/-- The optimal weighted uniform norm `R_n := 2^{-(n-1)} ∏_{j=1}^N √(1 + β_j²)`
(`main.tex`, Appendix A, `eq:Lm`). -/
@[expose] noncomputable def bernsteinR {N : ℕ} (β : Fin N → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ) + 1) * ∏ j : Fin N, Real.sqrt (1 + (β j) ^ 2)

/-- Analytic formula for Bernstein's extremal function `L_n(x)` on `[-1, 1]`
(`main.tex`, Appendix A, `eq:bernstein L`). -/
@[expose] noncomputable def bernsteinL {N : ℕ} (α : Fin N → WithTop ℝ) (β : Fin N → ℝ)
    (n : ℕ) (x : ℝ) : ℂ :=
  ((bernsteinR β n : ℂ) / 2) *
    (vPlus x ^ ((n : ℤ) - N) * (omegaPlus β x / omegaMinus β x) +
     vMinus x ^ ((n : ℤ) - N) * (omegaMinus β x / omegaPlus β x)) *
    (Real.sqrt (bernsteinWeight α x) : ℂ)

/-- Asymmetric form of `L_n(x)` from Privalov (2007), cited in Remark (`main.tex`, `eq:Pmalt`). -/
@[expose] noncomputable def bernsteinLAlt {N : ℕ} (α : Fin N → WithTop ℝ) (β : Fin N → ℝ)
    (n : ℕ) (x : ℝ) : ℂ :=
  ((bernsteinR β n : ℂ) / 2) *
    (vPlus x ^ ((n : ℤ) - N) * (omegaPlus β x / omegaMinus β x) +
     vPlus x ^ ((N : ℤ) - n) * (omegaMinus β x / omegaPlus β x)) *
    (Real.sqrt (bernsteinWeight α x) : ℂ)

/-- Auxiliary monic polynomial `∏_{j=1}^N (X - β_j)` whose coefficients govern the Chebyshev
expansion of `L_n`. -/
@[expose] noncomputable def bernsteinAuxPoly {N : ℕ} (β : Fin N → ℝ) : ℝ[X] :=
  ∏ j : Fin N, (X - C (β j))

/-- Explicit polynomial representation of Bernstein's polynomial `L_n` in the Chebyshev basis. -/
@[expose] noncomputable def bernsteinLPoly {N : ℕ} (β : Fin N → ℝ) (n : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ (-(n : ℤ) + 1)) *
    ∑ k ∈ Finset.range (N + 1),
      C ((bernsteinAuxPoly β).coeff k) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - N + k)

/-- The monic degree-`n` polynomial `∑_{j=0}^{n-1} c_j X^j + X^n` determined by lower
coefficients `c : Fin n → ℝ` (`main.tex`, Appendix A, Theorem 2). -/
@[expose] noncomputable def monicPolyOfCoeffs {n : ℕ} (c : Fin n → ℝ) : ℝ[X] :=
  (∑ j : Fin n, C (c j) * X ^ j.val) + X ^ n

/-! ### Basic semantic API for Bernstein objects -/

/-- `BernsteinPair ⊤ β` holds iff `β = 0`. -/
@[simp]
theorem bernsteinPair_top_iff {β : ℝ} : BernsteinPair ⊤ β ↔ β = 0 :=
  Iff.rfl

/-- `BernsteinPair (r : ℝ) β` characterization. -/
theorem bernsteinPair_coe_iff {r β : ℝ} :
    BernsteinPair (r : WithTop ℝ) β ↔
      r ∉ Set.Icc (-1) 1 ∧ |β| ≤ 1 ∧ r = (β + β⁻¹) / 2 :=
  Iff.rfl

/-- Weight factor at `⊤` (`∞`) equals `1`. -/
@[simp]
theorem bernsteinWeightFactor_top (x : ℝ) : bernsteinWeightFactor ⊤ x = 1 := by
  unfold bernsteinWeightFactor
  rfl

/-- Weight factor at a finite pole `r : ℝ` equals `1 - x / r`. -/
@[simp]
theorem bernsteinWeightFactor_coe (r x : ℝ) :
    bernsteinWeightFactor (r : WithTop ℝ) x = 1 - x / r := by
  unfold bernsteinWeightFactor
  rfl

/-- `bernsteinWeight` for `N = 2` written out as a product of two factors. -/
theorem bernsteinWeight_fin_two (α : Fin 2 → WithTop ℝ) (x : ℝ) :
    bernsteinWeight α x = bernsteinWeightFactor (α 0) x * bernsteinWeightFactor (α 1) x := by
  simp [bernsteinWeight, Fin.prod_univ_two]

/-- `bernsteinR` for `1 ≤ n` in the `1 / 2^(n-1)` form. -/
theorem bernsteinR_eq_div_pow {N n : ℕ} (β : Fin N → ℝ) (hn : 1 ≤ n) :
    bernsteinR β n = (1 / (2 : ℝ) ^ (n - 1)) * ∏ j : Fin N, Real.sqrt (1 + (β j) ^ 2) := by
  unfold bernsteinR
  have hexp : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, one_div]

/-- `bernsteinR` satisfies `R_{n+1} = (1 / 2) R_n` for all `n : ℕ`. -/
theorem bernsteinR_succ {N : ℕ} (β : Fin N → ℝ) (n : ℕ) :
    bernsteinR β (n + 1) = (1 / 2) * bernsteinR β n := by
  unfold bernsteinR
  have hexp : -((n + 1 : ℕ) : ℤ) + 1 = (-(n : ℤ) + 1) + (-1) := by omega
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
  ring

/-- `bernsteinR` is strictly positive for all `β` and `n`. -/
theorem bernsteinR_pos {N : ℕ} (β : Fin N → ℝ) (n : ℕ) : 0 < bernsteinR β n := by
  unfold bernsteinR
  apply mul_pos
  · exact zpow_pos (by norm_num : (0 : ℝ) < 2) _
  · exact Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (by positivity)

/-- `bernsteinR` for `N = 2` written out explicitly. -/
theorem bernsteinR_fin_two (β : Fin 2 → ℝ) (n : ℕ) :
    bernsteinR β n =
      (2 : ℝ) ^ (-(n : ℤ) + 1) * Real.sqrt (1 + (β 0) ^ 2) * Real.sqrt (1 + (β 1) ^ 2) := by
  simp only [bernsteinR, Fin.prod_univ_two, mul_assoc]

/-- Evaluation formula for `monicPolyOfCoeffs c`. -/
theorem eval_monicPolyOfCoeffs {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    (monicPolyOfCoeffs c).eval x = (∑ j : Fin n, c j * x ^ j.val) + x ^ n := by
  unfold monicPolyOfCoeffs
  simp [eval_finsetSum]

/-- `bernsteinAuxPoly` written as the finite product `∏ j, (X - C (β j))`. -/
theorem bernsteinAuxPoly_eq_prod {N : ℕ} (β : Fin N → ℝ) :
    bernsteinAuxPoly β = ∏ j : Fin N, (X - C (β j)) := by
  unfold bernsteinAuxPoly
  rfl

/-- Chebyshev-sum expansion of `bernsteinLPoly`. -/
theorem bernsteinLPoly_eq_sum {N : ℕ} (β : Fin N → ℝ) (n : ℕ) :
    bernsteinLPoly β n =
      C ((2 : ℝ) ^ (-(n : ℤ) + 1)) *
        ∑ k ∈ Finset.range (N + 1),
          C ((bernsteinAuxPoly β).coeff k) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - N + k) := by
  unfold bernsteinLPoly
  rfl

/-- `bernsteinLPoly` for `N = 2` with `β 1 = 0` simplifies to a two-term Chebyshev combination. -/
theorem bernsteinLPoly_fin_two_of_snd_zero (β : Fin 2 → ℝ) (hβ1 : β 1 = 0) (n : ℕ) :
    bernsteinLPoly β n =
      C ((2 : ℝ) ^ (-(n : ℤ) + 1)) *
        (Polynomial.Chebyshev.T ℝ n - C (β 0) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - 1)) := by
  have haux : bernsteinAuxPoly β = X ^ 2 - C (β 0) * X := by
    rw [bernsteinAuxPoly_eq_prod, Fin.prod_univ_two, hβ1, map_zero, sub_zero]
    ring
  have hc0 : (bernsteinAuxPoly β).coeff 0 = 0 := by rw [haux]; simp
  have hc1 : (bernsteinAuxPoly β).coeff 1 = -β 0 := by rw [haux]; simp
  have hc2 : (bernsteinAuxPoly β).coeff 2 = 1 := by rw [haux]; simp
  rw [bernsteinLPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hc0, hc1, hc2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero, map_zero, zero_mul,
    zero_add, map_neg, map_one, one_mul]
  have h1 : (n : ℤ) - 2 + 1 = (n : ℤ) - 1 := by omega
  have h2 : (n : ℤ) - 2 + 2 = (n : ℤ) := by omega
  rw [h1, h2]
  congr 1
  ring

/-- Any `BernsteinPair α β` satisfies `|β| < 1`. -/
theorem BernsteinPair.abs_lt_one {α : WithTop ℝ} {β : ℝ} (h : BernsteinPair α β) : |β| < 1 := by
  cases α with
  | top =>
    rw [bernsteinPair_top_iff] at h
    simp [h]
  | coe r =>
    obtain ⟨hr, hβle, hrβ⟩ := h
    rcases lt_or_eq_of_le hβle with hlt | heq
    · exact hlt
    · exfalso
      apply hr
      rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
      · simp [hrβ]
      · norm_num [hrβ]

/-- Any `BernsteinPair (r : ℝ) β` has `β ≠ 0` and `r ≠ 0`. -/
theorem BernsteinPair.ne_zero_of_coe {r β : ℝ} (h : BernsteinPair (r : WithTop ℝ) β) :
    β ≠ 0 ∧ r ≠ 0 := by
  obtain ⟨hr, _, hrβ⟩ := h
  have hβ : β ≠ 0 := by
    rintro rfl
    apply hr
    norm_num [hrβ]
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hr
    norm_num
  exact ⟨hβ, hr0⟩

/-- Fundamental algebraic identity `(1 + β²) * bernsteinWeightFactor α x = 1 - 2βx + β²`. -/
theorem BernsteinPair.one_add_sq_mul_weightFactor {α : WithTop ℝ} {β : ℝ}
    (h : BernsteinPair α β) (x : ℝ) :
    (1 + β ^ 2) * bernsteinWeightFactor α x = 1 - 2 * β * x + β ^ 2 := by
  cases α with
  | top =>
    rw [bernsteinPair_top_iff] at h
    simp [h]
  | coe r =>
    have ⟨hβ, _⟩ := h.ne_zero_of_coe
    obtain ⟨_, _, hrβ⟩ := h
    simp only [bernsteinWeightFactor_coe]
    have hr_eq : r = (1 + β ^ 2) / (2 * β) := by
      rw [hrβ]
      field_simp [hβ]
      ring
    rw [hr_eq]
    have h1 : 1 + β ^ 2 ≠ 0 := by positivity
    field_simp [h1, hβ]
    ring

/-- Each factor of `bernsteinWeight` is strictly positive on `[-1, 1]`. -/
theorem BernsteinPair.weightFactor_pos {α : WithTop ℝ} {β : ℝ}
    (h : BernsteinPair α β) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    0 < bernsteinWeightFactor α x := by
  have hβ : |β| < 1 := h.abs_lt_one
  have hquad : 0 < 1 - 2 * β * x + β ^ 2 := by
    have h1 : 1 - 2 * β * x + β ^ 2 = (x - β) ^ 2 + (1 - x ^ 2) := by ring
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hneq : x - β ≠ 0 ∨ 1 - x ^ 2 > 0 := by
      by_cases hx1 : x ^ 2 = 1
      · left
        rcases sq_eq_one_iff.mp hx1 with rfl | rfl
        · linarith [(abs_lt.mp hβ).2]
        · linarith [(abs_lt.mp hβ).1]
      · right
        linarith [lt_of_le_of_ne hxsq hx1]
    rcases hneq with hne | hpos
    · rw [h1]
      have : 0 < (x - β) ^ 2 := sq_pos_of_ne_zero hne
      linarith
    · rw [h1]
      nlinarith
  have hid := h.one_add_sq_mul_weightFactor x
  have hpos : 0 < 1 + β ^ 2 := by positivity
  nlinarith

/-- The weight polynomial `w(x)` is strictly positive on `[-1, 1]`. -/
theorem bernsteinWeight_pos {N : ℕ} {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j)) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    0 < bernsteinWeight α x :=
  Finset.prod_pos fun j _ ↦ (hαβ j).weightFactor_pos hx

/-- Continuity of `bernsteinWeight α`. -/
@[fun_prop]
theorem continuous_bernsteinWeight {N : ℕ} (α : Fin N → WithTop ℝ) :
    Continuous (bernsteinWeight α) := by
  unfold bernsteinWeight
  have hfac : ∀ j : Fin N, Continuous (fun x ↦ bernsteinWeightFactor (α j) x) := by
    intro j
    cases α j with
    | top =>
      simpa [bernsteinWeightFactor] using continuous_const
    | coe r =>
      simp only [bernsteinWeightFactor]
      fun_prop
  fun_prop

/-- `v_+(x) + v_-(x) = 2x` for all `x : ℝ`. -/
theorem vPlus_add_vMinus (x : ℝ) : vPlus x + vMinus x = 2 * (x : ℂ) := by
  unfold vPlus vMinus
  ring

/-- `v_+(x) * v_-(x) = 1` for all `x : ℝ`. -/
theorem vPlus_mul_vMinus (x : ℝ) : vPlus x * vMinus x = 1 := by
  unfold vPlus vMinus
  have hsq : (((x : ℂ) ^ 2 - 1) ^ (2⁻¹ : ℂ)) ^ (2 : ℕ) = (x : ℂ) ^ 2 - 1 :=
    Complex.cpow_nat_inv_pow ((x : ℂ) ^ 2 - 1) (by norm_num)
  calc
    ((x : ℂ) + ((x : ℂ) ^ 2 - 1) ^ (2⁻¹ : ℂ)) * ((x : ℂ) - ((x : ℂ) ^ 2 - 1) ^ (2⁻¹ : ℂ))
        = (x : ℂ) ^ 2 - (((x : ℂ) ^ 2 - 1) ^ (2⁻¹ : ℂ)) ^ (2 : ℕ) := by ring
    _ = (x : ℂ) ^ 2 - ((x : ℂ) ^ 2 - 1) := by rw [hsq]
    _ = 1 := by ring

/-- `v_+(x) ≠ 0` for all `x : ℝ`. -/
theorem vPlus_ne_zero (x : ℝ) : vPlus x ≠ 0 := by
  intro h
  have h1 := vPlus_mul_vMinus x
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- `v_-(x) ≠ 0` for all `x : ℝ`. -/
theorem vMinus_ne_zero (x : ℝ) : vMinus x ≠ 0 := by
  intro h
  have h1 := vPlus_mul_vMinus x
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- `v_-(x) = (v_+(x))⁻¹` for all `x : ℝ`. -/
theorem vMinus_eq_inv_vPlus (x : ℝ) : vMinus x = (vPlus x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (vPlus_mul_vMinus x)

/-- Remark (`main.tex`, Appendix A, Eq. (26)): the symmetric and asymmetric forms of `L_n` agree. -/
theorem bernsteinL_eq_alt {N : ℕ} (α : Fin N → WithTop ℝ) (β : Fin N → ℝ)
    (n : ℕ) (x : ℝ) :
    bernsteinL α β n x = bernsteinLAlt α β n x := by
  unfold bernsteinL bernsteinLAlt
  rw [vMinus_eq_inv_vPlus, inv_zpow, ← zpow_neg, neg_sub]

/-- Proposition A.2 (`prop:recurrence`, `main.tex`, L484–489): the functions `L_n(x)` defined in
Eq. (24) satisfy `L_{n+1}(x) = x L_n(x) - (1/4) L_{n-1}(x)` for all `1 ≤ n`. -/
theorem bernsteinL_recurrence {N : ℕ} (α : Fin N → WithTop ℝ) (β : Fin N → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinL α β (n + 1) x =
      (x : ℂ) * bernsteinL α β n x - (1 / 4 : ℂ) * bernsteinL α β (n - 1) x := by
  have hv_add : ∀ v : ℂ, v ≠ 0 → v + v⁻¹ = 2 * (x : ℂ) → ∀ m : ℤ,
      v ^ (m + 1) + v ^ (m - 1) = 2 * (x : ℂ) * v ^ m := by
    intro v hv hsum m
    rw [zpow_add_one₀ hv, zpow_sub_one₀ hv]
    calc
      v ^ m * v + v ^ m * v⁻¹ = (v + v⁻¹) * v ^ m := by ring
      _ = 2 * (x : ℂ) * v ^ m := by rw [hsum]
  have hp_sum : vPlus x + (vPlus x)⁻¹ = 2 * (x : ℂ) := by
    rw [← vMinus_eq_inv_vPlus, vPlus_add_vMinus]
  have hm_sum : vMinus x + (vMinus x)⁻¹ = 2 * (x : ℂ) := by
    have hinv : (vMinus x)⁻¹ = vPlus x := by rw [vMinus_eq_inv_vPlus, inv_inv]
    rw [hinv, add_comm, vPlus_add_vMinus]
  have hp := hv_add (vPlus x) (vPlus_ne_zero x) hp_sum ((n : ℤ) - N)
  have hm := hv_add (vMinus x) (vMinus_ne_zero x) hm_sum ((n : ℤ) - N)
  have hR1 : (bernsteinR β (n + 1) : ℂ) = (1 / 2 : ℂ) * (bernsteinR β n : ℂ) := by
    have h := congrArg Complex.ofReal (bernsteinR_succ β n)
    simpa using h
  have hR0 : (bernsteinR β n : ℂ) = (1 / 2 : ℂ) * (bernsteinR β (n - 1) : ℂ) := by
    have h := bernsteinR_succ β (n - 1)
    rw [Nat.sub_add_cancel hn] at h
    have hc := congrArg Complex.ofReal h
    simpa using hc
  have hcast1 : ((n + 1 : ℕ) : ℤ) - N = ((n : ℤ) - N) + 1 := by omega
  have hcast0 : ((n - 1 : ℕ) : ℤ) - N = ((n : ℤ) - N) - 1 := by omega
  unfold bernsteinL
  rw [hcast1, hcast0, hR1]
  have hR0' : (bernsteinR β (n - 1) : ℂ) = 2 * (bernsteinR β n : ℂ) := by
    rw [hR0]; ring
  rw [hR0']
  linear_combination
    ((bernsteinR β n : ℂ) / 4) * (omegaPlus β x / omegaMinus β x) *
      (Real.sqrt (bernsteinWeight α x) : ℂ) * hp +
    ((bernsteinR β n : ℂ) / 4) * (omegaMinus β x / omegaPlus β x) *
      (Real.sqrt (bernsteinWeight α x) : ℂ) * hm

/-! ### Complex square-root evaluation and polynomial identity on `[-1, 1]` -/

/-- For `x ∈ [-1, 1]`, the principal complex square root of `x² - 1` is `i √(1 - x²)`. -/
private lemma cpow_sq_sub_one_half {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    (((x : ℂ) ^ 2 - 1) ^ (2⁻¹ : ℂ)) = Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  have hxsq : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  set s := Real.sqrt (1 - x ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hs0 with hs | hs
  · have h1 : 1 - x ^ 2 = 0 := by
      have hsq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hxsq
      rw [← hs] at hsq
      linarith
    have h2 : (x : ℂ) ^ 2 - 1 = 0 := by
      have : (x : ℂ) ^ 2 - 1 = ((-(1 - x ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, h1, neg_zero, Complex.ofReal_zero]
    rw [h2, ← hs, Complex.zero_cpow (by norm_num : (2⁻¹ : ℂ) ≠ 0)]
    simp
  · have hsq : (Complex.I * (s : ℂ)) ^ (2 : ℕ) = (x : ℂ) ^ 2 - 1 := by
      rw [mul_pow, Complex.I_sq]
      have hs2 : (s : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hxsq
      rw [hs2]
      push_cast
      ring
    rw [← hsq]
    have harg : (Complex.I * (s : ℂ)).arg = Real.pi / 2 :=
      Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simpa using hs⟩
    have h := Complex.pow_cpow_nat_inv (x := Complex.I * (s : ℂ)) (n := 2)
      (by rw [harg]; linarith [Real.pi_pos])
      (by rw [harg]; norm_num)
    simpa using h

/-- For `θ ∈ [0, π]`, `v_+(cos θ) = exp (i θ)`. -/
theorem vPlus_cos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    vPlus (Real.cos θ) = Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold vPlus
  rw [cpow_sq_sub_one_half ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
  have hsin : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  rw [hsin, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- For `θ ∈ [0, π]`, `v_-(cos θ) = exp (-i θ)`. -/
theorem vMinus_cos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    vMinus (Real.cos θ) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  unfold vMinus
  rw [cpow_sq_sub_one_half ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
  have hsin : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  rw [hsin, ← neg_mul, mul_comm (-Complex.I) (θ : ℂ)]
  have hexp : Complex.exp ((θ : ℂ) * -Complex.I) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    congr 1; ring
  rw [hexp, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- For all `m : ℤ` and `x ∈ [-1, 1]`, `v_+(x)^m + v_-(x)^m = 2 T_m(x)`. -/
theorem vPlus_zpow_add_vMinus_zpow {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (m : ℤ) :
    vPlus x ^ m + vMinus x ^ m =
      2 * Complex.ofReal ((Polynomial.Chebyshev.T ℝ m).eval x) := by
  set θ := Real.arccos x
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, vPlus_cos hθ, vMinus_cos hθ, Polynomial.Chebyshev.T_real_cos]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have h1 : (m : ℂ) * (Complex.I * (θ : ℂ)) = ((m * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : (m : ℂ) * -(Complex.I * (θ : ℂ)) = -((m * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.ofReal_cos, Complex.cos]
  ring

/-- Shared expansion of `bernsteinLPoly β n` at `x ∈ [-1, 1]` in terms of `v_±(x)`. -/
private lemma bernsteinLPoly_eval_complex {N : ℕ} (β : Fin N → ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    Complex.ofReal ((bernsteinLPoly β n).eval x) =
      (2 : ℂ) ^ (-(n : ℤ)) *
        (vPlus x ^ ((n : ℤ) - N) * (∏ j : Fin N, (vPlus x - (β j : ℂ))) +
         vMinus x ^ ((n : ℤ) - N) * (∏ j : Fin N, (vMinus x - (β j : ℂ)))) := by
  have haux_deg : (bernsteinAuxPoly β).natDegree = N := by
    unfold bernsteinAuxPoly
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (β j))]
    simp
  have haux_eval : ∀ z : ℂ,
      (∏ j : Fin N, (z - (β j : ℂ))) =
        ∑ k ∈ Finset.range (N + 1), (((bernsteinAuxPoly β).coeff k : ℝ) : ℂ) * z ^ k := by
    intro z
    have h1 : (∏ j : Fin N, (z - (β j : ℂ))) =
        (bernsteinAuxPoly β).eval₂ (algebraMap ℝ ℂ) z := by
      unfold bernsteinAuxPoly
      change _ = eval₂RingHom (algebraMap ℝ ℂ) z (∏ j : Fin N, (X - C (β j)))
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [h1, eval₂_eq_sum_range' (algebraMap ℝ ℂ) (Nat.lt_succ_of_le (le_of_eq haux_deg))]
    simp
  rw [haux_eval (vPlus x), haux_eval (vMinus x), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      vPlus x ^ ((n : ℤ) - N) * (((bernsteinAuxPoly β).coeff k : ℂ) * vPlus x ^ k) +
      vMinus x ^ ((n : ℤ) - N) * (((bernsteinAuxPoly β).coeff k : ℂ) * vMinus x ^ k) =
      2 * ((bernsteinAuxPoly β).coeff k : ℂ) *
        Complex.ofReal ((Polynomial.Chebyshev.T ℝ ((n : ℤ) - N + k)).eval x) := by
    intro k _
    have hp : vPlus x ^ ((n : ℤ) - N) * vPlus x ^ k = vPlus x ^ ((n : ℤ) - N + k) := by
      rw [← zpow_natCast (vPlus x) k, ← zpow_add₀ (vPlus_ne_zero x)]
    have hm : vMinus x ^ ((n : ℤ) - N) * vMinus x ^ k = vMinus x ^ ((n : ℤ) - N + k) := by
      rw [← zpow_natCast (vMinus x) k, ← zpow_add₀ (vMinus_ne_zero x)]
    calc
      vPlus x ^ ((n : ℤ) - N) * (((bernsteinAuxPoly β).coeff k : ℂ) * vPlus x ^ k) +
          vMinus x ^ ((n : ℤ) - N) * (((bernsteinAuxPoly β).coeff k : ℂ) * vMinus x ^ k)
          = ((bernsteinAuxPoly β).coeff k : ℂ) *
              (vPlus x ^ ((n : ℤ) - N) * vPlus x ^ k +
               vMinus x ^ ((n : ℤ) - N) * vMinus x ^ k) := by ring
      _ = ((bernsteinAuxPoly β).coeff k : ℂ) *
            (vPlus x ^ ((n : ℤ) - N + k) + vMinus x ^ ((n : ℤ) - N + k)) := by rw [hp, hm]
      _ = 2 * ((bernsteinAuxPoly β).coeff k : ℂ) *
            Complex.ofReal ((Polynomial.Chebyshev.T ℝ ((n : ℤ) - N + k)).eval x) := by
          rw [vPlus_zpow_add_vMinus_zpow hx]; ring
  rw [Finset.sum_congr rfl hterm]
  unfold bernsteinLPoly
  rw [eval_mul, eval_C, eval_finsetSum]
  simp only [eval_mul, eval_C, Complex.ofReal_mul, Complex.ofReal_sum]
  have h2R : (2 : ℝ) ^ (-(n : ℤ)) * 2 = (2 : ℝ) ^ (-(n : ℤ) + 1) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h2pow : (2 : ℂ) ^ (-(n : ℤ)) * 2 = Complex.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 1)) := by
    have hc := congrArg Complex.ofReal h2R
    simpa using hc
  rw [← h2pow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Polar factorization of `e^{iθ} - β` for `|β| < 1` and `θ ∈ [0, π]`. -/
private lemma exp_sub_beta_polar {β θ : ℝ} (hβ : |β| < 1) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    let r := Real.sqrt (1 - 2 * β * Real.cos θ + β ^ 2)
    let φ := Real.arccos ((Real.cos θ - β) / r)
    0 < r ∧
    Complex.exp (Complex.I * (θ : ℂ)) - (β : ℂ) = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∧
    Complex.exp (-(Complex.I * (θ : ℂ))) - (β : ℂ) =
      (r : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
  intro r φ
  have hquad : 0 < 1 - 2 * β * Real.cos θ + β ^ 2 := by
    have h1 : 1 - 2 * β * Real.cos θ + β ^ 2 = (Real.cos θ - β) ^ 2 + Real.sin θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hne : Real.cos θ - β ≠ 0 ∨ Real.sin θ ≠ 0 := by
      by_cases hs : Real.sin θ = 0
      · left
        have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rcases sq_eq_one_iff.mp hc with h1 | h1 <;> linarith [(abs_lt.mp hβ).1, (abs_lt.mp hβ).2]
      · exact Or.inr hs
    rcases hne with hne | hne
    · rw [h1]; positivity
    · rw [h1]; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hquad
  have hrsq : r ^ 2 = 1 - 2 * β * Real.cos θ + β ^ 2 := Real.sq_sqrt (le_of_lt hquad)
  have hrad : (Real.cos θ - β) ^ 2 + Real.sin θ ^ 2 = r ^ 2 := by
    rw [hrsq]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hle1 : ((Real.cos θ - β) / r) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hr)]
    nlinarith [sq_nonneg (Real.sin θ)]
  have hmem : (Real.cos θ - β) / r ∈ Set.Icc (-1) 1 := ⟨by nlinarith, by nlinarith⟩
  have hcosφ : Real.cos φ = (Real.cos θ - β) / r := Real.cos_arccos hmem.1 hmem.2
  have hsinφ : Real.sin φ = Real.sin θ / r := by
    rw [Real.sin_arccos]
    have h1 : 1 - ((Real.cos θ - β) / r) ^ 2 = (Real.sin θ / r) ^ 2 := by
      field_simp [ne_of_gt hr]
      nlinarith [hrad]
    rw [h1, Real.sqrt_sq (div_nonneg (Real.sin_nonneg_of_mem_Icc hθ) (le_of_lt hr))]
  have hexp_pos :
      Complex.exp (Complex.I * (θ : ℂ)) - (β : ℂ) =
        (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [mul_comm Complex.I (θ : ℂ), mul_comm Complex.I (φ : ℂ),
      Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcosφ, hsinφ]
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    push_cast
    field_simp [hr']
    ring
  have hexp_neg :
      Complex.exp (-(Complex.I * (θ : ℂ))) - (β : ℂ) =
        (r : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
    have h1 : -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I := by ring
    have h2 : -(Complex.I * (φ : ℂ)) = (-(φ : ℂ)) * Complex.I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcosφ, hsinφ]
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    push_cast
    field_simp [hr']
    ring
  exact ⟨hr, hexp_pos, hexp_neg⟩

/-- Single-factor square-root ratio identity for `-1 < x ≤ 1`. -/
private lemma factor_cpow_ratio {β x : ℝ} (hβ : |β| < 1) (hx1 : -1 < x) (hx2 : x ≤ 1) :
    let r := Real.sqrt (1 - 2 * β * x + β ^ 2)
    (vPlus x - (β : ℂ)) ^ (2⁻¹ : ℂ) ≠ 0 ∧
    (vMinus x - (β : ℂ)) ^ (2⁻¹ : ℂ) ≠ 0 ∧
    ((vPlus x - (β : ℂ)) ^ (2⁻¹ : ℂ)) / ((vMinus x - (β : ℂ)) ^ (2⁻¹ : ℂ)) =
      (vPlus x - (β : ℂ)) / (r : ℂ) ∧
    ((vMinus x - (β : ℂ)) ^ (2⁻¹ : ℂ)) / ((vPlus x - (β : ℂ)) ^ (2⁻¹ : ℂ)) =
      (vMinus x - (β : ℂ)) / (r : ℂ) := by
  intro r
  set θ := Real.arccos x
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
  have hcos : Real.cos θ = x := Real.cos_arccos (le_of_lt hx1) hx2
  obtain ⟨hr, hp, hm⟩ := exp_sub_beta_polar hβ hθ
  have hr_eq : Real.sqrt (1 - 2 * β * Real.cos θ + β ^ 2) = r := by rw [hcos]
  rw [hr_eq] at hr hp hm
  set φ := Real.arccos ((x - β) / r)
  have hφ_eq : Real.arccos ((Real.cos θ - β) / r) = φ := by rw [hcos]
  rw [hφ_eq] at hp hm
  have hvp : vPlus x - (β : ℂ) = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← hcos, vPlus_cos hθ]; exact hp
  have hvm : vMinus x - (β : ℂ) = (r : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [← hcos, vMinus_cos hθ]; exact hm
  have hlt : -1 < (x - β) / r := by
    rw [lt_div_iff₀ hr]
    by_contra hle
    push Not at hle
    have hquad : 0 < 1 - 2 * β * x + β ^ 2 := Real.sqrt_pos.mp hr
    have hrsq : r ^ 2 = (x - β) ^ 2 + (1 - x ^ 2) := by
      rw [Real.sq_sqrt (le_of_lt hquad)]; ring
    have h1 : r ^ 2 ≤ (x - β) ^ 2 := by nlinarith
    have h2 : 1 - x ^ 2 ≤ 0 := by linarith
    have hxsq : x ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hxsq with rfl | rfl
    · linarith [(abs_lt.mp hβ).2, hr]
    · linarith
  have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr hlt
  have hφ_nonneg : 0 ≤ φ := Real.arccos_nonneg _
  have hcos_half : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set wp : ℂ := (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))
  set wm : ℂ := (Real.sqrt r : ℂ) * Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))
  have hwp_sq : wp ^ (2 : ℕ) = vPlus x - (β : ℂ) := by
    rw [hvp, mul_pow]
    have hs : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hr)
    rw [hs, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hwm_sq : wm ^ (2 : ℕ) = vMinus x - (β : ℂ) := by
    rw [hvm, mul_pow]
    have hs : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hr)
    rw [hs, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hwp_re : 0 < wp.re := by
    have hre : wp.re = Real.sqrt r * Real.cos (φ / 2) := by
      have h0 : wp = (Real.sqrt r : ℂ) *
          ((Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I) := by
        simp only [wp, mul_comm Complex.I ((φ / 2 : ℝ) : ℂ), Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [h0]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    exact mul_pos (Real.sqrt_pos.mpr hr) hcos_half
  have hwm_re : 0 < wm.re := by
    have hre : wm.re = Real.sqrt r * Real.cos (φ / 2) := by
      have h0 : wm = (Real.sqrt r : ℂ) *
          ((Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I) := by
        have h1 : -(Complex.I * ((φ / 2 : ℝ) : ℂ)) = (-((φ / 2 : ℝ) : ℂ)) * Complex.I := by ring
        simp only [wm, h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [h0]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    exact mul_pos (Real.sqrt_pos.mpr hr) hcos_half
  have hcp_p : (vPlus x - (β : ℂ)) ^ (2⁻¹ : ℂ) = wp := by
    rw [← hwp_sq]; exact Complex.sq_cpow_two_inv hwp_re
  have hcp_m : (vMinus x - (β : ℂ)) ^ (2⁻¹ : ℂ) = wm := by
    rw [← hwm_sq]; exact Complex.sq_cpow_two_inv hwm_re
  have hwp_ne : wp ≠ 0 := by intro h; rw [h, Complex.zero_re] at hwp_re; exact lt_irrefl 0 hwp_re
  have hwm_ne : wm ≠ 0 := by intro h; rw [h, Complex.zero_re] at hwm_re; exact lt_irrefl 0 hwm_re
  have hsr_ne : (Real.sqrt r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hr))
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  refine ⟨by rw [hcp_p]; exact hwp_ne, by rw [hcp_m]; exact hwm_ne, ?_, ?_⟩
  · rw [hcp_p, hcp_m, hvp]
    simp only [wp, wm]
    rw [mul_div_mul_left _ _ hsr_ne, ← Complex.exp_sub, mul_div_cancel_left₀ _ hr_ne]
    congr 1; push_cast; ring
  · rw [hcp_p, hcp_m, hvm]
    simp only [wp, wm]
    rw [mul_div_mul_left _ _ hsr_ne, ← Complex.exp_sub, mul_div_cancel_left₀ _ hr_ne]
    congr 1; push_cast; ring

/-- Key algebraic identity: for even `N`, `bernsteinL α β n x` on `[-1, 1]` equals the
polynomial `bernsteinLPoly β n` evaluated at `x` (cast to `ℂ`). -/
theorem bernsteinL_eq_eval_bernsteinLPoly {N : ℕ} (hN : Even N)
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j)) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    bernsteinL α β n x = Complex.ofReal ((bernsteinLPoly β n).eval x) := by
  rw [bernsteinLPoly_eval_complex β n hx]
  have hprod_r :
      (∏ j : Fin N, Real.sqrt (1 + (β j) ^ 2)) * Real.sqrt (bernsteinWeight α x) =
        ∏ j : Fin N, Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) := by
    unfold bernsteinWeight
    rw [Real.sqrt_prod _ (fun j _ ↦ le_of_lt ((hαβ j).weightFactor_pos hx)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 + (β j) ^ 2),
      (hαβ j).one_add_sq_mul_weightFactor x]
  have hcoeff : ((bernsteinR β n : ℂ) / 2) * (Real.sqrt (bernsteinWeight α x) : ℂ) =
      (2 : ℂ) ^ (-(n : ℤ)) *
        (∏ j : Fin N, (Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) : ℂ)) := by
    unfold bernsteinR
    have h2R : (2 : ℝ) ^ (-(n : ℤ) + 1) / 2 = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have h2 : Complex.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 1)) / 2 = (2 : ℂ) ^ (-(n : ℤ)) := by
      have hc := congrArg Complex.ofReal h2R
      simpa using hc
    have hprodC :
        Complex.ofReal (∏ j : Fin N, Real.sqrt (1 + (β j) ^ 2)) *
          Complex.ofReal (Real.sqrt (bernsteinWeight α x)) =
        ∏ j : Fin N, (Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) : ℂ) := by
      rw [← Complex.ofReal_mul, hprod_r, Complex.ofReal_prod]
    calc
      Complex.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 1) * ∏ j : Fin N, Real.sqrt (1 + (β j) ^ 2)) / 2 *
          Complex.ofReal (Real.sqrt (bernsteinWeight α x))
          = (Complex.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 1)) / 2) *
              (Complex.ofReal (∏ j : Fin N, Real.sqrt (1 + (β j) ^ 2)) *
                Complex.ofReal (Real.sqrt (bernsteinWeight α x))) := by
            rw [Complex.ofReal_mul]; ring
      _ = (2 : ℂ) ^ (-(n : ℤ)) *
            ∏ j : Fin N, (Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) : ℂ) := by
        rw [h2, hprodC]
  rcases lt_or_eq_of_le hx.1 with hx1 | rfl
  · have hrat_p :
        (omegaPlus β x / omegaMinus β x) *
          (∏ j : Fin N, (Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) : ℂ)) =
        ∏ j : Fin N, (vPlus x - (β j : ℂ)) := by
      unfold omegaPlus omegaMinus
      rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      obtain ⟨_, _, hp, _⟩ := factor_cpow_ratio (hαβ j).abs_lt_one hx1 hx.2
      rw [hp]
      have hrpos : 0 < Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) := by
        rw [← (hαβ j).one_add_sq_mul_weightFactor x]
        exact Real.sqrt_pos.mpr (mul_pos (by positivity) ((hαβ j).weightFactor_pos hx))
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos))
    have hrat_m :
        (omegaMinus β x / omegaPlus β x) *
          (∏ j : Fin N, (Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) : ℂ)) =
        ∏ j : Fin N, (vMinus x - (β j : ℂ)) := by
      unfold omegaPlus omegaMinus
      rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      obtain ⟨_, _, _, hm⟩ := factor_cpow_ratio (hαβ j).abs_lt_one hx1 hx.2
      rw [hm]
      have hrpos : 0 < Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) := by
        rw [← (hαβ j).one_add_sq_mul_weightFactor x]
        exact Real.sqrt_pos.mpr (mul_pos (by positivity) ((hαβ j).weightFactor_pos hx))
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos))
    unfold bernsteinL
    calc
      ((bernsteinR β n : ℂ) / 2) *
          (vPlus x ^ ((n : ℤ) - N) * (omegaPlus β x / omegaMinus β x) +
           vMinus x ^ ((n : ℤ) - N) * (omegaMinus β x / omegaPlus β x)) *
          (Real.sqrt (bernsteinWeight α x) : ℂ)
          = (((bernsteinR β n : ℂ) / 2) * (Real.sqrt (bernsteinWeight α x) : ℂ)) *
              (vPlus x ^ ((n : ℤ) - N) * (omegaPlus β x / omegaMinus β x) +
               vMinus x ^ ((n : ℤ) - N) * (omegaMinus β x / omegaPlus β x)) := by ring
      _ = (2 : ℂ) ^ (-(n : ℤ)) *
            (vPlus x ^ ((n : ℤ) - N) *
                ((omegaPlus β x / omegaMinus β x) *
                  ∏ j : Fin N, (Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) : ℂ)) +
             vMinus x ^ ((n : ℤ) - N) *
                ((omegaMinus β x / omegaPlus β x) *
                  ∏ j : Fin N, (Real.sqrt (1 - 2 * β j * x + (β j) ^ 2) : ℂ))) := by
          rw [hcoeff]; ring
      _ = _ := by rw [hrat_p, hrat_m]
  · have hvp1 : vPlus (-1) = -1 := by
      unfold vPlus
      have : (((-1 : ℝ) : ℂ) ^ 2 - 1) = 0 := by norm_num
      rw [this, Complex.zero_cpow (by norm_num : (2⁻¹ : ℂ) ≠ 0)]; norm_num
    have hvm1 : vMinus (-1) = -1 := by
      unfold vMinus
      have : (((-1 : ℝ) : ℂ) ^ 2 - 1) = 0 := by norm_num
      rw [this, Complex.zero_cpow (by norm_num : (2⁻¹ : ℂ) ≠ 0)]; norm_num
    have hom_eq : omegaPlus β (-1) = omegaMinus β (-1) := by
      unfold omegaPlus omegaMinus
      rw [hvp1, hvm1]
    have hom_ne : omegaPlus β (-1) ≠ 0 := by
      unfold omegaPlus
      rw [Finset.prod_ne_zero_iff]
      intro j _
      rw [hvp1, Complex.cpow_ne_zero_iff]
      left
      have hlt := (abs_lt.mp (hαβ j).abs_lt_one).1
      have hne : (-1 : ℝ) - β j ≠ 0 := by linarith
      exact_mod_cast hne
    have hprod_eq :
        (∏ j : Fin N, (Real.sqrt (1 - 2 * β j * (-1) + (β j) ^ 2) : ℂ)) =
          ∏ j : Fin N, ((-1 : ℂ) - (β j : ℂ)) := by
      have h1 : ∀ j : Fin N, Real.sqrt (1 - 2 * β j * (-1) + (β j) ^ 2) = 1 + β j := by
        intro j
        have hpos : 0 ≤ 1 + β j := by linarith [(abs_lt.mp (hαβ j).abs_lt_one).1]
        have hsq : 1 - 2 * β j * (-1) + (β j) ^ 2 = (1 + β j) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq hpos]
      simp_rw [h1]
      have hneg : ∏ j : Fin N, ((-1 : ℂ) - (β j : ℂ)) =
          ((-1 : ℂ) ^ N) * ∏ j : Fin N, ((1 + β j : ℝ) : ℂ) := by
        have : ∀ j : Fin N, (-1 : ℂ) - (β j : ℂ) = (-1 : ℂ) * ((1 + β j : ℝ) : ℂ) := by
          intro j; push_cast; ring
        simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hneg, hN.neg_one_pow, one_mul]
    unfold bernsteinL
    rw [← hom_eq, div_self hom_ne, mul_one, mul_one]
    calc
      ((bernsteinR β n : ℂ) / 2) *
          (vPlus (-1) ^ ((n : ℤ) - N) + vMinus (-1) ^ ((n : ℤ) - N)) *
          (Real.sqrt (bernsteinWeight α (-1)) : ℂ)
          = (((bernsteinR β n : ℂ) / 2) * (Real.sqrt (bernsteinWeight α (-1)) : ℂ)) *
              (vPlus (-1) ^ ((n : ℤ) - N) + vMinus (-1) ^ ((n : ℤ) - N)) := by ring
      _ = (2 : ℂ) ^ (-(n : ℤ)) *
            (∏ j : Fin N, (Real.sqrt (1 - 2 * β j * (-1) + (β j) ^ 2) : ℂ)) *
            (vPlus (-1) ^ ((n : ℤ) - N) + vMinus (-1) ^ ((n : ℤ) - N)) := by rw [hcoeff]
      _ = (2 : ℂ) ^ (-(n : ℤ)) *
            (vPlus (-1) ^ ((n : ℤ) - N) * (∏ j : Fin N, (vPlus (-1) - (β j : ℂ))) +
             vMinus (-1) ^ ((n : ℤ) - N) * (∏ j : Fin N, (vMinus (-1) - (β j : ℂ)))) := by
          rw [hprod_eq, hvp1, hvm1]; ring

/-- Polynomial form of Proposition A.2 (`prop:recurrence`): `L_{n+1} = X L_n - (1/4) L_{n-1}`
in `ℝ[X]` for all `1 ≤ n`. -/
theorem bernsteinLPoly_recurrence {N : ℕ} (β : Fin N → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    bernsteinLPoly β (n + 1) =
      X * bernsteinLPoly β n - C (1 / 4 : ℝ) * bernsteinLPoly β (n - 1) := by
  unfold bernsteinLPoly
  have h1 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ) + 1) = (1 / 2) * (2 : ℝ) ^ (-(n : ℤ) + 1) := by
    have hexp : -((n + 1 : ℕ) : ℤ) + 1 = (-(n : ℤ) + 1) + (-1) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
  have h0 : (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(n : ℤ) + 1) := by
    have hexp : -((n - 1 : ℕ) : ℤ) + 1 = (-(n : ℤ) + 1) + 1 := by omega
    rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rw [h1, h0]
  have hT : ∀ k ∈ Finset.range (N + 1),
      Polynomial.Chebyshev.T ℝ (((n + 1 : ℕ) : ℤ) - N + k) =
        2 * X * Polynomial.Chebyshev.T ℝ ((n : ℤ) - N + k) -
          Polynomial.Chebyshev.T ℝ (((n - 1 : ℕ) : ℤ) - N + k) := by
    intro k _
    have hc1 : ((n + 1 : ℕ) : ℤ) - N + k = ((n : ℤ) - N + k) + 1 := by omega
    have hc0 : ((n - 1 : ℕ) : ℤ) - N + k = ((n : ℤ) - N + k) - 1 := by omega
    rw [hc1, hc0]
    exact Polynomial.Chebyshev.T_add_one ℝ ((n : ℤ) - N + k)
  rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hT k hk])]
  simp only [mul_sub, Finset.sum_sub_distrib, C_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : (C (1 / 2 : ℝ) : ℝ[X]) * (2 : ℝ[X]) = 1 := by
      rw [← C_ofNat, ← C_mul]; norm_num
    linear_combination
      C ((2 : ℝ) ^ (-(n : ℤ) + 1)) * C ((bernsteinAuxPoly β).coeff k) * X *
        Polynomial.Chebyshev.T ℝ ((n : ℤ) - N + k) * h2
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h4 : (C (1 / 4 : ℝ) : ℝ[X]) * C (2 : ℝ) = C (1 / 2 : ℝ) := by
      rw [← C_mul]; norm_num
    linear_combination
      -C ((2 : ℝ) ^ (-(n : ℤ) + 1)) * C ((bernsteinAuxPoly β).coeff k) *
        Polynomial.Chebyshev.T ℝ (((n - 1 : ℕ) : ℤ) - N + k) * h4

/-! ### Monicity and degree of `bernsteinLPoly` under `2n > deg w` -/

private lemma degree_lower_sum_lt_X_pow {n : ℕ} (c : Fin n → ℝ) :
    (∑ j : Fin n, C (c j) * X ^ j.val).degree < (X ^ n : ℝ[X]).degree := by
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe n)]
  intro j _
  refine lt_of_le_of_lt (degree_mul_le _ _) ?_
  rw [degree_X_pow]
  refine lt_of_le_of_lt (add_le_add degree_C_le le_rfl) ?_
  rw [zero_add, Nat.cast_withBot, WithBot.coe_lt_coe]
  exact j.isLt

/-- `monicPolyOfCoeffs c` is monic. -/
theorem monicPolyOfCoeffs_monic {n : ℕ} (c : Fin n → ℝ) :
    (monicPolyOfCoeffs c).Monic := by
  unfold monicPolyOfCoeffs
  rw [add_comm]
  exact (monic_X_pow n).add_of_left (degree_lower_sum_lt_X_pow c)

/-- `monicPolyOfCoeffs c` has `natDegree = n`. -/
theorem monicPolyOfCoeffs_natDegree {n : ℕ} (c : Fin n → ℝ) :
    (monicPolyOfCoeffs c).natDegree = n := by
  unfold monicPolyOfCoeffs
  rw [add_comm, natDegree_add_eq_left_of_degree_lt (degree_lower_sum_lt_X_pow c), natDegree_X_pow]

/-- Every monic polynomial of `natDegree = n` is `monicPolyOfCoeffs c` for a unique `c`. -/
theorem exists_monicPolyOfCoeffs_of_monic {p : ℝ[X]} {n : ℕ}
    (hmon : p.Monic) (hdeg : p.natDegree = n) :
    ∃ c : Fin n → ℝ, monicPolyOfCoeffs c = p := by
  refine ⟨fun j ↦ p.coeff j.val, ?_⟩
  unfold monicPolyOfCoeffs
  ext k
  rw [coeff_add, coeff_X_pow]
  have hsum_coeff :
      (∑ j : Fin n, C (p.coeff j.val) * X ^ j.val).coeff k =
        ∑ j : Fin n, (C (p.coeff j.val) * X ^ j.val).coeff k := by
    change (lcoeff ℝ k) (∑ j : Fin n, C (p.coeff j.val) * X ^ j.val) = _
    rw [map_sum]
    rfl
  rw [hsum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hkn : k < n
  · have hsum : (∑ j : Fin n, if k = j.val then p.coeff j.val else 0) = p.coeff k := by
      rw [Finset.sum_eq_single ⟨k, hkn⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hkn)), add_zero]
  · have hsum : (∑ j : Fin n, if k = j.val then p.coeff j.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ j.val := by omega
      simp [hne]
    rw [hsum, zero_add]
    by_cases hkeq : k = n
    · subst hkeq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← hdeg]
      exact hmon.coeff_natDegree.symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkeq)]
      symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Under the sharp degree hypothesis `1 ≤ n` and `2 * n > #{j | α j ≠ ⊤}`,
`bernsteinLPoly β n` is monic of `natDegree = n`. -/
theorem bernsteinLPoly_monic_and_natDegree {N n : ℕ} (hn : 1 ≤ n)
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j))
    (hdeg : (Finset.univ.filter (fun j : Fin N ↦ α j ≠ ⊤)).card < 2 * n) :
    (bernsteinLPoly β n).Monic ∧ (bernsteinLPoly β n).natDegree = n := by
  classical
  let sTop : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ α j = ⊤)
  let sFin : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ α j ≠ ⊤)
  have hcard : sTop.card + sFin.card = N := by
    have hdisj : Disjoint sTop sFin := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact h2 h1
    have hunion : sTop ∪ sFin = Finset.univ := by
      ext j; simp [sTop, sFin, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have haux_factor :
      bernsteinAuxPoly β = X ^ sTop.card * ∏ j ∈ sFin, (X - C (β j)) := by
    unfold bernsteinAuxPoly
    have hdisj : Disjoint sTop sFin := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact h2 h1
    have hunion : sTop ∪ sFin = Finset.univ := by
      ext j; simp [sTop, sFin, em]
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    have hX : ∀ j ∈ sTop, X - C (β j) = X := by
      intro j hj
      have htop : α j = ⊤ := (Finset.mem_filter.mp hj).2
      have hβ0 : β j = 0 := by simpa [htop] using hαβ j
      simp [hβ0]
    rw [Finset.prod_congr rfl hX, Finset.prod_const]
  have hcoeff_zero : ∀ k < sTop.card, (bernsteinAuxPoly β).coeff k = 0 := by
    intro k hk
    rw [haux_factor, coeff_X_pow_mul']
    simp [not_le.mpr hk]
  have haux_mon : (bernsteinAuxPoly β).Monic :=
    monic_prod_of_monic Finset.univ _ (fun j _ ↦ monic_X_sub_C (β j))
  have haux_deg : (bernsteinAuxPoly β).natDegree = N := by
    unfold bernsteinAuxPoly
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (β j))]
    simp
  have hcoeff_N : (bernsteinAuxPoly β).coeff N = 1 := by
    have h := haux_mon.coeff_natDegree
    rwa [haux_deg] at h
  set leadTerm : ℝ[X] :=
    C ((2 : ℝ) ^ (-(n : ℤ) + 1)) * Polynomial.Chebyshev.T ℝ n
  set tailTerm : ℝ[X] :=
    C ((2 : ℝ) ^ (-(n : ℤ) + 1)) *
      ∑ k ∈ Finset.range N,
        C ((bernsteinAuxPoly β).coeff k) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - N + k)
  have hsplit : bernsteinLPoly β n = leadTerm + tailTerm := by
    unfold bernsteinLPoly
    rw [Finset.sum_range_succ, mul_add, hcoeff_N, map_one, one_mul]
    have hidx : (n : ℤ) - N + N = (n : ℤ) := by omega
    rw [hidx, add_comm]
  have hlead_deg : leadTerm.natDegree = n := by
    have hc : (2 : ℝ) ^ (-(n : ℤ) + 1) ≠ 0 := zpow_ne_zero _ (by norm_num)
    rw [natDegree_C_mul hc, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hlead_mon : leadTerm.Monic := by
    rw [Monic, leadingCoeff, hlead_deg]
    simp only [leadTerm, coeff_C_mul]
    have hlc : (Polynomial.Chebyshev.T ℝ n).coeff n = (2 : ℝ) ^ (n - 1) := by
      have h1 := Polynomial.Chebyshev.leadingCoeff_T ℝ (n : ℤ)
      rw [leadingCoeff, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast] at h1
      exact h1
    rw [hlc]
    have hexp : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have htail_deg : tailTerm.degree < leadTerm.degree := by
    rw [degree_eq_natDegree hlead_mon.ne_zero, hlead_deg]
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le le_rfl) ?_
    rw [zero_add]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe n)]
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    by_cases hkTop : k < sTop.card
    · rw [hcoeff_zero k hkTop, map_zero, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe n
    · push Not at hkTop
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add degree_C_le le_rfl) ?_
      rw [zero_add, Polynomial.Chebyshev.degree_T, Nat.cast_withBot, WithBot.coe_lt_coe]
      have hsFin : sFin.card < 2 * n := by convert hdeg
      have habs : ((n : ℤ) - N + k).natAbs < n := by omega
      exact habs
  rw [hsplit]
  exact ⟨hlead_mon.add_of_left htail_deg,
    by rw [natDegree_add_eq_left_of_degree_lt htail_deg, hlead_deg]⟩

/-! ### Trigonometric phase identity and equioscillation nodes -/

/-- Phase function `ψ(θ) = (n - N) θ + ∑_j arccos((cos θ - β_j) / √(1 - 2β_j cos θ + β_j²))`
governing the equioscillation of `L_n(cos θ) / √w(cos θ)`. -/
private noncomputable def bernsteinPhase {N : ℕ} (β : Fin N → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) - N) * θ +
    ∑ j : Fin N,
      Real.arccos ((Real.cos θ - β j) / Real.sqrt (1 - 2 * β j * Real.cos θ + (β j) ^ 2))

private lemma continuous_bernsteinPhase {N : ℕ} {β : Fin N → ℝ}
    (hβ : ∀ j, |β j| < 1) (n : ℕ) :
    Continuous (bernsteinPhase β n) := by
  unfold bernsteinPhase
  have hterm : ∀ j : Fin N,
      Continuous (fun θ ↦
        Real.arccos ((Real.cos θ - β j) / Real.sqrt (1 - 2 * β j * Real.cos θ + (β j) ^ 2))) := by
    intro j
    refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_)
    have h1 : 0 < 1 - 2 * β j * Real.cos θ + (β j) ^ 2 := by
      have hsq :
          1 - 2 * β j * Real.cos θ + (β j) ^ 2 = (Real.cos θ - β j) ^ 2 + Real.sin θ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      by_cases hs : Real.sin θ = 0
      · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        have hne : Real.cos θ - β j ≠ 0 := by
          rcases sq_eq_one_iff.mp hc with h | h <;>
            linarith [(abs_lt.mp (hβ j)).1, (abs_lt.mp (hβ j)).2]
        rw [hsq]; positivity
      · rw [hsq]; positivity
    exact ne_of_gt (Real.sqrt_pos.mpr h1)
  fun_prop

private lemma bernsteinPhase_zero {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ j, |β j| < 1) (n : ℕ) :
    bernsteinPhase β n 0 = 0 := by
  unfold bernsteinPhase
  simp only [mul_zero, zero_add, Real.cos_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpos : 0 < 1 - β j := by linarith [(abs_lt.mp (hβ j)).2]
  have hsq : 1 - 2 * β j * 1 + (β j) ^ 2 = (1 - β j) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (le_of_lt hpos), div_self (ne_of_gt hpos), Real.arccos_one]

private lemma bernsteinPhase_pi {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ j, |β j| < 1) (n : ℕ) :
    bernsteinPhase β n Real.pi = n * Real.pi := by
  unfold bernsteinPhase
  simp only [Real.cos_pi]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Real.arccos ((-1 - β j) / Real.sqrt (1 - 2 * β j * (-1) + (β j) ^ 2)) = Real.pi := by
    intro j _
    have hpos : 0 < 1 + β j := by linarith [(abs_lt.mp (hβ j)).1]
    have hsq : 1 - 2 * β j * (-1) + (β j) ^ 2 = (1 + β j) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (le_of_lt hpos)]
    have hdiv : (-1 - β j) / (1 + β j) = -1 := by
      have : -1 - β j = -(1 + β j) := by ring
      rw [this, neg_div, div_self (ne_of_gt hpos)]
    rw [hdiv, Real.arccos_neg_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Core trigonometric identity: on `[-1, 1]`,
`L_n(cos θ) / √w(cos θ) = R_n cos(ψ(θ))`. -/
private lemma bernsteinLPoly_div_sqrt_weight_cos {N : ℕ}
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j)) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (bernsteinLPoly β n).eval (Real.cos θ) / Real.sqrt (bernsteinWeight α (Real.cos θ)) =
      bernsteinR β n * Real.cos (bernsteinPhase β n θ) := by
  have hx : Real.cos θ ∈ Set.Icc (-1) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hwpos : 0 < Real.sqrt (bernsteinWeight α (Real.cos θ)) :=
    Real.sqrt_pos.mpr (bernsteinWeight_pos hαβ hx)
  rw [div_eq_iff (ne_of_gt hwpos)]
  apply Complex.ofReal_injective
  let r : Fin N → ℝ := fun j ↦ Real.sqrt (1 - 2 * β j * Real.cos θ + (β j) ^ 2)
  let φ : Fin N → ℝ := fun j ↦ Real.arccos ((Real.cos θ - β j) / r j)
  have hprod_p :
      vPlus (Real.cos θ) ^ ((n : ℤ) - N) * (∏ j : Fin N, (vPlus (Real.cos θ) - (β j : ℂ))) =
        (∏ j : Fin N, (r j : ℂ)) * Complex.exp (Complex.I * (bernsteinPhase β n θ : ℂ)) := by
    rw [vPlus_cos hθ, ← Complex.exp_int_mul]
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Complex.exp (Complex.I * (θ : ℂ)) - (β j : ℂ) =
          (r j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ)) :=
      fun j _ ↦ (exp_sub_beta_polar (hαβ j).abs_lt_one hθ).2.1
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hphase : Complex.I * (bernsteinPhase β n θ : ℂ) =
        (((n : ℤ) - N : ℤ) : ℂ) * (Complex.I * (θ : ℂ)) +
          ∑ j : Fin N, Complex.I * (φ j : ℂ) := by
      unfold bernsteinPhase
      push_cast
      rw [mul_add, Finset.mul_sum]
      ring
    rw [hphase, Complex.exp_add]
    ring
  have hprod_m :
      vMinus (Real.cos θ) ^ ((n : ℤ) - N) * (∏ j : Fin N, (vMinus (Real.cos θ) - (β j : ℂ))) =
        (∏ j : Fin N, (r j : ℂ)) * Complex.exp (-(Complex.I * (bernsteinPhase β n θ : ℂ))) := by
    rw [vMinus_cos hθ, ← Complex.exp_int_mul]
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Complex.exp (-(Complex.I * (θ : ℂ))) - (β j : ℂ) =
          (r j : ℂ) * Complex.exp (-(Complex.I * (φ j : ℂ))) :=
      fun j _ ↦ (exp_sub_beta_polar (hαβ j).abs_lt_one hθ).2.2
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hphase : -(Complex.I * (bernsteinPhase β n θ : ℂ)) =
        (((n : ℤ) - N : ℤ) : ℂ) * -(Complex.I * (θ : ℂ)) +
          ∑ j : Fin N, -(Complex.I * (φ j : ℂ)) := by
      unfold bernsteinPhase
      push_cast
      rw [mul_add, neg_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
      ring
    rw [hphase, Complex.exp_add]
    ring
  have hprod_r :
      (∏ j : Fin N, r j) =
        (∏ j : Fin N, Real.sqrt (1 + (β j) ^ 2)) * Real.sqrt (bernsteinWeight α (Real.cos θ)) := by
    unfold bernsteinWeight
    rw [Real.sqrt_prod _ (fun j _ ↦ le_of_lt ((hαβ j).weightFactor_pos hx)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 + (β j) ^ 2),
      (hαβ j).one_add_sq_mul_weightFactor (Real.cos θ)]
  rw [bernsteinLPoly_eval_complex β n hx, hprod_p, hprod_m]
  have hcos_exp :
      Complex.exp (Complex.I * (bernsteinPhase β n θ : ℂ)) +
          Complex.exp (-(Complex.I * (bernsteinPhase β n θ : ℂ))) =
        2 * Complex.ofReal (Real.cos (bernsteinPhase β n θ)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.I * (bernsteinPhase β n θ : ℂ) = (bernsteinPhase β n θ : ℂ) * Complex.I := by
      ring
    have h2 : -((bernsteinPhase β n θ : ℂ) * Complex.I) =
        -(bernsteinPhase β n θ : ℂ) * Complex.I := by ring
    rw [h1, h2]
    ring
  have hR_eq :
      (2 : ℂ) ^ (-(n : ℤ)) * (∏ j : Fin N, (r j : ℂ)) * 2 =
        Complex.ofReal (bernsteinR β n) *
          Complex.ofReal (Real.sqrt (bernsteinWeight α (Real.cos θ))) := by
    rw [← Complex.ofReal_prod, hprod_r, Complex.ofReal_mul]
    unfold bernsteinR
    have h2R : (2 : ℝ) ^ (-(n : ℤ)) * 2 = (2 : ℝ) ^ (-(n : ℤ) + 1) :=
      (zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (-(n : ℤ))).symm
    have h2C : (2 : ℂ) ^ (-(n : ℤ)) * 2 = Complex.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 1)) := by
      have hc := congrArg Complex.ofReal h2R
      simpa using hc
    rw [Complex.ofReal_mul, ← h2C]
    ring
  calc
    (2 : ℂ) ^ (-(n : ℤ)) *
        ((∏ j : Fin N, (r j : ℂ)) * Complex.exp (Complex.I * (bernsteinPhase β n θ : ℂ)) +
         (∏ j : Fin N, (r j : ℂ)) * Complex.exp (-(Complex.I * (bernsteinPhase β n θ : ℂ))))
        = ((2 : ℂ) ^ (-(n : ℤ)) * (∏ j : Fin N, (r j : ℂ))) *
            (Complex.exp (Complex.I * (bernsteinPhase β n θ : ℂ)) +
             Complex.exp (-(Complex.I * (bernsteinPhase β n θ : ℂ)))) := by ring
    _ = ((2 : ℂ) ^ (-(n : ℤ)) * (∏ j : Fin N, (r j : ℂ)) * 2) *
          Complex.ofReal (Real.cos (bernsteinPhase β n θ)) := by rw [hcos_exp]; ring
    _ = Complex.ofReal (bernsteinR β n * Real.cos (bernsteinPhase β n θ) *
          Real.sqrt (bernsteinWeight α (Real.cos θ))) := by
        rw [hR_eq, Complex.ofReal_mul, Complex.ofReal_mul]; ring

/-- Existence of `n + 1` strictly decreasing equioscillation nodes in `[-1, 1]` for
`bernsteinLPoly β n / √(bernsteinWeight α)`. -/
theorem bernstein_exists_equiosc_nodes {N n : ℕ}
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j)) :
    ∃ y : Fin (n + 1) → ℝ,
      StrictAnti y ∧
      (∀ k : Fin (n + 1), y k ∈ Set.Icc (-1) 1) ∧
      (∀ k : Fin (n + 1),
        (bernsteinLPoly β n).eval (y k) / Real.sqrt (bernsteinWeight α (y k)) =
          (-1 : ℝ) ^ k.val * bernsteinR β n) := by
  have hβ : ∀ j, |β j| < 1 := fun j ↦ (hαβ j).abs_lt_one
  have hcont : Continuous (bernsteinPhase β n) := continuous_bernsteinPhase hβ n
  have h0 : bernsteinPhase β n 0 = 0 := bernsteinPhase_zero hβ n
  have hpi : bernsteinPhase β n Real.pi = n * Real.pi := bernsteinPhase_pi hβ n
  have hstep : ∀ m ≤ n, ∃ θ : Fin (m + 1) → ℝ,
      StrictMono θ ∧
      (∀ k : Fin (m + 1), θ k ∈ Set.Icc 0 Real.pi) ∧
      (∀ k : Fin (m + 1), bernsteinPhase β n (θ k) = k.val * Real.pi) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ ↦ 0, fun i j hij ↦ by omega,
        fun _ ↦ ⟨le_rfl, le_of_lt Real.pi_pos⟩,
        fun k ↦ by simp [Fin.eq_zero k, h0]⟩
    | succ m ih =>
      obtain ⟨θ, hmono, hmem, hval⟩ := ih (Nat.le_of_succ_le hm)
      set tlast := θ ⟨m, Nat.lt_succ_self m⟩
      have ht_mem : tlast ∈ Set.Icc 0 Real.pi := hmem ⟨m, Nat.lt_succ_self m⟩
      have ht_val : bernsteinPhase β n tlast = m * Real.pi := hval ⟨m, Nat.lt_succ_self m⟩
      have hivt : ((m + 1 : ℕ) : ℝ) * Real.pi ∈
          Set.Icc (bernsteinPhase β n tlast) (bernsteinPhase β n Real.pi) := by
        rw [ht_val, hpi]
        constructor
        · push_cast; linarith [Real.pi_pos]
        · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (le_of_lt Real.pi_pos)
      obtain ⟨tnew, htnew_mem, htnew_val⟩ :=
        intermediate_value_Icc ht_mem.2 hcont.continuousOn hivt
      have ht_lt : tlast < tnew := by
        rcases eq_or_lt_of_le htnew_mem.1 with heq | hlt
        · exfalso
          rw [← heq, ht_val] at htnew_val
          push_cast at htnew_val
          linarith [Real.pi_pos]
        · exact hlt
      let θ' : Fin (m + 2) → ℝ := Fin.snoc θ tnew
      refine ⟨θ', ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hij
          exfalso
          exact not_lt.mpr (Fin.le_last j) hij
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _
            simp only [θ', Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt (hmono.monotone (Nat.le_of_lt_succ i'.isLt)) ht_lt
          · intro hij
            simp only [θ', Fin.snoc_castSucc]
            exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp only [θ', Fin.snoc_last]
          exact ⟨le_trans ht_mem.1 htnew_mem.1, htnew_mem.2⟩
        · simp only [θ', Fin.snoc_castSucc]
          exact hmem k'
      · intro k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp only [θ', Fin.snoc_last, Fin.val_last]
          exact htnew_val
        · simp only [θ', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hval k'
  obtain ⟨θ, hmono, hmem, hval⟩ := hstep n le_rfl
  refine ⟨fun k ↦ Real.cos (θ k), ?_, ?_, ?_⟩
  · intro i j hij
    exact Real.strictAntiOn_cos (hmem i) (hmem j) (hmono hij)
  · intro k
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · intro k
    rw [bernsteinLPoly_div_sqrt_weight_cos hαβ n (hmem k), hval k, Real.cos_nat_mul_pi]
    ring

/-- The weighted uniform norm of `bernsteinLPoly β n` on `[-1, 1]` equals `bernsteinR β n`. -/
theorem bernstein_supNorm_eq {N n : ℕ}
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j)) :
    supNormOn (Set.Icc (-1) 1)
      (fun x ↦ (bernsteinLPoly β n).eval x / Real.sqrt (bernsteinWeight α x)) =
      bernsteinR β n := by
  apply supNormOn_eq_of_le_of_exists_eq
  · intro x hx
    set θ := Real.arccos x
    have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
    rw [← Real.cos_arccos hx.1 hx.2, bernsteinLPoly_div_sqrt_weight_cos hαβ n hθ]
    rw [abs_mul, abs_of_pos (bernsteinR_pos β n)]
    exact mul_le_of_le_one_right (le_of_lt (bernsteinR_pos β n)) (Real.abs_cos_le_one _)
  · obtain ⟨y, _, hymem, hyval⟩ := bernstein_exists_equiosc_nodes (n := n) hαβ
    refine ⟨y 0, hymem 0, ?_⟩
    rw [hyval 0]
    simp [abs_of_pos (bernsteinR_pos β n)]

/-- For even `N`, the analytic expression `bernsteinL α β n x` (Eq. (24)) is real-valued on
`[-1, 1]` and its real part attains the exact weighted uniform norm `bernsteinR β n`. -/
theorem bernsteinL_re_supNorm_eq {N n : ℕ} (hN : Even N)
    {α : Fin N → WithTop ℝ} {β : Fin N → ℝ}
    (hαβ : ∀ j, BernsteinPair (α j) (β j)) :
    (∀ x ∈ Set.Icc (-1) 1, (bernsteinL α β n x).im = 0) ∧
    supNormOn (Set.Icc (-1) 1)
      (fun x ↦ (bernsteinL α β n x).re / Real.sqrt (bernsteinWeight α x)) =
      bernsteinR β n := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [bernsteinL_eq_eval_bernsteinLPoly hN hαβ n hx, Complex.ofReal_im]
  · have hcongr : Set.EqOn
        (fun x ↦ (bernsteinL α β n x).re / Real.sqrt (bernsteinWeight α x))
        (fun x ↦ (bernsteinLPoly β n).eval x / Real.sqrt (bernsteinWeight α x))
        (Set.Icc (-1) 1) := by
      intro x hx
      dsimp only
      rw [bernsteinL_eq_eval_bernsteinLPoly hN hαβ n hx, Complex.ofReal_re]
    rw [supNormOn_congr hcongr, bernstein_supNorm_eq hαβ]

end Papers.arxiv_2507_15537
