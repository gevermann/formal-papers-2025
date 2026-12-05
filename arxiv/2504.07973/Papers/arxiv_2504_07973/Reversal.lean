module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import Papers.arxiv_2504_07973.Counts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reversal Symmetry of Ratio Digraphs and Population Symmetries

This module formalizes Section 5 and Theorem
`\label{population reversal main theorem}` of Vargas (arXiv:2504.07973):

1. **Birationality and chain correspondence equations**:
   `AGM.kStep_of_twoMulCurve` (length-2 advancement chain from $y^2 = 2x(1 + x^2)$),
   `AGM.kStep_of_quarticCurve` (length-2 backtracking chain from $\mu^4 = 1 - k^2$), the inverse
   birational maps `AGM.birational_twoMul_to_quartic` and `AGM.birational_quartic_to_twoMul`, and
   the Möbius intertwining identities `AGM.mobius_intertwine_twoMul_quartic` and
   `AGM.mobius_intertwine_twoMul_quartic_second`.
2. **Self-inverse contravariant involution $\sigma(k) = (1 - k)/(1 + k)$**:
   `AGM.sigmaFun`, `AGM.sigmaEquiv`, `AGM.kStep_sigma_iff`, `AGM.kGraphAntiAut`, and
   `AGM.kGraphAntiAut_isInvolutive`.
3. **Contravariant isomorphisms on $G_K$ and its advanceable/backtrackable subdigraphs**:
   `AGM.kGraphIsoReverse`, `AGM.kAdvSetGraphIsoReverse`, and `AGM.kAdvInfGraphIsoReverse`.
4. **Ratio-level reversal correspondences**:
   `AGM.sigmaEquiv_mem_kBackSet_iff`, `AGM.sigmaEquiv_mem_kAdvSet_iff`,
   `AGM.sigmaEquiv_mem_kBackInfSet_iff`, `AGM.sigmaEquiv_mem_kAdvInfSet_iff`,
   `AGM.sigmaEquiv_mem_kCycSet_iff`,
   `AGM.kAdvSet_eq_kAdvInfSet_iff_kBackSet_eq_kBackInfSet`,
   `AGM.kAdvSet_inter_kBackInfSet_eq_kCycSet_iff`, `AGM.kAdvSetEquivKBackSet`,
   `AGM.kAdvInfSetEquivKBackInfSet`, `AGM.card_kAdvSet_eq_card_kBackSet`, and
   `AGM.card_kAdvInfSet_eq_card_kBackInfSet`.
5. **Node-level reversal correspondences and main population reversal theorem**:
   `AGM.advSet_eq_advInfSet_iff_backSet_eq_backInfSet`,
   `AGM.advSet_inter_backInfSet_eq_cycSet_iff`, `AGM.advSetEquivBackSet`,
   `AGM.advInfSetEquivBackInfSet`, `AGM.card_advSet_eq_card_backSet`,
   `AGM.card_advInfSet_eq_card_backInfSet`, and `AGM.population_reversal_main_theorem`.

## Main declarations

- `AGM.kStep_of_twoMulCurve`, `AGM.kStep_of_quarticCurve`, `AGM.birational_twoMul_to_quartic`,
  `AGM.birational_quartic_to_twoMul`, `AGM.mobius_intertwine_twoMul_quartic`
- `AGM.sigmaFun`, `AGM.sigmaEquiv`, `AGM.kStep_sigma_iff`, `AGM.kGraphAntiAut`,
  `AGM.kGraphAntiAut_isInvolutive`
- `AGM.kGraphIsoReverse`, `AGM.kAdvSetGraphIsoReverse`, `AGM.kAdvInfGraphIsoReverse`
- `AGM.sigmaEquiv_mem_kBackSet_iff`, `AGM.sigmaEquiv_mem_kAdvSet_iff`,
  `AGM.sigmaEquiv_mem_kBackInfSet_iff`, `AGM.sigmaEquiv_mem_kAdvInfSet_iff`,
  `AGM.sigmaEquiv_mem_kCycSet_iff`,
  `AGM.kAdvSet_eq_kAdvInfSet_iff_kBackSet_eq_kBackInfSet`,
  `AGM.kAdvSet_inter_kBackInfSet_eq_kCycSet_iff`, `AGM.kAdvSetEquivKBackSet`,
  `AGM.kAdvInfSetEquivKBackInfSet`, `AGM.card_kAdvSet_eq_card_kBackSet`,
  `AGM.card_kAdvInfSet_eq_card_kBackInfSet`
- `AGM.advSet_eq_advInfSet_iff_backSet_eq_backInfSet`,
  `AGM.advSet_inter_backInfSet_eq_cycSet_iff`, `AGM.advSetEquivBackSet`,
  `AGM.advInfSetEquivBackInfSet`, `AGM.card_advSet_eq_card_backSet`,
  `AGM.card_advInfSet_eq_card_backInfSet`, `AGM.population_reversal_main_theorem`

## Source correspondence

- Compiled TeX source (`submission-with-bbl.tex`):
  - Section 5 (`\label{Reversal symmetry}`, lines 639–658):
    `AGM.kStep_of_twoMulCurve`, `AGM.kStep_of_quarticCurve`, `AGM.birational_twoMul_to_quartic`,
    `AGM.birational_quartic_to_twoMul`, `AGM.mobius_intertwine_twoMul_quartic`.
  - Section 5 (`\label{self-inverse switch}`, lines 662–669):
    `AGM.sigmaFun`, `AGM.sigmaEquiv`, `AGM.kStep_sigma_iff`, `AGM.kGraphAntiAut`,
    `AGM.kGraphAntiAut_isInvolutive`.
  - Section 5 (`\label{lambda-reversal}`, lines 675–681):
    `AGM.kGraphIsoReverse`, `AGM.kAdvSetGraphIsoReverse`, `AGM.kAdvInfGraphIsoReverse`.
  - Section 5 (`\label{T correspondences}`, lines 687–702):
    `AGM.kAdvSet_eq_kAdvInfSet_iff_kBackSet_eq_kBackInfSet`,
    `AGM.kAdvSet_inter_kBackInfSet_eq_kCycSet_iff`, `AGM.kAdvSetEquivKBackSet`,
    `AGM.kAdvInfSetEquivKBackInfSet`, `AGM.card_kAdvSet_eq_card_kBackSet`,
    `AGM.card_kAdvInfSet_eq_card_kBackInfSet`.
  - Section 5 (`\label{S correspondences}`, lines 705–716) and Section 1/7
    (`\label{population reversal main theorem}`, lines 326–333, 810–813):
    `AGM.advSet_eq_advInfSet_iff_backSet_eq_backInfSet`,
    `AGM.advSet_inter_backInfSet_eq_cycSet_iff`, `AGM.advSetEquivBackSet`,
    `AGM.advInfSetEquivBackInfSet`, `AGM.card_advSet_eq_card_backSet`,
    `AGM.card_advInfSet_eq_card_backInfSet`, `AGM.population_reversal_main_theorem`.

## Formalization Notes

None in the formalized statements. (In line 668 of `submission-with-bbl.tex`, the proof of Lemma
`\ref{self-inverse switch}` has a typographical index swap in
`σ(k₁)²(σ(k₂)+1)² - 4σ(k₁) = 4/((1+k₁)²(1+k₂)²) · (k₁²(k₂+1)² - 4k₁)`; the true algebraic
identity proved below is
`(1 + σ(k₂))² σ(k₁)² - 4 σ(k₂) = 4/((1+k₁)²(1+k₂)²) · ((1+k₁)² k₂² - 4k₁)`.)
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

namespace AGM

/-! ### Birationality and Chain Correspondence Equations -/

section BirationalChains

/-- Length-2 advancement chain in `G_K` produced by a point `(x, y)` on the curve
`y² = 2 x (1 + x²)` with `x² ∈ T_K`: `x² ↦_k 2x / (1 + x²) ↦_k ±2y / (x + 1)²`. -/
theorem kStep_of_twoMulCurve {K : Type*} [Field K] [NeZero (2 : K)] {x y : K}
    (hxy : y ^ 2 = 2 * x * (1 + x ^ 2)) (hx : x ^ 2 ∈ kSet K) :
    kStep K (x ^ 2) (2 * x / (1 + x ^ 2)) ∧
      kStep K (2 * x / (1 + x ^ 2)) (2 * y / (x + 1) ^ 2) ∧
      kStep K (2 * x / (1 + x ^ 2)) (-2 * y / (x + 1) ^ 2) := by
  have hx_ne := (mem_kSet_iff (x ^ 2)).mp hx
  have hx1 : 1 + x ^ 2 ≠ 0 := fun h ↦ hx_ne.2.2 (by linear_combination h)
  have hx_add1 : x + 1 ≠ 0 := by
    intro h
    apply hx_ne.2.1
    linear_combination (x - 1) * h
  have hstep1 : kStep K (x ^ 2) (2 * x / (1 + x ^ 2)) := by
    rw [kStep_iff]
    field_simp [hx1]
    ring
  have hstep2 : kStep K (2 * x / (1 + x ^ 2)) (2 * y / (x + 1) ^ 2) := by
    rw [kStep_iff]
    have hnum : 1 + 2 * x / (1 + x ^ 2) = (x + 1) ^ 2 / (1 + x ^ 2) := by
      field_simp [hx1]
      ring
    rw [hnum]
    calc
      ((x + 1) ^ 2 / (1 + x ^ 2)) ^ 2 * (2 * y / (x + 1) ^ 2) ^ 2
        = (4 * y ^ 2) / (1 + x ^ 2) ^ 2 := by
          field_simp [hx1, hx_add1]
          ring
      _ = (4 * (2 * x * (1 + x ^ 2))) / (1 + x ^ 2) ^ 2 := by rw [hxy]
      _ = 4 * (2 * x / (1 + x ^ 2)) := by
          field_simp [hx1]
  refine ⟨hstep1, hstep2, ?_⟩
  rw [kStep_iff] at hstep2 ⊢
  have hneg : (-2 * y / (x + 1) ^ 2) ^ 2 = (2 * y / (x + 1) ^ 2) ^ 2 := by ring
  rw [hneg]
  exact hstep2

/-- Length-2 backtracking chain in `G_K` produced by a point `(k, μ)` on the quartic curve
`μ⁴ = 1 - k²` with `k ∈ T_K`: `((1 ± μ)/(1 ∓ μ))² ↦_k (1 - μ²)/(1 + μ²) ↦_k k`. -/
theorem kStep_of_quarticCurve {K : Type*} [Field K] {k μ : K}
    (hkμ : μ ^ 4 = 1 - k ^ 2) (hk : k ∈ kSet K) :
    kStep K ((1 - μ ^ 2) / (1 + μ ^ 2)) k ∧
      kStep K (((1 + μ) / (1 - μ)) ^ 2) ((1 - μ ^ 2) / (1 + μ ^ 2)) ∧
      kStep K (((1 - μ) / (1 + μ)) ^ 2) ((1 - μ ^ 2) / (1 + μ ^ 2)) := by
  have hk_ne := (mem_kSet_iff k).mp hk
  have hμ4_ne : μ ^ 4 ≠ 0 := by
    rw [hkμ]
    have hfac : 1 - k ^ 2 = (1 - k) * (1 + k) := by ring
    rw [hfac]
    exact mul_ne_zero (fun h ↦ hk_ne.2.1 (by linear_combination -h))
      (fun h ↦ hk_ne.2.2 (by linear_combination h))
  have hμ2_ne_one : μ ^ 2 ≠ 1 := by
    intro h
    apply hk_ne.1
    have h4 : μ ^ 4 = 1 := by calc μ ^ 4 = (μ ^ 2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [h]
      _ = 1 := one_pow 2
    have hk2 : k ^ 2 = 0 := by linear_combination hkμ - h4
    exact sq_eq_zero_iff.mp hk2
  have hμ2_ne_neg_one : μ ^ 2 ≠ -1 := by
    intro h
    apply hk_ne.1
    have h4 : μ ^ 4 = 1 := by calc μ ^ 4 = (μ ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h]
      _ = 1 := neg_one_sq
    have hk2 : k ^ 2 = 0 := by linear_combination hkμ - h4
    exact sq_eq_zero_iff.mp hk2
  have h1μ2 : 1 + μ ^ 2 ≠ 0 := fun h ↦ hμ2_ne_neg_one (by linear_combination h)
  have hsub_μ : 1 - μ ≠ 0 := by
    intro h
    apply hμ2_ne_one
    linear_combination -(1 + μ) * h
  have hadd_μ : 1 + μ ≠ 0 := by
    intro h
    apply hμ2_ne_one
    linear_combination (μ - 1) * h
  have hstep_first : kStep K ((1 - μ ^ 2) / (1 + μ ^ 2)) k := by
    rw [kStep_iff]
    have h1 : 1 + (1 - μ ^ 2) / (1 + μ ^ 2) = 2 / (1 + μ ^ 2) := by
      field_simp [h1μ2]
      ring
    rw [h1]
    calc
      (2 / (1 + μ ^ 2)) ^ 2 * k ^ 2 = (4 * k ^ 2) / (1 + μ ^ 2) ^ 2 := by
        field_simp [h1μ2]
        ring
      _ = (4 * (1 - μ ^ 4)) / (1 + μ ^ 2) ^ 2 := by
        congr 1
        linear_combination 4 * hkμ
      _ = 4 * ((1 - μ ^ 2) / (1 + μ ^ 2)) := by
        field_simp [h1μ2]
        ring
  have hstep_plus : kStep K (((1 + μ) / (1 - μ)) ^ 2) ((1 - μ ^ 2) / (1 + μ ^ 2)) := by
    rw [kStep_iff]
    have h1 : 1 + ((1 + μ) / (1 - μ)) ^ 2 = 2 * (1 + μ ^ 2) / (1 - μ) ^ 2 := by
      field_simp [hsub_μ]
      ring
    rw [h1]
    field_simp [h1μ2, hsub_μ]
    ring
  have hstep_minus : kStep K (((1 - μ) / (1 + μ)) ^ 2) ((1 - μ ^ 2) / (1 + μ ^ 2)) := by
    rw [kStep_iff]
    have h1 : 1 + ((1 - μ) / (1 + μ)) ^ 2 = 2 * (1 + μ ^ 2) / (1 + μ) ^ 2 := by
      field_simp [hadd_μ]
      ring
    rw [h1]
    field_simp [h1μ2, hadd_μ]
    ring
  exact ⟨hstep_first, hstep_plus, hstep_minus⟩

/-- Forward birational map `(x, y) ↦ ((1 - x²)/(1 + x²), y/(1 + x²))` from `y² = 2x(1 + x²)` to
`μ⁴ = 1 - k²` and left-inverse property with respect to `(k, μ) ↦ (μ²/(1 + k), 2μ/(1 + k))`. -/
theorem birational_twoMul_to_quartic {K : Type*} [Field K] [NeZero (2 : K)] {x y : K}
    (hxy : y ^ 2 = 2 * x * (1 + x ^ 2)) (hx1 : 1 + x ^ 2 ≠ 0) :
    let k := (1 - x ^ 2) / (1 + x ^ 2)
    let μ := y / (1 + x ^ 2)
    μ ^ 4 = 1 - k ^ 2 ∧ 1 + k ≠ 0 ∧ μ ^ 2 / (1 + k) = x ∧ 2 * μ / (1 + k) = y := by
  dsimp only
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h1k : 1 + (1 - x ^ 2) / (1 + x ^ 2) = 2 / (1 + x ^ 2) := by
    field_simp [hx1]
    ring
  have h1k_ne : 1 + (1 - x ^ 2) / (1 + x ^ 2) ≠ 0 := by
    rw [h1k]
    exact div_ne_zero h2 hx1
  refine ⟨?_, h1k_ne, ?_, ?_⟩
  · calc
      (y / (1 + x ^ 2)) ^ 4 = (y ^ 2) ^ 2 / (1 + x ^ 2) ^ 4 := by
        field_simp [hx1]
      _ = (2 * x * (1 + x ^ 2)) ^ 2 / (1 + x ^ 2) ^ 4 := by rw [hxy]
      _ = 1 - ((1 - x ^ 2) / (1 + x ^ 2)) ^ 2 := by
        field_simp [hx1]
        ring
  · rw [h1k]
    calc
      (y / (1 + x ^ 2)) ^ 2 / (2 / (1 + x ^ 2))
        = y ^ 2 / (2 * (1 + x ^ 2)) := by field_simp [hx1, h2]
      _ = (2 * x * (1 + x ^ 2)) / (2 * (1 + x ^ 2)) := by rw [hxy]
      _ = x := by field_simp [hx1, h2]
  · rw [h1k]
    field_simp [hx1, h2]

/-- Inverse birational map `(k, μ) ↦ (μ²/(1 + k), 2μ/(1 + k))` from `μ⁴ = 1 - k²` to
`y² = 2x(1 + x²)` and right-inverse property with respect to
`(x, y) ↦ ((1 - x²)/(1 + x²), y/(1 + x²))`. -/
theorem birational_quartic_to_twoMul {K : Type*} [Field K] [NeZero (2 : K)] {k μ : K}
    (hkμ : μ ^ 4 = 1 - k ^ 2) (hk1 : 1 + k ≠ 0) :
    let x := μ ^ 2 / (1 + k)
    let y := 2 * μ / (1 + k)
    y ^ 2 = 2 * x * (1 + x ^ 2) ∧ 1 + x ^ 2 ≠ 0 ∧
      (1 - x ^ 2) / (1 + x ^ 2) = k ∧ y / (1 + x ^ 2) = μ := by
  dsimp only
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hx1_eq : 1 + (μ ^ 2 / (1 + k)) ^ 2 = 2 / (1 + k) := by
    calc
      1 + (μ ^ 2 / (1 + k)) ^ 2 = ((1 + k) ^ 2 + μ ^ 4) / (1 + k) ^ 2 := by
        field_simp [hk1]
      _ = ((1 + k) ^ 2 + (1 - k ^ 2)) / (1 + k) ^ 2 := by rw [hkμ]
      _ = 2 / (1 + k) := by
        field_simp [hk1]
        ring
  have hx1_ne : 1 + (μ ^ 2 / (1 + k)) ^ 2 ≠ 0 := by
    rw [hx1_eq]
    exact div_ne_zero h2 hk1
  refine ⟨?_, hx1_ne, ?_, ?_⟩
  · rw [hx1_eq]
    field_simp [hk1]
  · calc
      (1 - (μ ^ 2 / (1 + k)) ^ 2) / (1 + (μ ^ 2 / (1 + k)) ^ 2)
        = ((1 + k) ^ 2 - μ ^ 4) / ((1 + k) ^ 2 + μ ^ 4) := by field_simp [hk1, hx1_ne]
      _ = ((1 + k) ^ 2 - (1 - k ^ 2)) / ((1 + k) ^ 2 + (1 - k ^ 2)) := by rw [hkμ]
      _ = (2 * k * (1 + k)) / (2 * (1 + k)) := by congr 1 <;> ring
      _ = k := by field_simp [hk1, h2]
  · rw [hx1_eq]
    field_simp [hk1, h2]

/-- Möbius intertwining identity (first step): under `μ = y / (1 + x²)` with
`y² = 2x(1 + x²)`, the Möbius map `z ↦ (1 - z)/(1 + z)` sends `2x / (1 + x²)` to
`(1 - μ²) / (1 + μ²)`. -/
theorem mobius_intertwine_twoMul_quartic {K : Type*} [Field K] {x y : K}
    (hxy : y ^ 2 = 2 * x * (1 + x ^ 2)) (hx1 : 1 + x ^ 2 ≠ 0)
    (hx_step : 1 + 2 * x / (1 + x ^ 2) ≠ 0) :
    let μ := y / (1 + x ^ 2)
    (1 - 2 * x / (1 + x ^ 2)) / (1 + 2 * x / (1 + x ^ 2)) = (1 - μ ^ 2) / (1 + μ ^ 2) := by
  dsimp only
  have hden_eq :
      1 + (y / (1 + x ^ 2)) ^ 2 = (1 + x ^ 2) * (1 + 2 * x / (1 + x ^ 2)) / (1 + x ^ 2) := by
    calc
      1 + (y / (1 + x ^ 2)) ^ 2 = ((1 + x ^ 2) ^ 2 + y ^ 2) / (1 + x ^ 2) ^ 2 := by
        field_simp [hx1]
      _ = ((1 + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2)) / (1 + x ^ 2) ^ 2 := by rw [hxy]
      _ = (1 + x ^ 2) * (1 + 2 * x / (1 + x ^ 2)) / (1 + x ^ 2) := by
        field_simp [hx1]
  have hden_ne : 1 + (y / (1 + x ^ 2)) ^ 2 ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero (mul_ne_zero hx1 hx_step) hx1
  calc
    (1 - 2 * x / (1 + x ^ 2)) / (1 + 2 * x / (1 + x ^ 2))
      = ((1 + x ^ 2) ^ 2 - 2 * x * (1 + x ^ 2)) /
          ((1 + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2)) := by
        field_simp [hx1, hx_step]
    _ = ((1 + x ^ 2) ^ 2 - y ^ 2) / ((1 + x ^ 2) ^ 2 + y ^ 2) := by rw [hxy]
    _ = (1 - (y / (1 + x ^ 2)) ^ 2) / (1 + (y / (1 + x ^ 2)) ^ 2) := by
        field_simp [hx1, hden_ne]

/-- Möbius intertwining identity (second step): under `μ = y / (1 + x²)` with
`y² = 2x(1 + x²)`, `z ↦ (1 - z)/(1 + z)` sends `2y / (x + 1)²` to `((1 - μ)/(1 + μ))²` and
`-2y / (x + 1)²` to `((1 + μ)/(1 - μ))²`. -/
theorem mobius_intertwine_twoMul_quartic_second {K : Type*} [Field K] {x y : K}
    (hxy : y ^ 2 = 2 * x * (1 + x ^ 2)) (hx1 : 1 + x ^ 2 ≠ 0) (hx_add : x + 1 ≠ 0)
    (hy_plus : 1 + 2 * y / (x + 1) ^ 2 ≠ 0) (hy_minus : 1 + (-2 * y / (x + 1) ^ 2) ≠ 0) :
    let μ := y / (1 + x ^ 2)
    (1 - 2 * y / (x + 1) ^ 2) / (1 + 2 * y / (x + 1) ^ 2) = ((1 - μ) / (1 + μ)) ^ 2 ∧
      (1 - (-2 * y / (x + 1) ^ 2)) / (1 + (-2 * y / (x + 1) ^ 2)) =
        ((1 + μ) / (1 - μ)) ^ 2 := by
  dsimp only
  have h1pμ : 1 + y / (1 + x ^ 2) ≠ 0 := by
    intro h
    apply hy_plus
    have hy_eq : y = -(1 + x ^ 2) := by
      have h' : (1 + y / (1 + x ^ 2)) * (1 + x ^ 2) = 0 := by rw [h, zero_mul]
      field_simp [hx1] at h'
      linear_combination h'
    have hx_eq : x = 1 := by
      have hsq2 : y ^ 2 = (1 + x ^ 2) ^ 2 := by rw [hy_eq]; ring
      rw [hxy] at hsq2
      have hcancel : 2 * x = 1 + x ^ 2 := mul_right_cancel₀ hx1 (by linear_combination hsq2)
      have hsq : (x - 1) ^ 2 = 0 := by linear_combination -hcancel
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    subst hx_eq
    have hy_val : y = -2 := by rw [hy_eq]; ring
    rw [hy_val]
    field_simp [hx_add]
    ring
  have h1mμ : 1 - y / (1 + x ^ 2) ≠ 0 := by
    intro h
    apply hy_minus
    have hy_eq : y = 1 + x ^ 2 := by
      have h' : (1 - y / (1 + x ^ 2)) * (1 + x ^ 2) = 0 := by rw [h, zero_mul]
      field_simp [hx1] at h'
      linear_combination -h'
    have hx_eq : x = 1 := by
      have hsq2 : y ^ 2 = (1 + x ^ 2) ^ 2 := by rw [hy_eq]
      rw [hxy] at hsq2
      have hcancel : 2 * x = 1 + x ^ 2 := mul_right_cancel₀ hx1 (by linear_combination hsq2)
      have hsq : (x - 1) ^ 2 = 0 := by linear_combination -hcancel
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    subst hx_eq
    have hy_val : y = 2 := by rw [hy_eq]; ring
    rw [hy_val]
    field_simp [hx_add]
    ring
  refine ⟨?_, ?_⟩
  · calc
      (1 - 2 * y / (x + 1) ^ 2) / (1 + 2 * y / (x + 1) ^ 2)
        = ((x + 1) ^ 2 - 2 * y) / ((x + 1) ^ 2 + 2 * y) := by
          field_simp [hx_add, hy_plus]
      _ = ((1 + x ^ 2) * ((x + 1) ^ 2 - 2 * y)) /
            ((1 + x ^ 2) * ((x + 1) ^ 2 + 2 * y)) := by
          rw [mul_div_mul_left _ _ hx1]
      _ = ((1 + x ^ 2) ^ 2 - 2 * y * (1 + x ^ 2) + 2 * x * (1 + x ^ 2)) /
            ((1 + x ^ 2) ^ 2 + 2 * y * (1 + x ^ 2) + 2 * x * (1 + x ^ 2)) := by
          congr 1 <;> ring
      _ = ((1 + x ^ 2) ^ 2 - 2 * y * (1 + x ^ 2) + y ^ 2) /
            ((1 + x ^ 2) ^ 2 + 2 * y * (1 + x ^ 2) + y ^ 2) := by rw [← hxy]
      _ = ((1 - y / (1 + x ^ 2)) / (1 + y / (1 + x ^ 2))) ^ 2 := by
          field_simp [hx1, h1pμ]
          ring
  · calc
      (1 - (-2 * y / (x + 1) ^ 2)) / (1 + (-2 * y / (x + 1) ^ 2))
        = ((x + 1) ^ 2 + 2 * y) / ((x + 1) ^ 2 - 2 * y) := by
          field_simp [hx_add, hy_minus]
          ring
      _ = ((1 + x ^ 2) * ((x + 1) ^ 2 + 2 * y)) /
            ((1 + x ^ 2) * ((x + 1) ^ 2 - 2 * y)) := by
          rw [mul_div_mul_left _ _ hx1]
      _ = ((1 + x ^ 2) ^ 2 + 2 * y * (1 + x ^ 2) + 2 * x * (1 + x ^ 2)) /
            ((1 + x ^ 2) ^ 2 - 2 * y * (1 + x ^ 2) + 2 * x * (1 + x ^ 2)) := by
          congr 1 <;> ring
      _ = ((1 + x ^ 2) ^ 2 + 2 * y * (1 + x ^ 2) + y ^ 2) /
            ((1 + x ^ 2) ^ 2 - 2 * y * (1 + x ^ 2) + y ^ 2) := by rw [← hxy]
      _ = ((1 + y / (1 + x ^ 2)) / (1 - y / (1 + x ^ 2))) ^ 2 := by
          field_simp [hx1, h1mμ]
          ring

end BirationalChains

/-! ### Self-Inverse Switch and Contravariant Isomorphisms on $G_K$ -/

section SelfInverseSwitch

/-- The Möbius map `σ(k) = (1 - k) / (1 + k)` on a field `K`. -/
def sigmaFun {K : Type*} [Field K] (k : K) : K :=
  (1 - k) / (1 + k)

/-- Definitional unfolding of `AGM.sigmaFun`. -/
lemma sigmaFun_def {K : Type*} [Field K] (k : K) :
    sigmaFun k = (1 - k) / (1 + k) := rfl

/-- Over a field `K` with `2 ≠ 0`, `σ` is an involution on `K \ {-1}`. -/
theorem sigmaFun_sigmaFun {K : Type*} [Field K] [NeZero (2 : K)] {k : K} (hk : 1 + k ≠ 0) :
    sigmaFun (sigmaFun k) = k := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  dsimp only [sigmaFun]
  have hden : 1 + (1 - k) / (1 + k) = 2 / (1 + k) := by
    field_simp [hk]
    ring
  rw [hden]
  field_simp [hk, h2]
  ring

/-- Over a field `K` with `2 ≠ 0`, `σ(k) ∈ T_K` if and only if `k ∈ T_K`. -/
theorem sigmaFun_mem_kSet_iff {K : Type*} [Field K] [NeZero (2 : K)] {k : K} :
    sigmaFun k ∈ kSet K ↔ k ∈ kSet K := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  constructor
  · intro hs
    have hs_ne := (mem_kSet_iff (sigmaFun k)).mp hs
    have hk1 : 1 + k ≠ 0 := by
      intro h0
      apply hs_ne.1
      simp [sigmaFun, h0]
    have hinv : sigmaFun (sigmaFun k) = k := sigmaFun_sigmaFun hk1
    rw [← hinv]
    have hs1 : 1 + sigmaFun k ≠ 0 := fun h0 ↦ hs_ne.2.2 (by linear_combination h0)
    refine ⟨div_ne_zero (fun h ↦ hs_ne.2.1 (by linear_combination -h)) hs1, ?_, ?_⟩
    · intro h1
      have h1' : sigmaFun (sigmaFun k) = 1 := h1
      rw [hinv] at h1'
      apply hs_ne.1
      simp [sigmaFun, h1']
    · intro hm1
      have hm1' : sigmaFun (sigmaFun k) = -1 := hm1
      rw [hinv] at hm1'
      exact hk1 (by linear_combination hm1')
  · intro hk
    have hk_ne := (mem_kSet_iff k).mp hk
    have hk1 : 1 + k ≠ 0 := fun h ↦ hk_ne.2.2 (by linear_combination h)
    have hsub : 1 - k ≠ 0 := fun h ↦ hk_ne.2.1 (by linear_combination -h)
    refine ⟨div_ne_zero hsub hk1, ?_, ?_⟩
    · intro h1
      dsimp only [sigmaFun] at h1
      rw [div_eq_one_iff_eq hk1] at h1
      have h2k : 2 * k = 0 := by linear_combination -h1
      exact hk_ne.1 ((mul_eq_zero.mp h2k).resolve_left h2)
    · intro hm1
      dsimp only [sigmaFun] at hm1
      have h1' : ((1 - k) / (1 + k)) * (1 + k) = (-1) * (1 + k) := by rw [hm1]
      rw [div_mul_cancel₀ _ hk1] at h1'
      exact h2 (by linear_combination h1')

/-- **Lemma `\ref{self-inverse switch}` (involution on `T_K`)**: the self-inverse bijection
`σ : T_K ≃ T_K` given by `k ↦ (1 - k) / (1 + k)`. -/
def sigmaEquiv (K : Type*) [Field K] [NeZero (2 : K)] : kSet K ≃ kSet K where
  toFun k := ⟨sigmaFun k.1, sigmaFun_mem_kSet_iff.mpr k.2⟩
  invFun k := ⟨sigmaFun k.1, sigmaFun_mem_kSet_iff.mpr k.2⟩
  left_inv k := by
    ext
    have hk1 : 1 + k.1 ≠ 0 := fun h ↦ ((mem_kSet_iff k.1).mp k.2).2.2 (by linear_combination h)
    exact sigmaFun_sigmaFun hk1
  right_inv k := by
    ext
    have hk1 : 1 + k.1 ≠ 0 := fun h ↦ ((mem_kSet_iff k.1).mp k.2).2.2 (by linear_combination h)
    exact sigmaFun_sigmaFun hk1

@[simp]
theorem sigmaEquiv_apply_coe {K : Type*} [Field K] [NeZero (2 : K)] (k : kSet K) :
    (sigmaEquiv K k : K) = (1 - k.1) / (1 + k.1) := rfl

@[simp]
theorem sigmaEquiv_symm_eq {K : Type*} [Field K] [NeZero (2 : K)] :
    (sigmaEquiv K).symm = sigmaEquiv K := rfl

@[simp]
theorem sigmaEquiv_apply_apply {K : Type*} [Field K] [NeZero (2 : K)] (k : kSet K) :
    sigmaEquiv K (sigmaEquiv K k) = k :=
  (sigmaEquiv K).left_inv k

/-- **Lemma `\ref{self-inverse switch}` (step reversal)**: over a field `K` with `2 ≠ 0`,
`σ(k₂) ↦_k σ(k₁)` if and only if `k₁ ↦_k k₂`. -/
theorem kStep_sigma_iff {K : Type*} [Field K] [NeZero (2 : K)] (k₁ k₂ : kSet K) :
    kStep K (sigmaEquiv K k₂).1 (sigmaEquiv K k₁).1 ↔ kStep K k₁.1 k₂.1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hk1 : 1 + k₁.1 ≠ 0 := fun h ↦ ((mem_kSet_iff k₁.1).mp k₁.2).2.2 (by linear_combination h)
  have hk2 : 1 + k₂.1 ≠ 0 := fun h ↦ ((mem_kSet_iff k₂.1).mp k₂.2).2.2 (by linear_combination h)
  have hden : (1 + k₁.1) ^ 2 * (1 + k₂.1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk1) (pow_ne_zero 2 hk2)
  have hid :
      (1 + (sigmaEquiv K k₂).1) ^ 2 * (sigmaEquiv K k₁).1 ^ 2 - 4 * (sigmaEquiv K k₂).1 =
        (4 / ((1 + k₁.1) ^ 2 * (1 + k₂.1) ^ 2)) *
          ((1 + k₁.1) ^ 2 * k₂.1 ^ 2 - 4 * k₁.1) := by
    simp only [sigmaEquiv_apply_coe]
    field_simp [hk1, hk2]
    ring
  simp only [kStep_iff]
  constructor
  · intro h
    have h0 :
        (1 + (sigmaEquiv K k₂).1) ^ 2 * (sigmaEquiv K k₁).1 ^ 2 - 4 * (sigmaEquiv K k₂).1 = 0 :=
      sub_eq_zero.mpr h
    rw [hid, mul_eq_zero, div_eq_zero_iff] at h0
    rcases h0 with (h40 | hden0) | hrhs
    · exact absurd h40 h4
    · exact absurd hden0 hden
    · exact sub_eq_zero.mp hrhs
  · intro h
    have h0 : (1 + k₁.1) ^ 2 * k₂.1 ^ 2 - 4 * k₁.1 = 0 := sub_eq_zero.mpr h
    have hlhs :
        (1 + (sigmaEquiv K k₂).1) ^ 2 * (sigmaEquiv K k₁).1 ^ 2 - 4 * (sigmaEquiv K k₂).1 = 0 := by
      rw [hid, h0, mul_zero]
    exact sub_eq_zero.mp hlhs

/-- The involutive contravariant automorphism `σ` of `G_K = kGraph K`. -/
def kGraphAntiAut (K : Type*) [Field K] [NeZero (2 : K)] : (kGraph K).AntiAut where
  toEquiv := sigmaEquiv K
  map_rel_iff' := by
    intro k₁ k₂
    change kStep K (sigmaEquiv K k₂).1 (sigmaEquiv K k₁).1 ↔ kStep K k₁.1 k₂.1
    exact kStep_sigma_iff k₁ k₂

/-- `kGraphAntiAut K` is involutive. -/
theorem kGraphAntiAut_isInvolutive (K : Type*) [Field K] [NeZero (2 : K)] :
    (kGraphAntiAut K).IsInvolutive :=
  sigmaEquiv_apply_apply

/-- **Corollary `\ref{lambda-reversal}` (global graph)**: `G_K` is isomorphic to its own
reversal `(G_K).reverse`. -/
def kGraphIsoReverse (K : Type*) [Field K] [NeZero (2 : K)] :
    (kGraph K).Iso (kGraph K).reverse :=
  kGraphAntiAut K

/-- **Corollary `\ref{lambda-reversal}` (finite-depth subgraphs)**: `(G_K^{\mathrm{adv}_n}).reverse`
is isomorphic to `G_K^{\mathrm{back}_n}` for every `n : ℕ`. -/
def kAdvSetGraphIsoReverse (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    (((kGraph K).induce (kAdvSet K n)).reverse).Iso ((kGraph K).induce (kBackSet K n)) :=
  Digraph.Iso.induceAdvSetReverse (kGraphAntiAut K) n

/-- **Corollary `\ref{lambda-reversal}` (indefinite subgraphs)**:
`(G_K^{\mathrm{adv}_\infty}).reverse` is isomorphic to `G_K^{\mathrm{back}_\infty}`. -/
def kAdvInfGraphIsoReverse (K : Type*) [Field K] [NeZero (2 : K)] :
    (((kGraph K).induce (kAdvInfSet K)).reverse).Iso ((kGraph K).induce (kBackInfSet K)) :=
  Digraph.Iso.induceAdvInfReverse (kGraphAntiAut K)

end SelfInverseSwitch

/-! ### Ratio-Level Reversal Correspondences -/

section RatioCorrespondences

/-- `σ(k) ∈ T_K^{\mathrm{back}_n}` if and only if `k ∈ T_K^{\mathrm{adv}_n}`. -/
theorem sigmaEquiv_mem_kBackSet_iff {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (k : kSet K) :
    sigmaEquiv K k ∈ kBackSet K n ↔ k ∈ kAdvSet K n :=
  Digraph.Iso.mem_backSet_reverse_iff (kGraphAntiAut K)

/-- `σ(k) ∈ T_K^{\mathrm{adv}_n}` if and only if `k ∈ T_K^{\mathrm{back}_n}`. -/
theorem sigmaEquiv_mem_kAdvSet_iff {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (k : kSet K) :
    sigmaEquiv K k ∈ kAdvSet K n ↔ k ∈ kBackSet K n :=
  Digraph.Iso.mem_advSet_reverse_iff (kGraphAntiAut K)

/-- `σ(k) ∈ T_K^{\mathrm{back}_\infty}` if and only if `k ∈ T_K^{\mathrm{adv}_\infty}`. -/
theorem sigmaEquiv_mem_kBackInfSet_iff {K : Type*} [Field K] [NeZero (2 : K)] (k : kSet K) :
    sigmaEquiv K k ∈ kBackInfSet K ↔ k ∈ kAdvInfSet K := by
  simp only [mem_kBackInfSet_iff, mem_kAdvInfSet_iff]
  exact forall_congr' fun n ↦ sigmaEquiv_mem_kBackSet_iff n k

/-- `σ(k) ∈ T_K^{\mathrm{adv}_\infty}` if and only if `k ∈ T_K^{\mathrm{back}_\infty}`. -/
theorem sigmaEquiv_mem_kAdvInfSet_iff {K : Type*} [Field K] [NeZero (2 : K)] (k : kSet K) :
    sigmaEquiv K k ∈ kAdvInfSet K ↔ k ∈ kBackInfSet K := by
  simp only [mem_kAdvInfSet_iff, mem_kBackInfSet_iff]
  exact forall_congr' fun n ↦ sigmaEquiv_mem_kAdvSet_iff n k

/-- `σ` preserves `T_K^{\mathrm{cyc}}`: `σ(k) ∈ T_K^{\mathrm{cyc}} ↔ k ∈ T_K^{\mathrm{cyc}}`. -/
theorem sigmaEquiv_mem_kCycSet_iff {K : Type*} [Field K] [NeZero (2 : K)] (k : kSet K) :
    sigmaEquiv K k ∈ kCycSet K ↔ k ∈ kCycSet K := by
  simp only [mem_kCycSet_iff, sigmaEquiv_mem_kAdvInfSet_iff, sigmaEquiv_mem_kBackInfSet_iff]
  exact and_comm

/-- **Corollary `\ref{T correspondences}` (part 1)**: for every `n : ℕ`,
`T_K^{\mathrm{adv}_n} = T_K^{\mathrm{adv}_\infty}` if and only if
`T_K^{\mathrm{back}_n} = T_K^{\mathrm{back}_\infty}`. -/
theorem kAdvSet_eq_kAdvInfSet_iff_kBackSet_eq_kBackInfSet (K : Type*) [Field K] [NeZero (2 : K)]
    (n : ℕ) :
    kAdvSet K n = kAdvInfSet K ↔ kBackSet K n = kBackInfSet K := by
  simp only [Set.ext_iff]
  constructor
  · intro h k
    rw [← sigmaEquiv_mem_kAdvSet_iff, ← sigmaEquiv_mem_kAdvInfSet_iff]
    exact h (sigmaEquiv K k)
  · intro h k
    rw [← sigmaEquiv_mem_kBackSet_iff, ← sigmaEquiv_mem_kBackInfSet_iff]
    exact h (sigmaEquiv K k)

/-- **Corollary `\ref{T correspondences}` (part 2)**: for every `n : ℕ`,
`T_K^{\mathrm{adv}_n} ∩ T_K^{\mathrm{back}_\infty} = T_K^{\mathrm{cyc}}` if and only if
`T_K^{\mathrm{back}_n} ∩ T_K^{\mathrm{adv}_\infty} = T_K^{\mathrm{cyc}}`. -/
theorem kAdvSet_inter_kBackInfSet_eq_kCycSet_iff (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    kAdvSet K n ∩ kBackInfSet K = kCycSet K ↔ kBackSet K n ∩ kAdvInfSet K = kCycSet K := by
  simp only [Set.ext_iff, Set.mem_inter_iff]
  constructor
  · intro h k
    have hk := h (sigmaEquiv K k)
    rwa [sigmaEquiv_mem_kAdvSet_iff, sigmaEquiv_mem_kBackInfSet_iff,
      sigmaEquiv_mem_kCycSet_iff] at hk
  · intro h k
    have hk := h (sigmaEquiv K k)
    rwa [sigmaEquiv_mem_kBackSet_iff, sigmaEquiv_mem_kAdvInfSet_iff,
      sigmaEquiv_mem_kCycSet_iff] at hk

/-- Explicit bijection `T_K^{\mathrm{adv}_n} ≃ T_K^{\mathrm{back}_n}` induced by `σ`. -/
def kAdvSetEquivKBackSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    kAdvSet K n ≃ kBackSet K n where
  toFun k := ⟨sigmaEquiv K k.1, (sigmaEquiv_mem_kBackSet_iff n k.1).mpr k.2⟩
  invFun k := ⟨sigmaEquiv K k.1, (sigmaEquiv_mem_kAdvSet_iff n k.1).mpr k.2⟩
  left_inv k := Subtype.ext (sigmaEquiv_apply_apply k.1)
  right_inv k := Subtype.ext (sigmaEquiv_apply_apply k.1)

@[simp]
theorem kAdvSetEquivKBackSet_apply_coe {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ)
    (k : kAdvSet K n) :
    ((kAdvSetEquivKBackSet K n k : kSet K)) = sigmaEquiv K k.1 := rfl

@[simp]
theorem kAdvSetEquivKBackSet_symm_apply_coe {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ)
    (k : kBackSet K n) :
    (((kAdvSetEquivKBackSet K n).symm k : kSet K)) = sigmaEquiv K k.1 := rfl

/-- Explicit bijection `T_K^{\mathrm{adv}_\infty} ≃ T_K^{\mathrm{back}_\infty}` induced by `σ`. -/
def kAdvInfSetEquivKBackInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    kAdvInfSet K ≃ kBackInfSet K where
  toFun k := ⟨sigmaEquiv K k.1, (sigmaEquiv_mem_kBackInfSet_iff k.1).mpr k.2⟩
  invFun k := ⟨sigmaEquiv K k.1, (sigmaEquiv_mem_kAdvInfSet_iff k.1).mpr k.2⟩
  left_inv k := Subtype.ext (sigmaEquiv_apply_apply k.1)
  right_inv k := Subtype.ext (sigmaEquiv_apply_apply k.1)

@[simp]
theorem kAdvInfSetEquivKBackInfSet_apply_coe {K : Type*} [Field K] [NeZero (2 : K)]
    (k : kAdvInfSet K) :
    ((kAdvInfSetEquivKBackInfSet K k : kSet K)) = sigmaEquiv K k.1 := rfl

@[simp]
theorem kAdvInfSetEquivKBackInfSet_symm_apply_coe {K : Type*} [Field K] [NeZero (2 : K)]
    (k : kBackInfSet K) :
    (((kAdvInfSetEquivKBackInfSet K).symm k : kSet K)) = sigmaEquiv K k.1 := rfl

/-- **Corollary `\ref{T correspondences}` (part 3, finite depth)**:
`|T_K^{\mathrm{adv}_n}| = |T_K^{\mathrm{back}_n}|` for all `n : ℕ`. -/
theorem card_kAdvSet_eq_card_kBackSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    Nat.card (kAdvSet K n) = Nat.card (kBackSet K n) :=
  Nat.card_congr (kAdvSetEquivKBackSet K n)

/-- **Corollary `\ref{T correspondences}` (part 3, indefinite)**:
`|T_K^{\mathrm{adv}_\infty}| = |T_K^{\mathrm{back}_\infty}|`. -/
theorem card_kAdvInfSet_eq_card_kBackInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    Nat.card (kAdvInfSet K) = Nat.card (kBackInfSet K) :=
  Nat.card_congr (kAdvInfSetEquivKBackInfSet K)

/-- Finiteness equivalence in Corollary `\ref{T correspondences}` (part 3, finite depth). -/
theorem finite_kAdvSet_iff_finite_kBackSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    (kAdvSet K n).Finite ↔ (kBackSet K n).Finite :=
  Equiv.finite_iff (kAdvSetEquivKBackSet K n)

/-- Finiteness equivalence in Corollary `\ref{T correspondences}` (part 3, indefinite). -/
theorem finite_kAdvInfSet_iff_finite_kBackInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    (kAdvInfSet K).Finite ↔ (kBackInfSet K).Finite :=
  Equiv.finite_iff (kAdvInfSetEquivKBackInfSet K)

end RatioCorrespondences

/-! ### Node-Level Reversal Correspondences and Population Reversal Main Theorem -/

section NodeCorrespondences

private theorem advSet_eq_advInfSet_iff_k (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    advSet K n = advInfSet K ↔ kAdvSet K n = kAdvInfSet K := by
  simp only [Set.ext_iff]
  constructor
  · intro h k
    have hu := h (nodeOfUnitK (1 : Kˣ) k)
    simp only [mem_advSet_iff_ratioOfNode_mem_kAdvSet,
      mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet, ratioOfNode_nodeOfUnitK] at hu
    exact hu
  · intro h u
    rw [mem_advSet_iff_ratioOfNode_mem_kAdvSet, mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet]
    exact h (ratioOfNode u)

private theorem backSet_eq_backInfSet_iff_k (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    backSet K n = backInfSet K ↔ kBackSet K n = kBackInfSet K := by
  simp only [Set.ext_iff]
  constructor
  · intro h k
    have hu := h (nodeOfUnitK (1 : Kˣ) k)
    simp only [mem_backSet_iff_ratioOfNode_mem_kBackSet,
      mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet, ratioOfNode_nodeOfUnitK] at hu
    exact hu
  · intro h u
    rw [mem_backSet_iff_ratioOfNode_mem_kBackSet, mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet]
    exact h (ratioOfNode u)

private theorem advSet_inter_backInfSet_eq_cycSet_iff_k (K : Type*) [Field K] [NeZero (2 : K)]
    (n : ℕ) :
    advSet K n ∩ backInfSet K = cycSet K ↔ kAdvSet K n ∩ kBackInfSet K = kCycSet K := by
  simp only [Set.ext_iff, Set.mem_inter_iff]
  constructor
  · intro h k
    have hu := h (nodeOfUnitK (1 : Kˣ) k)
    simp only [mem_advSet_iff_ratioOfNode_mem_kAdvSet,
      mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet,
      mem_cycSet_iff_ratioOfNode_mem_kCycSet, ratioOfNode_nodeOfUnitK] at hu
    exact hu
  · intro h u
    rw [mem_advSet_iff_ratioOfNode_mem_kAdvSet,
      mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet,
      mem_cycSet_iff_ratioOfNode_mem_kCycSet]
    exact h (ratioOfNode u)

private theorem backSet_inter_advInfSet_eq_cycSet_iff_k (K : Type*) [Field K] [NeZero (2 : K)]
    (n : ℕ) :
    backSet K n ∩ advInfSet K = cycSet K ↔ kBackSet K n ∩ kAdvInfSet K = kCycSet K := by
  simp only [Set.ext_iff, Set.mem_inter_iff]
  constructor
  · intro h k
    have hu := h (nodeOfUnitK (1 : Kˣ) k)
    simp only [mem_backSet_iff_ratioOfNode_mem_kBackSet,
      mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet,
      mem_cycSet_iff_ratioOfNode_mem_kCycSet, ratioOfNode_nodeOfUnitK] at hu
    exact hu
  · intro h u
    rw [mem_backSet_iff_ratioOfNode_mem_kBackSet,
      mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet,
      mem_cycSet_iff_ratioOfNode_mem_kCycSet]
    exact h (ratioOfNode u)

/-- **Corollary `\ref{S correspondences}` (part 1)**: over any field `K` with `2 ≠ 0` and any
`n : ℕ`, `S_K^{\mathrm{adv}_n} = S_K^{\mathrm{adv}_\infty}` if and only if
`S_K^{\mathrm{back}_n} = S_K^{\mathrm{back}_\infty}`. -/
theorem advSet_eq_advInfSet_iff_backSet_eq_backInfSet (K : Type*) [Field K] [NeZero (2 : K)]
    (n : ℕ) :
    advSet K n = advInfSet K ↔ backSet K n = backInfSet K := by
  rw [advSet_eq_advInfSet_iff_k, backSet_eq_backInfSet_iff_k]
  exact kAdvSet_eq_kAdvInfSet_iff_kBackSet_eq_kBackInfSet K n

/-- **Corollary `\ref{S correspondences}` (part 2)**: over any field `K` with `2 ≠ 0` and any
`n : ℕ`, `S_K^{\mathrm{adv}_n} ∩ S_K^{\mathrm{back}_\infty} = S_K^{\mathrm{cyc}}` if and only if
`S_K^{\mathrm{back}_n} ∩ S_K^{\mathrm{adv}_\infty} = S_K^{\mathrm{cyc}}`. -/
theorem advSet_inter_backInfSet_eq_cycSet_iff (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    advSet K n ∩ backInfSet K = cycSet K ↔ backSet K n ∩ advInfSet K = cycSet K := by
  rw [advSet_inter_backInfSet_eq_cycSet_iff_k, backSet_inter_advInfSet_eq_cycSet_iff_k]
  exact kAdvSet_inter_kBackInfSet_eq_kCycSet_iff K n

/-- Explicit bijection `S_K^{\mathrm{adv}_n} ≃ S_K^{\mathrm{back}_n}` obtained by combining
`S_K^{\mathrm{adv}_n} ≃ Kˣ × T_K^{\mathrm{adv}_n}`,
`σ : T_K^{\mathrm{adv}_n} ≃ T_K^{\mathrm{back}_n}`, and
`S_K^{\mathrm{back}_n} ≃ Kˣ × T_K^{\mathrm{back}_n}`. -/
def advSetEquivBackSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    advSet K n ≃ backSet K n :=
  (advSetEquivUnitsProdKAdvSet K n).trans
    (((Equiv.refl Kˣ).prodCongr (kAdvSetEquivKBackSet K n)).trans
      (backSetEquivUnitsProdKBackSet K n).symm)

/-- Explicit bijection `S_K^{\mathrm{adv}_\infty} ≃ S_K^{\mathrm{back}_\infty}`. -/
def advInfSetEquivBackInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    advInfSet K ≃ backInfSet K :=
  (advInfSetEquivUnitsProdKAdvInfSet K).trans
    (((Equiv.refl Kˣ).prodCongr (kAdvInfSetEquivKBackInfSet K)).trans
      (backInfSetEquivUnitsProdKBackInfSet K).symm)

/-- **Corollary `\ref{S correspondences}` (part 3, finite depth)**:
`|S_K^{\mathrm{adv}_n}| = |S_K^{\mathrm{back}_n}|` for all `n : ℕ`. -/
theorem card_advSet_eq_card_backSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    Nat.card (advSet K n) = Nat.card (backSet K n) :=
  Nat.card_congr (advSetEquivBackSet K n)

/-- **Corollary `\ref{S correspondences}` (part 3, indefinite)**:
`|S_K^{\mathrm{adv}_\infty}| = |S_K^{\mathrm{back}_\infty}|`. -/
theorem card_advInfSet_eq_card_backInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    Nat.card (advInfSet K) = Nat.card (backInfSet K) :=
  Nat.card_congr (advInfSetEquivBackInfSet K)

/-- Finiteness equivalence in Corollary `\ref{S correspondences}` (part 3, finite depth). -/
theorem finite_advSet_iff_finite_backSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    (advSet K n).Finite ↔ (backSet K n).Finite :=
  Equiv.finite_iff (advSetEquivBackSet K n)

/-- Finiteness equivalence in Corollary `\ref{S correspondences}` (part 3, indefinite). -/
theorem finite_advInfSet_iff_finite_backInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    (advInfSet K).Finite ↔ (backInfSet K).Finite :=
  Equiv.finite_iff (advInfSetEquivBackInfSet K)

/-- **Theorem `\label{population reversal main theorem}`**: for any finite field `F` of odd order
`q`,
1. for all `n : ℕ`, `S_F^{\mathrm{adv}_n} = S_F^{\mathrm{adv}_\infty} ↔
   S_F^{\mathrm{back}_n} = S_F^{\mathrm{back}_\infty}`;
2. for all `n : ℕ`, `S_F^{\mathrm{adv}_n} ∩ S_F^{\mathrm{back}_\infty} = S_F^{\mathrm{cyc}} ↔
   S_F^{\mathrm{back}_n} ∩ S_F^{\mathrm{adv}_\infty} = S_F^{\mathrm{cyc}}`;
3. `|S_F^{\mathrm{adv}_\infty}| = |S_F^{\mathrm{back}_\infty}|` and
   `|S_F^{\mathrm{adv}_n}| = |S_F^{\mathrm{back}_n}|` for all `n : ℕ`. -/
theorem population_reversal_main_theorem (F : Type*) [Field F] [Finite F]
    (hodd : Nat.card F % 2 = 1) :
    (∀ n : ℕ, advSet F n = advInfSet F ↔ backSet F n = backInfSet F) ∧
      (∀ n : ℕ, advSet F n ∩ backInfSet F = cycSet F ↔ backSet F n ∩ advInfSet F = cycSet F) ∧
      Nat.card (advInfSet F) = Nat.card (backInfSet F) ∧
      ∀ n : ℕ, Nat.card (advSet F n) = Nat.card (backSet F n) := by
  have : NeZero (2 : F) := neZero_two_of_odd_card hodd
  exact ⟨fun n ↦ advSet_eq_advInfSet_iff_backSet_eq_backInfSet F n,
    fun n ↦ advSet_inter_backInfSet_eq_cycSet_iff F n,
    card_advInfSet_eq_card_backInfSet F,
    fun n ↦ card_advSet_eq_card_backSet F n⟩

end NodeCorrespondences

end AGM

end Papers.arxiv_2504_07973

end
