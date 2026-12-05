module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14392.Defs
public import Papers.arxiv_2505_14392.GammaKernel
public import Papers.arxiv_2505_14392.PochhammerBridge
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2505_14392.GammaBounds

/-!
# Shared Gamma-Kernel Series Accelerations and Certificate Discrepancy Witness

This module proves under standard Lean axioms the shared rate-`-1/4` and rate-`+1/4` iterated
Wilf–Zeilberger evaluations of `gammaKernelSum`, their rising-factorial series expansions, and the
secondary WZ certificate discrepancy witness from John M. Campbell, *An iterative approach toward
hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.sec31_secondary_certificate_erratum`: disproof of the literal
  secondary certificate equation `F = \mathcal{R} \mathcal{G}` (`IterativeV227.tex`, line 804) on
  the Example 1 parameter tuple `(a, b, c, d, e, f, n) = (1/3, 1/3, 2/3, 0, -1/2, 1/2, 2/3)`.
* `Papers.arxiv_2505_14392.thm1KernelPoly`,
  `Papers.arxiv_2505_14392.gammaKernelSum_hasSum_thm1`,
  `Papers.arxiv_2505_14392.gammaKernelSum_pochhammer_thm1`: rate-`-1/4` iterated WZ evaluation of
  `gammaKernelSum` along `(u₁ + j, u₂, l₁ + 2j, l₂ + j)` and its Pochhammer expansion.
* `Papers.arxiv_2505_14392.thm4KernelPoly`,
  `Papers.arxiv_2505_14392.gammaKernelSum_hasSum_thm4`,
  `Papers.arxiv_2505_14392.gammaKernelSum_pochhammer_thm4`: rate-`+1/4` iterated WZ evaluation of
  `gammaKernelSum` along `(u₁, u₂, l₁ + j, l₂ + j)` and its Pochhammer expansion.

## Source correspondence

* Section 3.1 (`IterativeV227.tex`, lines 800–804): `sec31_secondary_certificate_erratum`.
* Sections 4.1–4.2 (`IterativeV227.tex`, lines 1034–1874): shared Pochhammer-kernel accelerations
  powering Theorems 1–4 (`BivariateTheorems.lean` and `BivariateThm4.lean`).
-/

public section

namespace Papers.arxiv_2505_14392

open Filter Topology

/-! ### Helpers and secondary WZ certificate discrepancy witness -/

private theorem nat_succ_iterate_zero (i : ℕ) : (Nat.succ^[i]) 0 = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]

private theorem gamma_ne_zero_of_add {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) : Real.Gamma x ≠ 0 :=
  Real.Gamma_ne_zero fun k hk ↦ hx k (by linarith)

private theorem ne_neg_nat_of_add {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (k : ℕ) : x ≠ -k :=
  fun hk ↦ hx k (by linarith)

private theorem prod_linear (α β : ℝ) (hα : α ≠ 0) (j : ℕ) :
    (∏ x ∈ Finset.range j, (β + α * (x : ℝ))) = α ^ j * pochhammer (β / α) j := by
  simpa [add_comm] using prod_range_linear_eq_pow_mul_pochhammer β hα j

private theorem prod_linear_one (β : ℝ) (j : ℕ) :
    (∏ x ∈ Finset.range j, (β + (x : ℝ))) = pochhammer β j := by
  simpa [add_comm] using prod_range_linear_eq_pow_mul_pochhammer β (α := 1) one_ne_zero j

private theorem prod_mul_div_succ {B C : ℕ → ℝ} (hC : ∀ i : ℕ, C i ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, (B i * (C i / C (i + 1)))) * C j =
      C 0 * ∏ i ∈ Finset.range j, B i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hC j; have h2 := hC (j + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (∏ i ∈ Finset.range j, B i * (C i / C (i + 1))) * (B j * (C j / C (j + 1))) * C (j + 1)
        = ((∏ i ∈ Finset.range j, B i * (C i / C (i + 1))) * C j) * B j := by field_simp
      _ = C 0 * ((∏ i ∈ Finset.range j, B i) * B j) := by rw [ih]; ring

private theorem abs_lin (a b : ℝ) (j : ℕ) :
    |a + b * (j : ℝ)| ≤ (|b| + |a|) * (1 + (j : ℝ)) := by
  simpa [add_comm] using abs_linear_le_one_add b a j

private theorem eventually_pos_linear (a b : ℝ) (hb : 0 < b) :
    ∀ᶠ i : ℕ in atTop, 0 < a + b * (i : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (-a / b)
  filter_upwards [eventually_ge_atTop M] with i hi
  have hi' : -a / b < (i : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hi)
  linarith [(div_lt_iff₀ hb).mp hi']

private theorem eventually_gammaKernelTerm_ne_zero (u₁ : ℕ → ℝ) (u₂ : ℝ) (l₁ l₂ : ℕ → ℝ)
    (hu₁ : ∀ i k : ℕ, u₁ i + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hl₁ : ∀ᶠ i in atTop, 0 < l₁ i) (hl₂ : ∀ᶠ i in atTop, 0 < l₂ i) :
    ∀ᶠ i : ℕ in atTop, gammaKernelTerm (u₁ i) u₂ (l₁ i) (l₂ i) 0 ≠ 0 := by
  filter_upwards [hl₁, hl₂] with i h1 h2
  rw [gammaKernelTerm_def]; simp only [Nat.cast_zero, add_zero]
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (gamma_ne_zero_of_add (hu₁ i)) (gamma_ne_zero_of_add hu₂))
    (inv_ne_zero (Real.Gamma_pos_of_pos h1).ne'))
    (inv_ne_zero (Real.Gamma_pos_of_pos h2).ne')

/-- Concrete counterexample showing that under the literal relation `F = \mathcal{R} \mathcal{G}`,
the secondary `a`-shift WZ difference equation fails at `k = 0` for `thm1Input` at
`(a, b, c, d, e, f, n) = (1/3, 1/3, 2/3, 0, -1/2, 1/2, 2/3)`, whereas `\mathcal{R}` is nonzero
at both `k = 0` and `k = 1`. -/
theorem sec31_secondary_certificate_erratum :
    thm1Rcal (2 / 3) (2 / 3) 0 (1 / 3) ≠ 0 ∧
      thm1Rcal (2 / 3) (2 / 3) 1 (1 / 3) ≠ 0 ∧
      ∀ Gcal : ℝ → ℕ → ℝ → ℝ,
        (∀ k : ℕ,
          thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) k (1 / 3) =
            thm1Rcal (2 / 3) (2 / 3) k (1 / 3) * Gcal (2 / 3) k (1 / 3)) →
        thm1P3 (1 / 3) 0 (-1 / 2) (2 / 3) (1 / 3) *
            thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 0 (1 / 3 + 1) +
          thm1P4 (2 / 3) (1 / 2) (2 / 3) (1 / 3) *
            thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 0 (1 / 3) ≠
          Gcal (2 / 3) 1 (1 / 3) - Gcal (2 / 3) 0 (1 / 3) := by
  have hr0 : thm1Rcal (2 / 3) (2 / 3) 0 (1 / 3) = 1 / 3 := by rw [thm1Rcal_def]; norm_num
  have hr1 : thm1Rcal (2 / 3) (2 / 3) 1 (1 / 3) = 4 / 3 := by rw [thm1Rcal_def]; norm_num
  refine ⟨by rw [hr0]; norm_num, by rw [hr1]; norm_num, fun Gcal hG heq ↦ ?_⟩
  have hsp : ∀ x α : ℝ, (∀ k : ℕ, x + k ≠ 0) → (∀ k : ℕ, x + α + k ≠ 0) →
      shiftedPochhammer x α ≠ 0 := fun x α hx hxα ↦ by
    rw [shiftedPochhammer_def]
    exact div_ne_zero (gamma_ne_zero_of_add hxα) (gamma_ne_zero_of_add hx)
  have hB0 : shiftedPochhammer (1 / 3) (-1 / 2) ≠ 0 :=
    hsp _ _ (fun _ ↦ by positivity) fun k hk ↦ by
      have h6 : ((6 * k : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
      have h6' : 6 * k = 1 := Nat.cast_injective h6
      omega
  have hF0_eq : thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 0 (1 / 3) =
      shiftedPochhammer (1 / 3) (1 / 2) * shiftedPochhammer (1 / 3) (-1 / 2) /
        (shiftedPochhammer 1 0 * shiftedPochhammer (2 / 3) (2 / 3)) := by
    rw [thm1Input_def]; norm_num
  have hF0_ne : thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 0 (1 / 3) ≠ 0 := by
    rw [hF0_eq]
    exact div_ne_zero (mul_ne_zero (hsp _ _ (fun _ ↦ by positivity) (fun _ ↦ by positivity)) hB0)
      (mul_ne_zero (hsp _ _ (fun _ ↦ by positivity) (fun _ ↦ by positivity))
        (hsp _ _ (fun _ ↦ by positivity) (fun _ ↦ by positivity)))
  have hF1 : thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 1 (1 / 3) =
      (-5 / 48) * thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 0 (1 / 3) := by
    rw [thm1Input_def, hF0_eq]; simp only [Nat.cast_one]
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num,
      show (1 : ℝ) + -1 / 2 = -1 / 2 + 1 by norm_num,
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, show (1 : ℝ) + 0 = 0 + 1 by norm_num,
      show (1 : ℝ) + 2 / 3 = 2 / 3 + 1 by norm_num,
      shiftedPochhammer_add_one_right (by norm_num),
      shiftedPochhammer_add_one_right (by norm_num),
      shiftedPochhammer_add_one_right (by norm_num),
      shiftedPochhammer_add_one_right (by norm_num)]
    field_simp; ring
  have hFa : thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 0 (1 / 3 + 1) =
      (5 / 2) * thm1Input (1 / 3) (2 / 3) 0 (-1 / 2) (1 / 2) (2 / 3) 0 (1 / 3) := by
    rw [thm1Input_def, hF0_eq]; simp only [Nat.cast_zero, zero_add]
    rw [show (2 / 3 : ℝ) + (1 / 3 + 1) = 1 + 1 by norm_num,
      shiftedPochhammer_add_one_left (by norm_num) (by norm_num),
      shiftedPochhammer_add_one_left (by norm_num) (by norm_num)]
    field_simp; ring
  have h0 := hG 0; have h1 := hG 1
  rw [hr0] at h0; rw [hr1, hF1] at h1
  rw [thm1P3_def, thm1P4_def, hFa] at heq
  exact hF0_ne (by linarith)

/-! ### Shared Pochhammer kernel accelerations -/

/-- Numerator polynomial in `j` of the one-step WZ acceleration along
`(u₁ + j, u₂, l₁ + 2j, l₂ + j)`. -/
def thm1KernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₁ + 2 * j + 1) * (l₂ + j) *
    ((l₁ + 2 * j) * (l₁ + l₂ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) -
      (l₁ - u₂ + 2 * j) * (l₂ - u₂ + j) * (u₁ + j))

/-- Unfolding identity for `thm1KernelPoly`. -/
theorem thm1KernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    thm1KernelPoly u₁ u₂ l₁ l₂ j =
      (l₁ + 2 * j + 1) * (l₂ + j) *
        ((l₁ + 2 * j) * (l₁ + l₂ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) -
          (l₁ - u₂ + 2 * j) * (l₂ - u₂ + j) * (u₁ + j)) := by rfl

private theorem thm1_gauge_ratio_tendsto (u₁ u₂ l₁ l₂ l₁' l₂' : ℝ)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    Tendsto
      (fun i : ℕ ↦
        |-((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
          (gammaKernelTerm (u₁ + (i + 1 : ℕ)) u₂ (l₁' + 2 * (i + 1 : ℕ)) (l₂' + (i + 1 : ℕ)) 0 /
            gammaKernelTerm (u₁ + i) u₂ (l₁' + 2 * i) (l₂' + i) 0)|)
      atTop (𝓝 (1 / 4)) := by
  have hw := eventually_gammaKernelTerm_ne_zero (fun i ↦ u₁ + i) u₂
    (fun i ↦ l₁' + 2 * i) (fun i ↦ l₂' + i)
    (fun i k ↦ by simpa [add_assoc, ← Nat.cast_add] using hu₁ (i + k)) hu₂
    (eventually_pos_linear l₁' 2 (by norm_num))
    (by simpa using eventually_pos_linear l₂' 1 (by norm_num))
  have h1 := tendsto_linear_div_linear 2 (l₁ - u₂) 2 (l₁ + l₂ - u₁ - u₂ - 1) (by norm_num)
  have h2 := tendsto_linear_div_linear 1 (l₂ - u₂) 2 (l₁ + l₂ - u₁ - u₂) (by norm_num)
  have h3 := tendsto_linear_div_linear 1 (l₁ - u₁) 2 l₁' (by norm_num)
  have h4 := tendsto_linear_div_linear 2 (l₁ + 1 - u₂) 2 (l₁' + 1) (by norm_num)
  have h5 := tendsto_linear_div_linear 1 u₁ 1 l₂' (by norm_num)
  have hprod := ((((h1.mul h2).mul h3).mul h4).mul h5).neg.abs
  rw [show |-((2 : ℝ) / 2 * (1 / 2) * (1 / 2) * (2 / 2) * (1 / 1))| = 1 / 4 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [hw, eventually_pos_linear l₁' 2 (by norm_num),
    eventually_pos_linear l₂' 1 (by norm_num)] with i hwi hl1 hl2
  have hstep_u : gammaKernelTerm (u₁ + i + 1) u₂ (l₁' + 2 * i + 2) (l₂' + i + 1) 0 =
      (u₁ + i) * gammaKernelTerm (u₁ + i) u₂ (l₁' + 2 * i + 2) (l₂' + i + 1) 0 := by
    simpa using gammaKernelTerm_add_u1 (u₁ := u₁ + i) (u₂ := u₂)
      (l₁ := l₁' + 2 * i + 2) (l₂ := l₂' + i + 1) (k := 0) (by simpa using hu₁ i)
  have hstep_l : gammaKernelTerm (u₁ + i) u₂ (l₁' + 2 * i) (l₂' + i) 0 =
      (l₁' + 2 * i) * (l₁' + 1 + 2 * i) * (l₂' + i) *
        gammaKernelTerm (u₁ + i) u₂ (l₁' + 2 * i + 2) (l₂' + i + 1) 0 := by
    rw [← mul_gammaKernelTerm_add_l2 (u₁ + i) u₂ (l₁' + 2 * i) (l₂' + i) 0,
      ← mul_gammaKernelTerm_add_l1 (u₁ + i) u₂ (l₁' + 2 * i) (l₂' + i + 1) 0,
      ← mul_gammaKernelTerm_add_l1 (u₁ + i) u₂ (l₁' + 2 * i + 1) (l₂' + i + 1) 0,
      show l₁' + 2 * (i : ℝ) + 1 + 1 = l₁' + 2 * i + 2 by ring]
    simp only [Nat.cast_zero, add_zero]; ring
  have hdiv : gammaKernelTerm (u₁ + (i + 1 : ℕ)) u₂ (l₁' + 2 * (i + 1 : ℕ)) (l₂' + (i + 1 : ℕ)) 0 /
      gammaKernelTerm (u₁ + i) u₂ (l₁' + 2 * i) (l₂' + i) 0 =
      (u₁ + i) / ((l₁' + 2 * i) * (l₁' + 1 + 2 * i) * (l₂' + i)) := by
    rw [div_eq_iff hwi, Nat.cast_succ,
      show u₁ + ((i : ℝ) + 1) = u₁ + i + 1 by ring,
      show l₁' + 2 * ((i : ℝ) + 1) = l₁' + 2 * i + 2 by ring,
      show l₂' + ((i : ℝ) + 1) = l₂' + i + 1 by ring, hstep_u, hstep_l]
    have d1 : l₁' + 2 * (i : ℝ) ≠ 0 := hl1.ne'
    have d2 : l₁' + 1 + 2 * (i : ℝ) ≠ 0 := by linarith
    have d3 : l₂' + (i : ℝ) ≠ 0 := by linarith
    have hD : (l₁' + 2 * (i : ℝ)) * (l₁' + 1 + 2 * i) * (l₂' + i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero d1 d2) d3
    calc (u₁ + i) * gammaKernelTerm (u₁ + i) u₂ (l₁' + 2 * i + 2) (l₂' + i + 1) 0
        = ((u₁ + i) / ((l₁' + 2 * i) * (l₁' + 1 + 2 * i) * (l₂' + i)) *
            ((l₁' + 2 * i) * (l₁' + 1 + 2 * i) * (l₂' + i))) *
            gammaKernelTerm (u₁ + i) u₂ (l₁' + 2 * i + 2) (l₂' + i + 1) 0 := by
          rw [div_mul_cancel₀ _ hD]
      _ = _ := by ring
  rw [hdiv]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, neg_mul]
  ring

/-- Iterated WZ `HasSum` evaluation of `gammaKernelSum` along `(u₁ + j, u₂, l₁ + 2j, l₂ + j)`. -/
theorem gammaKernelSum_hasSum_thm1 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)))) *
        ((thm1KernelPoly u₁ u₂ l₁ l₂ j /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
          gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  let f : ℕ → ℝ := fun i ↦ gammaKernelSum (u₁ + i) u₂ (l₁ + 2 * i) (l₂ + i)
  let B : ℕ → ℝ := fun i ↦
    -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
      ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)))
  let A : ℕ → ℝ := fun j ↦
    (thm1KernelPoly u₁ u₂ l₁ l₂ j /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
      gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0
  have hrec : ∀ i : ℕ, f i = A i + B i * f (i + 1) := fun i ↦ by
    have hstep := gammaKernelSum_step_thm1 (u₁ := u₁ + i) (u₂ := u₂) (l₁ := l₁ + 2 * i)
      (l₂ := l₂ + i) (by linarith)
      (fun k ↦ by simpa [add_assoc, ← Nat.cast_add] using hu₁ (i + k)) hu₂
    dsimp only [f, A, B, thm1KernelPoly]
    rw [Nat.cast_succ, show u₁ + ((i : ℝ) + 1) = u₁ + i + 1 by ring,
      show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 * i + 2 by ring,
      show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
      show l₁ + 2 + 2 * (i : ℝ) = l₁ + 2 * i + 2 by ring,
      show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring, hstep]
    ring
  have hrem : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B i) * f m) atTop (𝓝 0) := by
    obtain ⟨M₀, C, _, hC⟩ := exists_uniform_abs_gammaKernelSum_le u₁ u₂ l₁ l₂
      (du₁ := 1) (dl₁ := 2) (dl₂ := 1) (by omega) (by omega) (by omega) hu₂ (by intro h; omega)
    have hw := eventually_gammaKernelTerm_ne_zero (fun m ↦ u₁ + m) u₂
      (fun m ↦ l₁ + 2 * m) (fun m ↦ l₂ + m)
      (fun i k ↦ by simpa [add_assoc, ← Nat.cast_add] using hu₁ (i + k)) hu₂
      (eventually_pos_linear l₁ 2 (by norm_num))
      (by simpa using eventually_pos_linear l₂ 1 (by norm_num))
    refine tendsto_prod_mul_of_ratio_lt_one (r := 1 / 4) (C := C)
      (by norm_num) (by norm_num) 0 hw (thm1_gauge_ratio_tendsto u₁ u₂ l₁ l₂ l₁ l₂ hu₁ hu₂) ?_
    filter_upwards [eventually_ge_atTop M₀] with m hm
    simpa [f] using hC m hm
  have hsum : Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B i) * A j) := by
    have hv := eventually_gammaKernelTerm_ne_zero (fun j ↦ u₁ + j) u₂
      (fun j ↦ l₁ + 2 + 2 * j) (fun j ↦ l₂ + 1 + j)
      (fun i k ↦ by simpa [add_assoc, ← Nat.cast_add] using hu₁ (i + k)) hu₂
      (eventually_pos_linear (l₁ + 2) 2 (by norm_num))
      (by simpa using eventually_pos_linear (l₂ + 1) 1 (by norm_num))
    have hinv1 := eventually_abs_inv_linear_le (l₁ + l₂ - u₁ - u₂ - 1) (γ := 2) (by norm_num)
    have hinv2 := eventually_abs_inv_linear_le (l₁ + l₂ - u₁ - u₂) (γ := 2) (by norm_num)
    let K := (|(2 : ℝ)| + |l₁ + 1|) * (|(1 : ℝ)| + |l₂|) *
      ((|(2 : ℝ)| + |l₁|) * (|(3 : ℝ)| + |l₁ + l₂ - u₂ - 1|) *
          (|(2 : ℝ)| + |l₁ + l₂ - u₁ - u₂|) +
        (|(2 : ℝ)| + |l₁ - u₂|) * (|(1 : ℝ)| + |l₂ - u₂|) * (|(1 : ℝ)| + |u₁|))
    refine summable_prod_mul_of_ratio_lt_one (r := 1 / 4) (C := K)
      (by norm_num) (by norm_num) 5 hv
      (thm1_gauge_ratio_tendsto u₁ u₂ l₁ l₂ (l₁ + 2) (l₂ + 1) hu₁ hu₂) ?_
    filter_upwards [hinv1, hinv2] with j hj1 hj2
    have hpoly : |thm1KernelPoly u₁ u₂ l₁ l₂ j| ≤ K * (1 + (j : ℝ)) ^ 5 := by
      rw [thm1KernelPoly_def, show l₁ + 2 * (j : ℝ) + 1 = (l₁ + 1) + 2 * j by ring,
        show l₂ + (j : ℝ) = l₂ + 1 * j by ring,
        show (l₁ - u₂ + 2 * (j : ℝ)) * (l₂ - u₂ + j) * (u₁ + j) =
          (l₁ - u₂ + 2 * j) * (l₂ - u₂ + 1 * j) * (u₁ + 1 * j) by ring,
        abs_mul, abs_mul]
      have b1 := abs_lin (l₁ + 1) 2 j; have b2 := abs_lin l₂ 1 j
      have b3 := abs_lin l₁ 2 j; have b4 := abs_lin (l₁ + l₂ - u₂ - 1) 3 j
      have b5 := abs_lin (l₁ + l₂ - u₁ - u₂) 2 j; have b6 := abs_lin (l₁ - u₂) 2 j
      have b7 := abs_lin (l₂ - u₂) 1 j; have b8 := abs_lin u₁ 1 j
      let K₃ := (|(2 : ℝ)| + |l₁|) * (|(3 : ℝ)| + |l₁ + l₂ - u₂ - 1|) *
          (|(2 : ℝ)| + |l₁ + l₂ - u₁ - u₂|) +
        (|(2 : ℝ)| + |l₁ - u₂|) * (|(1 : ℝ)| + |l₂ - u₂|) * (|(1 : ℝ)| + |u₁|)
      have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
      have hsub : |(l₁ + 2 * (j : ℝ)) * (l₁ + l₂ - u₂ - 1 + 3 * j) *
            (l₁ + l₂ - u₁ - u₂ + 2 * j) -
            (l₁ - u₂ + 2 * j) * (l₂ - u₂ + 1 * j) * (u₁ + 1 * j)| ≤
          K₃ * (1 + (j : ℝ)) ^ 3 := by
        refine (abs_sub _ _).trans ?_
        simp only [abs_mul]
        calc _ ≤ ((|(2 : ℝ)| + |l₁|) * (1 + j)) *
                ((|(3 : ℝ)| + |l₁ + l₂ - u₂ - 1|) * (1 + j)) *
                ((|(2 : ℝ)| + |l₁ + l₂ - u₁ - u₂|) * (1 + j)) +
              ((|(2 : ℝ)| + |l₁ - u₂|) * (1 + j)) * ((|(1 : ℝ)| + |l₂ - u₂|) * (1 + j)) *
                ((|(1 : ℝ)| + |u₁|) * (1 + j)) := by gcongr
          _ = K₃ * (1 + (j : ℝ)) ^ 3 := by dsimp [K₃]; ring
      calc |(l₁ + 1) + 2 * (j : ℝ)| * |l₂ + 1 * j| * _
          ≤ ((|(2 : ℝ)| + |l₁ + 1|) * (1 + j)) * ((|(1 : ℝ)| + |l₂|) * (1 + j)) *
              (K₃ * (1 + (j : ℝ)) ^ 3) := by gcongr
        _ = K * (1 + (j : ℝ)) ^ 5 := by dsimp [K, K₃]; ring
    have hd1 : |(l₁ + l₂ - u₁ - u₂ - 1 + 2 * (j : ℝ))⁻¹| ≤ 1 := by simpa [add_comm] using hj1
    have hd2 : |(l₁ + l₂ - u₁ - u₂ + 2 * (j : ℝ))⁻¹| ≤ 1 := by simpa [add_comm] using hj2
    dsimp only [A]
    rw [div_eq_mul_inv, mul_inv, abs_mul, abs_mul, abs_mul]
    calc |thm1KernelPoly u₁ u₂ l₁ l₂ j| *
          (|(l₁ + l₂ - u₁ - u₂ - 1 + 2 * (j : ℝ))⁻¹| *
            |(l₁ + l₂ - u₁ - u₂ + 2 * (j : ℝ))⁻¹|) *
          |gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0|
        ≤ (K * (1 + (j : ℝ)) ^ 5) * (1 * 1) *
            |gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0| := by gcongr
      _ = K * (1 + (j : ℝ)) ^ 5 *
            |gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0| := by ring
  have htraj := hasSum_iterated_recurrence f A B Nat.succ 0 hrec
    (by simpa [nat_succ_iterate_zero] using hrem)
    (by simpa [nat_succ_iterate_zero] using hsum)
  have h0 : f 0 = gammaKernelSum u₁ u₂ l₁ l₂ := by dsimp only [f]; simp
  simpa only [nat_succ_iterate_zero, h0] using htraj

private theorem thm1_kernel_term_eq_pochhammer {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hl₁ : ∀ k : ℕ, l₁ + 2 + k ≠ 0)
    (hl₂ : ∀ k : ℕ, l₂ + 1 + k ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
        -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)))) *
      ((thm1KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
        gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0) =
      gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 * (-1 / 4 : ℝ) ^ j *
        (pochhammer u₁ j * pochhammer ((l₁ - u₂) / 2) j *
            pochhammer ((l₁ + 1 - u₂) / 2) j *
            pochhammer (l₂ - u₂) j * pochhammer (l₁ - u₁) j /
          (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
            pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j *
            pochhammer ((l₁ + 2) / 2) j * pochhammer ((l₁ + 3) / 2) j *
            pochhammer (l₂ + 1) j)) *
        (thm1KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) := by
  have hp_s1 : pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j ≠ 0 :=
    pochhammer_ne_zero_of_pos (by linarith) j
  have hp_s2 : pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j ≠ 0 :=
    pochhammer_ne_zero_of_pos (by linarith) j
  have hp_l1a : pochhammer ((l₁ + 2) / 2) j ≠ 0 := pochhammer_ne_zero fun k _ h0 ↦
    hl₁ (2 * k) (by push_cast; linarith)
  have hp_l1b : pochhammer ((l₁ + 3) / 2) j ≠ 0 := pochhammer_ne_zero fun k _ h0 ↦
    hl₁ (2 * k + 1) (by push_cast; linarith)
  have hp_l2 : pochhammer (l₂ + 1) j ≠ 0 := pochhammer_ne_zero fun k _ ↦ hl₂ k
  have hB : (∏ i ∈ Finset.range j,
      -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)))) =
      (-1 : ℝ) ^ j *
        (pochhammer ((l₁ - u₂) / 2) j * pochhammer ((l₁ + 1 - u₂) / 2) j *
          pochhammer (l₂ - u₂) j * pochhammer (l₁ - u₁) j) /
        (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
          pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j) := by
    simp_rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [Finset.card_range, prod_linear 2 (l₁ - u₂) (by norm_num), prod_linear_one (l₂ - u₂),
      prod_linear_one (l₁ - u₁), prod_linear 2 (l₁ + 1 - u₂) (by norm_num),
      prod_linear 2 (l₁ + l₂ - u₁ - u₂ - 1) (by norm_num),
      prod_linear 2 (l₁ + l₂ - u₁ - u₂) (by norm_num)]
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  have hK : gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0 =
      gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 * pochhammer u₁ j /
        ((4 : ℝ) ^ j * pochhammer ((l₁ + 2) / 2) j *
          pochhammer ((l₁ + 3) / 2) j * pochhammer (l₂ + 1) j) := by
    rw [gammaKernelTerm_def, gammaKernelTerm_def]; simp only [Nat.cast_zero, add_zero]
    rw [Gamma_add_nat_eq_mul_pochhammer hu₁ j, inv_Gamma_add_two_mul_nat_eq hl₁ j,
      inv_Gamma_add_nat_eq hl₂ j, show (l₁ + 2 + 1) / 2 = (l₁ + 3) / 2 by ring]
    have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  have hpow : (-1 / 4 : ℝ) ^ j = (-1 : ℝ) ^ j / (4 : ℝ) ^ j := by
    rw [← div_pow, show (-1 / 4 : ℝ) = (-1 : ℝ) / 4 by ring]
  rw [hB, hK, hpow]
  have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
  have hs1_ne : l₁ + l₂ - u₁ - u₂ - 1 + 2 * (j : ℝ) ≠ 0 := by linarith
  have hs2_ne : l₁ + l₂ - u₁ - u₂ + 2 * (j : ℝ) ≠ 0 := by linarith
  field_simp

/-- Rising-factorial series expansion of `gammaKernelSum` along
`(u₁ + j, u₂, l₁ + 2j, l₂ + j)` with convergence rate `-1/4`. -/
theorem gammaKernelSum_pochhammer_thm1 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hl₁ : ∀ k : ℕ, l₁ + 2 + k ≠ 0) (hl₂ : ∀ k : ℕ, l₂ + 1 + k ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 * (-1 / 4 : ℝ) ^ j *
          (pochhammer u₁ j * pochhammer ((l₁ - u₂) / 2) j *
              pochhammer ((l₁ + 1 - u₂) / 2) j *
              pochhammer (l₂ - u₂) j * pochhammer (l₁ - u₁) j /
            (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
              pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j *
              pochhammer ((l₁ + 2) / 2) j * pochhammer ((l₁ + 3) / 2) j *
              pochhammer (l₂ + 1) j)) *
          (thm1KernelPoly u₁ u₂ l₁ l₂ j /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))))
      (gammaKernelSum u₁ u₂ l₁ l₂) :=
  (gammaKernelSum_hasSum_thm1 hs hu₁ hu₂).congr_fun fun j ↦
    (thm1_kernel_term_eq_pochhammer hs hu₁ hl₁ hl₂ j).symm

/-- Numerator polynomial in `j` of the one-step WZ acceleration along
`(u₁, u₂, l₁ + j, l₂ + j)`. -/
def thm4KernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₁ + j) * (l₂ + j) *
    ((l₂ + j - 1) * (l₁ + l₂ - u₁ - u₂ + 2 * j) + (l₁ + j - u₁) * (l₁ + j - u₂))

/-- Unfolding identity for `thm4KernelPoly`. -/
theorem thm4KernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    thm4KernelPoly u₁ u₂ l₁ l₂ j =
      (l₁ + j) * (l₂ + j) *
        ((l₂ + j - 1) * (l₁ + l₂ - u₁ - u₂ + 2 * j) + (l₁ + j - u₁) * (l₁ + j - u₂)) := by rfl

private theorem thm4_gauge_ratio_tendsto (u₁ u₂ l₁ l₂ l₁' l₂' : ℝ)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    Tendsto
      (fun i : ℕ ↦
        |((l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
          (gammaKernelTerm u₁ u₂ (l₁' + (i + 1 : ℕ)) (l₂' + (i + 1 : ℕ)) 0 /
            gammaKernelTerm u₁ u₂ (l₁' + i) (l₂' + i) 0)|)
      atTop (𝓝 (1 / 4)) := by
  have hw := eventually_gammaKernelTerm_ne_zero (fun _ ↦ u₁) u₂
    (fun i ↦ l₁' + i) (fun i ↦ l₂' + i) (fun _ k ↦ hu₁ k) hu₂
    (by simpa using eventually_pos_linear l₁' 1 (by norm_num))
    (by simpa using eventually_pos_linear l₂' 1 (by norm_num))
  have h1 := tendsto_linear_div_linear 1 (l₁ - u₁) 2 (l₁ + l₂ - u₁ - u₂ - 1) (by norm_num)
  have h2 := tendsto_linear_div_linear 1 (l₁ - u₂) 2 (l₁ + l₂ - u₁ - u₂) (by norm_num)
  have h3 := tendsto_linear_div_linear 1 (l₂ - u₁) 1 l₁' (by norm_num)
  have h4 := tendsto_linear_div_linear 1 (l₂ - u₂) 1 l₂' (by norm_num)
  have hprod := (((h1.mul h2).mul h3).mul h4).abs
  rw [show |(1 : ℝ) / 2 * (1 / 2) * (1 / 1) * (1 / 1)| = 1 / 4 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [hw, eventually_pos_linear l₁' 1 (by norm_num),
    eventually_pos_linear l₂' 1 (by norm_num)] with i hwi hl1 hl2
  have hstep_l : gammaKernelTerm u₁ u₂ (l₁' + i) (l₂' + i) 0 =
      (l₁' + i) * (l₂' + i) * gammaKernelTerm u₁ u₂ (l₁' + i + 1) (l₂' + i + 1) 0 := by
    rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁' + i) (l₂' + i) 0,
      ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁' + i) (l₂' + i + 1) 0]
    simp only [Nat.cast_zero, add_zero]; ring
  have hdiv : gammaKernelTerm u₁ u₂ (l₁' + (i + 1 : ℕ)) (l₂' + (i + 1 : ℕ)) 0 /
      gammaKernelTerm u₁ u₂ (l₁' + i) (l₂' + i) 0 = 1 / ((l₁' + i) * (l₂' + i)) := by
    rw [div_eq_iff hwi, Nat.cast_succ,
      show l₁' + ((i : ℝ) + 1) = l₁' + i + 1 by ring,
      show l₂' + ((i : ℝ) + 1) = l₂' + i + 1 by ring, hstep_l]
    have d1 : l₁' + (i : ℝ) ≠ 0 := by linarith
    have d2 : l₂' + (i : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hdiv]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Iterated WZ `HasSum` evaluation of `gammaKernelSum` along `(u₁, u₂, l₁ + j, l₂ + j)`. -/
theorem gammaKernelSum_hasSum_thm4 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          (l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
        ((thm4KernelPoly u₁ u₂ l₁ l₂ j /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
          gammaKernelTerm u₁ u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  let f : ℕ → ℝ := fun i ↦ gammaKernelSum u₁ u₂ (l₁ + i) (l₂ + i)
  let B : ℕ → ℝ := fun i ↦
    (l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
      ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))
  let A : ℕ → ℝ := fun j ↦
    (thm4KernelPoly u₁ u₂ l₁ l₂ j /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
      gammaKernelTerm u₁ u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0
  have hrec : ∀ i : ℕ, f i = A i + B i * f (i + 1) := fun i ↦ by
    have hstep := gammaKernelSum_step_thm4 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + i)
      (l₂ := l₂ + i) (by linarith) hu₁ hu₂
    dsimp only [f, A, B, thm4KernelPoly]
    rw [Nat.cast_succ, show l₁ + ((i : ℝ) + 1) = l₁ + i + 1 by ring,
      show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
      show l₁ + 1 + (i : ℝ) = l₁ + i + 1 by ring,
      show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring, hstep]
    ring
  have hrem : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B i) * f m) atTop (𝓝 0) := by
    obtain ⟨M₀, C, _, hC⟩ := exists_uniform_abs_gammaKernelSum_le u₁ u₂ l₁ l₂
      (du₁ := 0) (dl₁ := 1) (dl₂ := 1) (by omega) (by omega) (by omega) hu₂ (fun _ ↦ hu₁)
    have hw := eventually_gammaKernelTerm_ne_zero (fun _ ↦ u₁) u₂
      (fun m ↦ l₁ + m) (fun m ↦ l₂ + m) (fun _ k ↦ hu₁ k) hu₂
      (by simpa using eventually_pos_linear l₁ 1 (by norm_num))
      (by simpa using eventually_pos_linear l₂ 1 (by norm_num))
    refine tendsto_prod_mul_of_ratio_lt_one (r := 1 / 4) (C := C)
      (by norm_num) (by norm_num) 0 hw (thm4_gauge_ratio_tendsto u₁ u₂ l₁ l₂ l₁ l₂ hu₁ hu₂) ?_
    filter_upwards [eventually_ge_atTop M₀] with m hm
    simpa [f] using hC m hm
  have hsum : Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B i) * A j) := by
    have hv := eventually_gammaKernelTerm_ne_zero (fun _ ↦ u₁) u₂
      (fun j ↦ l₁ + 1 + j) (fun j ↦ l₂ + 1 + j) (fun _ k ↦ hu₁ k) hu₂
      (by simpa using eventually_pos_linear (l₁ + 1) 1 (by norm_num))
      (by simpa using eventually_pos_linear (l₂ + 1) 1 (by norm_num))
    have hinv1 := eventually_abs_inv_linear_le (l₁ + l₂ - u₁ - u₂ - 1) (γ := 2) (by norm_num)
    have hinv2 := eventually_abs_inv_linear_le (l₁ + l₂ - u₁ - u₂) (γ := 2) (by norm_num)
    let K := (|(1 : ℝ)| + |l₁|) * (|(1 : ℝ)| + |l₂|) *
      ((|(1 : ℝ)| + |l₂ - 1|) * (|(2 : ℝ)| + |l₁ + l₂ - u₁ - u₂|) +
        (|(1 : ℝ)| + |l₁ - u₁|) * (|(1 : ℝ)| + |l₁ - u₂|))
    refine summable_prod_mul_of_ratio_lt_one (r := 1 / 4) (C := K)
      (by norm_num) (by norm_num) 4 hv
      (thm4_gauge_ratio_tendsto u₁ u₂ l₁ l₂ (l₁ + 1) (l₂ + 1) hu₁ hu₂) ?_
    filter_upwards [hinv1, hinv2] with j hj1 hj2
    have hpoly : |thm4KernelPoly u₁ u₂ l₁ l₂ j| ≤ K * (1 + (j : ℝ)) ^ 4 := by
      rw [thm4KernelPoly_def,
        show (l₁ + (j : ℝ)) * (l₂ + j) *
          ((l₂ + j - 1) * (l₁ + l₂ - u₁ - u₂ + 2 * j) + (l₁ + j - u₁) * (l₁ + j - u₂)) =
          (l₁ + 1 * j) * (l₂ + 1 * j) *
            (((l₂ - 1) + 1 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) +
              ((l₁ - u₁) + 1 * j) * ((l₁ - u₂) + 1 * j)) by ring,
        abs_mul, abs_mul]
      have b1 := abs_lin l₁ 1 j; have b2 := abs_lin l₂ 1 j
      have b3 := abs_lin (l₂ - 1) 1 j; have b4 := abs_lin (l₁ + l₂ - u₁ - u₂) 2 j
      have b5 := abs_lin (l₁ - u₁) 1 j; have b6 := abs_lin (l₁ - u₂) 1 j
      let K₂ := (|(1 : ℝ)| + |l₂ - 1|) * (|(2 : ℝ)| + |l₁ + l₂ - u₁ - u₂|) +
        (|(1 : ℝ)| + |l₁ - u₁|) * (|(1 : ℝ)| + |l₁ - u₂|)
      have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
      have hadd : |((l₂ - 1) + 1 * (j : ℝ)) * (l₁ + l₂ - u₁ - u₂ + 2 * j) +
            ((l₁ - u₁) + 1 * j) * ((l₁ - u₂) + 1 * j)| ≤
          K₂ * (1 + (j : ℝ)) ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul]
        calc _ ≤ ((|(1 : ℝ)| + |l₂ - 1|) * (1 + j)) *
                ((|(2 : ℝ)| + |l₁ + l₂ - u₁ - u₂|) * (1 + j)) +
              ((|(1 : ℝ)| + |l₁ - u₁|) * (1 + j)) *
                ((|(1 : ℝ)| + |l₁ - u₂|) * (1 + j)) := by gcongr
          _ = K₂ * (1 + (j : ℝ)) ^ 2 := by dsimp [K₂]; ring
      calc |l₁ + 1 * (j : ℝ)| * |l₂ + 1 * j| * _
          ≤ ((|(1 : ℝ)| + |l₁|) * (1 + j)) * ((|(1 : ℝ)| + |l₂|) * (1 + j)) *
              (K₂ * (1 + (j : ℝ)) ^ 2) := by gcongr
        _ = K * (1 + (j : ℝ)) ^ 4 := by dsimp [K, K₂]; ring
    have hd1 : |(l₁ + l₂ - u₁ - u₂ - 1 + 2 * (j : ℝ))⁻¹| ≤ 1 := by simpa [add_comm] using hj1
    have hd2 : |(l₁ + l₂ - u₁ - u₂ + 2 * (j : ℝ))⁻¹| ≤ 1 := by simpa [add_comm] using hj2
    dsimp only [A]
    rw [div_eq_mul_inv, mul_inv, abs_mul, abs_mul, abs_mul]
    calc |thm4KernelPoly u₁ u₂ l₁ l₂ j| *
          (|(l₁ + l₂ - u₁ - u₂ - 1 + 2 * (j : ℝ))⁻¹| *
            |(l₁ + l₂ - u₁ - u₂ + 2 * (j : ℝ))⁻¹|) *
          |gammaKernelTerm u₁ u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0|
        ≤ (K * (1 + (j : ℝ)) ^ 4) * (1 * 1) *
            |gammaKernelTerm u₁ u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0| := by gcongr
      _ = K * (1 + (j : ℝ)) ^ 4 *
            |gammaKernelTerm u₁ u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0| := by ring
  have htraj := hasSum_iterated_recurrence f A B Nat.succ 0 hrec
    (by simpa [nat_succ_iterate_zero] using hrem)
    (by simpa [nat_succ_iterate_zero] using hsum)
  have h0 : f 0 = gammaKernelSum u₁ u₂ l₁ l₂ := by dsimp only [f]; simp
  simpa only [nat_succ_iterate_zero, h0] using htraj

private theorem thm4_kernel_term_eq_pochhammer {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hl₁ : ∀ k : ℕ, l₁ + 1 + k ≠ 0) (hl₂ : ∀ k : ℕ, l₂ + 1 + k ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
        (l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
      ((thm4KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
        gammaKernelTerm u₁ u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0) =
      gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 * (1 / 4 : ℝ) ^ j *
        (pochhammer (l₁ - u₁) j * pochhammer (l₁ - u₂) j *
            pochhammer (l₂ - u₁) j * pochhammer (l₂ - u₂) j /
          (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
            pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j *
            pochhammer (l₁ + 1) j * pochhammer (l₂ + 1) j)) *
        (thm4KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) := by
  have hp_s1 : pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j ≠ 0 :=
    pochhammer_ne_zero_of_pos (by linarith) j
  have hp_s2 : pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j ≠ 0 :=
    pochhammer_ne_zero_of_pos (by linarith) j
  have hp_l1 : pochhammer (l₁ + 1) j ≠ 0 := pochhammer_ne_zero fun k _ ↦ hl₁ k
  have hp_l2 : pochhammer (l₂ + 1) j ≠ 0 := pochhammer_ne_zero fun k _ ↦ hl₂ k
  have hB : (∏ i ∈ Finset.range j,
      (l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) =
      (pochhammer (l₁ - u₁) j * pochhammer (l₁ - u₂) j *
          pochhammer (l₂ - u₁) j * pochhammer (l₂ - u₂) j) /
        ((4 : ℝ) ^ j * pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
          pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j) := by
    simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [prod_linear_one (l₁ - u₁), prod_linear_one (l₁ - u₂), prod_linear_one (l₂ - u₁),
      prod_linear_one (l₂ - u₂), prod_linear 2 (l₁ + l₂ - u₁ - u₂ - 1) (by norm_num),
      prod_linear 2 (l₁ + l₂ - u₁ - u₂) (by norm_num)]
    have h4 : (2 : ℝ) ^ j * pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
        ((2 : ℝ) ^ j * pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j) =
        (4 : ℝ) ^ j * pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
          pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j := by
      have h24 : (2 : ℝ) ^ j * (2 : ℝ) ^ j = (4 : ℝ) ^ j := by
        rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
      linear_combination
        pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
          pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j * h24
    rw [h4]
  have hK : gammaKernelTerm u₁ u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0 =
      gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 /
        (pochhammer (l₁ + 1) j * pochhammer (l₂ + 1) j) := by
    rw [gammaKernelTerm_def, gammaKernelTerm_def]; simp only [Nat.cast_zero, add_zero]
    rw [inv_Gamma_add_nat_eq hl₁ j, inv_Gamma_add_nat_eq hl₂ j]
    field_simp
  rw [hB, hK, show (1 / 4 : ℝ) ^ j = 1 / (4 : ℝ) ^ j by rw [one_div_pow]]
  have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
  have hs1_ne : l₁ + l₂ - u₁ - u₂ - 1 + 2 * (j : ℝ) ≠ 0 := by linarith
  have hs2_ne : l₁ + l₂ - u₁ - u₂ + 2 * (j : ℝ) ≠ 0 := by linarith
  field_simp

/-- Rising-factorial series expansion of `gammaKernelSum` along
`(u₁, u₂, l₁ + j, l₂ + j)` with convergence rate `+1/4`. -/
theorem gammaKernelSum_pochhammer_thm4 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hl₁ : ∀ k : ℕ, l₁ + 1 + k ≠ 0) (hl₂ : ∀ k : ℕ, l₂ + 1 + k ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 * (1 / 4 : ℝ) ^ j *
          (pochhammer (l₁ - u₁) j * pochhammer (l₁ - u₂) j *
              pochhammer (l₂ - u₁) j * pochhammer (l₂ - u₂) j /
            (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
              pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j *
              pochhammer (l₁ + 1) j * pochhammer (l₂ + 1) j)) *
          (thm4KernelPoly u₁ u₂ l₁ l₂ j /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))))
      (gammaKernelSum u₁ u₂ l₁ l₂) :=
  (gammaKernelSum_hasSum_thm4 hs hu₁ hu₂).congr_fun fun j ↦
    (thm4_kernel_term_eq_pochhammer hs hl₁ hl₂ j).symm

end Papers.arxiv_2505_14392
