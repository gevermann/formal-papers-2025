module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Generalized Hilbert matrix
   operators acting on weighted sequence spaces", arXiv:2504.19743,
   https://arxiv.org/abs/2504.19743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Generalized Hilbert Kernel, Pochhammer Identities, and Analytic Lemmas

This module defines the real Pochhammer symbol
$(\gamma + 1)_s = \Gamma(\gamma + s + 1) / \Gamma(\gamma + 1)$,
the generalized binomial coefficient $\binom{\gamma}{m} = \mathrm{Ring.choose}\ \gamma\ m$, the
generalized Hilbert kernel
$$k_{\alpha,\beta}(m, n) =
\frac{\Gamma(n + m + \beta + 1)}{\Gamma(m + \alpha + 1)\,\Gamma(n + \beta - \alpha + 1)},$$
and the power-law Pochhammer weights $w_1, w_2, \overline{w}_1, \overline{w}_2$, and establishes
all algebraic identities and analytic inequalities of Section 2 of the paper.

## Main declarations

* `Papers.arxiv_2504_19743.pochhammerReal`, `Papers.arxiv_2504_19743.genBinom`,
  `Papers.arxiv_2504_19743.genHilbertKernel`,
  `Papers.arxiv_2504_19743.weightLp1`, `Papers.arxiv_2504_19743.weightLp2`,
  `Papers.arxiv_2504_19743.weightLInfty1`, `Papers.arxiv_2504_19743.weightLInfty2`,
  `Papers.arxiv_2504_19743.weightAlphaZero`: kernel and weight definitions and positivity API.
* `Papers.arxiv_2504_19743.genHilbertKernel_eq_choose_left`,
  `Papers.arxiv_2504_19743.genHilbertKernel_eq_choose_right`: binomial decompositions of
  $k_{\alpha,\beta}(m, n)$ (Lemma 2.1).
* `Papers.arxiv_2504_19743.hasSum_genHilbertKernel_mul_pochhammer_left`,
  `Papers.arxiv_2504_19743.tsum_genHilbertKernel_mul_pochhammer_left`,
  `Papers.arxiv_2504_19743.hasSum_genHilbertKernel_mul_pochhammer_right`,
  `Papers.arxiv_2504_19743.tsum_genHilbertKernel_mul_pochhammer_right`: exact row and column
  generating series for $k_{\alpha,\beta}(m, n)$ on $(0, 1)$ (Lemma 2.2).
* `Papers.arxiv_2504_19743.exp_neg_mul_div_one_sub_le`: exponential lower bound
  $(1 - t)(1 - t e^{-x})^{-1} \ge e^{-t(1 - t)^{-1} x}$ (Lemma 2.3).
* `Papers.arxiv_2504_19743.rpow_neg_eq_inv_Gamma_mul_integral`: Laplace representation
  $y^{-z} = \Gamma(z)^{-1} \int_0^\infty e^{-yx} x^{z-1}\,dx$ (Lemma 2.4).
* `Papers.arxiv_2504_19743.pochhammerReal_le_of_neg`,
  `Papers.arxiv_2504_19743.pochhammerReal_le_of_nonneg`: Constantine's upper bounds on
  $(n + 1)_s$ for $s \in (-1, 0)$ and $s \ge 0$ (Lemma 2.5), together with
  Wendel's two-sided polynomial comparability `exists_pochhammerReal_comparable` and asymptotic
  limit `tendsto_pochhammerReal_div_rpow`.
* `Papers.arxiv_2504_19743.exists_eps_tail_rpow_series_ge`: tail dominance for
  $\sum_{n=0}^\infty (n + \beta + 1)^{-1 - p\varepsilon}$ as $\varepsilon \to 0^+$
  (Lemma 2.6).

## Source correspondence

* `GH-25-R-2-sub.tex`:
  - Section 1 (lines 123–125, 152–175): `genBinom`, `pochhammerReal`, `genHilbertKernel`,
    `weightLp1`, `weightLp2`, `weightLInfty1`, `weightLInfty2`, `weightAlphaZero`.
  - `\label{l-1}` (Lemma 2.1): `genHilbertKernel_eq_choose_left`,
    `genHilbertKernel_eq_choose_right`.
  - `\label{l-2}` (Lemma 2.2): `hasSum_genHilbertKernel_mul_pochhammer_left`,
    `tsum_genHilbertKernel_mul_pochhammer_left`, `hasSum_genHilbertKernel_mul_pochhammer_right`,
    `tsum_genHilbertKernel_mul_pochhammer_right`.
  - `\label{l-5}` (Lemma 2.3): `exp_neg_mul_div_one_sub_le`.
  - `\label{l-4}` (Lemma 2.4): `rpow_neg_eq_inv_Gamma_mul_integral`.
  - `\label{l-3}` (Lemma 2.5): `pochhammerReal_le_of_neg`, `pochhammerReal_le_of_nonneg`.
  - `\label{l-6}` (Lemma 2.6): `exists_eps_tail_rpow_series_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2504_19743

/-! ### Pochhammer symbols, generalized binomials, kernel, and weights -/

section Definitions

/-- The generalized binomial coefficient $\binom{\gamma}{m} = \gamma(\gamma-1)\cdots(\gamma-m+1)/m!$
for $\gamma \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
def genBinom (γ : ℝ) (m : ℕ) : ℝ :=
  Ring.choose γ m

/-- Definitional unfolding of `genBinom`. -/
theorem genBinom_def (γ : ℝ) (m : ℕ) : genBinom γ m = Ring.choose γ m := rfl

@[simp, grind =]
theorem genBinom_zero (γ : ℝ) : genBinom γ 0 = 1 := by
  simp [genBinom_def]

/-- The real Pochhammer symbol $(\gamma + 1)_s := \Gamma(\gamma + s + 1) / \Gamma(\gamma + 1)$
for $\gamma > -1$ and $\gamma + s > -1$. -/
def pochhammerReal (γ s : ℝ) : ℝ :=
  Real.Gamma (γ + s + 1) / Real.Gamma (γ + 1)

/-- Definitional unfolding of `pochhammerReal`. -/
theorem pochhammerReal_def (γ s : ℝ) :
    pochhammerReal γ s = Real.Gamma (γ + s + 1) / Real.Gamma (γ + 1) :=
  rfl

@[simp, grind =]
theorem pochhammerReal_zero {γ : ℝ} (hγ : -1 < γ) : pochhammerReal γ 0 = 1 := by
  rw [pochhammerReal_def, add_zero]
  exact div_self (Real.Gamma_pos_of_pos (by linarith)).ne'

/-- Positivity of `pochhammerReal γ s` when $\gamma > -1$ and $\gamma + s > -1$. -/
theorem pochhammerReal_pos {γ s : ℝ} (hγ : -1 < γ) (hγs : -1 < γ + s) :
    0 < pochhammerReal γ s :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

/-- Nonvanishing of `pochhammerReal γ s` when $\gamma > -1$ and $\gamma + s > -1$. -/
theorem pochhammerReal_ne_zero {γ s : ℝ} (hγ : -1 < γ) (hγs : -1 < γ + s) :
    pochhammerReal γ s ≠ 0 :=
  (pochhammerReal_pos hγ hγs).ne'

/-- Multiplicative composition `(m + 1)_α * (m + α + 1)_{β - α} = (m + 1)_β` for `m : ℕ`. -/
theorem pochhammerReal_mul_shift (m : ℕ) {α β : ℝ} (hα : -1 < α) :
    pochhammerReal (m : ℝ) α * pochhammerReal ((m : ℝ) + α) (β - α) =
      pochhammerReal (m : ℝ) β := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmα : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hm1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [pochhammerReal_def, pochhammerReal_def, pochhammerReal_def]
  have harg : (m : ℝ) + α + (β - α) + 1 = (m : ℝ) + β + 1 := by ring
  rw [harg]
  field_simp [hmα, hm1]

/-- The generalized Hilbert kernel
$k_{\alpha,\beta}(m, n) =
\frac{\Gamma(n + m + \beta + 1)}{\Gamma(m + \alpha + 1)\Gamma(n + \beta - \alpha + 1)}$. -/
def genHilbertKernel (α β : ℝ) (m n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + (m : ℝ) + β + 1) /
    (Real.Gamma ((m : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β - α + 1))

/-- Definitional unfolding of `genHilbertKernel`. -/
theorem genHilbertKernel_def (α β : ℝ) (m n : ℕ) :
    genHilbertKernel α β m n =
      Real.Gamma ((n : ℝ) + (m : ℝ) + β + 1) /
        (Real.Gamma ((m : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β - α + 1)) :=
  rfl

/-- Strict positivity of `genHilbertKernel α β m n` for $\alpha, \beta > -1$ and
$\beta - \alpha > -1$. -/
theorem genHilbertKernel_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    (m n : ℕ) : 0 < genHilbertKernel α β m n := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [genHilbertKernel_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Parameter-index swap symmetry $k_{\alpha,\beta}(m, n) = k_{\beta - \alpha, \beta}(n, m)$. -/
theorem genHilbertKernel_swap (α β : ℝ) (m n : ℕ) :
    genHilbertKernel α β m n = genHilbertKernel (β - α) β n m := by
  rw [genHilbertKernel_def, genHilbertKernel_def]
  have h1 : (n : ℝ) + (m : ℝ) + β + 1 = (m : ℝ) + (n : ℝ) + β + 1 := by ring
  have h4 : (m : ℝ) + β - (β - α) + 1 = (m : ℝ) + α + 1 := by ring
  have h5 : (n : ℝ) + (β - α) + 1 = (n : ℝ) + β - α + 1 := by ring
  rw [h1, h4, h5, mul_comm]

/-- Domain weight $w_1(m) = (m + 1)_\alpha^{-p} (m + 1)_\beta$ for $H_\mu^{\alpha,\beta}$ on
$\ell^p$. -/
def weightLp1 (α β p : ℝ) (m : ℕ) : ℝ :=
  pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) β

/-- Definitional unfolding of `weightLp1`. -/
theorem weightLp1_def (α β p : ℝ) (m : ℕ) :
    weightLp1 α β p m = pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) β :=
  rfl

/-- Codomain weight $w_2(m) = (m + \beta - \alpha + 1)_\alpha^{-p} (m + 1)_\beta$ for
$H_\mu^{\alpha,\beta}$ on $\ell^p$. -/
def weightLp2 (α β p : ℝ) (m : ℕ) : ℝ :=
  pochhammerReal ((m : ℝ) + β - α) α ^ (-p) * pochhammerReal (m : ℝ) β

/-- Definitional unfolding of `weightLp2`. -/
theorem weightLp2_def (α β p : ℝ) (m : ℕ) :
    weightLp2 α β p m = pochhammerReal ((m : ℝ) + β - α) α ^ (-p) * pochhammerReal (m : ℝ) β :=
  rfl

/-- Domain weight $\overline{w}_1(m) = (m + 1)_\alpha^{-1}$ for $H_\mu^{\alpha,\beta}$ on
$\ell^\infty$. -/
def weightLInfty1 (α : ℝ) (m : ℕ) : ℝ :=
  (pochhammerReal (m : ℝ) α)⁻¹

/-- Definitional unfolding of `weightLInfty1`. -/
theorem weightLInfty1_def (α : ℝ) (m : ℕ) :
    weightLInfty1 α m = (pochhammerReal (m : ℝ) α)⁻¹ :=
  rfl

/-- Codomain weight $\overline{w}_2(m) = (m + \beta - \alpha + 1)_\alpha^{-1}$ for
$H_\mu^{\alpha,\beta}$ on $\ell^\infty$. -/
def weightLInfty2 (α β : ℝ) (m : ℕ) : ℝ :=
  (pochhammerReal ((m : ℝ) + β - α) α)⁻¹

/-- Definitional unfolding of `weightLInfty2`. -/
theorem weightLInfty2_def (α β : ℝ) (m : ℕ) :
    weightLInfty2 α β m = (pochhammerReal ((m : ℝ) + β - α) α)⁻¹ :=
  rfl

/-- Weight $w(m) = (m + 1)_\beta$ for the $\alpha = 0$ operator $H_\mu^\beta$ on $\ell^p$. -/
def weightAlphaZero (β : ℝ) (m : ℕ) : ℝ :=
  pochhammerReal (m : ℝ) β

/-- Definitional unfolding of `weightAlphaZero`. -/
theorem weightAlphaZero_def (β : ℝ) (m : ℕ) :
    weightAlphaZero β m = pochhammerReal (m : ℝ) β :=
  rfl

theorem weightLp1_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (p : ℝ) (m : ℕ) :
    0 < weightLp1 α β p m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact mul_pos (Real.rpow_pos_of_pos (pochhammerReal_pos (by linarith) (by linarith)) _)
    (pochhammerReal_pos (by linarith) (by linarith))

theorem weightLp2_pos {α β : ℝ} (hβ : -1 < β) (hβα : -1 < β - α) (p : ℝ) (m : ℕ) :
    0 < weightLp2 α β p m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact mul_pos (Real.rpow_pos_of_pos (pochhammerReal_pos (by linarith) (by linarith)) _)
    (pochhammerReal_pos (by linarith) (by linarith))

theorem weightLInfty1_pos {α : ℝ} (hα : -1 < α) (m : ℕ) : 0 < weightLInfty1 α m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact inv_pos.mpr (pochhammerReal_pos (by linarith) (by linarith))

theorem weightLInfty2_pos {α β : ℝ} (hβ : -1 < β) (hβα : -1 < β - α) (m : ℕ) :
    0 < weightLInfty2 α β m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact inv_pos.mpr (pochhammerReal_pos (by linarith) (by linarith))

theorem weightAlphaZero_pos {β : ℝ} (hβ : -1 < β) (m : ℕ) : 0 < weightAlphaZero β m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact pochhammerReal_pos (by linarith) (by linarith)

@[simp]
theorem weightLp1_zero_left (β p : ℝ) (m : ℕ) :
    weightLp1 0 β p m = weightAlphaZero β m := by
  have hm : -1 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [weightLp1, weightAlphaZero, pochhammerReal_zero hm, Real.one_rpow, one_mul]

@[simp]
theorem weightLp2_zero_left {β : ℝ} (hβ : -1 < β) (p : ℝ) (m : ℕ) :
    weightLp2 0 β p m = weightAlphaZero β m := by
  have hmβ : -1 < (m : ℝ) + β - 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [weightLp2, weightAlphaZero, pochhammerReal_zero hmβ, Real.one_rpow, one_mul]

@[simp]
theorem weightLInfty1_zero_left (m : ℕ) : weightLInfty1 0 m = 1 := by
  have hm : -1 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [weightLInfty1, pochhammerReal_zero hm, inv_one]

@[simp]
theorem weightLInfty2_zero_left {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    weightLInfty2 0 β m = 1 := by
  have hmβ : -1 < (m : ℝ) + β - 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [weightLInfty2, pochhammerReal_zero hmβ, inv_one]

end Definitions

/-! ### Lemma 2.1 and Lemma 2.2: Binomial decompositions and generating series -/

section BinomialSeries

private lemma Gamma_add_nat_eq_prod_range {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + m) = Real.Gamma x * ∏ i ∈ Finset.range m, (x + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxm : x + (m : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxm, ih, Finset.prod_range_succ]
    ring

private lemma descPochhammer_smeval_eq_prod (y : ℝ) (m : ℕ) :
    (descPochhammer ℤ m).smeval y = ∏ i ∈ Finset.range m, (y - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih, Finset.prod_range_succ]
    ring

private lemma prod_range_sub_eq_factorial_choose (y : ℝ) (m : ℕ) :
    (∏ i ∈ Finset.range m, (y - i)) = (m ! : ℝ) * genBinom y m := by
  have hpoch := Ring.descPochhammer_eq_factorial_smul_choose y m
  rw [descPochhammer_smeval_eq_prod, nsmul_eq_mul] at hpoch
  simpa [genBinom_def] using hpoch

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma prod_range_add_eq_neg_one_pow_mul_factorial_choose (x : ℝ) (m : ℕ) :
    (∏ i ∈ Finset.range m, (x + i)) = (-1 : ℝ) ^ m * (m ! : ℝ) * genBinom (-x) m := by
  have h1 : (∏ i ∈ Finset.range m, (x + i)) =
      ∏ i ∈ Finset.range m, ((-1 : ℝ) * (-x - i)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_range_sub_eq_factorial_choose (-x) m, mul_assoc]

/-- **Lemma 2.1 (`\label{l-1}`, first identity)**: for $m, n \in \mathbb{N}$ and
$\alpha, \beta > -1$, $\beta - \alpha > -1$,
$k_{\alpha,\beta}(m, n) =
(-1)^m \binom{-n - \beta - 1}{m} (m + 1)_\alpha^{-1} (n + \beta - \alpha + 1)_\alpha$. -/
theorem genHilbertKernel_eq_choose_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    (m n : ℕ) :
    genHilbertKernel α β m n =
      (-1 : ℝ) ^ m * genBinom (-(n : ℝ) - β - 1) m *
        (pochhammerReal (m : ℝ) α)⁻¹ * pochhammerReal ((n : ℝ) + β - α) α := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnβ : 0 < (n : ℝ) + β + 1 := by linarith
  have hmα : 0 < (m : ℝ) + α + 1 := by linarith
  have hnβα : 0 < (n : ℝ) + β - α + 1 := by linarith
  have hnum : Real.Gamma ((n : ℝ) + (m : ℝ) + β + 1) =
      Real.Gamma ((n : ℝ) + β + 1) * (-1 : ℝ) ^ m * (m ! : ℝ) *
        genBinom (-(n : ℝ) - β - 1) m := by
    have heq : (n : ℝ) + (m : ℝ) + β + 1 = ((n : ℝ) + β + 1) + m := by ring
    have hneg : -((n : ℝ) + β + 1) = -(n : ℝ) - β - 1 := by ring
    rw [heq, Gamma_add_nat_eq_prod_range hnβ m,
      prod_range_add_eq_neg_one_pow_mul_factorial_choose, hneg]
    ring
  have hfac : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := Real.Gamma_nat_eq_factorial m
  rw [genHilbertKernel_def, hnum, pochhammerReal_def, pochhammerReal_def, hfac]
  have harg : (n : ℝ) + β - α + α + 1 = (n : ℝ) + β + 1 := by ring
  rw [harg]
  have hg1 : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hmα).ne'
  have hg2 : Real.Gamma ((n : ℝ) + β - α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hnβα).ne'
  have hg3 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-- **Lemma 2.1 (`\label{l-1}`, second identity)**: for $m, n \in \mathbb{N}$ and
$\alpha, \beta > -1$, $\beta - \alpha > -1$,
$k_{\alpha,\beta}(m, n) = (-1)^n \binom{-m - \beta - 1}{n}
(n + 1)_{\beta - \alpha}^{-1} (m + \alpha + 1)_{\beta - \alpha}$. -/
theorem genHilbertKernel_eq_choose_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    (m n : ℕ) :
    genHilbertKernel α β m n =
      (-1 : ℝ) ^ n * genBinom (-(m : ℝ) - β - 1) n *
        (pochhammerReal (n : ℝ) (β - α))⁻¹ * pochhammerReal ((m : ℝ) + α) (β - α) := by
  rw [genHilbertKernel_swap]
  have h1 := genHilbertKernel_eq_choose_left hβα hβ (by linarith) n m
  have h2 : (m : ℝ) + β - (β - α) = (m : ℝ) + α := by ring
  simpa only [h2] using h1

/-- Specialization of `genHilbertKernel` at $\alpha = 0$:
$k_{0,\beta}(m, n) = \binom{n + m + \beta}{m}$. -/
theorem genHilbertKernel_zero_left {β : ℝ} (hβ : -1 < β) (m n : ℕ) :
    genHilbertKernel 0 β m n = genBinom ((n : ℝ) + (m : ℝ) + β) m := by
  have h1 := genHilbertKernel_eq_choose_left (α := 0) (by norm_num) hβ (by linarith) m n
  have hm : -1 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnβ : -1 < (n : ℝ) + β - 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [pochhammerReal_zero hm, pochhammerReal_zero hnβ, inv_one, mul_one, mul_one] at h1
  have hneg : genBinom (-(n : ℝ) - β - 1) m =
      (-1 : ℝ) ^ m * genBinom ((n : ℝ) + (m : ℝ) + β) m := by
    rw [genBinom_def, genBinom_def]
    have harg : -(n : ℝ) - β - 1 = -((n : ℝ) + β + 1) := by ring
    rw [harg, Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow,
      Int.natAbs_natCast]
    congr 2
    ring
  rw [h1, hneg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Lemma 2.2 (`\label{l-2}`, first series, `HasSum` form)**: for $n \in \mathbb{N}$,
$\alpha, \beta > -1$, $\beta - \alpha > -1$, and $t \in (0, 1)$,
$$\sum_{m=0}^\infty k_{\alpha,\beta}(m, n) t^m (m + 1)_\alpha =
(1 - t)^{-n - \beta - 1}(n + \beta - \alpha + 1)_\alpha.$$ -/
theorem hasSum_genHilbertKernel_mul_pochhammer_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ genHilbertKernel α β m n * t ^ m * pochhammerReal (m : ℝ) α)
      ((1 - t) ^ (-(n : ℝ) - β - 1) * pochhammerReal ((n : ℝ) + β - α) α) := by
  have ht_ball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos ht.1]
    exact ENNReal.ofReal_lt_one.mpr ht.2
  have hfps :=
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((n : ℝ) + β + 1)).hasSum ht_ball
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, zero_add] at hfps
  rw [one_div, ← Real.rpow_neg (sub_nonneg.mpr ht.2.le)] at hfps
  have hsum : HasSum
      (fun m : ℕ ↦ (Ring.choose ((n : ℝ) + β + 1 + m - 1) m * t ^ m) *
        pochhammerReal ((n : ℝ) + β - α) α)
      ((1 - t) ^ (-((n : ℝ) + β + 1)) * pochhammerReal ((n : ℝ) + β - α) α) :=
    hfps.mul_right (pochhammerReal ((n : ℝ) + β - α) α)
  have harg : -((n : ℝ) + β + 1) = -(n : ℝ) - β - 1 := by ring
  rw [harg] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [genHilbertKernel_eq_choose_left hα hβ hβα m n]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hp_ne : pochhammerReal (m : ℝ) α ≠ 0 :=
    pochhammerReal_ne_zero (by linarith) (by linarith)
  have hchoose : (-1 : ℝ) ^ m * genBinom (-(n : ℝ) - β - 1) m =
      Ring.choose ((n : ℝ) + β + 1 + m - 1) m := by
    rw [genBinom_def]
    have hneg_arg : -(n : ℝ) - β - 1 = -((n : ℝ) + β + 1) := by ring
    rw [hneg_arg, Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow,
      Int.natAbs_natCast, ← mul_assoc, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  calc
    (-1 : ℝ) ^ m * genBinom (-(n : ℝ) - β - 1) m * (pochhammerReal (m : ℝ) α)⁻¹ *
        pochhammerReal ((n : ℝ) + β - α) α * t ^ m * pochhammerReal (m : ℝ) α
      = ((-1 : ℝ) ^ m * genBinom (-(n : ℝ) - β - 1) m) *
          ((pochhammerReal (m : ℝ) α)⁻¹ * pochhammerReal (m : ℝ) α) *
          t ^ m * pochhammerReal ((n : ℝ) + β - α) α := by ring
    _ = Ring.choose ((n : ℝ) + β + 1 + m - 1) m * 1 * t ^ m *
          pochhammerReal ((n : ℝ) + β - α) α := by
        rw [hchoose, inv_mul_cancel₀ hp_ne]
    _ = Ring.choose ((n : ℝ) + β + 1 + m - 1) m * t ^ m *
          pochhammerReal ((n : ℝ) + β - α) α := by ring

/-- **Lemma 2.2 (`\label{l-2}`, first series, `tsum` form)**. -/
theorem tsum_genHilbertKernel_mul_pochhammer_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' m : ℕ, genHilbertKernel α β m n * t ^ m * pochhammerReal (m : ℝ) α) =
      (1 - t) ^ (-(n : ℝ) - β - 1) * pochhammerReal ((n : ℝ) + β - α) α :=
  (hasSum_genHilbertKernel_mul_pochhammer_left hα hβ hβα n ht).tsum_eq

/-- **Lemma 2.2 (`\label{l-2}`, second series, `HasSum` form)**: for $m \in \mathbb{N}$,
$\alpha, \beta > -1$, $\beta - \alpha > -1$, and $t \in (0, 1)$,
$$\sum_{n=0}^\infty k_{\alpha,\beta}(m, n) (1 - t)^n (n + 1)_{\beta - \alpha} =
t^{-m - \beta - 1}(m + \alpha + 1)_{\beta - \alpha}.$$ -/
theorem hasSum_genHilbertKernel_mul_pochhammer_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ genHilbertKernel α β m n * (1 - t) ^ n * pochhammerReal (n : ℝ) (β - α))
      (t ^ (-(m : ℝ) - β - 1) * pochhammerReal ((m : ℝ) + α) (β - α)) := by
  have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
  have h := hasSum_genHilbertKernel_mul_pochhammer_left hβα hβ (by linarith) m h1t
  have hsub : 1 - (1 - t) = t := sub_sub_cancel 1 t
  have harg : (m : ℝ) + β - (β - α) = (m : ℝ) + α := by ring
  simp only [hsub, harg, ← genHilbertKernel_swap α β m] at h
  exact h

/-- **Lemma 2.2 (`\label{l-2}`, second series, `tsum` form)**. -/
theorem tsum_genHilbertKernel_mul_pochhammer_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, genHilbertKernel α β m n * (1 - t) ^ n * pochhammerReal (n : ℝ) (β - α)) =
      t ^ (-(m : ℝ) - β - 1) * pochhammerReal ((m : ℝ) + α) (β - α) :=
  (hasSum_genHilbertKernel_mul_pochhammer_right hα hβ hβα m ht).tsum_eq

end BinomialSeries

/-! ### Lemmas 2.3, 2.4, 2.5, and 2.6: Analytic inequalities and asymptotics -/

section AnalyticLemmas

/-- **Lemma 2.3 (`\label{l-5}`, Athanasiou Lemma 1.4)**: for all $x \ge 0$ and $t \in [0, 1)$,
$$(1 - t)(1 - t e^{-x})^{-1} \ge e^{-t(1 - t)^{-1} x}.$$ -/
theorem exp_neg_mul_div_one_sub_le {x t : ℝ} (hx : 0 ≤ x) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.exp (-t * (1 - t)⁻¹ * x) ≤ (1 - t) * (1 - t * Real.exp (-x))⁻¹ := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < 1 - t * Real.exp (-x) := by nlinarith
  have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - t * Real.exp (-x)) * (1 - t)⁻¹ ≤ Real.exp (t * (1 - t)⁻¹ * x) := by
    have hsplit : (1 - t * Real.exp (-x)) * (1 - t)⁻¹ =
        1 + t * (1 - t)⁻¹ * (1 - Real.exp (-x)) := by
      field_simp [h1t.ne']
      ring
    rw [hsplit]
    have hmul : t * (1 - t)⁻¹ * (1 - Real.exp (-x)) ≤ t * (1 - t)⁻¹ * x :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [Real.add_one_le_exp (t * (1 - t)⁻¹ * x)]
  have h3 : (Real.exp (t * (1 - t)⁻¹ * x))⁻¹ ≤ ((1 - t * Real.exp (-x)) * (1 - t)⁻¹)⁻¹ :=
    inv_anti₀ (mul_pos hden (inv_pos.mpr h1t)) h2
  rw [← Real.exp_neg, mul_inv_rev, inv_inv] at h3
  convert h3 using 2
  ring

/-- **Lemma 2.4 (`\label{l-4}`, Athanasiou Lemma 1.5)**: for all $y, z > 0$,
$$y^{-z} = \frac{1}{\Gamma(z)} \int_0^\infty e^{-yx} x^{z-1}\,dx.$$ -/
theorem rpow_neg_eq_inv_Gamma_mul_integral {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    y ^ (-z) = (Real.Gamma z)⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-y * x) * x ^ (z - 1) := by
  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := z - 1) (b := y)
    zero_lt_one (by linarith) hy
  simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hint
  have hcomm : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-y * x) * x ^ (z - 1)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (z - 1) * Real.exp (-y * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  rw [hcomm, hint, mul_comm (y ^ (-z)) (Real.Gamma z),
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hz).ne']

/-- Wendel's upper Gamma-ratio inequality (`0 < x`, `0 ≤ s ≤ 1`):
$\Gamma(x + s) \le x^s \Gamma(x)$, proved from log-convexity of $\Gamma$ on $(0, \infty)$. -/
theorem Gamma_add_le_rpow_mul_Gamma {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) ≤ x ^ s * Real.Gamma x := by
  have hconv := Real.convexOn_log_Gamma
  have hx_mem : x ∈ Set.Ioi (0 : ℝ) := hx
  have hx1_mem : x + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hcomb : (1 - s) * x + s * (x + 1) = x + s := by ring
  have hlog_le := hconv.2 hx_mem hx1_mem (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  simp only [Function.comp_apply, smul_eq_mul, hcomb] at hlog_le
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hlog_le
  have hlog_rhs : (1 - s) * Real.log (Real.Gamma x) +
      s * (Real.log x + Real.log (Real.Gamma x)) =
      Real.log (x ^ s * Real.Gamma x) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hx s).ne' (Real.Gamma_pos_of_pos hx).ne',
      Real.log_rpow hx]
    ring
  rw [hlog_rhs] at hlog_le
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
    Real.exp_log (mul_pos (Real.rpow_pos_of_pos hx s) (Real.Gamma_pos_of_pos hx))] at hexp

/-- Wendel's lower Gamma-ratio inequality (`0 < x`, `0 ≤ s ≤ 1`):
$x \cdot \Gamma(x) \le (x + s)^{1 - s} \Gamma(x + s)$. -/
theorem mul_Gamma_le_rpow_mul_Gamma_add {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x * Real.Gamma x ≤ (x + s) ^ (1 - s) * Real.Gamma (x + s) := by
  have h := Gamma_add_le_rpow_mul_Gamma (x := x + s) (s := 1 - s)
    (by linarith) (sub_nonneg.mpr hs1) (by linarith)
  have harg : x + s + (1 - s) = x + 1 := by ring
  rwa [harg, Real.Gamma_add_one hx.ne'] at h

/-- **Lemma 2.5 (`\label{l-3}`, Constantine Lemma 1, case $s \in (-1, 0)$)**: for $n \in \mathbb{N}$
and $s \in (-1, 0)$,
$$(n + 1)_s \le \frac{(n + 1)^{s + 1}}{n + s + 1}.$$ -/
theorem pochhammerReal_le_of_neg (n : ℕ) {s : ℝ} (hs0 : -1 < s) (hs1 : s < 0) :
    pochhammerReal (n : ℝ) s ≤ ((n : ℝ) + 1) ^ (s + 1) / ((n : ℝ) + s + 1) := by
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hns1 : 0 < (n : ℝ) + s + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hwendel :=
    Gamma_add_le_rpow_mul_Gamma hn1 (by linarith : 0 ≤ s + 1) (by linarith : s + 1 ≤ 1)
  have harg : (n : ℝ) + 1 + (s + 1) = (n : ℝ) + s + 1 + 1 := by ring
  rw [harg, Real.Gamma_add_one hns1.ne'] at hwendel
  rw [pochhammerReal_def, div_le_div_iff₀ (Real.Gamma_pos_of_pos hn1) hns1]
  nlinarith

/-- **Lemma 2.5 (`\label{l-3}`, Constantine Lemma 1, case $s \ge 0$)**: for $n \in \mathbb{N}$ and
$s \ge 0$,
$$(n + 1)_s \le (n + s + 1)^s.$$ -/
theorem pochhammerReal_le_of_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    pochhammerReal (n : ℝ) s ≤ ((n : ℝ) + s + 1) ^ s := by
  set k : ℕ := ⌊s⌋₊
  set r : ℝ := s - (k : ℝ)
  have hk_le : (k : ℝ) ≤ s := Nat.floor_le hs
  have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
  have hr1 : r ≤ 1 := by
    have hlt := Nat.lt_floor_add_one s
    dsimp [r]
    linarith
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hns1 : 0 < (n : ℝ) + s + 1 := by positivity
  have hdecomp : Real.Gamma ((n : ℝ) + s + 1) =
      Real.Gamma (((n : ℝ) + 1) + r) * ∏ i ∈ Finset.range k, (((n : ℝ) + 1 + r) + i) := by
    have heq : (n : ℝ) + s + 1 = (((n : ℝ) + 1) + r) + (k : ℝ) := by dsimp [r]; ring
    rw [heq, Gamma_add_nat_eq_prod_range (by positivity) k]
  have hwendel : Real.Gamma (((n : ℝ) + 1) + r) / Real.Gamma ((n : ℝ) + 1) ≤
      ((n : ℝ) + s + 1) ^ r := by
    rw [div_le_iff₀ (Real.Gamma_pos_of_pos hn1)]
    refine (Gamma_add_le_rpow_mul_Gamma hn1 hr0 hr1).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hn1.le (by linarith) hr0) (Real.Gamma_pos_of_pos hn1).le
  have hprod : (∏ i ∈ Finset.range k, (((n : ℝ) + 1 + r) + i)) ≤ ((n : ℝ) + s + 1) ^ k := by
    have hconst : ((n : ℝ) + s + 1) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) + s + 1) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst]
    refine prod_le_prod_nonneg _ (fun i _ ↦ by positivity) fun i hi ↦ ?_
    have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    dsimp [r]
    linarith
  rw [pochhammerReal_def, hdecomp, mul_div_right_comm]
  have hpow : ((n : ℝ) + s + 1) ^ s = ((n : ℝ) + s + 1) ^ r * ((n : ℝ) + s + 1) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) + s + 1) k, ← Real.rpow_add hns1]
    congr 1
    dsimp [r]
    ring
  rw [hpow]
  exact mul_le_mul hwendel hprod (Finset.prod_nonneg fun i _ ↦ by positivity)
    (Real.rpow_nonneg hns1.le _)

/-- Lower polynomial bound for $(n + 1)_s$ ($s > -1$), yielding two-sided comparability with
$(n + 1)^s$ (used in Section 5, line 584). -/
theorem exists_pochhammerReal_comparable {s : ℝ} (hs : -1 < s) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ,
      C₁ * ((n : ℝ) + 1) ^ s ≤ pochhammerReal (n : ℝ) s ∧
        pochhammerReal (n : ℝ) s ≤ C₂ * ((n : ℝ) + 1) ^ s := by
  by_cases hs0 : s < 0
  · refine ⟨(2 : ℝ) ^ s, Real.rpow_pos_of_pos zero_lt_two s,
      1 / (s + 1), div_pos zero_lt_one (by linarith), fun n ↦ ?_⟩
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hns1 : 0 < (n : ℝ) + s + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hns2 : 0 < (n : ℝ) + s + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · have hlow := mul_Gamma_le_rpow_mul_Gamma_add hn1 (by linarith : 0 ≤ s + 1) (by linarith)
      have harg : (n : ℝ) + 1 + (s + 1) = (n : ℝ) + s + 1 + 1 := by ring
      rw [harg, Real.Gamma_add_one hns1.ne'] at hlow
      have hexp : 1 - (s + 1) = -s := by ring
      rw [hexp] at hlow
      have h1 : ((n : ℝ) + 1) / (((n : ℝ) + s + 2) ^ (-s) * ((n : ℝ) + s + 1)) ≤
          pochhammerReal (n : ℝ) s := by
        rw [pochhammerReal_def, div_le_div_iff₀ (by positivity) (Real.Gamma_pos_of_pos hn1)]
        calc
          ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)
            ≤ ((n : ℝ) + s + 2) ^ (-s) * (((n : ℝ) + s + 1) * Real.Gamma ((n : ℝ) + s + 1)) := by
              convert hlow using 3
              ring
          _ = Real.Gamma ((n : ℝ) + s + 1) * (((n : ℝ) + s + 2) ^ (-s) * ((n : ℝ) + s + 1)) := by
              ring
      have h2 : ((n : ℝ) + s + 2) ^ (-s) ≤ (2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s) := by
        calc
          ((n : ℝ) + s + 2) ^ (-s) ≤ (2 * ((n : ℝ) + 1)) ^ (-s) :=
            Real.rpow_le_rpow hns2.le (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
          _ = (2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s) :=
            Real.mul_rpow zero_le_two hn1.le
      have h3 : (n : ℝ) + s + 1 ≤ (n : ℝ) + 1 := by linarith
      calc
        (2 : ℝ) ^ s * ((n : ℝ) + 1) ^ s
          = ((n : ℝ) + 1) / ((2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s) * ((n : ℝ) + 1)) := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_neg hn1.le]
            field_simp [hn1.ne', (Real.rpow_pos_of_pos zero_lt_two (-s)).ne']
        _ ≤ ((n : ℝ) + 1) / (((n : ℝ) + s + 2) ^ (-s) * ((n : ℝ) + s + 1)) := by
            gcongr
        _ ≤ pochhammerReal (n : ℝ) s := h1
    · refine (pochhammerReal_le_of_neg n hs hs0).trans ?_
      have hpow : ((n : ℝ) + 1) ^ (s + 1) = ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) := by
        rw [Real.rpow_add_one hn1.ne']
      have hden : (s + 1) * ((n : ℝ) + 1) ≤ (n : ℝ) + s + 1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hs1_pos : 0 < (s + 1) * ((n : ℝ) + 1) := mul_pos (by linarith) hn1
      rw [hpow]
      calc
        ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) / ((n : ℝ) + s + 1)
          ≤ ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) / ((s + 1) * ((n : ℝ) + 1)) := by gcongr
        _ = 1 / (s + 1) * ((n : ℝ) + 1) ^ s := by
            field_simp [hn1.ne', (by linarith : s + 1 ≠ 0)]
  · push Not at hs0
    set k : ℕ := ⌊s⌋₊
    set r : ℝ := s - (k : ℝ)
    have hk_le : (k : ℝ) ≤ s := Nat.floor_le hs0
    have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
    have hr1 : r ≤ 1 := by
      have hlt := Nat.lt_floor_add_one s
      dsimp [r]
      linarith
    refine ⟨(1 + r) ^ (-(1 - r)), Real.rpow_pos_of_pos (by linarith) _,
      (s + 1) ^ s, Real.rpow_pos_of_pos (by linarith) _, fun n ↦ ?_⟩
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hns1 : 0 < (n : ℝ) + s + 1 := by positivity
    refine ⟨?_, ?_⟩
    · have hdecomp : Real.Gamma ((n : ℝ) + s + 1) =
          Real.Gamma (((n : ℝ) + 1) + r) * ∏ i ∈ Finset.range k, (((n : ℝ) + 1 + r) + i) := by
        have heq : (n : ℝ) + s + 1 = (((n : ℝ) + 1) + r) + (k : ℝ) := by dsimp [r]; ring
        rw [heq, Gamma_add_nat_eq_prod_range (by positivity) k]
      have hlow := mul_Gamma_le_rpow_mul_Gamma_add hn1 hr0 hr1
      have hratio : ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) ^ (1 - r) ≤
          Real.Gamma (((n : ℝ) + 1) + r) / Real.Gamma ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (Real.Gamma_pos_of_pos hn1)]
        linarith
      have hratio2 : (1 + r) ^ (-(1 - r)) * ((n : ℝ) + 1) ^ r ≤
          ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) ^ (1 - r) := by
        have h1 : (n : ℝ) + 1 + r ≤ (1 + r) * ((n : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : ((n : ℝ) + 1 + r) ^ (1 - r) ≤ ((1 + r) * ((n : ℝ) + 1)) ^ (1 - r) :=
          Real.rpow_le_rpow (by positivity) h1 (sub_nonneg.mpr hr1)
        rw [Real.mul_rpow (by linarith) hn1.le] at h2
        have hpow_n1 : ((n : ℝ) + 1) ^ (1 - r) * ((n : ℝ) + 1) ^ r = (n : ℝ) + 1 := by
          rw [← Real.rpow_add hn1, sub_add_cancel, Real.rpow_one]
        have hr_eq : ((n : ℝ) + 1) ^ r = ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 - r) := by
          rw [eq_div_iff (by positivity), mul_comm, hpow_n1]
        rw [Real.rpow_neg (by linarith), hr_eq]
        calc
          ((1 + r) ^ (1 - r))⁻¹ * (((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 - r))
            = ((n : ℝ) + 1) / ((1 + r) ^ (1 - r) * ((n : ℝ) + 1) ^ (1 - r)) := by ring
          _ ≤ ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) ^ (1 - r) := by gcongr
      have hprod : ((n : ℝ) + 1) ^ k ≤ ∏ i ∈ Finset.range k, (((n : ℝ) + 1 + r) + i) := by
        have hconst : ((n : ℝ) + 1) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) + 1) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hconst]
        refine prod_le_prod_nonneg _ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        linarith [Nat.cast_nonneg (α := ℝ) i]
      have hpow : ((n : ℝ) + 1) ^ s = ((n : ℝ) + 1) ^ r * ((n : ℝ) + 1) ^ k := by
        rw [← Real.rpow_natCast ((n : ℝ) + 1) k, ← Real.rpow_add hn1]
        congr 1
        dsimp [r]
        ring
      rw [pochhammerReal_def, hdecomp, mul_div_right_comm, hpow, ← mul_assoc]
      exact mul_le_mul (hratio2.trans hratio) hprod (pow_nonneg hn1.le _)
        (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos hn1).le)
    · refine (pochhammerReal_le_of_nonneg n hs0).trans ?_
      have h1 : (n : ℝ) + s + 1 ≤ (s + 1) * ((n : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        ((n : ℝ) + s + 1) ^ s ≤ ((s + 1) * ((n : ℝ) + 1)) ^ s :=
          Real.rpow_le_rpow hns1.le h1 hs0
        _ = (s + 1) ^ s * ((n : ℝ) + 1) ^ s := Real.mul_rpow (by linarith) hn1.le

private lemma tendsto_nat_add_one_div_add_const (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + c)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ (c - 1) / ((n : ℝ) + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ 1 - (c - 1) / ((n : ℝ) + c)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈|c|⌉₊] with n hn
  have hcn : |c| < (n : ℝ) := Nat.lt_of_ceil_lt hn
  have hne : (n : ℝ) + c ≠ 0 := by linarith [(abs_lt.mp hcn).1]
  field_simp
  ring

private lemma tendsto_rpow_const_of_tendsto_one {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ f n ^ c) atTop (𝓝 1) := by
  have h := hf.rpow (tendsto_const_nhds (x := c)) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
  rwa [Real.one_rpow] at h

/-- Asymptotic limit $(n + 1)_\beta^{1/p} (n + \beta + 1)^{-\beta/p} \to 1$ as $n \to \infty$
(line 460 of the paper). -/
theorem tendsto_pochhammerReal_div_rpow {β : ℝ} (hβ : -1 < β) (p : ℝ) :
    Tendsto (fun n : ℕ ↦
      pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ pochhammerReal (n : ℝ) β * ((n : ℝ) + β + 1) ^ (-β))
      atTop (𝓝 1) := by
    by_cases hβ0 : β < 0
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ (((n : ℝ) + β + 1) / ((n : ℝ) + β + 2)) ^ (-β) *
          (((n : ℝ) + 1) / ((n : ℝ) + β + 1)))
        (h := fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) + β + 1)) ^ (β + 1)) ?_ ?_ ?_ ?_
      · have hlim1_base : Tendsto (fun n : ℕ ↦ ((n : ℝ) + β + 1) / ((n : ℝ) + β + 2))
            atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + β + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
                tendsto_const_nhds)
          have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + β + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub h0
          rw [sub_zero] at hsub
          refine hsub.congr' ?_
          filter_upwards [eventually_gt_atTop 1] with n _
          have hnb2 : (n : ℝ) + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          field_simp
          ring
        have hlim1 := tendsto_rpow_const_of_tendsto_one hlim1_base (-β)
        have hlim2 := tendsto_nat_add_one_div_add_const (β + 1)
        have hmul_lim := hlim1.mul hlim2
        simp only [one_mul, ← add_assoc] at hmul_lim
        exact hmul_lim
      · have hlim := tendsto_rpow_const_of_tendsto_one
          (tendsto_nat_add_one_div_add_const (β + 1)) (β + 1)
        simp only [← add_assoc] at hlim
        exact hlim
      · refine Eventually.of_forall fun n ↦ ?_
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        have hnb1 : 0 < (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hnb2 : 0 < (n : ℝ) + β + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hlow := mul_Gamma_le_rpow_mul_Gamma_add hn1 (by linarith : 0 ≤ β + 1) (by linarith)
        have harg : (n : ℝ) + 1 + (β + 1) = (n : ℝ) + β + 1 + 1 := by ring
        rw [harg, Real.Gamma_add_one hnb1.ne'] at hlow
        have hexp : 1 - (β + 1) = -β := by ring
        rw [hexp] at hlow
        have hlow' : ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) ≤
            ((n : ℝ) + β + 2) ^ (-β) * (((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + β + 1)) := by
          convert hlow using 3
          ring
        rw [Real.div_rpow hnb1.le hnb2.le, pochhammerReal_def,
          div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          ((n : ℝ) + β + 1) ^ (-β) * ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)
            = ((n : ℝ) + β + 1) ^ (-β) * (((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by ring
          _ ≤ ((n : ℝ) + β + 1) ^ (-β) *
                (((n : ℝ) + β + 2) ^ (-β) * (((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + β + 1))) :=
              mul_le_mul_of_nonneg_left hlow' (by positivity)
          _ = Real.Gamma ((n : ℝ) + β + 1) * ((n : ℝ) + β + 1) ^ (-β) *
                (((n : ℝ) + β + 2) ^ (-β) * ((n : ℝ) + β + 1)) := by ring
      · refine Eventually.of_forall fun n ↦ ?_
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        have hnb1 : 0 < (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hub := pochhammerReal_le_of_neg n hβ hβ0
        rw [Real.div_rpow hn1.le hnb1.le, Real.rpow_neg hnb1.le]
        calc
          pochhammerReal (n : ℝ) β * (((n : ℝ) + β + 1) ^ β)⁻¹
            ≤ (((n : ℝ) + 1) ^ (β + 1) / ((n : ℝ) + β + 1)) *
                (((n : ℝ) + β + 1) ^ β)⁻¹ := by gcongr
          _ = ((n : ℝ) + 1) ^ (β + 1) / (((n : ℝ) + β + 1) ^ β * ((n : ℝ) + β + 1)) := by
              field_simp
          _ = ((n : ℝ) + 1) ^ (β + 1) / ((n : ℝ) + β + 1) ^ (β + 1) := by
              rw [Real.rpow_add_one hnb1.ne']
    · push Not at hβ0
      set k : ℕ := ⌊β⌋₊
      set r : ℝ := β - (k : ℝ)
      have hk_le : (k : ℝ) ≤ β := Nat.floor_le hβ0
      have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
      have hr1 : r ≤ 1 := by
        have hlt := Nat.lt_floor_add_one β
        dsimp [r]
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) + β + 1)) ^ k *
          (((n : ℝ) + 1) / ((n : ℝ) + 1 + r)) ^ (1 - r) *
          (((n : ℝ) + 1) / ((n : ℝ) + β + 1)) ^ r)
        (h := fun _ : ℕ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · have hlim_a := tendsto_nat_add_one_div_add_const (β + 1)
        have hlim_b := tendsto_nat_add_one_div_add_const (1 + r)
        have h1 := (hlim_a.pow k).mul (tendsto_rpow_const_of_tendsto_one hlim_b (1 - r))
        have h2 := h1.mul (tendsto_rpow_const_of_tendsto_one hlim_a r)
        simp only [one_pow, one_mul, ← add_assoc] at h2
        exact h2
      · refine Eventually.of_forall fun n ↦ ?_
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        have hnb1 : 0 < (n : ℝ) + β + 1 := by positivity
        have hdecomp : Real.Gamma ((n : ℝ) + β + 1) =
            Real.Gamma (((n : ℝ) + 1) + r) * ∏ i ∈ Finset.range k, (((n : ℝ) + 1 + r) + i) := by
          have heq : (n : ℝ) + β + 1 = (((n : ℝ) + 1) + r) + (k : ℝ) := by dsimp [r]; ring
          rw [heq, Gamma_add_nat_eq_prod_range (by positivity) k]
        have hlow := mul_Gamma_le_rpow_mul_Gamma_add hn1 hr0 hr1
        have hratio : ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) ^ (1 - r) ≤
            Real.Gamma (((n : ℝ) + 1) + r) / Real.Gamma ((n : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (Real.Gamma_pos_of_pos hn1)]
          linarith
        have hprod : ((n : ℝ) + 1) ^ k ≤ ∏ i ∈ Finset.range k, (((n : ℝ) + 1 + r) + i) := by
          have hconst : ((n : ℝ) + 1) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) + 1) := by
            rw [Finset.prod_const, Finset.card_range]
          rw [hconst]
          refine prod_le_prod_nonneg _ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          linarith [Nat.cast_nonneg (α := ℝ) i]
        have hpow_nb : ((n : ℝ) + β + 1) ^ β =
            ((n : ℝ) + β + 1) ^ (k : ℝ) * ((n : ℝ) + β + 1) ^ r := by
          rw [← Real.rpow_add hnb1]
          congr 1; dsimp [r]; ring
        rw [pochhammerReal_def, hdecomp, mul_div_right_comm, Real.rpow_neg hnb1.le, hpow_nb,
          Real.rpow_natCast, div_pow,
          Real.div_rpow hn1.le (by positivity : 0 ≤ (n : ℝ) + 1 + r),
          Real.div_rpow hn1.le hnb1.le]
        have halg : (((n : ℝ) + 1) ^ k / ((n : ℝ) + β + 1) ^ k) *
            (((n : ℝ) + 1) ^ (1 - r) / ((n : ℝ) + 1 + r) ^ (1 - r)) *
            (((n : ℝ) + 1) ^ r / ((n : ℝ) + β + 1) ^ r) =
            (((n : ℝ) + 1) / ((n : ℝ) + 1 + r) ^ (1 - r)) * ((n : ℝ) + 1) ^ k *
              (((n : ℝ) + β + 1) ^ k * ((n : ℝ) + β + 1) ^ r)⁻¹ := by
          have hpow_n1 : ((n : ℝ) + 1) ^ (1 - r) * ((n : ℝ) + 1) ^ r = (n : ℝ) + 1 := by
            rw [← Real.rpow_add hn1, sub_add_cancel, Real.rpow_one]
          have hne_r : ((n : ℝ) + 1 + r) ^ (1 - r) ≠ 0 := by positivity
          have hne_k : ((n : ℝ) + β + 1) ^ k ≠ 0 := by positivity
          have hne_br : ((n : ℝ) + β + 1) ^ r ≠ 0 := by positivity
          calc
            (((n : ℝ) + 1) ^ k / ((n : ℝ) + β + 1) ^ k) *
                (((n : ℝ) + 1) ^ (1 - r) / ((n : ℝ) + 1 + r) ^ (1 - r)) *
                (((n : ℝ) + 1) ^ r / ((n : ℝ) + β + 1) ^ r)
              = (((n : ℝ) + 1) ^ (1 - r) * ((n : ℝ) + 1) ^ r) / ((n : ℝ) + 1 + r) ^ (1 - r) *
                  ((n : ℝ) + 1) ^ k * (((n : ℝ) + β + 1) ^ k * ((n : ℝ) + β + 1) ^ r)⁻¹ := by
                  field_simp
            _ = (((n : ℝ) + 1) / ((n : ℝ) + 1 + r) ^ (1 - r)) * ((n : ℝ) + 1) ^ k *
                  (((n : ℝ) + β + 1) ^ k * ((n : ℝ) + β + 1) ^ r)⁻¹ := by rw [hpow_n1]
        rw [halg]
        gcongr
      · refine Eventually.of_forall fun n ↦ ?_
        have hnb1 : 0 < (n : ℝ) + β + 1 := by positivity
        have hub := pochhammerReal_le_of_nonneg n hβ0
        rw [Real.rpow_neg hnb1.le]
        calc
          pochhammerReal (n : ℝ) β * (((n : ℝ) + β + 1) ^ β)⁻¹
            ≤ ((n : ℝ) + β + 1) ^ β * (((n : ℝ) + β + 1) ^ β)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hnb1 _).ne'
  have hlim_p := tendsto_rpow_const_of_tendsto_one h1 (1 / p)
  refine hlim_p.congr fun n ↦ ?_
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp1 : 0 ≤ pochhammerReal (n : ℝ) β :=
    (pochhammerReal_pos (by linarith) (by linarith)).le
  have hp2 : 0 ≤ ((n : ℝ) + β + 1) ^ (-β) :=
    Real.rpow_nonneg (by linarith) _
  rw [Real.mul_rpow hp1 hp2, ← Real.rpow_mul (by linarith)]
  congr 2
  ring

private lemma antitoneOn_integral_Ioi_le_tsum {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_nonneg : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_sum : Summable fun n : ℕ ↦ f n) :
    (∫ x in Set.Ioi (0 : ℝ), f x) ≤ ∑' n : ℕ, f n := by
  have h_tendsto := intervalIntegral_tendsto_integral_Ioi (a := 0) (b := fun N : ℕ ↦ (N : ℝ))
    hf_int tendsto_natCast_atTop_atTop
  have hint_zero (N : ℕ) : IntervalIntegrable f volume (0 : ℝ) (N : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)]
    exact hf_int.mono_set Set.Ioc_subset_Ioi_self
  have hint_sub (n : ℕ) : IntervalIntegrable f volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (Nat.cast_nonneg n)))
  refine le_of_tendsto h_tendsto (Eventually.of_forall fun N ↦ ?_)
  have hsplit : (∫ x in (0 : ℝ)..(N : ℝ), f x) =
      ∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih,
        intervalIntegral.integral_add_adjacent_intervals (hint_zero N) (hint_sub N)]
  rw [hsplit]
  calc
    (∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x)
      ≤ ∑ n ∈ Finset.range N, f n := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have hint_le := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
          hle (hint_sub n) intervalIntegrable_const
          fun x hx ↦ hf_anti (Nat.cast_nonneg n) ((Nat.cast_nonneg n).trans hx.1) hx.1
        simpa using hint_le
    _ ≤ ∑' n : ℕ, f n := hf_sum.sum_le_tsum _ fun n _ ↦ hf_nonneg n (Nat.cast_nonneg n)

/-- **Lemma 2.6**: let $p \ge 1$, $\beta > -1$, $\rho \in (0, 1)$, and
$N_0 \in \mathbb{N}$. For $a_n(\varepsilon) = (n + \beta + 1)^{-1 - p\varepsilon}$, there exists
$\varepsilon_1 \in (0, \frac{1}{p}(\beta + 1))$ such that for all
$\varepsilon \in (0, \varepsilon_1]$,
$$\sum_{n = N_0 + 1}^\infty a_n(\varepsilon) \ge (1 - \rho) \sum_{n=0}^\infty a_n(\varepsilon).$$ -/
theorem exists_eps_tail_rpow_series_ge {p β ρ : ℝ} (hp : 1 ≤ p) (hβ : -1 < β)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N₀ : ℕ) :
    ∃ ε₁ > 0, ε₁ < (1 / p) * (β + 1) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      (1 - ρ) * (∑' n : ℕ, ((n : ℝ) + β + 1) ^ (-1 - p * ε)) ≤
        ∑' n : ℕ, (((n + N₀ + 1 : ℕ) : ℝ) + β + 1) ^ (-1 - p * ε) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hβ1 : 0 < β + 1 := by linarith
  let C₁ : ℝ := p * max 1 (β + 1) ^ (β + 1)
  have hC₁ : 0 < C₁ := by positivity
  let C₂ : ℝ := max ((β + 1)⁻¹) ((β + 1) ^ (-1 - (β + 1)))
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (inv_pos.mpr hβ1) (le_max_left _ _)
  let ε₁ : ℝ := min (((1 / p) * (β + 1)) / 2) (ρ / (C₁ * C₂ * ((N₀ : ℝ) + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁_lt : ε₁ < (1 / p) * (β + 1) :=
    (min_le_left _ _).trans_lt (half_lt_self (by positivity))
  refine ⟨ε₁, hε₁_pos, hε₁_lt, fun ε hε0 hε1 ↦ ?_⟩
  have hε_upper : ε < (1 / p) * (β + 1) := hε1.trans_lt hε₁_lt
  have hpε_pos : 0 < p * ε := mul_pos hp0 hε0
  have hpε_lt : p * ε < β + 1 := by
    have h := (mul_lt_mul_iff_of_pos_left hp0).mpr hε_upper
    rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at h
  let f : ℝ → ℝ := fun x ↦ (x + β + 1) ^ (-1 - p * ε)
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp [f]
    have hx0 : 0 ≤ x := hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hf_nonneg : ∀ x ≥ 0, 0 ≤ f x := fun x hx ↦ Real.rpow_nonneg (by linarith) _
  have hd_f : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + β + 1) ^ (-p * ε) / (-p * ε)) (f x) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hbase : 0 < x + β + 1 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ t + β + 1) 1 x := by
      simpa using ((hasDerivAt_id x).add_const β).add_const 1
    have hd2 := (hd1.rpow_const (p := -p * ε) (Or.inl hbase.ne')).div_const (-p * ε)
    refine hd2.congr_deriv ?_
    dsimp [f]
    have hexp : -p * ε - 1 = -1 - p * ε := by ring
    rw [hexp, one_mul, mul_div_cancel_left₀ _ (by linarith : -p * ε ≠ 0)]
  have ht_f : Tendsto (fun t : ℝ ↦ (t + β + 1) ^ (-p * ε) / (-p * ε)) atTop
      (𝓝 (0 / (-p * ε))) := by
    apply Tendsto.div_const
    have hlim_base : Tendsto (fun t : ℝ ↦ t + β + 1) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    have hcomp : (fun t : ℝ ↦ (t + β + 1) ^ (-p * ε)) =
        (fun x : ℝ ↦ x ^ (-(p * ε))) ∘ (fun t : ℝ ↦ t + β + 1) := by
      ext t
      simp [neg_mul]
    rw [hcomp]
    exact (tendsto_rpow_neg_atTop hpε_pos).comp hlim_base
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hd_f (fun x hx ↦ hf_nonneg x hx.le) ht_f
  have hint_val : (∫ x in Set.Ioi (0 : ℝ), f x) = ((β + 1) ^ (-p * ε)) / (p * ε) := by
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hd_f hf_int ht_f
    simp only [zero_add, zero_div, zero_sub] at h0
    rw [h0]
    field_simp [hp0.ne', hε0.ne']
  have hf_sum : Summable fun n : ℕ ↦ f n := by
    have hnat : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-1 - p * ε) := by
      have h0 := (Real.summable_nat_rpow_inv (p := 1 + p * ε)).mpr (by linarith)
      refine (Summable.comp_injective h0 (add_left_injective 1)).congr fun n ↦ ?_
      rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity)]
      congr 2
      ring
    let c : ℝ := min 1 (β + 1)
    have hc : 0 < c := lt_min zero_lt_one hβ1
    refine (hnat.mul_left (c ^ (-1 - p * ε))).of_nonneg_of_le
      (fun n ↦ hf_nonneg n (Nat.cast_nonneg n)) fun n ↦ ?_
    dsimp [f]
    have hbase : c * ((n : ℝ) + 1) ≤ (n : ℝ) + β + 1 := by
      have hc1 : c ≤ 1 := min_le_left _ _
      have hc2 : c ≤ β + 1 := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      ((n : ℝ) + β + 1) ^ (-1 - p * ε)
        ≤ (c * ((n : ℝ) + 1)) ^ (-1 - p * ε) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
      _ = c ^ (-1 - p * ε) * ((n : ℝ) + 1) ^ (-1 - p * ε) :=
          Real.mul_rpow hc.le (by positivity)
  have hS_lower : (C₁ * ε)⁻¹ ≤ ∑' n : ℕ, f n := by
    have hβ_pow : (β + 1) ^ (p * ε) ≤ max 1 (β + 1) ^ (β + 1) := by
      calc
        (β + 1) ^ (p * ε) ≤ max 1 (β + 1) ^ (p * ε) :=
          Real.rpow_le_rpow hβ1.le (le_max_right _ _) hpε_pos.le
        _ ≤ max 1 (β + 1) ^ (β + 1) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hpε_lt.le
    have hS_ge : ((β + 1) ^ (-p * ε)) / (p * ε) ≤ ∑' n : ℕ, f n := by
      rw [← hint_val]
      exact antitoneOn_integral_Ioi_le_tsum hf_anti hf_nonneg hf_int hf_sum
    have hinv_le : (C₁ * ε)⁻¹ ≤ ((β + 1) ^ (-p * ε)) / (p * ε) := by
      rw [neg_mul, Real.rpow_neg hβ1.le, div_eq_mul_inv, ← mul_inv, mul_comm ((β + 1) ^ (p * ε))]
      refine inv_anti₀ (by positivity) ?_
      dsimp [C₁]
      calc
        p * ε * (β + 1) ^ (p * ε)
          ≤ p * ε * max 1 (β + 1) ^ (β + 1) := by gcongr
        _ = p * max 1 (β + 1) ^ (β + 1) * ε := by ring
    exact hinv_le.trans hS_ge
  have hhead_upper : (∑ n ∈ Finset.range (N₀ + 1), f n) ≤ C₂ * ((N₀ : ℝ) + 1) := by
    have hterm : ∀ n ∈ Finset.range (N₀ + 1), f n ≤ C₂ := fun n _ ↦ by
      dsimp [f]
      have hbase : β + 1 ≤ (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        ((n : ℝ) + β + 1) ^ (-1 - p * ε)
          ≤ (β + 1) ^ (-1 - p * ε) :=
            Real.rpow_le_rpow_of_nonpos hβ1 hbase (by linarith)
        _ ≤ C₂ := by
            rcases le_or_gt 1 (β + 1) with h1 | h1
            · refine (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -1 - p * ε ≤ -1)).trans ?_
              rw [Real.rpow_neg_one]
              exact le_max_left _ _
            · refine (Real.rpow_le_rpow_of_exponent_ge hβ1 h1.le
                (by linarith : -1 - (β + 1) ≤ -1 - p * ε)).trans ?_
              exact le_max_right _ _
    calc
      (∑ n ∈ Finset.range (N₀ + 1), f n)
        ≤ ∑ _n ∈ Finset.range (N₀ + 1), C₂ := Finset.sum_le_sum hterm
      _ = ((N₀ : ℝ) + 1) * C₂ := by simp [Finset.sum_const, Finset.card_range]
      _ = C₂ * ((N₀ : ℝ) + 1) := mul_comm _ _
  have hsplit := hf_sum.sum_add_tsum_nat_add (N₀ + 1)
  have hhead_le : (∑ n ∈ Finset.range (N₀ + 1), f n) ≤ ρ * ∑' n : ℕ, f n := by
    have hε_bound : C₁ * C₂ * ((N₀ : ℝ) + 1) * ε ≤ ρ := by
      have hle : ε ≤ ρ / (C₁ * C₂ * ((N₀ : ℝ) + 1)) := hε1.trans (min_le_right _ _)
      have hmul := (le_div_iff₀ (by positivity)).mp hle
      linarith
    calc
      (∑ n ∈ Finset.range (N₀ + 1), f n)
        ≤ C₂ * ((N₀ : ℝ) + 1) := hhead_upper
      _ = (C₁ * C₂ * ((N₀ : ℝ) + 1) * ε) * (C₁ * ε)⁻¹ := by
          field_simp [hC₁.ne', hε0.ne']
      _ ≤ ρ * ∑' n : ℕ, f n := mul_le_mul hε_bound hS_lower (by positivity) hρ0.le
  have htail : (1 - ρ) * (∑' n : ℕ, f n) ≤ ∑' n : ℕ, f (n + (N₀ + 1)) := by
    have hsum_nonneg : 0 ≤ ∑' n : ℕ, f n :=
      tsum_nonneg fun n ↦ hf_nonneg n (Nat.cast_nonneg n)
    have hsplit' : (∑ i ∈ Finset.range (N₀ + 1), f i) + ∑' i : ℕ, f (i + (N₀ + 1)) =
        ∑' i : ℕ, f i := by
      simpa only [Nat.cast_add, Nat.cast_one] using hsplit
    nlinarith [hsplit', hhead_le]
  refine htail.trans_eq ?_
  refine tsum_congr fun n ↦ ?_
  dsimp [f]
  congr 1
  push_cast
  ring

end AnalyticLemmas

end Papers.arxiv_2504_19743
