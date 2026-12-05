module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.PoincareComposition
public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.MellinZeta

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 2.1 Asymptotics and Positivity of the Descending-Staircase Series $Z_m^{[\ell]}(t)$

This module formalizes Section 2 Proposition 2.1 (explicit coefficients and complete small-$t$
asymptotic expansion of $Z_m^{[\ell]}(t)$), strict positivity $Z_m^{[\ell]}(t) > 0$, and the
large-$t$ limit $Z_m^{[\ell]}(t) e^t \to 1$ from Abdelmalek Abdesselam, *Proof of a conjecture by
Starr and log-concavity for random commuting permutations* (`arXiv:2506.06894v1`), proved under
standard Lean axioms. Further specializations (Lemmas 2.2--2.3, $U_\ell, V_\ell$, and
$Z_{\ell+1}^{[\ell]}, Z_{\ell+2}^{[\ell]}$) are formalized in `StaircaseExpansions.lean`.

## Main declarations

- `Papers.arxiv_2506_06894.staircaseAlpha`, `Papers.arxiv_2506_06894.staircaseZCoeff`,
  `Papers.arxiv_2506_06894.staircaseExpSet`: descending-staircase parameters, explicit real
  expansion coefficients, and integer exponent set.
- `Papers.arxiv_2506_06894.staircaseZ_pos`,
  `Papers.arxiv_2506_06894.tendsto_staircaseZ_mul_exp_atTop`: strict positivity on $(0, \infty)$
  and large-$t$ asymptotic $Z_m^{[\ell]}(t) \sim e^{-t}$.
- `Papers.arxiv_2506_06894.ofReal_staircaseZCoeff`,
  `Papers.arxiv_2506_06894.multiZCoeff_staircaseAlpha_eq`,
  `Papers.arxiv_2506_06894.staircaseZ_asymptotic_expansion_isBigO`,
  `Papers.arxiv_2506_06894.staircaseZ_asymptotic_expansion`: Proposition 2.1 explicit
  coefficient evaluation and complete small-$t$ asymptotic expansion of $Z_m^{[\ell]}(t)$.
- `Papers.arxiv_2506_06894.staircaseZCoeff_two_zero_one_zero_eq`,
  `Papers.arxiv_2506_06894.staircaseZCoeff_two_zero_one_zero_ne_printed`: counterexample to the
  missing $(-1)^a / a!$ prefactor on line 578 of the source.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 544--658: `Papers.arxiv_2506_06894.staircaseZCoeff`,
  `Papers.arxiv_2506_06894.ofReal_staircaseZCoeff`,
  `Papers.arxiv_2506_06894.staircaseZ_asymptotic_expansion_isBigO`,
  `Papers.arxiv_2506_06894.staircaseZ_asymptotic_expansion`.
- Lines 838--839: `Papers.arxiv_2506_06894.tendsto_staircaseZ_mul_exp_atTop`.

## Formalization Notes

In `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`), line 578 in the display of Proposition 2.1
for $a \in \mathbb{N} \cap S_{\ell, m}$ and $b = 0$ omits the prefactor $(-1)^a / a!$ in front of
the $\zeta'$ sum $\sum_{j \ne a+m+1} \zeta'(-a-m+j) \prod_{r \notin \{a+m+1, j\}} \zeta(-a-m+r)$.
`staircaseZCoeff` and `multiZCoeff_staircaseAlpha_eq` record the exact formula with $(-1)^a / a!$
multiplying both terms; `staircaseZCoeff_two_zero_one_zero_ne_printed` exhibits a concrete
counterexample at $(\ell, m, a, b) = (2, 0, 1, 0)$.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Complex Filter Finset Topology

/-! ### Staircase parameters, strict positivity, and large-$t$ limit -/

/-- Descending-staircase parameter vector $(m, m - 1, \dots, m - \ell + 1) \in \mathbb{C}^\ell$. -/
def staircaseAlpha (ℓ : ℕ) (m : ℤ) : Fin ℓ → ℂ :=
  fun j ↦ ((m - (j : ℤ) : ℤ) : ℂ)

theorem staircaseAlpha_def (ℓ : ℕ) (m : ℤ) :
    staircaseAlpha ℓ m = fun j : Fin ℓ ↦ ((m - (j : ℤ) : ℤ) : ℂ) := by rfl

@[simp]
theorem staircaseAlpha_apply (ℓ : ℕ) (m : ℤ) (j : Fin ℓ) :
    staircaseAlpha ℓ m j = ((m - (j : ℤ) : ℤ) : ℂ) := by rfl

private lemma staircaseZ_term_pos (ℓ : ℕ) (m : ℤ) (t : ℝ) (δ : Fin ℓ → ℕ+) :
    0 < (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
      Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) := by
  refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) (Real.exp_pos _)
  exact zpow_pos (Nat.cast_pos.mpr (δ j).pos) _

/-- Strict positivity $Z_m^{[\ell]}(t) > 0$ for all $\ell \in \mathbb{N}$, $m \in \mathbb{Z}$,
and $t > 0$. -/
theorem staircaseZ_pos {ℓ : ℕ} (m : ℤ) {t : ℝ} (ht : 0 < t) : 0 < staircaseZ ℓ m t := by
  rw [staircaseZ_def]
  let δ₀ : Fin ℓ → ℕ+ := fun _ ↦ 1
  have hterm :
      (∏ j : Fin ℓ, ((δ₀ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ₀ j : ℕ)) : ℕ) : ℝ) * t) = Real.exp (-t) := by
    simp [δ₀]
  have hle := (summable_staircaseZ_term ℓ m ht).le_tsum δ₀
    fun δ _ ↦ (staircaseZ_term_pos ℓ m t δ).le
  rw [hterm] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Large-$t$ limit $\lim_{t \to \infty} Z_m^{[\ell]}(t) e^t = 1$ for all $\ell \in \mathbb{N}$
and $m \in \mathbb{Z}$. -/
theorem tendsto_staircaseZ_mul_exp_atTop (ℓ : ℕ) (m : ℤ) :
    Tendsto (fun t : ℝ ↦ staircaseZ ℓ m t * Real.exp t) atTop (𝓝 1) := by
  classical
  let δ₀ : Fin ℓ → ℕ+ := fun _ ↦ 1
  let coeff : (Fin ℓ → ℕ+) → ℝ := fun δ ↦ ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)
  let prodVal : (Fin ℓ → ℕ+) → ℕ := fun δ ↦ ∏ j : Fin ℓ, (δ j : ℕ)
  have hprod_ge_two : ∀ δ : Fin ℓ → ℕ+, δ ≠ δ₀ → 2 ≤ prodVal δ := by
    intro δ hne
    have hex : ∃ j : Fin ℓ, 2 ≤ (δ j : ℕ) := by
      by_contra hall; push Not at hall
      refine hne (funext fun j ↦ PNat.coe_injective ?_)
      have h1 : 1 ≤ (δ j : ℕ) := (δ j).pos
      have h2 := hall j
      change (δ j : ℕ) = 1; omega
    obtain ⟨j₀, hj₀⟩ := hex
    have hsplit : prodVal δ = (δ j₀ : ℕ) * ∏ j ∈ Finset.univ.erase j₀, (δ j : ℕ) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (δ j : ℕ)) (Finset.mem_univ j₀)).symm
    have hpos : 1 ≤ ∏ j ∈ Finset.univ.erase j₀, (δ j : ℕ) :=
      Finset.prod_pos fun j _ ↦ (δ j).pos
    nlinarith
  have hbound : ∀ t : ℝ, 1 ≤ t → 0 ≤ staircaseZ ℓ m t * Real.exp t - 1 ∧
      staircaseZ ℓ m t * Real.exp t - 1 ≤ staircaseZ ℓ m 1 * Real.exp (2 - t) := by
    intro t ht1
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hsum_t : Summable (fun δ : Fin ℓ → ℕ+ ↦
        coeff δ * Real.exp (-((prodVal δ : ℕ) : ℝ) * t) * Real.exp t) :=
      (summable_staircaseZ_term ℓ m ht0).mul_right (Real.exp t)
    have hsum_1 : Summable (fun δ : Fin ℓ → ℕ+ ↦
        coeff δ * Real.exp (-((prodVal δ : ℕ) : ℝ) * 1) * Real.exp (2 - t)) :=
      (summable_staircaseZ_term ℓ m zero_lt_one).mul_right (Real.exp (2 - t))
    have hsum_i : Summable (fun δ : Fin ℓ → ℕ+ ↦ if δ = δ₀ then (1 : ℝ) else 0) :=
      (hasSum_ite_eq δ₀ (1 : ℝ)).summable
    have hdiff_eq : staircaseZ ℓ m t * Real.exp t - 1 = ∑' δ : Fin ℓ → ℕ+,
        (coeff δ * Real.exp (-((prodVal δ : ℕ) : ℝ) * t) * Real.exp t -
          if δ = δ₀ then (1 : ℝ) else 0) := by
      rw [staircaseZ_def, ← tsum_mul_right, hsum_t.tsum_sub hsum_i,
        (hasSum_ite_eq δ₀ (1 : ℝ)).tsum_eq]
    have hterm_nn : ∀ δ : Fin ℓ → ℕ+, 0 ≤
        coeff δ * Real.exp (-((prodVal δ : ℕ) : ℝ) * t) * Real.exp t -
          if δ = δ₀ then (1 : ℝ) else 0 := fun δ ↦ by
      by_cases hδ : δ = δ₀
      · subst hδ; simp [coeff, prodVal, δ₀, ← Real.exp_add]
      · simp only [hδ, ↓reduceIte, sub_zero]
        exact mul_nonneg (staircaseZ_term_pos ℓ m t δ).le (Real.exp_pos _).le
    have hterm_le : ∀ δ : Fin ℓ → ℕ+,
        coeff δ * Real.exp (-((prodVal δ : ℕ) : ℝ) * t) * Real.exp t -
          (if δ = δ₀ then (1 : ℝ) else 0) ≤
          coeff δ * Real.exp (-((prodVal δ : ℕ) : ℝ) * 1) * Real.exp (2 - t) := fun δ ↦ by
      by_cases hδ : δ = δ₀
      · subst hδ
        rw [show coeff δ₀ * Real.exp (-((prodVal δ₀ : ℕ) : ℝ) * t) * Real.exp t -
            (if δ₀ = δ₀ then (1 : ℝ) else 0) = 0 by simp [coeff, prodVal, δ₀, ← Real.exp_add]]
        exact mul_nonneg (staircaseZ_term_pos ℓ m 1 δ₀).le (Real.exp_pos _).le
      · simp only [hδ, ↓reduceIte, sub_zero]
        have h2 : (2 : ℝ) ≤ ((prodVal δ : ℕ) : ℝ) := by exact_mod_cast hprod_ge_two δ hδ
        have hcoeff_nn : 0 ≤ coeff δ :=
          Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hcoeff_nn
    rw [hdiff_eq]
    refine ⟨tsum_nonneg hterm_nn, ?_⟩
    rw [staircaseZ_def, ← tsum_mul_right]
    exact (hsum_t.sub hsum_i).tsum_le_tsum hterm_le hsum_1
  have hlim_hi : Tendsto (fun t : ℝ ↦ staircaseZ ℓ m 1 * Real.exp (2 - t)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ 2 - t) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨2 - b, fun t ht ↦ by linarith⟩
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h2).const_mul (staircaseZ ℓ m 1)
  have hzero : Tendsto (fun t : ℝ ↦ staircaseZ ℓ m t * Real.exp t - 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
      (eventually_ge_atTop 1 |>.mono fun t ht ↦ (hbound t ht).1)
      (eventually_ge_atTop 1 |>.mono fun t ht ↦ (hbound t ht).2)
  simpa using hzero.add (tendsto_const_nhds (x := (1 : ℝ)))

/-! ### Proposition 2.1: Exact coefficients and asymptotic expansion of $Z_m^{[\ell]}(t)$ -/

/-- Explicit real expansion coefficients $\mathscr{C}_{a,b}^{[\ell]}(m, m-1, \dots, m-\ell+1)$
for $Z_m^{[\ell]}(t)$ (`arXiv:2506.06894v1`, Proposition 2.1 with the missing prefactor
$(-1)^a / a!$ restored on the $\zeta'$ sum for $a \in \mathbb{N} \cap S_{\ell, m}, b = 0$). -/
noncomputable def staircaseZCoeff (ℓ : ℕ) (m a : ℤ) (b : ℕ) : ℝ :=
  if 0 ≤ a then
    if a ∈ staircasePoleSet ℓ m then
      if b = 0 then
        ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
          ((harmonic a.toNat : ℝ) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
              realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
              deriv realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ) *
                ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ (r : ℤ) ≠ a + m ∧ r ≠ j),
                  realZeta ((-(a + m) + (r : ℤ) + 1 : ℤ) : ℝ))
      else if b = 1 then
        ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
            realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
      else 0
    else
      if b = 0 then
        ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
          ∏ j : Fin ℓ, realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
      else 0
  else
    if a ∈ staircasePoleSet ℓ m then
      if b = 0 then
        ((-a - 1).toNat.factorial : ℝ) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
            realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
      else 0
    else 0

theorem staircaseZCoeff_def (ℓ : ℕ) (m a : ℤ) (b : ℕ) :
    staircaseZCoeff ℓ m a b =
      if 0 ≤ a then
        if a ∈ staircasePoleSet ℓ m then
          if b = 0 then
            ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
              ((harmonic a.toNat : ℝ) *
                (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                  realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)) +
                ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                  deriv realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ) *
                    ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ (r : ℤ) ≠ a + m ∧ r ≠ j),
                      realZeta ((-(a + m) + (r : ℤ) + 1 : ℤ) : ℝ))
          else if b = 1 then
            ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
          else 0
        else
          if b = 0 then
            ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
              ∏ j : Fin ℓ, realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
          else 0
      else
        if a ∈ staircasePoleSet ℓ m then
          if b = 0 then
            ((-a - 1).toNat.factorial : ℝ) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
          else 0
        else 0 := by rfl

theorem staircaseZCoeff_of_nonneg_not_mem {ℓ : ℕ} {m a : ℤ} (ha : 0 ≤ a)
    (hmem : a ∉ staircasePoleSet ℓ m) (b : ℕ) :
    staircaseZCoeff ℓ m a b =
      if b = 0 then
        ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
          ∏ j : Fin ℓ, realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
      else 0 := by
  rw [staircaseZCoeff_def]; split_ifs <;> rfl

theorem staircaseZCoeff_of_neg_mem {ℓ : ℕ} {m a : ℤ} (ha : a < 0)
    (hmem : a ∈ staircasePoleSet ℓ m) (b : ℕ) :
    staircaseZCoeff ℓ m a b =
      if b = 0 then
        ((-a - 1).toNat.factorial : ℝ) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
            realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
      else 0 := by
  rw [staircaseZCoeff_def]; split_ifs <;> first | rfl | omega

theorem staircaseZCoeff_of_nonneg_mem_zero {ℓ : ℕ} {m a : ℤ} (ha : 0 ≤ a)
    (hmem : a ∈ staircasePoleSet ℓ m) :
    staircaseZCoeff ℓ m a 0 =
      ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
        ((harmonic a.toNat : ℝ) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
            realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
            deriv realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ) *
              ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ (r : ℤ) ≠ a + m ∧ r ≠ j),
                realZeta ((-(a + m) + (r : ℤ) + 1 : ℤ) : ℝ)) := by
  rw [staircaseZCoeff_def]; simp [ha, hmem]

theorem staircaseZCoeff_of_nonneg_mem_one {ℓ : ℕ} {m a : ℤ} (ha : 0 ≤ a)
    (hmem : a ∈ staircasePoleSet ℓ m) :
    staircaseZCoeff ℓ m a 1 =
      ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
          realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ) := by
  rw [staircaseZCoeff_def]; simp [ha, hmem]

theorem staircaseZCoeff_of_two_le (ℓ : ℕ) (m a : ℤ) {b : ℕ} (hb : 2 ≤ b) :
    staircaseZCoeff ℓ m a b = 0 := by
  rw [staircaseZCoeff_def]
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  split_ifs <;> rfl

theorem staircaseZCoeff_of_neg_not_mem {ℓ : ℕ} {m a : ℤ} (ha : a < 0)
    (hmem : a ∉ staircasePoleSet ℓ m) (b : ℕ) :
    staircaseZCoeff ℓ m a b = 0 := by
  rw [staircaseZCoeff_def]; split_ifs <;> first | rfl | omega

/-- Integer exponent set $(\mathbb{N} \cup S_{\ell, m}) \cap (-\infty, N]$ for $Z_m^{[\ell]}(t)$.
-/
def staircaseExpSet (ℓ : ℕ) (m : ℤ) (N : ℕ) : Finset ℤ :=
  ((Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℤ))) ∪
    ((staircasePoleSet ℓ m).filter (fun a : ℤ ↦ a ≤ (N : ℤ)))

theorem staircaseExpSet_def (ℓ : ℕ) (m : ℤ) (N : ℕ) :
    staircaseExpSet ℓ m N =
      ((Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℤ))) ∪
        ((staircasePoleSet ℓ m).filter (fun a : ℤ ↦ a ≤ (N : ℤ))) := by rfl

@[simp]
theorem mem_staircaseExpSet {ℓ : ℕ} {m : ℤ} {N : ℕ} {a : ℤ} :
    a ∈ staircaseExpSet ℓ m N ↔ (0 ≤ a ∨ a ∈ staircasePoleSet ℓ m) ∧ a ≤ (N : ℤ) := by
  rw [staircaseExpSet_def, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨hmem, hle⟩)
    · rw [Finset.mem_range] at hn
      exact ⟨Or.inl (Int.natCast_nonneg n), by omega⟩
    · exact ⟨Or.inr hmem, hle⟩
  · rintro ⟨(ha | hmem), hle⟩
    · left
      refine ⟨a.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · exact Or.inr ⟨hmem, hle⟩

private lemma staircase_shift_eq (ℓ : ℕ) (m a : ℤ) (j : Fin ℓ) :
    -(a : ℂ) + 1 - staircaseAlpha ℓ m j = ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) := by
  rw [staircaseAlpha_apply]
  push_cast
  ring

private lemma staircase_arg_eq_one_iff {ℓ : ℕ} {m a : ℤ} {j : Fin ℓ} :
    (((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) = 1) ↔ (j : ℤ) = a + m := by
  constructor
  · intro h
    have hz : -(a + m) + (j : ℤ) + 1 = 1 := by exact_mod_cast h
    omega
  · intro hj
    have hz : -(a + m) + (j : ℤ) + 1 = 1 := by omega
    exact_mod_cast hz

private lemma exists_unique_fin_of_mem_staircasePoleSet {ℓ : ℕ} {m a : ℤ}
    (hmem : a ∈ staircasePoleSet ℓ m) :
    ∃ j₀ : Fin ℓ, (j₀ : ℤ) = a + m ∧ ∀ j : Fin ℓ, (j : ℤ) = a + m ↔ j = j₀ := by
  rw [mem_staircasePoleSet] at hmem
  refine ⟨⟨(a + m).toNat, by omega⟩, by simp; omega, fun j ↦ ?_⟩
  constructor
  · intro hj
    ext
    simp only
    omega
  · rintro rfl
    simp
    omega

private lemma shiftedMulGamma_neg_int_zero {a : ℤ} (ha : 0 ≤ a) :
    taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) 0 =
      (-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ) := by
  have ha' : (a : ℂ) = (a.toNat : ℂ) := by
    have : a = (a.toNat : ℤ) := by omega
    exact_mod_cast this
  rw [ha']
  exact taylorCoeffZero_shiftedMulGamma_neg_nat_zero a.toNat

private lemma shiftedMulGamma_neg_int_one {a : ℤ} (ha : 0 ≤ a) :
    taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) 1 =
      ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
        ((harmonic a.toNat : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
  have ha' : (a : ℂ) = (a.toNat : ℂ) := by
    have : a = (a.toNat : ℤ) := by omega
    exact_mod_cast this
  rw [ha']
  exact taylorCoeffZero_shiftedMulGamma_neg_nat_one a.toNat

private lemma shiftedMulGamma_pos_int_zero {a : ℤ} (ha : a < 0) :
    taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) 0 = 0 := by
  refine taylorCoeffZero_shiftedMulGamma_zero_of_ne_neg_nat fun n hn ↦ ?_
  have hz : -a = -(n : ℤ) := by exact_mod_cast hn
  omega

private lemma shiftedMulGamma_pos_int_one {a : ℤ} (ha : a < 0) :
    taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) 1 = ((-a - 1).toNat.factorial : ℂ) := by
  have hne : ∀ n : ℕ, -(a : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
    have hz : -a = -(n : ℤ) := by exact_mod_cast hn
    omega
  have ha' : -(a : ℂ) = ((-a - 1).toNat : ℂ) + 1 := by
    have hz : -a = ((-a - 1).toNat : ℤ) + 1 := by omega
    exact_mod_cast hz
  rw [taylorCoeffZero_shiftedMulGamma_one_of_ne_neg_nat hne, ha', Complex.Gamma_nat_eq_factorial]

private lemma piFinset_all_one_unique (ℓ : ℕ) {k : Fin ℓ → ℕ}
    (hk_ge : ∀ j : Fin ℓ, 1 ≤ k j) (hk_sum : ∑ j : Fin ℓ, k j = ℓ) : k = fun _ ↦ 1 := by
  ext j; by_contra hne
  have hgt : 1 < k j := lt_of_le_of_ne (hk_ge j) (Ne.symm hne)
  have hsplit : ∑ i : Fin ℓ, k i = k j + ∑ i ∈ Finset.univ.erase j, k i :=
    (Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)).symm
  have hrest : ℓ - 1 ≤ ∑ i ∈ Finset.univ.erase j, k i := by
    calc ℓ - 1 = ∑ _ ∈ Finset.univ.erase j, (1 : ℕ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      _ ≤ ∑ i ∈ Finset.univ.erase j, k i := Finset.sum_le_sum fun i _ ↦ hk_ge i
  omega

private lemma piFinset_pole_all_one_unique {ℓ : ℕ} (j₀ : Fin ℓ) {k : Fin ℓ → ℕ}
    (hk_zero : k j₀ = 0) (hk_ge : ∀ j : Fin ℓ, j ≠ j₀ → 1 ≤ k j)
    (hk_sum : ∑ j : Fin ℓ, k j = ℓ - 1) : k = fun j ↦ if j = j₀ then 0 else 1 := by
  ext j
  by_cases hj : j = j₀
  · subst hj; simpa using hk_zero
  · simp only [hj, ↓reduceIte]; by_contra hne
    have hgt : 1 < k j := lt_of_le_of_ne (hk_ge j hj) (Ne.symm hne)
    have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hsplit : ∑ i : Fin ℓ, k i = k j + ∑ i ∈ (Finset.univ.erase j₀).erase j, k i := by
      rw [← Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀), hk_zero, zero_add,
        ← Finset.add_sum_erase _ k hj_mem]
    have hcard : ((Finset.univ.erase j₀).erase j).card = ℓ - 2 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin]; omega
    have hrest : ℓ - 2 ≤ ∑ i ∈ (Finset.univ.erase j₀).erase j, k i := by
      calc ℓ - 2 = ∑ _ ∈ (Finset.univ.erase j₀).erase j, (1 : ℕ) := by simp [hcard]
        _ ≤ ∑ i ∈ (Finset.univ.erase j₀).erase j, k i := Finset.sum_le_sum fun i hi ↦
          hk_ge i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt; have h1 : ℓ = 1 := by have := j.isLt; omega
      subst h1; exact hj (Subsingleton.elim j j₀)
    omega

private lemma piFinset_pole_two_unique {ℓ : ℕ} (j₀ : Fin ℓ) {k : Fin ℓ → ℕ}
    (hk_zero : k j₀ = 0) (hk_ge : ∀ j : Fin ℓ, j ≠ j₀ → 1 ≤ k j)
    (hk_sum : ∑ j : Fin ℓ, k j = ℓ) :
    ∃! r : Fin ℓ, r ≠ j₀ ∧ k = fun j ↦ if j = j₀ then 0 else if j = r then 2 else 1 := by
  have hsplit : ∑ j : Fin ℓ, k j = ∑ j ∈ Finset.univ.erase j₀, k j := by
    rw [← Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀), hk_zero, zero_add]
  have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, (k j - 1) = 1 := by
    have h1 : ∑ j ∈ Finset.univ.erase j₀, k j = ∑ j ∈ Finset.univ.erase j₀, ((k j - 1) + 1) :=
      Finset.sum_congr rfl fun j hj ↦ (Nat.sub_add_cancel (hk_ge j (Finset.mem_erase.mp hj).1)).symm
    rw [h1, Finset.sum_add_distrib] at hsplit
    have hcard : (Finset.univ.erase j₀).card = ℓ - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hsplit; omega
  have hex : ∃ r ∈ Finset.univ.erase j₀, k r - 1 = 1 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ j ∈ Finset.univ.erase j₀, (k j - 1) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.single_le_sum (f := fun i ↦ k i - 1) (fun _ _ ↦ Nat.zero_le _) hj
      have := hnone j hj; omega
    omega
  obtain ⟨r, hr_mem, hr_eq⟩ := hex
  have hr_ne : r ≠ j₀ := (Finset.mem_erase.mp hr_mem).1
  have hother : ∀ j ∈ Finset.univ.erase j₀, j ≠ r → k j - 1 = 0 := fun j hj hjr ↦ by
    have hsplit2 := (Finset.add_sum_erase _ (fun i ↦ k i - 1) hr_mem).symm
    rw [hsum_erase, hr_eq] at hsplit2
    have := Finset.single_le_sum (f := fun i ↦ k i - 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hjr, hj⟩)
    omega
  refine ⟨r, ⟨hr_ne, funext fun j ↦ ?_⟩, fun r' ⟨hr'_ne, hr'_eq⟩ ↦ ?_⟩
  · by_cases hj0 : j = j₀
    · subst hj0; simpa using hk_zero
    · by_cases hjr : j = r
      · subst hjr; simp [hr_ne]; omega
      · simp only [hj0, ↓reduceIte, hjr]
        have := hother j (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) hjr
        have := hk_ge j hj0; omega
  · have hkr := congrFun hr'_eq r
    by_contra hrr'; split_ifs at hkr
    · exact hr_ne ‹_›
    · exact hrr' (‹r = r'›.symm)
    · omega

private lemma multiZCoeff_staircase_term_zero_of_ne {ℓ : ℕ} {m a : ℤ} {k : Fin ℓ → ℕ}
    {j : Fin ℓ} (hne : (j : ℤ) ≠ a + m) (hkj : k j = 0) :
    taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j)) (k j) = 0 := by
  rw [hkj, staircase_shift_eq]
  exact taylorCoeffZero_shiftedMulZeta_zero_of_ne_one fun h1 ↦
    hne (staircase_arg_eq_one_iff.mp h1)

private lemma multiZCoeff_staircase_term_ne_pole_one {ℓ : ℕ} {m a : ℤ} {j₀ j : Fin ℓ}
    (hj₀ : (j₀ : ℤ) = a + m) (hj : j ≠ j₀) :
    taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j)) 1 =
      riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) := by
  rw [staircase_shift_eq]
  exact taylorCoeffZero_shiftedMulZeta_one_of_ne_one fun h1 ↦
    hj (Fin.ext (by have := staircase_arg_eq_one_iff.mp h1; omega))

private lemma multiZCoeff_staircase_term_ne_pole_two {ℓ : ℕ} {m a : ℤ} {j₀ j : Fin ℓ}
    (hj₀ : (j₀ : ℤ) = a + m) (hj : j ≠ j₀) :
    taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j)) 2 =
      deriv riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) := by
  rw [staircase_shift_eq]
  exact taylorCoeffZero_shiftedMulZeta_two_of_ne_one fun h1 ↦
    hj (Fin.ext (by have := staircase_arg_eq_one_iff.mp h1; omega))

private lemma staircase_nonpole_summand_zero {ℓ : ℕ} {m a : ℤ}
    (hmem : a ∉ staircasePoleSet ℓ m) {b p : ℕ} (hbp : 1 ≤ b + p) (k : Fin ℓ → ℕ) :
    (if b + p + ∑ j : Fin ℓ, k j = ℓ then
      taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) p *
        ∏ j : Fin ℓ, taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j))
          (k j)
    else 0) = 0 := by
  split_ifs with hsum
  · by_cases hall : ∀ j : Fin ℓ, 1 ≤ k j
    · have hge : ℓ ≤ ∑ j : Fin ℓ, k j :=
        (by simp : (ℓ : ℕ) = ∑ _ : Fin ℓ, (1 : ℕ)).trans_le (Finset.sum_le_sum fun j _ ↦ hall j)
      omega
    · push Not at hall; obtain ⟨j, hj⟩ := hall
      have hjne : (j : ℤ) ≠ a + m := fun h ↦ hmem <| by
        rw [mem_staircasePoleSet]; have := j.isLt; omega
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (multiZCoeff_staircase_term_zero_of_ne hjne (by omega)), mul_zero]
  · rfl

private lemma staircase_pole_summand_zero {ℓ : ℕ} {m a : ℤ} {j₀ : Fin ℓ}
    (hj₀ : (j₀ : ℤ) = a + m) (b p : ℕ) (k : Fin ℓ → ℕ) (hbp : 2 ≤ b + p + k j₀) :
    (if b + p + ∑ j : Fin ℓ, k j = ℓ then
      taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) p *
        ∏ j : Fin ℓ, taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j))
          (k j)
    else 0) = 0 := by
  split_ifs with hsum
  · by_cases hall : ∀ j : Fin ℓ, j ≠ j₀ → 1 ≤ k j
    · have hcard : (Finset.univ.erase j₀).card = ℓ - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      have hge : ℓ - 1 ≤ ∑ j ∈ Finset.univ.erase j₀, k j := by
        calc ℓ - 1 = ∑ _ ∈ Finset.univ.erase j₀, (1 : ℕ) := by simp [hcard]
          _ ≤ ∑ j ∈ Finset.univ.erase j₀, k j :=
            Finset.sum_le_sum fun j hj ↦ hall j (Finset.mem_erase.mp hj).1
      have hsplit := (Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀)).symm
      have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
      omega
    · push Not at hall; obtain ⟨j, hjne, hj0⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (multiZCoeff_staircase_term_zero_of_ne (fun h ↦ hjne (Fin.ext (by omega))) (by omega)),
        mul_zero]
  · rfl

private lemma sum_ite_ne_one {ℓ : ℕ} (j₀ : Fin ℓ) :
    ∑ j : Fin ℓ, (if j = j₀ then (0 : ℕ) else 1) = ℓ - 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  simp only [↓reduceIte, zero_add]
  have hconst : ∑ j ∈ Finset.univ.erase j₀, (if j = j₀ then (0 : ℕ) else 1) =
      ∑ _ ∈ Finset.univ.erase j₀, (1 : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]

private lemma sum_ite_ne_two {ℓ : ℕ} {j₀ r : Fin ℓ} (hr : r ≠ j₀) :
    ∑ j : Fin ℓ, (if j = j₀ then (0 : ℕ) else if j = r then 2 else 1) = ℓ := by
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt; have h1 : ℓ = 1 := by have := r.isLt; omega
    subst h1; exact hr (Subsingleton.elim r j₀)
  have hmem : r ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  simp only [↓reduceIte, zero_add]
  rw [← Finset.add_sum_erase _ _ hmem]
  simp only [hr, ↓reduceIte]
  have hconst : ∑ j ∈ (Finset.univ.erase j₀).erase r,
      (if j = j₀ then (0 : ℕ) else if j = r then 2 else 1) =
      ∑ _ ∈ (Finset.univ.erase j₀).erase r, (1 : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have h1 := Finset.mem_erase.mp hj; have h2 := Finset.mem_erase.mp h1.2; simp [h1.1, h2.1]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
  omega

private lemma multiZCoeff_staircase_pole_single {ℓ : ℕ} {m a : ℤ} {j₀ : Fin ℓ}
    (hj₀_val : (j₀ : ℤ) = a + m) (b p : ℕ) (hbp : b + p = 1) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (ℓ + 1)),
      if b + p + ∑ j : Fin ℓ, k j = ℓ then
        taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) p *
          ∏ j : Fin ℓ, taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j))
            (k j)
      else 0) =
      taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) p *
        ∏ j ∈ Finset.univ.erase j₀, riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) := by
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
  rw [Finset.sum_eq_single (fun j : Fin ℓ ↦ if j = j₀ then 0 else 1)]
  · have hsum1 : b + p + ∑ j : Fin ℓ, (if j = j₀ then (0 : ℕ) else 1) = ℓ := by
      rw [hbp, sum_ite_ne_one]; omega
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum1 h,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀_fac : taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j₀))
        (if j₀ = j₀ then 0 else 1) = 1 := by
      simp only [↓reduceIte, staircase_shift_eq,
        show ((-(a + m) + (j₀ : ℤ) + 1 : ℤ) : ℂ) = 1 from staircase_arg_eq_one_iff.mpr hj₀_val,
        taylorCoeffZero_shiftedMulZeta_one_zero]
    rw [hj₀_fac, one_mul]; congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjne := (Finset.mem_erase.mp hj).1
    simpa [hjne] using multiZCoeff_staircase_term_ne_pole_one hj₀_val hjne
  · intro k _ hkne
    by_cases hk0 : k j₀ = 0
    · split_ifs with hsum
      · by_cases hall : ∀ j : Fin ℓ, j ≠ j₀ → 1 ≤ k j
        · exact absurd (piFinset_pole_all_one_unique j₀ hk0 hall (by omega)) hkne
        · push Not at hall; obtain ⟨j, hjne, hj0⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ j)
            (multiZCoeff_staircase_term_zero_of_ne (fun h ↦ hjne (Fin.ext (by omega))) (by omega)),
            mul_zero]
      · rfl
    · exact staircase_pole_summand_zero hj₀_val b p k (by omega)
  · intro hnot; exfalso
    exact hnot (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (by split_ifs <;> omega))

private lemma multiZCoeff_staircase_of_nonneg_not_mem {ℓ : ℕ} {m a : ℤ} (ha : 0 ≤ a)
    (hmem : a ∉ staircasePoleSet ℓ m) (b : ℕ) :
    multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b =
      if b = 0 then
        ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
          ∏ j : Fin ℓ, riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)
      else 0 := by
  rw [multiZCoeff_def]
  by_cases hb : b = 0
  · subst hb
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single (fun _ : Fin ℓ ↦ 1)]
      · rw [zero_add]; dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h, shiftedMulGamma_neg_int_zero ha]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [staircase_shift_eq]
        refine taylorCoeffZero_shiftedMulZeta_one_of_ne_one fun h1 ↦ hmem ?_
        have hj := staircase_arg_eq_one_iff.mp h1
        rw [mem_staircasePoleSet]; have := j.isLt; omega
      · intro k _ hkne
        split_ifs with hsum
        · by_cases hall : ∀ j : Fin ℓ, 1 ≤ k j
          · exact absurd (piFinset_all_one_unique ℓ hall (by omega)) hkne
          · push Not at hall; obtain ⟨j, hj⟩ := hall
            have hjne : (j : ℤ) ≠ a + m := fun h ↦ hmem <| by
              rw [mem_staircasePoleSet]; have := j.isLt; omega
            rw [Finset.prod_eq_zero (Finset.mem_univ j)
              (multiZCoeff_staircase_term_zero_of_ne hjne (by omega)), mul_zero]
        · rfl
      · intro hnot; exfalso
        exact hnot (Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_range.mpr (by have := j.isLt; omega))
    · intro p _ hp0
      exact Finset.sum_eq_zero fun k _ ↦ by
        simpa only [zero_add] using
          staircase_nonpole_summand_zero (b := 0) (p := p) hmem (by omega) k
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.succ_pos ℓ))
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦
      staircase_nonpole_summand_zero (b := b) (p := p) hmem (by omega) k, mul_zero]

private lemma multiZCoeff_staircase_of_neg_not_mem {ℓ : ℕ} {m a : ℤ} (ha : a < 0)
    (hmem : a ∉ staircasePoleSet ℓ m) (b : ℕ) :
    multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b = 0 := by
  rw [multiZCoeff_def, Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
  by_cases hp0 : p = 0
  · subst hp0; split_ifs <;> simp [shiftedMulGamma_pos_int_zero ha]
  · exact staircase_nonpole_summand_zero (b := b) (p := p) hmem (by omega) k

private lemma multiZCoeff_staircase_of_neg_mem {ℓ : ℕ} {m a : ℤ} (ha : a < 0)
    (hmem : a ∈ staircasePoleSet ℓ m) (b : ℕ) :
    multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b =
      if b = 0 then
        ((-a - 1).toNat.factorial : ℂ) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
            riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)
      else 0 := by
  obtain ⟨j₀, hj₀_val, hj₀_iff⟩ := exists_unique_fin_of_mem_staircasePoleSet hmem
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
  have hfilt : Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m) = Finset.univ.erase j₀ := by
    ext j; simp [hj₀_iff]
  rw [multiZCoeff_def, hfilt]
  by_cases hb : b = 0
  · subst hb
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add, ↓reduceIte]
    rw [Finset.sum_eq_single 1]
    · have h1 := multiZCoeff_staircase_pole_single hj₀_val 0 1 rfl
      simp only [zero_add] at h1
      exact h1.trans (by rw [shiftedMulGamma_pos_int_one ha])
    · intro p _ hp1
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hp0 : p = 0
      · subst hp0; split_ifs <;> simp [shiftedMulGamma_pos_int_zero ha]
      · simpa only [zero_add] using staircase_pole_summand_zero hj₀_val 0 p k (by omega)
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
    by_cases hp0 : p = 0
    · subst hp0; split_ifs <;> simp [shiftedMulGamma_pos_int_zero ha]
    · exact staircase_pole_summand_zero hj₀_val b p k (by omega)

private lemma multiZCoeff_staircase_of_nonneg_mem {ℓ : ℕ} {m a : ℤ} (ha : 0 ≤ a)
    (hmem : a ∈ staircasePoleSet ℓ m) (b : ℕ) :
    multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b =
      if b = 0 then
        ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
          ((harmonic a.toNat : ℂ) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
              riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
              deriv riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) *
                ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ (r : ℤ) ≠ a + m ∧ r ≠ j),
                  riemannZeta ((-(a + m) + (r : ℤ) + 1 : ℤ) : ℂ))
      else if b = 1 then
        ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
            riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)
      else 0 := by
  obtain ⟨j₀, hj₀_val, hj₀_iff⟩ := exists_unique_fin_of_mem_staircasePoleSet hmem
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
  have hfilt : Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m) = Finset.univ.erase j₀ := by
    ext j; simp [hj₀_iff]
  have hzeta_one : ∀ q : ℕ, taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j₀))
      q = taylorCoeffZero (shiftedMulZeta 1) q := fun q ↦ by
    rw [staircase_shift_eq,
      show ((-(a + m) + (j₀ : ℤ) + 1 : ℤ) : ℂ) = 1 from staircase_arg_eq_one_iff.mpr hj₀_val]
  rw [multiZCoeff_def, hfilt]
  rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2
  · have hb_eq : b = 0 := by omega
    subst hb_eq
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add, ↓reduceIte]
    let Kpi := Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (ℓ + 1))
    let termK : ℕ → (Fin ℓ → ℕ) → ℂ := fun p k ↦
      if p + ∑ j : Fin ℓ, k j = ℓ then
        taylorCoeffZero (shiftedMulGamma (-(a : ℂ))) p *
          ∏ j : Fin ℓ, taylorCoeffZero (shiftedMulZeta (-(a : ℂ) + 1 - staircaseAlpha ℓ m j))
            (k j)
      else 0
    have hsplit_p : (∑ p ∈ Finset.range (ℓ + 1), ∑ k ∈ Kpi, termK p k) =
        (∑ k ∈ Kpi, termK 0 k) + (∑ k ∈ Kpi, termK 1 k) := by
      rw [← Finset.add_sum_erase (Finset.range (ℓ + 1)) (fun p ↦ ∑ k ∈ Kpi, termK p k)
          (Finset.mem_range.mpr (Nat.succ_pos ℓ)),
        ← Finset.add_sum_erase ((Finset.range (ℓ + 1)).erase 0) (fun p ↦ ∑ k ∈ Kpi, termK p k)
          (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega : 1 < ℓ + 1)⟩),
        Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun k _ ↦ ?_, add_zero]
      have hp' := (Finset.mem_erase.mp hp).1
      have hp'' := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simpa only [zero_add] using staircase_pole_summand_zero hj₀_val 0 p k (by omega)
    have hterm1 : (∑ k ∈ Kpi, termK 1 k) =
        ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
          ((harmonic a.toNat : ℂ) - (Real.eulerMascheroniConstant : ℂ)) *
          ∏ j ∈ Finset.univ.erase j₀, riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) := by
      have h1 := multiZCoeff_staircase_pole_single hj₀_val 0 1 rfl
      simp only [zero_add] at h1
      exact h1.trans (by rw [shiftedMulGamma_neg_int_one ha])
    have hsplit_k0 : (∑ k ∈ Kpi, termK 0 k) =
        (∑ k ∈ Kpi.filter (fun k ↦ k j₀ = 1), termK 0 k) +
          (∑ k ∈ Kpi.filter (fun k ↦ k j₀ = 0), termK 0 k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Kpi (fun k ↦ k j₀ = 1)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Kpi.filter (fun k ↦ k j₀ ≠ 1))
        (fun k ↦ k j₀ = 0)]
      have hfilt0 : (Kpi.filter (fun k ↦ k j₀ ≠ 1)).filter (fun k ↦ k j₀ = 0) =
          Kpi.filter (fun k ↦ k j₀ = 0) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hk, _⟩, hk0⟩ ↦ ⟨hk, hk0⟩, fun ⟨hk, hk0⟩ ↦ ⟨⟨hk, by omega⟩, hk0⟩⟩
      have hzero_ge2 : ∑ k ∈ (Kpi.filter (fun k ↦ k j₀ ≠ 1)).filter (fun k ↦ k j₀ ≠ 0),
          termK 0 k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hk1 := Finset.mem_filter.mp hk; have hk2 := Finset.mem_filter.mp hk1.1
        exact staircase_pole_summand_zero hj₀_val 0 0 k (by omega)
      rw [hfilt0, hzero_ge2, add_zero]
    have hsum_k1 : ∑ k ∈ Kpi.filter (fun k ↦ k j₀ = 1), termK 0 k =
        ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) * (Real.eulerMascheroniConstant : ℂ) *
          ∏ j ∈ Finset.univ.erase j₀, riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) := by
      rw [Finset.sum_eq_single (fun _ : Fin ℓ ↦ 1)]
      · dsimp only [termK]
        rw [zero_add, ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h,
          shiftedMulGamma_neg_int_zero ha,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hzeta_one,
          taylorCoeffZero_shiftedMulZeta_one_one, ← mul_assoc]
        congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
        exact multiZCoeff_staircase_term_ne_pole_one hj₀_val (Finset.mem_erase.mp hj).1
      · intro k hk hkne
        have hk1 := (Finset.mem_filter.mp hk).2
        dsimp only [termK]; split_ifs with hsum
        · by_cases hall : ∀ j : Fin ℓ, j ≠ j₀ → 1 ≤ k j
          · have hall' : ∀ j : Fin ℓ, 1 ≤ k j := fun j ↦
              if hj : j = j₀ then by rw [hj, hk1] else hall j hj
            exact absurd (piFinset_all_one_unique ℓ hall' (by omega)) hkne
          · push Not at hall; obtain ⟨j, hjne, hj0⟩ := hall
            rw [Finset.prod_eq_zero (Finset.mem_univ j)
              (multiZCoeff_staircase_term_zero_of_ne (fun h ↦ hjne (Fin.ext (by omega)))
                (by omega)), mul_zero]
        · rfl
      · intro hnot; exfalso
        exact hnot (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by omega), rfl⟩)
    let Sgood := (Kpi.filter (fun k ↦ k j₀ = 0)).filter
      (fun k ↦ (∀ j : Fin ℓ, j ≠ j₀ → 1 ≤ k j) ∧ ∑ j : Fin ℓ, k j = ℓ)
    have hsum_k0_sub : ∑ k ∈ Kpi.filter (fun k ↦ k j₀ = 0), termK 0 k = ∑ k ∈ Sgood, termK 0 k :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hknot ↦ by
        dsimp only [termK]; split_ifs with hsum
        · have hk0 := (Finset.mem_filter.mp hk).2
          by_cases hall : ∀ j : Fin ℓ, j ≠ j₀ → 1 ≤ k j
          · exact absurd (Finset.mem_filter.mpr ⟨hk, hall, by omega⟩) hknot
          · push Not at hall; obtain ⟨j, hjne, hj0⟩ := hall
            rw [Finset.prod_eq_zero (Finset.mem_univ j)
              (multiZCoeff_staircase_term_zero_of_ne (fun h ↦ hjne (Fin.ext (by omega)))
                (by omega)), mul_zero]
        · rfl).symm
    have hsum_k0 : ∑ k ∈ Kpi.filter (fun k ↦ k j₀ = 0), termK 0 k =
        ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
          ∑ j ∈ Finset.univ.erase j₀,
            deriv riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) *
              ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ (r : ℤ) ≠ a + m ∧ r ≠ j),
                riemannZeta ((-(a + m) + (r : ℤ) + 1 : ℤ) : ℂ) := by
      rw [hsum_k0_sub, Finset.mul_sum]
      refine (Finset.sum_bij (fun r _ j ↦ if j = j₀ then 0 else if j = r then 2 else 1)
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun r hr ↦ ?_)).symm
      · have hrne := (Finset.mem_erase.mp hr).1
        have hℓ2 : 2 ≤ ℓ := by
          by_contra hlt; have h1 : ℓ = 1 := by omega
          subst h1; exact hrne (Subsingleton.elim r j₀)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (by split_ifs <;> omega),
            by simp⟩, ⟨fun j hj ↦ by dsimp only; split_ifs <;> omega, sum_ite_ne_two hrne⟩⟩
      · have hval := congrFun heq r₁; have hr1 := (Finset.mem_erase.mp hr₁).1
        by_contra hne; split_ifs at hval <;> contradiction
      · have hk1 := Finset.mem_filter.mp hk; have hk2 := Finset.mem_filter.mp hk1.1
        obtain ⟨r, ⟨hrne, hreq⟩, _⟩ := piFinset_pole_two_unique j₀ hk2.2 hk1.2.1 hk1.2.2
        exact ⟨r, Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ r⟩, hreq.symm⟩
      · have hrne := (Finset.mem_erase.mp hr).1; dsimp only [termK]
        have hsum_kr : 0 + ∑ j : Fin ℓ, (if j = j₀ then 0 else if j = r then 2 else 1) = ℓ := by
          rw [zero_add, sum_ite_ne_two hrne]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum_kr h, shiftedMulGamma_neg_int_zero ha,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hzeta_one]
        simp only [↓reduceIte, taylorCoeffZero_shiftedMulZeta_one_zero, one_mul]
        rw [← Finset.mul_prod_erase (Finset.univ.erase j₀) _ hr]
        simp only [hrne, ↓reduceIte, multiZCoeff_staircase_term_ne_pole_two hj₀_val hrne]
        congr 2
        rw [show Finset.univ.filter (fun s : Fin ℓ ↦ (s : ℤ) ≠ a + m ∧ s ≠ r) =
            (Finset.univ.erase j₀).erase r by ext s; simp [hj₀_iff, and_comm]]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have h1 := Finset.mem_erase.mp hs; have h2 := Finset.mem_erase.mp h1.2
        simpa [h2.1, h1.1] using (multiZCoeff_staircase_term_ne_pole_one hj₀_val h2.1).symm
    rw [hsplit_p, hsplit_k0, hterm1, hsum_k1, hsum_k0]; ring
  · subst hb1
    simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul, one_ne_zero, ↓reduceIte]
    rw [Finset.sum_eq_single 0
      (fun p _ hp0 ↦ Finset.sum_eq_zero fun k _ ↦
        staircase_pole_summand_zero hj₀_val 1 p k (by omega))
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos ℓ)) hnot)]
    exact (multiZCoeff_staircase_pole_single hj₀_val 1 0 rfl).trans
      (by rw [shiftedMulGamma_neg_int_zero ha])
  · have hb0 : b ≠ 0 := by omega
    have hb1 : b ≠ 1 := by omega
    simp only [hb0, hb1, ↓reduceIte]
    rw [Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦
      staircase_pole_summand_zero hj₀_val b p k (by omega), mul_zero]

/-- Cast identity identifying `staircaseZCoeff ℓ m a b` with the complex residue-expansion
coefficient `multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b` (Proposition 2.1). -/
theorem ofReal_staircaseZCoeff (ℓ : ℕ) (m a : ℤ) (b : ℕ) :
    (staircaseZCoeff ℓ m a b : ℂ) = multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b := by
  by_cases ha : 0 ≤ a <;> by_cases hmem : a ∈ staircasePoleSet ℓ m
  · rw [multiZCoeff_staircase_of_nonneg_mem ha hmem]
    rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2
    · have hb_eq : b = 0 := by omega
      subst hb_eq; rw [staircaseZCoeff_of_nonneg_mem_zero ha hmem]
      simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_add,
        Complex.ofReal_ratCast, Complex.ofReal_prod, Complex.ofReal_sum]
      congr 2
      · congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
          simpa using ofReal_realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hx : (((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)) ≠ 1 := fun h1 ↦ by
          have hz : -(a + m) + (j : ℤ) + 1 = 1 := by exact_mod_cast h1
          have := (Finset.mem_filter.mp hj).2; omega
        congr 1
        · simpa using ofReal_deriv_realZeta hx
        · exact Finset.prod_congr rfl fun r _ ↦ by
            simpa using ofReal_realZeta ((-(a + m) + (r : ℤ) + 1 : ℤ) : ℝ)
    · subst hb1; rw [staircaseZCoeff_of_nonneg_mem_one ha hmem]
      simp only [one_ne_zero, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast,
        Complex.ofReal_prod]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
        simpa using ofReal_realZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℝ)
    · have hb0 : b ≠ 0 := by omega
      have hb1 : b ≠ 1 := by omega
      rw [staircaseZCoeff_of_two_le ℓ m a hb2]; simp [hb0, hb1]
  · rw [staircaseZCoeff_of_nonneg_not_mem ha hmem, multiZCoeff_staircase_of_nonneg_not_mem ha hmem]
    split_ifs <;> simp [ofReal_realZeta]
  · have ha_lt : a < 0 := lt_of_not_ge ha
    rw [staircaseZCoeff_of_neg_mem ha_lt hmem, multiZCoeff_staircase_of_neg_mem ha_lt hmem]
    split_ifs <;> simp [ofReal_realZeta]
  · have ha_lt : a < 0 := lt_of_not_ge ha
    rw [staircaseZCoeff_of_neg_not_mem ha_lt hmem,
      multiZCoeff_staircase_of_neg_not_mem ha_lt hmem]; simp

/-- Complex-valued Proposition 2.1 explicit evaluation of
$\mathscr{C}_{a,b}^{[\ell]}(m, m-1, \dots, m-\ell+1)$ for all $\ell \in \mathbb{N}$,
$m, a \in \mathbb{Z}$, and $b \in \mathbb{N}$ (restoring $(-1)^a / a!$ on the $\zeta'$ sum
for $a \in \mathbb{N} \cap S_{\ell, m}, b = 0$). -/
theorem multiZCoeff_staircaseAlpha_eq (ℓ : ℕ) (m a : ℤ) (b : ℕ) :
    multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b =
      if 0 ≤ a then
        if a ∈ staircasePoleSet ℓ m then
          if b = 0 then
            ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
              ((harmonic a.toNat : ℂ) *
                (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                  riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)) +
                ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                  deriv riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ) *
                    ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ (r : ℤ) ≠ a + m ∧ r ≠ j),
                      riemannZeta ((-(a + m) + (r : ℤ) + 1 : ℤ) : ℂ))
          else if b = 1 then
            ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)
          else 0
        else
          if b = 0 then
            ((-1 : ℂ) ^ a.toNat / (a.toNat.factorial : ℂ)) *
              ∏ j : Fin ℓ, riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)
          else 0
      else
        if a ∈ staircasePoleSet ℓ m then
          if b = 0 then
            ((-a - 1).toNat.factorial : ℂ) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + m),
                riemannZeta ((-(a + m) + (j : ℤ) + 1 : ℤ) : ℂ)
          else 0
        else 0 := by
  by_cases ha : 0 ≤ a <;> by_cases hmem : a ∈ staircasePoleSet ℓ m
  · simp [ha, hmem, multiZCoeff_staircase_of_nonneg_mem ha hmem]
  · simp [ha, hmem, multiZCoeff_staircase_of_nonneg_not_mem ha hmem]
  · have ha_lt : a < 0 := lt_of_not_ge ha
    simp [ha, hmem, multiZCoeff_staircase_of_neg_mem ha_lt hmem]
  · have ha_lt : a < 0 := lt_of_not_ge ha
    simp [ha, hmem, multiZCoeff_staircase_of_neg_not_mem ha_lt hmem]

private lemma multiZExpSet_staircaseAlpha_eq (ℓ : ℕ) (m : ℤ) (N : ℕ) :
    multiZExpSet ℓ (staircaseAlpha ℓ m) N =
      (staircaseExpSet ℓ m N).image (fun a : ℤ ↦ (a : ℂ)) := by
  ext x
  rw [mem_multiZExpSet, Finset.mem_image]
  constructor
  · rintro ⟨(⟨n, rfl⟩ | ⟨j, rfl⟩), hre⟩
    · refine ⟨(n : ℤ), mem_staircaseExpSet.mpr ⟨Or.inl (Int.natCast_nonneg n), ?_⟩, rfl⟩
      have hn : (n : ℝ) ≤ (N : ℝ) := by simpa using hre
      exact_mod_cast (Nat.cast_le.mp hn : n ≤ N)
    · refine ⟨-m + (j : ℤ), mem_staircaseExpSet.mpr ⟨Or.inr ?_, ?_⟩, ?_⟩
      · rw [mem_staircasePoleSet]
        have hlt : (j : ℤ) < (ℓ : ℤ) := by exact_mod_cast j.isLt
        have hge : 0 ≤ (j : ℤ) := Int.natCast_nonneg j.1
        omega
      · rw [staircaseAlpha_apply] at hre
        have hle : ((-m + (j : ℤ) : ℤ) : ℝ) ≤ (N : ℝ) := by
          simp only [Complex.neg_re, Complex.intCast_re] at hre
          push_cast at hre ⊢; linarith
        exact Int.cast_le.mp hle
      · rw [staircaseAlpha_apply]; push_cast; ring
  · rintro ⟨a, ha, rfl⟩
    rw [mem_staircaseExpSet] at ha
    refine ⟨?_, ?_⟩
    · rcases ha.1 with ha0 | hmem
      · left; refine ⟨a.toNat, ?_⟩
        have : a = (a.toNat : ℤ) := by omega
        exact_mod_cast this
      · right
        obtain ⟨j₀, hj₀, _⟩ := exists_unique_fin_of_mem_staircasePoleSet hmem
        refine ⟨j₀, ?_⟩
        rw [staircaseAlpha_apply]
        have : a = -(m - (j₀ : ℤ)) := by omega
        exact_mod_cast this
    · simpa using (Int.cast_le (R := ℝ)).mpr ha.2

private lemma staircaseZCoeff_eq_zero_of_succ_le {ℓ : ℕ} {m a : ℤ} {b : ℕ} (hb : ℓ + 1 ≤ b) :
    staircaseZCoeff ℓ m a b = 0 := by
  by_cases hb2 : 2 ≤ b
  · exact staircaseZCoeff_of_two_le ℓ m a hb2
  · have hℓ0 : ℓ = 0 := by omega
    have hb1 : b = 1 := by omega
    subst hℓ0 hb1
    have hnot : a ∉ staircasePoleSet 0 m := by rw [mem_staircasePoleSet]; omega
    rcases le_or_gt 0 a with ha | ha
    · simp [staircaseZCoeff_of_nonneg_not_mem ha hnot 1]
    · exact staircaseZCoeff_of_neg_not_mem ha hnot 1

/-- Strong $O(t^{N + 1 - \varepsilon})$ remainder bound for the real descending-staircase series
$Z_m^{[\ell]}(t)$ as $t \to 0^+$ (Proposition 2.1). -/
theorem staircaseZ_asymptotic_expansion_isBigO (ℓ : ℕ) (m : ℤ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      staircaseZ ℓ m t -
        ∑ a ∈ staircaseExpSet ℓ m N,
          ∑ b ∈ Finset.range 2,
            staircaseZCoeff ℓ m a b * t ^ a * (-Real.log t) ^ b)
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  have hint : ∀ j : Fin ℓ, ∃ k : ℤ, (staircaseAlpha ℓ m j).re = (k : ℝ) := fun j ↦
    ⟨m - (j : ℤ), by simp [staircaseAlpha_apply]⟩
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    (multiZ_asymptotic_expansion_of_int_re ℓ (staircaseAlpha ℓ m) hint N hε)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with t hbd (ht : 0 < t)
  have heq_sum :
      ∑ a ∈ multiZExpSet ℓ (staircaseAlpha ℓ m) N,
        ∑ b ∈ Finset.range (ℓ + 1),
          multiZCoeff ℓ (staircaseAlpha ℓ m) a b * ((t : ℂ) ^ a) * ((Real.log (1 / t) : ℂ) ^ b) =
      ((∑ a ∈ staircaseExpSet ℓ m N,
        ∑ b ∈ Finset.range 2,
          staircaseZCoeff ℓ m a b * t ^ a * (-Real.log t) ^ b : ℝ) : ℂ) := by
    rw [multiZExpSet_staircaseAlpha_eq,
      Finset.sum_image (fun x _ y _ hxy ↦ Int.cast_injective hxy), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hlog : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    have hpow : (t : ℂ) ^ (a : ℂ) = ((t ^ a : ℝ) : ℂ) := by
      rw [Complex.cpow_intCast, Complex.ofReal_zpow]
    have hsub1 :
        ∑ b ∈ Finset.range (ℓ + 1),
          multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b * ((t : ℂ) ^ (a : ℂ)) *
            ((Real.log (1 / t) : ℂ) ^ b) =
        ∑ b ∈ Finset.range (max (ℓ + 1) 2),
          multiZCoeff ℓ (staircaseAlpha ℓ m) (a : ℂ) b * ((t : ℂ) ^ (a : ℂ)) *
            ((Real.log (1 / t) : ℂ) ^ b) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun b _ hbnot ↦ ?_
      have hb_ge : ℓ + 1 ≤ b := by simp only [Finset.mem_range] at hbnot; omega
      rw [← ofReal_staircaseZCoeff, staircaseZCoeff_eq_zero_of_succ_le hb_ge]; simp
    have hsub2 :
        ∑ b ∈ Finset.range 2, staircaseZCoeff ℓ m a b * t ^ a * (-Real.log t) ^ b =
        ∑ b ∈ Finset.range (max (ℓ + 1) 2),
          staircaseZCoeff ℓ m a b * t ^ a * (-Real.log t) ^ b := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun b _ hbnot ↦ ?_
      have hb_ge2 : 2 ≤ b := by simp only [Finset.mem_range] at hbnot; omega
      rw [staircaseZCoeff_of_two_le ℓ m a hb_ge2]; simp
    rw [hsub1, hsub2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← ofReal_staircaseZCoeff, hlog, hpow]; push_cast; ring
  rw [staircaseAlpha_def] at hbd
  rw [← ofReal_staircaseZ ℓ m ht] at hbd
  rw [← staircaseAlpha_def, heq_sum, ← Complex.ofReal_sub, Complex.norm_real] at hbd
  exact hbd

/-- Complete small-$t$ asymptotic expansion of $Z_m^{[\ell]}(t)$ as $t \to 0^+$ (Proposition 2.1).
-/
theorem staircaseZ_asymptotic_expansion (ℓ : ℕ) (m : ℤ) (N : ℕ) :
    (fun t : ℝ ↦
      staircaseZ ℓ m t -
        ∑ a ∈ staircaseExpSet ℓ m N,
          ∑ b ∈ Finset.range 2,
            staircaseZCoeff ℓ m a b * t ^ a * (-Real.log t) ^ b)
      =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (N : ℝ)) := by
  have hbig := staircaseZ_asymptotic_expansion_isBigO ℓ m N (ε := 1 / 2) (by norm_num)
  have hgf : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ (N : ℝ) = 0 → t ^ ((N : ℝ) + 1 - 1 / 2) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
    exact absurd h0 (Real.rpow_pos_of_pos ht (N : ℝ)).ne'
  refine hbig.trans_isLittleO ((isLittleO_iff_tendsto' hgf).mpr ?_)
  have htend0 : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
  refine htend0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [show (N : ℝ) + 1 - 1 / 2 = (N : ℝ) + (1 / 2 : ℝ) by ring, Real.rpow_add ht,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht (N : ℝ)).ne']

/-- Exact value $\mathscr{C}_{1,0}^{[2]}(0, -1) = \frac{1}{2} + \frac{1}{2}\ln(2\pi)$ at
$(\ell, m, a, b) = (2, 0, 1, 0)$, where $1 \in \mathbb{N} \cap S_{2, 0}$. -/
theorem staircaseZCoeff_two_zero_one_zero_eq :
    staircaseZCoeff 2 0 1 0 = 1 / 2 + Real.log (2 * Real.pi) / 2 := by
  have ha : (0 : ℤ) ≤ 1 := by decide
  have hmem : (1 : ℤ) ∈ staircasePoleSet 2 0 := by rw [mem_staircasePoleSet]; decide
  rw [staircaseZCoeff_of_nonneg_mem_zero ha hmem]
  have hfilt1 : Finset.univ.filter (fun j : Fin 2 ↦ (j : ℤ) ≠ 1 + 0) = {0} := by decide
  have hfilt2 : Finset.univ.filter (fun r : Fin 2 ↦ (r : ℤ) ≠ 1 + 0 ∧ r ≠ (0 : Fin 2)) = ∅ := by
    decide
  rw [hfilt1, Finset.prod_singleton, Finset.sum_singleton, hfilt2, Finset.prod_empty, mul_one]
  norm_num [harmonic_succ, harmonic_zero, realZeta_zero, deriv_realZeta_zero]
  ring

/-- Counterexample showing that omitting $(-1)^a / a!$ in front of the $\zeta'$ sum on line 578
of `arXiv:2506.06894v1` (Proposition 2.1) yields a strictly different value at $(\ell, m, a, b) =
(2, 0, 1, 0)$. -/
theorem staircaseZCoeff_two_zero_one_zero_ne_printed :
    staircaseZCoeff 2 0 1 0 ≠
      ((-1 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ)) * (harmonic 1 : ℝ) * realZeta 0 +
        deriv realZeta 0 := by
  rw [staircaseZCoeff_two_zero_one_zero_eq, realZeta_zero, deriv_realZeta_zero]
  have h2pi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hlog : 0 < Real.log (2 * Real.pi) := Real.log_pos h2pi
  norm_num [harmonic_succ, harmonic_zero]
  linarith

end Papers.arxiv_2506_06894
