module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.Generator
public import PaperLib.Probability.Copula.Archimedean.GumbelBarnett

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Divergence Copula Density, Mixed Partial Derivatives, and Zero-Curve Singularity

This module formalizes the mixed second partial derivative (copula density) of the bivariate
power-divergence copula $C_\lambda$ on its interior active domain, documents and proves the
Erratum 1 counterexample to the printed $\lambda = -1$ density formula at $(u_1, u_2) = (1/2, 1/2)$,
and proves non-differentiability along the zero curve when $\lambda > 0$.

## Main declarations

* `Papers.arxiv_2510_06177.pdCopulaDensity`,
  `Papers.arxiv_2510_06177.pdCopulaDensityPaper`,
  `Papers.arxiv_2510_06177.pdCopulaDensity_eq_neg_div`,
  `Papers.arxiv_2510_06177.pdCopulaDensity_nonneg`:
  repaired and paper-printed copula density formulas and nonnegativity of `pdCopulaDensity`.
* `Papers.arxiv_2510_06177.hasDerivAt_pdPseudoInv_of_lt`,
  `Papers.arxiv_2510_06177.hasDerivAt_pdCopula_cdf_right`,
  `Papers.arxiv_2510_06177.hasDerivAt_deriv_pdCopula_cdf`,
  `Papers.arxiv_2510_06177.deriv_deriv_pdCopula_cdf`:
  inverse-function derivative and first and mixed second partial derivatives of
  `(pdCopula lam).cdf` on the interior active domain.
* `Papers.arxiv_2510_06177.erratum_pdCopulaDensity_neg_one`:
  counterexample showing that the printed $\lambda = -1$ formula `pdCopulaDensityPaper` disagrees
  with $\partial^2 C_{-1} / (\partial u_1 \partial u_2)$ at $(1/2, 1/2)$.
* `Papers.arxiv_2510_06177.not_differentiableAt_pdCopula_cdf_on_zeroCurve`:
  non-existence of $\partial_2 C_\lambda(u_1, u_2)$ at interior zero-curve points for
  $\lambda > 0$.

## Source correspondence

* Section 3.4 (`\label{sec:pd_copula_density}`, Equation (12) `\eqref{eqn:PD_copula_dens}`) in
  `PearseBondell_ArchCopula_Arxiv.tex`: `pdCopulaDensity`,
  `pdCopulaDensityPaper`, `pdCopulaDensity_nonneg`, `deriv_deriv_pdCopula_cdf`,
  `erratum_pdCopulaDensity_neg_one`, `not_differentiableAt_pdCopula_cdf_on_zeroCurve`.

## Formalization notes

* **Erratum 1** (Section 3.4, Equation (12) `\eqref{eqn:PD_copula_dens}`): In the printed
  $\lambda = -1$ branch of the copula density, the denominator factor
  $(1 - C_{-1}(u_1, u_2)^{-1})^3$ is missing its cube exponent and is printed as
  $C_{-1}(u_1, u_2)^2 (1 - C_{-1}(u_1, u_2)^{-1})$. Formalized in `pdCopulaDensityPaper`, refuted
  at $(u_1, u_2) = (1/2, 1/2)$ in `erratum_pdCopulaDensity_neg_one`, and repaired in
  `pdCopulaDensity`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Interior Helpers and Inverse-Derivative Calculus -/

private theorem coe_add_lt_coe {a b c : ℝ} :
    (a : EReal) + (b : EReal) < (c : EReal) ↔ a + b < c := by
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]

/-- Strict monotonicity of `pdGenDeriv lam` on `(0, ∞)` for every $\lambda \in \mathbb{R}$. -/
theorem strictMonoOn_pdGenDeriv_Ioi (lam : ℝ) :
    StrictMonoOn (pdGenDeriv lam) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_pdGenDeriv lam hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_pdGenDeriv lam hx]
  exact pdGenSecondDeriv_pos lam hx

/-- Strict positivity of `pdGen lam x` on the open unit interval `(0, 1)`. -/
theorem pdGen_pos_of_mem_Ioo {lam x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < pdGen lam x :=
  pdGen_pos_of_ne_one lam hx.1 hx.2.ne

/-- Membership of `pdPseudoInv lam t` in `(0, 1)` when $0 < t < \phi_\lambda(0)$. -/
theorem pdPseudoInv_mem_Ioo {lam t : ℝ} (ht : 0 < t) (hlt : (t : EReal) < pdGenZero lam) :
    pdPseudoInv lam t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem := pdPseudoInv_mem_Ioc ht.le hlt
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  have hval := congrArg (pdGen lam) heq
  rw [pdGen_pdPseudoInv ht.le hlt, pdGen_one] at hval
  linarith

/-- Evaluation of `(pdCopula lam).cdf u₁ u₂` via `pdPseudoInv` on `(0, 1)^2`. -/
theorem pdCopula_cdf_eq_pdPseudoInv {lam u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    (pdCopula lam).cdf u₁ u₂ = pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂) := by
  rw [Copula.cdf_of_mem_Icc _ ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu₂.1.le, hu₂.2.le⟩]
  exact pdCopula_apply_of_pos lam hu₁.1 hu₂.1

/-- Symmetry of `(pdCopula lam).cdf` in its two arguments. -/
theorem pdCopula_cdf_symm (lam u₁ u₂ : ℝ) :
    (pdCopula lam).cdf u₁ u₂ = (pdCopula lam).cdf u₂ u₁ := by
  simp only [Copula.cdf_def, pdCopula_apply, or_comm, add_comm]

/-- Open-neighborhood persistence of $v \in (0, 1)$ and $\phi_\lambda(u_1) + \phi_\lambda(v) <
\phi_\lambda(0)$ around an interior point $(u_1, u_2)$. -/
theorem eventually_pdGen_add_lt_pdGenZero (lam u₁ : ℝ) {u₂ : ℝ}
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam) :
    ∀ᶠ v in 𝓝 u₂, v ∈ Set.Ioo (0 : ℝ) 1 ∧
      (pdGen lam u₁ + pdGen lam v : EReal) < pdGenZero lam := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 u₂ := Ioo_mem_nhds hu₂.1 hu₂.2
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdGenZero_of_lt hlam, coe_add_lt_coe] at hlt
    have hcont : ContinuousAt (fun v : ℝ ↦ pdGen lam u₁ + pdGen lam v) u₂ :=
      (hasDerivAt_pdGen lam hu₂.1).continuousAt.const_add _
    filter_upwards [hIoo, hcont.eventually_lt continuousAt_const hlt] with v hv hv_lt
    exact ⟨hv, by rw [pdGenZero_of_lt hlam, coe_add_lt_coe]; exact hv_lt⟩
  · filter_upwards [hIoo] with v hv
    exact ⟨hv, by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _⟩

/-! ### 2. Copula Density, Mixed Partial Derivatives, and Erratum 1 -/

/-- Repaired mixed second partial derivative (copula density) $c_\lambda(u_1, u_2) =
\partial^2 C_\lambda(u_1, u_2) / (\partial u_1 \partial u_2)$ on the interior active domain
$u_1, u_2 \in (0, 1)$ with $\phi_\lambda(u_1) + \phi_\lambda(u_2) < \phi_\lambda(0)$, and $0$
outside. -/
def pdCopulaDensity (lam u₁ u₂ : ℝ) : ℝ :=
  if u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam then
    let c := pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂)
    if lam = 0 then -(Real.log u₁ * Real.log u₂) / (c * (Real.log c) ^ 3)
    else if lam = -1 then -((1 - u₁⁻¹) * (1 - u₂⁻¹)) / (c ^ 2 * (1 - c⁻¹) ^ 3)
    else -(lam * c ^ (lam - 1) * (u₁ ^ lam - 1) * (u₂ ^ lam - 1)) / (c ^ lam - 1) ^ 3
  else 0

/-- Definitional unfolding of `pdCopulaDensity`. -/
theorem pdCopulaDensity_def (lam u₁ u₂ : ℝ) :
    pdCopulaDensity lam u₁ u₂ =
      if u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam then
        let c := pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂)
        if lam = 0 then -(Real.log u₁ * Real.log u₂) / (c * (Real.log c) ^ 3)
        else if lam = -1 then -((1 - u₁⁻¹) * (1 - u₂⁻¹)) / (c ^ 2 * (1 - c⁻¹) ^ 3)
        else -(lam * c ^ (lam - 1) * (u₁ ^ lam - 1) * (u₂ ^ lam - 1)) / (c ^ lam - 1) ^ 3
      else 0 := (rfl)

/-- Candidate copula density expression in which the $\lambda = -1$ branch uses denominator
$c^2 (1 - c^{-1})$ without cubing $(1 - c^{-1})$. -/
def pdCopulaDensityPaper (lam u₁ u₂ : ℝ) : ℝ :=
  if u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam then
    let c := pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂)
    if lam = 0 then -(Real.log u₁ * Real.log u₂) / (c * (Real.log c) ^ 3)
    else if lam = -1 then -((1 - u₁⁻¹) * (1 - u₂⁻¹)) / (c ^ 2 * (1 - c⁻¹))
    else -(lam * c ^ (lam - 1) * (u₁ ^ lam - 1) * (u₂ ^ lam - 1)) / (c ^ lam - 1) ^ 3
  else 0

/-- Definitional unfolding of `pdCopulaDensityPaper`. -/
theorem pdCopulaDensityPaper_def (lam u₁ u₂ : ℝ) :
    pdCopulaDensityPaper lam u₁ u₂ =
      if u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam then
        let c := pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂)
        if lam = 0 then -(Real.log u₁ * Real.log u₂) / (c * (Real.log c) ^ 3)
        else if lam = -1 then -((1 - u₁⁻¹) * (1 - u₂⁻¹)) / (c ^ 2 * (1 - c⁻¹))
        else -(lam * c ^ (lam - 1) * (u₁ ^ lam - 1) * (u₂ ^ lam - 1)) / (c ^ lam - 1) ^ 3
      else 0 := (rfl)

/-- Genest–MacKay Archimedean density quotient representation
$c_\lambda(u_1, u_2) = -(\phi_\lambda''(c) \phi_\lambda'(u_1) \phi_\lambda'(u_2)) /
\phi_\lambda'(c)^3$ on the interior active domain. -/
theorem pdCopulaDensity_eq_neg_div (lam : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam) :
    let c := pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂)
    pdCopulaDensity lam u₁ u₂ =
      -(pdGenSecondDeriv lam c * pdGenDeriv lam u₁ * pdGenDeriv lam u₂) /
        (pdGenDeriv lam c) ^ 3 := by
  intro c
  simp only [pdCopulaDensity_def, hu₁, hu₂, hlt, and_self, ↓reduceIte]
  by_cases h0 : lam = 0
  · subst h0
    simp only [↓reduceIte, pdGenSecondDeriv_zero_param, pdGenDeriv_zero_param]
    dsimp only [c]; ring
  · simp only [h0, ↓reduceIte]
    by_cases h1 : lam = -1
    · subst h1
      simp only [↓reduceIte, pdGenSecondDeriv_neg_one_param, pdGenDeriv_neg_one_param]
      have hc_ne : pdPseudoInv (-1) (pdGen (-1) u₁ + pdGen (-1) u₂) ≠ 0 :=
        (pdPseudoInv_mem_Ioo
          (add_pos (pdGen_pos_of_mem_Ioo hu₁) (pdGen_pos_of_mem_Ioo hu₂)) hlt).1.ne'
      dsimp only [c]; field_simp [hc_ne]
    · simp only [h1, ↓reduceIte, pdGenSecondDeriv_of_ne h0 h1, pdGenDeriv_of_ne h0 h1]
      dsimp only [c]; field_simp [h0]

/-- Nonnegativity of `pdCopulaDensity` everywhere on $\mathbb{R}^3$. -/
theorem pdCopulaDensity_nonneg (lam u₁ u₂ : ℝ) : 0 ≤ pdCopulaDensity lam u₁ u₂ := by
  by_cases hdom : u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam
  · obtain ⟨hu₁, hu₂, hlt⟩ := hdom
    rw [pdCopulaDensity_eq_neg_div lam hu₁ hu₂ hlt]
    set t : ℝ := pdGen lam u₁ + pdGen lam u₂
    have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo hu₁) (pdGen_pos_of_mem_Ioo hu₂)
    set c : ℝ := pdPseudoInv lam t
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht_pos hlt
    have hnum_neg : -(pdGenSecondDeriv lam c * pdGenDeriv lam u₁ * pdGenDeriv lam u₂) < 0 := by
      have hprod : 0 < pdGenSecondDeriv lam c * pdGenDeriv lam u₁ * pdGenDeriv lam u₂ :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pdGenSecondDeriv_pos lam hc_mem.1)
          (pdGenDeriv_neg_of_mem_Ioo lam hu₁)) (pdGenDeriv_neg_of_mem_Ioo lam hu₂)
      linarith
    have hden_neg : (pdGenDeriv lam c) ^ 3 < 0 :=
      Odd.pow_neg (by decide) (pdGenDeriv_neg_of_mem_Ioo lam hc_mem)
    exact (div_pos_of_neg_of_neg hnum_neg hden_neg).le
  · simp only [pdCopulaDensity_def, hdom, ↓reduceIte, le_rfl]

/-- Inverse-function differentiability of `pdPseudoInv lam` at any $t \in (0, \phi_\lambda(0))$.
-/
theorem hasDerivAt_pdPseudoInv_of_lt {lam t : ℝ} (ht : 0 < t) (hlt : (t : EReal) < pdGenZero lam) :
    HasDerivAt (pdPseudoInv lam) (pdGenDeriv lam (pdPseudoInv lam t))⁻¹ t := by
  set c : ℝ := pdPseudoInv lam t
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht hlt
  have hd : HasDerivAt (pdGen lam) (pdGenDeriv lam c) c := hasDerivAt_pdGen lam hc_mem.1
  have hderiv_ne : pdGenDeriv lam c ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hc_mem).ne
  have hcont : ContinuousAt (pdPseudoInv lam) t :=
    (continuousOn_pdPseudoInv lam).continuousAt
      (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
  have hinv : ∀ᶠ s in 𝓝 t, pdGen lam (pdPseudoInv lam s) = s := by
    rcases lt_or_ge (-1) lam with hlam | hlam
    · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff] at hlt
      filter_upwards [Ioo_mem_nhds ht hlt] with s hs
      exact pdGen_pdPseudoInv hs.1.le
        (by rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]; exact hs.2)
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact pdGen_pdPseudoInv hs.le (by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _)
  exact hd.of_local_left_inverse hcont hderiv_ne hinv

/-- First partial derivative $\partial_2 C_\lambda(u_1, u_2)$ of `(pdCopula lam).cdf` on the
interior active domain. -/
theorem hasDerivAt_pdCopula_cdf_right (lam : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam) :
    HasDerivAt (fun v ↦ (pdCopula lam).cdf u₁ v)
      (pdGenDeriv lam u₂ / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂))) u₂ := by
  set t : ℝ := pdGen lam u₁ + pdGen lam u₂
  have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo hu₁) (pdGen_pos_of_mem_Ioo hu₂)
  have hinv : HasDerivAt (pdPseudoInv lam) (pdGenDeriv lam (pdPseudoInv lam t))⁻¹ t :=
    hasDerivAt_pdPseudoInv_of_lt ht_pos hlt
  have harg : HasDerivAt (fun v ↦ pdGen lam u₁ + pdGen lam v) (pdGenDeriv lam u₂) u₂ := by
    simpa using (hasDerivAt_pdGen lam hu₂.1).const_add (pdGen lam u₁)
  have hcomp : HasDerivAt (fun v ↦ pdPseudoInv lam (pdGen lam u₁ + pdGen lam v))
      (pdGenDeriv lam u₂ / pdGenDeriv lam (pdPseudoInv lam t)) u₂ := by
    rw [div_eq_mul_inv, mul_comm]
    exact hinv.comp u₂ harg
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu₂.1 hu₂.2] with v hv
  exact pdCopula_cdf_eq_pdPseudoInv hu₁ hv

/-- First partial derivative $\partial_1 C_\lambda(u_1, u_2)$ of `(pdCopula lam).cdf` on the
interior active domain. -/
theorem hasDerivAt_pdCopula_cdf_left (lam : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam) :
    HasDerivAt (fun u ↦ (pdCopula lam).cdf u u₂)
      (pdGenDeriv lam u₁ / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂))) u₁ := by
  have hlt' : (pdGen lam u₂ + pdGen lam u₁ : EReal) < pdGenZero lam := by
    simpa only [add_comm] using hlt
  have hr := hasDerivAt_pdCopula_cdf_right lam hu₂ hu₁ hlt'
  rw [add_comm (pdGen lam u₂) (pdGen lam u₁)] at hr
  exact hr.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ pdCopula_cdf_symm lam u u₂)

/-- Mixed second partial derivative of `(pdCopula lam).cdf` in `HasDerivAt` form on the
interior active domain. -/
theorem hasDerivAt_deriv_pdCopula_cdf (lam : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ (pdCopula lam).cdf u v) u₂)
      (pdCopulaDensity lam u₁ u₂) u₁ := by
  rw [pdCopulaDensity_eq_neg_div lam hu₁ hu₂ hlt]
  rcases le_or_gt lam (-1) with hlam | hlam
  · have hstrict := isStrictLaplaceGenerator_pdPseudoInv hlam
    set ψ : ℝ → ℝ := pdPseudoInv lam
    set ψ' : ℝ → ℝ := fun s ↦ (pdGenDeriv lam (ψ s))⁻¹
    have htop : ∀ s : ℝ, (s : EReal) < pdGenZero lam := fun s ↦ by
      rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
    have hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s :=
      fun s hs ↦ hasDerivAt_pdPseudoInv_of_lt hs (htop s)
    have hinv_u₁ : strictLaplaceInv ψ u₁ = pdGen lam u₁ := by
      have h1 := strictLaplaceInv_apply_self hstrict (pdGen_nonneg lam hu₁.1)
      change strictLaplaceInv ψ (pdPseudoInv lam (pdGen lam u₁)) = pdGen lam u₁ at h1
      rwa [pdPseudoInv_pdGen ⟨hu₁.1, hu₁.2.le⟩] at h1
    have hinv_u₂ : strictLaplaceInv ψ u₂ = pdGen lam u₂ := by
      have h2 := strictLaplaceInv_apply_self hstrict (pdGen_nonneg lam hu₂.1)
      change strictLaplaceInv ψ (pdPseudoInv lam (pdGen lam u₂)) = pdGen lam u₂ at h2
      rwa [pdPseudoInv_pdGen ⟨hu₂.1, hu₂.2.le⟩] at h2
    have hψ_u₁ : ψ (strictLaplaceInv ψ u₁) = u₁ := by
      rw [hinv_u₁]; exact pdPseudoInv_pdGen ⟨hu₁.1, hu₁.2.le⟩
    have hψ_u₂ : ψ (strictLaplaceInv ψ u₂) = u₂ := by
      rw [hinv_u₂]; exact pdPseudoInv_pdGen ⟨hu₂.1, hu₂.2.le⟩
    have hψ'u : ψ' (strictLaplaceInv ψ u₁) ≠ 0 := by
      dsimp [ψ']; rw [hψ_u₁]; exact inv_ne_zero (pdGenDeriv_neg_of_mem_Ioo lam hu₁).ne
    have hψ'v : ψ' (strictLaplaceInv ψ u₂) ≠ 0 := by
      dsimp [ψ']; rw [hψ_u₂]; exact inv_ne_zero (pdGenDeriv_neg_of_mem_Ioo lam hu₂).ne
    set t : ℝ := pdGen lam u₁ + pdGen lam u₂
    have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo hu₁) (pdGen_pos_of_mem_Ioo hu₂)
    set c : ℝ := ψ t
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht_pos (htop t)
    have hderiv_c_ne : pdGenDeriv lam c ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hc_mem).ne
    have hcomp_deriv : HasDerivAt (fun s ↦ pdGenDeriv lam (ψ s))
        (pdGenSecondDeriv lam c * (pdGenDeriv lam c)⁻¹) t :=
      (hasDerivAt_pdGenDeriv lam hc_mem.1).comp t (hψ' t ht_pos)
    have hψ'' : HasDerivAt ψ'
        (-(pdGenSecondDeriv lam c * (pdGenDeriv lam c)⁻¹) / (pdGenDeriv lam c) ^ 2)
        (strictLaplaceInv ψ u₁ + strictLaplaceInv ψ u₂) := by
      rw [hinv_u₁, hinv_u₂]
      exact hcomp_deriv.inv hderiv_c_ne
    have hbase := hasDerivAt_deriv_ofStrictLaplace_cdf hstrict hu₁ hu₂ hψ' hψ'u hψ'v hψ''
    have hcop_eq : Copula.ofStrictLaplace ψ hstrict = pdCopula lam :=
      (pdCopula_eq_ofStrictLaplace hlam).symm
    rw [hcop_eq] at hbase
    convert hbase using 1
    simp only [ψ', hψ_u₁, hψ_u₂]
    field_simp [hderiv_c_ne]
  · set t : ℝ := pdGen lam u₁ + pdGen lam u₂
    have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo hu₁) (pdGen_pos_of_mem_Ioo hu₂)
    set c : ℝ := pdPseudoInv lam t
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht_pos hlt
    have hderiv_c_ne : pdGenDeriv lam c ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hc_mem).ne
    have hg : HasDerivAt (fun u ↦ pdGen lam u + pdGen lam u₂) (pdGenDeriv lam u₁) u₁ :=
      (hasDerivAt_pdGen lam hu₁.1).add_const (pdGen lam u₂)
    have hc_deriv : HasDerivAt (fun u ↦ pdPseudoInv lam (pdGen lam u + pdGen lam u₂))
        ((pdGenDeriv lam c)⁻¹ * pdGenDeriv lam u₁) u₁ :=
      (hasDerivAt_pdPseudoInv_of_lt ht_pos hlt).comp u₁ hg
    have hd_deriv : HasDerivAt
        (fun u ↦ pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam u₂)))
        (pdGenSecondDeriv lam c * ((pdGenDeriv lam c)⁻¹ * pdGenDeriv lam u₁)) u₁ :=
      (hasDerivAt_pdGenDeriv lam hc_mem.1).comp u₁ hc_deriv
    have hquot : HasDerivAt
        (fun u ↦ pdGenDeriv lam u₂ / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam u₂)))
        (-(pdGenSecondDeriv lam c * pdGenDeriv lam u₁ * pdGenDeriv lam u₂) /
          (pdGenDeriv lam c) ^ 3) u₁ := by
      have hdiv := (hasDerivAt_const u₁ (pdGenDeriv lam u₂)).div hd_deriv hderiv_c_ne
      have hc_eq : pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂) = c := rfl
      rw [hc_eq] at hdiv
      convert hdiv using 1
      field_simp [hderiv_c_ne]
      ring
    refine hquot.congr_of_eventuallyEq ?_
    have hlt_symm : (pdGen lam u₂ + pdGen lam u₁ : EReal) < pdGenZero lam := by
      simpa only [add_comm] using hlt
    filter_upwards [eventually_pdGen_add_lt_pdGenZero lam u₂ hu₁ hlt_symm] with u ⟨hu, hlt_u⟩
    have hlt_u' : (pdGen lam u + pdGen lam u₂ : EReal) < pdGenZero lam := by
      simpa only [add_comm] using hlt_u
    exact (hasDerivAt_pdCopula_cdf_right lam hu hu₂ hlt_u').deriv

/-- Pointwise mixed second partial derivative identity for `(pdCopula lam).cdf` on the interior
active domain. -/
theorem deriv_deriv_pdCopula_cdf (lam : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u₁ + pdGen lam u₂ : EReal) < pdGenZero lam) :
    deriv (fun u ↦ deriv (fun v ↦ (pdCopula lam).cdf u v) u₂) u₁ =
      pdCopulaDensity lam u₁ u₂ :=
  (hasDerivAt_deriv_pdCopula_cdf lam hu₁ hu₂ hlt).deriv

/-- At $\lambda = -1$ and $(u_1, u_2) = (1/2, 1/2)$, `pdCopulaDensityPaper (-1) (1 / 2) (1 / 2)`
disagrees with the mixed second partial derivative of `(pdCopula (-1)).cdf`. -/
theorem erratum_pdCopulaDensity_neg_one :
    pdCopulaDensityPaper (-1) (1 / 2) (1 / 2) ≠
      deriv (fun u ↦ deriv (fun v ↦ (pdCopula (-1)).cdf u v) (1 / 2)) (1 / 2) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlt : (pdGen (-1) (1 / 2) + pdGen (-1) (1 / 2) : EReal) < pdGenZero (-1) := by
    rw [pdGenZero_of_le le_rfl]; exact EReal.coe_lt_top _
  rw [deriv_deriv_pdCopula_cdf (-1) h12 h12 hlt]
  set t : ℝ := pdGen (-1) (1 / 2) + pdGen (-1) (1 / 2)
  have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo h12) (pdGen_pos_of_mem_Ioo h12)
  set c : ℝ := pdPseudoInv (-1) t
  have hc_pos : 0 < c := (pdPseudoInv_mem_Ioo ht_pos hlt).1
  have hc_lt : c < 1 / 2 := by
    have hstrict := isStrictLaplaceGenerator_pdPseudoInv (lam := -1) le_rfl
    let halfUnit : unitInterval := ⟨1 / 2, h12.1.le, h12.2.le⟩
    have hdiag := Copula.ofStrictLaplace_diag_lt hstrict (u := halfUnit) h12.1 h12.2
    have hcop : Copula.ofStrictLaplace (pdPseudoInv (-1)) hstrict halfUnit halfUnit = c := by
      have hpd : pdCopula (-1) = Copula.ofStrictLaplace (pdPseudoInv (-1)) hstrict :=
        pdCopula_eq_ofStrictLaplace (lam := -1) le_rfl
      rw [← hpd, pdCopula_apply_of_pos (-1) h12.1 h12.1]
    rwa [hcop] at hdiag
  have hinv_gt : 2 < c⁻¹ := by
    have h1 := one_div_lt_one_div_of_lt hc_pos hc_lt
    rw [one_div, one_div] at h1
    norm_num at h1
    exact h1
  have hfac_ne : 1 - c⁻¹ ≠ 0 := by linarith
  have hc_sub_ne : c - 1 ≠ 0 := by linarith
  intro heq
  simp only [pdCopulaDensityPaper_def, pdCopulaDensity_def, h12, hlt, and_self, ↓reduceIte,
    show (-1 : ℝ) ≠ 0 by norm_num] at heq
  have hc_eq : pdPseudoInv (-1) (pdGen (-1) (1 / 2) + pdGen (-1) (1 / 2)) = c := rfl
  have hnum : -((1 - (1 / 2 : ℝ)⁻¹) * (1 - (1 / 2 : ℝ)⁻¹)) = -1 := by norm_num
  rw [hc_eq, hnum] at heq
  have hden1 : c ^ 2 * (1 - c⁻¹) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc_pos.ne') hfac_ne
  have hden3 : c ^ 2 * (1 - c⁻¹) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc_pos.ne') (pow_ne_zero 3 hfac_ne)
  field_simp [hden1, hden3, hc_pos.ne', hc_sub_ne] at heq
  have hsq : (c - 1) ^ 2 = c ^ 2 := by nlinarith
  have h2c : 2 * c = 1 := by nlinarith
  linarith

/-! ### 3. Zero-Curve Non-Differentiability for `λ > 0` -/

/-- Right-hand limit `pdPseudoInv lam (pdGen lam u + pdGen lam y) → 0⁺` as $y \to v^+$
at an interior zero-curve point $(u, v)$. -/
theorem tendsto_pdPseudoInv_add_nhdsGT {lam : ℝ} (hlam : -1 < lam) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hzero : pdGen lam u + pdGen lam v = 1 / (lam + 1)) :
    Tendsto (fun y ↦ pdPseudoInv lam (pdGen lam u + pdGen lam y)) (𝓝[>] v) (𝓝[>] 0) := by
  have h01 : 0 < 1 / (lam + 1) := one_div_pos.mpr (by linarith)
  have hcont_arg : Tendsto (fun y ↦ pdGen lam u + pdGen lam y) (𝓝[>] v)
      (𝓝 (1 / (lam + 1))) := by
    rw [← hzero]
    exact ((hasDerivAt_pdGen lam hv.1).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).const_add (pdGen lam u)
  have hcont_inv : ContinuousAt (pdPseudoInv lam) (1 / (lam + 1)) :=
    (continuousOn_pdPseudoInv lam).continuousAt
      (Filter.mem_of_superset (Ioi_mem_nhds h01) Ioi_subset_Ici_self)
  have htend0 : Tendsto (fun y ↦ pdPseudoInv lam (pdGen lam u + pdGen lam y)) (𝓝[>] v)
      (𝓝 0) := by
    have hcomp := hcont_inv.tendsto.comp hcont_arg
    rwa [pdPseudoInv_eq_zero_of_ge hlam le_rfl] at hcomp
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
  filter_upwards [Ioo_mem_nhdsGT hv.2] with y hy
  have hanti : pdGen lam y < pdGen lam v :=
    strictAntiOn_pdGen_Ioc lam ⟨hv.1, hv.2.le⟩ ⟨hv.1.trans hy.1, hy.2.le⟩ hy.1
  have ht_pos : 0 < pdGen lam u + pdGen lam y :=
    add_pos (pdGen_pos_of_mem_Ioo hu) (pdGen_pos_of_mem_Ioo ⟨hv.1.trans hy.1, hy.2⟩)
  have ht_lt : (pdGen lam u + pdGen lam y : EReal) < pdGenZero lam := by
    rw [pdGenZero_of_lt hlam, coe_add_lt_coe]; linarith
  exact (pdPseudoInv_mem_Ioo ht_pos ht_lt).1

/-- Right-hand limit at $0^+$ of `(pdGenDeriv lam c)⁻¹` when $\lambda > -1$. -/
theorem tendsto_inv_pdGenDeriv_nhdsGT_zero {lam : ℝ} (hlam : -1 < lam) :
    Tendsto (fun c ↦ (pdGenDeriv lam c)⁻¹) (𝓝[>] 0) (𝓝 (if 0 < lam then -lam else 0)) := by
  by_cases h0 : lam = 0
  · subst h0
    simp only [lt_irrefl, ↓reduceIte]
    have hfun : (fun c ↦ (pdGenDeriv 0 c)⁻¹) = fun c ↦ (Real.log c)⁻¹ := by
      ext c; rw [pdGenDeriv_zero_param]
    rw [hfun]
    exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  · have hfun : (fun c ↦ (pdGenDeriv lam c)⁻¹) = fun c ↦ lam / (c ^ lam - 1) := by
      ext c; rw [pdGenDeriv_of_ne h0 hlam.ne', inv_div]
    rw [hfun]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · simp only [hneg.not_gt, ↓reduceIte]
      have hsub : Tendsto (fun c : ℝ ↦ c ^ lam - 1) (𝓝[>] 0) atTop :=
        (tendsto_rpow_neg_nhdsGT_zero hneg).atTop_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsub).const_mul lam
    · simp only [hpos, ↓reduceIte]
      have hca : ContinuousAt (fun c : ℝ ↦ c ^ lam) 0 :=
        continuousAt_id.rpow_const (Or.inr hpos.le)
      have hrpow : Tendsto (fun c : ℝ ↦ c ^ lam) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hpos.ne'] using hca.tendsto.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun c : ℝ ↦ lam / (c ^ lam - 1)) (𝓝[>] 0) (𝓝 (lam / (-1))) :=
        tendsto_const_nhds.div (by simpa using hrpow.sub_const (1 : ℝ)) (by norm_num)
      have hneg1 : lam / (-1 : ℝ) = -lam := by ring
      rwa [hneg1] at hdiv

/-- Non-differentiability along the zero curve for $\lambda > 0$: at any interior point
$(u_1, u_2) \in (0, 1)^2$ satisfying $\phi_\lambda(u_1) + \phi_\lambda(u_2) = 1 / (\lambda + 1)$,
the partial derivative $\partial_2 C_\lambda(u_1, u_2)$ fails to exist. -/
theorem not_differentiableAt_pdCopula_cdf_on_zeroCurve {lam : ℝ} (hlam : 0 < lam)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hzero : pdGen lam u₁ + pdGen lam u₂ = 1 / (lam + 1)) :
    ¬ DifferentiableAt ℝ (fun v ↦ (pdCopula lam).cdf u₁ v) u₂ := by
  intro hdiff
  have hlt1 : (-1 : ℝ) < lam := by linarith
  set f : ℝ → ℝ := fun v ↦ (pdCopula lam).cdf u₁ v
  have hd : HasDerivAt f (deriv f u₂) u₂ := hdiff.hasDerivAt
  have hf_u₂ : f u₂ = 0 := by
    dsimp [f]
    rw [pdCopula_cdf_eq_pdPseudoInv hu₁ hu₂, hzero]
    exact pdPseudoInv_eq_zero_of_ge hlt1 le_rfl
  have hleft : Tendsto (fun v ↦ (f v - f u₂) / (v - u₂)) (𝓝[<] u₂) (𝓝 0) := by
    have hev : (fun v ↦ (f v - f u₂) / (v - u₂)) =ᶠ[𝓝[<] u₂] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT hu₂.1] with v hv
      have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu₂.2⟩
      have hanti : pdGen lam u₂ < pdGen lam v :=
        strictAntiOn_pdGen_Ioc lam ⟨hv.1, hv_mem.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ hv.2
      have hfv : f v = 0 := by
        dsimp [f]
        rw [pdCopula_cdf_eq_pdPseudoInv hu₁ hv_mem]
        exact pdPseudoInv_eq_zero_of_ge hlt1 (by linarith)
      simp [hfv, hf_u₂]
    exact tendsto_const_nhds.congr' hev.symm
  have hslope : Tendsto (fun v ↦ (f v - f u₂) / (v - u₂)) (𝓝[≠] u₂) (𝓝 (deriv f u₂)) := by
    rw [hasDerivAt_iff_tendsto_slope] at hd
    exact hd.congr fun v ↦ slope_def_field f u₂ v
  have hderiv_zero : deriv f u₂ = 0 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono u₂ fun _ hv ↦ ne_of_lt hv)) hleft
  have hf_cont : Continuous f :=
    (pdCopula lam).continuous_uncurry_cdf.comp (continuous_const.prodMk continuous_id)
  have hf_deriv : ∀ v ∈ Set.Ioo u₂ 1, HasDerivAt f
      (pdGenDeriv lam v / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u₁ + pdGen lam v))) v := by
    intro v hv
    have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu₂.1.trans hv.1, hv.2⟩
    have hanti : pdGen lam v < pdGen lam u₂ :=
      strictAntiOn_pdGen_Ioc lam ⟨hu₂.1, hu₂.2.le⟩ ⟨hv_mem.1, hv.2.le⟩ hv.1
    have hlt_v : (pdGen lam u₁ + pdGen lam v : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_lt hlt1, coe_add_lt_coe]; linarith
    exact hasDerivAt_pdCopula_cdf_right lam hu₁ hv_mem hlt_v
  have hmvt : ∀ v ∈ Set.Ioo u₂ 1, ∃ ξ ∈ Set.Ioo u₂ v,
      (f v - f u₂) / (v - u₂) =
        pdGenDeriv lam ξ / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u₁ + pdGen lam ξ)) := by
    intro v hv
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f
      (fun x ↦ pdGenDeriv lam x / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u₁ + pdGen lam x)))
      hv.1 hf_cont.continuousOn (fun x hx ↦ hf_deriv x ⟨hx.1, hx.2.trans_le hv.2.le⟩)
    exact ⟨ξ, hξ_mem, hξ_eq.symm⟩
  choose ξ hξ_mem hξ_eq using fun v : Set.Ioo u₂ 1 ↦ hmvt v.1 v.2
  let ξ' : ℝ → ℝ := fun v ↦ if hv : v ∈ Set.Ioo u₂ 1 then ξ ⟨v, hv⟩ else u₂
  have hξ_tendsto : Tendsto ξ' (𝓝[>] u₂) (𝓝[>] u₂) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hu₂.2] with v hv
        simp only [ξ', dite_eq_left hv]
        exact (hξ_mem ⟨v, hv⟩).1.le
      · filter_upwards [Ioo_mem_nhdsGT hu₂.2] with v hv
        simp only [ξ', dite_eq_left hv]
        exact (hξ_mem ⟨v, hv⟩).2.le
    · filter_upwards [Ioo_mem_nhdsGT hu₂.2] with v hv
      simp only [ξ', dite_eq_left hv]
      exact (hξ_mem ⟨v, hv⟩).1
  have hinv_tendsto : Tendsto
      (fun x ↦ (pdGenDeriv lam (pdPseudoInv lam (pdGen lam u₁ + pdGen lam x)))⁻¹)
      (𝓝[>] u₂) (𝓝 (-lam)) := by
    have hcomp := (tendsto_inv_pdGenDeriv_nhdsGT_zero hlt1).comp
      (tendsto_pdPseudoInv_add_nhdsGT hlt1 hu₁ hu₂ hzero)
    simp only [ite_eq_left hlam] at hcomp
    exact hcomp
  have hnum_tendsto : Tendsto (pdGenDeriv lam) (𝓝[>] u₂) (𝓝 (pdGenDeriv lam u₂)) :=
    (hasDerivAt_pdGenDeriv lam hu₂.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq_tendsto : Tendsto
      (fun x ↦ pdGenDeriv lam x / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u₁ + pdGen lam x)))
      (𝓝[>] u₂) (𝓝 (pdGenDeriv lam u₂ * (-lam))) := by
    simpa only [div_eq_mul_inv] using hnum_tendsto.mul hinv_tendsto
  have hr_tendsto : Tendsto (fun v ↦ (f v - f u₂) / (v - u₂)) (𝓝[>] u₂)
      (𝓝 (pdGenDeriv lam u₂ * (-lam))) := by
    refine (hq_tendsto.comp hξ_tendsto).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu₂.2] with v hv
    simp only [Function.comp_apply, ξ', dite_eq_left hv]
    exact (hξ_eq ⟨v, hv⟩).symm
  have hr_zero : Tendsto (fun v ↦ (f v - f u₂) / (v - u₂)) (𝓝[>] u₂) (𝓝 0) := by
    rw [← hderiv_zero]
    exact hslope.mono_left (nhdsWithin_mono u₂ fun _ hv ↦ ne_of_gt hv)
  have heq0 : pdGenDeriv lam u₂ * (-lam) = 0 := tendsto_nhds_unique hr_tendsto hr_zero
  rw [pdGenDeriv_of_ne hlam.ne' hlt1.ne'] at heq0
  have hu₂_pow : u₂ ^ lam = 1 := by
    have hmul : ((u₂ ^ lam - 1) / lam) * (-lam) = -(u₂ ^ lam - 1) := by field_simp [hlam.ne']
    linarith
  linarith [Real.rpow_lt_one hu₂.1.le hu₂.2 hlam]

end Papers.arxiv_2510_06177
