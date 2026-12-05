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

public import Papers.arxiv_2510_06177.PhiDivergence
public import PaperLib.Probability.Copula.Archimedean.Basic
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace
public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertLower

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power-Divergence Generators, Pseudoinverses, Copulas, and Evaluation Procedure

This module formalizes the power-divergence (Cressie–Read) Archimedean copula generators
$\phi_\lambda$, their derivatives, extended boundary values $\phi_\lambda(0) \in (0, \infty]$,
truncated and strict pseudoinverses $\phi_\lambda^{[-1]}$, Lambert $W$ closed forms for
$\lambda \in \{-1, 0\}$, unique pseudopolynomial root characterization for
$\lambda \notin \{-1, 0\}$, bundled bivariate power-divergence copulas $C_\lambda$, their exact
identifications with `phiDivCopula` ($\lambda > -1$) and `extendedPhiDivCopula` ($\lambda \le -1$),
the affine-shift recovery $\phi_\lambda(x) = \varphi_\lambda(x) + \varphi_\lambda'(1)(1 - x)$ from
the alternative Cressie–Read generator $\varphi_\lambda$, and the branch-dispatch evaluation
procedure `computePDCopula` across all $\lambda \in \mathbb{R}$ and $(u_1, u_2) \in [0, 1]^2$.

## Main declarations

* `Papers.arxiv_2510_06177.pdGen`, `Papers.arxiv_2510_06177.pdGenDeriv`,
  `Papers.arxiv_2510_06177.pdGenSecondDeriv`, `Papers.arxiv_2510_06177.pdGenZero`:
  power-divergence generator $\phi_\lambda$, its first and second derivatives on $(0, \infty)$,
  and its extended value $\phi_\lambda(0) \in \mathrm{EReal}$.
* `Papers.arxiv_2510_06177.hasDerivAt_pdGen`, `Papers.arxiv_2510_06177.hasDerivAt_pdGenDeriv`,
  `Papers.arxiv_2510_06177.strictAntiOn_pdGen_Ioc`,
  `Papers.arxiv_2510_06177.strictAntiOn_pdGen_Icc`,
  `Papers.arxiv_2510_06177.convexOn_pdGen_Ioi`,
  `Papers.arxiv_2510_06177.convexOn_pdGen_Ici`,
  `Papers.arxiv_2510_06177.tendsto_pdGen_nhdsGT_zero_of_le`,
  `Papers.arxiv_2510_06177.tendsto_pdGen_nhdsGT_zero_of_lt`:
  differentiability, strict decrease on $(0, 1]$ and $[0, 1]$, convexity, nonnegativity, and
  right-hand limits at $0^+$.
* `Papers.arxiv_2510_06177.pdPseudoInv`,
  `Papers.arxiv_2510_06177.isFiniteArchimedeanGenerator_pdGen`,
  `Papers.arxiv_2510_06177.isStrictLaplaceGenerator_pdPseudoInv`,
  `Papers.arxiv_2510_06177.pdPseudoInv_neg_one`, `Papers.arxiv_2510_06177.pdPseudoInv_zero`:
  pseudoinverse $\phi_\lambda^{[-1]}$, finite and strict Archimedean generator verifications,
  and closed-form expressions via `Real.lambertW` and `Real.lambertWLower`.
* `Papers.arxiv_2510_06177.pdPseudoPoly`,
  `Papers.arxiv_2510_06177.existsUnique_pdPseudoPoly_eq_zero`,
  `Papers.arxiv_2510_06177.pdPseudoPoly_pdPseudoInv_eq_zero`:
  pseudopolynomial equation and unique root characterization on $[0, 1]$.
* `Papers.arxiv_2510_06177.pdCopula`, `Papers.arxiv_2510_06177.pdCopula_neg_one`,
  `Papers.arxiv_2510_06177.pdCopula_zero`, `Papers.arxiv_2510_06177.computePDCopula`,
  `Papers.arxiv_2510_06177.computePDCopula_eq_pdCopula`:
  bundled bivariate power-divergence copula family $C_\lambda$ and exactness of `computePDCopula`.
* `Papers.arxiv_2510_06177.isPhiDivGenerator_pdGen`,
  `Papers.arxiv_2510_06177.isExtendedPhiDivGenerator_pdGen`,
  `Papers.arxiv_2510_06177.pdCopula_eq_phiDivCopula`,
  `Papers.arxiv_2510_06177.pdCopula_eq_extendedPhiDivCopula`,
  `Papers.arxiv_2510_06177.cressieReadVarphi`,
  `Papers.arxiv_2510_06177.isAltVarphiGenerator_cressieReadVarphi`,
  `Papers.arxiv_2510_06177.phiShiftOfAlt_cressieReadVarphi`:
  instantiations of `IsPhiDivGenerator` / `IsExtendedPhiDivGenerator` and `phiDivCopula` /
  `extendedPhiDivCopula` on `pdGen` and `pdCopula`, plus the general Cressie–Read $\varphi_\lambda$
  `IsAltVarphiGenerator` proof and affine-shift identity.

## Source correspondence

* Section 3.1 (`\label{sec:CR_pd}`, Equations (2)–(4)) in
  `PearseBondell_ArchCopula_Arxiv.tex`: `pdGen`, `pdGenDeriv`,
  `pdGenSecondDeriv`, `pdGenZero`, `isPhiDivGenerator_pdGen`, `isExtendedPhiDivGenerator_pdGen`.
* Section 3.2 (`\label{sec:defn_pd_copulas}`, Equations (5)–(10), Proposition 3.1): `pdPseudoInv`,
  `pdPseudoInv_neg_one`, `pdPseudoInv_zero`, `pdPseudoPoly`,
  `existsUnique_pdPseudoPoly_eq_zero`, `pdCopula`, `pdCopula_eq_phiDivCopula`,
  `pdCopula_eq_extendedPhiDivCopula`, `pdCopula_neg_one`, `pdCopula_zero`.
* Section 4.2 (`\label{sec:compute_copula}`, Algorithm 1): `computePDCopula`,
  `computePDCopula_eq_pdCopula`.
* Supplement S1.3 (lines 588–594): `cressieReadVarphi`, `cressieReadVarphi_one_eq`,
  `isAltVarphiGenerator_cressieReadVarphi`, `phiShiftOfAlt_cressieReadVarphi`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Power-Divergence Generator and Derivatives -/

/-- The power-divergence generator function $\phi_\lambda(x)$ indexed by $\lambda \in \mathbb{R}$:
$\phi_0(x) = 1 - x + x \ln x$, $\phi_{-1}(x) = x - 1 - \ln x$, and
$\phi_\lambda(x) = (x^{\lambda + 1} - x + \lambda(1 - x)) / (\lambda(\lambda + 1))$
for $\lambda \notin \{-1, 0\}$. -/
def pdGen (lam x : ℝ) : ℝ :=
  if lam = 0 then 1 - x + x * Real.log x
  else if lam = -1 then x - 1 - Real.log x
  else (x ^ (lam + 1) - x + lam * (1 - x)) / (lam * (lam + 1))

/-- Definitional unfolding of `pdGen`. -/
theorem pdGen_def (lam x : ℝ) :
    pdGen lam x =
      if lam = 0 then 1 - x + x * Real.log x
      else if lam = -1 then x - 1 - Real.log x
      else (x ^ (lam + 1) - x + lam * (1 - x)) / (lam * (lam + 1)) := (rfl)

/-- First derivative $\phi_\lambda'(x)$ of the power-divergence generator on $(0, \infty)$. -/
def pdGenDeriv (lam x : ℝ) : ℝ :=
  if lam = 0 then Real.log x
  else if lam = -1 then 1 - x⁻¹
  else (x ^ lam - 1) / lam

/-- Definitional unfolding of `pdGenDeriv`. -/
theorem pdGenDeriv_def (lam x : ℝ) :
    pdGenDeriv lam x =
      if lam = 0 then Real.log x
      else if lam = -1 then 1 - x⁻¹
      else (x ^ lam - 1) / lam := (rfl)

/-- Second derivative $\phi_\lambda''(x)$ of the power-divergence generator on $(0, \infty)$. -/
def pdGenSecondDeriv (lam x : ℝ) : ℝ :=
  if lam = 0 then x⁻¹
  else if lam = -1 then x⁻¹ ^ 2
  else x ^ (lam - 1)

/-- Definitional unfolding of `pdGenSecondDeriv`. -/
theorem pdGenSecondDeriv_def (lam x : ℝ) :
    pdGenSecondDeriv lam x =
      if lam = 0 then x⁻¹
      else if lam = -1 then x⁻¹ ^ 2
      else x ^ (lam - 1) := (rfl)

/-- Extended boundary value $\phi_\lambda(0) \in \mathrm{EReal}$: $1 / (\lambda + 1)$ when
$\lambda > -1$, and $\top$ when $\lambda \le -1$. -/
def pdGenZero (lam : ℝ) : EReal :=
  if -1 < lam then ((1 / (lam + 1) : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `pdGenZero`. -/
theorem pdGenZero_def (lam : ℝ) :
    pdGenZero lam = if -1 < lam then ((1 / (lam + 1) : ℝ) : EReal) else ⊤ := (rfl)

/-- Evaluation of `pdGen` at $\lambda = 0$. -/
theorem pdGen_zero_param (x : ℝ) : pdGen 0 x = 1 - x + x * Real.log x := by
  simp [pdGen_def]

/-- Evaluation of `pdGen` at $\lambda = -1$. -/
theorem pdGen_neg_one_param (x : ℝ) : pdGen (-1) x = x - 1 - Real.log x := by
  simp [pdGen_def]

/-- Evaluation of `pdGen` for $\lambda \notin \{-1, 0\}$. -/
theorem pdGen_of_ne {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1) (x : ℝ) :
    pdGen lam x = (x ^ (lam + 1) - x + lam * (1 - x)) / (lam * (lam + 1)) := by
  simp [pdGen_def, h0, h1]

/-- Boundary normalization $\phi_\lambda(1) = 0$ for all $\lambda \in \mathbb{R}$. -/
@[simp] theorem pdGen_one (lam : ℝ) : pdGen lam 1 = 0 := by
  by_cases h0 : lam = 0
  · subst h0; simp [pdGen_zero_param]
  · by_cases h1 : lam = -1
    · subst h1; simp [pdGen_neg_one_param]
    · simp [pdGen_of_ne h0 h1]

/-- Evaluation of `pdGenDeriv` at $\lambda = 0$. -/
theorem pdGenDeriv_zero_param (x : ℝ) : pdGenDeriv 0 x = Real.log x := by
  simp [pdGenDeriv_def]

/-- Evaluation of `pdGenDeriv` at $\lambda = -1$. -/
theorem pdGenDeriv_neg_one_param (x : ℝ) : pdGenDeriv (-1) x = 1 - x⁻¹ := by
  simp [pdGenDeriv_def]

/-- Evaluation of `pdGenDeriv` for $\lambda \notin \{-1, 0\}$. -/
theorem pdGenDeriv_of_ne {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1) (x : ℝ) :
    pdGenDeriv lam x = (x ^ lam - 1) / lam := by
  simp [pdGenDeriv_def, h0, h1]

/-- Stationarity at unity $\phi_\lambda'(1) = 0$ for all $\lambda \in \mathbb{R}$. -/
@[simp] theorem pdGenDeriv_one (lam : ℝ) : pdGenDeriv lam 1 = 0 := by
  by_cases h0 : lam = 0
  · subst h0; simp [pdGenDeriv_zero_param]
  · by_cases h1 : lam = -1
    · subst h1; simp [pdGenDeriv_neg_one_param]
    · simp [pdGenDeriv_of_ne h0 h1]

/-- Evaluation of `pdGenSecondDeriv` at $\lambda = 0$. -/
theorem pdGenSecondDeriv_zero_param (x : ℝ) : pdGenSecondDeriv 0 x = x⁻¹ := by
  simp [pdGenSecondDeriv_def]

/-- Evaluation of `pdGenSecondDeriv` at $\lambda = -1$. -/
theorem pdGenSecondDeriv_neg_one_param (x : ℝ) : pdGenSecondDeriv (-1) x = x⁻¹ ^ 2 := by
  simp [pdGenSecondDeriv_def]

/-- Evaluation of `pdGenSecondDeriv` for $\lambda \notin \{-1, 0\}$. -/
theorem pdGenSecondDeriv_of_ne {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1) (x : ℝ) :
    pdGenSecondDeriv lam x = x ^ (lam - 1) := by
  simp [pdGenSecondDeriv_def, h0, h1]

/-- Second derivative normalization $\phi_\lambda''(1) = 1$ for all $\lambda \in \mathbb{R}$. -/
@[simp] theorem pdGenSecondDeriv_one (lam : ℝ) : pdGenSecondDeriv lam 1 = 1 := by
  by_cases h0 : lam = 0
  · subst h0; simp [pdGenSecondDeriv_zero_param]
  · by_cases h1 : lam = -1
    · subst h1; simp [pdGenSecondDeriv_neg_one_param]
    · simp [pdGenSecondDeriv_of_ne h0 h1]

/-- Evaluation of `pdGenZero` when $\lambda > -1$. -/
theorem pdGenZero_of_lt {lam : ℝ} (hlam : -1 < lam) :
    pdGenZero lam = ((1 / (lam + 1) : ℝ) : EReal) := by
  simp [pdGenZero_def, hlam]

/-- Evaluation of `pdGenZero` when $\lambda \le -1$. -/
theorem pdGenZero_of_le {lam : ℝ} (hlam : lam ≤ -1) : pdGenZero lam = ⊤ := by
  simp [pdGenZero_def, not_lt.mpr hlam]

/-- Differentiability of `pdGen lam` at every $x > 0$ with derivative `pdGenDeriv lam x`. -/
theorem hasDerivAt_pdGen (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pdGen lam) (pdGenDeriv lam x) x := by
  by_cases h0 : lam = 0
  · subst h0
    have hfun : pdGen 0 = fun y : ℝ ↦ 1 - y + y * Real.log y := by
      ext y; exact pdGen_zero_param y
    rw [hfun, pdGenDeriv_zero_param]
    have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
    have hsub := (hasDerivAt_id x).const_sub (1 : ℝ)
    refine (hsub.add hmul).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
      |>.congr_deriv ?_
    field_simp [hx.ne']
    ring
  · by_cases h1 : lam = -1
    · subst h1
      have hfun : pdGen (-1) = fun y : ℝ ↦ y - 1 - Real.log y := by
        ext y; exact pdGen_neg_one_param y
      rw [hfun, pdGenDeriv_neg_one_param]
      have hlin := (hasDerivAt_id x).sub_const (1 : ℝ)
      refine (hlin.sub (Real.hasDerivAt_log hx.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp) |>.congr_deriv ?_
      ring
    · have hfun :
          pdGen lam = fun y : ℝ ↦ (y ^ (lam + 1) - y + lam * (1 - y)) / (lam * (lam + 1)) := by
        ext y; exact pdGen_of_ne h0 h1 y
      rw [hfun, pdGenDeriv_of_ne h0 h1]
      have hrpow :
          HasDerivAt (fun y : ℝ ↦ y ^ (lam + 1)) ((lam + 1) * x ^ ((lam + 1) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.ne')
      have hlin := ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul lam
      have hnum := (hrpow.sub (hasDerivAt_id x)).add hlin
      refine (hnum.div_const (lam * (lam + 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp) |>.congr_deriv ?_
      have h1' : lam + 1 ≠ 0 := by intro heq; apply h1; linarith
      rw [add_sub_cancel_right]
      field_simp [h0, h1']
      ring

/-- Pointwise derivative `deriv (pdGen lam) x = pdGenDeriv lam x` for $x > 0$. -/
theorem deriv_pdGen (lam : ℝ) {x : ℝ} (hx : 0 < x) : deriv (pdGen lam) x = pdGenDeriv lam x :=
  (hasDerivAt_pdGen lam hx).deriv

/-- Differentiability of `pdGenDeriv lam` at every $x > 0$ with derivative `pdGenSecondDeriv lam x`.
-/
theorem hasDerivAt_pdGenDeriv (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pdGenDeriv lam) (pdGenSecondDeriv lam x) x := by
  by_cases h0 : lam = 0
  · subst h0
    have hfun : pdGenDeriv 0 = Real.log := by ext y; exact pdGenDeriv_zero_param y
    rw [hfun, pdGenSecondDeriv_zero_param]
    exact Real.hasDerivAt_log hx.ne'
  · by_cases h1 : lam = -1
    · subst h1
      have hfun : pdGenDeriv (-1) = fun y : ℝ ↦ 1 - y⁻¹ := by
        ext y; exact pdGenDeriv_neg_one_param y
      rw [hfun, pdGenSecondDeriv_neg_one_param]
      have hinv := (hasDerivAt_inv hx.ne').const_sub (1 : ℝ)
      convert hinv using 1
      ring
    · have hfun : pdGenDeriv lam = fun y : ℝ ↦ (y ^ lam - 1) / lam := by
        ext y; exact pdGenDeriv_of_ne h0 h1 y
      rw [hfun, pdGenSecondDeriv_of_ne h0 h1]
      have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ lam) (lam * x ^ (lam - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.ne')
      convert (hrpow.sub_const (1 : ℝ)).div_const lam using 1
      field_simp [h0]

/-- Pointwise second derivative `deriv (pdGenDeriv lam) x = pdGenSecondDeriv lam x` for $x > 0$. -/
theorem deriv_pdGenDeriv (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (pdGenDeriv lam) x = pdGenSecondDeriv lam x :=
  (hasDerivAt_pdGenDeriv lam hx).deriv

/-- Strict positivity of the second derivative `pdGenSecondDeriv lam x` on $(0, \infty)$. -/
theorem pdGenSecondDeriv_pos (lam : ℝ) {x : ℝ} (hx : 0 < x) : 0 < pdGenSecondDeriv lam x := by
  by_cases h0 : lam = 0
  · subst h0; rw [pdGenSecondDeriv_zero_param]; exact inv_pos.mpr hx
  · by_cases h1 : lam = -1
    · subst h1; rw [pdGenSecondDeriv_neg_one_param]; exact sq_pos_of_pos (inv_pos.mpr hx)
    · rw [pdGenSecondDeriv_of_ne h0 h1]; exact Real.rpow_pos_of_pos hx _

private theorem continuousOn_pdGen_Ioi (lam : ℝ) : ContinuousOn (pdGen lam) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_pdGen lam hx).continuousAt.continuousWithinAt

private theorem continuousOn_pdGenDeriv_Ioi (lam : ℝ) :
    ContinuousOn (pdGenDeriv lam) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_pdGenDeriv lam hx).continuousAt.continuousWithinAt

private theorem strictMonoOn_pdGenDeriv_Ioi (lam : ℝ) :
    StrictMonoOn (pdGenDeriv lam) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_pdGenDeriv_Ioi lam) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_pdGenDeriv lam hx]
  exact pdGenSecondDeriv_pos lam hx

/-- Strict negativity of the first derivative `pdGenDeriv lam x` on $(0, 1)$. -/
theorem pdGenDeriv_neg_of_mem_Ioo (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    pdGenDeriv lam x < 0 := by
  simpa using strictMonoOn_pdGenDeriv_Ioi lam hx.1 zero_lt_one hx.2

/-- Strict positivity of the first derivative `pdGenDeriv lam x` on $(1, \infty)$. -/
theorem pdGenDeriv_pos_of_one_lt (lam : ℝ) {x : ℝ} (hx : 1 < x) :
    0 < pdGenDeriv lam x := by
  simpa using strictMonoOn_pdGenDeriv_Ioi lam zero_lt_one (zero_lt_one.trans hx) hx

/-- Strict decrease of `pdGen lam` on $(0, 1]$ for all $\lambda \in \mathbb{R}$. -/
theorem strictAntiOn_pdGen_Ioc (lam : ℝ) : StrictAntiOn (pdGen lam) (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    ((continuousOn_pdGen_Ioi lam).mono Ioc_subset_Ioi_self) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [deriv_pdGen lam hx.1]
  exact pdGenDeriv_neg_of_mem_Ioo lam hx

/-- Strict increase of `pdGen lam` on $[1, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem strictMonoOn_pdGen_Ici_one (lam : ℝ) : StrictMonoOn (pdGen lam) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    ((continuousOn_pdGen_Ioi lam).mono (Ici_subset_Ioi.mpr zero_lt_one)) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [deriv_pdGen lam (zero_lt_one.trans hx)]
  exact pdGenDeriv_pos_of_one_lt lam hx

/-- Strict positivity of `pdGen lam x` for all $x > 0$ with $x \ne 1$. -/
theorem pdGen_pos_of_ne_one (lam : ℝ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : 0 < pdGen lam x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · simpa using strictAntiOn_pdGen_Ioc lam ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · exact absurd rfl hx1
  · simpa using strictMonoOn_pdGen_Ici_one lam le_rfl hgt.le hgt

/-- Nonnegativity of `pdGen lam x` for all $x > 0$. -/
theorem pdGen_nonneg (lam : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ pdGen lam x := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  · exact (pdGen_pos_of_ne_one lam hx hx1).le

/-- Strict convexity of `pdGen lam` on $(0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem convexOn_pdGen_Ioi (lam : ℝ) : ConvexOn ℝ (Set.Ioi 0) (pdGen lam) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) (continuousOn_pdGen_Ioi lam)
    (f' := pdGenDeriv lam) (f'' := pdGenSecondDeriv lam)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ioi] at hx; exact (hasDerivAt_pdGen lam hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx; exact (hasDerivAt_pdGenDeriv lam hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx; exact (pdGenSecondDeriv_pos lam hx).le

/-- Divergence $\lim_{x \downarrow 0} \phi_\lambda(x) = +\infty$ when $\lambda \le -1$. -/
theorem tendsto_pdGen_nhdsGT_zero_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    Tendsto (pdGen lam) (𝓝[>] 0) atTop := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · have hfun : pdGen (-1) = fun x : ℝ ↦ (x - 1) + (-Real.log x) := by
      ext x; rw [pdGen_neg_one_param]; ring
    rw [hfun]
    have h1 : Tendsto (fun x : ℝ ↦ x - 1) (𝓝[>] 0) (𝓝 (-1)) := by
      have hc : Continuous (fun x : ℝ ↦ x - (1 : ℝ)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact h1.add_atTop h2
  · have h0 : lam ≠ 0 := by linarith
    have h1 : lam ≠ -1 := hlt.ne
    have hc_pos : 0 < (lam * (lam + 1))⁻¹ :=
      inv_pos.mpr (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    have hfun :
        pdGen lam = fun x : ℝ ↦ (lam * (lam + 1))⁻¹ * ((-x + lam * (1 - x)) + x ^ (lam + 1)) := by
      ext x; rw [pdGen_of_ne h0 h1, div_eq_inv_mul]; ring
    rw [hfun]
    have hp : Tendsto (fun x : ℝ ↦ x ^ (lam + 1)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (y := lam + 1) (by linarith)
    have hlin : Tendsto (fun x : ℝ ↦ -x + lam * (1 - x)) (𝓝[>] 0) (𝓝 lam) := by
      have hc : Continuous (fun x : ℝ ↦ -x + lam * (1 - x)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hlin.add_atTop hp).const_mul_atTop hc_pos

/-- Finite right-hand limit $\lim_{x \downarrow 0} \phi_\lambda(x) = 1 / (\lambda + 1)$ when
$\lambda > -1$. -/
theorem tendsto_pdGen_nhdsGT_zero_of_lt {lam : ℝ} (hlam : -1 < lam) :
    Tendsto (pdGen lam) (𝓝[>] 0) (𝓝 (1 / (lam + 1))) := by
  by_cases h0 : lam = 0
  · subst h0
    have hfun : pdGen 0 = fun x : ℝ ↦ (1 - x) + Real.log x * x ^ (1 : ℝ) := by
      ext x; rw [pdGen_zero_param, Real.rpow_one]; ring
    rw [hfun, zero_add, div_one]
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ (1 : ℝ) - x) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hadd := h1.add h2
    simpa using hadd
  · have h1 : lam ≠ -1 := by linarith
    have hfun :
        pdGen lam = fun x : ℝ ↦ (x ^ (lam + 1) + (-x + lam * (1 - x))) / (lam * (lam + 1)) := by
      ext x; rw [pdGen_of_ne h0 h1]; ring
    rw [hfun]
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (lam + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hca : ContinuousAt (fun x : ℝ ↦ x ^ (lam + 1)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by linarith))
      simpa [Real.zero_rpow (by linarith : lam + 1 ≠ 0)] using
        hca.tendsto.mono_left nhdsWithin_le_nhds
    have hrest : Tendsto (fun x : ℝ ↦ -x + lam * (1 - x)) (𝓝[>] 0) (𝓝 lam) := by
      have hc : Continuous (fun x : ℝ ↦ -x + lam * (1 - x)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun x : ℝ ↦ x ^ (lam + 1) + (-x + lam * (1 - x))) (𝓝[>] 0) (𝓝 lam) := by
      simpa using hrpow.add hrest
    have hdiv := hnum.div_const (lam * (lam + 1))
    have heq : lam / (lam * (lam + 1)) = 1 / (lam + 1) := by
      field_simp [h0, (by linarith : lam + 1 ≠ 0)]
    rwa [heq] at hdiv

/-- Exact value `pdGen lam 0 = 1 / (lam + 1)` when $\lambda > -1$. -/
theorem pdGen_zero_eq {lam : ℝ} (hlam : -1 < lam) : pdGen lam 0 = 1 / (lam + 1) := by
  by_cases h0 : lam = 0
  · subst h0; simp [pdGen_zero_param]
  · have h1 : lam ≠ -1 := by linarith
    rw [pdGen_of_ne h0 h1, Real.zero_rpow (by linarith : lam + 1 ≠ 0)]
    field_simp [h0, (by linarith : lam + 1 ≠ 0)]
    ring

private theorem continuousOn_pdGen_Ici {lam : ℝ} (hlam : -1 < lam) :
    ContinuousOn (pdGen lam) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · have hins : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
      ext y; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, ← hins, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_left.mpr ?_, ?_⟩
    · rw [pdGen_zero_eq hlam]
      exact pure_le_nhds _
    · rw [pdGen_zero_eq hlam]
      exact tendsto_pdGen_nhdsGT_zero_of_lt hlam
  · exact ((continuousOn_pdGen_Ioi lam x hx_pos).continuousAt
      (isOpen_Ioi.mem_nhds hx_pos)).continuousWithinAt

/-- Strict decrease of `pdGen lam` on $[0, 1]$ when $\lambda > -1$. -/
theorem strictAntiOn_pdGen_Icc {lam : ℝ} (hlam : -1 < lam) :
    StrictAntiOn (pdGen lam) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    ((continuousOn_pdGen_Ici hlam).mono Icc_subset_Ici_self) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_pdGen lam hx.1]
  exact pdGenDeriv_neg_of_mem_Ioo lam hx

/-- Non-antitonicity counterexample on $[0, \infty)$: `pdGen lam` is strictly increasing on
$[1, \infty)$ and hence never strictly antitone on all of `Set.Ici 0`. -/
theorem not_strictAntiOn_pdGen_Ici (lam : ℝ) : ¬ StrictAntiOn (pdGen lam) (Set.Ici 0) := by
  intro hanti
  have hlt := hanti (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num)
  have hpos := pdGen_pos_of_ne_one lam (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  rw [pdGen_one] at hlt
  linarith

/-- Convexity of `pdGen lam` on $[0, \infty)$ when $\lambda > -1$. -/
theorem convexOn_pdGen_Ici {lam : ℝ} (hlam : -1 < lam) : ConvexOn ℝ (Set.Ici 0) (pdGen lam) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (continuousOn_pdGen_Ici hlam)
    (f' := pdGenDeriv lam) (f'' := pdGenSecondDeriv lam)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx; exact (hasDerivAt_pdGen lam hx).hasDerivWithinAt
  · rw [interior_Ici] at hx; exact (hasDerivAt_pdGenDeriv lam hx).hasDerivWithinAt
  · rw [interior_Ici] at hx; exact (pdGenSecondDeriv_pos lam hx).le

/-- Strict convexity of `pdGen lam` on $(0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem strictConvexOn_pdGen_Ioi (lam : ℝ) : StrictConvexOn ℝ (Set.Ioi 0) (pdGen lam) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (continuousOn_pdGen_Ioi lam) ?_
  rw [interior_Ioi]
  exact (strictMonoOn_pdGenDeriv_Ioi lam).congr fun _ hx ↦ (deriv_pdGen lam hx).symm

/-- Strict convexity of `pdGen lam` on $[0, \infty)$ when $\lambda > -1$. -/
theorem strictConvexOn_pdGen_Ici {lam : ℝ} (hlam : -1 < lam) :
    StrictConvexOn ℝ (Set.Ici 0) (pdGen lam) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) (continuousOn_pdGen_Ici hlam) ?_
  rw [interior_Ici]
  exact (strictMonoOn_pdGenDeriv_Ioi lam).congr fun _ hx ↦ (deriv_pdGen lam hx).symm

private theorem pdGen_nonneg_of_lt {lam x : ℝ} (hlam : -1 < lam) (hx : 0 ≤ x) :
    0 ≤ pdGen lam x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [pdGen_zero_eq hlam]; exact one_div_nonneg.mpr (by linarith)
  · exact pdGen_nonneg lam hx_pos

/-! ### 2. Pseudoinverse, Generator Instances, Closed Forms, and Pseudopolynomial Roots -/

/-- The pseudoinverse $\phi_\lambda^{[-1]}(t)$ of the power-divergence generator: for
$\lambda > -1$ it coincides with the truncated finite-Archimedean pseudoinverse on $[0, 1]$, and
for $\lambda \le -1$ it is $\inf \{x \in (0, 1] \mid \phi_\lambda(x) \le t\}$. -/
def pdPseudoInv (lam t : ℝ) : ℝ :=
  if -1 < lam then archimedeanPseudoInv (pdGen lam) t
  else sInf {x ∈ Set.Ioc (0 : ℝ) 1 | pdGen lam x ≤ t}

/-- Definitional unfolding of `pdPseudoInv`. -/
theorem pdPseudoInv_def (lam t : ℝ) :
    pdPseudoInv lam t =
      if -1 < lam then archimedeanPseudoInv (pdGen lam) t
      else sInf {x ∈ Set.Ioc (0 : ℝ) 1 | pdGen lam x ≤ t} := (rfl)

/-- For $\lambda > -1$, `pdGen lam` is a finite Archimedean generator on $[0, 1]$. -/
theorem isFiniteArchimedeanGenerator_pdGen {lam : ℝ} (hlam : -1 < lam) :
    IsFiniteArchimedeanGenerator (pdGen lam) :=
  isFiniteArchimedeanGenerator_iff.mpr
    ⟨isFiniteArchimedeanPreGenerator_iff.mpr
      ⟨pdGen_one lam, (continuousOn_pdGen_Ici hlam).mono Icc_subset_Ici_self,
        strictAntiOn_pdGen_Icc hlam⟩,
      (convexOn_pdGen_Ici hlam).subset Icc_subset_Ici_self (convex_Icc 0 1)⟩

private theorem pdPseudoInv_of_lt {lam : ℝ} (hlam : -1 < lam) (t : ℝ) :
    pdPseudoInv lam t = archimedeanPseudoInv (pdGen lam) t := by
  simp [pdPseudoInv_def, hlam]

private theorem pdPseudoInv_of_le {lam : ℝ} (hlam : lam ≤ -1) (t : ℝ) :
    pdPseudoInv lam t = sInf {x ∈ Set.Ioc (0 : ℝ) 1 | pdGen lam x ≤ t} := by
  simp [pdPseudoInv_def, not_lt.mpr hlam]

private theorem pdSublevel_bddBelow (lam t : ℝ) :
    BddBelow {x ∈ Set.Ioc (0 : ℝ) 1 | pdGen lam x ≤ t} :=
  ⟨0, fun _ hx ↦ hx.1.1.le⟩

private theorem pdSublevel_nonempty {lam t : ℝ} (ht : 0 ≤ t) :
    Set.Nonempty {x ∈ Set.Ioc (0 : ℝ) 1 | pdGen lam x ≤ t} :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, by simpa using ht⟩

private theorem pdPseudoInv_eq_of_pdGen_eq_of_le {lam x t : ℝ} (hlam : lam ≤ -1)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hfx : pdGen lam x = t) : pdPseudoInv lam t = x := by
  rw [pdPseudoInv_of_le hlam]
  refine le_antisymm (csInf_le (pdSublevel_bddBelow lam t) ⟨hx, hfx.le⟩)
    (le_csInf ⟨x, hx, hfx.le⟩ fun y ⟨hy, hyt⟩ ↦ ?_)
  exact (strictAntiOn_pdGen_Ioc lam).le_iff_ge hy hx |>.mp (hyt.trans_eq hfx.symm)

private theorem exists_pdGen_eq_of_le {lam t : ℝ} (hlam : lam ≤ -1) (ht : 0 ≤ t) :
    ∃ x ∈ Set.Ioc (0 : ℝ) 1, pdGen lam x = t := by
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), t ≤ pdGen lam y :=
    (tendsto_atTop.mp (tendsto_pdGen_nhdsGT_zero_of_le hlam)) t
  have hne : (𝓝[>] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  obtain ⟨a, ha_le, ha_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hsub : Set.Icc a 1 ⊆ Set.Ioc 0 1 := fun y hy ↦ ⟨ha_mem.1.trans_le hy.1, hy.2⟩
  have hcont : ContinuousOn (pdGen lam) (Set.Icc a 1) :=
    (continuousOn_pdGen_Ioi lam).mono (hsub.trans Ioc_subset_Ioi_self)
  have hmem : t ∈ Set.Icc (pdGen lam 1) (pdGen lam a) := ⟨by simpa using ht, ha_le⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' ha_mem.2.le hcont hmem
  exact ⟨x, hsub hx_mem, hx_eq⟩

/-- Boundary evaluation $\phi_\lambda^{[-1]}(0) = 1$ for all $\lambda \in \mathbb{R}$. -/
@[simp] theorem pdPseudoInv_zero_arg (lam : ℝ) : pdPseudoInv lam 0 = 1 := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdPseudoInv_of_lt hlam]
    exact archimedeanPseudoInv_zero
      (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator
  · exact pdPseudoInv_eq_of_pdGen_eq_of_le hlam ⟨zero_lt_one, le_rfl⟩ (pdGen_one lam)

/-- Range bound $\phi_\lambda^{[-1]}(t) \in [0, 1]$ for all $t \ge 0$. -/
theorem pdPseudoInv_mem_Icc {lam t : ℝ} (ht : 0 ≤ t) : pdPseudoInv lam t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdPseudoInv_of_lt hlam]
    exact archimedeanPseudoInv_mem_Icc
      (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator ht
  · obtain ⟨x, hx_mem, hx_eq⟩ := exists_pdGen_eq_of_le hlam ht
    rw [pdPseudoInv_eq_of_pdGen_eq_of_le hlam hx_mem hx_eq]
    exact ⟨hx_mem.1.le, hx_mem.2⟩

/-- Strict positivity bound $\phi_\lambda^{[-1]}(t) \in (0, 1]$ when
$0 \le t < \phi_\lambda(0)$. -/
theorem pdPseudoInv_mem_Ioc {lam t : ℝ} (ht : 0 ≤ t) (hlt : (t : EReal) < pdGenZero lam) :
    pdPseudoInv lam t ∈ Set.Ioc (0 : ℝ) 1 := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff] at hlt
    have hpre := (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator
    have hmem := archimedeanPseudoInv_mem_Icc hpre ht
    rw [pdPseudoInv_of_lt hlam]
    refine ⟨lt_of_le_of_ne hmem.1 (Ne.symm fun h0 ↦ ?_), hmem.2⟩
    have hval := congrArg (pdGen lam) h0
    rw [apply_archimedeanPseudoInv hpre ht, pdGen_zero_eq hlam, min_eq_left hlt.le] at hval
    linarith
  · obtain ⟨x, hx_mem, hx_eq⟩ := exists_pdGen_eq_of_le hlam ht
    rwa [pdPseudoInv_eq_of_pdGen_eq_of_le hlam hx_mem hx_eq]

/-- Right-inversion $\phi_\lambda(\phi_\lambda^{[-1]}(t)) = t$ for all $0 \le t < \phi_\lambda(0)$.
-/
theorem pdGen_pdPseudoInv {lam t : ℝ} (ht : 0 ≤ t) (hlt : (t : EReal) < pdGenZero lam) :
    pdGen lam (pdPseudoInv lam t) = t := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff] at hlt
    have hpre := (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator
    rw [pdPseudoInv_of_lt hlam, apply_archimedeanPseudoInv hpre ht, pdGen_zero_eq hlam,
      min_eq_left hlt.le]
  · obtain ⟨x, hx_mem, hx_eq⟩ := exists_pdGen_eq_of_le hlam ht
    rwa [pdPseudoInv_eq_of_pdGen_eq_of_le hlam hx_mem hx_eq]

/-- Left-inversion $\phi_\lambda^{[-1]}(\phi_\lambda(x)) = x$ for all $x \in (0, 1]$ and
$\lambda \in \mathbb{R}$. -/
theorem pdPseudoInv_pdGen {lam x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    pdPseudoInv lam (pdGen lam x) = x := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdPseudoInv_of_lt hlam]
    exact archimedeanPseudoInv_apply_self
      (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator ⟨hx.1.le, hx.2⟩
  · exact pdPseudoInv_eq_of_pdGen_eq_of_le hlam hx rfl

/-- Left-inversion $\phi_\lambda^{[-1]}(\phi_\lambda(x)) = x$ on $[0, 1]$ when $\lambda > -1$. -/
theorem pdPseudoInv_pdGen_of_lt {lam : ℝ} (hlam : -1 < lam) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pdPseudoInv lam (pdGen lam x) = x := by
  rw [pdPseudoInv_of_lt hlam]
  exact archimedeanPseudoInv_apply_self
    (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator hx

/-- Truncation vanishing $\phi_\lambda^{[-1]}(t) = 0$ for $t \ge 1 / (\lambda + 1)$ when
$\lambda > -1$. -/
theorem pdPseudoInv_eq_zero_of_ge {lam : ℝ} (hlam : -1 < lam) {t : ℝ} (ht : 1 / (lam + 1) ≤ t) :
    pdPseudoInv lam t = 0 := by
  rw [pdPseudoInv_of_lt hlam]
  refine archimedeanPseudoInv_eq_zero_of_ge
    (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator ?_
  rwa [pdGen_zero_eq hlam]

/-- Antitonicity of `pdPseudoInv lam` on $[0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem antitoneOn_pdPseudoInv (lam : ℝ) : AntitoneOn (pdPseudoInv lam) (Set.Ici 0) := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · intro t₁ ht₁ t₂ ht₂ hle
    rw [pdPseudoInv_of_lt hlam, pdPseudoInv_of_lt hlam]
    exact antitoneOn_archimedeanPseudoInv
      (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator ht₁ ht₂ hle
  · intro t₁ ht₁ t₂ ht₂ hle
    rw [pdPseudoInv_of_le hlam, pdPseudoInv_of_le hlam]
    exact csInf_le_csInf (pdSublevel_bddBelow lam t₂) (pdSublevel_nonempty ht₁)
      fun x ⟨hx, hxt₁⟩ ↦ ⟨hx, hxt₁.trans hle⟩

/-- Strict decrease of `pdPseudoInv lam` on $\{t \ge 0 \mid t \le \phi_\lambda(0)\}$ for all
$\lambda \in \mathbb{R}$. -/
theorem strictAntiOn_pdPseudoInv (lam : ℝ) :
    StrictAntiOn (pdPseudoInv lam) {t : ℝ | 0 ≤ t ∧ (t : EReal) ≤ pdGenZero lam} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rcases lt_or_ge (-1) lam with hlam | hlam
  · have ht₁' : t₁ ∈ Set.Icc 0 (pdGen lam 0) := by
      refine ⟨ht₁.1, ?_⟩
      have hle := ht₁.2
      rw [pdGenZero_of_lt hlam, EReal.coe_le_coe_iff, ← pdGen_zero_eq hlam] at hle
      exact hle
    have ht₂' : t₂ ∈ Set.Icc 0 (pdGen lam 0) := by
      refine ⟨ht₂.1, ?_⟩
      have hle := ht₂.2
      rw [pdGenZero_of_lt hlam, EReal.coe_le_coe_iff, ← pdGen_zero_eq hlam] at hle
      exact hle
    rw [pdPseudoInv_of_lt hlam, pdPseudoInv_of_lt hlam]
    exact strictAntiOn_archimedeanPseudoInv
      (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator ht₁' ht₂' hlt
  · have h1 : (t₁ : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
    have h2 : (t₂ : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
    have hm₁ := pdPseudoInv_mem_Ioc ht₁.1 h1
    have hm₂ := pdPseudoInv_mem_Ioc ht₂.1 h2
    by_contra hge
    push Not at hge
    have hanti := (strictAntiOn_pdGen_Ioc lam).antitoneOn hm₁ hm₂ hge
    rw [pdGen_pdPseudoInv ht₁.1 h1, pdGen_pdPseudoInv ht₂.1 h2] at hanti
    linarith

/-- Strict decrease of `pdPseudoInv lam` on $[0, 1 / (\lambda + 1)]$ when $\lambda > -1$. -/
theorem strictAntiOn_pdPseudoInv_Icc {lam : ℝ} (hlam : -1 < lam) :
    StrictAntiOn (pdPseudoInv lam) (Set.Icc 0 (1 / (lam + 1))) := by
  refine (strictAntiOn_pdPseudoInv lam).mono fun t ht ↦ ⟨ht.1, ?_⟩
  rw [pdGenZero_of_lt hlam, EReal.coe_le_coe_iff]
  exact ht.2

/-- Strict decrease of `pdPseudoInv lam` on $[0, \infty)$ when $\lambda \le -1$. -/
theorem strictAntiOn_pdPseudoInv_Ici {lam : ℝ} (hlam : lam ≤ -1) :
    StrictAntiOn (pdPseudoInv lam) (Set.Ici 0) := by
  refine (strictAntiOn_pdPseudoInv lam).mono fun t ht ↦ ⟨ht, ?_⟩
  rw [pdGenZero_of_le hlam]
  exact le_top

private def pdOrderIso {lam : ℝ} (hlam : lam ≤ -1) :
    Set.Ioc (0 : ℝ) 1 ≃o (Set.Ici (0 : ℝ))ᵒᵈ where
  toFun x := OrderDual.toDual ⟨pdGen lam x.1, pdGen_nonneg lam x.2.1⟩
  invFun t := ⟨pdPseudoInv lam t.ofDual.1,
    pdPseudoInv_mem_Ioc t.ofDual.2 (by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _)⟩
  left_inv x := Subtype.ext (pdPseudoInv_pdGen x.2)
  right_inv t := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (pdGen_pdPseudoInv t.ofDual.2
      (by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _))
  map_rel_iff' {x y} := by
    change pdGen lam y.1 ≤ pdGen lam x.1 ↔ x.1 ≤ y.1
    exact (strictAntiOn_pdGen_Ioc lam).le_iff_ge y.2 x.2

/-- Continuity of `pdPseudoInv lam` on $[0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem continuousOn_pdPseudoInv (lam : ℝ) : ContinuousOn (pdPseudoInv lam) (Set.Ici 0) := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [show pdPseudoInv lam = archimedeanPseudoInv (pdGen lam) from
      funext (pdPseudoInv_of_lt hlam)]
    exact continuousOn_archimedeanPseudoInv
      (isFiniteArchimedeanGenerator_pdGen hlam).isFiniteArchimedeanPreGenerator
  · rw [continuousOn_iff_continuous_domRestrict]
    have hto : Continuous (OrderDual.toDual : Set.Ici (0 : ℝ) → (Set.Ici (0 : ℝ))ᵒᵈ) :=
      continuous_id
    exact continuous_subtype_val.comp ((pdOrderIso hlam).toHomeomorph.symm.continuous.comp hto)

/-- Decay $\lim_{t \to \infty} \phi_\lambda^{[-1]}(t) = 0$ for all $\lambda \in \mathbb{R}$. -/
theorem tendsto_pdPseudoInv_atTop (lam : ℝ) : Tendsto (pdPseudoInv lam) atTop (𝓝 0) := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 / (lam + 1))] with t ht
    exact (pdPseudoInv_eq_zero_of_ge hlam ht).symm
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδ_pos, min_le_right _ _⟩
    have hT_nn : 0 ≤ pdGen lam δ := pdGen_nonneg lam hδ_pos
    refine ⟨pdGen lam δ, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := hT_nn.trans ht
    have hpos : 0 < pdPseudoInv lam t :=
      (pdPseudoInv_mem_Ioc ht_nn (by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _)).1
    have hle : pdPseudoInv lam t ≤ δ := by
      calc pdPseudoInv lam t ≤ pdPseudoInv lam (pdGen lam δ) :=
            antitoneOn_pdPseudoInv lam hT_nn ht_nn ht
        _ = δ := pdPseudoInv_pdGen hδ_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- For $\lambda \le -1$, `pdPseudoInv lam` is a strict Laplace-type generator on $[0, \infty)$. -/
theorem isStrictLaplaceGenerator_pdPseudoInv {lam : ℝ} (hlam : lam ≤ -1) :
    IsStrictLaplaceGenerator (pdPseudoInv lam) := by
  rw [isStrictLaplaceGenerator_iff]
  refine ⟨pdPseudoInv_zero_arg lam, tendsto_pdPseudoInv_atTop lam, continuousOn_pdPseudoInv lam,
    ?_, ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hlt
    exact strictAntiOn_pdPseudoInv lam
      ⟨ht₁, by rw [pdGenZero_of_le hlam]; exact le_top⟩
      ⟨ht₂, by rw [pdGenZero_of_le hlam]; exact le_top⟩ hlt
  · simp only [smul_eq_mul]
    have htop1 : (t₁ : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
    have htop2 : (t₂ : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
    have hx₁ := pdPseudoInv_mem_Ioc ht₁ htop1
    have hx₂ := pdPseudoInv_mem_Ioc ht₂ htop2
    have hcomb_pos : 0 < a * pdPseudoInv lam t₁ + b * pdPseudoInv lam t₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hx₂.1]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx₁.1) (mul_nonneg hb hx₂.1.le)
    have hcomb_le : a * pdPseudoInv lam t₁ + b * pdPseudoInv lam t₂ ≤ 1 := by
      calc a * pdPseudoInv lam t₁ + b * pdPseudoInv lam t₂
          ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁.2 ha) (mul_le_mul_of_nonneg_left hx₂.2 hb)
        _ = 1 := by linarith
    have hconv : pdGen lam (a * pdPseudoInv lam t₁ + b * pdPseudoInv lam t₂) ≤ a * t₁ + b * t₂ := by
      have hc := (convexOn_pdGen_Ioi lam).2 hx₁.1 hx₂.1 ha hb hab
      simp only [smul_eq_mul, pdGen_pdPseudoInv ht₁ htop1, pdGen_pdPseudoInv ht₂ htop2] at hc
      exact hc
    have hanti := antitoneOn_pdPseudoInv lam (pdGen_nonneg lam hcomb_pos)
      (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)) hconv
    rwa [pdPseudoInv_pdGen ⟨hcomb_pos, hcomb_le⟩] at hanti

/-- Closed form of the pseudoinverse at $\lambda = -1$:
$\phi_{-1}^{-1}(t) = -W_0(-\exp(-(t + 1)))$ for $t \ge 0$. -/
theorem pdPseudoInv_neg_one {t : ℝ} (ht : 0 ≤ t) :
    pdPseudoInv (-1) t = -Real.lambertW (-Real.exp (-(t + 1))) := by
  set z : ℝ := -Real.exp (-(t + 1))
  have hz_ge : -Real.exp (-1) ≤ z := by
    have hexp : Real.exp (-(t + 1)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hz_neg : z < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  have hW_neg : Real.lambertW z < 0 := by
    by_contra hge
    push Not at hge
    have hz_nn : 0 ≤ z := (Real.lambertW_nonneg_iff hz_ge).mp hge
    linarith
  have hx_mem : -Real.lambertW z ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨neg_pos.mpr hW_neg, by linarith [Real.lambertW_ge_neg_one hz_ge]⟩
  have hmul : (-Real.lambertW z) * Real.exp (Real.lambertW z) = Real.exp (-(t + 1)) := by
    have hw : Real.lambertW z * Real.exp (Real.lambertW z) = z := Real.lambertW_mul_exp hz_ge
    calc (-Real.lambertW z) * Real.exp (Real.lambertW z)
        = -(Real.lambertW z * Real.exp (Real.lambertW z)) := by ring
      _ = -z := by rw [hw]
      _ = Real.exp (-(t + 1)) := neg_neg _
  have hlog : Real.log (-Real.lambertW z) + Real.lambertW z = -(t + 1) := by
    calc Real.log (-Real.lambertW z) + Real.lambertW z
        = Real.log (-Real.lambertW z) + Real.log (Real.exp (Real.lambertW z)) := by
            rw [Real.log_exp]
      _ = Real.log ((-Real.lambertW z) * Real.exp (Real.lambertW z)) :=
            (Real.log_mul hx_mem.1.ne' (Real.exp_ne_zero _)).symm
      _ = Real.log (Real.exp (-(t + 1))) := by rw [hmul]
      _ = -(t + 1) := Real.log_exp _
  have hgen : pdGen (-1) (-Real.lambertW z) = t := by
    rw [pdGen_neg_one_param]
    linarith
  exact pdPseudoInv_eq_of_pdGen_eq_of_le le_rfl hx_mem hgen

/-- Closed form of the pseudoinverse at $\lambda = 0$:
$\phi_0^{[-1]}(t) = \exp(W_{-1}((t - 1)/e) + 1)$ for $0 \le t < 1$, and $0$ for $t \ge 1$. -/
theorem pdPseudoInv_zero {t : ℝ} (ht : 0 ≤ t) :
    pdPseudoInv 0 t =
      if t < 1 then Real.exp (Real.lambertWLower ((t - 1) / Real.exp 1) + 1) else 0 := by
  have hlt0 : (-1 : ℝ) < 0 := by norm_num
  split_ifs with hlt
  · set z : ℝ := (t - 1) / Real.exp 1
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hz_mem : z ∈ Set.Ico (-Real.exp (-1)) 0 := by
      refine ⟨?_, div_neg_of_neg_of_pos (by linarith) he_pos⟩
      have hneg1 : -1 ≤ t - 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right hneg1 he_pos.le
      rwa [neg_div, one_div, ← Real.exp_neg] at hdiv
    set w : ℝ := Real.lambertWLower z
    have hw_le : w ≤ -1 := Real.lambertWLower_le_neg_one hz_mem
    have hx_mem : Real.exp (w + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hmul : w * Real.exp w = z := Real.lambertWLower_mul_exp hz_mem
    have hgen : pdGen 0 (Real.exp (w + 1)) = t := by
      rw [pdGen_zero_param, Real.log_exp]
      have hexp_split : Real.exp (w + 1) = Real.exp w * Real.exp 1 := Real.exp_add w 1
      calc 1 - Real.exp (w + 1) + Real.exp (w + 1) * (w + 1)
          = 1 + (w * Real.exp w) * Real.exp 1 := by rw [hexp_split]; ring
        _ = 1 + ((t - 1) / Real.exp 1) * Real.exp 1 := by rw [hmul]
        _ = t := by rw [div_mul_cancel₀ _ he_pos.ne']; ring
    calc pdPseudoInv 0 t
        = pdPseudoInv 0 (pdGen 0 (Real.exp (w + 1))) := by rw [hgen]
      _ = Real.exp (w + 1) := pdPseudoInv_pdGen_of_lt hlt0 hx_mem
  · push Not at hlt
    exact pdPseudoInv_eq_zero_of_ge hlt0 (by simpa using hlt)

/-- The pseudopolynomial function $P_\lambda(t, x) = x^{\lambda + 1} - (\lambda + 1)x + \lambda -
\lambda(\lambda + 1)t$ whose root in $[0, 1]$ determines $\phi_\lambda^{-1}(t)$ for
$\lambda \notin \{-1, 0\}$. -/
def pdPseudoPoly (lam t x : ℝ) : ℝ :=
  x ^ (lam + 1) - (lam + 1) * x + lam - lam * (lam + 1) * t

/-- Definitional unfolding of `pdPseudoPoly`. -/
theorem pdPseudoPoly_def (lam t x : ℝ) :
    pdPseudoPoly lam t x = x ^ (lam + 1) - (lam + 1) * x + lam - lam * (lam + 1) * t := (rfl)

private theorem pdPseudoPoly_eq_mul {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1) (t x : ℝ) :
    pdPseudoPoly lam t x = lam * (lam + 1) * (pdGen lam x - t) := by
  have h1' : lam + 1 ≠ 0 := by intro heq; apply h1; linarith
  rw [pdPseudoPoly_def, pdGen_of_ne h0 h1]
  field_simp [h0, h1']
  ring

private theorem pdPseudoPoly_zero_eq {lam : ℝ} (h1 : lam ≠ -1) (t : ℝ) :
    pdPseudoPoly lam t 0 = lam * (1 - (lam + 1) * t) := by
  have h1' : lam + 1 ≠ 0 := by intro heq; apply h1; linarith
  rw [pdPseudoPoly_def, Real.zero_rpow h1']
  ring

/-- Extended root characterization on $0 \le t \le \phi_\lambda(0)$: for $\lambda \notin \{-1, 0\}$
and $0 \le t \le \phi_\lambda(0)$, `pdPseudoInv lam t` solves `pdPseudoPoly lam t x = 0`. -/
theorem pdPseudoPoly_pdPseudoInv_eq_zero_of_le {lam t : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (ht : 0 ≤ t) (hle : (t : EReal) ≤ pdGenZero lam) :
    pdPseudoPoly lam t (pdPseudoInv lam t) = 0 := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hlt_neg1 : -1 < lam := by
      by_contra hle_neg1
      push Not at hle_neg1
      rw [pdGenZero_of_le hle_neg1] at heq
      exact EReal.coe_ne_top t heq
    rw [pdGenZero_of_lt hlt_neg1, EReal.coe_eq_coe_iff] at heq
    rw [pdPseudoInv_eq_zero_of_ge hlt_neg1 heq.ge, pdPseudoPoly_zero_eq h1, heq]
    have h1' : lam + 1 ≠ 0 := by linarith
    rw [mul_one_div_cancel h1', sub_self, mul_zero]
  · rw [pdPseudoPoly_eq_mul h0 h1 t, pdGen_pdPseudoInv ht hlt, sub_self, mul_zero]

/-- Root property on $0 \le t < \phi_\lambda(0)$: for $\lambda \notin \{-1, 0\}$ and
$0 \le t < \phi_\lambda(0)$, `pdPseudoInv lam t` solves `pdPseudoPoly lam t x = 0`. -/
theorem pdPseudoPoly_pdPseudoInv_eq_zero {lam t : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (ht : 0 ≤ t) (hlt : (t : EReal) < pdGenZero lam) :
    pdPseudoPoly lam t (pdPseudoInv lam t) = 0 :=
  pdPseudoPoly_pdPseudoInv_eq_zero_of_le h0 h1 ht hlt.le

/-- Extended unique root characterization on $0 \le t \le \phi_\lambda(0)$: for
$\lambda \notin \{-1, 0\}$ and $0 \le t \le \phi_\lambda(0)$, there exists a unique $x \in [0, 1]$
solving `pdPseudoPoly lam t x = 0`. -/
theorem existsUnique_pdPseudoPoly_eq_zero_of_le {lam t : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (ht : 0 ≤ t) (hle : (t : EReal) ≤ pdGenZero lam) :
    ∃! x ∈ Set.Icc (0 : ℝ) 1, pdPseudoPoly lam t x = 0 := by
  refine ⟨pdPseudoInv lam t, ⟨pdPseudoInv_mem_Icc ht,
    pdPseudoPoly_pdPseudoInv_eq_zero_of_le h0 h1 ht hle⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
  have h1' : lam + 1 ≠ 0 := by intro heq; apply h1; linarith
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · rw [pdPseudoPoly_zero_eq h1] at hy_eq
    have hmul1 : (lam + 1) * t = 1 := by
      have hsub : 1 - (lam + 1) * t = 0 := (mul_eq_zero.mp hy_eq).resolve_left h0
      linarith
    have ht_eq : t = 1 / (lam + 1) := eq_one_div_of_mul_eq_one_right hmul1
    have hlt_neg1 : -1 < lam := by
      by_contra hle_neg1
      push Not at hle_neg1
      have hneg : lam + 1 < 0 := lt_of_le_of_ne (by linarith) h1'
      nlinarith
    exact (pdPseudoInv_eq_zero_of_ge hlt_neg1 ht_eq.ge).symm
  · have hprod_ne : lam * (lam + 1) ≠ 0 := mul_ne_zero h0 h1'
    rw [pdPseudoPoly_eq_mul h0 h1 t] at hy_eq
    have hgen_eq : pdGen lam y = t := sub_eq_zero.mp ((mul_eq_zero.mp hy_eq).resolve_left hprod_ne)
    rw [← hgen_eq]
    exact (pdPseudoInv_pdGen ⟨hy_pos, hy.2⟩).symm

/-- Unique root characterization on $0 \le t < \phi_\lambda(0)$: for $\lambda \notin \{-1, 0\}$ and
$0 \le t < \phi_\lambda(0)$, there exists a unique $x \in [0, 1]$ solving
`pdPseudoPoly lam t x = 0`. -/
theorem existsUnique_pdPseudoPoly_eq_zero {lam t : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (ht : 0 ≤ t) (hlt : (t : EReal) < pdGenZero lam) :
    ∃! x ∈ Set.Icc (0 : ℝ) 1, pdPseudoPoly lam t x = 0 :=
  existsUnique_pdPseudoPoly_eq_zero_of_le h0 h1 ht hlt.le

/-- The bundled bivariate **power-divergence copula** $C_\lambda$ on `unitInterval × unitInterval`
for $\lambda \in \mathbb{R}$, constructed as a finite Archimedean copula when $\lambda > -1$ and
as a strict Archimedean copula when $\lambda \le -1$. -/
def pdCopula (lam : ℝ) : Copula :=
  if hlam : -1 < lam then
    Copula.ofFiniteArchimedean (pdGen lam) (isFiniteArchimedeanGenerator_pdGen hlam)
  else
    Copula.ofStrictLaplace (pdPseudoInv lam)
      (isStrictLaplaceGenerator_pdPseudoInv (le_of_not_gt hlam))

/-- Agreement of `pdCopula lam` with `archimedeanOp (pdGen lam)` when $\lambda > -1$. -/
theorem pdCopula_eq_archimedeanOp {lam : ℝ} (hlam : -1 < lam) (u₁ u₂ : unitInterval) :
    pdCopula lam u₁ u₂ = archimedeanOp (pdGen lam) u₁ u₂ := by
  rw [pdCopula, dite_eq_left_of_eq_true (eq_true hlam), Copula.ofFiniteArchimedean_apply]

/-- Agreement of `pdCopula lam` with `Copula.ofStrictLaplace (pdPseudoInv lam)` when
$\lambda \le -1$. -/
theorem pdCopula_eq_ofStrictLaplace {lam : ℝ} (hlam : lam ≤ -1) :
    pdCopula lam =
      Copula.ofStrictLaplace (pdPseudoInv lam) (isStrictLaplaceGenerator_pdPseudoInv hlam) := by
  rw [pdCopula, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hlam))]

/-- Pointwise evaluation of `pdCopula lam` on `(u₁, u₂) : unitInterval × unitInterval`. -/
theorem pdCopula_apply (lam : ℝ) (u₁ u₂ : unitInterval) :
    pdCopula lam u₁ u₂ =
      if (u₁ : ℝ) = 0 ∨ (u₂ : ℝ) = 0 then 0 else pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂) := by
  split_ifs with hzero
  · rcases hzero with hu₁ | hu₂
    · have hu₁' : u₁ = 0 := Subtype.ext hu₁
      subst hu₁'; simp
    · have hu₂' : u₂ = 0 := Subtype.ext hu₂
      subst hu₂'; simp
  · push Not at hzero
    have hu₁ : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 (Ne.symm hzero.1)
    have hu₂ : 0 < (u₂ : ℝ) := lt_of_le_of_ne u₂.2.1 (Ne.symm hzero.2)
    rcases lt_or_ge (-1) lam with hlam | hlam
    · rw [pdCopula_eq_archimedeanOp hlam, archimedeanOp_def, pdPseudoInv_of_lt hlam]
    · have hnot : ¬ (-1 < lam) := not_lt.mpr hlam
      have hstrict := isStrictLaplaceGenerator_pdPseudoInv hlam
      rw [pdCopula, dite_eq_right_of_eq_false (eq_false hnot),
        Copula.ofStrictLaplace_apply_of_pos _ hu₁ hu₂]
      have hinv₁ : strictLaplaceInv (pdPseudoInv lam) u₁ = pdGen lam u₁ := by
        have h1 := strictLaplaceInv_apply_self hstrict (pdGen_nonneg lam hu₁)
        rwa [pdPseudoInv_pdGen ⟨hu₁, u₁.2.2⟩] at h1
      have hinv₂ : strictLaplaceInv (pdPseudoInv lam) u₂ = pdGen lam u₂ := by
        have h2 := strictLaplaceInv_apply_self hstrict (pdGen_nonneg lam hu₂)
        rwa [pdPseudoInv_pdGen ⟨hu₂, u₂.2.2⟩] at h2
      rw [hinv₁, hinv₂]

/-- Interior evaluation `pdCopula lam u₁ u₂ = pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂)`
for $u_1, u_2 \in (0, 1]$ and all $\lambda \in \mathbb{R}$. -/
theorem pdCopula_apply_of_pos (lam : ℝ) {u₁ u₂ : unitInterval}
    (hu₁ : 0 < (u₁ : ℝ)) (hu₂ : 0 < (u₂ : ℝ)) :
    pdCopula lam u₁ u₂ = pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂) := by
  rw [pdCopula_apply]
  split_ifs with h0
  · exact absurd h0 (not_or.mpr ⟨hu₁.ne', hu₂.ne'⟩)
  · rfl

/-- Unconditional formula `pdCopula lam u₁ u₂ = pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂)`
on $[0, 1]^2$ when $\lambda > -1$. -/
theorem pdCopula_apply_of_lt {lam : ℝ} (hlam : -1 < lam) (u₁ u₂ : unitInterval) :
    pdCopula lam u₁ u₂ = pdPseudoInv lam (pdGen lam u₁ + pdGen lam u₂) := by
  rw [pdCopula_eq_archimedeanOp hlam, archimedeanOp_def, pdPseudoInv_of_lt hlam]

/-- Closed-form evaluation of `pdCopula (-1)` via `Real.lambertW`:
$C_{-1}(u_1, u_2) = -W_0(-u_1 u_2 \exp(1 - (u_1 + u_2)))$. -/
theorem pdCopula_neg_one (u₁ u₂ : unitInterval) :
    pdCopula (-1) u₁ u₂ = -Real.lambertW (-(u₁ : ℝ) * u₂ * Real.exp (1 - (u₁ + u₂))) := by
  rw [pdCopula_apply]
  split_ifs with hzero
  · rcases hzero with hzero_u | hzero_u <;> simp [hzero_u]
  · push Not at hzero
    have hu₁ : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 (Ne.symm hzero.1)
    have hu₂ : 0 < (u₂ : ℝ) := lt_of_le_of_ne u₂.2.1 (Ne.symm hzero.2)
    have ht_nn : 0 ≤ pdGen (-1) u₁ + pdGen (-1) u₂ :=
      add_nonneg (pdGen_nonneg (-1) hu₁) (pdGen_nonneg (-1) hu₂)
    rw [pdPseudoInv_neg_one ht_nn]
    congr 2
    have hexp : Real.exp (-(pdGen (-1) u₁ + pdGen (-1) u₂ + 1)) =
        (u₁ : ℝ) * u₂ * Real.exp (1 - (u₁ + u₂)) := by
      rw [pdGen_neg_one_param, pdGen_neg_one_param]
      have harg : -((u₁ : ℝ) - 1 - Real.log u₁ + ((u₂ : ℝ) - 1 - Real.log u₂) + 1) =
          Real.log u₁ + Real.log u₂ + (1 - ((u₁ : ℝ) + u₂)) := by ring
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_log hu₁, Real.exp_log hu₂]
    rw [hexp]
    ring

/-- Closed-form evaluation of `pdCopula 0` via `Real.lambertWLower`:
$C_0(u_1, u_2) = \exp(W_{-1}((T(u_1, u_2) - 1)/e) + 1)$ if $T(u_1, u_2) < 1$ and $0$ otherwise,
where $T(u_1, u_2) = 2 - u_1(1 - \ln u_1) - u_2(1 - \ln u_2)$. -/
theorem pdCopula_zero (u₁ u₂ : unitInterval) :
    let T := 2 - (u₁ : ℝ) * (1 - Real.log u₁) - (u₂ : ℝ) * (1 - Real.log u₂)
    pdCopula 0 u₁ u₂ =
      if T < 1 then Real.exp (Real.lambertWLower ((T - 1) / Real.exp 1) + 1) else 0 := by
  intro T
  have hlt0 : (-1 : ℝ) < 0 := by norm_num
  have hT_eq : pdGen 0 u₁ + pdGen 0 u₂ = T := by
    rw [pdGen_zero_param, pdGen_zero_param]
    dsimp [T]
    ring
  have hT_nn : 0 ≤ T := by
    rw [← hT_eq]
    exact add_nonneg (pdGen_nonneg_of_lt hlt0 u₁.2.1) (pdGen_nonneg_of_lt hlt0 u₂.2.1)
  rw [pdCopula_eq_archimedeanOp hlt0, archimedeanOp_def, ← pdPseudoInv_of_lt hlt0, hT_eq]
  exact pdPseudoInv_zero hT_nn

/-! ### 3. Evaluating the Power-Divergence Copula -/

/-- Nonnegativity of `pdGen lam u₁ + pdGen lam u₂` whenever `¬ (lam ≤ -1 ∧ (u₁ = 0 ∨ u₂ = 0))`. -/
theorem pdGen_add_nonneg_of_not_bd {lam : ℝ} {u₁ u₂ : unitInterval}
    (hbd : ¬ (lam ≤ -1 ∧ ((u₁ : ℝ) = 0 ∨ (u₂ : ℝ) = 0))) :
    0 ≤ pdGen lam u₁ + pdGen lam u₂ := by
  push Not at hbd
  rcases lt_or_ge (-1) lam with hlt | hle1
  · exact add_nonneg (pdGen_nonneg_of_lt hlt u₁.2.1) (pdGen_nonneg_of_lt hlt u₂.2.1)
  · obtain ⟨hu₁, hu₂⟩ := hbd hle1
    exact add_nonneg
      (pdGen_nonneg lam (lt_of_le_of_ne u₁.2.1 (Ne.symm hu₁)))
      (pdGen_nonneg lam (lt_of_le_of_ne u₂.2.1 (Ne.symm hu₂)))

/-- Branch-dispatch evaluation procedure for the bivariate power-divergence copula
$C_\lambda(u_1, u_2)$: handles the boundary $u_1 = 0 \lor u_2 = 0$ when $\lambda \le -1$
($\phi_\lambda(0) = \infty$), and otherwise forms $t = \phi_\lambda(u_1) + \phi_\lambda(u_2)$,
returning $0$ if $t > \phi_\lambda(0)$, the closed-form Lambert $W$ expressions for
$\lambda \in \{-1, 0\}$, and the unique root in $[0, 1]$ of $P_\lambda(t, x) = 0$ for
$\lambda \notin \{-1, 0\}$. -/
def computePDCopula (lam : ℝ) (u₁ u₂ : unitInterval) : ℝ :=
  if hbd : lam ≤ -1 ∧ ((u₁ : ℝ) = 0 ∨ (u₂ : ℝ) = 0) then 0
  else
    let t := pdGen lam u₁ + pdGen lam u₂
    if hle : (t : EReal) ≤ pdGenZero lam then
      if hneg1 : lam = -1 then
        -Real.lambertW (-(u₁ : ℝ) * u₂ * Real.exp (1 - (u₁ + u₂)))
      else if hzero : lam = 0 then
        let T := 2 - (u₁ : ℝ) * (1 - Real.log u₁) - (u₂ : ℝ) * (1 - Real.log u₂)
        if T < 1 then Real.exp (Real.lambertWLower ((T - 1) / Real.exp 1) + 1) else 0
      else
        Classical.choose
          (existsUnique_pdPseudoPoly_eq_zero_of_le hzero hneg1
            (pdGen_add_nonneg_of_not_bd hbd) hle).exists
    else 0

/-- Definitional unfolding of `computePDCopula`. -/
theorem computePDCopula_def (lam : ℝ) (u₁ u₂ : unitInterval) :
    computePDCopula lam u₁ u₂ =
      if hbd : lam ≤ -1 ∧ ((u₁ : ℝ) = 0 ∨ (u₂ : ℝ) = 0) then 0
      else
        let t := pdGen lam u₁ + pdGen lam u₂
        if hle : (t : EReal) ≤ pdGenZero lam then
          if hneg1 : lam = -1 then
            -Real.lambertW (-(u₁ : ℝ) * u₂ * Real.exp (1 - (u₁ + u₂)))
          else if hzero : lam = 0 then
            let T := 2 - (u₁ : ℝ) * (1 - Real.log u₁) - (u₂ : ℝ) * (1 - Real.log u₂)
            if T < 1 then Real.exp (Real.lambertWLower ((T - 1) / Real.exp 1) + 1) else 0
          else
            Classical.choose
              (existsUnique_pdPseudoPoly_eq_zero_of_le hzero hneg1
                (pdGen_add_nonneg_of_not_bd hbd) hle).exists
        else 0 := (rfl)

/-- Pointwise agreement `computePDCopula lam u₁ u₂ = pdCopula lam u₁ u₂` for all
$\lambda \in \mathbb{R}$ and $u_1, u_2 \in [0, 1]$. -/
theorem computePDCopula_eq_pdCopula (lam : ℝ) (u₁ u₂ : unitInterval) :
    computePDCopula lam u₁ u₂ = pdCopula lam u₁ u₂ := by
  rw [computePDCopula_def]
  by_cases hbd : lam ≤ -1 ∧ ((u₁ : ℝ) = 0 ∨ (u₂ : ℝ) = 0)
  · rw [dite_eq_left_of_eq_true (eq_true hbd), pdCopula_apply]
    split_ifs with h0
    · rfl
    · exact absurd hbd.2 h0
  · rw [dite_eq_right_of_eq_false (eq_false hbd)]
    set t := pdGen lam u₁ + pdGen lam u₂
    by_cases hle : (t : EReal) ≤ pdGenZero lam
    · rw [dite_eq_left_of_eq_true (eq_true hle)]
      by_cases hneg1 : lam = -1
      · rw [dite_eq_left_of_eq_true (eq_true hneg1)]
        subst hneg1
        exact (pdCopula_neg_one u₁ u₂).symm
      · rw [dite_eq_right_of_eq_false (eq_false hneg1)]
        by_cases hzero : lam = 0
        · rw [dite_eq_left_of_eq_true (eq_true hzero)]
          subst hzero
          exact (pdCopula_zero u₁ u₂).symm
        · rw [dite_eq_right_of_eq_false (eq_false hzero)]
          have ht : 0 ≤ t := pdGen_add_nonneg_of_not_bd hbd
          have huniq := existsUnique_pdPseudoPoly_eq_zero_of_le hzero hneg1 ht hle
          have hspec := Classical.choose_spec huniq.exists
          have hroot : Classical.choose huniq.exists = pdPseudoInv lam t :=
            huniq.unique hspec ⟨pdPseudoInv_mem_Icc ht,
              pdPseudoPoly_pdPseudoInv_eq_zero_of_le hzero hneg1 ht hle⟩
          rw [hroot, pdCopula_apply]
          split_ifs with hzero_u
          · push Not at hbd
            have hlt_neg1 : -1 < lam := by
              by_contra hle1
              push Not at hle1
              obtain ⟨hu₁, hu₂⟩ := hbd hle1
              rcases hzero_u with h | h <;> contradiction
            have hge_one_div : 1 / (lam + 1) ≤ t := by
              rcases hzero_u with hu₁ | hu₂
              · have hu₁' : u₁ = 0 := Subtype.ext hu₁
                subst hu₁'
                simpa [t, pdGen_zero_eq hlt_neg1] using pdGen_nonneg_of_lt hlt_neg1 u₂.2.1
              · have hu₂' : u₂ = 0 := Subtype.ext hu₂
                subst hu₂'
                simpa [t, pdGen_zero_eq hlt_neg1] using pdGen_nonneg_of_lt hlt_neg1 u₁.2.1
            exact pdPseudoInv_eq_zero_of_ge hlt_neg1 hge_one_div
          · rfl
    · rw [dite_eq_right_of_eq_false (eq_false hle)]
      have hlt_neg1 : -1 < lam := by
        by_contra hle1
        push Not at hle1
        apply hle
        rw [pdGenZero_of_le hle1]
        exact le_top
      have hlt_real : 1 / (lam + 1) < t := by
        by_contra hle_real
        push Not at hle_real
        apply hle
        rw [pdGenZero_of_lt hlt_neg1, EReal.coe_le_coe_iff]
        exact hle_real
      rw [pdCopula_eq_archimedeanOp hlt_neg1, archimedeanOp_def, ← pdPseudoInv_of_lt hlt_neg1]
      exact (pdPseudoInv_eq_zero_of_ge hlt_neg1 hlt_real.le).symm

/-! ### 4. $\phi$-Divergence Copula Instantiations and Cressie–Read $\varphi_\lambda$ Shift -/

private theorem deriv_deriv_pdGen_one (lam : ℝ) : deriv (deriv (pdGen lam)) 1 = 1 := by
  have hev : deriv (pdGen lam) =ᶠ[𝓝 (1 : ℝ)] pdGenDeriv lam := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact deriv_pdGen lam hx
  rw [hev.deriv_eq, deriv_pdGenDeriv lam zero_lt_one, pdGenSecondDeriv_one]

/-- For every $\lambda > -1$, the Cressie–Read power-divergence generator `pdGen lam` satisfies
`IsPhiDivGenerator`. -/
theorem isPhiDivGenerator_pdGen {lam : ℝ} (hlam : -1 < lam) :
    IsPhiDivGenerator (pdGen lam) :=
  isPhiDivGenerator_iff.mpr
    ⟨convexOn_pdGen_Ici hlam, fun _ hx ↦ pdGen_nonneg_of_lt hlam hx, pdGen_one lam,
      by simpa using hasDerivAt_pdGen lam zero_lt_one,
      by rw [deriv_deriv_pdGen_one]; exact zero_lt_one⟩

/-- For every $\lambda \le -1$, `pdGen lam` satisfies `IsExtendedPhiDivGenerator`. -/
theorem isExtendedPhiDivGenerator_pdGen {lam : ℝ} (hlam : lam ≤ -1) :
    IsExtendedPhiDivGenerator (pdGen lam) :=
  isExtendedPhiDivGenerator_iff.mpr
    ⟨convexOn_pdGen_Ioi lam, fun _ hx ↦ pdGen_nonneg lam hx, pdGen_one lam,
      by simpa using hasDerivAt_pdGen lam zero_lt_one,
      by rw [deriv_deriv_pdGen_one]; exact zero_lt_one,
      tendsto_pdGen_nhdsGT_zero_of_le hlam⟩

/-- For $\lambda \le -1$, `pdPseudoInv lam` coincides identically with
`extendedPhiDivInv (pdGen lam)`. -/
theorem pdPseudoInv_eq_extendedPhiDivInv {lam : ℝ} (hlam : lam ≤ -1) :
    pdPseudoInv lam = extendedPhiDivInv (pdGen lam) := by
  ext t
  rw [pdPseudoInv_of_le hlam, extendedPhiDivInv_def]

/-- For every $\lambda > -1$, the bivariate power-divergence copula `pdCopula lam` coincides with
`phiDivCopula (pdGen lam) (isPhiDivGenerator_pdGen hlam)`. -/
theorem pdCopula_eq_phiDivCopula {lam : ℝ} (hlam : -1 < lam) :
    pdCopula lam = phiDivCopula (pdGen lam) (isPhiDivGenerator_pdGen hlam) := by
  ext u₁ u₂
  rw [pdCopula_eq_archimedeanOp hlam, phiDivCopula_apply]

/-- For every $\lambda \le -1$, the bivariate power-divergence copula `pdCopula lam` coincides with
`extendedPhiDivCopula (pdGen lam) (isExtendedPhiDivGenerator_pdGen hlam)`. -/
theorem pdCopula_eq_extendedPhiDivCopula {lam : ℝ} (hlam : lam ≤ -1) :
    pdCopula lam = extendedPhiDivCopula (pdGen lam) (isExtendedPhiDivGenerator_pdGen hlam) := by
  ext u₁ u₂
  rw [pdCopula_eq_ofStrictLaplace hlam, Copula.ofStrictLaplace_apply, extendedPhiDivCopula_apply,
    pdPseudoInv_eq_extendedPhiDivInv hlam]

/-- The unshifted Cressie–Read alternative $\varphi$-divergence generator $\varphi_\lambda(x)$
indexed by $\lambda \in \mathbb{R}$: $\varphi_0(x) = x \ln x$, $\varphi_{-1}(x) = -\ln x$, and
$\varphi_\lambda(x) = (x^{\lambda + 1} - x) / (\lambda(\lambda + 1))$ for
$\lambda \notin \{-1, 0\}$. -/
def cressieReadVarphi (lam x : ℝ) : ℝ :=
  if lam = 0 then x * Real.log x
  else if lam = -1 then -Real.log x
  else (x ^ (lam + 1) - x) / (lam * (lam + 1))

/-- Definitional unfolding of `cressieReadVarphi`. -/
theorem cressieReadVarphi_def (lam x : ℝ) :
    cressieReadVarphi lam x =
      if lam = 0 then x * Real.log x
      else if lam = -1 then -Real.log x
      else (x ^ (lam + 1) - x) / (lam * (lam + 1)) := (rfl)

/-- At $\lambda = 1$, `cressieReadVarphi 1` coincides with `cressieReadVarphiOne`. -/
theorem cressieReadVarphi_one_eq (x : ℝ) :
    cressieReadVarphi 1 x = cressieReadVarphiOne x := by
  rw [cressieReadVarphi_def, cressieReadVarphiOne_apply]
  simp only [one_ne_zero, show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte]
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  ring

/-- Derivative of `cressieReadVarphi lam` at `1`: $\varphi_0'(1) = 1$, $\varphi_{-1}'(1) = -1$,
and $\varphi_\lambda'(1) = 1 / (\lambda + 1)$ for $\lambda \notin \{-1, 0\}$. -/
theorem hasDerivAt_cressieReadVarphi_one (lam : ℝ) :
    HasDerivAt (cressieReadVarphi lam)
      (if lam = 0 then 1 else if lam = -1 then -1 else 1 / (lam + 1)) 1 := by
  by_cases h0 : lam = 0
  · subst h0
    have hfun : cressieReadVarphi 0 = fun y : ℝ ↦ y * Real.log y := by
      ext y; simp [cressieReadVarphi_def]
    rw [hfun, ite_eq_left rfl]
    have hmul := (hasDerivAt_id (1 : ℝ)).mul (Real.hasDerivAt_log one_ne_zero)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)).congr_deriv ?_
    simp
  · by_cases h1 : lam = -1
    · subst h1
      have hfun : cressieReadVarphi (-1) = fun y : ℝ ↦ -Real.log y := by
        ext y; simp [cressieReadVarphi_def]
      rw [hfun, ite_eq_right (by norm_num), ite_eq_left rfl]
      refine ((Real.hasDerivAt_log one_ne_zero).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)).congr_deriv ?_
      norm_num
    · have hfun : cressieReadVarphi lam =
          fun y : ℝ ↦ (y ^ (lam + 1) - y) / (lam * (lam + 1)) := by
        ext y; simp [cressieReadVarphi_def, h0, h1]
      rw [hfun, ite_eq_right h0, ite_eq_right h1]
      have h1' : lam + 1 ≠ 0 := fun h ↦ h1 (by linarith)
      have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (lam + 1)) ((lam + 1) * (1 : ℝ) ^ lam) 1 := by
        simpa [add_sub_cancel_right] using
          (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := lam + 1) (Or.inl one_ne_zero))
      have hd := (hrpow.sub (hasDerivAt_id (1 : ℝ))).div_const (lam * (lam + 1))
      refine hd.congr_deriv ?_
      rw [Real.one_rpow]
      field_simp [h0, h1']
      ring

/-- Affine-shift recovery of `pdGen lam` from `cressieReadVarphi lam`: for every
$\lambda \in \mathbb{R}$ and every $x \in \mathbb{R}$,
`phiShiftOfAlt (cressieReadVarphi lam) x = pdGen lam x`. -/
theorem phiShiftOfAlt_cressieReadVarphi (lam x : ℝ) :
    phiShiftOfAlt (cressieReadVarphi lam) x = pdGen lam x := by
  rw [phiShiftOfAlt_apply, (hasDerivAt_cressieReadVarphi_one lam).deriv,
    cressieReadVarphi_def, pdGen_def]
  by_cases h0 : lam = 0
  · subst h0; simp; ring
  · by_cases h1 : lam = -1
    · subst h1; simp [show (-1 : ℝ) ≠ 0 by norm_num]; ring
    · have h1' : lam + 1 ≠ 0 := fun h ↦ h1 (by linarith)
      simp only [h0, h1, ↓reduceIte]
      field_simp [h0, h1']

/-- For every $\lambda > -1$, the unshifted Cressie–Read function `cressieReadVarphi lam` satisfies
`IsAltVarphiGenerator` on $[0, \infty)$. -/
theorem isAltVarphiGenerator_cressieReadVarphi {lam : ℝ} (hlam : -1 < lam) :
    IsAltVarphiGenerator (cressieReadVarphi lam) := by
  let c : ℝ := deriv (cressieReadVarphi lam) 1
  have hfun : cressieReadVarphi lam = fun x : ℝ ↦ pdGen lam x + c * (x - 1) := by
    ext x
    have hshift := phiShiftOfAlt_cressieReadVarphi lam x
    rw [phiShiftOfAlt_apply] at hshift
    dsimp [c]
    linarith
  have hcvx_lin : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ c * (x - 1)) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : c * ((a * x + b * y) - 1) = a * (c * (x - 1)) + b * (c * (y - 1)) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    exact hlin.le
  have hcvx : ConvexOn ℝ (Set.Ici 0) (cressieReadVarphi lam) := by
    rw [hfun]
    exact (convexOn_pdGen_Ici hlam).add hcvx_lin
  have h1 : cressieReadVarphi lam 1 = 0 := by
    rw [hfun]; simp [pdGen_one]
  have hdiff : DifferentiableAt ℝ (cressieReadVarphi lam) 1 :=
    (hasDerivAt_cressieReadVarphi_one lam).differentiableAt
  have hd_fun : ∀ᶠ x in 𝓝 (1 : ℝ), deriv (cressieReadVarphi lam) x = pdGenDeriv lam x + c := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [hfun]
    have hd1 : HasDerivAt (pdGen lam) (pdGenDeriv lam x) x := hasDerivAt_pdGen lam hx
    have hd2 : HasDerivAt (fun y : ℝ ↦ c * (y - 1)) c x := by
      simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul c
    exact (hd1.add hd2).deriv
  have hd2_eq : deriv (deriv (cressieReadVarphi lam)) 1 = 1 := by
    rw [Filter.EventuallyEq.deriv_eq hd_fun]
    have hd_add : HasDerivAt (fun x : ℝ ↦ pdGenDeriv lam x + c) (pdGenSecondDeriv lam 1) 1 := by
      simpa using (hasDerivAt_pdGenDeriv lam zero_lt_one).add_const c
    rw [hd_add.deriv, pdGenSecondDeriv_one]
  exact isAltVarphiGenerator_iff.mpr ⟨hcvx, h1, hdiff, by rw [hd2_eq]; exact zero_lt_one⟩

end Papers.arxiv_2510_06177
