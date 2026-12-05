module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Galton-Watson
   processes, simple varieties of trees and Khinchin families", arXiv:2506.18370,
   https://arxiv.org/abs/2506.18370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18370.Khinchin
public import PaperLib.Combinatorics.Analytic.LagrangeRadius
public import PaperLib.Combinatorics.Analytic.OtterMeirMoon

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Lagrange Inversion, Convergence Radius, and Otter–Meir–Moon Asymptotics

This module formalizes Section 4 of `arXiv:2506.18370` (Víctor J. Maciá, *"Galton-Watson
processes, simple varieties of trees and Khinchin families"*):

1. **Lagrange's inversion formula (Section 4)**: `lagrangeSolution`, unique solvability of
   $g(z) = z \psi(g(z))$, Theorem A (`coeff_zero_lagrangeSolution`,
   `coeff_lagrangeSolution_of_pos`, `coeff_subst_lagrangeSolution_of_pos`), and membership of $g$
   in the shifted class $\mathcal{K}_s$ (`inKhinchinShiftedClass_lagrangeSolution`).
2. **Function $t/\psi(t)$ (Section 4.1)**: complex left-inverse identity
   $g(w/\psi(w)) = w$ on $g(\mathbb{D}(0, R_g))$ (`evalAt_div_evalAt_lagrangeSolution_eball`,
   `evalAt_div_evalAt_lagrangeSolution`), non-vanishing of $\psi$ on $\Omega_g$, real inverse
   identities on $[0, \tau]$ (`image_evalAt_lagrangeSolution_Icc_rho`) and on $[0, R_\psi)$
   for $\psi \in \mathcal{K} \setminus \mathcal{K}^\star$, Lemma 4.1 on unimodality/monotonicity
   of $t/\psi(t)$, and monotonicity of $\mathbf{P}(Y_t = 1)$.
3. **Radius of convergence of $g$ (Section 4.2)**: Theorem B giving the variational formula
   $R_g = \sup_{t \in (0, R_\psi)} t/\psi(t)$ (`radius_lagrangeSolution_eq_iSup`), the apex
   specialization $R_g = \rho = \tau/\psi(\tau)$ for $\psi \in \mathcal{K}^\star$
   (`radius_lagrangeSolution_of_star`), and the $b_1 = 1$ / $b_1 \ge 1$ bounds for $\rho$.
4. **Otter–Meir–Moon asymptotic formula (Section 4.3)**: congruence-class vanishing, Theorem C
   (`otter_meir_moon_coeff_lagrangeSolution`, `otter_meir_moon_coeff_mul_rho_pow`), continuous
   extension of $g$ to the closed disk $\overline{\mathbb{D}(0, \rho)}$, and
   $\lim_{t \uparrow \rho} g(t) = g(\rho) = \tau$.

## Main declarations

- `Papers.arxiv_2506_18370.lagrangeSolution`,
  `Papers.arxiv_2506_18370.existsUnique_lagrangeEquation`,
  `Papers.arxiv_2506_18370.coeff_lagrangeSolution_of_pos`,
  `Papers.arxiv_2506_18370.coeff_subst_lagrangeSolution_of_pos`,
  `Papers.arxiv_2506_18370.inKhinchinShiftedClass_lagrangeSolution`
- `Papers.arxiv_2506_18370.evalAt_div_evalAt_lagrangeSolution`,
  `Papers.arxiv_2506_18370.image_evalAt_lagrangeSolution_Icc_rho`,
  `Papers.arxiv_2506_18370.strictMonoOn_div_evalAt_of_star`,
  `Papers.arxiv_2506_18370.strictAntiOn_div_evalAt_of_star`,
  `Papers.arxiv_2506_18370.strictMonoOn_div_evalAt_of_not_star`
- `Papers.arxiv_2506_18370.radius_lagrangeSolution_eq_iSup`,
  `Papers.arxiv_2506_18370.rho`, `Papers.arxiv_2506_18370.radius_lagrangeSolution_of_star`
- `Papers.arxiv_2506_18370.otter_meir_moon_coeff_lagrangeSolution`,
  `Papers.arxiv_2506_18370.otter_meir_moon_coeff_mul_rho_pow`,
  `Papers.arxiv_2506_18370.continuousOn_evalAt_lagrangeSolution_closedBall`,
  `Papers.arxiv_2506_18370.evalAt_lagrangeSolution_rho`,
  `Papers.arxiv_2506_18370.tendsto_evalAt_lagrangeSolution_nhdsLT`

## Source correspondence

- Section 4 (`main.tex:386-419`): `lagrangeSolution`,
  `lagrangeSolution_eq_X_mul_subst`, `existsUnique_lagrangeEquation`,
  `coeff_zero_lagrangeSolution`, `coeff_lagrangeSolution_of_pos`,
  `coeff_subst_lagrangeSolution_of_pos`, `inKhinchinShiftedClass_lagrangeSolution`.
- Section 4.1 (`main.tex:421-452`):
  `evalAt_evalAt_lagrangeSolution_ne_zero`, `evalAt_div_evalAt_lagrangeSolution_eball`,
  `evalAt_div_evalAt_lagrangeSolution`, `evalAt_lagrangeSolution_div_evalAt_of_star`,
  `image_evalAt_lagrangeSolution_Icc_rho`, `evalAt_lagrangeSolution_div_evalAt_of_not_star`,
  `strictMonoOn_div_evalAt_of_star`, `strictAntiOn_div_evalAt_of_star`,
  `div_evalAt_lt_apex_of_star`, `strictMonoOn_div_evalAt_of_not_star`,
  `strictMonoOn_khinchinLaw_one_of_star`, `strictAntiOn_khinchinLaw_one_of_star`,
  `strictMonoOn_khinchinLaw_one_of_not_star`.
- Section 4.2 (`main.tex:453-503`):
  `radius_lagrangeSolution_eq_iSup`, `rho`, `rho_pos`, `radius_lagrangeSolution_of_star`,
  `khinchinLaw_apex_one_eq_rho`, `rho_le_one_of_one_le_coeff_one`.
- Section 4.3 (`main.tex:504-566`):
  `coeff_lagrangeSolution_eq_zero_of_not_modEq`,
  `otter_meir_moon_coeff_lagrangeSolution`, `otter_meir_moon_coeff_mul_rho_pow`,
  `continuousOn_evalAt_lagrangeSolution_closedBall`, `evalAt_lagrangeSolution_rho`,
  `tendsto_evalAt_lagrangeSolution_nhdsLT`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_18370

open Asymptotics Filter MeasureTheory PowerSeries Set
open scoped ENNReal NNReal PowerSeries Topology

/-! ### Section 4: Solution of Lagrange's Equation and Theorem A -/

section LagrangeFormula

/-- Formal power series solution $g(z)$ to Lagrange's equation $g(z) = z \psi(g(z))$ with data
$\psi \in \mathbb{R}\llbracket X \rrbracket$ (defaulting to `0` if `constantCoeff ψ` is not a
unit). -/
noncomputable def lagrangeSolution (ψ : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  let _ := Classical.propDecidable
  if h : IsUnit (constantCoeff ψ) then PowerSeries.lagrangeSeries ψ h else 0

/-- Definitional unfolding of `lagrangeSolution`. -/
theorem lagrangeSolution_def (ψ : ℝ⟦X⟧) :
    lagrangeSolution ψ =
      let _ := Classical.propDecidable
      if h : IsUnit (constantCoeff ψ) then PowerSeries.lagrangeSeries ψ h else 0 := by
  rw [lagrangeSolution]

/-- Identification of `lagrangeSolution ψ` with `PowerSeries.lagrangeSeries` when
`constantCoeff ψ` is a unit. -/
theorem lagrangeSolution_eq_lagrangeSeries {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ)) :
    lagrangeSolution ψ = PowerSeries.lagrangeSeries ψ hψ₀ := by
  classical
  rw [lagrangeSolution, dite_eq_left hψ₀]

/-- Identification of `lagrangeSolution ψ` with `PowerSeries.lagrangeSeries` for `ψ ∈ K`. -/
theorem InKhinchinClass.lagrangeSolution_eq_lagrangeSeries {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    lagrangeSolution ψ = PowerSeries.lagrangeSeries ψ hψ.isUnit_constantCoeff :=
  Papers.arxiv_2506_18370.lagrangeSolution_eq_lagrangeSeries hψ.isUnit_constantCoeff

/-- Constant coefficient $g(0) = A_0 = 0$ of the Lagrange solution. -/
@[simp, grind =]
theorem constantCoeff_lagrangeSolution (ψ : ℝ⟦X⟧) : constantCoeff (lagrangeSolution ψ) = 0 := by
  classical
  by_cases hψ₀ : IsUnit (constantCoeff ψ)
  · rw [lagrangeSolution_eq_lagrangeSeries hψ₀, constantCoeff_lagrangeSeries]
  · rw [lagrangeSolution, dite_eq_right hψ₀, map_zero]

/-- Theorem A ($n = 0$): $A_0 = [X^0] g = 0$. -/
@[simp, grind =]
theorem coeff_zero_lagrangeSolution (ψ : ℝ⟦X⟧) : coeff 0 (lagrangeSolution ψ) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_lagrangeSolution]

/-- First coefficient $A_1 = [X^1] g = b_0 = \psi(0)$ when `constantCoeff ψ` is a unit. -/
theorem coeff_one_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ)) :
    coeff 1 (lagrangeSolution ψ) = coeff 0 ψ := by
  rw [lagrangeSolution_eq_lagrangeSeries hψ₀, coeff_one_lagrangeSeries,
    coeff_zero_eq_constantCoeff_apply]

/-- Lagrange's functional equation $(\star)$: $g = X \cdot \psi(g)$. -/
theorem lagrangeSolution_eq_X_mul_subst {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ)) :
    lagrangeSolution ψ = X * ψ.subst (lagrangeSolution ψ) := by
  rw [lagrangeSolution_eq_lagrangeSeries hψ₀]
  exact lagrangeSeries_eq_X_mul_subst ψ hψ₀

/-- Characterization of the unique formal solution to Lagrange's equation. -/
theorem eq_lagrangeSolution_iff {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ)) {g : ℝ⟦X⟧} :
    g = lagrangeSolution ψ ↔ g = X * ψ.subst g := by
  rw [lagrangeSolution_eq_lagrangeSeries hψ₀]
  refine ⟨fun h ↦ ((eq_lagrangeSeries_iff ψ hψ₀).mp h).2, fun hg ↦ ?_⟩
  have h0 : constantCoeff g = 0 := by rw [hg, map_mul, constantCoeff_X, zero_mul]
  exact (eq_lagrangeSeries_iff ψ hψ₀).mpr ⟨h0, hg⟩

/-- Unique solvability of Lagrange's equation $g = X \cdot \psi(g)$ for $\psi \in \mathcal{K}$. -/
theorem existsUnique_lagrangeEquation {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    ∃! g : ℝ⟦X⟧, g = X * ψ.subst g := by
  refine ⟨lagrangeSolution ψ, lagrangeSolution_eq_X_mul_subst hψ.isUnit_constantCoeff, ?_⟩
  intro g hg
  exact (eq_lagrangeSolution_iff hψ.isUnit_constantCoeff).mpr hg

/-- **Theorem A (Lagrange's inversion formula)**: for `n ≥ 1`,
$A_n = \mathrm{coeff}_n[g] = \frac{1}{n} \mathrm{coeff}_{n-1}[\psi^n]$. -/
theorem coeff_lagrangeSolution_of_pos {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ))
    {n : ℕ} (hn : 1 ≤ n) :
    coeff n (lagrangeSolution ψ) = (1 / (n : ℝ)) * coeff (n - 1) (ψ ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [lagrangeSolution_eq_lagrangeSeries hψ₀, coeff_succ_lagrangeSeries]
  simp only [Nat.succ_sub_one, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_add,
    Rat.cast_natCast]
  rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]

/-- **Theorem A (General Lagrange inversion formula)**: for any formal power series $H$ and
`n ≥ 1`, $\mathrm{coeff}_n[H(g)] = \frac{1}{n} \mathrm{coeff}_{n-1}[H' \psi^n]$. -/
theorem coeff_subst_lagrangeSolution_of_pos {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ))
    (H : ℝ⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (H.subst (lagrangeSolution ψ)) = (1 / (n : ℝ)) * coeff (n - 1) (d⁄dX H * ψ ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [lagrangeSolution_eq_lagrangeSeries hψ₀, coeff_succ_subst_lagrangeSeries]
  simp only [Nat.succ_sub_one, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_add,
    Rat.cast_natCast]
  rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]

/-- Nonnegativity of all Taylor coefficients of `lagrangeSolution ψ` for `ψ ∈ K`. -/
theorem hasNonnegCoeffs_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    HasNonnegCoeffs (lagrangeSolution ψ) := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries]
  exact hasNonnegCoeffs_lagrangeSeries hψ.isUnit_constantCoeff

/-- Positivity of the radius of convergence of `lagrangeSolution ψ` for `ψ ∈ K`. -/
theorem radius_pos_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    0 < (lagrangeSolution ψ).radius := by
  have hnn := hψ.hasNonnegCoeffs
  obtain ⟨t, ht0, htR⟩ :=
    @Filter.Eventually.exists _ _ (nhdsLT ψ.radius) (PowerSeries.nhdsLT_neBot hψ.radius_pos)
      (eventually_lt_radius_of_le (le_refl ψ.radius))
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  have hpos : 0 < t / ψ.evalAt t := div_pos ht0 hψt
  have hle : ENNReal.ofReal (t / ψ.evalAt t) ≤ (lagrangeSolution ψ).radius := by
    rw [hψ.lagrangeSolution_eq_lagrangeSeries]
    exact le_radius_lagrangeSeries hψ.isUnit_constantCoeff ht0 htR
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le hle

/-- Every Lagrange solution $g$ of $\psi \in \mathcal{K}$ belongs to the shifted Khinchin class
$\mathcal{K}_s$ with shift order $1$ and $g(z) = z f(z)$ for some $f \in \mathcal{K}$. -/
theorem inKhinchinShiftedClass_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    InKhinchinShiftedClass (lagrangeSolution ψ) := by
  have hnn := hψ.hasNonnegCoeffs
  have hg_nn : HasNonnegCoeffs (lagrangeSolution ψ) := hasNonnegCoeffs_lagrangeSolution hψ
  let f : ℝ⟦X⟧ := PowerSeries.mk fun k : ℕ ↦ coeff (k + 1) (lagrangeSolution ψ)
  have hf_eq : lagrangeSolution ψ = X ^ 1 * f := by
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_lagrangeSolution, pow_one, coeff_zero_eq_constantCoeff_apply,
        map_mul, constantCoeff_X, zero_mul]
    | succ k =>
      rw [pow_one, coeff_succ_X_mul, coeff_mk]
  have hf_nn : HasNonnegCoeffs f := by
    rw [hasNonnegCoeffs_iff]
    intro k
    rw [coeff_mk]
    exact hg_nn.coeff_nonneg (k + 1)
  have hf_rad : 0 < f.radius := by
    rw [← radius_X_pow_mul 1 f, ← hf_eq]
    exact radius_pos_lagrangeSolution hψ
  have hf_zero : 0 < coeff 0 f := by
    rw [coeff_mk, zero_add, coeff_one_lagrangeSolution hψ.isUnit_constantCoeff]
    exact hψ.coeff_zero_pos
  have hf_higher : ∃ n : ℕ, 1 ≤ n ∧ 0 < coeff n f := by
    obtain ⟨n, hn1, hnpos⟩ := hψ.exists_pos_coeff_pos
    refine ⟨n, hn1, ?_⟩
    rw [coeff_mk, hψ.lagrangeSolution_eq_lagrangeSeries]
    have hge := coeff_succ_lagrangeSeries_ge hψ.isUnit_constantCoeff n
    have hpow : 0 < coeff 0 ψ ^ n * coeff n ψ := mul_pos (pow_pos hψ.coeff_zero_pos n) hnpos
    exact hpow.trans_le hge
  rw [inKhinchinShiftedClass_def]
  refine ⟨1, f, le_rfl, ?_, hf_eq⟩
  rw [inKhinchinClass_def]
  exact ⟨hf_nn, hf_rad, hf_zero, hf_higher⟩

/-- The shift order of `lagrangeSolution ψ` is `1` for every `ψ ∈ K`. -/
@[simp]
theorem shiftOrder_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    shiftOrder (lagrangeSolution ψ) = 1 := by
  have h1 : coeff 1 (lagrangeSolution ψ) ≠ 0 := by
    rw [coeff_one_lagrangeSolution hψ.isUnit_constantCoeff]
    exact hψ.coeff_zero_pos.ne'
  rw [shiftOrder_def]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
  · refine ⟨1, ?_⟩
    simpa only [Set.mem_ofPred_eq] using h1
  · intro k hk
    cases k with
    | zero => exact absurd (coeff_zero_lagrangeSolution ψ) hk
    | succ m => omega
  · intro w hw
    refine ⟨1, ?_, hw⟩
    simpa only [Set.mem_ofPred_eq] using h1

end LagrangeFormula

/-! ### Section 4.1: Function $t/\psi(t)$ and Lemma 4.1 -/

section InverseAndMonotonicity

/-- Complex functional equation $g(z) = z \psi(g(z))$ on $\mathbb{D}(0, R_g)$ for
$\psi \in \mathcal{K}$. -/
theorem evalAt_lagrangeSolution_eq_mul {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {z : ℂ}
    (hz : ‖z‖ₑ < (lagrangeSolution ψ).radius) :
    (lagrangeSolution ψ).evalAt z = z * ψ.evalAt ((lagrangeSolution ψ).evalAt z) := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries] at hz ⊢
  exact evalAt_lagrangeSeries_eq_mul hψ.isUnit_constantCoeff hz

/-- Real functional equation $g(r) = r \psi(g(r))$ on $(-R_g, R_g)$ for $\psi \in \mathcal{K}$. -/
theorem evalAt_lagrangeSolution_eq_mul_real {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {r : ℝ}
    (hr : ‖r‖ₑ < (lagrangeSolution ψ).radius) :
    (lagrangeSolution ψ).evalAt r = r * ψ.evalAt ((lagrangeSolution ψ).evalAt r) := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries] at hr ⊢
  exact evalAt_lagrangeSeries_eq_mul_real hψ.isUnit_constantCoeff hr

/-- Inclusion $\Omega_g = g(\mathbb{D}(0, R_g)) \subseteq \mathbb{D}(0, R_\psi)$. -/
theorem norm_evalAt_lagrangeSolution_lt_radius {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {z : ℂ}
    (hz : ‖z‖ₑ < (lagrangeSolution ψ).radius) :
    ‖(lagrangeSolution ψ).evalAt z‖ₑ < ψ.radius := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries] at hz ⊢
  exact norm_evalAt_lagrangeSeries_lt_radius hψ.isUnit_constantCoeff hz

/-- Real positivity/inclusion: for `0 ≤ r < R_g`, `ENNReal.ofReal (g.evalAt r) < ψ.radius`. -/
theorem evalAt_lagrangeSolution_lt_radius {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < (lagrangeSolution ψ).radius) :
    ENNReal.ofReal ((lagrangeSolution ψ).evalAt r) < ψ.radius := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries] at hr ⊢
  exact evalAt_lagrangeSeries_lt_radius hψ.isUnit_constantCoeff hr0 hr

/-- Non-vanishing of $\psi$ on $\Omega_g = g(\mathbb{D}(0, R_g))$. -/
theorem evalAt_evalAt_lagrangeSolution_ne_zero {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {z : ℂ}
    (hz : ‖z‖ₑ < (lagrangeSolution ψ).radius) :
    ψ.evalAt ((lagrangeSolution ψ).evalAt z) ≠ 0 := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries] at hz ⊢
  exact evalAt_evalAt_lagrangeSeries_ne_zero hψ.isUnit_constantCoeff hz

/-- Complex left-inverse identity $g(w/\psi(w)) = w$ on $\Omega_g = g(\mathbb{D}(0, R_g))$. -/
theorem evalAt_div_evalAt_lagrangeSolution_eball {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {w : ℂ}
    (hw : w ∈ (fun z : ℂ ↦ (lagrangeSolution ψ).evalAt z) ''
      Metric.eball (0 : ℂ) (lagrangeSolution ψ).radius) :
    (lagrangeSolution ψ).evalAt (w / ψ.evalAt w) = w := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries] at hw ⊢
  exact evalAt_div_evalAt_eq_id_eball hψ.isUnit_constantCoeff hw

/-- Complex left-inverse identity $g(w/\psi(w)) = w$ on $g(\mathbb{D}(0, R_g))$ for finite
$R_g \le R_{\mathrm{rad}}(g)$. -/
theorem evalAt_div_evalAt_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {R_g : ℝ}
    (hRg : ENNReal.ofReal R_g ≤ (lagrangeSolution ψ).radius)
    {w : ℂ} (hw : w ∈ (fun z : ℂ ↦ (lagrangeSolution ψ).evalAt z) '' Metric.ball 0 R_g) :
    (lagrangeSolution ψ).evalAt (w / ψ.evalAt w) = w := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries] at hRg hw ⊢
  exact evalAt_div_evalAt_eq_id hψ.isUnit_constantCoeff hRg hw

/-- Derivative identity $\left(\frac{t}{\psi(t)}\right)' = \frac{1}{\psi(t)} (1 - m_\psi(t))$
from the proof of Lemma 4.1 (`main.tex:446`). -/
theorem hasDerivAt_div_evalAt_eq_one_sub_tiltedMean {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < ψ.radius) :
    HasDerivAt (fun x : ℝ ↦ x / ψ.evalAt x) ((1 - ψ.tiltedMean t) / ψ.evalAt t) t := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hψ.exists_onOpenDisc_gt ht
  have htabs : |t| < R₀ := by rwa [abs_of_nonneg ht0]
  exact hasDerivAt_div_evalAt hdisc htabs (hψ.evalAt_pos ht0 ht).ne'

/-- Derivative formula $\left(\frac{t}{\psi(t)}\right)' = \frac{1 - m_\psi(t)}{\psi(t)}$
for $t \in [0, R_\psi)$. -/
theorem deriv_div_evalAt_eq_one_sub_tiltedMean {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < ψ.radius) :
    deriv (fun x : ℝ ↦ x / ψ.evalAt x) t = (1 - ψ.tiltedMean t) / ψ.evalAt t :=
  (hasDerivAt_div_evalAt_eq_one_sub_tiltedMean hψ ht0 ht).deriv

/-- **Lemma 4.1(1)**: for $\psi \in \mathcal{K}^\star$ with apex $\tau$, the map $t \mapsto t /
\psi(t)$ is strictly increasing on $[0, \tau]$. -/
theorem strictMonoOn_div_evalAt_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    StrictMonoOn (fun t : ℝ ↦ t / ψ.evalAt t) (Set.Icc 0 (apex ψ)) := by
  have hk := hψ.inKhinchinClass
  have htwo := hk.hasTwoPosCoeffs
  obtain ⟨R₀, hτR₀, _, hdisc⟩ := hk.exists_onOpenDisc_gt (ofReal_apex_lt_radius hψ)
  exact strictMonoOn_div_evalAt_of_tiltedMean_eq hdisc (apex_pos hψ) hτR₀ (tiltedMean_apex hψ)

/-- **Lemma 4.1(2)**: for $\psi \in \mathcal{K}^\star$ with apex $\tau$, the map $t \mapsto t /
\psi(t)$ is strictly decreasing on $[\tau, R_\psi)$. -/
theorem strictAntiOn_div_evalAt_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    StrictAntiOn (fun t : ℝ ↦ t / ψ.evalAt t)
      {t : ℝ | apex ψ ≤ t ∧ ENNReal.ofReal t < ψ.radius} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hk := hψ.inKhinchinClass
  have htwo := hk.hasTwoPosCoeffs
  obtain ⟨R₀, ht₂R₀, _, hdisc⟩ := hk.exists_onOpenDisc_gt ht₂.2
  have hτR₀ : apex ψ < R₀ := (ht₁.1.trans_lt hlt).trans ht₂R₀
  exact strictAntiOn_div_evalAt_of_tiltedMean_eq hdisc (apex_pos hψ) hτR₀ (tiltedMean_apex hψ)
    ⟨ht₁.1, hlt.trans ht₂R₀⟩ ⟨ht₂.1, ht₂R₀⟩ hlt

/-- **Lemma 4.1(3) (strict maximum)**: for $\psi \in \mathcal{K}^\star$, $t/\psi(t) <
\tau/\psi(\tau)$ for every $t \in [0, R_\psi)$ with $t \ne \tau$. -/
theorem div_evalAt_lt_apex_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) (hne : t ≠ apex ψ) :
    t / ψ.evalAt t < apex ψ / ψ.evalAt (apex ψ) := by
  have hk := hψ.inKhinchinClass
  have htwo := hk.hasTwoPosCoeffs
  obtain ⟨R₀, hmax, _, hdisc⟩ :=
    hk.exists_onOpenDisc_gt
      (by rw [ENNReal.ofReal_max]; exact max_lt htR (ofReal_apex_lt_radius hψ))
  have htR₀ : t < R₀ := (le_max_left t (apex ψ)).trans_lt hmax
  have hτR₀ : apex ψ < R₀ := (le_max_right t (apex ψ)).trans_lt hmax
  exact div_evalAt_lt_of_tiltedMean_eq hdisc (apex_pos hψ) hτR₀ (tiltedMean_apex hψ)
    ⟨ht0, htR₀⟩ hne

/-- **Lemma 4.1(3) (global maximum)**: for $\psi \in \mathcal{K}^\star$, $t/\psi(t) \le
\tau/\psi(\tau)$ for every $t \in [0, R_\psi)$. -/
theorem div_evalAt_le_apex_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    t / ψ.evalAt t ≤ apex ψ / ψ.evalAt (apex ψ) := by
  rcases eq_or_ne t (apex ψ) with rfl | hne
  · exact le_rfl
  · exact (div_evalAt_lt_apex_of_star hψ ht0 htR hne).le

/-- **Lemma 4.1 (subcritical regime)**: for $\psi \in \mathcal{K} \setminus \mathcal{K}^\star$,
$t \mapsto t/\psi(t)$ is strictly increasing on $[0, R_\psi)$. -/
theorem strictMonoOn_div_evalAt_of_not_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hnot : ¬ InKhinchinStarClass ψ) :
    StrictMonoOn (fun t : ℝ ↦ t / ψ.evalAt t) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ψ.radius} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have htwo := hψ.hasTwoPosCoeffs
  obtain ⟨R₀, ht₂R₀, hR₀_rad, hdisc⟩ := hψ.exists_onOpenDisc_gt ht₂.2
  have hle : ∀ s ∈ Set.Ioo 0 R₀, ψ.tiltedMean s ≤ 1 := fun s hs ↦ by
    have hsR : ENNReal.ofReal s < ψ.radius :=
      ((ENNReal.ofReal_lt_ofReal_iff (hs.1.trans hs.2)).mpr hs.2).trans_le hR₀_rad
    exact (tiltedMean_lt_one_of_not_inKhinchinStarClass hψ hnot hs.1.le hsR).le
  exact strictMonoOn_div_evalAt_of_tiltedMean_le_one hdisc hle
    ⟨ht₁.1, hlt.trans ht₂R₀⟩ ⟨ht₂.1, ht₂R₀⟩ hlt

/-- Probability monotonicity remark (`main.tex:451`): for $\psi \in \mathcal{K}^\star$ with
$\psi'(0) \ne 0$, $\mathbf{P}(Y_t = 1)$ is strictly increasing on $[0, \tau]$. -/
theorem strictMonoOn_khinchinLaw_one_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    (hb1 : 0 < coeff 1 ψ) :
    StrictMonoOn (fun t : ℝ ↦ (khinchinLaw ψ t).real {1}) (Set.Icc 0 (apex ψ)) := by
  have hmono := strictMonoOn_div_evalAt_of_star hψ
  intro t₁ ht₁ t₂ ht₂ hlt
  have hk := hψ.inKhinchinClass
  have ht₁R : ENNReal.ofReal t₁ < ψ.radius :=
    (ENNReal.ofReal_le_ofReal ht₁.2).trans_lt (ofReal_apex_lt_radius hψ)
  have ht₂R : ENNReal.ofReal t₂ < ψ.radius :=
    (ENNReal.ofReal_le_ofReal ht₂.2).trans_lt (ofReal_apex_lt_radius hψ)
  dsimp only
  rw [khinchinLaw_real_singleton hk ht₁.1 ht₁R 1,
    khinchinLaw_real_singleton hk ht₂.1 ht₂R 1, pow_one, pow_one, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (hmono ht₁ ht₂ hlt) hb1

/-- Probability monotonicity remark (`main.tex:451`): for $\psi \in \mathcal{K}^\star$ with
$\psi'(0) \ne 0$, $\mathbf{P}(Y_t = 1)$ is strictly decreasing on $[\tau, R_\psi)$. -/
theorem strictAntiOn_khinchinLaw_one_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    (hb1 : 0 < coeff 1 ψ) :
    StrictAntiOn (fun t : ℝ ↦ (khinchinLaw ψ t).real {1})
      {t : ℝ | apex ψ ≤ t ∧ ENNReal.ofReal t < ψ.radius} := by
  have hanti := strictAntiOn_div_evalAt_of_star hψ
  intro t₁ ht₁ t₂ ht₂ hlt
  have hk := hψ.inKhinchinClass
  dsimp only
  rw [khinchinLaw_real_singleton hk ((apex_pos hψ).le.trans ht₁.1) ht₁.2 1,
    khinchinLaw_real_singleton hk ((apex_pos hψ).le.trans ht₂.1) ht₂.2 1,
    pow_one, pow_one, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (hanti ht₁ ht₂ hlt) hb1

/-- Probability monotonicity remark (`main.tex:451`): for $\psi \in \mathcal{K} \setminus
\mathcal{K}^\star$ with $\psi'(0) \ne 0$, $\mathbf{P}(Y_t = 1)$ is strictly increasing on
$[0, R_\psi)$. -/
theorem strictMonoOn_khinchinLaw_one_of_not_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hnot : ¬ InKhinchinStarClass ψ) (hb1 : 0 < coeff 1 ψ) :
    StrictMonoOn (fun t : ℝ ↦ (khinchinLaw ψ t).real {1})
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ψ.radius} := by
  have hmono := strictMonoOn_div_evalAt_of_not_star hψ hnot
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [khinchinLaw_real_singleton hψ ht₁.1 ht₁.2 1,
    khinchinLaw_real_singleton hψ ht₂.1 ht₂.2 1, pow_one, pow_one, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (hmono ht₁ ht₂ hlt) hb1

end InverseAndMonotonicity

/-! ### Section 4.2: Theorem B (Radius of Convergence of $g$) -/

section RadiusOfLagrange

/-- **Theorem B (variational formula)**: for every $\psi \in \mathcal{K}$, the radius of convergence
of $g$ equals $\sup_{t \in (0, R_\psi)} t/\psi(t)$. -/
theorem radius_lagrangeSolution_eq_iSup {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    (lagrangeSolution ψ).radius =
      ⨆ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal t < ψ.radius), ENNReal.ofReal (t / ψ.evalAt t) := by
  have hnn := hψ.hasNonnegCoeffs
  rw [hψ.lagrangeSolution_eq_lagrangeSeries]
  exact radius_lagrangeSeries_eq_iSup hψ.isUnit_constantCoeff

/-- The critical Lagrange convergence radius $\rho = \tau / \psi(\tau)$ for
$\psi \in \mathcal{K}^\star$ (`0` off $\mathcal{K}^\star$). -/
noncomputable def rho (ψ : ℝ⟦X⟧) : ℝ :=
  apex ψ / ψ.evalAt (apex ψ)

/-- Definitional unfolding of `rho`. -/
theorem rho_def (ψ : ℝ⟦X⟧) : rho ψ = apex ψ / ψ.evalAt (apex ψ) := by
  rw [rho]

/-- Positivity `0 < rho ψ` for $\psi \in \mathcal{K}^\star$. -/
theorem rho_pos {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) : 0 < rho ψ := by
  rw [rho_def]
  exact div_pos (apex_pos hψ)
    (hψ.inKhinchinClass.evalAt_pos (apex_pos hψ).le (ofReal_apex_lt_radius hψ))

/-- **Theorem B (apex specialization)**: for $\psi \in \mathcal{K}^\star$, the radius of
convergence of $g$ is $R_g = \rho = \tau/\psi(\tau)$. -/
theorem radius_lagrangeSolution_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    (lagrangeSolution ψ).radius = ENNReal.ofReal (rho ψ) := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries, rho_def]
  exact radius_lagrangeSeries_eq_of_tiltedMean_eq hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ)

/-- Real inverse identity $g(t/\psi(t)) = t$ for $\psi \in \mathcal{K}^\star$ and
$t \in [0, \tau]$ (`main.tex:428`). -/
theorem evalAt_lagrangeSolution_div_evalAt_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (apex ψ)) :
    (lagrangeSolution ψ).evalAt (t / ψ.evalAt t) = t := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries]
  exact evalAt_lagrangeSeries_div_evalAt hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ) ht

/-- Real inverse identity and strict radius containment for $\psi \in \mathcal{K} \setminus
\mathcal{K}^\star$ and $t \in [0, R_\psi)$. -/
theorem evalAt_lagrangeSolution_div_evalAt_of_not_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hnot : ¬ InKhinchinStarClass ψ) {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    ENNReal.ofReal (t / ψ.evalAt t) < (lagrangeSolution ψ).radius ∧
      (lagrangeSolution ψ).evalAt (t / ψ.evalAt t) = t := by
  have hnn := hψ.hasNonnegCoeffs
  obtain ⟨R₀, htR₀, hR₀_rad, _⟩ := hψ.exists_onOpenDisc_gt htR
  set s : ℝ := (t + R₀) / 2
  have hts : t < s := by dsimp only [s]; linarith
  have hs0 : 0 < s := lt_of_le_of_lt ht0 hts
  have hsR₀ : s < R₀ := by dsimp only [s]; linarith
  have hsR : ENNReal.ofReal s < ψ.radius :=
    ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsR₀)).mpr hsR₀).trans_le hR₀_rad
  have hmono := strictMonoOn_div_evalAt_of_not_star hψ hnot
  have hr_lt : t / ψ.evalAt t < s / ψ.evalAt s := hmono ⟨ht0, htR⟩ ⟨hs0.le, hsR⟩ hts
  have hs_pos : 0 < s / ψ.evalAt s := div_pos hs0 (hψ.evalAt_pos hs0.le hsR)
  have hrad_le : ENNReal.ofReal (s / ψ.evalAt s) ≤ (lagrangeSolution ψ).radius := by
    rw [hψ.lagrangeSolution_eq_lagrangeSeries]
    exact le_radius_lagrangeSeries hψ.isUnit_constantCoeff hs0 hsR
  have hr_rad : ENNReal.ofReal (t / ψ.evalAt t) < (lagrangeSolution ψ).radius :=
    ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hr_lt).trans_le hrad_le
  refine ⟨hr_rad, ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [zero_div, evalAt_at_zero (A := ℝ), Algebra.algebraMap_self, RingHom.id_apply]
    exact constantCoeff_lagrangeSolution ψ
  · set r : ℝ := t / ψ.evalAt t
    have hr0 : 0 ≤ r := div_nonneg ht_pos.le (hψ.evalAt_pos ht_pos.le htR).le
    have hr_enorm : ‖r‖ₑ < (lagrangeSolution ψ).radius := by
      simpa only [Real.eNorm_eq_ofReal hr0] using hr_rad
    have hmul := evalAt_lagrangeSolution_eq_mul_real hψ hr_enorm
    set u : ℝ := (lagrangeSolution ψ).evalAt r
    have hg_nn : HasNonnegCoeffs (lagrangeSolution ψ) := hasNonnegCoeffs_lagrangeSolution hψ
    have hbase := (inKhinchinShiftedClass_lagrangeSolution hψ).shiftBase_spec
    have hr_base : ENNReal.ofReal r < (shiftBase (lagrangeSolution ψ)).radius := by
      rwa [← hbase.2.2.2]
    obtain ⟨Rg, hrRg, hRg_rad, _⟩ := hbase.2.1.exists_onOpenDisc_gt hr_base
    have hg_disc : (lagrangeSolution ψ).OnOpenDisc Rg :=
      onOpenDisc_of_ofReal_le_radius (hbase.2.2.2 ▸ hRg_rad)
    have hu0 : 0 ≤ u := evalAt_nonneg hg_disc hr0 hrRg
    have huR : ENNReal.ofReal u < ψ.radius :=
      evalAt_lagrangeSolution_lt_radius hψ hr0 hr_rad
    have hψu_pos : 0 < ψ.evalAt u := hψ.evalAt_pos hu0 huR
    have hdiv_eq : u / ψ.evalAt u = t / ψ.evalAt t :=
      (div_eq_iff hψu_pos.ne').mpr hmul
    exact hmono.injOn ⟨hu0, huR⟩ ⟨ht0, htR⟩ hdiv_eq

/-- Apex remark (`main.tex:494-497`): when $\psi \in \mathcal{K}^\star$ and $b_1 = 1$,
$\mathbf{P}(Y_\tau = 1) = \tau / \psi(\tau) = \rho$. -/
theorem khinchinLaw_apex_one_eq_rho {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    (hb1 : coeff 1 ψ = 1) :
    (khinchinLaw ψ (apex ψ)).real {1} = rho ψ := by
  rw [khinchinLaw_real_singleton hψ.inKhinchinClass (apex_pos hψ).le (ofReal_apex_lt_radius hψ) 1,
    hb1, one_mul, pow_one, rho_def]

/-- Apex remark (`main.tex:498`): when $\psi \in \mathcal{K}^\star$ and $b_1 \ge 1$,
$\rho \le 1$. -/
theorem rho_le_one_of_one_le_coeff_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    (hb1 : 1 ≤ coeff 1 ψ) :
    rho ψ ≤ 1 := by
  have hk := hψ.inKhinchinClass
  have hprob : (khinchinLaw ψ (apex ψ)).real {1} ≤ 1 := by
    rw [Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (measure_mono (Set.subset_univ _)|>.trans_eq
      measure_univ)
  rw [khinchinLaw_real_singleton hk (apex_pos hψ).le (ofReal_apex_lt_radius hψ) 1,
    pow_one, mul_div_assoc, ← rho_def] at hprob
  have hle : rho ψ ≤ coeff 1 ψ * rho ψ :=
    le_mul_of_one_le_left (rho_pos hψ).le hb1
  exact hle.trans hprob

end RadiusOfLagrange

/-! ### Section 4.3: Otter–Meir–Moon Theorem and Boundary Continuity -/

section OtterMeirMoonAndBoundary

/-- Vanishing of Lagrange coefficients off $n \equiv 1 \pmod{Q_\psi}$. -/
theorem coeff_lagrangeSolution_eq_zero_of_not_modEq {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {n : ℕ} (hn : n = 0 ∨ ¬ n ≡ 1 [MOD ψ.coeffPeriod]) :
    coeff n (lagrangeSolution ψ) = 0 := by
  rw [hψ.lagrangeSolution_eq_lagrangeSeries]
  exact coeff_lagrangeSeries_eq_zero_of_not_modEq ψ hψ.isUnit_constantCoeff hψ.coeffPeriod_pos hn

/-- **Theorem C (Otter–Meir–Moon asymptotic formula)**: for $\psi \in \mathcal{K}^\star$, along
$n \equiv 1 \pmod{Q_\psi}$ as $n \to \infty$,
$A_n \sim \frac{Q_\psi}{\sqrt{2\pi}\,\sigma_\psi(\tau)} \frac{\psi(\tau)^n}{\tau^{n-1}}
\frac{1}{n^{3/2}}$. -/
theorem otter_meir_moon_coeff_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    (fun n : ℕ ↦ coeff n (lagrangeSolution ψ)) ~[atTop ⊓
        Filter.principal {n : ℕ | n ≡ 1 [MOD ψ.coeffPeriod]}] fun n : ℕ ↦
      (ψ.coeffPeriod : ℝ) / Real.sqrt (2 * Real.pi * ψ.tiltedVar (apex ψ)) *
        (ψ.evalAt (apex ψ) ^ n / (apex ψ) ^ (n - 1)) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries]
  exact isEquivalent_coeff_lagrangeSeries_mod_coeffPeriod hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ)

/-- **Theorem C (rescaled $\rho^n$ form, `main.tex:558-560`)**: for $\psi \in \mathcal{K}^\star$,
along $n \equiv 1 \pmod{Q_\psi}$ as $n \to \infty$,
$A_n \rho^n \sim \frac{Q_\psi \tau}{\sqrt{2\pi}\,\sigma_\psi(\tau)} \frac{1}{n^{3/2}}$. -/
theorem otter_meir_moon_coeff_mul_rho_pow {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    (fun n : ℕ ↦ coeff n (lagrangeSolution ψ) * rho ψ ^ n) ~[atTop ⊓
        Filter.principal {n : ℕ | n ≡ 1 [MOD ψ.coeffPeriod]}] fun n : ℕ ↦
      (ψ.coeffPeriod : ℝ) * apex ψ / Real.sqrt (2 * Real.pi * ψ.tiltedVar (apex ψ)) /
        ((n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries, rho_def]
  exact isEquivalent_coeff_lagrangeSeries_mul_rho_pow hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ)

/-- Boundary summability at $r = \rho$ for $\psi \in \mathcal{K}^\star$. -/
theorem summable_coeff_lagrangeSolution_mul_rho_pow {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Summable fun n : ℕ ↦ coeff n (lagrangeSolution ψ) * rho ψ ^ n := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries, rho_def]
  exact summable_coeff_lagrangeSeries_mul_rho_pow hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ)

/-- Continuous extension of $g(z)$ to the closed disk $\overline{\mathbb{D}(0, \rho)}$
for $\psi \in \mathcal{K}^\star$ (`main.tex:561`). -/
theorem continuousOn_evalAt_lagrangeSolution_closedBall {ψ : ℝ⟦X⟧}
    (hψ : InKhinchinStarClass ψ) :
    ContinuousOn (fun z : ℂ ↦ (lagrangeSolution ψ).evalAt z)
      (Metric.closedBall (0 : ℂ) (rho ψ)) := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries, rho_def]
  exact continuousOn_evalAt_lagrangeSeries_closedBall hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ)

/-- Real continuity of $g(t)$ on $[0, \rho]$ for $\psi \in \mathcal{K}^\star$. -/
theorem continuousOn_evalAt_lagrangeSolution_Icc_rho {ψ : ℝ⟦X⟧}
    (hψ : InKhinchinStarClass ψ) :
    ContinuousOn (fun r : ℝ ↦ (lagrangeSolution ψ).evalAt r) (Set.Icc 0 (rho ψ)) := by
  have hc := continuousOn_evalAt_lagrangeSolution_closedBall hψ
  have hmaps : Set.MapsTo (fun r : ℝ ↦ (r : ℂ)) (Set.Icc 0 (rho ψ))
      (Metric.closedBall (0 : ℂ) (rho ψ)) := fun r hr ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hre : ContinuousOn (fun r : ℝ ↦ ((lagrangeSolution ψ).evalAt (r : ℂ)).re)
      (Set.Icc 0 (rho ψ)) :=
    Complex.continuous_re.comp_continuousOn (hc.comp Complex.continuous_ofReal.continuousOn hmaps)
  refine hre.congr fun r _ ↦ ?_
  dsimp only
  rw [evalAt_complex_ofReal, Complex.ofReal_re]

/-- Critical boundary value $g(\rho) = \tau$ for $\psi \in \mathcal{K}^\star$ (`main.tex:565`). -/
theorem evalAt_lagrangeSolution_rho {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    (lagrangeSolution ψ).evalAt (rho ψ) = apex ψ := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries, rho_def]
  exact evalAt_lagrangeSeries_rho_eq_apex hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ)

/-- Left-radial convergence $\lim_{t \uparrow \rho} g(t) = \tau$ for $\psi \in \mathcal{K}^\star$
(`main.tex:563`). -/
theorem tendsto_evalAt_lagrangeSolution_nhdsLT {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (fun r : ℝ ↦ (lagrangeSolution ψ).evalAt r) (𝓝[<] (rho ψ)) (𝓝 (apex ψ)) := by
  have hk := hψ.inKhinchinClass
  have hnn := hk.hasNonnegCoeffs
  rw [hk.lagrangeSolution_eq_lagrangeSeries, rho_def]
  exact tendsto_evalAt_lagrangeSeries_nhdsLT hk.isUnit_constantCoeff (apex_pos hψ)
    (ofReal_apex_lt_radius hψ) (tiltedMean_apex hψ)

/-- Image identity (`main.tex:430`): for $\psi \in \mathcal{K}^\star$,
$g([0, \rho]) = [0, \tau]$. -/
theorem image_evalAt_lagrangeSolution_Icc_rho {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    (fun r : ℝ ↦ (lagrangeSolution ψ).evalAt r) '' Set.Icc 0 (rho ψ) = Set.Icc 0 (apex ψ) := by
  have hk := hψ.inKhinchinClass
  have hg_nn := hasNonnegCoeffs_lagrangeSolution hk
  ext y
  constructor
  · rintro ⟨r, ⟨hr0, hr_le⟩, rfl⟩
    have hsum := summable_coeff_lagrangeSolution_mul_rho_pow hψ
    have hsum_r : Summable fun n : ℕ ↦ coeff n (lagrangeSolution ψ) * r ^ n := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (hg_nn.coeff_nonneg n) (pow_nonneg hr0 n))
        (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_le n)
          (hg_nn.coeff_nonneg n)) hsum
    have hge0 : 0 ≤ (lagrangeSolution ψ).evalAt r := by
      rw [evalAt_def]
      exact tsum_nonneg fun n ↦ mul_nonneg (hg_nn.coeff_nonneg n) (pow_nonneg hr0 n)
    have hle_tau : (lagrangeSolution ψ).evalAt r ≤ apex ψ := by
      rw [← evalAt_lagrangeSolution_rho hψ, evalAt_def, evalAt_def]
      refine hsum_r.tsum_le_tsum (fun n ↦ ?_) hsum
      simpa only [smul_eq_mul] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_le n) (hg_nn.coeff_nonneg n)
    exact ⟨hge0, hle_tau⟩
  · intro hy
    refine ⟨y / ψ.evalAt y, ⟨?_, ?_⟩, evalAt_lagrangeSolution_div_evalAt_of_star hψ hy⟩
    · have hyR : ENNReal.ofReal y < ψ.radius :=
        (ENNReal.ofReal_le_ofReal hy.2).trans_lt (ofReal_apex_lt_radius hψ)
      exact div_nonneg hy.1 (hk.evalAt_pos hy.1 hyR).le
    · rw [rho_def]
      exact (strictMonoOn_div_evalAt_of_star hψ).monotoneOn hy
        ⟨(apex_pos hψ).le, le_rfl⟩ hy.2

end OtterMeirMoonAndBoundary

end Papers.arxiv_2506_18370
