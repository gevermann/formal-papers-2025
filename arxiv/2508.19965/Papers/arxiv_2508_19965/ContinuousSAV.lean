module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_19965.ContinuousMBP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous SAV Reformulation, Auxiliary Functional Conditions, and Piecewise Cubic Realization

Formalizes Section 2.1's continuous exponential scalar auxiliary variable (sESAV) reformulation and
auxiliary functional theory for the time-fractional Allen–Cahn (tFAC) equation on
$\Omega = (0, L)^2$ under standard Lean axioms:

- structural assumptions `(A1)`–`(A3)` on the auxiliary functional $V$ (`IsAuxFunctional`);
- continuous bulk potential energy (`contBulkEnergy`), Ginzburg–Landau free energy (`contEnergy`),
  modified SAV energy (`contModifiedEnergy`), continuous exponential SAV ratio (`contESAVRatio`),
  and exact equivalence (`sav_system_iff_tFAC`) between the continuous SAV system
  (`IsContSAVSystem`, `\eqref{sav_1}`) with $R(0) = E_1[\varphi(\cdot, 0)]$ and the original tFAC
  equation (`\eqref{Model:tAC}`);
- Remark 1 Taylor expansion and quadratic error bound near $z = 1$ (`auxFunctional_taylor_integral`,
  `auxFunctional_taylor_bound`, `IsAuxFunctional.exists_quadratic_bound`);
- explicit compactly supported piecewise cubic Hermite auxiliary functional `cutOffAuxFunctional`
  (`\eqref{f_cut}`), reflection symmetry (`cutOffAuxFunctional_symm`), and verification of `(A1)`–
  `(A3)` with sharp constants $K_1 = 49 / 24$ and $K_2 = 1$ (`cutOffAuxFunctional_isAuxFunctional`,
  `cutOffAuxFunctional_deriv_seven_twentyfourths`).

## Main declarations

- `Papers.arxiv_2508_19965.IsAuxFunctional`, `Papers.arxiv_2508_19965.contBoxInner`,
  `Papers.arxiv_2508_19965.contGradNormSq2D`, `Papers.arxiv_2508_19965.contBulkEnergy`,
  `Papers.arxiv_2508_19965.contEnergy`, `Papers.arxiv_2508_19965.contModifiedEnergy`,
  `Papers.arxiv_2508_19965.contESAVRatio`, `Papers.arxiv_2508_19965.IsContSAVSystem`,
  `Papers.arxiv_2508_19965.sav_system_iff_tFAC`.
- `Papers.arxiv_2508_19965.auxFunctional_taylor_integral`,
  `Papers.arxiv_2508_19965.auxFunctional_taylor_bound`,
  `Papers.arxiv_2508_19965.cutOffAuxFunctional`,
  `Papers.arxiv_2508_19965.cutOffAuxFunctional_symm`,
  `Papers.arxiv_2508_19965.cutOffAuxFunctional_deriv_seven_twentyfourths`,
  `Papers.arxiv_2508_19965.cutOffAuxFunctional_isAuxFunctional`.

## Source correspondence

* `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - `\eqref{AC:energy}`, `\eqref{def:energy_1}`, `\eqref{sav_1}`, and Assumptions `(A1)`–`(A3)`
    (L166–169, L330–351): `IsAuxFunctional`, `contBoxInner`, `contGradNormSq2D`, `contBulkEnergy`,
    `contEnergy`, `contModifiedEnergy`, `contModifiedEnergy_eq_contEnergy`, `contESAVRatio`,
    `contESAVRatio_self`, `IsContSAVSystem`, `sav_system_iff_tFAC`.
  - Remark 1 (L453–463): `auxFunctional_taylor_integral`, `auxFunctional_taylor_bound`,
    `IsAuxFunctional.exists_quadratic_bound`.
  - `\eqref{f_cut}` (L777–791): `cutOffAuxFunctional`, `cutOffAuxFunctional_symm`,
    `cutOffAuxFunctional_deriv_seven_twentyfourths`, `cutOffAuxFunctional_isAuxFunctional`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2508_19965

/-! ### Auxiliary Functional Conditions `(A1)`–`(A3)` -/

/-- Structural assumptions on the sESAV auxiliary functional $V : \mathbb{R} \to \mathbb{R}$ with
derivative bound $K_1 > 0$ and value bound $K_2 > 0$:
- $V \in C^1(\mathbb{R}) \cap W^{2, \infty}(\mathbb{R})$ (global Lipschitz continuity of $V'$),
  $V(1) = 1$, $V'(1) = 0$, and $|V'(z)| \le K_1$ for all $z$;
- $0 \le V(z) \le K_2$ for all $z$;
- radial deviation monotonicity $|z_1 - 1| \le |z_2 - 1| \implies |V(z_1) - 1| \le |V(z_2) - 1|$. -/
def IsAuxFunctional (V : ℝ → ℝ) (K1 K2 : ℝ) : Prop :=
  (ContDiff ℝ 1 V ∧ V 1 = 1 ∧ deriv V 1 = 0 ∧ 0 < K1 ∧ (∀ z, |deriv V z| ≤ K1) ∧
      (∃ Klip ≥ 0, ∀ z₁ z₂, |deriv V z₁ - deriv V z₂| ≤ Klip * |z₁ - z₂|)) ∧
    (0 < K2 ∧ ∀ z, 0 ≤ V z ∧ V z ≤ K2) ∧
    (∀ z₁ z₂, |z₁ - 1| ≤ |z₂ - 1| → |V z₁ - 1| ≤ |V z₂ - 1|)

/-- Unfolding identity for `IsAuxFunctional`. -/
lemma isAuxFunctional_def (V : ℝ → ℝ) (K1 K2 : ℝ) :
    IsAuxFunctional V K1 K2 =
      ((ContDiff ℝ 1 V ∧ V 1 = 1 ∧ deriv V 1 = 0 ∧ 0 < K1 ∧ (∀ z, |deriv V z| ≤ K1) ∧
          (∃ Klip ≥ 0, ∀ z₁ z₂, |deriv V z₁ - deriv V z₂| ≤ Klip * |z₁ - z₂|)) ∧
        (0 < K2 ∧ ∀ z, 0 ≤ V z ∧ V z ≤ K2) ∧
        (∀ z₁ z₂, |z₁ - 1| ≤ |z₂ - 1| → |V z₁ - 1| ≤ |V z₂ - 1|)) := (rfl)

/-- Logical characterization of `IsAuxFunctional`. -/
@[simp, grind =] theorem isAuxFunctional_iff {V : ℝ → ℝ} {K1 K2 : ℝ} :
    IsAuxFunctional V K1 K2 ↔
      (ContDiff ℝ 1 V ∧ V 1 = 1 ∧ deriv V 1 = 0 ∧ 0 < K1 ∧ (∀ z, |deriv V z| ≤ K1) ∧
          (∃ Klip ≥ 0, ∀ z₁ z₂, |deriv V z₁ - deriv V z₂| ≤ Klip * |z₁ - z₂|)) ∧
        (0 < K2 ∧ ∀ z, 0 ≤ V z ∧ V z ≤ K2) ∧
        (∀ z₁ z₂, |z₁ - 1| ≤ |z₂ - 1| → |V z₁ - 1| ≤ |V z₂ - 1|) := Iff.rfl

/-- Global $C^1$ regularity of an auxiliary functional. -/
theorem IsAuxFunctional.contDiff {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) : ContDiff ℝ 1 V := hV.1.1

/-- Global continuity of an auxiliary functional. -/
theorem IsAuxFunctional.continuous {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) : Continuous V := hV.contDiff.continuous

/-- Normalization $V(1) = 1$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.eval_one {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) : V 1 = 1 := hV.1.2.1

/-- Vanishing first derivative $V'(1) = 0$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.deriv_one {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) : deriv V 1 = 0 := hV.1.2.2.1

/-- Positivity of the derivative bound $K_1$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.K1_pos {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) : 0 < K1 := hV.1.2.2.2.1

/-- Uniform first-derivative bound $|V'(z)| \le K_1$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.abs_deriv_le {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) (z : ℝ) : |deriv V z| ≤ K1 := hV.1.2.2.2.2.1 z

/-- Global Lipschitz continuity of $V'$ ($W^{2, \infty}$ regularity) under `IsAuxFunctional`. -/
theorem IsAuxFunctional.exists_deriv_lipschitz {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) :
    ∃ Klip ≥ 0, ∀ z₁ z₂, |deriv V z₁ - deriv V z₂| ≤ Klip * |z₁ - z₂| := hV.1.2.2.2.2.2

/-- Positivity of the value bound $K_2$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.K2_pos {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) : 0 < K2 := hV.2.1.1

/-- Nonnegativity $0 \le V(z)$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.nonneg {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) (z : ℝ) : 0 ≤ V z := (hV.2.1.2 z).1

/-- Uniform upper bound $V(z) \le K_2$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.le_K2 {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) (z : ℝ) : V z ≤ K2 := (hV.2.1.2 z).2

/-- Radial deviation monotonicity around $z = 1$ under `IsAuxFunctional`. -/
theorem IsAuxFunctional.abs_sub_one_mono {V : ℝ → ℝ} {K1 K2 z₁ z₂ : ℝ}
    (hV : IsAuxFunctional V K1 K2) (hz : |z₁ - 1| ≤ |z₂ - 1|) :
    |V z₁ - 1| ≤ |V z₂ - 1| := hV.2.2 z₁ z₂ hz

/-! ### Continuous Free Energy, Modified SAV Energy, and SAV System Equivalence -/

/-- Continuous spatial $L^2((0, L)^2)$ inner product $(u, v) = \int_0^L \int_0^L u(x, y) v(x, y)\,
\mathrm{d}y\,\mathrm{d}x$ on the periodic square $\Omega = (0, L)^2$. -/
noncomputable def contBoxInner (L : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u (x, y) * v (x, y)

/-- Unfolding identity for `contBoxInner`. -/
lemma contBoxInner_def (L : ℝ) (u v : ℝ × ℝ → ℝ) :
    contBoxInner L u v = ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u (x, y) * v (x, y) := (rfl)

/-- Continuous spatial gradient $L^2((0, L)^2)$ squared seminorm
$\|\nabla u\|_{L^2(\Omega)}^2 = \int_0^L \int_0^L (|\partial_x u|^2 + |\partial_y u|^2)\,
\mathrm{d}y\,\mathrm{d}x$. -/
noncomputable def contGradNormSq2D (L : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
    (deriv (fun s ↦ u (s, y)) x) ^ 2 + (deriv (fun s ↦ u (x, s)) y) ^ 2

/-- Unfolding identity for `contGradNormSq2D`. -/
lemma contGradNormSq2D_def (L : ℝ) (u : ℝ × ℝ → ℝ) :
    contGradNormSq2D L u = ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
      (deriv (fun s ↦ u (s, y)) x) ^ 2 + (deriv (fun s ↦ u (x, s)) y) ^ 2 := (rfl)

/-- Continuous bulk potential energy $E_1[u] = \int_0^L \int_0^L F(u(x, y))\,\mathrm{d}y\,
\mathrm{d}x$ on $\Omega = (0, L)^2$. -/
noncomputable def contBulkEnergy (L : ℝ) (F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (u (x, y))

/-- Unfolding identity for `contBulkEnergy`. -/
lemma contBulkEnergy_def (L : ℝ) (F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    contBulkEnergy L F u = ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (u (x, y)) := (rfl)

/-- Continuous Ginzburg–Landau free energy (`\eqref{AC:energy}`):
$E[u] = \frac{\varepsilon^2}{2} \|\nabla u\|_{L^2}^2 + E_1[u]$. -/
noncomputable def contEnergy (L ε : ℝ) (F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  (ε ^ 2 / 2) * contGradNormSq2D L u + contBulkEnergy L F u

/-- Unfolding identity for `contEnergy`. -/
lemma contEnergy_def (L ε : ℝ) (F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    contEnergy L ε F u = (ε ^ 2 / 2) * contGradNormSq2D L u + contBulkEnergy L F u := (rfl)

/-- Continuous modified SAV energy (`\eqref{def:energy_1}`):
$\mathcal{E}[u, R] = \frac{\varepsilon^2}{2} \|\nabla u\|_{L^2}^2 + R$. -/
noncomputable def contModifiedEnergy (L ε : ℝ) (u : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  (ε ^ 2 / 2) * contGradNormSq2D L u + R

/-- Unfolding identity for `contModifiedEnergy`. -/
lemma contModifiedEnergy_def (L ε : ℝ) (u : ℝ × ℝ → ℝ) (R : ℝ) :
    contModifiedEnergy L ε u R = (ε ^ 2 / 2) * contGradNormSq2D L u + R := (rfl)

/-- Equivalence of the modified energy $\mathcal{E}[u, R]$ and original energy $E[u]$ when
$R = E_1[u]$ (`\eqref{def:energy_1}`). -/
@[simp, grind =] theorem contModifiedEnergy_eq_contEnergy (L ε : ℝ) (F : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) :
    contModifiedEnergy L ε u (contBulkEnergy L F u) = contEnergy L ε F u := (rfl)

/-- Continuous exponential SAV ratio $g(u, R) = \frac{\exp(R)}{\exp(E_1[u])}$ (`L335`). -/
noncomputable def contESAVRatio (L : ℝ) (F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  Real.exp R / Real.exp (contBulkEnergy L F u)

/-- Unfolding identity for `contESAVRatio`. -/
lemma contESAVRatio_def (L : ℝ) (F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (R : ℝ) :
    contESAVRatio L F u R = Real.exp R / Real.exp (contBulkEnergy L F u) := (rfl)

/-- At the continuous compatibility relation $R = E_1[u]$, the exponential SAV ratio equals $1$. -/
@[simp, grind =] theorem contESAVRatio_self (L : ℝ) (F : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    contESAVRatio L F u (contBulkEnergy L F u) = 1 :=
  div_self (Real.exp_ne_zero _)

/-- Continuous exponential SAV-reformulated tFAC system (`\eqref{sav_1}`, L336–342) on
$\mathbb{R}^2 \times (0, T]$:
${}_0^C D_t^\alpha \varphi = m (\varepsilon^2 \Delta \varphi + V(g(\varphi, R)) f(\varphi))$ and
$R'(t) = -V(g(\varphi, R)) (f(\varphi), \partial_t \varphi)$. -/
def IsContSAVSystem (α L T m ε : ℝ) (F f V : ℝ → ℝ)
    (φ : ℝ × ℝ → ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  (∀ p, ∀ t ∈ Ioc 0 T,
      MeasureTheory.caputoDeriv α 0 (φ p) t =
        m * (ε ^ 2 * laplacian2D (fun q ↦ φ q t) p +
          V (contESAVRatio L F (fun q ↦ φ q t) (R t)) * f (φ p t))) ∧
    (∀ t ∈ Ioc 0 T,
      HasDerivWithinAt R
        (-V (contESAVRatio L F (fun q ↦ φ q t) (R t)) *
          contBoxInner L (fun q ↦ f (φ q t)) (fun q ↦ deriv (φ q) t))
        (Icc 0 T) t)

/-- Unfolding identity for `IsContSAVSystem`. -/
lemma isContSAVSystem_def (α L T m ε : ℝ) (F f V : ℝ → ℝ)
    (φ : ℝ × ℝ → ℝ → ℝ) (R : ℝ → ℝ) :
    IsContSAVSystem α L T m ε F f V φ R =
      ((∀ p, ∀ t ∈ Ioc 0 T,
          MeasureTheory.caputoDeriv α 0 (φ p) t =
            m * (ε ^ 2 * laplacian2D (fun q ↦ φ q t) p +
              V (contESAVRatio L F (fun q ↦ φ q t) (R t)) * f (φ p t))) ∧
        (∀ t ∈ Ioc 0 T,
          HasDerivWithinAt R
            (-V (contESAVRatio L F (fun q ↦ φ q t) (R t)) *
              contBoxInner L (fun q ↦ f (φ q t)) (fun q ↦ deriv (φ q) t))
            (Icc 0 T) t)) := (rfl)

/-- Logical characterization of `IsContSAVSystem`. -/
@[simp, grind =] theorem isContSAVSystem_iff {α L T m ε : ℝ} {F f V : ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ → ℝ} {R : ℝ → ℝ} :
    IsContSAVSystem α L T m ε F f V φ R ↔
      (∀ p, ∀ t ∈ Ioc 0 T,
          MeasureTheory.caputoDeriv α 0 (φ p) t =
            m * (ε ^ 2 * laplacian2D (fun q ↦ φ q t) p +
              V (contESAVRatio L F (fun q ↦ φ q t) (R t)) * f (φ p t))) ∧
        (∀ t ∈ Ioc 0 T,
          HasDerivWithinAt R
            (-V (contESAVRatio L F (fun q ↦ φ q t) (R t)) *
              contBoxInner L (fun q ↦ f (φ q t)) (fun q ↦ deriv (φ q) t))
            (Icc 0 T) t) := Iff.rfl

private lemma abs_auxFunctional_exp_sub_one_le {V : ℝ → ℝ} {K1 K2 y : ℝ}
    (hV : IsAuxFunctional V K1 K2) (hy : |y| ≤ 1) :
    |V (Real.exp y) - 1| ≤ (K1 * Real.exp 1) * |y| := by
  have hdiffV : Differentiable ℝ V := (contDiff_one_iff_deriv.mp hV.contDiff).1
  have hV_lip : ∀ w : ℝ, |V w - 1| ≤ K1 * |w - 1| := fun w ↦ by
    rcases lt_trichotomy w 1 with hw | rfl | hw
    · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope V (deriv V) hw
        hV.continuous.continuousOn (fun x _ ↦ (hdiffV x).hasDerivAt)
      have hsub : 0 < 1 - w := sub_pos.mpr hw
      rw [eq_div_iff hsub.ne', hV.eval_one] at hce
      rw [abs_sub_comm, ← hce, abs_mul, abs_of_pos hsub, abs_sub_comm w 1, abs_of_pos hsub]
      exact mul_le_mul_of_nonneg_right (hV.abs_deriv_le c) hsub.le
    · simp [hV.eval_one]
    · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope V (deriv V) hw
        hV.continuous.continuousOn (fun x _ ↦ (hdiffV x).hasDerivAt)
      have hsub : 0 < w - 1 := sub_pos.mpr hw
      rw [eq_div_iff hsub.ne', hV.eval_one] at hce
      rw [← hce, abs_mul, abs_of_pos hsub]
      exact mul_le_mul_of_nonneg_right (hV.abs_deriv_le c) hsub.le
  have hexp_lip : |Real.exp y - 1| ≤ Real.exp 1 * |y| := by
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · obtain ⟨c, hcI, hce⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hy0
        Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
      have hsub : 0 < 0 - y := sub_pos.mpr hy0
      rw [eq_div_iff hsub.ne', Real.exp_zero] at hce
      have heq : 1 - Real.exp y = Real.exp c * (-y) := by linarith
      have hce_le : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (hcI.2.le.trans zero_le_one)
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [Real.exp_pos c]), heq, abs_of_neg hy0]
      exact mul_le_mul_of_nonneg_right hce_le (neg_nonneg.mpr hy0.le)
    · simp
    · obtain ⟨c, hcI, hce⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hy0
        Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
      rw [sub_zero, eq_div_iff hy0.ne', Real.exp_zero] at hce
      have hce_le : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (hcI.2.le.trans (abs_le.mp hy).2)
      rw [← hce, abs_mul, abs_of_pos (Real.exp_pos c), abs_of_pos hy0]
      exact mul_le_mul_of_nonneg_right hce_le hy0.le
  calc |V (Real.exp y) - 1|
      ≤ K1 * |Real.exp y - 1| := hV_lip (Real.exp y)
    _ ≤ K1 * (Real.exp 1 * |y|) := mul_le_mul_of_nonneg_left hexp_lip hV.K1_pos.le
    _ = (K1 * Real.exp 1) * |y| := by ring

private lemma eq_zero_on_Icc_of_deriv_le_abs {T C : ℝ} {y : ℝ → ℝ}
    (hC : 0 ≤ C) (hcont : ContinuousOn y (Icc 0 T))
    (hdiff : ∀ t ∈ Ioo 0 T, HasDerivAt y (deriv y t) t) (hy0 : y 0 = 0)
    (hbound : ∀ t ∈ Ioo 0 T, |y t| ≤ 1 → |deriv y t| ≤ C * |y t|) :
    ∀ t ∈ Icc 0 T, y t = 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨tbar, htbar, hne_tbar⟩ := hnot
  let S : Set ℝ := {t ∈ Icc 0 T | y t ≠ 0}
  have htbar_S : tbar ∈ S := ⟨htbar, hne_tbar⟩
  have hS_ne : S.Nonempty := ⟨tbar, htbar_S⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t0 := sInf S
  have ht0_nn : 0 ≤ t0 := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have ht0_le_tbar : t0 ≤ tbar := csInf_le hS_bdd htbar_S
  have ht0_Icc : t0 ∈ Icc 0 T := ⟨ht0_nn, ht0_le_tbar.trans htbar.2⟩
  have hyt0 : y t0 = 0 := by
    rcases eq_or_lt_of_le ht0_nn with h0 | ht0_pos
    · exact h0 ▸ hy0
    · by_contra hne0
      obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t0 ht0_Icc)
        (|y t0| / 2) (half_pos (abs_pos.mpr hne0))
      let s := max 0 (t0 - r / 2)
      have hs_lt : s < t0 := max_lt ht0_pos (by linarith)
      have hs_Icc : s ∈ Icc 0 T := ⟨le_max_left _ _, hs_lt.le.trans ht0_Icc.2⟩
      have hys : y s = 0 := by
        by_contra hys_ne
        exact not_le_of_gt hs_lt (csInf_le hS_bdd ⟨hs_Icc, hys_ne⟩)
      have hd : dist s t0 < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        linarith [le_max_right 0 (t0 - r / 2)]
      have hm := hball hs_Icc hd
      rw [Real.dist_eq, hys, zero_sub, abs_neg] at hm
      linarith [abs_pos.mpr hne0]
  have ht0_lt_T : t0 < T := lt_of_le_of_ne ht0_Icc.2 fun hEq ↦ by
    have htEq : tbar = T := le_antisymm htbar.2 (hEq ▸ ht0_le_tbar)
    exact hne_tbar (htEq ▸ hEq ▸ hyt0)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp (hcont t0 ht0_Icc) 1 zero_lt_one
  let δ := min (δ₁ / 2) (1 / (2 * (C + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (by positivity)
  let t1 := min T (t0 + δ)
  have ht0_lt_t1 : t0 < t1 := lt_min ht0_lt_T (lt_add_of_pos_right t0 hδ_pos)
  have ht1_le_T : t1 ≤ T := min_le_left _ _
  have hy_le_one : ∀ s ∈ Icc t0 t1, |y s| ≤ 1 := fun s hs ↦ by
    have hs_Icc : s ∈ Icc 0 T := ⟨ht0_nn.trans hs.1, hs.2.trans ht1_le_T⟩
    have hd : dist s t0 < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : t1 ≤ t0 + δ := min_le_right _ _
      have : δ ≤ δ₁ / 2 := min_le_left _ _
      linarith [hs.2]
    have hm := hball₁ hs_Icc hd
    rw [Real.dist_eq, hyt0, sub_zero] at hm
    exact hm.le
  obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne ht0_lt_t1
  have hu_Icc : u ∈ Icc t0 t1 := ⟨csInf_le hS_bdd huS, hu_lt.le⟩
  have hcont_abs : ContinuousOn (fun s ↦ |y s|) (Icc t0 t1) :=
    (continuous_abs.comp_continuousOn hcont).mono
      fun s hs ↦ ⟨ht0_nn.trans hs.1, hs.2.trans ht1_le_T⟩
  obtain ⟨sstar, hsstar, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t0, le_rfl, ht0_lt_t1.le⟩ hcont_abs
  have hpos_max : 0 < |y sstar| := lt_of_lt_of_le (abs_pos.mpr huS.2) (hmax hu_Icc)
  have ht0_lt_sstar : t0 < sstar := lt_of_le_of_ne hsstar.1 fun hEq ↦ by
    rw [← hEq, hyt0, abs_zero] at hpos_max; exact lt_irrefl 0 hpos_max
  obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope y (deriv y) ht0_lt_sstar
    (hcont.mono fun s hs ↦ ⟨ht0_nn.trans hs.1, hs.2.trans (hsstar.2.trans ht1_le_T)⟩)
    (fun s hs ↦ hdiff s ⟨ht0_nn.trans_lt hs.1, hs.2.trans_le (hsstar.2.trans ht1_le_T)⟩)
  have hc_sub : 0 < sstar - t0 := sub_pos.mpr ht0_lt_sstar
  rw [hyt0, sub_zero, eq_div_iff hc_sub.ne'] at hc_eq
  have hc_Icc : c ∈ Icc t0 t1 := ⟨hc_Ioo.1.le, hc_Ioo.2.le.trans hsstar.2⟩
  have hc_in : c ∈ Ioo 0 T :=
    ⟨ht0_nn.trans_lt hc_Ioo.1, hc_Ioo.2.trans_le (hsstar.2.trans ht1_le_T)⟩
  have hdc : |deriv y c| ≤ C * |y sstar| :=
    (hbound c hc_in (hy_le_one c hc_Icc)).trans (mul_le_mul_of_nonneg_left (hmax hc_Icc) hC)
  have habs_eq : |y sstar| = |deriv y c| * (sstar - t0) := by
    rw [← hc_eq, abs_mul, abs_of_pos hc_sub]
  have hstep_le : sstar - t0 ≤ 1 / (2 * (C + 1)) := by
    have : t1 ≤ t0 + δ := min_le_right _ _
    have : δ ≤ 1 / (2 * (C + 1)) := min_le_right _ _
    linarith [hsstar.2]
  have hprod : |y sstar| ≤ (C * |y sstar|) * (1 / (2 * (C + 1))) :=
    habs_eq.trans_le (mul_le_mul hdc hstep_le hc_sub.le (mul_nonneg hC hpos_max.le))
  have hden : 0 < 2 * (C + 1) := by positivity
  rw [mul_one_div, le_div_iff₀ hden] at hprod
  nlinarith

/-- **Equivalence of the continuous SAV reformulation (`\eqref{sav_1}`) and the tFAC equation
(`\eqref{Model:tAC}`)**: under `IsAuxFunctional V K1 K2`, initial compatibility
$R(0) = E_1[\varphi(\cdot, 0)]$, and the chain-rule identity
$\frac{\mathrm{d}}{\mathrm{d}t} E_1[\varphi(\cdot, t)] = -(f(\varphi), \partial_t \varphi)$ with
bounded pairing on $(0, T)$, `(φ, R)` solves `IsContSAVSystem` on $[0, T]$ if and only if `φ`
solves the original tFAC equation on $(0, T]$ and $R(t) = E_1[\varphi(\cdot, t)]$ holds for all
$t \in [0, T]$. -/
theorem sav_system_iff_tFAC {α L T m ε K1 K2 B : ℝ} {F f V : ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hB : 0 ≤ B) (hV : IsAuxFunctional V K1 K2)
    (hR_cont : ContinuousOn R (Icc 0 T))
    (hE1_cont : ContinuousOn (fun t ↦ contBulkEnergy L F (fun q ↦ φ q t)) (Icc 0 T))
    (hchain : ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (fun s ↦ contBulkEnergy L F (fun q ↦ φ q s))
        (-contBoxInner L (fun q ↦ f (φ q t)) (fun q ↦ deriv (φ q) t)) (Icc 0 T) t)
    (hbdd : ∀ t ∈ Ioo 0 T,
      |contBoxInner L (fun q ↦ f (φ q t)) (fun q ↦ deriv (φ q) t)| ≤ B)
    (hinit : R 0 = contBulkEnergy L F (fun q ↦ φ q 0)) :
    IsContSAVSystem α L T m ε F f V φ R ↔
      (∀ p, ∀ t ∈ Ioc 0 T,
          MeasureTheory.caputoDeriv α 0 (φ p) t =
            m * (ε ^ 2 * laplacian2D (fun q ↦ φ q t) p + f (φ p t))) ∧
        (∀ t ∈ Icc 0 T, R t = contBulkEnergy L F (fun q ↦ φ q t)) := by
  let E1 : ℝ → ℝ := fun t ↦ contBulkEnergy L F (fun q ↦ φ q t)
  constructor
  · rintro ⟨hpde_sav, hR_ode⟩
    let y : ℝ → ℝ := fun t ↦ R t - E1 t
    have hy_cont : ContinuousOn y (Icc 0 T) := hR_cont.sub hE1_cont
    have hy0 : y 0 = 0 := sub_eq_zero.mpr hinit
    have hy_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt y
          ((1 - V (Real.exp (y t))) *
            contBoxInner L (fun q ↦ f (φ q t)) (fun q ↦ deriv (φ q) t)) t := fun t ht ↦ by
      have ht_ioc : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
      have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hR_at := (hR_ode t ht_ioc).hasDerivAt hnhds
      have hE1_at := (hchain t ht_ioc).hasDerivAt hnhds
      have hrat : contESAVRatio L F (fun q ↦ φ q t) (R t) = Real.exp (y t) := by
        rw [contESAVRatio_def, ← Real.exp_sub]
      rw [hrat] at hR_at
      exact (hR_at.sub hE1_at).congr_deriv (by ring)
    have hC_nn : 0 ≤ K1 * Real.exp 1 * B :=
      mul_nonneg (mul_nonneg hV.K1_pos.le (Real.exp_pos 1).le) hB
    have hy_zero : ∀ t ∈ Icc 0 T, y t = 0 :=
      eq_zero_on_Icc_of_deriv_le_abs hC_nn hy_cont
        (fun t ht ↦ (hy_deriv t ht).differentiableAt.hasDerivAt) hy0
        fun t ht hyt ↦ by
          rw [(hy_deriv t ht).deriv, abs_mul, abs_sub_comm]
          have h1 := abs_auxFunctional_exp_sub_one_le hV hyt
          have h2 := hbdd t ht
          calc |V (Real.exp (y t)) - 1| *
                |contBoxInner L (fun q ↦ f (φ q t)) (fun q ↦ deriv (φ q) t)|
              ≤ ((K1 * Real.exp 1) * |y t|) * B :=
                mul_le_mul h1 h2 (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hV.K1_pos.le (Real.exp_pos 1).le) (abs_nonneg _))
            _ = (K1 * Real.exp 1 * B) * |y t| := by ring
    have hRE1 : ∀ t ∈ Icc 0 T, R t = E1 t := fun t ht ↦ sub_eq_zero.mp (hy_zero t ht)
    refine ⟨fun p t ht ↦ ?_, hRE1⟩
    have hEq := hRE1 t ⟨ht.1.le, ht.2⟩
    simpa [E1, hEq, contESAVRatio_self, hV.eval_one] using hpde_sav p t ht
  · rintro ⟨hpde, hRE1⟩
    refine ⟨fun p t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hEq := hRE1 t ⟨ht.1.le, ht.2⟩
      simpa [E1, hEq, contESAVRatio_self, hV.eval_one] using hpde p t ht
    · have hEq := hRE1 t ⟨ht.1.le, ht.2⟩
      rw [hEq, contESAVRatio_self, hV.eval_one, neg_one_mul]
      exact (hchain t ht).congr hRE1 hEq

/-! ### Taylor Accuracy and Explicit Piecewise Cubic Realization -/

/-- **Exact integral Taylor expansion at $z = 1$**: for every $V \in C^2(\mathbb{R})$ satisfying
$V(1) = 1$ and $V'(1) = 0$, $V(z) = 1 + \int_1^z (z - s) V''(s)\,\mathrm{d}s$. -/
theorem auxFunctional_taylor_integral {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V)
    (h1 : V 1 = 1) (hd1 : deriv V 1 = 0) (z : ℝ) :
    V z = 1 + ∫ s in (1 : ℝ)..z, (z - s) * deriv (deriv V) s := by
  obtain ⟨hdiff_V, hcont_dV⟩ := contDiff_one_iff_deriv.mp (hV.of_le (by norm_num))
  obtain ⟨hdiff_dV, hcont_ddV⟩ := contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hV).2.2
  have hu : ∀ s ∈ [[(1 : ℝ), z]], HasDerivAt (fun t ↦ z - t) (-1) s := fun s _ ↦
    ((hasDerivAt_const s z).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hv : ∀ s ∈ [[(1 : ℝ), z]], HasDerivAt (deriv V) (deriv (deriv V) s) s :=
    fun s _ ↦ (hdiff_dV s).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (continuous_const.intervalIntegrable 1 z) (hcont_ddV.intervalIntegrable 1 z)
  have hftc : ∫ s in (1 : ℝ)..z, deriv V s = V z - V 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hdiff_V s).hasDerivAt)
      (hcont_dV.intervalIntegrable 1 z)
  have hneg : ∫ s in (1 : ℝ)..z, (-1 : ℝ) * deriv V s = -(V z - V 1) := by
    simp_rw [neg_one_mul, intervalIntegral.integral_neg, hftc]
  rw [sub_self, zero_mul, hd1, mul_zero, sub_zero, zero_sub, hneg, neg_neg, h1] at hibp
  linarith

/-- **Quadratic Taylor bound near $z = 1$ under $C^1 \cap W^{2, \infty}$ regularity**: if
$V \in C^1(\mathbb{R})$ satisfies $V(1) = 1$, $V'(1) = 0$, and $V'$ is globally $L$-Lipschitz,
then $|V(z) - 1| \le \frac{L}{2}(z - 1)^2$ for every $z \in \mathbb{R}$. -/
theorem auxFunctional_taylor_bound {V : ℝ → ℝ} {L : ℝ} (hV : ContDiff ℝ 1 V)
    (h1 : V 1 = 1) (hd1 : deriv V 1 = 0)
    (hlip : ∀ z₁ z₂, |deriv V z₁ - deriv V z₂| ≤ L * |z₁ - z₂|) (z : ℝ) :
    |V z - 1| ≤ (L / 2) * (z - 1) ^ 2 := by
  obtain ⟨hdiff_V, hcont_dV⟩ := contDiff_one_iff_deriv.mp hV
  have hd_le : ∀ s, |deriv V s| ≤ L * |s - 1| := fun s ↦ by simpa [hd1] using hlip s 1
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hdiff_V s).hasDerivAt)
    (hcont_dV.intervalIntegrable 1 z)
  rw [h1] at hftc0
  rw [← hftc0]
  rcases le_total 1 z with h1z | hz1
  · calc |∫ s in (1 : ℝ)..z, deriv V s|
        ≤ ∫ s in (1 : ℝ)..z, |deriv V s| := intervalIntegral.abs_integral_le_integral_abs h1z
      _ ≤ ∫ s in (1 : ℝ)..z, L * (s - 1) :=
          intervalIntegral.integral_mono_on h1z
            ((continuous_abs.comp hcont_dV).intervalIntegrable 1 z)
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 1 z)
            fun s hs ↦ by rw [← abs_of_nonneg (sub_nonneg.mpr hs.1)]; exact hd_le s
      _ = (L / 2) * (z - 1) ^ 2 := by
          have hd_q : ∀ s ∈ [[(1 : ℝ), z]],
              HasDerivAt (fun t : ℝ ↦ (L / 2) * (t - 1) ^ 2) (L * (s - 1)) s := fun s _ ↦
            (((hasDerivAt_pow 2 (s - 1)).comp s ((hasDerivAt_id' s).sub_const 1)).const_mul
              (L / 2)).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_q
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 1 z)]
          ring
  · rw [intervalIntegral.integral_symm z 1, abs_neg]
    calc |∫ s in z..(1 : ℝ), deriv V s|
        ≤ ∫ s in z..(1 : ℝ), |deriv V s| := intervalIntegral.abs_integral_le_integral_abs hz1
      _ ≤ ∫ s in z..(1 : ℝ), L * (1 - s) :=
          intervalIntegral.integral_mono_on hz1
            ((continuous_abs.comp hcont_dV).intervalIntegrable z 1)
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable z 1)
            fun s hs ↦ by
              rw [← abs_of_nonneg (sub_nonneg.mpr hs.2), abs_sub_comm]; exact hd_le s
      _ = (L / 2) * (z - 1) ^ 2 := by
          have hd_q : ∀ s ∈ [[z, (1 : ℝ)]],
              HasDerivAt (fun t : ℝ ↦ -(L / 2) * (1 - t) ^ 2) (L * (1 - s)) s := by
            intro s _
            have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
              ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
            have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - s) * -1) s := by
              have hc := (hasDerivAt_pow 2 (1 - s)).comp s hsub
              exact hc.congr_deriv (by ring)
            exact (hpow.const_mul (-(L / 2))).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_q
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable z 1)]
          ring

/-- Every auxiliary functional satisfying `IsAuxFunctional` admits a global quadratic bound
$|V(z) - 1| \le C (z - 1)^2$ around $z = 1$. -/
theorem IsAuxFunctional.exists_quadratic_bound {V : ℝ → ℝ} {K1 K2 : ℝ}
    (hV : IsAuxFunctional V K1 K2) : ∃ C ≥ 0, ∀ z, |V z - 1| ≤ C * (z - 1) ^ 2 := by
  obtain ⟨L, hL, hlip⟩ := hV.exists_deriv_lipschitz
  exact ⟨L / 2, div_nonneg hL zero_le_two,
    auxFunctional_taylor_bound hV.contDiff hV.eval_one hV.deriv_one hlip⟩

/-- Explicit compactly supported piecewise cubic Hermite auxiliary functional on $\mathbb{R}$:
$0$ on $(-\infty, 0] \cup [2, \infty)$, $-8z^3 + 7z^2$ on $(0, 1/2)$, $2z - z^2$ on
$[1/2, 3/2]$, and $8z^3 - 41z^2 + 68z - 36$ on $(3/2, 2)$. -/
noncomputable def cutOffAuxFunctional (z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else if z < 1 / 2 then -8 * z ^ 3 + 7 * z ^ 2
  else if z ≤ 3 / 2 then 2 * z - z ^ 2
  else if z < 2 then 8 * z ^ 3 - 41 * z ^ 2 + 68 * z - 36
  else 0

/-- Piecewise definition of `cutOffAuxFunctional`. -/
lemma cutOffAuxFunctional_def (z : ℝ) :
    cutOffAuxFunctional z =
      if z ≤ 0 then 0
      else if z < 1 / 2 then -8 * z ^ 3 + 7 * z ^ 2
      else if z ≤ 3 / 2 then 2 * z - z ^ 2
      else if z < 2 then 8 * z ^ 3 - 41 * z ^ 2 + 68 * z - 36
      else 0 := (rfl)

private lemma cutOff_le_zero {z : ℝ} (h : z ≤ 0) : cutOffAuxFunctional z = 0 := by
  rw [cutOffAuxFunctional]; split_ifs; linarith

private lemma cutOff_Icc1 {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    cutOffAuxFunctional z = -8 * z ^ 3 + 7 * z ^ 2 := by
  rw [cutOffAuxFunctional]
  split_ifs
  · have hz : z = 0 := by linarith
    rw [hz]; norm_num
  · rfl
  · have hz : z = 1 / 2 := by linarith
    rw [hz]; norm_num
  · linarith
  · linarith

private lemma cutOff_Icc2 {z : ℝ} (h1 : 1 / 2 ≤ z) (h2 : z ≤ 3 / 2) :
    cutOffAuxFunctional z = 2 * z - z ^ 2 := by
  rw [cutOffAuxFunctional]; split_ifs <;> first | rfl | linarith

private lemma cutOff_Icc3 {z : ℝ} (h2 : 3 / 2 ≤ z) (h3 : z ≤ 2) :
    cutOffAuxFunctional z = 8 * z ^ 3 - 41 * z ^ 2 + 68 * z - 36 := by
  rw [cutOffAuxFunctional]
  split_ifs
  · linarith
  · linarith
  · have hz : z = 3 / 2 := by linarith
    rw [hz]; norm_num
  · rfl
  · have hz : z = 2 := by linarith
    rw [hz]; norm_num

private lemma cutOff_ge_two {z : ℝ} (h : 2 ≤ z) : cutOffAuxFunctional z = 0 := by
  rw [cutOffAuxFunctional]; split_ifs <;> first | rfl | linarith

/-- Value normalization $V(1) = 1$ for `cutOffAuxFunctional`. -/
@[simp] theorem cutOffAuxFunctional_one : cutOffAuxFunctional 1 = 1 := by
  rw [cutOff_Icc2 (by norm_num) (by norm_num)]; norm_num

/-- Reflection symmetry $V(2 - z) = V(z)$ of `cutOffAuxFunctional` around $z = 1$. -/
theorem cutOffAuxFunctional_symm (z : ℝ) :
    cutOffAuxFunctional (2 - z) = cutOffAuxFunctional z := by
  rcases le_or_gt z 0 with h0 | h0
  · rw [cutOff_ge_two (by linarith), cutOff_le_zero h0]
  · rcases le_or_gt z (1 / 2) with h1 | h1
    · rw [cutOff_Icc3 (by linarith) (by linarith), cutOff_Icc1 h0.le h1]; ring
    · rcases le_or_gt z (3 / 2) with h2 | h2
      · rw [cutOff_Icc2 (by linarith) (by linarith), cutOff_Icc2 h1.le h2]; ring
      · rcases le_or_gt z 2 with h3 | h3
        · rw [cutOff_Icc1 (by linarith) (by linarith), cutOff_Icc3 h2.le h3]; ring
        · rw [cutOff_le_zero (by linarith), cutOff_ge_two h3.le]

private noncomputable def cutOffAuxDeriv (z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else if z < 1 / 2 then -24 * z ^ 2 + 14 * z
  else if z ≤ 3 / 2 then 2 - 2 * z
  else if z < 2 then 24 * z ^ 2 - 82 * z + 68
  else 0

private lemma cutOffDeriv_le_zero {z : ℝ} (h : z ≤ 0) : cutOffAuxDeriv z = 0 := by
  rw [cutOffAuxDeriv]; split_ifs; linarith

private lemma cutOffDeriv_Icc1 {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    cutOffAuxDeriv z = -24 * z ^ 2 + 14 * z := by
  rw [cutOffAuxDeriv]
  split_ifs
  · have hz : z = 0 := by linarith
    rw [hz]; norm_num
  · rfl
  · have hz : z = 1 / 2 := by linarith
    rw [hz]; norm_num
  · linarith
  · linarith

private lemma cutOffDeriv_Icc2 {z : ℝ} (h1 : 1 / 2 ≤ z) (h2 : z ≤ 3 / 2) :
    cutOffAuxDeriv z = 2 - 2 * z := by
  rw [cutOffAuxDeriv]; split_ifs <;> first | rfl | linarith

private lemma cutOffDeriv_Icc3 {z : ℝ} (h2 : 3 / 2 ≤ z) (h3 : z ≤ 2) :
    cutOffAuxDeriv z = 24 * z ^ 2 - 82 * z + 68 := by
  rw [cutOffAuxDeriv]
  split_ifs
  · linarith
  · linarith
  · have hz : z = 3 / 2 := by linarith
    rw [hz]; norm_num
  · rfl
  · have hz : z = 2 := by linarith
    rw [hz]; norm_num

private lemma cutOffDeriv_ge_two {z : ℝ} (h : 2 ≤ z) : cutOffAuxDeriv z = 0 := by
  rw [cutOffAuxDeriv]; split_ifs <;> first | rfl | linarith

private lemma hasDerivAt_of_eq_on_Ioc_Ico {f g₁ g₂ : ℝ → ℝ} {b a c L : ℝ}
    (hba : b < a) (hac : a < c)
    (hg₁ : ∀ x ∈ Ioc b a, f x = g₁ x) (hg₂ : ∀ x ∈ Ico a c, f x = g₂ x)
    (hd₁ : HasDerivAt g₁ L a) (hd₂ : HasDerivAt g₂ L a) :
    HasDerivAt f L a := by
  have hleft : HasDerivWithinAt f L (Iic a) a := by
    refine hd₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hg₁ a ⟨hba, le_rfl⟩)
    filter_upwards [inter_mem_nhdsWithin (Iic a) (Ioo_mem_nhds hba hac)] with x hx
    exact hg₁ x ⟨hx.2.1, hx.1⟩
  have hright : HasDerivWithinAt f L (Ici a) a := by
    refine hd₂.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hg₂ a ⟨le_rfl, hac⟩)
    filter_upwards [inter_mem_nhdsWithin (Ici a) (Ioo_mem_nhds hba hac)] with x hx
    exact hg₂ x ⟨hx.1, hx.2.2⟩
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact hleft.union hright

private lemma hasDerivAt_poly1 (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -8 * x ^ 3 + 7 * x ^ 2) (-24 * z ^ 2 + 14 * z) z :=
  (((hasDerivAt_pow 3 z).const_mul (-8)).add ((hasDerivAt_pow 2 z).const_mul 7)).congr_deriv
    (by ring)

private lemma hasDerivAt_poly2 (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2) (2 - 2 * z) z :=
  (((hasDerivAt_id' z).const_mul (2 : ℝ)).sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)

private lemma hasDerivAt_poly3 (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 8 * x ^ 3 - 41 * x ^ 2 + 68 * x - 36)
      (24 * z ^ 2 - 82 * z + 68) z :=
  (((((hasDerivAt_pow 3 z).const_mul 8).sub ((hasDerivAt_pow 2 z).const_mul 41)).add
    ((hasDerivAt_id' z).const_mul (68 : ℝ))).sub_const 36).congr_deriv (by ring)

private lemma hasDerivAt_cutOffAuxFunctional (z : ℝ) :
    HasDerivAt cutOffAuxFunctional (cutOffAuxDeriv z) z := by
  rcases lt_trichotomy z 0 with hz0 | rfl | hz0
  · rw [cutOffDeriv_le_zero hz0.le]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz0] with x (hx : x < 0) using cutOff_le_zero hx.le
  · rw [cutOffDeriv_le_zero le_rfl]
    exact hasDerivAt_of_eq_on_Ioc_Ico (b := -1) (c := 1 / 2) (by norm_num) (by norm_num)
      (fun x hx ↦ cutOff_le_zero hx.2) (fun x hx ↦ cutOff_Icc1 hx.1 hx.2.le)
      (hasDerivAt_const 0 0) ((hasDerivAt_poly1 0).congr_deriv (by norm_num))
  · rcases lt_trichotomy z (1 / 2) with hz12 | rfl | hz12
    · rw [cutOffDeriv_Icc1 hz0.le hz12.le]
      refine (hasDerivAt_poly1 z).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz0 hz12] with x hx using cutOff_Icc1 hx.1.le hx.2.le
    · rw [cutOffDeriv_Icc2 le_rfl (by norm_num)]
      exact hasDerivAt_of_eq_on_Ioc_Ico (b := 0) (c := 3 / 2) (by norm_num) (by norm_num)
        (fun x hx ↦ cutOff_Icc1 hx.1.le hx.2) (fun x hx ↦ cutOff_Icc2 hx.1 hx.2.le)
        ((hasDerivAt_poly1 (1 / 2)).congr_deriv (by norm_num)) (hasDerivAt_poly2 (1 / 2))
    · rcases lt_trichotomy z (3 / 2) with hz32 | rfl | hz32
      · rw [cutOffDeriv_Icc2 hz12.le hz32.le]
        refine (hasDerivAt_poly2 z).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hz12 hz32] with x hx using cutOff_Icc2 hx.1.le hx.2.le
      · rw [cutOffDeriv_Icc2 (by norm_num) le_rfl]
        exact hasDerivAt_of_eq_on_Ioc_Ico (b := 1 / 2) (c := 2) (by norm_num) (by norm_num)
          (fun x hx ↦ cutOff_Icc2 hx.1.le hx.2) (fun x hx ↦ cutOff_Icc3 hx.1 hx.2.le)
          (hasDerivAt_poly2 (3 / 2)) ((hasDerivAt_poly3 (3 / 2)).congr_deriv (by norm_num))
      · rcases lt_trichotomy z 2 with hz2 | rfl | hz2
        · rw [cutOffDeriv_Icc3 hz32.le hz2.le]
          refine (hasDerivAt_poly3 z).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hz32 hz2] with x hx using cutOff_Icc3 hx.1.le hx.2.le
        · rw [cutOffDeriv_ge_two le_rfl]
          exact hasDerivAt_of_eq_on_Ioc_Ico (b := 3 / 2) (c := 3) (by norm_num) (by norm_num)
            (fun x hx ↦ cutOff_Icc3 hx.1.le hx.2) (fun x hx ↦ cutOff_ge_two hx.1)
            ((hasDerivAt_poly3 2).congr_deriv (by norm_num)) (hasDerivAt_const 2 0)
        · rw [cutOffDeriv_ge_two hz2.le]
          refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hz2] with x (hx : 2 < x) using cutOff_ge_two hx.le

private lemma deriv_cutOffAuxFunctional_eq : deriv cutOffAuxFunctional = cutOffAuxDeriv :=
  funext fun z ↦ (hasDerivAt_cutOffAuxFunctional z).deriv

private lemma lipschitz_glue_ub {g : ℝ → ℝ} {c d K : ℝ}
    (h1 : ∀ a b, a ≤ b → b ≤ c → |g b - g a| ≤ K * (b - a))
    (h2 : ∀ a b, c ≤ a → a ≤ b → b ≤ d → |g b - g a| ≤ K * (b - a)) :
    ∀ a b, a ≤ b → b ≤ d → |g b - g a| ≤ K * (b - a) := by
  intro a b hab hbd
  rcases le_or_gt b c with hbc | hcb
  · exact h1 a b hab hbc
  · rcases le_or_gt c a with hca | hac
    · exact h2 a b hca hab hbd
    · calc |g b - g a| = |(g b - g c) + (g c - g a)| := by ring_nf
        _ ≤ |g b - g c| + |g c - g a| := abs_add_le _ _
        _ ≤ K * (b - c) + K * (c - a) :=
            add_le_add (h2 c b le_rfl hcb.le hbd) (h1 a c hac.le le_rfl)
        _ = K * (b - a) := by ring

private lemma cutOffAuxDeriv_lipschitz :
    ∀ z₁ z₂, |cutOffAuxDeriv z₁ - cutOffAuxDeriv z₂| ≤ 14 * |z₁ - z₂| := by
  have hp0 : ∀ a b, a ≤ b → b ≤ 0 → |cutOffAuxDeriv b - cutOffAuxDeriv a| ≤ 14 * (b - a) :=
    fun a b hab hb0 ↦ by
      rw [cutOffDeriv_le_zero hb0, cutOffDeriv_le_zero (hab.trans hb0), sub_self, abs_zero]
      linarith
  have hp1 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
      |cutOffAuxDeriv b - cutOffAuxDeriv a| ≤ 14 * (b - a) := fun a b ha0 hab hb12 ↦ by
    rw [cutOffDeriv_Icc1 (ha0.trans hab) hb12, cutOffDeriv_Icc1 ha0 (hab.trans hb12), abs_le]
    constructor <;> nlinarith
  have hp2 : ∀ a b, 1 / 2 ≤ a → a ≤ b → b ≤ 3 / 2 →
      |cutOffAuxDeriv b - cutOffAuxDeriv a| ≤ 14 * (b - a) := fun a b ha12 hab hb32 ↦ by
    rw [cutOffDeriv_Icc2 (ha12.trans hab) hb32, cutOffDeriv_Icc2 ha12 (hab.trans hb32), abs_le]
    constructor <;> linarith
  have hp3 : ∀ a b, 3 / 2 ≤ a → a ≤ b → b ≤ 2 →
      |cutOffAuxDeriv b - cutOffAuxDeriv a| ≤ 14 * (b - a) := fun a b ha32 hab hb2 ↦ by
    rw [cutOffDeriv_Icc3 (ha32.trans hab) hb2, cutOffDeriv_Icc3 ha32 (hab.trans hb2), abs_le]
    constructor <;> nlinarith
  have h03 := lipschitz_glue_ub (lipschitz_glue_ub (lipschitz_glue_ub hp0 hp1) hp2) hp3
  have hall : ∀ a b, a ≤ b → |cutOffAuxDeriv b - cutOffAuxDeriv a| ≤ 14 * (b - a) := by
    intro a b hab
    rcases le_or_gt b 2 with hb2 | hb2
    · exact h03 a b hab hb2
    · rcases le_or_gt 2 a with ha2 | ha2
      · rw [cutOffDeriv_ge_two (ha2.trans hab), cutOffDeriv_ge_two ha2, sub_self, abs_zero]
        linarith
      · calc |cutOffAuxDeriv b - cutOffAuxDeriv a|
            = |(cutOffAuxDeriv b - cutOffAuxDeriv 2) + (cutOffAuxDeriv 2 - cutOffAuxDeriv a)| := by
              ring_nf
          _ ≤ |cutOffAuxDeriv b - cutOffAuxDeriv 2| + |cutOffAuxDeriv 2 - cutOffAuxDeriv a| :=
              abs_add_le _ _
          _ ≤ 0 + 14 * (2 - a) := add_le_add
              (by rw [cutOffDeriv_ge_two hb2.le, cutOffDeriv_ge_two le_rfl, sub_self, abs_zero])
              (h03 a 2 ha2.le le_rfl)
          _ ≤ 14 * (b - a) := by linarith
  intro z₁ z₂
  rcases le_total z₁ z₂ with h12 | h21
  · rw [abs_sub_comm, abs_sub_comm z₁ z₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hall z₁ z₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hall z₂ z₁ h21

private lemma continuous_cutOffAuxDeriv : Continuous cutOffAuxDeriv := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / 15, by positivity, fun w hw ↦ ?_⟩
  rw [Real.dist_eq] at hw ⊢
  linarith [cutOffAuxDeriv_lipschitz w z, abs_nonneg (w - z)]

/-- At $z = 1$, the derivative of `cutOffAuxFunctional` vanishes. -/
@[simp] theorem cutOffAuxFunctional_deriv_one : deriv cutOffAuxFunctional 1 = 0 := by
  rw [deriv_cutOffAuxFunctional_eq, cutOffDeriv_Icc2 (by norm_num) (by norm_num)]; norm_num

/-- At $z = 7 / 24 \in (0, 1 / 2)$, $|V'(7 / 24)| = 49 / 24$, showing that $K_1 = 49 / 24$ is
sharp for `cutOffAuxFunctional`. -/
theorem cutOffAuxFunctional_deriv_seven_twentyfourths :
    |deriv cutOffAuxFunctional (7 / 24)| = 49 / 24 := by
  rw [deriv_cutOffAuxFunctional_eq, cutOffDeriv_Icc1 (by norm_num) (by norm_num)]; norm_num

private lemma cutOffAuxDeriv_abs_le (z : ℝ) : |cutOffAuxDeriv z| ≤ 49 / 24 := by
  simp only [cutOffAuxDeriv]
  split_ifs with h0 h12 h32 h2
  · norm_num
  · rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (24 * z - 7)], by nlinarith [sq_nonneg (24 * z - 7)]⟩
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (24 * z - 41)], by nlinarith [sq_nonneg (24 * z - 41)]⟩
  · norm_num

private lemma cutOffAuxFunctional_monotoneOn_Iic_one :
    MonotoneOn cutOffAuxFunctional (Iic 1) := by
  have hdiff : Differentiable ℝ cutOffAuxFunctional :=
    fun z ↦ (hasDerivAt_cutOffAuxFunctional z).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Iic 1) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  rw [interior_Iic, deriv_cutOffAuxFunctional_eq]
  intro z (hz : z < 1)
  simp only [cutOffAuxDeriv]
  split_ifs <;> nlinarith

private lemma cutOffAuxFunctional_eq_one_sub_abs (z : ℝ) :
    cutOffAuxFunctional z = cutOffAuxFunctional (1 - |z - 1|) := by
  rcases le_total z 1 with hz | hz
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz), sub_sub_cancel]
  · rw [abs_of_nonneg (sub_nonneg.mpr hz), show 1 - (z - 1) = 2 - z by ring,
      cutOffAuxFunctional_symm]

/-- The explicit piecewise cubic Hermite functional `cutOffAuxFunctional` satisfies
`IsAuxFunctional` with sharp constants $K_1 = 49 / 24$ and $K_2 = 1$. -/
theorem cutOffAuxFunctional_isAuxFunctional :
    IsAuxFunctional cutOffAuxFunctional (49 / 24) 1 := by
  have hdiff : Differentiable ℝ cutOffAuxFunctional :=
    fun z ↦ (hasDerivAt_cutOffAuxFunctional z).differentiableAt
  have hc1 : ContDiff ℝ 1 cutOffAuxFunctional := by
    rw [contDiff_one_iff_deriv, deriv_cutOffAuxFunctional_eq]
    exact ⟨hdiff, continuous_cutOffAuxDeriv⟩
  have hmono := cutOffAuxFunctional_monotoneOn_Iic_one
  have h0 : cutOffAuxFunctional 0 = 0 := cutOff_le_zero le_rfl
  have hbounds : ∀ z, 0 ≤ cutOffAuxFunctional z ∧ cutOffAuxFunctional z ≤ 1 := fun z ↦ by
    rw [cutOffAuxFunctional_eq_one_sub_abs z]
    set w := 1 - |z - 1|
    have hw1 : w ≤ 1 := sub_le_self 1 (abs_nonneg _)
    have hup : cutOffAuxFunctional w ≤ 1 := cutOffAuxFunctional_one ▸ hmono hw1 le_rfl hw1
    rcases le_or_gt w 0 with hw0 | hw0
    · exact ⟨(cutOff_le_zero hw0).ge, hup⟩
    · exact ⟨h0 ▸ hmono (by norm_num) hw1 hw0.le, hup⟩
  refine ⟨⟨hc1, cutOffAuxFunctional_one, cutOffAuxFunctional_deriv_one, by norm_num, ?_, ?_⟩,
    ⟨zero_lt_one, hbounds⟩, fun z₁ z₂ hz ↦ ?_⟩
  · intro z; rw [deriv_cutOffAuxFunctional_eq]; exact cutOffAuxDeriv_abs_le z
  · refine ⟨14, by norm_num, fun z₁ z₂ ↦ ?_⟩
    rw [deriv_cutOffAuxFunctional_eq]; exact cutOffAuxDeriv_lipschitz z₁ z₂
  · have hle : cutOffAuxFunctional z₂ ≤ cutOffAuxFunctional z₁ := by
      rw [cutOffAuxFunctional_eq_one_sub_abs z₁, cutOffAuxFunctional_eq_one_sub_abs z₂]
      exact hmono (sub_le_self 1 (abs_nonneg _)) (sub_le_self 1 (abs_nonneg _)) (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hbounds z₁).2),
      abs_sub_comm (cutOffAuxFunctional z₂) 1, abs_of_nonneg (sub_nonneg.mpr (hbounds z₂).2)]
    linarith

end Papers.arxiv_2508_19965
