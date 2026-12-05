/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23249.EnergyFunctionals

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasi-Static Minimization and Extrapolated Energy Convexity

Formalization of the discrete quasi-static minimization problem (`\label{form1}`,
`\eqref{eq_min_con}`, lines 395–408) and the extrapolated energy convexity analysis
(Proposition `\label{eq:prop_energy}`, lines 409–415) of Fernando and Mallikarjunaiah
(`arXiv:2506.23249v1`, `P2-MPF-SMM.tex`).

## Main declarations

- **Quasi-static formulation (`\label{form1}`)**: `admissibleH1Phi`, `IsFormulation1InitStep`,
  `isFormulation1InitStep_iff_real`, `IsFormulation1Step`,
  `constXiTotalEnergyEN_eq_ofReal_of_ne_top`, `constXiTotalEnergyEN_eq_ofReal_of_beta_pos`,
  `isFormulation1Step_iff_real`, `isFormulation1Step_iff_real_of_beta_pos`,
  `IsFormulation1Sequence`, `IsFormulation1Sequence.varphi_le_one_ae`.
- **Extrapolated energy & non-convexity (`\label{eq:prop_energy}`)**: `extrapolatedEnergy`,
  `not_convexOn_extrapolatedEnergy_of_beta_pos`,
  `not_convexOn_extrapolatedEnergy_unitSquareOpen`.
- **Repaired convexity**: `convexOn_at1SurfaceEnergy`, `convexOn_extrapolatedEnergy_varphi`,
  `convexOn_extrapolatedEnergy_of_beta_eq_zero`, `monotoneOn_convexOn_regKernel`,
  `convexOn_regKernel_smallBall`, `convexOn_extrapolatedEnergy_smallGradient`,
  `convexOn_extrapolatedEnergy_smallGradient_of_ae_bdd`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- `\label{form1}` and `\eqref{eq_min_con}` (lines 397–407): `admissibleH1Phi`,
  `IsFormulation1InitStep`, `IsFormulation1Step`, `isFormulation1Step_iff_real`,
  `IsFormulation1Sequence`.
- `\label{eq:prop_energy}` (lines 409–415): `extrapolatedEnergy`,
  `not_convexOn_extrapolatedEnergy_of_beta_pos`, `not_convexOn_extrapolatedEnergy_unitSquareOpen`,
  `convexOn_at1SurfaceEnergy`, `convexOn_extrapolatedEnergy_varphi`,
  `convexOn_extrapolatedEnergy_of_beta_eq_zero`, `monotoneOn_convexOn_regKernel`,
  `convexOn_regKernel_smallBall`, `convexOn_extrapolatedEnergy_smallGradient`,
  `convexOn_extrapolatedEnergy_smallGradient_of_ae_bdd`.

## Formalization notes

1. In `\label{eq:prop_energy}` (lines 409–415), `E_\xi(\Phi, \varphi)` with fixed
   `\overline{\varphi}` is claimed convex. Convexity holds unconditionally in `\varphi` alone
   (`convexOn_extrapolatedEnergy_varphi`), jointly when `\beta = 0` and
   `\overline{\varphi} \in L^\infty` (`convexOn_extrapolatedEnergy_of_beta_eq_zero`), and on the
   small-gradient subset
   `(2\alpha + 1)\beta^\alpha \mathrm{degrad}_\kappa(\overline{\varphi})^\alpha`
   `\|\nabla \Phi\|^{2\alpha} \le 1` (`convexOn_extrapolatedEnergy_smallGradient`), whereas on
   `H^1(\Omega) \times H^1(\Omega)` joint convexity fails whenever `\beta > 0`, `\mu > 0`,
   `\alpha > 0`, `0 < \kappa \le 1` on any bounded nonempty open domain
   (`not_convexOn_extrapolatedEnergy_of_beta_pos`).
2. Line 404 writes `\varphi(x, t_k)` without subscript `\xi` and omits the closing parenthesis
   in `E_\xi(\hat{\Phi}, \hat{\varphi} : ...)`; line 405 writes `\partial_t \hat{\varphi} \le 0`
   for the discrete step constraint `\hat{\varphi} \le \varphi_\xi(\cdot, t_{k-1})`.
-/

namespace Papers.arxiv_2506_23249

@[expose] public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-- The open unit square has finite Lebesgue measure. -/
local instance instIsFiniteMeasureUnitSquareOpen :
    IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩

private lemma value_const_ae {Ω : Opens PlanarE2}
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (c : ℝ) :
    (TauCeti.W1p.value (TauCeti.W1p.const c : H1Space Ω) : PlanarE2 → ℝ) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun _ ↦ c := by
  rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ c

private lemma gradient_combo_ae {Ω : Opens PlanarE2} (a b : ℝ) (u v : H1Space Ω) :
    (TauCeti.W1p.gradient (a • u + b • v) : PlanarE2 → PlanarE2) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun x ↦ a • TauCeti.W1p.gradient u x + b • TauCeti.W1p.gradient v x := by
  have h : TauCeti.W1p.gradient (a • u + b • v) =
      a • TauCeti.W1p.gradient u + b • TauCeti.W1p.gradient v := by
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  rw [h]
  filter_upwards [Lp.coeFn_add (a • TauCeti.W1p.gradient u) (b • TauCeti.W1p.gradient v),
    Lp.coeFn_smul a (TauCeti.W1p.gradient u), Lp.coeFn_smul b (TauCeti.W1p.gradient v)] with
    x ha hb hc
  rw [ha, Pi.add_apply, hb, hc, Pi.smul_apply, Pi.smul_apply]

private lemma value_combo_ae {Ω : Opens PlanarE2} (a b : ℝ) (u v : H1Space Ω) :
    (TauCeti.W1p.value (a • u + b • v) : PlanarE2 → ℝ) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun x ↦ a * TauCeti.W1p.value u x + b * TauCeti.W1p.value v x := by
  have h : TauCeti.W1p.value (a • u + b • v) =
      a • TauCeti.W1p.value u + b • TauCeti.W1p.value v := by
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  rw [h]
  filter_upwards [Lp.coeFn_add (a • TauCeti.W1p.value u) (b • TauCeti.W1p.value v),
    Lp.coeFn_smul a (TauCeti.W1p.value u), Lp.coeFn_smul b (TauCeti.W1p.value v)] with x ha hb hc
  rw [ha, Pi.add_apply, hb, hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma aestronglyMeasurable_regElasticIntegrand {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ : H1Space Ω) :
    AEStronglyMeasurable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x))
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : PlanarE2 × ℝ ↦ regElasticIntegrand μ α β κ z.1 z.2) := by
    simp_rw [regElasticIntegrand_def, regStrainDensity_def, degrad_def]
    have hd : Measurable (fun z : PlanarE2 × ℝ ↦ (1 - κ) * z.2 ^ 2 + κ) :=
      (measurable_const.mul (measurable_snd.pow_const 2)).add measurable_const
    exact (measurable_const.mul hd).mul (((measurable_norm.comp measurable_fst).pow_const 2).div
      ((measurable_const.add ((measurable_const.mul (hd.pow_const α)).mul
        ((measurable_norm.comp measurable_fst).pow_const _))).pow_const _))
  exact (hm.comp_aemeasurable ((Lp.memLp (TauCeti.W1p.gradient Φ)).aestronglyMeasurable.prodMk
    (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable).aemeasurable).aestronglyMeasurable

/-! ### Discrete Quasi-Static Formulation -/

section Formulation1

/-- Admissible `H¹(Ω)` Airy stress functions matching the Dirichlet datum `g` a.e. on `Ω_D`. -/
def admissibleH1Phi (Ω Ω_D : Opens PlanarE2) (g : H1Space Ω) : Set (H1Space Ω) :=
  {Φ | (TauCeti.W1p.value Φ : PlanarE2 → ℝ) =ᵐ[volume.restrict (Ω_D : Set PlanarE2)]
    TauCeti.W1p.value g}

/-- Defining formula for `admissibleH1Phi`. -/
theorem admissibleH1Phi_def (Ω Ω_D : Opens PlanarE2) (g : H1Space Ω) :
    admissibleH1Phi Ω Ω_D g = {Φ | (TauCeti.W1p.value Φ : PlanarE2 → ℝ) =ᵐ[
      volume.restrict (Ω_D : Set PlanarE2)] TauCeti.W1p.value g} := rfl

/-- Membership characterization for `admissibleH1Phi`. -/
@[simp, grind =] theorem mem_admissibleH1Phi_iff {Ω Ω_D : Opens PlanarE2} {g Φ : H1Space Ω} :
    Φ ∈ admissibleH1Phi Ω Ω_D g ↔ (TauCeti.W1p.value Φ : PlanarE2 → ℝ) =ᵐ[
      volume.restrict (Ω_D : Set PlanarE2)] TauCeti.W1p.value g := Iff.rfl

/-- Every `g ∈ H¹(Ω)` belongs to `admissibleH1Phi Ω Ω_D g`. -/
theorem self_mem_admissibleH1Phi (Ω Ω_D : Opens PlanarE2) (g : H1Space Ω) :
    g ∈ admissibleH1Phi Ω Ω_D g := by rw [mem_admissibleH1Phi_iff]

/-- `admissibleH1Phi` depends only on the a.e. equivalence class of `g` on `Ω_D`. -/
theorem admissibleH1Phi_congr_ae {Ω Ω_D : Opens PlanarE2} {g₁ g₂ : H1Space Ω}
    (h : (TauCeti.W1p.value g₁ : PlanarE2 → ℝ) =ᵐ[volume.restrict (Ω_D : Set PlanarE2)]
      TauCeti.W1p.value g₂) : admissibleH1Phi Ω Ω_D g₁ = admissibleH1Phi Ω Ω_D g₂ := by
  ext Φ; rw [mem_admissibleH1Phi_iff, mem_admissibleH1Phi_iff]
  exact ⟨fun hΦ ↦ hΦ.trans h, fun hΦ ↦ hΦ.trans h.symm⟩

/-- When `Ω ≤ Ω_D`, the Dirichlet condition fixes `Φ = g` uniquely in `H¹(Ω)`. -/
theorem admissibleH1Phi_eq_singleton_of_le {Ω Ω_D : Opens PlanarE2} (hΩ : Ω ≤ Ω_D)
    (g : H1Space Ω) : admissibleH1Phi Ω Ω_D g = {g} := by
  ext Φ
  refine ⟨fun hΦ ↦ ?_, fun hΦ ↦ by rw [Set.mem_singleton_iff.1 hΦ, mem_admissibleH1Phi_iff]⟩
  rw [Set.mem_singleton_iff]
  exact TauCeti.W1p.ext_value (Lp.ext (ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 hΩ) ((mem_admissibleH1Phi_iff).1 hΦ)))

/-- Initial undamaged quasi-static minimization step minimizing `constXiTotalEnergyEN` at
`φ = const 1` over `admissibleH1Phi Ω Ω_D g₀`. -/
def IsFormulation1InitStep (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    (μ α β κ Gc cw xi : ℝ) (g₀ Φ₀ : H1Space Ω) : Prop :=
  Φ₀ ∈ admissibleH1Phi Ω Ω_D g₀ ∧ ∀ Φ ∈ admissibleH1Phi Ω Ω_D g₀,
    constXiTotalEnergyEN μ α β κ Gc cw xi Φ₀ (TauCeti.W1p.const 1) ≤
      constXiTotalEnergyEN μ α β κ Gc cw xi Φ (TauCeti.W1p.const 1)

/-- Defining formula for `IsFormulation1InitStep`. -/
theorem isFormulation1InitStep_def (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    (μ α β κ Gc cw xi : ℝ) (g₀ Φ₀ : H1Space Ω) :
    IsFormulation1InitStep Ω Ω_D μ α β κ Gc cw xi g₀ Φ₀ =
      (Φ₀ ∈ admissibleH1Phi Ω Ω_D g₀ ∧ ∀ Φ ∈ admissibleH1Phi Ω Ω_D g₀,
        constXiTotalEnergyEN μ α β κ Gc cw xi Φ₀ (TauCeti.W1p.const 1) ≤
          constXiTotalEnergyEN μ α β κ Gc cw xi Φ (TauCeti.W1p.const 1)) := rfl

/-- Unfolding characterization of `IsFormulation1InitStep`. -/
@[simp, grind =] theorem isFormulation1InitStep_iff (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    {μ α β κ Gc cw xi : ℝ} {g₀ Φ₀ : H1Space Ω} :
    IsFormulation1InitStep Ω Ω_D μ α β κ Gc cw xi g₀ Φ₀ ↔
      Φ₀ ∈ admissibleH1Phi Ω Ω_D g₀ ∧ ∀ Φ ∈ admissibleH1Phi Ω Ω_D g₀,
        constXiTotalEnergyEN μ α β κ Gc cw xi Φ₀ (TauCeti.W1p.const 1) ≤
          constXiTotalEnergyEN μ α β κ Gc cw xi Φ (TauCeti.W1p.const 1) := Iff.rfl

/-- Real-valued equivalence for `IsFormulation1InitStep` under standard parameter signs. -/
theorem isFormulation1InitStep_iff_real (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi) {g₀ Φ₀ : H1Space Ω} :
    IsFormulation1InitStep Ω Ω_D μ α β κ Gc cw xi g₀ Φ₀ ↔
      Φ₀ ∈ admissibleH1Phi Ω Ω_D g₀ ∧ ∀ Φ ∈ admissibleH1Phi Ω Ω_D g₀,
        constXiTotalEnergy μ α β κ Gc cw xi Φ₀ (TauCeti.W1p.const 1) ≤
          constXiTotalEnergy μ α β κ Gc cw xi Φ (TauCeti.W1p.const 1) := by
  have hΩ : volume (Ω : Set PlanarE2) ≠ ⊤ := by
    simpa [Measure.restrict_apply_univ] using
      measure_ne_top (volume.restrict (Ω : Set PlanarE2)) univ
  have h1 : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space Ω) x ∈ Set.Icc 0 1 :=
    (value_const_ae (Ω := Ω) 1).mono fun _ hx ↦ by rw [hx]; exact ⟨zero_le_one, le_rfl⟩
  have hnn (Φ : H1Space Ω) : 0 ≤ constXiTotalEnergy μ α β κ Gc cw xi Φ (TauCeti.W1p.const 1) := by
    rw [constXiTotalEnergy_def, at1SurfaceEnergy_const_one, mul_zero, add_zero]
    exact regElasticEnergy_nonneg hμ hβ hκ₀ hκ₁ _ _
  simp only [isFormulation1InitStep_iff,
    constXiTotalEnergyEN_eq_ofReal hΩ hμ hα hβ hκ₀ hκ₁ hGc hcw hxi h1]
  exact and_congr Iff.rfl (forall₂_congr fun Φ _ ↦ ENNReal.ofReal_le_ofReal_iff (hnn Φ))

/-- Single quasi-static minimization step minimizing `constXiTotalEnergyEN` over
`Φ ∈ admissibleH1Phi Ω Ω_D g_k` and `φ ≤ φ_prev` a.e. on `Ω`. -/
def IsFormulation1Step (Ω Ω_D : Opens PlanarE2) (μ α β κ Gc cw xi : ℝ)
    (g_k φ_prev Φ_k φ_k : H1Space Ω) : Prop :=
  Φ_k ∈ admissibleH1Phi Ω Ω_D g_k ∧ (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value φ_k x ≤ TauCeti.W1p.value φ_prev x) ∧
    ∀ Φ φ, Φ ∈ admissibleH1Phi Ω Ω_D g_k →
      (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
        TauCeti.W1p.value φ x ≤ TauCeti.W1p.value φ_prev x) →
      constXiTotalEnergyEN μ α β κ Gc cw xi Φ_k φ_k ≤
        constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ

/-- Defining formula for `IsFormulation1Step`. -/
theorem isFormulation1Step_def (Ω Ω_D : Opens PlanarE2) (μ α β κ Gc cw xi : ℝ)
    (g_k φ_prev Φ_k φ_k : H1Space Ω) :
    IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi g_k φ_prev Φ_k φ_k =
      (Φ_k ∈ admissibleH1Phi Ω Ω_D g_k ∧ (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          TauCeti.W1p.value φ_k x ≤ TauCeti.W1p.value φ_prev x) ∧
        ∀ Φ φ, Φ ∈ admissibleH1Phi Ω Ω_D g_k →
          (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
            TauCeti.W1p.value φ x ≤ TauCeti.W1p.value φ_prev x) →
          constXiTotalEnergyEN μ α β κ Gc cw xi Φ_k φ_k ≤
            constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ) := rfl

/-- Unfolding characterization of `IsFormulation1Step`. -/
@[simp, grind =] theorem isFormulation1Step_iff {Ω Ω_D : Opens PlanarE2} {μ α β κ Gc cw xi : ℝ}
    {g_k φ_prev Φ_k φ_k : H1Space Ω} :
    IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi g_k φ_prev Φ_k φ_k ↔
      Φ_k ∈ admissibleH1Phi Ω Ω_D g_k ∧ (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          TauCeti.W1p.value φ_k x ≤ TauCeti.W1p.value φ_prev x) ∧
        ∀ Φ φ, Φ ∈ admissibleH1Phi Ω Ω_D g_k →
          (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
            TauCeti.W1p.value φ x ≤ TauCeti.W1p.value φ_prev x) →
          constXiTotalEnergyEN μ α β κ Gc cw xi Φ_k φ_k ≤
            constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ := Iff.rfl

/-- Agreement `constXiTotalEnergyEN = ENNReal.ofReal constXiTotalEnergy` whenever `φ ≤ 1` a.e.
and the extended-real energy is finite. -/
theorem constXiTotalEnergyEN_eq_ofReal_of_ne_top {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi) {Φ φ : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1)
    (hfin : constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ ≠ ⊤) :
    constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ =
      ENNReal.ofReal (constXiTotalEnergy μ α β κ Gc cw xi Φ φ) := by
  have hreg_ne : regElasticEnergyEN μ α β κ Φ φ ≠ ⊤ := by
    rw [constXiTotalEnergyEN_def] at hfin; exact (ENNReal.add_ne_top.1 hfin).1
  have hint : Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x))
      (volume.restrict (Ω : Set PlanarE2)) := by
    rw [regElasticEnergyEN_def] at hreg_ne
    exact (lintegral_ofReal_ne_top_iff_integrable
      (aestronglyMeasurable_regElasticIntegrand μ α β κ Φ φ)
      (ae_of_all _ fun _ ↦ regElasticIntegrand_nonneg hμ hβ hκ₀ hκ₁ _ _)).1 hreg_ne
  rw [constXiTotalEnergyEN_def, constXiTotalEnergy_def,
    regElasticEnergyEN_eq_ofReal hμ hβ hκ₀ hκ₁ hint,
    at1SurfaceEnergyEN_eq_ofReal hΩ hcw hxi hφ, ← ENNReal.ofReal_mul hGc,
    ENNReal.ofReal_add (regElasticEnergy_nonneg hμ hβ hκ₀ hκ₁ Φ φ)
      (mul_nonneg hGc (at1SurfaceEnergy_nonneg hcw.le hxi hφ))]

/-- Agreement `constXiTotalEnergyEN = ENNReal.ofReal constXiTotalEnergy` for `β > 0` and
`φ ≤ 1` a.e. on a finite-volume domain. -/
theorem constXiTotalEnergyEN_eq_ofReal_of_beta_pos {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 < β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {Φ φ : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1) :
    constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ =
      ENNReal.ofReal (constXiTotalEnergy μ α β κ Gc cw xi Φ φ) := by
  rw [constXiTotalEnergyEN_def, constXiTotalEnergy_def,
    regElasticEnergyEN_eq_ofReal hμ hβ.le hκ₀ hκ₁
      (integrable_regElasticIntegrand_of_beta_pos hΩ hμ hα hβ hκ₀ hκ₁ Φ φ),
    at1SurfaceEnergyEN_eq_ofReal hΩ hcw hxi hφ, ← ENNReal.ofReal_mul hGc,
    ENNReal.ofReal_add (regElasticEnergy_nonneg hμ hβ.le hκ₀ hκ₁ Φ φ)
      (mul_nonneg hGc (at1SurfaceEnergy_nonneg hcw.le hxi hφ))]

/-- Real-valued equivalence for `IsFormulation1Step` when admissible competitors have finite energy
and `φ_prev ≤ 1` a.e. -/
theorem isFormulation1Step_iff_real {Ω Ω_D : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {g_k φ_prev Φ_k φ_k : H1Space Ω}
    (hprev : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ_prev x ≤ 1)
    (hfin : ∀ Φ φ, Φ ∈ admissibleH1Phi Ω Ω_D g_k →
      (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
        TauCeti.W1p.value φ x ≤ TauCeti.W1p.value φ_prev x) →
      constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ ≠ ⊤) :
    IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi g_k φ_prev Φ_k φ_k ↔
      Φ_k ∈ admissibleH1Phi Ω Ω_D g_k ∧ (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          TauCeti.W1p.value φ_k x ≤ TauCeti.W1p.value φ_prev x) ∧
        ∀ Φ φ, Φ ∈ admissibleH1Phi Ω Ω_D g_k →
          (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
            TauCeti.W1p.value φ x ≤ TauCeti.W1p.value φ_prev x) →
          constXiTotalEnergy μ α β κ Gc cw xi Φ_k φ_k ≤
            constXiTotalEnergy μ α β κ Gc cw xi Φ φ := by
  have hle1 (ψ : H1Space Ω) (hψ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value ψ x ≤ TauCeti.W1p.value φ_prev x) :
      ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value ψ x ≤ 1 := by
    filter_upwards [hψ, hprev] with x h1 h2; exact h1.trans h2
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun Φ φ hΦ hφ ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun Φ φ hΦ hφ ↦ ?_⟩⟩
  · have hle := h3 Φ φ hΦ hφ
    rw [constXiTotalEnergyEN_eq_ofReal_of_ne_top hΩ hμ hβ hκ₀ hκ₁ hGc hcw hxi (hle1 φ_k h2)
        (hfin Φ_k φ_k h1 h2),
      constXiTotalEnergyEN_eq_ofReal_of_ne_top hΩ hμ hβ hκ₀ hκ₁ hGc hcw hxi (hle1 φ hφ)
        (hfin Φ φ hΦ hφ)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (regElasticEnergy_nonneg hμ hβ hκ₀ hκ₁ Φ φ)
      (mul_nonneg hGc (at1SurfaceEnergy_nonneg hcw.le hxi (hle1 φ hφ))))).1 hle
  · rw [constXiTotalEnergyEN_eq_ofReal_of_ne_top hΩ hμ hβ hκ₀ hκ₁ hGc hcw hxi (hle1 φ_k h2)
        (hfin Φ_k φ_k h1 h2),
      constXiTotalEnergyEN_eq_ofReal_of_ne_top hΩ hμ hβ hκ₀ hκ₁ hGc hcw hxi (hle1 φ hφ)
        (hfin Φ φ hΦ hφ)]
    exact ENNReal.ofReal_le_ofReal (h3 Φ φ hΦ hφ)

/-- Real-valued equivalence for `IsFormulation1Step` when `β > 0` and `φ_prev ≤ 1` a.e. on a
finite-volume domain. -/
theorem isFormulation1Step_iff_real_of_beta_pos {Ω Ω_D : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 < β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {g_k φ_prev Φ_k φ_k : H1Space Ω}
    (hprev : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ_prev x ≤ 1) :
    IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi g_k φ_prev Φ_k φ_k ↔
      Φ_k ∈ admissibleH1Phi Ω Ω_D g_k ∧ (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          TauCeti.W1p.value φ_k x ≤ TauCeti.W1p.value φ_prev x) ∧
        ∀ Φ φ, Φ ∈ admissibleH1Phi Ω Ω_D g_k →
          (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
            TauCeti.W1p.value φ x ≤ TauCeti.W1p.value φ_prev x) →
          constXiTotalEnergy μ α β κ Gc cw xi Φ_k φ_k ≤
            constXiTotalEnergy μ α β κ Gc cw xi Φ φ := by
  refine isFormulation1Step_iff_real hΩ hμ hβ.le hκ₀ hκ₁ hGc hcw hxi hprev fun Φ φ _ hφ ↦ ?_
  have hφ1 : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1 := by
    filter_upwards [hφ, hprev] with x h1 h2; exact h1.trans h2
  rw [constXiTotalEnergyEN_eq_ofReal_of_beta_pos hΩ hμ hα hβ hκ₀ hκ₁ hGc hcw hxi hφ1]
  exact ENNReal.ofReal_ne_top

/-- Discrete quasi-static minimization sequence over steps `0, …, m` starting from
`φ 0 = const 1`. -/
def IsFormulation1Sequence (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    (μ α β κ Gc cw xi : ℝ) (m : ℕ) (g Φ φ : ℕ → H1Space Ω) : Prop :=
  φ 0 = TauCeti.W1p.const 1 ∧ IsFormulation1InitStep Ω Ω_D μ α β κ Gc cw xi (g 0) (Φ 0) ∧
    ∀ k < m, IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi (g (k + 1)) (φ k) (Φ (k + 1)) (φ (k + 1))

/-- Defining formula for `IsFormulation1Sequence`. -/
theorem isFormulation1Sequence_def (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    (μ α β κ Gc cw xi : ℝ) (m : ℕ) (g Φ φ : ℕ → H1Space Ω) :
    IsFormulation1Sequence Ω Ω_D μ α β κ Gc cw xi m g Φ φ =
      (φ 0 = TauCeti.W1p.const 1 ∧ IsFormulation1InitStep Ω Ω_D μ α β κ Gc cw xi (g 0) (Φ 0) ∧
        ∀ k < m, IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi (g (k + 1)) (φ k) (Φ (k + 1))
          (φ (k + 1))) := rfl

/-- Unfolding characterization of `IsFormulation1Sequence`. -/
@[simp, grind =] theorem isFormulation1Sequence_iff (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    {μ α β κ Gc cw xi : ℝ} {m : ℕ} {g Φ φ : ℕ → H1Space Ω} :
    IsFormulation1Sequence Ω Ω_D μ α β κ Gc cw xi m g Φ φ ↔
      φ 0 = TauCeti.W1p.const 1 ∧ IsFormulation1InitStep Ω Ω_D μ α β κ Gc cw xi (g 0) (Φ 0) ∧
        ∀ k < m, IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi (g (k + 1)) (φ k) (Φ (k + 1))
          (φ (k + 1)) := Iff.rfl

/-- Along any `IsFormulation1Sequence`, `φ k ≤ 1` a.e. on `Ω` for all `k ≤ m`. -/
theorem IsFormulation1Sequence.varphi_le_one_ae (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    {μ α β κ Gc cw xi : ℝ} {m : ℕ} {g Φ φ : ℕ → H1Space Ω}
    (hseq : IsFormulation1Sequence Ω Ω_D μ α β κ Gc cw xi m g Φ φ) :
    ∀ k ≤ m, ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value (φ k) x ≤ 1 := by
  intro k hk
  induction k with
  | zero => rw [hseq.1]; exact (value_const_ae (Ω := Ω) 1).mono fun _ hx ↦ hx.le
  | succ k ih =>
    filter_upwards [(hseq.2.2 k (Nat.lt_of_succ_le hk)).2.1,
      ih (Nat.le_of_succ_le hk)] with x h1 h2
    exact h1.trans h2

end Formulation1

/-! ### Extrapolated Energy and Convexity Analysis -/

section ExtrapolatedConvexity

/-- Extrapolated constant-`ξ` total energy with the degradation field `phiBar` held fixed in the
bulk integrand. -/
noncomputable def extrapolatedEnergy (Ω : Opens PlanarE2) (μ α β κ Gc cw xi : ℝ)
    (phiBar Φ φ : H1Space Ω) : ℝ :=
  (∫ x in (Ω : Set PlanarE2),
    regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value phiBar x)) +
      Gc * at1SurfaceEnergy cw xi φ

/-- Defining formula for `extrapolatedEnergy`. -/
theorem extrapolatedEnergy_def (Ω : Opens PlanarE2) (μ α β κ Gc cw xi : ℝ)
    (phiBar Φ φ : H1Space Ω) :
    extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar Φ φ =
      (∫ x in (Ω : Set PlanarE2),
        regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value phiBar x)) +
          Gc * at1SurfaceEnergy cw xi φ := rfl

/-- Decomposition of `extrapolatedEnergy` into `regElasticEnergy` and `at1SurfaceEnergy`. -/
theorem extrapolatedEnergy_eq_regElasticEnergy_add (Ω : Opens PlanarE2) (μ α β κ Gc cw xi : ℝ)
    (phiBar Φ φ : H1Space Ω) :
    extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar Φ φ =
      regElasticEnergy μ α β κ Φ phiBar + Gc * at1SurfaceEnergy cw xi φ := by
  rw [extrapolatedEnergy_def, regElasticEnergy_def]

/-- When `phiBar = φ`, `extrapolatedEnergy` coincides with `constXiTotalEnergy`. -/
@[simp, grind =] theorem extrapolatedEnergy_self_eq_constXiTotalEnergy (Ω : Opens PlanarE2)
    (μ α β κ Gc cw xi : ℝ) (Φ φ : H1Space Ω) :
    extrapolatedEnergy Ω μ α β κ Gc cw xi φ Φ φ = constXiTotalEnergy μ α β κ Gc cw xi Φ φ := by
  rw [extrapolatedEnergy_eq_regElasticEnergy_add, constXiTotalEnergy_def]

/-- Non-convexity of `(Φ, φ) ↦ extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar Φ φ` on
`H¹(Ω) × H¹(Ω)` whenever `μ > 0`, `α > 0`, `β > 0`, and `0 < κ ≤ 1` on a bounded nonempty open
domain `Ω`. -/
theorem not_convexOn_extrapolatedEnergy_of_beta_pos {Ω : Opens PlanarE2}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set PlanarE2)) (hΩ_ne : (Ω : Set PlanarE2).Nonempty)
    {μ α β κ : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (Gc cw xi : ℝ) (phiBar : H1Space Ω) :
    ¬ ConvexOn ℝ Set.univ
      (fun p : H1Space Ω × H1Space Ω ↦ extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar p.1 p.2) := by
  intro hconv
  have hΩ_lt : volume (Ω : Set PlanarE2) < ⊤ := hΩ_bdd.measure_lt_top
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_lt⟩
  let v₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
  let ℓ : StrongDual ℝ PlanarE2 := innerSL ℝ v₀
  obtain ⟨Φ₀, _, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) hΩ_bdd ℓ
  have hdual : (InnerProductSpace.toDual ℝ PlanarE2).symm ℓ = v₀ :=
    (InnerProductSpace.toDual ℝ PlanarE2).symm_apply_eq.mpr (by ext w; simp [ℓ])
  rw [hdual] at hgrad
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
  have hvol_pos : 0 < (volume : Measure PlanarE2).real (Ω : Set PlanarE2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_lt.ne
  let c₀ : ℝ := regElasticIntegrand μ α β κ v₀ 0
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; rw [regElasticIntegrand_def, regStrainDensity_def, degrad_zero, hv₀_norm,
      one_pow, Real.one_rpow, mul_one]
    have hden : 0 < (1 + β ^ α * κ ^ α) ^ (1 / α) := Real.rpow_pos_of_pos
      (by linarith [mul_nonneg (Real.rpow_nonneg hβ.le α) (Real.rpow_nonneg hκ₀.le α)]) (1 / α)
    positivity
  have hE1 : c₀ * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) ≤
      extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar Φ₀ (TauCeti.W1p.const 1) := by
    rw [extrapolatedEnergy_def, at1SurfaceEnergy_const_one, mul_zero, add_zero]
    have hlow : (fun _ : PlanarE2 ↦ c₀) ≤ᵐ[volume.restrict (Ω : Set PlanarE2)] fun x ↦
        regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ₀ x) (TauCeti.W1p.value phiBar x) := by
      filter_upwards [hgrad] with x hxg; rw [hxg]
      have hdeg : degrad κ 0 ≤ degrad κ (TauCeti.W1p.value phiBar x) := by
        rw [degrad_zero, degrad_def]
        linarith [mul_nonneg (sub_nonneg.mpr hκ₁) (sq_nonneg (TauCeti.W1p.value phiBar x))]
      exact regElasticIntegrand_mono_degrad hμ.le hα hβ.le (degrad_nonneg hκ₀.le hκ₁ 0) hdeg
    calc c₀ * (volume : Measure PlanarE2).real (Ω : Set PlanarE2)
        = ∫ _ in (Ω : Set PlanarE2), c₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono_ae (integrableOn_const hΩ_lt.ne)
          (integrable_regElasticIntegrand_of_beta_pos hΩ_lt.ne hμ.le hα hβ hκ₀.le hκ₁ Φ₀ phiBar)
          hlow
  have hE0 : extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar 0 (TauCeti.W1p.const 1) = 0 := by
    rw [extrapolatedEnergy_def, at1SurfaceEnergy_const_one, mul_zero, add_zero]
    have h0g : (TauCeti.W1p.gradient (0 : H1Space Ω) : PlanarE2 → PlanarE2) =ᵐ[
        volume.restrict (Ω : Set PlanarE2)] fun _ ↦ 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero PlanarE2 2 _
    rw [integral_congr_ae (h0g.mono fun x hx ↦ show regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient (0 : H1Space Ω) x) (TauCeti.W1p.value phiBar x) = 0 by
      rw [hx, regElasticIntegrand_def, regStrainDensity_def, norm_zero, zero_pow two_ne_zero,
        zero_div, mul_zero]), integral_zero]
  let V : ℝ := (volume : Measure PlanarE2).real (Ω : Set PlanarE2)
  let t : ℝ := max 2 (((μ / (2 * β)) * V) / (c₀ * V) + 1)
  have ht1 : 1 < t := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have ht_gt : ((μ / (2 * β)) * V) / (c₀ * V) < t :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hEt : extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar (t • Φ₀) (TauCeti.W1p.const 1) ≤
      (μ / (2 * β)) * V := by
    rw [extrapolatedEnergy_def, at1SurfaceEnergy_const_one, mul_zero, add_zero]
    calc ∫ x in (Ω : Set PlanarE2), regElasticIntegrand μ α β κ
            (TauCeti.W1p.gradient (t • Φ₀) x) (TauCeti.W1p.value phiBar x)
        ≤ ∫ _ in (Ω : Set PlanarE2), μ / (2 * β) := integral_mono_ae
          (integrable_regElasticIntegrand_of_beta_pos hΩ_lt.ne hμ.le hα hβ hκ₀.le hκ₁
            (t • Φ₀) phiBar) (integrableOn_const hΩ_lt.ne)
          (ae_of_all _ fun _ ↦ regElasticIntegrand_le_bound hμ.le hα hβ hκ₀.le hκ₁ _ _)
      _ = (μ / (2 * β)) * V := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have ha : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht1.le)
  have hb : 0 ≤ t⁻¹ := inv_nonneg.2 ht_pos.le
  have hab : (1 - t⁻¹) + t⁻¹ = 1 := sub_add_cancel _ _
  have hcombo : (1 - t⁻¹) • ((0 : H1Space Ω), (TauCeti.W1p.const 1 : H1Space Ω)) +
      t⁻¹ • (t • Φ₀, (TauCeti.W1p.const 1 : H1Space Ω)) = (Φ₀, TauCeti.W1p.const 1) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, smul_smul]
      rw [inv_mul_cancel₀ ht_pos.ne', one_smul]
    · simp only [Prod.snd_add, Prod.smul_snd, ← add_smul, hab, one_smul]
  have hle := hconv.2 (Set.mem_univ ((0 : H1Space Ω), (TauCeti.W1p.const 1 : H1Space Ω)))
    (Set.mem_univ (t • Φ₀, (TauCeti.W1p.const 1 : H1Space Ω))) ha hb hab
  dsimp only at hle; rw [hcombo, hE0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hle
  have hmul : (c₀ * V) * t ≤ (μ / (2 * β)) * V := by
    calc (c₀ * V) * t ≤ (t⁻¹ * ((μ / (2 * β)) * V)) * t :=
          mul_le_mul_of_nonneg_right (hE1.trans (hle.trans (mul_le_mul_of_nonneg_left hEt hb)))
            ht_pos.le
      _ = (μ / (2 * β)) * V := by field_simp [ht_pos.ne']
  exact not_lt.2 hmul ((div_lt_iff₀' (mul_pos hc₀_pos hvol_pos)).1 ht_gt)

/-- Concrete non-convexity of `extrapolatedEnergy` on `H¹(unitSquareOpen) × H¹(unitSquareOpen)`
at the calibrated model parameters `μ = 80.8`, `α = 1`, `β = 10⁻³`, `κ = 10⁻¹⁰`, `Gc = 2.7`,
`cw = 8 / 3`, `xi = 0.05` with `phiBar = TauCeti.W1p.const 1`. -/
theorem not_convexOn_extrapolatedEnergy_unitSquareOpen :
    ¬ ConvexOn ℝ Set.univ (fun p : H1Space unitSquareOpen × H1Space unitSquareOpen ↦
      extrapolatedEnergy unitSquareOpen 80.8 1 (1e-3 : ℝ) (1e-10 : ℝ) 2.7 (8 / 3) 0.05
        (TauCeti.W1p.const 1) p.1 p.2) :=
  not_convexOn_extrapolatedEnergy_of_beta_pos isBounded_unitSquareOpen nonempty_unitSquareOpen
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2.7 (8 / 3) 0.05
    (TauCeti.W1p.const 1)

private lemma norm_sq_convex_combo {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : E) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have h1 : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have ha1 : 1 - a = b := by linarith
  have hb1 : 1 - b = a := by linarith
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 = a * b * (‖u‖ - ‖v‖) ^ 2 := by
    calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2
        = (a * (1 - a)) * ‖u‖ ^ 2 + (b * (1 - b)) * ‖v‖ ^ 2 - 2 * a * b * ‖u‖ * ‖v‖ := by ring
      _ = (a * b) * ‖u‖ ^ 2 + (b * a) * ‖v‖ ^ 2 - 2 * a * b * ‖u‖ * ‖v‖ := by rw [ha1, hb1]
      _ = a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
  exact h2.trans (by nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u‖ - ‖v‖))])

/-- Unconditional convexity of the `AT1` surface energy `at1SurfaceEnergy cw xi` on `H¹(Ω)` for
`cw > 0` and `xi > 0` on a finite-volume domain `Ω`. -/
theorem convexOn_at1SurfaceEnergy {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    {cw xi : ℝ} (hcw : 0 < cw) (hxi : 0 < xi) :
    ConvexOn ℝ Set.univ (at1SurfaceEnergy (Ω := Ω) cw xi) := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  have h1 := integrable_at1Surface hΩ cw xi φ₁
  have h2 := integrable_at1Surface hΩ cw xi φ₂
  have hc := integrable_at1Surface hΩ cw xi (a • φ₁ + b • φ₂)
  have hae : (fun x ↦ (1 / cw) * ((1 - TauCeti.W1p.value (a • φ₁ + b • φ₂) x) / xi +
      xi * ‖TauCeti.W1p.gradient (a • φ₁ + b • φ₂) x‖ ^ 2)) ≤ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun x ↦
      a * ((1 / cw) * ((1 - TauCeti.W1p.value φ₁ x) / xi +
        xi * ‖TauCeti.W1p.gradient φ₁ x‖ ^ 2)) +
      b * ((1 / cw) * ((1 - TauCeti.W1p.value φ₂ x) / xi +
        xi * ‖TauCeti.W1p.gradient φ₂ x‖ ^ 2)) := by
    filter_upwards [value_combo_ae a b φ₁ φ₂, gradient_combo_ae a b φ₁ φ₂] with x hval hgrad
    rw [hval, hgrad]
    have hlin : (1 - (a * TauCeti.W1p.value φ₁ x + b * TauCeti.W1p.value φ₂ x)) / xi =
        a * ((1 - TauCeti.W1p.value φ₁ x) / xi) + b * ((1 - TauCeti.W1p.value φ₂ x) / xi) := by
      calc (1 - (a * TauCeti.W1p.value φ₁ x + b * TauCeti.W1p.value φ₂ x)) / xi
          = ((a + b) - (a * TauCeti.W1p.value φ₁ x + b * TauCeti.W1p.value φ₂ x)) / xi := by
              rw [hab]
        _ = _ := by ring
    have hsq := norm_sq_convex_combo ha hb hab (TauCeti.W1p.gradient φ₁ x)
      (TauCeti.W1p.gradient φ₂ x)
    have hin : (1 - (a * TauCeti.W1p.value φ₁ x + b * TauCeti.W1p.value φ₂ x)) / xi +
        xi * ‖a • TauCeti.W1p.gradient φ₁ x + b • TauCeti.W1p.gradient φ₂ x‖ ^ 2 ≤
        a * ((1 - TauCeti.W1p.value φ₁ x) / xi + xi * ‖TauCeti.W1p.gradient φ₁ x‖ ^ 2) +
        b * ((1 - TauCeti.W1p.value φ₂ x) / xi + xi * ‖TauCeti.W1p.gradient φ₂ x‖ ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hsq hxi.le]
    calc (1 / cw) * _ ≤ (1 / cw) * _ := mul_le_mul_of_nonneg_left hin (by positivity)
      _ = _ := by ring
  have hint := integral_mono_ae hc ((h1.const_mul a).add (h2.const_mul b)) hae
  simp only [Pi.add_apply] at hint
  rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul,
    integral_const_mul] at hint
  simpa only [at1SurfaceEnergy_def, ← integral_const_mul, smul_eq_mul] using hint

/-- Convexity of `extrapolatedEnergy` in the phase-field variable `φ` alone for fixed `phiBar`
and `Φ` when `Gc ≥ 0`, `cw > 0`, and `xi > 0` on a finite-volume domain `Ω`. -/
theorem convexOn_extrapolatedEnergy_varphi {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (μ α β κ : ℝ) {Gc cw xi : ℝ} (hGc : 0 ≤ Gc)
    (hcw : 0 < cw) (hxi : 0 < xi) (phiBar Φ : H1Space Ω) :
    ConvexOn ℝ Set.univ (fun φ : H1Space Ω ↦ extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar Φ φ) := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [extrapolatedEnergy_eq_regElasticEnergy_add, smul_eq_mul]
  have hsurf := (convexOn_at1SurfaceEnergy hΩ hcw hxi).2 (Set.mem_univ φ₁) (Set.mem_univ φ₂)
    ha hb hab
  simp only [smul_eq_mul] at hsurf
  nlinarith [show a * regElasticEnergy μ α β κ Φ phiBar +
      b * regElasticEnergy μ α β κ Φ phiBar = regElasticEnergy μ α β κ Φ phiBar by
    rw [← add_mul, hab, one_mul]]

private lemma integrable_regElasticIntegrand_beta_zero {Ω : Opens PlanarE2} {μ α κ M : ℝ}
    (hμ : 0 ≤ μ) (hα : α ≠ 0) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ phiBar : H1Space Ω)
    (hphiBar : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value phiBar x| ≤ M) :
    Integrable (fun x ↦ regElasticIntegrand μ α 0 κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value phiBar x))
      (volume.restrict (Ω : Set PlanarE2)) := by
  refine ((Lp.memLp (TauCeti.W1p.gradient Φ)).norm.integrable_sq.const_mul
    ((μ / 2) * ((1 - κ) * M ^ 2 + κ))).mono'
    (aestronglyMeasurable_regElasticIntegrand μ α 0 κ Φ phiBar) ?_
  filter_upwards [hphiBar] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (regElasticIntegrand_nonneg hμ le_rfl hκ₀ hκ₁ _ _),
    regElasticIntegrand_beta_zero μ hα]
  have hdeg : degrad κ (TauCeti.W1p.value phiBar x) ≤ (1 - κ) * M ^ 2 + κ := by
    rw [degrad_def]
    have hsq : TauCeti.W1p.value phiBar x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (TauCeti.W1p.value phiBar x)]
      exact sq_le_sq' (by linarith [abs_nonneg (TauCeti.W1p.value phiBar x)]) hx
    nlinarith [sub_nonneg.mpr hκ₁]
  calc (μ / 2) * degrad κ (TauCeti.W1p.value phiBar x) * ‖TauCeti.W1p.gradient Φ x‖ ^ 2
      = (μ / 2) * (degrad κ (TauCeti.W1p.value phiBar x) * ‖TauCeti.W1p.gradient Φ x‖ ^ 2) := by
          ring
    _ ≤ (μ / 2) * (((1 - κ) * M ^ 2 + κ) * ‖TauCeti.W1p.gradient Φ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdeg (sq_nonneg _)) (by positivity)
    _ = _ := by ring

private lemma convexOn_regElasticEnergy_of_integrable {Ω : Opens PlanarE2} {μ α β κ : ℝ}
    (phiBar : H1Space Ω) (S : Set (H1Space Ω)) (hS : Convex ℝ S)
    (hint : ∀ Φ ∈ S, Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value phiBar x))
      (volume.restrict (Ω : Set PlanarE2)))
    (hpt : ∀ ⦃Φ₁⦄, Φ₁ ∈ S → ∀ ⦃Φ₂⦄, Φ₂ ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
        regElasticIntegrand μ α β κ
          (a • TauCeti.W1p.gradient Φ₁ x + b • TauCeti.W1p.gradient Φ₂ x)
          (TauCeti.W1p.value phiBar x) ≤
        a * regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ₁ x)
          (TauCeti.W1p.value phiBar x) +
        b * regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ₂ x)
          (TauCeti.W1p.value phiBar x)) :
    ConvexOn ℝ S (fun Φ ↦ regElasticEnergy μ α β κ Φ phiBar) := by
  refine ⟨hS, fun Φ₁ h1 Φ₂ h2 a b ha hb hab ↦ ?_⟩
  have h1i := hint Φ₁ h1; have h2i := hint Φ₂ h2
  have hae : (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient (a • Φ₁ + b • Φ₂) x) (TauCeti.W1p.value phiBar x)) ≤ᵐ[
      volume.restrict (Ω : Set PlanarE2)] fun x ↦
      a * regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ₁ x)
        (TauCeti.W1p.value phiBar x) +
      b * regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ₂ x)
        (TauCeti.W1p.value phiBar x) := by
    filter_upwards [gradient_combo_ae a b Φ₁ Φ₂, hpt h1 h2 ha hb hab] with x hg hp; rwa [hg]
  have hle := integral_mono_ae (hint (a • Φ₁ + b • Φ₂) (hS h1 h2 ha hb hab))
    ((h1i.const_mul a).add (h2i.const_mul b)) hae
  simp only [Pi.add_apply] at hle
  rw [integral_add (h1i.const_mul a) (h2i.const_mul b), integral_const_mul,
    integral_const_mul] at hle
  simpa only [regElasticEnergy_def, smul_eq_mul] using hle

/-- Joint convexity of `(Φ, φ) ↦ extrapolatedEnergy` on `H¹(Ω) × H¹(Ω)` in the linear-elastic
limit `β = 0` when `phiBar` is essentially bounded. -/
theorem convexOn_extrapolatedEnergy_of_beta_eq_zero {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi M : ℝ} (hμ : 0 ≤ μ) (hα : α ≠ 0)
    (hβ : β = 0) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {phiBar : H1Space Ω}
    (hphiBar : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value phiBar x| ≤ M) :
    ConvexOn ℝ Set.univ
      (fun p : H1Space Ω × H1Space Ω ↦ extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar p.1 p.2) := by
  subst hβ
  have hbulk : ConvexOn ℝ Set.univ (fun Φ ↦ regElasticEnergy μ α 0 κ Φ phiBar) := by
    refine convexOn_regElasticEnergy_of_integrable phiBar Set.univ convex_univ
      (fun Φ _ ↦ integrable_regElasticIntegrand_beta_zero hμ hα hκ₀ hκ₁ Φ phiBar hphiBar) ?_
    intro Φ₁ _ Φ₂ _ a b ha hb hab
    filter_upwards with x
    simp only [regElasticIntegrand_beta_zero μ hα]
    have hc : 0 ≤ (μ / 2) * degrad κ (TauCeti.W1p.value phiBar x) :=
      mul_nonneg (by positivity) (degrad_nonneg hκ₀ hκ₁ _)
    calc (μ / 2) * degrad κ (TauCeti.W1p.value phiBar x) *
          ‖a • TauCeti.W1p.gradient Φ₁ x + b • TauCeti.W1p.gradient Φ₂ x‖ ^ 2
        ≤ (μ / 2) * degrad κ (TauCeti.W1p.value phiBar x) *
            (a * ‖TauCeti.W1p.gradient Φ₁ x‖ ^ 2 + b * ‖TauCeti.W1p.gradient Φ₂ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sq_convex_combo ha hb hab _ _) hc
      _ = _ := by ring
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [extrapolatedEnergy_eq_regElasticEnergy_add, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hb1 := hbulk.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have hs1 := (convexOn_at1SurfaceEnergy hΩ hcw hxi).2 (Set.mem_univ p.2) (Set.mem_univ q.2)
    ha hb hab
  simp only [smul_eq_mul] at hb1 hs1; nlinarith

private noncomputable def regKernel (A α r : ℝ) : ℝ := r ^ 2 / (1 + A * r ^ (2 * α)) ^ (1 / α)
private noncomputable def regKernelDeriv (A α r : ℝ) : ℝ :=
  2 * r / (1 + A * r ^ (2 * α)) ^ (1 + 1 / α)
private noncomputable def regKernelDeriv2 (A α r : ℝ) : ℝ :=
  2 * (1 - (2 * α + 1) * A * r ^ (2 * α)) / (1 + A * r ^ (2 * α)) ^ (2 + 1 / α)

private lemma hasDerivAt_regDenom {A α r p : ℝ} (hA : 0 ≤ A) (hr : 0 < r) :
    HasDerivAt (fun t ↦ (1 + A * t ^ (2 * α)) ^ p)
      (p * (1 + A * r ^ (2 * α)) ^ (p - 1) * (A * (2 * α * r ^ (2 * α - 1)))) r := by
  have hD : 0 < 1 + A * r ^ (2 * α) := by
    linarith [mul_nonneg hA (Real.rpow_nonneg hr.le (2 * α))]
  exact (Real.hasDerivAt_rpow_const (Or.inl hD.ne')).comp r
    (((Real.hasDerivAt_rpow_const (p := 2 * α) (Or.inl hr.ne')).const_mul A).const_add 1)

private lemma hasDerivAt_regKernel {A α r : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hr : 0 < r) :
    HasDerivAt (regKernel A α) (regKernelDeriv A α r) r := by
  let D : ℝ := 1 + A * r ^ (2 * α)
  have hD_pos : 0 < D := by
    dsimp only [D]; linarith [mul_nonneg hA (Real.rpow_nonneg hr.le (2 * α))]
  have hden := hasDerivAt_regDenom (A := A) (α := α) (p := 1 / α) hA hr
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine (HasDerivAt.div hnum hden (Real.rpow_pos_of_pos hD_pos _).ne').congr_deriv ?_
  have hrpow : r ^ 2 * r ^ (2 * α - 1) = r * r ^ (2 * α) := by
    rw [← Real.rpow_two r, ← Real.rpow_add hr, show (2 : ℝ) + (2 * α - 1) = 1 + 2 * α by ring,
      Real.rpow_add hr, Real.rpow_one]
  have hDr : D ^ (1 / α) = D * D ^ (1 / α - 1) := by
    calc D ^ (1 / α) = D ^ ((1 : ℝ) + (1 / α - 1)) := by ring_nf
      _ = D ^ (1 : ℝ) * D ^ (1 / α - 1) := Real.rpow_add hD_pos 1 (1 / α - 1)
      _ = D * D ^ (1 / α - 1) := by rw [Real.rpow_one]
  have hDsq : (D ^ (1 / α)) ^ 2 = D ^ (1 / α - 1) * D ^ (1 + 1 / α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]; congr 1; ring
  dsimp only [regKernelDeriv]; change _ = 2 * r / D ^ (1 + 1 / α)
  have h1 : D ^ (1 / α - 1) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  have h2 : D ^ (1 + 1 / α) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  change (2 * r * D ^ (1 / α) -
      r ^ 2 * (1 / α * D ^ (1 / α - 1) * (A * (2 * α * r ^ (2 * α - 1))))) /
      (D ^ (1 / α)) ^ 2 = _
  rw [hDsq, hDr]
  calc (2 * r * (D * D ^ (1 / α - 1)) -
          r ^ 2 * (1 / α * D ^ (1 / α - 1) * (A * (2 * α * r ^ (2 * α - 1))))) /
          (D ^ (1 / α - 1) * D ^ (1 + 1 / α))
      = (D ^ (1 / α - 1) * (2 * r * D - (1 / α) * (2 * α) * A * (r ^ 2 * r ^ (2 * α - 1)))) /
          (D ^ (1 / α - 1) * D ^ (1 + 1 / α)) := by ring
    _ = (D ^ (1 / α - 1) * (2 * r * D - 2 * A * (r * r ^ (2 * α)))) /
          (D ^ (1 / α - 1) * D ^ (1 + 1 / α)) := by rw [hrpow]; congr 2; field_simp [hα.ne']
    _ = 2 * r / D ^ (1 + 1 / α) := by dsimp only [D]; field_simp [h1, h2]; ring

private lemma hasDerivAt_regKernelDeriv {A α r : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hr : 0 < r) :
    HasDerivAt (regKernelDeriv A α) (regKernelDeriv2 A α r) r := by
  let D : ℝ := 1 + A * r ^ (2 * α)
  have hD_pos : 0 < D := by
    dsimp only [D]; linarith [mul_nonneg hA (Real.rpow_nonneg hr.le (2 * α))]
  have hden := hasDerivAt_regDenom (A := A) (α := α) (p := 1 + 1 / α) hA hr
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  refine (HasDerivAt.div hnum hden (Real.rpow_pos_of_pos hD_pos _).ne').congr_deriv ?_
  have hrpow : r * r ^ (2 * α - 1) = r ^ (2 * α) := by
    calc r * r ^ (2 * α - 1) = r ^ (1 : ℝ) * r ^ (2 * α - 1) := by rw [Real.rpow_one]
      _ = r ^ ((1 : ℝ) + (2 * α - 1)) := (Real.rpow_add hr 1 (2 * α - 1)).symm
      _ = r ^ (2 * α) := by ring_nf
  have hDr : D ^ (1 + 1 / α) = D * D ^ (1 / α) := by rw [Real.rpow_add hD_pos, Real.rpow_one]
  have hDsq : (D ^ (1 + 1 / α)) ^ 2 = D ^ (1 / α) * D ^ (2 + 1 / α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]; congr 1; ring
  dsimp only [regKernelDeriv2]
  change (2 * D ^ (1 + 1 / α) - 2 * r *
      ((1 + 1 / α) * D ^ (1 + 1 / α - 1) * (A * (2 * α * r ^ (2 * α - 1))))) /
      (D ^ (1 + 1 / α)) ^ 2 = 2 * (1 - (2 * α + 1) * A * r ^ (2 * α)) / D ^ (2 + 1 / α)
  rw [show 1 + 1 / α - 1 = 1 / α by ring, hDsq, hDr]
  have h1 : D ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  have h2 : D ^ (2 + 1 / α) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  calc (2 * (D * D ^ (1 / α)) -
          2 * r * ((1 + 1 / α) * D ^ (1 / α) * (A * (2 * α * r ^ (2 * α - 1))))) /
          (D ^ (1 / α) * D ^ (2 + 1 / α))
      = (D ^ (1 / α) * (2 * D - 2 * ((1 + 1 / α) * (2 * α)) * A * (r * r ^ (2 * α - 1)))) /
          (D ^ (1 / α) * D ^ (2 + 1 / α)) := by ring
    _ = (D ^ (1 / α) * (2 * D - 2 * (2 * α + 2) * A * r ^ (2 * α))) /
          (D ^ (1 / α) * D ^ (2 + 1 / α)) := by rw [hrpow]; congr 2; field_simp [hα.ne']
    _ = 2 * (1 - (2 * α + 1) * A * r ^ (2 * α)) / D ^ (2 + 1 / α) := by
        dsimp only [D]; field_simp [h1, h2]; ring

/-- For `A ≥ 0`, `α > 0`, `R ≥ 0` with `(2 * α + 1) * A * R ^ (2 * α) ≤ 1`, the scalar kernel
`r ↦ r ^ 2 / (1 + A * r ^ (2 * α)) ^ (1 / α)` is monotone nondecreasing and convex on `[0, R]`. -/
theorem monotoneOn_convexOn_regKernel {A α R : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hR : 0 ≤ R)
    (hcap : (2 * α + 1) * A * R ^ (2 * α) ≤ 1) :
    MonotoneOn (fun r : ℝ ↦ r ^ 2 / (1 + A * r ^ (2 * α)) ^ (1 / α)) (Set.Icc 0 R) ∧
      ConvexOn ℝ (Set.Icc 0 R) (fun r : ℝ ↦ r ^ 2 / (1 + A * r ^ (2 * α)) ^ (1 / α)) := by
  change MonotoneOn (regKernel A α) (Set.Icc 0 R) ∧ ConvexOn ℝ (Set.Icc 0 R) (regKernel A α)
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [Set.Icc_self]
    refine ⟨fun x hx y hy _ ↦ by rw [hx, hy], ⟨convex_singleton 0, fun x hx y hy a b _ _ hab ↦ ?_⟩⟩
    rcases Set.mem_singleton_iff.1 hx with rfl; rcases Set.mem_singleton_iff.1 hy with rfl
    simp [smul_eq_mul, ← add_mul, hab]
  have hcont : ContinuousOn (regKernel A α) (Set.Icc 0 R) := by
    have hD_cont : Continuous fun r : ℝ ↦ (1 + A * r ^ (2 * α)) ^ (1 / α) :=
      (Real.continuous_rpow_const (by positivity)).comp
        (continuous_const.add (continuous_const.mul (Real.continuous_rpow_const (by positivity))))
    refine (continuous_pow 2).continuousOn.div hD_cont.continuousOn fun r hr ↦ ?_
    have hD_pos : 0 < 1 + A * r ^ (2 * α) := by
      linarith [mul_nonneg hA (Real.rpow_nonneg hr.1 (2 * α))]
    exact (Real.rpow_pos_of_pos hD_pos _).ne'
  have hint_eq : interior (Set.Icc 0 R) = Set.Ioo 0 R := interior_Icc
  have hf_diff : DifferentiableOn ℝ (regKernel A α) (interior (Set.Icc 0 R)) := by
    rw [hint_eq]
    exact fun r hr ↦ (hasDerivAt_regKernel hA hα hr.1).differentiableAt.differentiableWithinAt
  have hf_deriv_eq : (Set.Ioo 0 R).EqOn (deriv (regKernel A α)) (regKernelDeriv A α) :=
    fun r hr ↦ (hasDerivAt_regKernel hA hα hr.1).deriv
  have hf'_diff : DifferentiableOn ℝ (deriv (regKernel A α)) (interior (Set.Icc 0 R)) := by
    rw [hint_eq, differentiableOn_congr hf_deriv_eq]
    exact fun r hr ↦ (hasDerivAt_regKernelDeriv hA hα hr.1).differentiableAt.differentiableWithinAt
  refine ⟨monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hcont hf_diff fun r hr ↦ ?_,
      convexOn_of_deriv2_nonneg (convex_Icc 0 R) hcont hf_diff hf'_diff fun r hr ↦ ?_⟩
  · rw [hint_eq] at hr; rw [hf_deriv_eq hr]; dsimp only [regKernelDeriv]
    have hD_pos : 0 < 1 + A * r ^ (2 * α) := by
      linarith [mul_nonneg hA (Real.rpow_nonneg hr.1.le (2 * α))]
    exact div_nonneg (by linarith [hr.1]) (Real.rpow_nonneg hD_pos.le _)
  · rw [hint_eq] at hr
    have hd2 : (deriv^[2] (regKernel A α)) r = regKernelDeriv2 A α r := by
      change deriv (deriv (regKernel A α)) r = regKernelDeriv2 A α r
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) hf_deriv_eq).deriv_eq,
        (hasDerivAt_regKernelDeriv hA hα hr.1).deriv]
    rw [hd2]; dsimp only [regKernelDeriv2]
    have hD_pos : 0 < 1 + A * r ^ (2 * α) := by
      linarith [mul_nonneg hA (Real.rpow_nonneg hr.1.le (2 * α))]
    have hr_pow : r ^ (2 * α) ≤ R ^ (2 * α) :=
      Real.rpow_le_rpow hr.1.le hr.2.le (by positivity)
    have hnum_nn : 0 ≤ 1 - (2 * α + 1) * A * r ^ (2 * α) := by
      have h1 := mul_le_mul_of_nonneg_left hr_pow (mul_nonneg (by positivity : 0 ≤ 2 * α + 1) hA)
      linarith
    exact div_nonneg (mul_nonneg zero_le_two hnum_nn) (Real.rpow_nonneg hD_pos.le _)

/-- Convexity of the vector-valued kernel `p ↦ ‖p‖ ^ 2 / (1 + A * ‖p‖ ^ (2 * α)) ^ (1 / α)` on
`Metric.closedBall 0 R` when `A ≥ 0`, `α > 0`, `R ≥ 0`, and `(2 * α + 1) * A * R ^ (2 * α) ≤ 1`. -/
theorem convexOn_regKernel_smallBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A α R : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hR : 0 ≤ R)
    (hcap : (2 * α + 1) * A * R ^ (2 * α) ≤ 1) :
    ConvexOn ℝ (Metric.closedBall (0 : E) R)
      (fun p : E ↦ ‖p‖ ^ 2 / (1 + A * ‖p‖ ^ (2 * α)) ^ (1 / α)) := by
  obtain ⟨hmono, hconv⟩ := monotoneOn_convexOn_regKernel hA hα hR hcap
  refine ⟨convex_closedBall 0 R, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hp' : ‖p‖ ∈ Set.Icc 0 R := ⟨norm_nonneg p, mem_closedBall_zero_iff.1 hp⟩
  have hq' : ‖q‖ ∈ Set.Icc 0 R := ⟨norm_nonneg q, mem_closedBall_zero_iff.1 hq⟩
  have hc' : ‖a • p + b • q‖ ∈ Set.Icc 0 R :=
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E) R) hp hq ha hb hab)⟩
  have hle : ‖a • p + b • q‖ ≤ a * ‖p‖ + b * ‖q‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  exact (hmono hc' ((convex_Icc 0 R) hp' hq' ha hb hab) hle).trans (hconv.2 hp' hq' ha hb hab)

private lemma regElasticIntegrand_convex_combo_of_le {μ α β κ q : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) {v₁ v₂ : PlanarE2} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : (2 * α + 1) * β ^ α * (degrad κ q) ^ α * ‖v₁‖ ^ (2 * α) ≤ 1)
    (h2 : (2 * α + 1) * β ^ α * (degrad κ q) ^ α * ‖v₂‖ ^ (2 * α) ≤ 1) :
    regElasticIntegrand μ α β κ (a • v₁ + b • v₂) q ≤
      a * regElasticIntegrand μ α β κ v₁ q + b * regElasticIntegrand μ α β κ v₂ q := by
  have hA : 0 ≤ β ^ α * (degrad κ q) ^ α :=
    mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ q) α)
  have hcap : (2 * α + 1) * (β ^ α * (degrad κ q) ^ α) * (max ‖v₁‖ ‖v₂‖) ^ (2 * α) ≤ 1 := by
    rw [← mul_assoc]
    rcases le_total ‖v₁‖ ‖v₂‖ with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]]
  have hcball := (convexOn_regKernel_smallBall (E := PlanarE2) hA hα
    (le_trans (norm_nonneg _) (le_max_left _ _)) hcap).2
    (mem_closedBall_zero_iff.2 (le_max_left _ _))
    (mem_closedBall_zero_iff.2 (le_max_right _ _)) ha hb hab
  simp only [smul_eq_mul] at hcball
  have hcoeff : 0 ≤ (μ / 2) * degrad κ q := mul_nonneg (by positivity) (degrad_nonneg hκ₀ hκ₁ q)
  simp only [regElasticIntegrand_def, regStrainDensity_def]
  calc (μ / 2) * degrad κ q *
        (‖a • v₁ + b • v₂‖ ^ 2 /
          (1 + β ^ α * degrad κ q ^ α * ‖a • v₁ + b • v₂‖ ^ (2 * α)) ^ (1 / α))
      = ((μ / 2) * degrad κ q) *
          (‖a • v₁ + b • v₂‖ ^ 2 /
            (1 + (β ^ α * degrad κ q ^ α) * ‖a • v₁ + b • v₂‖ ^ (2 * α)) ^ (1 / α)) := rfl
    _ ≤ ((μ / 2) * degrad κ q) *
          (a * (‖v₁‖ ^ 2 / (1 + (β ^ α * degrad κ q ^ α) * ‖v₁‖ ^ (2 * α)) ^ (1 / α)) +
           b * (‖v₂‖ ^ 2 / (1 + (β ^ α * degrad κ q ^ α) * ‖v₂‖ ^ (2 * α)) ^ (1 / α))) :=
          mul_le_mul_of_nonneg_left hcball hcoeff
    _ = _ := by ring

private lemma convex_smallGradientSet_fst {Ω : Opens PlanarE2} {α β κ : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (phiBar : H1Space Ω) :
    Convex ℝ {Φ : H1Space Ω |
      ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
        (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
          ‖TauCeti.W1p.gradient Φ x‖ ^ (2 * α) ≤ 1} := by
  intro Φ₁ h1 Φ₂ h2 a b ha hb hab
  filter_upwards [h1, h2, gradient_combo_ae a b Φ₁ Φ₂] with x hx1 hx2 hgx
  rw [hgx]
  have hnorm : ‖a • TauCeti.W1p.gradient Φ₁ x + b • TauCeti.W1p.gradient Φ₂ x‖ ≤
      max ‖TauCeti.W1p.gradient Φ₁ x‖ ‖TauCeti.W1p.gradient Φ₂ x‖ := by
    calc ‖a • TauCeti.W1p.gradient Φ₁ x + b • TauCeti.W1p.gradient Φ₂ x‖
        ≤ a * ‖TauCeti.W1p.gradient Φ₁ x‖ + b * ‖TauCeti.W1p.gradient Φ₂ x‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb])
      _ ≤ (a + b) * max ‖TauCeti.W1p.gradient Φ₁ x‖ ‖TauCeti.W1p.gradient Φ₂ x‖ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max ‖TauCeti.W1p.gradient Φ₁ x‖ ‖TauCeti.W1p.gradient Φ₂ x‖ := by rw [hab, one_mul]
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity : 0 ≤ 2 * α)
  have hcoef : 0 ≤ (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hβ α))
      (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ _) α)
  calc (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
        ‖a • TauCeti.W1p.gradient Φ₁ x + b • TauCeti.W1p.gradient Φ₂ x‖ ^ (2 * α)
      ≤ (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
          (max ‖TauCeti.W1p.gradient Φ₁ x‖ ‖TauCeti.W1p.gradient Φ₂ x‖) ^ (2 * α) :=
        mul_le_mul_of_nonneg_left hpow hcoef
    _ ≤ 1 := by
        rcases le_total ‖TauCeti.W1p.gradient Φ₁ x‖ ‖TauCeti.W1p.gradient Φ₂ x‖ with h | h <;>
          [rwa [max_eq_right h]; rwa [max_eq_left h]]

private lemma convexOn_extrapolatedEnergy_smallGradient_of_integrable {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    (phiBar : H1Space Ω)
    (hint : ∀ Φ : H1Space Ω,
      (∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
        (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
          ‖TauCeti.W1p.gradient Φ x‖ ^ (2 * α) ≤ 1) →
      Integrable (fun x ↦ regElasticIntegrand μ α β κ
        (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value phiBar x))
        (volume.restrict (Ω : Set PlanarE2))) :
    ConvexOn ℝ {p : H1Space Ω × H1Space Ω |
        ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
            ‖TauCeti.W1p.gradient p.1 x‖ ^ (2 * α) ≤ 1}
      (fun p : H1Space Ω × H1Space Ω ↦ extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar p.1 p.2) := by
  let S₁ : Set (H1Space Ω) := {Φ | ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
    (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
      ‖TauCeti.W1p.gradient Φ x‖ ^ (2 * α) ≤ 1}
  have hS₁_conv := convex_smallGradientSet_fst hα hβ hκ₀ hκ₁ phiBar
  have hS_conv : Convex ℝ {p : H1Space Ω × H1Space Ω |
      ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
        (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
          ‖TauCeti.W1p.gradient p.1 x‖ ^ (2 * α) ≤ 1} :=
    fun p hp q hq a b ha hb hab ↦ hS₁_conv hp hq ha hb hab
  have hbulk : ConvexOn ℝ S₁ (fun Φ ↦ regElasticEnergy μ α β κ Φ phiBar) := by
    refine convexOn_regElasticEnergy_of_integrable phiBar S₁ hS₁_conv hint ?_
    intro Φ₁ h1 Φ₂ h2 a b ha hb hab
    filter_upwards [h1, h2] with x hx1 hx2
    exact regElasticIntegrand_convex_combo_of_le hμ hα hβ hκ₀ hκ₁ ha hb hab hx1 hx2
  refine ⟨hS_conv, fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [extrapolatedEnergy_eq_regElasticEnergy_add, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hp1 : p.1 ∈ S₁ := hp
  have hq1 : q.1 ∈ S₁ := hq
  have hb1 := hbulk.2 hp1 hq1 ha hb hab
  have hs1 := (convexOn_at1SurfaceEnergy hΩ hcw hxi).2 (Set.mem_univ p.2) (Set.mem_univ q.2)
    ha hb hab
  simp only [smul_eq_mul] at hb1 hs1; nlinarith

/-- For `β > 0`, `(Φ, φ) ↦ extrapolatedEnergy` is jointly convex on the small-gradient Sobolev
region `(2 * α + 1) * β ^ α * (degrad κ phiBar) ^ α * ‖∇Φ‖ ^ (2 * α) ≤ 1` a.e. -/
theorem convexOn_extrapolatedEnergy_smallGradient {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 < β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    (phiBar : H1Space Ω) :
    ConvexOn ℝ {p : H1Space Ω × H1Space Ω |
        ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
            ‖TauCeti.W1p.gradient p.1 x‖ ^ (2 * α) ≤ 1}
      (fun p : H1Space Ω × H1Space Ω ↦ extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar p.1 p.2) :=
  convexOn_extrapolatedEnergy_smallGradient_of_integrable hΩ hμ hα hβ.le hκ₀ hκ₁ hGc hcw hxi phiBar
    fun Φ _ ↦ integrable_regElasticIntegrand_of_beta_pos hΩ hμ hα hβ hκ₀ hκ₁ Φ phiBar

/-- Joint convexity of `(Φ, φ) ↦ extrapolatedEnergy` on the small-gradient Sobolev region for all
`β ≥ 0` when `|phiBar| ≤ M` a.e. on `Ω`. -/
theorem convexOn_extrapolatedEnergy_smallGradient_of_ae_bdd {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi M : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {phiBar : H1Space Ω}
    (hphiBar : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value phiBar x| ≤ M) :
    ConvexOn ℝ {p : H1Space Ω × H1Space Ω |
        ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          (2 * α + 1) * β ^ α * (degrad κ (TauCeti.W1p.value phiBar x)) ^ α *
            ‖TauCeti.W1p.gradient p.1 x‖ ^ (2 * α) ≤ 1}
      (fun p : H1Space Ω × H1Space Ω ↦ extrapolatedEnergy Ω μ α β κ Gc cw xi phiBar p.1 p.2) :=
  convexOn_extrapolatedEnergy_smallGradient_of_integrable hΩ hμ hα hβ hκ₀ hκ₁ hGc hcw hxi phiBar
    fun Φ _ ↦ integrable_regElasticIntegrand_of_ae_bdd hμ hα hβ hκ₀ hκ₁ Φ phiBar hphiBar

end ExtrapolatedConvexity

end

end Papers.arxiv_2506_23249
