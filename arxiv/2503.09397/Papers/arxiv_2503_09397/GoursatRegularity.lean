module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.GoursatKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Order Regularity of Goursat Kernels

First-order characteristic and physical partial derivatives of the Goursat kernels
$v = v_0 + \tilde v$ and $w = w_0 + \tilde w$ for a locally summable potential $q$:
* Characteristic first partial derivatives `vtXi`, `vtEta`, `vXi`, `vEta` and the mixed partial
  derivative `vXiEta` satisfying the Goursat PDE
  $v_{\xi\eta} = -\frac{1}{4} q((\eta - \xi)/2) v(\xi, \eta)$ almost everywhere.
* Joint continuity of `vtXi` and `vtEta` on `charTri R`, exact first-order FTC identities for
  `vtOp` and `vOp`, and diagonal integral identities along lines of constant $\eta - \xi = 2\tau$.
* Physical-coordinate first partial derivatives `wtT` and `wtX`, their joint continuity on
  `spacetimeTri T`, the diagonal identity $\tilde w_t(x, x) + \tilde w_x(x, x) = 0$, and exact
  first-order FTC identities in $t$ and $x$.

## Main declarations

* Characteristic derivatives: `vtXi`, `vtEta`, `vXi`, `vEta`, `vXiEta`, `continuousOn_vtXi`,
  `continuousOn_vtEta`.
* Characteristic FTC and mixed derivatives: `vtOp_eq_integral_vtEta`, `vtOp_eq_integral_vtXi`,
  `vOp_eq_integral_vEta`, `vOp_sub_zero_left_eq_integral_vXi`, `hasFDerivWithinAt_vtOp`,
  `hasDerivAt_vtOp_xi`, `hasDerivAt_vtOp_eta`, `vtEta_eq_integral_vXiEta`,
  `vtXi_sub_diag_eq_integral_vXiEta`, `ae_hasDerivAt_vtEta_xi`, `ae_hasDerivAt_vEta_xi`,
  `ae_hasDerivAt_vtXi_eta`, `ae_hasDerivAt_vXi_eta`.
* Diagonal identities along $\eta - \xi = 2\tau$: `hasDerivAt_vtOp_diag_xi`,
  `vtOp_diag_xi_eq_integral`, `vtOp_diag_eta_eq_integral`, `vOp_diag_xi_sub_zero`,
  `vOp_diag_eta_sub_diag`.
* Physical derivatives: `wtT`, `wtX`, `continuousOn_wtT`, `continuousOn_wtX`,
  `wtT_diag_add_wtX_diag`, `hasDerivAt_wtOp_t`, `hasDerivAt_wtOp_x`, `wtOp_eq_integral_wtT`,
  `wtOp_eq_integral_wtX`, `wtOp_eq_neg_integral_wtX`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3, equations
  `\eqref{v1}`--`\eqref{v eta}` and diagonal derivative identities (lines 289--337).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Topology

/-! ### 1. Characteristic Partial Derivatives $\tilde v_\xi, \tilde v_\eta, v_\xi, v_\eta$ -/

/-- First partial derivative $\tilde v_\xi(\xi, \eta)$ in characteristic coordinates. -/
def vtXi {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (-(1 / 2 : ℂ)) •
      (∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (vOp q ξ (ξ + 2 * τ))) +
    (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (vOp q (ξ - 2 * τ) ξ))

theorem vtXi_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vtXi q ξ η =
      (-(1 / 2 : ℂ)) •
          (∫ τ in (0 : ℝ)..((η - ξ) / 2), (qCLM q τ).comp (vOp q ξ (ξ + 2 * τ))) +
        (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q τ).comp (vOp q (ξ - 2 * τ) ξ)) := rfl

/-- First partial derivative $\tilde v_\eta(\xi, \eta)$ in characteristic coordinates. -/
def vtEta {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (-(1 / 2 : ℂ)) •
    ∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (vOp q (η - 2 * τ) η)

theorem vtEta_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vtEta q ξ η =
      (-(1 / 2 : ℂ)) •
        ∫ τ in ((η - ξ) / 2)..(η / 2), (qCLM q τ).comp (vOp q (η - 2 * τ) η) := rfl

/-- First partial derivative $v_\xi(\xi, \eta) = \frac14 q(\xi/2) + \tilde v_\xi(\xi, \eta)$. -/
def vXi {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (1 / 4 : ℂ) • qCLM q (ξ / 2) + vtXi q ξ η

theorem vXi_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vXi q ξ η = (1 / 4 : ℂ) • qCLM q (ξ / 2) + vtXi q ξ η := rfl

/-- First partial derivative $v_\eta(\xi, \eta) = -\frac14 q(\eta/2) + \tilde v_\eta(\xi, \eta)$. -/
def vEta {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (-(1 / 4 : ℂ)) • qCLM q (η / 2) + vtEta q ξ η

theorem vEta_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vEta q ξ η = (-(1 / 4 : ℂ)) • qCLM q (η / 2) + vtEta q ξ η := rfl

/-- Mixed partial derivative $v_{\xi\eta}(\xi, \eta) = \tilde v_{\xi\eta}(\xi, \eta)
= -\frac14 q\left(\frac{\eta - \xi}{2}\right) v(\xi, \eta)$. -/
def vXiEta {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) : OpMat n :=
  (-(1 / 4 : ℂ)) • (qCLM q ((η - ξ) / 2)).comp (vOp q ξ η)

theorem vXiEta_def {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vXiEta q ξ η = (-(1 / 4 : ℂ)) • (qCLM q ((η - ξ) / 2)).comp (vOp q ξ η) := rfl

@[simp]
theorem vtEta_zero_left {n : ℕ} (q : ℝ → Mat n) (η : ℝ) : vtEta q 0 η = 0 := by
  simp [vtEta]

theorem vtXi_zero_left {n : ℕ} (q : ℝ → Mat n) (η : ℝ) :
    vtXi q 0 η = (-(1 / 2 : ℂ)) • ∫ τ in (0 : ℝ)..(η / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
  simp [vtXi]

/-- On the characteristic diagonal $\xi = \eta$, $\tilde v_\xi(\xi, \xi) + \tilde v_\eta(\xi, \xi)
= 0$. -/
theorem vtXi_diag_add_vtEta_diag {n : ℕ} (q : ℝ → Mat n) (ξ : ℝ) :
    vtXi q ξ ξ + vtEta q ξ ξ = 0 := by
  rw [vtXi_def, vtEta_def, sub_self, zero_div, intervalIntegral.integral_same, smul_zero, zero_add,
    ← add_smul]
  norm_num

private lemma vtEta_eq_inner_integral {n : ℕ} (q : ℝ → Mat n) (ξ η₁ : ℝ) :
    vtEta q ξ η₁ =
      (-(1 / 4 : ℂ)) • ∫ ξ₁ in (0 : ℝ)..ξ, (qCLM q ((η₁ - ξ₁) / 2)).comp (vOp q ξ₁ η₁) := by
  rw [vtEta_def]
  let g : ℝ → OpMat n := fun τ ↦ (qCLM q τ).comp (vOp q (η₁ - 2 * τ) η₁)
  have hsub := intervalIntegral.integral_comp_sub_div (f := g)
    (a := (0 : ℝ)) (b := ξ) two_ne_zero (η₁ / 2)
  have hcongr : ∫ ξ₁ in (0 : ℝ)..ξ, g (η₁ / 2 - ξ₁ / 2) =
      ∫ ξ₁ in (0 : ℝ)..ξ, (qCLM q ((η₁ - ξ₁) / 2)).comp (vOp q ξ₁ η₁) :=
    intervalIntegral.integral_congr fun ξ₁ _ ↦ by
      have h1 : η₁ / 2 - ξ₁ / 2 = (η₁ - ξ₁) / 2 := by ring
      have h2 : η₁ - 2 * ((η₁ - ξ₁) / 2) = ξ₁ := by ring
      simp only [g, h1, h2]
  have ha : η₁ / 2 - ξ / 2 = (η₁ - ξ) / 2 := by ring
  have hb : η₁ / 2 - (0 : ℝ) / 2 = η₁ / 2 := by ring
  rw [← hcongr, hsub, ha, hb, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]; norm_num; rfl

private lemma vtXi_eq_inner_integrals {n : ℕ} (q : ℝ → Mat n) (ξ₁ η : ℝ) :
    vtXi q ξ₁ η =
      (-(1 / 4 : ℂ)) • (∫ η₁ in ξ₁..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (vOp q ξ₁ η₁)) +
      (1 / 4 : ℂ) • (∫ ξ₂ in (0 : ℝ)..ξ₁, (qCLM q ((ξ₁ - ξ₂) / 2)).comp (vOp q ξ₂ ξ₁)) := by
  rw [vtXi_def]
  congr 1
  · let g : ℝ → OpMat n := fun τ ↦ (qCLM q τ).comp (vOp q ξ₁ (ξ₁ + 2 * τ))
    have hsub := intervalIntegral.integral_comp_div_sub (f := g) (a := ξ₁) (b := η) two_ne_zero
      (ξ₁ / 2)
    have hcongr : ∫ η₁ in ξ₁..η, g (η₁ / 2 - ξ₁ / 2) =
        ∫ η₁ in ξ₁..η, (qCLM q ((η₁ - ξ₁) / 2)).comp (vOp q ξ₁ η₁) :=
      intervalIntegral.integral_congr fun η₁ _ ↦ by
        have h1 : η₁ / 2 - ξ₁ / 2 = (η₁ - ξ₁) / 2 := by ring
        have h2 : ξ₁ + 2 * ((η₁ - ξ₁) / 2) = η₁ := by ring
        simp only [g, h1, h2]
    have hend : η / 2 - ξ₁ / 2 = (η - ξ₁) / 2 := by ring
    rw [← hcongr, hsub, sub_self, hend, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]; norm_num; rfl
  · let g : ℝ → OpMat n := fun τ ↦ (qCLM q τ).comp (vOp q (ξ₁ - 2 * τ) ξ₁)
    have hsub := intervalIntegral.integral_comp_sub_div (f := g) (a := (0 : ℝ)) (b := ξ₁)
      two_ne_zero (ξ₁ / 2)
    have hcongr : ∫ ξ₂ in (0 : ℝ)..ξ₁, g (ξ₁ / 2 - ξ₂ / 2) =
        ∫ ξ₂ in (0 : ℝ)..ξ₁, (qCLM q ((ξ₁ - ξ₂) / 2)).comp (vOp q ξ₂ ξ₁) :=
      intervalIntegral.integral_congr fun ξ₂ _ ↦ by
        have h1 : ξ₁ / 2 - ξ₂ / 2 = (ξ₁ - ξ₂) / 2 := by ring
        have h2 : ξ₁ - 2 * ((ξ₁ - ξ₂) / 2) = ξ₂ := by ring
        simp only [g, h1, h2]
    have hend : ξ₁ / 2 - (0 : ℝ) / 2 = ξ₁ / 2 := by ring
    rw [← hcongr, hsub, sub_self, hend, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]; norm_num; rfl

/-- Integral representation
$\tilde v(\xi, \eta) = \int_\xi^\eta \tilde v_\eta(\xi, \eta_1)\,d\eta_1$ for
$0 \le \xi \le \eta$. -/
theorem vtOp_eq_integral_vtEta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    vtOp q ξ η = ∫ η₁ in ξ..η, vtEta q ξ η₁ := by
  let F : ℝ × ℝ → OpMat n := fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vOp q p.1 p.2)
  have hbox : IntegrableOn F (Ioc 0 ξ ×ˢ Ioc ξ η) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_qCLM_shear_comp hq (continuousOn_vOp hq η)).mono_set
      fun ⟨_, _⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ ↦ ⟨ha1.le, ha2.trans hb1.le, hb2⟩
  have hprod : Integrable F ((volume.restrict (Ioc 0 ξ)).prod (volume.restrict (Ioc ξ η))) := by
    rwa [Measure.prod_restrict]
  have hfub := MeasureTheory.integral_prod_symm F hprod
  have h1 : vtOp q ξ η =
      (-(1 / 4 : ℂ)) • ∫ p in Ioc 0 ξ ×ˢ Ioc ξ η, F p ∂(volume.prod volume) := by
    rw [vtOp_def, vStepOp_def]
    congr 1
    rw [intervalIntegral.integral_of_le hξ, setIntegral_congr_fun measurableSet_Ioc
      (fun _ _ ↦ intervalIntegral.integral_of_le hξη), ← setIntegral_prod F hbox]
  have h2 : ∫ p in Ioc 0 ξ ×ˢ Ioc ξ η, F p ∂(volume.prod volume) =
      ∫ η₁ in ξ..η, ∫ ξ₁ in (0 : ℝ)..ξ, F (ξ₁, η₁) := by
    rw [Measure.prod_restrict] at hfub
    rw [hfub, intervalIntegral.integral_of_le hξη]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
      (intervalIntegral.integral_of_le hξ).symm
  rw [h1, h2, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun η₁ _ ↦ (vtEta_eq_inner_integral q ξ η₁).symm

/-- Integral representation
$\tilde v(\xi, \eta) = \int_0^\xi \tilde v_\xi(\xi_1, \eta)\,d\xi_1$ for
$0 \le \xi \le \eta$. -/
theorem vtOp_eq_integral_vtXi {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    vtOp q ξ η = ∫ ξ₁ in (0 : ℝ)..ξ, vtXi q ξ₁ η := by
  let F : ℝ × ℝ → OpMat n := fun p ↦ (qCLM q ((p.2 - p.1) / 2)).comp (vOp q p.1 p.2)
  have hF_tri : IntegrableOn F (charTri η) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_qCLM_shear_comp hq (continuousOn_vOp hq η)
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ ξ ∧ p.1 < p.2 ∧ p.2 ≤ η}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ ξ}
  let C : Set (ℝ × ℝ) := Ioc 0 ξ ×ˢ Ioc ξ η
  have hB_sub_A : B ⊆ A := fun _ hp ↦ ⟨hp.1, hp.2.1.le.trans hp.2.2, hp.2.1, hp.2.2.trans hξη⟩
  have hA_meas : MeasurableSet A := by
    have heq : A = ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 ≤ ξ}) ∩
        ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ η}) := by ext p; simp [A, and_assoc]
    exact heq ▸ ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hB_meas : MeasurableSet B := by
    have heq : B = ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < p.2}) ∩
        {p : ℝ × ℝ | p.2 ≤ ξ} := by ext p; simp [B, and_assoc]
    exact heq ▸ ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)).inter
      (measurableSet_le measurable_snd measurable_const)
  have hDiff : A \ B = C := by
    ext ⟨a, b⟩; simp only [Set.mem_sdiff, mem_prod, mem_Ioc, A, B, C]
    constructor
    · rintro ⟨⟨ha0, haξ, hab, hbη⟩, hnotB⟩
      exact ⟨⟨ha0, haξ⟩, ⟨by by_contra hle; exact hnotB ⟨ha0, hab, not_lt.mp hle⟩, hbη⟩⟩
    · rintro ⟨⟨ha0, haξ⟩, ⟨hξb, hbη⟩⟩
      exact ⟨⟨ha0, haξ, haξ.trans_lt hξb, hbη⟩, fun h ↦ absurd h.2.2 (not_le_of_gt hξb)⟩
  have hFA : IntegrableOn F A (volume.prod volume) :=
    hF_tri.mono_set fun _ hp ↦ ⟨hp.1.le, hp.2.2.1.le, hp.2.2.2⟩
  have hFB : IntegrableOn F B (volume.prod volume) :=
    hF_tri.mono_set fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.trans hξη⟩
  have hFC : IntegrableOn F C (volume.prod volume) := hDiff ▸ hFA.mono_set sdiff_subset
  have hset : ∫ p in C, F p ∂(volume.prod volume) =
      (∫ p in A, F p ∂(volume.prod volume)) - ∫ p in B, F p ∂(volume.prod volume) := by
    rw [← hDiff, setIntegral_sdiff hB_meas hFA hB_sub_A]
  have hA_slice : ∀ ξ₁ ∈ Ioc 0 ξ, ∫ y, A.indicator F (ξ₁, y) = ∫ η₁ in ξ₁..η, F (ξ₁, η₁) := by
    intro ξ₁ hξ₁
    rw [intervalIntegral.integral_of_le (hξ₁.2.trans hξη),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; funext η₁
    by_cases hη₁ : η₁ ∈ Ioc ξ₁ η
    · rw [indicator_of_mem (⟨hξ₁.1, hξ₁.2, hη₁.1, hη₁.2⟩ : (ξ₁, η₁) ∈ A), indicator_of_mem hη₁]
    · rw [indicator_of_notMem (fun (h : (ξ₁, η₁) ∈ A) ↦ hη₁ ⟨h.2.2.1, h.2.2.2⟩),
        indicator_of_notMem hη₁]
  have hB_slice : ∀ ξ₁ ∈ Ioc 0 ξ,
      ∫ x, B.indicator F (x, ξ₁) = ∫ ξ₂ in (0 : ℝ)..ξ₁, F (ξ₂, ξ₁) := by
    intro ξ₁ hξ₁
    rw [intervalIntegral.integral_of_le hξ₁.1.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {ξ₂ : ℝ | ¬ξ₂ ≠ ξ₁} = 0)] with ξ₂ hne'
    by_cases hξ₂ : ξ₂ ∈ Ioc 0 ξ₁
    · rw [indicator_of_mem (⟨hξ₂.1, lt_of_le_of_ne hξ₂.2 hne', hξ₁.2⟩ : (ξ₂, ξ₁) ∈ B),
        indicator_of_mem hξ₂]
    · rw [indicator_of_notMem (fun (h : (ξ₂, ξ₁) ∈ B) ↦ hξ₂ ⟨h.1, h.2.1.le⟩),
        indicator_of_notMem hξ₂]
  have hA_mem : Integrable (fun p : ℝ × ℝ ↦ A.indicator F p) (volume.prod volume) :=
    (integrable_indicator_iff hA_meas).mpr hFA
  have hB_mem : Integrable (fun p : ℝ × ℝ ↦ B.indicator F p) (volume.prod volume) :=
    (integrable_indicator_iff hB_meas).mpr hFB
  have hA_iter : ∫ p in A, F p ∂(volume.prod volume) =
      ∫ ξ₁ in (0 : ℝ)..ξ, ∫ η₁ in ξ₁..η, F (ξ₁, η₁) := by
    rw [← MeasureTheory.integral_indicator hA_meas,
      MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ A.indicator F p) hA_mem,
      intervalIntegral.integral_of_le hξ]
    have hL : ∫ x, (∫ y, A.indicator F (x, y)) = ∫ x in Ioc 0 ξ, ∫ y, A.indicator F (x, y) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext x
      by_cases hx : x ∈ Ioc 0 ξ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦
          indicator_of_notMem (fun (hmem : (x, y) ∈ A) ↦ hx ⟨hmem.1, hmem.2.1⟩) _)
    rw [hL]; exact setIntegral_congr_fun measurableSet_Ioc hA_slice
  have hB_iter : ∫ p in B, F p ∂(volume.prod volume) =
      ∫ ξ₁ in (0 : ℝ)..ξ, ∫ ξ₂ in (0 : ℝ)..ξ₁, F (ξ₂, ξ₁) := by
    rw [← MeasureTheory.integral_indicator hB_meas,
      MeasureTheory.integral_prod_symm (fun p : ℝ × ℝ ↦ B.indicator F p) hB_mem,
      intervalIntegral.integral_of_le hξ]
    have hL : ∫ y, (∫ x, B.indicator F (x, y)) = ∫ y in Ioc 0 ξ, ∫ x, B.indicator F (x, y) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext y
      by_cases hy : y ∈ Ioc 0 ξ
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦
          indicator_of_notMem (fun (hmem : (x, y) ∈ B) ↦ hy ⟨hmem.1.trans hmem.2.1, hmem.2.2⟩) _)
    rw [hL]; exact setIntegral_congr_fun measurableSet_Ioc hB_slice
  have h1 : vtOp q ξ η = (-(1 / 4 : ℂ)) • ∫ p in C, F p ∂(volume.prod volume) := by
    rw [vtOp_def, vStepOp_def]
    congr 1
    rw [intervalIntegral.integral_of_le hξ, setIntegral_congr_fun measurableSet_Ioc
      (fun _ _ ↦ intervalIntegral.integral_of_le hξη), ← setIntegral_prod F hFC]
  have hi1 : IntervalIntegrable (fun ξ₁ ↦ (-(1 / 4 : ℂ)) • ∫ η₁ in ξ₁..η, F (ξ₁, η₁))
      volume 0 ξ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).mpr
      ((hA_mem.integral_prod_left.integrableOn (s := Ioc 0 ξ)).congr_fun hA_slice
        measurableSet_Ioc)).smul (-(1 / 4 : ℂ))
  have hi2 : IntervalIntegrable (fun ξ₁ ↦ (1 / 4 : ℂ) • ∫ ξ₂ in (0 : ℝ)..ξ₁, F (ξ₂, ξ₁))
      volume 0 ξ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).mpr
      ((hB_mem.integral_prod_right.integrableOn (s := Ioc 0 ξ)).congr_fun hB_slice
        measurableSet_Ioc)).smul (1 / 4 : ℂ)
  rw [h1, hset, hA_iter, hB_iter, smul_sub, sub_eq_add_neg, ← neg_smul, neg_neg,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun ξ₁ _ ↦ (vtXi_eq_inner_integrals q ξ₁ η).symm

/-! ### 2. Continuity of $\tilde v_\xi$ and $\tilde v_\eta$ on Characteristic Triangles -/

private lemma ae_ne_singleton {c : ℝ} {s : Set ℝ} :
    ∀ᵐ τ ∂volume.restrict s, τ ≠ c :=
  ae_restrict_of_ae (ae_iff.mpr (by simp))

private lemma tendsto_integral_opMat_of_dominated_convergence {n : ℕ} {α : Type*}
    {l : Filter α} [l.IsCountablyGenerated] {μ : Measure ℝ}
    {F : α → ℝ → OpMat n} {f : ℝ → OpMat n} (bound : ℝ → ℝ)
    (hF_meas : ∀ᶠ a in l, AEStronglyMeasurable (F a) μ)
    (h_bound : ∀ᶠ a in l, ∀ᵐ x ∂μ, ‖F a x‖ ≤ bound x)
    (bound_integrable : Integrable bound μ)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun a ↦ F a x) l (𝓝 (f x))) :
    Tendsto (fun a ↦ ∫ x, F a x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
  MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    bound_integrable h_lim

private lemma integral_eq_sub_of_hasDerivAt_opMat {n : ℕ} {f f' : ℝ → OpMat n} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ y in a..b, f' y = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint

private lemma charTri_eq_empty_of_neg {R : ℝ} (hR : R < 0) : charTri R = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, h3⟩ ↦ by linarith

private lemma continuousOn_vtIntegral_helper {n : ℕ}
    {qOp : ℝ → OpMat n} {u : ℝ × ℝ → OpMat n} {R : ℝ}
    (hqOp : IntegrableOn qOp (Ioc 0 (R / 2)) volume) (hu : ContinuousOn u (charTri R))
    (a b : ℝ × ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ p ∈ charTri R, 0 ≤ a p ∧ a p ≤ b p ∧ b p ≤ R / 2)
    (γ₁ γ₂ : ℝ × ℝ → ℝ → ℝ)
    (hγ₁ : Continuous (Function.uncurry γ₁)) (hγ₂ : Continuous (Function.uncurry γ₂))
    (hγ_mem : ∀ p ∈ charTri R, ∀ τ ∈ Icc (a p) (b p), (γ₁ p τ, γ₂ p τ) ∈ charTri R) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ τ in a p..b p, (qOp τ).comp (u (γ₁ p τ, γ₂ p τ))) (charTri R) := by
  obtain ⟨M, hM⟩ := (isCompact_charTri R).exists_bound_of_continuousOn hu
  intro p₀ hp₀
  rw [ContinuousWithinAt]
  let F : ℝ × ℝ → ℝ → OpMat n := fun p ↦
    (Ioc (a p) (b p)).indicator fun τ ↦ (qOp τ).comp (u (γ₁ p τ, γ₂ p τ))
  have heq : ∀ p ∈ charTri R,
      ∫ τ in a p..b p, (qOp τ).comp (u (γ₁ p τ, γ₂ p τ)) = ∫ τ in Ioc 0 (R / 2), F p τ := by
    intro p hp
    rcases hab p hp with ⟨ha0, hab', hbR⟩
    rw [intervalIntegral.integral_of_le hab', ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; funext τ
    by_cases hτ : τ ∈ Ioc (a p) (b p)
    · have hτR : τ ∈ Ioc 0 (R / 2) := ⟨ha0.trans_lt hτ.1, hτ.2.trans hbR⟩
      simp only [F, indicator_of_mem hτ, indicator_of_mem hτR]
    · by_cases hτR : τ ∈ Ioc 0 (R / 2)
      · simp only [F, indicator_of_notMem hτ, indicator_of_mem hτR]
      · simp only [F, indicator_of_notMem hτ, indicator_of_notMem hτR]
  have hF_meas : ∀ᶠ p in 𝓝[charTri R] p₀,
      AEStronglyMeasurable (F p) (volume.restrict (Ioc 0 (R / 2))) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    rcases hab p hp with ⟨ha0, _, hbR⟩
    have hq_sub : IntegrableOn qOp (Ioc (a p) (b p)) volume :=
      hqOp.mono_set (Ioc_subset_Ioc ha0 hbR)
    have hγ_cont : ContinuousOn (fun τ ↦ (γ₁ p τ, γ₂ p τ)) (Icc (a p) (b p)) :=
      ((hγ₁.comp (continuous_const.prodMk continuous_id)).prodMk
        (hγ₂.comp (continuous_const.prodMk continuous_id))).continuousOn
    have hv_cont : ContinuousOn (fun τ ↦ u (γ₁ p τ, γ₂ p τ)) (Ioc (a p) (b p)) :=
      (hu.comp hγ_cont fun τ hτ ↦ hγ_mem p hp τ hτ).mono Ioc_subset_Icc_self
    have hres : (volume.restrict (Ioc 0 (R / 2))).restrict (Ioc (a p) (b p)) =
        volume.restrict (Ioc (a p) (b p)) := by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc ha0 hbR)]
    change AEStronglyMeasurable
      ((Ioc (a p) (b p)).indicator fun τ ↦ (qOp τ).comp (u (γ₁ p τ, γ₂ p τ)))
      (volume.restrict (Ioc 0 (R / 2)))
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, hres]
    exact continuous_comp_opMat_left.comp_aestronglyMeasurable
      (hq_sub.aestronglyMeasurable.prodMk (hv_cont.aestronglyMeasurable measurableSet_Ioc))
  have hbound : ∀ᶠ p in 𝓝[charTri R] p₀, ∀ᵐ τ ∂volume.restrict (Ioc 0 (R / 2)),
      ‖F p τ‖ ≤ ‖qOp τ‖ * max M 0 := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    refine Filter.Eventually.of_forall fun τ ↦ ?_
    by_cases hτ : τ ∈ Ioc (a p) (b p)
    · rw [show F p τ = (qOp τ).comp (u (γ₁ p τ, γ₂ p τ)) from indicator_of_mem hτ _]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left
          ((hM _ (hγ_mem p hp τ (Ioc_subset_Icc_self hτ))).trans (le_max_left M 0))
          (norm_nonneg _))
    · rw [show F p τ = 0 from indicator_of_notMem hτ _, norm_zero]
      exact mul_nonneg (norm_nonneg _) (le_max_right M 0)
  have hlim : ∀ᵐ τ ∂volume.restrict (Ioc 0 (R / 2)),
      Tendsto (fun p ↦ F p τ) (𝓝[charTri R] p₀) (𝓝 (F p₀ τ)) := by
    filter_upwards [ae_ne_singleton (c := a p₀), ae_ne_singleton (c := b p₀)] with τ hne_a hne_b
    by_cases hτ : τ ∈ Ioc (a p₀) (b p₀)
    · have hev_a : ∀ᶠ p in 𝓝[charTri R] p₀, a p < τ :=
        nhdsWithin_le_nhds ((isOpen_lt ha continuous_const).mem_nhds hτ.1)
      have hev_b : ∀ᶠ p in 𝓝[charTri R] p₀, τ < b p :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_const hb).mem_nhds (lt_of_le_of_ne hτ.2 hne_b))
      have hγ_tend : Tendsto (fun p ↦ (γ₁ p τ, γ₂ p τ)) (𝓝[charTri R] p₀)
          (𝓝[charTri R] (γ₁ p₀ τ, γ₂ p₀ τ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((((hγ₁.comp (continuous_id.prodMk continuous_const)).prodMk
            (hγ₂.comp (continuous_id.prodMk continuous_const))).tendsto p₀).mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, hev_a, hev_b] with p hp hpa hpb
        exact hγ_mem p hp τ ⟨hpa.le, hpb.le⟩
      have hv_tend := Filter.Tendsto.comp
        (hu (γ₁ p₀ τ, γ₂ p₀ τ) (hγ_mem p₀ hp₀ τ (Ioc_subset_Icc_self hτ))) hγ_tend
      have hcomp_tend := Filter.Tendsto.comp
        (continuous_comp_opMat_left.tendsto (qOp τ, u (γ₁ p₀ τ, γ₂ p₀ τ)))
        (tendsto_const_nhds.prodMk_nhds hv_tend)
      rw [show F p₀ τ = (qOp τ).comp (u (γ₁ p₀ τ, γ₂ p₀ τ)) from indicator_of_mem hτ _]
      refine hcomp_tend.congr' ?_
      filter_upwards [hev_a, hev_b] with p hpa hpb
      exact (indicator_of_mem (⟨hpa, hpb.le⟩ : τ ∈ Ioc (a p) (b p))
        (fun t ↦ (qOp t).comp (u (γ₁ p t, γ₂ p t)))).symm
    · have hor : τ < a p₀ ∨ b p₀ < τ := by
        rcases lt_or_gt_of_ne hne_a with h1 | h1
        · exact Or.inl h1
        · rcases lt_or_gt_of_ne hne_b with h2 | h2
          · exact absurd ⟨h1, h2.le⟩ hτ
          · exact Or.inr h2
      rw [show F p₀ τ = 0 from indicator_of_notMem hτ _]
      refine tendsto_const_nhds.congr' ?_
      rcases hor with hlt | hgt
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const ha).mem_nhds hlt)] with p hp
        exact (indicator_of_notMem (fun h : τ ∈ Ioc (a p) (b p) ↦ not_lt.mpr hp.le h.1)
          (fun t ↦ (qOp t).comp (u (γ₁ p t, γ₂ p t)))).symm
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt hb continuous_const).mem_nhds hgt)] with p hp
        exact (indicator_of_notMem (fun h : τ ∈ Ioc (a p) (b p) ↦ not_lt.mpr h.2 hp)
          (fun t ↦ (qOp t).comp (u (γ₁ p t, γ₂ p t)))).symm
  have htend := tendsto_integral_opMat_of_dominated_convergence (fun τ ↦ ‖qOp τ‖ * max M 0)
    hF_meas hbound (hqOp.norm.mul_const (max M 0)) hlim
  rw [heq p₀ hp₀]
  exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with p hp; exact (heq p hp).symm)

/-- Joint continuity of $\tilde v_\xi$ on the characteristic triangle `charTri R`. -/
theorem continuousOn_vtXi {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (R : ℝ) :
    ContinuousOn (Function.uncurry (vtXi q)) (charTri R) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [charTri_eq_empty_of_neg hR]; exact continuousOn_empty _
  · have hqOp : IntegrableOn (qCLM q) (Ioc 0 (R / 2)) volume :=
      (hq (R / 2) (by positivity)).mono_set Ioc_subset_Icc_self
    have hv := continuousOn_vOp hq R
    have h1 := continuousOn_vtIntegral_helper hqOp hv (fun _ ↦ 0) (fun p ↦ (p.2 - p.1) / 2)
      continuous_const ((continuous_snd.sub continuous_fst).div_const 2)
      (fun _ hp ↦ ⟨le_rfl, by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩)
      (fun p _ ↦ p.1) (fun p τ ↦ p.1 + 2 * τ) (continuous_fst.comp continuous_fst)
      ((continuous_fst.comp continuous_fst).add (continuous_const.mul continuous_snd))
      fun _ hp _ hτ ↦ ⟨hp.1, by linarith [hτ.1], by linarith [hτ.2, hp.2.2]⟩
    have h2 := continuousOn_vtIntegral_helper hqOp hv (fun _ ↦ 0) (fun p ↦ p.1 / 2)
      continuous_const (continuous_fst.div_const 2)
      (fun _ hp ↦ ⟨le_rfl, by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩)
      (fun p τ ↦ p.1 - 2 * τ) (fun p _ ↦ p.1)
      ((continuous_fst.comp continuous_fst).sub (continuous_const.mul continuous_snd))
      (continuous_fst.comp continuous_fst)
      fun _ hp _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1], hp.2.1.trans hp.2.2⟩
    exact ((h1.const_smul (-(1 / 2 : ℂ))).add (h2.const_smul (1 / 2 : ℂ))).congr fun _ _ ↦ rfl

/-- Joint continuity of $\tilde v_\eta$ on the characteristic triangle `charTri R`. -/
theorem continuousOn_vtEta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (R : ℝ) :
    ContinuousOn (Function.uncurry (vtEta q)) (charTri R) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [charTri_eq_empty_of_neg hR]; exact continuousOn_empty _
  · have hqOp : IntegrableOn (qCLM q) (Ioc 0 (R / 2)) volume :=
      (hq (R / 2) (by positivity)).mono_set Ioc_subset_Icc_self
    have h1 := continuousOn_vtIntegral_helper hqOp (continuousOn_vOp hq R)
      (fun p ↦ (p.2 - p.1) / 2) (fun p ↦ p.2 / 2)
      ((continuous_snd.sub continuous_fst).div_const 2) (continuous_snd.div_const 2)
      (fun _ hp ↦ ⟨by linarith [hp.2.1], by linarith [hp.1], by linarith [hp.2.2]⟩)
      (fun p τ ↦ p.2 - 2 * τ) (fun p _ ↦ p.2)
      ((continuous_snd.comp continuous_fst).sub (continuous_const.mul continuous_snd))
      (continuous_snd.comp continuous_fst)
      fun _ hp _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, hp.2.1], hp.2.2⟩
    exact (h1.const_smul (-(1 / 2 : ℂ))).congr fun _ _ ↦ rfl

/-! ### 3. First-Order FTC Identities, Total Differentiability, and Mixed Derivatives -/

private lemma intervalIntegrable_qCLM_half_add {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {τ a b : ℝ}
    (ha : 0 ≤ a / 2 + τ) (hb : 0 ≤ b / 2 + τ) :
    IntervalIntegrable (fun s ↦ qCLM q (s / 2 + τ)) volume a b := by
  have h := ((hq.intervalIntegrable (a := a / 2 + τ) (b := b / 2 + τ) ha hb).comp_add_right τ
    ).comp_mul_left (c := (1 / 2 : ℝ)) (by norm_num)
  have ha' : (a / 2 + τ - τ) / (1 / 2) = a := by ring
  have hb' : (b / 2 + τ - τ) / (1 / 2) = b := by ring
  have hfn : (fun s : ℝ ↦ qCLM q (1 / 2 * s + τ)) = fun s ↦ qCLM q (s / 2 + τ) := by
    ext s; ring_nf
  rwa [ha', hb', hfn] at h

private lemma intervalIntegrable_qCLM_half {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ qCLM q (s / 2)) volume a b := by
  simpa only [add_zero] using
    intervalIntegrable_qCLM_half_add hq (τ := 0) (a := a) (b := b) (by linarith) (by linarith)

/-- Integral representation $v(\xi, \eta) = \int_\xi^\eta v_\eta(\xi, \eta_1)\,d\eta_1$ for
$0 \le \xi \le \eta$. -/
theorem vOp_eq_integral_vEta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    vOp q ξ η = ∫ η₁ in ξ..η, vEta q ξ η₁ := by
  have h0 : vZeroOp q ξ η = ∫ η₁ in ξ..η, (-(1 / 4 : ℂ)) • qCLM q (η₁ / 2) := by
    rw [vZeroOp_def, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_div (f := qCLM q) two_ne_zero,
      ← algebraMap_smul ℂ (2 : ℝ), smul_smul]
    norm_num
  have hiq : IntervalIntegrable (fun η₁ ↦ (-(1 / 4 : ℂ)) • qCLM q (η₁ / 2)) volume ξ η :=
    (intervalIntegrable_qCLM_half hq hξ (hξ.trans hξη)).smul (-(1 / 4 : ℂ))
  have hivt : IntervalIntegrable (fun η₁ ↦ vtEta q ξ η₁) volume ξ η :=
    ((continuousOn_vtEta hq η).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ (hy : _ ∈ Icc ξ η) ↦ ⟨hξ, hy.1, hy.2⟩).intervalIntegrable_of_Icc hξη
  rw [vOp_eq_vZeroOp_add_vtOp hq hξ hξη, h0, vtOp_eq_integral_vtEta hq hξ hξη,
    ← intervalIntegral.integral_add hiq hivt]
  rfl

/-- Integral representation $v(\xi, \eta) - v(0, \eta) = \int_0^\xi v_\xi(\xi_1, \eta)\,d\xi_1$
for $0 \le \xi \le \eta$. -/
theorem vOp_sub_zero_left_eq_integral_vXi {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    vOp q ξ η - vOp q 0 η = ∫ ξ₁ in (0 : ℝ)..ξ, vXi q ξ₁ η := by
  have h0 : vZeroOp q ξ η - vZeroOp q 0 η = ∫ ξ₁ in (0 : ℝ)..ξ, (1 / 4 : ℂ) • qCLM q (ξ₁ / 2) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable le_rfl (by linarith : 0 ≤ ξ / 2))
      (hq.intervalIntegrable (by linarith : 0 ≤ ξ / 2) (by linarith : 0 ≤ η / 2))
    have hsub : (∫ s in (ξ / 2)..(η / 2), qCLM q s) - (∫ s in (0 : ℝ)..(η / 2), qCLM q s) =
        -(∫ s in (0 : ℝ)..(ξ / 2), qCLM q s) := by rw [← hadd]; abel
    rw [vZeroOp_def, vZeroOp_zero_left, ← smul_sub, hsub, smul_neg, ← neg_smul, neg_neg,
      intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_div (f := qCLM q) two_ne_zero,
      zero_div, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]
    norm_num
  have hiq : IntervalIntegrable (fun ξ₁ ↦ (1 / 4 : ℂ) • qCLM q (ξ₁ / 2)) volume 0 ξ :=
    (intervalIntegrable_qCLM_half hq le_rfl hξ).smul (1 / 4 : ℂ)
  have hivt : IntervalIntegrable (fun ξ₁ ↦ vtXi q ξ₁ η) volume 0 ξ :=
    ((continuousOn_vtXi hq η).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ (hx : _ ∈ Icc 0 ξ) ↦ ⟨hx.1, hx.2.trans hξη, le_rfl⟩).intervalIntegrable_of_Icc hξ
  rw [vOp_eq_vZeroOp_add_vtOp hq hξ hξη, vOp_zero_left hq (hξ.trans hξη),
    add_sub_right_comm, h0, vtOp_eq_integral_vtXi hq hξ hξη,
    ← intervalIntegral.integral_add hiq hivt]
  rfl

private lemma vtOp_sub_vtOp_xi {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x₁ x₂ η : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (h₁ : x₁ ≤ η) (h₂ : x₂ ≤ η) :
    vtOp q x₂ η - vtOp q x₁ η = ∫ x in x₁..x₂, vtXi q x η := by
  have hi : ∀ a : ℝ, 0 ≤ a → a ≤ η → IntervalIntegrable (fun x ↦ vtXi q x η) volume 0 a :=
    fun a ha hle ↦ ((continuousOn_vtXi hq η).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ (hx : _ ∈ Icc 0 a) ↦ ⟨hx.1, hx.2.trans hle, le_rfl⟩).intervalIntegrable_of_Icc ha
  rw [vtOp_eq_integral_vtXi hq hx₂ h₂, vtOp_eq_integral_vtXi hq hx₁ h₁,
    intervalIntegral.integral_interval_sub_left (hi x₂ hx₂ h₂) (hi x₁ hx₁ h₁)]

private lemma vtOp_sub_vtOp_eta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ y₁ y₂ : ℝ} (hξ : 0 ≤ ξ) (h₁ : ξ ≤ y₁) (h₂ : ξ ≤ y₂) :
    vtOp q ξ y₂ - vtOp q ξ y₁ = ∫ y in y₁..y₂, vtEta q ξ y := by
  have hi : ∀ b : ℝ, ξ ≤ b → IntervalIntegrable (fun y ↦ vtEta q ξ y) volume ξ b :=
    fun b hb ↦ ((continuousOn_vtEta hq b).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ (hy : _ ∈ Icc ξ b) ↦ ⟨hξ, hy.1, hy.2⟩).intervalIntegrable_of_Icc hb
  rw [vtOp_eq_integral_vtEta hq hξ h₂, vtOp_eq_integral_vtEta hq hξ h₁,
    intervalIntegral.integral_interval_sub_left (hi y₂ h₂) (hi y₁ h₁)]

private lemma hasFDerivWithinAt_charTri_of_integrals {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {R : ℝ} {f fx fy : ℝ × ℝ → E}
    (hfx : ContinuousOn fx (charTri R)) (hfy : ContinuousOn fy (charTri R))
    (hsub_x : ∀ {x₁ x₂ y : ℝ}, (x₁, y) ∈ charTri R → (x₂, y) ∈ charTri R →
      f (x₂, y) - f (x₁, y) = ∫ x in x₁..x₂, fx (x, y))
    (hsub_y : ∀ {x y₁ y₂ : ℝ}, (x, y₁) ∈ charTri R → (x, y₂) ∈ charTri R →
      f (x, y₂) - f (x, y₁) = ∫ y in y₁..y₂, fy (x, y))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ charTri R) :
    HasFDerivWithinAt f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx p₀) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fy p₀))
      (charTri R) p₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hξ_cont⟩ := Metric.continuousWithinAt_iff.mp (hfx p₀ hp₀) (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hη_cont⟩ := Metric.continuousWithinAt_iff.mp (hfy p₀ hp₀) (c / 2) (half_pos hc)
  let δ : ℝ := min δ₁ δ₂
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p₀ (lt_min hδ₁ hδ₂))] with p hp hball
  have hp_lt : ‖p - p₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hball
  have habs_uIcc : ∀ {a b t : ℝ}, t ∈ uIcc a b → |t - a| ≤ |b - a| := by
    intro a b t ht
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith [ht.2]
    · rw [uIcc_of_ge hba] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith [ht.1]
  have hdist_lt : ∀ {x y : ℝ}, |x - p₀.1| ≤ ‖p - p₀‖ → |y - p₀.2| ≤ ‖p - p₀‖ →
      dist (x, y) p₀ < δ := fun {x y} hx hy ↦ by
    rw [dist_eq_norm]
    have hmax : ‖((x, y) : ℝ × ℝ) - p₀‖ = max |x - p₀.1| |y - p₀.2| := by
      rw [Prod.norm_def]; rfl
    exact hmax ▸ (max_le hx hy).trans_lt hp_lt
  have hbound_int : ∀ {a b : ℝ} {g : ℝ → E} {v : E},
      ContinuousOn g (uIcc a b) → (∀ t ∈ uIcc a b, ‖g t - v‖ ≤ c / 2) →
      ‖(∫ t in a..b, g t) - (b - a) • v‖ ≤ c / 2 * |b - a| := fun hcont hle ↦ by
    rw [← intervalIntegral.integral_const (a := _) (b := _) (c := _),
      ← intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ hle t (uIoc_subset_uIcc ht)
  have hf1 : |p.1 - p₀.1| ≤ ‖p - p₀‖ := norm_fst_le (p - p₀)
  have hf2 : |p.2 - p₀.2| ≤ ‖p - p₀‖ := norm_snd_le (p - p₀)
  change ‖f p - f p₀ - ((p.1 - p₀.1) • fx p₀ + (p.2 - p₀.2) • fy p₀)‖ ≤ c * ‖p - p₀‖
  have hstep : ∀ {y_x x_y : ℝ},
      f p - f p₀ = (∫ x in p₀.1..p.1, fx (x, y_x)) + (∫ y in p₀.2..p.2, fy (x_y, y)) →
      (∀ x ∈ uIcc p₀.1 p.1, (x, y_x) ∈ charTri R) → |y_x - p₀.2| ≤ ‖p - p₀‖ →
      (∀ y ∈ uIcc p₀.2 p.2, (x_y, y) ∈ charTri R) → |x_y - p₀.1| ≤ ‖p - p₀‖ →
      ‖f p - f p₀ - ((p.1 - p₀.1) • fx p₀ + (p.2 - p₀.2) • fy p₀)‖ ≤ c * ‖p - p₀‖ := by
    intro y_x x_y hsplit hmem1 hyx hmem2 hxy
    have hrew : f p - f p₀ - ((p.1 - p₀.1) • fx p₀ + (p.2 - p₀.2) • fy p₀) =
        ((∫ x in p₀.1..p.1, fx (x, y_x)) - (p.1 - p₀.1) • fx p₀) +
        ((∫ y in p₀.2..p.2, fy (x_y, y)) - (p.2 - p₀.2) • fy p₀) := by rw [hsplit]; abel
    rw [hrew]
    have hb1 : ‖(∫ x in p₀.1..p.1, fx (x, y_x)) - (p.1 - p₀.1) • fx p₀‖ ≤
        c / 2 * |p.1 - p₀.1| :=
      hbound_int (hfx.comp (continuousOn_id.prodMk continuousOn_const) hmem1) fun x hx ↦
        le_of_lt (by
          simpa only [dist_eq_norm] using hξ_cont (hmem1 x hx)
            ((hdist_lt ((habs_uIcc hx).trans hf1) hyx).trans_le (min_le_left _ _)))
    have hb2 : ‖(∫ y in p₀.2..p.2, fy (x_y, y)) - (p.2 - p₀.2) • fy p₀‖ ≤
        c / 2 * |p.2 - p₀.2| :=
      hbound_int (hfy.comp (continuousOn_const.prodMk continuousOn_id) hmem2) fun y hy ↦
        le_of_lt (by
          simpa only [dist_eq_norm] using hη_cont (hmem2 y hy)
            ((hdist_lt hxy ((habs_uIcc hy).trans hf2)).trans_le (min_le_right _ _)))
    have htri := norm_add_le
      ((∫ x in p₀.1..p.1, fx (x, y_x)) - (p.1 - p₀.1) • fx p₀)
      ((∫ y in p₀.2..p.2, fy (x_y, y)) - (p.2 - p₀.2) • fy p₀)
    have hm1 : c / 2 * |p.1 - p₀.1| ≤ c / 2 * ‖p - p₀‖ :=
      mul_le_mul_of_nonneg_left hf1 (by positivity)
    have hm2 : c / 2 * |p.2 - p₀.2| ≤ c / 2 * ‖p - p₀‖ :=
      mul_le_mul_of_nonneg_left hf2 (by positivity)
    linarith
  rcases le_total p₀.1 p.1 with hle | hle
  · have hmid : (p₀.1, p.2) ∈ charTri R := ⟨hp₀.1, hle.trans hp.2.1, hp.2.2⟩
    refine hstep (by rw [← hsub_x hmid hp, ← hsub_y hp₀ hmid]; abel) ?_ hf2 ?_ (by simp)
    · intro x hx; rw [uIcc_of_le hle] at hx; exact ⟨hp₀.1.trans hx.1, hx.2.trans hp.2.1, hp.2.2⟩
    · intro y hy
      exact ⟨hp₀.1, (le_min hp₀.2.1 (hle.trans hp.2.1)).trans hy.1,
        hy.2.trans (max_le hp₀.2.2 hp.2.2)⟩
  · have hmid : (p.1, p₀.2) ∈ charTri R := ⟨hp.1, hle.trans hp₀.2.1, hp₀.2.2⟩
    refine hstep (by rw [← hsub_x hp₀ hmid, ← hsub_y hmid hp]; abel) ?_ (by simp) ?_ hf1
    · intro x hx; rw [uIcc_of_ge hle] at hx; exact ⟨hp.1.trans hx.1, hx.2.trans hp₀.2.1, hp₀.2.2⟩
    · intro y hy
      exact ⟨hp.1, (le_min (hle.trans hp₀.2.1) hp.2.1).trans hy.1,
        hy.2.trans (max_le hp₀.2.2 hp.2.2)⟩

/-- Total Fréchet differentiability of $\tilde v$ within any characteristic triangle `charTri R`. -/
theorem hasFDerivWithinAt_vtOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ charTri R) :
    HasFDerivWithinAt (Function.uncurry (vtOp q))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (vtXi q p₀.1 p₀.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (vtEta q p₀.1 p₀.2))
      (charTri R) p₀ :=
  hasFDerivWithinAt_charTri_of_integrals (continuousOn_vtXi hq R) (continuousOn_vtEta hq R)
    (fun h₁ h₂ ↦ vtOp_sub_vtOp_xi hq h₁.1 h₂.1 h₁.2.1 h₂.2.1)
    (fun h₁ h₂ ↦ vtOp_sub_vtOp_eta hq h₁.1 h₁.2.1 h₂.2.1) hp₀

private lemma hasDerivAt_vtOp_comp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {R a b t₀ c₁ c₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hγ₁ : HasDerivAt γ₁ c₁ t₀) (hγ₂ : HasDerivAt γ₂ c₂ t₀)
    (hmaps : ∀ t ∈ Ioo a b, (γ₁ t, γ₂ t) ∈ charTri R) :
    HasDerivAt (fun t ↦ vtOp q (γ₁ t) (γ₂ t))
      (c₁ • vtXi q (γ₁ t₀) (γ₂ t₀) + c₂ • vtEta q (γ₁ t₀) (γ₂ t₀)) t₀ := by
  have hfd := hasFDerivWithinAt_vtOp hq (hmaps t₀ ht₀)
  have hc := (hfd.comp_hasDerivWithinAt t₀ (hγ₁.prodMk hγ₂).hasDerivWithinAt hmaps).hasDerivAt
    (Ioo_mem_nhds ht₀.1 ht₀.2)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] using hc

/-- Classical $\xi$-derivative of $\tilde v(\xi, \eta)$ for $0 < \xi < \eta$. -/
theorem hasDerivAt_vtOp_xi {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ < η) :
    HasDerivAt (fun x ↦ vtOp q x η) (vtXi q ξ η) ξ := by
  simpa only [one_smul, zero_smul, add_zero] using
    hasDerivAt_vtOp_comp hq (R := η) ⟨hξ, hξη⟩ (hasDerivAt_id' ξ) (hasDerivAt_const ξ η)
      fun _ hx ↦ ⟨hx.1.le, hx.2.le, le_rfl⟩

/-- Classical $\eta$-derivative of $\tilde v(\xi, \eta)$ for $0 \le \xi < \eta$. -/
theorem hasDerivAt_vtOp_eta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ < η) :
    HasDerivAt (fun y ↦ vtOp q ξ y) (vtEta q ξ η) η := by
  simpa only [one_smul, zero_smul, zero_add] using
    hasDerivAt_vtOp_comp hq (R := η + 1) ⟨hξη, lt_add_one η⟩
      (hasDerivAt_const η ξ) (hasDerivAt_id' η)
      fun _ hy ↦ ⟨hξ, hy.1.le, hy.2.le⟩

/-- Integral representation
$\tilde v_\eta(\xi, \eta) = \int_0^\xi v_{\xi\eta}(\xi_1, \eta)\,d\xi_1$. -/
theorem vtEta_eq_integral_vXiEta {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vtEta q ξ η = ∫ ξ₁ in (0 : ℝ)..ξ, vXiEta q ξ₁ η := by
  rw [vtEta_eq_inner_integral, ← intervalIntegral.integral_smul]
  rfl

/-- Integral representation
$\tilde v_\xi(\xi, \eta) - \tilde v_\xi(\xi, \xi) =
\int_\xi^\eta v_{\xi\eta}(\xi, \eta_1)\,d\eta_1$. -/
theorem vtXi_sub_diag_eq_integral_vXiEta {n : ℕ} (q : ℝ → Mat n) (ξ η : ℝ) :
    vtXi q ξ η - vtXi q ξ ξ = ∫ η₁ in ξ..η, vXiEta q ξ η₁ := by
  have hdiag : vtXi q ξ ξ =
      (1 / 4 : ℂ) • ∫ ξ₂ in (0 : ℝ)..ξ, (qCLM q ((ξ - ξ₂) / 2)).comp (vOp q ξ₂ ξ) := by
    rw [vtXi_eq_inner_integrals, intervalIntegral.integral_same, smul_zero, zero_add]
  rw [vtXi_eq_inner_integrals, hdiag, add_sub_cancel_right, ← intervalIntegral.integral_smul]
  rfl

private lemma intervalIntegrable_comp_opMat {n : ℕ} {f g : ℝ → OpMat n} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t ↦ (f t).comp (g t)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hf_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf
  have hmeas : AEStronglyMeasurable (fun t ↦ (f t).comp (g t)) (volume.restrict (Ioc a b)) :=
    continuous_comp_opMat_left.comp_aestronglyMeasurable
      (hf_on.aestronglyMeasurable.prodMk
        ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (hf_on.norm.mul_const (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ((hM t (Ioc_subset_Icc_self ht)).trans (le_max_left M 0))
      (norm_nonneg _))

private lemma intervalIntegrable_vXiEta_left {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {η : ℝ} (hη : 0 ≤ η) :
    IntervalIntegrable (fun ξ₁ ↦ vXiEta q ξ₁ η) volume 0 η := by
  have hq_line : IntervalIntegrable (fun ξ₁ ↦ qCLM q ((η - ξ₁) / 2)) volume 0 η := by
    have h2 := (((hq.intervalIntegrable le_rfl (by linarith : 0 ≤ η / 2)).comp_sub_left
      (η / 2)).symm).comp_mul_left (c := (1 / 2 : ℝ)) (by norm_num)
    have ha : (η / 2 - η / 2) / (1 / 2) = 0 := by ring
    have hb : (η / 2 - 0) / (1 / 2) = η := by ring
    have hfn : (fun ξ₁ : ℝ ↦ qCLM q (η / 2 - 1 / 2 * ξ₁)) =
        fun ξ₁ ↦ qCLM q ((η - ξ₁) / 2) := by ext ξ₁; ring_nf
    rwa [ha, hb, hfn] at h2
  have hv_cont : ContinuousOn (fun ξ₁ ↦ vOp q ξ₁ η) (Icc 0 η) :=
    (continuousOn_vOp hq η).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hξ₁ ↦ ⟨hξ₁.1, hξ₁.2, le_rfl⟩
  exact (intervalIntegrable_comp_opMat hη hq_line hv_cont).smul (-(1 / 4 : ℂ))

private lemma intervalIntegrable_vXiEta_right {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {ξ R : ℝ} (hξ : 0 ≤ ξ) (hξR : ξ ≤ R) :
    IntervalIntegrable (fun η₁ ↦ vXiEta q ξ η₁) volume ξ R := by
  have hq_line : IntervalIntegrable (fun η₁ ↦ qCLM q ((η₁ - ξ) / 2)) volume ξ R := by
    have h := intervalIntegrable_qCLM_half_add hq (τ := -(ξ / 2)) (a := ξ) (b := R)
      (by linarith) (by linarith)
    have hfn : (fun η₁ : ℝ ↦ qCLM q (η₁ / 2 + -(ξ / 2))) =
        fun η₁ ↦ qCLM q ((η₁ - ξ) / 2) := by ext η₁; ring_nf
    rwa [hfn] at h
  have hv_cont : ContinuousOn (fun η₁ ↦ vOp q ξ η₁) (Icc ξ R) :=
    (continuousOn_vOp hq R).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hη₁ ↦ ⟨hξ, hη₁.1, hη₁.2⟩
  exact (intervalIntegrable_comp_opMat hξR hq_line hv_cont).smul (-(1 / 4 : ℂ))

/-- Mixed partial derivative $\partial_\xi \tilde v_\eta(\xi, \eta) = v_{\xi\eta}(\xi, \eta)$
for fixed $\eta > 0$ and almost every $\xi \in (0, \eta)$. -/
theorem ae_hasDerivAt_vtEta_xi {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ξ ∂volume.restrict (Ioo (0 : ℝ) η),
      HasDerivAt (fun x ↦ vtEta q x η) (vXiEta q ξ η) ξ := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(intervalIntegrable_vXiEta_left hq hη.le).ae_hasDerivAt_integral] with ξ hξ hmem
  have hmem_u : ξ ∈ uIcc 0 η := by rw [uIcc_of_le hη.le]; exact Ioo_subset_Icc_self hmem
  exact (hξ hmem_u 0 left_mem_uIcc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ vtEta_eq_integral_vXiEta q x η)

/-- Mixed partial derivative $\partial_\xi v_\eta(\xi, \eta) = v_{\xi\eta}(\xi, \eta)$ for fixed
$\eta > 0$ and almost every $\xi \in (0, \eta)$. -/
theorem ae_hasDerivAt_vEta_xi {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ξ ∂volume.restrict (Ioo (0 : ℝ) η),
      HasDerivAt (fun x ↦ vEta q x η) (vXiEta q ξ η) ξ := by
  filter_upwards [ae_hasDerivAt_vtEta_xi hq hη] with ξ hξ
  simpa only [vEta_def] using hξ.const_add ((-(1 / 4 : ℂ)) • qCLM q (η / 2))

/-- Mixed partial derivative $\partial_\eta \tilde v_\xi(\xi, \eta) = v_{\xi\eta}(\xi, \eta)$
for fixed $\xi \ge 0$ and almost every $\eta > \xi$. -/
theorem ae_hasDerivAt_vtXi_eta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∀ᵐ η ∂volume.restrict (Ioi ξ),
      HasDerivAt (fun y ↦ vtXi q ξ y) (vXiEta q ξ η) η := by
  have h_each : ∀ k : ℕ, ∀ᵐ η ∂volume, η ∈ Ioo ξ (ξ + (k + 1 : ℕ)) →
      HasDerivAt (fun y ↦ vtXi q ξ y) (vXiEta q ξ η) η := by
    intro k
    have hle : ξ ≤ ξ + (k + 1 : ℕ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    filter_upwards [(intervalIntegrable_vXiEta_right hq hξ hle).ae_hasDerivAt_integral] with
      η hη hmem
    have hmem_u : η ∈ uIcc ξ (ξ + (k + 1 : ℕ)) := by
      rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self hmem
    refine ((hη hmem_u ξ left_mem_uIcc).const_add (vtXi q ξ ξ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← vtXi_sub_diag_eq_integral_vXiEta q ξ y]; abel
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr h_each] with η hη hmem
  obtain ⟨k, hk⟩ := exists_nat_gt (η - ξ)
  exact hη k ⟨hmem, by push_cast; linarith⟩

/-- Mixed partial derivative $\partial_\eta v_\xi(\xi, \eta) = v_{\xi\eta}(\xi, \eta)$ for fixed
$\xi \ge 0$ and almost every $\eta > \xi$. -/
theorem ae_hasDerivAt_vXi_eta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∀ᵐ η ∂volume.restrict (Ioi ξ),
      HasDerivAt (fun y ↦ vXi q ξ y) (vXiEta q ξ η) η := by
  filter_upwards [ae_hasDerivAt_vtXi_eta hq hξ] with η hη
  simpa only [vXi_def] using hη.const_add ((1 / 4 : ℂ) • qCLM q (ξ / 2))

/-! ### 4. Diagonal Derivatives and FTC Identities Along $\eta - \xi = 2\tau$ -/

/-- Directional derivative of $\xi \mapsto \tilde v(\xi, \xi + 2\tau)$ along a line of constant
$\eta - \xi = 2\tau$ for $\tau \ge 0$ and $\xi > 0$. -/
theorem hasDerivAt_vtOp_diag_xi {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ ξ : ℝ} (hτ : 0 ≤ τ) (hξ : 0 < ξ) :
    HasDerivAt (fun x ↦ vtOp q x (x + 2 * τ))
      (vtXi q ξ (ξ + 2 * τ) + vtEta q ξ (ξ + 2 * τ)) ξ := by
  simpa only [one_smul] using
    hasDerivAt_vtOp_comp hq (R := ξ + 1 + 2 * τ) ⟨hξ, lt_add_one ξ⟩
      (hasDerivAt_id' ξ) ((hasDerivAt_id' ξ).add_const (2 * τ))
      fun _ hx ↦ ⟨hx.1.le, by linarith, by linarith [hx.2]⟩

/-- Exact FTC identity for $\tilde v(\xi, \xi + 2\tau)$ along a line of constant
$\eta - \xi = 2\tau$. -/
theorem vtOp_diag_xi_eq_integral {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ ξ : ℝ} (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) :
    vtOp q ξ (ξ + 2 * τ) =
      ∫ ξ₁ in (0 : ℝ)..ξ, (vtXi q ξ₁ (ξ₁ + 2 * τ) + vtEta q ξ₁ (ξ₁ + 2 * τ)) := by
  have hmaps : MapsTo (fun x : ℝ ↦ (x, x + 2 * τ)) (Icc 0 ξ) (charTri (ξ + 2 * τ)) :=
    fun _ hx ↦ ⟨hx.1, by linarith, by linarith [hx.2]⟩
  have hγ : ContinuousOn (fun x : ℝ ↦ (x, x + 2 * τ)) (Icc 0 ξ) :=
    continuousOn_id.prodMk (continuousOn_id.add continuousOn_const)
  have hftc := integral_eq_sub_of_hasDerivAt_opMat hξ
    ((continuousOn_vtOp hq (ξ + 2 * τ)).comp hγ hmaps)
    (fun _ hx ↦ hasDerivAt_vtOp_diag_xi hq hτ hx.1)
    ((((continuousOn_vtXi hq (ξ + 2 * τ)).comp hγ hmaps).add
      ((continuousOn_vtEta hq (ξ + 2 * τ)).comp hγ hmaps)).intervalIntegrable_of_Icc hξ)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, vtOp_zero_left, sub_zero] using
    hftc.symm

/-- Exact FTC identity for $\tilde v(\eta - 2\tau, \eta)$ along a line of constant
$\eta - \xi = 2\tau$. -/
theorem vtOp_diag_eta_eq_integral {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ η : ℝ} (hτ : 0 ≤ τ) (hτη : 2 * τ ≤ η) :
    vtOp q (η - 2 * τ) η =
      ∫ η₁ in (2 * τ)..η, (vtXi q (η₁ - 2 * τ) η₁ + vtEta q (η₁ - 2 * τ) η₁) := by
  have h := vtOp_diag_xi_eq_integral hq hτ (by linarith : 0 ≤ η - 2 * τ)
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun ξ₁ ↦ vtXi q ξ₁ (ξ₁ + 2 * τ) + vtEta q ξ₁ (ξ₁ + 2 * τ)) (a := 2 * τ) (b := η) (2 * τ)
  rw [sub_self] at hsub
  rw [sub_add_cancel] at h
  rw [h, ← hsub]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [sub_add_cancel]

/-- Explicit expansion of $\tilde v_\xi + \tilde v_\eta$ along $(\xi, \xi + 2\tau)$. -/
theorem vtXi_add_vtEta_diag_xi {n : ℕ} (q : ℝ → Mat n) (τ ξ : ℝ) :
    vtXi q ξ (ξ + 2 * τ) + vtEta q ξ (ξ + 2 * τ) =
      (1 / 2 : ℂ) •
        ((∫ σ in (0 : ℝ)..(ξ / 2), (qCLM q σ).comp (vOp q (ξ - 2 * σ) ξ)) -
         (∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q ξ (ξ + 2 * σ))) -
         (∫ σ in τ..(τ + ξ / 2),
           (qCLM q σ).comp (vOp q (ξ + 2 * τ - 2 * σ) (ξ + 2 * τ)))) := by
  have h1 : (ξ + 2 * τ - ξ) / 2 = τ := by ring
  have h2 : (ξ + 2 * τ) / 2 = τ + ξ / 2 := by ring
  rw [vtXi_def, vtEta_def, h1, h2, smul_sub, smul_sub]
  simp only [neg_smul]; abel

/-- Explicit expansion of $v_\xi + v_\eta$ along $(\xi, \xi + 2\tau)$. -/
theorem vXi_add_vEta_diag_xi {n : ℕ} (q : ℝ → Mat n) (τ ξ : ℝ) :
    vXi q ξ (ξ + 2 * τ) + vEta q ξ (ξ + 2 * τ) =
      (1 / 4 : ℂ) • (qCLM q (ξ / 2) - qCLM q (ξ / 2 + τ)) +
      (1 / 2 : ℂ) •
        ((∫ σ in (0 : ℝ)..(ξ / 2), (qCLM q σ).comp (vOp q (ξ - 2 * σ) ξ)) -
         (∫ σ in (0 : ℝ)..τ, (qCLM q σ).comp (vOp q ξ (ξ + 2 * σ))) -
         (∫ σ in τ..(τ + ξ / 2),
           (qCLM q σ).comp (vOp q (ξ + 2 * τ - 2 * σ) (ξ + 2 * τ)))) := by
  have h1 : (ξ + 2 * τ) / 2 = ξ / 2 + τ := by ring
  rw [vXi_def, vEta_def, h1, ← vtXi_add_vtEta_diag_xi, smul_sub]
  simp only [neg_smul]; abel

/-- Explicit expansion of $v_\xi + v_\eta$ along $(\eta - 2\tau, \eta)$. -/
theorem vXi_add_vEta_diag_eta {n : ℕ} (q : ℝ → Mat n) (τ η : ℝ) :
    vXi q (η - 2 * τ) η + vEta q (η - 2 * τ) η =
      (1 / 4 : ℂ) • (qCLM q (η / 2 - τ) - qCLM q (η / 2)) +
      (1 / 2 : ℂ) •
        ((∫ σ in (0 : ℝ)..(η / 2 - τ),
            (qCLM q σ).comp (vOp q (η - 2 * τ - 2 * σ) (η - 2 * τ))) -
         (∫ σ in (0 : ℝ)..τ,
            (qCLM q σ).comp (vOp q (η - 2 * τ) (η - 2 * τ + 2 * σ))) -
         (∫ σ in τ..(η / 2), (qCLM q σ).comp (vOp q (η - 2 * σ) η))) := by
  have h1 : η - 2 * τ + 2 * τ = η := by ring
  have h2 : (η - 2 * τ) / 2 = η / 2 - τ := by ring
  simpa only [h1, h2, sub_add_cancel, add_sub_cancel] using vXi_add_vEta_diag_xi q τ (η - 2 * τ)

/-- Exact FTC identity for $v_0(\xi, \xi + 2\tau) - v_0(0, 2\tau)$ along $\eta - \xi = 2\tau$. -/
theorem vZeroOp_diag_xi_sub_zero {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ ξ : ℝ} (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) :
    vZeroOp q ξ (ξ + 2 * τ) - vZeroOp q 0 (2 * τ) =
      ∫ ξ₁ in (0 : ℝ)..ξ, (1 / 4 : ℂ) • (qCLM q (ξ₁ / 2) - qCLM q (ξ₁ / 2 + τ)) := by
  have hη : (ξ + 2 * τ) / 2 = ξ / 2 + τ := by ring
  have h2τ : 2 * τ / 2 = τ := by ring
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable le_rfl (by linarith : 0 ≤ ξ / 2))
    (hq.intervalIntegrable (by linarith : 0 ≤ ξ / 2) (by linarith : 0 ≤ ξ / 2 + τ))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable le_rfl hτ) (hq.intervalIntegrable hτ (by linarith : 0 ≤ ξ / 2 + τ))
  have hdiff : (∫ s in (ξ / 2)..(ξ / 2 + τ), qCLM q s) - (∫ s in (0 : ℝ)..τ, qCLM q s) =
      (∫ s in τ..(ξ / 2 + τ), qCLM q s) - (∫ s in (0 : ℝ)..(ξ / 2), qCLM q s) :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hadd1.trans hadd2.symm, add_comm])
  have hlhs : vZeroOp q ξ (ξ + 2 * τ) - vZeroOp q 0 (2 * τ) =
      (1 / 2 : ℂ) • (∫ s in (0 : ℝ)..(ξ / 2), qCLM q s) -
        (1 / 2 : ℂ) • (∫ s in τ..(ξ / 2 + τ), qCLM q s) := by
    rw [vZeroOp_def, vZeroOp_zero_left, hη, h2τ, ← smul_sub, hdiff, smul_sub]
    simp only [neg_smul]; abel
  have hi1 := intervalIntegrable_qCLM_half hq le_rfl hξ
  have hi2 := intervalIntegrable_qCLM_half_add hq (τ := τ) (a := 0) (b := ξ)
    (by linarith) (by linarith)
  have hc1 : ∫ ξ₁ in (0 : ℝ)..ξ, qCLM q (ξ₁ / 2) = (2 : ℝ) • ∫ s in (0 : ℝ)..(ξ / 2), qCLM q s := by
    simpa only [zero_div] using intervalIntegral.integral_comp_div (f := qCLM q) (a := (0 : ℝ))
      (b := ξ) two_ne_zero
  have hc2 : ∫ ξ₁ in (0 : ℝ)..ξ, qCLM q (ξ₁ / 2 + τ) =
      (2 : ℝ) • ∫ s in τ..(ξ / 2 + τ), qCLM q s := by
    simpa only [zero_div, zero_add] using intervalIntegral.integral_comp_div_add (f := qCLM q)
      (a := (0 : ℝ)) (b := ξ) two_ne_zero τ
  rw [hlhs, intervalIntegral.integral_smul, intervalIntegral.integral_sub hi1 hi2,
    hc1, hc2, smul_sub, ← algebraMap_smul ℂ (2 : ℝ), ← algebraMap_smul ℂ (2 : ℝ),
    smul_smul, smul_smul]
  norm_num

/-- Exact FTC identity for $v(\xi, \xi + 2\tau) - v(0, 2\tau)$ along a line of constant
$\eta - \xi = 2\tau$. -/
theorem vOp_diag_xi_sub_zero {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ ξ : ℝ} (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) :
    vOp q ξ (ξ + 2 * τ) - vOp q 0 (2 * τ) =
      ∫ ξ₁ in (0 : ℝ)..ξ, (vXi q ξ₁ (ξ₁ + 2 * τ) + vEta q ξ₁ (ξ₁ + 2 * τ)) := by
  have hi1 : IntervalIntegrable (fun ξ₁ ↦ (1 / 4 : ℂ) • (qCLM q (ξ₁ / 2) - qCLM q (ξ₁ / 2 + τ)))
      volume 0 ξ :=
    ((intervalIntegrable_qCLM_half hq le_rfl hξ).sub
      (intervalIntegrable_qCLM_half_add hq (τ := τ) (by linarith) (by linarith))).smul (1 / 4 : ℂ)
  have hmaps : MapsTo (fun x : ℝ ↦ (x, x + 2 * τ)) (Icc 0 ξ) (charTri (ξ + 2 * τ)) :=
    fun _ hx ↦ ⟨hx.1, by linarith, by linarith [hx.2]⟩
  have hγ : ContinuousOn (fun x : ℝ ↦ (x, x + 2 * τ)) (Icc 0 ξ) :=
    continuousOn_id.prodMk (continuousOn_id.add continuousOn_const)
  have hi2 : IntervalIntegrable
      (fun ξ₁ ↦ vtXi q ξ₁ (ξ₁ + 2 * τ) + vtEta q ξ₁ (ξ₁ + 2 * τ)) volume 0 ξ :=
    (((continuousOn_vtXi hq (ξ + 2 * τ)).comp hγ hmaps).add
      ((continuousOn_vtEta hq (ξ + 2 * τ)).comp hγ hmaps)).intervalIntegrable_of_Icc hξ
  rw [vOp_eq_vZeroOp_add_vtOp hq hξ (by linarith), vOp_zero_left hq (by linarith),
    add_sub_right_comm, vZeroOp_diag_xi_sub_zero hq hτ hξ, vtOp_diag_xi_eq_integral hq hτ hξ,
    ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun ξ₁ _ ↦ ?_
  have h1 : (ξ₁ + 2 * τ) / 2 = ξ₁ / 2 + τ := by ring
  rw [vXi_def, vEta_def, h1, smul_sub]
  simp only [neg_smul]; abel

/-- Exact FTC identity for $v(\eta - 2\tau, \eta) - v(0, 2\tau)$ along a line of constant
$\eta - \xi = 2\tau$. -/
theorem vOp_diag_eta_sub_diag {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {τ η : ℝ} (hτ : 0 ≤ τ) (hτη : 2 * τ ≤ η) :
    vOp q (η - 2 * τ) η - vOp q 0 (2 * τ) =
      ∫ η₁ in (2 * τ)..η, (vXi q (η₁ - 2 * τ) η₁ + vEta q (η₁ - 2 * τ) η₁) := by
  have h := vOp_diag_xi_sub_zero hq hτ (by linarith : 0 ≤ η - 2 * τ)
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun ξ₁ ↦ vXi q ξ₁ (ξ₁ + 2 * τ) + vEta q ξ₁ (ξ₁ + 2 * τ)) (a := 2 * τ) (b := η) (2 * τ)
  rw [sub_self] at hsub
  rw [sub_add_cancel] at h
  rw [h, ← hsub]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [sub_add_cancel]

/-! ### 5. Physical-Coordinate First Partial Derivatives $\tilde w_t$ and $\tilde w_x$ -/

/-- Time partial derivative $\tilde w_t(x, t) = \tilde v_\xi(t - x, t + x) +
\tilde v_\eta(t - x, t + x)$ in physical coordinates. -/
def wtT {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  vtXi q (t - x) (t + x) + vtEta q (t - x) (t + x)

theorem wtT_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wtT q x t = vtXi q (t - x) (t + x) + vtEta q (t - x) (t + x) := rfl

/-- Spatial partial derivative $\tilde w_x(x, t) = -\tilde v_\xi(t - x, t + x) +
\tilde v_\eta(t - x, t + x)$ in physical coordinates. -/
def wtX {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  -vtXi q (t - x) (t + x) + vtEta q (t - x) (t + x)

theorem wtX_def {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) :
    wtX q x t = -vtXi q (t - x) (t + x) + vtEta q (t - x) (t + x) := rfl

/-- On the boundary $x = 0$, $\tilde w_t(0, t) = 0$. -/
@[simp]
theorem wtT_zero_left {n : ℕ} (q : ℝ → Mat n) (t : ℝ) : wtT q 0 t = 0 := by
  simpa only [wtT_def, sub_zero, add_zero] using vtXi_diag_add_vtEta_diag q t

/-- On the diagonal $x = t$, $\tilde w_t(x, x) + \tilde w_x(x, x) = 0$. -/
theorem wtT_diag_add_wtX_diag {n : ℕ} (q : ℝ → Mat n) (x : ℝ) :
    wtT q x x + wtX q x x = 0 := by
  rw [wtT_def, wtX_def, sub_self, vtEta_zero_left, add_zero, add_zero, add_neg_cancel]

/-- Joint continuity of $\tilde w_t$ on the space-time triangle `spacetimeTri T`. -/
theorem continuousOn_wtT {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (T : ℝ) :
    ContinuousOn (Function.uncurry (wtT q)) (spacetimeTri T) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1)) (spacetimeTri T) :=
    ((continuous_snd.sub continuous_fst).prodMk (continuous_snd.add continuous_fst)).continuousOn
  exact (((continuousOn_vtXi hq (2 * T)).comp hmap (spacetimeTri_mapsTo_charTri T)).add
    ((continuousOn_vtEta hq (2 * T)).comp hmap (spacetimeTri_mapsTo_charTri T))).congr
    fun _ _ ↦ rfl

/-- Joint continuity of $\tilde w_x$ on the space-time triangle `spacetimeTri T`. -/
theorem continuousOn_wtX {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) (T : ℝ) :
    ContinuousOn (Function.uncurry (wtX q)) (spacetimeTri T) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1, p.2 + p.1)) (spacetimeTri T) :=
    ((continuous_snd.sub continuous_fst).prodMk (continuous_snd.add continuous_fst)).continuousOn
  exact (((continuousOn_vtXi hq (2 * T)).comp hmap (spacetimeTri_mapsTo_charTri T)).neg.add
    ((continuousOn_vtEta hq (2 * T)).comp hmap (spacetimeTri_mapsTo_charTri T))).congr
    fun _ _ ↦ rfl

/-- Classical $t$-derivative of $\tilde w(x, t)$ for $0 \le x < t$. -/
theorem hasDerivAt_wtOp_t {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x < t) :
    HasDerivAt (fun s ↦ wtOp q x s) (wtT q x t) t := by
  simpa only [one_smul, ← wtOp_def, ← wtT_def] using
    hasDerivAt_vtOp_comp hq (R := 2 * (t + 1)) ⟨hxt, lt_add_one t⟩
      ((hasDerivAt_id' t).sub_const x) ((hasDerivAt_id' t).add_const x)
      fun _ hs ↦ ⟨by linarith [hs.1], by linarith, by linarith [hs.2]⟩

/-- Classical $x$-derivative of $\tilde w(x, t)$ for $0 < x < t$. -/
theorem hasDerivAt_wtOp_x {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    HasDerivAt (fun y ↦ wtOp q y t) (wtX q x t) x := by
  simpa only [neg_smul, one_smul, ← wtOp_def, ← wtX_def] using
    hasDerivAt_vtOp_comp hq (R := 2 * t) ⟨hx, hxt⟩
      ((hasDerivAt_id' x).const_sub t) ((hasDerivAt_id' x).const_add t)
      fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1], by linarith [hy.2]⟩

/-- Exact FTC identity $\tilde w(x, t) = \int_x^t \tilde w_t(x, s)\,ds$ for $0 \le x \le t$. -/
theorem wtOp_eq_integral_wtT {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    wtOp q x t = ∫ s in x..t, wtT q x s := by
  have hmaps : MapsTo (fun s : ℝ ↦ (x, s)) (Icc x t) (spacetimeTri t) :=
    fun _ hs ↦ ⟨hx, hs.1, hs.2⟩
  have hftc := integral_eq_sub_of_hasDerivAt_opMat hxt
    ((continuousOn_wtOp hq t).comp (continuousOn_const.prodMk continuousOn_id) hmaps)
    (fun _ hs ↦ hasDerivAt_wtOp_t hq hx hs.1)
    (((continuousOn_wtT hq t).comp (continuousOn_const.prodMk continuousOn_id)
      hmaps).intervalIntegrable_of_Icc hxt)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq, wtOp_diag, sub_zero] using
    hftc.symm

/-- Exact FTC identity $\tilde w(x, t) = \int_0^x \tilde w_x(y, t)\,dy$ for $0 \le x \le t$. -/
theorem wtOp_eq_integral_wtX {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    wtOp q x t = ∫ y in (0 : ℝ)..x, wtX q y t := by
  have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Icc 0 x) (spacetimeTri t) :=
    fun _ hy ↦ ⟨hy.1, hy.2.trans hxt, le_rfl⟩
  have hftc := integral_eq_sub_of_hasDerivAt_opMat hx
    ((continuousOn_wtOp hq t).comp (continuousOn_id.prodMk continuousOn_const) hmaps)
    (fun _ hy ↦ hasDerivAt_wtOp_x hq hy.1 (hy.2.trans_le hxt))
    (((continuousOn_wtX hq t).comp (continuousOn_id.prodMk continuousOn_const)
      hmaps).intervalIntegrable_of_Icc hx)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq, wtOp_zero_left, sub_zero] using
    hftc.symm

/-- Exact FTC identity $\tilde w(x, t) = -\int_x^t \tilde w_x(y, t)\,dy$ for $0 \le x \le t$. -/
theorem wtOp_eq_neg_integral_wtX {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    wtOp q x t = -∫ y in x..t, wtX q y t := by
  have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Icc x t) (spacetimeTri t) :=
    fun _ hy ↦ ⟨hx.trans hy.1, hy.2, le_rfl⟩
  have hftc := integral_eq_sub_of_hasDerivAt_opMat hxt
    ((continuousOn_wtOp hq t).comp (continuousOn_id.prodMk continuousOn_const) hmaps)
    (fun _ hy ↦ hasDerivAt_wtOp_x hq (hx.trans_lt hy.1) hy.2)
    (((continuousOn_wtX hq t).comp (continuousOn_id.prodMk continuousOn_const)
      hmaps).intervalIntegrable_of_Icc hxt)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq, wtOp_diag, zero_sub,
    neg_neg] using congrArg Neg.neg hftc.symm

end Papers.arxiv_2503_09397
