module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.Defs

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Measure-Valued Euler–Lagrange Equivalence

Riesz–Markov–Kakutani measure representation of weak equilibrium inverse deformations
$h \in \mathcal{K} \subset H^2(0, \lambda)$ for the higher-gradient brittle fracture functional
$E^*_\varepsilon[\lambda, h]$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_04479.exists_goodSet_unit_bump`: smooth unit-integral bump compactly
  supported inside $(0, \lambda) \cap \mathcal{G}_h$.
* `Papers.arxiv_2512_04479.isEquilibrium_iff_exists_measureEquilibrium`: $h \in \mathcal{K}$
  solves the variational inequality `IsEquilibrium` if and only if there exists a finite regular
  Borel measure $\mu$ supported in $\mathcal{B}_h$ satisfying `IsMeasureEquilibrium`.
* `Papers.arxiv_2512_04479.homogeneousBar_isMeasureEquilibrium`,
  `Papers.arxiv_2512_04479.homogeneousBar_isEquilibrium`: the homogeneous bar
  $h(y) = y / \lambda$ with $\mu = 0$ solves both equilibrium formulations.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 2.2, Proposition 2.1 (`\label{propEL}`, `\eqref{EL}`):
    `isEquilibrium_iff_exists_measureEquilibrium`, `homogeneousBar_isMeasureEquilibrium`,
    `homogeneousBar_isEquilibrium`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Polynomial Topology

namespace Papers.arxiv_2512_04479

/-! ### 1. Riesz–Markov–Kakutani Measure Euler–Lagrange Equivalence -/

section MeasureEquilibrium

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooMeasureEq : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Every admissible deformation `h ∈ admissibleSet hlam` admits a smooth nonnegative bump `χ₀`
compactly supported inside `(0, lam) ∩ goodSet hlam h` with unit integral on `[0, lam]`. -/
theorem exists_goodSet_unit_bump (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) :
    ∃ χ₀ : ℝ → ℝ, ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧ (∀ y, 0 ≤ χ₀ y) ∧
      tsupport χ₀ ⊆ Ioo 0 lam ∧ tsupport χ₀ ⊆ goodSet hlam h ∧
      ∫ y in (0 : ℝ)..lam, χ₀ y = 1 := by
  obtain ⟨y₀, hy₀⟩ := goodSet_nonempty_of_mem_admissibleSet hlam hh
  obtain ⟨hy₀Icc, hy₀ne⟩ := (mem_goodSet_iff hlam h y₀).1 hy₀
  have hopen : IsOpen {y : ℝ | invDefStrain hlam h y ≠ 0} :=
    isOpen_ne.preimage (continuous_invDefStrain hlam h)
  have hcl : y₀ ∈ closure (Ioo 0 lam) := by rwa [closure_Ioo hlam.ne]
  obtain ⟨y₁, hy₁ne, hy₁Ioo⟩ :=
    mem_closure_iff.1 hcl {y | invDefStrain hlam h y ≠ 0} hopen hy₀ne
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_Ioo.inter hopen) y₁ ⟨hy₁Ioo, hy₁ne⟩
  let a₀ := y₁ - r / 2
  let b₀ := y₁ + r / 2
  have hab : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
  have hsub : Ioo a₀ b₀ ⊆ Ioo 0 lam ∩ goodSet hlam h := fun y hy ↦ by
    have hmem : y ∈ Metric.ball y₁ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [a₀] at hy; linarith [hy.1], by dsimp [b₀] at hy; linarith [hy.2]⟩
    obtain ⟨hyIoo, hyne⟩ := hball hmem
    exact ⟨hyIoo, (mem_goodSet_iff hlam h y).2 ⟨Ioo_subset_Icc_self hyIoo, hyne⟩⟩
  let raw := TauCeti.smoothSubintervalBump a₀ b₀
  have hraw_tsupp : tsupport raw ⊆ Ioo a₀ b₀ :=
    TauCeti.tsupport_smoothSubintervalBump_subset_Ioo hab
  have hraw_pos : 0 < ∫ y in (0 : ℝ)..lam, raw y := by
    refine intervalIntegral.integral_pos hlam
      (TauCeti.contDiff_smoothSubintervalBump a₀ b₀ (n := 0)).continuous.continuousOn
      (fun y _ ↦ TauCeti.smoothSubintervalBump_nonneg a₀ b₀ y)
      ⟨(a₀ + b₀) / 2, Ioo_subset_Icc_self (hsub ⟨by linarith, by linarith⟩).1, ?_⟩
    simp [raw]
  let c := (∫ y in (0 : ℝ)..lam, raw y)⁻¹
  have hc_pos : 0 < c := inv_pos.2 hraw_pos
  let χ₀ : ℝ → ℝ := fun y ↦ c * raw y
  have hsupp_eq : Function.support χ₀ = Function.support raw := by
    ext x; simp [χ₀, hc_pos.ne']
  have htsupp_eq : tsupport χ₀ = tsupport raw := congrArg closure hsupp_eq
  have hχ_comp : HasCompactSupport χ₀ :=
    HasCompactSupport.of_support_subset_isCompact
      (TauCeti.hasCompactSupport_smoothSubintervalBump a₀ b₀).isCompact
      (hsupp_eq ▸ subset_tsupport raw)
  refine ⟨χ₀, contDiff_const.mul (TauCeti.contDiff_smoothSubintervalBump a₀ b₀), hχ_comp,
    fun y ↦ mul_nonneg hc_pos.le (TauCeti.smoothSubintervalBump_nonneg a₀ b₀ y),
    htsupp_eq.symm ▸ (hraw_tsupp.trans fun y hy ↦ (hsub hy).1),
    htsupp_eq.symm ▸ (hraw_tsupp.trans fun y hy ↦ (hsub hy).2), ?_⟩
  dsimp [χ₀, c]
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hraw_pos.ne']

/-- Primitive construction lifting `w ∈ H¹(0, lam)` to `ψ ∈ testSubmodule hlam` with strain
`w(y) - (∫_0^lam w) χ₀(y)`. -/
private lemma exists_lift_w1p_to_testSubmodule (hlam : 0 < lam) {χ₀ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ₀) (hχ_int : ∫ y in (0 : ℝ)..lam, χ₀ y = 1)
    (w : TauCeti.W1p volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2) :
    ∃ ψ : BarH2 lam, ψ ∈ testSubmodule hlam ∧
      (∀ y ∈ Icc 0 lam, invDefVal hlam ψ y =
        ∫ s in (0 : ℝ)..y,
          (TauCeti.W1p.intervalRepresentativeL hlam w (projIcc 0 lam hlam.le s) -
            (∫ t in (0 : ℝ)..lam,
              TauCeti.W1p.intervalRepresentativeL hlam w (projIcc 0 lam hlam.le t)) * χ₀ s)) ∧
      (∀ y ∈ Icc 0 lam, invDefStrain hlam ψ y =
        TauCeti.W1p.intervalRepresentativeL hlam w (projIcc 0 lam hlam.le y) -
          (∫ t in (0 : ℝ)..lam,
            TauCeti.W1p.intervalRepresentativeL hlam w (projIcc 0 lam hlam.le t)) * χ₀ y) := by
  let wRep : ℝ → ℝ := fun y ↦ TauCeti.W1p.intervalRepresentativeL hlam w (projIcc 0 lam hlam.le y)
  have hwRep_cont : Continuous wRep :=
    (TauCeti.W1p.intervalRepresentativeL hlam w).continuous.comp continuous_projIcc
  let cw : ℝ := ∫ t in (0 : ℝ)..lam, wRep t
  let w₀ : ℝ → ℝ := fun y ↦ wRep y - cw * χ₀ y
  have hw₀_cont : Continuous w₀ := hwRep_cont.sub (continuous_const.mul hχ_smooth.continuous)
  let u₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, w₀ s
  have hu₀_cont : Continuous u₀ :=
    continuous_iff_continuousAt.mpr fun y ↦
      (intervalIntegral.integral_hasDerivAt_right (hw₀_cont.intervalIntegrable 0 y)
        (hw₀_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hw₀_cont.continuousAt).continuousAt
  let w₀' : ℝ → ℝ := fun y ↦ TauCeti.W1p.gradient w y - cw * deriv χ₀ y
  have hχ_c1 : ContDiff ℝ 1 χ₀ := hχ_smooth.of_le (by simp)
  have hdχ_cont : Continuous (deriv χ₀) := hχ_c1.continuous_deriv le_rfl
  have hu_lp : MemLp u₀ 2 (volume.restrict (Ioo 0 lam)) :=
    hu₀_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hw₀_lp : MemLp w₀ 2 (volume.restrict (Ioo 0 lam)) :=
    hw₀_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hw₀'_lp : MemLp w₀' 2 (volume.restrict (Ioo 0 lam)) :=
    (Lp.memLp (TauCeti.W1p.gradient w)).sub
      ((continuous_const.mul hdχ_cont).continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ u₀ w₀ 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      (hw₀_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hd_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ wRep
      (TauCeti.W1p.gradient w) 1 := by
    have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
        (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (1 : ℝ)
    exact hw.congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam w)
  have hd_χ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (fun y ↦ cw * χ₀ y) (fun y ↦ cw * deriv χ₀ y) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuous_const.mul hχ_smooth.continuous).continuousOn.locallyIntegrableOn
        measurableSet_Ioo)
      ((continuous_const.mul hdχ_cont).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      fun x _ ↦ ?_
    have hdiff := (hχ_c1.differentiable one_ne_zero x).hasDerivAt.const_mul cw
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ w₀ w₀' 1 :=
    hd_w.sub hd_χ
  obtain ⟨ψ, hval_ae, hgrad_ae, -⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hu_lp hw₀_lp hw₀'_lp hd₁ hd₂
  have hval_lo : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 ψ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] u₀ := by rwa [TauCeti.Wkp.value_lowerOrder_one]
  have hval_eq : ∀ y ∈ Icc 0 lam, invDefVal hlam ψ y = u₀ y := fun y hy ↦ by
    rw [invDefVal_of_mem_Icc hlam ψ hy]
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hlam
      (TauCeti.Wkp.lowerOrder 1 ψ) hu₀_cont.continuousOn hval_lo hy
  have hgrad_rep : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 lam 2 ψ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] w₀ := by
    rwa [TauCeti.Wkp.value_derivW1pL]
  have hstrain_eq : ∀ y ∈ Icc 0 lam, invDefStrain hlam ψ y = w₀ y := fun y hy ↦ by
    rw [invDefStrain_of_mem_Icc hlam ψ hy, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hlam
      (TauCeti.Wkp.derivW1pL 0 lam 2 ψ) hw₀_cont.continuousOn hgrad_rep hy
  have hψ_mem : ψ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff, hval_eq 0 (left_mem_Icc.2 hlam.le),
      hval_eq lam (right_mem_Icc.2 hlam.le)]
    refine ⟨intervalIntegral.integral_same, ?_⟩
    have hsub_int : ∫ s in (0 : ℝ)..lam, (wRep s - cw * χ₀ s) =
        (∫ s in (0 : ℝ)..lam, wRep s) - ∫ s in (0 : ℝ)..lam, cw * χ₀ s :=
      intervalIntegral.integral_sub (hwRep_cont.intervalIntegrable 0 lam)
        ((continuous_const.mul hχ_smooth.continuous).intervalIntegrable 0 lam)
    change ∫ s in (0 : ℝ)..lam, (wRep s - cw * χ₀ s) = 0
    rw [hsub_int, intervalIntegral.integral_const_mul, hχ_int, mul_one, sub_self]
  exact ⟨ψ, hψ_mem, hval_eq, hstrain_eq⟩

/-- Linear lift `H¹(0, lam) →ₗ[ℝ] BarH2 lam` into `testSubmodule hlam`. -/
private def liftW1pLinear (hlam : 0 < lam) {χ₀ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ₀) (hχ_int : ∫ y in (0 : ℝ)..lam, χ₀ y = 1) :
    TauCeti.W1p volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2 →ₗ[ℝ] BarH2 lam where
  toFun w := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int w).choose
  map_add' w₁ w₂ := by
    have h₁ := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int w₁).choose_spec.2.1
    have h₂ := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int w₂).choose_spec.2.1
    have h₁₂ := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int (w₁ + w₂)).choose_spec.2.1
    refine invDefVal_injective hlam fun y hy ↦ ?_
    rw [invDefVal_add, h₁₂ y hy, h₁ y hy, h₂ y hy]
    have hrep : ∀ s, TauCeti.W1p.intervalRepresentativeL hlam (w₁ + w₂) (projIcc 0 lam hlam.le s) =
        TauCeti.W1p.intervalRepresentativeL hlam w₁ (projIcc 0 lam hlam.le s) +
          TauCeti.W1p.intervalRepresentativeL hlam w₂ (projIcc 0 lam hlam.le s) := fun s ↦ by
      rw [map_add, ContinuousMap.add_apply]
    have hc₁ : Continuous fun s ↦
        TauCeti.W1p.intervalRepresentativeL hlam w₁ (projIcc 0 lam hlam.le s) :=
      (TauCeti.W1p.intervalRepresentativeL hlam w₁).continuous.comp continuous_projIcc
    have hc₂ : Continuous fun s ↦
        TauCeti.W1p.intervalRepresentativeL hlam w₂ (projIcc 0 lam hlam.le s) :=
      (TauCeti.W1p.intervalRepresentativeL hlam w₂).continuous.comp continuous_projIcc
    simp only [hrep]
    rw [intervalIntegral.integral_add (hc₁.intervalIntegrable 0 lam)
      (hc₂.intervalIntegrable 0 lam)]
    have ha₁ : Continuous fun s ↦
        TauCeti.W1p.intervalRepresentativeL hlam w₁ (projIcc 0 lam hlam.le s) -
          (∫ t in (0 : ℝ)..lam,
            TauCeti.W1p.intervalRepresentativeL hlam w₁ (projIcc 0 lam hlam.le t)) * χ₀ s :=
      hc₁.sub (continuous_const.mul hχ_smooth.continuous)
    have ha₂ : Continuous fun s ↦
        TauCeti.W1p.intervalRepresentativeL hlam w₂ (projIcc 0 lam hlam.le s) -
          (∫ t in (0 : ℝ)..lam,
            TauCeti.W1p.intervalRepresentativeL hlam w₂ (projIcc 0 lam hlam.le t)) * χ₀ s :=
      hc₂.sub (continuous_const.mul hχ_smooth.continuous)
    rw [← intervalIntegral.integral_add (ha₁.intervalIntegrable 0 y) (ha₂.intervalIntegrable 0 y)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  map_smul' c w := by
    have hw := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int w).choose_spec.2.1
    have hcw := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int (c • w)).choose_spec.2.1
    refine invDefVal_injective hlam fun y hy ↦ ?_
    rw [RingHom.id_apply, invDefVal_smul, hcw y hy, hw y hy]
    have hrep : ∀ s, TauCeti.W1p.intervalRepresentativeL hlam (c • w) (projIcc 0 lam hlam.le s) =
        c * TauCeti.W1p.intervalRepresentativeL hlam w (projIcc 0 lam hlam.le s) := fun s ↦ by
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    simp only [hrep]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring

private lemma denseRange_intervalRepresentativeL (hlam : 0 < lam) :
    DenseRange (TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).toLinearMap := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 lam f ε hε
  have hp_smooth : ContDiff ℝ ∞ (fun y : ℝ ↦ p.eval y) :=
    Polynomial.induction_on' p
      (fun q₁ q₂ h₁ h₂ ↦ by simpa only [Polynomial.eval_add] using h₁.add h₂)
      (fun n a ↦ by
        simp only [Polynomial.eval_monomial]
        fun_prop)
  have hp_cd : ContDiffOn ℝ 1 (fun y : ℝ ↦ p.eval y) (Icc 0 lam) :=
    (hp_smooth.of_le (by simp)).contDiffOn
  obtain ⟨u, hu_val, -⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc hlam hp_cd
  have hrep : TauCeti.W1p.intervalRepresentativeL hlam u = p.toContinuousMapOn (Icc 0 lam) := by
    ext x
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hlam u
      hp_cd.continuousOn hu_val x.2
  refine ⟨u, ?_⟩
  rw [ContinuousLinearMap.coe_coe, hrep, dist_comm, dist_eq_norm]
  exact hp

/-- **Euler–Lagrange measure representation**: `h ∈ BarH2 lam` solves the variational inequality
`IsEquilibrium` if and only if there exists a finite regular Borel measure `μ` supported in
`brokenSet hlam h` satisfying `IsMeasureEquilibrium`. -/
theorem isEquilibrium_iff_exists_measureEquilibrium (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) (h : BarH2 lam) :
    IsEquilibrium ε W_star hlam h ↔ ∃ μ : Measure ℝ, IsMeasureEquilibrium ε W_star hlam h μ := by
  refine ⟨fun heq ↦ ?_, fun ⟨μ, hm⟩ ↦ hm.isEquilibrium⟩
  obtain ⟨hh, heq_var⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  obtain ⟨hh0, hhl, hh_nonneg⟩ := (mem_admissibleSet_iff hlam h).1 hh
  obtain ⟨χ₀, hχ_smooth, -, -, -, hχ_good, hχ_int⟩ := exists_goodSet_unit_bump hlam hh
  have hχ_broken : ∀ y ∈ brokenSet hlam h, χ₀ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h) hy) (hχ_good hm)
  let liftL := liftW1pLinear hlam hχ_smooth hχ_int
  have hlift_mem : ∀ w, liftL w ∈ testSubmodule hlam := fun w ↦
    (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int w).choose_spec.1
  have hlift_strain : ∀ w, ∀ y (hy : y ∈ Icc 0 lam), invDefStrain hlam (liftL w) y =
      TauCeti.W1p.intervalRepresentativeL hlam w ⟨y, hy⟩ -
        (∫ t in (0 : ℝ)..lam,
          TauCeti.W1p.intervalRepresentativeL hlam w (projIcc 0 lam hlam.le t)) * χ₀ y := by
    intro w y hy
    have hs := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int w).choose_spec.2.2 y hy
    simpa only [liftL, liftW1pLinear, LinearMap.coe_mk, AddHom.coe_mk,
      projIcc_of_mem hlam.le hy] using hs
  let Λ₁ : TauCeti.W1p volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2 →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ firstVariation ε W_star hlam h (liftL w)
      map_add' := fun w₁ w₂ ↦ by rw [map_add, firstVariation_add_right ε hWs hlam]
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, map_smul, firstVariation_smul_right]; rfl }
  -- Step 1: Positivity of `Λ₁ w` whenever `w ≥ 0` on `brokenSet hlam h`.
  have hΛ₁_nonneg : ∀ w : TauCeti.W1p volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2,
      (∀ y : Icc 0 lam, (y : ℝ) ∈ brokenSet hlam h →
        0 ≤ TauCeti.W1p.intervalRepresentativeL hlam w y) → 0 ≤ Λ₁ w := by
    intro w hw_pos
    have hstep : ∀ δ > (0 : ℝ), 0 ≤ Λ₁ w + δ * Λ₁ (TauCeti.W1p.const 1) := by
      intro δ hδ
      let wδ := w + δ • TauCeti.W1p.const 1
      let ψδ := liftL wδ
      let φδ := invDefStrain hlam ψδ
      have hφδ_broken : ∀ y ∈ brokenSet hlam h, δ ≤ φδ y := fun y hy ↦ by
        have hyIcc : y ∈ Icc 0 lam := ((mem_brokenSet_iff hlam h y).1 hy).1
        dsimp [φδ, ψδ, wδ]
        rw [hlift_strain _ y hyIcc, hχ_broken y hy, mul_zero, sub_zero, map_add, map_smul,
          TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul, mul_one]
        linarith [hw_pos ⟨y, hyIcc⟩ hy]
      let Kδ : Set ℝ := {y ∈ Icc 0 lam | φδ y ≤ 0}
      have hKδ_compact : IsCompact Kδ :=
        isCompact_Icc.of_isClosed_subset
          (isClosed_Icc.inter (isClosed_le (continuous_invDefStrain hlam ψδ) continuous_const))
          fun _ hy ↦ hy.1
      have hKδ_good : Kδ ⊆ goodSet hlam h := fun y ⟨hyIcc, hφle⟩ ↦ by
        rw [goodSet_def]
        exact ⟨hyIcc, fun hyB ↦ by linarith [hφδ_broken y hyB]⟩
      obtain ⟨α, hα_pos, hα_adm⟩ : ∃ α > (0 : ℝ), h + α • ψδ ∈ admissibleSet hlam := by
        rcases Kδ.eq_empty_or_nonempty with hemp | hne
        · refine ⟨1, zero_lt_one, ?_⟩
          obtain ⟨hψ0, hψl⟩ := (mem_testSubmodule_iff hlam ψδ).1 (hlift_mem wδ)
          rw [mem_admissibleSet_iff]
          refine ⟨by rw [invDefVal_add, invDefVal_smul, hh0, hψ0]; ring,
            by rw [invDefVal_add, invDefVal_smul, hhl, hψl]; ring, fun y hy ↦ ?_⟩
          rw [invDefStrain_add, invDefStrain_smul, one_mul]
          have hgt : 0 < φδ y := by
            by_contra hle
            have hm : y ∈ Kδ := ⟨hy, not_lt.mp hle⟩
            rw [hemp] at hm; exact hm
          linarith [hh_nonneg y hy]
        · obtain ⟨ymin, hymin, hmin⟩ :=
            hKδ_compact.exists_isMinOn hne (continuous_invDefStrain hlam h).continuousOn
          have hm_pos : 0 < invDefStrain hlam h ymin :=
            ((mem_goodSet_iff_pos_of_mem_admissibleSet hlam hh ymin).1 (hKδ_good hymin)).2
          obtain ⟨M, hM⟩ :=
            hKδ_compact.exists_bound_of_continuousOn (continuous_invDefStrain hlam ψδ).continuousOn
          let α := invDefStrain hlam h ymin / (|M| + 1)
          have hden_pos : 0 < |M| + 1 := by positivity
          have hα : 0 < α := div_pos hm_pos hden_pos
          obtain ⟨hψ0, hψl⟩ := (mem_testSubmodule_iff hlam ψδ).1 (hlift_mem wδ)
          refine ⟨α, hα, (mem_admissibleSet_iff hlam _).2
            ⟨by rw [invDefVal_add, invDefVal_smul, hh0, hψ0]; ring,
             by rw [invDefVal_add, invDefVal_smul, hhl, hψl]; ring, fun y hy ↦ ?_⟩⟩
          rw [invDefStrain_add, invDefStrain_smul]
          by_cases hyK : y ∈ Kδ
          · have h1 : invDefStrain hlam h ymin ≤ invDefStrain hlam h y := hmin hyK
            have h2 : |φδ y| ≤ |M| := (Real.norm_eq_abs _ ▸ hM y hyK).trans (le_abs_self M)
            have h3 : -(α * |M|) ≤ α * φδ y := by
              have := neg_abs_le (φδ y)
              nlinarith
            have h4 : α * |M| < invDefStrain hlam h ymin := by
              dsimp [α]
              rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
              nlinarith
            linarith
          · have hgt : 0 < φδ y := not_le.mp fun hle ↦ hyK ⟨hy, hle⟩
            exact add_nonneg (hh_nonneg y hy) (mul_nonneg hα.le hgt.le)
      have hv := heq_var (h + α • ψδ) hα_adm
      rw [add_sub_cancel_left, firstVariation_smul_right] at hv
      have hΛwδ : 0 ≤ Λ₁ wδ := nonneg_of_mul_nonneg_right hv hα_pos
      simpa only [wδ, map_add, map_smul, smul_eq_mul] using hΛwδ
    by_contra hlt
    push Not at hlt
    let C1 := Λ₁ (TauCeti.W1p.const 1)
    rcases le_or_gt C1 0 with hC1 | hC1
    · have := hstep 1 zero_lt_one; linarith
    · have hδ : 0 < (-Λ₁ w) / (2 * C1) := div_pos (neg_pos.2 hlt) (by positivity)
      have h0 := hstep ((-Λ₁ w) / (2 * C1)) hδ
      have hcalc : ((-Λ₁ w) / (2 * C1)) * C1 = -Λ₁ w / 2 := by field_simp [hC1.ne']
      linarith
  -- Step 2: Supremum bound and continuous linear extension to `C(Icc 0 lam, ℝ)`.
  let R := (TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).toLinearMap
  have hΛ₁_bound : ∀ w, ‖Λ₁ w‖ ≤ Λ₁ (TauCeti.W1p.const 1) * ‖R w‖ := by
    intro w
    rw [Real.norm_eq_abs, abs_le]
    have hupper : 0 ≤ Λ₁ (‖R w‖ • TauCeti.W1p.const 1 - w) :=
      hΛ₁_nonneg _ fun y _ ↦ by
        simp only [map_sub, map_smul, TauCeti.W1p.intervalRepresentativeL_const,
          ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply,
          smul_eq_mul, mul_one, sub_nonneg]
        exact (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (R w) y)
    have hlower : 0 ≤ Λ₁ (‖R w‖ • TauCeti.W1p.const 1 + w) :=
      hΛ₁_nonneg _ fun y _ ↦ by
        simp only [map_add, map_smul, TauCeti.W1p.intervalRepresentativeL_const,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply,
          smul_eq_mul, mul_one]
        have hbd : -TauCeti.W1p.intervalRepresentativeL hlam w y ≤ ‖R w‖ :=
          (neg_le_abs _).trans (ContinuousMap.norm_coe_le_norm (R w) y)
        linarith
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at hupper hlower
    exact ⟨by linarith, by linarith⟩
  have hdense : DenseRange R := denseRange_intervalRepresentativeL hlam
  let L : C(Icc 0 lam, ℝ) →L[ℝ] ℝ := Λ₁.extendOfNorm R
  have hL_eq : ∀ w, L (R w) = Λ₁ w :=
    LinearMap.extendOfNorm_eq hdense ⟨Λ₁ (TauCeti.W1p.const 1), hΛ₁_bound⟩
  have hL_broken_nonneg : ∀ g : C(Icc 0 lam, ℝ),
      (∀ x : Icc 0 lam, (x : ℝ) ∈ brokenSet hlam h → 0 ≤ g x) → 0 ≤ L g := by
    intro g hg
    have hδ : ∀ δ > (0 : ℝ), 0 ≤ L g + δ * (3 * ‖L‖ / 2 + 1) := by
      intro δ hδ
      let gδ : C(Icc 0 lam, ℝ) := g + ContinuousMap.const (Icc 0 lam) δ
      obtain ⟨w, hw⟩ := Metric.denseRange_iff.1 hdense gδ (δ / 2) (half_pos hδ)
      have hw_norm : ‖R w - gδ‖ < δ / 2 := by rwa [dist_comm, dist_eq_norm] at hw
      have hw_pos : ∀ x : Icc 0 lam, (x : ℝ) ∈ brokenSet hlam h → 0 ≤ R w x := fun x hx ↦ by
        have hdist : |R w x - gδ x| ≤ ‖R w - gδ‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (R w - gδ) x
        have hlt : |R w x - (g x + δ)| < δ / 2 := hdist.trans_lt hw_norm
        linarith [(abs_lt.1 hlt).1, hg x hx]
      have h0 : 0 ≤ L (R w) := hL_eq w ▸ hΛ₁_nonneg w hw_pos
      have hdiff : |L (R w) - L g| ≤ ‖L‖ * (3 * δ / 2) := by
        calc |L (R w) - L g| = ‖L (R w - g)‖ := by rw [← map_sub, Real.norm_eq_abs]
          _ ≤ ‖L‖ * ‖R w - g‖ := L.le_opNorm _
          _ ≤ ‖L‖ * (3 * δ / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
            have h1 : ‖R w - gδ‖ ≤ δ / 2 := hw_norm.le
            have h2 : ‖gδ - g‖ ≤ δ := by
              dsimp [gδ]; rw [add_sub_cancel_left]
              exact (ContinuousMap.norm_le _ hδ.le).2 fun _ ↦ by simp [abs_of_pos hδ]
            have h3 : R w - g = (R w - gδ) + (gδ - g) := by abel
            rw [h3]
            linarith [norm_add_le (R w - gδ) (gδ - g)]
      have h1 : L (R w) - L g ≤ ‖L‖ * (3 * δ / 2) := (abs_le.1 hdiff).2
      have h2 : L (R w) ≤ L g + δ * (3 * ‖L‖ / 2) := by linarith
      linarith
    by_contra hneg
    push Not at hneg
    let K := 3 * ‖L‖ / 2 + 1
    have hden : 0 < K := by dsimp [K]; positivity
    let δ := (-L g) / (2 * K)
    have hδ_pos : 0 < δ := div_pos (neg_pos.2 hneg) (by positivity)
    have h0 := hδ δ hδ_pos
    have hcalc : δ * K = -L g / 2 := by dsimp [δ]; field_simp [hden.ne']
    dsimp [K] at hcalc
    linarith
  -- Step 3: Apply Riesz–Markov–Kakutani on compact `Icc 0 lam` and push forward to `ℝ`.
  obtain ⟨μ₀, hμ₀_reg, hμ₀_int⟩ := LinearMap.exists_regular_integral_eq L.toLinearMap
    fun g hg ↦ hL_broken_nonneg g fun x _ ↦ hg x
  have _ : Measure.Regular μ₀ := hμ₀_reg
  have _ : IsFiniteMeasure μ₀ := ⟨isCompact_univ.measure_lt_top⟩
  let μ : Measure ℝ := Measure.map Subtype.val μ₀
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μ₀ Subtype.val
  have hμ_reg : μ.Regular := inferInstance
  have hμ_supp : μ.support ⊆ brokenSet hlam h := by
    intro y₀ hy₀
    by_contra hy₀B
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.1 (isClosed_brokenSet hlam h).isOpen_compl y₀ hy₀B
    let b : ContDiffBump y₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
    let g : C(Icc 0 lam, ℝ) := ⟨fun x ↦ b x.1, b.continuous.comp continuous_subtype_val⟩
    have hg_zero_broken : ∀ x : Icc 0 lam, (x : ℝ) ∈ brokenSet hlam h → g x = 0 := fun x hx ↦ by
      change (b : ℝ → ℝ) x.1 = 0
      refine b.zero_of_le_dist ?_
      by_contra hlt
      exact hball (Metric.mem_ball.2 (lt_of_not_ge hlt |>.trans (by dsimp [b]; linarith))) hx
    have hLg0 : L g = 0 := le_antisymm
      (neg_nonneg.mp (by
        rw [← map_neg]
        exact hL_broken_nonneg (-g) fun x hx ↦ by simp [hg_zero_broken x hx]))
      (hL_broken_nonneg g fun x hx ↦ by simp [hg_zero_broken x hx])
    have hint_μ : ∫ y, (b : ℝ → ℝ) y ∂μ = 0 := by
      rw [integral_map continuous_subtype_val.aemeasurable b.continuous.aestronglyMeasurable]
      exact (hμ₀_int g).trans hLg0
    have hball_null : μ (Metric.ball y₀ (r / 4)) = 0 := by
      have hint_b : Integrable (b : ℝ → ℝ) μ :=
        b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      have hae0 : (b : ℝ → ℝ) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun y ↦ b.nonneg' y) hint_b).1 hint_μ
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae0)
      have h1 : (b : ℝ → ℝ) y = 1 :=
        b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [h1]
    exact Measure.subset_compl_support_of_isOpen Metric.isOpen_ball hball_null
      (Metric.mem_ball_self (by linarith)) hy₀
  refine ⟨μ, (isMeasureEquilibrium_def ε W_star hlam h μ).2
    ⟨hh, hμ_fin, hμ_reg, hμ_supp, fun ψ hψ ↦ ?_⟩⟩
  let wψ := TauCeti.Wkp.derivW1pL 0 lam 2 ψ
  have hlift_ψ : liftL wψ = ψ := by
    obtain ⟨hψ0, hψl⟩ := (mem_testSubmodule_iff hlam ψ).1 hψ
    have hrep_eq : ∀ s, TauCeti.W1p.intervalRepresentativeL hlam wψ (projIcc 0 lam hlam.le s) =
        invDefStrain hlam ψ s := fun s ↦ by
      rw [invDefStrain_def hlam ψ s, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    have hcw0 : ∫ t in (0 : ℝ)..lam,
        TauCeti.W1p.intervalRepresentativeL hlam wψ (projIcc 0 lam hlam.le t) = 0 := by
      simp only [hrep_eq]
      rw [integral_invDefStrain_eq_sub hlam ψ (left_mem_Icc.2 hlam.le) (right_mem_Icc.2 hlam.le),
        hψl, hψ0, sub_self]
    refine invDefVal_injective hlam fun y hy ↦ ?_
    have hv := (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int wψ).choose_spec.2.1 y hy
    change invDefVal hlam (exists_lift_w1p_to_testSubmodule hlam hχ_smooth hχ_int wψ).choose y = _
    rw [hv, hcw0]
    simp only [zero_mul, sub_zero, hrep_eq]
    rw [integral_invDefStrain_eq_sub hlam ψ (left_mem_Icc.2 hlam.le) hy, hψ0, sub_zero]
  have hfv : firstVariation ε W_star hlam h ψ = L (R wψ) := by
    rw [hL_eq wψ]; dsimp [Λ₁]; rw [hlift_ψ]
  have hcompl_null : μ (brokenSet hlam h)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hμ_supp) Measure.measure_compl_support
  have hrestr : μ.restrict (brokenSet hlam h) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hcompl_null)
  rw [hfv, ← L.coe_coe, ← hμ₀_int (R wψ), hrestr,
    integral_map continuous_subtype_val.aemeasurable
      (continuous_invDefStrain hlam ψ).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp [R, wψ]
  rw [invDefStrain_of_mem_Icc hlam ψ x.2, TauCeti.Wkp.derivIntervalRepresentativeL_def]

/-- The homogeneous bar `h(y) = y / lam` with `μ = 0` is a measure-valued equilibrium for every
`ε : ℝ` and inverse potential `W_star`. -/
theorem homogeneousBar_isMeasureEquilibrium (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) :
    IsMeasureEquilibrium ε W_star hlam (homogeneousBar hlam) 0 := by
  rw [isMeasureEquilibrium_def]
  refine ⟨homogeneousBar_mem_admissibleSet hlam, inferInstance, inferInstance,
    by simp, fun ψ hψ ↦ ?_⟩
  obtain ⟨hψ0, hψl⟩ := (mem_testSubmodule_iff hlam ψ).1 hψ
  rw [Measure.restrict_zero, integral_zero_measure, firstVariation_def]
  have hcongr : ∫ y in (0 : ℝ)..lam,
      (ε ^ 2 * invDefCurv (homogeneousBar hlam) y * invDefCurv ψ y +
        invStress W_star (invDefStrain hlam (homogeneousBar hlam) y) * invDefStrain hlam ψ y) =
      ∫ y in (0 : ℝ)..lam, invStress W_star (1 / lam) * invDefStrain hlam ψ y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_homogeneousBar_ae hlam),
      Measure.ae_ne volume lam] with y hcy hne hyIoc
    rw [uIoc_of_le hlam.le] at hyIoc
    rw [hcy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩, invDefStrain_homogeneousBar]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_invDefStrain_eq_sub hlam ψ (left_mem_Icc.2 hlam.le) (right_mem_Icc.2 hlam.le),
    hψl, hψ0, sub_self, mul_zero]

/-- The homogeneous bar `h(y) = y / lam` solves `IsEquilibrium` for every `ε : ℝ` and `W_star`. -/
theorem homogeneousBar_isEquilibrium (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) :
    IsEquilibrium ε W_star hlam (homogeneousBar hlam) :=
  (homogeneousBar_isMeasureEquilibrium ε W_star hlam).isEquilibrium

end MeasureEquilibrium


end Papers.arxiv_2512_04479

end
