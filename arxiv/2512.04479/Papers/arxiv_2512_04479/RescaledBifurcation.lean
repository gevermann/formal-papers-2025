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

public import Papers.arxiv_2512_04479.HermiteFiniteElement

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Critical Bifurcation Load, Branch Locking, and Constant-Energy Crack Extension

Formalization of Section 5.3 of arXiv:2512.04479v2 under standard Lean axioms: the sinusoidal
bifurcation eigenmodes `homogeneousSinMode` on `[0, 1]`, the exact analytical critical load
`λ_n(ε)` and benchmark interval `λ_1(0.1) ∈ (1.5162, 1.5163)` for `W*(H) = H(1 - H)^2`,
irreversible branch locking under `\eqref{irre}`, and constant-energy right-end crack extension
under hard loading.

## Main declarations

* `Papers.arxiv_2512_04479.homogeneousSinMode`,
  `Papers.arxiv_2512_04479.homogeneousSinMode_def`,
  `Papers.arxiv_2512_04479.homogeneousSinMode_zero`,
  `Papers.arxiv_2512_04479.homogeneousSinMode_one`,
  `Papers.arxiv_2512_04479.homogeneousSinModeBarH2`,
  `Papers.arxiv_2512_04479.homogeneousSinModeBarH2_mem_testSubmodule`.
* `Papers.arxiv_2512_04479.homogeneousCriticalLoad`,
  `Papers.arxiv_2512_04479.homogeneousCriticalLoad_def`,
  `Papers.arxiv_2512_04479.rescaledSecondVariation_homogeneous_sinMode`,
  `Papers.arxiv_2512_04479.rescaledSecondVariation_homogeneousCriticalLoad_eq_zero`,
  `Papers.arxiv_2512_04479.homogeneousCriticalLoad_benchmark_one_mem_Ioo`.
* `Papers.arxiv_2512_04479.not_irreversible_transition_of_strictly_smaller_crackSet`,
  `Papers.arxiv_2512_04479.rightEndCrackExtension`,
  `Papers.arxiv_2512_04479.rightEndCrack_extension_isEquilibrium_and_same_energy`.

## Source correspondence

* `1D_Dissipation.tex` (Section 5.3, lines 874–904):
  * Critical load $\lambda_1(0.1) = 1.5163$ for $W^*(H) = H(1 - H)^2$, branch locking under
    `\eqref{irre}`, and constant-energy crack opening:
    `homogeneousSinMode`, `homogeneousSinModeBarH2`, `homogeneousCriticalLoad`,
    `rescaledSecondVariation_homogeneous_sinMode`,
    `rescaledSecondVariation_homogeneousCriticalLoad_eq_zero`,
    `homogeneousCriticalLoad_benchmark_one_mem_Ioo`,
    `not_irreversible_transition_of_strictly_smaller_crackSet`, `rightEndCrackExtension`,
    `rightEndCrack_extension_isEquilibrium_and_same_energy`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 4. Critical Bifurcation Load, Branch Locking & Crack Extension -/

section BifurcationAndCrackLocking

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩

private lemma derivW1pL_ae {d : ℝ} (hd : 0 < d) (v : BarH2 d) :
    (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 d 2 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 d)]
      invDefStrain hd v ∧
    (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 d 2 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 d)]
      invDefCurv v :=
  ⟨by rw [TauCeti.Wkp.value_derivW1pL]; exact gradient_lowerOrder_ae_eq_invDefStrain hd v,
   by rw [funext (invDefCurv_def v)]; exact TauCeti.Wkp.gradient_derivW1pL_ae v⟩

private lemma integral_testFunction_Ioo {d : ℝ} (hd : 0 < d)
    (θ : TestFunction ⟨Ioo 0 d, isOpen_Ioo⟩ ℝ ⊤) (f g : ℝ → ℝ) :
    (∫ x, lineDeriv ℝ (θ : ℝ → ℝ) x 1 • f x) =
      (∫ x in (0 : ℝ)..d, lineDeriv ℝ (θ : ℝ → ℝ) x 1 • f x) ∧
    (∫ x, (θ : ℝ → ℝ) x • g x) = ∫ x in (0 : ℝ)..d, (θ : ℝ → ℝ) x • g x := by
  have hsupp := θ.tsupport_subset
  refine ⟨?_, ?_⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [Function.notMem_support.1 fun hm ↦ hx (hsupp (support_deriv_subset hm))],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]

/-- Sinusoidal `n`-th bifurcation eigenmode `v_n(s) = sin(n * π * s)` on `[0, 1]`. -/
def homogeneousSinMode (n : ℕ) (s : ℝ) : ℝ := Real.sin ((n : ℝ) * Real.pi * s)
theorem homogeneousSinMode_def (n : ℕ) (s : ℝ) :
    homogeneousSinMode n s = Real.sin ((n : ℝ) * Real.pi * s) := by rfl
@[simp, grind =]
theorem homogeneousSinMode_zero (n : ℕ) : homogeneousSinMode n 0 = 0 := by
  simp [homogeneousSinMode_def]
@[simp, grind =]
theorem homogeneousSinMode_one (n : ℕ) : homogeneousSinMode n 1 = 0 := by
  simp [homogeneousSinMode_def, Real.sin_nat_mul_pi]
private lemma exists_homogeneousSinModeBarH2 (n : ℕ) : ∃ v : BarH2 1,
      (∀ s ∈ Icc (0 : ℝ) 1, invDefVal zero_lt_one v s = homogeneousSinMode n s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        invDefStrain zero_lt_one v s = (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * s)) ∧
      invDefCurv v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun s ↦ -(((n : ℝ) * Real.pi) ^ 2 * Real.sin ((n : ℝ) * Real.pi * s)) := by
  let w : ℝ := (n : ℝ) * Real.pi
  have hlin : ∀ s, HasDerivAt (fun t : ℝ ↦ w * t) w s := fun s ↦ by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul w
  have hd1 : ∀ s, HasDerivAt (homogeneousSinMode n) (w * Real.cos (w * s)) s := fun s ↦
    ((hlin s).sin).congr_deriv (by ring)
  have hd2 : ∀ s, HasDerivAt (fun t ↦ w * Real.cos (w * t)) (-(w ^ 2 * Real.sin (w * s))) s :=
    fun s ↦ (((hlin s).cos).const_mul w).congr_deriv (by ring)
  have hcd : ContDiff ℝ 2 (homogeneousSinMode n) :=
    ((contDiff_const.mul contDiff_id).sin).of_le le_top
  obtain ⟨v, hval, hstrain, hcurv⟩ := exists_barH2_of_contDiffOn_Icc zero_lt_one hcd.contDiffOn
  refine ⟨v, hval, fun s hs ↦ ?_, hcurv.trans (Eventually.of_forall fun s ↦ ?_)⟩
  · rw [hstrain s hs, (hd1 s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hd1 t).deriv, (hd2 s).deriv]

/-- Canonical `BarH2 1` representative of `homogeneousSinMode n`. -/
def homogeneousSinModeBarH2 (n : ℕ) : BarH2 1 := (exists_homogeneousSinModeBarH2 n).choose
theorem homogeneousSinModeBarH2_mem_testSubmodule (n : ℕ) :
    homogeneousSinModeBarH2 n ∈ testSubmodule zero_lt_one := by
  rw [mem_testSubmodule_iff]
  exact ⟨((exists_homogeneousSinModeBarH2 n).choose_spec.1 0 (left_mem_Icc.2 zero_le_one)).trans
      (homogeneousSinMode_zero n),
    ((exists_homogeneousSinModeBarH2 n).choose_spec.1 1 (right_mem_Icc.2 zero_le_one)).trans
      (homogeneousSinMode_one n)⟩

/-- Analytical critical stretch load
`λ_n(ε) = (3 + √(9 + 4 ε^2 (n π)^2)) / 4` at which the homogeneous solution `u ≡ 0` loses
stability to the `n`-th mode for the benchmark potential `W*(H) = H (1 - H)^2`. -/
def homogeneousCriticalLoad (ε : ℝ) (n : ℕ) : ℝ :=
  (3 + Real.sqrt (9 + 4 * ε ^ 2 * ((n : ℝ) * Real.pi) ^ 2)) / 4
theorem homogeneousCriticalLoad_def (ε : ℝ) (n : ℕ) : homogeneousCriticalLoad ε n =
      (3 + Real.sqrt (9 + 4 * ε ^ 2 * ((n : ℝ) * Real.pi) ^ 2)) / 4 := by rfl
private lemma integral_sin_cos_sq_unit {n : ℕ} (hn : 1 ≤ n) :
    (∫ s in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * s) ^ 2 = 1 / 2) ∧
    (∫ s in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * s) ^ 2 = 1 / 2) := by
  let w : ℝ := (n : ℝ) * Real.pi
  have hw : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)) Real.pi_ne_zero
  let Φs : ℝ → ℝ := fun s ↦ s / 2 - Real.sin (2 * w * s) / (4 * w)
  have hlin2 : ∀ s, HasDerivAt (fun t : ℝ ↦ 2 * w * t) (2 * w) s := fun s ↦ by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (2 * w)
  have hds : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Φs (Real.sin (w * s) ^ 2) s := fun s _ ↦ by
    refine (((hasDerivAt_id s).div_const 2).sub (((hlin2 s).sin).div_const (4 * w))).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq (w * s)
    rw [show 2 * w * s = 2 * (w * s) by ring, Real.cos_two_mul']; field_simp [hw]; linarith
  have hsin_cont : Continuous fun s : ℝ ↦ Real.sin (w * s) ^ 2 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  have hsin : ∫ s in (0 : ℝ)..1, Real.sin (w * s) ^ 2 = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hds (hsin_cont.intervalIntegrable 0 1)]
    have h2w : 2 * w * 1 = ((2 * n : ℕ) : ℝ) * Real.pi := by dsimp [w]; push_cast; ring
    simp only [Φs, h2w, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_zero, sub_self]
  have hcos : ∫ s in (0 : ℝ)..1, Real.cos (w * s) ^ 2 = 1 / 2 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ show Real.cos (w * s) ^ 2 =
        1 - Real.sin (w * s) ^ 2 by linarith [Real.sin_sq_add_cos_sq (w * s)],
      intervalIntegral.integral_sub intervalIntegrable_const (hsin_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hsin]; norm_num
  exact ⟨hsin, hcos⟩

/-- Exact evaluation of `rescaledSecondVariation` at the homogeneous state `u = 0` along
`homogeneousSinModeBarH2 n` (`n ≥ 1`) for `W*(H) = H (1 - H)^2`. -/
theorem rescaledSecondVariation_homogeneous_sinMode (ε : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    rescaledSecondVariation ε benchmarkInvPotential lam 0 (homogeneousSinModeBarH2 n) =
      (((n : ℝ) * Real.pi) ^ 2 / (2 * lam ^ 3)) *
        (ε ^ 2 * ((n : ℝ) * Real.pi) ^ 2 + 6 * lam - 4 * lam ^ 2) := by
  obtain ⟨hsin, hcos⟩ := integral_sin_cos_sq_unit hn
  have hcongr : ∫ s in (0 : ℝ)..1, (ε ^ 2 * (invDefCurv (homogeneousSinModeBarH2 n) s) ^ 2 +
        lam ^ 2 * invModulus benchmarkInvPotential ((1 + invDefStrain zero_lt_one 0 s) / lam) *
          (invDefStrain zero_lt_one (homogeneousSinModeBarH2 n) s) ^ 2) =
      ∫ s in (0 : ℝ)..1, (ε ^ 2 * ((n : ℝ) * Real.pi) ^ 4 * Real.sin ((n : ℝ) * Real.pi * s) ^ 2 +
          lam ^ 2 * (6 * (1 / lam) - 4) * ((n : ℝ) * Real.pi) ^ 2 *
            Real.cos ((n : ℝ) * Real.pi * s) ^ 2) := by
    refine intervalIntegral_congr_Ioo zero_le_one ?_
    filter_upwards [(exists_homogeneousSinModeBarH2 n).choose_spec.2.2,
      ae_restrict_mem measurableSet_Ioo] with s hcs hsIoo
    dsimp only [homogeneousSinModeBarH2]
    rw [hcs, (exists_homogeneousSinModeBarH2 n).choose_spec.2.1 s (Ioo_subset_Icc_self hsIoo),
      invDefStrain_zero, add_zero, invModulus_benchmarkInvPotential]; ring
  rw [rescaledSecondVariation_def, hcongr, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun s ↦ ε ^ 2 * ((n : ℝ) * Real.pi) ^ 4 *
      Real.sin ((n : ℝ) * Real.pi * s) ^ 2).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun s ↦ lam ^ 2 * (6 * (1 / lam) - 4) *
      ((n : ℝ) * Real.pi) ^ 2 * Real.cos ((n : ℝ) * Real.pi * s) ^ 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin, hcos]
  field_simp [hlam.ne']; ring

/-- At `lam = homogeneousCriticalLoad ε n`, the homogeneous state `u = 0` has vanishing second
variation in the `n`-th sinusoidal mode. -/
theorem rescaledSecondVariation_homogeneousCriticalLoad_eq_zero (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    rescaledSecondVariation ε benchmarkInvPotential (homogeneousCriticalLoad ε n) 0
      (homogeneousSinModeBarH2 n) = 0 := by
  let R : ℝ := 9 + 4 * ε ^ 2 * ((n : ℝ) * Real.pi) ^ 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hlam : 0 < homogeneousCriticalLoad ε n := by
    rw [homogeneousCriticalLoad_def]; exact div_pos (by linarith [Real.sqrt_nonneg R]) (by norm_num)
  rw [rescaledSecondVariation_homogeneous_sinMode ε hlam hn]
  have hquad : ε ^ 2 * ((n : ℝ) * Real.pi) ^ 2 + 6 * homogeneousCriticalLoad ε n -
      4 * (homogeneousCriticalLoad ε n) ^ 2 = 0 := by
    rw [homogeneousCriticalLoad_def]
    have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
    dsimp [R] at hsq; nlinarith
  rw [hquad, mul_zero]

/-- Numerical bifurcation benchmark (Section 5.3): for `ε = 0.1` and `n = 1`, the primary critical
load satisfies `1.5162 < homogeneousCriticalLoad 0.1 1 < 1.5163` (rounding to `1.5163`). -/
theorem homogeneousCriticalLoad_benchmark_one_mem_Ioo :
    homogeneousCriticalLoad (1 / 10) 1 ∈ Ioo (1.5162 : ℝ) 1.5163 := by
  rw [homogeneousCriticalLoad_def, Nat.cast_one, one_mul, mem_Ioo]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_nn : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hsqrt_gt : (3.0650 : ℝ) < Real.sqrt (9 + 4 * (1 / 10 : ℝ) ^ 2 * Real.pi ^ 2) :=
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  have hsqrt_lt : Real.sqrt (9 + 4 * (1 / 10 : ℝ) ^ 2 * Real.pi ^ 2) < (3.0652 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- **Irreversible branch locking**: under the thermodynamic irreversibility constraint
`crackSet hlam₁ h₁ ⊆ crackSet hlam₂ h₂` (`\eqref{irre}`), no transition is permitted to any state
`h₂` with a strictly smaller material crack set `crackSet hlam₂ h₂ ⊂ crackSet hlam₁ h₁`. -/
theorem not_irreversible_transition_of_strictly_smaller_crackSet {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) {h₁ : BarH2 lam₁} {h₂ : BarH2 lam₂}
    (hstrict : crackSet hlam₂ h₂ ⊂ crackSet hlam₁ h₁) :
    ¬ (crackSet hlam₁ h₁ ⊆ crackSet hlam₂ h₂) :=
  fun hirre ↦ hstrict.2 (hirre.trans Subset.rfl)
private lemma exists_restrictBarH2 {lam lam' : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam')
    (g : BarH2 lam') :
    ∃ gL : BarH2 lam, (∀ y ∈ Icc 0 lam, invDefVal hlam gL y = invDefVal (hlam.trans_le hle) g y) ∧
      (∀ y ∈ Icc 0 lam, invDefStrain hlam gL y = invDefStrain (hlam.trans_le hle) g y) ∧
      invDefCurv gL =ᵐ[volume.restrict (Ioo 0 lam)] invDefCurv g := by
  have hlam' : 0 < lam' := hlam.trans_le hle
  have hsub : Ioo 0 lam ⊆ Ioo 0 lam' := Ioo_subset_Ioo_right hle
  refine exists_barH2_of_weakDerivs_Ioo hlam
    (continuous_invDefVal hlam' g).continuousOn (continuous_invDefStrain hlam' g).continuousOn
    ((memLp_invDefCurv g).mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun t ht ↦ hasDerivAt_invDefVal hlam' g (hsub ht)) fun θ ↦ ?_
  have htsupp : tsupport (θ : ℝ → ℝ) ⊆ Ioo 0 lam' := θ.tsupport_subset.trans hsub
  let θ' : TestFunction ⟨Ioo 0 lam', isOpen_Ioo⟩ ℝ ⊤ :=
    { toFun := (θ : ℝ → ℝ), contDiff' := θ.contDiff
      hasCompactSupport' := θ.hasCompactSupport, tsupport_subset' := htsupp }
  let wg := TauCeti.Wkp.derivW1pL 0 lam' 2 g
  have hw_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam', isOpen_Ioo⟩
      (TauCeti.W1p.value wg) (TauCeti.W1p.gradient wg) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn wg).hasWeakLineDerivOn (1 : ℝ)
  have hweak := (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 hw_line).2.2.2 θ'
  obtain ⟨ha1, ha2⟩ := integral_testFunction_Ioo hlam' θ'
    (TauCeti.W1p.value wg) (TauCeti.W1p.gradient wg)
  rw [ha1, ha2] at hweak
  have hsupp_zero : ∀ y ∉ Ioo 0 lam, lineDeriv ℝ (θ : ℝ → ℝ) y 1 • invDefStrain hlam' g y = 0 ∧
        (θ : ℝ → ℝ) y • invDefCurv g y = 0 := fun y hy ↦ by
    have h0 : (θ : ℝ → ℝ) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hy (θ.tsupport_subset hm)
    have hd0 : deriv (θ : ℝ → ℝ) y = 0 :=
      Function.notMem_support.1 fun hm ↦ hy (θ.tsupport_subset (support_deriv_subset hm))
    simp [h0, hd0]
  have hsupp_zero' : ∀ y ∉ Ioo 0 lam,
      lineDeriv ℝ (θ' : ℝ → ℝ) y 1 • (TauCeti.W1p.value wg : ℝ → ℝ) y = 0 ∧
        (θ' : ℝ → ℝ) y • (TauCeti.W1p.gradient wg : ℝ → ℝ) y = 0 := fun y hy ↦ by
    have h0 : (θ' : ℝ → ℝ) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hy (θ.tsupport_subset hm)
    have hd0 : deriv (θ' : ℝ → ℝ) y = 0 :=
      Function.notMem_support.1 fun hm ↦ hy (θ.tsupport_subset (support_deriv_subset hm))
    simp [h0, hd0]
  have hL : ∫ t in (0 : ℝ)..lam, lineDeriv ℝ (θ : ℝ → ℝ) t 1 • invDefStrain hlam' g t =
      ∫ y in (0 : ℝ)..lam', lineDeriv ℝ (θ' : ℝ → ℝ) y 1 • (TauCeti.W1p.value wg : ℝ → ℝ) y := by
    rw [intervalIntegral.integral_of_le hlam.le, intervalIntegral.integral_of_le hlam'.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (derivW1pL_ae hlam' g).1] with y hy
    by_cases hyIoo : y ∈ Ioo 0 lam
    · simp only [hyIoo, hsub hyIoo, indicator_of_mem]
      change lineDeriv ℝ (θ : ℝ → ℝ) y 1 • _ = lineDeriv ℝ (θ : ℝ → ℝ) y 1 • _
      rw [hy (hsub hyIoo)]
    · by_cases hyIoo' : y ∈ Ioo 0 lam'
      · simp only [hyIoo, hyIoo', indicator_of_notMem, not_false_eq_true, indicator_of_mem]
        simpa [smul_eq_mul] using ((hsupp_zero' y hyIoo).1).symm
      · simp [hyIoo, hyIoo']
  have hR : ∫ t in (0 : ℝ)..lam, (θ : ℝ → ℝ) t • invDefCurv g t =
      ∫ y in (0 : ℝ)..lam', (θ' : ℝ → ℝ) y • (TauCeti.W1p.gradient wg : ℝ → ℝ) y := by
    rw [intervalIntegral.integral_of_le hlam.le, intervalIntegral.integral_of_le hlam'.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (derivW1pL_ae hlam' g).2] with y hy
    by_cases hyIoo : y ∈ Ioo 0 lam
    · simp only [hyIoo, hsub hyIoo, indicator_of_mem]
      change (θ : ℝ → ℝ) y • _ = (θ : ℝ → ℝ) y • _; rw [hy (hsub hyIoo)]
    · by_cases hyIoo' : y ∈ Ioo 0 lam'
      · simp only [hyIoo, hyIoo', indicator_of_notMem, not_false_eq_true, indicator_of_mem]
        simpa [smul_eq_mul] using ((hsupp_zero' y hyIoo).2).symm
      · simp [hyIoo, hyIoo']
  rw [hL, hR]; exact hweak
private lemma exists_rightEndCrackExtension {lam lam' : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ lam') {h : BarH2 lam} (hh_adm : h ∈ admissibleSet hlam)
    (hh_c2 : ContDiffOn ℝ 2 (invDefVal hlam h) (Icc 0 lam))
    (hh'_lam : invDefStrain hlam h lam = 0)
    (hh''_lam : iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) lam = 0) :
    ∃ h_ext : BarH2 lam',
      (∀ y ∈ Icc 0 lam, invDefVal (hlam.trans_le hle) h_ext y = invDefVal hlam h y) ∧
      (∀ y ∈ Icc lam lam', invDefVal (hlam.trans_le hle) h_ext y = 1) ∧
      (∀ y ∈ Icc 0 lam, invDefStrain (hlam.trans_le hle) h_ext y = invDefStrain hlam h y) ∧
      (∀ y ∈ Icc lam lam', invDefStrain (hlam.trans_le hle) h_ext y = 0) ∧
      ContDiffOn ℝ 2 (invDefVal (hlam.trans_le hle) h_ext) (Icc 0 lam') := by
  have hlam' : 0 < lam' := hlam.trans_le hle
  obtain ⟨hh0, hhlam, -⟩ := (mem_admissibleSet_iff hlam h).1 hh_adm
  let d2_raw : ℝ → ℝ := iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)
  have hd2_raw_cont : ContinuousOn d2_raw (Icc 0 lam) := by
    simpa [d2_raw, iteratedDerivWithin_succ, iteratedDerivWithin_one] using
      (hh_c2.derivWithin (uniqueDiffOn_Icc hlam) (m := 1) le_rfl).continuousOn_derivWithin
        (uniqueDiffOn_Icc hlam) le_rfl
  let d2_clamp : ℝ → ℝ := fun y ↦ d2_raw (projIcc 0 lam hlam.le y)
  have hd2_clamp_cont : Continuous d2_clamp :=
    hd2_raw_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.coe_prop _
  let d2 : ℝ → ℝ := fun y ↦ if y ≤ lam then d2_clamp y else 0
  have hd2_cont : Continuous d2 :=
    continuous_if_le continuous_id continuous_const hd2_clamp_cont.continuousOn continuousOn_const
      fun y hy ↦ by
        rw [hy]; dsimp [d2_clamp, d2_raw]
        rw [projIcc_of_mem hlam.le (right_mem_Icc.2 hlam.le)]; exact hh''_lam
  let H₁ : ℝ → ℝ := fun y ↦ invDefStrain hlam h 0 + ∫ t in (0 : ℝ)..y, d2 t
  have hH₁_deriv : ∀ y, HasDerivAt H₁ (d2 y) y := fun y ↦ by
    simpa [H₁] using (intervalIntegral.integral_hasDerivAt_right (hd2_cont.intervalIntegrable 0 y)
      (hd2_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hd2_cont.continuousAt).const_add (invDefStrain hlam h 0)
  have hH₁_eq_Icc : ∀ y ∈ Icc 0 lam, H₁ y = invDefStrain hlam h y := fun y hy ↦ by
    have _ : IsFiniteMeasure
        (volume.restrict ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
    let wh := TauCeti.Wkp.derivW1pL 0 lam 2 h
    have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
        (TauCeti.W1p.value wh) (TauCeti.W1p.gradient wh) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn wh).hasWeakLineDerivOn (1 : ℝ)
    have hsub := hw.integral_eq_sub ((Lp.memLp (TauCeti.W1p.gradient wh)).integrable one_le_two)
      (continuous_invDefStrain hlam h).continuousOn (derivW1pL_ae hlam h).1
      (left_mem_Icc.2 hlam.le) hy
    have hint : ∫ t in (0 : ℝ)..y, TauCeti.W1p.gradient wh t = ∫ t in (0 : ℝ)..y, d2 t := by
      refine intervalIntegral_congr_Ioo hy.1 ?_
      have hgrad_d2 : (TauCeti.W1p.gradient wh : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
          iteratedDeriv 2 (invDefVal hlam h) :=
        (derivW1pL_ae hlam h).2.trans (invDefCurv_ae_eq_iteratedDeriv_two hlam h)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hy.2) hgrad_d2,
        ae_restrict_mem measurableSet_Ioo] with t ht htIoc
      have htIoo : t ∈ Ioo 0 lam := ⟨htIoc.1, htIoc.2.trans_le hy.2⟩
      rw [ht, iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h htIoo]
      dsimp only [d2, d2_clamp, d2_raw]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd htIoo.2.le hnot,
        projIcc_of_mem hlam.le (Ioo_subset_Icc_self htIoo)]
    dsimp [H₁]; rw [← hint, hsub]; ring
  have hH₁_ge : ∀ y, lam ≤ y → H₁ y = 0 := fun y hy ↦ by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hd2_cont.intervalIntegrable (μ := volume) 0 lam)
      (hd2_cont.intervalIntegrable (μ := volume) lam y)).symm
    have htail : ∫ t in lam..y, d2 t = 0 := by
      rw [intervalIntegral.integral_of_le hy]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      dsimp only [d2]; exact ite_eq_right_iff.mpr fun hle' ↦ absurd hle' (not_le.2 ht.1)
    have h_at_lam := hH₁_eq_Icc lam (right_mem_Icc.2 hlam.le)
    dsimp [H₁] at h_at_lam ⊢; rw [hsplit, htail, add_zero, h_at_lam, hh'_lam]
  let G : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, H₁ t
  have hH₁_c1 : ContDiff ℝ 1 H₁ := contDiff_one_iff_deriv.2
    ⟨fun y ↦ (hH₁_deriv y).differentiableAt, (funext fun y ↦ (hH₁_deriv y).deriv) ▸ hd2_cont⟩
  have hG_deriv : ∀ y, HasDerivAt G (H₁ y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hH₁_c1.continuous.intervalIntegrable 0 y)
      (hH₁_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 y)) hH₁_c1.continuous.continuousAt
  have hG_c2 : ContDiff ℝ 2 G := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun y ↦ (hG_deriv y).differentiableAt, by simp,
      (funext fun y ↦ (hG_deriv y).deriv) ▸ hH₁_c1⟩
  have hG_Icc : ∀ y ∈ Icc 0 lam, G y = invDefVal hlam h y := fun y hy ↦ by
    dsimp [G]; rw [intervalIntegral.integral_congr fun t ht ↦ hH₁_eq_Icc t
      ⟨(uIcc_of_le hy.1 ▸ ht).1, (uIcc_of_le hy.1 ▸ ht).2.trans hy.2⟩,
      integral_invDefStrain_eq_sub hlam h (left_mem_Icc.2 hlam.le) hy, hh0, sub_zero]
  have hG_ge : ∀ y, lam ≤ y → G y = 1 := fun y hy ↦ by
    dsimp [G]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (hH₁_c1.continuous.intervalIntegrable 0 lam) (hH₁_c1.continuous.intervalIntegrable lam y),
      show ∫ t in (0 : ℝ)..lam, H₁ t = G lam from rfl, hG_Icc lam (right_mem_Icc.2 hlam.le),
      hhlam, intervalIntegral.integral_congr fun t ht ↦
        hH₁_ge t (uIcc_of_le hy ▸ ht).1, intervalIntegral.integral_zero, add_zero]
  obtain ⟨h_ext, hval, hstrain, -⟩ := exists_barH2_of_contDiffOn_Icc hlam' hG_c2.contDiffOn
  have hstrain_H₁ : ∀ y ∈ Icc 0 lam', invDefStrain hlam' h_ext y = H₁ y := fun y hy ↦ by
    rw [hstrain y hy, (hG_deriv y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam' y hy)]
  exact ⟨h_ext, fun y hy ↦ (hval y ⟨hy.1, hy.2.trans hle⟩).trans (hG_Icc y hy),
    fun y hy ↦ (hval y ⟨hlam.le.trans hy.1, hy.2⟩).trans (hG_ge y hy.1),
    fun y hy ↦ (hstrain_H₁ y ⟨hy.1, hy.2.trans hle⟩).trans (hH₁_eq_Icc y hy),
    fun y hy ↦ (hstrain_H₁ y ⟨hlam.le.trans hy.1, hy.2⟩).trans (hH₁_ge y hy.1),
    hG_c2.contDiffOn.congr fun y hy ↦ hval y hy⟩

/-- Extension of a right-end cracked equilibrium `h ∈ BarH2 lam` (`h'(lam) = 0`) to a larger
stretch `lam' ≥ lam` by `h_ext(y) = 1` on `[lam, lam']` (crack opening under a hard loading
device, Section 5.3). -/
def rightEndCrackExtension {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) {lam lam' : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam')
    {h : BarH2 lam} (heq : IsEquilibrium ε W_star hlam h)
    (hh'_lam : invDefStrain hlam h lam = 0) : BarH2 lam' :=
  (exists_rightEndCrackExtension hlam hle ((isEquilibrium_def ε W_star hlam h).1 heq).1
    (contDiffOn_two_Icc_of_isEquilibrium hε hWs hlam heq) hh'_lam
    (iteratedDeriv_two_lam_of_isEquilibrium hε hWs hlam heq)).choose

/-- **Constant-energy right-end crack opening**: if `h` is an equilibrium on `[0, lam]` with a
crack at the right boundary (`h'(lam) = 0`) and `W*(0) = 0`, then for every larger stretch
`lam' ≥ lam`, `rightEndCrackExtension` is an equilibrium on `[0, lam']` with identical material
crack set `crackSet = crackSet hlam h` and identical total energy `invEnergy`. -/
theorem rightEndCrack_extension_isEquilibrium_and_same_energy {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hW0 : W_star 0 = 0)
    {lam lam' : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam') {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hh'_lam : invDefStrain hlam h lam = 0) :
    let hlam' : 0 < lam' := hlam.trans_le hle
    let h_ext := rightEndCrackExtension hε hWs hlam hle heq hh'_lam
    (∀ y ∈ Icc 0 lam, invDefVal hlam' h_ext y = invDefVal hlam h y) ∧
    (∀ y ∈ Icc lam lam', invDefVal hlam' h_ext y = 1) ∧ crackSet hlam' h_ext = crackSet hlam h ∧
    IsEquilibrium ε W_star hlam' h_ext ∧
    invEnergy ε W_star hlam' h_ext = invEnergy ε W_star hlam h := by
  intro hlam' h_ext
  obtain ⟨hh_adm, -⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
  obtain ⟨hh0, hhlam, hh_nonneg⟩ := (mem_admissibleSet_iff hlam h).1 hh_adm
  have hc2_h := contDiffOn_two_Icc_of_isEquilibrium hε hWs hlam heq
  have hc2_lam := iteratedDeriv_two_lam_of_isEquilibrium hε hWs hlam heq
  obtain ⟨hval_L, hval_R, hstr_L, hstr_R, hc2_ext⟩ :=
    (exists_rightEndCrackExtension hlam hle hh_adm hc2_h hh'_lam hc2_lam).choose_spec
  change (∀ y ∈ Icc 0 lam, invDefVal hlam' _ y = invDefVal hlam h y) ∧ _ at *
  dsimp only [h_ext, rightEndCrackExtension] at hval_L hval_R hstr_L hstr_R hc2_ext ⊢
  set w_ext := (exists_rightEndCrackExtension hlam hle hh_adm hc2_h hh'_lam hc2_lam).choose
  have hadm_ext : w_ext ∈ admissibleSet hlam' := (mem_admissibleSet_iff hlam' w_ext).2
    ⟨by rw [hval_L 0 (left_mem_Icc.2 hlam.le), hh0], by rw [hval_R lam' ⟨hle, le_rfl⟩],
      fun y hy ↦ (le_or_gt y lam).elim (fun hyl ↦ hstr_L y ⟨hy.1, hyl⟩ ▸ hh_nonneg y ⟨hy.1, hyl⟩)
        (fun hyl ↦ by rw [hstr_R y ⟨hyl.le, hy.2⟩])⟩
  have hcrack_eq : crackSet hlam' w_ext = crackSet hlam h := by
    ext x; simp only [mem_crackSet_iff, mem_brokenSet_iff]
    refine ⟨fun ⟨y, ⟨hyIcc, hy0⟩, hyx⟩ ↦ ?_, fun ⟨y, ⟨hyIcc, hy0⟩, hyx⟩ ↦ ?_⟩
    · rcases le_or_gt y lam with hyl | hyl
      · exact ⟨y, ⟨⟨hyIcc.1, hyl⟩, hstr_L y ⟨hyIcc.1, hyl⟩ ▸ hy0⟩, hval_L y ⟨hyIcc.1, hyl⟩ ▸ hyx⟩
      · exact ⟨lam, ⟨right_mem_Icc.2 hlam.le, hh'_lam⟩,
          by rw [hhlam, ← hval_R y ⟨hyl.le, hyIcc.2⟩, hyx]⟩
    · exact ⟨y, ⟨⟨hyIcc.1, hyIcc.2.trans hle⟩, by rw [hstr_L y hyIcc, hy0]⟩,
        by rw [hval_L y hyIcc, hyx]⟩
  have hsub1 : uIcc 0 lam ⊆ uIcc 0 lam' := by
    rw [uIcc_of_le hlam'.le]; exact uIcc_subset_Icc (left_mem_Icc.2 hlam'.le) ⟨hlam.le, hle⟩
  have hsub2 : uIcc lam lam' ⊆ uIcc 0 lam' := by
    rw [uIcc_of_le hlam'.le]; exact uIcc_subset_Icc ⟨hlam.le, hle⟩ (right_mem_Icc.2 hlam'.le)
  have hcurv_ext_ae := invDefCurv_ae_eq_iteratedDeriv_two hlam' w_ext
  have hcurv_h_ae := invDefCurv_ae_eq_iteratedDeriv_two hlam h
  have hd2_L : ∀ y ∈ Ioo 0 lam,
      iteratedDeriv 2 (invDefVal hlam' w_ext) y = iteratedDeriv 2 (invDefVal hlam h) y :=
    fun y hy ↦ Filter.EventuallyEq.iteratedDeriv_eq 2
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        hval_L t (Ioo_subset_Icc_self ht))
  have hd2_R : ∀ y ∈ Ioo lam lam', iteratedDeriv 2 (invDefVal hlam' w_ext) y = 0 := fun y hy ↦ by
    have hconst : invDefVal hlam' w_ext =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        hval_R t (Ioo_subset_Icc_self ht)
    rw [hconst.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 1,
      deriv_const]
  have henergy : invEnergy ε W_star hlam' w_ext = invEnergy ε W_star hlam h := by
    have hcont_ext : IntervalIntegrable
        (fun y ↦ ε ^ 2 / 2 * (invDefCurv w_ext y) ^ 2 + W_star (invDefStrain hlam' w_ext y))
        volume 0 lam' :=
      ((intervalIntegrable_invDefCurv_sq hlam' w_ext).const_mul (ε ^ 2 / 2)).add
        ((hWs.continuous.comp (continuous_invDefStrain hlam' w_ext)).intervalIntegrable 0 lam')
    rw [invEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_ext.mono_set hsub1) (hcont_ext.mono_set hsub2), invEnergy_def]
    have hL_eq : ∫ y in (0 : ℝ)..lam,
        (ε ^ 2 / 2 * (invDefCurv w_ext y) ^ 2 + W_star (invDefStrain hlam' w_ext y)) =
        ∫ y in (0 : ℝ)..lam,
          (ε ^ 2 / 2 * (invDefCurv h y) ^ 2 + W_star (invDefStrain hlam h y)) := by
      refine intervalIntegral_congr_Ioo hlam.le ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hle) hcurv_ext_ae,
        hcurv_h_ae, ae_restrict_mem measurableSet_Ioo] with y hce hch hyIoo
      rw [hce, hch, hd2_L y hyIoo, hstr_L y (Ioo_subset_Icc_self hyIoo)]
    have hR_eq : ∫ y in lam..lam',
        (ε ^ 2 / 2 * (invDefCurv w_ext y) ^ 2 + W_star (invDefStrain hlam' w_ext y)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := lam) (b := lam') (μ := volume)]
      refine intervalIntegral_congr_Ioo hle ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_left hlam.le) hcurv_ext_ae,
        ae_restrict_mem measurableSet_Ioo] with y hce hyIoo
      rw [hce, hd2_R y hyIoo, hstr_R y (Ioo_subset_Icc_self hyIoo), hW0]; ring
    rw [hL_eq, hR_eq, add_zero]
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  obtain ⟨-, hμ_fin, -, hμ_supp, hEL⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  let C₁ := duBoisReymondConst W_star hlam h μ
  have hC₁_le : C₁ ≤ invStress W_star 0 := by
    let S : ℝ → ℝ := fun y ↦ invStress W_star (invDefStrain hlam h y)
    have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
    let F : ℝ → ℝ := fun y ↦ (∫ ξ in (0 : ℝ)..y, S ξ) - C₁ * y
    have hF_deriv : HasDerivAt F (S lam - C₁) lam := by
      have hd1 := (intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 lam)
        (hS_cont.stronglyMeasurableAtFilter volume (𝓝 lam)) hS_cont.continuousAt).sub
        ((hasDerivAt_id lam).const_mul C₁)
      have heqF : ((fun u ↦ ∫ ξ in (0 : ℝ)..u, S ξ) - fun y : ℝ ↦ C₁ * id y) = F := rfl
      rw [heqF] at hd1; simpa only [mul_one] using hd1
    have hIic_lam : μ.real (Iic lam) = μ.real (Icc 0 lam) := by
      have hcompl : μ (Icc 0 lam)ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.2 (hμ_supp.trans (brokenSet_subset_Icc hlam h)))
          Measure.measure_compl_support
      have hdiff : Iic lam = Icc 0 lam ∪ Iio 0 := by
        ext z; simp only [mem_Iic, mem_union, mem_Icc, mem_Iio]
        exact ⟨fun hz ↦ (le_or_gt 0 z).imp (fun h0 ↦ ⟨h0, hz⟩) id,
          fun hz ↦ hz.elim (fun h1 ↦ h1.2) fun h1 ↦ h1.le.trans hlam.le⟩
      have hsub_io : Iio 0 ⊆ (Icc 0 lam)ᶜ := fun _ hx hm' ↦ not_le_of_gt hx hm'.1
      have h0 : μ (Iio 0) = 0 := measure_mono_null hsub_io hcompl
      rw [hdiff, measureReal_union
        (Set.disjoint_left.2 fun _ (hx1 : _ ∈ Icc 0 lam) (hx2 : _ ∈ Iio 0) ↦ not_le_of_gt hx2 hx1.1)
        measurableSet_Iio (@measure_ne_top ℝ _ μ hμ_fin _) (@measure_ne_top ℝ _ μ hμ_fin _)]
      simp [Measure.real, h0]
    have hFlam : F lam = μ.real (Iic lam) := by
      dsimp [F, S, C₁]; rw [hIic_lam, duBoisReymondConst_def, div_mul_cancel₀ _ hlam.ne']; ring
    by_contra hgt; push Not at hgt
    have hSlam : S lam = invStress W_star 0 := by dsimp [S]; rw [hh'_lam]
    have hslope : Tendsto (slope F lam) (𝓝[<] lam) (𝓝 (S lam - C₁)) :=
      (hasDerivWithinAt_iff_tendsto_slope.1 (hF_deriv.hasDerivWithinAt (s := Iio lam))).mono_left
        (nhdsWithin_mono lam fun _ hx ↦ ⟨hx, hx.ne⟩)
    have hev : ∀ᶠ z in 𝓝[<] lam, slope F lam z < 0 :=
      (Metric.tendsto_nhds.1 hslope ((C₁ - S lam) / 2) (by linarith)).mono fun z hz ↦ by
        rw [Real.dist_eq, abs_lt] at hz; linarith
    obtain ⟨r, hr, hr_sub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hev
    let y : ℝ := max (lam / 2) (lam - r / 2)
    have hy0 : 0 < y := lt_of_lt_of_le (half_pos hlam) (le_max_left _ _)
    have hylam : y < lam := max_lt (half_lt_self hlam) (by linarith)
    have hstrain_diff : ∀ t ∈ Ioo y lam,
        HasDerivAt (invDefStrain hlam h) (iteratedDeriv 2 (invDefVal hlam h) t) t := fun t ht ↦ by
      have htIoo : t ∈ Ioo 0 lam := ⟨hy0.trans ht.1, ht.2⟩
      have hnhds : deriv (invDefVal hlam h) =ᶠ[𝓝 t] invDefStrain hlam h :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds htIoo.1 htIoo.2) fun x hx ↦
          (hasDerivAt_invDefVal hlam h hx).deriv
      refine (((ContDiffOn.deriv_of_isOpen (hc2_h.mono Ioo_subset_Icc_self) isOpen_Ioo
        (m := 1) le_rfl).differentiableOn one_ne_zero |>.differentiableAt
        (Ioo_mem_nhds htIoo.1 htIoo.2)).hasDerivAt.congr_of_eventuallyEq
        hnhds.symm).congr_deriv ?_
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope (invDefStrain hlam h)
      (iteratedDeriv 2 (invDefVal hlam h)) hylam (continuous_invDefStrain hlam h).continuousOn
      hstrain_diff
    have hz_ball : z ∈ Metric.ball lam r ∩ Iio lam := by
      refine ⟨?_, hz.2⟩; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hy_ge : lam - r / 2 ≤ y := le_max_right _ _
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hz_slope : slope F lam z < 0 := hr_sub hz_ball
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hz.2), zero_mul, sub_pos] at hz_slope
    have hzIoo : z ∈ Ioo 0 lam := ⟨hy0.trans hz.1, hz.2⟩
    have hid := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
      (Ioo_subset_Icc_self hzIoo)
    rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h hzIoo, hz_eq, hh'_lam, zero_sub]
      at hid
    have hFz_le : F z ≤ μ.real (Iic z) := by
      have hnp : ε ^ 2 * (-invDefStrain hlam h y / (lam - y)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hh_nonneg y ⟨hy0.le, hylam.le⟩))
            (sub_pos.2 hylam).le)
      dsimp [F, S, C₁]; linarith [hid]
    have hmono : μ.real (Iic z) ≤ μ.real (Iic lam) := measureReal_mono (Iic_subset_Iic.2 hz.2.le)
    linarith [hFlam, hFz_le, hmono, hz_slope]
  refine ⟨hval_L, hval_R, hcrack_eq, (isEquilibrium_def ε W_star hlam' w_ext).2 ⟨hadm_ext, ?_⟩,
    henergy⟩
  intro g hg
  obtain ⟨hg0, hglam', hg_nonneg⟩ := (mem_admissibleSet_iff hlam' g).1 hg
  let α : ℝ := invDefVal hlam' g lam - 1
  have hα_le : α ≤ 0 := sub_nonpos.2
    (invDefVal_mem_Icc_zero_one_of_mem_admissibleSet hlam' hg ⟨hlam.le, hle⟩).2
  obtain ⟨gL, hgL_val, hgL_str, hgL_curv⟩ := exists_restrictBarH2 hlam hle g
  let ψ : BarH2 lam := gL - h - α • homogeneousBar hlam
  have hψ_mem : ψ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff, invDefVal_sub, invDefVal_sub, invDefVal_sub, invDefVal_sub,
      invDefVal_smul, invDefVal_smul, hgL_val 0 (left_mem_Icc.2 hlam.le), hg0, hh0,
      invDefVal_homogeneousBar hlam (left_mem_Icc.2 hlam.le),
      hgL_val lam (right_mem_Icc.2 hlam.le), hhlam,
      invDefVal_homogeneousBar hlam (right_mem_Icc.2 hlam.le)]
    dsimp [α]; refine ⟨by ring, ?_⟩; rw [div_self hlam.ne']; ring
  have hEL_ψ := hEL ψ hψ_mem
  have hψ_str : ∀ y ∈ Icc 0 lam,
      invDefStrain hlam ψ y = invDefStrain hlam' g y - invDefStrain hlam h y - α / lam :=
    fun y hy ↦ by
      dsimp [ψ]; rw [invDefStrain_sub, invDefStrain_sub, invDefStrain_smul, hgL_str y hy,
        invDefStrain_homogeneousBar hlam y]; ring
  have hψ_curv : invDefCurv ψ =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ invDefCurv gL y - invDefCurv h y := by
    have h4 := invDefCurv_smul_ae (-1 : ℝ) h; rw [neg_one_smul] at h4
    filter_upwards [invDefCurv_add_ae (gL - h) (-α • homogeneousBar hlam),
      invDefCurv_add_ae gL (-h), invDefCurv_smul_ae (-α) (homogeneousBar hlam), h4,
      invDefCurv_homogeneousBar_ae hlam] with y hy1 hy2 hy3 hy4 hy0
    rw [show ψ = (gL - h) + (-α • homogeneousBar hlam) by dsimp [ψ]; rw [sub_eq_add_neg, neg_smul],
      hy1, sub_eq_add_neg, hy2, hy3, hy4, hy0]; ring
  let S : ℝ → ℝ := fun y ↦ invStress W_star (invDefStrain hlam h y)
  have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
  have hint_fv : IntervalIntegrable
      (fun y ↦ ε ^ 2 * invDefCurv w_ext y * invDefCurv (g - w_ext) y +
        invStress W_star (invDefStrain hlam' w_ext y) * invDefStrain hlam' (g - w_ext) y)
      volume 0 lam' :=
    ((intervalIntegrable_invDefCurv_mul hlam' w_ext (g - w_ext)).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).add
      ((((continuous_invStress hWs).comp (continuous_invDefStrain hlam' w_ext)).mul
        (continuous_invDefStrain hlam' (g - w_ext))).intervalIntegrable 0 lam')
  rw [firstVariation_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_fv.mono_set hsub1) (hint_fv.mono_set hsub2)]
  have hfv_R : ∫ y in lam..lam', (ε ^ 2 * invDefCurv w_ext y * invDefCurv (g - w_ext) y +
        invStress W_star (invDefStrain hlam' w_ext y) * invDefStrain hlam' (g - w_ext) y) =
      invStress W_star 0 * (1 - invDefVal hlam' g lam) := by
    have hcongr : ∫ y in lam..lam', (ε ^ 2 * invDefCurv w_ext y * invDefCurv (g - w_ext) y +
          invStress W_star (invDefStrain hlam' w_ext y) * invDefStrain hlam' (g - w_ext) y) =
        ∫ y in lam..lam', invStress W_star 0 * invDefStrain hlam' g y := by
      refine intervalIntegral_congr_Ioo hle ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_left hlam.le) hcurv_ext_ae,
        ae_restrict_mem measurableSet_Ioo] with y hce hyIoo
      rw [hce, hd2_R y hyIoo, invDefStrain_sub, hstr_R y (Ioo_subset_Icc_self hyIoo)]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub hlam' g ⟨hlam.le, hle⟩ (right_mem_Icc.2 hlam'.le), hglam']
  have hfv_L : ∫ y in (0 : ℝ)..lam, (ε ^ 2 * invDefCurv w_ext y * invDefCurv (g - w_ext) y +
        invStress W_star (invDefStrain hlam' w_ext y) * invDefStrain hlam' (g - w_ext) y) =
      firstVariation ε W_star hlam h ψ + (α / lam) * ∫ y in (0 : ℝ)..lam, S y := by
    have hint_L1 : IntervalIntegrable
        (fun y ↦ ε ^ 2 * invDefCurv h y * invDefCurv ψ y + S y * invDefStrain hlam ψ y)
        volume 0 lam :=
      (((intervalIntegrable_invDefCurv_mul hlam h ψ).const_mul (ε ^ 2)).congr
        fun _ _ ↦ by ring).add
        ((hS_cont.mul (continuous_invDefStrain hlam ψ)).intervalIntegrable 0 lam)
    rw [firstVariation_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint_L1
        ((hS_cont.const_mul (α / lam)).intervalIntegrable 0 lam)]
    refine intervalIntegral_congr_Ioo hlam.le ?_
    have hsub0 : Ioo 0 lam ⊆ Ioo 0 lam' := Ioo_subset_Ioo_right hle
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub0 hcurv_ext_ae, hcurv_h_ae,
      ae_restrict_of_ae_restrict_of_subset hsub0 (invDefCurv_add_ae g (-w_ext)),
      ae_restrict_of_ae_restrict_of_subset hsub0 (invDefCurv_smul_ae (-1 : ℝ) w_ext),
      hψ_curv, hgL_curv, ae_restrict_mem measurableSet_Ioo] with y hce hch hadd hneg hψc hgLc hyIoo
    have hyIcc := Ioo_subset_Icc_self hyIoo
    rw [neg_one_smul] at hneg
    have hce_y : invDefCurv w_ext y = invDefCurv h y := by rw [hce, hd2_L y hyIoo, ← hch]
    rw [hψ_str y hyIcc, invDefStrain_sub, sub_eq_add_neg, hadd, hneg, hce_y, hψc, hgLc,
      hstr_L y hyIcc]
    dsimp only [S]; ring
  have hμ_int : ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ∂μ =
      (∫ y in brokenSet hlam h, invDefStrain hlam' g y ∂μ) - (α / lam) * μ.real (Icc 0 lam) := by
    have hcongr : ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ∂μ =
        ∫ y in brokenSet hlam h, (invDefStrain hlam' g y - α / lam) ∂μ :=
      setIntegral_congr_fun (measurableSet_brokenSet hlam h) fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := (mem_brokenSet_iff hlam h y).1 hy; rw [hψ_str y hy1, hy2]; ring
    have hint1 : IntegrableOn (invDefStrain hlam' g) (brokenSet hlam h) μ :=
      ((continuous_invDefStrain hlam' g).continuousOn.integrableOn_compact
        (isCompact_brokenSet hlam h))
    have hcompl : μ (brokenSet hlam h)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 hμ_supp) Measure.measure_compl_support
    have hcompl2 : μ (Icc 0 lam)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (hμ_supp.trans (brokenSet_subset_Icc hlam h)))
        Measure.measure_compl_support
    have h1 : μ (brokenSet hlam h) = μ univ := by
      have hm1 := measure_add_measure_compl (measurableSet_brokenSet hlam h) (μ := μ)
      rw [hcompl, add_zero] at hm1; exact hm1
    have h2 : μ (Icc 0 lam) = μ univ := by
      have hm2 := measure_add_measure_compl (measurableSet_Icc (a := (0 : ℝ)) (b := lam)) (μ := μ)
      rw [hcompl2, add_zero] at hm2; exact hm2
    rw [hcongr, integral_sub hint1 (integrableOn_const (@measure_ne_top ℝ _ μ hμ_fin _)),
      setIntegral_const, smul_eq_mul, Measure.real, Measure.real, h1.trans h2.symm]; ring
  rw [hfv_L, hfv_R, hEL_ψ, hμ_int]
  have hcomb : (((∫ y in brokenSet hlam h, invDefStrain hlam' g y ∂μ) -
      (α / lam) * μ.real (Icc 0 lam)) + (α / lam) * ∫ y in (0 : ℝ)..lam, S y) +
      invStress W_star 0 * (1 - invDefVal hlam' g lam) =
      (∫ y in brokenSet hlam h, invDefStrain hlam' g y ∂μ) +
        (1 - invDefVal hlam' g lam) * (invStress W_star 0 - C₁) := by
    dsimp [α, C₁]; rw [duBoisReymondConst_def]; field_simp [hlam.ne']; ring
  rw [hcomb]
  refine add_nonneg (setIntegral_nonneg (measurableSet_brokenSet hlam h) fun y hy ↦
    hg_nonneg y ⟨((mem_brokenSet_iff hlam h y).1 hy).1.1,
      ((mem_brokenSet_iff hlam h y).1 hy).1.2.trans hle⟩)
    (mul_nonneg (by dsimp [α] at hα_le; linarith) (sub_nonneg.2 hC₁_le))

end BifurcationAndCrackLocking

end Papers.arxiv_2512_04479
end
