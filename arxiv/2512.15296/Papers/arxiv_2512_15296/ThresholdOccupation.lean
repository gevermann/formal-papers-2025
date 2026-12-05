module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.ThresholdScale
public import Papers.arxiv_2512_15296.ItoRepresentation
public import PaperLib.Probability.StochasticCalculus.ControlledSDE

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LipschitzSDE
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Vanishing Occupation Time at the Switching Boundary for the Zvonkin-Transformed SDE

This module proves that the solution `Z_t` of the Zvonkin-transformed Lipschitz Brownian SDE
spends zero Lebesgue time at the origin `{Z_s = 0}` almost surely (`ae_ne_zero_of_zvonkinSDE`),
supporting Section 3.2 of Ceci and Semerari (`arXiv:2512.15296v1`, CC BY 4.0):

1. **Bounded predictable Brownian integrability (`brownianIntegrable_of_bdd`)**: any uniformly
   bounded strongly `𝔽`-predictable process is `BrownianIntegrable`.
2. **Smooth regularization of `|z|` (`psiReg`, `contDiff_psiReg`)**:
   `ψ_ε(z) = z ε arctan(z / ε) - ½ ε² log(1 + (z / ε)²)` belongs to `C^2(ℝ)` with
   `|ψ_ε(z)| ≤ (π / 2 + 1) ε |z|`, `|ψ_ε'(z)| ≤ (π / 2) ε`, `0 ≤ ψ_ε''(z) ≤ 1`, and
   `ψ_ε''(0) = 1`.
3. **Occupation-time vanishing (`ae_ne_zero_of_zvonkinSDE`)**: applying Itô's formula to `ψ_ε(Z_t)`
   and sending `ε → 0⁺` yields `∫_0^N 1_{Z_s = 0} ds = 0` for all `N : ℕ` almost surely.

## Main declarations

* `Papers.arxiv_2512_15296.brownianIntegrable_of_bdd`
* `Papers.arxiv_2512_15296.ae_ne_zero_of_zvonkinSDE`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Section 3.2, Theorem 3.6 / occupation-time step (`ae_ne_zero_of_zvonkinSDE`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Bounded predictable Brownian integrability -/

/-- Every uniformly bounded strongly `𝔽`-predictable process on a probability space is
`BrownianIntegrable`. -/
theorem brownianIntegrable_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {C : ℝ} (hC : ∀ t ω, |H t ω| ≤ C) :
    BrownianIntegrable ℱ P H := by
  have hconst : BrownianIntegrable ℱ P (fun _ _ ↦ C) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const C⟩
  refine ⟨hH_pred, fun T ↦ (hconst.memLp T).mono
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  change |H p.1 p.2| ≤ |C|
  exact (hC p.1 p.2).trans (le_abs_self C)

/-! ### 2. Smooth `C^2` approximation of `|z|` -/

private def psiReg (ε z : ℝ) : ℝ :=
  z * ε * Real.arctan (z / ε) - (ε ^ 2 / 2) * Real.log (1 + (z / ε) ^ 2)

private def psiRegDeriv (ε z : ℝ) : ℝ :=
  ε * Real.arctan (z / ε)

private def psiRegDeriv2 (ε z : ℝ) : ℝ :=
  1 / (1 + (z / ε) ^ 2)

private lemma hasDerivAt_psiReg {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (psiReg ε) (psiRegDeriv ε z) z := by
  have hpos : 0 < 1 + (z / ε) ^ 2 := by positivity
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / ε) (1 / ε) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ε⁻¹
  have hlin : HasDerivAt (fun t : ℝ ↦ t * ε) ε z := by
    simpa using (hasDerivAt_id z).mul_const ε
  have hterm1 := hlin.fun_mul ((Real.hasDerivAt_arctan (z / ε)).comp z hdiv)
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 + (t / ε) ^ 2) (2 * (z / ε) * (1 / ε)) z := by
    simpa [mul_assoc] using ((hdiv.pow 2).const_add 1).congr_deriv (by simp; ring)
  have hlog := (hsq.log hpos.ne').const_mul (ε ^ 2 / 2)
  refine (hterm1.fun_sub hlog).congr_deriv ?_
  dsimp [psiRegDeriv]
  field_simp [hε.ne', hpos.ne']
  ring

private lemma hasDerivAt_psiRegDeriv {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (psiRegDeriv ε) (psiRegDeriv2 ε z) z := by
  have hpos : 0 < 1 + (z / ε) ^ 2 := by positivity
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / ε) (1 / ε) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ε⁻¹
  refine (((Real.hasDerivAt_arctan (z / ε)).comp z hdiv).const_mul ε).congr_deriv ?_
  dsimp [psiRegDeriv2]
  field_simp [hε.ne', hpos.ne']

private lemma contDiff_psiReg {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (psiReg ε) := by
  have h1 : deriv (psiReg ε) = psiRegDeriv ε := by
    ext z
    exact (hasDerivAt_psiReg hε z).deriv
  have h2 : deriv (psiRegDeriv ε) = psiRegDeriv2 ε := by
    ext z
    exact (hasDerivAt_psiRegDeriv hε z).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_psiReg hε z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [h1, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_psiRegDeriv hε z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [h2, contDiff_zero]
  unfold psiRegDeriv2
  exact continuous_const.div (continuous_const.add ((continuous_id.div_const ε).pow 2))
    fun _ ↦ by positivity

private lemma abs_psiRegDeriv_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    |psiRegDeriv ε z| ≤ (Real.pi / 2) * ε := by
  unfold psiRegDeriv
  rw [abs_mul, abs_of_pos hε]
  have harc : |Real.arctan (z / ε)| ≤ Real.pi / 2 := by
    rw [abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  nlinarith

private lemma abs_psiReg_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    |psiReg ε z| ≤ (Real.pi / 2 + 1) * ε * |z| := by
  have hlog : Real.log (1 + (z / ε) ^ 2) ≤ 2 * |z / ε| := by
    have h1 : 1 + |z / ε| ≤ Real.exp |z / ε| := by
      linarith [Real.add_one_le_exp |z / ε|]
    have h2 : 1 + (z / ε) ^ 2 ≤ (1 + |z / ε|) ^ 2 := by
      rw [← sq_abs (z / ε)]
      nlinarith [abs_nonneg (z / ε)]
    have h3 : (1 + |z / ε|) ^ 2 ≤ Real.exp (2 * |z / ε|) := by
      rw [show 2 * |z / ε| = |z / ε| + |z / ε| by ring, Real.exp_add, ← sq]
      exact pow_le_pow_left₀ (by positivity) h1 2
    calc Real.log (1 + (z / ε) ^ 2)
        ≤ Real.log (Real.exp (2 * |z / ε|)) := Real.log_le_log (by positivity) (h2.trans h3)
      _ = 2 * |z / ε| := Real.log_exp _
  have harc : |Real.arctan (z / ε)| ≤ Real.pi / 2 := by
    rw [abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hlog_nn : 0 ≤ Real.log (1 + (z / ε) ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg (z / ε)])
  have ht1 : |z * ε * Real.arctan (z / ε)| ≤ (Real.pi / 2) * ε * |z| := by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    calc |z| * ε * |Real.arctan (z / ε)|
        ≤ |z| * ε * (Real.pi / 2) := mul_le_mul_of_nonneg_left harc (by positivity)
      _ = (Real.pi / 2) * ε * |z| := by ring
  have ht2 : |(ε ^ 2 / 2) * Real.log (1 + (z / ε) ^ 2)| ≤ ε * |z| := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hlog_nn]
    calc (ε ^ 2 / 2) * Real.log (1 + (z / ε) ^ 2)
        ≤ (ε ^ 2 / 2) * (2 * |z / ε|) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = ε * |z| := by
          rw [abs_div, abs_of_pos hε]
          field_simp [hε.ne']
  unfold psiReg
  calc |z * ε * Real.arctan (z / ε) - (ε ^ 2 / 2) * Real.log (1 + (z / ε) ^ 2)|
      ≤ |z * ε * Real.arctan (z / ε)| + |(ε ^ 2 / 2) * Real.log (1 + (z / ε) ^ 2)| :=
        abs_sub _ _
    _ ≤ (Real.pi / 2) * ε * |z| + ε * |z| := add_le_add ht1 ht2
    _ = (Real.pi / 2 + 1) * ε * |z| := by ring

/-! ### 3. Vanishing occupation time at `{Z_s = 0}` -/

/-- For `a₂ < a₁`, the strong solution `Z` of the Zvonkin-transformed Lipschitz Brownian SDE
spends zero Lebesgue time at `0` almost surely on every bounded interval `(0, N]`. -/
theorem ae_ne_zero_of_zvonkinSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a₁ a₂ z₀ : ℝ} (ha : a₂ < a₁)
    (hZ_sol : IsStrongBrownianSDESolution hW (fun _ ↦ z₀)
      (fun _ _ ↦ zvonkinTildeDrift a₁ a₂) (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)
      (strongBrownianSDESolution hW (fun _ ↦ z₀) (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
        (fun _ _ ↦ zvonkinTildeDiff a₁ a₂))) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 (N : ℝ≥0))),
      strongBrownianSDESolution hW (fun _ ↦ z₀) (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
        (fun _ _ ↦ zvonkinTildeDiff a₁ a₂) s ω ≠ 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z := strongBrownianSDESolution hW (fun _ ↦ z₀) (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
    (fun _ _ ↦ zvonkinTildeDiff a₁ a₂)
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_strongBrownianSDESolution hW _ _ _
  have hZ_ito : IsItoProcess ℱ W P Z (fun t ω ↦ zvonkinTildeDrift a₁ a₂ (Z t ω))
      (fun t ω ↦ zvonkinTildeDiff a₁ a₂ (Z t ω)) :=
    hZ_sol.isBrownianItoProcess.isItoProcess hcW hZ_pred
  let B_b : ℝ := |(a₁ + a₂) / 2| +
    max |(a₁ - a₂) / 2 + a₁ * (a₁ - a₂)| |(a₁ - a₂) / 2 - a₂ * (a₁ - a₂)|
  have hocc_zero (N : ℕ) :
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 (N : ℝ≥0))), Z s ω ≠ 0 := by
    let T : ℝ≥0 := (N : ℝ≥0)
    let occ : Ω → ℝ := fun ω ↦ ∫ s in Ioc 0 T, (if Z s ω = 0 then (1 : ℝ) else 0) ∂nnvolume
    have hZ_meas_prod : Measurable (Function.uncurry Z) :=
      (hZ_pred.mono ℱ.predictable_le_prod).measurable
    have hint_ind (ω : Ω) :
        IntegrableOn (fun s : ℝ≥0 ↦ if Z s ω = 0 then (1 : ℝ) else 0) (Ioc 0 T) nnvolume := by
      have h1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Ioc 0 T) nnvolume :=
        integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      refine h1.mono' ?_ (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      exact (Measurable.ite ((hZ_meas_prod.comp (measurable_id.prodMk measurable_const))
        (measurableSet_singleton 0)) measurable_const measurable_const).aestronglyMeasurable
    have hocc_meas : StronglyMeasurable occ := by
      have h_ind_meas : Measurable (fun p : ℝ × Ω ↦ if Z p.1.toNNReal p.2 =
        0 then (1 : ℝ) else 0) :=
        Measurable.ite
          ((hZ_meas_prod.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
            measurable_snd)) (measurableSet_singleton 0))
          measurable_const measurable_const
      have heq : occ = fun ω ↦ ∫ s in Ioc (0 : ℝ) (T : ℝ),
          (if Z s.toNNReal ω = 0 then (1 : ℝ) else 0) := by
        ext ω
        exact integral_Ioc_nnvolume_eq_real (fun s ↦ if Z s ω = 0 then (1 : ℝ) else 0) T
      rw [heq]
      exact StronglyMeasurable.integral_prod_left h_ind_meas.stronglyMeasurable
    have hocc_nn (ω : Ω) : 0 ≤ occ ω :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by split_ifs <;> norm_num
    have hocc_le (ω : Ω) : occ ω ≤ (T : ℝ) := by
      calc occ ω ≤ ∫ _ in Ioc 0 T, (1 : ℝ) ∂nnvolume :=
            setIntegral_mono_on (hint_ind ω)
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun s _ ↦ by split_ifs <;> norm_num
        _ = (T : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, mul_one]
    have hocc_int : Integrable occ P :=
      (integrable_const (T : ℝ)).mono' hocc_meas.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hocc_nn ω)]; exact hocc_le ω)
    have hZT_int : Integrable (fun ω ↦ |Z T ω|) P :=
      ((hZ_sol.memLp hcW T).integrable one_le_two).abs
    let C_bound : ℝ := 2 * ((Real.pi / 2 + 1) * ∫ ω, |Z T ω| ∂P +
      (Real.pi / 2 + 1) * |z₀| + (Real.pi / 2) * B_b * (T : ℝ))
    have h_eps_le {ε : ℝ} (hε : 0 < ε) : ∫ ω, occ ω ∂P ≤ C_bound * ε := by
      have hcomp := hZ_ito.comp_contDiff (contDiff_psiReg hε)
      have hderiv1 : deriv (psiReg ε) = psiRegDeriv ε := by
        ext z
        exact (hasDerivAt_psiReg hε z).deriv
      have hderiv2 : deriv (deriv (psiReg ε)) = psiRegDeriv2 ε := by
        rw [hderiv1]
        ext z
        exact (hasDerivAt_psiRegDeriv hε z).deriv
      let diff_ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦
        deriv (psiReg ε) (Z t ω) * zvonkinTildeDiff a₁ a₂ (Z t ω)
      have hdiff_bi : BrownianIntegrable ℱ P diff_ψ := by
        refine brownianIntegrable_of_bdd hcomp.locallyBrownianIntegrable_diff.isStronglyPredictable
          (C := (Real.pi / 2) * ε * (1 + (a₁ - a₂))) fun t ω ↦ ?_
        dsimp [diff_ψ]
        rw [hderiv1, abs_mul]
        have hσ_le : |zvonkinTildeDiff a₁ a₂ (Z t ω)| ≤ 1 + (a₁ - a₂) := by
          rw [zvonkinTildeDiff_def, abs_of_pos (zvonkinScaleDeriv_pos hK _)]
          exact zvonkinScaleDeriv_le hK _
        exact mul_le_mul (abs_psiRegDeriv_le hε _) hσ_le (abs_nonneg _) (by positivity)
      have hcb : Continuous (zvonkinTildeDrift a₁ a₂) := continuous_zvonkinTildeDrift ha
      have hcd : Continuous (psiRegDeriv ε) := by
        unfold psiRegDeriv
        exact continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const ε))
      have hc2 : Continuous (psiRegDeriv2 ε) := by
        unfold psiRegDeriv2
        exact continuous_const.div (continuous_const.add ((continuous_id.div_const ε).pow 2))
          fun _ ↦ by positivity
      have hcσ : Continuous (zvonkinTildeDiff a₁ a₂) := continuous_zvonkinTildeDiff ha
      have hint_drift (ω : Ω) : IntegrableOn (fun s : ℝ≥0 ↦
          deriv (psiReg ε) (Z s ω) * zvonkinTildeDrift a₁ a₂ (Z s ω)) (Ioc 0 T) nnvolume := by
        have h1 : IntegrableOn (fun _ : ℝ≥0 ↦ (Real.pi / 2) * ε * B_b) (Ioc 0 T) nnvolume :=
          integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
        refine h1.mono' ?_ (.of_forall fun s ↦ ?_)
        · have hm_Z : Measurable (fun s ↦ Z s ω) :=
            hZ_meas_prod.comp (measurable_id.prodMk measurable_const)
          rw [hderiv1]
          exact ((hcd.measurable.comp hm_Z).mul (hcb.measurable.comp hm_Z)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, hderiv1, abs_mul, zvonkinTildeDrift_def]
          exact mul_le_mul (abs_psiRegDeriv_le hε _) (abs_zvonkinBaseDrift_le a₁ a₂ _)
            (abs_nonneg _) (by positivity)
      have hint_diff (ω : Ω) : IntegrableOn (fun s : ℝ≥0 ↦
          (1 / 2 : ℝ) * deriv (deriv (psiReg ε)) (Z s ω) *
            (zvonkinTildeDiff a₁ a₂ (Z s ω)) ^ 2) (Ioc 0 T) nnvolume := by
        rw [hderiv2]
        have h1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 / 2 : ℝ) * 1 * (1 + (a₁ - a₂)) ^ 2)
            (Ioc 0 T) nnvolume :=
          integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
        refine h1.mono' ?_ (.of_forall fun s ↦ ?_)
        · have hm_Z : Measurable (fun s ↦ Z s ω) :=
            hZ_meas_prod.comp (measurable_id.prodMk measurable_const)
          exact ((measurable_const.mul (hc2.measurable.comp hm_Z)).mul
            ((hcσ.measurable.comp hm_Z).pow_const 2)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (by
            have hp : 0 ≤ psiRegDeriv2 ε (Z s ω) := by unfold psiRegDeriv2; positivity
            positivity)]
          have h2 : psiRegDeriv2 ε (Z s ω) ≤ 1 := by
            unfold psiRegDeriv2
            exact div_le_one_of_le₀ (by linarith [sq_nonneg (Z s ω / ε)]) (by positivity)
          have hσ2 : (zvonkinTildeDiff a₁ a₂ (Z s ω)) ^ 2 ≤ (1 + (a₁ - a₂)) ^ 2 := by
            rw [zvonkinTildeDiff_def]
            exact pow_le_pow_left₀ (zvonkinScaleDeriv_pos hK _).le (zvonkinScaleDeriv_le hK _) 2
          have hσ2' : (1 / 2 : ℝ) * psiRegDeriv2 ε (Z s ω) ≤ (1 / 2 : ℝ) * 1 := by linarith
          exact mul_le_mul hσ2' hσ2 (sq_nonneg _) (by positivity)
      have h_ineq_ae : ∀ᵐ ω ∂P,
          (1 / 2 : ℝ) * occ ω ≤
            psiReg ε (Z T ω) - psiReg ε z₀ +
              (Real.pi / 2) * ε * B_b * (T : ℝ) - hW.itoIntegral diff_ψ T ω := by
        filter_upwards [hcomp.eq_indist, hZ_sol.zero_ae_eq hcW,
          hW.localItoIntegral_eq_itoIntegral_indist hcW hdiff_bi] with ω hcompω hZ0 hloc
        have hcompT := hcompω T
        have hlocT : hW.localItoIntegral diff_ψ T ω = hW.itoIntegral diff_ψ T ω := hloc T
        have hZ0' : Z 0 ω = z₀ := hZ0
        rw [hlocT, hZ0'] at hcompT
        have h_occ_le : (1 / 2 : ℝ) * occ ω ≤
            ∫ s in Ioc 0 T, (1 / 2 : ℝ) * deriv (deriv (psiReg ε)) (Z s ω) *
              (zvonkinTildeDiff a₁ a₂ (Z s ω)) ^ 2 ∂nnvolume := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on ((hint_ind ω).const_mul _) (hint_diff ω) measurableSet_Ioc
            fun s _ ↦ ?_
          rw [hderiv2]
          by_cases hZs : Z s ω = 0
          · simp only [hZs, ↓reduceIte, mul_one, psiRegDeriv2, zero_div, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, add_zero, div_one]
            rw [zvonkinTildeDiff_def]
            have hσ1 : 1 ≤ zvonkinScaleDeriv (a₁ - a₂) (zvonkinInv (a₁ - a₂) 0) :=
              one_le_zvonkinScaleDeriv hK _
            have hσsq : 1 ≤ zvonkinScaleDeriv (a₁ - a₂) (zvonkinInv (a₁ - a₂) 0) ^ 2 :=
              one_le_pow₀ hσ1
            linarith
          · simp only [hZs, ↓reduceIte, mul_zero]
            have hp : 0 ≤ psiRegDeriv2 ε (Z s ω) := by unfold psiRegDeriv2; positivity
            positivity
        have h_drift_le : -((Real.pi / 2) * ε * B_b * (T : ℝ)) ≤
            ∫ s in Ioc 0 T,
              deriv (psiReg ε) (Z s ω) * zvonkinTildeDrift a₁ a₂ (Z s ω) ∂nnvolume := by
          have hint1 : IntegrableOn (fun _ : ℝ≥0 ↦ -((Real.pi / 2) * ε * B_b))
              (Ioc 0 T) nnvolume :=
            integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
          calc -((Real.pi / 2) * ε * B_b * (T : ℝ))
              = ∫ _ in Ioc 0 T, -((Real.pi / 2) * ε * B_b) ∂nnvolume := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                  ENNReal.coe_toReal]
                ring
            _ ≤ ∫ s in Ioc 0 T,
                  deriv (psiReg ε) (Z s ω) * zvonkinTildeDrift a₁ a₂ (Z s ω) ∂nnvolume := by
                refine setIntegral_mono_on hint1 (hint_drift ω) measurableSet_Ioc fun s _ ↦ ?_
                rw [hderiv1]
                have hab : |psiRegDeriv ε (Z s ω) * zvonkinTildeDrift a₁ a₂ (Z s ω)| ≤
                    (Real.pi / 2) * ε * B_b := by
                  rw [abs_mul, zvonkinTildeDrift_def]
                  exact mul_le_mul (abs_psiRegDeriv_le hε _) (abs_zvonkinBaseDrift_le a₁ a₂ _)
                    (abs_nonneg _) (by positivity)
                exact (abs_le.mp hab).1
        rw [integral_add (hint_drift ω) (hint_diff ω)] at hcompT
        linarith
      have hpsiZT_int : Integrable (fun ω ↦ psiReg ε (Z T ω)) P := by
        refine (hZT_int.const_mul ((Real.pi / 2 + 1) * ε)).mono' ?_ (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_psiReg_le hε _).trans_eq (by ring))
        exact ((contDiff_psiReg hε).continuous.measurable.comp
          (hZ_meas_prod.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      have hI_int : Integrable (fun ω ↦ hW.itoIntegral diff_ψ T ω) P :=
        (hW.memLp_itoIntegral hcW hdiff_bi T).integrable one_le_two
      have hrhs_int : Integrable (fun ω ↦ psiReg ε (Z T ω) - psiReg ε z₀ +
          (Real.pi / 2) * ε * B_b * (T : ℝ) - hW.itoIntegral diff_ψ T ω) P :=
        ((hpsiZT_int.sub (integrable_const _)).add (integrable_const _)).sub hI_int
      have hint_ineq := integral_mono_ae (hocc_int.const_mul (1 / 2 : ℝ)) hrhs_int h_ineq_ae
      have hint_rhs : ∫ ω, (psiReg ε (Z T ω) - psiReg ε z₀ +
            (Real.pi / 2) * ε * B_b * (T : ℝ) - hW.itoIntegral diff_ψ T ω) ∂P =
          (∫ ω, psiReg ε (Z T ω) ∂P) - psiReg ε z₀ + (Real.pi / 2) * ε * B_b * (T : ℝ) := by
        have h1 : ∫ ω, (psiReg ε (Z T ω) - psiReg ε z₀ +
              (Real.pi / 2) * ε * B_b * (T : ℝ) - hW.itoIntegral diff_ψ T ω) ∂P =
            (∫ ω, (psiReg ε (Z T ω) - psiReg ε z₀ +
              (Real.pi / 2) * ε * B_b * (T : ℝ)) ∂P) -
            ∫ ω, hW.itoIntegral diff_ψ T ω ∂P :=
          integral_sub
            ((hpsiZT_int.sub (integrable_const _)).add (integrable_const _)) hI_int
        have h2 : ∫ ω, (psiReg ε (Z T ω) - psiReg ε z₀ +
              (Real.pi / 2) * ε * B_b * (T : ℝ)) ∂P =
            (∫ ω, (psiReg ε (Z T ω) - psiReg ε z₀) ∂P) +
            ∫ _ : Ω, (Real.pi / 2) * ε * B_b * (T : ℝ) ∂P :=
          integral_add (hpsiZT_int.sub (integrable_const _)) (integrable_const _)
        have h3 : ∫ ω, (psiReg ε (Z T ω) - psiReg ε z₀) ∂P =
            (∫ ω, psiReg ε (Z T ω) ∂P) - ∫ _ : Ω, psiReg ε z₀ ∂P :=
          integral_sub hpsiZT_int (integrable_const _)
        rw [h1, h2, h3, hW.integral_itoIntegral_eq_zero hcW hdiff_bi T, sub_zero,
          integral_const, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_smul, one_smul]
      rw [integral_const_mul, hint_rhs] at hint_ineq
      have hpsi1 : ∫ ω, psiReg ε (Z T ω) ∂P ≤ (Real.pi / 2 + 1) * ε * ∫ ω, |Z T ω| ∂P := by
        calc ∫ ω, psiReg ε (Z T ω) ∂P
            ≤ ∫ ω, (Real.pi / 2 + 1) * ε * |Z T ω| ∂P :=
              integral_mono hpsiZT_int (hZT_int.const_mul _) fun ω ↦
                (le_abs_self _).trans (abs_psiReg_le hε _)
          _ = (Real.pi / 2 + 1) * ε * ∫ ω, |Z T ω| ∂P := integral_const_mul _ _
      have hpsi0 : -psiReg ε z₀ ≤ (Real.pi / 2 + 1) * ε * |z₀| :=
        (neg_le_abs _).trans (abs_psiReg_le hε z₀)
      dsimp [C_bound]
      linarith
    have hocc_int_zero : ∫ ω, occ ω ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg hocc_nn)
      by_contra hpos
      push Not at hpos
      have hC_nn : 0 ≤ C_bound := by
        dsimp [C_bound]
        have h1 : 0 ≤ ∫ ω, |Z T ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
        have h2 : 0 ≤ B_b := by dsimp [B_b]; positivity
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        positivity
      have hC_pos : 0 < C_bound + 1 := by linarith
      set ε := (∫ ω, occ ω ∂P) / (2 * (C_bound + 1))
      have hε : 0 < ε := div_pos hpos (by positivity)
      have hle := h_eps_le hε
      have hlt : C_bound * ε < ∫ ω, occ ω ∂P := by
        dsimp [ε]
        calc C_bound * ((∫ ω, occ ω ∂P) / (2 * (C_bound + 1)))
            ≤ (C_bound + 1) * ((∫ ω, occ ω ∂P) / (2 * (C_bound + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hpos.le (by positivity))
          _ = (∫ ω, occ ω ∂P) / 2 := by field_simp [hC_pos.ne']
          _ < ∫ ω, occ ω ∂P := half_lt_self hpos
      linarith
    have hocc_ae0 : ∀ᵐ ω ∂P, occ ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall hocc_nn) hocc_int).mp hocc_int_zero
    filter_upwards [hocc_ae0] with ω hω
    have hae_s : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)),
        (if Z s ω = 0 then (1 : ℝ) else 0) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun s ↦ by split_ifs <;> norm_num)
        (hint_ind ω)).mp hω
    filter_upwards [hae_s] with s hs
    intro hZs
    simp [hZs] at hs
  exact ae_all_iff.mpr hocc_zero

end Papers.arxiv_2512_15296
