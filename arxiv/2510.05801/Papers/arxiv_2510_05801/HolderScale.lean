module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import PaperLib.Analysis.Holder.Integral.Embedding
public import Papers.arxiv_2510_05801.DyadicBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hölder Scale Comparison, `β → ∞` Limit on `[0, 1]`, and the Logarithmic Test Function

Convergence of the integral-Hölder seminorm on `unitInterval` as `β → ∞`, exact scale comparison
between integral-Hölder spaces `J_{α, β}[0, 1]` and classical Hölder classes `C^γ[0, 1]`
(`HolderWith` strict inclusion `C^γ[0, 1] ⊊ J_{α, β}[0, 1]` for `α < γ ≤ 1`,
`J_{α, β}[0, 1] ⊊ C^α[0, 1]`, and subcritical counterexample for `0 < γ ≤ α < 1`), and
non-membership of the logarithmic test function `t ↦ (1 - ln t)⁻¹` in `J_{α, β}[0, 1]` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_05801.tendsto_integralHolderSemiNorm_atTop`: convergence of
  `IntegralHolder.integralHolderSemiNorm α β x` on `unitInterval` to
  `sSup {x.modulusOfContinuity σ / σ ^ α : 0 < σ ≤ 1}` as `β → ∞`.
* `Papers.arxiv_2510_05801.holderScale_strict_inclusion`,
  `Papers.arxiv_2510_05801.integralHolder_strict_subset_holderAlpha`,
  `Papers.arxiv_2510_05801.counterexample_remark3_subcritical`: exact strict-inclusion chain
  `C^γ[0, 1] ⊊ J_{α, β}[0, 1] ⊊ C^α[0, 1]` for `0 < α < γ ≤ 1`, and subcritical counterexample
  refuting `C^γ[0, 1] ⊆ J_{α, β}[0, 1]` when `0 < γ ≤ α < 1`.
* `Papers.arxiv_2510_05801.continuous_logTestFun`, `Papers.arxiv_2510_05801.logTestFun`,
  `Papers.arxiv_2510_05801.not_holder_logTestFun`,
  `Papers.arxiv_2510_05801.not_memIntegralHolder_logTestFun`: the logarithmic test function
  `t ↦ (1 - ln t)⁻¹` (`0` at `t = 0`), its failure to be `α`-Hölder for any `α > 0`, and its
  resulting non-membership in `J_{α, β}[0, 1]`.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`):
  * Remark 2 (lines 147–157): `Papers.arxiv_2510_05801.tendsto_integralHolderSemiNorm_atTop`.
  * Remark 3 (lines 159–161): `Papers.arxiv_2510_05801.holderScale_strict_inclusion`,
    `Papers.arxiv_2510_05801.integralHolder_strict_subset_holderAlpha`,
    `Papers.arxiv_2510_05801.counterexample_remark3_subcritical`.
  * `\eqref{eqn:NumericalLogarithm}` (Section 4.1, lines 788–792):
    `Papers.arxiv_2510_05801.logTestFun`, `Papers.arxiv_2510_05801.not_holder_logTestFun`,
    `Papers.arxiv_2510_05801.not_memIntegralHolder_logTestFun`.

## Formalization Notes

* In `arXiv:2510.05801v1`, Remark 3 (lines 159–161) states that `J_{α, β}[0, 1]` is strictly larger
  than `H_γ[0, 1]` for any `0 < γ < 1`; for `0 < γ ≤ α < 1`, `counterexample_remark3_subcritical`
  exhibits `t ↦ t ^ γ ∈ H_γ[0, 1] \ J_{α, β}[0, 1]`, while `holderScale_strict_inclusion` and
  `integralHolder_strict_subset_holderAlpha` establish `H_γ[0, 1] ⊊ J_{α, β}[0, 1] ⊊ H_α[0, 1]`
  for `0 < α < γ ≤ 1`.
* In `arXiv:2510.05801v1`, Section 4.1 (line 789, `\eqref{eqn:NumericalLogarithm}`) states that
  `x(t) = (ln(e / t))⁻¹ = (1 - ln t)⁻¹` belongs to `J_{α, β}[0, 1]` without being Hölder; because
  `J_{α, β}[0, 1]` embeds into `C^α[0, 1]`, `not_holder_logTestFun` and
  `not_memIntegralHolder_logTestFun` show that `logTestFun` belongs to `J_{α, β}[0, 1]` for no
  exponents `0 < α ≤ 1`, `α ≤ β`.
-/

public section

namespace Papers.arxiv_2510_05801

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### `β → ∞` Seminorm Limit and Classical Hölder Scale Comparison on `[0, 1]` -/

section HolderScaleComparison

/-- On `unitInterval`, whenever `x : C(unitInterval, ℝ)` belongs to `J_{α, β₀}[0, 1]` (`0 < α ≤ β₀`)
and has bounded `α`-Hölder difference quotients `x.modulusOfContinuity σ / σ ^ α` on `(0, 1]`,
`IntegralHolder.integralHolderSemiNorm α β x` converges as `β → ∞` to
`sSup {x.modulusOfContinuity σ / σ ^ α : 0 < σ ≤ 1}`. -/
theorem tendsto_integralHolderSemiNorm_atTop {α β₀ : ℝ} (hα : 0 < α) (hαβ₀ : α ≤ β₀)
    (x : C(unitInterval, ℝ)) (hmem : IntegralHolder.MemIntegralHolder α β₀ x)
    (hbdd : BddAbove ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 1)) :
    Tendsto (fun β ↦ IntegralHolder.integralHolderSemiNorm α β x)
      atTop (𝓝 (sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 1))) := by
  rw [IntegralHolder.memIntegralHolder_iff, IntegralHolder.integralHolderFunctional_def,
    IntegralHolder.integralHolderFunctionalOn_def] at hmem
  simpa only [IntegralHolder.integralHolderSemiNorm_def,
    IntegralHolder.integralHolderFunctional_def,
    IntegralHolder.integralHolderFunctionalOn_def] using
    tendsto_integralHolderSemiNormOn_atTop zero_lt_one x hα hαβ₀ hmem hbdd

/-- Supercritical Hölder strict inclusion (`0 < α < γ ≤ 1`, `α ≤ β`): every `γ`-Hölder continuous
map `x : C(unitInterval, ℝ)` belongs to `J_{α, β}[0, 1]`, and there exists a function in
`J_{α, β}[0, 1]` that is not `γ`-Hölder continuous for any constant. -/
theorem holderScale_strict_inclusion {α β γ : ℝ} (hα0 : 0 < α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    (hαβ : α ≤ β) :
    (∀ (C : ℝ≥0) (x : C(unitInterval, ℝ)),
        HolderWith C ⟨γ, (hα0.trans hαγ).le⟩ x → IntegralHolder.MemIntegralHolder α β x) ∧
      (∃ x : C(unitInterval, ℝ),
        IntegralHolder.MemIntegralHolder α β x ∧
          ∀ C : ℝ≥0, ¬ HolderWith C ⟨γ, (hα0.trans hαγ).le⟩ x) := by
  refine ⟨fun C x hC ↦ ?_,
    IntegralHolder.exists_memIntegralHolder_not_holderWith hα0 hαγ hγ1 hαβ⟩
  refine IntegralHolder.memIntegralHolder_of_modulus_le_rpow (L := (C : ℝ)) hα0 hαγ hαβ
    fun σ hσ ↦ ?_
  refine (x.modulusOfContinuity_le_iff hσ.1.le
    (mul_nonneg C.2 (Real.rpow_nonneg hσ.1.le γ))).mpr fun t s hts ↦ ?_
  exact (hC.dist_le t s).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hts (hα0.trans hαγ).le) C.2)

/-- Critical-exponent strict embedding (`0 < α ≤ 1`, `α ≤ β`): every function in `J_{α, β}[0, 1]`
is `α`-Hölder continuous, while `t ↦ t ^ α` is `α`-Hölder continuous with constant `1` yet does not
belong to `J_{α, β}[0, 1]`. -/
theorem integralHolder_strict_subset_holderAlpha {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α ≤ β) :
    (∀ x : C(unitInterval, ℝ),
        IntegralHolder.MemIntegralHolder α β x → ∃ C : ℝ≥0, HolderWith C ⟨α, hα0.le⟩ x) ∧
      (∃ x : C(unitInterval, ℝ),
        HolderWith 1 ⟨α, hα0.le⟩ x ∧ ¬ IntegralHolder.MemIntegralHolder α β x) :=
  ⟨fun _ hx ↦ ⟨_, IntegralHolder.holderWith_of_memIntegralHolder hα0 hαβ hx⟩,
    IntegralHolder.exists_holderWith_not_memIntegralHolder hα0 le_rfl hα1 hαβ⟩

/-- Subcritical counterexample (`0 < γ ≤ α < 1`, `α ≤ β`): `0 < γ < 1`, yet there exists
`x : C(unitInterval, ℝ)` satisfying `HolderWith 1 ⟨γ, _⟩ x` that does not belong to
`J_{α, β}[0, 1]`, refuting the inclusion `C^γ[0, 1] ⊆ J_{α, β}[0, 1]` for `γ ≤ α`. -/
theorem counterexample_remark3_subcritical {α β γ : ℝ} (hγ0 : 0 < γ) (hγα : γ ≤ α)
    (hα1 : α < 1) (hαβ : α ≤ β) :
    (0 < γ ∧ γ < 1) ∧
      ∃ x : C(unitInterval, ℝ),
        HolderWith 1 ⟨γ, hγ0.le⟩ x ∧ ¬ IntegralHolder.MemIntegralHolder α β x :=
  ⟨⟨hγ0, hγα.trans_lt hα1⟩,
    IntegralHolder.exists_holderWith_not_memIntegralHolder hγ0 hγα hα1.le hαβ⟩

end HolderScaleComparison

/-! ### Logarithmic Test Function Analysis -/

section LogarithmicTestFunction

/-- Continuity of the logarithmic test function `t ↦ if t = 0 then 0 else (1 - ln t)⁻¹` on
`unitInterval`. -/
theorem continuous_logTestFun :
    Continuous
      (fun t : unitInterval ↦ if (t : ℝ) = 0 then (0 : ℝ) else (1 - Real.log (t : ℝ))⁻¹) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rcases eq_or_ne (t₀ : ℝ) 0 with ht0 | ht_ne
  · have ht0_eq : t₀ = 0 := Subtype.ext ht0; subst ht0_eq
    rw [Metric.continuousAt_iff]; intro ε hε
    let δ : ℝ := Real.exp (-(1 / ε))
    refine ⟨δ, Real.exp_pos _, fun t ht ↦ ?_⟩
    simp only [Icc.coe_zero, ↓reduceIte, Real.dist_eq, sub_zero]
    rcases eq_or_ne (t : ℝ) 0 with htz | htz
    · simp [htz, hε]
    · simp only [htz, ↓reduceIte]
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm htz)
      have ht_lt : (t : ℝ) < δ := by simpa [Subtype.dist_eq, abs_of_pos ht_pos] using ht
      have hlog_lt : Real.log (t : ℝ) < -(1 / ε) := by simpa [δ] using Real.log_lt_log ht_pos ht_lt
      have hden_gt : 1 / ε < 1 - Real.log (t : ℝ) := by linarith
      rw [abs_of_pos (inv_pos.mpr ((one_div_pos.mpr hε).trans hden_gt))]
      simpa only [one_div, inv_inv] using inv_strictAnti₀ (one_div_pos.mpr hε) hden_gt
  · have ht_pos : 0 < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (Ne.symm ht_ne)
    have hden_ne : 1 - Real.log (t₀ : ℝ) ≠ 0 := by linarith [Real.log_nonpos ht_pos.le t₀.2.2]
    have hcont_at : ContinuousAt (fun t : unitInterval ↦ (1 - Real.log (t : ℝ))⁻¹) t₀ :=
      ((continuousAt_const.sub
        ((Real.continuousAt_log ht_ne).comp continuous_subtype_val.continuousAt)).inv₀ hden_ne)
    refine hcont_at.congr ?_
    filter_upwards [(isOpen_ne.preimage continuous_subtype_val).mem_nhds ht_ne] with t ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm

/-- Continuous logarithmic test function `t ↦ (ln(e / t))⁻¹ = (1 - ln t)⁻¹` on `unitInterval`
(with `logTestFun 0 = 0`). -/
noncomputable def logTestFun : C(unitInterval, ℝ) :=
  ⟨fun t ↦ if (t : ℝ) = 0 then 0 else (1 - Real.log (t : ℝ))⁻¹, continuous_logTestFun⟩

theorem logTestFun_def :
    logTestFun = ⟨fun t ↦ if (t : ℝ) = 0 then 0 else (1 - Real.log (t : ℝ))⁻¹,
      continuous_logTestFun⟩ := by rfl

@[simp, grind =] theorem logTestFun_apply (t : unitInterval) :
    logTestFun t = if (t : ℝ) = 0 then 0 else (1 - Real.log (t : ℝ))⁻¹ := by rfl

/-- `logTestFun` vanishes at `0 : unitInterval`. -/
theorem logTestFun_zero : logTestFun 0 = 0 := by simp

/-- For `t : unitInterval` with `0 < (t : ℝ)`, `logTestFun t = (1 - Real.log t)⁻¹`. -/
theorem logTestFun_of_pos {t : unitInterval} (ht : 0 < (t : ℝ)) :
    logTestFun t = (1 - Real.log (t : ℝ))⁻¹ := by simp [ht.ne']

/-- For every `α > 0` and constant `C : ℝ`, `logTestFun` violates the `α`-Hölder bound at `0`:
there exists `t ∈ [0, 1]` with `C * t ^ α < |logTestFun t - logTestFun 0|`. -/
theorem not_holder_logTestFun {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ t : unitInterval, C * (t : ℝ) ^ α < |logTestFun t - logTestFun 0| := by
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  let k : ℝ := 8 * M / α ^ 2 + 1
  have hk1 : 1 < k := by
    dsimp only [k]; linarith [div_pos (by positivity : 0 < 8 * M) (sq_pos_of_pos hα)]
  let t : unitInterval := ⟨Real.exp (-k),
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩⟩
  refine ⟨t, ?_⟩
  have hval : |logTestFun t - logTestFun 0| = (1 + k)⁻¹ := by
    rw [logTestFun_of_pos (Real.exp_pos (-k)), logTestFun_zero, sub_zero]
    dsimp only [t]
    rw [Real.log_exp, sub_neg_eq_add, abs_of_pos (inv_pos.mpr (by linarith))]
  have ht_rpow : (t : ℝ) ^ α = (Real.exp (k * α))⁻¹ := by
    dsimp only [t]; rw [← Real.exp_mul, neg_mul, Real.exp_neg]
  let u : ℝ := k * α / 2
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hexp_ge : (1 + u) ^ 2 ≤ Real.exp (k * α) := by
    calc (1 + u) ^ 2 ≤ (Real.exp u) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) 2
      _ = Real.exp (2 * u) := by rw [sq, ← Real.exp_add]; ring_nf
      _ = Real.exp (k * α) := by congr 1; dsimp only [u]; ring
  have hkα_gt : 8 * M < k * α ^ 2 := by
    have h1 : (8 * M / α ^ 2) * α ^ 2 = 8 * M := div_mul_cancel₀ _ (sq_pos_of_pos hα).ne'
    dsimp only [k]; nlinarith [sq_pos_of_pos hα]
  have hlt : M * (1 + k) < Real.exp (k * α) := by
    have hu_sq : 4 * u ^ 2 = k * (k * α ^ 2) := by dsimp only [u]; ring
    exact (by nlinarith [hk1, hM1, hu_pos, hkα_gt, hu_sq] :
      M * (1 + k) < (1 + u) ^ 2).trans_le hexp_ge
  have hM_lt : M * (Real.exp (k * α))⁻¹ < (1 + k)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by linarith)]
    linarith
  rw [hval, ht_rpow]
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1)
    (inv_nonneg.mpr (Real.exp_nonneg _))).trans_lt hM_lt

/-- For every integral-Hölder exponent pair `[IntegralHolder.IsIntegralHolderExponent α β]`
(`0 < α ≤ 1`, `α ≤ β`), `logTestFun` does not belong to `J_{α, β}[0, 1]`. -/
theorem not_memIntegralHolder_logTestFun {α β : ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] :
    ¬ IntegralHolder.MemIntegralHolder α β logTestFun := by
  intro hmem
  have hα0 : 0 < α := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hαβ : α ≤ β := IntegralHolder.IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β)
  let C : ℝ :=
    IntegralHolder.embeddingConst α β * IntegralHolder.integralHolderSemiNorm α β logTestFun
  obtain ⟨t, ht_gt⟩ := not_holder_logTestFun hα0 C
  have ht_le : |logTestFun t - logTestFun 0| ≤ C * (t : ℝ) ^ α := by
    rcases eq_or_ne (t : ℝ) 0 with htz | htz
    · have ht0 : t = 0 := Subtype.ext htz; subst ht0; simp [Real.zero_rpow hα0.ne']
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm htz)
      have hdist : dist t 0 ≤ (t : ℝ) := by simp [Subtype.dist_eq, abs_of_pos ht_pos]
      have hmod := ContinuousMap.dist_le_modulusOfContinuity (γ := logTestFun) ht_pos.le hdist
      rw [Real.dist_eq] at hmod
      exact hmod.trans (IntegralHolder.modulusOfContinuity_le_rpow_of_memIntegralHolder hα0 hαβ hmem
        ⟨ht_pos, t.2.2⟩)
  exact not_le_of_gt ht_gt ht_le

end LogarithmicTestFunction

end Papers.arxiv_2510_05801
