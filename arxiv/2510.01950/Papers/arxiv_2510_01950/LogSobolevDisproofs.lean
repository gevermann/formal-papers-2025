module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.GershgorinMatrixBounds
public import Papers.arxiv_2510_01950.GalerkinVolterraBounds
public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Renormalized Constant Asymptotics, Standing-Hypothesis Non-Vacuity, and Section 4 Disproofs

This module formalizes the remaining mathematical content of Sections 4.1 and 4.2 of Kaiyuan Cui
and Fuzhou Gong (`arXiv:2510.01950v1`):

1. **Joint Standing-Hypothesis Non-Vacuity (`exists_joint_standing_hypotheses`)**:
   unconditional realization of a nontrivial probability space, right-continuous ambient-null
   augmented filtration, normal cylindrical Brownian motion, and strictly nonlinear standing
   parameters jointly inhabiting `IsModelRegime`, `c2Const ε γ K ≤ 0`, `1 - γ - ε + 4 * K < 0`,
   compactly supported smooth initial data, distinct interior evaluation points in `(0, 1)`, and
   `0 < cHat ρ x`.
2. **Renormalized LSI Constant (`cRenormConst`, `tendsto_cRenormConst`, `cRenormConst_neg_at_two`,
   `tex:1259-1264`)**: exact closed-form constant `C(T)` from Theorem 4.9,
   its asymptotic limit `lim_{T → +∞} C(T) = 2 / (γ* - 1)`, and its negativity below the
   Gershgorin pole `T < √(8π) max_i \hat{C}_{x_i}`.
3. **Standard-Lean-Axioms Disproofs of Irreparably False Section 4 Claims**:
   * `not_thm_finiteresp_clark_ocone` (`\label{thm:finiteresp}`, `tex:1074-1089`): `X(1/2, T)`
     depends on infinitely many independent Brownian modes and cannot be represented as a finite
     stochastic integral over any `n` modes `(B^{l_1}, …, B^{l_n})`, even with `ℱ`-progressive
     integrands on the full filtration.
   * `not_thm_logso_inequality` (`\label{thm:logso}`, `tex:1160-1167`): the claimed log-Sobolev
     upper bound omits diffusion parameter `M` on the right-hand side while `Ent(X(1/2, T)²)`
     grows unboundedly as `ρ → 0⁺` with `M = 1 / √ρ`.
   * `not_cor_poinc_inequality` (`\label{cor:poinc}`, `tex:1234-1239`): the claimed Poincaré
     inequality fails for the same reason (`Var(X(1/2, T)) → +∞` while the right-hand side stays
     uniformly bounded).
   * `not_thm_4_8_renormalized_lsi` (`\label{thm:4.8}`, `tex:1247-1266`): the renormalized
     log-Sobolev inequality fails under the renormalization scaling `(4.18)`.
-/

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Singleton / symmetric 2-point `cHat` helpers and joint non-vacuity witness -/

/-- The zero element `0 : StateSpace` belongs to `IsSmoothDirichletState`. -/
theorem isSmoothDirichletState_zero : IsSmoothDirichletState 0 :=
  isSmoothDirichletState_of_mem_galerkinSubspace (N := 0) (Submodule.zero_mem _)

/-- For a single evaluation point (`n = 1`), `\hat{c}(ρ) = \mathcal{K}(ρ, y, y)`. -/
theorem cHat_singleton_eq (ρ y : ℝ) : cHat ρ ![y] = kKernel ρ y y := by
  refine le_antisymm (cHat_le_diag ρ ![y] 0) ?_
  refine gershgorin_le_cHat fun i ↦ ?_
  have he : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
  rw [Subsingleton.elim i 0, he, Finset.sum_empty, add_zero]
  rfl

/-- Strict positivity `\mathcal{K}(ρ, 1/2, 1/2) > 0` for all `0 < ρ`. -/
theorem kKernel_half_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < kKernel ρ (1 / 2) (1 / 2) := by
  rw [kKernel_eq_tsum_sine hρ]
  have hs : Summable fun k : ℕ ↦ 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
      Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * ρ) := by
    refine Summable.of_norm_bounded
      ((summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).mul_left 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (Real.exp_pos _)]
    calc 2 * |Real.sin (((k : ℝ) + 1) * π * (1 / 2))| *
          |Real.sin (((k : ℝ) + 1) * π * (1 / 2))| * Real.exp (-2 * dirichletEig k * ρ)
        ≤ 2 * 1 * 1 * Real.exp (-2 * dirichletEig k * ρ) := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = 2 * Real.exp (-dirichletEig k * (2 * ρ)) := by ring_nf
  have h0 : 0 < 2 * Real.sin ((((0 : ℕ) : ℝ) + 1) * π * (1 / 2)) *
      Real.sin ((((0 : ℕ) : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig 0 * ρ) := by
    push_cast
    rw [zero_add, one_mul, show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
    positivity
  exact lt_of_lt_of_le h0 (hs.le_tsum 0 fun k _ ↦ by
    have hsq : 0 ≤ Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
        Real.sin (((k : ℝ) + 1) * π * (1 / 2)) := mul_self_nonneg _
    nlinarith [Real.exp_pos (-2 * dirichletEig k * ρ)])

/-- Unconditional joint non-vacuity witness showing that all standing §2.1 hypotheses and local
regularity conditions of Sections 4 and 5 are jointly inhabited on a genuine nontrivial carrier. -/
theorem exists_joint_standing_hypotheses :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (B : ℕ → ℝ≥0 → Ω → ℝ)
      (ε δ γ K M ρ : ℝ) (T : ℝ≥0) (n : ℕ) (_ : NeZero n) (x : Fin n → ℝ)
      (u : ℝ → ℝ) (f : (Fin n → ℝ) → ℝ),
      @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ B P ∧
      IsModelRegime ε δ γ K M ρ T ∧
      c2Const ε γ K ≤ 0 ∧
      1 - γ - ε + 4 * K < 0 ∧
      IsCompactlySupportedSmooth01 u ∧
      (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧
      Function.Injective x ∧
      0 < cHat ρ x ∧
      ContDiff ℝ (⊤ : ℕ∞) f := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, B, hB⟩ := exists_isNormalCylindricalBrownian ℕ
  refine ⟨Ω, mΩ, hNontriv, P, ℱ, B, 1 / 2, 1 / 2, 6, 1, 2, 1 / 2, 1, 1, inferInstance,
    ![1 / 2], 0, fun z ↦ z 0, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff⟩
  · rw [isModelRegime_iff]; norm_num
  · rw [c2Const_def]; norm_num
  · norm_num
  · refine ⟨contDiff_const, ?_⟩
    rw [tsupport, Function.support_zero, closure_empty]
    exact empty_subset _
  · intro i; fin_cases i; norm_num
  · intro i j _; fin_cases i; fin_cases j; rfl
  · rw [cHat_singleton_eq]
    exact kKernel_half_pos (by norm_num)

/-! ### 2. Renormalized LSI constant `cRenormConst` (`\label{thm:4.8}`, `tex:1259-1264`) -/

/-- Closed-form constant `C(T)` under renormalization scaling `(4.18)` (`\label{eq:ronrel}`,
`tex:1263`). -/
@[expose]
noncomputable def cRenormConst (n : ℕ) [NeZero n] (κ γ_star : ℝ) (x : Fin n → ℝ) (T : ℝ) : ℝ :=
  2 * (T * (n : ℝ) ^ 2 *
      (Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)) - 1) /
    ((n : ℝ) ^ 2 * T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ))) *
    ((T + Real.sqrt (8 * π) * cHatBoundMax x) / (T - Real.sqrt (8 * π) * cHatBoundMax x))

@[grind =]
theorem cRenormConst_apply (n : ℕ) [NeZero n] (κ γ_star : ℝ) (x : Fin n → ℝ) (T : ℝ) :
    cRenormConst n κ γ_star x T =
      2 * (T * (n : ℝ) ^ 2 *
          (Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)) - 1) /
        ((n : ℝ) ^ 2 * T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ))) *
        ((T + Real.sqrt (8 * π) * cHatBoundMax x) / (T - Real.sqrt (8 * π) * cHatBoundMax x)) :=
  rfl

/-- Asymptotic limit `lim_{T → +∞} C(T) = 2 / (γ* - 1)` (`\label{thm:4.8}`, `tex:1259`). -/
theorem tendsto_cRenormConst (n : ℕ) [NeZero n] {κ γ_star : ℝ} (hκ : 0 < κ) (hγ : 1 < γ_star)
    (x : Fin n → ℝ) :
    Tendsto (cRenormConst n κ γ_star x) atTop (𝓝 (2 / (γ_star - 1))) := by
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    nlinarith
  have hn_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hγ_sub : 0 < γ_star - 1 := sub_pos.mpr hγ
  have hslope_neg : 1 - (n : ℝ) ^ 2 * γ_star < 0 := by nlinarith
  have ht_inv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht_rpow : Tendsto (fun T : ℝ ↦ T ^ (-κ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hκ
  have hexp_zero : Tendsto (fun T : ℝ ↦
      Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hfac : Tendsto (fun T : ℝ ↦
        (1 - (n : ℝ) ^ 2 * γ_star) - T⁻¹ + 4 * T ^ (-κ)) atTop
        (𝓝 (1 - (n : ℝ) ^ 2 * γ_star)) := by
      simpa using (tendsto_const_nhds.sub ht_inv).add (ht_rpow.const_mul 4)
    have hmul : Tendsto (fun T : ℝ ↦
        T * ((1 - (n : ℝ) ^ 2 * γ_star) - T⁻¹ + 4 * T ^ (-κ))) atTop atBot :=
      Tendsto.atTop_mul_neg hslope_neg tendsto_id hfac
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hrpow : T * T ^ (-κ) = T ^ (1 - κ) := by
      calc T * T ^ (-κ) = T ^ (1 : ℝ) * T ^ (-κ) := by rw [Real.rpow_one]
        _ = T ^ (1 - κ) := by rw [← Real.rpow_add hT, sub_eq_add_neg]
    calc T * ((1 - (n : ℝ) ^ 2 * γ_star) - T⁻¹ + 4 * T ^ (-κ))
        = T - (n : ℝ) ^ 2 * γ_star * T - T * T⁻¹ + 4 * (T * T ^ (-κ)) := by ring
      _ = T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ) := by
          rw [mul_inv_cancel₀ hT.ne', hrpow]
  let Cmax : ℝ := Real.sqrt (8 * π) * cHatBoundMax x
  have hf1 : Tendsto (fun T : ℝ ↦
      (2 * (n : ℝ) ^ 2 *
        (Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)) - 1)) /
      ((n : ℝ) ^ 2 * (1 - γ_star) - T⁻¹ + 4 * T ^ (-κ))) atTop
      (𝓝 ((2 * (n : ℝ) ^ 2 * (0 - 1)) / ((n : ℝ) ^ 2 * (1 - γ_star) - 0 + 4 * 0))) := by
    refine Tendsto.div ?_ ?_ (by nlinarith)
    · exact (hexp_zero.sub tendsto_const_nhds).const_mul (2 * (n : ℝ) ^ 2)
    · exact (tendsto_const_nhds.sub ht_inv).add (ht_rpow.const_mul 4)
  have hf2 : Tendsto (fun T : ℝ ↦ (1 + Cmax * T⁻¹) / (1 - Cmax * T⁻¹)) atTop
      (𝓝 ((1 + Cmax * 0) / (1 - Cmax * 0))) := by
    refine Tendsto.div (tendsto_const_nhds.add (ht_inv.const_mul Cmax))
      (tendsto_const_nhds.sub (ht_inv.const_mul Cmax)) (by norm_num)
  have hlim_val : ((2 * (n : ℝ) ^ 2 * (0 - 1)) / ((n : ℝ) ^ 2 * (1 - γ_star) - 0 + 4 * 0)) *
      ((1 + Cmax * 0) / (1 - Cmax * 0)) = 2 / (γ_star - 1) := by
    simp only [zero_sub, sub_zero, mul_zero, add_zero, div_one, mul_one]
    have h1γ : 1 - γ_star ≠ 0 := sub_ne_zero.mpr hγ.ne
    field_simp [hn_ne, hγ_sub.ne', h1γ]; ring
  have hprod := hf1.mul hf2
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max Cmax 1)] with T hT_max
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right Cmax 1).trans hT_max.le)
  have hrpow : T * T ^ (-κ) = T ^ (1 - κ) := by
    calc T * T ^ (-κ) = T ^ (1 : ℝ) * T ^ (-κ) := by rw [Real.rpow_one]
      _ = T ^ (1 - κ) := by rw [← Real.rpow_add hT, sub_eq_add_neg]
  rw [cRenormConst_apply]
  have h1 : 2 * (T * (n : ℝ) ^ 2 *
        (Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)) - 1) /
      ((n : ℝ) ^ 2 * T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ))) =
      (2 * (n : ℝ) ^ 2 *
        (Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)) - 1)) /
      ((n : ℝ) ^ 2 * (1 - γ_star) - T⁻¹ + 4 * T ^ (-κ)) := by
    have hden : (n : ℝ) ^ 2 * T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ) =
        T * ((n : ℝ) ^ 2 * (1 - γ_star) - T⁻¹ + 4 * T ^ (-κ)) := by
      calc (n : ℝ) ^ 2 * T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)
          = (n : ℝ) ^ 2 * T - (n : ℝ) ^ 2 * γ_star * T - T * T⁻¹ + 4 * (T * T ^ (-κ)) := by
            rw [mul_inv_cancel₀ hT.ne', hrpow]
        _ = T * ((n : ℝ) ^ 2 * (1 - γ_star) - T⁻¹ + 4 * T ^ (-κ)) := by ring
    rw [hden, ← mul_div_assoc,
      show 2 * (T * (n : ℝ) ^ 2 *
        (Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)) - 1)) =
        T * (2 * (n : ℝ) ^ 2 *
          (Real.exp (T - (n : ℝ) ^ 2 * γ_star * T - 1 + 4 * T ^ (1 - κ)) - 1)) by ring,
      mul_div_mul_left _ _ hT.ne']
  have h2 : (T + Cmax) / (T - Cmax) = (1 + Cmax * T⁻¹) / (1 - Cmax * T⁻¹) := by
    have hnum : T + Cmax = T * (1 + Cmax * T⁻¹) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm T Cmax, mul_assoc, mul_inv_cancel₀ hT.ne',
        mul_one]
    have hden : T - Cmax = T * (1 - Cmax * T⁻¹) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm T Cmax, mul_assoc, mul_inv_cancel₀ hT.ne',
        mul_one]
    rw [hnum, hden, mul_div_mul_left _ _ hT.ne']
  dsimp [Cmax] at h2
  rw [h1, h2]

/-- Explicit negativity `C(2) < 0` for `n = 1, κ = 1, γ* = 5, x = ![1/2]`: because
`√(8π) \hat{C}_{1/2} = C_{1/2} = 16 + 2π²/3 > 2`, the factor
`(T + √(8π) \hat{C}) / (T - √(8π) \hat{C})` is strictly negative at `T = 2`. -/
theorem cRenormConst_neg_at_two : cRenormConst 1 1 5 ![1 / 2] 2 < 0 := by
  rw [cRenormConst_apply]
  have hsup : cHatBoundMax (![1 / 2] : Fin 1 → ℝ) = cHatBound (![1 / 2] : Fin 1 → ℝ) 0 := by
    rw [cHatBoundMax_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (cHatBound (![1 / 2] : Fin 1 → ℝ)) (Finset.mem_univ 0))
    fin_cases i; exact le_rfl
  have hcb : Real.sqrt (8 * π) * cHatBound (![1 / 2] : Fin 1 → ℝ) 0 = cSelfConst (1 / 2) := by
    rw [cHatBound_apply]
    have he : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    simp only [he, Finset.sum_empty, Matrix.cons_val_zero, add_zero, tsub_self, Nat.cast_zero,
      mul_zero]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcs_gt : 16 < cSelfConst (1 / 2) := by
    rw [cSelfConst_apply]
    have hpi : 0 < 2 * π ^ 2 / 3 := by positivity
    norm_num; linarith
  rw [hsup, hcb]
  simp only [Nat.cast_one, one_pow, mul_one, one_mul, sub_self, Real.rpow_zero]
  have hexp_neg : Real.exp (2 - 5 * 2 - 1 + 4) - 1 < 0 := by
    have : (2 - 5 * 2 - 1 + 4 : ℝ) = -5 := by norm_num
    rw [this]; exact sub_neg.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hf1_pos : 0 < 2 * (2 * (Real.exp (2 - 5 * 2 - 1 + 4) - 1) / (2 - 5 * 2 - 1 + 4)) := by
    have hden : (2 - 5 * 2 - 1 + 4 : ℝ) = -5 := by norm_num
    have hdiv : 0 < (Real.exp (2 - 5 * 2 - 1 + 4) - 1) / (2 - 5 * 2 - 1 + 4) :=
      div_pos_of_neg_of_neg hexp_neg (by linarith)
    rw [mul_div_assoc]
    linarith
  have hf2_neg : (2 + cSelfConst (1 / 2)) / (2 - cSelfConst (1 / 2)) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg hf1_pos hf2_neg

/-! ### 3. Gaussian entropy, variance, and covariance of linear SPDE point evaluations -/

private lemma integrable_sq_and_sq_mul_log_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) ∧
      Integrable (fun x : ℝ ↦ x ^ 2 * Real.log (x ^ 2)) (gaussianReal 0 v) := by
  have hm2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hm4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := hm2.integrable_sq
  have hp4_int : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
    have h := hm4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at h
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [id_eq]
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |x| ^ (4 : ℕ) = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  refine ⟨hsq_int, ?_⟩
  refine ((integrable_const (1 : ℝ)).add hp4_int).mono'
    (((continuous_pow 2).measurable.mul (continuous_pow 2).measurable.log).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  let y : ℝ := x ^ 2
  have hy : 0 ≤ y := sq_nonneg x
  have hbd : |y * Real.log y| ≤ 1 + y ^ 2 := by
    rcases eq_or_lt_of_le hy with h0 | hy_pos
    · rw [← h0]; simp
    · rcases le_or_gt y 1 with hy1 | hy1
      · have hlog_nonpos : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy1
        rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy_pos.le hlog_nonpos),
          ← mul_neg, ← Real.log_inv]
        have hinv_pos : 0 < y⁻¹ := inv_pos.mpr hy_pos
        have h1 := Real.log_le_sub_one_of_pos hinv_pos
        have hmul := mul_le_mul_of_nonneg_left h1 hy_pos.le
        rw [mul_sub, mul_inv_cancel₀ hy_pos.ne', mul_one] at hmul
        linarith [sq_nonneg y]
      · have hlog_pos : 0 < Real.log y := Real.log_pos hy1
        rw [abs_of_pos (mul_pos hy_pos hlog_pos)]
        have h1 := Real.log_le_sub_one_of_pos hy_pos
        have hmul := mul_le_mul_of_nonneg_left h1 hy_pos.le
        nlinarith
  calc |x ^ 2 * Real.log (x ^ 2)| = |y * Real.log y| := rfl
    _ ≤ 1 + y ^ 2 := hbd
    _ = 1 + x ^ 4 := by dsimp [y]; ring

private lemma entropy_sq_gaussianReal_one_pos :
    0 < (gaussianReal 0 1).entropy (fun x : ℝ ↦ x ^ 2) := by
  obtain ⟨hg_int, hglog_int⟩ := integrable_sq_and_sq_mul_log_gaussianReal 1
  have hg0 : 0 ≤ᵐ[gaussianReal 0 1] fun x : ℝ ↦ x ^ 2 :=
    Eventually.of_forall fun x ↦ sq_nonneg x
  have hnn := Measure.entropy_nonneg hg0 hg_int hglog_int
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hae := (Measure.entropy_eq_zero_iff_ae_eq_integral hg0 hg_int hglog_int).mp hzero.symm
  have hm1 : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simp [integral_sq_gaussianReal]
  rw [hm1] at hae
  have hp4_one : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 1 := by
    have hae4 : (fun x : ℝ ↦ x ^ 4) =ᵐ[gaussianReal 0 1] fun _ ↦ (1 : ℝ) :=
      hae.mono fun x hx ↦ by
        dsimp only at hx ⊢
        calc x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hx]; norm_num
    rw [integral_congr_ae hae4, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hp4_three : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    have hm4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
      memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
    have hp4_int : Integrable (fun x : ℝ ↦ (x - 0) * x ^ 3) (gaussianReal 0 1) := by
      have h := hm4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat] at h
      refine h.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [id_eq]
      rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sub_zero]
      calc |x| ^ (4 : ℕ) = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x * x ^ 3 := by ring
    have hd_cube : deriv (fun x : ℝ ↦ x ^ 3) = fun x ↦ 3 * x ^ 2 :=
      funext fun x ↦ by simp [(hasDerivAt_pow 3 x).deriv]
    have hd_int : Integrable (deriv (fun x : ℝ ↦ x ^ 3)) (gaussianReal 0 1) := by
      rw [hd_cube]; exact hg_int.const_mul 3
    have hibp := integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 1
      (fun x : ℝ ↦ x ^ 3) (by fun_prop) hp4_int hd_int
    simp only [sub_zero, NNReal.coe_one, one_mul, hd_cube] at hibp
    have hmul_eq : (fun x : ℝ ↦ x * x ^ 3) = fun x ↦ x ^ 4 := funext fun x ↦ by ring
    rw [← hmul_eq, hibp, integral_const_mul, hm1, mul_one]
  linarith

private lemma entropy_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    P.entropy (fun ω ↦ (X ω) ^ 2) =
      (v : ℝ) * (gaussianReal 0 1).entropy (fun x : ℝ ↦ x ^ 2) := by
  have hlog_aem : ∀ μ : Measure ℝ,
      AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2 * Real.log (x ^ 2)) μ := fun _ ↦
    ((continuous_pow 2).measurable.mul (continuous_pow 2).measurable.log).aestronglyMeasurable
  have hent_map : (gaussianReal 0 v).entropy (fun x : ℝ ↦ x ^ 2) =
      P.entropy (fun ω ↦ (X ω) ^ 2) := by
    rw [← hX.map_eq]
    exact Measure.entropy_map_of_aestronglyMeasurable hX.aemeasurable
      (by rw [hX.map_eq]; exact (continuous_pow 2).aestronglyMeasurable) (hlog_aem _)
  rw [← hent_map]
  have hscale : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.eq; simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hscale, Measure.entropy_map_of_aestronglyMeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (v : ℝ) * x).measurable.aemeasurable
    (by rw [hscale]; exact (continuous_pow 2).aestronglyMeasurable) (hlog_aem _)]
  obtain ⟨hg_int, hglog_int⟩ := integrable_sq_and_sq_mul_log_gaussianReal 1
  have hcomp : ((fun x : ℝ ↦ x ^ 2) ∘ (Real.sqrt (v : ℝ) * ·)) =
      fun x : ℝ ↦ (v : ℝ) * x ^ 2 := by
    ext x; dsimp only [Function.comp_apply]; rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
  rw [hcomp, Measure.entropy_const_mul v.coe_nonneg hg_int hglog_int]

/-- Monotonicity of modal damping: `ouModeDamping K M γ 0 > 0` implies positivity for all `k`. -/
theorem ouModeDamping_pos_of_zero_pos {K M γ : ℝ} (hK : 0 < K) (hM : M ≠ 0)
    (h0 : 0 < ouModeDamping K M γ 0) (k : ℕ) :
    0 < ouModeDamping K M γ k := by
  refine h0.trans_le ?_
  rw [ouModeDamping_apply, ouModeDamping_apply, spdeEigenvalue_apply, spdeEigenvalue_apply]
  have hle : dirichletEig 0 ≤ dirichletEig k := by
    rw [dirichletEig_apply, Nat.cast_zero, zero_add, one_mul]
    exact pi_sq_le_dirichletEig k
  have hc : 0 ≤ K / (4 * M ^ 2) := div_nonneg hK.le (by positivity)
  linarith [mul_le_mul_of_nonneg_left hle hc]

private lemma hasLaw_linear_comb_spdePointwise_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) {γ K M ρ : ℝ}
    (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ) (T : ℝ≥0)
    (hdamp0 : 0 < ouModeDamping K M γ 0) {m : ℕ} (c y : Fin m → ℝ) :
    let φ : ℕ → ℝ := fun k ↦ ∑ i : Fin m, c i * sineModeIterDeriv 0 k (y i)
    let v_term : ℕ → ℝ≥0 := fun k ↦
      NNReal.mk ((φ k) ^ 2) (sq_nonneg _) * ouModeVar K M γ ρ (T : ℝ) k
    HasLaw (fun ω ↦ ∑ i : Fin m, c i * spdePointwise 1 δ γ K M ρ 0 B T ω (y i))
      (gaussianReal 0 (NNReal.mk (∑' k : ℕ, (v_term k : ℝ))
        (tsum_nonneg fun k ↦ (v_term k).coe_nonneg))) P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro φ v_term
  have hv_sum : Summable (fun k : ℕ ↦ (v_term k : ℝ)) := by
    let Cφ : ℝ := ∑ i : Fin m, |c i| * Real.sqrt 2
    refine Summable.of_nonneg_of_le (fun k ↦ (v_term k).coe_nonneg) (fun k ↦ ?_)
      ((summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).mul_left
        (Cφ ^ 2 / (2 * ouModeDamping K M γ 0)))
    have hφ_le : |φ k| ≤ Cφ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa using abs_sineModeIterDeriv_le 0 k (y i)) (abs_nonneg _)
    have hφ_sq : (φ k) ^ 2 ≤ Cφ ^ 2 := by
      rw [← sq_abs (φ k)]; exact pow_le_pow_left₀ (abs_nonneg _) hφ_le 2
    have hd_k := ouModeDamping_pos_of_zero_pos hK hM hdamp0 k
    have hd_ge : ouModeDamping K M γ 0 ≤ ouModeDamping K M γ k := by
      rw [ouModeDamping_apply, ouModeDamping_apply, spdeEigenvalue_apply, spdeEigenvalue_apply]
      have hc : 0 ≤ K / (4 * M ^ 2) := div_nonneg hK.le (by positivity)
      have hle : dirichletEig 0 ≤ dirichletEig k := by
        rw [dirichletEig_apply, Nat.cast_zero, zero_add, one_mul]
        exact pi_sq_le_dirichletEig k
      linarith [mul_le_mul_of_nonneg_left hle hc]
    have hv_le : (ouModeVar K M γ ρ (T : ℝ) k : ℝ) ≤
        Real.exp (-dirichletEig k * (2 * ρ)) / (2 * ouModeDamping K M γ 0) := by
      rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k T.coe_nonneg, ouModeSigma_apply]
      have hexp_sq : (Real.exp (-dirichletEig k * ρ)) ^ 2 =
          Real.exp (-dirichletEig k * (2 * ρ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1m : 1 - Real.exp (-2 * ouModeDamping K M γ k * (T : ℝ)) ≤ 1 := by
        linarith [Real.exp_pos (-2 * ouModeDamping K M γ k * (T : ℝ))]
      rw [hexp_sq]
      exact (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1m).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith))
    dsimp [v_term]
    calc (φ k) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ)
        ≤ Cφ ^ 2 * (Real.exp (-dirichletEig k * (2 * ρ)) / (2 * ouModeDamping K M γ 0)) :=
          mul_le_mul hφ_sq hv_le (ouModeVar K M γ ρ (T : ℝ) k).coe_nonneg (sq_nonneg _)
      _ = Cφ ^ 2 / (2 * ouModeDamping K M γ 0) * Real.exp (-dirichletEig k * (2 * ρ)) := by ring
  let v_tot : ℝ≥0 := NNReal.mk (∑' k : ℕ, (v_term k : ℝ))
    (tsum_nonneg fun k ↦ (v_term k).coe_nonneg)
  let Y : ℕ → Ω → ℝ := fun k ω ↦ sineBasis.repr (spdeMildSol 1 δ γ K M ρ 0 B T ω) k * φ k
  have hY_law : ∀ k : ℕ, HasLaw (Y k) (gaussianReal 0 (v_term k)) P := fun k ↦ by
    have hd_k := ouModeDamping_pos_of_zero_pos hK hM hdamp0 k
    have hlaw_k := hasLaw_repr_spdeMildSol_one hB hδ γ hK.le M hρ 0 T hd_k
    simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, ornsteinUhlenbeckMean_apply, sub_zero,
      mul_zero, zero_add] at hlaw_k
    simpa [Y, v_term] using gaussianReal_mul_const hlaw_k (φ k)
  have hY_ind : iIndepFun Y P :=
    (iIndepFun_repr_spdeMildSol_one hB hδ γ hK.le M hρ 0 T).comp
      (fun k r ↦ r * φ k) (fun k ↦ continuous_id.mul continuous_const |>.measurable)
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, Y k ω
  have hS_aem : ∀ N : ℕ, AEMeasurable (S N) P := fun N ↦
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hY_law k).aemeasurable
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin m, c i * spdePointwise 1 δ γ K M ρ 0 B T ω (y i)
  have hSN_tend : ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hδ γ hK hM hρ
      isSmoothDirichletState_zero hω T
    have hs_i : ∀ i : Fin m, Summable fun k : ℕ ↦
        c i * (sineBasis.repr (spdeMildSol 1 δ γ K M ρ 0 B T ω) k *
          sineModeIterDeriv 0 k (y i)) := fun i ↦ by
      have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_ω 1)).1
      simp only [pow_zero, mul_one] at hs0
      refine (Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_).mul_left (c i)
      rw [Real.norm_eq_abs, abs_mul]
      calc |sineBasis.repr (spdeMildSol 1 δ γ K M ρ 0 B T ω) k| * |sineModeIterDeriv 0 k (y i)|
          ≤ |sineBasis.repr (spdeMildSol 1 δ γ K M ρ 0 B T ω) k| * (Real.sqrt 2 * 1) :=
            mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k (y i))
              (abs_nonneg _)
        _ = _ := by ring
    have hZ_eq : Z ω = ∑' k : ℕ, Y k ω := by
      change (∑ i : Fin m, c i * sineSeriesEval (spdeMildSol 1 δ γ K M ρ 0 B T ω) (y i)) =
        ∑' k : ℕ, Y k ω
      have hi_eq : ∀ i : Fin m,
          c i * sineSeriesEval (spdeMildSol 1 δ γ K M ρ 0 B T ω) (y i) =
            ∑' k : ℕ, c i * (sineBasis.repr (spdeMildSol 1 δ γ K M ρ 0 B T ω) k *
              sineModeIterDeriv 0 k (y i)) := fun i ↦ by
        have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 (y i)
        simp only [Function.iterate_zero, id_eq] at h0_eval
        rw [h0_eval, ← tsum_mul_left]
      simp_rw [hi_eq]
      rw [← Summable.tsum_finsetSum (fun i _ ↦ hs_i i)]
      refine tsum_congr fun k ↦ ?_
      dsimp [Y, φ]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hZ_eq]
    have hs_Y : Summable fun k : ℕ ↦ Y k ω := by
      refine (summable_sum (s := Finset.univ) fun i _ ↦ hs_i i).congr fun k ↦ ?_
      dsimp [Y, φ]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact hs_Y.hasSum.tendsto_sum_nat
  have hZ_aem : AEMeasurable Z P := aemeasurable_of_tendsto_metrizable_ae' hS_aem hSN_tend
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ_aem).mpr ‹_›
  refine ⟨hZ_aem, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hcf_SN : ∀ N : ℕ, charFun (P.map (S N)) t =
      Complex.exp (-((∑ k ∈ Finset.range N, (v_term k : ℝ)) : ℂ) * (t : ℂ) ^ 2 / 2) := fun N ↦ by
    have hsum_eq : S N = ∑ k ∈ Finset.range N, Y k := by ext ω; simp [S]
    rw [hsum_eq]
    have hprod := congr_fun (iIndepFun.charFun_map_finsetSum_eq_prod (s := Finset.range N)
      (fun k _ ↦ (hY_law k).aemeasurable)
      (by rw [Finset.restrict_def]; exact hY_ind.precomp Subtype.val_injective)) t
    rw [hprod, Finset.prod_apply]
    have hterm : ∀ k ∈ Finset.range N,
        charFun (P.map (Y k)) t = Complex.exp (-((v_term k : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) :=
      fun k _ ↦ by
        rw [(hY_law k).map_eq, charFun_gaussianReal]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
        congr 1; ring
    rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hcf_lim1 : Tendsto (fun N ↦ charFun (P.map (S N)) t) atTop
      (𝓝 (charFun (P.map Z) t)) := by
    have hmap_SN : ∀ N : ℕ, charFun (P.map (S N)) t =
        ∫ ω, Complex.exp ((t : ℂ) * (S N ω : ℂ) * Complex.I) ∂P := fun N ↦ by
      rw [charFun_apply_real, integral_map (hS_aem N) (by fun_prop)]
    have hmap_Z : charFun (P.map Z) t =
        ∫ ω, Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hZ_aem (by fun_prop)]
    simp_rw [hmap_SN, hmap_Z]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).comp_aestronglyMeasurable
        (hS_aem N).aestronglyMeasurable))
      (integrable_const 1)
      (fun N ↦ Eventually.of_forall fun ω ↦ ?_)
      (hSN_tend.mono fun ω hω ↦
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).tendsto (Z ω)).comp hω)
    rw [show (t : ℂ) * (S N ω : ℂ) * Complex.I = (((t * S N ω : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hcf_lim2 : Tendsto (fun N ↦ charFun (P.map (S N)) t) atTop
      (𝓝 (charFun (gaussianReal 0 v_tot) t)) := by
    simp_rw [hcf_SN]
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    have htsum_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (v_term k : ℝ)) atTop
        (𝓝 (v_tot : ℝ)) := hv_sum.hasSum.tendsto_sum_nat
    have hcont : Continuous fun r : ℝ ↦ Complex.exp (-((r : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
    refine ((hcont.tendsto (v_tot : ℝ)).comp htsum_tend).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; push_cast; ring
  exact tendsto_nhds_unique hcf_lim1 hcf_lim2

/-- Centered Gaussian law of spatial evaluation `spdePointwise 1 δ γ K M ρ 0 B T · y` for the
linear (`ε = 1`) zero-initial-condition SPDE. -/
theorem hasLaw_spdePointwise_one_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) {γ K M ρ : ℝ}
    (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ) (T : ℝ≥0)
    (hdamp0 : 0 < ouModeDamping K M γ 0) (y : ℝ) :
    let v_term : ℕ → ℝ≥0 := fun k ↦
      NNReal.mk ((sineModeIterDeriv 0 k y) ^ 2) (sq_nonneg _) * ouModeVar K M γ ρ (T : ℝ) k
    HasLaw (fun ω ↦ spdePointwise 1 δ γ K M ρ 0 B T ω y)
      (gaussianReal 0 (NNReal.mk (∑' k : ℕ, (v_term k : ℝ))
        (tsum_nonneg fun k ↦ (v_term k).coe_nonneg))) P := by
  intro v_term
  have h := hasLaw_linear_comb_spdePointwise_one hB hδ hK hM hρ T hdamp0
    (m := 1) ![1] ![y]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at h
  exact h

/-- Exact modal series for the two-point covariance of `spdePointwise` at `ε = 1, u₀ = 0`. -/
theorem covariance_spdePointwise_one_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) {γ K M ρ : ℝ}
    (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ) (T : ℝ≥0)
    (hdamp0 : 0 < ouModeDamping K M γ 0) (y₁ y₂ : ℝ) :
    cov[fun ω ↦ spdePointwise 1 δ γ K M ρ 0 B T ω y₁,
      fun ω ↦ spdePointwise 1 δ γ K M ρ 0 B T ω y₂; P] =
      ∑' k : ℕ, sineModeIterDeriv 0 k y₁ * sineModeIterDeriv 0 k y₂ *
        (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X₁ : Ω → ℝ := fun ω ↦ spdePointwise 1 δ γ K M ρ 0 B T ω y₁
  let X₂ : Ω → ℝ := fun ω ↦ spdePointwise 1 δ γ K M ρ 0 B T ω y₂
  have hlaw1 := hasLaw_spdePointwise_one_zero hB hδ hK hM hρ T hdamp0 y₁
  have hlaw2 := hasLaw_spdePointwise_one_zero hB hδ hK hM hρ T hdamp0 y₂
  have hlaw12 := hasLaw_linear_comb_spdePointwise_one hB hδ hK hM hρ T hdamp0
    (m := 2) ![1, 1] ![y₁, y₂]
  have hX1_lp : MemLp X₁ 2 P := by
    have hg : MemLp (id : ℝ → ℝ) 2 (P.map X₁) := by
      rw [hlaw1.map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    exact hg.comp_of_map hlaw1.aemeasurable
  have hX2_lp : MemLp X₂ 2 P := by
    have hg : MemLp (id : ℝ → ℝ) 2 (P.map X₂) := by
      rw [hlaw2.map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    exact hg.comp_of_map hlaw2.aemeasurable
  have hvar1 : Var[X₁; P] = ∑' k : ℕ,
      (sineModeIterDeriv 0 k y₁) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := by
    have hm := variance_id_map hlaw1.aemeasurable
    change Var[id; P.map X₁] = Var[X₁; P] at hm
    rw [hlaw1.map_eq, variance_id_gaussianReal] at hm
    exact hm.symm
  have hvar2 : Var[X₂; P] = ∑' k : ℕ,
      (sineModeIterDeriv 0 k y₂) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := by
    have hm := variance_id_map hlaw2.aemeasurable
    change Var[id; P.map X₂] = Var[X₂; P] at hm
    rw [hlaw2.map_eq, variance_id_gaussianReal] at hm
    exact hm.symm
  have hvar12 : Var[X₁ + X₂; P] = ∑' k : ℕ,
      (sineModeIterDeriv 0 k y₁ + sineModeIterDeriv 0 k y₂) ^ 2 *
        (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := by
    have hsum_fn : (fun ω ↦ ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i *
        spdePointwise 1 δ γ K M ρ 0 B T ω ((![y₁, y₂] : Fin 2 → ℝ) i)) = X₁ + X₂ := by
      ext ω; simp [Fin.sum_univ_two, X₁, X₂]
    rw [hsum_fn] at hlaw12
    have hm := variance_id_map hlaw12.aemeasurable
    change Var[id; P.map (X₁ + X₂)] = Var[X₁ + X₂; P] at hm
    rw [hlaw12.map_eq, variance_id_gaussianReal] at hm
    refine hm.symm.trans ?_
    simp only [NNReal.coe_mk]
    refine tsum_congr fun k ↦ ?_
    simp [Fin.sum_univ_two]
  have hpol := variance_add hX1_lp hX2_lp
  rw [hvar12, hvar1, hvar2] at hpol
  have hs_dom : ∀ y : ℝ, Summable fun k : ℕ ↦
      (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := fun y ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).mul_left
        (2 / (2 * ouModeDamping K M γ 0)))
    have hsin_sq : (sineModeIterDeriv 0 k y) ^ 2 ≤ 2 := by
      have habs : |sineModeIterDeriv 0 k y| ≤ Real.sqrt 2 := by
        simpa using abs_sineModeIterDeriv_le 0 k y
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt zero_le_two] at hsq
    have hd_k := ouModeDamping_pos_of_zero_pos hK hM hdamp0 k
    have hd_ge : ouModeDamping K M γ 0 ≤ ouModeDamping K M γ k := by
      rw [ouModeDamping_apply, ouModeDamping_apply, spdeEigenvalue_apply, spdeEigenvalue_apply]
      have hc : 0 ≤ K / (4 * M ^ 2) := div_nonneg hK.le (by positivity)
      have hle : dirichletEig 0 ≤ dirichletEig k := by
        rw [dirichletEig_apply, Nat.cast_zero, zero_add, one_mul]
        exact pi_sq_le_dirichletEig k
      linarith [mul_le_mul_of_nonneg_left hle hc]
    have hv_le : (ouModeVar K M γ ρ (T : ℝ) k : ℝ) ≤
        Real.exp (-dirichletEig k * (2 * ρ)) / (2 * ouModeDamping K M γ 0) := by
      rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k T.coe_nonneg, ouModeSigma_apply]
      have hexp_sq : (Real.exp (-dirichletEig k * ρ)) ^ 2 =
          Real.exp (-dirichletEig k * (2 * ρ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1m : 1 - Real.exp (-2 * ouModeDamping K M γ k * (T : ℝ)) ≤ 1 := by
        linarith [Real.exp_pos (-2 * ouModeDamping K M γ k * (T : ℝ))]
      rw [hexp_sq]
      exact (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1m).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith))
    calc (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ)
        ≤ 2 * (Real.exp (-dirichletEig k * (2 * ρ)) / (2 * ouModeDamping K M γ 0)) :=
          mul_le_mul hsin_sq hv_le (ouModeVar K M γ ρ (T : ℝ) k).coe_nonneg zero_le_two
      _ = 2 / (2 * ouModeDamping K M γ 0) * Real.exp (-dirichletEig k * (2 * ρ)) := by ring
  have hs_cross : Summable fun k : ℕ ↦
      sineModeIterDeriv 0 k y₁ * sineModeIterDeriv 0 k y₂ *
        (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := by
    refine Summable.of_norm_bounded ((hs_dom y₁).add (hs_dom y₂)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouModeVar K M γ ρ (T : ℝ) k).coe_nonneg]
    have h2 : |sineModeIterDeriv 0 k y₁ * sineModeIterDeriv 0 k y₂| ≤
        (sineModeIterDeriv 0 k y₁) ^ 2 + (sineModeIterDeriv 0 k y₂) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|sineModeIterDeriv 0 k y₁| - |sineModeIterDeriv 0 k y₂|),
        sq_abs (sineModeIterDeriv 0 k y₁), sq_abs (sineModeIterDeriv 0 k y₂)]
    nlinarith [(ouModeVar K M γ ρ (T : ℝ) k).coe_nonneg]
  have htsum_exp : (∑' k : ℕ,
        (sineModeIterDeriv 0 k y₁ + sineModeIterDeriv 0 k y₂) ^ 2 *
          (ouModeVar K M γ ρ (T : ℝ) k : ℝ)) =
      (∑' k : ℕ, (sineModeIterDeriv 0 k y₁) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ)) +
        2 * (∑' k : ℕ, sineModeIterDeriv 0 k y₁ * sineModeIterDeriv 0 k y₂ *
          (ouModeVar K M γ ρ (T : ℝ) k : ℝ)) +
        ∑' k : ℕ, (sineModeIterDeriv 0 k y₂) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := by
    have hfn : (fun k : ℕ ↦ (sineModeIterDeriv 0 k y₁ + sineModeIterDeriv 0 k y₂) ^ 2 *
        (ouModeVar K M γ ρ (T : ℝ) k : ℝ)) =
        fun k ↦ ((sineModeIterDeriv 0 k y₁) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ) +
          2 * (sineModeIterDeriv 0 k y₁ * sineModeIterDeriv 0 k y₂ *
            (ouModeVar K M γ ρ (T : ℝ) k : ℝ))) +
          (sineModeIterDeriv 0 k y₂) ^ 2 * (ouModeVar K M γ ρ (T : ℝ) k : ℝ) := by
      ext k; ring
    rw [hfn, ((hs_dom y₁).add (hs_cross.mul_left 2)).tsum_add (hs_dom y₂),
      (hs_dom y₁).tsum_add (hs_cross.mul_left 2), tsum_mul_left]
  linarith

/-! ### 4. Lower bound on midpoint variance as `ρ = 1 / ((2N)² π²)` and `M = 2Nπ` -/

private lemma sin_odd_half_sq (j : ℕ) :
    (sineModeIterDeriv 0 (2 * j) (1 / 2)) ^ 2 = 2 := by
  rw [sineModeIterDeriv_zero, mul_pow, Real.sq_sqrt zero_le_two]
  have harg : (((2 * j : ℕ) : ℝ) + 1) * π * (1 / 2) = (j : ℝ) * π + π / 2 := by
    push_cast; ring
  rw [harg, Real.sin_add_pi_div_two]
  have hcos : Real.cos ((j : ℝ) * π) ^ 2 = 1 := by
    rw [Real.cos_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ j with h1 | h1 <;> rw [h1] <;> norm_num
  rw [hcos, mul_one]

private lemma mode_var_sum_ge_of_N (N : ℕ) (hN : 1 ≤ N) :
    let ρ : ℝ := 1 / ((2 * (N : ℝ)) ^ 2 * π ^ 2)
    let M : ℝ := 2 * (N : ℝ) * π
    let c₁ : ℝ := Real.exp (-2) * (1 - Real.exp (-8)) / 9
    0 < c₁ ∧
      (N : ℝ) * (2 * c₁) ≤
        ∑' k : ℕ, (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ) := by
  intro ρ M c₁
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hM_ne : M ≠ 0 := by dsimp [M]; positivity
  have hexp8_lt : Real.exp (-8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨hc1_pos, ?_⟩
  have hdamp0 : 0 < ouModeDamping 1 M 6 0 := by
    rw [ouModeDamping_apply]
    have hnn := spdeEigenvalue_nonneg zero_le_one M 0
    linarith
  have hs : Summable fun k : ℕ ↦
      (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).mul_left
        (2 / (2 * ouModeDamping 1 M 6 0)))
    have hsin_sq : (sineModeIterDeriv 0 k (1 / 2)) ^ 2 ≤ 2 := by
      have habs : |sineModeIterDeriv 0 k (1 / 2)| ≤ Real.sqrt 2 := by
        simpa using abs_sineModeIterDeriv_le 0 k (1 / 2)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt zero_le_two] at hsq
    have hd_k := ouModeDamping_pos_of_zero_pos one_pos hM_ne hdamp0 k
    have hd_ge : ouModeDamping 1 M 6 0 ≤ ouModeDamping 1 M 6 k := by
      rw [ouModeDamping_apply, ouModeDamping_apply, spdeEigenvalue_apply, spdeEigenvalue_apply]
      have hc : 0 ≤ (1 : ℝ) / (4 * M ^ 2) := by positivity
      have hle : dirichletEig 0 ≤ dirichletEig k := by
        rw [dirichletEig_apply, Nat.cast_zero, zero_add, one_mul]
        exact pi_sq_le_dirichletEig k
      linarith [mul_le_mul_of_nonneg_left hle hc]
    have hv_le : (ouModeVar 1 M 6 ρ 1 k : ℝ) ≤
        Real.exp (-dirichletEig k * (2 * ρ)) / (2 * ouModeDamping 1 M 6 0) := by
      rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k zero_le_one, ouModeSigma_apply]
      have hexp_sq : (Real.exp (-dirichletEig k * ρ)) ^ 2 =
          Real.exp (-dirichletEig k * (2 * ρ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1m : 1 - Real.exp (-2 * ouModeDamping 1 M 6 k * 1) ≤ 1 := by
        linarith [Real.exp_pos (-2 * ouModeDamping 1 M 6 k * 1)]
      rw [hexp_sq]
      exact (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1m).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith))
    calc (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ)
        ≤ 2 * (Real.exp (-dirichletEig k * (2 * ρ)) / (2 * ouModeDamping 1 M 6 0)) :=
          mul_le_mul hsin_sq hv_le (ouModeVar 1 M 6 ρ 1 k).coe_nonneg zero_le_two
      _ = 2 / (2 * ouModeDamping 1 M 6 0) * Real.exp (-dirichletEig k * (2 * ρ)) := by ring
  let oddSet : Finset ℕ := (Finset.range N).image (fun j ↦ 2 * j)
  have hcard : oddSet.card = N := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hterm_ge : ∀ k ∈ oddSet,
      2 * c₁ ≤ (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hjN : j < N := Finset.mem_range.mp hj
    rw [sin_odd_half_sq j]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have heig_ρ : dirichletEig (2 * j) * ρ ≤ 1 := by
      rw [dirichletEig_apply]
      dsimp [ρ]
      have hle1 : ((2 * j : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : 2 * j + 1 ≤ 2 * N := by omega
        exact_mod_cast this
      have hsq : (((2 * j : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle1 2
      rw [mul_pow, mul_one_div, div_le_one (by positivity)]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg π)
    have hdamp_Icc : ouModeDamping 1 M 6 (2 * j) ∈ Icc 4 (9 / 2) := by
      rw [ouModeDamping_apply, spdeEigenvalue_apply]
      have heq_M : (1 : ℝ) / (4 * M ^ 2) * dirichletEig (2 * j) =
          (dirichletEig (2 * j) * ρ) / 4 := by
        dsimp [M, ρ]; field_simp [hN_pos.ne', pi_pos.ne']
      rw [heq_M]
      have hnn : 0 ≤ dirichletEig (2 * j) * ρ := mul_nonneg (dirichletEig_nonneg _) hρ_pos.le
      constructor <;> linarith
    have hd_pos : 0 < ouModeDamping 1 M 6 (2 * j) := by linarith [hdamp_Icc.1]
    rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_pos zero_le_one, ouModeSigma_apply]
    have hexp_ge : Real.exp (-2) ≤ (Real.exp (-dirichletEig (2 * j) * ρ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      exact Real.exp_le_exp.mpr (by linarith)
    have h1m_ge : 1 - Real.exp (-8) ≤ 1 - Real.exp (-2 * ouModeDamping 1 M 6 (2 * j) * 1) := by
      have hexp_le : Real.exp (-2 * ouModeDamping 1 M 6 (2 * j) * 1) ≤ Real.exp (-8) :=
        Real.exp_le_exp.mpr (by linarith [hdamp_Icc.1])
      linarith
    have hden_le : 2 * ouModeDamping 1 M 6 (2 * j) ≤ 9 := by linarith [hdamp_Icc.2]
    dsimp [c₁]
    calc Real.exp (-2) * (1 - Real.exp (-8)) / 9
        = (Real.exp (-2) / 9) * (1 - Real.exp (-8)) := by ring
      _ ≤ ((Real.exp (-dirichletEig (2 * j) * ρ)) ^ 2 / (2 * ouModeDamping 1 M 6 (2 * j))) *
            (1 - Real.exp (-2 * ouModeDamping 1 M 6 (2 * j) * 1)) := by
          refine mul_le_mul ?_ h1m_ge (by linarith) (by positivity)
          exact (div_le_div_of_nonneg_right hexp_ge (by norm_num)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
  calc (N : ℝ) * (2 * c₁)
      = ∑ _k ∈ oddSet, 2 * c₁ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ k ∈ oddSet, (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ) :=
        Finset.sum_le_sum hterm_ge
    _ ≤ ∑' k : ℕ, (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ) :=
        hs.sum_le_tsum oddSet fun _ _ ↦ by positivity

/-! ### 5. Disproofs of Theorems 4.6, 4.7, Corollary 4.8, and Theorem 4.9 -/

private lemma cylPartialDeriv_proj_zero (z : Fin 1 → ℝ) :
    cylPartialDeriv (fun w : Fin 1 → ℝ ↦ w 0) 0 z = 1 := by
  rw [cylPartialDeriv_apply]
  have hd : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  rw [hd.fderiv]; simp

private lemma cylPartialDeriv_proj_zero_bdd :
    ∃ C, ∀ i z, |cylPartialDeriv (fun w : Fin 1 → ℝ ↦ w 0) i z| ≤ C :=
  ⟨1, fun i z ↦ by rw [Subsingleton.elim i 0, cylPartialDeriv_proj_zero]; norm_num⟩

private lemma isCompactlySupportedSmooth01_zero : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) :=
  ⟨contDiff_const, by rw [tsupport, Function.support_zero, closure_empty]; exact empty_subset _⟩

private lemma toStateSpaceOfCont_zero (h : Continuous (0 : ℝ → ℝ)) :
    toStateSpaceOfCont (0 : ℝ → ℝ) h = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_toStateSpaceOfCont h,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with y h1 h2
  rw [h1, h2]

/-- **Refutation of Theorem 4.6 (`\label{thm:finiteresp}`, `tex:1074-1089`)**:
under all standing §2.1 hypotheses (`IsNormalCylindricalBrownian`, `IsModelRegime`,
`c2Const ≤ 0`, `1 - γ - ε + 4 * K < 0`, `u ∈ C_c^∞((0, 1))`, `0 < cHat ρ x`), cylindrical
observables `F(X) = f(X(x₁, T), …, X(xₙ, T))` do **not** admit a finite `n`-mode martingale
representation `F(X) = E[F] + ∑_{i=1}^n ∫₀^T H_i(s) dB^{l_i}(s)`, even allowing arbitrary
`ℱ`-progressive integrands `H_i` on the full cylindrical filtration. -/
theorem not_thm_finiteresp_clark_ocone :
    ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (B : ℕ → ℝ≥0 → Ω → ℝ),
        @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ B P →
        ∀ (ε δ γ K M ρ : ℝ) (T : ℝ≥0) (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u),
          IsModelRegime ε δ γ K M ρ T →
          c2Const ε γ K ≤ 0 →
          1 - γ - ε + 4 * K < 0 →
          ∀ (n : ℕ) [NeZero n] (x : Fin n → ℝ),
            (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
            Function.Injective x →
            0 < cHat ρ x →
            ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
              (∃ C, ∀ i z, |cylPartialDeriv f i z| ≤ C) →
              ∃ (l : Fin n → ℕ) (H : Fin n → ℝ≥0 → Ω → ℝ) (I : ℝ≥0 → Ω → ℝ),
                IsCylindricalHSWienerIntegral ℱ P B sineBasis T
                  (fun s ω ↦ ∑ i : Fin n,
                    (innerSL ℝ (sineBasis (l i))).smulRight (H i s ω)) I ∧
                (fun ω ↦ f (fun i ↦ spdePointwise ε δ γ K M ρ
                  (toStateSpaceOfCont u hu.contDiff.continuous) B T ω (x i))) =ᵐ[P]
                  fun ω ↦ (∫ ω', f (fun i ↦ spdePointwise ε δ γ K M ρ
                    (toStateSpaceOfCont u hu.contDiff.continuous) B T ω' (x i)) ∂P) + I T ω) := by
  intro hall
  obtain ⟨Ω, mΩ, _, P, ℱ, B, hB⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hu0 : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) := isCompactlySupportedSmooth01_zero
  have hu0_eq := toStateSpaceOfCont_zero hu0.contDiff.continuous
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ z 0
  have hf_bd := cylPartialDeriv_proj_zero_bdd
  obtain ⟨l, H, I, hI, hrep⟩ := hall Ω mΩ P ℱ B hB 1 (1 / 2) 6 1 2 (1 / 2) 1 0 hu0
    (by rw [isModelRegime_iff]; norm_num)
    (by rw [c2Const_def]; norm_num)
    (by norm_num)
    1 ![1 / 2]
    (fun i ↦ by fin_cases i; norm_num)
    (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
    (by rw [cHat_singleton_eq]; exact kKernel_half_pos (by norm_num))
    f (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff hf_bd
  simp only [hu0_eq, Matrix.cons_val_zero, f] at hrep
  let m : ℕ := 2 * (l 0 + 1)
  have hm_ne : l 0 ≠ m := by dsimp [m]; omega
  let Lm : StateSpace →L[ℝ] ℝ := innerSL ℝ (sineBasis m)
  have hLm_apply : ∀ k : ℕ, Lm (sineBasis k) = if k = m then 1 else 0 := fun k ↦ by
    dsimp [Lm]
    rw [orthonormal_iff_ite.mp sineBasis.orthonormal m k]
    by_cases hkm : k = m <;> simp [hkm, eq_comm]
  have hLm_hs : Lm.IsHilbertSchmidt := by
    rw [Lm.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top sineBasis,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hts : (∑' k : ℕ, ‖Lm (sineBasis k)‖ₑ ^ 2) = 1 := by
      have hfn : (fun k : ℕ ↦ ‖Lm (sineBasis k)‖ₑ ^ 2) = fun k ↦ if k = m then 1 else 0 := by
        ext k; rw [hLm_apply]; by_cases hkm : k = m <;> simp [hkm]
      rw [hfn, tsum_ite_eq]
    rw [hts]; exact ENNReal.one_ne_top
  have hLm_norm : Lm.hilbertSchmidtNorm ^ 2 = 1 := by
    rw [← hLm_hs.tsum_norm_sq_apply sineBasis]
    have hfn : (fun k : ℕ ↦ ‖Lm (sineBasis k)‖ ^ 2) = fun k ↦ if k = m then 1 else 0 := by
      ext k; rw [hLm_apply]; by_cases hkm : k = m <;> simp [hkm]
    rw [hfn, tsum_ite_eq]
  have hsep_lp : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  have : TopologicalSpace.SeparableSpace StateSpace :=
    sineBasis.repr.symm.surjective.denseRange.separableSpace sineBasis.repr.symm.continuous
  obtain ⟨J, hJ, _, _, _⟩ := hB.exists_isCylindricalHSWienerIntegral sineBasis 1
    (isStronglyProgressiveOn_const ℱ 1 Lm)
    (fun _ _ _ ↦ hLm_hs)
    (Eventually.of_forall fun _ ↦ by
      rw [hLm_norm]
      exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (integrable_const _)
  have hJ_ae : J 1 =ᵐ[P] fun ω ↦ B m 1 ω - B m 0 ω := by
    let τ_s : ℕ → ℝ≥0 := fun j ↦ if j = 0 then 0 else 1
    have hτ_mono : MonotoneOn τ_s (Iic 1) := fun a _ b _ hab ↦ by
      dsimp [τ_s]
      by_cases ha : a = 0
      · simp [ha]
      · have hb : b ≠ 0 := fun hb0 ↦ ha (le_zero_iff.mp (hb0 ▸ hab))
        simp [ha, hb]
    have hstep_zero : ∫ s in Icc (0 : ℝ) (1 : ℝ≥0),
        (Lm - hsStepApprox sineBasis {m} τ_s (fun _ _ ↦ Lm) 1 s ()).hilbertSchmidtNorm ^ 2 = 0 := by
      have hae_Ioc : Ioc (0 : ℝ) 1 =ᵐ[volume] Icc (0 : ℝ) 1 := Ioc_ae_eq_Icc
      rw [NNReal.coe_one, ← setIntegral_congr_set hae_Ioc]
      refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans (integral_zero ℝ ℝ)
      have hstep_s : hsStepApprox sineBasis {m} τ_s (fun _ _ ↦ Lm) 1 s () = Lm := by
        rw [hsStepApprox_def, Finset.sum_range_one]
        have hs_mem : s ∈ Ioc (τ_s 0 : ℝ) (τ_s 1 : ℝ) := by simpa [τ_s] using hs
        rw [Set.indicator_of_mem hs_mem, Finset.sum_singleton, hLm_apply m, ite_eq_left rfl]
        ext v; simp [Lm]
      rw [hstep_s, sub_self]
      have h0_norm : (0 : StateSpace →L[ℝ] ℝ).hilbertSchmidtNorm ^ 2 = 0 := by
        have h0_hs := ContinuousLinearMap.isHilbertSchmidt_zero (𝕜 := ℝ) (E := StateSpace) (F := ℝ)
        rw [← h0_hs.tsum_norm_sq_apply sineBasis]
        simp
      exact h0_norm
    have hlim_step : Tendsto (fun _ : ℕ ↦ ∫ ω : Ω, (∫ s in Icc (0 : ℝ) (1 : ℝ≥0),
        (Lm - hsStepApprox sineBasis {m} τ_s (fun _ _ ↦ Lm) 1 s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) := by
      have hfn : ∀ ω : Ω, (∫ s in Icc (0 : ℝ) (1 : ℝ≥0),
          (Lm - hsStepApprox sineBasis {m} τ_s (fun _ _ ↦ Lm) 1 s ω).hilbertSchmidtNorm ^ 2) = 0 :=
        fun _ ↦ hstep_zero
      simp_rw [hfn, integral_zero]; exact tendsto_const_nhds
    have hlim_L2 := (isCylindricalHSWienerIntegral_iff.mp hJ).2.2.2.2.2.2.2.2 1 le_rfl
      (fun _ ↦ 1) (fun _ ↦ {m}) (fun _ ↦ τ_s) (fun _ _ _ ↦ Lm)
      (fun _ ↦ hτ_mono)
      (fun _ _ _ _ _ ↦ stronglyMeasurable_const)
      (fun _ _ _ _ _ ↦ memLp_const _)
      hlim_step
    have helem : ∀ ω : Ω,
        cylindricalElemIntegral sineBasis B (fun j ↦ min (τ_s j) 1) (fun _ _ ↦ Lm) {m} 1 ω =
          B m 1 ω - B m 0 ω := fun ω ↦ by
      rw [cylindricalElemIntegral_def]
      dsimp only
      rw [Finset.sum_range_one, Finset.sum_singleton, hLm_apply m, ite_eq_left rfl]
      simp [τ_s]
    simp_rw [helem] at hlim_L2
    have h0_int : ∫ ω, ‖(B m 1 ω - B m 0 ω) - J 1 ω‖ ^ 2 ∂P = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim_L2
    have hB_mem : MemLp (fun ω ↦ B m 1 ω - B m 0 ω) 2 P := by
      have hlaw := ((hB.isBrownianReal m).toIsPreBrownianReal.hasLaw_sub_of_le zero_le_one)
      have hg : MemLp (id : ℝ → ℝ) 2 (P.map (B m 1 - B m 0)) := by
        rw [hlaw.map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
      exact hg.comp_of_map hlaw.aemeasurable
    have hJ_mem : MemLp (J 1) 2 P :=
      ((isCylindricalHSWienerIntegral_iff.mp hJ).2.2.2.2.1.memLp_eval le_rfl)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hB_mem.sub hJ_mem).norm.integrable_sq)).mp h0_int] with ω hω
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm
  let Φ : ℝ≥0 → Ω → (StateSpace →L[ℝ] ℝ) := fun s ω ↦
    ∑ i : Fin 1, (innerSL ℝ (sineBasis (l i))).smulRight (H i s ω)
  have hΦ_m : ∀ (s : ℝ≥0) (ω : Ω), Φ s ω (sineBasis m) = 0 := fun s ω ↦ by
    dsimp [Φ]; rw [Fin.sum_univ_one]
    simp [innerSL_apply_apply, orthonormal_iff_ite.mp sineBasis.orthonormal (l 0) m, hm_ne]
  have hIJ := hI.wAdd hB hJ
  have hito_I := (isCylindricalHSWienerIntegral_iff.mp hI).2.2.2.2.2.2.2.1 1 le_rfl
  have hito_J := (isCylindricalHSWienerIntegral_iff.mp hJ).2.2.2.2.2.2.2.1 1 le_rfl
  have hito_IJ := (isCylindricalHSWienerIntegral_iff.mp hIJ).2.2.2.2.2.2.2.1 1 le_rfl
  have hhs_pyth : ∀ᵐ ω ∂P,
      (∫ s in Icc (0 : ℝ) (1 : ℝ≥0), (Φ s.toNNReal ω + Lm).hilbertSchmidtNorm ^ 2) =
        (∫ s in Icc (0 : ℝ) (1 : ℝ≥0), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
          ∫ s in Icc (0 : ℝ) (1 : ℝ≥0), Lm.hilbertSchmidtNorm ^ 2 := by
    filter_upwards [(isCylindricalHSWienerIntegral_iff.mp hI).2.2.1] with ω hω_int
    have hpt : ∀ s ∈ Icc (0 : ℝ) (1 : ℝ≥0),
        (Φ s.toNNReal ω + Lm).hilbertSchmidtNorm ^ 2 =
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 + Lm.hilbertSchmidtNorm ^ 2 := fun s hs ↦ by
      have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hΦ_hs := (isCylindricalHSWienerIntegral_iff.mp hI).2.1 s.toNNReal hs1 ω
      rw [← (hΦ_hs.add hLm_hs).tsum_norm_sq_apply sineBasis,
        ← hΦ_hs.tsum_norm_sq_apply sineBasis, ← hLm_hs.tsum_norm_sq_apply sineBasis,
        ← (hΦ_hs.summable_norm_sq_apply sineBasis).tsum_add
          (hLm_hs.summable_norm_sq_apply sineBasis)]
      refine tsum_congr fun k ↦ ?_
      rw [add_apply]
      by_cases hkm : k = m
      · subst hkm; rw [hΦ_m, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
      · rw [hLm_apply k, ite_eq_right hkm, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [setIntegral_congr_fun measurableSet_Icc hpt,
      integral_add hω_int (integrableOn_const
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))]
  have hI_mem : MemLp (I 1) 2 P :=
    (isCylindricalHSWienerIntegral_iff.mp hI).2.2.2.2.1.memLp_eval le_rfl
  have hJ_mem : MemLp (J 1) 2 P :=
    (isCylindricalHSWienerIntegral_iff.mp hJ).2.2.2.2.1.memLp_eval le_rfl
  have horth_IJ : ∫ ω, I 1 ω * J 1 ω ∂P = 0 := by
    have hsum_int : ∫ ω, ‖I 1 ω + J 1 ω‖ ^ 2 ∂P =
        ∫ ω, ‖I 1 ω‖ ^ 2 ∂P + ∫ ω, ‖J 1 ω‖ ^ 2 ∂P := by
      rw [hito_IJ, integral_congr_ae hhs_pyth,
        integral_add (isCylindricalHSWienerIntegral_iff.mp hI).2.2.2.1
          (isCylindricalHSWienerIntegral_iff.mp hJ).2.2.2.1,
        ← hito_I, ← hito_J]
    have hexp_sq : ∫ ω, ‖I 1 ω + J 1 ω‖ ^ 2 ∂P =
        (∫ ω, ‖I 1 ω‖ ^ 2 ∂P + 2 * ∫ ω, I 1 ω * J 1 ω ∂P) + ∫ ω, ‖J 1 ω‖ ^ 2 ∂P := by
      have hfn : (fun ω ↦ ‖I 1 ω + J 1 ω‖ ^ 2) =
          fun ω ↦ (‖I 1 ω‖ ^ 2 + 2 * (I 1 ω * J 1 ω)) + ‖J 1 ω‖ ^ 2 := by
        ext ω; simp only [Real.norm_eq_abs, sq_abs]; ring
      have hi1 : Integrable (fun ω ↦ ‖I 1 ω‖ ^ 2) P := hI_mem.norm.integrable_sq
      have hi12 : Integrable (fun ω ↦ 2 * (I 1 ω * J 1 ω)) P :=
        (hI_mem.integrable_mul hJ_mem).const_mul 2
      have hi2 : Integrable (fun ω ↦ ‖J 1 ω‖ ^ 2) P := hJ_mem.norm.integrable_sq
      have hi1_12 : Integrable (fun ω ↦ ‖I 1 ω‖ ^ 2 + 2 * (I 1 ω * J 1 ω)) P := hi1.add hi12
      rw [hfn, integral_add hi1_12 hi2, integral_add hi1 hi12, integral_const_mul]
    linarith
  have horth_IB : ∫ ω, I 1 ω * (B m 1 ω - B m 0 ω) ∂P = 0 := by
    rw [← horth_IJ]
    exact (integral_congr_ae (hJ_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])).symm
  have hBm_zero : ∫ ω, (B m 1 ω - B m 0 ω) ∂P = 0 := by
    simpa only [Pi.sub_apply] using
      ((hB.isBrownianReal m).toIsPreBrownianReal.hasLaw_sub_of_le zero_le_one).integral_eq.trans
        integral_id_gaussianReal
  let X_half : Ω → ℝ := fun ω ↦ spdePointwise 1 (1 / 2) 6 1 2 (1 / 2) 0 B 1 ω (1 / 2)
  have hB_mem : MemLp (fun ω ↦ B m 1 ω - B m 0 ω) 2 P := hJ_mem.ae_eq hJ_ae
  have hXB_zero : ∫ ω, X_half ω * (B m 1 ω - B m 0 ω) ∂P = 0 := by
    let c₀ : ℝ := ∫ ω', X_half ω' ∂P
    have hprod_ae : (fun ω ↦ X_half ω * (B m 1 ω - B m 0 ω)) =ᵐ[P]
        fun ω ↦ c₀ * (B m 1 ω - B m 0 ω) + I 1 ω * (B m 1 ω - B m 0 ω) :=
      hrep.mono fun ω hω ↦ by dsimp only [X_half, c₀] at hω ⊢; rw [hω]; ring
    have hi_B : Integrable (fun ω ↦ c₀ * (B m 1 ω - B m 0 ω)) P :=
      (hB_mem.integrable one_le_two).const_mul c₀
    have hi_IB : Integrable (fun ω ↦ I 1 ω * (B m 1 ω - B m 0 ω)) P :=
      hI_mem.integrable_mul hB_mem
    rw [integral_congr_ae hprod_ae, integral_add hi_B hi_IB,
      integral_const_mul, hBm_zero, mul_zero, zero_add, horth_IB]
  let α_m : ℝ := ouModeDamping 1 2 6 m
  have hα_pos : 0 < α_m := ouModeDamping_pos_of_zero_pos one_pos two_ne_zero
    (by rw [ouModeDamping_apply]; linarith [spdeEigenvalue_nonneg zero_le_one 2 0]) m
  let hm : ℝ → ℝ := fun s ↦ (1 - Real.exp (-α_m * s)) / α_m
  have hhm_hd : ∀ s : ℝ, HasDerivAt hm (Real.exp (-α_m * s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -α_m * u) (-α_m) s := by
      simpa using (hasDerivAt_id s).const_mul (-α_m)
    refine (((hlin.exp.const_sub 1)).div_const α_m).congr_deriv ?_
    field_simp [hα_pos.ne']
  have hhm_cd : ContDiff ℝ 1 hm :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hhm_hd s).differentiableAt, by
      rw [show deriv hm = fun s ↦ Real.exp (-α_m * s) from funext fun s ↦ (hhm_hd s).deriv]
      fun_prop⟩
  have hhm0 : hm 0 = 0 := by simp [hm]
  have hibp := (integration_by_parts_spde_one hB (by norm_num : (0 : ℝ) < 1 / 2) 6
    one_pos two_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) isSmoothDirichletState_zero 1
    ![1 / 2] (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
    hf_bd m hhm_cd hhm0).2.2
  have hψ_one : ∀ s : ℝ≥0, deriv hm (s : ℝ) + α_m * hm (s : ℝ) = 1 := fun s ↦ by
    rw [(hhm_hd s).deriv]; dsimp [hm]; field_simp [hα_pos.ne']; ring
  let hPBm := (hB.isBrownianReal m).toIsPreBrownianReal
  let ψ_ibp : ℝ≥0 → ℝ := fun s ↦ deriv hm (s : ℝ) + α_m * hm (s : ℝ)
  have hψ_cont : Continuous ψ_ibp :=
    ((hhm_cd.continuous_deriv le_rfl).comp NNReal.continuous_coe).add
      (continuous_const.mul (hhm_cd.continuous.comp NNReal.continuous_coe))
  let ψLp : Lp ℝ 2 (timeMeasure 1) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure 1 hψ_cont).toLp ψ_ibp
  have hψLp_eq_ind : ψLp = indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) 1)
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
    apply Lp.ext
    have hae_Ioc : ∀ᵐ s ∂timeMeasure 1, s ∈ Ioc (0 : ℝ≥0) 1 := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [(IsPreBrownianReal.memLp_continuous_timeMeasure 1 hψ_cont).coeFn_toLp,
      indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2) (s := Ioc (0 : ℝ≥0) 1)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)), hae_Ioc]
      with s h1 h2 hs_mem
    rw [h1, h2, Set.indicator_of_mem hs_mem]
    exact hψ_one s
  have hW_ae : ⇑(hPBm.wienerIntegralL2 1 ψLp) =ᵐ[P] fun ω ↦ B m 1 ω - B m 0 ω := by
    rw [hψLp_eq_ind, hPBm.wienerIntegralL2_indicatorConstLp_Ioc_of_le 1 zero_le_one 1,
      min_self, min_eq_left zero_le_one, one_smul]
    filter_upwards [Lp.coeFn_sub (hPBm.toL2 1) (hPBm.toL2 0), hPBm.coeFn_toL2 1,
      hPBm.coeFn_toL2 0] with ω hsub h1 h0
    rw [hsub, Pi.sub_apply, h1, h0]
  have hrhs_zero : ∫ ω, f (fun i ↦ spdePointwise 1 (1 / 2) 6 1 2 (1 / 2) 0 B 1 ω
      ((![1 / 2] : Fin 1 → ℝ) i)) * ((1 / Real.sqrt 2) * Real.exp (dirichletEig m * (1 / 2)) *
        hPBm.wienerIntegralL2 1 ψLp ω) ∂P = 0 := by
    have hae_eq : (fun ω ↦ f (fun i ↦ spdePointwise 1 (1 / 2) 6 1 2 (1 / 2) 0 B 1 ω
          ((![1 / 2] : Fin 1 → ℝ) i)) * ((1 / Real.sqrt 2) * Real.exp (dirichletEig m * (1 / 2)) *
            hPBm.wienerIntegralL2 1 ψLp ω)) =ᵐ[P]
        fun ω ↦ ((1 / Real.sqrt 2) * Real.exp (dirichletEig m * (1 / 2))) *
          (X_half ω * (B m 1 ω - B m 0 ω)) :=
      hW_ae.mono fun ω hω ↦ by simp only [f, Matrix.cons_val_zero, X_half]; rw [hω]; ring
    rw [integral_congr_ae hae_eq, integral_const_mul, hXB_zero, mul_zero]
  have hlhs_ne : ∫ ω, (∑ i : Fin 1, cylPartialDeriv f i
      (fun j ↦ spdePointwise 1 (1 / 2) 6 1 2 (1 / 2) 0 B 1 ω ((![1 / 2] : Fin 1 → ℝ) j)) *
        tangentMode m hm 1 ((![1 / 2] : Fin 1 → ℝ) i)) ∂P ≠ 0 := by
    have hderiv1 : ∀ z, cylPartialDeriv f 0 z = 1 := cylPartialDeriv_proj_zero
    simp only [Fin.sum_univ_one, hderiv1, one_mul, Matrix.cons_val_zero,
      integral_const, probReal_univ, smul_eq_mul, tangentMode_apply, NNReal.coe_one]
    have hsin_ne : Real.sin (((m : ℝ) + 1) * π * (1 / 2)) ≠ 0 := by
      have harg : ((m : ℝ) + 1) * π * (1 / 2) = ((l 0 + 1 : ℕ) : ℝ) * π + π / 2 := by
        dsimp [m]; push_cast; ring
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      rcases neg_one_pow_eq_or ℝ (l 0 + 1) with h1 | h1 <;> rw [h1] <;> norm_num
    have hhm1_pos : 0 < hm 1 := by
      dsimp [hm]
      exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hα_pos
    exact mul_ne_zero hsin_ne hhm1_pos.ne'
  exact hlhs_ne (hibp.trans hrhs_zero)

/-- **Refutation of Theorem 4.7 (`\label{thm:logso}`,
`tex:1160-1167`)**: the claimed log-Sobolev inequality fails under all standing §2.1 hypotheses. -/
theorem not_thm_logso_inequality :
    ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (B : ℕ → ℝ≥0 → Ω → ℝ),
        @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ B P →
        ∀ (ε δ γ K M ρ : ℝ) (T : ℝ≥0) (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u),
          IsModelRegime ε δ γ K M ρ T →
          c2Const ε γ K ≤ 0 →
          1 - γ - ε + 4 * K < 0 →
          ∀ (n : ℕ) [NeZero n] (x : Fin n → ℝ),
            (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
            Function.Injective x →
            0 < cHat ρ x →
            ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
              (∃ C, ∀ i z, |cylPartialDeriv f i z| ≤ C) →
              let X : Ω → Fin n → ℝ := fun ω i ↦ spdePointwise ε δ γ K M ρ
                (toStateSpaceOfCont u hu.contDiff.continuous) B T ω (x i)
              P.entropy (fun ω ↦ (f (X ω)) ^ 2) ≤
                2 * ((Real.exp ((1 - γ - ε + 4 * K) * (T : ℝ)) - 1) / (1 - γ - ε + 4 * K)) *
                  ((n : ℝ) ^ 2 / cHat ρ x) *
                  ∫ ω, (∑ i : Fin n, ∑ j : Fin n,
                    kKernel ρ (x i) (x j) * cylPartialDeriv f i (X ω) *
                      cylPartialDeriv f j (X ω)) ∂P) := by
  intro hall
  obtain ⟨Ω, mΩ, _, P, ℱ, B, hB⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let c_ent : ℝ := (gaussianReal 0 1).entropy (fun z : ℝ ↦ z ^ 2)
  have hc_ent_pos : 0 < c_ent := entropy_sq_gaussianReal_one_pos
  let c₁ : ℝ := Real.exp (-2) * (1 - Real.exp (-8)) / 9
  have hexp8_lt : Real.exp (-8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let N : ℕ := Nat.ceil (1 / (2 * c₁ * c_ent)) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  let ρ : ℝ := 1 / ((2 * (N : ℝ)) ^ 2 * π ^ 2)
  let M : ℝ := 2 * (N : ℝ) * π
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hu0 : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) := isCompactlySupportedSmooth01_zero
  have hu0_eq := toStateSpaceOfCont_zero hu0.contDiff.continuous
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ z 0
  have hf_bd := cylPartialDeriv_proj_zero_bdd
  have hineq := hall Ω mΩ P ℱ B hB 1 (1 / 2) 6 1 M ρ 1 0 hu0
    (by rw [isModelRegime_iff]; refine ⟨zero_lt_one, le_rfl, by norm_num, by norm_num, one_pos,
          hM_pos, hρ_pos, zero_lt_one⟩)
    (by rw [c2Const_def]; norm_num)
    (by norm_num)
    1 ![1 / 2]
    (fun i ↦ by fin_cases i; norm_num)
    (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
    (by rw [cHat_singleton_eq]; exact kKernel_half_pos hρ_pos)
    f (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff hf_bd
  dsimp only at hineq
  have hderiv1 : ∀ z, cylPartialDeriv f 0 z = 1 := cylPartialDeriv_proj_zero
  simp only [hu0_eq, Fin.sum_univ_one, Matrix.cons_val_zero, hderiv1, mul_one, integral_const,
    probReal_univ, smul_eq_mul, Nat.cast_one, one_pow, NNReal.coe_one, cHat_singleton_eq] at hineq
  have hk_pos : 0 < kKernel ρ (1 / 2) (1 / 2) := kKernel_half_pos hρ_pos
  have hrhs_lt : 2 * ((Real.exp ((1 - 6 - 1 + 4 * 1) * 1) - 1) / (1 - 6 - 1 + 4 * 1)) *
      (1 / kKernel ρ (1 / 2) (1 / 2)) * kKernel ρ (1 / 2) (1 / 2) < 1 := by
    rw [mul_assoc, one_div_mul_cancel hk_pos.ne', mul_one,
      show (1 - 6 - 1 + 4 * 1 : ℝ) = -2 by norm_num, mul_one]
    have hpos_exp := Real.exp_pos (-2 : ℝ)
    linarith
  have hdamp0 : 0 < ouModeDamping 1 M 6 0 := by
    rw [ouModeDamping_apply]; linarith [spdeEigenvalue_nonneg zero_le_one M 0]
  have hlaw := hasLaw_spdePointwise_one_zero hB (by norm_num : (0 : ℝ) < 1 / 2)
    one_pos hM_pos.ne' hρ_pos 1 hdamp0 (1 / 2)
  have hent := entropy_sq_of_hasLaw_gaussianReal hlaw
  simp only [NNReal.coe_mk] at hent
  have hv_ge := (mode_var_sum_ge_of_N N hN1).2
  have hlhs_gt : 1 < P.entropy (fun ω ↦ (f fun i ↦ spdePointwise 1 (1 / 2) 6 1 M ρ 0 B 1 ω
      ((![1 / 2] : Fin 1 → ℝ) i)) ^ 2) := by
    have hfn : (fun ω ↦ (f fun i ↦ spdePointwise 1 (1 / 2) 6 1 M ρ 0 B 1 ω
        ((![1 / 2] : Fin 1 → ℝ) i)) ^ 2) =
        fun ω ↦ (spdePointwise 1 (1 / 2) 6 1 M ρ 0 B 1 ω (1 / 2)) ^ 2 := rfl
    rw [hfn, hent]
    have hN_gt : 1 / (2 * c₁ * c_ent) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil (1 / (2 * c₁ * c_ent))]
    have h1 : 1 < (N : ℝ) * (2 * c₁ * c_ent) := by
      have hm := (div_lt_iff₀ (by positivity)).mp hN_gt
      linarith
    have h2 : (N : ℝ) * (2 * c₁ * c_ent) ≤
        (∑' k : ℕ, (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ)) * c_ent := by
      calc (N : ℝ) * (2 * c₁ * c_ent) = ((N : ℝ) * (2 * c₁)) * c_ent := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hv_ge hc_ent_pos.le
    exact h1.trans_le h2
  linarith

/-- **Refutation of Corollary 4.8 (`\label{cor:poinc}`,
`tex:1234-1239`)**: the claimed Poincaré inequality fails under all standing §2.1 hypotheses. -/
theorem not_cor_poinc_inequality :
    ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (B : ℕ → ℝ≥0 → Ω → ℝ),
        @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ B P →
        ∀ (ε δ γ K M ρ : ℝ) (T : ℝ≥0) (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u),
          IsModelRegime ε δ γ K M ρ T →
          c2Const ε γ K ≤ 0 →
          1 - γ - ε + 4 * K < 0 →
          ∀ (n : ℕ) [NeZero n] (x : Fin n → ℝ),
            (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
            Function.Injective x →
            0 < cHat ρ x →
            ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
              (∃ C, ∀ i z, |cylPartialDeriv f i z| ≤ C) →
              let X : Ω → Fin n → ℝ := fun ω i ↦ spdePointwise ε δ γ K M ρ
                (toStateSpaceOfCont u hu.contDiff.continuous) B T ω (x i)
              Var[fun ω ↦ f (X ω); P] ≤
                ((Real.exp ((1 - γ - ε + 4 * K) * (T : ℝ)) - 1) / (1 - γ - ε + 4 * K)) *
                  ((n : ℝ) ^ 2 / cHat ρ x) *
                  ∫ ω, (∑ i : Fin n, ∑ j : Fin n,
                    kKernel ρ (x i) (x j) * cylPartialDeriv f i (X ω) *
                      cylPartialDeriv f j (X ω)) ∂P) := by
  intro hall
  obtain ⟨Ω, mΩ, _, P, ℱ, B, hB⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let c₁ : ℝ := Real.exp (-2) * (1 - Real.exp (-8)) / 9
  have hexp8_lt : Real.exp (-8 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let N : ℕ := Nat.ceil (1 / (2 * c₁)) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  let ρ : ℝ := 1 / ((2 * (N : ℝ)) ^ 2 * π ^ 2)
  let M : ℝ := 2 * (N : ℝ) * π
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hu0 : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) := isCompactlySupportedSmooth01_zero
  have hu0_eq := toStateSpaceOfCont_zero hu0.contDiff.continuous
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ z 0
  have hf_bd := cylPartialDeriv_proj_zero_bdd
  have hineq := hall Ω mΩ P ℱ B hB 1 (1 / 2) 6 1 M ρ 1 0 hu0
    (by rw [isModelRegime_iff]; refine ⟨zero_lt_one, le_rfl, by norm_num, by norm_num, one_pos,
          hM_pos, hρ_pos, zero_lt_one⟩)
    (by rw [c2Const_def]; norm_num)
    (by norm_num)
    1 ![1 / 2]
    (fun i ↦ by fin_cases i; norm_num)
    (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
    (by rw [cHat_singleton_eq]; exact kKernel_half_pos hρ_pos)
    f (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff hf_bd
  dsimp only at hineq
  have hderiv1 : ∀ z, cylPartialDeriv f 0 z = 1 := cylPartialDeriv_proj_zero
  simp only [hu0_eq, Fin.sum_univ_one, Matrix.cons_val_zero, hderiv1, mul_one, integral_const,
    probReal_univ, smul_eq_mul, one_mul, Nat.cast_one, one_pow, NNReal.coe_one,
    cHat_singleton_eq] at hineq
  have hk_pos : 0 < kKernel ρ (1 / 2) (1 / 2) := kKernel_half_pos hρ_pos
  have hrhs_lt : ((Real.exp (1 - 6 - 1 + 4) - 1) / (1 - 6 - 1 + 4)) *
      (1 / kKernel ρ (1 / 2) (1 / 2)) * kKernel ρ (1 / 2) (1 / 2) < 1 := by
    rw [mul_assoc, one_div_mul_cancel hk_pos.ne', mul_one,
      show (1 - 6 - 1 + 4 : ℝ) = -2 by norm_num]
    linarith [Real.exp_pos (-2 : ℝ)]
  have hdamp0 : 0 < ouModeDamping 1 M 6 0 := by
    rw [ouModeDamping_apply]; linarith [spdeEigenvalue_nonneg zero_le_one M 0]
  have hlaw := hasLaw_spdePointwise_one_zero hB (by norm_num : (0 : ℝ) < 1 / 2)
    one_pos hM_pos.ne' hρ_pos 1 hdamp0 (1 / 2)
  have hvar : Var[fun ω ↦ f (fun i ↦ spdePointwise 1 (1 / 2) 6 1 M ρ 0 B 1 ω
      ((![1 / 2] : Fin 1 → ℝ) i)); P] =
      ∑' k : ℕ, (sineModeIterDeriv 0 k (1 / 2)) ^ 2 * (ouModeVar 1 M 6 ρ 1 k : ℝ) := by
    let X₀ : Ω → ℝ := fun ω ↦ spdePointwise 1 (1 / 2) 6 1 M ρ 0 B 1 ω (1 / 2)
    have hfn : (fun ω ↦ f (fun i ↦ spdePointwise 1 (1 / 2) 6 1 M ρ 0 B 1 ω
        ((![1 / 2] : Fin 1 → ℝ) i))) = X₀ := rfl
    rw [hfn]
    have hm := variance_id_map hlaw.aemeasurable
    change Var[id; P.map X₀] = Var[X₀; P] at hm
    rw [hlaw.map_eq, variance_id_gaussianReal] at hm
    exact hm.symm
  rw [hvar] at hineq
  have hv_ge := (mode_var_sum_ge_of_N N hN1).2
  have hN_gt : 1 / (2 * c₁) < (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil (1 / (2 * c₁))]
  have h1 : 1 < (N : ℝ) * (2 * c₁) := (div_lt_iff₀ (by positivity)).mp hN_gt
  have hlt := h1.trans_le (hv_ge.trans hineq)
  linarith

/-- **Refutation of Theorem 4.9 (`\label{thm:4.8}`, `tex:1247-1266`)**:
under the renormalization relation `(4.18)` (`K(T) = T^{-κ}`, `ε(T) = 1/T`, `δ(T) = 1/T`,
`γ = n² γ*`, `ρ(T) = 1/T`) with all standing §2.1 hypotheses satisfied (`1 ≤ T`, `IsModelRegime`,
`c2Const ≤ 0`, `1 - γ - ε + 4 * K < 0`, `0 < cHat (1/T) x`), the claimed bound
`Ent(F(X̂)²) ≤ C(T) ∑_j E[|∇_j f(X̂)|²]` is false. -/
theorem not_thm_4_8_renormalized_lsi :
    ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (B : ℕ → ℝ≥0 → Ω → ℝ),
        @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ B P →
        ∀ (n : ℕ) [NeZero n] (κ γ_star M : ℝ) (T : ℝ≥0)
          (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u) (x : Fin n → ℝ),
          0 < κ → 1 < γ_star → (1 : ℝ≥0) ≤ T →
          IsModelRegime (1 / (T : ℝ)) (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star)
            ((T : ℝ) ^ (-κ)) M (1 / (T : ℝ)) (T : ℝ) →
          c2Const (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T : ℝ) ^ (-κ)) ≤ 0 →
          1 - (n : ℝ) ^ 2 * γ_star - 1 / (T : ℝ) + 4 * (T : ℝ) ^ (-κ) < 0 →
          (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
          Function.Injective x →
          0 < cHat (1 / (T : ℝ)) x →
          ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
            (∃ C, ∀ i z, |cylPartialDeriv f i z| ≤ C) →
            let X : Ω → Fin n → ℝ := fun ω i ↦ spdePointwise
              (1 / (T : ℝ)) (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T : ℝ) ^ (-κ)) M
              (1 / (T : ℝ)) (toStateSpaceOfCont u hu.contDiff.continuous) B T ω (x i)
            P.entropy (fun ω ↦ (f (X ω)) ^ 2) ≤
              cRenormConst n κ γ_star x (T : ℝ) *
                ∑ j : Fin n, ∫ ω, |cylPartialDeriv f j (X ω)| ^ 2 ∂P) := by
  intro hall
  obtain ⟨Ω, mΩ, _, P, ℱ, B, hB⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hu0 : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) := isCompactlySupportedSmooth01_zero
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ z 0
  have hf_bd := cylPartialDeriv_proj_zero_bdd
  have h2pow : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
  have hineq := hall Ω mΩ P ℱ B hB 1 1 5 2 2 0 hu0 ![1 / 2]
    one_pos (by norm_num) (by norm_num)
    (by rw [isModelRegime_iff, NNReal.coe_ofNat, h2pow]; norm_num)
    (by rw [c2Const_def, NNReal.coe_ofNat, h2pow]; norm_num)
    (by rw [NNReal.coe_ofNat, h2pow]; norm_num)
    (fun i ↦ by fin_cases i; norm_num)
    (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
    (by rw [NNReal.coe_ofNat, cHat_singleton_eq]; exact kKernel_half_pos (by norm_num))
    f (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff hf_bd
  dsimp only at hineq
  have hderiv1 : ∀ z, cylPartialDeriv f 0 z = 1 := cylPartialDeriv_proj_zero
  simp only [Fin.sum_univ_one, hderiv1, abs_one, one_pow, integral_const, probReal_univ,
    smul_eq_mul, mul_one, Nat.cast_one, NNReal.coe_ofNat] at hineq
  let K₂ : ℝ := (2 : ℝ) ^ (-(1 : ℝ))
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; rw [h2pow]; norm_num
  let F_rv : Ω → ℝ := fun ω ↦ spdePointwise (1 / 2) (1 / 2) ((1 : ℝ) ^ 2 * 5)
    K₂ 2 (1 / 2) (toStateSpaceOfCont 0 hu0.contDiff.continuous) B 2 ω (1 / 2)
  have hD_int_bd := integral_deriv_spdePointwise_sq_and_pow_four_le hB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) ((1 : ℝ) ^ 2 * 5)
    (K := K₂) (M := 2) (ρ := 1 / 2) hK₂_pos
    two_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [c2Const_def]; dsimp [K₂]; rw [h2pow]; norm_num)
    hu0 2
  let Dsq : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..1,
    (deriv (spdePointwise (1 / 2) (1 / 2) ((1 : ℝ) ^ 2 * 5) K₂ 2 (1 / 2)
      (toStateSpaceOfCont 0 hu0.contDiff.continuous) B 2 ω) y) ^ 2
  have hF_sq_ae : ∀ᵐ ω ∂P, (F_rv ω) ^ 2 ≤ Dsq ω := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) ((1 : ℝ) ^ 2 * 5)
      (K := K₂) (M := 2) (ρ := 1 / 2) hK₂_pos
      two_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
      (isSmoothDirichletState_toStateSpaceOfCont hu0) hω 2
    have hcd := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).1
    have h0 : sineSeriesEval (spdeMildSol (1 / 2) (1 / 2) ((1 : ℝ) ^ 2 * 5)
        K₂ 2 (1 / 2) (toStateSpaceOfCont 0 hu0.contDiff.continuous) B 2 ω) 0 =
        0 := by
      have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 0
      simp only [Function.iterate_zero, id_eq, sineModeIterDeriv_zero, mul_zero, Real.sin_zero,
        mul_zero, tsum_zero] at h0_eval
      exact h0_eval
    exact sq_le_integral_deriv_sq_of_apply_zero (hcd.of_le (by exact_mod_cast le_top)) h0
      ⟨by norm_num, by norm_num⟩
  have hF_meas : AEStronglyMeasurable F_rv P := by
    have hZ_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) ((1 : ℝ) ^ 2 * 5)
      (K := K₂) hK₂_pos.le 2 (ρ := 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (toStateSpaceOfCont 0 hu0.contDiff.continuous) 2).1
    let fn_N : ℕ → Ω → ℝ := fun M_cut ω ↦
      ∑ k ∈ Finset.range M_cut,
        sineBasis.repr (spdeMildSol (1 / 2) (1 / 2) ((1 : ℝ) ^ 2 * 5) K₂ 2
          (1 / 2) (toStateSpaceOfCont 0 hu0.contDiff.continuous) B 2 ω) k *
          sineModeIterDeriv 0 k (1 / 2)
    have hfn_sm : ∀ M_cut : ℕ, AEStronglyMeasurable (fn_N M_cut) P := fun M_cut ↦ by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
      have hk : AEStronglyMeasurable (fun ω ↦ sineBasis.repr (spdeMildSol (1 / 2) (1 / 2)
          ((1 : ℝ) ^ 2 * 5) K₂ 2 (1 / 2)
          (toStateSpaceOfCont 0 hu0.contDiff.continuous) B 2 ω) k) P := by
        simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
          (continuous_const.inner continuous_id : Continuous fun v : StateSpace ↦
            ⟪sineBasis k, v⟫_ℝ).comp_aestronglyMeasurable hZ_lp.aestronglyMeasurable
      exact hk.mul_const _
    refine aestronglyMeasurable_of_tendsto_ae atTop hfn_sm ?_
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) ((1 : ℝ) ^ 2 * 5)
      (K := K₂) (M := 2) (ρ := 1 / 2) hK₂_pos
      two_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
      (isSmoothDirichletState_toStateSpaceOfCont hu0) hω 2
    have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 (1 / 2)
    simp only [Function.iterate_zero, id_eq] at h0_eval
    have hs : Summable fun k : ℕ ↦
        sineBasis.repr (spdeMildSol (1 / 2) (1 / 2) ((1 : ℝ) ^ 2 * 5) K₂ 2
          (1 / 2) (toStateSpaceOfCont 0 hu0.contDiff.continuous) B 2 ω) k *
          sineModeIterDeriv 0 k (1 / 2) := by
      have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_ω 1)).1
      simp only [pow_zero, mul_one] at hs0
      refine Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      calc |sineBasis.repr _ k| * |sineModeIterDeriv 0 k (1 / 2)|
          ≤ |sineBasis.repr _ k| * (Real.sqrt 2 * 1) :=
            mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k (1 / 2))
              (abs_nonneg _)
        _ = _ := by ring
    change Tendsto _ atTop (𝓝 (sineSeriesEval _ (1 / 2)))
    rw [h0_eval]
    exact hs.hasSum.tendsto_sum_nat
  have hF2_int : Integrable (fun ω ↦ (F_rv ω) ^ 2) P :=
    hD_int_bd.1.mono' (hF_meas.pow 2)
      (hF_sq_ae.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  have hF4_int : Integrable (fun ω ↦ (F_rv ω) ^ 4) P :=
    hD_int_bd.2.2.1.mono' (hF_meas.pow 4)
      (hF_sq_ae.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (F_rv ω) ^ 4 = ((F_rv ω) ^ 2) ^ 2 := by ring
          _ ≤ (Dsq ω) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hω 2)
  have hF2log_int : Integrable (fun ω ↦ (F_rv ω) ^ 2 * Real.log ((F_rv ω) ^ 2)) P := by
    have hlog_m : Measurable fun r : ℝ ↦ r ^ 2 * Real.log (r ^ 2) :=
      (continuous_pow 2).measurable.mul (continuous_pow 2).measurable.log
    refine ((integrable_const (1 : ℝ)).add hF4_int).mono'
      (hlog_m.comp_aemeasurable hF_meas.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    let y : ℝ := (F_rv ω) ^ 2
    have hy : 0 ≤ y := sq_nonneg _
    have hbd : |y * Real.log y| ≤ 1 + y ^ 2 := by
      rcases eq_or_lt_of_le hy with h0 | hy_pos
      · rw [← h0]; simp
      · rcases le_or_gt y 1 with hy1 | hy1
        · have hlog_nonpos : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy1
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy_pos.le hlog_nonpos),
            ← mul_neg, ← Real.log_inv]
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
          have hmul := mul_le_mul_of_nonneg_left h1 hy_pos.le
          rw [mul_sub, mul_inv_cancel₀ hy_pos.ne', mul_one] at hmul
          linarith [sq_nonneg y]
        · have hlog_pos : 0 < Real.log y := Real.log_pos hy1
          rw [abs_of_pos (mul_pos hy_pos hlog_pos)]
          have h1 := Real.log_le_sub_one_of_pos hy_pos
          nlinarith [mul_le_mul_of_nonneg_left h1 hy_pos.le]
    calc |(F_rv ω) ^ 2 * Real.log ((F_rv ω) ^ 2)| = |y * Real.log y| := rfl
      _ ≤ 1 + y ^ 2 := hbd
      _ = 1 + (F_rv ω) ^ 4 := by dsimp [y]; ring
  have hent_nn : 0 ≤ P.entropy (fun ω ↦ (F_rv ω) ^ 2) :=
    Measure.entropy_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hF2_int hF2log_int
  have hent_eq : P.entropy (fun ω ↦ (f fun i ↦ spdePointwise (1 / 2) (1 / 2) (1 * 5)
      ((2 : ℝ) ^ (-(1 : ℝ))) 2 (1 / 2) (toStateSpaceOfCont 0 hu0.contDiff.continuous) B 2 ω
      ((![1 / 2] : Fin 1 → ℝ) i)) ^ 2) = P.entropy (fun ω ↦ (F_rv ω) ^ 2) := by
    congr 1; ext ω; simp [f, F_rv, K₂]
  rw [hent_eq] at hineq
  have hneg := cRenormConst_neg_at_two
  linarith

end

end Papers.arxiv_2510_01950
