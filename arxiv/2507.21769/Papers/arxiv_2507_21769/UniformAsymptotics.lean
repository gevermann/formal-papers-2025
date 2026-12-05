/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.UniformApplication

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Uniform Estimator Asymptotics in the Overestimate Regime (`θ₀ ≤ θp`)

Formalization of Proposition 5, Part 3 (`\ref{prop: thetahat}`, `L1737–1749`) from Amorino and
Gloter, *Factorization by extremal privacy mechanisms: new insights into efficiency*
(`arXiv:2507.21769v2`). When the preliminary threshold estimate satisfies `θ₀ ≤ θp` (with `0 < α`
and `0 < θ₀`), the two-stage Bernoulli `α`-LDP estimator `unifEstimator θp α Z n` converges
almost surely to `θp` and satisfies `√n (θ̂_n - θp) ⟹ 𝒩(0, (θp)^2 e^α / (e^α - 1)^2)`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- Asymptotic variance: `unifAsympVarOverestimate`, `unifAsympVarOverestimate_def`,
  `unifAsympVarOverestimate_pos`, `unifAsympVarOverestimate_nonneg`,
  `unifAsympVarOverestimate_eq_unifAsympVar`.
- Strong consistency and CLT for `θ₀ ≤ θp`: `unifEstimator_tendsto_ae_ge`,
  `unifEstimator_clt_ge`.
- Non-vacuity: `exists_uniform_application_part3_witness`.

## Source correspondence

Corresponds to `FactorizationFisher.tex`, Subsection 5.2.2,
Proposition `\ref{prop: thetahat}` Part 3 (`L1722–1774`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2507_21769

/-- Asymptotic variance `θp^2 * e^α / (e^α - 1)^2` of `√n (θ̂_n - θp)` when the preliminary
threshold estimate satisfies `θ₀ ≤ θp`. -/
noncomputable def unifAsympVarOverestimate (θp α : ℝ) : ℝ :=
  θp ^ 2 * Real.exp α / (Real.exp α - 1) ^ 2

/-- Definitional unfolding of `unifAsympVarOverestimate`. -/
lemma unifAsympVarOverestimate_def (θp α : ℝ) : unifAsympVarOverestimate θp α =
    θp ^ 2 * Real.exp α / (Real.exp α - 1) ^ 2 := by rfl

/-- Strict positivity of `unifAsympVarOverestimate θp α` for `0 < α` and `0 < θp`. -/
theorem unifAsympVarOverestimate_pos {θp α : ℝ} (hα : 0 < α) (hθp : 0 < θp) :
    0 < unifAsympVarOverestimate θp α := by
  have hsub : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  rw [unifAsympVarOverestimate_def]
  positivity

/-- Nonnegativity of `unifAsympVarOverestimate θp α`. -/
theorem unifAsympVarOverestimate_nonneg (θp α : ℝ) : 0 ≤ unifAsympVarOverestimate θp α := by
  rw [unifAsympVarOverestimate_def]
  positivity

/-- Agreement `unifAsympVarOverestimate θp α = unifAsympVar θp θp α` at the boundary `θ₀ = θp`
for nonzero `α` and `θp`. -/
theorem unifAsympVarOverestimate_eq_unifAsympVar {θp α : ℝ} (hα : α ≠ 0) (hθp : θp ≠ 0) :
    unifAsympVarOverestimate θp α = unifAsympVar θp θp α := by
  have hsub : Real.exp α - 1 ≠ 0 :=
    fun h ↦ hα (Real.exp_injective (by rw [Real.exp_zero]; exact sub_eq_zero.mp h))
  rw [unifAsympVarOverestimate_def, unifAsympVar_def]
  field_simp [hθp, hsub]
  ring

private lemma integrable_of_binary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : AEMeasurable X P)
    (hbin : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) : Integrable X P :=
  Integrable.of_bound hmeas.aestronglyMeasurable 1 (hbin.mono fun _ hω ↦ by
    rcases hω with h | h <;> simp [h])

private lemma tendsto_measureReal_abs_sub_ge_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → Ω → ℝ} {c : ℝ}
    (hs : ∀ n, AEMeasurable (s n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ s n ω) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real { ω | ε ≤ |s n ω - c| }) atTop (𝓝 0) := by
  have h1 := (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hs n).aestronglyMeasurable) hae)
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have h2 : Tendsto (fun n ↦ (P { ω | ENNReal.ofReal ε ≤ edist (s n ω) c }).toReal)
      atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun n ↦ P { ω | ENNReal.ofReal ε ≤ edist (s n ω) c })
      atTop (𝓝 0)
    simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  refine h2.congr fun n ↦ ?_
  rw [measureReal_def]; congr 2; ext ω
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

/-- Strong convergence `unifEstimator θp α Z n → θp` almost surely when `θ₀ ≤ θp`, for i.i.d.
`{0, 1}`-valued observations with `E[Z_i] = unifPublicProb θp α θ₀`. -/
theorem unifEstimator_tendsto_ae_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ₀ θp α : ℝ} (hα : 0 < α) (hθ₀ : 0 < θ₀) (hge : θ₀ ≤ θp)
    {Z : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hindep : iIndepFun Z P) (hbin : ∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1)
    (hmean : ∫ ω, Z 0 ω ∂P = unifPublicProb θp α θ₀) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ unifEstimator θp α Z n ω) atTop (𝓝 θp) := by
  have hθp : 0 < θp := lt_of_lt_of_le hθ₀ hge
  have h := unifEstimator_tendsto_ae hα hθ₀ hθp hident hindep hbin hmean
  rwa [max_eq_right hge] at h

/-- Asymptotic normality when `0 < θ₀ ≤ θp`: `unifEstimator θp α Z n` converges almost surely to
`θp` and `√n (θ̂_n - θp) ⟹ 𝒩(0, unifAsympVarOverestimate θp α)`. -/
theorem unifEstimator_clt_ge {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ₀ θp α : ℝ} (hα : 0 < α) (hθ₀ : 0 < θ₀) (hge : θ₀ ≤ θp)
    {Z : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hindep : iIndepFun Z P) (hbin : ∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1)
    (hmean : ∫ ω, Z 0 ω ∂P = unifPublicProb θp α θ₀)
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 ⟨unifAsympVarOverestimate θp α,
      unifAsympVarOverestimate_nonneg θp α⟩) P') :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ unifEstimator θp α Z n ω) atTop (𝓝 θp)) ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (unifEstimator θp α Z n ω - θp))
      atTop W (fun _ ↦ P) P' := by
  have hθp : 0 < θp := lt_of_lt_of_le hθ₀ hge
  refine ⟨unifEstimator_tendsto_ae_ge hα hθ₀ hge hident hindep hbin hmean, ?_⟩
  set p := unifPublicProb θp α θ₀
  have hp_ioo := unifPublicProb_mem_Ioo hα hθ₀ hθp
  have hσ2_pos : 0 < p * (1 - p) := mul_pos hp_ioo.1 (sub_pos.mpr hp_ioo.2)
  set σ := √(p * (1 - p))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_sq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt hσ2_pos.le
  let Y : ℕ → Ω → ℝ := fun i ω ↦ (Z i ω - p) / σ
  have hZ0_int : Integrable (Z 0) P := integrable_of_binary (hident 0).aemeasurable_fst hbin
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident i).comp (u := fun x : ℝ ↦ (x - p) / σ) (by fun_prop)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ x ↦ (x - p) / σ) (fun _ ↦ by fun_prop)
  have hY0_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    dsimp only [Y]
    rw [integral_div, integral_sub hZ0_int (integrable_const p), hmean, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hY0_sq : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
    have hsq_ae : (fun ω ↦ Y 0 ω ^ 2) =ᵐ[P] fun ω ↦ ((1 - 2 * p) * Z 0 ω + p ^ 2) / σ ^ 2 := by
      filter_upwards [hbin] with ω hω
      dsimp only [Y]; rw [div_pow]; rcases hω with h | h <;> rw [h] <;> ring
    rw [integral_congr_ae hsq_ae, integral_div,
      integral_add (hZ0_int.const_mul _) (integrable_const _), integral_const_mul, hmean,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hσ_sq,
      show (1 - 2 * p) * p + p ^ 2 = p * (1 - p) by ring, div_self hσ2_pos.ne']
  set A : ℝ := -θp * (1 + Real.exp α) * σ
  let c : ℕ → ℕ → ℝ := fun n _ ↦ if n = 0 then 0 else A / √(n : ℝ)
  let v_num : ℝ≥0 := ⟨A ^ 2, sq_nonneg A⟩
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop (𝓝 (v_num : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    change A ^ 2 = _
    simp only [c, hn0, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, |c n j| ≤ ε := by
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ |A| / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [(tendsto_order.mp htend).2 ε hε, eventually_ge_atTop 1] with n hn hn1 j _
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    simp only [c, hn0, ↓reduceIte, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hn.le
  let X_num : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, c n j * Y j ω
  have hclt_num : TendstoInDistribution X_num atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 v_num) :=
    ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib hY0_mean hY0_sq hY_indep
      hY_ident hc_sq hc_max (HasLaw.id (μ := gaussianReal 0 v_num))
  let s : ℕ → Ω → ℝ := fun n ω ↦ (1 + Real.exp α) * sampleMean Z n ω - 1
  set d : ℝ := Real.exp α - 1
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hd_pos : 0 < d := sub_pos.mpr hexp
  have hden_pos : (1 + Real.exp α : ℝ) ≠ 0 := by linarith
  have hp_eq : p = Real.exp α / (1 + Real.exp α) := by
    dsimp only [p]; rw [unifPublicProb_apply, min_eq_right ((one_le_div hθ₀).mpr hge)]
    field_simp [hden_pos]; ring
  have h1mp : 1 - p = 1 / (1 + Real.exp α) := by
    rw [hp_eq]; field_simp [hden_pos]; ring
  have hp_den : (1 + Real.exp α) * p - 1 = d := by
    rw [hp_eq]; dsimp only [d]; field_simp [hden_pos]
  have hs_meas : ∀ n, AEMeasurable (s n) P := fun n ↦ by
    have hs_eq : s n =
        fun ω ↦ (1 + Real.exp α) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω) - 1 := by
      ext ω; simp only [s, sampleMean_apply]
    rw [hs_eq]
    exact ((((Finset.aemeasurable_sum (Finset.range n) fun i _ ↦ (hident i).aemeasurable_fst).congr
      (.of_forall fun ω ↦ Finset.sum_apply ω _ _)).const_mul (n : ℝ)⁻¹).const_mul
      (1 + Real.exp α)).sub aemeasurable_const
  have hs_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ s n ω) atTop (𝓝 d) := by
    have hslln := ProbabilityTheory.strong_law_ae Z hZ0_int (fun _ _ h ↦ hindep.indepFun h) hident
    rw [hmean] at hslln
    filter_upwards [hslln] with ω hω
    have hmean_tend : Tendsto (fun n ↦ sampleMean Z n ω) atTop (𝓝 p) := by
      simpa [sampleMean_apply, smul_eq_mul] using hω
    have hs_t := ((tendsto_const_nhds (x := 1 + Real.exp α)).mul hmean_tend).sub
      (tendsto_const_nhds (x := 1))
    rwa [hp_den] at hs_t
  have hs_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real { ω | ε ≤ |s n ω - d| }) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_abs_sub_ge_of_tendsto_ae hs_meas hs_ae hε
  have hdiv : TendstoInDistribution (fun n ω ↦ X_num n ω / s n ω) atTop (fun y : ℝ ↦ y / d)
      (fun _ ↦ P) (gaussianReal 0 v_num) :=
    hclt_num.div_of_tendsto_measure_abs_sub_ge hd_pos.ne' hs_meas hs_prob
  have hvar_eq : v_num / NNReal.mk (d ^ 2) (sq_nonneg d) =
      ⟨unifAsympVarOverestimate θp α, unifAsympVarOverestimate_nonneg θp α⟩ := by
    apply NNReal.eq; change A ^ 2 / d ^ 2 = unifAsympVarOverestimate θp α
    have hA2 : A ^ 2 = θp ^ 2 * (1 + Real.exp α) ^ 2 * (p * (1 - p)) := by
      dsimp only [A]; rw [mul_pow, mul_pow, hσ_sq]; ring
    rw [hA2, h1mp, hp_eq, unifAsympVarOverestimate_def]; dsimp only [d]
    field_simp [hden_pos, hd_pos.ne']
  have hlaw_div : HasLaw (fun y : ℝ ↦ y / d)
      (gaussianReal 0 ⟨unifAsympVarOverestimate θp α, unifAsympVarOverestimate_nonneg θp α⟩)
      (gaussianReal 0 v_num) :=
    congrArg₂ gaussianReal (zero_div d) hvar_eq ▸
      ProbabilityTheory.gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0 v_num)) d
  let T : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) * (unifEstimator θp α Z n ω - θp)
  have hT_meas : ∀ n, AEMeasurable (T n) P := fun n ↦ by
    have hT_eq : T n = fun ω ↦ √(n : ℝ) * (θp * (Real.exp α - 1) / s n ω - θp) := by
      ext ω; simp only [T, s, unifEstimator_apply]
    rw [hT_eq]
    exact ((aemeasurable_const.div (hs_meas n)).sub aemeasurable_const).const_mul (√(n : ℝ))
  have hT_eq_of_ne : ∀ (n : ℕ) (ω : Ω), s n ω ≠ 0 → X_num n ω / s n ω = T n ω := by
    intro n ω hsne
    by_cases hn0 : n = 0
    · subst hn0; simp [X_num, T, c]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hX_eq : X_num n ω = -θp * (1 + Real.exp α) * √(n : ℝ) * (sampleMean Z n ω - p) := by
        dsimp only [X_num, c, Y]
        simp only [hn0, ↓reduceIte, sampleMean_apply]
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        dsimp only [A]
        field_simp [hσ_pos.ne', hsqrt_pos.ne', hn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]
      have hθp_eq : θp * (Real.exp α - 1) = θp * ((1 + Real.exp α) * p - 1) := by
        rw [hp_den]
      rw [hX_eq]
      dsimp only [T]
      simp only [unifEstimator_apply]
      change (-θp * (1 + Real.exp α) * √(n : ℝ) * (sampleMean Z n ω - p)) / s n ω =
        √(n : ℝ) * (θp * (Real.exp α - 1) / s n ω - θp)
      rw [hθp_eq]; field_simp [hsne]; dsimp only [s]; ring
  have hT_dist : TendstoInDistribution T atTop (fun y : ℝ ↦ y / d)
      (fun _ ↦ P) (gaussianReal 0 v_num) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hdiv hT_meas fun ε hε ↦ ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hs_prob (d / 2) (half_pos hd_pos))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_cases hs0 : s n ω = 0
    · rw [hs0, zero_sub, abs_neg, abs_of_pos hd_pos]; linarith
    · exfalso; rw [hT_eq_of_ne n ω hs0, dist_self] at hω; exact not_le_of_gt hε hω
  refine ⟨hT_dist.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have hlim_eq :
      (⟨(gaussianReal 0 v_num).map (fun y : ℝ ↦ y / d), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw_div.map_eq.trans hW.map_eq.symm)
  exact hlim_eq ▸ hT_dist.tendsto

/-- Active non-vacuity witness for `unifEstimator_clt_ge`: for `α = 1`, `θ₀ = 1`, `θp = 2`, the
i.i.d. Bernoulli sequence on `ℕ → ℝ` with parameter `unifPublicProb 2 1 1` satisfies all
hypotheses of `unifEstimator_clt_ge`. -/
theorem exists_uniform_application_part3_witness :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (Z : ℕ → (ℕ → ℝ) → ℝ),
      (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧ iIndepFun Z P ∧
      (∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1) ∧ (∫ ω, Z 0 ω ∂P = unifPublicProb 2 1 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ unifEstimator 2 1 Z n ω) atTop (𝓝 2)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (unifEstimator 2 1 Z n ω - 2))
        atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 (NNReal.mk (unifAsympVarOverestimate 2 1)
          (unifAsympVarOverestimate_nonneg 2 1))) := by
  set p : ℝ := unifPublicProb 2 1 1
  have hp_ioo := unifPublicProb_mem_Ioo (θp := 2) (α := 1) (θ := 1) one_pos one_pos two_pos
  let pI : unitInterval := ⟨p, ⟨hp_ioo.1.le, hp_ioo.2.le⟩⟩
  let Q : Measure ℝ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) pI
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hmap : ∀ i : ℕ, P.map (Z i) = Q := fun i ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q) i
  have hident : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hmap i, hmap 0]⟩
  have hindep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hbin_Q : ∀ᵐ x ∂Q, x = 0 ∨ x = 1 := by
    rw [ae_iff]
    exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem pI
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)).compl
      (by simp) (by simp)
  have hbin : ∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1 :=
    ae_of_ae_map (hident 0).aemeasurable_fst (hmap 0 ▸ hbin_Q)
  have hmean : ∫ ω, Z 0 ω ∂P = p := by
    have h1 : ∫ ω, Z 0 ω ∂P = ∫ x, x ∂Q := by
      rw [← hmap 0]
      exact (integral_map (hident 0).aemeasurable_fst aestronglyMeasurable_id).symm
    rw [h1, ProbabilityTheory.integral_bernoulliMeasure]; simp [pI]
  let vW : ℝ≥0 := NNReal.mk (unifAsympVarOverestimate 2 1) (unifAsympVarOverestimate_nonneg 2 1)
  have hclt := unifEstimator_clt_ge (Ω' := ℝ) (P' := gaussianReal 0 vW)
    one_pos one_pos one_le_two hident hindep hbin hmean (HasLaw.id (μ := gaussianReal 0 vW))
  exact ⟨P, inferInstance, Z, hident, hindep, hbin, hmean, hclt.1, hclt.2⟩

end Papers.arxiv_2507_21769
