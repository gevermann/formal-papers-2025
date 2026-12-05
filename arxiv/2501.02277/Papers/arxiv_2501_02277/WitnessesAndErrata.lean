module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277 (v1), https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02277.WitnessDistributions
public import Papers.arxiv_2501_02277.LimitRegimesI_III
public import Papers.arxiv_2501_02277.LimitRegimeIV
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Moments Dichotomies, Full Regime Realizations, and Source Discrepancy Counterexamples

Formalizes the remaining foundational remarks, end-to-end joint model realizations, and compiling
counterexamples for statement discrepancies in Kosto V. Mitov and Nikolay M. Yanev, *On a class
of critical Markov branching processes with non-homogeneous Poisson immigration*
(`arXiv:2501.02277v1`):

- **Criticality and offspring variance dichotomy**:
  every law satisfying `IsCriticalInfiniteVarOffspring ν_ξ γ L` has finite mean
  $\mathbf{E}[\xi] = 1$; its variance is infinite (`eVar[Nat.cast; ν_ξ] = ⊤`) when $\gamma < 1$,
  whereas when $\gamma = 1$ it can be either finite (`Var[Nat.cast; ν_ξ] = 2b` when $L(x) \to b$,
  witnessed by `fairCoinOffspring`) or infinite (`eVar[Nat.cast; logVarOffspring] = ⊤`).
- **Immigrant mean dichotomy**: every law satisfying
  `IsInfiniteMeanImmigrant ν_I α l` has infinite expectation (`¬ Integrable Nat.cast ν_I`) when
  $\alpha < 1$, whereas when $\alpha = 1$ it can be either infinite (`harmonicLogImmigrant`) or
  finite ($\mathbf{E}[I_k] = m$ when $l(x) \to m$, witnessed by `unitImmigrant`).
- **End-to-end joint model realizations across all four regimes**: instantiates `MBPNPIProcess` via
  `exists_mbpnpiProcess` together with all standing and regime-specific limit theorems from
  Sections 4–5 across Regimes (i)–(iv).
- **Compiling counterexamples for compiled source discrepancies**: genuine-carrier disproofs
  satisfying all standing paper hypotheses for the five statement/proof discrepancies documented
  under `## Formalization Notes` in `Papers/arxiv_2501_02277/README.md`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02277.integrable_natCast_of_isCriticalInfiniteVarOffspring`,
  `Papers.arxiv_2501_02277.expectation_natCast_eq_one_of_isCriticalInfiniteVarOffspring`:
  criticality ($\mathbf{E}[\xi] = 1$).
- `Papers.arxiv_2501_02277.evariance_eq_top_of_isCriticalInfiniteVarOffspring_lt_one`,
  `Papers.arxiv_2501_02277.variance_eq_of_isCriticalInfiniteVarOffspring_one_tendsto`,
  `Papers.arxiv_2501_02277.evariance_logVarOffspring_eq_top`,
  `Papers.arxiv_2501_02277.variance_fairCoinOffspring_eq_one`: offspring variance dichotomy.
- `Papers.arxiv_2501_02277.not_integrable_natCast_of_isInfiniteMeanImmigrant_lt_one`,
  `Papers.arxiv_2501_02277.expectation_eq_of_isInfiniteMeanImmigrant_one_tendsto`,
  `Papers.arxiv_2501_02277.not_integrable_harmonicLogImmigrant`,
  `Papers.arxiv_2501_02277.expectation_unitImmigrant_eq_one`: immigrant mean dichotomy.
- `Papers.arxiv_2501_02277.exists_mbpnpi_regime_i`,
  `Papers.arxiv_2501_02277.exists_mbpnpi_regime_i_alpha_one`,
  `Papers.arxiv_2501_02277.exists_mbpnpi_regime_ii`,
  `Papers.arxiv_2501_02277.exists_mbpnpi_regime_iii`,
  `Papers.arxiv_2501_02277.exists_mbpnpi_regime_iv`: end-to-end realizations of all four limit
  regimes.
- `Papers.arxiv_2501_02277.erratum_yanev_pgf_zero_ne_one`,
  `Papers.arxiv_2501_02277.erratum_yanev12_lower_limit_nine`,
  `Papers.arxiv_2501_02277.erratum_regime_i_alpha_one_tail`,
  `Papers.arxiv_2501_02277.erratum_regime_ii_literalW_and_gamma_one`,
  `Papers.arxiv_2501_02277.erratum_regime_iv_finite_time_and_rho_mu`: formalization-notes
  counterexamples.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277v1`):
- Section 3: criticality, variance
  dichotomy, and immigrant mean dichotomy.
- Sections 2, 4, 5:
  joint realizations and formalization-notes counterexamples.
- All five compiled discrepancies from `main.tex` are
  documented under `## Formalization Notes` in `Papers/arxiv_2501_02277/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Criticality, Offspring Variance, and Immigrant Mean -/

private lemma tendsto_rpow_mul_sv_atTop {L : ℝ → ℝ} (hLsv : Asymptotics.IsSlowlyVarying L)
    (hLcont : ContinuousOn L (Ici 1)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x ↦ x ^ r * L x) atTop atTop := by
  let L' : ℝ → ℝ := fun x ↦ L (max 1 x)
  have hL'_cont : Continuous L' :=
    hLcont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 1 _
  have hL'_sv : Asymptotics.IsSlowlyVarying L' :=
    hLsv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only [L']; rw [max_eq_right hx])
  refine (hL'_sv.tendsto_rpow_mul_atTop hL'_cont.measurable hr).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  dsimp only [L']; rw [max_eq_right hx]

private lemma tendsto_rpow_neg_mul_sv_zero {L : ℝ → ℝ} (hLsv : Asymptotics.IsSlowlyVarying L)
    (hLcont : ContinuousOn L (Ici 1)) (hLpos : ∀ x ≥ (1 : ℝ), 0 < L x) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x ↦ x ^ (-r) * L x) atTop (𝓝 0) := by
  let L₁ : ℝ → ℝ := fun x ↦ 1 / L (max 1 x)
  have hL₁_cont : Continuous L₁ := Continuous.div continuous_const
    (hLcont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 1 _)
    fun x ↦ (hLpos _ (le_max_left 1 x)).ne'
  have hL₁_sv : Asymptotics.IsSlowlyVarying L₁ :=
    hLsv.inv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only [L₁, Pi.inv_apply]; rw [max_eq_right hx, one_div])
  have htop := hL₁_sv.tendsto_rpow_mul_atTop hL₁_cont.measurable hr
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  dsimp only [L₁]; rw [max_eq_right hx, Real.rpow_neg hx0.le, ← one_div]
  field_simp [(Real.rpow_pos_of_pos hx0 r).ne', (hLpos x hx).ne']

private lemma one_sub_pow_eq_mul_sum (s : ℝ) (n : ℕ) :
    1 - s ^ n = (1 - s) * ∑ k ∈ Finset.range n, s ^ k := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
      ring

private lemma one_sub_pgf_div_eq_integral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (1 - TauCeti.Probability.pgf id ν s) / (1 - s) =
      ∫ n : ℕ, (∑ k ∈ Finset.range n, s ^ k) ∂ν := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hint_pow : Integrable (fun n : ℕ ↦ s ^ n) ν :=
    TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν) aemeasurable_id
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  have hint_sum : Integrable (fun n : ℕ ↦ ∑ k ∈ Finset.range n, s ^ k) ν := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (1 / (1 - s)) ?_
    filter_upwards with n
    have hnn : 0 ≤ ∑ k ∈ Finset.range n, s ^ k :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1 _
    rw [Real.norm_of_nonneg hnn, le_div_iff₀ h1s, mul_comm, ← one_sub_pow_eq_mul_sum]
    linarith [pow_nonneg hs.1 n]
  have heq : (1 - s) * ∫ n : ℕ, (∑ k ∈ Finset.range n, s ^ k) ∂ν =
      1 - TauCeti.Probability.pgf id ν s := by
    rw [← integral_const_mul]
    simp_rw [← one_sub_pow_eq_mul_sum]
    rw [integral_sub (integrable_const (1 : ℝ)) hint_pow, integral_const, probReal_univ,
      one_smul, TauCeti.Probability.pgf_def]
    simp only [id_eq]
  rw [← heq, mul_div_cancel_left₀ _ h1s.ne']

private noncomputable def seqToOne (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2)

private lemma seqToOne_mem (m : ℕ) : seqToOne m ∈ Ico (0 : ℝ) 1 := by
  dsimp only [seqToOne]
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  refine ⟨sub_nonneg.mpr ((div_le_one hm).mpr (by linarith)), sub_lt_self 1 (one_div_pos.mpr hm)⟩

private lemma seqToOne_mono : Monotone seqToOne := fun a b hab ↦ by
  dsimp only [seqToOne]
  have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
  linarith [one_div_le_one_div_of_le ha hle]

private lemma tendsto_seqToOne_nhdsLT : Tendsto seqToOne atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ (seqToOne_mem m).2⟩
  have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  change Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

private lemma lintegral_natCast_limit (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Tendsto (fun m : ℕ ↦
        ENNReal.ofReal ((1 - TauCeti.Probability.pgf id ν (seqToOne m)) / (1 - seqToOne m)))
      atTop (𝓝 (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂ν)) := by
  let f : ℕ → ℕ → ℝ≥0∞ := fun m n ↦ ENNReal.ofReal (∑ k ∈ Finset.range n, (seqToOne m) ^ k)
  have hf_meas : ∀ m, AEMeasurable (f m) ν := fun _ ↦ Measurable.of_discrete.aemeasurable
  have hf_mono : ∀ᵐ n ∂ν, Monotone fun m ↦ f m n := Eventually.of_forall fun n a b hab ↦
    ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (seqToOne_mem a).1 (seqToOne_mono hab) k)
  have hf_lim : ∀ᵐ n ∂ν, Tendsto (fun m ↦ f m n) atTop (𝓝 (n : ℝ≥0∞)) :=
    Eventually.of_forall fun n ↦ by
      have hsum : Tendsto (fun m ↦ ∑ k ∈ Finset.range n, (seqToOne m) ^ k) atTop (𝓝 (n : ℝ)) := by
        simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
          tendsto_finsetSum (Finset.range n) fun k _ ↦
            (tendsto_seqToOne_nhdsLT.mono_right nhdsWithin_le_nhds).pow k
      change Tendsto (fun m ↦ ENNReal.ofReal (∑ k ∈ Finset.range n, (seqToOne m) ^ k))
        atTop (𝓝 (n : ℝ≥0∞))
      simpa only [Function.comp_def, ENNReal.ofReal_natCast] using
        (ENNReal.continuous_ofReal.tendsto _).comp hsum
  refine (lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_lim).congr fun m ↦ ?_
  have hs := seqToOne_mem m
  have hint : Integrable (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (seqToOne m) ^ k) ν := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (1 / (1 - seqToOne m)) ?_
    filter_upwards with n
    have hnn : 0 ≤ ∑ k ∈ Finset.range n, (seqToOne m) ^ k :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1 _
    rw [Real.norm_of_nonneg hnn, le_div_iff₀ (sub_pos.mpr hs.2), mul_comm, ← one_sub_pow_eq_mul_sum]
    linarith [pow_nonneg hs.1 n]
  rw [one_sub_pgf_div_eq_integral ν hs,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1 _)]

private lemma integrable_natCast_of_tendsto_pgf_nhdsLT_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c)
    (hlim : Tendsto (fun s ↦ (1 - TauCeti.Probability.pgf id ν s) / (1 - s)) (𝓝[<] 1) (𝓝 c)) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) ν ∧ ∫ n : ℕ, (n : ℝ) ∂ν = c := by
  have h1 := (ENNReal.continuous_ofReal.tendsto c).comp (hlim.comp tendsto_seqToOne_nhdsLT)
  have hlin : ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂ν = ENNReal.ofReal c :=
    tendsto_nhds_unique (lintegral_natCast_limit ν) h1
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) ν := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun n : ℕ ↦ ‖(n : ℝ)‖ₑ) = (fun n : ℕ ↦ (n : ℝ≥0∞)) := by
      ext n; rw [Real.eNorm_of_nonneg (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    rw [heq, hlin]
    exact ENNReal.ofReal_lt_top
  have heq_int : ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂ν) = ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      ← hlin]
    congr 1; ext n; exact ENNReal.ofReal_natCast n
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hc).mp
    heq_int⟩

private lemma not_integrable_natCast_of_tendsto_pgf_nhdsLT_one (ν : Measure ℕ)
    [IsProbabilityMeasure ν]
    (hlim : Tendsto (fun s ↦ (1 - TauCeti.Probability.pgf id ν s) / (1 - s)) (𝓝[<] 1) atTop) :
    ¬ Integrable (fun n : ℕ ↦ (n : ℝ)) ν := by
  have h1 : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal ((1 - TauCeti.Probability.pgf id ν (seqToOne m)) / (1 - seqToOne m)))
      atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (hlim.comp tendsto_seqToOne_nhdsLT)
  have hlin : ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂ν = ⊤ := tendsto_nhds_unique (lintegral_natCast_limit ν) h1
  intro hint
  have hlt := hint.hasFiniteIntegral
  rw [HasFiniteIntegral] at hlt
  have heq : (fun n : ℕ ↦ ‖(n : ℝ)‖ₑ) = (fun n : ℕ ↦ (n : ℝ≥0∞)) := by
    ext n; rw [Real.eNorm_of_nonneg (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [heq, hlin] at hlt
  exact lt_irrefl ⊤ hlt

private noncomputable def secondMomentKern (n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, s ^ j

private lemma mul_sq_secondMomentKern (s : ℝ) (n : ℕ) :
    (1 - s) ^ 2 * secondMomentKern n s = s ^ n - 1 + (1 - s) * (n : ℝ) := by
  induction n with
  | zero => simp [secondMomentKern]
  | succ m ih =>
      simp only [secondMomentKern, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
      rw [mul_add, ih, sq, mul_assoc, ← one_sub_pow_eq_mul_sum, pow_succ]
      ring

private lemma secondMomentKern_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ secondMomentKern n s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs _

private lemma secondMomentKern_le {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    secondMomentKern n s ≤ (n : ℝ) / (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div])
  rw [le_div_iff₀ h1s, mul_comm, ← one_sub_pow_eq_mul_sum]
  linarith [pow_nonneg hs.1 k]

private lemma secondMomentKern_tendsto_one (n : ℕ) :
    Tendsto (fun m ↦ secondMomentKern n (seqToOne m)) atTop
      (𝓝 ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
  have hid : ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring
  have hsum : Tendsto (fun m ↦ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, (seqToOne m) ^ j)
      atTop (𝓝 (∑ k ∈ Finset.range n, (k : ℝ))) :=
    tendsto_finsetSum _ fun k _ ↦ by
      simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
        tendsto_finsetSum (Finset.range k) fun j _ ↦
          (tendsto_seqToOne_nhdsLT.mono_right nhdsWithin_le_nhds).pow j
  rwa [hid] at hsum

private lemma pgf_sub_self_div_sq_eq_integral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun n : ℕ ↦ (n : ℝ)) ν) (hmean : ∫ n : ℕ, (n : ℝ) ∂ν = 1)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (TauCeti.Probability.pgf id ν s - s) / (1 - s) ^ 2 =
      ∫ n : ℕ, secondMomentKern n s ∂ν := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hint_pow : Integrable (fun n : ℕ ↦ s ^ n) ν :=
    TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν) aemeasurable_id
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  have hint_kern : Integrable (fun n : ℕ ↦ secondMomentKern n s) ν := by
    refine (hint.div_const (1 - s)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (secondMomentKern_nonneg hs.1 n)]
    exact secondMomentKern_le hs n
  have heq : (1 - s) ^ 2 * ∫ n : ℕ, secondMomentKern n s ∂ν =
      TauCeti.Probability.pgf id ν s - s := by
    rw [← integral_const_mul]
    simp_rw [mul_sq_secondMomentKern]
    rw [integral_add (f := fun n : ℕ ↦ s ^ n - 1) (g := fun n : ℕ ↦ (1 - s) * (n : ℝ))
        (hint_pow.sub (integrable_const (1 : ℝ))) (hint.const_mul (1 - s)),
      integral_sub hint_pow (integrable_const (1 : ℝ)), integral_const_mul, integral_const,
      probReal_univ, one_smul, hmean, ← TauCeti.Probability.pgf_def]
    rw [show (fun a : ℕ ↦ a) = id from rfl]
    ring
  rw [← heq, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1s.ne')]

private lemma lintegral_secondMoment_limit (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun n : ℕ ↦ (n : ℝ)) ν) (hmean : ∫ n : ℕ, (n : ℝ) ∂ν = 1) :
    Tendsto (fun m : ℕ ↦
        ENNReal.ofReal ((TauCeti.Probability.pgf id ν (seqToOne m) - seqToOne m) /
          (1 - seqToOne m) ^ 2))
      atTop (𝓝 (∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2) ∂ν)) := by
  let f : ℕ → ℕ → ℝ≥0∞ := fun m n ↦ ENNReal.ofReal (secondMomentKern n (seqToOne m))
  have hf_meas : ∀ m, AEMeasurable (f m) ν := fun _ ↦ Measurable.of_discrete.aemeasurable
  have hf_mono : ∀ᵐ n ∂ν, Monotone fun m ↦ f m n := Eventually.of_forall fun n a b hab ↦
    ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (seqToOne_mem a).1 (seqToOne_mono hab) j)
  have hf_lim : ∀ᵐ n ∂ν, Tendsto (fun m ↦ f m n) atTop
      (𝓝 (ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2))) :=
    Eventually.of_forall fun n ↦
      (ENNReal.continuous_ofReal.tendsto _).comp (secondMomentKern_tendsto_one n)
  refine (lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_lim).congr fun m ↦ ?_
  have hs := seqToOne_mem m
  have hint_kern : Integrable (fun n : ℕ ↦ secondMomentKern n (seqToOne m)) ν := by
    refine (hint.div_const (1 - seqToOne m)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (secondMomentKern_nonneg hs.1 n)]
    exact secondMomentKern_le hs n
  rw [pgf_sub_self_div_sq_eq_integral ν hint hmean hs,
    ← ofReal_integral_eq_lintegral_ofReal hint_kern
      (Eventually.of_forall fun n ↦ secondMomentKern_nonneg hs.1 n)]

private lemma memLp_two_and_variance_of_tendsto_pgf_nhdsLT_one (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hint : Integrable (fun n : ℕ ↦ (n : ℝ)) ν)
    (hmean : ∫ n : ℕ, (n : ℝ) ∂ν = 1) {b : ℝ} (hb : 0 ≤ b)
    (hlim : Tendsto (fun s ↦ (TauCeti.Probability.pgf id ν s - s) / (1 - s) ^ 2) (𝓝[<] 1)
      (𝓝 b)) :
    MemLp (Nat.cast : ℕ → ℝ) 2 ν ∧ ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) ν = 2 * b ∧
      ProbabilityTheory.evariance (Nat.cast : ℕ → ℝ) ν = ENNReal.ofReal (2 * b) := by
  have h1 := (ENNReal.continuous_ofReal.tendsto b).comp (hlim.comp tendsto_seqToOne_nhdsLT)
  have hlin : ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2) ∂ν = ENNReal.ofReal b :=
    tendsto_nhds_unique (lintegral_secondMoment_limit ν hint hmean) h1
  have hquad_nn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := fun n ↦ by
    rcases n with _ | k; · norm_num
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
  have hint_quad : Integrable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) / 2) ν := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun n : ℕ ↦ ‖(n : ℝ) * ((n : ℝ) - 1) / 2‖ₑ) =
        fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      ext n; exact Real.eNorm_of_nonneg (hquad_nn n)
    rw [heq, hlin]; exact ENNReal.ofReal_lt_top
  have hint_quad_val : ∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / 2 ∂ν = b := by
    have heq : ENNReal.ofReal (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / 2 ∂ν) = ENNReal.ofReal b := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_quad (Eventually.of_forall hquad_nn), hlin]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hquad_nn) hb).mp heq
  have hint_sq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) ν := by
    have heq : (fun n : ℕ ↦ (n : ℝ) ^ 2) =
        fun n : ℕ ↦ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) + (n : ℝ) := by
      ext n; ring
    rw [heq]
    exact (hint_quad.const_mul 2).add hint
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr (by
      simpa only [Real.norm_eq_abs, sq_abs] using hint_sq)
  have hint_sq_val : ∫ n : ℕ, (n : ℝ) ^ 2 ∂ν = 2 * b + 1 := by
    have heq : (fun n : ℕ ↦ (n : ℝ) ^ 2) =
        fun n : ℕ ↦ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) + (n : ℝ) := by
      ext n; ring
    rw [heq, integral_add (hint_quad.const_mul 2) hint, integral_const_mul, hint_quad_val, hmean]
  have hvar : ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) ν = 2 * b := by
    rw [ProbabilityTheory.variance_eq_sub hmem]
    change (∫ n : ℕ, (n : ℝ) ^ 2 ∂ν) - (∫ n : ℕ, (n : ℝ) ∂ν) ^ 2 = 2 * b
    rw [hint_sq_val, hmean]; ring
  exact ⟨hmem, hvar, by rw [← hvar, ProbabilityTheory.ofReal_variance hmem]⟩

private lemma evariance_eq_top_of_tendsto_pgf_nhdsLT_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun n : ℕ ↦ (n : ℝ)) ν) (hmean : ∫ n : ℕ, (n : ℝ) ∂ν = 1)
    (hlim : Tendsto (fun s ↦ (TauCeti.Probability.pgf id ν s - s) / (1 - s) ^ 2) (𝓝[<] 1)
      atTop) :
    ¬ MemLp (Nat.cast : ℕ → ℝ) 2 ν ∧ ProbabilityTheory.evariance (Nat.cast : ℕ → ℝ) ν = ⊤ := by
  have h1 : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal ((TauCeti.Probability.pgf id ν (seqToOne m) - seqToOne m) /
        (1 - seqToOne m) ^ 2)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (hlim.comp tendsto_seqToOne_nhdsLT)
  have hlin : ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2) ∂ν = ⊤ :=
    tendsto_nhds_unique (lintegral_secondMoment_limit ν hint hmean) h1
  have hnot : ¬ MemLp (Nat.cast : ℕ → ℝ) 2 ν := by
    intro hmem
    have hint_quad : Integrable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) / 2) ν := by
      refine hmem.integrable_sq.mono' Measurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with n
      rcases n with _ | k
      · norm_num
      · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 := by
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
        rw [Real.norm_of_nonneg hnn, Nat.cast_add, Nat.cast_one]
        nlinarith
    have hlt := hint_quad.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    have heq : (fun n : ℕ ↦ ‖(n : ℝ) * ((n : ℝ) - 1) / 2‖ₑ) =
        fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      ext n
      rcases n with _ | k
      · norm_num
      · rw [Real.eNorm_of_nonneg (by
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity)]
    rw [heq, hlin] at hlt
    exact lt_irrefl ⊤ hlt
  exact ⟨hnot, (ProbabilityTheory.evariance_eq_top_iff
    Measurable.of_discrete.aestronglyMeasurable).mpr hnot⟩

private lemma tendsto_one_div_one_sub_nhdsLT_one :
    Tendsto (fun s : ℝ ↦ 1 / (1 - s)) (𝓝[<] 1) atTop := by
  have hpos : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ ↦ 1 - x) := continuous_const.sub continuous_id
      simpa using (hc.continuousWithinAt (x := (1 : ℝ)) (s := Iio 1)).tendsto
    · exact eventually_mem_nhdsWithin.mono fun _ (hs : _ < 1) ↦ sub_pos.mpr hs
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hpos

private lemma eventually_mem_Ico_nhdsLT_one : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico (0 : ℝ) 1 := by
  rw [Filter.Eventually, ← Ici_inter_Iio]
  exact Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin

/-- Every offspring law satisfying `IsCriticalInfiniteVarOffspring` has finite first moment and
expectation $\mathbf{E}[\xi] = 1$ (criticality in `\label{infinite-var}`). -/
theorem integrable_natCast_and_expectation_eq_one {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) ν_ξ ∧ ∫ n : ℕ, (n : ℝ) ∂ν_ξ = 1 := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  obtain ⟨_, hγ, hLsv, hLcont, hLpos, hf⟩ := hoff
  have hpow := tendsto_rpow_neg_mul_sv_zero hLsv hLcont hLpos hγ.1
  have hlim : Tendsto (fun s : ℝ ↦ (1 - TauCeti.Probability.pgf id ν_ξ s) / (1 - s))
      (𝓝[<] 1) (𝓝 1) := by
    have hsub :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow.comp tendsto_one_div_one_sub_nhdsLT_one)
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_mem_Ico_nhdsLT_one.mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hfs := hf s hs
    rw [offspringPgf_def] at hfs
    dsimp only [Function.comp_apply]
    rw [hfs, one_div, Real.inv_rpow h1s.le, Real.rpow_neg h1s.le, inv_inv,
      show 1 - (s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) =
        (1 - s) * (1 - (1 - s) ^ γ * L (1 - s)⁻¹) by
        rw [Real.rpow_add h1s, Real.rpow_one]; ring,
      mul_div_cancel_left₀ _ h1s.ne']
  exact integrable_natCast_of_tendsto_pgf_nhdsLT_one ν_ξ zero_le_one hlim

/-- Integrability of the offspring count $\xi$ under `IsCriticalInfiniteVarOffspring`. -/
theorem integrable_natCast_of_isCriticalInfiniteVarOffspring {ν_ξ : Measure ℕ} {γ : ℝ}
    {L : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) ν_ξ :=
  (integrable_natCast_and_expectation_eq_one hoff).1

/-- Criticality $\mathbf{E}[\xi] = 1$ under `IsCriticalInfiniteVarOffspring`. -/
theorem expectation_natCast_eq_one_of_isCriticalInfiniteVarOffspring {ν_ξ : Measure ℕ} {γ : ℝ}
    {L : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ∫ n : ℕ, (n : ℝ) ∂ν_ξ = 1 :=
  (integrable_natCast_and_expectation_eq_one hoff).2

/-- When $\gamma < 1$, `IsCriticalInfiniteVarOffspring` implies infinite offspring variance:
`¬ MemLp Nat.cast 2 ν_ξ` and `ProbabilityTheory.evariance Nat.cast ν_ξ = ⊤`. -/
theorem evariance_eq_top_of_isCriticalInfiniteVarOffspring_lt_one {ν_ξ : Measure ℕ} {γ : ℝ}
    {L : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (hγ1 : γ < 1) :
    ¬ MemLp (Nat.cast : ℕ → ℝ) 2 ν_ξ ∧
      ProbabilityTheory.evariance (Nat.cast : ℕ → ℝ) ν_ξ = ⊤ := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  obtain ⟨hint, hmean⟩ := integrable_natCast_and_expectation_eq_one hoff
  obtain ⟨_, _, hLsv, hLcont, _, hf⟩ := hoff
  have htop : Tendsto (fun s : ℝ ↦ (TauCeti.Probability.pgf id ν_ξ s - s) / (1 - s) ^ 2)
      (𝓝[<] 1) atTop := by
    refine ((tendsto_rpow_mul_sv_atTop hLsv hLcont (sub_pos.mpr hγ1)).comp
      tendsto_one_div_one_sub_nhdsLT_one).congr' (eventually_mem_Ico_nhdsLT_one.mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hfs := hf s hs
    rw [offspringPgf_def] at hfs
    dsimp only [Function.comp_apply]
    have h1inv : (1 / (1 - s)) ^ (1 - γ) = (1 - s) ^ (γ - 1) := by
      rw [one_div, Real.inv_rpow h1s.le, ← Real.rpow_neg h1s.le, neg_sub]
    have hrhs : (1 - s) ^ (γ + 1) / (1 - s) ^ 2 = (1 - s) ^ (γ - 1) := by
      rw [← Real.rpow_natCast (1 - s) 2, ← Real.rpow_sub h1s]
      congr 1; ring
    rw [hfs, add_sub_cancel_left, h1inv, mul_div_right_comm, hrhs]
  exact evariance_eq_top_of_tendsto_pgf_nhdsLT_one ν_ξ hint hmean htop

/-- Finite-variance case at $\gamma = 1$: if `IsCriticalInfiniteVarOffspring`
holds with $\gamma = 1$ and $L(x) \to b$ as $x \to \infty$, then $\xi$ has finite second moment and
variance $2b$. -/
theorem variance_eq_of_isCriticalInfiniteVarOffspring_one_tendsto {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    {b : ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ 1 L) (hLb : Tendsto L atTop (𝓝 b)) :
    MemLp (Nat.cast : ℕ → ℝ) 2 ν_ξ ∧ ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) ν_ξ = 2 * b ∧
      ProbabilityTheory.evariance (Nat.cast : ℕ → ℝ) ν_ξ = ENNReal.ofReal (2 * b) := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  obtain ⟨hint, hmean⟩ := integrable_natCast_and_expectation_eq_one hoff
  have hb0 : 0 ≤ b := ge_of_tendsto hLb ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
    (hoff.2.2.2.2.1 x hx).le)
  have hlim : Tendsto (fun s : ℝ ↦ (TauCeti.Probability.pgf id ν_ξ s - s) / (1 - s) ^ 2)
      (𝓝[<] 1) (𝓝 b) := by
    refine (hLb.comp tendsto_one_div_one_sub_nhdsLT_one).congr'
      (eventually_mem_Ico_nhdsLT_one.mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hfs := hoff.2.2.2.2.2 s hs
    rw [offspringPgf_def] at hfs
    dsimp only [Function.comp_apply]
    rw [hfs, add_sub_cancel_left, one_add_one_eq_two, Real.rpow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 h1s.ne')]
  exact memLp_two_and_variance_of_tendsto_pgf_nhdsLT_one ν_ξ hint hmean hb0 hlim

/-- Infinite-variance witness at $\gamma = 1$: `logVarOffspring` has $\gamma = 1$
yet infinite variance (`eVar[Nat.cast; logVarOffspring] = ⊤`). -/
theorem evariance_logVarOffspring_eq_top :
    ¬ MemLp (Nat.cast : ℕ → ℝ) 2 logVarOffspring ∧
      ProbabilityTheory.evariance (Nat.cast : ℕ → ℝ) logVarOffspring = ⊤ := by
  have hoff := isCriticalInfiniteVarOffspring_logVarOffspring
  have : IsProbabilityMeasure logVarOffspring := hoff.1
  obtain ⟨hint, hmean⟩ := integrable_natCast_and_expectation_eq_one hoff
  have hLtop : Tendsto logVarSlow atTop atTop := by
    have hlog_div : Tendsto (fun x ↦ logVarSlow x / Real.log x) atTop (𝓝 1) := by
      have hu : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
        simpa only [one_div, sub_zero] using
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have hlim : Tendsto (fun x : ℝ ↦ (1 - (1 - 1 / x) / Real.log x) / (1 - 1 / x) ^ 2)
          atTop (𝓝 1) := by
        convert (tendsto_const_nhds.sub (hu.div_atTop Real.tendsto_log_atTop)).div (hu.pow 2)
          (by norm_num) using 1; norm_num
      refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only [Pi.div_apply]
      rw [logVarSlow_eq_log_sub hx]
      field_simp [(Real.log_pos hx).ne', (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hx)).mpr
        hx)).ne']
    exact (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop 1).mono fun _ hx ↦
      (Real.log_pos hx).ne')).mpr hlog_div |>.symm.tendsto_atTop Real.tendsto_log_atTop
  have htop : Tendsto (fun s : ℝ ↦
      (TauCeti.Probability.pgf id logVarOffspring s - s) / (1 - s) ^ 2) (𝓝[<] 1) atTop := by
    refine (hLtop.comp tendsto_one_div_one_sub_nhdsLT_one).congr'
      (eventually_mem_Ico_nhdsLT_one.mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hfs := offspringPgf_logVarOffspring hs
    rw [offspringPgf_def] at hfs
    dsimp only [Function.comp_apply]
    rw [hfs, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1s.ne')]
  exact evariance_eq_top_of_tendsto_pgf_nhdsLT_one logVarOffspring hint hmean htop

/-- Finite-variance witness at $\gamma = 1$: `fairCoinOffspring` has variance
$1$ ($L = 1/2 \to 1/2$). -/
theorem variance_fairCoinOffspring_eq_one :
    MemLp (Nat.cast : ℕ → ℝ) 2 fairCoinOffspring ∧
      ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) fairCoinOffspring = 1 ∧
      ProbabilityTheory.evariance (Nat.cast : ℕ → ℝ) fairCoinOffspring = ENNReal.ofReal 1 := by
  simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num] using
    variance_eq_of_isCriticalInfiniteVarOffspring_one_tendsto
      isCriticalInfiniteVarOffspring_fairCoinOffspring (b := 1 / 2) tendsto_const_nhds

/-- When $\alpha < 1$, `IsInfiniteMeanImmigrant` implies infinite immigrant expectation
(`¬ Integrable Nat.cast ν_I`). -/
theorem not_integrable_natCast_of_isInfiniteMeanImmigrant_lt_one {ν_I : Measure ℕ} {α : ℝ}
    {l : ℝ → ℝ} (himm : IsInfiniteMeanImmigrant ν_I α l) (hα1 : α < 1) :
    ¬ Integrable (fun n : ℕ ↦ (n : ℝ)) ν_I := by
  have : IsProbabilityMeasure ν_I := himm.1
  obtain ⟨_, _, hlsv, hlcont, _, hg⟩ := himm
  have htop : Tendsto (fun s : ℝ ↦ (1 - TauCeti.Probability.pgf id ν_I s) / (1 - s))
      (𝓝[<] 1) atTop := by
    refine ((tendsto_rpow_mul_sv_atTop hlsv hlcont (sub_pos.mpr hα1)).comp
      tendsto_one_div_one_sub_nhdsLT_one).congr' (eventually_mem_Ico_nhdsLT_one.mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hgs := hg s hs
    rw [immigrantPgf_def] at hgs
    dsimp only [Function.comp_apply]
    have h1inv : (1 / (1 - s)) ^ (1 - α) = (1 - s) ^ (α - 1) := by
      rw [one_div, Real.inv_rpow h1s.le, ← Real.rpow_neg h1s.le, neg_sub]
    have hrhs : (1 - s) ^ α / (1 - s) = (1 - s) ^ (α - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (1 - s), ← Real.rpow_add h1s]; congr 1
    rw [hgs, sub_sub_cancel, h1inv, mul_div_right_comm, hrhs]
  exact not_integrable_natCast_of_tendsto_pgf_nhdsLT_one ν_I htop

/-- Finite-mean case at $\alpha = 1$: if `IsInfiniteMeanImmigrant ν_I 1 l` and
$l(x) \to m$ as $x \to \infty$, then $\mathbf{E}[I_k] = m$ is finite. -/
theorem expectation_eq_of_isInfiniteMeanImmigrant_one_tendsto {ν_I : Measure ℕ} {l : ℝ → ℝ}
    {m : ℝ} (himm : IsInfiniteMeanImmigrant ν_I 1 l) (hlm : Tendsto l atTop (𝓝 m)) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) ν_I ∧ ∫ n : ℕ, (n : ℝ) ∂ν_I = m := by
  have : IsProbabilityMeasure ν_I := himm.1
  have hm0 : 0 ≤ m := ge_of_tendsto hlm ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
    (himm.2.2.2.2.1 x hx).le)
  have hlim : Tendsto (fun s : ℝ ↦ (1 - TauCeti.Probability.pgf id ν_I s) / (1 - s))
      (𝓝[<] 1) (𝓝 m) := by
    refine (hlm.comp tendsto_one_div_one_sub_nhdsLT_one).congr'
      (eventually_mem_Ico_nhdsLT_one.mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hgs := himm.2.2.2.2.2 s hs
    rw [immigrantPgf_def] at hgs
    dsimp only [Function.comp_apply]
    rw [hgs, sub_sub_cancel, Real.rpow_one, mul_div_cancel_left₀ _ h1s.ne']
  exact integrable_natCast_of_tendsto_pgf_nhdsLT_one ν_I hm0 hlim

/-- Infinite-mean witness at $\alpha = 1$: `harmonicLogImmigrant` has $\alpha = 1$
yet infinite mean (`¬ Integrable Nat.cast harmonicLogImmigrant`). -/
theorem not_integrable_harmonicLogImmigrant :
    ¬ Integrable (fun n : ℕ ↦ (n : ℝ)) harmonicLogImmigrant := by
  have himm := isInfiniteMeanImmigrant_harmonicLogImmigrant
  have : IsProbabilityMeasure harmonicLogImmigrant := himm.1
  have hl_top : Tendsto harmonicLogSlow atTop atTop := by
    have hl_div : Tendsto (fun x ↦ harmonicLogSlow x / Real.log x) atTop (𝓝 1) := by
      have hlim : Tendsto (fun x : ℝ ↦ 1 / (1 - 1 / x)) atTop (𝓝 1) := by
        simpa only [one_div, sub_zero, inv_one] using
          (tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))).inv₀
            (by norm_num : (1 : ℝ) - 0 ≠ 0)
      refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only [Pi.div_apply]
      rw [harmonicLogSlow_of_one_lt hx]
      field_simp [(zero_lt_one.trans hx).ne', (Real.log_pos hx).ne', (sub_pos.mpr hx).ne']
    exact (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop 1).mono fun _ hx ↦
      (Real.log_pos hx).ne')).mpr hl_div |>.symm.tendsto_atTop Real.tendsto_log_atTop
  have htop : Tendsto (fun s : ℝ ↦
      (1 - TauCeti.Probability.pgf id harmonicLogImmigrant s) / (1 - s)) (𝓝[<] 1) atTop := by
    refine (hl_top.comp tendsto_one_div_one_sub_nhdsLT_one).congr'
      (eventually_mem_Ico_nhdsLT_one.mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hgs := immigrantPgf_harmonicLogImmigrant hs
    rw [immigrantPgf_def] at hgs
    dsimp only [Function.comp_apply]
    rw [hgs, sub_sub_cancel, mul_div_cancel_left₀ _ h1s.ne']
  exact not_integrable_natCast_of_tendsto_pgf_nhdsLT_one harmonicLogImmigrant htop

/-- Finite-mean witness at $\alpha = 1$: `unitImmigrant` has $\alpha = 1$ and
finite mean $\mathbf{E}[I_k] = 1$. -/
theorem expectation_unitImmigrant_eq_one :
    Integrable (fun n : ℕ ↦ (n : ℝ)) unitImmigrant ∧
      ∫ n : ℕ, (n : ℝ) ∂unitImmigrant = 1 :=
  expectation_eq_of_isInfiniteMeanImmigrant_one_tendsto
    isInfiniteMeanImmigrant_unitImmigrant tendsto_const_nhds

/-! ### 2. End-to-End Intended-Domain Model Realizations Across All Four Regimes -/

/-- Joint realization of Regime (i) ($\alpha = 1/2 < \gamma = 1$, $\mu = \rho = 1$): constructs an
explicit `MBPNPIProcess` satisfying `\label{thm-2-5}`(i) and `\label{thm4.6}`(i)
(`stableProbMeasureAlpha`). -/
theorem exists_mbpnpi_regime_i :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℕ)
      (hY : MBPNPIProcess P 1 fairCoinOffspring sibuyaHalfImmigrant (fun _ ↦ 1) Y),
      Tendsto (fun t ↦ P.real {ω | 0 < Y t ω}) atTop (𝓝 1) ∧
      Tendsto (clampedNormalizedProbMeasure P Y
        (fun u ↦ invImmigScalePsi sibuyaHalfImmigrant (1 * u)) hY)
        atTop (𝓝 (stableProbMeasureAlpha (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1))) := by
  have hoff := isCriticalInfiniteVarOffspring_fairCoinOffspring
  have himm := isInfiniteMeanImmigrant_sibuyaHalfImmigrant
  have hrate := isAsymptoticPoissonRate_const one_pos
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess one_pos hoff himm hrate
  refine ⟨Ω, inferInstance, P, inferInstance, Y, hY,
    tendsto_prob_pos_one_of_tendsto_cumSurvivalTailQ one_pos hoff himm hrate hY
      tendsto_cumSurvivalTailQ_regime_i, ?_⟩
  simpa using tendsto_law_regime_i one_pos hoff himm hrate tendsto_mul_zeroSurvivalTailQ_regime_i hY

/-- Joint realization of Regime (i) at $\alpha = \gamma = 1$ (`fairCoinOffspring` +
`harmonicLogImmigrant`): constructs an `MBPNPIProcess` converging weakly to
`stableProbMeasureAlpha 1` ($= \delta_1$). -/
theorem exists_mbpnpi_regime_i_alpha_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℕ)
      (hY : MBPNPIProcess P 1 fairCoinOffspring harmonicLogImmigrant (fun _ ↦ 1) Y),
      Tendsto (fun t ↦ P.real {ω | 0 < Y t ω}) atTop (𝓝 1) ∧
      Tendsto (clampedNormalizedProbMeasure P Y
        (fun u ↦ invImmigScalePsi harmonicLogImmigrant (1 * u)) hY)
        atTop (𝓝 (stableProbMeasureAlpha zero_lt_one le_rfl)) := by
  have hoff := isCriticalInfiniteVarOffspring_fairCoinOffspring
  have himm := isInfiniteMeanImmigrant_harmonicLogImmigrant
  have hrate := isAsymptoticPoissonRate_const one_pos
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess one_pos hoff himm hrate
  refine ⟨Ω, inferInstance, P, inferInstance, Y, hY,
    tendsto_prob_pos_one_of_tendsto_cumSurvivalTailQ one_pos hoff himm hrate hY
      tendsto_cumSurvivalTailQ_regime_i_alpha_one, ?_⟩
  simpa using tendsto_law_regime_i one_pos hoff himm hrate
    tendsto_mul_zeroSurvivalTailQ_regime_i_alpha_one hY

/-- Joint realization of Regime (ii) ($\gamma = \alpha = 1/2, \mu = 2, \rho = 1, C = 3/2$):
constructs an explicit `MBPNPIProcess` satisfying both the $W(\mu t)$ limit
`gammaDomainProbMeasure` and the literal-$W(t)$ limit `gammaDomainScaledLaw`. -/
theorem exists_mbpnpi_regime_ii :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℕ)
      (hY : MBPNPIProcess P 2 critHalfOffspring sibuyaHalfImmigrant (fun _ ↦ 1) Y),
      Tendsto (clampedNormalizedProbMeasure P Y
        (fun u ↦ invScaleW critHalfOffspring (2 * u)) hY)
        atTop (𝓝 (gammaDomainProbMeasure (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3 / 2 * 1))) ∧
      Tendsto (clampedNormalizedProbMeasure P Y (invScaleW critHalfOffspring) hY) atTop
        (𝓝 ⟨gammaDomainScaledLaw 2 (1 / 2) (3 / 2 * 1),
          isProbabilityMeasure_gammaDomainScaledLaw 2
            (by norm_num) (by norm_num) (by norm_num)⟩) := by
  have hoff := isCriticalInfiniteVarOffspring_critHalfOffspring
  have himm := isInfiniteMeanImmigrant_sibuyaHalfImmigrant
  have hrate := isAsymptoticPoissonRate_const one_pos
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess two_pos hoff himm hrate
  refine ⟨Ω, inferInstance, P, inferInstance, Y, hY, ?_, ?_⟩
  · simpa using tendsto_law_regime_ii two_pos hoff himm hrate (by norm_num : (0 : ℝ) < 3 / 2)
      tendsto_mul_zeroSurvivalTailQ_regime_ii hY
  · simpa using tendsto_law_regime_ii_literalW two_pos hoff himm hrate
      (by norm_num : (0 : ℝ) < 3 / 2) tendsto_mul_zeroSurvivalTailQ_regime_ii hY

/-- Joint realization of Regime (iii) ($Q < \infty$, `critHalfOffspring` + `unitImmigrant`):
constructs an `MBPNPIProcess` satisfying `\label{thm-2-5}`(ii) and `\label{thm4.6}`(iii). -/
theorem exists_mbpnpi_regime_iii :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℕ),
      MBPNPIProcess P 1 critHalfOffspring unitImmigrant (fun _ ↦ 1) Y ∧
      (0 < 1 - Real.exp (-(1 * ∫ u in Ioi (0 : ℝ),
        zeroSurvivalTailQ 1 critHalfOffspring unitImmigrant u)) ∧
        1 - Real.exp (-(1 * ∫ u in Ioi (0 : ℝ),
          zeroSurvivalTailQ 1 critHalfOffspring unitImmigrant u)) < 1) ∧
      Tendsto (fun t ↦ P.real {ω | 0 < Y t ω}) atTop
        (𝓝 (1 - Real.exp (-(1 * ∫ u in Ioi (0 : ℝ),
          zeroSurvivalTailQ 1 critHalfOffspring unitImmigrant u)))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto (fun t ↦ TauCeti.Probability.pgf (Y t) (P[|{ω | 0 < Y t ω}]) s) atTop
          (𝓝 (condGeneratingFuncLimit 1 critHalfOffspring unitImmigrant 1 s)) := by
  have hoff := isCriticalInfiniteVarOffspring_critHalfOffspring
  have himm := isInfiniteMeanImmigrant_unitImmigrant
  have hrate := isAsymptoticPoissonRate_const one_pos
  have hQint := integrableOn_zeroSurvivalTailQ_regime_iii
  have hQpos := integral_zeroSurvivalTailQ_pos_of_integrableOn one_pos hoff himm hQint
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess one_pos hoff himm hrate
  refine ⟨Ω, inferInstance, P, inferInstance, Y, hY,
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
      sub_lt_self 1 (Real.exp_pos _)⟩,
    tendsto_prob_pos_of_integrableOn_zeroSurvivalTailQ one_pos hoff himm hrate hY hQint,
    fun s hs ↦ tendsto_cond_pgf_regime_iii one_pos hoff himm hrate hQint hY hs⟩

/-- Joint realization of Regime (iv) ($t q(t) \to 0$, $Q(t) \to \infty$, `logVarOffspring` +
`unitImmigrant`, $\mu = 1, \rho = 2$): constructs an `MBPNPIProcess` satisfying
`\label{thm-2-5}`(i) and `\label{thm4.6}`(iv). -/
theorem exists_mbpnpi_regime_iv :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℕ),
      MBPNPIProcess P 1 logVarOffspring unitImmigrant (fun _ ↦ 2) Y ∧
      Tendsto (fun t ↦ P.real {ω | 0 < Y t ω}) atTop (𝓝 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun t ↦ P.real {ω |
          logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
            logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t) ≤ x})
        atTop (𝓝 (x ^ (2 / 1 : ℝ)))) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun t ↦ P.real {ω |
          (logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
            logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t)) ^ (2 / 1 : ℝ) ≤
            x}) atTop (𝓝 x) := by
  have hoff := isCriticalInfiniteVarOffspring_logVarOffspring
  have himm := isInfiniteMeanImmigrant_unitImmigrant
  have hrate := isAsymptoticPoissonRate_const two_pos
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess one_pos hoff himm hrate
  exact ⟨Ω, inferInstance, P, inferInstance, Y, hY,
    tendsto_prob_pos_one_of_tendsto_cumSurvivalTailQ one_pos hoff himm hrate hY
      tendsto_cumSurvivalTailQ_regime_iv,
    fun x hx ↦ tendsto_prob_div_logNormA_le one_pos hoff himm hrate
      tendsto_mul_zeroSurvivalTailQ_regime_iv tendsto_cumSurvivalTailQ_regime_iv hY hx,
    fun x hx ↦ tendsto_prob_div_logNormA_rpow_le one_pos hoff himm hrate
      tendsto_mul_zeroSurvivalTailQ_regime_iv tendsto_cumSurvivalTailQ_regime_iv hY hx⟩

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

/-- Counterexample for the typographical slip $\Phi(t; 0) = 1$ in `\label{yanev}`
(`main.tex` lines 180–181): on `fairCoinOffspring` +
`unitImmigrant` with $\mu = 1, r \equiv 1$, at $t = 1$ one has $\Phi(1; 0) < 1$ (both for
`mbpnpiPgf` and for an actual `MBPNPIProcess`), whereas the true boundary condition is
$\Phi(0; s) = 1$ for all $s \in [0, 1]$. -/
theorem erratum_yanev_pgf_zero_ne_one :
    mbpnpiPgf 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) 1 0 < 1 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℝ → Ω → ℕ),
        MBPNPIProcess P 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) Y ∧
        TauCeti.Probability.pgf (Y 1) P 0 < 1 ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          mbpnpiPgf 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) 0 s = 1 ∧
          TauCeti.Probability.pgf (Y 0) P s = 1 := by
  have : IsProbabilityMeasure unitImmigrant := isProbabilityMeasure_unitImmigrant
  have hoff := isCriticalInfiniteVarOffspring_fairCoinOffspring
  have himm := isInfiniteMeanImmigrant_unitImmigrant
  have hrate := isAsymptoticPoissonRate_const one_pos
  have hexp_pos : 0 < mbpnpiExponentI 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) 1 0 := by
    rw [mbpnpiExponentI_def]
    have hlo : (2 / 3 : ℝ) ≤ ∫ u in (0 : ℝ)..1,
        (1 : ℝ) * (1 - immigrantPgf unitImmigrant (branchingPgf 1 fairCoinOffspring u 0)) := by
      have hint := intervalIntegrable_zeroSurvivalTailQ (ν_I := unitImmigrant) one_pos hoff
        le_rfl zero_le_one
      have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
        (intervalIntegrable_const (c := (2 / 3 : ℝ))) (hint.const_mul 1) fun u hu ↦ by
          have hq : zeroSurvivalTailQ 1 fairCoinOffspring unitImmigrant u =
              1 / (1 + u / 2) := by
            have hz := zeroSurvivalTailQ_eq_inv_immigScalePsi one_pos hoff himm hu.1
            rw [one_mul, invScaleW_fairCoinOffspring hu.1,
              immigScalePsi_unitImmigrant (by linarith [hu.1])] at hz
            exact hz
          rw [hq, one_mul, le_one_div (by norm_num) (by linarith [hu.1])]
          linarith [hu.2]
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
      exact hmono
    linarith
  have hpgf_lt : mbpnpiPgf 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) 1 0 < 1 := by
    rw [mbpnpiPgf_def, Real.exp_lt_one_iff]; linarith
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess one_pos hoff himm hrate
  refine ⟨hpgf_lt, Ω, inferInstance, P, inferInstance, Y, hY, ?_, fun s hs ↦ ?_⟩
  · rwa [hY.pgf_eq one_pos hoff himm hrate zero_le_one ⟨le_rfl, zero_le_one⟩]
  · have h0 : mbpnpiPgf 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) 0 s = 1 := by simp
    exact ⟨h0, by rw [hY.pgf_eq one_pos hoff himm hrate le_rfl hs, h0]⟩

/-- Counterexample for the typographical slip $\int_9^t$ in `\label{yanev12}`
(`main.tex` lines 357–360): on `fairCoinOffspring` +
`unitImmigrant` with $\mu = 1, r \equiv 1$, at $t = 10$ and $s = 0$, the literal $\int_9^{10}$
integral yields a strictly larger value than both `mbpnpiPgf` and `TauCeti.Probability.pgf (Y 10) P
0`. -/
theorem erratum_yanev12_lower_limit_nine :
    mbpnpiPgf 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) 10 0 <
        Real.exp (-(∫ u in (9 : ℝ)..10, (1 : ℝ) *
          survivalTailQ 1 fairCoinOffspring unitImmigrant u 0)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℝ → Ω → ℕ),
        MBPNPIProcess P 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) Y ∧
        TauCeti.Probability.pgf (Y 10) P 0 <
          Real.exp (-(∫ u in (9 : ℝ)..10, (1 : ℝ) *
            survivalTailQ 1 fairCoinOffspring unitImmigrant u 0)) := by
  have : IsProbabilityMeasure unitImmigrant := isProbabilityMeasure_unitImmigrant
  have hoff := isCriticalInfiniteVarOffspring_fairCoinOffspring
  have himm := isInfiniteMeanImmigrant_unitImmigrant
  have hrate := isAsymptoticPoissonRate_const one_pos
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun u ↦ (1 : ℝ) * survivalTailQ 1 fairCoinOffspring unitImmigrant u 0)
        volume a b := fun a b ha hab ↦
    (intervalIntegrable_zeroSurvivalTailQ (ν_I := unitImmigrant) one_pos hoff ha
      (ha.trans hab)).const_mul 1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 9 le_rfl (by norm_num)) (hint 9 10 (by norm_num) (by norm_num))
  have h09_pos : 0 < ∫ u in (0 : ℝ)..9,
      (1 : ℝ) * survivalTailQ 1 fairCoinOffspring unitImmigrant u 0 := by
    have hlo : (9 * (2 / 11 : ℝ)) ≤ ∫ u in (0 : ℝ)..9,
        (1 : ℝ) * survivalTailQ 1 fairCoinOffspring unitImmigrant u 0 := by
      have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 9) (by norm_num)
        (intervalIntegrable_const (c := (2 / 11 : ℝ))) (hint 0 9 le_rfl (by norm_num)) fun u hu ↦ by
          have hq : survivalTailQ 1 fairCoinOffspring unitImmigrant u 0 = 1 / (1 + u / 2) := by
            have hz := zeroSurvivalTailQ_eq_inv_immigScalePsi one_pos hoff himm hu.1
            rw [zeroSurvivalTailQ_def, one_mul, invScaleW_fairCoinOffspring hu.1,
              immigScalePsi_unitImmigrant (by linarith [hu.1])] at hz
            exact hz
          rw [hq, one_mul, le_div_iff₀ (by linarith [hu.1])]
          linarith [hu.2]
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
    linarith
  have hpgf_lt : mbpnpiPgf 1 fairCoinOffspring unitImmigrant (fun _ ↦ 1) 10 0 <
      Real.exp (-(∫ u in (9 : ℝ)..10,
        (1 : ℝ) * survivalTailQ 1 fairCoinOffspring unitImmigrant u 0)) := by
    rw [mbpnpiPgf_def, mbpnpiExponentI_def, Real.exp_lt_exp]
    change -(∫ u in (0 : ℝ)..10, (1 : ℝ) * survivalTailQ 1 fairCoinOffspring unitImmigrant u 0) < _
    linarith
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess one_pos hoff himm hrate
  refine ⟨hpgf_lt, Ω, inferInstance, P, inferInstance, Y, hY, ?_⟩
  rwa [hY.pgf_eq one_pos hoff himm hrate (by norm_num) ⟨le_rfl, zero_le_one⟩]

/-- Counterexample for the omitted $\alpha < 1$ restriction in `\label{thm4.6}`(i)
(`main.tex` lines 375–378): `fairCoinOffspring` +
`harmonicLogImmigrant` ($\alpha = \gamma = 1$) satisfies all stated hypotheses ($t q(t) \to
\infty$), yet $\Gamma(1 - \alpha)$ has a pole at $\alpha = 1$, $D_1 = \delta_1$ has vanishing tail
$(x, \infty)$ for $x \ge 1$, and no nonzero $c$ satisfies $1 - D_1(x) \sim c x^{-1}$. -/
theorem erratum_regime_i_alpha_one_tail :
    IsCriticalInfiniteVarOffspring fairCoinOffspring 1 (fun _ ↦ 1 / 2) ∧
      IsInfiniteMeanImmigrant harmonicLogImmigrant 1 harmonicLogSlow ∧
      IsAsymptoticPoissonRate (fun _ ↦ 1) 1 ∧
      Tendsto (fun t ↦ t * zeroSurvivalTailQ 1 fairCoinOffspring harmonicLogImmigrant t)
        atTop atTop ∧
      (1 - (1 : ℝ)) ∉ Ioi (0 : ℝ) ∧
      stableLawAlpha 1 = Measure.dirac (1 : ℝ≥0) ∧
      (∀ x ≥ (1 : ℝ), (stableLawAlpha 1).real (Ioi x.toNNReal) = 0) ∧
      ∀ c ≠ (0 : ℝ), ¬ ((fun x : ℝ ↦ (stableLawAlpha 1).real (Ioi x.toNNReal)) ~[atTop]
        (fun x ↦ c * x ^ (-(1 : ℝ)))) := by
  have hdirac : stableLawAlpha 1 = Measure.dirac (1 : ℝ≥0) := by
    have : IsProbabilityMeasure (stableLawAlpha 1) :=
      isProbabilityMeasure_stableLawAlpha zero_lt_one le_rfl
    exact TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ by
      rw [laplaceTransform_stableLawAlpha zero_lt_one le_rfl (Nat.cast_nonneg n),
        TauCeti.laplaceTransform_dirac, NNReal.coe_one, mul_one, Real.rpow_one]
  have htail : ∀ x ≥ (1 : ℝ), (stableLawAlpha 1).real (Ioi x.toNNReal) = 0 := fun x hx ↦ by
    rw [hdirac, Measure.real_def, Measure.dirac_apply' _ measurableSet_Ioi]
    have hnot : (1 : ℝ≥0) ∉ Ioi x.toNNReal := by
      rw [mem_Ioi, not_lt, ← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal x (by linarith)]
      exact hx
    simp [hnot]
  refine ⟨isCriticalInfiniteVarOffspring_fairCoinOffspring,
    isInfiniteMeanImmigrant_harmonicLogImmigrant, isAsymptoticPoissonRate_const one_pos,
    tendsto_mul_zeroSurvivalTailQ_regime_i_alpha_one, by simp, hdirac, htail, fun c hc heqv ↦ ?_⟩
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one ((eventually_ge_atTop (1 : ℝ)).mono
    fun x hx ↦ mul_ne_zero hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _).ne')).mp heqv)
  have h0 : Tendsto (fun x : ℝ ↦
      (stableLawAlpha 1).real (Ioi x.toNNReal) / (c * x ^ (-(1 : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only [Pi.div_apply]; rw [htail x hx, zero_div])
  exact zero_ne_one (tendsto_nhds_unique h0 hlim)

private lemma one_sub_one_add_rpow_neg_le {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    1 - (1 + s) ^ (-c) ≤ c * s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hf_cont : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ (-c)) (Icc 0 s) := by
      refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun u hu ↦ ?_
      exact Or.inl (by linarith [hu.1])
    have hf_deriv : ∀ u ∈ Ioo 0 s,
        HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-c)) (-c * (1 + u) ^ (-c - 1)) u := fun u hu ↦ by
      have h1 := ((hasDerivAt_id' u).const_add (1 : ℝ)).rpow_const (p := -c)
        (Or.inl (by dsimp; linarith [hu.1]))
      simpa only [mul_one, one_mul] using h1
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ (1 + u) ^ (-c)) _
      hs_pos hf_cont hf_deriv
    have hξ_pow : (1 + ξ) ^ (-c - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [hξ.1]) (by linarith)
    have hge : -c ≤ ((1 + s) ^ (-c) - (1 + 0) ^ (-c)) / (s - 0) := by
      rw [← hslope]; nlinarith
    rw [add_zero, Real.one_rpow, sub_zero, le_div_iff₀ hs_pos] at hge
    linarith

private lemma dyadic_tail_bound_gammaDomainLaw {c : ℝ} (hc : 0 < c) {X₀ : ℝ} (hX₀ : 0 < X₀)
    (N : ℕ) :
    Real.exp (-1) * ∑ k ∈ Finset.range N, (X₀ * (2 : ℝ) ^ k) *
        (gammaDomainLaw 1 c).real (Ioi (2 * (X₀ * (2 : ℝ) ^ k)).toNNReal) ≤ c := by
  let a : ℕ → ℝ := fun k ↦ X₀ * (2 : ℝ) ^ k
  let s : ℝ := (X₀ * (2 : ℝ) ^ N)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by positivity)
  have h1 : IsProbabilityMeasure (gammaDomainLaw 1 c) :=
    isProbabilityMeasure_gammaDomainLaw zero_lt_one le_rfl hc.le
  have hpt : ∀ y : ℝ≥0,
      ∑ k ∈ Finset.range N, (Ioi (2 * a k).toNNReal).indicator
        (fun _ ↦ Real.exp (-1) * (s * a k)) y ≤ 1 - Real.exp (-s * (y : ℝ)) := fun y ↦ by
    let g : ℕ → ℝ := fun k ↦
      if 2 * a k < (y : ℝ) then Real.exp (-s * a k) - Real.exp (-s * a (k + 1)) else 0
    have hterm : ∀ k ∈ Finset.range N,
        (Ioi (2 * a k).toNNReal).indicator (fun _ ↦ Real.exp (-1) * (s * a k)) y ≤ g k := by
      intro k hk
      have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have ha_eq : a (k + 1) = a k + a k := by dsimp only [a]; rw [pow_succ]; ring
      by_cases hyk : 2 * a k < (y : ℝ)
      · have hmem : y ∈ Ioi (2 * a k).toNNReal := by
          rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by dsimp only [a]; positivity)]
          exact hyk
        rw [indicator_of_mem hmem]; dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hyk h]
        have hsa_le : s * a (k + 1) ≤ 1 := by
          dsimp only [s, a]
          rw [inv_mul_le_iff₀ (by positivity : 0 < X₀ * (2 : ℝ) ^ N), mul_one]
          gcongr; norm_num
        have hexp_ge : Real.exp (-1) ≤ Real.exp (-s * a (k + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp_diff : Real.exp (-s * a k) - Real.exp (-s * a (k + 1)) =
            Real.exp (-s * a (k + 1)) * (Real.exp (s * a k) - 1) := by
          rw [ha_eq]; ring_nf; rw [← Real.exp_add]; ring_nf
        have hexp_add : s * a k ≤ Real.exp (s * a k) - 1 := by
          linarith [Real.add_one_le_exp (s * a k)]
        rw [hexp_diff]
        exact mul_le_mul hexp_ge hexp_add (mul_nonneg hs_pos.le (by dsimp only [a]; positivity))
          (Real.exp_pos _).le
      · have hnot : y ∉ Ioi (2 * a k).toNNReal := by
          rw [mem_Ioi, not_lt, ← NNReal.coe_le_coe,
            Real.coe_toNNReal _ (by dsimp only [a]; positivity)]
          exact le_of_not_gt hyk
        rw [indicator_of_notMem hnot]; dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyk]
    refine (Finset.sum_le_sum hterm).trans ?_
    let S := (Finset.range N).filter (fun k ↦ 2 * a k < (y : ℝ))
    have hSg : ∑ k ∈ Finset.range N, g k =
        ∑ k ∈ S, (Real.exp (-s * a k) - Real.exp (-s * a (k + 1))) := by
      dsimp only [g, S]; rw [Finset.sum_filter]
    rw [hSg]
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · rw [hS_empty, Finset.sum_empty, sub_nonneg, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le) y.coe_nonneg
    · let m := S.max' hS_ne
      have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
      have hS_sub : S ⊆ Finset.range (m + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
      have hdiff_nn : ∀ k ∈ Finset.range (m + 1),
          0 ≤ Real.exp (-s * a k) - Real.exp (-s * a (k + 1)) := fun k _ ↦ by
        rw [sub_nonneg, Real.exp_le_exp]
        have ha_le : a k ≤ a (k + 1) := by
          have ha0 : 0 ≤ a k := by dsimp only [a]; positivity
          dsimp only [a] at ha0 ⊢; rw [pow_succ]; linarith
        nlinarith [hs_pos]
      have hsum_le : ∑ k ∈ S, (Real.exp (-s * a k) - Real.exp (-s * a (k + 1))) ≤
          ∑ k ∈ Finset.range (m + 1), (Real.exp (-s * a k) - Real.exp (-s * a (k + 1))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k hk _ ↦ hdiff_nn k hk
      have htel : ∑ k ∈ Finset.range (m + 1), (Real.exp (-s * a k) - Real.exp (-s * a (k + 1))) =
          Real.exp (-s * a 0) - Real.exp (-s * a (m + 1)) := by
        simpa using Finset.sum_range_sub' (fun k ↦ Real.exp (-s * a k)) (m + 1)
      have ha0_exp : Real.exp (-s * a 0) ≤ 1 := by
        rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le)
          (by dsimp only [a]; positivity)
      have hmy : a (m + 1) < (y : ℝ) := by
        have h := (Finset.mem_filter.mp hm_mem).2
        dsimp only [a] at h ⊢; rw [pow_succ]; linarith
      have hexp_y : Real.exp (-s * (y : ℝ)) ≤ Real.exp (-s * a (m + 1)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs_pos])
      exact hsum_le.trans (by rw [htel]; linarith)
  have hint_ind : ∀ k ∈ Finset.range N,
      Integrable (fun y : ℝ≥0 ↦ (Ioi (2 * a k).toNNReal).indicator
        (fun _ ↦ Real.exp (-1) * (s * a k)) y) (gammaDomainLaw 1 c) := fun k _ ↦
    (integrable_const _).indicator measurableSet_Ioi
  have hint_exp : Integrable (fun y : ℝ≥0 ↦ Real.exp (-s * (y : ℝ))) (gammaDomainLaw 1 c) := by
    refine Integrable.of_bound ((Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable) 1
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le) y.coe_nonneg
  have hint_le := integral_mono (integrable_finsetSum _ hint_ind)
    ((integrable_const (1 : ℝ)).sub hint_exp) hpt
  dsimp only [Pi.sub_apply] at hint_le
  rw [integral_finsetSum _ hint_ind, integral_sub (integrable_const (1 : ℝ)) hint_exp,
    integral_const, probReal_univ, one_smul] at hint_le
  have hlap : ∫ y : ℝ≥0, Real.exp (-s * (y : ℝ)) ∂gammaDomainLaw 1 c = (1 + s) ^ (-c) := by
    simpa only [neg_mul, TauCeti.laplaceTransform_apply, Real.rpow_one] using
      laplaceTransform_gammaDomainLaw zero_lt_one le_rfl hc.le hs_pos.le
  rw [hlap] at hint_le
  have hLHS : ∑ k ∈ Finset.range N, ∫ y : ℝ≥0, (Ioi (2 * a k).toNNReal).indicator
        (fun _ ↦ Real.exp (-1) * (s * a k)) y ∂gammaDomainLaw 1 c =
      s * (Real.exp (-1) * ∑ k ∈ Finset.range N,
        a k * (gammaDomainLaw 1 c).real (Ioi (2 * a k).toNNReal)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]
    ring
  rw [hLHS] at hint_le
  have hbound := hint_le.trans
    ((one_sub_one_add_rpow_neg_le hc.le hs_pos.le).trans_eq (mul_comm c s))
  exact (mul_le_mul_iff_right₀ hs_pos).mp hbound

/-- Counterexample for `\label{thm4.6}`(ii) (`main.tex`
lines 380–392):
1. `critHalfOffspring` + `sibuyaHalfImmigrant` with $\mu = 2, r \equiv 1$ satisfies $t q(t) \to
   3/2$, yet the literal $W(t)$ normalization has Laplace transform limit
   $(1 + 2\lambda^\gamma)^{-C\rho} \ne (1 + \lambda^\gamma)^{-C\rho}$ at $\lambda = 1$
   ($3^{-3/2} \ne 2^{-3/2}$);
2. `fairCoinOffspring` + `unitImmigrant` ($\gamma = 1, \mu = 1, r \equiv 1, C = 2$) satisfies all
   stated hypotheses, yet $\Gamma(1 - \gamma)$ has a pole at $\gamma = 1$ and the limit law
   `gammaDomainLaw 1 2` is light-tailed (no $K \ne 0$ gives tail $\sim K x^{-1}$, in addition to
   the $Cp$ typographical slip for $C\rho$). -/
theorem erratum_regime_ii_literalW_and_gamma_one :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y : ℝ → Ω → ℕ),
        MBPNPIProcess P 2 critHalfOffspring sibuyaHalfImmigrant (fun _ ↦ 1) Y ∧
        Tendsto (fun t ↦ TauCeti.laplaceTransform
          (normalizedProcessLaw P Y (invScaleW critHalfOffspring) t) 1)
          atTop (𝓝 ((1 + 2 * (1 : ℝ) ^ (1 / 2 : ℝ)) ^ (-(3 / 2 * 1 : ℝ)))) ∧
        (1 + 2 * (1 : ℝ) ^ (1 / 2 : ℝ)) ^ (-(3 / 2 * 1 : ℝ)) ≠
          (1 + (1 : ℝ) ^ (1 / 2 : ℝ)) ^ (-(3 / 2 * 1 : ℝ))) ∧
    (IsCriticalInfiniteVarOffspring fairCoinOffspring 1 (fun _ ↦ 1 / 2) ∧
      IsInfiniteMeanImmigrant unitImmigrant 1 (fun _ ↦ 1) ∧
      IsAsymptoticPoissonRate (fun _ ↦ 1) 1 ∧
      Tendsto (fun t ↦ t * zeroSurvivalTailQ 1 fairCoinOffspring unitImmigrant t) atTop (𝓝 2) ∧
      (1 - (1 : ℝ)) ∉ Ioi (0 : ℝ) ∧
      ∀ K ≠ (0 : ℝ), ¬ ((fun x : ℝ ↦ (gammaDomainLaw 1 2).real (Ioi x.toNNReal)) ~[atTop]
        (fun x ↦ K * x ^ (-(1 : ℝ))))) := by
  refine ⟨?_, isCriticalInfiniteVarOffspring_fairCoinOffspring,
    isInfiniteMeanImmigrant_unitImmigrant, isAsymptoticPoissonRate_const one_pos,
    tendsto_mul_zeroSurvivalTailQ_regime_ii_unit, by simp, ?_⟩
  · have hoff := isCriticalInfiniteVarOffspring_critHalfOffspring
    have himm := isInfiniteMeanImmigrant_sibuyaHalfImmigrant
    have hrate := isAsymptoticPoissonRate_const one_pos
    obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess two_pos hoff himm hrate
    refine ⟨Ω, inferInstance, P, inferInstance, Y, hY,
      tendsto_laplace_regime_ii_literalW two_pos hoff himm hrate (by norm_num : (0 : ℝ) < 3 / 2)
        tendsto_mul_zeroSurvivalTailQ_regime_ii hY zero_le_one, ?_⟩
    rw [Real.one_rpow, mul_one, mul_one]
    have hlt : (2 : ℝ) ^ (3 / 2 : ℝ) < (3 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow zero_le_two (by norm_num) (by norm_num)
    have hinv : (3 : ℝ) ^ (-(3 / 2 : ℝ)) < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg zero_le_two]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos zero_lt_two _) hlt
    norm_num at hinv ⊢; exact hinv.ne
  · intro K hK heqv
    have hK_pos : 0 < K := by
      rcases lt_or_gt_of_ne hK with hK_neg | hK_pos
      · exfalso
        have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono
          fun x hx ↦ mul_ne_zero hK (Real.rpow_pos_of_pos hx _).ne')).mp heqv).eventually
          (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
        obtain ⟨x, hrx, hx0⟩ := (hlim.and (eventually_gt_atTop (0 : ℝ))).exists
        dsimp only [Pi.div_apply] at hrx
        have hle0 : (gammaDomainLaw 1 2).real (Ioi x.toNNReal) / (K * x ^ (-(1 : ℝ))) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos measureReal_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hK_neg.le (Real.rpow_nonneg hx0.le (-1)))
        linarith
      · exact hK_pos
    have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono
      fun x hx ↦ mul_ne_zero hK_pos.ne' (Real.rpow_pos_of_pos hx _).ne')).mp heqv).eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlim.and (eventually_gt_atTop (1 : ℝ)))
    have hX₀_pos : 0 < X₀ := zero_lt_one.trans (hX₀ X₀ le_rfl).2
    let N : ℕ := ⌈4 * Real.exp 1 * 2 / K⌉₊ + 1
    have hsum := dyadic_tail_bound_gammaDomainLaw two_pos hX₀_pos N
    have hterm_ge : ∀ k ∈ Finset.range N,
        K / 4 ≤ (X₀ * (2 : ℝ) ^ k) *
          (gammaDomainLaw 1 2).real (Ioi (2 * (X₀ * (2 : ℝ) ^ k)).toNNReal) := fun k _ ↦ by
      have hx2 : X₀ ≤ 2 * (X₀ * (2 : ℝ) ^ k) := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
        nlinarith
      have hx0 : 0 < 2 * (X₀ * (2 : ℝ) ^ k) := by positivity
      have hrat := (hX₀ (2 * (X₀ * (2 : ℝ) ^ k)) hx2).1
      rw [Pi.div_apply, Real.rpow_neg hx0.le, Real.rpow_one,
        lt_div_iff₀ (mul_pos hK_pos (inv_pos.mpr hx0))] at hrat
      have hid : (1 / 2 : ℝ) * (K * (2 * (X₀ * (2 : ℝ) ^ k))⁻¹) * (X₀ * (2 : ℝ) ^ k) = K / 4 := by
        field_simp [hx0.ne']; norm_num
      nlinarith
    have hsum_ge : Real.exp (-1) * ((N : ℝ) * (K / 4)) ≤
        Real.exp (-1) * ∑ k ∈ Finset.range N, (X₀ * (2 : ℝ) ^ k) *
          (gammaDomainLaw 1 2).real (Ioi (2 * (X₀ * (2 : ℝ) ^ k)).toNNReal) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum hterm_ge
    have hN_gt : 4 * Real.exp 1 * 2 / K < (N : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    have hcontra : 2 < Real.exp (-1) * ((N : ℝ) * (K / 4)) := by
      have h1 := mul_lt_mul_of_pos_right hN_gt (div_pos hK_pos (by norm_num : (0 : ℝ) < 4))
      rw [show 4 * Real.exp 1 * 2 / K * (K / 4) = Real.exp 1 * 2 by field_simp [hK_pos.ne']] at h1
      have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-1))
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    linarith

/-- Counterexample for `\label{thm4.6}`(iv) (`main.tex`
lines 405–412, 644, 731): on `logVarOffspring` + `unitImmigrant` with $\mu = 1, r \equiv 2$
($\rho = 2$), at $x = 1/2 \in (0, 1)$, the finite-time probability is $0 \ne 1/2$ for every
$t \in [0, 1/2]$ (including $t = 1/2 > 0$, since $B(t) \le \exp(1/2) < 2$), and the asymptotic
limit is $(1/2)^2 = 1/4 \ne 1/2$. -/
theorem erratum_regime_iv_finite_time_and_rho_mu :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℕ),
      MBPNPIProcess P 1 logVarOffspring unitImmigrant (fun _ ↦ 2) Y ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2),
        P.real {ω | logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
          logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t) ≤ 1 / 2} = 0) ∧
      Tendsto (fun t ↦ P.real {ω | logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
        logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t) ≤ 1 / 2})
        atTop (𝓝 (1 / 4)) ∧
      ¬ Tendsto (fun t ↦ P.real {ω | logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
        logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t) ≤ 1 / 2})
        atTop (𝓝 (1 / 2)) := by
  have : IsProbabilityMeasure unitImmigrant := isProbabilityMeasure_unitImmigrant
  have hoff := isCriticalInfiniteVarOffspring_logVarOffspring
  have himm := isInfiniteMeanImmigrant_unitImmigrant
  have hrate := isAsymptoticPoissonRate_const two_pos
  obtain ⟨Ω, _, P, _, Y, hY⟩ := exists_mbpnpiProcess one_pos hoff himm hrate
  have h0 : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      P.real {ω | logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
        logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t) ≤ 1 / 2} = 0 := by
    intro t ht
    have hB_lt : slowScaleB logVarOffspring unitImmigrant t < 2 := by
      have hint_q : IntervalIntegrable (zeroSurvivalTailQ 1 logVarOffspring unitImmigrant)
          volume 0 t := intervalIntegrable_zeroSurvivalTailQ (ν_I := unitImmigrant)
            one_pos hoff le_rfl ht.1
      have h_int_eq :
          ∫ u in (0 : ℝ)..t, 1 / immigScalePsi unitImmigrant (invScaleW logVarOffspring u) =
            ∫ u in (0 : ℝ)..t, zeroSurvivalTailQ 1 logVarOffspring unitImmigrant u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hu
        have hz := zeroSurvivalTailQ_eq_inv_immigScalePsi one_pos hoff himm hu.1
        simpa only [zeroSurvivalTailQ_def, one_mul] using hz.symm
      have h_int_le :
          ∫ u in (0 : ℝ)..t, zeroSurvivalTailQ 1 logVarOffspring unitImmigrant u ≤ 1 / 2 := by
        have hle := intervalIntegral.integral_mono_on ht.1 hint_q intervalIntegrable_const
          fun u hu ↦ by
            rw [zeroSurvivalTailQ_eq_inv_immigScalePsi one_pos hoff himm hu.1, one_mul,
              immigScalePsi_unitImmigrant (one_le_invScaleW hoff hu.1)]
            exact div_le_one_of_le₀ (one_le_invScaleW hoff hu.1)
              (zero_le_one.trans (one_le_invScaleW hoff hu.1))
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
        exact hle.trans ht.2
      have hexp_sq : (Real.exp (1 / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add, add_halves]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      have hexp_lt2 : Real.exp (1 / 2) < 2 :=
        lt_of_pow_lt_pow_left₀ 2 (by norm_num) hexp_sq
      rw [slowScaleB_def, h_int_eq]
      exact (Real.exp_le_exp.mpr h_int_le).trans_lt hexp_lt2
    have hempty : {ω | logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
        logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t) ≤ 1 / 2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [logNormA_invScaleW hoff ht.1, logNormA_def]
      have hge1 : 1 ≤ slowScaleB logVarOffspring unitImmigrant
          (scaleV logVarOffspring (max 1 (Y t ω : ℝ))) :=
        one_le_slowScaleB hoff himm (scaleV_nonneg hoff (le_max_left 1 _))
      have hB_pos : 0 < slowScaleB logVarOffspring unitImmigrant t := slowScaleB_pos _ _ _
      rw [lt_div_iff₀ hB_pos]
      linarith
    rw [hempty, measureReal_empty]
  have hlim : Tendsto (fun t ↦ P.real {ω | logNormA logVarOffspring unitImmigrant (Y t ω : ℝ) /
      logNormA logVarOffspring unitImmigrant (invScaleW logVarOffspring t) ≤ 1 / 2})
      atTop (𝓝 (1 / 4)) := by
    have h := tendsto_prob_div_logNormA_le one_pos hoff himm hrate
      tendsto_mul_zeroSurvivalTailQ_regime_iv tendsto_cumSurvivalTailQ_regime_iv hY
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    rw [show (1 / 2 : ℝ) ^ (2 / 1 : ℝ) = 1 / 4 by norm_num] at h
    exact h
  refine ⟨Ω, inferInstance, P, inferInstance, Y, hY, h0, hlim, fun hhalf ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hhalf
  norm_num at heq

end Papers.arxiv_2501_02277
