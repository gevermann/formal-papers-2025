module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.StochasticSafeEFConcentration

import Mathlib.MeasureTheory.Measure.Real

/-!
# High-Probability Convergence Rates for Stochastic Safe-EF

Formalization of Section 5 (Theorem 5.1 and semi-stochastic Remark 5.3) and Appendix F (Lemma F.5,
Theorem F.6, and the explicit final convergence corollary) of `arXiv:2505.06053v1`, building on
`StochasticSafeEFConcentration`:

1. **Joint high-probability event and repaired Lemma F.5 / Theorem F.6**:
   `stochSafeEF_lem_g6` and `stochSafeEF_appx_theorem`.
2. **Explicit stepsize/threshold corollary and main convergence theorems**:
   `stochSafeEF_explicit_corollary`, `stochSafeEF_stochastic_convergence`, and
   `stochSafeEF_semi_stochastic_convergence` (Remark 5.3).

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{lem:g6}`, final corollary, and
  semi-stochastic remark (Section 5 lines 414–426 and Appendix F lines 2210–2371):
  `stochSafeEF_lem_g6`, `stochSafeEF_appx_theorem`, `stochSafeEF_explicit_corollary`,
  `stochSafeEF_stochastic_convergence`, `stochSafeEF_semi_stochastic_convergence`.

## Formalization Notes

See `README.md#formalization-notes` for the $0$-indexed weight bound denominator
$C_1 + \frac{C_1}{T}(t + 1)$, the weighted ergodic iterate $\overline{x}_w^T$ avoiding negative
sign flips of $f(x^t) - f(x^*)$ when $x^t$ is slightly infeasible, and the joint $1 - 2\beta$
threshold-margin split $\alpha = 4/5$.
-/

public section

open MeasureTheory Filter Finset BigOperators Optimization
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2505_06053

section StochasticRates

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {n T Nfv : ℕ} {γtilde c δ M σfv β : ℝ}
  {Ci : Fin n → E → E} {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
  {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
  {x0 xStar : E} {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
  {𝒢seq ℋ : ℕ → Fin (n + 1) → MeasurableSpace Ω}

section ParameterizedRates

variable (hn : 0 < n) (hT : 0 < T) (hγtilde : 0 < γtilde) (hc : 0 < c) (hM : 0 < M)
  (hσfv : 0 < σfv) (hNfv : 0 < Nfv) (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
  (hCi : ∀ i, IsContractiveCompressor δ (Ci i)) (hCi_meas : ∀ i, Measurable (Ci i))
  (hf : ∀ i, IsConvexSubgradOracle (f i) (f' i)) (hg : ∀ i, IsConvexSubgradOracle (g i) (g' i))
  (hf' : ∀ i, HasBoundedSubgradOracle M (f' i)) (hg' : ∀ i, HasBoundedSubgradOracle M (g' i))
  (hf'_meas : ∀ i, Measurable (f' i)) (hg'_meas : ∀ i, Measurable (g' i))
  (hfStoch : ∀ s ω i, HasBoundedSubgradOracle M (fStochGrad s i ω))
  (hgStoch : ∀ s ω i, HasBoundedSubgradOracle M (gStochGrad s i ω))
  (hℱ𝒢 : ∀ t < T, ℱ t ≤ 𝒢 t) (h𝒢seq0 : ∀ t < T, 𝒢seq t 0 = ℱ t)
  (h𝒢seq_mono : ∀ t < T, Monotone (𝒢seq t)) (h𝒢seq_le : ∀ t < T, 𝒢seq t (Fin.last n) ≤ 𝒢 t)
  (hℋ0 : ∀ t < T, ℋ t 0 = 𝒢 t) (hℋ_mono : ∀ t < T, Monotone (ℋ t))
  (hℋ_le : ∀ t < T, ℋ t (Fin.last n) ≤ ℱ (t + 1))
  (hgStoch_seq_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) ℝ ((𝒢seq t i.succ).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2))
  (hfStoch_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2))
  (hgStochGrad_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ gStochGrad t i p.1 p.2))
  (hf_cond : ∀ t < T, ∀ i : Fin n,
    P[fun ω ↦ f' i (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad
        gStochGrad x0 t ω).x - fStochGrad t i ω (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ))
        c Ci gStoch fStochGrad gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0)
  (hg_cond : ∀ t < T, ∀ i : Fin n,
    P[fun ω ↦ g' i (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad
        gStochGrad x0 t ω).x - gStochGrad t i ω (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ))
        c Ci gStoch fStochGrad gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0)
  (hg_fv_cond : ∀ t < T, ∀ i : Fin n,
    P[fun ω ↦ gStoch t i ω (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch
        fStochGrad gStochGrad x0 t ω).x - g i (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ))
        c Ci gStoch fStochGrad gStochGrad x0 t ω).x | 𝒢seq t i.castSucc] =ᵐ[P] 0)
  (hg_fv_int : ∀ t < T, ∀ i : Fin n, Integrable (fun ω ↦ Real.exp
    ((gStoch t i ω (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad
        gStochGrad x0 t ω).x - g i (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch
        fStochGrad gStochGrad x0 t ω).x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)))) P)
  (hg_fv_sg : ∀ t < T, ∀ i : Fin n, P[fun ω ↦ Real.exp
    ((gStoch t i ω (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad
        gStochGrad x0 t ω).x - g i (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch
        fStochGrad gStochGrad x0 t ω).x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ))) |
      𝒢seq t i.castSucc] ≤ᵐ[P] fun _ ↦ Real.exp 1)
  (hbatch : 50 * (1 + Real.sqrt (3 * Real.log ((T : ℝ) / β))) ^ 2 * σfv ^ 2 /
    ((n : ℝ) * c ^ 2) ≤ (Nfv : ℝ))

include hn hT hγtilde hc hM hσfv hNfv hβ hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch
  hgStoch hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le hℋ0 hℋ_mono hℋ_le hgStoch_seq_meas hfStoch_meas
  hgStochGrad_meas hf_cond hg_cond hg_fv_cond hg_fv_int hg_fv_sg hbatch

private lemma stochSafeEF_joint_good_event_of {k : ℝ} (hk : 24 ≤ k) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1Of k n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    1 - 2 * β ≤ P.real {ω |
      stochSafeEFWeightedRegret n T γ c C1 f g gHat (fun s ω' ↦ (iter s ω').x) xStar ω +
        2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 ≤
          stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T ∧
      (∀ t < T, |gHat t ω - distAverage n g (iter t ω).x| ≤ (1 - (4 / 5 : ℝ)) * c)} := by
  intro γ C1 iter gHat
  have hβ1 : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
  have h𝒢ℱ : ∀ t < T, 𝒢 t ≤ ℱ (t + 1) := fun t ht ↦
    (hℋ0 t ht ▸ hℋ_mono t ht (Fin.zero_le (Fin.last n))).trans (hℋ_le t ht)
  have hgStoch_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) ℝ ((𝒢 t).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2) :=
    fun t ht i ↦ (hgStoch_seq_meas t ht i).mono (MeasurableSpace.prod_mono
      ((h𝒢seq_mono t ht (Fin.le_last i.succ)).trans (h𝒢seq_le t ht)) le_rfl) le_rfl
  have hlift : ∀ {Φ : ℕ → Fin n → Ω → E → E}, (∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ Φ t i p.1 p.2)) →
      ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℱ (t + 1)).prod inferInstance) _ (fun p ↦ Φ t i p.1 p.2) :=
    fun hΦ t ht i ↦ (hΦ t ht i).mono (MeasurableSpace.prod_mono
      ((hℋ_mono t ht (Fin.le_last i.succ)).trans (hℋ_le t ht)) le_rfl) le_rfl
  have hE1 := stochSafeEF_cor_g5_compl_le_of (xStar := xStar) hn hT hγtilde hM hβ1 hCi hCi_meas
    hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 hℋ0 hℋ_mono hℋ_le hgStoch_meas
    hfStoch_meas hgStochGrad_meas hf_cond hg_cond hk
  have hE2_bad := (stochSafeEF_gHat_uniform_concentration hn hσfv hNfv hCi_meas hg hg' hℱ𝒢 h𝒢ℱ
    h𝒢seq0 h𝒢seq_mono h𝒢seq_le hgStoch_seq_meas (hlift hfStoch_meas) (hlift hgStochGrad_meas)
    hg_fv_cond hg_fv_int hg_fv_sg hT hβ1).1
  have hmargin := batchSize_imp_concentration_margin c hn hNfv hc hbatch
  have hE2_compl : P.real {ω | ∀ t < T, |gHat t ω - distAverage n g (iter t ω).x| ≤
      (1 - (4 / 5 : ℝ)) * c}ᶜ ≤ β := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans hE2_bad
    change ¬ ∀ t < T, |gHat t ω - distAverage n g (iter t ω).x| ≤ (1 - (4 / 5 : ℝ)) * c at hω
    push Not at hω; rcases hω with ⟨t, ht, hgt⟩; exact ⟨t, ht, hmargin.trans_lt hgt⟩
  have hjoint := one_sub_add_le_measureReal_inter_of_compl_le β β hE1 hE2_compl
  rwa [show β + β = 2 * β by ring] at hjoint

/-- Parameterized **Repaired Lemma F.5** for `k ≥ 24`. -/
theorem stochSafeEF_lem_g6_of {k : ℝ} (hk : 24 ≤ k) (hxStar : xStar ∈ feasibleSet n g)
    (hthresh : stochSafeEFRegretBoundOf k (stochSafeEFC1Of k n γtilde M) β x0 xStar
      (γtilde / Real.sqrt (T : ℝ)) M δ T <
      (2 / 5 : ℝ) * (T : ℝ) * (γtilde / Real.sqrt (T : ℝ)) * c) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1Of k n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    1 - 2 * β ≤ P.real {ω |
      ((∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t *
            (distAverage n g (iter t ω).x - distAverage n g xStar)) +
        (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t *
            (distAverage n f (iter t ω).x - distAverage n f xStar)) ≤
          stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T) ∧
      (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
      ((T : ℝ) / 2 ≤ (#(stochSafeEFFeasibleSteps c gHat T ω) : ℝ) ∨
        γ * ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, stochSafeEFNormWeight C1 T t *
          (distAverage n f (iter t ω).x - distAverage n f xStar) ≤ 0)} := by
  intro γ C1 iter gHat
  let x : ℕ → Ω → E := fun s ω' ↦ (iter s ω').x
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hk_pos : 0 < k := by linarith
  have hC1 : 0 < C1 := stochSafeEFC1Of_pos hk_pos hn hγtilde hM
  have i0 : Fin n := ⟨0, hn⟩
  have hB_nn := stochSafeEFRegretBoundOf_nonneg x0 xStar hk_pos.le hC1
    ⟨hβ.1, hβ.2.trans (by norm_num)⟩ (hCi i0).delta_pos (γ := γ) (M := M) (T := T)
  refine (stochSafeEF_joint_good_event_of (xStar := xStar) hn hT hγtilde hc hM hσfv hNfv hβ
    hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le
    hℋ0 hℋ_mono hℋ_le hgStoch_seq_meas hfStoch_meas hgStochGrad_meas hf_cond hg_cond hg_fv_cond
    hg_fv_int hg_fv_sg hbatch hk).trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hreg_full, hconc⟩
  have hreg : stochSafeEFWeightedRegret n T γ c C1 f g gHat x xStar ω ≤
      stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T :=
    (le_add_of_nonneg_right (by positivity :
      0 ≤ 2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2)).trans hreg_full
  obtain ⟨hB_ne, hdich, _, _, _⟩ := stochSafeEF_dichotomy_and_rate_of_bounds (x := x) hT hγ_pos hc
    hC1 ⟨by norm_num, by norm_num⟩ hB_nn (fun i ↦ (hf i).convexOn_univ)
    (fun i ↦ (hg i).convexOn_univ) hxStar ω hconc (hthresh.trans_eq (by ring)) hreg
  exact ⟨by rwa [stochSafeEFWeightedRegret_def] at hreg, hB_ne, hdich⟩

/-- **Repaired Lemma F.5** of `arXiv:2505.06053v1`: under the threshold
condition `stochSafeEFRegretBound < (2 / 5) * T * γ * c` and batch-size bound `Nfv`, with
probability at least $1 - 2\beta$ the weighted regret bound holds, $\mathcal{B}_{\mathrm{stoch}}$
is nonempty, and the cardinality/sign dichotomy holds. -/
theorem stochSafeEF_lem_g6 (hxStar : xStar ∈ feasibleSet n g)
    (hthresh : stochSafeEFRegretBound (stochSafeEFC1 n γtilde M) β x0 xStar
      (γtilde / Real.sqrt (T : ℝ)) M δ T <
      (2 / 5 : ℝ) * (T : ℝ) * (γtilde / Real.sqrt (T : ℝ)) * c) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1 n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    1 - 2 * β ≤ P.real {ω |
      ((∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t *
            (distAverage n g (iter t ω).x - distAverage n g xStar)) +
        (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t *
            (distAverage n f (iter t ω).x - distAverage n f xStar)) ≤
          stochSafeEFRegretBound C1 β x0 xStar γ M δ T) ∧
      (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
      ((T : ℝ) / 2 ≤ (#(stochSafeEFFeasibleSteps c gHat T ω) : ℝ) ∨
        γ * ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, stochSafeEFNormWeight C1 T t *
          (distAverage n f (iter t ω).x - distAverage n f xStar) ≤ 0)} := by
  have hthresh' : stochSafeEFRegretBoundOf 48 (stochSafeEFC1Of 48 n γtilde M) β x0 xStar
      (γtilde / Real.sqrt (T : ℝ)) M δ T <
      (2 / 5 : ℝ) * (T : ℝ) * (γtilde / Real.sqrt (T : ℝ)) * c := by
    simpa only [stochSafeEFRegretBound_def, stochSafeEFRegretBoundOf_def, stochSafeEFC1_def,
      stochSafeEFC1Of_def, show (48 : ℝ) / 2 + 2 = 26 by norm_num] using hthresh
  simpa only [stochSafeEFRegretBound_def, stochSafeEFRegretBoundOf_def, stochSafeEFC1_def,
    stochSafeEFC1Of_def, show (48 : ℝ) / 2 + 2 = 26 by norm_num] using
    stochSafeEF_lem_g6_of hn hT hγtilde hc hM hσfv hNfv hβ hCi hCi_meas hf hg hf' hg' hf'_meas
      hg'_meas hfStoch hgStoch hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le hℋ0 hℋ_mono hℋ_le hgStoch_seq_meas
      hfStoch_meas hgStochGrad_meas hf_cond hg_cond hg_fv_cond hg_fv_int hg_fv_sg hbatch (k := 48)
      (by norm_num) hxStar hthresh'

/-- Parameterized **Repaired Theorem F.6** for `k ≥ 24`. -/
theorem stochSafeEF_appx_theorem_of {k : ℝ} (hk : 24 ≤ k) (hxStar : xStar ∈ feasibleSet n g)
    (hthresh : stochSafeEFRegretBoundOf k (stochSafeEFC1Of k n γtilde M) β x0 xStar
      (γtilde / Real.sqrt (T : ℝ)) M δ T <
      (2 / 5 : ℝ) * (T : ℝ) * (γtilde / Real.sqrt (T : ℝ)) * c) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1Of k n γtilde M
    let w := stochSafeEFWeight C1 T
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let x := fun s ω ↦ (iter s ω).x; let gHat := stochSafeEFGHat n gStoch x
    1 - 2 * β ≤ P.real {ω | (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
      distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
        (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) +
          2 * γ * M ^ 2 * (k / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) ∧
      distAverage n g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤ 2 * c ∧
      distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤ 2 * c} := by
  intro γ C1 w iter x gHat
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hk_pos : 0 < k := by linarith
  have hC1 : 0 < C1 := stochSafeEFC1Of_pos hk_pos hn hγtilde hM
  have i0 : Fin n := ⟨0, hn⟩
  have hB_nn := stochSafeEFRegretBoundOf_nonneg x0 xStar hk_pos.le hC1
    ⟨hβ.1, hβ.2.trans (by norm_num)⟩ (hCi i0).delta_pos (γ := γ) (M := M) (T := T)
  refine (stochSafeEF_joint_good_event_of (xStar := xStar) hn hT hγtilde hc hM hσfv hNfv hβ
    hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le
    hℋ0 hℋ_mono hℋ_le hgStoch_seq_meas hfStoch_meas hgStochGrad_meas hf_cond hg_cond hg_fv_cond
    hg_fv_int hg_fv_sg hbatch hk).trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hreg_full, hconc⟩
  have hreg : stochSafeEFWeightedRegret n T γ c C1 f g gHat x xStar ω ≤
      stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T :=
    (le_add_of_nonneg_right (by positivity :
      0 ≤ 2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2)).trans hreg_full
  obtain ⟨hB_ne, _, hf_le, hg_w, hg_u⟩ := stochSafeEF_dichotomy_and_rate_of_bounds (x := x) hT
    hγ_pos hc hC1 ⟨by norm_num, by norm_num⟩ hB_nn (fun i ↦ (hf i).convexOn_univ)
    (fun i ↦ (hg i).convexOn_univ) hxStar ω hconc (hthresh.trans_eq (by ring)) hreg
  have hf_eq : 2 * stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T / (γ * (T : ℝ)) =
      (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) +
        2 * γ * M ^ 2 * (k / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) := by
    rw [stochSafeEFRegretBoundOf_def]; field_simp [hγ_pos.ne', hT_pos.ne']
  exact ⟨hB_ne, hf_le.trans_eq hf_eq, hg_w.trans (by linarith), hg_u.trans (by linarith)⟩

/-- **Repaired Theorem F.6** of `arXiv:2505.06053v1`: under the
threshold condition `stochSafeEFRegretBound < (2 / 5) * T * γ * c` and batch-size bound `Nfv`,
with probability at least $1 - 2\beta$, $\mathcal{B}_{\mathrm{stoch}}$ is nonempty, the weighted
ergodic iterate $\overline{x}_w^T$ satisfies the sharp (and constant-$50$) suboptimality bound,
and both $\overline{x}_w^T$ and $\overline{x}^T$ satisfy $g(\cdot) \le 2 c$. -/
theorem stochSafeEF_appx_theorem (hxStar : xStar ∈ feasibleSet n g)
    (hthresh : stochSafeEFRegretBound (stochSafeEFC1 n γtilde M) β x0 xStar
      (γtilde / Real.sqrt (T : ℝ)) M δ T <
      (2 / 5 : ℝ) * (T : ℝ) * (γtilde / Real.sqrt (T : ℝ)) * c) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1 n γtilde M
    let w := stochSafeEFWeight C1 T
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let x := fun s ω ↦ (iter s ω).x
    let gHat := stochSafeEFGHat n gStoch x
    1 - 2 * β ≤ P.real {ω |
      (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
      distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
        (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) +
          2 * γ * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) ∧
      distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
        (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) +
          2 * γ * M ^ 2 * (50 + 12 * Real.sqrt (1 - δ) / δ) ∧
      distAverage n g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤ 2 * c ∧
      distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤ 2 * c} := by
  have hthresh' : stochSafeEFRegretBoundOf 48 (stochSafeEFC1Of 48 n γtilde M) β x0 xStar
      (γtilde / Real.sqrt (T : ℝ)) M δ T <
      (2 / 5 : ℝ) * (T : ℝ) * (γtilde / Real.sqrt (T : ℝ)) * c := by
    simpa only [stochSafeEFRegretBound_def, stochSafeEFRegretBoundOf_def, stochSafeEFC1_def,
      stochSafeEFC1Of_def, show (48 : ℝ) / 2 + 2 = 26 by norm_num] using hthresh
  have h48 := stochSafeEF_appx_theorem_of hn hT hγtilde hc hM hσfv hNfv hβ hCi hCi_meas hf hg hf'
    hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le hℋ0 hℋ_mono hℋ_le
    hgStoch_seq_meas hfStoch_meas hgStochGrad_meas hf_cond hg_cond hg_fv_cond hg_fv_int hg_fv_sg
    hbatch (k := 48) (by norm_num) hxStar hthresh'
  refine h48.trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hB_ne, hf26, hgw, hgu⟩
  have hf26' : distAverage n f
        (stochSafeEFWeightedAvgIter c (stochSafeEFWeight (stochSafeEFC1 n γtilde M) T)
          (stochSafeEFGHat n gStoch (fun s ω ↦
            (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad gStochGrad
              x0 s ω).x))
          (fun s ω ↦ (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad
            gStochGrad x0 s ω).x) T ω) -
        distAverage n f xStar ≤
      (2 * stochSafeEFC1 n γtilde M * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) /
          ((γtilde / Real.sqrt (T : ℝ)) * (T : ℝ)) +
        2 * (γtilde / Real.sqrt (T : ℝ)) * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) := by
    simpa only [stochSafeEFC1_def, stochSafeEFC1Of_def,
      show (48 : ℝ) / 2 + 2 = 26 by norm_num] using hf26
  have hγ_nn : 0 ≤ (γtilde / Real.sqrt (T : ℝ)) * M ^ 2 := by positivity
  exact ⟨hB_ne, hf26', hf26'.trans (by nlinarith), hgw, hgu⟩

end ParameterizedRates

section ExplicitAndMainRates

variable {R : ℝ} (hn : 0 < n) (hT : 0 < T) (hR_pos : 0 < R) (hM : 0 < M)
  (hCi : ∀ i, IsContractiveCompressor δ (Ci i)) (hCi_meas : ∀ i, Measurable (Ci i))
  (hf : ∀ i, IsConvexSubgradOracle (f i) (f' i)) (hg : ∀ i, IsConvexSubgradOracle (g i) (g' i))
  (hf' : ∀ i, HasBoundedSubgradOracle M (f' i)) (hg' : ∀ i, HasBoundedSubgradOracle M (g' i))
  (hf'_meas : ∀ i, Measurable (f' i)) (hg'_meas : ∀ i, Measurable (g' i))
  (hfStoch : ∀ s ω i, HasBoundedSubgradOracle M (fStochGrad s i ω))
  (hgStoch : ∀ s ω i, HasBoundedSubgradOracle M (gStochGrad s i ω))
  (hxStar : xStar ∈ feasibleSet n g) (hR : ‖x0 - xStar‖ ≤ R)
  (hℋ_mono : ∀ t < T, Monotone (ℋ t))
  (hℋ_le : ∀ t < T, ℋ t (Fin.last n) ≤ ℱ (t + 1))
  (hfStoch_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2))
  (hgStochGrad_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ gStochGrad t i p.1 p.2))

section StochasticExplicit

variable (hσfv : 0 < σfv) (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
  (hℱ𝒢 : ∀ t < T, ℱ t ≤ 𝒢 t) (h𝒢seq0 : ∀ t < T, 𝒢seq t 0 = ℱ t)
  (h𝒢seq_mono : ∀ t < T, Monotone (𝒢seq t)) (h𝒢seq_le : ∀ t < T, 𝒢seq t (Fin.last n) ≤ 𝒢 t)
  (hℋ0 : ∀ t < T, ℋ t 0 = 𝒢 t)
  (hgStoch_seq_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) ℝ ((𝒢seq t i.succ).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2))

include hn hT hR_pos hM hσfv hβ hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch
  hxStar hR hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le hℋ0 hℋ_mono hℋ_le hgStoch_seq_meas hfStoch_meas
  hgStochGrad_meas

/-- **Explicit Final Corollary (`main.tex:2287–2298`)** of `arXiv:2505.06053v1`:
for $\gamma = \frac{R\sqrt{\delta}}{M\sqrt{T}}$ and
$c = \frac{128 R M (1 + \log(1 / \beta))}{\sqrt{\delta T}}$ with sufficient batch size
$N_{\mathrm{fv}}$ and tight weight normalization $C_1^{(24)} = \frac{24 R^2 \delta}{n}$ (from the
$3/2$ Liu–Zhou–Orabona martingale bound), the threshold condition holds strictly and with
probability at least $1 - 2\beta$ both the sharp $(48 / n \log(1/\beta) + 54)$ and unconditional
$(48 \log(1/\beta) + 128)$ objective bounds (for all $n \ge 1$) and the
$256 R M (1 + \log(1/\beta)) / \sqrt{\delta T}$ constraint bounds hold. -/
theorem stochSafeEF_explicit_corollary (hNfv : 0 < Nfv)
    (hf_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ f' i (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0)
    (hg_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ g' i (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0)
    (hg_fv_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ gStoch t i ω (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x -
        g i (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x | 𝒢seq t i.castSucc] =ᵐ[P] 0)
    (hg_fv_int : ∀ t < T, ∀ i : Fin n, Integrable (fun ω ↦ Real.exp
      ((gStoch t i ω (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x -
        g i (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ)))) P)
    (hg_fv_sg : ∀ t < T, ∀ i : Fin n, P[fun ω ↦ Real.exp
      ((gStoch t i ω (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x -
        g i (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci gStoch fStochGrad
          gStochGrad x0 t ω).x) ^ 2 / (σfv ^ 2 / (Nfv : ℝ))) | 𝒢seq t i.castSucc] ≤ᵐ[P]
      fun _ ↦ Real.exp 1)
    (hbatch : 50 * (1 + Real.sqrt (3 * Real.log ((T : ℝ) / β))) ^ 2 * σfv ^ 2 /
      ((n : ℝ) * (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) ^ 2) ≤
      (Nfv : ℝ)) :
    let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
    let c := 128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))
    let C1 := stochSafeEFC1Of 24 n (R * Real.sqrt δ / M) M
    let w := stochSafeEFWeight C1 T
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let x := fun s ω ↦ (iter s ω).x; let gHat := stochSafeEFGHat n gStoch x
    stochSafeEFRegretBoundOf 24 C1 β x0 xStar γ M δ T < (2 / 5 : ℝ) * (T : ℝ) * γ * c ∧
      1 - 2 * β ≤ P.real {ω | (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
        distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
          (M * R / Real.sqrt (δ * (T : ℝ))) * ((48 / (n : ℝ)) * Real.log (1 / β) + 54) ∧
        distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
          (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128) ∧
        distAverage n g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤
          256 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) ∧
        distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤
          256 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))} := by
  intro γ c C1 w iter x gHat
  have i0 : Fin n := ⟨0, hn⟩
  have hδ : 0 < δ := (hCi i0).delta_pos; have hδ_le : δ ≤ 1 := (hCi i0).delta_le_one
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ1 : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
  have hlog_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ.1).mpr hβ1.2.le)
  have hγtilde_pos : 0 < R * Real.sqrt δ / M := by positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hγ_eq : R * Real.sqrt δ / M / Real.sqrt (T : ℝ) = γ := by dsimp only [γ]; ring
  have hreg_le := stochSafeEF_explicit_regret_le_tight hn hT hM hδ hδ_le hβ1 hR
  have hTγc : (2 / 5 : ℝ) * (T : ℝ) * γ * c = (256 / 5 : ℝ) * R ^ 2 * (1 + Real.log (1 / β)) := by
    dsimp only [γ, c]; rw [Real.sqrt_mul hδ.le]
    have hrtT := Real.mul_self_sqrt hT_pos.le
    field_simp [hM.ne', (Real.sqrt_pos.mpr hδ).ne', (Real.sqrt_pos.mpr hT_pos).ne']; nlinarith
  have hthresh : stochSafeEFRegretBoundOf 24 C1 β x0 xStar γ M δ T <
      (2 / 5 : ℝ) * (T : ℝ) * γ * c := by
    rw [hTγc]; nlinarith [sq_pos_of_pos hR_pos]
  refine ⟨hthresh, ?_⟩
  have happx := stochSafeEF_appx_theorem_of hn hT hγtilde_pos hc_pos hM
    hσfv hNfv hβ hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 h𝒢seq0
    h𝒢seq_mono h𝒢seq_le hℋ0 hℋ_mono hℋ_le hgStoch_seq_meas hfStoch_meas hgStochGrad_meas
    (by simpa only [hγ_eq] using hf_cond) (by simpa only [hγ_eq] using hg_cond)
    (by simpa only [hγ_eq] using hg_fv_cond) (by simpa only [hγ_eq] using hg_fv_int)
    (by simpa only [hγ_eq] using hg_fv_sg) hbatch (k := 24) (by norm_num) hxStar
    (by simpa only [hγ_eq] using hthresh)
  simp only [hγ_eq] at happx
  refine happx.trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hB_ne, hf24, hgw, hgu⟩
  have hf_sharp := stochSafeEF_explicit_sharp_le_tight hn hT hR_pos hM hδ hδ_le hlog_nn hR
  have hf_le1 : distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) -
      distAverage n f xStar ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * ((48 / (n : ℝ)) * Real.log (1 / β) + 54) :=
    hf24.trans hf_sharp
  have hf_uncond : distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) -
      distAverage n f xStar ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128) := by
    have hdiv : 48 / (n : ℝ) ≤ 48 := (div_le_iff₀ hn_pos).mpr (by linarith)
    refine hf_le1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)); nlinarith
  have h2c : 2 * c = 256 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) := by
    dsimp only [c]; ring
  exact ⟨hB_ne, hf_le1, hf_uncond, hgw.trans_eq h2c, hgu.trans_eq h2c⟩

/-- **Theorem 5.1** of `arXiv:2505.06053v1`: there exist stepsize
$\gamma > 0$, threshold $c > 0$, and batch-size requirement such that with probability at least
$1 - 2\beta$, the weighted ergodic iterate achieves
$f(\overline{x}_w^T) - f(x^*) \le 128 (MR + \sigma_{\mathrm{fv}}/\sqrt{N_{\mathrm{fv}}})
(1 + \log(1/\beta)) / \sqrt{\delta T}$ and both $\overline{x}_w^T$ and $\overline{x}^T$ satisfy
the corresponding $256$-constant constraint bound. -/
theorem stochSafeEF_stochastic_convergence :
    ∃ γ > 0, ∃ c > 0, ∃ N0 : ℝ, 0 < N0 ∧
      ∀ (Nfv : ℕ), 0 < Nfv → N0 ≤ (Nfv : ℝ) →
        (∀ t < T, ∀ i : Fin n,
          P[fun ω ↦ f' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
            fStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
            ℋ t i.castSucc] =ᵐ[P] 0) →
        (∀ t < T, ∀ i : Fin n,
          P[fun ω ↦ g' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
            gStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
            ℋ t i.castSucc] =ᵐ[P] 0) →
        (∀ t < T, ∀ i : Fin n,
          P[fun ω ↦ gStoch t i ω
              (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
            g i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
            𝒢seq t i.castSucc] =ᵐ[P] 0) →
        (∀ t < T, ∀ i : Fin n, Integrable (fun ω ↦ Real.exp
          ((gStoch t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
            g i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x) ^ 2 /
            (σfv ^ 2 / (Nfv : ℝ)))) P) →
        (∀ t < T, ∀ i : Fin n, P[fun ω ↦ Real.exp
          ((gStoch t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
            g i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x) ^ 2 /
            (σfv ^ 2 / (Nfv : ℝ))) | 𝒢seq t i.castSucc] ≤ᵐ[P] fun _ ↦ Real.exp 1) →
        let C1 := stochSafeEFC1Of 24 n (R * Real.sqrt δ / M) M
        let w := stochSafeEFWeight C1 T
        let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
        let x := fun s ω ↦ (iter s ω).x; let gHat := stochSafeEFGHat n gStoch x
        1 - 2 * β ≤ P.real {ω |
          (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
          distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
            128 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
              Real.sqrt (δ * (T : ℝ)) ∧
          distAverage n g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤
            256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
              Real.sqrt (δ * (T : ℝ)) ∧
          distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤
            256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
              Real.sqrt (δ * (T : ℝ))} := by
  have i0 : Fin n := ⟨0, hn⟩; have hδ : 0 < δ := (hCi i0).delta_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_nn : 0 ≤ Real.log (1 / β) :=
    Real.log_nonneg ((one_le_div hβ.1).mpr (hβ.2.le.trans (by norm_num)))
  set γ0 := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
  set c0 := 128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))
  set N0 := 50 * (1 + Real.sqrt (3 * Real.log ((T : ℝ) / β))) ^ 2 * σfv ^ 2 / ((n : ℝ) * c0 ^ 2)
  refine ⟨γ0, by dsimp only [γ0]; positivity, c0, by dsimp only [c0]; positivity, N0,
    by dsimp only [N0]; positivity,
    fun Nfv hNfv hbatch hf_cond hg_cond hg_fv_cond hg_fv_int hg_fv_sg ↦ ?_⟩
  have hcor := (stochSafeEF_explicit_corollary hn hT hR_pos hM hCi hCi_meas hf hg hf' hg'
    hf'_meas hg'_meas hfStoch hgStoch hxStar hR hℋ_mono hℋ_le hfStoch_meas hgStochGrad_meas
    hσfv hβ hℱ𝒢 h𝒢seq0 h𝒢seq_mono h𝒢seq_le hℋ0 hgStoch_seq_meas hNfv hf_cond hg_cond hg_fv_cond
    hg_fv_int hg_fv_sg hbatch).2
  refine hcor.trans (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨hB_ne, _, hf_le, hg_w, hg_u⟩
  have hMR_le : M * R ≤ M * R + σfv / Real.sqrt (Nfv : ℝ) := by
    linarith [show 0 ≤ σfv / Real.sqrt (Nfv : ℝ) by positivity]
  have hf_bound : (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128) ≤
      128 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
        Real.sqrt (δ * (T : ℝ)) := by
    calc (M * R / Real.sqrt (δ * (T : ℝ))) * (48 * Real.log (1 / β) + 128)
      _ ≤ (M * R / Real.sqrt (δ * (T : ℝ))) * (128 * (1 + Real.log (1 / β))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 128 * (M * R) * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) := by ring
      _ ≤ 128 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
            Real.sqrt (δ * (T : ℝ)) := by gcongr
  have hg_bound : 256 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) ≤
      256 * (M * R + σfv / Real.sqrt (Nfv : ℝ)) * (1 + Real.log (1 / β)) /
        Real.sqrt (δ * (T : ℝ)) := by
    rw [show 256 * R * M * (1 + Real.log (1 / β)) =
      256 * (M * R) * (1 + Real.log (1 / β)) by ring]
    gcongr
  exact ⟨hB_ne, hf_le.trans hf_bound, hg_w.trans hg_bound, hg_u.trans hg_bound⟩

end StochasticExplicit

section SemiStochasticExplicit

include hn hT hR_pos hM hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hxStar hR
  hℋ_mono hℋ_le hfStoch_meas hgStochGrad_meas

/-- **Semi-stochastic specialization (Remark 5.3, `main.tex:414–416`)**: when constraint
evaluations are deterministic (`gStoch _ i _ x = g i x`, `𝒢 t = ℱ t`), no stage-1 concentration
union bound or batch size is needed; taking $\alpha = 1$ gives with probability at least
$1 - \beta$ (for any $\beta \in (0, 1)$) both
$f(\overline{x}_w^T) - f(x^*) \le 128 M R (1 + \log(1/\beta)) / \sqrt{\delta T}$ and
$g(\overline{x}_w^T), g(\overline{x}^T) \le 128 M R (1 + \log(1/\beta)) / \sqrt{\delta T}$. -/
theorem stochSafeEF_semi_stochastic_convergence (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hℋ0 : ∀ t < T, ℋ t 0 = ℱ t)
    (hf_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ f' i (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci
          (fun _ j _ y ↦ g j y) fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci
          (fun _ j _ y ↦ g j y) fStochGrad gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0)
    (hg_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ g' i (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci
          (fun _ j _ y ↦ g j y) fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n (R * Real.sqrt δ / (M * Real.sqrt (T : ℝ)))
          (128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))) Ci
          (fun _ j _ y ↦ g j y) fStochGrad gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0) :
    let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
    let c := 128 * R * M * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))
    let C1 := stochSafeEFC1 n (R * Real.sqrt δ / M) M
    let w := stochSafeEFWeight C1 T
    let gDet : ℕ → Fin n → Ω → E → ℝ := fun _ i _ y ↦ g i y
    let iter := stochSafeEFIter n γ c Ci gDet fStochGrad gStochGrad x0
    let x := fun s ω ↦ (iter s ω).x; let gHat := stochSafeEFGHat n gDet x
    1 - β ≤ P.real {ω | (stochSafeEFFeasibleSteps c gHat T ω).Nonempty ∧
      distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
        128 * M * R * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) ∧
      distAverage n g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤
        128 * M * R * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) ∧
      distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤
        128 * M * R * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ))} := by
  intro γ c C1 w gDet iter x gHat
  have i0 : Fin n := ⟨0, hn⟩
  have hδ : 0 < δ := (hCi i0).delta_pos; have hδ_le : δ ≤ 1 := (hCi i0).delta_le_one
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ.1).mpr hβ.2.le)
  have hγtilde_pos : 0 < R * Real.sqrt δ / M := by positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hC1 : 0 < C1 := stochSafeEFC1_pos hn hγtilde_pos hM
  have hγ_eq : R * Real.sqrt δ / M / Real.sqrt (T : ℝ) = γ := by dsimp only [γ]; ring
  have hgDet_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) ℝ ((ℱ t).prod inferInstance) _ (fun p ↦ gDet t i p.1 p.2) :=
    fun _ _ i ↦ (continuous_of_isConvexSubgradOracle_bounded (hg i) (hg' i)).measurable.comp
      measurable_snd
  have hcor := stochSafeEF_cor_g5 (𝒢 := fun t ↦ ℱ t) (xStar := xStar) hn hT hγtilde_pos hM hβ hCi
    hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch (fun _ _ ↦ le_rfl) hℋ0 hℋ_mono hℋ_le
    hgDet_meas hfStoch_meas hgStochGrad_meas (by simpa only [hγ_eq] using hf_cond)
    (by simpa only [hγ_eq] using hg_cond)
  simp only [hγ_eq] at hcor
  have hB_le := stochSafeEF_explicit_regret_le hn hT hM hδ hδ_le hβ hR
  have hTγc : (T : ℝ) / 2 * γ * (1 * c) = 64 * R ^ 2 * (1 + Real.log (1 / β)) := by
    dsimp only [γ, c]; rw [Real.sqrt_mul hδ.le]
    have hrtT := Real.mul_self_sqrt hT_pos.le
    field_simp [hM.ne', (Real.sqrt_pos.mpr hδ).ne', (Real.sqrt_pos.mpr hT_pos).ne']; nlinarith
  have hB_lt : stochSafeEFRegretBound C1 β x0 xStar γ M δ T < (T : ℝ) / 2 * γ * (1 * c) := by
    rw [hTγc]; nlinarith [sq_pos_of_pos hR_pos]
  have hB_nn := stochSafeEFRegretBound_nonneg x0 xStar hC1 hβ hδ (γ := γ) (M := M) (T := T)
  refine hcor.trans (measureReal_mono fun ω hω ↦ ?_)
  have hreg : stochSafeEFWeightedRegret n T γ c C1 f g gHat x xStar ω ≤
      stochSafeEFRegretBound C1 β x0 xStar γ M δ T := by
    rw [stochSafeEFWeightedRegret_def]
    exact (le_add_of_nonneg_right (by positivity :
      0 ≤ 2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2)).trans hω
  obtain ⟨hB_ne, _, hf_le, hg_w, hg_u⟩ := stochSafeEF_dichotomy_and_rate_of_bounds (x := x) hT
    hγ_pos hc_pos hC1 ⟨zero_lt_one, le_rfl⟩ hB_nn (fun i ↦ (hf i).convexOn_univ)
    (fun i ↦ (hg i).convexOn_univ) hxStar ω (fun t _ ↦ by
      have heq : gHat t ω = distAverage n g (x t ω) := stochSafeEFGHat_def n gDet x t ω
      simp [heq]) hB_lt hreg
  have hrate_le_c : 2 * stochSafeEFRegretBound C1 β x0 xStar γ M δ T / (γ * (T : ℝ)) ≤ c := by
    have h1 := mul_le_mul_of_nonneg_left hB_lt.le (by positivity : 0 ≤ 2 / (γ * (T : ℝ)))
    refine (show 2 * stochSafeEFRegretBound C1 β x0 xStar γ M δ T / (γ * (T : ℝ)) =
        2 / (γ * (T : ℝ)) * stochSafeEFRegretBound C1 β x0 xStar γ M δ T by ring).le.trans
      (h1.trans_eq (by field_simp [hγ_pos.ne', hT_pos.ne']))
  have hc_comm : c = 128 * M * R * (1 + Real.log (1 / β)) / Real.sqrt (δ * (T : ℝ)) := by
    dsimp only [c]; ring
  exact ⟨hB_ne, (hf_le.trans hrate_le_c).trans_eq hc_comm,
    (hg_w.trans_eq (by ring)).trans_eq hc_comm, (hg_u.trans_eq (by ring)).trans_eq hc_comm⟩

end SemiStochasticExplicit

end ExplicitAndMainRates

end StochasticRates

end Papers.arxiv_2505_06053
