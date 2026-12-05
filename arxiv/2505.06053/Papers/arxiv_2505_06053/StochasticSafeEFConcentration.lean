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

public import Papers.arxiv_2505_06053.StochasticSafeEFWeights

import Mathlib.MeasureTheory.Measure.Real

/-!
# Stage-1 Constraint Concentration and Deterministic Dichotomy for Stochastic Safe-EF

Formalization of the Stage-1 empirical constraint concentration bounds and the deterministic
threshold dichotomy / algebraic rate inequalities for stochastic `Safe-EF` (`arXiv:2505.06053v1`,
Appendix F), building on `StochasticSafeEFWeights`:

1. **Probability union-complement utilities**: `one_sub_le_measureReal_of_compl_le` and
   `one_sub_add_le_measureReal_inter_of_compl_le`.
2. **Stage-1 constraint concentration (`main.tex:2336–2355`)**: per-step martingale concentration
   `stochSafeEF_gHat_step_concentration` and uniform union-bound concentration
   `stochSafeEF_gHat_uniform_concentration`.
3. **Deterministic dichotomy and explicit rate bounds**: parameterized threshold dichotomy and
   ergodic rate `stochSafeEF_dichotomy_and_rate_of_bounds`, batch-size concentration margin
   `batchSize_imp_concentration_margin`, and explicit stepsize algebraic bounds
   `stochSafeEF_explicit_regret_le`, `stochSafeEF_explicit_sharp_le`,
   `stochSafeEF_explicit_regret_le_tight`, and `stochSafeEF_explicit_sharp_le_tight`.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- Appendix F constraint concentration (lines 2336–2355):
  `stochSafeEF_gHat_step_concentration`, `stochSafeEF_gHat_uniform_concentration`.
- Appendix F Lemma F.5, Theorem F.6, and explicit corollary setup (lines 2210–2371):
  `stochSafeEF_dichotomy_and_rate_of_bounds`, `batchSize_imp_concentration_margin`,
  `stochSafeEF_explicit_regret_le`, `stochSafeEF_explicit_sharp_le`,
  `stochSafeEF_explicit_regret_le_tight`, `stochSafeEF_explicit_sharp_le_tight`.

## Formalization Notes

See `README.md#formalization-notes` for the joint $1 - 2\beta$ threshold-margin split
$\alpha = 4/5$ and weighted ergodic iterate $\overline{x}_w^T$.
-/

public section

open MeasureTheory Filter Finset BigOperators Optimization
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2505_06053

/-- Probability lower bound $1 - p \le P(A)$ from a complement upper bound $P(A^c) \le p$. -/
theorem one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (p : ℝ) (h : P.real Aᶜ ≤ p) : 1 - p ≤ P.real A := by
  have huniv : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := P) A Aᶜ
  linarith

/-- Union-complement probability lower bound $1 - (p + q) \le P(A \cap B)$ from
$P(A^c) \le p$ and $P(B^c) \le q$. -/
theorem one_sub_add_le_measureReal_inter_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} (p q : ℝ)
    (hA : P.real Aᶜ ≤ p) (hB : P.real Bᶜ ≤ q) : 1 - (p + q) ≤ P.real (A ∩ B) := by
  refine one_sub_le_measureReal_of_compl_le (p + q) ?_
  rw [Set.compl_inter]; exact (measureReal_union_le (μ := P) Aᶜ Bᶜ).trans (add_le_add hA hB)

/-! ### 1. Stage-1 constraint concentration (`main.tex:2336–2355`) -/

section Stage1Concentration

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {n T Nfv : ℕ} {γ c M σfv : ℝ}
  {Ci : Fin n → E → E} {g : Fin n → E → ℝ} {g' : Fin n → E → E}
  {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
  {x0 : E} {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
  {𝒢seq : ℕ → Fin (n + 1) → MeasurableSpace Ω}
  (hn : 0 < n) (hσfv : 0 < σfv) (hNfv : 0 < Nfv)
  (hCi_meas : ∀ i, Measurable (Ci i)) (hg : ∀ i, IsConvexSubgradOracle (g i) (g' i))
  (hg' : ∀ i, HasBoundedSubgradOracle M (g' i))
  (hℱ𝒢 : ∀ s < T, ℱ s ≤ 𝒢 s) (h𝒢ℱ : ∀ s < T, 𝒢 s ≤ ℱ (s + 1))
  (h𝒢seq0 : ∀ s < T, 𝒢seq s 0 = ℱ s) (h𝒢seq_mono : ∀ s < T, Monotone (𝒢seq s))
  (h𝒢seq_le : ∀ s < T, 𝒢seq s (Fin.last n) ≤ 𝒢 s)
  (hgStoch_seq_meas : ∀ s < T, ∀ i : Fin n,
    @Measurable (Ω × E) ℝ ((𝒢seq s i.succ).prod inferInstance) _ (fun p ↦ gStoch s i p.1 p.2))
  (hfStoch_meas : ∀ s < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℱ (s + 1)).prod inferInstance) _ (fun p ↦ fStochGrad s i p.1 p.2))
  (hgStochGrad_meas : ∀ s < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℱ (s + 1)).prod inferInstance) _ (fun p ↦ gStochGrad s i p.1 p.2))
  (hg_fv_cond : ∀ s < T, ∀ i : Fin n,
    P[fun ω ↦ gStoch s i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x -
      g i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x |
      𝒢seq s i.castSucc] =ᵐ[P] 0)
  (hg_fv_int : ∀ s < T, ∀ i : Fin n, Integrable (fun ω ↦ Real.exp
    ((gStoch s i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x -
      g i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x) ^ 2 /
      (σfv ^ 2 / (Nfv : ℝ)))) P)
  (hg_fv_sg : ∀ s < T, ∀ i : Fin n, P[fun ω ↦ Real.exp
    ((gStoch s i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x -
      g i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x) ^ 2 /
      (σfv ^ 2 / (Nfv : ℝ))) | 𝒢seq s i.castSucc] ≤ᵐ[P] fun _ ↦ Real.exp 1)

include hn hσfv hNfv hCi_meas hg hg' hℱ𝒢 h𝒢ℱ h𝒢seq0 h𝒢seq_mono h𝒢seq_le hgStoch_seq_meas
  hfStoch_meas hgStochGrad_meas hg_fv_cond hg_fv_int hg_fv_sg

/-- Per-step martingale concentration bound for the empirical constraint average $\hat{g}^t$
obtained by applying `concentration_lemma_real` across the $n$ workers in `𝒢seq t`. -/
theorem stochSafeEF_gHat_step_concentration {b : ℝ} (hb : 0 ≤ b) {t : ℕ} (ht : t < T) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * b) * (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) ≤
      |gHat t ω - distAverage n g (iter t ω).x|} ≤ Real.exp (-b ^ 2 / 3) := by
  intro iter gHat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hNfv_pos : (0 : ℝ) < Nfv := Nat.cast_pos.mpr hNfv
  have hgStoch_meas : ∀ s < T, ∀ i : Fin n,
      @Measurable (Ω × E) ℝ ((𝒢 s).prod inferInstance) _ (fun p ↦ gStoch s i p.1 p.2) :=
    fun s hs i ↦ (hgStoch_seq_meas s hs i).mono (MeasurableSpace.prod_mono
      ((h𝒢seq_mono s hs (Fin.le_last i.succ)).trans (h𝒢seq_le s hs)) le_rfl) le_rfl
  obtain ⟨hstate, _⟩ := stronglyMeasurable_stochSafeEFIter x0 hℱ𝒢 h𝒢ℱ hCi_meas hgStoch_meas
    hfStoch_meas hgStochGrad_meas
  have hx_t : Measurable[ℱ t] (fun ω ↦ (iter t ω).x) := (hstate t ht.le).1.measurable
  have h𝒢seqΩ : 𝒢seq t (Fin.last n) ≤ mΩ :=
    (h𝒢seq_le t ht).trans ((h𝒢ℱ t ht).trans (ℱ.le (t + 1)))
  let 𝒦 : Filtration ℕ mΩ := clampFiltration mΩ n (𝒢seq t) (h𝒢seq_mono t ht) h𝒢seqΩ
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ if hk : k < n then
    gStoch t ⟨k, hk⟩ ω (iter t ω).x - g ⟨k, hk⟩ (iter t ω).x else 0
  let σ : ℕ → ℝ := fun _ ↦ σfv / Real.sqrt (Nfv : ℝ)
  have hσ_sq : ∀ k, (σ k) ^ 2 = σfv ^ 2 / (Nfv : ℝ) := fun _ ↦ by
    dsimp [σ]; rw [div_pow, Real.sq_sqrt hNfv_pos.le]
  have hξ_meas : ∀ k < n, StronglyMeasurable[𝒦 (k + 1)] (ξ k) := fun k hk ↦ by
    have hEq : ξ k = fun ω ↦ gStoch t ⟨k, hk⟩ ω (iter t ω).x - g ⟨k, hk⟩ (iter t ω).x := by
      ext ω; simp [ξ, hk]
    rw [hEq, clampFiltration_apply_succ_lt _ _ _ _ _ hk]
    have hx_k : Measurable[𝒢seq t ⟨k + 1, Nat.succ_lt_succ hk⟩] (fun ω ↦ (iter t ω).x) :=
      hx_t.mono (h𝒢seq0 t ht ▸ h𝒢seq_mono t ht (Fin.zero_le _)) le_rfl
    exact ((hgStoch_seq_meas t ht ⟨k, hk⟩).comp
      (measurable_id.prodMk hx_k)).stronglyMeasurable.sub
      ((continuous_of_isConvexSubgradOracle_bounded (hg ⟨k, hk⟩) (hg' ⟨k, hk⟩)).measurable.comp
        hx_k).stronglyMeasurable
  have hξ_cond : ∀ k < n, P[ξ k | 𝒦 k] =ᵐ[P] 0 := fun k hk ↦ by
    have hEq : ξ k = fun ω ↦ gStoch t ⟨k, hk⟩ ω (iter t ω).x - g ⟨k, hk⟩ (iter t ω).x := by
      ext ω; simp [ξ, hk]
    rw [hEq, clampFiltration_apply_lt _ _ _ _ _ hk]; exact hg_fv_cond t ht ⟨k, hk⟩
  have hξ_int : ∀ k < n, Integrable (fun ω ↦ Real.exp ((ξ k ω) ^ 2 / (σ k) ^ 2)) P :=
    fun k hk ↦ by simpa only [ξ, hk, dite_true, hσ_sq k] using hg_fv_int t ht ⟨k, hk⟩
  have hξ_sg : ∀ k < n, P[fun ω ↦ Real.exp ((ξ k ω) ^ 2 / (σ k) ^ 2) | 𝒦 k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1 := fun k hk ↦ by
    have hEq : (fun ω ↦ Real.exp ((ξ k ω) ^ 2 / (σ k) ^ 2)) =
        fun ω ↦ Real.exp ((gStoch t ⟨k, hk⟩ ω (iter t ω).x - g ⟨k, hk⟩ (iter t ω).x) ^ 2 /
          (σfv ^ 2 / (Nfv : ℝ))) := by ext ω; simp [ξ, hk, hσ_sq k]
    rw [hEq, clampFiltration_apply_lt _ _ _ _ _ hk]; exact hg_fv_sg t ht ⟨k, hk⟩
  have hconc := concentration_lemma_real (ℱ := 𝒦) hn hξ_meas hξ_cond
    (fun _ _ ↦ by dsimp [σ]; positivity) hξ_int hξ_sg hb
  refine (measureReal_mono fun ω hω ↦ ?_).trans hconc
  change (Real.sqrt 2 + Real.sqrt 2 * b) * Real.sqrt (∑ k ∈ Finset.range n, (σ k) ^ 2) ≤
    |∑ k ∈ Finset.range n, ξ k ω|
  have hsum_ξ : ∑ k ∈ Finset.range n, ξ k ω =
      (n : ℝ) * (gHat t ω - distAverage n g (iter t ω).x) := by
    have hfin : ∑ k ∈ Finset.range n, ξ k ω =
        ∑ i : Fin n, (gStoch t i ω (iter t ω).x - g i (iter t ω).x) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n then
        gStoch t ⟨k, hk⟩ ω (iter t ω).x - g ⟨k, hk⟩ (iter t ω).x else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hfin, Finset.sum_sub_distrib, show gHat t ω =
      (n : ℝ)⁻¹ * ∑ i : Fin n, gStoch t i ω (iter t ω).x from
      stochSafeEFGHat_apply n gStoch (fun s ω' ↦ (iter s ω').x) t ω, distAverage_apply]
    field_simp [hn_pos.ne']
  have hV : Real.sqrt (∑ k ∈ Finset.range n, (σ k) ^ 2) =
      (n : ℝ) * (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) := by
    have hsumσ : ∑ k ∈ Finset.range n, (σ k) ^ 2 = (n : ℝ) * (σfv ^ 2 / (Nfv : ℝ)) := by
      simp_rw [hσ_sq]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumσ, Real.sqrt_mul hn_pos.le, Real.sqrt_div (sq_nonneg σfv), Real.sqrt_sq hσfv.le,
      Real.sqrt_mul hn_pos.le]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrtN : 0 < Real.sqrt (Nfv : ℝ) := Real.sqrt_pos.mpr hNfv_pos
    field_simp [hrt.ne', hrtN.ne']; nlinarith
  rw [hV, hsum_ξ, abs_mul, abs_of_pos hn_pos]
  have hω' : (Real.sqrt 2 + Real.sqrt 2 * b) * (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) ≤
      |gHat t ω - distAverage n g (iter t ω).x| := hω
  exact le_of_eq (show (Real.sqrt 2 + Real.sqrt 2 * b) * ((n : ℝ) *
      (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ)))) = (n : ℝ) * ((Real.sqrt 2 + Real.sqrt 2 * b) *
      (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ)))) by ring) |>.trans
    (mul_le_mul_of_nonneg_left hω' hn_pos.le)

/-- Uniform high-probability constraint concentration over all $t < T$ via union bound on
`stochSafeEF_gHat_step_concentration` with $b = \sqrt{3 \log(T / \beta)}$. -/
theorem stochSafeEF_gHat_uniform_concentration {β : ℝ} (hT : 0 < T)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    let b := Real.sqrt (3 * Real.log ((T : ℝ) / β))
    P.real {ω | ∃ t < T, (Real.sqrt 2 + Real.sqrt 2 * b) *
        (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) < |gHat t ω - distAverage n g (iter t ω).x|} ≤ β ∧
      1 - β ≤ P.real {ω | ∀ t < T, |gHat t ω - distAverage n g (iter t ω).x| ≤
        (Real.sqrt 2 + Real.sqrt 2 * b) * (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ)))} := by
  intro iter gHat b
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) / β) :=
    Real.log_nonneg ((one_le_div hβ.1).mpr (hβ.2.le.trans hT_ge1))
  have hexp_b : Real.exp (-b ^ 2 / 3) = β / (T : ℝ) := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 3 * Real.log ((T : ℝ) / β)),
      show -(3 * Real.log ((T : ℝ) / β)) / 3 = -Real.log ((T : ℝ) / β) by ring,
      Real.exp_neg, Real.exp_log (div_pos hT_pos hβ.1), inv_div]
  have hbad : P.real {ω | ∃ t < T, (Real.sqrt 2 + Real.sqrt 2 * b) *
      (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) <
        |gHat t ω - distAverage n g (iter t ω).x|} ≤ β := by
    have hsub : {ω | ∃ t < T, (Real.sqrt 2 + Real.sqrt 2 * b) *
          (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) < |gHat t ω - distAverage n g (iter t ω).x|} ⊆
        ⋃ t ∈ Finset.range T, {ω | (Real.sqrt 2 + Real.sqrt 2 * b) *
          (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) ≤
            |gHat t ω - distAverage n g (iter t ω).x|} := by
      rintro ω ⟨t, ht, hgt⟩; exact Set.mem_biUnion (Finset.mem_range.mpr ht) hgt.le
    calc P.real {ω | ∃ t < T, (Real.sqrt 2 + Real.sqrt 2 * b) *
            (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) < |gHat t ω - distAverage n g (iter t ω).x|}
      _ ≤ P.real (⋃ t ∈ Finset.range T, {ω | (Real.sqrt 2 + Real.sqrt 2 * b) *
            (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) ≤
              |gHat t ω - distAverage n g (iter t ω).x|}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ t ∈ Finset.range T, P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * b) *
            (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) ≤
              |gHat t ω - distAverage n g (iter t ω).x|} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.range T, Real.exp (-b ^ 2 / 3) := Finset.sum_le_sum fun t ht ↦
          stochSafeEF_gHat_step_concentration hn hσfv hNfv hCi_meas hg hg' hℱ𝒢 h𝒢ℱ h𝒢seq0
            h𝒢seq_mono h𝒢seq_le hgStoch_seq_meas hfStoch_meas hgStochGrad_meas hg_fv_cond
            hg_fv_int hg_fv_sg (Real.sqrt_nonneg _) (Finset.mem_range.mp ht)
      _ = β := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hexp_b]; field_simp
  refine ⟨hbad,
    one_sub_le_measureReal_of_compl_le β ((measureReal_mono fun ω hω ↦ ?_).trans hbad)⟩
  change ¬ ∀ t < T, |gHat t ω - distAverage n g (iter t ω).x| ≤
    (Real.sqrt 2 + Real.sqrt 2 * b) * (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) at hω
  push Not at hω; exact hω

end Stage1Concentration

/-! ### 2. Deterministic threshold dichotomy and explicit algebraic bounds -/

section DeterministicDichotomy

/-- Deterministic threshold dichotomy and weighted ergodic rate for stochastic `Safe-EF`
parameterized by $\alpha \in (0, 1]$: when uniform constraint estimation error is at most
$(1 - \alpha) c$, the nonnegative cumulative bound satisfies
$0 \le B_{\mathrm{bound}} < \frac{T}{2} \gamma \alpha c$, and the weighted regret sum is at most
$B_{\mathrm{bound}}$, the feasible step set $\mathcal{B}$ is nonempty, satisfies the
cardinality/sign dichotomy, and yields both suboptimality and constraint bounds on
$\overline{x}_w^T$ (plus the same constraint bound on $\overline{x}^T$). -/
theorem stochSafeEF_dichotomy_and_rate_of_bounds {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {n T : ℕ} (hT : 0 < T) {γ c C1 α B_bound : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hC1 : 0 < C1)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hB_nn : 0 ≤ B_bound) {f g : Fin n → E → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i : Fin n, ConvexOn ℝ Set.univ (g i))
    {gHat : ℕ → Ω → ℝ} {x : ℕ → Ω → E} {xStar : E} (hxStar : xStar ∈ feasibleSet n g) (ω : Ω)
    (hconc : ∀ t < T, |gHat t ω - distAverage n g (x t ω)| ≤ (1 - α) * c)
    (hB_lt : B_bound < (T : ℝ) / 2 * γ * (α * c))
    (hreg : stochSafeEFWeightedRegret n T γ c C1 f g gHat x xStar ω ≤ B_bound) :
    let B := stochSafeEFFeasibleSteps c gHat T ω
    let w := stochSafeEFWeight C1 T
    B.Nonempty ∧
      ((T : ℝ) / 2 ≤ (#B : ℝ) ∨
        γ * ∑ t ∈ B, stochSafeEFNormWeight C1 T t *
          (distAverage n f (x t ω) - distAverage n f xStar) ≤ 0) ∧
      distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar ≤
        2 * B_bound / (γ * (T : ℝ)) ∧
      distAverage n g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤ (2 - α) * c ∧
      distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤ (2 - α) * c := by
  intro B w; set N := stochSafeEFInfeasibleSteps c gHat T ω
  rw [stochSafeEFWeightedRegret_def] at hreg
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hα_pos : 0 < α := hα.1
  have hxStar_le : distAverage n g xStar ≤ 0 := mem_feasibleSet_iff.mp hxStar
  have hN_lb : (#N : ℝ) * (γ * (α * c)) ≤ ∑ t ∈ N,
      γ * stochSafeEFNormWeight C1 T t * (distAverage n g (x t ω) - distAverage n g xStar) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨htT, hgt⟩ := mem_stochSafeEFInfeasibleSteps_iff.mp ht
    have hdiff : α * c ≤ distAverage n g (x t ω) - distAverage n g xStar := by
      linarith [(abs_le.mp (hconc t htT)).2]
    have hw_ge := mul_le_mul_of_nonneg_left (stochSafeEFNormWeight_mem_Icc hC1 htT).1 hγ.le
    have h1 := mul_le_mul hw_ge hdiff (mul_nonneg hα_pos.le hc.le)
      ((mul_nonneg hγ.le zero_le_one).trans hw_ge)
    linarith
  have hN_nn : 0 ≤ ∑ t ∈ N,
      γ * stochSafeEFNormWeight C1 T t * (distAverage n g (x t ω) - distAverage n g xStar) :=
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hγ.le (mul_nonneg hα_pos.le hc.le))).trans hN_lb
  have hcard_sum : (#B : ℝ) + (#N : ℝ) = (T : ℝ) := by
    exact_mod_cast card_stochSafeEFFeasibleSteps_add_card_infeasibleSteps c gHat T ω
  have hB_ne : B.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hB0 : (#B : ℝ) = 0 := by simp [hne]
    have hNT : (#N : ℝ) = (T : ℝ) := by linarith
    have hBsum0 : ∑ t ∈ B, γ * stochSafeEFNormWeight C1 T t *
        (distAverage n f (x t ω) - distAverage n f xStar) = 0 := by simp [hne]
    rw [hBsum0, add_zero] at hreg; rw [hNT] at hN_lb
    have hTγac : 0 < (T : ℝ) / 2 * γ * (α * c) := mul_pos (mul_pos (by positivity) hγ)
      (mul_pos hα_pos hc)
    nlinarith
  have hB_rew : ∑ t ∈ B, γ * stochSafeEFNormWeight C1 T t *
      (distAverage n f (x t ω) - distAverage n f xStar) =
      γ * ∑ t ∈ B, stochSafeEFNormWeight C1 T t *
        (distAverage n f (x t ω) - distAverage n f xStar) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdich : (T : ℝ) / 2 ≤ (#B : ℝ) ∨
      γ * ∑ t ∈ B, stochSafeEFNormWeight C1 T t *
        (distAverage n f (x t ω) - distAverage n f xStar) ≤ 0 := by
    by_cases hsign : γ * ∑ t ∈ B, stochSafeEFNormWeight C1 T t *
        (distAverage n f (x t ω) - distAverage n f xStar) ≤ 0
    · exact Or.inr hsign
    · left; push Not at hsign; by_contra hlt; push Not at hlt
      have hNge : (T : ℝ) / 2 ≤ (#N : ℝ) := by linarith
      have hγac : 0 < γ * (α * c) := mul_pos hγ (mul_pos hα_pos hc)
      nlinarith
  have hw_pos : ∀ t < T, 0 < w t := fun t ht ↦
    (by positivity : 0 < 1 / (2 * C1)).trans_le (stochSafeEFWeight_mem_Icc hC1 ht).1
  have hW_pos : 0 < ∑ t ∈ B, w t :=
    Finset.sum_pos (fun t ht ↦ hw_pos t (mem_stochSafeEFFeasibleSteps_iff.mp ht).1) hB_ne
  have hNW_eq : ∑ t ∈ B, stochSafeEFNormWeight C1 T t = 2 * C1 * ∑ t ∈ B, w t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ stochSafeEFNormWeight_def C1 T t
  have hNW_pos : 0 < ∑ t ∈ B, stochSafeEFNormWeight C1 T t := by rw [hNW_eq]; positivity
  have hf_jens : distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) -
      distAverage n f xStar ≤ (∑ t ∈ B, stochSafeEFNormWeight C1 T t)⁻¹ * ∑ t ∈ B,
        stochSafeEFNormWeight C1 T t * (distAverage n f (x t ω) - distAverage n f xStar) := by
    have hj := convexOn_apply_stochSafeEFWeightedAvgIter_le (x := x)
      (convexOn_distAverage convex_univ hf) hB_ne hw_pos
    have hnum : ∑ t ∈ B, stochSafeEFNormWeight C1 T t *
          (distAverage n f (x t ω) - distAverage n f xStar) =
        2 * C1 * (∑ t ∈ B, w t * distAverage n f (x t ω) -
          (∑ t ∈ B, w t) * distAverage n f xStar) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [stochSafeEFNormWeight_def]; dsimp [w]; ring
    have hscale : (∑ t ∈ B, w t)⁻¹ * ∑ t ∈ B, w t * distAverage n f (x t ω) -
          distAverage n f xStar = (∑ t ∈ B, stochSafeEFNormWeight C1 T t)⁻¹ * ∑ t ∈ B,
            stochSafeEFNormWeight C1 T t * (distAverage n f (x t ω) - distAverage n f xStar) := by
      rw [hNW_eq, hnum]; field_simp [hC1.ne', hW_pos.ne']
    linarith
  have hf_rate : distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) -
      distAverage n f xStar ≤ 2 * B_bound / (γ * (T : ℝ)) := by
    rcases hdich with hcard | hle0
    · have hNW_ge : (T : ℝ) / 2 ≤ ∑ t ∈ B, stochSafeEFNormWeight C1 T t := by
        calc (T : ℝ) / 2 ≤ (#B : ℝ) := hcard
          _ = ∑ _t ∈ B, (1 : ℝ) := by simp [Finset.sum_const]
          _ ≤ ∑ t ∈ B, stochSafeEFNormWeight C1 T t := Finset.sum_le_sum fun t ht ↦
              (stochSafeEFNormWeight_mem_Icc hC1 (mem_stochSafeEFFeasibleSteps_iff.mp ht).1).1
      have hS_le : ∑ t ∈ B, stochSafeEFNormWeight C1 T t *
          (distAverage n f (x t ω) - distAverage n f xStar) ≤ B_bound / γ := by
        rw [le_div_iff₀' hγ]; linarith
      have hinv : (∑ t ∈ B, stochSafeEFNormWeight C1 T t)⁻¹ ≤ 2 / (T : ℝ) := by
        rw [inv_le_comm₀ hNW_pos (by positivity)]; simpa [div_eq_mul_inv] using hNW_ge
      calc distAverage n f (stochSafeEFWeightedAvgIter c w gHat x T ω) - distAverage n f xStar
        _ ≤ (∑ t ∈ B, stochSafeEFNormWeight C1 T t)⁻¹ * (B_bound / γ) :=
            hf_jens.trans (mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hNW_pos.le))
        _ ≤ (2 / (T : ℝ)) * (B_bound / γ) :=
            mul_le_mul_of_nonneg_right hinv (div_nonneg hB_nn hγ.le)
        _ = 2 * B_bound / (γ * (T : ℝ)) := by ring
    · have hS0 : ∑ t ∈ B, stochSafeEFNormWeight C1 T t *
          (distAverage n f (x t ω) - distAverage n f xStar) ≤ 0 := by
        by_contra hpos; push Not at hpos; nlinarith
      exact hf_jens.trans
        ((mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hNW_pos.le) hS0).trans (by positivity))
  exact ⟨hB_ne, hdich, hf_rate,
    (distAverage_g_stochSafeEFWeightedAvgIter_le_add hg hB_ne hw_pos hconc).trans_eq (by ring),
    (distAverage_g_stochSafeEFAvgIter_le_add hg hB_ne hconc).trans_eq (by ring)⟩

/-- Sufficient batch-size condition ensuring the Stage-1 uniform concentration margin is at most
$(1 - 4/5) c = c / 5$. -/
theorem batchSize_imp_concentration_margin {n T Nfv : ℕ} (c : ℝ) {σfv β : ℝ} (hn : 0 < n)
    (hNfv : 0 < Nfv) (hc : 0 < c)
    (hbatch : 50 * (1 + Real.sqrt (3 * Real.log ((T : ℝ) / β))) ^ 2 * σfv ^ 2 /
      ((n : ℝ) * c ^ 2) ≤ (Nfv : ℝ)) :
    (Real.sqrt 2 + Real.sqrt 2 * Real.sqrt (3 * Real.log ((T : ℝ) / β))) *
      (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ))) ≤ (1 - (4 / 5 : ℝ)) * c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hNfv_pos : (0 : ℝ) < Nfv := Nat.cast_pos.mpr hNfv
  set b := Real.sqrt (3 * Real.log ((T : ℝ) / β))
  have hrhs_nn : 0 ≤ (1 - (4 / 5 : ℝ)) * c := by linarith
  have hsq_le : ((Real.sqrt 2 + Real.sqrt 2 * b) *
      (σfv / Real.sqrt ((n : ℝ) * (Nfv : ℝ)))) ^ 2 ≤ ((1 - (4 / 5 : ℝ)) * c) ^ 2 := by
    have h1 : (Real.sqrt 2 + Real.sqrt 2 * b) ^ 2 = 2 * (1 + b) ^ 2 := by
      have : Real.sqrt 2 + Real.sqrt 2 * b = Real.sqrt 2 * (1 + b) := by ring
      rw [this, mul_pow, Real.sq_sqrt zero_le_two]
    rw [mul_pow, h1, div_pow, Real.sq_sqrt (by positivity),
      show ((1 - (4 / 5 : ℝ)) * c) ^ 2 = c ^ 2 / 25 by ring]
    rw [div_le_iff₀ (by positivity)] at hbatch
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 25)]
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq_le hrhs_nn).2

/-- Explicit stepsize simplification bounding `stochSafeEFRegretBound` by
$48 R^2 \log(1 / \beta) + 39 R^2$. -/
theorem stochSafeEF_explicit_regret_le {E : Type*} [NormedAddCommGroup E] {n T : ℕ}
    (hn : 0 < n) (hT : 0 < T) {R M δ β : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x0 xStar : E} (hR : ‖x0 - xStar‖ ≤ R) :
    let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
    let C1 := stochSafeEFC1 n (R * Real.sqrt δ / M) M
    stochSafeEFRegretBound C1 β x0 xStar γ M δ T ≤
      48 * R ^ 2 * Real.log (1 / β) + 39 * R ^ 2 := by
  intro γ C1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ.1).mpr hβ.2.le)
  have hC1_eq : C1 = 48 * R ^ 2 * δ / (n : ℝ) := by
    dsimp only [C1]; rw [stochSafeEFC1_def, div_pow, mul_pow, Real.sq_sqrt hδ.le]
    field_simp [hM.ne', hn_pos.ne']
  have hγM2T : γ ^ 2 * M ^ 2 * (T : ℝ) = R ^ 2 * δ := by
    dsimp only [γ]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hT_pos.le]
    field_simp [hM.ne', hT_pos.ne']
  have hsqrt1δ : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hR_sq : ‖x0 - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  rw [stochSafeEFRegretBound_def, hC1_eq]
  have hterm3 : γ ^ 2 * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ) ≤ 38 * R ^ 2 := by
    calc γ ^ 2 * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ)
      _ = (γ ^ 2 * M ^ 2 * (T : ℝ)) * (26 + 12 * Real.sqrt (1 - δ) / δ) := by ring
      _ = 26 * R ^ 2 * δ + 12 * R ^ 2 * Real.sqrt (1 - δ) := by
          rw [hγM2T]; field_simp [hδ.ne']
      _ ≤ 26 * R ^ 2 * 1 + 12 * R ^ 2 * 1 := by nlinarith [sq_nonneg R]
      _ = 38 * R ^ 2 := by ring
  have hdn : δ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hδ_le.trans hn_ge1)
  have hterm1 : 48 * R ^ 2 * δ / (n : ℝ) * Real.log (1 / β) ≤ 48 * R ^ 2 * Real.log (1 / β) := by
    calc 48 * R ^ 2 * δ / (n : ℝ) * Real.log (1 / β)
      _ = (δ / (n : ℝ)) * (48 * R ^ 2 * Real.log (1 / β)) := by ring
      _ ≤ 1 * (48 * R ^ 2 * Real.log (1 / β)) := mul_le_mul_of_nonneg_right hdn (by positivity)
      _ = 48 * R ^ 2 * Real.log (1 / β) := one_mul _
  linarith

/-- Explicit stepsize simplification for the sharp $(96 / n \log(1 / \beta) + 78)$ objective
suboptimality coefficient. -/
theorem stochSafeEF_explicit_sharp_le {E : Type*} [NormedAddCommGroup E] {n T : ℕ}
    (hn : 0 < n) (hT : 0 < T) {R M δ β : ℝ} (hR_pos : 0 < R) (hM : 0 < M) (hδ : 0 < δ)
    (hδ_le : δ ≤ 1) (hlog_nn : 0 ≤ Real.log (1 / β)) {x0 xStar : E} (hR : ‖x0 - xStar‖ ≤ R) :
    let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
    let C1 := stochSafeEFC1 n (R * Real.sqrt δ / M) M
    (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) +
        2 * γ * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * ((96 / (n : ℝ)) * Real.log (1 / β) + 78) := by
  intro γ C1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC1_eq : C1 = 48 * R ^ 2 * δ / (n : ℝ) := by
    dsimp only [C1]; rw [stochSafeEFC1_def, div_pow, mul_pow, Real.sq_sqrt hδ.le]
    field_simp [hM.ne', hn_pos.ne']
  have hγT : γ * (T : ℝ) = R * Real.sqrt (δ * (T : ℝ)) / M := by
    dsimp only [γ]; rw [Real.sqrt_mul hδ.le]
    have hrtT := Real.mul_self_sqrt hT_pos.le
    field_simp [hM.ne', (Real.sqrt_pos.mpr hT_pos).ne']; nlinarith
  have hsqrt1δ : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hR_sq : ‖x0 - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have h1 : (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * ((96 / (n : ℝ)) * Real.log (1 / β) + 2) := by
    have hδ_log : 2 * (48 * R ^ 2 * δ / (n : ℝ)) * Real.log (1 / β) ≤
        R ^ 2 * ((96 / (n : ℝ)) * Real.log (1 / β)) := by
      have heq : 2 * (48 * R ^ 2 * δ / (n : ℝ)) * Real.log (1 / β) =
          δ * (R ^ 2 * ((96 / (n : ℝ)) * Real.log (1 / β))) := by ring
      rw [heq]; exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_eq (one_mul _)
    have hnum : 2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2 ≤
        R ^ 2 * ((96 / (n : ℝ)) * Real.log (1 / β) + 2) := by rw [hC1_eq]; linarith
    rw [hγT]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
    field_simp [hM.ne', hR_pos.ne', (Real.sqrt_pos.mpr (mul_pos hδ hT_pos)).ne']
  have h2 : 2 * γ * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * 76 := by
    have heq : 2 * γ * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) =
        (M * R / Real.sqrt (δ * (T : ℝ))) * (52 * δ + 24 * Real.sqrt (1 - δ)) := by
      dsimp only [γ]; rw [Real.sqrt_mul hδ.le]
      have hrtδ := Real.mul_self_sqrt hδ.le
      field_simp [hM.ne', hδ.ne', (Real.sqrt_pos.mpr hδ).ne', (Real.sqrt_pos.mpr hT_pos).ne']
      nlinarith
    have h52 : 52 * δ + 24 * Real.sqrt (1 - δ) ≤ 76 := by linarith
    rw [heq]; exact mul_le_mul_of_nonneg_left h52 (by positivity)
  linarith

/-- Tight $k = 24$ explicit stepsize simplification bounding `stochSafeEFRegretBoundOf 24` by
$24 R^2 \log(1 / \beta) + 27 R^2$. -/
theorem stochSafeEF_explicit_regret_le_tight {E : Type*} [NormedAddCommGroup E] {n T : ℕ}
    (hn : 0 < n) (hT : 0 < T) {R M δ β : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x0 xStar : E} (hR : ‖x0 - xStar‖ ≤ R) :
    let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
    let C1 := stochSafeEFC1Of 24 n (R * Real.sqrt δ / M) M
    stochSafeEFRegretBoundOf 24 C1 β x0 xStar γ M δ T ≤
      24 * R ^ 2 * Real.log (1 / β) + 27 * R ^ 2 := by
  intro γ C1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ.1).mpr hβ.2.le)
  have hC1_eq : C1 = 24 * R ^ 2 * δ / (n : ℝ) := by
    dsimp only [C1]; rw [stochSafeEFC1Of_def, div_pow, mul_pow, Real.sq_sqrt hδ.le]
    field_simp [hM.ne', hn_pos.ne']
  have hγM2T : γ ^ 2 * M ^ 2 * (T : ℝ) = R ^ 2 * δ := by
    dsimp only [γ]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hT_pos.le]
    field_simp [hM.ne', hT_pos.ne']
  have hsqrt1δ : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hR_sq : ‖x0 - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  rw [stochSafeEFRegretBoundOf_def, hC1_eq]
  have hterm3 : γ ^ 2 * M ^ 2 * ((24 : ℝ) / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ) ≤
      26 * R ^ 2 := by
    calc γ ^ 2 * M ^ 2 * ((24 : ℝ) / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ)
      _ = (γ ^ 2 * M ^ 2 * (T : ℝ)) * (14 + 12 * Real.sqrt (1 - δ) / δ) := by ring
      _ = 14 * R ^ 2 * δ + 12 * R ^ 2 * Real.sqrt (1 - δ) := by
          rw [hγM2T]; field_simp [hδ.ne']
      _ ≤ 14 * R ^ 2 * 1 + 12 * R ^ 2 * 1 := by nlinarith [sq_nonneg R]
      _ = 26 * R ^ 2 := by ring
  have hdn : δ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hδ_le.trans hn_ge1)
  have hterm1 : 24 * R ^ 2 * δ / (n : ℝ) * Real.log (1 / β) ≤ 24 * R ^ 2 * Real.log (1 / β) := by
    calc 24 * R ^ 2 * δ / (n : ℝ) * Real.log (1 / β)
      _ = (δ / (n : ℝ)) * (24 * R ^ 2 * Real.log (1 / β)) := by ring
      _ ≤ 1 * (24 * R ^ 2 * Real.log (1 / β)) := mul_le_mul_of_nonneg_right hdn (by positivity)
      _ = 24 * R ^ 2 * Real.log (1 / β) := one_mul _
  linarith

/-- Tight $k = 24$ explicit stepsize simplification for the $(48 / n \log(1 / \beta) + 54)$
(and hence unconditional $48 \log(1 / \beta) + 128$ for all $n \ge 1$) objective coefficient. -/
theorem stochSafeEF_explicit_sharp_le_tight {E : Type*} [NormedAddCommGroup E] {n T : ℕ}
    (hn : 0 < n) (hT : 0 < T) {R M δ β : ℝ} (hR_pos : 0 < R) (hM : 0 < M) (hδ : 0 < δ)
    (hδ_le : δ ≤ 1) (hlog_nn : 0 ≤ Real.log (1 / β)) {x0 xStar : E} (hR : ‖x0 - xStar‖ ≤ R) :
    let γ := R * Real.sqrt δ / (M * Real.sqrt (T : ℝ))
    let C1 := stochSafeEFC1Of 24 n (R * Real.sqrt δ / M) M
    (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) +
        2 * γ * M ^ 2 * ((24 : ℝ) / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * ((48 / (n : ℝ)) * Real.log (1 / β) + 54) := by
  intro γ C1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC1_eq : C1 = 24 * R ^ 2 * δ / (n : ℝ) := by
    dsimp only [C1]; rw [stochSafeEFC1Of_def, div_pow, mul_pow, Real.sq_sqrt hδ.le]
    field_simp [hM.ne', hn_pos.ne']
  have hγT : γ * (T : ℝ) = R * Real.sqrt (δ * (T : ℝ)) / M := by
    dsimp only [γ]; rw [Real.sqrt_mul hδ.le]
    have hrtT := Real.mul_self_sqrt hT_pos.le
    field_simp [hM.ne', (Real.sqrt_pos.mpr hT_pos).ne']; nlinarith
  have hsqrt1δ : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hR_sq : ‖x0 - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have h1 : (2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2) / (γ * (T : ℝ)) ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * ((48 / (n : ℝ)) * Real.log (1 / β) + 2) := by
    have hδ_log : 2 * (24 * R ^ 2 * δ / (n : ℝ)) * Real.log (1 / β) ≤
        R ^ 2 * ((48 / (n : ℝ)) * Real.log (1 / β)) := by
      have heq : 2 * (24 * R ^ 2 * δ / (n : ℝ)) * Real.log (1 / β) =
          δ * (R ^ 2 * ((48 / (n : ℝ)) * Real.log (1 / β))) := by ring
      rw [heq]; exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_eq (one_mul _)
    have hnum : 2 * C1 * Real.log (1 / β) + 2 * ‖x0 - xStar‖ ^ 2 ≤
        R ^ 2 * ((48 / (n : ℝ)) * Real.log (1 / β) + 2) := by rw [hC1_eq]; linarith
    rw [hγT]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
    field_simp [hM.ne', hR_pos.ne', (Real.sqrt_pos.mpr (mul_pos hδ hT_pos)).ne']
  have h2 : 2 * γ * M ^ 2 * ((24 : ℝ) / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) ≤
      (M * R / Real.sqrt (δ * (T : ℝ))) * 52 := by
    have heq : 2 * γ * M ^ 2 * ((24 : ℝ) / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) =
        (M * R / Real.sqrt (δ * (T : ℝ))) * (28 * δ + 24 * Real.sqrt (1 - δ)) := by
      dsimp only [γ]; rw [Real.sqrt_mul hδ.le]
      have hrtδ := Real.mul_self_sqrt hδ.le
      field_simp [hM.ne', hδ.ne', (Real.sqrt_pos.mpr hδ).ne', (Real.sqrt_pos.mpr hT_pos).ne']
      nlinarith
    have h28 : 28 * δ + 24 * Real.sqrt (1 - δ) ≤ 52 := by linarith
    rw [heq]; exact mul_le_mul_of_nonneg_left h28 (by positivity)
  linarith

end DeterministicDichotomy

end Papers.arxiv_2505_06053
