module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520 (v5), https://arxiv.org/abs/2501.17520v5. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.ConditionalSampling
public import Papers.arxiv_2501_17520.EfficiencyPlugInConditions
public import Papers.arxiv_2501_17520.EfficiencyPlugInRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Cross-Fitted Plug-In Asymptotic Linearity and Pathwise Efficiency (`arXiv:2501.17520`)

Cross-fitted plug-in asymptotic linearity (`tendsto_prob_sqrt_empiricalLoss_sub_influence`),
conditional tail-to-probability-convergence transfer (`tendsto_prob_zero_of_cond_tail`),
product-measure Chebyshev bounds (`meas_ge_avg_pi_le_div`), and pathwise efficiency
(`hasDerivWithinAt_totalSobolIndex_submodel`) for Section 4.1 (`\label{th:asymp_eff}`,
lines 502–520) and Appendix E (`\label{sect:proofTheo}`, lines 1186–1255) of `arXiv:2501.17520v5`.
Re-exports `EfficiencyPlugInConditions` and `EfficiencyPlugInRegularity`.

## Main declarations

- **Tail and empirical-average concentration**: `measureReal_le_add_of_subset`,
  `sqrt_mul_sq_eq_quarter_pow_sq`, `meas_ge_le_ofReal_integral_sq_div`, `meas_ge_avg_pi_le_div`,
  `tendsto_prob_zero_of_cond_tail`.
- **Asymptotic linearity and pathwise efficiency**:
  `tendsto_prob_sqrt_empiricalLoss_sub_influence`, `hasDerivWithinAt_totalSobolIndex_submodel`.
-/

public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Cross-fitted plug-in asymptotic linearity and pathwise efficiency -/

section CrossFittedPlugIn
private lemma integral_comp_measurePreserving_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg), hf.map_eq]
/-- Subadditivity of `Measure.real` across a set inclusion `s ⊆ a ∪ b`. -/
theorem measureReal_le_add_of_subset {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {s a b : Set Ω} (h : s ⊆ a ∪ b) : P.real s ≤ P.real a + P.real b :=
  (measureReal_mono h).trans (measureReal_union_le a b)
/-- Algebraic identity `√n * d ^ 2 = (n ^ (1 / 4) * d) ^ 2` for `n : ℕ` and `d : ℝ`. -/
theorem sqrt_mul_sq_eq_quarter_pow_sq {n : ℕ} (d : ℝ) :
    √(n : ℝ) * d ^ 2 = (((n : ℝ) ^ (1 / 4 : ℝ)) * d) ^ 2 := by
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
/-- Second-moment Markov bound `μ {v | ε ≤ |r v|} ≤ ENNReal.ofReal ((∫ v, r v ^ 2 ∂μ) / ε ^ 2)`.
-/
theorem meas_ge_le_ofReal_integral_sq_div {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {r : Γ → ℝ} (hr : Measurable r) (hInt : Integrable (fun v ↦ r v ^ 2) μ) {ε : ℝ}
    (hε : 0 < ε) : μ {v | ε ≤ |r v|} ≤ ENNReal.ofReal ((∫ v, r v ^ 2 ∂μ) / ε ^ 2) := by
  have hSub : {v | ε ≤ |r v|} ⊆ {v | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (r v ^ 2)} :=
    fun v hv ↦ ENNReal.ofReal_le_ofReal <| (sq_abs (r v)).symm ▸ pow_le_pow_left₀ hε.le hv 2
  have hMark := mul_meas_ge_le_lintegral₀ (μ := μ) (hr.pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (ε ^ 2))
  rw [(ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ ↦ sq_nonneg _)).symm] at hMark
  have h1 : μ {v | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (r v ^ 2)} ≤
      ENNReal.ofReal (∫ v, r v ^ 2 ∂μ) / ENNReal.ofReal (ε ^ 2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))))
      (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hMark)
  exact (measure_mono hSub).trans
    (h1.trans_eq (by rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]))
/-- Chebyshev tail bound for empirical averages of mean-zero `L²(P₀)` draws on `Measure.pi`. -/
theorem meas_ge_avg_pi_le_div {Γ : Type*} [MeasurableSpace Γ] {P₀ : Measure Γ}
    [IsProbabilityMeasure P₀] {n : ℕ} (hn : 1 ≤ n) {g : Γ → ℝ} (hg : MemLp g 2 P₀)
    (hMean : ∫ z, g z ∂P₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ P₀) {v | ε ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, g (v i)|} ≤
      ENNReal.ofReal ((∫ z, g z ^ 2 ∂P₀) / ((n : ℝ) * ε ^ 2)) := by
  let ν : Measure (Fin n → Γ) := Measure.pi fun _ : Fin n ↦ P₀
  let g' := hg.aestronglyMeasurable.mk g
  have hg'M : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'ae : g =ᵐ[P₀] g' := hg.aestronglyMeasurable.ae_eq_mk
  let r : (Fin n → Γ) → ℝ := fun v ↦ (1 / (n : ℝ)) * ∑ i : Fin n, g' (v i)
  have hrM : Measurable r := by fun_prop
  have hae : ∀ᵐ v ∂ν, (1 / (n : ℝ)) * ∑ i : Fin n, g (v i) = r v :=
    (ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P₀) i
      ).quasiMeasurePreserving.ae hg'ae).mono fun v hv ↦ by
      simp only [r, Finset.sum_congr rfl fun i _ ↦ hv i]
  have hX2 (i : Fin n) : MemLp (fun v : Fin n → Γ ↦ g' (v i)) 2 ν :=
    (hg.ae_eq hg'ae).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P₀) i)
  have hPair (i j : Fin n) : Integrable (fun v : Fin n → Γ ↦ g' (v i) * g' (v j)) ν :=
    (hX2 i).integrable_mul (hX2 j)
  have hSumExp : (fun v ↦ r v ^ 2) = fun v ↦
      (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g' (v i) * g' (v j) := by
    ext v; dsimp [r]; rw [mul_pow, sq (∑ _ : Fin n, _), Finset.sum_mul_sum]
  have hrSqInt : Integrable (fun v ↦ r v ^ 2) ν := hSumExp ▸
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hPair i j).const_mul _
  have hEntry (i j : Fin n) : (∫ v : Fin n → Γ, g' (v i) * g' (v j) ∂ν) =
      if i = j then ∫ z, g z ^ 2 ∂P₀ else 0 := by
    split_ifs with hij
    · subst hij; simp_rw [← sq]
      exact (integral_comp_measurePreserving_real (g := fun z ↦ g' z ^ 2)
        (measurePreserving_eval (fun _ : Fin n ↦ P₀) i)
        (hg'M.pow_const 2).aestronglyMeasurable).trans
        (integral_congr_ae (hg'ae.symm.mono fun _ h ↦ by dsimp; rw [h]))
    · have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ P₀) (X := fun _ ↦ g')
        fun _ ↦ hg'M.aemeasurable).indepFun hij
      rw [hind.integral_fun_mul_eq_mul_integral
          (hg'M.comp (measurable_pi_apply i)).aestronglyMeasurable
          (hg'M.comp (measurable_pi_apply j)).aestronglyMeasurable,
        integral_comp_measurePreserving_real (measurePreserving_eval _ i)
          hg'M.aestronglyMeasurable, ← integral_congr_ae hg'ae, hMean, zero_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hIntEq : ∫ v, r v ^ 2 ∂ν = (∫ z, g z ^ 2 ∂P₀) / (n : ℝ) := by
    rw [hSumExp, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hPair i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hPair _ j, hEntry]; simp; field_simp [hn0]
  have hEq : ({v : Fin n → Γ | ε ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, g (v i)|} : Set _) =ᵐ[ν]
      {v : Fin n → Γ | ε ≤ |r v|} := hae.mono fun v hv ↦ by simp only [Set.mem_ofPred_eq]; rw [hv]
  rw [measure_congr hEq]
  exact (meas_ge_le_ofReal_integral_sq_div hrM hrSqInt hε).trans_eq (by rw [hIntEq, div_div])
/-- Convergence in probability to zero of `R n (θHat n ω) (V n ω)` via conditional Markov tails.
-/
theorem tendsto_prob_zero_of_cond_tail {Ω Θ Γ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (Γ n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (ν : ∀ n, Measure (Γ n)) [∀ n, IsProbabilityMeasure (ν n)]
    {θHat : ∀ n, Ω n → Θ n} {V : ∀ n, Ω n → Γ n} {R : ∀ n, Θ n → Γ n → ℝ}
    {bound : ∀ n, Θ n → ℝ} (hθ : ∀ n, Measurable (θHat n)) (hV : ∀ n, Measurable (V n))
    (hVLaw : ∀ n, (P n).map (V n) = ν n) (hIndep : ∀ n, IndepFun (θHat n) (V n) (P n))
    (hRMeas : ∀ n, Measurable (fun q : Θ n × Γ n ↦ R n q.1 q.2))
    (hbMeas : ∀ n, Measurable (bound n)) (hTail : ∀ᶠ n in atTop, ∀ ω, ∀ ε > 0,
      (ν n) {v | ε ≤ |R n (θHat n ω) v|} ≤ ENNReal.ofReal (bound n (θHat n ω) / ε ^ 2))
    (hbTendsto : ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ bound n (θHat n ω)}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |R n (θHat n ω) (V n ω)|}) atTop (𝓝 0) := by
  intro ε hε; rw [Metric.tendsto_atTop]; intro δ hδ
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let η : ℝ := (δ / 2) * ε ^ 2; have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hTail.and ((hbTendsto η hη).eventually (gt_mem_nhds (half_pos hδ))))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hnTail, hnBad⟩ := hN n hn
  let G : Set (Θ n × Γ n) := {q | bound n q.1 < η ∧ ε ≤ |R n q.1 q.2|}
  have hGMeas : MeasurableSet G := (measurableSet_lt ((hbMeas n).comp measurable_fst)
    measurable_const).inter
      (measurableSet_le measurable_const (continuous_abs.measurable.comp (hRMeas n)))
  have hSub := measureReal_le_add_of_subset (P n) (s := {ω | ε ≤ |R n (θHat n ω) (V n ω)|})
    (a := {ω | η ≤ bound n (θHat n ω)}) (b := (fun ω ↦ (θHat n ω, V n ω)) ⁻¹' G) fun ω hω ↦
    by by_cases hb : η ≤ bound n (θHat n ω) <;> [exact Or.inl hb; exact Or.inr ⟨not_le.mp hb, hω⟩]
  have hMap : (P n).map (fun ω ↦ (θHat n ω, V n ω)) = ((P n).map (θHat n)).prod (ν n) := by
    have h := (hIndep n).map_prod_eq_prod_map_map (hθ n).aemeasurable (hV n).aemeasurable
    rwa [hVLaw n] at h
  have hGoodMeas : (P n) ((fun ω ↦ (θHat n ω, V n ω)) ⁻¹' G) ≤ ENNReal.ofReal (η / ε ^ 2) := by
    rw [← Measure.map_apply ((hθ n).prodMk (hV n)) hGMeas, hMap, Measure.prod_apply hGMeas,
      lintegral_map (measurable_measure_prodMk_left hGMeas) (hθ n)]
    refine (lintegral_mono (f := fun ω ↦ (ν n) (Prod.mk (θHat n ω) ⁻¹' G))
      (g := fun _ ↦ ENNReal.ofReal (η / ε ^ 2)) fun ω ↦ ?_).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
    dsimp only; by_cases hb : η ≤ bound n (θHat n ω)
    · have hem : Prod.mk (θHat n ω) ⁻¹' G = ∅ :=
        Set.eq_empty_of_forall_notMem fun v hv ↦ not_lt_of_ge hb hv.1
      rw [hem, measure_empty]; exact zero_le
    · exact (measure_mono (fun v (hv : v ∈ Prod.mk (θHat n ω) ⁻¹' G) ↦ hv.2) |>.trans
        (hnTail ω ε hε)).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (not_le.mp hb).le (sq_nonneg ε)))
  have hGoodReal : (P n).real ((fun ω ↦ (θHat n ω, V n ω)) ⁻¹' G) ≤ δ / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hGoodMeas).trans_eq
      ((ENNReal.toReal_ofReal (by positivity)).trans (by dsimp [η]; field_simp [hε.ne']))
  linarith
/-- Cross-fitted plug-in asymptotic linearity of the empirical loss with `lossGateauxDeriv`. -/
theorem tendsto_prob_sqrt_empiricalLoss_sub_influence {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω Θ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {ℓ : ℝ → ℝ → ℝ} {F : Set (α → ℝ)} {P₀ : Measure (α × ℝ)} [IsProbabilityMeasure P₀]
    (normF : (α → ℝ) → ℝ) (hNormNonneg : ∀ g, 0 ≤ normF g)
    {θHat : ∀ n, Ω n → Θ n} {fParam : ∀ n, Θ n → α → ℝ} {f₀ : α → ℝ}
    {Z : ∀ n, Fin n → Ω n → α × ℝ} (hfF : ∀ n θ, fParam n θ ∈ F)
    (hInt₀ : Integrable (fun z ↦ ℓ (f₀ z.1) z.2) P₀)
    (hMeas₀ : Measurable (fun z : α × ℝ ↦ ℓ (f₀ z.1) z.2))
    (hIntParam : ∀ n θ, Integrable (fun z ↦ ℓ (fParam n θ z.1) z.2) P₀)
    (hMeasLoss : ∀ n, Measurable (fun q : Θ n × (α × ℝ) ↦ ℓ (fParam n q.1 q.2.1) q.2.2))
    (hθ : ∀ n, Measurable (θHat n)) (hZMeas : ∀ n i, Measurable (Z n i))
    (hZLaw : ∀ n i, HasLaw (Z n i) P₀ (P n)) (hZIndep : ∀ n, iIndepFun (Z n) (P n))
    (hCross : ∀ n, IndepFun (θHat n) (fun ω i ↦ Z n i ω) (P n))
    (hA1 : HasSecondOrderLossOptimality ℓ F P₀ normF f₀)
    (hB1 : HasQuarterRootRate P normF (fun n ω ↦ fParam n (θHat n ω)) f₀)
    (hB2 : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ fParam n (θHat n ω)) f₀) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) * |(1 / (n : ℝ)) * ∑ i : Fin n,
      ℓ (fParam n (θHat n ω) (Z n i ω).1) (Z n i ω).2 - expectedLoss ℓ f₀ P₀ -
      (1 / (n : ℝ)) * ∑ i : Fin n, lossGateauxDeriv ℓ f₀ P₀ (Z n i ω)|}) atTop (𝓝 0) := by
  let X : ∀ n, Ω n → ℝ := fun n ω ↦ √(n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n,
    ℓ (fParam n (θHat n ω) (Z n i ω).1) (Z n i ω).2 - expectedLoss ℓ f₀ P₀ -
    (1 / (n : ℝ)) * ∑ i : Fin n, lossGateauxDeriv ℓ f₀ P₀ (Z n i ω))
  have hLe : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤
      √(n : ℝ) * |expectedLoss ℓ (fParam n (θHat n ω)) P₀ - expectedLoss ℓ f₀ P₀| +
      √(n : ℝ) * |(1 / (n : ℝ)) * ∑ i : Fin n,
        lossInfluenceDiff ℓ (fParam n (θHat n ω)) f₀ P₀ (Z n i ω)| := by
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hpt i : ℓ (fParam n (θHat n ω) (Z n i ω).1) (Z n i ω).2 -
        lossGateauxDeriv ℓ f₀ P₀ (Z n i ω) = expectedLoss ℓ (fParam n (θHat n ω)) P₀ +
          lossInfluenceDiff ℓ (fParam n (θHat n ω)) f₀ P₀ (Z n i ω) := by
      rw [lossInfluenceDiff_def, lossGateauxDeriv_eq _ _ _ (Z n i ω) (hIntParam n (θHat n ω))]; ring
    have hAlg : (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (fParam n (θHat n ω) (Z n i ω).1) (Z n i ω).2 -
        expectedLoss ℓ f₀ P₀ - (1 / (n : ℝ)) * ∑ i : Fin n, lossGateauxDeriv ℓ f₀ P₀ (Z n i ω) =
        (expectedLoss ℓ (fParam n (θHat n ω)) P₀ - expectedLoss ℓ f₀ P₀) + (1 / (n : ℝ)) *
          ∑ i : Fin n, lossInfluenceDiff ℓ (fParam n (θHat n ω)) f₀ P₀ (Z n i ω) := by
      rw [sub_right_comm, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]; field_simp [hn0]; ring
    rw [show X n ω = √(n : ℝ) * ((expectedLoss ℓ (fParam n (θHat n ω)) P₀ - expectedLoss ℓ f₀ P₀) +
        (1 / (n : ℝ)) * ∑ i : Fin n, lossInfluenceDiff ℓ (fParam n (θHat n ω)) f₀ P₀ (Z n i ω))
      by dsimp [X]; rw [hAlg], abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg n)
  have hA : ∀ r > 0, Tendsto (fun n ↦ (P n).real {ω | r ≤ √(n : ℝ) *
      |expectedLoss ℓ (fParam n (θHat n ω)) P₀ - expectedLoss ℓ f₀ P₀|}) atTop (𝓝 0) := by
    intro r hr; obtain ⟨C, hC, δ, hδ, hOpt⟩ := hA1
    let η : ℝ := min δ √(r / C); have hη : 0 < η := lt_min hδ (Real.sqrt_pos.mpr (div_pos hr hC))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB1 η hη)
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ?_)
    let d : ℝ := normF (fun x ↦ fParam n (θHat n ω) x - f₀ x)
    have hd0 : 0 ≤ d := hNormNonneg _
    change r ≤ _ at hω; change η ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) * d
    by_cases hd : δ ≤ d
    · exact (min_le_left _ _).trans (hd.trans (le_mul_of_one_le_left hd0
        (Real.one_le_rpow (by exact_mod_cast hn) (by positivity))))
    · have hle := mul_le_mul_of_nonneg_left (hOpt _ (hfF n (θHat n ω)) (not_le.mp hd))
        (Real.sqrt_nonneg n)
      have hsq : r / C ≤ (((n : ℝ) ^ (1 / 4 : ℝ)) * d) ^ 2 :=
        by rw [← sqrt_mul_sq_eq_quarter_pow_sq, div_le_iff₀ hC]; linarith [hω, hle]
      exact (min_le_right _ _).trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hd0)))
  have hB : ∀ r > 0, Tendsto (fun n ↦ (P n).real {ω | r ≤ √(n : ℝ) * |(1 / (n : ℝ)) *
      ∑ i : Fin n, lossInfluenceDiff ℓ (fParam n (θHat n ω)) f₀ P₀ (Z n i ω)|}) atTop (𝓝 0) := by
    intro r hr
    let φ (n : ℕ) (θ : Θ n) (z : α × ℝ) : ℝ :=
      (ℓ (fParam n θ z.1) z.2 - ∫ w, ℓ (fParam n θ w.1) w.2 ∂P₀) -
        (ℓ (f₀ z.1) z.2 - expectedLoss ℓ f₀ P₀)
    have hφDiff (n : ℕ) (θ : Θ n) (z : α × ℝ) :
        lossInfluenceDiff ℓ (fParam n θ) f₀ P₀ z = φ n θ z := by
      rw [lossInfluenceDiff_def, lossGateauxDeriv_eq _ _ _ z (hIntParam n θ),
        lossGateauxDeriv_eq _ _ _ z hInt₀, expectedLoss_def]
    have hφMeas (n : ℕ) : Measurable (fun q : Θ n × (α × ℝ) ↦ φ n q.1 q.2) :=
      ((hMeasLoss n).sub ((hMeasLoss n).stronglyMeasurable.integral_prod_right'
        |>.measurable.comp measurable_fst)).sub ((hMeas₀.comp measurable_snd).sub measurable_const)
    have hφMean n ω : ∫ z, φ n (θHat n ω) z ∂P₀ = 0 := by
      have hgd f (hf : Integrable (fun z ↦ ℓ (f z.1) z.2) P₀) :
          Integrable (lossGateauxDeriv ℓ f P₀) P₀ ∧ ∫ z, lossGateauxDeriv ℓ f P₀ z ∂P₀ = 0 :=
        ⟨(hf.sub (integrable_const _)).congr (.of_forall fun z ↦
            (lossGateauxDeriv_eq _ _ _ z hf).symm),
          by rw [show lossGateauxDeriv ℓ f P₀ = fun z ↦ ℓ (f z.1) z.2 - expectedLoss ℓ f P₀ from
              funext fun z ↦ lossGateauxDeriv_eq _ _ _ z hf,
            integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul,
            expectedLoss_def, sub_self]⟩
      have h1 := hgd (fParam n (θHat n ω)) (hIntParam n (θHat n ω)); have h2 := hgd f₀ hInt₀
      simp_rw [← hφDiff]
      rw [show lossInfluenceDiff ℓ (fParam n (θHat n ω)) f₀ P₀ = fun z ↦
          lossGateauxDeriv ℓ (fParam n (θHat n ω)) P₀ z - lossGateauxDeriv ℓ f₀ P₀ z from rfl,
        integral_sub h1.1 h2.1, h1.2, h2.2, sub_zero]
    have hRMeas (n : ℕ) : Measurable (fun q : Θ n × (Fin n → α × ℝ) ↦
        √(n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, φ n q.1 (q.2 i))) :=
      measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (hφMeas n).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
    have hbMeas (n : ℕ) : Measurable (fun θ : Θ n ↦ ∫ z, φ n θ z ^ 2 ∂P₀) :=
      ((hφMeas n).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    have hTail : ∀ᶠ n in atTop, ∀ ω, ∀ r' > 0, (Measure.pi fun _ : Fin n ↦ P₀)
        {v | r' ≤ |√(n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, φ n (θHat n ω) (v i))|} ≤
        ENNReal.ofReal ((∫ z, φ n (θHat n ω) z ^ 2 ∂P₀) / r' ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with n hn ω r' hr'
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hsr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      rw [show {v : Fin n → α × ℝ |
            r' ≤ |√(n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, φ n (θHat n ω) (v i))|} =
          {v | r' / √(n : ℝ) ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, φ n (θHat n ω) (v i)|} by
        ext v; simp only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg hsr.le, div_le_iff₀' hsr]]
      refine (meas_ge_avg_pi_le_div hn (MemLp.ae_eq (.of_forall (hφDiff n (θHat n ω))) (hB2.1 n ω))
        (hφMean n ω) (div_pos hr' hsr)).trans_eq (congrArg ENNReal.ofReal ?_)
      rw [div_pow, Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
    have hVLaw (n : ℕ) : (P n).map (fun ω i ↦ Z n i ω) = Measure.pi fun _ : Fin n ↦ P₀ :=
      (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZMeas n i).aemeasurable).mp (hZIndep n) |>.trans
        (congrArg Measure.pi (funext fun i ↦ (hZLaw n i).map_eq))
    refine (tendsto_prob_zero_of_cond_tail (Θ := Θ) (Γ := fun n ↦ Fin n → α × ℝ) P
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P₀) (θHat := θHat) (V := fun n ω i ↦ Z n i ω)
      (R := fun n θ v ↦ √(n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, φ n θ (v i)))
      (bound := fun n θ ↦ ∫ z, φ n θ z ^ 2 ∂P₀)
      hθ (fun n ↦ measurable_pi_iff.2 (hZMeas n)) hVLaw hCross hRMeas hbMeas hTail
      (fun η hη ↦ (hB2.2 η hη).congr fun n ↦ by simp_rw [hφDiff]) r hr).congr fun n ↦ by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, hφDiff, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
  intro ε hε
  have hX : Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((add_zero (0 : ℝ)) ▸ (hA (ε / 2) (half_pos hε)).add (hB (ε / 2) (half_pos hε)))
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hLe] with n hn; refine measureReal_le_add_of_subset (P n) fun ω hω ↦ ?_
    by_cases hAω :
        ε / 2 ≤ √(n : ℝ) * |expectedLoss ℓ (fParam n (θHat n ω)) P₀ - expectedLoss ℓ f₀ P₀|
    · exact Or.inl hAω
    · exact Or.inr (by change ε / 2 ≤ _; linarith [hn ω, not_le.mp hAω, show ε ≤ |X n ω| from hω])
  exact hX.congr fun n ↦ by
    congr 1; ext ω; simp only [X, Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma hasDerivWithinAt_expectedLoss_mixture_opt {α : Type*} [MeasurableSpace α]
    {ℓ : ℝ → ℝ → ℝ} {F : Set (α → ℝ)} {M : Set (Measure (α × ℝ))} {P₀ Q : Measure (α × ℝ)}
    {normF : (α → ℝ) → ℝ} (hNormNonneg : ∀ g, 0 ≤ normF g) {f₀ : α → ℝ} (hfF : f₀ ∈ F)
    (hP₀M : P₀ ∈ M) (hQM : Q ∈ M) [IsFiniteMeasure P₀] [IsProbabilityMeasure Q]
    (hInt₀ : Integrable (fun z ↦ ℓ (f₀ z.1) z.2) P₀)
    (hIntQ : Integrable (fun z ↦ ℓ (f₀ z.1) z.2) Q)
    (hA1 : HasSecondOrderLossOptimality ℓ F P₀ normF f₀)
    (hA2 : HasUniformLossGateauxDiff ℓ F M P₀ normF f₀)
    (hA3 : HasLipschitzRiskMinimizer ℓ F M P₀ normF f₀)
    (hA4 : HasContinuousLossGateauxDeriv ℓ F M P₀ normF f₀) :
    ∃ fStar : ℝ → α → ℝ, ∃ η > 0,
      (∀ ε ∈ Set.Icc (0 : ℝ) (min η 1), fStar ε ∈ F ∧
        ∀ f ∈ F, expectedLoss ℓ (fStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) ≤
          expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q)) ∧
      HasDerivWithinAt (fun ε : ℝ ↦
        expectedLoss ℓ (fStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q))
        (expectedLoss ℓ f₀ Q - expectedLoss ℓ f₀ P₀) (Set.Icc 0 1) 0 := by
  let mix : ℝ → Measure (α × ℝ) := fun ε ↦ ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q
  let h : SignedPerturbation M := ⟨1, zero_le_one, Q, hQM, P₀, hP₀M⟩
  obtain ⟨C, hC, δ₁, hδ₁, hOpt⟩ := hA1
  obtain ⟨_, δ₂, hδ₂, _, hUnif⟩ := hA2
  obtain ⟨L, hL, δ₃, hδ₃, hMin⟩ := hA3 h
  let fStar : ℝ → α → ℝ := fun ε ↦
    if hε : |ε| < δ₃ ∧ ε ∈ Set.Icc (0 : ℝ) 1 then
      (hMin ε (mix ε) hε.1 (isPerturbedMeasure_mixture hP₀M hQM hε.2)).choose
    else f₀
  have hfStar_spec {ε : ℝ} (hε1 : |ε| < δ₃) (hε2 : ε ∈ Set.Icc (0 : ℝ) 1) :
      fStar ε ∈ F ∧ (∀ f ∈ F, expectedLoss ℓ (fStar ε) (mix ε) ≤ expectedLoss ℓ f (mix ε)) ∧
        normF (fun x ↦ fStar ε x - f₀ x) ≤ L * |ε| := by
    have hspec := (hMin ε (mix ε) hε1 (isPerturbedMeasure_mixture hP₀M hQM hε2)).choose_spec
    have hfS : fStar ε = (hMin ε (mix ε) hε1 (isPerturbedMeasure_mixture hP₀M hQM hε2)).choose :=
      dite_eq_left ⟨hε1, hε2⟩
    simpa only [hfS] using hspec
  refine ⟨fStar, δ₃ / 2, half_pos hδ₃, fun ε hε ↦ ?_, hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  · have hεIcc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
    have hεAbs : |ε| < δ₃ := by
      rw [abs_of_nonneg hε.1]; exact (hε.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₃)
    exact ⟨(hfStar_spec hεAbs hεIcc).1, (hfStar_spec hεAbs hεIcc).2.1⟩
  · have hmix0 : mix 0 = P₀ := by simp [mix]
    have hAt0 : expectedLoss ℓ (fStar 0) P₀ = expectedLoss ℓ f₀ P₀ := by
      have hs0 := hfStar_spec (by simpa using hδ₃) (Set.left_mem_Icc.mpr zero_le_one)
      have hd0 : normF (fun x ↦ fStar 0 x - f₀ x) = 0 :=
        le_antisymm (by simpa using hs0.2.2) (hNormNonneg _)
      have h0 := hOpt (fStar 0) hs0.1 (by rw [hd0]; exact hδ₁)
      rw [hd0, sq, mul_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
      exact h0
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro r hr
    obtain ⟨δ₄, hδ₄, hCont⟩ := hA4 h (r / 3) (by positivity)
    have hBound {d ε : ℝ} (hd : 0 < d) (hε : ε < d / (L + 1)) : L * ε < d := by
      have h1 : L * ε ≤ L * (d / (L + 1)) := mul_le_mul_of_nonneg_left hε.le hL
      have h2 : L * (d / (L + 1)) < d := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < L + 1)]; nlinarith
      linarith
    have hRemBall : ∃ δr > 0, ∀ ε ∈ Set.Icc (0 : ℝ) 1, ε ≠ 0 → ε < δr →
        lossGateauxRem ℓ M P₀ ε h (mix ε) (fStar ε) < r / 3 := by
      by_contra! hbad
      let dk : ℕ → ℝ := fun k ↦ min (min δ₃ (δ₂ / (L + 1))) (1 / ((k : ℝ) + 1))
      have hdk (k : ℕ) : 0 < dk k := by positivity
      choose ε hεIcc hεNe hεLt hεRem using fun k : ℕ ↦ hbad (dk k) (hdk k)
      have hεPos (k : ℕ) : 0 < ε k := lt_of_le_of_ne (hεIcc k).1 (Ne.symm (hεNe k))
      have hεTend : Tendsto ε atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (hεPos k).le)
          (fun k ↦ (hεLt k).le.trans (min_le_right _ _))
      have hSeqTend : Tendsto (fun k : ℕ ↦ signedPerturbationDist h h) atTop (𝓝 0) := by
        simp_rw [signedPerturbationDist_self]; exact tendsto_const_nhds
      have hUnifK := hUnif ε h (fun _ ↦ h) (fun k ↦ mix (ε k)) hεNe hεTend hSeqTend
        (Eventually.of_forall fun k ↦ isPerturbedMeasure_mixture hP₀M hQM (hεIcc k))
        (r / 3) (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hUnifK
      have hεN_abs : |ε N| < δ₃ := by
        rw [abs_of_pos (hεPos N)]
        exact (hεLt N).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hsN := hfStar_spec hεN_abs (hεIcc N)
      have hd2 : normF (fun x ↦ fStar (ε N) x - f₀ x) < δ₂ :=
        (hsN.2.2.trans_eq (by rw [abs_of_pos (hεPos N)])).trans_lt
          (hBound hδ₂ ((hεLt N).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
      exact not_lt_of_ge (hεRem N) (hN N le_rfl (fStar (ε N)) hsN.1 hd2)
    obtain ⟨δr, hδr, hRem⟩ := hRemBall
    refine ⟨min (min (min δ₃ δr) (min (δ₄ / (L + 1)) (δ₁ / (L + 1))))
        (r / (3 * (C * L ^ 2 + 1))), by positivity, fun {ε} hε hεd ↦ ?_⟩
    have hε0 : 0 < ε := lt_of_le_of_ne hε.1.1 (Ne.symm hε.2)
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεd
    have hε3 : |ε| < δ₃ := by
      rw [abs_of_pos hε0]
      exact hεd.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hs := hfStar_spec hε3 hε.1
    have hDist : normF (fun x ↦ fStar ε x - f₀ x) ≤ L * ε := by
      simpa [abs_of_pos hε0] using hs.2.2
    have hCont' := hCont (fStar ε) hs.1 (hDist.trans_lt (hBound hδ₄
      (hεd.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    rw [lossDirGateauxDeriv_eq, lossDirGateauxDeriv_eq] at hCont'
    dsimp [h] at hCont'; rw [one_mul, one_mul] at hCont'
    have hRem' := hRem ε hε.1 hε0.ne'
      (hεd.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    rw [lossGateauxRem_def, lossDirGateauxDeriv_eq] at hRem'
    dsimp [h] at hRem'; rw [one_mul] at hRem'
    have hErr : |(expectedLoss ℓ (fStar ε) P₀ - expectedLoss ℓ f₀ P₀) / ε| < r / 3 := by
      rw [abs_div, abs_of_pos hε0, div_lt_iff₀ hε0]
      have hd1 := (hOpt _ hs.1 (hDist.trans_lt (hBound hδ₁ (hεd.trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))).trans
        (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (hNormNonneg _) hDist 2).trans_eq (mul_pow _ _ _)) hC.le)
      have hεr := hεd.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (C * L ^ 2 + 1))] at hεr
      nlinarith [mul_nonneg hC.le (sq_nonneg L), hε0, sq_nonneg ε]
    have hSlopeLo : (expectedLoss ℓ f₀ Q - expectedLoss ℓ f₀ P₀) - r <
        (expectedLoss ℓ (fStar ε) (mix ε) - expectedLoss ℓ f₀ P₀) / ε := by
      have hId : (expectedLoss ℓ (fStar ε) (mix ε) - expectedLoss ℓ f₀ P₀) / ε =
          (expectedLoss ℓ (fStar ε) P₀ - expectedLoss ℓ f₀ P₀) / ε +
          ((expectedLoss ℓ (fStar ε) (mix ε) - expectedLoss ℓ (fStar ε) P₀) / ε -
            (expectedLoss ℓ (fStar ε) Q - expectedLoss ℓ (fStar ε) P₀)) +
          ((expectedLoss ℓ (fStar ε) Q - expectedLoss ℓ (fStar ε) P₀) -
            (expectedLoss ℓ f₀ Q - expectedLoss ℓ f₀ P₀)) +
          (expectedLoss ℓ f₀ Q - expectedLoss ℓ f₀ P₀) := by ring
      rw [hId]; linarith [(abs_lt.mp hErr).1, (abs_lt.mp hRem').1, (abs_lt.mp hCont').1]
    have hMix0 : expectedLoss ℓ f₀ (mix ε) =
        expectedLoss ℓ f₀ P₀ + ε * (expectedLoss ℓ f₀ Q - expectedLoss ℓ f₀ P₀) := by
      have he := expectedLoss_eq_of_isPerturbedMeasure ℓ f₀
        (isPerturbedMeasure_mixture hP₀M hQM hε.1) hInt₀ hIntQ hInt₀
      simpa [h] using he
    have hSlopeHi : (expectedLoss ℓ (fStar ε) (mix ε) - expectedLoss ℓ f₀ P₀) / ε ≤
        expectedLoss ℓ f₀ Q - expectedLoss ℓ f₀ P₀ := by
      rw [div_le_iff₀ hε0]; linarith [hs.2.1 f₀ hfF, hMix0]
    rw [Real.dist_eq, slope_def_field]
    simp only [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero,
      hAt0]
    change |((expectedLoss ℓ (fStar ε) (mix ε) - expectedLoss ℓ f₀ P₀) / ε) -
      (expectedLoss ℓ f₀ Q - expectedLoss ℓ f₀ P₀)| < r
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Pathwise efficiency derivative of the Total Sobol Index along `(1 - ε) • P₀ + ε • Q`. -/
theorem hasDerivWithinAt_totalSobolIndex_submodel {ι : Type*} [Finite ι] (j : ι) {ℓ : ℝ → ℝ → ℝ}
    {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)} {M : Set (Measure (EuclideanSpace ℝ ι × ℝ))}
    {P₀ Q : Measure (EuclideanSpace ℝ ι × ℝ)} [IsFiniteMeasure P₀] [IsProbabilityMeasure Q]
    (normF : (EuclideanSpace ℝ ι → ℝ) → ℝ) (hNormNonneg : ∀ g, 0 ≤ normF g)
    {m : EuclideanSpace ℝ ι → ℝ} {mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hmF : m ∈ FFull) (hmMinusF : (fun x ↦ mMinus (dropCoord j x)) ∈ FRed)
    (hP₀M : P₀ ∈ M) (hQM : Q ∈ M) (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hIntFullQ : Integrable (fun z ↦ ℓ (m z.1) z.2) Q)
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hIntRedQ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) Q)
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ normF m)
    (hA2Full : HasUniformLossGateauxDiff ℓ FFull M P₀ normF m)
    (hA3Full : HasLipschitzRiskMinimizer ℓ FFull M P₀ normF m)
    (hA4Full : HasContinuousLossGateauxDeriv ℓ FFull M P₀ normF m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ normF (fun x ↦ mMinus (dropCoord j x)))
    (hA2Red : HasUniformLossGateauxDiff ℓ FRed M P₀ normF (fun x ↦ mMinus (dropCoord j x)))
    (hA3Red : HasLipschitzRiskMinimizer ℓ FRed M P₀ normF (fun x ↦ mMinus (dropCoord j x)))
    (hA4Red : HasContinuousLossGateauxDeriv ℓ FRed M P₀ normF (fun x ↦ mMinus (dropCoord j x))) :
    ∃ mStar mRedStar : ℝ → EuclideanSpace ℝ ι → ℝ, ∃ η > 0,
      (∀ ε ∈ Set.Icc (0 : ℝ) (min η 1),
        mStar ε ∈ FFull ∧ mRedStar ε ∈ FRed ∧
        (∀ f ∈ FFull,
          expectedLoss ℓ (mStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) ≤
            expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q)) ∧
        (∀ f ∈ FRed,
          expectedLoss ℓ (mRedStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) ≤
            expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q))) ∧
      HasDerivWithinAt (fun ε : ℝ ↦
        expectedLoss ℓ (mRedStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) -
          expectedLoss ℓ (mStar ε) (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q))
        (∫ z, tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ z ∂Q)
        (Set.Icc 0 1) 0 := by
  let _ := Fintype.ofFinite ι
  obtain ⟨mStar, η₁, hη₁, hMinFull, hmD⟩ := hasDerivWithinAt_expectedLoss_mixture_opt hNormNonneg
    hmF hP₀M hQM hIntFull₀ hIntFullQ hA1Full hA2Full hA3Full hA4Full
  obtain ⟨mRedStar, η₂, hη₂, hMinRed, hmRedD⟩ := hasDerivWithinAt_expectedLoss_mixture_opt
    hNormNonneg hmMinusF hP₀M hQM hIntRed₀ hIntRedQ hA1Red hA2Red hA3Red hA4Red
  have hFun : tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ = fun z ↦
      (ℓ (mMinus (dropCoord j z.1)) z.2 - ℓ (m z.1) z.2) -
        (expectedLoss ℓ (fun x ↦ mMinus (dropCoord j x)) P₀ - expectedLoss ℓ m P₀) :=
    funext fun z ↦ tsiInfluenceFunction_eq _ _ _ _ z hIntRed₀ hIntFull₀
  have hIntEq : ∫ z, tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀ z ∂Q =
      (expectedLoss ℓ (fun x ↦ mMinus (dropCoord j x)) Q -
        expectedLoss ℓ (fun x ↦ mMinus (dropCoord j x)) P₀) -
      (expectedLoss ℓ m Q - expectedLoss ℓ m P₀) := by
    have hI := integral_sub (hIntRedQ.sub hIntFullQ)
      (integrable_const (expectedLoss ℓ (fun x ↦ mMinus (dropCoord j x)) P₀ - expectedLoss ℓ m P₀))
    simp only [Pi.sub_apply] at hI
    rw [hFun, hI, integral_sub hIntRedQ hIntFullQ, integral_const, probReal_univ, one_smul,
      expectedLoss_def, expectedLoss_def, expectedLoss_def, expectedLoss_def]; ring
  refine ⟨mStar, mRedStar, min η₁ η₂, lt_min hη₁ hη₂, fun ε hε ↦ ?_, hIntEq ▸ hmRedD.sub hmD⟩
  have h1 := hMinFull ε ⟨hε.1, hε.2.trans (min_le_min_right 1 (min_le_left _ _))⟩
  have h2 := hMinRed ε ⟨hε.1, hε.2.trans (min_le_min_right 1 (min_le_right _ _))⟩
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

end CrossFittedPlugIn
end Papers.arxiv_2501_17520
end
