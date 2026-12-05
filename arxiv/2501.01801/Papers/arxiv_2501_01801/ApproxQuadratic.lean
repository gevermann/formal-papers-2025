module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.ApproxQuadraticCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Algorithm 2 (`alg:approx-quadratic`) and Lemma `lem:approx-quadratic`

This module proves **Lemma `lem:approx-quadratic` (`main.tex:545-552`)** of Woodruff–Yasuda
(`arXiv:2501.01801`) for the stochastic execution of Algorithm 2 defined in
`ApproxQuadraticCore.lean`:

- `approx_quadratic_guarantee`: with probability at least `1 - n^{-p}`, simultaneously for all
  `t : Fin (T + 1)`, `Q̃^(t)` is positive definite and `(1 ± ε)`-spectrally approximates
  `Aᵀ V^(t) A`, `v^(t)_i = w0_i * ∏_{j < t} a_iᵀ (Q̃^(j))⁻¹ a_i`, and every round uses at most
  `C * (n * d + n^{2θ + θ₀ + 3θ₁} * T * ε⁻² * d³ * log n)` arithmetic operations.
-/

open scoped Matrix MatrixOrder
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2501_01801

attribute [local instance] coarseMeasurableSpace

public section

/-! ### Section 1: Modular per-event probability bounds for Algorithm 2 -/

private theorem probReal_inter_sub_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {p q : ℝ} (hp : 1 - p ≤ μ.real A) (hq : 1 - q ≤ μ.real B) :
    1 - (p + q) ≤ μ.real (A ∩ B) := by
  have h1 : μ.real A + μ.real Aᶜ = 1 := probReal_add_probReal_compl hA
  have h2 : μ.real B + μ.real Bᶜ = 1 := probReal_add_probReal_compl hB
  have h3 : μ.real (A ∩ B) + μ.real (A ∩ B)ᶜ = 1 := probReal_add_probReal_compl (hA.inter hB)
  have h4 : μ.real (A ∩ B)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
    rw [Set.compl_inter]; exact measureReal_union_le Aᶜ Bᶜ
  linarith

/-- Probability-measure instances for the Algorithm 2 static product spaces. -/
private lemma approxQuad_prob_instances (n d T k r_c k_c L_c : ℕ) :
    IsProbabilityMeasure (coarseMeasure n d r_c k_c L_c) ∧
    IsProbabilityMeasure ((coarseMeasure n d r_c k_c L_c).prod (unitCubeMeasure n)) ∧
    IsProbabilityMeasure (approxQuadInitMeasure n d r_c k_c L_c) ∧
    IsProbabilityMeasure (approxQuadStepMeasure n d k r_c k_c L_c) ∧
    IsProbabilityMeasure (Measure.pi fun _ : Fin T ↦
      approxQuadStepMeasure n d k r_c k_c L_c) ∧
    IsProbabilityMeasure (approxQuadMeasure n d T k r_c k_c L_c) := by
  have h1 := isProbabilityMeasure_coarseMeasure n d r_c k_c L_c
  have h2 : IsProbabilityMeasure ((coarseMeasure n d r_c k_c L_c).prod (unitCubeMeasure n)) :=
    Measure.prod.instIsProbabilityMeasure _ _
  have h3 := isProbabilityMeasure_approxQuadInitMeasure n d r_c k_c L_c
  have h4 := isProbabilityMeasure_approxQuadStepMeasure n d k r_c k_c L_c
  have h5 : IsProbabilityMeasure (Measure.pi fun _ : Fin T ↦
      approxQuadStepMeasure n d k r_c k_c L_c) := Measure.pi.instIsProbabilityMeasure _
  have h6 := isProbabilityMeasure_approxQuadMeasure n d T k r_c k_c L_c
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Round-0 initialization event bound (`1 - 2 n^{-(p+4)}`). -/
private theorem approxQuad_init_prob {n d T : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hT : 1 ≤ T) {θ θ₀ θ₁ p ε C_c : ℝ} (hθ : 0 < θ) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hp : 1 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCc_pos : 0 < C_c)
    (hcoarse_M : ∀ M : Matrix (Fin n) (Fin d) ℝ,
      1 - (n : ℝ) ^ (-(p + 4)) ≤ (coarseMeasure n d (coarseBranch θ₁ (p + 4))
        (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)).real
        {ω_c | (∀ i : Fin n, leverageScore M i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M ω_c i) ∧
          (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M ω_c i ≤
            8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
          (coarseAlgOps θ₀ θ₁ (p + 4) M ω_c : ℝ) ≤
            C_c * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))})
    (A : Matrix (Fin n) (Fin d) ℝ) {w0 : Fin n → ℝ} (hw0_nn : ∀ i, 0 ≤ w0 i) :
    let k := blowUpDof θ (p + 4)
    let r_c := coarseBranch θ₁ (p + 4)
    let k_c := blowUpDof θ₁ (p + 4 + 4)
    let L_c := coarseDepth θ₀
    let C_step : ℝ :=
      C_c + (4 * (k : ℝ) + 12) + (24 + 4 * (k : ℝ)) + 5 * (48 * (p + 7) + (p + 6))
    let E : Set (ApproxQuadSpace n d T k r_c k_c L_c) :=
      {ω | IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω 0) (weightedGram A w0) ∧
        (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω 0 : ℝ) ≤
          C_step * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (2 * θ + θ₀ + 3 * θ₁) * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
              Real.log (n : ℝ))}
    MeasurableSet E ∧
    1 - 2 * (n : ℝ) ^ (-(p + 4)) ≤ (approxQuadMeasure n d T k r_c k_c L_c).real E := by
  classical
  intro k r_c k_c L_c C_step E
  rcases approxQuad_prob_instances n d T k r_c k_c L_c with ⟨_, _, _, _, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hT1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans h1 hn2)
  set δs : ℝ := (n : ℝ) ^ (-(p + 4))
  have hδs_pos : 0 < δs := Real.rpow_pos_of_pos hn_pos _
  have hδs_lt1 : δs < 1 := by
    dsimp only [δs]
    calc (n : ℝ) ^ (-(p + 4)) < (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = 1 := Real.rpow_zero _
  set α := leverageSampleAlpha d ε (δs / 2)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [leverageSampleAlpha_eq]
    have hrew : 2 * (d : ℝ) / (δs / 2) = 4 * (d : ℝ) / δs := by ring
    rw [hrew]
    have hlog : 0 < Real.log (4 * (d : ℝ) / δs) :=
      Real.log_pos ((one_lt_div hδs_pos).mpr (by linarith))
    positivity
  set e_exp : ℝ := 2 * θ + θ₀ + 3 * θ₁
  set sampMax : ℝ := 2 * (8 * (n : ℝ) ^ e_exp * (d : ℝ)) / α + Real.log (2 / δs)
  set M0 : Matrix (Fin n) (Fin d) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (w0 i)) * A
  let E0 : Set (ApproxQuadInitSpace n d r_c k_c L_c) :=
    {init |
      IsApproxLoewner ε (approxQuadInit θ₀ θ₁ p ε A w0 init).1 (weightedGram A w0) ∧
      ((approxQuadInit θ₀ θ₁ p ε A w0 init).2.2.2 : ℝ) ≤
        C_step * ((n : ℝ) * (d : ℝ) +
          (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ))}
  have hE0_m : MeasurableSet E0 := by
    have hm_init := (measurable_approxQuadInit θ₀ θ₁ p ε A).comp
      ((measurable_const (a := w0)).prodMk measurable_id)
    have hm_Q0 : Measurable (fun init : ApproxQuadInitSpace n d r_c k_c L_c ↦
        (approxQuadInit θ₀ θ₁ p ε A w0 init).1) := measurable_fst.comp hm_init
    have hm_ops0 : Measurable (fun init : ApproxQuadInitSpace n d r_c k_c L_c ↦
        ((approxQuadInit θ₀ θ₁ p ε A w0 init).2.2.2 : ℝ)) :=
      measurable_from_top.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp hm_init)))
    have hlo_m : MeasurableSet {init : ApproxQuadInitSpace n d r_c k_c L_c |
        IsApproxLoewner ε (approxQuadInit θ₀ θ₁ p ε A w0 init).1 (weightedGram A w0)} :=
      (hm_Q0.prodMk measurable_const) (measurableSet_isApproxLoewner_joint hε0)
    exact hlo_m.inter (measurableSet_le hm_ops0 measurable_const)
  have hE_eq : E = Prod.fst ⁻¹' E0 := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      rw [approxQuadQ_zero] at h1
      rw [approxQuadStepOps_zero] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [approxQuadQ_zero]; exact h1
      · rw [approxQuadStepOps_zero]; exact h2
  have hE_m : MeasurableSet E := hE_eq ▸ hE0_m.preimage measurable_fst
  refine ⟨hE_m, ?_⟩
  have hE0_prob : 1 - 2 * δs ≤ (approxQuadInitMeasure n d r_c k_c L_c).real E0 := by
    let A_c : Set (CoarseSpace n d r_c k_c L_c) :=
      {ω_c |
        (∀ i : Fin n, leverageScore M0 i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M0 ω_c i) ∧
        (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M0 ω_c i ≤
          8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
        (coarseAlgOps θ₀ θ₁ (p + 4) M0 ω_c : ℝ) ≤
          C_c * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))}
    have hAc_m : MeasurableSet A_c := by
      have hm1 := measurable_coarseAlgEst θ₀ θ₁ (p + 4) M0
      have hm2 := measurable_coarseAlgOps θ₀ θ₁ (p + 4) M0
      have hs1 : MeasurableSet {ω_c : CoarseSpace n d r_c k_c L_c | ∀ i : Fin n,
          leverageScore M0 i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M0 ω_c i} := by
        have hrew : {ω_c : CoarseSpace n d r_c k_c L_c | ∀ i : Fin n,
            leverageScore M0 i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M0 ω_c i} =
            ⋂ i : Fin n, {ω_c | leverageScore M0 i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M0 ω_c i} := by
          ext ω_c; simp only [Set.mem_iInter]; rfl
        rw [hrew]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_le measurable_const ((measurable_pi_apply i).comp hm1)
      have hs2 : MeasurableSet {ω_c : CoarseSpace n d r_c k_c L_c |
          ∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M0 ω_c i ≤
            8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)} :=
        measurableSet_le (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hm1)
          measurable_const
      have hs3 : MeasurableSet {ω_c : CoarseSpace n d r_c k_c L_c |
          (coarseAlgOps θ₀ θ₁ (p + 4) M0 ω_c : ℝ) ≤
            C_c * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))} :=
        measurableSet_le (measurable_from_top.comp hm2) measurable_const
      exact hs1.inter (hs2.inter hs3)
    rw [show 2 * δs = δs + δs by ring]
    rw [approxQuadInitMeasure_eq]
    refine prod_event_measure_sub_ge hAc_m hE0_m hδs_pos.le hδs_pos.le (hcoarse_M M0) ?_
    intro ω_c hω_c
    set τ_c := coarseAlgEst θ₀ θ₁ (p + 4) M0 ω_c
    set p_s := leverageSampleProb τ_c α
    have hp0 : ∀ i, 0 ≤ p_s i := fun i ↦ by
      dsimp only [p_s]; rw [leverageSampleProb_eq]
      exact le_min zero_le_one (div_nonneg (coarseAlgEst_nonneg θ₀ θ₁ (p + 4) M0 ω_c i) hα_pos.le)
    have hp1 : ∀ i, p_s i ≤ 1 := fun i ↦ by
      dsimp only [p_s]; rw [leverageSampleProb_eq]; exact min_le_left _ _
    have hsamp := leverage_score_sampling_with_size (n := n) (d := d) hd M0 hω_c.1
      hε0 hε1 hδs_pos hδs_lt1
    have : IsProbabilityMeasure (bernoulliSampleMeasure p_s) := hsamp.2.1
    have hsub : bernoulliOfUniform p_s ⁻¹'
        {S_bits : Fin n → Bool |
          IsApproxLoewner ε ((leverageSampleDiag p_s S_bits * M0)ᵀ *
            (leverageSampleDiag p_s S_bits * M0)) (M0ᵀ * M0) ∧
          ((Finset.univ.filter fun i : Fin n ↦ S_bits i = true).card : ℝ) ≤
            2 * (∑ i : Fin n, τ_c i) / α + Real.log (2 / δs)} ⊆
        {u_samp | (ω_c, u_samp) ∈ E0} := by
      intro u_samp ⟨hlo, hsz⟩
      have hM0_gram : M0ᵀ * M0 = weightedGram A w0 :=
        (weightedGram_eq_sqrt_transpose_mul A hw0_nn).symm
      rw [hM0_gram] at hlo
      dsimp only [E0, Set.mem_ofPred_eq]
      rw [approxQuadInit_Q, approxQuadInit_ops]
      refine ⟨hlo, ?_⟩
      have hac_le : (activeCount (bernoulliOfUniform p_s u_samp) : ℝ) ≤ sampMax := by
        rw [activeCount_eq]
        refine le_trans hsz ?_
        dsimp only [sampMax]
        have hpow : (n : ℝ) ^ (θ₀ + 3 * θ₁) ≤ (n : ℝ) ^ e_exp :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [e_exp]; linarith)
        have hsum_le : ∑ i : Fin n, τ_c i ≤ 8 * (n : ℝ) ^ e_exp * (d : ℝ) :=
          le_trans hω_c.2.1 (by gcongr)
        have hdiv : 2 * (∑ i : Fin n, τ_c i) / α ≤ 2 * (8 * (n : ℝ) ^ e_exp * (d : ℝ)) / α := by
          gcongr
        linarith
      have hcomb := approxQuad_step_ops_combine (k := k) hn2 hd1 hdn_r hT1_r hθ hθ₀ hθ₁ hp
        hε0 hε1 hCc_pos hlog2 hω_c.2.2 hac_le
      push_cast
      have hnn_extra : 0 ≤ 2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ) +
          2 * (n : ℝ) * (d : ℝ) * (k : ℝ) + 2 * (n : ℝ) * (k : ℝ) + (n : ℝ) +
          (activeCount (bernoulliOfUniform p_s u_samp) : ℝ) *
            ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ)) := by positivity
      linarith [hcomb, show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
    refine le_trans ?_ (measureReal_mono hsub)
    rw [unitCubeMeasure_real_preimage_bernoulliOfUniform hp0 hp1]
    exact hsamp.2.2
  have hmap : (approxQuadMeasure n d T k r_c k_c L_c).real E =
      (approxQuadInitMeasure n d r_c k_c L_c).real E0 := by
    rw [Measure.real, Measure.real, hE_eq]
    have hfst : (approxQuadMeasure n d T k r_c k_c L_c).map Prod.fst =
        approxQuadInitMeasure n d r_c k_c L_c := by
      rw [approxQuadMeasure_eq]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← Measure.map_apply measurable_fst hE0_m, hfst]
  rw [hmap]; exact hE0_prob

/-- Adaptive `χ²` product blow-up event bound (`1 - n * T * n^{-(p+4)}`). -/
private theorem approxQuad_chisq_prob {n d T : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (θ θ₀ θ₁ p ε : ℝ) (hθ : 0 < θ)
    (hT_le : (T : ℝ) ≤ blowUpConst θ (p + 4) * Real.log (n : ℝ))
    (A : Matrix (Fin n) (Fin d) ℝ) (w0 : Fin n → ℝ) :
    let k := blowUpDof θ (p + 4)
    let r_c := coarseBranch θ₁ (p + 4)
    let k_c := blowUpDof θ₁ (p + 4 + 4)
    let L_c := coarseDepth θ₀
    let ChiSqGood : Set (ApproxQuadSpace n d T k r_c k_c L_c) :=
      ⋂ (i : Fin n) (t : Fin T),
        {ω | ((n : ℝ) ^ θ)⁻¹ ≤ ∏ j : Fin (t.val + 1),
            approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω ∧
          ∏ j : Fin (t.val + 1),
            approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω ≤ (n : ℝ) ^ θ}
    MeasurableSet ChiSqGood ∧
    1 - (n : ℝ) * (T : ℝ) * (n : ℝ) ^ (-(p + 4)) ≤
      (approxQuadMeasure n d T k r_c k_c L_c).real ChiSqGood := by
  classical
  intro k r_c k_c L_c ChiSqGood
  rcases approxQuad_prob_instances n d T k r_c k_c L_c with ⟨_, _, _, _, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set δs : ℝ := (n : ℝ) ^ (-(p + 4))
  have hδs_pos : 0 < δs := Real.rpow_pos_of_pos hn_pos _
  let e0 : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
  have hm_ratio : ∀ (i : Fin n) (j : Fin T),
      Measurable (approxQuadRatioY (T := T) hd θ θ₀ θ₁ p ε A w0 i j) := fun i j ↦ by
    have hfun : approxQuadRatioY (T := T) hd θ θ₀ θ₁ p ε A w0 i j = fun ω ↦
        let z := CFC.sqrt (approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc).covariancePseudoInverse *ᵥ A i
        if z ⬝ᵥ z = 0 then ((ω.2 j).1 *ᵥ e0) ⬝ᵥ ((ω.2 j).1 *ᵥ e0)
        else (((ω.2 j).1 *ᵥ z) ⬝ᵥ ((ω.2 j).1 *ᵥ z)) / (z ⬝ᵥ z) := by
      funext ω; exact approxQuadRatioY_eq hd θ θ₀ θ₁ p ε A w0 i j ω
    rw [hfun]
    have hm_Q : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc) :=
      (measurable_approxQuadQ θ θ₀ θ₁ p ε A j.castSucc).comp
        ((measurable_const (a := w0)).prodMk measurable_id)
    have hm_C := (measurable_sqrt_covariancePseudoInverse d).comp hm_Q
    have hm_z : ∀ r : Fin d, Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        (CFC.sqrt (approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc).covariancePseudoInverse *ᵥ A i) r) :=
      fun r ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun c _ ↦
          ((measurable_matrix_entry r c).comp hm_C).mul measurable_const
    have hm_znorm : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        (CFC.sqrt (approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
          (CFC.sqrt (approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc).covariancePseudoInverse *ᵥ A i)) :=
      Finset.measurable_sum _ fun r _ ↦ (hm_z r).mul (hm_z r)
    have hm_G : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦ (ω.2 j).1) :=
      measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
    have hm_Gz : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        ((ω.2 j).1 *ᵥ (CFC.sqrt (approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc).covariancePseudoInverse
          *ᵥ A i)) ⬝ᵥ
        ((ω.2 j).1 *ᵥ (CFC.sqrt (approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc).covariancePseudoInverse
          *ᵥ A i))) := by
      have hm_r : ∀ r : Fin k, Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
          ((ω.2 j).1 *ᵥ (CFC.sqrt
            (approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc).covariancePseudoInverse *ᵥ A i)) r) :=
        fun r ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum _ fun c _ ↦
            ((measurable_matrix_entry r c).comp hm_G).mul (hm_z c)
      exact Finset.measurable_sum _ fun r _ ↦ (hm_r r).mul (hm_r r)
    exact Measurable.ite (measurableSet_eq_fun hm_znorm measurable_const)
      ((measurable_sq_norm_mat_mulVec e0).comp hm_G) (hm_Gz.div hm_znorm)
  have hChiSq_m : MeasurableSet ChiSqGood := by
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun t ↦ ?_
    have hm_prod : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        ∏ j : Fin (t.val + 1), approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω) :=
      Finset.measurable_prod _ fun j _ ↦ hm_ratio i ⟨j.val, by omega⟩
    exact (measurableSet_le measurable_const hm_prod).inter
      (measurableSet_le hm_prod measurable_const)
  refine ⟨hChiSq_m, ?_⟩
  let idxSet : Fin (n * T) → Set (ApproxQuadSpace n d T k r_c k_c L_c) := fun idx ↦
    let pt := finProdFinEquiv.symm idx
    {ω | ((n : ℝ) ^ θ)⁻¹ ≤ ∏ j : Fin (pt.2.val + 1),
        approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 pt.1 ⟨j.val, by omega⟩ ω ∧
      ∏ j : Fin (pt.2.val + 1),
        approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 pt.1 ⟨j.val, by omega⟩ ω ≤ (n : ℝ) ^ θ}
  have hidx_eq : ChiSqGood = ⋂ idx : Fin (n * T), idxSet idx := by
    ext ω
    simp only [ChiSqGood, idxSet, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h idx; exact h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    · intro h i t
      have h1 := h (finProdFinEquiv (i, t))
      have hpt : finProdFinEquiv.symm (finProdFinEquiv (i, t)) = (i, t) :=
        Equiv.symm_apply_apply _ _
      have h2 : (fun pt : Fin n × Fin T ↦
          ((n : ℝ) ^ θ)⁻¹ ≤ ∏ j : Fin (pt.2.val + 1),
            approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 pt.1 ⟨j.val, by omega⟩ ω ∧
          ∏ j : Fin (pt.2.val + 1),
            approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 pt.1 ⟨j.val, by omega⟩ ω ≤ (n : ℝ) ^ θ)
          (finProdFinEquiv.symm (finProdFinEquiv (i, t))) := h1
      rw [hpt] at h2
      exact h2
  rw [hidx_eq]
  have hidx_m : ∀ idx : Fin (n * T), MeasurableSet (idxSet idx) := fun idx ↦ by
    let pt := finProdFinEquiv.symm idx
    have hm_prod : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        ∏ j : Fin (pt.2.val + 1),
          approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 pt.1 ⟨j.val, by omega⟩ ω) :=
      Finset.measurable_prod _ fun j _ ↦ hm_ratio pt.1 ⟨j.val, by omega⟩
    exact (measurableSet_le measurable_const hm_prod).inter
      (measurableSet_le hm_prod measurable_const)
  have hidx_ge : ∀ idx : Fin (n * T),
      1 - δs ≤ (approxQuadMeasure n d T k r_c k_c L_c).real (idxSet idx) := fun idx ↦ by
    set pt := finProdFinEquiv.symm idx
    set i := pt.1
    set t := pt.2
    have hrew : 1 - (0 + δs) ≤ (approxQuadMeasure n d T k r_c k_c L_c).real (idxSet idx) := by
      rw [approxQuadMeasure_eq]
      refine prod_event_measure_sub_ge MeasurableSet.univ (hidx_m idx) (le_refl 0) hδs_pos.le ?_ ?_
      · rw [Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
      · intro init _
        let s := t.val + 1
        have hs_le : s ≤ T := t.isLt
        have hs_r : (s : ℝ) ≤ blowUpConst θ (p + 4) * Real.log (n : ℝ) :=
          le_trans (by exact_mod_cast hs_le) hT_le
        let Ys : Fin s → (Fin s → ApproxQuadStepSpace n d k r_c k_c L_c) → ℝ :=
          fun j steps ↦ approxQuadRatioY (T := s) hd θ θ₀ θ₁ p ε A w0 i j (init, steps)
        have hYs_meas : ∀ j : Fin s, Measurable (Ys j) := fun j ↦ by
          have hfun : Ys j = fun steps ↦
              let z := CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps)
                j.castSucc).covariancePseudoInverse *ᵥ A i
              if z ⬝ᵥ z = 0 then ((steps j).1 *ᵥ e0) ⬝ᵥ ((steps j).1 *ᵥ e0)
              else (((steps j).1 *ᵥ z) ⬝ᵥ ((steps j).1 *ᵥ z)) / (z ⬝ᵥ z) := by
            funext steps; exact approxQuadRatioY_eq (T := s) hd θ θ₀ θ₁ p ε A w0 i j (init, steps)
          rw [hfun]
          have hm_Q : Measurable (fun steps : Fin s → ApproxQuadStepSpace n d k r_c k_c L_c ↦
              approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps) j.castSucc) :=
            (measurable_approxQuadQ (T := s) θ θ₀ θ₁ p ε A j.castSucc).comp
              ((measurable_const (a := w0)).prodMk
                ((measurable_const (a := init)).prodMk measurable_id))
          have hm_C := (measurable_sqrt_covariancePseudoInverse d).comp hm_Q
          have hm_z : ∀ r : Fin d, Measurable (fun steps ↦
              (CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps)
                j.castSucc).covariancePseudoInverse *ᵥ A i) r) := fun r ↦ by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.measurable_sum _ fun c _ ↦
              ((measurable_matrix_entry r c).comp hm_C).mul measurable_const
          have hm_znorm : Measurable (fun steps ↦
              (CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps)
                j.castSucc).covariancePseudoInverse *ᵥ A i) ⬝ᵥ
              (CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps)
                j.castSucc).covariancePseudoInverse *ᵥ A i)) :=
            Finset.measurable_sum _ fun r _ ↦ (hm_z r).mul (hm_z r)
          have hm_G : Measurable (fun steps : Fin s → ApproxQuadStepSpace n d k r_c k_c L_c ↦
              (steps j).1) := measurable_fst.comp (measurable_pi_apply j)
          have hm_Gz : Measurable (fun steps ↦
              ((steps j).1 *ᵥ (CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps)
                j.castSucc).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
              ((steps j).1 *ᵥ (CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps)
                j.castSucc).covariancePseudoInverse *ᵥ A i))) := by
            have hm_r : ∀ r : Fin k, Measurable (fun steps ↦
                ((steps j).1 *ᵥ (CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps)
                  j.castSucc).covariancePseudoInverse *ᵥ A i)) r) := fun r ↦ by
              simp only [Matrix.mulVec, dotProduct]
              exact Finset.measurable_sum _ fun c _ ↦
                ((measurable_matrix_entry r c).comp hm_G).mul (hm_z c)
            exact Finset.measurable_sum _ fun r _ ↦ (hm_r r).mul (hm_r r)
          exact Measurable.ite (measurableSet_eq_fun hm_znorm measurable_const)
            ((measurable_sq_norm_mat_mulVec e0).comp hm_G) (hm_Gz.div hm_znorm)
        have hYs_adapt : ∀ (j : Fin s) (ω₁ ω₂ : Fin s → ApproxQuadStepSpace n d k r_c k_c L_c),
            (∀ r : Fin s, r.val ≤ j.val → ω₁ r = ω₂ r) → Ys j ω₁ = Ys j ω₂ := by
          intro j ω₁ ω₂ heq
          have hQeq : approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, ω₁) j.castSucc =
              approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, ω₂) j.castSucc := by
            rw [approxQuadQ_eq_fst, approxQuadQ_eq_fst]; congr 1
            exact approxQuadState_congr (ω₁ := (init, ω₁)) (ω₂ := (init, ω₂))
              θ θ₀ θ₁ p ε A w0 rfl j.val _ _ fun r hr ↦ heq ⟨r, by omega⟩ (Nat.le_of_lt hr)
          have hjeq : ω₁ j = ω₂ j := heq j (le_refl _)
          dsimp only [Ys]
          rw [approxQuadRatioY_eq, approxQuadRatioY_eq, hQeq]
          dsimp only
          rw [hjeq]
        have hYs_law : ∀ (j : Fin s) (steps : Fin s → ApproxQuadStepSpace n d k r_c k_c L_c),
            HasLaw (fun x ↦ Ys j (Function.update steps j x))
              (chiSquaredMeasure (k : ℝ)) (approxQuadStepMeasure n d k r_c k_c L_c) := by
          intro j steps
          have hQ_fix : ∀ x, approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0
              (init, Function.update steps j x) j.castSucc =
              approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0 (init, steps) j.castSucc := fun x ↦ by
            rw [approxQuadQ_eq_fst, approxQuadQ_eq_fst]; congr 1
            exact approxQuadState_congr (ω₁ := (init, Function.update steps j x))
              (ω₂ := (init, steps)) θ θ₀ θ₁ p ε A w0 rfl j.val _ _ fun r hr ↦ by
                have hne : (⟨r, by omega⟩ : Fin s) ≠ j := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                exact Function.update_of_ne hne x steps
          set z := CFC.sqrt (approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0
            (init, steps) j.castSucc).covariancePseudoInverse *ᵥ A i
          have hfun : (fun x : ApproxQuadStepSpace n d k r_c k_c L_c ↦
              Ys j (Function.update steps j x)) =
              (fun G : Matrix (Fin k) (Fin d) ℝ ↦
                if z ⬝ᵥ z = 0 then ((G *ᵥ e0) ⬝ᵥ (G *ᵥ e0)) / (e0 ⬝ᵥ e0)
                else ((G *ᵥ z) ⬝ᵥ (G *ᵥ z)) / (z ⬝ᵥ z)) ∘ Prod.fst := by
            funext x
            have he0_norm : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
            dsimp only [Ys, Function.comp_apply]
            rw [approxQuadRatioY_eq, hQ_fix x]
            dsimp only
            rw [Function.update_self, he0_norm, div_one]
          rw [hfun]
          have hfst_map : (approxQuadStepMeasure n d k r_c k_c L_c).map Prod.fst =
              gaussianMatMeasure k d := by
            rw [approxQuadStepMeasure_eq]
            rw [Measure.map_fst_prod, measure_univ, one_smul]
          have hlaw_G : HasLaw (fun G : Matrix (Fin k) (Fin d) ℝ ↦
              if z ⬝ᵥ z = 0 then ((G *ᵥ e0) ⬝ᵥ (G *ᵥ e0)) / (e0 ⬝ᵥ e0)
              else ((G *ᵥ z) ⬝ᵥ (G *ᵥ z)) / (z ⬝ᵥ z))
              (chiSquaredMeasure (k : ℝ)) (gaussianMatMeasure k d) := by
            by_cases hz : z ⬝ᵥ z = 0
            · simp only [hz, ↓reduceIte]
              have he0_ne : e0 ⬝ᵥ e0 ≠ 0 := by simp [e0, dotProduct, Pi.single_apply]
              exact hasLaw_sq_norm_div_gaussianMat_mulVec (m := k) he0_ne
            · simp only [hz, ↓reduceIte]
              exact hasLaw_sq_norm_div_gaussianMat_mulVec (m := k) hz
          have hm_G : Measurable (fun G : Matrix (Fin k) (Fin d) ℝ ↦
              if z ⬝ᵥ z = 0 then ((G *ᵥ e0) ⬝ᵥ (G *ᵥ e0)) / (e0 ⬝ᵥ e0)
              else ((G *ᵥ z) ⬝ᵥ (G *ᵥ z)) / (z ⬝ᵥ z)) := by
            by_cases hz : z ⬝ᵥ z = 0
            · simp only [hz, ↓reduceIte]; exact (measurable_sq_norm_mat_mulVec e0).div_const _
            · simp only [hz, ↓reduceIte]; exact (measurable_sq_norm_mat_mulVec z).div_const _
          exact ⟨(hm_G.comp measurable_fst).aemeasurable, by
            rw [← Measure.map_map hm_G measurable_fst, hfst_map, hlaw_G.map_eq]⟩
        have hblow := adaptive_chi_squared_prod_blow_up
          (P := approxQuadStepMeasure n d k r_c k_c L_c) hθ hn hs_r Ys hYs_meas hYs_adapt hYs_law
        set E_s : Set (Fin s → ApproxQuadStepSpace n d k r_c k_c L_c) :=
          {steps | ((n : ℝ) ^ θ)⁻¹ ≤ ∏ j : Fin s, Ys j steps ∧
            ∏ j : Fin s, Ys j steps ≤ (n : ℝ) ^ θ}
        have hEs_m : MeasurableSet E_s := by
          have hmp : Measurable (fun steps ↦ ∏ j : Fin s, Ys j steps) :=
            Finset.measurable_prod _ fun j _ ↦ hYs_meas j
          exact (measurableSet_le measurable_const hmp).inter
            (measurableSet_le hmp measurable_const)
        have hpre_eq : {steps | (init, steps) ∈ idxSet idx} =
            restrictPrefix s hs_le ⁻¹' E_s := by
          ext steps
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, idxSet, E_s]
          have hprod_eq : (∏ j : Fin s,
              approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ (init, steps)) =
              ∏ j : Fin s, Ys j (restrictPrefix s hs_le steps) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hQeq : approxQuadQ (T := T) θ θ₀ θ₁ p ε A w0 (init, steps)
                (⟨j.val, by omega⟩ : Fin T).castSucc =
                approxQuadQ (T := s) θ θ₀ θ₁ p ε A w0
                  (init, restrictPrefix s hs_le steps) j.castSucc := by
              rw [approxQuadQ_eq_fst, approxQuadQ_eq_fst]; congr 1
              exact approxQuadState_congr (ω₁ := (init, steps))
                (ω₂ := (init, restrictPrefix s hs_le steps)) θ θ₀ θ₁ p ε A w0 rfl j.val _ _
                fun r hr ↦ (restrictPrefix_apply s hs_le steps ⟨r, by omega⟩).symm
            dsimp only [Ys]
            rw [approxQuadRatioY_eq, approxQuadRatioY_eq, hQeq]
            dsimp only
            rw [restrictPrefix_apply]
          rw [hprod_eq]
        rw [hpre_eq, Measure.real,
          ← Measure.map_apply (measurable_restrictPrefix s hs_le) hEs_m,
          map_restrictPrefix_pi s hs_le]
        exact hblow
    linarith
  have htot := prob_iInter_fin_ge (μ := approxQuadMeasure n d T k r_c k_c L_c) idxSet hidx_m hidx_ge
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul] at htot
  linarith

/-- Per-round coarse-leverage-oracle event bound (`1 - n^{-(p+4)}`). -/
private theorem approxQuad_coarse_prob {n d T : ℕ} {θ θ₀ θ₁ p ε C_c : ℝ}
    (hcoarse_M : ∀ M : Matrix (Fin n) (Fin d) ℝ,
      1 - (n : ℝ) ^ (-(p + 4)) ≤ (coarseMeasure n d (coarseBranch θ₁ (p + 4))
        (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)).real
        {ω_c | (∀ i : Fin n, leverageScore M i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M ω_c i) ∧
          (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M ω_c i ≤
            8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
          (coarseAlgOps θ₀ θ₁ (p + 4) M ω_c : ℝ) ≤
            C_c * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))})
    (A : Matrix (Fin n) (Fin d) ℝ) (w0 : Fin n → ℝ) (t : Fin T) :
    let k := blowUpDof θ (p + 4)
    let r_c := coarseBranch θ₁ (p + 4)
    let k_c := blowUpDof θ₁ (p + 4 + 4)
    let L_c := coarseDepth θ₀
    let E : Set (ApproxQuadSpace n d T k r_c k_c L_c) :=
      {ω |
        let M_u := Matrix.diagonal (fun i ↦ Real.sqrt
          (approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ i)) * A
        let ω_c := (ω.2 t).2.1
        (∀ i : Fin n, leverageScore M_u i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c i) ∧
        (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c i ≤
          8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
        (coarseAlgOps θ₀ θ₁ (p + 4) M_u ω_c : ℝ) ≤
          C_c * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))}
    MeasurableSet E ∧
    1 - (n : ℝ) ^ (-(p + 4)) ≤ (approxQuadMeasure n d T k r_c k_c L_c).real E := by
  classical
  intro k r_c k_c L_c E
  rcases approxQuad_prob_instances n d T k r_c k_c L_c with ⟨_, _, _, _, _, _⟩
  set δs : ℝ := (n : ℝ) ^ (-(p + 4))
  have hδs_nn : 0 ≤ δs := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set coarseOpsMax : ℝ :=
    C_c * ((n : ℝ) * (d : ℝ) + (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))
  have hm_u : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
      approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ) :=
    (measurable_approxQuadU θ θ₀ θ₁ p ε A t.succ).comp
      ((measurable_const (a := w0)).prodMk measurable_id)
  let Mf : ApproxQuadSpace n d T k r_c k_c L_c → Matrix (Fin n) (Fin d) ℝ := fun ω ↦
    Matrix.diagonal (fun j ↦ Real.sqrt (approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ j)) * A
  have hm_Mu : Measurable Mf := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun c ↦ ?_
    simp only [Mf, Matrix.diagonal_mul]
    exact (((measurable_pi_apply i).comp hm_u).sqrt).mul measurable_const
  have hm_ωc : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦ (ω.2 t).2.1) :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd))
  have hm_est := (measurable_coarseAlgEst_joint θ₀ θ₁ (p + 4)).comp (hm_Mu.prodMk hm_ωc)
  have hm_ops := (measurable_coarseAlgOps_joint θ₀ θ₁ (p + 4)).comp (hm_Mu.prodMk hm_ωc)
  have hm_lev : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
      fun i : Fin n ↦ leverageScore (Mf ω) i) := by
    have heq : (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        fun i : Fin n ↦ leverageScore (Mf ω) i) =
        (fun M ↦ fun i ↦ leverageScore (maskRows M (fun _ ↦ true)) i) ∘ Mf := by
      funext ω i; simp only [Function.comp_apply]
      congr 1; ext r c; simp [maskRows_apply]
    rw [heq]
    exact (measurable_leverageScore_maskRows (fun _ ↦ true)).comp hm_Mu
  have hEm : MeasurableSet E := by
    have hs1 : MeasurableSet {ω : ApproxQuadSpace n d T k r_c k_c L_c |
        ∀ i : Fin n, leverageScore (Mf ω) i ≤ coarseAlgEst θ₀ θ₁ (p + 4) (Mf ω) (ω.2 t).2.1 i} := by
      have hrew : {ω : ApproxQuadSpace n d T k r_c k_c L_c |
          ∀ i : Fin n, leverageScore (Mf ω) i ≤
            coarseAlgEst θ₀ θ₁ (p + 4) (Mf ω) (ω.2 t).2.1 i} =
          ⋂ i : Fin n, {ω | leverageScore (Mf ω) i ≤
            coarseAlgEst θ₀ θ₁ (p + 4) (Mf ω) (ω.2 t).2.1 i} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [hrew]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le ((measurable_pi_apply i).comp hm_lev)
          ((measurable_pi_apply i).comp hm_est)
    have hs2 : MeasurableSet {ω : ApproxQuadSpace n d T k r_c k_c L_c |
        ∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) (Mf ω) (ω.2 t).2.1 i ≤
          8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hm_est)
        measurable_const
    have hs3 : MeasurableSet {ω : ApproxQuadSpace n d T k r_c k_c L_c |
        (coarseAlgOps θ₀ θ₁ (p + 4) (Mf ω) (ω.2 t).2.1 : ℝ) ≤ coarseOpsMax} :=
      measurableSet_le (measurable_from_top.comp hm_ops) measurable_const
    exact hs1.inter (hs2.inter hs3)
  refine ⟨hEm, ?_⟩
  have hprob_t : 1 - (0 + δs) ≤ (approxQuadMeasure n d T k r_c k_c L_c).real E := by
    rw [approxQuadMeasure_eq]
    refine prod_event_measure_sub_ge MeasurableSet.univ hEm (le_refl 0) hδs_nn ?_ ?_
    · rw [Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
    · intro init _
      have hslice_m : MeasurableSet {steps | (init, steps) ∈ E} :=
        hEm.preimage ((measurable_const (a := init)).prodMk measurable_id)
      refine prob_pi_coord_ge t hslice_m hδs_nn fun steps ↦ ?_
      have hstep_m : MeasurableSet {x : ApproxQuadStepSpace n d k r_c k_c L_c |
          (init, Function.update steps t x) ∈ E} := by
        have hm_upd : Measurable (Function.update steps t) := by
          refine Measurable.of_eval fun j ↦ ?_
          by_cases hj : j = t
          · subst hj
            have heq : (fun x ↦ Function.update steps j x j) = id :=
              funext fun x ↦ Function.update_self j x steps
            rw [heq]; exact measurable_id
          · simp [Function.update_of_ne hj]
        exact hslice_m.preimage hm_upd
      have hrew_G : 1 - (0 + δs) ≤ (approxQuadStepMeasure n d k r_c k_c L_c).real {x |
          (init, Function.update steps t x) ∈ E} := by
        rw [approxQuadStepMeasure_eq]
        refine prod_event_measure_sub_ge MeasurableSet.univ hstep_m (le_refl 0) hδs_nn ?_ ?_
        · rw [Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
        · intro G _
          have hst_fix : ∀ x, approxQuadState θ θ₀ θ₁ p ε A w0
              (init, Function.update steps t x) t.val (Nat.le_of_lt t.isLt) =
              approxQuadState θ θ₀ θ₁ p ε A w0 (init, steps) t.val (Nat.le_of_lt t.isLt) :=
            fun x ↦ approxQuadState_congr (ω₁ := (init, Function.update steps t x))
              (ω₂ := (init, steps)) θ θ₀ θ₁ p ε A w0 rfl t.val _ _ fun r hr ↦ by
                have hne : (⟨r, by omega⟩ : Fin T) ≠ t := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                exact Function.update_of_ne hne x steps
          set Q_prev := approxQuadQ θ θ₀ θ₁ p ε A w0 (init, steps) t.castSucc
          set u_prev := approxQuadU θ θ₀ θ₁ p ε A w0 (init, steps) t.castSucc
          set u_fix : Fin n → ℝ := fun i ↦ u_prev i *
            ((G *ᵥ (CFC.sqrt Q_prev.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
              (G *ᵥ (CFC.sqrt Q_prev.covariancePseudoInverse *ᵥ A i)))
          set M_fix : Matrix (Fin n) (Fin d) ℝ :=
            Matrix.diagonal (fun i ↦ Real.sqrt (u_fix i)) * A
          have hu_eq : ∀ (ω_c : CoarseSpace n d r_c k_c L_c) (u_s : Fin n → ℝ),
              approxQuadU θ θ₀ θ₁ p ε A w0
                (init, Function.update steps t (G, ω_c, u_s)) t.succ = u_fix := fun ω_c u_s ↦ by
            funext i
            rw [approxQuadU_succ]
            dsimp only
            rw [Function.update_self]
            have hQ : approxQuadQ θ θ₀ θ₁ p ε A w0
                (init, Function.update steps t (G, ω_c, u_s)) t.castSucc = Q_prev := by
              dsimp only [Q_prev]
              rw [approxQuadQ_eq_fst, approxQuadQ_eq_fst]
              exact congrArg Prod.fst (hst_fix (G, ω_c, u_s))
            have hU : approxQuadU θ θ₀ θ₁ p ε A w0
                (init, Function.update steps t (G, ω_c, u_s)) t.castSucc = u_prev := by
              dsimp only [u_prev]
              rw [approxQuadU_eq_state, approxQuadU_eq_state]
              exact congrArg (fun p ↦ p.2.1) (hst_fix (G, ω_c, u_s))
            rw [hQ, hU]
          have hslice_c : {b : CoarseSpace n d r_c k_c L_c × (Fin n → ℝ) |
              (G, b) ∈ {x | (init, Function.update steps t x) ∈ E}} =
              Prod.fst ⁻¹' {ω_c |
                (∀ i : Fin n, leverageScore M_fix i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i) ∧
                (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i ≤
                  8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
                (coarseAlgOps θ₀ θ₁ (p + 4) M_fix ω_c : ℝ) ≤ coarseOpsMax} := by
            ext ⟨ω_c, u_s⟩
            dsimp only [E, Set.mem_preimage]
            simp only [Set.mem_ofPred_eq, Function.update_self, hu_eq ω_c u_s]
            rfl
          have hMc_m : MeasurableSet {ω_c : CoarseSpace n d r_c k_c L_c |
              (∀ i : Fin n, leverageScore M_fix i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i) ∧
              (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i ≤
                8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
              (coarseAlgOps θ₀ θ₁ (p + 4) M_fix ω_c : ℝ) ≤ coarseOpsMax} := by
            have hm1 := measurable_coarseAlgEst θ₀ θ₁ (p + 4) M_fix
            have hm2 := measurable_coarseAlgOps θ₀ θ₁ (p + 4) M_fix
            have hs1 : MeasurableSet {ω_c : CoarseSpace n d r_c k_c L_c | ∀ i : Fin n,
                leverageScore M_fix i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i} := by
              have hrew : {ω_c : CoarseSpace n d r_c k_c L_c | ∀ i : Fin n,
                  leverageScore M_fix i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i} =
                  ⋂ i : Fin n, {ω_c |
                    leverageScore M_fix i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i} := by
                ext ω_c; simp only [Set.mem_iInter]; rfl
              rw [hrew]
              exact MeasurableSet.iInter fun i ↦
                measurableSet_le measurable_const ((measurable_pi_apply i).comp hm1)
            have hs2 : MeasurableSet {ω_c : CoarseSpace n d r_c k_c L_c |
                ∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M_fix ω_c i ≤
                  8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)} :=
              measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
                (measurable_pi_apply i).comp hm1) measurable_const
            have hs3 : MeasurableSet {ω_c : CoarseSpace n d r_c k_c L_c |
                (coarseAlgOps θ₀ θ₁ (p + 4) M_fix ω_c : ℝ) ≤ coarseOpsMax} :=
              measurableSet_le (measurable_from_top.comp hm2) measurable_const
            exact hs1.inter (hs2.inter hs3)
          rw [hslice_c, Measure.real,
            ← Measure.map_apply measurable_fst hMc_m, Measure.map_fst_prod, measure_univ, one_smul]
          exact hcoarse_M M_fix
      simpa only [zero_add, Set.mem_ofPred_eq] using hrew_G
  simpa only [zero_add] using hprob_t

/-- Per-round conditional leverage-score sampling event bound (`1 - n^{-(p+4)}`). -/
private theorem approxQuad_samp_prob {n d T : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hT : 1 ≤ T) {θ θ₀ θ₁ p ε C_c : ℝ} (hθ : 0 < θ) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hp : 1 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCc_pos : 0 < C_c)
    {A : Matrix (Fin n) (Fin d) ℝ} (hA : (Aᵀ * A).PosDef)
    {w0 : Fin n → ℝ} (hw0_nn : ∀ i, 0 ≤ w0 i) (hw0_pos : ∀ i, A i ≠ 0 → 0 < w0 i)
    (t : Fin T)
    (ChiSqGood CoarseGood_t : Set (ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)))
    (hChiSq_m : MeasurableSet ChiSqGood) (hCoarse_m : MeasurableSet CoarseGood_t)
    (hChiSq_def : ∀ ω ∈ ChiSqGood, ∀ i : Fin n,
      ((n : ℝ) ^ θ)⁻¹ ≤ ∏ j : Fin (t.val + 1),
        approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω ∧
      ∏ j : Fin (t.val + 1),
        approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω ≤ (n : ℝ) ^ θ)
    (hCoarse_def : ∀ ω ∈ CoarseGood_t,
      let M_u := Matrix.diagonal (fun i ↦ Real.sqrt
        (approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ i)) * A
      let ω_c := (ω.2 t).2.1
      (∀ i : Fin n, leverageScore M_u i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c i) ∧
      (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c i ≤
        8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
      (coarseAlgOps θ₀ θ₁ (p + 4) M_u ω_c : ℝ) ≤
        C_c * ((n : ℝ) * (d : ℝ) +
          (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))) :
    let k := blowUpDof θ (p + 4)
    let r_c := coarseBranch θ₁ (p + 4)
    let k_c := blowUpDof θ₁ (p + 4 + 4)
    let L_c := coarseDepth θ₀
    let C_step : ℝ :=
      C_c + (4 * (k : ℝ) + 12) + (24 + 4 * (k : ℝ)) + 5 * (48 * (p + 7) + (p + 6))
    let E : Set (ApproxQuadSpace n d T k r_c k_c L_c) :=
      {ω |
        ((∀ (s : ℕ) (hs : s ≤ t.val),
          (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩).PosDef ∧
          IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩)
            (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩))) ∧
          ω ∈ ChiSqGood ∧ ω ∈ CoarseGood_t) →
        (IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t.succ)
          (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω t.succ)) ∧
        (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t.succ : ℝ) ≤
          C_step * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ (2 * θ + θ₀ + 3 * θ₁) * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
              Real.log (n : ℝ)))}
    MeasurableSet E ∧
    1 - (n : ℝ) ^ (-(p + 4)) ≤ (approxQuadMeasure n d T k r_c k_c L_c).real E := by
  classical
  intro k r_c k_c L_c C_step E
  rcases approxQuad_prob_instances n d T k r_c k_c L_c with ⟨_, _, _, _, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hT1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans h1 hn2)
  set δs : ℝ := (n : ℝ) ^ (-(p + 4))
  have hδs_pos : 0 < δs := Real.rpow_pos_of_pos hn_pos _
  have hδs_lt1 : δs < 1 := by
    dsimp only [δs]
    calc (n : ℝ) ^ (-(p + 4)) < (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = 1 := Real.rpow_zero _
  set α := leverageSampleAlpha d ε (δs / 2)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [leverageSampleAlpha_eq]
    have hrew : 2 * (d : ℝ) / (δs / 2) = 4 * (d : ℝ) / δs := by ring
    rw [hrew]
    have hlog : 0 < Real.log (4 * (d : ℝ) / δs) :=
      Real.log_pos ((one_lt_div hδs_pos).mpr (by linarith))
    positivity
  set e_exp : ℝ := 2 * θ + θ₀ + 3 * θ₁
  set sampMax : ℝ := 2 * (8 * (n : ℝ) ^ e_exp * (d : ℝ)) / α + Real.log (2 / δs)
  set coarseOpsMax : ℝ :=
    C_c * ((n : ℝ) * (d : ℝ) + (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))
  have hm_wgram : ∀ (s : ℕ) (hs : s ≤ T),
      Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, Nat.lt_succ_of_le hs⟩)) := fun s hs ↦ by
    have hm_v := (measurable_approxQuadV θ θ₀ θ₁ p ε A ⟨s, Nat.lt_succ_of_le hs⟩).comp
      ((measurable_const (a := w0)).prodMk measurable_id)
    refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_
    have hrew : ∀ ω : ApproxQuadSpace n d T k r_c k_c L_c,
        weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, Nat.lt_succ_of_le hs⟩) r c =
          ∑ i : Fin n, approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, Nat.lt_succ_of_le hs⟩ i *
            (A i r * A i c) := fun ω ↦ by
      rw [weightedGram_eq, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hrew]
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hm_v).mul measurable_const
  have hm_Q_at : ∀ (s : ℕ) (hs : s ≤ T),
      Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, Nat.lt_succ_of_le hs⟩) := fun s hs ↦
    (measurable_approxQuadQ θ θ₀ θ₁ p ε A ⟨s, Nat.lt_succ_of_le hs⟩).comp
      ((measurable_const (a := w0)).prodMk measurable_id)
  have hInv_m : MeasurableSet {ω : ApproxQuadSpace n d T k r_c k_c L_c |
      ∀ (s : ℕ) (hs : s ≤ t.val),
        (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩).PosDef ∧
        IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩)
          (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩))} := by
    have hrew : {ω : ApproxQuadSpace n d T k r_c k_c L_c |
        ∀ (s : ℕ) (hs : s ≤ t.val),
          (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩).PosDef ∧
          IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩)
            (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩))} =
        ⋂ s : Fin (t.val + 1),
          ({ω | (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s.val, by omega⟩).PosDef} ∩
           {ω | IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s.val, by omega⟩)
             (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s.val, by omega⟩))}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun h s ↦ h s.val (Nat.le_of_lt_succ s.isLt),
        fun h s hs ↦ h ⟨s, Nat.lt_succ_of_le hs⟩⟩
    rw [hrew]
    exact MeasurableSet.iInter fun s ↦
      (hm_Q_at s.val (by omega) (measurableSet_posDef d)).inter
        (((hm_Q_at s.val (by omega)).prodMk (hm_wgram s.val (by omega)))
          (measurableSet_isApproxLoewner_joint hε0))
  have hConcl_m : MeasurableSet {ω : ApproxQuadSpace n d T k r_c k_c L_c |
      IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t.succ)
        (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω t.succ)) ∧
      (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t.succ : ℝ) ≤
        C_step * ((n : ℝ) * (d : ℝ) +
          (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ))} := by
    have hm_ops : Measurable (fun ω : ApproxQuadSpace n d T k r_c k_c L_c ↦
        (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t.succ : ℝ)) :=
      measurable_from_top.comp ((measurable_approxQuadStepOps θ θ₀ θ₁ p ε A t.succ).comp
        ((measurable_const (a := w0)).prodMk measurable_id))
    exact (((hm_Q_at (t.val + 1) t.isLt).prodMk (hm_wgram (t.val + 1) t.isLt))
      (measurableSet_isApproxLoewner_joint hε0)).inter (measurableSet_le hm_ops measurable_const)
  have hEm : MeasurableSet E := by
    have hrew : E =
        ({ω : ApproxQuadSpace n d T k r_c k_c L_c |
          ∀ (s : ℕ) (hs : s ≤ t.val),
            (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩).PosDef ∧
            IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩)
              (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩))} ∩
          ChiSqGood ∩ CoarseGood_t)ᶜ ∪
        {ω | IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t.succ)
          (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω t.succ)) ∧
          (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t.succ : ℝ) ≤
            C_step * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ))} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      tauto
    rw [hrew]
    exact ((hInv_m.inter hChiSq_m).inter hCoarse_m).compl.union hConcl_m
  refine ⟨hEm, ?_⟩
  have hprob_t : 1 - (0 + δs) ≤ (approxQuadMeasure n d T k r_c k_c L_c).real E := by
    rw [approxQuadMeasure_eq]
    refine prod_event_measure_sub_ge MeasurableSet.univ hEm (le_refl 0) hδs_pos.le ?_ ?_
    · rw [Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
    · intro init _
      have hslice_m : MeasurableSet {steps | (init, steps) ∈ E} :=
        hEm.preimage ((measurable_const (a := init)).prodMk measurable_id)
      refine prob_pi_coord_ge t hslice_m hδs_pos.le fun steps ↦ ?_
      have hstep_m : MeasurableSet {x : ApproxQuadStepSpace n d k r_c k_c L_c |
          (init, Function.update steps t x) ∈ E} := by
        have hm_upd : Measurable (Function.update steps t) := by
          refine Measurable.of_eval fun j ↦ ?_
          by_cases hj : j = t
          · subst hj
            have heq : (fun x ↦ Function.update steps j x j) = id :=
              funext fun x ↦ Function.update_self j x steps
            rw [heq]; exact measurable_id
          · simp [Function.update_of_ne hj]
        exact hslice_m.preimage hm_upd
      have hrew_G : 1 - (0 + δs) ≤ (approxQuadStepMeasure n d k r_c k_c L_c).real {x |
          (init, Function.update steps t x) ∈ E} := by
        rw [approxQuadStepMeasure_eq]
        refine prod_event_measure_sub_ge MeasurableSet.univ hstep_m (le_refl 0) hδs_pos.le ?_ ?_
        · rw [Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
        · intro G _
          have hslice_G : MeasurableSet {cu : CoarseSpace n d r_c k_c L_c × (Fin n → ℝ) |
              (init, Function.update steps t (G, cu)) ∈ E} :=
            hstep_m.preimage ((measurable_const (a := G)).prodMk measurable_id)
          have hrew_c : 1 - (0 + δs) ≤ ((coarseMeasure n d r_c k_c L_c).prod
              (unitCubeMeasure n)).real {cu | (init, Function.update steps t (G, cu)) ∈ E} := by
            refine prod_event_measure_sub_ge MeasurableSet.univ hslice_G (le_refl 0)
              hδs_pos.le ?_ ?_
            · rw [Measure.real, measure_univ, ENNReal.toReal_one]; norm_num
            · intro ω_c _
              have hst_fix : ∀ u_s : Fin n → ℝ,
                  approxQuadState θ θ₀ θ₁ p ε A w0
                    (init, Function.update steps t (G, ω_c, u_s)) t.val (Nat.le_of_lt t.isLt) =
                  approxQuadState θ θ₀ θ₁ p ε A w0 (init, steps) t.val (Nat.le_of_lt t.isLt) :=
                fun u_s ↦ approxQuadState_congr
                  (ω₁ := (init, Function.update steps t (G, ω_c, u_s)))
                  (ω₂ := (init, steps)) θ θ₀ θ₁ p ε A w0 rfl t.val _ _ fun r hr ↦ by
                    have hne : (⟨r, by omega⟩ : Fin T) ≠ t := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    exact Function.update_of_ne hne (G, ω_c, u_s) steps
              set Q_prev := approxQuadQ θ θ₀ θ₁ p ε A w0 (init, steps) t.castSucc
              set u_prev := approxQuadU θ θ₀ θ₁ p ε A w0 (init, steps) t.castSucc
              set v_prev := approxQuadV θ θ₀ θ₁ p ε A w0 (init, steps) t.castSucc
              set u_fix : Fin n → ℝ := fun i ↦ u_prev i *
                ((G *ᵥ (CFC.sqrt Q_prev.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
                  (G *ᵥ (CFC.sqrt Q_prev.covariancePseudoInverse *ᵥ A i)))
              set v_fix : Fin n → ℝ := fun i ↦ v_prev i *
                (A i ⬝ᵥ (Q_prev.covariancePseudoInverse *ᵥ A i))
              set M_u : Matrix (Fin n) (Fin d) ℝ :=
                Matrix.diagonal (fun i ↦ Real.sqrt (u_fix i)) * A
              set M_v : Matrix (Fin n) (Fin d) ℝ :=
                Matrix.diagonal (fun i ↦ Real.sqrt (v_fix i)) * A
              set τ_c : Fin n → ℝ := coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c
              set τ' : Fin n → ℝ := fun i ↦ (n : ℝ) ^ (2 * θ) * τ_c i
              set p_s : Fin n → ℝ := leverageSampleProb τ' α
              have hu_any : ∀ u_s : Fin n → ℝ,
                  approxQuadU θ θ₀ θ₁ p ε A w0
                    (init, Function.update steps t (G, ω_c, u_s)) t.succ = u_fix := fun u_s ↦ by
                funext i
                rw [approxQuadU_succ]
                dsimp only
                rw [Function.update_self]
                have hQ : approxQuadQ θ θ₀ θ₁ p ε A w0
                    (init, Function.update steps t (G, ω_c, u_s)) t.castSucc = Q_prev := by
                  dsimp only [Q_prev]
                  rw [approxQuadQ_eq_fst, approxQuadQ_eq_fst]
                  exact congrArg Prod.fst (hst_fix u_s)
                have hU : approxQuadU θ θ₀ θ₁ p ε A w0
                    (init, Function.update steps t (G, ω_c, u_s)) t.castSucc = u_prev := by
                  dsimp only [u_prev]
                  rw [approxQuadU_eq_state, approxQuadU_eq_state]
                  exact congrArg (fun p ↦ p.2.1) (hst_fix u_s)
                rw [hQ, hU]
              have hv_any : ∀ u_s : Fin n → ℝ,
                  approxQuadV θ θ₀ θ₁ p ε A w0
                    (init, Function.update steps t (G, ω_c, u_s)) t.succ = v_fix := fun u_s ↦ by
                funext i
                rw [approxQuadV_succ]
                have hQ : approxQuadQ θ θ₀ θ₁ p ε A w0
                    (init, Function.update steps t (G, ω_c, u_s)) t.castSucc = Q_prev := by
                  dsimp only [Q_prev]
                  rw [approxQuadQ_eq_fst, approxQuadQ_eq_fst]
                  exact congrArg Prod.fst (hst_fix u_s)
                have hV : approxQuadV θ θ₀ θ₁ p ε A w0
                    (init, Function.update steps t (G, ω_c, u_s)) t.castSucc = v_prev := by
                  dsimp only [v_prev]
                  rw [approxQuadV_eq_state, approxQuadV_eq_state]
                  exact congrArg (fun p ↦ p.2.2.1) (hst_fix u_s)
                rw [hQ, hV]
              by_cases hex : ∃ u_s : Fin n → ℝ,
                  let ω_u : ApproxQuadSpace n d T k r_c k_c L_c :=
                    (init, Function.update steps t (G, ω_c, u_s))
                  (∀ (s : ℕ) (hs : s ≤ t.val),
                    (approxQuadQ θ θ₀ θ₁ p ε A w0 ω_u ⟨s, by omega⟩).PosDef ∧
                    IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω_u ⟨s, by omega⟩)
                      (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω_u ⟨s, by omega⟩))) ∧
                  ω_u ∈ ChiSqGood ∧ ω_u ∈ CoarseGood_t
              · rcases hex with ⟨u_0, hInv_u, hChi_u, hC_u⟩
                let ω_u : ApproxQuadSpace n d T k r_c k_c L_c :=
                  (init, Function.update steps t (G, ω_c, u_0))
                have hu_u : approxQuadU θ θ₀ θ₁ p ε A w0 ω_u t.succ = u_fix := hu_any u_0
                have hv_u : approxQuadV θ θ₀ θ₁ p ε A w0 ω_u t.succ = v_fix := hv_any u_0
                have hC_u' : (∀ i : Fin n, leverageScore M_u i ≤ τ_c i) ∧
                    (∑ i : Fin n, τ_c i ≤ 8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
                    (coarseAlgOps θ₀ θ₁ (p + 4) M_u ω_c : ℝ) ≤ coarseOpsMax := by
                  have h := hCoarse_def ω_u hC_u
                  simpa only [ω_u, Function.update_self, hu_u] using h
                have huv_rel : ∀ (s : ℕ) (hs : s ≤ t.val + 1) (i : Fin n),
                    0 ≤ approxQuadV θ θ₀ θ₁ p ε A w0 ω_u ⟨s, by omega⟩ i ∧
                    (A i ≠ 0 →
                      0 < approxQuadV θ θ₀ θ₁ p ε A w0 ω_u ⟨s, by omega⟩ i) ∧
                    approxQuadU θ θ₀ θ₁ p ε A w0 ω_u ⟨s, by omega⟩ i =
                      approxQuadV θ θ₀ θ₁ p ε A w0 ω_u ⟨s, by omega⟩ i *
                        ∏ j : Fin s,
                          approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω_u := by
                  intro s
                  induction s with
                  | zero =>
                    intro _ i
                    have hU0 : approxQuadU θ θ₀ θ₁ p ε A w0 ω_u ⟨0, by omega⟩ i = w0 i :=
                      congrFun (approxQuadU_zero θ θ₀ θ₁ p ε A w0 ω_u) i
                    have hV0 : approxQuadV θ θ₀ θ₁ p ε A w0 ω_u ⟨0, by omega⟩ i = w0 i :=
                      congrFun (approxQuadV_zero θ θ₀ θ₁ p ε A w0 ω_u) i
                    rw [hU0, hV0]
                    exact ⟨hw0_nn i, hw0_pos i, by simp⟩
                  | succ s ih =>
                    intro hs i
                    obtain ⟨hv_nn, hv_pos, huv_s⟩ := ih (Nat.le_of_succ_le hs) i
                    let sfin : Fin T := ⟨s, by omega⟩
                    have hQ_pd : (approxQuadQ θ θ₀ θ₁ p ε A w0 ω_u sfin.castSucc).PosDef :=
                      (hInv_u s (by omega)).1
                    set Q_s := approxQuadQ θ θ₀ θ₁ p ε A w0 ω_u sfin.castSucc
                    set z_s := CFC.sqrt Q_s.covariancePseudoInverse *ᵥ A i
                    have hz_eq : z_s ⬝ᵥ z_s = A i ⬝ᵥ (Q_s.covariancePseudoInverse *ᵥ A i) :=
                      norm_sq_sqrt_pinv_mulVec Q_s (A i)
                    have hq_nn : 0 ≤ A i ⬝ᵥ (Q_s.covariancePseudoInverse *ᵥ A i) := by
                      simpa using (Matrix.posSemidef_covariancePseudoInverse
                        Q_s).dotProduct_mulVec_nonneg (A i)
                    have hVs : approxQuadV θ θ₀ θ₁ p ε A w0 ω_u sfin.succ i =
                        approxQuadV θ θ₀ θ₁ p ε A w0 ω_u sfin.castSucc i *
                          (A i ⬝ᵥ (Q_s.covariancePseudoInverse *ᵥ A i)) :=
                      approxQuadV_succ θ θ₀ θ₁ p ε A w0 ω_u sfin i
                    have hUs : approxQuadU θ θ₀ θ₁ p ε A w0 ω_u sfin.succ i =
                        approxQuadU θ θ₀ θ₁ p ε A w0 ω_u sfin.castSucc i *
                          (((ω_u.2 sfin).1 *ᵥ z_s) ⬝ᵥ ((ω_u.2 sfin).1 *ᵥ z_s)) :=
                      approxQuadU_succ θ θ₀ θ₁ p ε A w0 ω_u sfin i
                    have hv_next_nn : 0 ≤ approxQuadV θ θ₀ θ₁ p ε A w0 ω_u sfin.succ i := by
                      rw [hVs]; exact mul_nonneg hv_nn hq_nn
                    have hv_next_pos : A i ≠ 0 →
                        0 < approxQuadV θ θ₀ θ₁ p ε A w0 ω_u sfin.succ i := fun hAi ↦ by
                      rw [hVs]
                      have hq_pos : 0 < A i ⬝ᵥ (Q_s.covariancePseudoInverse *ᵥ A i) := by
                        rw [Matrix.covariancePseudoInverse_of_posDef hQ_pd]
                        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ_pd.inv).2 hAi
                      exact mul_pos (hv_pos hAi) hq_pos
                    refine ⟨hv_next_nn, hv_next_pos, ?_⟩
                    have hcast : sfin.castSucc = ⟨s, by omega⟩ := rfl
                    change approxQuadU θ θ₀ θ₁ p ε A w0 ω_u sfin.succ i =
                      approxQuadV θ θ₀ θ₁ p ε A w0 ω_u sfin.succ i *
                        ∏ j : Fin (s + 1),
                          approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω_u
                    rw [hUs, hVs, hcast, huv_s, Fin.prod_univ_castSucc]
                    by_cases hz0 : z_s ⬝ᵥ z_s = 0
                    · have hz_vec : z_s = 0 := by
                        ext c
                        have hsum : ∑ r : Fin d, (z_s r) ^ 2 = 0 := by
                          simpa [dotProduct, sq] using hz0
                        exact sq_eq_zero_iff.mp
                          ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp
                            hsum c (Finset.mem_univ c))
                      have hq0 : A i ⬝ᵥ (Q_s.covariancePseudoInverse *ᵥ A i) = 0 := by
                        rw [← hz_eq, hz0]
                      simp [hz_vec, hq0]
                    · have hratio : approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i sfin ω_u =
                          (((ω_u.2 sfin).1 *ᵥ z_s) ⬝ᵥ
                            ((ω_u.2 sfin).1 *ᵥ z_s)) / (z_s ⬝ᵥ z_s) := by
                        rw [approxQuadRatioY_eq]
                        dsimp only [sfin, Q_s, z_s] at hz0 ⊢
                        exact ite_eq_right_iff.mpr fun h ↦ absurd h hz0
                      have hlast : (⟨(Fin.last s).val, by omega⟩ : Fin T) = sfin := rfl
                      rw [hlast, hratio, ← hz_eq]
                      simp only [Fin.val_castSucc]
                      field_simp [hz0]
                have hv_nn : ∀ i, 0 ≤ v_fix i := fun i ↦ by
                  rw [← hv_u]; exact (huv_rel (t.val + 1) (le_refl _) i).1
                have hv_pos : ∀ i, A i ≠ 0 → 0 < v_fix i := fun i hAi ↦ by
                  rw [← hv_u]; exact (huv_rel (t.val + 1) (le_refl _) i).2.1 hAi
                have hchi_t := hChiSq_def ω_u hChi_u
                have hu_nn : ∀ i, 0 ≤ u_fix i := fun i ↦ by
                  have hrel := (huv_rel (t.val + 1) (le_refl _) i).2.2
                  rw [← hu_u]
                  change 0 ≤ approxQuadU θ θ₀ θ₁ p ε A w0 ω_u ⟨t.val + 1, by omega⟩ i
                  rw [hrel]
                  exact mul_nonneg (huv_rel (t.val + 1) (le_refl _) i).1
                    (le_trans (by positivity) (hchi_t i).1)
                have hu_pos : ∀ i, A i ≠ 0 → 0 < u_fix i := fun i hAi ↦ by
                  have hrel := (huv_rel (t.val + 1) (le_refl _) i).2.2
                  rw [← hu_u]
                  change 0 < approxQuadU θ θ₀ θ₁ p ε A w0 ω_u ⟨t.val + 1, by omega⟩ i
                  rw [hrel]
                  exact mul_pos ((huv_rel (t.val + 1) (le_refl _) i).2.1 hAi)
                    (lt_of_lt_of_le (by positivity) (hchi_t i).1)
                have hlo_uv : ∀ i, ((n : ℝ) ^ θ)⁻¹ * v_fix i ≤ u_fix i := fun i ↦ by
                  have hrel := (huv_rel (t.val + 1) (le_refl _) i).2.2
                  rw [← hu_u, ← hv_u]
                  change ((n : ℝ) ^ θ)⁻¹ *
                      approxQuadV θ θ₀ θ₁ p ε A w0 ω_u ⟨t.val + 1, by omega⟩ i ≤
                    approxQuadU θ θ₀ θ₁ p ε A w0 ω_u ⟨t.val + 1, by omega⟩ i
                  rw [hrel, mul_comm ((n : ℝ) ^ θ)⁻¹]
                  exact mul_le_mul_of_nonneg_left (hchi_t i).1
                    (huv_rel (t.val + 1) (le_refl _) i).1
                have hhi_uv : ∀ i, u_fix i ≤ (n : ℝ) ^ θ * v_fix i := fun i ↦ by
                  have hrel := (huv_rel (t.val + 1) (le_refl _) i).2.2
                  rw [← hu_u, ← hv_u]
                  change approxQuadU θ θ₀ θ₁ p ε A w0 ω_u ⟨t.val + 1, by omega⟩ i ≤
                    (n : ℝ) ^ θ * approxQuadV θ θ₀ θ₁ p ε A w0 ω_u ⟨t.val + 1, by omega⟩ i
                  rw [hrel, mul_comm ((n : ℝ) ^ θ)]
                  exact mul_le_mul_of_nonneg_left (hchi_t i).2
                    (huv_rel (t.val + 1) (le_refl _) i).1
                have hτ'_ge : ∀ i, leverageScore M_v i ≤ τ' i := fun i ↦ by
                  have h1 := leverageScore_weighted_le_sq_mul_nonneg hA hu_nn hv_nn hu_pos hv_pos
                    (Real.one_le_rpow hn1 hθ.le) hlo_uv hhi_uv i
                  have hsq : ((n : ℝ) ^ θ) ^ 2 = (n : ℝ) ^ (2 * θ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
                  rw [hsq] at h1
                  exact le_trans h1 (mul_le_mul_of_nonneg_left (hC_u'.1 i) (by positivity))
                have hτ'_sum : ∑ i : Fin n, τ' i ≤ 8 * (n : ℝ) ^ e_exp * (d : ℝ) := by
                  dsimp only [τ']; rw [← Finset.mul_sum]
                  calc (n : ℝ) ^ (2 * θ) * ∑ i : Fin n, τ_c i
                      ≤ (n : ℝ) ^ (2 * θ) * (8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) :=
                        mul_le_mul_of_nonneg_left hC_u'.2.1 (by positivity)
                    _ = 8 * ((n : ℝ) ^ (2 * θ) * (n : ℝ) ^ (θ₀ + 3 * θ₁)) * (d : ℝ) := by ring
                    _ = 8 * (n : ℝ) ^ e_exp * (d : ℝ) := by
                        have hexp : 2 * θ + (θ₀ + 3 * θ₁) = e_exp := by dsimp only [e_exp]; ring
                        rw [← Real.rpow_add hn_pos, hexp]
                have hp0 : ∀ i, 0 ≤ p_s i := fun i ↦ by
                  dsimp only [p_s, τ']; rw [leverageSampleProb_eq]
                  exact le_min zero_le_one (div_nonneg (mul_nonneg (by positivity)
                    (coarseAlgEst_nonneg θ₀ θ₁ (p + 4) M_u ω_c i)) hα_pos.le)
                have hp1 : ∀ i, p_s i ≤ 1 := fun i ↦ by
                  dsimp only [p_s]; rw [leverageSampleProb_eq]; exact min_le_left _ _
                have hsamp := leverage_score_sampling_with_size (n := n) (d := d) hd M_v hτ'_ge
                  hε0 hε1 hδs_pos hδs_lt1
                have : IsProbabilityMeasure (bernoulliSampleMeasure p_s) := hsamp.2.1
                have hsub : bernoulliOfUniform p_s ⁻¹'
                    {S_bits : Fin n → Bool |
                      IsApproxLoewner ε ((leverageSampleDiag p_s S_bits * M_v)ᵀ *
                        (leverageSampleDiag p_s S_bits * M_v)) (M_vᵀ * M_v) ∧
                      ((Finset.univ.filter fun i : Fin n ↦ S_bits i = true).card : ℝ) ≤
                        2 * (∑ i : Fin n, τ' i) / α + Real.log (2 / δs)} ⊆
                    {u_s | (init, Function.update steps t (G, ω_c, u_s)) ∈ E} := by
                  intro u_s ⟨hlo, hsz⟩ _
                  have hMv_gram : M_vᵀ * M_v = weightedGram A v_fix :=
                    (weightedGram_eq_sqrt_transpose_mul A hv_nn).symm
                  rw [hMv_gram] at hlo
                  have hQeq : approxQuadQ θ θ₀ θ₁ p ε A w0
                      (init, Function.update steps t (G, ω_c, u_s)) t.succ =
                      (leverageSampleDiag p_s (bernoulliOfUniform p_s u_s) * M_v)ᵀ *
                        (leverageSampleDiag p_s (bernoulliOfUniform p_s u_s) * M_v) := by
                    rw [approxQuadQ_succ, hu_any u_s, hv_any u_s]
                    dsimp only
                    rw [Function.update_self]
                  have hopseq : approxQuadStepOps θ θ₀ θ₁ p ε A w0
                      (init, Function.update steps t (G, ω_c, u_s)) t.succ =
                      2 * d * d * d + 2 * d * d * k + 2 * n * d * k + 2 * n * k + n +
                      n * d + n + coarseAlgOps θ₀ θ₁ (p + 4) M_u ω_c + 2 * n +
                      activeCount (bernoulliOfUniform p_s u_s) *
                        ((2 * d * d + d) * (t.val + 1)) +
                      2 * activeCount (bernoulliOfUniform p_s u_s) * d * d := by
                    rw [approxQuadStepOps_succ, hu_any u_s]
                    dsimp only
                    rw [Function.update_self]
                  rw [hQeq, hv_any u_s, hopseq]
                  refine ⟨hlo, ?_⟩
                  have hac_le : (activeCount (bernoulliOfUniform p_s u_s) : ℝ) ≤ sampMax := by
                    rw [activeCount_eq]
                    refine le_trans hsz ?_
                    dsimp only [sampMax]
                    have hdiv : 2 * (∑ i : Fin n, τ' i) / α ≤
                        2 * (8 * (n : ℝ) ^ e_exp * (d : ℝ)) / α := by gcongr
                    linarith
                  have hcomb := approxQuad_step_ops_combine (k := k) hn2 hd1 hdn_r hT1_r hθ hθ₀
                    hθ₁ hp hε0 hε1 hCc_pos hlog2 hC_u'.2.2 hac_le
                  have ht_le_T : ((t.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast t.isLt
                  have hterm : (activeCount (bernoulliOfUniform p_s u_s) : ℝ) *
                      ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * ((t.val + 1 : ℕ) : ℝ)) ≤
                      (activeCount (bernoulliOfUniform p_s u_s) : ℝ) *
                        ((2 * (d : ℝ) ^ 2 + (d : ℝ)) * (T : ℝ)) := by gcongr
                  push_cast at hterm ⊢
                  linarith [hcomb, hterm,
                    show (d : ℝ) * (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 3 by ring,
                    show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
                refine le_trans ?_ (measureReal_mono hsub)
                rw [unitCubeMeasure_real_preimage_bernoulliOfUniform hp0 hp1]
                exact hsamp.2.2
              · dsimp only at hex
                push Not at hex
                have huniv : {b : Fin n → ℝ |
                    (ω_c, b) ∈ {cu | (init, Function.update steps t (G, cu)) ∈ E}} = Set.univ := by
                  ext u_s
                  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, E]
                  rintro ⟨h1, h2, h3⟩
                  exact absurd h3 (hex u_s h1 h2)
                rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
                linarith [hδs_pos]
          simpa only [zero_add, Set.mem_ofPred_eq] using hrew_c
      simpa only [zero_add, Set.mem_ofPred_eq] using hrew_G
  simpa only [zero_add] using hprob_t

/-! ### Section 2: Main guarantee for Algorithm 2 (`lem:approx-quadratic`, `main.tex:545-552`) -/

/-- **Lemma `lem:approx-quadratic` (`main.tex:545-552`)**:
Fix small exponents `θ > 0`, `θ₀ > 0`, `θ₁ > 0` and polynomial failure exponent `p ≥ 1`. Then there
exists a constant `C > 0` (depending only on `θ, θ₀, θ₁, p`) such that for every `n ≥ 2`,
`1 ≤ d ≤ n`, full-column-rank `A : Matrix (Fin n) (Fin d) ℝ`, nonnegative initial weights `w0`
strictly positive on nonzero rows of `A`, accuracy `ε ∈ (0, 1)`, and number of rounds `1 ≤ T` with
`(T : ℝ) ≤ blowUpConst θ (p + 4) * Real.log n`:
on `approxQuadMeasure`, with probability at least `1 - n^{-p}`:
1. For every `t : Fin (T + 1)`, `Q̃^(t)` is positive definite and satisfies
   `IsApproxLoewner ε Q̃^(t) (weightedGram A v^(t))`,
2. For every `t : Fin (T + 1)`, `v^(t)` is nonnegative, strictly positive on nonzero rows of `A`,
   and satisfies `v^(t)_i = w0_i * ∏_{j < t} a_iᵀ (Q̃^(j))⁻¹ a_i`, and
3. For every `t : Fin (T + 1)`, the round-`t` arithmetic operation count is at most
   `C * (n * d + n^{2θ + θ₀ + 3θ₁} * T * ε⁻² * d³ * log n)`
   (and hence also `≤ C * (n * d + n^{2θ + θ₀ + 3θ₁} * T * ε⁻² * d^{ω+1} * log n)`). -/
theorem approx_quadratic_guarantee {θ θ₀ θ₁ p : ℝ} (hθ : 0 < θ) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d T : ℕ} (_hn : 2 ≤ n) (_hd : 1 ≤ d) (_hdn : d ≤ n) (_hT : 1 ≤ T)
      (_hT_le : (T : ℝ) ≤ blowUpConst θ (p + 4) * Real.log (n : ℝ))
      {A : Matrix (Fin n) (Fin d) ℝ} (_hA : (Aᵀ * A).PosDef)
      {w0 : Fin n → ℝ} (_hw0_nn : ∀ i, 0 ≤ w0 i) (_hw0_pos : ∀ i, A i ≠ 0 → 0 < w0 i)
      {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1),
      let k := blowUpDof θ (p + 4)
      let r_c := coarseBranch θ₁ (p + 4)
      let k_c := blowUpDof θ₁ (p + 4 + 4)
      let L_c := coarseDepth θ₀
      let μ := approxQuadMeasure n d T k r_c k_c L_c
      IsProbabilityMeasure μ ∧
      1 - (n : ℝ) ^ (-p) ≤ μ.real {ω |
        (∀ t : Fin (T + 1),
          (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t).PosDef ∧
          IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t)
            (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω t)) ∧
          (∀ i : Fin n, 0 ≤ approxQuadV θ θ₀ θ₁ p ε A w0 ω t i) ∧
          (∀ i : Fin n, A i ≠ 0 → 0 < approxQuadV θ θ₀ θ₁ p ε A w0 ω t i) ∧
          (∀ i : Fin n, approxQuadV θ θ₀ θ₁ p ε A w0 ω t i =
            w0 i * ∏ j : Fin t.val,
              A i ⬝ᵥ ((approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨j.val, by omega⟩)⁻¹ *ᵥ A i))) ∧
        (∀ t : Fin (T + 1),
          (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t : ℝ) ≤
            C * ((n : ℝ) * (d : ℝ) +
              (n : ℝ) ^ (2 * θ + θ₀ + 3 * θ₁) * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 *
                Real.log (n : ℝ)))} := by
  classical
  rcases coarse_leverage_scores hθ₀ hθ₁ (show 1 ≤ p + 4 by linarith) with ⟨C_c, hCc_pos, hcoarse⟩
  set k : ℕ := blowUpDof θ (p + 4)
  set r_c : ℕ := coarseBranch θ₁ (p + 4)
  set k_c : ℕ := blowUpDof θ₁ (p + 4 + 4)
  set L_c : ℕ := coarseDepth θ₀
  set C_step : ℝ :=
    C_c + (4 * (k : ℝ) + 12) + (24 + 4 * (k : ℝ)) + 5 * (48 * (p + 7) + (p + 6))
  have hC_pos : 0 < C_step := by dsimp only [C_step]; positivity
  refine ⟨C_step, hC_pos, ?_⟩
  intro n d T hn hd hdn hT hT_le A hA w0 hw0_nn hw0_pos ε hε0 hε1
  dsimp only
  set μ := approxQuadMeasure n d T k r_c k_c L_c
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_approxQuadMeasure n d T k r_c k_c L_c
  refine ⟨hprob, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT_le_n : (T : ℝ) ≤ (n : ℝ) := by
    have hc1 := blowUpConst_le_one θ (p + 4)
    have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    calc (T : ℝ) ≤ blowUpConst θ (p + 4) * Real.log (n : ℝ) := hT_le
      _ ≤ 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hc1 hlog_nn
      _ ≤ (n : ℝ) := by linarith
  set δs : ℝ := (n : ℝ) ^ (-(p + 4))
  have hδs_pos : 0 < δs := Real.rpow_pos_of_pos hn_pos _
  set e_exp : ℝ := 2 * θ + θ₀ + 3 * θ₁
  have hcoarse_M : ∀ M : Matrix (Fin n) (Fin d) ℝ, _ := fun M ↦ (hcoarse hn hd hdn M).2
  have hInit := approxQuad_init_prob (T := T) hn hd hdn hT hθ hθ₀ hθ₁ hp hε0 hε1 hCc_pos
    hcoarse_M A hw0_nn
  have hChi := approxQuad_chisq_prob (T := T) hn hd θ θ₀ θ₁ p ε hθ hT_le A w0
  have hCoarse : ∀ t : Fin T, _ := fun t ↦
    approxQuad_coarse_prob (T := T) (θ := θ) (ε := ε) hcoarse_M A w0 t
  let InitGood : Set (ApproxQuadSpace n d T k r_c k_c L_c) :=
    {ω | IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω 0) (weightedGram A w0) ∧
      (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω 0 : ℝ) ≤
        C_step * ((n : ℝ) * (d : ℝ) +
          (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ))}
  let ChiSqGood : Set (ApproxQuadSpace n d T k r_c k_c L_c) :=
    ⋂ (i : Fin n) (t : Fin T),
      {ω | ((n : ℝ) ^ θ)⁻¹ ≤ ∏ j : Fin (t.val + 1),
          approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω ∧
        ∏ j : Fin (t.val + 1),
          approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i ⟨j.val, by omega⟩ ω ≤ (n : ℝ) ^ θ}
  let CoarseGood : Fin T → Set (ApproxQuadSpace n d T k r_c k_c L_c) := fun t ↦
    {ω |
      let M_u := Matrix.diagonal (fun i ↦ Real.sqrt
        (approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ i)) * A
      let ω_c := (ω.2 t).2.1
      (∀ i : Fin n, leverageScore M_u i ≤ coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c i) ∧
      (∑ i : Fin n, coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c i ≤
        8 * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ)) ∧
      (coarseAlgOps θ₀ θ₁ (p + 4) M_u ω_c : ℝ) ≤
        C_c * ((n : ℝ) * (d : ℝ) +
          (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ))}
  let SampImplGood : Fin T → Set (ApproxQuadSpace n d T k r_c k_c L_c) := fun t ↦
    {ω |
      ((∀ (s : ℕ) (hs : s ≤ t.val),
        (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩).PosDef ∧
        IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩)
          (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩))) ∧
        ω ∈ ChiSqGood ∧ ω ∈ CoarseGood t) →
      (IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t.succ)
        (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω t.succ)) ∧
      (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t.succ : ℝ) ≤
        C_step * ((n : ℝ) * (d : ℝ) +
          (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ)))}
  have hSamp : ∀ t : Fin T, MeasurableSet (SampImplGood t) ∧ 1 - δs ≤ μ.real (SampImplGood t) :=
    fun t ↦ approxQuad_samp_prob hn hd hdn hT hθ hθ₀ hθ₁ hp hε0 hε1 hCc_pos hA hw0_nn hw0_pos
      t ChiSqGood (CoarseGood t) hChi.1 (hCoarse t).1
      (fun ω hω i ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hω i) t) (fun _ hω ↦ hω)
  set AllCoarse : Set (ApproxQuadSpace n d T k r_c k_c L_c) := ⋂ t : Fin T, CoarseGood t
  set AllSamp : Set (ApproxQuadSpace n d T k r_c k_c L_c) := ⋂ t : Fin T, SampImplGood t
  have hAC_m : MeasurableSet AllCoarse := MeasurableSet.iInter fun t ↦ (hCoarse t).1
  have hAS_m : MeasurableSet AllSamp := MeasurableSet.iInter fun t ↦ (hSamp t).1
  have hAC_prob : 1 - (T : ℝ) * δs ≤ μ.real AllCoarse := by
    have h := prob_iInter_fin_ge (μ := μ) CoarseGood (fun t ↦ (hCoarse t).1)
      (fun t ↦ (hCoarse t).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hAS_prob : 1 - (T : ℝ) * δs ≤ μ.real AllSamp := by
    have h := prob_iInter_fin_ge (μ := μ) SampImplGood (fun t ↦ (hSamp t).1) (fun t ↦ (hSamp t).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  set GoodAll := InitGood ∩ (ChiSqGood ∩ (AllCoarse ∩ AllSamp))
  have hGoodAll_prob : 1 - (2 * δs + (n : ℝ) * (T : ℝ) * δs + (T : ℝ) * δs + (T : ℝ) * δs) ≤
      μ.real GoodAll := by
    have hI2 : 1 - 2 * δs ≤ μ.real InitGood := hInit.2
    have hC2 : 1 - (n : ℝ) * (T : ℝ) * δs ≤ μ.real ChiSqGood := hChi.2
    have h12 := probReal_inter_sub_ge hAC_m hAS_m hAC_prob hAS_prob
    have h123 := probReal_inter_sub_ge hChi.1 (hAC_m.inter hAS_m) hC2 h12
    have h1234 := probReal_inter_sub_ge hInit.1 (hChi.1.inter (hAC_m.inter hAS_m)) hI2 h123
    linarith
  have hfail_le : 2 * δs + (n : ℝ) * (T : ℝ) * δs + (T : ℝ) * δs + (T : ℝ) * δs ≤
      (n : ℝ) ^ (-p) := by
    have hcoeff : 2 + (n : ℝ) * (T : ℝ) + 2 * (T : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
      have hnT : (n : ℝ) * (T : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h4n2 : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have hsq : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [show (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
      have hn4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 := by norm_cast
      rw [hn4]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hδs_pos.le
    have hcomb : (n : ℝ) ^ (4 : ℝ) * δs = (n : ℝ) ^ (-p) := by
      dsimp only [δs]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    linarith
  have hsub_final : GoodAll ⊆ {ω |
      (∀ t : Fin (T + 1),
        (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t).PosDef ∧
        IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t)
          (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω t)) ∧
        (∀ i : Fin n, 0 ≤ approxQuadV θ θ₀ θ₁ p ε A w0 ω t i) ∧
        (∀ i : Fin n, A i ≠ 0 → 0 < approxQuadV θ θ₀ θ₁ p ε A w0 ω t i) ∧
        (∀ i : Fin n, approxQuadV θ θ₀ θ₁ p ε A w0 ω t i =
          w0 i * ∏ j : Fin t.val,
            A i ⬝ᵥ ((approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨j.val, by omega⟩)⁻¹ *ᵥ A i))) ∧
      (∀ t : Fin (T + 1),
        (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t : ℝ) ≤
          C_step * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ)))} := by
    intro ω ⟨hI, hChi_ω, hAC, hAS⟩
    have hrec : ∀ (t : ℕ) (ht : t ≤ T),
        (∀ (s : ℕ) (hs : s ≤ t),
          (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩).PosDef ∧
          IsApproxLoewner ε (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩)
            (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨s, by omega⟩))) ∧
        (∀ i : Fin n, 0 ≤ approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨t, by omega⟩ i) ∧
        (∀ i : Fin n, A i ≠ 0 → 0 < approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨t, by omega⟩ i) ∧
        (approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω ⟨t, by omega⟩ : ℝ) ≤
          C_step * ((n : ℝ) * (d : ℝ) +
            (n : ℝ) ^ e_exp * (T : ℝ) * ε ^ (-2 : ℤ) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hW0_pd : (weightedGram A w0).PosDef :=
          posDef_weightedGram_of_nonzero hA hw0_nn hw0_pos
        have hQ0_pd : (approxQuadQ θ θ₀ θ₁ p ε A w0 ω 0).PosDef :=
          (hI.1.inv_bounds hε0.le hε1 hW0_pd).1
        have hV0 : approxQuadV θ θ₀ θ₁ p ε A w0 ω ⟨0, by omega⟩ = w0 :=
          approxQuadV_zero θ θ₀ θ₁ p ε A w0 ω
        refine ⟨fun s hs ↦ ?_, ?_, ?_, hI.2⟩
        · have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
          subst hs0
          rw [hV0]
          exact ⟨hQ0_pd, hI.1⟩
        · rw [hV0]; exact hw0_nn
        · rw [hV0]; exact hw0_pos
      | succ t ih =>
        intro ht
        obtain ⟨hInv_t, hv_nn_t, hv_pos_t, _⟩ := ih (Nat.le_of_succ_le ht)
        let tfin : Fin T := ⟨t, ht⟩
        have hC_t : ω ∈ CoarseGood tfin := Set.mem_iInter.mp hAC tfin
        have hS_t := Set.mem_iInter.mp hAS tfin ⟨hInv_t, hChi_ω, hC_t⟩
        have hQt_pd : (approxQuadQ θ θ₀ θ₁ p ε A w0 ω tfin.castSucc).PosDef :=
          (hInv_t t (le_refl t)).1
        have hv_nn_next : ∀ i : Fin n, 0 ≤ approxQuadV θ θ₀ θ₁ p ε A w0 ω tfin.succ i := fun i ↦ by
          rw [approxQuadV_succ]
          exact mul_nonneg (hv_nn_t i)
            (by simpa using
              (Matrix.posSemidef_covariancePseudoInverse _).dotProduct_mulVec_nonneg _)
        have hv_pos_next : ∀ i : Fin n, A i ≠ 0 →
            0 < approxQuadV θ θ₀ θ₁ p ε A w0 ω tfin.succ i := fun i hAi ↦ by
          rw [approxQuadV_succ, Matrix.covariancePseudoInverse_of_posDef hQt_pd]
          exact mul_pos (hv_pos_t i hAi)
            (by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hQt_pd.inv).2 hAi)
        have hWnext_pd : (weightedGram A (approxQuadV θ θ₀ θ₁ p ε A w0 ω tfin.succ)).PosDef :=
          posDef_weightedGram_of_nonzero hA hv_nn_next hv_pos_next
        have hQnext_pd : (approxQuadQ θ θ₀ θ₁ p ε A w0 ω tfin.succ).PosDef :=
          (hS_t.1.inv_bounds hε0.le hε1 hWnext_pd).1
        refine ⟨fun s hs ↦ ?_, hv_nn_next, hv_pos_next, hS_t.2⟩
        by_cases hst : s ≤ t
        · exact hInv_t s hst
        · have heq : s = t + 1 := by omega
          subst heq
          exact ⟨hQnext_pd, hS_t.1⟩
    refine ⟨fun t ↦ ?_, fun t ↦ (hrec t.val (Nat.le_of_lt_succ t.isLt)).2.2.2⟩
    have ht_all := hrec t.val (Nat.le_of_lt_succ t.isLt)
    have hInv_t := ht_all.1
    refine ⟨(hInv_t t.val (le_refl _)).1, (hInv_t t.val (le_refl _)).2, ht_all.2.1, ht_all.2.2.1,
      fun i ↦ ?_⟩
    have hprod := approxQuadV_eq_prod θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt) i
    rw [approxQuadV_eq_state, hprod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_pd : (approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨j.val, by omega⟩).PosDef :=
      (hInv_t j.val (Nat.le_of_lt j.isLt)).1
    rw [Matrix.covariancePseudoInverse_of_posDef hj_pd]
  exact le_trans (by linarith [hfail_le]) (le_trans hGoodAll_prob (measureReal_mono hsub_final))

end

end Papers.arxiv_2501_01801
