module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PerceptronStage1

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 1.1: Differentially Private Rescaled Perceptron (`thm:perceptron-guarantee`)

This module completes the end-to-end proof of **Theorem 1.1** (`thm:perceptron-guarantee`,
`main.tex:141-149`) on top of the Stage 1 adaptive Gaussian chain in `PerceptronStage1`:

* **Markov failure-budget analysis (`stage1Measure_good_prob`)**: bounds the expected number of
  bad epochs across `τ = ⌈120 d log(2 / ρ₀)⌉ + 1` adaptive epochs by `4 τ p = τ β / (500 d)`,
  yielding fewer than `τ / (200 d)` bad epochs with probability at least `1 - 2 β / 5`.
* **Stage 2 conditional `AboveThreshold` (`stage2Kernel`)**: selects the first iterate `(k, t)`
  whose negative violation count `-m(A_k, x⁽ᵗ⁾)` exceeds `-(ν + (3 / 2) s_AT)` with pure
  `(ε / 2, 0)`-DP, composing with Stage 1 via `MeasDifferentiallyPrivate.compProd` for `(ε, δ)`-DP
  and post-processing via `extractSolution` into a nonzero solution `x ≠ 0`.

## Main definitions

* `privatePerceptronMainMechanism`: end-to-end `(ε, δ)`-DP solver for positive-margin homogeneous
  linear programs.

## Main results

* `privatePerceptronMain_dp`: `(ε, δ)`-differential privacy of `privatePerceptronMainMechanism`.
* `privatePerceptronMain_utility`: high-probability violation bound `percNu + 3 * percSAT`.
* `theorem_1_1_perceptron_guarantee`: **Theorem 1.1** (`thm:perceptron-guarantee`) on `(0, 1]`.
* `theorem_1_1_perceptron_guarantee_literal`: literal Theorem 1.1 bound on `ρ₀, β, δ ≤ 1 / 2`.
* `theorem_1_1_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness (`d = 2`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

public section

namespace Papers.arxiv_2507_10946

/-! ### Stage 1 Markov Failure Budget -/

/-- Observable bad-epoch predicate: all `T` iterates stay above threshold `ν`, yet the epoch fails
the sufficient conditions of `selectRescalingVector_good` / `avg_update_length_bound`. -/
private def BadEpoch {d T S : ℕ} (ν : ℝ) (A : HomogeneousLP d) (out : EpochOut d T S) : Prop :=
  (∀ t : Fin T, ν ≤ (mCount A (xCur out.1 t) : ℝ)) ∧
  ¬ (‖(T : ℝ)⁻¹ • ∑ t : Fin T, uAvgSafe A ν (xCur out.1 t)‖ ≤ 11 / Real.sqrt T ∧
     (∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
       ‖rescalingDirectionSafe A ν (xCur out.1) (out.2.1 s)‖) ∧
     (∀ s : Fin S, ‖out.2.2 s - rescalingDirectionSafe A ν (xCur out.1) (out.2.1 s)‖ ≤
       (16 * Real.sqrt Real.pi * d)⁻¹))

/-- Measurability of `{p : (Fin k → EpochOut) × EpochOut | BadEpoch ν (histLP A p.1) p.2}`. -/
private theorem measurableSet_badEpoch {d T S k : ℕ} (ν : ℝ) (A : HomogeneousLP d) :
    MeasurableSet {p : (Fin k → EpochOut d T S) × EpochOut d T S |
      BadEpoch ν (histLP A p.1) p.2} := by
  let P := (Fin k → EpochOut d T S) × EpochOut d T S
  have hxt : ∀ t : Fin T, Measurable (fun p : P ↦ xCur p.2.1 t) := fun t ↦
    (measurable_xCur t).comp (measurable_fst.comp measurable_snd)
  have h1 : MeasurableSet
      {p : P | ∀ t : Fin T, ν ≤ (mCount (histLP A p.1) (xCur p.2.1 t) : ℝ)} := by
    have heq : {p : P | ∀ t : Fin T, ν ≤ (mCount (histLP A p.1) (xCur p.2.1 t) : ℝ)} =
        ⋂ t : Fin T, {p : P | ν ≤ (mCount (histLP A p.1) (xCur p.2.1 t) : ℝ)} := by ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun t ↦
      measurableSet_le measurable_const (measurable_mCount_hist A measurable_fst (hxt t))
  have h2a : MeasurableSet {p : P |
      ‖(T : ℝ)⁻¹ • ∑ t : Fin T, uAvgSafe (histLP A p.1) ν (xCur p.2.1 t)‖ ≤
        11 / Real.sqrt T} := by
    refine measurableSet_le ?_ measurable_const
    refine continuous_norm.measurable.comp ((measurable_const_smul (T : ℝ)⁻¹).comp ?_)
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      measurable_uAvgSafe_hist A ν measurable_fst (hxt t)
  have hdir : ∀ s : Fin S, Measurable (fun p : P ↦
      rescalingDirectionSafe (histLP A p.1) ν (xCur p.2.1) (p.2.2.1 s)) := fun s ↦
    measurable_rescalingDirectionSafe_hist A ν measurable_fst hxt
      ((measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h2b : MeasurableSet {p : P | ∃ s : Fin S,
      (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
        ‖rescalingDirectionSafe (histLP A p.1) ν (xCur p.2.1) (p.2.2.1 s)‖} := by
    have heq : {p : P | ∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
        ‖rescalingDirectionSafe (histLP A p.1) ν (xCur p.2.1) (p.2.2.1 s)‖} =
        ⋃ s : Fin S, {p : P | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
          ‖rescalingDirectionSafe (histLP A p.1) ν (xCur p.2.1) (p.2.2.1 s)‖} := by ext p; simp
    rw [heq]
    exact MeasurableSet.iUnion fun s ↦
      measurableSet_le measurable_const (continuous_norm.measurable.comp (hdir s))
  have h2c : MeasurableSet {p : P | ∀ s : Fin S,
      ‖p.2.2.2 s - rescalingDirectionSafe (histLP A p.1) ν (xCur p.2.1) (p.2.2.1 s)‖ ≤
        (16 * Real.sqrt Real.pi * d)⁻¹} := by
    have heq : {p : P | ∀ s : Fin S,
        ‖p.2.2.2 s - rescalingDirectionSafe (histLP A p.1) ν (xCur p.2.1) (p.2.2.1 s)‖ ≤
          (16 * Real.sqrt Real.pi * d)⁻¹} =
        ⋂ s : Fin S, {p : P |
          ‖p.2.2.2 s - rescalingDirectionSafe (histLP A p.1) ν (xCur p.2.1) (p.2.2.1 s)‖ ≤
            (16 * Real.sqrt Real.pi * d)⁻¹} := by ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      measurableSet_le (continuous_norm.measurable.comp
        (((measurable_pi_apply s).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))).sub (hdir s)))
        measurable_const
  exact h1.inter (h2a.inter (h2b.inter h2c)).compl

/-- Single-epoch failure probability bound: for any nonzero-row LP `A`,
`Pr_{ω ~ epochNoise}[BadEpoch ν A (epochDet A ν ω)] ≤ 4 p`. -/
private theorem prob_badEpoch_le {d T S : ℕ} (hd : 0 < d) (hT : 0 < T)
    (A : HomogeneousLP d) (hA_nz : ∀ a ∈ A, a ≠ 0)
    {p σ θ ν : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hσ : 0 < σ) (hθ : 0 < θ) (hν1 : 1 ≤ ν)
    (hσ1 : σ * Real.sqrt (2 * Real.log (4 * (T : ℝ) / p)) ≤ 1 / 2)
    (hσ2 : 5 * σ ^ 2 * (d : ℝ) * Real.log (4 * (T : ℝ) / p) ≤
      1 / Real.log (4 * (T : ℝ) / p))
    (hS : 200 * Real.log (2 / p) ≤ S)
    (hθ_ub : 5 * θ ^ 2 * (d : ℝ) * max 1 (Real.log (2 * (S : ℝ) / p)) ≤
      (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2) :
    (epochNoiseMeasure d T S σ θ).real {ω | BadEpoch ν A (epochDet A ν ω)} ≤ 4 * p := by
  have hν : 0 < ν := lt_of_lt_of_le zero_lt_one hν1
  set μη := Measure.pi fun _ : Fin T ↦ gaussianNoise d σ
  set μr := (Measure.pi fun _ : Fin S ↦ gaussianNoise d 1).prod
    (Measure.pi fun _ : Fin S ↦ gaussianNoise d θ)
  let B1 : Set (Fin T → EuclideanSpace ℝ (Fin d)) :=
    {η | ¬ (‖(T : ℝ)⁻¹ • ∑ t : Fin T,
      uAvgSafe A ν (perceptronIterateGen (uAvgSafe A ν) η t.1)‖ ≤ 11 / Real.sqrt T)}
  have hB1_meas : MeasurableSet B1 := by
    have hsum : Measurable (fun η : Fin T → EuclideanSpace ℝ (Fin d) ↦
        ∑ t : Fin T, uAvgSafe A ν (perceptronIterateGen (uAvgSafe A ν) η t.1)) :=
      Finset.measurable_sum Finset.univ fun t _ ↦
        (measurable_uAvgSafe A ν).comp
          (measurable_perceptronIterateGen (measurable_uAvgSafe A ν) t.1)
    exact MeasurableSet.compl (measurableSet_le
      (continuous_norm.measurable.comp ((measurable_const_smul (T : ℝ)⁻¹).comp hsum))
      measurable_const)
  have hB1_le : μη.real B1 ≤ 3 * p := by
    have hgood := avg_update_length_bound hd hT hp0 hp1 hσ
      (measurable_uAvgSafe A ν) (norm_uAvgSafe_le_one A hν) (inner_self_uAvgSafe_nonpos A hν)
      hσ1 hσ2
    have hcompl : B1 = {η : Fin T → EuclideanSpace ℝ (Fin d) |
        ‖(T : ℝ)⁻¹ • ∑ t : Fin T,
          uAvgSafe A ν (perceptronIterateGen (uAvgSafe A ν) η t.1)‖ ≤ 11 / Real.sqrt T}ᶜ := rfl
    rw [hcompl, probReal_compl_eq_one_sub (by simpa [hcompl] using hB1_meas.compl)]
    linarith
  let B2 : Set (EpochNoise d T S) :=
    {ω | (∀ t : Fin T, ν ≤ (mCount A (perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) : ℝ)) ∧
      ¬ ((∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
          ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1)
            (ω.2.1 s)‖) ∧
        ∀ s : Fin S, ‖ω.2.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹)}
  have hsub : {ω | BadEpoch ν A (epochDet A ν ω)} ⊆ (B1 ×ˢ Set.univ) ∪ B2 := by
    intro ω hω
    by_cases hη : ω.1 ∈ B1
    · exact Or.inl ⟨hη, trivial⟩
    · right
      obtain ⟨hm, hnot⟩ := hω
      have hm' : ∀ t : Fin T, ν ≤ (mCount A (perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) : ℝ) :=
        fun t ↦ by simpa [epochDet_fst, xCur_perceptronIterateGen] using hm t
      refine ⟨hm', fun ⟨hgs, hγs⟩ ↦ hnot ⟨?_, ?_, ?_⟩⟩
      · have hη' : ‖(T : ℝ)⁻¹ • ∑ t : Fin T,
            uAvgSafe A ν (perceptronIterateGen (uAvgSafe A ν) ω.1 t.1)‖ ≤ 11 / Real.sqrt T :=
          not_not.mp hη
        simpa [epochDet_fst, xCur_perceptronIterateGen] using hη'
      · obtain ⟨s, hs⟩ := hgs
        refine ⟨s, ?_⟩
        have hxs : xCur (epochDet A ν ω).1 =
            fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1 := by
          funext t; exact xCur_perceptronIterateGen (uAvgSafe A ν) ω.1 t
        have heq : rescalingDirectionSafe A ν (xCur (epochDet A ν ω).1) ((epochDet A ν ω).2.1 s) =
            rescalingDirection A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1)
              (ω.2.1 s) := by
          rw [hxs]
          exact rescalingDirectionSafe_eq_rescalingDirection A _ hm' (ω.2.1 s)
        rwa [heq]
      · intro s
        have hsub0 : (epochDet A ν ω).2.2 s -
            rescalingDirectionSafe A ν (xCur (epochDet A ν ω).1) ((epochDet A ν ω).2.1 s) =
            ω.2.2 s := by simp [epochDet_snd_snd, epochDet_snd_fst]
        rw [hsub0]
        exact hγs s
  have hB2_meas : MeasurableSet B2 := by
    have hm1 : MeasurableSet {ω : EpochNoise d T S |
        ∀ t : Fin T, ν ≤ (mCount A (perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) : ℝ)} := by
      have heq : {ω : EpochNoise d T S |
          ∀ t : Fin T, ν ≤ (mCount A (perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) : ℝ)} =
          ⋂ t : Fin T, {ω : EpochNoise d T S |
            ν ≤ (mCount A (perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) : ℝ)} := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun t ↦ measurableSet_le measurable_const
        ((measurable_mCount A).comp
          ((measurable_perceptronIterateGen (measurable_uAvgSafe A ν) t.1).comp measurable_fst))
    have hdir : ∀ s : Fin S, Measurable (fun ω : EpochNoise d T S ↦
        rescalingDirection A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1)
          (ω.2.1 s)) := by
      intro s
      have hxs : ∀ t : Fin T, Measurable (fun ω : EpochNoise d T S ↦
          perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) := fun t ↦
        (measurable_perceptronIterateGen (measurable_uAvgSafe A ν) t.1).comp measurable_fst
      have hwt : ∀ a : EuclideanSpace ℝ (Fin d), Measurable (fun ω : EpochNoise d T S ↦
          rowWeight A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) a) := by
        intro a
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
        have hset : MeasurableSet {ω : EpochNoise d T S |
            ⟪normalizeVec a, perceptronIterateGen (uAvgSafe A ν) ω.1 t.1⟫ ≤ 0} :=
          measurableSet_le ((continuous_const.inner continuous_id).measurable.comp (hxs t))
            measurable_const
        exact Measurable.ite hset ((measurable_mCount A).comp (hxs t)).inv measurable_const
      have hL : ∀ L : HomogeneousLP d, Measurable (fun ω : EpochNoise d T S ↦
          ((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, ω.2.1 s⟫)).map
            fun a ↦ rowWeight A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) a •
              normalizeVec a).sum) := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih =>
          have hst : (fun ω : EpochNoise d T S ↦
              (((a :: tl).filter fun b ↦ decide (0 ≤ ⟪normalizeVec b, ω.2.1 s⟫)).map
                fun b ↦ rowWeight A
                  (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) b •
                  normalizeVec b).sum) =
              fun ω ↦ (if 0 ≤ ⟪normalizeVec a, ω.2.1 s⟫ then
                  rowWeight A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) a •
                    normalizeVec a
                else 0) +
                ((tl.filter fun b ↦ decide (0 ≤ ⟪normalizeVec b, ω.2.1 s⟫)).map
                  fun b ↦ rowWeight A
                    (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1) b •
                    normalizeVec b).sum := by
            funext ω; simp only [List.filter_cons]
            by_cases h : 0 ≤ ⟪normalizeVec a, ω.2.1 s⟫ <;> simp [h]
          rw [hst]
          have hset : MeasurableSet {ω : EpochNoise d T S | 0 ≤ ⟪normalizeVec a, ω.2.1 s⟫} :=
            measurableSet_le measurable_const
              ((continuous_const.inner continuous_id).measurable.comp
                ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))
          exact (Measurable.ite hset ((hwt a).smul measurable_const) measurable_const).add ih
      exact hL A
    have hm2a : MeasurableSet {ω : EpochNoise d T S | ∃ s : Fin S,
        (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
          ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1)
            (ω.2.1 s)‖} := by
      have heq : {ω : EpochNoise d T S | ∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
          ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1)
            (ω.2.1 s)‖} =
          ⋃ s : Fin S, {ω : EpochNoise d T S | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
            ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) ω.1 t.1)
              (ω.2.1 s)‖} := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iUnion fun s ↦
        measurableSet_le measurable_const (continuous_norm.measurable.comp (hdir s))
    have hm2b : MeasurableSet {ω : EpochNoise d T S |
        ∀ s : Fin S, ‖ω.2.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} := by
      have heq : {ω : EpochNoise d T S |
          ∀ s : Fin S, ‖ω.2.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} =
          ⋂ s : Fin S, {ω : EpochNoise d T S | ‖ω.2.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun s ↦
        measurableSet_le (continuous_norm.measurable.comp
          ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))) measurable_const
    exact hm1.inter (hm2a.inter hm2b).compl
  have hB2_le : (epochNoiseMeasure d T S σ θ).real B2 ≤ p := by
    rw [measureReal_def, epochNoiseMeasure_eq_prod, Measure.prod_apply hB2_meas]
    have hslice : ∀ η : Fin T → EuclideanSpace ℝ (Fin d),
        μr (Prod.mk η ⁻¹' B2) ≤ ENNReal.ofReal p := by
      intro η
      by_cases hm : ∀ t : Fin T, ν ≤ (mCount A (perceptronIterateGen (uAvgSafe A ν) η t.1) : ℝ)
      · have hm1 : ∀ t : Fin T, 1 ≤ mCount A (perceptronIterateGen (uAvgSafe A ν) η t.1) := by
          intro t; exact_mod_cast (hν1.trans (hm t))
        have hgood := rescaling_good_slice_prob hd hT A hA_nz
          (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) η t.1) hm1 hp0 hp1 hθ hS hθ_ub
        have hpre : Prod.mk η ⁻¹' B2 =
            {pair | (∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
              ‖rescalingDirection A (fun t : Fin T ↦ perceptronIterateGen (uAvgSafe A ν) η t.1)
                (pair.1 s)‖) ∧
              ∀ s : Fin S, ‖pair.2 s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹}ᶜ := by
          ext pair; simp [B2, hm]
        have hpre_meas : MeasurableSet (Prod.mk η ⁻¹' B2) := measurable_prodMk_left hB2_meas
        have hreal : μr.real (Prod.mk η ⁻¹' B2) ≤ p := by
          rw [hpre, probReal_compl_eq_one_sub (by simpa [hpre] using hpre_meas.compl)]
          linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top μr _)]
        exact ENNReal.ofReal_le_ofReal hreal
      · have hemp : Prod.mk η ⁻¹' B2 = ∅ := by ext pair; simp [B2, hm]
        rw [hemp, measure_empty]
        exact bot_le
    have hle : ∫⁻ η, μr (Prod.mk η ⁻¹' B2) ∂μη ≤ ENNReal.ofReal p := by
      calc ∫⁻ η, μr (Prod.mk η ⁻¹' B2) ∂μη
          ≤ ∫⁻ _, ENNReal.ofReal p ∂μη := lintegral_mono hslice
        _ = ENNReal.ofReal p := by simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hp0.le)
  calc (epochNoiseMeasure d T S σ θ).real {ω | BadEpoch ν A (epochDet A ν ω)}
      ≤ (epochNoiseMeasure d T S σ θ).real ((B1 ×ˢ Set.univ) ∪ B2) := measureReal_mono hsub
    _ ≤ (epochNoiseMeasure d T S σ θ).real (B1 ×ˢ Set.univ) +
          (epochNoiseMeasure d T S σ θ).real B2 := measureReal_union_le _ _
    _ = μη.real B1 + (epochNoiseMeasure d T S σ θ).real B2 := by
        rw [measureReal_def, epochNoiseMeasure_eq_prod, Measure.prod_prod, measure_univ, mul_one,
            ← measureReal_def]
    _ ≤ 3 * p + p := add_le_add hB1_le hB2_le
    _ = 4 * p := by ring

/-- Count of `BadEpoch` occurrences along a `k`-epoch transcript. -/
private noncomputable def badEpochCount {d T S k : ℕ} (ν : ℝ) (A : HomogeneousLP d)
    (tr : Fin k → EpochOut d T S) : ℝ := by
  classical
  exact ∑ j : Fin k,
    if BadEpoch ν (histLP A (fun r : Fin j.1 ↦ tr ⟨r.1, lt_trans r.2 j.2⟩)) (tr j) then
      (1 : ℝ)
    else 0

private theorem measurable_badEpochCount {d T S : ℕ} (ν : ℝ) (A : HomogeneousLP d) (k : ℕ) :
    Measurable (badEpochCount (T := T) (S := S) (k := k) ν A) := by
  classical
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hproj : Measurable (fun tr : Fin k → EpochOut d T S ↦
      ((fun r : Fin j.1 ↦ tr ⟨r.1, lt_trans r.2 j.2⟩), tr j)) :=
    (measurable_pi_iff.mpr fun r : Fin j.1 ↦
      measurable_pi_apply (⟨r.1, lt_trans r.2 j.2⟩ : Fin k)).prodMk (measurable_pi_apply j)
  exact Measurable.ite (hproj (measurableSet_badEpoch ν A)) measurable_const measurable_const

private theorem badEpochCount_nonneg {d T S k : ℕ} (ν : ℝ) (A : HomogeneousLP d)
    (tr : Fin k → EpochOut d T S) : 0 ≤ badEpochCount ν A tr := by
  classical
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num

private theorem badEpochCount_le_k {d T S k : ℕ} (ν : ℝ) (A : HomogeneousLP d)
    (tr : Fin k → EpochOut d T S) : badEpochCount ν A tr ≤ k := by
  classical
  calc badEpochCount ν A tr
      ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
    _ = k := by simp

/-- Expectation bound over `k` adaptive epochs: `𝔼[badEpochCount] ≤ k * (4 p)`. -/
private theorem integral_badEpochCount_le {d T S : ℕ} (hd : 0 < d) (hT : 0 < T)
    (A : HomogeneousLP d) (hA_nz : ∀ a ∈ A, a ≠ 0)
    {p σ θ ν : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hσ : 0 < σ) (hθ : 0 < θ) (hν1 : 1 ≤ ν)
    (hσ1 : σ * Real.sqrt (2 * Real.log (4 * (T : ℝ) / p)) ≤ 1 / 2)
    (hσ2 : 5 * σ ^ 2 * (d : ℝ) * Real.log (4 * (T : ℝ) / p) ≤
      1 / Real.log (4 * (T : ℝ) / p))
    (hS : 200 * Real.log (2 / p) ≤ S)
    (hθ_ub : 5 * θ ^ 2 * (d : ℝ) * max 1 (Real.log (2 * (S : ℝ) / p)) ≤
      (16 * Real.sqrt Real.pi * d)⁻¹ ^ 2) (k : ℕ) :
    ∫ tr, badEpochCount ν A tr ∂(stage1Measure T S σ θ ν A k) ≤ (k : ℝ) * (4 * p) := by
  classical
  induction k with
  | zero => simp [badEpochCount]
  | succ k ih =>
    have := isProbabilityMeasure_stage1Measure T S σ θ ν A k
    have := isProbabilityMeasure_stage1Measure T S σ θ ν A (k + 1)
    set μk := stage1Measure T S σ θ ν A k
    set μe := epochNoiseMeasure d T S σ θ
    have hmap := stage1Measure_succ_eq_map T S σ θ ν A k
    let stepFn : (Fin k → EpochOut d T S) × EpochNoise d T S → (Fin (k + 1) → EpochOut d T S) :=
      fun p ↦ Fin.snoc (α := fun _ ↦ EpochOut d T S) p.1 (epochDet (histLP A p.1) ν p.2)
    have hstep_meas : Measurable stepFn := measurable_epochStepFn A ν
    have hsplit : ∀ p : (Fin k → EpochOut d T S) × EpochNoise d T S,
        badEpochCount ν A (stepFn p) =
          badEpochCount ν A p.1 +
            if BadEpoch ν (histLP A p.1) (epochDet (histLP A p.1) ν p.2) then (1 : ℝ) else 0 := by
      intro p
      simp only [badEpochCount, Fin.sum_univ_castSucc, stepFn, Fin.snoc_last, Fin.val_last,
        Fin.val_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : Fin.snoc (α := fun _ ↦ EpochOut d T S) p.1
            (epochDet (histLP A p.1) ν p.2) j.castSucc = p.1 j := by simp
        have heq_sub : (fun r : Fin j.1 ↦
            Fin.snoc (α := fun _ ↦ EpochOut d T S) p.1 (epochDet (histLP A p.1) ν p.2)
              ⟨r.1, lt_trans r.2 (Nat.lt_succ_of_lt j.2)⟩) =
            fun r : Fin j.1 ↦ p.1 ⟨r.1, lt_trans r.2 j.2⟩ := by
          funext r
          have hlt : r.1 < k := lt_trans r.2 j.2
          exact Fin.snoc_castSucc (α := fun _ ↦ EpochOut d T S)
            (epochDet (histLP A p.1) ν p.2) p.1 ⟨r.1, hlt⟩
        exact if_congr (by rw [heq_sub, hj]) rfl rfl
      · have heq_k : (fun r : Fin k ↦
            Fin.snoc (α := fun _ ↦ EpochOut d T S) p.1 (epochDet (histLP A p.1) ν p.2)
              ⟨r.1, lt_trans r.2 (Nat.lt_succ_self k)⟩) = p.1 := by
          funext r
          exact Fin.snoc_castSucc (α := fun _ ↦ EpochOut d T S)
            (epochDet (histLP A p.1) ν p.2) p.1 r
        exact if_congr (by rw [heq_k]) rfl rfl
    have hbd_int : Integrable (badEpochCount (T := T) (S := S) (k := k + 1) ν A)
        (stage1Measure T S σ θ ν A (k + 1)) :=
      Integrable.of_bound (measurable_badEpochCount ν A (k + 1)).aestronglyMeasurable (k + 1 : ℝ)
        (Filter.Eventually.of_forall fun tr ↦ by
          rw [Real.norm_of_nonneg (badEpochCount_nonneg ν A tr)]
          simpa using badEpochCount_le_k ν A tr)
    rw [hmap, integral_map hstep_meas.aemeasurable (hmap ▸ hbd_int.aestronglyMeasurable)]
    simp_rw [hsplit]
    let f1 : (Fin k → EpochOut d T S) × EpochNoise d T S → ℝ := fun p ↦ badEpochCount ν A p.1
    let f2 : (Fin k → EpochOut d T S) × EpochNoise d T S → ℝ :=
      fun p ↦ if BadEpoch ν (histLP A p.1) (epochDet (histLP A p.1) ν p.2) then (1 : ℝ) else 0
    have hf1_int : Integrable f1 (μk.prod μe) :=
      Integrable.of_bound
        ((measurable_badEpochCount ν A k).comp measurable_fst).aestronglyMeasurable
        (k : ℝ) (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (badEpochCount_nonneg ν A p.1)]
          exact badEpochCount_le_k ν A p.1)
    have hf2_meas : Measurable f2 := by
      have hdet_eq : (fun p : (Fin k → EpochOut d T S) × EpochNoise d T S ↦
          epochDet (histLP A p.1) ν p.2) = fun p ↦ stepFn p (Fin.last k) := by
        funext p; simp [stepFn]
      have hm_det : Measurable (fun p : (Fin k → EpochOut d T S) × EpochNoise d T S ↦
          (p.1, epochDet (histLP A p.1) ν p.2)) :=
        measurable_fst.prodMk (hdet_eq ▸ (measurable_pi_apply (Fin.last k)).comp hstep_meas)
      exact Measurable.ite (hm_det (measurableSet_badEpoch ν A)) measurable_const measurable_const
    have hf2_int : Integrable f2 (μk.prod μe) :=
      Integrable.of_bound hf2_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [f2]; split_ifs <;> norm_num)
    rw [integral_add hf1_int hf2_int]
    have hterm1 : ∫ p, f1 p ∂(μk.prod μe) = ∫ tr, badEpochCount ν A tr ∂μk := by
      rw [integral_prod _ hf1_int]; simp [f1]
    have hterm2 : ∫ p, f2 p ∂(μk.prod μe) ≤ 4 * p := by
      rw [integral_prod _ hf2_int]
      have hpt : ∀ hist : Fin k → EpochOut d T S, ∫ ω, f2 (hist, ω) ∂μe ≤ 4 * p := by
        intro hist
        set S_h : Set (EpochNoise d T S) :=
          {ω | BadEpoch ν (histLP A hist) (epochDet (histLP A hist) ν ω)}
        have hS_h : MeasurableSet S_h := by
          have heq : S_h = (fun ω ↦ f2 (hist, ω)) ⁻¹' {1} := by ext ω; simp [S_h, f2]
          rw [heq]
          exact (hf2_meas.comp measurable_prodMk_left) (measurableSet_singleton 1)
        have hind : (fun ω ↦ f2 (hist, ω)) = S_h.indicator (1 : EpochNoise d T S → ℝ) := by
          funext ω
          by_cases h : ω ∈ S_h
          · rw [Set.indicator_of_mem h]
            dsimp only [S_h, Set.mem_ofPred_eq] at h
            simp [f2, h]
          · rw [Set.indicator_of_notMem h]
            dsimp only [S_h, Set.mem_ofPred_eq] at h
            simp [f2, h]
        rw [hind, integral_indicator_one hS_h]
        exact prob_badEpoch_le hd hT (histLP A hist) (applyRescalingsLP_nonzero _ hA_nz)
          hp0 hp1 hσ hθ hν1 hσ1 hσ2 hS hθ_ub
      calc ∫ hist, (∫ ω, f2 (hist, ω) ∂μe) ∂μk
          ≤ ∫ _hist, (4 * p) ∂μk :=
            integral_mono (hf2_int.integral_prod_left) (integrable_const (4 * p)) hpt
        _ = 4 * p := by simp
    rw [hterm1]
    push_cast
    linarith

/-- Markov-budget bound on Stage 1: for `p = β / (2000 d)`, fewer than `τ / (200 d)` epochs fail
`BadEpoch` with probability at least `1 - 2 β / 5`. -/
private theorem stage1Measure_good_prob {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A : HomogeneousLP d} (hA_nz : ∀ a ∈ A, a ≠ 0) :
    let T := percT d
    let S := percS d β
    let τ := percTau d ρ₀
    let σ := percSigma d β
    let θ := percTheta d β
    let ν := percNu d ρ₀ ε δ β
    1 - 2 * β / 5 ≤ (stage1Measure T S σ θ ν A τ).real
      {tr | badEpochCount ν A tr < (τ : ℝ) / (200 * (d : ℝ))} := by
  intro T S τ σ θ ν
  obtain ⟨hTpos, hp0, hp1, _, hTaupos, hσ0, hθ0, hν1, hSge, _⟩ :=
    percParams_pos hd hρ0 hρ1 hε0 hδ0 hδ1 hβ0 hβ1
  obtain ⟨hσ1, hσ2, hθ_ub⟩ := percParams_noise_conds hd hβ0 hβ1
  have := isProbabilityMeasure_stage1Measure T S σ θ ν A τ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hTaupos
  have hmeas_lt : MeasurableSet {tr : Fin τ → EpochOut d T S |
      badEpochCount ν A tr < (τ : ℝ) / (200 * (d : ℝ))} :=
    measurableSet_lt (measurable_badEpochCount ν A τ) measurable_const
  have hint : Integrable (badEpochCount (T := T) (S := S) (k := τ) ν A)
      (stage1Measure T S σ θ ν A τ) :=
    Integrable.of_bound (measurable_badEpochCount ν A τ).aestronglyMeasurable (τ : ℝ)
      (Filter.Eventually.of_forall fun tr ↦ by
        rw [Real.norm_of_nonneg (badEpochCount_nonneg ν A tr)]
        exact badEpochCount_le_k ν A tr)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (badEpochCount_nonneg (T := T) (S := S) (k := τ) ν A))
    hint ((τ : ℝ) / (200 * (d : ℝ)))
  have hexp := integral_badEpochCount_le hd hTpos A hA_nz hp0 hp1 hσ0 hθ0 hν1 hσ1 hσ2 hSge
    hθ_ub τ
  have hge_le : (stage1Measure T S σ θ ν A τ).real
      {tr | (τ : ℝ) / (200 * (d : ℝ)) ≤ badEpochCount ν A tr} ≤ 2 * β / 5 := by
    have hprod : ((τ : ℝ) / (200 * (d : ℝ))) *
        (stage1Measure T S σ θ ν A τ).real
          {tr | (τ : ℝ) / (200 * (d : ℝ)) ≤ badEpochCount ν A tr} ≤
        (τ : ℝ) * (4 * percP d β) := hmarkov.trans hexp
    have h4p : (τ : ℝ) * (4 * percP d β) =
        ((τ : ℝ) / (200 * (d : ℝ))) * (2 * β / 5) := by
      simp only [percP_eq_div]; field_simp; ring
    rw [h4p] at hprod
    exact le_of_mul_le_mul_left hprod (by positivity)
  have hcompl : {tr : Fin τ → EpochOut d T S |
      badEpochCount ν A tr < (τ : ℝ) / (200 * (d : ℝ))}ᶜ =
      {tr | (τ : ℝ) / (200 * (d : ℝ)) ≤ badEpochCount ν A tr} := by
    ext tr; simp [not_lt]
  have h1 := probReal_compl_eq_one_sub (μ := stage1Measure T S σ θ ν A τ) hmeas_lt
  rw [hcompl] at h1
  linarith

/-! ### Stage 2: Conditional AboveThreshold, Post-Processing & Theorem 1.1 -/

/-- Query stream `q tr idx A = -(mCount A_k x_{k,t} : ℝ)` indexed by `idx : Fin (τ * T)`. -/
private noncomputable def stage2Query {d τ T S : ℕ} (tr : Fin τ → EpochOut d T S)
    (idx : Fin (τ * T)) (A : HomogeneousLP d) : ℝ :=
  if hk : idx.1 / T < τ then
    if ht : idx.1 % T < T then
      -(mCount (histLP A (fun r : Fin (idx.1 / T) ↦ tr ⟨r.1, lt_trans r.2 hk⟩))
        (xCur (tr ⟨idx.1 / T, hk⟩).1 ⟨idx.1 % T, ht⟩) : ℝ)
    else 0
  else 0

private theorem measurable_stage2Query {d τ T S : ℕ} (A : HomogeneousLP d) (idx : Fin (τ * T)) :
    Measurable (fun tr : Fin τ → EpochOut d T S ↦ stage2Query tr idx A) := by
  unfold stage2Query
  split_ifs with hk ht
  · exact (measurable_mCount_hist A
      (measurable_pi_iff.mpr fun r : Fin (idx.1 / T) ↦
        measurable_pi_apply (⟨r.1, lt_trans r.2 hk⟩ : Fin τ))
      ((measurable_xCur ⟨idx.1 % T, ht⟩).comp
        (measurable_fst.comp (measurable_pi_apply (⟨idx.1 / T, hk⟩ : Fin τ))))).neg
  · exact measurable_const
  · exact measurable_const

private theorem stage2Query_sensitivity {d τ T S : ℕ} (tr : Fin τ → EpochOut d T S)
    (idx : Fin (τ * T)) {A A' : HomogeneousLP d} (hnb : ListNeighbor A A') :
    |stage2Query tr idx A - stage2Query tr idx A'| ≤ 1 := by
  unfold stage2Query
  split_ifs with hk ht
  · have hnb' := listNeighbor_applyRescalingsLP
      (ocsOfHist (fun r : Fin (idx.1 / T) ↦ tr ⟨r.1, lt_trans r.2 hk⟩)) hnb
    have hsens := mCount_sensitivity hnb' (xCur (tr ⟨idx.1 / T, hk⟩).1 ⟨idx.1 % T, ht⟩)
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
    exact hsens
  · simp
  · simp

/-- Joint measurability of `(tr, ω) ↦ aboveThresholdIndex (stage2Query tr) T_AT A ω`. -/
private theorem measurable_stage2Index {d τ T S : ℕ} (T_AT : ℝ) (A : HomogeneousLP d) :
    Measurable (fun p : (Fin τ → EpochOut d T S) × (ℝ × (Fin (τ * T) → ℝ)) ↦
      aboveThresholdIndex (stage2Query p.1) T_AT A p.2) := by
  classical
  let P := (Fin τ → EpochOut d T S) × (ℝ × (Fin (τ * T) → ℝ))
  let F : P → Option (Fin (τ * T)) := fun p ↦ aboveThresholdIndex (stage2Query p.1) T_AT A p.2
  have hlt : ∀ i : Fin (τ * T), MeasurableSet {p : P |
      stage2Query p.1 i A + p.2.2 i < T_AT + p.2.1} := fun i ↦
    measurableSet_lt (((measurable_stage2Query A i).comp measurable_fst).add
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
      (measurable_const.add (measurable_fst.comp measurable_snd))
  have hle : ∀ i : Fin (τ * T), MeasurableSet {p : P |
      T_AT + p.2.1 ≤ stage2Query p.1 i A + p.2.2 i} := fun i ↦
    measurableSet_le (measurable_const.add (measurable_fst.comp measurable_snd))
      (((measurable_stage2Query A i).comp measurable_fst).add
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have hfib : ∀ r : Option (Fin (τ * T)), MeasurableSet (F ⁻¹' {r}) := by
    intro r; cases r with
    | none =>
      have heq : F ⁻¹' {none} =
          ⋂ i : Fin (τ * T), {p : P | stage2Query p.1 i A + p.2.2 i < T_AT + p.2.1} := by
        ext p; simp [F, aboveThresholdIndex_eq_none_iff]
      rw [heq]; exact MeasurableSet.iInter hlt
    | some i =>
      have heq : F ⁻¹' {some i} =
          {p : P | T_AT + p.2.1 ≤ stage2Query p.1 i A + p.2.2 i} ∩
          ⋂ j : {j : Fin (τ * T) // j < i},
            {p : P | stage2Query p.1 j.1 A + p.2.2 j.1 < T_AT + p.2.1} := by
        ext p; simp [F, aboveThresholdIndex_eq_some_iff]
      rw [heq]; exact (hle i).inter (MeasurableSet.iInter fun j ↦ hlt j.1)
  intro s _
  have hun : F ⁻¹' s = ⋃ r ∈ (Set.univ.toFinset.filter (· ∈ s)), F ⁻¹' {r} := by
    ext p; simp
  rw [hun]
  exact Finset.measurableSet_biUnion _ fun r _ ↦ hfib r

/-- Stage 2 conditional AboveThreshold Markov kernel. -/
private noncomputable def stage2Kernel {d τ T S : ℕ} (T_AT ε : ℝ) (A : HomogeneousLP d) :
    Kernel (Fin τ → EpochOut d T S) (Option (Fin (τ * T))) :=
  (Kernel.id.compProd (Kernel.const _ (aboveThresholdNoise (τ * T) (ε / 2)))).map
    (fun p ↦ aboveThresholdIndex (stage2Query p.1) T_AT A p.2)

private theorem stage2Kernel_apply {d τ T S : ℕ} (T_AT : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A : HomogeneousLP d) (tr : Fin τ → EpochOut d T S) :
    stage2Kernel T_AT ε A tr =
      aboveThresholdMechanism (stage2Query tr) T_AT (ε / 2) A := by
  have := isProbabilityMeasure_aboveThresholdNoise (τ * T) (half_pos hε)
  ext s hs
  have hm := measurable_stage2Index (T := T) (S := S) (τ := τ) T_AT A
  rw [stage2Kernel, Kernel.map_apply' _ hm tr hs, Kernel.compProd_apply (hm hs)]
  simp only [Kernel.id_apply, Kernel.const_apply]
  rw [lintegral_dirac' _ (measurable_measure_prodMk_left (hm hs)),
      aboveThresholdMechanism_eq_map, Measure.map_apply (measurable_aboveThresholdIndex _ _ _) hs]
  rfl

private theorem isMarkovKernel_stage2Kernel {d τ T S : ℕ} (T_AT : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A : HomogeneousLP d) : IsMarkovKernel (stage2Kernel (T := T) (S := S) (τ := τ) T_AT ε A) := by
  have := isProbabilityMeasure_aboveThresholdNoise (τ * T) (half_pos hε)
  refine ⟨fun tr ↦ ?_⟩
  rw [stage2Kernel_apply T_AT hε A tr, aboveThresholdMechanism_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_aboveThresholdIndex _ _ _).aemeasurable).mpr inferInstance

/-- Post-processing extractor returning a nonzero vector `x ∈ ℝᵈ` from `(tr, idx?)`. -/
private noncomputable def extractSolution {d τ T S : ℕ} (hd : 0 < d) :
    (Fin τ → EpochOut d T S) × Option (Fin (τ * T)) → EuclideanSpace ℝ (Fin d)
  | (_, none) => EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  | (tr, some idx) =>
      let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      if hk : idx.1 / T < τ then
        if ht : idx.1 % T < T then
          let x := xCur (tr ⟨idx.1 / T, hk⟩).1 ⟨idx.1 % T, ht⟩
          by classical
          exact if x = 0 then e0 else
            applyRescalingsVec
              (ocsOfHist (fun r : Fin (idx.1 / T) ↦ tr ⟨r.1, lt_trans r.2 hk⟩)) x
        else e0
      else e0

/-- Measurability of a function on `X × Option (Fin m)` from measurability of its finite fibers. -/
private theorem measurable_prod_option_fin {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} {F : X × Option (Fin m) → Y}
    (hnone : Measurable fun x ↦ F (x, none))
    (hsome : ∀ i : Fin m, Measurable fun x ↦ F (x, some i)) :
    Measurable F := by
  intro s hs
  have hpre : F ⁻¹' s =
      (((fun x ↦ F (x, none)) ⁻¹' s) ×ˢ {none}) ∪
      ⋃ i : Fin m, (((fun x ↦ F (x, some i)) ⁻¹' s) ×ˢ {some i}) := by
    ext ⟨x, r⟩
    cases r with
    | none => simp
    | some i => simp
  rw [hpre]
  have hsing : ∀ i : Fin m, MeasurableSet ({some i} : Set (Option (Fin m))) := fun i ↦ by
    simpa [Set.image_singleton] using
      Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)
  exact ((hnone hs).prod Option.measurableSet_none).union
    (MeasurableSet.iUnion fun i ↦ (hsome i hs).prod (hsing i))

private theorem measurable_applyRescalingsVec_hist {d T S : ℕ} (k : ℕ) :
    Measurable (fun p : (Fin k → EpochOut d T S) × EuclideanSpace ℝ (Fin d) ↦
      applyRescalingsVec (ocsOfHist p.1) p.2) := by
  have hgen : ∀ (m : ℕ) (f : Fin m → (Fin k → EpochOut d T S) →
        Option (EuclideanSpace ℝ (Fin d))) (hf : ∀ j, Measurable (f j)),
      Measurable (fun p : (Fin k → EpochOut d T S) × EuclideanSpace ℝ (Fin d) ↦
        applyRescalingsVec (List.ofFn fun j ↦ f j p.1) p.2) := by
    intro m; induction m with
    | zero => intro f _; simpa [List.ofFn_zero, applyRescalingsVec_nil] using measurable_snd
    | succ m ih =>
      intro f hf
      have heq : (fun p : (Fin k → EpochOut d T S) × EuclideanSpace ℝ (Fin d) ↦
          applyRescalingsVec (List.ofFn fun j : Fin (m + 1) ↦ f j p.1) p.2) =
          fun p ↦ applyOptRescaleVec (f 0 p.1)
            (applyRescalingsVec (List.ofFn fun j : Fin m ↦ f j.succ p.1) p.2) := by
        funext p; rw [List.ofFn_succ, applyRescalingsVec_cons]
      rw [heq]
      exact (measurable_applyOptRescaleVec d).comp
        (((hf 0).comp measurable_fst).prodMk (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)))
  exact hgen k (fun j hist ↦ selectRescalingVector (hist j).2.2)
    (fun j ↦ measurable_selectRescalingVector.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j))))

private theorem measurable_extractSolution {d τ T S : ℕ} (hd : 0 < d) :
    Measurable (extractSolution (τ := τ) (T := T) (S := S) hd) := by
  classical
  refine measurable_prod_option_fin measurable_const fun idx ↦ ?_
  dsimp only [extractSolution]
  split_ifs with hk ht
  · have hx : Measurable (fun tr : Fin τ → EpochOut d T S ↦
        xCur (tr ⟨idx.1 / T, hk⟩).1 ⟨idx.1 % T, ht⟩) :=
      (measurable_xCur ⟨idx.1 % T, ht⟩).comp
        (measurable_fst.comp (measurable_pi_apply (⟨idx.1 / T, hk⟩ : Fin τ)))
    have hhist : Measurable (fun tr : Fin τ → EpochOut d T S ↦
        fun r : Fin (idx.1 / T) ↦ tr ⟨r.1, lt_trans r.2 hk⟩) :=
      measurable_pi_iff.mpr fun r : Fin (idx.1 / T) ↦
        measurable_pi_apply (⟨r.1, lt_trans r.2 hk⟩ : Fin τ)
    have hset : MeasurableSet {tr : Fin τ → EpochOut d T S |
        xCur (tr ⟨idx.1 / T, hk⟩).1 ⟨idx.1 % T, ht⟩ = 0} :=
      hx (measurableSet_singleton 0)
    exact Measurable.ite hset measurable_const
      ((measurable_applyRescalingsVec_hist (idx.1 / T)).comp (hhist.prodMk hx))
  · exact measurable_const
  · exact measurable_const

/-- End-to-end differentially private rescaled Perceptron solver for Theorem 1.1 (`d ≥ 1`). -/
noncomputable def privatePerceptronMainMechanism {d : ℕ} (hd : 0 < d) (ρ₀ ε δ β : ℝ)
    (A : HomogeneousLP d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((stage1Measure (percT d) (percS d β) (percSigma d β) (percTheta d β)
      (percNu d ρ₀ ε δ β) A (percTau d ρ₀)).compProd
    (stage2Kernel (percTAT d ρ₀ ε δ β) ε A)).map (extractSolution hd)

/-- `privatePerceptronMainMechanism` outputs a probability measure for valid parameters. -/
theorem isProbabilityMeasure_privatePerceptronMain {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hε0 : 0 < ε) (A : HomogeneousLP d) :
    IsProbabilityMeasure (privatePerceptronMainMechanism hd ρ₀ ε δ β A) := by
  have := isProbabilityMeasure_stage1Measure (percT d) (percS d β)
    (percSigma d β) (percTheta d β) (percNu d ρ₀ ε δ β) A (percTau d ρ₀)
  have := isMarkovKernel_stage2Kernel (T := percT d) (S := percS d β) (τ := percTau d ρ₀)
    (percTAT d ρ₀ ε δ β) hε0 A
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_extractSolution hd).aemeasurable).mpr inferInstance

/-- `(ε, δ)`-differential privacy of `privatePerceptronMainMechanism` on all homogeneous LPs. -/
theorem privatePerceptronMain_dp {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    MeasDifferentiallyPrivate ListNeighbor
      (privatePerceptronMainMechanism hd ρ₀ ε δ β) ε δ := by
  have h1 := stage1Measure_dp hd hρ0 hρ1 hε0 hε1 hδ0 hδ1 hβ0 hβ1
  have h2 : ∀ tr : Fin (percTau d ρ₀) → EpochOut d (percT d) (percS d β),
      MeasDifferentiallyPrivate ListNeighbor
        (fun A ↦ stage2Kernel (percTAT d ρ₀ ε δ β) ε A tr) (ε / 2) 0 := by
    intro tr
    have hAT := aboveThresholdMechanism_dp (Adj := ListNeighbor) (q := stage2Query tr)
      (percTAT d ρ₀ ε δ β) (half_pos hε0) (fun i _ _ hnb ↦ stage2Query_sensitivity tr i hnb)
    rw [measDifferentiallyPrivate_iff]
    intro A A' hnb S hS
    rw [stage2Kernel_apply _ hε0 A tr, stage2Kernel_apply _ hε0 A' tr]
    exact hAT.measure_le hnb hS
  have hcomp := MeasDifferentiallyPrivate.compProd hδ0.le le_rfl
    (fun A ↦ isProbabilityMeasure_stage1Measure _ _ _ _ _ A _)
    (fun A ↦ isMarkovKernel_stage2Kernel _ hε0 A) h1 h2
  have hpost := hcomp.map (measurable_extractSolution hd)
  rw [show ε / 2 + ε / 2 = ε by ring, add_zero] at hpost
  exact hpost

/-- Utility of `privatePerceptronMainMechanism`: with probability at least `1 - β`, outputs
`x ≠ 0` violating at most `percNu + 3 * percSAT` constraints. -/
theorem privatePerceptronMain_utility {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A : HomogeneousLP d} (hM : HasMargin A ρ₀) :
    1 - β ≤ (privatePerceptronMainMechanism hd ρ₀ ε δ β A).real
      {x | x ≠ 0 ∧ (violatedCount A x : ℝ) ≤
        percNu d ρ₀ ε δ β + 3 * percSAT d ρ₀ ε β} := by
  classical
  obtain ⟨hTpos, _, _, _, hTaupos, _, _, hν1, _, hTauge⟩ :=
    percParams_pos hd hρ0 hρ1 hε0 hδ0 hδ1 hβ0 hβ1
  set T := percT d
  set S := percS d β
  set τ := percTau d ρ₀
  set σ := percSigma d β
  set θ := percTheta d β
  set ν := percNu d ρ₀ ε δ β
  set sAT := percSAT d ρ₀ ε β
  set TAT := percTAT d ρ₀ ε δ β
  have := isProbabilityMeasure_stage1Measure T S σ θ ν A τ
  have := isProbabilityMeasure_aboveThresholdNoise (τ * T) (half_pos hε0)
  have := isMarkovKernel_stage2Kernel (T := T) (S := S) (τ := τ) TAT hε0 A
  set μ1 := stage1Measure T S σ θ ν A τ
  set μAT := aboveThresholdNoise (τ * T) (ε / 2)
  have hcomp_eq : μ1.compProd (stage2Kernel TAT ε A) =
      (μ1.prod μAT).map (fun p ↦ (p.1, aboveThresholdIndex (stage2Query p.1) TAT A p.2)) := by
    ext s hs
    have hidx_meas := measurable_stage2Index (T := T) (S := S) (τ := τ) TAT A
    have hpair_meas : Measurable (fun p : (Fin τ → EpochOut d T S) ×
        (ℝ × (Fin (τ * T) → ℝ)) ↦ (p.1, aboveThresholdIndex (stage2Query p.1) TAT A p.2)) :=
      measurable_fst.prodMk hidx_meas
    rw [Measure.compProd_apply hs, Measure.map_apply hpair_meas hs,
        Measure.prod_apply (hpair_meas hs)]
    refine lintegral_congr fun tr ↦ ?_
    rw [stage2Kernel_apply TAT hε0 A tr, aboveThresholdMechanism_eq_map,
        Measure.map_apply (measurable_aboveThresholdIndex _ _ _) (measurable_prodMk_left hs)]
    rfl
  let OutSet : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x ≠ 0 ∧ (violatedCount A x : ℝ) ≤ ν + 3 * sAT}
  have hOut_meas : MeasurableSet OutSet := by
    have hv_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (violatedCount A x : ℝ)) := by
      have hL : ∀ L : HomogeneousLP d,
          Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (violatedCount L x : ℝ)) := by
        intro L; induction L with
        | nil =>
          have h0 : (fun x : EuclideanSpace ℝ (Fin d) ↦
                (violatedCount ([] : HomogeneousLP d) x : ℝ)) =
              fun _ ↦ 0 := by
            funext x
            have ha := violatedCount_append ([] : HomogeneousLP d) [] x
            simp only [List.nil_append] at ha
            have hz : violatedCount ([] : HomogeneousLP d) x = 0 := by omega
            simp [hz]
          rw [h0]; exact measurable_const
        | cons a tl ih =>
          have hst : (fun x : EuclideanSpace ℝ (Fin d) ↦ (violatedCount (a :: tl) x : ℝ)) =
              fun x ↦ (if ⟪a, x⟫ < 0 then (1 : ℝ) else 0) + (violatedCount tl x : ℝ) := by
            funext x
            have hc : a :: tl = [a] ++ tl := rfl
            rw [hc, violatedCount_append, violatedCount_singleton]
            split_ifs <;> simp
          rw [hst]
          have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ⟪a, x⟫ < 0} :=
            measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const
          exact (Measurable.ite hset measurable_const measurable_const).add ih
      exact hL A
    exact (measurableSet_singleton 0).compl.inter (measurableSet_le hv_meas measurable_const)
  let G1 : Set (Fin τ → EpochOut d T S) := {tr | badEpochCount ν A tr < (τ : ℝ) / (200 * (d : ℝ))}
  let G2 : Set (ℝ × (Fin (τ * T) → ℝ)) :=
    {ω | |ω.1| ≤ sAT / 2 ∧ ∀ i : Fin (τ * T), |ω.2 i| ≤ sAT}
  have hG1_prob : 1 - 2 * β / 5 ≤ μ1.real G1 :=
    stage1Measure_good_prob hd hρ0 hρ1 hε0 hδ0 hδ1 hβ0 hβ1 (nonzero_rows_of_hasMargin hρ0 hM)
  have hG2_prob : 1 - β / 2 ≤ μAT.real G2 := by
    have hm_pos : 0 < τ * T := Nat.mul_pos hTaupos hTpos
    have hAT := aboveThresholdNoise_good_prob hm_pos (half_pos hε0) (half_pos hβ0) (by linarith)
    dsimp only at hAT
    have hs_eq : (4 / (ε / 2)) * Real.log (4 * ((τ * T : ℕ) : ℝ) / (β / 2)) = sAT := by
      rw [show sAT = percSAT d ρ₀ ε β from rfl, percSAT_eq_mul_log]; congr 1
      · ring
      · congr 1; ring
    rw [hs_eq] at hAT
    exact hAT
  have hgood_sub : G1 ×ˢ G2 ⊆
      (fun p : (Fin τ → EpochOut d T S) × (ℝ × (Fin (τ * T) → ℝ)) ↦
        extractSolution hd (p.1, aboveThresholdIndex (stage2Query p.1) TAT A p.2)) ⁻¹' OutSet := by
    rintro ⟨tr, ω⟩ ⟨hG1, hω1, hω2⟩
    dsimp only at hω1 hω2
    simp only [Set.mem_preimage]
    have hTAT_eq : TAT = -(ν + (3 / 2 : ℝ) * sAT) := rfl
    cases hres : aboveThresholdIndex (stage2Query tr) TAT A ω with
    | none =>
      exfalso
      have hnone := (aboveThresholdIndex_eq_none_iff (stage2Query tr) TAT A ω).mp hres
      have hall_ge : ∀ (k : Fin τ) (t : Fin T),
          ν ≤ (mCount (histLP A (fun r : Fin k.1 ↦ tr ⟨r.1, lt_trans r.2 k.2⟩))
            (xCur (tr k).1 t) : ℝ) := by
        intro k t
        let idx : Fin (τ * T) := ⟨k.1 * T + t.1, by
          calc k.1 * T + t.1 < k.1 * T + T := by omega
            _ = (k.1 + 1) * T := by ring
            _ ≤ τ * T := Nat.mul_le_mul_right T k.2⟩
        have hdiv : idx.1 / T = k.1 := by
          dsimp only [idx]
          rw [mul_comm k.1 T, Nat.mul_add_div hTpos, Nat.div_eq_of_lt t.2, add_zero]
        have hmod : idx.1 % T = t.1 := by
          dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.2]
        have hq := hnone idx
        have hq_val : stage2Query tr idx A =
            -(mCount (histLP A (fun r : Fin k.1 ↦ tr ⟨r.1, lt_trans r.2 k.2⟩))
              (xCur (tr k).1 t) : ℝ) := by
          have hk' : idx.1 / T < τ := by rw [hdiv]; exact k.2
          have ht' : idx.1 % T < T := by rw [hmod]; exact t.2
          simp only [stage2Query, hk', ht', ↓reduceDIte]
          have hlp_eq : ∀ (m : ℕ) (hm : m = k.1) (hmk : m < τ),
              histLP A (fun r : Fin m ↦ tr ⟨r.1, lt_trans r.2 hmk⟩) =
                histLP A (fun r : Fin k.1 ↦ tr ⟨r.1, lt_trans r.2 k.2⟩) := by
            intro m hm hmk; subst hm; rfl
          have hk_eq : (⟨idx.1 / T, hk'⟩ : Fin τ) = k := Fin.ext hdiv
          have ht_eq : (⟨idx.1 % T, ht'⟩ : Fin T) = t := Fin.ext hmod
          rw [hlp_eq (idx.1 / T) hdiv hk', hk_eq, ht_eq]
        rw [hq_val, hTAT_eq] at hq
        have h1 := (abs_le.mp hω1).2
        have h2 := (abs_le.mp (hω2 idx)).1
        linarith
      let ocs : Fin τ → Option (EuclideanSpace ℝ (Fin d)) :=
        fun k ↦ selectRescalingVector (tr k).2.2
      have hvol := bad_epochs_ge_of_nonhalting hd hρ0 hρ1 hM hTauge ocs
      dsimp only at hvol
      set As : ℕ → HomogeneousLP d := fun k ↦ Nat.rec A
        (fun j cur ↦ if h : j < τ then applyOptRescaleLP (ocs ⟨j, h⟩) cur else cur) k
      have hAs_eq : ∀ (k : ℕ) (hk : k ≤ τ),
          As k = histLP A (fun r : Fin k ↦ tr ⟨r.1, lt_of_lt_of_le r.2 hk⟩) := by
        intro k; induction k with
        | zero =>
          intro _
          simp [As, histLP_eq_applyRescalingsLP, ocsOfHist_eq_ofFn, applyRescalingsLP_nil]
        | succ k ih =>
          intro hk
          have hklt : k < τ := Nat.lt_of_succ_le hk
          have hstep : As (k + 1) = applyOptRescaleLP (ocs ⟨k, hklt⟩) (As k) := by
            simp [As, hklt]
          rw [hstep, ih (Nat.le_of_lt hk)]
          simp only [histLP_eq_applyRescalingsLP, ocsOfHist_eq_ofFn]
          have hofFn : List.ofFn (fun j : Fin (k + 1) ↦
              selectRescalingVector (tr ⟨j.1, lt_of_lt_of_le j.2 hk⟩).2.2) =
              List.ofFn (fun j : Fin k ↦
                selectRescalingVector (tr ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt hk)⟩).2.2) ++
              [ocs ⟨k, hklt⟩] := by
            rw [List.ofFn_succ', List.concat_eq_append]; rfl
          rw [hofFn, applyRescalingsLP_append, applyRescalingsLP_cons, applyRescalingsLP_nil]
      have hle_bad : (∑ k : Fin τ, if ¬ (∃ c, ocs k = some c ∧ c ≠ 0 ∧
            ∀ x ∈ feasibleCone (As k.1) ∩ unitBall d,
              ‖c‖⁻¹ * |⟪c, x⟫| ≤ 2 / (3 * Real.sqrt d)) then (1 : ℝ) else 0) ≤
          badEpochCount ν A tr := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases h1 : ∃ c, ocs k = some c ∧ c ≠ 0 ∧
            ∀ x ∈ feasibleCone (As k.1) ∩ unitBall d,
              ‖c‖⁻¹ * |⟪c, x⟫| ≤ 2 / (3 * Real.sqrt d)
        · simp only [h1, not_true_eq_false, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [h1, not_false_eq_true, ↓reduceIte]
          by_cases h2 : BadEpoch ν (histLP A (fun r : Fin k.1 ↦ tr ⟨r.1, lt_trans r.2 k.2⟩)) (tr k)
          · simp only [h2, ↓reduceIte]; exact le_rfl
          · exfalso; apply h1
            rw [hAs_eq k.1 k.2.le]
            have hm_k := hall_ge k
            set Ak := histLP A (fun r : Fin k.1 ↦ tr ⟨r.1, lt_trans r.2 k.2⟩)
            have hgood_k : ‖(T : ℝ)⁻¹ • ∑ t : Fin T, uAvgSafe Ak ν (xCur (tr k).1 t)‖ ≤
                  11 / Real.sqrt T ∧
                (∃ s : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
                  ‖rescalingDirectionSafe Ak ν (xCur (tr k).1) ((tr k).2.1 s)‖) ∧
                ∀ s : Fin S, ‖(tr k).2.2 s -
                  rescalingDirectionSafe Ak ν (xCur (tr k).1) ((tr k).2.1 s)‖ ≤
                  (16 * Real.sqrt Real.pi * d)⁻¹ := by
              by_contra hnot; exact h2 ⟨hm_k, hnot⟩
            have hcoeff : ‖weightedRowSum Ak (xCur (tr k).1)‖ ≤ 11 / Real.sqrt T := by
              rw [weightedRowSum_eq_avg_uAvg]
              have hsum_eq : ∑ t : Fin T, uAvg Ak (xCur (tr k).1 t) =
                  ∑ t : Fin T, uAvgSafe Ak ν (xCur (tr k).1 t) :=
                Finset.sum_congr rfl fun t _ ↦ (uAvgSafe_eq_uAvg Ak _ (hm_k t)).symm
              rw [hsum_eq]; exact hgood_k.1
            have hgs : ∃ s0 : Fin S, (4 * Real.sqrt (Real.pi * d))⁻¹ ≤
                ‖rescalingDirection Ak (xCur (tr k).1) ((tr k).2.1 s0)‖ := by
              obtain ⟨s0, hs0⟩ := hgood_k.2.1
              exact ⟨s0, by rwa [rescalingDirectionSafe_eq_rescalingDirection Ak _ hm_k] at hs0⟩
            let γs : Fin S → EuclideanSpace ℝ (Fin d) :=
              fun s ↦ (tr k).2.2 s - rescalingDirection Ak (xCur (tr k).1) ((tr k).2.1 s)
            have hγall : ∀ s : Fin S, ‖γs s‖ ≤ (16 * Real.sqrt Real.pi * d)⁻¹ := fun s ↦ by
              simpa [γs, rescalingDirectionSafe_eq_rescalingDirection Ak _ hm_k] using hgood_k.2.2 s
            have hsel := selectRescalingVector_good hd (le_refl (125000 * d ^ 2)) Ak (xCur (tr k).1)
              (tr k).2.1 γs hcoeff hgs hγall
            have hcHat : (fun s : Fin S ↦
                rescalingDirection Ak (xCur (tr k).1) ((tr k).2.1 s) + γs s) =
                (tr k).2.2 := by funext s; simp [γs]
            obtain ⟨c, hc_eq, hc_ne, hc_bd⟩ := hsel
            refine ⟨c, ?_, hc_ne, hc_bd⟩
            change selectRescalingVector (tr k).2.2 = some c
            rwa [← hcHat]
      have hG1' : badEpochCount ν A tr < (τ : ℝ) / (200 * (d : ℝ)) := hG1
      linarith
    | some idx =>
      have hsome := (aboveThresholdIndex_eq_some_iff (stage2Query tr) TAT A ω idx).mp hres
      have hk : idx.1 / T < τ := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm τ T))
      have ht : idx.1 % T < T := Nat.mod_lt _ hTpos
      set Ak := histLP A (fun r : Fin (idx.1 / T) ↦ tr ⟨r.1, lt_trans r.2 hk⟩)
      set x := xCur (tr ⟨idx.1 / T, hk⟩).1 ⟨idx.1 % T, ht⟩
      have hq_val : stage2Query tr idx A = -(mCount Ak x : ℝ) := by
        simp only [stage2Query, hk, ht, ↓reduceDIte, Ak, x]
      have hm_ub : (mCount Ak x : ℝ) ≤ ν + 3 * sAT := by
        have h1 := hsome.1; rw [hq_val, hTAT_eq] at h1
        have h1' := (abs_le.mp hω1).1
        have h2' := (abs_le.mp (hω2 idx)).2
        linarith
      have he0_ne : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 := by
        simp [EuclideanSpace.single, PiLp.single_eq_zero_iff]
      simp only [extractSolution, hk, ht, ↓reduceDIte]
      split_ifs with hx0
      · refine ⟨he0_ne, ?_⟩
        have hv : violatedCount A (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) ≤ mCount Ak x := by
          calc violatedCount A (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))
              ≤ A.length := violatedCount_le_length A _
            _ = Ak.length := (length_applyRescalingsLP _ A).symm
            _ = mCount Ak 0 := (mCount_zero Ak).symm
            _ = mCount Ak x := by rw [← hx0]
        exact (Nat.cast_le.mpr hv).trans hm_ub
      · refine ⟨applyRescalingsVec_ne_zero _ hx0, ?_⟩
        have hv : violatedCount A (applyRescalingsVec
              (ocsOfHist (fun r : Fin (idx.1 / T) ↦ tr ⟨r.1, lt_trans r.2 hk⟩)) x) ≤
            mCount Ak x := by
          rw [← violatedCount_applyRescalingsLP]
          exact violatedCount_le_mCount Ak x
        exact (Nat.cast_le.mpr hv).trans hm_ub
  have hmeas_map : Measurable (fun p : (Fin τ → EpochOut d T S) × (ℝ × (Fin (τ * T) → ℝ)) ↦
      extractSolution hd (p.1, aboveThresholdIndex (stage2Query p.1) TAT A p.2)) :=
    (measurable_extractSolution hd).comp (measurable_fst.prodMk (measurable_stage2Index TAT A))
  have hmech_eq : privatePerceptronMainMechanism hd ρ₀ ε δ β A =
      (μ1.prod μAT).map (fun p ↦
        extractSolution hd (p.1, aboveThresholdIndex (stage2Query p.1) TAT A p.2)) := by
    rw [privatePerceptronMainMechanism, hcomp_eq,
        Measure.map_map (measurable_extractSolution hd)
          (measurable_fst.prodMk (measurable_stage2Index TAT A))]
    rfl
  rw [hmech_eq, measureReal_def, Measure.map_apply hmeas_map hOut_meas, ← measureReal_def]
  calc 1 - β
      ≤ (1 - 2 * β / 5) * (1 - β / 2) := by nlinarith
    _ ≤ μ1.real G1 * μAT.real G2 :=
        mul_le_mul hG1_prob hG2_prob (by linarith) measureReal_nonneg
    _ = (μ1.prod μAT).real (G1 ×ˢ G2) := by
        rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
            ENNReal.toReal_mul]
    _ ≤ (μ1.prod μAT).real _ := measureReal_mono hgood_sub

/-- **Theorem 1.1 (`thm:perceptron-guarantee`, `main.tex:141-149`)**:
for any `d ≥ 1` and `ρ₀, ε, δ, β ∈ (0, 1]`, there exists an `(ε, δ)`-differentially private
probability mechanism on `HomogeneousLP d` such that for every homogeneous LP `A` with margin
`ρ₀` (`HasMargin A ρ₀`), with probability at least `1 - β`, it outputs a nonzero vector `x ≠ 0`
violating at most `10^8 * (d² / ε) * √(log (2 / ρ₀)) * (log (2 d / (β δ)))²` constraints. -/
theorem theorem_1_1_perceptron_guarantee {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ M : HomogeneousLP d → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ A, IsProbabilityMeasure (M A)) ∧
      MeasDifferentiallyPrivate ListNeighbor M ε δ ∧
      ∀ A : HomogeneousLP d, HasMargin A ρ₀ →
        1 - β ≤ (M A).real
          {x | x ≠ 0 ∧ (violatedCount A x : ℝ) ≤
            (10 ^ 8 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt (Real.log (2 / ρ₀)) *
              (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2} := by
  refine ⟨privatePerceptronMainMechanism hd ρ₀ ε δ β,
    fun A ↦ isProbabilityMeasure_privatePerceptronMain hd hε0 A,
    privatePerceptronMain_dp hd hρ0 hρ1 hε0 hε1 hδ0 hδ1 hβ0 hβ1,
    fun A hM ↦ ?_⟩
  have := isProbabilityMeasure_privatePerceptronMain hd hε0 (ρ₀ := ρ₀) (δ := δ) (β := β) A
  refine (privatePerceptronMain_utility hd hρ0 hρ1 hε0 hδ0 hδ1 hβ0 hβ1 hM).trans
    (measureReal_mono ?_)
  intro x ⟨hxne, hxv⟩
  exact ⟨hxne, hxv.trans (percNu_add_three_sAT_le hd hρ0 hρ1 hε0 hε1 hδ0 hδ1 hβ0 hβ1)⟩

/-- Literal Theorem 1.1 bound on `ρ₀, β, δ ≤ 1 / 2`: replaces `log(2 / ρ₀)` and
`log(2 d / (β δ))` with `log(1 / ρ₀)` and `log(d / (β δ))` up to a universal constant factor
`8 * 10^8`. -/
theorem theorem_1_1_perceptron_guarantee_literal {d : ℕ} (hd : 0 < d) {ρ₀ ε δ β : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    ∃ M : HomogeneousLP d → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ A, IsProbabilityMeasure (M A)) ∧
      MeasDifferentiallyPrivate ListNeighbor M ε δ ∧
      ∀ A : HomogeneousLP d, HasMargin A ρ₀ →
        1 - β ≤ (M A).real
          {x | x ≠ 0 ∧ (violatedCount A x : ℝ) ≤
            (8 * 10 ^ 8 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt (Real.log (1 / ρ₀)) *
              (Real.log ((d : ℝ) / (β * δ))) ^ 2} := by
  obtain ⟨M, hprob, hdp, hutil⟩ := theorem_1_1_perceptron_guarantee hd hρ0 (by linarith)
    hε0 hε1 hδ0 (by linarith) hβ0 (by linarith)
  refine ⟨M, hprob, hdp, fun A hM ↦ ?_⟩
  have := hprob A
  refine (hutil A hM).trans (measureReal_mono ?_)
  intro x ⟨hxne, hxv⟩
  refine ⟨hxne, hxv.trans ?_⟩
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog_ρ : Real.log (2 / ρ₀) ≤ 2 * Real.log (1 / ρ₀) := by
    have h2 : 2 / ρ₀ ≤ (1 / ρ₀) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hρ0 (sq_pos_of_pos hρ0)]; nlinarith
    calc Real.log (2 / ρ₀) ≤ Real.log ((1 / ρ₀) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log (1 / ρ₀) := by rw [Real.log_pow]; norm_num
  have hlog_d : Real.log (2 * (d : ℝ) / (β * δ)) ≤ 2 * Real.log ((d : ℝ) / (β * δ)) := by
    have h2 : 2 * (d : ℝ) / (β * δ) ≤ ((d : ℝ) / (β * δ)) ^ 2 := by
      have hbd : β * δ ≤ 1 / 4 := by nlinarith
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * (β * δ) ≤ (d : ℝ) := by linarith
      have hd_bd : 0 < (d : ℝ) * (β * δ) := by positivity
      nlinarith
    calc Real.log (2 * (d : ℝ) / (β * δ))
        ≤ Real.log (((d : ℝ) / (β * δ)) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log ((d : ℝ) / (β * δ)) := by rw [Real.log_pow]; norm_num
  have hL_nn : 0 ≤ Real.log ((d : ℝ) / (β * δ)) := by
    refine Real.log_nonneg ?_; rw [one_le_div (by positivity)]; nlinarith
  have hR_nn : 0 ≤ Real.log (1 / ρ₀) := Real.log_nonneg (by rw [one_le_div hρ0]; linarith)
  have hsq : Real.sqrt (Real.log (2 / ρ₀)) ≤ 2 * Real.sqrt (Real.log (1 / ρ₀)) := by
    calc Real.sqrt (Real.log (2 / ρ₀))
        ≤ Real.sqrt (4 * Real.log (1 / ρ₀)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (Real.log (1 / ρ₀)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
  have hsqL : (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2 ≤
      4 * (Real.log ((d : ℝ) / (β * δ))) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by
      rw [one_le_div (by positivity)]; nlinarith)) hlog_d 2
    linarith
  have hcoef : 0 ≤ (10 ^ 8 : ℝ) * ((d : ℝ) ^ 2 / ε) := by positivity
  calc (10 ^ 8 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt (Real.log (2 / ρ₀)) *
        (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2
      ≤ (10 ^ 8 : ℝ) * ((d : ℝ) ^ 2 / ε) * (2 * Real.sqrt (Real.log (1 / ρ₀))) *
          (4 * (Real.log ((d : ℝ) / (β * δ))) ^ 2) := by gcongr
    _ = (8 * 10 ^ 8 : ℝ) * ((d : ℝ) ^ 2 / ε) * Real.sqrt (Real.log (1 / ρ₀)) *
          (Real.log ((d : ℝ) / (β * δ))) ^ 2 := by ring

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1.1 (`d = 2`, two orthogonal
unit constraints `e₀, e₁` with margin `ρ₀ = 1 / 2`, `ε = 1 / 2`, `δ = 1 / 4`, `β = 1 / 4`). -/
theorem theorem_1_1_nonvacuity_witness :
    ∃ (A : HomogeneousLP 2),
      A.length = 2 ∧
      HasMargin A (1 / 2) ∧
      ∃ M : HomogeneousLP 2 → Measure (EuclideanSpace ℝ (Fin 2)),
        (∀ B, IsProbabilityMeasure (M B)) ∧
        MeasDifferentiallyPrivate ListNeighbor M (1 / 2) (1 / 4) ∧
        1 - (1 / 4 : ℝ) ≤ (M A).real
          {x | x ≠ 0 ∧ (violatedCount A x : ℝ) ≤
            (8 * 10 ^ 8 : ℝ) * ((2 : ℝ) ^ 2 / (1 / 2)) * Real.sqrt (Real.log (1 / (1 / 2))) *
              (Real.log ((2 : ℝ) / ((1 / 4) * (1 / 4)))) ^ 2} := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : HomogeneousLP 2 := [e0, e1]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hM : HasMargin A (1 / 2) := by
    rw [hasMargin_iff]
    let x : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 2) • (e0 + e1)
    refine ⟨x, ?_, ?_⟩
    · have hsq : ‖x‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, div_pow, one_pow,
            Real.sq_sqrt two_pos.le, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, e0, e1, EuclideanSpace.single, PiLp.single_apply]
        norm_num
      have hx1 : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
      exact mem_unitBall_iff.mpr hx1.le
    · intro a ha
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq two_pos.le
      have hinv : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos) hsq2
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [inner_normalizeVec, he0_norm, inv_one, one_mul]
        have hinn : ⟪e0, x⟫ = 1 / Real.sqrt 2 := by
          simp [x, e0, e1, inner_smul_right, inner_add_right,
            EuclideanSpace.inner_single_left, EuclideanSpace.single]
        linarith
      · rw [inner_normalizeVec, he1_norm, inv_one, one_mul]
        have hinn : ⟪e1, x⟫ = 1 / Real.sqrt 2 := by
          simp [x, e0, e1, inner_smul_right, inner_add_right,
            EuclideanSpace.inner_single_left, EuclideanSpace.single]
        linarith
  obtain ⟨M, hprob, hdp, hutil⟩ := theorem_1_1_perceptron_guarantee_literal (d := 2) (by decide)
    (ρ₀ := 1 / 2) (by norm_num) (by norm_num)
    (ε := 1 / 2) (by norm_num) (by norm_num)
    (δ := 1 / 4) (by norm_num) (by norm_num)
    (β := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨A, rfl, hM, M, hprob, hdp, hutil A hM⟩

end Papers.arxiv_2507_10946
