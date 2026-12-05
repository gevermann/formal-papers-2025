module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00451.Witnesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Genuine-Carrier Boundary Counterexamples for `arXiv:2507.00451v1`

Provides compiling genuine-carrier counterexamples documenting three mathematical and algorithmic
boundaries in `arXiv:2507.00451v1` (*Best Agent Identification for General Game Playing*):

1. `exists_adaptive_condProb_hoeffding_gt_pacAlphaAdapt`: Counterexample to the conditional
   Hoeffding step in the Appendix D proof of Lemma 1 (`\label{lem:uniform_coverage}`) under causal
   adaptive sampling on an infinite-product fair-coin Bernoulli environment.
2. `wilson_rcp_repulls_pulled_winner_over_unpulled`: Single-bandit counterexample to Section 4's
   claim (`\label{alg:ows}`) that unpulled arms with `(0, 1)` bounds always receive priority over
   already-pulled arms.
3. `wilson_rcp_never_pulls_second_bandit`: Two-bandit starvation counterexample showing that when
   arm `(0, 0)` produces positive rewards `0 < X 0 0 s`, zero-initialized Wilson `RCP` assigns
   potential `0` to every arm in bandit `1` and strictly positive potential to the empirical winner
   in bandit `0`, so bandit `1` receives `0` pulls forever without 1-pull initialization.

## Source correspondence

* Appendix D (`access.tex:824–830`, `\label{lem:uniform_coverage}`):
  `exists_adaptive_condProb_hoeffding_gt_pacAlphaAdapt`.
* Section 4 (`access.tex:339`, `\label{alg:ows}`):
  `wilson_rcp_repulls_pulled_winner_over_unpulled` and `wilson_rcp_never_pulls_second_bandit`.

## Formalization notes

See `README.md#formalization-notes` (Notes 1 and 3) for full context and corresponding
repairs in `PACGuarantee.lean` and `RCPPACInit.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2507_00451

section BoundaryCounterexamples

private noncomputable def adaptiveFairPolicy
    (X : (m : Fin 1) → Fin 2 → ℕ → ((ArmIndex (fun _ : Fin 1 ↦ 2) × ℕ) → Bool) → ℝ)
    (ω : (ArmIndex (fun _ : Fin 1 ↦ 2) × ℕ) → Bool) (s : ℕ) : ArmIndex (fun _ : Fin 1 ↦ 2) :=
  if s < 20 then ⟨0, 0⟩
  else if sampleMean (fun r ↦ X 0 0 r ω) 20 = 1 then ⟨0, 1⟩ else ⟨0, 0⟩

private lemma pullCount_adaptiveFairPolicy_twenty
    (X : (m : Fin 1) → Fin 2 → ℕ → ((ArmIndex (fun _ : Fin 1 ↦ 2) × ℕ) → Bool) → ℝ)
    (ω : (ArmIndex (fun _ : Fin 1 ↦ 2) × ℕ) → Bool) :
    pullCount (adaptiveFairPolicy X ω) 20 0 0 = 20 := by
  rw [pullCount_def, Finset.filter_eq_self.mpr fun s hs ↦ by
    simp [adaptiveFairPolicy, Finset.mem_range.mp hs], Finset.card_range]

private lemma pullCount_adaptiveFairPolicy_forty_eq_twenty_iff
    (X : (m : Fin 1) → Fin 2 → ℕ → ((ArmIndex (fun _ : Fin 1 ↦ 2) × ℕ) → Bool) → ℝ)
    (ω : (ArmIndex (fun _ : Fin 1 ↦ 2) × ℕ) → Bool) :
    pullCount (adaptiveFairPolicy X ω) 40 0 0 = 20 ↔ sampleMean (fun r ↦ X 0 0 r ω) 20 = 1 := by
  refine ⟨fun hp ↦ ?_, fun hsm ↦ ?_⟩
  · by_contra hne
    have hfilter : (Finset.range 40).filter (fun s ↦ adaptiveFairPolicy X ω s = ⟨0, 0⟩) =
        Finset.range 40 := Finset.filter_eq_self.mpr fun s _ ↦ by
      simp only [adaptiveFairPolicy, hne, ↓reduceIte, ite_self]
    rw [pullCount_def, hfilter, Finset.card_range] at hp; omega
  · rw [pullCount_def]
    have hfilter : (Finset.range 40).filter (fun s ↦ adaptiveFairPolicy X ω s = ⟨0, 0⟩) =
        Finset.range 20 := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, adaptiveFairPolicy, hsm, ↓reduceIte]
      by_cases hs : s < 20 <;> simp [hs, show s < 20 → s < 40 by omega]
    rw [hfilter, Finset.card_range]

/-- **Counterexample to the conditional Hoeffding step under adaptive sampling**: on a genuine
infinite-product fair-coin (`1 / 2`) Bernoulli environment (`M = 1`, `K = 2`) with `δ = 1 / 2`,
sample count `n = 20`, and round `t = 40`, there exists a measurable, causally adapted policy `I`
such that `A = {ω | pullCount (I ω) 40 0 0 = 20}` has positive probability `(1 / 2) ^ 20 > 0` while
`P.real ({|μ̂_{0,0}(40) - μ_{0,0}| > β_{0,0}(40)} ∩ A) / P.real A = 1 > pacAlphaAdapt (1 / 2) 2 40`.
-/
theorem exists_adaptive_condProb_hoeffding_gt_pacAlphaAdapt :
    let K : Fin 1 → ℕ := fun _ ↦ 2
    let Ω : Type := (ArmIndex K × ℕ) → Bool
    ∃ (P : Measure Ω) (env : MultiBanditEnv 1 K) (X : (m : Fin 1) → Fin 2 → ℕ → Ω → ℝ)
      (I : Ω → ℕ → ArmIndex K),
      IsProbabilityMeasure P ∧
      env.IsUnitBounded ∧
      (∀ m k, env.mean m k = 1 / 2) ∧
      (∀ m k, iIndepFun (X m k) P) ∧
      (∀ m k s, Measurable (X m k s)) ∧
      (∀ m k s ω, X m k s ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m k s, P[X m k s] = env.mean m k) ∧
      (∀ s, Measurable fun ω ↦ I ω s) ∧
      (∀ ω₁ ω₂ s,
        (∀ m k r, r < pullCount (I ω₁) s m k → X m k r ω₁ = X m k r ω₂) →
        I ω₁ s = I ω₂ s) ∧
      pacBetaAdapt (1 / 2) (totalArms K) 40 20 < 1 / 2 ∧
      0 < P.real {ω | pullCount (I ω) 40 0 0 = 20} ∧
      P.real ({ω | |empiricalMean (I ω) (fun m k r ↦ X m k r ω) 40 0 0 - env.mean 0 0| >
            pacBetaAdapt (1 / 2) (totalArms K) 40 20} ∩
          {ω | pullCount (I ω) 40 0 0 = 20}) /
        P.real {ω | pullCount (I ω) 40 0 0 = 20} = 1 ∧
      pacAlphaAdapt (1 / 2) (totalArms K) 40 <
        P.real ({ω | |empiricalMean (I ω) (fun m k r ↦ X m k r ω) 40 0 0 - env.mean 0 0| >
              pacBetaAdapt (1 / 2) (totalArms K) 40 20} ∩
            {ω | pullCount (I ω) 40 0 0 = 20}) /
          P.real {ω | pullCount (I ω) 40 0 0 = 20} := by
  intro K Ω
  let env : MultiBanditEnv 1 K :=
    ⟨1, zero_le_one, fun _ _ ↦ 1 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have h1 : env.IsUnitBounded := env.isUnitBounded_iff.mpr rfl
  let P : Measure Ω := bernoulliProductMeasure env h1
  have hProb : IsProbabilityMeasure P := by unfold P; infer_instance
  let X : (m : Fin 1) → Fin 2 → ℕ → Ω → ℝ := bernoulliStream
  let I : Ω → ℕ → ArmIndex K := adaptiveFairPolicy X
  have hmeasX : ∀ m k s, Measurable (X m k s) := measurable_bernoulliStream
  have hmeasI : ∀ s, Measurable fun ω ↦ I ω s := fun s ↦ by
    by_cases hs : s < 20
    · simp only [I, adaptiveFairPolicy, hs, ↓reduceIte]; exact measurable_const
    · simp only [I, adaptiveFairPolicy, hs, ↓reduceIte]
      have hsm_eq : (fun ω ↦ sampleMean (fun r ↦ X 0 0 r ω) 20) =
          fun ω ↦ (∑ r ∈ Finset.range 20, X 0 0 r ω) / ((20 : ℕ) : ℝ) := by
        ext ω; exact sampleMean_of_ne_zero _ (by decide)
      have hsm : Measurable fun ω ↦ sampleMean (fun r ↦ X 0 0 r ω) 20 := by
        rw [hsm_eq]
        exact (Finset.measurable_sum (Finset.range 20) fun r _ ↦ hmeasX 0 0 r).div_const _
      exact Measurable.ite (hsm (measurableSet_singleton 1)) measurable_const measurable_const
  have hcausal : ∀ ω₁ ω₂ s,
      (∀ m k r, r < pullCount (I ω₁) s m k → X m k r ω₁ = X m k r ω₂) → I ω₁ s = I ω₂ s := by
    intro ω₁ ω₂ s hobs
    by_cases hs : s < 20
    · simp [I, adaptiveFairPolicy, hs]
    · have h20 : 20 ≤ pullCount (I ω₁) s 0 0 := by
        have hm : pullCount (adaptiveFairPolicy X ω₁) 20 0 0 ≤
            pullCount (adaptiveFairPolicy X ω₁) s 0 0 :=
          pullCount_monotone (adaptiveFairPolicy X ω₁) 0 0 (Nat.le_of_not_lt hs)
        rw [pullCount_adaptiveFairPolicy_twenty X ω₁] at hm
        exact hm
      have hsm_eq : sampleMean (fun r ↦ X 0 0 r ω₁) 20 =
          sampleMean (fun r ↦ X 0 0 r ω₂) 20 := by
        rw [sampleMean_of_ne_zero _ (by decide), sampleMean_of_ne_zero _ (by decide)]
        congr 1; refine Finset.sum_congr rfl fun r hr ↦ hobs 0 0 r ?_
        have := Finset.mem_range.mp hr; omega
      simp [I, adaptiveFairPolicy, hs, hsm_eq]
  have hbeta_lt : pacBetaAdapt (1 / 2) (totalArms K) 40 20 < 1 / 2 := by
    rw [totalArms_const, Nat.one_mul, pacBetaAdapt_of_pos _ _ _ (by decide), pacAlphaAdapt_def]
    push_cast
    set q := 2 / (6 * (1 / 2 : ℝ) / (Real.pi ^ 2 * 2 * 40 ^ 2))
    have hq_eq : q = 6400 * Real.pi ^ 2 / 3 := by
      dsimp [q]; have := Real.pi_ne_zero; field_simp; ring
    have hq_lt : q < Real.exp 10 := by
      have hpi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
      have he : (2.718 : ℝ) ^ 10 < Real.exp 10 := by
        have hpow : (2.718 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
      linarith [show 6400 * (3.15 : ℝ) ^ 2 / 3 < (2.718 : ℝ) ^ 10 by norm_num]
    have hlog_lt : Real.log q < 10 := by
      have hq_pos : 0 < q := by rw [hq_eq]; have := Real.pi_pos; positivity
      exact (Real.log_lt_log hq_pos hq_lt).trans_eq (Real.log_exp 10)
    have hdiv_lt : Real.log q / (2 * 20 : ℝ) < (1 / 2 : ℝ) ^ 2 := by linarith
    rcases le_or_gt (Real.log q / (2 * 20 : ℝ)) 0 with hnp | hp
    · rw [Real.sqrt_eq_zero_of_nonpos hnp]; norm_num
    · exact (Real.sqrt_lt_sqrt hp.le hdiv_lt).trans_eq (Real.sqrt_sq (by norm_num))
  let A : Set Ω := {ω | pullCount (I ω) 40 0 0 = 20}
  let fS : ℕ → ArmIndex K × ℕ := fun r ↦ ((⟨0, 0⟩ : ArmIndex K), r)
  let S : Finset (ArmIndex K × ℕ) := (Finset.range 20).image fS
  have hA_iff : ∀ ω, ω ∈ A ↔ ∀ r < 20, ω ((⟨0, 0⟩ : ArmIndex K), r) = true := fun ω ↦ by
    change pullCount (I ω) 40 0 0 = 20 ↔ ∀ r < 20, ω ((⟨0, 0⟩ : ArmIndex K), r) = true
    rw [pullCount_adaptiveFairPolicy_forty_eq_twenty_iff, sampleMean_of_ne_zero _ (by decide),
      div_eq_iff (by norm_num : ((20 : ℕ) : ℝ) ≠ 0), one_mul]
    refine ⟨fun hsum r hr ↦ ?_, fun hall ↦ ?_⟩
    · by_contra hfalse
      have hb : ω ((⟨0, 0⟩ : ArmIndex K), r) = false := Bool.eq_false_iff.mpr hfalse
      have h0 : X 0 0 r ω = 0 := bernoulliStream_eq_zero_of_false hb
      have hle_rest : ∑ u ∈ (Finset.range 20).erase r, X 0 0 u ω ≤
          ∑ _u ∈ (Finset.range 20).erase r, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ (bernoulliStream_mem_Icc 0 0 u ω).2
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hr),
        Finset.card_range, nsmul_eq_mul, mul_one] at hle_rest
      have hsplit := Finset.add_sum_erase (Finset.range 20) (fun u ↦ X 0 0 u ω)
        (Finset.mem_range.mpr hr)
      norm_num at hsum hle_rest
      linarith
    · have h1_all : ∀ r ∈ Finset.range 20, X 0 0 r ω = 1 := fun r hr ↦
        bernoulliStream_eq_one_of_true (hall r (Finset.mem_range.mp hr))
      rw [Finset.sum_congr rfl h1_all]; norm_num
  have hA_eq_pi : A = Set.pi (S : Set (ArmIndex K × ℕ)) (fun _ ↦ ({true} : Set Bool)) := by
    ext ω; rw [hA_iff ω]
    refine ⟨fun h idx hidx ↦ ?_, fun h r hr ↦ ?_⟩
    · rcases Finset.mem_image.mp hidx with ⟨r, hr, rfl⟩
      exact h r (Finset.mem_range.mp hr)
    · exact h (fS r) (Finset.mem_coe.mpr (Finset.mem_image_of_mem fS (Finset.mem_range.mpr hr)))
  have hS_card : S.card = 20 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
  have hPA : P.real A = (1 / 2 : ℝ) ^ 20 := by
    have hm : P A = (1 / 2 : ENNReal) ^ 20 := by
      rw [hA_eq_pi]; dsimp [P]
      rw [bernoulliProductMeasure_pi_singleton_true env h1 S]
      have hterm : ∀ idx ∈ S, ENNReal.ofReal (env.mean idx.1.1 idx.1.2) = (1 / 2 : ENNReal) :=
        fun idx _ ↦ by
          change ENNReal.ofReal (1 / 2) = (1 / 2 : ENNReal)
          rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hS_card]
    rw [measureReal_def, hm, ENNReal.toReal_pow]; norm_num
  have hPA_pos : 0 < P.real A := by rw [hPA]; positivity
  let dev : Set Ω := {ω | |empiricalMean (I ω) (fun m k r ↦ X m k r ω) 40 0 0 - env.mean 0 0| >
      pacBetaAdapt (1 / 2) (totalArms K) 40 20}
  have hinter : dev ∩ A = A := Set.inter_eq_right.mpr fun ω hω ↦ by
    have hp20 : pullCount (I ω) 40 0 0 = 20 := hω
    have hsm1 := (pullCount_adaptiveFairPolicy_forty_eq_twenty_iff X ω).mp hp20
    simp only [dev, Set.mem_ofPred_eq, gt_iff_lt, empiricalMean_def, hp20, hsm1, env]
    rw [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]; exact hbeta_lt
  have hcond1 : P.real (dev ∩ A) / P.real A = 1 := by rw [hinter, div_self hPA_pos.ne']
  have hα_lt1 : pacAlphaAdapt (1 / 2) (totalArms K) 40 < 1 := by
    rw [totalArms_const, Nat.one_mul, pacAlphaAdapt_def,
      div_lt_iff₀ (by have := Real.pi_pos; positivity)]
    have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    push_cast
    nlinarith only [hpi]
  exact ⟨P, env, X, I, hProb, h1, fun _ _ ↦ rfl, iIndepFun_bernoulliStream env h1, hmeasX,
    bernoulliStream_mem_Icc, integral_bernoulliStream env h1, hmeasI, hcausal, hbeta_lt, hPA_pos,
    hcond1, by rwa [hcond1]⟩

/-- **Counterexample to unpulled-arm selection priority under Wilson `RCP`**: for `M = 1`, `K = 2`,
any `α ∈ (0, 1)`, and any `[0, 1]` reward stream `X` with `X 0 0 0 = 1`, both arms tie at potential
`0` at `t = 0` (`rcpWilsonPullSeq α X 0 = ⟨0, 0⟩`), and after round `1` (`t = 1`) arm `1` remains
unpulled (`pullCount = 0`, `wilsonCI = (0, 1)`) with `rcpPotentialAt = 0` (and
`regretChangePotentialByArm 0 1 1 0 1 = 0`), whereas already-pulled arm `0` has strictly positive
potential `1 - 1 / (1 + (normalCrit α) ^ 2) > 0`, so `rcpWilsonPullSeq α X 1 = ⟨0, 0⟩ ≠ ⟨0, 1⟩`. -/
theorem wilson_rcp_repulls_pulled_winner_over_unpulled {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {X : (m : Fin 1) → Fin 2 → ℕ → ℝ} (hX : ∀ m k s, X m k s ∈ Set.Icc (0 : ℝ) 1)
    (hX0 : X 0 0 0 = 1) :
    let K : Fin 1 → ℕ := fun _ ↦ 2
    (∀ t p, rcpPotentialAt (wilsonCI α) (rcpWilsonPullSeq (K := K) α X) X t p ≤ 1) ∧
      (∀ k : Fin 2, rcpPotentialAt (wilsonCI α) (rcpWilsonPullSeq (K := K) α X) X 0 ⟨0, k⟩ = 0) ∧
      rcpWilsonPullSeq (K := K) α X 0 = ⟨0, 0⟩ ∧
      pullCount (rcpWilsonPullSeq (K := K) α X) 1 0 1 = 0 ∧
      wilsonCI α (empiricalMean (rcpWilsonPullSeq (K := K) α X) X 1 0 1)
        (pullCount (rcpWilsonPullSeq (K := K) α X) 1 0 1) 2 = (0, 1) ∧
      rcpPotentialAt (wilsonCI α) (rcpWilsonPullSeq (K := K) α X) X 1 ⟨0, 1⟩ = 0 ∧
      regretChangePotentialByArm (0 : Fin 2) 1 1 0 1 = 0 ∧
      0 < rcpPotentialAt (wilsonCI α) (rcpWilsonPullSeq (K := K) α X) X 1 ⟨0, 0⟩ ∧
      rcpWilsonPullSeq (K := K) α X 1 = ⟨0, 0⟩ ∧
      rcpWilsonPullSeq (K := K) α X 1 ≠ ⟨0, 1⟩ := by
  intro K
  let I := rcpWilsonPullSeq (K := K) α X
  have hbest0 : empiricalBestMean (empiricalMean I X 0 0) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [empiricalBestMean_def]; exact Finset.sup'_le _ _ fun k _ ↦ by simp
    · simpa [empiricalMean_zero] using le_empiricalBestMean (empiricalMean I X 0 0) 0
  have hpot0 : ∀ k : Fin 2, rcpPotentialAt (wilsonCI α) I X 0 ⟨0, k⟩ = 0 := fun k ↦ by
    rw [rcpPotentialAt_def]; dsimp only; rw [hbest0]; simp
  have hI0 : I 0 = ⟨0, 0⟩ := by
    have hchoose : I 0 = defaultChooseArm (rcpPotentialAt (wilsonCI α) I X 0) := by
      dsimp [I]; rw [rcpWilsonPullSeq_def]; exact rcpPullSeq_eq_chooseArm _ _ _ 0
    rw [hchoose, defaultChooseArm_def]
    have hk0 : defaultChooseInBandit
        (fun k : Fin 2 ↦ rcpPotentialAt (wilsonCI α) I X 0 ⟨0, k⟩) = 0 := by
      rw [defaultChooseInBandit_eq_iff]
      exact ⟨fun j ↦ by simp [hpot0], fun i hi ↦ absurd hi (Fin.not_lt_zero i)⟩
    have hm0 : defaultChooseInBandit (fun m : Fin 1 ↦
        rcpPotentialAt (wilsonCI α) I X 0
          ⟨m, defaultChooseInBandit (fun k ↦ rcpPotentialAt (wilsonCI α) I X 0 ⟨m, k⟩)⟩) = 0 :=
      Subsingleton.elim _ _
    dsimp only; rw [hm0, hk0]
  have hcnt10 : pullCount I 1 0 0 = 1 := by simp [pullCount_succ, hI0]
  have hcnt11 : pullCount I 1 0 1 = 0 := by rw [pullCount_succ, pullCount_zero, hI0]; decide
  have hmu10 : empiricalMean I X 1 0 0 = 1 := by
    rw [empiricalMean_def, hcnt10, sampleMean_of_ne_zero _ one_ne_zero]; simp [hX0]
  have hmu11 : empiricalMean I X 1 0 1 = 0 := by
    rw [empiricalMean_def, hcnt11, sampleMean_zero]
  have hbest1 : empiricalBestMean (empiricalMean I X 1 0) = 1 := le_antisymm
    (by
      rw [empiricalBestMean_def]; refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k
      · simp [hmu10]
      · change empiricalMean I X 1 0 1 ≤ 1; linarith [hmu11])
    (by simpa [hmu10] using le_empiricalBestMean (empiricalMean I X 1 0) 0)
  have hpot11 : rcpPotentialAt (wilsonCI α) I X 1 ⟨0, 1⟩ = 0 := by
    rw [rcpPotentialAt_def]; dsimp only
    rw [hbest1, hmu11, hcnt11, wilsonCI_zero, regretChangePotential_of_ne zero_ne_one]; ring
  have hz_pos : 0 < normalCrit α := normalCrit_pos hα
  have hpot10_pos : 0 < rcpPotentialAt (wilsonCI α) I X 1 ⟨0, 0⟩ := by
    rw [rcpPotentialAt_def]; dsimp only
    rw [hbest1, hmu10, hcnt10, regretChangePotential_self, wilsonCI_def,
      wilsonInterval_of_ne_zero 1 one_ne_zero α]; dsimp only
    set z := normalCrit α
    have hsqrt : Real.sqrt (1 * (1 - (1 : ℝ)) / (1 : ℕ) + z ^ 2 / (4 * (1 : ℕ) ^ 2)) = z / 2 := by
      push_cast
      rw [show 1 * (1 - (1 : ℝ)) / 1 + z ^ 2 / (4 * 1 ^ 2) = (z / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [hsqrt]; push_cast
    have hd : 0 < 1 + z ^ 2 / 1 := by positivity
    have hfrac : (1 + z ^ 2 / (2 * 1) - z * (z / 2)) / (1 + z ^ 2 / 1) < 1 := by
      rw [div_lt_iff₀ hd]; nlinarith [sq_pos_of_pos hz_pos]
    linarith
  have hI1 : I 1 = ⟨0, 0⟩ := by
    have hle : rcpPotentialAt (wilsonCI α) I X 1 ⟨0, 0⟩ ≤
        rcpPotentialAt (wilsonCI α) I X 1 (I 1) := by
      dsimp [I]; rw [rcpWilsonPullSeq_def]
      exact rcpPotentialAt_le_rcpPullSeq (wilsonCI α) le_defaultChooseArm X 1 ⟨0, 0⟩
    rcases hi : I 1 with ⟨m₁, k₁⟩
    have hm1 : m₁ = 0 := Subsingleton.elim m₁ 0
    subst hm1
    fin_cases k₁
    · rfl
    · exfalso
      have hi1 : I 1 = ⟨0, 1⟩ := hi
      rw [hi1] at hle; linarith
  refine ⟨rcpPotentialAt_wilsonCI_le_one α I hX, hpot0, hI0, hcnt11,
    by rw [hcnt11, wilsonCI_zero], hpot11, ?_, hpot10_pos, hI1,
    show I 1 ≠ ⟨0, 1⟩ by rw [hI1]; decide⟩
  rw [regretChangePotentialByArm_of_ne (by decide)]; ring

private lemma wilsonInterval_lower_lt_self {pHat α : ℝ} (h0 : 0 < pHat) (h1 : pHat ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (hα : α ∈ Set.Ioo 0 1) :
    (wilsonInterval pHat n α).1 < pHat := by
  rw [wilsonInterval_def, wilsonBounds_def]
  split_ifs with hn0
  · omega
  dsimp only
  rw [wilsonLower_def]
  set z := normalCrit α
  set ν := (n : ℝ)
  have hz : 0 < z := normalCrit_pos hα
  have hν : 0 < ν := Nat.cast_pos.mpr hn
  have hdisc_pos : 0 < wilsonDisc ν z pHat :=
    wilsonDisc_pos_of_mem_Icc hν.le hz ⟨h0.le, h1⟩
  have hgap : z ^ 2 * (1 - 2 * pHat) < z * √(wilsonDisc ν z pHat) := by
    rcases le_or_gt (1 - 2 * pHat) 0 with hle | hlt
    · have hlhs : z ^ 2 * (1 - 2 * pHat) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hle
      have hrhs : 0 < z * √(wilsonDisc ν z pHat) :=
        mul_pos hz (Real.sqrt_pos.mpr hdisc_pos)
      exact hlhs.trans_lt hrhs
    · have hp1 : 0 < 1 - pHat := by linarith
      have hsq : (z ^ 2 * (1 - 2 * pHat)) ^ 2 < (z * √(wilsonDisc ν z pHat)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hdisc_pos.le, wilsonDisc_def]
        have hdiff : z ^ 2 * (z ^ 2 + 4 * ν * pHat * (1 - pHat)) -
            (z ^ 2 * (1 - 2 * pHat)) ^ 2 =
            4 * z ^ 4 * pHat * (1 - pHat) + 4 * ν * z ^ 2 * pHat * (1 - pHat) := by ring
        have hpos1 : 0 < 4 * z ^ 4 * pHat * (1 - pHat) := by positivity
        have hpos2 : 0 < 4 * ν * z ^ 2 * pHat * (1 - pHat) := by positivity
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hz.le (Real.sqrt_nonneg _)) hsq
  have hden : 0 < 2 * (ν + z ^ 2) := by positivity
  have heq1 : (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) -
      z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) =
      (2 * ν * pHat + z ^ 2 - z * √(wilsonDisc ν z pHat)) / (2 * (ν + z ^ 2)) := by
    have : ν + z ^ 2 ≠ 0 := by positivity
    field_simp
  rw [heq1, div_lt_iff₀ hden]
  linarith

/-- **Multi-bandit zero-pull starvation counterexample for zero-initialized Wilson `RCP`**: for
`M = 2`, any `K : Fin 2 → ℕ`, any `α ∈ (0, 1)`, and any `[0, 1]`-bounded reward stream `X` with
strictly positive initial-arm rewards `∀ s, 0 < X 0 0 s`, zero-initialized Wilson `RCP` picks
`(0, 0)` at `t = 0` and subsequently assigns `0` potential to every unpulled arm in bandit `1` and
strictly positive potential to bandit `0`'s empirical winner at every step `t ≥ 1`, so bandit `1` is
never pulled (`(I t).1 = 0`, `pullCount I t 1 k = 0`, and `banditPullCount I t 1 = 0` for all `t`).
-/
theorem wilson_rcp_never_pulls_second_bandit {K : Fin 2 → ℕ} [∀ m, NeZero (K m)] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : (m : Fin 2) → Fin (K m) → ℕ → ℝ}
    (hX : ∀ m k s, X m k s ∈ Set.Icc (0 : ℝ) 1) (hX0 : ∀ s, 0 < X 0 0 s) :
    (∀ t, (rcpWilsonPullSeq (K := K) α X t).1 = 0) ∧
      (∀ t k, pullCount (rcpWilsonPullSeq (K := K) α X) t 1 k = 0) ∧
      (∀ t, banditPullCount (rcpWilsonPullSeq (K := K) α X) t 1 = 0) := by
  let I := rcpWilsonPullSeq (K := K) α X
  have hI0 : I 0 = ⟨0, 0⟩ := by
    have hbest0 : ∀ m : Fin 2, empiricalBestMean (empiricalMean I X 0 m) = 0 := fun m ↦
      le_antisymm
        (by rw [empiricalBestMean_def]; exact Finset.sup'_le _ _ fun k _ ↦ by simp)
        (by simpa [empiricalMean_zero] using le_empiricalBestMean (empiricalMean I X 0 m) 0)
    have hpot0 : ∀ p : ArmIndex K, rcpPotentialAt (wilsonCI α) I X 0 p = 0 := fun p ↦ by
      rw [rcpPotentialAt_def]; dsimp only; rw [hbest0 p.1]; simp
    have hchoose : I 0 = defaultChooseArm (rcpPotentialAt (wilsonCI α) I X 0) := by
      dsimp [I]; rw [rcpWilsonPullSeq_def]; exact rcpPullSeq_eq_chooseArm _ _ _ 0
    rw [hchoose, defaultChooseArm_def]
    have hk0 : ∀ m : Fin 2, defaultChooseInBandit
        (fun k : Fin (K m) ↦ rcpPotentialAt (wilsonCI α) I X 0 ⟨m, k⟩) = 0 := fun m ↦ by
      rw [defaultChooseInBandit_eq_iff]
      exact ⟨fun j ↦ by simp [hpot0], fun i hi ↦ absurd hi (Fin.not_lt_zero i)⟩
    have hm0 : defaultChooseInBandit (fun m : Fin 2 ↦
        rcpPotentialAt (wilsonCI α) I X 0
          ⟨m, defaultChooseInBandit (fun k ↦ rcpPotentialAt (wilsonCI α) I X 0 ⟨m, k⟩)⟩) = 0 := by
      rw [defaultChooseInBandit_eq_iff]
      exact ⟨fun j ↦ by simp [hpot0], fun i hi ↦ absurd hi (Fin.not_lt_zero i)⟩
    dsimp only; rw [hm0, hk0 0]
  have hfst : ∀ t, ∀ s ≤ t, (I s).1 = 0 := by
    intro t
    induction t with
    | zero => intro s hs; obtain rfl : s = 0 := Nat.le_zero.mp hs; rw [hI0]
    | succ t ih =>
      intro s hs
      rcases hs.lt_or_eq with hlt | rfl
      · exact ih s (Nat.lt_succ_iff.mp hlt)
      · have hcnt00 : 1 ≤ pullCount I (t + 1) 0 0 := by
          have h1 : pullCount I 1 0 0 = 1 := by simp [pullCount_succ, hI0]
          exact h1.symm.trans_le (pullCount_monotone I 0 0 (Nat.succ_le_succ (Nat.zero_le t)))
        have hmu00_pos : 0 < empiricalMean I X (t + 1) 0 0 := by
          rw [empiricalMean_def, sampleMean_of_ne_zero _ (by omega)]
          have hsum_pos : 0 < ∑ r ∈ Finset.range (pullCount I (t + 1) 0 0), X 0 0 r :=
            Finset.sum_pos (fun r _ ↦ hX0 r)
              ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (by omega))⟩
          exact div_pos hsum_pos (Nat.cast_pos.mpr hcnt00)
        let kStar := defaultChooseInBandit (empiricalMean I X (t + 1) 0)
        have hbest_eq : empiricalMean I X (t + 1) 0 kStar =
            empiricalBestMean (empiricalMean I X (t + 1) 0) := muHat_defaultChooseInBandit _
        have hbest_pos : 0 < empiricalMean I X (t + 1) 0 kStar := by
          rw [hbest_eq]; exact hmu00_pos.trans_le (le_empiricalBestMean _ 0)
        have hcnt_star_pos : 1 ≤ pullCount I (t + 1) 0 kStar := by
          by_contra h0
          have hz : pullCount I (t + 1) 0 kStar = 0 := by omega
          rw [empiricalMean_def, hz, sampleMean_zero] at hbest_pos
          exact lt_irrefl 0 hbest_pos
        have hbest_le1 : empiricalMean I X (t + 1) 0 kStar ≤ 1 :=
          (empiricalMean_mem_Icc I X zero_le_one hX (t + 1) 0 kStar).2
        have hpot0_pos : 0 < rcpPotentialAt (wilsonCI α) I X (t + 1) ⟨0, kStar⟩ := by
          rw [rcpPotentialAt_def]; dsimp only
          rw [← hbest_eq, regretChangePotential_self, wilsonCI_def]
          exact sub_pos.mpr (wilsonInterval_lower_lt_self hbest_pos hbest_le1 hcnt_star_pos hα)
        have hcnt1_zero : ∀ k : Fin (K 1), pullCount I (t + 1) 1 k = 0 := fun k ↦ by
          rw [pullCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r hr hEq
          have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h0 : (I r).1 = 0 := ih r hr_le
          have h1 : (1 : Fin 2) = 0 := (congrArg Sigma.fst hEq).symm.trans h0
          exact absurd h1 (by decide)
        have hbest1_zero : empiricalBestMean (empiricalMean I X (t + 1) 1) = 0 := by
          refine le_antisymm ?_ ?_
          · rw [empiricalBestMean_def]
            refine Finset.sup'_le _ _ fun k _ ↦ ?_
            rw [empiricalMean_def, hcnt1_zero k, sampleMean_zero]
          · simpa [empiricalMean_def, hcnt1_zero 0, sampleMean_zero] using
              le_empiricalBestMean (empiricalMean I X (t + 1) 1) 0
        have hpot1_zero : ∀ k : Fin (K 1), rcpPotentialAt (wilsonCI α) I X (t + 1) ⟨1, k⟩ = 0 :=
          fun k ↦ by
            rw [rcpPotentialAt_def]; dsimp only
            rw [hbest1_zero, empiricalMean_def, hcnt1_zero k, sampleMean_zero, wilsonCI_zero]
            simp
        have hmax : rcpPotentialAt (wilsonCI α) I X (t + 1) ⟨0, kStar⟩ ≤
            rcpPotentialAt (wilsonCI α) I X (t + 1) (I (t + 1)) := by
          dsimp [I]; rw [rcpWilsonPullSeq_def]
          exact rcpPotentialAt_le_rcpPullSeq (wilsonCI α) le_defaultChooseArm X (t + 1) ⟨0, kStar⟩
        rcases hIt : I (t + 1) with ⟨m₁, k₁⟩
        by_cases hm₁ : m₁ = 0
        · exact hm₁
        · exfalso
          have hm₁_1 : m₁ = 1 := by omega
          subst hm₁_1
          have hpot_z := hpot1_zero k₁
          rw [← hIt] at hpot_z
          linarith
  have h1 : ∀ t, (I t).1 = 0 := fun t ↦ hfst t t le_rfl
  have h2 : ∀ t k, pullCount I t 1 k = 0 := fun t k ↦ by
    rw [pullCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hEq
    have h0 := h1 r
    have hneq : (1 : Fin 2) = 0 := (congrArg Sigma.fst hEq).symm.trans h0
    exact absurd hneq (by decide)
  have h3 : ∀ t, banditPullCount I t 1 = 0 := fun t ↦ by
    rw [banditPullCount_def]
    exact Finset.sum_eq_zero fun k _ ↦ h2 t k
  exact ⟨h1, h2, h3⟩

end BoundaryCounterexamples

end Papers.arxiv_2507_00451
