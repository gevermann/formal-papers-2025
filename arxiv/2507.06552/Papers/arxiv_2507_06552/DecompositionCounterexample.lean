module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2507_06552.Posterior

/-!
# Multi-Target Counterexamples to Unconditioned Finite-Sample Decomposition and Optimality

This module constructs explicit finite-domain multi-target UDA classes refuting two unconditioned
finite-sample claims from Section 3.2 and Appendix B of Dong, Liu, and Mao (`arXiv:2507.06552v1`)
under standard Lean axioms:

1. `Papers.arxiv_2507_06552.exists_overallRisk_ne_expectation_sampleWiseRisk`: a 2-instance UDA
   class on `X = Fin 3`, `Y = Fin 2`, `α = Fin 2` and a constant $(1, 1)$-learner $\mathscr{A}$
   with $R(\mathscr{A}) = 2/3 \ne 14/27$, showing that the unconditioned marginal-posterior formula
   in Lemma 1 (`lem:key`, Eq. (16)) and Appendix B (`sec/Apdx.tex:69-77`) fails when $F$ and $Q$ are
   coupled given $S = s_{1,1}$.
2. `Papers.arxiv_2507_06552.exists_overallRisk_lt_optimalLearner`: a 2-instance UDA class on
   `X = Fin 2`, `Y = Fin 2`, `α = Fin 2` and a $(1, 1)$-learner $\mathscr{A}$ with strictly smaller
   overall target domain risk $R(\mathscr{A}) = 1/10 < 11/80 = R(\mathscr{A}^*_{1,1})$, showing
   that the unconditioned posterior learner `optimalLearner` need not minimize `overallRisk` when
   the target distribution varies across $\alpha$.

## Source correspondence

- Lemma 1 (`lem:key`, `sec/3opt.tex:64-77`), Appendix B (`sec/Apdx.tex:69-77`):
  `exists_overallRisk_ne_expectation_sampleWiseRisk`.
- Theorem 1 (`thm:optimal_mn`, `sec/3opt.tex:84-92`):
  `exists_overallRisk_lt_optimalLearner`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

/-! ### Common Fin-1 and UDASample Helpers -/

private theorem sum_fin1_fun {α : Type*} [Fintype α] (Φ : (Fin 1 → α) → ℝ) :
    (∑ v : Fin 1 → α, Φ v) = ∑ x : α, Φ (fun _ ↦ x) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) Φ (fun x ↦ Φ (fun _ ↦ x)) (fun v ↦ by
    refine congr_arg Φ ?_; ext i; rw [Subsingleton.elim i 0]; rfl)

private theorem sum_udaSample_one_one {X Y : Type*} [Fintype X] [Fintype Y]
    (Φ : UDASample X Y 1 1 → ℝ) :
    (∑ s : UDASample X Y 1 1, Φ s) =
      ∑ xs : X, ∑ xt : X, ∑ ys : Y, Φ (fun _ ↦ xs, fun _ ↦ xt, fun _ ↦ ys) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, sum_fin1_fun]

/-! ### Counterexample 1: Unconditioned Finite-Sample Decomposition (Lemma 1) -/

private def ceW0 : Fin 3 → ℝ := ![0, (2 : ℝ) / 3, (1 : ℝ) / 3]
private def ceW1 : Fin 3 → ℝ := ![0, (1 : ℝ) / 3, (2 : ℝ) / 3]

private def ceTargetDist0 : PMF (Fin 3) :=
  pmfOfRealWeights ceW0 (fun i ↦ by fin_cases i <;> norm_num [ceW0])
    (by simp [Fin.sum_univ_three, ceW0]; norm_num)

private def ceTargetDist1 : PMF (Fin 3) :=
  pmfOfRealWeights ceW1 (fun i ↦ by fin_cases i <;> norm_num [ceW1])
    (by simp [Fin.sum_univ_three, ceW1]; norm_num)

private def ceF0 : Fin 3 → Fin 2 := ![0, 1, 0]
private def ceF1 : Fin 3 → Fin 2 := ![0, 0, 1]
private def ceG0 : Fin 3 → Fin 2 := fun _ ↦ 0

private def cePriorWeight (p : Fin 2 × (Fin 3 → Fin 2)) : ℝ :=
  if p = (0, ceF0) then (1 : ℝ) / 2 else if p = (1, ceF1) then (1 : ℝ) / 2 else 0

private theorem cePriorWeight_nonneg (p : Fin 2 × (Fin 3 → Fin 2)) : 0 ≤ cePriorWeight p := by
  dsimp [cePriorWeight]; split_ifs <;> norm_num

private theorem sum_cePriorWeight : ∑ p : Fin 2 × (Fin 3 → Fin 2), cePriorWeight p = 1 := by
  have hne : ((0 : Fin 2), ceF0) ≠ (1, ceF1) := by
    intro h; have h1 : (0 : Fin 2) = 1 := congr_arg Prod.fst h; revert h1; decide
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : Fin 2), ceF0))]
  have hmem : ((1 : Fin 2), ceF1) ∈ Finset.univ.erase ((0 : Fin 2), ceF0) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ (Finset.univ.erase ((0 : Fin 2), ceF0)).erase ((1 : Fin 2), ceF1),
      cePriorWeight x = 0 := Finset.sum_eq_zero (fun x hx ↦ by
    have hx1 : x ≠ (1, ceF1) := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ (0, ceF0) := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [cePriorWeight, hx0, hx1])
  rw [hrest, add_zero]; simp [cePriorWeight, hne.symm]; norm_num

private def ceUDAClass : UDAClass (Fin 2) (Fin 3) (Fin 2) where
  sourceDist := fun _ ↦ PMF.pure 0
  targetDist := fun a ↦ if a = 0 then ceTargetDist0 else ceTargetDist1
  prior := pmfOfRealWeights cePriorWeight cePriorWeight_nonneg sum_cePriorWeight

private def ceLearner : Learner (Fin 3) (Fin 2) 1 1 := fun _ ↦ PMF.pure ceG0

private theorem sum_prior_pair_ceUDAClass {R : Fin 2 → (Fin 3 → Fin 2) → ℝ} :
    (∑ a : Fin 2, ∑ f : Fin 3 → Fin 2, (ceUDAClass.prior (a, f)).toReal * R a f) =
      (1 / 2 : ℝ) * R 0 ceF0 + (1 / 2 : ℝ) * R 1 ceF1 := by
  have h0 : ∀ f : Fin 3 → Fin 2, (ceUDAClass.prior (0, f)).toReal * R 0 f =
      if f = ceF0 then (1 / 2 : ℝ) * R 0 ceF0 else 0 := fun f ↦ by
    rw [ceUDAClass, pmfOfRealWeights_toReal]; dsimp [cePriorWeight]
    by_cases hf : f = ceF0 <;> simp [hf]
  have h1 : ∀ f : Fin 3 → Fin 2, (ceUDAClass.prior (1, f)).toReal * R 1 f =
      if f = ceF1 then (1 / 2 : ℝ) * R 1 ceF1 else 0 := fun f ↦ by
    rw [ceUDAClass, pmfOfRealWeights_toReal]; dsimp [cePriorWeight]
    by_cases hf : f = ceF1 <;> simp [hf]
  rw [Fin.sum_univ_two]; simp_rw [h0, h1]; simp

private theorem targetRisk_ce0 : targetRisk ceTargetDist0 ceF0 ceG0 = 2 / 3 := by
  rw [targetRisk_def, Fin.sum_univ_three]; simp [ceTargetDist0, ceW0, ceF0, ceG0]

private theorem targetRisk_ce1 : targetRisk ceTargetDist1 ceF1 ceG0 = 2 / 3 := by
  rw [targetRisk_def, Fin.sum_univ_three]; simp [ceTargetDist1, ceW1, ceF1, ceG0]

private theorem targetRisk_ce01 : targetRisk ceTargetDist0 ceF1 ceG0 = 1 / 3 := by
  rw [targetRisk_def, Fin.sum_univ_three]; simp [ceTargetDist0, ceW0, ceF1, ceG0]

private theorem targetRisk_ce10 : targetRisk ceTargetDist1 ceF0 ceG0 = 1 / 3 := by
  rw [targetRisk_def, Fin.sum_univ_three]; simp [ceTargetDist1, ceW1, ceF0, ceG0]

private theorem sum_ceLearner_apply (s : UDASample (Fin 3) (Fin 2) 1 1)
    (Φ : (Fin 3 → Fin 2) → ℝ) :
    (∑ g : Fin 3 → Fin 2, (ceLearner s g).toReal * Φ g) = Φ ceG0 := by
  rw [Finset.sum_eq_single ceG0]
  · simp [ceLearner]
  · intro g _ hg; simp [ceLearner, PMF.pure_apply, hg]
  · intro h; exact (h (Finset.mem_univ ceG0)).elim

private theorem overallRisk_ceUDAClass : overallRisk ceUDAClass ceLearner = 2 / 3 := by
  rw [overallRisk_def, sum_prior_pair_ceUDAClass]
  have hL0 : learnerInstanceRisk (ceUDAClass.sourceDist 0) (ceUDAClass.targetDist 0)
      ceF0 ceLearner = 2 / 3 := by
    simp only [learnerInstanceRisk_def, sum_ceLearner_apply, ← Finset.sum_mul, sum_sampleProb,
      one_mul]; exact targetRisk_ce0
  have hL1 : learnerInstanceRisk (ceUDAClass.sourceDist 1) (ceUDAClass.targetDist 1)
      ceF1 ceLearner = 2 / 3 := by
    simp only [learnerInstanceRisk_def, sum_ceLearner_apply, ← Finset.sum_mul, sum_sampleProb,
      one_mul]; exact targetRisk_ce1
  rw [hL0, hL1]; norm_num

private def ceSample (xt : Fin 3) : UDASample (Fin 3) (Fin 2) 1 1 :=
  (fun _ ↦ 0, fun _ ↦ xt, fun _ ↦ 0)

private theorem sampleProb_ce0 (s : UDASample (Fin 3) (Fin 2) 1 1) :
    sampleProb (ceUDAClass.sourceDist 0) (ceUDAClass.targetDist 0) ceF0 s =
      if s.1 0 = 0 ∧ s.2.2 0 = 0 then ceW0 (s.2.1 0) else 0 := by
  rw [sampleProb_def, vecProb_def, vecProb_def, Fin.prod_univ_one, Fin.prod_univ_one]
  change (if s.2.2 = labelVec ceF0 s.1 then
      ((PMF.pure (0 : Fin 3)) (s.1 0)).toReal * (ceTargetDist0 (s.2.1 0)).toReal else 0) = _
  rw [ceTargetDist0, pmfOfRealWeights_toReal]
  by_cases hx : s.1 0 = 0
  · by_cases hy : s.2.2 0 = 0
    · have hlbl : s.2.2 = labelVec ceF0 s.1 := by
        ext i; rw [Subsingleton.elim i 0, labelVec_apply, hx, hy]; rfl
      simp [hx, hy, hlbl]
    · have hlbl : s.2.2 ≠ labelVec ceF0 s.1 := fun h ↦
        hy (by simpa [labelVec_apply, hx, ceF0] using congr_fun h 0)
      simp [hx, hy, hlbl]
  · simp [hx, PMF.pure_apply]

private theorem sampleProb_ce1 (s : UDASample (Fin 3) (Fin 2) 1 1) :
    sampleProb (ceUDAClass.sourceDist 1) (ceUDAClass.targetDist 1) ceF1 s =
      if s.1 0 = 0 ∧ s.2.2 0 = 0 then ceW1 (s.2.1 0) else 0 := by
  rw [sampleProb_def, vecProb_def, vecProb_def, Fin.prod_univ_one, Fin.prod_univ_one]
  change (if s.2.2 = labelVec ceF1 s.1 then
      ((PMF.pure (0 : Fin 3)) (s.1 0)).toReal * (ceTargetDist1 (s.2.1 0)).toReal else 0) = _
  rw [ceTargetDist1, pmfOfRealWeights_toReal]
  by_cases hx : s.1 0 = 0
  · by_cases hy : s.2.2 0 = 0
    · have hlbl : s.2.2 = labelVec ceF1 s.1 := by
        ext i; rw [Subsingleton.elim i 0, labelVec_apply, hx, hy]; rfl
      simp [hx, hy, hlbl]
    · have hlbl : s.2.2 ≠ labelVec ceF1 s.1 := fun h ↦
        hy (by simpa [labelVec_apply, hx, ceF1] using congr_fun h 0)
      simp [hx, hy, hlbl]
  · simp [hx, PMF.pure_apply]

private theorem sampleMarginalWeight_ceSample1 :
    sampleMarginalWeight ceUDAClass (ceSample 1) = 1 / 2 := by
  rw [sampleMarginalWeight_def]; simp only [jointSampleWeight_def]
  rw [sum_prior_pair_ceUDAClass, sampleProb_ce0, sampleProb_ce1]; simp [ceW0, ceW1, ceSample]
  norm_num

private theorem sampleMarginalWeight_ceSample2 :
    sampleMarginalWeight ceUDAClass (ceSample 2) = 1 / 2 := by
  rw [sampleMarginalWeight_def]; simp only [jointSampleWeight_def]
  rw [sum_prior_pair_ceUDAClass, sampleProb_ce0, sampleProb_ce1]; simp [ceW0, ceW1, ceSample]
  norm_num

private theorem sampleWiseRisk_ceUDAClass_mul_marginal
    (s : UDASample (Fin 3) (Fin 2) 1 1) (q : PMF (Fin 3)) :
    sampleWiseRisk ceUDAClass ceLearner s q * sampleMarginalWeight ceUDAClass s =
      (1 / 2 : ℝ) * sampleProb (ceUDAClass.sourceDist 0) (ceUDAClass.targetDist 0) ceF0 s *
        targetRisk q ceF0 ceG0 +
      (1 / 2 : ℝ) * sampleProb (ceUDAClass.sourceDist 1) (ceUDAClass.targetDist 1) ceF1 s *
        targetRisk q ceF1 ceG0 := by
  rw [sampleWiseRisk_eq_sum_targetRisk, Finset.sum_mul]
  simp_rw [sum_ceLearner_apply,
    mul_right_comm _ (targetRisk q _ ceG0) (sampleMarginalWeight ceUDAClass s),
    posteriorClassifier_toReal_mul_sampleMarginalWeight]
  have hswap : (∑ f : Fin 3 → Fin 2, (∑ a : Fin 2, jointSampleWeight ceUDAClass a f s) *
      targetRisk q f ceG0) =
    ∑ a : Fin 2, ∑ f : Fin 3 → Fin 2, (ceUDAClass.prior (a, f)).toReal *
      (sampleProb (ceUDAClass.sourceDist a) (ceUDAClass.targetDist a) f s *
        targetRisk q f ceG0) := by
    simp_rw [Finset.sum_mul, jointSampleWeight_def, mul_assoc]; rw [Finset.sum_comm]
  rw [hswap, sum_prior_pair_ceUDAClass]; ring

private theorem sampleWiseRisk_ceSample1_q0 :
    sampleWiseRisk ceUDAClass ceLearner (ceSample 1) ceTargetDist0 = 5 / 9 := by
  have hprod := sampleWiseRisk_ceUDAClass_mul_marginal (ceSample 1) ceTargetDist0
  rw [sampleMarginalWeight_ceSample1, sampleProb_ce0, sampleProb_ce1,
    targetRisk_ce0, targetRisk_ce01] at hprod
  have hs0 : (ceSample 1).1 0 = 0 := rfl
  have hs1 : (ceSample 1).2.2 0 = 0 := rfl
  have hs2 : (ceSample 1).2.1 0 = 1 := rfl
  rw [hs0, hs1, hs2] at hprod
  norm_num [ceW0, ceW1] at hprod; linarith

private theorem sampleWiseRisk_ceSample2_q0 :
    sampleWiseRisk ceUDAClass ceLearner (ceSample 2) ceTargetDist0 = 4 / 9 := by
  have hprod := sampleWiseRisk_ceUDAClass_mul_marginal (ceSample 2) ceTargetDist0
  rw [sampleMarginalWeight_ceSample2, sampleProb_ce0, sampleProb_ce1,
    targetRisk_ce0, targetRisk_ce01] at hprod
  have hs0 : (ceSample 2).1 0 = 0 := rfl
  have hs1 : (ceSample 2).2.2 0 = 0 := rfl
  have hs2 : (ceSample 2).2.1 0 = 2 := rfl
  rw [hs0, hs1, hs2] at hprod
  norm_num [ceW0, ceW1] at hprod; linarith

private theorem sampleWiseRisk_ceSample1_q1 :
    sampleWiseRisk ceUDAClass ceLearner (ceSample 1) ceTargetDist1 = 4 / 9 := by
  have hprod := sampleWiseRisk_ceUDAClass_mul_marginal (ceSample 1) ceTargetDist1
  rw [sampleMarginalWeight_ceSample1, sampleProb_ce0, sampleProb_ce1,
    targetRisk_ce10, targetRisk_ce1] at hprod
  have hs0 : (ceSample 1).1 0 = 0 := rfl
  have hs1 : (ceSample 1).2.2 0 = 0 := rfl
  have hs2 : (ceSample 1).2.1 0 = 1 := rfl
  rw [hs0, hs1, hs2] at hprod
  norm_num [ceW0, ceW1] at hprod; linarith

private theorem sampleWiseRisk_ceSample2_q1 :
    sampleWiseRisk ceUDAClass ceLearner (ceSample 2) ceTargetDist1 = 5 / 9 := by
  have hprod := sampleWiseRisk_ceUDAClass_mul_marginal (ceSample 2) ceTargetDist1
  rw [sampleMarginalWeight_ceSample2, sampleProb_ce0, sampleProb_ce1,
    targetRisk_ce10, targetRisk_ce1] at hprod
  have hs0 : (ceSample 2).1 0 = 0 := rfl
  have hs1 : (ceSample 2).2.2 0 = 0 := rfl
  have hs2 : (ceSample 2).2.1 0 = 2 := rfl
  rw [hs0, hs1, hs2] at hprod
  norm_num [ceW0, ceW1] at hprod; linarith

private theorem sum_samples_ce0 :
    (∑ s : UDASample (Fin 3) (Fin 2) 1 1,
      sampleProb (ceUDAClass.sourceDist 0) (ceUDAClass.targetDist 0) ceF0 s *
        sampleWiseRisk ceUDAClass ceLearner s (ceUDAClass.targetDist 0)) = 14 / 27 := by
  rw [sum_udaSample_one_one]; simp_rw [sampleProb_ce0]; rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, ite_false, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_two, ite_true]; rw [Fin.sum_univ_three]
  change ceW0 0 * sampleWiseRisk ceUDAClass ceLearner (ceSample 0) ceTargetDist0 +
    ceW0 1 * sampleWiseRisk ceUDAClass ceLearner (ceSample 1) ceTargetDist0 +
    ceW0 2 * sampleWiseRisk ceUDAClass ceLearner (ceSample 2) ceTargetDist0 = 14 / 27
  rw [sampleWiseRisk_ceSample1_q0, sampleWiseRisk_ceSample2_q0]; simp [ceW0]; norm_num

private theorem sum_samples_ce1 :
    (∑ s : UDASample (Fin 3) (Fin 2) 1 1,
      sampleProb (ceUDAClass.sourceDist 1) (ceUDAClass.targetDist 1) ceF1 s *
        sampleWiseRisk ceUDAClass ceLearner s (ceUDAClass.targetDist 1)) = 14 / 27 := by
  rw [sum_udaSample_one_one]; simp_rw [sampleProb_ce1]; rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, ite_false, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_two, ite_true]; rw [Fin.sum_univ_three]
  change ceW1 0 * sampleWiseRisk ceUDAClass ceLearner (ceSample 0) ceTargetDist1 +
    ceW1 1 * sampleWiseRisk ceUDAClass ceLearner (ceSample 1) ceTargetDist1 +
    ceW1 2 * sampleWiseRisk ceUDAClass ceLearner (ceSample 2) ceTargetDist1 = 14 / 27
  rw [sampleWiseRisk_ceSample1_q1, sampleWiseRisk_ceSample2_q1]; simp [ceW1]; norm_num

/-- Multi-target counterexample to unconditioned Lemma 1 (`lem:key`, Eq. (16)): there exists a
UDA class $\pi$ on `X = Fin 3`, `Y = Fin 2`, `α = Fin 2` and a $(1, 1)$-learner $\mathscr{A}_{1,1}$
with $R(\mathscr{A}_{1,1}) = 2/3$ whereas the expected unconditioned sample-wise risk is
$14/27 \ne 2/3$. -/
theorem exists_overallRisk_ne_expectation_sampleWiseRisk :
    ∃ (π : UDAClass (Fin 2) (Fin 3) (Fin 2)) (A : Learner (Fin 3) (Fin 2) 1 1),
      overallRisk π A = 2 / 3 ∧
      (∑ a : Fin 2, ∑ f : Fin 3 → Fin 2, (π.prior (a, f)).toReal *
        ∑ s : UDASample (Fin 3) (Fin 2) 1 1,
          sampleProb (π.sourceDist a) (π.targetDist a) f s *
            sampleWiseRisk π A s (π.targetDist a)) = 14 / 27 ∧
      overallRisk π A ≠
        ∑ a : Fin 2, ∑ f : Fin 3 → Fin 2, (π.prior (a, f)).toReal *
          ∑ s : UDASample (Fin 3) (Fin 2) 1 1,
            sampleProb (π.sourceDist a) (π.targetDist a) f s *
              sampleWiseRisk π A s (π.targetDist a) := by
  refine ⟨ceUDAClass, ceLearner, overallRisk_ceUDAClass, ?_, ?_⟩
  · rw [sum_prior_pair_ceUDAClass, sum_samples_ce0, sum_samples_ce1]; norm_num
  · rw [overallRisk_ceUDAClass, sum_prior_pair_ceUDAClass, sum_samples_ce0, sum_samples_ce1]
    norm_num

/-! ### Counterexample 2: Unconditioned Overall Optimality (Theorem 1) -/

private def optW0 : Fin 2 → ℝ := ![(3 : ℝ) / 4, (1 : ℝ) / 4]
private def optW1 : Fin 2 → ℝ := ![(1 : ℝ) / 4, (3 : ℝ) / 4]

private def optTargetDist0 : PMF (Fin 2) :=
  pmfOfRealWeights optW0 (fun i ↦ by fin_cases i <;> norm_num [optW0])
    (by simp [Fin.sum_univ_two, optW0]; norm_num)

private def optTargetDist1 : PMF (Fin 2) :=
  pmfOfRealWeights optW1 (fun i ↦ by fin_cases i <;> norm_num [optW1])
    (by simp [Fin.sum_univ_two, optW1]; norm_num)

private def optF0 : Fin 2 → Fin 2 := ![0, 0]
private def optF1 : Fin 2 → Fin 2 := ![0, 1]

private def optPriorWeight (p : Fin 2 × (Fin 2 → Fin 2)) : ℝ :=
  if p = (0, optF0) then (2 : ℝ) / 5 else if p = (1, optF1) then (3 : ℝ) / 5 else 0

private theorem optPriorWeight_nonneg (p : Fin 2 × (Fin 2 → Fin 2)) : 0 ≤ optPriorWeight p := by
  dsimp [optPriorWeight]; split_ifs <;> norm_num

private theorem sum_optPriorWeight : ∑ p : Fin 2 × (Fin 2 → Fin 2), optPriorWeight p = 1 := by
  have hne : ((0 : Fin 2), optF0) ≠ (1, optF1) := by
    intro h; have h1 : (0 : Fin 2) = 1 := congr_arg Prod.fst h; revert h1; decide
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : Fin 2), optF0))]
  have hmem : ((1 : Fin 2), optF1) ∈ Finset.univ.erase ((0 : Fin 2), optF0) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ (Finset.univ.erase ((0 : Fin 2), optF0)).erase ((1 : Fin 2), optF1),
      optPriorWeight x = 0 := Finset.sum_eq_zero (fun x hx ↦ by
    have hx1 : x ≠ (1, optF1) := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ (0, optF0) := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [optPriorWeight, hx0, hx1])
  rw [hrest, add_zero]; simp [optPriorWeight, hne.symm]; norm_num

private def optUDAClass : UDAClass (Fin 2) (Fin 2) (Fin 2) where
  sourceDist := fun _ ↦ PMF.pure 0
  targetDist := fun a ↦ if a = 0 then optTargetDist0 else optTargetDist1
  prior := pmfOfRealWeights optPriorWeight optPriorWeight_nonneg sum_optPriorWeight

private def optBetterLearner : Learner (Fin 2) (Fin 2) 1 1 := fun _ ↦ PMF.pure optF1

private theorem sum_prior_pair_optUDAClass {R : Fin 2 → (Fin 2 → Fin 2) → ℝ} :
    (∑ a : Fin 2, ∑ f : Fin 2 → Fin 2, (optUDAClass.prior (a, f)).toReal * R a f) =
      (2 / 5 : ℝ) * R 0 optF0 + (3 / 5 : ℝ) * R 1 optF1 := by
  have h0 : ∀ f : Fin 2 → Fin 2, (optUDAClass.prior (0, f)).toReal * R 0 f =
      if f = optF0 then (2 / 5 : ℝ) * R 0 optF0 else 0 := fun f ↦ by
    rw [optUDAClass, pmfOfRealWeights_toReal]; dsimp [optPriorWeight]
    by_cases hf : f = optF0 <;> simp [hf]
  have h1 : ∀ f : Fin 2 → Fin 2, (optUDAClass.prior (1, f)).toReal * R 1 f =
      if f = optF1 then (3 / 5 : ℝ) * R 1 optF1 else 0 := fun f ↦ by
    rw [optUDAClass, pmfOfRealWeights_toReal]; dsimp [optPriorWeight]
    by_cases hf : f = optF1 <;> simp [hf]
  rw [Fin.sum_univ_two]; simp_rw [h0, h1]; simp

private def optSample (xt : Fin 2) : UDASample (Fin 2) (Fin 2) 1 1 :=
  (fun _ ↦ 0, fun _ ↦ xt, fun _ ↦ 0)

private theorem sampleProb_opt0 (s : UDASample (Fin 2) (Fin 2) 1 1) :
    sampleProb (optUDAClass.sourceDist 0) (optUDAClass.targetDist 0) optF0 s =
      if s.1 0 = 0 ∧ s.2.2 0 = 0 then optW0 (s.2.1 0) else 0 := by
  rw [sampleProb_def, vecProb_def, vecProb_def, Fin.prod_univ_one, Fin.prod_univ_one]
  change (if s.2.2 = labelVec optF0 s.1 then
      ((PMF.pure (0 : Fin 2)) (s.1 0)).toReal * (optTargetDist0 (s.2.1 0)).toReal else 0) = _
  rw [optTargetDist0, pmfOfRealWeights_toReal]
  by_cases hx : s.1 0 = 0
  · by_cases hy : s.2.2 0 = 0
    · have hlbl : s.2.2 = labelVec optF0 s.1 := by
        ext i; rw [Subsingleton.elim i 0, labelVec_apply, hx, hy]; rfl
      simp [hx, hy, hlbl]
    · have hlbl : s.2.2 ≠ labelVec optF0 s.1 := fun h ↦
        hy (by simpa [labelVec_apply, hx, optF0] using congr_fun h 0)
      simp [hx, hy, hlbl]
  · simp [hx, PMF.pure_apply]

private theorem sampleProb_opt1 (s : UDASample (Fin 2) (Fin 2) 1 1) :
    sampleProb (optUDAClass.sourceDist 1) (optUDAClass.targetDist 1) optF1 s =
      if s.1 0 = 0 ∧ s.2.2 0 = 0 then optW1 (s.2.1 0) else 0 := by
  rw [sampleProb_def, vecProb_def, vecProb_def, Fin.prod_univ_one, Fin.prod_univ_one]
  change (if s.2.2 = labelVec optF1 s.1 then
      ((PMF.pure (0 : Fin 2)) (s.1 0)).toReal * (optTargetDist1 (s.2.1 0)).toReal else 0) = _
  rw [optTargetDist1, pmfOfRealWeights_toReal]
  by_cases hx : s.1 0 = 0
  · by_cases hy : s.2.2 0 = 0
    · have hlbl : s.2.2 = labelVec optF1 s.1 := by
        ext i; rw [Subsingleton.elim i 0, labelVec_apply, hx, hy]; rfl
      simp [hx, hy, hlbl]
    · have hlbl : s.2.2 ≠ labelVec optF1 s.1 := fun h ↦
        hy (by simpa [labelVec_apply, hx, optF1] using congr_fun h 0)
      simp [hx, hy, hlbl]
  · simp [hx, PMF.pure_apply]

private theorem optBetterLearner_risk :
    overallRisk optUDAClass optBetterLearner = 1 / 10 := by
  rw [overallRisk_def, sum_prior_pair_optUDAClass]
  have hsum : ∀ s : UDASample (Fin 2) (Fin 2) 1 1,
      (∑ g : Fin 2 → Fin 2, (optBetterLearner s g).toReal *
        targetRisk (optUDAClass.targetDist 0) optF0 g) =
      targetRisk optTargetDist0 optF0 optF1 := fun s ↦ by
    rw [Finset.sum_eq_single optF1]
    · simp [optBetterLearner, optUDAClass]
    · intro g _ hg; simp [optBetterLearner, PMF.pure_apply, hg]
    · intro h; exact (h (Finset.mem_univ optF1)).elim
  have hsum1 : ∀ s : UDASample (Fin 2) (Fin 2) 1 1,
      (∑ g : Fin 2 → Fin 2, (optBetterLearner s g).toReal *
        targetRisk (optUDAClass.targetDist 1) optF1 g) =
      targetRisk optTargetDist1 optF1 optF1 := fun s ↦ by
    rw [Finset.sum_eq_single optF1]
    · simp [optBetterLearner, optUDAClass]
    · intro g _ hg; simp [optBetterLearner, PMF.pure_apply, hg]
    · intro h; exact (h (Finset.mem_univ optF1)).elim
  have hL0 : learnerInstanceRisk (optUDAClass.sourceDist 0) (optUDAClass.targetDist 0)
      optF0 optBetterLearner = 1 / 4 := by
    simp only [learnerInstanceRisk_def, hsum, ← Finset.sum_mul, sum_sampleProb, one_mul]
    rw [targetRisk_def, Fin.sum_univ_two]; simp [optTargetDist0, optW0, optF0, optF1]
  have hL1 : learnerInstanceRisk (optUDAClass.sourceDist 1) (optUDAClass.targetDist 1)
      optF1 optBetterLearner = 0 := by
    simp only [learnerInstanceRisk_def, hsum1, targetRisk_self, mul_zero, Finset.sum_const_zero]
  rw [hL0, hL1]; norm_num

private theorem opt_f0_ne_f1 : optF0 ≠ optF1 := by
  intro h; have h1 := congr_fun h 1; revert h1; decide

private theorem posteriorClassifier_optSample0 (f : Fin 2 → Fin 2) :
    (posteriorClassifier optUDAClass (optSample 0) f).toReal =
      if f = optF0 then (2 : ℝ) / 3 else if f = optF1 then (1 : ℝ) / 3 else 0 := by
  have hm : sampleMarginalWeight optUDAClass (optSample 0) = 9 / 20 := by
    rw [sampleMarginalWeight_def]; simp only [jointSampleWeight_def]
    rw [sum_prior_pair_optUDAClass, sampleProb_opt0, sampleProb_opt1]
    simp [optW0, optW1, optSample]; norm_num
  rw [posteriorClassifier_toReal_of_pos optUDAClass (by rw [hm]; norm_num), posteriorWeight_def, hm]
  have hnum : (∑ a : Fin 2, jointSampleWeight optUDAClass a f (optSample 0)) =
      if f = optF0 then (3 : ℝ) / 10 else if f = optF1 then (3 : ℝ) / 20 else 0 := by
    rw [Fin.sum_univ_two]
    have hj0 : jointSampleWeight optUDAClass 0 f (optSample 0) =
        if f = optF0 then (3 : ℝ) / 10 else 0 := by
      rw [jointSampleWeight_def]
      by_cases hf : f = optF0
      · subst hf; rw [sampleProb_opt0]; rw [optUDAClass, pmfOfRealWeights_toReal]
        simp [optPriorWeight, optW0, optSample]; norm_num
      · rw [optUDAClass, pmfOfRealWeights_toReal]; dsimp [optPriorWeight]; simp [hf]
    have hj1 : jointSampleWeight optUDAClass 1 f (optSample 0) =
        if f = optF1 then (3 : ℝ) / 20 else 0 := by
      rw [jointSampleWeight_def]
      by_cases hf : f = optF1
      · subst hf; rw [sampleProb_opt1]; rw [optUDAClass, pmfOfRealWeights_toReal]
        simp [optPriorWeight, optW1, optSample]; norm_num
      · rw [optUDAClass, pmfOfRealWeights_toReal]; dsimp [optPriorWeight]; simp [hf]
    rw [hj0, hj1]
    by_cases hf0 : f = optF0
    · subst hf0; simp [opt_f0_ne_f1]
    · by_cases hf1 : f = optF1
      · subst hf1; simp [opt_f0_ne_f1.symm]
      · simp [hf0, hf1]
  rw [hnum]
  by_cases hf0 : f = optF0
  · simp [hf0]; norm_num
  · by_cases hf1 : f = optF1
    · subst hf1; simp [opt_f0_ne_f1.symm]; norm_num
    · simp [hf0, hf1]

private theorem posteriorClassifier_optSample1 (f : Fin 2 → Fin 2) :
    (posteriorClassifier optUDAClass (optSample 1) f).toReal =
      if f = optF0 then (2 : ℝ) / 11 else if f = optF1 then (9 : ℝ) / 11 else 0 := by
  have hm : sampleMarginalWeight optUDAClass (optSample 1) = 11 / 20 := by
    rw [sampleMarginalWeight_def]; simp only [jointSampleWeight_def]
    rw [sum_prior_pair_optUDAClass, sampleProb_opt0, sampleProb_opt1]
    simp [optW0, optW1, optSample]; norm_num
  rw [posteriorClassifier_toReal_of_pos optUDAClass (by rw [hm]; norm_num), posteriorWeight_def, hm]
  have hnum : (∑ a : Fin 2, jointSampleWeight optUDAClass a f (optSample 1)) =
      if f = optF0 then (1 : ℝ) / 10 else if f = optF1 then (9 : ℝ) / 20 else 0 := by
    rw [Fin.sum_univ_two]
    have hj0 : jointSampleWeight optUDAClass 0 f (optSample 1) =
        if f = optF0 then (1 : ℝ) / 10 else 0 := by
      rw [jointSampleWeight_def]
      by_cases hf : f = optF0
      · subst hf; rw [sampleProb_opt0]; rw [optUDAClass, pmfOfRealWeights_toReal]
        simp [optPriorWeight, optW0, optSample]; norm_num
      · rw [optUDAClass, pmfOfRealWeights_toReal]; dsimp [optPriorWeight]; simp [hf]
    have hj1 : jointSampleWeight optUDAClass 1 f (optSample 1) =
        if f = optF1 then (9 : ℝ) / 20 else 0 := by
      rw [jointSampleWeight_def]
      by_cases hf : f = optF1
      · subst hf; rw [sampleProb_opt1]; rw [optUDAClass, pmfOfRealWeights_toReal]
        simp [optPriorWeight, optW1, optSample]; norm_num
      · rw [optUDAClass, pmfOfRealWeights_toReal]; dsimp [optPriorWeight]; simp [hf]
    rw [hj0, hj1]
    by_cases hf0 : f = optF0
    · subst hf0; simp [opt_f0_ne_f1]
    · by_cases hf1 : f = optF1
      · subst hf1; simp [opt_f0_ne_f1.symm]
      · simp [hf0, hf1]
  rw [hnum]
  by_cases hf0 : f = optF0
  · simp [hf0]; norm_num
  · by_cases hf1 : f = optF1
    · subst hf1; simp [opt_f0_ne_f1.symm]; norm_num
    · simp [hf0, hf1]

private theorem hardened_optSample0 :
    posteriorHardenedClassifier optUDAClass (optSample 0) = optF0 := by
  have hagg : ∀ (x y : Fin 2),
      (posteriorAggregatedClassifier optUDAClass (optSample 0) x y).toReal =
        if x = 0 then (if y = 0 then 1 else 0)
        else (if y = 0 then (2 : ℝ) / 3 else (1 : ℝ) / 3) := by
    intro x y
    rw [posteriorAggregatedClassifier_def, aggregateClassifier_toReal_apply]
    simp_rw [posteriorClassifier_optSample0]
    have hsplit : ∀ f : Fin 2 → Fin 2,
        (if f x = y then (if f = optF0 then (2 : ℝ) / 3 else if f = optF1 then 1 / 3 else 0)
          else 0) =
        (if f = optF0 then (if optF0 x = y then 2 / 3 else 0) else 0) +
          (if f = optF1 then (if optF1 x = y then 1 / 3 else 0) else 0) := fun f ↦ by
      by_cases hf0 : f = optF0
      · subst hf0; simp [opt_f0_ne_f1]
      · by_cases hf1 : f = optF1
        · subst hf1; simp [hf0]
        · simp [hf0, hf1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    fin_cases x <;> fin_cases y <;> norm_num [optF0, optF1]
  have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := fun y ↦ by fin_cases y <;> simp
  funext x
  fin_cases x
  · dsimp
    change posteriorHardenedClassifier optUDAClass (optSample 0) 0 = optF0 0
    have hlt := le_hardenClassifier_prob
      (posteriorAggregatedClassifier optUDAClass (optSample 0)) 0 0
    rw [hagg 0 0, hagg 0 _] at hlt
    rw [posteriorHardenedClassifier_def]
    rcases hfin2
        (hardenClassifier (posteriorAggregatedClassifier optUDAClass (optSample 0)) 0) with
      h | h
    · exact h.trans (by decide)
    · rw [h] at hlt; norm_num at hlt
  · dsimp
    change posteriorHardenedClassifier optUDAClass (optSample 0) 1 = optF0 1
    have hlt := le_hardenClassifier_prob
      (posteriorAggregatedClassifier optUDAClass (optSample 0)) 1 0
    rw [hagg 1 0, hagg 1 _] at hlt
    rw [posteriorHardenedClassifier_def]
    rcases hfin2
        (hardenClassifier (posteriorAggregatedClassifier optUDAClass (optSample 0)) 1) with
      h | h
    · exact h.trans (by decide)
    · rw [h] at hlt; norm_num at hlt

private theorem hardened_optSample1 :
    posteriorHardenedClassifier optUDAClass (optSample 1) = optF1 := by
  have hagg : ∀ (x y : Fin 2),
      (posteriorAggregatedClassifier optUDAClass (optSample 1) x y).toReal =
        if x = 0 then (if y = 0 then 1 else 0)
        else (if y = 0 then (2 : ℝ) / 11 else (9 : ℝ) / 11) := by
    intro x y
    rw [posteriorAggregatedClassifier_def, aggregateClassifier_toReal_apply]
    simp_rw [posteriorClassifier_optSample1]
    have hsplit : ∀ f : Fin 2 → Fin 2,
        (if f x = y then (if f = optF0 then (2 : ℝ) / 11 else if f = optF1 then 9 / 11 else 0)
          else 0) =
        (if f = optF0 then (if optF0 x = y then 2 / 11 else 0) else 0) +
          (if f = optF1 then (if optF1 x = y then 9 / 11 else 0) else 0) := fun f ↦ by
      by_cases hf0 : f = optF0
      · subst hf0; simp [opt_f0_ne_f1]
      · by_cases hf1 : f = optF1
        · subst hf1; simp [hf0]
        · simp [hf0, hf1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    fin_cases x <;> fin_cases y <;> norm_num [optF0, optF1]
  have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := fun y ↦ by fin_cases y <;> simp
  funext x
  fin_cases x
  · dsimp
    change posteriorHardenedClassifier optUDAClass (optSample 1) 0 = optF1 0
    have hlt := le_hardenClassifier_prob
      (posteriorAggregatedClassifier optUDAClass (optSample 1)) 0 0
    rw [hagg 0 0, hagg 0 _] at hlt
    rw [posteriorHardenedClassifier_def]
    rcases hfin2
        (hardenClassifier (posteriorAggregatedClassifier optUDAClass (optSample 1)) 0) with
      h | h
    · exact h.trans (by decide)
    · rw [h] at hlt; norm_num at hlt
  · dsimp
    change posteriorHardenedClassifier optUDAClass (optSample 1) 1 = optF1 1
    have hlt := le_hardenClassifier_prob
      (posteriorAggregatedClassifier optUDAClass (optSample 1)) 1 1
    rw [hagg 1 1, hagg 1 _] at hlt
    rw [posteriorHardenedClassifier_def]
    rcases hfin2
        (hardenClassifier (posteriorAggregatedClassifier optUDAClass (optSample 1)) 1) with
      h | h
    · rw [h] at hlt; norm_num at hlt
    · exact h.trans (by decide)

private theorem optimalLearner_optUDAClass_risk :
    overallRisk optUDAClass (optimalLearner optUDAClass : Learner (Fin 2) (Fin 2) 1 1) =
      11 / 80 := by
  have hsum : ∀ (s : UDASample (Fin 2) (Fin 2) 1 1) (q : PMF (Fin 2)) (f : Fin 2 → Fin 2),
      (∑ g : Fin 2 → Fin 2,
        ((optimalLearner optUDAClass : Learner (Fin 2) (Fin 2) 1 1) s g).toReal *
          targetRisk q f g) =
      targetRisk q f (posteriorHardenedClassifier optUDAClass s) := fun s q f ↦ by
    rw [Finset.sum_eq_single (posteriorHardenedClassifier optUDAClass s)]
    · simp [optimalLearner_def]
    · intro g _ hg; simp [optimalLearner_def, PMF.pure_apply, hg]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hL0 : learnerInstanceRisk (optUDAClass.sourceDist 0) (optUDAClass.targetDist 0)
      optF0 (optimalLearner optUDAClass : Learner (Fin 2) (Fin 2) 1 1) = 1 / 16 := by
    rw [learnerInstanceRisk_def]; simp_rw [hsum]
    rw [sum_udaSample_one_one]; simp_rw [sampleProb_opt0]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, ite_false, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_two, ite_true]
    change optW0 0 * targetRisk optTargetDist0 optF0
        (posteriorHardenedClassifier optUDAClass (optSample 0)) +
      optW0 1 * targetRisk optTargetDist0 optF0
        (posteriorHardenedClassifier optUDAClass (optSample 1)) = 1 / 16
    rw [hardened_optSample0, hardened_optSample1, targetRisk_self, mul_zero, zero_add]
    have htr : targetRisk optTargetDist0 optF0 optF1 = 1 / 4 := by
      rw [targetRisk_def, Fin.sum_univ_two]; simp [optTargetDist0, optW0, optF0, optF1]
    rw [htr]; simp [optW0]; norm_num
  have hL1 : learnerInstanceRisk (optUDAClass.sourceDist 1) (optUDAClass.targetDist 1)
      optF1 (optimalLearner optUDAClass : Learner (Fin 2) (Fin 2) 1 1) = 3 / 16 := by
    rw [learnerInstanceRisk_def]; simp_rw [hsum]
    rw [sum_udaSample_one_one]; simp_rw [sampleProb_opt1]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, ite_false, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_two, ite_true]
    change optW1 0 * targetRisk optTargetDist1 optF1
        (posteriorHardenedClassifier optUDAClass (optSample 0)) +
      optW1 1 * targetRisk optTargetDist1 optF1
        (posteriorHardenedClassifier optUDAClass (optSample 1)) = 3 / 16
    rw [hardened_optSample0, hardened_optSample1, targetRisk_self, mul_zero, add_zero]
    have htr : targetRisk optTargetDist1 optF1 optF0 = 3 / 4 := by
      rw [targetRisk_def, Fin.sum_univ_two]; simp [optTargetDist1, optW1, optF0, optF1]
    rw [htr]; simp [optW1]; norm_num
  rw [overallRisk_def, sum_prior_pair_optUDAClass, hL0, hL1]; norm_num

/-- Multi-target counterexample to unconditioned Theorem 1 (`thm:optimal_mn`): there exists a
UDA class $\pi$ on `X = Fin 2`, `Y = Fin 2`, `α = Fin 2` with varying target distributions and
a $(1, 1)$-learner $\mathscr{A}$ satisfying
$R(\mathscr{A}) = 1/10 < 11/80 = R(\mathscr{A}^*_{1,1})$. -/
theorem exists_overallRisk_lt_optimalLearner :
    ∃ (π : UDAClass (Fin 2) (Fin 2) (Fin 2)) (A : Learner (Fin 2) (Fin 2) 1 1),
      overallRisk π A = 1 / 10 ∧
      overallRisk π (optimalLearner π : Learner (Fin 2) (Fin 2) 1 1) = 11 / 80 ∧
      overallRisk π A < overallRisk π (optimalLearner π : Learner (Fin 2) (Fin 2) 1 1) := by
  refine ⟨optUDAClass, optBetterLearner, optBetterLearner_risk, optimalLearner_optUDAClass_risk, ?_⟩
  rw [optBetterLearner_risk, optimalLearner_optUDAClass_risk]; norm_num

end Papers.arxiv_2507_06552

end
