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

public import Papers.arxiv_2507_06552.PosteriorConcentration

/-!
# Perturbation Chain, Support Coverage, and Repaired Theorem 5 (`thm:finite to infinite`)

This module formalizes the deterministic perturbation chain, coupon-collector source/target
support coverage bounds, empirical-vs-population target expectation bridge, and repaired Theorem 5
(`thm:finite to infinite`, `sec/5EPTLU.tex:76-91`, `sec/Apdx.tex:449-810`) of Dong, Liu, and Mao
(`arXiv:2507.06552v1`) under standard Lean axioms. Literal counterexamples to the unconditioned
Eq. (87) and Appendix H target-coverage claims are formalized in
`Papers.arxiv_2507_06552.Theorem5Counterexamples`.

## Main declarations

- `abs_unlabeledClassifierPosteriorWeight_sub_le`, `abs_infinitePosterior_sub_posterior_le`,
  `abs_aggregateClassifier_sub_le`,
  `abs_optimalSampleWiseRisk_sub_optimalInfiniteSampleWiseRisk_le`,
  `abs_shannonEntropyBits_aggregate_sub_le`: deterministic Lipschitz/normalization/entropy
  perturbation chain from Appendix H (`sec/Apdx.tex:449-719`).
- `abs_ptlu_sub_eptlu_le`: empirical-vs-population target expectation TV bridge repairing
  `sec/Apdx.tex:735`.
- `pi_not_forall_mem_support_exists_eq_le`,
  `prob_consistentClassifiers_eq_supportConsistentClassifiers`: coupon-collector support coverage
  bounds (`sec/Apdx.tex:769-796`).
- `prob_abs_infinitePtlu_sub_eptlu_le`, `prob_infiniteSampleWiseRisk_ge_eptlu_of_card_gt_two`,
  `prob_infiniteSampleWiseRisk_ge_eptlu_of_card_two`: repaired Theorem 5
  (`thm:finite to infinite`) combining Lemma 2 (`prob_pairPosterior_tvDist_gt_le_exp`), Weissman's
  $\ell_1$ bound, coupon collector coverage, and Corollary 2.

## Formalization Notes

- `sec/Apdx.tex:735` claims target support coverage implies $\widetilde{U}(s_{m,n}) = U(s_{m,n},
  q)$; repaired via `abs_ptlu_sub_eptlu_le` and Weissman.
- Theorem 5 (`sec/5EPTLU.tex:87`) omits `max 0` before squaring and writes $\mathscr{A}_{m,n}$ in
  prose where the bound is on $\mathscr{A}_\infty$; counterexamples live in
  `Papers.arxiv_2507_06552.Theorem5Counterexamples`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

variable {α X Y : Type*} {m n : ℕ}

/-! ### 1. Deterministic Perturbation Chain (Appendix H) -/

section PerturbationChain

/-- Pushforward perturbation bound for the unlabeled classifier posterior weight
(`sec/Apdx.tex:460-485`): if `condPriorClassifierWeight π · f'` is `L`-Lipschitz in
`(π.sourceDist ·, π.targetDist ·)` with respect to `pmfTVDist` of `pmfProd` and the
`pairPosteriorWeight` mass outside the `δ`-TV ball around `(p, q)` is at most `η`, then
`|unlabeledClassifierPosteriorWeight π xs xt f' - condPriorClassifierWeight π a f'| ≤ L * δ + η`.
-/
theorem abs_unlabeledClassifierPosteriorWeight_sub_le [Fintype α] [Fintype X] [DecidableEq X]
    [Fintype Y] (π : UDAClass α X Y) (a : α)
    (xs : Fin m → X) (xt : Fin n → X) (f' : X → Y) {L δ η : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hm : 0 < pairSampleMarginalWeight π xs xt)
    (hlip : ∀ a' : α,
      |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| ≤
        L * pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
          (pmfProd (π.sourceDist a) (π.targetDist a)))
    (htail : (∑ a' ∈ Finset.univ.filter (fun a' : α ↦
        δ < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
          (pmfProd (π.sourceDist a) (π.targetDist a))),
      pairPosteriorWeight π xs xt a') ≤ η) :
    |unlabeledClassifierPosteriorWeight π xs xt f' - condPriorClassifierWeight π a f'| ≤
      L * δ + η := by
  classical
  let A := Finset.univ.filter fun a' : α ↦
    δ < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
      (pmfProd (π.sourceDist a) (π.targetDist a))
  have hdiff : unlabeledClassifierPosteriorWeight π xs xt f' - condPriorClassifierWeight π a f' =
      ∑ a' : α, pairPosteriorWeight π xs xt a' *
        (condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f') := by
    rw [unlabeledClassifierPosteriorWeight_def]
    have hsum1 := sum_pairPosteriorWeight π hm
    calc
      (∑ a' : α, condPriorClassifierWeight π a' f' * pairPosteriorWeight π xs xt a') -
          condPriorClassifierWeight π a f'
        = (∑ a' : α, pairPosteriorWeight π xs xt a' * condPriorClassifierWeight π a' f') -
            (∑ a' : α, pairPosteriorWeight π xs xt a') * condPriorClassifierWeight π a f' := by
          rw [hsum1, one_mul]
          refine congr_arg (· - _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      _ = ∑ a' : α, pairPosteriorWeight π xs xt a' *
            (condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f') := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a' : α ↦
    δ < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
      (pmfProd (π.sourceDist a) (π.targetDist a)))
    (fun a' ↦ pairPosteriorWeight π xs xt a' *
      |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'|)).symm
  have hle_good : ∑ a' ∈ Finset.univ.filter (fun a' : α ↦
      ¬ δ < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
        (pmfProd (π.sourceDist a) (π.targetDist a))),
      pairPosteriorWeight π xs xt a' *
        |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| ≤ L * δ := by
    calc
      _ ≤ ∑ a' ∈ Finset.univ.filter (fun a' : α ↦
          ¬ δ < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
            (pmfProd (π.sourceDist a) (π.targetDist a))),
          pairPosteriorWeight π xs xt a' * (L * δ) := by
        refine Finset.sum_le_sum fun a' ha' ↦ mul_le_mul_of_nonneg_left ?_
          (pairPosteriorWeight_nonneg _ _ _ _)
        exact (hlip a').trans (mul_le_mul_of_nonneg_left
          (not_lt.mp (Finset.mem_filter.mp ha').2) hL)
      _ = (∑ a' ∈ Finset.univ.filter (fun a' : α ↦
          ¬ δ < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
            (pmfProd (π.sourceDist a) (π.targetDist a))),
          pairPosteriorWeight π xs xt a') * (L * δ) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (L * δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hL hδ)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          pairPosteriorWeight_nonneg _ _ _ _).trans_eq (sum_pairPosteriorWeight π hm)
      _ = L * δ := one_mul _
  have hle_bad : ∑ a' ∈ A, pairPosteriorWeight π xs xt a' *
      |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| ≤ η := by
    refine le_trans (Finset.sum_le_sum fun a' _ ↦ ?_) htail
    have h1 : |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| ≤ 1 := by
      have ha1 := condPriorClassifierWeight_nonneg π a' f'
      have ha2 := condPriorClassifierWeight_le_one π a' f'
      have hb1 := condPriorClassifierWeight_nonneg π a f'
      have hb2 := condPriorClassifierWeight_le_one π a f'
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left h1 (pairPosteriorWeight_nonneg _ _ _ _)).trans_eq (mul_one _)
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsimp : ∑ a' : α, |pairPosteriorWeight π xs xt a' *
      (condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f')| =
      ∑ a' : α, pairPosteriorWeight π xs xt a' *
        |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| :=
    Finset.sum_congr rfl fun a' _ ↦ by
      rw [abs_mul, abs_of_nonneg (pairPosteriorWeight_nonneg _ _ _ _)]
  rw [hsimp, hsplit]; linarith

variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Normalization perturbation bound (`sec/Apdx.tex:511-533`) between the infinite-sample
posterior and the finite-sample posterior on `supportConsistentClassifiers (π.sourceDist a) f`.
-/
theorem abs_infinitePosterior_sub_posterior_le [Nonempty Y] (π : UDAClass α X Y) (a : α)
    (f : X → Y) {xs : Fin m → X} {xt : Fin n → X}
    (hcons : consistentClassifiers xs (labelVec f xs) =
      supportConsistentClassifiers (π.sourceDist a) f)
    (hm : 0 < pairSampleMarginalWeight π xs xt) {Δ₁ : ℝ} (hΔ₁ : 0 ≤ Δ₁)
    (hwt : ∀ f' ∈ supportConsistentClassifiers (π.sourceDist a) f,
      |unlabeledClassifierPosteriorWeight π xs xt f' - condPriorClassifierWeight π a f'| ≤ Δ₁)
    (hS_small : ((supportConsistentClassifiers (π.sourceDist a) f).card : ℝ) * Δ₁ ≤
      (1 / 2 : ℝ) * ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
        condPriorClassifierWeight π a g)
    (hS_pos : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g) (f' : X → Y) :
    let K : ℝ := (supportConsistentClassifiers (π.sourceDist a) f).card
    let S : ℝ := ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g
    |(infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal -
        (posteriorClassifier π (xs, xt, labelVec f xs) f').toReal| ≤
      2 * (K + S) / S ^ 2 * Δ₁ := by
  intro K S
  let Fset := supportConsistentClassifiers (π.sourceDist a) f
  let S' : ℝ := ∑ g ∈ Fset, unlabeledClassifierPosteriorWeight π xs xt g
  have hS'_diff : |S' - S| ≤ K * Δ₁ := by
    rw [show S' - S = ∑ g ∈ Fset,
        (unlabeledClassifierPosteriorWeight π xs xt g - condPriorClassifierWeight π a g) by
      simp [S', S, Fset, Finset.sum_sub_distrib]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun g hg ↦ hwt g hg).trans_eq (by
      simp [K, Finset.sum_const, nsmul_eq_mul])
  have hS'_ge : S / 2 ≤ S' := by
    have h := (abs_le.mp hS'_diff).1
    linarith [show K * Δ₁ ≤ (1 / 2 : ℝ) * S from hS_small]
  have hS'_pos : 0 < S' := lt_of_lt_of_le (half_pos hS_pos) hS'_ge
  rw [infinitePosteriorClassifier_toReal_eq_condPrior_div π a f hS_pos f',
    posteriorClassifier_toReal_eq_unlabeled_div_supportConsistent π a f hcons hm hS'_pos f']
  by_cases hf' : f' ∈ Fset
  · rw [ite_eq_left hf', ite_eq_left hf']
    have hnum_eq : condPriorClassifierWeight π a f' / S -
        unlabeledClassifierPosteriorWeight π xs xt f' / S' =
        (condPriorClassifierWeight π a f' * (S' - S) +
          S * (condPriorClassifierWeight π a f' -
            unlabeledClassifierPosteriorWeight π xs xt f')) / (S * S') := by
      rw [div_sub_div _ _ hS_pos.ne' hS'_pos.ne']; congr 1; ring
    have hnum_le : |condPriorClassifierWeight π a f' * (S' - S) +
        S * (condPriorClassifierWeight π a f' - unlabeledClassifierPosteriorWeight π xs xt f')| ≤
        (K + S) * Δ₁ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (condPriorClassifierWeight_nonneg π a f'),
        abs_of_nonneg hS_pos.le, abs_sub_comm (condPriorClassifierWeight π a f')]
      have h1 : condPriorClassifierWeight π a f' * |S' - S| ≤ 1 * (K * Δ₁) :=
        mul_le_mul (condPriorClassifierWeight_le_one π a f') hS'_diff (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left (hwt f' hf') hS_pos.le
      linarith
    rw [hnum_eq, abs_div, abs_of_pos (mul_pos hS_pos hS'_pos)]
    refine (div_le_div_of_nonneg_right hnum_le (mul_pos hS_pos hS'_pos).le).trans ?_
    have hden : S ^ 2 / 2 ≤ S * S' := by nlinarith [hS_pos]
    calc
      (K + S) * Δ₁ / (S * S') ≤ (K + S) * Δ₁ / (S ^ 2 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hS_pos.le) hΔ₁)
          (by positivity) hden
      _ = 2 * (K + S) / S ^ 2 * Δ₁ := by ring
  · rw [ite_eq_right hf', ite_eq_right hf', sub_self, abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (Nat.cast_nonneg _) hS_pos.le)) (sq_nonneg _)) hΔ₁

/-- Pointwise aggregated classifier perturbation bound (`sec/Apdx.tex:628-643`):
`|ρ_∞^A(y | x) - ρ^A(y | x)| ≤ K * Δ₂` when the posterior weights differ by at most `Δ₂` on
`supportConsistentClassifiers (π.sourceDist a) f`. -/
theorem abs_aggregateClassifier_sub_le [Nonempty Y] (π : UDAClass α X Y) (a : α) (f : X → Y)
    {xs : Fin m → X} {xt : Fin n → X}
    (hcons : consistentClassifiers xs (labelVec f xs) =
      supportConsistentClassifiers (π.sourceDist a) f)
    (hm : 0 < pairSampleMarginalWeight π xs xt)
    (hs : 0 < sampleMarginalWeight π (xs, xt, labelVec f xs))
    (hinf : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g)
    {Δ₂ : ℝ} (hΔ₂ : 0 ≤ Δ₂)
    (hpost : ∀ f' ∈ supportConsistentClassifiers (π.sourceDist a) f,
      |(infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal -
          (posteriorClassifier π (xs, xt, labelVec f xs) f').toReal| ≤ Δ₂)
    (x : X) (y : Y) :
    |(aggregateClassifier (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f))
        x y).toReal -
      (aggregateClassifier (posteriorClassifier π (xs, xt, labelVec f xs)) x y).toReal| ≤
      ((supportConsistentClassifiers (π.sourceDist a) f).card : ℝ) * Δ₂ := by
  let Fset := supportConsistentClassifiers (π.sourceDist a) f
  have him_pos : 0 < infiniteMarginalWeight π a (restrictToSupport (π.sourceDist a) f) := by
    have hS_pos : 0 < priorPairWeight π a := by
      by_contra hle
      have hp0 : priorPairWeight π a = 0 :=
        le_antisymm (not_lt.mp hle) (priorPairWeight_nonneg π a)
      simp_rw [condPriorClassifierWeight_def, hp0, div_zero, Finset.sum_const_zero] at hinf
      exact lt_irrefl 0 hinf
    rw [infiniteMarginalWeight_def]
    have hsub : Fset ⊆ Finset.univ := Finset.subset_univ _
    have hsum : ∑ g ∈ Fset, infiniteJointWeight π a (restrictToSupport (π.sourceDist a) f) g ≤
        ∑ g : X → Y, infiniteJointWeight π a (restrictToSupport (π.sourceDist a) f) g :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ infiniteJointWeight_nonneg π a _ g
    have heq : ∑ g ∈ Fset, infiniteJointWeight π a (restrictToSupport (π.sourceDist a) f) g =
        priorPairWeight π a * ∑ g ∈ Fset, condPriorClassifierWeight π a g := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [infiniteJointWeight_of_eq π
        ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mpr hg),
        priorPairWeight_mul_condPriorClassifierWeight]
    exact lt_of_lt_of_le (heq ▸ mul_pos hS_pos hinf) hsum
  have hzero_out : ∀ g ∉ Fset,
      (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) g).toReal = 0 ∧
      (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal = 0 := fun g hg ↦ by
    refine ⟨?_, ?_⟩
    · rw [infinitePosteriorClassifier_toReal_of_pos π him_pos, infinitePosteriorWeight_def,
        infiniteJointWeight_of_ne π fun h ↦
          hg ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mp h),
        zero_div]
    · rw [posteriorClassifier_toReal_eq_unlabeled_div π hm hs g, hcons, ite_eq_right hg]
  rw [aggregateClassifier_toReal_apply, aggregateClassifier_toReal_apply,
    ← Finset.sum_sub_distrib]
  have hsplit : ∑ g ∈ Fset,
        ((if g x = y then (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f)
            g).toReal else 0) -
          (if g x = y then (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal else 0)) =
      ∑ g : X → Y,
        ((if g x = y then (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f)
            g).toReal else 0) -
          (if g x = y then (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal else 0)) :=
    Finset.sum_subset (Finset.subset_univ Fset) fun g _ hg ↦ by
      obtain ⟨h1, h2⟩ := hzero_out g hg; rw [h1, h2]; simp
  rw [← hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ g ∈ Fset,
      |(if g x = y then (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f)
          g).toReal else 0) -
        (if g x = y then (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal else 0)| ≤
        Δ₂ := fun g hg ↦ by
    by_cases hgy : g x = y
    · simp only [hgy, ite_true]; exact hpost g hg
    · simp [hgy, hΔ₂]
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul])

/-- Finite-sample vs infinite-sample optimal risk perturbation:
`|e^*(s_{m,n}, q) - e^*(p_a, q_a, f_{p_a})| ≤ K * Δ₂` when `q = π.targetDist a` and
aggregated label probabilities differ by at most `K * Δ₂`. -/
theorem abs_optimalSampleWiseRisk_sub_optimalInfiniteSampleWiseRisk_le [Nonempty Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) {xs : Fin m → X} {xt : Fin n → X}
    (hcons : consistentClassifiers xs (labelVec f xs) =
      supportConsistentClassifiers (π.sourceDist a) f)
    (hm : 0 < pairSampleMarginalWeight π xs xt)
    (hs : 0 < sampleMarginalWeight π (xs, xt, labelVec f xs))
    (hinf : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g)
    {Δ₂ : ℝ} (hΔ₂ : 0 ≤ Δ₂)
    (hpost : ∀ f' ∈ supportConsistentClassifiers (π.sourceDist a) f,
      |(infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal -
          (posteriorClassifier π (xs, xt, labelVec f xs) f').toReal| ≤ Δ₂) :
    |optimalSampleWiseRisk π (xs, xt, labelVec f xs) (π.targetDist a) -
        optimalInfiniteSampleWiseRisk π a (restrictToSupport (π.sourceDist a) f)| ≤
      ((supportConsistentClassifiers (π.sourceDist a) f).card : ℝ) * Δ₂ := by
  let K : ℝ := (supportConsistentClassifiers (π.sourceDist a) f).card
  rw [optimalSampleWiseRisk_eq, optimalInfiniteSampleWiseRisk_eq]
  rw [show (1 - ∑ x : X, (π.targetDist a x).toReal * Finset.univ.sup' Finset.univ_nonempty
      (fun y ↦ (aggregateClassifier (posteriorClassifier π (xs, xt, labelVec f xs)) x y).toReal))
      - (1 - ∑ x : X, (π.targetDist a x).toReal * Finset.univ.sup' Finset.univ_nonempty
      (fun y ↦ (aggregateClassifier
        (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f)) x y).toReal)) =
      ∑ x : X, (π.targetDist a x).toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun y ↦ (aggregateClassifier
          (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f)) x y).toReal) -
        Finset.univ.sup' Finset.univ_nonempty (fun y ↦ (aggregateClassifier
          (posteriorClassifier π (xs, xt, labelVec f xs)) x y).toReal)) by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ x : X, |(π.targetDist a x).toReal *
      (Finset.univ.sup' Finset.univ_nonempty (fun y ↦ (aggregateClassifier
        (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f)) x y).toReal) -
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ (aggregateClassifier
        (posteriorClassifier π (xs, xt, labelVec f xs)) x y).toReal))| ≤
      (π.targetDist a x).toReal * (K * Δ₂) := fun x ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨?_, ?_⟩) ENNReal.toReal_nonneg
    · rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun y _ ↦ ?_
      have h1 :=
        (abs_le.mp (abs_aggregateClassifier_sub_le π a f hcons hm hs hinf hΔ₂ hpost x y)).2
      have h2 := Finset.le_sup' (fun y' : Y ↦
        (aggregateClassifier (posteriorClassifier π (xs, xt, labelVec f xs)) x y').toReal)
        (Finset.mem_univ y)
      linarith
    · rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun y _ ↦ ?_
      have h1 :=
        (abs_le.mp (abs_aggregateClassifier_sub_le π a f hcons hm hs hinf hΔ₂ hpost x y)).1
      have h2 := Finset.le_sup' (fun y' : Y ↦ (aggregateClassifier
        (infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f)) x y').toReal)
        (Finset.mem_univ y)
      linarith
  exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq (by
    rw [← Finset.sum_mul, sum_pmf_toReal, one_mul])

private lemma abs_negMulLog_sub_le_of_Icc {u v β : ℝ} (hβ : 0 < β) (hu : β ≤ u) (hu1 : u ≤ 1)
    (hv : β ≤ v) (hv1 : v ≤ 1) :
    |Real.negMulLog u - Real.negMulLog v| ≤ (Real.log (1 / β) + 1) * |u - v| := by
  simpa only [Real.norm_eq_abs, abs_sub_comm v u] using
    (convex_Icc β 1).norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc β 1)
      (fun z hz ↦ (Real.hasDerivAt_negMulLog (lt_of_lt_of_le hβ hz.1).ne').hasDerivWithinAt)
      (fun z (hz : z ∈ Set.Icc β 1) ↦ by
        have hz_pos : 0 < z := lt_of_lt_of_le hβ hz.1
        rw [Real.norm_eq_abs]
        have hlog_nonpos : Real.log z ≤ 0 := Real.log_nonpos hz_pos.le hz.2
        have hlog_ge : -Real.log (1 / β) ≤ Real.log z := by
          rw [one_div, Real.log_inv, neg_neg]; exact Real.log_le_log hβ hz.1
        have hlog_abs : |Real.log z| ≤ Real.log (1 / β) := by
          rw [abs_of_nonpos hlog_nonpos]; linarith
        calc
          |-Real.log z - 1| = |(-Real.log z) + (-1)| := by ring_nf
          _ ≤ |-Real.log z| + |-1| := abs_add_le _ _
          _ = |Real.log z| + 1 := by rw [abs_neg, abs_neg, abs_one]
          _ ≤ Real.log (1 / β) + 1 := by linarith)
      ⟨hv, hv1⟩ ⟨hu, hu1⟩

/-- Shannon entropy perturbation bound (`sec/Apdx.tex:646-698`) at `x ∈ (π.targetDist a).support`:
if `β := minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f) > 0` and
`K * Δ₂ ≤ β / 2`, then
`|shannonEntropyBits (ρ_∞^A(· | x)) - shannonEntropyBits (ρ^A(· | x))| ≤
  K * ((Real.log (2 / β) + 1) / Real.log 2) * Δ₂`. -/
theorem abs_shannonEntropyBits_aggregate_sub_le [Nonempty Y] (π : UDAClass α X Y) (a : α)
    (f : X → Y) {xs : Fin m → X} {xt : Fin n → X}
    (hcons : consistentClassifiers xs (labelVec f xs) =
      supportConsistentClassifiers (π.sourceDist a) f)
    (hm : 0 < pairSampleMarginalWeight π xs xt)
    (hs : 0 < sampleMarginalWeight π (xs, xt, labelVec f xs))
    (hinf : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g)
    {Δ₂ : ℝ} (hΔ₂ : 0 ≤ Δ₂)
    (hpost : ∀ f' ∈ supportConsistentClassifiers (π.sourceDist a) f,
      |(infinitePosteriorClassifier π a (restrictToSupport (π.sourceDist a) f) f').toReal -
          (posteriorClassifier π (xs, xt, labelVec f xs) f').toReal| ≤ Δ₂)
    (hβ_pos : 0 < minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    (hK_small : ((supportConsistentClassifiers (π.sourceDist a) f).card : ℝ) * Δ₂ ≤
      (1 / 2 : ℝ) * minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    {x : X} (hx : x ∈ (π.targetDist a).support) :
    let β := minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f)
    let K : ℝ := (supportConsistentClassifiers (π.sourceDist a) f).card
    |shannonEntropyBits (aggregateClassifier (infinitePosteriorClassifier π a
          (restrictToSupport (π.sourceDist a) f)) x) -
        shannonEntropyBits (aggregateClassifier (posteriorClassifier π (xs, xt, labelVec f xs))
          x)| ≤
      K * ((Real.log (2 / β) + 1) / Real.log 2) * Δ₂ := by
  intro β K
  let fp := restrictToSupport (π.sourceDist a) f
  let Fset := supportConsistentClassifiers (π.sourceDist a) f
  let μ_inf := aggregateClassifier (infinitePosteriorClassifier π a fp) x
  let μ_fin := aggregateClassifier (posteriorClassifier π (xs, xt, labelVec f xs)) x
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiff_fiber : ∀ y : Y, |(μ_inf y).toReal - (μ_fin y).toReal| ≤
      ((Fset.filter fun g ↦ g x = y).card : ℝ) * Δ₂ := fun y ↦ by
    have him_pos : 0 < infiniteMarginalWeight π a fp := by
      have hS_pos : 0 < priorPairWeight π a := by
        by_contra hle
        have hp0 : priorPairWeight π a = 0 :=
          le_antisymm (not_lt.mp hle) (priorPairWeight_nonneg π a)
        simp_rw [condPriorClassifierWeight_def, hp0, div_zero, Finset.sum_const_zero] at hinf
        exact lt_irrefl 0 hinf
      rw [infiniteMarginalWeight_def]
      have hsum : ∑ g ∈ Fset, infiniteJointWeight π a fp g ≤
          ∑ g : X → Y, infiniteJointWeight π a fp g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fset) fun g _ _ ↦
          infiniteJointWeight_nonneg π a fp g
      have heq : ∑ g ∈ Fset, infiniteJointWeight π a fp g =
          priorPairWeight π a * ∑ g ∈ Fset, condPriorClassifierWeight π a g := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g hg ↦ ?_
        rw [infiniteJointWeight_of_eq π
          ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mpr hg),
          priorPairWeight_mul_condPriorClassifierWeight]
      exact lt_of_lt_of_le (heq ▸ mul_pos hS_pos hinf) hsum
    have hzero_out : ∀ g ∉ Fset,
        (infinitePosteriorClassifier π a fp g).toReal = 0 ∧
        (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal = 0 := fun g hg ↦ by
      refine ⟨?_, ?_⟩
      · rw [infinitePosteriorClassifier_toReal_of_pos π him_pos, infinitePosteriorWeight_def,
          infiniteJointWeight_of_ne π fun h ↦
            hg ((restrictToSupport_eq_iff_mem_supportConsistentClassifiers _ _ _).mp h),
          zero_div]
      · rw [posteriorClassifier_toReal_eq_unlabeled_div π hm hs g, hcons, ite_eq_right hg]
    simp only [μ_inf, μ_fin, aggregateClassifier_toReal_apply, ← Finset.sum_sub_distrib]
    have hsub : ∑ g ∈ Fset,
          ((if g x = y then (infinitePosteriorClassifier π a fp g).toReal else 0) -
            (if g x = y then (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal else 0)) =
        ∑ g : X → Y,
          ((if g x = y then (infinitePosteriorClassifier π a fp g).toReal else 0) -
            (if g x = y then (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal else 0)) :=
      Finset.sum_subset (Finset.subset_univ Fset) fun g _ hg ↦ by
        obtain ⟨h1, h2⟩ := hzero_out g hg; simp only [h1, h2, ite_self, sub_self]
    rw [← hsub]
    have hfilt : ∑ g ∈ Fset,
          ((if g x = y then (infinitePosteriorClassifier π a fp g).toReal else 0) -
            (if g x = y then (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal else 0)) =
        ∑ g ∈ Fset.filter (fun g ↦ g x = y),
          ((infinitePosteriorClassifier π a fp g).toReal -
            (posteriorClassifier π (xs, xt, labelVec f xs) g).toReal) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ by by_cases hg : g x = y <;> simp [hg]
    rw [hfilt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun g hg ↦
      hpost g (Finset.mem_filter.mp hg).1).trans_eq
      (by dsimp [Fset]; simp [Finset.sum_const, nsmul_eq_mul])
  have hterm : ∀ y : Y, |Real.negMulLog (μ_inf y).toReal - Real.negMulLog (μ_fin y).toReal| ≤
      (Real.log (2 / β) + 1) * (((Fset.filter fun g ↦ g x = y).card : ℝ) * Δ₂) := fun y ↦ by
    have h1 : β ≤ (μ_inf y).toReal := minInfiniteAggregatedProb_le π a fp hx y
    have h2 : (μ_inf y).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ_inf y)
    have h3 : β / 2 ≤ (μ_fin y).toReal := by
      have hagg := abs_aggregateClassifier_sub_le π a f hcons hm hs hinf hΔ₂ hpost x y
      have hle := (abs_le.mp hagg).2
      change (μ_inf y).toReal - (μ_fin y).toReal ≤ K * Δ₂ at hle
      linarith
    have h4 : (μ_fin y).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ_fin y)
    have hmvt := abs_negMulLog_sub_le_of_Icc (half_pos hβ_pos)
      (by linarith : β / 2 ≤ (μ_inf y).toReal) h2 h3 h4
    rw [show (1 : ℝ) / (β / 2) = 2 / β by ring] at hmvt
    refine hmvt.trans (mul_le_mul_of_nonneg_left (hdiff_fiber y) ?_)
    have hβ_le1 : β ≤ 1 := minInfiniteAggregatedProb_le_one π a fp
    have hlog_nn : 0 ≤ Real.log (2 / β) := Real.log_nonneg ((one_le_div hβ_pos).mpr (by linarith))
    linarith
  have hcard_sum : ∑ y : Y, ((Fset.filter fun g ↦ g x = y).card : ℝ) = K := by
    dsimp [K]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun g : X → Y ↦ g x)
      (s := Fset) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
  rw [shannonEntropyBits_def, shannonEntropyBits_def, ← sub_div, abs_div,
    abs_of_pos hlog2_pos, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
  have hnum : |∑ y : Y, (Real.negMulLog (μ_inf y).toReal - Real.negMulLog (μ_fin y).toReal)| ≤
      K * (Real.log (2 / β) + 1) * Δ₂ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ ↦ hterm y).trans_eq ?_
    rw [← Finset.mul_sum]; simp_rw [← Finset.sum_mul]; rw [hcard_sum]; ring
  exact (div_le_div_of_nonneg_right hnum hlog2_pos.le).trans_eq (by ring)

/-- Empirical-vs-population target expectation bridge repairing `sec/Apdx.tex:735`:
`|ptlu π s q - eptlu π s| ≤ (Real.log (Fintype.card Y) / Real.log 2) * pmfTVDist q̂_n q`
whenever `0 < n` and `s = (xs, xt, ys)`. -/
theorem abs_ptlu_sub_eptlu_le [Nonempty Y] (π : UDAClass α X Y) {n : ℕ} (hn : 0 < n)
    (xs : Fin m → X) (xt : Fin n → X) (ys : Fin m → Y) (q : PMF X) :
    |ptlu π (xs, xt, ys) q - eptlu π (xs, xt, ys)| ≤
      (Real.log (Fintype.card Y) / Real.log 2) * pmfTVDist (empiricalPMF hn xt) q := by
  let g : X → ℝ := fun x ↦
    shannonEntropyBits (aggregateClassifier (posteriorClassifier π (xs, xt, ys)) x)
  have hg_nonneg (x : X) : 0 ≤ g x := shannonEntropyBits_nonneg _
  have hg_le (x : X) : g x ≤ Real.log (Fintype.card Y) / Real.log 2 :=
    shannonEntropyBits_le_log_card _
  have hept_eq : eptlu π (xs, xt, ys) = ∑ x : X, (empiricalPMF hn xt x).toReal * g x := by
    rw [eptlu_def]
    simp_rw [empiricalPMF_toReal, empiricalFreq_def]
    have hinner (i : Fin n) : g (xt i) = ∑ x : X, (if xt i = x then (1 : ℝ) else 0) * g x := by
      simp
    have hswap : ∑ x : X, ((n : ℝ)⁻¹ * ∑ i : Fin n, if xt i = x then (1 : ℝ) else 0) * g x =
        (n : ℝ)⁻¹ * ∑ i : Fin n, g (xt i) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine congr_arg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ (hinner i).symm)
    rw [hswap]
  rw [ptlu_def, hept_eq, ← Finset.sum_sub_distrib]
  have hdiff : ∑ x : X, ((q x).toReal * g x - (empiricalPMF hn xt x).toReal * g x) =
      ∑ x : X, ((q x).toReal - (empiricalPMF hn xt x).toReal) * g x :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  let c : ℝ := (Real.log (Fintype.card Y) / Real.log 2) / 2
  have hzero : ∑ x : X, ((q x).toReal - (empiricalPMF hn xt x).toReal) * c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_pmf_toReal, sum_pmf_toReal, sub_self,
      zero_mul]
  have hshift : ∑ x : X, ((q x).toReal - (empiricalPMF hn xt x).toReal) * g x =
      ∑ x : X, ((q x).toReal - (empiricalPMF hn xt x).toReal) * (g x - c) := by
    rw [show (∑ x : X, ((q x).toReal - (empiricalPMF hn xt x).toReal) * (g x - c)) =
        ∑ x : X, (((q x).toReal - (empiricalPMF hn xt x).toReal) * g x -
          ((q x).toReal - (empiricalPMF hn xt x).toReal) * c) from
        Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, hzero, sub_zero]
  rw [hshift]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ x : X, |((q x).toReal - (empiricalPMF hn xt x).toReal) * (g x - c)| ≤
      c * |(empiricalPMF hn xt x).toReal - (q x).toReal| := fun x ↦ by
    rw [abs_mul, abs_sub_comm (q x).toReal]
    have hgc : |g x - c| ≤ c := by
      have h1 := hg_nonneg x; have h2 := hg_le x
      exact abs_sub_le_iff.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    exact (mul_le_mul_of_nonneg_left hgc (abs_nonneg _)).trans_eq (mul_comm _ _)
  exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq (by
    rw [← Finset.mul_sum, pmfTVDist_def]; dsimp [c]; ring)

end PerturbationChain

/-! ### 2. Coupon-Collector Source & Target Support Coverage (`sec/Apdx.tex:769-796`) -/

section CoverageBounds

private lemma pi_singleton_real_cov [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) {k : ℕ} (xs : Fin k → X) :
    (Measure.pi (fun _ : Fin k ↦ p.toMeasure)).real {xs} = vecProb p xs := by
  have hpre : ({xs} : Set (Fin k → X)) = Set.univ.pi (fun i ↦ ({xs i} : Set X)) := by
    ext x; simp [funext_iff]
  rw [Measure.real, hpre, Measure.pi_pi, ENNReal.toReal_prod, vecProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [PMF.toMeasure_apply_singleton p (xs i) (measurableSet_singleton _)]

/-- Coupon-collector missing-support bound (`sec/Apdx.tex:769-780`):
`Pr_{xs ~ p^k}(∃ x ∈ p.support, ∀ i, xs i ≠ x) ≤
  supportCard p * Real.exp (-k * minSupportProb p)`. -/
theorem pi_not_forall_mem_support_exists_eq_le [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (k : ℕ) :
    (Measure.pi (fun _ : Fin k ↦ p.toMeasure)).real
        {xs : Fin k → X | ¬ ∀ x ∈ p.support, ∃ i : Fin k, xs i = x} ≤
      (supportCard p : ℝ) * Real.exp (-(k : ℝ) * minSupportProb p) := by
  classical
  let P := Measure.pi (fun _ : Fin k ↦ p.toMeasure)
  have hsub : {xs : Fin k → X | ¬ ∀ x ∈ p.support, ∃ i : Fin k, xs i = x} ⊆
      ⋃ x ∈ supportFinset p, {xs : Fin k → X | ∀ i : Fin k, xs i ≠ x} := by
    intro xs hxs
    simp only [Set.mem_ofPred_eq, not_forall, not_exists] at hxs
    obtain ⟨x, hx, hne⟩ := hxs
    exact Set.mem_biUnion (mem_supportFinset.mpr hx) hne
  have hmiss (x : X) (hx : x ∈ supportFinset p) :
      P.real {xs : Fin k → X | ∀ i : Fin k, xs i ≠ x} ≤
        Real.exp (-(k : ℝ) * minSupportProb p) := by
    have hpre : {xs : Fin k → X | ∀ i : Fin k, xs i ≠ x} =
        Set.univ.pi (fun _ : Fin k ↦ ({x}ᶜ : Set X)) := by
      ext xs; simp
    have hcompl : p.toMeasure {x}ᶜ = ENNReal.ofReal (1 - (p x).toReal) := by
      rw [measure_compl (measurableSet_singleton x) (measure_ne_top _ _), measure_univ,
        PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (p.apply_ne_top x)]
    have hmeas : P.real {xs : Fin k → X | ∀ i : Fin k, xs i ≠ x} = (1 - (p x).toReal) ^ k := by
      rw [Measure.real, hpre, Measure.pi_pi, hcompl]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)))]
    have h1_sub : 1 - (p x).toReal ≤ Real.exp (-minSupportProb p) :=
      (sub_le_sub_left (minSupportProb_le_of_mem_support (mem_supportFinset.mp hx)) 1).trans
        (by simpa [sub_eq_add_neg, add_comm] using
          Real.add_one_le_exp (-minSupportProb p))
    have hnonneg : 0 ≤ 1 - (p x).toReal :=
      sub_nonneg.mpr (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))
    rw [hmeas]
    refine (pow_le_pow_left₀ hnonneg h1_sub k).trans_eq ?_
    rw [← Real.exp_nat_mul]; ring_nf
  calc
    P.real {xs : Fin k → X | ¬ ∀ x ∈ p.support, ∃ i : Fin k, xs i = x}
        ≤ P.real (⋃ x ∈ supportFinset p, {xs : Fin k → X | ∀ i : Fin k, xs i ≠ x}) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ x ∈ supportFinset p, P.real {xs : Fin k → X | ∀ i : Fin k, xs i ≠ x} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ supportFinset p, Real.exp (-(k : ℝ) * minSupportProb p) :=
          Finset.sum_le_sum hmiss
    _ = (supportCard p : ℝ) * Real.exp (-(k : ℝ) * minSupportProb p) := by
          rw [Finset.sum_const, nsmul_eq_mul, supportCard_def]

/-- Support coverage implies `consistentClassifiers xs (labelVec f xs) =
supportConsistentClassifiers p f` with `p^m`-probability at least
`1 - supportCard p * Real.exp (-m * minSupportProb p)`. -/
theorem prob_consistentClassifiers_eq_supportConsistentClassifiers
    [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [DecidableEq Y] (p : PMF X) (f : X → Y) (m : ℕ) :
    1 - (supportCard p : ℝ) * Real.exp (-(m : ℝ) * minSupportProb p) ≤
      (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).real
        {xs : Fin m → X |
          consistentClassifiers xs (labelVec f xs) = supportConsistentClassifiers p f} := by
  classical
  let P := Measure.pi (fun _ : Fin m ↦ p.toMeasure)
  let G : Set (Fin m → X) := {xs | (∀ i : Fin m, xs i ∈ p.support) ∧
    (∀ x ∈ p.support, ∃ i : Fin m, xs i = x)}
  have hsub : G ⊆ {xs | consistentClassifiers xs (labelVec f xs) =
      supportConsistentClassifiers p f} := fun xs hxs ↦
    consistentClassifiers_eq_supportConsistentClassifiers p f xs hxs.1 hxs.2
  have hP_pos : P.real {xs | ∀ i : Fin m, xs i ∈ p.support} = 1 := by
    have heq : {xs : Fin m → X | ∀ i : Fin m, xs i ∈ p.support} =
        {xs : Fin m → X | 0 < vecProb p xs} := by
      ext xs; simp [vecProb_pos_iff]
    rw [heq]
    have hcomp : P {xs : Fin m → X | ¬ 0 < vecProb p xs} = 0 := by
      have h0 : P.real {xs : Fin m → X | ¬ 0 < vecProb p xs} = 0 := by
        have hm := Finset.sum_eq_zero (s := Finset.univ) (f := fun xs : Fin m → X ↦
          {xs | ¬ 0 < vecProb p xs}.indicator (vecProb p) xs) fun xs _ ↦ by
            by_cases hxs : 0 < vecProb p xs
            · simp [hxs]
            · simp [le_antisymm (not_lt.mp hxs) (vecProb_nonneg p xs)]
        have hsum_P : P.real {xs : Fin m → X | ¬ 0 < vecProb p xs} =
            ∑ xs : Fin m → X, {xs | ¬ 0 < vecProb p xs}.indicator (vecProb p) xs := by
          have hs : {xs : Fin m → X | ¬ 0 < vecProb p xs} =
              ((Finset.univ.filter (· ∈ {xs : Fin m → X | ¬ 0 < vecProb p xs}) :
                Finset (Fin m → X)) : Set (Fin m → X)) := by ext; simp
          rw [Measure.real]; nth_rw 1 [hs]
          rw [← sum_measure_singleton,
            ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), Finset.sum_filter]
          refine Finset.sum_congr rfl fun xs _ ↦ ?_
          by_cases hxs : 0 < vecProb p xs
          · have hnot : xs ∉ {xs : Fin m → X | ¬ 0 < vecProb p xs} := by simpa using hxs
            rw [ite_eq_right hnot, Set.indicator_of_notMem hnot]
          · have hmem : xs ∈ {xs : Fin m → X | ¬ 0 < vecProb p xs} := hxs
            rw [ite_eq_left hmem, Set.indicator_of_mem hmem]
            exact pi_singleton_real_cov p xs
        linarith
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top P _)
    have hcompl : {xs : Fin m → X | 0 < vecProb p xs} =
        {xs : Fin m → X | ¬ 0 < vecProb p xs}ᶜ := by ext; simp
    rw [hcompl, Measure.real, measure_compl (Set.Finite.measurableSet (Set.toFinite _))
      (measure_ne_top P _), hcomp, measure_univ, tsub_zero, ENNReal.toReal_one]
  have huniv : 1 ≤ P.real G + P.real Gᶜ := by
    rw [← probReal_univ (μ := P), ← Set.union_compl_self G]; exact measureReal_union_le _ _
  have hc_sub : Gᶜ ⊆ {xs : Fin m → X | ¬ ∀ i : Fin m, xs i ∈ p.support} ∪
      {xs : Fin m → X | ¬ ∀ x ∈ p.support, ∃ i : Fin m, xs i = x} := by
    intro xs hxs; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, G] at hxs ⊢
    exact hxs
  have h1 : P.real {xs : Fin m → X | ¬ ∀ i : Fin m, xs i ∈ p.support} = 0 := by
    have hcompl : {xs : Fin m → X | ¬ ∀ i : Fin m, xs i ∈ p.support} =
        {xs : Fin m → X | ∀ i : Fin m, xs i ∈ p.support}ᶜ := by ext; simp
    rw [hcompl, Measure.real, measure_compl (Set.Finite.measurableSet (Set.toFinite _))
      (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [Measure.real] at hP_pos; linarith
  have hGc : P.real Gᶜ ≤ (supportCard p : ℝ) * Real.exp (-(m : ℝ) * minSupportProb p) := by
    refine (measureReal_mono hc_sub (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [h1, zero_add]; exact pi_not_forall_mem_support_exists_eq_le p m
  linarith [measureReal_mono hsub (measure_ne_top P _)]

end CoverageBounds

section PosProdSupport

private lemma pi_vecProb_pos_real_eq_one [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ p.toMeasure).real {xs : Fin k → X | 0 < vecProb p xs} = 1 := by
  classical
  let P := Measure.pi fun _ : Fin k ↦ p.toMeasure
  have hsub0 : {xs : Fin k → X | ¬ 0 < vecProb p xs} ⊆
      ⋃ i : Fin k, {xs : Fin k → X | xs i ∉ p.support} := by
    intro xs hxs; rw [Set.mem_ofPred_eq, vecProb_pos_iff, not_forall] at hxs
    exact Set.mem_iUnion.mpr hxs
  have hnull0 : ∀ i : Fin k, P {xs : Fin k → X | xs i ∉ p.support} = 0 := fun i ↦ by
    have hpre : {xs : Fin k → X | xs i ∉ p.support} =
        (fun xs : Fin k → X ↦ xs i) ⁻¹' p.supportᶜ := rfl
    rw [hpre, (measurePreserving_eval (fun _ : Fin k ↦ p.toMeasure) i).measure_preimage
        (Set.Finite.measurableSet (Set.toFinite _)).nullMeasurableSet,
      PMF.toMeasure_apply p (Set.Finite.measurableSet (Set.toFinite _))]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ p.support
    · simp [hx]
    · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
  have hcompl : {xs : Fin k → X | 0 < vecProb p xs} =
      {xs : Fin k → X | ¬ 0 < vecProb p xs}ᶜ := by ext; simp
  rw [hcompl, Measure.real, measure_compl (Set.Finite.measurableSet (Set.toFinite _))
    (measure_ne_top _ _), measure_mono_null hsub0 (measure_iUnion_null hnull0), measure_univ,
    tsub_zero, ENNReal.toReal_one]

end PosProdSupport

section RepairedTheoremFive

variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma prod_target_cover_and_emp_prob_le (p q : PMF X) {m n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let P := (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure))
    P.real {ω | δ ≤ pmfTVDist (empiricalPMF hn ω.2) q} ≤
      Real.exp (-(n : ℝ) * (2 * δ) ^ 2 / 2 + (Fintype.card X : ℝ) * Real.log 2) := by
  intro P
  let X_rv : Fin n → (Fin n → X) → X := fun i xt ↦ xt i
  have hlaw (i : Fin n) (x : X) :
      (Measure.pi fun _ : Fin n ↦ q.toMeasure).real {xt | X_rv i xt = x} = (q x).toReal := by
    change (Measure.pi fun _ : Fin n ↦ q.toMeasure).real ((fun xt ↦ xt i) ⁻¹' {x}) = (q x).toReal
    rw [Measure.real,
      (measurePreserving_eval (fun _ : Fin n ↦ q.toMeasure) i).measure_preimage
        (measurableSet_singleton x).nullMeasurableSet,
      PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]
  have hset : {ω : (Fin m → X) × (Fin n → X) | δ ≤ pmfTVDist (empiricalPMF hn ω.2) q} =
      Set.univ ×ˢ {xt : Fin n → X | 2 * δ ≤ empiricalL1Dist X_rv (fun x ↦ (q x).toReal) xt} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, pmfTVDist_def,
      empiricalPMF_toReal, empiricalL1Dist_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real]
  exact weissman_l1_tail_le hn (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (iIndepFun_pi fun _ ↦ aemeasurable_id) hlaw (by linarith)

/-- Empirical-to-infinite PTLU concentration (`eq:U vs U tilde`, `sec/Apdx.tex:798-808`)
combining Lemma 2 (`prob_pairPosterior_tvDist_gt_le_exp`), the Appendix H perturbation chain,
Weissman's $\ell_1$ empirical target bound, and coupon-collector source coverage. -/
theorem prob_abs_infinitePtlu_sub_eptlu_le (π : UDAClass α X Y) (a : α) (f : X → Y)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {C M κ ε L : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hκ : 0 ≤ κ)
    (hmn : (m + n : ℝ) ≤ κ * (min m n : ℝ))
    (hsmall : Real.sqrt 2 * ε ≤ (1 / 2 : ℝ) * min (Real.sqrt (minSupportProb (π.sourceDist a)))
      (Real.sqrt (minSupportProb (π.targetDist a))))
    (hprior : Real.exp (-C * (min m n : ℝ) * ε ^ 2) ≤
      ∑ a' ∈ ggvdvNeighborhood π (π.sourceDist a) (π.targetDist a) ε, priorPairWeight π a')
    {B₁ B₂ : ℝ} (hB₁_pos : 0 < B₁)
    (hM_thresh : 4 * B₁ + (C + 10 * κ) ≤ M ^ 2 / 8)
    (hB₂ : 2 * B₂ + (C + 10 * κ) ≤ M ^ 2 / 8 - B₁)
    (hB₁_cut : 2 * B₁ ≤
      min (minSupportProb (π.sourceDist a)) (minSupportProb (π.targetDist a)) * κ / 64)
    (hdim : ((Fintype.card X : ℝ) * Real.log 2 + Real.log 32) / B₁ ≤ (min m n : ℝ) * ε ^ 2)
    (hL : 0 ≤ L)
    (hlip : ∀ (a' : α) (f' : X → Y),
      |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| ≤
        L * pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
          (pmfProd (π.sourceDist a) (π.targetDist a)))
    (hS_pos : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g)
    (hβ_pos : 0 < minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    (hΔ₁_small : let K : ℝ := (supportConsistentClassifiers (π.sourceDist a) f).card
      let S : ℝ := ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
        condPriorClassifierWeight π a g
      let Δ₁ : ℝ := L * (M * ε) + Real.exp (-B₂ * (min m n : ℝ) * ε ^ 2)
      K * Δ₁ ≤ S / 2 ∧
        K * (2 * (K + S) / S ^ 2 * Δ₁) ≤
          (1 / 2 : ℝ) * minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    {δ_q : ℝ} (hδ_q : 0 ≤ δ_q) :
    let p := π.sourceDist a
    let q := π.targetDist a
    let fp := restrictToSupport p f
    let r : ℝ := min m n
    let K : ℝ := (supportConsistentClassifiers p f).card
    let S : ℝ := ∑ g ∈ supportConsistentClassifiers p f, condPriorClassifierWeight π a g
    let β := minInfiniteAggregatedProb π a fp
    let Δ₁ : ℝ := L * (M * ε) + Real.exp (-B₂ * r * ε ^ 2)
    let Δ₂ : ℝ := 2 * (K + S) / S ^ 2 * Δ₁
    let err : ℝ :=
      K * ((Real.log (2 / β) + 1) / Real.log 2) * Δ₂ +
        (Real.log (Fintype.card Y) / Real.log 2) * δ_q
    let P := (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure))
    1 - Real.exp (-B₁ * r * ε ^ 2) -
        (supportCard p : ℝ) * Real.exp (-(m : ℝ) * minSupportProb p) -
        Real.exp (-(n : ℝ) * (2 * δ_q) ^ 2 / 2 + (Fintype.card X : ℝ) * Real.log 2) ≤
      P.real {ω |
        |infinitePtlu π a fp q - eptlu π (ω.1, ω.2, labelVec f ω.1)| ≤ err ∧
        |optimalSampleWiseRisk π (ω.1, ω.2, labelVec f ω.1) q -
          optimalInfiniteSampleWiseRisk π a fp| ≤ K * Δ₂} := by
  intro p q fp r K S β Δ₁ Δ₂ err P
  let A_bad := Finset.univ.filter fun a' : α ↦
    M * ε < pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a')) (pmfProd p q)
  let B_post : Set ((Fin m → X) × (Fin n → X)) :=
    {ω | Real.exp (-B₂ * r * ε ^ 2) < ∑ a' ∈ A_bad, pairPosteriorWeight π ω.1 ω.2 a'}
  let B_cov : Set ((Fin m → X) × (Fin n → X)) :=
    {ω | consistentClassifiers ω.1 (labelVec f ω.1) ≠ supportConsistentClassifiers p f}
  let B_emp : Set ((Fin m → X) × (Fin n → X)) :=
    {ω | δ_q ≤ pmfTVDist (empiricalPMF hn ω.2) q}
  let B_pos : Set ((Fin m → X) × (Fin n → X)) :=
    {ω | ¬ (0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2)}
  let B_mass : Set ((Fin m → X) × (Fin n → X)) :=
    {ω | pairSampleMarginalWeight π ω.1 ω.2 = 0}
  let G : Set ((Fin m → X) × (Fin n → X)) :=
    {ω | |infinitePtlu π a fp q - eptlu π (ω.1, ω.2, labelVec f ω.1)| ≤ err ∧
      |optimalSampleWiseRisk π (ω.1, ω.2, labelVec f ω.1) q -
        optimalInfiniteSampleWiseRisk π a fp| ≤ K * Δ₂}
  have hB_post : P.real B_post ≤ Real.exp (-B₁ * r * ε ^ 2) :=
    prob_pairPosterior_tvDist_gt_le_exp π p q hm hn hε hM hκ hmn hsmall hprior hB₁_pos
      hM_thresh hB₂ hB₁_cut hdim
  have hB_cov : P.real B_cov ≤ (supportCard p : ℝ) * Real.exp (-(m : ℝ) * minSupportProb p) := by
    have hcov := prob_consistentClassifiers_eq_supportConsistentClassifiers p f m
    have hset : B_cov =
        {xs : Fin m → X |
          consistentClassifiers xs (labelVec f xs) = supportConsistentClassifiers p f}ᶜ ×ˢ
          Set.univ := by ext ω; simp [B_cov]
    have hmeas : MeasurableSet
        {xs : Fin m → X |
          consistentClassifiers xs (labelVec f xs) = supportConsistentClassifiers p f} :=
      (Set.toFinite _).measurableSet
    rw [hset, Measure.real, Measure.prod_prod, measure_univ, mul_one,
      measure_compl hmeas (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [Measure.real] at hcov; linarith
  have hB_emp : P.real B_emp ≤
      Real.exp (-(n : ℝ) * (2 * δ_q) ^ 2 / 2 + (Fintype.card X : ℝ) * Real.log 2) :=
    prod_target_cover_and_emp_prob_le p q hn δ_q hδ_q
  have hB_pos : P.real B_pos = 0 := by
    have hpos_m : P.real {ω | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2} = 1 := by
      have hprod : {ω : (Fin m → X) × (Fin n → X) | 0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2} =
          {xs | 0 < vecProb p xs} ×ˢ {xt | 0 < vecProb q xt} := by ext ω; simp
      rw [hprod, Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real,
        ← Measure.real, pi_vecProb_pos_real_eq_one p m, pi_vecProb_pos_real_eq_one q n, mul_one]
    have hp_eq : B_pos = {ω : (Fin m → X) × (Fin n → X) |
        0 < vecProb p ω.1 ∧ 0 < vecProb q ω.2}ᶜ := by ext; simp [B_pos]
    rw [hp_eq, Measure.real, measure_compl (Set.Finite.measurableSet (Set.toFinite _))
      (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [Measure.real] at hpos_m; linarith
  have hB_mass : P.real B_mass = 0 := by
    have hsub_mass : B_mass ⊆ B_pos := by
      intro ω hω hpos
      have ha_pos : 0 < priorPairWeight π a := by
        by_contra hle
        simp [condPriorClassifierWeight_def,
          le_antisymm (not_lt.mp hle) (priorPairWeight_nonneg π a)] at hS_pos
      have hle : priorPairWeight π a * vecProb p ω.1 * vecProb q ω.2 ≤
          pairSampleMarginalWeight π ω.1 ω.2 := by
        rw [pairSampleMarginalWeight_def]
        exact Finset.single_le_sum (f := fun a' : α ↦ priorPairWeight π a' *
            vecProb (π.sourceDist a') ω.1 * vecProb (π.targetDist a') ω.2)
          (fun a' _ ↦ mul_nonneg (mul_nonneg (priorPairWeight_nonneg π a')
            (vecProb_nonneg _ _)) (vecProb_nonneg _ _)) (Finset.mem_univ a)
      have hpos_prod : 0 < priorPairWeight π a * vecProb p ω.1 * vecProb q ω.2 :=
        mul_pos (mul_pos ha_pos hpos.1) hpos.2
      have h0 : pairSampleMarginalWeight π ω.1 ω.2 = 0 := hω
      linarith
    exact le_antisymm ((measureReal_mono hsub_mass (measure_ne_top _ _)).trans_eq hB_pos)
      measureReal_nonneg
  have hsub_good : Gᶜ ⊆ B_post ∪ B_cov ∪ B_emp ∪ B_mass := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hpost_not, hcov_not⟩, hemp_not⟩, hmass_not⟩ := hnot
    have htail : ∑ a' ∈ A_bad, pairPosteriorWeight π ω.1 ω.2 a' ≤
        Real.exp (-B₂ * r * ε ^ 2) := not_lt.mp hpost_not
    have hcons : consistentClassifiers ω.1 (labelVec f ω.1) =
        supportConsistentClassifiers p f := not_ne_iff.mp hcov_not
    have hemp : pmfTVDist (empiricalPMF hn ω.2) q < δ_q := not_le.mp hemp_not
    have hm_pos : 0 < pairSampleMarginalWeight π ω.1 ω.2 :=
      lt_of_le_of_ne (pairSampleMarginalWeight_nonneg π ω.1 ω.2) (Ne.symm hmass_not)
    have hwt : ∀ f' ∈ supportConsistentClassifiers p f,
        |unlabeledClassifierPosteriorWeight π ω.1 ω.2 f' -
          condPriorClassifierWeight π a f'| ≤ Δ₁ := fun f' _ ↦
      abs_unlabeledClassifierPosteriorWeight_sub_le π a ω.1 ω.2 f' hL
        (mul_nonneg hM hε) hm_pos (fun a' ↦ hlip a' f') htail
    have hΔ₁_nn : 0 ≤ Δ₁ := add_nonneg (mul_nonneg hL (mul_nonneg hM hε)) (Real.exp_pos _).le
    have hΔ₂_nn : 0 ≤ Δ₂ :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (Nat.cast_nonneg _) hS_pos.le)) (sq_nonneg _)) hΔ₁_nn
    have hS_small : K * Δ₁ ≤ (1 / 2 : ℝ) * S := by
      have h1 := hΔ₁_small.1; dsimp [K, S, Δ₁, r] at h1 ⊢; linarith
    have hpost : ∀ f' ∈ supportConsistentClassifiers p f,
        |(infinitePosteriorClassifier π a fp f').toReal -
          (posteriorClassifier π (ω.1, ω.2, labelVec f ω.1) f').toReal| ≤ Δ₂ := fun f' _ ↦
      abs_infinitePosterior_sub_posterior_le π a f hcons hm_pos hΔ₁_nn hwt
        hS_small hS_pos f'
    have hS_unl_pos : 0 < ∑ g ∈ supportConsistentClassifiers p f,
        unlabeledClassifierPosteriorWeight π ω.1 ω.2 g := by
      have hsum_diff : |∑ g ∈ supportConsistentClassifiers p f,
          (unlabeledClassifierPosteriorWeight π ω.1 ω.2 g -
            condPriorClassifierWeight π a g)| ≤ K * Δ₁ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact (Finset.sum_le_sum fun g hg ↦ hwt g hg).trans_eq
          (by simp [K, Finset.sum_const, nsmul_eq_mul])
      rw [Finset.sum_sub_distrib] at hsum_diff
      linarith [(abs_le.mp hsum_diff).1, hS_small]
    have hs_pos : 0 < sampleMarginalWeight π (ω.1, ω.2, labelVec f ω.1) := by
      rw [sampleMarginalWeight_eq_sum_consistent_mul_pairSampleMarginalWeight, hcons]
      exact mul_pos hS_unl_pos hm_pos
    have hopt_diff : |optimalSampleWiseRisk π (ω.1, ω.2, labelVec f ω.1) q -
        optimalInfiniteSampleWiseRisk π a fp| ≤ K * Δ₂ :=
      abs_optimalSampleWiseRisk_sub_optimalInfiniteSampleWiseRisk_le π a f hcons hm_pos
        hs_pos hS_pos hΔ₂_nn hpost
    have hptlu_diff : |infinitePtlu π a fp q -
        ptlu π (ω.1, ω.2, labelVec f ω.1) q| ≤
        K * ((Real.log (2 / β) + 1) / Real.log 2) * Δ₂ := by
      rw [infinitePtlu_def, ptlu_def, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ x : X, |(q x).toReal *
          shannonEntropyBits (aggregateClassifier (infinitePosteriorClassifier π a fp) x) -
          (q x).toReal * shannonEntropyBits
            (aggregateClassifier (posteriorClassifier π (ω.1, ω.2, labelVec f ω.1)) x)| ≤
          (q x).toReal * (K * ((Real.log (2 / β) + 1) / Real.log 2) * Δ₂) := fun x ↦ by
        by_cases hx : x ∈ q.support
        · rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (abs_shannonEntropyBits_aggregate_sub_le π a f hcons
            hm_pos hs_pos hS_pos hΔ₂_nn hpost hβ_pos hΔ₁_small.2 hx) ENNReal.toReal_nonneg
        · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
      exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq (by
        rw [← Finset.sum_mul, sum_pmf_toReal, one_mul])
    have hept_diff : |ptlu π (ω.1, ω.2, labelVec f ω.1) q -
        eptlu π (ω.1, ω.2, labelVec f ω.1)| ≤
        (Real.log (Fintype.card Y) / Real.log 2) * δ_q := by
      refine (abs_ptlu_sub_eptlu_le π hn ω.1 ω.2 (labelVec f ω.1) q).trans ?_
      exact mul_le_mul_of_nonneg_left hemp.le (div_nonneg (Real.log_nonneg
        (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)) (Real.log_pos one_lt_two).le)
    have hinf_ept : |infinitePtlu π a fp q - eptlu π (ω.1, ω.2, labelVec f ω.1)| ≤ err := by
      have htri := abs_sub_le (infinitePtlu π a fp q) (ptlu π (ω.1, ω.2, labelVec f ω.1) q)
        (eptlu π (ω.1, ω.2, labelVec f ω.1))
      linarith
    exact hω ⟨hinf_ept, hopt_diff⟩
  have huniv : 1 ≤ P.real G + P.real Gᶜ := by
    rw [← probReal_univ (μ := P), ← Set.union_compl_self G]; exact measureReal_union_le _ _
  have hGc : P.real Gᶜ ≤ Real.exp (-B₁ * r * ε ^ 2) +
      (supportCard p : ℝ) * Real.exp (-(m : ℝ) * minSupportProb p) +
      Real.exp (-(n : ℝ) * (2 * δ_q) ^ 2 / 2 + (Fintype.card X : ℝ) * Real.log 2) := by
    refine (measureReal_mono hsub_good (measure_ne_top P _)).trans ?_
    calc
      P.real (B_post ∪ B_cov ∪ B_emp ∪ B_mass)
          ≤ P.real (B_post ∪ B_cov ∪ B_emp) + P.real B_mass := measureReal_union_le _ _
      _ ≤ (P.real (B_post ∪ B_cov) + P.real B_emp) + P.real B_mass :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ ((P.real B_post + P.real B_cov) + P.real B_emp) + P.real B_mass :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ ≤ _ := by linarith [hB_post, hB_cov, hB_emp, hB_mass]
  linarith

/-- Repaired Theorem 5 (`thm:finite to infinite`, `sec/5EPTLU.tex:86`), $k > 2$: for
$|\mathcal{Y}| \ge 3$, under the concentration, Lipschitz, and support-coverage conditions, every
`InfiniteLearner` $\mathscr{A}_\infty$ satisfies
$(\widetilde{U}(s_{m,n}) - \mathrm{err} - 1) / \log_2(|\mathcal{Y}| - 1) \le
e(\mathscr{A}_\infty; p_a, q_a, f_{p_a})$ with high probability under $p_a^m \otimes q_a^n$. -/
theorem prob_infiniteSampleWiseRisk_ge_eptlu_of_card_gt_two (hcard : 3 ≤ Fintype.card Y)
    (π : UDAClass α X Y) (A_inf : InfiniteLearner α π.sourceDist Y) (a : α) (f : X → Y)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {C M κ ε L : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hκ : 0 ≤ κ)
    (hmn : (m + n : ℝ) ≤ κ * (min m n : ℝ))
    (hsmall : Real.sqrt 2 * ε ≤ (1 / 2 : ℝ) * min (Real.sqrt (minSupportProb (π.sourceDist a)))
      (Real.sqrt (minSupportProb (π.targetDist a))))
    (hprior : Real.exp (-C * (min m n : ℝ) * ε ^ 2) ≤
      ∑ a' ∈ ggvdvNeighborhood π (π.sourceDist a) (π.targetDist a) ε, priorPairWeight π a')
    {B₁ B₂ : ℝ} (hB₁_pos : 0 < B₁)
    (hM_thresh : 4 * B₁ + (C + 10 * κ) ≤ M ^ 2 / 8)
    (hB₂ : 2 * B₂ + (C + 10 * κ) ≤ M ^ 2 / 8 - B₁)
    (hB₁_cut : 2 * B₁ ≤
      min (minSupportProb (π.sourceDist a)) (minSupportProb (π.targetDist a)) * κ / 64)
    (hdim : ((Fintype.card X : ℝ) * Real.log 2 + Real.log 32) / B₁ ≤ (min m n : ℝ) * ε ^ 2)
    (hL : 0 ≤ L)
    (hlip : ∀ (a' : α) (f' : X → Y),
      |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| ≤
        L * pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
          (pmfProd (π.sourceDist a) (π.targetDist a)))
    (hS_pos : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g)
    (hβ_pos : 0 < minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    (hΔ₁_small : let K : ℝ := (supportConsistentClassifiers (π.sourceDist a) f).card
      let S : ℝ := ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
        condPriorClassifierWeight π a g
      let Δ₁ : ℝ := L * (M * ε) + Real.exp (-B₂ * (min m n : ℝ) * ε ^ 2)
      K * Δ₁ ≤ S / 2 ∧
        K * (2 * (K + S) / S ^ 2 * Δ₁) ≤
          (1 / 2 : ℝ) * minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    {δ_q : ℝ} (hδ_q : 0 ≤ δ_q) :
    let K : ℝ := (supportConsistentClassifiers (π.sourceDist a) f).card
    let S : ℝ :=
      ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f, condPriorClassifierWeight π a g
    let err : ℝ :=
      K * ((Real.log (2 / minInfiniteAggregatedProb π a
          (restrictToSupport (π.sourceDist a) f)) + 1) / Real.log 2) *
        (2 * (K + S) / S ^ 2 * (L * (M * ε) + Real.exp (-B₂ * (min m n : ℝ) * ε ^ 2))) +
        (Real.log (Fintype.card Y) / Real.log 2) * δ_q
    1 - Real.exp (-B₁ * (min m n : ℝ) * ε ^ 2) -
        (supportCard (π.sourceDist a) : ℝ) *
          Real.exp (-(m : ℝ) * minSupportProb (π.sourceDist a)) -
        Real.exp (-(n : ℝ) * (2 * δ_q) ^ 2 / 2 + (Fintype.card X : ℝ) * Real.log 2) ≤
      ((Measure.pi (fun _ : Fin m ↦ (π.sourceDist a).toMeasure)).prod
          (Measure.pi (fun _ : Fin n ↦ (π.targetDist a).toMeasure))).real
        {ω |
          (eptlu π (ω.1, ω.2, labelVec f ω.1) - err - 1) /
              (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) ≤
            infiniteSampleWiseRisk π A_inf a (restrictToSupport (π.sourceDist a) f)} := by
  intro K S err
  refine (prob_abs_infinitePtlu_sub_eptlu_le π a f hm hn hε hM hκ hmn hsmall hprior hB₁_pos
    hM_thresh hB₂ hB₁_cut hdim hL hlip hS_pos hβ_pos hΔ₁_small hδ_q).trans
    (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
  have h1 : eptlu π (ω.1, ω.2, labelVec f ω.1) - err ≤
      infinitePtlu π a (restrictToSupport (π.sourceDist a) f) (π.targetDist a) :=
    by linarith [(abs_le.mp hω.1).1]
  have hc : (3 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hcard
  have hden : 0 < Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  exact le_trans (div_le_div_of_nonneg_right (sub_le_sub_right h1 1) hden.le)
    (infiniteSampleWiseRisk_ge_infinitePtlu_sub_one_div_log hcard π A_inf a _)

/-- Repaired Theorem 5 (`thm:finite to infinite`, `sec/5EPTLU.tex:87`), $k = 2$: for
$|\mathcal{Y}| = 2$, under the concentration, Lipschitz, and support-coverage conditions, every
`InfiniteLearner` $\mathscr{A}_\infty$ satisfies both the infinite-optimal-risk bound
$\max(0, \widetilde{U}(s_{m,n}) - \mathrm{err})^2 / 4 + e^*(p_a, q_a, f_{p_a})^2 \le
e(\mathscr{A}_\infty; p_a, q_a, f_{p_a})$ and the finite-sample optimal-risk bridge
$\max(0, \widetilde{U}(s_{m,n}) - \mathrm{err})^2 / 4 +
\max(0, e^*(s_{m,n}, q_a) - K \Delta_2)^2 \le e(\mathscr{A}_\infty; p_a, q_a, f_{p_a})$. -/
theorem prob_infiniteSampleWiseRisk_ge_eptlu_of_card_two (hcard : Fintype.card Y = 2)
    (π : UDAClass α X Y) (A_inf : InfiniteLearner α π.sourceDist Y) (a : α) (f : X → Y)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {C M κ ε L : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hκ : 0 ≤ κ)
    (hmn : (m + n : ℝ) ≤ κ * (min m n : ℝ))
    (hsmall : Real.sqrt 2 * ε ≤ (1 / 2 : ℝ) * min (Real.sqrt (minSupportProb (π.sourceDist a)))
      (Real.sqrt (minSupportProb (π.targetDist a))))
    (hprior : Real.exp (-C * (min m n : ℝ) * ε ^ 2) ≤
      ∑ a' ∈ ggvdvNeighborhood π (π.sourceDist a) (π.targetDist a) ε, priorPairWeight π a')
    {B₁ B₂ : ℝ} (hB₁_pos : 0 < B₁)
    (hM_thresh : 4 * B₁ + (C + 10 * κ) ≤ M ^ 2 / 8)
    (hB₂ : 2 * B₂ + (C + 10 * κ) ≤ M ^ 2 / 8 - B₁)
    (hB₁_cut : 2 * B₁ ≤
      min (minSupportProb (π.sourceDist a)) (minSupportProb (π.targetDist a)) * κ / 64)
    (hdim : ((Fintype.card X : ℝ) * Real.log 2 + Real.log 32) / B₁ ≤ (min m n : ℝ) * ε ^ 2)
    (hL : 0 ≤ L)
    (hlip : ∀ (a' : α) (f' : X → Y),
      |condPriorClassifierWeight π a' f' - condPriorClassifierWeight π a f'| ≤
        L * pmfTVDist (pmfProd (π.sourceDist a') (π.targetDist a'))
          (pmfProd (π.sourceDist a) (π.targetDist a)))
    (hS_pos : 0 < ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
      condPriorClassifierWeight π a g)
    (hβ_pos : 0 < minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    (hΔ₁_small : let K : ℝ := (supportConsistentClassifiers (π.sourceDist a) f).card
      let S : ℝ := ∑ g ∈ supportConsistentClassifiers (π.sourceDist a) f,
        condPriorClassifierWeight π a g
      let Δ₁ : ℝ := L * (M * ε) + Real.exp (-B₂ * (min m n : ℝ) * ε ^ 2)
      K * Δ₁ ≤ S / 2 ∧
        K * (2 * (K + S) / S ^ 2 * Δ₁) ≤
          (1 / 2 : ℝ) * minInfiniteAggregatedProb π a (restrictToSupport (π.sourceDist a) f))
    {δ_q : ℝ} (hδ_q : 0 ≤ δ_q) :
    let p := π.sourceDist a
    let fp := restrictToSupport p f
    let K : ℝ := (supportConsistentClassifiers p f).card
    let Δ₂ : ℝ :=
      2 * (K + ∑ g ∈ supportConsistentClassifiers p f, condPriorClassifierWeight π a g) /
          (∑ g ∈ supportConsistentClassifiers p f, condPriorClassifierWeight π a g) ^ 2 *
        (L * (M * ε) + Real.exp (-B₂ * (min m n : ℝ) * ε ^ 2))
    let err : ℝ :=
      K * ((Real.log (2 / minInfiniteAggregatedProb π a fp) + 1) / Real.log 2) * Δ₂ +
        (Real.log (Fintype.card Y) / Real.log 2) * δ_q
    1 - Real.exp (-B₁ * (min m n : ℝ) * ε ^ 2) -
        (supportCard p : ℝ) * Real.exp (-(m : ℝ) * minSupportProb p) -
        Real.exp (-(n : ℝ) * (2 * δ_q) ^ 2 / 2 + (Fintype.card X : ℝ) * Real.log 2) ≤
      ((Measure.pi (fun _ : Fin m ↦ p.toMeasure)).prod
          (Measure.pi (fun _ : Fin n ↦ (π.targetDist a).toMeasure))).real
        {ω |
          (max 0 (eptlu π (ω.1, ω.2, labelVec f ω.1) - err)) ^ 2 / 4 +
              (optimalInfiniteSampleWiseRisk π a fp) ^ 2 ≤
            infiniteSampleWiseRisk π A_inf a fp ∧
          (max 0 (eptlu π (ω.1, ω.2, labelVec f ω.1) - err)) ^ 2 / 4 +
              (max 0 (optimalSampleWiseRisk π (ω.1, ω.2, labelVec f ω.1)
                (π.targetDist a) - K * Δ₂)) ^ 2 ≤
            infiniteSampleWiseRisk π A_inf a fp} := by
  intro p fp K Δ₂ err
  refine (prob_abs_infinitePtlu_sub_eptlu_le π a f hm hn hε hM hκ hmn hsmall hprior hB₁_pos
    hM_thresh hB₂ hB₁_cut hdim hL hlip hS_pos hβ_pos hΔ₁_small hδ_q).trans
    (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
  have h1 : eptlu π (ω.1, ω.2, labelVec f ω.1) - err ≤
      infinitePtlu π a fp (π.targetDist a) := by linarith [(abs_le.mp hω.1).1]
  have h2 : optimalSampleWiseRisk π (ω.1, ω.2, labelVec f ω.1) (π.targetDist a) - K * Δ₂ ≤
      optimalInfiniteSampleWiseRisk π a fp := by linarith [(abs_le.mp hω.2).2]
  have hmax1 := max_le (infinitePtlu_nonneg π a fp (π.targetDist a)) h1
  have hsq1 : (max 0 (eptlu π (ω.1, ω.2, labelVec f ω.1) - err)) ^ 2 / 4 ≤
      (infinitePtlu π a fp (π.targetDist a)) ^ 2 / 4 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left 0 _) hmax1 2) (by norm_num)
  have hopt_nn : 0 ≤ optimalInfiniteSampleWiseRisk π a fp := by
    rw [optimalInfiniteSampleWiseRisk_def]; exact infiniteSampleWiseRisk_nonneg _ _ _ _
  have hmax2 := max_le hopt_nn h2
  have hsq2 : (max 0 (optimalSampleWiseRisk π (ω.1, ω.2, labelVec f ω.1)
      (π.targetDist a) - K * Δ₂)) ^ 2 ≤ (optimalInfiniteSampleWiseRisk π a fp) ^ 2 :=
    pow_le_pow_left₀ (le_max_left 0 _) hmax2 2
  have hlb :=
    infiniteSampleWiseRisk_ge_infinitePtlu_sq_div_four_add_optimal_sq hcard π A_inf a fp
  exact ⟨by linarith, by linarith⟩

end RepairedTheoremFive

end Papers.arxiv_2507_06552

end
