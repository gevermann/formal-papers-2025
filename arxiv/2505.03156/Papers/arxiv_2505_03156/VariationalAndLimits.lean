module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Mayrink Verdun, Alex Oesterling,
   Himabindu Lakkaraju, Flavio P. Calmon, "Soft Best-of-n Sampling for Model Alignment",
   arXiv:2505.03156 (v1), https://arxiv.org/abs/2505.03156. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03156.UpperBounds
public import PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational

/-!
# Variational Optimality, Limiting Regimes, and Relative Sub-Gaussian Corollary

This module formalizes:
1. the KL-constrained variational optimality and uniqueness of the exponentially tilted
   distributions `tiltedDist P r lam` and `blockwiseTiltedDist P r m lam` via the Gibbs
   free-energy variational principle in
   `PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational`;
2. the asymptotic limits of `softBonMeasure P r n lam` as `n → ∞` (in KL divergence, total
   variation, and singleton probabilities), as `λ → ∞` (recovering `P`), and as `λ → 0⁺`
   (recovering the Best-of-`n` expected reward and Best-of-`n` singleton probabilities);
3. the unbounded and bounded relative sub-Gaussian reward-gap corollaries derived from
   `donsker_varadhan_reward_gap_unbounded_le` and `donsker_varadhan_reward_gap_bounded_le`.

## Main declarations

* `Papers.arxiv_2505_03156.tiltedDist_eq_tilted_neg`,
  `Papers.arxiv_2505_03156.klDiv_tiltedDist_base_ne_top`,
  `Papers.arxiv_2505_03156.tiltedDist_maximizes_reward_sub_kl`,
  `Papers.arxiv_2505_03156.eq_tiltedDist_of_reward_sub_kl_ge`,
  `Papers.arxiv_2505_03156.tiltedDist_solves_kl_constrained_opt`,
  `Papers.arxiv_2505_03156.blockwiseTiltedDist_solves_kl_constrained_opt`:
  Gibbs variational optimality and uniqueness of `tiltedDist P r lam` and
  `blockwiseTiltedDist P r m lam`.
* `Papers.arxiv_2505_03156.tendsto_klDiv_tiltedDist_softBonMeasure_atTop`,
  `Papers.arxiv_2505_03156.tendsto_klDiv_tiltedDist_softBonMeasure_atTop_ennreal`,
  `Papers.arxiv_2505_03156.tendsto_probTvDist_tiltedDist_softBonMeasure_atTop`,
  `Papers.arxiv_2505_03156.tendsto_softBonMeasure_real_singleton_atTop_n`:
  `n → ∞` convergence of `softBonMeasure P r n lam` to `tiltedDist P r lam`.
* `Papers.arxiv_2505_03156.tendsto_softBonMeasure_real_singleton_lam_atTop`,
  `Papers.arxiv_2505_03156.tendsto_probTvDist_softBonMeasure_base_lam_atTop`:
  high-temperature limit `λ → ∞` recovering `P`.
* `Papers.arxiv_2505_03156.tendsto_integral_reward_softBonMeasure_nhdsWithin_zero`,
  `Papers.arxiv_2505_03156.tendsto_softBonMeasure_real_singleton_nhdsWithin_zero`,
  `Papers.arxiv_2505_03156.tendsto_probTvDist_softBonMeasure_bonMeasure_nhdsWithin_zero`:
  low-temperature limits `λ → 0⁺` recovering Best-of-`n`.
* `Papers.arxiv_2505_03156.donsker_varadhan_rel_reward_gap_unbounded_le`,
  `Papers.arxiv_2505_03156.donsker_varadhan_rel_reward_gap_bounded_le`:
  relative `O(n⁻¹/²)` sub-Gaussian reward-gap corollaries (unbounded and `0 ≤ r ≤ 1`).

## Source correspondence

* `arxiv/intro.tex:7-18`: `\label{eq:KL-optimization}`,
  `\label{eq:Pstar-def}` (`tiltedDist_maximizes_reward_sub_kl`,
  `eq_tiltedDist_of_reward_sub_kl_ge`, `tiltedDist_solves_kl_constrained_opt`).
* `arxiv/problem_formulation.tex:29-30`:
  limiting regimes (`n → ∞`, `λ → ∞`, `λ → 0⁺`).
* `arxiv/appendix.tex:389-411`:
  relative sub-Gaussian Donsker–Varadhan corollaries
  (`donsker_varadhan_rel_reward_gap_unbounded_le`, `donsker_varadhan_rel_reward_gap_bounded_le`).
* `arxiv/additive_reward.tex:6-11`:
  `\label{eq:KL-optimization-iid}` (`blockwiseTiltedDist_solves_kl_constrained_opt`).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2505_03156

section VariationalOptimality

/-- Expresses `tiltedDist P r lam` as a negative-cost Gibbs tilt with cost `C x = -(r x / lam)`. -/
theorem tiltedDist_eq_tilted_neg {X : Type*} [MeasurableSpace X] (P : Measure X)
    (r : X → ℝ) (lam : ℝ) :
    tiltedDist P r lam = P.tilted (fun x ↦ -(-(r x / lam))) := by
  rw [tiltedDist_def]
  simp only [neg_neg]

/-- On a finite space, the KL divergence `klDiv (tiltedDist P r lam) P` is finite. -/
theorem klDiv_tiltedDist_base_ne_top {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) (lam : ℝ) :
    klDiv (tiltedDist P r lam) P ≠ ⊤ := by
  have _ := isProbabilityMeasure_tilted (μ := P) (f := fun x ↦ -(-(r x / lam)))
    Integrable.of_finite
  rw [tiltedDist_eq_tilted_neg]
  exact (gibbsFreeEnergy_tilted_neg P (C := fun x ↦ -(r x / lam))
    Integrable.of_finite Integrable.of_finite).1

private lemma lam_mul_gibbsFreeEnergy_eq {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (r : X → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    lam * gibbsFreeEnergy P Q (fun x ↦ -(r x / lam)) =
      -(∫ x, r x ∂Q - lam * (klDiv Q P).toReal) := by
  rw [gibbsFreeEnergy_apply]
  have hint : ∫ x, -(r x / lam) ∂Q = -(∫ x, r x ∂Q) / lam := by
    simp_rw [div_eq_mul_inv]
    rw [integral_neg, integral_mul_const]
    ring
  rw [hint]
  field_simp [hlam]
  ring

/-- **Lagrangian variational optimality**:
for `0 < lam`, `tiltedDist P r lam` maximizes `E_Q[r] - lam * KL(Q ‖ P)` among all probability
measures `Q` with `klDiv Q P ≠ ⊤`. -/
theorem tiltedDist_maximizes_reward_sub_kl {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (r : X → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hkl : klDiv Q P ≠ ⊤) :
    ∫ x, r x ∂Q - lam * (klDiv Q P).toReal ≤
      ∫ x, r x ∂tiltedDist P r lam - lam * (klDiv (tiltedDist P r lam) P).toReal := by
  let C : X → ℝ := fun x ↦ -(r x / lam)
  have _ := isProbabilityMeasure_tilted (μ := P) (f := fun x ↦ -C x) Integrable.of_finite
  have hmin : gibbsFreeEnergy P (tiltedDist P r lam) C ≤ gibbsFreeEnergy P Q C := by
    rw [tiltedDist_eq_tilted_neg]
    calc
      gibbsFreeEnergy P (P.tilted (fun x ↦ -C x)) C
          = -Real.log (∫ x, Real.exp (-C x) ∂P) :=
            (gibbsFreeEnergy_tilted_neg P (C := C) Integrable.of_finite Integrable.of_finite).2
      _ ≤ gibbsFreeEnergy P Q C :=
            neg_log_integral_exp_neg_le_gibbsFreeEnergy P Q hkl
              Integrable.of_finite Integrable.of_finite
  have hmul := mul_le_mul_of_nonneg_left hmin hlam.le
  rw [lam_mul_gibbsFreeEnergy_eq P (tiltedDist P r lam) r hlam.ne',
    lam_mul_gibbsFreeEnergy_eq P Q r hlam.ne'] at hmul
  linarith

/-- **Uniqueness of the Gibbs variational maximizer**: if `Q` attains at least the objective
`E_{P^*_λ}[r] - λ KL(P^*_λ ‖ P)` with `klDiv Q P ≠ ⊤`, then `Q = tiltedDist P r lam`. -/
theorem eq_tiltedDist_of_reward_sub_kl_ge {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (r : X → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hkl : klDiv Q P ≠ ⊤)
    (hle : ∫ x, r x ∂tiltedDist P r lam - lam * (klDiv (tiltedDist P r lam) P).toReal ≤
      ∫ x, r x ∂Q - lam * (klDiv Q P).toReal) :
    Q = tiltedDist P r lam := by
  let C : X → ℝ := fun x ↦ -(r x / lam)
  have _ := isProbabilityMeasure_tilted (μ := P) (f := fun x ↦ -C x) Integrable.of_finite
  have hmul : lam * gibbsFreeEnergy P Q C ≤ lam * gibbsFreeEnergy P (tiltedDist P r lam) C := by
    rw [lam_mul_gibbsFreeEnergy_eq P Q r hlam.ne',
      lam_mul_gibbsFreeEnergy_eq P (tiltedDist P r lam) r hlam.ne']
    linarith
  have hle_gibbs : gibbsFreeEnergy P Q C ≤ -Real.log (∫ x, Real.exp (-C x) ∂P) := by
    have h1 : gibbsFreeEnergy P Q C ≤ gibbsFreeEnergy P (tiltedDist P r lam) C :=
      le_of_mul_le_mul_left hmul hlam
    rw [tiltedDist_eq_tilted_neg] at h1
    exact h1.trans_eq
      (gibbsFreeEnergy_tilted_neg P (C := C) Integrable.of_finite Integrable.of_finite).2
  rw [tiltedDist_eq_tilted_neg]
  exact eq_tilted_neg_of_gibbsFreeEnergy_le P Q hkl Integrable.of_finite Integrable.of_finite
    hle_gibbs

/-- **KL-constrained variational optimality**: among all probability
measures `Q` satisfying `klDiv Q P ≤ klDiv (tiltedDist P r lam) P` for `0 < lam`,
`tiltedDist P r lam` uniquely maximizes the expected reward `E_Q[r]`. -/
theorem tiltedDist_solves_kl_constrained_opt {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (r : X → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hkl : klDiv Q P ≤ klDiv (tiltedDist P r lam) P) :
    ∫ x, r x ∂Q ≤ ∫ x, r x ∂tiltedDist P r lam ∧
      (∫ x, r x ∂Q = ∫ x, r x ∂tiltedDist P r lam → Q = tiltedDist P r lam) := by
  have hkl_base : klDiv (tiltedDist P r lam) P ≠ ⊤ := klDiv_tiltedDist_base_ne_top P r lam
  have hkl_ne_top : klDiv Q P ≠ ⊤ := ne_top_of_le_ne_top hkl_base hkl
  have hkl_toReal : (klDiv Q P).toReal ≤ (klDiv (tiltedDist P r lam) P).toReal :=
    ENNReal.toReal_mono hkl_base hkl
  have hmax := tiltedDist_maximizes_reward_sub_kl P Q r hlam hkl_ne_top
  have hmul : lam * (klDiv Q P).toReal ≤ lam * (klDiv (tiltedDist P r lam) P).toReal :=
    mul_le_mul_of_nonneg_left hkl_toReal hlam.le
  refine ⟨by linarith, fun heq ↦ ?_⟩
  exact eq_tiltedDist_of_reward_sub_kl_ge P Q r hlam hkl_ne_top (by linarith)

/-- **Blockwise KL-constrained variational optimality**:
among all probability measures `Q` on `Fin m → X` satisfying
`klDiv Q (Measure.pi fun _ : Fin m ↦ P) ≤`
`klDiv (blockwiseTiltedDist P r m lam) (Measure.pi fun _ : Fin m ↦ P)` for `0 < lam`,
`blockwiseTiltedDist P r m lam` uniquely maximizes expected `additiveReward r m`. -/
theorem blockwiseTiltedDist_solves_kl_constrained_opt {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ) (m : ℕ)
    (Q : Measure (Fin m → X)) [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    (hkl : klDiv Q (Measure.pi fun _ : Fin m ↦ P) ≤
      klDiv (blockwiseTiltedDist P r m lam) (Measure.pi fun _ : Fin m ↦ P)) :
    ∫ xs, additiveReward r m xs ∂Q ≤
      ∫ xs, additiveReward r m xs ∂blockwiseTiltedDist P r m lam ∧
      (∫ xs, additiveReward r m xs ∂Q =
        ∫ xs, additiveReward r m xs ∂blockwiseTiltedDist P r m lam →
        Q = blockwiseTiltedDist P r m lam) := by
  rw [blockwiseTiltedDist_def] at hkl ⊢
  exact tiltedDist_solves_kl_constrained_opt
    (Measure.pi fun _ : Fin m ↦ P) Q (additiveReward r m) hlam hkl

end VariationalOptimality

section LimitingRegimes

/-- As `n → ∞` for fixed `0 < lam`, the KL divergence `KL(P^*_λ ‖ P_{n,λ})` converges to `0`. -/
theorem tendsto_klDiv_tiltedDist_softBonMeasure_atTop {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal)
      Filter.atTop (nhds 0) := by
  let V : ℝ := variance (fun x ↦ Real.exp (r x / lam)) P / (∫ x, Real.exp (r x / lam) ∂P) ^ 2
  have h_upper : Tendsto (fun n : ℕ ↦ Real.log (1 + (1 / (n : ℝ)) * V))
      Filter.atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun n : ℕ ↦ 1 + (1 / (n : ℝ)) * V) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hinv.mul_const V)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    rw [Real.log_one] at hlog
    exact hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact toReal_klDiv_tiltedDist_softBonMeasure_le_cv P r hn hlam

/-- As `n → ∞` for fixed `0 < lam`, the total variation distance between `tiltedDist P r lam` and
`softBonMeasure P r n lam` converges to `0`. -/
theorem tendsto_probTvDist_tiltedDist_softBonMeasure_atTop {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam))
      Filter.atTop (nhds 0) := by
  let _ : Fintype X := Fintype.ofFinite X
  have h_upper : Tendsto
      (fun n : ℕ ↦ Real.sqrt ((klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal / 2))
      Filter.atTop (nhds 0) := by
    have hhalf : Tendsto
        (fun n : ℕ ↦ (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal / 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_klDiv_tiltedDist_softBonMeasure_atTop P r hlam).div_const 2
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hhalf
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  have hfin : klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≠ ⊤ := by
    rw [klDiv_tiltedDist_softBonMeasure_eq P r hn lam]
    exact ENNReal.ofReal_ne_top
  exact probTvDist_le_sqrt_half_klDiv hfin

private lemma abs_real_singleton_sub_le_two_probTvDist {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : X) :
    |μ.real {x} - ν.real {x}| ≤ 2 * probTvDist μ ν := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [probTvDist_eq_half_sum_abs]
  have hle : |μ.real {x} - ν.real {x}| ≤ ∑ y : X, |μ.real {y} - ν.real {y}| :=
    Finset.single_le_sum (f := fun y : X ↦ |μ.real {y} - ν.real {y}|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
  linarith

/-- As `n → ∞` for fixed `0 < lam`, every singleton probability
`(softBonMeasure P r n lam).real {x}` converges to `(tiltedDist P r lam).real {x}`. -/
theorem tendsto_softBonMeasure_real_singleton_atTop_n {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : X) :
    Tendsto (fun n : ℕ ↦ (softBonMeasure P r n lam).real {x})
      Filter.atTop (nhds ((tiltedDist P r lam).real {x})) := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2tv : Tendsto (fun n : ℕ ↦ 2 * probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_probTvDist_tiltedDist_softBonMeasure_atTop P r hlam).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2tv
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_real_singleton_sub_le_two_probTvDist (tiltedDist P r lam) (softBonMeasure P r n lam) x

private lemma tendsto_softBonWeight_atTop {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) (i : Fin n) :
    Tendsto (fun lam : ℝ ↦ softBonWeight r n lam xs i) Filter.atTop (nhds (1 / (n : ℝ))) := by
  have hexp : ∀ j : Fin n,
      Tendsto (fun lam : ℝ ↦ Real.exp (r (xs j) / lam)) Filter.atTop (nhds 1) := fun j ↦ by
    have hdiv : Tendsto (fun lam : ℝ ↦ r (xs j) / lam) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hexp0 := Real.continuous_exp.continuousAt.tendsto.comp hdiv
    rw [Real.exp_zero] at hexp0
    exact hexp0
  have hsum : Tendsto (fun lam : ℝ ↦ ∑ j : Fin n, Real.exp (r (xs j) / lam))
      Filter.atTop (nhds (n : ℝ)) := by
    have h1 : Tendsto (fun lam : ℝ ↦ ∑ j : Fin n, Real.exp (r (xs j) / lam))
        Filter.atTop (nhds (∑ _ : Fin n, (1 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ hexp j
    simpa using h1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [softBonWeight_def]
  exact (hexp i).div hsum hn_ne

private lemma sum_pi_eval_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} (f : X → ℝ) (i : Fin n) :
    ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) * f (xs i) = ∑ y : X, P.real {y} * f y := by
  let μ : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ P
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
  have h1 : ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) * f (xs i) =
      ∫ xs : Fin n → X, f (xs i) ∂μ := by
    rw [integral_eq_sum_measureReal]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    have hpi : μ.real {xs} = ∏ k : Fin n, P.real {xs k} := by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
    rw [hpi]
  have h2 : ∫ xs : Fin n → X, f (xs i) ∂μ = ∫ y : X, f y ∂P := by
    calc
      ∫ xs : Fin n → X, f (xs i) ∂μ
          = ∫ xs : Fin n → X, f (Function.eval i xs) ∂μ := rfl
      _ = ∫ y : X, f y ∂Measure.map (Function.eval i) μ :=
            (integral_map (μ := μ) (φ := Function.eval i) (f := f)
              (measurable_pi_apply i).aemeasurable
              (measurable_of_finite _).aestronglyMeasurable).symm
      _ = ∫ y : X, f y ∂P := by rw [hmp.map_eq]
  rw [h1, h2, integral_eq_sum_measureReal]

/-- High-temperature limit (`λ → ∞`): for fixed `0 < n`, `softBonMeasure P r n lam` converges
pointwise to the reference distribution `P`. -/
theorem tendsto_softBonMeasure_real_singleton_lam_atTop {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (x : X) :
    Tendsto (fun lam : ℝ ↦ (softBonMeasure P r n lam).real {x}) Filter.atTop
      (nhds (P.real {x})) := by
  let _ : Fintype X := Fintype.ofFinite X
  simp_rw [softBonMeasure_real_singleton P r hn _ x]
  have hlim_sum :
      ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
        ∑ i : Fin n, ({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / n) (xs i) = P.real {x} := by
    have hswap :
        ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
          ∑ i : Fin n, ({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / n) (xs i) =
        ∑ i : Fin n, ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
          ({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / n) (xs i) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    have heach : ∀ i : Fin n,
        ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
          ({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / n) (xs i) = P.real {x} * (1 / n) := by
      intro i
      rw [sum_pi_eval_eq P (({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / n)) i]
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (by simp)]
      simp
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  rw [← hlim_sum]
  refine tendsto_finsetSum Finset.univ fun xs _ ↦ ?_
  refine (tendsto_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
  by_cases hxi : xs i = x
  · subst hxi
    simpa using tendsto_softBonWeight_atTop r hn xs i
  · simp [hxi]

private lemma integral_softBonMeasure_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) (f : X → ℝ) :
    ∫ x, f x ∂(softBonMeasure P r n lam) =
      ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
        ∑ i : Fin n, softBonWeight r n lam xs i * f (xs i) := by
  have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  rw [integral_eq_sum_measureReal]
  simp_rw [softBonMeasure_real_singleton P r hn lam, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (xs i) (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
  simp

private lemma integral_bonMeasure_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (f : X → ℝ) :
    ∫ x, f x ∂(bonMeasure P r n) =
      ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) * f (bonSample r hn xs) := by
  have _ := isProbabilityMeasure_bonMeasure P r hn
  rw [bonMeasure_of_pos P r hn, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, integral_eq_sum_measureReal]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  have hpi : (Measure.pi fun _ : Fin n ↦ P).real {xs} = ∏ k : Fin n, P.real {xs k} := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  rw [hpi]

private lemma tendsto_softBonWeight_nhdsWithin_zero {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) (i : Fin n) :
    let _ := Classical.propDecidable
    let M := r (bonSample r hn xs)
    let k := (Finset.univ.filter fun j : Fin n ↦ r (xs j) = M).card
    Tendsto (fun lam : ℝ ↦ softBonWeight r n lam xs i) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if r (xs i) = M then (1 : ℝ) / k else 0)) := by
  intro _ M k
  have hrew : ∀ lam : ℝ, softBonWeight r n lam xs i =
      Real.exp ((r (xs i) - M) / lam) / ∑ j : Fin n, Real.exp ((r (xs j) - M) / lam) := by
    intro lam
    rw [softBonWeight_def]
    have hmul_num : Real.exp (r (xs i) / lam) * Real.exp (-M / lam) =
        Real.exp ((r (xs i) - M) / lam) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul_den : (∑ j : Fin n, Real.exp (r (xs j) / lam)) * Real.exp (-M / lam) =
        ∑ j : Fin n, Real.exp ((r (xs j) - M) / lam) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    have hne : Real.exp (-M / lam) ≠ 0 := (Real.exp_pos _).ne'
    rw [← hmul_num, ← hmul_den, mul_div_mul_right _ _ hne]
  have hterm : ∀ j : Fin n,
      Tendsto (fun lam : ℝ ↦ Real.exp ((r (xs j) - M) / lam)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (if r (xs j) = M then (1 : ℝ) else 0)) := by
    intro j
    by_cases hj : r (xs j) = M
    · simp only [hj, sub_self, zero_div, Real.exp_zero, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hj, ↓reduceIte]
      have hle : r (xs j) ≤ M := by
        simpa [M, bonSample_def] using le_reward_bonArgmaxIndex r hn xs j
      have hd : 0 < M - r (xs j) := sub_pos.mpr (lt_of_le_of_ne hle hj)
      have hinv : Tendsto (fun lam : ℝ ↦ (M - r (xs j)) * lam⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop hd
      have hneg : Tendsto (fun lam : ℝ ↦ (r (xs j) - M) / lam)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
        refine (tendsto_neg_atTop_atBot.comp hinv).congr fun lam ↦ ?_
        dsimp only [Function.comp_apply]
        ring
      exact Real.tendsto_exp_atBot.comp hneg
  have hsum : Tendsto (fun lam : ℝ ↦ ∑ j : Fin n, Real.exp ((r (xs j) - M) / lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (k : ℝ)) := by
    have h1 : Tendsto (fun lam : ℝ ↦ ∑ j : Fin n, Real.exp ((r (xs j) - M) / lam))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ j : Fin n, if r (xs j) = M then (1 : ℝ) else 0)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
    have hcard : (∑ j : Fin n, if r (xs j) = M then (1 : ℝ) else 0) = (k : ℝ) := by
      simp [k]
    rwa [hcard] at h1
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨bonArgmaxIndex r hn xs, by
    simp [M, bonSample_def]⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  simp_rw [hrew]
  have hlim_eq : (if r (xs i) = M then (1 : ℝ) else 0) / (k : ℝ) =
      if r (xs i) = M then (1 : ℝ) / k else 0 := by
    split_ifs <;> simp
  rw [← hlim_eq]
  exact (hterm i).div hsum hk_ne

/-- Low-temperature limit (`λ → 0⁺`) of expected reward: for fixed `0 < n`, the Soft Best-of-`n`
expected reward converges to the Best-of-`n` expected reward as `λ → 0⁺`. -/
theorem tendsto_integral_reward_softBonMeasure_nhdsWithin_zero {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun lam : ℝ ↦ ∫ x, r x ∂(softBonMeasure P r n lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, r x ∂(bonMeasure P r n))) := by
  let _ : Fintype X := Fintype.ofFinite X
  simp_rw [integral_softBonMeasure_eq P r hn _ r]
  rw [integral_bonMeasure_eq P r hn r]
  refine tendsto_finsetSum Finset.univ fun xs _ ↦ ?_
  refine Tendsto.const_mul _ ?_
  classical
  set M := r (bonSample r hn xs)
  set S := Finset.univ.filter fun j : Fin n ↦ r (xs j) = M
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨bonArgmaxIndex r hn xs, by
    simp [S, M, bonSample_def]⟩
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  have hlim_sum :
      ∑ i : Fin n, (if r (xs i) = M then (1 : ℝ) / S.card else 0) * r (xs i) = M := by
    have hpt : ∀ i : Fin n,
        (if r (xs i) = M then (1 : ℝ) / S.card else 0) * r (xs i) =
          if i ∈ S then ((1 : ℝ) / S.card) * M else 0 := by
      intro i
      by_cases hi : r (xs i) = M
      · simp [S, hi]
      · simp [S, hi]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hS_ne]
  rw [← hlim_sum]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  exact (tendsto_softBonWeight_nhdsWithin_zero r hn xs i).mul_const (r (xs i))

/-- Low-temperature limit (`λ → 0⁺`) of singleton probabilities: for any finite probability space
`(X, P)`, reward `r : X → ℝ`, and `0 < n`, `(softBonMeasure P r n lam).real {x}` converges to
`(bonMeasure P r n).real {x}` for every `x : X`. -/
theorem tendsto_softBonMeasure_real_singleton_nhdsWithin_zero {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (x : X) :
    Tendsto (fun lam : ℝ ↦ (softBonMeasure P r n lam).real {x})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((bonMeasure P r n).real {x})) := by
  let _ : Fintype X := Fintype.ofFinite X
  classical
  let M : (Fin n → X) → ℝ := fun xs ↦ r (bonSample r hn xs)
  let S : (Fin n → X) → Finset (Fin n) := fun xs ↦
    Finset.univ.filter fun j : Fin n ↦ r (xs j) = M xs
  let limSum : ℝ := ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
    ∑ i : Fin n, ({x} : Set X).indicator
      (fun _ ↦ if r (xs i) = M xs then (1 : ℝ) / (S xs).card else 0) (xs i)
  have htend : Tendsto (fun lam : ℝ ↦ (softBonMeasure P r n lam).real {x})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds limSum) := by
    simp_rw [softBonMeasure_real_singleton P r hn _ x]
    refine tendsto_finsetSum Finset.univ fun xs _ ↦ ?_
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    by_cases hxi : xs i = x
    · subst hxi
      simpa [M, S] using tendsto_softBonWeight_nhdsWithin_zero r hn xs i
    · simp [hxi]
  have hbon_eq : (bonMeasure P r n).real {x} =
      ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
        ({x} : Set X).indicator (fun _ ↦ (1 : ℝ)) (bonSample r hn xs) := by
    have _ := isProbabilityMeasure_bonMeasure P r hn
    have h1 : (bonMeasure P r n).real {x} =
        ∫ y, ({x} : Set X).indicator (fun _ ↦ (1 : ℝ)) y ∂(bonMeasure P r n) := by
      rw [integral_eq_sum_measureReal]
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (by simp)]
      simp
    rw [h1, integral_bonMeasure_eq P r hn]
  have hswap : ∀ i : Fin n,
      ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
        ({x} : Set X).indicator
          (fun _ ↦ if r (xs i) = M xs then (1 : ℝ) / (S xs).card else 0) (xs i) =
      ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
        if r (xs i) = M xs then
          ({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / (S xs).card) (bonSample r hn xs)
        else 0 := by
    intro i
    let τ : (Fin n → X) → (Fin n → X) := fun xs ↦
      if r (xs i) = M xs then fun k ↦ xs (Equiv.swap i (bonArgmaxIndex r hn xs) k) else xs
    have hτ_r : ∀ (xs : Fin n → X) (h : r (xs i) = M xs) (k : Fin n),
        r (τ xs k) = r (xs k) := by
      intro xs h k
      simp only [τ, h, ↓reduceIte]
      by_cases hki : k = i
      · subst hki; simpa [M, bonSample_def] using h.symm
      · by_cases hkj : k = bonArgmaxIndex r hn xs
        · subst hkj; simpa [M, bonSample_def] using h
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hτ_idx : ∀ (xs : Fin n → X) (h : r (xs i) = M xs),
        bonArgmaxIndex r hn (τ xs) = bonArgmaxIndex r hn xs :=
      fun xs h ↦ bonArgmaxIndex_congr r hn (hτ_r xs h)
    have hτ_M : ∀ (xs : Fin n → X) (h : r (xs i) = M xs), M (τ xs) = M xs := by
      intro xs h
      simp only [M, bonSample_def, hτ_idx xs h]
      exact hτ_r xs h (bonArgmaxIndex r hn xs)
    have hτ_S : ∀ (xs : Fin n → X) (h : r (xs i) = M xs), S (τ xs) = S xs := by
      intro xs h
      ext j
      simp [S, hτ_r xs h j, hτ_M xs h]
    have hτ_inv : Function.Involutive τ := by
      intro xs
      by_cases h : r (xs i) = M xs
      · have h' : r (τ xs i) = M (τ xs) := by rw [hτ_r xs h i, hτ_M xs h]; exact h
        ext k
        have h1 : τ (τ xs) k = (τ xs) (Equiv.swap i (bonArgmaxIndex r hn (τ xs)) k) := by
          simp [τ, h']
        rw [h1, hτ_idx xs h]
        simp [τ, h]
      · simp [τ, h]
    have hsum_τ :
        ∑ xs : Fin n → X, (∏ k : Fin n, P.real {τ xs k}) *
          ({x} : Set X).indicator
            (fun _ ↦ if r (τ xs i) = M (τ xs) then (1 : ℝ) / (S (τ xs)).card else 0) (τ xs i) =
        ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
          ({x} : Set X).indicator
            (fun _ ↦ if r (xs i) = M xs then (1 : ℝ) / (S xs).card else 0) (xs i) :=
      Fintype.sum_equiv (hτ_inv.toPerm τ) _ _ fun _ ↦ rfl
    rw [← hsum_τ]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    by_cases h : r (xs i) = M xs
    · have hprod : ∏ k : Fin n, P.real {τ xs k} = ∏ k : Fin n, P.real {xs k} := by
        simp only [τ, h, ↓reduceIte]
        exact Fintype.prod_equiv (Equiv.swap i (bonArgmaxIndex r hn xs)) _ _ fun _ ↦ rfl
      have hτ_i : τ xs i = bonSample r hn xs := by simp [τ, h, bonSample_def]
      have hM_self : r (bonSample r hn xs) = M xs := rfl
      rw [hprod, hτ_S xs h, hτ_i, hτ_M xs h]
      simp only [hM_self, h, ↓reduceIte]
    · have hτ_eq : τ xs = xs := by simp [τ, h]
      rw [hτ_eq]
      simp [h]
  have hlim_eq : limSum = (bonMeasure P r n).real {x} := by
    dsimp only [limSum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    rw [hbon_eq]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hS_pos : 0 < (S xs).card := Finset.card_pos.mpr ⟨bonArgmaxIndex r hn xs, by
      simp [S, M, bonSample_def]⟩
    have hS_ne : ((S xs).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
    have hpt : ∀ i : Fin n,
        (if r (xs i) = M xs then
          ({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / (S xs).card) (bonSample r hn xs)
        else 0) =
          if i ∈ S xs then
            ({x} : Set X).indicator (fun _ ↦ (1 : ℝ) / (S xs).card) (bonSample r hn xs)
          else 0 := fun i ↦ by
      simp [S]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    by_cases hbx : bonSample r hn xs = x
    · subst hbx
      rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_mem (Set.mem_singleton _)]
      field_simp [hS_ne]
    · simp [hbx]
  rwa [hlim_eq] at htend

/-- As `n → ∞` for fixed `0 < lam`, `klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)`
converges to `0` in `ℝ≥0∞`. -/
theorem tendsto_klDiv_tiltedDist_softBonMeasure_atTop_ennreal {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ klDiv (tiltedDist P r lam) (softBonMeasure P r n lam))
      Filter.atTop (nhds 0) := by
  let _ : Fintype X := Fintype.ofFinite X
  have h_ofReal : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal)
      Filter.atTop (nhds 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_klDiv_tiltedDist_softBonMeasure_atTop P r hlam)
    rwa [ENNReal.ofReal_zero] at h
  refine h_ofReal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfin : klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≠ ⊤ := by
    rw [klDiv_tiltedDist_softBonMeasure_eq P r hn lam]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.ofReal_toReal hfin

private lemma tendsto_probTvDist_of_tendsto_real_singleton {X ι : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {L : Filter ι}
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] (ν : Measure X) [IsFiniteMeasure ν]
    (h : ∀ x : X, Tendsto (fun i ↦ (μ i).real {x}) L (nhds (ν.real {x}))) :
    Tendsto (fun i ↦ probTvDist (μ i) ν) L (nhds 0) := by
  let _ : Fintype X := Fintype.ofFinite X
  simp_rw [probTvDist_eq_half_sum_abs]
  have hsum : Tendsto (fun i ↦ ∑ x : X, |(μ i).real {x} - ν.real {x}|) L (nhds 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun x (_ : x ∈ Finset.univ) ↦ by
      have hsub := (h x).sub_const (ν.real {x})
      rw [sub_self] at hsub
      have habs := continuous_abs.continuousAt.tendsto.comp hsub
      rwa [abs_zero] at habs
    rw [Finset.sum_const_zero] at h1
    exact h1
  have hmul := hsum.const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hmul
  exact hmul

/-- High-temperature total-variation limit (`λ → ∞`): for fixed `0 < n`,
`probTvDist (softBonMeasure P r n lam) P` converges to `0`. -/
theorem tendsto_probTvDist_softBonMeasure_base_lam_atTop {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun lam : ℝ ↦ probTvDist (softBonMeasure P r n lam) P)
      Filter.atTop (nhds 0) := by
  have _ : ∀ lam : ℝ, IsProbabilityMeasure (softBonMeasure P r n lam) :=
    fun lam ↦ isProbabilityMeasure_softBonMeasure P r hn lam
  exact tendsto_probTvDist_of_tendsto_real_singleton (fun lam ↦ softBonMeasure P r n lam) P
    (fun x ↦ tendsto_softBonMeasure_real_singleton_lam_atTop P r hn x)

/-- Low-temperature total-variation limit (`λ → 0⁺`): for fixed `0 < n`,
`probTvDist (softBonMeasure P r n lam) (bonMeasure P r n)` converges to `0`. -/
theorem tendsto_probTvDist_softBonMeasure_bonMeasure_nhdsWithin_zero {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun lam : ℝ ↦ probTvDist (softBonMeasure P r n lam) (bonMeasure P r n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have _ : ∀ lam : ℝ, IsProbabilityMeasure (softBonMeasure P r n lam) :=
    fun lam ↦ isProbabilityMeasure_softBonMeasure P r hn lam
  have _ : IsProbabilityMeasure (bonMeasure P r n) := isProbabilityMeasure_bonMeasure P r hn
  exact tendsto_probTvDist_of_tendsto_real_singleton (fun lam ↦ softBonMeasure P r n lam)
    (bonMeasure P r n) (fun x ↦ tendsto_softBonMeasure_real_singleton_nhdsWithin_zero P r hn x)

end LimitingRegimes

section RelativeSubGaussianCorollary

/-- Relative `O(n⁻¹/²)` Donsker–Varadhan sub-Gaussian reward-gap bound without assuming `0 ≤ r ≤ 1`
(`appendix.tex:389-411`), obtained from `donsker_varadhan_reward_gap_unbounded_le` when
`0 < ∫ x, r x / lam ∂tiltedDist P r lam`. -/
theorem donsker_varadhan_rel_reward_gap_unbounded_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) {c : ℝ≥0}
    (hsg : HasSubgaussianMGF
      (fun x ↦ r x / lam - ∫ y, r y / lam ∂softBonMeasure P r n lam) c
      (softBonMeasure P r n lam))
    (hpos : 0 < ∫ x, r x / lam ∂tiltedDist P r lam) :
    ((∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam)) /
        (∫ x, r x / lam ∂tiltedDist P r lam) ≤
      Real.sqrt (2 * (c : ℝ) * Real.log (1 + (1 / (n : ℝ)) *
        (variance (fun x ↦ Real.exp (r x / lam)) P / (∫ x, Real.exp (r x / lam) ∂P) ^ 2))) /
        (∫ x, r x / lam ∂tiltedDist P r lam) :=
  div_le_div_of_nonneg_right (donsker_varadhan_reward_gap_unbounded_le P r hn hlam hsg) hpos.le

/-- Relative `O(n⁻¹/²)` Donsker–Varadhan sub-Gaussian reward-gap bound for bounded rewards
`0 ≤ r ≤ 1` (`appendix.tex:389-411`), obtained from `donsker_varadhan_reward_gap_bounded_le` when
`0 < ∫ x, r x / lam ∂tiltedDist P r lam`. -/
theorem donsker_varadhan_rel_reward_gap_bounded_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hsg : HasSubgaussianMGF
      (fun x ↦ r x / lam - ∫ y, r y / lam ∂softBonMeasure P r n lam)
      (Real.toNNReal (σ ^ 2)) (softBonMeasure P r n lam))
    (hpos : 0 < ∫ x, r x / lam ∂tiltedDist P r lam) :
    ((∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam)) /
        (∫ x, r x / lam ∂tiltedDist P r lam) ≤
      σ * Real.sqrt (2 / (n : ℝ)) * Real.sinh (1 / (2 * lam)) /
        (∫ x, r x / lam ∂tiltedDist P r lam) :=
  div_le_div_of_nonneg_right
    (donsker_varadhan_reward_gap_bounded_le P r hr hn hlam hσ hsg) hpos.le

end RelativeSubGaussianCorollary

end Papers.arxiv_2505_03156
