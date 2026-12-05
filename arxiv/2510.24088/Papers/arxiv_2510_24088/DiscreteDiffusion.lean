module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moongyu Jeon, Sangwoo Shin, Dongjae Jeon,
   Albert No, "Information-Theoretic Discrete Diffusion", arXiv:2510.24088 (v1),
   https://arxiv.org/abs/2510.24088v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Diffusion CTMCs and Denoising Score Entropy Optimality

This module formalizes the finite-state continuous-time Markov chain (CTMC) forward and reverse
rate generators, denoising score entropy (DSE) loss, and true-score variational optimality
(Section 2.1 of *Information-Theoretic Discrete Diffusion*, `arXiv:2510.24088v1`).

## Main declarations

* `Papers.arxiv_2510_24088.klDiv_pmf_toReal`,
  `Papers.arxiv_2510_24088.mutualInfo_jointPMF_toReal`: finite-state KL divergence and mutual
  information formulas on `PMF`.
* `Papers.arxiv_2510_24088.IsCTMCGenerator`: column-sum-zero CTMC transition rate family defined
  via `Matrix.IsMarkovGenerator` on `(Matrix.of (Q t))ᵀ`.
* `Papers.arxiv_2510_24088.pMarg`, `Papers.arxiv_2510_24088.jointDist`,
  `Papers.arxiv_2510_24088.reverseRateMatrix`,
  `Papers.arxiv_2510_24088.hasDerivAt_pMarg_reverse`: forward marginal distribution $p_t$, joint
  distribution of $(x_0, x_t)$, reverse CTMC generator $\overline{Q}_t$, and time-reversed
  Kolmogorov ODE.
* `Papers.arxiv_2510_24088.klPotential`, `Papers.arxiv_2510_24088.pointwiseDSE`,
  `Papers.arxiv_2510_24088.optimalScore`, `Papers.arxiv_2510_24088.totalDSE`,
  `Papers.arxiv_2510_24088.pointwiseMDSE`, `Papers.arxiv_2510_24088.marginalMDSE`:
  pointwise DSE loss $\ell_{\mathrm{DSE}}$, optimal score $s_t^\star(x)_y = p_t(y)/p_t(x)$,
  time-integrated DSE loss $\mathcal{L}_{\mathrm{DSE}}^T$, and pointwise/marginal MDSE.
* `Papers.arxiv_2510_24088.pointwiseDSE_nonneg`,
  `Papers.arxiv_2510_24088.expectedDSE_optimalScore_le`,
  `Papers.arxiv_2510_24088.expectedDSE_eq_marginalMDSE_iff`: non-negativity of DSE and exact
  variational minimization by $s_t^\star$.

## Source correspondence

* Section 2.1 (`subsec:discrete diffusion models`), `eq:forward CTMC`, `eq:reverse CTMC`,
  `eq:pointwise DSE loss`, and `eq:DSE optimality` in `main.tex`.

## Formalization Notes

* None.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2510_24088

section FiniteInformationHelpers

/-- Finite-sum formula for `(klDiv p.toMeasure q.toMeasure).toReal` on a finite space when `q`
dominates `p` (`(q x).toReal = 0 → (p x).toReal = 0`). -/
theorem klDiv_pmf_toReal {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) (hpq : ∀ x : X, (q x).toReal = 0 → (p x).toReal = 0) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ x : X, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  have hreal_p : ∀ x : X, p.toMeasure.real {x} = (p x).toReal := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
  have hreal_q : ∀ x : X, q.toMeasure.real {x} = (q x).toReal := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]
  have hsupp : p.support ⊆ q.support := fun x hx ↦ by
    rw [PMF.mem_support_iff] at hx ⊢
    intro hqx
    have hpx0 := hpq x (by simp [hqx])
    exact hx (((ENNReal.toReal_eq_zero_iff (p x)).mp hpx0).resolve_right (p.apply_ne_top x))
  have hac : p.toMeasure ≪ q.toMeasure :=
    Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ by
      rw [PMF.toMeasure_apply_eq_zero_iff _ hs]
      have hdisj_q : Disjoint q.support s := (PMF.toMeasure_apply_eq_zero_iff q hs).mp hqs
      exact hdisj_q.mono_left hsupp
  have huniv : p.toMeasure Set.univ = q.toMeasure Set.univ := by simp
  rw [toReal_klDiv_of_measure_eq hac huniv, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, hreal_p x]
  by_cases hqx : (q x).toReal = 0
  · simp [hpq x hqx]
  · have hq_ne : q.toMeasure {x} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]
      intro h0
      exact hqx (by simp [h0])
    rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure x hq_ne
      (measure_ne_top q.toMeasure {x}), hreal_p x, hreal_q x]

/-- Joint probability mass function of `(X₀, X)` built from prior `p₀` and conditional kernel
`pCond`. -/
noncomputable def jointPMF {X Y : Type*} (p₀ : PMF X) (pCond : X → PMF Y) : PMF (X × Y) :=
  p₀.bind (fun x ↦ (pCond x).map (fun y ↦ (x, y)))

@[simp]
theorem jointPMF_apply {X Y : Type*} [Finite X] [Finite Y]
    (p₀ : PMF X) (pCond : X → PMF Y) (x : X) (y : Y) :
    (jointPMF p₀ pCond (x, y)).toReal = (p₀ x).toReal * (pCond x y).toReal := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  rw [jointPMF, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ a : X, p₀ a * ((pCond a).map (fun b ↦ (a, b))) (x, y) =
      if a = x then p₀ x * pCond x y else 0 := fun a ↦ by
    by_cases ha : a = x
    · subst ha
      simp only [↓reduceIte, PMF.map_apply, tsum_fintype]
      congr 1
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby
        simp [hby.symm]
      · simp
    · simp only [ha, ↓reduceIte, PMF.map_apply]
      have hzero : ∀ b : Y, (@ite ℝ≥0∞ ((x, y) = (a, b))
          (Classical.propDecidable ((x, y) = (a, b))) (pCond a b) 0) = 0 := fun b ↦
        @ite_eq_right_iff ℝ≥0∞ _ (Classical.propDecidable _) (pCond a b) 0 |>.mpr
          fun h ↦ False.elim (ha (congrArg Prod.fst h).symm)
      simp only [hzero, tsum_zero, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp [ENNReal.toReal_mul]

private lemma jointPMF_eval_ennreal {X Y : Type*} [Finite X] [Finite Y]
    (p₀ : PMF X) (pCond : X → PMF Y) (x : X) (y : Y) :
    jointPMF p₀ pCond (x, y) = p₀ x * pCond x y := by
  have h1 := jointPMF_apply p₀ pCond x y
  rw [← ENNReal.toReal_mul] at h1
  exact (ENNReal.toReal_eq_toReal_iff' ((jointPMF p₀ pCond).apply_ne_top _)
    (ENNReal.mul_ne_top (p₀.apply_ne_top x) ((pCond x).apply_ne_top y))).mp h1

/-- First marginal measure of `jointPMF p₀ pCond` equals `p₀.toMeasure`. -/
theorem jointPMF_toMeasure_fst {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (p₀ : PMF X) (pCond : X → PMF Y) :
    (jointPMF p₀ pCond).toMeasure.fst = p₀.toMeasure := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  have hmap : (jointPMF p₀ pCond).map Prod.fst = p₀ := by
    ext x
    rw [PMF.map_fst_apply, tsum_fintype]
    simp_rw [jointPMF_eval_ennreal p₀ pCond x, ← Finset.mul_sum]
    have hts : ∑ y : Y, pCond x y = 1 := by
      simpa [tsum_fintype] using (pCond x).tsum_coe
    rw [hts, mul_one]
  rw [Measure.fst, PMF.toMeasure_map (f := Prod.fst) (jointPMF p₀ pCond) measurable_fst, hmap]

/-- Second marginal measure of `jointPMF p₀ pCond` equals `(p₀.bind pCond).toMeasure`. -/
theorem jointPMF_toMeasure_snd {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (p₀ : PMF X) (pCond : X → PMF Y) :
    (jointPMF p₀ pCond).toMeasure.snd = (p₀.bind pCond).toMeasure := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  have hmap : (jointPMF p₀ pCond).map Prod.snd = p₀.bind pCond := by
    ext y
    rw [PMF.map_snd_apply, tsum_fintype, PMF.bind_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ jointPMF_eval_ennreal p₀ pCond x y
  rw [Measure.snd, PMF.toMeasure_map (f := Prod.snd) (jointPMF p₀ pCond) measurable_snd, hmap]

private lemma pmf_prod_toMeasure {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (q : PMF Y) :
    p.toMeasure.prod q.toMeasure =
      (p.bind (fun x ↦ q.map (fun y ↦ (x, y)))).toMeasure := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let pq : PMF (X × Y) := jointPMF p (fun _ ↦ q)
  have hmem : ∀ s : Set (X × Y), MeasurableSet s →
      (p.toMeasure.prod q.toMeasure) s = pq.toMeasure s := by
    intro s _
    have hs_eq : s = ⋃ z ∈ (Finset.univ.filter (· ∈ s) : Finset (X × Y)), ({z} : Set (X × Y)) := by
      ext z
      simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∈ s)) : Set (X × Y))
        (fun z : X × Y ↦ ({z} : Set (X × Y))) := by
      intro a _ b _ hab
      simp [hab]
    rw [hs_eq]
    rw [measure_biUnion_finset hdisj (fun z _ ↦ measurableSet_singleton z),
      measure_biUnion_finset hdisj (fun z _ ↦ measurableSet_singleton z)]
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton p x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton q y (measurableSet_singleton y),
      Set.singleton_prod_singleton,
      PMF.toMeasure_apply_singleton pq (x, y) (measurableSet_singleton (x, y))]
    exact (jointPMF_eval_ennreal p (fun _ ↦ q) x y).symm
  exact Measure.ext hmem

/-- On finite types, the mutual information of `jointPMF p₀ pCond` equals the `p₀`-weighted
expectation of the pointwise KL divergences `klDiv (pCond x) (p₀.bind pCond)`. -/
theorem mutualInfo_jointPMF_toReal {X Y : Type*} [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p₀ : PMF X) (pCond : X → PMF Y) :
    (mutualInfo (jointPMF p₀ pCond).toMeasure).toReal =
      ∑ x : X, (p₀ x).toReal *
        (klDiv (pCond x).toMeasure (p₀.bind pCond).toMeasure).toReal := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  let ρ := (jointPMF p₀ pCond).toMeasure
  let μ := p₀.toMeasure
  let ν := (p₀.bind pCond).toMeasure
  have hfst : ρ.fst = μ := jointPMF_toMeasure_fst p₀ pCond
  have hsnd : ρ.snd = ν := jointPMF_toMeasure_snd p₀ pCond
  let prodPMF : PMF (X × Y) := jointPMF p₀ (fun _ ↦ p₀.bind pCond)
  have hprod : μ.prod ν = prodPMF.toMeasure := pmf_prod_toMeasure p₀ (p₀.bind pCond)
  have hbind_sum : ∀ y : Y, (p₀.bind pCond y).toReal =
      ∑ a : X, (p₀ a).toReal * (pCond a y).toReal := fun y ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (p₀.apply_ne_top a) ((pCond a).apply_ne_top y)]
    refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  have hdom_prod : ∀ q : X × Y,
      (prodPMF q).toReal = 0 → (jointPMF p₀ pCond q).toReal = 0 := by
    rintro ⟨x, y⟩ hq
    simp only [prodPMF, jointPMF_apply] at hq ⊢
    rcases mul_eq_zero.mp hq with hx | hy
    · simp [hx]
    · have hsum0 : ∑ a : X, (p₀ a).toReal * (pCond a y).toReal = 0 := (hbind_sum y) ▸ hy
      exact Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) |>.mp
        hsum0 x (Finset.mem_univ x)
  rw [mutualInfo_def, hfst, hsnd, hprod, klDiv_pmf_toReal (jointPMF p₀ pCond) prodPMF hdom_prod]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx0 : (p₀ x).toReal = 0
  · simp [hx0]
  · have hdom_x : ∀ y : Y, ((p₀.bind pCond y).toReal) = 0 → (pCond x y).toReal = 0 := by
      intro y hy
      have hsum0 : ∑ a : X, (p₀ a).toReal * (pCond a y).toReal = 0 := (hbind_sum y) ▸ hy
      have hprod0 := Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) |>.mp
        hsum0 x (Finset.mem_univ x)
      exact (mul_eq_zero.mp hprod0).resolve_left hx0
    rw [klDiv_pmf_toReal (pCond x) (p₀.bind pCond) hdom_x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [prodPMF, jointPMF_apply]
    rw [mul_div_mul_left _ _ hx0, mul_assoc]

/-- Every `PMF X` on a finite type assigns strictly positive probability to at least one state. -/
theorem exists_pmf_toReal_pos {X : Type*} [Finite X] (p : PMF X) :
    ∃ x : X, 0 < (p x).toReal := by
  have : Fintype X := Fintype.ofFinite X
  by_contra! hle
  have hzero : ∀ x : X, p x = 0 := fun x ↦ by
    have h0 : (p x).toReal = 0 := le_antisymm (hle x) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff (p x)).mp h0).resolve_right (p.apply_ne_top x)
  have hsum : ∑' x : X, p x = 0 := by simp [hzero]
  exact one_ne_zero (p.tsum_coe.symm.trans hsum)

end FiniteInformationHelpers

section CTMCAndDSE

/-- Time-dependent column-sum-zero CTMC transition rate family on a finite state space `X`, defined
via `Matrix.IsMarkovGenerator` on the transpose `(Matrix.of (Q t))ᵀ` (matching the column-vector
Kolmogorov convention `dp_t/dt = Q_t p_t`). -/
def IsCTMCGenerator {X : Type*} [Fintype X] (Q : ℝ → X → X → ℝ) : Prop :=
  ∀ t, (Matrix.of (Q t))ᵀ.IsMarkovGenerator

theorem isCTMCGenerator_def {X : Type*} [Fintype X] (Q : ℝ → X → X → ℝ) :
    IsCTMCGenerator Q ↔ ∀ t, (Matrix.of (Q t))ᵀ.IsMarkovGenerator :=
  Iff.rfl

@[simp]
theorem isCTMCGenerator_iff {X : Type*} [Fintype X] {Q : ℝ → X → X → ℝ} :
    IsCTMCGenerator Q ↔ (∀ t x y, x ≠ y → 0 ≤ Q t x y) ∧ (∀ t y, ∑ x : X, Q t x y = 0) := by
  unfold IsCTMCGenerator
  simp only [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff, Matrix.transpose_apply,
    Matrix.of_apply, forall_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t x y hxy ↦ h1 t y x hxy.symm, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun t y x hyx ↦ h1 t x y hyx.symm, h2⟩⟩

/-- Diagonal entry of a CTMC transition rate matrix equals minus the sum of off-diagonal entries in
the same column. -/
theorem isCTMCGenerator_diag {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (t : ℝ) (y : X) :
    Q t y y = - ∑ x ∈ Finset.univ.erase y, Q t x y := by
  have hsum := (isCTMCGenerator_iff.mp hQ).2 t y
  rw [← Finset.add_sum_erase Finset.univ (fun x ↦ Q t x y) (Finset.mem_univ y)] at hsum
  linarith

/-- Marginal state distribution `p_t` at time `t` generated by evolving prior `p₀` through the
forward conditional kernel `pCond`. -/
noncomputable def pMarg {X : Type*} (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) : PMF X :=
  p₀.bind (fun x₀ ↦ pCond x₀ t)

theorem pMarg_def {X : Type*} (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) :
    pMarg p₀ pCond t = p₀.bind (fun x₀ ↦ pCond x₀ t) := by
  unfold pMarg
  rfl

@[simp]
theorem pMarg_apply {X : Type*} [Fintype X] (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) (x : X) :
    (pMarg p₀ pCond t x).toReal = ∑ x₀ : X, (p₀ x₀).toReal * (pCond x₀ t x).toReal := by
  rw [pMarg, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x₀ _ ↦
      ENNReal.mul_ne_top (p₀.apply_ne_top x₀) ((pCond x₀ t).apply_ne_top x)]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ENNReal.toReal_mul

/-- At `t = 0`, if each conditional kernel is `PMF.pure`, the marginal equals `p₀`. -/
theorem pMarg_zero {X : Type*} (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (h0 : ∀ x₀, pCond x₀ 0 = PMF.pure x₀) :
    pMarg p₀ pCond 0 = p₀ := by
  simp [pMarg, h0]

/-- Strict positivity of `p₀(x₀)` and `p_{t|0}(x | x₀)` implies strict positivity of `p_t(x)`. -/
theorem pMarg_pos_of_pos {X : Type*} [Finite X] (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (t : ℝ) {x₀ x : X} (hp₀ : 0 < (p₀ x₀).toReal) (hpcond : 0 < (pCond x₀ t x).toReal) :
    0 < (pMarg p₀ pCond t x).toReal := by
  have : Fintype X := Fintype.ofFinite X
  rw [pMarg_apply]
  refine lt_of_lt_of_le (mul_pos hp₀ hpcond) ?_
  refine Finset.single_le_sum (f := fun y₀ ↦ (p₀ y₀).toReal * (pCond y₀ t x).toReal) ?_
    (Finset.mem_univ x₀)
  intro y₀ _
  exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- If `p_{t|0}(x | x₀') > 0` for every `x₀'` in the support of `p₀`, then `p_t(x) > 0` for every
state `x : X`. -/
theorem pMarg_pos_of_cond_pos {X : Type*} [Finite X] (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (t : ℝ) (hpos : ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal) (x : X) :
    0 < (pMarg p₀ pCond t x).toReal := by
  obtain ⟨x₀', hx₀'⟩ := exists_pmf_toReal_pos p₀
  exact pMarg_pos_of_pos p₀ pCond t hx₀' (hpos x₀' x hx₀')

/-- Pointwise domination `(p₀ x₀).toReal * (pCond x₀ t x).toReal ≤ (pMarg p₀ pCond t x).toReal`. -/
theorem mul_pCond_le_pMarg {X : Type*} [Finite X] (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (t : ℝ) (x₀ x : X) :
    (p₀ x₀).toReal * (pCond x₀ t x).toReal ≤ (pMarg p₀ pCond t x).toReal := by
  have : Fintype X := Fintype.ofFinite X
  rw [pMarg_apply]
  exact Finset.single_le_sum (f := fun y₀ ↦ (p₀ y₀).toReal * (pCond y₀ t x).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x₀)

/-- If each conditional trajectory `t ↦ p_{t|0}(x | x₀)` solves the Kolmogorov forward ODE with
generator `Q`, then the marginal `t ↦ p_t(x)` solves the same forward ODE. -/
theorem hasDerivAt_pMarg_of_forward {X : Type*} [Fintype X]
    (Q : ℝ → X → X → ℝ) (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) (x : X)
    (hderiv : ∀ x₀ : X, HasDerivAt (fun τ ↦ (pCond x₀ τ x).toReal)
      (∑ y : X, Q t x y * (pCond x₀ t y).toReal) t) :
    HasDerivAt (fun τ ↦ (pMarg p₀ pCond τ x).toReal)
      (∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal) t := by
  have hfun : (fun τ ↦ (pMarg p₀ pCond τ x).toReal) =
      fun τ ↦ ∑ x₀ : X, (p₀ x₀).toReal * (pCond x₀ τ x).toReal := by
    ext τ
    exact pMarg_apply p₀ pCond τ x
  rw [hfun]
  have hsum_deriv : HasDerivAt (fun τ ↦ ∑ x₀ : X, (p₀ x₀).toReal * (pCond x₀ τ x).toReal)
      (∑ x₀ : X, (p₀ x₀).toReal * ∑ y : X, Q t x y * (pCond x₀ t y).toReal) t :=
    HasDerivAt.fun_sum fun x₀ _ ↦ (hderiv x₀).const_mul (p₀ x₀).toReal
  have hswap : (∑ x₀ : X, (p₀ x₀).toReal * ∑ y : X, Q t x y * (pCond x₀ t y).toReal) =
      ∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pMarg_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    ring
  exact hswap ▸ hsum_deriv

/-- Joint distribution of `(x₀, x_t)` at time `t`. -/
noncomputable def jointDist {X : Type*} (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) :
    PMF (X × X) :=
  jointPMF p₀ (fun x₀ ↦ pCond x₀ t)

theorem jointDist_def {X : Type*} (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) :
    jointDist p₀ pCond t = jointPMF p₀ (fun x₀ ↦ pCond x₀ t) := by
  unfold jointDist
  rfl

/-- Reverse CTMC rate matrix `Q̄_t` constructed from forward generator `Q` and marginal `pMarg`. -/
noncomputable def reverseRateMatrix {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (pMarg : ℝ → PMF X) (t : ℝ) (y x : X) : ℝ :=
  if x ≠ y then ((pMarg t y).toReal / (pMarg t x).toReal) * Q t x y
  else - ∑ z ∈ Finset.univ.erase x, ((pMarg t z).toReal / (pMarg t x).toReal) * Q t x z

/-- Every column of `reverseRateMatrix` sums to zero. -/
theorem reverseRateMatrix_col_sum {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (pMarg : ℝ → PMF X) (t : ℝ) (x : X) :
    ∑ y : X, reverseRateMatrix Q pMarg t y x = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun y ↦ reverseRateMatrix Q pMarg t y x)
    (Finset.mem_univ x)]
  have hdiag : reverseRateMatrix Q pMarg t x x =
      - ∑ z ∈ Finset.univ.erase x, ((pMarg t z).toReal / (pMarg t x).toReal) * Q t x z := by
    simp [reverseRateMatrix]
  have hoff : ∑ y ∈ Finset.univ.erase x, reverseRateMatrix Q pMarg t y x =
      ∑ z ∈ Finset.univ.erase x, ((pMarg t z).toReal / (pMarg t x).toReal) * Q t x z := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    simp [reverseRateMatrix, hne]
  rw [hdiag, hoff, neg_add_cancel]

/-- When `Q` is a CTMC generator, `reverseRateMatrix Q pMarg` is also a column-sum-zero CTMC
generator (`IsCTMCGenerator`). -/
theorem isCTMCGenerator_reverseRateMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (pMarg : ℝ → PMF X) :
    IsCTMCGenerator (reverseRateMatrix Q pMarg) := by
  rw [isCTMCGenerator_iff]
  refine ⟨fun t y x hyx ↦ ?_, reverseRateMatrix_col_sum Q pMarg⟩
  simp only [reverseRateMatrix, ne_eq, hyx.symm, not_false_eq_true, ↓reduceIte]
  exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ((isCTMCGenerator_iff.mp hQ).1 t x y hyx.symm)

/-- Action of `reverseRateMatrix` on the marginal `p_t` equals minus the forward generator action
`Q_t p_t`, matching the time-reversed Kolmogorov equation. -/
theorem reverseRateMatrix_mul_pMarg {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (pMarg : ℝ → PMF X)
    (t : ℝ) (hp : ∀ x : X, (pMarg t x).toReal ≠ 0) (y : X) :
    ∑ x : X, reverseRateMatrix Q pMarg t y x * (pMarg t x).toReal =
      - ∑ x : X, Q t y x * (pMarg t x).toReal := by
  rw [← Finset.add_sum_erase Finset.univ
      (fun x ↦ reverseRateMatrix Q pMarg t y x * (pMarg t x).toReal) (Finset.mem_univ y),
    ← Finset.add_sum_erase Finset.univ (fun x ↦ Q t y x * (pMarg t x).toReal) (Finset.mem_univ y)]
  have hdiag : reverseRateMatrix Q pMarg t y y * (pMarg t y).toReal =
      - ∑ z ∈ Finset.univ.erase y, Q t y z * (pMarg t z).toReal := by
    simp only [reverseRateMatrix, ne_eq, not_true_eq_false, ↓reduceIte, neg_mul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hpy := hp y
    field_simp
  have hoff : ∑ x ∈ Finset.univ.erase y, reverseRateMatrix Q pMarg t y x * (pMarg t x).toReal =
      - (Q t y y * (pMarg t y).toReal) := by
    have hterm : ∑ x ∈ Finset.univ.erase y, reverseRateMatrix Q pMarg t y x * (pMarg t x).toReal =
        (pMarg t y).toReal * ∑ x ∈ Finset.univ.erase y, Q t x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ y := (Finset.mem_erase.mp hx).1
      simp only [reverseRateMatrix, ne_eq, hne, not_false_eq_true, ↓reduceIte]
      have hpx := hp x
      field_simp
    rw [hterm, isCTMCGenerator_diag hQ t y]
    ring
  rw [hdiag, hoff]
  ring

/-- Time-reversed Kolmogorov ODE (`d p_{T - t} / dt = Q̄_{T - t} p_{T - t}`) for the forward
marginal family `pMarg p₀ pCond`. -/
theorem hasDerivAt_pMarg_reverse {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (T t : ℝ) (hp : ∀ x : X, (pMarg p₀ pCond (T - t) x).toReal ≠ 0) (y : X)
    (hderiv : ∀ x₀ : X, HasDerivAt (fun τ ↦ (pCond x₀ τ y).toReal)
      (∑ x : X, Q (T - t) y x * (pCond x₀ (T - t) x).toReal) (T - t)) :
    HasDerivAt (fun τ ↦ (pMarg p₀ pCond (T - τ) y).toReal)
      (∑ x : X, reverseRateMatrix Q (pMarg p₀ pCond) (T - t) y x *
        (pMarg p₀ pCond (T - t) x).toReal) t := by
  have hfwd := hasDerivAt_pMarg_of_forward Q p₀ pCond (T - t) y hderiv
  have hsub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  have hcomp : HasDerivAt (fun τ ↦ (pMarg p₀ pCond (T - τ) y).toReal)
      ((∑ x : X, Q (T - t) y x * (pMarg p₀ pCond (T - t) x).toReal) * (-1)) t := by
    simpa [Function.comp_def] using hfwd.comp t hsub
  rw [reverseRateMatrix_mul_pMarg hQ (pMarg p₀ pCond) (T - t) hp y]
  convert hcomp using 1
  ring

/-- Bregman scalar potential `K(a) = a (log a - 1)`. -/
noncomputable def klPotential (a : ℝ) : ℝ :=
  a * (Real.log a - 1)

theorem klPotential_def (a : ℝ) : klPotential a = a * (Real.log a - 1) := by
  unfold klPotential
  rfl

/-- Non-negativity of the scalar Bregman divergence `a - b log a + K(b)` for `a > 0`, `b ≥ 0`. -/
theorem bregmanScalar_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ a - b * Real.log a + klPotential b := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp only [klPotential, zero_mul, sub_zero, add_zero]
    exact ha.le
  · have hdiv : 0 < a / b := div_pos ha hbpos
    have hlog := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div ha.ne' hbpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hbpos.le
    have heq : b * (a / b - 1) = a - b := by
      field_simp [hbpos.ne']
    rw [heq] at hmul
    simp only [klPotential]
    linarith

/-- Strict convexity characterization: `a - b log a + K(b) = 0 ↔ a = b` for `a > 0`, `b ≥ 0`. -/
theorem bregmanScalar_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a - b * Real.log a + klPotential b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp only [klPotential, zero_mul, sub_zero, add_zero] at h
      linarith
    · have hdiv : 0 < a / b := div_pos ha hbpos
      have hlog_eq : Real.log (a / b) = a / b - 1 := by
        rw [Real.log_div ha.ne' hbpos.ne']
        simp only [klPotential] at h
        have h1 : b * (Real.log a - Real.log b) = a - b := by linarith
        field_simp [hbpos.ne']
        linarith
      by_contra hne
      have hlt : Real.log (a / b) < a / b - 1 :=
        Real.log_lt_sub_one_of_pos hdiv (fun heq ↦ hne ((div_eq_one_iff_eq hbpos.ne').mp heq))
      exact hlt.ne hlog_eq
  · rintro rfl
    simp [klPotential]
    ring

/-- Pointwise denoising score entropy (DSE) loss `ℓ_DSE(x₀, x, t, s_t)`. -/
noncomputable def pointwiseDSE {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (pCond : X → ℝ → PMF X) (x₀ x : X) (t : ℝ) (s : X → X → ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.erase x, Q t x y *
    (s x y - ((pCond x₀ t y).toReal / (pCond x₀ t x).toReal) * Real.log (s x y) +
      klPotential ((pCond x₀ t y).toReal / (pCond x₀ t x).toReal))

theorem pointwiseDSE_def {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (pCond : X → ℝ → PMF X) (x₀ x : X) (t : ℝ) (s : X → X → ℝ) :
    pointwiseDSE Q pCond x₀ x t s =
      ∑ y ∈ Finset.univ.erase x, Q t x y *
        (s x y - ((pCond x₀ t y).toReal / (pCond x₀ t x).toReal) * Real.log (s x y) +
          klPotential ((pCond x₀ t y).toReal / (pCond x₀ t x).toReal)) := by
  unfold pointwiseDSE
  rfl

/-- Pointwise DSE loss is non-negative for any CTMC generator and positive score function. -/
theorem pointwiseDSE_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (pCond : X → ℝ → PMF X)
    (x₀ x : X) (t : ℝ) {s : X → X → ℝ} (hs : ∀ y, y ≠ x → 0 < s x y) :
    0 ≤ pointwiseDSE Q pCond x₀ x t s := by
  refine Finset.sum_nonneg fun y hy ↦ ?_
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  refine mul_nonneg ((isCTMCGenerator_iff.mp hQ).1 t x y hyx.symm) ?_
  exact bregmanScalar_nonneg (hs y hyx) (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- True marginal ratio score `s_t^⋆(x)_y = p_t(y) / p_t(x)`. -/
noncomputable def optimalScore {X : Type*} (pMarg : ℝ → PMF X) (t : ℝ) (x y : X) : ℝ :=
  (pMarg t y).toReal / (pMarg t x).toReal

theorem optimalScore_def {X : Type*} (pMarg : ℝ → PMF X) (t : ℝ) (x y : X) :
    optimalScore pMarg t x y = (pMarg t y).toReal / (pMarg t x).toReal := by
  unfold optimalScore
  rfl

/-- Time-integrated DSE training objective `ℒ_DSE^T(x₀)`. -/
noncomputable def totalDSE {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (pCond : X → ℝ → PMF X) (s : ℝ → X → X → ℝ) (T : ℝ) (x₀ : X) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t (s t)

theorem totalDSE_def {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (pCond : X → ℝ → PMF X) (s : ℝ → X → X → ℝ) (T : ℝ) (x₀ : X) :
    totalDSE Q pCond s T x₀ =
      ∫ t in (0 : ℝ)..T, ∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t (s t) := by
  unfold totalDSE
  rfl

/-- Pointwise minimum denoising score entropy `mdse(x₀, t)`. -/
noncomputable def pointwiseMDSE {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (p₀ : PMF X) (pCond : X → ℝ → PMF X) (x₀ : X) (t : ℝ) : ℝ :=
  ∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t (optimalScore (pMarg p₀ pCond) t)

theorem pointwiseMDSE_def {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (p₀ : PMF X) (pCond : X → ℝ → PMF X) (x₀ : X) (t : ℝ) :
    pointwiseMDSE Q p₀ pCond x₀ t =
      ∑ x : X, (pCond x₀ t x).toReal *
        pointwiseDSE Q pCond x₀ x t (optimalScore (pMarg p₀ pCond) t) := by
  unfold pointwiseMDSE
  rfl

/-- Marginal minimum denoising score entropy `mdse(t)`. -/
noncomputable def marginalMDSE {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) : ℝ :=
  ∑ x₀ : X, (p₀ x₀).toReal * pointwiseMDSE Q p₀ pCond x₀ t

theorem marginalMDSE_def {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ) :
    marginalMDSE Q p₀ pCond t = ∑ x₀ : X, (p₀ x₀).toReal * pointwiseMDSE Q p₀ pCond x₀ t := by
  unfold marginalMDSE
  rfl

/-- Pointwise MDSE is non-negative when the marginal distribution is strictly positive. -/
theorem pointwiseMDSE_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (x₀ : X) (t : ℝ) (hp : ∀ x : X, 0 < (pMarg p₀ pCond t x).toReal) :
    0 ≤ pointwiseMDSE Q p₀ pCond x₀ t := by
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  exact pointwiseDSE_nonneg hQ pCond x₀ x t fun y _ ↦ div_pos (hp y) (hp x)

/-- Marginal MDSE is non-negative when the marginal distribution is strictly positive. -/
theorem marginalMDSE_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (t : ℝ) (hp : ∀ x : X, 0 < (pMarg p₀ pCond t x).toReal) :
    0 ≤ marginalMDSE Q p₀ pCond t :=
  Finset.sum_nonneg fun x₀ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pointwiseMDSE_nonneg hQ p₀ pCond x₀ t hp)

private lemma expectedDSE_sub_marginalMDSE {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℝ → X → X → ℝ) (p₀ : PMF X) (pCond : X → ℝ → PMF X) (t : ℝ)
    (hpos : ∀ x₀ x : X, 0 < (p₀ x₀).toReal → 0 < (pCond x₀ t x).toReal)
    (s : X → X → ℝ) :
    (∑ x₀ : X, (p₀ x₀).toReal * ∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t s) -
      marginalMDSE Q p₀ pCond t =
      ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y * (pMarg p₀ pCond t x).toReal *
        (s x y - optimalScore (pMarg p₀ pCond) t x y * Real.log (s x y) +
          klPotential (optimalScore (pMarg p₀ pCond) t x y)) := by
  have hp : ∀ x : X, 0 < (pMarg p₀ pCond t x).toReal := pMarg_pos_of_cond_pos p₀ pCond t hpos
  unfold marginalMDSE pointwiseMDSE
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ x₀ : X,
      (p₀ x₀).toReal * (∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t s) -
      (p₀ x₀).toReal * (∑ x : X, (pCond x₀ t x).toReal *
        pointwiseDSE Q pCond x₀ x t (optimalScore (pMarg p₀ pCond) t)) =
      ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y *
        (((p₀ x₀).toReal * (pCond x₀ t x).toReal) *
          (s x y - optimalScore (pMarg p₀ pCond) t x y) -
        ((p₀ x₀).toReal * (pCond x₀ t y).toReal) *
          (Real.log (s x y) - Real.log (optimalScore (pMarg p₀ pCond) t x y))) := by
    intro x₀
    by_cases hx₀ : (p₀ x₀).toReal = 0
    · simp [hx₀]
    · have hcx_pos : ∀ x : X, 0 < (pCond x₀ t x).toReal := fun x ↦
        hpos x₀ x (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx₀))
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sub, pointwiseDSE, pointwiseDSE, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hne : (pCond x₀ t x).toReal ≠ 0 := (hcx_pos x).ne'
      field_simp
      ring
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← pMarg_apply]
  unfold optimalScore klPotential
  have hpx : (pMarg p₀ pCond t x).toReal ≠ 0 := (hp x).ne'
  field_simp
  ring

/-- **DSE Optimality**: the marginal ratio score `s_t^⋆(x)_y = p_t(y)/p_t(x)` minimizes the
expected denoising score entropy loss over all positive score functions `s`. -/
theorem expectedDSE_optimalScore_le {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (t : ℝ) (hpos : ∀ x₀ x : X, 0 < (p₀ x₀).toReal → 0 < (pCond x₀ t x).toReal)
    {s : X → X → ℝ} (hs : ∀ x y, y ≠ x → 0 < s x y) :
    marginalMDSE Q p₀ pCond t ≤
      ∑ x₀ : X, (p₀ x₀).toReal *
        ∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t s := by
  have hp : ∀ x : X, 0 < (pMarg p₀ pCond t x).toReal := pMarg_pos_of_cond_pos p₀ pCond t hpos
  have hdiff := expectedDSE_sub_marginalMDSE Q p₀ pCond t hpos s
  have hnonneg : 0 ≤ ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y * (pMarg p₀ pCond t x).toReal *
      (s x y - optimalScore (pMarg p₀ pCond) t x y * Real.log (s x y) +
        klPotential (optimalScore (pMarg p₀ pCond) t x y)) := by
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y hy ↦ ?_
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    refine mul_nonneg (mul_nonneg ((isCTMCGenerator_iff.mp hQ).1 t x y hyx.symm) (hp x).le) ?_
    exact bregmanScalar_nonneg (hs x y hyx) (div_nonneg (hp y).le (hp x).le)
  linarith

/-- **DSE Optimality Equality Characterization**: a positive score function `s` achieves the
minimum expected DSE `marginalMDSE` if and only if `s x y = optimalScore (pMarg p₀ pCond) t x y`
on every off-diagonal transition `(x, y)` (`y ≠ x`) with positive rate `0 < Q t x y`. -/
theorem expectedDSE_eq_marginalMDSE_iff {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (t : ℝ) (hpos : ∀ x₀ x : X, 0 < (p₀ x₀).toReal → 0 < (pCond x₀ t x).toReal)
    {s : X → X → ℝ} (hs : ∀ x y, y ≠ x → 0 < s x y) :
    (∑ x₀ : X, (p₀ x₀).toReal *
      ∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t s) =
      marginalMDSE Q p₀ pCond t ↔
      ∀ x y : X, y ≠ x → 0 < Q t x y → s x y = optimalScore (pMarg p₀ pCond) t x y := by
  have hp : ∀ x : X, 0 < (pMarg p₀ pCond t x).toReal := pMarg_pos_of_cond_pos p₀ pCond t hpos
  have hopt_nn : ∀ x y : X, 0 ≤ optimalScore (pMarg p₀ pCond) t x y :=
    fun x y ↦ div_nonneg (hp y).le (hp x).le
  have hterm_nn : ∀ x : X, ∀ y ∈ Finset.univ.erase x,
      0 ≤ Q t x y * (pMarg p₀ pCond t x).toReal *
        (s x y - optimalScore (pMarg p₀ pCond) t x y * Real.log (s x y) +
          klPotential (optimalScore (pMarg p₀ pCond) t x y)) := fun x y hy ↦
    mul_nonneg (mul_nonneg ((isCTMCGenerator_iff.mp hQ).1 t x y (Finset.mem_erase.mp hy).1.symm)
      (hp x).le)
      (bregmanScalar_nonneg (hs x y (Finset.mem_erase.mp hy).1) (hopt_nn x y))
  have hdiff := expectedDSE_sub_marginalMDSE Q p₀ pCond t hpos s
  have hsub_iff : (∑ x₀ : X, (p₀ x₀).toReal *
      ∑ x : X, (pCond x₀ t x).toReal * pointwiseDSE Q pCond x₀ x t s) =
      marginalMDSE Q p₀ pCond t ↔
      ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y * (pMarg p₀ pCond t x).toReal *
        (s x y - optimalScore (pMarg p₀ pCond) t x y * Real.log (s x y) +
          klPotential (optimalScore (pMarg p₀ pCond) t x y)) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub_iff, Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun x _ ↦ Finset.sum_nonneg (hterm_nn x))]
  constructor
  · intro hall x y hyx hQpos
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (hterm_nn x)).mp (hall x (Finset.mem_univ x))
      y (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩)
    have hbreg := (mul_eq_zero.mp hx).resolve_left (mul_pos hQpos (hp x)).ne'
    exact (bregmanScalar_eq_zero_iff (hs x y hyx) (hopt_nn x y)).mp hbreg
  · intro hall x _
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    rcases eq_or_lt_of_le ((isCTMCGenerator_iff.mp hQ).1 t x y hyx.symm) with hQ0 | hQpos
    · rw [← hQ0, zero_mul, zero_mul]
    · have hbreg : s x y - optimalScore (pMarg p₀ pCond) t x y * Real.log (s x y) +
          klPotential (optimalScore (pMarg p₀ pCond) t x y) = 0 :=
        (bregmanScalar_eq_zero_iff (hs x y hyx) (hopt_nn x y)).mpr (hall x y hyx hQpos)
      rw [hbreg, mul_zero]

end CTMCAndDSE

end Papers.arxiv_2510_24088
