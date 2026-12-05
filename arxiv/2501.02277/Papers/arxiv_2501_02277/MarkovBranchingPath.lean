module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277 (v1), https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02277.MarkovBranchingLaw
public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.MarkovBranching.GeneratingFunction
public import PaperLib.Probability.MarkovBranching.Tree
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multi-Time Finite-Dimensional Laws of Continuous-Time Markov Branching Trees

Defines the canonical multi-time finite-dimensional Markov branching laws `markovBranchingFddLaw`
on `Fin (n + 1) → ℕ` and proves that `ProbabilityTheory.continuousBranchingCount` on
`ProbabilityTheory.ContinuousBranchingSample` under
`ProbabilityTheory.continuousBranchingMeasure μ (offspringPMF ν_ξ)` has those exact
finite-dimensional distributions.

## Main declarations

- `Papers.arxiv_2501_02277.markovBranchingFddLaw`: canonical finite-dimensional Markov
  branching transition law on `Fin (n + 1) → ℕ`.
- `Papers.arxiv_2501_02277.isProbabilityMeasure_markovBranchingFddLaw`: probability normalization.
- `Papers.arxiv_2501_02277.markovBranchingFddLaw_singleton`: singleton transition factorization.
- `Papers.arxiv_2501_02277.iteratedBranchingPgf`: nested multi-time generating function.
- `Papers.arxiv_2501_02277.integral_prod_pow_markovBranchingFddLaw`: joint p.g.f. of
  `markovBranchingFddLaw`.
- `Papers.arxiv_2501_02277.eq_of_integral_prod_pow_eq`: multivariate p.g.f. uniqueness.
- `Papers.arxiv_2501_02277.hasFiniteOffspringMean_of_isCriticalInfiniteVarOffspring`: finite
  first moment under `IsCriticalInfiniteVarOffspring`.
- `Papers.arxiv_2501_02277.offspringPMF`, `Papers.arxiv_2501_02277.offspringPMF_toMeasure`:
  `PMF ℕ` realization of `ν_ξ`.
- `Papers.arxiv_2501_02277.continuousBranchingPGF_eq_branchingPgf`: single-particle p.g.f.
  identification with `branchingPgf`.
- `Papers.arxiv_2501_02277.hasLaw_continuousBranchingCount`,
  `Papers.arxiv_2501_02277.hasLaw_continuousBranchingCount_fdd`: 1-time and multi-time
  path-space distributional equality.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_02277

/-! ### 0. Shared Boundedness and Integrability Helpers -/

private lemma prod_pow_mem_Icc {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (x : ι → ℕ) :
    (∏ i, s i ^ x i) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ ↦ pow_nonneg (hs i).1 _,
    Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hs i).1 _)
      (fun i _ ↦ pow_le_one₀ (hs i).1 (hs i).2)⟩

private lemma mul_le_one_of_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_right ha.1 hb.2).trans ha.2

private lemma mul_prod_pow_mem_Icc {m : ℕ} {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    {s' : Fin m → ℝ} (hs' : ∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (x : Fin m → ℕ) :
    s₀ ^ k * (∏ j, s' j ^ x j) ∈ Set.Icc (0 : ℝ) 1 :=
  have h := prod_pow_mem_Icc hs' x
  ⟨mul_nonneg (pow_nonneg hs₀.1 k) h.1,
    mul_le_one_of_Icc ⟨pow_nonneg hs₀.1 k, pow_le_one₀ hs₀.1 hs₀.2⟩ h⟩

private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_m : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf_m.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]; exact (hf x).2)

private lemma integral_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_m : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : (∫ x, f x ∂μ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun x ↦ (hf x).1,
    (integral_mono (integrable_of_mem_Icc hf_m hf) (integrable_const 1)
      fun x ↦ (hf x).2).trans_eq (by simp)⟩

/-! ### 1. Finite-Dimensional Markov Branching Laws and Joint PGF -/

/-- Canonical finite-dimensional Markov branching law on `Fin (n + 1) → ℕ` at times `t`. -/
@[expose] noncomputable def markovBranchingFddLaw (μ : ℝ) (ν_ξ : Measure ℕ) :
    ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → Measure (Fin (n + 1) → ℕ)
  | 0, t => (markovBranchingLaw μ ν_ξ (t 0)).map (fun x _ ↦ x)
  | n + 1, t =>
      (markovBranchingFddLaw μ ν_ξ (Fin.init t)).bind fun w ↦
        ((markovBranchingLaw μ ν_ξ
          (t (Fin.last (n + 1)) - t (Fin.last n).castSucc)).convolutionPower
          (w (Fin.last n))).map (Fin.snoc w)

/-- Probability normalization of `markovBranchingFddLaw` for `μ > 0` and critical offspring. -/
theorem isProbabilityMeasure_markovBranchingFddLaw {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ∀ {n : ℕ} (t : Fin (n + 1) → ℝ), IsProbabilityMeasure (markovBranchingFddLaw μ ν_ξ t)
  | 0, t => by
      have : IsProbabilityMeasure (markovBranchingLaw μ ν_ξ (t 0)) :=
        isProbabilityMeasure_markovBranchingLaw hμ hoff (t 0)
      dsimp only [markovBranchingFddLaw]; infer_instance
  | n + 1, t =>
      have : IsProbabilityMeasure (markovBranchingFddLaw μ ν_ξ (Fin.init t)) :=
        isProbabilityMeasure_markovBranchingFddLaw hμ hoff (Fin.init t)
      have : IsProbabilityMeasure
          (markovBranchingLaw μ ν_ξ (t (Fin.last (n + 1)) - t (Fin.last n).castSucc)) :=
        isProbabilityMeasure_markovBranchingLaw hμ hoff _
      isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (Eventually.of_forall fun _ ↦ inferInstance)

/-- Singleton factorization of `markovBranchingFddLaw` into Markov branching transition steps. -/
theorem markovBranchingFddLaw_singleton (μ : ℝ) (ν_ξ : Measure ℕ) :
    ∀ {n : ℕ} (t : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℕ),
      markovBranchingFddLaw μ ν_ξ t {x} =
        markovBranchingLaw μ ν_ξ (t 0) {x 0} *
          ∏ i : Fin n,
            ((markovBranchingLaw μ ν_ξ (t i.succ - t i.castSucc)).convolutionPower
              (x i.castSucc)) {x i.succ}
  | 0, t, x => by
      dsimp only [markovBranchingFddLaw]
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x)]
      have hpre : (fun (y : ℕ) (_ : Fin 1) ↦ y) ⁻¹' {x} = {x 0} := by
        ext y; simp [funext_iff, Fin.forall_fin_one]
      rw [hpre, Fin.prod_univ_zero, mul_one]
  | n + 1, t, x => by
      let P_last := markovBranchingLaw μ ν_ξ (t (Fin.last (n + 1)) - t (Fin.last n).castSucc)
      dsimp only [markovBranchingFddLaw]
      rw [Measure.bind_apply (measurableSet_singleton x) (measurable_of_countable _).aemeasurable]
      have hterm (w : Fin (n + 1) → ℕ) :
          ((P_last.convolutionPower (w (Fin.last n))).map (Fin.snoc w)) {x} =
            ({Fin.init x} : Set (Fin (n + 1) → ℕ)).indicator
              (fun _ ↦ (P_last.convolutionPower (x (Fin.last n).castSucc))
                {x (Fin.last (n + 1))}) w := by
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x)]
        by_cases hw : w = Fin.init x
        · subst hw
          have hpre : Fin.snoc (Fin.init x) ⁻¹' {x} = {x (Fin.last (n + 1))} := by
            ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun h ↦ by simpa [Fin.snoc_last] using congr_fun h (Fin.last (n + 1)),
              fun h ↦ by rw [h, Fin.snoc_init_self]⟩
          rw [Set.indicator_of_mem rfl, hpre]; rfl
        · have hpre : Fin.snoc w ⁻¹' {x} = ∅ := by
            ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            intro h; exact hw (by simpa [Fin.init_snoc] using congrArg Fin.init h)
          rw [Set.indicator_of_notMem hw, hpre, measure_empty]
      change ∫⁻ w, ((P_last.convolutionPower (w (Fin.last n))).map (Fin.snoc w)) {x}
        ∂markovBranchingFddLaw μ ν_ξ (Fin.init t) = _
      simp_rw [hterm]
      rw [lintegral_indicator_const (measurableSet_singleton (Fin.init x)),
        markovBranchingFddLaw_singleton μ ν_ξ (Fin.init t) (Fin.init x), mul_comm,
        Fin.prod_univ_castSucc]
      have h0 : Fin.init t 0 = t 0 := rfl
      have hx0 : Fin.init x 0 = x 0 := rfl
      have hprod : ∏ i : Fin n,
          ((markovBranchingLaw μ ν_ξ (Fin.init t i.succ - Fin.init t i.castSucc)).convolutionPower
            (Fin.init x i.castSucc)) {Fin.init x i.succ} =
          ∏ i : Fin n,
            ((markovBranchingLaw μ ν_ξ (t i.castSucc.succ - t i.castSucc.castSucc)).convolutionPower
              (x i.castSucc.castSucc)) {x i.castSucc.succ} :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      rw [h0, hx0, hprod]
      have hlast : (P_last.convolutionPower (x (Fin.last n).castSucc)) {x (Fin.last (n + 1))} =
          ((markovBranchingLaw μ ν_ξ
            (t (Fin.last n).succ - t (Fin.last n).castSucc)).convolutionPower
            (x (Fin.last n).castSucc)) {x (Fin.last n).succ} := by
        simp [P_last, Fin.succ_last]
      rw [hlast]; ring

/-- Nested multi-time probability generating function of the Markov branching semigroup. -/
@[expose] noncomputable def iteratedBranchingPgf (μ : ℝ) (ν_ξ : Measure ℕ) :
    ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, t, s => branchingPgf μ ν_ξ (t 0) (s 0)
  | _ + 1, t, s =>
      branchingPgf μ ν_ξ (t 0)
        (s 0 * iteratedBranchingPgf μ ν_ξ (fun j ↦ t j.succ - t 0) (s ∘ Fin.succ))

private lemma iteratedBranchingPgf_update_last (μ : ℝ) (ν_ξ : Measure ℕ) :
    ∀ {n : ℕ} (t s : Fin (n + 2) → ℝ),
      iteratedBranchingPgf μ ν_ξ (Fin.init t)
        (Function.update (s ∘ Fin.castSucc) (Fin.last n)
          (s (Fin.last n).castSucc *
            branchingPgf μ ν_ξ (t (Fin.last (n + 1)) - t (Fin.last n).castSucc)
              (s (Fin.last (n + 1))))) =
        iteratedBranchingPgf μ ν_ξ t s
  | 0, t, s => by simp [iteratedBranchingPgf, Fin.init]
  | n + 1, t, s => by
      let s' := Function.update (s ∘ Fin.castSucc) (Fin.last (n + 1))
        (s (Fin.last (n + 1)).castSucc *
          branchingPgf μ ν_ξ (t (Fin.last (n + 2)) - t (Fin.last (n + 1)).castSucc)
            (s (Fin.last (n + 2))))
      have hs'0 : s' 0 = s 0 := by
        dsimp only [s']
        rw [Function.update_of_ne (by simp : (0 : Fin (n + 2)) ≠ Fin.last (n + 1))]; rfl
      have ht_tail : (fun j : Fin (n + 1) ↦ Fin.init t j.succ - t 0) =
          Fin.init (fun k : Fin (n + 2) ↦ t k.succ - t 0) := by ext j; rfl
      have hs_tail : s' ∘ Fin.succ =
          Function.update ((s ∘ Fin.succ) ∘ Fin.castSucc) (Fin.last n)
            ((s ∘ Fin.succ) (Fin.last n).castSucc *
              branchingPgf μ ν_ξ
                ((t (Fin.last (n + 1)).succ - t 0) -
                  (t (Fin.last n).castSucc.succ - t 0))
                ((s ∘ Fin.succ) (Fin.last (n + 1)))) := by
        ext j; dsimp only [s', Function.comp_apply]
        by_cases hj : j = Fin.last n
        · subst hj
          have hidx : (Fin.last n).castSucc.succ = (Fin.last (n + 1)).castSucc := Fin.ext rfl
          simp only [Fin.succ_last, hidx, Function.update_self, sub_sub_sub_cancel_right]
        · have hne : j.succ ≠ Fin.last (n + 1) :=
            fun h ↦ hj (Fin.succ_inj.mp (h.trans (Fin.succ_last n).symm))
          rw [Function.update_of_ne hne, Function.update_of_ne hj]; rfl
      change branchingPgf μ ν_ξ (t 0)
        (s' 0 * iteratedBranchingPgf μ ν_ξ (fun j ↦ Fin.init t j.succ - t 0) (s' ∘ Fin.succ)) =
        branchingPgf μ ν_ξ (t 0)
          (s 0 * iteratedBranchingPgf μ ν_ξ (fun k ↦ t k.succ - t 0) (s ∘ Fin.succ))
      rw [hs'0, ht_tail, hs_tail,
        iteratedBranchingPgf_update_last μ ν_ξ (fun k ↦ t k.succ - t 0) (s ∘ Fin.succ)]

/-- Joint generating function of `markovBranchingFddLaw`. -/
theorem integral_prod_pow_markovBranchingFddLaw {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ∀ {n : ℕ} {t : Fin (n + 1) → ℝ}, 0 ≤ t 0 → Monotone t →
      ∀ {s : Fin (n + 1) → ℝ}, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        ∫ x : Fin (n + 1) → ℕ, (∏ i, s i ^ x i) ∂markovBranchingFddLaw μ ν_ξ t =
          iteratedBranchingPgf μ ν_ξ t s
  | 0, t, ht0, _, s, hs => by
      have : IsProbabilityMeasure (markovBranchingLaw μ ν_ξ (t 0)) :=
        isProbabilityMeasure_markovBranchingLaw hμ hoff (t 0)
      have hm : Measurable (fun (y : ℕ) (_ : Fin 1) ↦ y) := measurable_of_countable _
      have hf_m : Measurable (fun x : Fin 1 → ℕ ↦ ∏ i, s i ^ x i) :=
        Finset.measurable_prod _ fun i _ ↦ measurable_const.pow (measurable_pi_apply i)
      dsimp only [markovBranchingFddLaw]
      rw [integral_map hm.aemeasurable hf_m.aestronglyMeasurable]
      have hprod : (fun x : ℕ ↦ ∏ i : Fin (0 + 1), s i ^ x) = fun x ↦ s 0 ^ id x :=
        funext fun x ↦ Fin.prod_univ_one _
      rw [hprod, ← TauCeti.Probability.pgf_def id (markovBranchingLaw μ ν_ξ (t 0)) (s 0),
        pgf_markovBranchingLaw hμ hoff ht0 (hs 0), iteratedBranchingPgf]
  | n + 1, t, ht0, ht_mono, s, hs => by
      have := isProbabilityMeasure_markovBranchingFddLaw hμ hoff (Fin.init t)
      have h_lag_nn : 0 ≤ t (Fin.last (n + 1)) - t (Fin.last n).castSucc :=
        sub_nonneg.mpr (ht_mono (Fin.le_last _))
      let P_last := markovBranchingLaw μ ν_ξ (t (Fin.last (n + 1)) - t (Fin.last n).castSucc)
      have : IsProbabilityMeasure P_last := isProbabilityMeasure_markovBranchingLaw hμ hoff _
      have : IsProbabilityMeasure (markovBranchingFddLaw μ ν_ξ t) :=
        isProbabilityMeasure_markovBranchingFddLaw hμ hoff t
      let f : (Fin (n + 2) → ℕ) → ℝ := fun x ↦ ∏ i, s i ^ x i
      have hf_mem := prod_pow_mem_Icc hs
      have hf_meas : Measurable f :=
        Finset.measurable_prod _ fun i _ ↦ measurable_const.pow (measurable_pi_apply i)
      let s_last' := branchingPgf μ ν_ξ
        (t (Fin.last (n + 1)) - t (Fin.last n).castSucc) (s (Fin.last (n + 1)))
      have hs_last'_mem : s_last' ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨branchingPgf_nonneg hμ hoff h_lag_nn (hs _).1 (hs _).2,
          branchingPgf_le_one hμ hoff h_lag_nn (hs _).1 (hs _).2⟩
      let s' : Fin (n + 1) → ℝ := Function.update (s ∘ Fin.castSucc) (Fin.last n)
        (s (Fin.last n).castSucc * s_last')
      have hs'_mem : ∀ j, s' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
        dsimp only [s']; by_cases hj : j = Fin.last n
        · subst hj; rw [Function.update_self]
          exact ⟨mul_nonneg (hs _).1 hs_last'_mem.1,
            mul_le_one_of_Icc (hs _) hs_last'_mem⟩
        · rw [Function.update_of_ne hj]; exact hs j.castSucc
      let g : (Fin (n + 1) → ℕ) → ℝ := fun w ↦ ∏ j, s' j ^ w j
      have hg_mem := prod_pow_mem_Icc hs'_mem
      have hg_meas : Measurable g :=
        Finset.measurable_prod _ fun j _ ↦ measurable_const.pow (measurable_pi_apply j)
      have h_eq_ofReal :
          ENNReal.ofReal (∫ x, f x ∂markovBranchingFddLaw μ ν_ξ t) =
            ENNReal.ofReal (∫ w, g w ∂markovBranchingFddLaw μ ν_ξ (Fin.init t)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_mem_Icc hf_meas hf_mem)
            (Eventually.of_forall fun x ↦ (hf_mem x).1),
          ofReal_integral_eq_lintegral_ofReal (integrable_of_mem_Icc hg_meas hg_mem)
            (Eventually.of_forall fun w ↦ (hg_mem w).1),
          markovBranchingFddLaw,
          show (fun x ↦ ENNReal.ofReal (f x)) = ENNReal.ofReal ∘ f from rfl,
          Measure.lintegral_bind (measurable_of_countable _).aemeasurable
            (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable]
        refine lintegral_congr fun w ↦ ?_
        have h_inner_int :
            Integrable (fun y ↦ f (Fin.snoc w y)) (P_last.convolutionPower (w (Fin.last n))) :=
          integrable_of_mem_Icc (hf_meas.comp (measurable_of_countable (Fin.snoc w)))
            (fun y ↦ hf_mem (Fin.snoc w y))
        rw [lintegral_map (ENNReal.measurable_ofReal.comp hf_meas) (measurable_of_countable _)]
        dsimp only [Function.comp_apply]
        rw [← ofReal_integral_eq_lintegral_ofReal h_inner_int
            (Eventually.of_forall fun y ↦ (hf_mem (Fin.snoc w y)).1)]
        have h_inner_val : ∫ y : ℕ, f (Fin.snoc w y) ∂(P_last.convolutionPower (w (Fin.last n))) =
            g w := by
          have h_split : (fun y : ℕ ↦ f (Fin.snoc w y)) =
              fun y ↦ (∏ j : Fin (n + 1), s j.castSucc ^ w j) * s (Fin.last (n + 1)) ^ id y := by
            ext y; simp only [f, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, id]
          rw [h_split, integral_const_mul,
            ← TauCeti.Probability.pgf_def id (P_last.convolutionPower (w (Fin.last n)))
              (s (Fin.last (n + 1))),
            pgf_convolutionPower_of_abs_le_one P_last (w (Fin.last n))
              (abs_le.mpr ⟨by linarith [(hs (Fin.last (n + 1))).1], (hs _).2⟩),
            pgf_markovBranchingLaw hμ hoff h_lag_nn (hs _)]
          change (∏ j : Fin (n + 1), s j.castSucc ^ w j) * s_last' ^ w (Fin.last n) = g w
          dsimp only [g]
          rw [Fin.prod_univ_castSucc (f := fun j ↦ s' j ^ w j),
            Fin.prod_univ_castSucc (f := fun j ↦ s j.castSucc ^ w j)]
          have hleft : ∏ j : Fin n, s' j.castSucc ^ w j.castSucc =
              ∏ j : Fin n, s j.castSucc.castSucc ^ w j.castSucc :=
            Finset.prod_congr rfl fun j _ ↦ by
              dsimp only [s']; rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]; rfl
          have hright : s' (Fin.last n) ^ w (Fin.last n) =
              s (Fin.last n).castSucc ^ w (Fin.last n) * s_last' ^ w (Fin.last n) := by
            dsimp only [s']; rw [Function.update_self, mul_pow]
          rw [hleft, hright, mul_assoc]
        rw [h_inner_val]
      have h_int_eq := (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun x ↦ (hf_mem x).1) (integral_nonneg fun w ↦ (hg_mem w).1)).mp
        h_eq_ofReal
      change ∫ x, f x ∂markovBranchingFddLaw μ ν_ξ t = iteratedBranchingPgf μ ν_ξ t s
      rw [h_int_eq]
      exact (integral_prod_pow_markovBranchingFddLaw hμ hoff (t := Fin.init t) ht0
        (fun _ _ hij ↦ ht_mono (Fin.castSucc_le_castSucc_iff.mpr hij)) hs'_mem).trans
        (iteratedBranchingPgf_update_last μ ν_ξ t s)

/-! ### 2. Multivariate PGF Uniqueness and Critical Finite Offspring Mean -/

private lemma eq_of_pgf_eqOn_Ioo {ν₁ ν₂ : Measure ℕ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : Set.EqOn (TauCeti.Probability.pgf id ν₁) (TauCeti.Probability.pgf id ν₂)
      (Set.Ioo (0 : ℝ) 1)) : ν₁ = ν₂ := by
  have hreal (n : ℕ) : ν₁.real {n} = ν₂.real {n} := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hsum (ν : Measure ℕ) [IsFiniteMeasure ν] : Summable fun k : ℕ ↦ ν.real {k} :=
        (TauCeti.Probability.hasSum_pgf ν (by norm_num : |(1 : ℝ)| ≤ 1)).summable.congr
          fun k ↦ by simp
      have h_tail {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
          ∑' m : ℕ, ν₁.real {m + n} * s ^ m = ∑' m : ℕ, ν₂.real {m + n} * s ^ m := by
        have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
        have h1 := TauCeti.Probability.hasSum_pgf ν₁ habs
        have h2 := TauCeti.Probability.hasSum_pgf ν₂ habs
        have heq : ∑' k : ℕ, ν₁.real {k} * s ^ k = ∑' k : ℕ, ν₂.real {k} * s ^ k := by
          simpa only [← TauCeti.Probability.pgf_eq_tsum ν₁ habs,
            ← TauCeti.Probability.pgf_eq_tsum ν₂ habs] using h hs
        rw [← h1.summable.sum_add_tsum_nat_add n, ← h2.summable.sum_add_tsum_nat_add n] at heq
        have hfin : ∑ k ∈ Finset.range n, ν₁.real {k} * s ^ k =
            ∑ k ∈ Finset.range n, ν₂.real {k} * s ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
        have h_fac (ν : Measure ℕ) : ∑' m : ℕ, ν.real {m + n} * s ^ (m + n) =
            s ^ n * ∑' m : ℕ, ν.real {m + n} * s ^ m := by
          rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_add]; ring
        rw [hfin, h_fac ν₁, h_fac ν₂] at heq
        exact mul_left_cancel₀ (pow_pos hs.1 n).ne' (add_left_cancel heq)
      by_contra hne
      let δ := |ν₁.real {n} - ν₂.real {n}|
      have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
      let M := ∑' k : ℕ, ν₁.real {k} + ∑' k : ℕ, ν₂.real {k} + 1
      have hM : 1 ≤ M := by
        have h0 : 0 ≤ ∑' k : ℕ, ν₁.real {k} + ∑' k : ℕ, ν₂.real {k} :=
          add_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)
            (tsum_nonneg fun _ ↦ measureReal_nonneg)
        linarith
      let s : ℝ := δ / (2 * M + 2 * δ)
      have hs_pos : 0 < s := div_pos hδ (by linarith)
      have hs_lt : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h_split (ν : Measure ℕ) (hs_ν : Summable fun k : ℕ ↦ ν.real {k}) :
          ∑' m : ℕ, ν.real {m + n} * s ^ m =
            ν.real {n} + s * ∑' m : ℕ, ν.real {m + (1 + n)} * s ^ m ∧
            0 ≤ ∑' m : ℕ, ν.real {m + (1 + n)} * s ^ m ∧
            ∑' m : ℕ, ν.real {m + (1 + n)} * s ^ m ≤ ∑' k : ℕ, ν.real {k} := by
        have hs0 : Summable fun m : ℕ ↦ ν.real {m + n} * s ^ m :=
          (hs_ν.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h :
            Function.Injective (· + n))).of_nonneg_of_le
            (fun m ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs_pos.le m))
            (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hs_pos.le hs_lt.le))
        have hshift : Summable fun m : ℕ ↦ ν.real {m + (1 + n)} :=
          hs_ν.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
        have hs1 : Summable fun m : ℕ ↦ ν.real {m + (1 + n)} * s ^ m :=
          hshift.of_nonneg_of_le
            (fun m ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs_pos.le m))
            (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hs_pos.le hs_lt.le))
        refine ⟨?_, tsum_nonneg fun m ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs_pos.le m), ?_⟩
        · rw [hs0.tsum_eq_zero_add, zero_add, pow_zero, mul_one, ← tsum_mul_left]
          congr 1; exact tsum_congr fun m ↦ by
            rw [show m + 1 + n = m + (1 + n) by omega, pow_succ]; ring
        · have h_le1 : ∑' m : ℕ, ν.real {m + (1 + n)} * s ^ m ≤ ∑' m : ℕ, ν.real {m + (1 + n)} :=
            hs1.tsum_le_tsum
              (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hs_pos.le hs_lt.le))
              hshift
          have h_add := hs_ν.sum_add_tsum_nat_add (1 + n)
          have h_nn : 0 ≤ ∑ k ∈ Finset.range (1 + n), ν.real {k} :=
            Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
          linarith
      obtain ⟨h1_eq, h1_nn, h1_le⟩ := h_split ν₁ (hsum ν₁)
      obtain ⟨h2_eq, h2_nn, h2_le⟩ := h_split ν₂ (hsum ν₂)
      have h_diff : δ ≤ s * M := by
        have ht := h_tail ⟨hs_pos, hs_lt⟩
        rw [h1_eq, h2_eq] at ht
        have hsub : ν₁.real {n} - ν₂.real {n} =
            s * (∑' m : ℕ, ν₂.real {m + (1 + n)} * s ^ m -
              ∑' m : ℕ, ν₁.real {m + (1 + n)} * s ^ m) := by linarith
        rw [show δ = |ν₁.real {n} - ν₂.real {n}| from rfl, hsub, abs_mul, abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hs_pos.le
      have h_lt : s * M < δ := by
        have hq : M / (2 * M + 2 * δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        calc s * M = (M / (2 * M + 2 * δ)) * δ := by dsimp only [s]; ring
          _ < 1 * δ := mul_lt_mul_of_pos_right hq hδ
          _ = δ := one_mul δ
      linarith
  exact Measure.ext_iff_singleton.mpr fun n ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ _) (measure_ne_top ν₂ _)).mp (hreal n)

/-- Multivariate p.g.f. uniqueness on `Fin m → ℕ` for finite measures agreeing on `(0, 1)^m`. -/
theorem eq_of_integral_prod_pow_eq :
    ∀ {m : ℕ} {μ₁ μ₂ : Measure (Fin m → ℕ)},
      IsFiniteMeasure μ₁ → IsFiniteMeasure μ₂ →
      (∀ s : Fin m → ℝ, (∀ i, s i ∈ Set.Ioo (0 : ℝ) 1) →
        ∫ x, (∏ i, s i ^ x i) ∂μ₁ = ∫ x, (∏ i, s i ^ x i) ∂μ₂) →
      μ₁ = μ₂
  | 0, μ₁, μ₂, h₁, h₂, h_eq => by
      have h_univ_real : μ₁.real Set.univ = μ₂.real Set.univ := by
        simpa using h_eq Fin.elim0 fun i ↦ i.elim0
      have h_univ : μ₁ Set.univ = μ₂ Set.univ := by
        rwa [Measure.real, Measure.real, ENNReal.toReal_eq_toReal_iff'
          (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)] at h_univ_real
      ext A _
      exact Subsingleton.set_cases (by simp) h_univ A
  | m + 1, μ₁, μ₂, h₁, h₂, h_eq => by
      refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
      let k₀ := x 0
      let S₀ : Set (Fin (m + 1) → ℕ) := {y | y 0 = k₀}
      have hS₀ : MeasurableSet S₀ := (measurableSet_singleton k₀).preimage (measurable_pi_apply 0)
      let tail : (Fin (m + 1) → ℕ) → (Fin m → ℕ) := fun y j ↦ y j.succ
      have htail : Measurable tail := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ
      let ρ₁ := (μ₁.restrict S₀).map tail
      let ρ₂ := (μ₂.restrict S₀).map tail
      have hρ₁ : IsFiniteMeasure ρ₁ := by dsimp only [ρ₁]; infer_instance
      have hρ₂ : IsFiniteMeasure ρ₂ := by dsimp only [ρ₂]; infer_instance
      have hρ_eq : ρ₁ = ρ₂ := by
        refine eq_of_integral_prod_pow_eq hρ₁ hρ₂ fun s_tail hs_tail ↦ ?_
        have hs_icc : ∀ j, s_tail j ∈ Set.Icc (0 : ℝ) 1 :=
          fun j ↦ ⟨(hs_tail j).1.le, (hs_tail j).2.le⟩
        let w : (Fin (m + 1) → ℕ) → ℝ := fun y ↦ ∏ j : Fin m, s_tail j ^ y j.succ
        have hw_mem : ∀ y, w y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ prod_pow_mem_Icc hs_icc (tail y)
        have hw_meas : Measurable w :=
          Finset.measurable_prod _ fun j _ ↦ measurable_const.pow (measurable_pi_apply j.succ)
        let ν₁ := (μ₁.withDensity fun y ↦ ENNReal.ofReal (w y)).map (fun y ↦ y 0)
        let ν₂ := (μ₂.withDensity fun y ↦ ENNReal.ofReal (w y)).map (fun y ↦ y 0)
        have hν_fin : ∀ (μ : Measure (Fin (m + 1) → ℕ)) [IsFiniteMeasure μ],
            IsFiniteMeasure ((μ.withDensity fun y ↦ ENNReal.ofReal (w y)).map (fun y ↦ y 0)) :=
          fun μ _ ↦ by
            have : IsFiniteMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) := ⟨by
              rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
              exact (lintegral_mono fun y ↦ ENNReal.ofReal_le_one.mpr (hw_mem y).2).trans_lt
                (by simp [measure_lt_top])⟩
            exact inferInstance
        have hfin1 := hν_fin μ₁; have hfin2 := hν_fin μ₂
        have h_pgf_eq : Set.EqOn (TauCeti.Probability.pgf id ν₁)
            (TauCeti.Probability.pgf id ν₂) (Set.Ioo (0 : ℝ) 1) := fun s₀ hs₀ ↦ by
          have h_pgf_eval (μ : Measure (Fin (m + 1) → ℕ)) [IsFiniteMeasure μ] :
              TauCeti.Probability.pgf id
                  ((μ.withDensity fun y ↦ ENNReal.ofReal (w y)).map (fun y ↦ y 0)) s₀ =
                ∫ y, (∏ i : Fin (m + 1), Fin.cons s₀ s_tail i ^ y i) ∂μ := by
            rw [TauCeti.Probability.pgf_def,
              integral_map (measurable_pi_apply 0).aemeasurable
                (measurable_const.pow measurable_id).aestronglyMeasurable,
              show (fun y ↦ ENNReal.ofReal (w y)) = ENNReal.ofReal ∘ w from rfl,
              integral_withDensity_eq_integral_toReal_smul
                (ENNReal.measurable_ofReal.comp hw_meas)
                (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only [Function.comp_apply]
            rw [ENNReal.toReal_ofReal (hw_mem y).1, smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]; dsimp only [w, id]; ring
          rw [h_pgf_eval μ₁, h_pgf_eval μ₂]
          refine h_eq (Fin.cons s₀ s_tail) fun i ↦ ?_
          cases i using Fin.cases with
          | zero => simpa using hs₀
          | succ j => simpa using hs_tail j
        have hν_k₀ := congrArg (fun ν : Measure ℕ ↦ ν {k₀}) (eq_of_pgf_eqOn_Ioo h_pgf_eq)
        have hν_eval (μ : Measure (Fin (m + 1) → ℕ)) [IsFiniteMeasure μ] :
            ((μ.withDensity fun y ↦ ENNReal.ofReal (w y)).map (fun y ↦ y 0)) {k₀} =
              ENNReal.ofReal (∫ z : Fin m → ℕ, (∏ j, s_tail j ^ z j)
                ∂((μ.restrict S₀).map tail)) := by
          have : IsFiniteMeasure ((μ.restrict S₀).map tail) := inferInstance
          let g_tail : (Fin m → ℕ) → ℝ := fun z ↦ ∏ j, s_tail j ^ z j
          have hg_meas : Measurable g_tail :=
            Finset.measurable_prod _ fun j _ ↦ measurable_const.pow (measurable_pi_apply j)
          rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton k₀)]
          change (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) S₀ = _
          rw [withDensity_apply _ hS₀,
            ofReal_integral_eq_lintegral_ofReal
              (integrable_of_mem_Icc hg_meas (prod_pow_mem_Icc hs_icc))
              (Eventually.of_forall fun z ↦ (prod_pow_mem_Icc hs_icc z).1),
            show (fun x ↦ ENNReal.ofReal (g_tail x)) = ENNReal.ofReal ∘ g_tail from rfl,
            lintegral_map (ENNReal.measurable_ofReal.comp hg_meas) htail]; rfl
        rw [hν_eval μ₁, hν_eval μ₂] at hν_k₀
        exact (ENNReal.ofReal_eq_ofReal_iff
          (integral_nonneg fun z ↦ (prod_pow_mem_Icc hs_icc z).1)
          (integral_nonneg fun z ↦ (prod_pow_mem_Icc hs_icc z).1)).mp hν_k₀
      have h_single (μ : Measure (Fin (m + 1) → ℕ)) :
          ((μ.restrict S₀).map tail) {tail x} = μ {x} := by
        rw [Measure.map_apply htail (measurableSet_singleton (tail x)),
          Measure.restrict_apply (htail (measurableSet_singleton (tail x)))]
        congr 1; ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, S₀, tail, k₀]
        refine ⟨fun ⟨hy_tail, hy0⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
        ext i; cases i using Fin.cases with
        | zero => exact hy0
        | succ j => exact congr_fun hy_tail j
      rw [← h_single μ₁, ← h_single μ₂]
      exact congrArg (fun ρ : Measure (Fin m → ℕ) ↦ ρ {tail x}) hρ_eq

/-- Every critical infinite-variance offspring measure `ν_ξ` has finite first moment. -/
theorem hasFiniteOffspringMean_of_isCriticalInfiniteVarOffspring
    {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ProbabilityTheory.HasFiniteOffspringMean ν_ξ := by
  have : IsProbabilityMeasure ν_ξ := (isCriticalInfiniteVarOffspring_iff.mp hoff).1
  have hν1 : HasSum (fun m : ℕ ↦ ν_ξ.real {m}) 1 := by
    simpa using TauCeti.Probability.hasSum_pgf ν_ξ (by norm_num : |(1 : ℝ)| ≤ 1)
  have h_fin (M : Finset ℕ) : ∑ m ∈ M, (m : ℝ) * ν_ξ.real {m} ≤ 1 := by
    have h_s (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
        ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j) ≤ 1 := by
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have h_le1 : 1 - offspringPgf ν_ξ s ≤ 1 - s := by
        rw [hoff.2.2.2.2.2 s ⟨hs.1.le, hs.2⟩]
        have hx : 1 ≤ 1 / (1 - s) := (one_le_div h1s).mpr (by linarith [hs.1])
        nlinarith [Real.rpow_pos_of_pos h1s (γ + 1), hoff.2.2.2.2.1 _ hx]
      have hνs := TauCeti.Probability.hasSum_pgf ν_ξ
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      have h_tsum : ∑' m : ℕ, ν_ξ.real {m} * (1 - s ^ m) = 1 - offspringPgf ν_ξ s := by
        simpa [mul_sub, offspringPgf_def] using (hν1.sub hνs).tsum_eq
      have h_mul : (1 - s) * ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j) ≤ 1 - s := by
        calc (1 - s) * ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j)
            = ∑ m ∈ M, ν_ξ.real {m} * ((1 - s) * ∑ j ∈ Finset.range m, s ^ j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ∑ m ∈ M, ν_ξ.real {m} * (1 - s ^ m) :=
              Finset.sum_congr rfl fun m _ ↦ by rw [← geom_sum_mul_neg]; ring
          _ ≤ ∑' m : ℕ, ν_ξ.real {m} * (1 - s ^ m) :=
              ((hν1.sub hνs).summable.congr fun m ↦ by ring).sum_le_tsum M
                fun m _ ↦ mul_nonneg measureReal_nonneg
                  (sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2.le))
          _ ≤ 1 - s := by rw [h_tsum]; exact h_le1
      exact le_of_mul_le_mul_left (h_mul.trans_eq (mul_one _).symm) h1s
    have hcont : Continuous fun s : ℝ ↦ ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j) :=
      continuous_finsetSum _ fun m _ ↦
        continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_pow j)
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := le_of_tendsto ((hcont.tendsto 1).comp htend)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ h_s _ ⟨by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        rw [sub_pos, div_lt_one (by linarith)]; linarith,
        sub_lt_self 1 (by positivity)⟩⟩)
    simpa [mul_comm] using hlim
  have hsumm := summable_of_sum_le
    (fun m ↦ mul_nonneg (Nat.cast_nonneg m) measureReal_nonneg) h_fin
  refine ⟨this, ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have h_eq : (fun m : ℕ ↦ ‖(m : ℝ)‖ₑ * ν_ξ {m}) =
      fun m : ℕ ↦ ENNReal.ofReal ((m : ℝ) * ν_ξ.real {m}) := by
    ext m
    rw [Real.eNorm_natCast, Measure.real, ← ENNReal.ofReal_natCast m,
      ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_toReal (measure_ne_top ν_ξ _)]
  rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg (Nat.cast_nonneg m) measureReal_nonneg) hsumm]
  exact ENNReal.ofReal_lt_top

/-- Canonical `PMF ℕ` associated to a probability measure `ν_ξ` on `ℕ`. -/
@[expose] noncomputable def offspringPMF (ν_ξ : Measure ℕ) [IsProbabilityMeasure ν_ξ] : PMF ℕ :=
  ν_ξ.toPMF

/-- Underlying measure recovery `(offspringPMF ν_ξ).toMeasure = ν_ξ`. -/
@[simp] lemma offspringPMF_toMeasure (ν_ξ : Measure ℕ) [IsProbabilityMeasure ν_ξ] :
    (offspringPMF ν_ξ).toMeasure = ν_ξ :=
  Measure.toPMF_toMeasure ν_ξ

/-- Identification of the Ulam–Harris continuous-time branching p.g.f. with `branchingPgf`. -/
theorem continuousBranchingPGF_eq_branchingPgf {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.continuousBranchingPGF μ
        (@offspringPMF ν_ξ (isCriticalInfiniteVarOffspring_iff.mp hoff).1) t s =
      branchingPgf μ ν_ξ t s := by
  have : IsProbabilityMeasure ν_ξ := (isCriticalInfiniteVarOffspring_iff.mp hoff).1
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [continuousBranchingPGF_one_arg hμ _ t, branchingPgf_one_right]
  · have hν : HasFiniteOffspringMean (offspringPMF ν_ξ).toMeasure := by
      rw [offspringPMF_toMeasure]
      exact hasFiniteOffspringMean_of_isCriticalInfiniteVarOffspring hoff
    refine branchingPgf_unique hμ hoff ⟨hs.1, hlt⟩
      (continuousBranchingPGF_zero_time hμ _ s)
      (fun τ hτ ↦ ⟨continuousBranchingPGF_nonneg μ _ τ hs.1,
        continuousBranchingPGF_one_time_lt_one hμ _ hτ ⟨hs.1, hlt⟩⟩)
      (continuousOn_continuousBranchingPGF hμ _ hν hs) ?_ ht
    intro τ hτ
    have hd := hasDerivAt_continuousBranchingPGF hμ _ hν hτ hs
    rwa [offspringPMF_toMeasure, ← offspringPgf_def] at hd

/-- The 1-time population count `continuousBranchingCount τ` has law `markovBranchingLaw`. -/
theorem hasLaw_continuousBranchingCount {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {τ : ℝ} (hτ : 0 ≤ τ) :
    ProbabilityTheory.HasLaw (ProbabilityTheory.continuousBranchingCount τ)
      (markovBranchingLaw μ ν_ξ τ)
      (ProbabilityTheory.continuousBranchingMeasure μ
        (@offspringPMF ν_ξ (isCriticalInfiniteVarOffspring_iff.mp hoff).1)) := by
  have : IsProbabilityMeasure ν_ξ := (isCriticalInfiniteVarOffspring_iff.mp hoff).1
  have := isProbabilityMeasure_continuousBranchingMeasure hμ (offspringPMF ν_ξ)
  have := isProbabilityMeasure_markovBranchingLaw hμ hoff τ
  have hmeas := measurable_continuousBranchingCount τ
  refine ⟨hmeas.aemeasurable, eq_of_pgf_eqOn_Ioo fun s hs ↦ ?_⟩
  rw [TauCeti.Probability.pgf_map hmeas.aemeasurable, ← continuousBranchingPGF_def,
    continuousBranchingPGF_eq_branchingPgf hμ hoff hτ ⟨hs.1.le, hs.2.le⟩,
    pgf_markovBranchingLaw hμ hoff hτ ⟨hs.1.le, hs.2.le⟩]

/-! ### 3. Multi-Time Renewal Equation and Path-Space FDD Realization -/

private lemma measurable_pgf_id (ν : PMF ℕ) :
    Measurable (TauCeti.Probability.pgf id ν.toMeasure) := by
  have hm : Measurable (Function.uncurry fun (x : ℝ) (k : ℕ) ↦ x ^ k) :=
    measurable_from_prod_countable_left fun k ↦ measurable_id.pow_const k
  rw [show TauCeti.Probability.pgf id ν.toMeasure = fun x : ℝ ↦
      ∫ k : ℕ, Function.uncurry (fun (a : ℝ) (b : ℕ) ↦ a ^ b) (x, k) ∂ν.toMeasure from
    funext fun x ↦ by rw [TauCeti.Probability.pgf_def]; rfl]
  exact (StronglyMeasurable.integral_prod_right hm.stronglyMeasurable).measurable

private lemma abs_pgf_id_le_one (ν : PMF ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |TauCeti.Probability.pgf id ν.toMeasure x| ≤ 1 := by
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [TauCeti.Probability.pgf_def]
  calc |∫ k : ℕ, x ^ k ∂ν.toMeasure|
      ≤ ∫ k : ℕ, ‖x ^ k‖ ∂ν.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℕ, (1 : ℝ) ∂ν.toMeasure := integral_mono
        (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hx').norm
        (integrable_const 1) fun k ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx'
    _ = 1 := by simp

private lemma tendsto_branchAliveCountLe_ae {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) (v : ℝ) :
    ∀ᵐ ω ∂continuousBranchingMeasure μ ν,
      Tendsto (fun N : ℕ ↦ branchAliveCountLe N v ω) atTop
        (𝓝 (continuousBranchingCount v ω)) := by
  filter_upwards [ae_lt_top_continuousBranchingCountENN hμ ν hν v] with ω hlt
  let k : ℕ := continuousBranchingCount v ω
  have hk_eq : (k : ℕ∞) = continuousBranchingCountENN v ω := ENat.natCast_toNat hlt.ne
  have hk_le : ∀ N : ℕ, branchAliveCountLe N v ω ≤ k := fun N ↦
    Nat.cast_le.mp ((le_iSup (fun n ↦ (branchAliveCountLe n v ω : ℕ∞)) N).trans_eq hk_eq.symm)
  have hex : ∃ N₀ : ℕ, branchAliveCountLe N₀ v ω = k := by
    by_contra hnot; push Not at hnot
    cases hk : k with
    | zero => exact hnot 0 (by have h0 := hk_le 0; omega)
    | succ m =>
        have hle_m : continuousBranchingCountENN v ω ≤ (m : ℕ∞) := by
          rw [continuousBranchingCountENN_def]
          refine iSup_le fun N ↦ Nat.cast_le.mpr ?_
          have := hk_le N; have := hnot N; omega
        rw [← hk_eq, hk] at hle_m
        exact (Nat.lt_succ_self m).not_ge (Nat.cast_le.mp hle_m)
  obtain ⟨N₀, hN₀⟩ := hex
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦
    (le_antisymm (hk_le N) (hN₀ ▸ branchAliveCountLe_mono_nat v ω hN)).symm⟩)

private noncomputable def branchAliveStep (N : ℕ) (t x : ℝ) (k : ℕ)
    (g : ℕ → ContinuousBranchingSample) : ℕ :=
  if 0 ≤ t ∧ t < max x 0 then 1
  else ∑ i ∈ Finset.range k, branchAliveCountLe N (t - max x 0) (g i)

private lemma measurable_branchAliveStep (N : ℕ) (t : ℝ) :
    Measurable fun p : ℝ × ℕ × (ℕ → ContinuousBranchingSample) ↦
      branchAliveStep N t p.1 p.2.1 p.2.2 := by
  have hτ : Measurable (fun p : ℝ × ℕ × (ℕ → ContinuousBranchingSample) ↦ max p.1 0) :=
    measurable_fst.max measurable_const
  have h_pair : Measurable (fun q : (ℝ × (ℕ → ContinuousBranchingSample)) × ℕ ↦
      ∑ i ∈ Finset.range q.2, branchAliveCountLe N (t - max q.1.1 0) (q.1.2 i)) :=
    measurable_from_prod_countable_left fun k ↦
      Finset.measurable_sum (Finset.range k) fun i _ ↦
        (measurable_uncurry_branchAliveCountLe N).comp
          ((measurable_const.sub (measurable_fst.max measurable_const)).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
  have hS : MeasurableSet
      {p : ℝ × ℕ × (ℕ → ContinuousBranchingSample) | 0 ≤ t ∧ t < max p.1 0} :=
    (measurable_const (a := t) measurableSet_Ici).inter (measurableSet_lt measurable_const hτ)
  exact Measurable.ite hS measurable_const
    (h_pair.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst))

private lemma branchAliveStep_shift_eq_of_lt {N : ℕ} {v d x : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d) (hx : v < x) (k : ℕ) (g : ℕ → ContinuousBranchingSample) :
    branchAliveStep N (v + d) x k g = branchAliveStep N d (x - v) k g := by
  dsimp only [branchAliveStep]
  rw [max_eq_left (hv.trans hx.le), max_eq_left (sub_nonneg.mpr hx.le)]
  have hcond : (0 ≤ v + d ∧ v + d < x) ↔ (0 ≤ d ∧ d < x - v) :=
    ⟨fun h ↦ ⟨hd, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  simp only [hcond, show v + d - x = d - (x - v) by ring]

private lemma iIndepFun_infinitePi_prod_integral {P : Measure ContinuousBranchingSample}
    [IsProbabilityMeasure P] {φ : ContinuousBranchingSample → ℝ} (hφ : Measurable φ) (k : ℕ) :
    (∫ g : ℕ → ContinuousBranchingSample,
        ∏ i ∈ Finset.range k, φ (g i) ∂Measure.infinitePi fun _ ↦ P) =
      (∫ ω, φ ω ∂P) ^ k := by
  let M := Measure.infinitePi fun _ : ℕ ↦ P
  have h_ind_pi : iIndepFun (fun i (g : ℕ → ContinuousBranchingSample) ↦ g i) M :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ ω ↦ ω) fun _ ↦ measurable_id
  have h_ind_Y : iIndepFun (fun (i : Fin k) g ↦ φ (g i.val)) M :=
    (h_ind_pi.comp (fun _ ↦ φ) fun _ ↦ hφ).precomp Fin.val_injective
  have h_prod := h_ind_Y.integral_fun_prod_eq_prod_integral
    (fun i ↦ (hφ.comp (measurable_pi_apply i.val)).aestronglyMeasurable)
  rw [show (∫ g, ∏ i ∈ Finset.range k, φ (g i) ∂M) =
      ∫ g, ∏ i : Fin k, φ (g i.val) ∂M from
    integral_congr_ae (Eventually.of_forall fun g ↦ Finset.prod_range (fun i ↦ φ (g i))),
    h_prod]
  have h_each (i : Fin k) : ∫ g, φ (g i.val) ∂M = ∫ ω, φ ω ∂P := by
    have hmap : M.map (fun g : ℕ → ContinuousBranchingSample ↦ g i.val) = P :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) i.val
    rw [← hmap, integral_map (measurable_pi_apply i.val).aemeasurable hφ.aestronglyMeasurable]
  simp [h_each]

private lemma integral_expMeasure_Iic_add_Ioi {μ v s₀ : ℝ} (hμ : 0 < μ) (hv : 0 ≤ v)
    {K H G_Iic : ℝ → ℝ} (hK_meas : Measurable K) (hK_bnd : ∀ x, ‖K x‖ ≤ 1)
    (hH_meas : Measurable H) (hH_bnd : ∀ y, ‖H y‖ ≤ 1)
    (h_Ioc : ∀ x ∈ Set.Ioc (0 : ℝ) v, K x = G_Iic (v - x))
    (h_Ioi : ∀ x ∈ Set.Ioi v, K x = s₀ * H (x - v)) :
    ∫ x, K x ∂expMeasure μ =
      Real.exp (-μ * v) * (s₀ * ∫ y, H y ∂expMeasure μ) +
        ∫ w in (0 : ℝ)..v, μ * Real.exp (-μ * (v - w)) * G_Iic w := by
  have := isProbabilityMeasure_expMeasure hμ
  have hK_int : Integrable K (expMeasure μ) :=
    (integrable_const (1 : ℝ)).mono' hK_meas.aestronglyMeasurable (Eventually.of_forall hK_bnd)
  have hH_int : Integrable (fun y ↦ s₀ * H y) (expMeasure μ) :=
    ((integrable_const (1 : ℝ)).mono' hH_meas.aestronglyMeasurable
      (Eventually.of_forall hH_bnd)).const_mul s₀
  rw [← integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic v)) hK_int, Set.compl_Iic]
  have h_part_Ioi : ∫ x in Set.Ioi v, K x ∂expMeasure μ =
      Real.exp (-μ * v) * (s₀ * ∫ y, H y ∂expMeasure μ) := by
    have h_int_cond : ∫ y, s₀ * H y ∂expMeasure μ =
        ∫ x, s₀ * H (x - v) ∂((expMeasure μ)[| Set.Ioi v]) := by
      nth_rw 1 [← TauCeti.Probability.map_sub_cond_expMeasure hμ hv]
      exact integral_map (measurable_id.sub measurable_const).aemeasurable
        (hH_meas.const_mul s₀).aestronglyMeasurable
    have h_meas_Ioi : (expMeasure μ) (Set.Ioi v) = ENNReal.ofReal (Real.exp (-μ * v)) := by
      simpa [hv, neg_mul] using TauCeti.Probability.measure_Ioi_expMeasure hμ v
    have hexp_pos : 0 < Real.exp (-μ * v) := Real.exp_pos _
    rw [ProbabilityTheory.cond, h_meas_Ioi, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hexp_pos.le, smul_eq_mul] at h_int_cond
    have h_mul := congrArg (Real.exp (-μ * v) * ·) h_int_cond
    rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul] at h_mul
    rw [integral_const_mul] at h_mul
    exact (setIntegral_congr_fun measurableSet_Ioi h_Ioi).trans h_mul.symm
  have h_part_Iic : ∫ x in Set.Iic v, K x ∂expMeasure μ =
      ∫ w in (0 : ℝ)..v, μ * Real.exp (-μ * (v - w)) * G_Iic w := by
    have hae_set : (Set.Iic v : Set ℝ) =ᵐ[expMeasure μ] Set.Ioc 0 v := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure μ] with x hx
      simp only [Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
    rw [Measure.restrict_congr_set hae_set, ← integral_indicator measurableSet_Ioc,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hμ]
    have h_congr_Ioi : Set.EqOn
        (fun x ↦ (μ * Real.exp (-(μ * x))) • (Set.Ioc 0 v).indicator K x)
        (fun x ↦ (Set.Ioc 0 v).indicator (fun x ↦ μ * Real.exp (-μ * x) * G_Iic (v - x)) x)
        (Set.Ioi 0) := fun x _ ↦ by
      by_cases hx : x ∈ Set.Ioc 0 v
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, h_Ioc x hx, neg_mul]
      · simp [Set.indicator_of_notMem hx]
    rw [setIntegral_congr_fun measurableSet_Ioi h_congr_Ioi,
      ← integral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hv]
    have h_cov := intervalIntegral.integral_comp_sub_left
      (fun x ↦ μ * Real.exp (-μ * x) * G_Iic (v - x)) v (a := 0) (b := v)
    simp only [sub_self, sub_zero, sub_sub_cancel] at h_cov
    exact h_cov.symm
  rw [h_part_Iic, h_part_Ioi, add_comm]

private lemma eq_continuousBranchingPGF_of_renewal_eq {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu_mem : ∀ w, u w ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hu_rec : ∀ {w : ℝ}, 0 ≤ w →
      u w = Real.exp (-μ * w) * c +
        ∫ x in (0 : ℝ)..w, μ * Real.exp (-μ * (w - x)) *
          TauCeti.Probability.pgf id ν.toMeasure (u x))
    {v : ℝ} (hv : 0 ≤ v) :
    u v = continuousBranchingPGF μ ν v c := by
  let f := TauCeti.Probability.pgf id ν.toMeasure
  have hu_prim {w : ℝ} (hw : 0 ≤ w) :
      u w = Real.exp (-μ * w) * (c + ∫ x in (0 : ℝ)..w, μ * Real.exp (μ * x) * f (u x)) := by
    rw [hu_rec hw]
    have h_eq : (fun x ↦ μ * Real.exp (-μ * (w - x)) * f (u x)) =
        fun x ↦ Real.exp (-μ * w) * (μ * Real.exp (μ * x) * f (u x)) := by
      ext x; rw [show Real.exp (-μ * (w - x)) = Real.exp (-μ * w) * Real.exp (μ * x) from by
        rw [← Real.exp_add]; congr 1; ring]; ring
    rw [h_eq, intervalIntegral.integral_const_mul]; ring
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : u 0 = c := by simpa using hu_rec le_rfl
    rw [← h0]; exact hu_mem 0
  let g : ℝ → ℝ := fun x ↦ μ * Real.exp (μ * x) * f (u x)
  have hg_int_on : ∀ T ≥ (0 : ℝ), IntegrableOn g (Set.Icc 0 T) volume := fun T _ ↦ by
    refine (integrableOn_const (C := μ * Real.exp (μ * T)) (hs := measure_Icc_lt_top.ne)).mono'
      (((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable.mul
        ((measurable_pgf_id ν).comp hu_meas)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hμ (Real.exp_pos _))]
    have hexp_le : Real.exp (μ * x) ≤ Real.exp (μ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hμ.le)
    calc μ * Real.exp (μ * x) * |f (u x)|
        ≤ μ * Real.exp (μ * x) * 1 :=
          mul_le_mul_of_nonneg_left (abs_pgf_id_le_one ν (hu_mem x))
            (mul_pos hμ (Real.exp_pos _)).le
      _ ≤ μ * Real.exp (μ * T) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp_le hμ.le
  have hu_cont : ContinuousOn u (Set.Ici 0) := by
    intro w hw
    have hw0 : 0 ≤ w := hw; have hT_pos : 0 < w + 1 := by linarith
    have h_int_uIcc : IntegrableOn g (uIcc 0 (w + 1)) volume := by
      rw [uIcc_of_le hT_pos.le]; exact hg_int_on (w + 1) hT_pos.le
    have h_prim0 : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, g y) (Set.Icc 0 (w + 1)) := by
      simpa [uIcc_of_le hT_pos.le] using intervalIntegral.continuousOn_primitive_interval h_int_uIcc
    have h_cont_Icc : ContinuousOn u (Set.Icc 0 (w + 1)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_const.add h_prim0)).congr fun x hx ↦ hu_prim hx.1
    exact (h_cont_Icc.continuousWithinAt ⟨hw0, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (w + 1), isOpen_Iio, by change w < w + 1; linarith,
        fun x ⟨(hx1 : x < w + 1), (hx2 : 0 ≤ x)⟩ ↦ ⟨hx2, hx1.le⟩⟩)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
      ((continuousOn_pmf_pgf_Icc ν).comp hu_cont fun w _ ↦ hu_mem w)
  have hu_deriv : ∀ w ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u (μ * (f (u w) - u w)) (Set.Ici 0) w := by
    intro w hw
    have h_prim_deriv : HasDerivWithinAt (fun x ↦ ∫ y in (0 : ℝ)..x, g y) (g w) (Set.Ici 0) w := by
      rcases eq_or_lt_of_le hw with rfl | hw_pos
      · exact hasDerivWithinAt_intervalIntegral_Icc_right zero_lt_one
          (hg_cont.mono Set.Icc_subset_Ici_self) ⟨le_rfl, zero_lt_one⟩
      · exact (hasDerivAt_intervalIntegral_Icc (by linarith : (0 : ℝ) < w + 1)
          (hg_cont.mono Set.Icc_subset_Ici_self) ⟨hw_pos, by linarith⟩).hasDerivWithinAt
    have h_exp_deriv : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-μ * x))
        (-μ * Real.exp (-μ * w)) (Set.Ici 0) w :=
      (((hasDerivAt_id w).const_mul (-μ)).exp.congr_deriv (by simp; ring)).hasDerivWithinAt
    have h_prod_deriv := h_exp_deriv.mul (h_prim_deriv.const_add c)
    have h_deriv_eq :
        (-μ * Real.exp (-μ * w)) * (c + ∫ y in (0 : ℝ)..w, g y) + Real.exp (-μ * w) * g w =
          μ * (f (u w) - u w) := by
      have h1 : (-μ * Real.exp (-μ * w)) * (c + ∫ y in (0 : ℝ)..w, g y) = -μ * u w := by
        rw [hu_prim hw]; ring
      have h2 : Real.exp (-μ * w) * g w = μ * f (u w) := by
        dsimp only [g]
        have hexp : Real.exp (-μ * w) * Real.exp (μ * w) = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp (-μ * w) * (μ * Real.exp (μ * w) * f (u w))
            = μ * (Real.exp (-μ * w) * Real.exp (μ * w)) * f (u w) := by ring
          _ = μ * f (u w) := by rw [hexp, mul_one]
      rw [h1, h2]; ring
    rw [h_deriv_eq] at h_prod_deriv
    have h_eq : ∀ x ∈ Set.Ici (0 : ℝ), u x =
        ((fun τ : ℝ ↦ Real.exp (-μ * τ)) * fun y : ℝ ↦ c + ∫ z in (0 : ℝ)..y, g z) x :=
      fun x hx ↦ hu_prim hx
    exact h_prod_deriv.congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono h_eq) (h_eq w hw)
  exact eq_continuousBranchingPGF_of_hasDerivWithinAt hμ ν hν hc_mem hu_cont
    (fun w _ ↦ hu_mem w) hu_deriv (by simpa using hu_rec le_rfl) hv

private noncomputable def multiTimeBranchIntegrand {m : ℕ} (N : ℕ) (s₀ w : ℝ)
    (d s' : Fin m → ℝ) (p : ℝ × ℕ × (ℕ → ContinuousBranchingSample)) : ℝ :=
  s₀ ^ branchAliveStep N w p.1 p.2.1 p.2.2 *
    ∏ j : Fin m, s' j ^ branchAliveStep N (w + d j) p.1 p.2.1 p.2.2

private lemma measurable_multiTimeBranchIntegrand {m : ℕ} (N : ℕ) (s₀ w : ℝ) (d s' : Fin m → ℝ) :
    Measurable (multiTimeBranchIntegrand N s₀ w d s') :=
  (measurable_const.pow (measurable_branchAliveStep N w)).mul
    (Finset.measurable_prod _ fun j _ ↦
      measurable_const.pow (measurable_branchAliveStep N (w + d j)))

private lemma norm_multiTimeBranchIntegrand_le_one {m : ℕ} (N : ℕ) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) (d : Fin m → ℝ) {s' : Fin m → ℝ}
    (hs' : ∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) (p : ℝ × ℕ × (ℕ → ContinuousBranchingSample)) :
    ‖multiTimeBranchIntegrand N s₀ w d s' p‖ ≤ 1 := by
  have h := mul_prod_pow_mem_Icc hs₀ hs' (branchAliveStep N w p.1 p.2.1 p.2.2)
    (fun j ↦ branchAliveStep N (w + d j) p.1 p.2.1 p.2.2)
  dsimp only [multiTimeBranchIntegrand]
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2

private lemma multiTimeBranchIntegrand_Ioc {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) {m : ℕ} (N : ℕ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {s' : Fin m → ℝ} (hs' : ∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) {w x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) w) :
    (∫ q : ℕ × (ℕ → ContinuousBranchingSample),
        multiTimeBranchIntegrand N s₀ w d s' (x, q)
        ∂(ν.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ continuousBranchingMeasure μ ν))) =
      TauCeti.Probability.pgf id ν.toMeasure
        (∫ ω, s₀ ^ branchAliveCountLe N (w - x) ω *
          ∏ j : Fin m, s' j ^ branchAliveCountLe N (w - x + d j) ω
          ∂continuousBranchingMeasure μ ν) := by
  let P := continuousBranchingMeasure μ ν
  let M := Measure.infinitePi fun _ : ℕ ↦ P
  have := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  have hmax : max x 0 = x := max_eq_left hx.1.le
  have hnot0 : ¬ (0 ≤ w ∧ w < x) := fun h ↦ hx.2.not_gt h.2
  have hnotj (j : Fin m) : ¬ (0 ≤ w + d j ∧ w + d j < x) := fun h ↦ by linarith [hx.2, hd j, h.2]
  let τ := w - x
  let φ : ContinuousBranchingSample → ℝ := fun ω ↦
    s₀ ^ branchAliveCountLe N τ ω * ∏ j : Fin m, s' j ^ branchAliveCountLe N (τ + d j) ω
  have hφ_m : Measurable φ :=
    (measurable_const.pow (measurable_branchAliveCountLe N τ)).mul
      (Finset.measurable_prod _ fun j _ ↦
        measurable_const.pow (measurable_branchAliveCountLe N (τ + d j)))
  have hGx (k : ℕ) (g : ℕ → ContinuousBranchingSample) :
      multiTimeBranchIntegrand N s₀ w d s' (x, (k, g)) = ∏ i ∈ Finset.range k, φ (g i) := by
    dsimp only [multiTimeBranchIntegrand, branchAliveStep, φ, τ]
    simp only [hmax, hnot0, hnotj, ↓reduceIte]
    have h_sub (j : Fin m) : w + d j - x = w - x + d j := by ring
    simp_rw [h_sub]
    symm; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_comm]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Finset.prod_pow_eq_pow_sum]
  have hGx_int : Integrable (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦
      multiTimeBranchIntegrand N s₀ w d s' (x, q)) (ν.toMeasure.prod M) :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_multiTimeBranchIntegrand N s₀ w d s').comp
        measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ norm_multiTimeBranchIntegrand_le_one N hs₀ w d hs' (x, q))
  have h_in (k : ℕ) : (∫ g : ℕ → ContinuousBranchingSample,
      multiTimeBranchIntegrand N s₀ w d s' (x, (k, g)) ∂M) = (∫ ω, φ ω ∂P) ^ k := by
    simp_rw [hGx]; exact iIndepFun_infinitePi_prod_integral hφ_m k
  rw [integral_prod _ hGx_int]; simp_rw [h_in]
  exact (TauCeti.Probability.pgf_def id ν.toMeasure (∫ ω, φ ω ∂P)).symm

private lemma multiTimeCount_uN_rec {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) {m : ℕ}
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {s' : Fin m → ℝ} (hs' : ∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (∫ ω, s₀ ^ branchAliveCountLe (N + 1) w ω *
        ∏ j : Fin m, s' j ^ branchAliveCountLe (N + 1) (w + d j) ω
        ∂continuousBranchingMeasure μ ν) =
      Real.exp (-μ * w) * (s₀ * ∫ ω, (∏ j : Fin m, s' j ^ branchAliveCountLe (N + 1) (d j) ω)
          ∂continuousBranchingMeasure μ ν) +
        ∫ x in (0 : ℝ)..w, μ * Real.exp (-μ * (w - x)) * TauCeti.Probability.pgf id ν.toMeasure
          (∫ ω, s₀ ^ branchAliveCountLe N x ω *
            ∏ j : Fin m, s' j ^ branchAliveCountLe N (x + d j) ω
            ∂continuousBranchingMeasure μ ν) := by
  let P := continuousBranchingMeasure μ ν
  let Q := ν.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  have := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  have := isProbabilityMeasure_expMeasure hμ
  let G := multiTimeBranchIntegrand N s₀ w d s'
  let K : ℝ → ℝ := fun x ↦ ∫ q : ℕ × (ℕ → ContinuousBranchingSample), G (x, q) ∂Q
  let Ψ : ℝ × ℕ × (ℕ → ContinuousBranchingSample) → ℝ := fun p ↦
    ∏ j : Fin m, s' j ^ branchAliveStep N (d j) p.1 p.2.1 p.2.2
  have hΨ_meas : Measurable Ψ :=
    Finset.measurable_prod _ fun j _ ↦ measurable_const.pow (measurable_branchAliveStep N (d j))
  have hΨ_bnd : ∀ p, ‖Ψ p‖ ≤ 1 := fun p ↦ by
    have h := prod_pow_mem_Icc hs' fun j ↦ branchAliveStep N (d j) p.1 p.2.1 p.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  let H : ℝ → ℝ := fun y ↦ ∫ q : ℕ × (ℕ → ContinuousBranchingSample), Ψ (y, q) ∂Q
  have hK_meas : Measurable K :=
    (StronglyMeasurable.integral_prod_right
      (f := fun x q ↦ multiTimeBranchIntegrand N s₀ w d s' (x, q))
      (measurable_multiTimeBranchIntegrand N s₀ w d s').stronglyMeasurable).measurable
  have hK_bnd : ∀ x, ‖K x‖ ≤ 1 := fun x ↦
    (norm_integral_le_of_norm_le_const (Eventually.of_forall fun q ↦
      norm_multiTimeBranchIntegrand_le_one N hs₀ w d hs' (x, q))).trans_eq (by simp)
  have hH_meas : Measurable H :=
    (StronglyMeasurable.integral_prod_right (f := fun y q ↦ Ψ (y, q))
      hΨ_meas.stronglyMeasurable).measurable
  have hH_bnd : ∀ y, ‖H y‖ ≤ 1 := fun y ↦
    (norm_integral_le_of_norm_le_const (Eventually.of_forall fun q ↦ hΨ_bnd (y, q))).trans_eq
      (by simp)
  have hH_int_exp : ∫ y, H y ∂expMeasure μ =
      ∫ ω, (∏ j : Fin m, s' j ^ branchAliveCountLe (N + 1) (d j) ω) ∂P := by
    have hΨ_int : Integrable Ψ ((expMeasure μ).prod Q) :=
      (integrable_const (1 : ℝ)).mono' hΨ_meas.aestronglyMeasurable (Eventually.of_forall hΨ_bnd)
    rw [← integral_prod Ψ hΨ_int, ← map_branchSplitRoot_continuousBranchingMeasure hμ ν,
      integral_map measurable_branchSplitRoot.aemeasurable hΨ_meas.aestronglyMeasurable]; rfl
  have h_Ioi : ∀ x ∈ Set.Ioi w, K x = s₀ * H (x - w) := fun x (hx : w < x) ↦ by
    have hcond_w : 0 ≤ w ∧ w < max x 0 := ⟨hw, (max_eq_left (hw.trans hx.le)).symm ▸ hx⟩
    have hGx : (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦ G (x, q)) =
        fun q ↦ s₀ * Ψ (x - w, q) := by
      ext q; dsimp only [G, multiTimeBranchIntegrand, Ψ]
      have h0 : branchAliveStep N w x q.1 q.2 = 1 := by
        dsimp only [branchAliveStep]; simp [hcond_w]
      rw [h0, pow_one]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
        rw [branchAliveStep_shift_eq_of_lt hw (hd j) hx]
    dsimp only [K, H]; rw [hGx, integral_const_mul]
  have hcomp : (fun ω ↦ s₀ ^ branchAliveCountLe (N + 1) w ω *
      ∏ j : Fin m, s' j ^ branchAliveCountLe (N + 1) (w + d j) ω) =
      fun ω ↦ G (branchSplitRoot ω) := rfl
  have hG_int : Integrable G ((expMeasure μ).prod Q) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_multiTimeBranchIntegrand N s₀ w d s').aestronglyMeasurable
      (Eventually.of_forall (norm_multiTimeBranchIntegrand_le_one N hs₀ w d hs'))
  rw [hcomp, ← integral_map measurable_branchSplitRoot.aemeasurable
      (measurable_multiTimeBranchIntegrand N s₀ w d s').aestronglyMeasurable,
    map_branchSplitRoot_continuousBranchingMeasure hμ ν, integral_prod G hG_int]
  change ∫ x, K x ∂expMeasure μ = _
  rw [integral_expMeasure_Iic_add_Ioi hμ hw hK_meas hK_bnd hH_meas hH_bnd
    (G_Iic := fun τ ↦ TauCeti.Probability.pgf id ν.toMeasure
      (∫ ω, s₀ ^ branchAliveCountLe N τ ω *
        ∏ j : Fin m, s' j ^ branchAliveCountLe N (τ + d j) ω ∂P))
    (fun x hx ↦ multiTimeBranchIntegrand_Ioc hμ ν N hs₀ hd hs' hx) h_Ioi, hH_int_exp]

private lemma tendsto_integral_prod_pow_branchAliveCountLe {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {k : ℕ} {r : Fin k → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) (τ : Fin k → ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (∏ i : Fin k, r i ^ branchAliveCountLe N (τ i) ω)
        ∂continuousBranchingMeasure μ ν)
      atTop
      (𝓝 (∫ ω, (∏ i : Fin k, r i ^ continuousBranchingCount (τ i) ω)
        ∂continuousBranchingMeasure μ ν)) := by
  let P := continuousBranchingMeasure μ ν
  have := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (Finset.measurable_prod _ fun i _ ↦ measurable_const.pow
      (measurable_branchAliveCountLe N (τ i))).aestronglyMeasurable)
    (integrable_const 1) (fun N ↦ Eventually.of_forall fun ω ↦ by
      have h := prod_pow_mem_Icc hr fun i ↦ branchAliveCountLe N (τ i) ω
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2) ?_
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin k, Tendsto (fun N ↦ branchAliveCountLe N (τ i) ω)
      atTop (𝓝 (continuousBranchingCount (τ i) ω)) :=
    ae_all_iff.mpr fun i ↦ tendsto_branchAliveCountLe_ae hμ ν hν (τ i)
  filter_upwards [hae] with ω hω
  exact tendsto_finsetProd _ fun i _ ↦
    (continuous_of_discreteTopology (f := fun n : ℕ ↦ r i ^ n)).tendsto _ |>.comp (hω i)

private lemma multiTimeCount_renewal_eq {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {m : ℕ}
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {s' : Fin m → ℝ} (hs' : ∀ j, s' j ∈ Set.Icc (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) :
    ∫ ω, s₀ ^ continuousBranchingCount v ω *
        ∏ j : Fin m, s' j ^ continuousBranchingCount (v + d j) ω
        ∂continuousBranchingMeasure μ ν =
      continuousBranchingPGF μ ν v
        (s₀ * ∫ ω, (∏ j : Fin m, s' j ^ continuousBranchingCount (d j) ω)
          ∂continuousBranchingMeasure μ ν) := by
  let P := continuousBranchingMeasure μ ν
  let f := TauCeti.Probability.pgf id ν.toMeasure
  have := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  let uN : ℕ → ℝ → ℝ := fun N w ↦
    ∫ ω, s₀ ^ branchAliveCountLe N w ω *
      ∏ j : Fin m, s' j ^ branchAliveCountLe N (w + d j) ω ∂P
  let u : ℝ → ℝ := fun w ↦
    ∫ ω, s₀ ^ continuousBranchingCount w ω *
      ∏ j : Fin m, s' j ^ continuousBranchingCount (w + d j) ω ∂P
  let cN : ℕ → ℝ := fun N ↦
    s₀ * ∫ ω, (∏ j : Fin m, s' j ^ branchAliveCountLe (N + 1) (d j) ω) ∂P
  let c : ℝ := s₀ * ∫ ω, (∏ j : Fin m, s' j ^ continuousBranchingCount (d j) ω) ∂P
  have huN_meas (N : ℕ) : Measurable (uN N) :=
    (StronglyMeasurable.integral_prod_right (f := fun (w : ℝ) (ω : ContinuousBranchingSample) ↦
      s₀ ^ branchAliveCountLe N w ω * ∏ j : Fin m, s' j ^ branchAliveCountLe N (w + d j) ω)
      ((measurable_const.pow (measurable_uncurry_branchAliveCountLe N)).mul
        (Finset.measurable_prod _ fun j _ ↦ measurable_const.pow
          ((measurable_uncurry_branchAliveCountLe N).comp
            ((measurable_fst.add measurable_const).prodMk measurable_snd)))).stronglyMeasurable
      ).measurable
  have huN_mem (N : ℕ) (w : ℝ) : uN N w ∈ Set.Icc (0 : ℝ) 1 :=
    integral_mem_Icc ((measurable_const.pow (measurable_branchAliveCountLe N w)).mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_const.pow
        (measurable_branchAliveCountLe N (w + d j))))
      fun ω ↦ mul_prod_pow_mem_Icc hs₀ hs' _ _
  have hu_meas : Measurable u :=
    (StronglyMeasurable.integral_prod_right (f := fun (w : ℝ) (ω : ContinuousBranchingSample) ↦
      s₀ ^ continuousBranchingCount w ω *
        ∏ j : Fin m, s' j ^ continuousBranchingCount (w + d j) ω)
      ((measurable_const.pow measurable_uncurry_continuousBranchingCount).mul
        (Finset.measurable_prod _ fun j _ ↦ measurable_const.pow
          (measurable_uncurry_continuousBranchingCount.comp
            ((measurable_fst.add measurable_const).prodMk measurable_snd)))).stronglyMeasurable
      ).measurable
  have hu_mem (w : ℝ) : u w ∈ Set.Icc (0 : ℝ) 1 :=
    integral_mem_Icc ((measurable_const.pow (measurable_continuousBranchingCount w)).mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_const.pow
        (measurable_continuousBranchingCount (w + d j))))
      fun ω ↦ mul_prod_pow_mem_Icc hs₀ hs' _ _
  have huN_lim (w : ℝ) : Tendsto (fun N : ℕ ↦ uN N w) atTop (𝓝 (u w)) := by
    let r : Fin (m + 1) → ℝ := Fin.cons s₀ s'
    let τ : Fin (m + 1) → ℝ := Fin.cons w fun j ↦ w + d j
    have hr : ∀ i : Fin (m + 1), r i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i ↦ by cases i using Fin.cases with | zero => exact hs₀ | succ j => exact hs' j
    have hlim := tendsto_integral_prod_pow_branchAliveCountLe hμ ν hν hr τ
    have hL : (fun N ↦ uN N w) = fun N ↦ ∫ ω,
        (∏ i : Fin (m + 1), r i ^ branchAliveCountLe N (τ i) ω) ∂P := by
      ext N; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [r, τ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hR : u w = ∫ ω, (∏ i : Fin (m + 1), r i ^ continuousBranchingCount (τ i) ω) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [r, τ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hL, hR]; exact hlim
  have hcN_lim : Tendsto cN atTop (𝓝 c) :=
    tendsto_const_nhds.mul
      ((tendsto_integral_prod_pow_branchAliveCountLe hμ ν hν hs' d).comp
        (tendsto_add_atTop_nat 1))
  have hu_rec {w : ℝ} (hw : 0 ≤ w) :
      u w = Real.exp (-μ * w) * c + ∫ x in (0 : ℝ)..w, μ * Real.exp (-μ * (w - x)) * f (u x) := by
    have h_rhs : Tendsto (fun N : ℕ ↦ Real.exp (-μ * w) * cN N +
        ∫ x in (0 : ℝ)..w, μ * Real.exp (-μ * (w - x)) * f (uN N x)) atTop
        (𝓝 (Real.exp (-μ * w) * c +
          ∫ x in (0 : ℝ)..w, μ * Real.exp (-μ * (w - x)) * f (u x))) := by
      have hm_exp : Measurable fun x : ℝ ↦ μ * Real.exp (-μ * (w - x)) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).measurable
      refine (tendsto_const_nhds.mul hcN_lim).add
        (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ μ) (Eventually.of_forall fun N ↦
            (hm_exp.mul ((measurable_pgf_id ν).comp (huN_meas N))).aestronglyMeasurable)
          (Eventually.of_forall fun N ↦ Eventually.of_forall fun x hx ↦ by
            rw [uIoc_of_le hw] at hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hμ (Real.exp_pos _))]
            have hexp_le : Real.exp (-μ * (w - x)) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sub_nonneg.mpr hx.2))
            calc μ * Real.exp (-μ * (w - x)) * |f (uN N x)|
                ≤ μ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hμ.le)
                  (abs_pgf_id_le_one ν (huN_mem N x)) (abs_nonneg _)
                  (mul_nonneg hμ.le zero_le_one)
              _ = μ := by ring)
          intervalIntegrable_const (Eventually.of_forall fun x _ ↦ tendsto_const_nhds.mul <|
            ((continuousOn_pmf_pgf_Icc ν).continuousWithinAt (hu_mem x)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (huN_lim x)
                (Eventually.of_forall fun N ↦ huN_mem N x))))
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (huN_lim w))
      (h_rhs.congr' (Eventually.of_forall fun N ↦
        (multiTimeCount_uN_rec hμ ν hs₀ hd hs' N hw).symm))
  exact eq_continuousBranchingPGF_of_renewal_eq hμ ν hν hu_meas hu_mem hu_rec hv

private lemma integral_prod_pow_continuousBranchingCount {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ∀ {n : ℕ} {t : Fin (n + 1) → ℝ}, 0 ≤ t 0 → Monotone t →
      ∀ {s : Fin (n + 1) → ℝ}, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        ∫ ω, (∏ i, s i ^ continuousBranchingCount (t i) ω)
            ∂continuousBranchingMeasure μ (@offspringPMF ν_ξ
              (isCriticalInfiniteVarOffspring_iff.mp hoff).1) =
          iteratedBranchingPgf μ ν_ξ t s
  | 0, t, ht0, _, s, hs => by
      have h_prod : (fun ω ↦ ∏ i : Fin (0 + 1), s i ^ continuousBranchingCount (t i) ω) =
          fun ω ↦ s 0 ^ continuousBranchingCount (t 0) ω :=
        funext fun ω ↦ Fin.prod_univ_one _
      rw [h_prod, ← TauCeti.Probability.pgf_def (continuousBranchingCount (t 0))
          (continuousBranchingMeasure μ (@offspringPMF ν_ξ
            (isCriticalInfiniteVarOffspring_iff.mp hoff).1)) (s 0),
        ← continuousBranchingPGF_def,
        continuousBranchingPGF_eq_branchingPgf hμ hoff ht0 (hs 0), iteratedBranchingPgf]
  | n + 1, t, ht0, ht_mono, s, hs => by
      have : IsProbabilityMeasure ν_ξ := (isCriticalInfiniteVarOffspring_iff.mp hoff).1
      have hν : HasFiniteOffspringMean (offspringPMF ν_ξ).toMeasure := by
        rw [offspringPMF_toMeasure]
        exact hasFiniteOffspringMean_of_isCriticalInfiniteVarOffspring hoff
      let d : Fin (n + 1) → ℝ := fun j ↦ t j.succ - t 0
      have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ sub_nonneg.mpr (ht_mono (Fin.zero_le _))
      have hd_mono : Monotone d :=
        fun _ _ hij ↦ sub_le_sub_right (ht_mono (Fin.succ_le_succ_iff.mpr hij)) _
      have h_eq : (fun ω ↦ ∏ i : Fin (n + 2), s i ^ continuousBranchingCount (t i) ω) =
          fun ω ↦ s 0 ^ continuousBranchingCount (t 0) ω *
            ∏ j : Fin (n + 1), s j.succ ^ continuousBranchingCount (t 0 + d j) ω := by
        ext ω; rw [Fin.prod_univ_succ]; congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by simp [d]
      rw [h_eq, multiTimeCount_renewal_eq hμ (offspringPMF ν_ξ) hν (hs 0) hd_nn (fun j ↦ hs j.succ)
        ht0]
      have h_ih := integral_prod_pow_continuousBranchingCount hμ hoff
        (t := d) (hd_nn 0) hd_mono (s := fun j ↦ s j.succ) fun j ↦ hs j.succ
      change continuousBranchingPGF μ (offspringPMF ν_ξ) (t 0)
        (s 0 * ∫ ω, (∏ j : Fin (n + 1), s j.succ ^ continuousBranchingCount (d j) ω)
          ∂continuousBranchingMeasure μ (offspringPMF ν_ξ)) = _
      rw [h_ih]
      have : IsProbabilityMeasure (continuousBranchingMeasure μ (offspringPMF ν_ξ)) :=
        isProbabilityMeasure_continuousBranchingMeasure hμ (offspringPMF ν_ξ)
      have h_inner_mem := integral_mem_Icc (μ := continuousBranchingMeasure μ (offspringPMF ν_ξ))
        (Finset.measurable_prod _ fun j _ ↦
          measurable_const.pow (measurable_continuousBranchingCount (d j)))
        (fun ω ↦ prod_pow_mem_Icc (fun j ↦ hs j.succ) fun j ↦ continuousBranchingCount (d j) ω)
      rw [h_ih] at h_inner_mem
      have hc_mem : s 0 * iteratedBranchingPgf μ ν_ξ d (fun j ↦ s j.succ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hs 0).1 h_inner_mem.1, mul_le_one_of_Icc (hs 0) h_inner_mem⟩
      rw [continuousBranchingPGF_eq_branchingPgf hμ hoff ht0 hc_mem]; rfl

/-- Multi-time finite-dimensional laws of `continuousBranchingCount` coincide with
`markovBranchingFddLaw`. -/
theorem hasLaw_continuousBranchingCount_fdd {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht0 : 0 ≤ t 0) (ht_mono : Monotone t) :
    ProbabilityTheory.HasLaw
      (fun ω (i : Fin (n + 1)) ↦ ProbabilityTheory.continuousBranchingCount (t i) ω)
      (markovBranchingFddLaw μ ν_ξ t)
      (ProbabilityTheory.continuousBranchingMeasure μ
        (@offspringPMF ν_ξ (isCriticalInfiniteVarOffspring_iff.mp hoff).1)) := by
  let X : ContinuousBranchingSample → (Fin (n + 1) → ℕ) :=
    fun ω i ↦ continuousBranchingCount (t i) ω
  have := isProbabilityMeasure_continuousBranchingMeasure hμ
    (@offspringPMF ν_ξ (isCriticalInfiniteVarOffspring_iff.mp hoff).1)
  have := isProbabilityMeasure_markovBranchingFddLaw hμ hoff t
  have hX_meas : Measurable X :=
    measurable_pi_iff.mpr fun i ↦ measurable_continuousBranchingCount (t i)
  refine ⟨hX_meas.aemeasurable,
    eq_of_integral_prod_pow_eq inferInstance inferInstance fun s hs ↦ ?_⟩
  have hf_meas : Measurable (fun x : Fin (n + 1) → ℕ ↦ ∏ i, s i ^ x i) :=
    Finset.measurable_prod _ fun i _ ↦ measurable_const.pow (measurable_pi_apply i)
  rw [integral_map hX_meas.aemeasurable hf_meas.aestronglyMeasurable,
    integral_prod_pow_continuousBranchingCount hμ hoff ht0 ht_mono
      (fun i ↦ ⟨(hs i).1.le, (hs i).2.le⟩),
    integral_prod_pow_markovBranchingFddLaw hμ hoff ht0 ht_mono
      (fun i ↦ ⟨(hs i).1.le, (hs i).2.le⟩)]

end Papers.arxiv_2501_02277
