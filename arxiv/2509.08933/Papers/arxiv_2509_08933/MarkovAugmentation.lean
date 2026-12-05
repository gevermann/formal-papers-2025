module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.Defs
public import PaperLib.Probability.MarkovChain.TrajectoryCoupling
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Augmented Markov Chain Construction and Trajectory Coupling (`arXiv:2509.08933v2`)

Augmented transition state space
$\Omega = \{(s, a, s') : \mu(a \mid s) > 0,\ P(s' \mid s, a) > 0\}$, augmented Markov transition
matrix and kernel, irreducibility, aperiodicity, stationary law
$\rho(s, a, s') = \pi(s)\mu(a \mid s)P(s' \mid s, a)$, dyadic mixing-time decay,
subsampled-to-i.i.d. Dobrushin coupling, product-space domination with independent auxiliary
randomness, and block-length coupling-error bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_08933.AugState`: positive-probability state-action-next-state triples.
- `Papers.arxiv_2509_08933.augTransitionMatrix`,
  `Papers.arxiv_2509_08933.augTransitionMatrix_pow_succ`,
  `Papers.arxiv_2509_08933.isStochasticMatrix_augTransitionMatrix`,
  `Papers.arxiv_2509_08933.isIrreducible_augTransitionMatrix`,
  `Papers.arxiv_2509_08933.isAperiodic_augTransitionMatrix`: transition matrix, $m$-step power
  identity, stochasticity, irreducibility, and aperiodicity.
- `Papers.arxiv_2509_08933.augStationary`, `Papers.arxiv_2509_08933.augTransitionKernel`,
  `Papers.arxiv_2509_08933.augStationaryMeasure`,
  `Papers.arxiv_2509_08933.augStationaryMeasure_real_step`,
  `Papers.arxiv_2509_08933.augStationaryMeasure_real_sa`: stationary distribution, Markov kernel,
  stationary probability measure, and marginal identities.
- `Papers.arxiv_2509_08933.augMixingTime`, `Papers.arxiv_2509_08933.augBlockLen`,
  `Papers.arxiv_2509_08933.augTransitionMatrix_mixingDist_le`,
  `Papers.arxiv_2509_08933.exists_augChain_subsampled_iid_coupling_of_step`,
  `Papers.arxiv_2509_08933.exists_augChain_subsampled_iid_coupling`,
  `Papers.arxiv_2509_08933.measureReal_subsampled_prod_le_iid_prod_add`,
  `Papers.arxiv_2509_08933.measureReal_subsampled_prod_le_iid_prod_add_of_indep`,
  `Papers.arxiv_2509_08933.coupling_error_augBlockLen_le`: dyadic mixing bound, subsampled
  coupling, product-space Fubini domination, and block-length error bound.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 4.1 (`\label{sec:Markov samp}`, lines 378–396)
- Appendix F (`\label{app:Markov}`, lines 1473–1620).

## Formalization notes

`augBlockLen` defines $\tau = \max(\lceil \log(2T/\delta)/\log 2 \rceil \cdot \bar{\tau},\, 1)$,
agreeing with $\lceil \lceil \log(2T/\delta)/\log 2 \rceil \cdot \bar{\tau} \rceil$ whenever
$\bar{\tau} \ge 1$ and ensuring $1 \le \tau$ when $\bar{\tau} = 0$ on singleton chains.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open Filter Finset MeasureTheory ProbabilityTheory

universe u v

namespace Papers.arxiv_2509_08933

/-! ### 1. Augmented Transition State Space `AugState` -/

section AugStateDefs

/-- Augmented transition state space $\Omega = \{(s, a, s') \in S \times A \times S :
\mu(a \mid s) > 0 \wedge P(s' \mid s, a) > 0\}$. -/
@[ext]
structure AugState {S A : Type*} (P : S → A → PMF S) (μ : S → PMF A) where
  /-- Underlying positive-probability triple `(s, a, s')`. -/
  val : S × A × S
  hμ_pos : 0 < (μ val.1 val.2.1).toReal
  hP_pos : 0 < (P val.1 val.2.1 val.2.2).toReal

/-- Decidable equality on `AugState P μ`, inherited from `S × A × S`. -/
scoped instance instDecidableEqAugState {S A : Type*} {P : S → A → PMF S} {μ : S → PMF A}
    [DecidableEq S] [DecidableEq A] : DecidableEq (AugState P μ) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) AugState.ext_iff.symm

/-- Finite type instance on `AugState P μ` via injection into `S × A × S`. -/
scoped instance instFintypeAugState {S A : Type*} {P : S → A → PMF S} {μ : S → PMF A}
    [Fintype S] [Fintype A] : Fintype (AugState P μ) :=
  have : Finite (AugState P μ) := Finite.of_injective AugState.val fun _ _ ↦ AugState.ext
  Fintype.ofFinite (AugState P μ)

/-- Measurable space on `AugState P μ`, pulled back along `AugState.val`. -/
scoped instance instMeasurableSpaceAugState {S A : Type*} {P : S → A → PMF S} {μ : S → PMF A}
    [MeasurableSpace S] [MeasurableSpace A] : MeasurableSpace (AugState P μ) :=
  MeasurableSpace.comap AugState.val inferInstance

scoped instance instMeasurableSingletonClassAugState {S A : Type*} {P : S → A → PMF S}
    {μ : S → PMF A} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    MeasurableSingletonClass (AugState P μ) where
  measurableSet_singleton z := by
    refine ⟨{z.val}, measurableSet_singleton z.val, ?_⟩
    ext w
    simp [AugState.ext_iff]

/-- On a nonempty state space, `AugState P μ` is nonempty. -/
lemma augState_nonempty {S A : Type*} [Nonempty S]
    (P : S → A → PMF S) (μ : S → PMF A) : Nonempty (AugState P μ) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a, ha⟩ := (μ s).support_nonempty
  have hμ : 0 < (μ s a).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha) (PMF.apply_ne_top _ _)
  obtain ⟨s', hs'⟩ := (P s a).support_nonempty
  have hP : 0 < (P s a s').toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hs') (PMF.apply_ne_top _ _)
  exact ⟨⟨(s, a, s'), hμ, hP⟩⟩

scoped instance instNonemptyAugState {S A : Type*} {P : S → A → PMF S} {μ : S → PMF A}
    [Nonempty S] : Nonempty (AugState P μ) :=
  augState_nonempty P μ

/-- The underlying triple projection `AugState.val` is measurable. -/
lemma augState_val_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {P : S → A → PMF S} {μ : S → PMF A} :
    Measurable (AugState.val : AugState P μ → S × A × S) :=
  measurable_iff_comap_le.mpr le_rfl

/-- Characterization of measurability into `AugState P μ` via `AugState.val`. -/
lemma measurable_augState_iff {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] {P : S → A → PMF S} {μ : S → PMF A} (f : Ω → AugState P μ) :
    Measurable f ↔ Measurable (fun ω ↦ (f ω).val) := by
  refine ⟨fun hf ↦ augState_val_measurable.comp hf, fun hf ↦ ?_⟩
  rw [measurable_iff_comap_le] at hf ⊢
  change MeasurableSpace.comap f (MeasurableSpace.comap AugState.val inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact hf

/-- The state-action projection `(z.val.1, z.val.2.1)` on `AugState P μ` is measurable. -/
lemma augState_sa_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {P : S → A → PMF S} {μ : S → PMF A} :
    Measurable (fun z : AugState P μ ↦ (z.val.1, z.val.2.1)) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp augState_val_measurable

/-- The next-state projection `z.val.2.2` on `AugState P μ` is measurable. -/
lemma augState_next_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {P : S → A → PMF S} {μ : S → PMF A} :
    Measurable (fun z : AugState P μ ↦ z.val.2.2) :=
  (measurable_snd.comp measurable_snd).comp augState_val_measurable

/-- Summing a function supported on positive-probability triples over `AugState P μ` equals
summing over all triples `S × A × S`. -/
lemma sum_augState_eq_sum {S A R : Type*} [Fintype S] [Fintype A] [AddCommMonoid R]
    {P : S → A → PMF S} {μ : S → PMF A} (f : S × A × S → R)
    (hf : ∀ z : S × A × S,
      ¬ (0 < (μ z.1 z.2.1).toReal ∧ 0 < (P z.1 z.2.1 z.2.2).toReal) → f z = 0) :
    ∑ v : AugState P μ, f v.val = ∑ z : S × A × S, f z := by
  classical
  let p : S × A × S → Prop := fun z ↦ 0 < (μ z.1 z.2.1).toReal ∧ 0 < (P z.1 z.2.1 z.2.2).toReal
  let e : AugState P μ ≃ {z : S × A × S // p z} :=
    { toFun := fun v ↦ ⟨v.val, v.hμ_pos, v.hP_pos⟩
      invFun := fun z ↦ ⟨z.1, z.2.1, z.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun v ↦ f v.val) (fun z ↦ f z.1) (fun _ ↦ rfl),
    ← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · rfl
  · exact (hf z hz).symm

end AugStateDefs

/-! ### 2. Transition Matrix, Irreducibility, Aperiodicity, and Stationarity -/

section AugChainMatrix

variable {S A : Type*}

/-- Transition matrix of the augmented chain $Z_t = (s_t, a_t, s_{t+1})$ on `AugState P μ`. -/
def augTransitionMatrix [DecidableEq S] (P : S → A → PMF S) (μ : S → PMF A) :
    Matrix (AugState P μ) (AugState P μ) ℝ :=
  Matrix.of fun u v ↦
    if u.val.2.2 = v.val.1 then
      (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
    else 0

lemma augTransitionMatrix_def [DecidableEq S] (P : S → A → PMF S) (μ : S → PMF A) :
    augTransitionMatrix P μ = Matrix.of fun u v ↦
      if u.val.2.2 = v.val.1 then
        (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
      else 0 := (rfl)

@[simp, grind =]
lemma augTransitionMatrix_apply [DecidableEq S] (P : S → A → PMF S) (μ : S → PMF A)
    (u v : AugState P μ) :
    augTransitionMatrix P μ u v =
      if u.val.2.2 = v.val.1 then
        (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
      else 0 := (rfl)

/-- Stationary probability vector $\rho(s, a, s') = \pi(s)\mu(a \mid s)P(s' \mid s, a)$ on
`AugState P μ`. -/
def augStationary [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (v : AugState P μ) : ℝ :=
  stateActionVisitProb P μ hIrr (v.val.1, v.val.2.1) * (P v.val.1 v.val.2.1 v.val.2.2).toReal

lemma augStationary_def [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (v : AugState P μ) :
    augStationary P μ hIrr v =
      stateActionVisitProb P μ hIrr (v.val.1, v.val.2.1) *
        (P v.val.1 v.val.2.1 v.val.2.2).toReal := (rfl)

/-- `augTransitionMatrix P μ` is a row-stochastic matrix. -/
theorem isStochasticMatrix_augTransitionMatrix [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → PMF S) (μ : S → PMF A) :
    IsStochasticMatrix (augTransitionMatrix P μ) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [augTransitionMatrix_apply]
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · exact le_rfl
  · let f : S × A × S → ℝ := fun z ↦
      if u.val.2.2 = z.1 then (μ z.1 z.2.1).toReal * (P z.1 z.2.1 z.2.2).toReal else 0
    have hsum := sum_augState_eq_sum (P := P) (μ := μ) f fun z hz ↦ by
      dsimp only [f]
      split_ifs
      · rcases not_and_or.mp hz with h1 | h2
        · have h1' : (μ z.1 z.2.1).toReal = 0 :=
            le_antisymm (not_lt.mp h1) ENNReal.toReal_nonneg
          simp [h1']
        · have h2' : (P z.1 z.2.1 z.2.2).toReal = 0 :=
            le_antisymm (not_lt.mp h2) ENNReal.toReal_nonneg
          simp [h2']
      · rfl
    simp_rw [augTransitionMatrix_apply]
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp only [f]
    have hinner (s : S) :
        (∑ a : A, ∑ s' : S,
          if u.val.2.2 = s then (μ s a).toReal * (P s a s').toReal else 0) =
          if u.val.2.2 = s then 1 else 0 := by
      split_ifs with hs
      · simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
      · simp
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Exact $(m + 1)$-step transition probability identity for `augTransitionMatrix P μ`. -/
theorem augTransitionMatrix_pow_succ [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A) (m : ℕ) (u v : AugState P μ) :
    ((augTransitionMatrix P μ) ^ (m + 1)) u v =
      ((behaviorStateMatrix P μ) ^ m) u.val.2.2 v.val.1 *
        (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal := by
  induction m generalizing v with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Matrix.one_apply, augTransitionMatrix_apply]
    split_ifs <;> ring
  | succ m ih =>
    rw [pow_succ (augTransitionMatrix P μ) (m + 1), Matrix.mul_apply]
    simp_rw [ih, augTransitionMatrix_apply]
    let f : S × A × S → ℝ := fun z ↦
      ((behaviorStateMatrix P μ) ^ m) u.val.2.2 z.1 * (μ z.1 z.2.1).toReal *
        (P z.1 z.2.1 z.2.2).toReal *
        (if z.2.2 = v.val.1 then
          (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
        else 0)
    have hsum := sum_augState_eq_sum (P := P) (μ := μ) f fun z hz ↦ by
      dsimp only [f]
      rcases not_and_or.mp hz with h1 | h2
      · have h1' : (μ z.1 z.2.1).toReal = 0 :=
          le_antisymm (not_lt.mp h1) ENNReal.toReal_nonneg
        simp [h1']
      · have h2' : (P z.1 z.2.1 z.2.2).toReal = 0 :=
          le_antisymm (not_lt.mp h2) ENNReal.toReal_nonneg
        simp [h2']
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp only [f]
    have hstep (s : S) (a : A) :
        (∑ s' : S,
          ((behaviorStateMatrix P μ) ^ m) u.val.2.2 s * (μ s a).toReal * (P s a s').toReal *
            (if s' = v.val.1 then
              (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
            else 0)) =
          ((behaviorStateMatrix P μ) ^ m) u.val.2.2 s *
            ((μ s a).toReal * (P s a v.val.1).toReal) *
            ((μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal) := by
      have hterm (s' : S) :
          ((behaviorStateMatrix P μ) ^ m) u.val.2.2 s * (μ s a).toReal * (P s a s').toReal *
            (if s' = v.val.1 then
              (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
            else 0) =
            if s' = v.val.1 then
              ((behaviorStateMatrix P μ) ^ m) u.val.2.2 s *
                ((μ s a).toReal * (P s a s').toReal) *
                ((μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal)
            else 0 := by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, ← behaviorStateMatrix_apply]
    rw [← Matrix.mul_apply, ← pow_succ]
    ring

/-- Irreducibility of the behavior chain lifts to `augTransitionMatrix P μ`. -/
theorem isIrreducible_augTransitionMatrix [Finite S] [Fintype A] [DecidableEq S]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    (augTransitionMatrix P μ).IsIrreducible := by
  classical
  have := Fintype.ofFinite S
  have hStoch := isStochasticMatrix_augTransitionMatrix P μ
  rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]
  intro u v
  obtain ⟨m, _, hm⟩ := hIrr.hasAccess u.val.2.2 v.val.1
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  rw [augTransitionMatrix_pow_succ]
  exact mul_pos (mul_pos hm v.hμ_pos) v.hP_pos

/-- Irreducibility and aperiodicity of the behavior chain lift to aperiodicity of
`augTransitionMatrix P μ`. -/
theorem isAperiodic_augTransitionMatrix [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A)
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic) :
    (augTransitionMatrix P μ).IsAperiodic := by
  have hStochB := isStochasticMatrix_behaviorStateMatrix P μ
  rw [Matrix.isAperiodic_iff]
  intro z
  obtain ⟨m, _, hm⟩ := hIrr.hasAccess z.val.2.2 z.val.1
  obtain ⟨N₀, hN₀⟩ := (Matrix.isAperiodic_iff _).mp hAp z.val.1
  refine ⟨m + N₀ + 1, fun k hk ↦ ?_⟩
  have hkm : k - 1 = m + (k - 1 - m) := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hpow : 0 < ((behaviorStateMatrix P μ) ^ (k - 1)) z.val.2.2 z.val.1 := by
    rw [hkm]
    exact Matrix.pow_apply_add_pos_of_pos hStochB.nonneg hm (hN₀ (k - 1 - m) (by omega))
  rw [hk_eq, augTransitionMatrix_pow_succ]
  exact mul_pos (mul_pos hpow z.hμ_pos) z.hP_pos

/-- `augStationary P μ hIrr` is a finite probability distribution on `AugState P μ`. -/
theorem isProbDist_augStationary [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    IsProbDist (augStationary P μ hIrr) := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [augStationary_def, stateActionVisitProb_def]
    exact mul_nonneg (mul_nonneg ((isProbDist_behaviorStationary P μ hIrr).nonneg v.val.1)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · let f : S × A × S → ℝ := fun z ↦
      stateActionVisitProb P μ hIrr (z.1, z.2.1) * (P z.1 z.2.1 z.2.2).toReal
    have hsum := sum_augState_eq_sum (P := P) (μ := μ) f fun z hz ↦ by
      dsimp only [f]
      rcases not_and_or.mp hz with h1 | h2
      · have h1' : (μ z.1 z.2.1).toReal = 0 :=
          le_antisymm (not_lt.mp h1) ENNReal.toReal_nonneg
        simp [stateActionVisitProb_def, h1']
      · have h2' : (P z.1 z.2.1 z.2.2).toReal = 0 :=
          le_antisymm (not_lt.mp h2) ENNReal.toReal_nonneg
        simp [h2']
    simp_rw [augStationary_def]
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp only [f]
    simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, ← Fintype.sum_prod_type]
    exact sum_stateActionVisitProb P μ hIrr

/-- `augStationary P μ hIrr` is stationary for `augTransitionMatrix P μ`. -/
theorem isStationaryMeasure_augTransitionMatrix [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] (P : S → A → PMF S) (μ : S → PMF A)
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    IsStationaryMeasure (augTransitionMatrix P μ) (augStationary P μ hIrr) := by
  rw [isStationaryMeasure_iff]
  ext v
  simp only [Matrix.vecMul, dotProduct, augStationary_def, augTransitionMatrix_apply]
  let f : S × A × S → ℝ := fun z ↦
    (stateActionVisitProb P μ hIrr (z.1, z.2.1) * (P z.1 z.2.1 z.2.2).toReal) *
      (if z.2.2 = v.val.1 then
        (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
      else 0)
  have hsum := sum_augState_eq_sum (P := P) (μ := μ) f fun z hz ↦ by
    dsimp only [f]
    rcases not_and_or.mp hz with h1 | h2
    · have h1' : (μ z.1 z.2.1).toReal = 0 :=
        le_antisymm (not_lt.mp h1) ENNReal.toReal_nonneg
      simp [stateActionVisitProb_def, h1']
    · have h2' : (P z.1 z.2.1 z.2.2).toReal = 0 :=
        le_antisymm (not_lt.mp h2) ENNReal.toReal_nonneg
      simp [h2']
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  dsimp only [f]
  have hinner (s : S) (a : A) :
      (∑ s' : S,
        stateActionVisitProb P μ hIrr (s, a) * (P s a s').toReal *
          (if s' = v.val.1 then
            (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
          else 0)) =
        behaviorStationary P μ hIrr s * ((μ s a).toReal * (P s a v.val.1).toReal) *
          ((μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal) := by
    have hterm (s' : S) :
        stateActionVisitProb P μ hIrr (s, a) * (P s a s').toReal *
          (if s' = v.val.1 then
            (μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal
          else 0) =
          if s' = v.val.1 then
            behaviorStationary P μ hIrr s * ((μ s a).toReal * (P s a s').toReal) *
              ((μ v.val.1 v.val.2.1).toReal * (P v.val.1 v.val.2.1 v.val.2.2).toReal)
          else 0 := by
      rw [stateActionVisitProb_def]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, ← behaviorStateMatrix_apply]
  have hstat := congrFun ((isStationaryMeasure_iff _ _).mp
    (isStationaryMeasure_behaviorStationary P μ hIrr)) v.val.1
  simp only [Matrix.vecMul, dotProduct] at hstat
  rw [hstat, stateActionVisitProb_def]
  ring

/-- The unique unichain stationary distribution of `augTransitionMatrix P μ` equals
`augStationary P μ hIrr`. -/
theorem stationary_augTransitionMatrix_eq [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) (μ : S → PMF A)
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    ((isIrreducible_augTransitionMatrix P μ hIrr).isUnichain
      (isStochasticMatrix_augTransitionMatrix P μ)).stationary =
      augStationary P μ hIrr := by
  have : Nonempty (AugState P μ) := augState_nonempty P μ
  exact (((isIrreducible_augTransitionMatrix P μ hIrr).isUnichain
    (isStochasticMatrix_augTransitionMatrix P μ)).eq_stationary
    (isProbDist_augStationary P μ hIrr)
    (isStationaryMeasure_augTransitionMatrix P μ hIrr)).symm

/-- Canonical Markov transition kernel on `AugState P μ` induced by `augTransitionMatrix P μ`. -/
def augTransitionKernel [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) : Kernel (AugState P μ) (AugState P μ) :=
  Matrix.rowStochastic.toKernel (isStochasticMatrix_augTransitionMatrix P μ).toRowStochastic

lemma augTransitionKernel_def [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) :
    augTransitionKernel P μ =
      Matrix.rowStochastic.toKernel (isStochasticMatrix_augTransitionMatrix P μ).toRowStochastic :=
  (rfl)

scoped instance instIsMarkovKernelAugTransitionKernel [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) :
    IsMarkovKernel (augTransitionKernel P μ) := by
  rw [augTransitionKernel_def]
  infer_instance

@[simp, grind =]
lemma augTransitionKernel_apply_singleton_toReal [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (u v : AugState P μ) :
    (augTransitionKernel P μ u {v}).toReal = augTransitionMatrix P μ u v := by
  rw [augTransitionKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_apply]

/-- Canonical stationary probability measure $\rho$ on `AugState P μ`. -/
def augStationaryMeasure [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSpace A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    Measure (AugState P μ) :=
  (isProbDist_augStationary P μ hIrr).toPMF.toMeasure

lemma augStationaryMeasure_def [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSpace A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    augStationaryMeasure P μ hIrr = (isProbDist_augStationary P μ hIrr).toPMF.toMeasure := (rfl)

scoped instance instIsProbabilityMeasureAugStationaryMeasure [Fintype S] [Fintype A]
    [Nonempty S] [DecidableEq S] [MeasurableSpace S] [MeasurableSpace A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    IsProbabilityMeasure (augStationaryMeasure P μ hIrr) := by
  rw [augStationaryMeasure_def]
  infer_instance

@[simp, grind =]
lemma augStationaryMeasure_real_singleton [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (v : AugState P μ) :
    (augStationaryMeasure P μ hIrr).real {v} = augStationary P μ hIrr v := by
  rw [augStationaryMeasure_def, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v), IsProbDist.toPMF_apply,
    ENNReal.toReal_ofReal ((isProbDist_augStationary P μ hIrr).nonneg v)]

/-- Exact joint transition mass $\rho(\{(s, a, s')\}) = \lambda(s, a) P(s' \mid s, a)$. -/
theorem augStationaryMeasure_real_step [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (sa : S × A) (s' : S) :
    (augStationaryMeasure P μ hIrr).real
        {z : AugState P μ | (z.val.1, z.val.2.1) = sa ∧ z.val.2.2 = s'} =
      stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal := by
  by_cases hpos : 0 < (μ sa.1 sa.2).toReal ∧ 0 < (P sa.1 sa.2 s').toReal
  · let z₀ : AugState P μ := ⟨(sa.1, sa.2, s'), hpos.1, hpos.2⟩
    have hset :
        {z : AugState P μ | (z.val.1, z.val.2.1) = sa ∧ z.val.2.2 = s'} = {z₀} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, AugState.ext_iff, Prod.ext_iff, z₀]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hset, augStationaryMeasure_real_singleton, augStationary_def]
  · have hset :
        {z : AugState P μ | (z.val.1, z.val.2.1) = sa ∧ z.val.2.2 = s'} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      apply hpos
      have hz1 : z.val.1 = sa.1 := congrArg Prod.fst h1
      have hz2 : z.val.2.1 = sa.2 := congrArg Prod.snd h1
      refine ⟨?_, ?_⟩
      · simpa [hz1, hz2] using z.hμ_pos
      · simpa [hz1, hz2, h2] using z.hP_pos
    rw [hset, measureReal_empty]
    rcases not_and_or.mp hpos with h1 | h2
    · have h1' : (μ sa.1 sa.2).toReal = 0 := le_antisymm (not_lt.mp h1) ENNReal.toReal_nonneg
      simp [stateActionVisitProb_def, h1']
    · have h2' : (P sa.1 sa.2 s').toReal = 0 := le_antisymm (not_lt.mp h2) ENNReal.toReal_nonneg
      simp [h2']

/-- Exact state-action marginal mass $\rho(\{z : (s, a) = \mathrm{sa}\}) = \lambda(\mathrm{sa})$.
-/
theorem augStationaryMeasure_real_sa [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (sa : S × A) :
    (augStationaryMeasure P μ hIrr).real {z : AugState P μ | (z.val.1, z.val.2.1) = sa} =
      stateActionVisitProb P μ hIrr sa := by
  have hunion : {z : AugState P μ | (z.val.1, z.val.2.1) = sa} =
      ⋃ s' ∈ (Finset.univ : Finset S),
        {z : AugState P μ | (z.val.1, z.val.2.1) = sa ∧ z.val.2.2 = s'} := by
    ext z
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset S)
      (fun s' ↦ {z : AugState P μ | (z.val.1, z.val.2.1) = sa ∧ z.val.2.2 = s'}) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne (hz₁.2.symm.trans hz₂.2)
  have hmeas : ∀ s' ∈ (Finset.univ : Finset S),
      MeasurableSet {z : AugState P μ | (z.val.1, z.val.2.1) = sa ∧ z.val.2.2 = s'} := by
    intro s' _
    exact (augState_sa_measurable (measurableSet_singleton sa)).inter
      (augState_next_measurable (measurableSet_singleton s'))
  rw [hunion, measureReal_biUnion_finset hdisj hmeas]
  simp_rw [augStationaryMeasure_real_step, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

end AugChainMatrix

/-! ### 3. Mixing-Time Bound, Coupling, and Product-Space Domination -/

section MixingAndCoupling

/-- Equivalence between `ProbabilityTheory.mixingDist` and `Matrix.maxTvDist` on nonempty
finite state spaces. -/
theorem mixingDist_eq_maxTvDist {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) :
    ProbabilityTheory.mixingDist A μ t = A.maxTvDist μ t := by
  refine le_antisymm ?_ ?_
  · rw [ProbabilityTheory.mixingDist_le_iff (Matrix.maxTvDist_nonneg A μ t)]
    intro x
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (fun y : V ↦ tvDistVec ((A ^ t) y) μ) (Finset.mem_univ x)
  · rw [Matrix.maxTvDist_eq_sup']
    exact Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦
      ProbabilityTheory.tvDistVec_pow_le_mixingDist A μ t x

/-- Equivalence between `ProbabilityTheory.mixingTime` and `Matrix.mixingTime` on nonempty
finite state spaces. -/
theorem mixingTime_eq_matrixMixingTime {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (μ : V → ℝ) (ε : ℝ) :
    ProbabilityTheory.mixingTime A μ ε = A.mixingTime μ ε := by
  simp only [ProbabilityTheory.mixingTime_def, Matrix.mixingTime_def, mixingDist_eq_maxTvDist]

variable {S A : Type*}

/-- Mixing time $\bar{\tau} = t_{\mathrm{mix}}(1/4)$ of the augmented Markov chain. -/
def augMixingTime [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible) : ℕ :=
  ProbabilityTheory.mixingTime (augTransitionMatrix P μ) (augStationary P μ hIrr) (1 / 4)

lemma augMixingTime_def [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    augMixingTime P μ hIrr =
      ProbabilityTheory.mixingTime (augTransitionMatrix P μ) (augStationary P μ hIrr) (1 / 4) :=
  (rfl)

/-- Subsampling block length $\tau = \max(\lceil \log(2T / \delta) / \log 2 \rceil \cdot
\bar{\tau},\, 1)$, guarding against $\bar{\tau} = 0$ on singleton augmented spaces. -/
def augBlockLen [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (T : ℕ) (δ : ℝ) : ℕ :=
  max (Nat.ceil (Real.log (2 * T / δ) / Real.log 2) * augMixingTime P μ hIrr) 1

lemma augBlockLen_def [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (T : ℕ) (δ : ℝ) :
    augBlockLen P μ hIrr T δ =
      max (Nat.ceil (Real.log (2 * T / δ) / Real.log 2) * augMixingTime P μ hIrr) 1 := (rfl)

lemma augBlockLen_pos [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (T : ℕ) (δ : ℝ) : 0 < augBlockLen P μ hIrr T δ :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

private lemma two_le_ceil_log_ratio {T : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 ≤ Nat.ceil (Real.log (2 * T / δ) / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h2lt : (2 : ℝ) < 2 * (T : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  have h1lt : 1 < Real.log (2 * (T : ℝ) / δ) / Real.log 2 := by
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) h2lt
  by_contra! hle
  have hle1 : Nat.ceil (Real.log (2 * (T : ℝ) / δ) / Real.log 2) ≤ 1 := by omega
  have hceil := Nat.ceil_le.mp hle1
  norm_num at hceil
  linarith

lemma augBlockLen_eq_mul_of_one_le [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    [DecidableEq A] (P : S → A → PMF S) (μ : S → PMF A)
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) {T : ℕ} {δ : ℝ}
    (hmix : 1 ≤ augMixingTime P μ hIrr) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    augBlockLen P μ hIrr T δ =
      Nat.ceil (Real.log (2 * T / δ) / Real.log 2) * augMixingTime P μ hIrr := by
  have h2 := two_le_ceil_log_ratio hT hδ0 hδ1
  have hmul : 1 ≤ Nat.ceil (Real.log (2 * T / δ) / Real.log 2) * augMixingTime P μ hIrr := by
    nlinarith
  rw [augBlockLen_def, max_eq_left hmul]

/-- Lower bound `(2 : ℝ) ≤ (augBlockLen P μ hIrr T δ : ℝ)` whenever `1 ≤ augMixingTime P μ hIrr`,
`2 ≤ T`, and `δ ∈ (0, 1)`. -/
lemma two_le_augBlockLen [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    {T : ℕ} {δ : ℝ} (hmix : 1 ≤ augMixingTime P μ hIrr) (hT : 2 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : (2 : ℝ) ≤ (augBlockLen P μ hIrr T δ : ℝ) := by
  have hT1 : 1 ≤ T := by omega
  have h2 := two_le_ceil_log_ratio hT1 hδ0 hδ1
  rw [augBlockLen_eq_mul_of_one_le P μ hIrr hmix hT1 hδ0 hδ1]
  have hnat : 2 ≤ Nat.ceil (Real.log (2 * T / δ) / Real.log 2) * augMixingTime P μ hIrr := by
    nlinarith
  exact_mod_cast hnat

/-- When `AugState P μ` is nontrivial and the behavior chain is irreducible and aperiodic,
`1 ≤ augMixingTime P μ hIrr`. -/
theorem augMixingTime_pos_of_nontrivial [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) (μ : S → PMF A)
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic) [Nontrivial (AugState P μ)] :
    1 ≤ augMixingTime P μ hIrr := by
  have : Nonempty (AugState P μ) := augState_nonempty P μ
  have hStoch := isStochasticMatrix_augTransitionMatrix P μ
  have hIrrA := isIrreducible_augTransitionMatrix P μ hIrr
  have hApA := isAperiodic_augTransitionMatrix P μ hIrr hAp
  have hex : ∃ t : ℕ, mixingDist (augTransitionMatrix P μ) (augStationary P μ hIrr) t ≤ 1 / 4 := by
    rw [← stationary_augTransitionMatrix_eq P μ hIrr]
    exact exists_mixingDist_le_quarter_of_isIrreducible_isAperiodic hStoch hIrrA hApA
  have hmix := mixingDist_mixingTime_le hex
  by_contra! hlt
  have hzero : augMixingTime P μ hIrr = 0 := by omega
  rw [augMixingTime_def] at hzero
  rw [hzero] at hmix
  have hprob := isProbDist_augStationary P μ hIrr
  have hrow (x : AugState P μ) :
      tvDistVec (fun y ↦ ((augTransitionMatrix P μ) ^ 0) x y) (augStationary P μ hIrr) =
        1 - augStationary P μ hIrr x := by
    rw [tvDistVec_apply, pow_zero]
    have hterm (y : AugState P μ) :
        |(1 : Matrix (AugState P μ) (AugState P μ) ℝ) x y - augStationary P μ hIrr y| =
          if y = x then 1 - augStationary P μ hIrr x else augStationary P μ hIrr y := by
      by_cases hy : y = x
      · subst hy
        simp [abs_of_nonneg (sub_nonneg.mpr (hprob.le_one y))]
      · simp [hy, Ne.symm hy, abs_of_nonneg (hprob.nonneg y)]
    simp_rw [hterm]
    have hsum : ∑ y : AugState P μ,
        (if y = x then 1 - augStationary P μ hIrr x else augStationary P μ hIrr y) =
        (1 - augStationary P μ hIrr x) +
          (∑ y : AugState P μ, augStationary P μ hIrr y - augStationary P μ hIrr x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (augStationary P μ hIrr) (Finset.mem_univ x)]
      simp only [ite_true, add_sub_cancel_left]
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [(Finset.mem_erase.mp hy).1]
    rw [hsum, hprob.sum_eq_one]
    ring
  obtain ⟨u, v, huv⟩ := exists_pair_ne (AugState P μ)
  have hu : 1 - augStationary P μ hIrr u ≤ 1 / 4 := by
    rw [← hrow u]
    exact (tvDistVec_pow_le_mixingDist _ _ 0 u).trans hmix
  have hv : 1 - augStationary P μ hIrr v ≤ 1 / 4 := by
    rw [← hrow v]
    exact (tvDistVec_pow_le_mixingDist _ _ 0 v).trans hmix
  have hsum_uv : augStationary P μ hIrr u + augStationary P μ hIrr v ≤ 1 := by
    rw [← hprob.sum_eq_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : 0 ≤ ∑ w ∈ (Finset.univ.erase u).erase v, augStationary P μ hIrr w :=
      Finset.sum_nonneg fun w _ ↦ hprob.nonneg w
    linarith
  linarith

/-- On a subsingleton `AugState P μ`, the augmented kernel mixing distance vanishes identically. -/
theorem kernelMixingDist_aug_one_eq_zero_of_subsingleton [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    [Subsingleton (AugState P μ)] (K : ℕ) :
    kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) K = 0 := by
  refine le_antisymm ((kernelMixingDist_le_iff le_rfl).mpr fun x ↦ ?_)
    (kernelMixingDist_nonneg _ _ _)
  have heq : ((augTransitionKernel P μ ^ K) x) = augStationaryMeasure P μ hIrr := by
    refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    have huniv : ({y} : Set (AugState P μ)) = Set.univ := by
      ext z
      simp [Subsingleton.elim z y]
    rw [huniv, measure_univ, measure_univ]
  rw [heq, tvDist_self, mul_zero]

/-- Exact equality between `kernelMixingDist` and `mixingDist` for the augmented chain. -/
theorem kernelMixingDist_augTransitionKernel_eq [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (t : ℕ) :
    kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) t =
      mixingDist (augTransitionMatrix P μ) (augStationary P μ hIrr) t := by
  rw [augTransitionKernel_def, augStationaryMeasure_def]
  exact kernelMixingDist_toKernel_eq_mixingDist (isStochasticMatrix_augTransitionMatrix P μ)
    (isProbDist_augStationary P μ hIrr) t

/-- Dyadic mixing-time decay `eqn:key_fact_mkv` for the augmented Markov chain:
`mixingDist (augTransitionMatrix P μ) (augStationary P μ hIrr) (ℓ * augMixingTime P μ hIrr) ≤
(1 / 2) ^ ℓ`. -/
theorem augTransitionMatrix_mixingDist_le [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) (μ : S → PMF A)
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic) (ℓ : ℕ) :
    mixingDist (augTransitionMatrix P μ) (augStationary P μ hIrr)
        (ℓ * augMixingTime P μ hIrr) ≤
      (1 / 2 : ℝ) ^ ℓ := by
  have : Nonempty (AugState P μ) := augState_nonempty P μ
  have hStoch := isStochasticMatrix_augTransitionMatrix P μ
  have hIrrA := isIrreducible_augTransitionMatrix P μ hIrr
  have hApA := isAperiodic_augTransitionMatrix P μ hIrr hAp
  have hex : ∃ t : ℕ, mixingDist (augTransitionMatrix P μ) (augStationary P μ hIrr) t ≤ 1 / 4 := by
    rw [← stationary_augTransitionMatrix_eq P μ hIrr]
    exact exists_mixingDist_le_quarter_of_isIrreducible_isAperiodic hStoch hIrrA hApA
  have hstat : ∀ v : AugState P μ,
      ∑ u : AugState P μ, augStationary P μ hIrr u * augTransitionMatrix P μ u v =
        augStationary P μ hIrr v := fun v ↦ by
    simpa [Matrix.vecMul, dotProduct] using
      congrFun ((isStationaryMeasure_iff _ _).mp
        (isStationaryMeasure_augTransitionMatrix P μ hIrr)) v
  rw [augMixingTime_def]
  exact mixingDist_mul_mixingTime_le_two_pow hStoch.nonneg hStoch.row_sum
    (isProbDist_augStationary P μ hIrr).nonneg (isProbDist_augStationary P μ hIrr).sum_eq_one
    hstat hex ℓ

/-- General step-`K` subsampled-to-i.i.d. Dobrushin coupling for the augmented chain
(`thm:coupling`). -/
theorem exists_augChain_subsampled_iid_coupling_of_step {S : Type u} {A : Type v}
    [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (K n : ℕ) :
    let κ := augTransitionKernel P μ
    let ρ := augStationaryMeasure P μ hIrr
    let μ_sub := (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K n)
    let μ_iid := Measure.pi (fun _ : Fin n ↦ ρ)
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (Pmeas : Measure Ω)
      (_ : IsProbabilityMeasure Pmeas) (Z ZTilde : Ω → (Fin n → AugState P μ)),
      Measurable Z ∧ Measurable ZTilde ∧ HasLaw Z μ_sub Pmeas ∧ HasLaw ZTilde μ_iid Pmeas ∧
        Pmeas.real {ω | Z ω ≠ ZTilde ω} ≤
          ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K :=
  exists_subsampledMarkov_iid_coupling (augTransitionKernel P μ)
    (augStationaryMeasure P μ hIrr) K n

/-- Mixing-time specialization of the subsampled-to-i.i.d. Dobrushin coupling (`thm:coupling`)
for the augmented Markov chain. -/
theorem exists_augChain_subsampled_iid_coupling {S : Type u} {A : Type v}
    [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic) (ℓ n : ℕ) :
    let κ := augTransitionKernel P μ
    let ρ := augStationaryMeasure P μ hIrr
    let τ := ℓ * augMixingTime P μ hIrr
    let μ_sub := (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath τ n)
    let μ_iid := Measure.pi (fun _ : Fin n ↦ ρ)
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (Pmeas : Measure Ω)
      (_ : IsProbabilityMeasure Pmeas) (Z ZTilde : Ω → (Fin n → AugState P μ)),
      Measurable Z ∧ Measurable ZTilde ∧ HasLaw Z μ_sub Pmeas ∧ HasLaw ZTilde μ_iid Pmeas ∧
        Pmeas.real {ω | Z ω ≠ ZTilde ω} ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
  have : Nonempty (AugState P μ) := augState_nonempty P μ
  have hStoch := isStochasticMatrix_augTransitionMatrix P μ
  have hIrrA := isIrreducible_augTransitionMatrix P μ hIrr
  have hApA := isAperiodic_augTransitionMatrix P μ hIrr hAp
  have hκ : ∀ u v : AugState P μ,
      (augTransitionKernel P μ u {v}).toReal = augTransitionMatrix P μ u v :=
    augTransitionKernel_apply_singleton_toReal P μ
  have hρ : ∀ v : AugState P μ,
      (augStationaryMeasure P μ hIrr {v}).toReal = (hIrrA.isUnichain hStoch).stationary v := by
    intro v
    rw [stationary_augTransitionMatrix_eq P μ hIrr,
      ← augStationaryMeasure_real_singleton P μ hIrr v, Measure.real_def]
  have hres := exists_subsampledMarkov_iid_coupling_of_isIrreducible_isAperiodic hStoch hIrrA hApA
    (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) hκ hρ ℓ n
  dsimp only at hres ⊢
  rw [stationary_augTransitionMatrix_eq P μ hIrr] at hres
  exact hres

/-- Product-space Fubini domination: coupling a $K$-subsampled augmented trajectory with an
independent auxiliary law $\mu_U$ shifts any measurable event's probability by at most
`(n - 1) * kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) K`. -/
theorem measureReal_subsampled_prod_le_iid_prod_add {S A Θ : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Θ]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (μ_U : Measure Θ) [IsProbabilityMeasure μ_U] (K n : ℕ)
    {E : Set ((Fin n → AugState P μ) × Θ)} (hE : MeasurableSet E) :
    (((TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr)
        (augTransitionKernel P μ)).map (subsampledPath K n)).prod μ_U).real E ≤
      ((Measure.pi fun _ : Fin n ↦ augStationaryMeasure P μ hIrr).prod μ_U).real E +
        ((n - 1 : ℕ) : ℝ) *
          kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) K := by
  let κ := augTransitionKernel P μ
  let ρ := augStationaryMeasure P μ hIrr
  let μ_sub : Measure (Fin n → AugState P μ) :=
    (TauCeti.Probability.markovChainLaw ρ κ).map (subsampledPath K n)
  let μ_iid : Measure (Fin n → AugState P μ) := Measure.pi fun _ : Fin n ↦ ρ
  have hmeas_sub : Measurable (subsampledPath (V := AugState P μ) K n) :=
    measurable_subsampledPath K n
  have _hprob_sub : IsProbabilityMeasure μ_sub :=
    ⟨by rw [Measure.map_apply hmeas_sub MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _hprob_iid : IsProbabilityMeasure μ_iid := inferInstance
  let err : ℝ := ((n - 1 : ℕ) : ℝ) * kernelMixingDist κ ρ K
  have herr : 0 ≤ err := mul_nonneg (Nat.cast_nonneg _) (kernelMixingDist_nonneg κ ρ K)
  have hslice (θ : Θ) :
      μ_sub ((fun x ↦ (x, θ)) ⁻¹' E) ≤ μ_iid ((fun x ↦ (x, θ)) ⁻¹' E) + ENNReal.ofReal err := by
    have hEθ : MeasurableSet ((fun x ↦ (x, θ)) ⁻¹' E) := measurable_prodMk_right hE
    have hreal := measureReal_subsampledMarkov_le_iid_add κ ρ K n hEθ
    have h_of : ENNReal.ofReal (μ_sub.real ((fun x ↦ (x, θ)) ⁻¹' E)) ≤
        ENNReal.ofReal (μ_iid.real ((fun x ↦ (x, θ)) ⁻¹' E) + err) :=
      ENNReal.ofReal_le_ofReal hreal
    rw [Measure.real_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_add ENNReal.toReal_nonneg herr,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h_of
    exact h_of
  have hprod_le : (μ_sub.prod μ_U) E ≤ (μ_iid.prod μ_U) E + ENNReal.ofReal err := by
    rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hE]
    calc ∫⁻ θ, μ_sub ((fun x ↦ (x, θ)) ⁻¹' E) ∂μ_U
        ≤ ∫⁻ θ, (μ_iid ((fun x ↦ (x, θ)) ⁻¹' E) + ENNReal.ofReal err) ∂μ_U :=
          lintegral_mono hslice
      _ = (∫⁻ θ, μ_iid ((fun x ↦ (x, θ)) ⁻¹' E) ∂μ_U) + ∫⁻ _ : Θ, ENNReal.ofReal err ∂μ_U :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ θ, μ_iid ((fun x ↦ (x, θ)) ⁻¹' E) ∂μ_U) + ENNReal.ofReal err := by
          rw [lintegral_const, measure_univ, mul_one]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top (μ_iid.prod μ_U) E, ENNReal.ofReal_ne_top⟩) hprod_le
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal herr, ← Measure.real_def, ← Measure.real_def] at htoReal

/-- Product-space domination on an arbitrary probability space `(Ω, mΩ, Pmeas)` for a stationary
augmented Markov process `Z` and an independent measurable auxiliary variable `U`. -/
theorem measureReal_subsampled_prod_le_iid_prod_add_of_indep {Ω S A Θ : Type*}
    [MeasurableSpace Ω] [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Θ]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (Z : ℕ → Ω → AugState P μ)
    (hZ : HasLaw (fun ω t ↦ Z t ω)
      (TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr)
        (augTransitionKernel P μ)) Pmeas)
    (U : Ω → Θ) (hU : Measurable U) (K n : ℕ)
    (hIndep : IndepFun (fun ω ↦ subsampledPath K n (fun t ↦ Z t ω)) U Pmeas)
    {E : Set ((Fin n → AugState P μ) × Θ)} (hE : MeasurableSet E) :
    Pmeas.real {ω | (subsampledPath K n (fun t ↦ Z t ω), U ω) ∈ E} ≤
      ((Measure.pi fun _ : Fin n ↦ augStationaryMeasure P μ hIrr).prod (Pmeas.map U)).real E +
        ((n - 1 : ℕ) : ℝ) *
          kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) K := by
  let X_sub : Ω → Fin n → AugState P μ := fun ω ↦ subsampledPath K n (fun t ↦ Z t ω)
  have hX_aem : AEMeasurable X_sub Pmeas :=
    (measurable_subsampledPath K n).comp_aemeasurable hZ.aemeasurable
  have hmap_X : Pmeas.map X_sub =
      (TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr)
        (augTransitionKernel P μ)).map (subsampledPath K n) := by
    change Pmeas.map (subsampledPath K n ∘ (fun ω t ↦ Z t ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_subsampledPath K n).aemeasurable
      hZ.aemeasurable, hZ.map_eq]
  have hmap_prod : Pmeas.map (fun ω ↦ (X_sub ω, U ω)) =
      (Pmeas.map X_sub).prod (Pmeas.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_aem hU.aemeasurable).mp hIndep
  have hpre : {ω | (subsampledPath K n (fun t ↦ Z t ω), U ω) ∈ E} =
      (fun ω ↦ (X_sub ω, U ω)) ⁻¹' E := (rfl)
  have hprob_U : IsProbabilityMeasure (Pmeas.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr ‹_›
  rw [hpre, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable (hX_aem.prodMk hU.aemeasurable) hE,
    hmap_prod, hmap_X, ← Measure.real_def]
  exact measureReal_subsampled_prod_le_iid_prod_add P μ hIrr (Pmeas.map U) K n hE

/-- Coupling-error bound `eqn:Bc_bnd` at block size `τ = augBlockLen P μ hIrr T δ`:
`((n - 1 : ℕ) : ℝ) * kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) τ ≤
if augMixingTime P μ hIrr = 0 then 0 else δ / 2`. -/
theorem coupling_error_augBlockLen_le [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (μ : S → PMF A) (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic)
    {T n : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn : n ≤ T / augBlockLen P μ hIrr T δ) :
    let τ := augBlockLen P μ hIrr T δ
    ((n - 1 : ℕ) : ℝ) *
        kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) τ ≤
      if augMixingTime P μ hIrr = 0 then 0 else δ / 2 := by
  intro τ
  split_ifs with hmix0
  · have hnot : ¬ Nontrivial (AugState P μ) := fun _ ↦
      Nat.not_lt_zero _ (lt_of_lt_of_le Nat.zero_lt_one
        (hmix0 ▸ augMixingTime_pos_of_nontrivial P μ hIrr hAp))
    have hsub : Subsingleton (AugState P μ) := not_nontrivial_iff_subsingleton.mp hnot
    rw [kernelMixingDist_aug_one_eq_zero_of_subsingleton, mul_zero]
  · have hmix1 : 1 ≤ augMixingTime P μ hIrr := Nat.pos_of_ne_zero hmix0
    let ℓ : ℕ := Nat.ceil (Real.log (2 * T / δ) / Real.log 2)
    have hτ_pos : 0 < τ := augBlockLen_pos P μ hIrr T δ
    have hτ_eq : τ = ℓ * augMixingTime P μ hIrr :=
      augBlockLen_eq_mul_of_one_le P μ hIrr hmix1 hT hδ0 hδ1
    have hnT : n ≤ T := by
      have hmul := (Nat.le_div_iff_mul_le hτ_pos).mp hn
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * τ := Nat.mul_le_mul_left n hτ_pos
        _ ≤ T := hmul
    have hn_le_T : ((n - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (Nat.sub_le n 1).trans hnT
    have hpow_le : (1 / 2 : ℝ) ^ ℓ ≤ δ / (2 * (T : ℝ)) := by
      have _hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hratio : Real.log (2 * (T : ℝ) / δ) / Real.log 2 ≤ (ℓ : ℝ) := Nat.le_ceil _
      have hlog_le : Real.log (2 * (T : ℝ) / δ) ≤ Real.log ((2 : ℝ) ^ ℓ) := by
        rw [Real.log_pow]
        exact (div_le_iff₀ hlog2).mp hratio
      have h2pow : 2 * (T : ℝ) / δ ≤ (2 : ℝ) ^ ℓ :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
      have hinv := inv_anti₀ (by positivity) h2pow
      rw [inv_div] at hinv
      simpa [one_div, inv_pow] using hinv
    have hmix_le : kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) τ ≤
        (1 / 2 : ℝ) ^ ℓ := by
      rw [kernelMixingDist_augTransitionKernel_eq, hτ_eq]
      exact augTransitionMatrix_mixingDist_le P μ hIrr hAp ℓ
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((n - 1 : ℕ) : ℝ) *
          kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) τ
        ≤ (T : ℝ) * (1 / 2 : ℝ) ^ ℓ :=
          mul_le_mul hn_le_T hmix_le (kernelMixingDist_nonneg _ _ _) (Nat.cast_nonneg T)
      _ ≤ (T : ℝ) * (δ / (2 * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg T)
      _ = δ / 2 := by field_simp [hT_ne]

end MixingAndCoupling

end Papers.arxiv_2509_08933

end
end
