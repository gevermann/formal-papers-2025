module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alankrita Bhatt, Or Ordentlich, Oron Sabag,
   "Optimal Online Bookmaking for Binary Games", arXiv:2501.06923v1,
   https://arxiv.org/abs/2501.06923v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06923.OptimalAlgorithm

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Moments.SubGaussian

/-!
# Monte-Carlo Approximation of the Optimal Binary Bookmaking Algorithm

Section 4 (`\label{sec:montecarlo}`: Algorithm 2 `\label{alg:MonteCarlo}`,
`\label{eq:MonteCarloSum}`, Proposition 1 `\label{prop:MonteCarloConvergence}`, Claim 4
`\label{claim:MinProb}`, and Lemma 1 `\label{lem:SuboptimalLoss}`) of Alankrita Bhatt, Or
Ordentlich, and Oron Sabag, *Optimal Online Bookmaking for Binary Games* (`arXiv:2501.06923`,
`Bookmaking_TIT.tex` lines 723–831).

## Main declarations

- **Parallel Monte-Carlo algorithm**: `mcParallelState`, `mcParallelStrategy`,
  `mcParallelStrategy_mem_Ioo`, `mcParallelStrategy_coe_eq_avg`.
- **Product Bernoulli measure & Hoeffding convergence**: `mcMeasure`, `mc_hoeffding_round`,
  `mc_hoeffding_union`.
- **Minimum probability & suboptimal loss bounds**: `algContinuousStrategy_bounds`,
  `binaryGameLoss_le_of_abs_sub_le`, `mc_suboptimal_loss_prob`.
- **Quantifier discrepancy witness**: `mc_simultaneous_quantifier_counterexample`.

## Source correspondence

In `Bookmaking_TIT.tex` (Section 4, lines 723–831):
- `\label{alg:MonteCarlo}`, `\label{eq:MonteCarloSum}` (lines 742–774): `mcParallelState`,
  `mcParallelStrategy`, `mcParallelStrategy_mem_Ioo`, `mcParallelStrategy_coe_eq_avg`.
- Proposition 1 (`\label{prop:MonteCarloConvergence}`, lines 778–784): `mcMeasure`,
  `mc_hoeffding_round`, `mc_hoeffding_union`.
- Claim 4 (`\label{claim:MinProb}`, lines 791–797): `algContinuousStrategy_bounds`.
- Lemma 1 (`\label{lem:SuboptimalLoss}`, lines 800–826): `binaryGameLoss_le_of_abs_sub_le`,
  `mc_suboptimal_loss_prob`, `mc_simultaneous_quantifier_counterexample`.

## Formalization notes

1. Lemma 1 (`\label{lem:SuboptimalLoss}`, lines 800–805 vs. line 817): line 801 states the loss
   bound "with probability at least $1 - \delta$, for any $q^T \in [0, 1]^T$" (simultaneous across
   all $q^T$), whereas the proof at lines 809–817 fixes $q^T$ before applying Proposition 1 and
   concludes "for any $q^T \in [0, 1]^T$, with probability $1 - \delta$". The pointwise bound holds
   (`mc_suboptimal_loss_prob`), while simultaneous satisfaction across a family of distinct
   sequences under independent Monte-Carlo runs fails even for $T = 2$
   (`mc_simultaneous_quantifier_counterexample`).
2. Line 829 writes $N \ge \frac{T}{2\epsilon^2} \log\left(\frac{2T}{\delta}\right)$ with an extra
   factor of $T$ in the numerator compared to lines 786 and 801, whereas the stated complexity
   $\mathcal{O}(T^{3+2\alpha}\log(T/\delta))$ uses $N \ge \frac{1}{2\epsilon^2}
   \log\left(\frac{2T}{\delta}\right)$; lines 811, 815, 819, and 820 also write $\widehat{r}^N_T$
   for $\widehat{r}^N_t$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.«arxiv_2501_06923»

section MonteCarloAlgorithm

/-- Parallel state table `(a_(j), b_(j))` after `k` steps of the Monte-Carlo bookmaking
algorithm across `N` independent sample trajectories `X : Fin N → Fin T → Bool`. -/
def mcParallelState (T N : ℕ) (X : Fin N → Fin T → Bool) : ℕ → Fin N → ℝ × ℝ
  | 0 => fun _ ↦ ((T : ℝ) + Real.sqrt T, (T : ℝ) + Real.sqrt T)
  | k + 1 => fun j ↦
      if hk : k < T then
        algStateUpdate (T - (k + 1)) (mcParallelState T N X k j) (X j ⟨k, hk⟩)
      else
        mcParallelState T N X k j

@[simp, grind =] lemma mcParallelState_zero (T N : ℕ) (X : Fin N → Fin T → Bool) (j : Fin N) :
    mcParallelState T N X 0 j = ((T : ℝ) + Real.sqrt T, (T : ℝ) + Real.sqrt T) := rfl

lemma mcParallelState_succ_of_lt {T N k : ℕ} (X : Fin N → Fin T → Bool) (hk : k < T)
    (j : Fin N) :
    mcParallelState T N X (k + 1) j =
      algStateUpdate (T - (k + 1)) (mcParallelState T N X k j) (X j ⟨k, hk⟩) := by
  simp [mcParallelState, hk]

/-- Equivalence between the `k`-step parallel Monte-Carlo state (`k ≤ T`) and `algState`
evaluated along the `k`-prefix `takeSeq hk (X j)`. -/
lemma mcParallelState_eq_algState {T N : ℕ} (X : Fin N → Fin T → Bool) :
    ∀ {k : ℕ} (hk : k ≤ T) (j : Fin N),
      mcParallelState T N X k j =
        algState T ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) k (takeSeq hk (X j))
  | 0, _, j => by rw [mcParallelState_zero, algState_zero]
  | k + 1, hk1, j => by
      have hk : k < T := hk1
      have hk_le : k ≤ T := Nat.le_of_succ_le hk1
      have hinit : Fin.init (takeSeq hk1 (X j)) = takeSeq hk_le (X j) := by
        ext i; simp [Fin.init, takeSeq_apply]
      have hlast : (takeSeq hk1 (X j)) (Fin.last k) = X j ⟨k, hk⟩ := by
        rw [takeSeq_apply]; rfl
      rw [mcParallelState_succ_of_lt X hk j, algState_succ, hinit, hlast,
        mcParallelState_eq_algState X hk_le j]

/-- Specialization of `mcParallelState_eq_algState` to round prefixes `seqPrefix (X j) t`. -/
lemma mcParallelState_eq_algState_seqPrefix {T N : ℕ} (X : Fin N → Fin T → Bool)
    (t : Fin T) (j : Fin N) :
    mcParallelState T N X t.1 j =
      algState T ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) t.1 (seqPrefix (X j) t) := by
  rw [seqPrefix_def]; exact mcParallelState_eq_algState X t.2.le j

/-- For `0 < N`, the average of `algOddFromState` across the `N` parallel Monte-Carlo states lies
strictly inside `(0, 1)`. -/
lemma mcParallelAvg_mem_Ioo {T N : ℕ} (hN : 0 < N) (X : Fin N → Fin T → Bool)
    (t : Fin T) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, algOddFromState (T - (t.1 + 1)) (mcParallelState T N X t.1 j) ∈
      Set.Ioo (0 : ℝ) 1 := by
  have hmem : ∀ j : Fin N,
      algOddFromState (T - (t.1 + 1)) (mcParallelState T N X t.1 j) ∈ Set.Ioo (0 : ℝ) 1 :=
    fun j ↦ by
      rw [mcParallelState_eq_algState_seqPrefix X t j]
      exact algOddFromState_algState_sqrt_mem_Ioo t.2 (seqPrefix (X j) t)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj0 : Finset.univ.Nonempty (α := Fin N) := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_pos : 0 <
      ∑ j : Fin N, algOddFromState (T - (t.1 + 1)) (mcParallelState T N X t.1 j) :=
    Finset.sum_pos (fun j _ ↦ (hmem j).1) hj0
  have hsum_lt : (∑ j : Fin N, algOddFromState (T - (t.1 + 1)) (mcParallelState T N X t.1 j)) <
      (N : ℝ) := by
    calc ∑ j : Fin N, algOddFromState (T - (t.1 + 1)) (mcParallelState T N X t.1 j)
        < ∑ _ : Fin N, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hj0 (fun j _ ↦ (hmem j).2)
      _ = (N : ℝ) := by simp
  refine ⟨mul_pos (inv_pos.mpr hNpos) hsum_pos, ?_⟩
  rw [← mul_inv_cancel₀ hNpos.ne', mul_comm (N : ℝ)]
  exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hNpos)

/-- Parallel Monte-Carlo binary house strategy induced by `N` sample trajectories
`X : Fin N → Fin T → Bool`, outputting `1 / 2` at round `0` and averaging the `N` parallel
decisive odds at rounds `0 < t.1` (defaulting to `1 / 2` if `N = 0`). -/
def mcParallelStrategy (T N : ℕ) (X : Fin N → Fin T → Bool) : BinaryStrategy T :=
  fun t _ ↦
    if t.1 = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
    else if hN : N = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
    else
      have hIoo := mcParallelAvg_mem_Ioo (Nat.pos_of_ne_zero hN) X t
      ⟨(N : ℝ)⁻¹ * ∑ j : Fin N, algOddFromState (T - (t.1 + 1)) (mcParallelState T N X t.1 j),
        hIoo.1.le, hIoo.2.le⟩

lemma mcParallelStrategy_def (T N : ℕ) (X : Fin N → Fin T → Bool) :
    mcParallelStrategy T N X = fun t _ ↦
      if t.1 = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
      else if hN : N = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
      else
        have hIoo := mcParallelAvg_mem_Ioo (Nat.pos_of_ne_zero hN) X t
        ⟨(N : ℝ)⁻¹ * ∑ j : Fin N, algOddFromState (T - (t.1 + 1)) (mcParallelState T N X t.1 j),
          hIoo.1.le, hIoo.2.le⟩ := rfl

lemma mcParallelStrategy_zero {T N : ℕ} (hT : 0 < T) (X : Fin N → Fin T → Bool)
    (q : Fin (⟨0, hT⟩ : Fin T).1 → Set.Icc (0 : ℝ) 1) :
    (mcParallelStrategy T N X ⟨0, hT⟩ q : ℝ) = 1 / 2 := by
  rw [mcParallelStrategy_def]; simp

@[simp, grind =] lemma mcParallelStrategy_succ_zero (T N : ℕ) (X : Fin N → Fin (T + 1) → Bool)
    (q : Fin (0 : Fin (T + 1)).1 → Set.Icc (0 : ℝ) 1) :
    (mcParallelStrategy (T + 1) N X 0 q : ℝ) = 1 / 2 :=
  mcParallelStrategy_zero (Nat.succ_pos T) X q

/-- Every odd output by `mcParallelStrategy` lies strictly inside `(0, 1)`. -/
lemma mcParallelStrategy_mem_Ioo {T N : ℕ} (X : Fin N → Fin T → Bool) (t : Fin T)
    (q : Fin t.1 → Set.Icc (0 : ℝ) 1) :
    (mcParallelStrategy T N X t q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mcParallelStrategy_def]
  dsimp only
  split_ifs with ht hN
  · norm_num
  · norm_num
  · exact mcParallelAvg_mem_Ioo (Nat.pos_of_ne_zero hN) X t

/-- For `0 < N`, `mcParallelStrategy` at every round `t : Fin T` equals the empirical average of
`algDecisiveStrategy T` evaluated along the `N` sampled prefixes `seqPrefix (X j) t`. -/
theorem mcParallelStrategy_coe_eq_avg {T N : ℕ} (hN : 0 < N) (X : Fin N → Fin T → Bool)
    (t : Fin T) (q : Fin t.1 → Set.Icc (0 : ℝ) 1) :
    (mcParallelStrategy T N X t q : ℝ) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (algDecisiveStrategy T t (seqPrefix (X j) t) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mcParallelStrategy_def]
  dsimp only
  split_ifs with ht hN0
  · have hT : 0 < T := Nat.zero_lt_of_lt t.2
    have hterm : ∀ j : Fin N, (algDecisiveStrategy T t (seqPrefix (X j) t) : ℝ) = 1 / 2 := by
      intro j
      rcases t with ⟨tval, hlt⟩
      dsimp only at ht
      subst ht
      exact algDecisiveStrategy_zero hT _
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  · exact absurd hN0 hN.ne'
  · dsimp only
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mcParallelState_eq_algState_seqPrefix X t j, algDecisiveStrategy_eq_stateOdd]

end MonteCarloAlgorithm

section MonteCarloConvergence

/-- Joint product Bernoulli probability measure on `N` independent `T`-round binary trajectories
`X : Fin N → Fin T → Bool` with round-`t` success probability `q t`. -/
def mcMeasure (N T : ℕ) (q : Fin T → Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Measure (Fin N → Fin T → Bool) :=
  MeasureTheory.Measure.pi fun _ : Fin N ↦
    MeasureTheory.Measure.pi fun t : Fin T ↦ ProbabilityTheory.bernoulliMeasure true false (q t)

lemma mcMeasure_def (N T : ℕ) (q : Fin T → Set.Icc (0 : ℝ) 1) :
    mcMeasure N T q = MeasureTheory.Measure.pi fun _ : Fin N ↦
      MeasureTheory.Measure.pi fun t : Fin T ↦
        ProbabilityTheory.bernoulliMeasure true false (q t) := rfl

/-- `mcMeasure N T q` is a probability measure for all `N`, `T`, and `q`. -/
instance instIsProbabilityMeasureMcMeasure (N T : ℕ) (q : Fin T → Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (mcMeasure N T q) := by
  rw [mcMeasure_def]
  infer_instance

private lemma measurePreserving_seqPrefix (T : ℕ) (q : Fin T → Set.Icc (0 : ℝ) 1) (t : Fin T) :
    MeasureTheory.MeasurePreserving (fun x : Fin T → Bool ↦ seqPrefix x t)
      (MeasureTheory.Measure.pi fun s : Fin T ↦ ProbabilityTheory.bernoulliMeasure true false (q s))
      (MeasureTheory.Measure.pi fun s : Fin t.1 ↦
        ProbabilityTheory.bernoulliMeasure true false (seqPrefix q t s)) where
  measurable := Measurable.of_discrete
  map_eq := by
    refine (MeasureTheory.Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : (fun x : Fin T → Bool ↦ seqPrefix x t) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : Fin T ↦ if hj : j.1 < t.1 then s ⟨j.1, hj⟩ else Set.univ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, seqPrefix_apply]
      constructor
      · intro hx j
        split_ifs with hj
        · exact hx ⟨j.1, hj⟩
        · exact Set.mem_univ _
      · intro hx i
        have h := hx ⟨i.1, i.2.trans t.2⟩
        simpa [i.2] using h
    rw [MeasureTheory.Measure.map_apply Measurable.of_discrete
      (MeasurableSet.univ_pi hs), hpre, MeasureTheory.Measure.pi_pi]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin T))
      (fun j ↦ j.1 < t.1)]
    have hrest : (∏ j ∈ Finset.univ.filter (fun j : Fin T ↦ ¬ j.1 < t.1),
        (ProbabilityTheory.bernoulliMeasure true false (q j))
          (if hj : j.1 < t.1 then s ⟨j.1, hj⟩ else Set.univ)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
    rw [hrest, mul_one]
    symm
    refine Finset.prod_bij (fun (i : Fin t.1) _ ↦ (⟨i.1, i.2.trans t.2⟩ : Fin T))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ ↦ ?_
    simp [i.2, seqPrefix_apply]

/-- Expectation of each sample trajectory's decisive odd under `mcMeasure N T q` equals
`algContinuousStrategy T t (seqPrefix q t)`. -/
lemma integral_algDecisiveStrategy_mcMeasure {N T : ℕ} (q : Fin T → Set.Icc (0 : ℝ) 1)
    (t : Fin T) (j : Fin N) :
    ∫ X : Fin N → Fin T → Bool, (algDecisiveStrategy T t (seqPrefix (X j) t) : ℝ)
        ∂(mcMeasure N T q) =
      (algContinuousStrategy T t (seqPrefix q t) : ℝ) := by
  rw [mcMeasure_def, algContinuousStrategy_eq_integral]
  have mp1 : MeasureTheory.MeasurePreserving (Function.eval j)
      (MeasureTheory.Measure.pi fun _ : Fin N ↦
        MeasureTheory.Measure.pi fun s : Fin T ↦
          ProbabilityTheory.bernoulliMeasure true false (q s))
      (MeasureTheory.Measure.pi fun s : Fin T ↦
        ProbabilityTheory.bernoulliMeasure true false (q s)) :=
    MeasureTheory.measurePreserving_eval _ j
  have mp := (measurePreserving_seqPrefix T q t).comp mp1
  rw [← mp.map_eq, MeasureTheory.integral_map_of_stronglyMeasurable mp.measurable
    MeasureTheory.StronglyMeasurable.of_discrete]
  rfl

/-- Under `mcMeasure N T q`, the `N` sampled decisive odds at round `t` are mutually
independent random variables. -/
lemma iIndepFun_algDecisiveStrategy_mcMeasure {N T : ℕ} (q : Fin T → Set.Icc (0 : ℝ) 1)
    (t : Fin T) :
    iIndepFun (fun j (X : Fin N → Fin T → Bool) ↦
        (algDecisiveStrategy T t (seqPrefix (X j) t) : ℝ)) (mcMeasure N T q) := by
  rw [mcMeasure_def]
  exact iIndepFun_pi (X := fun _ (x : Fin T → Bool) ↦
      (algDecisiveStrategy T t (seqPrefix x t) : ℝ))
    (fun _ ↦ Measurable.of_discrete.aemeasurable)

/-- Per-round Hoeffding concentration bound for `mcParallelStrategy`: for `0 < N`, `0 ≤ ε`,
and fixed `q : Fin T → Set.Icc (0 : ℝ) 1`, `t : Fin T`, the probability that the Monte-Carlo odd
deviates from `algContinuousStrategy` by at least `ε` is at most `2 * Real.exp (-2 * N * ε ^ 2)`.
-/
theorem mc_hoeffding_round {T N : ℕ} (hN : 0 < N) (q : Fin T → Set.Icc (0 : ℝ) 1) (t : Fin T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (mcMeasure N T q).real
        {X | ε ≤ |(mcParallelStrategy T N X t (seqPrefix q t) : ℝ) -
          (algContinuousStrategy T t (seqPrefix q t) : ℝ)|} ≤
      2 * Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  let μ := mcMeasure N T q
  let m : ℝ := (algContinuousStrategy T t (seqPrefix q t) : ℝ)
  let Y : Fin N → (Fin N → Fin T → Bool) → ℝ :=
    fun j X ↦ (algDecisiveStrategy T t (seqPrefix (X j) t) : ℝ)
  let Z : Fin N → (Fin N → Fin T → Bool) → ℝ := fun j X ↦ Y j X - m
  have hY_indep : iIndepFun Y μ := iIndepFun_algDecisiveStrategy_mcMeasure q t
  have hZ_indep : iIndepFun Z μ :=
    hY_indep.comp (fun _ x ↦ x - m) (fun _ ↦ by fun_prop)
  have hZ_subG : ∀ j : Fin N, HasSubgaussianMGF (Z j) ((1 / 2 : ℝ≥0) ^ 2) μ := fun j ↦ by
    have hm_eq : μ[Y j] = m := integral_algDecisiveStrategy_mcMeasure q t j
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := Y j)
      (a := (0 : ℝ)) (b := 1) Measurable.of_discrete.aemeasurable
      (MeasureTheory.ae_of_all μ fun X ↦ (algDecisiveStrategy T t (seqPrefix (X j) t)).2)
    have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by simp
    rw [hm_eq, hc] at hsg
    exact hsg
  have htail := hZ_indep.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const
    hZ_subG (fun _ : Fin N ↦ (N : ℝ)⁻¹) hε
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_eq : ∀ X : Fin N → Fin T → Bool,
      ∑ j : Fin N, (N : ℝ)⁻¹ * Z j X =
        (mcParallelStrategy T N X t (seqPrefix q t) : ℝ) - m := fun X ↦ by
    simp only [Z, Y]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub,
      ← mcParallelStrategy_coe_eq_avg hN X t (seqPrefix q t), ← mul_assoc,
      inv_mul_cancel₀ hNpos.ne', one_mul]
  have hexp_eq : -ε ^ 2 / (2 * ((((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) *
      ∑ _ : Fin N, ((N : ℝ)⁻¹) ^ 2)) = -2 * (N : ℝ) * ε ^ 2 := by
    have hcoe : (((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [hcoe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simpa only [hsum_eq, hexp_eq] using htail

/-- Uniform union bound across all rounds `t : Fin T` for `mcParallelStrategy`: for `0 < N`,
`0 ≤ ε`, and `q : Fin T → Set.Icc (0 : ℝ) 1`, the probability that any round deviates from
`algContinuousStrategy` by at least `ε` is at most `2 * T * Real.exp (-2 * N * ε ^ 2)`. -/
theorem mc_hoeffding_union {T N : ℕ} (hN : 0 < N) (q : Fin T → Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (mcMeasure N T q).real
        {X | ∃ t : Fin T, ε ≤ |(mcParallelStrategy T N X t (seqPrefix q t) : ℝ) -
          (algContinuousStrategy T t (seqPrefix q t) : ℝ)|} ≤
      2 * (T : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  have hset : {X : Fin N → Fin T → Bool | ∃ t : Fin T,
      ε ≤ |(mcParallelStrategy T N X t (seqPrefix q t) : ℝ) -
        (algContinuousStrategy T t (seqPrefix q t) : ℝ)|} =
      ⋃ t : Fin T, {X : Fin N → Fin T → Bool |
        ε ≤ |(mcParallelStrategy T N X t (seqPrefix q t) : ℝ) -
          (algContinuousStrategy T t (seqPrefix q t) : ℝ)|} := by
    ext X; simp
  rw [hset]
  calc (mcMeasure N T q).real (⋃ t : Fin T, {X |
          ε ≤ |(mcParallelStrategy T N X t (seqPrefix q t) : ℝ) -
            (algContinuousStrategy T t (seqPrefix q t) : ℝ)|})
      ≤ ∑ t : Fin T, (mcMeasure N T q).real {X |
          ε ≤ |(mcParallelStrategy T N X t (seqPrefix q t) : ℝ) -
            (algContinuousStrategy T t (seqPrefix q t) : ℝ)|} :=
        MeasureTheory.measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin T, 2 * Real.exp (-2 * (N : ℝ) * ε ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ mc_hoeffding_round hN q t hε
    _ = 2 * (T : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end MonteCarloConvergence

section SuboptimalLoss

/-- Uniform probability floor and ceiling for `algContinuousStrategy T`: at every round `t : Fin T`
along any bet sequence `q : Fin T → Set.Icc (0 : ℝ) 1`, the continuous optimal odds lie in
`[1 / (T + √T), 1 - 1 / (T + √T)]`. -/
theorem algContinuousStrategy_bounds {T : ℕ} (q : Fin T → Set.Icc (0 : ℝ) 1) (t : Fin T) :
    1 / ((T : ℝ) + Real.sqrt T) ≤ (algContinuousStrategy T t (seqPrefix q t) : ℝ) ∧
      (algContinuousStrategy T t (seqPrefix q t) : ℝ) ≤ 1 - 1 / ((T : ℝ) + Real.sqrt T) := by
  have hT : 0 < T := Nat.zero_lt_of_lt t.2
  let S : ℝ := (T : ℝ) + Real.sqrt T
  have hSpos : 0 < S := by positivity
  let r : ℝ := (algContinuousStrategy T t (seqPrefix q t) : ℝ)
  have hr_ge : 1 / S ≤ r := by
    let q1 : Fin T → Set.Icc (0 : ℝ) 1 := fun s ↦ if h : s.1 < t.1 then q s else 1
    have hpref1 : seqPrefix q1 t = seqPrefix q t := by
      ext i
      simp only [seqPrefix_apply, q1, i.2, ↓reduceDIte]
    have hq1t : (q1 t : ℝ) = 1 := by simp [q1]
    have hle1 : ENNReal.ofReal (q1 t : ℝ) / ENNReal.ofReal r ≤ ENNReal.ofReal S := by
      calc ENNReal.ofReal (q1 t : ℝ) / ENNReal.ofReal r
          = ENNReal.ofReal (q1 t : ℝ) /
              ENNReal.ofReal (algContinuousStrategy T t (seqPrefix q1 t) : ℝ) := by
            rw [hpref1]
        _ ≤ binaryAccumOne (algContinuousStrategy T) q1 := by
            rw [binaryAccumOne_def]
            exact Finset.single_le_sum (f := fun s : Fin T ↦ ENNReal.ofReal (q1 s : ℝ) /
                ENNReal.ofReal (algContinuousStrategy T s (seqPrefix q1 s) : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_univ t)
        _ ≤ binaryGameLoss (algContinuousStrategy T) q1 := by
            rw [binaryGameLoss_def]; exact le_max_right _ _
        _ ≤ ENNReal.ofReal S := binaryGameLoss_algContinuousStrategy_le T q1
    rw [hq1t, ENNReal.ofReal_one] at hle1
    have hr_pos : 0 < r := by
      by_contra hr_le
      have hr0 : r = 0 := le_antisymm (not_lt.mp hr_le) (algContinuousStrategy T t _).2.1
      rw [hr0, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero] at hle1
      exact ENNReal.ofReal_ne_top (top_unique hle1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hr_pos,
      ENNReal.ofReal_le_ofReal_iff hSpos.le] at hle1
    exact (div_le_iff₀ hSpos).mpr (by simpa [mul_comm] using (div_le_iff₀ hr_pos).mp hle1)
  have hr_le : r ≤ 1 - 1 / S := by
    let q0 : Fin T → Set.Icc (0 : ℝ) 1 := fun s ↦ if h : s.1 < t.1 then q s else 0
    have hpref0 : seqPrefix q0 t = seqPrefix q t := by
      ext i
      simp only [seqPrefix_apply, q0, i.2, ↓reduceDIte]
    have hq0t : (q0 t : ℝ) = 0 := by simp [q0]
    have hle0 : ENNReal.ofReal (1 - (q0 t : ℝ)) / ENNReal.ofReal (1 - r) ≤ ENNReal.ofReal S := by
      calc ENNReal.ofReal (1 - (q0 t : ℝ)) / ENNReal.ofReal (1 - r)
          = ENNReal.ofReal (1 - (q0 t : ℝ)) /
              ENNReal.ofReal (1 - (algContinuousStrategy T t (seqPrefix q0 t) : ℝ)) := by
            rw [hpref0]
        _ ≤ binaryAccumZero (algContinuousStrategy T) q0 := by
            rw [binaryAccumZero_def]
            exact Finset.single_le_sum (f := fun s : Fin T ↦ ENNReal.ofReal (1 - (q0 s : ℝ)) /
                ENNReal.ofReal (1 - (algContinuousStrategy T s (seqPrefix q0 s) : ℝ)))
              (fun _ _ ↦ by positivity) (Finset.mem_univ t)
        _ ≤ binaryGameLoss (algContinuousStrategy T) q0 := by
            rw [binaryGameLoss_def]; exact le_max_left _ _
        _ ≤ ENNReal.ofReal S := binaryGameLoss_algContinuousStrategy_le T q0
    rw [hq0t, sub_zero, ENNReal.ofReal_one] at hle0
    have h1r_pos : 0 < 1 - r := by
      by_contra hr_le1
      have h1r0 : 1 - r = 0 := by linarith [(algContinuousStrategy T t (seqPrefix q t)).2.2]
      rw [h1r0, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero] at hle0
      exact ENNReal.ofReal_ne_top (top_unique hle0)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos h1r_pos,
      ENNReal.ofReal_le_ofReal_iff hSpos.le] at hle0
    have h1S : 1 / S ≤ 1 - r :=
      (div_le_iff₀ hSpos).mpr (by simpa [mul_comm] using (div_le_iff₀ h1r_pos).mp hle0)
    linarith
  exact ⟨hr_ge, hr_le⟩

private lemma one_div_one_sub_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 / (1 - x) ≤ 1 + 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  rw [div_le_iff₀ h1x]
  have hsq : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
  linarith

/-- Deterministic perturbation bound: if a binary strategy `rHat` stays within `ε ≤ 1 / (2 * (T +
√T))` of `algContinuousStrategy T` at every round along `q` (`0 < T`), then its game loss against
`q` is at most `(1 + 2 * ε * (T + √T))` times the loss of `algContinuousStrategy T` (and at most
`(1 + 2 * ε * (T + √T)) * (T + √T)`). -/
theorem binaryGameLoss_le_of_abs_sub_le {T : ℕ} (hT : 0 < T) (rHat : BinaryStrategy T)
    (q : Fin T → Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_le : ε ≤ 1 / (2 * ((T : ℝ) + Real.sqrt T)))
    (hclose : ∀ t : Fin T,
      |(rHat t (seqPrefix q t) : ℝ) - (algContinuousStrategy T t (seqPrefix q t) : ℝ)| ≤ ε) :
    binaryGameLoss rHat q ≤
        ENNReal.ofReal (1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) *
          binaryGameLoss (algContinuousStrategy T) q ∧
      ENNReal.ofReal (1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) *
          binaryGameLoss (algContinuousStrategy T) q ≤
        ENNReal.ofReal ((1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) * ((T : ℝ) + Real.sqrt T)) := by
  let S : ℝ := (T : ℝ) + Real.sqrt T
  have hSpos : 0 < S := by positivity
  let x : ℝ := ε * S
  have hx0 : 0 ≤ x := mul_nonneg hε0 hSpos.le
  have hx1 : x ≤ 1 / 2 := by
    calc ε * S ≤ (1 / (2 * S)) * S := mul_le_mul_of_nonneg_right hε_le hSpos.le
      _ = 1 / 2 := by field_simp
  have h1x_pos : 0 < 1 - x := by linarith
  have hinv_le : 1 / (1 - x) ≤ 1 + 2 * x := one_div_one_sub_le_one_add_two_mul hx0 hx1
  have hrBar_bounds : ∀ t : Fin T, 1 / S ≤ (algContinuousStrategy T t (seqPrefix q t) : ℝ) ∧
      (algContinuousStrategy T t (seqPrefix q t) : ℝ) ≤ 1 - 1 / S :=
    algContinuousStrategy_bounds q
  have hrBar_Ioo : ∀ t : Fin T,
      (algContinuousStrategy T t (seqPrefix q t) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun t ↦ by
    have hb := hrBar_bounds t
    exact ⟨lt_of_lt_of_le (div_pos one_pos hSpos) hb.1,
      lt_of_le_of_lt hb.2 (sub_lt_self _ (div_pos one_pos hSpos))⟩
  have hrHat_Ioo : ∀ t : Fin T, (rHat t (seqPrefix q t) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun t ↦ by
    have hb := hrBar_bounds t
    have hdiff := abs_le.mp (hclose t)
    have hlo : 1 / (2 * S) ≤ (rHat t (seqPrefix q t) : ℝ) := by
      have h1 : 1 / S - 1 / (2 * S) = 1 / (2 * S) := by field_simp; ring
      linarith [hb.1, hdiff.1, hε_le]
    have hhi : (rHat t (seqPrefix q t) : ℝ) ≤ 1 - 1 / (2 * S) := by
      have h1 : 1 - 1 / S + 1 / (2 * S) = 1 - 1 / (2 * S) := by field_simp; ring
      linarith [hb.2, hdiff.2, hε_le]
    exact ⟨lt_of_lt_of_le (by positivity) hlo, lt_of_le_of_lt hhi (sub_lt_self _ (by positivity))⟩
  have hterm0 : ∀ t : Fin T,
      (1 - (q t : ℝ)) / (1 - (rHat t (seqPrefix q t) : ℝ)) ≤
        (1 + 2 * x) * ((1 - (q t : ℝ)) / (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ))) :=
    fun t ↦ by
      have h1rBar_ge : 1 / S ≤ 1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ) := by
        linarith [(hrBar_bounds t).2]
      have h1rBar_pos : 0 < 1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ) :=
        sub_pos.mpr (hrBar_Ioo t).2
      have hmul_S : 1 ≤ (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) * S :=
        (div_le_iff₀ hSpos).mp h1rBar_ge
      have hε_bound : ε ≤ (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) * x := by
        calc ε = ε * 1 := (mul_one ε).symm
          _ ≤ ε * ((1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) * S) :=
              mul_le_mul_of_nonneg_left hmul_S hε0
          _ = (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) * x := by dsimp [x]; ring
      have hden_ge : (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) * (1 - x) ≤
          1 - (rHat t (seqPrefix q t) : ℝ) := by
        have hdiff := (abs_le.mp (hclose t)).2
        linarith
      have hden_pos : 0 < (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) * (1 - x) :=
        mul_pos h1rBar_pos h1x_pos
      calc (1 - (q t : ℝ)) / (1 - (rHat t (seqPrefix q t) : ℝ))
          ≤ (1 - (q t : ℝ)) /
              ((1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) * (1 - x)) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr (q t).2.2) hden_pos hden_ge
        _ = (1 / (1 - x)) *
              ((1 - (q t : ℝ)) / (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ))) := by
            field_simp
        _ ≤ (1 + 2 * x) *
              ((1 - (q t : ℝ)) / (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv_le
              (div_nonneg (sub_nonneg.mpr (q t).2.2) h1rBar_pos.le)
  have hterm1 : ∀ t : Fin T,
      (q t : ℝ) / (rHat t (seqPrefix q t) : ℝ) ≤
        (1 + 2 * x) * ((q t : ℝ) / (algContinuousStrategy T t (seqPrefix q t) : ℝ)) := fun t ↦ by
    have hrBar_ge : 1 / S ≤ (algContinuousStrategy T t (seqPrefix q t) : ℝ) :=
      (hrBar_bounds t).1
    have hrBar_pos : 0 < (algContinuousStrategy T t (seqPrefix q t) : ℝ) := (hrBar_Ioo t).1
    have hmul_S : 1 ≤ (algContinuousStrategy T t (seqPrefix q t) : ℝ) * S :=
      (div_le_iff₀ hSpos).mp hrBar_ge
    have hε_bound : ε ≤ (algContinuousStrategy T t (seqPrefix q t) : ℝ) * x := by
      calc ε = ε * 1 := (mul_one ε).symm
        _ ≤ ε * ((algContinuousStrategy T t (seqPrefix q t) : ℝ) * S) :=
            mul_le_mul_of_nonneg_left hmul_S hε0
        _ = (algContinuousStrategy T t (seqPrefix q t) : ℝ) * x := by dsimp [x]; ring
    have hden_ge : (algContinuousStrategy T t (seqPrefix q t) : ℝ) * (1 - x) ≤
        (rHat t (seqPrefix q t) : ℝ) := by
      have hdiff := (abs_le.mp (hclose t)).1
      linarith
    have hden_pos : 0 < (algContinuousStrategy T t (seqPrefix q t) : ℝ) * (1 - x) :=
      mul_pos hrBar_pos h1x_pos
    calc (q t : ℝ) / (rHat t (seqPrefix q t) : ℝ)
        ≤ (q t : ℝ) / ((algContinuousStrategy T t (seqPrefix q t) : ℝ) * (1 - x)) :=
          div_le_div_of_nonneg_left (q t).2.1 hden_pos hden_ge
      _ = (1 / (1 - x)) * ((q t : ℝ) / (algContinuousStrategy T t (seqPrefix q t) : ℝ)) := by
          field_simp
      _ ≤ (1 + 2 * x) * ((q t : ℝ) / (algContinuousStrategy T t (seqPrefix q t) : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_le (div_nonneg (q t).2.1 hrBar_pos.le)
  have hfirst : binaryGameLoss rHat q ≤
      ENNReal.ofReal (1 + 2 * ε * S) * binaryGameLoss (algContinuousStrategy T) q := by
    rw [binaryGameLoss_eq_ofReal rHat q hrHat_Ioo,
      binaryGameLoss_eq_ofReal (algContinuousStrategy T) q hrBar_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum0 : (∑ t : Fin T, (1 - (q t : ℝ)) / (1 - (rHat t (seqPrefix q t) : ℝ))) ≤
        (1 + 2 * x) *
          ∑ t : Fin T, (1 - (q t : ℝ)) / (1 - (algContinuousStrategy T t (seqPrefix q t) : ℝ)) :=
      (Finset.sum_le_sum fun t _ ↦ hterm0 t).trans_eq (Finset.mul_sum _ _ _).symm
    have hsum1 : (∑ t : Fin T, (q t : ℝ) / (rHat t (seqPrefix q t) : ℝ)) ≤
        (1 + 2 * x) * ∑ t : Fin T, (q t : ℝ) / (algContinuousStrategy T t (seqPrefix q t) : ℝ) :=
      (Finset.sum_le_sum fun t _ ↦ hterm1 t).trans_eq (Finset.mul_sum _ _ _).symm
    rw [show 1 + 2 * ε * S = 1 + 2 * x from by dsimp [x]; ring,
      mul_max_of_nonneg _ _ (by positivity)]
    exact max_le_max hsum0 hsum1
  have hsecond : ENNReal.ofReal (1 + 2 * ε * S) * binaryGameLoss (algContinuousStrategy T) q ≤
      ENNReal.ofReal ((1 + 2 * ε * S) * S) := by
    calc ENNReal.ofReal (1 + 2 * ε * S) * binaryGameLoss (algContinuousStrategy T) q
        ≤ ENNReal.ofReal (1 + 2 * ε * S) * ENNReal.ofReal S := by
          gcongr; exact binaryGameLoss_algContinuousStrategy_le T q
      _ = ENNReal.ofReal ((1 + 2 * ε * S) * S) := (ENNReal.ofReal_mul (by positivity)).symm
  exact ⟨hfirst, hsecond⟩

/-- Pointwise (for fixed `q : Fin T → Set.Icc (0 : ℝ) 1`) high-probability suboptimal loss bound
for `mcParallelStrategy`: for `0 < T`, `0 < N`, `0 < δ < 1`, `0 < ε ≤ 1 / (2 * (T + √T))`, and
`N ≥ (1 / (2 * ε ^ 2)) * Real.log (2 * T / δ)`, with `mcMeasure N T q`-probability at least
`1 - δ`, the Monte-Carlo strategy achieves loss at most `(1 + 2 * ε * (T + √T))` times the
continuous optimal loss (and at most `(1 + 2 * ε * (T + √T)) * (T + √T)`). -/
theorem mc_suboptimal_loss_prob {T N : ℕ} (hT : 0 < T) (hN : 0 < N)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (2 * ((T : ℝ) + Real.sqrt T)))
    (hN_ge : (1 / (2 * ε ^ 2)) * Real.log (2 * (T : ℝ) / δ) ≤ (N : ℝ))
    (q : Fin T → Set.Icc (0 : ℝ) 1) :
    1 - δ ≤ (mcMeasure N T q).real
      {X | binaryGameLoss (mcParallelStrategy T N X) q ≤
          ENNReal.ofReal (1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) *
            binaryGameLoss (algContinuousStrategy T) q ∧
        ENNReal.ofReal (1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) *
            binaryGameLoss (algContinuousStrategy T) q ≤
          ENNReal.ofReal ((1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) * ((T : ℝ) + Real.sqrt T))} := by
  let Good : Set (Fin N → Fin T → Bool) :=
    {X | binaryGameLoss (mcParallelStrategy T N X) q ≤
        ENNReal.ofReal (1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) *
          binaryGameLoss (algContinuousStrategy T) q ∧
      ENNReal.ofReal (1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) *
          binaryGameLoss (algContinuousStrategy T) q ≤
        ENNReal.ofReal ((1 + 2 * ε * ((T : ℝ) + Real.sqrt T)) * ((T : ℝ) + Real.sqrt T))}
  let Bad : Set (Fin N → Fin T → Bool) :=
    {X | ∃ t : Fin T, ε ≤ |(mcParallelStrategy T N X t (seqPrefix q t) : ℝ) -
      (algContinuousStrategy T t (seqPrefix q t) : ℝ)|}
  have hsub : Badᶜ ⊆ Good := fun X hX ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le, Bad] at hX
    exact binaryGameLoss_le_of_abs_sub_le hT (mcParallelStrategy T N X) q hε0.le hε_le
      fun t ↦ (hX t).le
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h2ε2 : 0 < 2 * ε ^ 2 := by positivity
  have hlog : Real.log (2 * (T : ℝ) / δ) ≤ 2 * (N : ℝ) * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hN_ge h2ε2.le
    have h2 : (2 * ε ^ 2) * ((1 / (2 * ε ^ 2)) * Real.log (2 * (T : ℝ) / δ)) =
        Real.log (2 * (T : ℝ) / δ) := by field_simp
    linarith
  have hexp_le : Real.exp (-2 * (N : ℝ) * ε ^ 2) ≤ δ / (2 * (T : ℝ)) := by
    have hneg : -2 * (N : ℝ) * ε ^ 2 ≤ Real.log (δ / (2 * (T : ℝ))) := by
      rw [Real.log_div hδ.1.ne' (by positivity), Real.log_mul two_ne_zero hTpos.ne']
      rw [Real.log_div (by positivity) hδ.1.ne', Real.log_mul two_ne_zero hTpos.ne'] at hlog
      linarith
    calc Real.exp (-2 * (N : ℝ) * ε ^ 2) ≤ Real.exp (Real.log (δ / (2 * (T : ℝ)))) :=
          Real.exp_le_exp.mpr hneg
      _ = δ / (2 * (T : ℝ)) := Real.exp_log (div_pos hδ.1 (by positivity))
  have hbad_le : (mcMeasure N T q).real Bad ≤ δ := by
    calc (mcMeasure N T q).real Bad
        ≤ 2 * (T : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2) := mc_hoeffding_union hN q hε0.le
      _ ≤ 2 * (T : ℝ) * (δ / (2 * (T : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ := by field_simp
  calc 1 - δ ≤ 1 - (mcMeasure N T q).real Bad := sub_le_sub_left hbad_le 1
    _ = (mcMeasure N T q).real Badᶜ :=
        (MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete).symm
    _ ≤ (mcMeasure N T q).real Good :=
        MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)

end SuboptimalLoss

section ErratumCounterexample

private lemma algContinuousStrategy_two_zero (p : Fin 0 → Set.Icc (0 : ℝ) 1) :
    (algContinuousStrategy 2 0 p : ℝ) = 1 / 2 := by
  rw [algContinuousStrategy_sum_eq]
  have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x _ ↦ funext fun i ↦ Fin.elim0 i⟩
  rw [huniq, Finset.sum_singleton, algDecisiveStrategy_succ_zero]
  simp

private lemma algContinuousStrategy_two_one_bounds (p : Fin 1 → Set.Icc (0 : ℝ) 1)
    (hp_lo : (99 : ℝ) / 200 ≤ (p 0 : ℝ)) (hp_hi : (p 0 : ℝ) ≤ 1 / 2) :
    (199 : ℝ) / 400 ≤ (algContinuousStrategy 2 1 p : ℝ) ∧
      (algContinuousStrategy 2 1 p : ℝ) ≤ 1 / 2 := by
  have hsum : (algContinuousStrategy 2 1 p : ℝ) =
      (1 - (p 0 : ℝ)) * (1 - 1 / Real.sqrt 2) + (p 0 : ℝ) * (1 / Real.sqrt 2) := by
    rw [algContinuousStrategy_sum_eq, algDecisiveStrategy_two_eq]
    trans ∑ b : Bool, (exampleTwoStrategy 1 (fun _ ↦ b) : ℝ) *
        if b then (p 0 : ℝ) else 1 - (p 0 : ℝ)
    · refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x ↦ ?_
      have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      nth_rw 1 [hx]
      simp
    · rw [Fintype.sum_bool, exampleTwoStrategy_one_true _ rfl,
        exampleTwoStrategy_one_false _ rfl]
      simp
      ring
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hval : (algContinuousStrategy 2 1 p : ℝ) =
      1 / 2 - (1 / 2 - (p 0 : ℝ)) * (Real.sqrt 2 - 1) := by
    have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by field_simp; linarith [hsq2]
    calc (algContinuousStrategy 2 1 p : ℝ)
        = (1 - (p 0 : ℝ)) * (1 - 1 / Real.sqrt 2) + (p 0 : ℝ) * (1 / Real.sqrt 2) := hsum
      _ = 1 - (p 0 : ℝ) + ((p 0 : ℝ) - 1 / 2) * (2 / Real.sqrt 2) := by ring
      _ = 1 - (p 0 : ℝ) + ((p 0 : ℝ) - 1 / 2) * Real.sqrt 2 := by rw [h2]
      _ = 1 / 2 - (1 / 2 - (p 0 : ℝ)) * (Real.sqrt 2 - 1) := by ring
  rw [hval]
  have hu0 : 0 ≤ 1 / 2 - (p 0 : ℝ) := by linarith
  have hu_le : 1 / 2 - (p 0 : ℝ) ≤ 1 / 200 := by linarith
  have hprod_ge : 0 ≤ (1 / 2 - (p 0 : ℝ)) * (Real.sqrt 2 - 1) :=
    mul_nonneg hu0 (by linarith)
  have hprod_le : (1 / 2 - (p 0 : ℝ)) * (Real.sqrt 2 - 1) ≤ (1 / 200) * (1 / 2) :=
    mul_le_mul hu_le (by linarith) (by linarith) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma binaryGameLoss_algContinuousStrategy_two_band {p : Set.Icc (0 : ℝ) 1}
    (hp_lo : (99 : ℝ) / 200 ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ 1 / 2) :
    binaryGameLoss (algContinuousStrategy 2) ![p, 1] ≤ ENNReal.ofReal (302 / 100) := by
  let q : Fin 2 → Set.Icc (0 : ℝ) 1 := ![p, 1]
  have hr0 : (algContinuousStrategy 2 0 (seqPrefix q 0) : ℝ) = 1 / 2 :=
    algContinuousStrategy_two_zero _
  have hr1_bd : (199 : ℝ) / 400 ≤ (algContinuousStrategy 2 1 (seqPrefix q 1) : ℝ) ∧
      (algContinuousStrategy 2 1 (seqPrefix q 1) : ℝ) ≤ 1 / 2 :=
    algContinuousStrategy_two_one_bounds _ (by simpa [seqPrefix_apply, q] using hp_lo)
      (by simpa [seqPrefix_apply, q] using hp_hi)
  have hrIoo : ∀ t : Fin 2, (algContinuousStrategy 2 t (seqPrefix q t) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    fun t ↦ by
      rcases t with ⟨_ | _ | _, ht⟩
      · change (algContinuousStrategy 2 0 (seqPrefix q 0) : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        rw [hr0]; norm_num
      · change (algContinuousStrategy 2 1 (seqPrefix q 1) : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        exact ⟨by linarith [hr1_bd.1], by linarith [hr1_bd.2]⟩
      · omega
  rw [binaryGameLoss_eq_ofReal (algContinuousStrategy 2) q hrIoo, Fin.sum_univ_two,
    Fin.sum_univ_two, hr0]
  refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
  · have hq0 : (q 0 : ℝ) = (p : ℝ) := rfl
    have hq1 : (q 1 : ℝ) = 1 := rfl
    rw [hq0, hq1]
    norm_num
    linarith
  · have hq0 : (q 0 : ℝ) = (p : ℝ) := rfl
    have hq1 : (q 1 : ℝ) = 1 := rfl
    have hinv : 1 / (algContinuousStrategy 2 1 (seqPrefix q 1) : ℝ) ≤ 400 / 199 :=
      (one_div_le_one_div_of_le (by norm_num) hr1_bd.1).trans_eq (by norm_num)
    rw [hq0, hq1]
    linarith

private lemma binaryGameLoss_mcParallelStrategy_two_all_false {N : ℕ} (hN : 0 < N)
    {X : Fin N → Fin 2 → Bool} (hX : ∀ j : Fin N, X j 0 = false)
    {p : Set.Icc (0 : ℝ) 1} (hp_lo : (99 : ℝ) / 200 ≤ (p : ℝ)) :
    ENNReal.ofReal (299 / 100 + Real.sqrt 2) ≤
      binaryGameLoss (mcParallelStrategy 2 N X) ![p, 1] := by
  let q : Fin 2 → Set.Icc (0 : ℝ) 1 := ![p, 1]
  have hr1 : (mcParallelStrategy 2 N X 1 (seqPrefix q 1) : ℝ) = 1 - 1 / Real.sqrt 2 := by
    rw [mcParallelStrategy_coe_eq_avg hN X 1 (seqPrefix q 1), algDecisiveStrategy_two_eq]
    have hterm : ∀ j : Fin N,
        (exampleTwoStrategy 1 (seqPrefix (X j) 1) : ℝ) = 1 - 1 / Real.sqrt 2 := fun j ↦
      exampleTwoStrategy_one_false _ (by simpa [seqPrefix_apply] using hX j)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hinv_sub : 1 / (1 - 1 / Real.sqrt 2) = 2 + Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [show 1 - 1 / Real.sqrt 2 = (Real.sqrt 2 - 1) / Real.sqrt 2 by field_simp, one_div_div]
    have hne : Real.sqrt 2 - 1 ≠ 0 := by nlinarith
    field_simp
    nlinarith [hsq2]
  have hr0 : (mcParallelStrategy 2 N X 0 (seqPrefix q 0) : ℝ) = 1 / 2 :=
    mcParallelStrategy_succ_zero 1 N X _
  have hacc1 : binaryAccumOne (mcParallelStrategy 2 N X) q =
      ENNReal.ofReal (2 * (p : ℝ) + 2 + Real.sqrt 2) := by
    rw [binaryAccumOne_eq_ofReal (mcParallelStrategy 2 N X) q
      (fun t ↦ (mcParallelStrategy_mem_Ioo X t _).1), Fin.sum_univ_two, hr0, hr1,
      show (q 0 : ℝ) = (p : ℝ) from rfl, show (q 1 : ℝ) = 1 from rfl, hinv_sub]
    congr 1
    ring
  rw [binaryGameLoss_def]
  refine le_trans (ENNReal.ofReal_le_ofReal (by linarith)) (hacc1.symm.trans_le (le_max_right _ _))

private lemma mcMeasure_two_all_false (N : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (mcMeasure N 2 ![p, 1]).real {X : Fin N → Fin 2 → Bool | ∀ j : Fin N, X j 0 = false} =
      (1 - (p : ℝ)) ^ N := by
  have hset : {X : Fin N → Fin 2 → Bool | ∀ j : Fin N, X j 0 = false} =
      Set.univ.pi fun _ : Fin N ↦
        Set.univ.pi fun t : Fin 2 ↦ if t = 0 then ({false} : Set Bool) else Set.univ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h j t
      split_ifs with ht
      · subst ht; exact h j
      · exact Set.mem_univ _
    · intro h j
      simpa using h j 0
  rw [hset, MeasureTheory.measureReal_def, mcMeasure_def, MeasureTheory.Measure.pi_pi,
    ENNReal.toReal_prod]
  have hinner :
      (MeasureTheory.Measure.pi fun t : Fin 2 ↦
          ProbabilityTheory.bernoulliMeasure true false ((![p, 1] : Fin 2 → Set.Icc (0 : ℝ) 1) t))
        (Set.univ.pi fun t : Fin 2 ↦ if t = 0 then ({false} : Set Bool) else Set.univ) =
      ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [MeasureTheory.Measure.pi_pi, Fin.prod_univ_two]
    have h0 : (ProbabilityTheory.bernoulliMeasure true false
          ((![p, 1] : Fin 2 → Set.Icc (0 : ℝ) 1) 0))
        (if (0 : Fin 2) = 0 then ({false} : Set Bool) else Set.univ) =
        ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [show (if (0 : Fin 2) = 0 then ({false} : Set Bool) else Set.univ) = {false} from rfl,
        ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
          (MeasurableSet.singleton false) (by simp) (by simp),
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      rfl
    have h1 : (ProbabilityTheory.bernoulliMeasure true false
          ((![p, 1] : Fin 2 → Set.Icc (0 : ℝ) 1) 1))
        (if (1 : Fin 2) = 0 then ({false} : Set Bool) else Set.univ) = 1 := by
      rw [show (if (1 : Fin 2) = 0 then ({false} : Set Bool) else Set.univ) = Set.univ from rfl,
        MeasureTheory.measure_univ]
    rw [h0, h1, mul_one]
  simp_rw [hinner, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Witness refuting simultaneous high-probability control across distinct bet sequences under
independent Monte-Carlo draws: for `T = 2`, `ε = 1 / 20`, `δ = 1 / 2`, and
`N = ⌈(1 / (2 * ε ^ 2)) * Real.log (4 / δ)⌉`, the sample-size and `ε` hypotheses hold, yet there
exists a finite family of `K > 0` pairwise distinct bet sequences `qSeq : Fin K → Fin 2 →
Set.Icc 0 1` (`Function.Injective qSeq`) such that across independent draws from
`mcMeasure N 2 (qSeq k)`, the joint probability that every sequence simultaneously satisfies the
loss bound drops strictly below `1 - δ`. -/
theorem mc_simultaneous_quantifier_counterexample :
    let ε : ℝ := 1 / 20
    let δ : ℝ := 1 / 2
    let N : ℕ := Nat.ceil ((1 / (2 * ε ^ 2)) * Real.log (2 * 2 / δ))
    0 < N ∧
      ε ≤ 1 / (2 * ((2 : ℝ) + Real.sqrt 2)) ∧
      (1 / (2 * ε ^ 2)) * Real.log (2 * 2 / δ) ≤ (N : ℝ) ∧
      ∃ (K : ℕ) (qSeq : Fin K → Fin 2 → Set.Icc (0 : ℝ) 1),
        0 < K ∧ Function.Injective qSeq ∧
          (MeasureTheory.Measure.pi (fun k : Fin K ↦ mcMeasure N 2 (qSeq k))).real
            {ω | ∀ k : Fin K, binaryGameLoss (mcParallelStrategy 2 N (ω k)) (qSeq k) ≤
              ENNReal.ofReal (1 + 2 * ε * ((2 : ℝ) + Real.sqrt 2)) *
                binaryGameLoss (algContinuousStrategy 2) (qSeq k)} < 1 - δ := by
  intro ε δ N
  have hlog_pos : 0 < (1 / (2 * ε ^ 2)) * Real.log (2 * 2 / δ) := by
    have hlt : (1 : ℝ) < 2 * 2 / δ := by dsimp [δ]; norm_num
    exact mul_pos (by dsimp [ε]; norm_num) (Real.log_pos hlt)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr hlog_pos
  have hε_le : ε ≤ 1 / (2 * ((2 : ℝ) + Real.sqrt 2)) := by
    have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hden : 2 * ((2 : ℝ) + Real.sqrt 2) ≤ 20 := by linarith
    dsimp [ε]
    exact one_div_le_one_div_of_le (by positivity) hden
  have hN_ge : (1 / (2 * ε ^ 2)) * Real.log (2 * 2 / δ) ≤ (N : ℝ) := Nat.le_ceil _
  refine ⟨hN_pos, hε_le, hN_ge, ?_⟩
  have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  have hp_le1 : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htend : Filter.Tendsto (fun K : ℕ ↦ (1 - (1 / 2 : ℝ) ^ N) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp_le1) (sub_lt_self 1 hp_pos)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds (by
    dsimp [δ]; norm_num : (0 : ℝ) < 1 - δ)))
  let K : ℕ := max K0 1
  have hKpos : 0 < K := lt_of_lt_of_le Nat.one_pos (le_max_right K0 1)
  have hKpos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let pFun : Fin K → Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨1 / 2 - (k : ℝ) / (200 * (K : ℝ)), by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_lt : (k : ℝ) < (K : ℝ) := Nat.cast_lt.mpr k.2
      have hdiv : (k : ℝ) / (200 * (K : ℝ)) ≤ 1 / 200 := by
        rw [div_le_iff₀ (by positivity : 0 < 200 * (K : ℝ))]; linarith
      exact ⟨by linarith, by linarith [div_nonneg hk_nn (by positivity : (0 : ℝ) ≤ 200 * K)]⟩⟩
  let qSeq : Fin K → Fin 2 → Set.Icc (0 : ℝ) 1 := fun k ↦ ![pFun k, 1]
  have hInj : Function.Injective qSeq := fun k₁ k₂ h ↦ by
    have h0 : (pFun k₁ : ℝ) = (pFun k₂ : ℝ) := congrArg (fun f ↦ (f 0 : ℝ)) h
    dsimp [pFun] at h0
    have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
      have hne : (200 * (K : ℝ)) ≠ 0 := by positivity
      field_simp at h0
      linarith
    exact Fin.ext (Nat.cast_injective hk_eq)
  refine ⟨K, qSeq, hKpos, hInj, ?_⟩
  let Good : Fin K → Set (Fin N → Fin 2 → Bool) := fun k ↦
    {X | binaryGameLoss (mcParallelStrategy 2 N X) (qSeq k) ≤
      ENNReal.ofReal (1 + 2 * ε * ((2 : ℝ) + Real.sqrt 2)) *
        binaryGameLoss (algContinuousStrategy 2) (qSeq k)}
  let Fail : Set (Fin N → Fin 2 → Bool) := {X | ∀ j : Fin N, X j 0 = false}
  have hp_band : ∀ k : Fin K, (99 : ℝ) / 200 ≤ (pFun k : ℝ) ∧ (pFun k : ℝ) ≤ 1 / 2 := fun k ↦ by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_lt : (k : ℝ) < (K : ℝ) := Nat.cast_lt.mpr k.2
    have hdiv : (k : ℝ) / (200 * (K : ℝ)) ≤ 1 / 200 := by
      rw [div_le_iff₀ (by positivity : 0 < 200 * (K : ℝ))]; linarith
    exact ⟨by dsimp [pFun]; linarith,
      by dsimp [pFun]; linarith [div_nonneg hk_nn (by positivity : (0 : ℝ) ≤ 200 * K)]⟩
  have hsub : ∀ k : Fin K, Good k ⊆ Failᶜ := fun k X hXG hXF ↦ by
    have hloss_low : ENNReal.ofReal (299 / 100 + Real.sqrt 2) ≤
        binaryGameLoss (mcParallelStrategy 2 N X) (qSeq k) :=
      binaryGameLoss_mcParallelStrategy_two_all_false hN_pos hXF (hp_band k).1
    have hloss_high : binaryGameLoss (mcParallelStrategy 2 N X) (qSeq k) ≤
        ENNReal.ofReal ((1 + 2 * ε * ((2 : ℝ) + Real.sqrt 2)) * (302 / 100)) := by
      have h1 : binaryGameLoss (mcParallelStrategy 2 N X) (qSeq k) ≤
          ENNReal.ofReal (1 + 2 * ε * ((2 : ℝ) + Real.sqrt 2)) * ENNReal.ofReal (302 / 100) := by
        dsimp only [Good, Set.mem_ofPred_eq] at hXG
        exact hXG.trans (mul_le_mul_right
          (binaryGameLoss_algContinuousStrategy_two_band (hp_band k).1 (hp_band k).2) _)
      exact h1.trans_eq (ENNReal.ofReal_mul (by dsimp [ε]; positivity)).symm
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by dsimp [ε]; positivity)).mp
      (hloss_low.trans hloss_high)
    have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [ε] at hreal
    linarith
  have hgood_le : ∀ k : Fin K, (mcMeasure N 2 (qSeq k)).real (Good k) ≤ 1 - (1 / 2 : ℝ) ^ N :=
    fun k ↦ by
      have hprob_ge : (1 / 2 : ℝ) ^ N ≤ (mcMeasure N 2 (qSeq k)).real Fail := by
        dsimp [qSeq]
        rw [mcMeasure_two_all_false N (pFun k)]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [(hp_band k).2]) N
      calc (mcMeasure N 2 (qSeq k)).real (Good k)
          ≤ (mcMeasure N 2 (qSeq k)).real Failᶜ :=
            MeasureTheory.measureReal_mono (hsub k) (MeasureTheory.measure_ne_top _ _)
        _ = 1 - (mcMeasure N 2 (qSeq k)).real Fail :=
            MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete
        _ ≤ 1 - (1 / 2 : ℝ) ^ N := sub_le_sub_left hprob_ge 1
  have hpi_eq : {ω : Fin K → Fin N → Fin 2 → Bool | ∀ k : Fin K, ω k ∈ Good k} =
      Set.univ.pi (fun k : Fin K ↦ Good k) := by
    ext ω; simp
  have hprob_eq : (MeasureTheory.Measure.pi (fun k : Fin K ↦ mcMeasure N 2 (qSeq k))).real
      {ω : Fin K → Fin N → Fin 2 → Bool | ∀ k : Fin K, ω k ∈ Good k} =
      ∏ k : Fin K, (mcMeasure N 2 (qSeq k)).real (Good k) := by
    rw [hpi_eq, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  calc (MeasureTheory.Measure.pi (fun k : Fin K ↦ mcMeasure N 2 (qSeq k))).real
          {ω | ∀ k : Fin K, binaryGameLoss (mcParallelStrategy 2 N (ω k)) (qSeq k) ≤
            ENNReal.ofReal (1 + 2 * ε * ((2 : ℝ) + Real.sqrt 2)) *
              binaryGameLoss (algContinuousStrategy 2) (qSeq k)}
      = ∏ k : Fin K, (mcMeasure N 2 (qSeq k)).real (Good k) := hprob_eq
    _ ≤ ∏ _ : Fin K, (1 - (1 / 2 : ℝ) ^ N) := by
        gcongr with k
        exact hgood_le k
    _ = (1 - (1 / 2 : ℝ) ^ N) ^ K := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ < 1 - δ := hK0 K (le_max_left K0 1)

end ErratumCounterexample

end Papers.«arxiv_2501_06923»
