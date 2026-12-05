module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Aritra Mitra, Robert W. Heath,
   "Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation
   under Markovian Sampling", arXiv:2504.11645 (v1), https://arxiv.org/abs/2504.11645v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2504_11645.BasicResults

/-!
# Markovian Conditioning, Variance Reduction, and One-Step Recursion for `FedHSA`

Appendix C Part 1 (`\label{app:Markovproof}`, L1064–1237): geometric decay of conditional
expectations under Markovian trajectory sampling (Corollary 3), joint
finite-history tower conditioning across independent agents, the Markovian variance-reduction
bound (Lemma 3), the expected squared round-update bound, and the Markovian one-step recursion
(Lemma 4) for Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *"Achieving
Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation under Markovian
Sampling"*, `arXiv:2504.11645v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `norm_markovRowOp_sub_localTrueOp_le`, `corr_markov`: TV contraction of $\tau$-step transition
    expectations and Corollary 3.
  * `integral_inner_historyTuple_noisy_sub_localTrueOp`,
    `norm_integral_inner_historyTuple_noisy_sub_localTrueOp_le`: joint-history tower identity and
    geometric mixing bound across $M$ independent Markovian agents.
  * `vrMarkovConst`, `one_le_vrMarkovConst`, `lem_vr_markov`: Lemma 3.
  * `roundUpdateConst`, `one_le_roundUpdateConst`, `integral_avgNoisyOp_norm_sq_le`,
    `integral_roundUpdate_norm_sq_le`: expected squared round-update bounds.
  * `onestepMarkovConst`, `one_le_onestepMarkovConst`, `lem_onestep_markov`: Lemma 4.

## Source correspondence

`arxiv_v1.tex`:
* Corollary 3, `\label{eqn::mixing_time}` (L1070–1076):
  `norm_markovRowOp_sub_localTrueOp_le`, `corr_markov`,
  `integral_inner_historyTuple_noisy_sub_localTrueOp`,
  `norm_integral_inner_historyTuple_noisy_sub_localTrueOp_le`.
* Lemma 3, `\label{eqn:T21}`–`\label{eqn:T21_bound}` (L1082–1179):
  `vrMarkovConst`, `one_le_vrMarkovConst`, `lem_vr_markov`.
* Lemma 4, `\label{eqn::C2}` (L1183–1236):
  `roundUpdateConst`, `one_le_roundUpdateConst`, `integral_avgNoisyOp_norm_sq_le`,
  `integral_roundUpdate_norm_sq_le`, `onestepMarkovConst`, `one_le_onestepMarkovConst`,
  `lem_onestep_markov`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Markovian trajectory conditioning and Corollary 3 (L1070–1076) -/

section MarkovConditioning

private lemma integral_comp_fintype {α E Ω : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Z : Ω → α) (hZ : Measurable Z) (H : α → E) :
    ∫ ω, H (Z ω) ∂μ = ∑ z : α, μ.real {ω | Z ω = z} • H z := by
  have : IsFiniteMeasure (μ.map Z) := Measure.isFiniteMeasure_map μ Z
  have hH : Integrable H (μ.map Z) := Integrable.of_finite
  rw [← integral_map hZ.aemeasurable hH.aestronglyMeasurable, integral_fintype hH]
  refine sum_congr rfl fun z _ ↦ ?_
  congr 1; rw [Measure.real, Measure.real, Measure.map_apply hZ (measurableSet_singleton z)]; rfl

private lemma markov_prefix_and_future_measure
    {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} {i : Fin M} (hoi : ∀ n, Measurable (o i n))
    (hMC : IsMarkovChainSampling hP o P_meas)
    (m τ : ℕ) (w : Fin (m + 1) → S) (y : S) :
    P_meas {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w ∧ o i (m + τ) ω = y} =
      P_meas {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w} *
        ENNReal.ofReal ((P i ^ τ) (w (Fin.last m)) y) := by
  have hMCi := (isMarkovChainSampling_def hP o P_meas ▸ hMC) i
  induction τ generalizing y with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    by_cases hy : w (Fin.last m) = y
    · have hset : {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w ∧ o i m ω = y} =
          {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w} := by
        ext ω; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        exact fun hw ↦ by simpa [← hw] using hy
      rw [hset, hy, Matrix.one_apply_eq, ENNReal.ofReal_one, mul_one]
    · have hset : {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w ∧ o i m ω = y} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hw hm ↦ hy (by simpa [hm] using (congr_fun hw (Fin.last m)).symm)
      rw [hset, measure_empty, Matrix.one_apply_ne hy, ENNReal.ofReal_zero, mul_zero]
  | succ τ ih =>
    have : IsFiniteMeasure (P_meas.map (o i 0)) := Measure.isFiniteMeasure_map P_meas (o i 0)
    have hstep := ((TauCeti.Probability.hasLaw_markovChainLaw_iff
      (P_meas.map (o i 0)) (hP.markovKernel i) fun n ↦ (hoi n).aemeasurable).mp hMCi).2 (m + τ)
    let trunc : (Fin (m + τ + 1) → S) → (Fin (m + 1) → S) :=
      fun v s ↦ v ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩
    have htrunc : Measurable trunc := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _
    let A : Set (Fin (m + τ + 1) → S) := trunc ⁻¹' {w}
    have hA : MeasurableSet A := htrunc (measurableSet_singleton w)
    have hm_pair : Measurable fun ω ↦ ((fun s : Fin (m + τ + 1) ↦ o i s.1 ω), o i (m + τ + 1) ω) :=
      (measurable_pi_iff.mpr fun s : Fin (m + τ + 1) ↦ hoi s.1).prodMk (hoi (m + τ + 1))
    have hlhs : P_meas {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w ∧ o i (m + (τ + 1)) ω = y} =
        P_meas.map (fun ω ↦ ((fun s : Fin (m + τ + 1) ↦ o i s.1 ω), o i (m + τ + 1) ω))
          (A ×ˢ ({y} : Set S)) := by
      rw [Measure.map_apply hm_pair (hA.prod (measurableSet_singleton y))]
      rfl
    rw [hlhs, hstep, TauCeti.Probability.prefixLaw_compProd_apply_prod
      (κ := hP.markovKernel i) (fun n ↦ hoi n) (m + τ) hA (measurableSet_singleton y)]
    let Ew : Set Ω := {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w}
    rw [show (fun ω (s : Fin (m + τ + 1)) ↦ o i s.1 ω) ⁻¹' A = Ew by ext ω; simp [A, trunc, Ew]]
    have hpart : ∀ ω : Ω, (hP.markovKernel i) (o i (m + τ) ω) {y} =
        ∑ z : S, (o i (m + τ) ⁻¹' ({z} : Set S)).indicator
          (fun _ ↦ ENNReal.ofReal (P i z y)) ω := fun ω ↦ by
      rw [Finset.sum_eq_single (o i (m + τ) ω)]
      · have h1 := hP.markovKernel_pow_apply_singleton i 1 (o i (m + τ) ω) y
        rw [pow_one, pow_one] at h1; simp [h1]
      · exact fun z _ hz ↦ Set.indicator_of_notMem (by simpa using hz.symm) _
      · exact fun hmem ↦ False.elim (hmem (mem_univ _))
    rw [lintegral_congr hpart, MeasureTheory.lintegral_finsetSum univ
      (f := fun z ω ↦ (o i (m + τ) ⁻¹' ({z} : Set S)).indicator
        (fun _ ↦ ENNReal.ofReal (P i z y)) ω)
      fun z _ ↦ measurable_const.indicator (hoi (m + τ) (measurableSet_singleton z))]
    have hterm : ∀ z : S,
        (∫⁻ ω in Ew, (o i (m + τ) ⁻¹' ({z} : Set S)).indicator
            (fun _ ↦ ENNReal.ofReal (P i z y)) ω ∂P_meas) =
          P_meas Ew * ENNReal.ofReal ((P i ^ τ) (w (Fin.last m)) z * P i z y) := fun z ↦ by
      have hz_meas : MeasurableSet (o i (m + τ) ⁻¹' ({z} : Set S)) :=
        hoi (m + τ) (measurableSet_singleton z)
      rw [lintegral_indicator hz_meas, Measure.restrict_restrict hz_meas, setLIntegral_const,
        show (o i (m + τ) ⁻¹' ({z} : Set S)) ∩ Ew =
          {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w ∧ o i (m + τ) ω = z} from by
            ext ω; simp [Ew, and_comm],
        mul_comm, ih z, mul_assoc, ← ENNReal.ofReal_mul
          (((hP.isStochasticMatrix i).pow τ).nonneg _ _)]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
      mul_nonneg (((hP.isStochasticMatrix i).pow τ).nonneg _ _)
        ((hP.isStochasticMatrix i).nonneg _ _),
      pow_succ, Matrix.mul_apply]

private lemma markov_pair_measure_real
    {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} {i : Fin M} (hoi : ∀ n, Measurable (o i n))
    (hMC : IsMarkovChainSampling hP o P_meas) (m τ : ℕ) (x y : S) :
    P_meas.real {ω | o i m ω = x ∧ o i (m + τ) ω = y} =
      P_meas.real {ω | o i m ω = x} * (P i ^ τ) x y := by
  let Fx : Finset (Fin (m + 1) → S) := univ.filter fun w ↦ w (Fin.last m) = x
  have hU1 : {ω | o i m ω = x} = ⋃ w ∈ Fx, {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop, Fx]
    exact ⟨fun hx ↦ ⟨fun s ↦ o i s.1 ω, hx, rfl⟩,
      fun ⟨w, hlast, hw⟩ ↦ by simpa [← hlast] using congr_fun hw (Fin.last m)⟩
  have hU2 : {ω | o i m ω = x ∧ o i (m + τ) ω = y} =
      ⋃ w ∈ Fx, {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w ∧ o i (m + τ) ω = y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop, Fx]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨fun s ↦ o i s.1 ω, hx, rfl, hy⟩,
      fun ⟨w, hlast, hw, hy⟩ ↦ ⟨by simpa [← hlast] using congr_fun hw (Fin.last m), hy⟩⟩
  have hm_pre : Measurable fun ω (s : Fin (m + 1)) ↦ o i s.1 ω :=
    measurable_pi_iff.mpr fun s ↦ hoi s.1
  have hdisj1 : Set.PairwiseDisjoint (Fx : Set (Fin (m + 1) → S))
      (fun w ↦ {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj2 : Set.PairwiseDisjoint (Fx : Set (Fin (m + 1) → S))
      (fun w ↦ {ω | (fun s : Fin (m + 1) ↦ o i s.1 ω) = w ∧ o i (m + τ) ω = y}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have heq : P_meas {ω | o i m ω = x ∧ o i (m + τ) ω = y} =
      P_meas {ω | o i m ω = x} * ENNReal.ofReal ((P i ^ τ) x y) := by
    rw [hU2, hU1, measure_biUnion_finset hdisj2 (fun w _ ↦
        (hm_pre (measurableSet_singleton w)).inter (hoi (m + τ) (measurableSet_singleton y))),
      measure_biUnion_finset hdisj1 (fun w _ ↦ hm_pre (measurableSet_singleton w)),
      Finset.sum_mul]
    exact sum_congr rfl fun w hw ↦ by
      rw [markov_prefix_and_future_measure hP hoi hMC m τ w y, (mem_filter.mp hw).2]
  rw [Measure.real, Measure.real, heq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (((hP.isStochasticMatrix i).pow τ).nonneg x y)]

private lemma historyTuple_and_future_measure_real
    {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    (m τ : ℕ) (i : Fin M) (W : Fin M → Fin (m + 1) → S) (y : S) :
    P_meas.real {ω | historyTuple o (m + 1) ω = W ∧ o i (m + τ) ω = y} =
      P_meas.real {ω | historyTuple o (m + 1) ω = W} * (P i ^ τ) (W i (Fin.last m)) y := by
  classical
  let f : Fin M → Ω → (ℕ → S) := fun j ω n ↦ o j n ω
  let sets₁ : Fin M → Set (ℕ → S) := fun j ↦ {x | (fun s : Fin (m + 1) ↦ x s.1) = W j}
  let sets₂ : Fin M → Set (ℕ → S) :=
    fun j ↦ if j = i then {x | (fun s : Fin (m + 1) ↦ x s.1) = W i ∧ x (m + τ) = y} else sets₁ j
  have hmeas_pre : Measurable fun (x : ℕ → S) (s : Fin (m + 1)) ↦ x s.1 :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.1
  have hm₁ : ∀ j ∈ (univ : Finset (Fin M)), MeasurableSet (sets₁ j) :=
    fun j _ ↦ hmeas_pre (measurableSet_singleton (W j))
  have hm₂ : ∀ j ∈ (univ : Finset (Fin M)), MeasurableSet (sets₂ j) := fun j _ ↦ by
    dsimp only [sets₂]; split_ifs
    · exact (hmeas_pre (measurableSet_singleton (W i))).inter
        ((measurable_pi_apply (m + τ)) (measurableSet_singleton y))
    · exact hm₁ j (mem_univ j)
  have hinter₁ : (⋂ j ∈ (univ : Finset (Fin M)), f j ⁻¹' sets₁ j) =
      {ω | historyTuple o (m + 1) ω = W} := by
    ext ω; simp [f, sets₁, funext_iff, historyTuple_apply]
  have hinter₂ : (⋂ j ∈ (univ : Finset (Fin M)), f j ⁻¹' sets₂ j) =
      {ω | historyTuple o (m + 1) ω = W ∧ o i (m + τ) ω = y} := by
    ext ω
    simp only [Set.mem_iInter, mem_univ, forall_true_left, Set.mem_preimage, Set.mem_ofPred_eq,
      f, sets₂, sets₁]
    refine ⟨fun h ↦ ?_, fun ⟨hW, hy⟩ j ↦ ?_⟩
    · have hi := h i; simp only [↓reduceIte] at hi
      refine ⟨funext fun j ↦ funext fun s ↦ ?_, hi.2⟩
      rw [historyTuple_apply]
      by_cases hji : j = i
      · subst hji; exact congr_fun hi.1 s
      · exact congr_fun (by simpa [hji] using h j) s
    · have hj : (fun s : Fin (m + 1) ↦ o j s.1 ω) = W j := by
        ext s; simpa [historyTuple_apply] using congr_fun (congr_fun hW j) s
      by_cases hji : j = i
      · subst hji; simp [hj, hy]
      · simp [hji, hj]
  have hp₁ := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIndep.iIndepFun) univ hm₁
  have hp₂ := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIndep.iIndepFun) univ hm₂
  rw [hinter₁] at hp₁; rw [hinter₂] at hp₂
  have hprod : ∏ j : Fin M, P_meas (f j ⁻¹' sets₂ j) =
      (∏ j : Fin M, P_meas (f j ⁻¹' sets₁ j)) *
        ENNReal.ofReal ((P i ^ τ) (W i (Fin.last m)) y) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i),
      ← Finset.mul_prod_erase univ (fun j ↦ P_meas (f j ⁻¹' sets₁ j)) (mem_univ i),
      show ∏ j ∈ univ.erase i, P_meas (f j ⁻¹' sets₂ j) =
        ∏ j ∈ univ.erase i, P_meas (f j ⁻¹' sets₁ j) from
        prod_congr rfl fun j hj ↦ by simp [sets₂, ne_of_mem_erase hj],
      show P_meas (f i ⁻¹' sets₂ i) =
        P_meas (f i ⁻¹' sets₁ i) * ENNReal.ofReal ((P i ^ τ) (W i (Fin.last m)) y) by
        simp only [f, sets₂, sets₁, ↓reduceIte]
        exact markov_prefix_and_future_measure hP (hIndep.measurable i) hMC m τ (W i) y]
    ring
  rw [Measure.real, Measure.real, hp₂, hprod, ← hp₁, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (((hP.isStochasticMatrix i).pow τ).nonneg _ _)]

/-- Total-variation contraction of the $\tau$-step transition expectation of agent $i$'s noisy
operator against the stationary local operator $\bar G_i(\theta)$:
$\|\sum_{y \in \mathcal{S}} (P_i^\tau)_{s, y} G_i(\theta, y) - \bar G_i(\theta)\|_2 \le
4 L (c_i \rho_i^\tau) (\|\theta - \theta^\star\|_2 + \sigma)$. -/
theorem norm_markovRowOp_sub_localTrueOp_le
    {d M : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (θ_star θ : EuclideanSpace ℝ (Fin d)) (i : Fin M) (s : S) (τ : ℕ) :
    ‖(∑ y : S, (P i ^ τ) s y • G i θ y) - localTrueOp G hP.stationaryDist i θ‖ ≤
      4 * L * (hP.mixingConst i * (hP.mixingRate i) ^ τ) *
        (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by
  rw [localTrueOp_apply]
  set B := 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star)
  have hB_nn : 0 ≤ B := by
    have hL : 0 ≤ L := zero_le_one.trans hG.one_le_L
    have hσ : 0 ≤ noiseParam hM σ_vec θ_star :=
      zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
    have hθ : 0 ≤ ‖θ - θ_star‖ := norm_nonneg _
    positivity
  have htv := ProbabilityTheory.norm_sum_smul_sub_le_two_mul_tvDistVec
    ((P i ^ τ) s) (hP.stationaryDist i) (fun y ↦ G i θ y) (fun y ↦ norm_noisy_le hM hG θ_star θ i y)
  have hmix := hP.eqn_tv_vec i s τ
  calc ‖(∑ y : S, (P i ^ τ) s y • G i θ y) - ∑ y : S, hP.stationaryDist i y • G i θ y‖
      ≤ 2 * tvDistVec ((P i ^ τ) s) (hP.stationaryDist i) * B := htv
    _ ≤ 2 * (hP.mixingConst i * (hP.mixingRate i) ^ τ) * B := by gcongr
    _ = 4 * L * (hP.mixingConst i * (hP.mixingRate i) ^ τ) *
          (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by dsimp only [B]; ring

/-- Corollary 3 (`\label{corr::markov}`, L1070–1076): for each agent
$i \in [M]$, fixed parameter $\theta \in \mathbb{R}^d$, and integers $\tau \le k$,
$\|\mathbb{E}[G_i(\theta, o_{i, k}) \mid o_{i, k-\tau}] - \bar G_i(\theta)\|_2 \le
8 L \rho^\tau (\|\theta - \theta^\star\|_2 + \sigma)$ almost surely under $\mathbb{P}$. -/
theorem corr_markov {d M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (ho : ∀ j n, Measurable (o j n))
    (hMC : IsMarkovChainSampling hP o P_meas)
    (θ_star θ : EuclideanSpace ℝ (Fin d)) (i : Fin M) {τ k : ℕ} (hτk : τ ≤ k) :
    ∀ᵐ ω ∂P_meas,
      ‖P_meas[fun ω' ↦ G i θ (o i k ω') |
          MeasurableSpace.comap (o i (k - τ)) ‹MeasurableSpace S›] ω -
        localTrueOp G hP.stationaryDist i θ‖ ≤
        8 * L * (hP.maxMixingRate hM) ^ τ *
          (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by
  classical
  set m := k - τ
  have hmk : m + τ = k := Nat.sub_add_cancel hτk
  have hm : MeasurableSpace.comap (o i m) ‹MeasurableSpace S› ≤ ‹MeasurableSpace Ω› :=
    (ho i m).comap_le
  have : IsFiniteMeasure (P_meas.trim hm) := isFiniteMeasure_trim hm
  let rowFn : S → EuclideanSpace ℝ (Fin d) := fun x ↦ ∑ y : S, (P i ^ τ) x y • G i θ y
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ rowFn (o i m ω)
  let f : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ G i θ (o i k ω)
  have hf_int : Integrable f P_meas := by
    have : IsFiniteMeasure (P_meas.map (o i k)) := Measure.isFiniteMeasure_map P_meas (o i k)
    exact (Integrable.of_finite (f := fun x ↦ G i θ x)).comp_measurable (ho i k)
  have hg_int : Integrable g P_meas := by
    have : IsFiniteMeasure (P_meas.map (o i m)) := Measure.isFiniteMeasure_map P_meas (o i m)
    exact (Integrable.of_finite (f := rowFn)).comp_measurable (ho i m)
  have hg_sm : AEStronglyMeasurable[MeasurableSpace.comap (o i m) ‹MeasurableSpace S›] g P_meas :=
    ((measurable_of_countable rowFn).stronglyMeasurable.comp_measurable
      (comap_measurable (o i m))).aestronglyMeasurable
  have hset_eq : ∀ s : Set Ω,
      MeasurableSet[MeasurableSpace.comap (o i m) ‹MeasurableSpace S›] s → P_meas s < ∞ →
      ∫ ω in s, g ω ∂P_meas = ∫ ω in s, f ω ∂P_meas := by
    rintro s ⟨B, _, rfl⟩ _
    have hs_meas : MeasurableSet ((o i m) ⁻¹' B) := ho i m (Set.to_countable B).measurableSet
    rw [← integral_indicator hs_meas, ← integral_indicator hs_meas,
      show (o i m ⁻¹' B).indicator g = fun ω ↦ if o i m ω ∈ B then rowFn (o i m ω) else 0 by
        ext ω; by_cases h : o i m ω ∈ B <;> simp [h, g],
      show (o i m ⁻¹' B).indicator f =
          fun ω ↦ if (o i m ω, o i (m + τ) ω).1 ∈ B then G i θ (o i m ω, o i (m + τ) ω).2 else 0 by
        ext ω; by_cases h : o i m ω ∈ B <;> simp [h, f, hmk],
      integral_comp_fintype (o i m) (ho i m) (fun x ↦ if x ∈ B then rowFn x else 0),
      integral_comp_fintype (fun ω ↦ (o i m ω, o i (m + τ) ω)) ((ho i m).prodMk (ho i (m + τ)))
        (fun p : S × S ↦ if p.1 ∈ B then G i θ p.2 else 0),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ B
    · simp only [hx, ↓reduceIte, rowFn, smul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [show {ω | (o i m ω, o i (m + τ) ω) = (x, y)} =
            {ω | o i m ω = x ∧ o i (m + τ) ω = y} by ext ω; simp [Prod.ext_iff],
        markov_pair_measure_real hP (ho i) hMC m τ x y, mul_smul]
    · simp [hx]
  filter_upwards [ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) hset_eq hg_sm] with ω hω
  rw [← hω]
  have h1 := norm_markovRowOp_sub_localTrueOp_le hM hG hP θ_star θ i (o i m ω) τ
  have hpow : (hP.mixingRate i) ^ τ ≤ (hP.maxMixingRate hM) ^ τ :=
    pow_le_pow_left₀ (hP.mixingRate_mem_Ioo i).1.le (hP.mixingRate_le_maxMixingRate hM i) τ
  have hL : 0 ≤ L := zero_le_one.trans hG.one_le_L
  have hσ : 0 ≤ ‖θ - θ_star‖ + noiseParam hM σ_vec θ_star :=
    add_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star))
  rw [hP.mixingConst_apply] at h1
  calc ‖g ω - localTrueOp G hP.stationaryDist i θ‖
      ≤ 4 * L * (2 * (hP.mixingRate i) ^ τ) *
          (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := h1
    _ ≤ 4 * L * (2 * (hP.maxMixingRate hM) ^ τ) *
          (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by gcongr
    _ = 8 * L * (hP.maxMixingRate hM) ^ τ *
          (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by ring

/-- Joint-history Markov tower identity across $M$ independent agents: for any vectors $X, Y$
measurable with respect to the joint observation prefix `historyTuple o (m + 1)` up to step $m$,
$\mathbb{E}[\langle X, G_i(Y, o_{i, m+\tau}) - \bar G_i(Y)\rangle] =
\mathbb{E}[\langle X, \sum_{y \in \mathcal{S}} (P_i^\tau)_{o_{i, m}, y} G_i(Y, y) -
\bar G_i(Y)\rangle]$. -/
theorem integral_inner_historyTuple_noisy_sub_localTrueOp
    {d M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas) (m τ : ℕ) (i : Fin M)
    (X Y : (Fin M → Fin (m + 1) → S) → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪X (historyTuple o (m + 1) ω),
        G i (Y (historyTuple o (m + 1) ω)) (o i (m + τ) ω) -
          localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ ∂P_meas =
      ∫ ω, ⟪X (historyTuple o (m + 1) ω),
        (∑ y : S, (P i ^ τ) (o i m ω) y • G i (Y (historyTuple o (m + 1) ω)) y) -
          localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ ∂P_meas := by
  have hm_hist : Measurable (historyTuple o (m + 1)) :=
    measurable_historyTuple hIndep.measurable (m + 1)
  have hm_pair : Measurable fun ω ↦ (historyTuple o (m + 1) ω, o i (m + τ) ω) :=
    hm_hist.prodMk (hIndep.measurable i (m + τ))
  let H₁ : (Fin M → Fin (m + 1) → S) × S → ℝ := fun p ↦
    ⟪X p.1, G i (Y p.1) p.2 - localTrueOp G hP.stationaryDist i (Y p.1)⟫_ℝ
  let H₂ : (Fin M → Fin (m + 1) → S) → ℝ := fun W ↦
    ⟪X W, (∑ y : S, (P i ^ τ) (W i (Fin.last m)) y • G i (Y W) y) -
      localTrueOp G hP.stationaryDist i (Y W)⟫_ℝ
  rw [show (fun ω ↦ ⟪X (historyTuple o (m + 1) ω),
        G i (Y (historyTuple o (m + 1) ω)) (o i (m + τ) ω) -
          localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ) =
      fun ω ↦ H₁ (historyTuple o (m + 1) ω, o i (m + τ) ω) from rfl,
    show (fun ω ↦ ⟪X (historyTuple o (m + 1) ω),
        (∑ y : S, (P i ^ τ) (o i m ω) y • G i (Y (historyTuple o (m + 1) ω)) y) -
          localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ) =
      fun ω ↦ H₂ (historyTuple o (m + 1) ω) by ext ω; simp [H₂, historyTuple_apply],
    integral_comp_fintype _ hm_pair H₁, integral_comp_fintype _ hm_hist H₂, Fintype.sum_prod_type]
  refine sum_congr rfl fun W _ ↦ ?_
  have hrow_sum : ∑ y : S, (P i ^ τ) (W i (Fin.last m)) y = 1 :=
    ((hP.isStochasticMatrix i).pow τ).row_sum _
  have hinner_sum : ∑ y : S, (P i ^ τ) (W i (Fin.last m)) y * H₁ (W, y) = H₂ W := by
    dsimp only [H₁, H₂]
    calc ∑ y : S, (P i ^ τ) (W i (Fin.last m)) y *
            ⟪X W, G i (Y W) y - localTrueOp G hP.stationaryDist i (Y W)⟫_ℝ
        = ⟪X W, ∑ y : S, (P i ^ τ) (W i (Fin.last m)) y •
            (G i (Y W) y - localTrueOp G hP.stationaryDist i (Y W))⟫_ℝ := by
          rw [inner_sum]; exact sum_congr rfl fun _ _ ↦ (real_inner_smul_right _ _ _).symm
      _ = ⟪X W, (∑ y : S, (P i ^ τ) (W i (Fin.last m)) y • G i (Y W) y) -
            localTrueOp G hP.stationaryDist i (Y W)⟫_ℝ := by
          congr 1; simp_rw [smul_sub]; rw [sum_sub_distrib, ← sum_smul, hrow_sum, one_smul]
  calc ∑ y : S, P_meas.real {ω | (historyTuple o (m + 1) ω, o i (m + τ) ω) = (W, y)} • H₁ (W, y)
      = ∑ y : S, P_meas.real {ω | historyTuple o (m + 1) ω = W} *
          ((P i ^ τ) (W i (Fin.last m)) y * H₁ (W, y)) := sum_congr rfl fun y _ ↦ by
        rw [smul_eq_mul, show {ω | (historyTuple o (m + 1) ω, o i (m + τ) ω) = (W, y)} =
            {ω | historyTuple o (m + 1) ω = W ∧ o i (m + τ) ω = y} by ext ω; simp [Prod.ext_iff],
          historyTuple_and_future_measure_real hP hIndep hMC m τ i W y, mul_assoc]
    _ = P_meas.real {ω | historyTuple o (m + 1) ω = W} • H₂ W := by
        rw [← Finset.mul_sum, hinner_sum, smul_eq_mul]

/-- Norm bound on the joint-history Markov expectation of $\langle X, G_i(Y, o_{i, m+\tau}) -
\bar G_i(Y)\rangle$ across $M$ independent agents. -/
theorem norm_integral_inner_historyTuple_noisy_sub_localTrueOp_le
    {d M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    (θ_star : EuclideanSpace ℝ (Fin d)) (m τ : ℕ) (i : Fin M)
    (X Y : (Fin M → Fin (m + 1) → S) → EuclideanSpace ℝ (Fin d)) :
    ‖∫ ω, ⟪X (historyTuple o (m + 1) ω),
        G i (Y (historyTuple o (m + 1) ω)) (o i (m + τ) ω) -
          localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ ∂P_meas‖ ≤
      4 * L * (hP.mixingConst i * (hP.mixingRate i) ^ τ) *
        ∫ ω, ‖X (historyTuple o (m + 1) ω)‖ *
          (‖Y (historyTuple o (m + 1) ω) - θ_star‖ + noiseParam hM σ_vec θ_star) ∂P_meas := by
  rw [integral_inner_historyTuple_noisy_sub_localTrueOp G hP hIndep hMC m τ i X Y]
  set κ := 4 * L * (hP.mixingConst i * (hP.mixingRate i) ^ τ)
  let Φ₁ : (Fin M → Fin (m + 1) → S) → ℝ := fun W ↦
    ‖⟪X W, (∑ y : S, (P i ^ τ) (W i (Fin.last m)) y • G i (Y W) y) -
      localTrueOp G hP.stationaryDist i (Y W)⟫_ℝ‖
  let Φ₂ : (Fin M → Fin (m + 1) → S) → ℝ := fun W ↦
    κ * (‖X W‖ * (‖Y W - θ_star‖ + noiseParam hM σ_vec θ_star))
  calc ‖∫ ω, ⟪X (historyTuple o (m + 1) ω),
          (∑ y : S, (P i ^ τ) (o i m ω) y • G i (Y (historyTuple o (m + 1) ω)) y) -
            localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ ∂P_meas‖
      ≤ ∫ ω, Φ₁ (historyTuple o (m + 1) ω) ∂P_meas := by
        rw [show (fun ω ↦ Φ₁ (historyTuple o (m + 1) ω)) = fun ω ↦
            ‖⟪X (historyTuple o (m + 1) ω),
              (∑ y : S, (P i ^ τ) (o i m ω) y • G i (Y (historyTuple o (m + 1) ω)) y) -
                localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ‖ by
          ext ω; simp [Φ₁, historyTuple_apply]]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Φ₂ (historyTuple o (m + 1) ω) ∂P_meas := by
        refine integral_mono
          (integrable_comp_historyTuple hIndep.measurable P_meas (m + 1) Φ₁)
          (integrable_comp_historyTuple hIndep.measurable P_meas (m + 1) Φ₂) fun ω ↦ ?_
        set W := historyTuple o (m + 1) ω
        have hrow := norm_markovRowOp_sub_localTrueOp_le hM hG hP θ_star (Y W) i
          (W i (Fin.last m)) τ
        exact (norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hrow (norm_nonneg _)).trans_eq (by dsimp [Φ₂]; ring))
    _ = κ * ∫ ω, ‖X (historyTuple o (m + 1) ω)‖ *
          (‖Y (historyTuple o (m + 1) ω) - θ_star‖ + noiseParam hM σ_vec θ_star) ∂P_meas :=
        integral_const_mul _ _

end MarkovConditioning

/-! ### 2. Markovian variance reduction (Lemma 3, L1082–1179) -/

section VarianceReduction

/-- Universal constant $C_{\mathrm{VR}} = 480 \ge 1$ in Lemma 3. -/
def vrMarkovConst : ℝ := 480

theorem one_le_vrMarkovConst : 1 ≤ vrMarkovConst := by norm_num [vrMarkovConst]

private def FactorsHist {M : ℕ} {S Ω α : Type*} (o : Fin M → ℕ → Ω → S) (N : ℕ) (f : Ω → α) :
    Prop :=
  ∃ Φ : (Fin M → Fin N → S) → α, ∀ ω, f ω = Φ (historyTuple o N ω)

private lemma FactorsHist.const {M : ℕ} {S Ω α : Type*} (o : Fin M → ℕ → Ω → S) (N : ℕ) (c : α) :
    FactorsHist o N (fun _ ↦ c) := ⟨fun _ ↦ c, fun _ ↦ rfl⟩

private lemma FactorsHist.obs {M N : ℕ} {S Ω : Type*} (o : Fin M → ℕ → Ω → S) (i : Fin M)
    {n : ℕ} (hn : n < N) : FactorsHist o N (o i n) :=
  ⟨fun W ↦ W i ⟨n, hn⟩, fun ω ↦ (historyTuple_apply o N ω i ⟨n, hn⟩).symm⟩

private lemma FactorsHist.comp {M N : ℕ} {S Ω α β : Type*} {o : Fin M → ℕ → Ω → S} {f : Ω → α}
    (hf : FactorsHist o N f) (g : α → β) : FactorsHist o N (fun ω ↦ g (f ω)) := by
  obtain ⟨Φ, hΦ⟩ := hf; exact ⟨fun W ↦ g (Φ W), fun ω ↦ congrArg g (hΦ ω)⟩

private lemma FactorsHist.comp₂ {M N : ℕ} {S Ω α β γ : Type*} {o : Fin M → ℕ → Ω → S}
    {f₁ : Ω → α} {f₂ : Ω → β} (h₁ : FactorsHist o N f₁) (h₂ : FactorsHist o N f₂)
    (g : α → β → γ) : FactorsHist o N (fun ω ↦ g (f₁ ω) (f₂ ω)) := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁; obtain ⟨Φ₂, hΦ₂⟩ := h₂
  exact ⟨fun W ↦ g (Φ₁ W) (Φ₂ W), fun ω ↦ by dsimp only; rw [hΦ₁ ω, hΦ₂ ω]⟩

private lemma FactorsHist.sum {M N : ℕ} {S Ω α ι : Type*} [AddCommMonoid α]
    {o : Fin M → ℕ → Ω → S} {s : Finset ι} {f : ι → Ω → α}
    (hf : ∀ i ∈ s, FactorsHist o N (f i)) : FactorsHist o N (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
  | @insert a s has ih =>
    obtain ⟨Φa, hΦa⟩ := hf a (mem_insert_self a s)
    obtain ⟨Φs, hΦs⟩ := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact ⟨fun W ↦ Φa W + Φs W, fun ω ↦ by
      dsimp only at hΦs ⊢; rw [sum_insert has, hΦa ω, hΦs ω]⟩

private lemma FactorsHist.global {d M H N : ℕ} {S Ω : Type*}
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : t * H ≤ N) : FactorsHist o N (fedhsaGlobal G o H η α_g θ₀ t) := by
  obtain ⟨Fg, hFg⟩ := exists_fedhsaGlobal_eq_comp_historyTuple G o H η α_g θ₀ t
  refine ⟨fun W ↦ Fg (fun j s ↦ W j ⟨s.1, s.2.trans_le ht⟩), fun ω ↦ (hFg ω).trans ?_⟩
  congr 1; ext j s; simp [historyTuple_apply]

private lemma FactorsHist.local_ {d M H N : ℕ} {S Ω : Type*}
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin M) {ℓ : ℕ} (hℓ : t * H + ℓ ≤ N) :
    FactorsHist o N (fedhsaLocal G o H η α_g θ₀ t i ℓ) := by
  obtain ⟨Fl, hFl⟩ := exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t i ℓ
  refine ⟨fun W ↦ Fl (fun j s ↦ W j ⟨s.1, s.2.trans_le hℓ⟩), fun ω ↦ (hFl ω).trans ?_⟩
  congr 1; ext j s; simp [historyTuple_apply]

private lemma FactorsHist.integrable {M N : ℕ} {S Ω E : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    [NormedAddCommGroup E] {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (P_meas : Measure Ω) [IsFiniteMeasure P_meas] {f : Ω → E} (hf : FactorsHist o N f) :
    Integrable f P_meas := by
  obtain ⟨Φ, hΦ⟩ := hf
  rw [show f = fun ω ↦ Φ (historyTuple o N ω) from funext hΦ]
  exact integrable_comp_historyTuple ho P_meas N Φ

private lemma norm_sum_range_sq_eq {d : ℕ} (K : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    ‖∑ ℓ ∈ range K, x ℓ‖ ^ 2 =
      (∑ ℓ ∈ range K, ‖x ℓ‖ ^ 2) + 2 * ∑ k ∈ range K, ∑ ℓ ∈ range k, ⟪x ℓ, x k⟫_ℝ := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, norm_add_sq_real, ih, sum_inner, sum_range_succ, sum_range_succ]; ring

private lemma sum_pow_sub_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑ ℓ ∈ range k, ρ ^ (k - ℓ) ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hle : ∑ ℓ ∈ range k, ρ ^ (k - ℓ) ≤ ∑ ℓ ∈ range k, ρ ^ (k - 1 - ℓ) :=
    sum_le_sum fun ℓ hℓ ↦ by
      have : ℓ < k := mem_range.mp hℓ
      rw [show k - ℓ = (k - 1 - ℓ) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ0 _) hρ1.le
  rw [Finset.sum_range_reflect (fun j ↦ ρ ^ j) k] at hle
  have htel : (1 - ρ) * ∑ j ∈ range k, ρ ^ j = 1 - ρ ^ k := by
    clear hle
    induction k with
    | zero => simp
    | succ m hm => rw [sum_range_succ, mul_add, hm, pow_succ]; ring
  exact hle.trans (by rw [le_div_iff₀ h1ρ, mul_comm, htel]; linarith [pow_nonneg hρ0 k])

private lemma integral_add_of_factorsHist {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsFiniteMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {g₁ g₂ : Ω → ℝ}
    (hg₁ : FactorsHist o N g₁) (hg₂ : FactorsHist o N g₂) :
    ∫ ω, (g₁ ω + g₂ ω) ∂P_meas = (∫ ω, g₁ ω ∂P_meas) + ∫ ω, g₂ ω ∂P_meas :=
  integral_add (hg₁.integrable ho P_meas) (hg₂.integrable ho P_meas)

private lemma integral_le_of_factorsHist {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsFiniteMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {f g : Ω → ℝ}
    (hf : FactorsHist o N f) (hg : FactorsHist o N g) (hpt : ∀ ω, f ω ≤ g ω) :
    ∫ ω, f ω ∂P_meas ≤ ∫ ω, g ω ∂P_meas :=
  integral_mono (hf.integrable ho P_meas) (hg.integrable ho P_meas) hpt

private lemma integral_sum_of_factorsHist {M N : ℕ} {S Ω ι E : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P_meas : Measure Ω} [IsFiniteMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, FactorsHist o N (f i)) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P_meas = ∑ i ∈ s, ∫ ω, f i ω ∂P_meas :=
  integral_finsetSum s fun i hi ↦ (hf i hi).integrable ho P_meas

private lemma integral_round_drift_mse_le {d M H : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    {f : Ω → ℝ} (hf : FactorsHist o ((t + 1) * H) f) (c₁ c₂ : ℝ)
    (hpt : ∀ ω : Ω, f ω ≤
      c₁ * (∑ i : Fin M, ∑ ℓ ∈ range H,
        ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2) +
      c₂ * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2) :
    ∫ ω, f ω ∂P_meas ≤
      c₁ * (∑ i : Fin M, ∑ ℓ ∈ range H,
        ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
          fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
      c₂ * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t := by
  have hg_fh : FactorsHist o ((t + 1) * H) (fedhsaGlobal G o H η α_g θ₀ t) :=
    FactorsHist.global G o η α_g θ₀ (Nat.mul_le_mul_right H (Nat.le_succ t))
  have hd_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o ((t + 1) * H)
      (fun ω ↦ ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2) :=
    fun i ℓ hℓ ↦ (FactorsHist.local_ G o η α_g θ₀ t i
      (by rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)).comp₂ hg_fh fun a b ↦ ‖a - b‖ ^ 2
  have hsum_fh := FactorsHist.sum (s := (univ : Finset (Fin M)))
    fun i _ ↦ FactorsHist.sum (hd_fh i)
  have hmse_fh := hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2
  refine (integral_le_of_factorsHist ho hf
    ((hsum_fh.comp (c₁ * ·)).comp₂ (hmse_fh.comp (c₂ * ·)) (· + ·)) hpt).trans_eq ?_
  rw [integral_add_of_factorsHist ho (hsum_fh.comp (c₁ * ·)) (hmse_fh.comp (c₂ * ·)),
    integral_const_mul, integral_const_mul, ← fedhsaMSE_def,
    integral_sum_of_factorsHist ho univ fun i _ ↦ FactorsHist.sum (hd_fh i)]
  congr 2; exact sum_congr rfl fun i _ ↦ integral_sum_of_factorsHist ho (range H) (hd_fh i)

private lemma avg_diff_sq_pt_le {d M H : ℕ} {S Ω : Type*} (hM : 0 < M) (hH : 0 < H)
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (L η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    {X : Fin M → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_lip : ∀ (i : Fin M), ∀ ℓ ∈ range H, ∀ ω : Ω,
      ‖X i ℓ ω‖ ≤ L * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖)
    (ω : Ω) :
    ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, X i ℓ ω‖ ^ 2 ≤
      (L ^ 2 / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
        ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← sum_product' (f := fun i ℓ ↦ X i ℓ ω)]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (univ ×ˢ range H)
    (fun p : Fin M × ℕ ↦ X p.1 p.2 ω)
  have hcard : ((univ ×ˢ range H : Finset (Fin M × ℕ)).card : ℝ) = (M : ℝ) * (H : ℝ) := by simp
  rw [hcard, sum_product' (f := fun i ℓ ↦ ‖X i ℓ ω‖ ^ 2)] at hcs
  calc (1 / ((M : ℝ) * (H : ℝ))) ^ 2 * ‖∑ p ∈ univ ×ˢ range H, X p.1 p.2 ω‖ ^ 2
      ≤ (1 / ((M : ℝ) * (H : ℝ))) ^ 2 *
          (((M : ℝ) * (H : ℝ)) * ∑ i : Fin M, ∑ ℓ ∈ range H, ‖X i ℓ ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ (1 / ((M : ℝ) * (H : ℝ))) ^ 2 * (((M : ℝ) * (H : ℝ)) * ∑ i : Fin M, ∑ ℓ ∈ range H,
          (L * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
            fedhsaGlobal G o H η α_g θ₀ t ω‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
          sum_le_sum fun ℓ hℓ ↦ pow_le_pow_left₀ (norm_nonneg _) (hX_lip i ℓ hℓ ω) 2)
          (by positivity)) (sq_nonneg _)
    _ = (L ^ 2 / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
          ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 := by
        simp_rw [mul_pow, ← mul_sum]; field_simp [hMH_pos.ne']

private lemma integral_avg_lip_diff_sq_le {d M H : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (L η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    {X : Fin M → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_hist : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o ((t + 1) * H) (X i ℓ))
    (hX_lip : ∀ (i : Fin M), ∀ ℓ ∈ range H, ∀ ω : Ω,
      ‖X i ℓ ω‖ ≤ L * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - θ_star‖) :
    ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, X i ℓ ω‖ ^ 2 ∂P_meas ≤
      (2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
          (∑ i : Fin M, ∑ ℓ ∈ range H,
            ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
              fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
        2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have hlhs_fh : FactorsHist o ((t + 1) * H)
      (fun ω ↦ ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, X i ℓ ω‖ ^ 2) :=
    (FactorsHist.sum fun i _ ↦ FactorsHist.sum (hX_hist i)).comp
      fun v ↦ ‖(1 / ((M : ℝ) * (H : ℝ))) • v‖ ^ 2
  refine integral_round_drift_mse_le G ho η α_g θ₀ θ_star t hlhs_fh
    (2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) (2 * L ^ 2) fun ω ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← sum_product' (f := fun i ℓ ↦ X i ℓ ω)]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (univ ×ˢ range H)
    (fun p : Fin M × ℕ ↦ X p.1 p.2 ω)
  have hcard : ((univ ×ˢ range H : Finset (Fin M × ℕ)).card : ℝ) = (M : ℝ) * (H : ℝ) := by simp
  rw [hcard, sum_product' (f := fun i ℓ ↦ ‖X i ℓ ω‖ ^ 2)] at hcs
  have hterm : ∀ (i : Fin M), ∀ ℓ ∈ range H, ‖X i ℓ ω‖ ^ 2 ≤
      2 * L ^ 2 * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 +
        2 * L ^ 2 * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 := fun i ℓ hℓ ↦ by
    set θ_l := fedhsaLocal G o H η α_g θ₀ t i ℓ ω
    set θ_g := fedhsaGlobal G o H η α_g θ₀ t ω
    have h1 : ‖X i ℓ ω‖ ^ 2 ≤ L ^ 2 * ‖θ_l - θ_star‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hX_lip i ℓ hℓ ω) 2).trans_eq (by ring)
    have h2 : ‖θ_l - θ_star‖ ^ 2 ≤ 2 * ‖θ_l - θ_g‖ ^ 2 + 2 * ‖θ_g - θ_star‖ ^ 2 := by
      simpa [sub_add_sub_cancel] using norm_add_sq_le_two_mul_add_sq (θ_l - θ_g) (θ_g - θ_star)
    nlinarith [sq_nonneg L]
  calc (1 / ((M : ℝ) * (H : ℝ))) ^ 2 * ‖∑ p ∈ univ ×ˢ range H, X p.1 p.2 ω‖ ^ 2
      ≤ (1 / ((M : ℝ) * (H : ℝ))) ^ 2 *
          (((M : ℝ) * (H : ℝ)) * ∑ i : Fin M, ∑ ℓ ∈ range H, ‖X i ℓ ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ (1 / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
          (2 * L ^ 2 * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
            fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 +
            2 * L ^ 2 * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2) := by
        rw [show (1 / ((M : ℝ) * (H : ℝ))) ^ 2 * (((M : ℝ) * (H : ℝ)) *
            ∑ i : Fin M, ∑ ℓ ∈ range H, ‖X i ℓ ω‖ ^ 2) =
          (1 / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H, ‖X i ℓ ω‖ ^ 2 by
            field_simp [hMH_pos.ne']]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum (hterm i)) (by positivity)
    _ = (2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
          (∑ i : Fin M, ∑ ℓ ∈ range H,
            ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2) +
          2 * L ^ 2 * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 := by
        simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hMH_pos.ne']

private lemma indep_obs_integral_inner_eq
    {d M : ℕ} {S Ω : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    {i j : Fin M} (hij : i ≠ j) (n₁ n₂ : ℕ) (φ ψ : S → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪φ (o i n₁ ω), ψ (o j n₂ ω)⟫_ℝ ∂P_meas =
      ⟪∫ ω, φ (o i n₁ ω) ∂P_meas, ∫ ω, ψ (o j n₂ ω) ∂P_meas⟫_ℝ := by
  cases nonempty_fintype S
  have hi : Measurable (o i n₁) := hIndep.measurable i n₁
  have hj : Measurable (o j n₂) := hIndep.measurable j n₂
  have hij_indep : IndepFun (o i n₁) (o j n₂) P_meas :=
    (hIndep.indepFun_pair hij).comp (measurable_pi_apply n₁) (measurable_pi_apply n₂)
  rw [show (fun ω ↦ ⟪φ (o i n₁ ω), ψ (o j n₂ ω)⟫_ℝ) =
      fun ω ↦ (fun p : S × S ↦ ⟪φ p.1, ψ p.2⟫_ℝ) (o i n₁ ω, o j n₂ ω) from rfl,
    integral_comp_fintype _ (hi.prodMk hj) (fun p : S × S ↦ ⟪φ p.1, ψ p.2⟫_ℝ),
    integral_comp_fintype _ hi φ, integral_comp_fintype _ hj ψ, Fintype.sum_prod_type, sum_inner]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [inner_sum]; refine sum_congr rfl fun y _ ↦ ?_
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp hij_indep) {x} {y}
    (measurableSet_singleton x) (measurableSet_singleton y)
  have hreal : P_meas.real {ω | (o i n₁ ω, o j n₂ ω) = (x, y)} =
      P_meas.real {ω | o i n₁ ω = x} * P_meas.real {ω | o j n₂ ω = y} := by
    have hpre : {ω | (o i n₁ ω, o j n₂ ω) = (x, y)} = (o i n₁ ⁻¹' {x}) ∩ (o j n₂ ⁻¹' {y}) := by
      ext ω; simp [Prod.ext_iff]
    rw [hpre, Measure.real, Measure.real, Measure.real, hind, ENNReal.toReal_mul]; rfl
  rw [hreal, smul_eq_mul, real_inner_smul_left, real_inner_smul_right, mul_assoc]

private lemma norm_integral_root_err_le
    {d M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} {i : Fin M} (hoi : ∀ k, Measurable (o i k))
    (hMC : IsMarkovChainSampling hP o P_meas) (θ_star : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖∫ ω, (G i θ_star (o i n ω) - localTrueOp G hP.stationaryDist i θ_star) ∂P_meas‖ ≤
      4 * L * (hP.mixingConst i * (hP.mixingRate i) ^ n) * noiseParam hM σ_vec θ_star := by
  have hm_pair : Measurable fun ω ↦ (o i 0 ω, o i (0 + n) ω) := (hoi 0).prodMk (hoi (0 + n))
  let H : S × S → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ G i θ_star p.2 - localTrueOp G hP.stationaryDist i θ_star
  have hid : ∫ ω, (G i θ_star (o i n ω) - localTrueOp G hP.stationaryDist i θ_star) ∂P_meas =
      ∑ x : S, P_meas.real {ω | o i 0 ω = x} •
        ((∑ y : S, (P i ^ n) x y • G i θ_star y) -
          localTrueOp G hP.stationaryDist i θ_star) := by
    rw [show (fun ω ↦ G i θ_star (o i n ω) - localTrueOp G hP.stationaryDist i θ_star) =
        fun ω ↦ H (o i 0 ω, o i (0 + n) ω) by ext ω; simp [H],
      integral_comp_fintype _ hm_pair H, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    have hrow_sum : ∑ y : S, (P i ^ n) x y = 1 := ((hP.isStochasticMatrix i).pow n).row_sum x
    calc ∑ y : S, P_meas.real {ω | (o i 0 ω, o i (0 + n) ω) = (x, y)} • H (x, y)
        = P_meas.real {ω | o i 0 ω = x} • ∑ y : S, (P i ^ n) x y • H (x, y) := by
          rw [smul_sum]; refine sum_congr rfl fun y _ ↦ ?_
          rw [show {ω | (o i 0 ω, o i (0 + n) ω) = (x, y)} =
              {ω | o i 0 ω = x ∧ o i (0 + n) ω = y} by ext ω; simp [Prod.ext_iff],
            markov_pair_measure_real hP hoi hMC 0 n x y, mul_smul]
      _ = P_meas.real {ω | o i 0 ω = x} •
            ((∑ y : S, (P i ^ n) x y • G i θ_star y) -
              localTrueOp G hP.stationaryDist i θ_star) := by
          congr 1; dsimp only [H]; simp_rw [smul_sub]
          rw [sum_sub_distrib, ← sum_smul, hrow_sum, one_smul]
  have hprob_sum : ∑ x : S, P_meas.real {ω | o i 0 ω = x} = 1 := by
    simpa using (integral_comp_fintype (μ := P_meas) (o i 0) (hoi 0) (fun _ : S ↦ (1 : ℝ))).symm
  rw [hid]
  set C := 4 * L * (hP.mixingConst i * (hP.mixingRate i) ^ n) * noiseParam hM σ_vec θ_star
  calc ‖∑ x : S, P_meas.real {ω | o i 0 ω = x} •
          ((∑ y : S, (P i ^ n) x y • G i θ_star y) -
            localTrueOp G hP.stationaryDist i θ_star)‖
      ≤ ∑ x : S, P_meas.real {ω | o i 0 ω = x} *
          ‖(∑ y : S, (P i ^ n) x y • G i θ_star y) -
            localTrueOp G hP.stationaryDist i θ_star‖ :=
        (norm_sum_le univ _).trans_eq (sum_congr rfl fun _ _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg])
    _ ≤ ∑ x : S, P_meas.real {ω | o i 0 ω = x} * C := sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left
          (by simpa [C] using norm_markovRowOp_sub_localTrueOp_le hM hG hP θ_star θ_star i x n)
          measureReal_nonneg
    _ = C := by rw [← Finset.sum_mul, hprob_sum, one_mul]

private lemma unscaled_vr_markov {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    (η α_g : ℝ) (hα : effectiveStepSize H η α_g ≠ 0)
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : hP.slowestMixingTime hM (effectiveStepSize H η α_g ^ 2) ≤ t) :
    ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
        (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
          localTrueOp G hP.stationaryDist i
            (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))‖ ^ 2 ∂P_meas ≤
      (vrMarkovConst / 2) *
        (((L ^ 2 / ((M : ℝ) * (H : ℝ))) *
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
                fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
          L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          L ^ 2 * effectiveStepSize H η α_g ^ 4 * noiseParam hM σ_vec θ_star ^ 2 +
          L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have hL : 0 ≤ L := zero_le_one.trans hG.one_le_L
  set α := effectiveStepSize H η α_g
  set σ := noiseParam hM σ_vec θ_star
  have hσ : 0 ≤ σ := zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
  set ρ := hP.maxMixingRate hM
  have hρ_mem := hP.maxMixingRate_mem_Ioo hM
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_mem.2
  let N := (t + 1) * H
  have ho_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o N (o i (t * H + ℓ)) := fun i ℓ hℓ ↦
    FactorsHist.obs o i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  have hl_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o N (fedhsaLocal G o H η α_g θ₀ t i ℓ) :=
    fun i ℓ hℓ ↦ FactorsHist.local_ G o η α_g θ₀ t i
      (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  let eRoot (i : Fin M) (ℓ : ℕ) (ω : Ω) :=
    G i θ_star (o i (t * H + ℓ) ω) - localTrueOp G hP.stationaryDist i θ_star
  let eTrue (i : Fin M) (ℓ : ℕ) (ω : Ω) :=
    localTrueOp G hP.stationaryDist i θ_star -
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)
  let eNoisy (i : Fin M) (ℓ : ℕ) (ω : Ω) :=
    G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) - G i θ_star (o i (t * H + ℓ) ω)
  have heR_fh : ∀ i, ∀ ℓ ∈ range H, FactorsHist o N (eRoot i ℓ) := fun i ℓ hℓ ↦
    (ho_fh i ℓ hℓ).comp fun s ↦ G i θ_star s - localTrueOp G hP.stationaryDist i θ_star
  have heT_fh : ∀ i, ∀ ℓ ∈ range H, FactorsHist o N (eTrue i ℓ) := fun i ℓ hℓ ↦
    (hl_fh i ℓ hℓ).comp fun θ ↦
      localTrueOp G hP.stationaryDist i θ_star - localTrueOp G hP.stationaryDist i θ
  have heN_fh : ∀ i, ∀ ℓ ∈ range H, FactorsHist o N (eNoisy i ℓ) := fun i ℓ hℓ ↦
    (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ) fun θ s ↦ G i θ s - G i θ_star s
  let avgSq (X : Fin M → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
    ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, X i ℓ ω‖ ^ 2
  have havg_fh : ∀ {X}, (∀ i, ∀ ℓ ∈ range H, FactorsHist o N (X i ℓ)) →
      FactorsHist o N (avgSq X) := fun hX ↦
    (FactorsHist.sum fun i _ ↦ FactorsHist.sum (hX i)).comp
      fun v ↦ ‖(1 / ((M : ℝ) * (H : ℝ))) • v‖ ^ 2
  let eTot (i : Fin M) (ℓ : ℕ) (ω : Ω) :=
    G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)
  have heTot_fh : ∀ i, ∀ ℓ ∈ range H, FactorsHist o N (eTot i ℓ) := fun i ℓ hℓ ↦
    (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ) fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ
  have hsplit_le : ∫ ω, avgSq eTot ω ∂P_meas ≤ 3 * ∫ ω, avgSq eRoot ω ∂P_meas +
      3 * ∫ ω, avgSq eTrue ω ∂P_meas + 3 * ∫ ω, avgSq eNoisy ω ∂P_meas := by
    have hf1 := (havg_fh heR_fh).comp (3 * ·)
    have hf2 := (havg_fh heT_fh).comp (3 * ·)
    have hf3 := (havg_fh heN_fh).comp (3 * ·)
    refine (integral_le_of_factorsHist hIndep.measurable (havg_fh heTot_fh)
      ((hf1.comp₂ hf2 (· + ·)).comp₂ hf3 (· + ·)) fun ω ↦ ?_).trans_eq ?_
    · have hid : ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, eTot i ℓ ω) =
          ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, eRoot i ℓ ω) +
          ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, eTrue i ℓ ω) +
          ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, eNoisy i ℓ ω) := by
        rw [← smul_add, ← smul_add, ← sum_add_distrib, ← sum_add_distrib]
        exact congrArg _ (sum_congr rfl fun _ _ ↦ by
          rw [← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ ↦ by dsimp only [eTot, eRoot, eTrue, eNoisy]; abel)
      exact (congrArg (‖·‖ ^ 2) hid).le.trans (norm_add_three_sq_le _ _ _)
    · rw [integral_add_of_factorsHist hIndep.measurable (hf1.comp₂ hf2 (· + ·)) hf3,
        integral_add_of_factorsHist hIndep.measurable hf1 hf2,
        integral_const_mul, integral_const_mul, integral_const_mul]
  have hI2 := integral_avg_lip_diff_sq_le (P_meas := P_meas) hM hH G hIndep.measurable L η α_g
    θ₀ θ_star t heT_fh fun i ℓ _ ω ↦ by
      rw [norm_sub_rev]; exact norm_localTrueOp_sub_le hG (hP.isProbDist_stationaryDist i) _ _
  have hI3 := integral_avg_lip_diff_sq_le (P_meas := P_meas) hM hH G hIndep.measurable L η α_g
    θ₀ θ_star t heN_fh fun i ℓ _ ω ↦ hG.lipschitz i _ _ _
  have hI1 : ∫ ω, avgSq eRoot ω ∂P_meas ≤
      80 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - ρ)) + 16 * L ^ 2 * α ^ 4 * σ ^ 2 := by
    let u (i : Fin M) (ω : Ω) := ∑ ℓ ∈ range H, eRoot i ℓ ω
    have hu_fh : ∀ i, FactorsHist o N (u i) := fun i ↦ FactorsHist.sum (heR_fh i)
    have hdecomp_I1 : ∫ ω, avgSq eRoot ω ∂P_meas = (1 / ((M : ℝ) * (H : ℝ))) ^ 2 *
        ((∑ i : Fin M, ∫ ω, ‖u i ω‖ ^ 2 ∂P_meas) +
          ∑ i : Fin M, ∑ j ∈ univ.erase i, ∫ ω, ⟪u i ω, u j ω⟫_ℝ ∂P_meas) := by
      have hpt : ∀ ω : Ω, avgSq eRoot ω = (1 / ((M : ℝ) * (H : ℝ))) ^ 2 *
          ((∑ i : Fin M, ‖u i ω‖ ^ 2) +
            ∑ i : Fin M, ∑ j ∈ univ.erase i, ⟪u i ω, u j ω⟫_ℝ) := fun ω ↦ by
        dsimp only [avgSq]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        congr 1; rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [← show ∀ i : Fin M, (∑ ℓ ∈ range H, eRoot i ℓ ω) = u i ω from fun _ ↦ rfl]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by
          rw [inner_sum]
          have hs := (Finset.add_sum_erase (s := univ)
            (f := fun j ↦ ⟪u i ω, u j ω⟫_ℝ) (mem_univ i)).symm
          rwa [real_inner_self_eq_norm_sq] at hs
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_add_of_factorsHist hIndep.measurable
          (FactorsHist.sum fun i _ ↦ (hu_fh i).comp (‖·‖ ^ 2))
          (FactorsHist.sum fun i _ ↦ FactorsHist.sum fun j _ ↦
            (hu_fh i).comp₂ (hu_fh j) (⟪·, ·⟫_ℝ)),
        integral_sum_of_factorsHist hIndep.measurable univ fun i _ ↦ (hu_fh i).comp (‖·‖ ^ 2),
        integral_sum_of_factorsHist hIndep.measurable univ fun i _ ↦
          FactorsHist.sum fun j _ ↦ (hu_fh i).comp₂ (hu_fh j) (⟪·, ·⟫_ℝ)]
      congr 2; exact sum_congr rfl fun i _ ↦ integral_sum_of_factorsHist hIndep.measurable
        (univ.erase i) fun j _ ↦ (hu_fh i).comp₂ (hu_fh j) (⟪·, ·⟫_ℝ)
    have hsame : ∀ i : Fin M, ∫ ω, ‖u i ω‖ ^ 2 ∂P_meas ≤
        80 * (H : ℝ) * L ^ 2 * σ ^ 2 / (1 - ρ) := fun i ↦ by
      have hu_eq : ∫ ω, ‖u i ω‖ ^ 2 ∂P_meas = (∑ ℓ ∈ range H, ∫ ω, ‖eRoot i ℓ ω‖ ^ 2 ∂P_meas) +
          2 * ∑ k ∈ range H, ∑ ℓ ∈ range k, ∫ ω, ⟪eRoot i ℓ ω, eRoot i k ω⟫_ℝ ∂P_meas := by
        have hf1 := FactorsHist.sum fun ℓ hℓ ↦ (heR_fh i ℓ hℓ).comp (‖·‖ ^ 2)
        have hf2 := FactorsHist.sum (s := range H) fun k hk ↦ FactorsHist.sum fun ℓ hℓ ↦
          (heR_fh i ℓ (mem_range.mpr ((mem_range.mp hℓ).trans (mem_range.mp hk)))).comp₂
            (heR_fh i k hk) (⟪·, ·⟫_ℝ)
        rw [integral_congr_ae (Filter.Eventually.of_forall
            fun ω ↦ norm_sum_range_sq_eq H (fun ℓ ↦ eRoot i ℓ ω)),
          integral_add_of_factorsHist hIndep.measurable hf1 (hf2.comp (2 * ·)), integral_const_mul,
          integral_sum_of_factorsHist hIndep.measurable (range H)
            fun ℓ hℓ ↦ (heR_fh i ℓ hℓ).comp (‖·‖ ^ 2),
          integral_sum_of_factorsHist hIndep.measurable (range H) fun k hk ↦
            FactorsHist.sum fun ℓ hℓ ↦
              (heR_fh i ℓ (mem_range.mpr ((mem_range.mp hℓ).trans (mem_range.mp hk)))).comp₂
                (heR_fh i k hk) (⟪·, ·⟫_ℝ)]
        congr 2; exact sum_congr rfl fun k hk ↦ integral_sum_of_factorsHist hIndep.measurable
          (range k) fun ℓ hℓ ↦
            (heR_fh i ℓ (mem_range.mpr ((mem_range.mp hℓ).trans (mem_range.mp hk)))).comp₂
              (heR_fh i k hk) (⟪·, ·⟫_ℝ)
      have hB1 : ∑ ℓ ∈ range H, ∫ ω, ‖eRoot i ℓ ω‖ ^ 2 ∂P_meas ≤
          16 * (H : ℝ) * L ^ 2 * σ ^ 2 / (1 - ρ) := by
        have hdiag : ∀ ℓ ∈ range H, ∫ ω, ‖eRoot i ℓ ω‖ ^ 2 ∂P_meas ≤ 16 * L ^ 2 * σ ^ 2 :=
          fun ℓ hℓ ↦ (integral_le_of_factorsHist hIndep.measurable ((heR_fh i ℓ hℓ).comp (‖·‖ ^ 2))
            (FactorsHist.const o N (16 * L ^ 2 * σ ^ 2)) fun ω ↦ by
              have hb := norm_noisy_sub_localTrueOp_le hM hG (hP.isProbDist_stationaryDist i)
                θ_star θ_star (o i (t * H + ℓ) ω)
              simp only [sub_self, norm_zero, zero_add] at hb
              exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)).trans_eq (by simp)
        have h1_le_inv : 1 ≤ 1 / (1 - ρ) := by rw [le_div_iff₀ h1ρ]; linarith [hρ_mem.1]
        have hsum1 : ∑ ℓ ∈ range H, ∫ ω, ‖eRoot i ℓ ω‖ ^ 2 ∂P_meas ≤ 16 * (H : ℝ) * L ^ 2 * σ ^ 2 :=
          (sum_le_sum hdiag).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; ring)
        exact (hsum1.trans (le_mul_of_one_le_right (by positivity) h1_le_inv)).trans_eq (by ring)
      have hB2 : 2 * ∑ k ∈ range H, ∑ ℓ ∈ range k, ∫ ω, ⟪eRoot i ℓ ω, eRoot i k ω⟫_ℝ ∂P_meas ≤
          64 * (H : ℝ) * L ^ 2 * σ ^ 2 / (1 - ρ) := by
        have hpair : ∀ k ∈ range H, ∀ ℓ ∈ range k,
            ∫ ω, ⟪eRoot i ℓ ω, eRoot i k ω⟫_ℝ ∂P_meas ≤
              32 * L ^ 2 * σ ^ 2 * ρ ^ (k - ℓ) := fun k _ ℓ hℓ ↦ by
          have hlt : ℓ < k := mem_range.mp hℓ
          set m := t * H + ℓ
          have hmk : m + (k - ℓ) = t * H + k := by omega
          let X : (Fin M → Fin (m + 1) → S) → EuclideanSpace ℝ (Fin d) :=
            fun W ↦ G i θ_star (W i (Fin.last m)) - localTrueOp G hP.stationaryDist i θ_star
          rw [show (fun ω ↦ ⟪eRoot i ℓ ω, eRoot i k ω⟫_ℝ) =
              fun ω ↦ ⟪X (historyTuple o (m + 1) ω),
                G i θ_star (o i (m + (k - ℓ)) ω) - localTrueOp G hP.stationaryDist i θ_star⟫_ℝ by
            ext ω; simp [eRoot, X, hmk, historyTuple_apply]; rfl]
          have hnb := norm_integral_inner_historyTuple_noisy_sub_localTrueOp_le
            hM hG hP hIndep hMC θ_star m (k - ℓ) i X (fun _ ↦ θ_star)
          have hX_le : ∫ ω, ‖X (historyTuple o (m + 1) ω)‖ * (‖θ_star - θ_star‖ + σ) ∂P_meas ≤
              4 * L * σ ^ 2 :=
            (integral_mono (integrable_comp_historyTuple hIndep.measurable P_meas (m + 1)
                fun W ↦ ‖X W‖ * (‖θ_star - θ_star‖ + σ))
              (integrable_const (4 * L * σ ^ 2)) fun ω ↦ by
                have hb := norm_noisy_sub_localTrueOp_le hM hG (hP.isProbDist_stationaryDist i)
                  θ_star θ_star (historyTuple o (m + 1) ω i (Fin.last m))
                simp only [sub_self, norm_zero, zero_add] at hb ⊢
                exact (mul_le_mul_of_nonneg_right hb hσ).trans_eq (by ring)).trans_eq (by simp)
          have hpow : (hP.mixingRate i) ^ (k - ℓ) ≤ ρ ^ (k - ℓ) :=
            pow_le_pow_left₀ (hP.mixingRate_mem_Ioo i).1.le
              (hP.mixingRate_le_maxMixingRate hM i) (k - ℓ)
          rw [hP.mixingConst_apply] at hnb
          have h0 : 0 ≤ (hP.mixingRate i) ^ (k - ℓ) :=
            pow_nonneg (hP.mixingRate_mem_Ioo i).1.le _
          have hle1 := (Real.le_norm_self _).trans
            (hnb.trans (mul_le_mul_of_nonneg_left hX_le (by positivity)))
          have hle2 : 4 * L * (2 * (hP.mixingRate i) ^ (k - ℓ)) * (4 * L * σ ^ 2) ≤
              4 * L * (2 * ρ ^ (k - ℓ)) * (4 * L * σ ^ 2) := by gcongr
          exact (hle1.trans hle2).trans_eq (by ring)
        have hsum_k : ∀ k ∈ range H, ∑ ℓ ∈ range k, ∫ ω, ⟪eRoot i ℓ ω, eRoot i k ω⟫_ℝ ∂P_meas ≤
            32 * L ^ 2 * σ ^ 2 * (1 / (1 - ρ)) := fun k hk ↦
          (sum_le_sum (hpair k hk)).trans (((Finset.mul_sum ..).symm).le.trans
            (mul_le_mul_of_nonneg_left (sum_pow_sub_le_inv_one_sub hρ_mem.1.le hρ_mem.2 k)
              (by positivity)))
        refine (mul_le_mul_of_nonneg_left (sum_le_sum hsum_k) zero_le_two).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]; ring
      rw [hu_eq]; exact (add_le_add hB1 hB2).trans_eq (by ring)
    have hcross : ∀ (i : Fin M), ∀ j ∈ univ.erase i,
        ∫ ω, ⟪u i ω, u j ω⟫_ℝ ∂P_meas ≤ 16 * (H : ℝ) ^ 2 * L ^ 2 * α ^ 4 * σ ^ 2 := by
      intro i j hj
      have hij : i ≠ j := (ne_of_mem_erase hj).symm
      have hexp : ∫ ω, ⟪u i ω, u j ω⟫_ℝ ∂P_meas =
          ∑ ℓ₁ ∈ range H, ∑ ℓ₂ ∈ range H, ∫ ω, ⟪eRoot i ℓ₁ ω, eRoot j ℓ₂ ω⟫_ℝ ∂P_meas := by
        have hpt : ∀ ω, ⟪u i ω, u j ω⟫_ℝ =
            ∑ ℓ₁ ∈ range H, ∑ ℓ₂ ∈ range H, ⟪eRoot i ℓ₁ ω, eRoot j ℓ₂ ω⟫_ℝ := fun ω ↦ by
          dsimp only [u]; rw [sum_inner]; simp_rw [inner_sum]
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
          integral_sum_of_factorsHist hIndep.measurable (range H) fun ℓ₁ h1 ↦
            FactorsHist.sum fun ℓ₂ h2 ↦ (heR_fh i ℓ₁ h1).comp₂ (heR_fh j ℓ₂ h2) (⟪·, ·⟫_ℝ)]
        exact sum_congr rfl fun ℓ₁ h1 ↦ integral_sum_of_factorsHist hIndep.measurable (range H)
          fun ℓ₂ h2 ↦ (heR_fh i ℓ₁ h1).comp₂ (heR_fh j ℓ₂ h2) (⟪·, ·⟫_ℝ)
      have hsingle : ∀ (q : Fin M) (ℓ : ℕ), ‖∫ ω, eRoot q ℓ ω ∂P_meas‖ ≤ 4 * L * α ^ 2 * σ :=
        fun q ℓ ↦
          (norm_integral_root_err_le hM hG hP (hIndep.measurable q) hMC θ_star (t * H + ℓ)).trans
            (by
              have hle : hP.slowestMixingTime hM (α ^ 2) ≤ t * H + ℓ :=
                ht.trans (Nat.le_add_right_of_le (Nat.le_mul_of_pos_right t hH))
              have h2 := hP.mixingConst_mul_mixingRate_pow_le_of_ge_slowestMixingTime
                hM (sq_pos_of_ne_zero hα) q hle
              gcongr)
      have hcell : ∀ ℓ₁ ∈ range H, ∀ ℓ₂ ∈ range H,
          ∫ ω, ⟪eRoot i ℓ₁ ω, eRoot j ℓ₂ ω⟫_ℝ ∂P_meas ≤ 16 * L ^ 2 * α ^ 4 * σ ^ 2 := by
        intro ℓ₁ _ ℓ₂ _
        rw [indep_obs_integral_inner_eq hIndep hij (t * H + ℓ₁) (t * H + ℓ₂)
          (fun x ↦ G i θ_star x - localTrueOp G hP.stationaryDist i θ_star)
          (fun y ↦ G j θ_star y - localTrueOp G hP.stationaryDist j θ_star)]
        exact (real_inner_le_norm _ _).trans
          ((mul_le_mul (hsingle i ℓ₁) (hsingle j ℓ₂) (norm_nonneg _) (by positivity)).trans_eq
            (by ring))
      rw [hexp]
      exact (sum_le_sum fun ℓ₁ h1 ↦ sum_le_sum (hcell ℓ₁ h1)).trans_eq
        (by simp only [sum_const, card_range, nsmul_eq_mul]; ring)
    have hsum_same : ∑ i : Fin M, ∫ ω, ‖u i ω‖ ^ 2 ∂P_meas ≤
        80 * (M : ℝ) * (H : ℝ) * L ^ 2 * σ ^ 2 / (1 - ρ) :=
      (sum_le_sum fun i _ ↦ hsame i).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have hsum_cross : ∑ i : Fin M, ∑ j ∈ univ.erase i, ∫ ω, ⟪u i ω, u j ω⟫_ℝ ∂P_meas ≤
        16 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * L ^ 2 * α ^ 4 * σ ^ 2 := by
      have herase_le : ∀ i : Fin M, ∑ j ∈ univ.erase i, ∫ ω, ⟪u i ω, u j ω⟫_ℝ ∂P_meas ≤
          (M : ℝ) * (16 * (H : ℝ) ^ 2 * L ^ 2 * α ^ 4 * σ ^ 2) := fun i ↦
        (sum_le_sum (hcross i)).trans (by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (card_erase_le (s := univ) (a := i)).trans_eq (by simp))
            (by positivity))
      exact (sum_le_sum fun i _ ↦ herase_le i).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    rw [hdecomp_I1]
    exact (mul_le_mul_of_nonneg_left (add_le_add hsum_same hsum_cross) (sq_nonneg _)).trans_eq
      (by field_simp [hMH_pos.ne', h1ρ.ne'])
  set D := ∑ i : Fin M, ∑ ℓ ∈ range H,
    ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas
  set T1 : ℝ := (L ^ 2 / ((M : ℝ) * (H : ℝ))) * D
  set T2 : ℝ := L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t
  set T3 : ℝ := L ^ 2 * α ^ 4 * σ ^ 2
  set T4 : ℝ := L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - ρ))
  have hT1 : 0 ≤ T1 := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hT2 : 0 ≤ T2 := mul_nonneg (sq_nonneg L) (fedhsaMSE_nonneg G o H η α_g θ₀ θ_star P_meas t)
  have hT3 : 0 ≤ T3 := by positivity
  have hT4 : 0 ≤ T4 := by positivity
  rw [vrMarkovConst]; dsimp only [avgSq, eTot] at hsplit_le
  have h1 : 3 * ∫ ω, avgSq eRoot ω ∂P_meas ≤ 240 * T4 + 48 * T3 :=
    (mul_le_mul_of_nonneg_left hI1 (by positivity)).trans_eq (by dsimp [T3, T4]; ring)
  have h2 : 3 * ∫ ω, avgSq eTrue ω ∂P_meas ≤ 6 * T1 + 6 * T2 :=
    (mul_le_mul_of_nonneg_left hI2 (by positivity)).trans_eq (by dsimp [T1, T2, D]; ring)
  have h3 : 3 * ∫ ω, avgSq eNoisy ω ∂P_meas ≤ 6 * T1 + 6 * T2 :=
    (mul_le_mul_of_nonneg_left hI3 (by positivity)).trans_eq (by dsimp [T1, T2, D]; ring)
  linarith

/-- Lemma 3 (`\label{lem::vr_markov}`, L1082–1090): under Assumptions 1, 3, and 4, for every round
$t \ge \bar\tau = \tau(\alpha^2)$,
$2 \alpha^2 \mathbb{E}[\|\frac{1}{M H} \sum_{i=1}^M \sum_{\ell=0}^{H-1} (G_i(\theta_{i, \ell}^{(t)},
o_{i, tH+\ell}) - \bar G_i(\theta_{i, \ell}^{(t)}))\|_2^2] \le C_{\mathrm{VR}} \bigl(
\frac{L^2 \alpha^2}{M H} \sum_{i, \ell} \mathbb{E}[\|\theta_{i, \ell}^{(t)} -
\bar\theta^{(t)}\|_2^2] + L^2 \alpha^2 d_t + L^2 \alpha^6 \sigma^2 +
\frac{L^2 \alpha^2 \sigma^2}{M H (1 - \rho)}\bigr)$. -/
theorem lem_vr_markov {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    (η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : hP.slowestMixingTime hM (effectiveStepSize H η α_g ^ 2) ≤ t) :
    2 * effectiveStepSize H η α_g ^ 2 *
        ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
            localTrueOp G hP.stationaryDist i
              (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))‖ ^ 2 ∂P_meas ≤
      vrMarkovConst *
        (((L ^ 2 * effectiveStepSize H η α_g ^ 2 / ((M : ℝ) * (H : ℝ))) *
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
                fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
          L ^ 2 * effectiveStepSize H η α_g ^ 2 *
            fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          L ^ 2 * effectiveStepSize H η α_g ^ 6 * noiseParam hM σ_vec θ_star ^ 2 +
          L ^ 2 * effectiveStepSize H η α_g ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  by_cases hα : effectiveStepSize H η α_g = 0
  · rw [hα]; norm_num
  · exact (mul_le_mul_of_nonneg_left
      (unscaled_vr_markov hM hH hG hP hIndep hMC η α_g hα θ₀ θ_star ht)
      (by positivity : 0 ≤ 2 * effectiveStepSize H η α_g ^ 2)).trans_eq (by ring)

end VarianceReduction

/-! ### 3. Expected round-update norm and Markovian one-step recursion (Lemma 4, L1183–1236) -/

section OneStepMarkov

/-- Universal constant $C_{U_2} = 484 \ge 1$ in Eq. (27). -/
def roundUpdateConst : ℝ := vrMarkovConst + 4

theorem one_le_roundUpdateConst : 1 ≤ roundUpdateConst := by
  norm_num [roundUpdateConst, vrMarkovConst]

/-- Universal constant $C_{\mathrm{step}} = 484 \ge 1$ in Lemma 4.
-/
def onestepMarkovConst : ℝ := roundUpdateConst

theorem one_le_onestepMarkovConst : 1 ≤ onestepMarkovConst := one_le_roundUpdateConst

private lemma avg_localTrueOp_decomp {d M H : ℕ} {S Ω : Type*} [Fintype S] (hH : 0 < H)
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) (o : Fin M → ℕ → Ω → S)
    (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
        localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) =
      ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          (localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
            localTrueOp G μ_dist i (fedhsaGlobal G o H η α_g θ₀ t ω))) +
        avgTrueOp G μ_dist (fedhsaGlobal G o H η α_g θ₀ t ω) := by
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hconst : (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ _ℓ ∈ range H,
      localTrueOp G μ_dist i (fedhsaGlobal G o H η α_g θ₀ t ω) =
      avgTrueOp G μ_dist (fedhsaGlobal G o H η α_g θ₀ t ω) := by
    rw [avgTrueOp_apply]
    simp_rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ H, ← smul_sum, smul_smul]
    congr 1; field_simp [hH_ne]
  rw [← hconst, ← smul_add, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ (sub_add_cancel _ _).symm

private lemma integral_avgTrueOp_round_sq_le {d M H : ℕ} {S Ω : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {μ_dist : Fin M → S → ℝ} (hμ : ∀ i, IsProbDist (μ_dist i))
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G μ_dist θ_star = 0) (t : ℕ) :
    ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
        localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)‖ ^ 2 ∂P_meas ≤
      (2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
          (∑ i : Fin M, ∑ ℓ ∈ range H,
            ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
              fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
        2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t := by
  have hl_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H,
      FactorsHist o ((t + 1) * H) (fedhsaLocal G o H η α_g θ₀ t i ℓ) := fun i ℓ hℓ ↦
    FactorsHist.local_ G o η α_g θ₀ t i (by rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  have hlhs_fh : FactorsHist o ((t + 1) * H) (fun ω ↦ ‖(1 / ((M : ℝ) * (H : ℝ))) •
      ∑ i : Fin M, ∑ ℓ ∈ range H,
        localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)‖ ^ 2) :=
    (FactorsHist.sum fun i _ ↦ FactorsHist.sum fun ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp (localTrueOp G μ_dist i)).comp
      fun v ↦ ‖(1 / ((M : ℝ) * (H : ℝ))) • v‖ ^ 2
  refine integral_round_drift_mse_le G ho η α_g θ₀ θ_star t hlhs_fh
    (2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) (2 * L ^ 2) fun ω ↦ ?_
  rw [avg_localTrueOp_decomp hH G μ_dist o η α_g θ₀ t ω]
  have hsplit := norm_add_sq_le_two_mul_add_sq
    ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
      (localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
        localTrueOp G μ_dist i (fedhsaGlobal G o H η α_g θ₀ t ω)))
    (avgTrueOp G μ_dist (fedhsaGlobal G o H η α_g θ₀ t ω))
  have hp1 := avg_diff_sq_pt_le hM hH G o L η α_g θ₀ t
    (X := fun i ℓ ω ↦ localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
      localTrueOp G μ_dist i (fedhsaGlobal G o H η α_g θ₀ t ω))
    (fun i _ _ ω ↦ norm_localTrueOp_sub_le hG (hμ i) _ _) ω
  have hp2 : ‖avgTrueOp G μ_dist (fedhsaGlobal G o H η α_g θ₀ t ω)‖ ^ 2 ≤
      L ^ 2 * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 := by
    have hlip := norm_avgTrueOp_sub_le hM hG hμ (fedhsaGlobal G o H η α_g θ₀ t ω) θ_star
    rw [hroot, sub_zero] at hlip
    exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (by ring)
  calc ‖_‖ ^ 2
      ≤ 2 * ‖_‖ ^ 2 + 2 * ‖avgTrueOp G μ_dist (fedhsaGlobal G o H η α_g θ₀ t ω)‖ ^ 2 := hsplit
    _ ≤ 2 * ((L ^ 2 / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
            ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2) +
          2 * (L ^ 2 * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 zero_le_two)
          (mul_le_mul_of_nonneg_left hp2 zero_le_two)
    _ = _ := by ring

/-- Unscaled expected squared norm of the round-$t$ average noisy operator (Eq. (27),
`\label{eqn::U2}` without the outer $\alpha^2$ factor), valid whenever $\alpha \neq 0$ and
$t \ge \tau(\alpha^2)$. -/
theorem integral_avgNoisyOp_norm_sq_le {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    (η α_g : ℝ) (hα : effectiveStepSize H η α_g ≠ 0)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0) {t : ℕ}
    (ht : hP.slowestMixingTime hM (effectiveStepSize H η α_g ^ 2) ≤ t) :
    ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
        G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ∂P_meas ≤
      roundUpdateConst *
        (((L ^ 2 / ((M : ℝ) * (H : ℝ))) *
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
                fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
          L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          L ^ 2 * effectiveStepSize H η α_g ^ 4 * noiseParam hM σ_vec θ_star ^ 2 +
          L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  let N := (t + 1) * H
  have ho_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o N (o i (t * H + ℓ)) := fun i ℓ hℓ ↦
    FactorsHist.obs o i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  have hl_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o N (fedhsaLocal G o H η α_g θ₀ t i ℓ) :=
    fun i ℓ hℓ ↦ FactorsHist.local_ G o η α_g θ₀ t i
      (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  let u₁ (ω : Ω) := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))
  let u₂ (ω : Ω) := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)
  have hu₁_fh : FactorsHist o N (fun ω ↦ ‖u₁ ω‖ ^ 2) :=
    ((FactorsHist.sum fun i _ ↦ FactorsHist.sum fun ℓ hℓ ↦ (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ)
      fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ).comp
      ((1 / ((M : ℝ) * (H : ℝ))) • ·)).comp (‖·‖ ^ 2)
  have hu₂_fh : FactorsHist o N (fun ω ↦ ‖u₂ ω‖ ^ 2) :=
    ((FactorsHist.sum fun i _ ↦ FactorsHist.sum fun ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp (localTrueOp G hP.stationaryDist i)).comp
      ((1 / ((M : ℝ) * (H : ℝ))) • ·)).comp (‖·‖ ^ 2)
  have htot_fh : FactorsHist o N (fun ω ↦ ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
      G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2) :=
    ((FactorsHist.sum fun i _ ↦ FactorsHist.sum fun ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ) (G i)).comp ((1 / ((M : ℝ) * (H : ℝ))) • ·)).comp
      (‖·‖ ^ 2)
  have hsplit : ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
        G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ∂P_meas ≤
      2 * ∫ ω, ‖u₁ ω‖ ^ 2 ∂P_meas + 2 * ∫ ω, ‖u₂ ω‖ ^ 2 ∂P_meas := by
    refine (integral_le_of_factorsHist hIndep.measurable htot_fh
      ((hu₁_fh.comp (2 * ·)).comp₂ (hu₂_fh.comp (2 * ·)) (· + ·)) fun ω ↦ ?_).trans_eq ?_
    · have hid : (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) = u₁ ω + u₂ ω := by
        dsimp only [u₁, u₂]; rw [← smul_add, ← sum_add_distrib]
        exact congrArg _ (sum_congr rfl fun _ _ ↦ by
          rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ (sub_add_cancel _ _).symm)
      rw [hid]; exact norm_add_sq_le_two_mul_add_sq _ _
    · rw [integral_add_of_factorsHist hIndep.measurable (hu₁_fh.comp (2 * ·)) (hu₂_fh.comp (2 * ·)),
        integral_const_mul, integral_const_mul]
  have hb1 := unscaled_vr_markov hM hH hG hP hIndep hMC η α_g hα θ₀ θ_star ht
  have hb2 := integral_avgTrueOp_round_sq_le (P_meas := P_meas) hM hH hG
    hP.isProbDist_stationaryDist hIndep.measurable η α_g θ₀ hroot t
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have hL : 0 ≤ L := zero_le_one.trans hG.one_le_L
  have hσ : 0 ≤ noiseParam hM σ_vec θ_star := zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  set D := ∑ i : Fin M, ∑ ℓ ∈ range H,
    ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas
  set T1 : ℝ := (L ^ 2 / ((M : ℝ) * (H : ℝ))) * D
  set T2 : ℝ := L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t
  set T3 : ℝ := L ^ 2 * effectiveStepSize H η α_g ^ 4 * noiseParam hM σ_vec θ_star ^ 2
  set T4 : ℝ := L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
    ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))
  have hT3_nn : 0 ≤ T3 := by positivity
  have hT4_nn : 0 ≤ T4 := by positivity
  have h2b1 : 2 * ∫ ω, ‖u₁ ω‖ ^ 2 ∂P_meas ≤ vrMarkovConst * (T1 + T2 + T3 + T4) :=
    (mul_le_mul_of_nonneg_left hb1 zero_le_two).trans_eq (by dsimp [T1, T2, T3, T4, D]; ring)
  have h2b2 : 2 * ∫ ω, ‖u₂ ω‖ ^ 2 ∂P_meas ≤ 4 * T1 + 4 * T2 :=
    (mul_le_mul_of_nonneg_left hb2 zero_le_two).trans_eq (by dsimp [T1, T2, D]; ring)
  rw [roundUpdateConst]; dsimp only [u₁, u₂] at hsplit h2b1 h2b2; linarith

/-- Expected squared round-update bound (`\label{eqn::U2}`, L1212–1213): under Assumptions 1, 3,
and 4 and $\bar G(\theta^\star) = 0$, for every round $t \ge \tau(\alpha^2)$,
$\mathbb{E}[U_2] = \alpha^2 \mathbb{E}[\|\frac{1}{M H} \sum_{i, \ell} G_i(\theta_{i, \ell}^{(t)},
o_{i, tH+\ell})\|_2^2]$ satisfies Eq. (27). -/
theorem integral_roundUpdate_norm_sq_le {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0) {t : ℕ}
    (ht : hP.slowestMixingTime hM (effectiveStepSize H η α_g ^ 2) ≤ t) :
    effectiveStepSize H η α_g ^ 2 *
        ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ∂P_meas ≤
      roundUpdateConst *
        (((L ^ 2 * effectiveStepSize H η α_g ^ 2 / ((M : ℝ) * (H : ℝ))) *
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
                fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
          L ^ 2 * effectiveStepSize H η α_g ^ 2 *
            fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          L ^ 2 * effectiveStepSize H η α_g ^ 6 * noiseParam hM σ_vec θ_star ^ 2 +
          L ^ 2 * effectiveStepSize H η α_g ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  by_cases hα : effectiveStepSize H η α_g = 0
  · rw [hα]; norm_num
  · exact (mul_le_mul_of_nonneg_left
      (integral_avgNoisyOp_norm_sq_le hM hH hG hP hIndep hMC η α_g hα θ₀ hroot ht)
      (sq_nonneg _)).trans_eq (by ring)

/-- Lemma 4 (`\label{lem::onestep_markov}`, L1183–1191): under Working Assumptions 1–4 and
$\bar G(\theta^\star) = 0$, for every non-negative effective step-size $\alpha = H \eta \alpha_g \ge
0$ and round $t \ge \bar\tau = \tau(\alpha^2)$, the one-step mean-squared error recursion holds. -/
theorem lem_onestep_markov {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η α_g : ℝ} (hα0 : 0 ≤ effectiveStepSize H η α_g)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : hP.slowestMixingTime hM (effectiveStepSize H η α_g ^ 2) ≤ t) :
    fedhsaMSE G o H η α_g θ₀ θ_star P_meas (t + 1) ≤
      (1 - effectiveStepSize H η α_g * μ_mono +
          onestepMarkovConst * L ^ 2 * effectiveStepSize H η α_g ^ 2) *
        fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
      onestepMarkovConst *
        (L ^ 2 * effectiveStepSize H η α_g ^ 2 / ((M : ℝ) * (H : ℝ)) +
          L ^ 2 * effectiveStepSize H η α_g / (μ_mono * (M : ℝ) * (H : ℝ))) *
        (∑ i : Fin M, ∑ ℓ ∈ range H,
          ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
            fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) +
      onestepMarkovConst * L ^ 2 * effectiveStepSize H η α_g ^ 6 *
        noiseParam hM σ_vec θ_star ^ 2 +
      onestepMarkovConst *
        (L ^ 2 * effectiveStepSize H η α_g ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
          ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) +
      ∫ ω, ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
        ((2 * effectiveStepSize H η α_g) / ((M : ℝ) * (H : ℝ))) •
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
              localTrueOp G hP.stationaryDist i
                (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))⟫_ℝ ∂P_meas := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have hμ_pos : 0 < μ_mono := hMono.mu_pos
  set α := effectiveStepSize H η α_g
  let N := (t + 1) * H
  have ho_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o N (o i (t * H + ℓ)) := fun i ℓ hℓ ↦
    FactorsHist.obs o i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  have hg_fh : FactorsHist o N (fedhsaGlobal G o H η α_g θ₀ t) :=
    FactorsHist.global G o η α_g θ₀ (Nat.mul_le_mul_right H (Nat.le_succ t))
  have hl_fh : ∀ (i : Fin M), ∀ ℓ ∈ range H, FactorsHist o N (fedhsaLocal G o H η α_g θ₀ t i ℓ) :=
    fun i ℓ hℓ ↦ FactorsHist.local_ G o η α_g θ₀ t i
      (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  let gAvg (ω : Ω) := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)
  let c1Fn (ω : Ω) := ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
    ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
      (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
        localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))⟫_ℝ
  let c2Fn (ω : Ω) := ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
    ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)⟫_ℝ
  have hc1_fh : FactorsHist o N c1Fn := (hg_fh.comp (· - θ_star)).comp₂
    ((FactorsHist.sum fun i _ ↦ FactorsHist.sum fun ℓ hℓ ↦ (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ)
      fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ).comp
      (((2 * α) / ((M : ℝ) * (H : ℝ))) • ·)) (⟪·, ·⟫_ℝ)
  have hc2_fh : FactorsHist o N c2Fn := (hg_fh.comp (· - θ_star)).comp₂
    ((FactorsHist.sum fun i _ ↦ FactorsHist.sum fun ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp (localTrueOp G hP.stationaryDist i)).comp
      (((2 * α) / ((M : ℝ) * (H : ℝ))) • ·)) (⟪·, ·⟫_ℝ)
  have hu2_fh : FactorsHist o N (fun ω ↦ α ^ 2 * ‖gAvg ω‖ ^ 2) :=
    ((FactorsHist.sum fun i _ ↦ FactorsHist.sum fun ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ) (G i)).comp
      ((1 / ((M : ℝ) * (H : ℝ))) • ·)).comp fun v ↦ α ^ 2 * ‖v‖ ^ 2
  have herr_upd : fedhsaMSE G o H η α_g θ₀ θ_star P_meas (t + 1) =
      fedhsaMSE G o H η α_g θ₀ θ_star P_meas t + ∫ ω, c1Fn ω ∂P_meas +
        ∫ ω, c2Fn ω ∂P_meas + α ^ 2 * ∫ ω, ‖gAvg ω‖ ^ 2 ∂P_meas := by
    have hpt : ∀ ω : Ω, ‖fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - θ_star‖ ^ 2 =
        ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 + c1Fn ω + c2Fn ω +
          α ^ 2 * ‖gAvg ω‖ ^ 2 := fun ω ↦ by
      have hsub := fedhsaGlobal_succ_sub_effective hM hH G o η α_g θ₀ t ω
      have hstep : fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - θ_star =
          (fedhsaGlobal G o H η α_g θ₀ t ω - θ_star) + α • gAvg ω := by
        rw [show fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - θ_star =
            (fedhsaGlobal G o H η α_g θ₀ t ω - θ_star) +
              (fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - fedhsaGlobal G o H η α_g θ₀ t ω) by abel,
          hsub]; dsimp only [α, gAvg]; rw [smul_smul, div_eq_mul_one_div]
      rw [hstep, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα0, mul_pow]
      have hu1 : 2 * ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star, α • gAvg ω⟫_ℝ =
          c1Fn ω + c2Fn ω := by
        dsimp only [c1Fn, c2Fn, gAvg]; rw [← inner_add_right, ← smul_add, ← sum_add_distrib]
        have hsum_eq : (∑ i : Fin M, (∑ ℓ ∈ range H,
              (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
                localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)) +
              ∑ ℓ ∈ range H,
                localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))) =
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) :=
          sum_congr rfl fun _ _ ↦ by
            rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ sub_add_cancel _ _
        rw [hsum_eq, smul_smul, real_inner_smul_right, real_inner_smul_right]; ring
      linarith
    have hmse_fh := hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2
    rw [fedhsaMSE_def, integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add_of_factorsHist hIndep.measurable
        ((hmse_fh.comp₂ hc1_fh (· + ·)).comp₂ hc2_fh (· + ·)) hu2_fh,
      integral_add_of_factorsHist hIndep.measurable (hmse_fh.comp₂ hc1_fh (· + ·)) hc2_fh,
      integral_add_of_factorsHist hIndep.measurable hmse_fh hc1_fh,
      integral_const_mul, ← fedhsaMSE_def]
  have hC2 : ∫ ω, c2Fn ω ∂P_meas ≤
      (L ^ 2 * α / (μ_mono * (M : ℝ) * (H : ℝ))) *
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
              fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas +
        -(α * μ_mono) * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t := by
    refine integral_round_drift_mse_le G hIndep.measurable η α_g θ₀ θ_star t hc2_fh
      (L ^ 2 * α / (μ_mono * (M : ℝ) * (H : ℝ))) (-(α * μ_mono)) fun ω ↦ ?_
    set θ_g := fedhsaGlobal G o H η α_g θ₀ t ω
    have hc2_eq : c2Fn ω = ((2 * α) / ((M : ℝ) * (H : ℝ))) * (∑ i : Fin M, ∑ ℓ ∈ range H,
          ⟪θ_g - θ_star, localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
            localTrueOp G hP.stationaryDist i θ_g⟫_ℝ) +
        (2 * α) * ⟪θ_g - θ_star, avgTrueOp G hP.stationaryDist θ_g⟫_ℝ := by
      dsimp only [c2Fn]
      rw [show ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) =
          (2 * α) • ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)) by
          rw [smul_smul]; congr 1; ring,
        avg_localTrueOp_decomp hH G hP.stationaryDist o η α_g θ₀ t ω, smul_add,
        inner_add_right, smul_smul, real_inner_smul_right, real_inner_smul_right]
      congr 1; congr 1
      · ring
      · rw [inner_sum]; exact sum_congr rfl fun _ _ ↦ inner_sum _ _ _
    have hyoung : ∀ (i : Fin M), ∀ ℓ ∈ range H,
        ⟪θ_g - θ_star, localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
            localTrueOp G hP.stationaryDist i θ_g⟫_ℝ ≤
          (μ_mono / 2) * ‖θ_g - θ_star‖ ^ 2 + (L ^ 2 / (2 * μ_mono)) *
            ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - θ_g‖ ^ 2 := fun i ℓ _ ↦ by
      have hy := inner_le_young (θ_g - θ_star)
        (localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
          localTrueOp G hP.stationaryDist i θ_g) hμ_pos
      have hlip : ‖localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
            localTrueOp G hP.stationaryDist i θ_g‖ ^ 2 ≤
          L ^ 2 * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - θ_g‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_localTrueOp_sub_le hG (hP.isProbDist_stationaryDist i) _ _) 2).trans_eq (by ring)
      have hm := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 1 / (2 * μ_mono))
      have heq : 1 / (2 * μ_mono) * (L ^ 2 * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - θ_g‖ ^ 2) =
          (L ^ 2 / (2 * μ_mono)) * ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - θ_g‖ ^ 2 := by ring
      linarith
    have hmono_pt : (2 * α) * ⟪θ_g - θ_star, avgTrueOp G hP.stationaryDist θ_g⟫_ℝ ≤
        (2 * α) * (-μ_mono * ‖θ_g - θ_star‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hMono.inner_le_of_root hroot θ_g) (by positivity)
    have hsum_y : ((2 * α) / ((M : ℝ) * (H : ℝ))) * (∑ i : Fin M, ∑ ℓ ∈ range H,
          ⟪θ_g - θ_star, localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
            localTrueOp G hP.stationaryDist i θ_g⟫_ℝ) ≤
        α * μ_mono * ‖θ_g - θ_star‖ ^ 2 + (L ^ 2 * α / (μ_mono * (M : ℝ) * (H : ℝ))) *
          ∑ i : Fin M, ∑ ℓ ∈ range H, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - θ_g‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ ↦ sum_le_sum (hyoung i)) (by positivity)).trans_eq ?_
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMH_pos.ne', hμ_pos.ne']
    rw [hc2_eq]; linarith
  have hU2 := integral_roundUpdate_norm_sq_le hM hH hG hP hIndep hMC η α_g θ₀ hroot ht
  set D := ∑ i : Fin M, ∑ ℓ ∈ range H,
    ∫ ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas
  have hD_nn : 0 ≤ D :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hscale_drift : (L ^ 2 * α / (μ_mono * (M : ℝ) * (H : ℝ))) * D ≤
      onestepMarkovConst * (L ^ 2 * α / (μ_mono * (M : ℝ) * (H : ℝ))) * D := by
    have : 0 ≤ L ^ 2 * α / (μ_mono * (M : ℝ) * (H : ℝ)) * D := by positivity
    nlinarith [one_le_onestepMarkovConst]
  rw [onestepMarkovConst] at *; dsimp only [gAvg, c1Fn, α] at herr_upd hU2 ⊢; linarith

end OneStepMarkov

end Papers.arxiv_2504_11645
