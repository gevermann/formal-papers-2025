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

public import Papers.arxiv_2504_11645.BasicResults

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Convergence Analysis of `FedHSA` under I.I.D. Stationary Sampling

Appendix B and Section 4 convergence analysis of `FedHSA` under i.i.d. sampling from each agent's
stationary distribution $\mu_i$ for Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *"Achieving
Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation under Markovian
Sampling"*, `arXiv:2504.11645v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `iIndepFun_uncurry_of_iid`, `indepFun_historyTuple_obs`: coordinate-level joint independence
    across agents and time steps, and independence of finite observation prefixes from fresh draws.
  * `integral_inner_fedhsaGlobal_noisy_eq_localTrueOp`,
    `integral_norm_sum_noisy_sub_localTrueOp_sq`: zero-mean martingale-difference identities for
    $\mathbb{E}[T_1]$ and the Pythagorean noise-variance decomposition in $\mathbb{E}[T_2]$.
  * `iidOneStepConst`, `lem_onestep_iid`, `exists_universal_lem_onestep_iid`: Lemma 2.
  * `iidStepConst`, `iidMSEConst`, `thm_iid_mse`, `exists_universal_thm_iid_mse`: Theorem 1.

## Source correspondence

`arxiv_v1.tex`:
* Theorem 1, `\label{thm::iid_mse}` (L364–372, proof L1033–1058): `thm_iid_mse`,
  `exists_universal_thm_iid_mse`, `iidStepConst`, `iidMSEConst`.
* Lemma 2, `\label{bound::T2_iid}` (L915–1028): `lem_onestep_iid`,
  `exists_universal_lem_onestep_iid`, `integral_inner_fedhsaGlobal_noisy_eq_localTrueOp`,
  `integral_norm_sum_noisy_sub_localTrueOp_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Coordinate-level independence and zero-mean martingale-difference identities -/

section MartingaleDifference

private lemma integrable_sum_finset {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [sum_insert has]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_sum_finset {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [sum_insert has]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma integral_add₃ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, (f ω + g ω + h ω) ∂μ = (∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ) + (∫ ω, h ω ∂μ) := by
  have hfg : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

private def restrictHistory {M m N : ℕ} {S : Type*} (hm : m ≤ N)
    (w : Fin M → Fin N → S) : Fin M → Fin m → S :=
  fun i s ↦ w i ⟨s.1, s.2.trans_le hm⟩

private lemma restrictHistory_historyTuple {M m N : ℕ} {S Ω : Type*}
    (o : Fin M → ℕ → Ω → S) (hm : m ≤ N) (ω : Ω) :
    restrictHistory hm (historyTuple o N ω) = historyTuple o m ω := by
  ext i s; simp [restrictHistory]

private lemma exists_round_history_witness {d M : ℕ} {S Ω : Type*}
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ (F_bar : (Fin M → Fin ((t + 1) * H) → S) → EuclideanSpace ℝ (Fin d))
      (F_loc : Fin M → Fin H → (Fin M → Fin ((t + 1) * H) → S) → EuclideanSpace ℝ (Fin d))
      (F_obs : Fin M → Fin H → (Fin M → Fin ((t + 1) * H) → S) → S),
      (∀ ω, fedhsaGlobal G o H η α_g θ₀ t ω = F_bar (historyTuple o ((t + 1) * H) ω)) ∧
      (∀ (i : Fin M) (ℓ : Fin H) ω,
        fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω = F_loc i ℓ (historyTuple o ((t + 1) * H) ω)) ∧
      (∀ (i : Fin M) (ℓ : Fin H) ω,
        o i (t * H + ℓ.1) ω = F_obs i ℓ (historyTuple o ((t + 1) * H) ω)) := by
  obtain ⟨Ft, hFt⟩ := exists_fedhsaGlobal_eq_comp_historyTuple G o H η α_g θ₀ t
  choose Floc hFloc using fun (i : Fin M) (ℓ : Fin H) ↦
    exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t i ℓ.1
  have ht0 : t * H ≤ (t + 1) * H := Nat.mul_le_mul_right H (Nat.le_succ t)
  have htℓ (ℓ : Fin H) : t * H + ℓ.1 < (t + 1) * H :=
    (Nat.add_lt_add_left ℓ.2 (t * H)).trans_eq (Nat.succ_mul t H).symm
  refine ⟨fun w ↦ Ft (restrictHistory ht0 w),
    fun i ℓ w ↦ Floc i ℓ (restrictHistory (htℓ ℓ).le w),
    fun i ℓ w ↦ w i ⟨t * H + ℓ.1, htℓ ℓ⟩,
    fun ω ↦ by dsimp only; rw [hFt ω, restrictHistory_historyTuple],
    fun i ℓ ω ↦ by dsimp only; rw [hFloc i ℓ ω, restrictHistory_historyTuple],
    fun i ℓ ω ↦ (historyTuple_apply o ((t + 1) * H) ω i ⟨t * H + ℓ.1, htℓ ℓ⟩).symm⟩

private lemma integrable_round_real {M H : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsFiniteMeasure P_meas]
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n)) (t : ℕ)
    (Φ : (Fin M → Fin ((t + 1) * H) → S) → ℝ) (f : Ω → ℝ)
    (hf : ∀ ω, f ω = Φ (historyTuple o ((t + 1) * H) ω)) : Integrable f P_meas := by
  rw [show f = fun ω ↦ Φ (historyTuple o ((t + 1) * H) ω) from funext hf]
  exact integrable_comp_historyTuple ho P_meas ((t + 1) * H) Φ

private lemma iid_iIndepFun {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSpace Ω] {P_meas : Measure Ω}
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIID : IsIIDStationarySampling hP o P_meas) (i : Fin M) :
    ProbabilityTheory.iIndepFun (fun (t : ℕ) ω ↦ o i t ω) P_meas :=
  ((isIIDStationarySampling_def hP o P_meas).mp hIID i).1

private lemma iid_hasLaw {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSpace Ω] {P_meas : Measure Ω}
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIID : IsIIDStationarySampling hP o P_meas) (i : Fin M) (n : ℕ) :
    ProbabilityTheory.HasLaw (o i n) (hP.isProbDist_stationaryDist i).toPMF.toMeasure P_meas :=
  ((isIIDStationarySampling_def hP o P_meas).mp hIID i).2 n

/-- Under Assumption 4 (`AreAgentsIndependent`) and i.i.d. stationary sampling
(`IsIIDStationarySampling`), the entire space-time observation family
$(o_{i, n})_{(i, n) \in [M] \times \mathbb{N}}$ is mutually independent. -/
theorem iIndepFun_uncurry_of_iid {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSpace Ω] {P_meas : Measure Ω}
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas) :
    ProbabilityTheory.iIndepFun (fun (p : Fin M × ℕ) ω ↦ o p.1 p.2 ω) P_meas :=
  ProbabilityTheory.iIndepFun_uncurry' hIndep.measurable hIndep.iIndepFun
    (iid_iIndepFun hP hIID)

/-- Under Assumption 4 and i.i.d. stationary sampling, the joint history prefix `historyTuple o N`
strictly prior to step $N$ is statistically independent of agent $i$'s fresh observation
$o_{i, N}$. -/
theorem indepFun_historyTuple_obs {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSpace Ω] {P_meas : Measure Ω}
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas) (i : Fin M) (N : ℕ) :
    ProbabilityTheory.IndepFun (historyTuple o N) (o i N) P_meas := by
  have hU := iIndepFun_uncurry_of_iid hP hIndep hIID
  let A : Finset (Fin M × ℕ) := univ ×ˢ range N
  let B : Finset (Fin M × ℕ) := {(i, N)}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rw [mem_singleton] at hpB; subst hpB
    exact absurd (mem_range.mp (mem_product.mp hpA).2) (lt_irrefl N)
  have hind := hU.indepFun_finset A B hAB fun p ↦ hIndep.measurable p.1 p.2
  let φ : (A → S) → (Fin M → Fin N → S) :=
    fun f j s ↦ f ⟨(j, s.1), mem_product.mpr ⟨mem_univ j, mem_range.mpr s.2⟩⟩
  let ψ : (B → S) → S := fun g ↦ g ⟨(i, N), mem_singleton_self _⟩
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_apply _
  have hc1 : (φ ∘ fun a (p : A) ↦ o p.1.1 p.1.2 a) = historyTuple o N := by ext ω j s; simp [φ]
  have hc2 : (ψ ∘ fun a (p : B) ↦ o p.1.1 p.1.2 a) = o i N := rfl
  simpa [hc1, hc2] using hind.comp hφ hψ

private lemma indepFun_obs_pair {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSpace Ω] {P_meas : Measure Ω}
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas) {i j : Fin M} (hij : i ≠ j) (N : ℕ) :
    ProbabilityTheory.IndepFun (o i N) (o j N) P_meas :=
  (iIndepFun_uncurry_of_iid hP hIndep hIID).indepFun (i := (i, N)) (j := (j, N))
    fun h ↦ hij (Prod.mk.inj h).1

private lemma indepFun_historyTuple_obs_pair {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSpace Ω] {P_meas : Measure Ω}
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas) (i j : Fin M) (N : ℕ) :
    ProbabilityTheory.IndepFun (historyTuple o N) (fun ω ↦ (o i N ω, o j N ω)) P_meas := by
  have hU := iIndepFun_uncurry_of_iid hP hIndep hIID
  let A : Finset (Fin M × ℕ) := univ ×ˢ range N
  let B : Finset (Fin M × ℕ) := {(i, N), (j, N)}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hlt : p.2 < N := mem_range.mp (mem_product.mp hpA).2
    simp only [B, mem_insert, mem_singleton] at hpB
    rcases hpB with rfl | rfl <;> exact lt_irrefl N hlt
  have hind := hU.indepFun_finset A B hAB fun p ↦ hIndep.measurable p.1 p.2
  let φ : (A → S) → (Fin M → Fin N → S) :=
    fun f k s ↦ f ⟨(k, s.1), mem_product.mpr ⟨mem_univ k, mem_range.mpr s.2⟩⟩
  let ψ : (B → S) → S × S :=
    fun g ↦ (g ⟨(i, N), by simp [B]⟩, g ⟨(j, N), by simp [B]⟩)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _
  have hψ : Measurable ψ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hc1 : (φ ∘ fun a (p : A) ↦ o p.1.1 p.1.2 a) = historyTuple o N := by ext ω k s; simp [φ]
  have hc2 : (ψ ∘ fun a (p : B) ↦ o p.1.1 p.1.2 a) = fun ω ↦ (o i N ω, o j N ω) := rfl
  simpa [hc1, hc2] using hind.comp hφ hψ

private lemma integral_inner_noisy_sub_localTrueOp_eq_zero {d M : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (i : Fin M) (u θ : EuclideanSpace ℝ (Fin d)) :
    ∫ s : S, ⟪u, G i θ s - localTrueOp G hP.stationaryDist i θ⟫_ℝ
      ∂(hP.isProbDist_stationaryDist i).toPMF.toMeasure = 0 := by
  have hμ := hP.isProbDist_stationaryDist i
  rw [integral_fintype Integrable.of_finite]
  have hsum :
      ∑ s : S, hμ.toPMF.toMeasure.real {s} •
          ⟪u, G i θ s - localTrueOp G hP.stationaryDist i θ⟫_ℝ =
        ⟪u, ∑ s : S, hP.stationaryDist i s •
          (G i θ s - localTrueOp G hP.stationaryDist i θ)⟫_ℝ := by
    rw [inner_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),
      hμ.toReal_toPMF_apply, smul_eq_mul, inner_smul_right]
  have hzero :
      ∑ s : S, hP.stationaryDist i s • (G i θ s - localTrueOp G hP.stationaryDist i θ) = 0 := by
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, hμ.sum_eq_one, one_smul, ← localTrueOp_apply, sub_self]
  rw [hsum, hzero, inner_zero_right]

private lemma integral_inner_comp_historyTuple_noisy_sub_eq_zero {d M N : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas) (i : Fin M)
    (F_X F_Y : (Fin M → Fin N → S) → EuclideanSpace ℝ (Fin d)) :
    ∫ ω : Ω,
        ⟪F_X (historyTuple o N ω),
          G i (F_Y (historyTuple o N ω)) (o i N ω) -
            localTrueOp G hP.stationaryDist i (F_Y (historyTuple o N ω))⟫_ℝ ∂P_meas = 0 := by
  let μ_H := P_meas.map (historyTuple o N)
  let μ_i := (hP.isProbDist_stationaryDist i).toPMF.toMeasure
  have : IsFiniteMeasure μ_H := Measure.isFiniteMeasure_map P_meas (historyTuple o N)
  have hLawH : HasLaw (historyTuple o N) μ_H P_meas :=
    hasLaw_map (measurable_historyTuple hIndep.measurable N).aemeasurable
  have hLawProd : HasLaw (fun ω ↦ (historyTuple o N ω, o i N ω)) (μ_H.prod μ_i) P_meas :=
    (indepFun_historyTuple_obs hP hIndep hIID i N).hasLaw_prod hLawH (iid_hasLaw hP hIID i N)
  let Φ : (Fin M → Fin N → S) × S → ℝ :=
    fun z ↦ ⟪F_X z.1, G i (F_Y z.1) z.2 - localTrueOp G hP.stationaryDist i (F_Y z.1)⟫_ℝ
  change ∫ ω : Ω, (Φ ∘ fun ω ↦ (historyTuple o N ω, o i N ω)) ω ∂P_meas = 0
  rw [hLawProd.integral_comp Integrable.of_finite.aestronglyMeasurable,
    integral_prod Φ Integrable.of_finite]
  have h0 (x : Fin M → Fin N → S) : ∫ y : S, Φ (x, y) ∂μ_i = 0 :=
    integral_inner_noisy_sub_localTrueOp_eq_zero G hP i (F_X x) (F_Y x)
  simp only [h0, integral_zero]

private lemma integral_inner_same_step_cross_agent_eq_zero {d M N : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas) {i j : Fin M} (hij : i ≠ j)
    (F_i F_j : (Fin M → Fin N → S) → EuclideanSpace ℝ (Fin d)) :
    ∫ ω : Ω,
        ⟪G i (F_i (historyTuple o N ω)) (o i N ω) -
            localTrueOp G hP.stationaryDist i (F_i (historyTuple o N ω)),
          G j (F_j (historyTuple o N ω)) (o j N ω) -
            localTrueOp G hP.stationaryDist j (F_j (historyTuple o N ω))⟫_ℝ ∂P_meas = 0 := by
  let μ_H := P_meas.map (historyTuple o N)
  let μ_i := (hP.isProbDist_stationaryDist i).toPMF.toMeasure
  let μ_j := (hP.isProbDist_stationaryDist j).toPMF.toMeasure
  have : IsFiniteMeasure μ_H := Measure.isFiniteMeasure_map P_meas (historyTuple o N)
  have hLawIJ : HasLaw (fun ω ↦ (o i N ω, o j N ω)) (μ_i.prod μ_j) P_meas :=
    (indepFun_obs_pair hP hIndep hIID hij N).hasLaw_prod
      (iid_hasLaw hP hIID i N) (iid_hasLaw hP hIID j N)
  have hLawAll :
      HasLaw (fun ω ↦ (historyTuple o N ω, (o i N ω, o j N ω)))
        (μ_H.prod (μ_i.prod μ_j)) P_meas :=
    (indepFun_historyTuple_obs_pair hP hIndep hIID i j N).hasLaw_prod
      (hasLaw_map (measurable_historyTuple hIndep.measurable N).aemeasurable) hLawIJ
  let Ψ : (Fin M → Fin N → S) × (S × S) → ℝ :=
    fun z ↦ ⟪G i (F_i z.1) z.2.1 - localTrueOp G hP.stationaryDist i (F_i z.1),
      G j (F_j z.1) z.2.2 - localTrueOp G hP.stationaryDist j (F_j z.1)⟫_ℝ
  change ∫ ω : Ω, (Ψ ∘ fun ω ↦ (historyTuple o N ω, (o i N ω, o j N ω))) ω ∂P_meas = 0
  rw [hLawAll.integral_comp Integrable.of_finite.aestronglyMeasurable,
    integral_prod Ψ Integrable.of_finite]
  have hinner (w : Fin M → Fin N → S) : ∫ y : S × S, Ψ (w, y) ∂(μ_i.prod μ_j) = 0 := by
    rw [integral_prod (fun y : S × S ↦ Ψ (w, y)) Integrable.of_finite]
    have h0 (s_i : S) : ∫ s_j : S, Ψ (w, (s_i, s_j)) ∂μ_j = 0 :=
      integral_inner_noisy_sub_localTrueOp_eq_zero G hP j
        (G i (F_i w) s_i - localTrueOp G hP.stationaryDist i (F_i w)) (F_j w)
    simp only [h0, integral_zero]
  simp only [hinner, integral_zero]

/-- Tower-property / i.i.d. conditioning identity for $\mathbb{E}[T_1]$ (Eq. (20), L943,
L953–960): under Assumption 4 and i.i.d. stationary sampling,
$\mathbb{E}[\langle \bar\theta^{(t)} - \theta^\star, G_i(\theta_{i, \ell}^{(t)}, o_{i, tH+\ell})
\rangle] = \mathbb{E}[\langle \bar\theta^{(t)} - \theta^\star,
\bar G_i(\theta_{i, \ell}^{(t)}) \rangle]$. -/
theorem integral_inner_fedhsaGlobal_noisy_eq_localTrueOp {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas)
    (η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin M) (ℓ : ℕ) :
    ∫ ω : Ω,
        ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)⟫_ℝ ∂P_meas =
      ∫ ω : Ω,
        ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)⟫_ℝ ∂P_meas := by
  obtain ⟨F₀, hF₀⟩ := exists_fedhsaGlobal_eq_comp_historyTuple G o H η α_g θ₀ t
  obtain ⟨F_loc, hF_loc⟩ := exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t i ℓ
  have hm0 : t * H ≤ t * H + ℓ := Nat.le_add_right (t * H) ℓ
  have hmN : t * H + ℓ ≤ t * H + ℓ + 1 := Nat.le_succ (t * H + ℓ)
  have hltN : t * H + ℓ < t * H + ℓ + 1 := Nat.lt_succ_self (t * H + ℓ)
  let F_X : (Fin M → Fin (t * H + ℓ) → S) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ F₀ (restrictHistory hm0 w) - θ_star
  have hX (ω : Ω) :
      fedhsaGlobal G o H η α_g θ₀ t ω - θ_star = F_X (historyTuple o (t * H + ℓ) ω) := by
    rw [hF₀ ω, ← restrictHistory_historyTuple o hm0 ω]
  have hint1 :
      Integrable (fun ω ↦
        ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)⟫_ℝ) P_meas := by
    let Φ₁ : (Fin M → Fin (t * H + ℓ + 1) → S) → ℝ := fun w ↦
      ⟪F_X (restrictHistory hmN w), G i (F_loc (restrictHistory hmN w)) (w i ⟨t * H + ℓ, hltN⟩)⟫_ℝ
    have heq :
        (fun ω ↦ ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
            G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)⟫_ℝ) =
          fun ω ↦ Φ₁ (historyTuple o (t * H + ℓ + 1) ω) := by
      ext ω; dsimp only [Φ₁]
      rw [hX ω, hF_loc ω, restrictHistory_historyTuple o hmN ω, historyTuple_apply]
    rw [heq]
    exact integrable_comp_historyTuple hIndep.measurable P_meas (t * H + ℓ + 1) Φ₁
  have hint2 :
      Integrable (fun ω ↦
        ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)⟫_ℝ) P_meas := by
    let Φ₂ : (Fin M → Fin (t * H + ℓ) → S) → ℝ :=
      fun w ↦ ⟪F_X w, localTrueOp G hP.stationaryDist i (F_loc w)⟫_ℝ
    have heq :
        (fun ω ↦ ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)⟫_ℝ) =
          fun ω ↦ Φ₂ (historyTuple o (t * H + ℓ) ω) := by
      ext ω; dsimp only [Φ₂]; rw [hX ω, hF_loc ω]
    rw [heq]
    exact integrable_comp_historyTuple hIndep.measurable P_meas (t * H + ℓ) Φ₂
  rw [← sub_eq_zero, ← integral_sub hint1 hint2]
  have hdiff :
      (fun ω ↦
        ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)⟫_ℝ -
        ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)⟫_ℝ) =
        fun ω ↦
          ⟪F_X (historyTuple o (t * H + ℓ) ω),
            G i (F_loc (historyTuple o (t * H + ℓ) ω)) (o i (t * H + ℓ) ω) -
              localTrueOp G hP.stationaryDist i (F_loc (historyTuple o (t * H + ℓ) ω))⟫_ℝ := by
    ext ω; rw [← inner_sub_right, hX ω, hF_loc ω]
  rw [hdiff]
  exact integral_inner_comp_historyTuple_noisy_sub_eq_zero G hP hIndep hIID i F_X F_loc

private lemma integral_inner_noise_diff_step_eq_zero {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas)
    (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (i j : Fin M) {m n : ℕ} (hmn : m < n) :
    ∫ ω : Ω,
        ⟪G i (fedhsaLocal G o H η α_g θ₀ t i m ω) (o i (t * H + m) ω) -
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i m ω),
          G j (fedhsaLocal G o H η α_g θ₀ t j n ω) (o j (t * H + n) ω) -
            localTrueOp G hP.stationaryDist j (fedhsaLocal G o H η α_g θ₀ t j n ω)⟫_ℝ
          ∂P_meas = 0 := by
  obtain ⟨F_m, hF_m⟩ := exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t i m
  obtain ⟨F_n, hF_n⟩ := exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t j n
  have hle : t * H + m ≤ t * H + n := Nat.add_le_add_left hmn.le (t * H)
  have hlt : t * H + m < t * H + n := Nat.add_lt_add_left hmn (t * H)
  let F_X : (Fin M → Fin (t * H + n) → S) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ G i (F_m (restrictHistory hle w)) (w i ⟨t * H + m, hlt⟩) -
      localTrueOp G hP.stationaryDist i (F_m (restrictHistory hle w))
  have heq :
      (fun ω ↦
        ⟪G i (fedhsaLocal G o H η α_g θ₀ t i m ω) (o i (t * H + m) ω) -
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i m ω),
          G j (fedhsaLocal G o H η α_g θ₀ t j n ω) (o j (t * H + n) ω) -
            localTrueOp G hP.stationaryDist j (fedhsaLocal G o H η α_g θ₀ t j n ω)⟫_ℝ) =
        fun ω ↦
          ⟪F_X (historyTuple o (t * H + n) ω),
            G j (F_n (historyTuple o (t * H + n) ω)) (o j (t * H + n) ω) -
              localTrueOp G hP.stationaryDist j (F_n (historyTuple o (t * H + n) ω))⟫_ℝ := by
    ext ω; dsimp only [F_X]
    rw [hF_m ω, hF_n ω, restrictHistory_historyTuple o hle ω, historyTuple_apply]
  rw [heq]
  exact integral_inner_comp_historyTuple_noisy_sub_eq_zero G hP hIndep hIID j F_X F_n

/-- Exact Pythagorean variance identity for the summed operator-noise terms across all agents and
local steps in round $t$ (L986–1018): cross-terms vanish both across distinct local steps ($m \neq
n$) and across distinct agents at the same local step ($i \neq j$). -/
theorem integral_norm_sum_noisy_sub_localTrueOp_sq {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas)
    (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω : Ω,
        ‖∑ i : Fin M, ∑ ℓ ∈ range H,
          (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))‖ ^ 2
          ∂P_meas =
      ∑ i : Fin M, ∑ ℓ ∈ range H,
        ∫ ω : Ω,
          ‖G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)‖ ^ 2
          ∂P_meas := by
  obtain ⟨_, F_loc, F_obs, _, hF_loc, hF_obs⟩ :=
    exists_round_history_witness G o H η α_g θ₀ t
  let e : Fin M × Fin H → Ω → EuclideanSpace ℝ (Fin d) := fun p ω ↦
    G p.1 (fedhsaLocal G o H η α_g θ₀ t p.1 p.2.1 ω) (o p.1 (t * H + p.2.1) ω) -
      localTrueOp G hP.stationaryDist p.1 (fedhsaLocal G o H η α_g θ₀ t p.1 p.2.1 ω)
  have hsum_eq (ω : Ω) :
      (∑ i : Fin M, ∑ ℓ ∈ range H,
          (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))) =
        ∑ p : Fin M × Fin H, e p ω := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_prod_type (fun p : Fin M × Fin H ↦ e p ω)).symm
  have hexpand (ω : Ω) :
      ‖∑ p : Fin M × Fin H, e p ω‖ ^ 2 =
        ∑ p : Fin M × Fin H, ∑ q : Fin M × Fin H, ⟪e p ω, e q ω⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact sum_congr rfl fun p _ ↦ inner_sum univ (fun q ↦ e q ω) (e p ω)
  have hint_pair (p q : Fin M × Fin H) : Integrable (fun ω ↦ ⟪e p ω, e q ω⟫_ℝ) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ ⟪G p.1 (F_loc p.1 p.2 w) (F_obs p.1 p.2 w) -
          localTrueOp G hP.stationaryDist p.1 (F_loc p.1 p.2 w),
        G q.1 (F_loc q.1 q.2 w) (F_obs q.1 q.2 w) -
          localTrueOp G hP.stationaryDist q.1 (F_loc q.1 q.2 w)⟫_ℝ) _
      fun ω ↦ by simp only [e, hF_loc, hF_obs]
  have horth (p q : Fin M × Fin H) (hqp : q ≠ p) : ∫ ω : Ω, ⟪e p ω, e q ω⟫_ℝ ∂P_meas = 0 := by
    rcases lt_trichotomy p.2.1 q.2.1 with hlt | heq_step | hgt
    · exact integral_inner_noise_diff_step_eq_zero G hP hIndep hIID η α_g θ₀ t p.1 q.1 hlt
    · have hpq2 : p.2 = q.2 := Fin.ext heq_step
      have hij : p.1 ≠ q.1 := fun h ↦ hqp (Prod.ext h.symm hpq2.symm)
      obtain ⟨Fp, hFp⟩ := exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t p.1 p.2.1
      obtain ⟨Fq, hFq⟩ := exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t q.1 p.2.1
      have hcongr :
          (fun ω ↦ ⟪e p ω, e q ω⟫_ℝ) =
            fun ω ↦
              ⟪G p.1 (Fp (historyTuple o (t * H + p.2.1) ω)) (o p.1 (t * H + p.2.1) ω) -
                  localTrueOp G hP.stationaryDist p.1 (Fp (historyTuple o (t * H + p.2.1) ω)),
                G q.1 (Fq (historyTuple o (t * H + p.2.1) ω)) (o q.1 (t * H + p.2.1) ω) -
                  localTrueOp G hP.stationaryDist q.1
                    (Fq (historyTuple o (t * H + p.2.1) ω))⟫_ℝ := by
        ext ω; simp only [e, ← hpq2, hFp ω, hFq ω]
      rw [hcongr]
      exact integral_inner_same_step_cross_agent_eq_zero G hP hIndep hIID hij Fp Fq
    · rw [show (fun ω ↦ ⟪e p ω, e q ω⟫_ℝ) = fun ω ↦ ⟪e q ω, e p ω⟫_ℝ from
        funext fun ω ↦ real_inner_comm (e q ω) (e p ω)]
      exact integral_inner_noise_diff_step_eq_zero G hP hIndep hIID η α_g θ₀ t q.1 p.1 hgt
  simp_rw [hsum_eq, hexpand]
  rw [integral_sum_finset univ fun p _ ↦ integrable_sum_finset univ fun q _ ↦ hint_pair p q]
  have hdiag :
      (∑ p : Fin M × Fin H, ∫ ω : Ω, ∑ q : Fin M × Fin H, ⟪e p ω, e q ω⟫_ℝ ∂P_meas) =
        ∑ p : Fin M × Fin H, ∫ ω : Ω, ‖e p ω‖ ^ 2 ∂P_meas := by
    refine sum_congr rfl fun p _ ↦ ?_
    rw [integral_sum_finset univ fun q _ ↦ hint_pair p q,
      Finset.sum_eq_single p (fun q _ hqp ↦ horth p q hqp) (fun hp ↦ absurd (mem_univ p) hp)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq (e p ω))
  rw [hdiag, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range (fun ℓ : ℕ ↦
    ∫ ω : Ω, ‖G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω)‖ ^ 2 ∂P_meas) H

end MartingaleDifference

/-! ### 2. One-step MSE recursion under i.i.d. sampling (Lemma 2) -/

section OneStepIID

/-- Universal constant $132$ in the one-step i.i.d. recursion (Lemma 2, L919–920). -/
def iidOneStepConst : ℝ := 132

theorem iidOneStepConst_def : iidOneStepConst = 132 := by rfl

theorem one_le_iidOneStepConst : 1 ≤ iidOneStepConst := by
  rw [iidOneStepConst_def]; norm_num

private lemma bound_T1_iid {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas)
    {η α_g : ℝ} (hα0 : 0 ≤ effectiveStepSize H η α_g)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω : Ω,
        2 * ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          (effectiveStepSize H η α_g / ((M : ℝ) * (H : ℝ))) •
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)⟫_ℝ ∂P_meas ≤
      -effectiveStepSize H η α_g * μ_mono * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
        (effectiveStepSize H η α_g * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ))) *
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            ∫ ω : Ω,
              ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
                fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos hM_pos hH_pos
  have hμ_pos : 0 < μ_mono := hMono.mu_pos
  set α := effectiveStepSize H η α_g
  obtain ⟨F_bar, F_loc, F_obs, hF_bar, hF_loc, hF_obs⟩ :=
    exists_round_history_witness G o H η α_g θ₀ t
  let barG_i := localTrueOp G hP.stationaryDist
  have hint_dt : Integrable (fun ω ↦ ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t (fun w ↦ ‖F_bar w - θ_star‖ ^ 2) _
      fun ω ↦ by simp only [hF_bar]
  have hint_drift (i : Fin M) (ℓ : Fin H) :
      Integrable (fun ω ↦
        ‖fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t (fun w ↦ ‖F_loc i ℓ w - F_bar w‖ ^ 2) _
      fun ω ↦ by simp only [hF_loc, hF_bar]
  have hint_G (i : Fin M) (ℓ : Fin H) :
      Integrable (fun ω ↦ ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
        G i (fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω) (o i (t * H + ℓ.1) ω)⟫_ℝ) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ ⟪F_bar w - θ_star, G i (F_loc i ℓ w) (F_obs i ℓ w)⟫_ℝ) _
      fun ω ↦ by simp only [hF_bar, hF_loc, hF_obs]
  have hint_barG (i : Fin M) (ℓ : Fin H) :
      Integrable (fun ω ↦ ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
        barG_i i (fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω)⟫_ℝ) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ ⟪F_bar w - θ_star, barG_i i (F_loc i ℓ w)⟫_ℝ) _
      fun ω ↦ by simp only [hF_bar, hF_loc]
  have hT1_eq :
      (∫ ω : Ω, 2 * ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
          (α / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
            G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)⟫_ℝ ∂P_meas) =
        ∫ ω : Ω, (2 * α / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ : Fin H,
          ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
            barG_i i (fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω)⟫_ℝ ∂P_meas := by
    have h1 (ω : Ω) :
        2 * ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
            (α / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)⟫_ℝ =
          (2 * α / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ : Fin H,
            ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
              G i (fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω) (o i (t * H + ℓ.1) ω)⟫_ℝ := by
      simp only [← Fin.sum_univ_eq_sum_range, inner_smul_right, inner_sum]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_const_mul,
      integral_sum_finset univ fun i _ ↦ integrable_sum_finset univ fun ℓ _ ↦ hint_G i ℓ,
      integral_sum_finset univ fun i _ ↦ integrable_sum_finset univ fun ℓ _ ↦ hint_barG i ℓ]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset univ fun ℓ _ ↦ hint_G i ℓ,
      integral_sum_finset univ fun ℓ _ ↦ hint_barG i ℓ]
    exact sum_congr rfl fun ℓ _ ↦
      integral_inner_fedhsaGlobal_noisy_eq_localTrueOp G hP hIndep hIID η α_g θ₀ θ_star t i ℓ.1
  have hpt (ω : Ω) :
      (2 * α / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ : Fin H,
          ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
            barG_i i (fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω)⟫_ℝ ≤
        -α * μ_mono * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 +
          (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ : Fin H,
            ‖fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 := by
    set θ_b := fedhsaGlobal G o H η α_g θ₀ t ω
    set θ_l : Fin M → Fin H → EuclideanSpace ℝ (Fin d) :=
      fun i ℓ ↦ fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω
    have hsplit :
        (∑ i : Fin M, ∑ ℓ : Fin H, ⟪θ_b - θ_star, barG_i i (θ_l i ℓ)⟫_ℝ) =
          (∑ i : Fin M, ∑ ℓ : Fin H, ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ) +
            ((M : ℝ) * (H : ℝ)) * ⟪θ_b - θ_star, avgTrueOp G hP.stationaryDist θ_b⟫_ℝ := by
      have hadd (i : Fin M) (ℓ : Fin H) :
          ⟪θ_b - θ_star, barG_i i (θ_l i ℓ)⟫_ℝ =
            ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ +
              ⟪θ_b - θ_star, barG_i i θ_b⟫_ℝ := by
        rw [← inner_add_right, sub_add_cancel]
      simp_rw [hadd, sum_add_distrib]
      congr 1
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      rw [avgTrueOp_apply, inner_smul_right, inner_sum]
      dsimp only [barG_i]
      field_simp [hM_pos.ne']
    have hyoung (i : Fin M) (ℓ : Fin H) :
        2 * ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ ≤
          μ_mono * ‖θ_b - θ_star‖ ^ 2 + (L ^ 2 / μ_mono) * ‖θ_l i ℓ - θ_b‖ ^ 2 := by
      have hy := inner_le_young (θ_b - θ_star) (barG_i i (θ_l i ℓ) - barG_i i θ_b) hμ_pos
      have hlip := norm_localTrueOp_sub_le hG (hP.isProbDist_stationaryDist i) (θ_l i ℓ) θ_b
      have hsq : ‖barG_i i (θ_l i ℓ) - barG_i i θ_b‖ ^ 2 ≤ L ^ 2 * ‖θ_l i ℓ - θ_b‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hlip 2]
      have hdiv := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / μ_mono)
      have h1 : 2 * ((μ_mono / 2) * ‖θ_b - θ_star‖ ^ 2 +
          (1 / (2 * μ_mono)) * ‖barG_i i (θ_l i ℓ) - barG_i i θ_b‖ ^ 2) =
        μ_mono * ‖θ_b - θ_star‖ ^ 2 + (1 / μ_mono) * ‖barG_i i (θ_l i ℓ) - barG_i i θ_b‖ ^ 2 := by
        field_simp [hμ_pos.ne']
      linarith [show (1 / μ_mono) * (L ^ 2 * ‖θ_l i ℓ - θ_b‖ ^ 2) =
        (L ^ 2 / μ_mono) * ‖θ_l i ℓ - θ_b‖ ^ 2 by ring]
    have hsum_young :
        2 * ∑ i : Fin M, ∑ ℓ : Fin H, ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ ≤
          ((M : ℝ) * (H : ℝ)) * μ_mono * ‖θ_b - θ_star‖ ^ 2 +
            (L ^ 2 / μ_mono) * ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_l i ℓ - θ_b‖ ^ 2 := by
      calc 2 * ∑ i : Fin M, ∑ ℓ : Fin H, ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ
          = ∑ i : Fin M, ∑ ℓ : Fin H, 2 * ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ := by
            simp_rw [mul_sum]
        _ ≤ ∑ i : Fin M, ∑ ℓ : Fin H,
              (μ_mono * ‖θ_b - θ_star‖ ^ 2 + (L ^ 2 / μ_mono) * ‖θ_l i ℓ - θ_b‖ ^ 2) :=
            sum_le_sum fun i _ ↦ sum_le_sum fun ℓ _ ↦ hyoung i ℓ
        _ = _ := by
            simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_sum]
            ring
    have h1 := mul_le_mul_of_nonneg_left hsum_young (div_nonneg hα0 hMH_pos.le)
    have h2 := mul_le_mul_of_nonneg_left (hMono.inner_le_of_root hroot θ_b)
      (mul_nonneg zero_le_two hα0)
    rw [hsplit]
    have hlhs :
        (2 * α / ((M : ℝ) * (H : ℝ))) *
            ((∑ i : Fin M, ∑ ℓ : Fin H, ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ) +
              ((M : ℝ) * (H : ℝ)) * ⟪θ_b - θ_star, avgTrueOp G hP.stationaryDist θ_b⟫_ℝ) =
          (α / ((M : ℝ) * (H : ℝ))) *
              (2 * ∑ i : Fin M, ∑ ℓ : Fin H, ⟪θ_b - θ_star, barG_i i (θ_l i ℓ) - barG_i i θ_b⟫_ℝ) +
            (2 * α) * ⟪θ_b - θ_star, avgTrueOp G hP.stationaryDist θ_b⟫_ℝ := by
      field_simp [hMH_pos.ne']
    have hrhs :
        (α / ((M : ℝ) * (H : ℝ))) *
            (((M : ℝ) * (H : ℝ)) * μ_mono * ‖θ_b - θ_star‖ ^ 2 +
              (L ^ 2 / μ_mono) * ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_l i ℓ - θ_b‖ ^ 2) +
          (2 * α) * (-μ_mono * ‖θ_b - θ_star‖ ^ 2) =
          -α * μ_mono * ‖θ_b - θ_star‖ ^ 2 +
            (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ))) *
              ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_l i ℓ - θ_b‖ ^ 2 := by
      field_simp [hMH_pos.ne', hμ_pos.ne']; ring
    linarith
  have hint_drift_sum :=
    integrable_sum_finset univ fun i _ ↦ integrable_sum_finset univ fun ℓ _ ↦ hint_drift i ℓ
  rw [hT1_eq]
  calc ∫ ω : Ω, (2 * α / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ : Fin H,
          ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
            barG_i i (fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω)⟫_ℝ ∂P_meas
      ≤ ∫ ω : Ω, (-α * μ_mono * ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 +
          (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ : Fin H,
            ‖fedhsaLocal G o H η α_g θ₀ t i ℓ.1 ω -
              fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2) ∂P_meas :=
        integral_mono
          ((integrable_sum_finset univ fun i _ ↦
            integrable_sum_finset univ fun ℓ _ ↦ hint_barG i ℓ).const_mul _)
          ((hint_dt.const_mul _).add (hint_drift_sum.const_mul _)) hpt
    _ = _ := by
        rw [integral_add (hint_dt.const_mul _) (hint_drift_sum.const_mul _),
          integral_const_mul, integral_const_mul, ← fedhsaMSE_def,
          integral_sum_finset univ fun i _ ↦ integrable_sum_finset univ fun ℓ _ ↦ hint_drift i ℓ]
        congr 2
        refine sum_congr rfl fun i _ ↦ ?_
        rw [integral_sum_finset univ fun ℓ _ ↦ hint_drift i ℓ]
        exact Fin.sum_univ_eq_sum_range (fun ℓ : ℕ ↦
          ∫ ω : Ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
            fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas) H

private lemma bound_T2_iid {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas)
    {η α_g : ℝ} (hα0 : 0 ≤ effectiveStepSize H η α_g)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω : Ω,
        ‖(effectiveStepSize H η α_g / ((M : ℝ) * (H : ℝ))) •
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ∂P_meas ≤
      132 * effectiveStepSize H η α_g ^ 2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
        64 * (effectiveStepSize H η α_g ^ 2 * L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
          ((M : ℝ) * (H : ℝ))) +
        (132 * effectiveStepSize H η α_g ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            ∫ ω : Ω,
              ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
                fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos hM_pos hH_pos
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hMH_one : 1 ≤ (M : ℝ) * (H : ℝ) := by nlinarith
  set α := effectiveStepSize H η α_g
  set σ := noiseParam hM σ_vec θ_star
  obtain ⟨F_bar, F_loc, F_obs, hF_bar, hF_loc, hF_obs⟩ :=
    exists_round_history_witness G o H η α_g θ₀ t
  let barG_i := localTrueOp G hP.stationaryDist
  let θ_bar := fedhsaGlobal G o H η α_g θ₀ t
  let θ_loc := fedhsaLocal G o H η α_g θ₀ t
  let S_noise : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∑ i : Fin M, ∑ ℓ ∈ range H,
      (G i (θ_loc i ℓ ω) (o i (t * H + ℓ) ω) - barG_i i (θ_loc i ℓ ω))
  let S_true : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∑ i : Fin M, ∑ ℓ ∈ range H, barG_i i (θ_loc i ℓ ω)
  set D := ∑ i : Fin M, ∑ ℓ ∈ range H, ∫ ω : Ω, ‖θ_loc i ℓ ω - θ_bar ω‖ ^ 2 ∂P_meas
  have hD_nn : 0 ≤ D :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hD_fin : D = ∑ i : Fin M, ∑ ℓ : Fin H, ∫ ω : Ω, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 ∂P_meas :=
    sum_congr rfl fun i _ ↦ (Fin.sum_univ_eq_sum_range
      (fun ℓ : ℕ ↦ ∫ ω : Ω, ‖θ_loc i ℓ ω - θ_bar ω‖ ^ 2 ∂P_meas) H).symm
  have hint_dt : Integrable (fun ω ↦ ‖θ_bar ω - θ_star‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t (fun w ↦ ‖F_bar w - θ_star‖ ^ 2) _
      fun ω ↦ by simp only [θ_bar, hF_bar]
  have hint_drift (i : Fin M) (ℓ : Fin H) :
      Integrable (fun ω ↦ ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t (fun w ↦ ‖F_loc i ℓ w - F_bar w‖ ^ 2) _
      fun ω ↦ by simp only [θ_loc, θ_bar, hF_loc, hF_bar]
  have hint_T2 :
      Integrable (fun ω ↦ ‖(α / ((M : ℝ) * (H : ℝ))) •
        ∑ i : Fin M, ∑ ℓ ∈ range H, G i (θ_loc i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ ‖(α / ((M : ℝ) * (H : ℝ))) •
        ∑ i : Fin M, ∑ ℓ : Fin H, G i (F_loc i ℓ w) (F_obs i ℓ w)‖ ^ 2) _
      fun ω ↦ by simp only [← Fin.sum_univ_eq_sum_range, θ_loc, hF_loc, hF_obs]
  have hint_Snoise_sq : Integrable (fun ω ↦ ‖S_noise ω‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ ‖∑ i : Fin M, ∑ ℓ : Fin H,
        (G i (F_loc i ℓ w) (F_obs i ℓ w) - barG_i i (F_loc i ℓ w))‖ ^ 2) _
      fun ω ↦ by simp only [S_noise, ← Fin.sum_univ_eq_sum_range, θ_loc, hF_loc, hF_obs]
  have hint_Strue_sq : Integrable (fun ω ↦ ‖S_true ω‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ ‖∑ i : Fin M, ∑ ℓ : Fin H, barG_i i (F_loc i ℓ w)‖ ^ 2) _
      fun ω ↦ by simp only [S_true, ← Fin.sum_univ_eq_sum_range, θ_loc, hF_loc]
  have hT2_split :
      (∫ ω : Ω, ‖(α / ((M : ℝ) * (H : ℝ))) •
          ∑ i : Fin M, ∑ ℓ ∈ range H, G i (θ_loc i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ∂P_meas) ≤
        (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * (∫ ω, ‖S_noise ω‖ ^ 2 ∂P_meas) +
          (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * (∫ ω, ‖S_true ω‖ ^ 2 ∂P_meas) := by
    have hpt (ω : Ω) :
        ‖(α / ((M : ℝ) * (H : ℝ))) •
            ∑ i : Fin M, ∑ ℓ ∈ range H, G i (θ_loc i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ≤
          (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_noise ω‖ ^ 2 +
            (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_true ω‖ ^ 2 := by
      have hSG : (∑ i : Fin M, ∑ ℓ ∈ range H, G i (θ_loc i ℓ ω) (o i (t * H + ℓ) ω)) =
          S_noise ω + S_true ω := by
        simp only [S_noise, S_true, ← sum_add_distrib, sub_add_cancel]
      rw [hSG, norm_smul, Real.norm_of_nonneg (div_nonneg hα0 hMH_pos.le)]
      have hmul := mul_le_mul_of_nonneg_left
        (norm_add_sq_le_two_mul_add_sq (S_noise ω) (S_true ω))
        (by positivity : 0 ≤ (α / ((M : ℝ) * (H : ℝ))) ^ 2)
      linarith [show ((α / ((M : ℝ) * (H : ℝ))) * ‖S_noise ω + S_true ω‖) ^ 2 =
          (α / ((M : ℝ) * (H : ℝ))) ^ 2 * ‖S_noise ω + S_true ω‖ ^ 2 by ring,
        show (α / ((M : ℝ) * (H : ℝ))) ^ 2 * (2 * ‖S_noise ω‖ ^ 2 + 2 * ‖S_true ω‖ ^ 2) =
          (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_noise ω‖ ^ 2 +
            (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_true ω‖ ^ 2 by ring]
    calc _ ≤ ∫ ω, ((2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_noise ω‖ ^ 2 +
            (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_true ω‖ ^ 2) ∂P_meas :=
          integral_mono hint_T2 ((hint_Snoise_sq.const_mul _).add (hint_Strue_sq.const_mul _)) hpt
      _ = _ := by
          rw [integral_add (hint_Snoise_sq.const_mul _) (hint_Strue_sq.const_mul _),
            integral_const_mul, integral_const_mul]
  have hSnoise_bound :
      (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * (∫ ω, ‖S_noise ω‖ ^ 2 ∂P_meas) ≤
        128 * α ^ 2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          64 * (α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ))) +
          (128 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) * D := by
    rw [integral_norm_sum_noisy_sub_localTrueOp_sq G hP hIndep hIID η α_g θ₀ t]
    have hterm (i : Fin M) (ℓ : Fin H) :
        ∫ ω, ‖G i (θ_loc i ℓ.1 ω) (o i (t * H + ℓ.1) ω) - barG_i i (θ_loc i ℓ.1 ω)‖ ^ 2 ∂P_meas ≤
          64 * L ^ 2 * (∫ ω, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 ∂P_meas) +
            64 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t + 32 * L ^ 2 * σ ^ 2 := by
      have hint_lhs :
          Integrable (fun ω ↦
            ‖G i (θ_loc i ℓ.1 ω) (o i (t * H + ℓ.1) ω) - barG_i i (θ_loc i ℓ.1 ω)‖ ^ 2) P_meas :=
        integrable_round_real hIndep.measurable t
          (fun w ↦ ‖G i (F_loc i ℓ w) (F_obs i ℓ w) - barG_i i (F_loc i ℓ w)‖ ^ 2) _
          fun ω ↦ by simp only [θ_loc, hF_loc, hF_obs]
      have hpt (ω : Ω) :
          ‖G i (θ_loc i ℓ.1 ω) (o i (t * H + ℓ.1) ω) - barG_i i (θ_loc i ℓ.1 ω)‖ ^ 2 ≤
            64 * L ^ 2 * ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 +
              64 * L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2 + 32 * L ^ 2 * σ ^ 2 := by
        have hc := norm_noisy_sub_localTrueOp_le hM hG (hP.isProbDist_stationaryDist i)
          θ_star (θ_loc i ℓ.1 ω) (o i (t * H + ℓ.1) ω)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hc 2
        have hab : (‖θ_loc i ℓ.1 ω - θ_star‖ + σ) ^ 2 ≤
            2 * ‖θ_loc i ℓ.1 ω - θ_star‖ ^ 2 + 2 * σ ^ 2 := by
          nlinarith [sq_nonneg (‖θ_loc i ℓ.1 ω - θ_star‖ - σ)]
        have htri : ‖θ_loc i ℓ.1 ω - θ_star‖ ^ 2 ≤
            2 * ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 + 2 * ‖θ_bar ω - θ_star‖ ^ 2 := by
          rw [show θ_loc i ℓ.1 ω - θ_star = (θ_loc i ℓ.1 ω - θ_bar ω) + (θ_bar ω - θ_star) by abel]
          exact norm_add_sq_le_two_mul_add_sq _ _
        nlinarith [sq_nonneg L]
      calc ∫ ω, ‖G i (θ_loc i ℓ.1 ω) (o i (t * H + ℓ.1) ω) - barG_i i (θ_loc i ℓ.1 ω)‖ ^ 2 ∂P_meas
          ≤ ∫ ω, (64 * L ^ 2 * ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 +
              64 * L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2 + 32 * L ^ 2 * σ ^ 2) ∂P_meas :=
            integral_mono hint_lhs
              ((((hint_drift i ℓ).const_mul _).add (hint_dt.const_mul _)).add (integrable_const _))
              hpt
        _ = _ := by
            rw [integral_add₃ ((hint_drift i ℓ).const_mul _) (hint_dt.const_mul _)
              (integrable_const _), integral_const_mul, integral_const_mul, integral_const,
              probReal_univ, one_smul, ← fedhsaMSE_def]
    have hsum_noise :
        (∑ i : Fin M, ∑ ℓ ∈ range H,
            ∫ ω, ‖G i (θ_loc i ℓ ω) (o i (t * H + ℓ) ω) - barG_i i (θ_loc i ℓ ω)‖ ^ 2 ∂P_meas) ≤
          64 * L ^ 2 * D +
            ((M : ℝ) * (H : ℝ)) * (64 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
              32 * L ^ 2 * σ ^ 2) := by
      simp_rw [← Fin.sum_univ_eq_sum_range, hD_fin]
      calc ∑ i : Fin M, ∑ ℓ : Fin H,
              ∫ ω, ‖G i (θ_loc i ℓ.1 ω) (o i (t * H + ℓ.1) ω) -
                barG_i i (θ_loc i ℓ.1 ω)‖ ^ 2 ∂P_meas
          ≤ ∑ i : Fin M, ∑ ℓ : Fin H,
              (64 * L ^ 2 * (∫ ω, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 ∂P_meas) +
                (64 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t + 32 * L ^ 2 * σ ^ 2)) :=
            sum_le_sum fun i _ ↦ sum_le_sum fun ℓ _ ↦ by linarith [hterm i ℓ]
        _ = _ := by
            simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_sum]
            ring
    have hmul := mul_le_mul_of_nonneg_left hsum_noise
      (by positivity : 0 ≤ 2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2))
    have hexp :
        (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
            (64 * L ^ 2 * D +
              ((M : ℝ) * (H : ℝ)) * (64 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
                32 * L ^ 2 * σ ^ 2)) =
          (128 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
            64 * (α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ))) +
            (128 * α ^ 2 * L ^ 2 / (((M : ℝ) * (H : ℝ)) ^ 2)) * D := by
      field_simp [hM_pos.ne', hH_pos.ne']; ring
    have hdt_nn := fedhsaMSE_nonneg G o H η α_g θ₀ θ_star P_meas t
    have hdiv1 : 1 / ((M : ℝ) * (H : ℝ)) ≤ 1 := (div_le_iff₀ hMH_pos).mpr (by linarith)
    have hdiv2 : 1 / (((M : ℝ) * (H : ℝ)) ^ 2) ≤ 1 / ((M : ℝ) * (H : ℝ)) :=
      (div_le_div_iff₀ (sq_pos_of_pos hMH_pos) hMH_pos).mpr (by nlinarith)
    have hle1 := mul_le_mul_of_nonneg_left hdiv1
      (by positivity : 0 ≤ 128 * α ^ 2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t)
    have hle2 := mul_le_mul_of_nonneg_left hdiv2 (by positivity : 0 ≤ 128 * α ^ 2 * L ^ 2 * D)
    linarith [show 128 * α ^ 2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t *
        (1 / ((M : ℝ) * (H : ℝ))) =
      (128 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
        fedhsaMSE G o H η α_g θ₀ θ_star P_meas t by ring,
      show 128 * α ^ 2 * L ^ 2 * D * (1 / (((M : ℝ) * (H : ℝ)) ^ 2)) =
        (128 * α ^ 2 * L ^ 2 / (((M : ℝ) * (H : ℝ)) ^ 2)) * D by ring,
      show 128 * α ^ 2 * L ^ 2 * D * (1 / ((M : ℝ) * (H : ℝ))) =
        (128 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) * D by ring]
  have hStrue_bound :
      (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * (∫ ω, ‖S_true ω‖ ^ 2 ∂P_meas) ≤
        4 * α ^ 2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          (4 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) * D := by
    have hpt (ω : Ω) :
        (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_true ω‖ ^ 2 ≤
          4 * α ^ 2 * L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2 +
            (4 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
              ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 := by
      let diff_p : Fin M × Fin H → EuclideanSpace ℝ (Fin d) :=
        fun p ↦ barG_i p.1 (θ_loc p.1 p.2.1 ω) - barG_i p.1 (θ_bar ω)
      have hsplit :
          S_true ω = (∑ p : Fin M × Fin H, diff_p p) +
            ((M : ℝ) * (H : ℝ)) • avgTrueOp G hP.stationaryDist (θ_bar ω) := by
        have h1 :
            S_true ω =
              (∑ i : Fin M, ∑ ℓ : Fin H, diff_p (i, ℓ)) +
                ∑ i : Fin M, ∑ _ℓ : Fin H, barG_i i (θ_bar ω) := by
          simp only [S_true, diff_p, ← Fin.sum_univ_eq_sum_range, ← sum_add_distrib, sub_add_cancel]
        rw [h1, (Fintype.sum_prod_type diff_p).symm]
        congr 1
        simp only [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ H, ← smul_sum]
        rw [avgTrueOp_apply, smul_smul]
        congr 1; field_simp [hM_pos.ne']
      have h2 := norm_add_sq_le_two_mul_add_sq (∑ p : Fin M × Fin H, diff_p p)
        (((M : ℝ) * (H : ℝ)) • avgTrueOp G hP.stationaryDist (θ_bar ω))
      rw [← hsplit] at h2
      have hj := norm_sum_sq_le_card_mul_sum_norm_sq (univ : Finset (Fin M × Fin H)) diff_p
      have hcard : ((univ : Finset (Fin M × Fin H)).card : ℝ) = (M : ℝ) * (H : ℝ) := by simp
      rw [hcard, Fintype.sum_prod_type (fun p : Fin M × Fin H ↦ ‖diff_p p‖ ^ 2)] at hj
      have hlip_sum :
          (∑ i : Fin M, ∑ ℓ : Fin H, ‖diff_p (i, ℓ)‖ ^ 2) ≤
            L ^ 2 * ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 := by
        simp_rw [mul_sum]
        refine sum_le_sum fun i _ ↦ sum_le_sum fun ℓ _ ↦ ?_
        have hlip := norm_localTrueOp_sub_le hG (hP.isProbDist_stationaryDist i)
          (θ_loc i ℓ.1 ω) (θ_bar ω)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hlip 2]
      have hjensen := hj.trans (mul_le_mul_of_nonneg_left hlip_sum hMH_pos.le)
      have hlip_avg : ‖avgTrueOp G hP.stationaryDist (θ_bar ω)‖ ≤ L * ‖θ_bar ω - θ_star‖ := by
        simpa only [hroot, sub_zero] using
          norm_avgTrueOp_sub_le hM hG hP.isProbDist_stationaryDist (θ_bar ω) θ_star
      have havg :
          ‖((M : ℝ) * (H : ℝ)) • avgTrueOp G hP.stationaryDist (θ_bar ω)‖ ^ 2 ≤
            ((M : ℝ) ^ 2 * (H : ℝ) ^ 2) * (L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hMH_pos.le, mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hlip_avg 2]) (by positivity)
      have hcomb :
          ‖S_true ω‖ ^ 2 ≤
            2 * (((M : ℝ) * (H : ℝ)) *
              (L ^ 2 * ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2)) +
            2 * (((M : ℝ) ^ 2 * (H : ℝ) ^ 2) * (L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb
        (by positivity : 0 ≤ 2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2))
      have hid :
          (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
              (2 * (((M : ℝ) * (H : ℝ)) *
                  (L ^ 2 * ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2)) +
                2 * (((M : ℝ) ^ 2 * (H : ℝ) ^ 2) * (L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2))) =
            4 * α ^ 2 * L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2 +
              (4 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
                ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2 := by
        field_simp [hM_pos.ne', hH_pos.ne']; ring
      linarith
    have hint_drift_sum :=
      integrable_sum_finset univ fun i _ ↦ integrable_sum_finset univ fun ℓ _ ↦ hint_drift i ℓ
    rw [← integral_const_mul, hD_fin]
    calc ∫ ω, (2 * α ^ 2 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ‖S_true ω‖ ^ 2 ∂P_meas
        ≤ ∫ ω, (4 * α ^ 2 * L ^ 2 * ‖θ_bar ω - θ_star‖ ^ 2 +
            (4 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
              ∑ i : Fin M, ∑ ℓ : Fin H, ‖θ_loc i ℓ.1 ω - θ_bar ω‖ ^ 2) ∂P_meas :=
          integral_mono (hint_Strue_sq.const_mul _)
            ((hint_dt.const_mul _).add (hint_drift_sum.const_mul _)) hpt
      _ = _ := by
          rw [integral_add (hint_dt.const_mul _) (hint_drift_sum.const_mul _),
            integral_const_mul, integral_const_mul, ← fedhsaMSE_def,
            integral_sum_finset univ fun i _ ↦ integrable_sum_finset univ fun ℓ _ ↦ hint_drift i ℓ]
          congr 2
          exact sum_congr rfl fun i _ ↦ integral_sum_finset univ fun ℓ _ ↦ hint_drift i ℓ
  exact (hT2_split.trans (add_le_add hSnoise_bound hStrue_bound)).trans_eq
    (by dsimp only [D, θ_loc, θ_bar]; ring)

/-- Lemma 2 (`\label{lem::onestep_iid}`, L915–1028): under Assumptions 1–4 and i.i.d. sampling
from the stationary distributions $\{\mu_i\}_{i \in [M]}$, for any non-negative effective step-size
$\alpha = H \eta \alpha_g \ge 0$ and round $t \in \mathbb{N}$,
$\mathbb{E}[\|\bar\theta^{(t+1)} - \theta^\star\|_2^2] \le (1 - \alpha \mu + C \alpha^2 L^2)
\mathbb{E}[\|\bar\theta^{(t)} - \theta^\star\|_2^2] + C \frac{\alpha^2 L^2 \sigma^2}{M H} + C
(\frac{\alpha L^2}{\mu M H} + \frac{\alpha^2 L^2}{M H}) \sum_{i=1}^M \sum_{\ell=0}^{H-1}
\mathbb{E}[\|\theta_{i, \ell}^{(t)} - \bar\theta^{(t)}\|_2^2]$. -/
theorem lem_onestep_iid {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas)
    {η α_g : ℝ} (hα0 : 0 ≤ effectiveStepSize H η α_g)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    fedhsaMSE G o H η α_g θ₀ θ_star P_meas (t + 1) ≤
      (1 - effectiveStepSize H η α_g * μ_mono +
          iidOneStepConst * effectiveStepSize H η α_g ^ 2 * L ^ 2) *
        fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
      iidOneStepConst *
        (effectiveStepSize H η α_g ^ 2 * L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
          ((M : ℝ) * (H : ℝ))) +
      iidOneStepConst *
        (effectiveStepSize H η α_g * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) +
          effectiveStepSize H η α_g ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
        ∑ i : Fin M, ∑ ℓ ∈ range H,
          ∫ ω : Ω,
            ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
              fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hμ_pos : 0 < μ_mono := hMono.mu_pos
  have hT1 := bound_T1_iid hM hH hG hP hroot hMono hIndep hIID hα0 θ₀ t
  have hT2 := bound_T2_iid hM hH hG hP hroot hIndep hIID hα0 θ₀ t
  set α := effectiveStepSize H η α_g
  obtain ⟨F_bar, F_loc, F_obs, hF_bar, hF_loc, hF_obs⟩ :=
    exists_round_history_witness G o H η α_g θ₀ t
  let S_G : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∑ i : Fin M, ∑ ℓ ∈ range H,
      G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)
  let Φ_SG : (Fin M → Fin ((t + 1) * H) → S) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ ∑ i : Fin M, ∑ ℓ : Fin H, G i (F_loc i ℓ w) (F_obs i ℓ w)
  have hΦ_SG (ω : Ω) : S_G ω = Φ_SG (historyTuple o ((t + 1) * H) ω) := by
    simp only [S_G, Φ_SG, ← Fin.sum_univ_eq_sum_range, hF_loc, hF_obs]
  have hint_dt : Integrable (fun ω ↦ ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t (fun w ↦ ‖F_bar w - θ_star‖ ^ 2) _
      fun ω ↦ by simp only [hF_bar]
  have hint_T1 :
      Integrable (fun ω ↦ 2 * ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
        (α / ((M : ℝ) * (H : ℝ))) • S_G ω⟫_ℝ) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ 2 * ⟪F_bar w - θ_star, (α / ((M : ℝ) * (H : ℝ))) • Φ_SG w⟫_ℝ) _
      fun ω ↦ by simp only [hF_bar, hΦ_SG]
  have hint_T2 : Integrable (fun ω ↦ ‖(α / ((M : ℝ) * (H : ℝ))) • S_G ω‖ ^ 2) P_meas :=
    integrable_round_real hIndep.measurable t
      (fun w ↦ ‖(α / ((M : ℝ) * (H : ℝ))) • Φ_SG w‖ ^ 2) _ fun ω ↦ by simp only [hΦ_SG]
  have hdecomp :
      fedhsaMSE G o H η α_g θ₀ θ_star P_meas (t + 1) =
        fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          (∫ ω, 2 * ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
            (α / ((M : ℝ) * (H : ℝ))) • S_G ω⟫_ℝ ∂P_meas) +
          (∫ ω, ‖(α / ((M : ℝ) * (H : ℝ))) • S_G ω‖ ^ 2 ∂P_meas) := by
    rw [fedhsaMSE_def, fedhsaMSE_def]
    have hpt (ω : Ω) :
        ‖fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - θ_star‖ ^ 2 =
          ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 +
            2 * ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
              (α / ((M : ℝ) * (H : ℝ))) • S_G ω⟫_ℝ +
            ‖(α / ((M : ℝ) * (H : ℝ))) • S_G ω‖ ^ 2 := by
      have hupd :
          fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - θ_star =
            (fedhsaGlobal G o H η α_g θ₀ t ω - θ_star) +
              (α / ((M : ℝ) * (H : ℝ))) • S_G ω := by
        calc fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - θ_star
            = (fedhsaGlobal G o H η α_g θ₀ t ω - θ_star) +
                (fedhsaGlobal G o H η α_g θ₀ (t + 1) ω -
                  fedhsaGlobal G o H η α_g θ₀ t ω) := by abel
          _ = _ := by rw [fedhsaGlobal_succ_sub_effective hM hH G o η α_g θ₀ t ω]
      rw [hupd, norm_add_sq_real]
    simp_rw [hpt]
    exact integral_add₃ hint_dt hint_T1 hint_T2
  dsimp only [S_G] at hdecomp
  set D := ∑ i : Fin M, ∑ ℓ ∈ range H,
    ∫ ω : Ω, ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas
  have hD_nn : 0 ≤ D :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hnoise_nn :
      0 ≤ α ^ 2 * L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 / ((M : ℝ) * (H : ℝ)) := by positivity
  have hdrift1_nn : 0 ≤ (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ))) * D := by positivity
  rw [hdecomp, iidOneStepConst_def]
  linarith [show (1 - α * μ_mono + 132 * α ^ 2 * L ^ 2) *
        fedhsaMSE G o H η α_g θ₀ θ_star P_meas t =
      fedhsaMSE G o H η α_g θ₀ θ_star P_meas t -
        α * μ_mono * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
        132 * α ^ 2 * L ^ 2 * fedhsaMSE G o H η α_g θ₀ θ_star P_meas t by ring,
    show 132 * (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) +
        α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) * D =
      132 * (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) * D) +
        132 * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ)) * D by ring]

/-- Outer-existential universal-constant formulation of Lemma 2. -/
theorem exists_universal_lem_onestep_iid :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {d M H : ℕ} {S Ω : Type*}
        [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
        (hM : 0 < M) (_hH : 0 < H)
        {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
        {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
        {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
        {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
        (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
        (_hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
        {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
        (_hIID : IsIIDStationarySampling hP o P_meas)
        {η α_g : ℝ} (_hα0 : 0 ≤ effectiveStepSize H η α_g)
        (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ),
        fedhsaMSE G o H η α_g θ₀ θ_star P_meas (t + 1) ≤
          (1 - effectiveStepSize H η α_g * μ_mono +
              C * effectiveStepSize H η α_g ^ 2 * L ^ 2) *
            fedhsaMSE G o H η α_g θ₀ θ_star P_meas t +
          C *
            (effectiveStepSize H η α_g ^ 2 * L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
              ((M : ℝ) * (H : ℝ))) +
          C *
            (effectiveStepSize H η α_g * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) +
              effectiveStepSize H η α_g ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              ∫ ω : Ω,
                ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω -
                  fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ∂P_meas := by
  refine ⟨iidOneStepConst, one_le_iidOneStepConst, ?_⟩
  intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
    hIndep hIID η α_g hα0 θ₀ t
  exact lem_onestep_iid hM hH hG hP hroot hMono hIndep hIID hα0 θ₀ t

end OneStepIID

/-! ### 3. Finite-time MSE bound under i.i.d. sampling (Theorem 1) -/

section Theorem1IID

/-- Universal step-size constant $C \ge 1$ in Theorem 1 (`\label{thm::iid_mse}`, L365, L1057). -/
noncomputable def iidStepConst : ℝ := iidOneStepConst * (1 + 2 * driftConst)

theorem iidStepConst_def : iidStepConst = iidOneStepConst * (1 + 2 * driftConst) := by rfl

theorem one_le_iidStepConst : 1 ≤ iidStepConst := by
  rw [iidStepConst_def]; nlinarith [one_le_iidOneStepConst, one_le_driftConst]

/-- Universal output MSE constant in Theorem 1 (`\label{thm::iid_mse}`, L368, L1053–1055). -/
noncomputable def iidMSEConst : ℝ := 2 * iidStepConst

theorem iidMSEConst_def : iidMSEConst = 2 * iidStepConst := by rfl

theorem one_le_iidMSEConst : 1 ≤ iidMSEConst := by
  rw [iidMSEConst_def]; linarith [one_le_iidStepConst]

private lemma mul_sum_one_sub_pow (x : ℝ) (T : ℕ) :
    x * (∑ t ∈ range T, (1 - x) ^ t) = 1 - (1 - x) ^ T := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Theorem 1 (`\label{thm::iid_mse}`, L364–372, proof L1033–1058): under Assumptions 1–4 and
i.i.d. stationary sampling, with $\alpha_g = 1$ and $0 \le \eta \le \frac{\mu}{2 C L^2 H}$, for
every communication round $T \in \mathbb{N}$,
$d_T \le \exp(-\frac{\mu}{2} \alpha T) \|\bar\theta^{(0)} - \theta^\star\|_2^2 + C_{\mathrm{out}}
(\frac{\alpha L^2}{\mu M H} + \frac{\alpha^2 L^4}{\mu^2}) \sigma^2$. -/
theorem thm_iid_mse {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hIID : IsIIDStationarySampling hP o P_meas)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ_mono / (2 * iidStepConst * L ^ 2 * (H : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
      Real.exp (-(μ_mono / 2) * effectiveStepSize H η 1 * (T : ℝ)) * ‖θ₀ - θ_star‖ ^ 2 +
        iidMSEConst *
          (effectiveStepSize H η 1 * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) +
            effectiveStepSize H η 1 ^ 2 * L ^ 4 / (μ_mono ^ 2)) *
          noiseParam hM σ_vec θ_star ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL1 : 1 ≤ L := hG.one_le_L
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hμ0 : 0 < μ_mono := hMono.mu_pos
  have hμ1 : μ_mono ≤ 1 := hMono.mu_le_one
  have hC1 : 1 ≤ iidStepConst := one_le_iidStepConst
  set α := effectiveStepSize H η 1
  have hα_eq : α = (H : ℝ) * η := by simp [α]
  have hα0 : 0 ≤ α := by rw [hα_eq]; positivity
  set σ := noiseParam hM σ_vec θ_star
  have hα_step : 2 * iidStepConst * α * L ^ 2 ≤ μ_mono := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * iidStepConst * L ^ 2 * (H : ℝ))).mp hη
    calc 2 * iidStepConst * α * L ^ 2
        = η * (2 * iidStepConst * L ^ 2 * (H : ℝ)) := by rw [hα_eq]; ring
      _ ≤ μ_mono := h1
  have hαL2_le_mu : α * L ^ 2 ≤ μ_mono := by nlinarith [mul_nonneg hα0 (sq_nonneg L)]
  have hαL2_le_one : α * L ^ 2 ≤ 1 := hαL2_le_mu.trans hμ1
  have hαL_le_one : α * L ≤ 1 :=
    (by nlinarith [mul_nonneg hα0 hL0.le] : α * L ≤ α * L ^ 2).trans hαL2_le_one
  have hη_drift : η ≤ 1 / (L * (H : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hL0 hH_pos)]
    calc η * (L * (H : ℝ)) = α * L := by rw [hα_eq]; ring
      _ ≤ 1 := hαL_le_one
  have hα_le_inv_mu : α ≤ 1 / μ_mono := by
    rw [le_div_iff₀ hμ0]
    have hL2_ge : 1 ≤ L ^ 2 := by nlinarith
    nlinarith [mul_nonneg hα0 hμ0.le]
  set r := 1 - α * μ_mono / 2
  have hr_nn : 0 ≤ r := by
    have hαμ : α * μ_mono ≤ 1 := (le_div_iff₀ hμ0).mp hα_le_inv_mu
    dsimp only [r]; linarith
  set B_noise :=
    iidStepConst * (α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ)) + α ^ 3 * L ^ 4 / μ_mono) * σ ^ 2
  have honestep (t : ℕ) :
      fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t + 1) ≤
        r * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + B_noise := by
    have hlem2 := lem_onestep_iid hM hH hG hP hroot hMono hIndep hIID hα0 θ₀ t
    obtain ⟨F_bar, F_loc, _, hF_bar, hF_loc, _⟩ := exists_round_history_witness G o H η 1 θ₀ t
    have hint_dt : Integrable (fun ω ↦ ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2) P_meas :=
      integrable_round_real hIndep.measurable t (fun w ↦ ‖F_bar w - θ_star‖ ^ 2) _
        fun ω ↦ by simp only [hF_bar]
    have hdrift_int (i : Fin M) (ℓ : Fin H) :
        ∫ ω : Ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ.1 ω -
            fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas ≤
          driftConst * α ^ 2 * L ^ 2 *
            (fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + σ ^ 2) := by
      have hint_lhs :
          Integrable (fun ω ↦ ‖fedhsaLocal G o H η 1 θ₀ t i ℓ.1 ω -
            fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2) P_meas :=
        integrable_round_real hIndep.measurable t (fun w ↦ ‖F_loc i ℓ w - F_bar w‖ ^ 2) _
          fun ω ↦ by simp only [hF_loc, hF_bar]
      have hpt (ω : Ω) :
          ‖fedhsaLocal G o H η 1 θ₀ t i ℓ.1 ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ≤
            driftConst * α ^ 2 * L ^ 2 *
              (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 + σ ^ 2) := by
        have hd := lem_drift hM hH hG o hη0 hη_drift 1 θ₀ θ_star t i ℓ.2.le ω
        rwa [show η ^ 2 * L ^ 2 * (H : ℝ) ^ 2 = α ^ 2 * L ^ 2 by rw [hα_eq]; ring,
          ← mul_assoc] at hd
      calc ∫ ω : Ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ.1 ω -
              fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas
          ≤ ∫ ω : Ω, driftConst * α ^ 2 * L ^ 2 *
              (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 + σ ^ 2) ∂P_meas :=
            integral_mono hint_lhs ((hint_dt.add (integrable_const _)).const_mul _) hpt
        _ = _ := by
            rw [integral_const_mul, integral_add hint_dt (integrable_const _), integral_const,
              probReal_univ, one_smul, ← fedhsaMSE_def]
    have hD_sum :
        (∑ i : Fin M, ∑ ℓ ∈ range H,
            ∫ ω : Ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω -
              fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas) ≤
          ((M : ℝ) * (H : ℝ)) * driftConst * α ^ 2 * L ^ 2 *
            (fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + σ ^ 2) := by
      simp_rw [← Fin.sum_univ_eq_sum_range]
      calc ∑ i : Fin M, ∑ ℓ : Fin H,
              ∫ ω : Ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ.1 ω -
                fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas
          ≤ ∑ _i : Fin M, ∑ _ℓ : Fin H,
              (driftConst * α ^ 2 * L ^ 2 *
                (fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + σ ^ 2)) :=
            sum_le_sum fun i _ ↦ sum_le_sum fun ℓ _ ↦ hdrift_int i ℓ
        _ = _ := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    set dt := fedhsaMSE G o H η 1 θ₀ θ_star P_meas t
    have hdt_nn : 0 ≤ dt := fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t
    have hC0 : 0 ≤ iidOneStepConst := zero_le_one.trans one_le_iidOneStepConst
    have hd0 : 0 ≤ driftConst := zero_le_one.trans one_le_driftConst
    have hplug := mul_le_mul_of_nonneg_left hD_sum
      (by positivity : 0 ≤ iidOneStepConst *
        (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) + α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))))
    have hcancel :
        iidOneStepConst *
            (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) + α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ))) *
            (((M : ℝ) * (H : ℝ)) * driftConst * α ^ 2 * L ^ 2 * (dt + σ ^ 2)) =
          iidOneStepConst * driftConst * (α ^ 3 * L ^ 4 / μ_mono + α ^ 4 * L ^ 4) *
            (dt + σ ^ 2) := by
      field_simp [hM_pos.ne', hH_pos.ne', hμ0.ne']
    have hdeg1 : α ^ 3 * L ^ 4 / μ_mono ≤ α ^ 2 * L ^ 2 := by
      rw [div_le_iff₀ hμ0]
      calc α ^ 3 * L ^ 4 = (α ^ 2 * L ^ 2) * (α * L ^ 2) := by ring
        _ ≤ (α ^ 2 * L ^ 2) * μ_mono := mul_le_mul_of_nonneg_left hαL2_le_mu (by positivity)
    have hdeg2 : α ^ 4 * L ^ 4 ≤ α ^ 2 * L ^ 2 := by
      have hsq1 : (α * L) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hα0 hL0.le]
      calc α ^ 4 * L ^ 4 = (α ^ 2 * L ^ 2) * (α * L) ^ 2 := by ring
        _ ≤ (α ^ 2 * L ^ 2) * 1 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = α ^ 2 * L ^ 2 := mul_one _
    have hdeg3 : α ^ 4 * L ^ 4 ≤ α ^ 3 * L ^ 4 / μ_mono := by
      calc α ^ 4 * L ^ 4 = (α ^ 3 * L ^ 4) * α := by ring
        _ ≤ (α ^ 3 * L ^ 4) * (1 / μ_mono) := mul_le_mul_of_nonneg_left hα_le_inv_mu (by positivity)
        _ = α ^ 3 * L ^ 4 / μ_mono := by ring
    have hdt_part :
        iidOneStepConst * driftConst * (α ^ 3 * L ^ 4 / μ_mono + α ^ 4 * L ^ 4) * dt ≤
          (2 * iidOneStepConst * driftConst) * α ^ 2 * L ^ 2 * dt := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : α ^ 3 * L ^ 4 / μ_mono + α ^ 4 * L ^ 4 ≤
          2 * (α ^ 2 * L ^ 2)) (mul_nonneg hC0 hd0)) hdt_nn
      linarith
    have hsig_part :
        iidOneStepConst * (α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ))) +
            iidOneStepConst * driftConst * (α ^ 3 * L ^ 4 / μ_mono + α ^ 4 * L ^ 4) * σ ^ 2 ≤
          B_noise := by
      dsimp only [B_noise]; rw [iidStepConst_def]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : α ^ 3 * L ^ 4 / μ_mono + α ^ 4 * L ^ 4 ≤
          2 * (α ^ 3 * L ^ 4 / μ_mono)) (mul_nonneg hC0 hd0)) (sq_nonneg σ)
      have hpos1 : 0 ≤ 2 * iidOneStepConst * driftConst *
          (α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ))) := by positivity
      have hpos2 : 0 ≤ iidOneStepConst * (α ^ 3 * L ^ 4 / μ_mono) * σ ^ 2 := by positivity
      linarith [show iidOneStepConst * (1 + 2 * driftConst) *
          (α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ)) + α ^ 3 * L ^ 4 / μ_mono) * σ ^ 2 =
        iidOneStepConst * (α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ))) +
          2 * iidOneStepConst * driftConst * (α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ))) +
          iidOneStepConst * (α ^ 3 * L ^ 4 / μ_mono) * σ ^ 2 +
          iidOneStepConst * driftConst * (2 * (α ^ 3 * L ^ 4 / μ_mono)) * σ ^ 2 by ring]
    have hcoef_r : 1 - α * μ_mono + iidStepConst * α ^ 2 * L ^ 2 ≤ r := by
      dsimp only [r]
      linarith [mul_le_mul_of_nonneg_left hα_step hα0,
        show α * (2 * iidStepConst * α * L ^ 2) = 2 * (iidStepConst * α ^ 2 * L ^ 2) by ring]
    have hr_part := mul_le_mul_of_nonneg_right hcoef_r hdt_nn
    linarith [show (1 - α * μ_mono + iidOneStepConst * α ^ 2 * L ^ 2) * dt +
        (2 * iidOneStepConst * driftConst) * α ^ 2 * L ^ 2 * dt =
      (1 - α * μ_mono + iidStepConst * α ^ 2 * L ^ 2) * dt by rw [iidStepConst_def]; ring]
  have hunroll : ∀ k : ℕ,
      fedhsaMSE G o H η 1 θ₀ θ_star P_meas k ≤
        r ^ k * ‖θ₀ - θ_star‖ ^ 2 + B_noise * ∑ t ∈ range k, r ^ t := by
    intro k
    induction k with
    | zero => simp [fedhsaMSE_zero]
    | succ k ih =>
      have h1 := honestep k
      have h2 := mul_le_mul_of_nonneg_left ih hr_nn
      have hgeom : r * (B_noise * ∑ t ∈ range k, r ^ t) + B_noise =
          B_noise * ∑ t ∈ range (k + 1), r ^ t := by
        rw [sum_range_succ' (fun t ↦ r ^ t) k, pow_zero, mul_add, mul_one, ← mul_assoc,
          mul_comm r B_noise, mul_assoc, mul_sum]
        exact congrArg (· + B_noise) (congrArg (B_noise * ·)
          (sum_congr rfl fun t _ ↦ (pow_succ' r t).symm))
      calc fedhsaMSE G o H η 1 θ₀ θ_star P_meas (k + 1)
          ≤ r * (r ^ k * ‖θ₀ - θ_star‖ ^ 2 + B_noise * ∑ t ∈ range k, r ^ t) + B_noise := by
            linarith
        _ = r ^ (k + 1) * ‖θ₀ - θ_star‖ ^ 2 +
              (r * (B_noise * ∑ t ∈ range k, r ^ t) + B_noise) := by rw [pow_succ']; ring
        _ = _ := by rw [hgeom]
  have hexp_part :
      r ^ T * ‖θ₀ - θ_star‖ ^ 2 ≤
        Real.exp (-(μ_mono / 2) * α * (T : ℝ)) * ‖θ₀ - θ_star‖ ^ 2 := by
    have h1 : r ≤ Real.exp (-(α * μ_mono / 2)) := by
      dsimp only [r]; linarith [Real.add_one_le_exp (-(α * μ_mono / 2))]
    have hpow : r ^ T ≤ Real.exp (-(μ_mono / 2) * α * (T : ℝ)) := by
      calc r ^ T
          ≤ (Real.exp (-(α * μ_mono / 2))) ^ T := pow_le_pow_left₀ hr_nn h1 T
        _ = Real.exp ((T : ℝ) * (-(α * μ_mono / 2))) :=
          (Real.exp_nat_mul (-(α * μ_mono / 2)) T).symm
        _ = Real.exp (-(μ_mono / 2) * α * (T : ℝ)) := by congr 1; ring
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hnoise_part :
      B_noise * (∑ t ∈ range T, r ^ t) ≤
        iidMSEConst *
          (α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) + α ^ 2 * L ^ 4 / (μ_mono ^ 2)) * σ ^ 2 := by
    rcases eq_or_lt_of_le hα0 with hα_zero | hα_pos
    · dsimp only [B_noise]; rw [← hα_zero]; simp
    · set x := α * μ_mono / 2
      have hsum_le : ∑ t ∈ range T, r ^ t ≤ 2 / (α * μ_mono) := by
        have hid : x * (∑ t ∈ range T, r ^ t) = 1 - r ^ T := mul_sum_one_sub_pow x T
        have hpow_nn : 0 ≤ r ^ T := pow_nonneg hr_nn T
        rw [le_div_iff₀ (mul_pos hα_pos hμ0)]
        linarith [show (∑ t ∈ range T, r ^ t) * (α * μ_mono) =
          2 * (x * ∑ t ∈ range T, r ^ t) by dsimp only [x]; ring]
      have hB_nn : 0 ≤ B_noise := by
        dsimp only [B_noise]
        have : 0 ≤ iidStepConst := zero_le_one.trans one_le_iidStepConst
        positivity
      calc B_noise * (∑ t ∈ range T, r ^ t)
          ≤ B_noise * (2 / (α * μ_mono)) := mul_le_mul_of_nonneg_left hsum_le hB_nn
        _ = _ := by
            dsimp only [B_noise]; rw [iidMSEConst_def]
            field_simp [hα_pos.ne', hμ0.ne', hM_pos.ne', hH_pos.ne']
  exact (hunroll T).trans (add_le_add hexp_part hnoise_part)

/-- Verbatim universal-constant formulation of Theorem 1 (`\label{thm::iid_mse}`, L364–372): there
exist universal constants $C \ge 1$ and $C_{\mathrm{out}} \ge 1$ independent of all problem,
operator, state-space, and horizon parameters such that `thm_iid_mse` holds whenever $\alpha_g = 1$
and $0 \le \eta \le \frac{\mu}{2 C L^2 H}$. -/
theorem exists_universal_thm_iid_mse :
    ∃ C C_out : ℝ, 1 ≤ C ∧ 1 ≤ C_out ∧
      ∀ {d M H : ℕ} {S Ω : Type*}
        [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace Ω] {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
        (hM : 0 < M) (_hH : 0 < H)
        {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
        {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
        {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
        {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
        (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
        (_hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
        {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
        (_hIID : IsIIDStationarySampling hP o P_meas)
        {η : ℝ} (_hη0 : 0 ≤ η) (_hη : η ≤ μ_mono / (2 * C * L ^ 2 * (H : ℝ)))
        (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ),
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
          Real.exp (-(μ_mono / 2) * effectiveStepSize H η 1 * (T : ℝ)) * ‖θ₀ - θ_star‖ ^ 2 +
            C_out *
              (effectiveStepSize H η 1 * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ)) +
                effectiveStepSize H η 1 ^ 2 * L ^ 4 / (μ_mono ^ 2)) *
              noiseParam hM σ_vec θ_star ^ 2 := by
  refine ⟨iidStepConst, iidMSEConst, one_le_iidStepConst, one_le_iidMSEConst, ?_⟩
  intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
    hIndep hIID η hη0 hη θ₀ T
  exact thm_iid_mse hM hH hG hP hroot hMono hIndep hIID hη0 hη θ₀ T

end Theorem1IID

end Papers.arxiv_2504_11645
