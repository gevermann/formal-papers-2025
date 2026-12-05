module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.OptimismRule
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Markov Conditional Independence and Decomposition Events

This module formalizes conditional past-future independence for discrete-time Markov chains and
the decomposition events `ℰ_1(T)`, `D_{1,T}`, `D_{2,T}`, `D_{3,T}` from `arXiv:2511.18750v1`
(`main.tex`):

1. **Conditional Independence Given Present (`lemma-mc-indep`)**:
   `counterexample_lemma_mc_indep_set` demonstrating that set-conditioning `{Q_t ∈ B}` does not
   suffice in general, together with the repaired theorems `lemma_mc_indep_const_future` and
   `lemma_mc_indep_singleton`.
2. **Events `ℰ_1(T)`, `D_{1,T}`, `D_{2,T}`, `D_{3,T}` and `lemma-MC-decom`**: `eventE1`,
   `eventD1`, `probD1`, `probD2`, `probD3`, and the repaired factorization
   `lemma_MC_decom_of_const_future`. (See `MarkovCoupling.lean` for `lemma-mc-couple` / `lemma-MC`
   and `MarkovDecomCounterexample.lean` for the 2-arm counterexample to unqualified
   `lemma-MC-decom`.)

## Main declarations

* `Papers.«arxiv-2511.18750».counterexample_lemma_mc_indep_set`,
  `Papers.«arxiv-2511.18750».lemma_mc_indep_const_future`,
  `Papers.«arxiv-2511.18750».lemma_mc_indep_singleton`
* `Papers.«arxiv-2511.18750».eventE1`, `Papers.«arxiv-2511.18750».eventD1`,
  `Papers.«arxiv-2511.18750».probD1`, `Papers.«arxiv-2511.18750».probD2`,
  `Papers.«arxiv-2511.18750».probD3`,
  `Papers.«arxiv-2511.18750».lemma_MC_decom_of_const_future`

## Source correspondence

* `lemma-mc-indep` (`main.tex:1071-1077, 2087-2108`): `counterexample_lemma_mc_indep_set`,
  `lemma_mc_indep_const_future`, `lemma_mc_indep_singleton`
* `defn-Eone`, `defn-delta`, `lemma-MC-decom` (`main.tex:943, 964-993, 1027-1128`): `eventE1`,
  `eventD1`, `probD1`, `probD2`, `probD3`, `lemma_MC_decom_of_const_future`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section ConditionalIndependence

/-- **Erratum counterexample for set-conditioned `lemma-mc-indep` (`main.tex:1071-1077,
2087-2108`)**: conditioning on `{Q_t ∈ B}` when `B` is not a singleton does not make past and
future independent. For the 2-state constant chain `Q_t = Q_0 ∈ {0, 1}` with `P(Q_0 = 0) =
P(Q_0 = 1) = 1 / 2`, taking `A = {1}`, `B = {0, 1}`, `C = {1}`, `t = 1`, and `m = 1` gives
`P(Q_0 ∈ A, Q_2 ∈ C | Q_1 ∈ B) = 1 / 2` whereas
`P(Q_2 ∈ C | Q_1 ∈ B) * P(Q_0 ∈ A | Q_1 ∈ B) = 1 / 4`. -/
theorem counterexample_lemma_mc_indep_set :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (κ : Kernel ℝ ℝ) (_ : IsMarkovKernel κ)
      (Q : ℕ → Ω → ℝ) (A B C : Set ℝ),
      HasLaw (fun ω n ↦ Q n ω) (markovChainLaw ν κ) P ∧
      MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
      0 < P.real {ω | Q 1 ω ∈ B} ∧
      P.real ({ω | Q 0 ω ∈ A ∧ ∀ i ∈ Finset.Icc 1 1, Q (1 + i) ω ∈ C} ∩ {ω | Q 1 ω ∈ B}) /
          P.real {ω | Q 1 ω ∈ B} ≠
        (P.real ({ω | ∀ i ∈ Finset.Icc 1 1, Q (1 + i) ω ∈ C} ∩ {ω | Q 1 ω ∈ B}) /
            P.real {ω | Q 1 ω ∈ B}) *
          (P.real ({ω | Q 0 ω ∈ A} ∩ {ω | Q 1 ω ∈ B}) / P.real {ω | Q 1 ω ∈ B}) := by
  let ν : Measure ℝ := ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)
  have hhalf : ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞)) = 1 := by
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simpa only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using hhalf⟩
  let κ : Kernel ℝ ℝ := Kernel.id
  let P : Measure (ℕ → ℝ) := markovChainLaw ν κ
  let Q : ℕ → (ℕ → ℝ) → ℝ := fun n x ↦ x n
  let A : Set ℝ := {1}; let B : Set ℝ := {0, 1}; let C : Set ℝ := {1}
  have hA : MeasurableSet A := measurableSet_singleton 1
  have hB : MeasurableSet B := (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hC : MeasurableSet C := measurableSet_singleton 1
  have hdiagSet : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hae_succ : ∀ n : ℕ, ∀ᵐ x ∂P, x (n + 1) = x n := fun n ↦ by
    have hdiag : (P.map fun x ↦ (x n, x (n + 1))) {p : ℝ × ℝ | p.1 ≠ p.2} = 0 := by
      have hpair : (P.map fun x ↦ (x n, x (n + 1))) = (P.map fun x : ℕ → ℝ ↦ x n) ⊗ₘ κ := by
        simpa [P] using markovChainLaw_map_pair_succ ν κ n
      rw [hpair, Measure.compProd_apply hdiagSet,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hdiagSet)]
      filter_upwards with y
      change Measure.dirac y {z : ℝ | y ≠ z} = 0
      rw [Measure.dirac_apply y, Set.indicator_of_notMem (by simp)]
    rw [Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hdiagSet]
      at hdiag
    exact ae_iff.mpr (by simpa [eq_comm] using hdiag)
  have hae01 := hae_succ 0; have hae12 := hae_succ 1
  have hP0 : P.map (fun x : ℕ → ℝ ↦ x 0) = ν := markovChainLaw_map_eval_zero ν κ
  have h1 : P.real {x | x 0 = 1} = 1 / 2 := by
    have hmap := congrArg (fun m : Measure ℝ ↦ m.real ({1} : Set ℝ)) hP0
    rw [Measure.real_def, Measure.map_apply (measurable_pi_apply 0) hA,
      ← Measure.real_def] at hmap
    rw [show {x : ℕ → ℝ | x 0 = 1} = (fun x : ℕ → ℝ ↦ x 0) ⁻¹' {1} from rfl, hmap]
    simp only [ν, Measure.real_def, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
      Set.indicator_of_mem (Set.mem_singleton (1 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({1} : Set ℝ))]; norm_num
  have h01 : P.real {x | x 0 ∈ ({0, 1} : Set ℝ)} = 1 := by
    have hmap := congrArg (fun m : Measure ℝ ↦ m.real ({0, 1} : Set ℝ)) hP0
    rw [Measure.real_def, Measure.map_apply (measurable_pi_apply 0) hB,
      ← Measure.real_def] at hmap
    rw [show {x : ℕ → ℝ | x 0 ∈ ({0, 1} : Set ℝ)} =
      (fun x : ℕ → ℝ ↦ x 0) ⁻¹' {0, 1} from rfl, hmap]
    simp only [ν, Measure.real_def, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB,
      Set.indicator_of_mem (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)),
      Set.indicator_of_mem (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))]
    simp only [Pi.one_apply, mul_one, hhalf, ENNReal.toReal_one]
  have hB_eq : P.real {x | x 1 ∈ B} = 1 := h01 ▸ measureReal_congr
    (by filter_upwards [hae01] with x hx; simp [B, hx])
  have hAB_eq : P.real ({x | x 0 ∈ A} ∩ {x | x 1 ∈ B}) = 1 / 2 := h1 ▸ measureReal_congr (by
    filter_upwards [hae01] with x hx
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A, B, Set.mem_singleton_iff,
      Set.mem_insert_iff, hx]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr h⟩⟩)
  have hCB_eq : P.real ({x | ∀ i ∈ Finset.Icc 1 1, x (1 + i) ∈ C} ∩ {x | x 1 ∈ B}) = 1 / 2 :=
    h1 ▸ measureReal_congr (by
      filter_upwards [hae01, hae12] with x hx01 hx12
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc, C, B,
        Set.mem_singleton_iff, Set.mem_insert_iff]
      refine ⟨fun ⟨h2, _⟩ ↦ ?_, fun h0 ↦ ⟨fun i hi ↦ ?_, Or.inr ?_⟩⟩
      · have h2' := h2 1 ⟨le_rfl, le_rfl⟩; linarith
      · have hi1 : i = 1 := by omega
        subst hi1; linarith
      · linarith)
  have hACB_eq : P.real ({x | x 0 ∈ A ∧ ∀ i ∈ Finset.Icc 1 1, x (1 + i) ∈ C} ∩ {x | x 1 ∈ B}) =
      1 / 2 := h1 ▸ measureReal_congr (by
    filter_upwards [hae01, hae12] with x hx01 hx12
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc, A, B, C,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨⟨h0, _⟩, _⟩ ↦ h0, fun h0 ↦ ⟨⟨h0, fun i hi ↦ ?_⟩, Or.inr ?_⟩⟩
    · have hi1 : i = 1 := by omega
      subst hi1; linarith
    · linarith)
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, ν, hν_prob, κ, inferInstance, Q, A, B, C,
    ⟨aemeasurable_id, Measure.map_id⟩, hA, hB, hC, ?_, ?_⟩
  · simp [Q, hB_eq]
  · simp only [Q, hB_eq, hAB_eq, hCB_eq, hACB_eq]; norm_num

/-- **Repaired conditional past-future independence (`lemma-mc-indep`, `main.tex:1071-1077,
2087-2108`)**: for any discrete-time Markov chain `Q`, time `t ≥ 1`, horizon `m`, measurable
past/present sets `A, B`, and future cylinder event `F := {ω | ∀ i ∈ Finset.Icc 1 m, Q (t + i) ω ∈
C}`, if the future hit probability `x ↦ (markovChainLaw (Measure.dirac x) κ).real {y | ∀ i ∈
Finset.Icc 1 m, y i ∈ C}` is constant (`= q₀`) on `B` and `0 < P.real {ω | Q t ω ∈ B}`, then
past and future are conditionally independent given `{Q_t ∈ B}`. -/
theorem lemma_mc_indep_const_future {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} [IsFiniteMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℕ → Ω → S}
    (hQ : HasLaw (fun ω n ↦ Q n ω) (markovChainLaw ν κ) P) (hQm : ∀ n, Measurable (Q n))
    {t : ℕ} (ht : 1 ≤ t) (m : ℕ) {A B C : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (q₀ : ℝ)
    (hconst : ∀ x ∈ B,
      (markovChainLaw (Measure.dirac x) κ).real {y : ℕ → S | ∀ i ∈ Finset.Icc 1 m, y i ∈ C} = q₀)
    (hpos : 0 < P.real {ω | Q t ω ∈ B}) :
    let F : Set Ω := {ω | ∀ i ∈ Finset.Icc 1 m, Q (t + i) ω ∈ C}
    P.real ({ω | Q (t - 1) ω ∈ A} ∩ F ∩ {ω | Q t ω ∈ B}) / P.real {ω | Q t ω ∈ B} =
      (P.real (F ∩ {ω | Q t ω ∈ B}) / P.real {ω | Q t ω ∈ B}) *
        (P.real ({ω | Q (t - 1) ω ∈ A} ∩ {ω | Q t ω ∈ B}) / P.real {ω | Q t ω ∈ B}) := by
  intro F
  let E_fut : Set (ℕ → S) := {y : ℕ → S | ∀ i ∈ Finset.Icc 1 m, y i ∈ C}
  have hE_fut : MeasurableSet E_fut := by
    rw [show E_fut = ⋂ i ∈ Finset.Icc 1 m, (fun y : ℕ → S ↦ y i) ⁻¹' C by ext y; simp [E_fut]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      hC.preimage (measurable_pi_apply i)
  have hF_shift : F = (processShift Q t) ⁻¹' E_fut := by
    ext ω; simp [F, E_fut, processShift_apply]
  have hjoint_eq : ∀ {H : Set Ω},
      MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (t + 1)) ↦ Q i ω) inferInstance] H →
      H ⊆ {ω | Q t ω ∈ B} → P.real (H ∩ F) = q₀ * P.real H := by
    intro H ⟨U, hU, hHU⟩ hHB
    have hH : MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (t + 1)) ↦ Q i ω) inferInstance]
        H := ⟨U, hU, hHU⟩
    have hHm : MeasurableSet H := hHU ▸ hU.preimage (measurable_pi_iff.mpr fun i ↦ hQm i.1)
    have hpre_eq := congrArg (fun μ : Measure (ℕ → S) ↦ μ.real E_fut)
      (hQ.markovChainLaw_restrict_map_processShift hQm t hH)
    have hLHS : ((P.restrict H).map (processShift Q t)).real E_fut = P.real (H ∩ F) := by
      rw [Measure.real_def, Measure.map_apply (measurable_processShift fun _ ↦ hQm _) hE_fut,
        Measure.restrict_apply (hE_fut.preimage (measurable_processShift fun _ ↦ hQm _)),
        ← hF_shift, Set.inter_comm F H, ← Measure.real_def]
    have hRHS : (markovChainLaw ((P.restrict H).map (Q t)) κ).real E_fut = q₀ * P.real H := by
      have : IsFiniteMeasure ((P.restrict H).map (Q t)) := inferInstance
      rw [Measure.markovChainLaw_eq_comp, Measure.real_def,
        Measure.bind_apply hE_fut (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hE_fut) (hQm t)]
      have hset : ∫⁻ ω, (κ.markovChainKernel (Q t ω)) E_fut ∂(P.restrict H) =
          ∫⁻ _ω in H, ENNReal.ofReal q₀ ∂P := setLIntegral_congr_fun hHm fun ω hω ↦ by
        rw [Kernel.markovChainKernel_apply, ← hconst (Q t ω) (hHB hω), Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hq₀_nn : 0 ≤ q₀ := by
        obtain ⟨ω₀, hω₀⟩ : {ω | Q t ω ∈ B}.Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty] at hpos
          exact lt_irrefl 0 hpos
        exact (hconst (Q t ω₀) hω₀) ▸ measureReal_nonneg
      rw [hset, setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq₀_nn,
        Measure.real_def]
    exact hLHS.symm.trans (hpre_eq.trans hRHS)
  have hB_comap : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (t + 1)) ↦ Q i ω) inferInstance] {ω | Q t ω ∈ B} :=
    ⟨(fun w : Fin (t + 1) → S ↦ w (Fin.last t)) ⁻¹' B, hB.preimage (measurable_pi_apply _), rfl⟩
  have hA_comap : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (t + 1)) ↦ Q i ω) inferInstance] {ω | Q (t - 1) ω ∈ A} :=
    ⟨(fun w : Fin (t + 1) → S ↦ w ⟨t - 1, by omega⟩) ⁻¹' A,
      hA.preimage (measurable_pi_apply _), by ext ω; simp⟩
  have h1 := hjoint_eq (hA_comap.inter hB_comap) Set.inter_subset_right
  have h2 := hjoint_eq hB_comap Subset.rfl
  rw [show {ω | Q (t - 1) ω ∈ A} ∩ F ∩ {ω | Q t ω ∈ B} =
      ({ω | Q (t - 1) ω ∈ A} ∩ {ω | Q t ω ∈ B}) ∩ F by ext ω; simp [and_assoc, and_comm],
    h1, Set.inter_comm F {ω | Q t ω ∈ B}, h2]
  field_simp [hpos.ne']

/-- **Singleton-conditioned past-future independence (`lemma-mc-indep`, `main.tex:1071-1077`)**:
when `B = {x₀}` is a singleton with `0 < P.real {ω | Q t ω = x₀}`, the future transition
probability on `B` is automatically constant (`q(x₀)`), so past and future are conditionally
independent given `{Q_t = x₀}`. -/
theorem lemma_mc_indep_singleton {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [MeasurableSingletonClass S]
    {ν : Measure S} [IsFiniteMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℕ → Ω → S}
    (hQ : HasLaw (fun ω n ↦ Q n ω) (markovChainLaw ν κ) P) (hQm : ∀ n, Measurable (Q n))
    {t : ℕ} (ht : 1 ≤ t) (m : ℕ) {A C : Set S} (hA : MeasurableSet A) (hC : MeasurableSet C)
    (x₀ : S) (hpos : 0 < P.real {ω | Q t ω = x₀}) :
    let F : Set Ω := {ω | ∀ i ∈ Finset.Icc 1 m, Q (t + i) ω ∈ C}
    P.real ({ω | Q (t - 1) ω ∈ A} ∩ F ∩ {ω | Q t ω = x₀}) / P.real {ω | Q t ω = x₀} =
      (P.real (F ∩ {ω | Q t ω = x₀}) / P.real {ω | Q t ω = x₀}) *
        (P.real ({ω | Q (t - 1) ω ∈ A} ∩ {ω | Q t ω = x₀}) / P.real {ω | Q t ω = x₀}) := by
  simpa only [Set.mem_singleton_iff] using lemma_mc_indep_const_future hQ hQm ht m hA
    (measurableSet_singleton x₀) hC
    ((markovChainLaw (Measure.dirac x₀) κ).real {y : ℕ → S | ∀ i ∈ Finset.Icc 1 m, y i ∈ C})
    (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx])
    (by simpa [Set.mem_singleton_iff] using hpos)

end ConditionalIndependence

section DecompositionEvents

variable {K : ℕ} [NeZero K] {Ω : Type*}

/-- Event `ℰ_1(T)` (`defn-Eone`, `main.tex:943`) at `t₀ = T / (2 * K)`. -/
def eventE1 (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ γ₂ lam : ℝ) : Set Ω :=
  {ω | (∀ a : Fin K, a ≠ 0 →
      pseudoUCB tape act a γ₂ (T / (2 * K)) ω < lam) ∧
    ∀ t ∈ Finset.Icc (T / (2 * K) + 1) T,
      lam < pseudoUCB tape act 0 γ₁ t ω}

theorem eventE1_def (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ γ₂ lam : ℝ) :
    eventE1 tape act T γ₁ γ₂ lam =
      {ω | (∀ a : Fin K, a ≠ 0 →
          pseudoUCB tape act a γ₂ (T / (2 * K)) ω < lam) ∧
        ∀ t ∈ Finset.Icc (T / (2 * K) + 1) T,
          lam < pseudoUCB tape act 0 γ₁ t ω} := by rfl

theorem eventE1_iff (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ γ₂ lam : ℝ) (ω : Ω) :
    ω ∈ eventE1 tape act T γ₁ γ₂ lam ↔
      (∀ a : Fin K, a ≠ 0 →
        pseudoUCB tape act a γ₂ (T / (2 * K)) ω < lam) ∧
      ∀ t ∈ Finset.Icc (T / (2 * K) + 1) T,
        lam < pseudoUCB tape act 0 γ₁ t ω := by
  rfl

/-- Event underlying `D_{1,T}` (`defn-delta`, `main.tex:973-979`). -/
def eventD1 (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ γ₂ lam : ℝ) : Set Ω :=
  {ω | (∀ a : Fin K, a ≠ 0 →
      pseudoUCB tape act a γ₂ (T / (2 * K)) ω < lam) ∧
    lam < pseudoUCB tape act 0 γ₁ (T / (2 * K)) ω ∧
    lam < pseudoUCB tape act 0 γ₁ (T / (2 * K) + 1) ω}

/-- Probability `D_{1,T}` (`defn-delta`, `main.tex:973-979`). -/
noncomputable def probD1 [MeasurableSpace Ω] (P : Measure Ω)
    (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ γ₂ lam : ℝ) : ℝ :=
  P.real (eventD1 tape act T γ₁ γ₂ lam)

/-- Probability `D_{2,T}` (`defn-delta`, `main.tex:981-985`). -/
noncomputable def probD2 [MeasurableSpace Ω] (P : Measure Ω)
    (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ lam : ℝ) : ℝ :=
  P.real {ω | lam < pseudoUCB tape act 0 γ₁ (T / (2 * K) + 1) ω}

/-- Probability `D_{3,T}` (`defn-delta`, `main.tex:987-991`). -/
noncomputable def probD3 [MeasurableSpace Ω] (P : Measure Ω)
    (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ lam : ℝ) : ℝ :=
  P.real {ω | ∀ t ∈ Finset.Icc (T / (2 * K) + 1) T,
    lam < pseudoUCB tape act 0 γ₁ t ω}

theorem eventD1_def (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ γ₂ lam : ℝ) :
    eventD1 tape act T γ₁ γ₂ lam =
      {ω | (∀ a : Fin K, a ≠ 0 →
        pseudoUCB tape act a γ₂ (T / (2 * K)) ω < lam) ∧
      lam < pseudoUCB tape act 0 γ₁ (T / (2 * K)) ω ∧
      lam < pseudoUCB tape act 0 γ₁ (T / (2 * K) + 1) ω} := by rfl

theorem probD1_def [MeasurableSpace Ω] (P : Measure Ω)
    (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ γ₂ lam : ℝ) :
    probD1 P tape act T γ₁ γ₂ lam =
      P.real (eventD1 tape act T γ₁ γ₂ lam) := by rfl

theorem probD2_def [MeasurableSpace Ω] (P : Measure Ω)
    (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ lam : ℝ) :
    probD2 P tape act T γ₁ lam =
      P.real {ω | lam < pseudoUCB tape act 0 γ₁ (T / (2 * K) + 1) ω} := by rfl

theorem probD3_def [MeasurableSpace Ω] (P : Measure Ω)
    (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (γ₁ lam : ℝ) :
    probD3 P tape act T γ₁ lam =
      P.real {ω | ∀ t ∈ Finset.Icc (T / (2 * K) + 1) T,
        lam < pseudoUCB tape act 0 γ₁ t ω} := by rfl

/-- **Repaired Markov decomposition (`lemma-MC-decom`, `main.tex:964-993, 1027-1128`)**: if
`Q : ℕ → Ω → S` is a Markov chain and measurable sets `BSet, CSet : Set S` cut out
`{ω | (∀ a ≠ 0, pseudoUCB tape act a γ₂ t₀ ω < lam) ∧ lam < pseudoUCB tape act 0 γ₁ t₀ ω}` and
`{ω | lam < pseudoUCB tape act 0 γ₁ t ω}`, and the future hit probability on `CSet` over
`1, ..., T - (t₀ + 1)` is constant on `CSet`, then
`P(ℰ_1(T) ∩ {λ < V_{0,γ₁}(t₀)}) = (D_{1,T} / D_{2,T}) * D_{3,T}` whenever `t₀ + 1 ≤ T` and
`0 < D_{2,T}`. -/
theorem lemma_MC_decom_of_const_future {S : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} [IsFiniteMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℕ → Ω → S}
    (hQ : HasLaw (fun ω n ↦ Q n ω) (markovChainLaw ν κ) P) (hQm : ∀ n, Measurable (Q n))
    (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    {T : ℕ} (htT : T / (2 * K) + 1 ≤ T) (γ₁ γ₂ lam : ℝ)
    (BSet CSet : Set S) (hBSet : MeasurableSet BSet) (hCSet : MeasurableSet CSet)
    (hB_eq : ∀ ω, Q (T / (2 * K)) ω ∈ BSet ↔
      (∀ a : Fin K, a ≠ 0 → pseudoUCB tape act a γ₂ (T / (2 * K)) ω < lam) ∧
      lam < pseudoUCB tape act 0 γ₁ (T / (2 * K)) ω)
    (hC_eq : ∀ t ω, Q t ω ∈ CSet ↔ lam < pseudoUCB tape act 0 γ₁ t ω)
    (q₀ : ℝ)
    (hconst : ∀ x ∈ CSet,
      (markovChainLaw (Measure.dirac x) κ).real
        {y : ℕ → S | ∀ i ∈ Finset.Icc 1 (T - (T / (2 * K) + 1)), y i ∈ CSet} = q₀)
    (hD2_pos : 0 < probD2 P tape act T γ₁ lam) :
    P.real (eventE1 tape act T γ₁ γ₂ lam ∩ {ω | lam < pseudoUCB tape act 0 γ₁ (T / (2 * K)) ω}) =
      (probD1 P tape act T γ₁ γ₂ lam / probD2 P tape act T γ₁ lam) *
        probD3 P tape act T γ₁ lam := by
  let t₀ := T / (2 * K); let t₁ := t₀ + 1; let m := T - t₁
  have hC_t₁ : {ω | Q t₁ ω ∈ CSet} = {ω | lam < pseudoUCB tape act 0 γ₁ t₁ ω} :=
    Set.ext fun ω ↦ hC_eq t₁ ω
  have hF_eq : {ω | ∀ i ∈ Finset.Icc 1 m, Q (t₁ + i) ω ∈ CSet} ∩ {ω | Q t₁ ω ∈ CSet} =
      {ω | ∀ t ∈ Finset.Icc t₁ T, lam < pseudoUCB tape act 0 γ₁ t ω} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc, hC_eq]
    refine ⟨fun ⟨hfut, hnow⟩ t ⟨ht_lo, ht_hi⟩ ↦ ?_,
      fun hall ↦ ⟨fun i hi ↦ hall (t₁ + i) ⟨by omega, by omega⟩, hall t₁ ⟨le_rfl, htT⟩⟩⟩
    rcases eq_or_lt_of_le ht_lo with rfl | hlt
    · exact hnow
    · have h := hfut (t - t₁) ⟨by omega, by omega⟩
      rwa [show t₁ + (t - t₁) = t by omega] at h
  have hE1_eq : eventE1 tape act T γ₁ γ₂ lam ∩ {ω | lam < pseudoUCB tape act 0 γ₁ t₀ ω} =
      {ω | Q (t₁ - 1) ω ∈ BSet} ∩
        {ω | ∀ i ∈ Finset.Icc 1 m, Q (t₁ + i) ω ∈ CSet} ∩ {ω | Q t₁ ω ∈ CSet} := by
    ext ω; simp only [eventE1_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc]
    rw [show t₁ - 1 = t₀ from rfl, hB_eq]
    refine ⟨fun ⟨⟨hpre_a, hfut⟩, hpre_0⟩ ↦
      ⟨⟨⟨hpre_a, hpre_0⟩, fun i hi ↦ (hC_eq _ ω).mpr (hfut (t₁ + i) ⟨by omega, by omega⟩)⟩,
        (hC_eq t₁ ω).mpr (hfut t₁ ⟨le_rfl, htT⟩)⟩,
      fun ⟨⟨⟨hpre_a, hpre_0⟩, hfut⟩, hnow⟩ ↦ ⟨⟨hpre_a, fun t ⟨ht_lo, ht_hi⟩ ↦ ?_⟩, hpre_0⟩⟩
    rcases eq_or_lt_of_le ht_lo with rfl | hlt
    · exact (hC_eq t₁ ω).mp hnow
    · have h := (hC_eq (t₁ + (t - t₁)) ω).mp (hfut (t - t₁) ⟨by omega, by omega⟩)
      rwa [show t₁ + (t - t₁) = t by omega] at h
  have hD1_eq : eventD1 tape act T γ₁ γ₂ lam =
      {ω | Q (t₁ - 1) ω ∈ BSet} ∩ {ω | Q t₁ ω ∈ CSet} := by
    ext ω; simp only [eventD1_def, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [show t₁ - 1 = t₀ from rfl, hB_eq, hC_eq t₁ ω]; tauto
  have hD2_pos' : 0 < P.real {ω | Q t₁ ω ∈ CSet} := by
    simpa [probD2_def, t₁, t₀, hC_t₁] using hD2_pos
  have hind := lemma_mc_indep_const_future hQ hQm (Nat.succ_le_succ (Nat.zero_le t₀)) m
    hBSet hCSet hCSet q₀ hconst hD2_pos'
  rw [probD1_def, probD2_def, probD3_def, hE1_eq, hD1_eq, ← hC_t₁, ← hF_eq]
  have hD2_ne : P.real {ω | Q t₁ ω ∈ CSet} ≠ 0 := hD2_pos'.ne'
  calc P.real ({ω | Q (t₁ - 1) ω ∈ BSet} ∩
        {ω | ∀ i ∈ Finset.Icc 1 m, Q (t₁ + i) ω ∈ CSet} ∩ {ω | Q t₁ ω ∈ CSet})
      = (P.real ({ω | Q (t₁ - 1) ω ∈ BSet} ∩
          {ω | ∀ i ∈ Finset.Icc 1 m, Q (t₁ + i) ω ∈ CSet} ∩ {ω | Q t₁ ω ∈ CSet}) /
          P.real {ω | Q t₁ ω ∈ CSet}) * P.real {ω | Q t₁ ω ∈ CSet} := by field_simp [hD2_ne]
    _ = ((P.real ({ω | ∀ i ∈ Finset.Icc 1 m, Q (t₁ + i) ω ∈ CSet} ∩ {ω | Q t₁ ω ∈ CSet}) /
          P.real {ω | Q t₁ ω ∈ CSet}) *
          (P.real ({ω | Q (t₁ - 1) ω ∈ BSet} ∩ {ω | Q t₁ ω ∈ CSet}) /
            P.real {ω | Q t₁ ω ∈ CSet})) * P.real {ω | Q t₁ ω ∈ CSet} := by rw [hind]
    _ = (P.real ({ω | Q (t₁ - 1) ω ∈ BSet} ∩ {ω | Q t₁ ω ∈ CSet}) /
          P.real {ω | Q t₁ ω ∈ CSet}) *
        P.real ({ω | ∀ i ∈ Finset.Icc 1 m, Q (t₁ + i) ω ∈ CSet} ∩ {ω | Q t₁ ω ∈ CSet}) := by
        field_simp [hD2_ne]

end DecompositionEvents

end Papers.arxiv_2511_18750
