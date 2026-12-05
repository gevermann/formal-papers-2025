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

public import Papers.arxiv_2511_18750.InstabilityCore
public import Papers.arxiv_2511_18750.OptimismRule
public import Papers.arxiv_2511_18750.MarkovDecomposition
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Instability Theorems for Optimism-Based Bandit Algorithms

This module formalizes the main instability theorems for symmetric optimism-based multi-armed
bandit policies from Sections 4–5 and Appendix C of `arXiv:2511.18750v1` (`main.tex`), building
on the restricted tail-sandwich predicate (`HasTailSandwichOn`) and sub-Gaussian lock-in core in
`InstabilityCore.lean` (with sharpness counterexamples in `InstabilitySharpness.lean`):

* `lemma_Deltas`: asymptotic positivity of `probD1`, `probD2`, and `probD3` (`lemma-Deltas`,
  generalized to arbitrary `γ₁₀, γ₂₀ : ℝ`, positive variance `0 < √(variance id ν)`, and
  without unused `(A3)` hypotheses).
* `thm_instability_of_tailEvent_envelope`: master two-envelope instability theorem avoiding the
  unqualified Markov factorization (`lemma-MC-decom`) via disjoint-block independence of `Fut_T`
  and `Past_T` on `tailEvent`.
* `thm_Instability`, `thm_Instability_on_interval`, `thm_anytime_instability`: main instability
  theorems for horizon-dependent rules under sub-horizon stability, domain-restricted KL rules,
  and unconditional anytime rules under an upper-envelope policy.

## Main declarations

* `Papers.«arxiv-2511.18750».lemma_Deltas`
* `Papers.«arxiv-2511.18750».thm_instability_of_tailEvent_envelope`,
  `Papers.«arxiv-2511.18750».thm_Instability`,
  `Papers.«arxiv-2511.18750».thm_Instability_on_interval`,
  `Papers.«arxiv-2511.18750».thm_anytime_instability`

## Source correspondence

* `lemma-Deltas` (`main.tex:997-1002, 1130-1325`): `lemma_Deltas`
* `thm:Instability` (`main.tex:592-595, 843-1004`), `cor:instab-Table-2` (`main.tex:643-646`),
  Anytime two-envelope argument (`main.tex:1835-1943`): `thm_instability_of_tailEvent_envelope`,
  `thm_Instability`, `thm_Instability_on_interval`, `thm_anytime_instability`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750


/-- **Lower bound on decomposition probabilities (`lemma-Deltas`, `main.tex:997-1002,
1130-1325`)**: for any `K ≥ 2`, `1`-sub-Gaussian i.i.d. reward tapes with positive variance
`0 < √(variance id ν)` and mean `μ`, any optimism action rule satisfying `P(ℰ_Tᶜ) → 0`, and
arbitrary pseudo-UCB bonus constants `γ₁₀, γ₂₀ : ℝ`, there exist `c, κ₁, κ₂, κ₃ > 0` such that
`κᵢ < liminf_{T → ∞} D_{i,T}` for `i ∈ {1, 2, 3}` with threshold `lam T = μ - c / √T`. -/
theorem lemma_Deltas {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν)
    (hσ_pos : 0 < √(variance id ν))
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    {tape : Fin K → ℕ → Ω → ℝ} (tie : ℕ → Ω → TiePriority K)
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htail : Tendsto (fun T ↦ P.real (tailEvent K T
      (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω))ᶜ)
      atTop (𝓝 0))
    (γ₁₀ γ₂₀ : ℝ) :
    ∃ c > 0, ∃ κ₁ > 0, ∃ κ₂ > 0, ∃ κ₃ > 0,
      let lam : ℕ → ℝ := fun T ↦ μ - c / √(T : ℝ)
      κ₁ < Filter.liminf (fun T ↦ probD1 P tape (runOptimismAct ucb T tape tie) T γ₁₀ γ₂₀ (lam T))
        Filter.atTop ∧
      κ₂ < Filter.liminf (fun T ↦ probD2 P tape (runOptimismAct ucb T tape tie) T γ₁₀ (lam T))
        Filter.atTop ∧
      κ₃ < Filter.liminf (fun T ↦ probD3 P tape (runOptimismAct ucb T tape tie) T γ₁₀ (lam T))
        Filter.atTop := by
  let γ₁' : ℝ := min 0 γ₁₀
  let M₂ : ℝ := max 0 (2 * (K : ℝ) * γ₂₀)
  obtain ⟨c, hc_pos, κ, hκ_pos, hcore⟩ := exists_const_eventually_le_prob_lockIn_core hK hsubG
    hσ_pos htape_law htape_indep (γ₁' := γ₁') (M₂ := M₂)
  let lam : ℕ → ℝ := fun T ↦ μ - c / √(T : ℝ)
  refine ⟨c, hc_pos, κ / 4, by positivity, κ / 4, by positivity, κ / 4, by positivity, ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hev_lb : ∀ᶠ T : ℕ in atTop,
      κ / 2 ≤ P.real (eventD1 tape (runOptimismAct ucb T tape tie) T γ₁₀ γ₂₀ (lam T)) ∧
      κ / 2 ≤ P.real {ω | lam T < pseudoUCB tape (runOptimismAct ucb T tape tie) 0 γ₁₀
        (T / (2 * K) + 1) ω} ∧
      κ / 2 ≤ P.real {ω | ∀ t ∈ Finset.Icc (T / (2 * K) + 1) T,
        lam T < pseudoUCB tape (runOptimismAct ucb T tape tie) 0 γ₁₀ t ω} := by
    filter_upwards [hcore, htail.eventually (eventually_lt_nhds (half_pos hκ_pos)),
      eventually_ge_atTop (4 * K ^ 2)] with T hcoreT htailT hT_ge
    let act := runOptimismAct ucb T tape tie
    have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_ge
    let m₁ : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
    let m₂ : ℕ := ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊
    let CoreT : Set Ω := {ω |
      (∀ k ∈ Finset.Icc m₁ T, lam T < tapeMean tape 0 k ω + γ₁' / √(k : ℝ)) ∧
      ∀ a : Fin K, a ≠ 0 → ∀ k ∈ Finset.Icc m₁ m₂,
        tapeMean tape a k ω + M₂ / √(T : ℝ) < lam T}
    let TailT : Set Ω := tailEvent K T
      (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω)
    have hinter_lb : κ / 2 ≤ P.real (CoreT ∩ TailT) := by
      have hsub_u : CoreT ⊆ (CoreT ∩ TailT) ∪ TailTᶜ := fun ω hω ↦ by
        by_cases ht : ω ∈ TailT
        · exact Or.inl ⟨hω, ht⟩
        · exact Or.inr ht
      have h1 := (measureReal_mono (μ := P) hsub_u).trans (measureReal_union_le _ _)
      linarith
    have ht₀_ge : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (T / (2 * K) : ℕ) := by
      have hlt : (T : ℝ) < (((T / (2 * K) : ℕ) : ℝ) + 1) * (2 * (K : ℝ)) := by
        exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ T (by positivity : 0 < 2 * K))
      have hT_r : 4 * (K : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT_ge
      have h4K : 4 * (K : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
        nlinarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have ht₀1_le_T : T / (2 * K) + 1 ≤ T := by
      have hdiv : T / (2 * K) ≤ T / 4 := Nat.div_le_div_left (by omega) (by omega)
      have h16 : 16 ≤ 4 * K ^ 2 := by nlinarith
      omega
    have hfut_all : ∀ ω ∈ CoreT ∩ TailT, ∀ t ∈ Finset.Icc (T / (2 * K)) T,
        lam T < pseudoUCB tape act 0 γ₁₀ t ω := by
      intro ω ⟨hcoreω, htailω⟩ t ht
      have ht_mem := Finset.mem_Icc.mp ht
      have hpc_ge : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (pullCount act 0 t ω : ℝ) :=
        ((tailEvent_iff K T _ ω).mp htailω 0).1.trans
          (Nat.cast_le.mpr (pullCount_mono act 0 ht_mem.1 ω))
      have hpc_ge_m₁ : m₁ ≤ pullCount act 0 t ω := by
        refine max_le ?_ (Nat.ceil_le.mpr hpc_ge)
        have hT4K : (1 : ℝ) ≤ (T : ℝ) / (4 * (K : ℝ) ^ 2) := by
          rw [one_le_div (by positivity)]; exact_mod_cast hT_ge
        exact_mod_cast hT4K.trans hpc_ge
      have hpc_le_t : pullCount act 0 t ω ≤ t := pullCount_le act 0 t ω
      have hcore0 := hcoreω.1 (pullCount act 0 t ω)
        (Finset.mem_Icc.mpr ⟨hpc_ge_m₁, hpc_le_t.trans ht_mem.2⟩)
      have hbon_le : γ₁' / √(pullCount act 0 t ω : ℝ) ≤ γ₁₀ / √(t : ℝ) := by
        have hpc_pos : (0 : ℝ) < (pullCount act 0 t ω : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le (le_max_left 1 _) hpc_ge_m₁)
        dsimp only [γ₁']
        rcases le_or_gt 0 γ₁₀ with hγ | hγ
        · rw [min_eq_left hγ, zero_div]; exact div_nonneg hγ (Real.sqrt_nonneg _)
        · rw [min_eq_right hγ.le]
          have hinv : (√(t : ℝ))⁻¹ ≤ (√(pullCount act 0 t ω : ℝ))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hpc_pos)
              (Real.sqrt_le_sqrt (Nat.cast_le.mpr hpc_le_t))
          simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hinv hγ.le
      rw [pseudoUCB_def, empMean_def]; linarith
    have hother_all : ∀ ω ∈ CoreT ∩ TailT, ∀ a : Fin K, a ≠ 0 →
        pseudoUCB tape act a γ₂₀ (T / (2 * K)) ω < lam T := by
      intro ω ⟨hcoreω, htailω⟩ a ha
      have ha_tail := (tailEvent_iff K T _ ω).mp htailω a
      have hpc_ge_m₁ : m₁ ≤ pullCount act a (T / (2 * K)) ω := by
        refine max_le ?_ (Nat.ceil_le.mpr ha_tail.1)
        have hT4K : (1 : ℝ) ≤ (T : ℝ) / (4 * (K : ℝ) ^ 2) := by
          rw [one_le_div (by positivity)]; exact_mod_cast hT_ge
        exact_mod_cast hT4K.trans ha_tail.1
      have hcorea := hcoreω.2 a ha (pullCount act a (T / (2 * K)) ω)
        (Finset.mem_Icc.mpr ⟨hpc_ge_m₁, Nat.le_floor ha_tail.2⟩)
      have hbon_le := bonus_div_sqrt_le_of_ge hT_pos (β := γ₂₀) ht₀_ge
      rw [pseudoUCB_def, empMean_def]; linarith
    have hD1_sub : CoreT ∩ TailT ⊆ eventD1 tape act T γ₁₀ γ₂₀ (lam T) := fun ω hω ↦ by
      rw [eventD1_def]
      exact ⟨hother_all ω hω,
        hfut_all ω hω (T / (2 * K)) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self _ _⟩),
        hfut_all ω hω (T / (2 * K) + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ _, ht₀1_le_T⟩)⟩
    have hD2_sub : CoreT ∩ TailT ⊆
        {ω | lam T < pseudoUCB tape act 0 γ₁₀ (T / (2 * K) + 1) ω} := fun ω hω ↦
      hfut_all ω hω (T / (2 * K) + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ _, ht₀1_le_T⟩)
    have hD3_sub : CoreT ∩ TailT ⊆
        {ω | ∀ t ∈ Finset.Icc (T / (2 * K) + 1) T, lam T < pseudoUCB tape act 0 γ₁₀ t ω} :=
      fun ω hω t ht ↦ hfut_all ω hω t (Finset.mem_Icc.mpr
        ⟨Nat.le_of_succ_le (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩)
    exact ⟨hinter_lb.trans (measureReal_mono hD1_sub),
      hinter_lb.trans (measureReal_mono hD2_sub),
      hinter_lb.trans (measureReal_mono hD3_sub)⟩
  have hcobdd : ∀ (f : ℕ → ℝ), (∀ T, f T ≤ 1) →
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f := fun f hf ↦ by
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
      ⟨1, Filter.eventually_map.mpr (Eventually.of_forall hf)⟩
    exact hbdd.isCobounded_ge
  simp_rw [probD1_def, probD2_def, probD3_def]
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith : κ / 4 < κ / 2)
      (Filter.le_liminf_of_le (hcobdd _ fun _ ↦ measureReal_le_one) (hev_lb.mono fun _ h ↦ h.1))
  · exact lt_of_lt_of_le (by linarith : κ / 4 < κ / 2)
      (Filter.le_liminf_of_le (hcobdd _ fun _ ↦ measureReal_le_one) (hev_lb.mono fun _ h ↦ h.2.1))
  · exact lt_of_lt_of_le (by linarith : κ / 4 < κ / 2)
      (Filter.le_liminf_of_le (hcobdd _ fun _ ↦ measureReal_le_one) (hev_lb.mono fun _ h ↦ h.2.2))

section MainInstabilityTheorems

private theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_subhorizon_ratio_of_isStableBandit {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ}
    (hmeas : IsMeasurableUCB ucb) (hsym : IsSymmetricUCB ucb)
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s)) {ν : Measure ℝ}
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a (T / (2 * K)) ω)) :
    ∀ a : Fin K, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(pullCount (runOptimismAct ucb T tape tie) a
        (T / (2 * K)) ω : ℝ) / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1|})
        atTop (𝓝 0) := by
  let nPull : ℕ → Fin K → Ω → ℕ :=
    fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a (T / (2 * K)) ω
  have hsum : ∀ T ω, ∑ a : Fin K, nPull T a ω = T / (2 * K) :=
    fun T ω ↦ sum_pullCount (runOptimismAct ucb T tape tie) (T / (2 * K)) ω
  have hident : ∀ T (a : Fin K), IdentDistrib (nPull T a) (nPull T 0) P P :=
    fun T a ↦ identDistrib_pullCount_runOptimismAct hmeas hsym htie htape_law htie_law
      htape_indep htie_indep hjoint_indep T (T / (2 * K)) a
  rcases (isStableBandit_iff _ _).mp hsub with ⟨nStar, hnStar, hconv⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have h0 : ∀ a : Fin K, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|}) atTop (𝓝 0) := by
    intro a ε hε
    have heq : ∀ T, P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|} =
        P.real {ω | ε ≤ |(nPull T 0 ω : ℝ) / nStar 0 T - 1|} := fun T ↦ by
      let S : Set ℕ := {n : ℕ | ε ≤ |(n : ℝ) / nStar 0 T - 1|}
      have hmap : P.map (nPull T a) S = P.map (nPull T 0) S := by rw [(hident T a).map_eq]
      rw [Measure.map_apply_of_aemeasurable (hident T a).aemeasurable_fst trivial,
        Measure.map_apply_of_aemeasurable (hident T a).aemeasurable_snd trivial] at hmap
      exact congrArg ENNReal.toReal hmap
    simp_rw [heq]
    exact hconv 0 ε hε
  have hT_lim : Tendsto (fun T : ℕ ↦ ((T / (2 * K) : ℕ) : ℝ) / nStar 0 T) atTop (𝓝 (K : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ a : Fin K,
        P.real {ω | δ / (K : ℝ) ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|}) atTop (𝓝 0) :=
      tendsto_sum_zero Finset.univ fun a _ ↦ h0 a (δ / (K : ℝ)) (div_pos hδ hK_pos)
    obtain ⟨N₁, hN₁⟩ :=
      (hsum_lim.eventually (eventually_lt_nhds zero_lt_one)).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := ((hnStar 0).eventually (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun T hT ↦ ?_⟩
    let E : Fin K → Set Ω := fun a ↦ {ω | δ / (K : ℝ) ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|}
    have hlt1 : P.real (⋃ a : Fin K, E a) < 1 :=
      (measureReal_iUnion_fintype_le E).trans_lt (hN₁ T (le_trans (le_max_left _ _) hT))
    have hne : (⋃ a : Fin K, E a)ᶜ.Nonempty := by
      by_contra hbot
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hbot
      rw [hbot, probReal_univ] at hlt1
      exact lt_irrefl 1 hlt1
    rcases hne with ⟨ω, hω⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, E, Set.mem_ofPred_eq, not_le] at hω
    have hsum_cast : ∑ a : Fin K, (nPull T a ω : ℝ) = ((T / (2 * K) : ℕ) : ℝ) := by
      exact_mod_cast hsum T ω
    have hdiff : ((T / (2 * K) : ℕ) : ℝ) / nStar 0 T - (K : ℝ) =
        ∑ a : Fin K, ((nPull T a ω : ℝ) / nStar 0 T - 1) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_cast, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Real.dist_eq, hdiff]
    calc |∑ a : Fin K, ((nPull T a ω : ℝ) / nStar 0 T - 1)|
        ≤ ∑ a : Fin K, |(nPull T a ω : ℝ) / nStar 0 T - 1| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _a : Fin K, δ / (K : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hω a
      _ = δ := by simp [mul_div_cancel₀ δ hK_pos.ne']
  have hr_lim :
      Tendsto (fun T : ℕ ↦ nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun T : ℕ ↦ (((T / (2 * K) : ℕ) : ℝ) / nStar 0 T) / (K : ℝ))
        atTop (𝓝 1) := by
      simpa [hK_pos.ne'] using hT_lim.div_const (K : ℝ)
    have hinv' :
        Tendsto (fun T : ℕ ↦ ((((T / (2 * K) : ℕ) : ℝ) / nStar 0 T) / (K : ℝ))⁻¹)
          atTop (𝓝 1) := by
      simpa using hinv.inv₀ one_ne_zero
    refine hinv'.congr' ?_
    filter_upwards [(hnStar 0).eventually (eventually_gt_atTop 0),
      eventually_ge_atTop (2 * K)] with T hn hT2K
    have hm_pos : (0 : ℝ) < ((T / (2 * K) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos hT2K (Nat.mul_pos (by decide) (NeZero.pos K)))
    field_simp [hn.ne', hm_pos.ne', hK_pos.ne']
  intro a ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h0 a (ε / 4) (by linarith)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(hnStar 0).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (2 * K),
    hr_lim.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
    hr_lim.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < ε / 2))]
    with T hn hT2K hr2 hrε
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hm_pos : (0 : ℝ) < ((T / (2 * K) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.div_pos hT2K (Nat.mul_pos (by decide) (NeZero.pos K)))
  have hid : (nPull T a ω : ℝ) / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1 =
      (nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ))) * ((nPull T a ω : ℝ) / nStar 0 T - 1) +
      (nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1) := by
    field_simp [hn.ne', hm_pos.ne', hK_pos.ne']; ring
  have hr_nonneg : 0 ≤ nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) := by positivity
  rw [Real.dist_eq] at hrε
  have hbound : |(nPull T a ω : ℝ) / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1| < ε := by
    rw [hid]
    calc |(nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ))) * ((nPull T a ω : ℝ) / nStar 0 T - 1)
          + (nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1)|
        ≤ |(nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ))) *
            ((nPull T a ω : ℝ) / nStar 0 T - 1)| +
          |nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1| := abs_add_le _ _
      _ = (nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ))) *
            |(nPull T a ω : ℝ) / nStar 0 T - 1| +
          |nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1| := by
          rw [abs_mul, abs_of_nonneg hr_nonneg]
      _ < 2 * (ε / 4) + ε / 2 := by
          have hmul : (nStar 0 T / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ))) *
              |(nPull T a ω : ℝ) / nStar 0 T - 1| ≤ 2 * (ε / 4) :=
            mul_le_mul hr2.le hlt.le (abs_nonneg _) (by positivity)
          linarith
      _ = ε := by ring
  exact absurd hω (not_le.mpr hbound)

/-- **Master two-envelope instability theorem (`thm:Instability` and Anytime two-envelope
extension, `main.tex:592-595, 843-1004, 1835-1943`)**: for `K ≥ 2` arms, `1`-sub-Gaussian i.i.d.
rewards with `0 < √(variance id ν)`, symmetric measurable `ucb`, upper envelope `ucbUpper`
satisfying `(A2)`, domain-restricted `(A3)` (`HasTailSandwichOn I`) for both `ucb` and `ucbUpper`,
and `P(ℰ_Tᶜ) → 0`, `ucb` cannot be stable (`¬ IsStableBandit`). -/
theorem thm_instability_of_tailEvent_envelope {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (ucb ucbUpper : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (hmeas : IsMeasurableUCB ucb) (hsym : IsSymmetricUCB ucb)
    (hanti : IsNonPulledAntitone ucbUpper)
    {I : Set ℝ} {η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    {β₁ β₂ : ℝ} {T₀ : ℕ} (hsw : HasTailSandwichOn I ucb β₁ β₂ T₀)
    {β₁' β₂' : ℝ} {T₀' : ℕ} (hswUpper : HasTailSandwichOn I ucbUpper β₁' β₂' T₀')
    {T₀'' : ℕ}
    (henv : ∀ T ≥ T₀'', ∀ (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ),
      (∀ b : Fin K, m b ∈ I) →
      (∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n b : ℝ)) →
      T / (2 * K) ≤ ∑ b : Fin K, n b → ∑ b : Fin K, n b ≤ T →
      ucb T a m n ≤ ucbUpper T a m n)
    (htail : Tendsto (fun T ↦ P.real (tailEvent K T
      (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω))ᶜ)
      atTop (𝓝 0)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω) := by
  intro hstab
  have hstab0 := lemma_stab_seq_runOptimismAct hmeas hsym htie htape_law htie_law htape_indep
    htie_indep hjoint_indep hstab 0 (1 / 2) (by norm_num)
  let γ₁' : ℝ := min 0 β₁
  let M₂ : ℝ := max 0 (2 * (K : ℝ) * β₂')
  obtain ⟨c, _, κ, hκ_pos, hcore⟩ := exists_const_eventually_le_prob_lockIn_core hK hsubG
    hσ_pos htape_law htape_indep (γ₁' := γ₁') (M₂ := M₂)
  have hgood_lim : Tendsto (fun T : ℕ ↦ ∑ b : Fin K, P.real {ω |
      ∃ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊) T, ¬ tapeMean tape b k ω ∈ I})
      atTop (𝓝 0) :=
    tendsto_sum_zero Finset.univ fun b _ ↦
      tendsto_prob_exists_tapeMean_notMem hsubG htape_law htape_indep hη hI b
  have hκ3 : (0 : ℝ) < κ / 3 := by positivity
  suffices h_ev : ∀ᶠ T : ℕ in atTop, False from h_ev.exists.choose_spec
  filter_upwards [hcore, htail.eventually (eventually_lt_nhds hκ3),
    hgood_lim.eventually (eventually_lt_nhds hκ3),
    hstab0.eventually (eventually_lt_nhds hκ3),
    eventually_ge_atTop (max T₀ (max T₀' (max T₀'' (4 * K ^ 2))))]
    with T hcoreT htailT hgoodT hstabT hT_ge
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hT_ge
  have hT₀' : T₀' ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge
  have hT₀'' : T₀'' ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  have hT_4K : 4 * K ^ 2 ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_4K
  let act := runOptimismAct ucb T tape tie
  let t₀ : ℕ := T / (2 * K)
  let m₁ : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
  let m₂ : ℕ := ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊
  let lam : ℝ := μ - c / √(T : ℝ)
  let CoreT : Set Ω := {ω |
    (∀ k ∈ Finset.Icc m₁ T, lam < tapeMean tape 0 k ω + γ₁' / √(k : ℝ)) ∧
    ∀ a : Fin K, a ≠ 0 → ∀ k ∈ Finset.Icc m₁ m₂,
      tapeMean tape a k ω + M₂ / √(T : ℝ) < lam}
  let TailT : Set Ω := tailEvent K T
    (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω)
  let GoodT : Set Ω :=
    {ω | ∀ b : Fin K, ∀ k ∈ Finset.Icc m₁ T, tapeMean tape b k ω ∈ I}
  have hgood_compl : P.real GoodTᶜ < κ / 3 := by
    have hsub_u : GoodTᶜ ⊆ ⋃ b : Fin K,
        {ω | ∃ k ∈ Finset.Icc m₁ T, ¬ tapeMean tape b k ω ∈ I} := by
      intro ω hω
      simp only [Set.mem_compl_iff, GoodT, Set.mem_ofPred_eq, not_forall] at hω
      rcases hω with ⟨b, k, hk, hnot⟩
      exact Set.mem_iUnion.mpr ⟨b, k, hk, hnot⟩
    exact ((measureReal_mono hsub_u).trans (measureReal_iUnion_fintype_le _)).trans_lt hgoodT
  have hinter_gt : κ / 3 < P.real (CoreT ∩ TailT ∩ GoodT) := by
    have hsub_u : CoreT ⊆ (CoreT ∩ TailT ∩ GoodT) ∪ (TailTᶜ ∪ GoodTᶜ) := fun ω hω ↦ by
      by_cases ht : ω ∈ TailT <;> by_cases hg : ω ∈ GoodT
      · exact Or.inl ⟨⟨hω, ht⟩, hg⟩
      · exact Or.inr (Or.inr hg)
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inl ht)
    have h1 := (measureReal_mono (μ := P) hsub_u).trans (measureReal_union_le _ _)
    have h2 := measureReal_union_le (μ := P) TailTᶜ GoodTᶜ
    linarith
  have ht₀K : K ≤ t₀ := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have ht₀T : t₀ ≤ T := Nat.div_le_self T (2 * K)
  have hsub_stab : CoreT ∩ TailT ∩ GoodT ⊆
      {ω | (1 / 2 : ℝ) ≤ |(pullCount act 0 T ω : ℝ) / ((T : ℝ) / (K : ℝ)) - 1|} := by
    rintro ω ⟨⟨hcoreω, htailω⟩, hgoodω⟩
    have ht_prop : ∀ t, t₀ ≤ t → t ≤ T → ∀ b : Fin K,
        m₁ ≤ pullCount act b t ω ∧ pullCount act b t ω ≤ T ∧
        (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (pullCount act b t ω : ℝ) ∧
        empMean tape act b t ω ∈ I := by
      intro t ht_lo ht_hi b
      have hlb : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (pullCount act b t ω : ℝ) :=
        ((tailEvent_iff K T _ ω).mp htailω b).1.trans
          (Nat.cast_le.mpr (pullCount_mono act b ht_lo ω))
      have hm₁_le : m₁ ≤ pullCount act b t ω := by
        refine max_le ?_ (Nat.ceil_le.mpr hlb)
        have h1 : (1 : ℝ) ≤ (T : ℝ) / (4 * (K : ℝ) ^ 2) := by
          rw [one_le_div (by positivity)]; exact_mod_cast hT_4K
        exact_mod_cast h1.trans hlb
      have hle_T : pullCount act b t ω ≤ T := (pullCount_le act b t ω).trans ht_hi
      exact ⟨hm₁_le, hle_T, hlb, by
        rw [empMean_def]
        exact hgoodω b (pullCount act b t ω) (Finset.mem_Icc.mpr ⟨hm₁_le, hle_T⟩)⟩
    have hinit : ∀ b : Fin K, b ≠ 0 →
        ucbUpper T b (fun c ↦ empMean tape act c t₀ ω) (fun c ↦ pullCount act c t₀ ω) < lam := by
      intro b hb
      have hb_tail := (tailEvent_iff K T _ ω).mp htailω b
      have hbp := ht_prop t₀ le_rfl ht₀T b
      have hsw_b := ((hasTailSandwichOn_iff _ _ _ _ _).mp hswUpper T hT₀' b
        (fun c ↦ empMean tape act c t₀ ω)
        (fun c ↦ pullCount act c t₀ ω) (fun c ↦ pullCount act c t₀ ω)
        (fun c ↦ (ht_prop t₀ le_rfl ht₀T c).2.2.2)
        (fun c ↦ (tailEvent_iff K T _ ω).mp htailω c)
        (fun _ ↦ le_rfl)
        (by simpa [sum_pullCount] using le_rfl)
        (by simpa [sum_pullCount] using ht₀T)).2
      have hbon := bonus_div_sqrt_le_of_ge hT_pos (β := β₂') hb_tail.1
      have hcore_b := hcoreω.2 b hb (pullCount act b t₀ ω)
        (Finset.mem_Icc.mpr ⟨hbp.1, Nat.le_floor hb_tail.2⟩)
      rw [empMean_def] at hsw_b
      linarith
    have harm0 : ∀ t, t₀ ≤ t → t < T →
        lam < ucb T 0 (fun c ↦ empMean tape act c t ω) (fun c ↦ pullCount act c t ω) := by
      intro t ht_lo ht_lt
      have h0p := ht_prop t ht_lo ht_lt.le 0
      have hsw_0 := ((hasTailSandwichOn_iff _ _ _ _ _).mp hsw T hT₀ 0
        (fun c ↦ empMean tape act c t ω)
        (fun c ↦ pullCount act c t ω) (fun c ↦ pullCount act c t₀ ω)
        (fun c ↦ (ht_prop t ht_lo ht_lt.le c).2.2.2)
        (fun c ↦ (tailEvent_iff K T _ ω).mp htailω c)
        (fun c ↦ pullCount_mono act c ht_lo ω)
        (by simpa [sum_pullCount] using ht_lo)
        (by simpa [sum_pullCount] using ht_lt.le)).1
      have hbon : γ₁' / √(pullCount act 0 t ω : ℝ) ≤ β₁ / √(pullCount act 0 t ω : ℝ) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      have hcore_0 := hcoreω.1 (pullCount act 0 t ω) (Finset.mem_Icc.mpr ⟨h0p.1, h0p.2.1⟩)
      rw [empMean_def] at hsw_0
      linarith
    have henv_t : ∀ t, t₀ ≤ t → t < T → ∀ b : Fin K, b ≠ 0 →
        ucb T b (fun c ↦ empMean tape act c t ω) (fun c ↦ pullCount act c t ω) ≤
        ucbUpper T b (fun c ↦ empMean tape act c t ω) (fun c ↦ pullCount act c t ω) := by
      intro t ht_lo ht_lt b _
      exact henv T hT₀'' b (fun c ↦ empMean tape act c t ω) (fun c ↦ pullCount act c t ω)
        (fun c ↦ (ht_prop t ht_lo ht_lt.le c).2.2.2)
        (fun c ↦ (ht_prop t ht_lo ht_lt.le c).2.2.1)
        (by simpa [sum_pullCount] using ht_lo)
        (by simpa [sum_pullCount] using ht_lt.le)
    obtain ⟨hlock, _⟩ := lockIn_pullCount_of_upperEnvelope hanti ht₀K ht₀T tape tie henv_t hinit
      harm0
    have h0_ge_nat : T - t₀ ≤ pullCount act 0 T ω := hlock ▸ Nat.le_add_left _ _
    have h0_ge : (T : ℝ) - (t₀ : ℝ) ≤ (pullCount act 0 T ω : ℝ) := by
      rw [← Nat.cast_sub ht₀T]; exact Nat.cast_le.mpr h0_ge_nat
    have ht₀_le : (t₀ : ℝ) ≤ (T : ℝ) / (2 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self T (2 * K)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
    have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hTK_pos : (0 : ℝ) < (T : ℝ) / (K : ℝ) := div_pos hT_rpos hK_pos
    have hratio_ge : (1 / 2 : ℝ) ≤ (pullCount act 0 T ω : ℝ) / ((T : ℝ) / (K : ℝ)) - 1 := by
      have h1 : (T : ℝ) - (T : ℝ) / (2 * (K : ℝ)) ≤ (pullCount act 0 T ω : ℝ) := by linarith
      have h2 : ((T : ℝ) - (T : ℝ) / (2 * (K : ℝ))) / ((T : ℝ) / (K : ℝ)) = (K : ℝ) - 1 / 2 := by
        field_simp [hT_rpos.ne', hK_pos.ne']
      have h3 : (K : ℝ) - 1 / 2 ≤ (pullCount act 0 T ω : ℝ) / ((T : ℝ) / (K : ℝ)) :=
        h2 ▸ div_le_div_of_nonneg_right h1 hTK_pos.le
      have h4 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    exact hratio_ge.trans (le_abs_self _)
  exact absurd (hinter_gt.trans_le (measureReal_mono hsub_stab)) (not_lt_of_gt hstabT)

/-- **Domain-restricted instability theorem (`thm:Instability` and `cor:instab-Table-2`,
`main.tex:592-595, 643-646`)**: any symmetric measurable optimism rule satisfying `(A2)` and
domain-restricted `(A3)` on `I ⊇ [μ - η, μ + η]` that is stable at `t₀ = T / (2 * K)` cannot
be stable at horizon `T`. -/
theorem thm_Instability_on_interval {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (hmeas : IsMeasurableUCB ucb) (hsym : IsSymmetricUCB ucb) (hanti : IsNonPulledAntitone ucb)
    {I : Set ℝ} {η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    {β₁ β₂ : ℝ} {T₀ : ℕ} (hsw : HasTailSandwichOn I ucb β₁ β₂ T₀)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω) :=
  thm_instability_of_tailEvent_envelope hK hsubG hσ_pos htie htape_law htie_law htape_indep
    htie_indep hjoint_indep ucb ucb hmeas hsym hanti hη hI hsw hsw (T₀'' := 0)
    (fun _ _ _ _ _ _ _ _ _ ↦ le_rfl)
    (tendsto_prob_compl_tailEvent_of_subhorizon_stable
      (tendsto_subhorizon_ratio_of_isStableBandit hmeas hsym htie htape_law htie_law htape_indep
        htie_indep hjoint_indep hsub))

/-- **Main instability theorem (`thm:Instability`, `main.tex:592-595`)**: any symmetric
measurable optimism rule satisfying `(A2)` and `(A3)` that is stable at `t₀ = T / (2 * K)` cannot
be stable at horizon `T`. -/
theorem thm_Instability {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (hmeas : IsMeasurableUCB ucb) (hsym : IsSymmetricUCB ucb) (hanti : IsNonPulledAntitone ucb)
    {β₁ β₂ : ℝ} {T₀ : ℕ} (hsw : HasTailSandwich ucb β₁ β₂ T₀)
    (hsub : IsStableBandit P
      (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a (T / (2 * K)) ω)) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω) :=
  thm_Instability_on_interval hK hsubG hσ_pos htie htape_law htie_law htape_indep htie_indep
    hjoint_indep ucb hmeas hsym hanti zero_lt_one (fun _ _ ↦ Set.mem_univ _)
    ((hasTailSandwichOn_univ_iff ucb β₁ β₂ T₀).mpr hsw) hsub

/-- **Unconditional instability theorem for anytime UCB policies (`main.tex:625-646,
1835-1943`)**: any horizon-independent symmetric measurable optimism rule `ucb` bounded above on
`I ⊇ [μ - η, μ + η]` by an `(A2)`/`(A3)` upper envelope `ucbUpper` is unconditionally unstable
(`¬ IsStableBandit`). -/
theorem thm_anytime_instability {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (ucb ucbUpper : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (hmeas : IsMeasurableUCB ucb) (hsym : IsSymmetricUCB ucb)
    (hhi : IsHorizonIndepUCB ucb) (hanti : IsNonPulledAntitone ucbUpper)
    {I : Set ℝ} {η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    {β₁ β₂ : ℝ} {T₀ : ℕ} (hsw : HasTailSandwichOn I ucb β₁ β₂ T₀)
    {β₁' β₂' : ℝ} {T₀' : ℕ} (hswUpper : HasTailSandwichOn I ucbUpper β₁' β₂' T₀')
    {T₀'' : ℕ}
    (henv : ∀ T ≥ T₀'', ∀ (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ),
      (∀ b : Fin K, m b ∈ I) →
      (∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n b : ℝ)) →
      T / (2 * K) ≤ ∑ b : Fin K, n b → ∑ b : Fin K, n b ≤ T →
      ucb T a m n ≤ ucbUpper T a m n) :
    ¬ IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω) := by
  intro hstab
  have htail : Tendsto (fun T ↦ P.real (tailEvent K T
      (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω))ᶜ) atTop (𝓝 0) :=
    tendsto_prob_compl_tailEvent_of_horizonIndep
      (fun T T' a t _ _ ↦ by rw [runOptimismAct_congr_horizon hhi T T' tape tie])
      (fun T ω ↦ sum_pullCount (runOptimismAct ucb T tape tie) T ω)
      (fun T a ↦ identDistrib_pullCount_runOptimismAct hmeas hsym htie htape_law htie_law
        htape_indep htie_indep hjoint_indep T T a)
      hstab
  exact thm_instability_of_tailEvent_envelope hK hsubG hσ_pos htie htape_law htie_law htape_indep
    htie_indep hjoint_indep ucb ucbUpper hmeas hsym hanti hη hI hsw hswUpper henv htail hstab

end MainInstabilityTheorems

end Papers.arxiv_2511_18750
