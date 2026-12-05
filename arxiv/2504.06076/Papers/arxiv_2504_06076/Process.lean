module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.ProcessBase

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Markov Trajectory Measure, Pseudorandomness Events, and Stabilization Estimates

This module formalizes, in Lean with standard axioms, the multi-step Markov trajectory measure,
conditional disintegration, exponential-moment induction, Section 5 pseudorandomness events,
Lemmas 10 and 11 (one-step stabilization and $\hat{S}_i$ degree sum), and the singleton-subset
counterexample to original $\mathcal{N}_1^+$ for Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Multi-step Markov measure**: `stepTransitionPMF`, `nibblePMF`, `nibbleMeasure`,
  `IsValidTrajectory`, `prefixProj`, `integral_nibbleMeasure_succ`,
  `measureReal_step_disintegrate`, `measureReal_step_inter_le_of_cond_le`,
  `cond_real_step_le_of_cond_le`, `integral_exp_sum_step_le`.
- **Pseudorandomness events and base case**: `setR`, `setS`, `setT`, `setU`, `setSHat`,
  `sHat_tripleEdge_eq_union_setSHat`, `eventN`, `eventP`, `eventPPair`, `eventPPlus`,
  `eventQPlus`, `eventQ`, `eventG`, `goodUpTo`, `eventT`, `eventG_initState`,
  `measureReal_goodUpTo_zero`, `cond_real_not_goodUpTo_succ_le`,
  `one_sub_sum_le_measureReal_eventT_and_goodUpTo`.
- **Stabilization and degree-sum lemmas**: `card_sHat_le`, `prob_notMem_closedOne_union_y_eq`,
  `prob_notMem_closedOne_union_y_sub_div_mem_Icc`, `sum_card_sHat_inter_le`.
- **Counterexample to original $\mathcal{N}_1^+$**: `eventNPlusOrig`,
  `eventNPlusOrig_iff_lastGamma_eq_empty`, `prob_eventNPlusOrig_step_one_eq`,
  `tendsto_prob_eventNPlusOrig_step_one_zero`.

## Source correspondence

- Section 5 (`main.tex` lines 346–567): `setR`, `setS`, `setT`, `setU`, `setSHat`, `eventN`,
  `eventP`, `eventPPair` ($\widetilde{\mathcal{P}}_i$), `eventPPlus`, `eventQPlus`, `eventQ`,
  `eventG`, `goodUpTo`, `eventT`.
- Section 7 intro (`main.tex` lines 609–656): Lemma 10
  (`prob_notMem_closedOne_union_y_sub_div_mem_Icc`) and Lemma 11 (`sum_card_sHat_inter_le`).
- Section 5, Eq. (`\label{eqn: event N^+ def}`, `main.tex` line 515) & Section 7.4
  (`main.tex` lines 1055–1074): `eventNPlusOrig`, `prob_eventNPlusOrig_step_one_eq`,
  `tendsto_prob_eventNPlusOrig_step_one_zero`.

## Formalization Notes

- In `arXiv:2504.06076v1`, Section 5, Eq. (`\label{eqn: event N^+ def}`, `main.tex` line 515),
  the event $\mathcal{N}_i^+$ quantifies over *all* subsets $A \subseteq [N]$, including singleton
  subsets $A = \{w\}$. For every $\beta \in [0, \beta_0]$ ($\beta_0 = 1/100$) and all
  $N \ge 32$, $p (1 + N^{1/4 + \beta}) < 1$, so $|N_{\Gamma_1}(vx) \cap \{w\}| \le
  p (1 + N^{1/4 + \beta})$ forces $\Gamma_1 = \emptyset$. Consequently,
  $\mathbb{P}(\mathcal{N}_1^+) = (1 - p)^{\binom{N}{3}} \le \exp(-N / 96) \to 0$ as
  $N \to \infty$ (`prob_eventNPlusOrig_step_one_eq`,
  `tendsto_prob_eventNPlusOrig_step_one_zero`), contradicting Lemma 4
  (`main.tex` lines 564–565, 613). In Section 7.4 (`main.tex` line 1065), the upper-tail Chernoff
  inequality was applied with the transposed denominator $2 \lambda$ from Theorem 6 rather than
  $2(\lambda + t)$, masking the large-$t$ Poisson regime on small sets $A$. We replace
  $\mathcal{N}_i^+$ in `eventG` by the unrooted distinct-pair codegree bound `eventPPair`
  ($\widetilde{\mathcal{P}}_i$: $|N_{E_i}(u_1 v_1) \cap N_{E_i}(u_2 v_2)| \le i (\log N)^9$ for
  all distinct pairs $\{u_1, v_1\} \ne \{u_2, v_2\}$), which holds with super-polynomially high
  conditional probability and suffices together with conditioning on open triples containing $x$
  to establish $\mathcal{Q}_{i+1}^+$ and $\mathcal{Q}_{i+1}$.
- In `arXiv:2504.06076v1`, Section 7, proof of Lemma 11 (`\label{S_e intersection J}`,
  `main.tex` line 653), the final display writes $|J|(2 q_i)\pi_i \sqrt{N}$ instead of
  $|J|(6 q_i)\pi_i \sqrt{N}$ (each $f \in O_i$ contributes three ordered roots, each bounded by
  $2 q_i \pi_i \sqrt{N}$); the statement of Lemma 11 (`main.tex` line 647) already has the
  accurate constant $6$ (`sum_card_sHat_inter_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Multi-Step Markov Trajectory Measure, Disintegration, and MGF Induction -/

section MarkovProcess

/-- One-step transition `PMF` on `NibbleState N` at step `i` from state `st`. -/
noncomputable def stepTransitionPMF (N i : ℕ) (st : NibbleState N) : PMF (NibbleState N) :=
  (stepCoinMeasure N i st).toPMF.map (coinToNextState st)

theorem stepTransitionPMF_def (N i : ℕ) (st : NibbleState N) :
    stepTransitionPMF N i st = (stepCoinMeasure N i st).toPMF.map (coinToNextState st) := rfl

@[simp]
theorem toMeasure_stepTransitionPMF (N i : ℕ) (st : NibbleState N) :
    (stepTransitionPMF N i st).toMeasure =
      (stepCoinMeasure N i st).map (coinToNextState st) := by
  rw [stepTransitionPMF_def,
    ← PMF.toMeasure_map (coinToNextState st) (stepCoinMeasure N i st).toPMF Measurable.of_discrete,
    Measure.toPMF_toMeasure]

/-- `I`-step joint trajectory `PMF` on `Fin (I + 1) → NibbleState N`. -/
noncomputable def nibblePMF (N : ℕ) : (I : ℕ) → PMF (Fin (I + 1) → NibbleState N)
  | 0 => PMF.pure (fun _ ↦ initState N)
  | k + 1 => (nibblePMF N k).bind fun pref ↦
      (stepTransitionPMF N k (pref (Fin.last k))).map
        (Fin.snoc (α := fun _ ↦ NibbleState N) pref)

theorem nibblePMF_zero (N : ℕ) : nibblePMF N 0 = PMF.pure (fun _ ↦ initState N) := rfl

theorem nibblePMF_succ (N k : ℕ) :
    nibblePMF N (k + 1) = (nibblePMF N k).bind fun pref ↦
      (stepTransitionPMF N k (pref (Fin.last k))).map
        (Fin.snoc (α := fun _ ↦ NibbleState N) pref) := rfl

/-- `I`-step joint trajectory probability measure on `Fin (I + 1) → NibbleState N`. -/
noncomputable def nibbleMeasure (N I : ℕ) : Measure (Fin (I + 1) → NibbleState N) :=
  (nibblePMF N I).toMeasure

theorem nibbleMeasure_def (N I : ℕ) : nibbleMeasure N I = (nibblePMF N I).toMeasure := rfl

instance instIsProbabilityMeasureNibbleMeasure (N I : ℕ) :
    IsProbabilityMeasure (nibbleMeasure N I) := by
  rw [nibbleMeasure_def]; infer_instance

/-- Deterministic trajectory invariants satisfied by every trajectory in
`(nibblePMF N I).support`. -/
def IsValidTrajectory (N I : ℕ) (traj : Fin (I + 1) → NibbleState N) : Prop :=
  traj 0 = initState N ∧
  (∀ j : Fin (I + 1), IsValidState N (traj j)) ∧
  ∀ i : Fin I,
    (traj i.succ).lastGamma ⊆ (traj i.castSucc).openEdges ∧
    (traj i.succ).lastY ⊆ (traj i.castSucc).openEdges ∧
    traj i.succ = nextState (traj i.castSucc) (traj i.succ).lastGamma (traj i.succ).lastY

theorem isValidTrajectory_def (N I : ℕ) (traj : Fin (I + 1) → NibbleState N) :
    IsValidTrajectory N I traj =
      (traj 0 = initState N ∧
      (∀ j : Fin (I + 1), IsValidState N (traj j)) ∧
      ∀ i : Fin I,
        (traj i.succ).lastGamma ⊆ (traj i.castSucc).openEdges ∧
        (traj i.succ).lastY ⊆ (traj i.castSucc).openEdges ∧
        traj i.succ = nextState (traj i.castSucc) (traj i.succ).lastGamma (traj i.succ).lastY) :=
  rfl

theorem isValidTrajectory_of_mem_support_nibblePMF {N I : ℕ}
    {traj : Fin (I + 1) → NibbleState N} (htraj : traj ∈ (nibblePMF N I).support) :
    IsValidTrajectory N I traj := by
  induction I with
  | zero =>
    rw [nibblePMF_zero, PMF.mem_support_pure_iff] at htraj; subst htraj
    exact ⟨rfl, fun _ ↦ isValidState_initState N, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    rw [nibblePMF_succ, PMF.mem_support_bind_iff] at htraj
    rcases htraj with ⟨pref, hpref, hsnoc⟩
    rw [PMF.mem_support_map_iff] at hsnoc; rcases hsnoc with ⟨st', hst', rfl⟩
    rw [stepTransitionPMF_def, PMF.mem_support_map_iff] at hst'; rcases hst' with ⟨z, _, rfl⟩
    rcases ih hpref with ⟨h0, hval, hstep⟩
    refine ⟨by rw [Fin.snoc_apply_zero, h0], fun j ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · rw [Fin.snoc_last, coinToNextState_def]
        exact isValidState_nextState (hval (Fin.last k)) _ _
      · rw [Fin.snoc_castSucc]; exact hval j₀
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · have hsucc : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
        rw [hsucc, Fin.snoc_last, Fin.snoc_castSucc, coinToNextState_lastGamma,
          coinToNextState_lastY]
        exact ⟨gammaFromCoin_subset _ z, yFromCoin_subset _ z, coinToNextState_def _ z⟩
      · have hsucc_eq : i₀.castSucc.succ = i₀.succ.castSucc := by ext; simp [Fin.val_castSucc]
        have h1 : Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last k)) z) i₀.succ.castSucc = pref i₀.succ :=
          Fin.snoc_castSucc (α := fun _ ↦ NibbleState N)
            (coinToNextState (pref (Fin.last k)) z) pref i₀.succ
        have h2 : Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last k)) z) i₀.castSucc.castSucc = pref i₀.castSucc :=
          Fin.snoc_castSucc (α := fun _ ↦ NibbleState N)
            (coinToNextState (pref (Fin.last k)) z) pref i₀.castSucc
        rw [hsucc_eq, h1, h2]
        exact hstep i₀

theorem ae_isValidTrajectory_nibbleMeasure (N I : ℕ) :
    ∀ᵐ traj ∂(nibbleMeasure N I), IsValidTrajectory N I traj := by
  rw [ae_iff, nibbleMeasure_def,
    PMF.toMeasure_apply_eq_zero_iff _ (DiscreteMeasurableSpace.forall_measurableSet _)]
  exact Set.disjoint_left.mpr fun _ hsupp hnot ↦
    hnot (isValidTrajectory_of_mem_support_nibblePMF hsupp)

@[simp]
theorem map_init_nibblePMF (N k : ℕ) :
    (nibblePMF N (k + 1)).map Fin.init = nibblePMF N k := by
  rw [nibblePMF_succ, PMF.map_bind]
  have hconst : ∀ pref : Fin (k + 1) → NibbleState N,
      ((stepTransitionPMF N k (pref (Fin.last k))).map
        (Fin.snoc (α := fun _ ↦ NibbleState N) pref)).map Fin.init =
        PMF.pure pref := fun pref ↦ by
    rw [PMF.map_comp]
    have hcomp : (Fin.init : (Fin (k + 2) → NibbleState N) → _) ∘
        Fin.snoc (α := fun _ ↦ NibbleState N) pref = Function.const _ pref := by
      funext x j; exact congrFun (Fin.init_snoc (α := fun _ ↦ NibbleState N) x pref) j
    rw [hcomp, PMF.map_const]
  simp_rw [hconst]; exact PMF.bind_pure _

/-- Prefix projection from `(I + 1)`-step trajectories to `(m + 1)`-step trajectories (`m ≤ I`). -/
def prefixProj {α : Type*} {m I : ℕ} (hm : m ≤ I) (traj : Fin (I + 1) → α) : Fin (m + 1) → α :=
  fun j ↦ traj (Fin.castLE (Nat.add_le_add_right hm 1) j)

theorem prefixProj_def {α : Type*} {m I : ℕ} (hm : m ≤ I) (traj : Fin (I + 1) → α)
    (j : Fin (m + 1)) :
    prefixProj hm traj j = traj (Fin.castLE (Nat.add_le_add_right hm 1) j) := rfl

theorem map_prefixProj_nibblePMF {N m I : ℕ} (hm : m ≤ I) :
    (nibblePMF N I).map (prefixProj hm) = nibblePMF N m := by
  induction I, hm using Nat.le_induction with
  | base =>
    rw [show prefixProj (le_refl m) = (id : (Fin (m + 1) → NibbleState N) → _) from
      funext fun _ ↦ funext fun _ ↦ rfl, PMF.map_id]
  | succ k hmk ih =>
    have hcomp : prefixProj (Nat.le_succ_of_le hmk) =
        (prefixProj hmk : (Fin (k + 1) → NibbleState N) → _) ∘ Fin.init :=
      funext fun _ ↦ funext fun _ ↦ rfl
    rw [hcomp, ← PMF.map_comp, map_init_nibblePMF, ih]

theorem map_prefixProj_nibbleMeasure {N m I : ℕ} (hm : m ≤ I) :
    (nibbleMeasure N I).map (prefixProj hm) = nibbleMeasure N m := by
  rw [nibbleMeasure_def, nibbleMeasure_def,
    PMF.toMeasure_map (prefixProj hm) (nibblePMF N I) Measurable.of_discrete,
    map_prefixProj_nibblePMF]

private theorem integral_toMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (F : α → ℝ) :
    ∫ a, F a ∂p.toMeasure = ∑ a : α, (p a).toReal * F a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, p.toMeasure_apply_singleton a (measurableSet_singleton a)]

private theorem integral_bind_pmf_fintype {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (p : PMF α) (g : α → PMF β) (F : β → ℝ) :
    ∫ b, F b ∂(p.bind g).toMeasure = ∫ a, (∫ b, F b ∂(g a).toMeasure) ∂p.toMeasure := by
  cases nonempty_fintype α; cases nonempty_fintype β
  simp_rw [integral_toMeasure_fintype]
  have hbind : ∀ b : β, ((p.bind g) b).toReal = ∑ a : α, (p a).toReal * (g a b).toReal :=
    fun b ↦ by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((g a).apply_ne_top b)]
      exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hbind, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

theorem integral_nibbleMeasure_succ (N k : ℕ) (F : (Fin (k + 2) → NibbleState N) → ℝ) :
    ∫ traj, F traj ∂(nibbleMeasure N (k + 1)) =
      ∫ pref, (∫ z, F (Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last k)) z))
          ∂(stepCoinMeasure N k (pref (Fin.last k))))
        ∂(nibbleMeasure N k) := by
  rw [nibbleMeasure_def, nibbleMeasure_def, nibblePMF_succ, integral_bind_pmf_fintype]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pref ↦ ?_); dsimp only
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
    toMeasure_stepTransitionPMF, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rfl

/-- **Exact one-step Markov disintegration identity on `nibbleMeasure N I`**. -/
theorem measureReal_step_disintegrate {N I i : ℕ} (hi : i < I)
    {A : Set (Fin (I + 1) → NibbleState N)}
    (hA : ∀ traj₁ traj₂ : Fin (I + 1) → NibbleState N,
      (∀ j : Fin (I + 1), j.1 ≤ i → traj₁ j = traj₂ j) → (traj₁ ∈ A ↔ traj₂ ∈ A))
    (B : NibbleState N → NibbleState N → Prop) :
    (nibbleMeasure N I).real
        {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} =
      ∑ st : NibbleState N,
        (nibbleMeasure N I).real {traj | traj ∈ A ∧ traj ⟨i, by omega⟩ = st} *
          (stepCoinMeasure N i st).real {z | B st (coinToNextState st z)} := by
  classical
  let extPref (pref : Fin (i + 1) → NibbleState N) : Fin (I + 1) → NibbleState N :=
    fun j ↦ if hj : j.1 ≤ i then pref ⟨j.1, Nat.lt_succ_of_le hj⟩ else initState N
  let A_pref : Set (Fin (i + 1) → NibbleState N) := {pref | extPref pref ∈ A}
  have hA_iff : ∀ traj : Fin (I + 1) → NibbleState N,
      traj ∈ A ↔ prefixProj (by omega : i ≤ I) traj ∈ A_pref := fun traj ↦
    hA traj (extPref (prefixProj (by omega : i ≤ I) traj)) fun j hj ↦ by
      simp [extPref, prefixProj_def, hj]
  let S_next : Set (Fin (i + 2) → NibbleState N) :=
    {traj' | Fin.init traj' ∈ A_pref ∧
      B (Fin.init traj' (Fin.last i)) (traj' (Fin.last (i + 1)))}
  have hpre1 : ({traj : Fin (I + 1) → NibbleState N |
        traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} : Set _) =
      prefixProj (by omega : i + 1 ≤ I) ⁻¹' S_next := by
    ext traj
    have hinit : Fin.init (prefixProj (by omega : i + 1 ≤ I) traj) =
        prefixProj (by omega : i ≤ I) traj := funext fun _ ↦ rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_next, hinit, ← hA_iff traj]; rfl
  rw [hpre1, measureReal_def,
    ← Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet _),
    map_prefixProj_nibbleMeasure (by omega : i + 1 ≤ I), ← measureReal_def,
    ← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
    integral_nibbleMeasure_succ]
  have hinner : ∀ pref : Fin (i + 1) → NibbleState N,
      (∫ z, S_next.indicator 1 (Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last i)) z))
          ∂(stepCoinMeasure N i (pref (Fin.last i)))) =
        if pref ∈ A_pref then
          (stepCoinMeasure N i (pref (Fin.last i))).real
            {z | B (pref (Fin.last i)) (coinToNextState (pref (Fin.last i)) z)}
        else 0 := fun pref ↦ by
    by_cases hp : pref ∈ A_pref
    · simp only [hp, ↓reduceIte]
      rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hB : B (pref (Fin.last i)) (coinToNextState (pref (Fin.last i)) z) <;>
        simp [S_next, Fin.init_snoc, Fin.snoc_last, hp, hB]
    · simp only [hp, ↓reduceIte]
      convert integral_zero (StepCoin (pref (Fin.last i))) ℝ using 2
      ext z; simp [S_next, Fin.init_snoc, hp]
  simp_rw [hinner]
  rw [nibbleMeasure_def, integral_toMeasure_fintype]
  have hfib : ∀ st : NibbleState N,
      (nibbleMeasure N I).real {traj | traj ∈ A ∧ traj ⟨i, by omega⟩ = st} =
        ∑ pref : Fin (i + 1) → NibbleState N,
          if pref ∈ A_pref ∧ pref (Fin.last i) = st then (nibblePMF N i pref).toReal else 0 :=
    fun st ↦ by
      let T_st : Set (Fin (i + 1) → NibbleState N) :=
        {pref | pref ∈ A_pref ∧ pref (Fin.last i) = st}
      have hpre_st : ({traj : Fin (I + 1) → NibbleState N |
            traj ∈ A ∧ traj ⟨i, by omega⟩ = st} : Set _) =
          prefixProj (by omega : i ≤ I) ⁻¹' T_st := by
        ext traj; simp only [Set.mem_ofPred_eq, Set.mem_preimage, T_st, ← hA_iff traj]; rfl
      rw [hpre_st, measureReal_def,
        ← Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet _),
        map_prefixProj_nibbleMeasure (by omega : i ≤ I), ← measureReal_def,
        ← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
        nibbleMeasure_def, integral_toMeasure_fintype]
      refine Finset.sum_congr rfl fun pref _ ↦ ?_
      by_cases hp : pref ∈ A_pref <;> by_cases hst : pref (Fin.last i) = st <;>
        simp [T_st, hp, hst]
  simp_rw [hfib, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pref _ ↦ ?_
  rw [Finset.sum_eq_single (pref (Fin.last i))]
  · by_cases hp : pref ∈ A_pref <;> simp [hp]
  · intro st _ hne; simp [hne.symm]
  · intro h; exact absurd (mem_univ _) h

/-- **One-step intersection probability bound from a conditional coin bound**. -/
theorem measureReal_step_inter_le_of_cond_le {N I i : ℕ} (hi : i < I)
    {A : Set (Fin (I + 1) → NibbleState N)}
    (hA : ∀ traj₁ traj₂ : Fin (I + 1) → NibbleState N,
      (∀ j : Fin (I + 1), j.1 ≤ i → traj₁ j = traj₂ j) → (traj₁ ∈ A ↔ traj₂ ∈ A))
    {P_st : NibbleState N → Prop}
    (hP : ∀ traj : Fin (I + 1) → NibbleState N, traj ∈ A →
      IsValidState N (traj ⟨i, by omega⟩) → P_st (traj ⟨i, by omega⟩))
    {B : NibbleState N → NibbleState N → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ st : NibbleState N, IsValidState N st → P_st st →
      (stepCoinMeasure N i st).real {z | B st (coinToNextState st z)} ≤ ε) :
    (nibbleMeasure N I).real
        {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤
      ε * (nibbleMeasure N I).real A ∧
    (nibbleMeasure N I).real
        {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤ ε := by
  have hpart : ∑ st : NibbleState N,
      (nibbleMeasure N I).real {traj | traj ∈ A ∧ traj ⟨i, by omega⟩ = st} =
        (nibbleMeasure N I).real A := by
    have hpt : ∀ st : NibbleState N,
        (nibbleMeasure N I).real {traj | traj ∈ A ∧ traj ⟨i, by omega⟩ = st} =
          ∑ traj : Fin (I + 1) → NibbleState N,
            (nibblePMF N I traj).toReal *
              ({w : Fin (I + 1) → NibbleState N | w ∈ A ∧ w ⟨i, by omega⟩ = st} :
                Set _).indicator 1 traj := fun st ↦ by
      rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
        nibbleMeasure_def, integral_toMeasure_fintype]
    simp_rw [hpt]
    rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet A),
      nibbleMeasure_def, integral_toMeasure_fintype, Finset.sum_comm]
    refine Finset.sum_congr rfl fun traj _ ↦ ?_
    rw [Finset.sum_eq_single (traj ⟨i, by omega⟩)]
    · by_cases htr : traj ∈ A <;> simp [htr]
    · intro st _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_univ _) h
  have hmain : (nibbleMeasure N I).real
        {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤
      ε * (nibbleMeasure N I).real A := by
    rw [measureReal_step_disintegrate hi hA B, ← hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun st _ ↦ ?_
    rcases (measureReal_nonneg :
        0 ≤ (nibbleMeasure N I).real {traj | traj ∈ A ∧ traj ⟨i, by omega⟩ = st}).eq_or_lt
      with hm0 | hm_pos
    · rw [← hm0]; simp
    · have hne0 : (nibblePMF N I).toMeasure {traj | traj ∈ A ∧ traj ⟨i, by omega⟩ = st} ≠ 0 :=
        fun h0 ↦ by
          rw [measureReal_def, nibbleMeasure_def, h0, ENNReal.toReal_zero] at hm_pos
          exact lt_irrefl 0 hm_pos
      have hnd := mt
        ((PMF.toMeasure_apply_eq_zero_iff (nibblePMF N I)
          (DiscreteMeasurableSpace.forall_measurableSet _)).mpr) hne0
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨traj, hsupp, htrA, rfl⟩
      have hval := (isValidTrajectory_of_mem_support_nibblePMF hsupp).2.1 ⟨i, by omega⟩
      rw [mul_comm ε _]
      exact mul_le_mul_of_nonneg_left (hcond _ hval (hP traj htrA hval)) measureReal_nonneg
  exact ⟨hmain, hmain.trans (mul_le_of_le_one_right hε measureReal_le_one)⟩

/-- **Conditional probability (`ProbabilityTheory.cond`) one-step bound on `nibbleMeasure N I`**. -/
theorem cond_real_step_le_of_cond_le {N I i : ℕ} (hi : i < I)
    {A : Set (Fin (I + 1) → NibbleState N)}
    (hA : ∀ traj₁ traj₂ : Fin (I + 1) → NibbleState N,
      (∀ j : Fin (I + 1), j.1 ≤ i → traj₁ j = traj₂ j) → (traj₁ ∈ A ↔ traj₂ ∈ A))
    {P_st : NibbleState N → Prop}
    (hP : ∀ traj : Fin (I + 1) → NibbleState N, traj ∈ A →
      IsValidState N (traj ⟨i, by omega⟩) → P_st (traj ⟨i, by omega⟩))
    {B : NibbleState N → NibbleState N → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ st : NibbleState N, IsValidState N st → P_st st →
      (stepCoinMeasure N i st).real {z | B st (coinToNextState st z)} ≤ ε) :
    ((nibbleMeasure N I)[|A]).real
      {traj | B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤ ε := by
  set μ := nibbleMeasure N I
  rcases eq_or_ne (μ A) 0 with hμ0 | hμ_ne
  · rw [cond_eq_zero_of_meas_eq_zero hμ0]; simpa using hε
  · have hA_pos : 0 < μ.real A := ENNReal.toReal_pos hμ_ne (measure_ne_top μ A)
    have hmul : ((μ[|A]).real {traj | B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)}) *
        μ.real A =
        μ.real {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} := by
      have heq := congrArg ENNReal.toReal
        (cond_mul_eq_inter (DiscreteMeasurableSpace.forall_measurableSet A)
          {traj | B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} μ)
      rwa [ENNReal.toReal_mul] at heq
    exact le_of_mul_le_mul_right
      (hmul.trans_le (measureReal_step_inter_le_of_cond_le hi hA hP hε hcond).1) hA_pos

/-- **Multi-step exponential-moment (supermartingale MGF) induction on `nibbleMeasure N I`**. -/
theorem integral_exp_sum_step_le {N I : ℕ}
    (W : Fin I → NibbleState N → NibbleState N → ℝ) (c : Fin I → ℝ)
    (hstep : ∀ (i : Fin I) (st : NibbleState N), IsValidState N st →
      ∫ z, Real.exp (W i st (coinToNextState st z)) ∂(stepCoinMeasure N i.1 st) ≤ c i) :
    ∫ traj, Real.exp (∑ i : Fin I, W i (traj i.castSucc) (traj i.succ))
        ∂(nibbleMeasure N I) ≤
      ∏ i : Fin I, c i := by
  let W' : ℕ → NibbleState N → NibbleState N → ℝ :=
    fun k st st' ↦ if hk : k < I then W ⟨k, hk⟩ st st' else 0
  let c' : ℕ → ℝ := fun k ↦ if hk : k < I then c ⟨k, hk⟩ else 1
  have hstep' : ∀ (k : ℕ), k < I → ∀ st : NibbleState N, IsValidState N st →
      ∫ z, Real.exp (W' k st (coinToNextState st z)) ∂(stepCoinMeasure N k st) ≤ c' k :=
    fun k hk st hst ↦ by
      have hW : W' k st = fun st' ↦ W ⟨k, hk⟩ st st' := funext fun _ ↦ by simp [W', hk]
      have hc : c' k = c ⟨k, hk⟩ := by simp [c', hk]
      simp_rw [hW, hc]; exact hstep ⟨k, hk⟩ st hst
  suffices hgen : ∀ m : ℕ, m ≤ I →
      ∫ traj, Real.exp (∑ i : Fin m, W' i.1 (traj i.castSucc) (traj i.succ))
          ∂(nibbleMeasure N m) ≤
        ∏ i : Fin m, c' i.1 by
    convert hgen I le_rfl using 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun traj ↦ ?_)
      dsimp only; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp [W', i.2]
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [c', i.2]
  intro m hm
  induction m with
  | zero => simp [integral_const]
  | succ k ih =>
    have hkI : k < I := Nat.lt_of_succ_le hm
    have hc_nn : 0 ≤ c' k :=
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le).trans
        (hstep' k hkI (initState N) (isValidState_initState N))
    rw [Fin.prod_univ_castSucc, integral_nibbleMeasure_succ]
    have hsplit : ∀ (pref : Fin (k + 1) → NibbleState N) (z : StepCoin (pref (Fin.last k))),
        Real.exp (∑ i : Fin (k + 1), W' i.1
          (Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last k)) z) i.castSucc)
          (Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last k)) z) i.succ)) =
        Real.exp (∑ i : Fin k, W' i.1 (pref i.castSucc) (pref i.succ)) *
          Real.exp (W' k (pref (Fin.last k)) (coinToNextState (pref (Fin.last k)) z)) := by
      intro pref z; rw [Fin.sum_univ_castSucc, Real.exp_add]; congr 2
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsucc : i.castSucc.succ = i.succ.castSucc := by ext; simp [Fin.val_castSucc]
        have h1 : Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last k)) z) i.succ.castSucc = pref i.succ :=
          Fin.snoc_castSucc (α := fun _ ↦ NibbleState N)
            (coinToNextState (pref (Fin.last k)) z) pref i.succ
        have h2 : Fin.snoc (α := fun _ ↦ NibbleState N) pref
            (coinToNextState (pref (Fin.last k)) z) i.castSucc.castSucc = pref i.castSucc :=
          Fin.snoc_castSucc (α := fun _ ↦ NibbleState N)
            (coinToNextState (pref (Fin.last k)) z) pref i.castSucc
        rw [hsucc, h1, h2]; simp [Fin.val_castSucc]
      · have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
        rw [hlast_succ, Fin.snoc_last, Fin.snoc_castSucc]; simp [Fin.val_last]
    simp_rw [hsplit, integral_const_mul]
    have hae : ∀ᵐ pref ∂(nibbleMeasure N k),
        Real.exp (∑ i : Fin k, W' i.1 (pref i.castSucc) (pref i.succ)) *
          (∫ z, Real.exp (W' k (pref (Fin.last k)) (coinToNextState (pref (Fin.last k)) z))
            ∂(stepCoinMeasure N k (pref (Fin.last k)))) ≤
        Real.exp (∑ i : Fin k, W' i.1 (pref i.castSucc) (pref i.succ)) * c' k := by
      filter_upwards [ae_isValidTrajectory_nibbleMeasure N k] with pref htr
      exact mul_le_mul_of_nonneg_left (hstep' k hkI _ (htr.2.1 (Fin.last k))) (Real.exp_pos _).le
    calc
      ∫ pref, Real.exp (∑ i : Fin k, W' i.1 (pref i.castSucc) (pref i.succ)) *
          (∫ z, Real.exp (W' k (pref (Fin.last k)) (coinToNextState (pref (Fin.last k)) z))
            ∂(stepCoinMeasure N k (pref (Fin.last k)))) ∂(nibbleMeasure N k)
        ≤ ∫ pref, Real.exp (∑ i : Fin k, W' i.1 (pref i.castSucc) (pref i.succ)) * c' k
            ∂(nibbleMeasure N k) :=
          integral_mono_ae Integrable.of_finite Integrable.of_finite hae
      _ = (∫ pref, Real.exp (∑ i : Fin k, W' i.1 (pref i.castSucc) (pref i.succ))
            ∂(nibbleMeasure N k)) * c' k := integral_mul_const _ _
      _ ≤ (∏ i : Fin k, c' i.1) * c' k := mul_le_mul_of_nonneg_right (ih hkI.le) hc_nn
      _ = (∏ i : Fin k, c' i.castSucc.1) * c' (Fin.last k).1 := by simp [Fin.val_castSucc]

end MarkovProcess

/-! ### 2. Section 5 Auxiliary Sets, Events, Base Case, and Chaining Bounds -/

section Events

/-- Open common-neighbor set `R_i(x, uv) = {w ∉ {u, v, x} | xuw, xvw ∈ O_i}`. -/
def setR {N : ℕ} (st : NibbleState N) (x u v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun w ↦
    w ∉ ({u, v, x} : Finset (Fin N)) ∧
      tripleEdge x u w ∈ st.openEdges ∧ tripleEdge x v w ∈ st.openEdges

theorem setR_def {N : ℕ} (st : NibbleState N) (x u v : Fin N) :
    setR st x u v = Finset.univ.filter fun w ↦
      w ∉ ({u, v, x} : Finset (Fin N)) ∧
        tripleEdge x u w ∈ st.openEdges ∧ tripleEdge x v w ∈ st.openEdges := rfl

@[simp, grind =]
theorem mem_setR_iff {N : ℕ} {st : NibbleState N} {x u v w : Fin N} :
    w ∈ setR st x u v ↔ w ∉ ({u, v, x} : Finset (Fin N)) ∧
      tripleEdge x u w ∈ st.openEdges ∧ tripleEdge x v w ∈ st.openEdges := by simp [setR_def]

/-- Mixed open/picked neighbor set `S_i(x, uv)`. -/
def setS {N : ℕ} (st : NibbleState N) (x u v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun w ↦
    w ∉ ({u, v, x} : Finset (Fin N)) ∧
      ((tripleEdge x u w ∈ st.openEdges ∧ tripleEdge x v w ∈ st.picked) ∨
       (tripleEdge x u w ∈ st.picked ∧ tripleEdge x v w ∈ st.openEdges))

theorem setS_def {N : ℕ} (st : NibbleState N) (x u v : Fin N) :
    setS st x u v = Finset.univ.filter fun w ↦
      w ∉ ({u, v, x} : Finset (Fin N)) ∧
        ((tripleEdge x u w ∈ st.openEdges ∧ tripleEdge x v w ∈ st.picked) ∨
         (tripleEdge x u w ∈ st.picked ∧ tripleEdge x v w ∈ st.openEdges)) := rfl

@[simp, grind =]
theorem mem_setS_iff {N : ℕ} {st : NibbleState N} {x u v w : Fin N} :
    w ∈ setS st x u v ↔ w ∉ ({u, v, x} : Finset (Fin N)) ∧
      ((tripleEdge x u w ∈ st.openEdges ∧ tripleEdge x v w ∈ st.picked) ∨
       (tripleEdge x u w ∈ st.picked ∧ tripleEdge x v w ∈ st.openEdges)) := by simp [setS_def]

/-- Picked common-neighbor set `T_i(x, uv) = {w ∉ {u, v, x} | xuw, xvw ∈ E_i}`. -/
def setT {N : ℕ} (st : NibbleState N) (x u v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun w ↦
    w ∉ ({u, v, x} : Finset (Fin N)) ∧
      tripleEdge x u w ∈ st.picked ∧ tripleEdge x v w ∈ st.picked

theorem setT_def {N : ℕ} (st : NibbleState N) (x u v : Fin N) :
    setT st x u v = Finset.univ.filter fun w ↦
      w ∉ ({u, v, x} : Finset (Fin N)) ∧
        tripleEdge x u w ∈ st.picked ∧ tripleEdge x v w ∈ st.picked := rfl

@[simp, grind =]
theorem mem_setT_iff {N : ℕ} {st : NibbleState N} {x u v w : Fin N} :
    w ∈ setT st x u v ↔ w ∉ ({u, v, x} : Finset (Fin N)) ∧
      tripleEdge x u w ∈ st.picked ∧ tripleEdge x v w ∈ st.picked := by simp [setT_def]

/-- When `st.picked ⊆ allTriples N`, `setT st x u v` equals `pairNeighbors st.picked x u ∩
pairNeighbors st.picked x v`. -/
theorem setT_eq_inter_pairNeighbors {N : ℕ} {st : NibbleState N}
    (hsub : st.picked ⊆ allTriples N) (x u v : Fin N) :
    setT st x u v = pairNeighbors st.picked x u ∩ pairNeighbors st.picked x v := by
  ext w
  simp only [mem_setT_iff, mem_inter, mem_pairNeighbors_iff, mem_insert, mem_singleton, not_or]
  rw [← tripleEdge_def, ← tripleEdge_def]
  constructor
  · rintro ⟨⟨hwu, hwv, hwx⟩, h1, h2⟩
    have hxu : x ≠ u := (card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hsub h1))).1
    have hxv : x ≠ v := (card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hsub h2))).1
    exact ⟨⟨hxu, hwx, hwu, h1⟩, ⟨hxv, hwx, hwv, h2⟩⟩
  · rintro ⟨⟨_, hwx, hwu, h1⟩, ⟨_, _, hwv, h2⟩⟩
    exact ⟨⟨hwu, hwv, hwx⟩, h1, h2⟩

/-- Five-vertex auxiliary configuration set `U_i(x, u, v, w)`. -/
def setU {N : ℕ} (st : NibbleState N) (x u v w : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun z ↦
    z ∉ ({x, u, v, w} : Finset (Fin N)) ∧
      tripleEdge x u v ∈ st.openEdges ∧ tripleEdge x u w ∈ st.openEdges ∧
        tripleEdge x u z ∈ st.openEdges ∧
        tripleEdge x v z ∈ st.picked ∧ tripleEdge u w z ∈ st.picked

theorem setU_def {N : ℕ} (st : NibbleState N) (x u v w : Fin N) :
    setU st x u v w = Finset.univ.filter fun z ↦
      z ∉ ({x, u, v, w} : Finset (Fin N)) ∧
        tripleEdge x u v ∈ st.openEdges ∧ tripleEdge x u w ∈ st.openEdges ∧
          tripleEdge x u z ∈ st.openEdges ∧
          tripleEdge x v z ∈ st.picked ∧ tripleEdge u w z ∈ st.picked := rfl

@[simp, grind =]
theorem mem_setU_iff {N : ℕ} {st : NibbleState N} {x u v w z : Fin N} :
    z ∈ setU st x u v w ↔
      z ∉ ({x, u, v, w} : Finset (Fin N)) ∧
        tripleEdge x u v ∈ st.openEdges ∧ tripleEdge x u w ∈ st.openEdges ∧
          tripleEdge x u z ∈ st.openEdges ∧
          tripleEdge x v z ∈ st.picked ∧ tripleEdge u w z ∈ st.picked := by simp [setU_def]

/-- Rooted open-edge family `\hat{S}_i(x, uv)` associated with `S_i(x, uv)`. -/
def setSHat {N : ℕ} (st : NibbleState N) (x u v : Fin N) : Finset (Finset (Fin N)) :=
  (setS st x u v).biUnion fun w ↦
    ({tripleEdge x u w, tripleEdge x v w} : Finset (Finset (Fin N))) ∩ st.openEdges

theorem setSHat_def {N : ℕ} (st : NibbleState N) (x u v : Fin N) :
    setSHat st x u v = (setS st x u v).biUnion fun w ↦
      ({tripleEdge x u w, tripleEdge x v w} : Finset (Finset (Fin N))) ∩ st.openEdges := rfl

@[simp, grind =]
theorem mem_setSHat_iff {N : ℕ} {st : NibbleState N} {x u v : Fin N} {f : Finset (Fin N)} :
    f ∈ setSHat st x u v ↔ ∃ w ∈ setS st x u v,
      (f = tripleEdge x u w ∨ f = tripleEdge x v w) ∧ f ∈ st.openEdges := by
  simp [setSHat_def]

/-- Exact cardinality equality `|\hat{S}_i(x, uv)| = |S_i(x, uv)|` whenever `E_i` and `O_i` are
disjoint. -/
theorem card_setSHat_eq_card_setS {N : ℕ} {st : NibbleState N}
    (hdisj : Disjoint st.picked st.openEdges) (x u v : Fin N) :
    #(setSHat st x u v) = #(setS st x u v) := by
  classical
  let g : Fin N → Finset (Fin N) := fun w ↦
    if tripleEdge x u w ∈ st.openEdges then tripleEdge x u w else tripleEdge x v w
  have himg : setSHat st x u v = (setS st x u v).image g := by
    ext f; simp only [mem_setSHat_iff, mem_image]
    constructor
    · rintro ⟨w, hw, hf_eq, hfO⟩
      refine ⟨w, hw, ?_⟩
      rcases mem_setS_iff.mp hw with ⟨_, ⟨huO, hvP⟩ | ⟨huP, hvO⟩⟩
      · have hv_not : tripleEdge x v w ∉ st.openEdges := disjoint_left.mp hdisj hvP
        have hf_u : f = tripleEdge x u w := hf_eq.resolve_right fun h ↦ hv_not (h ▸ hfO)
        simp [g, huO, hf_u]
      · have hu_not : tripleEdge x u w ∉ st.openEdges := disjoint_left.mp hdisj huP
        have hf_v : f = tripleEdge x v w := hf_eq.resolve_left fun h ↦ hu_not (h ▸ hfO)
        simp [g, hu_not, hf_v]
    · rintro ⟨w, hw, rfl⟩
      rcases mem_setS_iff.mp hw with ⟨_, ⟨huO, _⟩ | ⟨huP, hvO⟩⟩
      · exact ⟨w, hw, Or.inl (by simp [g, huO]), by simp [g, huO]⟩
      · have hu_not : tripleEdge x u w ∉ st.openEdges := disjoint_left.mp hdisj huP
        exact ⟨w, hw, Or.inr (by simp [g, hu_not]), by simp [g, hu_not, hvO]⟩
  rw [himg, card_image_of_injOn]
  intro w₁ hw₁ w₂ hw₂ hg_eq
  have hw₁_mem : w₁ ∈ g w₁ := by dsimp [g]; split_ifs <;> simp
  have hw₂_sub : g w₂ ⊆ {x, u, v, w₂} := fun z hz ↦ by
    dsimp [g] at hz
    split_ifs at hz <;> simp only [mem_tripleEdge_iff] at hz <;> simp <;> tauto
  have hmem := hw₂_sub (hg_eq ▸ hw₁_mem)
  have hnot := (mem_setS_iff.mp hw₁).1
  simp only [mem_insert, mem_singleton, not_or] at hnot hmem
  rcases hmem with h1 | h2 | h3 | h4
  · exact absurd h1 hnot.2.2
  · exact absurd h2 hnot.1
  · exact absurd h3 hnot.2.1
  · exact h4

/-- Exact root decomposition `\hat{S}_i(xuv) = \hat{S}_i(x, uv) ∪ \hat{S}_i(u, xv) ∪
\hat{S}_i(v, xu)` for any `x, u, v` with `#{x, u, v} = 3` and `IsValidState N st`. -/
theorem sHat_tripleEdge_eq_union_setSHat {N : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) {x u v : Fin N} (hcard : #(tripleEdge x u v) = 3) :
    sHat st.picked st.openEdges (tripleEdge x u v) =
      setSHat st x u v ∪ setSHat st u x v ∪ setSHat st v x u := by
  have hsub_from : ∀ {y a b : Fin N} {f : Finset (Fin N)},
      #(tripleEdge y a b) = 3 → f ∈ setSHat st y a b →
      f ∈ sHat st.picked st.openEdges (tripleEdge y a b) := by
    intro y a b f hcy hf
    rcases card_tripleEdge_eq_three_iff.mp hcy with ⟨hya, hyb, hab⟩
    rcases mem_setSHat_iff.mp hf with ⟨w, hw, hf_eq, hfO⟩
    rcases mem_setS_iff.mp hw with ⟨hw_not, ⟨haO, hbP⟩ | ⟨haP, hbO⟩⟩
    · simp only [mem_insert, mem_singleton, not_or] at hw_not
      rcases hf_eq with rfl | rfl
      · exact mem_sHat_iff.mpr ⟨hfO, tripleEdge y b w, hbP,
          isK4MinusTriple_iff_exists_vertices.mpr ⟨y, a, b, w, hya, hyb, Ne.symm hw_not.2.2,
            hab, Ne.symm hw_not.1, Ne.symm hw_not.2.1, rfl, rfl, rfl⟩⟩
      · exact absurd (disjoint_left.mp hst.disjoint_picked_openEdges hbP hfO) id
    · simp only [mem_insert, mem_singleton, not_or] at hw_not
      rcases hf_eq with rfl | rfl
      · exact absurd (disjoint_left.mp hst.disjoint_picked_openEdges haP hfO) id
      · exact mem_sHat_iff.mpr ⟨hfO, tripleEdge y a w, haP,
          (isK4MinusTriple_iff_exists_vertices.mpr ⟨y, a, b, w, hya, hyb, Ne.symm hw_not.2.2,
            hab, Ne.symm hw_not.1, Ne.symm hw_not.2.1, rfl, rfl, rfl⟩).comm23⟩
  ext f; constructor
  · intro hf
    rcases mem_sHat_iff.mp hf with ⟨hfO, g, hgP, htr⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he_eq, hf_eq, hg_eq⟩ :=
      isK4MinusTriple_iff_exists_vertices.mp htr
    have ha_mem : a ∈ tripleEdge x u v := he_eq ▸ by simp
    have hd_not : d ∉ tripleEdge x u v := by
      rw [he_eq]; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    have hsplit : ∀ {y p q : Fin N}, y = a → tripleEdge x u v = tripleEdge y p q →
        f ∈ setSHat st y p q := by
      intro y p q hy heq
      have hcy : #(tripleEdge y p q) = 3 := heq ▸ hcard
      rcases card_tripleEdge_eq_three_iff.mp hcy with ⟨hyp, hyq, _⟩
      have hbc_eq : ({b, c} : Finset (Fin N)) = {p, q} := by
        have h_er := congrArg (fun s ↦ s.erase y) (he_eq.symm.trans heq)
        have her1 : ({a, b, c} : Finset (Fin N)).erase y = {b, c} := by
          subst hy
          ext z; simp only [mem_erase, mem_insert, mem_singleton]
          exact ⟨fun h ↦ h.2.resolve_left h.1,
            fun h ↦ ⟨by rcases h with rfl | rfl <;> [exact hab.symm; exact hac.symm], Or.inr h⟩⟩
        have her2 : (tripleEdge y p q).erase y = {p, q} := by
          ext z; simp only [tripleEdge_def, mem_erase, mem_insert, mem_singleton]
          exact ⟨fun h ↦ h.2.resolve_left h.1,
            fun h ↦ ⟨by rcases h with rfl | rfl <;> [exact hyp.symm; exact hyq.symm], Or.inr h⟩⟩
        rwa [her1, her2] at h_er
      have h_pair : (b = p ∧ c = q) ∨ (b = q ∧ c = p) := by
        have hb_mem : b ∈ ({p, q} : Finset (Fin N)) := hbc_eq ▸ by simp
        have hc_mem : c ∈ ({p, q} : Finset (Fin N)) := hbc_eq ▸ by simp
        simp only [mem_insert, mem_singleton] at hb_mem hc_mem
        rcases hb_mem with rfl | rfl <;> rcases hc_mem with rfl | rfl <;> tauto
      have hd_not' : d ∉ ({p, q, y} : Finset (Fin N)) := fun h ↦
        hd_not (heq ▸ by simp only [mem_insert, mem_singleton] at h; simp; tauto)
      subst hy; subst hf_eq; subst hg_eq
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_setSHat_iff.mpr
          ⟨d, mem_setS_iff.mpr ⟨hd_not', Or.inl ⟨hfO, hgP⟩⟩, Or.inl rfl, hfO⟩
      · exact mem_setSHat_iff.mpr
          ⟨d, mem_setS_iff.mpr ⟨hd_not', Or.inr ⟨hgP, hfO⟩⟩, Or.inr rfl, hfO⟩
    simp only [mem_union, mem_tripleEdge_iff] at ha_mem ⊢
    rcases ha_mem with hax | hau | hav
    · exact Or.inl (Or.inl (hsplit hax.symm rfl))
    · exact Or.inl (Or.inr (hsplit hau.symm (tripleEdge_comm12 x u v)))
    · exact Or.inr (hsplit hav.symm ((tripleEdge_rotate x u v).trans (tripleEdge_rotate u v x)))
  · intro hf; simp only [mem_union] at hf
    rcases hf with (hf | hf) | hf
    · exact hsub_from hcard hf
    · rw [tripleEdge_comm12]; exact hsub_from (by rw [tripleEdge_comm12]; exact hcard) hf
    · rw [← tripleEdge_rotate v x u]
      exact hsub_from (by rw [tripleEdge_rotate]; exact hcard) hf

/-- Pair-codegree upper-bound event `\mathcal{N}_i` on `O_i` and `\Gamma_i`. -/
def eventN (N i : ℕ) (st : NibbleState N) : Prop :=
  ∀ v x : Fin N,
    (#(pairNeighbors st.openEdges v x) : ℝ) ≤ qTraj N i * (N : ℝ) ∧
    (#(pairNeighbors st.lastGamma v x) : ℝ) ≤
      2 * qTraj N (i - 1) * sigmaParam N * Real.sqrt (N : ℝ)

theorem eventN_def (N i : ℕ) (st : NibbleState N) :
    eventN N i st = (∀ v x : Fin N,
      (#(pairNeighbors st.openEdges v x) : ℝ) ≤ qTraj N i * (N : ℝ) ∧
      (#(pairNeighbors st.lastGamma v x) : ℝ) ≤
        2 * qTraj N (i - 1) * sigmaParam N * Real.sqrt (N : ℝ)) := rfl

/-- Rooted-triple extension upper-bound event `\mathcal{P}_i` on `R_i`, `S_i`, and `T_i`. -/
def eventP (N i : ℕ) (st : NibbleState N) : Prop :=
  ∀ x u v : Fin N, #(tripleEdge x u v) = 3 →
    (#(setR st x u v) : ℝ) ≤ (qTraj N i) ^ 2 * (N : ℝ) ∧
    (#(setS st x u v) : ℝ) ≤ 2 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) ∧
    (#(setT st x u v) : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9

theorem eventP_def (N i : ℕ) (st : NibbleState N) :
    eventP N i st = (∀ x u v : Fin N, #(tripleEdge x u v) = 3 →
      (#(setR st x u v) : ℝ) ≤ (qTraj N i) ^ 2 * (N : ℝ) ∧
      (#(setS st x u v) : ℝ) ≤ 2 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) ∧
      (#(setT st x u v) : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9) := rfl

/-- Repaired unrooted distinct-pair codegree event `\widetilde{\mathcal{P}}_i`. -/
def eventPPair (N i : ℕ) (st : NibbleState N) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : Fin N, u₁ ≠ v₁ → u₂ ≠ v₂ → ({u₁, v₁} : Finset (Fin N)) ≠ {u₂, v₂} →
    (#(pairNeighbors st.picked u₁ v₁ ∩ pairNeighbors st.picked u₂ v₂) : ℝ) ≤
      (i : ℝ) * (Real.log (N : ℝ)) ^ 9

theorem eventPPair_def (N i : ℕ) (st : NibbleState N) :
    eventPPair N i st =
      (∀ u₁ v₁ u₂ v₂ : Fin N, u₁ ≠ v₁ → u₂ ≠ v₂ → ({u₁, v₁} : Finset (Fin N)) ≠ {u₂, v₂} →
        (#(pairNeighbors st.picked u₁ v₁ ∩ pairNeighbors st.picked u₂ v₂) : ℝ) ≤
          (i : ℝ) * (Real.log (N : ℝ)) ^ 9) := rfl

/-- Four-vertex picked extension upper-bound event `\mathcal{P}_i^+` on `U_i`. -/
def eventPPlus (N i : ℕ) (st : NibbleState N) : Prop :=
  ∀ x u v w : Fin N, (#(setU st x u v w) : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9

theorem eventPPlus_def (N i : ℕ) (st : NibbleState N) :
    eventPPlus N i st =
      (∀ x u v w : Fin N, (#(setU st x u v w) : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9) := rfl

/-- Bipartite open-link upper-bound event `\mathcal{Q}_i^+` for disjoint sets of size `≥ s`. -/
def eventQPlus (β : ℝ) (n N i : ℕ) (st : NibbleState N) : Prop :=
  ∀ A B : Finset (Fin N), ∀ x : Fin N,
    Disjoint A B → sParamBeta β (n : ℝ) N ≤ (#A : ℝ) → sParamBeta β (n : ℝ) N ≤ (#B : ℝ) →
    x ∉ A ∪ B →
    (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (#A : ℝ) * (#B : ℝ)

theorem eventQPlus_def (β : ℝ) (n N i : ℕ) (st : NibbleState N) :
    eventQPlus β n N i st =
      (∀ A B : Finset (Fin N), ∀ x : Fin N,
        Disjoint A B → sParamBeta β (n : ℝ) N ≤ (#A : ℝ) → sParamBeta β (n : ℝ) N ≤ (#B : ℝ) →
        x ∉ A ∪ B →
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (#A : ℝ) * (#B : ℝ)) := rfl

/-- Two-sided bipartite open-link event `\mathcal{Q}_i` for disjoint `n`-element sets `A, B`. -/
def eventQ (δ : ℝ) (n N I i : ℕ) (st : NibbleState N) : Prop :=
  ∀ A B : Finset (Fin N), ∀ x : Fin N,
    Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
    tauTraj δ N I i * qTraj N i * (n : ℝ) ^ 2 ≤ (#(linkEdgesBetween st.openEdges A B x) : ℝ) ∧
    (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (n : ℝ) ^ 2

theorem eventQ_def (δ : ℝ) (n N I i : ℕ) (st : NibbleState N) :
    eventQ δ n N I i st =
      (∀ A B : Finset (Fin N), ∀ x : Fin N,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        tauTraj δ N I i * qTraj N i * (n : ℝ) ^ 2 ≤ (#(linkEdgesBetween st.openEdges A B x) : ℝ) ∧
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (n : ℝ) ^ 2) := rfl

/-- Step-`i` good event `\mathcal{G}_i`. -/
def eventG (δ β : ℝ) (n N i : ℕ) (st : NibbleState N) : Prop :=
  IsValidState N st ∧ eventN N i st ∧ eventP N i st ∧ eventPPair N i st ∧
    eventPPlus N i st ∧ eventQPlus β n N i st ∧ eventQ δ n N (stepCount β N) i st

theorem eventG_def (δ β : ℝ) (n N i : ℕ) (st : NibbleState N) :
    eventG δ β n N i st =
      (IsValidState N st ∧ eventN N i st ∧ eventP N i st ∧ eventPPair N i st ∧
        eventPPlus N i st ∧ eventQPlus β n N i st ∧ eventQ δ n N (stepCount β N) i st) := rfl

/-- Cumulative good event `\mathcal{G}_{\le i} = \bigcap_{j \le i} \mathcal{G}_j`. -/
def goodUpTo (δ β : ℝ) (n N i : ℕ) (traj : Fin (stepCount β N + 1) → NibbleState N) :
    Prop :=
  ∀ j : Fin (stepCount β N + 1), j.1 ≤ i → eventG δ β n N j.1 (traj j)

theorem goodUpTo_def (δ β : ℝ) (n N i : ℕ)
    (traj : Fin (stepCount β N + 1) → NibbleState N) :
    goodUpTo δ β n N i traj =
      (∀ j : Fin (stepCount β N + 1), j.1 ≤ i → eventG δ β n N j.1 (traj j)) := rfl

theorem goodUpTo_depends_le {δ β : ℝ} {n N i : ℕ}
    (traj₁ traj₂ : Fin (stepCount β N + 1) → NibbleState N)
    (h : ∀ j : Fin (stepCount β N + 1), j.1 ≤ i → traj₁ j = traj₂ j) :
    goodUpTo δ β n N i traj₁ ↔ goodUpTo δ β n N i traj₂ := by
  simp only [goodUpTo_def]
  exact ⟨fun H j hj ↦ h j hj ▸ H j hj, fun H j hj ↦ h j hj ▸ H j hj⟩

theorem goodUpTo_succ_iff {δ β : ℝ} {n N i : ℕ} (hi : i < stepCount β N)
    {traj : Fin (stepCount β N + 1) → NibbleState N} :
    goodUpTo δ β n N (i + 1) traj ↔
      goodUpTo δ β n N i traj ∧ eventG δ β n N (i + 1) (traj ⟨i + 1, by omega⟩) := by
  refine ⟨fun H ↦ ⟨fun j hj ↦ H j (Nat.le_succ_of_le hj), H ⟨i + 1, by omega⟩ le_rfl⟩,
    fun ⟨Hi, Hnext⟩ j hj ↦ ?_⟩
  rcases Nat.le_succ_iff.mp hj with hj_le | hj_eq
  · exact Hi j hj_le
  · convert Hnext using 2; ext; exact hj_eq

/-- Terminal bipartite kept-link event `\mathcal{T}` on `H_I`. -/
def eventT (δ β : ℝ) (n N : ℕ) (st : NibbleState N) : Prop :=
  ∀ A B : Finset (Fin N), ∀ x : Fin N,
    Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
    (1 - δ) * rhoParam β N * (n : ℝ) ^ 2 ≤ (linkBipartiteEdges st.toHypergraph A B x : ℝ) ∧
    (linkBipartiteEdges st.toHypergraph A B x : ℝ) ≤ (1 + δ) * rhoParam β N * (n : ℝ) ^ 2

theorem eventT_def (δ β : ℝ) (n N : ℕ) (st : NibbleState N) :
    eventT δ β n N st =
      (∀ A B : Finset (Fin N), ∀ x : Fin N,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (1 - δ) * rhoParam β N * (n : ℝ) ^ 2 ≤ (linkBipartiteEdges st.toHypergraph A B x : ℝ) ∧
        (linkBipartiteEdges st.toHypergraph A B x : ℝ) ≤ (1 + δ) * rhoParam β N * (n : ℝ) ^ 2) :=
  rfl

/-- **Deterministic base case `\mathcal{G}_0` on `initState N`**. -/
theorem eventG_initState {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) (n : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    eventG δ β n N 0 (initState N) := by
  have hvalid := isValidState_initState N
  have hσ := sigmaParam_nonneg N
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨hvalid, fun v x ↦ ⟨?_, ?_⟩, fun x u v _ ↦ ⟨?_, ?_, ?_⟩,
    fun u₁ v₁ u₂ v₂ _ _ _ ↦ ?_, fun x u v w ↦ ?_, fun A B x _ _ _ _ ↦ ?_,
    fun A B x hAB hA hB hx ↦ ?_⟩
  · rw [qTraj_zero, one_mul]; exact_mod_cast (card_le_univ (pairNeighbors _ v x)).trans_eq (by simp)
  · have hpair : pairNeighbors (initState N).lastGamma v x = ∅ := by ext; simp
    rw [hpair, card_empty, CharP.cast_eq_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (qTraj_nonneg N _)) hσ)
      (Real.sqrt_nonneg _)
  · rw [qTraj_zero, one_pow, one_mul]
    exact_mod_cast (card_le_univ (setR _ x u v)).trans_eq (by simp)
  · have : setS (initState N) x u v = ∅ := by ext; simp [setS_def]
    rw [this, card_empty, CharP.cast_eq_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (qTraj_nonneg N 0)) (piTraj_nonneg N 0))
      (Real.sqrt_nonneg _)
  · have : setT (initState N) x u v = ∅ := by ext; simp [setT_def]
    rw [this, card_empty, CharP.cast_eq_zero]; simp
  · have : pairNeighbors (initState N).picked u₁ v₁ ∩ pairNeighbors (initState N).picked u₂ v₂ =
        ∅ := by ext; simp
    rw [this, card_empty, CharP.cast_eq_zero]; simp
  · have : setU (initState N) x u v w = ∅ := by ext; simp [setU_def]
    rw [this, card_empty, CharP.cast_eq_zero]; simp
  · rw [qTraj_zero, one_mul]
    exact_mod_cast card_linkEdgesBetween_le_mul (initState N).openEdges A B x
  · have hfilt : (A ×ˢ B).filter (fun p ↦ ({x, p.1, p.2} : Finset (Fin N)) ∈ allTriples N) =
        A ×ˢ B := filter_eq_self.mpr fun ⟨a, b⟩ hp ↦ by
      rcases mem_product.mp hp with ⟨ha, hb⟩
      exact mem_allTriples_iff.mpr (card_tripleEdge_eq_three_iff.mpr
        ⟨fun h ↦ hx (mem_union_left B (h ▸ ha)), fun h ↦ hx (mem_union_right A (h ▸ hb)),
          fun h ↦ disjoint_left.mp hAB ha (h ▸ hb)⟩)
    have hcard : #(linkEdgesBetween (initState N).openEdges A B x) = n * n := by
      rw [initState_openEdges, card_linkEdgesBetween_eq_card_filter_product _ hAB hx, hfilt,
        card_product, hA, hB]
    have hcard_r : (#(linkEdgesBetween (initState N).openEdges A B x) : ℝ) = (n : ℝ) ^ 2 := by
      rw [hcard]; push_cast; ring
    rw [hcard_r, qTraj_zero, one_mul]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _)
      (by rw [mul_one]; exact tauTraj_le_one hδ hN _ 0), le_rfl⟩

theorem measureReal_goodUpTo_zero {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) (n : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (nibbleMeasure N (stepCount β N)).real {traj | goodUpTo δ β n N 0 traj} = 1 := by
  have hae : ∀ᵐ traj ∂(nibbleMeasure N (stepCount β N)), goodUpTo δ β n N 0 traj := by
    filter_upwards [ae_isValidTrajectory_nibbleMeasure N (stepCount β N)] with traj htr
    intro j hj
    have hj0 : j = 0 := Fin.ext (Nat.le_zero.mp hj)
    subst hj0; rw [htr.1]; exact eventG_initState hδ β n hN
  have hc : (nibbleMeasure N (stepCount β N)).real {traj | ¬ goodUpTo δ β n N 0 traj} = 0 := by
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  have hadd := measureReal_add_measureReal_compl (μ := nibbleMeasure N (stepCount β N))
    (s := {traj | goodUpTo δ β n N 0 traj}) (DiscreteMeasurableSpace.forall_measurableSet _)
  have hcompl_eq : ({traj | goodUpTo δ β n N 0 traj}ᶜ : Set _) =
      {traj | ¬ goodUpTo δ β n N 0 traj} := rfl
  rw [probReal_univ, hcompl_eq, hc, add_zero] at hadd
  exact hadd

theorem cond_real_not_goodUpTo_succ_le {δ β : ℝ} {n N i : ℕ} (hi : i < stepCount β N)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ st : NibbleState N, eventG δ β n N i st →
      (stepCoinMeasure N i st).real {z | ¬ eventG δ β n N (i + 1) (coinToNextState st z)} ≤ ε) :
    ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
      {traj | ¬ goodUpTo δ β n N (i + 1) traj} ≤ ε := by
  set μ := nibbleMeasure N (stepCount β N)
  set A : Set (Fin (stepCount β N + 1) → NibbleState N) := {traj | goodUpTo δ β n N i traj}
  have hsub : μ[|A] {traj | ¬ goodUpTo δ β n N (i + 1) traj} ≤
      μ[|A] {traj | ¬ eventG δ β n N (i + 1) (traj ⟨i + 1, by omega⟩)} := by
    rw [cond_apply (DiscreteMeasurableSpace.forall_measurableSet A),
      cond_apply (DiscreteMeasurableSpace.forall_measurableSet A)]
    have hinc : A ∩ {traj | ¬ goodUpTo δ β n N (i + 1) traj} ⊆
        A ∩ {traj | ¬ eventG δ β n N (i + 1) (traj ⟨i + 1, by omega⟩)} :=
      fun traj ⟨hA_tr, hnot⟩ ↦ ⟨hA_tr, fun hg ↦ hnot ((goodUpTo_succ_iff hi).mpr ⟨hA_tr, hg⟩)⟩
    exact mul_le_mul_of_nonneg_left (measure_mono hinc) (by positivity)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) hsub).trans ?_
  exact cond_real_step_le_of_cond_le (B := fun _ st' ↦ ¬ eventG δ β n N (i + 1) st') hi
    (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (fun traj htr _ ↦ (htr : goodUpTo δ β n N i traj) ⟨i, by omega⟩ le_rfl) hε
    (fun st _ hst ↦ hcond st hst)

theorem one_sub_sum_le_measureReal_eventT_and_goodUpTo {δ β : ℝ} {n N : ℕ}
    (h0 : (nibbleMeasure N (stepCount β N)).real {traj | goodUpTo δ β n N 0 traj} = 1)
    (ε_step : Fin (stepCount β N) → ℝ) (ε_T : ℝ)
    (hstep : ∀ i : Fin (stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i.1 traj}]).real
        {traj | ¬ goodUpTo δ β n N (i.1 + 1) traj} ≤ ε_step i)
    (hT : (nibbleMeasure N (stepCount β N)).real
        {traj | ¬ eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
          goodUpTo δ β n N (stepCount β N) traj} ≤ ε_T) :
    1 - (∑ i : Fin (stepCount β N), ε_step i + ε_T) ≤
      (nibbleMeasure N (stepCount β N)).real
        {traj | eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
          goodUpTo δ β n N (stepCount β N) traj} := by
  let μ := nibbleMeasure N (stepCount β N)
  have hgoodI : 1 - ∑ i : Fin (stepCount β N), ε_step i ≤
      μ.real {traj | goodUpTo δ β n N (stepCount β N) traj} := by
    let ε' : ℕ → ℝ := fun k ↦ if hk : k < stepCount β N then ε_step ⟨k, hk⟩ else 0
    suffices hind : ∀ m : ℕ, m ≤ stepCount β N →
        1 - ∑ i ∈ Finset.range m, ε' i ≤ μ.real {traj | goodUpTo δ β n N m traj} by
      convert hind (stepCount β N) le_rfl using 2
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ε', i.2]
    intro m hm
    induction m with
    | zero => simp; linarith [h0]
    | succ k ih =>
      have hkI : k < stepCount β N := Nat.lt_of_succ_le hm
      have hcond_k : μ.real {traj | goodUpTo δ β n N k traj ∧ ¬ goodUpTo δ β n N (k + 1) traj} ≤
          ε' k := by
        have hεk : ε' k = ε_step ⟨k, hkI⟩ := by simp [ε', hkI]
        rw [hεk]
        rcases eq_or_ne (μ {traj | goodUpTo δ β n N k traj}) 0 with hμ0 | hμne
        · have hnull : μ {traj | goodUpTo δ β n N k traj ∧ ¬ goodUpTo δ β n N (k + 1) traj} = 0 :=
            measure_mono_null (fun _ h ↦ h.1) hμ0
          rw [measureReal_def, hnull, ENNReal.toReal_zero]
          exact measureReal_nonneg.trans (hstep ⟨k, hkI⟩)
        · have hmul : ((μ[|{traj | goodUpTo δ β n N k traj}]).real
                {traj | ¬ goodUpTo δ β n N (k + 1) traj}) *
              μ.real {traj | goodUpTo δ β n N k traj} =
              μ.real {traj | goodUpTo δ β n N k traj ∧ ¬ goodUpTo δ β n N (k + 1) traj} := by
            have heq := congrArg ENNReal.toReal (cond_mul_eq_inter
              (DiscreteMeasurableSpace.forall_measurableSet {traj | goodUpTo δ β n N k traj})
              {traj | ¬ goodUpTo δ β n N (k + 1) traj} μ)
            rwa [ENNReal.toReal_mul] at heq
          rw [← hmul]
          exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
            (hstep ⟨k, hkI⟩)
      have hmono : μ.real {traj | goodUpTo δ β n N k traj} ≤
          μ.real {traj | goodUpTo δ β n N (k + 1) traj} +
          μ.real {traj | goodUpTo δ β n N k traj ∧ ¬ goodUpTo δ β n N (k + 1) traj} := by
        have hpart : ({traj | goodUpTo δ β n N k traj} : Set _) ⊆
            {traj | goodUpTo δ β n N (k + 1) traj} ∪
              {traj | goodUpTo δ β n N k traj ∧ ¬ goodUpTo δ β n N (k + 1) traj} :=
          fun traj h ↦ by
            by_cases h1 : goodUpTo δ β n N (k + 1) traj
            · exact Or.inl h1
            · exact Or.inr ⟨h, h1⟩
        exact (measureReal_mono hpart).trans (measureReal_union_le _ _)
      rw [Finset.sum_range_succ]; linarith [ih hkI.le]
  have hpartT : μ.real {traj | goodUpTo δ β n N (stepCount β N) traj} ≤
      μ.real {traj | eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
        goodUpTo δ β n N (stepCount β N) traj} +
      μ.real {traj | ¬ eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
        goodUpTo δ β n N (stepCount β N) traj} := by
    have hsub : ({traj | goodUpTo δ β n N (stepCount β N) traj} : Set _) ⊆
        {traj | eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
          goodUpTo δ β n N (stepCount β N) traj} ∪
        {traj | ¬ eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
          goodUpTo δ β n N (stepCount β N) traj} :=
      fun traj h ↦ by
        by_cases hE : eventT δ β n N (traj (Fin.last (stepCount β N)))
        · exact Or.inl ⟨hE, h⟩
        · exact Or.inr ⟨hE, h⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  dsimp only [μ] at hgoodI hpartT
  linarith

end Events

/-! ### 3. One-Step Stabilization and $\hat{S}_i$-Degree Sum -/

section StabilizationAndSum

/-- Under `IsValidState N st` and `eventP N i st`, every `e ∈ st.openEdges` satisfies
`|\hat{S}_i(e)| \le 6 q_i \pi_i \sqrt{N}`. -/
theorem card_sHat_le {N i : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hP : eventP N i st) {e : Finset (Fin N)}
    (he : e ∈ st.openEdges) :
    (#(sHat st.picked st.openEdges e) : ℝ) ≤
      6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) := by
  have he3 : #e = 3 := mem_allTriples_iff.mp (hst.openEdges_subset he)
  obtain ⟨x, u, v, hxu, hxv, huv, rfl⟩ := card_eq_three.mp he3
  have h1 := (hP x u v he3).2.1
  have h2 := (hP u x v (by rw [tripleEdge_comm12]; exact he3)).2.1
  have h3 := (hP v x u (by rw [tripleEdge_rotate]; exact he3)).2.1
  rw [← tripleEdge_def, sHat_tripleEdge_eq_union_setSHat hst he3]
  have hcard_le : #(setSHat st x u v ∪ setSHat st u x v ∪ setSHat st v x u) ≤
      #(setSHat st x u v) + #(setSHat st u x v) + #(setSHat st v x u) :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_setSHat_eq_card_setS hst.disjoint_picked_openEdges x u v,
    card_setSHat_eq_card_setS hst.disjoint_picked_openEdges u x v,
    card_setSHat_eq_card_setS hst.disjoint_picked_openEdges v x u] at hcard_le
  have hR : (#(setSHat st x u v ∪ setSHat st u x v ∪ setSHat st v x u) : ℝ) ≤
      (#(setS st x u v) : ℝ) + (#(setS st u x v) : ℝ) + (#(setS st v x u) : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- Exact stabilization probability formula for `e ∉ C^1_{i+1} ∪ Y_{i+1}` under
`stepCoinMeasure`. -/
theorem prob_notMem_closedOne_union_y_eq {N i : ℕ} (hN : 3 ≤ N) {st : NibbleState N}
    {e : Finset (Fin N)} (he : e ∈ st.openEdges)
    (hs : (#(sHat st.picked st.openEdges e) : ℝ) ≤
      6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N))) :
    (stepCoinMeasure N i st).real
        {z | e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} =
      (1 - probParam N) ^
        (6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N))) := by
  classical
  let emb : ↥(sHat st.picked st.openEdges e) ↪ ↥st.openEdges ⊕ ↥st.openEdges :=
    ⟨fun f ↦ Sum.inl ⟨f.1, sHat_subset st.picked st.openEdges e f.2⟩,
      fun a b h ↦ by dsimp at h; exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))⟩
  let S_inl : Finset (↥st.openEdges ⊕ ↥st.openEdges) :=
    (sHat st.picked st.openEdges e).attach.map emb
  let K : Finset (↥st.openEdges ⊕ ↥st.openEdges) := insert (Sum.inr ⟨e, he⟩) S_inl
  have hnot_mem : Sum.inr ⟨e, he⟩ ∉ S_inl := by
    simp only [S_inl, mem_map, mem_attach, true_and, not_exists, emb]
    intro f hEq; cases hEq
  have hset : ({z : StepCoin st |
        e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} : Set _) =
      {z : StepCoin st | ∀ j ∈ K, z j = false} := by
    ext z; constructor
    · intro hz j hj
      rw [Set.mem_ofPred_eq, mem_union, not_or] at hz
      rcases mem_insert.mp hj with rfl | hjS
      · exact Bool.eq_false_iff.mpr fun h ↦ hz.2 (mem_yFromCoin_iff.mpr ⟨he, h⟩)
      · rcases mem_map.mp hjS with ⟨f, _, rfl⟩
        exact Bool.eq_false_iff.mpr fun h ↦ hz.1 (mem_closedOne_iff.mpr ⟨he, f.1, mem_inter.mpr
          ⟨f.2, mem_gammaFromCoin_iff.mpr ⟨sHat_subset st.picked st.openEdges e f.2, h⟩⟩⟩)
    · intro hz
      rw [Set.mem_ofPred_eq, mem_union, not_or]
      refine ⟨fun hC1 ↦ ?_, fun hY ↦ ?_⟩
      · rcases (mem_closedOne_iff.mp hC1).2 with ⟨f, hf⟩
        rcases mem_inter.mp hf with ⟨hfS, hfG⟩
        rcases mem_gammaFromCoin_iff.mp hfG with ⟨_, hzG⟩
        have hff := hz (emb ⟨f, hfS⟩)
          (mem_insert_of_mem (mem_map.mpr ⟨⟨f, hfS⟩, mem_attach _ _, rfl⟩))
        change z (Sum.inl ⟨f, _⟩) = false at hff
        rw [hff] at hzG; exact Bool.false_ne_true hzG
      · rcases mem_yFromCoin_iff.mp hY with ⟨_, hzY⟩
        have hff := hz (Sum.inr ⟨e, he⟩) (mem_insert_self _ _)
        rw [hff] at hzY; exact Bool.false_ne_true hzY
  rw [hset, stepCoinMeasure_def, bernoulliPiMeasure_real_forall_false,
    Finset.prod_insert hnot_mem, coe_stepCoinParam_inr hN, Finset.prod_map]
  have hprod_S : ∏ x ∈ (sHat st.picked st.openEdges e).attach,
      (1 - (stepCoinParam N i st (emb x) : ℝ)) =
      (1 - probParam N) ^ #(sHat st.picked st.openEdges e) := by
    trans ∏ _x ∈ (sHat st.picked st.openEdges e).attach, (1 - probParam N)
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      change 1 - (stepCoinParam N i st (Sum.inl ⟨x.1, sHat_subset _ _ _ x.2⟩) : ℝ) = _
      rw [coe_stepCoinParam_inl hN]
    · rw [Finset.prod_const, card_attach]
  rw [hprod_S, mul_comm]
  exact one_sub_pHatParam_mul_pow hN hs

/-- Two-sided interval bound on the one-step survival probability
`ℙ(e ∉ C^1_{i+1} ∪ Y_{i+1}) - q_{i+1} / q_i` for every open triple `e ∈ O_i` under `eventP`. -/
theorem prob_notMem_closedOne_union_y_sub_div_mem_Icc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st →
      ∀ ⦃e : Finset (Fin N)⦄, e ∈ st.openEdges →
        (stepCoinMeasure N i st).real
            {z | e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} -
          qTraj N (i + 1) / qTraj N i ∈
        Set.Icc (-7 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
          (-5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
  obtain ⟨N₀, hN₀⟩ := one_sub_probParam_rpow_six_sub_div_mem_Icc hβ0 hβ1
  refine ⟨max N₀ 3, fun N hN i hi st hst hP e he ↦ ?_⟩
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hs_le : (#(sHat st.picked st.openEdges e) : ℝ) ≤
      6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) := by
    refine (card_sHat_le hst hP he).trans ?_
    have hnn : 0 ≤ 6 * Real.sqrt (N : ℝ) * qTraj N i :=
      mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (qTraj_nonneg N i)
    calc
      6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)
          = (6 * Real.sqrt (N : ℝ) * qTraj N i) * piTraj N i := by ring
      _ ≤ (6 * Real.sqrt (N : ℝ) * qTraj N i) * (piTraj N i + Real.sqrt (sigmaParam N)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hnn
      _ = 6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) := by ring
  rw [prob_notMem_closedOne_union_y_eq hN3 he hs_le]
  exact hN₀ ((le_max_left _ _).trans hN) hi

/-- Double-counting upper bound `\sum_{e ∈ O_i} |\hat{S}_i(e) ∩ J| ≤ 6 q_i \pi_i \sqrt{N} |J|`
for any triple family `J` under `IsValidState` and `eventP`. -/
theorem sum_card_sHat_inter_le {N i : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hP : eventP N i st) (J : Finset (Finset (Fin N))) :
    (∑ e ∈ st.openEdges, (#(sHat st.picked st.openEdges e ∩ J) : ℝ)) ≤
      6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) * (#J : ℝ) := by
  classical
  have hrewrite : (∑ e ∈ st.openEdges, #(sHat st.picked st.openEdges e ∩ J)) =
      ∑ f ∈ J, ∑ e ∈ st.openEdges, if f ∈ sHat st.picked st.openEdges e then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    simp
  have hcast : (∑ e ∈ st.openEdges, (#(sHat st.picked st.openEdges e ∩ J) : ℝ)) =
      ∑ f ∈ J,
        (∑ e ∈ st.openEdges, if f ∈ sHat st.picked st.openEdges e then (1 : ℝ) else 0) := by
    exact_mod_cast hrewrite
  rw [hcast]
  refine (Finset.sum_le_sum fun f _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  by_cases hf : f ∈ st.openEdges
  · have hswap :
        (∑ e ∈ st.openEdges, if f ∈ sHat st.picked st.openEdges e then (1 : ℝ) else 0) =
          (#(sHat st.picked st.openEdges f) : ℝ) := by
      have hcongr : (∑ e ∈ st.openEdges, if f ∈ sHat st.picked st.openEdges e then 1 else 0) =
          #(sHat st.picked st.openEdges f) := by
        rw [← Finset.card_filter, Finset.filter_congr (fun e he ↦ mem_sHat_comm he hf),
          Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (sHat_subset st.picked st.openEdges f)]
      exact_mod_cast hcongr
    rw [hswap]; exact card_sHat_le hst hP hf
  · have hzero :
        (∑ e ∈ st.openEdges, if f ∈ sHat st.picked st.openEdges e then (1 : ℝ) else 0) =
          (0 : ℝ) := Finset.sum_eq_zero fun e _ ↦ by
      have hnot : f ∉ sHat st.picked st.openEdges e :=
        fun hmem ↦ hf (sHat_subset st.picked st.openEdges e hmem)
      simp [hnot]
    rw [hzero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (qTraj_nonneg N i))
      (piTraj_nonneg N i)) (Real.sqrt_nonneg _)

end StabilizationAndSum

/-! ### 4. Erratum Counterexample to Unconditional Subset Degree Event $\mathcal{N}_1^+$ -/

section NPlusErratum

/-- Unrestricted subset codegree event `\mathcal{N}_i^+` requiring
`|N_{\Gamma_i}(vx) ∩ A| ≤ p |A| (1 + N^{1/4 + β})` for *all* vertex subsets `A ⊆ Fin N`. -/
def eventNPlusOrig (β : ℝ) (N : ℕ) (st : NibbleState N) : Prop :=
  ∀ (A : Finset (Fin N)) (v x : Fin N),
    (#(pairNeighbors st.lastGamma v x ∩ A) : ℝ) ≤
      probParam N * (#A : ℝ) * (1 + (N : ℝ) ^ (1 / 4 + β))

theorem eventNPlusOrig_def (β : ℝ) (N : ℕ) (st : NibbleState N) :
    eventNPlusOrig β N st =
      (∀ (A : Finset (Fin N)) (v x : Fin N),
        (#(pairNeighbors st.lastGamma v x ∩ A) : ℝ) ≤
          probParam N * (#A : ℝ) * (1 + (N : ℝ) ^ (1 / 4 + β))) := rfl

/-- Whenever `probParam N * (1 + N ^ (1 / 4 + β)) < 1` and `st.lastGamma ⊆ allTriples N`,
`eventNPlusOrig β N st` holds if and only if `st.lastGamma = ∅`. -/
theorem eventNPlusOrig_iff_lastGamma_eq_empty {β : ℝ} {N : ℕ} {st : NibbleState N}
    (hsub : st.lastGamma ⊆ allTriples N)
    (hlt : probParam N * (1 + (N : ℝ) ^ (1 / 4 + β)) < 1) :
    eventNPlusOrig β N st ↔ st.lastGamma = ∅ := by
  constructor
  · intro horig
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, x, w, hvx, hvw, hxw, rfl⟩ := card_eq_three.mp (mem_allTriples_iff.mp (hsub he))
    have hmem : w ∈ pairNeighbors st.lastGamma v x ∩ ({w} : Finset (Fin N)) :=
      mem_inter.mpr ⟨mem_pairNeighbors_iff.mpr ⟨hvx, hvw.symm, hxw.symm, he⟩,
        mem_singleton_self w⟩
    have h1 : (1 : ℝ) ≤ (#(pairNeighbors st.lastGamma v x ∩ ({w} : Finset (Fin N))) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨w, hmem⟩
    have h2 := horig {w} v x
    simp only [card_singleton, Nat.cast_one, mul_one] at h2
    linarith
  · rintro heq A v x
    have hpair : pairNeighbors st.lastGamma v x ∩ A = ∅ := by ext; simp [heq]
    rw [hpair, card_empty, CharP.cast_eq_zero]
    exact mul_nonneg (mul_nonneg (probParam_nonneg N) (Nat.cast_nonneg _)) (by positivity)

private theorem probParam_mul_one_add_rpow_lt_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    {N : ℕ} (hN : 32 ≤ N) :
    probParam N * (1 + (N : ℝ) ^ (1 / 4 + β)) < 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hσ_lt : sigmaParam N < 1 := sigmaParam_lt_one (by omega)
  have hrpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 + β) :=
    Real.one_le_rpow hN1 (by linarith)
  have hsum : 1 + (N : ℝ) ^ (1 / 4 + β) ≤ 2 * (N : ℝ) ^ (1 / 4 + β) := by linarith
  have hdiv_rpow : (N : ℝ) ^ (1 / 4 + β) / Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (-6 / 25 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [betaZero_def ▸ hβ1])
  have hpow_gt : (2 : ℝ) < (N : ℝ) ^ (6 / 25 : ℝ) := by
    have hpow25 : (2 : ℝ) ^ 25 < (N : ℝ) ^ 6 := by
      have h32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1 : (2 : ℝ) ^ 25 < (32 : ℝ) ^ 6 := by norm_num
      exact h1.trans_le (pow_le_pow_left₀ (by norm_num) h32 6)
    have hp : (2 : ℝ) ^ 25 < ((N : ℝ) ^ (6 / 25 : ℝ)) ^ 25 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (6 / 25 : ℝ)) 25, ← Real.rpow_mul hN_pos.le]
      norm_num; exact_mod_cast hpow25
    by_contra hle; push Not at hle
    exact absurd (hp.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hle 25))
      (lt_irrefl _)
  have hinv_lt : (2 : ℝ) * (N : ℝ) ^ (-6 / 25 : ℝ) < 1 := by
    rw [show (-6 / 25 : ℝ) = -(6 / 25 : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
      mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    linarith
  have h1 : probParam N * (1 + (N : ℝ) ^ (1 / 4 + β)) ≤
      sigmaParam N * (2 * (N : ℝ) ^ (-6 / 25 : ℝ)) := by
    rw [probParam_def, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _)).trans
        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv_rpow zero_le_two))
      (sigmaParam_nonneg N)
  have h2 : sigmaParam N * (2 * (N : ℝ) ^ (-6 / 25 : ℝ)) < 1 * 1 :=
    mul_lt_mul' hσ_lt.le hinv_lt (by positivity) zero_lt_one
  linarith

/-- Exact probability `(1 - p)^{\binom{N}{3}}` of original `\mathcal{N}_1^+` at step `1`. -/
theorem prob_eventNPlusOrig_step_one_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    {N I : ℕ} (hN : 32 ≤ N) (hI : 1 ≤ I) :
    (nibbleMeasure N I).real {traj | eventNPlusOrig β N (traj ⟨1, Nat.lt_succ_of_le hI⟩)} =
      (1 - probParam N) ^ (N.choose 3) := by
  classical
  have hpre : ({traj : Fin (I + 1) → NibbleState N |
        eventNPlusOrig β N (traj ⟨1, Nat.lt_succ_of_le hI⟩)} : Set _) =
      prefixProj hI ⁻¹' {traj₁ : Fin 2 → NibbleState N | eventNPlusOrig β N (traj₁ 1)} := by
    ext traj; rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet _),
    map_prefixProj_nibbleMeasure hI, ← measureReal_def,
    ← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
    integral_nibbleMeasure_succ, nibbleMeasure_def, nibblePMF_zero, integral_toMeasure_fintype]
  have hpure : ∀ pref : Fin 1 → NibbleState N,
      (PMF.pure (fun _ : Fin 1 ↦ initState N) pref).toReal *
          ∫ z, ({traj₁ : Fin 2 → NibbleState N | eventNPlusOrig β N (traj₁ 1)} : Set _).indicator 1
            (Fin.snoc (α := fun _ ↦ NibbleState N) pref
              (coinToNextState (pref (Fin.last 0)) z))
            ∂(stepCoinMeasure N 0 (pref (Fin.last 0))) =
        if pref = fun _ ↦ initState N then
          (stepCoinMeasure N 0 (initState N)).real
            {z | eventNPlusOrig β N (coinToNextState (initState N) z)}
        else 0 := fun pref ↦ by
    by_cases hp : pref = fun _ ↦ initState N
    · subst hp
      simp only [↓reduceIte]
      rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Fin.last_zero,
        ← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have hsnoc1 : Fin.snoc (α := fun _ ↦ NibbleState N) (fun _ : Fin 1 ↦ initState N)
          (coinToNextState (initState N) z) 1 =
          coinToNextState (initState N) z :=
        Fin.snoc_last (α := fun _ ↦ NibbleState N) _ _
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hsnoc1]
    · simp [PMF.pure_apply_of_ne _ _ hp, hp]
  simp_rw [hpure]
  rw [Finset.sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]
  have hlt := probParam_mul_one_add_rpow_lt_one hβ0 hβ1 hN
  have hsub_init : ∀ z : StepCoin (initState N),
      (coinToNextState (initState N) z).lastGamma ⊆ allTriples N := fun z ↦ by
    rw [coinToNextState_lastGamma, ← initState_openEdges N]
    exact gammaFromCoin_subset (initState N) z
  have hset : ({z : StepCoin (initState N) |
        eventNPlusOrig β N (coinToNextState (initState N) z)} : Set _) =
      {z | ∀ j ∈ (Finset.univ.map ⟨fun e : ↥(initState N).openEdges ↦ Sum.inl e,
        Sum.inl_injective⟩ :
        Finset (↥(initState N).openEdges ⊕ ↥(initState N).openEdges)), z j = false} := by
    ext z; constructor
    · intro hz j hj
      have hemp := (eventNPlusOrig_iff_lastGamma_eq_empty (hsub_init z) hlt).mp hz
      rw [coinToNextState_lastGamma, eq_empty_iff_forall_notMem] at hemp
      rcases mem_map.mp hj with ⟨e, _, rfl⟩
      exact Bool.eq_false_iff.mpr fun ht ↦ hemp e.1 (mem_gammaFromCoin_iff.mpr ⟨e.2, ht⟩)
    · intro hz
      refine (eventNPlusOrig_iff_lastGamma_eq_empty (hsub_init z) hlt).mpr ?_
      rw [coinToNextState_lastGamma, eq_empty_iff_forall_notMem]
      intro e heG
      rcases mem_gammaFromCoin_iff.mp heG with ⟨heO, ht⟩
      have hff := hz (Sum.inl ⟨e, heO⟩) (mem_map.mpr ⟨⟨e, heO⟩, mem_univ _, rfl⟩)
      rw [hff] at ht; exact Bool.false_ne_true ht
  rw [hset, stepCoinMeasure_def, bernoulliPiMeasure_real_forall_false,
    Finset.prod_map, Finset.prod_eq_pow_card (b := 1 - probParam N)]
  · rw [Finset.card_univ, Fintype.card_coe, initState_openEdges, card_allTriples]
  · intro e _
    change 1 - (stepCoinParam N 0 (initState N) (Sum.inl e) : ℝ) = 1 - probParam N
    rw [coe_stepCoinParam_inl (by omega : 3 ≤ N)]

/-- For every `β ∈ [0, β_0]`, the probability of original `\mathcal{N}_1^+` at step `1` tends to
`0` exponentially fast as `N → ∞`. -/
theorem tendsto_prob_eventNPlusOrig_step_one_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) :
    Filter.Tendsto
      (fun N : ℕ ↦ (nibbleMeasure N (stepCount β N)).real
        {traj | eventNPlusOrig β N
          (traj ⟨min 1 (stepCount β N), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)})
      Filter.atTop (nhds 0) := by
  have hexp_bound : ∀ N : ℕ, 32 ≤ N →
      (nibbleMeasure N (stepCount β N)).real
        {traj | eventNPlusOrig β N
          (traj ⟨min 1 (stepCount β N), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)} ≤
        Real.exp (-(N : ℝ) / 96) := fun N hN ↦ by
    have hI : 1 ≤ stepCount β N := stepCount_pos β (by omega)
    have hmin : (⟨min 1 (stepCount β N), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (stepCount β N + 1)) = ⟨1, Nat.lt_succ_of_le hI⟩ := by
      ext; exact min_eq_left hI
    simp_rw [hmin]
    rw [prob_eventNPlusOrig_step_one_eq hβ0 hβ1 hN hI]
    have h1p : 0 ≤ 1 - probParam N := sub_nonneg.mpr (probParam_le_one (by omega))
    have hle_exp : 1 - probParam N ≤ Real.exp (-probParam N) := by
      have h := Real.add_one_le_exp (-probParam N); linarith
    have hp_exp : (1 - probParam N) ^ (N.choose 3) ≤
        Real.exp (-probParam N * (N.choose 3 : ℝ)) := by
      have hpow := pow_le_pow_left₀ h1p hle_exp (N.choose 3)
      rwa [← Real.exp_nat_mul, mul_comm] at hpow
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hsq : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos]; ring
      linarith
    have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
      calc (Real.log (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_nn hlog_le 2
        _ = 4 * (N : ℝ) := by rw [mul_pow, Real.sq_sqrt hN_pos.le]; ring
    have hchoose : (N : ℝ) ^ 3 / 24 ≤ (N.choose 3 : ℝ) := by
      have hnat : N * (N - 1) * (N - 2) = 6 * N.choose 3 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose N 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
          show Nat.factorial 3 = 6 by decide] at h
        nlinarith [show N - 0 = N from Nat.sub_zero N]
      have hcast : (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) = 6 * (N.choose 3 : ℝ) := by
        have h1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
        have h2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
        rw [← h1, ← h2]; exact_mod_cast hnat
      have hl1 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 2 ≤ N)]
      have hl2 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 := by
        linarith [show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 4 ≤ N)]
      have hprod : (N : ℝ) * ((N : ℝ) / 2) * ((N : ℝ) / 2) ≤ 6 * (N.choose 3 : ℝ) := by
        rw [← hcast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hl1 hN_pos.le) hl2
          (by positivity) (by positivity)
      linarith
    have hprod_ge : (N : ℝ) / 96 ≤ probParam N * (N.choose 3 : ℝ) := by
      rw [probParam_eq_inv_sqrt_mul_sq_log]
      have hden : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
          4 * (N : ℝ) * Real.sqrt (N : ℝ) := by
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      have hlog_pos : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
      have hp_ge : 1 / (4 * (N : ℝ) * Real.sqrt (N : ℝ)) ≤
          1 / (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith⟩
      have hstep : (N : ℝ) / 96 ≤
          (1 / (4 * (N : ℝ) * Real.sqrt (N : ℝ))) * ((N : ℝ) ^ 3 / 24) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        calc (N : ℝ) / 96 * (4 * (N : ℝ) * Real.sqrt (N : ℝ))
            = (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) / 24 := by ring
          _ ≤ (N : ℝ) ^ 2 * (N : ℝ) / 24 := by gcongr
          _ = (N : ℝ) ^ 3 / 24 := by ring
      exact hstep.trans (mul_le_mul hp_ge hchoose (by positivity) (by positivity))
    exact hp_exp.trans (Real.exp_le_exp.mpr (by linarith))
  have hlin : Filter.Tendsto (fun N : ℕ ↦ -(N : ℝ) / 96) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atBot_div_const
      (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp hlin) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨32, hexp_bound⟩)

end NPlusErratum

end Papers.arxiv_2504_06076
