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

public import Papers.arxiv_2504_06076.Process

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Trajectory Conditional Bridge, Pair Neighborhoods, and One-Step Bound for $\mathcal{N}_{i+1}$

This module formalizes, in Lean with standard axioms, the valid-trajectory conditional probability
bridge, cumulative picked pair-degree invariant, unordered pair-set neighborhoods, independent
block-coordinate observables on `StepCoin`, asymptotic tail helpers, and the Section 7.1 one-step
high-probability bound on $\neg \mathcal{N}_{i+1}$ for Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Trajectory bridge & cumulative pair-degree invariant**:
  `cond_real_step_le_of_validTrajectory`, `card_pairNeighbors_picked_le_of_goodUpTo`,
  `StepGoodState`, `stepGoodState_def`, `stepGoodState_of_goodUpTo`.
- **Unordered pair neighborhoods**:
  `pairSetNeighbors`, `pairSetNeighbors_def`, `mem_pairSetNeighbors_iff`, `pairSetNeighbors_mono`,
  `pairSetNeighbors_pair_eq_pairNeighbors`, `pairSetNeighbors_pair`.
- **Independent block observables & asymptotic helpers**:
  `iIndepFun_comp_disjoint_coords_bernoulli`, `eventually_exp_neg_rpow_le_rpow_neg`,
  `eventually_exp_neg_log_rpow_le_rpow_neg`, `eventually_one_le_sigmaParam_mul_sqrt`,
  `eventually_log_rpow_le_rpow`.
- **Section 7.1 (`¬ eventN`)**:
  `stepCoin_not_eventN_le`, `stepCoin_not_eventN_le_rpow`, `cond_real_not_eventN_le`,
  `cond_real_not_eventN_le_rpow`.

## Source correspondence

- Section 5 (`main.tex` lines 486–505, 562–566): `StepGoodState`,
  `cond_real_step_le_of_validTrajectory`.
- Section 7.1 (`main.tex` lines 657–723): `stepCoin_not_eventN_le`, `cond_real_not_eventN_le`.

## Formalization Notes

None. (In `main.tex` line 774, the binomial expansion of
`(q_{i+1}/q_i - 5 \sigma^{3/2} q_i)^2` omitted the factor `2` on the middle cross term and wrote
`- 5 q_{i+1} q_i^2 \sigma^{3/2} N` instead of `- 10 q_{i+1} q_i^2 \sigma^{3/2} N`, making the
stated intermediate bound stronger than needed while the final expectation bound
`q_{i+1}^2 N - 4 q_i^3 \sigma^{3/2} N` holds cleanly.)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Valid-Trajectory Conditional Bridge & Cumulative Pair-Degree Bound -/

section BridgeAndDegree

/-- **Valid-trajectory one-step conditional probability bridge**: if an event `A` depends only on
prefix states `j ≤ i` and implies `P_st (traj ⟨i, ...⟩)` on every valid trajectory in
`(nibblePMF N I).support`, and every valid state satisfying `P_st` has conditional coin probability
at most `ε ≥ 0` for `B st (coinToNextState st z)`, then both the joint intersection probability
and the conditional probability under `A` are at most `ε`. -/
theorem cond_real_step_le_of_validTrajectory {N I i : ℕ} (hi : i < I)
    {A : Set (Fin (I + 1) → NibbleState N)}
    (hA : ∀ traj₁ traj₂ : Fin (I + 1) → NibbleState N,
      (∀ j : Fin (I + 1), j.1 ≤ i → traj₁ j = traj₂ j) → (traj₁ ∈ A ↔ traj₂ ∈ A))
    {P_st : NibbleState N → Prop}
    (hP : ∀ traj : Fin (I + 1) → NibbleState N,
      IsValidTrajectory N I traj → traj ∈ A → P_st (traj ⟨i, by omega⟩))
    {B : NibbleState N → NibbleState N → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ st : NibbleState N, IsValidState N st → P_st st →
      (stepCoinMeasure N i st).real {z | B st (coinToNextState st z)} ≤ ε) :
    ((nibbleMeasure N I).real
        {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤
      ε * (nibbleMeasure N I).real A ∧
    (nibbleMeasure N I).real
        {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤ ε) ∧
    ((nibbleMeasure N I)[|A]).real
      {traj | B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤ ε := by
  classical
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
        nibbleMeasure_def, integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun traj _ ↦ ?_
      rw [smul_eq_mul, measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp_rw [hpt]
    have hA_sum : (nibbleMeasure N I).real A = ∑ traj : Fin (I + 1) → NibbleState N,
        (nibblePMF N I traj).toReal * A.indicator 1 traj := by
      rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet A),
        nibbleMeasure_def, integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun traj _ ↦ ?_
      rw [smul_eq_mul, measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [hA_sum, Finset.sum_comm]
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
      have htr_val : IsValidTrajectory N I traj := isValidTrajectory_of_mem_support_nibblePMF hsupp
      have hval : IsValidState N (traj ⟨i, by omega⟩) := htr_val.2.1 ⟨i, by omega⟩
      rw [mul_comm ε _]
      exact mul_le_mul_of_nonneg_left (hcond _ hval (hP traj htr_val htrA)) measureReal_nonneg
  have hle : (nibbleMeasure N I).real
        {traj | traj ∈ A ∧ B (traj ⟨i, by omega⟩) (traj ⟨i + 1, by omega⟩)} ≤ ε :=
    hmain.trans (mul_le_of_le_one_right hε measureReal_le_one)
  refine ⟨⟨hmain, hle⟩, ?_⟩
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
    exact le_of_mul_le_mul_right (hmul.trans_le hmain) hA_pos

private theorem pairNeighbors_union {V : Type*} [DecidableEq V]
    (F₁ F₂ : Finset (Finset V)) (u v : V) :
    pairNeighbors (F₁ ∪ F₂) u v = pairNeighbors F₁ u v ∪ pairNeighbors F₂ u v := by
  ext w; simp only [mem_union, mem_pairNeighbors_iff, mem_union]; tauto

/-- Cumulative pair-degree invariant on `picked` along any valid trajectory satisfying
`goodUpTo δ β n N i traj`: for every `u, v : Fin N`, `|N_{E_i}(uv)| ≤ 2 π_i √N`. -/
theorem card_pairNeighbors_picked_le_of_goodUpTo {δ β : ℝ} {n N i : ℕ}
    (hi : i ≤ stepCount β N)
    {traj : Fin (stepCount β N + 1) → NibbleState N}
    (htraj : IsValidTrajectory N (stepCount β N) traj)
    (hgood : goodUpTo δ β n N i traj) (u v : Fin N) :
    (#(pairNeighbors (traj ⟨i, by omega⟩).picked u v) : ℝ) ≤
      2 * piTraj N i * Real.sqrt (N : ℝ) := by
  induction i with
  | zero =>
    have h0 : (traj ⟨0, by omega⟩).picked = ∅ := by
      have htr0 : (⟨0, by omega⟩ : Fin (stepCount β N + 1)) = 0 := by ext; rfl
      rw [htr0, htraj.1, initState_picked]
    have hpn : pairNeighbors (traj ⟨0, by omega⟩).picked u v = ∅ := by
      rw [h0]; ext; simp
    rw [hpn, card_empty, CharP.cast_eq_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (piTraj_nonneg N 0)) (Real.sqrt_nonneg _)
  | succ k ih =>
    have hk_le : k ≤ stepCount β N := by omega
    have hgood_k : goodUpTo δ β n N k traj := fun j hj ↦ hgood j (Nat.le_succ_of_le hj)
    have ih_k := ih hk_le hgood_k
    let kFin : Fin (stepCount β N) := ⟨k, by omega⟩
    have hstep := htraj.2.2 kFin
    have hcast_eq : kFin.castSucc = ⟨k, by omega⟩ := by ext; rfl
    have hsucc_eq : kFin.succ = ⟨k + 1, by omega⟩ := by ext; rfl
    have hpicked_eq : (traj ⟨k + 1, by omega⟩).picked =
        (traj ⟨k, by omega⟩).picked ∪ (traj ⟨k + 1, by omega⟩).lastGamma := by
      have h1 := hstep.2.2
      rw [hcast_eq, hsucc_eq] at h1
      conv_lhs =>
        rw [h1, nextState_picked, inter_eq_left.mpr (by rw [← hcast_eq, ← hsucc_eq]; exact hstep.1)]
    have hcard_union : (#(pairNeighbors (traj ⟨k + 1, by omega⟩).picked u v) : ℝ) ≤
        (#(pairNeighbors (traj ⟨k, by omega⟩).picked u v) : ℝ) +
          (#(pairNeighbors (traj ⟨k + 1, by omega⟩).lastGamma u v) : ℝ) := by
      rw [hpicked_eq, pairNeighbors_union]
      exact_mod_cast card_union_le _ _
    have hevN : eventN N (k + 1) (traj ⟨k + 1, by omega⟩) :=
      (hgood ⟨k + 1, by omega⟩ le_rfl).2.1
    have hgam := (hevN u v).2
    simp only [Nat.add_sub_cancel] at hgam
    calc
      (#(pairNeighbors (traj ⟨k + 1, by omega⟩).picked u v) : ℝ)
        ≤ (#(pairNeighbors (traj ⟨k, by omega⟩).picked u v) : ℝ) +
            (#(pairNeighbors (traj ⟨k + 1, by omega⟩).lastGamma u v) : ℝ) := hcard_union
      _ ≤ 2 * piTraj N k * Real.sqrt (N : ℝ) +
            2 * qTraj N k * sigmaParam N * Real.sqrt (N : ℝ) := add_le_add ih_k hgam
      _ = 2 * (piTraj N k + sigmaParam N * qTraj N k) * Real.sqrt (N : ℝ) := by ring
      _ = 2 * piTraj N (k + 1) * Real.sqrt (N : ℝ) := by rw [piTraj_succ]

/-- Bundled step-`i` good state invariant combining `eventG δ β n N i st` with the cumulative
picked pair-codegree bound `|N_{E_i}(uv)| ≤ 2 π_i √N`. -/
def StepGoodState (δ β : ℝ) (n N i : ℕ) (st : NibbleState N) : Prop :=
  eventG δ β n N i st ∧
    ∀ u v : Fin N, (#(pairNeighbors st.picked u v) : ℝ) ≤ 2 * piTraj N i * Real.sqrt (N : ℝ)

theorem stepGoodState_def (δ β : ℝ) (n N i : ℕ) (st : NibbleState N) :
    StepGoodState δ β n N i st =
      (eventG δ β n N i st ∧
        ∀ u v : Fin N, (#(pairNeighbors st.picked u v) : ℝ) ≤
          2 * piTraj N i * Real.sqrt (N : ℝ)) := rfl

theorem stepGoodState_of_goodUpTo {δ β : ℝ} {n N i : ℕ}
    (hi : i ≤ stepCount β N) {traj : Fin (stepCount β N + 1) → NibbleState N}
    (htraj : IsValidTrajectory N (stepCount β N) traj)
    (hgood : goodUpTo δ β n N i traj) :
    StepGoodState δ β n N i (traj ⟨i, by omega⟩) :=
  ⟨hgood ⟨i, by omega⟩ le_rfl,
    card_pairNeighbors_picked_le_of_goodUpTo hi htraj hgood⟩

/-- Unordered-pair neighborhood `{w | w ∉ P ∧ insert w P ∈ F}` of a finite vertex set `P`. -/
def pairSetNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (P : Finset V) : Finset V :=
  Finset.univ.filter (fun w ↦ w ∉ P ∧ insert w P ∈ F)

/-- Definitional unfolding of `pairSetNeighbors`. -/
theorem pairSetNeighbors_def {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (P : Finset V) :
    pairSetNeighbors F P = Finset.univ.filter (fun w ↦ w ∉ P ∧ insert w P ∈ F) := rfl

/-- Membership characterization for `pairSetNeighbors F P`. -/
@[simp, grind =]
theorem mem_pairSetNeighbors_iff {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {P : Finset V} {w : V} :
    w ∈ pairSetNeighbors F P ↔ w ∉ P ∧ insert w P ∈ F := by
  simp [pairSetNeighbors_def]

/-- Monotonicity of `pairSetNeighbors` in the edge family `F`. -/
theorem pairSetNeighbors_mono {V : Type*} [Fintype V] [DecidableEq V]
    {F₁ F₂ : Finset (Finset V)} (h : F₁ ⊆ F₂) (P : Finset V) :
    pairSetNeighbors F₁ P ⊆ pairSetNeighbors F₂ P := fun _ hw ↦ by
  rcases mem_pairSetNeighbors_iff.mp hw with ⟨h1, h2⟩
  exact mem_pairSetNeighbors_iff.mpr ⟨h1, h h2⟩

/-- For any distinct vertices `u ≠ v`, `pairSetNeighbors F {u, v}` equals `pairNeighbors F u v`. -/
theorem pairSetNeighbors_pair_eq_pairNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) {u v : V} (huv : u ≠ v) :
    pairSetNeighbors F {u, v} = pairNeighbors F u v := by
  ext w
  simp only [mem_pairSetNeighbors_iff, mem_pairNeighbors_iff, mem_insert, mem_singleton, not_or]
  have hins : insert w ({u, v} : Finset V) = {u, v, w} := by ext; simp; tauto
  rw [hins]; exact ⟨fun ⟨⟨hwu, hwv⟩, hF⟩ ↦ ⟨huv, hwu, hwv, hF⟩,
    fun ⟨_, hwu, hwv, hF⟩ ↦ ⟨⟨hwu, hwv⟩, hF⟩⟩

/-- Alias of `pairSetNeighbors_pair_eq_pairNeighbors`. -/
alias pairSetNeighbors_pair := pairSetNeighbors_pair_eq_pairNeighbors

end BridgeAndDegree

/-! ### 2. Independent Block Observables & Analytic Helpers -/

section Helpers

/-- Any collection of functions depending on pairwise disjoint finite coordinate blocks under
`bernoulliPiMeasure p` forms a mutually independent family. -/
theorem iIndepFun_comp_disjoint_coords_bernoulli {J ι : Type*} [Fintype J]
    (p : J → unitInterval) {s : Finset ι} (S : ι → Finset J)
    (hdisj : (s : Set ι).PairwiseDisjoint S) (f : ι → (J → Bool) → ℝ)
    (hf : ∀ α ∈ s, ∀ z z' : J → Bool, (∀ j ∈ S α, z j = z' j) → f α z = f α z') :
    iIndepFun (fun (α : ↥s) z ↦ f α.1 z) (bernoulliPiMeasure p) := by
  classical
  have hpi := iIndepFun_eval_bernoulliPiMeasure p
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro K sets _hsets
  suffices hmain : ∀ (T : Finset ↥s) (sets' : ↥s → Set (J → Bool)),
      (∀ a ∈ T, ∃ U : Set ℝ, f a.1 ⁻¹' U = sets' a) →
      (bernoulliPiMeasure p) (⋂ a ∈ T, sets' a) = ∏ a ∈ T, (bernoulliPiMeasure p) (sets' a) by
    refine hmain K (fun a ↦ (fun z ↦ f a.1 z) ⁻¹' sets a) fun a _ ↦ ⟨sets a, rfl⟩
  intro T sets' hsets'
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T₀ haT ih =>
    have hST_disj : Disjoint (S a.1) (T₀.biUnion fun b ↦ S b.1) := by
      rw [disjoint_biUnion_right]
      intro b hbT
      have hne : a.1 ≠ b.1 := fun heq ↦ haT (Subtype.ext heq ▸ hbT)
      exact hdisj a.2 b.2 hne
    have hInd_ab := hpi.indepFun_finset (S a.1) (T₀.biUnion fun b ↦ S b.1) hST_disj
      fun _ ↦ measurable_pi_apply _
    let g₁ : (↥(S a.1) → Bool) → Bool := fun u ↦
      decide ((fun j ↦ if hj : j ∈ S a.1 then u ⟨j, hj⟩ else false) ∈ sets' a)
    let g₂ : (↥(T₀.biUnion fun b ↦ S b.1) → Bool) → Bool := fun u ↦
      decide ((fun j ↦ if hj : j ∈ T₀.biUnion fun b ↦ S b.1 then u ⟨j, hj⟩ else false) ∈
        (⋂ b ∈ T₀, sets' b))
    have hmem_a : ∀ z : J → Bool, z ∈ sets' a ↔
        (fun j ↦ if hj : j ∈ S a.1 then z j else false) ∈ sets' a := fun z ↦ by
      obtain ⟨U, hU⟩ := hsets' a (mem_insert_self a T₀)
      rw [← hU, Set.mem_preimage, Set.mem_preimage]
      have heq := hf a.1 a.2 z (fun j ↦ if hj : j ∈ S a.1 then z j else false)
        fun j hj ↦ by simp [hj]
      rw [heq]
    have hmem_T₀ : ∀ z : J → Bool, z ∈ (⋂ b ∈ T₀, sets' b) ↔
        (fun j ↦ if hj : j ∈ T₀.biUnion fun b ↦ S b.1 then z j else false) ∈
          (⋂ b ∈ T₀, sets' b) := fun z ↦ by
      simp only [Set.mem_iInter]
      refine forall₂_congr fun b hb ↦ ?_
      obtain ⟨U, hU⟩ := hsets' b (mem_insert_of_mem hb)
      rw [← hU, Set.mem_preimage, Set.mem_preimage]
      have heq := hf b.1 b.2 z
        (fun j ↦ if hj : j ∈ T₀.biUnion fun c ↦ S c.1 then z j else false)
        fun j hj ↦ by
          have hm : j ∈ T₀.biUnion fun c ↦ S c.1 := mem_biUnion.mpr ⟨b, hb, hj⟩
          simp [hm]
      rw [heq]
    have hcomp_indep : IndepFun (fun (z : J → Bool) ↦ g₁ (fun i ↦ z i.1))
        (fun (z : J → Bool) ↦ g₂ (fun i ↦ z i.1)) (bernoulliPiMeasure p) := by
      change IndepFun (g₁ ∘ fun (z : J → Bool) (i : ↥(S a.1)) ↦ z i.1)
        (g₂ ∘ fun (z : J → Bool) (i : ↥(T₀.biUnion fun b ↦ S b.1)) ↦ z i.1)
        (bernoulliPiMeasure p)
      exact hInd_ab.comp Measurable.of_discrete Measurable.of_discrete
    have hpre1 : sets' a = (fun (z : J → Bool) ↦ g₁ (fun i ↦ z i.1)) ⁻¹' {true} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, g₁, decide_eq_true_eq]
      exact hmem_a z
    have hpre2 : (⋂ b ∈ T₀, sets' b) =
        (fun (z : J → Bool) ↦ g₂ (fun i ↦ z i.1)) ⁻¹' {true} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, g₂, decide_eq_true_eq]
      exact hmem_T₀ z
    have hinter_eq : (⋂ b ∈ insert a T₀, sets' b) = sets' a ∩ (⋂ b ∈ T₀, sets' b) := by
      ext z; simp [Finset.mem_insert]
    rw [hinter_eq, Finset.prod_insert haT, hpre1, hpre2]
    have hm1 : MeasurableSet[(inferInstance : MeasurableSpace Bool).comap
        (fun (z : J → Bool) ↦ g₁ (fun i ↦ z i.1))]
        ((fun (z : J → Bool) ↦ g₁ (fun i ↦ z i.1)) ⁻¹' {true}) :=
      ⟨{true}, measurableSet_singleton true, rfl⟩
    have hm2 : MeasurableSet[(inferInstance : MeasurableSpace Bool).comap
        (fun (z : J → Bool) ↦ g₂ (fun i ↦ z i.1))]
        ((fun (z : J → Bool) ↦ g₂ (fun i ↦ z i.1)) ⁻¹' {true}) :=
      ⟨{true}, measurableSet_singleton true, rfl⟩
    rw [hcomp_indep.meas_inter hm1 hm2, ← hpre1, ← hpre2,
      ih fun b hb ↦ hsets' b (mem_insert_of_mem hb)]

/-- Asymptotic domination: for any `c > 0`, `a > 0`, and `K : ℕ`, once `N` is sufficiently large,
`exp (- c * N ^ a) ≤ (N : ℝ) ^ (-(K : ℝ))`. -/
theorem eventually_exp_neg_rpow_le_rpow_neg {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      Real.exp (-c * (N : ℝ) ^ a) ≤ (N : ℝ) ^ (-(K : ℝ)) := by
  have h_little : (fun x : ℝ ↦ x ^ (K : ℝ)) =o[Filter.atTop]
      fun x : ℝ ↦ Real.exp (c * x ^ a) := by
    have h1 := (isLittleO_rpow_exp_pos_mul_atTop ((K : ℝ) / a) hc).comp_tendsto
      (tendsto_rpow_atTop ha)
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩) (Filter.Eventually.of_forall
      fun _ ↦ rfl)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ ha.ne']
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h_little.bound zero_lt_one)
  refine ⟨Nat.ceil X₀ + 2, fun N hN ↦ ?_⟩
  have hNX : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : Nat.ceil X₀ ≤ N))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbd := hX₀ (N : ℝ) hNX
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hbd
  rw [Real.rpow_neg hNpos.le, neg_mul, Real.exp_neg,
    inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hNpos _)]
  exact hbd

/-- Asymptotic domination: for any `c > 0`, `a > 1`, and `K : ℕ`, once `N` is sufficiently large,
`exp (- c * (log N) ^ a) ≤ (N : ℝ) ^ (-(K : ℝ))`. -/
theorem eventually_exp_neg_log_rpow_le_rpow_neg {c a : ℝ} (hc : 0 < c) (ha : 1 < a)
    (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      Real.exp (-c * (Real.log (N : ℝ)) ^ a) ≤ (N : ℝ) ^ (-(K : ℝ)) := by
  have h_tend :
      Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ a / Real.log x) Filter.atTop Filter.atTop := by
    have hpow : (fun x : ℝ ↦ x ^ (a - 1)) =ᶠ[Filter.atTop] fun x : ℝ ↦ x ^ a / x :=
      Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ by
        dsimp only
        rw [Real.rpow_sub (by linarith), Real.rpow_one]⟩
    have ht1 : Filter.Tendsto (fun y : ℝ ↦ y ^ (a - 1)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (sub_pos.mpr ha)
    exact (ht1.congr' hpow).comp Real.tendsto_log_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h_tend.eventually_gt_atTop ((K : ℝ) / c))
  refine ⟨Nat.ceil X₀ + 3, fun N hN ↦ ?_⟩
  have hNX : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : Nat.ceil X₀ ≤ N))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hgt := hX₀ (N : ℝ) hNX
  have hmul : (K : ℝ) * Real.log (N : ℝ) ≤ c * (Real.log (N : ℝ)) ^ a := by
    have h1 : (K : ℝ) / c * Real.log (N : ℝ) < Real.log (N : ℝ) ^ a :=
      (lt_div_iff₀ hlog_pos).mp hgt
    have h2 : c * ((K : ℝ) / c * Real.log (N : ℝ)) < c * Real.log (N : ℝ) ^ a :=
      mul_lt_mul_of_pos_left h1 hc
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h2
    exact h2.le
  calc
    Real.exp (-c * (Real.log (N : ℝ)) ^ a)
      ≤ Real.exp (-(K : ℝ) * Real.log (N : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (N : ℝ) ^ (-(K : ℝ)) := by
        rw [Real.rpow_def_of_pos hNpos]; congr 1; ring

private theorem log_ge_of_ceil_exp' {C : ℝ} {N : ℕ} (h : Nat.ceil (Real.exp C) ≤ N) :
    C ≤ Real.log (N : ℝ) := by
  simpa using Real.log_le_log (Real.exp_pos C) ((Nat.le_ceil _).trans (by exact_mod_cast h))

private theorem inv_one_sub_pow_le {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hm0 : 0 ≤ m) (hpm : p * m ≤ 1 / 2) (hp_half : p ≤ 1 / 2) :
    (1 - p) ^ (-m) ≤ 1 + 4 * p * m := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_le : -Real.log (1 - p) ≤ 2 * p := by
    have hinv : (1 - p)⁻¹ ≤ Real.exp (2 * p) := by
      have hmul : 1 ≤ (1 - p) * (1 + 2 * p) := by nlinarith
      have h1_le : (1 - p)⁻¹ ≤ 1 + 2 * p := by
        rw [inv_le_iff_one_le_mul₀' h1p_pos]; exact hmul
      exact h1_le.trans (by linarith [Real.add_one_le_exp (2 * p)])
    have hlog_inv := Real.log_le_log (inv_pos.mpr h1p_pos) hinv
    rwa [Real.log_inv, Real.log_exp] at hlog_inv
  have hexp_le : (1 - p) ^ (-m) ≤ Real.exp (2 * p * m) := by
    rw [Real.rpow_def_of_pos h1p_pos]
    refine Real.exp_le_exp.mpr ?_
    calc
      Real.log (1 - p) * (-m) = (-Real.log (1 - p)) * m := by ring
      _ ≤ (2 * p) * m := mul_le_mul_of_nonneg_right hlog_le hm0
      _ = 2 * p * m := by ring
  have hx : 2 * p * m ≤ 1 := by linarith
  have hx0 : 0 ≤ 2 * p * m := by positivity
  have hexp_lin : Real.exp (2 * p * m) ≤ 1 + 4 * p * m := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hx) hx0 (by ring : (1 - 2 * p * m) + 2 * p * m = 1)
    simp only [smul_eq_mul, Real.exp_zero, mul_one] at hconv
    have h3 : (1 - 2 * p * m) + 2 * p * m * Real.exp 1 ≤ 1 + 4 * p * m := by
      nlinarith [Real.exp_one_lt_d9]
    have harg : (1 - 2 * p * m) * (0 : ℝ) + 2 * p * m = 2 * p * m := by ring
    rw [harg] at hconv
    exact hconv.trans h3
  exact hexp_le.trans hexp_lin

/-- For sufficiently large `N`, `1 ≤ sigmaParam N * √N`. -/
theorem eventually_one_le_sigmaParam_mul_sqrt :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → 1 ≤ sigmaParam N * Real.sqrt (N : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound zero_lt_one)
  refine ⟨Nat.ceil X₀ + 2, fun N hN ↦ ?_⟩
  have hNX : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : Nat.ceil X₀ ≤ N))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hbd := hX₀ (N : ℝ) hNX
  rw [one_mul, Real.norm_of_nonneg hlog0,
    Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hbd
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog0 hbd 2
    have hpow2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hNpos.le,
        Real.sqrt_eq_rpow]
      congr 1; norm_num
    exact h1.trans_eq hpow2
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  rw [sigmaParam_def, one_div_mul_eq_div, one_le_div (pow_pos hlog_pos 2)]
  exact hsq

/-- Asymptotic domination: for any `a : ℝ`, `b > 0`, and `C : ℝ`, once `N` is sufficiently large,
`C * (log N) ^ a ≤ (N : ℝ) ^ b`. -/
theorem eventually_log_rpow_le_rpow {a b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → C * (Real.log (N : ℝ)) ^ a ≤ (N : ℝ) ^ b := by
  by_cases hC : C ≤ 0
  · refine ⟨3, fun N hN ↦ ?_⟩
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hlog0 a)).trans
      (Real.rpow_nonneg (Nat.cast_nonneg N) b)
  · push Not at hC
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop a hb).bound (inv_pos.mpr hC))
    refine ⟨max (Nat.ceil X₀ + 1) 3, fun N hN ↦ ?_⟩
    have hNX : X₀ ≤ (N : ℝ) :=
      (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : Nat.ceil X₀ ≤ N))
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hbd := hX₀ (N : ℝ) hNX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 a),
      Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le b)] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hmul

end Helpers

/-! ### 3. Section 7.1: One-Step Bound on `¬ eventN N (i + 1)` -/

section BoundEventN

private lemma mem_pairNeighbors_openEdges_eq {N : ℕ} (st : NibbleState N)
    (v x w : Fin N) :
    w ∈ pairNeighbors st.openEdges v x ↔
      v ≠ x ∧ w ≠ v ∧ w ≠ x ∧ tripleEdge v x w ∈ st.openEdges := by
  simp [mem_pairNeighbors_iff, tripleEdge_def]

private lemma stepCoin_not_eventN_lastGamma_pair {N i : ℕ} (hN : 3 ≤ N)
    {st : NibbleState N} (hN_i : eventN N i st) (v x : Fin N) :
    (stepCoinMeasure N i st).real
        {z | 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) <
          (#(pairNeighbors (coinToNextState st z).lastGamma v x) : ℝ)} ≤
      Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) := by
  classical
  let s_vx : Finset (Fin N) := pairNeighbors st.openEdges v x
  let coord : Fin N → StepCoin st → ℝ := fun w z ↦
    if hw : w ∈ s_vx then
      bernoulliCoord (Sum.inl ⟨tripleEdge v x w,
        ((mem_pairNeighbors_openEdges_eq st v x w).mp hw).2.2.2⟩) z
    else 0
  have hcard_eq : ∀ z : StepCoin st,
      (#(pairNeighbors (coinToNextState st z).lastGamma v x) : ℝ) =
        ∑ w ∈ s_vx, coord w z := fun z ↦ by
    have hfilt : pairNeighbors (coinToNextState st z).lastGamma v x =
        s_vx.filter fun w ↦
          ∃ he : tripleEdge v x w ∈ st.openEdges, z (Sum.inl ⟨tripleEdge v x w, he⟩) = true := by
      ext w
      rw [mem_filter]
      simp only [s_vx, mem_pairNeighbors_iff, coinToNextState_lastGamma, mem_gammaFromCoin_iff,
        tripleEdge_def]
      exact ⟨fun ⟨h1, h2, h3, he, hz⟩ ↦ ⟨⟨h1, h2, h3, he⟩, he, hz⟩,
        fun ⟨⟨h1, h2, h3, _⟩, he, hz⟩ ↦ ⟨h1, h2, h3, he, hz⟩⟩
    rw [hfilt, card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have he : tripleEdge v x w ∈ st.openEdges :=
      ((mem_pairNeighbors_openEdges_eq st v x w).mp hw).2.2.2
    simp only [coord, hw, ↓reduceDIte, bernoulliCoord_apply]
    by_cases hz : z (Sum.inl ⟨tripleEdge v x w, he⟩) = true
    · simp [he, hz]
    · simp [he, hz]
  let blk : Fin N → Finset (↥st.openEdges ⊕ ↥st.openEdges) := fun w ↦
    if hw : w ∈ s_vx then
      {Sum.inl ⟨tripleEdge v x w, ((mem_pairNeighbors_openEdges_eq st v x w).mp hw).2.2.2⟩}
    else ∅
  have hdisj_blk : (s_vx : Set (Fin N)).PairwiseDisjoint blk := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (blk w₁) (blk w₂)
    rw [disjoint_left]
    intro j hj1 hj2
    have hw₁' : w₁ ∈ s_vx := hw₁
    have hw₂' : w₂ ∈ s_vx := hw₂
    have hj1' : j = Sum.inl ⟨tripleEdge v x w₁,
        ((mem_pairNeighbors_openEdges_eq st v x w₁).mp hw₁').2.2.2⟩ := by
      simpa only [blk, hw₁', ↓reduceDIte, mem_singleton] using hj1
    have hj2' : j = Sum.inl ⟨tripleEdge v x w₂,
        ((mem_pairNeighbors_openEdges_eq st v x w₂).mp hw₂').2.2.2⟩ := by
      simpa only [blk, hw₂', ↓reduceDIte, mem_singleton] using hj2
    rw [hj1'] at hj2'
    have hteq : tripleEdge v x w₁ = tripleEdge v x w₂ := congrArg Subtype.val (Sum.inl.inj hj2')
    have hmem : w₁ ∈ tripleEdge v x w₂ := hteq ▸ (by simp [tripleEdge_def])
    simp only [mem_tripleEdge_iff] at hmem
    have hnw1 := (mem_pairNeighbors_openEdges_eq st v x w₁).mp hw₁'
    rcases hmem with rfl | rfl | rfl
    · exact hnw1.2.1 rfl
    · exact hnw1.2.2.1 rfl
    · exact hne rfl
  have hindep_sub : iIndepFun (fun (w : ↥s_vx) z ↦ coord w.1 z) (stepCoinMeasure N i st) := by
    rw [stepCoinMeasure_def]
    exact iIndepFun_comp_disjoint_coords_bernoulli (stepCoinParam N i st) blk hdisj_blk coord
      fun w hw z z' hzz ↦ by
        simp only [coord, hw, ↓reduceDIte, bernoulliCoord_apply]
        have hmem_blk : Sum.inl ⟨tripleEdge v x w,
            ((mem_pairNeighbors_openEdges_eq st v x w).mp hw).2.2.2⟩ ∈ blk w := by
          simp [blk, hw]
        rw [hzz _ hmem_blk]
  have hmean_w : ∀ w : ↥s_vx,
      (stepCoinMeasure N i st)[coord w.1] = probParam N := fun w ↦ by
    have hw : w.1 ∈ s_vx := w.2
    simp only [coord, hw, ↓reduceDIte, stepCoinMeasure_def, integral_bernoulliCoord,
      coe_stepCoinParam_inl hN]
  have hsum_mean : ∑ w : ↥s_vx, (stepCoinMeasure N i st)[coord w.1] ≤
      sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) := by
    simp_rw [hmean_w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hs_le : (#s_vx : ℝ) ≤ qTraj N i * (N : ℝ) := (hN_i v x).1
    have h1 := mul_le_mul_of_nonneg_right hs_le (probParam_nonneg N)
    calc
      (#s_vx : ℝ) * probParam N ≤ qTraj N i * (N : ℝ) * probParam N := h1
      _ = (probParam N * Real.sqrt (N : ℝ)) * qTraj N i * Real.sqrt (N : ℝ) := by
        calc
          qTraj N i * (N : ℝ) * probParam N
            = probParam N * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * qTraj N i := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]; ring
          _ = (probParam N * Real.sqrt (N : ℝ)) * qTraj N i * Real.sqrt (N : ℝ) := by ring
      _ = sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) := by rw [probParam_mul_sqrt (by omega)]
  set μ_up : ℝ := sigmaParam N * qTraj N i * Real.sqrt (N : ℝ)
  have hμ_nn : 0 ≤ μ_up :=
    mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (qTraj_nonneg N i)) (Real.sqrt_nonneg _)
  have hcher := (chernoff_bernoulli_upper_of_mean_le hindep_sub (s := Finset.univ)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun w _ ↦ Filter.Eventually.of_forall fun z ↦ by
      have hw : w.1 ∈ s_vx := w.2
      simp only [coord, dite_eq_left hw]
      exact bernoulliCoord_eq_zero_or_one _ z)
    hsum_mean hμ_nn).2
  have hset_sub : ({z : StepCoin st | 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) <
        (#(pairNeighbors (coinToNextState st z).lastGamma v x) : ℝ)} : Set _) ⊆
      {z | μ_up + μ_up ≤ ∑ w : ↥s_vx, coord w.1 z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hsum_eq : ∑ w : ↥s_vx, coord w.1 z = ∑ w ∈ s_vx, coord w z := by
      rw [← Finset.sum_coe_sort s_vx]
    rw [hsum_eq, ← hcard_eq z]
    have hμ2 : μ_up + μ_up = 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) := by
      dsimp [μ_up]; ring
    linarith
  refine (measureReal_mono hset_sub).trans (hcher.trans ?_)
  refine Real.exp_le_exp.mpr ?_
  have hdiv_eq : -μ_up ^ 2 / (2 * (μ_up + μ_up)) =
      -sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4 := by
    rcases hμ_nn.eq_or_lt with h0 | hpos
    · have h0' : μ_up = 0 := h0.symm
      rw [h0', show -sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4 = -μ_up / 4 by
        dsimp [μ_up]; ring, h0']; norm_num
    · have hμ_ne : μ_up ≠ 0 := hpos.ne'
      dsimp [μ_up] at hμ_ne ⊢
      field_simp [hμ_ne]; ring
  exact hdiv_eq.le

private noncomputable def survPairNeighbors {N : ℕ} (st : NibbleState N) (v x : Fin N)
    (z : StepCoin st) : ℝ :=
  (#((st.openEdges.filter fun e ↦ ∃ w ∈ pairNeighbors st.openEdges v x,
      e = tripleEdge v x w).filter
      (fun f ↦ f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) : ℝ)

private lemma card_pairNeighbors_openEdges_filter {N : ℕ} (st : NibbleState N)
    (v x : Fin N) :
    #(st.openEdges.filter fun e ↦ ∃ w ∈ pairNeighbors st.openEdges v x, e = tripleEdge v x w) =
      #(pairNeighbors st.openEdges v x) := by
  classical
  let g : Fin N → Finset (Fin N) := fun w ↦ tripleEdge v x w
  have himg : (st.openEdges.filter fun e ↦ ∃ w ∈ pairNeighbors st.openEdges v x,
      e = tripleEdge v x w) = (pairNeighbors st.openEdges v x).image g := by
    ext e; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨_, w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨((mem_pairNeighbors_openEdges_eq st v x w).mp hw).2.2.2, w, hw, rfl⟩
  rw [himg, card_image_of_injOn]
  intro w₁ hw₁ w₂ hw₂ hEq
  have hmem : w₁ ∈ tripleEdge v x w₂ := by
    change w₁ ∈ g w₂; rw [← hEq]; simp [g, tripleEdge_def]
  simp only [mem_tripleEdge_iff] at hmem
  have hnw := (mem_pairNeighbors_openEdges_eq st v x w₁).mp hw₁
  rcases hmem with rfl | rfl | rfl
  · exact absurd rfl hnw.2.1
  · exact absurd rfl hnw.2.2.1
  · rfl

private lemma stepCoin_not_eventN_openEdges_pair {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventN N i st → eventP N i st →
      ∀ v x : Fin N,
        (stepCoinMeasure N i st).real
            {z | qTraj N (i + 1) * (N : ℝ) <
              (#(pairNeighbors (coinToNextState st z).openEdges v x) : ℝ)} ≤
          Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74) := by
  obtain ⟨N₁, hN₁⟩ := prob_notMem_closedOne_union_y_sub_div_mem_Icc hβ0
    (hβ1.trans_lt (by rw [betaZero_def]; norm_num))
  obtain ⟨N₂, hN₂⟩ := pHatParam_le_qTraj hβ0
    (hβ1.trans_lt (by rw [betaZero_def]; norm_num))
  obtain ⟨N₃, hN₃⟩ := eventually_one_le_sigmaParam_mul_sqrt
  refine ⟨max (max N₁ N₂) (max N₃ 33), fun N hN i hi st hst hN_i hP_i v x ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3_σ : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN33 : 33 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN6 : 6 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  let J_vx : Finset (Finset (Fin N)) :=
    st.openEdges.filter fun e ↦ ∃ w ∈ pairNeighbors st.openEdges v x, e = tripleEdge v x w
  have hJ_sub : J_vx ⊆ st.openEdges := filter_subset _ _
  have hJ_card : (#J_vx : ℝ) ≤ qTraj N i * (N : ℝ) := by
    rw [show #J_vx = #(pairNeighbors st.openEdges v x) from
      card_pairNeighbors_openEdges_filter st v x]
    exact (hN_i v x).1
  let f : StepCoin st → ℝ := survPairNeighbors st v x
  have hf_anti : Antitone f := by
    intro z₁ z₂ hzz
    dsimp only [f, survPairNeighbors]
    have hsub_gamma : gammaFromCoin st z₁ ⊆ gammaFromCoin st z₂ := fun e he ↦ by
      rcases mem_gammaFromCoin_iff.mp he with ⟨heO, hz1⟩
      have hle := hzz (Sum.inl ⟨e, heO⟩)
      rw [hz1] at hle
      exact mem_gammaFromCoin_iff.mpr ⟨heO, by
        cases h : z₂ (Sum.inl ⟨e, heO⟩)
        · rw [h] at hle; exact absurd (hle rfl) Bool.false_ne_true
        · rfl⟩
    have hsub_y : yFromCoin st z₁ ⊆ yFromCoin st z₂ := fun e he ↦ by
      rcases mem_yFromCoin_iff.mp he with ⟨heO, hz1⟩
      have hle := hzz (Sum.inr ⟨e, heO⟩)
      rw [hz1] at hle
      exact mem_yFromCoin_iff.mpr ⟨heO, by
        cases h : z₂ (Sum.inr ⟨e, heO⟩)
        · rw [h] at hle; exact absurd (hle rfl) Bool.false_ne_true
        · rfl⟩
    have hsub_c1 : closedOne st.picked st.openEdges (gammaFromCoin st z₁) ⊆
        closedOne st.picked st.openEdges (gammaFromCoin st z₂) := fun e he ↦ by
      rcases mem_closedOne_iff.mp he with ⟨heO, g, hg⟩
      rcases mem_inter.mp hg with ⟨hgS, hgG⟩
      exact mem_closedOne_iff.mpr ⟨heO, g, mem_inter.mpr ⟨hgS, hsub_gamma hgG⟩⟩
    have hfilt_sub :
        J_vx.filter (fun e ↦ e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z₂) ∪
          yFromCoin st z₂) ⊆
        J_vx.filter (fun e ↦ e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z₁) ∪
          yFromCoin st z₁) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heJ, he_not⟩
      exact mem_filter.mpr ⟨heJ, fun hmem ↦ he_not (Finset.union_subset_union hsub_c1 hsub_y hmem)⟩
    exact_mod_cast card_le_card hfilt_sub
  have hcoord_diff : ∀ (α : ↥st.openEdges ⊕ ↥st.openEdges) (z z' : StepCoin st),
      (∀ β, β ≠ α → z β = z' β) →
      |f z - f z'| ≤ match α with
        | Sum.inl e => (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ)
        | Sum.inr e => if e.1 ∈ J_vx then 1 else 0 := by
    intro α z z' hzz
    cases α with
    | inl e =>
      have hsymm : ∀ w w' : StepCoin st, (∀ β, β ≠ Sum.inl e → w β = w' β) →
          (J_vx.filter fun f₀ ↦ f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪
            yFromCoin st w) \
          (J_vx.filter fun f₀ ↦ f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪
            yFromCoin st w') ⊆
          sHat st.picked st.openEdges e.1 ∩ J_vx := by
        intro w w' hww' f₀ hf₀
        rcases mem_sdiff.mp hf₀ with ⟨hf1, hf2⟩
        rcases mem_filter.mp hf1 with ⟨hfJ, hf_not1⟩
        have hf_in2 : f₀ ∈ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪
            yFromCoin st w' := by
          by_contra hn; exact hf2 (mem_filter.mpr ⟨hfJ, hn⟩)
        have hwy : yFromCoin st w = yFromCoin st w' := by
          ext g; simp only [mem_yFromCoin_iff]
          exact exists_congr fun hg ↦ by rw [hww' (Sum.inr ⟨g, hg⟩) (by simp)]
        rw [← hwy] at hf_in2
        rcases mem_union.mp hf_in2 with hf_c1 | hf_y
        · rcases (mem_closedOne_iff.mp hf_c1).2 with ⟨g, hg⟩
          rcases mem_inter.mp hg with ⟨hgS, hgG⟩
          have hg_eq : g = e.1 := by
            by_contra hne
            rcases mem_gammaFromCoin_iff.mp hgG with ⟨hgO, hwg⟩
            have hwg' : w (Sum.inl ⟨g, hgO⟩) = true := by
              rw [hww' (Sum.inl ⟨g, hgO⟩) (fun heq ↦ hne (congrArg Subtype.val (Sum.inl.inj heq)))]
              exact hwg
            exact hf_not1 (mem_union_left _ (mem_closedOne_iff.mpr ⟨hJ_sub hfJ, g,
              mem_inter.mpr ⟨hgS, mem_gammaFromCoin_iff.mpr ⟨hgO, hwg'⟩⟩⟩))
          rw [hg_eq] at hgS
          exact mem_inter.mpr ⟨(mem_sHat_comm (hJ_sub hfJ) e.2).mp hgS, hfJ⟩
        · exact absurd (mem_union_right _ hf_y) hf_not1
      set A := J_vx.filter fun f₀ ↦
        f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
      set B := J_vx.filter fun f₀ ↦
        f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z') ∪ yFromCoin st z'
      have hAB : (#A : ℝ) - (#B : ℝ) ≤ (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) := by
        have h1 : (#A : ℝ) ≤ (#B : ℝ) + (#(A \ B) : ℝ) := by
          have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦
            by_cases (fun h : x ∈ B ↦ mem_union_left _ h)
              (fun h ↦ mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩))
          exact_mod_cast (card_le_card hsub).trans (card_union_le B (A \ B))
        have h2 : (#(A \ B) : ℝ) ≤ (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) := by
          exact_mod_cast card_le_card (hsymm z z' hzz)
        linarith
      have hBA : (#B : ℝ) - (#A : ℝ) ≤ (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) := by
        have h1 : (#B : ℝ) ≤ (#A : ℝ) + (#(B \ A) : ℝ) := by
          have hsub : B ⊆ A ∪ (B \ A) := fun x hx ↦
            by_cases (fun h : x ∈ A ↦ mem_union_left _ h)
              (fun h ↦ mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩))
          exact_mod_cast (card_le_card hsub).trans (card_union_le A (B \ A))
        have h2 : (#(B \ A) : ℝ) ≤ (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) := by
          exact_mod_cast card_le_card (hsymm z' z fun β hβ ↦ (hzz β hβ).symm)
        linarith
      change |(#A : ℝ) - (#B : ℝ)| ≤ (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ)
      exact abs_le.mpr ⟨by linarith, hAB⟩
    | inr e =>
      have hsymm : ∀ w w' : StepCoin st, (∀ β, β ≠ Sum.inr e → w β = w' β) →
          (J_vx.filter fun f₀ ↦ f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪
            yFromCoin st w) \
          (J_vx.filter fun f₀ ↦ f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪
            yFromCoin st w') ⊆
          (if e.1 ∈ J_vx then {e.1} else ∅) := by
        intro w w' hww' f₀ hf₀
        rcases mem_sdiff.mp hf₀ with ⟨hf1, hf2⟩
        rcases mem_filter.mp hf1 with ⟨hfJ, hf_not1⟩
        have hf_in2 : f₀ ∈ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪
            yFromCoin st w' := by
          by_contra hn; exact hf2 (mem_filter.mpr ⟨hfJ, hn⟩)
        have hwg : gammaFromCoin st w = gammaFromCoin st w' := by
          ext g; simp only [mem_gammaFromCoin_iff]
          exact exists_congr fun hg ↦ by rw [hww' (Sum.inl ⟨g, hg⟩) (by simp)]
        rw [← hwg] at hf_in2
        rcases mem_union.mp hf_in2 with hf_c1 | hf_y
        · exact absurd (mem_union_left _ hf_c1) hf_not1
        · rcases mem_yFromCoin_iff.mp hf_y with ⟨hfO, hwf⟩
          have hf_eq : f₀ = e.1 := by
            by_contra hne
            have hwf' : w (Sum.inr ⟨f₀, hfO⟩) = true := by
              rw [hww' (Sum.inr ⟨f₀, hfO⟩) (fun heq ↦ hne (congrArg Subtype.val (Sum.inr.inj heq)))]
              exact hwf
            exact hf_not1 (mem_union_right _ (mem_yFromCoin_iff.mpr ⟨hfO, hwf'⟩))
          rw [hf_eq] at hfJ ⊢
          simp [hfJ]
      set A := J_vx.filter fun f₀ ↦
        f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
      set B := J_vx.filter fun f₀ ↦
        f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z') ∪ yFromCoin st z'
      have hcard_if : (#(if e.1 ∈ J_vx then ({e.1} : Finset (Finset (Fin N))) else ∅) : ℝ) =
          if e.1 ∈ J_vx then 1 else 0 := by
        split_ifs <;> simp
      have hAB : (#A : ℝ) - (#B : ℝ) ≤ if e.1 ∈ J_vx then 1 else 0 := by
        have h1 : (#A : ℝ) ≤ (#B : ℝ) + (#(A \ B) : ℝ) := by
          have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦
            by_cases (fun h : x ∈ B ↦ mem_union_left _ h)
              (fun h ↦ mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩))
          exact_mod_cast (card_le_card hsub).trans (card_union_le B (A \ B))
        have h2 : (#(A \ B) : ℝ) ≤ if e.1 ∈ J_vx then 1 else 0 :=
          hcard_if ▸ (by exact_mod_cast card_le_card (hsymm z z' hzz))
        linarith
      have hBA : (#B : ℝ) - (#A : ℝ) ≤ if e.1 ∈ J_vx then 1 else 0 := by
        have h1 : (#B : ℝ) ≤ (#A : ℝ) + (#(B \ A) : ℝ) := by
          have hsub : B ⊆ A ∪ (B \ A) := fun x hx ↦
            by_cases (fun h : x ∈ A ↦ mem_union_left _ h)
              (fun h ↦ mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩))
          exact_mod_cast (card_le_card hsub).trans (card_union_le A (B \ A))
        have h2 : (#(B \ A) : ℝ) ≤ if e.1 ∈ J_vx then 1 else 0 :=
          hcard_if ▸ (by exact_mod_cast card_le_card (hsymm z' z fun β hβ ↦ (hzz β hβ).symm))
        linarith
      change |(#A : ℝ) - (#B : ℝ)| ≤ if e.1 ∈ J_vx then 1 else 0
      exact abs_le.mpr ⟨by linarith, hAB⟩
  let c : (↥st.openEdges ⊕ ↥st.openEdges) → ℝ := fun α ↦ match α with
    | Sum.inl e => (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ)
    | Sum.inr e => if e.1 ∈ J_vx then 1 else 0
  let lam : ℝ := 37 * sigmaParam N * (qTraj N i) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ)
  have hlam_bound : ∑ α : ↥st.openEdges ⊕ ↥st.openEdges,
      c α ^ 2 * (stepCoinParam N i st α : ℝ) ≤ lam := by
    rw [Fintype.sum_sum_type]
    have hsum_inl : ∑ e : ↥st.openEdges, c (Sum.inl e) ^ 2 *
          (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
        36 * sigmaParam N * (qTraj N i) ^ 3 * (piTraj N i) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have hterm : ∀ e : ↥st.openEdges,
          c (Sum.inl e) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
            (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)) *
              (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) * probParam N := fun e ↦ by
        rw [coe_stepCoinParam_inl hN3]
        have hc_le : (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) ≤
            6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) := by
          refine (by exact_mod_cast card_le_card inter_subset_left :
            (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) ≤
              (#(sHat st.picked st.openEdges e.1) : ℝ)).trans (card_sHat_le hst hP_i e.2)
        have hsq : c (Sum.inl e) ^ 2 ≤
            (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)) *
              (#(sHat st.picked st.openEdges e.1 ∩ J_vx) : ℝ) := by
          dsimp [c]; rw [sq]
          exact mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hsq (probParam_nonneg N)
      refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_coe_sort st.openEdges (fun e ↦ (#(sHat st.picked st.openEdges e ∩ J_vx) : ℝ))]
      have hq0 := qTraj_nonneg N i
      have hpi0 := piTraj_nonneg N i
      have hc0 : 0 ≤ 6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) := by positivity
      have hlem11 := (sum_card_sHat_inter_le hst hP_i J_vx).trans
        (mul_le_mul_of_nonneg_left hJ_card hc0)
      have h1 : (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
            ∑ x ∈ st.openEdges, (#(sHat st.picked st.openEdges x ∩ J_vx) : ℝ)) * probParam N ≤
          (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
            (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) * (qTraj N i * (N : ℝ)))) *
            probParam N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlem11 hc0) (probParam_nonneg N)
      refine h1.trans_eq ?_
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hp_eq : probParam N * (N : ℝ) ^ 2 = sigmaParam N * (N : ℝ) ^ (3 / 2 : ℝ) := by
        rw [probParam_def, Real.sqrt_eq_rpow]
        have hN_pos : 0 < (N : ℝ) := by positivity
        rw [div_mul_eq_mul_div, ← Real.rpow_natCast (N : ℝ) 2, div_eq_mul_inv,
          ← Real.rpow_neg hN0, mul_assoc, ← Real.rpow_add hN_pos]
        norm_num
      calc
        6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
            (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) * (qTraj N i * (N : ℝ))) *
            probParam N
          = 36 * (qTraj N i) ^ 3 * (piTraj N i) ^ 2 *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (probParam N * (N : ℝ)) := by ring
        _ = 36 * (qTraj N i) ^ 3 * (piTraj N i) ^ 2 * (N : ℝ) * (probParam N * (N : ℝ)) := by
            rw [Real.mul_self_sqrt hN0]
        _ = 36 * (qTraj N i) ^ 3 * (piTraj N i) ^ 2 * (probParam N * (N : ℝ) ^ 2) := by ring
        _ = 36 * sigmaParam N * (qTraj N i) ^ 3 * (piTraj N i) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
            rw [hp_eq]; ring
    have hsum_inr : ∑ e : ↥st.openEdges, c (Sum.inr e) ^ 2 *
          (stepCoinParam N i st (Sum.inr e) : ℝ) ≤
        (qTraj N i) ^ 2 * (N : ℝ) := by
      have hterm : ∀ e : ↥st.openEdges,
          c (Sum.inr e) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ) ≤
            (if e.1 ∈ J_vx then (1 : ℝ) else 0) * qTraj N i := fun e ↦ by
        rw [coe_stepCoinParam_inr hN3]
        have hsq : c (Sum.inr e) ^ 2 = if e.1 ∈ J_vx then 1 else 0 := by
          dsimp [c]; split_ifs <;> norm_num
        rw [hsq]
        exact mul_le_mul_of_nonneg_left (hN₂ hN2 hi.le _) (by split_ifs <;> norm_num)
      refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans ?_
      rw [← Finset.sum_mul,
        Finset.sum_coe_sort st.openEdges (fun e ↦ if e ∈ J_vx then (1 : ℝ) else 0)]
      have hsum_ind : (∑ e ∈ st.openEdges, if e ∈ J_vx then (1 : ℝ) else 0) = (#J_vx : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hJ_sub]
        simp
      rw [hsum_ind]
      exact (mul_le_mul_of_nonneg_right hJ_card (qTraj_nonneg N i)).trans_eq (by ring)
    have hqpi : (qTraj N i) ^ 3 * (piTraj N i) ^ 2 ≤ (qTraj N i) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (qTraj_mul_piTraj_sq_le_one hN6 i)
        (sq_nonneg (qTraj N i))
      nlinarith
    have hterm1 : 36 * sigmaParam N * (qTraj N i) ^ 3 * (piTraj N i) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) ≤
        36 * sigmaParam N * (qTraj N i) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have h0 : 0 ≤ 36 * sigmaParam N * (N : ℝ) ^ (3 / 2 : ℝ) := by
        have hσ0 := sigmaParam_nonneg N
        positivity
      have := mul_le_mul_of_nonneg_left hqpi h0
      linarith
    have hterm2 : (qTraj N i) ^ 2 * (N : ℝ) ≤
        sigmaParam N * (qTraj N i) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 := hN₃ hN3_σ
      have hN_pos : 0 < (N : ℝ) := by positivity
      have hN32 : (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc
          (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hN_pos 1 (1 / 2)).symm
          _ = (N : ℝ) ^ (3 / 2 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (qTraj N i) ^ 2 * (N : ℝ))
      rw [mul_one] at hmul
      refine hmul.trans_eq ?_
      rw [← hN32]; ring
    linarith [hsum_inl, hsum_inr, hterm1, hterm2]
  have hexp_f : ∫ z, f z ∂(stepCoinMeasure N i st) ≤
      qTraj N (i + 1) * (N : ℝ) - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (N : ℝ) := by
    have hf_sum : ∀ z : StepCoin st, f z =
        ∑ e ∈ J_vx, if e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
          then (1 : ℝ) else 0 := fun z ↦ by
      dsimp [f, survPairNeighbors]; rw [card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    simp_rw [hf_sum]
    rw [integral_finsetSum J_vx fun _ _ ↦ Integrable.of_finite]
    have hterm_exp : ∀ e ∈ J_vx,
        (∫ z, (if e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
            then (1 : ℝ) else 0) ∂(stepCoinMeasure N i st)) ≤
          qTraj N (i + 1) / qTraj N i - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
      intro e he
      have hprob_eq :
          (∫ z, (if e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
              then (1 : ℝ) else 0) ∂(stepCoinMeasure N i st)) =
            (stepCoinMeasure N i st).real
              {z | e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} := by
        rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        change (if e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
            then (1 : ℝ) else 0) =
          ({w : StepCoin st |
              e ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪ yFromCoin st w}).indicator
            1 z
        by_cases hmem : e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
        · rw [ite_eq_left hmem, Set.indicator_of_mem hmem, Pi.one_apply]
        · rw [ite_eq_right hmem, Set.indicator_of_notMem hmem]
      rw [hprob_eq]
      linarith [(hN₁ hN1 hi.le hst hP_i (hJ_sub he)).2]
    have hsum_le : (∑ e ∈ J_vx,
          ∫ z, (if e ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
              then (1 : ℝ) else 0) ∂(stepCoinMeasure N i st)) ≤
        (#J_vx : ℝ) *
          (qTraj N (i + 1) / qTraj N i - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) :=
      (Finset.sum_le_sum hterm_exp).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hfactor_nn :
        0 ≤ qTraj N (i + 1) / qTraj N i - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
      have hq2 := qTraj_le_two_mul_succ hN33 i
      have hq_pos : 0 < qTraj N i := qTraj_pos N i
      have hdiv_ge : (1 / 2 : ℝ) ≤ qTraj N (i + 1) / qTraj N i := by
        rw [le_div_iff₀ hq_pos]; linarith
      have hσ_12 : sigmaParam N ≤ 1 / 12 := by linarith [six_mul_sigmaParam_le_half hN33]
      have hσ_pow : (sigmaParam N) ^ (3 / 2 : ℝ) ≤ 1 / 12 := by
        have hsqrt : Real.sqrt (sigmaParam N) ≤ 1 := by
          rw [Real.sqrt_le_one]; linarith
        have h32 : (sigmaParam N) ^ (3 / 2 : ℝ) = sigmaParam N * Real.sqrt (sigmaParam N) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add (sigmaParam_pos (by omega)), Real.rpow_one, Real.sqrt_eq_rpow]
        rw [h32]; nlinarith [sigmaParam_nonneg N, Real.sqrt_nonneg (sigmaParam N)]
      have hq1 := qTraj_le_one N i
      nlinarith [sigmaParam_nonneg N, qTraj_nonneg N i]
    have hmul_J := mul_le_mul_of_nonneg_right hJ_card hfactor_nn
    have hqi_pos : 0 < qTraj N i := qTraj_pos N i
    have halg : qTraj N i * (N : ℝ) *
          (qTraj N (i + 1) / qTraj N i - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) =
        qTraj N (i + 1) * (N : ℝ) -
          5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (N : ℝ) := by
      field_simp [hqi_pos.ne']
    exact hsum_le.trans (hmul_J.trans_eq halg)
  let t : ℝ := 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (N : ℝ)
  have ht_nn : 0 ≤ t := by
    have hσ0 := sigmaParam_nonneg N
    positivity
  have hmc := measureReal_ge_add_le_of_antitone_bernoulliPiMeasure (stepCoinParam N i st)
    hf_anti hcoord_diff hlam_bound ht_nn
  have hsub_ev : ({z : StepCoin st | qTraj N (i + 1) * (N : ℝ) <
        (#(pairNeighbors (coinToNextState st z).openEdges v x) : ℝ)} : Set _) ⊆
      {z | (∫ u, f u ∂(stepCoinMeasure N i st)) + t ≤ f z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hcard_surv : (#(pairNeighbors (coinToNextState st z).openEdges v x) : ℝ) ≤ f z := by
      dsimp [f, survPairNeighbors]
      have hsub_pn : pairNeighbors (coinToNextState st z).openEdges v x ⊆
          (pairNeighbors st.openEdges v x).filter fun w ↦
            tripleEdge v x w ∉
              closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z := by
        intro w hw
        rcases (mem_pairNeighbors_openEdges_eq (coinToNextState st z) v x w).mp hw with
          ⟨hvx, hwv, hwx, hw_next⟩
        rw [coinToNextState_openEdges, mem_sdiff] at hw_next
        refine mem_filter.mpr ⟨(mem_pairNeighbors_openEdges_eq st v x w).mpr
          ⟨hvx, hwv, hwx, hw_next.1⟩, fun hmem ↦ hw_next.2 ?_⟩
        rcases mem_union.mp hmem with h1 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
        · exact mem_union_right _ h2
      have hbij : #((pairNeighbors st.openEdges v x).filter fun w ↦
            tripleEdge v x w ∉
              closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) =
          #((st.openEdges.filter fun e ↦ ∃ w ∈ pairNeighbors st.openEdges v x,
              e = tripleEdge v x w).filter fun f₀ ↦
            f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) := by
        refine card_bij (fun w _ ↦ tripleEdge v x w) ?_ ?_ ?_
        · intro w hw
          rcases mem_filter.mp hw with ⟨hw_pn, hw_not⟩
          exact mem_filter.mpr ⟨mem_filter.mpr
            ⟨((mem_pairNeighbors_openEdges_eq st v x w).mp hw_pn).2.2.2, w, hw_pn, rfl⟩, hw_not⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          have hmem : w₁ ∈ tripleEdge v x w₂ := by
            rw [← hEq]; simp [tripleEdge_def]
          simp only [mem_tripleEdge_iff] at hmem
          have hnw := (mem_pairNeighbors_openEdges_eq st v x w₁).mp (mem_filter.mp hw₁).1
          rcases hmem with rfl | rfl | rfl
          · exact absurd rfl hnw.2.1
          · exact absurd rfl hnw.2.2.1
          · rfl
        · intro e he
          rcases mem_filter.mp he with ⟨he1, he_not⟩
          rcases (mem_filter.mp he1).2 with ⟨w, hw, rfl⟩
          exact ⟨w, mem_filter.mpr ⟨hw, he_not⟩, rfl⟩
      exact_mod_cast (card_le_card hsub_pn).trans_eq hbij
    linarith [hexp_f, hcard_surv]
  rw [← stepCoinMeasure_def] at hmc
  refine (measureReal_mono hsub_ev).trans (hmc.trans (Real.exp_le_exp.mpr ?_))
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hσ3 : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
    rw [← Real.rpow_natCast ((sigmaParam N) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hσ_pos.le]
    norm_num
  have hN23 : (N : ℝ) ^ 2 / (N : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]; norm_num
  have heq : -t ^ 2 / (2 * lam) =
      -(25 / 74 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
    dsimp [t, lam]
    have h1 : (5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (N : ℝ)) ^ 2 =
        25 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (N : ℝ) ^ 2 := by
      calc
        (5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (N : ℝ)) ^ 2
          = 25 * ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 * (qTraj N i) ^ 4 * (N : ℝ) ^ 2 := by ring
        _ = 25 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (N : ℝ) ^ 2 := by rw [hσ3]
    have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    rw [neg_div, h1, ← hN23]
    field_simp [hσ_pos.ne', hq_pos.ne', hN32]
    ring
  rw [heq]
  have hnn : 0 ≤ (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by positivity
  linarith

/-- Explicit exponential one-step upper bound on `stepCoinMeasure N i st` for
`¬ eventN N (i + 1)`. -/
theorem stepCoin_not_eventN_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | ¬ eventN N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ 2 *
            (Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) +
              Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventN_openEdges_pair hβ0.le hβ1
  refine ⟨max N₁ 3, fun N hN δ _ n i hi st hgood ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  rcases hgood.1 with ⟨hst, hN_i, hP_i, _⟩
  have hsub : ({z : StepCoin st | ¬ eventN N (i + 1) (coinToNextState st z)} : Set _) ⊆
      ⋃ p : Fin N × Fin N,
        ({z | qTraj N (i + 1) * (N : ℝ) <
            (#(pairNeighbors (coinToNextState st z).openEdges p.1 p.2) : ℝ)} ∪
         {z | 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) <
            (#(pairNeighbors (coinToNextState st z).lastGamma p.1 p.2) : ℝ)}) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, eventN_def, not_forall, not_and, not_le,
      Nat.add_sub_cancel] at hz
    rcases hz with ⟨v, x, hvx⟩
    refine Set.mem_iUnion.mpr ⟨(v, x), ?_⟩
    by_cases h1 : qTraj N (i + 1) * (N : ℝ) <
        (#(pairNeighbors (coinToNextState st z).openEdges v x) : ℝ)
    · exact Set.mem_union_left _ h1
    · exact Set.mem_union_right _ (hvx (not_lt.mp h1))
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hterm : ∀ p : Fin N × Fin N,
      (stepCoinMeasure N i st).real
          ({z | qTraj N (i + 1) * (N : ℝ) <
              (#(pairNeighbors (coinToNextState st z).openEdges p.1 p.2) : ℝ)} ∪
           {z | 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) <
              (#(pairNeighbors (coinToNextState st z).lastGamma p.1 p.2) : ℝ)}) ≤
        Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) +
          Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74) := by
    intro ⟨v, x⟩
    refine (measureReal_union_le _ _).trans ?_
    rw [add_comm]
    exact add_le_add (stepCoin_not_eventN_lastGamma_pair hN3 hN_i v x)
      (hN₁ hN1 hi hst hN_i hP_i v x)
  calc
    ∑ p : Fin N × Fin N,
        (stepCoinMeasure N i st).real
          ({z | qTraj N (i + 1) * (N : ℝ) <
              (#(pairNeighbors (coinToNextState st z).openEdges p.1 p.2) : ℝ)} ∪
           {z | 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) <
              (#(pairNeighbors (coinToNextState st z).lastGamma p.1 p.2) : ℝ)})
      ≤ ∑ _p : Fin N × Fin N,
          (Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) +
            Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74)) :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (N : ℝ) ^ 2 *
          (Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) +
            Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring

/-- Polynomial-tail form of `stepCoin_not_eventN_le` for any `K : ℕ`. -/
theorem stepCoin_not_eventN_le_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | ¬ eventN N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventN_le hβ0 hβ1
  obtain ⟨N₂, hN₂⟩ := qTraj_pow_mul_sqrt_ge
  obtain ⟨N₃, hN₃⟩ := eventually_log_rpow_le_rpow (a := (4 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 40) 74
  obtain ⟨N₄, hN₄⟩ := eventually_exp_neg_rpow_le_rpow_neg
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 8) (K + 3)
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ 3)), fun N hN δ hδ n i hi st hgood ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN4 : N₄ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hN)
  have hN3' : 3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hN)
  have hNpos : 0 < (N : ℝ) := by positivity
  have hq2 := (hN₂ hN2 ⟨hβ0.le, hβ1⟩ hi.le (j := 2) (by decide)).1.trans
    (hN₂ hN2 ⟨hβ0.le, hβ1⟩ hi.le (j := 2) (by decide)).2
  have h74 : 74 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
    simpa [Real.rpow_natCast] using hN₃ hN3
  have hσ2_pos : 0 < (sigmaParam N) ^ 2 := pow_pos (sigmaParam_pos (by omega)) 2
  have hdiv74 : (N : ℝ) ^ (1 / 8 : ℝ) ≤
      (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74 := by
    have hlog4 : 74 / (sigmaParam N) ^ 2 = 74 * (Real.log (N : ℝ)) ^ 4 := by
      have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))).ne'
      rw [sigmaParam_def]; field_simp [hlog_ne]
    have hinv : (N : ℝ) ^ (-1 / 40 : ℝ) ≤ (sigmaParam N) ^ 2 / 74 := by
      rw [show (-1 / 40 : ℝ) = -(1 / 40 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
        inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hNpos _)]
      have h1 : 74 ≤ (sigmaParam N) ^ 2 * (N : ℝ) ^ (1 / 40 : ℝ) := by
        calc
          74 = (sigmaParam N) ^ 2 * (74 * (Real.log (N : ℝ)) ^ 4) := by
              rw [← hlog4, mul_div_cancel₀ _ hσ2_pos.ne']
          _ ≤ (sigmaParam N) ^ 2 * (N : ℝ) ^ (1 / 40 : ℝ) :=
              mul_le_mul_of_nonneg_left h74 hσ2_pos.le
      rw [mul_div_assoc', one_le_div (by positivity), mul_comm]; exact h1
    have hprod := mul_le_mul hinv hq2 (Real.rpow_nonneg hNpos.le _) (by positivity)
    have hpow_eq : (N : ℝ) ^ (-1 / 40 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) = (N : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    rw [hpow_eq] at hprod
    exact hprod.trans_eq (by ring)
  have hdiv4 : (N : ℝ) ^ (1 / 8 : ℝ) ≤
      sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4 := by
    have hσ_le : sigmaParam N ≤ 1 := (sigmaParam_lt_one hN3').le
    have hsq_le : (sigmaParam N) ^ 2 ≤ sigmaParam N := by nlinarith [sigmaParam_nonneg N]
    have hq_le : (qTraj N i) ^ 2 ≤ qTraj N i := by nlinarith [qTraj_nonneg N i, qTraj_le_one N i]
    have hmul : (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 ≤ sigmaParam N * qTraj N i :=
      mul_le_mul hsq_le hq_le (sq_nonneg _) (sigmaParam_nonneg N)
    have hmul' := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (N : ℝ))
    have hmul_nn : 0 ≤ sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) :=
      mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (qTraj_nonneg N i)) (Real.sqrt_nonneg _)
    exact hdiv74.trans (div_le_div₀ hmul_nn hmul' (by norm_num) (by norm_num))
  have hexp1 : Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) ≤
      (N : ℝ) ^ (-((K + 3 : ℕ) : ℝ)) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hN₄ hN4)
  have hexp2 : Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74) ≤
      (N : ℝ) ^ (-((K + 3 : ℕ) : ℝ)) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hN₄ hN4)
  have hK_eq : (N : ℝ) ^ (2 : ℝ) * ((N : ℝ) ^ (-((K + 3 : ℕ) : ℝ)) +
      (N : ℝ) ^ (-((K + 3 : ℕ) : ℝ))) = 2 * (N : ℝ) ^ (-(K : ℝ) - 1) := by
    have h1 : (N : ℝ) ^ (2 : ℝ) * ((N : ℝ) ^ (-((K + 3 : ℕ) : ℝ)) +
        (N : ℝ) ^ (-((K + 3 : ℕ) : ℝ))) =
        2 * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-((K + 3 : ℕ) : ℝ))) := by ring
    rw [h1, ← Real.rpow_add hNpos]
    congr 2; push_cast; ring
  have hK_le : 2 * (N : ℝ) ^ (-(K : ℝ) - 1) ≤ (N : ℝ) ^ (-(K : ℝ)) := by
    have hrew : (N : ℝ) ^ (-(K : ℝ) - 1) = (N : ℝ) ^ (-(K : ℝ)) * (N : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_neg_one]
    rw [hrew, show 2 * ((N : ℝ) ^ (-(K : ℝ)) * (N : ℝ)⁻¹) =
      (2 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-(K : ℝ)) by ring]
    have h2N : 2 * (N : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hNpos]; exact_mod_cast (by omega : 2 ≤ N)
    exact mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _) h2N
  have hstep := hN₁ hN1 hδ hi hgood
  have hbound2 : (N : ℝ) ^ 2 *
      (Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) +
        Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74)) ≤
      (N : ℝ) ^ (2 : ℝ) * ((N : ℝ) ^ (-((K + 3 : ℕ) : ℝ)) +
        (N : ℝ) ^ (-((K + 3 : ℕ) : ℝ))) := by
    rw [Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (add_le_add hexp1 hexp2) (by positivity)
  exact hstep.trans (hbound2.trans (hK_eq.le.trans hK_le))

/-- Conditional probability bound on `nibbleMeasure` for `¬ eventN N (i + 1)` given
`goodUpTo δ β n N i`. -/
theorem cond_real_not_eventN_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventN N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        (N : ℝ) ^ 2 *
          (Real.exp (-sigmaParam N * qTraj N i * Real.sqrt (N : ℝ) / 4) +
            Real.exp (-(sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) / 74)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventN_le hβ0 hβ1
  refine ⟨N₁, fun N hN δ hδ n i hi ↦ ?_⟩
  have hbridge := cond_real_step_le_of_validTrajectory (N := N) (I := stepCount β N) (i := i) hi
    (A := {traj | goodUpTo δ β n N i traj})
    (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (P_st := fun st ↦ StepGoodState δ β n N i st)
    (fun traj htr_val hA ↦ stepGoodState_of_goodUpTo hi.le htr_val hA)
    (B := fun _ st' ↦ ¬ eventN N (i + 1) st')
    (by positivity)
    (fun st _ hgood ↦ hN₁ hN hδ hi hgood)
  exact hbridge.2

/-- Polynomial-tail conditional probability bound on `nibbleMeasure` for `¬ eventN N (i + 1)`
given `goodUpTo δ β n N i`. -/
theorem cond_real_not_eventN_le_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventN N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventN_le_rpow hβ0 hβ1 K
  refine ⟨N₁, fun N hN δ hδ n i hi ↦ ?_⟩
  have hbridge := cond_real_step_le_of_validTrajectory (N := N) (I := stepCount β N) (i := i) hi
    (A := {traj | goodUpTo δ β n N i traj})
    (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (P_st := fun st ↦ StepGoodState δ β n N i st)
    (fun traj htr_val hA ↦ stepGoodState_of_goodUpTo hi.le htr_val hA)
    (B := fun _ st' ↦ ¬ eventN N (i + 1) st')
    (by positivity)
    (fun st _ hgood ↦ hN₁ hN hδ hi hgood)
  exact hbridge.2

end BoundEventN

end Papers.arxiv_2504_06076
