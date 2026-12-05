module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Chain Reachability, Harmonic Uniqueness, First-Passage Decomposition, and Elimination

This module establishes the finite Markov chain foundation needed for Section 3 and Appendix C
of `arXiv:2508.15356`, unconditionally under standard Lean axioms.

## Main results

- `canReach_iff_absorbing_stepProb_pos`: a state can reach an absorbing target set `T` iff the
  `|V|`-step transition probability to `T` is strictly positive.
- `expectedReward_le_of_superharmonic`: superharmonic upper bound on terminal expectations.
- `eq_expectedReward_of_harmonic`: harmonic uniqueness on `V_S`.
- `firstPassage_decomposition`: exact first-passage decomposition stopping at a state `u ∉ T`.
- `canReach_iff_of_same_support`: same-support transition matrices share the same reachability set.
- `eliminateState_expectedReward`: exact preservation of terminal expectations under transient
  state elimination.
-/

public section

namespace Papers.arxiv_2508_15356

open scoped BigOperators Topology
open Finset Filter

section MarkovChainCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reachability of a target set `T` along positive-probability paths of `P`. -/
def CanReach (P : V → V → ℝ) (v : V) (T : Finset V) : Prop :=
  ∃ k : ℕ, 0 < ∑ t ∈ T, stepProb P k v t

theorem canReach_iff_exists (P : V → V → ℝ) (v : V) (T : Finset V) :
    CanReach P v T ↔ ∃ k : ℕ, 0 < ∑ t ∈ T, stepProb P k v t := by
  rfl

theorem canReach_of_mem {P : V → V → ℝ} (hP : IsStochastic P) {v : V} {T : Finset V}
    (hv : v ∈ T) : CanReach P v T := by
  refine ⟨0, ?_⟩
  have hterm : stepProb P 0 v v = 1 := by simp [stepProb_zero]
  have hle : stepProb P 0 v v ≤ ∑ t ∈ T, stepProb P 0 v t :=
    Finset.single_le_sum (fun t _ => stepProb_nonneg hP 0 v t) hv
  linarith

theorem canReach_of_step {P : V → V → ℝ} (hP : IsStochastic P) {v w : V} {T : Finset V}
    (hvw : 0 < P v w) (hw : CanReach P w T) : CanReach P v T := by
  obtain ⟨k, hk⟩ := hw
  refine ⟨k + 1, ?_⟩
  have hsum : ∑ t ∈ T, stepProb P (k + 1) v t =
      ∑ u : V, P v u * ∑ t ∈ T, stepProb P k u t := by
    simp_rw [stepProb_succ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  rw [hsum]
  have hle : P v w * ∑ t ∈ T, stepProb P k w t ≤
      ∑ u : V, P v u * ∑ t ∈ T, stepProb P k u t :=
    Finset.single_le_sum
      (fun u _ => mul_nonneg (hP.nonneg v u)
        (Finset.sum_nonneg fun t _ => stepProb_nonneg hP k u t))
      (Finset.mem_univ w)
  linarith [mul_pos hvw hk]

/-- Helper extracting a positive-probability one-step successor from a `(k + 1)`-step reach. -/
theorem exists_pos_step_of_sum_stepProb_succ_pos {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} {k : ℕ} {x : V} (hx : 0 < ∑ t ∈ T, stepProb P (k + 1) x t) :
    ∃ u : V, 0 < P x u ∧ 0 < ∑ t ∈ T, stepProb P k u t := by
  have hsum : ∑ t ∈ T, stepProb P (k + 1) x t =
      ∑ u : V, P x u * ∑ t ∈ T, stepProb P k u t := by
    simp_rw [stepProb_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hsum] at hx
  obtain ⟨u, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hx)
  have hge : 0 ≤ P x u * ∑ t ∈ T, stepProb P k u t :=
    mul_nonneg (hP.nonneg x u) (Finset.sum_nonneg fun t _ => stepProb_nonneg hP k u t)
  have hpos : 0 < P x u * ∑ t ∈ T, stepProb P k u t := lt_of_le_of_ne hge (Ne.symm hne)
  have hxu : 0 < P x u := by
    by_contra hle
    have h0 : P x u = 0 := le_antisymm (not_lt.mp hle) (hP.nonneg x u)
    rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hu : 0 < ∑ t ∈ T, stepProb P k u t := by
    by_contra hle
    have h0 : ∑ t ∈ T, stepProb P k u t = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun t _ => stepProb_nonneg hP k u t)
    rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨u, hxu, hu⟩

theorem stepProb_pos_of_canReach_min {P : V → V → ℝ} (hP : IsStochastic P) {v : V}
    {T : Finset V} (h : CanReach P v T) :
    ∃ k < Fintype.card V, 0 < ∑ t ∈ T, stepProb P k v t := by
  classical
  let k := Nat.find h
  have hk : 0 < ∑ t ∈ T, stepProb P k v t := Nat.find_spec h
  have hmin : ∀ j < k, ∑ t ∈ T, stepProb P j v t ≤ 0 := fun j hj =>
    not_lt.mp (Nat.find_min h hj)
  have hpath : ∀ (m : ℕ) (x : V), 0 < ∑ t ∈ T, stepProb P m x t →
      ∃ f : Fin (m + 1) → V, f 0 = x ∧ f (Fin.last m) ∈ T ∧
        ∀ i : Fin m, 0 < P (f i.castSucc) (f i.succ) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      obtain ⟨t, ht, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hx)
      have hxt : x = t := by
        by_contra hne
        exact hpos (by simp [stepProb_zero, hne])
      subst hxt
      exact ⟨fun _ => x, rfl, ht, fun i => i.elim0⟩
    | succ m ih =>
      intro x hx
      obtain ⟨u, hxu, hu⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hx
      obtain ⟨g, hg0, hglast, hgstep⟩ := ih u hu
      refine ⟨Fin.cons (α := fun _ => V) x g, by simp, ?_, fun i => ?_⟩
      · simpa using hglast
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa [hg0] using hxu
        · simpa using hgstep j
  have hpath_pos : ∀ (m : ℕ) (f : Fin (m + 1) → V), f (Fin.last m) ∈ T →
      (∀ i : Fin m, 0 < P (f i.castSucc) (f i.succ)) →
      0 < ∑ t ∈ T, stepProb P m (f 0) t := by
    intro m
    induction m with
    | zero =>
      intro f hlast _
      have h1 : stepProb P 0 (f 0) (f 0) = 1 := by simp [stepProb_zero]
      have hle : stepProb P 0 (f 0) (f 0) ≤ ∑ t ∈ T, stepProb P 0 (f 0) t :=
        Finset.single_le_sum (fun t _ => stepProb_nonneg hP 0 (f 0) t) hlast
      linarith
    | succ m ih =>
      intro f hlast hstep
      have hlast' : (fun j : Fin (m + 1) => f j.succ) (Fin.last m) ∈ T := hlast
      have hrec : 0 < ∑ t ∈ T, stepProb P m (f 1) t :=
        ih (fun j => f j.succ) hlast' (fun j => hstep j.succ)
      have h01 : 0 < P (f 0) (f 1) := hstep 0
      have hsum : ∑ t ∈ T, stepProb P (m + 1) (f 0) t =
          ∑ u : V, P (f 0) u * ∑ t ∈ T, stepProb P m u t := by
        simp_rw [stepProb_succ]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      rw [hsum]
      have hle : P (f 0) (f 1) * ∑ t ∈ T, stepProb P m (f 1) t ≤
          ∑ u : V, P (f 0) u * ∑ t ∈ T, stepProb P m u t :=
        Finset.single_le_sum
          (fun u _ => mul_nonneg (hP.nonneg _ u)
            (Finset.sum_nonneg fun t _ => stepProb_nonneg hP m u t))
          (Finset.mem_univ (f 1))
      linarith [mul_pos h01 hrec]
  obtain ⟨f, hf0, hflast, hfstep⟩ := hpath k v hk
  refine ⟨k, ?_, hk⟩
  by_contra hge
  have hcard : Fintype.card V < Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hfab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have ha_lt_b : a.val < b.val := hlt
  have hb_le_k : b.val ≤ k := Nat.le_of_lt_succ b.isLt
  let d := b.val - a.val
  let m := k - d
  have hm_lt : m < k := by omega
  let g : Fin (m + 1) → V := fun i =>
    if hi : i.val ≤ a.val then f ⟨i.val, by omega⟩
    else f ⟨i.val + d, by omega⟩
  have hg0 : g 0 = v := by
    simp only [g, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hf0
  have hglast : g (Fin.last m) ∈ T := by
    by_cases ha : m ≤ a.val
    · have hb : b.val = k := by omega
      have hma : m = a.val := by omega
      simp only [g, Fin.val_last, ha, ↓reduceDIte]
      have hfeq : f ⟨m, by omega⟩ = f a := congrArg f (Fin.ext hma)
      have hfeq2 : f b = f (Fin.last k) := congrArg f (Fin.ext hb)
      rw [hfeq, hfab, hfeq2]
      exact hflast
    · simp only [g, Fin.val_last, ha, ↓reduceDIte]
      have hfeq : f ⟨m + d, by omega⟩ = f (Fin.last k) :=
        congrArg f (Fin.ext (by simp [m, d]; omega))
      rw [hfeq]
      exact hflast
  have hgstep : ∀ i : Fin m, 0 < P (g i.castSucc) (g i.succ) := by
    intro i
    have hi_lt : i.val < m := i.isLt
    by_cases h1 : i.val < a.val
    · have h1' : i.val ≤ a.val := le_of_lt h1
      have h2' : i.val + 1 ≤ a.val := h1
      simp only [g, Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
      exact hfstep ⟨i.val, by omega⟩
    · by_cases h2 : i.val = a.val
      · have h1' : i.val ≤ a.val := le_of_eq h2
        have h2' : ¬(i.val + 1 ≤ a.val) := by omega
        simp only [g, Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
        have hfa : f ⟨i.val, by omega⟩ = f b := (congrArg f (Fin.ext h2)).trans hfab
        have hfb : f ⟨i.val + 1 + d, by omega⟩ = f ⟨b.val + 1, by omega⟩ :=
          congrArg f (Fin.ext (by dsimp only [d]; omega))
        rw [hfa, hfb]
        exact hfstep ⟨b.val, by omega⟩
      · have h1' : ¬(i.val ≤ a.val) := by omega
        have h2' : ¬(i.val + 1 ≤ a.val) := by omega
        simp only [g, Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
        have hstep' := hfstep ⟨i.val + d, by omega⟩
        have heq1 : (⟨i.val + d, by omega⟩ : Fin k).castSucc = ⟨i.val + d, by omega⟩ := rfl
        have heq2 : (⟨i.val + d, by omega⟩ : Fin k).succ = ⟨i.val + 1 + d, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq1, heq2] at hstep'
        exact hstep'
  have hshort := hpath_pos m g hglast hgstep
  rw [hg0] at hshort
  linarith [hmin m hm_lt]

theorem canReach_iff_absorbing_stepProb_pos {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (v : V) :
    CanReach P v T ↔ 0 < ∑ t ∈ T, stepProb P (Fintype.card V) v t := by
  constructor
  · intro h
    obtain ⟨k, hk, hpos⟩ := stepProb_pos_of_canReach_min hP h
    have hle : ∑ t ∈ T, stepProb P k v t ≤ ∑ t ∈ T, stepProb P (Fintype.card V) v t :=
      Finset.sum_le_sum fun t ht => stepProb_absorbing_mono hP (hT t ht) v (le_of_lt hk)
    linarith
  · intro h
    exact ⟨Fintype.card V, h⟩

theorem reachAbsorbingProb_eq_zero_of_not_canReach {P : V → V → ℝ} (hP : IsStochastic P)
    {v : V} {T : Finset V} (h : ¬ CanReach P v T) {t : V} (ht : t ∈ T) :
    reachAbsorbingProb P v t = 0 := by
  refine le_antisymm ?_ (reachAbsorbingProb_nonneg hP v t)
  refine reachAbsorbingProb_le_of_forall_le fun k : ℕ => ?_
  have hsum : ∑ u ∈ T, stepProb P k v u ≤ 0 := by
    by_contra hpos
    exact h ⟨k, not_le.mp hpos⟩
  have hle : stepProb P k v t ≤ ∑ u ∈ T, stepProb P k v u :=
    Finset.single_le_sum (fun u _ => stepProb_nonneg hP k v u) ht
  linarith

theorem expectedReward_eq_zero_of_not_canReach {P : V → V → ℝ} (hP : IsStochastic P)
    {v : V} {T : Finset V} (h : ¬ CanReach P v T) (μ : V → ℝ) :
    expectedReward P T μ v = 0 := by
  rw [expectedReward_eq_sum_terminals]
  exact Finset.sum_eq_zero fun t ht => by
    rw [reachAbsorbingProb_eq_zero_of_not_canReach hP h ht, zero_mul]

/-- Superharmonic upper bound: any nonnegative function `m` dominating `μ` on `T` and satisfying
`∑ u, P v u * m u ≤ m v` for all `v` upper-bounds `expectedReward P T μ`. -/
theorem expectedReward_le_of_superharmonic {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (μ m : V → ℝ)
    (hm_nonneg : ∀ v, 0 ≤ m v) (hm_T : ∀ t ∈ T, μ t ≤ m t)
    (hm_super : ∀ v, ∑ u : V, P v u * m u ≤ m v) (v : V) :
    expectedReward P T μ v ≤ m v := by
  have hstep : ∀ k w, ∑ u : V, stepProb P k w u * m u ≤ m w := by
    intro k
    induction k with
    | zero => intro w; simp [stepProb_zero]
    | succ k ih =>
      intro w
      calc ∑ u : V, stepProb P (k + 1) w u * m u
          = ∑ z : V, P w z * ∑ u : V, stepProb P k z u * m u := by
              simp_rw [stepProb_succ, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by ring
        _ ≤ ∑ z : V, P w z * m z :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (hP.nonneg w z)
        _ ≤ m w := hm_super w
  refine le_of_tendsto (tendsto_stepReward_expectedReward hP hT μ v)
    (Eventually.of_forall fun k => ?_)
  calc ∑ t ∈ T, stepProb P k v t * μ t
      ≤ ∑ t ∈ T, stepProb P k v t * m t :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hm_T t ht) (stepProb_nonneg hP k v t)
    _ ≤ ∑ u : V, stepProb P k v u * m u :=
        Finset.sum_le_univ_sum_of_nonneg fun u =>
          mul_nonneg (stepProb_nonneg hP k v u) (hm_nonneg u)
    _ ≤ m v := hstep k v

/-- Subharmonic contraction lemma: if `d : V → ℝ` is nonnegative, vanishes outside the transient
set `U = {v | v ∉ T ∧ CanReach P v T}`, and satisfies `d v ≤ ∑ u, P v u * d u` everywhere,
then `d v = 0` for all `v`. -/
theorem eq_zero_of_subharmonic_on_transient {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (d : V → ℝ)
    (hd_nonneg : ∀ v, 0 ≤ d v)
    (hd_zero_T : ∀ t ∈ T, d t = 0)
    (hd_zero_unreach : ∀ v, ¬ CanReach P v T → d v = 0)
    (hd_step : ∀ v, d v ≤ ∑ u : V, P v u * d u) : ∀ v, d v = 0 := by
  classical
  let U : Finset V := Finset.univ.filter fun v => v ∉ T ∧ CanReach P v T
  have hd_zero_off : ∀ v, v ∉ U → d v = 0 := by
    intro v hv
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hv
    rcases hv with hvT | hnot
    · exact hd_zero_T v hvT
    · exact hd_zero_unreach v hnot
  have hd_iter : ∀ k v, d v ≤ ∑ u : V, stepProb P k v u * d u := by
    intro k
    induction k with
    | zero => intro v; simp [stepProb_zero]
    | succ k ih =>
      intro v
      calc d v ≤ ∑ z : V, P v z * d z := hd_step v
        _ ≤ ∑ z : V, P v z * ∑ u : V, stepProb P k z u * d u :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (hP.nonneg v z)
        _ = ∑ u : V, stepProb P (k + 1) v u * d u := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [stepProb_succ, Finset.sum_mul]
            exact Finset.sum_congr rfl fun z _ => by ring
  by_cases hU : U.Nonempty
  · let N := Fintype.card V
    obtain ⟨v₀, hv₀U, hv₀max⟩ := U.exists_max_image d hU
    have hcan : CanReach P v₀ T := (Finset.mem_filter.mp hv₀U).2.2
    have hhit_pos : 0 < ∑ t ∈ T, stepProb P N v₀ t :=
      (canReach_iff_absorbing_stepProb_pos hP hT v₀).mp hcan
    have hsum_U : ∑ u ∈ U, stepProb P N v₀ u ≤ 1 - ∑ t ∈ T, stepProb P N v₀ t := by
      have hdisj : Disjoint U T := Finset.disjoint_left.mpr fun u hu =>
        (Finset.mem_filter.mp hu).2.1
      have hsub : ∑ u ∈ U ∪ T, stepProb P N v₀ u ≤ 1 := by
        calc ∑ u ∈ U ∪ T, stepProb P N v₀ u
            ≤ ∑ u : V, stepProb P N v₀ u :=
              Finset.sum_le_univ_sum_of_nonneg fun u => stepProb_nonneg hP N v₀ u
          _ = 1 := stepProb_sum_eq_one hP N v₀
      rw [Finset.sum_union hdisj] at hsub
      linarith
    have hdv₀ : d v₀ ≤ (1 - ∑ t ∈ T, stepProb P N v₀ t) * d v₀ := by
      calc d v₀ ≤ ∑ u : V, stepProb P N v₀ u * d u := hd_iter N v₀
        _ = ∑ u ∈ U, stepProb P N v₀ u * d u := by
            rw [← Finset.sum_subset (Finset.subset_univ U)]
            intro u _ hu; rw [hd_zero_off u hu, mul_zero]
        _ ≤ ∑ u ∈ U, stepProb P N v₀ u * d v₀ :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (hv₀max u hu) (stepProb_nonneg hP N v₀ u)
        _ = (∑ u ∈ U, stepProb P N v₀ u) * d v₀ := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - ∑ t ∈ T, stepProb P N v₀ t) * d v₀ :=
            mul_le_mul_of_nonneg_right hsum_U (hd_nonneg v₀)
    have hdv₀_zero : d v₀ = 0 := by nlinarith [hd_nonneg v₀]
    intro v
    by_cases hv : v ∈ U
    · exact le_antisymm ((hv₀max v hv).trans_eq hdv₀_zero) (hd_nonneg v)
    · exact hd_zero_off v hv
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    intro v
    exact hd_zero_off v (by simp [hU])

/-- Harmonic uniqueness on states reaching `T`: if `r` agrees with `μ` on `T`, vanishes on states
that cannot reach `T`, and satisfies `r v = ∑ u, P v u * r u` on `V_S \ T`, then
`r = expectedReward P T μ`. -/
theorem eq_expectedReward_of_harmonic {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (μ r : V → ℝ)
    (hr_T : ∀ t ∈ T, r t = μ t)
    (hr_zero : ∀ v, ¬ CanReach P v T → r v = 0)
    (hr_harm : ∀ v, v ∉ T → CanReach P v T → r v = ∑ u : V, P v u * r u) :
    ∀ v, r v = expectedReward P T μ v := by
  have hd := eq_zero_of_subharmonic_on_transient hP hT
    (fun v => |r v - expectedReward P T μ v|)
    (fun _ => abs_nonneg _)
    (fun t ht => by simp [hr_T t ht, expectedReward_terminal hP hT μ ht])
    (fun v hnot => by simp [hr_zero v hnot, expectedReward_eq_zero_of_not_canReach hP hnot μ])
    (fun v => by
      by_cases hvT : v ∈ T
      · rw [hr_T v hvT, expectedReward_terminal hP hT μ hvT, sub_self, abs_zero]
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hP.nonneg v u) (abs_nonneg _)
      · by_cases hcan : CanReach P v T
        · have heq : r v - expectedReward P T μ v =
              ∑ u : V, P v u * (r u - expectedReward P T μ u) := by
            rw [hr_harm v hvT hcan, expectedReward_eq_sum hP hT μ v, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          calc |r v - expectedReward P T μ v|
              = |∑ u : V, P v u * (r u - expectedReward P T μ u)| := by rw [← heq]
            _ ≤ ∑ u : V, |P v u * (r u - expectedReward P T μ u)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ u : V, P v u * |r u - expectedReward P T μ u| :=
                Finset.sum_congr rfl fun u _ => by
                  rw [abs_mul, abs_of_nonneg (hP.nonneg v u)]
        · rw [hr_zero v hcan, expectedReward_eq_zero_of_not_canReach hP hcan μ, sub_self, abs_zero]
          exact Finset.sum_nonneg fun u _ => mul_nonneg (hP.nonneg v u) (abs_nonneg _))
  intro v
  exact sub_eq_zero.mp (abs_eq_zero.mp (hd v))

/-! ### First-passage decomposition stopping at a single state `u ∉ T` -/

/-- The modified transition matrix obtained by making state `u` absorbing. -/
def stopAt (P : V → V → ℝ) (u : V) (v w : V) : ℝ :=
  if v = u then (if w = u then 1 else 0) else P v w

omit [Fintype V] in
theorem stopAt_apply (P : V → V → ℝ) (u v w : V) :
    stopAt P u v w = if v = u then (if w = u then 1 else 0) else P v w := by
  rfl

theorem stopAt_isStochastic {P : V → V → ℝ} (hP : IsStochastic P) (u : V) :
    IsStochastic (stopAt P u) where
  nonneg v w := by
    unfold stopAt
    split_ifs <;> [norm_num; norm_num; exact hP.nonneg v w]
  row_sum v := by
    unfold stopAt
    split_ifs with hv
    · simp
    · exact hP.row_sum v

omit [Fintype V] in
theorem stopAt_self (P : V → V → ℝ) (u : V) : stopAt P u u u = 1 := by
  simp [stopAt]

omit [Fintype V] in
theorem stopAt_absorbing {P : V → V → ℝ} {u t : V} (ht : P t t = 1) :
    stopAt P u t t = 1 := by
  unfold stopAt
  split_ifs <;> [rfl; exact ht]

omit [Fintype V] in
theorem stopAt_of_ne (P : V → V → ℝ) {u v : V} (hv : v ≠ u) (w : V) :
    stopAt P u v w = P v w := by
  simp [stopAt, hv]

/-- **First-passage decomposition**: for any absorbing target set `T` and any state `u ∉ T`,
starting from any vertex `v`, the expected terminal reward under `P` equals the expected reward
collected before hitting `u` plus the probability of hitting `u` before `T` times the expected
terminal reward from `u`. -/
theorem firstPassage_decomposition {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (μ : V → ℝ) {u : V} (hu : u ∉ T) (v : V) :
    expectedReward P T μ v =
      expectedReward (stopAt P u) T μ v +
        reachAbsorbingProb (stopAt P u) v u * expectedReward P T μ u := by
  have hQ : IsStochastic (stopAt P u) := stopAt_isStochastic hP u
  let Tu : Finset V := insert u T
  have hTu : ∀ t ∈ Tu, stopAt P u t t = 1 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact stopAt_self P t
    · exact stopAt_absorbing (hT t ht')
  let μ' : V → ℝ := fun w => if w = u then expectedReward P T μ u else μ w
  have hr_eq : ∀ w, expectedReward P T μ w = expectedReward (stopAt P u) Tu μ' w := by
    refine eq_expectedReward_of_harmonic hQ hTu μ' (expectedReward P T μ) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · simp [μ']
      · have hne : t ≠ u := fun h => hu (h ▸ ht')
        simp [μ', hne, expectedReward_terminal hP hT μ ht']
    · intro w hnot
      have hnotP : ¬ CanReach P w T := by
        intro hcan
        have hreach_le : ∀ k x, 0 < ∑ t ∈ T, stepProb P k x t → CanReach (stopAt P u) x Tu := by
          intro k
          induction k with
          | zero =>
            intro x hx
            obtain ⟨t, ht, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hx)
            have hxt : x = t := by
              by_contra hne
              exact hpos (by simp [stepProb_zero, hne])
            exact canReach_of_mem hQ (Finset.mem_insert_of_mem (hxt ▸ ht))
          | succ k ih =>
            intro x hx
            by_cases hxu : x = u
            · exact canReach_of_mem hQ (hxu ▸ Finset.mem_insert_self u T)
            · obtain ⟨z, hxz, hz⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hx
              have hQxz : 0 < stopAt P u x z := by rwa [stopAt_of_ne P hxu z]
              exact canReach_of_step hQ hQxz (ih z hz)
        obtain ⟨k, hk⟩ := hcan
        exact hnot (hreach_le k w hk)
      exact expectedReward_eq_zero_of_not_canReach hP hnotP μ
    · intro w hw _
      have hwu : w ≠ u := fun h => hw (h ▸ Finset.mem_insert_self u T)
      rw [expectedReward_eq_sum hP hT μ w]
      exact Finset.sum_congr rfl fun z _ => by rw [stopAt_of_ne P hwu z]
  rw [hr_eq v, expectedReward_eq_sum_terminals, expectedReward_eq_sum_terminals]
  rw [Finset.sum_insert hu, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htu : t ≠ u := fun h => hu (h ▸ ht)
    simp [μ', htu]
  · simp [μ']

/-! ### Support equivalence -/

theorem canReach_iff_of_same_support {P Q : V → V → ℝ} (hP : IsStochastic P) (hQ : IsStochastic Q)
    (hsupp : ∀ v w, P v w = 0 ↔ Q v w = 0) (v : V) (T : Finset V) :
    CanReach P v T ↔ CanReach Q v T := by
  have hpos : ∀ a b, 0 < P a b ↔ 0 < Q a b := fun a b => by
    constructor <;> intro h
    · exact lt_of_le_of_ne (hQ.nonneg a b) (fun h0 => (ne_of_gt h) ((hsupp a b).mpr h0.symm))
    · exact lt_of_le_of_ne (hP.nonneg a b) (fun h0 => (ne_of_gt h) ((hsupp a b).mp h0.symm))
  have hstep : ∀ k a b, 0 < stepProb P k a b ↔ 0 < stepProb Q k a b := by
    intro k
    induction k with
    | zero => intro a b; by_cases h : a = b <;> simp [stepProb_zero, h]
    | succ k ih =>
      intro a b
      constructor <;> intro h
      · rw [stepProb_succ] at h ⊢
        obtain ⟨u, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
        have hge : 0 ≤ P a u * stepProb P k u b :=
          mul_nonneg (hP.nonneg a u) (stepProb_nonneg hP k u b)
        have hpu : 0 < P a u * stepProb P k u b := lt_of_le_of_ne hge (Ne.symm hne)
        have h1 : 0 < P a u := by
          by_contra hle
          have h0 : P a u = 0 := le_antisymm (not_lt.mp hle) (hP.nonneg a u)
          rw [h0, zero_mul] at hpu; exact lt_irrefl 0 hpu
        have h2 : 0 < stepProb P k u b := by
          by_contra hle
          have h0 : stepProb P k u b = 0 := le_antisymm (not_lt.mp hle) (stepProb_nonneg hP k u b)
          rw [h0, mul_zero] at hpu; exact lt_irrefl 0 hpu
        have hQpos : 0 < Q a u * stepProb Q k u b :=
          mul_pos ((hpos a u).mp h1) ((ih u b).mp h2)
        have hle := Finset.single_le_sum
          (fun z _ => mul_nonneg (hQ.nonneg a z) (stepProb_nonneg hQ k z b)) (Finset.mem_univ u)
        linarith
      · rw [stepProb_succ] at h ⊢
        obtain ⟨u, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
        have hge : 0 ≤ Q a u * stepProb Q k u b :=
          mul_nonneg (hQ.nonneg a u) (stepProb_nonneg hQ k u b)
        have hqu : 0 < Q a u * stepProb Q k u b := lt_of_le_of_ne hge (Ne.symm hne)
        have h1 : 0 < Q a u := by
          by_contra hle
          have h0 : Q a u = 0 := le_antisymm (not_lt.mp hle) (hQ.nonneg a u)
          rw [h0, zero_mul] at hqu; exact lt_irrefl 0 hqu
        have h2 : 0 < stepProb Q k u b := by
          by_contra hle
          have h0 : stepProb Q k u b = 0 := le_antisymm (not_lt.mp hle) (stepProb_nonneg hQ k u b)
          rw [h0, mul_zero] at hqu; exact lt_irrefl 0 hqu
        have hPpos : 0 < P a u * stepProb P k u b :=
          mul_pos ((hpos a u).mpr h1) ((ih u b).mpr h2)
        have hle := Finset.single_le_sum
          (fun z _ => mul_nonneg (hP.nonneg a z) (stepProb_nonneg hP k z b)) (Finset.mem_univ u)
        linarith
  constructor <;> rintro ⟨k, hk⟩
  · obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hk)
    have htpos : 0 < stepProb P k v t := lt_of_le_of_ne (stepProb_nonneg hP k v t) (Ne.symm hne)
    refine ⟨k, ?_⟩
    have hle := Finset.single_le_sum (fun u _ => stepProb_nonneg hQ k v u) ht
    linarith [(hstep k v t).mp htpos]
  · obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hk)
    have htpos : 0 < stepProb Q k v t := lt_of_le_of_ne (stepProb_nonneg hQ k v t) (Ne.symm hne)
    refine ⟨k, ?_⟩
    have hle := Finset.single_le_sum (fun u _ => stepProb_nonneg hP k v u) ht
    linarith [(hstep k v t).mpr htpos]

/-! ### State elimination exactness (for Frederiksen–Miltersen Theorem 4) -/

/-- State elimination matrix: removes transient state `u` (assuming `P u u < 1`), redirecting
transitions through `u` directly to `w ≠ u` with weight `P v w + P v u * P u w / (1 - P u u)`,
and isolating `u` as a self-loop. -/
@[expose] noncomputable def eliminateState (P : V → V → ℝ) (u : V) (v w : V) : ℝ :=
  if v = u then
    if w = u then 1 else 0
  else if w = u then
    0
  else
    P v w + P v u * (P u w / (1 - P u u))

omit [Fintype V] in
theorem eliminateState_self (P : V → V → ℝ) (u w : V) :
    eliminateState P u u w = if w = u then 1 else 0 := by
  simp [eliminateState]

omit [Fintype V] in
theorem eliminateState_of_ne_self (P : V → V → ℝ) {u v : V} (hv : v ≠ u) :
    eliminateState P u v u = 0 := by
  simp [eliminateState, hv]

omit [Fintype V] in
theorem eliminateState_of_ne_of_ne (P : V → V → ℝ) {u v w : V} (hv : v ≠ u) (hw : w ≠ u) :
    eliminateState P u v w = P v w + P v u * (P u w / (1 - P u u)) := by
  simp [eliminateState, hv, hw]

theorem eliminateState_isStochastic {P : V → V → ℝ} (hP : IsStochastic P) {u : V}
    (hu : P u u < 1) : IsStochastic (eliminateState P u) where
  nonneg v w := by
    unfold eliminateState
    split_ifs
    · norm_num
    · norm_num
    · norm_num
    · have h1 : 0 < 1 - P u u := by linarith
      exact add_nonneg (hP.nonneg v w)
        (mul_nonneg (hP.nonneg v u) (div_nonneg (hP.nonneg u w) h1.le))
  row_sum v := by
    by_cases hvu : v = u
    · subst hvu; simp [eliminateState]
    · have h1 : 0 < 1 - P u u := by linarith
      have hsum_u : ∑ w ∈ Finset.univ.erase u, P u w = 1 - P u u := by
        have h := Finset.add_sum_erase Finset.univ (fun w => P u w) (Finset.mem_univ u)
        rw [hP.row_sum u] at h
        linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have h0 : eliminateState P u v u = 0 := by simp [eliminateState, hvu]
      rw [h0, zero_add]
      have hbody : ∑ w ∈ Finset.univ.erase u, eliminateState P u v w =
          ∑ w ∈ Finset.univ.erase u, P v w +
          P v u * ((∑ w ∈ Finset.univ.erase u, P u w) / (1 - P u u)) := by
        calc ∑ w ∈ Finset.univ.erase u, eliminateState P u v w
            = ∑ w ∈ Finset.univ.erase u, (P v w + P v u * (P u w / (1 - P u u))) :=
              Finset.sum_congr rfl fun w hw => by
                simp [eliminateState, hvu, (Finset.mem_erase.mp hw).1]
          _ = ∑ w ∈ Finset.univ.erase u, P v w +
                ∑ w ∈ Finset.univ.erase u, P v u * (P u w / (1 - P u u)) :=
              Finset.sum_add_distrib
          _ = ∑ w ∈ Finset.univ.erase u, P v w +
                P v u * ((∑ w ∈ Finset.univ.erase u, P u w) / (1 - P u u)) := by
              congr 1
              rw [← Finset.mul_sum, ← Finset.sum_div]
      rw [hbody, hsum_u, div_self h1.ne', mul_one]
      have hrow := Finset.add_sum_erase Finset.univ (fun w => P v w) (Finset.mem_univ u)
      linarith [hP.row_sum v]

theorem eliminateState_absorbing {P : V → V → ℝ} (hP : IsStochastic P) {u t : V}
    (ht : P t t = 1) (htu : t ≠ u) : eliminateState P u t t = 1 := by
  have htu0 : P t u = 0 := hP.eq_zero_of_absorbing ht htu.symm
  simp [eliminateState, htu, ht, htu0]

/-- Exact state elimination preserves expected terminal rewards at every vertex `v ≠ u`. -/
theorem eliminateState_expectedReward {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (μ : V → ℝ) {u : V} (huT : u ∉ T)
    (hu : P u u < 1) {v : V} (hvu : v ≠ u) :
    expectedReward (eliminateState P u) T μ v = expectedReward P T μ v := by
  let Q := eliminateState P u
  have hQ : IsStochastic Q := eliminateState_isStochastic hP hu
  have hQT : ∀ t ∈ T, Q t t = 1 := fun t ht =>
    eliminateState_absorbing hP (hT t ht) (fun h => huT (h ▸ ht))
  have h1 : 0 < 1 - P u u := by linarith
  let r : V → ℝ := fun w => if w = u then 0 else expectedReward P T μ w
  have hr_eq : ∀ w, r w = expectedReward Q T μ w := by
    refine eq_expectedReward_of_harmonic hQ hQT μ r ?_ ?_ ?_
    · intro t ht
      have htu : t ≠ u := fun h => huT (h ▸ ht)
      simp [r, htu, expectedReward_terminal hP hT μ ht]
    · intro w hnot
      by_cases hwu : w = u
      · simp [r, hwu]
      · simp only [r, hwu, ↓reduceIte]
        have hnotP : ¬ CanReach P w T := by
          intro hcan
          have hPQ_edge : ∀ x y, x ≠ u → y ≠ u → 0 < P x y → 0 < Q x y := by
            intro x y hxu hyu hxy
            simp only [Q, eliminateState, hxu, hyu, ↓reduceIte]
            have hnn : 0 ≤ P x u * (P u y / (1 - P u u)) :=
              mul_nonneg (hP.nonneg x u) (div_nonneg (hP.nonneg u y) h1.le)
            linarith
          have hPQ_hop : ∀ x y, x ≠ u → y ≠ u → 0 < P x u → 0 < P u y → 0 < Q x y := by
            intro x y hxu hyu hxu' huy'
            simp only [Q, eliminateState, hxu, hyu, ↓reduceIte]
            linarith [hP.nonneg x y, mul_pos hxu' (div_pos huy' h1)]
          have hproj : ∀ k x, x ≠ u → 0 < ∑ t ∈ T, stepProb P k x t → CanReach Q x T := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
              intro x hxu hx
              cases k with
              | zero =>
                obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hx)
                have : x = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
                exact canReach_of_mem hQ (this ▸ ht)
              | succ k =>
                obtain ⟨z, hPxz, hzk⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hx
                by_cases hzu : z = u
                · subst hzu
                  classical
                  have hex : ∃ m, 0 < ∑ t ∈ T, stepProb P m z t := ⟨k, hzk⟩
                  have hm_le : Nat.find hex ≤ k := Nat.find_min' hex hzk
                  have hm_pos : 0 < ∑ t ∈ T, stepProb P (Nat.find hex) z t := Nat.find_spec hex
                  have hm_min : ∀ j < Nat.find hex, ∑ t ∈ T, stepProb P j z t ≤ 0 := fun j hj =>
                    not_lt.mp (Nat.find_min hex hj)
                  generalize hm_eq : Nat.find hex = m at hm_le hm_pos hm_min
                  cases m with
                  | zero =>
                    obtain ⟨t, ht, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hm_pos)
                    have : z = t := by by_contra h; exact hne0 (by simp [stepProb_zero, h])
                    exact absurd (this ▸ ht) huT
                  | succ m =>
                    obtain ⟨y, hPzy, hym⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hm_pos
                    have hyz : y ≠ z := by
                      rintro rfl
                      linarith [hm_min m (Nat.lt_succ_self m)]
                    exact canReach_of_step hQ (hPQ_hop x y hxu hyz hPxz hPzy)
                      (ih m (by omega) y hyz hym)
                · exact canReach_of_step hQ (hPQ_edge x z hxu hzu hPxz)
                    (ih k (Nat.lt_succ_self k) z hzu hzk)
          obtain ⟨k, hk⟩ := hcan
          exact hnot (hproj k w hwu hk)
        exact expectedReward_eq_zero_of_not_canReach hP hnotP μ
    · intro w _ hcan
      by_cases hwu : w = u
      · subst hwu
        exfalso
        obtain ⟨k, hk⟩ := hcan
        have hzero : ∑ t ∈ T, stepProb Q k w t = 0 :=
          Finset.sum_eq_zero fun t ht =>
            stepProb_absorbing_ne hQ (by simp [Q, eliminateState])
              (show t ≠ w from fun h => huT (h ▸ ht)) k
        linarith
      · simp only [r, hwu, ↓reduceIte]
        have he_u : expectedReward P T μ u =
            (∑ z ∈ Finset.univ.erase u, P u z * expectedReward P T μ z) / (1 - P u u) := by
          have h := expectedReward_eq_sum hP hT μ u
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at h
          exact eq_div_of_mul_eq h1.ne' (by linarith)
        have he_w := expectedReward_eq_sum hP hT μ w
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at he_w
        rw [he_w, he_u, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hq0 : Q w u * r u = 0 := by simp [r]
        rw [hq0, zero_add]
        calc P w u * ((∑ z ∈ Finset.univ.erase u, P u z * expectedReward P T μ z) / (1 - P u u)) +
              ∑ z ∈ Finset.univ.erase u, P w z * expectedReward P T μ z
            = ∑ z ∈ Finset.univ.erase u,
                (P w z + P w u * (P u z / (1 - P u u))) * expectedReward P T μ z := by
                rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun z _ => by ring
          _ = ∑ z ∈ Finset.univ.erase u, Q w z * r z :=
                Finset.sum_congr rfl fun z hz => by
                  have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
                  simp [Q, eliminateState, r, hwu, hzu]
  have hv := hr_eq v
  simp only [r, hvu, ↓reduceIte] at hv
  exact hv.symm

end MarkovChainCore

end Papers.arxiv_2508_15356
