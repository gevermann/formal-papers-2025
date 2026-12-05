module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Bringolf, Anne-Laure Ehresmann,
   Hovhannes A. Harutyunyan, "A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle
   Graphs", arXiv:2509.26426, https://arxiv.org/abs/2509.26426. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26426.KCycleGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Broadcast Time Lower Bounds on `k`-Cycle Graphs

Formalizes the lower bounds of Section 2 (`Lemma 1`, and the
sharp repaired form of `Lemma 2`) together with:
* a concrete compiling counterexample to the literal `j > m` form of `Lemma 2` (`k = 2`,
  `l_1 = l_2 = 3`, `m = 1`, `j = 2`, `d = 1`, where `b(w) = 3 < 4`), and
* the total-capacity pigeonhole lower bounds used in the Appendix optimality theorems.

## Main definitions

* `Papers.arxiv_2509_26426.centerCallsTo`: rounds in which `center` calls into cycle `C_i`.

## Main results

* `Papers.arxiv_2509_26426.cycle_capacity_bound`: for any cycle `C_i` not containing the
  originator, `1 ≤ |R_i| ≤ 2` and `l_i ≤ ∑ r ∈ R_i, (T - r)`.
* `Papers.arxiv_2509_26426.lemma1_numCycles_add_one_le`: `b(v_c, G) ≥ k + 1` (`Lemma 1(1)`).
* `Papers.arxiv_2509_26426.lemma1_cycle_lower_bound`: `b(v_c, G) ≥ ⌈(l_j + 2j - 1)/2⌉`
  (`Lemma 1(2)`).
* `Papers.arxiv_2509_26426.lemma2_lower_bound_of_lt`: sharp `j < m` bound
  `b(w, G) ≥ d + ⌈(l_j + 2j - 1)/2⌉`.
* `Papers.arxiv_2509_26426.lemma2_lower_bound_of_gt`: sharp `j > m` bound
  `b(w, G) ≥ d + ⌈(l_j + 2j - 3)/2⌉`.
* `Papers.arxiv_2509_26426.lemma2_literal_counterexample`: disproof of the literal `j > m`
  formula `d + ⌈(l_j + 2j - 2)/2⌉` on `k = 2, l = [3, 3]`.
* `Papers.arxiv_2509_26426.sum_cycleLen_le_triangular` &
  `Papers.arxiv_2509_26426.sum_cycleLen_le_two_mul_cap`: pigeonhole total-capacity bounds.
-/

public section

namespace Papers.arxiv_2509_26426

/-- The finset of `0`-based call rounds `r : Fin T` in which `center` calls some vertex on
cycle `C_{i+1}`. -/
noncomputable def centerCallsTo {K : KCycleGraph} {v : KCycleVertex K} {T : ℕ}
    (S : BroadcastScheme K.toSimpleGraph v T) (i : Fin K.numCycles) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun r ↦ ∃ p : Fin (K.cycleLen i), S.calls r .center = some (.cycle i p)

/-- Membership characterization for `centerCallsTo`. -/
theorem mem_centerCallsTo_iff {K : KCycleGraph} {v : KCycleVertex K} {T : ℕ}
    (S : BroadcastScheme K.toSimpleGraph v T) (i : Fin K.numCycles) (r : Fin T) :
    r ∈ centerCallsTo S i ↔ ∃ p : Fin (K.cycleLen i), S.calls r .center = some (.cycle i p) := by
  classical
  simp only [centerCallsTo, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `center` makes at most one call per round, so the call-round sets `centerCallsTo S i` are
pairwise disjoint across distinct cycles. -/
theorem centerCallsTo_disjoint {K : KCycleGraph} {v : KCycleVertex K} {T : ℕ}
    (S : BroadcastScheme K.toSimpleGraph v T) :
    Pairwise fun i j : Fin K.numCycles ↦ Disjoint (centerCallsTo S i) (centerCallsTo S j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro r hri hrj
  rw [mem_centerCallsTo_iff] at hri hrj
  obtain ⟨p, hp⟩ := hri
  obtain ⟨q, hq⟩ := hrj
  have heq : KCycleVertex.cycle i p = KCycleVertex.cycle j q :=
    Option.some.inj (hp.symm.trans hq)
  exact hij (KCycleVertex.cycle.inj heq).1

/-- No vertex can receive a call in two distinct rounds. -/
theorem call_receiver_round_unique {V : Type*} {G : SimpleGraph V} {v : V} {T : ℕ}
    (S : BroadcastScheme G v T) {r₁ r₂ : Fin T} {u₁ u₂ w : V}
    (h₁ : S.calls r₁ u₁ = some w) (h₂ : S.calls r₂ u₂ = some w) : r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hw1 : w ∈ informedAt {v} S.calls (r₁.val + 1) := by
      rw [informedAt_succ_of_lt {v} S.calls r₁.isLt]
      exact Or.inr ⟨u₁, h₁⟩
    have hw2 : w ∈ informedAt {v} S.calls r₂.val :=
      informedAt_mono {v} S.calls (Nat.succ_le_of_lt hlt) hw1
    exact S.receiver_uninformed r₂ u₂ w h₂ hw2
  · have hw2 : w ∈ informedAt {v} S.calls (r₂.val + 1) := by
      rw [informedAt_succ_of_lt {v} S.calls r₂.isLt]
      exact Or.inr ⟨u₂, h₂⟩
    have hw1 : w ∈ informedAt {v} S.calls r₁.val :=
      informedAt_mono {v} S.calls (Nat.succ_le_of_lt hlt) hw2
    exact S.receiver_uninformed r₁ u₁ w h₁ hw1

/-- `center` has only two neighbors on each cycle `C_i` (`pos = 0` and `pos = l_i - 1`), so
`center` can call into `C_i` in at most `2` rounds. -/
theorem centerCallsTo_card_le_two {K : KCycleGraph} {v : KCycleVertex K} {T : ℕ}
    (S : BroadcastScheme K.toSimpleGraph v T) (i : Fin K.numCycles) :
    (centerCallsTo S i).card ≤ 2 := by
  classical
  have hli2 : 2 ≤ K.cycleLen i := K.two_le_cycleLen i
  let p0 : Fin (K.cycleLen i) := ⟨0, by omega⟩
  let pLast : Fin (K.cycleLen i) := ⟨K.cycleLen i - 1, by omega⟩
  have hsub : centerCallsTo S i ⊆
      (centerCallsTo S i).filter (fun r ↦ S.calls r .center = some (.cycle i p0)) ∪
      (centerCallsTo S i).filter (fun r ↦ S.calls r .center = some (.cycle i pLast)) := by
    intro r hr
    rw [mem_centerCallsTo_iff] at hr
    obtain ⟨p, hp⟩ := hr
    have hadj := S.adj r .center (.cycle i p) hp
    rw [KCycleGraph.adj_center_cycle_iff] at hadj
    rw [Finset.mem_union]
    rcases hadj with h0 | hlast
    · left
      rw [Finset.mem_filter]
      refine ⟨(mem_centerCallsTo_iff S i r).mpr ⟨p, hp⟩, ?_⟩
      have hpeq : p = p0 := Fin.ext (by dsimp only [p0]; exact h0)
      exact hpeq ▸ hp
    · right
      rw [Finset.mem_filter]
      refine ⟨(mem_centerCallsTo_iff S i r).mpr ⟨p, hp⟩, ?_⟩
      have hpeq : p = pLast := Fin.ext (by dsimp only [pLast]; omega)
      exact hpeq ▸ hp
  have hcard_one : ∀ w : KCycleVertex K,
      ((centerCallsTo S i).filter (fun r ↦ S.calls r .center = some w)).card ≤ 1 := by
    intro w
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    rw [Finset.mem_filter] at hr₁ hr₂
    exact call_receiver_round_unique S hr₁.2 hr₂.2
  calc (centerCallsTo S i).card
      ≤ ((centerCallsTo S i).filter (fun r ↦ S.calls r .center = some (.cycle i p0)) ∪
          (centerCallsTo S i).filter (fun r ↦ S.calls r .center = some (.cycle i pLast))).card :=
        Finset.card_le_card hsub
    _ ≤ ((centerCallsTo S i).filter (fun r ↦ S.calls r .center = some (.cycle i p0))).card +
        ((centerCallsTo S i).filter (fun r ↦ S.calls r .center = some (.cycle i pLast))).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (hcard_one _) (hcard_one _)

/-- Step identity for the cumulative wave-capacity sum `∑_{r ∈ R, r < t} (t - r)`. -/
theorem sum_filter_lt_succ {T : ℕ} (R : Finset (Fin T)) (t : ℕ) :
    ∑ r ∈ R.filter (fun r : Fin T ↦ r.val < t + 1), (t + 1 - r.val) =
      (∑ r ∈ R.filter (fun r : Fin T ↦ r.val < t), (t - r.val)) +
        (R.filter (fun r : Fin T ↦ r.val < t + 1)).card := by
  classical
  have hsplit : R.filter (fun r : Fin T ↦ r.val < t + 1) =
      R.filter (fun r : Fin T ↦ r.val < t) ∪ R.filter (fun r : Fin T ↦ r.val = t) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hr, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
    · rintro (⟨hr, hlt⟩ | ⟨hr, heq⟩)
      · exact ⟨hr, Nat.lt_succ_of_lt hlt⟩
      · exact ⟨hr, by omega⟩
  have hdisj : Disjoint (R.filter (fun r : Fin T ↦ r.val < t))
      (R.filter (fun r : Fin T ↦ r.val = t)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj]
  have h1 : ∑ r ∈ R.filter (fun r : Fin T ↦ r.val < t), (t + 1 - r.val) =
      (∑ r ∈ R.filter (fun r : Fin T ↦ r.val < t), (t - r.val)) +
        (R.filter (fun r : Fin T ↦ r.val < t)).card := by
    have hcard_sum : (R.filter (fun r : Fin T ↦ r.val < t)).card =
        ∑ _r ∈ R.filter (fun r : Fin T ↦ r.val < t), 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter] at hr
    omega
  have h2 : ∑ r ∈ R.filter (fun r : Fin T ↦ r.val = t), (t + 1 - r.val) =
      (R.filter (fun r : Fin T ↦ r.val = t)).card := by
    have hcard_sum : (R.filter (fun r : Fin T ↦ r.val = t)).card =
        ∑ _r ∈ R.filter (fun r : Fin T ↦ r.val = t), 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter] at hr
    omega
  rw [h1, h2]
  omega

/-- Fundamental wave-capacity bound for any cycle `C_i` not containing the originator `v`:
`center` must call `C_i` at least once and at most twice, and the cycle length `l_i` cannot
exceed the total wave capacity `∑ r ∈ centerCallsTo S i, (T - r)`. -/
theorem cycle_capacity_bound {K : KCycleGraph} {v : KCycleVertex K} {T : ℕ}
    (S : BroadcastScheme K.toSimpleGraph v T) (i : Fin K.numCycles)
    (hv : ∀ p : Fin (K.cycleLen i), v ≠ .cycle i p) :
    1 ≤ (centerCallsTo S i).card ∧
      (centerCallsTo S i).card ≤ 2 ∧
      K.cycleLen i ≤ ∑ r ∈ centerCallsTo S i, (T - r.val) := by
  classical
  have hli2 : 2 ≤ K.cycleLen i := K.two_le_cycleLen i
  let p0 : Fin (K.cycleLen i) := ⟨0, by omega⟩
  let pLast : Fin (K.cycleLen i) := ⟨K.cycleLen i - 1, by omega⟩
  have hp0_ne_pLast : p0 ≠ pLast := by
    intro h
    have := congrArg Fin.val h
    dsimp only [p0, pLast] at this
    omega
  have hinv : ∀ t ≤ T, ∃ a b : ℕ, a + b ≤ K.cycleLen i ∧
      (∀ p : Fin (K.cycleLen i),
        KCycleVertex.cycle i p ∈ informedAt {v} S.calls t ↔
          p.val < a ∨ K.cycleLen i - b ≤ p.val) ∧
      (0 < a → ∃ r ∈ (centerCallsTo S i).filter (fun r ↦ r.val < t),
        S.calls r .center = some (.cycle i p0)) ∧
      (0 < b → ∃ r ∈ (centerCallsTo S i).filter (fun r ↦ r.val < t),
        S.calls r .center = some (.cycle i pLast)) ∧
      a + b ≤ ∑ r ∈ (centerCallsTo S i).filter (fun r ↦ r.val < t), (t - r.val) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, 0, by omega, ?_, by omega, by omega, by simp⟩
      intro p
      simp only [informedAt_zero, Set.mem_singleton_iff, Nat.not_lt_zero, Nat.sub_zero,
        false_or, not_le.mpr p.isLt, iff_false]
      exact (hv p).symm
    | succ t ih =>
      intro ht
      obtain ⟨a, b, hab, hchar, ha_call, hb_call, hcap⟩ := ih (Nat.le_of_succ_le ht)
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      let r_cur : Fin T := ⟨t, ht_lt⟩
      have hnew_pos : ∀ p : Fin (K.cycleLen i),
          KCycleVertex.cycle i p ∈ informedAt {v} S.calls (t + 1) →
          KCycleVertex.cycle i p ∉ informedAt {v} S.calls t →
          (p.val = a ∧ ∃ r ∈ (centerCallsTo S i).filter (fun r ↦ r.val < t + 1),
            S.calls r .center = some (.cycle i p0)) ∨
          (p.val + 1 = K.cycleLen i - b ∧
            ∃ r ∈ (centerCallsTo S i).filter (fun r ↦ r.val < t + 1),
              S.calls r .center = some (.cycle i pLast)) := by
        intro p hmem hnotmem
        rw [informedAt_succ_of_lt {v} S.calls ht_lt] at hmem
        rcases hmem with hmem | ⟨u, hu⟩
        · exact absurd hmem hnotmem
        · have hp_mid : a ≤ p.val ∧ p.val < K.cycleLen i - b := by
            have hn := (hchar p).not.mp hnotmem
            push Not at hn
            exact hn
          have hadj := S.adj r_cur u (.cycle i p) hu
          have hsend := S.sender_informed r_cur u (.cycle i p) hu
          cases u with
          | center =>
            rw [KCycleGraph.adj_center_cycle_iff] at hadj
            rcases hadj with hp0 | hplast
            · left
              refine ⟨by omega, r_cur, ?_, ?_⟩
              · rw [Finset.mem_filter]
                exact ⟨(mem_centerCallsTo_iff S i r_cur).mpr ⟨p, hu⟩, Nat.lt_succ_self t⟩
              · have hpeq : p = p0 := Fin.ext (by dsimp only [p0]; exact hp0)
                exact hpeq ▸ hu
            · right
              refine ⟨by omega, r_cur, ?_, ?_⟩
              · rw [Finset.mem_filter]
                exact ⟨(mem_centerCallsTo_iff S i r_cur).mpr ⟨p, hu⟩, Nat.lt_succ_self t⟩
              · have hpeq : p = pLast := Fin.ext (by dsimp only [pLast]; omega)
                exact hpeq ▸ hu
          | cycle j q =>
            rw [KCycleGraph.adj_cycle_cycle_iff] at hadj
            obtain ⟨hji, hstep⟩ := hadj
            subst hji
            have hq := (hchar q).mp hsend
            rcases hq with hqa | hqb
            · left
              have hpa : p.val = a := by omega
              obtain ⟨r, hr, hrc⟩ := ha_call (by omega)
              rw [Finset.mem_filter] at hr
              exact ⟨hpa, r, Finset.mem_filter.mpr ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩, hrc⟩
            · right
              have hpb : p.val + 1 = K.cycleLen j - b := by omega
              obtain ⟨r, hr, hrc⟩ := hb_call (by omega)
              rw [Finset.mem_filter] at hr
              exact ⟨hpb, r, Finset.mem_filter.mpr ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩, hrc⟩
      let hasA : Prop :=
        a < K.cycleLen i - b ∧
        (∃ p : Fin (K.cycleLen i), p.val = a ∧
          KCycleVertex.cycle i p ∈ informedAt {v} S.calls (t + 1)) ∧
        (∃ r ∈ (centerCallsTo S i).filter (fun r ↦ r.val < t + 1),
          S.calls r .center = some (.cycle i p0))
      let a' : ℕ := if hasA then a + 1 else a
      let hasB : Prop :=
        a' < K.cycleLen i - b ∧
        (∃ p : Fin (K.cycleLen i), p.val + 1 = K.cycleLen i - b ∧
          KCycleVertex.cycle i p ∈ informedAt {v} S.calls (t + 1)) ∧
        (∃ r ∈ (centerCallsTo S i).filter (fun r ↦ r.val < t + 1),
          S.calls r .center = some (.cycle i pLast))
      let b' : ℕ := if hasB then b + 1 else b
      have ha'b' : a' + b' ≤ K.cycleLen i := by
        by_cases hA : hasA <;> by_cases hB : hasB
        · have h1 := hA.1; have h2 := hB.1
          simp only [a', b', hA, hB, ↓reduceIte] at h2 ⊢
          omega
        · have h1 := hA.1
          simp only [a', b', hA, hB, ↓reduceIte]
          omega
        · have h2 := hB.1
          simp only [a', b', hA, hB, ↓reduceIte] at h2 ⊢
          omega
        · simp only [a', b', hA, hB, ↓reduceIte]
          omega
      refine ⟨a', b', ha'b', ?_, ?_, ?_, ?_⟩
      · intro p
        constructor
        · intro hmem
          by_cases hold : KCycleVertex.cycle i p ∈ informedAt {v} S.calls t
          · have hq := (hchar p).mp hold
            have ha_le : a ≤ a' := by dsimp only [a']; split <;> omega
            have hb_le : b ≤ b' := by dsimp only [b']; split <;> omega
            omega
          · rcases hnew_pos p hmem hold with ⟨hpa, hrA⟩ | ⟨hpb, hrB⟩
            · have hlt : a < K.cycleLen i - b := by
                have hn := (hchar p).not.mp hold; push Not at hn; omega
              have hA : hasA := ⟨hlt, ⟨p, hpa, hmem⟩, hrA⟩
              have ha'eq : a' = a + 1 := by simp only [a', hA, ↓reduceIte]
              omega
            · have hlt : a < K.cycleLen i - b := by
                have hn := (hchar p).not.mp hold; push Not at hn; omega
              by_cases hpa' : p.val < a'
              · exact Or.inl hpa'
              · have hlt' : a' < K.cycleLen i - b := by omega
                have hB : hasB := ⟨hlt', ⟨p, hpb, hmem⟩, hrB⟩
                have hb'eq : b' = b + 1 := by simp only [b', hB, ↓reduceIte]
                omega
        · intro hrange
          by_cases hold : p.val < a ∨ K.cycleLen i - b ≤ p.val
          · exact informedAt_mono {v} S.calls (Nat.le_succ t) ((hchar p).mpr hold)
          · push Not at hold
            rcases hrange with hltA | hgeB
            · have hA : hasA := by
                by_contra hnA
                have : a' = a := by simp only [a', hnA, ↓reduceIte]
                omega
              have hpa : p.val = a := by
                have : a' = a + 1 := by simp only [a', hA, ↓reduceIte]
                omega
              obtain ⟨p', hp'v, hp'mem⟩ := hA.2.1
              have : p = p' := Fin.ext (hpa.trans hp'v.symm)
              exact this ▸ hp'mem
            · have hB : hasB := by
                by_contra hnB
                have : b' = b := by simp only [b', hnB, ↓reduceIte]
                omega
              have hpb : p.val + 1 = K.cycleLen i - b := by
                have : b' = b + 1 := by simp only [b', hB, ↓reduceIte]
                omega
              obtain ⟨p', hp'v, hp'mem⟩ := hB.2.1
              have : p = p' := Fin.ext (by omega)
              exact this ▸ hp'mem
      · intro ha'_pos
        by_cases hA : hasA
        · exact hA.2.2
        · have ha_eq : a' = a := by simp only [a', hA, ↓reduceIte]
          obtain ⟨r, hr, hrc⟩ := ha_call (by omega)
          rw [Finset.mem_filter] at hr
          exact ⟨r, Finset.mem_filter.mpr ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩, hrc⟩
      · intro hb'_pos
        by_cases hB : hasB
        · exact hB.2.2
        · have hb_eq : b' = b := by simp only [b', hB, ↓reduceIte]
          obtain ⟨r, hr, hrc⟩ := hb_call (by omega)
          rw [Finset.mem_filter] at hr
          exact ⟨r, Finset.mem_filter.mpr ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩, hrc⟩
      · rw [sum_filter_lt_succ]
        have hstep_card : (a' - a) + (b' - b) ≤
            ((centerCallsTo S i).filter (fun r ↦ r.val < t + 1)).card := by
          dsimp only [a', b']
          by_cases hA : hasA <;> by_cases hB : hasB
          · simp only [hA, hB, ↓reduceIte, Nat.add_sub_cancel_left]
            obtain ⟨rA, hrA, hcA⟩ := hA.2.2
            obtain ⟨rB, hrB, hcB⟩ := hB.2.2
            have hne_r : rA ≠ rB := by
              intro heq
              rw [heq] at hcA
              have hp_eq : KCycleVertex.cycle i p0 = KCycleVertex.cycle i pLast :=
                Option.some.inj (hcA.symm.trans hcB)
              exact hp0_ne_pLast (eq_of_heq (KCycleVertex.cycle.inj hp_eq).2)
            have hsub : ({rA, rB} : Finset (Fin T)) ⊆
                (centerCallsTo S i).filter (fun r ↦ r.val < t + 1) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            calc 1 + 1 = ({rA, rB} : Finset (Fin T)).card :=
                  (Finset.card_pair hne_r).symm
              _ ≤ ((centerCallsTo S i).filter (fun r ↦ r.val < t + 1)).card :=
                  Finset.card_le_card hsub
          · simp only [hA, hB, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self, add_zero]
            obtain ⟨rA, hrA, _⟩ := hA.2.2
            exact Finset.card_pos.mpr ⟨rA, hrA⟩
          · simp only [hA, hB, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self, zero_add]
            obtain ⟨rB, hrB, _⟩ := hB.2.2
            exact Finset.card_pos.mpr ⟨rB, hrB⟩
          · simp only [hA, hB, ↓reduceIte, Nat.sub_self, add_zero, Nat.zero_le]
        have ha_le : a ≤ a' := by dsimp only [a']; split <;> omega
        have hb_le : b ≤ b' := by dsimp only [b']; split <;> omega
        omega
  obtain ⟨a, b, hab, hchar, _, _, hcap⟩ := hinv T le_rfl
  have hfilter_all : (centerCallsTo S i).filter (fun r : Fin T ↦ r.val < T) =
      centerCallsTo S i := by
    ext r
    simp only [Finset.mem_filter, r.isLt, and_true]
  rw [hfilter_all] at hcap
  have hab_eq : a + b = K.cycleLen i := by
    by_contra hlt
    have hlt' : a + b < K.cycleLen i := by omega
    let p : Fin (K.cycleLen i) := ⟨a, by omega⟩
    have hmem := (hchar p).mp (S.complete (.cycle i p))
    dsimp only [p] at hmem
    omega
  have hcap' : K.cycleLen i ≤ ∑ r ∈ centerCallsTo S i, (T - r.val) := hab_eq ▸ hcap
  have hpos : 1 ≤ (centerCallsTo S i).card := by
    by_contra h0
    have hempty : centerCallsTo S i = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty] at hcap'
    omega
  exact ⟨hpos, centerCallsTo_card_le_two S i, hcap'⟩

/-- From `cycle_capacity_bound`, any cycle `C_i` (not containing the originator) whose earliest
call from `center` occurs at round `r_min` satisfies `l_i ≤ 2 * T - 2 * r_min - 1`. -/
private theorem cycleLen_le_of_min_call {K : KCycleGraph} {v : KCycleVertex K} {T : ℕ}
    (S : BroadcastScheme K.toSimpleGraph v T) (i : Fin K.numCycles)
    (hv : ∀ p : Fin (K.cycleLen i), v ≠ .cycle i p)
    (hne : (centerCallsTo S i).Nonempty) :
    K.cycleLen i ≤ 2 * T - 2 * ((centerCallsTo S i).min' hne).val - 1 := by
  obtain ⟨_, hle2, hcap⟩ := cycle_capacity_bound S i hv
  let r1 := (centerCallsTo S i).min' hne
  let r2 := (centerCallsTo S i).max' hne
  have hr1_mem : r1 ∈ centerCallsTo S i := Finset.min'_mem _ hne
  have hr2_mem : r2 ∈ centerCallsTo S i := Finset.max'_mem _ hne
  have hr1_lt : r1.val < T := r1.isLt
  by_cases h12 : r1 = r2
  · have hsing : centerCallsTo S i = {r1} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hr1_mem, fun x hx ↦ ?_⟩
      have h1 : r1 ≤ x := Finset.min'_le _ _ hx
      have h2 : x ≤ r2 := Finset.le_max' _ _ hx
      rw [← h12] at h2
      exact le_antisymm h2 h1
    rw [hsing, Finset.sum_singleton] at hcap
    omega
  · have hr1_lt_r2 : r1.val < r2.val := by
      have hle : r1 ≤ r2 := Finset.min'_le _ _ hr2_mem
      exact lt_of_le_of_ne hle (Fin.val_ne_of_ne h12)
    have hpair : centerCallsTo S i = {r1, r2} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hr1_mem
        · exact hr2_mem
      · rw [Finset.card_pair h12]; exact hle2
    rw [hpair, Finset.sum_pair h12] at hcap
    omega

/-- Pigeonhole on injective maps from a finset `I` into `ℕ` bounded below by `d`:
some element `i ∈ I` maps to at least `d + I.card - 1`. -/
private theorem exists_le_of_injOn_ge {α : Type*} {I : Finset α} (hI : I.Nonempty)
    (f : α → ℕ) (d : ℕ) (hge : ∀ i ∈ I, d ≤ f i)
    (hinj : Set.InjOn f (I : Set α)) :
    ∃ i ∈ I, d + I.card - 1 ≤ f i := by
  classical
  by_contra hall
  push Not at hall
  have hsub : I.image f ⊆ Finset.Ico d (d + I.card - 1) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [Finset.mem_Ico]
    exact ⟨hge i hi, hall i hi⟩
  have hcard1 : (I.image f).card = I.card := Finset.card_image_of_injOn hinj
  have hcard2 : (Finset.Ico d (d + I.card - 1)).card = I.card - 1 := by
    rw [Nat.card_Ico]
    have := Finset.card_pos.mpr hI
    omega
  have hle := Finset.card_le_card hsub
  have := Finset.card_pos.mpr hI
  omega

/-- **Lemma 1, Part 1** (`\label{lma:lower_bounds_lemma}`, `arXiv:2509.26426`):
when the originator is the central vertex `v_c`, `b(v_c, G_k) ≥ k + 1`. -/
theorem lemma1_numCycles_add_one_le (K : KCycleGraph) :
    K.numCycles + 1 ≤ broadcastTime K.toSimpleGraph .center := by
  rw [le_broadcastTime_iff K.connected]
  intro T ⟨S⟩
  have hne : ∀ i : Fin K.numCycles, (centerCallsTo S i).Nonempty := fun i ↦
    Finset.card_pos.mp (by
      have := (cycle_capacity_bound S i (fun p h ↦ by cases h)).1
      omega)
  let f : Fin K.numCycles → ℕ := fun i ↦ ((centerCallsTo S i).min' (hne i)).val
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin K.numCycles)) := by
    intro i _ j _ hij
    by_contra hne_ij
    have hr_eq : (centerCallsTo S i).min' (hne i) = (centerCallsTo S j).min' (hne j) :=
      Fin.ext hij
    exact Finset.disjoint_left.mp (centerCallsTo_disjoint S hne_ij)
      (Finset.min'_mem _ (hne i)) (hr_eq ▸ Finset.min'_mem _ (hne j))
  have huniv_ne : (Finset.univ : Finset (Fin K.numCycles)).Nonempty :=
    ⟨⟨0, K.numCycles_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_le_of_injOn_ge huniv_ne f 0 (fun _ _ ↦ Nat.zero_le _) hinj
  simp only [Finset.card_univ, Fintype.card_fin, zero_add] at hi
  have hcap := cycleLen_le_of_min_call S i (fun p h ↦ by cases h) (hne i)
  have hli := K.two_le_cycleLen i
  have hlt : f i < T := ((centerCallsTo S i).min' (hne i)).isLt
  have hk := K.numCycles_pos
  dsimp only [f] at hi hlt
  omega

/-- **Lemma 1, Part 2** (`\label{lma:lower_bounds_lemma}`, `arXiv:2509.26426`), integer form:
for every `j : Fin k` (representing 1-indexed `j + 1`),
`2 * b(v_c, G_k) ≥ l_j + 2 * (j + 1) - 1`. -/
theorem lemma1_cycle_lower_bound_two_mul (K : KCycleGraph) (j : Fin K.numCycles) :
    K.cycleLen j + 2 * (j.val + 1) - 1 ≤ 2 * broadcastTime K.toSimpleGraph .center := by
  obtain ⟨S⟩ := exists_broadcastScheme_broadcastTime K.connected .center
  let T := broadcastTime K.toSimpleGraph .center
  have hne : ∀ i : Fin K.numCycles, (centerCallsTo S i).Nonempty := fun i ↦
    Finset.card_pos.mp (by
      have := (cycle_capacity_bound S i (fun p h ↦ by cases h)).1
      omega)
  let I : Finset (Fin K.numCycles) := Finset.univ.filter fun i ↦ i.val ≤ j.val
  have hI_card : I.card = j.val + 1 := by
    have hbij : I.card = (Finset.range (j.val + 1)).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        have hlt : n < K.numCycles := lt_of_lt_of_le (Finset.mem_range.mp hn) j.isLt
        refine ⟨⟨n, hlt⟩, ?_, rfl⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        have := Finset.mem_range.mp hn
        omega
    rwa [Finset.card_range] at hbij
  have hI_ne : I.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
  let f : Fin K.numCycles → ℕ := fun i ↦ ((centerCallsTo S i).min' (hne i)).val
  have hinj : Set.InjOn f (I : Set (Fin K.numCycles)) := by
    intro a _ b _ hab
    by_contra hne_ab
    have hr_eq : (centerCallsTo S a).min' (hne a) = (centerCallsTo S b).min' (hne b) :=
      Fin.ext hab
    exact Finset.disjoint_left.mp (centerCallsTo_disjoint S hne_ab)
      (Finset.min'_mem _ (hne a)) (hr_eq ▸ Finset.min'_mem _ (hne b))
  obtain ⟨i, hiI, hfi⟩ := exists_le_of_injOn_ge hI_ne f 0 (fun _ _ ↦ Nat.zero_le _) hinj
  rw [hI_card] at hfi
  have hij : i ≤ j := (Finset.mem_filter.mp hiI).2
  have hlen : K.cycleLen j ≤ K.cycleLen i := K.cycleLen_antitone hij
  have hcap := cycleLen_le_of_min_call S i (fun p h ↦ by cases h) (hne i)
  have hlt : f i < T := ((centerCallsTo S i).min' (hne i)).isLt
  dsimp only [f, T] at hfi hlt hcap
  omega

/-- **Lemma 1, Part 2** (`\label{lma:lower_bounds_lemma}`, `arXiv:2509.26426`), ceiling form:
`b(v_c, G_k) ≥ ⌈(l_j + 2 * (j + 1) - 1) / 2⌉` (written in `ℕ` as `(l_j + 2 * (j + 1)) / 2`). -/
theorem lemma1_cycle_lower_bound (K : KCycleGraph) (j : Fin K.numCycles) :
    (K.cycleLen j + 2 * (j.val + 1)) / 2 ≤ broadcastTime K.toSimpleGraph .center := by
  have h := lemma1_cycle_lower_bound_two_mul K j
  omega

/-- **Lemma 2 (`j < m` case)** (`\label{lma:d_gt_0_lowerbound}`, `arXiv:2509.26426`):
when the originator `w = cycle m p` lies at distance `d` from `center` and `j < m`,
the sharp lower bound `2 * (b(w, G_k) - d) ≥ l_j + 2 * (j + 1) - 1` holds. -/
theorem lemma2_lower_bound_of_lt (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) (j : Fin K.numCycles) (hjm : j < m) :
    K.cycleLen j + 2 * (j.val + 1) - 1 ≤
      2 * (broadcastTime K.toSimpleGraph (.cycle m p) -
        K.toSimpleGraph.dist (.cycle m p) .center) := by
  obtain ⟨S⟩ := exists_broadcastScheme_broadcastTime K.connected (.cycle m p)
  let I : Finset (Fin K.numCycles) := Finset.univ.filter fun i ↦ i.val ≤ j.val
  have hI_ne_m : ∀ i ∈ I, i ≠ m := by
    intro i hi heq
    have := (Finset.mem_filter.mp hi).2
    have hjm' : j.val < m.val := hjm
    omega
  have hne : ∀ i ∈ I, (centerCallsTo S i).Nonempty := fun i hi ↦
    Finset.card_pos.mp (by
      have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p ≠ .cycle i q := fun q h ↦
        hI_ne_m i hi (KCycleVertex.cycle.inj h).1.symm
      have := (cycle_capacity_bound S i hv).1
      omega)
  have hge_d : ∀ i ∈ I, ∀ r ∈ centerCallsTo S i,
      K.toSimpleGraph.dist (.cycle m p) .center ≤ r.val := by
    intro i _ r hr
    rw [mem_centerCallsTo_iff] at hr
    obtain ⟨q, hq⟩ := hr
    have hc := S.sender_informed r .center (.cycle i q) hq
    exact dist_le_of_mem_informedAt S hc
  have hI_card : I.card = j.val + 1 := by
    have hbij : I.card = (Finset.range (j.val + 1)).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        have hlt : n < K.numCycles := lt_of_lt_of_le (Finset.mem_range.mp hn) j.isLt
        refine ⟨⟨n, hlt⟩, ?_, rfl⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        have := Finset.mem_range.mp hn
        omega
    rwa [Finset.card_range] at hbij
  have hI_ne : I.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
  let f : Fin K.numCycles → ℕ := fun i ↦
    if h : i ∈ I then ((centerCallsTo S i).min' (hne i h)).val else 0
  have hinj : Set.InjOn f (I : Set (Fin K.numCycles)) := by
    intro a ha b hb hab
    by_contra hne_ab
    have ha' : a ∈ I := ha
    have hb' : b ∈ I := hb
    simp only [f, ha', hb', ↓reduceDIte] at hab
    have hr_eq : (centerCallsTo S a).min' (hne a ha') = (centerCallsTo S b).min' (hne b hb') :=
      Fin.ext hab
    exact Finset.disjoint_left.mp (centerCallsTo_disjoint S hne_ab)
      (Finset.min'_mem _ (hne a ha')) (hr_eq ▸ Finset.min'_mem _ (hne b hb'))
  obtain ⟨i, hiI, hfi⟩ := exists_le_of_injOn_ge hI_ne f
    (K.toSimpleGraph.dist (.cycle m p) .center)
    (fun i hi ↦ by
      simp only [f, hi, ↓reduceDIte]
      exact hge_d i hi _ (Finset.min'_mem _ (hne i hi)))
    hinj
  rw [hI_card] at hfi
  simp only [f, hiI, ↓reduceDIte] at hfi
  have hij : i ≤ j := (Finset.mem_filter.mp hiI).2
  have hlen : K.cycleLen j ≤ K.cycleLen i := K.cycleLen_antitone hij
  have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p ≠ .cycle i q := fun q h ↦
    hI_ne_m i hiI (KCycleVertex.cycle.inj h).1.symm
  have hcap := cycleLen_le_of_min_call S i hv (hne i hiI)
  have hlt : ((centerCallsTo S i).min' (hne i hiI)).val <
      broadcastTime K.toSimpleGraph (.cycle m p) :=
    ((centerCallsTo S i).min' (hne i hiI)).isLt
  omega

/-- **Lemma 2 (`j > m` case, sharp repaired form)** (`\label{lma:d_gt_0_lowerbound}`,
`arXiv:2509.26426`): when the originator `w = cycle m p` lies at distance `d` from `center`
and `m < j`, only `j - 1` cycles among `{C_1, …, C_j}` differ from `C_m`, yielding the sharp
bound `2 * (b(w, G_k) - d) ≥ l_j + 2 * (j + 1) - 3`. -/
theorem lemma2_lower_bound_of_gt (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) (j : Fin K.numCycles) (hmj : m < j) :
    K.cycleLen j + 2 * (j.val + 1) - 3 ≤
      2 * (broadcastTime K.toSimpleGraph (.cycle m p) -
        K.toSimpleGraph.dist (.cycle m p) .center) := by
  obtain ⟨S⟩ := exists_broadcastScheme_broadcastTime K.connected (.cycle m p)
  let I : Finset (Fin K.numCycles) := Finset.univ.filter fun i ↦ i.val ≤ j.val ∧ i ≠ m
  have hI_ne_m : ∀ i ∈ I, i ≠ m := fun i hi ↦ (Finset.mem_filter.mp hi).2.2
  have hne : ∀ i ∈ I, (centerCallsTo S i).Nonempty := fun i hi ↦
    Finset.card_pos.mp (by
      have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p ≠ .cycle i q := fun q h ↦
        hI_ne_m i hi (KCycleVertex.cycle.inj h).1.symm
      have := (cycle_capacity_bound S i hv).1
      omega)
  have hge_d : ∀ i ∈ I, ∀ r ∈ centerCallsTo S i,
      K.toSimpleGraph.dist (.cycle m p) .center ≤ r.val := by
    intro i _ r hr
    rw [mem_centerCallsTo_iff] at hr
    obtain ⟨q, hq⟩ := hr
    have hc := S.sender_informed r .center (.cycle i q) hq
    exact dist_le_of_mem_informedAt S hc
  have hI_card : I.card = j.val := by
    let Iall : Finset (Fin K.numCycles) := Finset.univ.filter fun i ↦ i.val ≤ j.val
    have hIall_card : Iall.card = j.val + 1 := by
      have hbij : Iall.card = (Finset.range (j.val + 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
        · intro a _ b _ hab; exact Fin.ext hab
        · intro n hn
          have hlt : n < K.numCycles := lt_of_lt_of_le (Finset.mem_range.mp hn) j.isLt
          refine ⟨⟨n, hlt⟩, ?_, rfl⟩
          simp only [Iall, Finset.mem_filter, Finset.mem_univ, true_and]
          have := Finset.mem_range.mp hn
          omega
      rwa [Finset.card_range] at hbij
    have hI_eq : I = Iall.erase m := by
      ext i
      simp only [I, Iall, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    have hm_mem : m ∈ Iall := by
      simp only [Iall, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_of_lt hmj
    rw [hI_eq, Finset.card_erase_of_mem hm_mem, hIall_card]
    omega
  have hI_ne : I.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl, ne_of_gt hmj⟩⟩
  let f : Fin K.numCycles → ℕ := fun i ↦
    if h : i ∈ I then ((centerCallsTo S i).min' (hne i h)).val else 0
  have hinj : Set.InjOn f (I : Set (Fin K.numCycles)) := by
    intro a ha b hb hab
    by_contra hne_ab
    have ha' : a ∈ I := ha
    have hb' : b ∈ I := hb
    simp only [f, ha', hb', ↓reduceDIte] at hab
    have hr_eq : (centerCallsTo S a).min' (hne a ha') = (centerCallsTo S b).min' (hne b hb') :=
      Fin.ext hab
    exact Finset.disjoint_left.mp (centerCallsTo_disjoint S hne_ab)
      (Finset.min'_mem _ (hne a ha')) (hr_eq ▸ Finset.min'_mem _ (hne b hb'))
  obtain ⟨i, hiI, hfi⟩ := exists_le_of_injOn_ge hI_ne f
    (K.toSimpleGraph.dist (.cycle m p) .center)
    (fun i hi ↦ by
      simp only [f, hi, ↓reduceDIte]
      exact hge_d i hi _ (Finset.min'_mem _ (hne i hi)))
    hinj
  rw [hI_card] at hfi
  simp only [f, hiI, ↓reduceDIte] at hfi
  have hij : i ≤ j := (Finset.mem_filter.mp hiI).2.1
  have hlen : K.cycleLen j ≤ K.cycleLen i := K.cycleLen_antitone hij
  have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p ≠ .cycle i q := fun q h ↦
    hI_ne_m i hiI (KCycleVertex.cycle.inj h).1.symm
  have hcap := cycleLen_le_of_min_call S i hv (hne i hiI)
  have hlt : ((centerCallsTo S i).min' (hne i hiI)).val <
      broadcastTime K.toSimpleGraph (.cycle m p) :=
    ((centerCallsTo S i).min' (hne i hiI)).isLt
  have hmj' : m.val < j.val := hmj
  omega

/-- Unified ceiling statement of the repaired `Lemma 2`:
for any `j ≠ m`, either `j < m` with `b(w, G_k) ≥ d + ⌈(l_j + 2 * (j + 1) - 1) / 2⌉`,
or `m < j` with `b(w, G_k) ≥ d + ⌈(l_j + 2 * (j + 1) - 3) / 2⌉`. -/
theorem lemma2_cycle_lower_bound_repaired (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) (j : Fin K.numCycles) (hjm : j ≠ m) :
    (j < m ∧ K.toSimpleGraph.dist (.cycle m p) .center +
      (K.cycleLen j + 2 * (j.val + 1)) / 2 ≤ broadcastTime K.toSimpleGraph (.cycle m p)) ∨
    (m < j ∧ K.toSimpleGraph.dist (.cycle m p) .center +
      (K.cycleLen j + 2 * (j.val + 1) - 2) / 2 ≤ broadcastTime K.toSimpleGraph (.cycle m p)) := by
  have hd_le : K.toSimpleGraph.dist (.cycle m p) .center ≤
      broadcastTime K.toSimpleGraph (.cycle m p) :=
    dist_le_broadcastTime K.connected (.cycle m p) .center
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · left
    have h := lemma2_lower_bound_of_lt K m p j hlt
    exact ⟨hlt, by omega⟩
  · right
    have h := lemma2_lower_bound_of_gt K m p j hgt
    have hgt' : m.val < j.val := hgt
    exact ⟨hgt, by omega⟩

/-- **Counterexample to the literal `j > m` statement of `Lemma 2`**
(`\label{lma:d_gt_0_lowerbound}`, `main.tex:113-115`, `arXiv:2509.26426`): on the `2`-cycle graph
with `l_1 = l_2 = 3`, originator `w` on `C_1` (`m = 1`) at distance `d = 1` from `center`, and
`j = 2 ≠ m`, the actual broadcast time is `b(w) = 3`, whereas the literal formula gives
`d + ⌈(l_2 + 2 * 2 - 2) / 2⌉ = 1 + ⌈5 / 2⌉ = 4 > 3`. -/
theorem lemma2_literal_counterexample :
    ∃ (K : KCycleGraph) (m : Fin K.numCycles) (p : Fin (K.cycleLen m)) (j : Fin K.numCycles),
      j ≠ m ∧
      K.toSimpleGraph.dist (.cycle m p) .center = 1 ∧
      broadcastTime K.toSimpleGraph (.cycle m p) = 3 ∧
      broadcastTime K.toSimpleGraph (.cycle m p) <
        K.toSimpleGraph.dist (.cycle m p) .center +
          (K.cycleLen j + 2 * (j.val + 1) - 2 + 1) / 2 := by
  let K : KCycleGraph :=
    { numCycles := 2
      cycleLen := fun _ ↦ 3
      numCycles_pos := by decide
      two_le_cycleLen := fun _ ↦ by decide
      cycleLen_antitone := fun _ _ _ ↦ le_rfl }
  let m : Fin K.numCycles := ⟨0, by decide⟩
  let j : Fin K.numCycles := ⟨1, by decide⟩
  let p : Fin (K.cycleLen m) := ⟨0, by decide⟩
  let w : KCycleVertex K := .cycle m p
  have hd : K.toSimpleGraph.dist w .center = 1 := by
    rw [K.dist_cycle_center]; decide
  -- Explicit 3-round broadcast scheme from `w = cycle 0 0`:
  -- t=1: w -> center; t=2: center -> cycle 1 0, w -> cycle 0 1;
  -- t=3: center -> cycle 1 2, cycle 1 0 -> cycle 1 1, cycle 0 1 -> cycle 0 2.
  let birth : KCycleVertex K → ℕ
    | .center => 1
    | .cycle ⟨0, _⟩ ⟨0, _⟩ => 0
    | .cycle ⟨0, _⟩ ⟨1, _⟩ => 2
    | .cycle ⟨0, _⟩ ⟨2, _⟩ => 3
    | .cycle ⟨1, _⟩ ⟨0, _⟩ => 2
    | .cycle ⟨1, _⟩ ⟨1, _⟩ => 3
    | .cycle ⟨1, _⟩ ⟨2, _⟩ => 3
  let parent : KCycleVertex K → Option (KCycleVertex K)
    | .center => some w
    | .cycle ⟨0, _⟩ ⟨0, _⟩ => none
    | .cycle ⟨0, _⟩ ⟨1, _⟩ => some w
    | .cycle ⟨0, _⟩ ⟨2, _⟩ => some (.cycle ⟨0, by decide⟩ ⟨1, by decide⟩)
    | .cycle ⟨1, _⟩ ⟨0, _⟩ => some .center
    | .cycle ⟨1, _⟩ ⟨1, _⟩ => some (.cycle ⟨1, by decide⟩ ⟨0, by decide⟩)
    | .cycle ⟨1, _⟩ ⟨2, _⟩ => some .center
  have hscheme : BroadcastScheme K.toSimpleGraph w 3 := by
    refine BroadcastScheme.ofBirth birth parent rfl ?_ ?_ ?_
    · intro x
      rcases x with _ | ⟨i, q⟩
      · decide
      · fin_cases i <;> fin_cases q <;> decide
    · intro x hxw
      rcases x with _ | ⟨i, q⟩
      · exact ⟨w, rfl, by rw [KCycleGraph.adj_cycle_center_iff]; left; rfl, by decide⟩
      · fin_cases i <;> fin_cases q
        · exact absurd rfl hxw
        · exact ⟨w, rfl, by rw [KCycleGraph.adj_cycle_cycle_iff]; exact ⟨rfl, Or.inl rfl⟩,
            by decide⟩
        · exact ⟨.cycle ⟨0, by decide⟩ ⟨1, by decide⟩, rfl,
            by rw [KCycleGraph.adj_cycle_cycle_iff]; exact ⟨rfl, Or.inl rfl⟩, by decide⟩
        · exact ⟨.center, rfl, by rw [KCycleGraph.adj_center_cycle_iff]; left; rfl, by decide⟩
        · exact ⟨.cycle ⟨1, by decide⟩ ⟨0, by decide⟩, rfl,
            by rw [KCycleGraph.adj_cycle_cycle_iff]; exact ⟨rfl, Or.inl rfl⟩, by decide⟩
        · exact ⟨.center, rfl, by rw [KCycleGraph.adj_center_cycle_iff]; right; rfl, by decide⟩
    · intro x₁ x₂ u hp₁ hp₂ hb
      rcases x₁ with _ | ⟨i₁, q₁⟩ <;> rcases x₂ with _ | ⟨i₂, q₂⟩ <;>
      (try fin_cases i₁) <;> (try fin_cases q₁) <;>
      (try fin_cases i₂) <;> (try fin_cases q₂) <;>
      simp only [parent, birth, Option.some.injEq, reduceCtorEq, w, m, p] at hp₁ hp₂ hb <;>
      first | rfl | omega | (exfalso; have hne := hp₁.trans hp₂.symm; cases hne)
  have hle3 : broadcastTime K.toSimpleGraph w ≤ 3 := broadcastTime_le_of_scheme hscheme
  have hge3 : 3 ≤ broadcastTime K.toSimpleGraph w := by
    have h := lemma2_lower_bound_of_gt K m p j (by decide)
    have hlenj : K.cycleLen j = 3 := rfl
    have hjv : j.val = 1 := rfl
    change K.cycleLen j + 2 * (j.val + 1) - 3 ≤
      2 * (broadcastTime K.toSimpleGraph w - K.toSimpleGraph.dist w .center) at h
    rw [hd, hlenj, hjv] at h
    omega
  have hbt : broadcastTime K.toSimpleGraph w = 3 := le_antisymm hle3 hge3
  refine ⟨K, m, p, j, by decide, hd, hbt, ?_⟩
  rw [hd, hbt]
  decide

/-- Sum of `T - r` over any subset `R ⊆ Fin T` is bounded by `T * (T + 1) / 2`. -/
private theorem sum_sub_le_triangular {T : ℕ} (R : Finset (Fin T)) :
    ∑ r ∈ R, (T - r.val) ≤ T * (T + 1) / 2 := by
  have h1 : ∑ r ∈ R, (T - r.val) ≤ ∑ r : Fin T, (T - r.val) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have h2 : 2 * ∑ r : Fin T, (T - r.val) = T * (T + 1) := by
    clear h1 R
    induction T with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [mul_add, ih]
      ring
  omega

/-- Sum of `T - r` over any subset `R ⊆ Fin T` of size `≤ m` (with `m ≤ T + 1`) is bounded by
`∑_{j < m} (T - j)`, i.e., `2 * ∑_{r ∈ R} (T - r) ≤ m * (2 * T + 1 - m)`. -/
private theorem two_mul_sum_sub_le_of_card_le {T m : ℕ} (R : Finset (Fin T))
    (hcard : R.card ≤ m) (hm : m ≤ T + 1) :
    2 * ∑ r ∈ R, (T - r.val) ≤ m * (2 * T + 1 - m) := by
  classical
  by_cases hmT : m = T + 1
  · subst hmT
    have h1 := sum_sub_le_triangular R
    have h2 : (T + 1) * (2 * T + 1 - (T + 1)) = T * (T + 1) := by
      have : 2 * T + 1 - (T + 1) = T := by omega
      rw [this]; ring
    rw [h2]
    have h3 : 2 * (T * (T + 1) / 2) = T * (T + 1) := by
      have heven : Even (T * (T + 1)) := Nat.even_mul_succ_self T
      obtain ⟨q, hq⟩ := heven
      omega
    omega
  · have hmlt : m ≤ T := by omega
    let M : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦ r.val < m
    have hM_card : M.card = m := by
      have hbij : M.card = (Finset.range m).card := by
        refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
        · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        · intro a _ b _ hab; exact Fin.ext hab
        · intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
      rwa [Finset.card_range] at hbij
    -- Compare `R` with `M` by splitting on `R ∩ M`, `R \ M`, and `M \ R`.
    have hR_split : ∑ r ∈ R, (T - r.val) =
        (∑ r ∈ R ∩ M, (T - r.val)) + (∑ r ∈ R \ M, (T - r.val)) := by
      have hunion : (R ∩ M) ∪ (R \ M) = R := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ M <;>
          simp only [hx, and_true, and_false, or_false, false_or, not_true_eq_false,
            not_false_eq_true]
      have hdisj : Disjoint (R ∩ M) (R \ M) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      rw [← Finset.sum_union hdisj, hunion]
    have hM_split : ∑ r ∈ M, (T - r.val) =
        (∑ r ∈ M ∩ R, (T - r.val)) + (∑ r ∈ M \ R, (T - r.val)) := by
      have hunion : (M ∩ R) ∪ (M \ R) = M := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ R <;>
          simp only [hx, and_true, and_false, or_false, false_or, not_true_eq_false,
            not_false_eq_true]
      have hdisj : Disjoint (M ∩ R) (M \ R) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      rw [← Finset.sum_union hdisj, hunion]
    have hcard_diff : (R \ M).card ≤ (M \ R).card := by
      have h1 := Finset.card_inter_add_card_sdiff R M
      have h2 := Finset.card_inter_add_card_sdiff M R
      rw [Finset.inter_comm] at h2
      omega
    have hR_diff_le : ∑ r ∈ R \ M, (T - r.val) ≤ (R \ M).card * (T - m) := by
      calc ∑ r ∈ R \ M, (T - r.val)
          ≤ ∑ _r ∈ R \ M, (T - m) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hnotM : r ∉ M := (Finset.mem_sdiff.mp hr).2
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotM
            omega
        _ = (R \ M).card * (T - m) := by simp only [Finset.sum_const, smul_eq_mul]
    have hM_diff_ge : (M \ R).card * (T - m) ≤ ∑ r ∈ M \ R, (T - r.val) := by
      calc (M \ R).card * (T - m)
          = ∑ _r ∈ M \ R, (T - m) := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ M \ R, (T - r.val) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hinM : r ∈ M := (Finset.mem_sdiff.mp hr).1
            have hltm : r.val < m := (Finset.mem_filter.mp hinM).2
            omega
    have hsum_le_M : ∑ r ∈ R, (T - r.val) ≤ ∑ r ∈ M, (T - r.val) := by
      rw [hR_split, hM_split, Finset.inter_comm M R]
      have hmul : (R \ M).card * (T - m) ≤ (M \ R).card * (T - m) :=
        Nat.mul_le_mul_right (T - m) hcard_diff
      omega
    have hM_sum : ∑ r ∈ M, (T - r.val) = ∑ j ∈ Finset.range m, (T - j) := by
      refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
    have hrange_formula : 2 * ∑ j ∈ Finset.range m, (T - j) = m * (2 * T + 1 - m) := by
      clear hsum_le_M hM_sum hM_diff_ge hR_diff_le hcard_diff hM_split hR_split hM_card M hcard R
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih (by omega) (by omega) (by omega)]
        zify [(by omega : n ≤ T), (by omega : n ≤ 2 * T + 1), (by omega : n + 1 ≤ 2 * T + 1)]
        ring
    omega

/-- **Pigeonhole Total-Capacity Bound (general `T`)** (`Appendix`, `main.tex:464-476`):
if a `k`-cycle graph admits a `T`-round broadcast scheme from `center`, then the total number
of non-central vertices satisfies `∑ i, l_i ≤ T * (T + 1) / 2`. -/
theorem sum_cycleLen_le_triangular (K : KCycleGraph) (T : ℕ)
    (S : BroadcastScheme K.toSimpleGraph .center T) :
    ∑ i : Fin K.numCycles, K.cycleLen i ≤ T * (T + 1) / 2 := by
  classical
  have hcap : ∀ i : Fin K.numCycles, K.cycleLen i ≤ ∑ r ∈ centerCallsTo S i, (T - r.val) :=
    fun i ↦ (cycle_capacity_bound S i (fun p h ↦ by cases h)).2.2
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K.numCycles)) (centerCallsTo S) :=
    fun i _ j _ hij ↦ centerCallsTo_disjoint S hij
  calc ∑ i : Fin K.numCycles, K.cycleLen i
      ≤ ∑ i : Fin K.numCycles, ∑ r ∈ centerCallsTo S i, (T - r.val) :=
        Finset.sum_le_sum fun i _ ↦ hcap i
    _ = ∑ r ∈ Finset.univ.biUnion (centerCallsTo S), (T - r.val) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ T * (T + 1) / 2 := sum_sub_le_triangular _

/-- **Pigeonhole Total-Capacity Bound (`2k ≤ T + 1`)** (`Appendix`, `main.tex:471-472`):
since each cycle receives at most `2` calls from `center`, at most `2k` call slots of `center`
are used, giving `∑ i, l_i ≤ k * (2 * T - 2 * k + 1)` whenever `2 * k ≤ T + 1`. -/
theorem sum_cycleLen_le_two_mul_cap (K : KCycleGraph) (T : ℕ)
    (S : BroadcastScheme K.toSimpleGraph .center T) (hT : 2 * K.numCycles ≤ T + 1) :
    ∑ i : Fin K.numCycles, K.cycleLen i ≤ K.numCycles * (2 * T - 2 * K.numCycles + 1) := by
  classical
  have hcap : ∀ i : Fin K.numCycles, K.cycleLen i ≤ ∑ r ∈ centerCallsTo S i, (T - r.val) :=
    fun i ↦ (cycle_capacity_bound S i (fun p h ↦ by cases h)).2.2
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K.numCycles)) (centerCallsTo S) :=
    fun i _ j _ hij ↦ centerCallsTo_disjoint S hij
  have hcard : (Finset.univ.biUnion (centerCallsTo S)).card ≤ 2 * K.numCycles := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ i : Fin K.numCycles, (centerCallsTo S i).card
        ≤ ∑ _i : Fin K.numCycles, 2 :=
          Finset.sum_le_sum fun i _ ↦ centerCallsTo_card_le_two S i
      _ = 2 * K.numCycles := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hsum_le : ∑ i : Fin K.numCycles, K.cycleLen i ≤
      ∑ r ∈ Finset.univ.biUnion (centerCallsTo S), (T - r.val) := by
    calc ∑ i : Fin K.numCycles, K.cycleLen i
        ≤ ∑ i : Fin K.numCycles, ∑ r ∈ centerCallsTo S i, (T - r.val) :=
          Finset.sum_le_sum fun i _ ↦ hcap i
      _ = ∑ r ∈ Finset.univ.biUnion (centerCallsTo S), (T - r.val) :=
          (Finset.sum_biUnion hdisj).symm
  have h2 := two_mul_sum_sub_le_of_card_le (Finset.univ.biUnion (centerCallsTo S)) hcard hT
  have hmul : 2 * K.numCycles * (2 * T + 1 - 2 * K.numCycles) =
      2 * (K.numCycles * (2 * T - 2 * K.numCycles + 1)) := by
    have : 2 * T + 1 - 2 * K.numCycles = 2 * T - 2 * K.numCycles + 1 := by omega
    rw [this]
    ring
  omega

end Papers.arxiv_2509_26426

end
