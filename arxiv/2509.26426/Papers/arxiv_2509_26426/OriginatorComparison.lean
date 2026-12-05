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

public import Papers.arxiv_2509_26426.LowerBounds

import Mathlib.Tactic.Linarith

/-!
# Central-Originator Optimality (`b(v_c, G) ≤ b(u, G)`)

Proves that in any `k`-cycle graph `G_k`, broadcasting from the central vertex `v_c` is at least
as fast as broadcasting from any other vertex `u ∈ V(G_k)`: `b(v_c, G_k) ≤ b(u, G_k)`
(`Section 5`, `main.tex:234` & `main.tex:271`, `arXiv:2509.26426`), together with the immediate
corollary `b(u, G_k) ≥ k + 1`.

## Main results

* `Papers.arxiv_2509_26426.broadcastTime_center_le`: `b(v_c, G_k) ≤ b(u, G_k)` for all `u`.
* `Papers.arxiv_2509_26426.numCycles_add_one_le_broadcastTime`: `k + 1 ≤ b(u, G_k)` for all `u`.
-/

public section

namespace Papers.arxiv_2509_26426

/-- Helper: when the originator is `cycle m p` with `p.val = 0` and `center` is informed at
round `0` (`t_vc = 1`), the cycle length `l_m` is bounded by `T + ∑_{r ∈ R_m} (T - r)`. -/
private theorem origin_cycle_bound_of_tvc_one {K : KCycleGraph} {m : Fin K.numCycles}
    {p : Fin (K.cycleLen m)} {T : ℕ} (S : BroadcastScheme K.toSimpleGraph (.cycle m p) T)
    (hp0 : p.val = 0) (htvc1 : KCycleVertex.center ∈ informedAt {.cycle m p} S.calls 1) :
    (centerCallsTo S m).card ≤ 1 ∧
      (∀ r ∈ centerCallsTo S m, 1 ≤ r.val) ∧
      K.cycleLen m ≤ T + ∑ r ∈ centerCallsTo S m, (T - r.val) := by
  classical
  have hli2 : 2 ≤ K.cycleLen m := K.two_le_cycleLen m
  let pLast : Fin (K.cycleLen m) := ⟨K.cycleLen m - 1, by omega⟩
  have hTpos : 0 < T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    rw [informedAt_succ_of_ge _ _ (by omega : T ≤ 0), informedAt_zero,
      Set.mem_singleton_iff] at htvc1
    cases htvc1
  have hcall0 : S.calls ⟨0, hTpos⟩ (.cycle m p) = some .center := by
    rw [informedAt_succ_of_lt _ _ hTpos, informedAt_zero] at htvc1
    rcases htvc1 with h | ⟨u, hu⟩
    · simp only [Set.mem_singleton_iff] at h; cases h
    · have hu_mem := S.sender_informed ⟨0, hTpos⟩ u .center hu
      simp only [informedAt_zero, Set.mem_singleton_iff] at hu_mem
      exact hu_mem ▸ hu
  have hRm_ge1 : ∀ r ∈ centerCallsTo S m, 1 ≤ r.val := by
    intro r hr
    rw [mem_centerCallsTo_iff] at hr
    obtain ⟨q, hq⟩ := hr
    have hcs := S.sender_informed r .center (.cycle m q) hq
    by_contra hlt
    have hr0 : r.val = 0 := by omega
    rw [hr0, informedAt_zero, Set.mem_singleton_iff] at hcs
    cases hcs
  have hRm_last : ∀ r ∈ centerCallsTo S m, S.calls r .center = some (.cycle m pLast) := by
    intro r hr
    rw [mem_centerCallsTo_iff] at hr
    obtain ⟨q, hq⟩ := hr
    have hadj := S.adj r .center (.cycle m q) hq
    rw [KCycleGraph.adj_center_cycle_iff] at hadj
    rcases hadj with hq0 | hqlast
    · exfalso
      have hqp : q = p := Fin.ext (by omega)
      have hmem : KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls r.val := by
        rw [hqp]
        exact subset_informedAt _ _ _ (Set.mem_singleton _)
      exact S.receiver_uninformed r .center (.cycle m q) hq hmem
    · have hqe : q = pLast := Fin.ext (by dsimp only [pLast]; omega)
      exact hqe ▸ hq
  have hRm_le1 : (centerCallsTo S m).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    exact call_receiver_round_unique S (hRm_last r₁ hr₁) (hRm_last r₂ hr₂)
  have hinv : ∀ t, 1 ≤ t → t ≤ T → ∃ a b : ℕ, a + b ≤ K.cycleLen m ∧
      (∀ q : Fin (K.cycleLen m),
        KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls t ↔
          q.val < a ∨ K.cycleLen m - b ≤ q.val) ∧
      a ≤ t ∧
      (0 < b → ∃ r ∈ (centerCallsTo S m).filter (fun r ↦ r.val < t),
        S.calls r .center = some (.cycle m pLast)) ∧
      b ≤ ∑ r ∈ (centerCallsTo S m).filter (fun r ↦ r.val < t), (t - r.val) := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      intro htT
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨1, 0, by omega, ?_, le_rfl, by omega, Nat.zero_le _⟩
        intro q
        rw [informedAt_succ_of_lt _ _ hTpos, informedAt_zero]
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.lt_one_iff,
          Nat.sub_zero, not_le.mpr q.isLt, or_false]
        constructor
        · rintro (heq | ⟨u, hu⟩)
          · have hqp : q = p := eq_of_heq (KCycleVertex.cycle.inj heq).2
            rw [hqp, hp0]
          · have hu_mem := S.sender_informed ⟨0, hTpos⟩ u (.cycle m q) hu
            simp only [informedAt_zero, Set.mem_singleton_iff] at hu_mem
            subst hu_mem
            rw [hcall0] at hu
            cases hu
        · intro hq0
          left
          congr 1
          exact Fin.ext (by omega)
      · obtain ⟨a, b, hab, hchar, ha_le, hb_call, hb_cap⟩ := ih (by omega) (Nat.le_of_succ_le htT)
        have ht_lt : t < T := Nat.lt_of_succ_le htT
        let r_cur : Fin T := ⟨t, ht_lt⟩
        have hnew_pos : ∀ q : Fin (K.cycleLen m),
            KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t + 1) →
            KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls t →
            q.val = a ∨
              (q.val + 1 = K.cycleLen m - b ∧
                ∃ r ∈ (centerCallsTo S m).filter (fun r ↦ r.val < t + 1),
                  S.calls r .center = some (.cycle m pLast)) := by
          intro q hmem hnot
          rw [informedAt_succ_of_lt _ _ ht_lt] at hmem
          rcases hmem with hmem | ⟨u, hu⟩
          · exact absurd hmem hnot
          · have hq_mid : a ≤ q.val ∧ q.val < K.cycleLen m - b := by
              have hn := (hchar q).not.mp hnot; push Not at hn; exact hn
            have hadj := S.adj r_cur u (.cycle m q) hu
            have hsend := S.sender_informed r_cur u (.cycle m q) hu
            cases u with
            | center =>
              have hr_mem : r_cur ∈ centerCallsTo S m :=
                (mem_centerCallsTo_iff S m r_cur).mpr ⟨q, hu⟩
              have hlast := hRm_last r_cur hr_mem
              have hql : q = pLast :=
                eq_of_heq (KCycleVertex.cycle.inj (Option.some.inj (hu.symm.trans hlast))).2
              right
              refine ⟨by have := congrArg Fin.val hql; dsimp only [pLast] at this; omega,
                r_cur, Finset.mem_filter.mpr ⟨hr_mem, Nat.lt_succ_self t⟩, hlast⟩
            | cycle j q' =>
              rw [KCycleGraph.adj_cycle_cycle_iff] at hadj
              obtain ⟨hjm, hstep⟩ := hadj
              subst hjm
              have hq' := (hchar q').mp hsend
              rcases hq' with hq'a | hq'b
              · left; omega
              · right
                obtain ⟨r, hr, hrc⟩ := hb_call (by omega)
                rw [Finset.mem_filter] at hr
                exact ⟨by omega, r, Finset.mem_filter.mpr ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩, hrc⟩
        let hasA : Prop :=
          a < K.cycleLen m - b ∧
          ∃ q : Fin (K.cycleLen m), q.val = a ∧
            KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t + 1)
        let a' : ℕ := if hasA then a + 1 else a
        let hasB : Prop :=
          a' < K.cycleLen m - b ∧
          (∃ q : Fin (K.cycleLen m), q.val + 1 = K.cycleLen m - b ∧
            KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t + 1)) ∧
          (∃ r ∈ (centerCallsTo S m).filter (fun r ↦ r.val < t + 1),
            S.calls r .center = some (.cycle m pLast))
        let b' : ℕ := if hasB then b + 1 else b
        have ha'b' : a' + b' ≤ K.cycleLen m := by
          by_cases hA : hasA <;> by_cases hB : hasB
          · have h1 := hA.1; have h2 := hB.1
            simp only [a', b', hA, hB, ↓reduceIte] at h2 ⊢; omega
          · have h1 := hA.1
            simp only [a', b', hA, hB, ↓reduceIte]; omega
          · have h2 := hB.1
            simp only [a', b', hA, hB, ↓reduceIte] at h2 ⊢; omega
          · simp only [a', b', hA, hB, ↓reduceIte]; omega
        refine ⟨a', b', ha'b', ?_, ?_, ?_, ?_⟩
        · intro q
          constructor
          · intro hmem
            by_cases hold : KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls t
            · have hq := (hchar q).mp hold
              have ha_le' : a ≤ a' := by dsimp only [a']; split <;> omega
              have hb_le' : b ≤ b' := by dsimp only [b']; split <;> omega
              omega
            · have hq_mid : a ≤ q.val ∧ q.val < K.cycleLen m - b := by
                have hn := (hchar q).not.mp hold; push Not at hn; exact hn
              rcases hnew_pos q hmem hold with hqa | ⟨hqb, hrB⟩
              · have hA : hasA := ⟨by omega, ⟨q, hqa, hmem⟩⟩
                have : a' = a + 1 := by simp only [a', hA, ↓reduceIte]
                omega
              · by_cases hqa' : q.val < a'
                · exact Or.inl hqa'
                · have hB : hasB := ⟨by omega, ⟨q, hqb, hmem⟩, hrB⟩
                  have : b' = b + 1 := by simp only [b', hB, ↓reduceIte]
                  omega
          · intro hrange
            by_cases hold : q.val < a ∨ K.cycleLen m - b ≤ q.val
            · exact informedAt_mono _ _ (Nat.le_succ t) ((hchar q).mpr hold)
            · push Not at hold
              rcases hrange with hltA | hgeB
              · have hA : hasA := by
                  by_contra hnA
                  have : a' = a := by simp only [a', hnA, ↓reduceIte]
                  omega
                have hqa : q.val = a := by
                  have : a' = a + 1 := by simp only [a', hA, ↓reduceIte]
                  omega
                obtain ⟨q', hq'v, hq'm⟩ := hA.2
                exact (Fin.ext (hqa.trans hq'v.symm) : q = q') ▸ hq'm
              · have hB : hasB := by
                  by_contra hnB
                  have : b' = b := by simp only [b', hnB, ↓reduceIte]
                  omega
                have hqb : q.val + 1 = K.cycleLen m - b := by
                  have : b' = b + 1 := by simp only [b', hB, ↓reduceIte]
                  omega
                obtain ⟨q', hq'v, hq'm⟩ := hB.2.1
                exact (Fin.ext (by omega) : q = q') ▸ hq'm
        · dsimp only [a']; split <;> omega
        · intro hb'_pos
          by_cases hB : hasB
          · exact hB.2.2
          · have : b' = b := by simp only [b', hB, ↓reduceIte]
            obtain ⟨r, hr, hrc⟩ := hb_call (by omega)
            rw [Finset.mem_filter] at hr
            exact ⟨r, Finset.mem_filter.mpr ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩, hrc⟩
        · rw [sum_filter_lt_succ]
          by_cases hB : hasB
          · have hb'eq : b' = b + 1 := by simp only [b', hB, ↓reduceIte]
            obtain ⟨rB, hrB, _⟩ := hB.2.2
            have hcard_pos : 1 ≤ ((centerCallsTo S m).filter (fun r ↦ r.val < t + 1)).card :=
              Finset.card_pos.mpr ⟨rB, hrB⟩
            omega
          · have hb'eq : b' = b := by simp only [b', hB, ↓reduceIte]
            omega
  obtain ⟨a, b, hab, hchar, ha_le, _, hb_cap⟩ := hinv T hTpos le_rfl
  have hfilter_all : (centerCallsTo S m).filter (fun r : Fin T ↦ r.val < T) =
      centerCallsTo S m := by
    ext r; simp only [Finset.mem_filter, r.isLt, and_true]
  rw [hfilter_all] at hb_cap
  have hab_eq : a + b = K.cycleLen m := by
    by_contra hne_l
    have hlt' : a + b < K.cycleLen m := by omega
    let q : Fin (K.cycleLen m) := ⟨a, by omega⟩
    have := (hchar q).mp (S.complete (.cycle m q))
    dsimp only [q] at this
    omega
  exact ⟨hRm_le1, hRm_ge1, by omega⟩

/-- Helper: when the originator is `cycle m p` and `center` is first informed at time
`t_vc ≥ 2`, the length of `C_m` satisfies `l_m ≤ 2 * T - 1`. -/
private theorem origin_cycle_bound_of_two_le_tvc {K : KCycleGraph} {m : Fin K.numCycles}
    {p : Fin (K.cycleLen m)} {T t_vc : ℕ} (S : BroadcastScheme K.toSimpleGraph (.cycle m p) T)
    (htvc2 : 2 ≤ t_vc) (htvc_le : t_vc ≤ T)
    (hmem_tvc : KCycleVertex.center ∈ informedAt {.cycle m p} S.calls t_vc)
    (hnot_lt : ∀ t < t_vc, KCycleVertex.center ∉ informedAt {.cycle m p} S.calls t) :
    K.cycleLen m ≤ 2 * T - 1 := by
  classical
  have hno_other : ∀ t < t_vc, ∀ (j : Fin K.numCycles) (q : Fin (K.cycleLen j)),
      j ≠ m → KCycleVertex.cycle j q ∉ informedAt {.cycle m p} S.calls t := by
    intro t
    induction t with
    | zero =>
      intro _ j q hjm hmem
      simp only [informedAt_zero, Set.mem_singleton_iff] at hmem
      exact hjm (KCycleVertex.cycle.inj hmem).1
    | succ k ih =>
      intro hk j q hjm hmem
      have hkT : k < T := by omega
      rw [informedAt_succ_of_lt _ _ hkT] at hmem
      rcases hmem with hmem | ⟨u, hu⟩
      · exact ih (by omega) j q hjm hmem
      · have hsend := S.sender_informed ⟨k, hkT⟩ u (.cycle j q) hu
        have hadj := S.adj ⟨k, hkT⟩ u (.cycle j q) hu
        cases u with
        | center => exact hnot_lt k (by omega) hsend
        | cycle j' q' =>
          rw [KCycleGraph.adj_cycle_cycle_iff] at hadj
          obtain ⟨hjj', _⟩ := hadj
          subst hjj'
          exact ih (by omega) j' q' hjm hsend
  have hpre : ∀ t < t_vc, ∃ lo hi : ℕ, lo ≤ hi ∧ hi < K.cycleLen m ∧
      (∀ q : Fin (K.cycleLen m),
        KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls t ↔
          lo ≤ q.val ∧ q.val ≤ hi) ∧
      (t = 0 → hi = lo) ∧
      (1 ≤ t → hi - lo + 1 ≤ 2 * t) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨p.val, p.val, le_rfl, p.isLt, ?_, fun _ ↦ rfl, by omega⟩
      intro q
      simp only [informedAt_zero, Set.mem_singleton_iff, KCycleVertex.cycle.injEq, heq_eq_eq,
        true_and]
      constructor
      · intro h; have := congrArg Fin.val h; omega
      · intro h; exact Fin.ext (by omega)
    | succ k ih =>
      intro hk
      obtain ⟨lo, hi, hlohi, hhi, hchar, hk0, hk1⟩ := ih (by omega)
      have hkT : k < T := by omega
      have hnew : ∀ q : Fin (K.cycleLen m),
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (k + 1) →
          KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls k →
          q.val + 1 = lo ∨ q.val = hi + 1 := by
        intro q hmem hnot
        rw [informedAt_succ_of_lt _ _ hkT] at hmem
        rcases hmem with hmem | ⟨u, hu⟩
        · exact absurd hmem hnot
        · have hsend := S.sender_informed ⟨k, hkT⟩ u (.cycle m q) hu
          have hadj := S.adj ⟨k, hkT⟩ u (.cycle m q) hu
          cases u with
          | center => exact absurd hsend (hnot_lt k (by omega))
          | cycle j' q' =>
            rw [KCycleGraph.adj_cycle_cycle_iff] at hadj
            obtain ⟨hjm, hstep⟩ := hadj
            subst hjm
            have hq' := (hchar q').mp hsend
            have hqn := (hchar q).not.mp hnot
            omega
      let expL : Prop := 0 < lo ∧
        ∃ q : Fin (K.cycleLen m), q.val + 1 = lo ∧
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (k + 1)
      let expR : Prop := hi + 1 < K.cycleLen m ∧
        ∃ q : Fin (K.cycleLen m), q.val = hi + 1 ∧
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (k + 1)
      let lo' : ℕ := if expL then lo - 1 else lo
      let hi' : ℕ := if expR then hi + 1 else hi
      have hnot_both_zero : k = 0 → ¬(expL ∧ expR) := by
        intro hk_zero ⟨hL, hR⟩
        subst hk_zero
        have heq := hk0 rfl
        obtain ⟨qL, hqLv, hqLm⟩ := hL.2
        obtain ⟨qR, hqRv, hqRm⟩ := hR.2
        rw [informedAt_succ_of_lt _ _ hkT] at hqLm hqRm
        have hqLn : KCycleVertex.cycle m qL ∉ informedAt {.cycle m p} S.calls 0 := by
          rw [hchar]; omega
        have hqRn : KCycleVertex.cycle m qR ∉ informedAt {.cycle m p} S.calls 0 := by
          rw [hchar]; omega
        rcases hqLm with h | ⟨uL, huL⟩
        · exact hqLn h
        · rcases hqRm with h | ⟨uR, huR⟩
          · exact hqRn h
          · have huL0 := S.sender_informed ⟨0, hkT⟩ uL _ huL
            have huR0 := S.sender_informed ⟨0, hkT⟩ uR _ huR
            simp only [informedAt_zero, Set.mem_singleton_iff] at huL0 huR0
            subst huL0 huR0
            have hqeq : KCycleVertex.cycle m qL = KCycleVertex.cycle m qR :=
              Option.some.inj (huL.symm.trans huR)
            have hval := congrArg Fin.val (eq_of_heq (KCycleVertex.cycle.inj hqeq).2)
            omega
      refine ⟨lo', hi', ?_, ?_, ?_, by omega, ?_⟩
      · dsimp only [lo', hi']; split <;> split <;> omega
      · dsimp only [hi']; split <;> rename_i h
        · exact h.1
        · exact hhi
      · intro q
        constructor
        · intro hmem
          by_cases hold : KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls k
          · have hq := (hchar q).mp hold
            dsimp only [lo', hi']; split <;> split <;> omega
          · rcases hnew q hmem hold with hL | hR
            · have hE : expL := ⟨by omega, q, hL, hmem⟩
              have hlo' : lo' = lo - 1 := by simp only [lo', hE, ↓reduceIte]
              have hhi' : hi ≤ hi' := by dsimp only [hi']; split <;> omega
              omega
            · have hE : expR := ⟨by omega, q, hR, hmem⟩
              have hhi' : hi' = hi + 1 := by simp only [hi', hE, ↓reduceIte]
              have hlo' : lo' ≤ lo := by dsimp only [lo']; split <;> omega
              omega
        · intro hrange
          by_cases hold : lo ≤ q.val ∧ q.val ≤ hi
          · exact informedAt_mono _ _ (Nat.le_succ k) ((hchar q).mpr hold)
          · by_cases hqL : q.val < lo
            · have hE : expL := by
                by_contra hn; have : lo' = lo := by simp only [lo', hn, ↓reduceIte]
                omega
              have : lo' = lo - 1 := by simp only [lo', hE, ↓reduceIte]
              obtain ⟨q', hq'v, hq'm⟩ := hE.2
              exact (Fin.ext (by omega) : q = q') ▸ hq'm
            · have hE : expR := by
                by_contra hn; have : hi' = hi := by simp only [hi', hn, ↓reduceIte]
                omega
              have : hi' = hi + 1 := by simp only [hi', hE, ↓reduceIte]
              obtain ⟨q', hq'v, hq'm⟩ := hE.2
              exact (Fin.ext (by omega) : q = q') ▸ hq'm
      · intro _
        by_cases hk_zero : k = 0
        · have heq := hk0 hk_zero
          have hnb := hnot_both_zero hk_zero
          dsimp only [lo', hi']
          by_cases hL : expL <;> by_cases hR : expR
          · exact absurd ⟨hL, hR⟩ hnb
          · simp only [hL, hR, ↓reduceIte]; omega
          · simp only [hL, hR, ↓reduceIte]; omega
          · simp only [hL, hR, ↓reduceIte]; omega
        · have hprev := hk1 (by omega)
          dsimp only [lo', hi']
          split <;> split <;> omega
  obtain ⟨lo, hi, hlohi, hhi, hchar, _, hsz⟩ := hpre (t_vc - 1) (by omega)
  have hsz_tvc1 : hi - lo + 1 ≤ 2 * (t_vc - 1) := hsz (by omega)
  have htvc_pred_lt : t_vc - 1 < T := by omega
  have hboundary : lo = 0 ∨ hi + 1 = K.cycleLen m := by
    have hmem' : KCycleVertex.center ∈ informedAt {.cycle m p} S.calls (t_vc - 1 + 1) := by
      have heq : t_vc - 1 + 1 = t_vc := by omega
      rwa [heq]
    rw [informedAt_succ_of_lt _ _ htvc_pred_lt] at hmem'
    rcases hmem' with hmem' | ⟨u, hu⟩
    · exact absurd hmem' (hnot_lt (t_vc - 1) (by omega))
    · have hsend := S.sender_informed ⟨t_vc - 1, htvc_pred_lt⟩ u .center hu
      have hadj := S.adj ⟨t_vc - 1, htvc_pred_lt⟩ u .center hu
      cases u with
      | center => exact absurd hadj K.not_adj_center_center
      | cycle j q =>
        by_cases hjm : j = m
        · subst hjm
          rw [KCycleGraph.adj_cycle_center_iff] at hadj
          have hq := (hchar q).mp hsend
          omega
        · exact absurd hsend (hno_other (t_vc - 1) (by omega) j q hjm)
  have hat_tvc : ∃ L R : ℕ, L ≤ R ∧ R ≤ K.cycleLen m ∧
      (∀ q : Fin (K.cycleLen m),
        KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls t_vc ↔
          L ≤ q.val ∧ q.val < R) ∧
      K.cycleLen m - (R - L) ≤ 2 * t_vc - 1 := by
    have hnew : ∀ q : Fin (K.cycleLen m),
        KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls t_vc →
        KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls (t_vc - 1) →
        q.val + 1 = lo ∨ q.val = hi + 1 := by
      intro q hmem hnot
      have hmem' : KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t_vc - 1 + 1) := by
        have heq : t_vc - 1 + 1 = t_vc := by omega
        rwa [heq]
      rw [informedAt_succ_of_lt _ _ htvc_pred_lt] at hmem'
      rcases hmem' with hmem' | ⟨u, hu⟩
      · exact absurd hmem' hnot
      · have hsend := S.sender_informed ⟨t_vc - 1, htvc_pred_lt⟩ u (.cycle m q) hu
        have hadj := S.adj ⟨t_vc - 1, htvc_pred_lt⟩ u (.cycle m q) hu
        cases u with
        | center => exact absurd hsend (hnot_lt (t_vc - 1) (by omega))
        | cycle j' q' =>
          rw [KCycleGraph.adj_cycle_cycle_iff] at hadj
          obtain ⟨hjm, hstep⟩ := hadj
          subst hjm
          have hq' := (hchar q').mp hsend
          have hqn := (hchar q).not.mp hnot
          omega
    rcases hboundary with hlo0 | hhi_last
    · let expR : Prop := hi + 1 < K.cycleLen m ∧
        ∃ q : Fin (K.cycleLen m), q.val = hi + 1 ∧
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls t_vc
      let L : ℕ := if expR then hi + 2 else hi + 1
      refine ⟨L, K.cycleLen m, ?_, le_rfl, ?_, ?_⟩
      · dsimp only [L]; split <;> rename_i h
        · have := h.1; omega
        · omega
      · intro q
        constructor
        · intro hnot
          have hnot_prev : KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls (t_vc - 1) :=
            fun hm ↦ hnot (informedAt_mono _ _ (by omega) hm)
          have hqgt : hi < q.val := by
            have := (hchar q).not.mp hnot_prev; omega
          refine ⟨?_, q.isLt⟩
          by_cases hE : expR
          · have hLeq : L = hi + 2 := by simp only [L, hE, ↓reduceIte]
            have hne : q.val ≠ hi + 1 := by
              intro heq
              obtain ⟨q', hq'v, hq'm⟩ := hE.2
              exact hnot ((Fin.ext (heq.trans hq'v.symm) : q = q') ▸ hq'm)
            omega
          · have hLeq : L = hi + 1 := by simp only [L, hE, ↓reduceIte]
            omega
        · intro hrange hmem
          by_cases hold : KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t_vc - 1)
          · have := (hchar q).mp hold
            dsimp only [L] at hrange; split at hrange <;> omega
          · rcases hnew q hmem hold with hL | hR
            · omega
            · have hE : expR := ⟨by omega, q, hR, hmem⟩
              have hLeq : L = hi + 2 := by simp only [L, hE, ↓reduceIte]
              omega
      · dsimp only [L]; split <;> omega
    · let expL : Prop := 0 < lo ∧
        ∃ q : Fin (K.cycleLen m), q.val + 1 = lo ∧
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls t_vc
      let R : ℕ := if expL then lo - 1 else lo
      refine ⟨0, R, Nat.zero_le R, ?_, ?_, ?_⟩
      · dsimp only [R]; split <;> omega
      · intro q
        constructor
        · intro hnot
          have hnot_prev : KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls (t_vc - 1) :=
            fun hm ↦ hnot (informedAt_mono _ _ (by omega) hm)
          have hqlt : q.val < lo := by
            have := (hchar q).not.mp hnot_prev; omega
          refine ⟨Nat.zero_le _, ?_⟩
          by_cases hE : expL
          · have hReq : R = lo - 1 := by simp only [R, hE, ↓reduceIte]
            have hne : q.val + 1 ≠ lo := by
              intro heq
              obtain ⟨q', hq'v, hq'm⟩ := hE.2
              exact hnot ((Fin.ext (by omega) : q = q') ▸ hq'm)
            omega
          · have hReq : R = lo := by simp only [R, hE, ↓reduceIte]
            omega
        · intro hrange hmem
          by_cases hold : KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t_vc - 1)
          · have := (hchar q).mp hold
            dsimp only [R] at hrange; split at hrange <;> omega
          · rcases hnew q hmem hold with hL | hR
            · have hE : expL := ⟨by omega, q, hL, hmem⟩
              have hReq : R = lo - 1 := by simp only [R, hE, ↓reduceIte]
              omega
            · omega
      · dsimp only [R]; split <;> omega
  have hpost : ∀ s, t_vc + s ≤ T → ∃ L R : ℕ, L ≤ R ∧ R ≤ K.cycleLen m ∧
      (∀ q : Fin (K.cycleLen m),
        KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls (t_vc + s) ↔
          L ≤ q.val ∧ q.val < R) ∧
      K.cycleLen m - (R - L) ≤ 2 * (t_vc + s) - 1 := by
    intro s
    induction s with
    | zero =>
      intro _; simpa only [add_zero] using hat_tvc
    | succ s ih =>
      intro hs
      obtain ⟨L, R, hLR, hRle, hchar_u, hbd⟩ := ih (by omega)
      have ht_lt : t_vc + s < T := by omega
      have hnew_u : ∀ q : Fin (K.cycleLen m),
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t_vc + s + 1) →
          KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls (t_vc + s) →
          q.val = L ∨ q.val + 1 = R := by
        intro q hmem hnot
        have hq_in : L ≤ q.val ∧ q.val < R := (hchar_u q).mp hnot
        rw [informedAt_succ_of_lt _ _ ht_lt] at hmem
        rcases hmem with hmem | ⟨u, hu⟩
        · exact absurd hmem hnot
        · have hadj := S.adj ⟨t_vc + s, ht_lt⟩ u (.cycle m q) hu
          have hsend := S.sender_informed ⟨t_vc + s, ht_lt⟩ u (.cycle m q) hu
          cases u with
          | center =>
            rw [KCycleGraph.adj_center_cycle_iff] at hadj
            omega
          | cycle j' q' =>
            rw [KCycleGraph.adj_cycle_cycle_iff] at hadj
            obtain ⟨hjm, hstep⟩ := hadj
            subst hjm
            have hq'_inf : ¬(L ≤ q'.val ∧ q'.val < R) := fun h ↦
              ((hchar_u q').mpr h) hsend
            omega
      let shrinkL : Prop := L < R ∧
        ∃ q : Fin (K.cycleLen m), q.val = L ∧
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t_vc + s + 1)
      let L' : ℕ := if shrinkL then L + 1 else L
      let shrinkR : Prop := L' < R ∧
        ∃ q : Fin (K.cycleLen m), q.val + 1 = R ∧
          KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t_vc + s + 1)
      let R' : ℕ := if shrinkR then R - 1 else R
      refine ⟨L', R', ?_, ?_, ?_, ?_⟩
      · by_cases hL : shrinkL <;> by_cases hR : shrinkR
        · have h1 := hL.1; have h2 := hR.1
          simp only [L', R', hL, hR, ↓reduceIte] at h2 ⊢; omega
        · have h1 := hL.1; simp only [L', R', hL, hR, ↓reduceIte]; omega
        · have h2 := hR.1; simp only [L', R', hL, hR, ↓reduceIte] at h2 ⊢; omega
        · simp only [L', R', hL, hR, ↓reduceIte]; omega
      · dsimp only [R']; split <;> omega
      · intro q
        have hadd : t_vc + (s + 1) = t_vc + s + 1 := by omega
        rw [hadd]
        constructor
        · intro hnot
          have hnot_prev : KCycleVertex.cycle m q ∉ informedAt {.cycle m p} S.calls (t_vc + s) :=
            fun hm ↦ hnot (informedAt_mono _ _ (Nat.le_succ _) hm)
          have hq_in := (hchar_u q).mp hnot_prev
          constructor
          · by_cases hL : shrinkL
            · have hL'eq : L' = L + 1 := by simp only [L', hL, ↓reduceIte]
              have hne : q.val ≠ L := by
                intro heq; obtain ⟨q', hq'v, hq'm⟩ := hL.2
                exact hnot ((Fin.ext (heq.trans hq'v.symm) : q = q') ▸ hq'm)
              omega
            · have hL'eq : L' = L := by simp only [L', hL, ↓reduceIte]
              omega
          · by_cases hR : shrinkR
            · have hR'eq : R' = R - 1 := by simp only [R', hR, ↓reduceIte]
              have hne : q.val + 1 ≠ R := by
                intro heq; obtain ⟨q', hq'v, hq'm⟩ := hR.2
                exact hnot ((Fin.ext (by omega) : q = q') ▸ hq'm)
              omega
            · have hR'eq : R' = R := by simp only [R', hR, ↓reduceIte]
              omega
        · intro hrange hmem
          by_cases hold : KCycleVertex.cycle m q ∈ informedAt {.cycle m p} S.calls (t_vc + s)
          · have hnot_in := (hchar_u q).not.mp (not_not.mpr hold)
            dsimp only [L', R'] at hrange; split at hrange <;> split at hrange <;> omega
          · rcases hnew_u q hmem hold with hqL | hqR
            · have hq_in := (hchar_u q).mp hold
              have hL : shrinkL := ⟨by omega, q, hqL, hmem⟩
              have : L' = L + 1 := by simp only [L', hL, ↓reduceIte]
              omega
            · have hq_in := (hchar_u q).mp hold
              by_cases hq_ge : L' ≤ q.val
              · have hR : shrinkR := ⟨by omega, q, hqR, hmem⟩
                have : R' = R - 1 := by simp only [R', hR, ↓reduceIte]
                omega
              · omega
      · by_cases hL : shrinkL <;> by_cases hR : shrinkR
        · have h1 := hL.1; have h2 := hR.1
          simp only [L', R', hL, hR, ↓reduceIte] at h2 ⊢; omega
        · have h1 := hL.1; simp only [L', R', hL, hR, ↓reduceIte]; omega
        · have h2 := hR.1; simp only [L', R', hL, hR, ↓reduceIte] at h2 ⊢; omega
        · simp only [L', R', hL, hR, ↓reduceIte]; omega
  obtain ⟨L, R, hLR, hRle, hchar_T, hbd_T⟩ := hpost (T - t_vc) (by omega)
  have hsum_T : t_vc + (T - t_vc) = T := by omega
  rw [hsum_T] at hchar_T hbd_T
  have hLR_eq : L = R := by
    by_contra hne
    let q : Fin (K.cycleLen m) := ⟨L, by omega⟩
    have hnot := (hchar_T q).mpr ⟨le_rfl, by dsimp only [q]; omega⟩
    exact hnot (S.complete (.cycle m q))
  rw [hLR_eq, Nat.sub_self, Nat.sub_zero] at hbd_T
  exact hbd_T

/-- **Originator Comparison Theorem** (`Section 5`, `main.tex:234` & `main.tex:271`,
`arXiv:2509.26426`): in any `k`-cycle graph `G_k`, the central vertex `v_c` has minimum
broadcast time among all vertices: `b(v_c, G_k) ≤ b(u, G_k)` for every `u ∈ V(G_k)`. -/
theorem broadcastTime_center_le (K : KCycleGraph) (u : KCycleVertex K) :
    broadcastTime K.toSimpleGraph .center ≤ broadcastTime K.toSimpleGraph u := by
  classical
  cases u with
  | center => exact le_rfl
  | cycle m p =>
    obtain ⟨S⟩ := exists_broadcastScheme_broadcastTime K.connected (.cycle m p)
    let T := broadcastTime K.toSimpleGraph (.cycle m p)
    have hex_tvc : ∃ t, KCycleVertex.center ∈ informedAt {.cycle m p} S.calls t :=
      ⟨T, S.complete .center⟩
    let t_vc : ℕ := Nat.find hex_tvc
    have hmem_tvc : KCycleVertex.center ∈ informedAt {.cycle m p} S.calls t_vc :=
      Nat.find_spec hex_tvc
    have hnot_lt : ∀ t < t_vc, KCycleVertex.center ∉ informedAt {.cycle m p} S.calls t :=
      fun t ht ↦ Nat.find_min hex_tvc ht
    have htvc_le_T : t_vc ≤ T := Nat.find_min' hex_tvc (S.complete .center)
    have htvc_pos : 1 ≤ t_vc := by
      by_contra h0
      have hz : t_vc = 0 := by omega
      rw [hz, informedAt_zero, Set.mem_singleton_iff] at hmem_tvc
      cases hmem_tvc
    have hother_ge : ∀ i : Fin K.numCycles, i ≠ m →
        ∀ r ∈ centerCallsTo S i, t_vc ≤ r.val := by
      intro i _ r hr
      rw [mem_centerCallsTo_iff] at hr
      obtain ⟨q, hq⟩ := hr
      have hcs := S.sender_informed r .center (.cycle i q) hq
      exact Nat.find_min' hex_tvc hcs
    by_cases ht1 : t_vc = 1
    · have hTpos : 0 < T := by omega
      have hmem1 : KCycleVertex.center ∈ informedAt {.cycle m p} S.calls 1 := ht1 ▸ hmem_tvc
      have hp_end : p.val = 0 ∨ p.val + 1 = K.cycleLen m := by
        rw [informedAt_succ_of_lt _ _ hTpos, informedAt_zero] at hmem1
        rcases hmem1 with h | ⟨u, hu⟩
        · simp only [Set.mem_singleton_iff] at h; cases h
        · have hu0 := S.sender_informed ⟨0, hTpos⟩ u .center hu
          simp only [informedAt_zero, Set.mem_singleton_iff] at hu0
          subst hu0
          have hadj := S.adj ⟨0, hTpos⟩ (.cycle m p) .center hu
          rwa [KCycleGraph.adj_cycle_center_iff] at hadj
      suffices hzero : ∀ (p' : Fin (K.cycleLen m))
          (S' : BroadcastScheme K.toSimpleGraph (.cycle m p') T),
          p'.val = 0 →
          KCycleVertex.center ∈ informedAt {.cycle m p'} S'.calls 1 →
          broadcastTime K.toSimpleGraph .center ≤ T by
        rcases hp_end with hp0 | hplast
        · exact hzero p S hp0 hmem1
        · let e := K.flipCycleIso m
          let S' := S.mapIso e
          let p' : Fin (K.cycleLen m) := ⟨0, by have := K.two_le_cycleLen m; omega⟩
          have he_u : e (.cycle m p) = .cycle m p' := by
            rw [K.flipCycleIso_cycle_self]
            congr 1
            exact Fin.ext (by dsimp only [p']; omega)
          have hmem1_S' : KCycleVertex.center ∈ informedAt {e (.cycle m p)} S'.calls 1 := by
            rw [BroadcastScheme.mapIso_informedAt]
            exact ⟨.center, hmem1, K.flipCycleIso_center m⟩
          have hmem1' : ∀ (v' : KCycleVertex K) (hv' : e (.cycle m p) = v'),
              KCycleVertex.center ∈ informedAt {v'} (hv' ▸ S').calls 1 := by
            rintro _ rfl
            exact hmem1_S'
          exact hzero p' (he_u ▸ S') rfl (hmem1' (.cycle m p') he_u)
      intro p' S' hp0 hmem1'
      obtain ⟨hRm1, hRm_ge1, hcap_m⟩ := origin_cycle_bound_of_tvc_one S' hp0 hmem1'
      let R' : Fin K.numCycles → Finset (Fin T) := fun i ↦
        if i = m then insert ⟨0, hTpos⟩ (centerCallsTo S' m) else centerCallsTo S' i
      have hother_ge' : ∀ i : Fin K.numCycles, i ≠ m → ∀ r ∈ centerCallsTo S' i, 1 ≤ r.val := by
        intro i _ r hr
        rw [mem_centerCallsTo_iff] at hr
        obtain ⟨q, hq⟩ := hr
        have hcs := S'.sender_informed r .center (.cycle i q) hq
        by_contra hlt
        have hr0 : r.val = 0 := by omega
        rw [hr0, informedAt_zero, Set.mem_singleton_iff] at hcs
        cases hcs
      have hsch := K.exists_scheme_from_center_of_schedule T R' ?_ ?_ ?_
      · obtain ⟨Sc⟩ := hsch
        exact broadcastTime_le_of_scheme Sc
      · intro i
        dsimp only [R']
        split
        · rename_i him
          subst him
          constructor
          · exact Finset.card_pos.mpr ⟨⟨0, hTpos⟩, Finset.mem_insert_self _ _⟩
          · have hle := Finset.card_insert_le (⟨0, hTpos⟩ : Fin T) (centerCallsTo S' i)
            omega
        · rename_i hne_m
          have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p' ≠ .cycle i q := fun q h ↦
            hne_m (KCycleVertex.cycle.inj h).1.symm
          have hb := cycle_capacity_bound S' i hv
          exact ⟨hb.1, hb.2.1⟩
      · intro i j hij
        dsimp only [R']
        by_cases him : i = m <;> by_cases hjm : j = m
        · exact absurd (him.trans hjm.symm) hij
        · subst him
          simp only [↓reduceIte, hjm, Finset.disjoint_insert_left]
          refine ⟨?_, centerCallsTo_disjoint S' hij⟩
          intro h0mem
          have := hother_ge' j hjm ⟨0, hTpos⟩ h0mem
          dsimp only at this
          omega
        · subst hjm
          simp only [↓reduceIte, him, Finset.disjoint_insert_right]
          refine ⟨?_, centerCallsTo_disjoint S' hij⟩
          intro h0mem
          have := hother_ge' i him ⟨0, hTpos⟩ h0mem
          dsimp only at this
          omega
        · simp only [him, hjm, ↓reduceIte]
          exact centerCallsTo_disjoint S' hij
      · intro i
        dsimp only [R']
        split
        · rename_i him
          subst him
          have h0not : (⟨0, hTpos⟩ : Fin T) ∉ centerCallsTo S' i := by
            intro hmem
            have := hRm_ge1 ⟨0, hTpos⟩ hmem
            dsimp only at this
            omega
          rw [Finset.sum_insert h0not]
          simpa only [Nat.sub_zero] using hcap_m
        · rename_i hne_m
          have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p' ≠ .cycle i q := fun q h ↦
            hne_m (KCycleVertex.cycle.inj h).1.symm
          exact (cycle_capacity_bound S' i hv).2.2
    · have htvc2 : 2 ≤ t_vc := by omega
      have h0T : 0 < T := by omega
      have h1T : 1 < T := by omega
      have hlm_le : K.cycleLen m ≤ 2 * T - 1 :=
        origin_cycle_bound_of_two_le_tvc S htvc2 htvc_le_T hmem_tvc hnot_lt
      let R' : Fin K.numCycles → Finset (Fin T) := fun i ↦
        if i = m then {⟨0, h0T⟩, ⟨1, h1T⟩} else centerCallsTo S i
      have h01_ne : (⟨0, h0T⟩ : Fin T) ≠ ⟨1, h1T⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hsch := K.exists_scheme_from_center_of_schedule T R' ?_ ?_ ?_
      · obtain ⟨Sc⟩ := hsch
        exact broadcastTime_le_of_scheme Sc
      · intro i
        dsimp only [R']
        split
        · rw [Finset.card_pair h01_ne]; omega
        · rename_i hne_m
          have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p ≠ .cycle i q := fun q h ↦
            hne_m (KCycleVertex.cycle.inj h).1.symm
          have hb := cycle_capacity_bound S i hv
          exact ⟨hb.1, hb.2.1⟩
      · intro i j hij
        dsimp only [R']
        by_cases him : i = m <;> by_cases hjm : j = m
        · exact absurd (him.trans hjm.symm) hij
        · subst him
          simp only [↓reduceIte, hjm, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
          refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
          · have := hother_ge j hjm ⟨0, h0T⟩ h0; dsimp only at this; omega
          · have := hother_ge j hjm ⟨1, h1T⟩ h1; dsimp only at this; omega
        · subst hjm
          simp only [↓reduceIte, him, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
          refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
          · have := hother_ge i him ⟨0, h0T⟩ h0; dsimp only at this; omega
          · have := hother_ge i him ⟨1, h1T⟩ h1; dsimp only at this; omega
        · simp only [him, hjm, ↓reduceIte]
          exact centerCallsTo_disjoint S hij
      · intro i
        dsimp only [R']
        split
        · rename_i him
          subst him
          rw [Finset.sum_pair h01_ne]
          change K.cycleLen i ≤ (T - 0) + (T - 1)
          omega
        · rename_i hne_m
          have hv : ∀ q : Fin (K.cycleLen i), KCycleVertex.cycle m p ≠ .cycle i q := fun q h ↦
            hne_m (KCycleVertex.cycle.inj h).1.symm
          exact (cycle_capacity_bound S i hv).2.2

/-- Every originator `u` in a `k`-cycle graph satisfies `b(u, G_k) ≥ k + 1` (`main.tex:271`). -/
theorem numCycles_add_one_le_broadcastTime (K : KCycleGraph) (u : KCycleVertex K) :
    K.numCycles + 1 ≤ broadcastTime K.toSimpleGraph u :=
  (lemma1_numCycles_add_one_le K).trans (broadcastTime_center_le K u)

end Papers.arxiv_2509_26426

end
