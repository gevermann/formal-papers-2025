module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Aniket Murhekar, "Existence of
   2-EFX Allocations of Chores", arXiv:2507.19461, https://arxiv.org/abs/2507.19461. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19461.Defs
import CslibFrontier.Foundations.Analysis.Brouwer.KKMS
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Existence of Integral MPB + pEF1 Allocations for Chores

This module gives an unconditional proof under standard Lean axioms of the existence of a complete
integral allocation `X` and strictly positive chore prices `p` satisfying both the
minimum-pain-per-buck (`IsMPB`) and price-envy-freeness-up-to-one-chore (`IsPEF1`) conditions
(`exists_mpb_pef1`, cited in `main.tex:472` as Mahara 2025).

The proof combines four self-contained ingredients:

1. **Bipartite forest orientation (`exists_parent_orientation`)**: Any finite acyclic bipartite
   graph `E ⊆ Fin n × Fin m` admits a chore-to-agent parent map `par : Fin m → Fin n` and an
   agent-to-chore parent map `pchore : Fin n → Option (Fin m)` such that every edge `(i, j) ∈ E`
   has either `par j = i` or `pchore i = some j`. (Reused in `EREquilibrium.lean`.)
2. **Non-degeneracy perturbation (`exists_nonDegenerate_close`)**: Every `ChoreInstance` admits
   arbitrarily close non-degenerate perturbations whose MPB bipartite graph `G(λ)` is acyclic for
   all `λ ∈ Δ^{n-1}`.
3. **KKM fixed point + forest pEF1 rounding (`exists_mpb_pef1_of_nonDegenerate`)**: Applying the
   KKM lemma (`Cslib.Brouwer.exists_mem_iInter_of_kkmCover`) to closed maximal-`p_{-1}`-bundle
   sets on `Δ^{n-1}` yields prices `p(λ*)` whose minimax `p_{-1}` threshold `τ` is dominated by
   every agent's neighborhood `p_{-1}(N_G(i))`, and maximizing parent-assigned chores over the
   acyclic graph `G(λ*)` yields a complete MPB + pEF1 allocation.
4. **Compactness limit (`exists_mpb_pef1`)**: Passing to a convergent subsequence of normalized
   prices on the compact simplex `Δ^{m-1}` with constant integral assignment transfers MPB and
   pEF1 to arbitrary positive chore instances.
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible BundleAllocation ChoreInstance
open Filter Topology

/-! ### Part 1: Acyclic bipartite graphs and parent orientations -/

/-- A bipartite relation `E : Fin n → Fin m → Prop` has an alternating simple cycle if there exist
`k ≥ 2`, `k` distinct agents `a : Fin k → Fin n`, and `k` distinct chores `b : Fin k → Fin m`
forming edges `(a r, b r)` and `(a ((r + 1) % k), b r)` for all `r : Fin k`. -/
def HasAltCycle {n m : ℕ} (E : Fin n → Fin m → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 2 ≤ k) (a : Fin k → Fin n) (b : Fin k → Fin m),
    Function.Injective a ∧ Function.Injective b ∧
      ∀ r : Fin k, E (a r) (b r) ∧
        E (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r)

theorem hasAltCycle_iff {n m : ℕ} {E : Fin n → Fin m → Prop} :
    HasAltCycle E ↔
      ∃ (k : ℕ) (_ : 2 ≤ k) (a : Fin k → Fin n) (b : Fin k → Fin m),
        Function.Injective a ∧ Function.Injective b ∧
          ∀ r : Fin k, E (a r) (b r) ∧
            E (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) :=
  Iff.rfl

private theorem exists_altCycle_of_min_deg_two {n m : ℕ} {E : Fin n → Fin m → Prop}
    [DecidableRel E] {SA : Finset (Fin n)} {SB : Finset (Fin m)}
    (hSB : SB.Nonempty)
    (hdegB : ∀ j ∈ SB, 2 ≤ (SA.filter fun i ↦ E i j).card)
    (hdegA : ∀ i ∈ SA, 2 ≤ (SB.filter fun j ↦ E i j).card) :
    HasAltCycle E := by
  obtain ⟨b0, hb0⟩ := hSB
  have ha0_ne : (SA.filter fun i ↦ E i b0).Nonempty :=
    Finset.card_pos.1 (by have := hdegB b0 hb0; omega)
  let a0 : Fin n := ha0_ne.choose
  have ha0_spec : a0 ∈ SA ∧ E a0 b0 := Finset.mem_filter.1 ha0_ne.choose_spec
  -- Build a non-backtracking infinite alternating walk `w t = (a t, b t)` in `SA × SB`
  let State := {p : Fin n × Fin m // p.1 ∈ SA ∧ p.2 ∈ SB ∧ E p.1 p.2}
  let nextA : ∀ x : State, {a' : Fin n // a' ≠ x.1.1 ∧ a' ∈ SA ∧ E a' x.1.2} := fun x ↦
    have hna : ((SA.filter fun i ↦ E i x.1.2).erase x.1.1).Nonempty := by
      refine Finset.card_pos.1 ?_
      have h1 := hdegB x.1.2 x.2.2.1
      have hmem : x.1.1 ∈ SA.filter fun i ↦ E i x.1.2 := Finset.mem_filter.2 ⟨x.2.1, x.2.2.2⟩
      have h2 := Finset.card_erase_of_mem hmem
      omega
    have hm := Finset.mem_erase.1 hna.choose_spec
    have hf := Finset.mem_filter.1 hm.2
    ⟨hna.choose, hm.1, hf.1, hf.2⟩
  let nextB : ∀ x : State, {b' : Fin m // b' ≠ x.1.2 ∧ b' ∈ SB ∧ E (nextA x).1 b'} := fun x ↦
    have hnb : ((SB.filter fun j ↦ E (nextA x).1 j).erase x.1.2).Nonempty := by
      refine Finset.card_pos.1 ?_
      have h1 := hdegA (nextA x).1 (nextA x).2.2.1
      have hmem : x.1.2 ∈ SB.filter fun j ↦ E (nextA x).1 j :=
        Finset.mem_filter.2 ⟨x.2.2.1, (nextA x).2.2.2⟩
      have h2 := Finset.card_erase_of_mem hmem
      omega
    have hm := Finset.mem_erase.1 hnb.choose_spec
    have hf := Finset.mem_filter.1 hm.2
    ⟨hnb.choose, hm.1, hf.1, hf.2⟩
  let step : State → State := fun x ↦
    ⟨((nextA x).1, (nextB x).1), (nextA x).2.2.1, (nextB x).2.2.1, (nextB x).2.2.2⟩
  let w : ℕ → State := fun t ↦ Nat.iterate step t ⟨(a0, b0), ha0_spec.1, hb0, ha0_spec.2⟩
  let a : ℕ → Fin n := fun t ↦ (w t).1.1
  let b : ℕ → Fin m := fun t ↦ (w t).1.2
  have hw_edge : ∀ t : ℕ, E (a t) (b t) := fun t ↦ (w t).2.2.2
  have hw_step : ∀ t : ℕ, a (t + 1) ≠ a t ∧ E (a (t + 1)) (b t) ∧ b (t + 1) ≠ b t := by
    intro t
    have hwsucc : w (t + 1) = step (w t) := Function.iterate_succ_apply' step t _
    have ha1 : a (t + 1) = (nextA (w t)).1 := congrArg (fun z : State ↦ z.1.1) hwsucc
    have hb1 : b (t + 1) = (nextB (w t)).1 := congrArg (fun z : State ↦ z.1.2) hwsucc
    rw [ha1, hb1]
    exact ⟨(nextA (w t)).2.1, (nextA (w t)).2.2.2, (nextB (w t)).2.1⟩
  -- Interleaved vertex sequence `v (2t) = inl (a t)`, `v (2t + 1) = inr (b t)`
  let v : ℕ → Fin n ⊕ Fin m := fun s ↦
    if s % 2 = 0 then Sum.inl (a (s / 2)) else Sum.inr (b (s / 2))
  have hv_even : ∀ t : ℕ, v (2 * t) = Sum.inl (a t) := fun t ↦ by
    simp [v, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
  have hv_odd : ∀ t : ℕ, v (2 * t + 1) = Sum.inr (b t) := fun t ↦ by
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    simp [v, hmod, hdiv]
  have hv_no_back : ∀ s : ℕ, v (s + 2) ≠ v s := by
    intro s
    rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · rw [show 2 * t + 2 = 2 * (t + 1) by omega, hv_even, hv_even]
      intro h; exact (hw_step t).1 (Sum.inl.inj h)
    · rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega, hv_odd, hv_odd]
      intro h; exact (hw_step t).2.2 (Sum.inr.inj h)
  -- Since `Fin n ⊕ Fin m` is finite, `v` has a repeat `v p = v (p + d)` with `d > 0`
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ p : ℕ, v p = v (p + d) := by
    obtain ⟨p, q, hne, hEq⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨q - p, by omega, p, by rwa [Nat.add_sub_of_le hlt.le]⟩
    · exact ⟨p - q, by omega, q, by rw [Nat.add_sub_of_le hgt.le]; exact hEq.symm⟩
  classical
  let d : ℕ := Nat.find hex_rep
  have hd_spec : 0 < d ∧ ∃ p : ℕ, v p = v (p + d) := Nat.find_spec hex_rep
  have hd_min : ∀ d' < d, ¬ (0 < d' ∧ ∃ p : ℕ, v p = v (p + d')) :=
    fun d' hd' ↦ Nat.find_min hex_rep hd'
  obtain ⟨p, hp_eq⟩ := hd_spec.2
  -- Same parity: `d` is even (`d = 2 * k`) and `k ≥ 2`
  have hd_even : d % 2 = 0 := by
    by_contra hodd
    have hp_par : (p % 2 = 0 ∧ (p + d) % 2 = 1) ∨ (p % 2 = 1 ∧ (p + d) % 2 = 0) := by omega
    rcases hp_par with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [v, h1, h2] at hp_eq
    · simp [v, h1, h2] at hp_eq
  let k : ℕ := d / 2
  have hd_eq : d = 2 * k := by omega
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    have hd2 : d = 2 := by omega
    rw [hd2] at hp_eq
    exact hv_no_back p hp_eq.symm
  -- Minimality of `d`: `v` is injective on `[p, p + d)`
  have hv_inj : ∀ s₁ s₂ : ℕ, p ≤ s₁ → s₁ < p + d → p ≤ s₂ → s₂ < p + d → v s₁ = v s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs1l hs1u hs2l hs2u hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hd_min (s₂ - s₁) (by omega) ⟨by omega, s₁, by rwa [Nat.add_sub_of_le hlt.le]⟩
    · exact hd_min (s₁ - s₂) (by omega)
        ⟨by omega, s₂, by rw [Nat.add_sub_of_le hgt.le]; exact hEq.symm⟩
  -- Split on parity of `p`
  rcases Nat.even_or_odd' p with ⟨t0, rfl | rfl⟩
  · -- `p = 2 * t0`: `a (t0 + k) = a t0`
    have ha_wrap : a (t0 + k) = a t0 := by
      have h1 := hp_eq
      rw [hd_eq, show 2 * t0 + 2 * k = 2 * (t0 + k) by omega, hv_even, hv_even] at h1
      exact (Sum.inl.inj h1).symm
    refine ⟨k, hk_ge2, fun r ↦ a (t0 + r.val), fun r ↦ b (t0 + r.val), ?_, ?_, ?_⟩
    · intro r₁ r₂ hEq
      dsimp only at hEq
      have hveq : v (2 * (t0 + r₁.val)) = v (2 * (t0 + r₂.val)) := by rw [hv_even, hv_even, hEq]
      have hs := hv_inj _ _ (by omega) (by omega) (by omega) (by omega) hveq
      exact Fin.ext (by omega)
    · intro r₁ r₂ hEq
      dsimp only at hEq
      have hveq : v (2 * (t0 + r₁.val) + 1) = v (2 * (t0 + r₂.val) + 1) := by
        rw [hv_odd, hv_odd, hEq]
      have hs := hv_inj _ _ (by omega) (by omega) (by omega) (by omega) hveq
      exact Fin.ext (by omega)
    · intro r
      refine ⟨hw_edge (t0 + r.val), ?_⟩
      by_cases hr : r.val + 1 < k
      · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hr
        dsimp only
        rw [hmod, show t0 + (r.val + 1) = (t0 + r.val) + 1 by omega]
        exact (hw_step (t0 + r.val)).2.1
      · have hreq : r.val + 1 = k := by omega
        have hmod : (r.val + 1) % k = 0 := by rw [hreq, Nat.mod_self]
        dsimp only
        rw [hmod, Nat.add_zero, ← ha_wrap, show t0 + k = (t0 + r.val) + 1 by omega]
        exact (hw_step (t0 + r.val)).2.1
  · -- `p = 2 * t0 + 1`: `b (t0 + k) = b t0`
    have hb_wrap : b (t0 + k) = b t0 := by
      have h1 := hp_eq
      rw [hd_eq, show 2 * t0 + 1 + 2 * k = 2 * (t0 + k) + 1 by omega, hv_odd, hv_odd] at h1
      exact (Sum.inr.inj h1).symm
    refine ⟨k, hk_ge2, fun r ↦ a (t0 + 1 + r.val), fun r ↦ b (t0 + 1 + r.val), ?_, ?_, ?_⟩
    · intro r₁ r₂ hEq
      dsimp only at hEq
      have hveq : v (2 * (t0 + 1 + r₁.val)) = v (2 * (t0 + 1 + r₂.val)) := by
        rw [hv_even, hv_even, hEq]
      have hs := hv_inj _ _ (by omega) (by omega) (by omega) (by omega) hveq
      exact Fin.ext (by omega)
    · intro r₁ r₂ hEq
      dsimp only at hEq
      -- Map each `r` to an index in `[2*t0 + 1, 2*t0 + 1 + 2*k)` with the same `v` value
      let idx : Fin k → ℕ := fun r ↦
        if r.val + 1 = k then 2 * t0 + 1 else 2 * (t0 + 1 + r.val) + 1
      have hidx_v : ∀ r : Fin k, v (idx r) = Sum.inr (b (t0 + 1 + r.val)) := by
        intro r
        dsimp only [idx]
        split_ifs with hr
        · rw [hv_odd, show t0 + 1 + r.val = t0 + k by omega, hb_wrap]
        · rw [hv_odd]
      have hidx_mem : ∀ r : Fin k, 2 * t0 + 1 ≤ idx r ∧ idx r < 2 * t0 + 1 + d := by
        intro r
        dsimp only [idx]
        split_ifs with hr <;> omega
      have hveq : v (idx r₁) = v (idx r₂) := by rw [hidx_v, hidx_v, hEq]
      have hs := hv_inj _ _ (hidx_mem r₁).1 (hidx_mem r₁).2 (hidx_mem r₂).1 (hidx_mem r₂).2 hveq
      dsimp only [idx] at hs
      split_ifs at hs with h1 h2 <;> exact Fin.ext (by omega)
    · intro r
      refine ⟨hw_edge (t0 + 1 + r.val), ?_⟩
      by_cases hr : r.val + 1 < k
      · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hr
        dsimp only
        rw [hmod, show t0 + 1 + (r.val + 1) = (t0 + 1 + r.val) + 1 by omega]
        exact (hw_step (t0 + 1 + r.val)).2.1
      · have hreq : r.val + 1 = k := by omega
        have hmod : (r.val + 1) % k = 0 := by rw [hreq, Nat.mod_self]
        dsimp only
        rw [hmod, Nat.add_zero, show t0 + 1 + r.val = t0 + k by omega, hb_wrap]
        exact (hw_step t0).2.1

/-- **Bipartite forest parent-orientation lemma**: if a bipartite relation `E` on `Fin n × Fin m`
has no alternating simple cycle and every chore in `SB` has a neighbor in `SA`, then there exist
`par : Fin m → Fin n` and `pchore : Fin n → Option (Fin m)` such that `par j ∈ SA` with
`E (par j) j` for all `j ∈ SB`, and every edge `(i, j) ∈ E` (`i ∈ SA, j ∈ SB`) satisfies either
`par j = i` or `pchore i = some j`. -/
theorem exists_parent_orientation {n m : ℕ} (hn : 0 < n) (E : Fin n → Fin m → Prop)
    (hacyc : ¬ HasAltCycle E) (SA : Finset (Fin n)) (SB : Finset (Fin m))
    (hcov : ∀ j ∈ SB, ∃ i ∈ SA, E i j) :
    ∃ (par : Fin m → Fin n) (pchore : Fin n → Option (Fin m)),
      (∀ j ∈ SB, par j ∈ SA ∧ E (par j) j) ∧
      (∀ i ∈ SA, ∀ j ∈ SB, E i j → par j = i ∨ pchore i = some j) := by
  classical
  -- Strong induction on `N = SA.card + SB.card`
  suffices h : ∀ N : ℕ, ∀ (SA : Finset (Fin n)) (SB : Finset (Fin m)),
      SA.card + SB.card = N →
      (∀ j ∈ SB, ∃ i ∈ SA, E i j) →
      ∃ (par : Fin m → Fin n) (pchore : Fin n → Option (Fin m)),
        (∀ j ∈ SB, par j ∈ SA ∧ E (par j) j) ∧
        (∀ i ∈ SA, ∀ j ∈ SB, E i j → par j = i ∨ pchore i = some j) by
    exact h (SA.card + SB.card) SA SB rfl hcov
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro SA SB hcard hcov
    rcases SB.eq_empty_or_nonempty with rfl | hSB
    · exact ⟨fun _ ↦ ⟨0, hn⟩, fun _ ↦ none, fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · by_cases hleafB : ∃ j ∈ SB, (SA.filter fun i ↦ E i j).card = 1
      · -- Case 1: Peel a degree-1 chore `j₀ ∈ SB`
        obtain ⟨j₀, hj₀SB, hdeg1⟩ := hleafB
        obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.1 hdeg1
        have hi₀_mem : i₀ ∈ SA ∧ E i₀ j₀ := by
          have hm : i₀ ∈ SA.filter fun i ↦ E i j₀ := hi₀_eq ▸ Finset.mem_singleton_self i₀
          exact Finset.mem_filter.1 hm
        have hlt : SA.card + (SB.erase j₀).card < N := by
          rw [Finset.card_erase_of_mem hj₀SB]
          have : 0 < SB.card := Finset.card_pos.2 ⟨j₀, hj₀SB⟩
          omega
        obtain ⟨par', pchore', hpar', hpch'⟩ :=
          ih _ hlt SA (SB.erase j₀) rfl fun j hj ↦ hcov j (Finset.mem_of_mem_erase hj)
        refine ⟨fun j ↦ if j = j₀ then i₀ else par' j, pchore', ?_, ?_⟩
        · intro j hj
          dsimp only
          by_cases hjj₀ : j = j₀
          · rw [ite_eq_left hjj₀, hjj₀]; exact hi₀_mem
          · rw [ite_eq_right hjj₀]; exact hpar' j (Finset.mem_erase.2 ⟨hjj₀, hj⟩)
        · intro i hi j hj hij
          dsimp only
          by_cases hjj₀ : j = j₀
          · left
            rw [ite_eq_left hjj₀]
            have hm : i ∈ SA.filter fun x ↦ E x j₀ := Finset.mem_filter.2 ⟨hi, hjj₀ ▸ hij⟩
            rw [hi₀_eq] at hm
            exact (Finset.mem_singleton.1 hm).symm
          · rw [ite_eq_right hjj₀]
            exact hpch' i hi j (Finset.mem_erase.2 ⟨hjj₀, hj⟩) hij
      · -- Every `j ∈ SB` has `≥ 2` neighbors in `SA`
        have hdegB : ∀ j ∈ SB, 2 ≤ (SA.filter fun i ↦ E i j).card := by
          intro j hj
          obtain ⟨i, hi, hij⟩ := hcov j hj
          have hpos : 0 < (SA.filter fun x ↦ E x j).card :=
            Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hij⟩⟩
          have hne1 : (SA.filter fun x ↦ E x j).card ≠ 1 := fun h1 ↦ hleafB ⟨j, hj, h1⟩
          omega
        by_cases hlowA : ∃ i ∈ SA, (SB.filter fun j ↦ E i j).card ≤ 1
        · -- Case 2a/2b: Peel a degree `≤ 1` agent `i₀ ∈ SA`
          obtain ⟨i₀, hi₀SA, hdeg_le1⟩ := hlowA
          have hlt : (SA.erase i₀).card + SB.card < N := by
            rw [Finset.card_erase_of_mem hi₀SA]
            have : 0 < SA.card := Finset.card_pos.2 ⟨i₀, hi₀SA⟩
            omega
          have hcov' : ∀ j ∈ SB, ∃ i ∈ SA.erase i₀, E i j := by
            intro j hj
            have hcard2 := hdegB j hj
            have hne : ((SA.filter fun i ↦ E i j).erase i₀).Nonempty := by
              refine Finset.card_pos.1 ?_
              have := Finset.card_erase_le (s := SA.filter fun i ↦ E i j) (a := i₀)
              by_cases hm : i₀ ∈ SA.filter fun i ↦ E i j
              · rw [Finset.card_erase_of_mem hm]; omega
              · rw [Finset.erase_eq_of_notMem hm]; omega
            obtain ⟨i, hi⟩ := hne
            have h1 := Finset.mem_erase.1 hi
            have h2 := Finset.mem_filter.1 h1.2
            exact ⟨i, Finset.mem_erase.2 ⟨h1.1, h2.1⟩, h2.2⟩
          obtain ⟨par', pchore', hpar', hpch'⟩ := ih _ hlt (SA.erase i₀) SB rfl hcov'
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg_le1 with h0 | h1
          · refine ⟨par', pchore', fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_⟩
            · exact ⟨Finset.mem_of_mem_erase (hpar' j hj).1, (hpar' j hj).2⟩
            · by_cases hii₀ : i = i₀
              · exfalso
                have hpos : 0 < (SB.filter fun c ↦ E i₀ c).card :=
                  Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hii₀ ▸ hij⟩⟩
                omega
              · exact hpch' i (Finset.mem_erase.2 ⟨hii₀, hi⟩) j hj hij
          · obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.1 h1
            refine ⟨par', fun i ↦ if i = i₀ then some j₀ else pchore' i,
              fun j hj ↦ ⟨Finset.mem_of_mem_erase (hpar' j hj).1, (hpar' j hj).2⟩, ?_⟩
            intro i hi j hj hij
            dsimp only
            by_cases hii₀ : i = i₀
            · right
              rw [ite_eq_left hii₀]
              have hm : j ∈ SB.filter fun c ↦ E i₀ c := Finset.mem_filter.2 ⟨hj, hii₀ ▸ hij⟩
              rw [hj₀_eq] at hm
              rw [Finset.mem_singleton.1 hm]
            · rw [ite_eq_right hii₀]
              exact hpch' i (Finset.mem_erase.2 ⟨hii₀, hi⟩) j hj hij
        · -- Case 2c: Every vertex in `SA ∪ SB` has degree `≥ 2`, giving an alternating cycle
          have hdegA : ∀ i ∈ SA, 2 ≤ (SB.filter fun j ↦ E i j).card := by
            intro i hi
            by_contra hlt2
            exact hlowA ⟨i, hi, by omega⟩
          exact absurd (exists_altCycle_of_min_deg_two hSB hdegB hdegA) hacyc

/-! ### Part 2: Non-degeneracy and arbitrary perturbation -/

/-- A chore instance is non-degenerate if no simple alternating cycle in `K_{n, m}` has equal
alternating disutility products. -/
def ChoreInstance.IsNonDegenerate {n m : ℕ} (I : ChoreInstance n m) : Prop :=
  ∀ (k : ℕ) (_ : 2 ≤ k) (a : Fin k → Fin n) (b : Fin k → Fin m),
    Function.Injective a → Function.Injective b →
      ∏ r : Fin k, I.disutility (a r) (b r) ≠
        ∏ r : Fin k, I.disutility (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r)

theorem ChoreInstance.isNonDegenerate_iff {n m : ℕ} {I : ChoreInstance n m} :
    I.IsNonDegenerate ↔
      ∀ (k : ℕ) (_ : 2 ≤ k) (a : Fin k → Fin n) (b : Fin k → Fin m),
        Function.Injective a → Function.Injective b →
          ∏ r : Fin k, I.disutility (a r) (b r) ≠
            ∏ r : Fin k, I.disutility (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) :=
  Iff.rfl

private def NoBadCycleIn {n m : ℕ} (d : Fin n → Fin m → ℝ) (S : Finset (Fin n × Fin m)) : Prop :=
  ∀ (k : ℕ) (_ : 2 ≤ k) (a : Fin k → Fin n) (b : Fin k → Fin m),
    Function.Injective a → Function.Injective b →
    (∀ r : Fin k, (a r, b r) ∈ S ∧
      (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩, b r) ∈ S) →
    ∏ r : Fin k, d (a r) (b r) ≠
      ∏ r : Fin k, d (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r)

private theorem exists_nonDegenerate_close {n m : ℕ} (I : ChoreInstance n m)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ I' : ChoreInstance n m, I'.IsNonDegenerate ∧
      ∀ i j, |I'.disutility i j - I.disutility i j| < eps := by
  classical
  -- Induct on the active set `S : Finset (Fin n × Fin m)`
  suffices h : ∀ S : Finset (Fin n × Fin m),
      ∃ d : Fin n → Fin m → ℝ,
        (∀ i j, 0 < d i j) ∧
        (∀ i j, |d i j - I.disutility i j| < eps) ∧
        NoBadCycleIn d S by
    obtain ⟨d, hdpos, hdclose, hnobad⟩ := h Finset.univ
    refine ⟨⟨d, hdpos⟩, fun k hk a b ha hb ↦
      hnobad k hk a b ha hb fun _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdclose⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨I.disutility, I.disutility_pos, fun i j ↦ by simpa using heps, ?_⟩
    intro k hk a b _ _ hmem
    have h0 := (hmem ⟨0, by omega⟩).1
    exact absurd h0 (Finset.notMem_empty _)
  | @insert p S hpS ih =>
    rcases p with ⟨i₀, j₀⟩
    obtain ⟨d, hdpos, hdclose, hnobad⟩ := ih
    -- Define `d_x` updating only cell `(i₀, j₀)` to `x`
    let dx : ℝ → Fin n → Fin m → ℝ := fun x i j ↦ if i = i₀ ∧ j = j₀ then x else d i j
    -- The set of cycles `(k, a, b)` (with `k ≤ n`) is finite, and each forbids at most one `x`
    let Cyc := Σ k : Fin (n + 1), (Fin k.val → Fin n) × (Fin k.val → Fin m)
    let badFor : Cyc → Set ℝ := fun ⟨⟨k, _⟩, a, b⟩ ↦
      {x : ℝ | ∃ (_ : 2 ≤ k), Function.Injective a ∧ Function.Injective b ∧
        (∀ r : Fin k, (a r, b r) ∈ insert (i₀, j₀) S ∧
          (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩, b r) ∈ insert (i₀, j₀) S) ∧
        ∏ r : Fin k, dx x (a r) (b r) =
          ∏ r : Fin k, dx x (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r)}
    have hbadFor_sub : ∀ c : Cyc, (badFor c).Subsingleton := by
      rintro ⟨⟨k, _⟩, a, b⟩ x₁ hx₁ x₂ hx₂
      rcases hx₁ with ⟨hk, ha, hb, hmem, heq1⟩
      rcases hx₂ with ⟨_, _, _, _, heq2⟩
      by_cases hL : ∃ r₀ : Fin k, a r₀ = i₀ ∧ b r₀ = j₀
      · obtain ⟨r₀, har₀, hbr₀⟩ := hL
        -- `(i₀, j₀)` appears ONLY at `r = r₀` on the LHS, and NOWHERE on the RHS!
        have hLHS : ∀ x : ℝ, ∏ r : Fin k, dx x (a r) (b r) =
            x * ∏ r ∈ Finset.univ.erase r₀, d (a r) (b r) := by
          intro x
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          have h1 : dx x (a r₀) (b r₀) = x := by simp [dx, har₀, hbr₀]
          rw [h1]
          congr 1
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : r ≠ r₀ := (Finset.mem_erase.1 hr).1
          have hne_a : a r ≠ i₀ := fun h ↦ hne (ha (h.trans har₀.symm))
          simp [dx, hne_a]
        have hRHS : ∀ x : ℝ,
            ∏ r : Fin k, dx x (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) =
            ∏ r : Fin k, d (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) := by
          intro x
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hnot : ¬ (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = i₀ ∧ b r = j₀) := by
            rintro ⟨h1, h2⟩
            have hr_eq : r = r₀ := hb (h2.trans hbr₀.symm)
            have hshift : (⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r₀ :=
              ha (h1.trans har₀.symm)
            have hval : (r₀.val + 1) % k = r₀.val := by
              have := congrArg Fin.val hshift; rw [hr_eq] at this; exact this
            have hlt := r₀.isLt
            by_cases hlt1 : r₀.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
            · have : r₀.val + 1 = k := by omega
              rw [this, Nat.mod_self] at hval; omega
          simp [dx, hnot]
        rw [hLHS, hRHS] at heq1 heq2
        have hprod_pos : 0 < ∏ r ∈ Finset.univ.erase r₀, d (a r) (b r) :=
          Finset.prod_pos fun r _ ↦ hdpos _ _
        exact mul_right_cancel₀ hprod_pos.ne' (heq1.trans heq2.symm)
      · by_cases hR : ∃ r₀ : Fin k,
            a ⟨(r₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = i₀ ∧ b r₀ = j₀
        · obtain ⟨r₀, har₀, hbr₀⟩ := hR
          have hLHS : ∀ x : ℝ, ∏ r : Fin k, dx x (a r) (b r) =
              ∏ r : Fin k, d (a r) (b r) := by
            intro x
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            have hnot : ¬ (a r = i₀ ∧ b r = j₀) := fun h ↦ hL ⟨r, h⟩
            simp [dx, hnot]
          have hRHS : ∀ x : ℝ,
              ∏ r : Fin k, dx x (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) =
              x * ∏ r ∈ Finset.univ.erase r₀,
                d (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) := by
            intro x
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            have h1 : dx x (a ⟨(r₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r₀) = x := by
              simp [dx, har₀, hbr₀]
            rw [h1]
            congr 1
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            have hne : r ≠ r₀ := (Finset.mem_erase.1 hr).1
            have hne_b : b r ≠ j₀ := fun h ↦ hne (hb (h.trans hbr₀.symm))
            simp [dx, hne_b]
          rw [hLHS, hRHS] at heq1 heq2
          have hprod_pos : 0 < ∏ r ∈ Finset.univ.erase r₀,
              d (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) :=
            Finset.prod_pos fun r _ ↦ hdpos _ _
          exact mul_right_cancel₀ hprod_pos.ne' (heq1.symm.trans heq2)
        · -- Neither side uses `(i₀, j₀)`, contradicting `hnobad` on `S`
          exfalso
          have hmemS : ∀ r : Fin k, (a r, b r) ∈ S ∧
              (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩, b r) ∈ S := by
            intro r
            refine ⟨?_, ?_⟩
            · rcases Finset.mem_insert.1 (hmem r).1 with hEq | hIn
              · exact absurd ⟨r, Prod.mk.inj hEq⟩ hL
              · exact hIn
            · rcases Finset.mem_insert.1 (hmem r).2 with hEq | hIn
              · exact absurd ⟨r, Prod.mk.inj hEq⟩ hR
              · exact hIn
          have h1 : ∏ r : Fin k, dx x₁ (a r) (b r) = ∏ r : Fin k, d (a r) (b r) :=
            Finset.prod_congr rfl fun r _ ↦ by
              have hnot : ¬ (a r = i₀ ∧ b r = j₀) := fun h ↦ hL ⟨r, h⟩
              simp [dx, hnot]
          have h2 : ∏ r : Fin k, dx x₁ (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) =
              ∏ r : Fin k, d (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) :=
            Finset.prod_congr rfl fun r _ ↦ by
              have hnot : ¬ (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = i₀ ∧ b r = j₀) :=
                fun h ↦ hR ⟨r, h⟩
              simp [dx, hnot]
          rw [h1, h2] at heq1
          exact hnobad k hk a b ha hb hmemS heq1
    have hbad_fin : (⋃ c : Cyc, badFor c).Finite :=
      Set.finite_iUnion fun c ↦ (hbadFor_sub c).finite
    -- Pick `x` in the nonempty open interval `(max 0 (d₀ - eps), d₀ + eps)` avoiding `⋃ badFor`
    let lo : ℝ := max 0 (I.disutility i₀ j₀ - eps)
    let hi : ℝ := I.disutility i₀ j₀ + eps
    have hlohi : lo < hi := max_lt (by linarith [I.disutility_pos i₀ j₀]) (by linarith)
    have hinf : (Set.Ioo lo hi).Infinite := Set.Ioo_infinite hlohi
    obtain ⟨x, hxIoo, hxNotBad⟩ := (hinf.sdiff hbad_fin).nonempty
    have hx_pos : 0 < x := lt_of_le_of_lt (le_max_left _ _) hxIoo.1
    have hx_close : |x - I.disutility i₀ j₀| < eps := by
      have h1 : I.disutility i₀ j₀ - eps < x := lt_of_le_of_lt (le_max_right _ _) hxIoo.1
      have h2 : x < I.disutility i₀ j₀ + eps := hxIoo.2
      rw [abs_lt]
      constructor <;> linarith
    refine ⟨dx x, fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
    · dsimp only [dx]
      split_ifs
      · exact hx_pos
      · exact hdpos i j
    · dsimp only [dx]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact hx_close
      · exact hdclose i j
    · intro k hk a b ha hb hmem heq
      have hkle : k ≤ n := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective a ha
      have hklt : k < n + 1 := Nat.lt_succ_of_le hkle
      exact hxNotBad (Set.mem_iUnion.2 ⟨⟨⟨k, hklt⟩, a, b⟩, hk, ha, hb, hmem, heq⟩)

/-! ### Part 3: Continuous price maps, KKM fixed point, and Forest pEF1 Lemma -/

private theorem continuous_finset_max' {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → α → ℝ) (hf : ∀ j ∈ S, Continuous (f j)) :
    Continuous fun x ↦ (S.image fun j ↦ f j x).max' (hS.image _) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hcont_a := hf a (Finset.mem_insert_self a s)
      have hcont_s := ih hs fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have heq : (fun x ↦ ((insert a s).image fun j ↦ f j x).max' (hS.image _)) =
          fun x ↦ max (f a x) ((s.image fun j ↦ f j x).max' (hs.image _)) := by
        funext x
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
          rcases Finset.mem_insert.1 hj with rfl | hjs
          · exact le_max_left _ _
          · exact le_max_of_le_right
              (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j ↦ f j x) hjs))
        · refine max_le ?_ ?_
          · exact Finset.le_max' _ _
              (Finset.mem_image_of_mem (fun j ↦ f j x) (Finset.mem_insert_self a s))
          · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
            obtain ⟨j, hjs, rfl⟩ := Finset.mem_image.1 hy
            exact Finset.le_max' _ _
              (Finset.mem_image_of_mem (fun j ↦ f j x) (Finset.mem_insert_of_mem hjs))
      rw [heq]
      exact hcont_a.max hcont_s

private theorem continuous_finset_min' {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → α → ℝ) (hf : ∀ j ∈ S, Continuous (f j)) :
    Continuous fun x ↦ (S.image fun j ↦ f j x).min' (hS.image _) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hcont_a := hf a (Finset.mem_insert_self a s)
      have hcont_s := ih hs fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have heq : (fun x ↦ ((insert a s).image fun j ↦ f j x).min' (hS.image _)) =
          fun x ↦ min (f a x) ((s.image fun j ↦ f j x).min' (hs.image _)) := by
        funext x
        apply le_antisymm
        · refine le_min ?_ ?_
          · exact Finset.min'_le _ _
              (Finset.mem_image_of_mem (fun j ↦ f j x) (Finset.mem_insert_self a s))
          · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
            obtain ⟨j, hjs, rfl⟩ := Finset.mem_image.1 hy
            exact Finset.min'_le _ _
              (Finset.mem_image_of_mem (fun j ↦ f j x) (Finset.mem_insert_of_mem hjs))
        · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
          rcases Finset.mem_insert.1 hj with rfl | hjs
          · exact min_le_left _ _
          · exact min_le_of_right_le
              (Finset.min'_le _ _ (Finset.mem_image_of_mem (fun j ↦ f j x) hjs))
      rw [heq]
      exact hcont_a.min hcont_s

private theorem continuous_priceSum {m : ℕ} (S : Finset (Fin m)) :
    Continuous fun p : Fin m → ℝ ↦ priceSum p S := by
  have heq : (fun p : Fin m → ℝ ↦ priceSum p S) = fun p ↦ ∑ j ∈ S, p j :=
    funext fun p ↦ priceSum_eq_sum p S
  rw [heq]
  exact continuous_finsetSum S fun j _ ↦ continuous_apply j

private theorem continuous_priceExclMax {m : ℕ} (S : Finset (Fin m)) :
    Continuous fun p : Fin m → ℝ ↦ priceExclMax p S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [priceExclMax_empty]; exact continuous_const
  · have heq : (fun p : Fin m → ℝ ↦ priceExclMax p S) =
        fun p ↦ (S.image fun j ↦ priceSum p (S \ {j})).min' (hS.image _) := by
      funext p
      apply le_antisymm
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hy
        exact priceExclMax_le_sdiff_singleton p hjS
      · obtain ⟨j, hjS, hjEq⟩ := exists_eq_priceExclMax p hS
        rw [← hjEq]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hjS)
    rw [heq]
    exact continuous_finset_min' S hS (fun j p ↦ priceSum p (S \ {j}))
      fun j _ ↦ continuous_priceSum (S \ {j})

/-- Maximum inverse-pain ratio `q_j(λ) = max_i (λ_i / d_{ij})` for `0 < n`. -/
private noncomputable def mpbMax {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m)
    (lam : Fin n → ℝ) (j : Fin m) : ℝ :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (Finset.univ.image fun i : Fin n ↦ lam i / I.disutility i j).max'
    (Finset.univ_nonempty.image _)

private theorem le_mpbMax {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m)
    (lam : Fin n → ℝ) (i : Fin n) (j : Fin m) :
    lam i / I.disutility i j ≤ mpbMax hn I lam j := by
  unfold mpbMax
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun h : Fin n ↦ lam h / I.disutility h j) (Finset.mem_univ i))

private theorem exists_eq_mpbMax {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m)
    (lam : Fin n → ℝ) (j : Fin m) :
    ∃ i : Fin n, lam i / I.disutility i j = mpbMax hn I lam j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1
    ((Finset.univ.image fun i : Fin n ↦ lam i / I.disutility i j).max'_mem
      (Finset.univ_nonempty.image _))
  exact ⟨i, hi⟩

private theorem mpbMax_pos {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m)
    {lam : Fin n → ℝ} (hsum : ∑ i : Fin n, lam i = 1) (j : Fin m) :
    0 < mpbMax hn I lam j := by
  have hex : ∃ i : Fin n, 0 < lam i := by
    by_contra hno
    push Not at hno
    have hle : ∑ i : Fin n, lam i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hno i
    linarith
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (div_pos hi (I.disutility_pos i j)) (le_mpbMax hn I lam i j)

private theorem continuous_mpbMax {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m) (j : Fin m) :
    Continuous fun lam : Fin n → ℝ ↦ mpbMax hn I lam j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact continuous_finset_max' Finset.univ Finset.univ_nonempty
    (fun i (lam : Fin n → ℝ) ↦ lam i / I.disutility i j)
    fun i _ ↦ (continuous_apply i : Continuous fun lam : Fin n → ℝ ↦ lam i).div_const _

private noncomputable def priceOf {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m)
    (lam : Fin n → ℝ) (j : Fin m) : ℝ :=
  (mpbMax hn I lam j)⁻¹

private def mpbEdge {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m)
    (lam : Fin n → ℝ) (i : Fin n) (j : Fin m) : Prop :=
  lam i / I.disutility i j = mpbMax hn I lam j

private theorem isMPB_of_mpbEdge {n m : ℕ} (hn : 0 < n) (I : ChoreInstance n m)
    {lam : Fin n → ℝ} (hsum : ∑ i : Fin n, lam i = 1) {X : BundleAllocation n m}
    (hE : ∀ i j, j ∈ X.bundle i → mpbEdge hn I lam i j) :
    I.IsMPB X (priceOf hn I lam) := by
  rw [I.isMPB_iff]
  have hp : ∀ j : Fin m, 0 < priceOf hn I lam j := fun j ↦
    inv_pos.2 (mpbMax_pos hn I hsum j)
  refine ⟨hp, fun i j hj k ↦ ?_⟩
  have h1 : lam i / I.disutility i j = (priceOf hn I lam j)⁻¹ := by
    rw [priceOf, inv_inv]; exact hE i j hj
  have h2 : lam i / I.disutility i k ≤ (priceOf hn I lam k)⁻¹ := by
    rw [priceOf, inv_inv]; exact le_mpbMax hn I lam i k
  have hd_j := I.disutility_pos i j
  have hd_k := I.disutility_pos i k
  have hp_j := hp j
  have hp_k := hp k
  have hlam_pos : 0 < lam i := by
    have : 0 < lam i / I.disutility i j := by rw [h1]; exact inv_pos.2 hp_j
    exact (div_pos_iff_of_pos_right hd_j).1 this
  have h1' : lam i * priceOf hn I lam j = I.disutility i j := by
    have := congrArg (fun z ↦ z * (I.disutility i j * priceOf hn I lam j)) h1
    field_simp at this
    linarith
  have h2' : lam i * priceOf hn I lam k ≤ I.disutility i k := by
    have := mul_le_mul_of_nonneg_right h2 (mul_pos hd_k hp_k).le
    field_simp at this
    linarith
  rw [div_le_div_iff₀ hp_j hp_k]
  nlinarith

private theorem not_hasAltCycle_mpbEdge {n m : ℕ} (hn : 0 < n) {I : ChoreInstance n m}
    (hnd : I.IsNonDegenerate) {lam : Fin n → ℝ} (hsum : ∑ i : Fin n, lam i = 1) :
    ¬ HasAltCycle (mpbEdge hn I lam) := by
  rintro ⟨k, hk, a, b, ha, hb, hedge⟩
  have hp : ∀ j : Fin m, 0 < priceOf hn I lam j := fun j ↦
    inv_pos.2 (mpbMax_pos hn I hsum j)
  have hmul : ∀ i j, mpbEdge hn I lam i j →
      I.disutility i j = lam i * priceOf hn I lam j := by
    intro i j hij
    have h1 : lam i / I.disutility i j = (priceOf hn I lam j)⁻¹ := by
      rw [priceOf, inv_inv]; exact hij
    have hdj := (I.disutility_pos i j).ne'
    have hpj := (hp j).ne'
    have := congrArg (fun z ↦ z * (I.disutility i j * priceOf hn I lam j)) h1
    field_simp at this
    linarith
  have hL : ∏ r : Fin k, I.disutility (a r) (b r) =
      (∏ r : Fin k, lam (a r)) * (∏ r : Fin k, priceOf hn I lam (b r)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ hmul _ _ (hedge r).1
  have hR : ∏ r : Fin k, I.disutility (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (b r) =
      (∏ r : Fin k, lam (a ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) *
        (∏ r : Fin k, priceOf hn I lam (b r)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ hmul _ _ (hedge r).2
  -- Cyclic shift on `Fin k` is a bijection, so the `lam` products coincide
  let shift : Fin k ≃ Fin k :=
    { toFun := fun r ↦ ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun r ↦ ⟨(r.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun r ↦ Fin.ext <| by
        dsimp only
        have hlt := r.isLt
        by_cases h : r.val + 1 < k
        · rw [Nat.mod_eq_of_lt h, show r.val + 1 + k - 1 = r.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have : r.val + 1 = k := by omega
          rw [this, Nat.mod_self, show 0 + k - 1 = r.val by omega, Nat.mod_eq_of_lt hlt]
      right_inv := fun r ↦ Fin.ext <| by
        dsimp only
        have hlt := r.isLt
        by_cases h : r.val = 0
        · rw [h, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k),
            show k - 1 + 1 = k by omega, Nat.mod_self]
        · rw [show r.val + k - 1 = (r.val - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : r.val - 1 < k), show r.val - 1 + 1 = r.val by omega,
            Nat.mod_eq_of_lt hlt] }
  have hshift_prod :
      ∏ r : Fin k, lam (a (shift r)) = ∏ r : Fin k, lam (a r) :=
    Equiv.prod_comp shift (fun r ↦ lam (a r))
  exact hnd k hk a b ha hb (by rw [hL, hR]; exact congrArg (· * _) hshift_prod.symm)

/-- Forest pEF1 rounding: for a non-degenerate instance (`0 < n`), there exists a complete
integral allocation `X` and strictly positive prices `p` satisfying `IsMPB` and `IsPEF1`. -/
private theorem exists_mpb_pef1_of_nonDegenerate {n m : ℕ} (hn : 0 < n)
    {I : ChoreInstance n m} (hnd : I.IsNonDegenerate) :
    ∃ (X : BundleAllocation n m) (p : Fin m → ℝ),
      X.IsComplete ∧ I.IsMPB X p ∧ IsPEF1 p X := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Δ : Set (Fin n → ℝ) := {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1}
  have hΔ_closed : IsClosed Δ := by
    have hEq : Δ = (⋂ i : Fin n, {lam : Fin n → ℝ | 0 ≤ lam i}) ∩
        {lam : Fin n → ℝ | ∑ i : Fin n, lam i = 1} := by
      ext lam; simp [Δ]
    rw [hEq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const)
  have hprice_contOn : ContinuousOn (priceOf hn I) Δ := by
    refine continuousOn_pi.2 fun j ↦ ContinuousOn.inv₀ (continuous_mpbMax hn I j).continuousOn ?_
    intro lam hlam
    exact (mpbMax_pos hn I hlam.2 j).ne'
  -- KKM closed sets `F i` parameterized via finite union over `a : Fin m → Fin n`
  let F : Fin n → Set (Fin n → ℝ) := fun i ↦
    ⋃ a : Fin m → Fin n,
      Δ ∩ (⋂ j : Fin m, {lam | mpbEdge hn I lam (a j) j}) ∩
        ⋂ h : Fin n, {lam |
          priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤
            priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)}
  have hF_closed : ∀ i : Fin n, IsClosed (F i) := by
    intro i
    refine isClosed_iUnion_of_finite fun a ↦ ?_
    have hE_closed : IsClosed (⋂ j : Fin m, {lam | mpbEdge hn I lam (a j) j}) :=
      isClosed_iInter fun j ↦
        isClosed_eq
          ((continuous_apply (a j) : Continuous fun lam : Fin n → ℝ ↦ lam (a j)).div_const
            (I.disutility (a j) j))
          (continuous_mpbMax hn I j)
    have hP_closed : IsClosed (Δ ∩ ⋂ h : Fin n, {lam |
        priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤
          priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)}) := by
      have heq : (Δ ∩ ⋂ h : Fin n, {lam |
          priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤
            priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)}) =
          ⋂ h : Fin n, Δ ∩ {lam |
            priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤
              priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)} := by
        ext lam
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨h1, h2 k⟩, fun h ↦ ⟨(h ⟨0, hn⟩).1, fun k ↦ (h k).2⟩⟩
      rw [heq]
      refine isClosed_iInter fun h ↦ ?_
      have hch : ContinuousOn (fun lam ↦
          priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h)) Δ :=
        (continuous_priceExclMax _).comp_continuousOn hprice_contOn
      have hci : ContinuousOn (fun lam ↦
          priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)) Δ :=
        (continuous_priceExclMax _).comp_continuousOn hprice_contOn
      have hcl_sub : IsClosed {x : Δ |
          priceExclMax (priceOf hn I x.1) ((ofAssignment a).bundle h) ≤
            priceExclMax (priceOf hn I x.1) ((ofAssignment a).bundle i)} :=
        isClosed_le hch.domRestrict hci.domRestrict
      have himg : Δ ∩ {lam |
          priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤
            priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)} =
          Subtype.val '' {x : Δ |
            priceExclMax (priceOf hn I x.1) ((ofAssignment a).bundle h) ≤
              priceExclMax (priceOf hn I x.1) ((ofAssignment a).bundle i)} := by
        ext lam; simp [and_comm]
      rw [himg]
      exact hΔ_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 hcl_sub
    have hrearr :
        Δ ∩ (⋂ j : Fin m, {lam | mpbEdge hn I lam (a j) j}) ∩
          (⋂ h : Fin n, {lam |
            priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤
              priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)}) =
        (Δ ∩ ⋂ h : Fin n, {lam |
            priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤
              priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)}) ∩
          (⋂ j : Fin m, {lam | mpbEdge hn I lam (a j) j}) := by
      ext lam; simp only [Set.mem_inter_iff]; tauto
    rw [hrearr]
    exact hP_closed.inter hE_closed
  -- KKM covering property on every face `T`
  have hF_cover : ∀ T : Finset (Fin n), T.Nonempty → ∀ lam : Fin n → ℝ,
      (∀ i, 0 ≤ lam i) → ∑ i, lam i = 1 → (∀ i ∉ T, lam i = 0) → ∃ i ∈ T, lam ∈ F i := by
    intro T hT lam hnonneg hsum hsupp
    let a : Fin m → Fin n := fun j ↦ (exists_eq_mpbMax hn I lam j).choose
    have ha_edge : ∀ j : Fin m, mpbEdge hn I lam (a j) j := fun j ↦
      (exists_eq_mpbMax hn I lam j).choose_spec
    have ha_memT : ∀ j : Fin m, a j ∈ T := by
      intro j
      by_contra hnot
      have h0 : lam (a j) = 0 := hsupp (a j) hnot
      have hpos : 0 < mpbMax hn I lam j := mpbMax_pos hn I hsum j
      have hEq : lam (a j) / I.disutility (a j) j = mpbMax hn I lam j := ha_edge j
      rw [h0, zero_div] at hEq
      linarith
    obtain ⟨i₀, hi₀T, hi₀max⟩ := Finset.exists_max_image T
      (fun i ↦ priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle i)) hT
    refine ⟨i₀, hi₀T, Set.mem_iUnion.2 ⟨a, ⟨⟨⟨hnonneg, hsum⟩, Set.mem_iInter.2 ha_edge⟩,
      Set.mem_iInter.2 fun h ↦ ?_⟩⟩⟩
    by_cases hhT : h ∈ T
    · exact hi₀max h hhT
    · have hemp : (ofAssignment a).bundle h = ∅ := by
        ext j
        simp only [mem_ofAssignment, Finset.notMem_empty, iff_false]
        intro hEq
        exact hhT (hEq ▸ ha_memT j)
      change priceExclMax (priceOf hn I lam) ((ofAssignment a).bundle h) ≤ _
      rw [hemp, priceExclMax_empty]
      exact priceExclMax_nonneg (fun j ↦ (inv_pos.2 (mpbMax_pos hn I hsum j)).le) _
  -- Apply KKM lemma!
  obtain ⟨lam, ⟨_, hsum⟩, hlamF⟩ :=
    Cslib.Brouwer.exists_mem_iInter_of_kkmCover F hF_closed hF_cover
  let p : Fin m → ℝ := priceOf hn I lam
  have hp_pos : ∀ j : Fin m, 0 < p j := fun j ↦ inv_pos.2 (mpbMax_pos hn I hsum j)
  have hp_nonneg : ∀ j : Fin m, 0 ≤ p j := fun j ↦ (hp_pos j).le
  let E : Fin n → Fin m → Prop := mpbEdge hn I lam
  have hE_cov : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ∃ i ∈ (Finset.univ : Finset (Fin n)), E i j := fun j _ ↦ by
    obtain ⟨i, hi⟩ := exists_eq_mpbMax hn I lam j
    exact ⟨i, Finset.mem_univ i, hi⟩
  -- Non-degeneracy implies `E` is acyclic, so obtain `(par, pchore)`
  have hacyc : ¬ HasAltCycle E := not_hasAltCycle_mpbEdge hn hnd hsum
  obtain ⟨par, pchore, hpar_spec, hpch_spec⟩ :=
    exists_parent_orientation hn E hacyc Finset.univ Finset.univ hE_cov
  have hpar_edge : ∀ j : Fin m, E (par j) j := fun j ↦ (hpar_spec j (Finset.mem_univ j)).2
  -- Minimax `p_{-1}` threshold `τ` across all valid assignments on `E`
  let allE : Finset (Fin m → Fin n) := Finset.univ.filter fun a : Fin m → Fin n ↦ ∀ j, E (a j) j
  have hallE_ne : allE.Nonempty := ⟨par, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpar_edge⟩⟩
  let maxExcl : (Fin m → Fin n) → ℝ := fun a ↦
    (Finset.univ.image fun h : Fin n ↦ priceExclMax p ((ofAssignment a).bundle h)).max'
      (Finset.univ_nonempty.image _)
  obtain ⟨a0, ha0_mem, ha0_min⟩ := Finset.exists_min_image allE maxExcl hallE_ne
  let τ : ℝ := maxExcl a0
  -- Key KKM consequence: `τ ≤ priceExclMax p (N_E(i))` for EVERY agent `i`
  have htau_le_neigh : ∀ i : Fin n, τ ≤ priceExclMax p (Finset.univ.filter fun j ↦ E i j) := by
    intro i
    obtain ⟨ai, ⟨_, hEai⟩, hmax_ai⟩ := Set.mem_iUnion.1 (hlamF i)
    have hai_allE : ai ∈ allE :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ Set.mem_iInter.1 hEai j⟩
    have h1 : τ ≤ maxExcl ai := ha0_min ai hai_allE
    have h2 : maxExcl ai ≤ priceExclMax p ((ofAssignment ai).bundle i) := by
      refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.1 hy
      exact Set.mem_iInter.1 hmax_ai h
    have hsub : (ofAssignment ai).bundle i ⊆ Finset.univ.filter fun j ↦ E i j := by
      intro j hj
      have heq : ai j = i := mem_ofAssignment.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, heq ▸ Set.mem_iInter.1 hEai j⟩
    exact h1.trans (h2.trans (priceExclMax_mono hp_nonneg hsub))
  -- Maximize `Ψ(a) = |{j | a j = par j}|` over valid assignments with `∀ h, p_{-1}(B_h) ≤ τ`
  let good : Finset (Fin m → Fin n) :=
    allE.filter fun a ↦ ∀ h : Fin n, priceExclMax p ((ofAssignment a).bundle h) ≤ τ
  have hgood_ne : good.Nonempty := by
    refine ⟨a0, Finset.mem_filter.2 ⟨ha0_mem, fun h ↦ ?_⟩⟩
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem
        (fun k : Fin n ↦ priceExclMax p ((ofAssignment a0).bundle k)) (Finset.mem_univ h))
  let Ψ : (Fin m → Fin n) → ℕ := fun a ↦ (Finset.univ.filter fun j : Fin m ↦ a j = par j).card
  obtain ⟨aStar, haStar_mem, haStar_max⟩ := Finset.exists_max_image good Ψ hgood_ne
  have haStar_E : ∀ j : Fin m, E (aStar j) j :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 haStar_mem).1).2
  have haStar_le : ∀ h : Fin n, priceExclMax p ((ofAssignment aStar).bundle h) ≤ τ :=
    (Finset.mem_filter.1 haStar_mem).2
  -- Prove `τ ≤ priceSum p ((ofAssignment aStar).bundle u)` for every agent `u`
  have htau_le_sum : ∀ u : Fin n, τ ≤ priceSum p ((ofAssignment aStar).bundle u) := by
    intro u
    by_contra hlt
    push Not at hlt
    let Nu : Finset (Fin m) := Finset.univ.filter fun j ↦ E u j
    let Cu : Finset (Fin m) := Finset.univ.filter fun j ↦ E u j ∧ par j = u
    have htau_le_Cu : τ ≤ priceSum p Cu := by
      have h1 := htau_le_neigh u
      cases hpch : pchore u with
      | none =>
        have hEq : Nu = Cu := by
          ext j
          simp only [Nu, Cu, Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
          intro hEuj
          rcases hpch_spec u (Finset.mem_univ u) j (Finset.mem_univ j) hEuj with hpar | hopt
          · exact hpar
          · rw [hpch] at hopt; exact absurd hopt (by simp)
        rw [← hEq]
        exact h1.trans (priceExclMax_le_priceSum hp_nonneg Nu)
      | some j₀ =>
        by_cases hj₀Nu : j₀ ∈ Nu
        · have hsub : Nu \ {j₀} ⊆ Cu := by
            intro j hj
            obtain ⟨hjNu, hjne⟩ := Finset.mem_sdiff.1 hj
            have hEuj : E u j := (Finset.mem_filter.1 hjNu).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ j, hEuj, ?_⟩
            rcases hpch_spec u (Finset.mem_univ u) j (Finset.mem_univ j) hEuj with hpar | hopt
            · exact hpar
            · rw [hpch] at hopt
              exact absurd (Option.some.inj hopt).symm (Finset.notMem_singleton.1 hjne)
          exact h1.trans ((priceExclMax_le_sdiff_singleton p hj₀Nu).trans
            (priceSum_mono hp_nonneg hsub))
        · have hEq : Nu = Cu := by
            ext j
            simp only [Nu, Cu, Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
            intro hEuj
            rcases hpch_spec u (Finset.mem_univ u) j (Finset.mem_univ j) hEuj with hpar | hopt
            · exact hpar
            · rw [hpch] at hopt
              have : j = j₀ := (Option.some.inj hopt).symm
              exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, this ▸ hEuj⟩) hj₀Nu
          rw [← hEq]
          exact h1.trans (priceExclMax_le_priceSum hp_nonneg Nu)
    -- Therefore some `j ∈ Cu` is NOT in `(ofAssignment aStar).bundle u`
    have hex_j : ∃ j ∈ Cu, j ∉ (ofAssignment aStar).bundle u := by
      by_contra hsub
      push Not at hsub
      have hle : priceSum p Cu ≤ priceSum p ((ofAssignment aStar).bundle u) :=
        priceSum_mono hp_nonneg hsub
      linarith
    obtain ⟨j, hjCu, hjNot⟩ := hex_j
    obtain ⟨hEuj, hpar_j⟩ := (Finset.mem_filter.1 hjCu).2
    have haj_ne_u : aStar j ≠ u := fun hEq ↦ hjNot (mem_ofAssignment.2 hEq)
    -- Reassign `j` to `u = par j`
    let a' : Fin m → Fin n := Function.update aStar j u
    have ha'_good : a' ∈ good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c ↦ ?_⟩, fun h ↦ ?_⟩
      · by_cases hcj : c = j
        · subst hcj; simp [a', hEuj]
        · simp [a', hcj, haStar_E c]
      · by_cases hhu : h = u
        · rw [hhu]
          have hb_eq : (ofAssignment a').bundle u = insert j ((ofAssignment aStar).bundle u) := by
            ext c
            simp only [mem_ofAssignment, Finset.mem_insert, a', Function.update_apply]
            by_cases hcj : c = j
            · subst hcj; simp
            · simp [hcj]
          have hj_in : j ∈ (ofAssignment a').bundle u := hb_eq ▸ Finset.mem_insert_self _ _
          have hsdiff : (ofAssignment a').bundle u \ {j} = (ofAssignment aStar).bundle u := by
            rw [hb_eq, Finset.insert_eq,
              Finset.union_sdiff_cancel_left (Finset.disjoint_singleton_left.2 hjNot)]
          calc
            priceExclMax p ((ofAssignment a').bundle u)
                ≤ priceSum p ((ofAssignment a').bundle u \ {j}) :=
                  priceExclMax_le_sdiff_singleton p hj_in
            _ = priceSum p ((ofAssignment aStar).bundle u) := by rw [hsdiff]
            _ ≤ τ := hlt.le
        · have hsub : (ofAssignment a').bundle h ⊆ (ofAssignment aStar).bundle h := by
            intro c hc
            rw [mem_ofAssignment] at hc ⊢
            by_cases hcj : c = j
            · subst hcj
              simp only [a', Function.update_self] at hc
              exact absurd hc.symm hhu
            · simpa [a', hcj] using hc
          exact (priceExclMax_mono hp_nonneg hsub).trans (haStar_le h)
    -- Show `Ψ aStar < Ψ a'`, contradicting maximality
    have hfilt_eq : (Finset.univ.filter fun c : Fin m ↦ a' c = par c) =
        insert j (Finset.univ.filter fun c : Fin m ↦ aStar c = par c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, a',
        Function.update_apply]
      by_cases hcj : c = j
      · subst hcj; simp [hpar_j]
      · simp [hcj]
    have hj_not_filt : j ∉ Finset.univ.filter fun c : Fin m ↦ aStar c = par c := by
      simp [hpar_j, haj_ne_u]
    have hΨ_gt : Ψ aStar < Ψ a' := by
      dsimp only [Ψ]
      rw [hfilt_eq, Finset.card_insert_of_notMem hj_not_filt]
      omega
    have hΨ_le := haStar_max a' ha'_good
    omega
  -- Conclude completeness, MPB, and pEF1 for `(ofAssignment aStar, p)`!
  refine ⟨ofAssignment aStar, p, isComplete_ofAssignment aStar, ?_, ?_⟩
  · refine isMPB_of_mpbEdge hn I hsum fun i j hj ↦ ?_
    rw [← mem_ofAssignment.1 hj]
    exact haStar_E j
  · rw [isPEF1_iff_priceExclMax hp_nonneg]
    exact fun i h ↦ (haStar_le i).trans (htau_le_sum h)

/-! ### Part 4: Compactness limit for arbitrary chore instances -/

/-- **Existence of an integral MPB + pEF1 allocation for chores** (Mahara 2025, cited in
`main.tex:472`): for every chore instance with `n ≥ 1` agents, there exist a complete integral
allocation `X` and strictly positive chore prices `p` satisfying `IsMPB X p` and `IsPEF1 p X`. -/
theorem ChoreInstance.exists_mpb_pef1 {n m : ℕ} (I : ChoreInstance n m) (hn : 0 < n) :
    ∃ (X : BundleAllocation n m) (p : Fin m → ℝ),
      X.IsComplete ∧ I.IsMPB X p ∧ IsPEF1 p X := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨BundleAllocation.empty, Fin.elim0, fun j ↦ Fin.elim0 j, ?_, ?_⟩
    · exact (I.isMPB_iff).2 ⟨fun j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
    · rw [isPEF1_iff_priceExclMax (fun j ↦ Fin.elim0 j)]
      intro i h
      simp [BundleAllocation.empty_bundle]
  · -- Perturb `I` to non-degenerate `I_k` within `1 / (k + 1)` and get MPB + pEF1 `(X_k, p_k)`
    have hseq : ∀ k : ℕ, ∃ (I' : ChoreInstance n m) (a : Fin m → Fin n) (q : Fin m → ℝ),
        (∀ i j, |I'.disutility i j - I.disutility i j| < 1 / (k + 1 : ℝ)) ∧
        (∀ j, 0 < q j) ∧ ∑ j, q j = 1 ∧
        I'.IsMPB (ofAssignment a) q ∧ IsPEF1 q (ofAssignment a) := by
      intro k
      have heps : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      obtain ⟨I', hnd, hclose⟩ := exists_nonDegenerate_close I heps
      obtain ⟨X, p, hXcomp, hXmpb, hXpef1⟩ := exists_mpb_pef1_of_nonDegenerate hn hnd
      have hp_pos : ∀ j, 0 < p j := ((I'.isMPB_iff).1 hXmpb).1
      let S : ℝ := ∑ j : Fin m, p j
      have hS_pos : 0 < S :=
        Finset.sum_pos (fun j _ ↦ hp_pos j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      let q : Fin m → ℝ := fun j ↦ p j / S
      have hq_pos : ∀ j, 0 < q j := fun j ↦ div_pos (hp_pos j) hS_pos
      have hq_sum : ∑ j : Fin m, q j = 1 := by
        dsimp only [q]
        rw [← Finset.sum_div, div_self hS_pos.ne']
      -- Represent complete `X` as `ofAssignment a`
      let a : Fin m → Fin n := fun j ↦ (hXcomp j).choose
      have hX_eq : X = ofAssignment a := by
        ext i j
        rw [mem_ofAssignment]
        constructor
        · intro hj
          exact X.eq_of_mem_bundle (hXcomp j).choose_spec hj
        · intro hEq
          rw [← hEq]; exact (hXcomp j).choose_spec
      rw [hX_eq] at hXmpb hXpef1
      refine ⟨I', a, q, hclose, hq_pos, hq_sum, ?_, ?_⟩
      · rw [I'.isMPB_iff]
        refine ⟨hq_pos, fun i j hj c ↦ ?_⟩
        have h1 := ((I'.isMPB_iff).1 hXmpb).2 i j hj c
        dsimp only [q]
        rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm _ S, mul_comm _ S]
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 hS_pos.le
      · rw [isPEF1_iff_priceExclMax (fun j ↦ (hq_pos j).le)]
        intro i h
        have hpef := (isPEF1_iff_priceExclMax (fun j ↦ (hp_pos j).le)).1 hXpef1 i h
        -- Scaling prices by `1 / S > 0` scales both `priceSum` and `priceExclMax`
        have hsum_scale : ∀ T : Finset (Fin m), priceSum q T = priceSum p T / S := fun T ↦ by
          rw [priceSum_eq_sum, priceSum_eq_sum, ← Finset.sum_div]
        rcases ((ofAssignment a).bundle i).eq_empty_or_nonempty with hEmp | hNe
        · rw [hEmp, priceExclMax_empty]
          exact priceSum_nonneg (fun j ↦ (hq_pos j).le) _
        · obtain ⟨j, hj, hjEq⟩ := exists_eq_priceExclMax p hNe
          calc
            priceExclMax q ((ofAssignment a).bundle i)
                ≤ priceSum q ((ofAssignment a).bundle i \ {j}) :=
                  priceExclMax_le_sdiff_singleton q hj
            _ = priceSum p ((ofAssignment a).bundle i \ {j}) / S := hsum_scale _
            _ = priceExclMax p ((ofAssignment a).bundle i) / S := by rw [hjEq]
            _ ≤ priceSum p ((ofAssignment a).bundle h) / S :=
                  div_le_div_of_nonneg_right hpef hS_pos.le
            _ = priceSum q ((ofAssignment a).bundle h) := (hsum_scale _).symm
    choose Ik ak qk hclose hq_pos hq_sum hmpb hpef1 using hseq
    -- Pigeonhole on the finite set `Fin m → Fin n` to fix a constant assignment `aStar`
    obtain ⟨aStar, hinf_coe⟩ := Finite.exists_infinite_fiber ak
    have hinf : {k : ℕ | ak k = aStar}.Infinite := Set.infinite_coe_iff.1 hinf_coe
    let φ₁ : ℕ → ℕ := Nat.nth (fun k ↦ ak k = aStar)
    have hφ₁_mono : StrictMono φ₁ := Nat.nth_strictMono hinf
    have hφ₁_eq : ∀ r : ℕ, ak (φ₁ r) = aStar := fun r ↦ Nat.nth_mem_of_infinite hinf r
    -- Compactness of the unit simplex `Δm ⊆ (Fin m → ℝ)`
    let Δm : Set (Fin m → ℝ) := {q | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1}
    have hΔm_compact : IsCompact Δm := by
      have hsub : Δm ⊆ Set.Icc (0 : Fin m → ℝ) 1 := by
        intro q ⟨hnn, hs⟩
        refine ⟨hnn, fun j ↦ ?_⟩
        calc q j ≤ ∑ c : Fin m, q c := Finset.single_le_sum (fun c _ ↦ hnn c) (Finset.mem_univ j)
          _ = 1 := hs
      have hcl : IsClosed Δm := by
        have hEq : Δm = (⋂ j : Fin m, {q : Fin m → ℝ | 0 ≤ q j}) ∩
            {q : Fin m → ℝ | ∑ j : Fin m, q j = 1} := by
          ext q; simp [Δm]
        rw [hEq]
        exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
            continuous_const)
      exact isCompact_Icc.of_isClosed_subset hcl hsub
    have hq_mem : ∀ r : ℕ, qk (φ₁ r) ∈ Δm := fun r ↦ ⟨fun j ↦ (hq_pos _ j).le, hq_sum _⟩
    obtain ⟨qStar, hqStar_mem, ψ, hψ_mono, hq_tendsto⟩ := hΔm_compact.tendsto_subseq hq_mem
    let φ : ℕ → ℕ := φ₁ ∘ ψ
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
    have hφ_eq : ∀ r : ℕ, ak (φ r) = aStar := fun r ↦ hφ₁_eq (ψ r)
    -- Disutilities along `φ r` converge to `I.disutility`
    have hd_tendsto : ∀ i j,
        Tendsto (fun r ↦ (Ik (φ r)).disutility i j) atTop (𝓝 (I.disutility i j)) := by
      intro i j
      rw [Metric.tendsto_atTop]
      intro eps heps
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
      refine ⟨N, fun r hr ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := hclose (φ r) i j
      have h2 : N ≤ φ r := hr.trans (hφ_mono.id_le r)
      have h3 : 1 / ((φ r : ℝ) + 1) < eps := by
        have hpos : (0 : ℝ) < (φ r : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have hNle : (N : ℝ) ≤ (φ r : ℝ) := Nat.cast_le.2 h2
        have hlt : 1 / eps < (φ r : ℝ) + 1 := by linarith
        have := (div_lt_iff₀ heps).1 hlt
        linarith
      exact h1.trans h3
    have hq_coord : ∀ j : Fin m, Tendsto (fun r ↦ qk (φ r) j) atTop (𝓝 (qStar j)) := fun j ↦
      (continuous_apply j).continuousAt.tendsto.comp hq_tendsto
    -- Cross-multiplied MPB limit: `d_{ij} * q*_c ≤ d_{ic} * q*_j`
    have hmpb_cross : ∀ (i : Fin n), ∀ j ∈ (ofAssignment aStar).bundle i, ∀ c : Fin m,
        I.disutility i j * qStar c ≤ I.disutility i c * qStar j := by
      intro i j hj c
      refine le_of_tendsto_of_tendsto ((hd_tendsto i j).mul (hq_coord c))
        ((hd_tendsto i c).mul (hq_coord j)) (Eventually.of_forall fun r ↦ ?_)
      have hjr : j ∈ (ofAssignment (ak (φ r))).bundle i := by rw [hφ_eq r]; exact hj
      have h1 := ((Ik (φ r)).isMPB_iff.1 (hmpb (φ r))).2 i j hjr c
      exact (div_le_div_iff₀ (hq_pos (φ r) j) (hq_pos (φ r) c)).1 h1
    -- All limit prices are strictly positive!
    have hqStar_pos : ∀ j : Fin m, 0 < qStar j := by
      have hex : ∃ j₀ : Fin m, 0 < qStar j₀ := by
        by_contra hno
        push Not at hno
        have hle : ∑ j : Fin m, qStar j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hno j
        linarith [hqStar_mem.2]
      obtain ⟨j₀, hj₀⟩ := hex
      intro j
      have hcross := hmpb_cross (aStar j) j (mem_ofAssignment.2 rfl) j₀
      have hposL : 0 < I.disutility (aStar j) j * qStar j₀ :=
        mul_pos (I.disutility_pos _ _) hj₀
      have hposR : 0 < I.disutility (aStar j) j₀ * qStar j := lt_of_lt_of_le hposL hcross
      exact (mul_pos_iff_of_pos_left (I.disutility_pos _ _)).1 hposR
    -- Conclude complete, MPB, and pEF1 for `(ofAssignment aStar, qStar)`
    refine ⟨ofAssignment aStar, qStar, isComplete_ofAssignment aStar, ?_, ?_⟩
    · rw [I.isMPB_iff]
      refine ⟨hqStar_pos, fun i j hj c ↦ ?_⟩
      exact (div_le_div_iff₀ (hqStar_pos j) (hqStar_pos c)).2 (hmpb_cross i j hj c)
    · rw [isPEF1_iff_priceExclMax (fun j ↦ (hqStar_pos j).le)]
      intro i h
      refine le_of_tendsto_of_tendsto
        ((continuous_priceExclMax _).continuousAt.tendsto.comp hq_tendsto)
        ((continuous_priceSum _).continuousAt.tendsto.comp hq_tendsto)
        (Eventually.of_forall fun r ↦ ?_)
      have hr := (isPEF1_iff_priceExclMax (fun j ↦ (hq_pos (φ r) j).le)).1 (hpef1 (φ r)) i h
      rw [hφ_eq r] at hr
      exact hr

end Papers.arxiv_2507_19461
