module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haran Mouli, "The Index Problem for
   Subgroup Intersections", arXiv:2511.22750, https://arxiv.org/abs/2511.22750. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22750.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_22750.CosetGraph
import Papers.arxiv_2511_22750.TwoRegularGraph
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Prime-Cycle Index Triples `(n, nl, npl)` for `p + 1 < n < 2p`

This module formalizes Theorem `\label{thm: (n, nl, npl)}` (parts 1 and 2) from Section 3 of
`arXiv:2511.22750`, proving that for a prime `p` and integer `n` with `p + 1 < n < 2 * p`:

1. `(n, n, n * p)` is not index-realizable;
2. for every positive integer `l`, `(n, n * l, n * p * l)` is index-realizable if and only if
   `n.choose p ∣ n * l`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_22750.not_indexRealizable_mul_prime_of_lt_two_mul`: part (1),
  non-realizability of `(n, n, n * p)`.
- `Papers.arxiv_2511_22750.indexRealizable_mul_prime_mul_iff`: part (2), characterization
  `IndexRealizable n (n * l) (n * p * l) ↔ n.choose p ∣ n * l`.

## Source correspondence

- `main.tex` (`arXiv:2511.22750`, Section 3):
  - `\label{thm: (n, nl, npl)}` (1): `not_indexRealizable_mul_prime_of_lt_two_mul`.
  - `\label{thm: (n, nl, npl)}` (2): `indexRealizable_mul_prime_mul_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22750

open Subgroup
open scoped Pointwise

section CycleHelpers

private theorem ncard_adj_inl_eq {η κ : Type*} [Finite η] [Finite κ]
    (Γ : SimpleGraph (η ⊕ κ))
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (k : κ) :
    ({h : η | Γ.Adj (Sum.inl h) (Sum.inr k)} : Set η).ncard =
      (Γ.neighborSet (Sum.inr k)).ncard := by
  classical
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  let s : Finset η := Finset.univ.filter (fun h ↦ Γ.Adj (Sum.inl h) (Sum.inr k))
  have hs : (s : Set η) = {h : η | Γ.Adj (Sum.inl h) (Sum.inr k)} := by ext h; simp [s]
  rw [← hs, Set.ncard_coe_finset, SimpleGraph.ncard_neighborSet,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun h _ ↦ Sum.inl h) ?_ ?_ ?_
  · intro h hh
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hh).2.symm
  · exact fun _ _ _ _ hab ↦ Sum.inl.inj hab
  · rintro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rcases v with h | k'
    · exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩, rfl⟩
    · exact False.elim (Set.disjoint_right.mp hbip.disjoint
        ⟨k', rfl⟩ (hbip.mem_of_mem_adj' ⟨k, rfl⟩ hv.symm))

private theorem ncard_adj_inr_eq {η κ : Type*} [Finite η] [Finite κ]
    (Γ : SimpleGraph (η ⊕ κ))
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (h : η) :
    ({k : κ | Γ.Adj (Sum.inl h) (Sum.inr k)} : Set κ).ncard =
      (Γ.neighborSet (Sum.inl h)).ncard := by
  classical
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  let s : Finset κ := Finset.univ.filter (fun k ↦ Γ.Adj (Sum.inl h) (Sum.inr k))
  have hs : (s : Set κ) = {k : κ | Γ.Adj (Sum.inl h) (Sum.inr k)} := by ext k; simp [s]
  rw [← hs, Set.ncard_coe_finset, SimpleGraph.ncard_neighborSet,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun k _ ↦ Sum.inr k) ?_ ?_ ?_
  · intro k hk
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hk).2
  · exact fun _ _ _ _ hab ↦ Sum.inr.inj hab
  · rintro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rcases v with h' | k
    · exact False.elim (Set.disjoint_left.mp hbip.disjoint
        ⟨h', rfl⟩ (hbip.mem_of_mem_adj ⟨h, rfl⟩ hv))
    · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

private theorem isCycle_of_pow_prime_eq_one {α : Type*} [Finite α]
    {p r : ℕ} (hp : p.Prime) (hcard : Nat.card α < 2 * p)
    {f : Equiv.Perm α} (hf_ne : f ≠ 1) (hf_pow : f ^ (p ^ r) = 1) :
    f.IsCycle ∧ Nat.card {x : α | f x ≠ x} = p := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hper_dvd : ∀ x : α, Function.minimalPeriod f x ∣ p ^ r := fun x ↦ by
    refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, hf_pow,
      Equiv.Perm.one_apply]
  have horb_ge : ∀ x : α, f x ≠ x → p ≤ ({y : α | f.SameCycle x y}).ncard := by
    intro x hx
    rw [Equiv.Perm.ncard_setOf_sameCycle]
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (hper_dvd x)
    have hj_ne_one : Function.minimalPeriod f x ≠ 1 := fun h1 ↦
      hx (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    have hj_pos : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [pow_zero] at hj; exact absurd hj hj_ne_one
      · exact hpos
    rw [hj]
    nth_rw 1 [← pow_one p]
    exact Nat.pow_le_pow_right hp.pos hj_pos
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : α, f x₀ ≠ x₀ := by
    by_contra h
    push Not at h
    exact hf_ne (Equiv.ext h)
  have hsame : ∀ {y : α}, f.SameCycle x₀ y ↔ f y ≠ y := by
    intro y
    refine ⟨fun hs ↦ (hs.apply_eq_self_iff).not.mp hx₀, fun hy ↦ ?_⟩
    by_contra hnot
    let O₀ : Set α := {z : α | f.SameCycle x₀ z}
    let O₁ : Set α := {z : α | f.SameCycle y z}
    have hdisj : Disjoint O₀ O₁ :=
      Set.disjoint_left.mpr fun _ hz₀ hz₁ ↦ hnot (hz₀.trans hz₁.symm)
    have hsub_union : (O₀ ∪ O₁).ncard ≤ Nat.card α := by
      rw [← Set.ncard_univ α]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hsub_union
    have hle0 : p ≤ O₀.ncard := horb_ge x₀ hx₀
    have hle1 : p ≤ O₁.ncard := horb_ge y hy
    omega
  have hcyc : f.IsCycle := (Equiv.Perm.isCycle_iff_sameCycle hx₀).mpr hsame
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hf_pow)
  have hsupp_ord : f.support.card = orderOf f := hcyc.orderOf.symm
  have h2_le : 2 ≤ f.support.card := hcyc.two_le_card_support
  have hsupp_le : f.support.card ≤ Nat.card α := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ f.support
  have hj1 : j = 1 := by
    by_contra hne
    rcases Nat.lt_trichotomy j 1 with hlt | heq | hgt
    · have hj0 : j = 0 := by omega
      rw [hj0, pow_zero] at hj; omega
    · exact hne heq
    · have hp2 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hgt
      have h2p_le : 2 * p ≤ p ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right p hp.two_le
      omega
  have hcard_supp : f.support.card = p := by rw [hsupp_ord, hj, hj1, pow_one]
  refine ⟨hcyc, ?_⟩
  have hset_eq : {x : α | f x ≠ x} = (f.support : Set α) := by
    ext x; simp [Equiv.Perm.mem_support]
  rw [hset_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard_supp]

private theorem exists_pCycle_stabilizer {η κ : Type*} [Finite η] [Finite κ]
    (Γ : SimpleGraph (η ⊕ κ))
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ v : η ⊕ κ, ¬ Γ.IsIsolated v)
    {n p : ℕ} (hp : p.Prime) (hn2p : n < 2 * p) (hη : Nat.card η = n)
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet)
    {h₀ : η} {k₀ : κ} (hadj₀ : Γ.Adj (Sum.inl h₀) (Sum.inr k₀))
    (hdeg : (Γ.neighborSet (Sum.inr k₀)).ncard = p) :
    ∃ (σ : bipartiteAut Γ) (r : ℕ),
      bipartiteAutRight σ k₀ = k₀ ∧
      σ ^ (p ^ r) = 1 ∧
      (bipartiteAutLeft σ).IsCycle ∧
      (∀ h : η, bipartiteAutLeft σ h ≠ h ↔ Γ.Adj (Sum.inl h) (Sum.inr k₀)) ∧
      Nat.card {h : η | bipartiteAutLeft σ h ≠ h} = p := by
  classical
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Γ ≃g Γ) := Finite.of_injective SimpleGraph.Iso.toHom
    fun _ _ h ↦ RelIso.ext (fun v ↦ congrArg (fun f : Γ →g Γ ↦ f v) h)
  have : Finite (bipartiteAut Γ) := Subtype.finite
  let G := bipartiteAut Γ
  let H : Subgroup G := MulAction.stabilizer G (Sum.inl h₀ : η ⊕ κ)
  let K : Subgroup G := MulAction.stabilizer G (Sum.inr k₀ : η ⊕ κ)
  have hrel : (H ⊓ K).relIndex K = p := by
    rw [bipartiteAut_stabilizer_inf_relIndex_right Γ hbip hiso htrans hadj₀,
      ← SimpleGraph.ncard_neighborSet, hdeg]
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p K))
  have : (P : Subgroup K).FiniteIndex := Subgroup.finiteIndex_of_finite
  have hnot_le : ¬ (P : Subgroup K) ≤ (H ⊓ K).subgroupOf K := by
    intro hle
    have hdvd : ((H ⊓ K).subgroupOf K).index ∣ (P : Subgroup K).index :=
      Subgroup.index_dvd_of_le hle
    rw [← Subgroup.relIndex, hrel] at hdvd
    exact Sylow.not_dvd_index P hdvd
  obtain ⟨⟨σ, hσK⟩, hσP, hσnmem⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  obtain ⟨r, hr⟩ := P.isPGroup.exists_pow_pow_eq_one ⟨⟨σ, hσK⟩, hσP⟩
  have hσpow : σ ^ (p ^ r) = 1 := by
    have hr' := congrArg (fun x : P ↦ (x : G)) hr
    simpa using hr'
  have hσk₀ : bipartiteAutRight σ k₀ = k₀ := by
    have hmem : σ.1 (Sum.inr k₀) = Sum.inr k₀ := hσK
    rw [bipartiteAut_apply_inr] at hmem
    exact Sum.inr.inj hmem
  have hσnh₀ : bipartiteAutLeft σ h₀ ≠ h₀ := by
    intro heq
    apply hσnmem
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    refine ⟨?_, hσK⟩
    change σ.1 (Sum.inl h₀) = Sum.inl h₀
    rw [bipartiteAut_apply_inl, heq]
  let g : Equiv.Perm η := bipartiteAutLeft σ
  have hg_ne : g ≠ 1 := fun h1 ↦ hσnh₀ (by simp [g, h1])
  have hg_pow : g ^ (p ^ r) = 1 := by
    rw [show g = bipartiteAutLeft σ from rfl, ← bipartiteAutLeftHom_apply, ← map_pow,
      hσpow, map_one]
  obtain ⟨hg_cyc, hg_card⟩ := isCycle_of_pow_prime_eq_one hp (hη ▸ hn2p) hg_ne hg_pow
  let N₀ : Finset η := Finset.univ.filter (fun h ↦ Γ.Adj (Sum.inl h) (Sum.inr k₀))
  have hg_pres : ∀ h : η, g h ∈ N₀ ↔ h ∈ N₀ := by
    intro h
    simp only [N₀, Finset.mem_filter, Finset.mem_univ, true_and]
    have hadj := bipartiteAut_adj_inl_inr_iff σ h k₀
    rwa [hσk₀] at hadj
  have hg_pow_mem : ∀ (i : ℕ) {h : η}, h ∈ N₀ → (g ^ i) h ∈ N₀ := by
    intro i
    induction i with
    | zero => intro h hh; simpa using hh
    | succ i ih =>
      intro h hh
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hg_pres _).mpr (ih hh)
  have hg_sub : g.support ⊆ N₀ := by
    intro h hh
    rw [Equiv.Perm.mem_support] at hh
    obtain ⟨i, hi⟩ := (hg_cyc.sameCycle hσnh₀ hh).exists_nat_pow_eq
    rw [← hi]
    exact hg_pow_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩)
  have hN₀_card : N₀.card = p := by
    have hs : (N₀ : Set η) = {h : η | Γ.Adj (Sum.inl h) (Sum.inr k₀)} := by ext h; simp [N₀]
    rw [← Set.ncard_coe_finset, hs, ncard_adj_inl_eq Γ hbip k₀, hdeg]
  have hg_supp_eq : g.support = N₀ := by
    apply Finset.eq_of_subset_of_card_le hg_sub
    have hset : {x : η | g x ≠ x} = (g.support : Set η) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hg_card
    omega
  refine ⟨σ, r, hσk₀, hσpow, hg_cyc, ?_, hg_card⟩
  intro h
  rw [← Equiv.Perm.mem_support, hg_supp_eq]
  simp [N₀]

end CycleHelpers

section PartOne

/-- For any prime `p` and integer `n` satisfying `p + 1 < n < 2 * p`, the triple `(n, n, n * p)`
is not index-realizable. -/
theorem not_indexRealizable_mul_prime_of_lt_two_mul {n p : ℕ}
    (hp : p.Prime) (hpn : p + 1 < n) (hn2p : n < 2 * p) :
    ¬ IndexRealizable n n (n * p) := by
  classical
  intro hreal
  obtain ⟨_, _, _, η, κ, hfinη, hfinκ, Γ, hbip, hiso, hη, hκ, hcedge, htrans⟩ :=
    bipartiteGraph_of_indexRealizable hreal
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  have hηcard : Fintype.card η = n := by rw [← Nat.card_eq_fintype_card, hη]
  have hκcard : Fintype.card κ = n := by rw [← Nat.card_eq_fintype_card, hκ]
  have hleft := bipartiteAut_isPretransitive_left Γ hbip hiso htrans
  have hright := bipartiteAut_isPretransitive_right Γ hbip hiso htrans
  have hdeg_inl : ∀ h : η, Γ.degree (Sum.inl h) = p := fun h ↦ by
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_left Γ hbip hleft h
    rw [hηcard, hcedge] at hmul
    exact Nat.mul_left_cancel (by omega) hmul
  have hdeg_inr : ∀ k : κ, Γ.degree (Sum.inr k) = p := fun k ↦ by
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_right Γ hbip hright k
    rw [hκcard, hcedge] at hmul
    exact Nat.mul_left_cancel (by omega) hmul
  obtain ⟨h₀⟩ : Nonempty η := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso (Sum.inl h₀))
  obtain ⟨k₀, hk₀_eq⟩ := hbip.mem_of_mem_adj ⟨h₀, rfl⟩ hv₀
  have hadj₀ : Γ.Adj (Sum.inl h₀) (Sum.inr k₀) := hk₀_eq ▸ hv₀
  have hdeg_k₀ : (Γ.neighborSet (Sum.inr k₀)).ncard = p := by
    rw [SimpleGraph.ncard_neighborSet, hdeg_inr k₀]
  obtain ⟨σ, r, _, hσpow, hg_cyc, hg_supp_iff, _⟩ :=
    exists_pCycle_stabilizer Γ hbip hiso hp hn2p hη htrans hadj₀ hdeg_k₀
  let g : Equiv.Perm η := bipartiteAutLeft σ
  let τ : Equiv.Perm κ := bipartiteAutRight σ
  let nbhdR (k : κ) : Finset η := Finset.univ.filter (fun h ↦ Γ.Adj (Sum.inl h) (Sum.inr k))
  let nbhdL (h : η) : Finset κ := Finset.univ.filter (fun k ↦ Γ.Adj (Sum.inl h) (Sum.inr k))
  have hnbhdR_card : ∀ k : κ, (nbhdR k).card = p := fun k ↦ by
    have hs : (nbhdR k : Set η) = {h : η | Γ.Adj (Sum.inl h) (Sum.inr k)} := by
      ext h; simp [nbhdR]
    rw [← Set.ncard_coe_finset, hs, ncard_adj_inl_eq Γ hbip k,
      SimpleGraph.ncard_neighborSet, hdeg_inr k]
  have hnbhdL_card : ∀ h : η, (nbhdL h).card = p := fun h ↦ by
    have hs : (nbhdL h : Set κ) = {k : κ | Γ.Adj (Sum.inl h) (Sum.inr k)} := by
      ext k; simp [nbhdL]
    rw [← Set.ncard_coe_finset, hs, ncard_adj_inr_eq Γ hbip h,
      SimpleGraph.ncard_neighborSet, hdeg_inl h]
  have hg_supp_eq : g.support = nbhdR k₀ := by
    ext h
    simp only [Equiv.Perm.mem_support, nbhdR, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hg_supp_iff h
  have hg_card_supp : g.support.card = p := by rw [hg_supp_eq, hnbhdR_card k₀]
  have hnbhdR_inter : ∀ k : κ, (nbhdR k₀ ∩ nbhdR k).Nonempty := by
    intro k
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle : (nbhdR k₀ ∪ nbhdR k).card ≤ Fintype.card η := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty),
      hnbhdR_card k₀, hnbhdR_card k, hηcard] at hle
    omega
  have hnbhdR_eq_of_fix : ∀ k : κ, τ k = k → nbhdR k = nbhdR k₀ := by
    intro k hk
    obtain ⟨h₁, hh₁⟩ := hnbhdR_inter k
    rw [Finset.mem_inter] at hh₁
    have hsub : nbhdR k₀ ⊆ nbhdR k := by
      intro h hh
      obtain ⟨i, hi⟩ := (hg_cyc.sameCycle (Equiv.Perm.mem_support.mp (hg_supp_eq ▸ hh₁.1))
        (Equiv.Perm.mem_support.mp (hg_supp_eq ▸ hh))).exists_nat_pow_eq
      have hpow_mem : ∀ m : ℕ, (g ^ m) h₁ ∈ nbhdR k := by
        intro m
        induction m with
        | zero => simpa using hh₁.2
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          simp only [nbhdR, Finset.mem_filter, Finset.mem_univ, true_and] at ih ⊢
          have hadj := bipartiteAut_adj_inl_inr_iff σ ((g ^ m) h₁) k
          rw [show bipartiteAutLeft σ = g from rfl, show bipartiteAutRight σ = τ from rfl,
            hk] at hadj
          exact hadj.mpr ih
      rw [← hi]
      exact hpow_mem i
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hnbhdR_card k₀, hnbhdR_card k])).symm
  have hτ_ne : τ ≠ 1 := by
    intro hτ1
    have hlt : (nbhdR k₀).card < (Finset.univ : Finset η).card := by
      rw [hnbhdR_card k₀, Finset.card_univ, hηcard]; omega
    obtain ⟨h_out, -, hh_out⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨k', hk'⟩ := Finset.card_pos.mp (by rw [hnbhdL_card h_out]; exact hp.pos)
    have hh_mem : h_out ∈ nbhdR k' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩
    rw [hnbhdR_eq_of_fix k' (by simp [hτ1])] at hh_mem
    exact hh_out hh_mem
  have hτ_pow : τ ^ (p ^ r) = 1 := by
    rw [show τ = bipartiteAutRight σ from rfl, ← bipartiteAutRightHom_apply, ← map_pow,
      hσpow, map_one]
  obtain ⟨hτ_cyc, hτ_card⟩ := isCycle_of_pow_prime_eq_one hp (hκ ▸ hn2p) hτ_ne hτ_pow
  have hτ_card_supp : τ.support.card = p := by
    have hset : {k : κ | τ k ≠ k} = (τ.support : Set κ) := by
      ext k; simp [Equiv.Perm.mem_support]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hτ_card
    exact hτ_card
  have hnbhdR_of_notMem : ∀ k : κ, k ∉ τ.support → nbhdR k = g.support := fun k hk ↦ by
    rw [Equiv.Perm.mem_support, not_not] at hk
    rw [hg_supp_eq]
    exact hnbhdR_eq_of_fix k hk
  have hnbhdL_of_notMem : ∀ h : η, h ∉ g.support → nbhdL h = τ.support := by
    intro h hh
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      by_contra hkn
      have hmem : h ∈ nbhdR k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      rw [hnbhdR_of_notMem k hkn] at hmem
      exact hh hmem
    · rw [hnbhdL_card h, hτ_card_supp]
  have hcompl_sub : τ.supportᶜ ⊆ nbhdL h₀ := by
    intro k hk
    have hh₀_supp : h₀ ∈ g.support :=
      hg_supp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩
    rw [← hnbhdR_of_notMem k (Finset.mem_compl.mp hk)] at hh₀_supp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh₀_supp).2⟩
  let S : Finset κ := nbhdL h₀ ∩ τ.support
  have hS_card : S.card = 2 * p - n := by
    have hadd := Finset.card_inter_add_card_sdiff (nbhdL h₀) τ.support
    have hsdiff : nbhdL h₀ \ τ.support = τ.supportᶜ := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_compl]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcompl_sub (Finset.mem_compl.mpr h), h⟩⟩
    rw [hsdiff, Finset.card_compl, hκcard, hτ_card_supp, hnbhdL_card h₀] at hadd
    change S.card + (n - p) = p at hadd
    omega
  obtain ⟨h₁, hh₁, h₂, hh₂, hh₁₂⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_compl, hηcard, hg_card_supp]; omega : 1 < g.supportᶜ.card)
  rw [Finset.mem_compl] at hh₁ hh₂
  have hnbhd_12 : nbhdL h₁ = nbhdL h₂ := by
    rw [hnbhdL_of_notMem h₁ hh₁, hnbhdL_of_notMem h₂ hh₂]
  rw [isPretransitive_bipartiteAutLeftHom_range_iff] at hleft
  obtain ⟨φ, hφ⟩ := hleft h₁ h₀
  let h' := bipartiteAutLeft φ h₂
  have hh'_ne : h' ≠ h₀ := by rw [← hφ]; exact (bipartiteAutLeft φ).injective.ne hh₁₂.symm
  have hnbhdL_map : ∀ (ψ : bipartiteAut Γ) (h : η),
      nbhdL (bipartiteAutLeft ψ h) = (nbhdL h).map (bipartiteAutRight ψ).toEmbedding := by
    intro ψ h
    ext k
    simp only [nbhdL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hadj
      refine ⟨(bipartiteAutRight ψ).symm k, ?_, (bipartiteAutRight ψ).apply_symm_apply k⟩
      have heq := bipartiteAut_adj_inl_inr_iff ψ h ((bipartiteAutRight ψ).symm k)
      rw [(bipartiteAutRight ψ).apply_symm_apply k] at heq
      exact heq.mp hadj
    · rintro ⟨k', hadj, rfl⟩
      exact (bipartiteAut_adj_inl_inr_iff ψ h k').mpr hadj
  have hnbhdL_eq : nbhdL h' = nbhdL h₀ := by
    calc
      nbhdL h' = (nbhdL h₂).map (bipartiteAutRight φ).toEmbedding := hnbhdL_map φ h₂
      _ = (nbhdL h₁).map (bipartiteAutRight φ).toEmbedding := by rw [hnbhd_12]
      _ = nbhdL (bipartiteAutLeft φ h₁) := (hnbhdL_map φ h₁).symm
      _ = nbhdL h₀ := by rw [hφ]
  have hh'_supp : h' ∈ g.support := by
    by_contra hnmem
    have hsub : τ.supportᶜ ⊆ τ.support := by
      have h1 := hnbhdL_of_notMem h' hnmem
      rw [hnbhdL_eq] at h1
      exact h1 ▸ hcompl_sub
    obtain ⟨k_c, hk_c⟩ := Finset.card_pos.mp
      (by rw [Finset.card_compl, hκcard, hτ_card_supp]; omega : 0 < τ.supportᶜ.card)
    exact (Finset.mem_compl.mp hk_c) (hsub hk_c)
  have hh₀_supp : h₀ ∈ g.support :=
    hg_supp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := (hg_cyc.sameCycle (Equiv.Perm.mem_support.mp hh₀_supp)
    (Equiv.Perm.mem_support.mp hh'_supp)).exists_pow_eq'
  have hord_g : orderOf g = p := by rw [hg_cyc.orderOf, hg_card_supp]
  rw [hord_g] at hi_lt
  have hi_pos : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | hp_i
    · simp at hi_eq; exact absurd hi_eq.symm hh'_ne
    · exact hp_i
  have hnbhd_pow : nbhdL ((g ^ i) h₀) = (nbhdL h₀).map (τ ^ i).toEmbedding := by
    have hleft_pow : bipartiteAutLeft (σ ^ i) = g ^ i := by
      rw [← bipartiteAutLeftHom_apply, map_pow, bipartiteAutLeftHom_apply]
    have hright_pow : bipartiteAutRight (σ ^ i) = τ ^ i := by
      rw [← bipartiteAutRightHom_apply, map_pow, bipartiteAutRightHom_apply]
    simpa [hleft_pow, hright_pow] using hnbhdL_map (σ ^ i) h₀
  have hnbhdL_inv : ∀ k : κ, (τ ^ i) k ∈ nbhdL h₀ ↔ k ∈ nbhdL h₀ := fun k ↦ by
    have hmem : (τ ^ i) k ∈ (nbhdL h₀).map (τ ^ i).toEmbedding ↔ k ∈ nbhdL h₀ := by simp
    rwa [← hnbhd_pow, hi_eq, hnbhdL_eq] at hmem
  have hsupp_inv : ∀ k : κ, (τ ^ i) k ∈ τ.support ↔ k ∈ τ.support := fun k ↦ by
    rw [Equiv.Perm.mem_support, Equiv.Perm.mem_support]
    have hcomm : τ ((τ ^ i) k) = (τ ^ i) (τ k) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
    rw [hcomm, (τ ^ i).injective.ne_iff]
  have hS_inv : ∀ k : κ, (τ ^ i) k ∈ S ↔ k ∈ S := fun k ↦ by
    simp only [S, Finset.mem_inter, hnbhdL_inv, hsupp_inv]
  have hS_pow_mem : ∀ m : ℕ, ∀ k ∈ S, ((τ ^ i) ^ m) k ∈ S := by
    intro m k hk
    induction m with
    | zero => simpa using hk
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hS_inv _).mpr ih
  have hord_τ : orderOf τ = p := by rw [hτ_cyc.orderOf, hτ_card_supp]
  have hτi_cyc : (τ ^ i).IsCycle :=
    hτ_cyc.isCycle_pow_pos_of_lt_prime_order (hord_τ ▸ hp) i hi_pos (hord_τ ▸ hi_lt)
  have hτi_supp : (τ ^ i).support = τ.support :=
    hτ_cyc.support_pow_of_pos_of_lt_orderOf hi_pos (hord_τ ▸ hi_lt)
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by rw [hS_card]; omega : 0 < S.card)
  have hnot_sub : ¬ τ.support ⊆ S := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [hτ_card_supp, hS_card] at hle
    omega
  obtain ⟨k₂, hk₂_supp, hk₂_nS⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨m, hm⟩ := (hτi_cyc.sameCycle
    (Equiv.Perm.mem_support.mp (hτi_supp ▸ (Finset.mem_inter.mp hk₁).2))
    (Equiv.Perm.mem_support.mp (hτi_supp ▸ hk₂_supp))).exists_nat_pow_eq
  exact hk₂_nS (hm ▸ hS_pow_mem m k₁ hk₁)

end PartOne

section PartTwoConstructions

private theorem indexRealizable_mul_choose_of_lt {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) :
    IndexRealizable n (n.choose p) (p * n.choose p) := by
  classical
  let G := Equiv.Perm (Fin n)
  let x₀ : Fin n := ⟨0, by omega⟩
  have hx₀_card : p - 1 ≤ (Finset.univ.erase x₀ : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hx₀_card
  have hx₀_nT : x₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
  let S_fin : Finset (Fin n) := insert x₀ T
  have hS_card : S_fin.card = p := by rw [Finset.card_insert_of_notMem hx₀_nT, hTcard]; omega
  let S₀ : Set.powersetCard (Fin n) p := Set.powersetCard.ofCard hS_card
  have hx₀_S₀ : x₀ ∈ S₀ := by
    change x₀ ∈ (S₀ : Finset (Fin n))
    rw [Set.powersetCard.val_ofCard]
    exact Finset.mem_insert_self x₀ T
  let H : Subgroup G := MulAction.stabilizer G x₀
  let K : Subgroup G := MulAction.stabilizer G S₀
  have hpreG_pt : MulAction.IsPretransitive G (Fin n) :=
    ⟨fun a b ↦ ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
  have hpreG_set : MulAction.IsPretransitive G (Set.powersetCard (Fin n) p) :=
    Set.powersetCard.isPretransitive
  have hH : H.index = n := by
    rw [@MulAction.index_stabilizer_of_transitive G (Fin n) _ _ x₀ hpreG_pt, Nat.card_fin]
  have hK : K.index = n.choose p := by
    rw [@MulAction.index_stabilizer_of_transitive G (Set.powersetCard (Fin n) p) _ _ S₀
      hpreG_set, Set.powersetCard.card, Nat.card_fin]
  have hHK_rel : (H ⊓ K).relIndex K = p := by
    let α : Type := {x : Fin n // x ∈ (S₀ : Finset (Fin n))}
    have hsmul_mem : ∀ (σ : K) {x : Fin n},
        x ∈ (S₀ : Finset (Fin n)) → (σ : G) x ∈ (S₀ : Finset (Fin n)) := by
      intro σ x hx
      have hx' : (σ : G) • x ∈ ((σ : G) • (S₀ : Finset (Fin n))) :=
        Finset.smul_mem_smul_finset hx
      rw [← Set.powersetCard.coe_smul, σ.2] at hx'
      exact hx'
    let act : MulAction K α :=
      { smul := fun σ y ↦ ⟨(σ : G) y.1, hsmul_mem σ y.2⟩
        one_smul := fun y ↦ by ext; rfl
        mul_smul := fun σ τ y ↦ by ext; rfl }
    have hpreK : @MulAction.IsPretransitive K α act.toSMul := by
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
      let σ : G := Equiv.swap u v
      have hswap_mem : ∀ z ∈ (S₀ : Finset (Fin n)), Equiv.swap u v z ∈ (S₀ : Finset (Fin n)) := by
        intro z hz
        by_cases hzu : z = u
        · subst hzu; simpa [Equiv.swap_apply_left] using hv
        · by_cases hzv : z = v
          · subst hzv; simpa [Equiv.swap_apply_right] using hu
          · rwa [Equiv.swap_apply_of_ne_of_ne hzu hzv]
      have hσK : σ ∈ K := by
        rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, Set.powersetCard.coe_smul]
        ext x
        rw [Finset.mem_smul_finset]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hswap_mem y hy,
          fun hx ↦ ⟨Equiv.swap u v x, hswap_mem x hx, Equiv.swap_apply_self u v x⟩⟩
      exact ⟨⟨σ, hσK⟩, Subtype.ext (Equiv.swap_apply_left u v)⟩
    let y₀ : α := ⟨x₀, hx₀_S₀⟩
    have hstab : @MulAction.stabilizer K α _ act y₀ = (H ⊓ K).subgroupOf K := by
      ext ⟨σ, hσ⟩
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
        Subtype.ext_iff]
      change (σ : G) x₀ = x₀ ↔ σ ∈ H ∧ σ ∈ K
      simp only [H, MulAction.mem_stabilizer_iff]
      exact ⟨fun h ↦ ⟨h, hσ⟩, fun h ↦ h.1⟩
    have hcard_α : Nat.card α = p := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Set.powersetCard.card_eq]
    rw [Subgroup.relIndex, ← hstab,
      @MulAction.index_stabilizer_of_transitive K α _ act y₀ hpreK, hcard_α]
  have hHK : (H ⊓ K).index = p * n.choose p := by
    rw [← Subgroup.relIndex_mul_index (inf_le_right : H ⊓ K ≤ K), hHK_rel, hK]
  exact indexRealizable_of_group (G := G) (H := H) (K := K) hH hK hHK

private theorem indexRealizable_mul_prime_mul_of_choose_dvd {n p l : ℕ}
    (hp : 0 < p) (hpn : p ≤ n) (hl : 0 < l) (hdvd : n.choose p ∣ n * l) :
    IndexRealizable n (n * l) (n * p * l) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hp hpn
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm; omega
    · exact h
  have hprod := indexRealizable_mul (indexRealizable_mul_choose_of_lt hp hpn)
    (indexRealizable_mul_right (by omega : 0 < 1) hm_pos)
  have hc : p * n.choose p * (1 * m) = n * p * l := by
    rw [mul_assoc, one_mul, ← hm]; ring
  rwa [mul_one, ← hm, hc] at hprod

end PartTwoConstructions

section PartTwoNecessity

private theorem isPreprimitive_of_isCycle_prime_of_card_lt_two_mul
    {α : Type*} [Finite α] {G : Subgroup (Equiv.Perm α)}
    (htrans : MulAction.IsPretransitive G α)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card α < 2 * p)
    {g : Equiv.Perm α} (hgc : g.IsCycle)
    (hgp : Nat.card {x : α | g x ≠ x} = p) (hg : g ∈ G) :
    MulAction.IsPreprimitive G α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsupp_card : g.support.card = p := by
    have hset : {x : α | g x ≠ x} = (g.support : Set α) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hgp
    exact hgp
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : α, g x₀ ≠ x₀ := by
    by_contra h
    push Not at h
    exact hgc.ne_one (Equiv.ext h)
  refine MulAction.IsPreprimitive.of_isTrivialBlock_base x₀ ?_
  intro B hx₀B hB
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · have h2_le : 2 ≤ B.ncard := by
      obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
      rw [← Set.ncard_pair hab]
      exact Set.ncard_le_ncard (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
        (Set.toFinite B)
    let gG : G := ⟨g, hg⟩
    by_cases hfixB : gG • B = B
    · have hpow_mem : ∀ i : ℕ, (g ^ i) x₀ ∈ B := by
        intro i
        induction i with
        | zero => simpa using hx₀B
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          have hmem : gG • ((g ^ i) x₀) ∈ gG • B := Set.smul_mem_smul_set ih
          rwa [hfixB] at hmem
      have hsupp_sub : {x : α | g x ≠ x} ⊆ B := fun y hy ↦ by
        obtain ⟨i, hi⟩ := (hgc.sameCycle hx₀ hy).exists_nat_pow_eq
        exact hi ▸ hpow_mem i
      have hp_le : p ≤ B.ncard := by
        rw [← hgp, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hsupp_sub (Set.toFinite B)
      exact Or.inr (hB.eq_univ_of_card_lt (by omega))
    · exfalso
      let P₀ : Subgroup G := Subgroup.zpowers gG
      have hP₀_card : Nat.card P₀ = p := by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk g hg, hgc.orderOf, hsupp_card]
      have horb_dvd : Nat.card (MulAction.orbit P₀ B) ∣ p := by
        rw [← hP₀_card, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P₀ B)]
        exact Subgroup.index_dvd_card (MulAction.stabilizer P₀ B)
      have horb_ne_one : Nat.card (MulAction.orbit P₀ B) ≠ 1 := fun h1 ↦ by
        have hsub_orb : Subsingleton (MulAction.orbit P₀ B) :=
          Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact hfixB (congrArg Subtype.val (@Subsingleton.elim _ hsub_orb
          ⟨gG • B, ⟨⟨gG, Subgroup.mem_zpowers gG⟩, rfl⟩⟩ ⟨B, MulAction.mem_orbit_self B⟩))
      have horb_eq : Nat.card (MulAction.orbit P₀ B) = p :=
        (hp.eq_one_or_self_of_dvd _ horb_dvd).resolve_left horb_ne_one
      have horb_le : p ≤ (MulAction.orbit G B).ncard := by
        rw [← horb_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard (fun _ ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩) (Set.toFinite _)
      have hmul := hB.ncard_block_mul_ncard_orbit_eq ⟨x₀, hx₀B⟩
      have h2p_le : 2 * p ≤ B.ncard * (MulAction.orbit G B).ncard := Nat.mul_le_mul h2_le horb_le
      omega

private theorem choose_dvd_of_indexRealizable_add_two {p l : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hl : 0 < l)
    (hreal : IndexRealizable (p + 2) ((p + 2) * l) ((p + 2) * p * l)) :
    (p + 2).choose p ∣ (p + 2) * l := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_n : Odd (p + 2) := by obtain ⟨k, rfl⟩ := hodd_p; exact ⟨k + 1, by ring⟩
  have hreal' : IndexRealizable (p + 2) ((p + 2) * l) ((p + 2) * (p + 2 - 2) * l) := by
    simpa [Nat.add_sub_cancel] using hreal
  have hdvd : p + 1 ∣ 2 * l := by
    rcases (indexRealizable_mul_sub_two_mul_iff (by omega : 2 < p + 2) hl).mp hreal' with
      heven | hdiv
    · exact False.elim ((Nat.not_even_iff_odd.mpr hodd_n) heven)
    · simpa [Nat.add_sub_cancel] using hdiv
  obtain ⟨q, hq⟩ := hdvd
  have hchoose_symm : (p + 2).choose p = (p + 2).choose 2 := by
    simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (by omega : p ≤ p + 2)).symm
  have htwo_mul_choose : 2 * (p + 2).choose 2 = (p + 2) * (p + 1) := by
    obtain ⟨k, rfl⟩ := hodd_p
    rw [Nat.choose_two_right]
    have hsub : 2 * k + 1 + 2 - 1 = 2 * k + 2 := by omega
    have hmul : (2 * k + 1 + 2) * (2 * k + 1 + 2 - 1) = 2 * ((2 * k + 3) * (k + 1)) := by
      rw [hsub]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    ring
  have hmul : 2 * ((p + 2) * l) = 2 * ((p + 2).choose p * q) := by
    calc
      2 * ((p + 2) * l) = ((p + 2) * (p + 1)) * q := by
        calc
          2 * ((p + 2) * l) = (p + 2) * (2 * l) := by ring
          _ = (p + 2) * ((p + 1) * q) := by rw [hq]
          _ = ((p + 2) * (p + 1)) * q := by ring
      _ = (2 * (p + 2).choose 2) * q := by rw [htwo_mul_choose]
      _ = 2 * ((p + 2).choose p * q) := by rw [hchoose_symm]; ring
  exact ⟨q, Nat.mul_left_cancel (by omega) hmul⟩

private theorem choose_dvd_of_indexRealizable_gt_add_two {n p l : ℕ}
    (hp : p.Prime) (hpn2 : p + 2 < n) (hn2p : n < 2 * p) (hl : 0 < l)
    (hreal : IndexRealizable n (n * l) (n * p * l)) :
    n.choose p ∣ n * l := by
  classical
  obtain ⟨_, _, _, η, κ, hfinη, hfinκ, Γ, hbip, hiso, hη, hκ, hcedge, htrans⟩ :=
    bipartiteGraph_of_indexRealizable hreal
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  have hηcard : Fintype.card η = n := by rw [← Nat.card_eq_fintype_card, hη]
  have hκcard : Fintype.card κ = n * l := by rw [← Nat.card_eq_fintype_card, hκ]
  have hleft := bipartiteAut_isPretransitive_left Γ hbip hiso htrans
  have hright := bipartiteAut_isPretransitive_right Γ hbip hiso htrans
  have hdeg_inr : ∀ k : κ, Γ.degree (Sum.inr k) = p := fun k ↦ by
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_right Γ hbip hright k
    rw [hκcard, hcedge] at hmul
    have hmul' : (n * l) * Γ.degree (Sum.inr k) = (n * l) * p := by
      calc
        (n * l) * Γ.degree (Sum.inr k) = n * p * l := hmul
        _ = (n * l) * p := by ring
    exact Nat.mul_left_cancel (Nat.mul_pos (by omega) hl) hmul'
  obtain ⟨h₀⟩ : Nonempty η := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso (Sum.inl h₀))
  obtain ⟨k₀, hk₀_eq⟩ := hbip.mem_of_mem_adj ⟨h₀, rfl⟩ hv₀
  have hadj₀ : Γ.Adj (Sum.inl h₀) (Sum.inr k₀) := hk₀_eq ▸ hv₀
  have hdeg_k₀ : (Γ.neighborSet (Sum.inr k₀)).ncard = p := by
    rw [SimpleGraph.ncard_neighborSet, hdeg_inr k₀]
  obtain ⟨σ, _, _, _, hg_cyc, _, hg_card⟩ :=
    exists_pCycle_stabilizer Γ hbip hiso hp hn2p hη htrans hadj₀ hdeg_k₀
  let g : Equiv.Perm η := bipartiteAutLeft σ
  let G : Subgroup (Equiv.Perm η) := (bipartiteAutLeftHom Γ).range
  have hg_mem : g ∈ G := ⟨σ, bipartiteAutLeftHom_apply Γ σ⟩
  have hprim : MulAction.IsPreprimitive G η :=
    isPreprimitive_of_isCycle_prime_of_card_lt_two_mul hleft hp (hη ▸ hn2p) hg_cyc hg_card hg_mem
  have hsupp_card : g.support.card = p := by
    have hset : {x : η | g x ≠ x} = (g.support : Set η) := by ext x; simp [Equiv.Perm.mem_support]
    rwa [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hg_card
  have halt : alternatingGroup η ≤ G :=
    TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim hp (by omega)
      hg_cyc hsupp_card hg_mem
  have halt_trans : MulAction.IsPretransitive (alternatingGroup η) (Set.powersetCard η p) :=
    Set.powersetCard.isPretransitive_alternatingGroup (by omega)
  have hG_trans : MulAction.IsPretransitive G (Set.powersetCard η p) :=
    ⟨fun S₁ S₂ ↦ let ⟨⟨a, ha⟩, h⟩ := halt_trans.exists_smul_eq S₁ S₂; ⟨⟨a, halt ha⟩, h⟩⟩
  let nbhdR (k : κ) : Finset η := Finset.univ.filter (fun h ↦ Γ.Adj (Sum.inl h) (Sum.inr k))
  have hnbhdR_card : ∀ k : κ, (nbhdR k).card = p := fun k ↦ by
    have hs : (nbhdR k : Set η) = {h : η | Γ.Adj (Sum.inl h) (Sum.inr k)} := by
      ext h; simp [nbhdR]
    rw [← Set.ncard_coe_finset, hs, ncard_adj_inl_eq Γ hbip k,
      SimpleGraph.ncard_neighborSet, hdeg_inr k]
  let f (k : κ) : Set.powersetCard η p := Set.powersetCard.ofCard (hnbhdR_card k)
  have hf_eqv : ∀ (φ : bipartiteAut Γ) (k : κ),
      f (bipartiteAutRight φ k) = bipartiteAutLeft φ • f k := by
    intro φ k
    apply Subtype.ext
    rw [Set.powersetCard.coe_smul]
    ext h
    simp only [f, Set.powersetCard.val_ofCard, nbhdR, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_smul_finset]
    constructor
    · intro hadj
      refine ⟨(bipartiteAutLeft φ).symm h, ?_, (bipartiteAutLeft φ).apply_symm_apply h⟩
      have heq := bipartiteAut_adj_inl_inr_iff φ ((bipartiteAutLeft φ).symm h) k
      rw [(bipartiteAutLeft φ).apply_symm_apply h] at heq
      exact heq.mp hadj
    · rintro ⟨h', hadj, rfl⟩
      exact (bipartiteAut_adj_inl_inr_iff φ h' k).mpr hadj
  let S₀ : Set.powersetCard η p := f k₀
  let m : ℕ := (Finset.univ.filter (fun k ↦ f k = S₀)).card
  have hfib_eq : ∀ S : Set.powersetCard η p, (Finset.univ.filter (fun k ↦ f k = S)).card = m := by
    intro S
    obtain ⟨⟨ψ, φ, hφ_eq⟩, hφ⟩ := hG_trans.exists_smul_eq S₀ S
    have hφ' : bipartiteAutLeft φ • S₀ = S := by
      rw [Subgroup.smul_def] at hφ
      simpa [← hφ_eq, bipartiteAutLeftHom_apply] using hφ
    symm
    refine Finset.card_bij (fun k _ ↦ bipartiteAutRight φ k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [hf_eqv φ k, hk, hφ']
    · exact fun _ _ _ _ hab ↦ (bipartiteAutRight φ).injective hab
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨(bipartiteAutRight φ).symm k, ?_, (bipartiteAutRight φ).apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hact : bipartiteAutLeft φ • f ((bipartiteAutRight φ).symm k) = S := by
        rw [← hf_eqv φ, (bipartiteAutRight φ).apply_symm_apply k, hk]
      rw [← hφ'] at hact
      simpa using congrArg (fun x ↦ (bipartiteAutLeft φ)⁻¹ • x) hact
  have hsum : (Finset.univ : Finset κ).card =
      ∑ S : Set.powersetCard η p, (Finset.univ.filter (fun k ↦ f k = S)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset (Set.powersetCard η p)))
      (f := f) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun S _ ↦ hfib_eq S, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Finset.card_univ, hκcard, ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, hη] at hsum
  exact ⟨m, hsum⟩

/-- For a prime `p`, integer `n` with `p + 1 < n < 2 * p`, and positive integer `l`,
`(n, n * l, n * p * l)` is index-realizable if and only if `n.choose p ∣ n * l`. -/
theorem indexRealizable_mul_prime_mul_iff {n p l : ℕ}
    (hp : p.Prime) (hpn : p + 1 < n) (hn2p : n < 2 * p) (hl : 0 < l) :
    IndexRealizable n (n * l) (n * p * l) ↔ n.choose p ∣ n * l := by
  constructor
  · intro hreal
    rcases Nat.eq_or_lt_of_le (show p + 2 ≤ n by omega) with rfl | hgt
    · exact choose_dvd_of_indexRealizable_add_two hp (by have := hp.two_le; omega) hl hreal
    · exact choose_dvd_of_indexRealizable_gt_add_two hp hgt hn2p hl hreal
  · intro hdvd
    exact indexRealizable_mul_prime_mul_of_choose_dvd hp.pos (by omega) hl hdvd

end PartTwoNecessity

end Papers.arxiv_2511_22750
