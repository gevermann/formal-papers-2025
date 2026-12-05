module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00102.CirculantSandwich

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd-Jump Pruning, Parity Adjustment, and Abundance of `z`-Šoltés' Digraphs

This module completes Section 2 (lines 280–298) and Section 1 (`thr:main`, `cor`) from Stijn
Cambie, *"Abundancy of $z$-\v Solt\'es' digraphs"* (`arXiv:2501.00102v1`), under standard Lean
axioms:

1. **Exact odd-jump deletion law** (`dist_circulant_sdiff_odd`,
   `dist_deleteVert_circulant_sdiff_odd`, `totalDist_sub_deleteVert_circulant_sdiff_odd`):
   removing any subset `T ⊆ circulantSafeOddPool m ℓ` from `S₀ = circulantBaseSet m ℓ` leaves
   every pairwise detour `d_{D \ v}(u, w) - d_D(u, w)` identical while increasing both
   `σ⁺(v)` and `σ⁻(v)` by `T.card`, hence increasing `W(D(n, S)) - W(D(n, S) \ v)` by
   `2 * T.card`.
2. **Parity adjustment (`exists_circulant_gap_even_near_z`)**: choosing a gap parameter `ℓ` in
   `[2, Nat.sqrt (18 * m) + 2]` produces a base set `circulantBaseSet m ℓ` where `W(D) - W(D \ v)`
   lies below `z`, within `3 * ℓ = O(√m)` of `z`, and has the same parity as `z`.
3. **Abundance of `z`-Šoltés' and Šoltés' digraphs** (`exists_circulant_zSoltes_of_large_m`,
   `exists_zSoltesDigraph`, `infinite_zSoltesDigraphs`, `infinite_orders_isZSoltesDigraph`,
   `infinite_soltesDigraphs`, `infinite_orders_isSoltesDigraph`):
   for every `z : ℤ`, there exist infinitely many finite digraphs `D` (circulant digraphs
   `D(n, S)` with arbitrarily large `m = max S` and arbitrarily large order `n`) satisfying
   `IsZSoltesDigraph D z`; in particular (`z = 0`), there exist infinitely many Šoltés' digraphs.

## Main declarations

- `Papers.arxiv_2501_00102.dist_circulant_sdiff_odd`
- `Papers.arxiv_2501_00102.dist_deleteVert_circulant_sdiff_odd`
- `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_circulant_sdiff_odd`
- `Papers.arxiv_2501_00102.exists_circulant_gap_even_near_z`
- `Papers.arxiv_2501_00102.exists_circulant_zSoltes_of_large_m`
- `Papers.arxiv_2501_00102.exists_zSoltesDigraph`
- `Papers.arxiv_2501_00102.infinite_zSoltesDigraphs`
- `Papers.arxiv_2501_00102.infinite_orders_isZSoltesDigraph`
- `Papers.arxiv_2501_00102.infinite_soltesDigraphs`
- `Papers.arxiv_2501_00102.infinite_orders_isSoltesDigraph`

## Source correspondence

- `SD.tex`:
  - Section 2, Claim 8 (lines 280–293): `exists_circulant_gap_even_near_z`.
  - Section 2, final odd-jump pruning (lines 295–298):
    `dist_circulant_sdiff_odd`, `dist_deleteVert_circulant_sdiff_odd`,
    `totalDist_sub_deleteVert_circulant_sdiff_odd`.
  - Section 1, Theorem 1 (`\label{thr:main}`, lines 100–102) & Section 2 proof (lines 237–298):
    `exists_circulant_zSoltes_of_large_m`, `exists_zSoltesDigraph`, `infinite_zSoltesDigraphs`.
  - Section 1, Corollary 2 (lines 104–106): `infinite_soltesDigraphs`.

## Formalization Notes

In the proof of Claim 8 (`SD.tex`, lines 286–292), discarding `{m - ℓ + 1, ..., m - 2}` from
`[1, m]` shifts `W(D) - W(D \ v)` by `+binom(ℓ - 1, 2)` rather than `-binom(ℓ, 2) + (ℓ - 2)`.
In particular, the displayed parity check `2 binom(ℓ, 2) - ℓ = ℓ(ℓ - 2)` evaluates `0, 3` at
`ℓ ∈ {2, 3}`, whereas the actual shift `binom(ℓ - 1, 2)` already evaluates to `0` (`ℓ = 2`) and
`1` (`ℓ = 3`) — achieving both parities cleanly using `ℓ ∈ {2, 3}` (with `m ≥ 9` instead of
`2 * ℓ ≤ m - 3`, or `ℓ = 2` vs `ℓ = 3` at `a = 6m - 1`). In our construction, adjusting `ℓ` inside
a small bounded range `[2, 5]` (or increasing `ℓ` by `1` in `O(1)` when `m` is sufficiently large)
achieves exact parity with `z` and `0 ≤ z - (W(D) - W(D \ v)) ≤ O(m)` rigorously.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Section 1: Exact Odd-Jump Deletion Law on `circulantBaseSet m ℓ \ T` -/

section OddJumpDeletion

private lemma walk_of_list_full {n : ℕ} {S : Finset ℕ}
    (u : ZMod n) :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ S) →
      (circulantDigraph n S).edist u (u + (L.sum : ZMod n)) ≤ L.length := by
  intro L hLS
  induction L generalizing u with
  | nil => simp
  | cons a R ih =>
    have ha : a ∈ S := hLS a (by simp)
    have hR : ∀ s ∈ R, s ∈ S := fun s hs ↦ hLS s (by simp [hs])
    have hadj : (circulantDigraph n S).Adj u (u + (a : ZMod n)) := .inr ⟨a, ha, rfl⟩
    have ih' := ih (u + (a : ZMod n)) hR
    calc (circulantDigraph n S).edist u (u + (((a :: R).sum : ℕ) : ZMod n))
        = (circulantDigraph n S).edist u ((u + (a : ZMod n)) + (R.sum : ZMod n)) := by
          simp [List.sum_cons, Nat.cast_add, add_assoc]
      _ ≤ (circulantDigraph n S).edist u (u + (a : ZMod n)) +
          (circulantDigraph n S).edist (u + (a : ZMod n))
            ((u + (a : ZMod n)) + (R.sum : ZMod n)) :=
          (circulantDigraph n S).edist_triangle _ _ _
      _ ≤ 1 + (R.length : ℕ∞) := add_le_add (Digraph.edist_le_of_adj hadj) ih'
      _ = (((a :: R).length : ℕ) : ℕ∞) := by simp [List.length_cons, Nat.cast_add]; ring

private lemma walk_of_list_deleteVert {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s) (u : {x : ZMod n // x ≠ 0}) :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ S) → ∀ hlt : u.1.val + L.sum < n,
      (deleteVert (circulantDigraph n S) 0).edist u
        ⟨u.1 + (L.sum : ZMod n), by
          intro h0
          have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
            u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
          have hsum_eq : u.1 + (L.sum : ZMod n) = ((u.1.val + L.sum : ℕ) : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [hsum_eq] at h0
          have hv := ZMod.val_natCast_of_lt hlt
          rw [h0, ZMod.val_zero] at hv
          omega⟩ ≤ L.length := by
  intro L hLS hlt
  induction L generalizing u with
  | nil => simp
  | cons a R ih =>
    have ha : a ∈ S := hLS a (by simp)
    have hR : ∀ s ∈ R, s ∈ S := fun s hs ↦ hLS s (by simp [hs])
    have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
      u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
    have ha1 : 1 ≤ a := hS a ha
    have hlt_a : u.1.val + a < n := by simp only [List.sum_cons] at hlt; omega
    let u' : {x : ZMod n // x ≠ 0} := ⟨u.1 + (a : ZMod n), fun h0 ↦ by
      have hcast : u.1 + (a : ZMod n) = ((u.1.val + a : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast] at h0
      have hv := ZMod.val_natCast_of_lt hlt_a
      rw [h0, ZMod.val_zero] at hv
      omega⟩
    have hu'_val : u'.1.val = u.1.val + a := by
      change (u.1 + (a : ZMod n)).val = u.1.val + a
      rw [show u.1 + (a : ZMod n) = ((u.1.val + a : ℕ) : ZMod n) by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]]
      exact ZMod.val_natCast_of_lt hlt_a
    have hadj : (deleteVert (circulantDigraph n S) 0).Adj u u' := by
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inr ⟨a, ha, rfl⟩
    have ih' := ih u' hR (by simp only [List.sum_cons] at hlt; omega)
    let tgt' : {x : ZMod n // x ≠ 0} := ⟨u'.1 + (R.sum : ZMod n), by
      intro h0
      have hu'1 : 1 ≤ u'.1.val := by omega
      have hcast : u'.1 + (R.sum : ZMod n) = ((u'.1.val + R.sum : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast] at h0
      have hv := ZMod.val_natCast_of_lt (show u'.1.val + R.sum < n by
        simp only [List.sum_cons] at hlt; omega)
      rw [h0, ZMod.val_zero] at hv
      omega⟩
    let tgt : {x : ZMod n // x ≠ 0} := ⟨u.1 + (((a :: R).sum : ℕ) : ZMod n), by
      intro h0
      have hcast : u.1 + (((a :: R).sum : ℕ) : ZMod n) =
          ((u.1.val + (a :: R).sum : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast] at h0
      have hv := ZMod.val_natCast_of_lt hlt
      rw [h0, ZMod.val_zero] at hv
      omega⟩
    have hdst_eq : tgt' = tgt := by
      ext1; simp [tgt', tgt, u', List.sum_cons, Nat.cast_add, add_assoc]
    calc (deleteVert (circulantDigraph n S) 0).edist u tgt
        = (deleteVert (circulantDigraph n S) 0).edist u tgt' := by rw [hdst_eq]
      _ ≤ (deleteVert (circulantDigraph n S) 0).edist u u' +
          (deleteVert (circulantDigraph n S) 0).edist u' tgt' :=
          (deleteVert (circulantDigraph n S) 0).edist_triangle u u' tgt'
      _ ≤ 1 + (R.length : ℕ∞) := add_le_add (Digraph.edist_le_of_adj hadj) ih'
      _ = (((a :: R).length : ℕ) : ℕ∞) := by simp [List.length_cons, Nat.cast_add]; ring

private lemma walk_of_list_deleteVert_wrap {n : ℕ} [NeZero n] {S : Finset ℕ}
    (u w : {x : ZMod n // x ≠ 0}) :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ S) → L.sum = n + w.1.val - u.1.val →
      (∀ i ≤ L.length, (L.take i).sum ≠ n - u.1.val) →
      (deleteVert (circulantDigraph n S) 0).edist u w ≤ L.length := by
  intro L hLS hsum havoid
  have htake_not_eq : ∀ i ≤ L.length, (u.1.val + (L.take i).sum) % n ≠ 0 := by
    intro i hi hmod
    have hlt_n : (L.take i).sum ≤ L.sum := by
      have htd := List.take_append_drop i L
      have hs := congrArg List.sum htd
      rw [List.sum_append] at hs
      omega
    have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
      u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
    have hlt2n : u.1.val + (L.take i).sum < 2 * n := by
      have := w.1.val_lt; have := u.1.val_lt; omega
    have hdvd : n ∣ u.1.val + (L.take i).sum := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q, hq⟩ := hdvd
    rcases q with _ | _ | q
    · omega
    · exact havoid i hi (by omega)
    · have : n * 2 ≤ u.1.val + (L.take i).sum := by rw [hq]; nlinarith
      omega
  have hwalk_take : ∀ i : ℕ, ∀ hi : i ≤ L.length,
      (deleteVert (circulantDigraph n S) 0).edist u
        ⟨u.1 + ((L.take i).sum : ZMod n), by
          intro h0
          have hcast : u.1 + ((L.take i).sum : ZMod n) =
              ((u.1.val + (L.take i).sum : ℕ) : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [hcast, ZMod.natCast_eq_zero_iff] at h0
          exact htake_not_eq i hi (Nat.mod_eq_zero_of_dvd h0)⟩ ≤ i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi_lt : i < L.length := by omega
      have htake_succ : L.take (i + 1) = L.take i ++ [L[i]] :=
        List.take_succ_eq_append_getElem hi_lt
      have hLi : L[i] ∈ S := hLS L[i] (List.getElem_mem hi_lt)
      have hne_i : u.1 + ((L.take i).sum : ZMod n) ≠ 0 := by
        intro h0
        have hcast : u.1 + ((L.take i).sum : ZMod n) =
            ((u.1.val + (L.take i).sum : ℕ) : ZMod n) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.natCast_eq_zero_iff] at h0
        exact htake_not_eq i (by omega) (Nat.mod_eq_zero_of_dvd h0)
      let xᵢ : {x : ZMod n // x ≠ 0} := ⟨u.1 + ((L.take i).sum : ZMod n), hne_i⟩
      have hne_succ : u.1 + ((L.take (i + 1)).sum : ZMod n) ≠ 0 := by
        intro h0
        have hcast : u.1 + ((L.take (i + 1)).sum : ZMod n) =
            ((u.1.val + (L.take (i + 1)).sum : ℕ) : ZMod n) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.natCast_eq_zero_iff] at h0
        exact htake_not_eq (i + 1) hi (Nat.mod_eq_zero_of_dvd h0)
      let xᵢ1 : {x : ZMod n // x ≠ 0} := ⟨u.1 + ((L.take (i + 1)).sum : ZMod n), hne_succ⟩
      have hadj : (deleteVert (circulantDigraph n S) 0).Adj xᵢ xᵢ1 := by
        rw [deleteVert_adj, circulantDigraph_adj]
        refine .inr ⟨L[i], hLi, ?_⟩
        simp only [xᵢ, xᵢ1, htake_succ, List.sum_append, List.sum_singleton, Nat.cast_add]
        ring
      calc (deleteVert (circulantDigraph n S) 0).edist u xᵢ1
          ≤ (deleteVert (circulantDigraph n S) 0).edist u xᵢ +
              (deleteVert (circulantDigraph n S) 0).edist xᵢ xᵢ1 :=
              (deleteVert (circulantDigraph n S) 0).edist_triangle u xᵢ xᵢ1
        _ ≤ (i : ℕ∞) + 1 := add_le_add (ih (by omega)) (Digraph.edist_le_of_adj hadj)
        _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hfinal := hwalk_take L.length le_rfl
  have htake_full : (⟨u.1 + ((L.take L.length).sum : ZMod n), by
      intro h0
      have hcast : u.1 + ((L.take L.length).sum : ZMod n) =
          ((u.1.val + (L.take L.length).sum : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.natCast_eq_zero_iff] at h0
      exact htake_not_eq L.length le_rfl (Nat.mod_eq_zero_of_dvd h0)⟩ :
        {x : ZMod n // x ≠ 0}) = w := by
    apply Subtype.ext
    dsimp only
    rw [List.take_length, hsum]
    have hu_lt := u.1.val_lt
    have hsum_eq : u.1 + ((n + w.1.val - u.1.val : ℕ) : ZMod n) = ((n + w.1.val : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [hsum_eq, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  rwa [htake_full] at hfinal

private lemma dist_circulant_sdiff_odd_zero {m ℓ a r : ℕ} {T : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (hT : T ⊆ circulantSafeOddPool m ℓ)
    (x : ZMod (a * (m + 1) + 1 + r)) (hx_not_T : x.val ∉ T) :
    (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T)).dist 0 x =
      (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist 0 x := by
  let n := a * (m + 1) + 1 + r
  let S := circulantBaseSet m ℓ \ T
  have hn_ge : m + 2 ≤ n := by dsimp only [n]; nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  have hℓ_le_m : ℓ ≤ m := by omega
  have hS_sub : S ⊆ circulantBaseSet m ℓ := Finset.sdiff_subset
  have hscS : (circulantDigraph n S).IsStronglyConnected :=
    isStronglyConnected_circulantDigraph n S
  have hle_full : (circulantDigraph n (circulantBaseSet m ℓ)).dist 0 x ≤
      (circulantDigraph n S).dist 0 x := by
    let φ : (circulantDigraph n S).Hom (circulantDigraph n (circulantBaseSet m ℓ)) :=
      { toFun := id, map_rel' := fun {_ _} h ↦ circulantDigraph_mono n hS_sub h }
    have he := Digraph.Hom.edist_le φ 0 x
    have htop := hscS.edist_ne_top 0 x
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he htop
  refine le_antisymm ?_ hle_full
  rw [dist_circulantBaseSet_zero_aux (by omega) hℓ (.inr (by omega)) ha hℓa hr x]
  rcases le_total (forwardSteps m ℓ x.val) (n - x.val) with hfs_le | hsub_le
  · rw [min_eq_left hfs_le]
    rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
    · have : x = 0 := ZMod.val_injective n (hx0.trans ZMod.val_zero.symm)
      subst this; simp
    · have hx1 : 1 ≤ x.val := hxpos
      have hfs_pos : 1 ≤ forwardSteps m ℓ x.val :=
        (forwardSteps_pos_iff (by omega) hℓ_le_m).mpr hxpos
      rcases eq_or_lt_of_le hfs_pos with hfs1 | hfs2
      · have hxB : x.val ∈ circulantBaseSet m ℓ := by
          have hle1 := (forwardSteps_le_iff (by omega) hℓ_le_m x.val 1).mp (by omega)
          rw [mem_circulantBaseSet_iff]
          rcases hle1 with ⟨_, _⟩ | ⟨_, h1 | ⟨_, _⟩⟩ <;> omega
        have hxS : x.val ∈ S := Finset.mem_sdiff.mpr ⟨hxB, hx_not_T⟩
        have hadj : (circulantDigraph n S).Adj 0 x :=
          .inr ⟨x.val, hxS, by rw [zero_add, ZMod.natCast_zmod_val]⟩
        exact (hscS.dist_le_of_adj hadj).trans (by omega)
      · obtain ⟨L, hLS, hsum, hlen, _⟩ :=
          exists_list_in_S_of_base hm hℓ hℓm hT (rfl : S = circulantBaseSet m ℓ \ T) x.val hfs2
        have hed := walk_of_list_full (n := n) (S := S) 0 L hLS
        rw [zero_add, hsum, ZMod.natCast_zmod_val] at hed
        have hlen' : (circulantDigraph n S).edist 0 x ≤ (forwardSteps m ℓ x.val : ℕ∞) := by
          simpa [hlen] using hed
        rw [Digraph.dist_def]
        exact ENat.toNat_le_of_le_natCast hlen'
  · rw [min_eq_right hsub_le]
    have hstep : ∀ k : ℕ, (circulantDigraph n S).dist 0 (0 - (k : ZMod n)) ≤ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hadj : (circulantDigraph n S).Adj (0 - (k : ZMod n)) (0 - ((k + 1 : ℕ) : ZMod n)) :=
          .inl (by push_cast; ring)
        have htri := hscS.dist_triangle 0 (0 - (k : ZMod n)) (0 - ((k + 1 : ℕ) : ZMod n))
        have h1 := hscS.dist_le_of_adj hadj
        omega
    have hx_eq : 0 - ((n - x.val : ℕ) : ZMod n) = x := by
      have hxlt := x.val_lt
      rw [zero_sub, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg,
        ZMod.natCast_zmod_val]
    simpa [hx_eq] using hstep (n - x.val)

/-- **Exact odd-jump deletion distance preservation in `D(n, S)`**: for
`T ⊆ circulantSafeOddPool m ℓ` and `S = circulantBaseSet m ℓ \ T`,
`D(n, S).dist u w = D(n, circulantBaseSet m ℓ).dist u w` whenever `(w - u).val ∉ T`. -/
theorem dist_circulant_sdiff_odd {m ℓ a r : ℕ} {T : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (hT : T ⊆ circulantSafeOddPool m ℓ)
    (u w : ZMod (a * (m + 1) + 1 + r)) (hwu : (w - u).val ∉ T) :
    (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T)).dist u w =
      (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist u w := by
  have hiso1 :=
    (circulantShiftIso (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T) (-u)).dist_eq u w
  have hiso2 :=
    (circulantShiftIso (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ) (-u)).dist_eq u w
  simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hiso1 hiso2
  rw [← hiso1, ← hiso2]
  exact dist_circulant_sdiff_odd_zero hm hℓ hℓm ha hℓa hr hT (w - u) hwu

/-- For `k ∈ T ⊆ circulantSafeOddPool m ℓ` (`6 ≤ m`, `2 ≤ ℓ`, `1 ≤ a`),
`D(n, circulantBaseSet m ℓ \ T).dist 0 k = 2` while
`D(n, circulantBaseSet m ℓ).dist 0 k = 1`. -/
theorem dist_circulant_sdiff_odd_of_mem {m ℓ a r : ℕ} {T : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (ha : 1 ≤ a)
    (hT : T ⊆ circulantSafeOddPool m ℓ) {k : ℕ} (hkT : k ∈ T) :
    (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T)).dist 0
        (k : ZMod (a * (m + 1) + 1 + r)) = 2 ∧
      (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist 0
        (k : ZMod (a * (m + 1) + 1 + r)) = 1 := by
  let n := a * (m + 1) + 1 + r
  let S := circulantBaseSet m ℓ \ T
  have hn_ge : m + 2 ≤ n := by dsimp only [n]; nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  have hk := mem_circulantSafeOddPool_iff.mp (hT hkT)
  have hkn : k < n := by omega
  have hval_k : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hkn
  have hk1_mem : k + 1 ∈ S := by
    refine Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, by omega⟩), ?_⟩
    intro hk1T
    exact Nat.not_even_iff_odd.mpr (mem_circulantSafeOddPool_iff.mp (hT hk1T)).2.2 hk.2.2.add_one
  have hscS : (circulantDigraph n S).IsStronglyConnected :=
    isStronglyConnected_circulantDigraph n S
  have hdist_full : (circulantDigraph n (circulantBaseSet m ℓ)).dist 0 (k : ZMod n) = 1 := by
    have hscB := isStronglyConnected_circulantDigraph n (circulantBaseSet m ℓ)
    have hkB : k ∈ circulantBaseSet m ℓ := circulantSafeOddPool_subset_circulantBaseSet m ℓ (hT hkT)
    have hadj : (circulantDigraph n (circulantBaseSet m ℓ)).Adj 0 (k : ZMod n) :=
      .inr ⟨k, hkB, by ring⟩
    have hne : (0 : ZMod n) ≠ (k : ZMod n) := fun h ↦ by
      have hv := congrArg ZMod.val h; rw [ZMod.val_zero, hval_k] at hv; omega
    exact le_antisymm (hscB.dist_le_of_adj hadj) (hscB.dist_pos_of_ne hne)
  have hle2 : (circulantDigraph n S).dist 0 (k : ZMod n) ≤ 2 := by
    have h1 : (circulantDigraph n S).Adj 0 ((k + 1 : ℕ) : ZMod n) :=
      .inr ⟨k + 1, hk1_mem, by ring⟩
    have h2 : (circulantDigraph n S).Adj ((k + 1 : ℕ) : ZMod n) (k : ZMod n) :=
      .inl (by push_cast; ring)
    have htri := hscS.dist_triangle 0 ((k + 1 : ℕ) : ZMod n) (k : ZMod n)
    have d1 := hscS.dist_le_of_adj h1
    have d2 := hscS.dist_le_of_adj h2
    omega
  have hge2 : 2 ≤ (circulantDigraph n S).dist 0 (k : ZMod n) := by
    by_contra hlt
    have hne : (0 : ZMod n) ≠ (k : ZMod n) := fun h ↦ by
      have hv := congrArg ZMod.val h; rw [ZMod.val_zero, hval_k] at hv; omega
    have hpos := hscS.dist_pos_of_ne hne
    have h1 : (circulantDigraph n S).dist 0 (k : ZMod n) = 1 := by omega
    have hadj := (hscS.dist_eq_one_iff.mp h1).1
    rw [circulantDigraph_adj] at hadj
    rcases hadj with heq | ⟨j, hjS, heq⟩
    · have hv : ((k : ZMod n)).val = (-1 : ZMod n).val := by simpa using congrArg ZMod.val heq
      have hneg : (-1 : ZMod n).val = n - 1 := by
        rw [show (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one],
          ZMod.val_natCast_of_lt (by omega)]
      rw [hval_k, hneg] at hv; omega
    · have hjB := Finset.sdiff_subset hjS
      have hjn : j < n := by rw [mem_circulantBaseSet_iff] at hjB; omega
      have hv : ((k : ZMod n)).val = ((j : ZMod n)).val := by simpa using congrArg ZMod.val heq
      rw [hval_k, ZMod.val_natCast_of_lt hjn] at hv
      exact (Finset.mem_sdiff.mp hjS).2 (hv ▸ hkT)
  exact ⟨le_antisymm hle2 hge2, hdist_full⟩

/-- **Exact out-transmission shift under odd-jump deletion**:
`σ⁺_{D(n, base \ T)}(v) = σ⁺_{D(n, base)}(v) + T.card`. -/
theorem outTransmission_circulant_sdiff_odd {m ℓ a r : ℕ} {T : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (hT : T ⊆ circulantSafeOddPool m ℓ) (v : ZMod (a * (m + 1) + 1 + r)) :
    outTransmission (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T)) v =
      outTransmission (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) v +
        T.card := by
  let n := a * (m + 1) + 1 + r
  let S := circulantBaseSet m ℓ \ T
  have hn_ge : m + 2 ≤ n := by dsimp only [n]; nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  rw [outTransmission_eq_of_isVertexTransitive (isVertexTransitive_circulantDigraph n S) v 0,
    outTransmission_eq_of_isVertexTransitive
      (isVertexTransitive_circulantDigraph n (circulantBaseSet m ℓ)) v 0,
    outTransmission_def, outTransmission_def]
  have hT_map : (T.image (fun k : ℕ ↦ (k : ZMod n))).card = T.card := by
    refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ h ↦ ?_
    have hk1 := mem_circulantSafeOddPool_iff.mp (hT hk₁)
    have hk2 := mem_circulantSafeOddPool_iff.mp (hT hk₂)
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  rw [← hT_map]
  let TZ : Finset (ZMod n) := T.image (fun k : ℕ ↦ (k : ZMod n))
  rw [← Finset.sum_sdiff (Finset.subset_univ TZ), ← Finset.sum_sdiff (Finset.subset_univ TZ)]
  have hsdiff_eq : (∑ x ∈ Finset.univ \ TZ, (circulantDigraph n S).dist 0 x) =
      ∑ x ∈ Finset.univ \ TZ, (circulantDigraph n (circulantBaseSet m ℓ)).dist 0 x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_not_T : x.val ∉ T := fun hxT ↦ (Finset.mem_sdiff.mp hx).2
      (Finset.mem_image.mpr ⟨x.val, hxT, ZMod.natCast_zmod_val x⟩)
    exact dist_circulant_sdiff_odd_zero hm hℓ hℓm ha hℓa hr hT x hx_not_T
  have hTZ_diff : (∑ x ∈ TZ, (circulantDigraph n S).dist 0 x) =
      (∑ x ∈ TZ, (circulantDigraph n (circulantBaseSet m ℓ)).dist 0 x) + TZ.card := by
    have hS2 : ∀ x ∈ TZ, (circulantDigraph n S).dist 0 x = 2 := fun x hx ↦ by
      obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hx
      exact (dist_circulant_sdiff_odd_of_mem hm hℓ ha hT hkT).1
    have hB1 : ∀ x ∈ TZ, (circulantDigraph n (circulantBaseSet m ℓ)).dist 0 x = 1 := fun x hx ↦ by
      obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hx
      exact (dist_circulant_sdiff_odd_of_mem hm hℓ ha hT hkT).2
    rw [Finset.sum_congr rfl hS2, Finset.sum_congr rfl hB1, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul]
    omega
  rw [hsdiff_eq, hTZ_diff]
  ring

private lemma walk_deleteVert_down {n : ℕ} [NeZero n] (S : Finset ℕ)
    (u w : {x : ZMod n // x ≠ 0}) (hwu : w.1.val ≤ u.1.val) :
    (deleteVert (circulantDigraph n S) 0).dist u w ≤ u.1.val - w.1.val := by
  have hw1 : 1 ≤ w.1.val := Nat.pos_of_ne_zero fun hz ↦
    w.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
  have hu_lt := u.1.val_lt
  suffices h : ∀ k : ℕ, ∀ hk : w.1.val + k ≤ u.1.val,
      (deleteVert (circulantDigraph n S) 0).edist
        ⟨((w.1.val + k : ℕ) : ZMod n), fun h0 ↦ by
          have hv := ZMod.val_natCast_of_lt (show w.1.val + k < n by omega)
          rw [h0, ZMod.val_zero] at hv; omega⟩ w ≤ k by
    have h0 := h (u.1.val - w.1.val) (by omega)
    have heq : (⟨((w.1.val + (u.1.val - w.1.val) : ℕ) : ZMod n), fun h0 ↦ by
        have hv := ZMod.val_natCast_of_lt (show w.1.val + (u.1.val - w.1.val) < n by omega)
        rw [h0, ZMod.val_zero] at hv; omega⟩ : {x : ZMod n // x ≠ 0}) = u := by
      apply Subtype.ext
      dsimp only
      rw [Nat.add_sub_cancel' hwu, ZMod.natCast_zmod_val]
    rw [heq] at h0
    rw [Digraph.dist_def]
    exact ENat.toNat_le_of_le_natCast h0
  intro k hk
  induction k with
  | zero =>
    have heq : (⟨((w.1.val + 0 : ℕ) : ZMod n), fun h0 ↦ by
        have hv := ZMod.val_natCast_of_lt (show w.1.val + 0 < n by omega)
        rw [h0, ZMod.val_zero] at hv; omega⟩ : {x : ZMod n // x ≠ 0}) = w := by
      apply Subtype.ext; dsimp only; simp
    rw [heq]; simp
  | succ k ih =>
    let xk1 : {x : ZMod n // x ≠ 0} := ⟨((w.1.val + (k + 1) : ℕ) : ZMod n), fun h0 ↦ by
      have hv := ZMod.val_natCast_of_lt (show w.1.val + (k + 1) < n by omega)
      rw [h0, ZMod.val_zero] at hv; omega⟩
    let xk : {x : ZMod n // x ≠ 0} := ⟨((w.1.val + k : ℕ) : ZMod n), fun h0 ↦ by
      have hv := ZMod.val_natCast_of_lt (show w.1.val + k < n by omega)
      rw [h0, ZMod.val_zero] at hv; omega⟩
    have hadj : (deleteVert (circulantDigraph n S) 0).Adj xk1 xk := by
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inl (by simp only [xk1, xk, Nat.cast_add, Nat.cast_one]; ring)
    calc (deleteVert (circulantDigraph n S) 0).edist xk1 w
        ≤ (deleteVert (circulantDigraph n S) 0).edist xk1 xk +
            (deleteVert (circulantDigraph n S) 0).edist xk w :=
            (deleteVert (circulantDigraph n S) 0).edist_triangle xk1 xk w
      _ ≤ 1 + (k : ℕ∞) := add_le_add (Digraph.edist_le_of_adj hadj) (ih (by omega))
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- **Exact vertex-deletion distance preservation under safe odd-jump deletion**: for
`T ⊆ circulantSafeOddPool m ℓ` and `S = circulantBaseSet m ℓ \ T`,
`(deleteVert (D(n, S)) 0).dist u w = (deleteVert (D(n, base)) 0).dist u w` for every `u, w ≠ 0`
whenever `(w - u).val ∉ T`. -/
theorem dist_deleteVert_circulant_sdiff_odd {m ℓ a r : ℕ} {T : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (hT : T ⊆ circulantSafeOddPool m ℓ)
    (u w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0})
    (hwu : (w.1 - u.1).val ∉ T) :
    (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T)) 0).dist u w =
      (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w := by
  let n := a * (m + 1) + 1 + r
  let S := circulantBaseSet m ℓ \ T
  have hn_ge : m + 2 ≤ n := by dsimp only [n]; nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  have hℓ_le_m : ℓ ≤ m := by omega
  have hS_sub : S ⊆ circulantBaseSet m ℓ := Finset.sdiff_subset
  have hS_bounds : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2 := fun k hk ↦ by
    have hkB := hS_sub hk
    rw [mem_circulantBaseSet_iff] at hkB
    omega
  have hS_pos : ∀ k ∈ S, 1 ≤ k := fun k hk ↦ (hS_bounds k hk).1
  have hS_ne : S.Nonempty := ⟨m, Finset.mem_sdiff.mpr
    ⟨mem_circulantBaseSet_iff.mpr (.inr (.inr rfl)), fun hmT ↦ by
      have hp := mem_circulantSafeOddPool_iff.mp (hT hmT); omega⟩⟩
  have hscS : (deleteVert (circulantDigraph n S) 0).IsStronglyConnected :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega) hS_ne hS_bounds 0
  have hle_full : (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).dist u w ≤
      (deleteVert (circulantDigraph n S) 0).dist u w := by
    let φ : (deleteVert (circulantDigraph n S) 0).Hom
        (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0) :=
      { toFun := id
        map_rel' := fun {_ _} h ↦ by
          rw [deleteVert_adj] at h ⊢
          exact circulantDigraph_mono n hS_sub h }
    have he := Digraph.Hom.edist_le φ u w
    have htop := hscS.edist_ne_top u w
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he htop
  refine le_antisymm ?_ hle_full
  have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
    u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
  have hw1 : 1 ≤ w.1.val := Nat.pos_of_ne_zero fun hz ↦
    w.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
  have hult := u.1.val_lt; have hwlt := w.1.val_lt
  rw [dist_deleteVert_circulantBaseSet (by omega) hℓ (.inr (by omega)) ha u w]
  rcases le_or_gt u.1.val w.1.val with huw | hwu_lt
  · rw [dDelBase_def, ite_eq_left_iff.mpr (fun h ↦ absurd huw h)]
    have hwu_val : (w.1 - u.1).val = w.1.val - u.1.val := by
      rw [show w.1 - u.1 = ((w.1.val - u.1.val : ℕ) : ZMod n) by
        rw [Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
        ZMod.val_natCast_of_lt (by omega)]
    rw [hwu_val] at hwu
    rcases Nat.eq_zero_or_pos (w.1.val - u.1.val) with h0 | hpos
    · have huw_eq : u = w := Subtype.ext (ZMod.val_injective n (by omega))
      subst huw_eq; simp
    · have hfs_pos : 1 ≤ forwardSteps m ℓ (w.1.val - u.1.val) :=
        (forwardSteps_pos_iff (by omega) hℓ_le_m).mpr hpos
      rcases eq_or_lt_of_le hfs_pos with hfs1 | hfs2
      · have hxB : w.1.val - u.1.val ∈ circulantBaseSet m ℓ := by
          have hle1 := (forwardSteps_le_iff (by omega) hℓ_le_m (w.1.val - u.1.val) 1).mp (by omega)
          rw [mem_circulantBaseSet_iff]
          rcases hle1 with ⟨_, _⟩ | ⟨_, h1 | ⟨_, _⟩⟩ <;> omega
        have hxS : w.1.val - u.1.val ∈ S := Finset.mem_sdiff.mpr ⟨hxB, hwu⟩
        have hadj : (deleteVert (circulantDigraph n S) 0).Adj u w := by
          rw [deleteVert_adj, circulantDigraph_adj]
          refine .inr ⟨w.1.val - u.1.val, hxS, ?_⟩
          rw [Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        exact (hscS.dist_le_of_adj hadj).trans (by omega)
      · obtain ⟨L, hLS, hsum, hlen, _⟩ :=
          exists_list_in_S_of_base hm hℓ hℓm hT (rfl : S = circulantBaseSet m ℓ \ T)
            (w.1.val - u.1.val) hfs2
        have hlt_len : u.1.val + L.sum < n := by omega
        have hed := walk_of_list_deleteVert hS_pos u L hLS hlt_len
        have hdst_val : u.1 + (L.sum : ZMod n) = w.1 := by
          rw [hsum, Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        have hdst : (⟨u.1 + (L.sum : ZMod n), by
            intro h0
            rw [hdst_val] at h0
            exact w.2 h0⟩ : {x : ZMod n // x ≠ 0}) = w := Subtype.ext hdst_val
        rw [hdst, hlen] at hed
        rw [Digraph.dist_def]
        exact ENat.toNat_le_of_le_natCast hed
  · rw [dDelBase_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rcases le_total (u.1.val - w.1.val) (wrapCostBase m ℓ n u.1.val w.1.val) with hlin | hwrap
    · rw [min_eq_left hlin]
      exact walk_deleteVert_down S u w (by omega)
    · rw [min_eq_right hwrap]
      have hwu_val : (w.1 - u.1).val = n + w.1.val - u.1.val := by
        rw [show w.1 - u.1 = ((n + w.1.val - u.1.val : ℕ) : ZMod n) by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
          ZMod.val_natCast_of_lt (by omega)]
      have hwc_pos : 1 ≤ wrapCostBase m ℓ n u.1.val w.1.val :=
        wrapCostBase_pos (by omega) hℓ_le_m (by omega)
      have hfs_pos : 1 ≤ forwardSteps m ℓ (n + w.1.val - u.1.val) :=
        (forwardSteps_pos_iff (by omega) hℓ_le_m).mpr (by omega)
      have hfs_le_wc : forwardSteps m ℓ (n + w.1.val - u.1.val) ≤
          wrapCostBase m ℓ n u.1.val w.1.val := by
        rw [wrapCostBase_def]; omega
      rcases eq_or_lt_of_le hfs_pos with hfs1 | hfs2
      · have hle1 := (forwardSteps_le_iff (by omega) hℓ_le_m (n + w.1.val - u.1.val) 1).mp
          (by omega)
        have hxB : n + w.1.val - u.1.val ∈ circulantBaseSet m ℓ := by
          rw [mem_circulantBaseSet_iff]
          rcases hle1 with ⟨_, _⟩ | ⟨_, h1 | ⟨_, _⟩⟩ <;> omega
        have hxS : n + w.1.val - u.1.val ∈ S := Finset.mem_sdiff.mpr ⟨hxB, hwu_val ▸ hwu⟩
        have hadj : (deleteVert (circulantDigraph n S) 0).Adj u w := by
          rw [deleteVert_adj, circulantDigraph_adj]
          refine .inr ⟨n + w.1.val - u.1.val, hxS, ?_⟩
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        exact (hscS.dist_le_of_adj hadj).trans (by omega)
      · obtain ⟨L, hLS, hsum, hlen, hcase⟩ :=
          exists_list_in_S_of_base hm hℓ hℓm hT (rfl : S = circulantBaseSet m ℓ \ T)
            (n + w.1.val - u.1.val) hfs2
        have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ hS_pos x (hLS x hx)
        let N := n - u.1.val
        have hN_pos : 0 < N := by dsimp only [N]; omega
        have hN_lt : N < L.sum := by rw [hsum]; dsimp only [N]; omega
        rcases hcase with hdist | hall_top
        · obtain ⟨L', hperm, havoid⟩ := exists_perm_avoid_target hL_pos hdist hN_pos hN_lt
          have hed := walk_of_list_deleteVert_wrap u w L'
            (fun s hs ↦ hLS s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hsum) havoid
          rw [hperm.length_eq, hlen] at hed
          rw [Digraph.dist_def]
          exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc
        · by_cases hhit : ∃ i ≤ L.length, (L.take i).sum = N
          · obtain ⟨i, hi_le, hi_eq⟩ := hhit
            have hi_lt : i < L.length := by
              rcases eq_or_lt_of_le hi_le with rfl | hlt
              · rw [List.take_length] at hi_eq; omega
              · exact hlt
            have hi_pos : 1 ≤ i := by
              rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpi
              · simp at hi_eq; omega
              · exact hpi
            have hconst_sum : ∀ (M : List ℕ) (c : ℕ), (∀ s ∈ M, s = c) → M.sum = M.length * c :=
              fun M c hc ↦ by
                induction M with
                | nil => simp
                | cons s R ih =>
                  simp [hc s (by simp), ih fun t ht ↦ hc t (by simp [ht]), Nat.succ_mul]
                  ring
            have hconst_take : ∀ (M : List ℕ) (c : ℕ), (∀ s ∈ M, s = c) →
                ∀ j ≤ M.length, (M.take j).sum = j * c := fun M c hc j hj ↦ by
              induction M generalizing j with
              | nil => simp only [List.length_nil, Nat.le_zero] at hj; subst hj; simp
              | cons s R ih =>
                cases j with
                | zero => simp
                | succ j =>
                  have hR : ∀ t ∈ R, t = c := fun t ht ↦ hc t (by simp [ht])
                  have ih' := ih hR j (Nat.le_of_succ_le_succ hj)
                  simp only [List.take_succ_cons, List.sum_cons, hc s (by simp)]
                  rw [ih']; ring
            by_cases hall_m : ∀ s ∈ L, s = m
            · have hsum_m : L.sum = L.length * m := hconst_sum L m hall_m
              have hN_eq : N = i * m := by rw [← hi_eq, hconst_take L m hall_m i hi_le]
              have hdvdA : m ∣ N := ⟨i, by rw [hN_eq]; ring⟩
              have hdvdB : m ∣ w.1.val := by
                have heq : N + w.1.val = L.length * m := by
                  rw [← hsum_m, hsum]; dsimp only [N]; omega
                exact (Nat.dvd_add_right hdvdA).mp ⟨L.length, by rw [heq]; ring⟩
              have hwc_eq : wrapCostBase m ℓ n u.1.val w.1.val =
                  forwardSteps m ℓ (n + w.1.val - u.1.val) + 1 := by
                have hP1 : m ∣ (n - u.1.val) ∧ m ∣ w.1.val := ⟨hdvdA, hdvdB⟩
                have hnotP2 : ¬ (3 ≤ ℓ ∧ (m - 1) ∣ (n - u.1.val) ∧ (m - 1) ∣ w.1.val ∧
                    (n - u.1.val) / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1) := by
                  rintro ⟨hℓ3, ⟨c, hc⟩, ⟨d, hd⟩, hle_cd⟩
                  have hc1 : 1 ≤ c := by
                    rcases c with _ | c
                    · simp at hc; omega
                    · omega
                  have hd1 : 1 ≤ d := by rcases d with _ | d <;> omega
                  rw [hc, mul_comm (m - 1) c, Nat.mul_div_cancel _ (by omega),
                    hd, mul_comm (m - 1) d, Nat.mul_div_cancel _ (by omega)] at hle_cd
                  have hsum_m1 : n + w.1.val - u.1.val = (c + d) * (m - 1) := by
                    have : (n - u.1.val) + w.1.val = n + w.1.val - u.1.val := by omega
                    rw [← this, hc, hd]; ring
                  have hmul_eq : (c + d) * (m - 1) = L.length * m := by
                    rw [← hsum_m1, ← hsum, hsum_m]
                  have hcd_m : (c + d) * m = L.length * m + (c + d) := by
                    have h1 : (c + d) ≤ (c + d) * m :=
                      Nat.le_mul_of_pos_right (c + d) (by omega)
                    have h2 : (c + d) * (m - 1) = (c + d) * m - (c + d) := Nat.mul_sub_one _ _
                    omega
                  have hdvd_cd : m ∣ c + d :=
                    (Nat.dvd_add_right ⟨L.length, mul_comm L.length m⟩).mp
                      ⟨c + d, by rw [← hcd_m, mul_comm]⟩
                  exact absurd (Nat.le_of_dvd (by omega) hdvd_cd) (by omega)
                simp only [wrapCostBase_def, hP1, and_self, ↓reduceIte, hnotP2]
              rw [hwc_eq, ← hlen]
              obtain ⟨x₁, hx₁S, x₂, hx₂S, hxsum, _, hxlt⟩ :=
                half_decomposition_m hm hℓ hℓm hT (rfl : S = circulantBaseSet m ℓ \ T)
              cases L with
              | nil => simp at hi_lt
              | cons c R =>
                have hc : c = m := hall_m c (by simp)
                let L' := x₁ :: x₂ :: R
                have hL'S : ∀ s ∈ L', s ∈ S := fun s hs ↦ by
                  simp only [L', List.mem_cons] at hs
                  rcases hs with rfl | rfl | hsR
                  · exact hx₁S
                  · exact hx₂S
                  · exact hLS s (by simp [hsR])
                have hL'pos : ∀ s ∈ L', 1 ≤ s := fun s hs ↦ hS_pos s (hL'S s hs)
                have hL'sum : L'.sum = n + w.1.val - u.1.val := by
                  simp only [L', List.sum_cons] at hsum ⊢; omega
                have hL'len : L'.length = (c :: R).length + 1 := by simp [L']
                have hN_lt' : N < L'.sum := by rw [hL'sum]; dsimp only [N]; omega
                obtain ⟨L'', hperm, havoid⟩ :=
                  exists_perm_avoid_target hL'pos
                    ⟨x₁, by simp [L'], x₂, by simp [L'], hxlt⟩ hN_pos hN_lt'
                have hed := walk_of_list_deleteVert_wrap u w L''
                  (fun s hs ↦ hL'S s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hL'sum) havoid
                rw [hperm.length_eq, hL'len] at hed
                rw [Digraph.dist_def]
                exact ENat.toNat_le_of_le_natCast hed
            · push Not at hall_m
              obtain ⟨s₀, hs₀L, hs₀_ne⟩ := hall_m
              have hs₀_eq : s₀ = m - 1 := (hall_top s₀ hs₀L).resolve_left hs₀_ne
              have hs₀_mem : m - 1 ∈ L := hs₀_eq ▸ hs₀L
              by_cases hall_m1 : ∀ s ∈ L, s = m - 1
              · have hsum_m1 : L.sum = L.length * (m - 1) := hconst_sum L (m - 1) hall_m1
                have hN_eq : N = i * (m - 1) := by
                  rw [← hi_eq, hconst_take L (m - 1) hall_m1 i hi_le]
                have hdvdA : (m - 1) ∣ N := ⟨i, by rw [hN_eq]; ring⟩
                have hdvdB : (m - 1) ∣ w.1.val := by
                  have heq : N + w.1.val = L.length * (m - 1) := by
                    rw [← hsum_m1, hsum]; dsimp only [N]; omega
                  exact (Nat.dvd_add_right hdvdA).mp ⟨L.length, by rw [heq]; ring⟩
                have hdiv_sum : N / (m - 1) + w.1.val / (m - 1) = L.length := by
                  have heq : N + w.1.val = L.length * (m - 1) := by
                    rw [← hsum_m1, hsum]; dsimp only [N]; omega
                  obtain ⟨b, hb⟩ := hdvdB
                  rw [hN_eq, Nat.mul_div_cancel _ (by omega),
                    hb, mul_comm (m - 1) b, Nat.mul_div_cancel _ (by omega)]
                  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m - 1) (by
                    calc (i + b) * (m - 1) = i * (m - 1) + (m - 1) * b := by ring
                      _ = L.length * (m - 1) := by rw [← hN_eq, ← hb, heq])
                by_cases hgap_case : 3 ≤ ℓ ∧ L.length ≤ ℓ - 1
                · have hP2 : 3 ≤ ℓ ∧ (m - 1) ∣ N ∧ (m - 1) ∣ w.1.val ∧
                      N / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1 :=
                    ⟨hgap_case.1, hdvdA, hdvdB, by omega⟩
                  have hwc_eq : wrapCostBase m ℓ n u.1.val w.1.val =
                      forwardSteps m ℓ (n + w.1.val - u.1.val) + 1 := by
                    have hnotP1 : ¬ (m ∣ N ∧ m ∣ w.1.val) := by
                      rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
                      have hc1 : 1 ≤ c := by rcases c with _ | c <;> omega
                      have hd1 : 1 ≤ d := by rcases d with _ | d <;> omega
                      have hsum_m : n + w.1.val - u.1.val = (c + d) * m := by
                        have : N + w.1.val = n + w.1.val - u.1.val := by dsimp only [N]; omega
                        rw [← this, hc, hd]; ring
                      have hmul_eq : L.length * (m - 1) = (c + d) * m := by
                        rw [← hsum_m1, hsum, hsum_m]
                      have hlen_m : L.length * m = (c + d) * m + L.length := by
                        have h1 : L.length ≤ L.length * m :=
                          Nat.le_mul_of_pos_right L.length (by omega)
                        have h2 : L.length * (m - 1) = L.length * m - L.length :=
                          Nat.mul_sub_one _ _
                        omega
                      have hdvd_len : m ∣ L.length :=
                        (Nat.dvd_add_right ⟨c + d, mul_comm (c + d) m⟩).mp
                          ⟨L.length, by rw [← hlen_m, mul_comm]⟩
                      exact absurd (Nat.le_of_dvd (by omega) hdvd_len) (by omega)
                    have hnotP1' : ¬ (m ∣ (n - u.1.val) ∧ m ∣ w.1.val) := hnotP1
                    have hP2' : 3 ≤ ℓ ∧ (m - 1) ∣ (n - u.1.val) ∧ (m - 1) ∣ w.1.val ∧
                        (n - u.1.val) / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1 := hP2
                    change forwardSteps m ℓ (n + w.1.val - u.1.val) +
                        (if m ∣ (n - u.1.val) ∧ m ∣ w.1.val then 1 else 0) +
                        (if 3 ≤ ℓ ∧ (m - 1) ∣ (n - u.1.val) ∧ (m - 1) ∣ w.1.val ∧
                          (n - u.1.val) / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1 then 1 else 0) =
                      forwardSteps m ℓ (n + w.1.val - u.1.val) + 1
                    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotP1'),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hP2' h), add_zero]
                  rw [hwc_eq, ← hlen]
                  obtain ⟨y₁, hy₁S, y₂, hy₂S, hysum, _, hylt⟩ :=
                    half_decomposition_m_sub_one hm hgap_case.1 hℓm hT
                      (rfl : S = circulantBaseSet m ℓ \ T)
                  cases L with
                  | nil => simp at hi_lt
                  | cons c R =>
                    have hc : c = m - 1 := hall_m1 c (by simp)
                    let L' := y₁ :: y₂ :: R
                    have hL'S : ∀ s ∈ L', s ∈ S := fun s hs ↦ by
                      simp only [L', List.mem_cons] at hs
                      rcases hs with rfl | rfl | hsR
                      · exact hy₁S
                      · exact hy₂S
                      · exact hLS s (by simp [hsR])
                    have hL'pos : ∀ s ∈ L', 1 ≤ s := fun s hs ↦ hS_pos s (hL'S s hs)
                    have hL'sum : L'.sum = n + w.1.val - u.1.val := by
                      simp only [L', List.sum_cons] at hsum ⊢; omega
                    have hL'len : L'.length = (c :: R).length + 1 := by simp [L']
                    have hN_lt' : N < L'.sum := by rw [hL'sum]; dsimp only [N]; omega
                    obtain ⟨L'', hperm, havoid⟩ :=
                      exists_perm_avoid_target hL'pos
                        ⟨y₁, by simp [L'], y₂, by simp [L'], hylt⟩ hN_pos hN_lt'
                    have hed := walk_of_list_deleteVert_wrap u w L''
                      (fun s hs ↦ hL'S s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hL'sum) havoid
                    rw [hperm.length_eq, hL'len] at hed
                    rw [Digraph.dist_def]
                    exact ENat.toNat_le_of_le_natCast hed
                · have hℓ_le_len : ℓ ≤ L.length := by
                    rcases eq_or_lt_of_le hℓ with rfl | hℓ3
                    · omega
                    · by_contra hlt; exact hgap_case ⟨hℓ3, by omega⟩
                  let R := List.replicate (L.length - ℓ) (m - 1)
                  let L' := (m - ℓ) :: List.replicate (ℓ - 1) m ++ R
                  have hmℓ_S : m - ℓ ∈ S := by
                    refine Finset.mem_sdiff.mpr
                      ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, le_rfl⟩), fun hT' ↦ ?_⟩
                    have hp := mem_circulantSafeOddPool_iff.mp (hT hT'); omega
                  have hm_S : m ∈ S := Finset.mem_sdiff.mpr
                    ⟨mem_circulantBaseSet_iff.mpr (.inr (.inr rfl)), fun hT' ↦ by
                      have hp := mem_circulantSafeOddPool_iff.mp (hT hT'); omega⟩
                  have hm1_S : m - 1 ∈ S := Finset.mem_sdiff.mpr
                    ⟨mem_circulantBaseSet_iff.mpr (.inr (.inl rfl)), fun hT' ↦ by
                      have hp := mem_circulantSafeOddPool_iff.mp (hT hT'); omega⟩
                  have hL'S : ∀ s ∈ L', s ∈ S := fun s hs ↦ by
                    simp only [L', R, List.mem_cons, List.mem_append, List.mem_replicate] at hs
                    rcases hs with h1 | h2
                    · rcases h1 with rfl | ⟨_, rfl⟩
                      · exact hmℓ_S
                      · exact hm_S
                    · rcases h2 with ⟨_, rfl⟩
                      exact hm1_S
                  have hL'sum : L'.sum = n + w.1.val - u.1.val := by
                    have hrepl_sum : ∀ k c : ℕ, (List.replicate k c).sum = k * c := fun k c ↦ by
                      simp [List.sum_replicate, smul_eq_mul]
                    simp only [L', R, List.sum_cons, List.sum_append, hrepl_sum]
                    have heq_mul : (m - ℓ) + (ℓ - 1) * m + (L.length - ℓ) * (m - 1) =
                        L.length * (m - 1) := by
                      have h1 : (ℓ - 1) * m + m = ℓ * m := calc
                        (ℓ - 1) * m + m = (ℓ - 1 + 1) * m := by ring
                        _ = ℓ * m := by rw [Nat.sub_add_cancel (by omega)]
                      have h2 : ℓ * (m - 1) = ℓ * m - ℓ := Nat.mul_sub_one ℓ m
                      have h3 : (L.length - ℓ) * (m - 1) + ℓ * (m - 1) = L.length * (m - 1) := by
                        rw [← Nat.add_mul, Nat.sub_add_cancel hℓ_le_len]
                      have hm_le_ℓm : m ≤ ℓ * m := Nat.le_mul_of_pos_left m (by omega)
                      omega
                    rw [heq_mul, ← hsum_m1, hsum]
                  have hL'len : L'.length = L.length := by
                    simp [L', R]; omega
                  have hL'dist : ∃ x ∈ L', ∃ y ∈ L', x < y := by
                    refine ⟨m - ℓ, by simp [L'], m, ?_, by omega⟩
                    simp only [L', List.mem_cons, List.mem_append, List.mem_replicate]
                    exact .inl (.inr ⟨by omega, trivial⟩)
                  have hN_lt' : N < L'.sum := by rw [hL'sum]; dsimp only [N]; omega
                  obtain ⟨L'', hperm, havoid⟩ :=
                    exists_perm_avoid_target (fun s hs ↦ hS_pos s (hL'S s hs)) hL'dist hN_pos hN_lt'
                  have hed := walk_of_list_deleteVert_wrap u w L''
                    (fun s hs ↦ hL'S s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hL'sum) havoid
                  rw [hperm.length_eq, hL'len, hlen] at hed
                  rw [Digraph.dist_def]
                  exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc
              · push Not at hall_m1
                obtain ⟨s₁, hs₁L, hs₁_ne⟩ := hall_m1
                have hs₁_eq : s₁ = m := (hall_top s₁ hs₁L).resolve_right hs₁_ne
                have hs₁_mem : m ∈ L := hs₁_eq ▸ hs₁L
                obtain ⟨L'', hperm, havoid⟩ :=
                  exists_perm_avoid_target hL_pos
                    ⟨m - 1, hs₀_mem, m, hs₁_mem, by omega⟩ hN_pos hN_lt
                have hed := walk_of_list_deleteVert_wrap u w L''
                  (fun s hs ↦ hLS s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hsum) havoid
                rw [hperm.length_eq, hlen] at hed
                rw [Digraph.dist_def]
                exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc
          · push Not at hhit
            have hed := walk_of_list_deleteVert_wrap u w L hLS hsum hhit
            rw [hlen] at hed
            rw [Digraph.dist_def]
            exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc

/-- For `k ∈ T ⊆ circulantSafeOddPool m ℓ` and `u, w ≠ 0` with `w.1 - u.1 = k`,
both `D(n, S)` and `D(n, S) \ 0` have distance `2` (vs `1` in `D(n, base)` and `D(n, base) \ 0`),
so the vertex-deletion detour `d_{D \ 0}(u, w) - d_D(u, w)` equals `0` in both digraphs! -/
theorem dist_deleteVert_circulant_sdiff_odd_of_mem {m ℓ a r : ℕ} {T : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (ha : 1 ≤ a)
    (hT : T ⊆ circulantSafeOddPool m ℓ)
    (u w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0})
    {k : ℕ} (hkT : k ∈ T) (hsub : w.1 - u.1 = (k : ZMod (a * (m + 1) + 1 + r))) :
    (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T)) 0).dist u w =
        2 ∧
      (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w =
        1 := by
  let n := a * (m + 1) + 1 + r
  let S := circulantBaseSet m ℓ \ T
  have hn_ge : m + 2 ≤ n := by dsimp only [n]; nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  have hk := mem_circulantSafeOddPool_iff.mp (hT hkT)
  have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
    u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
  have hw1 : 1 ≤ w.1.val := Nat.pos_of_ne_zero fun hz ↦
    w.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
  have hult := u.1.val_lt; have hwlt := w.1.val_lt
  have hS_sub : S ⊆ circulantBaseSet m ℓ := Finset.sdiff_subset
  have hS_bounds : ∀ j ∈ S, 1 ≤ j ∧ j ≤ n - 2 := fun j hj ↦ by
    have hjB := hS_sub hj
    rw [mem_circulantBaseSet_iff] at hjB
    omega
  have hS_ne : S.Nonempty := ⟨m, Finset.mem_sdiff.mpr
    ⟨mem_circulantBaseSet_iff.mpr (.inr (.inr rfl)), fun hmT ↦ by
      have hp := mem_circulantSafeOddPool_iff.mp (hT hmT); omega⟩⟩
  have hscS : (deleteVert (circulantDigraph n S) 0).IsStronglyConnected :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega) hS_ne hS_bounds 0
  have hB_bounds : ∀ j ∈ circulantBaseSet m ℓ, 1 ≤ j ∧ j ≤ n - 2 := fun j hj ↦ by
    rw [mem_circulantBaseSet_iff] at hj; omega
  have hscB : (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).IsStronglyConnected :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega)
      ⟨m, mem_circulantBaseSet_iff.mpr (.inr (.inr rfl))⟩ hB_bounds 0
  have hdist_full : (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).dist u w = 1 := by
    have hkB : k ∈ circulantBaseSet m ℓ := circulantSafeOddPool_subset_circulantBaseSet m ℓ (hT hkT)
    have hadj : (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).Adj u w := by
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inr ⟨k, hkB, by linear_combination hsub⟩
    have hne : u ≠ w := fun heq ↦ by
      subst heq
      rw [sub_self] at hsub
      have hv := congrArg ZMod.val hsub.symm
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    exact le_antisymm (hscB.dist_le_of_adj hadj) (hscB.dist_pos_of_ne hne)
  have hge2 : 2 ≤ (deleteVert (circulantDigraph n S) 0).dist u w := by
    have hd_full : (circulantDigraph n S).dist u.1 w.1 = 2 := by
      have hsh := (circulantShiftIso n S (-u.1)).dist_eq u.1 w.1
      simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh
      rw [← hsh, hsub]
      exact (dist_circulant_sdiff_odd_of_mem hm hℓ ha hT hkT).1
    have hmono := dist_le_dist_deleteVert hscS u w
    omega
  have hk1_mem : k + 1 ∈ S := by
    refine Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, by omega⟩), ?_⟩
    intro hk1T
    exact Nat.not_even_iff_odd.mpr (mem_circulantSafeOddPool_iff.mp (hT hk1T)).2.2 hk.2.2.add_one
  have hle2 : (deleteVert (circulantDigraph n S) 0).dist u w ≤ 2 := by
    by_cases hw_top : w.1 + 1 ≠ 0
    · let mid : {x : ZMod n // x ≠ 0} := ⟨w.1 + 1, hw_top⟩
      have h1 : (deleteVert (circulantDigraph n S) 0).Adj u mid := by
        rw [deleteVert_adj, circulantDigraph_adj]
        refine .inr ⟨k + 1, hk1_mem, ?_⟩
        simp only [mid, Nat.cast_add, Nat.cast_one]
        linear_combination hsub
      have h2 : (deleteVert (circulantDigraph n S) 0).Adj mid w := by
        rw [deleteVert_adj, circulantDigraph_adj]; left
        simp only [mid]; ring
      have htri := hscS.dist_triangle u mid w
      have d1 := hscS.dist_le_of_adj h1
      have d2 := hscS.dist_le_of_adj h2
      omega
    · push Not at hw_top
      have hu_bot : u.1 - 1 ≠ 0 := by
        intro hu0
        have hw_eq : w.1 = -1 := by linear_combination hw_top
        have hu_eq : u.1 = 1 := by linear_combination hu0
        have hdiff : ((k + 2 : ℕ) : ZMod n) = 0 := by
          push_cast
          linear_combination -hsub + hw_eq - hu_eq
        have hdvd : n ∣ k + 2 := (ZMod.natCast_eq_zero_iff (k + 2) n).mp hdiff
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      let mid : {x : ZMod n // x ≠ 0} := ⟨u.1 - 1, hu_bot⟩
      have h1 : (deleteVert (circulantDigraph n S) 0).Adj u mid := by
        rw [deleteVert_adj, circulantDigraph_adj]; exact .inl rfl
      have h2 : (deleteVert (circulantDigraph n S) 0).Adj mid w := by
        rw [deleteVert_adj, circulantDigraph_adj]
        refine .inr ⟨k + 1, hk1_mem, ?_⟩
        simp only [mid, Nat.cast_add, Nat.cast_one]
        linear_combination hsub
      have htri := hscS.dist_triangle u mid w
      have d1 := hscS.dist_le_of_adj h1
      have d2 := hscS.dist_le_of_adj h2
      omega
  exact ⟨le_antisymm hle2 hge2, hdist_full⟩

/-- **Exact Wiener difference law under odd-jump pruning**:
for `T ⊆ circulantSafeOddPool m ℓ` and `S = circulantBaseSet m ℓ \ T`,
`W(D(n, S)) - W(D(n, S) \ v) = W(D(n, base)) - W(D(n, base) \ v) + 2 * T.card`. -/
theorem totalDist_sub_deleteVert_circulant_sdiff_odd {m ℓ a r : ℕ} {T : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (hT : T ⊆ circulantSafeOddPool m ℓ) (v : ZMod (a * (m + 1) + 1 + r)) :
    (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ \ T)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r)
          (circulantBaseSet m ℓ \ T)) v) : ℤ) =
      (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r)
          (circulantBaseSet m ℓ)) v) : ℤ) + 2 * (T.card : ℤ) := by
  let n := a * (m + 1) + 1 + r
  let S := circulantBaseSet m ℓ \ T
  have hn_ge : m + 2 ≤ n := by dsimp only [n]; nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  have hvtS := isVertexTransitive_circulantDigraph n S
  have hvtB := isVertexTransitive_circulantDigraph n (circulantBaseSet m ℓ)
  rw [totalDist_deleteVert_eq_of_isVertexTransitive hvtS v 0,
    totalDist_deleteVert_eq_of_isVertexTransitive hvtB v 0,
    totalDist_sub_totalDist_deleteVert_of_isVertexTransitive hvtS 0,
    totalDist_sub_totalDist_deleteVert_of_isVertexTransitive hvtB 0,
    outTransmission_circulant_sdiff_odd hm hℓ hℓm ha hℓa hr hT 0]
  have hdet_eq : ∀ u w : {x : ZMod n // x ≠ 0},
      (((deleteVert (circulantDigraph n S) 0).dist u w : ℤ) -
        ((circulantDigraph n S).dist u.1 w.1 : ℤ)) =
      (((deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).dist u w : ℤ) -
        ((circulantDigraph n (circulantBaseSet m ℓ)).dist u.1 w.1 : ℤ)) := by
    intro u w
    by_cases hmem : (w.1 - u.1).val ∈ T
    · obtain ⟨hdelS, hdelB⟩ := dist_deleteVert_circulant_sdiff_odd_of_mem hm hℓ ha hT
        u w hmem (ZMod.natCast_zmod_val (w.1 - u.1)).symm
      have hdS : (circulantDigraph n S).dist u.1 w.1 = 2 := by
        have hsh := (circulantShiftIso n S (-u.1)).dist_eq u.1 w.1
        simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh
        rw [← hsh, ← ZMod.natCast_zmod_val (w.1 - u.1)]
        exact (dist_circulant_sdiff_odd_of_mem hm hℓ ha hT hmem).1
      have hdB : (circulantDigraph n (circulantBaseSet m ℓ)).dist u.1 w.1 = 1 := by
        have hsh := (circulantShiftIso n (circulantBaseSet m ℓ) (-u.1)).dist_eq u.1 w.1
        simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh
        rw [← hsh, ← ZMod.natCast_zmod_val (w.1 - u.1)]
        exact (dist_circulant_sdiff_odd_of_mem hm hℓ ha hT hmem).2
      rw [hdelS, hdelB, hdS, hdB]
      norm_num
    · rw [dist_deleteVert_circulant_sdiff_odd hm hℓ hℓm ha hℓa hr hT u w hmem,
        dist_circulant_sdiff_odd hm hℓ hℓm ha hℓa hr hT u.1 w.1 hmem]
  have hsum_eq : (∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
        (((deleteVert (circulantDigraph n S) 0).dist u w : ℤ) -
          ((circulantDigraph n S).dist u.1 w.1 : ℤ))) =
      ∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
        (((deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).dist u w : ℤ) -
          ((circulantDigraph n (circulantBaseSet m ℓ)).dist u.1 w.1 : ℤ)) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ hdet_eq u w
  rw [hsum_eq]
  push_cast
  ring

end OddJumpDeletion

/-! ### Section 2: Parity Adjustment and Abundance of `z`-Šoltés' Digraphs -/

section MainTheoremAndCorollaries

private lemma choose_two_succ (ℓ : ℕ) : (ℓ + 1).choose 2 = ℓ.choose 2 + ℓ := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_ge_of_sqrt (m : ℕ) :
    9 * m < (Nat.sqrt (18 * m) + 2).choose 2 := by
  let k := Nat.sqrt (18 * m)
  have hsq : 18 * m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (18 * m)
  have hk2 : 2 * ((k + 2).choose 2) = (k + 2) * (k + 1) := by
    rw [Nat.choose_two_right]
    have hd : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(t + 1) * (2 * t + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 3) * (t + 1), by rw [ht]; ring⟩
    exact Nat.mul_div_cancel' hd
  have hlt : (k + 1) * (k + 1) < (k + 2) * (k + 1) := by nlinarith
  have hlt2 : 18 * m < 2 * ((k + 2).choose 2) := by linarith
  dsimp only [k] at hlt2
  omega

private lemma sqrt_18m_bound {m : ℕ} (hm : 1000 ≤ m) :
    7 * (Nat.sqrt (18 * m) + 3) ≤ m - 5 := by
  have hsq : Nat.sqrt (18 * m) * Nat.sqrt (18 * m) ≤ 18 * m := Nat.sqrt_le (18 * m)
  by_contra hlt
  have hgt : m - 26 < 7 * Nat.sqrt (18 * m) := by omega
  have hge : m - 25 ≤ 7 * Nat.sqrt (18 * m) := by omega
  have hsq1 : (m - 25) * (m - 25) ≤ 49 * (Nat.sqrt (18 * m) * Nat.sqrt (18 * m)) := by
    have : (7 * Nat.sqrt (18 * m)) * (7 * Nat.sqrt (18 * m)) =
        49 * (Nat.sqrt (18 * m) * Nat.sqrt (18 * m)) := by ring
    nlinarith
  have hsq2 : (m - 25) * (m - 25) ≤ 882 * m := by nlinarith
  have hsq2_z : (((m - 25) * (m - 25) : ℕ) : ℤ) ≤ 882 * (m : ℤ) := by exact_mod_cast hsq2
  have hm_ge : ((m - 25 : ℕ) : ℤ) * ((m - 25 : ℕ) : ℤ) = (m : ℤ) * m - 50 * m + 625 := by
    zify [show 25 ≤ m by omega]; ring
  have hsq2_z' : ((m - 25 : ℕ) : ℤ) * ((m - 25 : ℕ) : ℤ) ≤ 882 * (m : ℤ) := by
    simpa [Nat.cast_mul] using hsq2_z
  have hm_z : (1000 : ℤ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- **Gapped circulant parity adjustment**:
for any `z : ℤ` and any `m ≥ 1000` with `2 * |z| < 5 m² + 47 m - 6` and
`2 * |z| ≤ 7 m² - 65 m + 8`, there exist `r ≤ m` and `ℓ` (`2 ≤ ℓ ≤ Nat.sqrt (18 * m) + 2`,
so `2 * ℓ ≤ m - 3`) such that
`D = circulantDigraph ((6m - 1)(m + 1) + 1 + r) (circulantBaseSet m ℓ)`
satisfies `z - 3 * ℓ ≤ W(D) - W(D \ v) ≤ z` and `2 ∣ (z - (W(D) - W(D \ v)))`. -/
theorem exists_circulant_gap_even_near_z {z : ℤ} {m : ℕ} (hm : 1000 ≤ m)
    (hmz_bot : 2 * |z| < 5 * (m : ℤ) ^ 2 + 47 * m - 6)
    (hmz_top : 2 * |z| ≤ 7 * (m : ℤ) ^ 2 - 65 * m + 8) :
    ∃ r ≤ m, ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ Nat.sqrt (18 * m) + 2 ∧
      ∀ v : ZMod ((6 * m - 1) * (m + 1) + 1 + r),
        let diff : ℤ :=
          (totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r)
            (circulantBaseSet m ℓ)) : ℤ) -
          (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r)
            (circulantBaseSet m ℓ)) v) : ℤ)
        z - 3 * (ℓ : ℤ) ≤ diff ∧ diff ≤ z ∧ 2 ∣ (z - diff) := by
  obtain ⟨r, hrm, hr_bounds⟩ := exists_circulant_Icc_near_z (by omega : 4 ≤ m) hmz_bot hmz_top
  let n := (6 * m - 1) * (m + 1) + 1 + r
  let g0 : ℤ :=
    (totalDist (circulantDigraph n (Finset.Icc 1 m)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph n (Finset.Icc 1 m)) 0) : ℤ)
  obtain ⟨hg_lo, hg_hi⟩ := hr_bounds 0
  have hg_lo' : z - 9 * (m : ℤ) ≤ g0 := hg_lo
  have hg_hi' : g0 ≤ z - 3 := hg_hi
  let L := Nat.sqrt (18 * m) + 3
  have hsqrt_le : 7 * (Nat.sqrt (18 * m) + 3) ≤ m - 5 := sqrt_18m_bound hm
  have hL_bound : 2 * L ≤ m - 3 := by dsimp only [L]; omega
  let f : ℕ → ℤ := fun ℓ ↦ g0 + (((ℓ - 1).choose 2 : ℕ) : ℤ)
  have hf_val : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ L →
      ∀ v : ZMod n,
        (totalDist (circulantDigraph n (circulantBaseSet m ℓ)) : ℤ) -
          (totalDist (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) v) : ℤ) =
        f ℓ := fun ℓ hℓ2 hℓL v ↦ by
    have hvt := isVertexTransitive_circulantDigraph n (circulantBaseSet m ℓ)
    rw [totalDist_deleteVert_eq_of_isVertexTransitive hvt v 0]
    exact totalDist_sub_deleteVert_circulantBaseSet (m := m) (ℓ := ℓ) (a := 6 * m - 1)
      (r := r) (by omega) hℓ2 (.inr (by omega)) (by omega) (by omega) hrm 0
  have hf2 : f 2 ≤ z := by dsimp only [f]; norm_num; omega
  have hfL : z < f L := by
    dsimp only [f, L]
    have hch := choose_two_ge_of_sqrt m
    have hch_z : 9 * (m : ℤ) < (((Nat.sqrt (18 * m) + 2).choose 2 : ℕ) : ℤ) := by
      exact_mod_cast hch
    rw [show Nat.sqrt (18 * m) + 3 - 1 = Nat.sqrt (18 * m) + 2 by omega]
    linarith
  have hstep : ∃ ℓ, 2 ≤ ℓ ∧ ℓ < L ∧ f ℓ ≤ z ∧ z < f (ℓ + 1) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ L → f ℓ ≤ z := by
      intro ℓ hℓ2 hℓL
      induction ℓ, hℓ2 using Nat.le_induction with
      | base => exact hf2
      | succ k hk ih => exact hnone k hk (by omega) (ih (by omega))
    exact absurd (hall L (by dsimp only [L]; omega) le_rfl) (not_le.mpr hfL)
  obtain ⟨ℓ, hℓ2, hℓL, hle_ℓ, hgt_ℓ⟩ := hstep
  have hf_succ : ∀ k, 2 ≤ k → f (k + 1) = f k + (k : ℤ) - 1 := fun k hk ↦ by
    dsimp only [f]
    have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hk1, choose_two_succ]
    zify [show 1 ≤ k by omega]
    ring
  have hℓ3 : 3 ≤ ℓ := by
    by_contra hlt
    have hℓ_eq2 : ℓ = 2 := by omega
    rw [hℓ_eq2, hf_succ 2 (by omega)] at hgt_ℓ
    dsimp only [f] at hgt_ℓ
    norm_num at hgt_ℓ
    omega
  have hz_gap : z < f ℓ + (ℓ : ℤ) - 1 := by rw [hf_succ ℓ hℓ2] at hgt_ℓ; linarith
  by_cases heven : Even (z - f ℓ)
  · refine ⟨r, hrm, ℓ, hℓ2, by dsimp only [L] at hℓL; omega, fun v ↦ ?_⟩
    rw [hf_val ℓ hℓ2 (by omega) v]
    exact ⟨by linarith, hle_ℓ, even_iff_two_dvd.mp heven⟩
  · have hodd : Odd (z - f ℓ) := Int.not_even_iff_odd.mp heven
    rcases Nat.even_or_odd ℓ with hℓev | hℓodd
    · have hℓ4 : 4 ≤ ℓ := by
        rcases eq_or_lt_of_le hℓ3 with rfl | h4
        · exact absurd hℓev (by decide)
        · exact h4
      refine ⟨r, hrm, ℓ - 2, by omega, by dsimp only [L] at hℓL; omega, fun v ↦ ?_⟩
      rw [hf_val (ℓ - 2) (by omega) (by omega) v]
      have hf_diff1 := hf_succ (ℓ - 1) (by omega)
      have hf_diff2 := hf_succ (ℓ - 2) (by omega)
      rw [show ℓ - 1 + 1 = ℓ by omega] at hf_diff1
      rw [show ℓ - 2 + 1 = ℓ - 1 by omega] at hf_diff2
      have hsub1 : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by zify [show 1 ≤ ℓ by omega]
      have hsub2 : ((ℓ - 2 : ℕ) : ℤ) = (ℓ : ℤ) - 2 := by zify [show 2 ≤ ℓ by omega]
      rw [hsub1] at hf_diff1
      rw [hsub2] at hf_diff2
      have hdiff_eq : f ℓ = f (ℓ - 2) + (2 * (ℓ : ℤ) - 5) := by linarith
      have hodd_step : Odd (2 * (ℓ : ℤ) - 5) := ⟨(ℓ : ℤ) - 3, by ring⟩
      have heven' : Even (z - f (ℓ - 2)) := by
        rw [hdiff_eq] at hodd
        have h1 : z - f (ℓ - 2) = (z - (f (ℓ - 2) + (2 * (ℓ : ℤ) - 5))) + (2 * (ℓ : ℤ) - 5) := by
          ring
        rw [h1]
        exact hodd.add_odd hodd_step
      have hsub2_z : ((ℓ - 2 : ℕ) : ℤ) = (ℓ : ℤ) - 2 := hsub2
      rw [hsub2_z]
      refine ⟨by linarith, by linarith, even_iff_two_dvd.mp heven'⟩
    · refine ⟨r, hrm, ℓ - 1, by omega, by dsimp only [L] at hℓL; omega, fun v ↦ ?_⟩
      rw [hf_val (ℓ - 1) (by omega) (by omega) v]
      have hf_diff1 := hf_succ (ℓ - 1) (by omega)
      rw [show ℓ - 1 + 1 = ℓ by omega] at hf_diff1
      have hsub1 : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by zify [show 1 ≤ ℓ by omega]
      rw [hsub1] at hf_diff1
      have hodd_step : Odd ((ℓ : ℤ) - 2) := by
        obtain ⟨k, hk⟩ := hℓodd
        exact ⟨(k : ℤ) - 1, by zify [hk]; ring⟩
      have heven' : Even (z - f (ℓ - 1)) := by
        have hdiff_eq : f ℓ = f (ℓ - 1) + ((ℓ : ℤ) - 2) := by linarith
        rw [hdiff_eq] at hodd
        have h1 : z - f (ℓ - 1) = (z - (f (ℓ - 1) + ((ℓ : ℤ) - 2))) + ((ℓ : ℤ) - 2) := by ring
        rw [h1]
        exact hodd.add_odd hodd_step
      rw [hsub1]
      refine ⟨by linarith, by linarith, even_iff_two_dvd.mp heven'⟩

private lemma nat_le_of_mul_bound {z : ℤ} {m : ℕ} (hm : 1000 ≤ m) (hzm : |z| ≤ m) :
    2 * |z| < 5 * (m : ℤ) ^ 2 + 47 * m - 6 ∧ 2 * |z| ≤ 7 * (m : ℤ) ^ 2 - 65 * m + 8 := by
  have hm_z : (1000 : ℤ) ≤ m := by exact_mod_cast hm
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Circulant `z`-Šoltés' construction for prescribed `m = max S`**:
for every `z : ℤ` and every integer `m ≥ max 1000 z.natAbs`, there exist `n` (with
`n ≥ (6 * m - 1) * (m + 1) + 1`, `NeZero n`) and a jump set `S ⊆ Finset.Icc 1 m` with `m ∈ S`
such that `D = circulantDigraph n S` is a `z`-Šoltés' digraph (`IsZSoltesDigraph D z`). -/
theorem exists_circulant_zSoltes_of_large_m {z : ℤ} {m : ℕ} (hm : 1000 ≤ m) (hzm : z.natAbs ≤ m) :
    ∃ (n : ℕ) (_ : NeZero n) (S : Finset ℕ),
      (6 * m - 1) * (m + 1) + 1 ≤ n ∧ S ⊆ Finset.Icc 1 m ∧ m ∈ S ∧
      IsZSoltesDigraph (circulantDigraph n S) z := by
  have hzm' : |z| ≤ (m : ℤ) := by
    have : (z.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast hzm
    simpa [Int.natCast_natAbs] using this
  obtain ⟨hbot, htop⟩ := nat_le_of_mul_bound hm hzm'
  obtain ⟨r, hrm, ℓ, hℓ2, hℓ_sqrt, hbounds⟩ := exists_circulant_gap_even_near_z hm hbot htop
  have hsqrt_le : 7 * (Nat.sqrt (18 * m) + 3) ≤ m - 5 := sqrt_18m_bound hm
  have hℓm : 2 * ℓ ≤ m - 3 := by omega
  let n := (6 * m - 1) * (m + 1) + 1 + r
  have hn_ge : (6 * m - 1) * (m + 1) + 1 ≤ n := by dsimp only [n]; omega
  have hn_m : m + 2 ≤ n := by
    dsimp only [n]
    have h6m : 5999 ≤ 6 * m - 1 := by omega
    have hm1 : 1001 ≤ m + 1 := by omega
    nlinarith
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  let diff₀ : ℤ :=
    (totalDist (circulantDigraph n (circulantBaseSet m ℓ)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0) : ℤ)
  obtain ⟨hlo, hhi, hdvd⟩ := hbounds 0
  have hlo' : z - 3 * (ℓ : ℤ) ≤ diff₀ := hlo
  have hhi' : diff₀ ≤ z := hhi
  have hdvd' : 2 ∣ z - diff₀ := hdvd
  obtain ⟨t_z, ht_z⟩ := hdvd'
  have ht_nonneg : 0 ≤ t_z := by omega
  let t : ℕ := t_z.toNat
  have ht_cast : (t : ℤ) = t_z := Int.toNat_of_nonneg ht_nonneg
  have ht_bound : t ≤ (m - ℓ - 2) / 4 := by
    have ht_mul : 2 * t ≤ 3 * ℓ := by omega
    omega
  have ht_pool : t ≤ (circulantSafeOddPool m ℓ).card :=
    ht_bound.trans (card_circulantSafeOddPool m ℓ)
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq ht_pool
  let S := circulantBaseSet m ℓ \ T
  refine ⟨n, ‹NeZero n›, S, hn_ge, ?_, ?_, ?_⟩
  · intro k hk
    have hkB := Finset.sdiff_subset hk
    rw [mem_circulantBaseSet_iff] at hkB
    rw [Finset.mem_Icc]
    omega
  · refine Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inr (.inr rfl)), fun hmT ↦ ?_⟩
    have hp := mem_circulantSafeOddPool_iff.mp (hT_sub hmT)
    omega
  · have hS_bounds : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 2 := fun k hk ↦ by
      have hkB := Finset.sdiff_subset hk
      rw [mem_circulantBaseSet_iff] at hkB
      omega
    have hm_S : m ∈ S := Finset.mem_sdiff.mpr
      ⟨mem_circulantBaseSet_iff.mpr (.inr (.inr rfl)), fun hmT ↦ by
        have hp := mem_circulantSafeOddPool_iff.mp (hT_sub hmT); omega⟩
    have hS_bounds_del : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n - 1 := fun k hk ↦
      ⟨(hS_bounds k hk).1, by have := (hS_bounds k hk).2; omega⟩
    refine isZSoltesDigraph_of_isVertexTransitive (isVertexTransitive_circulantDigraph n S) 0
      (isLoopless_circulantDigraph (by omega) hS_bounds_del)
      (isStronglyConnected_circulantDigraph n S)
      (isStronglyConnected_deleteVert_circulantDigraph hn3 ⟨m, hm_S⟩ hS_bounds 0) ?_
    rw [totalDist_sub_deleteVert_circulant_sdiff_odd (by omega) hℓ2 hℓm (by omega) (by omega) hrm
      hT_sub 0]
    change diff₀ + 2 * (T.card : ℤ) = z
    rw [hT_card, ht_cast]
    omega

/-- For every integer `z : ℤ`, there exists a finite `z`-Šoltés' digraph. -/
theorem exists_zSoltesDigraph (z : ℤ) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Digraph (ZMod n)), IsZSoltesDigraph D z := by
  obtain ⟨n, hn, S, -, -, -, hD⟩ :=
    exists_circulant_zSoltes_of_large_m (z := z) (m := max 1000 z.natAbs)
      (le_max_left _ _) (le_max_right _ _)
  exact ⟨n, hn, circulantDigraph n S, hD⟩

/-- **Abundancy of `z`-Šoltés' digraphs (unbounded orders)**:
for every `z : ℤ` and every lower bound `N : ℕ`, there exists a vertex set of size `n ≥ N`
carrying a `z`-Šoltés' digraph (`IsZSoltesDigraph D z`), establishing that for every `z : ℤ` there
are infinitely many pairwise non-isomorphic `z`-Šoltés' digraphs. -/
theorem infinite_zSoltesDigraphs (z : ℤ) (N : ℕ) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Digraph (ZMod n)), N ≤ n ∧ IsZSoltesDigraph D z := by
  let m := max 1000 (max z.natAbs N)
  obtain ⟨n, hn, S, hn_ge, -, -, hD⟩ := exists_circulant_zSoltes_of_large_m (z := z) (m := m)
    (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hmN : N ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm1000 : 1000 ≤ m := le_max_left _ _
  have hn_N : N ≤ n := by
    have h6m : 5999 ≤ 6 * m - 1 := by omega
    have h1 : m + 1 ≤ (6 * m - 1) * (m + 1) + 1 := by nlinarith
    omega
  exact ⟨n, hn, circulantDigraph n S, hn_N, hD⟩

/-- **Abundancy of `z`-Šoltés' digraphs (`Set.Infinite` form)**:
for every `z : ℤ`, the set of finite orders `n : ℕ` admitting a `z`-Šoltés' digraph on `ZMod n`
is infinite. -/
theorem infinite_orders_isZSoltesDigraph (z : ℤ) :
    {n : ℕ | ∃ (_ : NeZero n) (D : Digraph (ZMod n)), IsZSoltesDigraph D z}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hn, D, hge, hD⟩ := infinite_zSoltesDigraphs z (N + 1)
  exact ⟨n, ⟨hn, D, hD⟩, by omega⟩

/-- **Abundancy of Šoltés' digraphs (unbounded orders)**: for every lower bound `N : ℕ`, there
exists an order `n ≥ N` carrying a Šoltés' digraph. -/
theorem infinite_soltesDigraphs (N : ℕ) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Digraph (ZMod n)), N ≤ n ∧ IsSoltesDigraph D :=
  infinite_zSoltesDigraphs 0 N

/-- **Abundancy of Šoltés' digraphs (`Set.Infinite` form)**: the set of finite orders `n : ℕ`
admitting a Šoltés' digraph on `ZMod n` is infinite. -/
theorem infinite_orders_isSoltesDigraph :
    {n : ℕ | ∃ (_ : NeZero n) (D : Digraph (ZMod n)), IsSoltesDigraph D}.Infinite :=
  infinite_orders_isZSoltesDigraph 0

end MainTheoremAndCorollaries

end Papers.arxiv_2501_00102
