module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

import Mathlib.Tactic.IntervalCases

/-!
# Section 2 Helper Module: Cycle Geometry and Lemma 2.1 (`lem:pushup`)

This module provides basic `ZMod`/`reflexiveCycle` adjacency helpers, `cycleStepSign` step
laws, and `lemma_2_1_pushup` (`\label{lem:pushup}`, `main.tex:362-375`) strictly inside
`namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

theorem zmod_ne_add_one {n : ℕ} (hn : 2 ≤ n) (d : ZMod n) : d ≠ d + 1 := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by simpa using h.symm
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_one_eq_one_mod n, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

theorem zmod_ne_add_two {n : ℕ} (hn : 3 ≤ n) (d : ZMod n) : d ≠ d + 2 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have : d + ((2 : ℕ) : ZMod n) = d + 0 := by
      calc d + ((2 : ℕ) : ZMod n) = d + 2 := by norm_num
      _ = d := h.symm
      _ = d + 0 := by ring
    exact add_left_cancel this
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

theorem reflexiveCycle_adj_succ_or_pred (n : ℕ) (y : ZMod n → OrientationSym)
    (d : ZMod n) : (reflexiveCycle n y).Adj d (d + 1) ∨ (reflexiveCycle n y).Adj (d + 1) d := by
  cases hy : y d with
  | fwd => exact .inl (by simp [reflexiveCycle_adj, hy])
  | bwd => exact .inr (by simp [reflexiveCycle_adj, hy])
  | sym => exact .inl (by simp [reflexiveCycle_adj, hy])

theorem reflexiveCycle_adj_succ_iff {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    (d : ZMod n) : (reflexiveCycle n y).Adj d (d + 1) ↔ y d ≠ .bwd := by
  have hne : d ≠ d + 1 := zmod_ne_add_one (by omega) d
  have hne2 : d ≠ d + 2 := zmod_ne_add_two hn d
  constructor
  · intro h
    simp only [reflexiveCycle_adj] at h
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h hne
    · exact h
    · exact absurd (by calc d = (d + 1) + 1 := h
        _ = d + 2 := by ring) hne2
  · intro h; exact .inr (.inl ⟨rfl, h⟩)

theorem reflexiveCycle_adj_pred_iff {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    (d : ZMod n) : (reflexiveCycle n y).Adj (d + 1) d ↔ y d ≠ .fwd := by
  have hne : d + 1 ≠ d := (zmod_ne_add_one (by omega) d).symm
  have hne2 : d ≠ d + 2 := zmod_ne_add_two hn d
  constructor
  · intro h
    simp only [reflexiveCycle_adj] at h
    rcases h with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h hne
    · exact absurd (by calc d = (d + 1) + 1 := h
        _ = d + 2 := by ring) hne2
    · exact h
  · intro h; exact .inr (.inr ⟨rfl, h⟩)

theorem reflexiveCycle_adj_sym_of_both {n : ℕ} (hn : 3 ≤ n)
    (y : ZMod n → OrientationSym) (d : ZMod n)
    (hf : (reflexiveCycle n y).Adj d (d + 1)) (hb : (reflexiveCycle n y).Adj (d + 1) d) :
    y d = .sym := by
  have h1 := (reflexiveCycle_adj_succ_iff hn y d).mp hf
  have h2 := (reflexiveCycle_adj_pred_iff hn y d).mp hb
  cases hy : y d <;> simp_all

theorem reflexiveCycle_step_cases {n : ℕ} (y : ZMod n → OrientationSym) {u v : ZMod n}
    (h : (reflexiveCycle n y).Adj u v ∨ (reflexiveCycle n y).Adj v u) :
    v = u ∨ v = u + 1 ∨ u = v + 1 := by
  rcases h with huv | hvu
  · simp only [reflexiveCycle_adj] at huv
    rcases huv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · simp only [reflexiveCycle_adj] at hvu
    rcases hvu with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)

theorem cycleStepSign_hom_step {m n : ℕ} (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (i : ZMod m) :
    φ (i + 1) = φ i + (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) := by
  have hadj : (reflexiveCycle m x).Adj i (i + 1) ∨ (reflexiveCycle m x).Adj (i + 1) i :=
    reflexiveCycle_adj_succ_or_pred m x i
  have hstep : (reflexiveCycle n y).Adj (φ i) (φ (i + 1)) ∨
      (reflexiveCycle n y).Adj (φ (i + 1)) (φ i) :=
    hadj.elim (fun h ↦ .inl (φ.map_rel h)) (fun h ↦ .inr (φ.map_rel h))
  rcases reflexiveCycle_step_cases y hstep with h0 | h1 | h2
  · rw [h0, cycleStepSign_self hn]; simp
  · rw [h1, cycleStepSign_succ]; simp
  · rw [h2, cycleStepSign_pred hn]; simp

theorem cycleStepSign_hom_mem {m n : ℕ} (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (i : ZMod m) :
    cycleStepSign (φ i) (φ (i + 1)) = 0 ∨
    cycleStepSign (φ i) (φ (i + 1)) = 1 ∨
    cycleStepSign (φ i) (φ (i + 1)) = -1 := by
  have hadj : (reflexiveCycle m x).Adj i (i + 1) ∨ (reflexiveCycle m x).Adj (i + 1) i :=
    reflexiveCycle_adj_succ_or_pred m x i
  have hstep : (reflexiveCycle n y).Adj (φ i) (φ (i + 1)) ∨
      (reflexiveCycle n y).Adj (φ (i + 1)) (φ i) :=
    hadj.elim (fun h ↦ .inl (φ.map_rel h)) (fun h ↦ .inr (φ.map_rel h))
  rcases reflexiveCycle_step_cases y hstep with h0 | h1 | h2
  · exact .inl (by rw [h0, cycleStepSign_self hn])
  · exact .inr (.inl (by rw [h1, cycleStepSign_succ]))
  · exact .inr (.inr (by rw [h2, cycleStepSign_pred hn]))

theorem eq_of_cycleStepSign_eq_zero {m n : ℕ} (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (i : ZMod m)
    (h0 : cycleStepSign (φ i) (φ (i + 1)) = 0) : φ (i + 1) = φ i := by
  have := cycleStepSign_hom_step hn φ i
  simpa [h0] using this

theorem succ_of_cycleStepSign_eq_one {m n : ℕ} (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (i : ZMod m)
    (h1 : cycleStepSign (φ i) (φ (i + 1)) = 1) : φ (i + 1) = φ i + 1 := by
  have := cycleStepSign_hom_step hn φ i
  simpa [h1] using this

theorem zmod_add_nat_inj {m : ℕ} (a : ℕ) {i j : ℕ} (hi : i < m) (hj : j < m)
    (heq : ((a + i : ℕ) : ZMod m) = ((a + j : ℕ) : ZMod m)) : i = j := by
  have hm : NeZero m := ⟨by omega⟩
  have heq' : (i : ZMod m) = (j : ZMod m) := by
    have h1 : (a : ZMod m) + (i : ZMod m) = (a : ZMod m) + (j : ZMod m) := by
      simpa [Nat.cast_add] using heq
    exact add_left_cancel h1
  have hv := congrArg ZMod.val heq'
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv

theorem hom_prefix_eval {m n : ℕ} (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (a : ℕ) :
    ∀ k : ℕ, φ ((a + k : ℕ) : ZMod m) =
      φ (a : ZMod m) +
        ((∑ t ∈ Finset.range k, cycleStepSign (φ ((a + t : ℕ) : ZMod m))
          (φ ((a + t + 1 : ℕ) : ZMod m))) : ZMod n) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := cycleStepSign_hom_step hn φ ((a + k : ℕ) : ZMod m)
    have h1 : ((a + (k + 1) : ℕ) : ZMod m) = ((a + k : ℕ) : ZMod m) + 1 := by
      push_cast; ring
    have h2 : ((a + k + 1 : ℕ) : ZMod m) = ((a + k : ℕ) : ZMod m) + 1 := by
      push_cast; ring
    rw [h1, hstep, Finset.sum_range_succ, h2, ← add_assoc, ih]

/-- Generic push-up adjacency lemma on any digraph `G`. -/
theorem pushup_homGraph_adj {U : Type*} (G : Digraph U) {n : ℕ} (y : ZMod n → OrientationSym)
    (φ φ' : G.Hom (reflexiveCycle n y)) (S : Set U) (d : ZMod n)
    (hS_val : ∀ u ∈ S, φ u = d) (hS_up : ∀ u ∈ S, φ' u = d + 1)
    (hS_out : ∀ u ∉ S, φ' u = φ u) :
    (homGraph G (reflexiveCycle n y)).Adj φ φ' ∨
      (homGraph G (reflexiveCycle n y)).Adj φ' φ := by
  classical
  rcases reflexiveCycle_adj_succ_or_pred n y d with hadj | hadj
  · refine .inl fun u v huv ↦ ?_
    by_cases hv : v ∈ S
    · by_cases hu : u ∈ S
      · rw [hS_val u hu, hS_up v hv]; exact hadj
      · rw [← hS_out u hu]; exact φ'.map_rel huv
    · rw [hS_out v hv]; exact φ.map_rel huv
  · refine .inr fun u v huv ↦ ?_
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · rw [hS_up u hu, hS_val v hv]; exact hadj
      · rw [← hS_out v hv]; exact φ'.map_rel huv
    · rw [hS_out u hu]; exact φ.map_rel huv

/-- **Lemma 2.1 (`\label{lem:pushup}`, `main.tex:362-375`)**: If `φ` maps a nonempty subpath
`S = {a, a + 1, ..., a + len - 1}` (`1 ≤ len ≤ m`) to a single vertex `d`, and `φ'` moves every
vertex in `S` up to `d + 1` while keeping vertices outside `S` fixed, then `IsOneStepUpEdge φ φ'`.
-/
theorem lemma_2_1_pushup {m n : ℕ} (_hm : 1 ≤ m) (hn : 2 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (a len : ℕ) (hlen1 : 1 ≤ len) (hlenm : len ≤ m) (d : ZMod n)
    (hphi : ∀ k < len, φ ((a + k : ℕ) : ZMod m) = d)
    (hphi' : ∀ k < len, φ' ((a + k : ℕ) : ZMod m) = d + 1)
    (hout : ∀ i : ZMod m, (¬ ∃ k < len, i = (a : ZMod m) + (k : ZMod m)) → φ' i = φ i) :
    IsOneStepUpEdge φ φ' := by
  let S : Set (ZMod m) := {i | ∃ k < len, i = (a : ZMod m) + (k : ZMod m)}
  have hS_val : ∀ u ∈ S, φ u = d := by
    rintro u ⟨k, hk, rfl⟩; simpa [Nat.cast_add] using hphi k hk
  have hS_up : ∀ u ∈ S, φ' u = d + 1 := by
    rintro u ⟨k, hk, rfl⟩; simpa [Nat.cast_add] using hphi' k hk
  have hS_out : ∀ u ∉ S, φ' u = φ u := fun u hu ↦ hout u hu
  have hadj := pushup_homGraph_adj (reflexiveCycle m x) y φ φ' S d hS_val hS_up hS_out
  have hne_d : d ≠ d + 1 := zmod_ne_add_one hn d
  have hne : φ ≠ φ' := by
    intro heq
    have h0 := congrArg (fun f ↦ f (a : ZMod m)) heq
    have hv1 : φ (a : ZMod m) = d := by simpa using hphi 0 (by omega)
    have hv2 : φ' (a : ZMod m) = d + 1 := by simpa using hphi' 0 (by omega)
    exact hne_d (hv1.symm.trans (h0.trans hv2))
  have hadj_simp : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive.Adj
      φ φ' :=
    ⟨hne, hadj⟩
  have hstep : ∀ u : ZMod m, φ' u = φ u ∨ φ' u = φ u + 1 := by
    intro u
    by_cases hu : u ∈ S
    · exact .inr (by rw [hS_up u hu, hS_val u hu])
    · exact .inl (hS_out u hu)
  refine ⟨⟨hadj_simp, hstep⟩, a, len, d, hlen1, hlenm, fun i ↦ ?_, fun k hk ↦ ?_⟩
  · constructor
    · rintro ⟨k, hk, rfl⟩
      have hp1 : φ ((a : ZMod m) + (k : ZMod m)) = d := by simpa [Nat.cast_add] using hphi k hk
      have hp2 : φ' ((a : ZMod m) + (k : ZMod m)) = d + 1 := by
        simpa [Nat.cast_add] using hphi' k hk
      rw [hp1, hp2]; exact hne_d.symm
    · intro hneq
      by_contra hnot
      exact hneq (hout i hnot)
  · exact ⟨by simpa [Nat.cast_add] using hphi k hk, by simpa [Nat.cast_add] using hphi' k hk⟩

end Papers.arxiv_2501_01599
