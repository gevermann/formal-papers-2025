/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Jacob Johnston, Carl
   Schildkraut, Michael Tait, "Expansion in Distance Matrices", arXiv:2503.10895,
   https://arxiv.org/abs/2503.10895. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10895.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Cheeger Constant of the Normalized Distance Laplacian (`arXiv:2503.10895`)

Formalization of Section 3 and Theorem 1.1 of John Byrne, Jacob Johnston, Carl Schildkraut, and
Michael Tait, *Expansion in Distance Matrices* (`arXiv:2503.10895`), proved under standard Lean
axioms.

## Main declarations

- **Lemma 3.1**: `distSum_le_triangle_bound_nat`,
  `distSum_eq_triangle_bound_nat_iff`, `distSum_le_triangle_bound`,
  `distSum_eq_triangle_bound_iff`.
- **Lemma 3.2**:
  `equality_case_of_triangle_inequality`.
- **Theorem 3.3**:
  `minimum_cheeger_constant_even_le`, `minimum_cheeger_constant_even_eq_iff`.
- **Theorem 3.4 and source erratum**:
  `minimum_cheeger_constant_odd_le`, `minimum_cheeger_constant_odd_eq_iff`,
  `minimum_cheeger_odd_literal_counterexample`.
- **Theorem 1.1 & Corollary 3.5**:
  `cheeger_constant_theorem`, `cheeger_gt_one_third`, `cheeger_ge_one_third`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_10895

section Helpers

variable {V : Type*}

private lemma exists_adj_leaving_of_walk {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (C : Finset V) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a ∈ C, ∃ b ∉ C, G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a x w hax p' ih =>
    by_cases hx : x ∈ C
    · exact ih hx hv
    · exact ⟨a, hu, x, hx, hax⟩

private lemma exists_adj_leaving {G : SimpleGraph V} (hG : G.Connected) (C : Finset V)
    {u v : V} (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a ∈ C, ∃ b ∉ C, G.Adj a b :=
  exists_adj_leaving_of_walk (hG u v).some C hu hv

private lemma exists_common_neighbor_of_dist_eq_two {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (h : G.dist u v = 2) :
    ∃ x : V, G.Adj u x ∧ G.Adj x v := by
  obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
  rw [h] at hp
  match p with
  | .cons h1 (.cons h2 .nil) => exact ⟨_, h1, h2⟩

private lemma two_le_dist_of_ne_of_not_adj {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ G.dist u v := by
  have hpos : 0 < G.dist u v := hG.pos_dist_of_ne hne
  have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

private lemma compl_nonempty_of_ne_univ [Fintype V] [DecidableEq V] {S : Finset V}
    (hS' : S ≠ Finset.univ) : Sᶜ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
  exact hS' h

private lemma compl_ne_univ_of_nonempty [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) : Sᶜ ≠ Finset.univ := by
  intro hc
  exact hS.ne_empty (by simpa using congrArg compl hc)

private lemma card_add_compl_card [Fintype V] [DecidableEq V] (S : Finset V) :
    S.card + Sᶜ.card = Fintype.card V := by
  rw [Finset.card_compl]
  exact Nat.add_sub_of_le (Finset.card_le_univ S)

private lemma distSum_completeBipartite_cross [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hcross : ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) :
    distSum G S Sᶜ = S.card * Sᶜ.card := by
  rw [distSum_def]
  have h1 : ∀ u ∈ S, ∑ w ∈ Sᶜ, G.dist u w = Sᶜ.card := fun u hu ↦ by
    calc ∑ w ∈ Sᶜ, G.dist u w = ∑ _w ∈ Sᶜ, 1 :=
          Finset.sum_congr rfl fun w hw ↦ SimpleGraph.dist_eq_one_iff_adj.mpr (hcross u hu w hw)
      _ = Sᶜ.card := by simp
  rw [Finset.sum_congr rfl h1]
  simp

private lemma distSum_add_two_mul_inducedEdgeCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {S : Finset V} (hSc : Sᶜ.Nonempty)
    (hcross : ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) :
    distSum G S S + 2 * inducedEdgeCount G S = 2 * S.card * (S.card - 1) := by
  classical
  rw [distSum_def, two_mul_inducedEdgeCount_eq_sum, ← Finset.sum_add_distrib]
  have hinner : ∀ u ∈ S,
      (∑ v ∈ S, G.dist u v) + (∑ v ∈ S, if G.Adj u v then 1 else 0) = 2 * (S.card - 1) := by
    intro u hu
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ v ∈ S,
        G.dist u v + (if G.Adj u v then 1 else 0) = if u = v then 0 else 2 := by
      intro v hv
      by_cases huv : u = v
      · subst huv; simp
      · simp only [huv, ↓reduceIte]
        by_cases hadj : G.Adj u v
        · simp [hadj, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
        · simp only [hadj, ↓reduceIte, add_zero]
          have hge := two_le_dist_of_ne_of_not_adj hG huv hadj
          obtain ⟨w, hw⟩ := hSc
          have hle : G.dist u v ≤ 2 := by
            calc G.dist u v ≤ G.dist u w + G.dist w v := hG.dist_triangle
              _ = 1 + 1 := by
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hcross u hu w hw),
                  SimpleGraph.dist_eq_one_iff_adj.mpr (hcross v hv w hw).symm]
              _ = 2 := rfl
          omega
    rw [Finset.sum_congr rfl hpt, ← Finset.add_sum_erase S _ hu]
    simp only [↓reduceIte, zero_add]
    have hcongr : ∑ v ∈ S.erase u, (if u = v then (0 : ℕ) else 2) =
        ∑ _v ∈ S.erase u, (2 : ℕ) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.ne_of_mem_erase hv).symm]
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  ring

private lemma even_frac_eq {m n : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    (n : ℝ) / (3 * (n : ℝ) - 4) = (m : ℝ) / (3 * (m : ℝ) - 2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hV : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn
  rw [hV, div_eq_div_iff (by linarith) (by linarith)]
  ring

private lemma odd_frac_eq {m n : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m + 1) :
    ((n : ℝ) + 1) / (3 * (n : ℝ) - 5) = ((m : ℝ) + 1) / (3 * (m : ℝ) - 1) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hV : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hn
  rw [hV, div_eq_div_iff (by linarith) (by linarith)]
  ring

end Helpers

/-! ### 1. Lemma 3.1: Triangle Inequality Bound on Internal Distance Sum -/

section TriangleBound

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma sum_triangle_rhs (G : SimpleGraph V) (S : Finset V) (w : V) :
    ∑ u ∈ S, ∑ v ∈ S.erase u, (G.dist u w + G.dist w v) =
      2 * (S.card - 1) * ∑ u ∈ S, G.dist u w := by
  have h1 : ∑ u ∈ S, ∑ v ∈ S.erase u, (G.dist u w + G.dist w v) =
      (∑ u ∈ S, ∑ _v ∈ S.erase u, G.dist u w) +
        (∑ u ∈ S, ∑ v ∈ S.erase u, G.dist w v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_add_distrib
  have hfirst : ∑ u ∈ S, ∑ _v ∈ S.erase u, G.dist u w =
      (S.card - 1) * ∑ u ∈ S, G.dist u w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu]
  have hsecond : ∑ u ∈ S, ∑ v ∈ S.erase u, G.dist w v =
      (S.card - 1) * ∑ u ∈ S, G.dist u w := by
    have hite : ∀ u ∈ S, ∑ v ∈ S.erase u, G.dist w v =
        ∑ v ∈ S, if v = u then 0 else G.dist w v := fun u hu ↦ by
      rw [← Finset.add_sum_erase S _ hu]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
    rw [Finset.sum_congr rfl hite, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← Finset.add_sum_erase S _ hv]
    simp only [↓reduceIte, zero_add]
    have hcongr : ∑ u ∈ S.erase v, (if v = u then 0 else G.dist w v) =
        ∑ _u ∈ S.erase v, G.dist v w :=
      Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.ne_of_mem_erase hu).symm, G.dist_comm]
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv]
  rw [h1, hfirst, hsecond]
  ring

omit [Fintype V] in
private lemma distSum_eq_sum_erase (G : SimpleGraph V) (S : Finset V) :
    distSum G S S = ∑ u ∈ S, ∑ v ∈ S.erase u, G.dist u v := by
  rw [distSum_def]
  exact Finset.sum_congr rfl fun u hu ↦ by
    rw [← Finset.add_sum_erase S _ hu, SimpleGraph.dist_self, zero_add]

private lemma triangle_sum_identities (G : SimpleGraph V) (S : Finset V) :
    Sᶜ.card * distSum G S S = ∑ _w ∈ Sᶜ, ∑ u ∈ S, ∑ v ∈ S.erase u, G.dist u v ∧
    2 * (S.card - 1) * distSum G S Sᶜ =
      ∑ w ∈ Sᶜ, ∑ u ∈ S, ∑ v ∈ S.erase u, (G.dist u w + G.dist w v) := by
  refine ⟨by rw [distSum_eq_sum_erase, Finset.sum_const, smul_eq_mul], ?_⟩
  rw [distSum_comm, distSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [sum_triangle_rhs]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ G.dist_comm

/-- Division-free natural-number triangle inequality bound on the internal distance sum. -/
theorem distSum_le_triangle_bound_nat {G : SimpleGraph V} (hG : G.Connected) (S : Finset V) :
    Sᶜ.card * distSum G S S ≤ 2 * (S.card - 1) * distSum G S Sᶜ := by
  obtain ⟨hlhs, hrhs⟩ := triangle_sum_identities G S
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum fun _ _ ↦ hG.dist_triangle

/-- Equality characterization for the natural-number triangle inequality bound. -/
theorem distSum_eq_triangle_bound_nat_iff {G : SimpleGraph V} (hG : G.Connected) (S : Finset V) :
    Sᶜ.card * distSum G S S = 2 * (S.card - 1) * distSum G S Sᶜ ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v := by
  obtain ⟨hlhs, hrhs⟩ := triangle_sum_identities G S
  rw [hlhs, hrhs]
  have hle_w : ∀ w ∈ Sᶜ,
      ∑ u ∈ S, ∑ v ∈ S.erase u, G.dist u v ≤
        ∑ u ∈ S, ∑ v ∈ S.erase u, (G.dist u w + G.dist w v) :=
    fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hG.dist_triangle
  rw [Finset.sum_eq_sum_iff_of_le hle_w]
  constructor
  · intro h u hu v hv huv w hw
    have hle_u : ∀ u' ∈ S, ∑ v' ∈ S.erase u', G.dist u' v' ≤
        ∑ v' ∈ S.erase u', (G.dist u' w + G.dist w v') :=
      fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hG.dist_triangle
    have hu' := (Finset.sum_eq_sum_iff_of_le hle_u).mp (h w hw) u hu
    exact (Finset.sum_eq_sum_iff_of_le (fun _ _ ↦ hG.dist_triangle)).mp hu' v
      (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
  · intro h w hw
    exact Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
      h u hu v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm w hw

/-- Triangle inequality upper bound on the internal distance sum `D(S, S)`. -/
theorem distSum_le_triangle_bound {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    (distSum G S S : ℝ) ≤
      (2 * ((S.card : ℝ) - 1) / (Sᶜ.card : ℝ)) * (distSum G S Sᶜ : ℝ) := by
  have hSc_pos : (0 : ℝ) < (Sᶜ.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compl_nonempty_of_ne_univ hS'))
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hnat : ((Sᶜ.card * distSum G S S : ℕ) : ℝ) ≤
      ((2 * (S.card - 1) * distSum G S Sᶜ : ℕ) : ℝ) := by
    exact_mod_cast distSum_le_triangle_bound_nat hG S
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one]
    at hnat
  rw [div_mul_eq_mul_div, le_div_iff₀ hSc_pos]
  linarith

/-- Equality characterization for the triangle inequality bound on `D(S, S)`. -/
theorem distSum_eq_triangle_bound_iff {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    (distSum G S S : ℝ) =
        (2 * ((S.card : ℝ) - 1) / (Sᶜ.card : ℝ)) * (distSum G S Sᶜ : ℝ) ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v := by
  have hSc_pos : (0 : ℝ) < (Sᶜ.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compl_nonempty_of_ne_univ hS'))
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  rw [← distSum_eq_triangle_bound_nat_iff hG S, div_mul_eq_mul_div, eq_div_iff hSc_pos.ne']
  constructor
  · intro h
    have hcast : ((Sᶜ.card * distSum G S S : ℕ) : ℝ) =
        ((2 * (S.card - 1) * distSum G S Sᶜ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one]
      linarith
    exact_mod_cast hcast
  · intro h
    have hcast : ((Sᶜ.card * distSum G S S : ℕ) : ℝ) =
        ((2 * (S.card - 1) * distSum G S Sᶜ : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one]
      at hcast
    linarith

end TriangleBound

/-! ### 2. Lemma 3.2: Structural Characterization of Triangle-Inequality Equality -/

section EqualityCase

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma indep_and_neighbor_of_triangle_eq {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hSc : Sᶜ.Nonempty)
    (heq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v) :
    (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ ∀ u ∈ S, ∃ w ∈ Sᶜ, G.Adj u w := by
  have hindep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨w, hw⟩ := hSc
    have h1 : 0 < G.dist u w := hG.pos_dist_of_ne (fun h ↦ by
      subst h; exact (Finset.mem_compl.mp hw) hu)
    have h2 : 0 < G.dist w v := hG.pos_dist_of_ne (fun h ↦ by
      subst h; exact (Finset.mem_compl.mp hw) hv)
    have hd1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hsum := heq u hu v hv (G.ne_of_adj hadj) w hw
    omega
  refine ⟨hindep, fun u hu ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := hSc
  obtain ⟨p⟩ := hG u w₀
  cases p with
  | nil => exact absurd hu (Finset.mem_compl.mp hw₀)
  | @cons _ x _ hux _ =>
    exact ⟨x, Finset.mem_compl.mpr fun hxS ↦ hindep u hu x hxS hux, hux⟩

private lemma complete_bipartite_of_common_neighbor {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hnb : ∀ u ∈ S, ∃ w ∈ Sᶜ, G.Adj u w)
    (heq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v)
    (hcomm : ∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ ≠ v₀ ∧ ∃ w₀ ∈ Sᶜ, G.Adj u₀ w₀ ∧ G.Adj v₀ w₀) :
    ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w := by
  obtain ⟨u₀, hu₀, v₀, hv₀, huv, w₀, hw₀, hadj_u₀, hadj_v₀⟩ := hcomm
  have hd_u₀v₀ : G.dist u₀ v₀ ≤ 2 := by
    calc G.dist u₀ v₀ ≤ G.dist u₀ w₀ + G.dist w₀ v₀ := hG.dist_triangle
      _ = 1 + 1 := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_u₀,
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj_v₀.symm]
      _ = 2 := rfl
  have hu₀_all : ∀ w ∈ Sᶜ, G.Adj u₀ w := by
    intro w hw
    have h1 : 0 < G.dist u₀ w := hG.pos_dist_of_ne (fun h ↦ by
      subst h; exact (Finset.mem_compl.mp hw) hu₀)
    have h2 : 0 < G.dist w v₀ := hG.pos_dist_of_ne (fun h ↦ by
      subst h; exact (Finset.mem_compl.mp hw) hv₀)
    have hsum := heq u₀ hu₀ v₀ hv₀ huv w hw
    exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  intro x hx w hw
  by_cases hxu : x = u₀
  · subst hxu; exact hu₀_all w hw
  · obtain ⟨w₁, hw₁, hxw₁⟩ := hnb x hx
    have hd_xu₀ : G.dist x u₀ ≤ 2 := by
      calc G.dist x u₀ ≤ G.dist x w₁ + G.dist w₁ u₀ := hG.dist_triangle
        _ = 1 + 1 := by
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxw₁,
            SimpleGraph.dist_eq_one_iff_adj.mpr (hu₀_all w₁ hw₁).symm]
        _ = 2 := rfl
    have h1 : 0 < G.dist x w := hG.pos_dist_of_ne (fun h ↦ by
      subst h; exact (Finset.mem_compl.mp hw) hx)
    have h2 : G.dist w u₀ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hu₀_all w hw).symm
    have hsum := heq x hx u₀ hu₀ hxu w hw
    exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)

private lemma exists_common_neighbor_of_three_le {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS3 : 3 ≤ S.card) (hSc : Sᶜ.Nonempty) (hbal : Sᶜ.card ≤ S.card + 1)
    (heq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v) :
    ∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ ≠ v₀ ∧ ∃ w₀ ∈ Sᶜ, G.Adj u₀ w₀ ∧ G.Adj v₀ w₀ := by
  classical
  obtain ⟨hindep, hnb⟩ := indep_and_neighbor_of_triangle_eq hG hSc heq
  by_contra hno
  push Not at hno
  let N : V → Finset V := fun u ↦ Sᶜ.filter (G.Adj u)
  have hN_mem : ∀ {u w}, w ∈ N u ↔ w ∈ Sᶜ ∧ G.Adj u w := fun {_ _} ↦ Finset.mem_filter
  have hN_ne : ∀ u ∈ S, (N u).Nonempty := fun u hu ↦ by
    obtain ⟨w, hw, hadj⟩ := hnb u hu
    exact ⟨w, hN_mem.mpr ⟨hw, hadj⟩⟩
  have hN_disj : Set.PairwiseDisjoint (S : Set V) N := by
    intro u hu v hv huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact hno u hu v hv huv w (hN_mem.mp hwu).1 (hN_mem.mp hwu).2 (hN_mem.mp hwv).2
  let U : Finset V := S.biUnion N
  have hU_sub : U ⊆ Sᶜ := fun w hw ↦ by
    obtain ⟨u, _, hwu⟩ := Finset.mem_biUnion.mp hw; exact (hN_mem.mp hwu).1
  have hU_card : U.card = ∑ u ∈ S, (N u).card := Finset.card_biUnion hN_disj
  have hS_le_U : S.card ≤ U.card := by
    rw [hU_card]
    calc S.card = ∑ _u ∈ S, 1 := by simp
      _ ≤ ∑ u ∈ S, (N u).card :=
        Finset.sum_le_sum fun u hu ↦ Finset.card_pos.mpr (hN_ne u hu)
  have hU_le_Sc : U.card ≤ Sᶜ.card := Finset.card_le_card hU_sub
  have hexists_third : ∀ u v : V, ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
    intro u v
    have hpos : 0 < (S \ {u, v}).card := by
      have := Finset.card_le_two (a := u) (b := v)
      have := Finset.le_card_sdiff ({u, v} : Finset V) S
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
    push Not at hw
    exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
  -- Subclaim A: No distinct u, v ∈ S have dist u v = 3.
  have hne3 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.dist u v ≠ 3 := by
    intro u hu v hv huv hd3
    obtain ⟨w, hwS, hwu, hwv⟩ := hexists_third u v
    obtain ⟨w', hw'⟩ := hN_ne w hwS
    obtain ⟨hw'Sc, hadj_w⟩ := hN_mem.mp hw'
    have hdu : 2 ≤ G.dist u w' := two_le_dist_of_ne_of_not_adj hG
      (fun h ↦ by subst h; exact (Finset.mem_compl.mp hw'Sc) hu)
      (fun h ↦ hno u hu w hwS hwu.symm w' hw'Sc h hadj_w)
    have hdv : 2 ≤ G.dist w' v := two_le_dist_of_ne_of_not_adj hG
      (fun h ↦ by subst h; exact (Finset.mem_compl.mp hw'Sc) hv)
      (fun h ↦ hno v hv w hwS hwv.symm w' hw'Sc h.symm hadj_w)
    have hsum := heq u hu v hv huv w' hw'Sc
    omega
  -- Subclaim B: No edges between N u and N v for distinct u, v ∈ S.
  have hno_cross : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ u' ∈ N u, ∀ v' ∈ N v, ¬ G.Adj u' v' := by
    intro u hu v hv huv u' hu' v' hv' hadj
    have hle3 : G.dist u v ≤ 3 := by
      calc G.dist u v ≤ G.dist u u' + G.dist u' v := hG.dist_triangle
        _ ≤ G.dist u u' + (G.dist u' v' + G.dist v' v) := Nat.add_le_add_left hG.dist_triangle _
        _ = 1 + (1 + 1) := by
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hN_mem.mp hu').2,
            SimpleGraph.dist_eq_one_iff_adj.mpr hadj,
            SimpleGraph.dist_eq_one_iff_adj.mpr (hN_mem.mp hv').2.symm]
        _ = 3 := rfl
    have hge2 := two_le_dist_of_ne_of_not_adj hG huv (hindep u hu v hv)
    have hne2 : G.dist u v ≠ 2 := fun hd2 ↦ by
      obtain ⟨x, hux, hxv⟩ := exists_common_neighbor_of_dist_eq_two hG hd2
      exact hno u hu v hv huv x (Finset.mem_compl.mpr fun hxS ↦ hindep u hu x hxS hux) hux hxv.symm
    exact hne3 u hu v hv huv (by omega)
  by_cases hUeq : U = Sᶜ
  · -- Case 1: U = Sᶜ. Then insert u₁ (N u₁) has no edges leaving it.
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let C : Finset V := insert u₁ (N u₁)
    have hu₂C : u₂ ∉ C := fun hmem ↦ by
      rcases Finset.mem_insert.mp hmem with h_eq | hmem'
      · exact hu₁₂ h_eq.symm
      · exact (Finset.mem_compl.mp (hN_mem.mp hmem').1) hu₂
    obtain ⟨a, haC, b, hbC, hab⟩ := exists_adj_leaving hG C (Finset.mem_insert_self _ _) hu₂C
    rcases Finset.mem_insert.mp haC with ha_eq | haN
    · rw [ha_eq] at hab
      exact hbC (Finset.mem_insert_of_mem (hN_mem.mpr
        ⟨Finset.mem_compl.mpr fun hbS ↦ hindep u₁ hu₁ b hbS hab, hab⟩))
    · by_cases hbS : b ∈ S
      · have hb_eq : b = u₁ := by
          by_contra hne
          exact hno b hbS u₁ hu₁ hne a (hN_mem.mp haN).1 hab.symm (hN_mem.mp haN).2
        exact hbC (hb_eq ▸ Finset.mem_insert_self _ _)
      · obtain ⟨v, hvS, hbv⟩ := Finset.mem_biUnion.mp (hUeq.symm ▸ Finset.mem_compl.mpr hbS)
        by_cases hvu : v = u₁
        · subst hvu; exact hbC (Finset.mem_insert_of_mem hbv)
        · exact hno_cross u₁ hu₁ v hvS (Ne.symm hvu) a haN b hbv hab
  · -- Case 2: U ⊂ Sᶜ, so U.card = S.card, Sᶜ.card = S.card + 1, and Sᶜ \ U = {z}.
    have hU_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, hUeq⟩)
    have hU_eq_S : U.card = S.card := by omega
    have hN_card_one : ∀ u ∈ S, (N u).card = 1 := by
      have hsum_eq : ∑ u ∈ S, (N u).card = ∑ _u ∈ S, 1 := by simp [← hU_card, hU_eq_S]
      exact fun u hu ↦ ((Finset.sum_eq_sum_iff_of_le
        (fun x hx ↦ Finset.card_pos.mpr (hN_ne x hx))).mp hsum_eq.symm u hu).symm
    have hN_unique : ∀ {u u'}, u ∈ S → u' ∈ N u → N u = {u'} := by
      intro u u' hu hu'
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hN_card_one u hu)
      have : u' = x := Finset.mem_singleton.mp (hx ▸ hu')
      subst this; exact hx
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hU_sub]; omega)
    have hadj_z : ∀ u ∈ S, ∀ u' ∈ N u, G.Adj u' z := by
      intro u hu u' hu'
      have hNu_eq := hN_unique hu hu'
      by_contra hnadj_z
      obtain ⟨v, hv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) u
      let C : Finset V := {u, u'}
      have hvC : v ∉ C := fun hmem ↦ by
        rcases Finset.mem_insert.mp hmem with h_eq | hmem'
        · exact hv.2 h_eq
        · have hv_eq : v = u' := Finset.mem_singleton.mp hmem'
          rw [hv_eq] at hv; exact (Finset.mem_compl.mp (hN_mem.mp hu').1) hv.1
      obtain ⟨a, haC, b, hbC, hab⟩ := exists_adj_leaving hG C (Finset.mem_insert_self _ _) hvC
      rcases Finset.mem_insert.mp haC with ha_eq | ha'
      · rw [ha_eq] at hab
        have hbN : b ∈ N u := hN_mem.mpr
          ⟨Finset.mem_compl.mpr fun hbS ↦ hindep u hu b hbS hab, hab⟩
        rw [hNu_eq, Finset.mem_singleton] at hbN
        exact hbC (by simp [C, hbN])
      · rw [Finset.mem_singleton.mp ha'] at hab
        by_cases hbS : b ∈ S
        · have hb_eq : b = u := by
            by_contra hne
            exact hno b hbS u hu hne u' (hN_mem.mp hu').1 hab.symm (hN_mem.mp hu').2
          exact hbC (by simp [C, hb_eq])
        · by_cases hbU : b ∈ U
          · obtain ⟨v₀, hv₀S, hbv₀⟩ := Finset.mem_biUnion.mp hbU
            by_cases hv₀u : v₀ = u
            · subst hv₀u; rw [hNu_eq, Finset.mem_singleton] at hbv₀; exact hbC (by simp [C, hbv₀])
            · exact hno_cross u hu v₀ hv₀S (Ne.symm hv₀u) u' hu' b hbv₀ hab
          · have hbz : b ∈ Sᶜ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbU⟩
            rw [hz_eq, Finset.mem_singleton] at hbz
            rw [hbz] at hab; exact hnadj_z hab
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨w, hwS, hwu, hwv⟩ := hexists_third u v
    obtain ⟨u', hu'⟩ := hN_ne u hu
    obtain ⟨v', hv'⟩ := hN_ne v hv
    obtain ⟨w', hw'⟩ := hN_ne w hwS
    have hduv_le4 : G.dist u v ≤ 4 := by
      calc G.dist u v ≤ G.dist u u' + G.dist u' v := hG.dist_triangle
        _ ≤ G.dist u u' + (G.dist u' z + G.dist z v) := Nat.add_le_add_left hG.dist_triangle _
        _ ≤ G.dist u u' + (G.dist u' z + (G.dist z v' + G.dist v' v)) :=
          Nat.add_le_add_left (Nat.add_le_add_left hG.dist_triangle _) _
        _ = 1 + (1 + (1 + 1)) := by
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hN_mem.mp hu').2,
            SimpleGraph.dist_eq_one_iff_adj.mpr (hadj_z u hu u' hu'),
            SimpleGraph.dist_eq_one_iff_adj.mpr (hadj_z v hv v' hv').symm,
            SimpleGraph.dist_eq_one_iff_adj.mpr (hN_mem.mp hv').2.symm]
        _ = 4 := rfl
    have hge3 : ∀ x ∈ S, x ≠ w → 3 ≤ G.dist x w' := by
      intro x hx hxw
      obtain ⟨x', hx'⟩ := hN_ne x hx
      have hw'Sc : w' ∈ Sᶜ := (hN_mem.mp hw').1
      have hge2 := two_le_dist_of_ne_of_not_adj hG
        (fun h ↦ by subst h; exact (Finset.mem_compl.mp hw'Sc) hx)
        (fun hadj ↦ hno x hx w hwS hxw w' hw'Sc hadj (hN_mem.mp hw').2)
      have hne2 : G.dist x w' ≠ 2 := fun hd2 ↦ by
        obtain ⟨y, hxy, hyw'⟩ := exists_common_neighbor_of_dist_eq_two hG hd2
        have hyN : y ∈ N x := hN_mem.mpr
          ⟨Finset.mem_compl.mpr fun hyS ↦ hindep x hx y hyS hxy, hxy⟩
        rw [hN_unique hx hx', Finset.mem_singleton] at hyN
        rw [hyN] at hyw'
        exact hno_cross x hx w hwS hxw x' hx' w' hw' hyw'
      omega
    have hduw' := hge3 u hu hwu.symm
    have hdvw' : 3 ≤ G.dist w' v := by rw [G.dist_comm]; exact hge3 v hv hwv.symm
    have hsum := heq u hu v hv huv w' (hN_mem.mp hw').1
    omega

private lemma equality_case_of_triangle_inequality_of_three_le {G : SimpleGraph V}
    (hG : G.Connected) {S : Finset V} (hS3 : 3 ≤ S.card) (hSc : Sᶜ.Nonempty)
    (hbal : Sᶜ.card ≤ S.card + 1)
    (heq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v) :
    inducedEdgeCount G S = 0 ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w := by
  obtain ⟨hindep, hnb⟩ := indep_and_neighbor_of_triangle_eq hG hSc heq
  exact ⟨(inducedEdgeCount_eq_zero_iff G S).mpr hindep,
    complete_bipartite_of_common_neighbor hG hnb heq
      (exists_common_neighbor_of_three_le hG hS3 hSc hbal heq)⟩

/-- Structural characterization of triangle-inequality equality on graphs with at least 7 vertices.
If `S` has size within `1` of `Sᶜ` and every pair of distinct vertices in `S` achieves triangle
equality through every vertex of `Sᶜ`, then `S` is independent and all edges between `S` and `Sᶜ`
are present. -/
theorem equality_case_of_triangle_inequality {G : SimpleGraph V} (hG : G.Connected)
    (hn : 7 ≤ Fintype.card V) {S : Finset V}
    (hbal : S.card = Sᶜ.card - 1 ∨ S.card = Sᶜ.card ∨ S.card = Sᶜ.card + 1)
    (heq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v) :
    inducedEdgeCount G S = 0 ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w := by
  have hsum := card_add_compl_card S
  exact equality_case_of_triangle_inequality_of_three_le hG (by omega)
    (Finset.card_pos.mp (by omega)) (by omega) heq

end EqualityCase

/-! ### 3. Theorem 3.3: Minimum Cheeger Constant on Even-Order Graphs -/

section EvenCase

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma completeBipartite_iso_of_bipartition {G : SimpleGraph V} {m : ℕ}
    {S : Finset V} (hS : S.card = m) (hSc : Sᶜ.card = m)
    (heS : inducedEdgeCount G S = 0) (heSc : inducedEdgeCount G Sᶜ = 0)
    (hcross : ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) :
    Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin m)) := by
  have hS_ind := (inducedEdgeCount_eq_zero_iff G S).mp heS
  have hSc_ind := (inducedEdgeCount_eq_zero_iff G Sᶜ).mp heSc
  let eS : {v : V // v ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hS])
  let eSc : {v : V // v ∉ S} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by
      have h1 : Fintype.card {v : V // v ∉ S} = Fintype.card {v : V // v ∈ Sᶜ} :=
        Fintype.card_congr
          { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mpr hv⟩
            invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mp hv⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, Fintype.card_coe, hSc])
  let e : V ≃ Fin m ⊕ Fin m := (Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumCongr eS eSc)
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos,
      Equiv.sumCompl_symm_apply_of_neg, hx, hy, not_false_eq_true, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, completeBipartiteGraph]
  · simp [hS_ind x hx y hy]
  · simp [hcross x hx y (Finset.mem_compl.mpr hy)]
  · simp [(hcross y hy x (Finset.mem_compl.mpr hx)).symm]
  · simp [hSc_ind x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy)]

private lemma even_ratio_le {a b m : ℕ} (hm : 1 ≤ m) (hsum : a + b = 2 * m) (hb : m ≤ b) :
    2 * ((a : ℝ) - 1) / (b : ℝ) ≤ 2 * ((m : ℝ) - 1) / (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb_ge : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hcast : (a : ℝ) + (b : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hsum
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma even_ratio_lt {a b m : ℕ} (hm : 1 ≤ m) (hsum : a + b = 2 * m) (hb : m < b) :
    2 * ((a : ℝ) - 1) / (b : ℝ) < 2 * ((m : ℝ) - 1) / (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb_gt : (m : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hcast : (a : ℝ) + (b : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hsum
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma even_vol_le {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm : 1 ≤ m) (hn : Fintype.card V = 2 * m)
    {A : Finset V} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) (hle : A.card ≤ Aᶜ.card) :
    (m : ℝ) * (distVol G A : ℝ) ≤ (3 * (m : ℝ) - 2) * (distSum G A Aᶜ : ℝ) := by
  have hsum : A.card + Aᶜ.card = 2 * m := by rw [card_add_compl_card, hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcut_pos : (0 : ℝ) < (distSum G A Aᶜ : ℝ) :=
    Nat.cast_pos.mpr (distSum_pos_of_connected hG hA (compl_nonempty_of_ne_univ hA'))
  have hdAA : (distSum G A A : ℝ) ≤ (2 * ((m : ℝ) - 1) / (m : ℝ)) * (distSum G A Aᶜ : ℝ) :=
    (distSum_le_triangle_bound hG hA hA').trans
      (mul_le_mul_of_nonneg_right (even_ratio_le hm hsum (by omega)) hcut_pos.le)
  have hmul : (m : ℝ) * (distSum G A A : ℝ) ≤ 2 * ((m : ℝ) - 1) * (distSum G A Aᶜ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hdAA hm_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne'] at this
  have hvol_eq : (distVol G A : ℝ) = (distSum G A A : ℝ) + (distSum G A Aᶜ : ℝ) := by
    exact_mod_cast distVol_eq_distSum_add_cut G A
  nlinarith

/-- Lower bound on the distance Cheeger constant of a connected graph on `n = 2m` vertices. -/
theorem minimum_cheeger_constant_even_le {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm : 1 ≤ m) (hn : Fintype.card V = 2 * m) :
    (Fintype.card V : ℝ) / (3 * (Fintype.card V : ℝ) - 4) ≤ distCheeger G := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S, hS, hS', hvol, hEq⟩ := exists_cheegerPartition G
  rw [← hEq, distConductance_def, min_eq_left (by exact_mod_cast hvol), even_frac_eq hm hn]
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hvol_pos : (0 : ℝ) < (distVol G S : ℝ) :=
    Nat.cast_pos.mpr (distVol_pos_of_connected hG hS)
  rw [div_le_div_iff₀ (by linarith) hvol_pos]
  by_cases hle : S.card ≤ Sᶜ.card
  · linarith [even_vol_le hG hm hn hS hS' hle]
  · have hvol_le : (distVol G S : ℝ) ≤ (distVol G Sᶜ : ℝ) := by exact_mod_cast hvol
    have h2 := even_vol_le hG hm hn (compl_nonempty_of_ne_univ hS')
      (compl_ne_univ_of_nonempty hS) (by rw [compl_compl]; omega)
    rw [compl_compl, distSum_comm G Sᶜ S] at h2
    nlinarith

/-- Equality characterization for the minimum distance Cheeger constant on `n = 2m` vertices:
`h_G = n / (3n - 4)` if and only if `G` is isomorphic to the balanced complete bipartite graph
`K_{m, m}`. -/
theorem minimum_cheeger_constant_even_eq_iff {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm : 1 ≤ m) (hn : Fintype.card V = 2 * m) :
    distCheeger G = (Fintype.card V : ℝ) / (3 * (Fintype.card V : ℝ) - 4) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin m)) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hfrac_eq := even_frac_eq hm hn
  constructor
  · intro hcheeg
    obtain ⟨S, hS, hS', hvol, hEq⟩ := exists_cheegerPartition G
    have hSc : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hS'
    have hSc' : Sᶜ ≠ Finset.univ := compl_ne_univ_of_nonempty hS
    have hsum : S.card + Sᶜ.card = 2 * m := by rw [card_add_compl_card, hn]
    have hcut_pos : (0 : ℝ) < (distSum G S Sᶜ : ℝ) :=
      Nat.cast_pos.mpr (distSum_pos_of_connected hG hS hSc)
    have hvol_pos : (0 : ℝ) < (distVol G S : ℝ) :=
      Nat.cast_pos.mpr (distVol_pos_of_connected hG hS)
    have hcond_eq : (distSum G S Sᶜ : ℝ) / (distVol G S : ℝ) = (m : ℝ) / (3 * (m : ℝ) - 2) := by
      rw [← hfrac_eq, ← hcheeg, ← hEq, distConductance_def, min_eq_left (by exact_mod_cast hvol)]
    have hvol_exact : (m : ℝ) * (distVol G S : ℝ) = (3 * (m : ℝ) - 2) * (distSum G S Sᶜ : ℝ) := by
      rw [div_eq_div_iff hvol_pos.ne' (by linarith)] at hcond_eq; linarith
    have hvol_split : (distVol G S : ℝ) = (distSum G S S : ℝ) + (distSum G S Sᶜ : ℝ) := by
      exact_mod_cast distVol_eq_distSum_add_cut G S
    -- Rule out Sᶜ.card < S.card.
    have hle : S.card ≤ Sᶜ.card := by
      by_contra hlt; push Not at hlt
      have htri := distSum_le_triangle_bound hG hSc hSc'
      rw [compl_compl, distSum_comm G Sᶜ S] at htri
      have hdSc : (distSum G Sᶜ Sᶜ : ℝ) < (2 * ((m : ℝ) - 1) / (m : ℝ)) * (distSum G S Sᶜ : ℝ) :=
        lt_of_le_of_lt htri (mul_lt_mul_of_pos_right
          (even_ratio_lt hm (by omega) (by omega)) hcut_pos)
      have hvolc_eq : (distVol G Sᶜ : ℝ) = (distSum G Sᶜ Sᶜ : ℝ) + (distSum G S Sᶜ : ℝ) := by
        have := distVol_eq_distSum_add_cut G Sᶜ
        rw [compl_compl, distSum_comm G Sᶜ S] at this; exact_mod_cast this
      have hvol_le : (distVol G S : ℝ) ≤ (distVol G Sᶜ : ℝ) := by exact_mod_cast hvol
      have hmul : (m : ℝ) * (distSum G Sᶜ Sᶜ : ℝ) < 2 * ((m : ℝ) - 1) * (distSum G S Sᶜ : ℝ) := by
        have := mul_lt_mul_of_pos_left hdSc hm_pos
        rwa [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne'] at this
      nlinarith
    -- Now S.card ≤ Sᶜ.card; equality forces S.card = Sᶜ.card = m and triangle equality.
    have htri := distSum_le_triangle_bound hG hS hS'
    have hratio := even_ratio_le hm hsum (by omega)
    have hdSS_eq : (distSum G S S : ℝ) = (2 * ((m : ℝ) - 1) / (m : ℝ)) * (distSum G S Sᶜ : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hm_pos.ne']; nlinarith
    have hratio_eq : 2 * ((S.card : ℝ) - 1) / (Sᶜ.card : ℝ) = 2 * ((m : ℝ) - 1) / (m : ℝ) :=
      le_antisymm hratio (le_of_mul_le_mul_right (by linarith) hcut_pos)
    have hSc_eq_m : Sᶜ.card = m := by
      have hSc_pos : (0 : ℝ) < (Sᶜ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSc)
      rw [div_eq_div_iff hSc_pos.ne' hm_pos.ne'] at hratio_eq
      have hcast : (S.card : ℝ) + (Sᶜ.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hsum
      exact_mod_cast (by nlinarith : (Sᶜ.card : ℝ) = (m : ℝ))
    have hS_eq_m : S.card = m := by omega
    have htri_eq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w ∈ Sᶜ, G.dist u v = G.dist u w + G.dist w v := by
      rw [← distSum_eq_triangle_bound_iff hG hS hS', hdSS_eq, hratio_eq]
    -- Show e(S) = 0 and all cross edges between S and Sᶜ exist for m = 1, m = 2, and m ≥ 3.
    have hstruct : inducedEdgeCount G S = 0 ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w := by
      by_cases hm1 : m = 1
      · obtain ⟨hindep, hnb⟩ := indep_and_neighbor_of_triangle_eq hG hSc htri_eq
        refine ⟨(inducedEdgeCount_eq_zero_iff G S).mpr hindep, ?_⟩
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by omega : Sᶜ.card = 1)
        intro x hx y hy
        obtain ⟨w', hw', hadj⟩ := hnb x hx
        have hy' : y = w := Finset.mem_singleton.mp (hw_eq ▸ hy)
        have hw'' : w' = w := Finset.mem_singleton.mp (hw_eq ▸ hw')
        rwa [hy', ← hw'']
      · by_cases hm2 : m = 2
        · obtain ⟨hindep, hnb⟩ := indep_and_neighbor_of_triangle_eq hG hSc htri_eq
          refine ⟨(inducedEdgeCount_eq_zero_iff G S).mpr hindep,
            complete_bipartite_of_common_neighbor hG hnb htri_eq ?_⟩
          by_contra hno; push Not at hno
          obtain ⟨u, v, huv, hS_eq⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
          have huS : u ∈ S := hS_eq ▸ Finset.mem_insert_self _ _
          have hvS : v ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          obtain ⟨u', hu'Sc, huu'⟩ := hnb u huS
          obtain ⟨v', hv'Sc, hvv'⟩ := hnb v hvS
          have hu'v' : u' ≠ v' := fun h ↦ by
            subst h; exact hno u huS v hvS huv u' hu'Sc huu' hvv'
          have hSc_eq : Sᶜ = {u', v'} := (Finset.eq_of_subset_of_card_le
            (fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hu'Sc
              · rw [Finset.mem_singleton.mp hx']; exact hv'Sc)
            (by rw [Finset.card_pair hu'v']; omega)).symm
          have hadj_u'v' : G.Adj u' v' := by
            let C : Finset V := {u, u'}
            have hvC : v ∉ C := fun hmem ↦ by
              rcases Finset.mem_insert.mp hmem with h_eq | hmem'
              · exact huv h_eq.symm
              · rw [Finset.mem_singleton.mp hmem'] at hvS; exact (Finset.mem_compl.mp hu'Sc) hvS
            obtain ⟨a, haC, b, hbC, hab⟩ :=
              exists_adj_leaving hG C (Finset.mem_insert_self _ _) hvC
            rcases Finset.mem_insert.mp haC with ha_eq | ha'
            · rw [ha_eq] at hab
              have hbSc : b ∈ Sᶜ := Finset.mem_compl.mpr fun hbS ↦ hindep u huS b hbS hab
              rw [hSc_eq, Finset.mem_insert, Finset.mem_singleton] at hbSc
              rcases hbSc with hb_eq | hb_eq
              · rw [hb_eq] at hbC; exact absurd (by simp [C]) hbC
              · rw [hb_eq] at hab; exact absurd hab (fun h ↦ hno u huS v hvS huv v' hv'Sc h hvv')
            · rw [Finset.mem_singleton.mp ha'] at hab
              by_cases hbS : b ∈ S
              · rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hbS
                rcases hbS with hb_eq | hb_eq
                · rw [hb_eq] at hbC; exact absurd (by simp [C]) hbC
                · rw [hb_eq] at hab
                  exact absurd hab.symm (fun h ↦ hno u huS v hvS huv u' hu'Sc huu' h)
              · have hbSc : b ∈ Sᶜ := Finset.mem_compl.mpr hbS
                rw [hSc_eq, Finset.mem_insert, Finset.mem_singleton] at hbSc
                rcases hbSc with hb_eq | hb_eq
                · rw [hb_eq] at hab; exact absurd hab (G.loopless.irrefl u')
                · rwa [hb_eq] at hab
          have hd_Sc : distSum G Sᶜ Sᶜ = 2 := by
            rw [distSum_def, hSc_eq]
            simp only [Finset.sum_pair hu'v', SimpleGraph.dist_self, zero_add, add_zero]
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_u'v',
              SimpleGraph.dist_eq_one_iff_adj.mpr hadj_u'v'.symm]
          have hduv_ge3 : 3 ≤ G.dist u v := by
            have hge2 := two_le_dist_of_ne_of_not_adj hG huv (hindep u huS v hvS)
            have hne2 : G.dist u v ≠ 2 := fun hd2 ↦ by
              obtain ⟨x, hux, hxv⟩ := exists_common_neighbor_of_dist_eq_two hG hd2
              exact hno u huS v hvS huv x (Finset.mem_compl.mpr fun hxS ↦ hindep u huS x hxS hux)
                hux hxv.symm
            omega
          have hd_S : 6 ≤ distSum G S S := by
            rw [distSum_def, hS_eq]
            simp only [Finset.sum_pair huv, SimpleGraph.dist_self, zero_add, add_zero]
            have : G.dist v u = G.dist u v := G.dist_comm
            omega
          have hv1 := distVol_eq_distSum_add_cut G S
          have hv2 := distVol_eq_distSum_add_cut G Sᶜ
          rw [compl_compl, distSum_comm G Sᶜ S] at hv2
          omega
        · exact equality_case_of_triangle_inequality_of_three_le hG (by omega) hSc
            (by omega) htri_eq
    obtain ⟨heS, hcross⟩ := hstruct
    have hdSS : distSum G S S = 2 * m * (m - 1) := by
      have h := distSum_add_two_mul_inducedEdgeCount hG hSc hcross
      rw [heS, hS_eq_m] at h; omega
    have hcross' : ∀ u ∈ Sᶜ, ∀ w ∈ (Sᶜ)ᶜ, G.Adj u w := fun u hu w hw ↦
      (hcross w (by rwa [compl_compl] at hw) u hu).symm
    have hdSc : distSum G Sᶜ Sᶜ + 2 * inducedEdgeCount G Sᶜ = 2 * m * (m - 1) := by
      have h := distSum_add_two_mul_inducedEdgeCount hG (by rwa [compl_compl]) hcross'
      rw [hSc_eq_m] at h; exact h
    have hv1 := distVol_eq_distSum_add_cut G S
    have hv2 := distVol_eq_distSum_add_cut G Sᶜ
    rw [compl_compl, distSum_comm G Sᶜ S] at hv2
    exact completeBipartite_iso_of_bipartition hS_eq_m hSc_eq_m heS (by omega) hcross
  · rintro ⟨e⟩
    let S : Finset V := Finset.univ.filter fun v ↦ (e v).isLeft = true
    have hmemS : ∀ v : V, v ∈ S ↔ (e v).isLeft = true := fun v ↦ by simp [S]
    have hS_eq : S = Finset.univ.image (fun i : Fin m ↦ e.symm (.inl i)) := by
      ext v
      simp only [hmemS, Finset.mem_image, Finset.mem_univ, true_and]
      cases h : e v with
      | inl i => exact ⟨fun _ ↦ ⟨i, by rw [← h, e.symm_apply_apply]⟩, fun _ ↦ rfl⟩
      | inr j =>
        exact ⟨fun hc ↦ by simp at hc, fun ⟨i, hi⟩ ↦ by
          have := congrArg e hi; simp [h] at this⟩
    have hS_card : S.card = m := by
      have hinj : Function.Injective (fun i : Fin m ↦ e.symm (.inl i)) :=
        fun _ _ h ↦ Sum.inl.inj (e.symm.toEquiv.injective h)
      rw [hS_eq, Finset.card_image_of_injective _ hinj]
      simp
    have hSc_card : Sᶜ.card = m := by have := card_add_compl_card S; omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : S ≠ Finset.univ := fun h ↦ by
      have := congrArg Finset.card h; simp [hS_card, hn] at this; omega
    have heS : inducedEdgeCount G S = 0 := by
      rw [inducedEdgeCount_eq_zero_iff]
      intro u hu v hv hadj
      have hadj' : (completeBipartiteGraph (Fin m) (Fin m)).Adj (e u) (e v) :=
        e.map_rel_iff.mpr hadj
      have hlu := (hmemS u).mp hu
      have hlv := (hmemS v).mp hv
      cases h1 : e u <;> cases h2 : e v
      all_goals
        rw [h1] at hlu hadj'
        rw [h2] at hlv hadj'
        simp [completeBipartiteGraph] at hlu hlv hadj'
    have heSc : inducedEdgeCount G Sᶜ = 0 := by
      rw [inducedEdgeCount_eq_zero_iff]
      intro u hu v hv hadj
      have hadj' : (completeBipartiteGraph (Fin m) (Fin m)).Adj (e u) (e v) :=
        e.map_rel_iff.mpr hadj
      have hlu : (e u).isLeft ≠ true := fun h ↦ (Finset.mem_compl.mp hu) ((hmemS u).mpr h)
      have hlv : (e v).isLeft ≠ true := fun h ↦ (Finset.mem_compl.mp hv) ((hmemS v).mpr h)
      cases h1 : e u <;> cases h2 : e v
      all_goals
        rw [h1] at hlu hadj'
        rw [h2] at hlv hadj'
        simp [completeBipartiteGraph] at hlu hlv hadj'
    have hcross : ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w := by
      intro u hu w hw
      rw [← e.map_rel_iff]
      have hlu := (hmemS u).mp hu
      have hlw : (e w).isLeft ≠ true := fun h ↦ (Finset.mem_compl.mp hw) ((hmemS w).mpr h)
      cases h1 : e u <;> cases h2 : e w
      all_goals
        rw [h1] at hlu
        rw [h2] at hlw
        simp [completeBipartiteGraph] at hlu hlw ⊢
    have hcross' : ∀ u ∈ Sᶜ, ∀ w ∈ (Sᶜ)ᶜ, G.Adj u w := fun u hu w hw ↦
      (hcross w (by rwa [compl_compl] at hw) u hu).symm
    have hdSS : distSum G S S = 2 * m * (m - 1) := by
      have h := distSum_add_two_mul_inducedEdgeCount hG hSc_ne hcross
      rw [heS, hS_card] at h; omega
    have hdSc : distSum G Sᶜ Sᶜ = 2 * m * (m - 1) := by
      have h := distSum_add_two_mul_inducedEdgeCount hG (by rwa [compl_compl]) hcross'
      rw [heSc, hSc_card] at h; omega
    have hcut : distSum G S Sᶜ = m * m := by
      rw [distSum_completeBipartite_cross hcross, hS_card, hSc_card]
    have hvolS : distVol G S = 2 * m * (m - 1) + m * m := by
      rw [distVol_eq_distSum_add_cut, hdSS, hcut]
    have hvolSc : distVol G Sᶜ = 2 * m * (m - 1) + m * m := by
      rw [distVol_eq_distSum_add_cut, compl_compl, distSum_comm G Sᶜ S, hdSc, hcut]
    have hcond : distConductance G S = (m : ℝ) / (3 * (m : ℝ) - 2) := by
      rw [distConductance_def, hvolS, hvolSc, min_self, hcut]
      have hcast : ((2 * m * (m - 1) + m * m : ℕ) : ℝ) = (m : ℝ) * (3 * (m : ℝ) - 2) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub hm, Nat.cast_one]
        ring
      rw [hcast, Nat.cast_mul, div_eq_div_iff (by nlinarith) (by linarith)]
      ring
    exact le_antisymm
      ((distCheeger_le_distConductance G hS_ne hS').trans (by rw [hcond, hfrac_eq]))
      (minimum_cheeger_constant_even_le hG hm hn)

end EvenCase

/-! ### 4. Theorem 3.4: Minimum Cheeger Constant on Odd-Order Graphs & Erratum -/

section OddCase

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma odd_ratio_le {a b m : ℕ} (hm : 1 ≤ m) (hsum : a + b = 2 * m + 1) (hb : m + 1 ≤ b) :
    2 * ((a : ℝ) - 1) / (b : ℝ) ≤ 2 * ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb_ge : (m : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hcast : (a : ℝ) + (b : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hsum
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma odd_vol_le {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm : 1 ≤ m) (hn : Fintype.card V = 2 * m + 1)
    {A : Finset V} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) (hle : A.card ≤ Aᶜ.card) :
    ((m : ℝ) + 1) * (distVol G A : ℝ) ≤ (3 * (m : ℝ) - 1) * (distSum G A Aᶜ : ℝ) := by
  have hsum : A.card + Aᶜ.card = 2 * m + 1 := by rw [card_add_compl_card, hn]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcut_pos : (0 : ℝ) < (distSum G A Aᶜ : ℝ) :=
    Nat.cast_pos.mpr (distSum_pos_of_connected hG hA (compl_nonempty_of_ne_univ hA'))
  have hdAA : (distSum G A A : ℝ) ≤
      (2 * ((m : ℝ) - 1) / ((m : ℝ) + 1)) * (distSum G A Aᶜ : ℝ) :=
    (distSum_le_triangle_bound hG hA hA').trans
      (mul_le_mul_of_nonneg_right (odd_ratio_le hm hsum (by omega)) hcut_pos.le)
  have hmul : ((m : ℝ) + 1) * (distSum G A A : ℝ) ≤ 2 * ((m : ℝ) - 1) * (distSum G A Aᶜ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hdAA hm1_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hm1_pos.ne'] at this
  have hvol_eq : (distVol G A : ℝ) = (distSum G A A : ℝ) + (distSum G A Aᶜ : ℝ) := by
    exact_mod_cast distVol_eq_distSum_add_cut G A
  nlinarith

/-- Lower bound on the distance Cheeger constant of a connected graph on `n = 2m + 1` vertices. -/
theorem minimum_cheeger_constant_odd_le {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm : 1 ≤ m) (hn : Fintype.card V = 2 * m + 1) :
    ((Fintype.card V : ℝ) + 1) / (3 * (Fintype.card V : ℝ) - 5) ≤ distCheeger G := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S, hS, hS', hvol, hEq⟩ := exists_cheegerPartition G
  rw [← hEq, distConductance_def, min_eq_left (by exact_mod_cast hvol), odd_frac_eq hm hn]
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hvol_pos : (0 : ℝ) < (distVol G S : ℝ) :=
    Nat.cast_pos.mpr (distVol_pos_of_connected hG hS)
  rw [div_le_div_iff₀ (by linarith) hvol_pos]
  by_cases hle : S.card ≤ Sᶜ.card
  · linarith [odd_vol_le hG hm hn hS hS' hle]
  · have hvol_le : (distVol G S : ℝ) ≤ (distVol G Sᶜ : ℝ) := by exact_mod_cast hvol
    have h2 := odd_vol_le hG hm hn (compl_nonempty_of_ne_univ hS')
      (compl_ne_univ_of_nonempty hS) (by rw [compl_compl]; omega)
    rw [compl_compl, distSum_comm G Sᶜ S] at h2
    nlinarith

private lemma connected_card_three_isCompleteBipartitePlusEdges {G : SimpleGraph V}
    (hG : G.Connected) (hn : Fintype.card V = 3) :
    IsCompleteBipartitePlusEdges G 1 2 := by
  classical
  have hcard_univ : (Finset.univ : Finset V).card = 3 := by rw [Finset.card_univ, hn]
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset V).card)
  have hrem : (Finset.univ \ ({a, b} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_univ, Finset.card_pair hab]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem
  have hall : ∀ x : V, x = a ∨ x = b ∨ x = c := fun x ↦ by
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hx : x ∈ Finset.univ \ ({a, b} : Finset V) := by simp [hxa, hxb]
        rw [hc_eq, Finset.mem_singleton] at hx
        exact Or.inr (Or.inr hx)
  have hnb : ∀ x : V, ∃ y : V, G.Adj x y := fun x ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hn]; decide)
    obtain ⟨z, hzx⟩ := exists_ne x
    obtain ⟨w, hwC, y, _, hwy⟩ := exists_adj_leaving hG ({x} : Finset V) (u := x) (v := z)
      (Finset.mem_singleton_self x) (by simp [hzx])
    rw [Finset.mem_singleton.mp hwC] at hwy
    exact ⟨y, hwy⟩
  -- Every vertex has a neighbor in {a, b, c}, so at least two of the 3 pairs are adjacent.
  have hstar : ∃ u : V, ∀ w : V, w ≠ u → G.Adj u w := by
    have h1 : G.Adj a b ∨ G.Adj a c := by
      obtain ⟨y, hay⟩ := hnb a
      rcases hall y with rfl | rfl | rfl
      · exact absurd hay (G.loopless.irrefl _)
      · exact Or.inl hay
      · exact Or.inr hay
    have h2 : G.Adj b a ∨ G.Adj b c := by
      obtain ⟨y, hby⟩ := hnb b
      rcases hall y with rfl | rfl | rfl
      · exact Or.inl hby
      · exact absurd hby (G.loopless.irrefl _)
      · exact Or.inr hby
    have h3 : G.Adj c a ∨ G.Adj c b := by
      obtain ⟨y, hcy⟩ := hnb c
      rcases hall y with rfl | rfl | rfl
      · exact Or.inl hcy
      · exact Or.inr hcy
      · exact absurd hcy (G.loopless.irrefl _)
    by_cases hab' : G.Adj a b
    · rcases h3 with hca' | hcb'
      · exact ⟨a, fun w hw ↦ by
          rcases hall w with rfl | rfl | rfl
          · exact absurd rfl hw
          · exact hab'
          · exact hca'.symm⟩
      · exact ⟨b, fun w hw ↦ by
          rcases hall w with rfl | rfl | rfl
          · exact hab'.symm
          · exact absurd rfl hw
          · exact hcb'.symm⟩
    · have hac' : G.Adj a c := h1.resolve_left hab'
      have hbc' : G.Adj b c := h2.resolve_left (fun h ↦ hab' h.symm)
      exact ⟨c, fun w hw ↦ by
        rcases hall w with rfl | rfl | rfl
        · exact hac'.symm
        · exact hbc'.symm
        · exact absurd rfl hw⟩
  obtain ⟨u, hu⟩ := hstar
  rw [isCompleteBipartitePlusEdges_def]
  have hcard_c : ({u}ᶜ : Finset V).card = 2 := by
    have := card_add_compl_card ({u} : Finset V)
    rw [Finset.card_singleton, hn] at this; omega
  refine ⟨{u}, Finset.card_singleton u, hcard_c, ?_, ?_, ?_⟩
  · rw [inducedEdgeCount_eq_zero_iff]
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact G.loopless.irrefl u
  · intro x hx w hw
    rw [Finset.mem_singleton.mp hx]
    exact hu w (fun h ↦ by subst h; exact (Finset.mem_compl.mp hw) (Finset.mem_singleton_self _))
  · have h2e := two_mul_inducedEdgeCount_eq_sum G ({u}ᶜ : Finset V)
    have hsum_le : ∑ x ∈ ({u}ᶜ : Finset V), ∑ y ∈ ({u}ᶜ : Finset V),
        (if G.Adj x y then (1 : ℕ) else 0) ≤ 4 := by
      calc ∑ x ∈ ({u}ᶜ : Finset V), ∑ y ∈ ({u}ᶜ : Finset V),
              (if G.Adj x y then (1 : ℕ) else 0)
          ≤ ∑ _x ∈ ({u}ᶜ : Finset V), ∑ _y ∈ ({u}ᶜ : Finset V), (1 : ℕ) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
        _ = 4 := by simp [hcard_c]
    omega

private lemma odd_equality_of_le {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm3 : 3 ≤ m) (hn : Fintype.card V = 2 * m + 1)
    {A : Finset V} (hA : A.Nonempty) (hA' : A ≠ Finset.univ)
    (hle : A.card ≤ Aᶜ.card) (hvol_le : distVol G A ≤ distVol G Aᶜ)
    (hvol_exact : ((m : ℝ) + 1) * (distVol G A : ℝ) = (3 * (m : ℝ) - 1) * (distSum G A Aᶜ : ℝ)) :
    IsCompleteBipartitePlusEdges G m (2 * m) := by
  have hm : 1 ≤ m := by omega
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hAc : Aᶜ.Nonempty := compl_nonempty_of_ne_univ hA'
  have hsum : A.card + Aᶜ.card = 2 * m + 1 := by rw [card_add_compl_card, hn]
  have hcut_pos : (0 : ℝ) < (distSum G A Aᶜ : ℝ) :=
    Nat.cast_pos.mpr (distSum_pos_of_connected hG hA hAc)
  have htri := distSum_le_triangle_bound hG hA hA'
  have hratio := odd_ratio_le hm hsum (by omega)
  have hvol_split : (distVol G A : ℝ) = (distSum G A A : ℝ) + (distSum G A Aᶜ : ℝ) := by
    exact_mod_cast distVol_eq_distSum_add_cut G A
  have hdAA_eq : (distSum G A A : ℝ) =
      (2 * ((m : ℝ) - 1) / ((m : ℝ) + 1)) * (distSum G A Aᶜ : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hm1_pos.ne']; nlinarith
  have hratio_eq : 2 * ((A.card : ℝ) - 1) / (Aᶜ.card : ℝ) = 2 * ((m : ℝ) - 1) / ((m : ℝ) + 1) :=
    le_antisymm hratio (le_of_mul_le_mul_right (by linarith) hcut_pos)
  have hAc_eq : Aᶜ.card = m + 1 := by
    have hAc_pos : (0 : ℝ) < (Aᶜ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAc)
    rw [div_eq_div_iff hAc_pos.ne' hm1_pos.ne'] at hratio_eq
    have hcast : (A.card : ℝ) + (Aᶜ.card : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hsum
    exact_mod_cast (by nlinarith : (Aᶜ.card : ℝ) = (m : ℝ) + 1)
  have hA_eq : A.card = m := by omega
  have htri_eq : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ w ∈ Aᶜ, G.dist u v = G.dist u w + G.dist w v := by
    rw [← distSum_eq_triangle_bound_iff hG hA hA', hdAA_eq, hratio_eq]
  obtain ⟨heA, hcross⟩ := equality_case_of_triangle_inequality hG (by omega)
    (Or.inl (by omega)) htri_eq
  have hdAA : distSum G A A = 2 * m * (m - 1) := by
    have h := distSum_add_two_mul_inducedEdgeCount hG hAc hcross
    rw [heA, hA_eq] at h; omega
  have hcross' : ∀ u ∈ Aᶜ, ∀ w ∈ (Aᶜ)ᶜ, G.Adj u w := fun u hu w hw ↦
    (hcross w (by rwa [compl_compl] at hw) u hu).symm
  have hdAc : distSum G Aᶜ Aᶜ + 2 * inducedEdgeCount G Aᶜ = 2 * (m + 1) * m := by
    have h := distSum_add_two_mul_inducedEdgeCount hG (by rwa [compl_compl]) hcross'
    rw [hAc_eq] at h; simpa using h
  have hv1 := distVol_eq_distSum_add_cut G A
  have hv2 := distVol_eq_distSum_add_cut G Aᶜ
  rw [compl_compl, distSum_comm G Aᶜ A] at hv2
  have hmul : 2 * (m + 1) * m = 2 * m * (m - 1) + 4 * m := by zify [hm]; ring
  rw [isCompleteBipartitePlusEdges_def]
  exact ⟨A, hA_eq, hAc_eq, heA, hcross, by omega⟩

/-- Sharp equality characterization for the minimum distance Cheeger constant on `n = 2m + 1`
vertices (`n ≠ 5`): `h_G = (n + 1) / (3n - 5)` if and only if `G` is obtained from `K_{m, m+1}`
by embedding at most `2m` edges in the larger part. -/
theorem minimum_cheeger_constant_odd_eq_iff {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm : 1 ≤ m) (hn : Fintype.card V = 2 * m + 1) (hn5 : Fintype.card V ≠ 5) :
    distCheeger G = ((Fintype.card V : ℝ) + 1) / (3 * (Fintype.card V : ℝ) - 5) ↔
      IsCompleteBipartitePlusEdges G m (2 * m) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfrac_eq := odd_frac_eq hm hn
  constructor
  · intro hcheeg
    by_cases hm1 : m = 1
    · subst hm1; exact connected_card_three_isCompleteBipartitePlusEdges hG hn
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨S, hS, hS', hvol, hEq⟩ := exists_cheegerPartition G
      have hvol_pos : (0 : ℝ) < (distVol G S : ℝ) :=
        Nat.cast_pos.mpr (distVol_pos_of_connected hG hS)
      have hcond_eq : (distSum G S Sᶜ : ℝ) / (distVol G S : ℝ) =
          ((m : ℝ) + 1) / (3 * (m : ℝ) - 1) := by
        rw [← hfrac_eq, ← hcheeg, ← hEq, distConductance_def, min_eq_left (by exact_mod_cast hvol)]
      have hvol_exact : ((m : ℝ) + 1) * (distVol G S : ℝ) =
          (3 * (m : ℝ) - 1) * (distSum G S Sᶜ : ℝ) := by
        rw [div_eq_div_iff hvol_pos.ne' (by linarith)] at hcond_eq; linarith
      by_cases hle : S.card ≤ Sᶜ.card
      · exact odd_equality_of_le hG hm3 hn hS hS' hle hvol hvol_exact
      · have hSc := compl_nonempty_of_ne_univ hS'
        have hSc' := compl_ne_univ_of_nonempty hS
        have h2 := odd_vol_le hG hm hn hSc hSc' (by rw [compl_compl]; omega)
        rw [compl_compl, distSum_comm G Sᶜ S] at h2
        have hvol_le : (distVol G S : ℝ) ≤ (distVol G Sᶜ : ℝ) := by exact_mod_cast hvol
        have hvol_eq : distVol G S = distVol G Sᶜ := by
          exact_mod_cast (by nlinarith : (distVol G S : ℝ) = (distVol G Sᶜ : ℝ))
        refine odd_equality_of_le hG hm3 hn hSc hSc' (by rw [compl_compl]; omega)
          (by rw [compl_compl, hvol_eq]) ?_
        rw [compl_compl, distSum_comm G Sᶜ S, ← hvol_eq]
        exact hvol_exact
  · intro hbp
    rw [isCompleteBipartitePlusEdges_def] at hbp
    obtain ⟨S, hS_card, hSc_card, heS, hcross, heSc⟩ := hbp
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : S ≠ Finset.univ := fun h ↦ by
      have := congrArg Finset.card h; simp [hS_card, hn] at this; omega
    have hdSS : distSum G S S = 2 * m * (m - 1) := by
      have h := distSum_add_two_mul_inducedEdgeCount hG hSc_ne hcross
      rw [heS, hS_card] at h; omega
    have hcross' : ∀ u ∈ Sᶜ, ∀ w ∈ (Sᶜ)ᶜ, G.Adj u w := fun u hu w hw ↦
      (hcross w (by rwa [compl_compl] at hw) u hu).symm
    have hdSc : distSum G Sᶜ Sᶜ + 2 * inducedEdgeCount G Sᶜ = 2 * (m + 1) * m := by
      have h := distSum_add_two_mul_inducedEdgeCount hG (by rwa [compl_compl]) hcross'
      rw [hSc_card] at h; simpa using h
    have hcut : distSum G S Sᶜ = m * (m + 1) := by
      rw [distSum_completeBipartite_cross hcross, hS_card, hSc_card]
    have hmul : 2 * (m + 1) * m = 2 * m * (m - 1) + 4 * m := by zify [hm]; ring
    have hvol_le : distVol G S ≤ distVol G Sᶜ := by
      rw [distVol_eq_distSum_add_cut G S, distVol_eq_distSum_add_cut G Sᶜ,
        compl_compl, distSum_comm G Sᶜ S]
      omega
    have hvolS : distVol G S = 2 * m * (m - 1) + m * (m + 1) := by
      rw [distVol_eq_distSum_add_cut, hdSS, hcut]
    have hcond : distConductance G S = ((m : ℝ) + 1) / (3 * (m : ℝ) - 1) := by
      rw [distConductance_def, min_eq_left (by exact_mod_cast hvol_le), hvolS, hcut]
      have hcast_num : ((m * (m + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      have hcast_den : ((2 * m * (m - 1) + m * (m + 1) : ℕ) : ℝ) =
          (m : ℝ) * (3 * (m : ℝ) - 1) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
        ring
      rw [hcast_num, hcast_den, div_eq_div_iff (by nlinarith) (by linarith)]
      ring
    exact le_antisymm
      ((distCheeger_le_distConductance G hS_ne hS').trans (by rw [hcond, hfrac_eq]))
      (minimum_cheeger_constant_odd_le hG hm hn)

private lemma total_adj_sum_partition {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset V) (hcross : ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) :
    (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℕ) else 0) =
      2 * inducedEdgeCount G S + 2 * inducedEdgeCount G Sᶜ + 2 * (S.card * Sᶜ.card) := by
  have hsplit : ∀ f : V → ℕ, ∑ u : V, f u = (∑ u ∈ S, f u) + (∑ u ∈ Sᶜ, f u) := fun f ↦ by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then (1 : ℕ) else 0) =
      (∑ v ∈ S, if G.Adj u v then 1 else 0) + (∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0) :=
    fun u ↦ hsplit (fun v ↦ if G.Adj u v then 1 else 0)
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, hsplit, hsplit,
    ← two_mul_inducedEdgeCount_eq_sum G S, ← two_mul_inducedEdgeCount_eq_sum G Sᶜ]
  have h3 : (∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then (1 : ℕ) else 0) = S.card * Sᶜ.card := by
    calc ∑ u ∈ S, ∑ v ∈ Sᶜ, (if G.Adj u v then (1 : ℕ) else 0)
        = ∑ _u ∈ S, ∑ _v ∈ Sᶜ, (1 : ℕ) :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
            simp [hcross u hu v hv]
      _ = S.card * Sᶜ.card := by simp
  have h4 : (∑ u ∈ Sᶜ, ∑ v ∈ S, if G.Adj u v then (1 : ℕ) else 0) = S.card * Sᶜ.card := by
    calc ∑ u ∈ Sᶜ, ∑ v ∈ S, (if G.Adj u v then (1 : ℕ) else 0)
        = ∑ _u ∈ Sᶜ, ∑ _v ∈ S, (1 : ℕ) :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
            simp [(hcross v hv u hu).symm]
      _ = S.card * Sᶜ.card := by simp [mul_comm]
  rw [h3, h4]
  ring

/-- Counterexample showing that allowing `2m + 1` edges in the larger part of `K_{m, m+1}` fails
to achieve the minimum odd-order distance Cheeger constant: on `9` vertices (`m = 4`), `K_{4, 5}`
with `9 = 2m + 1` edges in the larger part (`K_5` minus one edge) has strictly larger distance
Cheeger constant than `(9 + 1) / (3 * 9 - 5) = 5 / 11`. -/
theorem minimum_cheeger_odd_literal_counterexample :
    ∃ G : SimpleGraph (Fin 4 ⊕ Fin 5),
      G.Connected ∧
      Fintype.card (Fin 4 ⊕ Fin 5) = 2 * 4 + 1 ∧
      IsCompleteBipartitePlusEdges G 4 (2 * 4 + 1) ∧
      ((Fintype.card (Fin 4 ⊕ Fin 5) : ℝ) + 1) /
        (3 * (Fintype.card (Fin 4 ⊕ Fin 5) : ℝ) - 5) < distCheeger G := by
  let G : SimpleGraph (Fin 4 ⊕ Fin 5) :=
    { Adj := fun x y ↦
        match x, y with
        | .inl _, .inr _ => True
        | .inr _, .inl _ => True
        | .inl _, .inl _ => False
        | .inr i, .inr j => i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)
      symm := ⟨by
        intro x y h
        cases x <;> cases y
        · exact h
        · trivial
        · trivial
        · exact ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩⟩
      loopless := ⟨by
        intro x h
        cases x
        · exact h
        · exact h.1 rfl⟩ }
  have hdec : DecidableRel G.Adj := fun x y ↦ by
    cases x <;> cases y <;> simp only [G] <;> infer_instance
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hreach0 : ∀ z : Fin 4 ⊕ Fin 5, G.Reachable z (.inr 0) := fun z ↦ by
      cases z with
      | inl i => exact SimpleGraph.Adj.reachable (by simp [G])
      | inr j =>
        exact (SimpleGraph.Adj.reachable (v := .inl 0) (by simp [G])).trans
          (SimpleGraph.Adj.reachable (by simp [G]))
    exact (hreach0 x).trans (hreach0 y).symm
  have hcard : Fintype.card (Fin 4 ⊕ Fin 5) = 2 * 4 + 1 := by decide
  let S : Finset (Fin 4 ⊕ Fin 5) := Finset.univ.filter fun x ↦ x.isLeft = true
  have hS_card : S.card = 4 := by decide
  have hSc_card : Sᶜ.card = 5 := by decide
  have heS : inducedEdgeCount G S = 0 := by
    rw [inducedEdgeCount_eq_zero_iff]
    intro u hu v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    cases u <;> cases v <;> simp [G] at hu hv ⊢
  have hcross : ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w := by
    intro u hu w hw
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    cases u <;> cases w <;> simp [G] at hu hw ⊢
  have heSc_eq : inducedEdgeCount G Sᶜ = 9 := by
    have h2e := two_mul_inducedEdgeCount_eq_sum G Sᶜ
    have hSc_eq : Sᶜ = Finset.univ.image Sum.inr := by decide
    have hval : (∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, if G.Adj u v then (1 : ℕ) else 0) = 18 := by
      rw [hSc_eq, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      have hinner : ∀ i : Fin 5,
          (∑ v ∈ Finset.univ.image Sum.inr, if G.Adj (.inr i) v then (1 : ℕ) else 0) =
            ∑ j : Fin 5,
              if i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) then (1 : ℕ) else 0 := by
        intro i
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [G]
      simp_rw [hinner]
      decide
    omega
  have hbp9 : IsCompleteBipartitePlusEdges G 4 (2 * 4 + 1) := by
    rw [isCompleteBipartitePlusEdges_def]
    exact ⟨S, hS_card, hSc_card, heS, hcross, by omega⟩
  have hle := minimum_cheeger_constant_odd_le hG (m := 4) (by omega) hcard
  have hne : distCheeger G ≠
      ((Fintype.card (Fin 4 ⊕ Fin 5) : ℝ) + 1) /
        (3 * (Fintype.card (Fin 4 ⊕ Fin 5) : ℝ) - 5) := by
    intro heq
    have hbp8 := (minimum_cheeger_constant_odd_eq_iff hG (m := 4) (by omega) hcard
      (by omega)).mp heq
    rw [isCompleteBipartitePlusEdges_def] at hbp8
    obtain ⟨T, hT_card, hTc_card, heT, hTcross, heTc⟩ := hbp8
    have htot1 := total_adj_sum_partition S hcross
    have htot2 := total_adj_sum_partition T hTcross
    rw [heS, heSc_eq, hS_card, hSc_card] at htot1
    rw [heT, hT_card, hTc_card] at htot2
    omega
  exact ⟨G, hG, hcard, hbp9, lt_of_le_of_ne hle hne.symm⟩

end OddCase

/-! ### 5. Theorem 1.1 & Corollary 3.5: Combined Characterization and 1/3 Lower Bound -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Main characterization of the minimum distance Cheeger constant for connected finite graphs
on `n ≥ 2` vertices, combining the even and odd cases. -/
theorem cheeger_constant_theorem [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (∀ m : ℕ, Fintype.card V = 2 * m →
      (Fintype.card V : ℝ) / (3 * (Fintype.card V : ℝ) - 4) ≤ distCheeger G ∧
        (distCheeger G = (Fintype.card V : ℝ) / (3 * (Fintype.card V : ℝ) - 4) ↔
          Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin m)))) ∧
    (∀ m : ℕ, Fintype.card V = 2 * m + 1 →
      ((Fintype.card V : ℝ) + 1) / (3 * (Fintype.card V : ℝ) - 5) ≤ distCheeger G ∧
        (Fintype.card V ≠ 5 →
          (distCheeger G = ((Fintype.card V : ℝ) + 1) / (3 * (Fintype.card V : ℝ) - 5) ↔
            IsCompleteBipartitePlusEdges G m (Fintype.card V - 1)))) := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · exact ⟨minimum_cheeger_constant_even_le hG (by omega) hm,
      minimum_cheeger_constant_even_eq_iff hG (by omega) hm⟩
  · refine ⟨minimum_cheeger_constant_odd_le hG (by omega) hm, fun hn5 ↦ ?_⟩
    rw [show Fintype.card V - 1 = 2 * m by omega]
    exact minimum_cheeger_constant_odd_eq_iff hG (by omega) hm hn5

/-- Strict lower bound `1 / 3 < h_G` for every connected finite graph on at least 2 vertices. -/
theorem cheeger_gt_one_third [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (1 / 3 : ℝ) < distCheeger G := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rcases Nat.even_or_odd (Fintype.card V) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : Fintype.card V = 2 * m := by omega
    have hle := minimum_cheeger_constant_even_le hG (by omega) hm'
    have h2r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
    have hlt : (1 / 3 : ℝ) < (Fintype.card V : ℝ) / (3 * (Fintype.card V : ℝ) - 4) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact lt_of_lt_of_le hlt hle
  · have hle := minimum_cheeger_constant_odd_le hG (by omega) hm
    have h3r : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 3 ≤ Fintype.card V)
    have hlt : (1 / 3 : ℝ) < ((Fintype.card V : ℝ) + 1) / (3 * (Fintype.card V : ℝ) - 5) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact lt_of_lt_of_le hlt hle

/-- Universal lower bound `1 / 3 ≤ h_G` for every connected finite graph on at least 2 vertices. -/
theorem cheeger_ge_one_third [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (1 / 3 : ℝ) ≤ distCheeger G :=
  (cheeger_gt_one_third hG).le

end MainTheorems

end Papers.arxiv_2503_10895
