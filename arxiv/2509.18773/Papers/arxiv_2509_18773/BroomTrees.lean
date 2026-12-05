/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enide Andrade, Geir Dahl, "Doubly
   Stochastic Matrices and Modified Laplacian Matrices of Graphs", arXiv:2509.18773 (v1),
   https://arxiv.org/abs/2509.18773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18773.GeneralMonotonicity
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Broom Trees $\mathrm{Br}(k, \ell)$ and Diagonal Lower Bounds

Explicit definition, tree verification, closed-form inverse-power distance sums, and Corollary 3.3
diagonal lower bounds for the broom trees $\mathrm{Br}(k, \ell)$ on `Fin (k + ℓ)`, formalizing
Example 4 and Figure 2 of Enide Andrade and Geir Dahl,
*Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs* (`arXiv:2509.18773v1`).

## Main declarations

- `broomGraph`, `broomGraph_def`, `instDecidableRelBroomGraphAdj`, `broomGraph_adj`: the broom
  graph $\mathrm{Br}(k, \ell)$ on `Fin (k + ℓ)` with a $k$-vertex spine `0, ..., k - 1` and
  `ℓ` pendant leaves `k, ..., k + ℓ - 1` attached to `k - 1`.
- `isTree_broomGraph`: for `0 < k`, `broomGraph k ℓ` is a tree.
- `isTree_broomGraph_fig2`: concrete Figure 2 witness `(broomGraph 6 5).IsTree`.
- `broomGraph_sum_two_zpow_neg_dist_spine`, `broomGraph_doublyStochMatrix_diag_ge_spine`:
  closed-form distance sum and diagonal lower bound at any spine vertex `p` (`(p : ℕ) < k`).
- `broomGraph_sum_two_zpow_neg_dist_leaf`, `broomGraph_doublyStochMatrix_diag_ge_leaf`:
  closed-form distance sum and diagonal lower bound at any pendant leaf `u` (`k ≤ (u : ℕ)`).

## Source correspondence

- `DoublyStoch_ModLaplacianGraphs_V1.tex`:
  Section 3, Example 4 and Figure 2 (`\label{fig_broom_tree_revision}`, lines 852–934).
-/

public section

namespace Papers.arxiv_2509_18773

open Finset SimpleGraph

/-! ### Definition, decidability, and tree property -/

section BroomGraph

/-- The broom graph `broomGraph k ℓ` on `Fin (k + ℓ)` whose first `k` vertices `0, ..., k - 1` form
a spine path of length `k - 1` and whose remaining `ℓ` vertices `k, ..., k + ℓ - 1` are leaves each
attached to the spine endpoint `k - 1`. -/
def broomGraph (k ℓ : ℕ) : SimpleGraph (Fin (k + ℓ)) where
  Adj u v :=
    ((u : ℕ) < k ∧ (v : ℕ) < k ∧ ((u : ℕ) + 1 = (v : ℕ) ∨ (v : ℕ) + 1 = (u : ℕ))) ∨
      ((u : ℕ) + 1 = k ∧ k ≤ (v : ℕ)) ∨
      ((v : ℕ) + 1 = k ∧ k ≤ (u : ℕ))
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional formula for adjacency in `broomGraph`. -/
theorem broomGraph_def (k ℓ : ℕ) :
    (broomGraph k ℓ).Adj = fun u v : Fin (k + ℓ) ↦
      ((u : ℕ) < k ∧ (v : ℕ) < k ∧ ((u : ℕ) + 1 = (v : ℕ) ∨ (v : ℕ) + 1 = (u : ℕ))) ∨
        ((u : ℕ) + 1 = k ∧ k ≤ (v : ℕ)) ∨
        ((v : ℕ) + 1 = k ∧ k ≤ (u : ℕ)) := by rfl

/-- Decidable adjacency on `broomGraph k ℓ`. -/
instance instDecidableRelBroomGraphAdj (k ℓ : ℕ) : DecidableRel (broomGraph k ℓ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    ((u : ℕ) < k ∧ (v : ℕ) < k ∧ ((u : ℕ) + 1 = (v : ℕ) ∨ (v : ℕ) + 1 = (u : ℕ))) ∨
      ((u : ℕ) + 1 = k ∧ k ≤ (v : ℕ)) ∨
      ((v : ℕ) + 1 = k ∧ k ≤ (u : ℕ))))

/-- Adjacency characterization for `broomGraph k ℓ`. -/
@[simp, grind =]
theorem broomGraph_adj {k ℓ : ℕ} (u v : Fin (k + ℓ)) :
    (broomGraph k ℓ).Adj u v ↔
      ((u : ℕ) < k ∧ (v : ℕ) < k ∧ ((u : ℕ) + 1 = (v : ℕ) ∨ (v : ℕ) + 1 = (u : ℕ))) ∨
        ((u : ℕ) + 1 = k ∧ k ≤ (v : ℕ)) ∨
        ((v : ℕ) + 1 = k ∧ k ≤ (u : ℕ)) := by rfl

/-- Every broom graph `broomGraph k ℓ` is acyclic. -/
private lemma isAcyclic_broomGraph (k ℓ : ℕ) : (broomGraph k ℓ).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (fun u : Fin (k + ℓ) ↦ (u : ℕ)) ?_
  intro v u w hvu hvw huv hwv
  simp only [broomGraph_adj] at hvu hvw
  exact Fin.ext (by omega)

/-- Spine reachability and distance upper bound along `0, ..., k - 1` in `broomGraph k ℓ`. -/
private lemma broomGraph_reachable_and_dist_le_of_spine_le {k ℓ : ℕ} {a b : Fin (k + ℓ)}
    (hab : (a : ℕ) ≤ (b : ℕ)) (hb : (b : ℕ) < k) :
    (broomGraph k ℓ).Reachable a b ∧ (broomGraph k ℓ).dist a b ≤ (b : ℕ) - (a : ℕ) := by
  suffices ∀ (d : ℕ) {a b : Fin (k + ℓ)}, (a : ℕ) ≤ (b : ℕ) → (b : ℕ) < k →
      (b : ℕ) - (a : ℕ) = d →
      (broomGraph k ℓ).Reachable a b ∧ (broomGraph k ℓ).dist a b ≤ d from
    this ((b : ℕ) - (a : ℕ)) hab hb rfl
  intro d
  induction d with
  | zero =>
    intro a b hab _ hd
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨Reachable.rfl, by simp⟩
  | succ d ih =>
    intro a b hab hb hd
    let a' : Fin (k + ℓ) := ⟨(a : ℕ) + 1, by omega⟩
    have hadj : (broomGraph k ℓ).Adj a a' := by
      rw [broomGraph_adj]
      dsimp [a']
      omega
    obtain ⟨hr, hdist⟩ := ih (a := a') (b := b) (by dsimp [a']; omega) hb (by dsimp [a']; omega)
    refine ⟨hadj.reachable.trans hr, ?_⟩
    have htri : (broomGraph k ℓ).dist a b ≤
        (broomGraph k ℓ).dist a a' + (broomGraph k ℓ).dist a' b :=
      hadj.reachable.dist_triangle_left b
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    omega

/-- For `0 < k`, `broomGraph k ℓ` is connected. -/
private lemma connected_broomGraph {k : ℕ} (ℓ : ℕ) (hk : 0 < k) :
    (broomGraph k ℓ).Connected := by
  let hub : Fin (k + ℓ) := ⟨k - 1, by omega⟩
  have hreach_hub : ∀ x : Fin (k + ℓ), (broomGraph k ℓ).Reachable x hub := by
    intro x
    by_cases hx : (x : ℕ) < k
    · exact (broomGraph_reachable_and_dist_le_of_spine_le
        (a := x) (b := hub) (by dsimp [hub]; omega) (by dsimp [hub]; omega)).1
    · have hadj : (broomGraph k ℓ).Adj x hub := by
        rw [broomGraph_adj]
        dsimp [hub]
        omega
      exact hadj.reachable
  have : Nonempty (Fin (k + ℓ)) := ⟨hub⟩
  exact ⟨fun x y ↦ (hreach_hub x).trans (hreach_hub y).symm⟩

/-- For `0 < k`, the broom graph `broomGraph k ℓ` is a tree. -/
theorem isTree_broomGraph {k ℓ : ℕ} (hk : 0 < k) : (broomGraph k ℓ).IsTree :=
  ⟨connected_broomGraph ℓ hk, isAcyclic_broomGraph k ℓ⟩

/-- Concrete Figure 2 witness confirming that $\mathrm{Br}(6, 5)$ is a tree. -/
theorem isTree_broomGraph_fig2 : (broomGraph 6 5).IsTree := isTree_broomGraph (by decide)

/-! ### Graph distances and closed-form diagonal lower bounds -/

/-- Truncated spine coordinate `min (x : ℕ) k`, which changes by at most `1` across every edge of
`broomGraph k ℓ`. -/
private def broomHeight {k ℓ : ℕ} (x : Fin (k + ℓ)) : ℕ := min (x : ℕ) k

private lemma broomHeight_le_add_length {k ℓ : ℕ} {x y : Fin (k + ℓ)}
    (w : (broomGraph k ℓ).Walk x y) :
    broomHeight x ≤ broomHeight y + w.length ∧ broomHeight y ≤ broomHeight x + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    simp only [broomGraph_adj] at hab
    simp only [broomHeight] at ih ⊢
    rw [Walk.length_cons]
    omega

private lemma broomHeight_diff_le_dist {k ℓ : ℕ} (hk : 0 < k) (x y : Fin (k + ℓ)) :
    broomHeight x ≤ broomHeight y + (broomGraph k ℓ).dist x y ∧
      broomHeight y ≤ broomHeight x + (broomGraph k ℓ).dist x y := by
  obtain ⟨w, hw⟩ := (connected_broomGraph ℓ hk).exists_walk_length_eq_dist x y
  simpa [hw] using broomHeight_le_add_length w

private lemma broomGraph_dist_spine_spine {k ℓ : ℕ} (hk : 0 < k) {p j : Fin (k + ℓ)}
    (hp : (p : ℕ) < k) (hj : (j : ℕ) < k) :
    (broomGraph k ℓ).dist p j =
      if (j : ℕ) ≤ (p : ℕ) then (p : ℕ) - (j : ℕ) else (j : ℕ) - (p : ℕ) := by
  have hlow := broomHeight_diff_le_dist hk p j
  simp only [broomHeight, Nat.min_eq_left hp.le, Nat.min_eq_left hj.le] at hlow
  split_ifs with hjp
  · have hup := (broomGraph_reachable_and_dist_le_of_spine_le hjp hp).2
    rw [dist_comm] at hup
    omega
  · have hpj : (p : ℕ) ≤ (j : ℕ) := by omega
    have hup := (broomGraph_reachable_and_dist_le_of_spine_le hpj hj).2
    omega

private lemma broomGraph_dist_spine_leaf {k ℓ : ℕ} (hk : 0 < k) {p j : Fin (k + ℓ)}
    (hp : (p : ℕ) < k) (hj : k ≤ (j : ℕ)) :
    (broomGraph k ℓ).dist p j = k - (p : ℕ) := by
  have hconn := connected_broomGraph ℓ hk
  have hlow := (broomHeight_diff_le_dist hk p j).2
  simp only [broomHeight, Nat.min_eq_left hp.le, Nat.min_eq_right hj] at hlow
  let hub : Fin (k + ℓ) := ⟨k - 1, by omega⟩
  have htri : (broomGraph k ℓ).dist p j ≤
      (broomGraph k ℓ).dist p hub + (broomGraph k ℓ).dist hub j := hconn.dist_triangle
  have hphub : (broomGraph k ℓ).dist p hub ≤ (k - 1) - (p : ℕ) :=
    (broomGraph_reachable_and_dist_le_of_spine_le (a := p) (b := hub)
      (by dsimp [hub]; omega) (by dsimp [hub]; omega)).2
  have hadj : (broomGraph k ℓ).Adj hub j := by
    rw [broomGraph_adj]
    dsimp [hub]
    omega
  rw [dist_eq_one_iff_adj.mpr hadj] at htri
  omega

private lemma broomGraph_dist_leaf_leaf_of_ne {k ℓ : ℕ} (hk : 0 < k) {u j : Fin (k + ℓ)}
    (hu : k ≤ (u : ℕ)) (hj : k ≤ (j : ℕ)) (huj : u ≠ j) :
    (broomGraph k ℓ).dist u j = 2 := by
  have hconn := connected_broomGraph ℓ hk
  have hnadj : ¬(broomGraph k ℓ).Adj u j := by
    rw [broomGraph_adj]
    omega
  have hgt1 : 1 < (broomGraph k ℓ).dist u j := hconn.one_lt_dist_of_ne_of_not_adj huj hnadj
  let hub : Fin (k + ℓ) := ⟨k - 1, by omega⟩
  have htri : (broomGraph k ℓ).dist u j ≤
      (broomGraph k ℓ).dist u hub + (broomGraph k ℓ).dist hub j := hconn.dist_triangle
  have hadj_u : (broomGraph k ℓ).Adj u hub := by
    rw [broomGraph_adj]
    dsimp [hub]
    omega
  have hadj_j : (broomGraph k ℓ).Adj hub j := by
    rw [broomGraph_adj]
    dsimp [hub]
    omega
  rw [dist_eq_one_iff_adj.mpr hadj_u, dist_eq_one_iff_adj.mpr hadj_j] at htri
  omega

private lemma sum_range_half_pow (n : ℕ) :
    ∑ m ∈ range n, (1 / 2 : ℝ) ^ m = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

private lemma two_zpow_neg_natCast (d : ℕ) :
    (2 : ℝ) ^ (-(d : ℤ)) = (1 / 2 : ℝ) ^ d := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]

/-- Closed-form distance-sum evaluation on `broomGraph k ℓ` (`0 < k`) at any spine vertex
`p : Fin (k + ℓ)` with `(p : ℕ) < k`. -/
theorem broomGraph_sum_two_zpow_neg_dist_spine {k ℓ : ℕ} (hk : 0 < k) (p : Fin (k + ℓ))
    (hp : (p : ℕ) < k) :
    ∑ j : Fin (k + ℓ), (2 : ℝ) ^ (-((broomGraph k ℓ).dist p j : ℤ)) =
      3 - (1 / 2 : ℝ) ^ (p : ℕ) + ((ℓ : ℝ) - 2) * (1 / 2 : ℝ) ^ (k - (p : ℕ)) := by
  simp_rw [two_zpow_neg_natCast]
  rw [Fin.sum_univ_add]
  have hleaf :
      ∑ i : Fin ℓ, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist p (Fin.natAdd k i) =
        (ℓ : ℝ) * (1 / 2 : ℝ) ^ (k - (p : ℕ)) := by
    have hcongr :
        ∑ i : Fin ℓ, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist p (Fin.natAdd k i) =
          ∑ _i : Fin ℓ, (1 / 2 : ℝ) ^ (k - (p : ℕ)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [broomGraph_dist_spine_leaf hk hp (by simp)]
    rw [hcongr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hspine :
      ∑ i : Fin k, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist p (Fin.castAdd ℓ i) =
        3 - (1 / 2 : ℝ) ^ (p : ℕ) - 2 * (1 / 2 : ℝ) ^ (k - (p : ℕ)) := by
    let p₀ : ℕ := (p : ℕ)
    have hp₀ : p₀ < k := hp
    have hcongr :
        ∑ i : Fin k, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist p (Fin.castAdd ℓ i) =
          ∑ i : Fin k, (1 / 2 : ℝ) ^ (if (i : ℕ) ≤ p₀ then p₀ - (i : ℕ) else (i : ℕ) - p₀) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [broomGraph_dist_spine_spine hk hp (by simp), Fin.val_castAdd]
    rw [hcongr, Fin.sum_univ_eq_sum_range
      (fun m ↦ (1 / 2 : ℝ) ^ (if m ≤ p₀ then p₀ - m else m - p₀))]
    have hrange : range k = range ((p₀ + 1) + (k - (p₀ + 1))) := congrArg range (by omega)
    rw [hrange, sum_range_add]
    have hleft :
        ∑ x ∈ range (p₀ + 1), (1 / 2 : ℝ) ^ (if x ≤ p₀ then p₀ - x else x - p₀) =
          2 - (1 / 2 : ℝ) ^ p₀ := by
      have hl1 :
          ∑ x ∈ range (p₀ + 1), (1 / 2 : ℝ) ^ (if x ≤ p₀ then p₀ - x else x - p₀) =
            ∑ x ∈ range (p₀ + 1), (1 / 2 : ℝ) ^ (p₀ - x) := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [mem_range] at hx
        have hxle : x ≤ p₀ := by omega
        simp only [hxle, ↓reduceIte]
      have hrev :
          ∑ x ∈ range (p₀ + 1), (1 / 2 : ℝ) ^ (p₀ - x) =
            ∑ x ∈ range (p₀ + 1), (1 / 2 : ℝ) ^ x := by
        simpa only [Nat.add_sub_cancel] using
          sum_range_reflect (fun m ↦ (1 / 2 : ℝ) ^ m) (p₀ + 1)
      rw [hl1, hrev, sum_range_half_pow, pow_succ]
      ring
    have hright :
        ∑ x ∈ range (k - (p₀ + 1)),
            (1 / 2 : ℝ) ^
              (if p₀ + 1 + x ≤ p₀ then p₀ - (p₀ + 1 + x) else p₀ + 1 + x - p₀) =
          1 - 2 * (1 / 2 : ℝ) ^ (k - p₀) := by
      have hr1 :
          ∑ x ∈ range (k - (p₀ + 1)),
              (1 / 2 : ℝ) ^
                (if p₀ + 1 + x ≤ p₀ then p₀ - (p₀ + 1 + x) else p₀ + 1 + x - p₀) =
            ∑ x ∈ range (k - (p₀ + 1)), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x := by
        refine sum_congr rfl fun x _ ↦ ?_
        have hxgt : ¬ p₀ + 1 + x ≤ p₀ := by omega
        simp only [hxgt, ↓reduceIte]
        rw [show p₀ + 1 + x - p₀ = x + 1 by omega, pow_succ]
        ring
      have hexp : k - p₀ = (k - (p₀ + 1)) + 1 := by omega
      rw [hr1, ← mul_sum, sum_range_half_pow, hexp, pow_succ]
      ring
    rw [hleft, hright]
    ring
  rw [hspine, hleaf]
  ring

/-- Explicit diagonal lower bound for `(broomGraph k ℓ).doublyStochMatrix` at any spine vertex
`p : Fin (k + ℓ)` (`0 < k`, `(p : ℕ) < k`). -/
theorem broomGraph_doublyStochMatrix_diag_ge_spine {k ℓ : ℕ} (hk : 0 < k) (p : Fin (k + ℓ))
    (hp : (p : ℕ) < k) :
    1 / (3 - (1 / 2 : ℝ) ^ (p : ℕ) + ((ℓ : ℝ) - 2) * (1 / 2 : ℝ) ^ (k - (p : ℕ))) ≤
      (broomGraph k ℓ).doublyStochMatrix p p := by
  have h := isTree_doublyStochMatrix_diag_ge_inv_sum (isTree_broomGraph hk) p
  rwa [broomGraph_sum_two_zpow_neg_dist_spine hk p hp] at h

/-- Closed-form distance-sum evaluation on `broomGraph k ℓ` (`0 < k`) at any leaf vertex
`u : Fin (k + ℓ)` with `k ≤ (u : ℕ)`. -/
theorem broomGraph_sum_two_zpow_neg_dist_leaf {k ℓ : ℕ} (hk : 0 < k) (u : Fin (k + ℓ))
    (hu : k ≤ (u : ℕ)) :
    ∑ j : Fin (k + ℓ), (2 : ℝ) ^ (-((broomGraph k ℓ).dist u j : ℤ)) =
      7 / 4 + (ℓ : ℝ) / 4 - (1 / 2 : ℝ) ^ k := by
  simp_rw [two_zpow_neg_natCast]
  rw [Fin.sum_univ_add]
  have hspine :
      ∑ i : Fin k, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist u (Fin.castAdd ℓ i) =
        1 - (1 / 2 : ℝ) ^ k := by
    have hcongr :
        ∑ i : Fin k, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist u (Fin.castAdd ℓ i) =
          ∑ i : Fin k, (1 / 2 : ℝ) ^ (k - (i : ℕ)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [dist_comm, broomGraph_dist_spine_leaf hk (by simp) hu, Fin.val_castAdd]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun m ↦ (1 / 2 : ℝ) ^ (k - m))]
    have href :
        ∑ m ∈ range k, (1 / 2 : ℝ) ^ (k - m) =
          ∑ m ∈ range k, (1 / 2 : ℝ) ^ (k - 1 - m + 1) := by
      refine sum_congr rfl fun m hm ↦ ?_
      rw [mem_range] at hm
      congr 1
      omega
    rw [href, sum_range_reflect (fun m ↦ (1 / 2 : ℝ) ^ (m + 1)) k]
    have hmul :
        ∑ m ∈ range k, (1 / 2 : ℝ) ^ (m + 1) =
          (1 / 2 : ℝ) * ∑ m ∈ range k, (1 / 2 : ℝ) ^ m := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hmul, sum_range_half_pow]
    ring
  have hℓ_pos : 0 < ℓ := by omega
  let i₀ : Fin ℓ := ⟨(u : ℕ) - k, by omega⟩
  have hui₀ : Fin.natAdd k i₀ = u := Fin.ext (by simp [i₀, Nat.add_sub_of_le hu])
  have hleaf :
      ∑ i : Fin ℓ, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist u (Fin.natAdd k i) =
        3 / 4 + (ℓ : ℝ) / 4 := by
    rw [← add_sum_erase _ _ (mem_univ i₀), hui₀, dist_self, pow_zero]
    have herase :
        ∑ i ∈ univ.erase i₀, (1 / 2 : ℝ) ^ (broomGraph k ℓ).dist u (Fin.natAdd k i) =
          ∑ _i ∈ univ.erase i₀, (1 / 4 : ℝ) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hne : u ≠ Fin.natAdd k i := by
        intro heq
        exact (ne_of_mem_erase hi) ((Fin.natAdd_injective ℓ k) (hui₀.trans heq).symm)
      rw [broomGraph_dist_leaf_leaf_of_ne hk hu (by simp) hne]
      norm_num
    rw [herase, sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pred hℓ_pos]
    ring
  rw [hspine, hleaf]
  ring

/-- Explicit diagonal lower bound for `(broomGraph k ℓ).doublyStochMatrix` at any leaf vertex
`u : Fin (k + ℓ)` (`0 < k`, `k ≤ (u : ℕ)`). -/
theorem broomGraph_doublyStochMatrix_diag_ge_leaf {k ℓ : ℕ} (hk : 0 < k) (u : Fin (k + ℓ))
    (hu : k ≤ (u : ℕ)) :
    1 / (7 / 4 + (ℓ : ℝ) / 4 - (1 / 2 : ℝ) ^ k) ≤ (broomGraph k ℓ).doublyStochMatrix u u := by
  have h := isTree_doublyStochMatrix_diag_ge_inv_sum (isTree_broomGraph hk) u
  rwa [broomGraph_sum_two_zpow_neg_dist_leaf hk u hu] at h

end BroomGraph

end Papers.arxiv_2509_18773
