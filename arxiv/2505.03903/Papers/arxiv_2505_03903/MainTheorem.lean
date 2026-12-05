module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Felix Christian Clemen, Jonathan
   A. Noel, "Maximizing Alternating Paths via Entropy", arXiv:2505.03903,
   https://arxiv.org/abs/2505.03903v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03903.OddConstruction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Pruning Inequalities and Semi-Inducibility Bound for Odd Alternating Paths

This module establishes the three pruning upper bounds comparing homomorphism densities along
intermediate edge-colored graphs `oddForest k`, `oddForestPrime k`, `oddForestDoublePrime k`,
`oddForestTriplePrime k`, and `altPath (2 * k + 1)`, proves the existence of the key edge-colored
forest bounding `homDensity (altPath (2 * k + 1)) G` from both sides, and deduces the optimal
upper bound on the homomorphism density and homomorphism count of odd alternating paths in any
finite red/blue edge-colored simple graph.

## Main declarations

- `EdgeColoredGraph.walkRBCount_add_walkBBCount_add_blueDeg_le`: strengthened double-counting
  inequality `G.walkRBCount v + G.walkBBCount v + G.blueDeg v ≤ 2 * G.blueEdgeCount`.
- `OddForestPrimeVert`, `oddForestPrime`, `OddForestDoublePrimeVert`, `oddForestDoublePrime`,
  `OddForestTriplePrimeVert`, `oddForestTriplePrime`: the three intermediate graphs obtained by
  successively stripping pendant leaves, cutting pendant two-edge paths into isolated blue edges,
  and isolating disjoint edges around `altPath (2 * k + 1)`.
- `oddPathBase`, `oddPathBase_pow_odd`, `oddPathBase_pow_odd_div`: normalized per-edge constant
  base `(k : ℝ) ^ ((k : ℝ) / (2 * k + 1)) * (k + 1 : ℝ) ^ ((k + 1 : ℝ) / (2 * k + 1)) *
  (2 * k + 1 : ℝ)⁻¹` and its `(2 * k + 1)`-st power identities.
- `homDensity_oddForest_le_prime`, `homDensity_oddForestPrime_le_triplePrime`,
  `homDensity_oddForestTriplePrime_le_altPath`, `homDensity_oddForest_le_altPath`: the three
  stepwise pruning bounds and their combined homomorphism-density upper bound.
- `exists_odd_forest_key_bounds`: existence of a finite nonempty acyclic edge-colored graph with
  strictly more edges than `altPath (2 * k + 1)`, red-to-blue edge ratio `(k + 1) : k`, and
  matching lower and upper homomorphism-density inequalities.
- `homDensity_altPath_odd_le`, `homDensity_altPath_odd_le_div`, `homCount_altPath_odd_le`: main
  semi-inducibility upper bounds for odd alternating paths in `zpow`, division, and natural-number
  homomorphism-count forms.
- `exists_pos_homDensity_altPath_odd`: concrete non-vacuity witness showing positive homomorphism
  density of `altPath (2 * k + 1)` in `altPath (2 * k + 1)`.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`, `arXiv:2505.03903`):
- `\label{thm:paths}` (and Abstract homomorphism-count form): `homDensity_altPath_odd_le`,
  `homDensity_altPath_odd_le_div`, `homCount_altPath_odd_le`, `exists_pos_homDensity_altPath_odd`.
- `\label{lem:key}` and `\eqref{eq:PH}`, `\eqref{eq:HP}`: `exists_odd_forest_key_bounds`,
  `homDensity_oddForest_le_altPath`.
- Proof of `\label{lem:key}` (`\eqref{eq:stripLeaves}`, `\eqref{eq:cut2Paths}`,
  `\eqref{eq:isolatedEdges}`, and double-counting inequality
  $d_{RB}(v) + d_{BB}(v) \le 2 e_B(G) - d_B(v)$):
  `EdgeColoredGraph.walkRBCount_add_walkBBCount_add_blueDeg_le`, `oddForestPrime`,
  `oddForestDoublePrime`, `oddForestTriplePrime`, `homDensity_oddForest_le_prime`,
  `homDensity_oddForestPrime_le_triplePrime`, `homDensity_oddForestTriplePrime_le_altPath`.

All results in this module are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2505_03903

/-! ### Strengthened two-step walk and blue-degree double-counting bound -/

/-- For every vertex `v` of a finite red/blue edge-colored graph `G`, the number of red-blue
two-walks from `v`, plus the number of blue-blue two-walks from `v`, plus the blue degree of `v`,
is at most twice the number of blue edges of `G`. -/
theorem EdgeColoredGraph.walkRBCount_add_walkBBCount_add_blueDeg_le {V : Type*} [Finite V]
    (G : EdgeColoredGraph V) (v : V) :
    G.walkRBCount v + G.walkBBCount v + G.blueDeg v ≤ 2 * G.blueEdgeCount := by
  classical
  cases nonempty_fintype V
  let f : ({p : V × V // G.redGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2} ⊕
      {p : V × V // G.blueGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2}) ⊕
      G.blueGraph.neighborSet v → G.blueGraph.Dart :=
    fun
      | .inl (.inl p) => ⟨p.1, p.2.2⟩
      | .inl (.inr p) => ⟨p.1, p.2.2⟩
      | .inr w => ⟨(v, w.1), w.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    rcases a with (⟨p, hp⟩ | ⟨p, hp⟩) | ⟨w, hw⟩ <;>
      rcases b with (⟨q, hq⟩ | ⟨q, hq⟩) | ⟨w', hw'⟩
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      subst hpq; rfl
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      exact False.elim (SimpleGraph.disjoint_left.mp G.disjoint_redGraph_blueGraph v p.1
        hp.1 (hpq ▸ hq.1))
    · have hv : p.1 = v := congrArg (Prod.fst ∘ SimpleGraph.Dart.toProd) hab
      exact False.elim (hp.1.ne' hv)
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      exact False.elim (SimpleGraph.disjoint_left.mp G.disjoint_redGraph_blueGraph v p.1
        (hpq ▸ hq.1) hp.1)
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      subst hpq; rfl
    · have hv : p.1 = v := congrArg (Prod.fst ∘ SimpleGraph.Dart.toProd) hab
      exact False.elim (hp.1.ne' hv)
    · have hv : v = q.1 := congrArg (Prod.fst ∘ SimpleGraph.Dart.toProd) hab
      exact False.elim (hq.1.ne hv)
    · have hv : v = q.1 := congrArg (Prod.fst ∘ SimpleGraph.Dart.toProd) hab
      exact False.elim (hq.1.ne hv)
    · have hww : w = w' := congrArg (Prod.snd ∘ SimpleGraph.Dart.toProd) hab
      subst hww; rfl
  have hle : (G.walkRBCount v + G.walkBBCount v) + G.blueDeg v ≤ Nat.card G.blueGraph.Dart := by
    rw [EdgeColoredGraph.walkRBCount_def, EdgeColoredGraph.walkBBCount_def,
      EdgeColoredGraph.blueDeg_def, ← Nat.card_sum, ← Nat.card_sum]
    exact Nat.card_le_card_of_injective f hf
  have hdart : Nat.card G.blueGraph.Dart = 2 * G.blueEdgeCount := by
    rw [EdgeColoredGraph.blueEdgeCount_def, Nat.card_eq_fintype_card,
      SimpleGraph.dart_card_eq_twice_card_edges, ← SimpleGraph.card_edgeSet,
      Fintype.card_eq_nat_card]
  omega

/-! ### Normalized odd-path constant base and algebraic power identities -/

/-- Normalized per-edge constant base
`k ^ (k / (2k + 1)) * (k + 1) ^ ((k + 1) / (2k + 1)) * (2k + 1)⁻¹`. -/
noncomputable def oddPathBase (k : ℕ) : ℝ :=
  (k : ℝ) ^ ((k : ℝ) / (2 * k + 1)) * (k + 1 : ℝ) ^ ((k + 1 : ℝ) / (2 * k + 1)) *
    (2 * k + 1 : ℝ)⁻¹

/-- Definitional unfolding of `oddPathBase`. -/
theorem oddPathBase_def (k : ℕ) :
    oddPathBase k =
      (k : ℝ) ^ ((k : ℝ) / (2 * k + 1)) * (k + 1 : ℝ) ^ ((k + 1 : ℝ) / (2 * k + 1)) *
        (2 * k + 1 : ℝ)⁻¹ := by
  rfl

/-- `oddPathBase k` is non-negative for every `k`. -/
theorem oddPathBase_nonneg (k : ℕ) : 0 ≤ oddPathBase k := by
  rw [oddPathBase_def]; positivity

/-- Raising `oddPathBase k` to the `(2 * k + 1)`-st power yields the division form
`((k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1)) / (2 * k + 1 : ℝ) ^ (2 * k + 1)`. -/
theorem oddPathBase_pow_odd_div (k : ℕ) :
    oddPathBase k ^ (2 * k + 1) =
      ((k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1)) / (2 * k + 1 : ℝ) ^ (2 * k + 1) := by
  have hd : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [oddPathBase_def, mul_pow, mul_pow, inv_pow,
    ← Real.rpow_natCast ((k : ℝ) ^ _) (2 * k + 1),
    ← Real.rpow_natCast ((k + 1 : ℝ) ^ _) (2 * k + 1),
    ← Real.rpow_mul (Nat.cast_nonneg k), ← Real.rpow_mul (by positivity)]
  have he1 : (k : ℝ) / (2 * k + 1) * ((2 * k + 1 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast; exact div_mul_cancel₀ _ hd
  have he2 : ((k : ℝ) + 1) / (2 * k + 1) * ((2 * k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast; exact div_mul_cancel₀ _ hd
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]

/-- Raising `oddPathBase k` to the `(2 * k + 1)`-st power yields
`(k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1) * (2 * k + 1 : ℝ) ^ (-(2 * (k : ℤ) + 1 : ℤ))`. -/
theorem oddPathBase_pow_odd (k : ℕ) :
    oddPathBase k ^ (2 * k + 1) =
      (k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1) * (2 * k + 1 : ℝ) ^ (-(2 * (k : ℤ) + 1 : ℤ)) := by
  rw [oddPathBase_pow_odd_div, div_eq_mul_inv, zpow_neg,
    show (2 * (k : ℤ) + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

private lemma amgm_odd_step (k t : ℕ) {x y M : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 ≤ M) (hxy : x + y ≤ M) :
    x ^ ((k + 1) * t) * y ^ (k * t) ≤
      (oddPathBase k ^ ((2 * k + 1) * t)) * M ^ ((2 * k + 1) * t) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hab : 0 < (k + 1) + k := by omega
    have hstep : x ^ (k + 1) * y ^ k ≤ oddPathBase k ^ (2 * k + 1) * M ^ (2 * k + 1) := by
      have h1 := pow_mul_pow_le_of_add_le' hab hx hy hM hxy
      have hd : ((k + 1 : ℕ) : ℝ) + (k : ℝ) = (2 * k + 1 : ℝ) := by push_cast; ring
      have hs : (k + 1) + k = 2 * k + 1 := by omega
      rw [hs, hd, div_pow, div_pow] at h1
      rw [oddPathBase_pow_odd_div]
      calc x ^ (k + 1) * y ^ k
          ≤ M ^ (2 * k + 1) * (((k + 1 : ℕ) : ℝ) ^ (k + 1) / (2 * (k : ℝ) + 1) ^ (k + 1)) *
              ((k : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ k) := h1
        _ = ((k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1)) / (2 * k + 1 : ℝ) ^ (2 * k + 1) *
              M ^ (2 * k + 1) := by
            push_cast
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
              show (2 * (k : ℝ) + 1) ^ (2 * k + 1) =
                (2 * (k : ℝ) + 1) ^ (k + 1) * (2 * (k : ℝ) + 1) ^ k by rw [← pow_add, hs],
              mul_inv]
            ring
    calc x ^ ((k + 1) * t) * y ^ (k * t)
        = (x ^ (k + 1) * y ^ k) ^ t := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (oddPathBase k ^ (2 * k + 1) * M ^ (2 * k + 1)) ^ t :=
          pow_le_pow_left₀ (by positivity) hstep t
      _ = (oddPathBase k ^ ((2 * k + 1) * t)) * M ^ ((2 * k + 1) * t) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]

private lemma finset_prod_pow_sum {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℕ) :
    (∏ i ∈ s, c ^ f i) = c ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

private lemma pow_sub_one_le_pow (n m : ℕ) : ((n - 1 : ℕ) : ℝ) ^ m ≤ (n : ℝ) ^ m :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) m

private lemma pow_mul_sub_one_le_pow (n m : ℕ) :
    ((n * (n - 1) : ℕ) : ℝ) ^ m ≤ (n : ℝ) ^ (2 * m) := by
  have hle : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  calc ((n * (n - 1) : ℕ) : ℝ) ^ m
      ≤ ((n ^ 2 : ℕ) : ℝ) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) m
    _ = (n : ℝ) ^ (2 * m) := by push_cast; rw [← pow_mul]

/-! ### Intermediate graphs for the three-step pruning argument -/

/-- Vertex type of `oddForestPrime k`, obtained from `oddForest k` by deleting all red and blue
pendant leaves `leafR` and `leafB`. -/
abbrev OddForestPrimeVert (k : ℕ) : Type :=
  SeqForestVert k (fun _ => 0) (seqY k) (seqZ k)

/-- The intermediate forest `oddForestPrime k` obtained from `oddForest k` by deleting all
pendant leaves attached via `seqX k`. -/
def oddForestPrime (k : ℕ) : EdgeColoredGraph (OddForestPrimeVert k) :=
  seqForest k (fun _ => 0) (seqY k) (seqZ k)

/-- Definitional unfolding of `oddForestPrime`. -/
theorem oddForestPrime_def (k : ℕ) :
    oddForestPrime k = seqForest k (fun _ => 0) (seqY k) (seqZ k) := by
  rfl

/-- Vertex type of `oddForestDoublePrime k`, obtained from `oddForestPrime k` by deleting all
pendant two-edge paths attached via `seqZ k`. -/
abbrev OddForestDoublePrimeVert (k : ℕ) : Type :=
  SeqForestVert k (fun _ => 0) (seqY k) (fun _ => 0)

/-- The intermediate forest `oddForestDoublePrime k` consisting of `altPath (2 * k + 1)` together
with isolated red and blue edges from `seqY k`. -/
def oddForestDoublePrime (k : ℕ) : EdgeColoredGraph (OddForestDoublePrimeVert k) :=
  seqForest k (fun _ => 0) (seqY k) (fun _ => 0)

/-- Definitional unfolding of `oddForestDoublePrime`. -/
theorem oddForestDoublePrime_def (k : ℕ) :
    oddForestDoublePrime k = seqForest k (fun _ => 0) (seqY k) (fun _ => 0) := by
  rfl

/-- Number of isolated blue edges `∑ j : Fin (2 * k + 2), (2 * k + 1) * seqZ k j.val` added to
`oddForestDoublePrime k` to form `oddForestTriplePrime k`. -/
def oddAddedBlueEdges (k : ℕ) : ℕ :=
  ∑ j : Fin (2 * k + 2), (2 * k + 1) * seqZ k j.val

/-- Vertex type of `oddForestTriplePrime k`, adding `oddAddedBlueEdges k` disjoint blue edges on
`Fin 2` to `OddForestDoublePrimeVert k`. -/
abbrev OddForestTriplePrimeVert (k : ℕ) : Type :=
  OddForestDoublePrimeVert k ⊕ (Fin (oddAddedBlueEdges k) × Fin 2)

/-- Symmetric red adjacency on `OddForestTriplePrimeVert k`. -/
@[expose] def oddTripleRedAdj (k : ℕ) :
    OddForestTriplePrimeVert k → OddForestTriplePrimeVert k → Prop
  | .inl u, .inl v => seqForestRedAdj k (fun _ => 0) (seqY k) (fun _ => 0) u v
  | _, _ => False

/-- Symmetric blue adjacency on `OddForestTriplePrimeVert k`. -/
@[expose] def oddTripleBlueAdj (k : ℕ) :
    OddForestTriplePrimeVert k → OddForestTriplePrimeVert k → Prop
  | .inl u, .inl v => seqForestBlueAdj k (fun _ => 0) (seqY k) (fun _ => 0) u v
  | .inr (i, a), .inr (j, b) => i = j ∧ a ≠ b
  | _, _ => False

private lemma oddTripleRedAdj_symm {k : ℕ} {u v : OddForestTriplePrimeVert k}
    (h : oddTripleRedAdj k u v) : oddTripleRedAdj k v u := by
  rcases u with u | _ <;> rcases v with v | _
  · have h1 : (oddForestDoublePrime k).redGraph.Adj u v :=
      by rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact h
    have h2 := h1.symm
    rwa [oddForestDoublePrime_def, seqForest_redGraph_adj] at h2
  all_goals nomatch h

private lemma oddTripleBlueAdj_symm {k : ℕ} {u v : OddForestTriplePrimeVert k}
    (h : oddTripleBlueAdj k u v) : oddTripleBlueAdj k v u := by
  rcases u with u | ⟨i, a⟩ <;> rcases v with v | ⟨j, b⟩
  · have h1 : (oddForestDoublePrime k).blueGraph.Adj u v :=
      by rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact h
    have h2 := h1.symm
    rwa [oddForestDoublePrime_def, seqForest_blueGraph_adj] at h2
  · nomatch h
  · nomatch h
  · exact ⟨h.1.symm, h.2.symm⟩

private lemma oddTripleRedAdj_irrefl {k : ℕ} (u : OddForestTriplePrimeVert k) :
    ¬ oddTripleRedAdj k u u := by
  rcases u with u | _
  · intro h
    have h1 : (oddForestDoublePrime k).redGraph.Adj u u :=
      by rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact h
    exact h1.ne rfl
  · exact not_false

private lemma oddTripleBlueAdj_irrefl {k : ℕ} (u : OddForestTriplePrimeVert k) :
    ¬ oddTripleBlueAdj k u u := by
  rcases u with u | ⟨i, a⟩
  · intro h
    have h1 : (oddForestDoublePrime k).blueGraph.Adj u u :=
      by rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact h
    exact h1.ne rfl
  · rintro ⟨_, hne⟩; exact hne rfl

private lemma oddTripleRedAdj_not_blueAdj {k : ℕ} {u v : OddForestTriplePrimeVert k}
    (hr : oddTripleRedAdj k u v) : ¬ oddTripleBlueAdj k u v := by
  rcases u with u | _ <;> rcases v with v | _
  · intro hb
    have h1 : (oddForestDoublePrime k).redGraph.Adj u v :=
      by rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact hr
    have h2 : (oddForestDoublePrime k).blueGraph.Adj u v :=
      by rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact hb
    exact SimpleGraph.disjoint_left.mp (oddForestDoublePrime k).disjoint_redGraph_blueGraph u v
      h1 h2
  all_goals nomatch hr

instance instDecidableRelOddTripleRedAdj (k : ℕ) : DecidableRel (oddTripleRedAdj k) := fun u v => by
  rcases u with u | _ <;> rcases v with v | _ <;> dsimp only [oddTripleRedAdj] <;> infer_instance

instance instDecidableRelOddTripleBlueAdj (k : ℕ) :
    DecidableRel (oddTripleBlueAdj k) := fun u v => by
  rcases u with u | _ <;> rcases v with v | _ <;> dsimp only [oddTripleBlueAdj] <;> infer_instance

/-- The intermediate edge-colored graph `oddForestTriplePrime k` obtained from
`oddForestDoublePrime k` by adding `oddAddedBlueEdges k` isolated blue edges. -/
def oddForestTriplePrime (k : ℕ) : EdgeColoredGraph (OddForestTriplePrimeVert k) where
  graph :=
    { Adj := fun u v => oddTripleRedAdj k u v ∨ oddTripleBlueAdj k u v
      symm := ⟨fun _ _ h => Or.imp oddTripleRedAdj_symm oddTripleBlueAdj_symm h⟩
      loopless := ⟨fun v h => h.elim (oddTripleRedAdj_irrefl v) (oddTripleBlueAdj_irrefl v)⟩ }
  coloring := SimpleGraph.EdgeLabeling.mk
    (fun u v _ => if oddTripleRedAdj k u v then EdgeColor.red else EdgeColor.blue)
    (fun u v _ => by
      by_cases h : oddTripleRedAdj k u v
      · simp [h, oddTripleRedAdj_symm h]
      · simp [h, show ¬ oddTripleRedAdj k v u from fun hvu => h (oddTripleRedAdj_symm hvu)])

/-- Red adjacency in `oddForestTriplePrime k` agrees with `oddTripleRedAdj k`. -/
theorem oddForestTriplePrime_redGraph_adj {k : ℕ} (u v : OddForestTriplePrimeVert k) :
    (oddForestTriplePrime k).redGraph.Adj u v ↔ oddTripleRedAdj k u v := by
  rw [EdgeColoredGraph.redGraph_adj]; constructor
  · rintro ⟨_, hcol⟩
    change (if oddTripleRedAdj k u v then EdgeColor.red else EdgeColor.blue) = _ at hcol
    by_cases hr : oddTripleRedAdj k u v
    · exact hr
    · simp [hr] at hcol
  · intro hr; refine ⟨Or.inl hr, ?_⟩
    change (if oddTripleRedAdj k u v then EdgeColor.red else EdgeColor.blue) = _; simp [hr]

/-- Blue adjacency in `oddForestTriplePrime k` agrees with `oddTripleBlueAdj k`. -/
theorem oddForestTriplePrime_blueGraph_adj {k : ℕ} (u v : OddForestTriplePrimeVert k) :
    (oddForestTriplePrime k).blueGraph.Adj u v ↔ oddTripleBlueAdj k u v := by
  rw [EdgeColoredGraph.blueGraph_adj]; constructor
  · rintro ⟨hadj, hcol⟩
    change (if oddTripleRedAdj k u v then EdgeColor.red else EdgeColor.blue) = _ at hcol
    rcases hadj with hr | hb
    · simp [hr] at hcol
    · exact hb
  · intro hb; refine ⟨Or.inr hb, ?_⟩
    change (if oddTripleRedAdj k u v then EdgeColor.red else EdgeColor.blue) = _
    simp [show ¬ oddTripleRedAdj k u v from fun hr => oddTripleRedAdj_not_blueAdj hr hb]

/-! ### Vertex and edge count relations among the intermediate graphs -/

private lemma card_oddForest_eq_add_prime (k : ℕ) :
    Fintype.card (OddForestVert k) =
      Fintype.card (OddForestPrimeVert k) + ∑ j : Fin (2 * k + 2), (2 * k + 1) * seqX k j.val := by
  rw [card_seqForestVert, card_seqForestVert]
  have hx : (∑ j : Fin (2 * k + 2), (k + 1) * seqX k j.val) +
        (∑ j : Fin (2 * k + 2), k * seqX k j.val) =
      ∑ j : Fin (2 * k + 2), (2 * k + 1) * seqX k j.val := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_zero, Finset.sum_const_zero]; omega

private lemma edgeCount_oddForest_sub_prime (k : ℕ) :
    (oddForest k).edgeCount - (oddForestPrime k).edgeCount =
      ∑ j : Fin (2 * k + 2), (2 * k + 1) * seqX k j.val := by
  rw [oddForest_def, oddForestPrime_def, seqForest_edgeCount, seqForest_edgeCount]
  simp only [mul_zero, Finset.sum_const_zero]; omega

private lemma card_oddForestPrime_eq_triplePrime (k : ℕ) :
    Fintype.card (OddForestPrimeVert k) = Fintype.card (OddForestTriplePrimeVert k) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, oddAddedBlueEdges,
    card_seqForestVert, card_seqForestVert]
  simp only [mul_zero, Finset.sum_const_zero]
  have hz : 2 * (∑ j : Fin (2 * k + 2), (k + 1) * seqZ k j.val) +
        2 * (∑ j : Fin (2 * k + 2), k * seqZ k j.val) =
      (∑ j : Fin (2 * k + 2), (2 * k + 1) * seqZ k j.val) * 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib, mul_comm 2]
    exact congrArg (· * 2) (Finset.sum_congr rfl fun _ _ => by ring)
  omega

/-- Exact red edge count of `oddForestTriplePrime k`. -/
theorem oddForestTriplePrime_redEdgeCount (k : ℕ) :
    (oddForestTriplePrime k).redEdgeCount = (oddForestDoublePrime k).redEdgeCount := by
  rw [EdgeColoredGraph.redEdgeCount_def, EdgeColoredGraph.redEdgeCount_def]
  refine (Nat.card_eq_of_bijective
    (fun e : (oddForestDoublePrime k).redGraph.edgeSet =>
      (⟨Sym2.map Sum.inl e.1, by
        rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, oddForestTriplePrime_redGraph_adj]
        rwa [oddForestDoublePrime_def, SimpleGraph.mem_edgeSet, seqForest_redGraph_adj] at he⟩ :
        (oddForestTriplePrime k).redGraph.edgeSet)) ⟨?_, ?_⟩).symm
  · intro a b h
    exact Subtype.ext (Sym2.map.injective Sum.inl_injective (congrArg Subtype.val h))
  · rintro ⟨e, he⟩
    suffices ∃ a : (oddForestDoublePrime k).redGraph.edgeSet, Sym2.map Sum.inl a.1 = e from
      let ⟨a, ha⟩ := this; ⟨a, Subtype.ext ha⟩
    revert he; induction e using Sym2.ind with | _ u v =>
    intro he
    rw [SimpleGraph.mem_edgeSet, oddForestTriplePrime_redGraph_adj] at he
    rcases u with u | _ <;> rcases v with v | _
    · refine ⟨⟨s(u, v), ?_⟩, rfl⟩
      rw [oddForestDoublePrime_def, SimpleGraph.mem_edgeSet, seqForest_redGraph_adj]; exact he
    all_goals nomatch he

/-- Exact blue edge count of `oddForestTriplePrime k`. -/
theorem oddForestTriplePrime_blueEdgeCount (k : ℕ) :
    (oddForestTriplePrime k).blueEdgeCount =
      (oddForestDoublePrime k).blueEdgeCount + oddAddedBlueEdges k := by
  rw [EdgeColoredGraph.blueEdgeCount_def, EdgeColoredGraph.blueEdgeCount_def,
    ← Nat.card_fin (oddAddedBlueEdges k), ← Nat.card_sum]
  let g : (oddForestDoublePrime k).blueGraph.edgeSet ⊕ Fin (oddAddedBlueEdges k) →
      (oddForestTriplePrime k).blueGraph.edgeSet :=
    fun
      | .inl e => ⟨Sym2.map Sum.inl e.1, by
          rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
          rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, oddForestTriplePrime_blueGraph_adj]
          rwa [oddForestDoublePrime_def, SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj] at he⟩
      | .inr i => ⟨s(.inr (i, 0), .inr (i, 1)), by
          rw [SimpleGraph.mem_edgeSet, oddForestTriplePrime_blueGraph_adj]
          exact ⟨rfl, by decide⟩⟩
  refine (Nat.card_eq_of_bijective g ⟨?_, ?_⟩).symm
  · intro a b h; have hv := congrArg Subtype.val h
    rcases a with ⟨e, he⟩ | i <;> rcases b with ⟨e', he'⟩ | j
    · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective Sum.inl_injective hv))
    · revert hv; induction e using Sym2.ind with | _ u v =>
      dsimp only [g, Sym2.map_mk]; rw [Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> nomatch h1
    · revert hv; induction e' using Sym2.ind with | _ u v =>
      dsimp only [g, Sym2.map_mk]; rw [Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> nomatch h1
    · dsimp only [g] at hv; rw [Sym2.eq_iff] at hv
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> injection h1 with h1' <;> injection h1' with hij _ <;>
        exact congrArg Sum.inr hij
  · rintro ⟨e, he⟩
    suffices ∃ s, (g s).1 = e from let ⟨s, hs⟩ := this; ⟨s, Subtype.ext hs⟩
    revert he; induction e using Sym2.ind with | _ u v =>
    intro he
    rw [SimpleGraph.mem_edgeSet, oddForestTriplePrime_blueGraph_adj] at he
    rcases u with u | ⟨i, a⟩ <;> rcases v with v | ⟨j, b⟩
    · refine ⟨.inl ⟨s(u, v), ?_⟩, rfl⟩
      rw [oddForestDoublePrime_def, SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj]; exact he
    · nomatch he
    · nomatch he
    · rcases he with ⟨rfl, hab⟩; refine ⟨.inr i, ?_⟩; dsimp only [g]
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (hab rfl)

/-- Exact total edge count of `oddForestTriplePrime k`. -/
theorem oddForestTriplePrime_edgeCount (k : ℕ) :
    (oddForestTriplePrime k).edgeCount =
      (oddForestDoublePrime k).edgeCount + oddAddedBlueEdges k := by
  rw [(oddForestTriplePrime k).edgeCount_eq_red_add_blue,
    (oddForestDoublePrime k).edgeCount_eq_red_add_blue,
    oddForestTriplePrime_redEdgeCount, oddForestTriplePrime_blueEdgeCount, add_assoc]

private lemma edgeCount_prime_sub_triplePrime (k : ℕ) :
    (oddForestPrime k).edgeCount - (oddForestTriplePrime k).edgeCount =
      ∑ j : Fin (2 * k + 2), (2 * k + 1) * seqZ k j.val := by
  rw [oddForestPrime_def, oddForestTriplePrime_edgeCount, oddForestDoublePrime_def,
    seqForest_edgeCount, seqForest_edgeCount, oddAddedBlueEdges]
  simp only [mul_zero, Finset.sum_const_zero]; omega

/-! ### Step 1: Stripping pendant leaves (`oddForest k` to `oddForestPrime k`) -/

private def embedPrimeVert {k : ℕ} : OddForestPrimeVert k → OddForestVert k
  | .path j => .path j
  | .leafR _ r => r.elim0
  | .leafB _ r => r.elim0
  | .isoMinus j r => .isoMinus j r
  | .isoPlus j r => .isoPlus j r
  | .twoR j r => .twoR j r
  | .twoRB j r => .twoRB j r
  | .twoB j r => .twoB j r
  | .twoBB j r => .twoBB j r

private lemma embedPrimeVert_redAdj {k : ℕ} {u v : OddForestPrimeVert k}
    (hr : seqForestRedAdj k (fun _ => 0) (seqY k) (seqZ k) u v) :
    seqForestRedAdj k (seqX k) (seqY k) (seqZ k) (embedPrimeVert u) (embedPrimeVert v) := by
  cases u with
  | leafR _ r | leafB _ r => exact r.elim0
  | _ =>
    cases v with
    | leafR _ r' | leafB _ r' => exact r'.elim0
    | _ => exact hr

private lemma embedPrimeVert_blueAdj {k : ℕ} {u v : OddForestPrimeVert k}
    (hb : seqForestBlueAdj k (fun _ => 0) (seqY k) (seqZ k) u v) :
    seqForestBlueAdj k (seqX k) (seqY k) (seqZ k) (embedPrimeVert u) (embedPrimeVert v) := by
  cases u with
  | leafR _ r | leafB _ r => exact r.elim0
  | _ =>
    cases v with
    | leafR _ r' | leafB _ r' => exact r'.elim0
    | _ => exact hb

private def restrictHomToPrime {k : ℕ} {W : Type*} {G : EdgeColoredGraph W}
    (φ : ColoredHom (oddForest k) G) : ColoredHom (oddForestPrime k) G :=
  (ColoredHom.equivSubtype (oddForestPrime k) G).symm ⟨fun v => φ (embedPrimeVert v), by
    intro u v; rw [oddForestPrime_def, seqForest_redGraph_adj, seqForest_blueGraph_adj]
    exact ⟨fun hr => φ.map_red_adj (by
        rw [oddForest_def, seqForest_redGraph_adj]; exact embedPrimeVert_redAdj hr),
      fun hb => φ.map_blue_adj (by
        rw [oddForest_def, seqForest_blueGraph_adj]; exact embedPrimeVert_blueAdj hb)⟩⟩

private abbrev LeafFiber {W : Type*} (k : ℕ) (G : EdgeColoredGraph W)
    (f : ColoredHom (oddForestPrime k) G) : Type _ :=
  (∀ (j : Fin (2 * k + 2)) (_ : Fin ((k + 1) * seqX k j.val)),
      G.redGraph.neighborSet (f (.path j))) ×
    (∀ (j : Fin (2 * k + 2)) (_ : Fin (k * seqX k j.val)),
      G.blueGraph.neighborSet (f (.path j)))

private def homOddForestEquivSigmaPrime {W : Type*} (k : ℕ) (G : EdgeColoredGraph W) :
    ColoredHom (oddForest k) G ≃ (f : ColoredHom (oddForestPrime k) G) × LeafFiber k G f where
  toFun φ :=
    ⟨restrictHomToPrime φ,
      ⟨fun j r => ⟨φ (.leafR j r), φ.map_red_adj (by
          rw [oddForest_def, seqForest_redGraph_adj]; rfl)⟩,
       fun j r => ⟨φ (.leafB j r), φ.map_blue_adj (by
          rw [oddForest_def, seqForest_blueGraph_adj]; rfl)⟩⟩⟩
  invFun p :=
    (ColoredHom.equivSubtype (oddForest k) G).symm
      ⟨fun v => match v with
        | .path j => p.1 (.path j)
        | .leafR j r => (p.2.1 j r).1
        | .leafB j r => (p.2.2 j r).1
        | .isoMinus j r => p.1 (.isoMinus j r)
        | .isoPlus j r => p.1 (.isoPlus j r)
        | .twoR j r => p.1 (.twoR j r)
        | .twoRB j r => p.1 (.twoRB j r)
        | .twoB j r => p.1 (.twoB j r)
        | .twoBB j r => p.1 (.twoBB j r), by
        intro u v; rw [oddForest_def, seqForest_redGraph_adj, seqForest_blueGraph_adj]
        constructor
        · rcases u with ju | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ |
              ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;>
            rcases v with jv | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ |
              ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩
          all_goals intro hr; try exact False.elim hr
          · exact p.1.map_red_adj (by rw [oddForestPrime_def, seqForest_redGraph_adj]; exact hr)
          · subst ju; exact (p.2.1 j' r').2
          · subst ju
            exact p.1.map_red_adj (by rw [oddForestPrime_def, seqForest_redGraph_adj]; rfl)
          · subst jv; exact ((p.2.1 j r).2).symm
          · exact p.1.map_red_adj (by rw [oddForestPrime_def, seqForest_redGraph_adj]; exact hr)
          · exact p.1.map_red_adj (by rw [oddForestPrime_def, seqForest_redGraph_adj]; exact hr)
          · subst jv
            exact p.1.map_red_adj (by rw [oddForestPrime_def, seqForest_redGraph_adj]; rfl)
        · rcases u with ju | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ |
              ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;>
            rcases v with jv | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ |
              ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩
          all_goals intro hb; try exact False.elim hb
          · exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact hb)
          · subst ju; exact (p.2.2 j' r').2
          · subst ju
            exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; rfl)
          · subst jv; exact ((p.2.2 j r).2).symm
          · exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact hb)
          · exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact hb)
          · exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact hb)
          · exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact hb)
          · subst jv
            exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; rfl)
          · exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact hb)
          · exact p.1.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact hb)⟩
  left_inv φ := by ext v; cases v <;> rfl
  right_inv p := by
    rcases p with ⟨f, fr, fb⟩
    refine Sigma.ext (ColoredHom.ext fun v => ?_) (heq_of_eq (Prod.ext ?_ ?_))
    · cases v with
      | leafR _ r | leafB _ r => exact r.elim0
      | _ => rfl
    · funext j r; rfl
    · funext j r; rfl

/-- First pruning inequality: stripping pendant leaves from `oddForest k` bounds
`homDensity (oddForest k) G` in terms of `homDensity (oddForestPrime k) G`. -/
theorem homDensity_oddForest_le_prime (k : ℕ) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (oddForest k) G ≤
      oddPathBase k ^ ((oddForest k).edgeCount - (oddForestPrime k).edgeCount) *
        homDensity (oddForestPrime k) G := by
  classical
  have hcount : homCount (oddForest k) G =
      ∑ f : ColoredHom (oddForestPrime k) G,
        ∏ j : Fin (2 * k + 2),
          G.redDeg (f (.path j)) ^ ((k + 1) * seqX k j.val) *
            G.blueDeg (f (.path j)) ^ (k * seqX k j.val) := by
    rw [homCount_def, Nat.card_eq_fintype_card,
      Fintype.card_congr (homOddForestEquivSigmaPrime k G), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [LeafFiber]
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      EdgeColoredGraph.redDeg_def, EdgeColoredGraph.blueDeg_def,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  set Sx : ℕ := ∑ j : Fin (2 * k + 2), (2 * k + 1) * seqX k j.val
  have hob := oddPathBase_nonneg k
  have hreal : (homCount (oddForest k) G : ℝ) ≤
      oddPathBase k ^ Sx * (Fintype.card W : ℝ) ^ Sx * (homCount (oddForestPrime k) G : ℝ) := by
    rw [hcount, Nat.cast_sum]
    calc (∑ f : ColoredHom (oddForestPrime k) G,
          ((∏ j : Fin (2 * k + 2),
            G.redDeg (f (.path j)) ^ ((k + 1) * seqX k j.val) *
              G.blueDeg (f (.path j)) ^ (k * seqX k j.val) : ℕ) : ℝ))
        ≤ ∑ _f : ColoredHom (oddForestPrime k) G,
            oddPathBase k ^ Sx * (Fintype.card W : ℝ) ^ Sx := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [Nat.cast_prod]
          calc ∏ j : Fin (2 * k + 2),
                ((G.redDeg (f (.path j)) ^ ((k + 1) * seqX k j.val) *
                  G.blueDeg (f (.path j)) ^ (k * seqX k j.val) : ℕ) : ℝ)
              ≤ ∏ j : Fin (2 * k + 2),
                  (oddPathBase k ^ ((2 * k + 1) * seqX k j.val) *
                    (Fintype.card W : ℝ) ^ ((2 * k + 1) * seqX k j.val)) := by
                gcongr with j _
                push_cast
                have hdeg : (G.redDeg (f (.path j)) : ℝ) + (G.blueDeg (f (.path j)) : ℝ) ≤
                    ((Fintype.card W - 1 : ℕ) : ℝ) := by
                  exact_mod_cast G.redDeg_add_blueDeg_le (f (.path j))
                exact (amgm_odd_step k (seqX k j.val) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  (Nat.cast_nonneg _) hdeg).trans (mul_le_mul_of_nonneg_left
                    (pow_sub_one_le_pow (Fintype.card W) _) (by positivity))
            _ = oddPathBase k ^ Sx * (Fintype.card W : ℝ) ^ Sx := by
                rw [Finset.prod_mul_distrib, finset_prod_pow_sum, finset_prod_pow_sum]
      _ = oddPathBase k ^ Sx * (Fintype.card W : ℝ) ^ Sx *
            (homCount (oddForestPrime k) G : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, homCount_def,
            Nat.card_eq_fintype_card]
  rw [homDensity_def, homDensity_def, edgeCount_oddForest_sub_prime]
  by_cases hW : Fintype.card W = 0
  · have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
    have hc1 : homCount (oddForest k) G = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun φ => hempty.false (φ (.path 0))⟩)
    have hc2 : homCount (oddForestPrime k) G = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun φ => hempty.false (φ (.path 0))⟩)
    simp [hc1, hc2]
  · have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW)
    rw [card_oddForest_eq_add_prime, pow_add]
    calc (homCount (oddForest k) G : ℝ) /
          ((Fintype.card W : ℝ) ^ Fintype.card (OddForestPrimeVert k) *
            (Fintype.card W : ℝ) ^ Sx)
        ≤ (oddPathBase k ^ Sx * (Fintype.card W : ℝ) ^ Sx *
            (homCount (oddForestPrime k) G : ℝ)) /
          ((Fintype.card W : ℝ) ^ Fintype.card (OddForestPrimeVert k) *
            (Fintype.card W : ℝ) ^ Sx) :=
          div_le_div_of_nonneg_right hreal (by positivity)
      _ = oddPathBase k ^ Sx *
          ((homCount (oddForestPrime k) G : ℝ) /
            (Fintype.card W : ℝ) ^ Fintype.card (OddForestPrimeVert k)) := by
          have hn1 : (Fintype.card W : ℝ) ^ Fintype.card (OddForestPrimeVert k) ≠ 0 := by
            positivity
          have hn2 : (Fintype.card W : ℝ) ^ Sx ≠ 0 := by positivity
          field_simp

/-! ### Step 2: Cutting pendant two-paths into isolated blue edges -/

private def embedDoublePrimeVert {k : ℕ} : OddForestDoublePrimeVert k → OddForestPrimeVert k
  | .path j => .path j
  | .leafR _ r | .leafB _ r | .twoR _ r | .twoRB _ r | .twoB _ r | .twoBB _ r => r.elim0
  | .isoMinus j r => .isoMinus j r
  | .isoPlus j r => .isoPlus j r

private lemma embedDoublePrimeVert_redAdj {k : ℕ} {u v : OddForestDoublePrimeVert k}
    (hr : seqForestRedAdj k (fun _ => 0) (seqY k) (fun _ => 0) u v) :
    seqForestRedAdj k (fun _ => 0) (seqY k) (seqZ k)
      (embedDoublePrimeVert u) (embedDoublePrimeVert v) := by
  cases u with
  | leafR _ r | leafB _ r | twoR _ r | twoRB _ r | twoB _ r | twoBB _ r => exact r.elim0
  | _ =>
    cases v with
    | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' => exact r'.elim0
    | _ => exact hr

private lemma embedDoublePrimeVert_blueAdj {k : ℕ} {u v : OddForestDoublePrimeVert k}
    (hb : seqForestBlueAdj k (fun _ => 0) (seqY k) (fun _ => 0) u v) :
    seqForestBlueAdj k (fun _ => 0) (seqY k) (seqZ k)
      (embedDoublePrimeVert u) (embedDoublePrimeVert v) := by
  cases u with
  | leafR _ r | leafB _ r | twoR _ r | twoRB _ r | twoB _ r | twoBB _ r => exact r.elim0
  | _ =>
    cases v with
    | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' => exact r'.elim0
    | _ => exact hb

private def restrictHomToDoublePrime {k : ℕ} {W : Type*} {G : EdgeColoredGraph W}
    (φ : ColoredHom (oddForestPrime k) G) : ColoredHom (oddForestDoublePrime k) G :=
  (ColoredHom.equivSubtype (oddForestDoublePrime k) G).symm ⟨fun v => φ (embedDoublePrimeVert v), by
    intro u v; rw [oddForestDoublePrime_def, seqForest_redGraph_adj, seqForest_blueGraph_adj]
    exact ⟨fun hr => φ.map_red_adj (by
        rw [oddForestPrime_def, seqForest_redGraph_adj]; exact embedDoublePrimeVert_redAdj hr),
      fun hb => φ.map_blue_adj (by
        rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact embedDoublePrimeVert_blueAdj hb)⟩⟩

private abbrev TwoPathFiber {W : Type*} (k : ℕ) (G : EdgeColoredGraph W)
    (f : ColoredHom (oddForestDoublePrime k) G) : Type _ :=
  (∀ (j : Fin (2 * k + 2)) (_ : Fin ((k + 1) * seqZ k j.val)),
      {p : W × W // G.redGraph.Adj (f (.path j)) p.1 ∧ G.blueGraph.Adj p.1 p.2}) ×
    (∀ (j : Fin (2 * k + 2)) (_ : Fin (k * seqZ k j.val)),
      {p : W × W // G.blueGraph.Adj (f (.path j)) p.1 ∧ G.blueGraph.Adj p.1 p.2})

private def homOddForestPrimeEquivSigmaDouble {W : Type*} (k : ℕ) (G : EdgeColoredGraph W) :
    ColoredHom (oddForestPrime k) G ≃
      (f : ColoredHom (oddForestDoublePrime k) G) × TwoPathFiber k G f where
  toFun φ :=
    ⟨restrictHomToDoublePrime φ,
      ⟨fun j r => ⟨(φ (.twoR j r), φ (.twoRB j r)),
          ⟨φ.map_red_adj (by rw [oddForestPrime_def, seqForest_redGraph_adj]; rfl),
           φ.map_blue_adj (by
             rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact ⟨rfl, rfl⟩)⟩⟩,
       fun j r => ⟨(φ (.twoB j r), φ (.twoBB j r)),
          ⟨φ.map_blue_adj (by rw [oddForestPrime_def, seqForest_blueGraph_adj]; rfl),
           φ.map_blue_adj (by
             rw [oddForestPrime_def, seqForest_blueGraph_adj]; exact ⟨rfl, rfl⟩)⟩⟩⟩⟩
  invFun p :=
    (ColoredHom.equivSubtype (oddForestPrime k) G).symm
      ⟨fun v => match v with
        | .path j => p.1 (.path j)
        | .leafR _ r | .leafB _ r => r.elim0
        | .isoMinus j r => p.1 (.isoMinus j r)
        | .isoPlus j r => p.1 (.isoPlus j r)
        | .twoR j r => (p.2.1 j r).1.1
        | .twoRB j r => (p.2.1 j r).1.2
        | .twoB j r => (p.2.2 j r).1.1
        | .twoBB j r => (p.2.2 j r).1.2, by
        intro u v; rw [oddForestPrime_def, seqForest_redGraph_adj, seqForest_blueGraph_adj]
        constructor
        · cases u with
          | leafR _ r | leafB _ r => exact r.elim0
          | path ju =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | path jv =>
              intro hr
              exact p.1.map_red_adj (by
                rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact hr)
            | twoR j' r' => intro hr; subst ju; exact (p.2.1 j' r').2.1
            | _ => intro hr; exact False.elim hr
          | isoMinus j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | isoPlus j' r' =>
              intro hr
              exact p.1.map_red_adj (by
                rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact hr)
            | _ => intro hr; exact False.elim hr
          | isoPlus j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | isoMinus j' r' =>
              intro hr
              exact p.1.map_red_adj (by
                rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact hr)
            | _ => intro hr; exact False.elim hr
          | twoR j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | path jv => intro hr; subst jv; exact ((p.2.1 j r).2.1).symm
            | _ => intro hr; exact False.elim hr
          | twoRB _ _ | twoB _ _ | twoBB _ _ =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | _ => intro hr; exact False.elim hr
        · cases u with
          | leafR _ r | leafB _ r => exact r.elim0
          | path ju =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | path jv =>
              intro hb
              exact p.1.map_blue_adj (by
                rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact hb)
            | twoB j' r' => intro hb; subst ju; exact (p.2.2 j' r').2.1
            | _ => intro hb; exact False.elim hb
          | isoMinus j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | isoPlus j' r' =>
              intro hb
              exact p.1.map_blue_adj (by
                rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact hb)
            | _ => intro hb; exact False.elim hb
          | isoPlus j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | isoMinus j' r' =>
              intro hb
              exact p.1.map_blue_adj (by
                rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact hb)
            | _ => intro hb; exact False.elim hb
          | twoR j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | twoRB j' r' =>
              rintro ⟨hj, hr⟩; cases hj; cases Fin.ext hr; exact (p.2.1 j r).2.2
            | _ => intro hb; exact False.elim hb
          | twoRB j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | twoR j' r' =>
              rintro ⟨hj, hr⟩; cases hj; cases Fin.ext hr; exact ((p.2.1 j r).2.2).symm
            | _ => intro hb; exact False.elim hb
          | twoB j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | path jv => intro hb; subst jv; exact ((p.2.2 j r).2.1).symm
            | twoBB j' r' =>
              rintro ⟨hj, hr⟩; cases hj; cases Fin.ext hr; exact (p.2.2 j r).2.2
            | _ => intro hb; exact False.elim hb
          | twoBB j r =>
            cases v with
            | leafR _ r' | leafB _ r' => exact r'.elim0
            | twoB j' r' =>
              rintro ⟨hj, hr⟩; cases hj; cases Fin.ext hr; exact ((p.2.2 j r).2.2).symm
            | _ => intro hb; exact False.elim hb⟩
  left_inv φ := by
    ext v; cases v with
    | leafR _ r | leafB _ r => exact r.elim0
    | _ => rfl
  right_inv p := by
    rcases p with ⟨f, fr, fb⟩
    refine Sigma.ext (ColoredHom.ext fun v => ?_) (heq_of_eq (Prod.ext ?_ ?_))
    · cases v with
      | leafR _ r | leafB _ r | twoR _ r | twoRB _ r | twoB _ r | twoBB _ r => exact r.elim0
      | _ => rfl
    · funext j r; ext <;> rfl
    · funext j r; ext <;> rfl

private def homTriplePrimeEquiv {W : Type*} (k : ℕ) (G : EdgeColoredGraph W) :
    ColoredHom (oddForestTriplePrime k) G ≃
      ColoredHom (oddForestDoublePrime k) G ×
        (Fin (oddAddedBlueEdges k) → ColoredHom (edgeGraph EdgeColor.blue) G) where
  toFun φ :=
    ⟨(ColoredHom.equivSubtype (oddForestDoublePrime k) G).symm ⟨fun u => φ (.inl u), by
        intro u v; rw [oddForestDoublePrime_def, seqForest_redGraph_adj, seqForest_blueGraph_adj]
        exact ⟨fun hr => φ.map_red_adj ((oddForestTriplePrime_redGraph_adj _ _).mpr hr),
          fun hb => φ.map_blue_adj ((oddForestTriplePrime_blueGraph_adj _ _).mpr hb)⟩⟩,
     fun i => (ColoredHom.equivSubtype (edgeGraph EdgeColor.blue) G).symm ⟨fun a => φ (.inr (i, a)),
        by
          intro a b; constructor
          · intro hr; obtain ⟨_, hc⟩ := ((edgeGraph EdgeColor.blue).redGraph_adj a b).mp hr
            nomatch hc
          · intro hb; obtain ⟨hadj, _⟩ := ((edgeGraph EdgeColor.blue).blueGraph_adj a b).mp hb
            exact φ.map_blue_adj ((oddForestTriplePrime_blueGraph_adj _ _).mpr ⟨rfl, hadj⟩)⟩⟩
  invFun p :=
    (ColoredHom.equivSubtype (oddForestTriplePrime k) G).symm
      ⟨fun | .inl u => p.1 u | .inr (i, a) => p.2 i a, by
        intro u v
        rw [oddForestTriplePrime_redGraph_adj, oddForestTriplePrime_blueGraph_adj]
        constructor
        · rcases u with u | _ <;> rcases v with v | _
          · intro hr
            exact p.1.map_red_adj
              (by rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact hr)
          all_goals intro hr; nomatch hr
        · rcases u with u | ⟨i, a⟩ <;> rcases v with v | ⟨j, b⟩
          · intro hb
            exact p.1.map_blue_adj (by
              rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact hb)
          · intro hb; nomatch hb
          · intro hb; nomatch hb
          · rintro ⟨rfl, hab⟩
            exact (p.2 i).map_blue_adj (((edgeGraph EdgeColor.blue).blueGraph_adj a b).mpr
              ⟨hab, rfl⟩)⟩
  left_inv φ := by ext v; rcases v with _ | ⟨_, _⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨f, g⟩; ext v <;> rfl

/-- Homomorphism count factorization of `oddForestTriplePrime k` into `oddForestDoublePrime k`
and `oddAddedBlueEdges k` isolated blue edges. -/
theorem homCount_oddForestTriplePrime (k : ℕ) {W : Type*} [Finite W] (G : EdgeColoredGraph W) :
    homCount (oddForestTriplePrime k) G =
      (2 * G.blueEdgeCount) ^ oddAddedBlueEdges k * homCount (oddForestDoublePrime k) G := by
  classical
  cases nonempty_fintype W
  rw [homCount_def, homCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (homTriplePrimeEquiv k G), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ← Nat.card_eq_fintype_card (α := ColoredHom (edgeGraph EdgeColor.blue) G),
    ← homCount_def, homCount_edge_blue, mul_comm]

/-- Second pruning inequality: cutting pendant two-edge paths into isolated blue edges bounds
`homDensity (oddForestPrime k) G` in terms of `homDensity (oddForestTriplePrime k) G`. -/
theorem homDensity_oddForestPrime_le_triplePrime (k : ℕ) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (oddForestPrime k) G ≤
      oddPathBase k ^ ((oddForestPrime k).edgeCount - (oddForestTriplePrime k).edgeCount) *
        homDensity (oddForestTriplePrime k) G := by
  classical
  have hcount : homCount (oddForestPrime k) G =
      ∑ f : ColoredHom (oddForestDoublePrime k) G,
        ∏ j : Fin (2 * k + 2),
          G.walkRBCount (f (.path j)) ^ ((k + 1) * seqZ k j.val) *
            G.walkBBCount (f (.path j)) ^ (k * seqZ k j.val) := by
    rw [homCount_def, Nat.card_eq_fintype_card,
      Fintype.card_congr (homOddForestPrimeEquivSigmaDouble k G), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [TwoPathFiber]
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      EdgeColoredGraph.walkRBCount_def, EdgeColoredGraph.walkBBCount_def,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hob := oddPathBase_nonneg k
  have hreal : (homCount (oddForestPrime k) G : ℝ) ≤
      oddPathBase k ^ oddAddedBlueEdges k * (homCount (oddForestTriplePrime k) G : ℝ) := by
    rw [hcount, Nat.cast_sum, homCount_oddForestTriplePrime, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    calc (∑ f : ColoredHom (oddForestDoublePrime k) G,
          ((∏ j : Fin (2 * k + 2),
            G.walkRBCount (f (.path j)) ^ ((k + 1) * seqZ k j.val) *
              G.walkBBCount (f (.path j)) ^ (k * seqZ k j.val) : ℕ) : ℝ))
        ≤ ∑ _f : ColoredHom (oddForestDoublePrime k) G,
            oddPathBase k ^ oddAddedBlueEdges k *
              (2 * (G.blueEdgeCount : ℝ)) ^ oddAddedBlueEdges k := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [Nat.cast_prod]
          calc ∏ j : Fin (2 * k + 2),
                ((G.walkRBCount (f (.path j)) ^ ((k + 1) * seqZ k j.val) *
                  G.walkBBCount (f (.path j)) ^ (k * seqZ k j.val) : ℕ) : ℝ)
              ≤ ∏ j : Fin (2 * k + 2),
                  (oddPathBase k ^ ((2 * k + 1) * seqZ k j.val) *
                    (2 * (G.blueEdgeCount : ℝ)) ^ ((2 * k + 1) * seqZ k j.val)) := by
                gcongr with j _
                push_cast
                have hw : (G.walkRBCount (f (.path j)) : ℝ) +
                    (G.walkBBCount (f (.path j)) : ℝ) ≤ 2 * (G.blueEdgeCount : ℝ) := by
                  have hstrong := G.walkRBCount_add_walkBBCount_add_blueDeg_le (f (.path j))
                  exact_mod_cast Nat.le_of_add_right_le hstrong
                exact amgm_odd_step k (seqZ k j.val) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  (by positivity) hw
            _ = oddPathBase k ^ oddAddedBlueEdges k *
                  (2 * (G.blueEdgeCount : ℝ)) ^ oddAddedBlueEdges k := by
                rw [Finset.prod_mul_distrib, finset_prod_pow_sum, finset_prod_pow_sum,
                  oddAddedBlueEdges]
      _ = oddPathBase k ^ oddAddedBlueEdges k *
            ((2 * (G.blueEdgeCount : ℝ)) ^ oddAddedBlueEdges k *
              (homCount (oddForestDoublePrime k) G : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, homCount_def,
            Nat.card_eq_fintype_card]
          ring
  rw [homDensity_def, homDensity_def, edgeCount_prime_sub_triplePrime,
    card_oddForestPrime_eq_triplePrime, ← oddAddedBlueEdges, mul_div_assoc']
  exact div_le_div_of_nonneg_right hreal (by positivity)

/-! ### Step 3: Stripping isolated red and blue edges (`oddForestTriplePrime k` to `altPath`) -/

/-- Sum of even-indexed entries `∑ i : Fin (k + 1), seqY k (2 * i.val)` governing the `(k + 1) : k`
isolated edge multiplicities in `oddForestTriplePrime k`. -/
def oddEvenYSum (k : ℕ) : ℕ :=
  ∑ i : Fin (k + 1), seqY k (2 * i.val : ℕ)

/-- Definitional unfolding of `oddEvenYSum`. -/
theorem oddEvenYSum_def (k : ℕ) :
    oddEvenYSum k = ∑ i : Fin (k + 1), seqY k (2 * i.val : ℕ) := by
  rfl

private def oddIsoRedCount (k : ℕ) : ℕ :=
  ∑ i : Fin (k + 1), (k + 1) * seqY k (2 * i.val : ℕ)

private def oddIsoBlueCount (k : ℕ) : ℕ :=
  (∑ i : Fin k, (k + 1) * seqY k (2 * i.val + 1 : ℕ)) + oddAddedBlueEdges k

private lemma oddIsoRedCount_eq (k : ℕ) :
    oddIsoRedCount k = (k + 1) * oddEvenYSum k := by
  rw [oddIsoRedCount, oddEvenYSum, Finset.mul_sum]

private lemma oddForestTriplePrime_red_blue_counts (k : ℕ) :
    (oddForestTriplePrime k).redEdgeCount = (k + 1) + oddIsoRedCount k ∧
      (oddForestTriplePrime k).blueEdgeCount = k + oddIsoBlueCount k := by
  constructor
  · rw [oddForestTriplePrime_redEdgeCount, oddForestDoublePrime_def, seqForest_redEdgeCount]
    simp [oddIsoRedCount]
  · rw [oddForestTriplePrime_blueEdgeCount, oddForestDoublePrime_def, seqForest_blueEdgeCount]
    simp [oddIsoBlueCount, add_assoc]

private lemma oddForestTriplePrime_red_blue_ratio {k : ℕ} (hk : 1 ≤ k) :
    k * (oddForestTriplePrime k).redEdgeCount =
      (k + 1) * (oddForestTriplePrime k).blueEdgeCount := by
  have hfull := oddForest_red_blue_ratio hk
  rw [oddForest_def, seqForest_redEdgeCount, seqForest_blueEdgeCount] at hfull
  obtain ⟨hr, hb⟩ := oddForestTriplePrime_red_blue_counts k
  rw [hr, hb, oddIsoRedCount, oddIsoBlueCount, oddAddedBlueEdges]
  have hx : k * (∑ j : Fin (2 * k + 2), (k + 1) * seqX k j.val) =
      (k + 1) * (∑ j : Fin (2 * k + 2), k * seqX k j.val) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hz1 : k * (∑ j : Fin (2 * k + 2), (k + 1) * seqZ k j.val) =
      (k + 1) * (∑ j : Fin (2 * k + 2), k * seqZ k j.val) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hz2 : (k + 1) * (∑ j : Fin (2 * k + 2), (2 * k + 1) * seqZ k j.val) =
      (k + 1) * (∑ j : Fin (2 * k + 2), (k + 1) * seqZ k j.val) +
        (k + 1) * (∑ j : Fin (2 * k + 2), k * seqZ k j.val) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg ((k + 1) * ·) (Finset.sum_congr rfl fun _ _ => by ring)
  linarith

private lemma oddIsoBlueCount_eq {k : ℕ} (hk : 1 ≤ k) :
    oddIsoBlueCount k = k * oddEvenYSum k := by
  have hrat := oddForestTriplePrime_red_blue_ratio hk
  obtain ⟨hr, hb⟩ := oddForestTriplePrime_red_blue_counts k
  rw [hr, hb, oddIsoRedCount_eq] at hrat
  have hmul : (k + 1) * oddIsoBlueCount k = (k + 1) * (k * oddEvenYSum k) := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

private def paritySplitEquiv (k : ℕ) : Fin (k + 1) ⊕ Fin k ≃ Fin (2 * k + 1) where
  toFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr i => ⟨2 * i.val + 1, by omega⟩
  invFun j :=
    if h : j.val % 2 = 0 then .inl ⟨j.val / 2, by omega⟩ else .inr ⟨j.val / 2, by omega⟩
  left_inv
    | .inl i => by
        have hmod : (2 * i.val) % 2 = 0 := by omega
        simp only [hmod, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    | .inr i => by
        have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv j := by
    by_cases hmod : j.val % 2 = 0
    · simp only [hmod, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    · simp only [hmod, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

private lemma card_oddForestTriplePrime_eq {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (OddForestTriplePrimeVert k) =
      (2 * k + 2) + 2 * ((2 * k + 1) * oddEvenYSum k) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_seqForestVert]
  simp only [mul_zero, Finset.sum_const_zero]
  have hysplit : ∑ j : Fin (2 * k + 1), (k + 1) * seqY k j.val =
      (∑ i : Fin (k + 1), (k + 1) * seqY k (2 * i.val : ℕ)) +
        (∑ i : Fin k, (k + 1) * seqY k (2 * i.val + 1 : ℕ)) := by
    rw [← (paritySplitEquiv k).sum_comp, Fintype.sum_sum_type]; rfl
  have hiso : (∑ i : Fin (k + 1), (k + 1) * seqY k (2 * i.val : ℕ)) +
        (∑ i : Fin k, (k + 1) * seqY k (2 * i.val + 1 : ℕ)) + oddAddedBlueEdges k =
      (2 * k + 1) * oddEvenYSum k := by
    calc (∑ i : Fin (k + 1), (k + 1) * seqY k (2 * i.val : ℕ)) +
          (∑ i : Fin k, (k + 1) * seqY k (2 * i.val + 1 : ℕ)) + oddAddedBlueEdges k
        = oddIsoRedCount k + oddIsoBlueCount k := by rw [oddIsoRedCount, oddIsoBlueCount, add_assoc]
      _ = (k + 1) * oddEvenYSum k + k * oddEvenYSum k := by
          rw [oddIsoRedCount_eq, oddIsoBlueCount_eq hk]
      _ = (2 * k + 1) * oddEvenYSum k := by ring
  rw [hysplit]; linarith

private lemma edgeCount_triplePrime_sub_altPath {k : ℕ} (hk : 1 ≤ k) :
    (oddForestTriplePrime k).edgeCount - (altPath (2 * k + 1)).edgeCount =
      (2 * k + 1) * oddEvenYSum k := by
  rw [(oddForestTriplePrime k).edgeCount_eq_red_add_blue,
    (oddForestTriplePrime_red_blue_counts k).1, (oddForestTriplePrime_red_blue_counts k).2,
    oddIsoRedCount_eq, oddIsoBlueCount_eq hk, altPath_edgeCount]
  have hlin : (k + 1) * oddEvenYSum k + k * oddEvenYSum k = (2 * k + 1) * oddEvenYSum k := by ring
  omega

private def isoEdgeColor (k : ℕ) (j : Fin (2 * k + 1)) : EdgeColor :=
  if Even j.val then EdgeColor.red else EdgeColor.blue

private def homDoublePrimeEquiv {W : Type*} (k : ℕ) (G : EdgeColoredGraph W) :
    ColoredHom (oddForestDoublePrime k) G ≃
      ColoredHom (altPath (2 * k + 1)) G ×
        (∀ j : Fin (2 * k + 1),
          Fin ((k + 1) * seqY k j.val) → ColoredHom (edgeGraph (isoEdgeColor k j)) G) where
  toFun φ :=
    ⟨(ColoredHom.equivSubtype (altPath (2 * k + 1)) G).symm ⟨fun j => φ (.path j), by
        intro u v
        exact ⟨fun hr => φ.map_red_adj (by
            rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact hr),
          fun hb => φ.map_blue_adj (by
            rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact hb)⟩⟩,
     fun j r => (ColoredHom.equivSubtype (edgeGraph (isoEdgeColor k j)) G).symm
        ⟨fun a => if a = 0 then φ (.isoMinus j r) else φ (.isoPlus j r), by
          intro a b; constructor
          · intro hr
            obtain ⟨hab, hc⟩ := ((edgeGraph (isoEdgeColor k j)).redGraph_adj a b).mp hr
            change isoEdgeColor k j = EdgeColor.red at hc
            have he : Even j.val := by
              unfold isoEdgeColor at hc
              by_cases h : Even j.val
              · exact h
              · simp [h] at hc
            fin_cases a <;> fin_cases b
            · exact False.elim (hab rfl)
            · exact φ.map_red_adj (by
                rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact ⟨rfl, rfl, he⟩)
            · exact (φ.map_red_adj (by
                rw [oddForestDoublePrime_def, seqForest_redGraph_adj]; exact ⟨rfl, rfl, he⟩)).symm
            · exact False.elim (hab rfl)
          · intro hb
            obtain ⟨hab, hc⟩ := ((edgeGraph (isoEdgeColor k j)).blueGraph_adj a b).mp hb
            change isoEdgeColor k j = EdgeColor.blue at hc
            have ho : Odd j.val := by
              unfold isoEdgeColor at hc
              by_cases h : Even j.val
              · simp [h] at hc
              · exact Nat.not_even_iff_odd.mp h
            fin_cases a <;> fin_cases b
            · exact False.elim (hab rfl)
            · exact φ.map_blue_adj (by
                rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact ⟨rfl, rfl, ho⟩)
            · exact (φ.map_blue_adj (by
                rw [oddForestDoublePrime_def, seqForest_blueGraph_adj]; exact ⟨rfl, rfl, ho⟩)).symm
            · exact False.elim (hab rfl)⟩⟩
  invFun p :=
    (ColoredHom.equivSubtype (oddForestDoublePrime k) G).symm
      ⟨fun v => match v with
        | .path j => p.1 j
        | .leafR _ r | .leafB _ r | .twoR _ r | .twoRB _ r | .twoB _ r | .twoBB _ r => r.elim0
        | .isoMinus j r => p.2 j r 0
        | .isoPlus j r => p.2 j r 1, by
        intro u v; rw [oddForestDoublePrime_def, seqForest_redGraph_adj, seqForest_blueGraph_adj]
        constructor
        · cases u with
          | leafR _ r | leafB _ r | twoR _ r | twoRB _ r | twoB _ r | twoBB _ r => exact r.elim0
          | path ju =>
            cases v with
            | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' =>
              exact r'.elim0
            | path jv => exact fun hr => p.1.map_red_adj hr
            | _ => intro hr; exact False.elim hr
          | isoMinus j r =>
            cases v with
            | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' =>
              exact r'.elim0
            | isoPlus j' r' =>
              rintro ⟨hj, hr, he⟩; cases hj; cases Fin.ext hr
              exact (p.2 j r).map_red_adj
                (((edgeGraph (isoEdgeColor k j)).redGraph_adj 0 1).mpr
                  ⟨Fin.zero_ne_one, ite_eq_left he⟩)
            | _ => intro hr; exact False.elim hr
          | isoPlus j r =>
            cases v with
            | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' =>
              exact r'.elim0
            | isoMinus j' r' =>
              rintro ⟨hj, hr, he⟩; cases hj; cases Fin.ext hr
              exact (p.2 j r).map_red_adj
                (((edgeGraph (isoEdgeColor k j)).redGraph_adj 1 0).mpr
                  ⟨Fin.zero_ne_one.symm, ite_eq_left he⟩)
            | _ => intro hr; exact False.elim hr
        · cases u with
          | leafR _ r | leafB _ r | twoR _ r | twoRB _ r | twoB _ r | twoBB _ r => exact r.elim0
          | path ju =>
            cases v with
            | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' =>
              exact r'.elim0
            | path jv => exact fun hb => p.1.map_blue_adj hb
            | _ => intro hb; exact False.elim hb
          | isoMinus j r =>
            cases v with
            | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' =>
              exact r'.elim0
            | isoPlus j' r' =>
              rintro ⟨hj, hr, ho⟩; cases hj; cases Fin.ext hr
              have hne : ¬ Even j.val := Nat.not_even_iff_odd.mpr ho
              exact (p.2 j r).map_blue_adj
                (((edgeGraph (isoEdgeColor k j)).blueGraph_adj 0 1).mpr
                  ⟨Fin.zero_ne_one, ite_eq_right hne⟩)
            | _ => intro hb; exact False.elim hb
          | isoPlus j r =>
            cases v with
            | leafR _ r' | leafB _ r' | twoR _ r' | twoRB _ r' | twoB _ r' | twoBB _ r' =>
              exact r'.elim0
            | isoMinus j' r' =>
              rintro ⟨hj, hr, ho⟩; cases hj; cases Fin.ext hr
              have hne : ¬ Even j.val := Nat.not_even_iff_odd.mpr ho
              exact (p.2 j r).map_blue_adj
                (((edgeGraph (isoEdgeColor k j)).blueGraph_adj 1 0).mpr
                  ⟨Fin.zero_ne_one.symm, ite_eq_right hne⟩)
            | _ => intro hb; exact False.elim hb⟩
  left_inv φ := by
    ext v; cases v with
    | leafR _ r | leafB _ r | twoR _ r | twoRB _ r | twoB _ r | twoBB _ r => exact r.elim0
    | _ => rfl
  right_inv p := by
    rcases p with ⟨fp, fg⟩
    refine Prod.ext (ColoredHom.ext fun _ => rfl) (funext fun j => funext fun r => ?_)
    ext a; fin_cases a <;> rfl

private lemma finset_prod_nat_pow_sum {ι : Type*} (s : Finset ι) (c : ℕ) (f : ι → ℕ) :
    (∏ i ∈ s, c ^ f i) = c ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

/-- Homomorphism count factorization of `oddForestTriplePrime k` in terms of `altPath (2 * k + 1)`
and isolated red/blue edge counts. -/
theorem homCount_oddForestTriplePrime_eq_altPath {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Finite W]
    (G : EdgeColoredGraph W) :
    homCount (oddForestTriplePrime k) G =
      (2 * G.redEdgeCount) ^ ((k + 1) * oddEvenYSum k) *
        (2 * G.blueEdgeCount) ^ (k * oddEvenYSum k) * homCount (altPath (2 * k + 1)) G := by
  classical
  cases nonempty_fintype W
  have hdp : homCount (oddForestDoublePrime k) G =
      homCount (altPath (2 * k + 1)) G *
        ((2 * G.redEdgeCount) ^ oddIsoRedCount k *
          (2 * G.blueEdgeCount) ^ (∑ i : Fin k, (k + 1) * seqY k (2 * i.val + 1 : ℕ))) := by
    rw [homCount_def, homCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr (homDoublePrimeEquiv k G), Fintype.card_prod, Fintype.card_pi]
    congr 1
    simp_rw [Fintype.card_fun, Fintype.card_fin]
    rw [← (paritySplitEquiv k).prod_comp, Fintype.prod_sum_type]
    congr 1
    · have hred : ∀ i : Fin (k + 1),
          Fintype.card (ColoredHom (edgeGraph (isoEdgeColor k (paritySplitEquiv k (.inl i)))) G) =
            2 * G.redEdgeCount := fun i => by
        have hc : isoEdgeColor k (paritySplitEquiv k (.inl i)) = EdgeColor.red := by
          simp [isoEdgeColor, paritySplitEquiv]
        rw [hc, ← Nat.card_eq_fintype_card, ← homCount_def, homCount_edge_red]
      simp_rw [hred]
      exact finset_prod_nat_pow_sum _ _ _
    · have hblue : ∀ i : Fin k,
          Fintype.card (ColoredHom (edgeGraph (isoEdgeColor k (paritySplitEquiv k (.inr i)))) G) =
            2 * G.blueEdgeCount := fun i => by
        have ho : ¬ Even (2 * i.val + 1) := Nat.not_even_iff_odd.mpr ⟨i.val, rfl⟩
        have hc : isoEdgeColor k (paritySplitEquiv k (.inr i)) = EdgeColor.blue := by
          simp [isoEdgeColor, paritySplitEquiv, ho]
        rw [hc, ← Nat.card_eq_fintype_card, ← homCount_def, homCount_edge_blue]
      simp_rw [hblue]
      exact finset_prod_nat_pow_sum _ _ _
  rw [homCount_oddForestTriplePrime, hdp]
  have hblue : (2 * G.blueEdgeCount) ^ oddAddedBlueEdges k *
      (homCount (altPath (2 * k + 1)) G *
        ((2 * G.redEdgeCount) ^ oddIsoRedCount k *
          (2 * G.blueEdgeCount) ^ (∑ i : Fin k, (k + 1) * seqY k (2 * i.val + 1 : ℕ)))) =
      (2 * G.redEdgeCount) ^ oddIsoRedCount k *
        ((2 * G.blueEdgeCount) ^ (∑ i : Fin k, (k + 1) * seqY k (2 * i.val + 1 : ℕ)) *
          (2 * G.blueEdgeCount) ^ oddAddedBlueEdges k) *
        homCount (altPath (2 * k + 1)) G := by ring
  rw [hblue, ← pow_add, ← oddIsoBlueCount, oddIsoRedCount_eq, oddIsoBlueCount_eq hk]

/-- Third pruning inequality: stripping isolated red and blue edges bounds
`homDensity (oddForestTriplePrime k) G` in terms of `homDensity (altPath (2 * k + 1)) G`. -/
theorem homDensity_oddForestTriplePrime_le_altPath {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (oddForestTriplePrime k) G ≤
      oddPathBase k ^ ((oddForestTriplePrime k).edgeCount - (altPath (2 * k + 1)).edgeCount) *
        homDensity (altPath (2 * k + 1)) G := by
  set s := oddEvenYSum k
  set n := Fintype.card W
  have hed : (2 * (G.redEdgeCount : ℝ)) + (2 * (G.blueEdgeCount : ℝ)) ≤
      ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast G.two_mul_redEdgeCount_add_two_mul_blueEdgeCount_le
  have hob := oddPathBase_nonneg k
  have hamgm : (2 * (G.redEdgeCount : ℝ)) ^ ((k + 1) * s) *
        (2 * (G.blueEdgeCount : ℝ)) ^ (k * s) ≤
      oddPathBase k ^ ((2 * k + 1) * s) * (n : ℝ) ^ (2 * ((2 * k + 1) * s)) :=
    (amgm_odd_step k s (by positivity) (by positivity) (Nat.cast_nonneg _) hed).trans
      (mul_le_mul_of_nonneg_left (pow_mul_sub_one_le_pow n ((2 * k + 1) * s)) (by positivity))
  have hreal : (homCount (oddForestTriplePrime k) G : ℝ) ≤
      oddPathBase k ^ ((2 * k + 1) * s) * (n : ℝ) ^ (2 * ((2 * k + 1) * s)) *
        (homCount (altPath (2 * k + 1)) G : ℝ) := by
    rw [homCount_oddForestTriplePrime_eq_altPath hk]
    push_cast
    exact mul_le_mul_of_nonneg_right hamgm (Nat.cast_nonneg _)
  rw [homDensity_def, homDensity_def, edgeCount_triplePrime_sub_altPath hk]
  by_cases hW : n = 0
  · have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
    have hc1 : homCount (oddForestTriplePrime k) G = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun φ => hempty.false (φ (.inl (.path 0)))⟩)
    have hc2 : homCount (altPath (2 * k + 1)) G = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun φ => hempty.false (φ 0)⟩)
    simp [hc1, hc2]
  · have hWpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW)
    rw [card_oddForestTriplePrime_eq hk, Fintype.card_fin, pow_add]
    calc (homCount (oddForestTriplePrime k) G : ℝ) /
          ((n : ℝ) ^ (2 * k + 2) * (n : ℝ) ^ (2 * ((2 * k + 1) * s)))
        ≤ (oddPathBase k ^ ((2 * k + 1) * s) * (n : ℝ) ^ (2 * ((2 * k + 1) * s)) *
            (homCount (altPath (2 * k + 1)) G : ℝ)) /
          ((n : ℝ) ^ (2 * k + 2) * (n : ℝ) ^ (2 * ((2 * k + 1) * s))) :=
          div_le_div_of_nonneg_right hreal (by positivity)
      _ = oddPathBase k ^ ((2 * k + 1) * s) *
          ((homCount (altPath (2 * k + 1)) G : ℝ) / (n : ℝ) ^ (2 * k + 2)) := by
          have hn1 : (n : ℝ) ^ (2 * k + 2) ≠ 0 := by positivity
          have hn2 : (n : ℝ) ^ (2 * ((2 * k + 1) * s)) ≠ 0 := by positivity
          field_simp

/-! ### Combined upper bound, key forest existence lemma, and main semi-inducibility theorem -/

/-- Combined homomorphism density upper bound comparing `oddForest k` and `altPath (2 * k + 1)`
in any finite red/blue edge-colored graph `G`. -/
theorem homDensity_oddForest_le_altPath {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (oddForest k) G ≤
      oddPathBase k ^ ((oddForest k).edgeCount - (altPath (2 * k + 1)).edgeCount) *
        homDensity (altPath (2 * k + 1)) G := by
  have hge1 : (oddForestPrime k).edgeCount ≤ (oddForest k).edgeCount := by
    rw [oddForest_def, oddForestPrime_def, seqForest_edgeCount, seqForest_edgeCount]
    simp only [mul_zero, Finset.sum_const_zero]; omega
  have hge2 : (oddForestTriplePrime k).edgeCount ≤ (oddForestPrime k).edgeCount := by
    rw [oddForestPrime_def, oddForestTriplePrime_edgeCount, oddForestDoublePrime_def,
      seqForest_edgeCount, seqForest_edgeCount, oddAddedBlueEdges]
    simp only [mul_zero, Finset.sum_const_zero]; omega
  have hge3 : (altPath (2 * k + 1)).edgeCount ≤ (oddForestTriplePrime k).edgeCount := by
    rw [(oddForestTriplePrime k).edgeCount_eq_red_add_blue,
      (oddForestTriplePrime_red_blue_counts k).1, (oddForestTriplePrime_red_blue_counts k).2,
      altPath_edgeCount]
    omega
  have hexp : ((oddForest k).edgeCount - (oddForestPrime k).edgeCount) +
        ((oddForestPrime k).edgeCount - (oddForestTriplePrime k).edgeCount) +
        ((oddForestTriplePrime k).edgeCount - (altPath (2 * k + 1)).edgeCount) =
      (oddForest k).edgeCount - (altPath (2 * k + 1)).edgeCount := by omega
  have hb0 := oddPathBase_nonneg k
  calc homDensity (oddForest k) G
      ≤ oddPathBase k ^ ((oddForest k).edgeCount - (oddForestPrime k).edgeCount) *
          homDensity (oddForestPrime k) G := homDensity_oddForest_le_prime k G
    _ ≤ oddPathBase k ^ ((oddForest k).edgeCount - (oddForestPrime k).edgeCount) *
          (oddPathBase k ^ ((oddForestPrime k).edgeCount - (oddForestTriplePrime k).edgeCount) *
            homDensity (oddForestTriplePrime k) G) :=
        mul_le_mul_of_nonneg_left (homDensity_oddForestPrime_le_triplePrime k G) (by positivity)
    _ ≤ oddPathBase k ^ ((oddForest k).edgeCount - (oddForestPrime k).edgeCount) *
          (oddPathBase k ^ ((oddForestPrime k).edgeCount - (oddForestTriplePrime k).edgeCount) *
            (oddPathBase k ^
                ((oddForestTriplePrime k).edgeCount - (altPath (2 * k + 1)).edgeCount) *
              homDensity (altPath (2 * k + 1)) G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (homDensity_oddForestTriplePrime_le_altPath hk G) (by positivity)) (by positivity)
    _ = oddPathBase k ^ ((oddForest k).edgeCount - (altPath (2 * k + 1)).edgeCount) *
          homDensity (altPath (2 * k + 1)) G := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hexp]

/-- Key forest existence theorem: for every `k ≥ 1`, there exists a finite nonempty red/blue
edge-colored forest `H` with strictly more edges than `altPath (2 * k + 1)` and red-to-blue
edge-count ratio `k * H.redEdgeCount = (k + 1) * H.blueEdgeCount` whose homomorphism density
satisfies both the entropy lower bound and the local-pruning upper bound in every finite
edge-colored graph `G`. -/
theorem exists_odd_forest_key_bounds.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : EdgeColoredGraph V),
      H.graph.IsAcyclic ∧
      (altPath (2 * k + 1)).edgeCount < H.edgeCount ∧
      k * H.redEdgeCount = (k + 1) * H.blueEdgeCount ∧
      ∀ {W : Type u} [Fintype W] (G : EdgeColoredGraph W),
        homDensity (altPath (2 * k + 1)) G ^ (1 / ((altPath (2 * k + 1)).edgeCount : ℝ)) ≤
          homDensity H G ^ (1 / (H.edgeCount : ℝ)) ∧
        homDensity H G ≤
          ((k : ℝ) ^ ((k : ℝ) / (2 * k + 1)) * (k + 1 : ℝ) ^ ((k + 1 : ℝ) / (2 * k + 1)) *
              (2 * k + 1 : ℝ)⁻¹) ^ (H.edgeCount - (altPath (2 * k + 1)).edgeCount) *
            homDensity (altPath (2 * k + 1)) G :=
  ⟨OddForestVert k, inferInstance, inferInstance, oddForest k,
    oddForest_isAcyclic k, altPath_edgeCount_lt_oddForest hk, oddForest_red_blue_ratio hk,
    fun G => ⟨homDensity_altPath_le_oddForest hk G, by
      rw [← oddPathBase_def]; exact homDensity_oddForest_le_altPath hk G⟩⟩

/-- Semi-inducibility upper bound for odd alternating paths (division form): for every `k ≥ 1`
and finite red/blue edge-colored graph `G`, `homDensity (altPath (2 * k + 1)) G` is at most
`((k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1)) / (2 * k + 1 : ℝ) ^ (2 * k + 1)`. -/
theorem homDensity_altPath_odd_le_div {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath (2 * k + 1)) G ≤
      ((k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1)) / (2 * k + 1 : ℝ) ^ (2 * k + 1) := by
  by_cases ht0 : homDensity (altPath (2 * k + 1)) G = 0
  · rw [ht0]; positivity
  · have htpos : 0 < homDensity (altPath (2 * k + 1)) G :=
      lt_of_le_of_ne (homDensity_nonneg _ G) (Ne.symm ht0)
    set H := oddForest k
    set eP := (altPath (2 * k + 1)).edgeCount
    set eH := H.edgeCount
    have heP : eP = 2 * k + 1 := altPath_edgeCount (2 * k + 1)
    have hlt : eP < eH := altPath_edgeCount_lt_oddForest hk
    have heP_pos : (0 : ℝ) < eP := by rw [heP]; positivity
    have heH_pos : (0 : ℝ) < eH := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hlow := homDensity_altPath_le_oddForest hk G
    have hup := homDensity_oddForest_le_altPath hk G
    have hpow1 : homDensity (altPath (2 * k + 1)) G ^ eH ≤ homDensity H G ^ eP := by
      have hr1 := Real.rpow_le_rpow (by positivity) hlow (by positivity : (0 : ℝ) ≤ eP * eH)
      have hlhs : (homDensity (altPath (2 * k + 1)) G ^ (1 / (eP : ℝ))) ^ ((eP : ℝ) * eH) =
          homDensity (altPath (2 * k + 1)) G ^ eH := by
        rw [← Real.rpow_mul (homDensity_nonneg _ G)]
        have : 1 / (eP : ℝ) * ((eP : ℝ) * eH) = (eH : ℝ) := by field_simp
        rw [this, Real.rpow_natCast]
      have hrhs : (homDensity H G ^ (1 / (eH : ℝ))) ^ ((eP : ℝ) * eH) =
          homDensity H G ^ eP := by
        rw [← Real.rpow_mul (homDensity_nonneg _ G)]
        have : 1 / (eH : ℝ) * ((eP : ℝ) * eH) = (eP : ℝ) := by field_simp
        rw [this, Real.rpow_natCast]
      rwa [hlhs, hrhs] at hr1
    have hpow2 : homDensity H G ^ eP ≤
        (oddPathBase k ^ eP) ^ (eH - eP) * homDensity (altPath (2 * k + 1)) G ^ eP := by
      calc homDensity H G ^ eP
          ≤ (oddPathBase k ^ (eH - eP) * homDensity (altPath (2 * k + 1)) G) ^ eP :=
            pow_le_pow_left₀ (homDensity_nonneg _ G) hup eP
        _ = (oddPathBase k ^ eP) ^ (eH - eP) * homDensity (altPath (2 * k + 1)) G ^ eP := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm eP]
    have hcomb : homDensity (altPath (2 * k + 1)) G ^ (eH - eP) *
          homDensity (altPath (2 * k + 1)) G ^ eP ≤
        (oddPathBase k ^ eP) ^ (eH - eP) * homDensity (altPath (2 * k + 1)) G ^ eP := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
      exact hpow1.trans hpow2
    have hcancel : homDensity (altPath (2 * k + 1)) G ^ (eH - eP) ≤
        (oddPathBase k ^ eP) ^ (eH - eP) :=
      le_of_mul_le_mul_right hcomb (pow_pos htpos eP)
    have hbase : homDensity (altPath (2 * k + 1)) G ≤ oddPathBase k ^ eP := by
      by_contra hgt
      push Not at hgt
      have hstrict : (oddPathBase k ^ eP) ^ (eH - eP) <
          homDensity (altPath (2 * k + 1)) G ^ (eH - eP) :=
        pow_lt_pow_left₀ hgt (pow_nonneg (oddPathBase_nonneg k) eP) (Nat.sub_ne_zero_of_lt hlt)
      linarith
    rwa [heP, oddPathBase_pow_odd_div] at hbase

/-- Main semi-inducibility theorem for odd alternating paths: for every `k ≥ 1` and finite
red/blue edge-colored graph `G`, `homDensity (altPath (2 * k + 1)) G` is bounded above by
`(k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1) * (2 * k + 1 : ℝ) ^ (-(2 * (k : ℤ) + 1 : ℤ))`. -/
theorem homDensity_altPath_odd_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath (2 * k + 1)) G ≤
      (k : ℝ) ^ k * (k + 1 : ℝ) ^ (k + 1) * (2 * k + 1 : ℝ) ^ (-(2 * (k : ℤ) + 1 : ℤ)) := by
  rw [← oddPathBase_pow_odd, oddPathBase_pow_odd_div]
  exact homDensity_altPath_odd_le_div hk G

/-- Exact natural-number homomorphism-count bound for odd alternating paths: in any finite
red/blue edge-colored graph `G`, `(2 * k + 1) ^ (2 * k + 1) * homCount (altPath (2 * k + 1)) G`
is at most `k ^ k * (k + 1) ^ (k + 1) * Fintype.card W ^ (2 * k + 2)`. -/
theorem homCount_altPath_odd_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    (2 * k + 1) ^ (2 * k + 1) * homCount (altPath (2 * k + 1)) G ≤
      k ^ k * (k + 1) ^ (k + 1) * Fintype.card W ^ (2 * k + 2) := by
  by_cases hW : Fintype.card W = 0
  · have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
    have hc : homCount (altPath (2 * k + 1)) G = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun φ => hempty.false (φ 0)⟩)
    simp [hc]
  · have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) ^ (2 * k + 2) :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW)) _
    have hdpos : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ (2 * k + 1) := by positivity
    have hdens := homDensity_altPath_odd_le_div hk G
    rw [homDensity_def, Fintype.card_fin] at hdens
    have hr : ((2 * (k : ℝ) + 1) ^ (2 * k + 1)) * (homCount (altPath (2 * k + 1)) G : ℝ) ≤
        ((k : ℝ) ^ k * ((k : ℝ) + 1) ^ (k + 1)) * (Fintype.card W : ℝ) ^ (2 * k + 2) := by
      have h1 := (div_le_div_iff₀ hWpos hdpos).mp hdens
      linarith
    exact_mod_cast hr

/-- Non-vacuity witness: for every `k : ℕ`, there exists a finite red/blue edge-colored graph on
`Fin (2 * k + 2)` in which `altPath (2 * k + 1)` has strictly positive homomorphism density. -/
theorem exists_pos_homDensity_altPath_odd (k : ℕ) :
    ∃ G : EdgeColoredGraph (Fin (2 * k + 2)), 0 < homDensity (altPath (2 * k + 1)) G := by
  refine ⟨altPath (2 * k + 1), ?_⟩
  rw [homDensity_def, Fintype.card_fin]
  have hpos : 0 < homCount (altPath (2 * k + 1)) (altPath (2 * k + 1)) := by
    rw [homCount_def]
    exact @Nat.card_pos _ ⟨ColoredHom.id (altPath (2 * k + 1))⟩
      (ColoredHom.instFinite (H := altPath (2 * k + 1)) (G := altPath (2 * k + 1)))
  positivity

end Papers.arxiv_2505_03903
