module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyang Zhao, Mingyu Xiao, "An Improved
   Approximation Algorithm for the Capacitated Arc Routing Problem", arXiv:2508.05471,
   https://arxiv.org/abs/2508.05471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05471.SpanningTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tour Decomposition Parameters and Per-Tour Bounds (Section 5: Claims 1–4 and Lemma 6)

This module proves Section 5 of Jingyang Zhao and Mingyu Xiao, *An Improved Approximation
Algorithm for the Capacitated Arc Routing Problem* (`arXiv:2508.05471`): Claims 1–4 and Lemma 6.

For any canonical tour `seq` of length `l ≤ k` (`T = (v₀, v₁, ..., v_{2l}, v₀)`), deleting any
non-customer cycle edge `(v_{2q}, v_{2q+1})` yields a constrained spanning tree of `G[V_T]`
containing all customer edges `E*_T`, and the triangle inequality bounds `2 δ(E*_T)` via paired
prefix and suffix walks around `T`.

## Main definitions

* `Papers.arxiv_2508_05471.tourVert`: cyclic indexing `v_r` (`r mod (2l + 1)`) of the vertices
  of a canonical tour `seq`.
* `Papers.arxiv_2508_05471.CARPInstance.tourAlpha`: the sequence `α_i` (`1 ≤ i ≤ ⌈(l+1)/2⌉`,
  and `0` for `i = 0` or `i > ⌈(l+1)/2⌉`) defined in Section 5.
* `Papers.arxiv_2508_05471.CARPInstance.tourBeta`: the complementary sequence `β_i` of
  normalized customer-edge weights.

## Main results

* `CARPInstance.mstTourCost_le_walkCost_sub_even_edge`: deleting any non-customer cycle edge
  `(v_{2q}, v_{2q+1})` gives `MST_T ≤ c(T) - c(v_{2q}, v_{2q+1})`.
* `CARPInstance.claim1_odd_mst`, `CARPInstance.claim2_odd_delta`: **Claims 1 and 2** for odd `l`.
* `CARPInstance.claim3_even_mst`, `CARPInstance.claim4_even_delta`: **Claims 3 and 4** for even
  `l`.
* `CARPInstance.exists_tour_params`: **Lemma 6**, combining both parities
  and the trivial `c(T) = 0` case.
-/

public section

namespace Papers.arxiv_2508_05471

open Finset

/-! ### Cyclic vertex indexing along a canonical tour -/

/-- List of the `2 * seq.length + 1` distinct vertices `(v₀, v₁, ..., v_{2l})` of a canonical
tour `seq`. -/
def tourVertList {V : Type*} (seq : List (V × V)) : List (Option V) :=
  none :: seq.flatMap fun p => [some p.1, some p.2]

/-- Length of `tourVertList seq` is `2 * seq.length + 1`. -/
theorem length_tourVertList {V : Type*} (seq : List (V × V)) :
    (tourVertList seq).length = 2 * seq.length + 1 := by
  have hfm : (seq.flatMap fun p => [some p.1, some p.2]).length = 2 * seq.length := by
    induction seq with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp [tourVertList, hfm]

/-- Cyclic indexing `v_r` of `(v₀, v₁, ..., v_{2l})` modulo `2 * seq.length + 1`. -/
def tourVert {V : Type*} (seq : List (V × V)) (r : ℕ) : Option V :=
  (tourVertList seq).getD (r % (2 * seq.length + 1)) none

/-- `tourVert seq` is periodic with period `2 * seq.length + 1`. -/
theorem tourVert_mod {V : Type*} (seq : List (V × V)) (r : ℕ) :
    tourVert seq (r % (2 * seq.length + 1)) = tourVert seq r := by
  simp [tourVert]

/-- `tourVert seq 0 = none` (the depot `v₀`). -/
theorem tourVert_zero {V : Type*} (seq : List (V × V)) : tourVert seq 0 = none := by
  simp [tourVert, tourVertList]

/-- `tourVert seq (2 * seq.length + 1) = none` (wrap-around back to `v₀`). -/
theorem tourVert_end {V : Type*} (seq : List (V × V)) :
    tourVert seq (2 * seq.length + 1) = none := by
  simp [tourVert, tourVertList]

private theorem getElem_flatMap_pairs {V : Type*} (seq : List (V × V)) :
    ∀ (j : ℕ) (hj : j < seq.length),
      (seq.flatMap fun p => [some p.1, some p.2])[2 * j]'(by
        have hlen := length_tourVertList seq
        simp only [tourVertList, List.length_cons] at hlen
        omega) = some seq[j].1 ∧
      (seq.flatMap fun p => [some p.1, some p.2])[2 * j + 1]'(by
        have hlen := length_tourVertList seq
        simp only [tourVertList, List.length_cons] at hlen
        omega) = some seq[j].2 := by
  induction seq with
  | nil => intro j hj; simp at hj
  | cons p rest ih =>
    intro j hj
    cases j with
    | zero => simp [List.flatMap_cons]
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      have hrec := ih j' hj'
      have heq1 : 2 * (j' + 1) = 2 * j' + 2 := by omega
      have heq2 : 2 * (j' + 1) + 1 = 2 * j' + 1 + 2 := by omega
      refine ⟨?_, ?_⟩
      · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, heq1,
          List.getElem_cons_succ] using hrec.1
      · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, heq2,
          List.getElem_cons_succ] using hrec.2

/-- For `r < 2 * seq.length + 1`, `tourVert seq r` equals `(tourVertList seq)[r]`. -/
theorem tourVert_eq_getElem {V : Type*} (seq : List (V × V)) {r : ℕ}
    (hr : r < 2 * seq.length + 1) :
    tourVert seq r = (tourVertList seq)[r]'(by rw [length_tourVertList]; exact hr) := by
  have hlt : r < (tourVertList seq).length := by rw [length_tourVertList]; exact hr
  rw [tourVert, Nat.mod_eq_of_lt hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rfl

/-- For `j < seq.length`, `tourVert seq (2 * j + 1) = some seq[j].1`. -/
theorem tourVert_odd {V : Type*} (seq : List (V × V)) {j : ℕ} (hj : j < seq.length) :
    tourVert seq (2 * j + 1) = some seq[j].1 := by
  rw [tourVert_eq_getElem seq (by omega)]
  simpa [tourVertList] using (getElem_flatMap_pairs seq j hj).1

/-- For `j < seq.length`, `tourVert seq (2 * j + 2) = some seq[j].2`. -/
theorem tourVert_even_succ {V : Type*} (seq : List (V × V)) {j : ℕ} (hj : j < seq.length) :
    tourVert seq (2 * j + 2) = some seq[j].2 := by
  rw [tourVert_eq_getElem seq (by omega)]
  simpa [tourVertList] using (getElem_flatMap_pairs seq j hj).2

/-- `tourOfPairs seq` equals `(List.range (2 * seq.length + 2)).map (tourVert seq)`. -/
theorem tourOfPairs_eq_map_tourVert {V : Type*} (seq : List (V × V)) :
    tourOfPairs seq = (List.range (2 * seq.length + 2)).map (tourVert seq) := by
  have hlen : (tourVertList seq).length = 2 * seq.length + 1 := length_tourVertList seq
  have htp : tourOfPairs seq = tourVertList seq ++ [none] := rfl
  rw [htp, List.range_succ, List.map_append, List.map_singleton, tourVert_end]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  exact (tourVert_eq_getElem seq (by omega)).symm

private theorem consecutivePairs_map_range {α : Type*} (f : ℕ → α) :
    ∀ n : ℕ, ((List.range (n + 1)).map f).consecutivePairs =
      (List.range n).map fun r => (f r, f (r + 1))
  | 0 => by simp
  | n + 1 => by
    have hsplit : (List.range (n + 2)).map f =
        ((List.range n).map f ++ [f n]) ++ [f (n + 1)] := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.range_succ, List.map_append,
        List.map_singleton]
    have hne : (List.range n).map f ++ [f n] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
    rw [hsplit, List.consecutivePairs_append hne (List.cons_ne_nil _ _),
      List.getLast_append_singleton, List.head_cons, List.consecutivePairs_singleton]
    have ih := consecutivePairs_map_range f n
    rw [List.range_succ, List.map_append, List.map_singleton] at ih
    rw [ih, List.range_succ, List.map_append, List.map_singleton]

private theorem sum_map_range (n : ℕ) (g : ℕ → ℝ) :
    ((List.range n).map g).sum = ∑ r ∈ Finset.range n, g r := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem sum_map_list_eq_sum_fin {α : Type*} (L : List α) (g : α → ℝ) :
    (L.map g).sum = ∑ j : Fin L.length, g L[j.1] := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change g a + ∑ j : Fin rest.length, g rest[j.1] =
      ∑ j : Fin (rest.length + 1), g (a :: rest)[j.1]
    rw [Fin.sum_univ_succ]
    simp

private theorem sum_range_rev (m k : ℕ) (hk : m ≤ k + 1) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, f (k - j) = ∑ j ∈ Finset.range m, f (k + 1 - m + j) := by
  refine Finset.sum_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_range] at h₁ h₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj; rw [Finset.mem_range] at hj; congr 1; omega

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

/-! ### Exact tour, customer-edge, and delta sum formulas -/

/-- Exact cyclic sum formula for `walkCost I.cost (tourOfPairs seq)`. -/
theorem walkCost_tourOfPairs_eq_sum (seq : List (V × V)) :
    walkCost I.cost (tourOfPairs seq) =
      ∑ r ∈ Finset.range (2 * seq.length + 1),
        I.cost (tourVert seq r) (tourVert seq (r + 1)) := by
  rw [walkCost_eq_sum, tourOfPairs_eq_map_tourVert,
    consecutivePairs_map_range (tourVert seq) (2 * seq.length + 1), List.map_map]
  exact sum_map_range _ _

/-- Exact sum formula for `I.customersCost (tourEdgeSet seq)` on a canonical tour. -/
theorem customersCost_tourEdgeSet_eq_sum {seq : List (V × V)} (hcan : I.IsCanonicalTour seq) :
    I.customersCost (tourEdgeSet seq) =
      ∑ j ∈ Finset.range seq.length,
        I.cost (tourVert seq (2 * j + 1)) (tourVert seq (2 * j + 2)) := by
  rw [I.customersCost_eq_sum, sum_tourEdgeSet_of_nodup I.edgeCost hcan.nodup_edges]
  have hmap : (seq.map fun p => I.edgeCost s(p.1, p.2)) =
      seq.map fun p => I.cost (some p.1) (some p.2) := by
    refine List.map_congr_left fun p _ => I.edgeCost_mk p.1 p.2
  rw [hmap, sum_map_list_eq_sum_fin, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tourVert_odd seq j.2, tourVert_even_succ seq j.2]

/-- Exact sum formula for `2 * I.delta (tourEdgeSet seq)` (Equations `eq4` and `eeq4` in
`main.tex`). -/
theorem two_mul_delta_tourEdgeSet_eq_sum {seq : List (V × V)} (hcan : I.IsCanonicalTour seq) :
    2 * I.delta (tourEdgeSet seq) =
      I.customersCost (tourEdgeSet seq) +
        ∑ j ∈ Finset.range seq.length,
          (I.cost none (tourVert seq (2 * j + 1)) + I.cost none (tourVert seq (2 * j + 2))) := by
  rw [I.delta_eq_sum, I.customersCost_eq_sum, Finset.mul_sum]
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u w => I.cost none (some u) + I.cost none (some w), fun _ _ => add_comm _ _⟩
  have hsum : ∀ e ∈ tourEdgeSet seq, 2 * I.edgeDelta e = I.edgeCost e + g e := by
    intro e _
    induction e using Sym2.ind with
    | _ u w => rw [I.edgeDelta_mk, I.edgeCost_mk]; dsimp only [g]; rw [Sym2.lift_mk]; ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
  congr 1
  rw [sum_tourEdgeSet_of_nodup g hcan.nodup_edges, sum_map_list_eq_sum_fin,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tourVert_odd seq j.2, tourVert_even_succ seq j.2]
  rfl

/-! ### Cycle edge deletion: `MST_T ≤ c(T) - c(v_{2q}, v_{2q+1})` -/

/-- Deleting any non-customer cycle edge `(v_{2q}, v_{2q+1})` (`q ≤ seq.length`) from a canonical
tour `T = tourOfPairs seq` yields a constrained spanning tree of `G[V_T]` containing `E*_T`,
so `MST_T ≤ c(T) - c(v_{2q}, v_{2q+1})`. -/
theorem mstTourCost_le_walkCost_sub_even_edge {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    {q : ℕ} (hq : q ≤ seq.length) :
    I.mstTourCost seq ≤
      walkCost I.cost (tourOfPairs seq) -
        I.cost (tourVert seq (2 * q)) (tourVert seq (2 * q + 1)) := by
  let N := 2 * seq.length + 1
  have hN_pos : 0 < N := by omega
  let rotVerts : List (Option V) := (List.range N).map fun s => tourVert seq (2 * q + 1 + s)
  have htv_nodup : (tourVertList seq).Nodup := by
    rw [tourVertList, List.nodup_cons]
    refine ⟨by simp [List.mem_flatMap], ?_⟩
    have hmap : ∀ L : List (V × V), L.flatMap (fun p => [some p.1, some p.2]) =
        (L.flatMap fun p => [p.1, p.2]).map some := by
      intro L
      induction L with
      | nil => rfl
      | cons p rest ih => simp [List.flatMap_cons, ih]
    rw [hmap seq]
    exact hcan.nodup_vertices.map (Option.some_injective V)
  have htv_inj : ∀ r₁ r₂ : ℕ, r₁ < N → r₂ < N →
      tourVert seq r₁ = tourVert seq r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    rw [tourVert_eq_getElem seq h1, tourVert_eq_getElem seq h2] at heq
    exact (List.Nodup.getElem_inj_iff htv_nodup).mp heq
  have hmod_cases : ∀ s < N, (2 * q + 1 + s) % N =
      if 2 * q + 1 + s < N then 2 * q + 1 + s else 2 * q + 1 + s - N := by
    intro s hs
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrot_nodup : rotVerts.Nodup := by
    refine (List.nodup_range (n := N)).map_on fun s₁ hs₁ s₂ hs₂ heq => ?_
    rw [List.mem_range] at hs₁ hs₂
    rw [← tourVert_mod seq (2 * q + 1 + s₁), ← tourVert_mod seq (2 * q + 1 + s₂)] at heq
    have hmod := htv_inj _ _ (Nat.mod_lt _ hN_pos) (Nat.mod_lt _ hN_pos) heq
    rw [hmod_cases s₁ hs₁, hmod_cases s₂ hs₂] at hmod
    split_ifs at hmod <;> omega
  have hrot_mem : ∀ x : Option V, x ∈ rotVerts ↔ x ∈ tourVertices seq := by
    intro x
    have htv_mem : x ∈ tourVertList seq ↔ x ∈ tourVertices seq := by
      rw [mem_tourVertices_iff]
      simp [tourVertList]
    rw [← htv_mem]
    constructor
    · intro hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      rw [← tourVert_mod seq (2 * q + 1 + s),
        tourVert_eq_getElem seq (Nat.mod_lt _ hN_pos)]
      exact List.getElem_mem _
    · intro hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      rw [length_tourVertList] at hr
      let s := (r + N - (2 * q + 1) % N) % N
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr (Nat.mod_lt _ hN_pos), ?_⟩
      have hcong : (2 * q + 1 + s) % N = r := by
        have hlt : (2 * q + 1) % N < N := Nat.mod_lt _ hN_pos
        dsimp only [s]
        rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod]
        have h1 : ((2 * q + 1) % N + (r + N - (2 * q + 1) % N)) % N = r := by
          rw [show (2 * q + 1) % N + (r + N - (2 * q + 1) % N) = r + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        simpa [Nat.add_mod_mod] using h1
      rw [← tourVert_mod seq (2 * q + 1 + s), hcong, tourVert_eq_getElem seq hr]
  obtain ⟨P, hP_tree, hP_adj, hP_wt⟩ :=
    I.pathGraph_isTree_and_weight (by simp [rotVerts, N]) hrot_nodup hrot_mem
  have hN1 : N - 1 + 1 = N := by omega
  have hcp := consecutivePairs_map_range (fun s => tourVert seq (2 * q + 1 + s)) (N - 1)
  rw [hN1] at hcp
  have hP_sub : IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) P := by
    refine ⟨hP_tree, fun e he u v huv => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    have hv1 : tourVert seq (2 * j + 1) = some p.1 := by rw [tourVert_odd seq hj, hpj]
    have hv2 : tourVert seq (2 * j + 2) = some p.2 := by rw [tourVert_even_succ seq hj, hpj]
    let s := if 2 * q + 1 ≤ 2 * j + 1 then (2 * j + 1) - (2 * q + 1)
             else (2 * j + 1) + N - (2 * q + 1)
    have hs_lt : s < N - 1 := by dsimp only [s]; split_ifs <;> omega
    have hmod1 : (2 * q + 1 + s) % N = 2 * j + 1 := by
      dsimp only [s]
      split_ifs with hle
      · rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt (by omega)]
      · have h1 : 2 * q + 1 + (2 * j + 1 + N - (2 * q + 1)) = (2 * j + 1) + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (2 * q + 1 + (s + 1)) % N = 2 * j + 2 := by
      have h1 : 2 * q + 1 + (s + 1) = (2 * q + 1 + s) + 1 := by omega
      rw [h1, Nat.add_mod, hmod1, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega)]
    have hpair_mem : (some p.1, some p.2) ∈ rotVerts.consecutivePairs := by
      change (some p.1, some p.2) ∈
        ((List.range N).map fun s => tourVert seq (2 * q + 1 + s)).consecutivePairs
      rw [hcp]
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr hs_lt, ?_⟩
      rw [← tourVert_mod seq (2 * q + 1 + s), hmod1, hv1,
        ← tourVert_mod seq (2 * q + 1 + (s + 1)), hmod2, hv2]
    rw [hP_adj]
    change s(u.1, v.1) = s(some p.1, some p.2) at huv
    rw [Sym2.eq_iff] at huv
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h1, h2]; exact hpair_mem)
    · exact Or.inr (by rw [h1, h2]; exact hpair_mem)
  have hwt_eq : walkCost I.cost rotVerts =
      walkCost I.cost (tourOfPairs seq) -
        I.cost (tourVert seq (2 * q)) (tourVert seq (2 * q + 1)) := by
    rw [I.walkCost_tourOfPairs_eq_sum, walkCost_eq_sum]
    rw [show rotVerts = (List.range N).map (fun s => tourVert seq (2 * q + 1 + s)) from rfl,
      hcp, List.map_map, sum_map_range]
    have hbij :
        ∑ s ∈ Finset.range (N - 1),
          I.cost (tourVert seq (2 * q + 1 + s)) (tourVert seq (2 * q + 1 + (s + 1))) =
        ∑ r ∈ (Finset.range N).erase (2 * q), I.cost (tourVert seq r) (tourVert seq (r + 1)) := by
      refine Finset.sum_bij (fun s _ => (2 * q + 1 + s) % N) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_range] at hs
        rw [Finset.mem_erase, Finset.mem_range]
        refine ⟨?_, Nat.mod_lt _ hN_pos⟩
        intro heq
        rw [hmod_cases s (by omega)] at heq
        split_ifs at heq <;> omega
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_range] at hs₁ hs₂
        rw [hmod_cases s₁ (by omega), hmod_cases s₂ (by omega)] at heq
        split_ifs at heq <;> omega
      · intro r hr
        rw [Finset.mem_erase, Finset.mem_range] at hr
        let s := if 2 * q + 1 ≤ r then r - (2 * q + 1) else r + N - (2 * q + 1)
        refine ⟨s, Finset.mem_range.mpr (by dsimp only [s]; split_ifs <;> omega), ?_⟩
        dsimp only [s]
        split_ifs with hle
        · rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hr.2]
        · have h1 : 2 * q + 1 + (r + N - (2 * q + 1)) = r + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr.2]
      · intro s _
        have hmod_succ : ((2 * q + 1 + s) % N + 1) % N = (2 * q + 1 + (s + 1)) % N := by
          rw [Nat.mod_add_mod, show 2 * q + 1 + s + 1 = 2 * q + 1 + (s + 1) by omega]
        rw [← tourVert_mod seq (2 * q + 1 + s),
          ← tourVert_mod seq (2 * q + 1 + (s + 1)), ← hmod_succ, tourVert_mod, tourVert_mod]
    have herase :
        ∑ r ∈ (Finset.range N).erase (2 * q), I.cost (tourVert seq r) (tourVert seq (r + 1)) +
          I.cost (tourVert seq (2 * q)) (tourVert seq (2 * q + 1)) =
        ∑ r ∈ Finset.range N, I.cost (tourVert seq r) (tourVert seq (r + 1)) :=
      Finset.sum_erase_add (Finset.range N)
        (fun r => I.cost (tourVert seq r) (tourVert seq (r + 1)))
        (Finset.mem_range.mpr (by omega))
    dsimp only [Function.comp_apply]
    linarith
  have hmst := I.mstTourCost_le hP_sub
  rw [hP_wt, hwt_eq] at hmst
  exact hmst

/-! ### Prefix, suffix, and paired-edge triangle-inequality bounds -/

/-- Prefix triangle inequality: `c(v₀, v_m) ≤ ∑_{r=0}^{m-1} c(v_r, v_{r+1})`. -/
theorem cost_none_tourVert_le_prefix (seq : List (V × V)) (m : ℕ) :
    I.cost none (tourVert seq m) ≤
      ∑ r ∈ Finset.range m, I.cost (tourVert seq r) (tourVert seq (r + 1)) := by
  induction m with
  | zero => rw [tourVert_zero, I.cost_self, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [I.cost_triangle none (tourVert seq m) (tourVert seq (m + 1))]

/-- Suffix triangle inequality: `c(v₀, v_{2l+1-m}) ≤ ∑_{r=0}^{m-1} c(v_{2l-r}, v_{2l+1-r})`. -/
theorem cost_none_tourVert_le_suffix (seq : List (V × V)) {m : ℕ}
    (hm : m ≤ 2 * seq.length + 1) :
    I.cost none (tourVert seq (2 * seq.length + 1 - m)) ≤
      ∑ r ∈ Finset.range m,
        I.cost (tourVert seq (2 * seq.length - r)) (tourVert seq (2 * seq.length + 1 - r)) := by
  induction m with
  | zero => rw [Nat.sub_zero, tourVert_end, I.cost_self, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hih := ih (by omega)
    have heq : 2 * seq.length + 1 - (m + 1) = 2 * seq.length - m := by omega
    have htri := I.cost_triangle none (tourVert seq (2 * seq.length + 1 - m))
      (tourVert seq (2 * seq.length - m))
    have hsym := I.cost_symm (tourVert seq (2 * seq.length + 1 - m))
      (tourVert seq (2 * seq.length - m))
    rw [heq]
    linarith

private theorem sum_Icc_double (x : ℕ → ℝ) :
    ∀ t : ℕ, 1 ≤ t →
      ∑ i ∈ Finset.Icc 1 (t - 1), ∑ j ∈ Finset.Icc 1 i, x j =
        ∑ j ∈ Finset.Icc 1 t, ((t : ℝ) - (j : ℝ)) * x j := by
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hih : ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 i, x j =
          ∑ j ∈ Finset.Icc 1 (m + 1), (((m + 1 : ℕ) : ℝ) - (j : ℝ)) * x j := by
        simpa using ih (by omega)
      have hsplit_lhs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit_rhs : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      change ∑ i ∈ Finset.Icc 1 (m + 1), ∑ j ∈ Finset.Icc 1 i, x j =
        ∑ j ∈ Finset.Icc 1 (m + 2), (((m + 2 : ℕ) : ℝ) - (j : ℝ)) * x j
      rw [hsplit_lhs, Finset.sum_insert (by simp), hih, hsplit_rhs, Finset.sum_insert (by simp)]
      have hzero : (((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ)) * x (m + 2) = 0 := by ring
      rw [hzero, zero_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring

private theorem sum_range_two_mul_sub_one (g : ℕ → ℝ) :
    ∀ i : ℕ, 1 ≤ i →
      ∑ r ∈ Finset.range (2 * i - 1), g r =
        (∑ j ∈ Finset.Icc 1 i, g (2 * j - 2)) + ∑ j ∈ Finset.Icc 1 (i - 1), g (2 * j - 1) := by
  intro i hi
  induction i with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hih : ∑ r ∈ Finset.range (2 * (m + 1) - 1), g r =
          (∑ j ∈ Finset.Icc 1 (m + 1), g (2 * j - 2)) + ∑ j ∈ Finset.Icc 1 m, g (2 * j - 1) := by
        simpa using ih (by omega)
      have h1 : 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 1 + 1 := by omega
      have hIcc1 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub : m + 2 - 1 = m + 1 := by omega
      have he2 : 2 * (m + 1) - 1 + 1 = 2 * (m + 2) - 2 := by omega
      have hodd_step : ∑ j ∈ Finset.Icc 1 (m + 1), g (2 * j - 1) =
          g (2 * (m + 1) - 1) + ∑ j ∈ Finset.Icc 1 m, g (2 * j - 1) := by
        rw [hIcc2, Finset.sum_insert (by simp)]
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, hih, hIcc1,
        Finset.sum_insert (by simp), hsub, hodd_step, he2]
      ring

/-! ### Unnormalized parameters `ã_i, b̃_i` and normalized parameters `α_i, β_i` -/

/-- Number of active tour parameter pairs `t = ⌈(l + 1) / 2⌉ = (l + 2) / 2`. -/
def tourParamCount (seq : List (V × V)) : ℕ :=
  (seq.length + 2) / 2

omit [Fintype V] [DecidableEq V] in
/-- Every tour has at least one parameter pair (`1 ≤ tourParamCount seq`). -/
theorem one_le_tourParamCount (seq : List (V × V)) : 1 ≤ tourParamCount seq := by
  unfold tourParamCount
  omega

/-- Unnormalized non-customer paired edge weights `ã_i = α_i · c(T)` (Section 5, `main.tex`). -/
def tourAlphaRaw (seq : List (V × V)) (i : ℕ) : ℝ :=
  if i = 0 ∨ tourParamCount seq < i then 0
  else if Odd seq.length ∨ i < tourParamCount seq then
    I.cost (tourVert seq (2 * i - 2)) (tourVert seq (2 * i - 1)) +
      I.cost (tourVert seq (2 * seq.length + 2 - 2 * i))
        (tourVert seq (2 * seq.length + 3 - 2 * i))
  else
    I.cost (tourVert seq (2 * tourParamCount seq - 2))
      (tourVert seq (2 * tourParamCount seq - 1))

/-- Unnormalized customer paired edge weights `b̃_i = β_i · c(T)` (Section 5, `main.tex`). -/
def tourBetaRaw (seq : List (V × V)) (i : ℕ) : ℝ :=
  if i = 0 ∨ tourParamCount seq < i then 0
  else if i < tourParamCount seq then
    I.cost (tourVert seq (2 * i - 1)) (tourVert seq (2 * i)) +
      I.cost (tourVert seq (2 * seq.length + 1 - 2 * i))
        (tourVert seq (2 * seq.length + 2 - 2 * i))
  else if Odd seq.length then
    I.cost (tourVert seq (2 * tourParamCount seq - 1))
      (tourVert seq (2 * tourParamCount seq))
  else 0

/-- Normalized tour parameters `α_i` from Section 5 (`0` when `c(T) = 0`). -/
noncomputable def tourAlpha (seq : List (V × V)) (i : ℕ) : ℝ :=
  if walkCost I.cost (tourOfPairs seq) = 0 then 0
  else I.tourAlphaRaw seq i / walkCost I.cost (tourOfPairs seq)

/-- Normalized complementary parameters `β_i` from Section 5 (`0` when `c(T) = 0`). -/
noncomputable def tourBeta (seq : List (V × V)) (i : ℕ) : ℝ :=
  if walkCost I.cost (tourOfPairs seq) = 0 then 0
  else I.tourBetaRaw seq i / walkCost I.cost (tourOfPairs seq)

/-- Nonnegativity of `tourAlphaRaw`. -/
theorem tourAlphaRaw_nonneg (seq : List (V × V)) (i : ℕ) : 0 ≤ I.tourAlphaRaw seq i := by
  dsimp only [tourAlphaRaw]
  split_ifs <;> linarith [I.cost_nonneg (tourVert seq (2 * i - 2)) (tourVert seq (2 * i - 1)),
    I.cost_nonneg (tourVert seq (2 * seq.length + 2 - 2 * i))
      (tourVert seq (2 * seq.length + 3 - 2 * i)),
    I.cost_nonneg (tourVert seq (2 * tourParamCount seq - 2))
      (tourVert seq (2 * tourParamCount seq - 1))]

/-- Nonnegativity of `tourBetaRaw`. -/
theorem tourBetaRaw_nonneg (seq : List (V × V)) (i : ℕ) : 0 ≤ I.tourBetaRaw seq i := by
  dsimp only [tourBetaRaw]
  split_ifs <;> linarith [I.cost_nonneg (tourVert seq (2 * i - 1)) (tourVert seq (2 * i)),
    I.cost_nonneg (tourVert seq (2 * seq.length + 1 - 2 * i))
      (tourVert seq (2 * seq.length + 2 - 2 * i)),
    I.cost_nonneg (tourVert seq (2 * tourParamCount seq - 1))
      (tourVert seq (2 * tourParamCount seq))]

/-- Support of `tourAlphaRaw`: vanishes for `i = 0` or `tourParamCount seq < i`. -/
theorem tourAlphaRaw_eq_zero_of_outside (seq : List (V × V)) {i : ℕ}
    (hi : i = 0 ∨ tourParamCount seq < i) : I.tourAlphaRaw seq i = 0 := by
  simp [tourAlphaRaw, hi]

/-- Support of `tourAlpha`: vanishes for `i = 0` or `tourParamCount seq < i`. -/
theorem tourAlpha_eq_zero_of_outside (seq : List (V × V)) {i : ℕ}
    (hi : i = 0 ∨ tourParamCount seq < i) : I.tourAlpha seq i = 0 := by
  simp [tourAlpha, I.tourAlphaRaw_eq_zero_of_outside seq hi]

/-- Nonnegativity of `tourAlpha`. -/
theorem tourAlpha_nonneg (seq : List (V × V)) (i : ℕ) : 0 ≤ I.tourAlpha seq i := by
  dsimp only [tourAlpha]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (I.tourAlphaRaw_nonneg seq i)
      (walkCost_nonneg I.cost_nonneg (tourOfPairs seq))

private theorem tourAlphaRaw_pair {seq : List (V × V)} {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ tourParamCount seq) (hpair : Odd seq.length ∨ i < tourParamCount seq) :
    I.tourAlphaRaw seq i =
      I.cost (tourVert seq (2 * i - 2)) (tourVert seq (2 * i - 1)) +
        I.cost (tourVert seq (2 * seq.length + 2 - 2 * i))
          (tourVert seq (2 * seq.length + 3 - 2 * i)) := by
  dsimp only [tourAlphaRaw]
  rw [ite_eq_right (by omega), ite_eq_left hpair]

private theorem tourAlphaRaw_even_last {seq : List (V × V)} (heven : Even seq.length) :
    I.tourAlphaRaw seq (tourParamCount seq) =
      I.cost (tourVert seq (2 * tourParamCount seq - 2))
        (tourVert seq (2 * tourParamCount seq - 1)) := by
  have h1 : ¬ (tourParamCount seq = 0 ∨ tourParamCount seq < tourParamCount seq) := by
    dsimp only [tourParamCount]; omega
  have h2 : ¬ (Odd seq.length ∨ tourParamCount seq < tourParamCount seq) := by
    simp [Nat.not_odd_iff_even.mpr heven]
  dsimp only [tourAlphaRaw]
  rw [ite_eq_right h1, ite_eq_right h2]

private theorem tourBetaRaw_lt {seq : List (V × V)} {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i < tourParamCount seq) :
    I.tourBetaRaw seq i =
      I.cost (tourVert seq (2 * i - 1)) (tourVert seq (2 * i)) +
        I.cost (tourVert seq (2 * seq.length + 1 - 2 * i))
          (tourVert seq (2 * seq.length + 2 - 2 * i)) := by
  dsimp only [tourBetaRaw]
  rw [ite_eq_right (by omega), ite_eq_left hi2]

private theorem tourBetaRaw_odd_last {seq : List (V × V)} (hodd : Odd seq.length) :
    I.tourBetaRaw seq (tourParamCount seq) =
      I.cost (tourVert seq (2 * tourParamCount seq - 1))
        (tourVert seq (2 * tourParamCount seq)) := by
  have h1 : ¬ (tourParamCount seq = 0 ∨ tourParamCount seq < tourParamCount seq) := by
    dsimp only [tourParamCount]; omega
  dsimp only [tourBetaRaw]
  rw [ite_eq_right h1, ite_eq_right (lt_irrefl _), ite_eq_left hodd]

private theorem tourBetaRaw_even_last {seq : List (V × V)} (heven : Even seq.length) :
    I.tourBetaRaw seq (tourParamCount seq) = 0 := by
  have h1 : ¬ (tourParamCount seq = 0 ∨ tourParamCount seq < tourParamCount seq) := by
    dsimp only [tourParamCount]; omega
  dsimp only [tourBetaRaw]
  rw [ite_eq_right h1, ite_eq_right (lt_irrefl _), ite_eq_right (Nat.not_odd_iff_even.mpr heven)]

/-- Exact partition of customer-edge cost: `∑_{i=1}^t b̃_i = c(E*_T)`. -/
theorem sum_tourBetaRaw_eq_customersCost {seq : List (V × V)} (hcan : I.IsCanonicalTour seq) :
    ∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourBetaRaw seq i =
      I.customersCost (tourEdgeSet seq) := by
  rw [I.customersCost_tourEdgeSet_eq_sum hcan]
  let f : ℕ → ℝ := fun j => I.cost (tourVert seq (2 * j + 1)) (tourVert seq (2 * j + 2))
  change ∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourBetaRaw seq i =
    ∑ j ∈ Finset.range seq.length, f j
  have hsplit_t : Finset.Icc 1 (tourParamCount seq) =
      insert (tourParamCount seq) (Finset.Icc 1 (tourParamCount seq - 1)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert, tourParamCount]; omega
  rw [hsplit_t, Finset.sum_insert (by simp [tourParamCount])]
  by_cases hodd : Odd seq.length
  · obtain ⟨m, hm⟩ := hodd
    have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
    have hlast : I.tourBetaRaw seq (tourParamCount seq) = f m := by
      rw [I.tourBetaRaw_odd_last ⟨m, hm⟩]
      dsimp only [f]
      rw [show 2 * tourParamCount seq - 1 = 2 * m + 1 by omega,
        show 2 * tourParamCount seq = 2 * m + 2 by omega]
    have hbody : ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1), I.tourBetaRaw seq i =
        (∑ j ∈ Finset.range m, f j) + ∑ j ∈ Finset.range m, f (2 * m - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ h₁ i₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [I.tourBetaRaw_lt hi.1 (by omega)]
        dsimp only [f]
        rw [show 2 * seq.length + 1 - 2 * i = 2 * (2 * m - (i - 1)) + 1 by omega,
          show 2 * seq.length + 2 - 2 * i = 2 * (2 * m - (i - 1)) + 2 by omega,
          show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
          show 2 * i = 2 * (i - 1) + 2 by omega]
    rw [hlast, hbody, sum_range_rev m (2 * m) (by omega) f]
    have hr : ∑ j ∈ Finset.range seq.length, f j =
        (∑ j ∈ Finset.range m, f j) + f m + ∑ j ∈ Finset.range m, f (2 * m + 1 - m + j) := by
      rw [show seq.length = m + 1 + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [hr]; ring
  · have heven : Even seq.length := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := heven
    have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
    have hbody : ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1), I.tourBetaRaw seq i =
        (∑ j ∈ Finset.range m, f j) + ∑ j ∈ Finset.range m, f (2 * m - 1 - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ h₁ i₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [I.tourBetaRaw_lt hi.1 (by omega)]
        dsimp only [f]
        rw [show 2 * seq.length + 1 - 2 * i = 2 * (2 * m - 1 - (i - 1)) + 1 by omega,
          show 2 * seq.length + 2 - 2 * i = 2 * (2 * m - 1 - (i - 1)) + 2 by omega,
          show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
          show 2 * i = 2 * (i - 1) + 2 by omega]
    rw [I.tourBetaRaw_even_last ⟨m, hm⟩, zero_add, hbody]
    cases m with
    | zero => simp [hm]
    | succ m' =>
      rw [sum_range_rev (m' + 1) (2 * (m' + 1) - 1) (by omega) f]
      have hr : ∑ j ∈ Finset.range seq.length, f j =
          (∑ j ∈ Finset.range (m' + 1), f j) +
            ∑ j ∈ Finset.range (m' + 1), f (2 * (m' + 1) - 1 + 1 - (m' + 1) + j) := by
        rw [show seq.length = (m' + 1) + (m' + 1) by omega, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by congr 1; omega
      exact hr.symm

/-- Exact partition of non-customer edge cost:
`∑_{i=1}^t ã_i = ∑_{q=0}^l c(v_{2q}, v_{2q+1})`. -/
theorem sum_tourAlphaRaw_eq_nonCustomers (seq : List (V × V)) :
    ∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i =
      ∑ q ∈ Finset.range (seq.length + 1),
        I.cost (tourVert seq (2 * q)) (tourVert seq (2 * q + 1)) := by
  let f : ℕ → ℝ := fun q => I.cost (tourVert seq (2 * q)) (tourVert seq (2 * q + 1))
  change ∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i =
    ∑ q ∈ Finset.range (seq.length + 1), f q
  by_cases hodd : Odd seq.length
  · obtain ⟨m, hm⟩ := hodd
    have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
    have hbody : ∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i =
        (∑ q ∈ Finset.range (m + 1), f q) + ∑ q ∈ Finset.range (m + 1), f (2 * m + 1 - q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ h₁ i₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
      · intro q hq; rw [Finset.mem_range] at hq
        exact ⟨q + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [I.tourAlphaRaw_pair hi.1 hi.2 (Or.inl ⟨m, hm⟩)]
        dsimp only [f]
        rw [show 2 * i - 2 = 2 * (i - 1) by omega,
          show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
          show 2 * seq.length + 2 - 2 * i = 2 * (2 * m + 1 - (i - 1)) by omega,
          show 2 * seq.length + 3 - 2 * i = 2 * (2 * m + 1 - (i - 1)) + 1 by omega]
    rw [hbody, sum_range_rev (m + 1) (2 * m + 1) (by omega) f]
    have hr : ∑ q ∈ Finset.range (seq.length + 1), f q =
        (∑ q ∈ Finset.range (m + 1), f q) +
          ∑ q ∈ Finset.range (m + 1), f (2 * m + 1 + 1 - (m + 1) + q) := by
      rw [show seq.length + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by congr 1; omega
    exact hr.symm
  · have heven : Even seq.length := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := heven
    have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
    have hsplit_t : Finset.Icc 1 (tourParamCount seq) =
        insert (tourParamCount seq) (Finset.Icc 1 (tourParamCount seq - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_t, Finset.sum_insert (by simp; omega)]
    have hlast : I.tourAlphaRaw seq (tourParamCount seq) = f m := by
      rw [I.tourAlphaRaw_even_last ⟨m, hm⟩]
      dsimp only [f]
      rw [show 2 * tourParamCount seq - 2 = 2 * m by omega,
        show 2 * tourParamCount seq - 1 = 2 * m + 1 by omega]
    have hbody : ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1), I.tourAlphaRaw seq i =
        (∑ q ∈ Finset.range m, f q) + ∑ q ∈ Finset.range m, f (2 * m - q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ h₁ i₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
      · intro q hq; rw [Finset.mem_range] at hq
        exact ⟨q + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [I.tourAlphaRaw_pair hi.1 (by omega) (Or.inr (by omega))]
        dsimp only [f]
        rw [show 2 * i - 2 = 2 * (i - 1) by omega,
          show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
          show 2 * seq.length + 2 - 2 * i = 2 * (2 * m - (i - 1)) by omega,
          show 2 * seq.length + 3 - 2 * i = 2 * (2 * m - (i - 1)) + 1 by omega]
    rw [hlast, hbody, sum_range_rev m (2 * m) (by omega) f]
    have hr : ∑ q ∈ Finset.range (seq.length + 1), f q =
        (∑ q ∈ Finset.range m, f q) + f m + ∑ q ∈ Finset.range m, f (2 * m + 1 - m + q) := by
      rw [show seq.length + 1 = m + 1 + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by congr 1; omega
    rw [hr]; ring

/-- Exact sum identity: `∑_{i=1}^t (ã_i + b̃_i) = c(T)`. -/
theorem sum_tourAlphaRaw_add_tourBetaRaw {seq : List (V × V)} (hcan : I.IsCanonicalTour seq) :
    ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (I.tourAlphaRaw seq i + I.tourBetaRaw seq i) =
      walkCost I.cost (tourOfPairs seq) := by
  rw [Finset.sum_add_distrib, I.sum_tourAlphaRaw_eq_nonCustomers,
    I.sum_tourBetaRaw_eq_customersCost hcan, I.customersCost_tourEdgeSet_eq_sum hcan,
    I.walkCost_tourOfPairs_eq_sum]
  have hsplit := sum_range_two_mul_sub_one
    (fun r => I.cost (tourVert seq r) (tourVert seq (r + 1))) (seq.length + 1) (by omega)
  rw [show 2 * (seq.length + 1) - 1 = 2 * seq.length + 1 by omega] at hsplit
  rw [hsplit]
  have heven : ∑ j ∈ Finset.Icc 1 (seq.length + 1),
      I.cost (tourVert seq (2 * j - 2)) (tourVert seq (2 * j - 2 + 1)) =
      ∑ q ∈ Finset.range (seq.length + 1),
        I.cost (tourVert seq (2 * q)) (tourVert seq (2 * q + 1)) := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
    · intro q hq; rw [Finset.mem_range] at hq
      exact ⟨q + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [show 2 * j - 2 = 2 * (j - 1) by omega, show 2 * (j - 1) + 1 = 2 * (j - 1) + 1 from rfl]
  have hodd : ∑ j ∈ Finset.Icc 1 (seq.length + 1 - 1),
      I.cost (tourVert seq (2 * j - 1)) (tourVert seq (2 * j - 1 + 1)) =
      ∑ q ∈ Finset.range seq.length,
        I.cost (tourVert seq (2 * q + 1)) (tourVert seq (2 * q + 2)) := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
    · intro q hq; rw [Finset.mem_range] at hq
      exact ⟨q + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega,
        show 2 * (j - 1) + 1 + 1 = 2 * (j - 1) + 2 by omega]
  rw [heven, hodd]

/-- Shared Eq. (`eq7`) / (`eeq7`): for any `i ∈ [1, t]` (with `i < t` when `l` is even),
`c(v₀, v_{2i-1}) + c(v₀, v_{2l+2-2i}) ≤ ∑_{j=1}^i (ã_j + b̃_j) - b̃_i`. -/
private theorem paired_depot_dist_le {seq : List (V × V)} {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ tourParamCount seq) (hpair : Odd seq.length ∨ i < tourParamCount seq) :
    I.cost none (tourVert seq (2 * i - 1)) +
      I.cost none (tourVert seq (2 * seq.length + 2 - 2 * i)) ≤
      (∑ j ∈ Finset.Icc 1 i, (I.tourAlphaRaw seq j + I.tourBetaRaw seq j)) -
        I.tourBetaRaw seq i := by
  have h2i_le : 2 * i - 1 ≤ 2 * seq.length + 1 := by
    dsimp only [tourParamCount] at hi2 hpair
    rcases hpair with ⟨m, hm⟩ | hlt <;> omega
  have hpre := I.cost_none_tourVert_le_prefix seq (2 * i - 1)
  have hsuf := I.cost_none_tourVert_le_suffix seq h2i_le
  rw [show 2 * seq.length + 1 - (2 * i - 1) = 2 * seq.length + 2 - 2 * i by omega] at hsuf
  have hcomb :
      I.cost none (tourVert seq (2 * i - 1)) +
        I.cost none (tourVert seq (2 * seq.length + 2 - 2 * i)) ≤
      ∑ r ∈ Finset.range (2 * i - 1),
        (I.cost (tourVert seq r) (tourVert seq (r + 1)) +
          I.cost (tourVert seq (2 * seq.length - r)) (tourVert seq (2 * seq.length + 1 - r))) := by
    rw [Finset.sum_add_distrib]; linarith
  rw [sum_range_two_mul_sub_one _ i hi1] at hcomb
  have hα_eq :
      ∑ j ∈ Finset.Icc 1 i,
        (I.cost (tourVert seq (2 * j - 2)) (tourVert seq (2 * j - 2 + 1)) +
          I.cost (tourVert seq (2 * seq.length - (2 * j - 2)))
            (tourVert seq (2 * seq.length + 1 - (2 * j - 2)))) =
      ∑ j ∈ Finset.Icc 1 i, I.tourAlphaRaw seq j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hjp : Odd seq.length ∨ j < tourParamCount seq :=
      hpair.imp id fun hlt => by omega
    rw [I.tourAlphaRaw_pair hj.1 (by omega) hjp,
      show 2 * j - 2 + 1 = 2 * j - 1 by omega,
      show 2 * seq.length - (2 * j - 2) = 2 * seq.length + 2 - 2 * j by omega,
      show 2 * seq.length + 1 - (2 * j - 2) = 2 * seq.length + 3 - 2 * j by omega]
  have hβ_eq :
      ∑ j ∈ Finset.Icc 1 (i - 1),
        (I.cost (tourVert seq (2 * j - 1)) (tourVert seq (2 * j - 1 + 1)) +
          I.cost (tourVert seq (2 * seq.length - (2 * j - 1)))
            (tourVert seq (2 * seq.length + 1 - (2 * j - 1)))) =
      ∑ j ∈ Finset.Icc 1 (i - 1), I.tourBetaRaw seq j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [I.tourBetaRaw_lt hj.1 (by omega),
      show 2 * j - 1 + 1 = 2 * j by omega,
      show 2 * seq.length - (2 * j - 1) = 2 * seq.length + 1 - 2 * j by omega,
      show 2 * seq.length + 1 - (2 * j - 1) = 2 * seq.length + 2 - 2 * j by omega]
  rw [hα_eq, hβ_eq] at hcomb
  have hsplit : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hβ_split : ∑ j ∈ Finset.Icc 1 i, I.tourBetaRaw seq j =
      I.tourBetaRaw seq i + ∑ j ∈ Finset.Icc 1 (i - 1), I.tourBetaRaw seq j := by
    rw [hsplit, Finset.sum_insert (by simp; omega)]
  rw [Finset.sum_add_distrib, hβ_split]
  linarith

/-! ### Claims 1–4 (`\label{claim1}` – `\label{claim4}`) -/

/-- **Claim 1 (`\label{claim1}`, raw form)**: for odd `|E*_T|`, `MST_T ≤ c(T) - (1 / 2) * ã_i`. -/
theorem claim1_odd_mst_raw {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hodd : Odd seq.length) (i : ℕ) :
    I.mstTourCost seq ≤ walkCost I.cost (tourOfPairs seq) - (1 / 2 : ℝ) * I.tourAlphaRaw seq i := by
  by_cases hout : i = 0 ∨ tourParamCount seq < i
  · rw [I.tourAlphaRaw_eq_zero_of_outside seq hout]
    have h0 := I.mstTourCost_le_walkCost_sub_even_edge hcan (Nat.zero_le _)
    have hnn := I.cost_nonneg (tourVert seq 0) (tourVert seq 1)
    linarith
  · push Not at hout
    obtain ⟨m, hm⟩ := hodd
    have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
    have h1 := I.mstTourCost_le_walkCost_sub_even_edge hcan (q := i - 1) (by omega)
    have h2 := I.mstTourCost_le_walkCost_sub_even_edge hcan (q := seq.length + 1 - i) (by omega)
    rw [I.tourAlphaRaw_pair (by omega) hout.2 (Or.inl ⟨m, hm⟩),
      show 2 * i - 2 = 2 * (i - 1) by omega,
      show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
      show 2 * seq.length + 2 - 2 * i = 2 * (seq.length + 1 - i) by omega,
      show 2 * seq.length + 3 - 2 * i = 2 * (seq.length + 1 - i) + 1 by omega]
    linarith

/-- **Claim 1**: normalized form for odd `|E*_T|` and `c(T) > 0`. -/
theorem claim1_odd_mst {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hodd : Odd seq.length) (hcpos : 0 < walkCost I.cost (tourOfPairs seq)) (i : ℕ) :
    I.mstTourCost seq ≤ (1 - (1 / 2 : ℝ) * I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) := by
  have hraw := I.claim1_odd_mst_raw hcan hodd i
  have hne : walkCost I.cost (tourOfPairs seq) ≠ 0 := ne_of_gt hcpos
  rw [tourAlpha, ite_eq_right hne]
  have hmul : (1 - (1 / 2 : ℝ) * (I.tourAlphaRaw seq i / walkCost I.cost (tourOfPairs seq))) *
      walkCost I.cost (tourOfPairs seq) =
      walkCost I.cost (tourOfPairs seq) - (1 / 2 : ℝ) * I.tourAlphaRaw seq i := by
    field_simp
  rw [hmul]; exact hraw

/-- **Claim 3 (`\label{claim3}`, raw form)**: for even `|E*_T|`, `MST_T ≤ c(T) - (1 / 2) * ã_i`. -/
theorem claim3_even_mst_raw {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (heven : Even seq.length) (i : ℕ) :
    I.mstTourCost seq ≤ walkCost I.cost (tourOfPairs seq) - (1 / 2 : ℝ) * I.tourAlphaRaw seq i := by
  by_cases hout : i = 0 ∨ tourParamCount seq < i
  · rw [I.tourAlphaRaw_eq_zero_of_outside seq hout]
    have h0 := I.mstTourCost_le_walkCost_sub_even_edge hcan (Nat.zero_le _)
    have hnn := I.cost_nonneg (tourVert seq 0) (tourVert seq 1)
    linarith
  · push Not at hout
    obtain ⟨m, hm⟩ := heven
    have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
    by_cases hlt : i < tourParamCount seq
    · have h1 := I.mstTourCost_le_walkCost_sub_even_edge hcan (q := i - 1) (by omega)
      have h2 := I.mstTourCost_le_walkCost_sub_even_edge hcan (q := seq.length + 1 - i) (by omega)
      rw [I.tourAlphaRaw_pair (by omega) hout.2 (Or.inr hlt),
        show 2 * i - 2 = 2 * (i - 1) by omega,
        show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
        show 2 * seq.length + 2 - 2 * i = 2 * (seq.length + 1 - i) by omega,
        show 2 * seq.length + 3 - 2 * i = 2 * (seq.length + 1 - i) + 1 by omega]
      linarith
    · have hi_eq : i = tourParamCount seq := by omega
      rw [hi_eq, I.tourAlphaRaw_even_last ⟨m, hm⟩]
      have h1 := I.mstTourCost_le_walkCost_sub_even_edge hcan (q := m) (by omega)
      rw [show 2 * tourParamCount seq - 2 = 2 * m by omega,
        show 2 * tourParamCount seq - 1 = 2 * m + 1 by omega]
      have hnn := I.cost_nonneg (tourVert seq (2 * m)) (tourVert seq (2 * m + 1))
      linarith

/-- **Claim 3**: normalized form for even `|E*_T|` and `c(T) > 0`. -/
theorem claim3_even_mst {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (heven : Even seq.length) (hcpos : 0 < walkCost I.cost (tourOfPairs seq)) (i : ℕ) :
    I.mstTourCost seq ≤ (1 - (1 / 2 : ℝ) * I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) := by
  have hraw := I.claim3_even_mst_raw hcan heven i
  have hne : walkCost I.cost (tourOfPairs seq) ≠ 0 := ne_of_gt hcpos
  rw [tourAlpha, ite_eq_right hne]
  have hmul : (1 - (1 / 2 : ℝ) * (I.tourAlphaRaw seq i / walkCost I.cost (tourOfPairs seq))) *
      walkCost I.cost (tourOfPairs seq) =
      walkCost I.cost (tourOfPairs seq) - (1 / 2 : ℝ) * I.tourAlphaRaw seq i := by
    field_simp
  rw [hmul]; exact hraw

/-- Shared algebraic finisher for Claims 2 and 4 (`eq9` and `eeq9`): converts the bound
`2 δ(E*_T) ≤ (l + 2) c(T) - ∑_{j=1}^t 2j (ã_j + b̃_j)` into the final `k`-bound. -/
private theorem delta_raw_finish {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hlen : seq.length ≤ I.capacity)
    (hbound : 2 * I.delta (tourEdgeSet seq) ≤
      ((seq.length : ℝ) + 2) * walkCost I.cost (tourOfPairs seq) -
        2 * (∑ j ∈ Finset.Icc 1 (tourParamCount seq),
          (j : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j))) :
    I.delta (tourEdgeSet seq) ≤
      ((I.capacity : ℝ) / 2) * walkCost I.cost (tourOfPairs seq) +
        (∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i) -
        ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlphaRaw seq i := by
  have htot := I.sum_tourAlphaRaw_add_tourBetaRaw hcan
  have hαβ : (∑ j ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq j) +
      (∑ j ∈ Finset.Icc 1 (tourParamCount seq), I.tourBetaRaw seq j) =
      walkCost I.cost (tourOfPairs seq) := by
    rw [← Finset.sum_add_distrib]; exact htot
  have hsplit : ∑ j ∈ Finset.Icc 1 (tourParamCount seq),
      (j : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) =
      (∑ j ∈ Finset.Icc 1 (tourParamCount seq), (j : ℝ) * I.tourAlphaRaw seq j) +
        ∑ j ∈ Finset.Icc 1 (tourParamCount seq), (j : ℝ) * I.tourBetaRaw seq j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hβ_ge : ∑ j ∈ Finset.Icc 1 (tourParamCount seq), I.tourBetaRaw seq j ≤
      ∑ j ∈ Finset.Icc 1 (tourParamCount seq), (j : ℝ) * I.tourBetaRaw seq j := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    nlinarith [I.tourBetaRaw_nonneg seq j]
  have hl_le_k : (seq.length : ℝ) ≤ (I.capacity : ℝ) := by exact_mod_cast hlen
  have hcT_nn : 0 ≤ walkCost I.cost (tourOfPairs seq) := walkCost_nonneg I.cost_nonneg _
  nlinarith

/-- Shared step `eq5` + `eq8` for the `t - 1` outer symmetric customer-edge pairs. -/
private theorem paired_outer_sum_le (seq : List (V × V)) :
    ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1),
      (I.cost none (tourVert seq (2 * i - 1)) + I.cost none (tourVert seq (2 * i)) +
        I.cost none (tourVert seq (2 * seq.length + 1 - 2 * i)) +
        I.cost none (tourVert seq (2 * seq.length + 2 - 2 * i))) ≤
    2 * (∑ j ∈ Finset.Icc 1 (tourParamCount seq),
      ((tourParamCount seq : ℝ) - (j : ℝ)) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j)) -
      ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1), I.tourBetaRaw seq i := by
  have ht1 : 1 ≤ tourParamCount seq := by dsimp only [tourParamCount]; omega
  have h1 :
      ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1),
        (I.cost none (tourVert seq (2 * i - 1)) + I.cost none (tourVert seq (2 * i)) +
          I.cost none (tourVert seq (2 * seq.length + 1 - 2 * i)) +
          I.cost none (tourVert seq (2 * seq.length + 2 - 2 * i))) ≤
      ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1),
        (2 * (∑ j ∈ Finset.Icc 1 i, (I.tourAlphaRaw seq j + I.tourBetaRaw seq j)) -
          I.tourBetaRaw seq i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hlt : i < tourParamCount seq := by omega
    have htri1 := I.cost_triangle none (tourVert seq (2 * i - 1)) (tourVert seq (2 * i))
    have htri2 := I.cost_triangle none (tourVert seq (2 * seq.length + 2 - 2 * i))
      (tourVert seq (2 * seq.length + 1 - 2 * i))
    have hsym := I.cost_symm (tourVert seq (2 * seq.length + 2 - 2 * i))
      (tourVert seq (2 * seq.length + 1 - 2 * i))
    have hβ := I.tourBetaRaw_lt hi.1 hlt
    have h7 := I.paired_depot_dist_le hi.1 hlt.le (Or.inr hlt)
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_double _ _ ht1] at h1
  exact h1

/-- **Claim 2 (`\label{claim2}`, raw form)**: for odd `|E*_T| ≤ k`. -/
theorem claim2_odd_delta_raw {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hlen : seq.length ≤ I.capacity) (hodd : Odd seq.length) :
    I.delta (tourEdgeSet seq) ≤
      ((I.capacity : ℝ) / 2) * walkCost I.cost (tourOfPairs seq) +
        (∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i) -
        ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlphaRaw seq i := by
  obtain ⟨m, hm⟩ := hodd
  have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
  have h2δ := I.two_mul_delta_tourEdgeSet_eq_sum hcan
  let dEdge : ℕ → ℝ := fun j =>
    I.cost none (tourVert seq (2 * j + 1)) + I.cost none (tourVert seq (2 * j + 2))
  have hpair_sum :
      ∑ j ∈ Finset.range seq.length, dEdge j =
        dEdge m + ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1),
          (I.cost none (tourVert seq (2 * i - 1)) + I.cost none (tourVert seq (2 * i)) +
            I.cost none (tourVert seq (2 * seq.length + 1 - 2 * i)) +
            I.cost none (tourVert seq (2 * seq.length + 2 - 2 * i))) := by
    have hr1 : ∑ j ∈ Finset.range seq.length, dEdge j =
        (∑ j ∈ Finset.range m, dEdge j) + dEdge m + ∑ j ∈ Finset.range m, dEdge (2 * m - j) := by
      rw [show seq.length = m + 1 + m by omega, Finset.sum_range_add, Finset.sum_range_succ,
        sum_range_rev m (2 * m) (by omega) dEdge]
      congr 1; refine Finset.sum_congr rfl fun j _ => by congr 1; omega
    have hpair : ∑ j ∈ Finset.range m, (dEdge j + dEdge (2 * m - j)) =
        ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1),
          (I.cost none (tourVert seq (2 * i - 1)) + I.cost none (tourVert seq (2 * i)) +
            I.cost none (tourVert seq (2 * seq.length + 1 - 2 * i)) +
            I.cost none (tourVert seq (2 * seq.length + 2 - 2 * i))) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj; dsimp only [dEdge]
        rw [show 2 * seq.length + 1 - 2 * (j + 1) = 2 * (2 * m - j) + 1 by omega,
          show 2 * seq.length + 2 - 2 * (j + 1) = 2 * (2 * m - j) + 2 by omega,
          show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
          show 2 * (j + 1) = 2 * j + 2 by omega]
        ring
    rw [Finset.sum_add_distrib] at hpair; linarith
  have hmid : dEdge m ≤
      (∑ j ∈ Finset.Icc 1 (tourParamCount seq),
        (I.tourAlphaRaw seq j + I.tourBetaRaw seq j)) - I.tourBetaRaw seq (tourParamCount seq) := by
    have h7 := I.paired_depot_dist_le (seq := seq) (i := tourParamCount seq)
      (by omega) le_rfl (Or.inl ⟨m, hm⟩)
    rw [show 2 * tourParamCount seq - 1 = 2 * m + 1 by omega,
      show 2 * seq.length + 2 - 2 * tourParamCount seq = 2 * m + 2 by omega] at h7
    exact h7
  have houter := I.paired_outer_sum_le seq
  have htot := I.sum_tourAlphaRaw_add_tourBetaRaw hcan
  have hcust := I.sum_tourBetaRaw_eq_customersCost hcan
  have hsplit_β : ∑ j ∈ Finset.Icc 1 (tourParamCount seq), I.tourBetaRaw seq j =
      I.tourBetaRaw seq (tourParamCount seq) +
        ∑ j ∈ Finset.Icc 1 (tourParamCount seq - 1), I.tourBetaRaw seq j := by
    have hs : Finset.Icc 1 (tourParamCount seq) =
        insert (tourParamCount seq) (Finset.Icc 1 (tourParamCount seq - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp; omega)]
  have hexpand :
      ∑ j ∈ Finset.Icc 1 (tourParamCount seq),
        ((tourParamCount seq : ℝ) - (j : ℝ)) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) =
      (tourParamCount seq : ℝ) * walkCost I.cost (tourOfPairs seq) -
        ∑ j ∈ Finset.Icc 1 (tourParamCount seq),
          (j : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) := by
    have h1 : ∀ j ∈ Finset.Icc 1 (tourParamCount seq),
        ((tourParamCount seq : ℝ) - (j : ℝ)) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) =
          (tourParamCount seq : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) -
            (j : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, htot]
  have h2t : 2 * (tourParamCount seq : ℝ) = (seq.length : ℝ) + 1 := by
    have : 2 * tourParamCount seq = seq.length + 1 := by omega
    exact_mod_cast this
  have hmul : 2 * ((tourParamCount seq : ℝ) * walkCost I.cost (tourOfPairs seq)) =
      ((seq.length : ℝ) + 1) * walkCost I.cost (tourOfPairs seq) := by
    rw [← mul_assoc, h2t]
  change 2 * I.delta (tourEdgeSet seq) =
    I.customersCost (tourEdgeSet seq) + ∑ j ∈ Finset.range seq.length, dEdge j at h2δ
  refine I.delta_raw_finish hcan hlen ?_
  linarith

/-- **Claim 2**: normalized form for odd `|E*_T| ≤ k` and `c(T) > 0`. -/
theorem claim2_odd_delta {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hlen : seq.length ≤ I.capacity) (hodd : Odd seq.length)
    (hcpos : 0 < walkCost I.cost (tourOfPairs seq)) :
    I.delta (tourEdgeSet seq) ≤
      ((I.capacity : ℝ) / 2 +
        (∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlpha seq i) -
        ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) := by
  have hraw := I.claim2_odd_delta_raw hcan hlen hodd
  have hne : walkCost I.cost (tourOfPairs seq) ≠ 0 := ne_of_gt hcpos
  have hα_sum : (∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) =
      ∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tourAlpha, ite_eq_right hne, div_mul_cancel₀ _ hne]
  have hαi_sum : (∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) =
      ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlphaRaw seq i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tourAlpha, ite_eq_right hne]; field_simp
  linarith

/-- **Claim 4 (`\label{claim4}`, raw form)**: for even `|E*_T| ≤ k`. -/
theorem claim4_even_delta_raw {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hlen : seq.length ≤ I.capacity) (heven : Even seq.length) :
    I.delta (tourEdgeSet seq) ≤
      ((I.capacity : ℝ) / 2) * walkCost I.cost (tourOfPairs seq) +
        (∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i) -
        ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlphaRaw seq i := by
  obtain ⟨m, hm⟩ := heven
  have ht : tourParamCount seq = m + 1 := by dsimp only [tourParamCount]; omega
  have h2δ := I.two_mul_delta_tourEdgeSet_eq_sum hcan
  let dEdge : ℕ → ℝ := fun j =>
    I.cost none (tourVert seq (2 * j + 1)) + I.cost none (tourVert seq (2 * j + 2))
  have hpair_sum :
      ∑ j ∈ Finset.range seq.length, dEdge j =
        ∑ i ∈ Finset.Icc 1 (tourParamCount seq - 1),
          (I.cost none (tourVert seq (2 * i - 1)) + I.cost none (tourVert seq (2 * i)) +
            I.cost none (tourVert seq (2 * seq.length + 1 - 2 * i)) +
            I.cost none (tourVert seq (2 * seq.length + 2 - 2 * i))) := by
    cases m with
    | zero =>
      have hl0 : seq.length = 0 := by omega
      have ht0 : tourParamCount seq - 1 = 0 := by omega
      simp [hl0, ht0]
    | succ m' =>
      have hr1 : ∑ j ∈ Finset.range seq.length, dEdge j =
          (∑ j ∈ Finset.range (m' + 1), dEdge j) +
            ∑ j ∈ Finset.range (m' + 1), dEdge (2 * (m' + 1) - 1 - j) := by
        rw [show seq.length = (m' + 1) + (m' + 1) by omega, Finset.sum_range_add,
          sum_range_rev (m' + 1) (2 * (m' + 1) - 1) (by omega) dEdge]
        congr 1; refine Finset.sum_congr rfl fun j _ => by congr 1; omega
      rw [hr1, ← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj; dsimp only [dEdge]
        rw [show 2 * seq.length + 1 - 2 * (j + 1) = 2 * (2 * (m' + 1) - 1 - j) + 1 by omega,
          show 2 * seq.length + 2 - 2 * (j + 1) = 2 * (2 * (m' + 1) - 1 - j) + 2 by omega,
          show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
          show 2 * (j + 1) = 2 * j + 2 by omega]
        ring
  have houter := I.paired_outer_sum_le seq
  have htot := I.sum_tourAlphaRaw_add_tourBetaRaw hcan
  have hcust := I.sum_tourBetaRaw_eq_customersCost hcan
  have hsplit_β : ∑ j ∈ Finset.Icc 1 (tourParamCount seq), I.tourBetaRaw seq j =
      ∑ j ∈ Finset.Icc 1 (tourParamCount seq - 1), I.tourBetaRaw seq j := by
    have hs : Finset.Icc 1 (tourParamCount seq) =
        insert (tourParamCount seq) (Finset.Icc 1 (tourParamCount seq - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp; omega), I.tourBetaRaw_even_last ⟨m, hm⟩, zero_add]
  have hexpand :
      ∑ j ∈ Finset.Icc 1 (tourParamCount seq),
        ((tourParamCount seq : ℝ) - (j : ℝ)) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) =
      (tourParamCount seq : ℝ) * walkCost I.cost (tourOfPairs seq) -
        ∑ j ∈ Finset.Icc 1 (tourParamCount seq),
          (j : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) := by
    have h1 : ∀ j ∈ Finset.Icc 1 (tourParamCount seq),
        ((tourParamCount seq : ℝ) - (j : ℝ)) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) =
          (tourParamCount seq : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) -
            (j : ℝ) * (I.tourAlphaRaw seq j + I.tourBetaRaw seq j) := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, htot]
  have h2t : 2 * (tourParamCount seq : ℝ) = (seq.length : ℝ) + 2 := by
    have : 2 * tourParamCount seq = seq.length + 2 := by omega
    exact_mod_cast this
  have hmul : 2 * ((tourParamCount seq : ℝ) * walkCost I.cost (tourOfPairs seq)) =
      ((seq.length : ℝ) + 2) * walkCost I.cost (tourOfPairs seq) := by
    rw [← mul_assoc, h2t]
  change 2 * I.delta (tourEdgeSet seq) =
    I.customersCost (tourEdgeSet seq) + ∑ j ∈ Finset.range seq.length, dEdge j at h2δ
  refine I.delta_raw_finish hcan hlen ?_
  linarith

/-- **Claim 4**: normalized form for even `|E*_T| ≤ k` and `c(T) > 0`. -/
theorem claim4_even_delta {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hlen : seq.length ≤ I.capacity) (heven : Even seq.length)
    (hcpos : 0 < walkCost I.cost (tourOfPairs seq)) :
    I.delta (tourEdgeSet seq) ≤
      ((I.capacity : ℝ) / 2 +
        (∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlpha seq i) -
        ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) := by
  have hraw := I.claim4_even_delta_raw hcan hlen heven
  have hne : walkCost I.cost (tourOfPairs seq) ≠ 0 := ne_of_gt hcpos
  have hα_sum : (∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) =
      ∑ i ∈ Finset.Icc 1 (tourParamCount seq), I.tourAlphaRaw seq i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tourAlpha, ite_eq_right hne, div_mul_cancel₀ _ hne]
  have hαi_sum : (∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlpha seq i) *
      walkCost I.cost (tourOfPairs seq) =
      ∑ i ∈ Finset.Icc 1 (tourParamCount seq), (i : ℝ) * I.tourAlphaRaw seq i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tourAlpha, ite_eq_right hne]; field_simp
  linarith

/-! ### Lemma 6 -/

/-- **Lemma 6**: for any canonical tour `seq` of length at most `k`, there
exist a finite-support nonnegative parameter sequence `α : ℕ → ℝ` (supported on `1 ≤ i ≤ t` with
`t = tourParamCount seq ≥ 1`) and `α_tot = ∑_{i=1}^t α_i ≤ 1` satisfying properties (1)–(4) of
Lemma 6 in `arXiv:2508.05471`:
1. `δ(E*_T) ≤ (k / 2 + α_tot - ∑_{i=1}^t i α_i) c(T)`,
2. `MST_T ≤ (1 - (1 / 2) α_i) c(T)` for all `i : ℕ` (equivalently
   `MST_T ≤ (1 - max_{1 ≤ i ≤ t} (1 / 2) α_i) c(T)`),
3. `c(E*_T) = (1 - α_tot) c(T)`,
4. `∑_{i=1}^t α_i = α_tot ≤ 1`, `α_i = 0` for `i = 0` or `i > t`, and `0 ≤ α_i ≤ α_tot`. -/
theorem exists_tour_params {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hlen : seq.length ≤ I.capacity) :
    let t := tourParamCount seq
    let α := I.tourAlpha seq
    let α_tot := ∑ i ∈ Finset.Icc 1 t, α i
    (∀ i, i = 0 ∨ t < i → α i = 0) ∧
    (∀ i, 0 ≤ α i ∧ α i ≤ α_tot) ∧
    α_tot ≤ 1 ∧
    I.customersCost (tourEdgeSet seq) = (1 - α_tot) * walkCost I.cost (tourOfPairs seq) ∧
    (∀ i, I.mstTourCost seq ≤ (1 - (1 / 2 : ℝ) * α i) * walkCost I.cost (tourOfPairs seq)) ∧
    I.delta (tourEdgeSet seq) ≤
      ((I.capacity : ℝ) / 2 + α_tot - ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i) *
        walkCost I.cost (tourOfPairs seq) := by
  set t := tourParamCount seq
  set α := I.tourAlpha seq
  set α_tot := ∑ i ∈ Finset.Icc 1 t, α i
  set cT := walkCost I.cost (tourOfPairs seq)
  have hsupp : ∀ i, i = 0 ∨ t < i → α i = 0 := fun _ hi => I.tourAlpha_eq_zero_of_outside seq hi
  have hbounds : ∀ i, 0 ≤ α i ∧ α i ≤ α_tot := by
    intro i
    refine ⟨I.tourAlpha_nonneg seq i, ?_⟩
    by_cases hout : i = 0 ∨ t < i
    · rw [hsupp i hout]
      exact Finset.sum_nonneg fun j _ => I.tourAlpha_nonneg seq j
    · push Not at hout
      exact Finset.single_le_sum (fun j _ => I.tourAlpha_nonneg seq j)
        (Finset.mem_Icc.mpr ⟨by omega, hout.2⟩)
  have hcT_nn : 0 ≤ cT := walkCost_nonneg I.cost_nonneg _
  by_cases hc0 : cT = 0
  · have hα_zero : ∀ i, α i = 0 := fun i => by simp [α, tourAlpha, cT, hc0]
    have hα_tot0 : α_tot = 0 := Finset.sum_eq_zero fun i _ => hα_zero i
    have hcust0 : I.customersCost (tourEdgeSet seq) = 0 := by
      have htot := I.sum_tourAlphaRaw_add_tourBetaRaw hcan
      rw [Finset.sum_add_distrib, I.sum_tourBetaRaw_eq_customersCost hcan] at htot
      have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 t, I.tourAlphaRaw seq i :=
        Finset.sum_nonneg fun i _ => I.tourAlphaRaw_nonneg seq i
      have h2 : 0 ≤ I.customersCost (tourEdgeSet seq) := by
        rw [I.customersCost_eq_sum]
        exact Finset.sum_nonneg fun e _ => I.edgeCost_nonneg e
      linarith
    have hmst0 : I.mstTourCost seq ≤ 0 := by
      have h0 := I.mstTourCost_le_walkCost_sub_even_edge hcan (Nat.zero_le _)
      have hnn := I.cost_nonneg (tourVert seq 0) (tourVert seq 1)
      linarith
    have hδ0 : I.delta (tourEdgeSet seq) ≤ 0 := by
      have hraw : I.delta (tourEdgeSet seq) ≤
          ((I.capacity : ℝ) / 2) * cT +
            (∑ i ∈ Finset.Icc 1 t, I.tourAlphaRaw seq i) -
            ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * I.tourAlphaRaw seq i := by
        by_cases ho : Odd seq.length
        · exact I.claim2_odd_delta_raw hcan hlen ho
        · exact I.claim4_even_delta_raw hcan hlen (Nat.not_odd_iff_even.mp ho)
      have hα_ge : ∑ i ∈ Finset.Icc 1 t, I.tourAlphaRaw seq i ≤
          ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * I.tourAlphaRaw seq i := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        nlinarith [I.tourAlphaRaw_nonneg seq j]
      rw [hc0, mul_zero] at hraw
      linarith
    refine ⟨hsupp, hbounds, by linarith, by rw [hcust0, hc0, mul_zero],
      fun i => by rw [hc0, mul_zero]; exact hmst0, by rw [hc0, mul_zero]; exact hδ0⟩
  · have hcpos : 0 < cT := lt_of_le_of_ne hcT_nn (Ne.symm hc0)
    have hα_tot_eq : α_tot * cT = ∑ i ∈ Finset.Icc 1 t, I.tourAlphaRaw seq i := by
      dsimp only [α_tot]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [α, tourAlpha]
      rw [ite_eq_right hc0, div_mul_cancel₀ _ hc0]
    have htot := I.sum_tourAlphaRaw_add_tourBetaRaw hcan
    rw [Finset.sum_add_distrib, I.sum_tourBetaRaw_eq_customersCost hcan] at htot
    have hcust_nn : 0 ≤ I.customersCost (tourEdgeSet seq) := by
      rw [I.customersCost_eq_sum]
      exact Finset.sum_nonneg fun e _ => I.edgeCost_nonneg e
    have hα_le1 : α_tot ≤ 1 := by nlinarith
    have hcust_eq : I.customersCost (tourEdgeSet seq) = (1 - α_tot) * cT := by linarith
    refine ⟨hsupp, hbounds, hα_le1, hcust_eq, ?_, ?_⟩
    · intro i
      by_cases ho : Odd seq.length
      · exact I.claim1_odd_mst hcan ho hcpos i
      · exact I.claim3_even_mst hcan (Nat.not_odd_iff_even.mp ho) hcpos i
    · by_cases ho : Odd seq.length
      · exact I.claim2_odd_delta hcan hlen ho hcpos
      · exact I.claim4_even_delta hcan hlen (Nat.not_odd_iff_even.mp ho) hcpos

/-- Explicit `Finset.sup'` (maximum) form of Property (2) in **Lemma 6**:
`MST_T ≤ (1 - max_{1 ≤ i ≤ t} (1 / 2) α_i) c(T)`. -/
theorem mstTourCost_le_one_sub_max_half_tourAlpha {seq : List (V × V)}
    (hcan : I.IsCanonicalTour seq) (hlen : seq.length ≤ I.capacity) :
    let t := tourParamCount seq
    let hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by
      dsimp only [t, tourParamCount]; omega⟩⟩
    I.mstTourCost seq ≤
      (1 - (Finset.Icc 1 t).sup' hne fun i => (1 / 2 : ℝ) * I.tourAlpha seq i) *
        walkCost I.cost (tourOfPairs seq) := by
  intro t hne
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_mem_eq_sup' hne (fun i => (1 / 2 : ℝ) * I.tourAlpha seq i)
  rw [hi₀_max]
  exact (I.exists_tour_params hcan hlen).2.2.2.2.1 i₀

end CARPInstance

end Papers.arxiv_2508_05471
