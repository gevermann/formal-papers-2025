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

public import CslibFrontier.Algorithms.Lean.Euler.Handshake
public import CslibFrontier.Algorithms.Lean.TSP.PerfectMatching
public import Papers.arxiv_2508_05471.Shortcutting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Real-Valued Minimum-Cost Perfect Matching and Metric T-Join Lemma

This module extends the matching and shortcutting primitives of
`CslibFrontier.Algorithms.Lean.TSP.PerfectMatching` and `CslibFrontier.Algorithms.Lean.Euler`
to real-valued metric costs `c : α → α → ℝ`, and proves the metric `T`-join matching lemma used in
Section 6 (Lemma 8) of Jingyang Zhao and Mingyu Xiao,
*An Improved Approximation Algorithm for the Capacitated Arc Routing Problem* (`arXiv:2508.05471`).

## Main definitions

* `Papers.arxiv_2508_05471.matchingCost`: total cost of a list of edges under `c : α → α → ℝ`.
* `Papers.arxiv_2508_05471.IsMinPerfectMatchingOn`: optimality predicate for a perfect matching
  on a vertex list `O`.
* `Papers.arxiv_2508_05471.minPerfectMatchingReal`: concrete minimum-cost perfect matching over
  finite even-length vertex lists.

## Main results

* `minPerfectMatchingReal_spec`: `minPerfectMatchingReal` returns a minimum-cost perfect matching
  on any even-length list `O`.
* `two_mul_matchingCost_le_walkCost`: real-valued Christofides matching bound — a minimum-cost
  perfect matching on `O` costs at most half of any closed walk visiting every vertex of `O`.
* `exists_matching_le_tjoin_cost`: **Metric `T`-join matching lemma** — for any multigraph `Q`
  with odd-degree vertex set `O`, there exists a perfect matching on `O` of cost at most `c(Q)`.
-/

public section

namespace Papers.arxiv_2508_05471

open Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.VertexCover

/-! ### Real-valued matching cost and optimality -/

/-- Total cost of an edge list under a real-valued cost function `c : α → α → ℝ`. -/
def matchingCost {α : Type*} (c : α → α → ℝ) (M : List (α × α)) : ℝ :=
  (M.map fun e => c e.1 e.2).sum

/-- Explicit sum characterization of `matchingCost`. -/
theorem matchingCost_eq_sum {α : Type*} (c : α → α → ℝ) (M : List (α × α)) :
    matchingCost c M = (M.map fun e => c e.1 e.2).sum := by
  rfl

@[simp]
theorem matchingCost_nil {α : Type*} (c : α → α → ℝ) : matchingCost c [] = 0 := by
  simp [matchingCost]

@[simp]
theorem matchingCost_cons {α : Type*} (c : α → α → ℝ) (e : α × α) (M : List (α × α)) :
    matchingCost c (e :: M) = c e.1 e.2 + matchingCost c M := by
  simp [matchingCost]

/-- `matchingCost` is additive over list concatenation. -/
theorem matchingCost_append {α : Type*} (c : α → α → ℝ) (M₁ M₂ : List (α × α)) :
    matchingCost c (M₁ ++ M₂) = matchingCost c M₁ + matchingCost c M₂ := by
  simp [matchingCost]

/-- Nonnegativity of `matchingCost`. -/
theorem matchingCost_nonneg {α : Type*} {c : α → α → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (M : List (α × α)) : 0 ≤ matchingCost c M := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hc e.1 e.2

/-- Permuting edges with identical undirected endpoints preserves `matchingCost` for symmetric
costs. -/
theorem matchingCost_eq_of_perm_undirected {α : Type*} {c : α → α → ℝ}
    (hsymm : ∀ x y, c x y = c y x) {M₁ M₂ : List (α × α)}
    (h : (M₁.map undirected).Perm (M₂.map undirected)) :
    matchingCost c M₁ = matchingCost c M₂ := by
  let f : Sym2 α → ℝ := Sym2.lift ⟨c, hsymm⟩
  have hmap : ∀ M : List (α × α), (M.map fun e => c e.1 e.2) = (M.map undirected).map f := by
    intro M
    rw [List.map_map]
    rfl
  rw [matchingCost, matchingCost, hmap M₁, hmap M₂]
  exact (h.map f).sum_eq

/-- A minimum-cost perfect matching `M` on a vertex list `O` under cost `c`. -/
structure IsMinPerfectMatchingOn {α : Type*} (c : α → α → ℝ) (O : List α)
    (M : List (α × α)) : Prop where
  /-- The endpoints of `M` form a permutation of `O`. -/
  endpoints_perm : (endpoints M).Perm O
  /-- `M` has minimum cost among all perfect matchings on `O`. -/
  is_min : ∀ M' : List (α × α), (endpoints M').Perm O → matchingCost c M ≤ matchingCost c M'

/-- Pick a minimum-`f` element from a nonempty list over `ℝ`. -/
private noncomputable def listArgMinReal {β : Type*} (f : β → ℝ) : List β → Option β
  | [] => none
  | [x] => some x
  | x :: y :: rest =>
    match listArgMinReal f (y :: rest) with
    | none => some x
    | some best =>
      if Classical.propDecidable (f x ≤ f best) |>.decide then some x else some best

private theorem listArgMinReal_mem {β : Type*} (f : β → ℝ) {l : List β} (hl : l ≠ []) :
    ∃ x, listArgMinReal f l = some x ∧ x ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, rfl, List.mem_cons_self⟩
    | cons b rest' =>
      obtain ⟨best, hbest, hmem⟩ := ih (List.cons_ne_nil b rest')
      simp only [listArgMinReal, hbest]
      split_ifs
      · exact ⟨a, rfl, List.mem_cons_self⟩
      · exact ⟨best, rfl, List.mem_cons_of_mem _ hmem⟩

private theorem listArgMinReal_le {β : Type*} (f : β → ℝ) {l : List β} {best x : β}
    (hbest : listArgMinReal f l = some best) (hx : x ∈ l) : f best ≤ f x := by
  induction l generalizing best with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [listArgMinReal, Option.some.injEq] at hbest
      rw [List.mem_singleton.mp hx, hbest]
    | cons b rest' =>
      obtain ⟨m, hm, _⟩ := listArgMinReal_mem f (List.cons_ne_nil b rest')
      simp only [listArgMinReal, hm] at hbest
      split_ifs at hbest with hc
      · have hle : f a ≤ f m := of_decide_eq_true hc
        have hba : a = best := Option.some.inj hbest
        subst hba
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact le_rfl
        · exact hle.trans (ih hm hrest)
      · have hgt : ¬ f a ≤ f m := of_decide_eq_false (Bool.eq_false_iff.mpr hc)
        have hbm : m = best := Option.some.inj hbest
        subst hbm
        rcases List.mem_cons.mp hx with rfl | hrest
        · linarith
        · exact ih hm hrest

/-- Minimum-cost perfect matching on an even-length list `O` under real-valued costs `c`
(mirroring `Cslib.Algorithms.Lean.TSP.minPerfectMatching` on `ℝ`). -/
noncomputable def minPerfectMatchingReal {α : Type*} [DecidableEq α] (c : α → α → ℝ) :
    (fuel : ℕ) → List α → List (α × α)
  | 0, _ => []
  | _, [] => []
  | k + 1, a :: L =>
    (listArgMinReal (matchingCost c)
      (L.map fun b => (a, b) :: minPerfectMatchingReal c k (L.erase b))).getD []

/-- With fuel `k` (`O.length ≤ 2 * k`), `minPerfectMatchingReal` returns a perfect matching on any
even-length list `O`. -/
theorem endpoints_minPerfectMatchingReal_perm {α : Type*} [DecidableEq α] (c : α → α → ℝ) :
    ∀ {k : ℕ} {O : List α}, O.length ≤ 2 * k → Even O.length →
      (endpoints (minPerfectMatchingReal c k O)).Perm O
  | 0, O, hk, _ => by
    rw [List.eq_nil_of_length_eq_zero (by omega : O.length = 0)]
    rfl
  | _ + 1, [], _, _ => List.Perm.refl _
  | k + 1, a :: L, hk, heven => by
    have hL : L ≠ [] := by
      intro hnil
      rw [hnil] at heven
      simp at heven
    have hmap_ne : (L.map fun b => (a, b) :: minPerfectMatchingReal c k (L.erase b)) ≠ [] := by
      simpa using hL
    obtain ⟨M₀, hM₀, hM₀_mem⟩ := listArgMinReal_mem (matchingCost c) hmap_ne
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hM₀_mem
    have hdef : minPerfectMatchingReal c (k + 1) (a :: L) =
        (a, b) :: minPerfectMatchingReal c k (L.erase b) := by
      simp [minPerfectMatchingReal, hM₀]
    rw [hdef, endpoints]
    have hlen := List.length_erase_add_one hb
    obtain ⟨j, hj⟩ := heven
    have hrec := endpoints_minPerfectMatchingReal_perm c
      (k := k) (O := L.erase b)
      (by simp only [List.length_cons] at hk; omega)
      ⟨j - 1, by simp only [List.length_cons] at hj; omega⟩
    exact ((hrec.cons b).trans (List.perm_cons_erase hb).symm).cons a

private theorem exists_perm_cons_cons_real {α : Type*} {c : α → α → ℝ}
    (hsymm : ∀ x y, c x y = c y x) {M : List (α × α)} {a : α} (ha : a ∈ endpoints M) :
    ∃ b N, (endpoints M).Perm (a :: b :: endpoints N) ∧
      matchingCost c M = c a b + matchingCost c N := by
  obtain ⟨e, he, hae⟩ := mem_endpoints.mp ha
  obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem he
  have hperm : (endpoints (M₁ ++ e :: M₂)).Perm (e.1 :: e.2 :: endpoints (M₁ ++ M₂)) := by
    rw [endpoints_append, endpoints_append, endpoints]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  have hw : matchingCost c (M₁ ++ e :: M₂) = c e.1 e.2 + matchingCost c (M₁ ++ M₂) := by
    rw [matchingCost_append, matchingCost_cons, matchingCost_append]
    ring
  rcases hae with rfl | rfl
  · exact ⟨e.2, M₁ ++ M₂, hperm, hw⟩
  · exact ⟨e.1, M₁ ++ M₂, hperm.trans (List.Perm.swap _ _ _), by rw [hw, hsymm]⟩

/-- Optimality of `minPerfectMatchingReal`: for symmetric `c` and `O.length ≤ 2 * k`, it has cost
at most any perfect matching on `O`. -/
theorem matchingCost_minPerfectMatchingReal_le {α : Type*} [DecidableEq α] {c : α → α → ℝ}
    (hsymm : ∀ x y, c x y = c y x) :
    ∀ {k : ℕ} {O : List α}, O.length ≤ 2 * k →
      ∀ {M : List (α × α)}, (endpoints M).Perm O →
        matchingCost c (minPerfectMatchingReal c k O) ≤ matchingCost c M
  | 0, O, hk, M, hM => by
    have hO : O = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hO
    have hM0 : M = [] := by
      cases M with
      | nil => rfl
      | cons e _ =>
        have : e.1 ∈ ([] : List α) := hM.subset List.mem_cons_self
        cases this
    subst hM0
    simp [minPerfectMatchingReal]
  | _ + 1, [], _, M, hM => by
    have hM0 : M = [] := by
      cases M with
      | nil => rfl
      | cons e _ =>
        have : e.1 ∈ ([] : List α) := hM.subset List.mem_cons_self
        cases this
    subst hM0
    simp [minPerfectMatchingReal]
  | k + 1, a :: L, hk, M, hM => by
    obtain ⟨b, N, hperm, hw⟩ :=
      exists_perm_cons_cons_real hsymm (hM.symm.subset List.mem_cons_self)
    have hbN : (b :: endpoints N).Perm L := (hperm.symm.trans hM).cons_inv
    have hb : b ∈ L := hbN.subset List.mem_cons_self
    have hlen := List.length_erase_add_one hb
    have hih := matchingCost_minPerfectMatchingReal_le hsymm (k := k) (O := L.erase b)
      (by simp only [List.length_cons] at hk; omega)
      ((hbN.trans (List.perm_cons_erase hb)).cons_inv)
    have hmap_ne : (L.map fun x => (a, x) :: minPerfectMatchingReal c k (L.erase x)) ≠ [] := by
      intro hnil
      have := List.mem_map_of_mem
        (f := fun x => (a, x) :: minPerfectMatchingReal c k (L.erase x)) hb
      rw [hnil] at this
      cases this
    obtain ⟨M₀, hM₀, _⟩ := listArgMinReal_mem (matchingCost c) hmap_ne
    have hdef : minPerfectMatchingReal c (k + 1) (a :: L) = M₀ := by
      simp [minPerfectMatchingReal, hM₀]
    have hle := listArgMinReal_le (matchingCost c) hM₀
      (List.mem_map_of_mem (f := fun x => (a, x) :: minPerfectMatchingReal c k (L.erase x)) hb)
    rw [hdef, hw]
    simp only [matchingCost_cons] at hle
    linarith

/-- Full specification of `minPerfectMatchingReal`: returns a minimum-cost perfect matching on
any even-length list `O`. -/
theorem minPerfectMatchingReal_spec {α : Type*} [DecidableEq α] {c : α → α → ℝ}
    (hsymm : ∀ x y, c x y = c y x) {O : List α} (heven : Even O.length) :
    IsMinPerfectMatchingOn c O (minPerfectMatchingReal c O.length O) :=
  ⟨endpoints_minPerfectMatchingReal_perm c (by omega) heven,
   fun _ hM' => matchingCost_minPerfectMatchingReal_le hsymm (by omega) hM'⟩

/-! ### Real-valued Christofides matching bound -/

private def pairUpReal {α : Type*} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairUpReal l
  | _ => []

private theorem endpoints_pairUpReal {α : Type*} :
    ∀ {l : List α}, Even l.length → endpoints (pairUpReal l) = l
  | [], _ => rfl
  | [_], h => absurd h (by simp)
  | a :: b :: l, ⟨k, hk⟩ => by
    have hl : Even l.length := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUpReal, endpoints, endpoints_pairUpReal hl]

private theorem matchingCost_pairUp_add_pairUp {α : Type*} (c : α → α → ℝ) :
    ∀ (x z : α) (L : List α), Odd L.length →
      matchingCost c (pairUpReal (x :: L)) + matchingCost c (pairUpReal (L ++ [z])) =
        walkCost c (x :: L ++ [z])
  | _, _, [], h => absurd h (by simp)
  | x, z, [b], _ => by
    simp [pairUpReal, walkCost_cons_cons, walkCost_singleton]
  | x, z, b :: d :: L, ⟨k, hk⟩ => by
    have ih := matchingCost_pairUp_add_pairUp c d z L
      ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUpReal, List.cons_append, matchingCost_cons, walkCost_cons_cons] at ih ⊢
    linarith

/-- Real-valued cyclic shortcutting: if `r = a :: L` is a sublist of a closed walk `q ++ [u]`
where `q` starts at `u`, then `walkCost c (a :: L ++ [a]) ≤ walkCost c (q ++ [u])`. -/
private theorem walkCost_closed_sublist_le {α : Type*} {c : α → α → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) (htri : ∀ x y z, c x z ≤ c x y + c y z)
    {q : List α} {u a : α} {L : List α} (hq : q.head? = some u)
    (hsub : (a :: L).Sublist q) :
    walkCost c (a :: L ++ [a]) ≤ walkCost c (q ++ [u]) := by
  obtain ⟨r₁, r₂, rfl, ha, hL⟩ := List.cons_sublist_iff.mp hsub
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
  have hq_eq : P ++ a :: Q ++ r₂ ++ [u] = P ++ a :: (Q ++ r₂ ++ [u]) := by
    simp [List.append_assoc]
  have h1 : walkCost c (P ++ a :: (Q ++ r₂ ++ [u])) =
      walkCost c (P ++ [a]) + walkCost c (a :: (Q ++ r₂ ++ [u])) :=
    walkCost_append_cons c P a (Q ++ r₂ ++ [u])
  cases P with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hq
    subst hq
    have hL' : L.Sublist (Q ++ r₂) := hL.trans (List.sublist_append_right Q r₂)
    have hsub' : (a :: (L ++ [a])).Sublist (a :: ((Q ++ r₂) ++ [a])) :=
      List.Sublist.cons_cons a (hL'.append (List.Sublist.refl [a]))
    have hrew1 : [] ++ a :: Q ++ r₂ ++ [a] = a :: ((Q ++ r₂) ++ [a]) := by
      simp [List.append_assoc]
    have hrew2 : a :: L ++ [a] = a :: (L ++ [a]) := rfl
    rw [hrew1, hrew2]
    exact walkCost_le_of_sublist hnonneg htri hsub'
  | cons p Ps =>
    have hpu : p = u := by
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hq
      exact hq
    subst hpu
    have hcost_eq : walkCost c (a :: (Q ++ r₂ ++ p :: (Ps ++ [a]))) =
        walkCost c ((p :: Ps) ++ a :: Q ++ r₂ ++ [p]) := by
      have hA : walkCost c (a :: (Q ++ r₂ ++ p :: (Ps ++ [a]))) =
          walkCost c ((a :: (Q ++ r₂)) ++ p :: (Ps ++ [a])) := by
        simp [List.append_assoc]
      rw [hA, walkCost_append_cons, hq_eq, h1]
      have hleft : (a :: (Q ++ r₂)) ++ [p] = a :: (Q ++ r₂ ++ [p]) := by
        simp [List.append_assoc]
      have hright : p :: (Ps ++ [a]) = (p :: Ps) ++ [a] := rfl
      rw [hleft, hright]
      ring
    rw [← hcost_eq]
    have hL' : L.Sublist (Q ++ r₂) := hL.trans (List.sublist_append_right Q r₂)
    have hsub1 : (L ++ [a]).Sublist ((Q ++ r₂) ++ p :: (Ps ++ [a])) := by
      have htail : [a].Sublist (p :: (Ps ++ [a])) :=
        List.singleton_sublist.mpr (by simp)
      exact hL'.append htail
    have hsub2 : (a :: (L ++ [a])).Sublist (a :: ((Q ++ r₂) ++ p :: (Ps ++ [a]))) :=
      List.Sublist.cons_cons a hsub1
    have hrew1 : a :: (Q ++ r₂ ++ p :: (Ps ++ [a])) = a :: ((Q ++ r₂) ++ p :: (Ps ++ [a])) := by
      simp [List.append_assoc]
    have hrew2 : a :: L ++ [a] = a :: (L ++ [a]) := rfl
    rw [hrew1, hrew2]
    exact walkCost_le_of_sublist hnonneg htri hsub2

/-- **Real-valued Christofides matching bound**: under nonnegative edge costs satisfying the
triangle inequality, twice the cost of a minimum-cost perfect matching on a duplicate-free vertex
list `O` is at most the cost of any closed walk `q ++ [u]` (with `q.Nodup` and `q.head? = some u`)
visiting every vertex of `O`. -/
theorem two_mul_matchingCost_le_walkCost {α : Type*} {c : α → α → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) (htri : ∀ x y z, c x z ≤ c x y + c y z)
    {O : List α} (hO : O.Nodup) {M : List (α × α)} (hM : IsMinPerfectMatchingOn c O M)
    {q : List α} {u : α} (hq_head : q.head? = some u) (hq_nodup : q.Nodup)
    (hOq : ∀ x ∈ O, x ∈ q) :
    2 * matchingCost c M ≤ walkCost c (q ++ [u]) := by
  classical
  have hrq : (q.filter (· ∈ O)).Sublist q := List.filter_sublist
  have hrO : (q.filter (· ∈ O)).Perm O :=
    (List.perm_ext_iff_of_nodup (hrq.nodup hq_nodup) hO).mpr fun x => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hOq x h, h⟩⟩
  have hlen : Even (q.filter (· ∈ O)).length := by
    rw [hrO.length_eq, ← hM.endpoints_perm.length_eq, length_endpoints]
    exact even_two_mul _
  cases hr : q.filter (· ∈ O) with
  | nil =>
    rw [hr] at hrO
    have hM0 := hM.is_min [] hrO
    simp only [matchingCost_nil] at hM0
    linarith [walkCost_nonneg hnonneg (q ++ [u])]
  | cons a L =>
    rw [hr] at hrq hrO hlen
    have hodd : Odd L.length := by
      rw [List.length_cons] at hlen
      exact Nat.odd_iff.mpr (by obtain ⟨k, hk⟩ := hlen; omega)
    have h1 := hM.is_min (pairUpReal (a :: L)) (by rw [endpoints_pairUpReal hlen]; exact hrO)
    have h2 := hM.is_min (pairUpReal (L ++ [a])) (by
      rw [endpoints_pairUpReal (by simpa [Nat.even_add_one] using hodd)]
      exact (List.perm_append_singleton a L).trans hrO)
    have hsplit := matchingCost_pairUp_add_pairUp c a a L hodd
    have hshort := walkCost_closed_sublist_le hnonneg htri hq_head hrq
    linarith

/-! ### Metric T-join matching lemma (used in Section 6, Lemma 8) -/

private theorem mem_endpoints_iff_degree_pos {α : Type*} [DecidableEq α] (Q : List (α × α))
    (x : α) : x ∈ endpoints Q ↔ 0 < degree Q x := by
  rw [degree_eq_count_endpoints, List.count_pos_iff]

/-- Every connected component of `Q` contains an even number of odd-degree vertices; hence any
odd-degree vertex `u` is connected in `Q` to some distinct odd-degree vertex `w ≠ u`. -/
private theorem exists_other_odd_reachable {α : Type*} [DecidableEq α]
    (Q : List (α × α)) {U : List α} (hU : U.Nodup)
    (hQ : ∀ e ∈ Q, e.1 ∈ U ∧ e.2 ∈ U) {u : α} (huU : u ∈ U) (hu : Odd (degree Q u)) :
    ∃ w ∈ U, w ≠ u ∧ Odd (degree Q w) ∧ Relation.EqvGen (fun a b => (a, b) ∈ Q) u w := by
  classical
  let rel : α → α → Prop := Relation.EqvGen (fun a b => (a, b) ∈ Q)
  let C : List α := U.filter fun x => decide (rel u x)
  let QC : List (α × α) := Q.filter fun e => decide (e.1 ∈ C)
  have hC_nodup : C.Nodup := hU.filter _
  have hmemC : ∀ x, x ∈ C ↔ x ∈ U ∧ rel u x := by
    intro x; simp [C]
  have hQC_sub : ∀ e ∈ QC, e.1 ∈ C ∧ e.2 ∈ C := by
    intro e he
    have he' := List.mem_filter.mp he
    have he1 : e.1 ∈ C := of_decide_eq_true he'.2
    refine ⟨he1, (hmemC e.2).mpr ⟨(hQ e he'.1).2, ?_⟩⟩
    exact Relation.EqvGen.trans u e.1 e.2 ((hmemC e.1).mp he1).2 (Relation.EqvGen.rel _ _ he'.1)
  have hdeg_eq : ∀ x ∈ C, degree QC x = degree Q x := by
    intro x hx
    have hcomp : ∀ e ∈ Q, x = e.1 ∨ x = e.2 → e.1 ∈ C := by
      intro e he hxe
      refine (hmemC e.1).mpr ⟨(hQ e he).1, ?_⟩
      rcases hxe with h1 | h2
      · rw [← h1]; exact ((hmemC x).mp hx).2
      · exact Relation.EqvGen.trans u e.2 e.1 (h2 ▸ ((hmemC x).mp hx).2)
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ he))
    -- Show `degree (Q.filter p) x = degree Q x` since every edge touching `x` satisfies `p`.
    have hfilt : ∀ L : List (α × α), (∀ e ∈ L, x = e.1 ∨ x = e.2 → e.1 ∈ C) →
        degree (L.filter fun e => decide (e.1 ∈ C)) x = degree L x := by
      intro L hL
      induction L with
      | nil => simp [degree_nil]
      | cons e rest ih =>
        have hih := ih (fun f hf => hL f (List.mem_cons_of_mem _ hf))
        rw [List.filter_cons, degree_cons]
        by_cases heC : e.1 ∈ C
        · simp only [decide_eq_true heC, ↓reduceIte, degree_cons, hih]
        · simp only [decide_eq_false heC, Bool.false_eq_true, ↓reduceIte, hih]
          have hne1 : x ≠ e.1 := fun h => heC (hL e List.mem_cons_self (Or.inl h))
          have hne2 : x ≠ e.2 := fun h => heC (hL e List.mem_cons_self (Or.inr h))
          simp [ends, hne1, hne2]
    exact hfilt Q hcomp
  have heven := even_length_filter_odd_degree hC_nodup hQC_sub
  let oddsC := C.filter fun x => Odd (degree QC x)
  have huC : u ∈ C := (hmemC u).mpr ⟨huU, Relation.EqvGen.refl u⟩
  have hu_in : u ∈ oddsC := by
    simp only [oddsC, List.mem_filter, decide_eq_true_eq]
    exact ⟨huC, by rw [hdeg_eq u huC]; exact hu⟩
  have hlen_ge2 : 2 ≤ oddsC.length := by
    have hpos : 0 < oddsC.length := List.length_pos_of_mem hu_in
    obtain ⟨m, hm⟩ := heven
    have hm' : oddsC.length = m + m := hm
    omega
  have hodds_nodup : oddsC.Nodup := hC_nodup.filter _
  obtain ⟨w, hw_in, hwu⟩ : ∃ w ∈ oddsC, w ≠ u := by
    cases hodds : oddsC with
    | nil => simp [hodds] at hlen_ge2
    | cons a bs =>
      cases bs with
      | nil => simp [hodds] at hlen_ge2
      | cons b cs =>
        rw [hodds, List.nodup_cons] at hodds_nodup
        by_cases hau : a = u
        · refine ⟨b, by simp, fun hbu => hodds_nodup.1 ?_⟩
          rw [hau, ← hbu]
          exact List.mem_cons_self
        · exact ⟨a, by simp, hau⟩
  have hw' := List.mem_filter.mp hw_in
  have hwC : w ∈ C := hw'.1
  have hwOdd : Odd (degree Q w) := by
    rw [← hdeg_eq w hwC]
    exact of_decide_eq_true hw'.2
  exact ⟨w, ((hmemC w).mp hwC).1, hwu, hwOdd, ((hmemC w).mp hwC).2⟩

/-- From `Relation.EqvGen (fun a b => (a, b) ∈ Q) u w`, extract a duplicate-free vertex path
from `u` to `w` whose consecutive undirected edges all appear in `Q`. -/
private theorem exists_nodup_path_of_eqvGen {α : Type*}
    (Q : List (α × α)) {u w : α} (h : Relation.EqvGen (fun a b => (a, b) ∈ Q) u w) :
    ∃ p : List α, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some w ∧
      ∀ e ∈ p.consecutivePairs, undirected e ∈ Q.map undirected := by
  classical
  -- First build any walk `p` (possibly with repeated vertices) by induction on `h`.
  have hex : ∃ p : List α, p.head? = some u ∧ p.getLast? = some w ∧
      ∀ e ∈ p.consecutivePairs, undirected e ∈ Q.map undirected := by
    induction h with
    | rel a b hab =>
      exact ⟨[a, b], rfl, rfl, fun e he => by
        simp only [List.consecutivePairs_cons_cons, List.consecutivePairs_singleton,
          List.mem_singleton] at he
        rw [he]
        exact List.mem_map_of_mem hab⟩
    | refl a =>
      exact ⟨[a], rfl, rfl, fun e he => by simp at he⟩
    | symm a b _ ih =>
      obtain ⟨p, hp1, hp2, hp3⟩ := ih
      refine ⟨p.reverse, by simpa [List.head?_reverse] using hp2,
        by simpa [List.getLast?_reverse] using hp1, fun e he => ?_⟩
      have hrev : ∀ l : List α, ∀ e ∈ l.reverse.consecutivePairs,
          (e.2, e.1) ∈ l.consecutivePairs := by
        intro l
        induction l with
        | nil => intro e he; simp at he
        | cons x xs ih' =>
          intro e he
          cases xs with
          | nil => simp at he
          | cons y ys =>
            rw [List.reverse_cons, List.consecutivePairs_append
              (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil y ys))
              (List.cons_ne_nil x [])] at he
            simp only [List.head_cons, List.consecutivePairs_singleton, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at he
            rw [List.consecutivePairs_cons_cons, List.mem_cons]
            rcases he with h1 | h2
            · exact Or.inr (ih' e h1)
            · rw [List.getLast_reverse, List.head_cons] at h2
              rw [h2]
              exact Or.inl rfl
      have hmem := hp3 (e.2, e.1) (hrev p e he)
      have hswap : undirected e = undirected (e.2, e.1) := by
        simp [undirected, Sym2.eq_swap]
      rwa [hswap]
    | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨p₁, h1a, h1b, h1e⟩ := ih₁
      obtain ⟨p₂, h2b, h2c, h2e⟩ := ih₂
      cases p₂ with
      | nil => simp at h2b
      | cons x xs =>
        have hxb : x = b := by simpa using h2b
        subst hxb
        have hp₁_ne : p₁ ≠ [] := by intro h; simp [h] at h1a
        refine ⟨p₁ ++ xs, ?_, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ hp₁_ne]; exact h1a
        · cases xs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at h2c
            subst h2c
            simpa using h1b
          | cons y ys =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys)]
            simpa [List.getLast?_cons_cons] using h2c
        · intro e he
          cases xs with
          | nil =>
            rw [List.append_nil] at he
            exact h1e e he
          | cons y ys =>
            rw [List.consecutivePairs_append hp₁_ne (List.cons_ne_nil y ys), List.mem_append,
              List.mem_cons] at he
            rcases he with hL | hmid | hR
            · exact h1e e hL
            · have hlast : p₁.getLast hp₁_ne = x := Option.some.inj (by
                rw [← List.getLast?_eq_some_getLast hp₁_ne, h1b])
              rw [hmid, hlast, List.head_cons]
              exact h2e (x, y) (by simp)
            · exact h2e e (by simp [hR])
  -- Shortcut any walk of minimum length to obtain a `Nodup` path!
  have hmin : ∀ n : ℕ, ∀ p : List α, p.length ≤ n →
      p.head? = some u → p.getLast? = some w →
      (∀ e ∈ p.consecutivePairs, undirected e ∈ Q.map undirected) →
      ∃ q : List α, q.Nodup ∧ q.head? = some u ∧ q.getLast? = some w ∧
        ∀ e ∈ q.consecutivePairs, undirected e ∈ Q.map undirected := by
    intro n
    induction n with
    | zero =>
      intro p hp h1 _ _
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hp)] at h1
      simp at h1
    | succ n ih =>
      intro p hp h1 h2 h3
      by_cases hnod : p.Nodup
      · exact ⟨p, hnod, h1, h2, h3⟩
      · -- Find a repeated vertex `x`: `p = A ++ x :: B ++ x :: C`, drop `x :: B`!
        have hdup : ∃ A B C x, p = A ++ x :: B ++ x :: C := by
          clear ih hp h1 h2 h3
          induction p with
          | nil => exact absurd List.nodup_nil hnod
          | cons a rest ih' =>
            rw [List.nodup_cons] at hnod
            by_cases ha : a ∈ rest
            · obtain ⟨B, C, rfl⟩ := List.append_of_mem ha
              exact ⟨[], B, C, a, by simp⟩
            · have hnr : ¬ rest.Nodup := fun hr => hnod ⟨ha, hr⟩
              obtain ⟨A, B, C, x, rfl⟩ := ih' hnr
              exact ⟨a :: A, B, C, x, by simp [List.append_assoc]⟩
        obtain ⟨A, B, C, x, rfl⟩ := hdup
        let p' := A ++ x :: C
        have hlen' : p'.length ≤ n := by
          simp only [p', List.length_append, List.length_cons] at hp ⊢
          omega
        have h1' : p'.head? = some u := by
          cases A with
          | nil => simpa [p'] using h1
          | cons a As => simpa [p'] using h1
        have h2' : p'.getLast? = some w := by
          have hl1 : (A ++ x :: B ++ x :: C).getLast? = (x :: C).getLast? := by
            have h1' : A ++ x :: B ++ x :: C = (A ++ x :: B) ++ (x :: C) := by
              simp [List.append_assoc]
            rw [h1', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          have hl2 : (A ++ x :: C).getLast? = (x :: C).getLast? :=
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
          change (A ++ x :: C).getLast? = some w
          rw [hl2, ← hl1]
          exact h2
        have h3' : ∀ e ∈ p'.consecutivePairs, undirected e ∈ Q.map undirected := by
          intro e he
          have hsub : ∀ X Y Z : List α,
              (X ++ x :: Z).consecutivePairs ⊆ (X ++ x :: Y ++ x :: Z).consecutivePairs := by
            intro X Y Z f hf
            rw [consecutivePairs_append_cons] at hf
            have hsplit1 : X ++ x :: Y ++ x :: Z = X ++ x :: (Y ++ x :: Z) := by
              simp [List.append_assoc]
            rw [hsplit1, consecutivePairs_append_cons]
            rcases List.mem_append.mp hf with hL | hR
            · exact List.mem_append_left _ hL
            · apply List.mem_append_right
              have hsplit2 : x :: (Y ++ x :: Z) = (x :: Y) ++ x :: Z := rfl
              rw [hsplit2, consecutivePairs_append_cons]
              exact List.mem_append_right _ hR
          exact h3 e (hsub A B C he)
        exact ih p' hlen' h1' h2' h3'
  obtain ⟨p, h1, h2, h3⟩ := hex
  exact hmin p.length p le_rfl h1 h2 h3

/-- In a duplicate-free vertex path `p`, its consecutive undirected edges are pairwise distinct. -/
private theorem nodup_map_undirected_consecutivePairs {α : Type*} :
    ∀ {p : List α}, p.Nodup → (p.consecutivePairs.map undirected).Nodup := by
  intro p hp
  induction p with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [List.nodup_cons] at hp
      rw [List.consecutivePairs_cons_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hp.2⟩
      obtain ⟨e, he, hEq⟩ := List.mem_map.mp hmem
      have hmem_e := mem_of_mem_consecutivePairs he
      have ha_in : a ∈ undirected e := by
        rw [hEq, undirected_mk]
        exact Sym2.mem_mk_left a b
      rw [undirected] at ha_in
      rcases Sym2.mem_iff.mp ha_in with rfl | rfl
      · exact hp.1 hmem_e.1
      · exact hp.1 hmem_e.2

/-- Degree parity of a duplicate-free path `p` from `u` to `w` (`u ≠ w`): `degree` is `1` at `u`
and `w`, `2` at internal vertices, and `0` outside `p` (odd iff `x = u ∨ x = w`). -/
private theorem odd_degree_consecutivePairs_iff {α : Type*} [DecidableEq α] :
    ∀ {p : List α} {u w : α}, p.Nodup → p.head? = some u → p.getLast? = some w → u ≠ w →
      ∀ x : α, Odd (degree p.consecutivePairs x) ↔ x = u ∨ x = w := by
  intro p
  induction p with
  | nil => intro _ _ _ h1 _ _; simp at h1
  | cons a rest ih =>
    intro u w hnod h1 h2 hne x
    have hau : a = u := by simpa using h1
    subst hau
    rw [List.nodup_cons] at hnod
    cases rest with
    | nil =>
      have haw : a = w := by simpa using h2
      exact absurd haw hne
    | cons b bs =>
      rw [List.consecutivePairs_cons_cons, degree_cons]
      have hnotmem : a ∉ b :: bs := hnod.1
      have hdeg_tail_a : degree (b :: bs).consecutivePairs a = 0 := by
        by_contra hpos
        have hmem := (mem_endpoints_iff_degree_pos _ _).mpr (Nat.pos_of_ne_zero hpos)
        obtain ⟨e, he, hae⟩ := mem_endpoints.mp hmem
        have hme := mem_of_mem_consecutivePairs he
        rcases hae with rfl | rfl
        · exact hnotmem hme.1
        · exact hnotmem hme.2
      have hab : a ≠ b := fun h => hnotmem (h ▸ List.mem_cons_self)
      cases bs with
      | nil =>
        have hbw : b = w := by simpa using h2
        subst hbw
        simp only [List.consecutivePairs_singleton, degree_nil, add_zero, ends]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb, hab, Ne.symm hab]
      | cons c cs =>
        have hlast : (b :: c :: cs).getLast? = some w := by
          simpa [List.getLast?_cons_cons] using h2
        have hbw : b ≠ w := by
          intro h
          subst h
          have hw_in : b ∈ c :: cs := by
            have hl' : (c :: cs).getLast? = some b := by
              simpa [List.getLast?_cons_cons] using hlast
            exact List.mem_of_getLast? hl'
          exact (List.nodup_cons.mp hnod.2).1 hw_in
        have hrec := ih hnod.2 rfl hlast hbw x
        by_cases hxa : x = a
        · subst hxa
          rw [hdeg_tail_a, add_zero]
          simp [ends, hab]
        · by_cases hxb : x = b
          · rw [hxb]
            have h1b : ends b (a, b) = 1 := by simp [ends, Ne.symm hab]
            have hodd_b : Odd (degree (b :: c :: cs).consecutivePairs b) := by
              have hrec' := hrec
              rw [hxb] at hrec'
              exact hrec'.mpr (Or.inl rfl)
            rw [h1b]
            have heven_b : ¬ Odd (1 + degree (b :: c :: cs).consecutivePairs b) := by
              obtain ⟨k, hk⟩ := hodd_b
              rw [Nat.not_odd_iff_even]
              exact ⟨k + 1, by omega⟩
            exact ⟨fun ho => absurd ho heven_b, fun h => by
              rcases h with h1 | h2
              · exact absurd h1 (Ne.symm hab)
              · exact absurd h2 hbw⟩
          · have h0 : ends x (a, b) = 0 := by simp [ends, hxa, hxb]
            rw [h0, zero_add]
            simpa [hxa, hxb] using hrec

/-- Splitting a list of edges by a subpermutation of their undirected endpoints. -/
private theorem exists_perm_append_of_subperm_undirected {α : Type*} :
    ∀ {P Q : List (α × α)}, (P.map undirected).Subperm (Q.map undirected) →
      ∃ P' Q' : List (α × α), Q.Perm (P' ++ Q') ∧
        (P'.map undirected).Perm (P.map undirected) := by
  intro P
  induction P with
  | nil =>
    intro Q _
    exact ⟨[], Q, List.Perm.refl Q, List.Perm.refl []⟩
  | cons e rest ih =>
    intro Q hsub
    have he_mem : undirected e ∈ Q.map undirected := hsub.subset List.mem_cons_self
    obtain ⟨e', he'_mem, he'_eq⟩ := List.mem_map.mp he_mem
    obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem he'_mem
    have hpermQ : (Q₁ ++ e' :: Q₂).Perm (e' :: (Q₁ ++ Q₂)) := List.perm_middle
    have hsub' : (undirected e :: rest.map undirected).Subperm
        (undirected e' :: (Q₁ ++ Q₂).map undirected) := by
      have hm := hpermQ.map undirected
      rw [List.map_cons] at hm
      exact hsub.trans hm.subperm
    rw [he'_eq] at hsub'
    have hsub_rest : (rest.map undirected).Subperm ((Q₁ ++ Q₂).map undirected) :=
      (List.subperm_cons (undirected e)).mp hsub'
    obtain ⟨P', Q', hperm', hmap'⟩ := ih hsub_rest
    refine ⟨e' :: P', Q', hpermQ.trans (hperm'.cons e'), ?_⟩
    rw [List.map_cons, List.map_cons, he'_eq]
    exact hmap'.cons _

/-- Degree of a vertex depends only on the undirected edge multiset. -/
private theorem degree_eq_of_perm_undirected {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (α × α)} (h : (L₁.map undirected).Perm (L₂.map undirected)) (x : α) :
    degree L₁ x = degree L₂ x := by
  let f : Sym2 α → ℕ := Sym2.lift ⟨fun a b => (if x = a then 1 else 0) + (if x = b then 1 else 0),
    fun a b => Nat.add_comm _ _⟩
  have hdeg : ∀ L : List (α × α), degree L x = ((L.map undirected).map f).sum := by
    intro L
    induction L with
    | nil => simp [degree_nil]
    | cons e rest ih =>
      simp only [degree_cons, ih, List.map_cons, List.sum_cons, ends, undirected, f,
        Sym2.lift_mk]
  rw [hdeg L₁, hdeg L₂]
  exact (h.map f).sum_eq

/-- **Metric `T`-join matching lemma**: given any multigraph `Q` on a duplicate-free vertex list
`U` with symmetric nonnegative costs satisfying the triangle inequality, there exists a perfect
matching `M` on the odd-degree vertices `O = U.filter (Odd ∘ degree Q)` with cost at most `c(Q)`. -/
theorem exists_matching_le_tjoin_cost {α : Type*} [DecidableEq α] {c : α → α → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) (hself : ∀ x, c x x = 0) (hsymm : ∀ x y, c x y = c y x)
    (htri : ∀ x y z, c x z ≤ c x y + c y z)
    {U : List α} (hU : U.Nodup) :
    ∀ (n : ℕ) (Q : List (α × α)), Q.length ≤ n → (∀ e ∈ Q, e.1 ∈ U ∧ e.2 ∈ U) →
      ∃ M : List (α × α),
        (endpoints M).Perm (U.filter fun x => Odd (degree Q x)) ∧
        matchingCost c M ≤ matchingCost c Q := by
  intro n
  induction n with
  | zero =>
    intro Q hQ _
    have hnil : Q = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hQ)
    subst hnil
    refine ⟨[], ?_, le_rfl⟩
    simp [endpoints, degree_nil]
  | succ n ih =>
    intro Q hQlen hQU
    let O := U.filter fun x => Odd (degree Q x)
    cases hO : O with
    | nil =>
      exact ⟨[], by change (endpoints []).Perm O; rw [hO]; rfl, matchingCost_nonneg hnonneg Q⟩
    | cons u rest =>
      have hu_mem : u ∈ O := by rw [hO]; exact List.mem_cons_self
      have hu' := List.mem_filter.mp hu_mem
      have huU : u ∈ U := hu'.1
      have huOdd : Odd (degree Q u) := of_decide_eq_true hu'.2
      obtain ⟨w, hwU, hwu, hwOdd, hreach⟩ :=
        exists_other_odd_reachable Q hU hQU huU huOdd
      obtain ⟨p, hp_nodup, hp_head, hp_last, hp_edges⟩ :=
        exists_nodup_path_of_eqvGen Q hreach
      have hsub_u : (p.consecutivePairs.map undirected).Subperm (Q.map undirected) :=
        (List.subperm_of_subset (nodup_map_undirected_consecutivePairs hp_nodup)) fun e he => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
          exact hp_edges f hf
      obtain ⟨P', Q', hpermQ, hpermP⟩ := exists_perm_append_of_subperm_undirected hsub_u
      have hP'_ne : P' ≠ [] := by
        intro hnil
        rw [hnil, List.map_nil] at hpermP
        have hcp_nil : p.consecutivePairs = [] :=
          List.map_eq_nil_iff.mp hpermP.symm.eq_nil
        cases p with
        | nil => simp at hp_head
        | cons a bs =>
          cases bs with
          | nil =>
            have h1 : a = u := by simpa using hp_head
            have h2 : a = w := by simpa using hp_last
            exact hwu (h2.symm.trans h1)
          | cons b cs => simp at hcp_nil
      have hQ'_len : Q'.length ≤ n := by
        have hl : Q.length = P'.length + Q'.length := by
          rw [hpermQ.length_eq, List.length_append]
        have hPpos : 1 ≤ P'.length := List.length_pos_of_ne_nil hP'_ne
        omega
      have hQ'U : ∀ e ∈ Q', e.1 ∈ U ∧ e.2 ∈ U := fun e he =>
        hQU e (hpermQ.symm.subset (List.mem_append_right P' he))
      obtain ⟨M', hM'_perm, hM'_cost⟩ := ih Q' hQ'_len hQ'U
      -- Compare odd-degree sets of `Q'` and `Q`: `u` and `w` flipped from odd to even!
      have hdeg_split : ∀ x : α, degree Q x = degree p.consecutivePairs x + degree Q' x := by
        intro x
        have h1 : degree Q x = degree (P' ++ Q') x :=
          degree_eq_of_perm_undirected (hpermQ.map undirected) x
        rw [h1, degree_append, degree_eq_of_perm_undirected hpermP x]
      have hodd_Q' : ∀ x : α,
          Odd (degree Q' x) ↔ Odd (degree Q x) ∧ x ≠ u ∧ x ≠ w := by
        intro x
        have hdp := odd_degree_consecutivePairs_iff hp_nodup hp_head hp_last (Ne.symm hwu) x
        have hsum := hdeg_split x
        by_cases hxu : x = u
        · subst hxu
          have h1 : Odd (degree p.consecutivePairs x) := hdp.mpr (Or.inl rfl)
          have h2 : Even (degree Q' x) := by
            obtain ⟨a, ha⟩ := h1
            obtain ⟨b, hb⟩ := huOdd
            exact ⟨b - a, by omega⟩
          exact ⟨fun ho => absurd ho (Nat.not_odd_iff_even.mpr h2), fun h => absurd rfl h.2.1⟩
        · by_cases hxw : x = w
          · subst hxw
            have h1 : Odd (degree p.consecutivePairs x) := hdp.mpr (Or.inr rfl)
            have h2 : Even (degree Q' x) := by
              obtain ⟨a, ha⟩ := h1
              obtain ⟨b, hb⟩ := hwOdd
              exact ⟨b - a, by omega⟩
            exact ⟨fun ho => absurd ho (Nat.not_odd_iff_even.mpr h2), fun h => absurd rfl h.2.2⟩
          · have h1 : Even (degree p.consecutivePairs x) :=
              Nat.not_odd_iff_even.mp (fun ho => by
                rcases hdp.mp ho with rfl | rfl <;> contradiction)
            obtain ⟨a, ha⟩ := h1
            exact ⟨fun ⟨b, hb⟩ => ⟨⟨a + b, by omega⟩, hxu, hxw⟩,
              fun ⟨⟨b, hb⟩, _, _⟩ => ⟨b - a, by omega⟩⟩
      have hO_perm : (u :: w :: U.filter (fun x => Odd (degree Q' x))).Perm O := by
        have hnod_lhs : (u :: w :: U.filter (fun x => Odd (degree Q' x))).Nodup := by
          rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, hU.filter _⟩
          · simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq, not_or]
            refine ⟨Ne.symm hwu, fun h => ?_⟩
            exact ((hodd_Q' u).mp h.2).2.1 rfl
          · simp only [List.mem_filter, decide_eq_true_eq]
            intro h
            exact ((hodd_Q' w).mp h.2).2.2 rfl
        have hnod_rhs : O.Nodup := hU.filter _
        refine (List.perm_ext_iff_of_nodup hnod_lhs hnod_rhs).mpr fun x => ?_
        simp only [O, List.mem_cons, List.mem_filter, decide_eq_true_eq, hodd_Q']
        constructor
        · rintro (rfl | rfl | ⟨hxU, hxO, _, _⟩)
          · exact ⟨huU, huOdd⟩
          · exact ⟨hwU, hwOdd⟩
          · exact ⟨hxU, hxO⟩
        · rintro ⟨hxU, hxO⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · by_cases hxw : x = w
            · exact Or.inr (Or.inl hxw)
            · exact Or.inr (Or.inr ⟨hxU, hxO, hxu, hxw⟩)
      refine ⟨(u, w) :: M', ?_, ?_⟩
      · rw [endpoints]
        exact ((hM'_perm.cons w).cons u).trans hO_perm
      · have hcuw : c u w ≤ walkCost c p :=
          cost_le_walkCost_of_head_last hnonneg htri hself hp_head hp_last
        have hP'_cost : matchingCost c P' = walkCost c p := by
          rw [walkCost_eq_sum]
          exact matchingCost_eq_of_perm_undirected hsymm hpermP
        have hQ_cost : matchingCost c Q = matchingCost c P' + matchingCost c Q' := by
          rw [← matchingCost_append]
          exact matchingCost_eq_of_perm_undirected hsymm (hpermQ.map undirected)
        rw [matchingCost_cons, hQ_cost, hP'_cost]
        linarith

end Papers.arxiv_2508_05471
