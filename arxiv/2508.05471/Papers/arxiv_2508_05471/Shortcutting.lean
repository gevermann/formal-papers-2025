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

public import Papers.arxiv_2508_05471.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric Shortcutting, Canonical Solutions, and Lower Bounds (Lemma 2)

This module proves metric walk shortcutting, `E*`-preserving tour shortcutting, existence of
canonical optimal CARP solutions (Property (5)) and canonical optimal RPP tours, and Lemma 2 of
Jingyang Zhao and Mingyu Xiao,
*An Improved Approximation Algorithm for the Capacitated Arc Routing Problem* (`arXiv:2508.05471`).

## Main definitions

* `Papers.arxiv_2508_05471.extractPairs`: greedily extracts vertex-disjoint customer edge
  traversals from a walk as a sublist.
* `Papers.arxiv_2508_05471.shortcutTourPairs`: shortcuts any tour `w` to a canonical sequence of
  oriented customer pairs covering `E' ∩ E(w)`.

## Main results

* `walkCost_le_of_sublist`: under the triangle inequality and nonnegativity, shortcutting a walk
  does not increase its cost.
* `CARPInstance.exists_optimal_canonical_solution`: every CARP instance admits an optimal canonical
  cycle solution satisfying Property (5).
* `CARPInstance.exists_optimal_canonical_rpp`: every CARP instance admits an optimal canonical
  Hamiltonian RPP tour `H*`.
* `CARPInstance.two_div_capacity_mul_delta_le_opt` and `CARPInstance.optRPPCost_le_optCARPCost`:
  Lemma 2, showing `(2 / k) δ(E*) ≤ OPT` (for unit-demand CARP) and
  `c(H*) ≤ OPT`.
-/

public section

namespace Papers.arxiv_2508_05471

open Finset

/-! ### Metric walk shortcutting -/

private theorem walkCost_cons_le_of_sublist {α : Type*} {c : α → α → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) (htri : ∀ x y z, c x z ≤ c x y + c y z)
    {l₁ l₂ : List α} (h : l₁.Sublist l₂) (a : α) :
    walkCost c (a :: l₁) ≤ walkCost c (a :: l₂) := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons x h ih =>
    rename_i l₁ l₂
    cases l₂ with
    | nil =>
      rw [List.sublist_nil.mp h]
      simp only [walkCost_singleton, walkCost_cons_cons, add_zero]
      exact hnonneg a x
    | cons y ys =>
      have h1 := ih a
      simp only [walkCost_cons_cons] at h1 ⊢
      have h2 := htri a x y
      linarith
  | cons_cons x _ ih =>
    simp only [walkCost_cons_cons]
    linarith [ih x]

/-- Under nonnegative costs satisfying the triangle inequality, any sublist of a walk has cost at
most that of the original walk. -/
theorem walkCost_le_of_sublist {α : Type*} {c : α → α → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) (htri : ∀ x y z, c x z ≤ c x y + c y z)
    {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    walkCost c l₁ ≤ walkCost c l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons x h ih =>
    rename_i l₁ l₂
    cases l₂ with
    | nil =>
      rw [List.sublist_nil.mp h]
      simp [walkCost_nil, walkCost_singleton]
    | cons y ys =>
      simp only [walkCost_cons_cons]
      linarith [hnonneg x y]
  | cons_cons x h _ =>
    exact walkCost_cons_le_of_sublist hnonneg htri h x

/-- Cost of a walk from `a` to `b` is at least `c a b` under the triangle inequality. -/
theorem cost_le_walkCost_of_head_last {α : Type*} {c : α → α → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) (htri : ∀ x y z, c x z ≤ c x y + c y z)
    (hself : ∀ x, c x x = 0) {w : List α} {a b : α}
    (ha : w.head? = some a) (hb : w.getLast? = some b) :
    c a b ≤ walkCost c w := by
  cases w with
  | nil => simp at ha
  | cons x xs =>
    have hxa : x = a := by simpa using ha
    subst hxa
    cases xs with
    | nil =>
      have hxb : x = b := by simpa using hb
      subst hxb
      rw [hself, walkCost_singleton]
    | cons y ys =>
      have hsub : [x, b].Sublist (x :: y :: ys) := by
        have hmem : b ∈ y :: ys := by
          have hl : (y :: ys).getLast? = some b := by
            simpa [List.getLast?_cons_cons] using hb
          exact List.mem_of_getLast? hl
        exact List.Sublist.cons_cons x (List.singleton_sublist.mpr hmem)
      have hle := walkCost_le_of_sublist hnonneg htri hsub
      simpa [walkCost_cons_cons, walkCost_singleton] using hle

/-! ### `E*`-preserving tour shortcutting -/

/-- Greedily extract the first occurrence of each unseen customer edge in `E'` traversed as a
consecutive pair `(some u, some v)` along a walk `w`, consuming both vertices so the flattened
pairs form a sublist of `w`. -/
def extractPairs {V : Type*} [DecidableEq V] (E' : Finset (Sym2 V)) :
    Finset (Sym2 V) → List (Option V) → List (V × V)
  | _, [] => []
  | _, [_] => []
  | seen, some u :: some v :: rest =>
    if s(u, v) ∈ E' ∧ s(u, v) ∉ seen then
      (u, v) :: extractPairs E' (insert s(u, v) seen) rest
    else
      extractPairs E' seen (some v :: rest)
  | seen, none :: b :: rest =>
    extractPairs E' seen (b :: rest)
  | seen, some _ :: none :: rest =>
    extractPairs E' seen (none :: rest)

private theorem extractPairs_mem {V : Type*} [DecidableEq V] (E' : Finset (Sym2 V)) :
    ∀ (seen : Finset (Sym2 V)) (w : List (Option V)) {p : V × V},
      p ∈ extractPairs E' seen w → s(p.1, p.2) ∈ E' ∧ s(p.1, p.2) ∉ seen := by
  intro seen w
  fun_induction extractPairs E' seen w with
  | case1 | case2 => intro p hp; simp at hp
  | case3 seen u v rest h ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact h
    · have hr := ih hrest
      exact ⟨hr.1, fun hmem => hr.2 (Finset.mem_insert_of_mem hmem)⟩
  | case4 _ _ _ _ _ ih => exact ih
  | case5 _ _ _ ih => exact ih
  | case6 _ _ _ ih => exact ih

private theorem extractPairs_nodup {V : Type*} [DecidableEq V] (E' : Finset (Sym2 V))
    (seen : Finset (Sym2 V)) (w : List (Option V)) :
    ((extractPairs E' seen w).map fun p => s(p.1, p.2)).Nodup := by
  fun_induction extractPairs E' seen w with
  | case1 | case2 => simp
  | case3 seen u v rest h ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
    have hns := (extractPairs_mem E' (insert s(u, v) seen) rest hq).2
    exact hns (hqe ▸ Finset.mem_insert_self _ _)
  | case4 _ _ _ _ _ ih => exact ih
  | case5 _ _ _ ih => exact ih
  | case6 _ _ _ ih => exact ih

private theorem extractPairs_flatMap_sublist {V : Type*} [DecidableEq V] (E' : Finset (Sym2 V))
    (seen : Finset (Sym2 V)) (w : List (Option V)) :
    ((extractPairs E' seen w).flatMap fun p => [some p.1, some p.2]).Sublist w := by
  fun_induction extractPairs E' seen w with
  | case1 | case2 => simp
  | case3 seen u v rest h ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    exact List.Sublist.cons_cons (some u) (List.Sublist.cons_cons (some v) ih)
  | case4 _ u _ _ _ ih => exact List.Sublist.cons (some u) ih
  | case5 _ _ _ ih => exact List.Sublist.cons none ih
  | case6 _ u _ ih => exact List.Sublist.cons (some u) ih

private theorem mem_consecutivePairs_of_mem_extractPairs {V : Type*} [DecidableEq V]
    (E' : Finset (Sym2 V)) :
    ∀ (seen : Finset (Sym2 V)) (w : List (Option V)) {q : V × V},
      q ∈ extractPairs E' seen w → (some q.1, some q.2) ∈ w.consecutivePairs := by
  intro seen w
  fun_induction extractPairs E' seen w with
  | case1 | case2 => intro q hq; simp at hq
  | case3 seen u v rest h ih =>
    intro q hq
    rw [List.consecutivePairs_cons_cons, List.mem_cons]
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact Or.inl rfl
    · apply Or.inr
      cases rest with
      | nil => simp [extractPairs] at hrest
      | cons c cs =>
        rw [List.consecutivePairs_cons_cons, List.mem_cons]
        exact Or.inr (ih hrest)
  | case4 _ _ _ _ _ ih =>
    intro q hq
    rw [List.consecutivePairs_cons_cons, List.mem_cons]
    exact Or.inr (ih hq)
  | case5 _ _ _ ih =>
    intro q hq
    rw [List.consecutivePairs_cons_cons, List.mem_cons]
    exact Or.inr (ih hq)
  | case6 _ _ _ ih =>
    intro q hq
    rw [List.consecutivePairs_cons_cons, List.mem_cons]
    exact Or.inr (ih hq)

private theorem extractPairs_append_none {V : Type*} [DecidableEq V] (E' : Finset (Sym2 V))
    (seen : Finset (Sym2 V)) (l : List (Option V)) :
    extractPairs E' seen (l ++ [none]) = extractPairs E' seen l := by
  fun_induction extractPairs E' seen l with
  | case1 => simp [extractPairs]
  | case2 seen x => cases x <;> simp [extractPairs]
  | case3 seen u v rest h ih =>
    simp only [List.cons_append, extractPairs]
    rw [ite_eq_left h]
    exact congrArg ((u, v) :: ·) ih
  | case4 seen u v rest h ih =>
    simp only [List.cons_append, extractPairs]
    rw [ite_eq_right h]
    simpa [List.cons_append] using ih
  | case5 seen b rest ih =>
    simp only [List.cons_append, extractPairs]
    simpa [List.cons_append] using ih
  | case6 seen u rest ih =>
    simp only [List.cons_append, extractPairs]
    simpa [List.cons_append] using ih

/-- Given any walk `w`, extract a canonical sequence of oriented customer pairs covering all edges
of `E'` traversed by `w`. -/
def shortcutTourPairs {V : Type*} [DecidableEq V] (E' : Finset (Sym2 V))
    (w : List (Option V)) : List (V × V) :=
  extractPairs E' ∅ w

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

private theorem extractPairs_complete {E' : Finset (Sym2 V)} (hE' : E' ⊆ I.customers) :
    ∀ (seen : Finset (Sym2 V)) (w : List (Option V)) {e : Sym2 V},
      e ∈ E' → e ∉ seen →
      (∃ p ∈ w.consecutivePairs, s(p.1, p.2) = e.map some) →
      e ∈ (extractPairs E' seen w).map fun p => s(p.1, p.2) := by
  intro seen w
  fun_induction extractPairs E' seen w with
  | case1 | case2 => intro e _ _ ⟨p, hp, _⟩; simp at hp
  | case3 seen u v rest h ih =>
    intro e he hnot ⟨p, hp, hpe⟩
    rw [List.consecutivePairs_cons_cons, List.mem_cons] at hp
    rw [List.map_cons, List.mem_cons]
    by_cases heq : e = s(u, v)
    · exact Or.inl heq
    · apply Or.inr
      rcases hp with rfl | htail
      · induction e using Sym2.ind with
        | _ x y =>
          change s(some u, some v) = s(some x, some y) at hpe
          rw [Sym2.eq_iff] at hpe
          rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h1; cases h2; exact absurd rfl heq
          · cases h1; cases h2; exact absurd Sym2.eq_swap heq
      · cases rest with
        | nil => simp at htail
        | cons c cs =>
          rw [List.consecutivePairs_cons_cons, List.mem_cons] at htail
          rcases htail with rfl | hrest
          · induction e using Sym2.ind with
            | _ x y =>
              change s(some v, c) = s(some x, some y) at hpe
              rw [Sym2.eq_iff] at hpe
              have hv_e : v ∈ s(x, y) := by
                rcases hpe with ⟨h1, _⟩ | ⟨h1, _⟩
                · cases h1; exact Sym2.mem_mk_left _ _
                · cases h1; exact Sym2.mem_mk_right _ _
              exact False.elim (I.disjoint_of_ne_customers (hE' h.1) (hE' he) (Ne.symm heq)
                (Sym2.mem_mk_right _ _) hv_e)
          · exact ih he (by simp [Finset.mem_insert, heq, hnot]) ⟨p, hrest, hpe⟩
  | case4 seen u v rest h ih =>
    intro e he hnot ⟨p, hp, hpe⟩
    rw [List.consecutivePairs_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | htail
    · induction e using Sym2.ind with
      | _ x y =>
        change s(some u, some v) = s(some x, some y) at hpe
        rw [Sym2.eq_iff] at hpe
        have huv : s(u, v) = s(x, y) := by
          rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h1; cases h2; rfl
          · cases h1; cases h2; exact Sym2.eq_swap
        exact absurd ⟨huv.symm ▸ he, huv.symm ▸ hnot⟩ h
    · exact ih he hnot ⟨p, htail, hpe⟩
  | case5 seen b rest ih =>
    intro e he hnot ⟨p, hp, hpe⟩
    rw [List.consecutivePairs_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | htail
    · induction e using Sym2.ind with
      | _ x y =>
        change s(none, b) = s(some x, some y) at hpe
        rw [Sym2.eq_iff] at hpe
        rcases hpe with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · exact ih he hnot ⟨p, htail, hpe⟩
  | case6 seen u rest ih =>
    intro e he hnot ⟨p, hp, hpe⟩
    rw [List.consecutivePairs_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | htail
    · induction e using Sym2.ind with
      | _ x y =>
        change s(some u, none) = s(some x, some y) at hpe
        rw [Sym2.eq_iff] at hpe
        rcases hpe with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · exact ih he hnot ⟨p, htail, hpe⟩

/-- `shortcutTourPairs` produces a canonical tour sequence when `E' ⊆ I.customers`. -/
theorem shortcutTourPairs_isCanonicalTour {E' : Finset (Sym2 V)} (hE' : E' ⊆ I.customers)
    (w : List (Option V)) :
    I.IsCanonicalTour (shortcutTourPairs E' w) :=
  ⟨fun _ hp => hE' (extractPairs_mem E' ∅ w hp).1, extractPairs_nodup E' ∅ w⟩

/-- Customer edges of `tourOfPairs (shortcutTourPairs E' w)` equal `E' ∩ I.tourCustomers w`. -/
theorem tourCustomers_shortcutTourPairs {E' : Finset (Sym2 V)} (hE' : E' ⊆ I.customers)
    (w : List (Option V)) :
    I.tourCustomers (tourOfPairs (shortcutTourPairs E' w)) = E' ∩ I.tourCustomers w := by
  rw [I.tourCustomers_tourOfPairs (I.shortcutTourPairs_isCanonicalTour hE' w)]
  ext e
  simp only [mem_tourEdgeSet_iff, Finset.mem_inter, mem_tourCustomers_iff]
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have hpE : s(p.1, p.2) ∈ E' := (extractPairs_mem E' ∅ w hp).1
    exact ⟨hpE, hE' hpE, (some p.1, some p.2),
      mem_consecutivePairs_of_mem_extractPairs E' ∅ w hp, rfl⟩
  · rintro ⟨he, _, htr⟩
    exact I.extractPairs_complete hE' ∅ w he (Finset.notMem_empty e) htr

/-- Shortcutting a tour `w` via `shortcutTourPairs` does not increase walk cost. -/
theorem walkCost_shortcutTourPairs_le {E' : Finset (Sym2 V)} {w : List (Option V)}
    (hw : IsTour w) :
    walkCost I.cost (tourOfPairs (shortcutTourPairs E' w)) ≤ walkCost I.cost w := by
  cases w with
  | nil => exact absurd hw.head_eq (by simp)
  | cons a rest =>
    have ha : a = none := by simpa using hw.head_eq
    subst ha
    cases rest with
    | nil =>
      simp [shortcutTourPairs, extractPairs, tourOfPairs_nil, I.cost_self]
    | cons b bs =>
      have hlast : (b :: bs).getLast? = some none := by
        simpa [List.getLast?_cons_cons] using hw.last_eq
      obtain ⟨mid, hmid⟩ := List.getLast?_eq_some_iff.mp hlast
      have hw_eq : none :: b :: bs = none :: mid ++ [none] := by
        rw [hmid]; rfl
      have hpairs : shortcutTourPairs E' (none :: b :: bs) = extractPairs E' ∅ mid := by
        rw [shortcutTourPairs, hw_eq]
        cases hme : mid with
        | nil => simp [extractPairs]
        | cons x xs =>
          simp only [List.cons_append, extractPairs]
          rw [← List.cons_append, extractPairs_append_none]
      rw [hpairs, hw_eq]
      have hsub_mid := extractPairs_flatMap_sublist E' ∅ mid
      have hsub := tourOfPairs_sublist_of_flatMap_sublist hsub_mid
      exact walkCost_le_of_sublist I.cost_nonneg I.cost_triangle hsub

/-! ### Existence of canonical optimal RPP tours and CARP solutions -/

private theorem set_finite_lists_length_le {α : Type*} [Finite α] (n : ℕ) :
    { l : List α | l.length ≤ n }.Finite := by
  induction n with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton []) ?_
    intro l hl
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
  | succ n ih =>
    have hsub : { l : List α | l.length ≤ n + 1 } ⊆
        { l : List α | l.length ≤ n } ∪
          (fun p : α × List α => p.1 :: p.2) '' (Set.univ ×ˢ { l : List α | l.length ≤ n }) := by
      intro l hl
      cases l with
      | nil => exact Or.inl (Nat.zero_le n)
      | cons a l' =>
        refine Or.inr ⟨(a, l'), ⟨Set.mem_univ a, ?_⟩, rfl⟩
        simpa using hl
    exact (ih.union ((Set.finite_univ.prod ih).image _)).subset hsub

/-- Every RPP tour shortcuts to a canonical Hamiltonian RPP tour of no greater cost. -/
theorem exists_canonical_rpp_le {w : List (Option V)} (hw : I.IsRPPTour w) :
    ∃ seq : List (V × V), I.IsCanonicalRPPTour seq ∧
      walkCost I.cost (tourOfPairs seq) ≤ walkCost I.cost w := by
  refine ⟨shortcutTourPairs I.customers w, ?_, I.walkCost_shortcutTourPairs_le hw.isTour⟩
  have hcan := I.shortcutTourPairs_isCanonicalTour (Finset.Subset.refl _) w
  refine ⟨hcan, fun e he => ?_⟩
  have hmem : e ∈ I.tourCustomers (tourOfPairs (shortcutTourPairs I.customers w)) := by
    rw [I.tourCustomers_shortcutTourPairs (Finset.Subset.refl _)]
    exact Finset.mem_inter.mpr ⟨he, hw.covers e he⟩
  rw [I.tourCustomers_tourOfPairs hcan, mem_tourEdgeSet_iff] at hmem
  exact hmem

/-- Every CARP instance admits an optimal canonical Hamiltonian RPP tour `H*` attaining
`I.optRPPCost`. -/
theorem exists_optimal_canonical_rpp :
    ∃ seq : List (V × V), I.IsCanonicalRPPTour seq ∧
      walkCost I.cost (tourOfPairs seq) = I.optRPPCost := by
  classical
  let S : Set (List (V × V)) := { seq | I.IsCanonicalRPPTour seq }
  have hSfin : S.Finite := by
    refine (set_finite_lists_length_le (α := V × V) I.customers.card).subset ?_
    intro seq hseq
    exact le_of_eq hseq.length_eq
  have hSne : S.Nonempty := by
    let seq : List (V × V) := I.customers.toList.map fun e => (e.out.1, e.out.2)
    refine ⟨seq, ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
      rw [hout]
      exact Finset.mem_toList.mp he
    · have hmap : seq.map (fun p => s(p.1, p.2)) = I.customers.toList := by
        simp only [seq, List.map_map]
        conv_rhs => rw [← List.map_id I.customers.toList]
        exact List.map_congr_left fun e _ => Quot.out_eq e
      rw [hmap]
      exact Finset.nodup_toList I.customers
    · intro e he
      refine List.mem_map.mpr ⟨(e.out.1, e.out.2),
        List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩, Quot.out_eq e⟩
  obtain ⟨seq₀, hseq₀_mem, hmin⟩ :=
    hSfin.toFinset.exists_min_image (fun s => walkCost I.cost (tourOfPairs s))
      (by obtain ⟨x, hx⟩ := hSne; exact ⟨x, hSfin.mem_toFinset.mpr hx⟩)
  have hseq₀ : I.IsCanonicalRPPTour seq₀ := hSfin.mem_toFinset.mp hseq₀_mem
  refine ⟨seq₀, hseq₀, le_antisymm ?_ (I.optRPPCost_le hseq₀.isRPPTour)⟩
  refine I.le_optRPPCost hseq₀.isRPPTour fun w hw => ?_
  obtain ⟨seq', hseq', hle⟩ := I.exists_canonical_rpp_le hw
  exact (hmin seq' (hSfin.mem_toFinset.mpr hseq')).trans hle

/-- Every valid CARP solution shortcuts to a canonical solution (satisfying Property (5)) of no
greater cost. -/
theorem exists_canonical_solution_le {𝒯 : List (List (Option V))}
    (h𝒯 : I.IsValidCARPSolution 𝒯) :
    ∃ seqs : List (List (V × V)), I.IsCanonicalSolution seqs ∧
      I.solCost (seqs.map tourOfPairs) ≤ I.solCost 𝒯 := by
  let raw : List (List (V × V)) :=
    𝒯.map fun T => shortcutTourPairs (I.tourCustomers T) T
  let seqs : List (List (V × V)) := raw.filter (fun s => !s.isEmpty)
  have hcust_eq : ∀ T : List (Option V),
      I.tourCustomers (tourOfPairs (shortcutTourPairs (I.tourCustomers T) T)) =
        I.tourCustomers T := by
    intro T
    rw [I.tourCustomers_shortcutTourPairs (I.tourCustomers_subset T), Finset.inter_self]
  have hraw_can : ∀ s ∈ raw, I.IsCanonicalTour s := by
    intro s hs
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hs
    exact I.shortcutTourPairs_isCanonicalTour (I.tourCustomers_subset T) T
  refine ⟨seqs, ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro s hs
    have hs' := List.mem_filter.mp hs
    refine ⟨?_, hraw_can s hs'.1⟩
    intro hnil
    simp [hnil] at hs'
  · intro T hT
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hT
    exact isTour_tourOfPairs s
  · intro T hT
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
    rw [hcust_eq T₀]
    exact h𝒯.capacity_bound T₀ hT₀
  · intro e he
    obtain ⟨T₀, hT₀, heT₀⟩ := h𝒯.covers_all e he
    let s₀ := shortcutTourPairs (I.tourCustomers T₀) T₀
    have hs₀_ne : s₀ ≠ [] := by
      intro hnil
      have := hcust_eq T₀
      rw [show shortcutTourPairs (I.tourCustomers T₀) T₀ = [] from hnil] at this
      have hcan : I.IsCanonicalTour ([] : List (V × V)) := ⟨by simp, by simp⟩
      rw [I.tourCustomers_tourOfPairs hcan, tourEdgeSet_nil] at this
      exact Finset.notMem_empty e (this ▸ heT₀)
    have hs₀_mem : s₀ ∈ seqs := by
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨T₀, hT₀, rfl⟩, ?_⟩
      cases hs : s₀ with
      | nil => exact absurd hs hs₀_ne
      | cons _ _ => rfl
    refine ⟨tourOfPairs s₀, List.mem_map.mpr ⟨s₀, hs₀_mem, rfl⟩, ?_⟩
    rw [hcust_eq T₀]
    exact heT₀
  · rw [List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    refine h𝒯.pairwise_disjoint.imp ?_
    intro T₁ T₂ hdisj
    rwa [hcust_eq T₁, hcust_eq T₂]
  · have hsub : seqs.Sublist raw := List.filter_sublist
    have h1 : I.solCost (seqs.map tourOfPairs) ≤ I.solCost (raw.map tourOfPairs) := by
      rw [I.solCost_eq_sum, I.solCost_eq_sum]
      have hsub_map : (seqs.map tourOfPairs).Sublist (raw.map tourOfPairs) := hsub.map _
      have hsub_cost : ((seqs.map tourOfPairs).map (walkCost I.cost)).Sublist
          ((raw.map tourOfPairs).map (walkCost I.cost)) := hsub_map.map _
      clear hsub hsub_map
      have hnn : ∀ r ∈ (raw.map tourOfPairs).map (walkCost I.cost), 0 ≤ r := by
        intro r hr
        obtain ⟨T, _, rfl⟩ := List.mem_map.mp hr
        exact walkCost_nonneg I.cost_nonneg T
      generalize (seqs.map tourOfPairs).map (walkCost I.cost) = l₁ at hsub_cost
      generalize (raw.map tourOfPairs).map (walkCost I.cost) = l₂ at hsub_cost hnn
      induction hsub_cost with
      | slnil => exact le_rfl
      | cons a _ ih =>
        simp only [List.sum_cons]
        linarith [hnn a List.mem_cons_self, ih (fun r hr => hnn r (List.mem_cons_of_mem _ hr))]
      | cons_cons a _ ih =>
        simp only [List.sum_cons]
        linarith [ih (fun r hr => hnn r (List.mem_cons_of_mem _ hr))]
    refine h1.trans ?_
    rw [I.solCost_eq_sum, I.solCost_eq_sum]
    simp only [raw, List.map_map]
    have htours := h𝒯.all_tours
    clear h1 hsub raw seqs hraw_can hcust_eq h𝒯
    induction 𝒯 with
    | nil => simp
    | cons T rest ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hle := I.walkCost_shortcutTourPairs_le (E' := I.tourCustomers T)
        (htours T List.mem_cons_self)
      linarith [ih (fun T' hT' => htours T' (List.mem_cons_of_mem _ hT'))]

/-- Every CARP instance admits a canonical optimal solution attaining `I.optCARPCost` and
satisfying Property (5). -/
theorem exists_optimal_canonical_solution :
    ∃ seqs : List (List (V × V)), I.IsCanonicalSolution seqs ∧
      I.solCost (seqs.map tourOfPairs) = I.optCARPCost := by
  classical
  let m := I.customers.card
  let S : Set (List (List (V × V))) := { seqs | I.IsCanonicalSolution seqs }
  have hSfin : S.Finite := by
    have hinner : { s : List (V × V) | s.length ≤ m }.Finite :=
      set_finite_lists_length_le m
    have houter : ∀ k : ℕ,
        { L : List (List (V × V)) | L.length ≤ k ∧ ∀ s ∈ L, s.length ≤ m }.Finite := by
      intro k
      induction k with
      | zero =>
        refine (Set.finite_singleton []).subset ?_
        rintro L ⟨hL, _⟩
        exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hL)
      | succ k ih =>
        have hsub : { L : List (List (V × V)) | L.length ≤ k + 1 ∧ ∀ s ∈ L, s.length ≤ m } ⊆
            { L | L.length ≤ k ∧ ∀ s ∈ L, s.length ≤ m } ∪
              (fun p : List (V × V) × List (List (V × V)) => p.1 :: p.2) ''
                ({ s | s.length ≤ m } ×ˢ { L | L.length ≤ k ∧ ∀ s ∈ L, s.length ≤ m }) := by
          rintro L ⟨hL, hall⟩
          cases L with
          | nil => exact Or.inl ⟨Nat.zero_le k, by simp⟩
          | cons s L' =>
            refine Or.inr ⟨(s, L'), ⟨hall s List.mem_cons_self, ?_,
              fun t ht => hall t (List.mem_cons_of_mem _ ht)⟩, rfl⟩
            simpa using hL
        exact (ih.union ((hinner.prod ih).image _)).subset hsub
    refine (houter m).subset ?_
    intro seqs hseqs
    have hlen_each : ∀ s ∈ seqs, s.length ≤ m := by
      intro s hs
      have hcan := (hseqs.all_canonical s hs).2
      have hsub : (s.map fun p => s(p.1, p.2)).toFinset ⊆ I.customers := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact hcan.mem_customers p hp
      calc s.length = (s.map fun p => s(p.1, p.2)).length := (List.length_map _).symm
        _ = (s.map fun p => s(p.1, p.2)).toFinset.card :=
            (List.toFinset_card_of_nodup hcan.nodup_edges).symm
        _ ≤ m := Finset.card_le_card hsub
    have hlen_seqs : seqs.length ≤ m := by
      have hpair := hseqs.isValid.pairwise_disjoint
      rw [List.pairwise_map] at hpair
      have hcard_sum : ∀ L : List (List (V × V)),
          (∀ s ∈ L, s ≠ [] ∧ I.IsCanonicalTour s) →
          L.Pairwise (fun s₁ s₂ => Disjoint (I.tourCustomers (tourOfPairs s₁))
            (I.tourCustomers (tourOfPairs s₂))) →
          L.length ≤ (L.foldr (fun s acc => I.tourCustomers (tourOfPairs s) ∪ acc) ∅).card ∧
          (L.foldr (fun s acc => I.tourCustomers (tourOfPairs s) ∪ acc) ∅) ⊆ I.customers := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons s L' ih =>
          intro hall hpw
          rw [List.pairwise_cons] at hpw
          have hrec := ih (fun t ht => hall t (List.mem_cons_of_mem _ ht)) hpw.2
          have hs := hall s List.mem_cons_self
          have hdisj : Disjoint (I.tourCustomers (tourOfPairs s))
              (L'.foldr (fun t acc => I.tourCustomers (tourOfPairs t) ∪ acc) ∅) := by
            have hpw1 := hpw.1
            clear ih hrec hpw hall
            induction L' with
            | nil => simp
            | cons t rest ih' =>
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hpw1 t List.mem_cons_self,
                  ih' (fun u hu => hpw1 u (List.mem_cons_of_mem _ hu))⟩
          have hs_pos : 1 ≤ (I.tourCustomers (tourOfPairs s)).card := by
            rw [I.tourCustomers_tourOfPairs hs.2, card_tourEdgeSet_of_nodup hs.2.nodup_edges]
            cases hs0 : s with
            | nil => exact absurd hs0 hs.1
            | cons _ _ => simp
          simp only [List.foldr_cons, List.length_cons]
          refine ⟨?_, Finset.union_subset (I.tourCustomers_subset _) hrec.2⟩
          rw [Finset.card_union_of_disjoint hdisj]
          omega
      have hcs := hcard_sum seqs hseqs.all_canonical hpair
      exact hcs.1.trans (Finset.card_le_card hcs.2)
    exact ⟨hlen_seqs, hlen_each⟩
  have hSne : S.Nonempty := by
    obtain ⟨seq, hseq, _⟩ := I.exists_optimal_canonical_rpp
    let singletons : List (List (V × V)) := seq.map fun p => [p]
    refine ⟨singletons, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact ⟨List.cons_ne_nil _ _,
        ⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact hseq.canonical.mem_customers p hp,
          by simp⟩⟩
    · intro T hT
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hT
      exact isTour_tourOfPairs s
    · intro T hT
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      have hcan : I.IsCanonicalTour [p] :=
        ⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact hseq.canonical.mem_customers p hp,
          by simp⟩
      rw [I.tourCustomers_tourOfPairs hcan, tourEdgeSet_singleton]
      simpa using I.demand_le_capacity s(p.1, p.2) (hseq.canonical.mem_customers p hp)
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hseq.covers e he)
      have hcan : I.IsCanonicalTour [p] :=
        ⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact hseq.canonical.mem_customers p hp,
          by simp⟩
      refine ⟨tourOfPairs [p], List.mem_map.mpr ⟨[p], List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
      rw [I.tourCustomers_tourOfPairs hcan, tourEdgeSet_singleton]
      simp
    · rw [List.pairwise_map, List.pairwise_map]
      have hnod := hseq.canonical.nodup_edges
      have hmem := hseq.canonical.mem_customers
      generalize seq = L at hnod hmem
      induction L with
      | nil => simp
      | cons p rest ih =>
        rw [List.map_cons, List.nodup_cons] at hnod
        rw [List.pairwise_cons]
        refine ⟨fun q hq => ?_, ih hnod.2 (fun r hr => hmem r (List.mem_cons_of_mem _ hr))⟩
        have hcp : I.IsCanonicalTour [p] :=
          ⟨fun r hr => by rw [List.mem_singleton.mp hr]; exact hmem p List.mem_cons_self, by simp⟩
        have hcq : I.IsCanonicalTour [q] :=
          ⟨fun r hr => by rw [List.mem_singleton.mp hr]; exact hmem q (List.mem_cons_of_mem _ hq),
            by simp⟩
        rw [I.tourCustomers_tourOfPairs hcp, I.tourCustomers_tourOfPairs hcq,
          tourEdgeSet_singleton, tourEdgeSet_singleton]
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        simp only [Finset.mem_singleton] at he₁ he₂
        exact hnod.1 (List.mem_map.mpr ⟨q, hq, he₂.symm.trans he₁⟩)
  obtain ⟨seqs₀, hseqs₀_mem, hmin⟩ :=
    hSfin.toFinset.exists_min_image (fun s => I.solCost (s.map tourOfPairs))
      (by obtain ⟨x, hx⟩ := hSne; exact ⟨x, hSfin.mem_toFinset.mpr hx⟩)
  have hseqs₀ : I.IsCanonicalSolution seqs₀ := hSfin.mem_toFinset.mp hseqs₀_mem
  refine ⟨seqs₀, hseqs₀, le_antisymm ?_ (I.optCARPCost_le hseqs₀.isValid)⟩
  refine I.le_optCARPCost hseqs₀.isValid fun 𝒯 h𝒯 => ?_
  obtain ⟨seqs', hseqs', hle⟩ := I.exists_canonical_solution_le h𝒯
  exact (hmin seqs' (hSfin.mem_toFinset.mpr hseqs')).trans hle

/-! ### Lemma 2: lower bounds on `OPT` -/

/-- For a single tour `T` traversing customer edge `(u, w)`, we have
`c(v₀, u) + c(u, w) + c(v₀, w) ≤ c(T)`. -/
theorem two_mul_edgeDelta_le_walkCost {T : List (Option V)} (hT : IsTour T) {e : Sym2 V}
    (he : e ∈ I.tourCustomers T) :
    2 * I.edgeDelta e ≤ walkCost I.cost T := by
  obtain ⟨_, ⟨x, y⟩, hxy, hmap⟩ := I.mem_tourCustomers_iff.mp he
  induction e using Sym2.ind with
  | _ u w =>
    change s(x, y) = s(some u, some w) at hmap
    rw [Sym2.eq_iff] at hmap
    have hxy_sub : [none, x, y, none].Sublist T := by
      have hx_ne : x ≠ none := by
        rcases hmap with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Option.some_ne_none _
      have hy_ne : y ≠ none := by
        rcases hmap with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Option.some_ne_none _
      have hsplit : ∀ (l : List (Option V)), (x, y) ∈ l.consecutivePairs →
          ∃ A B, l = A ++ x :: y :: B := by
        intro l
        induction l with
        | nil => intro h; simp at h
        | cons a ls ih =>
          cases ls with
          | nil => intro h; simp at h
          | cons b bs =>
            intro h
            rw [List.consecutivePairs_cons_cons, List.mem_cons] at h
            rcases h with h0 | htail
            · cases h0; exact ⟨[], bs, rfl⟩
            · obtain ⟨A, B, hAB⟩ := ih htail
              exact ⟨a :: A, B, by rw [hAB]; rfl⟩
      obtain ⟨A, B, hAB⟩ := hsplit T hxy
      have hA_ne : A ≠ [] := by
        intro hnil
        rw [hnil, List.nil_append] at hAB
        have hh := hT.head_eq
        rw [hAB, List.head?_cons] at hh
        exact hx_ne (Option.some.inj hh)
      have hB_ne : B ≠ [] := by
        intro hnil
        rw [hnil] at hAB
        have hlast : (A ++ [x, y]).getLast? = some y := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        have hl := hT.last_eq
        rw [hAB, hlast] at hl
        exact hy_ne (Option.some.inj hl)
      have hnoneA : none ∈ A := by
        cases A with
        | nil => exact absurd rfl hA_ne
        | cons a as =>
          have hh := hT.head_eq
          rw [hAB, List.cons_append, List.head?_cons] at hh
          rw [Option.some.inj hh]
          exact List.mem_cons_self
      have hnoneB : none ∈ B := by
        have hl := hT.last_eq
        rw [hAB, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
        have hB' : B.getLast? = some none := by
          rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hB_ne] at hl
          exact hl
        exact List.mem_of_getLast? hB'
      rw [hAB]
      have h1 : [none].Sublist A := List.singleton_sublist.mpr hnoneA
      have h2 : [none].Sublist B := List.singleton_sublist.mpr hnoneB
      have h3 : ([none] ++ x :: y :: [none]).Sublist (A ++ x :: y :: B) :=
        h1.append (List.Sublist.cons_cons x (List.Sublist.cons_cons y h2))
      simpa using h3
    have hle := walkCost_le_of_sublist I.cost_nonneg I.cost_triangle hxy_sub
    simp only [walkCost_cons_cons, walkCost_singleton, add_zero, edgeDelta_mk] at hle ⊢
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [I.cost_symm (some w) none] at hle
      linarith
    · rw [I.cost_symm (some w) (some u), I.cost_symm (some u) none] at hle
      linarith

/-- **Lemma 2 (part 1)** ([Jansen 1993]): for unit-demand CARP,
`(2 / k) δ(E*) ≤ OPT`. -/
theorem two_div_capacity_mul_delta_le_opt (hunit : I.IsUnitDemand) :
    (2 / (I.capacity : ℝ)) * I.delta I.customers ≤ I.optCARPCost := by
  have hk_pos : (0 : ℝ) < (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
  obtain ⟨seqs, hseqs, hopt⟩ := I.exists_optimal_canonical_solution
  rw [← hopt]
  have hvalid := hseqs.isValid
  have hmain : 2 * I.delta I.customers ≤ (I.capacity : ℝ) * I.solCost (seqs.map tourOfPairs) := by
    have hδ_split : ∀ (𝒯 : List (List (Option V))),
        (∀ T ∈ 𝒯, IsTour T) →
        (∀ T ∈ 𝒯, (∑ e ∈ I.tourCustomers T, I.demand e) ≤ I.capacity) →
        𝒯.Pairwise (fun T₁ T₂ => Disjoint (I.tourCustomers T₁) (I.tourCustomers T₂)) →
        2 * I.delta (𝒯.foldr (fun T acc => I.tourCustomers T ∪ acc) ∅) ≤
          (I.capacity : ℝ) * I.solCost 𝒯 := by
      intro 𝒯
      induction 𝒯 with
      | nil =>
        intro _ _ _
        simp
      | cons T rest ih =>
        intro hT hcap hpw
        rw [List.pairwise_cons] at hpw
        have hrec := ih (fun U hU => hT U (List.mem_cons_of_mem _ hU))
          (fun U hU => hcap U (List.mem_cons_of_mem _ hU)) hpw.2
        have hdisj : Disjoint (I.tourCustomers T)
            (rest.foldr (fun U acc => I.tourCustomers U ∪ acc) ∅) := by
          have hpw1 := hpw.1
          clear ih hrec hpw hT hcap
          induction rest with
          | nil => simp
          | cons U rs ih' =>
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hpw1 U List.mem_cons_self,
                ih' (fun W hW => hpw1 W (List.mem_cons_of_mem _ hW))⟩
        have hT_bound : 2 * I.delta (I.tourCustomers T) ≤
            (I.capacity : ℝ) * walkCost I.cost T := by
          have hcard : (I.tourCustomers T).card ≤ I.capacity := by
            have hc := hcap T List.mem_cons_self
            have hsum : ∑ e ∈ I.tourCustomers T, I.demand e = (I.tourCustomers T).card := by
              calc ∑ e ∈ I.tourCustomers T, I.demand e
                  = ∑ _e ∈ I.tourCustomers T, 1 := Finset.sum_congr rfl fun e he =>
                      hunit.demand_eq_one e (I.tourCustomers_subset T he)
                _ = (I.tourCustomers T).card := by simp
            omega
          calc 2 * I.delta (I.tourCustomers T)
              = ∑ e ∈ I.tourCustomers T, 2 * I.edgeDelta e := by
                  rw [I.delta_eq_sum, Finset.mul_sum]
            _ ≤ ∑ _e ∈ I.tourCustomers T, walkCost I.cost T :=
                  Finset.sum_le_sum fun e he =>
                    I.two_mul_edgeDelta_le_walkCost (hT T List.mem_cons_self) he
            _ = ((I.tourCustomers T).card : ℝ) * walkCost I.cost T := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (I.capacity : ℝ) * walkCost I.cost T :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                    (walkCost_nonneg I.cost_nonneg T)
        simp only [List.foldr_cons, solCost_cons] at hrec ⊢
        rw [I.delta_union hdisj]
        linarith
    have hunion : (seqs.map tourOfPairs).foldr (fun T acc => I.tourCustomers T ∪ acc) ∅ =
        I.customers := by
      ext e
      constructor
      · intro he
        have hsub : ∀ 𝒯 : List (List (Option V)),
            𝒯.foldr (fun T acc => I.tourCustomers T ∪ acc) ∅ ⊆ I.customers := by
          intro 𝒯
          induction 𝒯 with
          | nil => simp
          | cons T rest ih =>
            exact Finset.union_subset (I.tourCustomers_subset T) ih
        exact hsub _ he
      · intro he
        obtain ⟨T, hT, heT⟩ := hvalid.covers_all e he
        have hmem : ∀ (𝒯 : List (List (Option V))), T ∈ 𝒯 →
            e ∈ 𝒯.foldr (fun U acc => I.tourCustomers U ∪ acc) ∅ := by
          intro 𝒯 hmemT
          induction 𝒯 with
          | nil => cases hmemT
          | cons U rest ih =>
            simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hmemT with rfl | hrest
            · exact Or.inl heT
            · exact Or.inr (ih hrest)
        exact hmem _ hT
    rw [← hunion]
    exact hδ_split _ hvalid.all_tours hvalid.capacity_bound hvalid.pairwise_disjoint
  rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
  linarith

/-- Concatenating canonical tours does not increase total cost (triangle inequality across depot
shortcuts). -/
theorem walkCost_tourOfPairs_append_le (s₁ s₂ : List (V × V)) :
    walkCost I.cost (tourOfPairs (s₁ ++ s₂)) ≤
      walkCost I.cost (tourOfPairs s₁) + walkCost I.cost (tourOfPairs s₂) := by
  have hcost_cat : walkCost I.cost (tourOfPairs s₁ ++ (tourOfPairs s₂).tail) =
      walkCost I.cost (tourOfPairs s₁) + walkCost I.cost (tourOfPairs s₂) := by
    rw [tourOfPairs_append_tail_eq, walkCost_append_cons]
    rfl
  rw [← hcost_cat]
  exact walkCost_le_of_sublist I.cost_nonneg I.cost_triangle
    (tourOfPairs_append_sublist_concat s₁ s₂)

/-- **Lemma 2 (part 2)** ([Jansen 1993]): the optimal RPP tour cost is at most the
optimal CARP cost, `c(H*) ≤ OPT`. -/
theorem optRPPCost_le_optCARPCost : I.optRPPCost ≤ I.optCARPCost := by
  obtain ⟨seqs, hseqs, hopt⟩ := I.exists_optimal_canonical_solution
  rw [← hopt]
  have hrpp : I.IsRPPTour (tourOfPairs seqs.flatten) := by
    refine ⟨isTour_tourOfPairs _, fun e he => ?_⟩
    obtain ⟨T, hT, heT⟩ := hseqs.isValid.covers_all e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
    have hcs := (hseqs.all_canonical s hs).2
    rw [I.tourCustomers_tourOfPairs hcs, mem_tourEdgeSet_iff] at heT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp heT
    have hp_flat : p ∈ seqs.flatten := List.mem_flatten.mpr ⟨s, hs, hp⟩
    refine I.mem_tourCustomers_iff.mpr ⟨hcs.mem_customers p hp, (some p.1, some p.2), ?_, rfl⟩
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hp_flat
    rw [hAB, tourOfPairs_append_cons]
    have hmem_cp : ∀ (X : List (Option V)) (a b : Option V) (Y : List (Option V)),
        (a, b) ∈ (X ++ a :: b :: Y).consecutivePairs := by
      intro X a b Y
      induction X with
      | nil => simp
      | cons z zs ih =>
        cases zs with
        | nil => simp
        | cons z' zs' =>
          simp only [List.cons_append, List.consecutivePairs_cons_cons, List.mem_cons]
          exact Or.inr ih
    exact hmem_cp _ _ _ _
  have hle : walkCost I.cost (tourOfPairs seqs.flatten) ≤ I.solCost (seqs.map tourOfPairs) := by
    clear hseqs hopt hrpp
    induction seqs with
    | nil => simp [tourOfPairs_nil, I.cost_self]
    | cons s rest ih =>
      simp only [List.flatten_cons, List.map_cons, solCost_cons] at ih ⊢
      exact (I.walkCost_tourOfPairs_append_le s rest.flatten).trans (by linarith)
  exact (I.optRPPCost_le hrpp).trans hle

end CARPInstance

end Papers.arxiv_2508_05471
