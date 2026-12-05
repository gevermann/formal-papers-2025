module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2503_17114.SignedCyclesCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.Nodup

/-!
# Cycle Lifting Across Virtual Edges and Degree-2 Subdivisions in Polynomial Time

This module defines `LiftEntry` and `liftStep` and proves that lifting a simple cycle across a
virtual 2-cut edge or degree-2 subdivision preserves cycle simplicity and weight modulo `4` in
deterministic polynomial time (`FP`).
-/

public section

namespace Papers.arxiv_2503_17114

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 3. Cycle Lifting Across Virtual Edges and Degree-2 Subdivisions -/

/-- A cycle-lifting record `(u, zOpt, v, path)`:
* `zOpt = none`: virtual edge `(u, v)` replaced by `path` (`u → ... → v`).
* `zOpt = some z`: virtual degree-2 subdivision `[u, z, v]` replaced by `path` (`u → ... → v`). -/
abbrev LiftEntry := ℕ × Option ℕ × ℕ × List ℕ

/-- Encoding of `LiftEntry` for multi-tape Turing machines. -/
@[expose]
def encLiftEntry : LiftEntry ↪ List Bool :=
  encPair encNat (encPair (encOption encNat) (encPair encNat (encList encNat)))

/-- Length formula for `encLiftEntry`. -/
theorem length_encLiftEntry (e : LiftEntry) :
    (encLiftEntry e).length =
      2 * (encNat e.1).length + 1 +
        (2 * (encOption encNat e.2.1).length + 1 +
          (2 * (encNat e.2.2.1).length + 1 + (encList encNat e.2.2.2).length)) := by
  simp only [encLiftEntry, length_encPair]

/-- Lift a simple cycle `c` across one `LiftEntry` record. -/
@[expose]
def liftStep (c : List ℕ) (e : LiftEntry) : List ℕ :=
  let u := e.1
  let zOpt := e.2.1
  let v := e.2.2.1
  let path := e.2.2.2
  let mid := path.tail.dropLast
  match zOpt with
  | none =>
    if !c.contains u || !c.contains v then c
    else
      let c' := rotateTo u c
      match c' with
      | [] => c
      | _ :: rest =>
        if rest.head? == some v then path ++ rest.tail
        else if rest.getLast? == some v then c' ++ mid.reverse
        else c
  | some z =>
    if !c.contains z then c
    else
      let c' := rotateTo z c
      match c' with
      | [] => c
      | _ :: rest =>
        if rest.head? == some v then rest ++ mid
        else if rest.head? == some u then rest ++ mid.reverse
        else c

private theorem path_decomp_mid {path : List ℕ} {u v : ℕ}
    (hh : path.head? = some u) (hl : path.getLast? = some v) (hlen : 3 ≤ path.length) :
    path = u :: (path.tail.dropLast ++ [v]) ∧
      path.tail = path.tail.dropLast ++ [v] ∧
      path.reverse.tail = path.tail.dropLast.reverse ++ [u] := by
  cases path with
  | nil => simp at hh
  | cons a r =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    have hr_ne : r ≠ [] := by intro h; simp [h] at hlen
    have hr_last : r.getLast hr_ne = v := by
      have h1 := List.getLast?_eq_some_getLast hr_ne
      have h2 : r.getLast? = some v := by rwa [List.getLast?_cons_of_ne_nil hr_ne] at hl
      rw [h2, Option.some.injEq] at h1; exact h1.symm
    have hreq : r = r.dropLast ++ [v] := by
      rw [← hr_last]; exact (List.dropLast_append_getLast hr_ne).symm
    refine ⟨by rw [List.tail_cons, ← hreq], by rw [List.tail_cons, ← hreq], ?_⟩
    have hrev : (u :: r).reverse = v :: (r.dropLast.reverse ++ [u]) := by
      conv_lhs => rw [hreq]
      simp [List.reverse_cons, List.reverse_append]
    rw [hrev]; rfl

/-- Lifting a simple cycle across a virtual edge `(u, v)` preserves `IsSimpleCycle` and total
weight modulo `4`. -/
theorem liftStep_edge_spec {G G' : WGraph} {u v : ℕ} {path c : List ℕ}
    (_hG : ValidWGraph G) (_hG' : ValidWGraph G')
    (hverts : ∀ w ∈ G'.1, w ∈ G.1)
    (hedges_other : ∀ a b, ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
      (hasEdge G'.2.2 a b = true → hasEdge G.2.2 a b = true ∧
        edgeWeightOf G.2.2 a b = edgeWeightOf G'.2.2 a b))
    (hpath : IsSimplePath G.1 G.2.2 path u v)
    (hpath_len : 3 ≤ path.length)
    (hpath_int : ∀ w ∈ path.tail.dropLast, w ∉ G'.1)
    (hpath_wt : pathWeight G.2.2 path % 4 = edgeWeightOf G'.2.2 u v % 4)
    (hc : IsSimpleCycle G' c) :
    IsSimpleCycle G (liftStep c (u, none, v, path)) ∧
      cycleWeight G.2.2 (liftStep c (u, none, v, path)) % 4 = cycleWeight G'.2.2 c % 4 := by
  have hmid_sub : ∀ w ∈ path.tail.dropLast, w ∈ path := fun w hw =>
    List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)
  have hdecomp := path_decomp_mid hpath.2.1 hpath.2.2.1 hpath_len
  -- Helper: if a cycle `c0` in `G'` avoids the undirected edge `{u, v}`, it is already valid in
  -- `G`.
  have hno_uv : ∀ c0, IsSimpleCycle G' c0 →
      (∀ ab ∈ cycleAdjPairs c0, ¬((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u))) →
      IsSimpleCycle G c0 ∧ cycleWeight G.2.2 c0 = cycleWeight G'.2.2 c0 := by
    intro c0 hc0 hnot
    refine ⟨⟨hc0.1, hc0.2.1, fun w hw => hverts w (hc0.2.2.1 w hw),
      fun ab hab => (hedges_other ab.1 ab.2 (hnot ab hab) (hc0.2.2.2 ab hab)).1⟩, ?_⟩
    rw [cycleWeight_eq_foldl]
    have hf : ∀ l : List (ℕ × ℕ),
        (∀ ab ∈ l, edgeWeightOf G.2.2 ab.1 ab.2 = edgeWeightOf G'.2.2 ab.1 ab.2) →
        l.foldl (fun acc uv => acc + edgeWeightOf G.2.2 uv.1 uv.2) 0 =
          l.foldl (fun acc uv => acc + edgeWeightOf G'.2.2 uv.1 uv.2) 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x r ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_weight G.2.2, foldl_add_weight G'.2.2, hl x (by simp),
          ih (fun ab hab => hl ab (List.mem_cons_of_mem x hab))]
    exact hf _ fun ab hab => (hedges_other ab.1 ab.2 (hnot ab hab) (hc0.2.2.2 ab hab)).2
  -- Helper: check `ab ∈ cycleAdjPairs c` implies `ab.1 ∈ c ∧ ab.2 ∈ c`.
  have hadj_mem : ∀ (l : List ℕ) (ab : ℕ × ℕ), ab ∈ pathAdjPairs l → ab.1 ∈ l ∧ ab.2 ∈ l := by
    intro l
    induction l with
    | nil => intro ab h; simp at h
    | cons a r ih =>
      cases r with
      | nil => intro ab h; simp at h
      | cons b s =>
        intro ab h
        simp only [pathAdjPairs_cons_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨by simp, by simp⟩
        · obtain ⟨h1, h2⟩ := ih ab h
          exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
  unfold liftStep
  dsimp only
  by_cases huv_in : u ∈ c ∧ v ∈ c
  · have hcond : (!c.contains u || !c.contains v) = false := by
      simp [huv_in.1, huv_in.2]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hc', hw'⟩ := isSimpleCycle_rotateTo hc u
    have hhead' : (rotateTo u c).head? = some u := rotateTo_head huv_in.1
    cases hrot : rotateTo u c with
    | nil => rw [hrot] at hhead'; simp at hhead'
    | cons a rest =>
      rw [hrot] at hhead' hc' hw'
      simp only [List.head?_cons, Option.some.injEq] at hhead'
      subst a
      have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hc'.2.1).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hc'.2.1).2
      have hrest_sub : ∀ w ∈ rest, w ∈ G'.1 := fun w hw => hc'.2.2.1 w (List.mem_cons_of_mem u hw)
      have hrest_ne : rest ≠ [] := by intro h; have := hc'.1; simp [h] at this
      have hadj_rest : ∀ ab ∈ pathAdjPairs (rest ++ [u]),
          ¬((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u)) →
          hasEdge G.2.2 ab.1 ab.2 = true ∧
            edgeWeightOf G.2.2 ab.1 ab.2 = edgeWeightOf G'.2.2 ab.1 ab.2 := fun ab hab hne =>
        hedges_other ab.1 ab.2 hne (hc'.2.2.2 ab (by
          simp only [cycleAdjPairs_cons, List.cons_append]
          cases hr : rest with
          | nil => exact absurd hr hrest_ne
          | cons b s => rw [hr] at hab; exact List.mem_cons_of_mem _ hab))
      by_cases hrf : rest.head? = some v
      · simp only [hrf, beq_self_eq_true, ↓reduceIte]
        cases hr : rest with
        | nil => simp [hr] at hrf
        | cons b tail =>
          rw [hr] at hrf hu_not_rest hrest_nd hrest_sub hc' hw'
          simp only [List.head?_cons, Option.some.injEq] at hrf
          subst b
          simp only [List.tail_cons]
          have htail_nd : tail.Nodup := (List.nodup_cons.mp hrest_nd).2
          have hv_not_tail : v ∉ tail := (List.nodup_cons.mp hrest_nd).1
          have hu_not_tail : u ∉ tail := fun h => hu_not_rest (List.mem_cons_of_mem v h)
          have hnd_new : (path ++ tail).Nodup := by
            refine List.nodup_append.mpr ⟨hpath.1, htail_nd, fun a ha b hb hab => ?_⟩
            subst hab
            rw [hdecomp.1] at ha
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | ha | rfl
            · exact hu_not_tail hb
            · exact hpath_int a ha (hrest_sub a (List.mem_cons_of_mem v hb))
            · exact hv_not_tail hb
          have hcap_old : cycleAdjPairs (u :: v :: tail) =
            (u, v) :: pathAdjPairs (v :: tail ++ [u]) := by
            simp
          have hcap_new : cycleAdjPairs (path ++ tail) =
              pathAdjPairs path ++ pathAdjPairs (v :: tail ++ [u]) := by
            have hhead_new : (path ++ tail).head? = some u := by
              rw [hdecomp.1]; rfl
            cases hpt : path ++ tail with
            | nil => rw [hpt] at hhead_new; simp at hhead_new
            | cons x s =>
              rw [hpt] at hhead_new
              simp only [List.head?_cons, Option.some.injEq] at hhead_new
              subst x
              simp only [cycleAdjPairs_cons]
              rw [← hpt, List.append_assoc]
              exact pathAdjPairs_append path (v :: tail ++ [u]) v hpath.2.2.1 rfl
          have htail_no_uv : ∀ ab ∈ pathAdjPairs (v :: tail ++ [u]),
              ¬((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u)) := by
            intro ab hab hbad
            have hvt_last : (v :: tail).getLast? = some ((v :: tail).getLast (by simp)) :=
              List.getLast?_eq_some_getLast (by simp)
            have hpa : pathAdjPairs (v :: tail ++ [u]) =
                pathAdjPairs (v :: tail) ++ [((v :: tail).getLast (by simp), u)] := by
              have h := pathAdjPairs_append (v :: tail) [(v :: tail).getLast (by simp),
                u] _ hvt_last rfl
              simpa using h
            rw [hpa, List.mem_append, List.mem_singleton] at hab
            rcases hab with hab | rfl
            · obtain ⟨h1, h2⟩ := hadj_mem _ ab hab
              rcases hbad with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hu_not_rest h1
              · exact hu_not_rest h2
            · rcases hbad with ⟨h1, h2⟩ | ⟨h1, _⟩
              · exact hu_not_rest (h1 ▸ List.getLast_mem (by simp))
              · have hlen_t : 1 ≤ tail.length := by have := hc'.1; simp at this; omega
                cases tail with
                | nil => simp at hlen_t
                | cons w s =>
                  simp only [List.getLast_cons (List.cons_ne_nil w s)] at h1
                  exact hv_not_tail (h1 ▸ List.getLast_mem (List.cons_ne_nil w s))
          have hwt_tail : (pathAdjPairs (v :: tail ++ [u])).foldl
              (fun acc pq => acc + edgeWeightOf G.2.2 pq.1 pq.2) 0 =
              (pathAdjPairs (v :: tail ++ [u])).foldl
              (fun acc pq => acc + edgeWeightOf G'.2.2 pq.1 pq.2) 0 := by
            have hf : ∀ l : List (ℕ × ℕ),
                (∀ ab ∈ l, edgeWeightOf G.2.2 ab.1 ab.2 = edgeWeightOf G'.2.2 ab.1 ab.2) →
                l.foldl (fun acc pq => acc + edgeWeightOf G.2.2 pq.1 pq.2) 0 =
                  l.foldl (fun acc pq => acc + edgeWeightOf G'.2.2 pq.1 pq.2) 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons x r ih =>
                simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_weight G.2.2, foldl_add_weight G'.2.2, hl x (by simp),
                  ih (fun ab hab => hl ab (List.mem_cons_of_mem x hab))]
            exact hf _ fun ab hab =>
              (hedges_other ab.1 ab.2 (htail_no_uv ab hab)
                (hc'.2.2.2 ab (by rw [hcap_old]; exact List.mem_cons_of_mem _ hab))).2
          refine ⟨⟨by rw [List.length_append]; omega, hnd_new, fun w hw => ?_, fun ab hab => ?_⟩,
            ?_⟩
          · rcases List.mem_append.mp hw with hw | hw
            · exact hpath.2.2.2.1 w hw
            · exact hverts w (hrest_sub w (List.mem_cons_of_mem v hw))
          · rw [hcap_new] at hab
            rcases List.mem_append.mp hab with hab | hab
            · exact hpath.2.2.2.2 ab hab
            · exact (hedges_other ab.1 ab.2 (htail_no_uv ab hab)
                (hc'.2.2.2 ab (by rw [hcap_old]; exact List.mem_cons_of_mem _ hab))).1
          · rw [← hw']
            rw [cycleWeight_eq_foldl, cycleWeight_eq_foldl]
            rw [hcap_new, hcap_old, List.foldl_append, foldl_add_weight G.2.2,
              List.foldl_cons, Nat.zero_add, foldl_add_weight G'.2.2, hwt_tail]
            change (pathWeight G.2.2 path + _) % 4 = (edgeWeightOf G'.2.2 u v + _) % 4
            omega
      · simp only [beq_eq_false_iff_ne.mpr hrf, Bool.false_eq_true, ↓reduceIte]
        by_cases hrl : rest.getLast? = some v
        · simp only [hrl, beq_self_eq_true, ↓reduceIte]
          have hnd_new : ((u :: rest) ++ path.tail.dropLast.reverse).Nodup := by
            refine List.nodup_append.mpr ⟨hc'.2.1,
              List.nodup_reverse.mpr ((hpath.1.sublist (List.tail_sublist _)).sublist
                (List.dropLast_sublist _)), fun a ha b hb hab => ?_⟩
            subst hab
            exact hpath_int a (List.mem_reverse.mp hb) (hc'.2.2.1 a ha)
          have hlast_c' : (u :: rest).getLast? = some v := by
            rw [List.getLast?_cons_of_ne_nil hrest_ne]; exact hrl
          have hcap_old : cycleAdjPairs (u :: rest) = pathAdjPairs (u :: rest) ++ [(v, u)] := by
            simp only [cycleAdjPairs_cons]
            have h := pathAdjPairs_append (u :: rest) [v, u] v hlast_c' rfl
            simpa using h
          have hcap_new : cycleAdjPairs ((u :: rest) ++ path.tail.dropLast.reverse) =
              pathAdjPairs (u :: rest) ++ pathAdjPairs path.reverse := by
            simp only [cycleAdjPairs_cons, List.cons_append, List.append_assoc]
            rw [← hdecomp.2.2]
            have hrh : path.reverse.head? = some v := by
              simpa [List.head?_reverse] using hpath.2.2.1
            exact pathAdjPairs_append (u :: rest) path.reverse v hlast_c' hrh
          have hc'_no_uv : ∀ ab ∈ pathAdjPairs (u :: rest),
              ¬((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u)) := by
            intro ab hab hbad
            cases hr : rest with
            | nil => exact absurd hr hrest_ne
            | cons b s =>
              rw [hr] at hab hrf hu_not_rest
              simp only [pathAdjPairs_cons_cons, List.mem_cons] at hab
              rcases hab with rfl | hab
              · rcases hbad with ⟨_, h2⟩ | ⟨_, h2⟩
                · dsimp only at h2; exact hrf (by simp [h2])
                · dsimp only at h2; exact hu_not_rest (by simp [h2])
              · obtain ⟨h1, h2⟩ := hadj_mem _ ab hab
                rcases hbad with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact hu_not_rest h1
                · exact hu_not_rest h2
          have hwt_c' : pathWeight G.2.2 (u :: rest) = pathWeight G'.2.2 (u :: rest) := by
            rw [pathWeight_eq_foldl]
            have hf : ∀ l : List (ℕ × ℕ),
                (∀ ab ∈ l, edgeWeightOf G.2.2 ab.1 ab.2 = edgeWeightOf G'.2.2 ab.1 ab.2) →
                l.foldl (fun acc pq => acc + edgeWeightOf G.2.2 pq.1 pq.2) 0 =
                  l.foldl (fun acc pq => acc + edgeWeightOf G'.2.2 pq.1 pq.2) 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons x r ih =>
                simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_weight G.2.2, foldl_add_weight G'.2.2, hl x (by simp),
                  ih (fun ab hab => hl ab (List.mem_cons_of_mem x hab))]
            exact hf _ fun ab hab =>
              (hedges_other ab.1 ab.2 (hc'_no_uv ab hab)
                (hc'.2.2.2 ab (by rw [hcap_old]; exact List.mem_append_left _ hab))).2
          refine ⟨⟨by rw [List.length_append]; have := hc'.1; omega, hnd_new,
            fun w hw => ?_, fun ab hab => ?_⟩, ?_⟩
          · rcases List.mem_append.mp hw with hw | hw
            · exact hverts w (hc'.2.2.1 w hw)
            · exact hpath.2.2.2.1 w (hmid_sub w (List.mem_reverse.mp hw))
          · rw [hcap_new] at hab
            rcases List.mem_append.mp hab with hab | hab
            · exact (hedges_other ab.1 ab.2 (hc'_no_uv ab hab)
                (hc'.2.2.2 ab (by rw [hcap_old]; exact List.mem_append_left _ hab))).1
            · exact hpath.reverse.2.2.2.2 ab hab
          · rw [← hw']
            rw [cycleWeight_eq_foldl, cycleWeight_eq_foldl]
            rw [hcap_new, hcap_old, List.foldl_append, foldl_add_weight,
              List.foldl_append, List.foldl_cons, List.foldl_nil]
            change (pathWeight G.2.2 (u :: rest) + pathWeight G.2.2 path.reverse) % 4 =
              (pathWeight G'.2.2 (u :: rest) + edgeWeightOf G'.2.2 v u) % 4
            rw [hwt_c', pathWeight_reverse, edgeWeightOf_comm]
            omega
        · simp only [beq_eq_false_iff_ne.mpr hrl, Bool.false_eq_true, ↓reduceIte]
          -- Neither cyclic neighbor of `u` is `v`, so `{u, v}` is not an edge of `u :: rest` (nor
          -- `c`)!
          have hnot_c' : ∀ ab ∈ cycleAdjPairs (u :: rest),
              ¬((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u)) := by
            intro ab hab hbad
            cases hr : rest with
            | nil => exact absurd hr hrest_ne
            | cons b s =>
              rw [hr] at hab hrf hrl hu_not_rest
              have hlast_eq : (u :: b :: s).getLast? = some ((b :: s).getLast (by simp)) := by
                simp [List.getLast?_eq_some_getLast]
              have hcap : cycleAdjPairs (u :: b :: s) =
                  (u, b) :: pathAdjPairs (b :: s) ++ [((b :: s).getLast (by simp), u)] := by
                simp only [cycleAdjPairs_cons]
                have h := pathAdjPairs_append (u :: b :: s) [(b :: s).getLast (by simp),
                  u] _ hlast_eq rfl
                simpa using h
              rw [hcap, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hab
              rcases hab with rfl | hab | rfl
              · rcases hbad with ⟨_, h2⟩ | ⟨_, h2⟩
                · dsimp only at h2; exact hrf (by simp [h2])
                · dsimp only at h2; exact hu_not_rest (by simp [h2])
              · obtain ⟨h1, h2⟩ := hadj_mem _ ab hab
                rcases hbad with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact hu_not_rest h1
                · exact hu_not_rest h2
              · rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩
                · dsimp only at h1; exact hu_not_rest (h1 ▸ List.getLast_mem (by simp))
                · dsimp only at h1; exact hrl (by rw [List.getLast?_eq_some_getLast (by simp), h1])
          -- Wait: since `c` is a rotation of `u :: rest`, `cycleAdjPairs c` has the same elements!
          have hnot_c : ∀ ab ∈ cycleAdjPairs c,
              ¬((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u)) := by
            intro ab hab
            have hperm : ∀ (l : List ℕ) (k : ℕ), k ≤ l.length →
                (∀ x, x ∈ cycleAdjPairs l ↔ x ∈ cycleAdjPairs (rotateLeft l k)) := by
              intro l k hk
              induction k with
              | zero => simp
              | succ k ih =>
                intro x
                rw [ih (by omega), rotateLeft_succ l k (by omega)]
                set d := rotateLeft l k
                cases d with
                | nil => simp
                | cons a1 t1 =>
                  cases t1 with
                  | nil => rw [rotateLeft_one_cons]; simp
                  | cons b1 r1 =>
                    rw [show rotateLeft (a1 :: b1 :: r1) 1 =
                      (b1 :: r1) ++ [a1] by exact rotateLeft_one_cons a1 (b1 :: r1),
                      rotateLeft_one_cycleAdjPairs]
                    have h1 : cycleAdjPairs (a1 :: b1 :: r1) =
                        (a1, b1) :: (cycleAdjPairs (a1 :: b1 :: r1)).drop 1 := by
                      simp
                    conv_lhs => rw [h1]
                    simp [or_comm]
            have hmem' : ab ∈ cycleAdjPairs (u :: rest) := by
              rw [← hrot]
              exact (hperm c (indexOfNat c u)
                (by rw [indexOfNat_eq_idxOf]; exact List.idxOf_le_length) ab).mp hab
            exact hnot_c' ab hmem'
          obtain ⟨h1, h2⟩ := hno_uv c hc hnot_c
          exact ⟨h1, congrArg (· % 4) h2⟩
  · have hcond : (!c.contains u || !c.contains v) = true := by
      by_cases hu : u ∈ c
      · have hv : v ∉ c := fun hv => huv_in ⟨hu, hv⟩
        simp [hv]
      · simp [hu]
    simp only [hcond, ↓reduceIte]
    have hnot_c : ∀ ab ∈ cycleAdjPairs c,
        ¬((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u)) := by
      intro ab hab hbad
      cases hc_eq : c with
      | nil => simp [hc_eq] at hab
      | cons a r =>
        rw [hc_eq] at hab huv_in
        obtain ⟨h1, h2⟩ := hadj_mem _ ab hab
        simp only [List.mem_append, List.mem_singleton] at h1 h2
        have h1' : ab.1 ∈ a :: r := h1.elim id (fun h => h ▸ List.mem_cons_self)
        have h2' : ab.2 ∈ a :: r := h2.elim id (fun h => h ▸ List.mem_cons_self)
        rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_in ⟨h1', h2'⟩
        · exact huv_in ⟨h2', h1'⟩
    obtain ⟨h1, h2⟩ := hno_uv c hc hnot_c
    exact ⟨h1, congrArg (· % 4) h2⟩

/-- Lifting a simple cycle across a virtual degree-2 subdivision `[u, z, v]` preserves
`IsSimpleCycle` and total weight modulo `4`. -/
theorem liftStep_subdiv_spec {G G' : WGraph} {u z v : ℕ} {path c : List ℕ}
    (_hG : ValidWGraph G) (_hG' : ValidWGraph G') (huv : u ≠ v) (_hzu : z ≠ u) (_hzv : z ≠ v)
    (hverts : ∀ w ∈ G'.1, w ≠ z → w ∈ G.1)
    (hz_nbrs : ∀ w, hasEdge G'.2.2 z w = true → w = u ∨ w = v)
    (hedges_other : ∀ a b, a ≠ z → b ≠ z →
      (hasEdge G'.2.2 a b = true → hasEdge G.2.2 a b = true ∧
        edgeWeightOf G.2.2 a b = edgeWeightOf G'.2.2 a b))
    (hpath : IsSimplePath G.1 G.2.2 path u v)
    (hpath_len : 3 ≤ path.length)
    (hpath_int : ∀ w ∈ path.tail.dropLast, w ∉ G'.1)
    (hpath_wt : pathWeight G.2.2 path % 4 =
      (edgeWeightOf G'.2.2 u z + edgeWeightOf G'.2.2 z v) % 4)
    (hc : IsSimpleCycle G' c) :
    IsSimpleCycle G (liftStep c (u, some z, v, path)) ∧
      cycleWeight G.2.2 (liftStep c (u, some z, v, path)) % 4 = cycleWeight G'.2.2 c % 4 := by
  have hmid_sub : ∀ w ∈ path.tail.dropLast, w ∈ path := fun w hw =>
    List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)
  have hdecomp := path_decomp_mid hpath.2.1 hpath.2.2.1 hpath_len
  have hadj_mem : ∀ (l : List ℕ) (ab : ℕ × ℕ), ab ∈ pathAdjPairs l → ab.1 ∈ l ∧ ab.2 ∈ l := by
    intro l
    induction l with
    | nil => intro ab h; simp at h
    | cons a r ih =>
      cases r with
      | nil => intro ab h; simp at h
      | cons b s =>
        intro ab h
        simp only [pathAdjPairs_cons_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨by simp, by simp⟩
        · obtain ⟨h1, h2⟩ := ih ab h
          exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
  unfold liftStep
  dsimp only
  by_cases hz_in : z ∈ c
  · have hcond : (!c.contains z) = false := by simp [hz_in]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hc', hw'⟩ := isSimpleCycle_rotateTo hc z
    have hhead' : (rotateTo z c).head? = some z := rotateTo_head hz_in
    cases hrot : rotateTo z c with
    | nil => rw [hrot] at hhead'; simp at hhead'
    | cons a rest =>
      rw [hrot] at hhead' hc' hw'
      simp only [List.head?_cons, Option.some.injEq] at hhead'
      subst a
      have hz_not_rest : z ∉ rest := (List.nodup_cons.mp hc'.2.1).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hc'.2.1).2
      have hrest_len : 2 ≤ rest.length := by have := hc'.1; simp at this; omega
      have hrest_ne : rest ≠ [] := by intro h; simp [h] at hrest_len
      cases hr : rest with
      | nil => exact absurd hr hrest_ne
      | cons r0 rs =>
        rw [hr] at hz_not_rest hrest_nd hrest_len hc' hw'
        have hr0_nbr : r0 = u ∨ r0 = v :=
          hz_nbrs r0 (hc'.2.2.2 (z, r0) (by simp))
        have hlast_ne : (r0 :: rs).getLast (by simp) ≠ r0 := by
          cases rs with
          | nil => simp at hrest_len
          | cons r1 rs' =>
            intro heq
            have hmem_tl : r0 ∈ r1 :: rs' := heq ▸ List.getLast_mem (List.cons_ne_nil r1 rs')
            exact (List.nodup_cons.mp hrest_nd).1 hmem_tl
        have hlast_nbr : (r0 :: rs).getLast (by simp) = u ∨ (r0 :: rs).getLast (by simp) = v := by
          have hlast_eq : (z :: r0 :: rs).getLast? = some ((r0 :: rs).getLast (by simp)) := by
            simp [List.getLast?_eq_some_getLast]
          have hcap : cycleAdjPairs (z :: r0 :: rs) =
              (z, r0) :: pathAdjPairs (r0 :: rs) ++ [((r0 :: rs).getLast (by simp), z)] := by
            simp only [cycleAdjPairs_cons]
            have h := pathAdjPairs_append (z :: r0 :: rs) [(r0 :: rs).getLast (by simp), z] _
              hlast_eq rfl
            simpa using h
          have he := hc'.2.2.2 ((r0 :: rs).getLast (by simp), z)
            (by rw [hcap]; simp)
          rw [hasEdge_comm] at he
          exact hz_nbrs _ he
        have hcap_old : cycleAdjPairs (z :: r0 :: rs) =
            (z, r0) :: (pathAdjPairs (r0 :: rs) ++ [((r0 :: rs).getLast (by simp), z)]) := by
          have hlast_eq : (z :: r0 :: rs).getLast? = some ((r0 :: rs).getLast (by simp)) := by
            simp [List.getLast?_eq_some_getLast]
          simp only [cycleAdjPairs_cons]
          have h := pathAdjPairs_append (z :: r0 :: rs) [(r0 :: rs).getLast (by simp), z] _
            hlast_eq rfl
          simpa using h
        have hrest_no_z : ∀ ab ∈ pathAdjPairs (r0 :: rs), ab.1 ≠ z ∧ ab.2 ≠ z := fun ab hab => by
          obtain ⟨h1, h2⟩ := hadj_mem _ ab hab
          exact ⟨fun h => hz_not_rest (h ▸ h1), fun h => hz_not_rest (h ▸ h2)⟩
        have hwt_rest : pathWeight G.2.2 (r0 :: rs) = pathWeight G'.2.2 (r0 :: rs) := by
          rw [pathWeight_eq_foldl]
          have hf : ∀ l : List (ℕ × ℕ),
              (∀ ab ∈ l, edgeWeightOf G.2.2 ab.1 ab.2 = edgeWeightOf G'.2.2 ab.1 ab.2) →
              l.foldl (fun acc pq => acc + edgeWeightOf G.2.2 pq.1 pq.2) 0 =
                l.foldl (fun acc pq => acc + edgeWeightOf G'.2.2 pq.1 pq.2) 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x r ih =>
              simp only [List.foldl_cons, Nat.zero_add]
              rw [foldl_add_weight G.2.2, foldl_add_weight G'.2.2, hl x (by simp),
                ih (fun ab hab => hl ab (List.mem_cons_of_mem x hab))]
          exact hf _ fun ab hab =>
            (hedges_other ab.1 ab.2 (hrest_no_z ab hab).1 (hrest_no_z ab hab).2
              (hc'.2.2.2 ab (by
                rw [hcap_old]
                exact List.mem_cons_of_mem _ (List.mem_append_left _ hab)))).2
        have hmid_nd : path.tail.dropLast.Nodup :=
          (hpath.1.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
        have hmid_len : 1 ≤ path.tail.dropLast.length := by
          rw [List.length_dropLast, List.length_tail]; omega
        rcases hr0_nbr with hr0 | hr0
        · -- `r0 = u`, so `last = v`!
          subst r0
          have hlast_v : (u :: rs).getLast (by simp) = v := hlast_nbr.resolve_left hlast_ne
          have hne_vu : (some u == some v) = false := by simp [huv]
          simp only [List.head?_cons, hne_vu, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          have hnd_new : ((u :: rs) ++ path.tail.dropLast.reverse).Nodup :=
            List.nodup_append.mpr ⟨hrest_nd, List.nodup_reverse.mpr hmid_nd, fun a ha b hb hab => by
              subst hab
              exact hpath_int a (List.mem_reverse.mp hb) (hc'.2.2.1 a (List.mem_cons_of_mem z ha))⟩
          have hcap_new : cycleAdjPairs ((u :: rs) ++ path.tail.dropLast.reverse) =
              pathAdjPairs (u :: rs) ++ pathAdjPairs path.reverse := by
            simp only [cycleAdjPairs_cons, List.cons_append, List.append_assoc]
            rw [← hdecomp.2.2]
            have hlast_v' : (u :: rs).getLast? = some v := by
              rw [List.getLast?_eq_some_getLast (by simp), hlast_v]
            have hrh : path.reverse.head? = some v := by
              simpa [List.head?_reverse] using hpath.2.2.1
            exact pathAdjPairs_append (u :: rs) path.reverse v hlast_v' hrh
          refine ⟨⟨by rw [List.length_append, List.length_reverse]; omega, hnd_new,
            fun w hw => ?_, fun ab hab => ?_⟩, ?_⟩
          · rcases List.mem_append.mp hw with hw | hw
            · exact hverts w (hc'.2.2.1 w (List.mem_cons_of_mem z hw))
                (fun h => hz_not_rest (h ▸ hw))
            · exact hpath.2.2.2.1 w (hmid_sub w (List.mem_reverse.mp hw))
          · rw [hcap_new] at hab
            rcases List.mem_append.mp hab with hab | hab
            · exact (hedges_other ab.1 ab.2 (hrest_no_z ab hab).1 (hrest_no_z ab hab).2
                (hc'.2.2.2 ab (by
                  rw [hcap_old]
                  exact List.mem_cons_of_mem _ (List.mem_append_left _ hab)))).1
            · exact hpath.reverse.2.2.2.2 ab hab
          · rw [← hw']
            rw [cycleWeight_eq_foldl, cycleWeight_eq_foldl]
            rw [hcap_new, hcap_old, hlast_v, List.foldl_append, foldl_add_weight G.2.2,
              List.foldl_cons, Nat.zero_add, foldl_add_weight G'.2.2, List.foldl_append,
              List.foldl_cons, List.foldl_nil]
            change (pathWeight G.2.2 (u :: rs) + pathWeight G.2.2 path.reverse) % 4 =
              (edgeWeightOf G'.2.2 z u + (pathWeight G'.2.2 (u :: rs) +
                edgeWeightOf G'.2.2 v z)) % 4
            rw [hwt_rest, pathWeight_reverse, edgeWeightOf_comm G'.2.2 z u,
              edgeWeightOf_comm G'.2.2 v z]
            omega
        · -- `r0 = v`, so `last = u`!
          subst r0
          have hlast_u : (v :: rs).getLast (by simp) = u := hlast_nbr.resolve_right hlast_ne
          simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte]
          have hnd_new : ((v :: rs) ++ path.tail.dropLast).Nodup :=
            List.nodup_append.mpr ⟨hrest_nd, hmid_nd, fun a ha b hb hab => by
              subst hab
              exact hpath_int a hb (hc'.2.2.1 a (List.mem_cons_of_mem z ha))⟩
          have hcap_new : cycleAdjPairs ((v :: rs) ++ path.tail.dropLast) =
              pathAdjPairs (v :: rs) ++ pathAdjPairs path := by
            simp only [cycleAdjPairs_cons, List.cons_append, List.append_assoc]
            rw [← hdecomp.2.1]
            have hlast_u' : (v :: rs).getLast? = some u := by
              rw [List.getLast?_eq_some_getLast (by simp), hlast_u]
            exact pathAdjPairs_append (v :: rs) path u hlast_u' hpath.2.1
          refine ⟨⟨by rw [List.length_append]; omega, hnd_new,
            fun w hw => ?_, fun ab hab => ?_⟩, ?_⟩
          · rcases List.mem_append.mp hw with hw | hw
            · exact hverts w (hc'.2.2.1 w (List.mem_cons_of_mem z hw))
                (fun h => hz_not_rest (h ▸ hw))
            · exact hpath.2.2.2.1 w (hmid_sub w hw)
          · rw [hcap_new] at hab
            rcases List.mem_append.mp hab with hab | hab
            · exact (hedges_other ab.1 ab.2 (hrest_no_z ab hab).1 (hrest_no_z ab hab).2
                (hc'.2.2.2 ab (by
                  rw [hcap_old]
                  exact List.mem_cons_of_mem _ (List.mem_append_left _ hab)))).1
            · exact hpath.2.2.2.2 ab hab
          · rw [← hw']
            rw [cycleWeight_eq_foldl, cycleWeight_eq_foldl]
            rw [hcap_new, hcap_old, hlast_u, List.foldl_append, foldl_add_weight G.2.2,
              List.foldl_cons, Nat.zero_add, foldl_add_weight G'.2.2, List.foldl_append,
              List.foldl_cons, List.foldl_nil]
            change (pathWeight G.2.2 (v :: rs) + pathWeight G.2.2 path) % 4 =
              (edgeWeightOf G'.2.2 z v + (pathWeight G'.2.2 (v :: rs) +
                edgeWeightOf G'.2.2 u z)) % 4
            rw [hwt_rest]
            omega
  · have hcond : (!c.contains z) = true := by simp [hz_in]
    simp only [hcond, ↓reduceIte]
    have hno_z : ∀ ab ∈ cycleAdjPairs c, ab.1 ≠ z ∧ ab.2 ≠ z := by
      intro ab hab
      cases hc_eq : c with
      | nil => simp [hc_eq] at hab
      | cons a r =>
        rw [hc_eq] at hab hz_in
        obtain ⟨h1, h2⟩ := hadj_mem _ ab hab
        simp only [List.mem_append, List.mem_singleton] at h1 h2
        have h1' : ab.1 ∈ a :: r := h1.elim id (fun h => h ▸ List.mem_cons_self)
        have h2' : ab.2 ∈ a :: r := h2.elim id (fun h => h ▸ List.mem_cons_self)
        exact ⟨fun h => hz_in (h ▸ h1'), fun h => hz_in (h ▸ h2')⟩
    refine ⟨⟨hc.1, hc.2.1, fun w hw => hverts w (hc.2.2.1 w hw) (fun h => hz_in (h ▸ hw)),
      fun ab hab => (hedges_other ab.1 ab.2 (hno_z ab hab).1 (hno_z ab hab).2
        (hc.2.2.2 ab hab)).1⟩, ?_⟩
    apply congrArg (· % 4)
    rw [cycleWeight_eq_foldl]
    have hf : ∀ l : List (ℕ × ℕ),
        (∀ ab ∈ l, edgeWeightOf G.2.2 ab.1 ab.2 = edgeWeightOf G'.2.2 ab.1 ab.2) →
        l.foldl (fun acc pq => acc + edgeWeightOf G.2.2 pq.1 pq.2) 0 =
          l.foldl (fun acc pq => acc + edgeWeightOf G'.2.2 pq.1 pq.2) 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x r ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_weight G.2.2, foldl_add_weight G'.2.2, hl x (by simp),
          ih (fun ab hab => hl ab (List.mem_cons_of_mem x hab))]
    exact hf _ fun ab hab =>
      (hedges_other ab.1 ab.2 (hno_z ab hab).1 (hno_z ab hab).2 (hc.2.2.2 ab hab)).2


theorem computableInPolyTime_liftStep :
    ComputableInPolyTime (fun p : List ℕ × LiftEntry => liftStep p.1 p.2)
      (encPair (encList encNat) encLiftEntry) (encList encNat) := by
  let encIn := encPair (encList encNat) encLiftEntry
  have hc : ComputableInPolyTime (fun p : List ℕ × LiftEntry => p.1) encIn (encList encNat) :=
    fst _ _
  have hu : ComputableInPolyTime (fun p : List ℕ × LiftEntry => p.2.1) encIn encNat :=
    (fst encNat _).comp (snd _ _)
  have hzOpt : ComputableInPolyTime (fun p : List ℕ × LiftEntry => p.2.2.1) encIn
      (encOption encNat) :=
    (fst (encOption encNat) _).comp ((snd encNat _).comp (snd _ _))
  have hv : ComputableInPolyTime (fun p : List ℕ × LiftEntry => p.2.2.2.1) encIn encNat :=
    (fst encNat (encList encNat)).comp
      ((snd (encOption encNat) _).comp ((snd encNat _).comp (snd _ _)))
  have hpath : ComputableInPolyTime (fun p : List ℕ × LiftEntry => p.2.2.2.2) encIn
      (encList encNat) :=
    (snd encNat (encList encNat)).comp
      ((snd (encOption encNat) _).comp ((snd encNat _).comp (snd _ _)))
  have hdropLast {α : Type} {encA : α ↪ List Bool} {g : α → List ℕ}
      (hg : ComputableInPolyTime g encA (encList encNat)) :
      ComputableInPolyTime (fun x => (g x).dropLast) encA (encList encNat) := by
    have h1 := listTakeWithInput hg (unary_sub' ((length_list encNat).comp hg) (const 1))
    convert h1 using 1; funext x; simp [List.dropLast_eq_take]
  have hmid : ComputableInPolyTime (fun p : List ℕ × LiftEntry => p.2.2.2.2.tail.dropLast)
      encIn (encList encNat) :=
    hdropLast ((listTail encNat).comp hpath)
  have hmidRev : ComputableInPolyTime
      (fun p : List ℕ × LiftEntry => p.2.2.2.2.tail.dropLast.reverse) encIn (encList encNat) :=
    (listReverse encNat).comp hmid
  have hheadEq {α : Type} {encA : α ↪ List Bool} {gl : α → List ℕ} {gx : α → ℕ}
      (hgl : ComputableInPolyTime gl encA (encList encNat))
      (hgx : ComputableInPolyTime gx encA encNat) :
      ComputableInPolyTime (fun x => (gl x).head? == some (gx x)) encA encBool := by
    have h1 := optionElimWithInput (body := fun a h => h == gx a)
      ((head? encNat).comp hgl) (const false) ((snd _ _).beq (hgx.comp (fst _ _)))
    convert h1 using 1; funext x; dsimp only [Function.comp_def]; cases (gl x).head? <;> rfl
  have hlastEq {α : Type} {encA : α ↪ List Bool} {gl : α → List ℕ} {gx : α → ℕ}
      (hgl : ComputableInPolyTime gl encA (encList encNat))
      (hgx : ComputableInPolyTime gx encA encNat) :
      ComputableInPolyTime (fun x => (gl x).getLast? == some (gx x)) encA encBool := by
    have h1 := hheadEq ((listReverse encNat).comp hgl) hgx
    convert h1 using 1; funext x; simp [List.head?_reverse]
  -- Branch 1: `zOpt = none`
  have hnone : ComputableInPolyTime
      (fun p : List ℕ × LiftEntry =>
        if !p.1.contains p.2.1 || !p.1.contains p.2.2.2.1 then p.1
        else
          let c' := rotateTo p.2.1 p.1
          match c' with
          | [] => p.1
          | _ :: rest =>
            if rest.head? == some p.2.2.2.1 then p.2.2.2.2 ++ rest.tail
            else if rest.getLast? == some p.2.2.2.1 then c' ++ p.2.2.2.2.tail.dropLast.reverse
            else p.1) encIn (encList encNat) := by
    have hcond := bool_or' (bool_not.comp (contains hc hu)) (bool_not.comp (contains hc hv))
    have hc' := computableInPolyTime_rotateTo.comp (hu.prod hc)
    have hrest : ComputableInPolyTime (fun p : List ℕ × LiftEntry => (rotateTo p.2.1 p.1).tail)
        encIn (encList encNat) :=
      (listTail encNat).comp hc'
    have hrestTail : ComputableInPolyTime
        (fun p : List ℕ × LiftEntry => (rotateTo p.2.1 p.1).tail.tail) encIn (encList encNat) :=
      (listTail encNat).comp hrest
    have hbr := (hheadEq hrest hv).ite
      ((listAppend encNat).comp (hpath.prod hrestTail))
      ((hlastEq hrest hv).ite ((listAppend encNat).comp (hc'.prod hmidRev)) hc)
    have hmatch : ComputableInPolyTime
        (fun p : List ℕ × LiftEntry =>
          let c' := rotateTo p.2.1 p.1
          match c' with
          | [] => p.1
          | _ :: rest =>
            if rest.head? == some p.2.2.2.1 then p.2.2.2.2 ++ rest.tail
            else if rest.getLast? == some p.2.2.2.1 then c' ++ p.2.2.2.2.tail.dropLast.reverse
            else p.1) encIn (encList encNat) := by
      have h1 := (((length_list encNat).comp hc').beq (const 0)).ite hc hbr
      convert h1 using 1; funext p; cases h : rotateTo p.2.1 p.1 <;> simp [h]
    exact hcond.ite hc hmatch
  -- Branch 2: `zOpt = some z`
  have hsome : ComputableInPolyTime
      (fun q : (List ℕ × LiftEntry) × ℕ =>
        if !q.1.1.contains q.2 then q.1.1
        else
          let c' := rotateTo q.2 q.1.1
          match c' with
          | [] => q.1.1
          | _ :: rest =>
            if rest.head? == some q.1.2.2.2.1 then rest ++ q.1.2.2.2.2.tail.dropLast
            else if rest.head? == some q.1.2.1 then rest ++ q.1.2.2.2.2.tail.dropLast.reverse
            else q.1.1) (encPair encIn encNat) (encList encNat) := by
    have q1 := fst encIn encNat
    have qZ := snd encIn encNat
    have qC := hc.comp q1
    have qU := hu.comp q1
    have qV := hv.comp q1
    have qMid := hmid.comp q1
    have qMidRev := hmidRev.comp q1
    have hcond := bool_not.comp (contains qC qZ)
    have qc' := computableInPolyTime_rotateTo.comp (qZ.prod qC)
    have qrest : ComputableInPolyTime
        (fun q : (List ℕ × LiftEntry) × ℕ => (rotateTo q.2 q.1.1).tail)
        (encPair encIn encNat) (encList encNat) :=
      (listTail encNat).comp qc'
    have hbr := (hheadEq qrest qV).ite
      ((listAppend encNat).comp (qrest.prod qMid))
      ((hheadEq qrest qU).ite ((listAppend encNat).comp (qrest.prod qMidRev)) qC)
    have hmatch : ComputableInPolyTime
        (fun q : (List ℕ × LiftEntry) × ℕ =>
          let c' := rotateTo q.2 q.1.1
          match c' with
          | [] => q.1.1
          | _ :: rest =>
            if rest.head? == some q.1.2.2.2.1 then rest ++ q.1.2.2.2.2.tail.dropLast
            else if rest.head? == some q.1.2.1 then rest ++ q.1.2.2.2.2.tail.dropLast.reverse
            else q.1.1) (encPair encIn encNat) (encList encNat) := by
      have h1 := (((length_list encNat).comp qc').beq (const 0)).ite qC hbr
      convert h1 using 1; funext q; cases h : rotateTo q.2 q.1.1 <;> simp [h]
    exact hcond.ite qC hmatch
  have hall := optionElimWithInput
    (body := fun p z =>
      if !p.1.contains z then p.1
      else
        let c' := rotateTo z p.1
        match c' with
        | [] => p.1
        | _ :: rest =>
          if rest.head? == some p.2.2.2.1 then rest ++ p.2.2.2.2.tail.dropLast
          else if rest.head? == some p.2.1 then rest ++ p.2.2.2.2.tail.dropLast.reverse
          else p.1)
    hzOpt hnone hsome
  convert hall using 1; funext p; unfold liftStep; cases p.2.2.1 <;> rfl

/-- Length and vertex-membership bounds for `liftStep c e`. -/
theorem liftStep_length_and_mem (c : List ℕ) (e : LiftEntry) :
    (liftStep c e).length ≤ c.length + e.2.2.2.length ∧
      ∀ v ∈ liftStep c e, v ∈ c ∨ v ∈ e.2.2.2 := by
  have hmid_len : e.2.2.2.tail.dropLast.length ≤ e.2.2.2.length :=
    List.length_dropLast.trans_le (by rw [List.length_tail]; omega)
  have hmid_mem : ∀ v ∈ e.2.2.2.tail.dropLast, v ∈ e.2.2.2 := fun v hv =>
    List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
  unfold liftStep
  cases hz : e.2.1 with
  | none =>
    dsimp only
    split_ifs
    · exact ⟨by omega, fun v hv => Or.inl hv⟩
    · cases hr : rotateTo e.1 c with
      | nil => dsimp only; exact ⟨Nat.le_add_right _ _, fun v hv => Or.inl hv⟩
      | cons a rest =>
        have hrl : rest.length + 1 = c.length := by
          have := length_rotateTo e.1 c; rw [hr, List.length_cons] at this; exact this
        have hrm : ∀ v ∈ rest, v ∈ c := fun v hv =>
          mem_rotateTo_iff.mp (by rw [hr]; simp [hv])
        dsimp only
        split_ifs
        · refine ⟨by rw [List.length_append, List.length_tail]; omega, fun v hv => ?_⟩
          rcases List.mem_append.mp hv with hv | hv
          · exact Or.inr hv
          · exact Or.inl (hrm v (List.mem_of_mem_tail hv))
        · refine ⟨by rw [List.length_append, List.length_cons, List.length_reverse]; omega,
            fun v hv => ?_⟩
          rcases List.mem_append.mp hv with hv | hv
          · exact Or.inl (mem_rotateTo_iff.mp (by rw [hr]; exact hv))
          · exact Or.inr (hmid_mem v (List.mem_reverse.mp hv))
        · exact ⟨by omega, fun v hv => Or.inl hv⟩
  | some z =>
    dsimp only
    split_ifs
    · exact ⟨by omega, fun v hv => Or.inl hv⟩
    · cases hr : rotateTo z c with
      | nil => dsimp only; exact ⟨Nat.le_add_right _ _, fun v hv => Or.inl hv⟩
      | cons a rest =>
        have hrl : rest.length + 1 = c.length := by
          have := length_rotateTo z c; rw [hr, List.length_cons] at this; exact this
        have hrm : ∀ v ∈ rest, v ∈ c := fun v hv =>
          mem_rotateTo_iff.mp (by rw [hr]; simp [hv])
        dsimp only
        split_ifs
        · refine ⟨by rw [List.length_append]; omega, fun v hv => ?_⟩
          rcases List.mem_append.mp hv with hv | hv
          · exact Or.inl (hrm v hv)
          · exact Or.inr (hmid_mem v hv)
        · refine ⟨by rw [List.length_append, List.length_reverse]; omega, fun v hv => ?_⟩
          rcases List.mem_append.mp hv with hv | hv
          · exact Or.inl (hrm v hv)
          · exact Or.inr (hmid_mem v (List.mem_reverse.mp hv))
        · exact ⟨by omega, fun v hv => Or.inl hv⟩

end Papers.arxiv_2503_17114
