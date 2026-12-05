module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.Defs
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Weighted Treedepth on Paths (`thm:td-path`)

This module formalizes the dynamic programming characterization and polynomial-time decidability
of Weighted Treedepth on paths (Section 2.1, `main.tex:378-399`). The companion module
`Papers.arxiv_2510_18584.PathsWordRAM` implements the `O(|P|^3)` WordRAM algorithm.

## Main definitions

* `Papers.arxiv_2510_18584.pathGraph`: the path graph on `Fin n`.
* `Papers.arxiv_2510_18584.pathDP`, `Papers.arxiv_2510_18584.pathOptRoot`: dynamic programming
  value and minimizing root offset on subpaths `P_{[i, i + len - 1]}`.
* `Papers.arxiv_2510_18584.pathOptDecomp`, `Papers.arxiv_2510_18584.pathOptParent`: optimal
  treedepth decomposition `ForestOrder (Fin n)` and its parent-pointer representation.
* `Papers.arxiv_2510_18584.WeightedPathInstance`,
  `Papers.arxiv_2510_18584.WeightedPathTreedepth`: decision problem for weighted treedepth on
  paths with binary weights.

## Main results

* `Papers.arxiv_2510_18584.weightedTreedepth_pathGraph_eq_pathDP`: exact DP characterization
  `weightedTreedepth (pathGraph len) (fun j => w (i + j.1)) = pathDP w i len`.
* `Papers.arxiv_2510_18584.pathOptDecomp_isOptimal`: `pathOptDecomp w 0 n` is an optimal
  treedepth decomposition of `(pathGraph n, w)` whose forest order is determined by `pathOptParent`.
* `Papers.arxiv_2510_18584.WeightedPathTreedepth_mem_P`:
  `WeightedPathTreedepth ∈ Cslib.Complexity.P encWeightedPathInstance`.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Path graphs and dynamic programming recurrence -/

/-- The path graph `P_n` on `Fin n` with edges between consecutive indices. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

theorem pathGraph_adj {n : ℕ} {u v : Fin n} :
    (pathGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by rfl

theorem pathGraph_connected {n : ℕ} (hn : 0 < n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hreach_zero : ∀ (k : ℕ) (hk : k < n), (pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (Adj.reachable ?_)
      exact Or.inl rfl
  exact (hreach_zero u.1 u.2).symm.trans (hreach_zero v.1 v.2)

/-- Minimizer `(minVal, argmin)` of `f` over `{0, …, len - 1}`, breaking ties toward the smallest
index. Returns `(0, 0)` for `len = 0`. -/
def bestSplit (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
    (List.range m).foldl
      (fun acc k => if f (k + 1) < acc.1 then (f (k + 1), k + 1) else acc)
      (f 0, 0)

private theorem bestSplit_foldl_spec (f : ℕ → ℕ) (m : ℕ) :
    let res := (List.range m).foldl
      (fun acc k => if f (k + 1) < acc.1 then (f (k + 1), k + 1) else acc)
      (f 0, 0)
    res.2 ≤ m ∧ res.1 = f res.2 ∧ ∀ d ≤ m, res.1 ≤ f d := by
  induction m with
  | zero =>
    refine ⟨le_rfl, rfl, fun d hd => ?_⟩
    have : d = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h2, h1, hmin⟩ := ih
    split_ifs with hlt
    · refine ⟨le_rfl, rfl, fun d hd => ?_⟩
      by_cases hdm : d ≤ m
      · exact (Nat.le_of_lt hlt).trans (hmin d hdm)
      · have : d = m + 1 := by omega
        subst this; exact le_rfl
    · refine ⟨by omega, h1, fun d hd => ?_⟩
      by_cases hdm : d ≤ m
      · exact hmin d hdm
      · have : d = m + 1 := by omega
        subst this; omega

theorem bestSplit_snd_lt {f : ℕ → ℕ} {m : ℕ} : (bestSplit f (m + 1)).2 < m + 1 :=
  Nat.lt_succ_of_le (bestSplit_foldl_spec f m).1

theorem bestSplit_fst_eq {f : ℕ → ℕ} {m : ℕ} :
    (bestSplit f (m + 1)).1 = f (bestSplit f (m + 1)).2 :=
  (bestSplit_foldl_spec f m).2.1

theorem bestSplit_fst_le {f : ℕ → ℕ} {m d : ℕ} (hd : d < m + 1) :
    (bestSplit f (m + 1)).1 ≤ f d :=
  (bestSplit_foldl_spec f m).2.2 d (Nat.lt_succ_iff.mp hd)

/-- Joint DP recursion computing `(wtd(P_{[i, i + len - 1]}), optRootOffset)` by strong recursion
on subpath length `len`. -/
def pathDPRec (w : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | m + 1, i =>
    bestSplit (fun d =>
      if d < m + 1 then
        w (i + d) + max (pathDPRec w d i).1 (pathDPRec w (m - d) (i + d + 1)).1
      else 0) (m + 1)
termination_by len _ => len

/-- Dynamic programming value for the subpath `P_{[i, i + len - 1]}` (`main.tex:392-393`). -/
def pathDP (w : ℕ → ℕ) (i len : ℕ) : ℕ :=
  (pathDPRec w len i).1

/-- Optimal root offset `d < len` for the subpath `P_{[i, i + len - 1]}` (`main.tex:396`). -/
def pathOptRoot (w : ℕ → ℕ) (i len : ℕ) : ℕ :=
  (pathDPRec w len i).2

theorem pathDP_zero (w : ℕ → ℕ) (i : ℕ) : pathDP w i 0 = 0 := by
  simp [pathDP, pathDPRec]

theorem pathDP_succ_eq_bestSplit (w : ℕ → ℕ) (i m : ℕ) :
    pathDPRec w (m + 1) i =
      bestSplit (fun d =>
        if d < m + 1 then w (i + d) + max (pathDP w i d) (pathDP w (i + d + 1) (m - d))
        else 0) (m + 1) := by
  rw [pathDPRec]; rfl

theorem pathOptRoot_lt {w : ℕ → ℕ} {i len : ℕ} (hlen : 0 < len) :
    pathOptRoot w i len < len := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  simp only [pathOptRoot, pathDP_succ_eq_bestSplit]
  exact bestSplit_snd_lt

theorem pathDP_eq_at_root {w : ℕ → ℕ} {i len : ℕ} (hlen : 0 < len) :
    pathDP w i len =
      w (i + pathOptRoot w i len) +
        max (pathDP w i (pathOptRoot w i len))
            (pathDP w (i + pathOptRoot w i len + 1) (len - 1 - pathOptRoot w i len)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  have hr : pathOptRoot w i (m + 1) < m + 1 := pathOptRoot_lt hlen
  change (pathDPRec w (m + 1) i).1 = _
  rw [pathDP_succ_eq_bestSplit]
  have h1 := bestSplit_fst_eq (m := m) (f := fun d =>
    if d < m + 1 then w (i + d) + max (pathDP w i d) (pathDP w (i + d + 1) (m - d)) else 0)
  rw [h1]
  have hr' : (bestSplit (fun d =>
      if d < m + 1 then w (i + d) + max (pathDP w i d) (pathDP w (i + d + 1) (m - d))
      else 0) (m + 1)).2 = pathOptRoot w i (m + 1) := by
    simp [pathOptRoot, pathDP_succ_eq_bestSplit]
  rw [hr']
  simp [hr]

theorem pathDP_le_split {w : ℕ → ℕ} {i len d : ℕ} (hd : d < len) :
    pathDP w i len ≤ w (i + d) + max (pathDP w i d) (pathDP w (i + d + 1) (len - 1 - d)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0)
  change (pathDPRec w (m + 1) i).1 ≤ _
  rw [pathDP_succ_eq_bestSplit]
  have hle := bestSplit_fst_le (m := m) (f := fun d =>
    if d < m + 1 then w (i + d) + max (pathDP w i d) (pathDP w (i + d + 1) (m - d)) else 0) hd
  simpa [hd] using hle

theorem pathDP_le_sum (w : ℕ → ℕ) (i len : ℕ) :
    pathDP w i len ≤ ∑ j : Fin len, w (i + j.1) := by
  induction len using Nat.strong_induction_on generalizing i with
  | ind len ih =>
    cases len with
    | zero => simp [pathDP_zero]
    | succ m =>
      have hle := pathDP_le_split (w := w) (i := i) (len := m + 1) (d := 0) (Nat.zero_lt_succ m)
      rw [pathDP_zero, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)] at hle
      have hih := ih m (Nat.lt_succ_self m) (i + 1)
      have hsum : ∑ j : Fin (m + 1), w (i + j.1) = w i + ∑ j : Fin m, w (i + 1 + j.1) := by
        rw [Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_succ]; congr 1; omega
      rw [hsum]
      exact hle.trans (Nat.add_le_add_left hih (w i))

/-! ### Optimal treedepth decomposition and parent pointers -/

/-- Optimal treedepth decomposition of `pathGraph len` for weights `j ↦ w (i + j.1)`, built
recursively by placing `pathOptRoot w i len` at the root and combining the left and right
subpath decompositions in parallel. -/
def pathOptDecomp (w : ℕ → ℕ) (i : ℕ) : (len : ℕ) → ForestOrder (Fin len)
  | 0 => ForestOrder.ofEquivFin (Equiv.refl (Fin 0))
  | m + 1 =>
    let r := pathOptRoot w i (m + 1)
    have hr : r < m + 1 := pathOptRoot_lt (Nat.zero_lt_succ m)
    let TL := pathOptDecomp w i r
    let TR := pathOptDecomp w (i + r + 1) (m - r)
    let side : {x : Fin (m + 1) // x ≠ ⟨r, hr⟩} → Bool := fun x => decide (x.1.1 < r)
    let Ts : (b : Bool) → ForestOrder {x : {x : Fin (m + 1) // x ≠ ⟨r, hr⟩} // side x = b}
      | true =>
        TL.comap ⟨fun x => ⟨x.1.1.1, of_decide_eq_true x.2⟩, fun a b h => by
          apply Subtype.ext; apply Subtype.ext; exact Fin.ext (Fin.mk.inj h)⟩
      | false =>
        TR.comap ⟨fun x => ⟨x.1.1.1 - (r + 1), by
          have hge : ¬ x.1.1.1 < r := by
            have := x.2; simp only [side, decide_eq_false_iff_not] at this; exact this
          have hne : x.1.1.1 ≠ r := fun h => x.1.2 (Fin.ext h)
          omega⟩, fun a b h => by
          have hgeA : ¬ a.1.1.1 < r := by
            have := a.2; simp only [side, decide_eq_false_iff_not] at this; exact this
          have hneA : a.1.1.1 ≠ r := fun h => a.1.2 (Fin.ext h)
          have hgeB : ¬ b.1.1.1 < r := by
            have := b.2; simp only [side, decide_eq_false_iff_not] at this; exact this
          have hneB : b.1.1.1 ≠ r := fun h => b.1.2 (Fin.ext h)
          have hv : a.1.1.1 - (r + 1) = b.1.1.1 - (r + 1) := Fin.mk.inj h
          apply Subtype.ext; apply Subtype.ext; exact Fin.ext (by omega)⟩
    prependRoot ⟨r, hr⟩ (disjointUnionForestOrder side Ts)
termination_by len => len

theorem isTreedepthDecomposition_pathOptDecomp (w : ℕ → ℕ) (i len : ℕ) :
    IsTreedepthDecomposition (pathGraph len) (pathOptDecomp w i len) := by
  induction len using Nat.strong_induction_on generalizing i with
  | ind len ih =>
    cases len with
    | zero => rw [isTreedepthDecomposition_iff]; intro u; exact Fin.elim0 u
    | succ m =>
      rw [pathOptDecomp]
      set r := pathOptRoot w i (m + 1)
      have hr : r < m + 1 := pathOptRoot_lt (Nat.zero_lt_succ m)
      apply isTreedepthDecomposition_prependRoot (⟨r, hr⟩ : Fin (m + 1))
      rw [isTreedepthDecomposition_iff]
      intro u v hadj
      change (pathGraph (m + 1)).Adj u.1 v.1 at hadj
      rw [pathGraph_adj] at hadj
      have hneU : u.1.1 ≠ r := fun h => u.2 (Fin.ext h)
      have hneV : v.1.1 ≠ r := fun h => v.2 (Fin.ext h)
      rw [disjointUnionForestOrder_le, disjointUnionForestOrder_le]
      by_cases hu : u.1.1 < r
      · have hv : v.1.1 < r := by omega
        have hlt : (pathGraph r).Adj ⟨u.1.1, hu⟩ ⟨v.1.1, hv⟩ := hadj
        rcases (isTreedepthDecomposition_iff.mp (ih r hr i)) hlt with h | h
        · exact Or.inl ⟨true, decide_eq_true hu, decide_eq_true hv,
            (ForestOrder.comap_le _ _).mpr h⟩
        · exact Or.inr ⟨true, decide_eq_true hv, decide_eq_true hu,
            (ForestOrder.comap_le _ _).mpr h⟩
      · have hv : ¬ v.1.1 < r := by omega
        have hrt : (pathGraph (m - r)).Adj
            ⟨u.1.1 - (r + 1), by omega⟩ ⟨v.1.1 - (r + 1), by omega⟩ := by
          rw [pathGraph_adj]; dsimp only; omega
        rcases (isTreedepthDecomposition_iff.mp (ih (m - r) (by omega) (i + r + 1))) hrt with h | h
        · exact Or.inl ⟨false, decide_eq_false hu, decide_eq_false hv,
            (ForestOrder.comap_le _ _).mpr h⟩
        · exact Or.inr ⟨false, decide_eq_false hv, decide_eq_false hu,
            (ForestOrder.comap_le _ _).mpr h⟩

theorem weightedDepth_pathOptDecomp (w : ℕ → ℕ) (i len : ℕ) :
    weightedDepth (pathOptDecomp w i len) (fun j => w (i + j.1)) = pathDP w i len := by
  induction len using Nat.strong_induction_on generalizing i with
  | ind len ih =>
    cases len with
    | zero =>
      rw [pathDP_zero, weightedDepth_of_isEmpty]
    | succ m =>
      rw [pathOptDecomp, weightedDepth_prependRoot, weightedDepth_disjointUnionForestOrder]
      set r := pathOptRoot w i (m + 1)
      have hr : r < m + 1 := pathOptRoot_lt (Nat.zero_lt_succ m)
      rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
        Finset.sup_insert, Finset.sup_singleton, pathDP_eq_at_root (Nat.zero_lt_succ m)]
      change w (i + r) + max _ _ = w (i + r) + max _ _
      congr 1; congr 1
      · let eL : {x : {x : Fin (m + 1) // x ≠ ⟨r, hr⟩} // decide (x.1.1 < r) = true} ≃ Fin r :=
          { toFun := fun x => ⟨x.1.1.1, of_decide_eq_true x.2⟩
            invFun := fun j => ⟨⟨⟨j.1, by omega⟩, fun h => by
              have := j.2; have := Fin.mk.inj h; omega⟩, decide_eq_true j.2⟩
            left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; exact Fin.ext rfl
            right_inv := fun j => Fin.ext rfl }
        have h := weightedDepth_comap_eq (pathOptDecomp w i r) (fun j => w (i + j.1)) eL
        rw [ih r hr i] at h
        exact h
      · let eR : {x : {x : Fin (m + 1) // x ≠ ⟨r, hr⟩} // decide (x.1.1 < r) = false} ≃
            Fin (m - r) :=
          { toFun := fun x => ⟨x.1.1.1 - (r + 1), by
              have hge : ¬ x.1.1.1 < r := by
                have := x.2; simp only [decide_eq_false_iff_not] at this; exact this
              have hne : x.1.1.1 ≠ r := fun h => x.1.2 (Fin.ext h)
              omega⟩
            invFun := fun j => ⟨⟨⟨r + 1 + j.1, by omega⟩, fun h => by
              have := j.2; have := Fin.mk.inj h; omega⟩,
              decide_eq_false (by intro hlt; change r + 1 + j.1 < r at hlt; omega)⟩
            left_inv := fun x => by
              have hge : ¬ x.1.1.1 < r := by
                have := x.2; simp only [decide_eq_false_iff_not] at this; exact this
              have hne : x.1.1.1 ≠ r := fun h => x.1.2 (Fin.ext h)
              apply Subtype.ext; apply Subtype.ext; apply Fin.ext; dsimp only; omega
            right_inv := fun j => by apply Fin.ext; dsimp only; omega }
        have h := weightedDepth_comap_eq (pathOptDecomp w (i + r + 1) (m - r))
          (fun j => w (i + r + 1 + j.1)) eR
        rw [ih (m - r) (by omega) (i + r + 1)] at h
        have hsub : m + 1 - 1 - pathOptRoot w i (m + 1) = m - r := by omega
        rw [hsub]
        convert h using 2
        funext x
        have hge : ¬ x.1.1.1 < r := by
          have := x.2; simp only [decide_eq_false_iff_not] at this; exact this
        have hne : x.1.1.1 ≠ r := fun h => x.1.2 (Fin.ext h)
        change w (i + x.1.1.1) = w (i + r + 1 + (x.1.1.1 - (r + 1)))
        congr 1; omega

/-- **Exact DP characterization for weighted paths** (`main.tex:392-393`):
`weightedTreedepth (pathGraph len) (fun j => w (i + j.1)) = pathDP w i len`. -/
theorem weightedTreedepth_pathGraph_eq_pathDP (w : ℕ → ℕ) (i len : ℕ) :
    weightedTreedepth (pathGraph len) (fun j => w (i + j.1)) = pathDP w i len := by
  apply le_antisymm
  · rw [← weightedDepth_pathOptDecomp w i len]
    exact weightedTreedepth_le_of_decomp (isTreedepthDecomposition_pathOptDecomp w i len)
  · induction len using Nat.strong_induction_on generalizing i with
    | ind len ih =>
      cases len with
      | zero => rw [pathDP_zero]; exact Nat.zero_le _
      | succ m =>
        obtain ⟨r, hr_eq⟩ := weightedTreedepth_eq_min_delete_of_connected
          (pathGraph_connected (Nat.zero_lt_succ m)) (fun j => w (i + j.1))
        rw [hr_eq]
        let side : {x : Fin (m + 1) // x ≠ r} → Bool := fun x => decide (x.1.1 < r.1)
        have hsep : ∀ ⦃u v : {x : Fin (m + 1) // x ≠ r}⦄,
            ((pathGraph (m + 1)).induce {x | x ≠ r}).Adj u v → side u = side v := by
          intro u v hadj
          change (pathGraph (m + 1)).Adj u.1 v.1 at hadj
          rw [pathGraph_adj] at hadj
          have hneU : u.1.1 ≠ r.1 := fun h => u.2 (Fin.ext h)
          have hneV : v.1.1 ≠ r.1 := fun h => v.2 (Fin.ext h)
          by_cases hu : u.1.1 < r.1
          · have hv : v.1.1 < r.1 := by omega
            simp only [side, decide_eq_true hu, decide_eq_true hv]
          · have hv : ¬ v.1.1 < r.1 := by omega
            simp only [side, decide_eq_false hu, decide_eq_false hv]
        rw [weightedTreedepth_eq_sup_of_no_cross_edges _ _ side hsep]
        rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
          Finset.sup_insert, Finset.sup_singleton]
        have hL : pathDP w i r.1 ≤
            weightedTreedepth (((pathGraph (m + 1)).induce {x | x ≠ r}).induce {v | side v = true})
              (((fun j : Fin (m + 1) => w (i + j.1)) ∘ Subtype.val) ∘ Subtype.val) := by
          let eL : (((pathGraph (m + 1)).induce {x | x ≠ r}).induce {v | side v = true}) ≃g
              pathGraph r.1 :=
            { toFun := fun x => ⟨x.1.1.1, of_decide_eq_true x.2⟩
              invFun := fun j => ⟨⟨⟨j.1, by omega⟩, fun h => by
                have := j.2; have := Fin.mk.inj h; omega⟩, decide_eq_true j.2⟩
              left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; exact Fin.ext rfl
              right_inv := fun j => Fin.ext rfl
              map_rel_iff' := fun {a b} => Iff.rfl }
          have hiso := weightedTreedepth_iso_eq eL
            (wG := (((fun j : Fin (m + 1) => w (i + j.1)) ∘ Subtype.val) ∘ Subtype.val))
            (wH := fun j => w (i + j.1)) (fun _ => rfl)
          have hih := ih r.1 r.2 i
          rw [← hiso] at hih
          exact hih
        have hR : pathDP w (i + r.1 + 1) (m - r.1) ≤
            weightedTreedepth (((pathGraph (m + 1)).induce {x | x ≠ r}).induce {v | side v = false})
              (((fun j : Fin (m + 1) => w (i + j.1)) ∘ Subtype.val) ∘ Subtype.val) := by
          let eR : (((pathGraph (m + 1)).induce {x | x ≠ r}).induce {v | side v = false}) ≃g
              pathGraph (m - r.1) :=
            { toFun := fun x => ⟨x.1.1.1 - (r.1 + 1), by
                have hge : ¬ x.1.1.1 < r.1 := by
                  have := x.2; simp only [side, decide_eq_false_iff_not] at this; exact this
                have hne : x.1.1.1 ≠ r.1 := fun h => x.1.2 (Fin.ext h)
                omega⟩
              invFun := fun j => ⟨⟨⟨r.1 + 1 + j.1, by omega⟩, fun h => by
                have := j.2; have := Fin.mk.inj h; omega⟩,
                decide_eq_false (by intro hlt; change r.1 + 1 + j.1 < r.1 at hlt; omega)⟩
              left_inv := fun x => by
                have hge : ¬ x.1.1.1 < r.1 := by
                  have := x.2; simp only [side, decide_eq_false_iff_not] at this; exact this
                have hne : x.1.1.1 ≠ r.1 := fun h => x.1.2 (Fin.ext h)
                apply Subtype.ext; apply Subtype.ext; apply Fin.ext; dsimp only; omega
              right_inv := fun j => by apply Fin.ext; dsimp only; omega
              map_rel_iff' := fun {a b} => by
                have hgeA : ¬ a.1.1.1 < r.1 := by
                  have := a.2; simp only [side, decide_eq_false_iff_not] at this; exact this
                have hneA : a.1.1.1 ≠ r.1 := fun h => a.1.2 (Fin.ext h)
                have hgeB : ¬ b.1.1.1 < r.1 := by
                  have := b.2; simp only [side, decide_eq_false_iff_not] at this; exact this
                have hneB : b.1.1.1 ≠ r.1 := fun h => b.1.2 (Fin.ext h)
                change (a.1.1.1 - (r.1 + 1) + 1 = b.1.1.1 - (r.1 + 1) ∨
                  b.1.1.1 - (r.1 + 1) + 1 = a.1.1.1 - (r.1 + 1)) ↔
                  (a.1.1.1 + 1 = b.1.1.1 ∨ b.1.1.1 + 1 = a.1.1.1)
                omega }
          have hiso := weightedTreedepth_iso_eq eR
            (wG := (((fun j : Fin (m + 1) => w (i + j.1)) ∘ Subtype.val) ∘ Subtype.val))
            (wH := fun j => w (i + r.1 + 1 + j.1)) (fun x => by
              have hge : ¬ x.1.1.1 < r.1 := by
                have := x.2; simp only [side, decide_eq_false_iff_not] at this; exact this
              have hne : x.1.1.1 ≠ r.1 := fun h => x.1.2 (Fin.ext h)
              change w (i + r.1 + 1 + (x.1.1.1 - (r.1 + 1))) = w (i + x.1.1.1)
              congr 1; omega)
          have hih := ih (m - r.1) (by omega) (i + r.1 + 1)
          rw [← hiso] at hih
          exact hih
        have hstep := pathDP_le_split (w := w) (i := i) (len := m + 1) (d := r.1) r.2
        have hmax : max (pathDP w i r.1) (pathDP w (i + r.1 + 1) (m - r.1)) ≤
            max (weightedTreedepth _ _) (weightedTreedepth _ _) := max_le_max hL hR
        exact hstep.trans (Nat.add_le_add_left hmax _)

/-- Parent pointer of vertex `v` inside the optimal treedepth decomposition of `P_{[i, i+len-1]}`
when the enclosing parent is `par`. -/
def pathOptParentRec (w : ℕ → ℕ) (par : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => par
  | m + 1, i, v =>
    let r := pathOptRoot w i (m + 1)
    have hr_lt : r < m + 1 := pathOptRoot_lt (Nat.zero_lt_succ m)
    if v = i + r then par
    else if v < i + r then pathOptParentRec w (i + r) r i v
    else pathOptParentRec w (i + r) (m - r) (i + r + 1) v
termination_by len _ _ => len

/-- Parent pointer of vertex `v < n` in `pathOptDecomp w 0 n` (`n` denotes the root). -/
def pathOptParent (w : ℕ → ℕ) (n v : ℕ) : ℕ :=
  pathOptParentRec w n n 0 v

/-- The parent-pointer relation `u = pathOptParent w n v` generates `pathOptDecomp w 0 n`:
`u ≤ v` in `pathOptDecomp w 0 n` iff `u` reaches `v` by following `pathOptParent` links downward. -/
private theorem pathOptDecomp_le_iff_parentRec (w : ℕ → ℕ) (i len par : ℕ)
    (hpar : par < i ∨ i + len ≤ par) (u v : Fin len) :
    (pathOptDecomp w i len).le u v ↔
      Relation.ReflTransGen (fun a b => a < len ∧ b < len ∧
        pathOptParentRec w par len i (i + b) = i + a) u.1 v.1 := by
  induction len using Nat.strong_induction_on generalizing i par with
  | ind len ih =>
    cases len with
    | zero => exact Fin.elim0 u
    | succ m =>
      set r := pathOptRoot w i (m + 1)
      have hr : r < m + 1 := pathOptRoot_lt (Nat.zero_lt_succ m)
      have hroot_par : pathOptParentRec w par (m + 1) i (i + r) = par := by
        rw [pathOptParentRec]; simp [r]
      have hleft_par : ∀ x : ℕ, x < r →
          pathOptParentRec w par (m + 1) i (i + x) = pathOptParentRec w (i + r) r i (i + x) := by
        intro x hx
        rw [pathOptParentRec]
        have h1 : x ≠ r := by omega
        simp [r, h1, hx]
      have hright_par : ∀ x : ℕ, r < x → x < m + 1 →
          pathOptParentRec w par (m + 1) i (i + x) =
            pathOptParentRec w (i + r) (m - r) (i + r + 1) (i + x) := by
        intro x hx _
        rw [pathOptParentRec]
        have h1 : x ≠ r := by omega
        have h2 : ¬ x < r := by omega
        simp [r, h1, h2]
      have hdecomp_root : ∀ (l : ℕ) (hl : 0 < l) (st : ℕ) (y : Fin l),
          (pathOptDecomp w st l).le ⟨pathOptRoot w st l, pathOptRoot_lt hl⟩ y := by
        intro l hl st y
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
        rw [pathOptDecomp, prependRoot_le]; exact Or.inl rfl
      have hroot_gen : ∀ (l : ℕ) (hl : 0 < l) (st p : ℕ),
          pathOptParentRec w p l st (st + pathOptRoot w st l) = p := by
        intro l hl st p
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
        rw [pathOptParentRec]; simp
      have hreach_root : ∀ (x : ℕ) (hx : x < m + 1),
          Relation.ReflTransGen (fun a b => a < m + 1 ∧ b < m + 1 ∧
            pathOptParentRec w par (m + 1) i (i + b) = i + a) r x := by
        intro x hx
        by_cases hxr : x = r
        · subst hxr; exact Relation.ReflTransGen.refl
        · by_cases hxl : x < r
          · have hr_pos : 0 < r := by omega
            have hrr : pathOptRoot w i r < r := pathOptRoot_lt hr_pos
            have hbase := (ih r hr i (i + r) (Or.inr (by omega))
              ⟨pathOptRoot w i r, hrr⟩ ⟨x, hxl⟩).mp (hdecomp_root r hr_pos i ⟨x, hxl⟩)
            have hstep0 : pathOptParentRec w par (m + 1) i (i + pathOptRoot w i r) = i + r := by
              rw [hleft_par _ hrr]
              exact hroot_gen r hr_pos i (i + r)
            have hlift : Relation.ReflTransGen (fun a b => a < m + 1 ∧ b < m + 1 ∧
                pathOptParentRec w par (m + 1) i (i + b) = i + a) (pathOptRoot w i r) x := by
              refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hbase
              refine ⟨by omega, by omega, ?_⟩
              rw [hleft_par b hab.2.1]; exact hab.2.2
            exact Relation.ReflTransGen.head ⟨hr, by omega, hstep0⟩ hlift
          · have hxr' : r < x := by omega
            have hlenR : 0 < m - r := by omega
            have hrR : pathOptRoot w (i + r + 1) (m - r) < m - r := pathOptRoot_lt hlenR
            have hbase := (ih (m - r) (by omega) (i + r + 1) (i + r) (Or.inl (by omega))
              ⟨pathOptRoot w (i + r + 1) (m - r), hrR⟩ ⟨x - (r + 1), by omega⟩).mp
              (hdecomp_root (m - r) hlenR (i + r + 1) _)
            have hstep0 : pathOptParentRec w par (m + 1) i
                (i + (r + 1 + pathOptRoot w (i + r + 1) (m - r))) = i + r := by
              rw [hright_par _ (by omega) (by omega)]
              have heq : i + (r + 1 + pathOptRoot w (i + r + 1) (m - r)) =
                  (i + r + 1) + pathOptRoot w (i + r + 1) (m - r) := by omega
              rw [heq]
              exact hroot_gen (m - r) hlenR (i + r + 1) (i + r)
            have hlift : ∀ {a b : ℕ},
                Relation.ReflTransGen (fun a b => a < m - r ∧ b < m - r ∧
                  pathOptParentRec w (i + r) (m - r) (i + r + 1) (i + r + 1 + b) =
                    i + r + 1 + a) a b →
                Relation.ReflTransGen (fun a b => a < m + 1 ∧ b < m + 1 ∧
                  pathOptParentRec w par (m + 1) i (i + b) = i + a)
                  (r + 1 + a) (r + 1 + b) := by
              intro a b hrt
              induction hrt with
              | refl => exact Relation.ReflTransGen.refl
              | @tail y z _ hstep ih' =>
                refine ih'.tail ⟨by omega, by omega, ?_⟩
                rw [hright_par _ (by omega) (by omega)]
                have e1 : i + (r + 1 + z) = i + r + 1 + z := by omega
                rw [e1, hstep.2.2]; omega
            have hfin := hlift hbase
            have hxe : r + 1 + (x - (r + 1)) = x := by omega
            rw [hxe] at hfin
            exact Relation.ReflTransGen.head ⟨hr, by omega, hstep0⟩ hfin
      have hroot_no_parent : ∀ a < m + 1,
          pathOptParentRec w par (m + 1) i (i + r) ≠ i + a := by
        intro a ha
        rw [hroot_par]; omega
      have hmem_rec : ∀ (l st p x : ℕ), st ≤ x → x < st + l →
          pathOptParentRec w p l st x = p ∨
            (st ≤ pathOptParentRec w p l st x ∧ pathOptParentRec w p l st x < st + l) := by
        intro l
        induction l using Nat.strong_induction_on with
        | ind l ihl =>
          intro st p x hx1 hx2
          cases l with
          | zero => omega
          | succ l' =>
            rw [pathOptParentRec]
            have hrr : pathOptRoot w st (l' + 1) < l' + 1 := pathOptRoot_lt (Nat.zero_lt_succ l')
            split_ifs with h1 h2
            · exact Or.inl rfl
            · rcases ihl (pathOptRoot w st (l' + 1)) hrr st
                (st + pathOptRoot w st (l' + 1)) x hx1 (by omega) with h | h
              · exact Or.inr ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩
            · rcases ihl (l' - pathOptRoot w st (l' + 1)) (by omega)
                (st + pathOptRoot w st (l' + 1) + 1) (st + pathOptRoot w st (l' + 1)) x
                (by omega) (by omega) with h | h
              · exact Or.inr ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩
      have hside_closed_L : ∀ {a b : ℕ}, a < r → b < m + 1 →
          pathOptParentRec w par (m + 1) i (i + b) = i + a → b < r := by
        intro a b ha hb heq
        by_contra hnb
        by_cases hbr : b = r
        · subst hbr; exact hroot_no_parent a (by omega) heq
        · rw [hright_par b (by omega) hb] at heq
          rcases hmem_rec (m - r) (i + r + 1) (i + r) (i + b) (by omega) (by omega) with h | h <;>
            omega
      have hside_closed_R : ∀ {a b : ℕ}, r < a → a < m + 1 → b < m + 1 →
          pathOptParentRec w par (m + 1) i (i + b) = i + a → r < b := by
        intro a b ha1 ha2 hb heq
        by_contra hnb
        by_cases hbr : b = r
        · subst hbr; exact hroot_no_parent a ha2 heq
        · rw [hleft_par b (by omega)] at heq
          rcases hmem_rec r i (i + r) (i + b) (by omega) (by omega) with h | h <;> omega
      by_cases hur : u.1 = r
      · constructor
        · intro _; rw [hur]; exact hreach_root v.1 v.2
        · intro _; rw [pathOptDecomp, prependRoot_le]
          exact Or.inl (Fin.ext (show u.1 = (⟨r, hr⟩ : Fin (m + 1)).1 from hur))
      · by_cases hvr : v.1 = r
        · constructor
          · intro hle
            rw [pathOptDecomp, prependRoot_le] at hle
            rcases hle with h | ⟨_, hne, _⟩
            · exact False.elim (hur (congrArg Fin.val h))
            · exact False.elim (hne (Fin.ext (show v.1 = (⟨r, hr⟩ : Fin (m + 1)).1 from hvr)))
          · intro hrt
            rw [hvr] at hrt
            have hcases : ∀ {a b : ℕ},
                Relation.ReflTransGen (fun x y => x < m + 1 ∧ y < m + 1 ∧
                  pathOptParentRec w par (m + 1) i (i + y) = i + x) a b →
                b = r → a = r := by
              intro a b h hbr
              cases h with
              | refl => exact hbr
              | tail _ hstep =>
                subst hbr
                exact False.elim (hroot_no_parent _ hstep.1 hstep.2.2)
            exact False.elim (hur (hcases hrt rfl))
        · by_cases hul : u.1 < r
          · by_cases hvl : v.1 < r
            · have hdec : (pathOptDecomp w i (m + 1)).le u v ↔
                  (pathOptDecomp w i r).le ⟨u.1, hul⟩ ⟨v.1, hvl⟩ := by
                rw [pathOptDecomp, prependRoot_le]
                constructor
                · rintro (h | ⟨_, _, hle⟩)
                  · exact False.elim (hur (congrArg Fin.val h))
                  · rw [disjointUnionForestOrder_le] at hle
                    rcases hle with ⟨b, hb1, hb2, hle'⟩
                    cases b with
                    | true => exact (ForestOrder.comap_le _ _).mp hle'
                    | false => simp at hb1; omega
                · intro hle
                  refine Or.inr ⟨fun h => hur (congrArg Fin.val h),
                    fun h => hvr (congrArg Fin.val h), ?_⟩
                  rw [disjointUnionForestOrder_le]
                  exact ⟨true, decide_eq_true hul, decide_eq_true hvl,
                    (ForestOrder.comap_le _ _).mpr hle⟩
              rw [hdec, ih r hr i (i + r) (Or.inr (by omega)) ⟨u.1, hul⟩ ⟨v.1, hvl⟩]
              constructor
              · intro hrt
                refine Relation.ReflTransGen.mono (fun a b hab => ⟨by omega, by omega, ?_⟩) _ _ hrt
                rw [hleft_par b hab.2.1]; exact hab.2.2
              · intro hrt
                have hstay : ∀ {a b : ℕ}, a < r →
                    Relation.ReflTransGen (fun x y => x < m + 1 ∧ y < m + 1 ∧
                      pathOptParentRec w par (m + 1) i (i + y) = i + x) a b →
                    b < r ∧ Relation.ReflTransGen (fun x y => x < r ∧ y < r ∧
                      pathOptParentRec w (i + r) r i (i + y) = i + x) a b := by
                  intro a b ha hrt'
                  induction hrt' with
                  | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
                  | tail _ hstep ih' =>
                    have hbL := hside_closed_L ih'.1 hstep.2.1 hstep.2.2
                    refine ⟨hbL, ih'.2.tail ⟨ih'.1, hbL, ?_⟩⟩
                    rw [← hleft_par _ hbL]; exact hstep.2.2
                exact (hstay hul hrt).2
            · constructor
              · intro hle
                rw [pathOptDecomp, prependRoot_le] at hle
                rcases hle with h | ⟨_, _, hle⟩
                · exact False.elim (hur (congrArg Fin.val h))
                · rw [disjointUnionForestOrder_le] at hle
                  rcases hle with ⟨b, hb1, hb2, _⟩
                  cases b <;> (simp at hb1 hb2; omega)
              · intro hrt
                have hstay : ∀ {a b : ℕ}, a < r →
                    Relation.ReflTransGen (fun x y => x < m + 1 ∧ y < m + 1 ∧
                      pathOptParentRec w par (m + 1) i (i + y) = i + x) a b → b < r := by
                  intro a b ha hrt'
                  induction hrt' with
                  | refl => exact ha
                  | tail _ hstep ih' => exact hside_closed_L ih' hstep.2.1 hstep.2.2
                exact False.elim (hvl (hstay hul hrt))
          · by_cases hvl : v.1 < r
            · constructor
              · intro hle
                rw [pathOptDecomp, prependRoot_le] at hle
                rcases hle with h | ⟨_, _, hle⟩
                · exact False.elim (hur (congrArg Fin.val h))
                · rw [disjointUnionForestOrder_le] at hle
                  rcases hle with ⟨b, hb1, hb2, _⟩
                  cases b <;> (simp at hb1 hb2; omega)
              · intro hrt
                have hstay : ∀ {a b : ℕ}, r < a → a < m + 1 →
                    Relation.ReflTransGen (fun x y => x < m + 1 ∧ y < m + 1 ∧
                      pathOptParentRec w par (m + 1) i (i + y) = i + x) a b → r < b := by
                  intro a b ha1 ha2 hrt'
                  induction hrt' with
                  | refl => exact ha1
                  | tail _ hstep ih' => exact hside_closed_R ih' hstep.1 hstep.2.1 hstep.2.2
                have := hstay (by omega) u.2 hrt; omega
            · have huR : r < u.1 := by omega
              have hvR : r < v.1 := by omega
              have hdec : (pathOptDecomp w i (m + 1)).le u v ↔
                  (pathOptDecomp w (i + r + 1) (m - r)).le
                    ⟨u.1 - (r + 1), by omega⟩ ⟨v.1 - (r + 1), by omega⟩ := by
                rw [pathOptDecomp, prependRoot_le]
                constructor
                · rintro (h | ⟨_, _, hle⟩)
                  · exact False.elim (hur (congrArg Fin.val h))
                  · rw [disjointUnionForestOrder_le] at hle
                    rcases hle with ⟨b, hb1, hb2, hle'⟩
                    cases b with
                    | true => simp at hb1; omega
                    | false => exact (ForestOrder.comap_le _ _).mp hle'
                · intro hle
                  refine Or.inr ⟨fun h => hur (congrArg Fin.val h),
                    fun h => hvr (congrArg Fin.val h), ?_⟩
                  rw [disjointUnionForestOrder_le]
                  exact ⟨false, decide_eq_false hul, decide_eq_false hvl,
                    (ForestOrder.comap_le _ _).mpr hle⟩
              rw [hdec, ih (m - r) (by omega) (i + r + 1) (i + r) (Or.inl (by omega))
                ⟨u.1 - (r + 1), by omega⟩ ⟨v.1 - (r + 1), by omega⟩]
              constructor
              · intro hrt
                have hlift : ∀ {a b : ℕ},
                    Relation.ReflTransGen (fun x y => x < m - r ∧ y < m - r ∧
                      pathOptParentRec w (i + r) (m - r) (i + r + 1) (i + r + 1 + y) =
                        i + r + 1 + x) a b →
                    Relation.ReflTransGen (fun x y => x < m + 1 ∧ y < m + 1 ∧
                      pathOptParentRec w par (m + 1) i (i + y) = i + x)
                      (r + 1 + a) (r + 1 + b) := by
                  intro a b hrt'
                  induction hrt' with
                  | refl => exact Relation.ReflTransGen.refl
                  | @tail y z _ hstep ih' =>
                    refine ih'.tail ⟨by omega, by omega, ?_⟩
                    rw [hright_par _ (by omega) (by omega)]
                    have e1 : i + (r + 1 + z) = i + r + 1 + z := by omega
                    rw [e1, hstep.2.2]; omega
                have h1 := hlift hrt
                have eu : r + 1 + (u.1 - (r + 1)) = u.1 := by omega
                have ev : r + 1 + (v.1 - (r + 1)) = v.1 := by omega
                rwa [eu, ev] at h1
              · intro hrt
                have hstay : ∀ {a b : ℕ}, r < a → a < m + 1 →
                    Relation.ReflTransGen (fun x y => x < m + 1 ∧ y < m + 1 ∧
                      pathOptParentRec w par (m + 1) i (i + y) = i + x) a b →
                    r < b ∧ b < m + 1 ∧
                    Relation.ReflTransGen (fun x y => x < m - r ∧ y < m - r ∧
                      pathOptParentRec w (i + r) (m - r) (i + r + 1) (i + r + 1 + y) =
                        i + r + 1 + x) (a - (r + 1)) (b - (r + 1)) := by
                  intro a b ha1 ha2 hrt'
                  induction hrt' with
                  | refl => exact ⟨ha1, ha2, Relation.ReflTransGen.refl⟩
                  | @tail y z _ hstep ih' =>
                    have hbR := hside_closed_R ih'.1 ih'.2.1 hstep.2.1 hstep.2.2
                    refine ⟨hbR, hstep.2.1, ih'.2.2.tail ⟨by omega, by omega, ?_⟩⟩
                    have e1 : i + r + 1 + (z - (r + 1)) = i + z := by omega
                    have e2 : i + r + 1 + (y - (r + 1)) = i + y := by omega
                    rw [e1, e2, ← hright_par _ hbR hstep.2.1]; exact hstep.2.2
                exact (hstay huR u.2 hrt).2.2

theorem pathOptDecomp_isOptimal (w : ℕ → ℕ) (n : ℕ) :
    IsTreedepthDecomposition (pathGraph n) (pathOptDecomp w 0 n) ∧
    weightedDepth (pathOptDecomp w 0 n) (fun j => w j.1) =
      weightedTreedepth (pathGraph n) (fun j => w j.1) ∧
    ∀ u v : Fin n, (pathOptDecomp w 0 n).le u v ↔
      Relation.ReflTransGen (fun a b => a < n ∧ b < n ∧ pathOptParent w n b = a) u.1 v.1 := by
  refine ⟨isTreedepthDecomposition_pathOptDecomp w 0 n, ?_, fun u v => ?_⟩
  · have h1 := weightedDepth_pathOptDecomp w 0 n
    have h2 := weightedTreedepth_pathGraph_eq_pathDP w 0 n
    simpa only [Nat.zero_add] using h1.trans h2.symm
  · have h := pathOptDecomp_le_iff_parentRec w 0 n n (Or.inr (by omega)) u v
    simpa only [Nat.zero_add, pathOptParent] using h


theorem bestSplit_succ (f : ℕ → ℕ) (m : ℕ) :
    bestSplit f (m + 1) =
      (List.range m).foldl
        (fun acc k => if f (k + 1) < acc.1 then (f (k + 1), k + 1) else acc)
        (f 0, 0) := by rfl

theorem pathDP_eq_fst (w : ℕ → ℕ) (i len : ℕ) : pathDP w i len = (pathDPRec w len i).1 := by rfl

theorem pathOptRoot_eq_snd (w : ℕ → ℕ) (i len : ℕ) :
    pathOptRoot w i len = (pathDPRec w len i).2 := by rfl

theorem pathOptParentRec_succ (w : ℕ → ℕ) (par m i v : ℕ) :
    pathOptParentRec w par (m + 1) i v =
      let r := pathOptRoot w i (m + 1)
      if v = i + r then par
      else if v < i + r then pathOptParentRec w (i + r) r i v
      else pathOptParentRec w (i + r) (m - r) (i + r + 1) v := by
  rw [pathOptParentRec]

theorem pathOptParent_eq (w : ℕ → ℕ) (n v : ℕ) :
    pathOptParent w n v = pathOptParentRec w n n 0 v := by rfl

theorem sum_subpath_le_list_sum (weights : List ℕ) (i len : ℕ)
    (h : i + len ≤ weights.length) :
    (∑ j : Fin len, weights.getD (i + j.1) 0) ≤ weights.sum := by
  have hlist : ∀ l : List ℕ, l.sum = ∑ k : Fin l.length, l.getD k.1 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
        List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]
  rw [hlist weights]
  let emb : Fin len ↪ Fin weights.length :=
    ⟨fun j => ⟨i + j.1, by omega⟩, fun a b hab => by
      have hv : i + a.1 = i + b.1 := Fin.mk.inj hab
      exact Fin.ext (by omega)⟩
  calc ∑ j : Fin len, weights.getD (i + j.1) 0
      = ∑ k ∈ Finset.univ.map emb, weights.getD k.1 0 := by
          rw [Finset.sum_map]; rfl
    _ ≤ ∑ k : Fin weights.length, weights.getD k.1 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem pathDP_cand_le_sum (weights : List ℕ) {i len d : ℕ}
    (hlen : i + len ≤ weights.length) (hd : d < len) :
    let w := fun j => weights.getD j 0
    w (i + d) + max (pathDP w i d) (pathDP w (i + d + 1) (len - 1 - d)) ≤ weights.sum := by
  intro w
  have h1 : pathDP w i d ≤ ∑ j : Fin d, w (i + j.1) := pathDP_le_sum w i d
  have h2 : pathDP w (i + d + 1) (len - 1 - d) ≤
      ∑ j : Fin (len - 1 - d), w (i + d + 1 + j.1) := pathDP_le_sum w _ _
  have hsplit : (∑ j : Fin d, w (i + j.1)) + w (i + d) +
      (∑ j : Fin (len - 1 - d), w (i + d + 1 + j.1)) = ∑ j : Fin len, w (i + j.1) := by
    have hsum_range : ∀ a b, (∑ j : Fin (a + b), w (i + j.1)) =
        (∑ j : Fin a, w (i + j.1)) + (∑ j : Fin b, w (i + a + j.1)) := by
      intro a b
      rw [Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_natAdd]; congr 1; omega
    have hlen_eq : d + (len - 1 - d + 1) = len := by omega
    have hA : ∑ j : Fin len, w (i + j.1) = ∑ j : Fin (d + (len - 1 - d + 1)), w (i + j.1) :=
      (Equiv.sum_comp (finCongr hlen_eq) (fun j : Fin len => w (i + j.1))).symm
    rw [hA, hsum_range d (len - 1 - d + 1), Fin.sum_univ_succ]
    have hB : ∑ j : Fin (len - 1 - d), w (i + d + j.succ.1) =
        ∑ j : Fin (len - 1 - d), w (i + d + 1 + j.1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ]; congr 1; omega
    rw [hB]; simp only [Fin.val_zero, Nat.add_zero]; omega
  have hle_tot : (∑ j : Fin len, w (i + j.1)) ≤ weights.sum :=
    sum_subpath_le_list_sum weights i len hlen
  have hmax : max (pathDP w i d) (pathDP w (i + d + 1) (len - 1 - d)) ≤
      (∑ j : Fin d, w (i + j.1)) + (∑ j : Fin (len - 1 - d), w (i + d + 1 + j.1)) :=
    max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))
  omega

/-! ### Multi-tape TM polynomial-time decidability (`WeightedPathTreedepth ∈ P`) -/

/-- Instance of Weighted Treedepth on a path: list of positive vertex weights and target `k`. -/
@[ext]
structure WeightedPathInstance where
  /-- Vertex weights along the path `(w(v_0), …, w(v_{n-1}))`. -/
  weights : List ℕ
  /-- Target weighted treedepth upper bound. -/
  k : ℕ
  deriving DecidableEq

/-- Binary encoding of `WeightedPathInstance`. -/
enc_structure encWeightedPathInstance : WeightedPathInstance where
  weights : (encList encNat),
  k : encNat

attribute [local fun_prop] encWeightedPathInstance_weights_polyTime
  encWeightedPathInstance_k_polyTime encWeightedPathInstance_mk_polyTime

/-- Decision problem **Weighted Treedepth on Paths**: positive vertex weights and weighted
treedepth at most `k`. -/
def WeightedPathTreedepth : Set WeightedPathInstance :=
  {x | (∀ w ∈ x.weights, 0 < w) ∧
    weightedTreedepth (pathGraph x.weights.length) (fun i => x.weights[i.1]) ≤ x.k}

theorem mem_WeightedPathTreedepth_iff {x : WeightedPathInstance} :
    x ∈ WeightedPathTreedepth ↔
      (∀ w ∈ x.weights, 0 < w) ∧
        weightedTreedepth (pathGraph x.weights.length) (fun i => x.weights[i.1]) ≤ x.k := by rfl

/-- One bottom-up DP step appending row `len = tbl.length` (clamped by `cap = ws.sum` so output size
is unconditionally bounded independently of `tbl`). -/
private def pathDPRowStep (ws : List ℕ) (tbl : List (List ℕ)) : List (List ℕ) :=
  let n := ws.length
  let cap := ws.sum
  let len := tbl.length
  let newRow := (List.range (n + 1)).map fun i =>
    if len == 0 then 0
    else
      ((List.range len).map fun d =>
        min cap ((ws.getD (i + d) 0) +
          max ((tbl.getD d []).getD i 0)
              ((tbl.getD (len - 1 - d) []).getD (i + d + 1) 0))).foldl min cap
  tbl ++ [newRow]

/-- Executable polynomial-time decider for `WeightedPathTreedepth`. -/
def decideWeightedPath (x : WeightedPathInstance) : Bool :=
  let ws := x.weights
  let n := ws.length
  let tbl := (pathDPRowStep ws)^[n + 1] []
  ws.all (fun w => decide (0 < w)) && decide (((tbl.getD n []).getD 0 0) ≤ x.k)

private theorem foldl_min_le_init (init : ℕ) (l : List ℕ) : l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_mem (init : ℕ) (l : List ℕ) {a : ℕ} (ha : a ∈ l) :
    l.foldl min init ≤ a := by
  induction l generalizing init with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (foldl_min_le_init _ _).trans (min_le_right _ _)
    · exact ih _ hmem

private theorem le_foldl_min (init : ℕ) (l : List ℕ) {m : ℕ}
    (h0 : m ≤ init) (hl : ∀ a ∈ l, m ≤ a) : m ≤ l.foldl min init := by
  induction l generalizing init with
  | nil => exact h0
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (le_min h0 (hl x (List.mem_cons_self ..)))
      fun a ha => hl a (List.mem_cons_of_mem _ ha)

private theorem pathDPRowStep_spec (ws : List ℕ) (m : ℕ) (hm : m ≤ ws.length + 1) :
    let tbl := (pathDPRowStep ws)^[m] []
    tbl.length = m ∧
    ∀ len < m, ∀ i, i + len ≤ ws.length →
      (tbl.getD len []).getD i 0 = pathDP (fun j => ws.getD j 0) i len := by
  induction m with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨hlen, hval⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set tbl := (pathDPRowStep ws)^[m] []
    set newRow : List ℕ :=
      (List.range (ws.length + 1)).map fun i =>
        if m == 0 then 0
        else
          ((List.range m).map fun d =>
            min ws.sum ((ws.getD (i + d) 0) +
              max ((tbl.getD d []).getD i 0)
                  ((tbl.getD (m - 1 - d) []).getD (i + d + 1) 0))).foldl min ws.sum
    have hnew : pathDPRowStep ws tbl = tbl ++ [newRow] := by
      simp [pathDPRowStep, hlen, newRow]
    rw [hnew]
    refine ⟨by simp [hlen], fun len hlt i hi => ?_⟩
    by_cases hlm : len < m
    · have hget : (tbl ++ [newRow]).getD len [] = tbl.getD len [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : len < tbl.length)]
      rw [hget]
      exact hval len hlm i hi
    · have hlm' : len = m := by omega
      subst len
      have hget : (tbl ++ [newRow]).getD m [] = newRow := by
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [hget]
      have hi_lt : i < ws.length + 1 := by omega
      have hgeti : newRow.getD i 0 =
          (if m == 0 then 0
           else
             ((List.range m).map fun d =>
               min ws.sum ((ws.getD (i + d) 0) +
                 max ((tbl.getD d []).getD i 0)
                     ((tbl.getD (m - 1 - d) []).getD (i + d + 1) 0))).foldl min ws.sum) := by
        simp [newRow, List.getD_eq_getElem?_getD, hi_lt]
      rw [hgeti]
      cases m with
      | zero => simp [pathDP_zero]
      | succ k =>
        simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte]
        set ww : ℕ → ℕ := fun j => ws.getD j 0
        apply le_antisymm
        · set r := pathOptRoot ww i (k + 1)
          have hr : r < k + 1 := pathOptRoot_lt (Nat.zero_lt_succ k)
          have hcand_eq : (ws.getD (i + r) 0) +
              max ((tbl.getD r []).getD i 0)
                  ((tbl.getD (k + 1 - 1 - r) []).getD (i + r + 1) 0) = pathDP ww i (k + 1) := by
            rw [hval r hr i (by omega), hval (k + 1 - 1 - r) (by omega) (i + r + 1) (by omega),
              pathDP_eq_at_root (Nat.zero_lt_succ k)]
          have hmem : min ws.sum (pathDP ww i (k + 1)) ∈
              (List.range (k + 1)).map fun d =>
                min ws.sum ((ws.getD (i + d) 0) +
                  max ((tbl.getD d []).getD i 0)
                      ((tbl.getD (k + 1 - 1 - d) []).getD (i + d + 1) 0)) :=
            List.mem_map.mpr ⟨r, List.mem_range.mpr hr, by rw [hcand_eq]⟩
          exact (foldl_min_le_mem ws.sum _ hmem).trans (min_le_right _ _)
        · refine le_foldl_min ws.sum _ ?_ ?_
          · exact (pathDP_le_sum ww i (k + 1)).trans (sum_subpath_le_list_sum ws i (k + 1) hi)
          · intro a ha
            rcases List.mem_map.mp ha with ⟨d, hd, rfl⟩
            have hd' : d < k + 1 := List.mem_range.mp hd
            rw [hval d hd' i (by omega),
              hval (k + 1 - 1 - d) (by omega) (i + d + 1) (by omega)]
            exact le_min
              ((pathDP_le_sum ww i (k + 1)).trans (sum_subpath_le_list_sum ws i (k + 1) hi))
              (pathDP_le_split hd')

theorem decideWeightedPath_eq_true_iff (x : WeightedPathInstance) :
    decideWeightedPath x = true ↔ x ∈ WeightedPathTreedepth := by
  unfold decideWeightedPath
  rw [mem_WeightedPathTreedepth_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  have hspec := (pathDPRowStep_spec x.weights (x.weights.length + 1) le_rfl).2
    x.weights.length (Nat.lt_succ_self _) 0 (by omega)
  rw [hspec]
  have hwtd : weightedTreedepth (pathGraph x.weights.length) (fun i => x.weights[i.1]) =
      pathDP (fun j => x.weights.getD j 0) 0 x.weights.length := by
    have h1 := weightedTreedepth_pathGraph_eq_pathDP
      (fun j => x.weights.getD j 0) 0 x.weights.length
    rw [← h1]
    congr 1
    funext i
    simp [List.getD_eq_getElem?_getD, i.2]
  rw [hwtd]

private theorem encNat_length_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [length_encNat_eq_size]
  exact Nat.size_le_size h

private theorem encList_encNat_length_bound (l : List ℕ) (B : ℕ) (hle : ∀ a ∈ l, a ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * (encNat B).length + 4) + 2 := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    rw [encList_cons, List.length_append, length_frame]
    have hx := encNat_length_le_of_le (hle x (List.mem_cons_self ..))
    have hxs := ih fun a ha => hle a (List.mem_cons_of_mem _ ha)
    simp only [List.length_cons]
    nlinarith

theorem computableInPolyTime_decideWeightedPath :
    ComputableInPolyTime decideWeightedPath encWeightedPathInstance encBool := by
  unfold decideWeightedPath
  have hws := encWeightedPathInstance_weights_polyTime id'
  have hk := encWeightedPathInstance_k_polyTime id'
  have hpos : ComputableInPolyTime
      (fun x : WeightedPathInstance => x.weights.all fun w => decide (0 < w))
      encWeightedPathInstance encBool := by
    refine allWithInput hws ?_
    exact binary_lt' (const 0) (snd encWeightedPathInstance encNat)
  have hgetNat : ∀ {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ} {i : γ → ℕ},
      ComputableInPolyTime l encIn (encList encNat) → ComputableInPolyTime i encIn encUnary →
      ComputableInPolyTime (fun z => (l z).getD (i z) 0) encIn encNat :=
    fun {γ encIn l i} hl hi => by
      have hopt : ComputableInPolyTime (fun z => (l z)[i z]?) encIn (encOption encNat) :=
        getElem? hl hi
      have hg := optionGetDWithInput hopt (const 0)
      refine hg.of_enc_eq fun z => congrArg encNat ?_
      simp [List.getD_eq_getElem?_getD]
  have hgetRow : ∀ {γ : Type} {encIn : γ ↪ List Bool} {tbl : γ → List (List ℕ)} {i : γ → ℕ},
      ComputableInPolyTime tbl encIn (encList (encList encNat)) →
      ComputableInPolyTime i encIn encUnary →
      ComputableInPolyTime (fun z => (tbl z).getD (i z) []) encIn (encList encNat) :=
    fun {γ encIn tbl i} htbl hi => by
      have hopt : ComputableInPolyTime (fun z => (tbl z)[i z]?) encIn
          (encOption (encList encNat)) := getElem? htbl hi
      have hg := optionGetDWithInput hopt (const [])
      refine hg.of_enc_eq fun z => congrArg (encList encNat) ?_
      simp [List.getD_eq_getElem?_getD]
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × List (List ℕ) => pathDPRowStep p.1 p.2)
      (encPair (encList encNat) (encList (encList encNat))) (encList (encList encNat)) := by
    set encP := encPair (encList encNat) (encList (encList encNat))
    have hwsP := fst (encList encNat) (encList (encList encNat))
    have htblP := snd (encList encNat) (encList (encList encNat))
    have hnP := (length encNat).comp hwsP
    have hcapP := binary_sum.comp hwsP
    have hlenP := (length (encList encNat)).comp htblP
    have hnewRow : ComputableInPolyTime
        (fun p : List ℕ × List (List ℕ) =>
          (List.range (p.1.length + 1)).map fun i =>
            if p.2.length == 0 then 0
            else
              ((List.range p.2.length).map fun d =>
                min p.1.sum ((p.1.getD (i + d) 0) +
                  max ((p.2.getD d []).getD i 0)
                      ((p.2.getD (p.2.length - 1 - d) []).getD (i + d + 1) 0))).foldl min
                p.1.sum)
        encP (encList encNat) := by
      refine mapWithInput (range.comp (unary_add' hnP (const 1))) ?_
      set encQ := encPair encP encUnary
      have hpQ := fst encP encUnary
      have hiQ := snd encP encUnary
      have hwsQ := hwsP.comp hpQ
      have htblQ := htblP.comp hpQ
      have hcapQ := hcapP.comp hpQ
      have hlenQ := hlenP.comp hpQ
      have hcands : ComputableInPolyTime
          (fun q : (List ℕ × List (List ℕ)) × ℕ =>
            (List.range q.1.2.length).map fun d =>
              min q.1.1.sum ((q.1.1.getD (q.2 + d) 0) +
                max ((q.1.2.getD d []).getD q.2 0)
                    ((q.1.2.getD (q.1.2.length - 1 - d) []).getD (q.2 + d + 1) 0)))
          encQ (encList encNat) := by
        refine mapWithInput (range.comp hlenQ) ?_
        have hqR := fst encQ encUnary
        have hdR := snd encQ encUnary
        have hwsR := hwsQ.comp hqR
        have htblR := htblQ.comp hqR
        have hcapR := hcapQ.comp hqR
        have hlenR := hlenQ.comp hqR
        have hiR := hiQ.comp hqR
        have hwv := hgetNat hwsR (unary_add' hiR hdR)
        have hleft := hgetNat (hgetRow htblR hdR) hiR
        have hright := hgetNat (hgetRow htblR (unary_sub' (unary_sub' hlenR (const 1)) hdR))
          (unary_add' (unary_add' hiR hdR) (const 1))
        exact binary_min' hcapR (binary_add' hwv (binary_max' hleft hright))
      have hfoldMin : ComputableInPolyTime
          (fun q : (List ℕ × List (List ℕ)) × ℕ =>
            ((List.range q.1.2.length).map fun d =>
              min q.1.1.sum ((q.1.1.getD (q.2 + d) 0) +
                max ((q.1.2.getD d []).getD q.2 0)
                    ((q.1.2.getD (q.1.2.length - 1 - d) []).getD (q.2 + d + 1) 0))).foldl min
              q.1.1.sum)
          encQ encNat := by
        refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
          (encP := encQ) (encB := encNat) (par := id) (step := fun _ acc v => min acc v)
          id' hcands hcapQ
          (binary_min' ((snd encQ encNat).comp (fst (encPair encQ encNat) encNat))
            (snd (encPair encQ encNat) encNat))
          (growth := fun _ => 0)
          (PolyBounded.of_forall_le 0 0 fun _ => by simp)
          (fun _ acc v _ => by
            rw [Nat.add_zero]
            exact encNat_length_le_of_le (min_le_left acc v))
      exact (ComputableInPolyTime.beq hlenQ (const (encOut := encUnary) 0)).ite'
        (const 0) hfoldMin
    have hsing : ComputableInPolyTime
        (fun p : List ℕ × List (List ℕ) => [
          (List.range (p.1.length + 1)).map fun i =>
            if p.2.length == 0 then 0
            else
              ((List.range p.2.length).map fun d =>
                min p.1.sum ((p.1.getD (i + d) 0) +
                  max ((p.2.getD d []).getD i 0)
                      ((p.2.getD (p.2.length - 1 - d) []).getD (i + d + 1) 0))).foldl min
                p.1.sum])
        encP (encList (encList encNat)) :=
      (cons (encList encNat)).comp (hnewRow.prod (const []))
    exact (listAppend (encList encNat)).comp (htblP.prod hsing)
  have htbl : ComputableInPolyTime
      (fun x : WeightedPathInstance => (pathDPRowStep x.weights)^[x.weights.length + 1] [])
      encWeightedPathInstance (encList (encList encNat)) := by
    have hiter : ComputableInPolyTime
        (fun ws : List ℕ => (pathDPRowStep ws)^[ws.length + 1] [])
        (encList encNat) (encList (encList encNat)) := by
      refine iterateWithInput_of_bounded_growth
        (encIn := encList encNat) (encState := encList (encList encNat))
        (count := fun ws => ws.length + 1) (init := fun _ => [])
        (step := pathDPRowStep)
        (unary_add' (length encNat) (const 1)) (const []) hstep
        (growth := fun ws =>
          2 * ((ws.length + 1) * (2 * (encNat ws.sum).length + 4) + 2) + 8)
        ⟨?_, ?_⟩
      · have hsum_le : ∀ ws : List ℕ,
            (encNat ws.sum).length ≤ (encList encNat ws).length := by
          intro ws
          induction ws with
          | nil => simp
          | cons a t ih =>
            rw [List.sum_cons, encList_cons, List.length_append, length_frame]
            have hadd := length_encNat_add_le_add a t.sum
            omega
        have hpoly : Cslib.PolynomiallyBounded
            (fun m => 2 * ((m + 1) * (2 * m + 4) + 2) + 8) := by fun_prop
        obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
        refine PolyBounded.of_forall_le c d fun ws => ?_
        have h1 : ws.length ≤ (encList encNat ws).length := by
          induction ws with
          | nil => simp
          | cons a t ih =>
            rw [encList_cons, List.length_append, length_frame, List.length_cons]; omega
        have h2 := hsum_le ws
        have h3 : 2 * ((ws.length + 1) * (2 * (encNat ws.sum).length + 4) + 2) + 8 ≤
            2 * (((encList encNat ws).length + 1) *
              (2 * (encList encNat ws).length + 4) + 2) + 8 := by
          nlinarith
        exact h3.trans (hcd (encList encNat ws).length)
      · intro ws tbl
        unfold pathDPRowStep
        dsimp only
        set newRow := (List.range (ws.length + 1)).map fun i =>
          if tbl.length == 0 then 0
          else
            ((List.range tbl.length).map fun d =>
              min ws.sum ((ws.getD (i + d) 0) +
                max ((tbl.getD d []).getD i 0)
                    ((tbl.getD (tbl.length - 1 - d) []).getD (i + d + 1) 0))).foldl min ws.sum
        have hrow_le : ∀ a ∈ newRow, a ≤ ws.sum := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
          split_ifs
          · exact Nat.zero_le _
          · exact foldl_min_le_init _ _
        have hrow_enc := encList_encNat_length_bound newRow ws.sum hrow_le
        have hrow_len : newRow.length = ws.length + 1 := by simp [newRow]
        rw [hrow_len] at hrow_enc
        have happ : ∀ xs : List (List ℕ),
            (encList (encList encNat) (xs ++ [newRow])).length ≤
              (encList (encList encNat) xs).length + 2 * (encList encNat newRow).length + 8 := by
          intro xs
          induction xs with
          | nil =>
            rw [List.nil_append, encList_cons, List.length_append, length_frame, encList_nil,
              List.length_nil]
            omega
          | cons r rs ih =>
            have h1 := encList_cons (enc := encList encNat) r (rs ++ [newRow])
            have h2 := encList_cons (enc := encList encNat) r rs
            simp only [List.cons_append, h1, h2, List.length_append, length_frame]
            omega
        have := happ tbl
        omega
    exact hiter.comp hws
  have hval := hgetNat (hgetRow htbl ((length encNat).comp hws)) (const 0)
  exact bool_and.comp (hpos.prod (binary_le' hval hk))

/-- **Theorem 2** (`thm:td-path`, `main.tex:382-399`, Turing-machine `P` membership):
Weighted Treedepth on paths (with binary weights and binary threshold `k`) is in `P`. -/
theorem WeightedPathTreedepth_mem_P :
    WeightedPathTreedepth ∈ Cslib.Complexity.P encWeightedPathInstance :=
  Cslib.Complexity.mem_P.mpr
    ⟨decideWeightedPath, computableInPolyTime_decideWeightedPath, fun x =>
      (decideWeightedPath_eq_true_iff x).symm⟩

end Papers.arxiv_2510_18584
