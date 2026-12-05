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
public import Papers.arxiv_2503_17114.SignedCyclesBFS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# 2-Vertex Menger Ear-Stepping and Cycle Lifting in Polynomial Time

This module implements and verifies two core subroutines for `SignedCycles.lean`:

* `Papers.arxiv_2503_17114.mengerTwoPaths`: deterministic polynomial-time 2-vertex Menger
  algorithm producing two internally disjoint `x`-to-`y` simple paths given one `x`-to-`y` simple
  path `basePath` (of length `≥ 3`) when no single internal vertex separates `x` from `y`.
* `Papers.arxiv_2503_17114.LiftEntry`, `liftStep`: deterministic polynomial-time cycle lifting
  that replaces a virtual edge `(u, v)` or degree-2 subdivision `[u, z, v]` in a simple cycle by
  a real simple path `path`, preserving cycle simplicity and total weight modulo `4`.
-/

public section

namespace Papers.arxiv_2503_17114

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Helper Lemmas on Prefixes and Subpaths -/

theorem takeUpTo_spec {vs : List ℕ} {edges : List WEdge} {p : List ℕ} {a b w : ℕ}
    (hp : IsSimplePath vs edges p a b) (hw : w ∈ p) :
    IsSimplePath vs edges (takeUpTo p w) a w ∧
      (∀ v ∈ takeUpTo p w, v ∈ p) ∧
      (w ≠ b → b ∉ takeUpTo p w) := by
  obtain ⟨hnd, hh, hl, hmem, hadj⟩ := hp
  rw [takeUpTo_eq_take]
  rw [indexOfNat_eq_idxOf]
  set k := p.idxOf w
  have hk_lt : k < p.length := List.idxOf_lt_length_iff.mpr hw
  have hpk : p[k] = w := List.getElem_idxOf hk_lt
  have htake_eq : p.take (k + 1) = p.take k ++ [w] := by
    rw [List.take_succ_eq_append_getElem hk_lt, hpk]
  have hsub : ∀ v ∈ p.take (k + 1), v ∈ p := fun v hv => List.mem_of_mem_take hv
  have htake_nd : (p.take (k + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  have htake_head : (p.take (k + 1)).head? = some a := by
    cases p with
    | nil => simp at hh
    | cons x r => simpa using hh
  have htake_last : (p.take (k + 1)).getLast? = some w := by
    rw [htake_eq]; simp
  have htake_adj : ∀ uv ∈ pathAdjPairs (p.take (k + 1)), hasEdge edges uv.1 uv.2 = true := by
    intro uv huv
    apply hadj uv
    have hsplit : p = p.take (k + 1) ++ (p.drop k).tail := by
      have h1 : p.drop k = w :: p.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hk_lt, hpk]
      rw [h1, List.tail_cons, List.take_append_drop]
    have hdh : (p.drop k).head? = some w := by
      rw [List.drop_eq_getElem_cons hk_lt, hpk]; rfl
    have hpa : pathAdjPairs p = pathAdjPairs (p.take (k + 1)) ++ pathAdjPairs (p.drop k) := by
      conv_lhs => rw [hsplit]
      exact pathAdjPairs_append _ _ w htake_last hdh
    rw [hpa]
    exact List.mem_append_left _ huv
  refine ⟨⟨htake_nd, htake_head, htake_last, fun v hv => hmem v (hsub v hv), htake_adj⟩, hsub, ?_⟩
  intro hwb hb_in
  have hp_ne : p ≠ [] := fun h => by simp [h] at hh
  have hbl : p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) = b := by
    have h1 := List.getLast?_eq_some_getLast hp_ne
    rw [hl, Option.some.injEq] at h1
    rw [← List.getLast_eq_getElem hp_ne, h1]
  have hb_idx := List.mem_iff_getElem.mp hb_in
  obtain ⟨j, hj_lt, hj_eq⟩ := hb_idx
  rw [List.length_take] at hj_lt
  rw [List.getElem_take] at hj_eq
  have hj_lt_p : j < p.length := by omega
  have hjeq : j = p.length - 1 := by
    have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, hj_lt_p⟩)
      (a₂ := ⟨p.length - 1, by have := List.length_pos_of_ne_nil hp_ne; omega⟩)
    exact congrArg Fin.val (hinj (hj_eq.trans hbl.symm))
  have hk_eq : k = p.length - 1 := by omega
  have : w = b := by rw [← hpk, ← hbl]; congr 1
  exact hwb this

theorem drop_isSimplePath {vs : List ℕ} {edges : List WEdge} {p : List ℕ} {a b : ℕ}
    (hp : IsSimplePath vs edges p a b) {k : ℕ} (hk : k < p.length) :
    IsSimplePath vs edges (p.drop k) p[k] b := by
  obtain ⟨hnd, hh, hl, hmem, hadj⟩ := hp
  have hd_nd : (p.drop k).Nodup := hnd.sublist (List.drop_sublist _ _)
  have hd_head : (p.drop k).head? = some p[k] := by
    rw [List.drop_eq_getElem_cons hk]; rfl
  have hd_last : (p.drop k).getLast? = some b := by
    have hne : p.drop k ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_drop, List.length_nil] at this; omega
    have hsplit : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
    rw [hsplit, List.getLast?_append_of_ne_nil _ hne] at hl
    exact hl
  have hd_adj : ∀ uv ∈ pathAdjPairs (p.drop k), hasEdge edges uv.1 uv.2 = true := by
    intro uv huv
    apply hadj uv
    have htl : (p.take (k + 1)).getLast? = some p[k] := by
      rw [List.take_succ_eq_append_getElem hk, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hsplit : p = p.take (k + 1) ++ (p.drop k).tail := by
      rw [List.drop_eq_getElem_cons hk, List.tail_cons, List.take_append_drop]
    have hpa : pathAdjPairs p = pathAdjPairs (p.take (k + 1)) ++ pathAdjPairs (p.drop k) := by
      conv_lhs => rw [hsplit]
      exact pathAdjPairs_append _ _ p[k] htl hd_head
    rw [hpa]
    exact List.mem_append_right _ huv
  exact ⟨hd_nd, hd_head, hd_last, fun v hv => hmem v (List.mem_of_mem_drop hv), hd_adj⟩

/-! ### 2. Iterative 2-Vertex Menger Ear-Stepping (`mengerTwoPaths`) -/

/-- State `((P₁, P₂), (i, j))` of the iterative 2-vertex Menger algorithm. -/
abbrev MengerState := (List ℕ × List ℕ) × (ℕ × ℕ)

/-- Encoding of `MengerState` for multi-tape Turing machines. -/
@[expose]
def encMengerState : MengerState ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)

/-- Initial state for `mengerTwoPaths` from a simple `x`-to-`y` path `basePath` (`length ≥ 3`). -/
@[expose]
def mengerInit (verts : List ℕ) (edges : List WEdge) (basePath : List ℕ) : MengerState :=
  let x := basePath.getD 0 0
  let v1 := basePath.getD 1 0
  let verts' := verts.filter fun v => v != v1
  let p2 := (bfsPath verts' edges [x] (basePath.drop 2)).elim [x] id
  let j := indexOfNat basePath (p2.getLast?.elim x id)
  (([x, v1], p2), (1, j))

/-- One ear-stepping iteration of the 2-vertex Menger algorithm. -/
@[expose]
def mengerStep (verts : List ℕ) (edges : List WEdge) (basePath : List ℕ)
    (st : MengerState) : MengerState :=
  let p1 := st.1.1
  let p2 := st.1.2
  let i := st.2.1
  let j := st.2.2
  let L := basePath.length - 1
  if L ≤ j then st
  else
    let vj := basePath.getD j 0
    let p1Star := p1 ++ (basePath.drop (i + 1)).take (j - (i + 1))
    let srcs := (p1Star ++ p2).filter fun w => w != vj
    let tgts := basePath.drop (j + 1)
    let verts' := verts.filter fun v => v != vj
    match bfsPath verts' edges srcs tgts with
    | none => st
    | some q =>
      let w := q.head?.elim 0 id
      let vjp := q.getLast?.elim 0 id
      let jp := indexOfNat basePath vjp
      if p1Star.contains w then
        ((p2, takeUpTo p1Star w ++ q.tail), (j, jp))
      else
        ((p1Star ++ [vj], takeUpTo p2 w ++ q.tail), (j, jp))

/-- Iterative polynomial-time 2-vertex Menger algorithm: returns two internally disjoint
`x`-to-`y` simple paths in `(verts, edges)`. -/
@[expose]
def mengerTwoPaths (verts : List ℕ) (edges : List WEdge) (basePath : List ℕ) :
    List ℕ × List ℕ :=
  let st := (mengerStep verts edges basePath)^[basePath.length] (mengerInit verts edges basePath)
  (st.1.1 ++ basePath.drop (st.2.1 + 1), st.1.2)

/-- Loop invariant for `mengerStep`. -/
private def MengerInv (verts : List ℕ) (edges : List WEdge) (basePath : List ℕ)
    (x _y : ℕ) (step : ℕ) (st : MengerState) : Prop :=
  let p1 := st.1.1
  let p2 := st.1.2
  let i := st.2.1
  let j := st.2.2
  let L := basePath.length - 1
  1 ≤ i ∧ i < j ∧ j ≤ L ∧ min (step + 2) L ≤ j ∧
  IsSimplePath verts edges p1 x (basePath.getD i 0) ∧
  IsSimplePath verts edges p2 x (basePath.getD j 0) ∧
  (∀ w ∈ p1, w ∈ p2 → w = x) ∧
  (∀ k (hk : k < basePath.length), i < k → basePath[k] ∉ p1) ∧
  (∀ k (hk : k < basePath.length), i < k → basePath[k] ∈ p2 → k = j)

private theorem basePath_getD_eq {p : List ℕ} {k : ℕ} (hk : k < p.length) :
    p.getD k 0 = p[k] :=
  List.getD_eq_getElem _ _ hk

private theorem nodup_getElem_inj {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (h : l[i] = l[j]) : i = j :=
  congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

private theorem mengerInv_init {verts : List ℕ} (hnd : verts.Nodup) {edges : List WEdge}
    {basePath : List ℕ} {x y : ℕ}
    (hbase : IsSimplePath verts edges basePath x y) (hlen : 3 ≤ basePath.length)
    (hno_cut : ∀ z ∈ verts, z ≠ x → z ≠ y →
      ∃ q, IsSimplePath (verts.filter fun v => v != z) edges q x y) :
    MengerInv verts edges basePath x y 0 (mengerInit verts edges basePath) := by
  have hx0 : basePath.getD 0 0 = x := by
    rw [basePath_getD_eq (by omega)]
    cases basePath with
    | nil => simp at hlen
    | cons a r =>
      have hh := hbase.2.1
      simp only [List.head?_cons, Option.some.injEq] at hh; simpa using hh
  have hv1_eq : basePath.getD 1 0 = basePath[1]'(by omega) := basePath_getD_eq (by omega)
  have hlast_eq : basePath[basePath.length - 1]'(by omega) = y := by
    have hne : basePath ≠ [] := by intro h; simp [h] at hlen
    have h1 := List.getLast?_eq_some_getLast hne
    rw [hbase.2.2.1, Option.some.injEq] at h1
    rw [← List.getLast_eq_getElem hne, h1]
  have hv1_mem : basePath[1]'(by omega) ∈ verts := hbase.2.2.2.1 _ (List.getElem_mem (by omega))
  have hv1_ne_x : basePath[1]'(by omega) ≠ x := by
    intro heq
    have hx0' : basePath[0]'(by omega) = x := by rw [← basePath_getD_eq (by omega), hx0]
    have := nodup_getElem_inj hbase.1 (by omega) (by omega) (heq.trans hx0'.symm)
    omega
  have hv1_ne_y : basePath[1]'(by omega) ≠ y := by
    intro heq
    have := nodup_getElem_inj hbase.1 (by omega) (by omega) (heq.trans hlast_eq.symm)
    omega
  obtain ⟨q, hq⟩ := hno_cut (basePath[1]'(by omega)) hv1_mem hv1_ne_x hv1_ne_y
  have hy_drop2 : y ∈ basePath.drop 2 := by
    rw [← hlast_eq, List.mem_iff_getElem]
    exact ⟨basePath.length - 3, by rw [List.length_drop]; omega, by
      rw [List.getElem_drop]; congr 1; omega⟩
  have hbfs_ex : ∃ p, bfsPath (verts.filter fun v => v != basePath[1]'(by omega)) edges
      [x] (basePath.drop 2) = some p :=
    bfsPath_isSome_of_path (hnd.filter _) (by simp) hy_drop2 hq
  obtain ⟨p2, hp2_eq⟩ := hbfs_ex
  obtain ⟨s, hs, t, ht, hp2_sp, hp2_ns, hp2_nt⟩ := bfsPath_spec (hnd.filter _) hp2_eq
  simp only [List.mem_singleton] at hs; subst s
  obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp ht
  rw [List.length_drop] at hj0_lt
  rw [List.getElem_drop] at hj0_eq
  set j := 2 + j0
  have hj_lt : j < basePath.length := by omega
  have ht_eq : basePath[j]'hj_lt = t := hj0_eq
  have hj_idx : indexOfNat basePath t = j := by
    rw [indexOfNat_eq_idxOf, ← ht_eq, List.Nodup.idxOf_getElem hbase.1 j hj_lt]
  have hp2_verts : IsSimplePath verts edges p2 x (basePath.getD j 0) := by
    rw [basePath_getD_eq hj_lt, ht_eq]
    exact ⟨hp2_sp.1, hp2_sp.2.1, hp2_sp.2.2.1,
      fun v hv => (List.mem_filter.mp (hp2_sp.2.2.2.1 v hv)).1, hp2_sp.2.2.2.2⟩
  have hv1_not_p2 : basePath[1]'(by omega) ∉ p2 := fun h => by
    have := (List.mem_filter.mp (hp2_sp.2.2.2.1 _ h)).2
    simp at this
  have hx_v1_edge : hasEdge edges x (basePath[1]'(by omega)) = true := by
    have hmem : (x, basePath[1]'(by omega)) ∈ pathAdjPairs basePath := by
      cases basePath with
      | nil => simp at hlen
      | cons a r =>
        cases r with
        | nil => simp at hlen
        | cons b s' =>
          have ha : a = x := by
            have := hbase.2.1; simp only [List.head?_cons, Option.some.injEq] at this; exact this
          subst ha; simp
    exact hbase.2.2.2.2 _ hmem
  have hp1_sp :
      IsSimplePath verts edges [x, basePath[1]'(by omega)] x (basePath[1]'(by omega)) := by
    refine ⟨by simp [hv1_ne_x.symm], rfl, rfl, fun v hv => ?_, fun uv huv => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv
      · rw [hv]; exact hbase.2.2.2.1 x (by
          rw [← hx0, basePath_getD_eq (by omega)]; exact List.getElem_mem _)
      · rw [hv]; exact hv1_mem
    · simp only [pathAdjPairs_cons_cons, pathAdjPairs_singleton, List.mem_singleton] at huv
      subst huv; exact hx_v1_edge
  unfold MengerInv mengerInit
  simp only [hx0, hv1_eq, hp2_eq, Option.elim_some, id_eq, hp2_sp.2.2.1, hj_idx]
  refine ⟨le_rfl, by omega, by omega, by omega, hp1_sp, hp2_verts, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
    rcases hw1 with rfl | rfl
    · rfl
    · exact absurd hw2 hv1_not_p2
  · intro k hk hk1 hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hkx | hkv1
    · have hx0' : basePath[0]'(by omega) = x := by rw [← basePath_getD_eq (by omega), hx0]
      have := nodup_getElem_inj hbase.1 hk (by omega) (hkx.trans hx0'.symm)
      omega
    · have := nodup_getElem_inj hbase.1 hk (by omega) hkv1
      omega
  · intro k hk hk1 hmem
    by_contra hkj
    have hdrop : basePath[k] ∈ basePath.drop 2 := by
      rw [List.mem_iff_getElem]
      exact ⟨k - 2, by rw [List.length_drop]; omega, by rw [List.getElem_drop]; congr 1; omega⟩
    have hne_t : basePath[k] ≠ t := by
      intro heq
      rw [← ht_eq] at heq
      have := congrArg Fin.val
        (List.nodup_iff_injective_getElem.mp hbase.1 (a₁ := ⟨k, hk⟩) (a₂ := ⟨j, hj_lt⟩) heq)
      exact hkj this
    have hp2_ne : p2 ≠ [] := fun h => by have := hp2_sp.2.1; simp [h] at this
    have hlast_p2 : p2.getLast hp2_ne = t := by
      have h1 := List.getLast?_eq_some_getLast hp2_ne
      rw [hp2_sp.2.2.1, Option.some.injEq] at h1; exact h1.symm
    have hdl : basePath[k] ∈ p2.dropLast := by
      have hsp := List.dropLast_append_getLast hp2_ne
      rw [hlast_p2] at hsp
      rw [← hsp, List.mem_append, List.mem_singleton] at hmem
      exact hmem.resolve_right hne_t
    exact hp2_nt _ hdl hdrop

private theorem mengerInv_step {verts : List ℕ} (hnd : verts.Nodup) {edges : List WEdge}
    {basePath : List ℕ} {x y : ℕ}
    (hbase : IsSimplePath verts edges basePath x y) (hlen : 3 ≤ basePath.length)
    (hno_cut : ∀ z ∈ verts, z ≠ x → z ≠ y →
      ∃ q, IsSimplePath (verts.filter fun v => v != z) edges q x y)
    {step : ℕ} {st : MengerState}
    (hinv : MengerInv verts edges basePath x y step st) :
    MengerInv verts edges basePath x y (step + 1) (mengerStep verts edges basePath st) := by
  obtain ⟨hi1, hij, hjL, hmin, hp1, hp2, hdisj12, hp1_av, hp2_av⟩ := hinv
  set p1 := st.1.1
  set p2 := st.1.2
  set i := st.2.1
  set j := st.2.2
  set L := basePath.length - 1
  unfold mengerStep
  dsimp only
  change MengerInv verts edges basePath x y (step + 1) (if L ≤ j then st else _)
  by_cases hdone : L ≤ j
  · simp only [hdone, ↓reduceIte]
    exact ⟨hi1, hij, hjL, by omega, hp1, hp2, hdisj12, hp1_av, hp2_av⟩
  · simp only [hdone, ↓reduceIte]
    have hj_lt_L : j < L := Nat.lt_of_not_le hdone
    have hj_lt : j < basePath.length := by omega
    have hi_lt : i < basePath.length := by omega
    have hvj_eq : basePath.getD j 0 = basePath[j]'hj_lt := basePath_getD_eq hj_lt
    have hvi_eq : basePath.getD i 0 = basePath[i]'hi_lt := basePath_getD_eq hi_lt
    have hlast_eq : basePath[L]'(by omega) = y := by
      have hne : basePath ≠ [] := by intro h; simp [h] at hlen
      have h1 := List.getLast?_eq_some_getLast hne
      rw [hbase.2.2.1, Option.some.injEq] at h1
      rw [← List.getLast_eq_getElem hne, h1]
    have hx0 : basePath[0]'(by omega) = x := by
      cases basePath with
      | nil => simp at hlen
      | cons a r =>
        have hh := hbase.2.1; simp only [List.head?_cons, Option.some.injEq] at hh; simpa using hh
    have hvj_mem : basePath[j]'hj_lt ∈ verts := hbase.2.2.2.1 _ (List.getElem_mem hj_lt)
    have hvj_ne_x : basePath[j]'hj_lt ≠ x := fun heq => by
      have := nodup_getElem_inj hbase.1 hj_lt (by omega) (heq.trans hx0.symm)
      omega
    have hvj_ne_y : basePath[j]'hj_lt ≠ y := fun heq => by
      have := nodup_getElem_inj hbase.1 hj_lt (by omega) (heq.trans hlast_eq.symm)
      omega
    -- Properties of `p1Star = p1 ++ (basePath.drop (i + 1)).take (j - (i + 1))`.
    set seg := (basePath.drop (i + 1)).take (j - (i + 1))
    set p1Star := p1 ++ seg
    have hseg_mem : ∀ v ∈ seg,
        ∃ k, ∃ (hk : k < basePath.length), i < k ∧ k < j ∧ basePath[k] = v := by
      intro v hv
      obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hv
      rw [List.length_take, List.length_drop] at hr_lt
      rw [List.getElem_take, List.getElem_drop] at hr_eq
      exact ⟨i + 1 + r, by omega, by omega, by omega, hr_eq⟩
    have hp1Star_sp : IsSimplePath verts edges p1Star x (basePath[j - 1]'(by omega)) := by
      by_cases hji : j = i + 1
      · have hseg_nil : seg = [] := by simp [seg, hji]
        have hjm1 : j - 1 = i := by omega
        simpa [p1Star, hseg_nil, hjm1, ← hvi_eq] using hp1
      · have hseg_path : IsSimplePath verts edges
            ((basePath.drop i).take (j - i)) (basePath[i]'hi_lt) (basePath[j - 1]'(by omega)) := by
          have hd := drop_isSimplePath hbase hi_lt
          have hmem_jm1 : basePath[j - 1]'(by omega) ∈ basePath.drop i := by
            rw [List.mem_iff_getElem]
            exact ⟨j - 1 - i, by rw [List.length_drop]; omega, by
              rw [List.getElem_drop]; congr 1; omega⟩
          have hidx : (basePath.drop i).idxOf (basePath[j - 1]'(by omega)) = j - 1 - i := by
            have hnd_d : (basePath.drop i).Nodup := hbase.1.sublist (List.drop_sublist _ _)
            have hget : (basePath.drop i)[j - 1 - i]'(by rw [List.length_drop]; omega) =
                basePath[j - 1]'(by omega) := by rw [List.getElem_drop]; congr 1; omega
            rw [← hget, List.Nodup.idxOf_getElem hnd_d]
          have htup := (takeUpTo_spec hd hmem_jm1).1
          rw [takeUpTo_eq_take] at htup
          rw [indexOfNat_eq_idxOf, hidx, show j - 1 - i + 1 = j - i by omega] at htup
          exact htup
        have htail_eq : ((basePath.drop i).take (j - i)).tail = seg := by
          have h1 : basePath.drop i = basePath[i]'hi_lt :: basePath.drop (i + 1) :=
            List.drop_eq_getElem_cons hi_lt
          rw [h1, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, List.tail_cons]
        have hdisj_seg : ∀ v ∈ p1, v ∈ (basePath.drop i).take (j - i) → v = basePath[i]'hi_lt := by
          intro v hv1 hvs
          obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hvs
          rw [List.length_take, List.length_drop] at hr_lt
          rw [List.getElem_take, List.getElem_drop] at hr_eq
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · simpa using hr_eq.symm
          · exfalso; exact hp1_av (i + r) (by omega) (by omega) (hr_eq ▸ hv1)
        have happ := hp1.append (hvi_eq ▸ hseg_path) (hvi_eq ▸ hdisj_seg)
        rwa [htail_eq] at happ
    have hp1Star_disj_p2 : ∀ w ∈ p1Star, w ∈ p2 → w = x := by
      intro w hw1 hw2
      rcases List.mem_append.mp hw1 with hw1 | hw1
      · exact hdisj12 w hw1 hw2
      · obtain ⟨k, hk, hki, hkj, rfl⟩ := hseg_mem w hw1
        exact absurd (hp2_av k hk hki hw2) (by omega)
    have hp1Star_av : ∀ k (hk : k < basePath.length), j ≤ k → basePath[k] ∉ p1Star := by
      intro k hk hjk hmem
      rcases List.mem_append.mp hmem with hm | hm
      · exact hp1_av k hk (by omega) hm
      · obtain ⟨r, hr, _, hrj, heq⟩ := hseg_mem _ hm
        have := nodup_getElem_inj hbase.1 hr hk heq
        omega
    -- `bfsPath` succeeds because `vj` does not separate `x` from `y`.
    set srcs := (p1Star ++ p2).filter fun w => w != basePath[j]'hj_lt
    set tgts := basePath.drop (j + 1)
    set verts' := verts.filter fun v => v != basePath[j]'hj_lt
    have hx_srcs : x ∈ srcs := by
      refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, ?_⟩
      · cases hp : p1Star with
        | nil => have := hp1Star_sp.2.1; simp [hp] at this
        | cons a r =>
          have := hp1Star_sp.2.1; rw [hp] at this
          simp only [List.head?_cons, Option.some.injEq] at this; subst this; simp
      · simp [hvj_ne_x.symm]
    have hy_tgts : y ∈ tgts := by
      rw [← hlast_eq, List.mem_iff_getElem]
      exact ⟨L - (j + 1), by rw [List.length_drop]; omega, by
        rw [List.getElem_drop]; congr 1; omega⟩
    obtain ⟨q0, hq0⟩ := hno_cut (basePath[j]'hj_lt) hvj_mem hvj_ne_x hvj_ne_y
    obtain ⟨q, hq_eq⟩ := bfsPath_isSome_of_path (hnd.filter _) hx_srcs hy_tgts hq0
    obtain ⟨w, hw_srcs, t, ht_tgts, hq_sp, hq_ns, hq_nt⟩ := bfsPath_spec (hnd.filter _) hq_eq
    have hw_ne_vj : w ≠ basePath[j]'hj_lt := by
      have := (List.mem_filter.mp hw_srcs).2; simpa using this
    have hw_in_u : w ∈ p1Star ∨ w ∈ p2 := List.mem_append.mp (List.mem_filter.mp hw_srcs).1
    obtain ⟨r0, hr0_lt, hr0_eq⟩ := List.mem_iff_getElem.mp ht_tgts
    rw [List.length_drop] at hr0_lt
    rw [List.getElem_drop] at hr0_eq
    set jp := j + 1 + r0
    have hjp_lt : jp < basePath.length := by omega
    have ht_eq : basePath[jp]'hjp_lt = t := hr0_eq
    have hjp_idx : indexOfNat basePath t = jp := by
      rw [indexOfNat_eq_idxOf, ← ht_eq, List.Nodup.idxOf_getElem hbase.1 jp hjp_lt]
    have hq_verts : IsSimplePath verts edges q w (basePath.getD jp 0) := by
      rw [basePath_getD_eq hjp_lt, ht_eq]
      exact ⟨hq_sp.1, hq_sp.2.1, hq_sp.2.2.1,
        fun v hv => (List.mem_filter.mp (hq_sp.2.2.2.1 v hv)).1, hq_sp.2.2.2.2⟩
    have hvj_not_q : basePath[j]'hj_lt ∉ q := fun h => by
      have := (List.mem_filter.mp (hq_sp.2.2.2.1 _ h)).2; simp at this
    have hq_tail_disj_u : ∀ v ∈ q.tail, v ∉ p1Star ∧ v ∉ p2 := fun v hv => by
      have hv_ns := hq_ns v hv
      have hv_ne_vj : v ≠ basePath[j]'hj_lt := fun h => hvj_not_q (h ▸ List.mem_of_mem_tail hv)
      constructor
      · intro h; exact hv_ns (List.mem_filter.mpr ⟨List.mem_append_left _ h, by simp [hv_ne_vj]⟩)
      · intro h; exact hv_ns (List.mem_filter.mpr ⟨List.mem_append_right _ h, by simp [hv_ne_vj]⟩)
    have hq_tail_tgts : ∀ k (hk : k < basePath.length), j < k → basePath[k] ∈ q.tail → k = jp := by
      intro k hk hkj hv
      by_contra hkjp
      have hmem_t : basePath[k] ∈ tgts := by
        rw [List.mem_iff_getElem]
        exact ⟨k - (j + 1), by rw [List.length_drop]; omega, by
          rw [List.getElem_drop]; congr 1; omega⟩
      have hne_t : basePath[k] ≠ t := fun heq => by
        rw [← ht_eq] at heq
        exact hkjp (nodup_getElem_inj hbase.1 hk hjp_lt heq)
      have hq_ne : q ≠ [] := fun h => by have := hq_sp.2.1; simp [h] at this
      have hlast_q : q.getLast hq_ne = t := by
        have h1 := List.getLast?_eq_some_getLast hq_ne
        rw [hq_sp.2.2.1, Option.some.injEq] at h1; exact h1.symm
      have hmem_q : basePath[k] ∈ q := List.mem_of_mem_tail hv
      have hdl : basePath[k] ∈ q.dropLast := by
        have hsp := List.dropLast_append_getLast hq_ne
        rw [hlast_q] at hsp
        rw [← hsp, List.mem_append, List.mem_singleton] at hmem_q
        exact hmem_q.resolve_right hne_t
      exact hq_nt _ hdl hmem_t
    have hq_disj_u : ∀ v ∈ q, (v ∈ p1Star ∨ v ∈ p2) → v = w := by
      intro v hvq hvu
      cases hq_def : q with
      | nil => simp [hq_def] at hvq
      | cons a r =>
        rw [hq_def] at hvq
        have ha : a = w := by
          have := hq_sp.2.1; rw [hq_def] at this
          simp only [List.head?_cons, Option.some.injEq] at this; exact this
        subst ha
        rcases List.mem_cons.mp hvq with rfl | hvr
        · rfl
        · exfalso
          have htd := hq_tail_disj_u v (hq_def ▸ hvr)
          exact hvu.elim htd.1 htd.2
    rw [hvj_eq]
    change MengerInv verts edges basePath x y (step + 1)
      (match bfsPath (verts.filter fun v => v != basePath[j]'hj_lt) edges srcs tgts with
       | none => st
       | some q =>
         let w := q.head?.elim 0 id
         let vjp := q.getLast?.elim 0 id
         let jp := indexOfNat basePath vjp
         if p1Star.contains w then ((p2, takeUpTo p1Star w ++ q.tail), (j, jp))
         else ((p1Star ++ [basePath[j]'hj_lt], takeUpTo p2 w ++ q.tail), (j, jp)))
    rw [hq_eq]
    dsimp only
    simp only [hq_sp.2.1, hq_sp.2.2.1, Option.elim_some, id_eq, hjp_idx]
    by_cases hwin : w ∈ p1Star
    · have hcont : p1Star.contains w = true := List.contains_iff_mem.mpr hwin
      simp only [hcont, ↓reduceIte]
      unfold MengerInv; dsimp only
      obtain ⟨htup_sp, htup_sub, _⟩ := takeUpTo_spec hp1Star_sp hwin
      have hnew2 : IsSimplePath verts edges (takeUpTo p1Star w ++ q.tail) x (basePath.getD jp 0) :=
        htup_sp.append hq_verts (fun v hv1 hv2 => hq_disj_u v hv2 (Or.inl (htup_sub v hv1)))
      refine ⟨by omega, by omega, by omega, by omega, hp2, hnew2, ?_, ?_, ?_⟩
      · intro u hu1 hu2
        rcases List.mem_append.mp hu2 with hu2 | hu2
        · exact hp1Star_disj_p2 u (htup_sub u hu2) hu1
        · exact absurd hu1 (hq_tail_disj_u u hu2).2
      · intro k hk hkj hmem
        exact absurd (hp2_av k hk (by omega) hmem) (by omega)
      · intro k hk hkj hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact absurd (htup_sub _ hm) (hp1Star_av k hk (by omega))
        · exact hq_tail_tgts k hk hkj hm
    · have hcont : p1Star.contains w = false := by
        rw [Bool.eq_false_iff]; intro h; exact hwin (List.contains_iff_mem.mp h)
      simp only [hcont, Bool.false_eq_true, ↓reduceIte]
      unfold MengerInv; dsimp only
      have hw_p2 : w ∈ p2 := hw_in_u.resolve_left hwin
      obtain ⟨htup_sp, htup_sub, hvj_not_tup⟩ := takeUpTo_spec (hvj_eq ▸ hp2) hw_p2
      have hnew2 : IsSimplePath verts edges (takeUpTo p2 w ++ q.tail) x (basePath.getD jp 0) :=
        htup_sp.append hq_verts (fun v hv1 hv2 => hq_disj_u v hv2 (Or.inr (htup_sub v hv1)))
      have hadj_jm1_j : hasEdge edges (basePath[j - 1]'(by omega)) (basePath[j]'hj_lt) = true := by
        have hmem_pair :
            (basePath[j - 1]'(by omega), basePath[j]'hj_lt) ∈ pathAdjPairs basePath := by
          have haux : ∀ (l : List ℕ) (m : ℕ) (hm : m + 1 < l.length),
              (l[m], l[m + 1]) ∈ pathAdjPairs l := by
            intro l
            induction l with
            | nil => intro m hm; simp at hm
            | cons a r ihr =>
              intro m hm
              cases r with
              | nil => simp at hm
              | cons b s' =>
                cases m with
                | zero => simp
                | succ m => exact List.mem_cons_of_mem _ (ihr m (by simpa using hm))
          have := haux basePath (j - 1) (by omega)
          simpa only [show j - 1 + 1 = j by omega] using this
        exact hbase.2.2.2.2 _ hmem_pair
      have hstep_path : IsSimplePath verts edges [basePath[j - 1]'(by omega), basePath[j]'hj_lt]
          (basePath[j - 1]'(by omega)) (basePath[j]'hj_lt) := by
        have hne : basePath[j - 1]'(by omega) ≠ basePath[j]'hj_lt := fun heq => by
          have := nodup_getElem_inj hbase.1 (by omega) hj_lt heq
          omega
        refine ⟨by simp [hne], rfl, rfl, fun v hv => ?_, fun uv huv => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact hbase.2.2.2.1 _ (List.getElem_mem _)
          · exact hvj_mem
        · simp only [pathAdjPairs_cons_cons, pathAdjPairs_singleton, List.mem_singleton] at huv
          subst huv; exact hadj_jm1_j
      have hnew1 :
          IsSimplePath verts edges (p1Star ++ [basePath[j]'hj_lt]) x (basePath.getD j 0) := by
        rw [hvj_eq]
        simpa using hp1Star_sp.append hstep_path (fun v hv1 hv2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with rfl | rfl
          · rfl
          · exact absurd hv1 (hp1Star_av j hj_lt le_rfl))
      refine ⟨by omega, by omega, by omega, by omega, hnew1, hnew2, ?_, ?_, ?_⟩
      · intro u hu1 hu2
        rcases List.mem_append.mp hu1 with hu1 | hu1
        · rcases List.mem_append.mp hu2 with hu2 | hu2
          · exact hp1Star_disj_p2 u hu1 (htup_sub u hu2)
          · exact absurd hu1 (hq_tail_disj_u u hu2).1
        · simp only [List.mem_singleton] at hu1; subst hu1
          rcases List.mem_append.mp hu2 with hu2 | hu2
          · exact absurd hu2 (hvj_not_tup hw_ne_vj)
          · exact absurd (List.mem_of_mem_tail hu2) hvj_not_q
      · intro k hk hkj hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact hp1Star_av k hk (by omega) hm
        · simp only [List.mem_singleton] at hm
          have := nodup_getElem_inj hbase.1 hk hj_lt hm
          omega
      · intro k hk hkj hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact absurd (hp2_av k hk (by omega) (htup_sub _ hm)) (by omega)
        · exact hq_tail_tgts k hk hkj hm

/-- Correctness of `mengerTwoPaths`: produces two internally disjoint `x`-to-`y` simple paths in
`(verts, edges)` whenever `basePath` has length `≥ 3` and no single internal vertex separates `x`
from `y`. -/
theorem mengerTwoPaths_spec {verts : List ℕ} (hnd : verts.Nodup) {edges : List WEdge}
    {basePath : List ℕ} {x y : ℕ}
    (hbase : IsSimplePath verts edges basePath x y) (hlen : 3 ≤ basePath.length)
    (hno_cut : ∀ z ∈ verts, z ≠ x → z ≠ y →
      ∃ q, IsSimplePath (verts.filter fun v => v != z) edges q x y) :
    let res := mengerTwoPaths verts edges basePath
    IsSimplePath verts edges res.1 x y ∧
      IsSimplePath verts edges res.2 x y ∧
      ∀ v ∈ res.1, v ∈ res.2 → v = x ∨ v = y := by
  have hiter : ∀ k, MengerInv verts edges basePath x y k
      ((mengerStep verts edges basePath)^[k] (mengerInit verts edges basePath)) := by
    intro k
    induction k with
    | zero => exact mengerInv_init hnd hbase hlen hno_cut
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using mengerInv_step hnd hbase hlen hno_cut ih
  have hfin := hiter basePath.length
  set st := (mengerStep verts edges basePath)^[basePath.length] (mengerInit verts edges basePath)
  obtain ⟨hi1, hij, hjL, hmin, hp1, hp2, hdisj12, hp1_av, hp2_av⟩ := hfin
  have hj_eq_L : st.2.2 = basePath.length - 1 := by omega
  have hlast_eq : basePath.getD (basePath.length - 1) 0 = y := by
    rw [basePath_getD_eq (by omega)]
    have hne : basePath ≠ [] := by intro h; simp [h] at hlen
    have h1 := List.getLast?_eq_some_getLast hne
    rw [hbase.2.2.1, Option.some.injEq] at h1
    rw [← List.getLast_eq_getElem hne, h1]
  have hp2_xy : IsSimplePath verts edges st.1.2 x y := by
    rwa [hj_eq_L, hlast_eq] at hp2
  have hi_lt : st.2.1 < basePath.length := by omega
  have hdrop := drop_isSimplePath hbase hi_lt
  have htail : (basePath.drop st.2.1).tail = basePath.drop (st.2.1 + 1) := by
    rw [List.drop_eq_getElem_cons hi_lt, List.tail_cons]
  have hp1_xy : IsSimplePath verts edges (st.1.1 ++ basePath.drop (st.2.1 + 1)) x y := by
    rw [← htail]
    refine (basePath_getD_eq hi_lt ▸ hp1).append hdrop fun v hv1 hvd => ?_
    obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hvd
    rw [List.length_drop] at hr_lt
    rw [List.getElem_drop] at hr_eq
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa using hr_eq.symm
    · exfalso; exact hp1_av (st.2.1 + r) (by omega) (by omega) (hr_eq ▸ hv1)
  refine ⟨hp1_xy, hp2_xy, fun v hv1 hv2 => ?_⟩
  rcases List.mem_append.mp hv1 with hv1 | hv1
  · exact Or.inl (hdisj12 v hv1 hv2)
  · obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hv1
    rw [List.length_drop] at hr_lt
    rw [List.getElem_drop] at hr_eq
    change r < basePath.length - (st.2.1 + 1) at hr_lt
    have hr_bound : st.2.1 + 1 + r < basePath.length := by omega
    have hr_eq' : basePath[st.2.1 + 1 + r]'hr_bound = v := hr_eq
    have hk_eq := hp2_av (st.2.1 + 1 + r) hr_bound (by omega) (hr_eq' ▸ hv2)
    right
    have hget : basePath[st.2.1 + 1 + r]'hr_bound = basePath[basePath.length - 1]'(by omega) := by
      congr 1; omega
    rw [← hr_eq', hget, ← basePath_getD_eq (by omega), hlast_eq]

/-! ### 3. Polynomial-Time Computability of `mengerTwoPaths` -/

private theorem polyTime_congrM {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

private theorem computableInPolyTime_mengerInit :
    ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ => mengerInit p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat))
      encMengerState := by
  let encIn := encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat)
  have hverts : ComputableInPolyTime (fun p : (List ℕ × List WEdge) × List ℕ => p.1.1)
      encIn (encList encNat) := (fst _ _).comp (fst _ _)
  have hedges : ComputableInPolyTime (fun p : (List ℕ × List WEdge) × List ℕ => p.1.2)
      encIn (encList encWEdge) := (snd _ _).comp (fst _ _)
  have hbp : ComputableInPolyTime (fun p : (List ℕ × List WEdge) × List ℕ => p.2)
      encIn (encList encNat) := snd _ _
  have hx := listGetDWithInput hbp (const 0) 0
  have hv1 := listGetDWithInput hbp (const 1) 0
  have hverts' : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ =>
        p.1.1.filter fun v => v != p.2.getD 1 0) encIn (encList encNat) := by
    refine filterWithInput hverts ?_
    exact bool_not.comp ((snd encIn encNat).beq (hv1.comp (fst encIn encNat)))
  have hdrop2 := listDropWithInput hbp (const 2)
  have hbfs : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ =>
        bfsPath (p.1.1.filter fun v => v != p.2.getD 1 0) p.1.2 [p.2.getD 0 0] (p.2.drop 2))
      encIn (encOption (encList encNat)) :=
    polyTime_congrM (computableInPolyTime_bfsPath.comp
      ((hverts'.prod hedges).prod ((cons' hx (const [])).prod hdrop2))) fun _ => rfl
  have hp2 : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ =>
        (bfsPath (p.1.1.filter fun v => v != p.2.getD 1 0) p.1.2
          [p.2.getD 0 0] (p.2.drop 2)).elim [p.2.getD 0 0] id)
      encIn (encList encNat) :=
    optionElimWithInput
      (body := fun (_ : (List ℕ × List WEdge) × List ℕ) (l : List ℕ) => l)
      hbfs (cons' hx (const [])) (snd encIn (encList encNat))
  have hlast : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ =>
        ((bfsPath (p.1.1.filter fun v => v != p.2.getD 1 0) p.1.2
          [p.2.getD 0 0] (p.2.drop 2)).elim [p.2.getD 0 0] id).getLast?.elim (p.2.getD 0 0) id)
      encIn encNat := by
    have h1 := optionElimWithInput
      (body := fun (_ : (List ℕ × List WEdge) × List ℕ) (a : ℕ) => a)
      ((head? encNat).comp ((listReverse encNat).comp hp2)) hx (snd encIn encNat)
    exact polyTime_congrM h1 fun p => by
      dsimp only [Function.comp_def]; rw [List.head?_reverse]; rfl
  have hj := computableInPolyTime_indexOfNat.comp (hbp.prod hlast)
  exact polyTime_congrM (((cons' hx (cons' hv1 (const []))).prod hp2).prod ((const 1).prod hj))
    fun _ => rfl

private theorem computableInPolyTime_mengerStep :
    ComputableInPolyTime
      (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
        mengerStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat))
        encMengerState)
      encMengerState := by
  let encIn := encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat)
  let encQ := encPair encIn encMengerState
  have qV : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.1.1.1) encQ (encList encNat) := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have qE : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.1.1.2) encQ (encList encWEdge) := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have qB : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.1.2) encQ (encList encNat) := (snd _ _).comp (fst _ _)
  have qSt : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.2) encQ encMengerState := snd _ _
  have qP1 : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.2.1.1) encQ (encList encNat) :=
    (fst (encList encNat) (encList encNat)).comp
      ((fst (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)).comp qSt)
  have qP2 : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.2.1.2) encQ (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp
      ((fst (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)).comp qSt)
  have qI : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.2.2.1) encQ encUnary :=
    (fst encUnary encUnary).comp
      ((snd (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)).comp qSt)
  have qJ : ComputableInPolyTime (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
      q.2.2.2) encQ encUnary :=
    (snd encUnary encUnary).comp
      ((snd (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)).comp qSt)
  have qL := unary_sub' ((length_list encNat).comp qB) (const 1)
  have hcond := unary_le' qL qJ
  have qVj := listGetDWithInput qB qJ 0
  have qSeg := listTakeWithInput (listDropWithInput qB (unary_succ.comp qI))
    (unary_sub' qJ (unary_succ.comp qI))
  have qP1Star := (listAppend encNat).comp (qP1.prod qSeg)
  have qSrcs : ComputableInPolyTime
      (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
        ((q.2.1.1 ++ (q.1.2.drop (q.2.2.1 + 1)).take (q.2.2.2 - (q.2.2.1 + 1))) ++ q.2.1.2).filter
          fun w => w != q.1.2.getD q.2.2.2 0) encQ (encList encNat) := by
    refine filterWithInput ((listAppend encNat).comp (qP1Star.prod qP2)) ?_
    exact bool_not.comp ((snd encQ encNat).beq (qVj.comp (fst encQ encNat)))
  have qTgts := listDropWithInput qB (unary_succ.comp qJ)
  have qVerts' : ComputableInPolyTime
      (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
        q.1.1.1.filter fun v => v != q.1.2.getD q.2.2.2 0) encQ (encList encNat) := by
    refine filterWithInput qV ?_
    exact bool_not.comp ((snd encQ encNat).beq (qVj.comp (fst encQ encNat)))
  have qBfs : ComputableInPolyTime
      (fun q : ((List ℕ × List WEdge) × List ℕ) × MengerState =>
        bfsPath (q.1.1.1.filter fun v => v != q.1.2.getD q.2.2.2 0) q.1.1.2
          (((q.2.1.1 ++ (q.1.2.drop (q.2.2.1 + 1)).take (q.2.2.2 - (q.2.2.1 + 1))) ++
            q.2.1.2).filter fun w => w != q.1.2.getD q.2.2.2 0)
          (q.1.2.drop (q.2.2.2 + 1)))
      encQ (encOption (encList encNat)) :=
    polyTime_congrM (computableInPolyTime_bfsPath.comp
      ((qVerts'.prod qE).prod (qSrcs.prod qTgts))) fun _ => rfl
  have hsome : ComputableInPolyTime
      (fun r : (((List ℕ × List WEdge) × List ℕ) × MengerState) × List ℕ =>
        let p1Star := r.1.2.1.1 ++ (r.1.1.2.drop (r.1.2.2.1 + 1)).take
          (r.1.2.2.2 - (r.1.2.2.1 + 1))
        let w := r.2.head?.elim 0 id
        let vjp := r.2.getLast?.elim 0 id
        let jp := indexOfNat r.1.1.2 vjp
        if p1Star.contains w then
          ((r.1.2.1.2, takeUpTo p1Star w ++ r.2.tail), (r.1.2.2.2, jp))
        else
          ((p1Star ++ [r.1.1.2.getD r.1.2.2.2 0], takeUpTo r.1.2.1.2 w ++ r.2.tail),
            (r.1.2.2.2, jp)))
      (encPair encQ (encList encNat)) encMengerState := by
    have r1 := fst encQ (encList encNat)
    have rQ := snd encQ (encList encNat)
    have rP1Star := qP1Star.comp r1
    have rP2 := qP2.comp r1
    have rB := qB.comp r1
    have rJ := qJ.comp r1
    have rVj := qVj.comp r1
    have rW : ComputableInPolyTime
        (fun r : (((List ℕ × List WEdge) × List ℕ) × MengerState) × List ℕ =>
          r.2.head?.elim 0 id) (encPair encQ (encList encNat)) encNat :=
      optionElimWithInput
        (body := fun (_ : (((List ℕ × List WEdge) × List ℕ) × MengerState) × List ℕ) (a : ℕ) => a)
        ((head? encNat).comp rQ) (const 0) (snd _ _)
    have rVjp : ComputableInPolyTime
        (fun r : (((List ℕ × List WEdge) × List ℕ) × MengerState) × List ℕ =>
          r.2.getLast?.elim 0 id) (encPair encQ (encList encNat)) encNat := by
      have h1 := optionElimWithInput
        (body := fun (_ : (((List ℕ × List WEdge) × List ℕ) × MengerState) × List ℕ) (a : ℕ) => a)
        ((head? encNat).comp ((listReverse encNat).comp rQ)) (const 0) (snd _ _)
      exact polyTime_congrM h1 fun r => by
        dsimp only [Function.comp_def]; rw [List.head?_reverse]; rfl
    have rJp := computableInPolyTime_indexOfNat.comp (rB.prod rVjp)
    have rQtail := (listTail encNat).comp rQ
    have hbr1 := (rP2.prod ((listAppend encNat).comp
      ((computableInPolyTime_takeUpTo.comp (rP1Star.prod rW)).prod rQtail))).prod
      (rJ.prod rJp)
    have hbr2 := (((listAppend encNat).comp (rP1Star.prod (cons' rVj (const [])))).prod
      ((listAppend encNat).comp
        ((computableInPolyTime_takeUpTo.comp (rP2.prod rW)).prod rQtail))).prod
      (rJ.prod rJp)
    exact polyTime_congrM ((contains rP1Star rW).ite hbr1 hbr2) fun _ => rfl
  have hmatch := optionElimWithInput
    (body := fun (q : ((List ℕ × List WEdge) × List ℕ) × MengerState) (r : List ℕ) =>
      let p1Star := q.2.1.1 ++ (q.1.2.drop (q.2.2.1 + 1)).take (q.2.2.2 - (q.2.2.1 + 1))
      let w := r.head?.elim 0 id
      let vjp := r.getLast?.elim 0 id
      let jp := indexOfNat q.1.2 vjp
      if p1Star.contains w then
        ((q.2.1.2, takeUpTo p1Star w ++ r.tail), (q.2.2.2, jp))
      else
        ((p1Star ++ [q.1.2.getD q.2.2.2 0], takeUpTo q.2.1.2 w ++ r.tail),
          (q.2.2.2, jp))) qBfs qSt hsome
  exact polyTime_congrM (hcond.ite qSt hmatch) fun q => by
    unfold mengerStep; dsimp only [Function.comp_def]
    simp only [decide_eq_true_eq]
    by_cases hle : q.1.2.length - 1 ≤ q.2.2.2
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      cases hbf : bfsPath (q.1.1.1.filter fun v => v != q.1.2.getD q.2.2.2 0) q.1.1.2
        (((q.2.1.1 ++ (q.1.2.drop (q.2.2.1 + 1)).take (q.2.2.2 - (q.2.2.1 + 1))) ++
          q.2.1.2).filter fun w => w != q.1.2.getD q.2.2.2 0)
        (q.1.2.drop (q.2.2.2 + 1)) <;> rfl

theorem computableInPolyTime_mengerTwoPaths :
    ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ => mengerTwoPaths p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat))
      (encPair (encList encNat) (encList encNat)) := by
  let encIn := encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat)
  have hbp : ComputableInPolyTime (fun p : (List ℕ × List WEdge) × List ℕ => p.2)
      encIn (encList encNat) := snd _ _
  have hinit := computableInPolyTime_mengerInit
  have hstep := computableInPolyTime_mengerStep
  have hcount : ComputableInPolyTime (fun p : (List ℕ × List WEdge) × List ℕ => p.2.length)
      encIn encUnary := (length_list encNat).comp hbp
  have hloop : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ =>
        (mengerStep p.1.1 p.1.2 p.2)^[p.2.length] (mengerInit p.1.1 p.1.2 p.2))
      encIn encMengerState := by
    refine (iterateWith_spec
      (step := fun (p : (List ℕ × List WEdge) × List ℕ) (st : MengerState) =>
        mengerStep p.1.1 p.1.2 p.2 st)
      id' hcount hinit hstep
      (fun p k st =>
        let B := p.1.1.length + p.2.length + 2
        st.1.1.length ≤ (k + 1) * B ∧
        st.1.2.length ≤ (k + 1) * B ∧
        st.2.1 ≤ p.2.length + 1 ∧
        st.2.2 ≤ p.2.length + 1 ∧
        (∀ v ∈ st.1.1, v = 0 ∨ v ∈ p.1.1 ∨ v ∈ p.2) ∧
        (∀ v ∈ st.1.2, v = 0 ∨ v ∈ p.1.1 ∨ v ∈ p.2))
      (fun p => by
        unfold mengerInit; dsimp only
        have hgetD_mem : ∀ k, p.2.getD k 0 = 0 ∨ p.2.getD k 0 ∈ p.2 := fun k => by
          by_cases hk : k < p.2.length
          · right; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
          · left; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
        have hp2_bnd : ((bfsPath (p.1.1.filter fun v => v != p.2.getD 1 0) p.1.2
            [p.2.getD 0 0] (p.2.drop 2)).elim [p.2.getD 0 0] id).length ≤
            p.1.1.length + p.2.length + 2 ∧
            ∀ v ∈ (bfsPath (p.1.1.filter fun v => v != p.2.getD 1 0) p.1.2
              [p.2.getD 0 0] (p.2.drop 2)).elim [p.2.getD 0 0] id,
              v = 0 ∨ v ∈ p.1.1 ∨ v ∈ p.2 := by
          cases hbf : bfsPath (p.1.1.filter fun v => v != p.2.getD 1 0) p.1.2
              [p.2.getD 0 0] (p.2.drop 2) with
          | none =>
            refine ⟨by simp, fun v hv => ?_⟩
            simp only [Option.elim_none, List.mem_singleton] at hv; subst hv
            exact (hgetD_mem 0).elim Or.inl (Or.inr ∘ Or.inr)
          | some q =>
            obtain ⟨hql, hqm⟩ := bfsPath_length_and_mem hbf
            have hfl : (p.1.1.filter fun v => v != p.2.getD 1 0).length ≤ p.1.1.length :=
              List.length_filter_le _ _
            refine ⟨by simp; omega, fun v hv => ?_⟩
            simp only [Option.elim_some, id_eq] at hv
            exact Or.inr (Or.inl (List.mem_filter.mp (hqm v hv)).1)
        refine ⟨by simp, by simpa using hp2_bnd.1, by omega,
          by rw [indexOfNat_eq_idxOf]; exact List.idxOf_le_length.trans (by omega),
          fun v hv => ?_, hp2_bnd.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact (hgetD_mem 0).elim Or.inl (Or.inr ∘ Or.inr)
        · exact (hgetD_mem 1).elim Or.inl (Or.inr ∘ Or.inr))
      (fun p k st _ hinv => by
        obtain ⟨hl1, hl2, hi, hj, hm1, hm2⟩ := hinv
        unfold mengerStep
        dsimp only
        split_ifs with hdone
        · refine ⟨hl1.trans (by nlinarith), hl2.trans (by nlinarith), hi, hj, hm1, hm2⟩
        · cases hbf : bfsPath (p.1.1.filter fun v => v != p.2.getD st.2.2 0) p.1.2
              (((st.1.1 ++ (p.2.drop (st.2.1 + 1)).take (st.2.2 - (st.2.1 + 1))) ++
                st.1.2).filter fun w => w != p.2.getD st.2.2 0)
              (p.2.drop (st.2.2 + 1)) with
          | none => exact ⟨hl1.trans (by nlinarith), hl2.trans (by nlinarith), hi, hj, hm1, hm2⟩
          | some q =>
            obtain ⟨hql, hqm⟩ := bfsPath_length_and_mem hbf
            have hfl : (p.1.1.filter fun v => v != p.2.getD st.2.2 0).length ≤ p.1.1.length :=
              List.length_filter_le _ _
            have hql' : q.tail.length ≤ p.1.1.length + 1 := by
              rw [List.length_tail]; omega
            have hp1s_len : (st.1.1 ++ (p.2.drop (st.2.1 + 1)).take
                (st.2.2 - (st.2.1 + 1))).length ≤ (k + 1) * (p.1.1.length + p.2.length + 2) +
                p.2.length := by
              rw [List.length_append, List.length_take, List.length_drop]; omega
            have hp1s_mem : ∀ v ∈ st.1.1 ++ (p.2.drop (st.2.1 + 1)).take (st.2.2 - (st.2.1 + 1)),
                v = 0 ∨ v ∈ p.1.1 ∨ v ∈ p.2 := fun v hv => by
              rcases List.mem_append.mp hv with hv | hv
              · exact hm1 v hv
              · exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hv)))
            have hqt_mem : ∀ v ∈ q.tail, v = 0 ∨ v ∈ p.1.1 ∨ v ∈ p.2 := fun v hv =>
              Or.inr (Or.inl (List.mem_filter.mp (hqm v (List.mem_of_mem_tail hv))).1)
            have hvj_mem : p.2.getD st.2.2 0 = 0 ∨ p.2.getD st.2.2 0 ∈ p.1.1 ∨
                p.2.getD st.2.2 0 ∈ p.2 := by
              by_cases hk : st.2.2 < p.2.length
              · right; right; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
              · left; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
            dsimp only
            split_ifs
            · refine ⟨hl2.trans (by nlinarith), ?_, hj,
                by rw [indexOfNat_eq_idxOf]; exact List.idxOf_le_length.trans (by omega),
                hm2, fun v hv => ?_⟩
              · rw [List.length_append, takeUpTo_eq_take, List.length_take]
                have hmn := Nat.min_le_right
                  (indexOfNat (st.1.1 ++ (p.2.drop (st.2.1 + 1)).take (st.2.2 - (st.2.1 + 1)))
                    (q.head?.elim 0 id) + 1)
                  (st.1.1 ++ (p.2.drop (st.2.1 + 1)).take (st.2.2 - (st.2.1 + 1))).length
                nlinarith
              · rcases List.mem_append.mp hv with hv | hv
                · exact hp1s_mem v (List.mem_of_mem_take hv)
                · exact hqt_mem v hv
            · refine ⟨by rw [List.length_append, List.length_singleton]; nlinarith,
                ?_,
                hj, by rw [indexOfNat_eq_idxOf]; exact List.idxOf_le_length.trans (by omega),
                fun v hv => ?_, fun v hv => ?_⟩
              · rw [List.length_append, takeUpTo_eq_take, List.length_take]
                have hmn := Nat.min_le_right (indexOfNat st.1.2 (q.head?.elim 0 id) + 1)
                  st.1.2.length
                nlinarith
              · rcases List.mem_append.mp hv with hv | hv
                · exact hp1s_mem v hv
                · simp only [List.mem_singleton] at hv; exact hv ▸ hvj_mem
              · rcases List.mem_append.mp hv with hv | hv
                · exact hm2 v (List.mem_of_mem_take hv)
                · exact hqt_mem v hv)
      (size := fun p => 64 * ((encIn p).length + 1) ^ 3)
      (PolyBounded.of_forall_le 64 3 fun _ => le_rfl)
      (fun p k st hk hinv => by
        obtain ⟨hl1, hl2, hi, hj, hm1, hm2⟩ := hinv
        set L := (encIn p).length
        have hV_enc : (encList encNat p.1.1).length ≤ L := by
          dsimp only [L, encIn]; simp only [length_encPair]; omega
        have hB_enc : (encList encNat p.2).length ≤ L := by
          dsimp only [L, encIn]; simp only [length_encPair]; omega
        have hV_len : p.1.1.length ≤ L :=
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1.1).trans hV_enc
        have hB_len : p.2.length ≤ L :=
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2).trans hB_enc
        have hmem_enc : ∀ v, (v = 0 ∨ v ∈ p.1.1 ∨ v ∈ p.2) →
            (encNat v).length ≤ L + 1 := fun v hv => by
          rcases hv with rfl | hv | hv
          · change (Nat.bits 0).length ≤ L + 1; simp
          · exact ((SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
              p.1.1 v hv).trans hV_enc).trans (by omega)
          · exact ((SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
              p.2 v hv).trans hB_enc).trans (by omega)
        have hs1_len : st.1.1.length ≤ (L + 1) * (2 * L + 2) := by
          exact hl1.trans (Nat.mul_le_mul (by omega) (by omega))
        have hs2_len : st.1.2.length ≤ (L + 1) * (2 * L + 2) := by
          exact hl2.trans (Nat.mul_le_mul (by omega) (by omega))
        have he1 := (length_encList_le encNat st.1.1
          (fun v hv => hmem_enc v (hm1 v hv))).trans (Nat.mul_le_mul_right _ hs1_len)
        have he2 := (length_encList_le encNat st.1.2
          (fun v hv => hmem_enc v (hm2 v hv))).trans (Nat.mul_le_mul_right _ hs2_len)
        simp only [encMengerState, length_encPair, encUnary_apply, List.length_replicate]
        nlinarith [sq_nonneg L])).1
  unfold mengerTwoPaths
  have hst1 := (fst (encList encNat) (encList encNat)).comp
    ((fst (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)).comp hloop)
  have hst2 := (snd (encList encNat) (encList encNat)).comp
    ((fst (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)).comp hloop)
  have hsti := (fst encUnary encUnary).comp
    ((snd (encPair (encList encNat) (encList encNat)) (encPair encUnary encUnary)).comp hloop)
  exact ((listAppend encNat).comp
    (hst1.prod (listDropWithInput hbp (unary_succ.comp hsti)))).prod hst2

end Papers.arxiv_2503_17114
