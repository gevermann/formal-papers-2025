module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2504_12710.GrayCode

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Unitary Synthesis under Arbitrary Connected Graph Constraints (Section 3.6)

Formalizes Section 3.6 (`main.tex:465-478`) of `arXiv:2504.12710`: implementing any `n`-qudit
diagonal unitary on an arbitrary connected interaction graph `G : SimpleGraph (Fin n)` using only
`G`-nearest-neighbor `SUM_d` gates and single-qudit gates, with `O(d^{n-1})` total `SUM_d` gates
and `O(d^{n-1})` total size.

## Main definitions
* `forwardSumChain`, `stairSumCircuit`: stair-like nearest-neighbor circuit implementing a long-
  range `SUM_{u,v}` gate along any simple path in `G` using at most `4 * length` `SUM_d` gates
  and at most `8 * length` total gates (Fig. 9).

## Main results
* `tracks_stairSumCircuit`, `sumCount_stairSumCircuit_le`, `size_stairSumCircuit_le`,
  `allGates_stairSumCircuit`: correctness, nearest-neighbor validity, and linear gate bounds for
  the stair-like `SUM_d` circuit along any path in `G`.
* `exists_connected_prefix_order`: greedy connected-prefix vertex ordering of any connected graph
  on `Fin n`.
* `connectivity_diagUnitary_synthesis`: for prime `d`, `1 ≤ n`, any connected
  `G : SimpleGraph (Fin n)`, and any diagonal unitary `U`, there exists a `G`-nearest-neighbor
  circuit implementing `U` with at most `24 * d^(n - 1)` `SUM_d` gates and at most
  `50 * d^(n - 1)` total gates.
-/

public section

namespace Papers.arxiv_2504_12710

open scoped Matrix
open Matrix

/-! ### 1. Forward `SUM_d` chain and stair-like circuit along a path (Fig. 9) -/

/-- Chain of adjacent `SUM_d` gates `SUM_{v_0,v_1}, SUM_{v_1,v_2}, ..., SUM_{v_{k-1},v_k}` along
a nodup list of vertices. -/
def forwardSumChain {d N : ℕ} [NeZero d] :
    (vs : List (Fin N)) → vs.Nodup → QuditCircuit d N
  | [], _ => []
  | [_], _ => []
  | u :: v :: rest, hnd =>
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    QuditCircuit.ofGate (QuditGate.sum u v huv) ++
      forwardSumChain (v :: rest) (List.nodup_cons.mp hnd).2

/-- Linear wire-state update produced by `forwardSumChain vs`. -/
def forwardSumState {d n : ℕ} :
    List (Fin n) → (Fin n → Fin n → ZMod d) → (Fin n → Fin n → ZMod d)
  | [], st => st
  | [_], st => st
  | u :: v :: rest, st => forwardSumState (v :: rest) (Function.update st v (st v + st u))

private theorem tracks_forwardSumChain {d n : ℕ} [NeZero d] :
    ∀ (vs : List (Fin n)) (hnd : vs.Nodup) (st : Fin (n + 0) → Fin n → ZMod d),
      Tracks (m := 0) (forwardSumChain vs hnd) st (forwardSumState vs st) 0
  | [], _, st => tracks_nil st
  | [_], _, st => tracks_nil st
  | u :: v :: rest, hnd, st => by
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have h1 := tracks_sum (m := 0) st u v huv
    have h2 := tracks_forwardSumChain (v :: rest) (List.nodup_cons.mp hnd).2
      (Function.update st v (st v + st u))
    exact tracks_congr (tracks_append h1 h2) rfl (by simp)

private theorem forwardSumState_of_not_mem {d n : ℕ} :
    ∀ (vs : List (Fin n)) (st : Fin n → Fin n → ZMod d) {w : Fin n},
      w ∉ vs → forwardSumState vs st w = st w
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | u :: v :: rest, st, w, hw => by
    have hwv : w ≠ v := fun h ↦ hw (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    have hwr : w ∉ v :: rest := fun h ↦ hw (List.mem_cons_of_mem _ h)
    rw [forwardSumState, forwardSumState_of_not_mem (v :: rest) _ hwr, Function.update_of_ne hwv]

private theorem forwardSumState_getLast {d n : ℕ} :
    ∀ (vs : List (Fin n)) (hne : vs ≠ []), vs.Nodup → ∀ (st : Fin n → Fin n → ZMod d),
      forwardSumState vs st (vs.getLast hne) = (vs.map st).sum
  | [], hne, _, _ => absurd rfl hne
  | [u], _, _, st => by simp [forwardSumState]
  | u :: v :: rest, _, hnd, st => by
    have hnd' := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd'.2
    have hlast : (u :: v :: rest).getLast (List.cons_ne_nil _ _) =
        (v :: rest).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast, forwardSumState, forwardSumState_getLast (v :: rest) _ hnd'.2]
    have hmap : rest.map (Function.update st v (st v + st u)) = rest.map st := by
      refine List.map_congr_left fun w hw ↦ ?_
      have hne : w ≠ v := by intro h; subst h; exact hnd2.1 hw
      exact Function.update_of_ne hne _ _
    simp only [List.map_cons, Function.update_self, hmap, List.sum_cons]
    abel

private theorem forwardSumState_update_of_not_mem {d n : ℕ} :
    ∀ (vs : List (Fin n)) (st : Fin n → Fin n → ZMod d) {vL : Fin n},
      vL ∉ vs → ∀ val : Fin n → ZMod d,
        forwardSumState vs (Function.update st vL val) =
          Function.update (forwardSumState vs st) vL val
  | [], _, _, _, _ => rfl
  | [_], _, _, _, _ => rfl
  | u :: v :: rest, st, vL, hvL, val => by
    have hvu : vL ≠ u := fun h ↦ hvL (h ▸ List.mem_cons_self)
    have hvv : vL ≠ v := fun h ↦ hvL (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    have hvr : vL ∉ v :: rest := fun h ↦ hvL (List.mem_cons_of_mem _ h)
    rw [forwardSumState, forwardSumState, Function.update_of_ne hvv.symm,
      Function.update_of_ne hvu.symm, Function.update_comm hvv,
      forwardSumState_update_of_not_mem (v :: rest) _ hvr val]

private theorem tracks_adjoint_forwardSumChain {d n : ℕ} [NeZero d] (vs : List (Fin n))
    (hnd : vs.Nodup) (st : Fin (n + 0) → Fin n → ZMod d) {vL : Fin n} (hvL : vL ∉ vs)
    (val : Fin n → ZMod d) :
    Tracks (m := 0) (QuditCircuit.adjoint (forwardSumChain vs hnd))
      (Function.update (forwardSumState vs st) vL val)
      (Function.update st vL val) 0 := by
  have hf := tracks_forwardSumChain vs hnd (Function.update st vL val)
  rw [forwardSumState_update_of_not_mem vs st hvL val] at hf
  refine tracks_of_forall fun x ↦ ?_
  have hx := hf.apply x
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hx ⊢
  rw [QuditCircuit.eval_adjoint, ← hx, ← Cslib.Quantum.unitaryEquiv_mul, inv_mul_cancel,
    Cslib.Quantum.unitaryEquiv_one]

private theorem sumCount_forwardSumChain {d N : ℕ} [NeZero d] :
    ∀ (vs : List (Fin N)) (hnd : vs.Nodup),
      QuditCircuit.sumCount (forwardSumChain (d := d) vs hnd) = vs.length - 1
  | [], _ => by simp [forwardSumChain]
  | [_], _ => by simp [forwardSumChain]
  | u :: v :: rest, hnd => by
    rw [forwardSumChain, QuditCircuit.sumCount_append, QuditCircuit.sumCount_ofGate_sum,
      sumCount_forwardSumChain (v :: rest) (List.nodup_cons.mp hnd).2]
    simp; omega

private theorem size_forwardSumChain {d N : ℕ} [NeZero d] :
    ∀ (vs : List (Fin N)) (hnd : vs.Nodup),
      QuditCircuit.size (forwardSumChain (d := d) vs hnd) = vs.length - 1
  | [], _ => by simp [forwardSumChain]
  | [_], _ => by simp [forwardSumChain]
  | u :: v :: rest, hnd => by
    rw [forwardSumChain, QuditCircuit.size_append, QuditCircuit.size_ofGate,
      size_forwardSumChain (v :: rest) (List.nodup_cons.mp hnd).2]
    simp; omega

private theorem allGates_forwardSumChain {d N : ℕ} [NeZero d] {G : SimpleGraph (Fin N)} :
    ∀ (vs : List (Fin N)) (hnd : vs.Nodup),
      vs.IsChain G.Adj →
      QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) (forwardSumChain (d := d) vs hnd)
  | [], _, _ => QuditCircuit.allGates_nil _
  | [_], _, _ => QuditCircuit.allGates_nil _
  | u :: v :: rest, hnd, hch => by
    have hch' := List.isChain_cons_cons.mp hch
    rw [forwardSumChain]
    refine QuditCircuit.allGates_append ?_ (allGates_forwardSumChain (v :: rest) _ hch'.2)
    rw [QuditCircuit.allGates_ofGate, QuditGate.isNearestNeighbor_sum]
    exact hch'.1

/-- Stair-like nearest-neighbor circuit implementing `SUM_{v_0, v_L}` along a simple path
`v_0 :: ... :: v_L` (with `L ≥ 1`) in `G` (Section 3.6, Fig. 9). -/
noncomputable def stairSumCircuit {d N : ℕ} [NeZero d] (vs : List (Fin N)) (vL : Fin N)
    (hne : vs ≠ []) (hnd : vs.Nodup) (hvL : vL ∉ vs) : QuditCircuit d N :=
  let vLast : Fin N := vs.getLast hne
  have hneLast : vLast ≠ vL := fun h ↦ hvL (h ▸ List.getLast_mem hne)
  match vs, hne, hnd, hvL with
  | [v0], _, _, hvL' =>
    have h0L : v0 ≠ vL := fun h ↦ hvL' (h ▸ List.mem_cons_self)
    QuditCircuit.ofGate (QuditGate.sum v0 vL h0L)
  | v0 :: v1 :: rest, _, hnd', _ =>
    let tail := v1 :: rest
    have hndTail : tail.Nodup := (List.nodup_cons.mp hnd').2
    let F := forwardSumChain (d := d) (v0 :: tail) hnd'
    let F' := forwardSumChain (d := d) tail hndTail
    F ++ QuditCircuit.ofGate (QuditGate.sum vLast vL hneLast) ++ QuditCircuit.adjoint F ++
      F' ++ QuditCircuit.sumInv vLast vL hneLast ++ QuditCircuit.adjoint F'

/-- Exact linear tracking for `stairSumCircuit`: adds wire `v_0` into `v_L` and restores all
other wires. -/
theorem tracks_stairSumCircuit {d n : ℕ} [NeZero d] (vs : List (Fin n)) (vL : Fin n)
    (hne : vs ≠ []) (hnd : vs.Nodup) (hvL : vL ∉ vs) (st : Fin (n + 0) → Fin n → ZMod d) :
    Tracks (m := 0) (stairSumCircuit vs vL hne hnd hvL) st
      (Function.update st vL (st vL + st (vs.head hne))) 0 := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v0 rest =>
    cases rest with
    | nil =>
      simpa [stairSumCircuit] using
        tracks_sum (m := 0) st v0 vL (fun h ↦ hvL (h ▸ List.mem_cons_self))
    | cons v1 rest' =>
      let tail := v1 :: rest'
      have hndTail : tail.Nodup := (List.nodup_cons.mp hnd).2
      have hvLTail : vL ∉ tail := fun h ↦ hvL (List.mem_cons_of_mem _ h)
      let vLast : Fin n := (v0 :: tail).getLast (List.cons_ne_nil _ _)
      have hLastEq : vLast = tail.getLast (List.cons_ne_nil _ _) := rfl
      have hneLast : vLast ≠ vL := fun h ↦ hvL (h ▸ List.getLast_mem _)
      let Sfull : Fin n → ZMod d := ((v0 :: tail).map st).sum
      let Stail : Fin n → ZMod d := (tail.map st).sum
      have hF := tracks_forwardSumChain (v0 :: tail) hnd st
      have hM1 := tracks_sum (m := 0) (forwardSumState (v0 :: tail) st) vLast vL hneLast
      have hM1' : Tracks (m := 0) (QuditCircuit.ofGate (QuditGate.sum vLast vL hneLast))
          (forwardSumState (v0 :: tail) st)
          (Function.update (forwardSumState (v0 :: tail) st) vL (st vL + Sfull)) 0 := by
        refine tracks_congr hM1 ?_ rfl
        rw [forwardSumState_of_not_mem (v0 :: tail) st hvL,
          forwardSumState_getLast (v0 :: tail) (List.cons_ne_nil _ _) hnd st]
      have hFadj := tracks_adjoint_forwardSumChain (v0 :: tail) hnd st hvL (st vL + Sfull)
      let stMid := Function.update st vL (st vL + Sfull)
      have hPart1 : Tracks (m := 0)
          (forwardSumChain (v0 :: tail) hnd ++
            QuditCircuit.ofGate (QuditGate.sum vLast vL hneLast) ++
            QuditCircuit.adjoint (forwardSumChain (v0 :: tail) hnd)) st stMid 0 :=
        tracks_congr (tracks_append (tracks_append hF hM1') hFadj) rfl (by simp)
      have hF' := tracks_forwardSumChain tail hndTail stMid
      have hM2 := tracks_sumInv (m := 0) (forwardSumState tail stMid) vLast vL hneLast
      have hM2_last : forwardSumState tail stMid vLast = Stail := by
        rw [hLastEq, forwardSumState_getLast tail (List.cons_ne_nil _ _) hndTail stMid]
        congr 1
        refine List.map_congr_left fun w hw ↦ ?_
        have hne : w ≠ vL := by intro h; subst h; exact hvLTail hw
        exact Function.update_of_ne hne _ _
      have hM2_vL : forwardSumState tail stMid vL = st vL + Sfull := by
        rw [forwardSumState_of_not_mem tail stMid hvLTail]
        simp [stMid]
      have hM2' : Tracks (m := 0) (QuditCircuit.sumInv vLast vL hneLast)
          (forwardSumState tail stMid)
          (Function.update (forwardSumState tail stMid) vL (st vL + st v0)) 0 := by
        refine tracks_congr hM2 ?_ rfl
        rw [hM2_vL, hM2_last]
        have hS : Sfull = st v0 + Stail := by simp [Sfull, Stail]
        rw [hS]
        congr 1
        abel
      have hF'adj := tracks_adjoint_forwardSumChain tail hndTail stMid hvLTail (st vL + st v0)
      have hstFinal : Function.update stMid vL (st vL + st v0) =
          Function.update st vL (st vL + st v0) := by
        simp [stMid]
      have hPart2 : Tracks (m := 0)
          (forwardSumChain tail hndTail ++ QuditCircuit.sumInv vLast vL hneLast ++
            QuditCircuit.adjoint (forwardSumChain tail hndTail))
          stMid (Function.update st vL (st vL + st v0)) 0 :=
        tracks_congr (tracks_append (tracks_append hF' hM2') hF'adj) hstFinal (by simp)
      simpa only [stairSumCircuit, List.head_cons, List.append_assoc] using
        tracks_congr (tracks_append hPart1 hPart2) rfl (by simp)

theorem sumCount_stairSumCircuit_le {d N : ℕ} [NeZero d] (vs : List (Fin N)) (vL : Fin N)
    (hne : vs ≠ []) (hnd : vs.Nodup) (hvL : vL ∉ vs) :
    QuditCircuit.sumCount (stairSumCircuit (d := d) vs vL hne hnd hvL) ≤ 4 * vs.length := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v0 rest =>
    cases rest with
    | nil => simp [stairSumCircuit]
    | cons v1 rest' =>
      simp only [stairSumCircuit, QuditCircuit.sumCount_append, QuditCircuit.sumCount_adjoint,
        QuditCircuit.sumCount_ofGate_sum, sumCount_forwardSumChain, QuditCircuit.sumCount_sumInv,
        List.length_cons]
      omega

theorem size_stairSumCircuit_le {d N : ℕ} [NeZero d] (vs : List (Fin N)) (vL : Fin N)
    (hne : vs ≠ []) (hnd : vs.Nodup) (hvL : vL ∉ vs) :
    QuditCircuit.size (stairSumCircuit (d := d) vs vL hne hnd hvL) ≤ 8 * vs.length := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v0 rest =>
    cases rest with
    | nil => simp [stairSumCircuit]
    | cons v1 rest' =>
      simp only [stairSumCircuit, QuditCircuit.size_append, QuditCircuit.size_ofGate,
        QuditCircuit.size_sumInv]
      have h1 := QuditCircuit.size_adjoint_le (forwardSumChain (d := d) (v0 :: v1 :: rest') hnd)
      have h2 := QuditCircuit.size_adjoint_le
        (forwardSumChain (d := d) (v1 :: rest') (List.nodup_cons.mp hnd).2)
      simp_rw [size_forwardSumChain] at h1 h2 ⊢
      simp only [List.length_cons] at h1 h2 ⊢
      omega

theorem allGates_stairSumCircuit {d N : ℕ} [NeZero d] {G : SimpleGraph (Fin N)}
    (vs : List (Fin N)) (vL : Fin N) (hne : vs ≠ []) (hnd : vs.Nodup) (hvL : vL ∉ vs)
    (hch : vs.IsChain G.Adj) (hadj : G.Adj (vs.getLast hne) vL) :
    QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G)
      (stairSumCircuit (d := d) vs vL hne hnd hvL) := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v0 rest =>
    cases rest with
    | nil =>
      rw [stairSumCircuit, QuditCircuit.allGates_ofGate, QuditGate.isNearestNeighbor_sum]
      simpa using hadj
    | cons v1 rest' =>
      have hchTail : (v1 :: rest').IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
      have hF : QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G)
          (forwardSumChain (d := d) (v0 :: v1 :: rest') hnd) :=
        allGates_forwardSumChain _ hnd hch
      have hF' : QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G)
          (forwardSumChain (d := d) (v1 :: rest') (List.nodup_cons.mp hnd).2) :=
        allGates_forwardSumChain _ _ hchTail
      let vLast : Fin N := (v0 :: v1 :: rest').getLast (List.cons_ne_nil _ _)
      have hneLast : vLast ≠ vL := fun h ↦ hvL (h ▸ List.getLast_mem _)
      have hM1 : QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G)
          (QuditCircuit.ofGate (QuditGate.sum (d := d) vLast vL hneLast)) := by
        rw [QuditCircuit.allGates_ofGate, QuditGate.isNearestNeighbor_sum]; exact hadj
      have hM2 : QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G)
          (QuditCircuit.sumInv (d := d) vLast vL hneLast) :=
        QuditCircuit.allGates_sumInv_nearestNeighbor _ _ _ hadj
      simp only [stairSumCircuit]
      exact QuditCircuit.allGates_append
        (QuditCircuit.allGates_append
          (QuditCircuit.allGates_append
            (QuditCircuit.allGates_append
              (QuditCircuit.allGates_append hF hM1)
              (QuditCircuit.allGates_adjoint_nearestNeighbor hF)) hF') hM2)
        (QuditCircuit.allGates_adjoint_nearestNeighbor hF')

/-! ### 2. Connected-prefix ordering and rank-distance bound in connected graphs -/

private theorem exists_edge_leaving_set {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u w : V} (hu : u ∈ S) (hw : w ∉ S) (p : G.Walk u w) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact absurd hu hw
  | cons hadj p' ih =>
    rename_i a b c
    by_cases hb : b ∈ S
    · exact ih hb hw
    · exact ⟨a, hu, b, hb, hadj⟩

/-- Every connected graph `G` on `Fin n` (`1 ≤ n`) admits a vertex ordering `e : Fin n ≃ Fin n`
such that every prefix `{e 0, ..., e k}` induces a connected subgraph (every `e k` with `k ≥ 1`
has an earlier neighbor `e j`, `j < k`). -/
theorem exists_connected_prefix_order {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) :
    ∃ e : Fin n ≃ Fin n, ∀ k : Fin n, 1 ≤ k.1 → ∃ j : Fin n, j.1 < k.1 ∧ G.Adj (e j) (e k) := by
  have hbuild : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ f : Fin m ↪ Fin n,
        ∀ k : Fin m, 1 ≤ k.1 → ∃ j : Fin m, j.1 < k.1 ∧ G.Adj (f j) (f k) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ hmn
      cases m with
      | zero =>
        refine ⟨⟨fun _ ↦ ⟨0, hn⟩, fun a b _ ↦ by ext; omega⟩, fun k hk ↦ by omega⟩
      | succ m' =>
        rcases ih (by omega) (by omega) with ⟨f, hf⟩
        let S : Finset (Fin n) := Finset.univ.image f
        have hScard : S.card = m' + 1 := by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
        have hexw : ∃ w : Fin n, w ∉ S := by
          by_contra hall; push Not at hall
          have hsub : Finset.univ ⊆ S := fun w _ ↦ hall w
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin, hScard] at hle
          omega
        rcases hexw with ⟨w, hw⟩
        have h0mem : f ⟨0, by omega⟩ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
        obtain ⟨p⟩ := hG (f ⟨0, by omega⟩) w
        rcases exists_edge_leaving_set h0mem hw p with ⟨x, hx, y, hy, hxy⟩
        rcases Finset.mem_image.mp hx with ⟨j0, _, rfl⟩
        let f' : Fin (m' + 2) → Fin n := fun i ↦
          if hi : i.1 < m' + 1 then f ⟨i.1, hi⟩ else y
        have hf'_inj : Function.Injective f' := by
          intro a b hab
          simp only [f'] at hab
          split_ifs at hab with ha hb
          · have h1 := f.injective hab
            exact Fin.ext (by simpa using congr_arg Fin.val h1)
          · exact absurd (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hy
          · exact absurd (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hy
          · ext; omega
        refine ⟨⟨f', hf'_inj⟩, fun k hk ↦ ?_⟩
        by_cases hkl : k.1 < m' + 1
        · rcases hf ⟨k.1, hkl⟩ hk with ⟨j, hjlt, hjadj⟩
          refine ⟨⟨j.1, by omega⟩, hjlt, ?_⟩
          have hjlt' : j.1 < m' + 1 := j.2
          simp only [Function.Embedding.coeFn_mk, f', hjlt', hkl, ↓reduceDIte]
          exact hjadj
        · have hj0lt : j0.1 < m' + 1 := j0.2
          refine ⟨⟨j0.1, by omega⟩, by dsimp only; omega, ?_⟩
          simp only [Function.Embedding.coeFn_mk, f', hj0lt, hkl, ↓reduceDIte]
          exact hxy
  rcases hbuild n hn le_rfl with ⟨f, hf⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, hf⟩

/-- In a connected graph `H` with vertices sorted by non-decreasing distance from a root `t`,
the `r`-th non-root vertex has distance at most `r + 1` from `t`. -/
private theorem sorted_dist_le_add_one {V : Type*}
    {H : SimpleGraph V} (hH : H.Connected) (t : V) {k : ℕ}
    (u : Fin k ↪ V)
    (hsurj : ∀ v : V, v ≠ t → ∃ i : Fin k, u i = v)
    (hmono : Monotone fun i : Fin k ↦ H.dist t (u i)) (r : Fin k) :
    H.dist t (u r) ≤ r.1 + 1 := by
  classical
  set d := H.dist t (u r)
  by_cases hd0 : d = 0
  · omega
  · have hdpos : 1 ≤ d := by omega
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist t (u r)
    have hget_dist : ∀ s ≤ d, H.dist t (p.getVert s) = s := fun s hs ↦ by
      have hle1 : H.dist t (p.getVert s) ≤ s := by
        have h1 : H.dist t (p.getVert s) ≤ (p.take s).length := SimpleGraph.dist_le (p.take s)
        exact (by simpa [hp] using h1 : H.dist t (p.getVert s) ≤ s ∧ _).1
      have hle2 : d ≤ H.dist t (p.getVert s) + (d - s) := by
        have hdrop : H.dist (p.getVert s) (u r) ≤ d - s := by
          simpa [hp] using SimpleGraph.dist_le (p.drop s)
        have htri := hH.dist_triangle (u := t) (v := p.getVert s) (w := u r)
        omega
      omega
    let g : Fin (d - 1) → Fin k := fun j ↦
      have hne : p.getVert (j.1 + 1) ≠ t := by
        intro heq
        have h1 := hget_dist (j.1 + 1) (by omega)
        rw [heq, SimpleGraph.dist_self] at h1
        omega
      (hsurj (p.getVert (j.1 + 1)) hne).choose
    have hg_dist : ∀ j : Fin (d - 1), H.dist t (u (g j)) = j.1 + 1 := fun j ↦ by
      have hne : p.getVert (j.1 + 1) ≠ t := by
        intro heq
        have h1 := hget_dist (j.1 + 1) (by omega)
        rw [heq, SimpleGraph.dist_self] at h1
        omega
      have hspec : u (g j) = p.getVert (j.1 + 1) := (hsurj (p.getVert (j.1 + 1)) hne).choose_spec
      rw [hspec, hget_dist (j.1 + 1) (by omega)]
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ h
      have h1 := hg_dist j₁
      have h2 := hg_dist j₂
      rw [h] at h1
      ext; omega
    have hg_lt : ∀ j : Fin (d - 1), (g j).1 < r.1 := fun j ↦ by
      by_contra hge; push Not at hge
      have hle : H.dist t (u r) ≤ H.dist t (u (g j)) := hmono hge
      rw [hg_dist j] at hle
      change d ≤ j.1 + 1 at hle
      omega
    have hsub : (Finset.univ.image g) ⊆ Finset.univ.filter (fun i : Fin k ↦ i.1 < r.1) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_lt j⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.1 < r.1).card = r.1 := by
      have hbij : (Finset.univ.filter fun i : Fin k ↦ i.1 < r.1).card =
          (Finset.range r.1).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha; rw [Finset.mem_range] at ha
          exact ⟨⟨a, lt_trans ha r.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hfilt] at hcard_le
    have hd_le : d ≤ r.1 + 1 := by omega
    exact hd_le

/-! ### 3. Algebraic weighted-sum identity and nearest-neighbor synthesis (Section 3.6) -/

private theorem weighted_geom_sum_bound (d : ℕ) (hd : 1 < d) :
    ∀ k : ℕ, (d - 1) * (∑ r ∈ Finset.range k, (r + 1) * d ^ (k - 1 - r)) ≤ 2 * d ^ k := by
  have hid : ∀ k : ℕ,
      (d - 1) * ((d - 1) * (∑ r ∈ Finset.range k, (r + 1) * d ^ (k - 1 - r))) + (k + 1) * d =
        d ^ (k + 1) + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : ∑ r ∈ Finset.range (k + 1), (r + 1) * d ^ (k - r) =
          d * (∑ r ∈ Finset.range k, (r + 1) * d ^ (k - 1 - r)) + (k + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hexp : k - r = (k - 1 - r) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      have hsub : k + 1 - 1 = k := by omega
      simp_rw [hsub]
      rw [hsplit]
      have hmul_eq : (d - 1) * ((d - 1) * (d *
          (∑ r ∈ Finset.range k, (r + 1) * d ^ (k - 1 - r)) + (k + 1))) =
          d * ((d - 1) * ((d - 1) * (∑ r ∈ Finset.range k, (r + 1) * d ^ (k - 1 - r)))) +
            (d - 1) * ((d - 1) * (k + 1)) := by ring
      rw [hmul_eq]
      have hd1 : d = (d - 1) + 1 := by omega
      have hstep : d * ((d - 1) * ((d - 1) * (∑ r ∈ Finset.range k, (r + 1) * d ^ (k - 1 - r)))) +
            d * ((k + 1) * d) = d * (d ^ (k + 1) + k) := by
        rw [← mul_add, ih]
      have hquad : (d - 1) * ((d - 1) * (k + 1)) + (k + 2) * d + d * k =
          d * ((k + 1) * d) + (k + 1) := by
        zify [show 1 ≤ d by omega]
        ring
      have hpow : d * d ^ (k + 1) = d ^ (k + 2) := (pow_succ' d (k + 1)).symm
      nlinarith
  intro k
  have h1 := hid k
  have hle : (d - 1) * ((d - 1) * (∑ r ∈ Finset.range k, (r + 1) * d ^ (k - 1 - r))) ≤
      d ^ (k + 1) := by
    have hkd : k ≤ (k + 1) * d := by nlinarith
    omega
  have h2 : d ^ (k + 1) ≤ (d - 1) * (2 * d ^ k) := by
    rw [pow_succ']
    have hd2 : d ≤ (d - 1) * 2 := by omega
    calc d * d ^ k ≤ ((d - 1) * 2) * d ^ k := Nat.mul_le_mul_right _ hd2
      _ = (d - 1) * (2 * d ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left (le_trans hle h2) (by omega : 0 < d - 1)

private theorem le_pow_pred {d : ℕ} (hd : 1 < d) : ∀ k : ℕ, 1 ≤ k → k ≤ d ^ (k - 1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp
    | succ k' =>
      have hk' := ih (by omega)
      have hsub : k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 := by omega
      rw [hsub, pow_succ']
      have h1 : 1 ≤ d ^ (k' + 1 - 1) := Nat.one_le_pow _ d (by omega)
      nlinarith

private theorem exists_simple_path_list {N : ℕ} {G : SimpleGraph (Fin N)} {u v : Fin N}
    (huv : u ≠ v) (p : G.Walk u v) :
    ∃ (vs : List (Fin N)) (hne : vs ≠ []),
      vs.Nodup ∧ v ∉ vs ∧
      vs.head hne = u ∧ vs.IsChain G.Adj ∧ G.Adj (vs.getLast hne) v ∧ vs.length ≤ p.length := by
  let q := p.toPath
  have hqlen : q.1.length ≤ p.length := SimpleGraph.Walk.length_bypass_le_length p
  have hqnd : q.1.support.Nodup := q.2.support_nodup
  have hqch : q.1.support.IsChain G.Adj := q.1.isChain_adj_support
  have hqlen_sup : q.1.support.length = q.1.length + 1 := SimpleGraph.Walk.length_support q.1
  have hqpos : 2 ≤ q.1.support.length := by
    have hpos : 1 ≤ q.1.length := by
      cases h : q.1 with
      | nil => exact absurd rfl huv
      | cons _ _ => simp
    omega
  let vs := q.1.support.dropLast
  have hsplit : vs ++ [v] = q.1.support := by
    have hlast : q.1.support.getLast (SimpleGraph.Walk.support_ne_nil q.1) = v :=
      SimpleGraph.Walk.getLast_support q.1
    conv_rhs => rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q.1), hlast]
  have hne : vs ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at hsplit
    have hlen1 : 1 = q.1.support.length := by simpa using congr_arg List.length hsplit
    omega
  have hnd_app := List.nodup_append.mp (hsplit ▸ hqnd)
  have hnd : vs.Nodup := hnd_app.1
  have hv : v ∉ vs := fun hmem ↦ hnd_app.2.2 v hmem v List.mem_cons_self rfl
  have hhead : vs.head hne = u := by
    have h1 := congr_arg (fun l ↦ l.head?) hsplit
    rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne,
      List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil q.1),
      SimpleGraph.Walk.head_support q.1] at h1
    exact Option.some.inj h1
  have hch_split := List.isChain_append.mp (hsplit ▸ hqch)
  have hch : vs.IsChain G.Adj := hch_split.1
  have hadj : G.Adj (vs.getLast hne) v := by
    have hgetLast : vs.getLast? = some (vs.getLast hne) := List.getLast?_eq_some_getLast hne
    exact hch_split.2.2 (vs.getLast hne) hgetLast v List.head?_cons
  have hvslen : vs.length ≤ p.length := by
    have h1 : vs.length + 1 = q.1.support.length := by
      have := congr_arg List.length hsplit
      simpa using this
    omega
  exact ⟨vs, hne, hnd, hv, hhead, hch, hadj, hvslen⟩

/-- **Section 3.6 Connectivity-Restricted Diagonal Unitary Synthesis (`main.tex:465-478`)**:
Over prime qudit dimension `d` and `1 ≤ n`, for ANY connected interaction graph
`G : SimpleGraph (Fin n)` and ANY `n`-qudit diagonal unitary `U`, there exists a circuit `C`
using ONLY `G`-nearest-neighbor `SUM_d` gates and single-qudit gates with
`sumCount C ≤ 24 * d^(n - 1)`, `size C ≤ 50 * d^(n - 1)`, and `QuditCircuit.eval C = U`. -/
theorem connectivity_diagUnitary_synthesis {d n : ℕ} [Fact (Nat.Prime d)] (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d n,
      QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) C ∧
      QuditCircuit.sumCount C ≤ 24 * d ^ (n - 1) ∧
      QuditCircuit.size C ≤ 50 * d ^ (n - 1) ∧
      QuditCircuit.eval C = U := by
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  have hd_pos : 0 < d := by omega
  rcases exists_diagUnitary_of_isDiagonal U hU with ⟨φ, rfl⟩
  rcases exists_connected_prefix_order hn G hG with ⟨e, he⟩
  -- Pull φ back along `e : Fin n ≃ Fin n` and decompose into projective lines.
  let φ' : (Fin n → ZMod d) → ℝ := fun y ↦ φ (y ∘ e.symm)
  rcases exists_projRep_phase_decomp φ' with ⟨θ, hθ0, hdecomp⟩
  -- Helper: reindex vector `v : Fin n → ZMod d` onto wires `e i`.
  let pushVec : (Fin n → ZMod d) → (Fin n → ZMod d) := fun v w ↦ v (e.symm w)
  have hpush_dot : ∀ v x : Fin n → ZMod d,
      dotProduct (pushVec v) x = dotProduct v (x ∘ e) := fun v x ↦ by
    simp only [dotProduct, pushVec, Function.comp_apply]
    have h := Equiv.sum_comp e fun w ↦ v (e.symm w) * x w
    simpa using h.symm
  -- For each `m : Fin n`, synthesize all lines in `projRepsAt d n m` using sorted paths in `H_m`.
  have hblock : ∀ m : Fin n,
      ∃ C : QuditCircuit d n,
        QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) C ∧
        QuditCircuit.sumCount C ≤ (if m.1 = 0 then 0 else 12 * d ^ m.1) ∧
        QuditCircuit.size C ≤ (if m.1 = 0 then 1 else 25 * d ^ m.1) ∧
        Tracks (m := 0) C (initWireState d n 0) (initWireState d n 0)
          (fun x ↦ ∑ v ∈ projRepsAt d n m, θ v (dotProduct (pushVec v) x)) := by
    intro m
    by_cases hm : 1 ≤ m.1
    · -- Connected induced subgraph `H_m` on `{e 0, ..., e m}`.
      let Sm : Set (Fin n) := {w : Fin n | (e.symm w).1 ≤ m.1}
      let Hm : SimpleGraph Sm := G.induce Sm
      have hmemSm : ∀ k : Fin n, k.1 ≤ m.1 → e k ∈ Sm := fun k hk ↦ by
        change (e.symm (e k)).1 ≤ m.1
        simpa using hk
      have h0Sm : e ⟨0, hn⟩ ∈ Sm := hmemSm ⟨0, hn⟩ (Nat.zero_le _)
      have hHm_conn : Hm.Connected := by
        have hreach : ∀ k : Fin n, (hk : k.1 ≤ m.1) →
            Hm.Reachable ⟨e ⟨0, hn⟩, h0Sm⟩ ⟨e k, hmemSm k hk⟩ := by
          intro k hk
          suffices h : ∀ t : ℕ, ∀ (ht : t ≤ m.1),
              Hm.Reachable ⟨e ⟨0, hn⟩, h0Sm⟩
                ⟨e ⟨t, lt_of_le_of_lt ht m.2⟩, hmemSm _ ht⟩ from h k.1 hk
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro ht
            cases t with
            | zero => exact SimpleGraph.Reachable.refl _
            | succ t' =>
              rcases he ⟨t' + 1, lt_of_le_of_lt ht m.2⟩ (by dsimp only; omega) with ⟨j, hjlt, hjadj⟩
              have hjlt' : j.1 < t' + 1 := hjlt
              have hjle : j.1 ≤ m.1 := by omega
              have hr := ih j.1 hjlt' hjle
              exact hr.trans (SimpleGraph.Adj.reachable hjadj)
        have : Nonempty Sm := ⟨⟨e ⟨0, hn⟩, h0Sm⟩⟩
        refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
        have hu' : (⟨u, hu⟩ : Sm) = ⟨e (e.symm u), hmemSm (e.symm u) hu⟩ := by simp
        have hv' : (⟨v, hv⟩ : Sm) = ⟨e (e.symm v), hmemSm (e.symm v) hv⟩ := by simp
        rw [hu', hv']
        exact (hreach (e.symm u) hu).symm.trans (hreach (e.symm v) hv)
      let root : Sm := ⟨e m, hmemSm m le_rfl⟩
      let rawCtrl : Fin m.1 → Sm := fun i ↦ ⟨e ⟨i.1, lt_trans i.2 m.2⟩, hmemSm _ (le_of_lt i.2)⟩
      let distFn : Fin m.1 → ℕ := fun i ↦ Hm.dist root (rawCtrl i)
      let π : Equiv.Perm (Fin m.1) := Tuple.sort distFn
      let ctrlSm : Fin m.1 ↪ Sm :=
        ⟨fun r ↦ rawCtrl (π r), fun a b hab ↦ by
          have h1 : e ⟨(π a).1, lt_trans (π a).2 m.2⟩ = e ⟨(π b).1, lt_trans (π b).2 m.2⟩ :=
            congr_arg Subtype.val hab
          exact π.injective (Fin.ext (by simpa using congr_arg Fin.val (e.injective h1)))⟩
      have hctrl_val : ∀ r : Fin m.1, (ctrlSm r).1 = e ⟨(π r).1, lt_trans (π r).2 m.2⟩ :=
        fun _ ↦ rfl
      have hctrl_ne : ∀ r : Fin m.1, ctrlSm r ≠ root := fun r h ↦ by
        have h1 := congr_arg Fin.val (e.injective (congr_arg Subtype.val h))
        dsimp [ctrlSm, rawCtrl, root] at h1
        have := (π r).2; omega
      have hctrl_surj : ∀ w : Sm, w ≠ root → ∃ r : Fin m.1, ctrlSm r = w := fun w hw ↦ by
        have hne : e.symm w.1 ≠ m := fun h ↦ hw (Subtype.ext (by
          change w.1 = e m; rw [← h, Equiv.apply_symm_apply]))
        have hlt : (e.symm w.1).1 < m.1 := by
          have hle : (e.symm w.1).1 ≤ m.1 := w.2
          have hnev : (e.symm w.1).1 ≠ m.1 := fun h ↦ hne (Fin.ext h)
          omega
        refine ⟨π.symm ⟨(e.symm w.1).1, hlt⟩, Subtype.ext ?_⟩
        rw [hctrl_val, Equiv.apply_symm_apply]
        simp
      have hdist_le : ∀ r : Fin m.1, Hm.dist root (ctrlSm r) ≤ r.1 + 1 :=
        sorted_dist_le_add_one hHm_conn root ctrlSm hctrl_surj (Tuple.monotone_sort distFn)
      -- Choose a nearest-neighbor stair circuit for every control index `r : Fin m.1`.
      have hstair : ∀ r : Fin m.1,
          ∃ Cstep : QuditCircuit d n,
            QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) Cstep ∧
            QuditCircuit.sumCount Cstep ≤ 4 * (r.1 + 1) ∧
            QuditCircuit.size Cstep ≤ 8 * (r.1 + 1) ∧
            ∀ st : Fin (n + 0) → Fin n → ZMod d,
              Tracks (m := 0) Cstep st
                (Function.update st (e m) (st (e m) + st (ctrlSm r).1)) 0 := by
        intro r
        obtain ⟨pH, hpH⟩ := hHm_conn.exists_walk_length_eq_dist root (ctrlSm r)
        let pG : G.Walk (ctrlSm r).1 (e m) :=
          (pH.reverse).map (SimpleGraph.Embedding.induce Sm).toHom
        have hpGlen : pG.length ≤ r.1 + 1 := by
          have hlen : pG.length = Hm.dist root (ctrlSm r) := by
            calc pG.length = pH.reverse.length := SimpleGraph.Walk.length_map _ _
              _ = pH.length := SimpleGraph.Walk.length_reverse pH
              _ = Hm.dist root (ctrlSm r) := hpH
          have hdl := hdist_le r
          omega
        have hne_v : (ctrlSm r).1 ≠ e m := fun h ↦ hctrl_ne r (Subtype.ext h)
        rcases exists_simple_path_list hne_v pG with
          ⟨vs, hne, hnd, hv, hhead, hch, hadj, hvslen⟩
        refine ⟨stairSumCircuit vs (e m) hne hnd hv,
          allGates_stairSumCircuit vs (e m) hne hnd hv hch hadj, ?_, ?_, ?_⟩
        · exact le_trans (sumCount_stairSumCircuit_le vs (e m) hne hnd hv) (by omega)
        · exact le_trans (size_stairSumCircuit_le vs (e m) hne hnd hv) (by omega)
        · intro st
          simpa [hhead] using tracks_stairSumCircuit vs (e m) hne hnd hv st
      choose Cstep hCstep_nn hCstep_sum hCstep_size hCstep_tr using hstair
      -- Permuted Gray code on coordinates `π`: step `b` increments `π (dAryGrayStep b)`.
      let grayVec : Fin (d ^ m.1) → (Fin n → ZMod d) := fun b ↦
        projRepOfPrefix m (fun i : Fin m.1 ↦ dAryGrayCode d m.1 b (π.symm i))
      let stepCircuit : Fin (d ^ m.1) → QuditCircuit d n := fun b ↦
        QuditCircuit.ofGate (QuditGate.single (e m) (rzGate (θ (grayVec b)))) ++
          Cstep (dAryGrayStep d m.1 hd hm b)
      let Cblock : QuditCircuit d n := (List.finRange (d ^ m.1)).flatMap stepCircuit
      refine ⟨Cblock, ?_, ?_, ?_, ?_⟩
      · rw [QuditCircuit.allGates_iff]
        intro L hL g hg
        rw [List.mem_flatMap] at hL
        rcases hL with ⟨b, _, hb⟩
        rcases List.mem_append.mp hb with hb1 | hb2
        · have hrz : QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G)
              (QuditCircuit.ofGate (QuditGate.single (e m) (rzGate (θ (grayVec b))))) := by
            rw [QuditCircuit.allGates_ofGate]; exact QuditGate.isNearestNeighbor_single _ _ _
          exact (QuditCircuit.allGates_iff _ _).mp hrz L hb1 g hg
        · exact (QuditCircuit.allGates_iff _ _).mp
            (hCstep_nn (dAryGrayStep d m.1 hd hm b)) L hb2 g hg
      · -- `sumCount Cblock ≤ 12 * d^m`
        have hflat_sum : ∀ (L : List (Fin (d ^ m.1))) (f : Fin (d ^ m.1) → QuditCircuit d n),
            QuditCircuit.sumCount (L.flatMap f) =
              (L.map fun b ↦ QuditCircuit.sumCount (f b)).sum := by
          intro L f; induction L with
          | nil => simp
          | cons a l ihl =>
            rw [List.flatMap_cons, QuditCircuit.sumCount_append, ihl, List.map_cons, List.sum_cons]
        have hstep_wt : ∑ b : Fin (d ^ m.1), ((dAryGrayStep d m.1 hd hm b).1 + 1) ≤
            3 * d ^ m.1 := by
          have hfiber : ∑ b : Fin (d ^ m.1), ((dAryGrayStep d m.1 hd hm b).1 + 1) =
              ∑ r : Fin m.1,
                (Finset.univ.filter fun b : Fin (d ^ m.1) ↦ dAryGrayStep d m.1 hd hm b = r).card *
                  (r.1 + 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := dAryGrayStep d m.1 hd hm)
              (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hcongr : ∑ b ∈ Finset.univ.filter (fun b ↦ dAryGrayStep d m.1 hd hm b = r),
                ((dAryGrayStep d m.1 hd hm b).1 + 1) =
                ∑ _b ∈ Finset.univ.filter (fun b ↦ dAryGrayStep d m.1 hd hm b = r), (r.1 + 1) :=
              Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
            rw [hcongr, Finset.sum_const, smul_eq_mul]
          rw [hfiber]
          let rLast : Fin m.1 := ⟨m.1 - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)]
          have hlast : (Finset.univ.filter fun b : Fin (d ^ m.1) ↦
              dAryGrayStep d m.1 hd hm b = rLast).card * (rLast.1 + 1) = d * m.1 := by
            rw [card_dAryGrayStep_eq_last hd hm]
            have : rLast.1 + 1 = m.1 := by dsimp [rLast]; omega
            rw [this]
          have hrest : ∑ r ∈ Finset.univ.erase rLast,
              (Finset.univ.filter fun b : Fin (d ^ m.1) ↦ dAryGrayStep d m.1 hd hm b = r).card *
                (r.1 + 1) ≤ 2 * d ^ m.1 := by
            have hsum_range : ∑ r ∈ Finset.univ.erase rLast,
                (Finset.univ.filter fun b : Fin (d ^ m.1) ↦ dAryGrayStep d m.1 hd hm b = r).card *
                  (r.1 + 1) =
                (d - 1) * ∑ r ∈ Finset.range (m.1 - 1), (r + 1) * d ^ (m.1 - 1 - r) := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
              · intro r hr
                rw [Finset.mem_erase] at hr
                have hne : r.1 ≠ m.1 - 1 := fun h ↦ hr.1 (Fin.ext h)
                exact Finset.mem_range.mpr (by omega)
              · intro r₁ _ r₂ _ h; exact Fin.ext h
              · intro k hk
                rw [Finset.mem_range] at hk
                refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
                intro h; have := congr_arg Fin.val h; dsimp [rLast] at this; omega
              · intro r hr
                rw [Finset.mem_erase] at hr
                have hne : r.1 ≠ m.1 - 1 := fun h ↦ hr.1 (Fin.ext h)
                rw [card_dAryGrayStep_eq_of_lt hd hm r (by omega)]
                ring
            rw [hsum_range]
            have hle_full : ∑ r ∈ Finset.range (m.1 - 1), (r + 1) * d ^ (m.1 - 1 - r) ≤
                ∑ r ∈ Finset.range m.1, (r + 1) * d ^ (m.1 - 1 - r) := by
              refine Finset.sum_le_sum_of_subset ?_
              intro k hk; rw [Finset.mem_range] at hk ⊢; omega
            exact le_trans (Nat.mul_le_mul_left _ hle_full) (weighted_geom_sum_bound d hd m.1)
          have hdm : d * m.1 ≤ d ^ m.1 := by
            have h1 := le_pow_pred hd m.1 hm
            calc d * m.1 ≤ d * d ^ (m.1 - 1) := Nat.mul_le_mul_left d h1
              _ = d ^ m.1 := by conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
          omega
        simp only [show m.1 ≠ 0 by omega, ↓reduceIte]
        rw [hflat_sum]
        have hto : (List.finRange (d ^ m.1)).toFinset = Finset.univ := by ext b; simp
        rw [← List.sum_toFinset _ (List.nodup_finRange _), hto]
        calc
          ∑ b : Fin (d ^ m.1), QuditCircuit.sumCount (stepCircuit b)
              ≤ ∑ b : Fin (d ^ m.1), 4 * ((dAryGrayStep d m.1 hd hm b).1 + 1) := by
                refine Finset.sum_le_sum fun b _ ↦ ?_
                simp only [stepCircuit, QuditCircuit.sumCount_append,
                  QuditCircuit.sumCount_ofGate_single, zero_add]
                exact hCstep_sum (dAryGrayStep d m.1 hd hm b)
          _ = 4 * ∑ b : Fin (d ^ m.1), ((dAryGrayStep d m.1 hd hm b).1 + 1) := by
                rw [Finset.mul_sum]
          _ ≤ 4 * (3 * d ^ m.1) := Nat.mul_le_mul_left 4 hstep_wt
          _ = 12 * d ^ m.1 := by ring
      · -- `size Cblock ≤ 25 * d^m`
        have hflat_size : ∀ (L : List (Fin (d ^ m.1))) (f : Fin (d ^ m.1) → QuditCircuit d n),
            QuditCircuit.size (L.flatMap f) = (L.map fun b ↦ QuditCircuit.size (f b)).sum := by
          intro L f; induction L with
          | nil => simp
          | cons a l ihl =>
            rw [List.flatMap_cons, QuditCircuit.size_append, ihl, List.map_cons, List.sum_cons]
        have hstep_wt : ∑ b : Fin (d ^ m.1), ((dAryGrayStep d m.1 hd hm b).1 + 1) ≤
            3 * d ^ m.1 := by
          have hfiber : ∑ b : Fin (d ^ m.1), ((dAryGrayStep d m.1 hd hm b).1 + 1) =
              ∑ r : Fin m.1,
                (Finset.univ.filter fun b : Fin (d ^ m.1) ↦ dAryGrayStep d m.1 hd hm b = r).card *
                  (r.1 + 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := dAryGrayStep d m.1 hd hm)
              (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hcongr : ∑ b ∈ Finset.univ.filter (fun b ↦ dAryGrayStep d m.1 hd hm b = r),
                ((dAryGrayStep d m.1 hd hm b).1 + 1) =
                ∑ _b ∈ Finset.univ.filter (fun b ↦ dAryGrayStep d m.1 hd hm b = r), (r.1 + 1) :=
              Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
            rw [hcongr, Finset.sum_const, smul_eq_mul]
          rw [hfiber]
          let rLast : Fin m.1 := ⟨m.1 - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)]
          have hlast : (Finset.univ.filter fun b : Fin (d ^ m.1) ↦
              dAryGrayStep d m.1 hd hm b = rLast).card * (rLast.1 + 1) = d * m.1 := by
            rw [card_dAryGrayStep_eq_last hd hm]
            have : rLast.1 + 1 = m.1 := by dsimp [rLast]; omega
            rw [this]
          have hrest : ∑ r ∈ Finset.univ.erase rLast,
              (Finset.univ.filter fun b : Fin (d ^ m.1) ↦ dAryGrayStep d m.1 hd hm b = r).card *
                (r.1 + 1) ≤ 2 * d ^ m.1 := by
            have hsum_range : ∑ r ∈ Finset.univ.erase rLast,
                (Finset.univ.filter fun b : Fin (d ^ m.1) ↦ dAryGrayStep d m.1 hd hm b = r).card *
                  (r.1 + 1) =
                (d - 1) * ∑ r ∈ Finset.range (m.1 - 1), (r + 1) * d ^ (m.1 - 1 - r) := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
              · intro r hr
                rw [Finset.mem_erase] at hr
                have hne : r.1 ≠ m.1 - 1 := fun h ↦ hr.1 (Fin.ext h)
                exact Finset.mem_range.mpr (by omega)
              · intro r₁ _ r₂ _ h; exact Fin.ext h
              · intro k hk
                rw [Finset.mem_range] at hk
                refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
                intro h; have := congr_arg Fin.val h; dsimp [rLast] at this; omega
              · intro r hr
                rw [Finset.mem_erase] at hr
                have hne : r.1 ≠ m.1 - 1 := fun h ↦ hr.1 (Fin.ext h)
                rw [card_dAryGrayStep_eq_of_lt hd hm r (by omega)]
                ring
            rw [hsum_range]
            have hle_full : ∑ r ∈ Finset.range (m.1 - 1), (r + 1) * d ^ (m.1 - 1 - r) ≤
                ∑ r ∈ Finset.range m.1, (r + 1) * d ^ (m.1 - 1 - r) := by
              refine Finset.sum_le_sum_of_subset ?_
              intro k hk; rw [Finset.mem_range] at hk ⊢; omega
            exact le_trans (Nat.mul_le_mul_left _ hle_full) (weighted_geom_sum_bound d hd m.1)
          have hdm : d * m.1 ≤ d ^ m.1 := by
            have h1 := le_pow_pred hd m.1 hm
            calc d * m.1 ≤ d * d ^ (m.1 - 1) := Nat.mul_le_mul_left d h1
              _ = d ^ m.1 := by conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
          omega
        simp only [show m.1 ≠ 0 by omega, ↓reduceIte]
        rw [hflat_size]
        have hto : (List.finRange (d ^ m.1)).toFinset = Finset.univ := by ext b; simp
        rw [← List.sum_toFinset _ (List.nodup_finRange _), hto]
        calc
          ∑ b : Fin (d ^ m.1), QuditCircuit.size (stepCircuit b)
              ≤ ∑ b : Fin (d ^ m.1), (1 + 8 * ((dAryGrayStep d m.1 hd hm b).1 + 1)) := by
                refine Finset.sum_le_sum fun b _ ↦ ?_
                simp only [stepCircuit, QuditCircuit.size_append, QuditCircuit.size_ofGate]
                have := hCstep_size (dAryGrayStep d m.1 hd hm b)
                omega
          _ = d ^ m.1 + 8 * ∑ b : Fin (d ^ m.1), ((dAryGrayStep d m.1 hd hm b).1 + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one, ← Finset.mul_sum]
          _ ≤ d ^ m.1 + 8 * (3 * d ^ m.1) := Nat.add_le_add_left (Nat.mul_le_mul_left 8 hstep_wt) _
          _ = 25 * d ^ m.1 := by ring
      · -- Linear-phase tracking for `Cblock`
        let stateAt : ℕ → Fin (n + 0) → Fin n → ZMod d := fun t ↦
          let b : Fin (d ^ m.1) := ⟨t % d ^ m.1, Nat.mod_lt _ (pow_pos hd_pos m.1)⟩
          Function.update (initWireState d n 0) (e m) (pushVec (grayVec b))
        have hgray0 : ∀ hp : 0 < d ^ m.1,
            pushVec (grayVec ⟨0, hp⟩) = Pi.single (e m) 1 := fun hp ↦ by
          ext w
          simp only [pushVec, grayVec, dAryGrayCode_zero d m.1 hp, Pi.zero_apply]
          have h0 : (fun _ : Fin m.1 ↦ (0 : ZMod d)) = 0 := rfl
          rw [h0, projRepOfPrefix_zero]
          simp only [Pi.single_apply]
          by_cases hw : w = e m
          · subst hw; simp
          · have hne : e.symm w ≠ m := fun h ↦ hw (by rw [← h, Equiv.apply_symm_apply])
            simp [hw, hne]
        have hst0 : stateAt 0 = initWireState d n 0 := by
          ext w j
          simp only [stateAt]
          by_cases hw : w = e m
          · subst w
            simp only [Function.update_self, Nat.zero_mod, hgray0, initWireState_apply, (e m).2,
              ↓reduceDIte]
          · simp [hw]
        have hst_end : stateAt (d ^ m.1) = initWireState d n 0 := by
          ext w j
          simp only [stateAt]
          by_cases hw : w = e m
          · subst w
            simp only [Function.update_self, Nat.mod_self, hgray0, initWireState_apply, (e m).2,
              ↓reduceDIte]
          · simp [hw]
        have hstep_tr : ∀ t (ht : t < d ^ m.1),
            let b : Fin (d ^ m.1) := ⟨t, ht⟩
            Tracks (m := 0) (stepCircuit b) (stateAt t) (stateAt (t + 1))
              (fun x ↦ θ (grayVec b) (dotProduct (pushVec (grayVec b)) x)) := by
          intro t ht b
          have h1 := tracks_rzGate (m := 0) (stateAt t) (e m) (θ (grayVec b))
          have h2 := hCstep_tr (dAryGrayStep d m.1 hd hm b) (stateAt t)
          refine tracks_congr (tracks_append h1 h2) ?_ ?_
          · ext w j
            have hcur : (⟨t % d ^ m.1, Nat.mod_lt _ (pow_pos hd_pos m.1)⟩ : Fin (d ^ m.1)) = b :=
              Fin.ext (Nat.mod_eq_of_lt ht)
            by_cases hw : w = e m
            · subst w
              have hne_c : (ctrlSm (dAryGrayStep d m.1 hd hm b)).1 ≠ e m :=
                fun h ↦ hctrl_ne _ (Subtype.ext h)
              simp only [stateAt, Function.update_self, hcur, Pi.add_apply]
              rw [Function.update_of_ne hne_c, hctrl_val, initWireState_apply]
              have hnext : (⟨(t + 1) % d ^ m.1, Nat.mod_lt _ (pow_pos hd_pos m.1)⟩ :
                  Fin (d ^ m.1)) =
                  ⟨(b.1 + 1) % d ^ m.1, Nat.mod_lt _ (pow_pos hd_pos m.1)⟩ := rfl
              rw [hnext]
              simp only [pushVec, grayVec, dAryGrayCode_step hd hm b, Pi.add_apply,
                Pi.single_apply]
              have hsingle : (fun i : Fin m.1 ↦
                  dAryGrayCode d m.1 b (π.symm i) +
                    if π.symm i = dAryGrayStep d m.1 hd hm b then (1 : ZMod d) else 0) =
                  (fun i : Fin m.1 ↦ dAryGrayCode d m.1 b (π.symm i)) +
                    Pi.single (π (dAryGrayStep d m.1 hd hm b)) 1 := by
                ext i
                simp only [Pi.add_apply, Pi.single_apply]
                by_cases hi : i = π (dAryGrayStep d m.1 hd hm b)
                · subst hi; simp
                · have hne : π.symm i ≠ dAryGrayStep d m.1 hd hm b := by
                    intro heq; apply hi; rw [← heq, Equiv.apply_symm_apply]
                  simp [hi, hne]
              rw [hsingle, projRepOfPrefix_add_single]
              have hlt_n : (e ⟨(π (dAryGrayStep d m.1 hd hm b)).1,
                  lt_trans (π (dAryGrayStep d m.1 hd hm b)).2 m.2⟩).1 < n := (e _).2
              rw [dite_eq_left_of_eq_true (eq_true hlt_n)]
              simp only [Pi.add_apply, Pi.single_apply]
              congr 1
              by_cases hj : j = e ⟨(π (dAryGrayStep d m.1 hd hm b)).1,
                  lt_trans (π (dAryGrayStep d m.1 hd hm b)).2 m.2⟩
              · subst hj; simp
              · have hne : e.symm j ≠ ⟨(π (dAryGrayStep d m.1 hd hm b)).1,
                    lt_trans (π (dAryGrayStep d m.1 hd hm b)).2 m.2⟩ := by
                  intro h; apply hj; rw [← h, Equiv.apply_symm_apply]
                simp [hj, hne]
            · simp [stateAt, hw]
          · ext x
            have hcur : (⟨t % d ^ m.1, Nat.mod_lt _ (pow_pos hd_pos m.1)⟩ : Fin (d ^ m.1)) = b :=
              Fin.ext (Nat.mod_eq_of_lt ht)
            simp only [Pi.add_apply, Pi.zero_apply, add_zero, stateAt, Function.update_self, hcur]
            split_ifs with h0
            · rw [h0, hθ0]
            · rfl
        have hpref : ∀ t (ht : t ≤ d ^ m.1),
            Tracks (m := 0) (((List.finRange (d ^ m.1)).take t).flatMap stepCircuit)
              (stateAt 0) (stateAt t)
              (fun x ↦ ∑ b ∈ Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t),
                θ (grayVec b) (dotProduct (pushVec (grayVec b)) x)) := by
          intro t
          induction t with
          | zero =>
            intro _
            refine tracks_congr (tracks_nil (stateAt 0)) rfl ?_
            ext x; simp
          | succ t iht =>
            intro ht
            have htake : (List.finRange (d ^ m.1)).take (t + 1) =
                (List.finRange (d ^ m.1)).take t ++ [⟨t, ht⟩] := by
              have hlen : t < (List.finRange (d ^ m.1)).length := by simp; omega
              rw [List.take_add_one, List.getElem?_eq_getElem hlen]
              simp [List.getElem_finRange]
            rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            refine tracks_congr (tracks_append (iht (by omega)) (hstep_tr t ht)) rfl ?_
            ext x
            simp only [Pi.add_apply]
            have hfilt : Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t + 1) =
                insert ⟨t, ht⟩ (Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t)) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              omega
            have hnotmem : (⟨t, ht⟩ : Fin (d ^ m.1)) ∉
                Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < t) := by simp
            rw [hfilt, Finset.sum_insert hnotmem, add_comm]
        have hfull := hpref (d ^ m.1) le_rfl
        rw [show (List.finRange (d ^ m.1)).take (d ^ m.1) = List.finRange (d ^ m.1) by
          rw [List.take_of_length_le]; simp] at hfull
        rw [hst0, hst_end] at hfull
        refine tracks_congr hfull rfl ?_
        ext x
        have huniv : Finset.univ.filter (fun b : Fin (d ^ m.1) ↦ b.1 < d ^ m.1) = Finset.univ := by
          ext b; simp
        rw [huniv]
        have hperm :
            Function.Bijective (fun c : Fin m.1 → ZMod d ↦ fun i : Fin m.1 ↦ c (π.symm i)) :=
          (Equiv.arrowCongr π.symm (Equiv.refl (ZMod d))).symm.bijective
        have hbij : Function.Bijective (fun b : Fin (d ^ m.1) ↦
            (⟨grayVec b, projRepOfPrefix_mem m _⟩ : {v // v ∈ projRepsAt d n m})) :=
          (projRepOfPrefix_bijective m).comp (hperm.comp (dAryGrayCode_bijective d m.1))
        let eb : Fin (d ^ m.1) ≃ {v // v ∈ projRepsAt d n m} := Equiv.ofBijective _ hbij
        rw [← Finset.sum_attach (projRepsAt d n m)]
        exact Equiv.sum_comp eb fun v ↦ θ v.1 (dotProduct (pushVec v.1) x)
    · have hm0 : m.1 = 0 := by omega
      let C0 : QuditCircuit d n :=
        QuditCircuit.ofGate (QuditGate.single (e m) (rzGate (θ (Pi.single m 1))))
      refine ⟨C0, by
          rw [QuditCircuit.allGates_ofGate]; exact QuditGate.isNearestNeighbor_single _ _ _,
        by simp [C0, hm0], by simp [C0, hm0], ?_⟩
      have hset : projRepsAt d n m = {Pi.single m 1} := by
        ext v
        rw [mem_projRepsAt, Finset.mem_singleton]
        constructor
        · rintro ⟨hv1, hv0⟩
          ext i
          by_cases hi : i = m
          · subst hi; simp [hv1]
          · have hgt : m < i := by
              change m.1 < i.1; have : i.1 ≠ m.1 := fun h ↦ hi (Fin.ext h); omega
            simp [Pi.single_eq_of_ne hi, hv0 i hgt]
        · rintro rfl
          refine ⟨by simp, fun j hj ↦ ?_⟩
          simp [Pi.single_eq_of_ne (ne_of_gt hj)]
      refine tracks_congr
        (tracks_rzGate (m := 0) (initWireState d n 0) (e m) (θ (Pi.single m 1))) rfl ?_
      ext x
      rw [hset, Finset.sum_singleton]
      have hpush1 : pushVec (Pi.single m (1 : ZMod d)) = Pi.single (e m) 1 := by
        ext w
        simp only [pushVec, Pi.single_apply]
        by_cases hw : w = e m
        · subst hw; simp
        · have hne : e.symm w ≠ m := fun h ↦ hw (by rw [← h, Equiv.apply_symm_apply])
          simp [hw, hne]
      rw [hpush1]
      simp only [initWireState_apply, (e m).2, ↓reduceDIte]
      split_ifs with h0
      · rw [h0, hθ0]
      · rfl
  choose Cblk hblk_nn hblk_sum hblk_size hblk_tr using hblock
  let Cmain : QuditCircuit d n := (List.finRange n).flatMap Cblk
  let Cfinal : QuditCircuit d n :=
    Cmain ++ QuditCircuit.ofGate (QuditGate.single ⟨0, hn⟩ (phaseGate (fun _ ↦ φ' 0)))
  have hgeom : ∑ k ∈ Finset.range n, (if k = 0 then 0 else d ^ k) ≤ 2 * d ^ (n - 1) := by
    have hmul : (d - 1) * (∑ k ∈ Finset.range n, d ^ k) = d ^ n - 1 := by
      have htel : ∀ t : ℕ, (d - 1) * (∑ k ∈ Finset.range t, d ^ k) = d ^ t - 1 := by
        intro t; induction t with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have h1 : (d - 1) * d ^ k = d ^ (k + 1) - d ^ k := by
            rw [Nat.sub_mul, one_mul, ← pow_succ']
          rw [h1]
          have hle1 : 1 ≤ d ^ k := Nat.one_le_pow k d hd_pos
          have hle2 : d ^ k ≤ d ^ (k + 1) := Nat.pow_le_pow_right hd_pos (by omega)
          omega
      exact htel n
    have hle1 : ∑ k ∈ Finset.range n, (if k = 0 then 0 else d ^ k) ≤
        ∑ k ∈ Finset.range n, d ^ k := Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
    have hle2 : d ^ n ≤ (d - 1) * (2 * d ^ (n - 1)) := by
      have hpow : d ^ n = d * d ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      rw [hpow]
      have hd2 : d ≤ (d - 1) * 2 := by omega
      calc d * d ^ (n - 1) ≤ ((d - 1) * 2) * d ^ (n - 1) := Nat.mul_le_mul_right _ hd2
        _ = (d - 1) * (2 * d ^ (n - 1)) := by ring
    have hle3 : ∑ k ∈ Finset.range n, d ^ k ≤ 2 * d ^ (n - 1) :=
      Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < d - 1)
    omega
  refine ⟨Cfinal, ?_, ?_, ?_, ?_⟩
  · refine QuditCircuit.allGates_append ?_
      (by rw [QuditCircuit.allGates_ofGate]; exact QuditGate.isNearestNeighbor_single _ _ _)
    rw [QuditCircuit.allGates_iff]
    intro L hL g hg
    rw [List.mem_flatMap] at hL
    rcases hL with ⟨m, _, hm⟩
    exact (QuditCircuit.allGates_iff _ _).mp (hblk_nn m) L hm g hg
  · have hflat : ∀ (L : List (Fin n)) (f : Fin n → QuditCircuit d n),
        QuditCircuit.sumCount (L.flatMap f) = (L.map fun m ↦ QuditCircuit.sumCount (f m)).sum := by
      intro L f; induction L with
      | nil => simp
      | cons a l ihl =>
        rw [List.flatMap_cons, QuditCircuit.sumCount_append, ihl, List.map_cons, List.sum_cons]
    simp only [Cfinal, QuditCircuit.sumCount_append, QuditCircuit.sumCount_ofGate_single, add_zero,
      Cmain, hflat]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext m; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hto]
    calc
      ∑ m : Fin n, QuditCircuit.sumCount (Cblk m)
          ≤ ∑ m : Fin n, (if m.1 = 0 then 0 else 12 * d ^ m.1) :=
            Finset.sum_le_sum fun m _ ↦ hblk_sum m
      _ = 12 * ∑ k ∈ Finset.range n, (if k = 0 then 0 else d ^ k) := by
            rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
      _ ≤ 12 * (2 * d ^ (n - 1)) := Nat.mul_le_mul_left 12 hgeom
      _ = 24 * d ^ (n - 1) := by ring
  · have hflat : ∀ (L : List (Fin n)) (f : Fin n → QuditCircuit d n),
        QuditCircuit.size (L.flatMap f) = (L.map fun m ↦ QuditCircuit.size (f m)).sum := by
      intro L f; induction L with
      | nil => simp
      | cons a l ihl =>
        rw [List.flatMap_cons, QuditCircuit.size_append, ihl, List.map_cons, List.sum_cons]
    simp only [Cfinal, QuditCircuit.size_append, QuditCircuit.size_ofGate, Cmain, hflat]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext m; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hto]
    have hpow1 : 1 ≤ d ^ (n - 1) := Nat.one_le_pow _ d hd_pos
    have hsum_le : ∑ m : Fin n, (if m.1 = 0 then 1 else 25 * d ^ m.1) ≤
        1 + 25 * ∑ k ∈ Finset.range n, (if k = 0 then 0 else d ^ k) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      let m0 : Fin n := ⟨0, hn⟩
      have h0mem : m0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
      simp only [m0, ↓reduceIte, mul_zero, zero_add]
      have hrest : ∑ m ∈ Finset.univ.erase m0, (if m.1 = 0 then 1 else 25 * d ^ m.1) =
          ∑ m ∈ Finset.univ.erase m0, 25 * (if m.1 = 0 then 0 else d ^ m.1) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmne : m.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
        simp [hmne]
      rw [hrest]
    have hbound1 : ∑ m : Fin n, QuditCircuit.size (Cblk m) ≤ 1 + 25 * (2 * d ^ (n - 1)) :=
      le_trans (Finset.sum_le_sum fun m _ ↦ hblk_size m)
        (le_trans hsum_le (Nat.add_le_add_left (Nat.mul_le_mul_left 25 hgeom) 1))
    -- Wait: 1 + 50 d^{n-1} + 1 = 50 d^{n-1} + 2; note actually `∑_{k=1}^{n-1} d^k ≤ 2 d^{n-1} - 1`
    -- for `n ≥ 1` (`d ≥ 2`), so let's bound `∑ k ∈ range n, (if k = 0 then 0 else d^k)` sharply!
    have hgeom_sharp : ∑ k ∈ Finset.range n, (if k = 0 then 0 else d ^ k) + 1 ≤
        2 * d ^ (n - 1) := by
      have hmul : (d - 1) * (∑ k ∈ Finset.range n, d ^ k) = d ^ n - 1 := by
        have htel : ∀ t : ℕ, (d - 1) * (∑ k ∈ Finset.range t, d ^ k) = d ^ t - 1 := by
          intro t; induction t with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            have h1 : (d - 1) * d ^ k = d ^ (k + 1) - d ^ k := by
              rw [Nat.sub_mul, one_mul, ← pow_succ']
            rw [h1]
            have hle1 : 1 ≤ d ^ k := Nat.one_le_pow k d hd_pos
            have hle2 : d ^ k ≤ d ^ (k + 1) := Nat.pow_le_pow_right hd_pos (by omega)
            omega
        exact htel n
      have hsum_eq : ∑ k ∈ Finset.range n, (if k = 0 then 0 else d ^ k) + 1 =
          ∑ k ∈ Finset.range n, d ^ k := by
        have h0in : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
        rw [← Finset.add_sum_erase _ _ h0in, ← Finset.add_sum_erase _ _ h0in]
        simp only [↓reduceIte, zero_add, pow_zero]
        have hrest : ∑ k ∈ (Finset.range n).erase 0, (if k = 0 then 0 else d ^ k) =
            ∑ k ∈ (Finset.range n).erase 0, d ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
        rw [hrest, add_comm]
      rw [hsum_eq]
      have hle2 : d ^ n ≤ (d - 1) * (2 * d ^ (n - 1)) := by
        have hpow : d ^ n = d * d ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        rw [hpow]
        have hd2 : d ≤ (d - 1) * 2 := by omega
        calc d * d ^ (n - 1) ≤ ((d - 1) * 2) * d ^ (n - 1) := Nat.mul_le_mul_right _ hd2
          _ = (d - 1) * (2 * d ^ (n - 1)) := by ring
      exact Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < d - 1)
    have hbound2 : ∑ m : Fin n, QuditCircuit.size (Cblk m) + 1 ≤
        2 + 25 * ∑ k ∈ Finset.range n, (if k = 0 then 0 else d ^ k) := by
      have := le_trans (Finset.sum_le_sum fun m _ ↦ hblk_size m) hsum_le
      omega
    omega
  · -- Exact unitary evaluation `QuditCircuit.eval Cfinal = diagUnitary φ`
    have htr_list : ∀ (L : List (Fin n)), L.Nodup →
        Tracks (m := 0) (L.flatMap Cblk) (initWireState d n 0) (initWireState d n 0)
          (fun x ↦ ∑ m ∈ L.toFinset, ∑ v ∈ projRepsAt d n m, θ v (dotProduct (pushVec v) x)) := by
      intro L
      induction L with
      | nil =>
        intro _; refine tracks_congr (tracks_nil _) rfl ?_; ext x; simp
      | cons m ms ih =>
        intro hnd
        have hnd' := List.nodup_cons.mp hnd
        rw [List.flatMap_cons]
        refine tracks_congr (tracks_append (hblk_tr m) (ih hnd'.2)) rfl ?_
        ext x
        have hnot : m ∉ ms.toFinset := by simpa using hnd'.1
        simp [List.toFinset_cons, Finset.sum_insert hnot]
    have htr_main := htr_list (List.finRange n) (List.nodup_finRange n)
    have htr_fin : Tracks (m := 0) Cfinal (initWireState d n 0) (initWireState d n 0) φ := by
      have hgp := tracks_phaseGate (m := 0) (initWireState d n 0) ⟨0, hn⟩ (fun _ ↦ φ' 0)
      refine tracks_congr (tracks_append htr_main hgp) rfl ?_
      ext x
      have hto : (List.finRange n).toFinset = Finset.univ := by ext m; simp
      simp only [Pi.add_apply, hto]
      rw [← Finset.sum_biUnion (projRepsAt_pairwiseDisjoint d n hd),
        ← projReps_eq_biUnion_projRepsAt, add_comm]
      have hdots : ∑ v ∈ projReps d n, θ v (dotProduct (pushVec v) x) =
          ∑ v ∈ projReps d n, θ v (dotProduct v (x ∘ e)) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hpush_dot]
      rw [hdots, ← hdecomp (x ∘ e)]
      simp only [φ']
      congr 1; ext w; simp
    have hket : ∀ x : Fin n → ZMod d,
        Cslib.Quantum.unitaryEquiv (QuditCircuit.eval Cfinal) (Cslib.Quantum.ket x) =
        Cslib.Quantum.unitaryEquiv (diagUnitary φ) (Cslib.Quantum.ket x) := by
      intro x
      have hzero : zeroPad (m := 0) x = x := by ext i; simp [zeroPad_apply]
      have hdot : (fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) = x :=
        (initWireState_dot (m := 0) x).trans hzero
      have hx : Cslib.Quantum.unitaryEquiv (QuditCircuit.eval Cfinal)
          (Cslib.Quantum.ket fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) =
          Complex.exp (Complex.I * φ x) •
            Cslib.Quantum.ket fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x :=
        htr_fin.apply x
      rw [hdot] at hx
      rw [hx, unitaryEquiv_diagUnitary_ket]
    ext y x
    have hy := congr_arg (fun v : QuditState d n ↦ v.ofLp y) (hket x)
    simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hy

end Papers.arxiv_2504_12710
