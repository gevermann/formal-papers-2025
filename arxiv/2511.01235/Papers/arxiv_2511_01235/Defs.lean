module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi Kannappan, Ashwina Kumar, Rupesh
   Nasre, "Scalable Maxflow Processing for Dynamic Graphs", arXiv:2511.01235,
   https://arxiv.org/abs/2511.01235. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.Lean.MaxFlow.Preflow
public import Mathlib.Data.ENat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Definitions for GPU Static and Dynamic Maximum Flow (`arXiv:2511.01235`)

Defines the network-flow objects, pseudoflows (allowing negative excesses at deficient vertices),
explicit residual-capacity states, unweighted residual shortest-path distances, GPU push–relabel
states, and algorithmic operations from Shruthi Kannappan, Ashwina Kumar, and Rupesh Nasre,
*Scalable Maxflow Processing for Dynamic Graphs* (`arXiv:2511.01235`, Sections 2–4).

All definitions reuse the canonical `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`,
`Network.Preflow`, `Network.IsCut`, `Network.cutCapacity`, `Network.IsMinCut`, `Network.posArcs`,
and `Network.symArcs` carriers from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2511_01235.Pseudoflow`: capacity-bounded integral arc assignment `0 ≤ f ≤ cap`
  allowing signed excesses (generalizing `Network.Preflow` for dynamic decremental updates).
* `Papers.arxiv_2511_01235.ResidualState`: explicit residual-capacity matrix `c_f : V → V → ℕ`
  with `c_f u v + c_f v u = cap u v + cap v u` and edge-flow reconstruction (`main.tex:327`).
* `Papers.arxiv_2511_01235.Pseudoflow.resDistToENat`, `Pseudoflow.resDistTo`: shortest
  unweighted residual distance from a vertex to a target predicate `T` (in `ℕ∞` and capped at
  `|V|`).
* `Papers.arxiv_2511_01235.Pseudoflow.IsGPUValidLabeling`: height labeling valid for static and
  dynamic GPU push–relabel (`h s = |V|`, `h t = 0`, `h v = 0` on deficient vertices, and
  `h u ≤ h v + 1` on residual arcs).
* `Papers.arxiv_2511_01235.GPUState`, `GPUOp`: GPU push–relabel state and transition operations
  (push, relabel, global backward-BFS relabel).
-/

public section

namespace Papers.arxiv_2511_01235

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network

/-! ### Pseudoflows and Residual Capacities -/

section PseudoflowBasic

variable {V : Type*} (N : Network V)

/-- A capacity-bounded integral pseudoflow on `N`: non-negative integral arc flows satisfying
`0 ≤ toFun u v ≤ N.cap u v` without requiring non-negative excess at intermediate vertices.
This models both static preflows (`Section 3`) and dynamic states after decremental capacity
updates create deficient vertices with `e(v) < 0` (`Section 4`). -/
@[ext]
structure Pseudoflow where
  /-- Integral flow assigned to each directed arc `(u, v)`. -/
  toFun : V → V → ℕ
  /-- Capacity bound `f(u, v) ≤ c(u, v)` on every directed arc. -/
  le_cap : ∀ u v, toFun u v ≤ N.cap u v

instance : CoeFun (Pseudoflow N) (fun _ => V → V → ℕ) := ⟨Pseudoflow.toFun⟩

/-- View a `CslibFrontier` `N.Preflow` as a `Pseudoflow N`. -/
@[expose] def preflowToPseudoflow [Fintype V] {N : Network V} (f : N.Preflow) : Pseudoflow N where
  toFun := f.toFun
  le_cap := f.le_cap

/-- View a `CslibFrontier` feasible `N.Flow` as a `Pseudoflow N`. -/
@[expose] def flowToPseudoflow [Fintype V] {N : Network V} (f : N.Flow) : Pseudoflow N where
  toFun := f.toFun
  le_cap := f.le_cap

namespace Pseudoflow

variable {N}

/-- The identically zero pseudoflow on `N`. -/
@[expose] def zero (N : Network V) : Pseudoflow N where
  toFun _ _ := 0
  le_cap _ _ := Nat.zero_le _

@[simp]
theorem zero_apply (u v : V) : zero N u v = 0 := rfl

/-- Residual capacity `c_f(u, v) = (c(u, v) - f(u, v)) + f(v, u)` (`main.tex:215, 328`). -/
@[expose] def resCap (f : Pseudoflow N) (u v : V) : ℕ :=
  (N.cap u v - f u v) + f v u

/-- Semantic equation for residual capacity. -/
theorem resCap_eq (f : Pseudoflow N) (u v : V) :
    f.resCap u v = (N.cap u v - f u v) + f v u := rfl

/-- Zero residual capacity means the forward arc is saturated and the reverse arc is empty. -/
theorem resCap_eq_zero_iff (f : Pseudoflow N) (u v : V) :
    f.resCap u v = 0 ↔ f u v = N.cap u v ∧ f v u = 0 := by
  have h := f.le_cap u v
  unfold resCap
  omega

/-- Positive flow on `(v, u)` yields positive residual capacity on the reverse arc `(u, v)`. -/
theorem pos_resCap_of_flow_swap_pos (f : Pseudoflow N) {u v : V} (h : 0 < f v u) :
    0 < f.resCap u v := by
  unfold resCap
  omega

/-- Residual capacity in `ℤ` equals `c(u, v) - (f(u, v) - f(v, u))`. -/
theorem resCap_coe (f : Pseudoflow N) (u v : V) :
    (f.resCap u v : ℤ) = (N.cap u v : ℤ) - ((f u v : ℤ) - (f v u : ℤ)) := by
  unfold resCap
  have h := f.le_cap u v
  omega

/-- Residual capacities of opposite arcs satisfy `c_f(u, v) + c_f(v, u) = c(u, v) + c(v, u)`
(`main.tex:328`). -/
theorem resCap_add_swap (f : Pseudoflow N) (u v : V) :
    f.resCap u v + f.resCap v u = N.cap u v + N.cap v u := by
  unfold resCap
  have h1 := f.le_cap u v
  have h2 := f.le_cap v u
  omega

/-- Residual capacity is bounded by the sum of capacities on `(u, v)` and `(v, u)`. -/
theorem resCap_le_cap_add_cap (f : Pseudoflow N) (u v : V) :
    f.resCap u v ≤ N.cap u v + N.cap v u := by
  have := f.resCap_add_swap u v
  omega

/-- Residual reachability `u ⇝ v` along arcs of positive residual capacity. -/
@[expose] def ResReachable (f : Pseudoflow N) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => 0 < f.resCap x y) u v

/-- All non-loop arcs out of the source are saturated (`c_f(s, v) = 0` for all `v ≠ s`), as
established by Algorithms 1 (lines 218–223) and 5 (lines 411–416). -/
@[expose] def SourceSaturated (f : Pseudoflow N) : Prop :=
  ∀ v, v ≠ N.s → f.resCap N.s v = 0

/-- Existence of a positive-residual-capacity walk of exact edge length `k` from `v` to some vertex
satisfying target predicate `T`. -/
inductive HasResWalkTo (f : Pseudoflow N) (T : V → Prop) : V → ℕ → Prop
  | base {v : V} : T v → HasResWalkTo f T v 0
  | step {u v : V} {k : ℕ} :
      0 < f.resCap u v → HasResWalkTo f T v k → HasResWalkTo f T u (k + 1)

/-- A residual walk to `T` yields residual reachability to some `w` with `T w`. -/
theorem HasResWalkTo.exists_resReachable {f : Pseudoflow N} {T : V → Prop} {v : V} {k : ℕ}
    (h : f.HasResWalkTo T v k) : ∃ w, T w ∧ f.ResReachable v w := by
  induction h with
  | base hw => exact ⟨_, hw, .refl⟩
  | step huv _ ih =>
    obtain ⟨w, hw, hreach⟩ := ih
    exact ⟨w, hw, .head huv hreach⟩

/-- A walk to a subset of targets is also a walk to any larger target set. -/
theorem HasResWalkTo.mono {f : Pseudoflow N} {T₁ T₂ : V → Prop} (hsub : ∀ x, T₁ x → T₂ x)
    {v : V} {k : ℕ} (h : f.HasResWalkTo T₁ v k) : f.HasResWalkTo T₂ v k := by
  induction h with
  | base hw => exact .base (hsub _ hw)
  | step huv _ ih => exact .step huv ih

private theorem hasResWalkTo_of_pathArcs (f : Pseudoflow N) {T : V → Prop} {p : List V} {u w : V}
    (hu : p.head? = some u) (hw : p.getLast? = some w) (hTw : T w)
    (harcs : ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) :
    f.HasResWalkTo T u (pathArcs p).length := by
  induction p generalizing u with
  | nil => simp at hu
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rcases rest with _ | ⟨y, rest'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hw
      exact .base hTw
    · simp only [pathArcs_cons_cons, List.length_cons]
      exact .step (harcs (x, y) List.mem_cons_self)
        (ih rfl (by simpa using hw) fun e he => harcs e (List.mem_cons_of_mem _ he))

/-- Exact shortest unweighted residual distance from `v` to the target set `T` in `ℕ∞` (`⊤` when
no target in `T` is reachable from `v`). -/
noncomputable def resDistToENat (f : Pseudoflow N) (T : V → Prop) (v : V) : ℕ∞ :=
  by classical exact if h : ∃ k, f.HasResWalkTo T v k then (Nat.find h : ℕ∞) else ⊤

/-- When a residual walk from `v` to `T` exists, `resDistToENat` attains the length of a shortest
such walk. -/
theorem exists_hasResWalkTo_eq_resDistToENat (f : Pseudoflow N) {T : V → Prop} {v : V}
    (hex : ∃ k, f.HasResWalkTo T v k) :
    ∃ k, f.HasResWalkTo T v k ∧ f.resDistToENat T v = (k : ℕ∞) := by
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, by rw [resDistToENat, dite_eq_left hex]⟩

/-- When no residual walk from `v` to `T` exists, `resDistToENat f T v = ⊤`. -/
theorem resDistToENat_eq_top (f : Pseudoflow N) {T : V → Prop} {v : V}
    (hno : ¬ ∃ k, f.HasResWalkTo T v k) : f.resDistToENat T v = ⊤ := by
  classical
  rw [resDistToENat, dite_eq_right hno]

/-- `resDistToENat f T v` is bounded above by the length of any residual walk from `v` to `T`. -/
theorem resDistToENat_le_of_hasResWalkTo (f : Pseudoflow N) {T : V → Prop} {v : V} {k : ℕ}
    (hwalk : f.HasResWalkTo T v k) : f.resDistToENat T v ≤ (k : ℕ∞) := by
  classical
  have hex : ∃ m, f.HasResWalkTo T v m := ⟨k, hwalk⟩
  rw [resDistToENat, dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex hwalk

/-- `resDistToENat f T v` equals `0` on every target vertex `v` (`T v`). -/
theorem resDistToENat_eq_zero_of_target (f : Pseudoflow N) {T : V → Prop} {v : V} (hv : T v) :
    f.resDistToENat T v = 0 := by
  classical
  have hex : ∃ m, f.HasResWalkTo T v m := ⟨0, .base hv⟩
  rw [resDistToENat, dite_eq_left hex]
  have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex (.base hv))
  rw [h0]
  rfl

/-- Shrinking the target set `T₂ ⊆ T₁` can only increase `resDistToENat` (`main.tex:490`). -/
theorem resDistToENat_antitone (f : Pseudoflow N) {T₁ T₂ : V → Prop}
    (hsub : ∀ x, T₂ x → T₁ x) (v : V) :
    f.resDistToENat T₁ v ≤ f.resDistToENat T₂ v := by
  classical
  unfold resDistToENat
  by_cases h2 : ∃ k, f.HasResWalkTo T₂ v k
  · obtain ⟨k, hk⟩ := h2
    have h1 : ∃ m, f.HasResWalkTo T₁ v m := ⟨k, hk.mono hsub⟩
    rw [dite_eq_left h1, dite_eq_left ⟨k, hk⟩]
    exact_mod_cast Nat.find_min' h1 ((Nat.find_spec ⟨k, hk⟩).mono hsub)
  · rw [dite_eq_right h2]
    exact le_top

/-- Bottleneck residual capacity along a vertex list `p` (`0` if `pathArcs p` is empty). -/
@[expose] def bottleneck (f : Pseudoflow N) (p : List V) : ℕ :=
  match pathArcs p with
  | [] => 0
  | e :: es => es.foldl (fun acc b => min acc (f.resCap b.1 b.2)) (f.resCap e.1 e.2)

/-- `f.bottleneck p ≤ f.resCap e.1 e.2` for every arc `e ∈ pathArcs p`. -/
theorem bottleneck_le_resCap (f : Pseudoflow N) {p : List V} {e : V × V}
    (he : e ∈ pathArcs p) : f.bottleneck p ≤ f.resCap e.1 e.2 := by
  unfold bottleneck
  rcases h : pathArcs p with _ | ⟨e₀, es⟩
  · rw [h] at he
    simp at he
  · dsimp only
    rw [h] at he
    rcases List.mem_cons.mp he with rfl | he'
    · exact foldl_min_le_init (fun b : V × V => f.resCap b.1 b.2) es (f.resCap e.1 e.2)
    · exact foldl_min_le_mem (fun b : V × V => f.resCap b.1 b.2) (f.resCap e₀.1 e₀.2) he'

/-- Bottleneck is strictly positive whenever `p` has distinct endpoints and positive residual
capacities on all its arcs. -/
theorem bottleneck_pos (f : Pseudoflow N) {p : List V} {a b : V} (hab : a ≠ b)
    (ha : p.head? = some a) (hb : p.getLast? = some b)
    (hpos : ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) : 0 < f.bottleneck p := by
  have hne := pathArcs_ne_nil_of_head?_ne_getLast? hab ha hb
  unfold bottleneck
  rcases h : pathArcs p with _ | ⟨e₀, es⟩
  · exact absurd h hne
  · dsimp only
    rcases foldl_min_eq_init_or_mem (fun b : V × V => f.resCap b.1 b.2) es
        (f.resCap e₀.1 e₀.2) with hinit | ⟨e, he, heq⟩
    · rw [hinit]
      exact hpos e₀ (h ▸ List.mem_cons_self)
    · rw [heq]
      exact hpos e (h ▸ List.mem_cons_of_mem e₀ he)

section DecidableNoFintype

variable [DecidableEq V]

/-- Push `δ` units along arc `(u, v)` (assuming `δ ≤ f.resCap u v`), cancelling reverse flow on
`(v, u)` before adding forward flow on `(u, v)`. -/
@[expose] def pushBy (f : Pseudoflow N) (u v : V) (δ : ℕ) (hδ : δ ≤ f.resCap u v) :
    Pseudoflow N where
  toFun := Preflow.pushFun f u v δ
  le_cap x y := by
    unfold Preflow.pushFun
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      unfold resCap at hδ
      have := f.le_cap x y
      omega
    · exact (Nat.sub_le _ _).trans (f.le_cap x y)
    · exact f.le_cap x y

/-- Residual-capacity update (in `ℤ`) under `pushBy`. -/
theorem resCap_pushBy_coe (f : Pseudoflow N) {u v : V} {δ : ℕ} (hδ : δ ≤ f.resCap u v) (x y : V) :
    ((f.pushBy u v δ hδ).resCap x y : ℤ) =
      f.resCap x y - (if x = u ∧ y = v then (δ : ℤ) else 0) +
        (if x = v ∧ y = u then (δ : ℤ) else 0) := by
  rw [resCap_coe, resCap_coe]
  change (N.cap x y : ℤ) - ((Preflow.pushFun f u v δ x y : ℤ) -
    (Preflow.pushFun f u v δ y x : ℤ)) = _
  rw [Preflow.pushFun_sub_pushFun]
  omega

/-- Residual capacity on `(u, v)` decreases by `δ` when `u ≠ v`. -/
theorem resCap_pushBy_self (f : Pseudoflow N) {u v : V} (huv : u ≠ v) {δ : ℕ}
    (hδ : δ ≤ f.resCap u v) : (f.pushBy u v δ hδ).resCap u v = f.resCap u v - δ := by
  have h := f.resCap_pushBy_coe hδ u v
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right fun h' => huv h'.1] at h
  omega

/-- Residual capacity on `(v, u)` increases by `δ` when `u ≠ v`. -/
theorem resCap_pushBy_swap (f : Pseudoflow N) {u v : V} (huv : u ≠ v) {δ : ℕ}
    (hδ : δ ≤ f.resCap u v) : (f.pushBy u v δ hδ).resCap v u = f.resCap v u + δ := by
  have h := f.resCap_pushBy_coe hδ v u
  rw [ite_eq_right fun h' => huv h'.2, ite_eq_left ⟨rfl, rfl⟩] at h
  omega

/-- Residual capacity on unrelated pairs is unchanged by `pushBy`. -/
theorem resCap_pushBy_of_ne (f : Pseudoflow N) {u v x y : V} {δ : ℕ} (hδ : δ ≤ f.resCap u v)
    (h1 : ¬ (x = u ∧ y = v)) (h2 : ¬ (x = v ∧ y = u)) :
    (f.pushBy u v δ hδ).resCap x y = f.resCap x y := by
  have h := f.resCap_pushBy_coe hδ x y
  rw [ite_eq_right h1, ite_eq_right h2] at h
  omega

/-- Pointwise flow update pushing `δ` units along a simple path `p` (cancelling reverse flow first
before adding forward flow, generalizing `Network.Flow.augmentFun`). -/
@[expose] def augmentPathFun (f : Pseudoflow N) (p : List V) (δ : ℕ) (u v : V) : ℕ :=
  if (u, v) ∈ pathArcs p then
    f u v + (δ - min δ (f v u))
  else if (v, u) ∈ pathArcs p then
    f u v - min δ (f u v)
  else
    f u v

private theorem augmentPathFun_sub_eq (f : Pseudoflow N) {p : List V} (hp : p.Nodup)
    (δ : ℕ) (u v : V) :
    (f.augmentPathFun p δ u v : ℤ) - (f.augmentPathFun p δ v u : ℤ) =
      ((f u v : ℤ) - (f v u : ℤ)) +
        (δ : ℤ) * ((if (u, v) ∈ pathArcs p then 1 else 0) -
          (if (v, u) ∈ pathArcs p then 1 else 0)) := by
  unfold augmentPathFun
  by_cases huv : (u, v) ∈ pathArcs p
  · have hvu : (v, u) ∉ pathArcs p := not_swap_mem_pathArcs hp huv
    simp only [huv, hvu, ↓reduceIte]
    omega
  · by_cases hvu : (v, u) ∈ pathArcs p
    · simp only [huv, hvu, ↓reduceIte]
      omega
    · simp [huv, hvu]

/-- Push `δ` units along any simple residual path `p` from `a` to `b` when `δ ≤ c_f(e)` on every
arc `e ∈ pathArcs p`. Used in the constructive flow-repair proofs of Theorems `main.tex:362` and
`main.tex:477`. -/
@[expose] def augmentPath (f : Pseudoflow N) (p : List V) (δ : ℕ)
    (hδ : ∀ e ∈ pathArcs p, δ ≤ f.resCap e.1 e.2) : Pseudoflow N where
  toFun := f.augmentPathFun p δ
  le_cap u v := by
    unfold augmentPathFun
    split_ifs with huv hvu
    · have hres : δ ≤ f.resCap u v := hδ (u, v) huv
      unfold resCap at hres
      have hcap := f.le_cap u v
      omega
    · exact (Nat.sub_le _ _).trans (f.le_cap u v)
    · exact f.le_cap u v

/-- Residual-capacity update when augmenting along a simple path `p`. -/
theorem resCap_augmentPath (f : Pseudoflow N) {p : List V} (hp : p.Nodup) {δ : ℕ}
    (hδ : ∀ e ∈ pathArcs p, δ ≤ f.resCap e.1 e.2) (u v : V) :
    (f.augmentPath p δ hδ).resCap u v =
      if (u, v) ∈ pathArcs p then f.resCap u v - δ
      else if (v, u) ∈ pathArcs p then f.resCap u v + δ
      else f.resCap u v := by
  have hcoe₁ := (f.augmentPath p δ hδ).resCap_coe u v
  have hcoe₂ := f.resCap_coe u v
  have hdiff := f.augmentPathFun_sub_eq hp δ u v
  change ((f.augmentPath p δ hδ).resCap u v : ℤ) =
    (N.cap u v : ℤ) - ((f.augmentPathFun p δ u v : ℤ) - (f.augmentPathFun p δ v u : ℤ)) at hcoe₁
  by_cases huv : (u, v) ∈ pathArcs p
  · have hvu : (v, u) ∉ pathArcs p := not_swap_mem_pathArcs hp huv
    have hle : δ ≤ f.resCap u v := hδ (u, v) huv
    simp only [huv, hvu, ↓reduceIte] at hdiff ⊢
    omega
  · by_cases hvu : (v, u) ∈ pathArcs p <;> simp only [huv, hvu, ↓reduceIte] at hdiff ⊢ <;> omega

end DecidableNoFintype

end Pseudoflow

/-! ### Explicit residual-capacity states (Algorithms 1–5 & Theorem `main.tex:327`) -/

/-- An explicit residual-capacity state `c_f : V → V → ℕ` on network `N` satisfying the conservation
invariant `c_f(u, v) + c_f(v, u) = c(u, v) + c(v, u)` (`main.tex:328`). -/
@[ext]
structure ResidualState where
  /-- Residual capacity `c_f(u, v) ≥ 0` on every ordered vertex pair. -/
  resCap : V → V → ℕ
  /-- Pairwise conservation of forward + reverse residual capacities (`main.tex:328`). -/
  sum_eq : ∀ u v, resCap u v + resCap v u = N.cap u v + N.cap v u

namespace ResidualState

variable {N}

/-- Extract a `ResidualState N` directly from a `Pseudoflow N`. -/
@[expose] def ofPseudoflow (f : Pseudoflow N) : ResidualState N where
  resCap := f.resCap
  sum_eq := f.resCap_add_swap

/-- Residual capacities of `ofPseudoflow f` match `f.resCap`. -/
theorem ofPseudoflow_resCap (f : Pseudoflow N) (u v : V) :
    (ofPseudoflow f).resCap u v = f.resCap u v := rfl

/-- Reconstruct an edge-valid pseudoflow from a residual-capacity state following the three-case
rule of `main.tex:330-335`: `f(u, v) = c(u, v) - c_f(u, v)` when `c_f(u, v) < c(u, v)`, else `0`. -/
@[expose] def reconstructFlow (R : ResidualState N) : Pseudoflow N where
  toFun u v := if R.resCap u v < N.cap u v then N.cap u v - R.resCap u v else 0
  le_cap u v := by
    split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _

/-- Pointwise evaluation of `reconstructFlow` when `c_f(u, v) < c(u, v)`. -/
theorem reconstructFlow_apply_of_lt (R : ResidualState N) {u v : V}
    (h : R.resCap u v < N.cap u v) : R.reconstructFlow u v = N.cap u v - R.resCap u v := by
  change (if R.resCap u v < N.cap u v then N.cap u v - R.resCap u v else 0) = _
  rw [ite_eq_left h]

/-- Pointwise evaluation of `reconstructFlow` when `c(u, v) ≤ c_f(u, v)`. -/
theorem reconstructFlow_apply_of_le (R : ResidualState N) {u v : V}
    (h : N.cap u v ≤ R.resCap u v) : R.reconstructFlow u v = 0 := by
  change (if R.resCap u v < N.cap u v then N.cap u v - R.resCap u v else 0) = 0
  rw [ite_eq_right (not_lt.mpr h)]

end ResidualState

/-! ### GPU Push–Relabel states and operations -/

/-- State of the GPU push–relabel algorithm (static or dynamic): a pseudoflow together with a
vertex height labeling `h : V → ℕ`. -/
@[ext]
structure GPUState where
  /-- Current pseudoflow (preflow in static mode; signed-excess pseudoflow in dynamic mode). -/
  flow : Pseudoflow N
  /-- Current vertex height function `h : V → ℕ`. -/
  height : V → ℕ

/-- An atomic step of the GPU push–relabel + global-relabel algorithm. -/
inductive GPUOp (V : Type*) where
  /-- Push from `u` to `v`. -/
  | push (u v : V)
  /-- Relabel vertex `u`. -/
  | relabel (u : V)
  /-- Global backward-BFS relabel (Algorithm 4 in static mode, Algorithm 6 in dynamic mode). -/
  | globalRelabel
  deriving DecidableEq

/-- `o` is a push operation. -/
@[expose] def GPUOp.IsPush {V : Type*} : GPUOp V → Prop
  | .push _ _ => True
  | .relabel _ => False
  | .globalRelabel => False

/-- `o` is a local relabel operation. -/
@[expose] def GPUOp.IsRelabel {V : Type*} : GPUOp V → Prop
  | .push _ _ => False
  | .relabel _ => True
  | .globalRelabel => False

/-- `o` is a global backward-BFS relabel operation. -/
@[expose] def GPUOp.IsGlobalRelabel {V : Type*} : GPUOp V → Prop
  | .push _ _ => False
  | .relabel _ => False
  | .globalRelabel => True

@[simp] theorem GPUOp.isPush_push {V : Type*} (u v : V) : (GPUOp.push u v).IsPush := trivial
@[simp] theorem GPUOp.not_isPush_relabel {V : Type*} (u : V) : ¬ (GPUOp.relabel u).IsPush := id
@[simp] theorem GPUOp.not_isPush_globalRelabel {V : Type*} :
    ¬ (GPUOp.globalRelabel : GPUOp V).IsPush := id
@[simp] theorem GPUOp.not_isRelabel_push {V : Type*} (u v : V) :
    ¬ (GPUOp.push u v).IsRelabel := id
@[simp] theorem GPUOp.isRelabel_relabel {V : Type*} (u : V) :
    (GPUOp.relabel u).IsRelabel := trivial
@[simp] theorem GPUOp.not_isRelabel_globalRelabel {V : Type*} :
    ¬ (GPUOp.globalRelabel : GPUOp V).IsRelabel := id
@[simp] theorem GPUOp.not_isGlobalRelabel_push {V : Type*} (u v : V) :
    ¬ (GPUOp.push u v).IsGlobalRelabel := id
@[simp] theorem GPUOp.not_isGlobalRelabel_relabel {V : Type*} (u : V) :
    ¬ (GPUOp.relabel u).IsGlobalRelabel := id
@[simp] theorem GPUOp.isGlobalRelabel_globalRelabel {V : Type*} :
    (GPUOp.globalRelabel : GPUOp V).IsGlobalRelabel := trivial

instance {V : Type*} : DecidablePred (GPUOp.IsPush (V := V))
  | .push _ _ => isTrue trivial
  | .relabel _ => isFalse id
  | .globalRelabel => isFalse id

instance {V : Type*} : DecidablePred (GPUOp.IsRelabel (V := V))
  | .push _ _ => isFalse id
  | .relabel _ => isTrue trivial
  | .globalRelabel => isFalse id

instance {V : Type*} : DecidablePred (GPUOp.IsGlobalRelabel (V := V))
  | .push _ _ => isFalse id
  | .relabel _ => isFalse id
  | .globalRelabel => isTrue trivial

end PseudoflowBasic

/-! ### Finite-Graph Pseudoflow API: Excess, Labelings, Distances, and Operations -/

section PseudoflowFinite

variable {V : Type*} [Fintype V] {N : Network V}

/-- Signed excess associated to a residual state via its reconstructed edge flow. -/
@[expose] def ResidualState.excess (R : ResidualState N) (v : V) : ℤ :=
  (∑ u, (R.reconstructFlow u v : ℤ)) - ∑ w, (R.reconstructFlow v w : ℤ)

namespace Pseudoflow

/-- The signed excess `e(v) = ∑ u, f(u, v) - ∑ w, f(v, w)` of vertex `v` (`main.tex:344`). -/
@[expose] def excess (f : Pseudoflow N) (v : V) : ℤ :=
  (∑ u, (f u v : ℤ)) - ∑ w, (f v w : ℤ)

/-- Excess written as total inflow minus total outflow. -/
theorem excess_eq_sub_sum (f : Pseudoflow N) (v : V) :
    f.excess v = (∑ u, (f u v : ℤ)) - ∑ w, (f v w : ℤ) := rfl

/-- Excess written as a single sum of antisymmetric net inflows. -/
theorem excess_eq_sum_sub (f : Pseudoflow N) (v : V) :
    f.excess v = ∑ u, ((f u v : ℤ) - (f v u : ℤ)) := by
  rw [excess, Finset.sum_sub_distrib]

/-- The sum of excesses over all vertices vanishes identically. -/
theorem sum_excess_univ (f : Pseudoflow N) : ∑ v : V, f.excess v = 0 := by
  simp only [excess, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

/-- Sum of excesses over any vertex set `U` equals total flow entering `U` minus total flow
leaving `U`. -/
theorem sum_excess_eq_in_sub_out [DecidableEq V] (f : Pseudoflow N) (U : Finset V) :
    ∑ v ∈ U, f.excess v =
      (∑ v ∈ U, ∑ u ∈ Finset.univ \ U, (f u v : ℤ)) -
        ∑ v ∈ U, ∑ w ∈ Finset.univ \ U, (f v w : ℤ) := by
  have hsplit : ∀ k : V → V → ℤ, ∑ v ∈ U, ∑ x, k v x =
      (∑ v ∈ U, ∑ x ∈ U, k v x) + ∑ v ∈ U, ∑ x ∈ Finset.univ \ U, k v x := fun k => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ U)]
  simp only [excess, Finset.sum_sub_distrib, hsplit (fun v u => (f u v : ℤ)),
    hsplit (fun v w => (f v w : ℤ))]
  have hcomm : (∑ v ∈ U, ∑ u ∈ U, (f u v : ℤ)) = ∑ v ∈ U, ∑ w ∈ U, (f v w : ℤ) := Finset.sum_comm
  omega

/-- `f` is a preflow when every non-source vertex has non-negative excess. -/
@[expose] def IsPreflow (f : Pseudoflow N) : Prop :=
  ∀ v, v ≠ N.s → 0 ≤ f.excess v

/-- Convert a `Pseudoflow N` with non-negative non-source excess into a `CslibFrontier`
`N.Preflow`. -/
@[expose] def toPreflow (f : Pseudoflow N) (hp : f.IsPreflow) : N.Preflow where
  toFun := f.toFun
  le_cap := f.le_cap
  out_le_in v hv := by
    have h0 := hp v hv
    unfold excess at h0
    have hcast : ((∑ w, f v w : ℕ) : ℤ) ≤ ((∑ u, f u v : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast hcast

/-- Convert a `Pseudoflow N` with zero excess at all intermediate vertices into a `CslibFrontier`
feasible `N.Flow`. -/
@[expose] def toFlow (f : Pseudoflow N) (hz : ∀ v, v ≠ N.s → v ≠ N.t → f.excess v = 0) :
    N.Flow where
  toFun := f.toFun
  le_cap := f.le_cap
  conserve v hs ht := by
    have h0 := hz v hs ht
    unfold excess at h0
    have hcast : ((∑ u, f u v : ℕ) : ℤ) = ((∑ w, f v w : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast hcast

@[simp]
theorem toFlow_apply (f : Pseudoflow N) (hz : ∀ v, v ≠ N.s → v ≠ N.t → f.excess v = 0) (u v : V) :
    f.toFlow hz u v = f u v := rfl

/-- Residual capacities of `f.toFlow hz` coincide with those of `f`. -/
theorem resCap_toFlow (f : Pseudoflow N) (hz : ∀ v, v ≠ N.s → v ≠ N.t → f.excess v = 0) (u v : V) :
    (f.toFlow hz).resCap u v = f.resCap u v := rfl

/-- For a feasible flow, its value `netOut s` equals the sink excess `e(t)` when `N.s ≠ N.t`. -/
theorem value_toFlow_eq_sink_excess (f : Pseudoflow N)
    (hz : ∀ v, v ≠ N.s → v ≠ N.t → f.excess v = 0) (hst : N.s ≠ N.t) :
    (f.toFlow hz).value = f.excess N.t := by
  classical
  have htot := f.sum_excess_univ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N.s),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ N.t⟩)] at htot
  have hrest : ∑ v ∈ (Finset.univ.erase N.s).erase N.t, f.excess v = 0 :=
    Finset.sum_eq_zero fun v hv =>
      hz v (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv)
  rw [hrest, add_zero] at htot
  have hs : (f.toFlow hz).value = -f.excess N.s := by
    simp only [Flow.value, Flow.netOut, toFlow_apply, excess]
    omega
  omega

/-- Excess of `preflowToPseudoflow f` matches `Preflow.excess f`. -/
theorem excess_preflowToPseudoflow (f : N.Preflow) (v : V) :
    (preflowToPseudoflow f).excess v = f.excess v := rfl

/-- Residual capacity of `preflowToPseudoflow f` matches `Preflow.resCap f`. -/
theorem resCap_preflowToPseudoflow (f : N.Preflow) (u v : V) :
    (preflowToPseudoflow f).resCap u v = f.resCap u v := rfl

/-- Residual out-neighbours of `u`: vertices `v` with `c_f(u, v) > 0`. -/
@[expose] def resNbrs (f : Pseudoflow N) (u : V) : Finset V :=
  Finset.univ.filter fun v => 0 < f.resCap u v

/-- Membership characterization of `resNbrs`. -/
theorem mem_resNbrs (f : Pseudoflow N) (u v : V) :
    v ∈ f.resNbrs u ↔ 0 < f.resCap u v := by
  simp [resNbrs]

/-- Any vertex with positive excess has at least one residual out-neighbour (holds for arbitrary
pseudoflows, not just preflows, since `f ≥ 0` and `e(u) > 0` forces some incoming flow `f(w, u) > 0`
and hence `c_f(u, w) > 0`). -/
theorem resNbrs_nonempty_of_excess_pos (f : Pseudoflow N) {u : V} (hu : 0 < f.excess u) :
    (f.resNbrs u).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hz : ∀ w, f w u = 0 := fun w => by
    have hw : w ∉ f.resNbrs u := hne ▸ Finset.notMem_empty w
    rw [mem_resNbrs, not_lt] at hw
    unfold resCap at hw
    omega
  unfold excess at hu
  have h0 : ∑ w, (f w u : ℤ) = 0 := Finset.sum_eq_zero fun w _ => by simp [hz w]
  have hnn : 0 ≤ ∑ w, (f u w : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

/-- An intermediate vertex `v ∈ V \ {s, t}` is *deficient* if `e(v) < 0` (`main.tex:394`). -/
@[expose] def IsDeficient (f : Pseudoflow N) (v : V) : Prop :=
  v ≠ N.s ∧ v ≠ N.t ∧ f.excess v < 0

instance [DecidableEq V] (f : Pseudoflow N) (v : V) : Decidable (f.IsDeficient v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Dynamic BFS target set `D = {t} ∪ {v ∈ V \ {s, t} | e(v) < 0}` (`main.tex:436-443, 486`). -/
@[expose] def IsDynamicTarget (f : Pseudoflow N) (v : V) : Prop :=
  v = N.t ∨ f.IsDeficient v

instance [DecidableEq V] (f : Pseudoflow N) (v : V) : Decidable (f.IsDynamicTarget v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- For a preflow, `IsDynamicTarget f v` reduces to `v = N.t`. -/
theorem isDynamicTarget_iff_eq_sink_of_isPreflow {f : Pseudoflow N} (hp : f.IsPreflow) (v : V) :
    f.IsDynamicTarget v ↔ v = N.t := by
  constructor
  · rintro (rfl | ⟨hs, _, hlt⟩)
    · rfl
    · have := hp v hs
      omega
  · exact Or.inl

/-- A vertex `v` is GPU-active (`v ∈ A` in Algorithm 1 line 224 and Algorithm 5 line 393) when
`v ∈ V \ {s, t}`, `e(v) > 0`, and `h(v) < |V|`. -/
@[expose] def IsGPUActive (f : Pseudoflow N) (h : V → ℕ) (v : V) : Prop :=
  v ≠ N.s ∧ v ≠ N.t ∧ 0 < f.excess v ∧ h v < Fintype.card V

/-- Equal excesses preserve GPU-activity under the same height labeling. -/
theorem isGPUActive_iff_of_excess_eq {f₁ f₂ : Pseudoflow N} {h : V → ℕ} {v : V}
    (heq : f₁.excess v = f₂.excess v) : f₁.IsGPUActive h v ↔ f₂.IsGPUActive h v := by
  simp only [IsGPUActive, heq]

instance [DecidableEq V] (f : Pseudoflow N) (h : V → ℕ) (v : V) :
    Decidable (f.IsGPUActive h v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Valid GPU labeling for static and dynamic push–relabel: `h(s) = |V|`, `h(t) = 0`, every
deficient intermediate vertex has height `0` (vacuous for static preflows), and every residual arc
`(u, v)` satisfies `h(u) ≤ h(v) + 1`. -/
structure IsGPUValidLabeling (f : Pseudoflow N) (h : V → ℕ) : Prop where
  /-- The source sits at height `|V|`. -/
  source : h N.s = Fintype.card V
  /-- The sink sits at height `0`. -/
  sink : h N.t = 0
  /-- Every deficient intermediate vertex sits at height `0` (`main.tex:394, 440`). -/
  deficient_zero : ∀ v, f.IsDeficient v → h v = 0
  /-- No steep downward residual edges: `h(u) ≤ h(v) + 1` on `E_f` (`main.tex:316, 487`). -/
  le_add_one : ∀ u v, 0 < f.resCap u v → h u ≤ h v + 1

/-- Every target in `IsDynamicTarget f` has height `0` under a valid GPU labeling. -/
theorem IsGPUValidLabeling.target_zero {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) {v : V} (hv : f.IsDynamicTarget v) : h v = 0 := by
  rcases hv with rfl | hdef
  · exact hh.sink
  · exact hh.deficient_zero v hdef

/-- Along any residual walk, a valid GPU labeling descends by fewer than `|V|` levels. -/
theorem IsGPUValidLabeling.le_add_card {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) {u w : V} (huw : f.ResReachable u w) :
    h u + 1 ≤ h w + Fintype.card V := by
  classical
  have key : ∀ x, f.ResReachable x w → Finset.Icc (h w) (h x) ⊆ Finset.univ.image h := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, by omega⟩
    | @head x y hxy _ ih =>
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hky : k ≤ h y
      · exact ih (Finset.mem_Icc.mpr ⟨hk.1, hky⟩)
      · have := hh.le_add_one x y hxy
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by omega⟩
  have hcard := Finset.card_le_card (key u huw)
  have himg := Finset.card_image_le (f := h) (s := Finset.univ)
  rw [Nat.card_Icc] at hcard
  rw [Finset.card_univ] at himg
  omega

/-- Under a valid GPU labeling, `s` cannot reach `t` (or any deficient vertex) in `E_f`. -/
theorem IsGPUValidLabeling.not_resReachable_target {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) {w : V} (hw : f.IsDynamicTarget w) :
    ¬ f.ResReachable N.s w := by
  intro hsw
  have h1 := hh.le_add_card hsw
  rw [hh.source, hh.target_zero hw] at h1
  omega

/-- Under a valid GPU labeling, source and sink are distinct. -/
theorem IsGPUValidLabeling.source_ne_sink {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) : N.s ≠ N.t :=
  fun hst => hh.not_resReachable_target (Or.inl rfl) (hst ▸ .refl)

/-! ### Capped shortest unweighted residual distance (`|V|` when unreachable) -/

/-- Residual reachability to `T` implies a walk of length `< |V|`. -/
theorem exists_hasResWalkTo_lt_card_of_resReachable (f : Pseudoflow N) {T : V → Prop} {v w : V}
    (hTw : T w) (hreach : f.ResReachable v w) :
    ∃ k < Fintype.card V, f.HasResWalkTo T v k := by
  obtain ⟨q, hnodup, hqv, hqw, hqarcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have hq_ne : q ≠ [] := by rintro rfl; simp at hqv
  have hlen1 := hnodup.length_le_card
  have hlen2 := length_pathArcs_add_one hq_ne
  exact ⟨(pathArcs q).length, by omega, hasResWalkTo_of_pathArcs f hqv hqw hTw hqarcs⟩

/-- Shortest unweighted residual distance from `v` to `T`, capped at `Fintype.card V` when
unreachable (matching Backward BFS Algorithms 4 and 6). -/
noncomputable def resDistTo (f : Pseudoflow N) (T : V → Prop) (v : V) : ℕ :=
  by classical exact if h : ∃ k, k < Fintype.card V ∧ f.HasResWalkTo T v k then Nat.find h
    else Fintype.card V

/-- `resDistTo` is always at most `|V|`. -/
theorem resDistTo_le_card (f : Pseudoflow N) (T : V → Prop) (v : V) :
    f.resDistTo T v ≤ Fintype.card V := by
  classical
  unfold resDistTo
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

/-- `resDistTo f T v < |V|` iff `v` can reach some target in `T` along residual arcs. -/
theorem resDistTo_lt_card_iff (f : Pseudoflow N) (T : V → Prop) (v : V) :
    f.resDistTo T v < Fintype.card V ↔ ∃ w, T w ∧ f.ResReachable v w := by
  classical
  unfold resDistTo
  split_ifs with h
  · exact ⟨fun _ => (Nat.find_spec h).2.exists_resReachable, fun _ => (Nat.find_spec h).1⟩
  · refine ⟨fun hlt => absurd hlt (Nat.lt_irrefl _), fun ⟨w, hw, hreach⟩ => ?_⟩
    exact False.elim (h (f.exists_hasResWalkTo_lt_card_of_resReachable hw hreach))

/-- Whenever `resDistTo f T v < |V|`, there is a residual walk to `T` of exact length
`resDistTo f T v`. -/
theorem hasResWalkTo_resDistTo (f : Pseudoflow N) {T : V → Prop} {v : V}
    (hlt : f.resDistTo T v < Fintype.card V) : f.HasResWalkTo T v (f.resDistTo T v) := by
  classical
  unfold resDistTo at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · omega

/-- `resDistTo f T v` is bounded above by the length of any residual walk from `v` to `T`. -/
theorem resDistTo_le_of_hasResWalkTo (f : Pseudoflow N) {T : V → Prop} {v : V} {k : ℕ}
    (hwalk : f.HasResWalkTo T v k) : f.resDistTo T v ≤ k := by
  classical
  by_cases hk : k < Fintype.card V
  · have hex : ∃ m, m < Fintype.card V ∧ f.HasResWalkTo T v m := ⟨k, hk, hwalk⟩
    simpa [resDistTo, hex] using Nat.find_min' hex ⟨hk, hwalk⟩
  · exact (f.resDistTo_le_card T v).trans (Nat.le_of_not_lt hk)

/-- `resDistTo f T v` equals `0` on every target vertex `v` (`T v`). -/
theorem resDistTo_eq_zero_of_target (f : Pseudoflow N) {T : V → Prop} {v : V} (hv : T v) :
    f.resDistTo T v = 0 :=
  Nat.eq_zero_of_le_zero (f.resDistTo_le_of_hasResWalkTo (.base hv))

/-- Every vertex at capped distance `0` is a target vertex. -/
theorem target_of_resDistTo_eq_zero (f : Pseudoflow N) {T : V → Prop} {v : V}
    (hv : f.resDistTo T v = 0) : T v := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hwalk := f.hasResWalkTo_resDistTo (T := T) (v := v) (by omega)
  cases hv ▸ hwalk
  assumption

/-- Triangle inequality for capped residual distance: `0 < c_f(u, v)` implies
`resDistTo u ≤ resDistTo v + 1`. -/
theorem resDistTo_le_add_one (f : Pseudoflow N) (T : V → Prop) {u v : V}
    (hpos : 0 < f.resCap u v) : f.resDistTo T u ≤ f.resDistTo T v + 1 := by
  by_cases hlt : f.resDistTo T v < Fintype.card V
  · exact f.resDistTo_le_of_hasResWalkTo (.step hpos (f.hasResWalkTo_resDistTo hlt))
  · exact (f.resDistTo_le_card T u).trans (by omega)

/-- Any vertex at capped distance `k + 1 < |V|` has a residual out-neighbour at distance `k`. -/
theorem exists_succ_of_resDistTo_eq_succ (f : Pseudoflow N) {T : V → Prop} {u : V} {k : ℕ}
    (hk : k + 1 < Fintype.card V) (hu : f.resDistTo T u = k + 1) :
    ∃ v : V, 0 < f.resCap u v ∧ f.resDistTo T v = k := by
  have hwalk := hu ▸ f.hasResWalkTo_resDistTo (T := T) (v := u) (by omega)
  cases hwalk with
  | step hpos hnext =>
    have h1 := f.resDistTo_le_of_hasResWalkTo hnext
    have h2 := f.resDistTo_le_add_one T hpos
    exact ⟨_, hpos, by omega⟩

/-- Shrinking the target set `T₂ ⊆ T₁` can only increase capped distance `resDistTo`. -/
theorem resDistTo_antitone (f : Pseudoflow N) {T₁ T₂ : V → Prop}
    (hsub : ∀ x, T₂ x → T₁ x) (v : V) :
    f.resDistTo T₁ v ≤ f.resDistTo T₂ v := by
  classical
  unfold resDistTo
  by_cases h2 : ∃ k, k < Fintype.card V ∧ f.HasResWalkTo T₂ v k
  · obtain ⟨k, hlt, hk⟩ := h2
    have h2' : ∃ k, k < Fintype.card V ∧ f.HasResWalkTo T₂ v k := ⟨k, hlt, hk⟩
    have h1 : ∃ m, m < Fintype.card V ∧ f.HasResWalkTo T₁ v m := ⟨k, hlt, hk.mono hsub⟩
    rw [dite_eq_left h1, dite_eq_left h2']
    exact Nat.find_min' h1 ⟨(Nat.find_spec h2').1, (Nat.find_spec h2').2.mono hsub⟩
  · rw [dite_eq_right h2]
    split_ifs with h1
    · exact (Nat.find_spec h1).1.le
    · exact le_rfl

/-- Capped distance `resDistTo` agrees with `resDistToENat` on reachable vertices and equals
`min (resDistToENat f T v) |V|` unconditionally. -/
theorem coe_resDistTo_eq_min (f : Pseudoflow N) (T : V → Prop) (v : V) :
    (f.resDistTo T v : ℕ∞) = min (f.resDistToENat T v) (Fintype.card V : ℕ∞) := by
  classical
  by_cases hreach : ∃ w, T w ∧ f.ResReachable v w
  · obtain ⟨w, hw, hr⟩ := hreach
    have hlt : f.resDistTo T v < Fintype.card V :=
      (f.resDistTo_lt_card_iff T v).mpr ⟨w, hw, hr⟩
    have hex1 : ∃ k, f.HasResWalkTo T v k := ⟨f.resDistTo T v, f.hasResWalkTo_resDistTo hlt⟩
    have hmin_le : Nat.find hex1 ≤ f.resDistTo T v :=
      Nat.find_min' hex1 (f.hasResWalkTo_resDistTo hlt)
    have hle_min : f.resDistTo T v ≤ Nat.find hex1 :=
      f.resDistTo_le_of_hasResWalkTo (Nat.find_spec hex1)
    have heq : f.resDistTo T v = Nat.find hex1 := le_antisymm hle_min hmin_le
    rw [resDistToENat, dite_eq_left hex1, ← heq, min_eq_left]
    exact_mod_cast hlt.le
  · have hge : f.resDistTo T v = Fintype.card V :=
      le_antisymm (f.resDistTo_le_card T v) (not_lt.mp (mt (f.resDistTo_lt_card_iff T v).mp hreach))
    have hno : ¬ ∃ k, f.HasResWalkTo T v k := fun ⟨k, hk⟩ => hreach hk.exists_resReachable
    rw [resDistToENat, dite_eq_right hno, hge, min_eq_right le_top]

/-- When the source is saturated (`SourceSaturated f`) and `N.s` is not a target, the source cannot
reach any target, so `resDistTo f T N.s = |V|`. -/
theorem resDistTo_source_of_sourceSaturated {f : Pseudoflow N} (hsat : f.SourceSaturated)
    {T : V → Prop} (hsT : ¬ T N.s) : f.resDistTo T N.s = Fintype.card V := by
  apply le_antisymm (f.resDistTo_le_card T N.s)
  by_contra hlt
  obtain ⟨w, hw, hreach⟩ := (f.resDistTo_lt_card_iff T N.s).mp (not_le.mp hlt)
  have hsw : ∀ u, f.ResReachable u w → u = N.s → N.s = w := by
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => h.symm
    | @head x y hxy _ ih =>
      intro hx
      subst hx
      by_cases hy : y = N.s
      · exact ih hy
      · exact absurd hxy (by rw [hsat y hy]; omega)
  exact hsT (hsw N.s hreach rfl ▸ hw)

omit [Fintype V] in
private theorem mem_pathArcs_append_right {l₁ l₂ : List V} {e : V × V}
    (he : e ∈ pathArcs l₂) : e ∈ pathArcs (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact he
  | cons a rest ih =>
    simp only [List.cons_append]
    rcases htail : rest ++ l₂ with _ | ⟨b, tl⟩
    · rw [htail] at ih
      simp at ih
    · rw [pathArcs_cons_cons]
      exact List.mem_cons_of_mem _ (htail ▸ ih)

/-- Under `SourceSaturated f` and `¬ T N.s`, every vertex reachable from `T` has shortest distance
at most `|V| - 2` (since no simple walk to `T` can visit `N.s`). -/
theorem resDistTo_le_card_sub_two_of_lt_card {f : Pseudoflow N} (hsat : f.SourceSaturated)
    {T : V → Prop} (hsT : ¬ T N.s) {v : V} (hlt : f.resDistTo T v < Fintype.card V) :
    f.resDistTo T v + 2 ≤ Fintype.card V := by
  classical
  obtain ⟨w, hw, hreach⟩ := (f.resDistTo_lt_card_iff T v).mp hlt
  obtain ⟨q, hnodup, hqv, hqw, hqarcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have hs_not_mem : N.s ∉ q := by
    intro hmem
    obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hmem
    have hsq : f.ResReachable N.s w := by
      refine reflTransGen_of_pathArcs rfl ?_ fun e he =>
        hqarcs e (mem_pathArcs_append_right he)
      simpa [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil N.s l₂)] using hqw
    have h1 := f.resDistTo_source_of_sourceSaturated hsat hsT
    have h2 := (f.resDistTo_lt_card_iff T N.s).mpr ⟨w, hw, hsq⟩
    omega
  have hq_ne : q ≠ [] := by rintro rfl; simp at hqv
  have hsub : q.toFinset ⊆ Finset.univ.erase N.s := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hs_not_mem (h ▸ List.mem_toFinset.mp hx), Finset.mem_univ _⟩
  have hcard1 : q.length = q.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  have hcard2 : q.toFinset.card ≤ (Finset.univ.erase N.s).card := Finset.card_le_card hsub
  have hcard3 : (Finset.univ.erase N.s).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hlen := length_pathArcs_add_one hq_ne
  have hle := f.resDistTo_le_of_hasResWalkTo (hasResWalkTo_of_pathArcs f hqv hqw hw hqarcs)
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨N.s⟩
  omega

/-! ### Push, path-augmentation excess, and relabeling API -/

/-- Push amount `d = min(e(u), c_f(u, v))` (`main.tex:254`). -/
@[expose] def pushAmount (f : Pseudoflow N) (u v : V) : ℕ :=
  min (f.excess u).toNat (f.resCap u v)

/-- `pushAmount u v ≤ resCap u v`. -/
theorem pushAmount_le_resCap (f : Pseudoflow N) (u v : V) :
    f.pushAmount u v ≤ f.resCap u v :=
  min_le_right _ _

/-- When `0 ≤ f.excess u`, `pushAmount u v` does not exceed `f.excess u`. -/
theorem pushAmount_le_excess (f : Pseudoflow N) {u : V} (v : V) (hnn : 0 ≤ f.excess u) :
    (f.pushAmount u v : ℤ) ≤ f.excess u := by
  unfold pushAmount
  omega

/-- A nonsaturating push from a non-negative-excess vertex moves its entire excess. -/
theorem pushAmount_eq_excess_of_ne_resCap (f : Pseudoflow N) {u v : V} (hnn : 0 ≤ f.excess u)
    (hne : f.pushAmount u v ≠ f.resCap u v) : (f.pushAmount u v : ℤ) = f.excess u := by
  unfold pushAmount at hne ⊢
  omega

/-- Excess update under `pushBy`. -/
theorem excess_pushBy [DecidableEq V] (f : Pseudoflow N) {u v : V} {δ : ℕ}
    (hδ : δ ≤ f.resCap u v) (x : V) :
    (f.pushBy u v δ hδ).excess x =
      f.excess x - (if x = u then (δ : ℤ) else 0) + (if x = v then (δ : ℤ) else 0) :=
  Preflow.sum_pushFun_sub f.toFun u v δ x

/-- Standard push along `(u, v)` moving `f.pushAmount u v` units. -/
@[expose] def push [DecidableEq V] (f : Pseudoflow N) (u v : V) : Pseudoflow N :=
  f.pushBy u v (f.pushAmount u v) (f.pushAmount_le_resCap u v)

/-- Residual capacity on `(u, v)` after `push u v`. -/
theorem resCap_push_self [DecidableEq V] (f : Pseudoflow N) {u v : V} (huv : u ≠ v) :
    (f.push u v).resCap u v = f.resCap u v - f.pushAmount u v :=
  f.resCap_pushBy_self huv (f.pushAmount_le_resCap u v)

/-- Residual capacity on `(v, u)` after `push u v`. -/
theorem resCap_push_swap [DecidableEq V] (f : Pseudoflow N) {u v : V} (huv : u ≠ v) :
    (f.push u v).resCap v u = f.resCap v u + f.pushAmount u v :=
  f.resCap_pushBy_swap huv (f.pushAmount_le_resCap u v)

/-- Residual capacity on unrelated pairs after `push u v`. -/
theorem resCap_push_of_ne [DecidableEq V] (f : Pseudoflow N) {u v x y : V}
    (h1 : ¬ (x = u ∧ y = v)) (h2 : ¬ (x = v ∧ y = u)) :
    (f.push u v).resCap x y = f.resCap x y :=
  f.resCap_pushBy_of_ne (f.pushAmount_le_resCap u v) h1 h2

/-- Excess update under `push`. -/
theorem excess_push [DecidableEq V] (f : Pseudoflow N) (u v x : V) :
    (f.push u v).excess x =
      f.excess x - (if x = u then (f.pushAmount u v : ℤ) else 0) +
        (if x = v then (f.pushAmount u v : ℤ) else 0) :=
  f.excess_pushBy (f.pushAmount_le_resCap u v) x

/-- Excess update when augmenting by `δ` along a simple path `p` from `a` to `b`. -/
theorem excess_augmentPath [DecidableEq V] (f : Pseudoflow N) {p : List V} {a b : V} (hp : p.Nodup)
    (ha : p.head? = some a) (hb : p.getLast? = some b) {δ : ℕ}
    (hδ : ∀ e ∈ pathArcs p, δ ≤ f.resCap e.1 e.2) (x : V) :
    (f.augmentPath p δ hδ).excess x =
      f.excess x - (if a = x then (δ : ℤ) else 0) + (if b = x then (δ : ℤ) else 0) := by
  have hsum : (f.augmentPath p δ hδ).excess x =
      ∑ v : V, ((f.augmentPathFun p δ v x : ℤ) - (f.augmentPathFun p δ x v : ℤ)) := by
    rw [excess, Finset.sum_sub_distrib]
    rfl
  rw [hsum]
  have hpt : ∀ v : V,
      (f.augmentPathFun p δ v x : ℤ) - (f.augmentPathFun p δ x v : ℤ) =
        ((f v x : ℤ) - (f x v : ℤ)) -
          (δ : ℤ) * ((if (x, v) ∈ pathArcs p then (1 : ℤ) else 0) -
            (if (v, x) ∈ pathArcs p then 1 else 0)) := by
    intro v
    have := f.augmentPathFun_sub_eq hp δ x v
    omega
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pathArcs_sign hp ha hb x]
  have hbase : (∑ v : V, ((f v x : ℤ) - (f x v : ℤ))) = f.excess x := by
    rw [excess, Finset.sum_sub_distrib]
  rw [hbase]
  split_ifs <;> omega

/-- Uncapped relabel height `1 + min {h(v) | c_f(u, v) > 0}` from Algorithm 2 line 260
(`h(u) <- \hat{h} + 1`), defaulting to `h(u)` if `resNbrs u` is empty. -/
@[expose] def relabelHeight (f : Pseudoflow N) (h : V → ℕ) (u : V) : ℕ :=
  if hne : (f.resNbrs u).Nonempty then (f.resNbrs u).inf' hne h + 1 else h u

/-- Height-capped relabel `min (relabelHeight f h u) |V|` keeping all heights in `[0, |V|]` so raw
heights remain monotonically non-decreasing across Backward BFS (`Theorem heightinc`,
`main.tex:321`). -/
@[expose] def relabelHeightCapped (f : Pseudoflow N) (h : V → ℕ) (u : V) : ℕ :=
  min (f.relabelHeight h u) (Fintype.card V)

/-- Precondition for a GPU push from `u` to `v`: `u` is GPU-active (`h(u) < |V|`, `e(u) > 0`,
`u ≠ s, t`), `(u, v) ∈ E_f`, and `h(u) = h(v) + 1`. -/
structure CanGPUPush (f : Pseudoflow N) (h : V → ℕ) (u v : V) : Prop where
  /-- `u` is GPU-active. -/
  active : f.IsGPUActive h u
  /-- `(u, v)` has positive residual capacity. -/
  resCap_pos : 0 < f.resCap u v
  /-- `(u, v)` descends by one level (`h(u) = h(v) + 1`). -/
  height_eq : h u = h v + 1

/-- Precondition for a GPU relabel of `u`: `u` is GPU-active (`h(u) < |V|`, `e(u) > 0`,
`u ≠ s, t`) and no residual out-neighbour has strictly smaller height. -/
structure CanGPURelabel (f : Pseudoflow N) (h : V → ℕ) (u : V) : Prop where
  /-- `u` is GPU-active. -/
  active : f.IsGPUActive h u
  /-- Every residual out-neighbour has height at least `h(u)`. -/
  le_height : ∀ v, 0 < f.resCap u v → h u ≤ h v

/-- Characterization of `CanGPUPush`. -/
theorem canGPUPush_iff {f : Pseudoflow N} {h : V → ℕ} {u v : V} :
    f.CanGPUPush h u v ↔ f.IsGPUActive h u ∧ 0 < f.resCap u v ∧ h u = h v + 1 :=
  ⟨fun hp => ⟨hp.active, hp.resCap_pos, hp.height_eq⟩, fun hp => ⟨hp.1, hp.2.1, hp.2.2⟩⟩

/-- Characterization of `CanGPURelabel`. -/
theorem canGPURelabel_iff {f : Pseudoflow N} {h : V → ℕ} {u : V} :
    f.CanGPURelabel h u ↔ f.IsGPUActive h u ∧ ∀ v, 0 < f.resCap u v → h u ≤ h v :=
  ⟨fun hr => ⟨hr.active, hr.le_height⟩, fun hr => ⟨hr.1, hr.2⟩⟩

instance [DecidableEq V] (f : Pseudoflow N) (h : V → ℕ) (u v : V) :
    Decidable (f.CanGPUPush h u v) :=
  decidable_of_iff _ canGPUPush_iff.symm

instance [DecidableEq V] (f : Pseudoflow N) (h : V → ℕ) (u : V) :
    Decidable (f.CanGPURelabel h u) :=
  decidable_of_iff _ canGPURelabel_iff.symm

/-- A pushable arc has distinct endpoints. -/
theorem CanGPUPush.ne {f : Pseudoflow N} {h : V → ℕ} {u v : V} (hp : f.CanGPUPush h u v) :
    u ≠ v := by
  rintro rfl
  have := hp.height_eq
  omega

/-- A pushable arc moves a strictly positive amount of flow. -/
theorem CanGPUPush.pushAmount_pos {f : Pseudoflow N} {h : V → ℕ} {u v : V}
    (hp : f.CanGPUPush h u v) : 0 < f.pushAmount u v :=
  lt_min (Int.pos_iff_toNat_pos.mp hp.active.2.2.1) hp.resCap_pos

/-- Relabeling height satisfies `relabelHeight f h u ≤ h(v) + 1` for every residual out-neighbour
`v` of `u`. -/
theorem relabelHeight_le {f : Pseudoflow N} {h : V → ℕ} {u v : V} (hpos : 0 < f.resCap u v) :
    f.relabelHeight h u ≤ h v + 1 := by
  have hv : v ∈ f.resNbrs u := (mem_resNbrs f u v).mpr hpos
  have hne : (f.resNbrs u).Nonempty := ⟨v, hv⟩
  unfold relabelHeight
  simp only [hne, ↓reduceDIte]
  have := Finset.inf'_le h hv
  omega

/-- Capped relabel height also satisfies `relabelHeightCapped f h u ≤ h(v) + 1` on `E_f`. -/
theorem relabelHeightCapped_le {f : Pseudoflow N} {h : V → ℕ} {u v : V} (hpos : 0 < f.resCap u v) :
    f.relabelHeightCapped h u ≤ h v + 1 :=
  (min_le_left _ _).trans (relabelHeight_le hpos)

/-- Uncapped relabel strictly raises the height of `u`. -/
theorem CanGPURelabel.lt_relabelHeight {f : Pseudoflow N} {h : V → ℕ} {u : V}
    (hr : f.CanGPURelabel h u) : h u < f.relabelHeight h u := by
  have hne := f.resNbrs_nonempty_of_excess_pos hr.active.2.2.1
  unfold relabelHeight
  simp only [hne, ↓reduceDIte]
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hne h
  rw [heq]
  have := hr.le_height w ((mem_resNbrs f u w).mp hw)
  omega

/-- Capped relabel also strictly raises `h(u)` because active vertices satisfy `h(u) < |V|`. -/
theorem CanGPURelabel.lt_relabelHeightCapped {f : Pseudoflow N} {h : V → ℕ} {u : V}
    (hr : f.CanGPURelabel h u) : h u < f.relabelHeightCapped h u :=
  lt_min hr.lt_relabelHeight hr.active.2.2.2

/-- Every GPU-active vertex under a valid labeling admits either a push or a relabel. -/
theorem IsGPUValidLabeling.exists_canGPUPush_or_canGPURelabel {f : Pseudoflow N} {h : V → ℕ}
    {u : V} (hh : f.IsGPUValidLabeling h) (hu : f.IsGPUActive h u) :
    (∃ v, f.CanGPUPush h u v) ∨ f.CanGPURelabel h u := by
  by_cases hex : ∃ v, 0 < f.resCap u v ∧ h u = h v + 1
  · obtain ⟨v, hpos, heq⟩ := hex
    exact .inl ⟨v, hu, hpos, heq⟩
  · exact .inr ⟨hu, fun v hpos =>
      Nat.lt_succ_iff.mp ((hh.le_add_one u v hpos).lt_of_ne fun heq => hex ⟨v, hpos, heq⟩)⟩

/-- Static initial pseudoflow (Algorithm 1 lines 210–223): saturates every arc leaving `N.s`
(agreeing with `CslibFrontier`'s `Preflow.initial N`). -/
@[expose] def staticInitial [DecidableEq V] (N : Network V) : Pseudoflow N :=
  preflowToPseudoflow (Preflow.initial N)

/-- `staticInitial N` is a preflow (`e(v) ≥ 0` for all `v ≠ s`). -/
theorem isPreflow_staticInitial [DecidableEq V] (N : Network V) :
    (staticInitial N).IsPreflow := fun _ hv =>
  (Preflow.initial N).excess_nonneg hv

/-- `staticInitial N` saturates every non-loop arc leaving `N.s`. -/
theorem sourceSaturated_staticInitial [DecidableEq V] (N : Network V) :
    (staticInitial N).SourceSaturated := by
  intro v hv
  simp [staticInitial, preflowToPseudoflow, resCap, Preflow.initial, hv]

end Pseudoflow

end PseudoflowFinite

end Papers.arxiv_2511_01235
