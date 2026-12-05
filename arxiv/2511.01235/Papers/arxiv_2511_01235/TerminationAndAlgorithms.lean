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

public import Papers.arxiv_2511_01235.CutAndOptimality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Termination Complexity (`O(|V|²|E|)`), Dynamic Batch Updates, and Executable GPU Algorithms

Formalizes the operational transition system, complexity bounds, batch-update preprocessing,
executable algorithms, and Section 5 optimization properties of Shruthi Kannappan, Ashwina Kumar,
and Rupesh Nasre, *Scalable Maxflow Processing for Dynamic Graphs* (`arXiv:2511.01235`):

* **Theorem (`main.tex:370-376`, Static Termination)** — every GPU push–relabel + global-relabel
  run performs at most `(|V| - 2)|V| ≤ |V|²` relabels, at most `|V| |E|` saturating pushes, at
  most `(|V| - 2)|V| + (|V| - 1)|V| |E| < 4|V|²(|V| + |E|)` nonsaturating pushes, and at most
  `3|V|²|E|` total pushes and relabels (exact `O(|V|²|E|)`, including `E = ∅`).
* **Algorithm 5 Preprocessing (`main.tex:399-416`)** — `clampedResidualState` and
  `saturateSource` convert any batch of incremental/decremental capacity updates into a
  source-saturated pseudoflow on the updated network `N'`, establishing `GPUState.Inv`.
* **Theorem (`main.tex:492-494`, Dynamic Termination)** — Algorithm 5 satisfies the exact same
  `O(|V|²|E'|)` push/relabel and global-relabel termination bounds on the updated network `N'`.
* **Algorithms 1, 2, 5 (`gpuStaticMaxflow`, `prKernelLoop`, `gpuDynamicMaxflow`)** — executable
  algorithms parameterized by `kernelCycles ≥ 1`, proved terminating and returning certified
  maximum flow values and minimum `s`–`t` cuts.
* **Section 5.2 Optimizations O1 & O2** — active worklist equivalence (`activeWorklist_find_eq`)
  and cut-partition reachability disjointness (`saturatedCut_no_cross_reach`).
-/

public section

namespace Papers.arxiv_2511_01235

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network

section TransitionSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {N : Network V}

namespace GPUState

/-- Truncated height `min (h v) |V|`, which is non-decreasing across every GPU push, local relabel
(even uncapped Algorithm 2 line 260), and global Backward BFS (`main.tex:321`). -/
@[expose] def truncHeight (σ : GPUState N) (v : V) : ℕ :=
  min (σ.height v) (Fintype.card V)

/-- Effect of one GPU operation (`push`, uncapped `relabel`, or `globalRelabel` via
`backwardBFSDyn`). -/
@[expose] def apply (σ : GPUState N) : GPUOp V → GPUState N
  | .push u v => ⟨σ.flow.push u v, σ.height⟩
  | .relabel u => ⟨σ.flow, Function.update σ.height u (σ.flow.relabelHeight σ.height u)⟩
  | .globalRelabel => ⟨σ.flow, backwardBFSDyn σ.flow⟩

/-- Admissibility precondition of a GPU operation. -/
@[expose] def Admissible (σ : GPUState N) : GPUOp V → Prop
  | .push u v => σ.flow.CanGPUPush σ.height u v
  | .relabel u => σ.flow.CanGPURelabel σ.height u
  | .globalRelabel => True

instance (σ : GPUState N) : DecidablePred σ.Admissible
  | .push u v => inferInstanceAs (Decidable (σ.flow.CanGPUPush σ.height u v))
  | .relabel u => inferInstanceAs (Decidable (σ.flow.CanGPURelabel σ.height u))
  | .globalRelabel => isTrue trivial

/-- State reached after applying a sequence of GPU operations. -/
@[expose] def run (σ : GPUState N) : List (GPUOp V) → GPUState N
  | [] => σ
  | o :: os => (σ.apply o).run os

/-- A sequence of GPU operations is a valid run from `σ` when each step is admissible. -/
@[expose] def IsRun (σ : GPUState N) : List (GPUOp V) → Prop
  | [] => True
  | o :: os => σ.Admissible o ∧ (σ.apply o).IsRun os

/-- A push is saturating when it exhausts the entire residual capacity of `(u, v)`. -/
@[expose] def IsSatPush (σ : GPUState N) : GPUOp V → Prop
  | .push u v => σ.flow.pushAmount u v = σ.flow.resCap u v
  | .relabel _ => False
  | .globalRelabel => False

instance (σ : GPUState N) : DecidablePred σ.IsSatPush
  | .push u v => inferInstanceAs (Decidable (σ.flow.pushAmount u v = σ.flow.resCap u v))
  | .relabel _ => isFalse id
  | .globalRelabel => isFalse id

/-- Count operations in `os` satisfying predicate `p` at the state in which they execute. -/
@[expose] def countOps (p : GPUState N → GPUOp V → Prop) [∀ σ o, Decidable (p σ o)]
    (σ : GPUState N) : List (GPUOp V) → ℕ
  | [] => 0
  | o :: os => (if p σ o then 1 else 0) + (σ.apply o).countOps p os

/-- Number of local relabels in a run. -/
@[expose] def numRelabels (σ : GPUState N) (os : List (GPUOp V)) : ℕ :=
  σ.countOps (fun _ o => o.IsRelabel) os

/-- Number of saturating pushes in a run. -/
@[expose] def numSatPushes (σ : GPUState N) (os : List (GPUOp V)) : ℕ :=
  σ.countOps IsSatPush os

/-- Number of nonsaturating pushes in a run. -/
@[expose] def numNonsatPushes (σ : GPUState N) (os : List (GPUOp V)) : ℕ :=
  σ.countOps (fun σ o => o.IsPush ∧ ¬ σ.IsSatPush o) os

/-- Number of global Backward-BFS relabels in a run. -/
@[expose] def numGlobalRelabels (σ : GPUState N) (os : List (GPUOp V)) : ℕ :=
  σ.countOps (fun _ o => o.IsGlobalRelabel) os

/-- Total number of pushes and local relabels (excluding global relabels). -/
@[expose] def numPushRelabels (σ : GPUState N) (os : List (GPUOp V)) : ℕ :=
  σ.numRelabels os + σ.numSatPushes os + σ.numNonsatPushes os

/-- Number of saturating pushes on the specific ordered arc `(a, b)`. -/
@[expose] def numSatPushesAt (a b : V) (σ : GPUState N) (os : List (GPUOp V)) : ℕ :=
  σ.countOps (fun σ o => o = .push a b ∧ σ.IsSatPush o) os

@[simp] theorem apply_push_flow (σ : GPUState N) (u v : V) :
    (σ.apply (.push u v)).flow = σ.flow.push u v := rfl
@[simp] theorem apply_push_height (σ : GPUState N) (u v : V) :
    (σ.apply (.push u v)).height = σ.height := rfl
@[simp] theorem apply_relabel_flow (σ : GPUState N) (u : V) :
    (σ.apply (.relabel u)).flow = σ.flow := rfl
@[simp] theorem apply_relabel_height (σ : GPUState N) (u : V) :
    (σ.apply (.relabel u)).height =
      Function.update σ.height u (σ.flow.relabelHeight σ.height u) := rfl
@[simp] theorem apply_globalRelabel_flow (σ : GPUState N) :
    (σ.apply .globalRelabel).flow = σ.flow := rfl
@[simp] theorem apply_globalRelabel_height (σ : GPUState N) :
    (σ.apply .globalRelabel).height = backwardBFSDyn σ.flow := rfl

@[simp] theorem run_nil (σ : GPUState N) : σ.run [] = σ := rfl
@[simp] theorem run_cons (σ : GPUState N) (o : GPUOp V) (os : List (GPUOp V)) :
    σ.run (o :: os) = (σ.apply o).run os := rfl
@[simp] theorem isRun_nil (σ : GPUState N) : σ.IsRun [] := trivial

/-- Cons equation for `numRelabels`. -/
theorem numRelabels_cons (σ : GPUState N) (o : GPUOp V) (os : List (GPUOp V)) :
    σ.numRelabels (o :: os) = (if o.IsRelabel then 1 else 0) + (σ.apply o).numRelabels os := rfl

/-- Cons equation for `numSatPushes`. -/
theorem numSatPushes_cons (σ : GPUState N) (o : GPUOp V) (os : List (GPUOp V)) :
    σ.numSatPushes (o :: os) = (if σ.IsSatPush o then 1 else 0) + (σ.apply o).numSatPushes os := rfl

/-- Cons equation for `numNonsatPushes`. -/
theorem numNonsatPushes_cons (σ : GPUState N) (o : GPUOp V) (os : List (GPUOp V)) :
    σ.numNonsatPushes (o :: os) =
      (if o.IsPush ∧ ¬ σ.IsSatPush o then 1 else 0) + (σ.apply o).numNonsatPushes os := rfl

/-- Cons equation for `numGlobalRelabels`. -/
theorem numGlobalRelabels_cons (σ : GPUState N) (o : GPUOp V) (os : List (GPUOp V)) :
    σ.numGlobalRelabels (o :: os) =
      (if o.IsGlobalRelabel then 1 else 0) + (σ.apply o).numGlobalRelabels os := rfl

/-- Cons equation for `numSatPushesAt`. -/
theorem numSatPushesAt_cons (a b : V) (σ : GPUState N) (o : GPUOp V) (os : List (GPUOp V)) :
    σ.numSatPushesAt a b (o :: os) =
      (if o = .push a b ∧ σ.IsSatPush o then 1 else 0) + (σ.apply o).numSatPushesAt a b os := rfl

/-- Run concatenation law. -/
theorem run_append (σ : GPUState N) :
    ∀ (os₁ os₂ : List (GPUOp V)), σ.run (os₁ ++ os₂) = (σ.run os₁).run os₂
  | [], _ => rfl
  | o :: os₁, os₂ => run_append (σ.apply o) os₁ os₂

/-- Admissible-run concatenation law. -/
theorem isRun_append {σ : GPUState N} :
    ∀ {os₁ os₂ : List (GPUOp V)}, σ.IsRun os₁ → (σ.run os₁).IsRun os₂ → σ.IsRun (os₁ ++ os₂)
  | [], _, _, h₂ => h₂
  | _ :: _, _, h₁, h₂ => ⟨h₁.1, isRun_append h₁.2 h₂⟩

/-- Operation-count decomposition: every step is a relabel, saturating push, nonsaturating push, or
global relabel. -/
theorem length_eq (σ : GPUState N) (os : List (GPUOp V)) :
    os.length = σ.numPushRelabels os + σ.numGlobalRelabels os := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    have hrec := ih (σ.apply o)
    unfold numPushRelabels at hrec ⊢
    rw [List.length_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons,
      numGlobalRelabels_cons]
    cases o with
    | push u v =>
      by_cases h : σ.IsSatPush (.push u v) <;>
        simp only [GPUOp.not_isRelabel_push, GPUOp.isPush_push, GPUOp.not_isGlobalRelabel_push,
          h, not_true_eq_false, not_false_eq_true, true_and, ↓reduceIte] <;> omega
    | relabel u =>
      simp only [GPUOp.isRelabel_relabel, GPUOp.not_isPush_relabel,
        GPUOp.not_isGlobalRelabel_relabel, IsSatPush, false_and, ↓reduceIte]
      omega
    | globalRelabel =>
      simp only [GPUOp.not_isRelabel_globalRelabel, GPUOp.not_isPush_globalRelabel,
        GPUOp.isGlobalRelabel_globalRelabel, IsSatPush, false_and, ↓reduceIte]
      omega

/-! ### Invariants preserved by all GPU operations -/

/-- State invariant of GPU Static and Dynamic Maxflow: valid GPU height labeling together with
source-arc saturation (`c_f(s, v) = 0` for all `v ≠ s`). -/
structure Inv (σ : GPUState N) : Prop where
  /-- Valid GPU labeling (`h s = |V|`, `h t = 0`, deficient vertices at `0`, no steep arcs). -/
  valid : σ.flow.IsGPUValidLabeling σ.height
  /-- All non-loop arcs leaving `N.s` are saturated. -/
  sourceSat : σ.flow.SourceSaturated

/-- Every admissible GPU operation preserves `GPUState.Inv`. -/
theorem Inv.apply {σ : GPUState N} (hσ : σ.Inv) {o : GPUOp V} (ho : σ.Admissible o) :
    (σ.apply o).Inv := by
  cases o with
  | push u v =>
    have hp : σ.flow.CanGPUPush σ.height u v := ho
    have hvs : v ≠ N.s := by
      intro hEq
      have h1 := hp.height_eq
      have h2 := hp.active.2.2.2
      rw [hEq, hσ.valid.source] at h1
      omega
    refine ⟨⟨hσ.valid.source, hσ.valid.sink, ?_, ?_⟩, ?_⟩
    · intro x hx
      rcases isDynamicTarget_push_subset hp (Or.inr hx) with hxt | hdef
      · exact absurd hxt hx.2.1
      · exact hσ.valid.deficient_zero x hdef
    · intro x y hxy
      rcases Decidable.em (x = u ∧ y = v) with ⟨rfl, rfl⟩ | ha
      · exact hp.height_eq.le
      · rcases Decidable.em (x = v ∧ y = u) with ⟨rfl, rfl⟩ | hb
        · exact hp.height_eq ▸ Nat.le_add_right _ 2
        · have heq := σ.flow.resCap_pushBy_of_ne (σ.flow.pushAmount_le_resCap u v) ha hb
          exact hσ.valid.le_add_one x y (heq ▸ hxy)
    · intro w hw
      have h1 : ¬ (N.s = u ∧ w = v) := fun h => hp.active.1 h.1.symm
      have h2 : ¬ (N.s = v ∧ w = u) := fun h => hvs h.1.symm
      rw [apply_push_flow, σ.flow.resCap_push_of_ne h1 h2]
      exact hσ.sourceSat w hw
  | relabel u =>
    have hr : σ.flow.CanGPURelabel σ.height u := ho
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hσ.sourceSat⟩
    · rw [apply_relabel_height, Function.update_of_ne hr.active.1.symm]
      exact hσ.valid.source
    · rw [apply_relabel_height, Function.update_of_ne hr.active.2.1.symm]
      exact hσ.valid.sink
    · intro x hx
      rw [apply_relabel_flow] at hx
      have hxu : x ≠ u := by
        intro hEq
        subst hEq
        have := hx.2.2
        have := hr.active.2.2.1
        omega
      rw [apply_relabel_height, Function.update_of_ne hxu]
      exact hσ.valid.deficient_zero x hx
    · intro x y hxy
      rw [apply_relabel_flow] at hxy
      rw [apply_relabel_height]
      rcases eq_or_ne x u with rfl | hx
      · rcases eq_or_ne y x with rfl | hy
        · omega
        · rw [Function.update_self, Function.update_of_ne hy]
          exact σ.flow.relabelHeight_le hxy
      · rw [Function.update_of_ne hx]
        have hle := height_le_relabel_uncapped hr y
        exact (hσ.valid.le_add_one x y hxy).trans (Nat.add_le_add_right hle 1)
  | globalRelabel =>
    exact ⟨isGPUValidLabeling_backwardBFSDyn hσ.valid.source_ne_sink hσ.sourceSat, hσ.sourceSat⟩

/-- Every admissible run preserves `GPUState.Inv`. -/
theorem Inv.run {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)} (hos : σ.IsRun os) :
    (σ.run os).Inv := by
  induction os generalizing σ with
  | nil => exact hσ
  | cons o os ih => exact ih (hσ.apply hos.1) hos.2

/-- Every admissible GPU operation preserves `IsPreflow` (used for Static Maxflow). -/
theorem isPreflow_apply {σ : GPUState N} (hp : σ.flow.IsPreflow) {o : GPUOp V}
    (ho : σ.Admissible o) : (σ.apply o).flow.IsPreflow := by
  cases o with
  | push u v =>
    intro x hx
    rw [apply_push_flow, σ.flow.excess_push u v x]
    have h1 := hp x hx
    by_cases hxu : x = u
    · subst hxu
      have hle : (σ.flow.pushAmount x v : ℤ) ≤ σ.flow.excess x :=
        σ.flow.pushAmount_le_excess v h1
      split_ifs <;> omega
    · split_ifs <;> omega
  | relabel _ | globalRelabel => exact hp

/-- Every admissible run preserves `IsPreflow`. -/
theorem isPreflow_run {σ : GPUState N} (hp : σ.flow.IsPreflow) {os : List (GPUOp V)}
    (hos : σ.IsRun os) : (σ.run os).flow.IsPreflow := by
  induction os generalizing σ with
  | nil => exact hp
  | cons o os ih => exact ih (isPreflow_apply hp hos.1) hos.2

/-- Truncated height `min (h x) |V|` is non-decreasing across every admissible GPU step (`push`,
uncapped `relabel`, and `globalRelabel`). -/
theorem truncHeight_le_apply {σ : GPUState N} (hσ : σ.Inv) {o : GPUOp V} (ho : σ.Admissible o)
    (x : V) : σ.truncHeight x ≤ (σ.apply o).truncHeight x := by
  cases o with
  | push _ _ => exact le_rfl
  | relabel u =>
    exact min_le_min_right _ (height_le_relabel_uncapped ho x)
  | globalRelabel =>
    have h1 := min_height_le_backwardBFSDyn hσ.valid x
    have h2 := backwardBFSDyn_le_card σ.flow x
    unfold truncHeight
    rw [apply_globalRelabel_height]
    omega

/-- A local relabel strictly increases `truncHeight` at the relabeled vertex `u`. -/
theorem truncHeight_lt_relabel {σ : GPUState N} {u : V} (hr : σ.flow.CanGPURelabel σ.height u) :
    σ.truncHeight u < (σ.apply (.relabel u)).truncHeight u := by
  unfold truncHeight
  rw [apply_relabel_height, Function.update_self]
  have h1 := hr.active.2.2.2
  have h2 := hr.lt_relabelHeight
  omega

/-! ### Relabel bound: `≤ (|V| - 2)|V| ≤ |V|²` (`main.tex:372`) -/

/-- Relabel count plus initial sum of truncated heights is bounded by final sum of truncated
heights. -/
theorem numRelabels_add_sum_le {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)}
    (hos : σ.IsRun os) :
    σ.numRelabels os + ∑ v, σ.truncHeight v ≤ ∑ v, (σ.run os).truncHeight v := by
  induction os generalizing σ with
  | nil => simp [numRelabels, countOps]
  | cons o os ih =>
    have h1 := ih (hσ.apply hos.1) hos.2
    have hstep : (∑ v, σ.truncHeight v) + (if o.IsRelabel then 1 else 0) ≤
        ∑ v, (σ.apply o).truncHeight v := by
      cases o with
      | push _ _ => simp [truncHeight]
      | globalRelabel =>
        simp only [GPUOp.not_isRelabel_globalRelabel, ↓reduceIte, Nat.add_zero]
        exact Finset.sum_le_sum fun x _ => truncHeight_le_apply hσ hos.1 x
      | relabel u =>
        have hlt : ∑ v, σ.truncHeight v < ∑ v, (σ.apply (.relabel u)).truncHeight v :=
          Finset.sum_lt_sum (fun x _ => truncHeight_le_apply hσ hos.1 x)
            ⟨u, Finset.mem_univ _, truncHeight_lt_relabel hos.1⟩
        simp only [GPUOp.isRelabel_relabel, ↓reduceIte]
        omega
    rw [numRelabels_cons, run_cons]
    omega

omit [DecidableEq V] in
/-- Upper bound on the sum of truncated heights: `|V| + (|V| - 2)|V|`. -/
theorem sum_truncHeight_le {σ : GPUState N} (hσ : σ.Inv) :
    ∑ v, σ.truncHeight v ≤ Fintype.card V + (Fintype.card V - 2) * Fintype.card V := by
  classical
  have hst := hσ.valid.source_ne_sink
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N.s),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ N.t⟩)]
  have hs : σ.truncHeight N.s = Fintype.card V := by simp [truncHeight, hσ.valid.source]
  have ht : σ.truncHeight N.t = 0 := by simp [truncHeight, hσ.valid.sink]
  have hcard : ((Finset.univ.erase N.s).erase N.t).card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hle := Finset.sum_le_card_nsmul ((Finset.univ.erase N.s).erase N.t)
    (fun v => σ.truncHeight v) (Fintype.card V) fun v _ => min_le_right _ _
  rw [hcard, Nat.nsmul_eq_mul] at hle
  rw [hs, ht]
  omega

omit [DecidableEq V] in
/-- Lower bound on the sum of truncated heights: at least `|V|` (from `h(s) = |V|`). -/
theorem card_le_sum_truncHeight {σ : GPUState N} (hσ : σ.Inv) :
    Fintype.card V ≤ ∑ v, σ.truncHeight v := by
  have h1 := Finset.single_le_sum (f := fun v => σ.truncHeight v)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ N.s)
  simp only [truncHeight, hσ.valid.source, min_self] at h1
  exact h1

/-- **Relabel bound (`main.tex:372`)**: Every GPU run (static or dynamic, with arbitrary global
Backward-BFS relabels) performs at most `(|V| - 2)|V|` local relabels (hence at most `|V|²`). -/
theorem numRelabels_le {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)} (hos : σ.IsRun os) :
    σ.numRelabels os ≤ (Fintype.card V - 2) * Fintype.card V := by
  have h1 := numRelabels_add_sum_le hσ hos
  have h2 := sum_truncHeight_le (hσ.run hos)
  have h3 := card_le_sum_truncHeight hσ
  omega

/-! ### Saturating-push bound: `≤ |V| |E|` (`main.tex:373`) -/

/-- Bookkeeping invariant for saturating pushes on arc `(a, b)`: after `c` saturating pushes from
`a` to `b`, truncated heights have grown by `2c` and `2c ≤ |V|`. -/
def PairInv (a b : V) (σ : GPUState N) (c : ℕ) : Prop :=
  (σ.flow.resCap a b = 0 → 2 * c ≤ σ.truncHeight a + 1) ∧
    (0 < σ.flow.resCap a b → 2 * c ≤ σ.truncHeight b) ∧
    2 * c ≤ Fintype.card V

/-- Every admissible GPU operation preserves `PairInv` while counting saturating pushes on `(a, b)`.
-/
theorem PairInv.apply {a b : V} {σ : GPUState N} (hσ : σ.Inv) {c : ℕ} (hc : σ.PairInv a b c)
    {o : GPUOp V} (ho : σ.Admissible o) :
    (σ.apply o).PairInv a b (c + if o = .push a b ∧ σ.IsSatPush o then 1 else 0) := by
  cases o with
  | relabel u =>
    rw [ite_eq_right (fun h => by cases h.1), Nat.add_zero]
    have hle := truncHeight_le_apply hσ ho
    exact ⟨fun h0 => by have := hc.1 h0; have := hle a; omega,
      fun hpos => (hc.2.1 hpos).trans (hle b), hc.2.2⟩
  | globalRelabel =>
    rw [ite_eq_right (fun h => by cases h.1), Nat.add_zero]
    have hle := truncHeight_le_apply hσ ho
    exact ⟨fun h0 => by have := hc.1 h0; have := hle a; omega,
      fun hpos => (hc.2.1 hpos).trans (hle b), hc.2.2⟩
  | push u v =>
    have hp : σ.flow.CanGPUPush σ.height u v := ho
    have huv := hp.ne
    have hδ := σ.flow.pushAmount_le_resCap u v
    have hδpos := hp.pushAmount_pos
    have hu_lt := hp.active.2.2.2
    have heq := hp.height_eq
    simp only [PairInv, apply_push_flow, apply_push_height, truncHeight] at hc ⊢
    by_cases hab : u = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := hab
      have hr := σ.flow.resCap_pushBy_self huv hδ
      have hc2 := hc.2.1 hp.resCap_pos
      by_cases hsat : σ.flow.pushAmount u v = σ.flow.resCap u v
      · rw [ite_eq_left ⟨rfl, hsat⟩]
        refine ⟨fun _ => by omega, fun hpos => ?_, by omega⟩
        change 0 < (σ.flow.pushBy u v _ hδ).resCap u v at hpos
        omega
      · rw [ite_eq_right fun h => hsat h.2, Nat.add_zero]
        refine ⟨fun h0 => ?_, fun _ => hc2, hc.2.2⟩
        change (σ.flow.pushBy u v _ hδ).resCap u v = 0 at h0
        omega
    · rw [ite_eq_right fun ⟨h, _⟩ => hab (GPUOp.push.inj h), Nat.add_zero]
      by_cases hba : u = b ∧ v = a
      · obtain ⟨rfl, rfl⟩ := hba
        have hr := σ.flow.resCap_pushBy_swap huv hδ
        have ⟨hc1, hc2, hc3⟩ := hc
        refine ⟨fun h0 => ?_, fun _ => by omega, hc3⟩
        change (σ.flow.pushBy u v _ hδ).resCap v u = 0 at h0
        omega
      · have hne := σ.flow.resCap_pushBy_of_ne hδ
          (fun h => hab ⟨h.1.symm, h.2.symm⟩) (fun h => hba ⟨h.2.symm, h.1.symm⟩)
        change ((σ.flow.pushBy u v _ hδ).resCap a b = 0 → _) ∧
          (0 < (σ.flow.pushBy u v _ hδ).resCap a b → _) ∧ _
        rwa [hne]

/-- Run induction for `PairInv`. -/
theorem PairInv.run {a b : V} {σ : GPUState N} (hσ : σ.Inv) {c : ℕ} (hc : σ.PairInv a b c)
    {os : List (GPUOp V)} (hos : σ.IsRun os) :
    (σ.run os).PairInv a b (c + σ.numSatPushesAt a b os) := by
  induction os generalizing σ c with
  | nil => simpa [numSatPushesAt, countOps] using hc
  | cons o os ih =>
    rw [numSatPushesAt_cons, run_cons, ← Nat.add_assoc]
    exact ih (hσ.apply hos.1) (hc.apply hσ hos.1) hos.2

/-- Every ordered arc `(a, b)` receives at most `|V| / 2` saturating pushes (`2 * c ≤ |V|`). -/
theorem two_mul_numSatPushesAt_le {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)}
    (hos : σ.IsRun os) (a b : V) :
    2 * σ.numSatPushesAt a b os ≤ Fintype.card V := by
  have h := PairInv.run hσ (a := a) (b := b) (c := 0)
    ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, Nat.zero_le _⟩ hos
  simpa using h.2.2

/-- Total saturating pushes decompose as the sum over all vertex pairs. -/
theorem numSatPushes_eq_sum (σ : GPUState N) (os : List (GPUOp V)) :
    σ.numSatPushes os = ∑ e : V × V, σ.numSatPushesAt e.1 e.2 os := by
  induction os generalizing σ with
  | nil => simp [numSatPushes, numSatPushesAt, countOps]
  | cons o os ih =>
    rw [numSatPushes_cons, ih (σ.apply o)]
    simp only [numSatPushesAt_cons, Finset.sum_add_distrib]
    congr 1
    cases o with
    | relabel _ | globalRelabel => simp [IsSatPush]
    | push u v =>
      rw [Finset.sum_eq_single (u, v)]
      · simp
      · rintro ⟨a, b⟩ _ he
        exact ite_eq_right fun ⟨h, _⟩ => he (by rw [(GPUOp.push.inj h).1, (GPUOp.push.inj h).2])
      · exact fun h => absurd (Finset.mem_univ _) h

/-- Non-edges `(a, b) ∉ N.symArcs` never receive a saturating push. -/
theorem numSatPushesAt_eq_zero {a b : V} (hab : (a, b) ∉ N.symArcs) (σ : GPUState N)
    {os : List (GPUOp V)} (hos : σ.IsRun os) : σ.numSatPushesAt a b os = 0 := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    rw [numSatPushesAt_cons, ih (σ.apply o) hos.2, Nat.add_zero, ite_eq_right]
    rintro ⟨rfl, _⟩
    have hp : σ.flow.CanGPUPush σ.height a b := hos.1
    have hle := σ.flow.resCap_le_cap_add_cap a b
    have hpos := hp.resCap_pos
    exact hab (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.ne, by dsimp; omega⟩)

/-- **Saturating-push bound (`main.tex:373`)**: Every GPU run (static or dynamic) performs at most
`|V| · |E|` saturating pushes, where `E = N.posArcs`. -/
theorem numSatPushes_le_card_mul_posArcs {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)}
    (hos : σ.IsRun os) : σ.numSatPushes os ≤ Fintype.card V * N.posArcs.card := by
  have h2 : 2 * σ.numSatPushes os ≤ Fintype.card V * N.symArcs.card := by
    rw [numSatPushes_eq_sum, ← Finset.sum_subset (Finset.subset_univ N.symArcs)
      (fun e _ he => numSatPushesAt_eq_zero he σ hos), Finset.mul_sum]
    simpa only [Nat.nsmul_eq_mul, Nat.mul_comm] using
      Finset.sum_le_card_nsmul N.symArcs (fun e : V × V => 2 * σ.numSatPushesAt e.1 e.2 os)
        (Fintype.card V) (fun e _ => two_mul_numSatPushesAt_le hσ hos e.1 e.2)
  have hsym := N.card_symArcs_le_two_mul_posArcs
  have h3 : Fintype.card V * N.symArcs.card ≤ 2 * (Fintype.card V * N.posArcs.card) := by
    calc Fintype.card V * N.symArcs.card
        ≤ Fintype.card V * (2 * N.posArcs.card) := Nat.mul_le_mul_left _ hsym
      _ = 2 * (Fintype.card V * N.posArcs.card) := by ring
  omega

/-! ### Nonsaturating-push bound: `< 4|V|²(|V| + |E|)` (`main.tex:374`) -/

/-- Potential function `Φ(σ) = ∑_{v active} h(v)` summing heights of GPU-active vertices. -/
@[expose] def potential (σ : GPUState N) : ℕ :=
  ∑ v, if σ.flow.IsGPUActive σ.height v then σ.height v else 0

private theorem sum_split_two {u v : V} (huv : u ≠ v) (g : V → ℕ) :
    ∑ x, g x = g u + g v + ∑ x ∈ (Finset.univ.erase u).erase v, g x := by
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hv : v ∈ (Finset.univ.erase u : Finset V) :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hv, Nat.add_assoc]

private theorem potential_height_step_le {f : Pseudoflow N} {h₁ h₂ : V → ℕ}
    (hle : ∀ x, min (h₁ x) (Fintype.card V) ≤ min (h₂ x) (Fintype.card V)) :
    (∑ x, if f.IsGPUActive h₂ x then h₂ x else 0) + ∑ x, min (h₁ x) (Fintype.card V) ≤
      (∑ x, if f.IsGPUActive h₁ x then h₁ x else 0) + ∑ x, min (h₂ x) (Fintype.card V) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hx := hle x
  by_cases h2 : f.IsGPUActive h₂ x
  · have h1 : f.IsGPUActive h₁ x :=
      ⟨h2.1, h2.2.1, h2.2.2.1, by have := h2.2.2.2; omega⟩
    rw [ite_eq_left h2, ite_eq_left h1]
    have := h2.2.2.2
    have := h1.2.2.2
    omega
  · rw [ite_eq_right h2, Nat.zero_add]
    split_ifs <;> omega

/-- One admissible GPU step raises `Φ` by at most the truncated-height increase plus `|V| - 1` for
a saturating push, and drops `Φ` by at least `1` for a nonsaturating push. -/
theorem potential_apply_le {σ : GPUState N} (hσ : σ.Inv) {o : GPUOp V} (ho : σ.Admissible o) :
    (σ.apply o).potential + ∑ v, σ.truncHeight v +
        (if o.IsPush ∧ ¬ σ.IsSatPush o then 1 else 0) ≤
      σ.potential + ∑ v, (σ.apply o).truncHeight v +
        (Fintype.card V - 1) * (if σ.IsSatPush o then 1 else 0) := by
  cases o with
  | relabel u =>
    simp only [GPUOp.not_isPush_relabel, IsSatPush, false_and, ↓reduceIte, Nat.mul_zero,
      Nat.add_zero]
    exact potential_height_step_le fun x => truncHeight_le_apply hσ ho x
  | globalRelabel =>
    simp only [GPUOp.not_isPush_globalRelabel, IsSatPush, false_and, ↓reduceIte, Nat.mul_zero,
      Nat.add_zero]
    exact potential_height_step_le fun x => truncHeight_le_apply hσ ho x
  | push u v =>
    have hp : σ.flow.CanGPUPush σ.height u v := ho
    have huv := hp.ne
    have hdec := sum_split_two huv
    change (∑ x, if (σ.flow.push u v).IsGPUActive σ.height x then σ.height x else 0) +
        ∑ v, σ.truncHeight v +
        (if (GPUOp.push u v : GPUOp V).IsPush ∧ ¬ σ.IsSatPush (.push u v) then 1 else 0) ≤
      (∑ x, if σ.flow.IsGPUActive σ.height x then σ.height x else 0) +
        ∑ v, σ.truncHeight v +
        (Fintype.card V - 1) * (if σ.IsSatPush (.push u v) then 1 else 0)
    rw [hdec (fun x => if (σ.flow.push u v).IsGPUActive σ.height x then σ.height x else 0),
      hdec (fun x => if σ.flow.IsGPUActive σ.height x then σ.height x else 0)]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v,
        (if (σ.flow.push u v).IsGPUActive σ.height x then σ.height x else 0) =
        ∑ x ∈ (Finset.univ.erase u).erase v,
          (if σ.flow.IsGPUActive σ.height x then σ.height x else 0) :=
      Finset.sum_congr rfl fun x hx => by
        have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxv : x ≠ v := Finset.ne_of_mem_erase hx
        have hex : (σ.flow.push u v).excess x = σ.flow.excess x := by
          rw [σ.flow.excess_push u v x, ite_eq_right hxu, ite_eq_right hxv, sub_zero, add_zero]
        simp only [Pseudoflow.isGPUActive_iff_of_excess_eq hex]
    rw [hrest]
    have hexu : (σ.flow.push u v).excess u = σ.flow.excess u - σ.flow.pushAmount u v := by
      rw [σ.flow.excess_push u v u, ite_eq_left rfl, ite_eq_right huv, add_zero]
    have hTv : (if (σ.flow.push u v).IsGPUActive σ.height v then σ.height v else 0) ≤
        σ.height v := by
      split_ifs <;> omega
    have hu_lt := hp.active.2.2.2
    have heq := hp.height_eq
    rw [ite_eq_left hp.active]
    by_cases hsat : σ.IsSatPush (.push u v)
    · simp only [hsat, not_true_eq_false, and_false, ↓reduceIte, Nat.mul_one, Nat.add_zero]
      have hTu : (if (σ.flow.push u v).IsGPUActive σ.height u then σ.height u else 0) ≤
          σ.height u := by
        split_ifs <;> omega
      omega
    · simp only [GPUOp.isPush_push, hsat, not_false_eq_true, and_self, ↓reduceIte, Nat.mul_zero,
        Nat.add_zero]
      have hact_pos := hp.active.2.2.1
      have hne_cap : σ.flow.pushAmount u v ≠ σ.flow.resCap u v := hsat
      have hamt : (σ.flow.pushAmount u v : ℤ) = σ.flow.excess u :=
        σ.flow.pushAmount_eq_excess_of_ne_resCap hact_pos.le hne_cap
      have hTu0 : ¬ (σ.flow.push u v).IsGPUActive σ.height u := fun h => by
        have := h.2.2.1
        omega
      rw [ite_eq_right hTu0]
      omega

/-- Telescoped potential bound over any admissible GPU run. -/
theorem numNonsatPushes_add_le {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)}
    (hos : σ.IsRun os) :
    σ.numNonsatPushes os + (σ.run os).potential + ∑ v, σ.truncHeight v ≤
      σ.potential + ∑ v, (σ.run os).truncHeight v +
        (Fintype.card V - 1) * σ.numSatPushes os := by
  induction os generalizing σ with
  | nil => simp [numNonsatPushes, numSatPushes, countOps]
  | cons o os ih =>
    have h1 := ih (hσ.apply hos.1) hos.2
    have h2 := potential_apply_le hσ hos.1
    rw [numNonsatPushes_cons, numSatPushes_cons, run_cons, Nat.mul_add]
    omega

/-- Initial potential is bounded above by the non-source truncated-height sum (hence
`σ.potential + |V| ≤ ∑ v, σ.truncHeight v`, canceling `σ.potential` even for dynamic runs). -/
theorem potential_add_card_le_sum_truncHeight {σ : GPUState N} (hσ : σ.Inv) :
    σ.potential + Fintype.card V ≤ ∑ v, σ.truncHeight v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N.s)]
  have hs : σ.truncHeight N.s = Fintype.card V := by simp [truncHeight, hσ.valid.source]
  rw [hs]
  have hpot : σ.potential = ∑ v ∈ Finset.univ.erase N.s,
      if σ.flow.IsGPUActive σ.height v then σ.height v else 0 := by
    unfold potential
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N.s)]
    have hns : ¬ σ.flow.IsGPUActive σ.height N.s := fun h => h.1 rfl
    rw [ite_eq_right hns, Nat.zero_add]
  rw [hpot, Nat.add_comm]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun v _ => ?_) _
  by_cases hv : σ.flow.IsGPUActive σ.height v
  · rw [ite_eq_left hv]
    have := hv.2.2.2
    unfold truncHeight
    omega
  · rw [ite_eq_right hv]
    exact Nat.zero_le _

/-- **Nonsaturating-push bound (`main.tex:374`)**: Every GPU run (static or dynamic) performs at
most `(|V| - 2)|V| + (|V| - 1)|V||E|` nonsaturating pushes. -/
theorem numNonsatPushes_le {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)} (hos : σ.IsRun os) :
    σ.numNonsatPushes os ≤
      (Fintype.card V - 2) * Fintype.card V +
        (Fintype.card V - 1) * (Fintype.card V * N.posArcs.card) := by
  have h1 := numNonsatPushes_add_le hσ hos
  have h2 := potential_add_card_le_sum_truncHeight hσ
  have h3 := sum_truncHeight_le (hσ.run hos)
  have h4 := Nat.mul_le_mul_left (Fintype.card V - 1) (numSatPushes_le_card_mul_posArcs hσ hos)
  omega

/-- **Nonsaturating-push bound (`main.tex:374`, paper form)**: strictly fewer than
`4|V|²(|V| + |E|)` nonsaturating pushes whenever `s ≠ t`. -/
theorem numNonsatPushes_lt {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)} (hos : σ.IsRun os) :
    σ.numNonsatPushes os < 4 * Fintype.card V ^ 2 * (Fintype.card V + N.posArcs.card) := by
  have h := numNonsatPushes_le hσ hos
  have hst := hσ.valid.source_ne_sink
  have hcard2 : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff.mpr ⟨N.s, N.t, hst⟩
  have hsub2 : Fintype.card V - 2 < Fintype.card V := by omega
  have hsub1 : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ _
  have h1 : (Fintype.card V - 2) * Fintype.card V < 4 * Fintype.card V ^ 2 * Fintype.card V := by
    have hsq : Fintype.card V ^ 2 = Fintype.card V * Fintype.card V := sq _
    have ha : (Fintype.card V - 2) * Fintype.card V < Fintype.card V * Fintype.card V :=
      Nat.mul_lt_mul_of_pos_right hsub2 (by omega)
    nlinarith
  have h2 : (Fintype.card V - 1) * (Fintype.card V * N.posArcs.card) ≤
      4 * Fintype.card V ^ 2 * N.posArcs.card := by
    have hsq : Fintype.card V ^ 2 = Fintype.card V * Fintype.card V := sq _
    have ha : (Fintype.card V - 1) * (Fintype.card V * N.posArcs.card) ≤
        Fintype.card V * (Fintype.card V * N.posArcs.card) := Nat.mul_le_mul_right _ hsub1
    nlinarith
  have hdist : 4 * Fintype.card V ^ 2 * (Fintype.card V + N.posArcs.card) =
      4 * Fintype.card V ^ 2 * Fintype.card V + 4 * Fintype.card V ^ 2 * N.posArcs.card := by ring
  omega

/-- When `N.posArcs` is empty (`|E| = 0`), every pseudoflow has zero excess everywhere, so no
vertex is ever active and every GPU run performs `0` pushes and `0` local relabels. -/
theorem numPushRelabels_eq_zero_of_posArcs_empty {σ : GPUState N} (hE : N.posArcs.card = 0)
    {os : List (GPUOp V)} (hos : σ.IsRun os) : σ.numPushRelabels os = 0 := by
  have hcap0 : ∀ u v, u ≠ v → N.cap u v = 0 := by
    intro u v huv
    by_contra hpos
    have hmem : (u, v) ∈ N.posArcs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, Nat.pos_of_ne_zero hpos⟩
    have := Finset.card_pos.mpr ⟨(u, v), hmem⟩
    omega
  have hno_act : ∀ τ : GPUState N, ∀ u, ¬ τ.flow.IsGPUActive τ.height u := by
    intro τ u hu
    have hf0 : ∀ x y, x ≠ y → τ.flow x y = 0 := fun x y hxy =>
      Nat.eq_zero_of_le_zero ((τ.flow.le_cap x y).trans (hcap0 x y hxy).le)
    have hex0 : τ.flow.excess u = 0 := by
      rw [Pseudoflow.excess_eq_sub_sum]
      rw [Finset.sum_eq_single u (fun x _ hxu => by simp [hf0 x u hxu]) (by simp),
        Finset.sum_eq_single u (fun w _ hwu => by simp [hf0 u w hwu.symm]) (by simp), sub_self]
    have := hu.2.2.1
    omega
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | push u v => exact absurd hos.1.active (hno_act σ u)
    | relabel u => exact absurd hos.1.active (hno_act σ u)
    | globalRelabel =>
      have hrec := ih hos.2
      unfold numPushRelabels at hrec ⊢
      rw [numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons]
      simp only [GPUOp.not_isRelabel_globalRelabel, GPUOp.not_isPush_globalRelabel, IsSatPush,
        false_and, ↓reduceIte, Nat.zero_add]
      exact hrec

/-- **Main Termination Complexity Theorem (`main.tex:370, 492`)**: Every GPU push–relabel +
global-relabel run (both Static Algorithm 1 and Dynamic Algorithm 5) performs at most
`3 * |V|² * |E|` pushes and local relabels (`O(|V|²|E|)` unconditionally, including `|E| = 0`). -/
theorem numPushRelabels_le {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)} (hos : σ.IsRun os) :
    σ.numPushRelabels os ≤ 3 * Fintype.card V ^ 2 * N.posArcs.card := by
  by_cases hE : N.posArcs.card = 0
  · rw [numPushRelabels_eq_zero_of_posArcs_empty hE hos]
    exact Nat.zero_le _
  · have hEpos : 1 ≤ N.posArcs.card := Nat.pos_of_ne_zero hE
    have hrel := numRelabels_le hσ hos
    have hsat := numSatPushes_le_card_mul_posArcs hσ hos
    have hnsat := numNonsatPushes_le hσ hos
    unfold numPushRelabels
    have hsq : Fintype.card V ^ 2 = Fintype.card V * Fintype.card V := sq _
    have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨N.s⟩
    have hcomb1 : 2 * ((Fintype.card V - 2) * Fintype.card V) ≤
        2 * Fintype.card V ^ 2 * N.posArcs.card := by
      have ha : (Fintype.card V - 2) * Fintype.card V ≤ Fintype.card V ^ 2 := by
        rw [hsq]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      nlinarith
    have hcomb2 : Fintype.card V * N.posArcs.card +
        (Fintype.card V - 1) * (Fintype.card V * N.posArcs.card) =
        Fintype.card V ^ 2 * N.posArcs.card := by
      rw [Nat.add_comm, ← Nat.succ_mul, show (Fintype.card V - 1).succ = Fintype.card V by omega,
        ← Nat.mul_assoc, hsq]
    have h3 : 2 * Fintype.card V ^ 2 * N.posArcs.card + Fintype.card V ^ 2 * N.posArcs.card =
        3 * Fintype.card V ^ 2 * N.posArcs.card := by ring
    omega

/-- Global-relabel bound (`main.tex:376`): a run has no adjacent global relabels when every pair of
global relabels is separated by at least one push or local relabel (as guaranteed by Algorithms 1
and 5). -/
def NoAdjacentGlobalRelabels : List (GPUOp V) → Prop
  | [] => True
  | .push _ _ :: os => NoAdjacentGlobalRelabels os
  | .relabel _ :: os => NoAdjacentGlobalRelabels os
  | .globalRelabel :: [] => True
  | .globalRelabel :: .globalRelabel :: _ => False
  | .globalRelabel :: .push _ _ :: os => NoAdjacentGlobalRelabels os
  | .globalRelabel :: .relabel _ :: os => NoAdjacentGlobalRelabels os

/-- Counting bound on global relabels in any run without consecutive global relabels. -/
theorem numGlobalRelabels_le_succ_numPushRelabels (σ : GPUState N) :
    ∀ (os : List (GPUOp V)), NoAdjacentGlobalRelabels os →
      σ.numGlobalRelabels os ≤ 1 + σ.numPushRelabels os
  | [], _ => by simp [numGlobalRelabels, numPushRelabels, countOps]
  | .push u v :: os, hno => by
    have hrec := numGlobalRelabels_le_succ_numPushRelabels (σ.apply (.push u v)) os hno
    unfold numPushRelabels at hrec ⊢
    rw [numGlobalRelabels_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons]
    by_cases hs : σ.IsSatPush (.push u v) <;>
      simp only [GPUOp.not_isGlobalRelabel_push, GPUOp.not_isRelabel_push, GPUOp.isPush_push, hs,
        not_true_eq_false, not_false_eq_true, true_and, ↓reduceIte] <;> omega
  | .relabel u :: os, hno => by
    have hrec := numGlobalRelabels_le_succ_numPushRelabels (σ.apply (.relabel u)) os hno
    unfold numPushRelabels at hrec ⊢
    rw [numGlobalRelabels_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons]
    simp only [GPUOp.not_isGlobalRelabel_relabel, GPUOp.isRelabel_relabel,
      GPUOp.not_isPush_relabel, IsSatPush, false_and, ↓reduceIte]
    omega
  | .globalRelabel :: [], _ => by
    unfold numPushRelabels
    rw [numGlobalRelabels_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons]
    simp [numGlobalRelabels, numRelabels, numSatPushes, numNonsatPushes, countOps, IsSatPush]
  | .globalRelabel :: .globalRelabel :: _, hno => False.elim hno
  | .globalRelabel :: .push u v :: os, hno => by
    have hrec := numGlobalRelabels_le_succ_numPushRelabels
      ((σ.apply .globalRelabel).apply (.push u v)) os hno
    unfold numPushRelabels at hrec ⊢
    rw [numGlobalRelabels_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons,
      numGlobalRelabels_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons]
    by_cases hs : (σ.apply .globalRelabel).IsSatPush (.push u v)
    · simp only [GPUOp.isGlobalRelabel_globalRelabel, GPUOp.not_isRelabel_globalRelabel,
        GPUOp.not_isPush_globalRelabel, GPUOp.not_isGlobalRelabel_push, GPUOp.not_isRelabel_push,
        GPUOp.isPush_push, hs, not_true_eq_false, true_and, false_and, ↓reduceIte]
      have h0 : ¬ σ.IsSatPush .globalRelabel := id
      rw [ite_eq_right h0]
      omega
    · simp only [GPUOp.isGlobalRelabel_globalRelabel, GPUOp.not_isRelabel_globalRelabel,
        GPUOp.not_isPush_globalRelabel, GPUOp.not_isGlobalRelabel_push, GPUOp.not_isRelabel_push,
        GPUOp.isPush_push, hs, not_false_eq_true, true_and, false_and, ↓reduceIte]
      have h0 : ¬ σ.IsSatPush .globalRelabel := id
      rw [ite_eq_right h0]
      omega
  | .globalRelabel :: .relabel u :: os, hno => by
    have hrec := numGlobalRelabels_le_succ_numPushRelabels
      ((σ.apply .globalRelabel).apply (.relabel u)) os hno
    unfold numPushRelabels at hrec ⊢
    rw [numGlobalRelabels_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons,
      numGlobalRelabels_cons, numRelabels_cons, numSatPushes_cons, numNonsatPushes_cons]
    simp only [GPUOp.isGlobalRelabel_globalRelabel, GPUOp.not_isRelabel_globalRelabel,
      GPUOp.not_isPush_globalRelabel, GPUOp.not_isGlobalRelabel_relabel, GPUOp.isRelabel_relabel,
      GPUOp.not_isPush_relabel, IsSatPush, false_and, ↓reduceIte]
    omega

/-- Explicit total-operation budget `1 + 6 * |V|² * |E|` bounding every productive GPU run
(pushes + local relabels + global relabels). -/
@[expose] def maxGPUOps (N : Network V) : ℕ :=
  1 + 6 * Fintype.card V ^ 2 * N.posArcs.card

/-- Every productive admissible GPU run has total length at most `maxGPUOps N`. -/
theorem length_le_maxGPUOps {σ : GPUState N} (hσ : σ.Inv) {os : List (GPUOp V)}
    (hos : σ.IsRun os) (hno : NoAdjacentGlobalRelabels os) : os.length ≤ maxGPUOps N := by
  rw [length_eq σ os]
  have h1 := numPushRelabels_le hσ hos
  have h2 := numGlobalRelabels_le_succ_numPushRelabels σ os hno
  have h3 : 3 * Fintype.card V ^ 2 * N.posArcs.card + 3 * Fintype.card V ^ 2 * N.posArcs.card =
      6 * Fintype.card V ^ 2 * N.posArcs.card := by ring
  unfold maxGPUOps
  omega

end GPUState

end TransitionSystem

/-! ### Dynamic Batch Update Preprocessing (Algorithm 5, `main.tex:399-416`) -/

section DynamicPreprocessing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Raw signed residual capacity after applying a batch of capacity updates `cap'` to network `N`
carrying pseudoflow `f` (Algorithm 5 line 400: `c_f(u, v) + c'_{uv} - c_{uv}`). -/
@[expose] def rawUpdatedResCap (N : Network V) (cap' : V → V → ℕ) (f : Pseudoflow N)
    (u v : V) : ℤ :=
  (f.resCap u v : ℤ) + (cap' u v : ℤ) - (N.cap u v : ℤ)

/-- Clamped residual-capacity state on the updated network `N' = ⟨cap', N.s, N.t⟩` implementing
Algorithm 5 lines 402–409: whenever `rawUpdatedResCap u v < 0`, flow is sent in the reverse
direction so `c_f(u, v) ← 0` and `c_f(v, u) ← c_f(v, u) + c_f(u, v)`. Because
`rawUpdatedResCap u v + rawUpdatedResCap v u = cap' u v + cap' v u ≥ 0`, at most one direction can
be negative and the clamped result is a valid non-negative `ResidualState`. -/
@[expose] def clampedResidualState (N : Network V) (cap' : V → V → ℕ) (f : Pseudoflow N) :
    ResidualState ⟨cap', N.s, N.t⟩ where
  resCap u v :=
    let ruv := rawUpdatedResCap N cap' f u v
    let rvu := rawUpdatedResCap N cap' f v u
    if ruv < 0 then 0
    else if rvu < 0 then (ruv + rvu).toNat
    else ruv.toNat
  sum_eq u v := by
    have hsum : rawUpdatedResCap N cap' f u v + rawUpdatedResCap N cap' f v u =
        (cap' u v : ℤ) + (cap' v u : ℤ) := by
      unfold rawUpdatedResCap
      have h0 := f.resCap_add_swap u v
      omega
    dsimp only
    split_ifs <;> omega

/-- Saturate every non-loop outgoing arc from `N.s` (Algorithm 5 lines 411–416, using residual
accumulation rather than overwriting `e(u)`): sets `f'(s, u) = cap s u` and `f'(u, s) = 0` for all
`u ≠ s`. -/
@[expose] def saturateSource {N : Network V} (g : Pseudoflow N) : Pseudoflow N where
  toFun u v :=
    if u = N.s ∧ v ≠ N.s then N.cap u v
    else if v = N.s ∧ u ≠ N.s then 0
    else g u v
  le_cap u v := by
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
    · exact g.le_cap u v

omit [Fintype V] in
/-- `saturateSource g` saturates every non-loop arc leaving `N.s`. -/
theorem sourceSaturated_saturateSource {N : Network V} (g : Pseudoflow N) :
    (saturateSource g).SourceSaturated := by
  intro v hv
  rw [Pseudoflow.resCap_eq]
  simp [saturateSource, hv]

/-- Excess update of `saturateSource`: every `u ≠ s` gains exactly the previously remaining
residual capacity `g.resCap N.s u` pushed out of `s` (contrasting with the literal overwrite
`e(u) ← c_{su}` at `main.tex:414`). -/
theorem excess_saturateSource {N : Network V} (g : Pseudoflow N) {u : V} (hus : u ≠ N.s) :
    (saturateSource g).excess u = g.excess u + (g.resCap N.s u : ℤ) := by
  have hpt : ∀ x : V,
      ((saturateSource g x u : ℤ) - (saturateSource g u x : ℤ)) =
        ((g x u : ℤ) - (g u x : ℤ)) +
          if x = N.s then (g.resCap N.s u : ℤ) else 0 := by
    intro x
    unfold saturateSource
    dsimp only
    by_cases hxs : x = N.s
    · subst hxs
      have hcoe := g.resCap_coe N.s u
      simp only [hus, ne_eq, not_false_eq_true, and_self, ↓reduceIte, not_true_eq_false,
        Nat.cast_zero]
      omega
    · simp only [hxs, hus, false_and, ↓reduceIte, add_zero]
  have h1 : (saturateSource g).excess u =
      ∑ x, ((saturateSource g x u : ℤ) - (saturateSource g u x : ℤ)) :=
    (saturateSource g).excess_eq_sum_sub u
  have h2 : g.excess u = ∑ x, ((g x u : ℤ) - (g u x : ℤ)) := g.excess_eq_sum_sub u
  rw [h1, h2]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ N.s, ite_eq_left (Finset.mem_univ _)]

/-- Initial GPU state for Algorithm 5 (Dynamic Maxflow) after applying batch capacity updates
`cap'`, clamping negative residuals, saturating source arcs, and running dynamic Backward BFS
(Algorithm 6). -/
@[expose] def dynamicInit (N : Network V) (cap' : V → V → ℕ) (f : Pseudoflow N) :
    GPUState ⟨cap', N.s, N.t⟩ :=
  let g := saturateSource (clampedResidualState N cap' f).reconstructFlow
  ⟨g, backwardBFSDyn g⟩

/-- `dynamicInit` establishes `GPUState.Inv` on the updated network whenever `N.s ≠ N.t`. -/
theorem inv_dynamicInit (N : Network V) (cap' : V → V → ℕ) (f : Pseudoflow N) (hst : N.s ≠ N.t) :
    (dynamicInit N cap' f).Inv :=
  ⟨isGPUValidLabeling_backwardBFSDyn hst (sourceSaturated_saturateSource _),
    sourceSaturated_saturateSource _⟩

/-- Initial GPU state for Algorithm 1 (GPU-Static-Maxflow): source-saturated initial preflow
together with static Backward BFS (Algorithm 4). -/
@[expose] def staticInit (N : Network V) : GPUState N :=
  let f := Pseudoflow.staticInitial N
  ⟨f, backwardBFS f⟩

/-- `staticInit N` establishes `GPUState.Inv` and `IsPreflow` whenever `N.s ≠ N.t`. -/
theorem inv_staticInit (N : Network V) (hst : N.s ≠ N.t) :
    (staticInit N).Inv ∧ (staticInit N).flow.IsPreflow :=
  ⟨⟨isGPUValidLabeling_backwardBFS hst (Pseudoflow.isPreflow_staticInitial N)
      (Pseudoflow.sourceSaturated_staticInitial N),
    Pseudoflow.sourceSaturated_staticInitial N⟩,
    Pseudoflow.isPreflow_staticInitial N⟩

end DynamicPreprocessing

/-! ### Executable Algorithms 1, 2, and 5 (`main.tex:207-268, 396-431`) -/

section ExecutableAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V] {N : Network V}

/-- Find the lowest-height residual out-neighbour `v̂` of `u` in `vs` (Algorithm 2 lines 244–252).
-/
@[expose] def lowestResNbr (σ : GPUState N) (u : V) : List V → Option V
  | [] => none
  | v :: vs =>
    if 0 < σ.flow.resCap u v then
      match lowestResNbr σ u vs with
      | none => some v
      | some w => if σ.height v ≤ σ.height w then some v else some w
    else
      lowestResNbr σ u vs

omit [Fintype V] [DecidableEq V] in
/-- Specification of `lowestResNbr`: if it returns `some v`, then `0 < c_f(u, v)` and `h(v) ≤ h(w)`
for every residual out-neighbour `w ∈ vs`; if it returns `none`, no vertex in `vs` is a residual
out-neighbour of `u`. -/
theorem lowestResNbr_spec (σ : GPUState N) (u : V) :
    ∀ vs : List V,
      match lowestResNbr σ u vs with
      | none => ∀ w ∈ vs, σ.flow.resCap u w = 0
      | some v => 0 < σ.flow.resCap u v ∧ ∀ w ∈ vs, 0 < σ.flow.resCap u w → σ.height v ≤ σ.height w
  | [] => by simp [lowestResNbr]
  | v :: vs => by
    have ih := lowestResNbr_spec σ u vs
    unfold lowestResNbr
    by_cases hv : 0 < σ.flow.resCap u v
    · simp only [hv, ↓reduceIte]
      cases hrec : lowestResNbr σ u vs with
      | none =>
        rw [hrec] at ih
        refine ⟨hv, fun w hw hpos => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact le_rfl
        · have := ih w hw'
          omega
      | some w =>
        rw [hrec] at ih
        by_cases hle : σ.height v ≤ σ.height w
        · simp only [hle, ↓reduceIte]
          refine ⟨hv, fun x hx hpos => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact hle.trans (ih.2 x hx' hpos)
        · simp only [hle, ↓reduceIte]
          refine ⟨ih.1, fun x hx hpos => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact ih.2 x hx' hpos
    · simp only [hv, ↓reduceIte]
      cases hrec : lowestResNbr σ u vs with
      | none =>
        rw [hrec] at ih
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · omega
        · exact ih w hw'
      | some w =>
        rw [hrec] at ih
        refine ⟨ih.1, fun x hx hpos => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact ih.2 x hx' hpos

/-- Single-step lowest-neighbour push–relabel decision matching **Algorithm 2 (`pr_kernel`,
`main.tex:241-261`)**: selects the first GPU-active vertex `u ∈ vs`, finds its lowest residual
neighbour `v̂`, pushes `(u, v̂)` if `h(u) > h(v̂)`, and relabels `u` otherwise. -/
@[expose] def selectGPUOp (vs : List V) (σ : GPUState N) : Option (GPUOp V) :=
  match vs.find? fun u => decide (σ.flow.IsGPUActive σ.height u) with
  | none => none
  | some u =>
    match lowestResNbr σ u vs with
    | some v => if σ.height v < σ.height u then some (.push u v) else some (.relabel u)
    | none => some (.relabel u)

/-- When `selectGPUOp vs σ = none`, no vertex in `vs` is GPU-active. -/
theorem not_isGPUActive_of_selectGPUOp_eq_none {vs : List V} {σ : GPUState N}
    (h : selectGPUOp vs σ = none) {u : V} (hu : u ∈ vs) : ¬ σ.flow.IsGPUActive σ.height u := by
  unfold selectGPUOp at h
  split at h
  · exact fun hact => List.find?_eq_none.mp ‹_› u hu (decide_eq_true hact)
  · split at h
    · split at h <;> cases h
    · cases h

/-- Under `σ.Inv`, `selectGPUOp vs σ = some o` always selects an admissible push or relabel (never
`globalRelabel`). -/
theorem admissible_of_selectGPUOp_eq_some {vs : List V} (hvs : ∀ v, v ∈ vs) {σ : GPUState N}
    (hσ : σ.Inv) {o : GPUOp V} (h : selectGPUOp vs σ = some o) :
    σ.Admissible o ∧ ¬ o.IsGlobalRelabel := by
  unfold selectGPUOp at h
  split at h
  · cases h
  · rename_i u hu
    have hact : σ.flow.IsGPUActive σ.height u :=
      of_decide_eq_true
        (List.find?_some (p := fun u => decide (σ.flow.IsGPUActive σ.height u)) hu)
    have hspec := lowestResNbr_spec σ u vs
    split at h
    · rename_i v hlow
      rw [hlow] at hspec
      split at h
      · rename_i hlt
        cases h
        have hle := hσ.valid.le_add_one u v hspec.1
        exact ⟨⟨hact, hspec.1, by omega⟩, id⟩
      · rename_i hge
        cases h
        exact ⟨⟨hact, fun w hw => (not_lt.mp hge).trans (hspec.2 w (hvs w) hw)⟩, id⟩
    · rename_i hlow
      rw [hlow] at hspec
      cases h
      exact ⟨⟨hact, fun w hw => absurd (hspec w (hvs w)) (Nat.ne_of_gt hw)⟩, id⟩

/-- **Algorithm 2 (`pr_kernel`, `main.tex:234-268`)**: executes up to `cycles` push/relabel steps
using `selectGPUOp`. -/
@[expose] def prKernelLoop (vs : List V) : ℕ → GPUState N → List (GPUOp V) × GPUState N
  | 0, σ => ([], σ)
  | cycles + 1, σ =>
    match selectGPUOp vs σ with
    | none => ([], σ)
    | some o =>
      let r := prKernelLoop vs cycles (σ.apply o)
      (o :: r.1, r.2)

/-- Loop specification of `prKernelLoop`. -/
theorem prKernelLoop_spec {vs : List V} (hvs : ∀ v, v ∈ vs) :
    ∀ (cycles : ℕ) (σ : GPUState N), σ.Inv →
      (prKernelLoop vs cycles σ).2 = σ.run (prKernelLoop vs cycles σ).1 ∧
      σ.IsRun (prKernelLoop vs cycles σ).1 ∧
      (∀ o ∈ (prKernelLoop vs cycles σ).1, ¬ o.IsGlobalRelabel) ∧
      ((prKernelLoop vs cycles σ).1 = [] → cycles = 0 ∨ ∀ v, ¬ σ.flow.IsGPUActive σ.height v)
  | 0, σ, _ => ⟨rfl, trivial, fun _ h => absurd h List.not_mem_nil, fun _ => .inl rfl⟩
  | cycles + 1, σ, hσ => by
    cases ho : selectGPUOp vs σ with
    | none =>
      simp only [prKernelLoop, ho]
      exact ⟨rfl, trivial, fun _ h => absurd h List.not_mem_nil,
        fun _ => .inr fun v => not_isGPUActive_of_selectGPUOp_eq_none ho (hvs v)⟩
    | some o =>
      obtain ⟨hadm, hng⟩ := admissible_of_selectGPUOp_eq_some hvs hσ ho
      obtain ⟨hrun, his, hmem, _⟩ := prKernelLoop_spec hvs cycles (σ.apply o) (hσ.apply hadm)
      simp only [prKernelLoop, ho, GPUState.run_cons]
      refine ⟨hrun, ⟨hadm, his⟩, fun x hx => ?_, fun hnil => by cases hnil⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hng
      · exact hmem x hx'

omit [Fintype V] [DecidableEq V] in
private theorem noAdjacentGlobalRelabels_cons_global_append {os₁ os₂ : List (GPUOp V)}
    (hne : os₁ ≠ []) (h1 : ∀ o ∈ os₁, ¬ o.IsGlobalRelabel)
    (h2 : GPUState.NoAdjacentGlobalRelabels os₂) :
    GPUState.NoAdjacentGlobalRelabels (.globalRelabel :: (os₁ ++ os₂)) := by
  have hrest_app : ∀ l : List (GPUOp V), (∀ o ∈ l, ¬ o.IsGlobalRelabel) →
      GPUState.NoAdjacentGlobalRelabels (l ++ os₂) := by
    intro l hl
    induction l with
    | nil => exact h2
    | cons x xs ih =>
      have hx := hl x List.mem_cons_self
      have hrec := ih fun o ho => hl o (List.mem_cons_of_mem _ ho)
      cases x with
      | globalRelabel => exact absurd trivial hx
      | push _ _ => exact hrec
      | relabel _ => exact hrec
  cases os₁ with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have ha := h1 a List.mem_cons_self
    have htail := hrest_app rest fun o ho => h1 o (List.mem_cons_of_mem _ ho)
    cases a with
    | globalRelabel => exact absurd trivial ha
    | push _ _ => exact htail
    | relabel _ => exact htail

/-- Outer `while A ≠ ∅` loop shared by **Algorithm 1 (`static_mf`, `main.tex:224-228`)** and
**Algorithm 5 (`dynamic_mf`, `main.tex:418-423`)**: each round executes Backward BFS
(`.globalRelabel`) followed by up to `kernelCycles` push–relabel steps (`prKernelLoop`). -/
@[expose] def gpuMainLoop (vs : List V) (kernelCycles : ℕ) :
    ℕ → GPUState N → List (GPUOp V) × GPUState N
  | 0, σ => ([], σ)
  | fuel + 1, σ =>
    match selectGPUOp vs σ with
    | none => ([], σ)
    | some _ =>
      let σ₁ := σ.apply .globalRelabel
      let r₁ := prKernelLoop vs kernelCycles σ₁
      match r₁.1 with
      | [] => ([.globalRelabel], σ₁)
      | _ :: _ =>
        let r₂ := gpuMainLoop vs kernelCycles fuel r₁.2
        (.globalRelabel :: (r₁.1 ++ r₂.1), r₂.2)

/-- Inductive loop specification for `gpuMainLoop`: produces an admissible productive run and,
whenever `fuel > maxGPUOps N` and `1 ≤ kernelCycles`, terminates with zero GPU-active vertices. -/
theorem gpuMainLoop_spec {vs : List V} (hvs : ∀ v, v ∈ vs) {kernelCycles : ℕ}
    (hkc : 1 ≤ kernelCycles) :
    ∀ (fuel : ℕ) (σ : GPUState N), σ.Inv →
      (gpuMainLoop vs kernelCycles fuel σ).2 = σ.run (gpuMainLoop vs kernelCycles fuel σ).1 ∧
      σ.IsRun (gpuMainLoop vs kernelCycles fuel σ).1 ∧
      GPUState.NoAdjacentGlobalRelabels (gpuMainLoop vs kernelCycles fuel σ).1 ∧
      ((gpuMainLoop vs kernelCycles fuel σ).1.length < 2 * fuel →
        ∀ v, ¬ (gpuMainLoop vs kernelCycles fuel σ).2.flow.IsGPUActive
          (gpuMainLoop vs kernelCycles fuel σ).2.height v)
  | 0, σ, _ => ⟨rfl, trivial, trivial, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | fuel + 1, σ, hσ => by
    cases ho : selectGPUOp vs σ with
    | none =>
      simp only [gpuMainLoop, ho]
      exact ⟨rfl, trivial, trivial,
        fun _ v => not_isGPUActive_of_selectGPUOp_eq_none ho (hvs v)⟩
    | some _ =>
      have hσ₁ : (σ.apply .globalRelabel).Inv := hσ.apply trivial
      obtain ⟨hrun₁, his₁, hng₁, hnil₁⟩ := prKernelLoop_spec hvs kernelCycles _ hσ₁
      simp only [gpuMainLoop, ho]
      cases hr₁ : (prKernelLoop vs kernelCycles (σ.apply .globalRelabel)).1 with
      | nil =>
        have hno_act : ∀ v, ¬ (σ.apply .globalRelabel).flow.IsGPUActive
            (σ.apply .globalRelabel).height v := by
          rcases hnil₁ hr₁ with h0 | hact
          · omega
          · exact hact
        exact ⟨rfl, ⟨trivial, trivial⟩, trivial, fun _ => hno_act⟩
      | cons a rest =>
        have hσ₂ : (prKernelLoop vs kernelCycles (σ.apply .globalRelabel)).2.Inv := by
          rw [hrun₁]
          exact hσ₁.run his₁
        obtain ⟨hrun₂, his₂, hno₂, hterm₂⟩ := gpuMainLoop_spec hvs hkc fuel _ hσ₂
        dsimp only
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [GPUState.run_cons, GPUState.run_append, ← hr₁, ← hrun₁, hrun₂]
        · refine ⟨trivial, ?_⟩
          rw [← hr₁]
          exact GPUState.isRun_append his₁ (hrun₁ ▸ his₂)
        · rw [← hr₁]
          exact noAdjacentGlobalRelabels_cons_global_append (hr₁ ▸ List.cons_ne_nil a rest)
            hng₁ hno₂
        · intro hlen
          apply hterm₂
          simp only [List.length_cons, List.length_append] at hlen
          omega

/-- Output of the GPU Static and Dynamic Maxflow algorithms: trace of operations, final state,
computed max-flow value, and certifying minimum `s`–`t` cut. -/
structure GPUMaxflowOutput (N : Network V) where
  /-- Executed sequence of pushes, relabels, and global relabels. -/
  ops : List (GPUOp V)
  /-- Final GPU state at termination. -/
  finalState : GPUState N
  /-- Computed maximum flow value (`e(t)` for static; `∑_{h(v)=0} e(v)` for dynamic). -/
  maxFlowValue : ℤ
  /-- Certifying minimum `s`–`t` cut (`Preflow.gapCut finalState.height`). -/
  minCut : Finset V

/-- **Algorithm 1 (`GPU-Static-Maxflow`, `main.tex:207-231`)**: initializes the source-saturated
preflow and backward-BFS heights, runs `gpuMainLoop` within the provable `O(|V|²|E|)` bound, and
returns `maxflow := e(t)` together with the certifying cut. -/
@[expose] def gpuStaticMaxflow (N : Network V) (vs : List V) (kernelCycles : ℕ) :
    GPUMaxflowOutput N :=
  let init := staticInit N
  let r := gpuMainLoop vs kernelCycles (GPUState.maxGPUOps N + 1) init
  ⟨r.1, r.2, r.2.flow.excess N.t, Preflow.gapCut r.2.height⟩

/-- **Complete Correctness & `O(|V|²|E|)` Termination of Algorithm 1 (`main.tex:362, 370`)**: for
any network `N` with `N.s ≠ N.t`, full vertex list `vs`, and `1 ≤ kernelCycles`,
`gpuStaticMaxflow N vs kernelCycles` executes an admissible run performing at most
`3 * |V|² * |E|` pushes/relabels and `1 + 3 * |V|² * |E|` global relabels, and returns `e(t)`
equal to the exact maximum flow value of `N` along with a minimum `s`–`t` cut of equal capacity. -/
theorem gpuStaticMaxflow_correct {vs : List V} (hvs : ∀ v, v ∈ vs) {kernelCycles : ℕ}
    (hkc : 1 ≤ kernelCycles) (hst : N.s ≠ N.t) :
    let out := gpuStaticMaxflow N vs kernelCycles
    (staticInit N).IsRun out.ops ∧
      (staticInit N).numPushRelabels out.ops ≤ 3 * Fintype.card V ^ 2 * N.posArcs.card ∧
      (staticInit N).numGlobalRelabels out.ops ≤ 1 + 3 * Fintype.card V ^ 2 * N.posArcs.card ∧
      ∃ f_star : N.Flow,
        f_star.IsMaxFlow ∧
        f_star.value = out.maxFlowValue ∧
        N.IsMinCut out.minCut ∧
        (N.cutCapacity out.minCut : ℤ) = out.maxFlowValue := by
  dsimp only [gpuStaticMaxflow]
  obtain ⟨hinv, hpre⟩ := inv_staticInit N hst
  obtain ⟨hrun, his, hno_adj, hterm⟩ :=
    gpuMainLoop_spec hvs hkc (GPUState.maxGPUOps N + 1) (staticInit N) hinv
  have hlen := GPUState.length_le_maxGPUOps hinv his hno_adj
  have hno_act := hterm (by omega)
  have hinv_fin : (gpuMainLoop vs kernelCycles (GPUState.maxGPUOps N + 1) (staticInit N)).2.Inv :=
    hrun ▸ hinv.run his
  have hpre_fin :
      (gpuMainLoop vs kernelCycles (GPUState.maxGPUOps N + 1) (staticInit N)).2.flow.IsPreflow :=
    hrun ▸ GPUState.isPreflow_run hpre his
  have hpr := GPUState.numPushRelabels_le hinv his
  have hgr := (GPUState.numGlobalRelabels_le_succ_numPushRelabels _ _ hno_adj).trans
    (Nat.add_le_add_left hpr 1)
  exact ⟨his, hpr, hgr, static_termination_isMaxFlow hpre_fin hinv_fin.valid hno_act⟩

/-- **Algorithm 5 (`Dynamic Maxflow`, `main.tex:396-431`)**: applies batch capacity updates `cap'`
to a prior pseudoflow `f_prev` on `N` (clamping negative residuals and saturating source arcs),
runs `gpuMainLoop` on `N' = ⟨cap', N.s, N.t⟩` within the provable `O(|V|²|E'|)` bound, and returns
`maxflow := ∑_{h(v) = 0} e(v)` together with the certifying minimum cut. -/
@[expose] def gpuDynamicMaxflow (N : Network V) (cap' : V → V → ℕ) (f_prev : Pseudoflow N)
    (vs : List V) (kernelCycles : ℕ) : GPUMaxflowOutput ⟨cap', N.s, N.t⟩ :=
  let N' : Network V := ⟨cap', N.s, N.t⟩
  let init := dynamicInit N cap' f_prev
  let r := gpuMainLoop vs kernelCycles (GPUState.maxGPUOps N' + 1) init
  ⟨r.1, r.2, dynamicMaxflowOutput r.2.flow r.2.height, Preflow.gapCut r.2.height⟩

/-- **Complete Correctness & `O(|V|²|E'|)` Termination of Algorithm 5 (`main.tex:477, 492`)**: for
any prior pseudoflow `f_prev` on `N` with `N.s ≠ N.t`, arbitrary batch of updated capacities
`cap'` (incremental, decremental, or mixed), full vertex list `vs`, and `1 ≤ kernelCycles`,
`gpuDynamicMaxflow N cap' f_prev vs kernelCycles` executes an admissible run on `N' = ⟨cap', s, t⟩`
performing at most `3 * |V|² * |E'|` pushes/relabels and `1 + 3 * |V|² * |E'|` global relabels, and
returns `maxflow = ∑_{h(v) = 0} e(v)` equal to the exact maximum flow value of `N'` along with a
minimum `s`–`t` cut of equal capacity. -/
theorem gpuDynamicMaxflow_correct (N : Network V) (cap' : V → V → ℕ) (f_prev : Pseudoflow N)
    {vs : List V} (hvs : ∀ v, v ∈ vs) {kernelCycles : ℕ} (hkc : 1 ≤ kernelCycles)
    (hst : N.s ≠ N.t) :
    let N' : Network V := ⟨cap', N.s, N.t⟩
    let out := gpuDynamicMaxflow N cap' f_prev vs kernelCycles
    (dynamicInit N cap' f_prev).IsRun out.ops ∧
      (dynamicInit N cap' f_prev).numPushRelabels out.ops ≤
        3 * Fintype.card V ^ 2 * N'.posArcs.card ∧
      (dynamicInit N cap' f_prev).numGlobalRelabels out.ops ≤
        1 + 3 * Fintype.card V ^ 2 * N'.posArcs.card ∧
      ∃ f_star : N'.Flow,
        f_star.IsMaxFlow ∧
        f_star.value = out.maxFlowValue ∧
        N'.IsMinCut out.minCut ∧
        (N'.cutCapacity out.minCut : ℤ) = out.maxFlowValue := by
  dsimp only [gpuDynamicMaxflow]
  have hinv : (dynamicInit N cap' f_prev).Inv := inv_dynamicInit N cap' f_prev hst
  obtain ⟨hrun, his, hno_adj, hterm⟩ :=
    gpuMainLoop_spec hvs hkc (GPUState.maxGPUOps ⟨cap', N.s, N.t⟩ + 1)
      (dynamicInit N cap' f_prev) hinv
  have hlen := GPUState.length_le_maxGPUOps hinv his hno_adj
  have hno_act := hterm (by omega)
  have hinv_fin :
      (gpuMainLoop vs kernelCycles (GPUState.maxGPUOps ⟨cap', N.s, N.t⟩ + 1)
        (dynamicInit N cap' f_prev)).2.Inv :=
    hrun ▸ hinv.run his
  have hpr := GPUState.numPushRelabels_le hinv his
  have hgr := (GPUState.numGlobalRelabels_le_succ_numPushRelabels _ _ hno_adj).trans
    (Nat.add_le_add_left hpr 1)
  exact ⟨his, hpr, hgr, dynamic_termination_isMaxFlow hinv_fin.valid hno_act⟩

/-! ### Section 5.2 Optimizations O1 (Active Worklist) & O2 (Cut-Saturated Disjointness) -/

/-- **Optimization O1 (`main.tex:507-518`)**: Filtering the vertex list `vs` to the active worklist
`W = vs.filter (IsGPUActive)` leaves the first active vertex selected by `selectGPUOp` unchanged. -/
theorem activeWorklist_find_eq (vs : List V) (σ : GPUState N) :
    (vs.filter fun u => decide (σ.flow.IsGPUActive σ.height u)).head? =
      vs.find? fun u => decide (σ.flow.IsGPUActive σ.height u) := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.find?_cons]
    cases decide (σ.flow.IsGPUActive σ.height x) <;> simp [ih]

omit [Fintype V] [DecidableEq V] in
/-- **Optimization O2 (`main.tex:529-532`)**: Saturating all forward arcs across a cut `(S, T)`
(`∀ u ∈ S, ∀ v ∉ S, c_f(u, v) = 0`) eliminates every residual path from `S` to `T`, ensuring the
two parallel push and pull BFS streams operate on disjoint vertex partitions. -/
theorem saturatedCut_no_cross_reach {f : Pseudoflow N} {S : Finset V}
    (hsat : ∀ u ∈ S, ∀ v ∉ S, f.resCap u v = 0) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    ¬ f.ResReachable u v :=
  fun hreach => hv (mem_of_resReachable_in_cut hsat hu hreach)

end ExecutableAlgorithms

end Papers.arxiv_2511_01235
