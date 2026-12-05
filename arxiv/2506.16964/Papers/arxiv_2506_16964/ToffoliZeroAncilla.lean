module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.CleanInc
public import Papers.arxiv_2506_16964.Toffoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Ancilla `O(log² n)`-Depth, `O(n)`-Size Multi-Controlled Toffoli (Lemma 3, Part 2)

This module completes the proof of **Lemma 3** (`lemma:toffoli`, `main.tex:253-255`) for the
zero-ancilla regime:

1. `ctrlIncCircuit` (`|L| ≥ 2|U| + 1`, `|U| ≥ 1`, 1 dirty ancilla `s`): controlled modular
   incrementer on `U` controlled by `L`, in `O(|L|)` size and `O(log |L|)` depth using
   `cleanIncCircuit`, `fanoutCircuit`, and `mcNegIXOn` / `mcPosIXOn`.
2. `dirtyIncCircuit` (1 dirty ancilla `s`): recursive `O(n)`-size, `O(log² n)`-depth incrementer
   splitting `Y = L ++ U` with `|U| = ⌊|Y|/4⌋`.
3. `toffoliZeroAncillaOn` and `toffoli_zeroAncilla_exists`: zero-ancilla `C^n X` in
   `≤ 360000 * n + 10000` elementary gates and depth `≤ 200000 * (⌈log₂(n + 1)⌉ + 1)²`,
   cancelling the `-i` phase of `mcNegIXOn` via phase kickback on `dirtyIncCircuit`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

/-! ### Helper lemmas for `List.Nodup` and double increment -/

private theorem list_all_eq_of_mem_z {N : ℕ} (L : List (Fin N)) {f g : Fin N → Bool}
    (h : ∀ w ∈ L, f w = g w) : L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih fun w hw => h w (by simp [hw])]

private theorem incFn_cons_twice {N : ℕ} {s : Fin N} {U : List (Fin N)}
    (hnd : (s :: U).Nodup) (x : Fin N → Bool) :
    incFn (s :: U) (incFn (s :: U) x) = incFn U x := by
  have hs_not : s ∉ U := (List.nodup_cons.mp hnd).1
  rw [incFn_cons hnd, incFn_cons hnd]
  cases hxs : x s
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
    have hU : incFn U (Function.update x s true) = Function.update (incFn U x) s true := by
      funext w
      by_cases hws : w = s
      · subst hws; simp [incFn_other U _ hs_not]
      · simp only [Function.update_of_ne hws]
        by_cases hwU : w ∈ U
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwU
          have hU_nd : U.Nodup := (List.nodup_cons.mp hnd).2
          rw [incFn_getElem hU_nd _ ⟨j, hj⟩, incFn_getElem hU_nd _ ⟨j, hj⟩,
            Function.update_of_ne hws]
          congr 1
          refine list_all_eq_of_mem_z (U.take j) fun z hz => ?_
          exact Function.update_of_ne
            (fun heq => by rw [heq] at hz; exact hs_not (List.mem_of_mem_take hz)) _ _
        · rw [incFn_other U _ hwU, incFn_other U _ hwU, Function.update_of_ne hws]
    rw [hU]
    funext w
    by_cases hws : w = s
    · subst hws; simp [incFn_other U x hs_not, hxs]
    · simp [Function.update_of_ne hws]
  · simp only [↓reduceIte, Function.update_self, Bool.false_eq_true]
    funext w
    by_cases hws : w = s
    · subst hws; simp [incFn_other U x hs_not, hxs]
    · simp [Function.update_of_ne hws]

private theorem nodup_L_of_sLU {α : Type*} {s : α} {L U : List α}
    (hnd : (s :: (L ++ U)).Nodup) : L.Nodup :=
  (List.nodup_append.mp (List.nodup_cons.mp hnd).2).1

private theorem nodup_sU_of_sLU {α : Type*} {s : α} {L U : List α}
    (hnd : (s :: (L ++ U)).Nodup) : (s :: U).Nodup := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_append.mp h1.2
  exact List.nodup_cons.mpr ⟨fun hm => h1.1 (List.mem_append_right _ hm), h2.2.1⟩

private theorem nodup_sL_of_sLU {α : Type*} {s : α} {L U : List α}
    (hnd : (s :: (L ++ U)).Nodup) : (s :: L).Nodup := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_append.mp h1.2
  exact List.nodup_cons.mpr ⟨fun hm => h1.1 (List.mem_append_left _ hm), h2.1⟩

private theorem nodup_YPS_of_sLU {α : Type*} {s : α} {L U : List α}
    (hnd : (s :: (L ++ U)).Nodup) :
    ((s :: U) ++ L.tail.take U.length ++ L.tail.drop U.length).Nodup := by
  rw [List.append_assoc, List.take_append_drop]
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_append.mp h1.2
  have hZ_sub : L.tail.Sublist L := List.tail_sublist L
  have hZ_nd : L.tail.Nodup := h2.1.sublist hZ_sub
  rw [List.cons_append, List.nodup_cons]
  refine ⟨?_, List.nodup_append.mpr ⟨h2.2.1, hZ_nd, ?_⟩⟩
  · intro hm
    rcases List.mem_append.mp hm with hU | hZ
    · exact h1.1 (List.mem_append_right _ hU)
    · exact h1.1 (List.mem_append_left _ (hZ_sub.subset hZ))
  · intro a ha b hb
    exact (h2.2.2 b (hZ_sub.subset hb) a ha).symm

private theorem nodup_l0_tail {α : Type*} {L : List α} (hnd : L.Nodup) (hL : 1 ≤ L.length) :
    (L[0]'(by omega) :: L.tail).Nodup := by
  cases L with
  | nil => simp at hL
  | cons a t => exact hnd

private theorem eq_cons_tail {α : Type*} {L : List α} (hL : 1 ≤ L.length) :
    L[0]'(by omega) :: L.tail = L := by
  cases L with
  | nil => simp at hL
  | cons a t => rfl

/-! ### Step 1: Controlled modular incrementer `ctrlIncCircuit` -/

/-- Controlled modular incrementer on `U` controlled by `L` (`|L| ≥ 2 |U| + 1`, `|U| ≥ 1`),
using one dirty ancilla `s` (restored to its initial state). Uses `O(|L|)` elementary gates
and `O(log |L|)` depth. -/
noncomputable def ctrlIncCircuit {N : ℕ}
    (L U : List (Fin N)) (s : Fin N) (hnd : (s :: (L ++ U)).Nodup)
    (hU : 1 ≤ U.length) (hL : 2 * U.length + 1 ≤ L.length) : Circuit N :=
  let l0 := L[0]'(by omega)
  let Z := L.tail
  let P := Z.take U.length
  let S := Z.drop U.length
  let Y := s :: U
  let Q := fanoutCircuit l0 Z (nodup_l0_tail (nodup_L_of_sLU hnd) (by omega))
  let W0 := cleanIncCircuit Y P S (nodup_YPS_of_sLU hnd) (by simp [Y])
    (by simp [P, Z, Y]; omega) (by simp [S, Z, Y]; omega)
  let Wfull := Q ++ W0 ++ dagger Q
  let XY := xAllCircuit Y
  let FsU := fanoutCircuit s U (nodup_sU_of_sLU hnd)
  let Mneg := mcNegIXOn L s (nodup_sL_of_sLU hnd)
  let Mpos := mcPosIXOn L s (nodup_sL_of_sLU hnd)
  let K := XY ++ FsU ++ Mneg ++ FsU
  let Kinv := FsU ++ Mpos ++ FsU ++ XY
  Wfull ++ K ++ Wfull ++ Kinv

theorem ctrlIncCircuit_props {N : ℕ}
    (L U : List (Fin N)) (s : Fin N) (hnd : (s :: (L ++ U)).Nodup)
    (hU : 1 ≤ U.length) (hL : 2 * U.length + 1 ≤ L.length) :
    IsElementary (ctrlIncCircuit L U s hnd hU hL) ∧
    (∀ w, CircuitTouches (ctrlIncCircuit L U s hnd hU hL) w → w ∈ s :: (L ++ U)) ∧
    circuitSize (ctrlIncCircuit L U s hnd hU hL) ≤ 22000 * L.length + 20000 ∧
    circuitDepth (ctrlIncCircuit L U s hnd hU hL) ≤
      23000 * Nat.clog 2 (L.length + 1) + 23000 ∧
    ActsClassically (ctrlIncCircuit L U s hnd hU hL)
      (fun x => if L.all x then incFn U x else x) := by
  have h1_nd := List.nodup_cons.mp hnd
  have h2_nd := List.nodup_append.mp h1_nd.2
  have hL_nd : L.Nodup := h2_nd.1
  have hU_nd : U.Nodup := h2_nd.2.1
  have hLU_disj : ∀ a ∈ L, ∀ b ∈ U, a ≠ b := h2_nd.2.2
  have hs_notL : s ∉ L := fun hm => h1_nd.1 (List.mem_append_left _ hm)
  have hs_notU : s ∉ U := fun hm => h1_nd.1 (List.mem_append_right _ hm)
  set l0 := L[0]'(by omega)
  set Z := L.tail
  set P := Z.take U.length
  set S := Z.drop U.length
  set Y := s :: U
  have hL_eq : l0 :: Z = L := eq_cons_tail (by omega)
  have hPS_eq : P ++ S = Z := List.take_append_drop U.length Z
  have hZ_len : Z.length = L.length - 1 := List.length_tail
  have hY_len : Y.length = U.length + 1 := List.length_cons
  have hZ_sub : ∀ w ∈ Z, w ∈ L := fun w hw => hL_eq ▸ List.mem_cons_of_mem l0 hw
  have hLY_disj : ∀ a ∈ L, ∀ b ∈ Y, a ≠ b := fun a ha b hb heq => by
    subst heq
    rcases List.mem_cons.mp hb with rfl | hbU
    · exact hs_notL ha
    · exact hLU_disj a ha a hbU rfl
  set Q := fanoutCircuit l0 Z (nodup_l0_tail (nodup_L_of_sLU hnd) (by omega))
  set W0 := cleanIncCircuit Y P S (nodup_YPS_of_sLU hnd) (by simp [Y])
    (by simp [P, Z, Y]; omega) (by simp [S, Z, Y]; omega)
  set Wfull := Q ++ W0 ++ dagger Q
  set XY := xAllCircuit Y
  set FsU := fanoutCircuit s U (nodup_sU_of_sLU hnd)
  set Mneg := mcNegIXOn L s (nodup_sL_of_sLU hnd)
  set Mpos := mcPosIXOn L s (nodup_sL_of_sLU hnd)
  set K := XY ++ FsU ++ Mneg ++ FsU
  set Kinv := FsU ++ Mpos ++ FsU ++ XY
  have hdef : ctrlIncCircuit L U s hnd hU hL = Wfull ++ K ++ Wfull ++ Kinv := rfl
  rw [hdef]
  have hW0 := cleanIncCircuit_props Y P S (nodup_YPS_of_sLU hnd) (by simp [Y])
    (by simp [P, Z, Y]; omega) (by simp [S, Z, Y]; omega)
  have hXY := xAllCircuit_props Y (nodup_sU_of_sLU hnd)
  have hMn := mcNegIXOn_props L s (nodup_sL_of_sLU hnd)
  have hMp := mcPosIXOn_props L s (nodup_sL_of_sLU hnd)
  have hQ_el : IsElementary Q := isElementary_fanoutCircuit _ _ _
  have hFsU_el : IsElementary FsU := isElementary_fanoutCircuit _ _ _
  have hWfull_el : IsElementary Wfull :=
    isElementary_append.mpr ⟨isElementary_append.mpr ⟨hQ_el, hW0.1⟩, isElementary_dagger hQ_el⟩
  have hK_el : IsElementary K :=
    isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr ⟨hXY.1, hFsU_el⟩,
      hMn.1⟩, hFsU_el⟩
  have hKinv_el : IsElementary Kinv :=
    isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr ⟨hFsU_el, hMp.1⟩,
      hFsU_el⟩, hXY.1⟩
  have hWfull_t : ∀ w, CircuitTouches Wfull w → w ∈ s :: (L ++ U) := by
    intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h12 | h3
    · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
      · have hm := circuitTouches_fanoutCircuit _ _ _ w h1
        rw [hL_eq] at hm
        exact List.mem_cons_of_mem s (List.mem_append_left _ hm)
      · have hm := hW0.2.1 w h2
        rw [List.append_assoc, hPS_eq] at hm
        rcases List.mem_append.mp hm with hYw | hZw
        · rcases List.mem_cons.mp hYw with rfl | hUw
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem s (List.mem_append_right _ hUw)
        · exact List.mem_cons_of_mem s (List.mem_append_left _ (hZ_sub w hZw))
    · rw [circuitTouches_dagger] at h3
      have hm := circuitTouches_fanoutCircuit _ _ _ w h3
      rw [hL_eq] at hm
      exact List.mem_cons_of_mem s (List.mem_append_left _ hm)
  have hXY_t : ∀ w, CircuitTouches XY w → w ∈ s :: (L ++ U) := fun w hw => by
    rcases List.mem_cons.mp ((hXY.2.1 w).mp hw) with rfl | hUw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (List.mem_append_right _ hUw)
  have hFsU_t : ∀ w, CircuitTouches FsU w → w ∈ s :: (L ++ U) := fun w hw => by
    rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w hw) with rfl | hUw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (List.mem_append_right _ hUw)
  have hMn_t : ∀ w, CircuitTouches Mneg w → w ∈ s :: (L ++ U) := fun w hw => by
    rcases List.mem_cons.mp (hMn.2.1 w hw) with rfl | hLw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (List.mem_append_left _ hLw)
  have hMp_t : ∀ w, CircuitTouches Mpos w → w ∈ s :: (L ++ U) := fun w hw => by
    rcases List.mem_cons.mp (hMp.2.1 w hw) with rfl | hLw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (List.mem_append_left _ hLw)
  have hK_t : ∀ w, CircuitTouches K w → w ∈ s :: (L ++ U) := fun w hw => by
    rcases (circuitTouches_append _ _ w).mp hw with h13 | h4
    · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
      · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
        · exact hXY_t w h1
        · exact hFsU_t w h2
      · exact hMn_t w h3
    · exact hFsU_t w h4
  have hKinv_t : ∀ w, CircuitTouches Kinv w → w ∈ s :: (L ++ U) := fun w hw => by
    rcases (circuitTouches_append _ _ w).mp hw with h13 | h4
    · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
      · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
        · exact hFsU_t w h1
        · exact hMp_t w h2
      · exact hFsU_t w h3
    · exact hXY_t w h4
  have hclog_Z : Nat.clog 2 Z.length ≤ Nat.clog 2 (L.length + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hclog_Y : Nat.clog 2 Y.length ≤ Nat.clog 2 (L.length + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hclog_U : Nat.clog 2 U.length ≤ Nat.clog 2 (L.length + 1) :=
    Nat.clog_mono_right 2 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
      ⟨hWfull_el, hK_el⟩, hWfull_el⟩, hKinv_el⟩
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h13 | h4
    · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
      · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
        · exact hWfull_t w h1
        · exact hK_t w h2
      · exact hWfull_t w h3
    · exact hKinv_t w h4
  · simp only [Wfull, K, Kinv, circuitSize_append, circuitSize_dagger]
    have hQsz : circuitSize Q ≤ 2 * Z.length :=
      circuitSize_fanoutCircuit_le l0 Z (nodup_l0_tail (nodup_L_of_sLU hnd) (by omega))
    have hW0sz : circuitSize W0 ≤ 723 * Y.length := hW0.2.2.1
    have hXYsz : circuitSize XY = Y.length := hXY.2.2.1
    have hFsUsz : circuitSize FsU ≤ 2 * U.length :=
      circuitSize_fanoutCircuit_le s U (nodup_sU_of_sLU hnd)
    have hMnsz : circuitSize Mneg ≤ 10000 * L.length + 9732 := hMn.2.2.1
    have hMpsz : circuitSize Mpos ≤ 10000 * L.length + 9732 := hMp.2.2.1
    omega
  · have hQdp : circuitDepth Q ≤ 2 * Nat.clog 2 (L.length + 1) + 1 :=
      le_trans (circuitDepth_fanoutCircuit_le _ _ _) (by omega)
    have hW0dp : circuitDepth W0 ≤ 540 * (Nat.clog 2 (L.length + 1) + 1) + 3 :=
      le_trans hW0.2.2.2.1 (by omega)
    have hWfulldp : circuitDepth Wfull ≤ 544 * Nat.clog 2 (L.length + 1) + 545 := by
      have d1 : circuitDepth Wfull ≤ circuitDepth (Q ++ W0) + circuitDepth (dagger Q) :=
        circuitDepth_append_le (Q ++ W0) (dagger Q)
      have d2 := circuitDepth_append_le Q W0
      rw [circuitDepth_dagger] at d1
      omega
    have hFsUdp : circuitDepth FsU ≤ 2 * Nat.clog 2 (L.length + 1) + 1 :=
      le_trans (circuitDepth_fanoutCircuit_le _ _ _) (by omega)
    have hXYdp : circuitDepth XY ≤ 1 := hXY.2.2.2.1
    have hMndp : circuitDepth Mneg ≤ 10800 * Nat.clog 2 (L.length + 1) + 10468 := hMn.2.2.2
    have hMpdp : circuitDepth Mpos ≤ 10800 * Nat.clog 2 (L.length + 1) + 10468 := hMp.2.2.2
    have hKdp : circuitDepth K ≤ 10804 * Nat.clog 2 (L.length + 1) + 10471 := by
      have d1 : circuitDepth K ≤ circuitDepth (XY ++ FsU ++ Mneg) + circuitDepth FsU :=
        circuitDepth_append_le (XY ++ FsU ++ Mneg) FsU
      have d2 := circuitDepth_append_le (XY ++ FsU) Mneg
      have d3 := circuitDepth_append_le XY FsU
      omega
    have hKinvdp : circuitDepth Kinv ≤ 10804 * Nat.clog 2 (L.length + 1) + 10471 := by
      have d1 : circuitDepth Kinv ≤ circuitDepth (FsU ++ Mpos ++ FsU) + circuitDepth XY :=
        circuitDepth_append_le (FsU ++ Mpos ++ FsU) XY
      have d2 := circuitDepth_append_le (FsU ++ Mpos) FsU
      have d3 := circuitDepth_append_le FsU Mpos
      omega
    have d1 := circuitDepth_append_le (Wfull ++ K ++ Wfull) Kinv
    have d2 := circuitDepth_append_le (Wfull ++ K) Wfull
    have d3 := circuitDepth_append_le Wfull K
    omega
  · -- Classical action: `if L.all x then incFn U x else x`
    have hQ_disj_XY : DisjointWires Q XY := by
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      have hm1 := circuitTouches_fanoutCircuit _ _ _ w h1
      rw [hL_eq] at hm1
      exact hLY_disj w hm1 w ((hXY.2.1 w).mp h2) rfl
    have hQdag_disj_XY : DisjointWires (dagger Q) XY := by
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      rw [circuitTouches_dagger] at h1
      exact (disjointWires_iff.mp hQ_disj_XY) w ⟨h1, h2⟩
    have hWfull_sym : ∀ ψ : Qubits N,
        Circuit.eval XY (Circuit.eval Wfull (Circuit.eval XY ψ)) =
          Circuit.eval (dagger Wfull) ψ := fun ψ => by
      simp only [Wfull, dagger_append, dagger_dagger, Circuit.eval_append]
      rw [← eval_comm_of_disjointWires hQdag_disj_XY, eval_comm_of_disjointWires hQ_disj_XY,
        hW0.2.2.2.2.1]
    let fQ : (Fin N → Bool) → (Fin N → Bool) := fun x w => if w ∈ Z then x w ^^ x l0 else x w
    have hfQ_cl : ActsClassically Q fQ := actsClassically_fanoutCircuit _ _ _
    have hfQ_inv : Function.Involutive fQ := fun x => by
      funext w
      have hl0_notZ : l0 ∉ Z := by
        have := nodup_l0_tail hL_nd (by omega)
        exact (List.nodup_cons.mp this).1
      dsimp only [fQ]
      by_cases hwZ : w ∈ Z
      · simp [hwZ, hl0_notZ]
      · simp [hwZ]
    have hQdag_cl : ActsClassically (dagger Q) fQ :=
      actsClassically_dagger_of_involutive hfQ_cl hfQ_inv
    obtain ⟨fW0, hfW0_cl, hfW0_out, hfW0_clean⟩ := hW0.2.2.2.2.2
    let fW : (Fin N → Bool) → (Fin N → Bool) := fun x => fQ (fW0 (fQ x))
    have hfW_cl : ActsClassically Wfull fW :=
      actsClassically_append (actsClassically_append hfQ_cl hfW0_cl) hQdag_cl
    have hfW_on_true : ∀ x, L.all x = true → fW x = incFn Y x := by
      intro x hxL
      have hxl0 : x l0 = true := (List.all_eq_true.mp hxL) l0 (hL_eq ▸ List.mem_cons_self)
      have hxZ : ∀ w ∈ Z, x w = true := fun w hw =>
        (List.all_eq_true.mp hxL) w (hZ_sub w hw)
      have hPS0 : ∀ w ∈ P ++ S, fQ x w = false := fun w hw => by
        rw [hPS_eq] at hw
        simp [fQ, hw, hxZ w hw, hxl0]
      have hmid : fW0 (fQ x) = incFn Y (fQ x) := hfW0_clean (fQ x) hPS0
      dsimp only [fW]
      rw [hmid]
      funext w
      by_cases hwZ : w ∈ Z
      · have hwY : w ∉ Y := fun hm => hLY_disj w (hZ_sub w hwZ) w hm rfl
        have hl0Y : l0 ∉ Y := fun hm => hLY_disj l0 (hL_eq ▸ List.mem_cons_self) l0 hm rfl
        have hl0Z : l0 ∉ Z := (List.nodup_cons.mp (nodup_l0_tail hL_nd (by omega))).1
        dsimp only [fQ]
        simp only [hwZ, ↓reduceIte, incFn_other Y _ hwY, incFn_other Y _ hl0Y, hl0Z, hxl0,
          hxZ w hwZ, Bool.xor_self, Bool.false_xor]
      · dsimp only [fQ]
        simp only [hwZ, ↓reduceIte]
        by_cases hwY : w ∈ Y
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwY
          rw [incFn_getElem (nodup_sU_of_sLU hnd) _ ⟨j, hj⟩,
            incFn_getElem (nodup_sU_of_sLU hnd) _ ⟨j, hj⟩]
          have hYj_notZ : (s :: U)[j] ∉ Z := hwZ
          dsimp only [fQ]
          simp only [hYj_notZ, ↓reduceIte]
          congr 1
          refine list_all_eq_of_mem_z (Y.take j) fun z hz => ?_
          have hz_notZ : z ∉ Z := fun hm =>
            hLY_disj z (hZ_sub z hm) z (List.mem_of_mem_take hz) rfl
          simp [hz_notZ]
        · rw [incFn_other Y _ hwY, incFn_other Y _ hwY]
          simp [hwZ]
    have hfW_inj : Function.Injective fW := by
      intro x y hxy
      have h1 : Circuit.eval Wfull (ket x) = Circuit.eval Wfull (ket y) := by
        rw [actsClassically_apply hfW_cl x, actsClassically_apply hfW_cl y, hxy]
      have h2 := congrArg (Circuit.eval (dagger Wfull)) h1
      rw [eval_dagger_eval, eval_dagger_eval] at h2
      by_contra hne
      have := congrArg (fun v : Qubits N => v.ofLp x) h2
      simp [ket_apply, hne] at this
    have hfW_Lall : ∀ x, L.all (fW x) = L.all x := by
      have hpres_true : ∀ y, L.all y = true → L.all (fW y) = true := by
        intro y hy
        rw [hfW_on_true y hy, ← hy]
        refine list_all_eq_of_mem_z L fun w hw => ?_
        exact incFn_other Y y (fun hm => hLY_disj w hw w hm rfl)
      let g : {y : Fin N → Bool // L.all y = true} → {y : Fin N → Bool // L.all y = true} :=
        fun y => ⟨fW y.1, hpres_true y.1 y.2⟩
      have hg_inj : Function.Injective g := fun a b hab =>
        Subtype.ext (hfW_inj (congrArg Subtype.val hab))
      have hg_surj : Function.Surjective g := (Finite.injective_iff_bijective.mp hg_inj).2
      intro x
      cases hx : L.all x
      · cases hfx : L.all (fW x)
        · rfl
        · exfalso
          obtain ⟨⟨y, hy⟩, hgy⟩ := hg_surj ⟨fW x, hfx⟩
          have hxy : y = x := hfW_inj (congrArg Subtype.val hgy)
          subst hxy
          rw [hx] at hy
          exact Bool.false_ne_true hy
      · exact hpres_true x hx
    have hK_eval : ∀ y : Fin N → Bool,
        Circuit.eval K (ket y) =
          if L.all y then (-Complex.I) • ket y else Circuit.eval XY (ket y) := by
      intro y
      simp only [K, Circuit.eval_append]
      rw [actsClassically_apply hXY.2.2.2.2 y,
        actsClassically_apply (actsClassically_fanoutCircuit s U (nodup_sU_of_sLU hnd))]
      set y1 := notAllFn Y y
      set y2 : Fin N → Bool := fun w => if w ∈ U then y1 w ^^ y1 s else y1 w
      have hy2_L : L.all y2 = L.all y := by
        refine list_all_eq_of_mem_z L fun w hw => ?_
        have hwU : w ∉ U := fun hm => hLU_disj w hw w hm rfl
        have hwY : w ∉ Y := fun hm => hLY_disj w hw w hm rfl
        simp [y2, y1, hwU, notAllFn_not_mem hwY]
      rw [eval_mcNegIXOn, hy2_L]
      cases hLy : L.all y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [actsClassically_apply (actsClassically_fanoutCircuit s U (nodup_sU_of_sLU hnd))]
        congr 1; funext w
        by_cases hwU : w ∈ U
        · simp [y2, hwU, hs_notU]
        · simp [y2, hwU]
      · simp only [↓reduceIte, map_smul]
        rw [actsClassically_apply (actsClassically_fanoutCircuit s U (nodup_sU_of_sLU hnd))]
        congr 2; funext w
        have hsY : s ∈ Y := List.mem_cons_self
        have hy1s : y1 s = !y s := notAllFn_mem hsY y
        by_cases hwU : w ∈ U
        · have hws : w ≠ s := fun h => hs_notU (h ▸ hwU)
          have hwY : w ∈ Y := List.mem_cons_of_mem s hwU
          have hy1w : y1 w = !y w := notAllFn_mem hwY y
          simp only [hwU, ↓reduceIte, Function.update_of_ne hws, Function.update_self,
            y2, hs_notU, hy1w, hy1s]
          cases y w <;> cases y s <;> rfl
        · by_cases hws : w = s
          · subst hws; simp [hwU, y2, hy1s]
          · have hwY : w ∉ Y := fun hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact hws rfl
              · exact hwU h'
            simp [hwU, Function.update_of_ne hws, y2, y1, notAllFn_not_mem hwY]
    have hKinv_eval : ∀ y : Fin N → Bool,
        Circuit.eval Kinv (ket y) =
          if L.all y then Complex.I • ket y else Circuit.eval XY (ket y) := by
      intro y
      simp only [Kinv, Circuit.eval_append]
      rw [actsClassically_apply (actsClassically_fanoutCircuit s U (nodup_sU_of_sLU hnd))]
      set y1 : Fin N → Bool := fun w => if w ∈ U then y w ^^ y s else y w
      have hy1_L : L.all y1 = L.all y := by
        refine list_all_eq_of_mem_z L fun w hw => ?_
        have hwU : w ∉ U := fun hm => hLU_disj w hw w hm rfl
        simp [y1, hwU]
      rw [eval_mcPosIXOn, hy1_L]
      cases hLy : L.all y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [actsClassically_apply (actsClassically_fanoutCircuit s U (nodup_sU_of_sLU hnd))]
        have hback : (fun w => if w ∈ U then y1 w ^^ y1 s else y1 w) = y := by
          funext w
          by_cases hwU : w ∈ U
          · simp [y1, hwU, hs_notU]
          · simp [y1, hwU]
        rw [hback]
      · simp only [↓reduceIte, map_smul, map_smul]
        rw [actsClassically_apply (actsClassically_fanoutCircuit s U (nodup_sU_of_sLU hnd)),
          actsClassically_apply hXY.2.2.2.2]
        congr 2; funext w
        by_cases hwU : w ∈ U
        · have hws : w ≠ s := fun h => hs_notU (h ▸ hwU)
          have hwY : w ∈ Y := List.mem_cons_of_mem s hwU
          rw [notAllFn_mem hwY]
          simp only [hwU, ↓reduceIte, Function.update_of_ne hws, Function.update_self,
            y1, hs_notU]
          cases y w <;> cases y s <;> rfl
        · by_cases hws : w = s
          · have hsY : w ∈ Y := hws ▸ List.mem_cons_self
            rw [notAllFn_mem hsY, hws]
            simp [hs_notU, y1]
          · have hwY : w ∉ Y := fun hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact hws rfl
              · exact hwU h'
            rw [notAllFn_not_mem hwY]
            simp [hwU, Function.update_of_ne hws, y1]
    rw [actsClassically_iff]
    intro x
    simp only [Circuit.eval_append]
    cases hLx : L.all x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : Circuit.eval Wfull (ket x) = ket (fW x) := actsClassically_apply hfW_cl x
      have hL1 : L.all (fW x) = false := by rw [hfW_Lall, hLx]
      have hL2 : L.all (notAllFn Y (fW x)) = false := by
        rw [← hL1]
        refine list_all_eq_of_mem_z L fun w hw =>
          notAllFn_not_mem (fun hm => hLY_disj w hw w hm rfl) _
      have hL3 : L.all (fW (notAllFn Y (fW x))) = false := by rw [hfW_Lall, hL2]
      rw [h1, hK_eval (fW x), hL1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep : Circuit.eval Wfull (Circuit.eval XY (ket (fW x))) =
          ket (fW (notAllFn Y (fW x))) := by
        rw [actsClassically_apply hXY.2.2.2.2, actsClassically_apply hfW_cl]
      rw [hstep, hKinv_eval, hL3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hstep, hWfull_sym, ← h1, eval_dagger_eval]
    · simp only [↓reduceIte]
      have h1 : Circuit.eval Wfull (ket x) = ket (incFn Y x) := by
        rw [actsClassically_apply hfW_cl x, hfW_on_true x hLx]
      have hL1 : L.all (incFn Y x) = true := by
        rw [← hLx]
        refine list_all_eq_of_mem_z L fun w hw =>
          incFn_other Y x (fun hm => hLY_disj w hw w hm rfl)
      have h2 : Circuit.eval Wfull (ket (incFn Y x)) = ket (incFn Y (incFn Y x)) := by
        rw [actsClassically_apply hfW_cl, hfW_on_true _ hL1]
      have hL2 : L.all (incFn Y (incFn Y x)) = true := by
        rw [← hL1]
        refine list_all_eq_of_mem_z L fun w hw =>
          incFn_other Y _ (fun hm => hLY_disj w hw w hm rfl)
      rw [h1, hK_eval, hL1]
      simp only [↓reduceIte, map_smul]
      rw [h2, hKinv_eval, hL2]
      simp only [↓reduceIte, smul_smul]
      have hI : (-Complex.I) * Complex.I = 1 := by simp
      rw [hI, one_smul, incFn_cons_twice (nodup_sU_of_sLU hnd) x]

/-! ### Step 2: Dirty-ancilla recursive incrementer `dirtyIncCircuit` -/

private def dirtyIncStepsAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, m => if m ≤ 3 then 1 else 1 + dirtyIncStepsAux k (m - m / 4)

private def dirtyIncSteps (m : ℕ) : ℕ := dirtyIncStepsAux m m

private theorem dirtyIncStepsAux_eq_of_le :
    ∀ k₁ k₂ m, m ≤ k₁ → m ≤ k₂ → dirtyIncStepsAux k₁ m = dirtyIncStepsAux k₂ m
  | 0, k₂, m, h1, _ => by
    have hm : m = 0 := by omega
    subst hm; cases k₂ <;> simp [dirtyIncStepsAux]
  | k₁ + 1, 0, m, _, h2 => by
    have hm : m = 0 := by omega
    subst hm; simp [dirtyIncStepsAux]
  | k₁ + 1, k₂ + 1, m, h1, h2 => by
    simp only [dirtyIncStepsAux]
    by_cases h3 : m ≤ 3
    · simp [h3]
    · simp only [h3, ↓reduceIte]
      congr 1
      exact dirtyIncStepsAux_eq_of_le k₁ k₂ (m - m / 4) (by omega) (by omega)

private theorem dirtyIncSteps_eq (m : ℕ) :
    dirtyIncSteps m = if m ≤ 3 then 1 else 1 + dirtyIncSteps (m - m / 4) := by
  by_cases h3 : m ≤ 3
  · cases m with
    | zero => simp [dirtyIncSteps, dirtyIncStepsAux]
    | succ m' => simp [dirtyIncSteps, dirtyIncStepsAux, h3]
  · cases m with
    | zero => omega
    | succ m' =>
      simp only [dirtyIncSteps, dirtyIncStepsAux, h3, ↓reduceIte]
      congr 1
      exact dirtyIncStepsAux_eq_of_le m' (m' + 1 - (m' + 1) / 4) (m' + 1 - (m' + 1) / 4)
        (by omega) le_rfl

private theorem dirtyIncSteps_lt_29 : ∀ m : Fin 29, dirtyIncSteps m.val ≤ 10 := by decide

private theorem dirtyIncSteps_le (m : ℕ) : dirtyIncSteps m ≤ 3 * Nat.clog 2 (m + 1) + 4 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < 29
    · by_cases h3 : m ≤ 3
      · rw [dirtyIncSteps_eq]; simp [h3]
      · have hle10 : dirtyIncSteps m ≤ 10 := dirtyIncSteps_lt_29 ⟨m, hlt⟩
        have hclog3 : 3 ≤ Nat.clog 2 (m + 1) := by
          by_contra h
          have hpow := Nat.le_pow_clog (by omega : 1 < 2) (m + 1)
          have hle2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ 2 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        omega
    · have hm29 : 29 ≤ m := by omega
      set m1 := m - m / 4
      set m2 := m1 - m1 / 4
      set m3 := m2 - m2 / 4
      have hgt1 : ¬m ≤ 3 := by omega
      have hgt2 : ¬m1 ≤ 3 := by omega
      have hgt3 : ¬m2 ≤ 3 := by omega
      have hunroll : dirtyIncSteps m = 3 + dirtyIncSteps m3 := by
        rw [dirtyIncSteps_eq m]; simp only [hgt1, ↓reduceIte]
        rw [dirtyIncSteps_eq m1]; simp only [hgt2, ↓reduceIte]
        rw [dirtyIncSteps_eq m2]; simp only [hgt3, ↓reduceIte]
        change 1 + (1 + (1 + dirtyIncSteps m3)) = 3 + dirtyIncSteps m3
        omega
      have hhalf : 2 * (m3 + 1) ≤ m + 1 := by omega
      have hclog_step : Nat.clog 2 (m3 + 1) + 1 ≤ Nat.clog 2 (m + 1) := by
        have hpos : 1 ≤ Nat.clog 2 (m + 1) := by
          by_contra h
          have h0 : Nat.clog 2 (m + 1) = 0 := by omega
          have hpow := Nat.le_pow_clog (by omega : 1 < 2) (m + 1)
          rw [h0] at hpow; omega
        have hpow : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by omega) (m + 1)
        have hpow' : m3 + 1 ≤ 2 ^ (Nat.clog 2 (m + 1) - 1) := by
          have hmul : 2 * 2 ^ (Nat.clog 2 (m + 1) - 1) = 2 ^ Nat.clog 2 (m + 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          omega
        have hle := (Nat.clog_le_iff_le_pow (by omega)).mpr hpow'
        omega
      have hih := ih m3 (by omega)
      omega

private theorem nodup_dirtyInc_base2 {α : Type*} {s y0 y1 : α}
    (hnd : (s :: [y0, y1]).Nodup) : y0 ≠ y1 := by
  have h1 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  simpa using h1

private theorem nodup_dirtyInc_base3 {α : Type*} {s y0 y1 y2 : α}
    (hnd : (s :: [y0, y1, y2]).Nodup) : [y2, y0, y1].Nodup := by
  have hY := (List.nodup_cons.mp hnd).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hY ⊢
  exact ⟨⟨Ne.symm hY.1.2, Ne.symm hY.2.1⟩, hY.1.1, not_false⟩

private theorem nodup_dirtyInc_base3_01 {α : Type*} {s y0 y1 y2 : α}
    (hnd : (s :: [y0, y1, y2]).Nodup) : y0 ≠ y1 := by
  have hY := (List.nodup_cons.mp hnd).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hY
  exact hY.1.1

private theorem nodup_dirtyInc_L {α : Type*} {s : α} {Y : List α}
    (hnd : (s :: Y).Nodup) (p : ℕ) : (s :: Y.take p).Nodup :=
  hnd.sublist ((List.take_sublist p Y).cons_cons s)

private theorem nodup_dirtyInc_LU {α : Type*} {s : α} {Y : List α}
    (hnd : (s :: Y).Nodup) (p : ℕ) : (s :: (Y.take p ++ Y.drop p)).Nodup := by
  rwa [List.take_append_drop]

/-- Recursive `O(n)`-size, `O(log² n)`-depth incrementer on `Y` using one dirty ancilla `s`
(restored to its initial state). -/
noncomputable def dirtyIncCircuit {N : ℕ} (Y : List (Fin N)) (s : Fin N)
    (hnd : (s :: Y).Nodup) : Circuit N :=
  if h4 : 4 ≤ Y.length then
    let q := Y.length / 4
    let p := Y.length - q
    let L := Y.take p
    let U := Y.drop p
    ctrlIncCircuit L U s (nodup_dirtyInc_LU hnd p) (by simp [U, p, q]; omega)
      (by simp [L, U, p, q]; omega) ++
    dirtyIncCircuit L s (nodup_dirtyInc_L hnd p)
  else
    match Y, hnd with
    | [], _ => []
    | [y0], _ => [notGate y0]
    | [y0, y1], hnd => [cnotGate y0 y1 (nodup_dirtyInc_base2 hnd), notGate y0]
    | [y0, y1, y2], hnd =>
      ccxCircuit y0 y1 y2 (nodup_dirtyInc_base3 hnd) ++
        [cnotGate y0 y1 (nodup_dirtyInc_base3_01 hnd), notGate y0]
    | _ :: _ :: _ :: _ :: _, _ => []
termination_by Y.length
decreasing_by
  simp only [List.length_take]
  omega

theorem dirtyIncCircuit_props {N : ℕ} (Y : List (Fin N)) (s : Fin N)
    (hnd : (s :: Y).Nodup) :
    IsElementary (dirtyIncCircuit Y s hnd) ∧
    (∀ w, CircuitTouches (dirtyIncCircuit Y s hnd) w → w ∈ s :: Y) ∧
    circuitSize (dirtyIncCircuit Y s hnd) ≤ 170000 * Y.length + 92 ∧
    circuitDepth (dirtyIncCircuit Y s hnd) ≤
      (3 * Nat.clog 2 (Y.length + 1) + 4) * (23000 * Nat.clog 2 (Y.length + 1) + 23000) ∧
    ActsClassically (dirtyIncCircuit Y s hnd) (incFn Y) := by
  suffices hmain : ∀ m (Y : List (Fin N)) (hnd : (s :: Y).Nodup), Y.length = m →
      IsElementary (dirtyIncCircuit Y s hnd) ∧
      (∀ w, CircuitTouches (dirtyIncCircuit Y s hnd) w → w ∈ s :: Y) ∧
      circuitSize (dirtyIncCircuit Y s hnd) ≤ 170000 * Y.length + 92 ∧
      circuitDepth (dirtyIncCircuit Y s hnd) ≤
        dirtyIncSteps Y.length * (23000 * Nat.clog 2 (Y.length + 1) + 23000) ∧
      ActsClassically (dirtyIncCircuit Y s hnd) (incFn Y) by
    have h := hmain Y.length Y hnd rfl
    exact ⟨h.1, h.2.1, h.2.2.1,
      le_trans h.2.2.2.1 (Nat.mul_le_mul_right _ (dirtyIncSteps_le Y.length)), h.2.2.2.2⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Y hnd hlen
    by_cases h4 : 4 ≤ Y.length
    · set q := Y.length / 4
      set p := Y.length - q
      set L := Y.take p
      set U := Y.drop p
      have hLlen : L.length = p := by simp [L, p, q]
      have hUlen : U.length = q := by simp [U, p, q]; omega
      have hLU : L ++ U = Y := List.take_append_drop p Y
      have hdef : dirtyIncCircuit Y s hnd =
          ctrlIncCircuit L U s (nodup_dirtyInc_LU hnd p) (by omega) (by omega) ++
          dirtyIncCircuit L s (nodup_dirtyInc_L hnd p) := by
        rw [dirtyIncCircuit]; simp only [h4, ↓reduceDIte]; rfl
      rw [hdef]
      have hC := ctrlIncCircuit_props L U s (nodup_dirtyInc_LU hnd p) (by omega) (by omega)
      have hR := ih p (by omega) L (nodup_dirtyInc_L hnd p) hLlen
      have hstep : dirtyIncSteps Y.length = 1 + dirtyIncSteps p := by
        rw [dirtyIncSteps_eq]
        have hnot3 : ¬Y.length ≤ 3 := by omega
        simp only [hnot3, ↓reduceIte, p, q]
      have hclog : Nat.clog 2 (L.length + 1) ≤ Nat.clog 2 (Y.length + 1) :=
        Nat.clog_mono_right 2 (by omega)
      refine ⟨isElementary_append.mpr ⟨hC.1, hR.1⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
        · have hm := hC.2.1 w h1
          rwa [hLU] at hm
        · rcases List.mem_cons.mp (hR.2.1 w h2) with rfl | hLw
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem s (List.mem_of_mem_take hLw)
      · rw [circuitSize_append]
        have := hC.2.2.1
        have := hR.2.2.1
        omega
      · have hd := circuitDepth_append_le
          (ctrlIncCircuit L U s (nodup_dirtyInc_LU hnd p) (by omega) (by omega))
          (dirtyIncCircuit L s (nodup_dirtyInc_L hnd p))
        have hd1 : circuitDepth
            (ctrlIncCircuit L U s (nodup_dirtyInc_LU hnd p) (by omega) (by omega)) ≤
            23000 * Nat.clog 2 (Y.length + 1) + 23000 :=
          le_trans hC.2.2.2.1 (by omega)
        have hclog_p : Nat.clog 2 (p + 1) ≤ Nat.clog 2 (Y.length + 1) := by
          rw [← hLlen]; exact hclog
        have hd2 : circuitDepth (dirtyIncCircuit L s (nodup_dirtyInc_L hnd p)) ≤
            dirtyIncSteps p * (23000 * Nat.clog 2 (Y.length + 1) + 23000) := by
          refine le_trans hR.2.2.2.1 ?_
          rw [hLlen]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [hstep, Nat.add_mul, one_mul]
        omega
      · rw [actsClassically_iff]
        intro x
        rw [Circuit.eval_append, actsClassically_apply hC.2.2.2.2 x,
          actsClassically_apply hR.2.2.2.2]
        congr 1
        have hY_nd : (L ++ U).Nodup := by rw [hLU]; exact (List.nodup_cons.mp hnd).2
        rw [← hLU, incFn_append hY_nd x]
        split_ifs <;> rfl
    · have hle3 : Y.length ≤ 3 := by omega
      have hstep1 : dirtyIncSteps Y.length = 1 := by rw [dirtyIncSteps_eq]; simp [hle3]
      rcases Y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩
      · have hdef : dirtyIncCircuit [] s hnd = [] := by rw [dirtyIncCircuit]; simp
        rw [hdef]
        refine ⟨isElementary_nil, fun w hw => absurd hw (circuitTouches_nil w),
          by simp, by simp, ?_⟩
        rw [actsClassically_iff]
        intro x; simp [incFn_nil]
      · have hdef : dirtyIncCircuit [y0] s hnd = [notGate y0] := by
          rw [dirtyIncCircuit]; simp
        rw [hdef]
        refine ⟨isElementary_notGate y0, ?_, by simp, ?_, ?_⟩
        · intro w hw; rw [circuitTouches_notGate_iff] at hw; simp [hw]
        · have := circuitDepth_singleton_le (notGate y0); rw [hstep1]; omega
        · rw [actsClassically_iff]
          intro x
          rw [actsClassically_apply (actsClassically_notGate y0) x]
          congr 1
          have hYnd : [y0].Nodup := (List.nodup_cons.mp hnd).2
          rw [incFn_cons hYnd, incFn_nil]
          cases hxy : x y0 <;> simp
      · have hdef : dirtyIncCircuit [y0, y1] s hnd =
            [cnotGate y0 y1 (nodup_dirtyInc_base2 hnd), notGate y0] := by
          rw [dirtyIncCircuit]; simp
        rw [hdef]
        have h01 : y0 ≠ y1 := nodup_dirtyInc_base2 hnd
        have hsplit : [cnotGate y0 y1 h01, notGate y0] =
            [cnotGate y0 y1 h01] ++ [notGate y0] := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hsplit]
          exact isElementary_append.mpr ⟨isElementary_cnotGate y0 y1 h01, isElementary_notGate y0⟩
        · intro w hw
          rw [hsplit] at hw
          rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
          · rcases (circuitTouches_cnotGate_iff y0 y1 h01 w).mp h1 with rfl | rfl <;> simp
          · rw [circuitTouches_notGate_iff] at h2; simp [h2]
        · simp
        · have hd : circuitDepth [cnotGate y0 y1 h01, notGate y0] ≤ 2 :=
            le_trans (circuitDepth_le_circuitSize _) (by simp)
          rw [hstep1]; omega
        · rw [actsClassically_iff]
          intro x
          rw [hsplit, Circuit.eval_append,
            actsClassically_apply (actsClassically_cnotGate y0 y1 h01) x,
            actsClassically_apply (actsClassically_notGate y0)]
          congr 1
          have hYnd0 : [y0, y1].Nodup := (List.nodup_cons.mp hnd).2
          have hYnd1 : [y1].Nodup := (List.nodup_cons.mp hYnd0).2
          rw [incFn_cons hYnd0, incFn_cons hYnd1, incFn_nil]
          funext w
          by_cases hw0 : w = y0
          · rw [hw0]
            cases hx0 : x y0 <;> simp [hx0, Function.update_of_ne h01]
          · by_cases hw1 : w = y1
            · rw [hw1]
              cases hx0 : x y0 <;> cases hx1 : x y1 <;>
                simp [hx0, hx1, Function.update_of_ne h01, Function.update_of_ne h01.symm]
            · cases x y0 <;> cases x y1 <;>
                simp [Function.update_of_ne hw0, Function.update_of_ne hw1]
      · have hdef : dirtyIncCircuit [y0, y1, y2] s hnd =
            ccxCircuit y0 y1 y2 (nodup_dirtyInc_base3 hnd) ++
              [cnotGate y0 y1 (nodup_dirtyInc_base3_01 hnd), notGate y0] := by
          rw [dirtyIncCircuit]; simp
        rw [hdef]
        have h01 : y0 ≠ y1 := nodup_dirtyInc_base3_01 hnd
        have hccx_nd := nodup_dirtyInc_base3 hnd
        have h02 : y0 ≠ y2 := by
          have := (List.nodup_cons.mp hccx_nd).1; simp only [List.mem_cons, not_or] at this
          exact Ne.symm this.1
        have h12 : y1 ≠ y2 := by
          have := (List.nodup_cons.mp hccx_nd).1; simp only [List.mem_cons, not_or] at this
          exact Ne.symm this.2.1
        have htail : [cnotGate y0 y1 h01, notGate y0] = [cnotGate y0 y1 h01] ++ [notGate y0] := rfl
        have hsz : circuitSize (ccxCircuit y0 y1 y2 hccx_nd ++
            [cnotGate y0 y1 h01, notGate y0]) ≤ 92 := by
          rw [circuitSize_append]
          have := circuitSize_ccxCircuit_le y0 y1 y2 hccx_nd
          simp only [circuitSize_cons, circuitSize_nil]
          omega
        refine ⟨?_, ?_, by omega, ?_, ?_⟩
        · refine isElementary_append.mpr ⟨isElementary_ccxCircuit y0 y1 y2 hccx_nd, ?_⟩
          rw [htail]
          exact isElementary_append.mpr ⟨isElementary_cnotGate y0 y1 h01, isElementary_notGate y0⟩
        · intro w hw
          rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
          · rcases circuitTouches_ccxCircuit y0 y1 y2 hccx_nd w h1 with rfl | rfl | rfl <;> simp
          · rw [htail] at h2
            rcases (circuitTouches_append _ _ w).mp h2 with ha | hb
            · rcases (circuitTouches_cnotGate_iff y0 y1 h01 w).mp ha with rfl | rfl <;> simp
            · rw [circuitTouches_notGate_iff] at hb; simp [hb]
        · have hd := le_trans (circuitDepth_le_circuitSize _) hsz
          rw [hstep1]; omega
        · rw [actsClassically_iff]
          intro x
          rw [Circuit.eval_append, htail, Circuit.eval_append,
            actsClassically_apply (actsClassically_ccxCircuit y0 y1 y2 hccx_nd) x,
            actsClassically_apply (actsClassically_cnotGate y0 y1 h01),
            actsClassically_apply (actsClassically_notGate y0)]
          congr 1
          have hYnd0 : [y0, y1, y2].Nodup := (List.nodup_cons.mp hnd).2
          have hYnd1 : [y1, y2].Nodup := (List.nodup_cons.mp hYnd0).2
          have hYnd2 : [y2].Nodup := (List.nodup_cons.mp hYnd1).2
          rw [incFn_cons hYnd0, incFn_cons hYnd1, incFn_cons hYnd2, incFn_nil]
          funext w
          by_cases hw0 : w = y0
          · rw [hw0]
            cases hx0 : x y0 <;> simp [hx0, Function.update_of_ne h01, Function.update_of_ne h02]
          · by_cases hw1 : w = y1
            · rw [hw1]
              cases hx0 : x y0 <;> cases hx1 : x y1 <;>
                simp [hx0, hx1, Function.update_of_ne h01, Function.update_of_ne h01.symm,
                  Function.update_of_ne h02, Function.update_of_ne h12]
            · by_cases hw2 : w = y2
              · rw [hw2]
                simp only [Function.update_of_ne h02.symm, Function.update_of_ne h12.symm,
                  Function.update_self]
                cases hx0 : x y0
                · simp [Function.update_of_ne h02.symm]
                · cases hx1 : x y1
                  · simp [Function.update_of_ne h02.symm, Function.update_of_ne h12.symm]
                  · cases hx2 : x y2 <;> simp [Function.update_of_ne h02.symm,
                      Function.update_of_ne h12.symm]
              · cases x y0 <;> cases x y1 <;> cases x y2 <;>
                  simp [Function.update_of_ne hw0, Function.update_of_ne hw1,
                    Function.update_of_ne hw2]
      · simp only [List.length_cons] at hle3; omega

/-! ### Step 3: Depth-1 phase layer and zero-ancilla `C^n X` (`toffoliZeroAncillaOn`) -/

/-- Depth-1 diagonal layer applying `P(2^j · β)` on wire `cs[j]`, giving total phase
`exp(i · β · leVal cs x)`. -/
private noncomputable def phaseLayer {N : ℕ} : List (Fin N) → ℝ → Circuit N
  | [], _ => []
  | c :: cs, β => [singleGate (gatePhase β) c] ++ phaseLayer cs (2 * β)

private theorem phaseLayer_props {N : ℕ} (cs : List (Fin N)) (hnd : cs.Nodup) (β : ℝ) :
    IsElementary (phaseLayer cs β) ∧
    (∀ w, CircuitTouches (phaseLayer cs β) w → w ∈ cs) ∧
    circuitSize (phaseLayer cs β) = cs.length ∧
    circuitDepth (phaseLayer cs β) ≤ 1 ∧
    ActsDiagonally (phaseLayer cs β)
      (fun x => Complex.exp (Complex.I * ↑(β * (leVal cs x : ℝ)))) := by
  induction cs generalizing β with
  | nil =>
    refine ⟨isElementary_nil, fun w hw => absurd hw (circuitTouches_nil w),
      by simp [phaseLayer], by simp [phaseLayer], ?_⟩
    rw [actsDiagonally_iff]; intro x; simp [phaseLayer, leVal_nil]
  | cons c cs ih =>
    have hc_not : c ∉ cs := (List.nodup_cons.mp hnd).1
    have hcs_nd : cs.Nodup := (List.nodup_cons.mp hnd).2
    have hR := ih hcs_nd (2 * β)
    have hdisj : DisjointWires [singleGate (gatePhase β) c] (phaseLayer cs (2 * β)) := by
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      rw [circuitTouches_singleGate_iff] at h1
      subst h1
      exact hc_not (hR.2.1 w h2)
    refine ⟨isElementary_append.mpr ⟨isElementary_singleGate _ _, hR.1⟩, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
      · rw [circuitTouches_singleGate_iff] at h1; simp [h1]
      · exact List.mem_cons_of_mem c (hR.2.1 w h2)
    · simp only [phaseLayer, circuitSize_append, circuitSize_cons, circuitSize_nil, hR.2.2.1,
        List.length_cons]
      omega
    · refine le_trans (circuitDepth_append_of_disjointWires hdisj) (max_le ?_ hR.2.2.2.1)
      exact circuitDepth_singleton_le _
    · rw [actsDiagonally_iff]
      intro x
      rw [phaseLayer, Circuit.eval_append, actsDiagonally_apply (actsDiagonally_gatePhase β c),
        map_smul, actsDiagonally_apply hR.2.2.2.2, smul_smul, leVal_cons]
      congr 1
      cases x c
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul, Nat.cast_mul, Nat.cast_ofNat]
        congr 1; push_cast; ring
      · simp only [↓reduceIte, ← Complex.exp_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
          Nat.cast_ofNat]
        congr 1; push_cast; ring

/-- Zero-ancilla elementary multi-controlled Toffoli `C^{|cs|} X` on controls `cs` and target `t`,
using `O(|cs|)` elementary gates and `O(log² |cs|)` depth. -/
noncomputable def toffoliZeroAncillaOn {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) : Circuit N :=
  match cs, hnd with
  | [], _ => [notGate t]
  | c0 :: rest, hnd =>
    let cs := c0 :: rest
    let α : ℝ := -(Real.pi / 2) / (2 ^ cs.length : ℝ)
    let D := dirtyIncCircuit cs t hnd
    mcNegIXOn cs t hnd ++ phaseLayer cs (-α) ++ D ++ phaseLayer cs α ++ dagger D ++
      [singleGate (gateGlobalPhase (-α)) c0]

theorem toffoliZeroAncillaOn_props {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) :
    IsElementary (toffoliZeroAncillaOn cs t hnd) ∧
    (∀ w, CircuitTouches (toffoliZeroAncillaOn cs t hnd) w → w ∈ t :: cs) ∧
    circuitSize (toffoliZeroAncillaOn cs t hnd) ≤ 360000 * cs.length + 10000 ∧
    circuitDepth (toffoliZeroAncillaOn cs t hnd) ≤
      200000 * (Nat.clog 2 (cs.length + 1) + 1) ^ 2 ∧
    ActsClassically (toffoliZeroAncillaOn cs t hnd)
      (fun x => Function.update x t (x t ^^ cs.all x)) := by
  match cs, hnd with
  | [], _ =>
    refine ⟨isElementary_notGate t, ?_, by simp [toffoliZeroAncillaOn], ?_, ?_⟩
    · intro w hw; rw [toffoliZeroAncillaOn, circuitTouches_notGate_iff] at hw; simp [hw]
    · have hd1 := circuitDepth_singleton_le (notGate t)
      simp only [toffoliZeroAncillaOn, List.length_nil]
      have hsq : 1 ≤ (Nat.clog 2 (0 + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    · rw [actsClassically_iff]; intro x
      simpa [toffoliZeroAncillaOn] using actsClassically_apply (actsClassically_notGate t) x
  | c0 :: rest, hnd =>
    set cs := c0 :: rest
    set α : ℝ := -(Real.pi / 2) / (2 ^ cs.length : ℝ)
    set D := dirtyIncCircuit cs t hnd
    have hdef : toffoliZeroAncillaOn cs t hnd =
        mcNegIXOn cs t hnd ++ phaseLayer cs (-α) ++ D ++ phaseLayer cs α ++ dagger D ++
          [singleGate (gateGlobalPhase (-α)) c0] := rfl
    rw [hdef]
    have hcs_nd : cs.Nodup := (List.nodup_cons.mp hnd).2
    have ht_not : t ∉ cs := (List.nodup_cons.mp hnd).1
    have hM := mcNegIXOn_props cs t hnd
    have hP1 := phaseLayer_props cs hcs_nd (-α)
    have hP2 := phaseLayer_props cs hcs_nd α
    have hD := dirtyIncCircuit_props cs t hnd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
        ⟨isElementary_append.mpr ⟨isElementary_append.mpr ⟨hM.1, hP1.1⟩, hD.1⟩, hP2.1⟩,
        isElementary_dagger hD.1⟩, isElementary_singleGate _ _⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with h15 | h6
      · rcases (circuitTouches_append _ _ w).mp h15 with h14 | h5
        · rcases (circuitTouches_append _ _ w).mp h14 with h13 | h4
          · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
            · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
              · exact hM.2.1 w h1
              · exact List.mem_cons_of_mem t (hP1.2.1 w h2)
            · exact hD.2.1 w h3
          · exact List.mem_cons_of_mem t (hP2.2.1 w h4)
        · rw [circuitTouches_dagger] at h5; exact hD.2.1 w h5
      · rw [circuitTouches_singleGate_iff] at h6; simp [h6]
    · simp only [circuitSize_append, circuitSize_dagger, circuitSize_cons, circuitSize_nil,
        hP1.2.2.1, hP2.2.2.1]
      have hMsz : circuitSize (mcNegIXOn cs t hnd) ≤ 10000 * cs.length + 9732 := hM.2.2.1
      have hDsz : circuitSize D ≤ 170000 * cs.length + 92 := hD.2.2.1
      have hcs_len : cs.length = (c0 :: rest).length := rfl
      omega
    · have d1 := circuitDepth_append_le
        (mcNegIXOn cs t hnd ++ phaseLayer cs (-α) ++ D ++ phaseLayer cs α ++ dagger D)
        [singleGate (gateGlobalPhase (-α)) c0]
      have d2 := circuitDepth_append_le
        (mcNegIXOn cs t hnd ++ phaseLayer cs (-α) ++ D ++ phaseLayer cs α) (dagger D)
      have d3 := circuitDepth_append_le
        (mcNegIXOn cs t hnd ++ phaseLayer cs (-α) ++ D) (phaseLayer cs α)
      have d4 := circuitDepth_append_le (mcNegIXOn cs t hnd ++ phaseLayer cs (-α)) D
      have d5 := circuitDepth_append_le (mcNegIXOn cs t hnd) (phaseLayer cs (-α))
      rw [circuitDepth_dagger] at d2
      have hDdp : circuitDepth D ≤
          (3 * Nat.clog 2 (cs.length + 1) + 4) * (23000 * Nat.clog 2 (cs.length + 1) + 23000) :=
        hD.2.2.2.1
      have hMdp := hM.2.2.2
      have hP1dp := hP1.2.2.2.1
      have hP2dp := hP2.2.2.2.1
      have hgdp := circuitDepth_singleton_le (singleGate (gateGlobalPhase (-α)) c0)
      set k := Nat.clog 2 (cs.length + 1)
      nlinarith
    · rw [actsClassically_iff]
      intro x
      simp only [Circuit.eval_append]
      rw [eval_mcNegIXOn]
      have htail : ∀ (y : Fin N → Bool),
          Circuit.eval [singleGate (gateGlobalPhase (-α)) c0]
            (Circuit.eval (dagger D)
              (Circuit.eval (phaseLayer cs α)
                (Circuit.eval D
                  (Circuit.eval (phaseLayer cs (-α)) (ket y))))) =
            (if cs.all y then Complex.I else 1) • ket y := by
        intro y
        rw [actsDiagonally_apply hP1.2.2.2.2 y, map_smul, map_smul, map_smul, map_smul,
          actsClassically_apply hD.2.2.2.2 y, actsDiagonally_apply hP2.2.2.2.2,
          map_smul, map_smul, ← actsClassically_apply hD.2.2.2.2 y, eval_dagger_eval,
          actsDiagonally_apply (actsDiagonally_gateGlobalPhase (-α) c0),
          smul_smul, smul_smul]
        congr 1
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hlt := leVal_lt cs y
        have hinc := leVal_incFn hcs_nd y
        have hpow_pos : (0 : ℝ) < (2 ^ cs.length : ℝ) := by positivity
        cases hcsy : cs.all y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : leVal cs y ≠ 2 ^ cs.length - 1 := fun heq => by
            have := (leVal_eq_two_pow_sub_one_iff cs y).mp heq
            rw [hcsy] at this; exact Bool.false_ne_true this
          have hstep : leVal cs (incFn cs y) = leVal cs y + 1 := by
            rw [hinc, Nat.mod_eq_of_lt (by omega)]
          rw [hstep]
          have hexp : Complex.I * ↑(-α * ↑(leVal cs y)) + Complex.I * ↑(α * ↑(leVal cs y + 1)) +
              Complex.I * ↑(-α) = 0 := by
            push_cast; ring
          rw [hexp, Complex.exp_zero]
        · simp only [↓reduceIte]
          have heq : leVal cs y = 2 ^ cs.length - 1 :=
            (leVal_eq_two_pow_sub_one_iff cs y).mpr hcsy
          have hstep : leVal cs (incFn cs y) = 0 := by
            rw [hinc, heq]
            have hpow1 : 1 ≤ 2 ^ cs.length := Nat.one_le_pow _ _ (by omega)
            rw [Nat.sub_add_cancel hpow1, Nat.mod_self]
          rw [hstep]
          have heqR : (leVal cs y : ℝ) = (2 ^ cs.length : ℝ) - 1 := by
            have hpow1 : 1 ≤ 2 ^ cs.length := Nat.one_le_pow _ _ (by omega)
            rw [heq, Nat.cast_sub hpow1]; simp
          have hαmul : (-α) * (2 ^ cs.length : ℝ) = Real.pi / 2 := by
            dsimp only [α]
            field_simp [hpow_pos.ne']
          have hexp : Complex.I * ↑(-α * ↑(leVal cs y)) + Complex.I * ↑(α * ↑(0 : ℕ)) +
              Complex.I * ↑(-α) = ↑Real.pi / 2 * Complex.I := by
            rw [heqR]
            have hreal : -α * ((2 ^ cs.length : ℝ) - 1) + α * 0 + -α = Real.pi / 2 := by
              linarith [hαmul]
            calc Complex.I * ↑(-α * ((2 ^ cs.length : ℝ) - 1)) + Complex.I * ↑(α * ↑(0 : ℕ)) +
                    Complex.I * ↑(-α)
                = Complex.I * ↑(-α * ((2 ^ cs.length : ℝ) - 1) + α * 0 + -α) := by
                    push_cast; ring
              _ = Complex.I * ↑(Real.pi / 2) := by rw [hreal]
              _ = ↑Real.pi / 2 * Complex.I := by push_cast; ring
          rw [hexp, Complex.exp_pi_div_two_mul_I]
      cases hcsx : cs.all x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        rw [htail x, hcsx]
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        congr 1; funext w
        by_cases hwt : w = t
        · subst hwt; simp
        · simp [Function.update_of_ne hwt]
      · simp only [↓reduceIte, Bool.xor_true, map_smul]
        set y := Function.update x t (!x t)
        have hcsy : cs.all y = true := by
          rw [← hcsx]
          refine list_all_eq_of_mem_z cs fun w hw =>
            Function.update_of_ne (fun h => by rw [h] at hw; exact ht_not hw) _ _
        rw [htail y, hcsy]
        simp only [↓reduceIte, smul_smul]
        have hI : (-Complex.I) * Complex.I = 1 := by simp
        rw [hI, one_smul]

/-- **Lemma 3, Part 2** (`lemma:toffoli`, zero-ancilla regime, `main.tex:253-255`):
an `n`-control multi-controlled Toffoli gate (`C^n X`) can be implemented by an elementary circuit
of depth `O(log² n)` (`≤ 200000 * (⌈log₂(n + 1)⌉ + 1)²`) and size `O(n)` (`≤ 360000 * n + 10000`)
with **zero** ancillary qubits. -/
theorem toffoli_zeroAncilla_exists {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) :
    ∃ C : Circuit N,
      IsElementary C ∧
      (∀ w, CircuitTouches C w → w ∈ t :: cs) ∧
      circuitSize C ≤ 360000 * cs.length + 10000 ∧
      circuitDepth C ≤ 200000 * (Nat.clog 2 (cs.length + 1) + 1) ^ 2 ∧
      ActsClassically C (fun x => Function.update x t (x t ^^ cs.all x)) :=
  ⟨toffoliZeroAncillaOn cs t hnd, toffoliZeroAncillaOn_props cs t hnd⟩

end Papers.arxiv_2506_16964
