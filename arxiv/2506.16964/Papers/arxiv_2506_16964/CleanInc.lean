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

public import Papers.arxiv_2506_16964.PrefixInc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Clean-Ancilla Incrementer (`W = T · F · X_Y · T† · X_Y`)

This module builds the symmetric clean-ancilla incrementer `cleanIncCircuit` on top of
`prefixAndCircuit`, satisfying the universal algebraic identity `X_Y · W · X_Y = W†` on all basis
states (even when the ancillas `P ++ S` are dirty) and acting as `incFn Y` (`+1 mod 2^{|Y|}`)
whenever `P ++ S` starts at `false`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem nodup_inc_flip {α : Type*} {Y P S : List α}
    (hnd : (Y ++ P ++ S).Nodup) {j : ℕ} (hP : j < P.length) (hY : j + 1 < Y.length) :
    P[j] ≠ Y[j + 1] := by
  have hY_P := List.nodup_append.mp (List.nodup_append.mp hnd).1
  exact (hY_P.2.2 Y[j + 1] (List.getElem_mem hY) P[j] (List.getElem_mem hP)).symm

/-- Depth-1 flip layer `F`: `X(Y[0])` and `CNOT(P[j] → Y[j+1])` for `0 ≤ j < Y.length - 1`. -/
private noncomputable def incFlipLayer {N : ℕ}
    (Y P S : List (Fin N)) (hnd : (Y ++ P ++ S).Nodup)
    (hY : 1 ≤ Y.length) (hP : P.length = Y.length - 1) : Circuit N :=
  [notGate (Y[0]'(by omega))] ++
  (List.finRange (Y.length - 1)).map fun j =>
    cnotGate (P[j.val]'(by omega)) (Y[j.val + 1]'(by omega))
      (nodup_inc_flip hnd (by omega) (by omega))

private noncomputable def incFlipFn {N : ℕ} (Y P : List (Fin N)) (hY : 1 ≤ Y.length)
    (hP : P.length = Y.length - 1) (x : Fin N → Bool) : Fin N → Bool :=
  fun w =>
    if w = (Y[0]'(by omega)) then !x w
    else if h : ∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w then
      x w ^^ x (P[(Classical.choose h).val]'(by omega))
    else x w

private theorem incFlipLayer_props {N : ℕ}
    (Y P S : List (Fin N)) (hnd : (Y ++ P ++ S).Nodup)
    (hY : 1 ≤ Y.length) (hP : P.length = Y.length - 1) :
    IsElementary (incFlipLayer Y P S hnd hY hP) ∧
    (∀ w, CircuitTouches (incFlipLayer Y P S hnd hY hP) w → w ∈ Y ++ P) ∧
    circuitSize (incFlipLayer Y P S hnd hY hP) = Y.length ∧
    circuitDepth (incFlipLayer Y P S hnd hY hP) ≤ 1 ∧
    ActsClassically (incFlipLayer Y P S hnd hY hP) (incFlipFn Y P hY hP) ∧
    Function.Involutive (incFlipFn Y P hY hP) ∧
    (∀ x, notAllFn Y (incFlipFn Y P hY hP x) = incFlipFn Y P hY hP (notAllFn Y x)) := by
  have hY_P := List.nodup_append.mp (List.nodup_append.mp hnd).1
  have hY_nd : Y.Nodup := hY_P.1
  have hP_nd : P.Nodup := hY_P.2.1
  have hYP_disj : ∀ a ∈ Y, ∀ b ∈ P, a ≠ b := hY_P.2.2
  have hfl : incFlipLayer Y P S hnd hY hP =
      ([notGate (Y[0]'(by omega))] :: (List.finRange (Y.length - 1)).map fun j =>
        [cnotGate (P[j.val]'(by omega)) (Y[j.val + 1]'(by omega))
          (nodup_inc_flip hnd (by omega) (by omega))]).flatten := by
    simp only [incFlipLayer, List.flatten_cons]
    congr 1
    have hmap : ∀ (L : List (Fin (Y.length - 1))) (f : Fin (Y.length - 1) → PlacedGate N),
        L.map f = (L.map fun a => [f a]).flatten := by
      intro L f; induction L with | nil => rfl | cons a l ih => simp [ih]
    exact hmap _ _
  have hcl : ActsClassically (incFlipLayer Y P S hnd hY hP) (incFlipFn Y P hY hP) := by
    rw [actsClassically_iff]
    intro x
    rw [incFlipLayer, Circuit.eval_append, actsClassically_apply (actsClassically_notGate _)]
    set x0 := Function.update x (Y[0]'(by omega)) (!x (Y[0]'(by omega)))
    let gFn : Fin (Y.length - 1) → PlacedGate N := fun j =>
      cnotGate (P[j.val]'(by omega)) (Y[j.val + 1]'(by omega))
        (nodup_inc_flip hnd (by omega) (by omega))
    suffices hgen : ∀ (js : List (Fin (Y.length - 1))), js.Nodup →
        Circuit.eval (js.map gFn) (ket x0) =
          ket (fun w =>
            if h : ∃ j ∈ js, (Y[j.val + 1]'(by omega)) = w then
              x0 w ^^ x0 (P[(Classical.choose h).val]'(by omega))
            else x0 w) by
      have hfull := hgen (List.finRange (Y.length - 1)) (List.nodup_finRange _)
      convert hfull using 2
      funext w
      by_cases hw0 : w = (Y[0]'(by omega))
      · subst hw0
        have hnot : ¬∃ j ∈ List.finRange (Y.length - 1),
            (Y[j.val + 1]'(by omega)) = (Y[0]'(by omega)) := by
          rintro ⟨j, _, hj⟩; have := (List.Nodup.getElem_inj_iff hY_nd).mp hj; omega
        simp only [incFlipFn, ↓reduceIte, hnot, ↓reduceDIte, x0, Function.update_self]
      · simp only [incFlipFn, hw0, ↓reduceIte]
        have hiff : (∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w) ↔
            (∃ j ∈ List.finRange (Y.length - 1), (Y[j.val + 1]'(by omega)) = w) := by simp
        by_cases h1 : ∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            Fin.ext (by
              have := (List.Nodup.getElem_inj_iff hY_nd).mp
                ((Classical.choose_spec h1).trans (Classical.choose_spec h2).2.symm)
              omega)
          have hneP : (P[(Classical.choose h2).val]'(by omega)) ≠ (Y[0]'(by omega)) :=
            (hYP_disj _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
          have hPeq : (P[(Classical.choose h1).val]'(by omega)) =
              (P[(Classical.choose h2).val]'(by omega)) := by simp [heq]
          rw [hPeq]
          simp only [x0, Function.update_of_ne hw0, Function.update_of_ne hneP]
        · have h2 : ¬∃ j ∈ List.finRange (Y.length - 1), (Y[j.val + 1]'(by omega)) = w :=
            fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte, x0, Function.update_of_ne hw0]
    intro js hnd_js
    induction js using List.reverseRecOn with
    | nil => simp
    | append_singleton js j ih =>
      have hnd' : js.Nodup := (List.nodup_append.mp hnd_js).1
      have hj_not : j ∉ js := fun hm => (List.nodup_append.mp hnd_js).2.2 j hm j (by simp) rfl
      rw [List.map_append, List.map_singleton, Circuit.eval_append, ih hnd']
      simp only [gFn]
      rw [actsClassically_apply (actsClassically_cnotGate _ _ _)]
      congr 1; funext w
      have hnaP : ¬∃ j' ∈ js, (Y[j'.val + 1]'(by omega)) = (P[j.val]'(by omega)) := fun ⟨_, _, h⟩ =>
        hYP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) h
      by_cases hw : w = (Y[j.val + 1]'(by omega))
      · subst hw
        have hnot_js : ¬∃ j' ∈ js, (Y[j'.val + 1]'(by omega)) = (Y[j.val + 1]'(by omega)) := by
          rintro ⟨j', hj', heq⟩
          have hjeq := (List.Nodup.getElem_inj_iff hY_nd).mp heq
          exact hj_not ((Fin.ext (by omega) : j' = j) ▸ hj')
        have hex : ∃ j' ∈ js ++ [j], (Y[j'.val + 1]'(by omega)) = (Y[j.val + 1]'(by omega)) :=
          ⟨j, by simp, rfl⟩
        simp only [Function.update_self, hnot_js, hnaP, hex, ↓reduceDIte]
        have heq : Classical.choose hex = j :=
          Fin.ext (by
            have := (List.Nodup.getElem_inj_iff hY_nd).mp (Classical.choose_spec hex).2; omega)
        simp only [heq]
      · rw [Function.update_of_ne hw]
        have hiff : (∃ j' ∈ js, (Y[j'.val + 1]'(by omega)) = w) ↔
            (∃ j' ∈ js ++ [j], (Y[j'.val + 1]'(by omega)) = w) := by
          constructor
          · rintro ⟨j', hj', h⟩; exact ⟨j', List.mem_append_left _ hj', h⟩
          · rintro ⟨j', hj', h⟩
            rcases List.mem_append.mp hj' with h1 | h2
            · exact ⟨j', h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hw
        by_cases h1 : ∃ j' ∈ js, (Y[j'.val + 1]'(by omega)) = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            Fin.ext (by
              have := (List.Nodup.getElem_inj_iff hY_nd).mp
                ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
              omega)
          simp only [heq]
        · have h2 : ¬∃ j' ∈ js ++ [j], (Y[j'.val + 1]'(by omega)) = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
  refine ⟨?_, ?_, ?_, ?_, hcl, ?_, ?_⟩
  · rw [hfl, isElementary_flatten]
    intro C hC
    rcases List.mem_cons.mp hC with rfl | htl
    · exact isElementary_notGate _
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htl
      exact isElementary_cnotGate _ _ _
  · intro w hw
    rw [hfl, circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    rcases List.mem_cons.mp hC with rfl | htl
    · rw [circuitTouches_notGate_iff] at hwC; subst hwC
      exact List.mem_append_left _ (List.getElem_mem _)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htl
      rcases (circuitTouches_cnotGate_iff _ _ _ w).mp hwC with rfl | rfl
      · exact List.mem_append_right _ (List.getElem_mem _)
      · exact List.mem_append_left _ (List.getElem_mem _)
  · have hmap_sz : ∀ (L : List (Fin (Y.length - 1))) (f : Fin (Y.length - 1) → PlacedGate N),
        circuitSize (L.map f) = L.length := by
      intro L f
      induction L with
      | nil => exact circuitSize_nil
      | cons a l ih => rw [List.map_cons, circuitSize_cons, ih, List.length_cons]
    rw [incFlipLayer, circuitSize_append, circuitSize_cons, circuitSize_nil, hmap_sz,
      List.length_finRange]
    omega
  · rw [hfl]
    refine circuitDepth_flatten_le_of_pairwise _ 1 ?_ ?_
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro C hC
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
        rw [disjointWires_iff]
        intro w ⟨h1, h2⟩
        rw [circuitTouches_notGate_iff] at h1; subst h1
        rcases (circuitTouches_cnotGate_iff _ _ _ _).mp h2 with hEq | hEq
        · exact hYP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
        · have := (List.Nodup.getElem_inj_iff hY_nd).mp hEq; omega
      · rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {i j} hij => ?_) (List.nodup_finRange _)
        rw [disjointWires_iff]
        intro w ⟨h1, h2⟩
        have hm1 := (circuitTouches_cnotGate_iff _ _ _ w).mp h1
        have hm2 := (circuitTouches_cnotGate_iff _ _ _ w).mp h2
        rcases hm1 with rfl | rfl <;> rcases hm2 with hEq | hEq
        · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hP_nd).mp hEq))
        · exact hYP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq.symm
        · exact hYP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
        · have := (List.Nodup.getElem_inj_iff hY_nd).mp hEq; exact hij (Fin.ext (by omega))
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | htl
      · exact circuitDepth_singleton_le _
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htl
        exact circuitDepth_singleton_le _
  · intro x; funext w
    have hP_fix : ∀ j : Fin (Y.length - 1),
        incFlipFn Y P hY hP x (P[j.val]'(by omega)) = x (P[j.val]'(by omega)) := fun j => by
      dsimp only [incFlipFn]
      have h0 : (P[j.val]'(by omega)) ≠ (Y[0]'(by omega)) :=
        (hYP_disj _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
      have he : ¬∃ k : Fin (Y.length - 1), (Y[k.val + 1]'(by omega)) = (P[j.val]'(by omega)) :=
        fun ⟨k, hk⟩ => hYP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hk
      simp [h0, he]
    by_cases hw0 : w = (Y[0]'(by omega))
    · simp [incFlipFn, hw0]
    · by_cases he : ∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w
      · change (if w = (Y[0]'(by omega)) then !(incFlipFn Y P hY hP x w)
          else if h : ∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w then
            incFlipFn Y P hY hP x w ^^
              incFlipFn Y P hY hP x (P[(Classical.choose h).val]'(by omega))
          else incFlipFn Y P hY hP x w) = x w
        simp only [hw0, ↓reduceIte, he, ↓reduceDIte, hP_fix]
        simp only [incFlipFn, hw0, ↓reduceIte, he, ↓reduceDIte]
        cases x w <;> cases x (P[(Classical.choose he).val]'(by omega)) <;> rfl
      · simp [incFlipFn, hw0, he]
  · intro x; funext w
    have hP_notY : ∀ j : Fin (Y.length - 1), (P[j.val]'(by omega)) ∉ Y := fun j hmem =>
      hYP_disj _ hmem _ (List.getElem_mem _) rfl
    by_cases hw0 : w = (Y[0]'(by omega))
    · subst hw0
      have hwY : (Y[0]'(by omega)) ∈ Y := List.getElem_mem _
      rw [notAllFn_mem hwY]
      simp only [incFlipFn, ↓reduceIte, notAllFn_mem hwY]
    · by_cases he : ∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w
      · have hwY : w ∈ Y := (Classical.choose_spec he) ▸ List.getElem_mem _
        rw [notAllFn_mem hwY]
        simp only [incFlipFn, hw0, ↓reduceIte, he, ↓reduceDIte, notAllFn_mem hwY,
          notAllFn_not_mem (hP_notY (Classical.choose he))]
        cases x w <;> cases x (P[(Classical.choose he).val]'(by omega)) <;> rfl
      · by_cases hwY : w ∈ Y
        · rw [notAllFn_mem hwY]
          simp only [incFlipFn, hw0, ↓reduceIte, he, ↓reduceDIte, notAllFn_mem hwY]
        · rw [notAllFn_not_mem hwY]
          simp only [incFlipFn, hw0, ↓reduceIte, he, ↓reduceDIte, notAllFn_not_mem hwY]

private theorem nodup_take_prefix {α : Type*} {Y P S : List α}
    (hnd : (Y ++ P ++ S).Nodup) : (Y.take (Y.length - 1) ++ P ++ S).Nodup := by
  have h1 : (Y.take (Y.length - 1)).Sublist Y := List.take_sublist _ _
  have h2 : (Y.take (Y.length - 1) ++ P ++ S).Sublist (Y ++ P ++ S) :=
    (h1.append (List.Sublist.refl P)).append (List.Sublist.refl S)
  exact hnd.sublist h2

/-- Symmetric clean-ancilla incrementer `W = T ++ F ++ X_Y ++ dagger T ++ X_Y` on `Y` (`|Y| ≥ 1`,
`|P| = |Y| - 1`, `|S| ≥ |Y| - 1`). Satisfies `X_Y · W · X_Y = dagger W` identically on ALL states
(even with dirty ancillas), and acts as `incFn Y` when `P ++ S` starts at `false`. -/
noncomputable def cleanIncCircuit {N : ℕ}
    (Y P S : List (Fin N)) (hnd : (Y ++ P ++ S).Nodup)
    (hY : 1 ≤ Y.length) (hP : P.length = Y.length - 1) (hS : Y.length - 1 ≤ S.length) :
    Circuit N :=
  let T := prefixAndCircuit (Y.take (Y.length - 1)) P S (nodup_take_prefix hnd)
    (by simp [hP]) (by simp [hS])
  let F := incFlipLayer Y P S hnd hY hP
  let X := xAllCircuit Y
  T ++ F ++ X ++ dagger T ++ X

theorem cleanIncCircuit_props {N : ℕ}
    (Y P S : List (Fin N)) (hnd : (Y ++ P ++ S).Nodup)
    (hY : 1 ≤ Y.length) (hP : P.length = Y.length - 1) (hS : Y.length - 1 ≤ S.length) :
    IsElementary (cleanIncCircuit Y P S hnd hY hP hS) ∧
    (∀ w, CircuitTouches (cleanIncCircuit Y P S hnd hY hP hS) w → w ∈ Y ++ P ++ S) ∧
    circuitSize (cleanIncCircuit Y P S hnd hY hP hS) ≤ 723 * Y.length ∧
    circuitDepth (cleanIncCircuit Y P S hnd hY hP hS) ≤ 540 * (Nat.clog 2 Y.length + 1) + 3 ∧
    (∀ ψ : Qubits N,
      Circuit.eval (xAllCircuit Y)
        (Circuit.eval (cleanIncCircuit Y P S hnd hY hP hS)
          (Circuit.eval (xAllCircuit Y) ψ)) =
        Circuit.eval (dagger (cleanIncCircuit Y P S hnd hY hP hS)) ψ) ∧
    ∃ fW : (Fin N → Bool) → (Fin N → Bool),
      ActsClassically (cleanIncCircuit Y P S hnd hY hP hS) fW ∧
      (∀ x w, w ∉ Y ++ P ++ S → fW x w = x w) ∧
      (∀ x, (∀ w ∈ P ++ S, x w = false) → fW x = incFn Y x) := by
  have hY_nd : Y.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
  have hT_len : (Y.take (Y.length - 1)).length = Y.length - 1 := by simp
  have hclog : Nat.clog 2 (Y.take (Y.length - 1)).length ≤ Nat.clog 2 Y.length :=
    Nat.clog_mono_right 2 (by simp)
  have hT0 := prefixAndCircuit_props (Y.take (Y.length - 1)) P S (nodup_take_prefix hnd)
    (by simp [hP]) (by simp [hS])
  have hF0 := incFlipLayer_props Y P S hnd hY hP
  have hX0 := xAllCircuit_props Y hY_nd
  have hW_eq : cleanIncCircuit Y P S hnd hY hP hS =
      prefixAndCircuit (Y.take (Y.length - 1)) P S (nodup_take_prefix hnd)
        (by simp [hP]) (by simp [hS]) ++
      incFlipLayer Y P S hnd hY hP ++
      xAllCircuit Y ++
      dagger (prefixAndCircuit (Y.take (Y.length - 1)) P S (nodup_take_prefix hnd)
        (by simp [hP]) (by simp [hS])) ++
      xAllCircuit Y := rfl
  rw [hW_eq]
  set T := prefixAndCircuit (Y.take (Y.length - 1)) P S (nodup_take_prefix hnd)
    (by simp [hP]) (by simp [hS])
  set F := incFlipLayer Y P S hnd hY hP
  set X := xAllCircuit Y
  have hF_dag : ∀ φ : Qubits N, Circuit.eval (dagger F) φ = Circuit.eval F φ := by
    have hclF := hF0.2.2.2.2.1
    have hinvF := hF0.2.2.2.2.2.1
    have hdagF := actsClassically_dagger_of_involutive hclF hinvF
    intro φ
    rw [qubits_eq_sum_ket φ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [actsClassically_apply hdagF x, actsClassically_apply hclF x]
  have hXF_comm : ∀ φ : Qubits N,
      Circuit.eval X (Circuit.eval F φ) = Circuit.eval F (Circuit.eval X φ) := by
    have hclF := hF0.2.2.2.2.1
    have hclX := hX0.2.2.2.2
    have hcomm := hF0.2.2.2.2.2.2
    intro φ
    rw [qubits_eq_sum_ket φ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [actsClassically_apply hclF x, actsClassically_apply hclX _,
      actsClassically_apply hclX x, actsClassically_apply hclF _, hcomm x]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
      ⟨isElementary_append.mpr ⟨hT0.1, hF0.1⟩, hX0.1⟩, isElementary_dagger hT0.1⟩, hX0.1⟩
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h14 | h5
    · rcases (circuitTouches_append _ _ w).mp h14 with h13 | h4
      · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
        · rcases (circuitTouches_append _ _ w).mp h12 with h1' | h2'
          · rcases List.mem_append.mp (hT0.2.1 w h1') with hYP | hSw
            · rcases List.mem_append.mp hYP with hYw | hPw
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take hYw))
              · exact List.mem_append_left _ (List.mem_append_right _ hPw)
            · exact List.mem_append_right _ hSw
          · exact List.mem_append_left _ (hF0.2.1 w h2')
        · exact List.mem_append_left _ (List.mem_append_left _ ((hX0.2.1 w).mp h3))
      · rw [circuitTouches_dagger] at h4
        rcases List.mem_append.mp (hT0.2.1 w h4) with hYP | hSw
        · rcases List.mem_append.mp hYP with hYw | hPw
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take hYw))
          · exact List.mem_append_left _ (List.mem_append_right _ hPw)
        · exact List.mem_append_right _ hSw
    · exact List.mem_append_left _ (List.mem_append_left _ ((hX0.2.1 w).mp h5))
  · simp only [circuitSize_append, circuitSize_dagger]
    have hTsz : circuitSize T ≤ 360 * (Y.length - 1) := by
      have := hT0.2.2.1
      change circuitSize T ≤ 360 * (Y.take (Y.length - 1)).length at this
      omega
    have hFsz : circuitSize F = Y.length := hF0.2.2.1
    have hXsz : circuitSize X = Y.length := hX0.2.2.1
    omega
  · have hd1 := circuitDepth_append_le (T ++ F ++ X ++ dagger T) X
    have hd2 := circuitDepth_append_le (T ++ F ++ X) (dagger T)
    have hd3 := circuitDepth_append_le (T ++ F) X
    have hd4 := circuitDepth_append_le T F
    rw [circuitDepth_dagger] at hd2
    have hTdp : circuitDepth T ≤ 270 * (Nat.clog 2 Y.length + 1) :=
      le_trans hT0.2.2.2.1 (Nat.mul_le_mul_left 270 (Nat.add_le_add_right hclog 1))
    have hFdp : circuitDepth F ≤ 1 := hF0.2.2.2.1
    have hXdp : circuitDepth X ≤ 1 := hX0.2.2.2.1
    omega
  · intro ψ
    simp only [dagger_append, dagger_dagger, Circuit.eval_append]
    rw [eval_dagger_xAllCircuit Y hY_nd, eval_dagger_xAllCircuit Y hY_nd, hF_dag,
      eval_xAllCircuit_invol Y hY_nd, ← hXF_comm]
  · obtain ⟨fT, hfT_cl, hfT_out, hfT_val⟩ := hT0.2.2.2.2
    have hfT_inj : Function.Injective fT := by
      intro x y hxy
      have h1 : Circuit.eval T (ket x) = Circuit.eval T (ket y) := by
        rw [actsClassically_apply hfT_cl x, actsClassically_apply hfT_cl y, hxy]
      have h2 := congrArg (Circuit.eval (dagger T)) h1
      rw [eval_dagger_eval, eval_dagger_eval] at h2
      by_contra hne
      have := congrArg (fun v : Qubits N => v.ofLp x) h2
      simp [ket_apply, hne] at this
    have hfT_bij : Function.Bijective fT := Finite.injective_iff_bijective.mp hfT_inj
    let gT := Function.surjInv hfT_bij.2
    have hfgT : ∀ y, fT (gT y) = y := Function.surjInv_eq hfT_bij.2
    have hgfT : ∀ x, gT (fT x) = x := fun x => hfT_inj (hfgT (fT x))
    have hdagT_cl : ActsClassically (dagger T) gT := actsClassically_dagger hfT_cl hfgT
    have hgT_out : ∀ x w, w ∉ P ++ S → gT x w = x w := fun x w hw => by
      have := hfT_out (gT x) w hw
      rw [hfgT x] at this
      exact this.symm
    let fW := fun x => notAllFn Y (gT (notAllFn Y (incFlipFn Y P hY hP (fT x))))
    refine ⟨fW, ?_, ?_, ?_⟩
    · exact actsClassically_append (actsClassically_append (actsClassically_append
        (actsClassically_append hfT_cl hF0.2.2.2.2.1) hX0.2.2.2.2) hdagT_cl) hX0.2.2.2.2
    · intro x w hw
      have hwY : w ∉ Y := fun h' => hw (List.mem_append_left _ (List.mem_append_left _ h'))
      have hwPS : w ∉ P ++ S := by
        intro h'; rcases List.mem_append.mp h' with hP' | hS'
        · exact hw (List.mem_append_left _ (List.mem_append_right _ hP'))
        · exact hw (List.mem_append_right _ hS')
      have hwF : ∀ y, incFlipFn Y P hY hP y w = y w := fun y => by
        dsimp only [incFlipFn]
        have h0 : w ≠ (Y[0]'(by omega)) := fun h' => hwY (h' ▸ List.getElem_mem _)
        have he : ¬∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w :=
          fun ⟨j, hj⟩ => hwY (hj ▸ List.getElem_mem _)
        simp [h0, he]
      dsimp only [fW]
      rw [notAllFn_not_mem hwY, hgT_out _ w hwPS, notAllFn_not_mem hwY, hwF, hfT_out _ w hwPS]
    · intro x hPS0
      have hT1 := hfT_val x hPS0
      set x1 := fT x
      set x2 := incFlipFn Y P hY hP x1
      set x3 := notAllFn Y x2
      have hx1_Y : ∀ w ∈ Y, x1 w = x w := fun w hw => by
        have hnot : w ∉ P ++ S := by
          intro hm; rcases List.mem_append.mp hm with hP' | hS'
          · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 w hw w hP' rfl
          · exact (List.nodup_append.mp hnd).2.2 w (List.mem_append_left _ hw) w hS' rfl
        exact hfT_out x w hnot
      have hx2_Y : ∀ w ∈ Y, x2 w = incFn Y x w := fun w hw => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        rw [incFn_getElem hY_nd x ⟨j, hj⟩]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [x2, incFlipFn, ↓reduceIte, hx1_Y _ (List.getElem_mem _),
            List.take_zero, List.all_nil, Bool.xor_true]
        · have hne0 : Y[j] ≠ (Y[0]'(by omega)) := fun h' => by
            have := (List.Nodup.getElem_inj_iff hY_nd).mp h'; omega
          have hex : ∃ k : Fin (Y.length - 1), (Y[k.val + 1]'(by omega)) = Y[j] :=
            ⟨⟨j - 1, by omega⟩, by congr 1; dsimp; omega⟩
          have hch : (Classical.choose hex).val = j - 1 := by
            have := (List.Nodup.getElem_inj_iff hY_nd).mp (Classical.choose_spec hex); omega
          simp only [x2, incFlipFn, hne0, ↓reduceIte, hex, ↓reduceDIte, hch,
            hx1_Y _ (List.getElem_mem _)]
          have hPval := hT1.1 ⟨j - 1, by simp; omega⟩
          rw [hPval]
          congr 1
          have htake : (Y.take (Y.length - 1)).take (j - 1 + 1) = Y.take j := by
            rw [List.take_take]; congr 1; omega
          rw [htake]
      have hx2_other : ∀ w, w ∉ Y → x2 w = x1 w := fun w hw => by
        dsimp only [x2, incFlipFn]
        have h0 : w ≠ (Y[0]'(by omega)) := fun h' => hw (h' ▸ List.getElem_mem _)
        have he : ¬∃ j : Fin (Y.length - 1), (Y[j.val + 1]'(by omega)) = w :=
          fun ⟨j, hj⟩ => hw (hj ▸ List.getElem_mem _)
        simp [h0, he]
      set z := notAllFn Y (incFn Y x)
      have hz_PS0 : ∀ w ∈ P ++ S, z w = false := fun w hw => by
        have hwY : w ∉ Y := by
          intro hmem; rcases List.mem_append.mp hw with hP' | hS'
          · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 w hmem w hP' rfl
          · exact (List.nodup_append.mp hnd).2.2 w (List.mem_append_left _ hmem) w hS' rfl
        dsimp only [z]
        rw [notAllFn_not_mem hwY, incFn_other Y x hwY, hPS0 w hw]
      have hTz := hfT_val z hz_PS0
      have hfTz_eq : fT z = x3 := by
        funext w
        by_cases hwP : w ∈ P
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwP
          have hnotY : P[k] ∉ Y := fun hmem =>
            (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 _ hmem _
              (List.getElem_mem hk) rfl
          have h1 := hTz.1 ⟨k, by simp; omega⟩
          have h2 := hT1.1 ⟨k, by simp; omega⟩
          rw [h1]
          dsimp only [x3]
          rw [notAllFn_not_mem hnotY, hx2_other _ hnotY]
          change ((Y.take (Y.length - 1)).take (k + 1)).all z = x1 P[k]
          rw [h2]
          have htake : (Y.take (Y.length - 1)).take (k + 1) = Y.take (k + 1) := by
            rw [List.take_take]; congr 1; omega
          rw [htake]
          exact notAllFn_incFn_prefix_all hY_nd x (k + 1) (by omega)
        · by_cases hwS : w ∈ S
          · have hnotY : w ∉ Y := fun hmem =>
              (List.nodup_append.mp hnd).2.2 w (List.mem_append_left _ hmem) w hwS rfl
            rw [hTz.2 w hwS]
            dsimp only [x3]
            rw [notAllFn_not_mem hnotY, hx2_other w hnotY]
            exact (hT1.2 w hwS).symm
          · have hnotPS : w ∉ P ++ S := by simp [hwP, hwS]
            rw [hfT_out z w hnotPS]
            by_cases hwY : w ∈ Y
            · dsimp only [z, x3]
              rw [notAllFn_mem hwY, notAllFn_mem hwY, hx2_Y w hwY]
            · dsimp only [z, x3]
              rw [notAllFn_not_mem hwY, notAllFn_not_mem hwY, incFn_other Y x hwY,
                hx2_other w hwY]
              exact (hfT_out x w hnotPS).symm
      dsimp only [fW]
      change notAllFn Y (gT x3) = incFn Y x
      rw [← hfTz_eq, hgfT z]
      exact notAllFn_involutive Y (incFn Y x)

end Papers.arxiv_2506_16964
