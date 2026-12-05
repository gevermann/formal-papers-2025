module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.MeasurementAssisted

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Toffoli-Depth-1 Controlled CNOT Circuits with Measurement-Based Uncomputation (Theorem 4)

This module formalizes Section 3.3 (Theorem 4, `thm:cnotoptimaldepth`) of Isaac H. Kim and
Tuomas Laakkonen, *"Any Clifford+T circuit can be controlled with constant T-depth overhead"*
(`arXiv:2512.24982`): any controlled `n`-qubit CNOT circuit (`n ≥ 1`) is deterministically
implemented using `2 * n - 1` clean ancillas, Toffoli-depth exactly `1`, and Toffoli-count `n`.

## Main results

- `controlled_cnot_depth_one_on_subset`: depth-1 construction acting on any `k`-qubit subset.
- `controlled_cnot_depth_one`: **Theorem 4 (`thm:cnotoptimaldepth`)**.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

section SubsetConstruction

variable {n k : ℕ}

private abbrev totalQubits (n : ℕ) : ℕ := (n + 1) + (2 * n - 1)

private def qCtrl (n : ℕ) : Fin (totalQubits n) :=
  mainEmb (n + 1) (2 * n - 1) 0

private def qTarget (sub : Fin k ↪ Fin n) (i : Fin k) : Fin (totalQubits n) :=
  mainEmb (n + 1) (2 * n - 1) (sub i).succ

/-- Embedding of the `k` measured ancillas into the `2 * n - 1` ancilla register. -/
def measAncEmb (hkn : k ≤ n) : Fin k ↪ Fin (2 * n - 1) :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private def qMeas (hkn : k ≤ n) (i : Fin k) : Fin (totalQubits n) :=
  ancEmb (n + 1) (2 * n - 1) (measAncEmb hkn i)

private def qFan (hkn : k ≤ n) (j : Fin (k - 1)) : Fin (totalQubits n) :=
  ancEmb (n + 1) (2 * n - 1) ⟨k + j.1, by omega⟩

private def qCtrlCopy (hkn : k ≤ n) (i : Fin k) : Fin (totalQubits n) :=
  if h0 : i.1 = 0 then qCtrl n else qFan hkn ⟨i.1 - 1, by omega⟩

private lemma zmod2_eq_zero_of_ne_one {z : ZMod 2} (h : z ≠ 1) : z = 0 := by
  have hz : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  exact (hz z).resolve_right h

private lemma qCtrl_ne_qTarget (sub : Fin k ↪ Fin n) (i : Fin k) : qCtrl n ≠ qTarget sub i := by
  intro h; have := congrArg Fin.val h; simp [qCtrl, qTarget] at this

private lemma qCtrl_ne_qMeas (hkn : k ≤ n) (i : Fin k) : qCtrl n ≠ qMeas hkn i := by
  intro h; have := congrArg Fin.val h; simp [qCtrl, qMeas] at this; omega

private lemma qCtrl_ne_qFan (hkn : k ≤ n) (j : Fin (k - 1)) : qCtrl n ≠ qFan hkn j := by
  intro h; have := congrArg Fin.val h; simp [qCtrl, qFan] at this; omega

private lemma qTarget_ne_qMeas (hkn : k ≤ n) (sub : Fin k ↪ Fin n) (i j : Fin k) :
    qTarget sub i ≠ qMeas hkn j := by
  intro h; have := congrArg Fin.val h; simp [qTarget, qMeas] at this
  have := (sub i).2; omega

private lemma qTarget_ne_qFan (hkn : k ≤ n) (sub : Fin k ↪ Fin n) (i : Fin k) (j : Fin (k - 1)) :
    qTarget sub i ≠ qFan hkn j := by
  intro h; have := congrArg Fin.val h; simp [qTarget, qFan] at this
  have := (sub i).2; omega

private lemma qMeas_ne_qFan (hkn : k ≤ n) (i : Fin k) (j : Fin (k - 1)) :
    qMeas hkn i ≠ qFan hkn j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [qMeas, qFan, ancEmb_val, Nat.add_left_cancel_iff] at hv
  change i.1 = k + j.1 at hv
  have := i.2; omega

private lemma qCtrlCopy_ne_qTarget (hkn : k ≤ n) (sub : Fin k ↪ Fin n) (i j : Fin k) :
    qCtrlCopy hkn i ≠ qTarget sub j := by
  unfold qCtrlCopy; split_ifs
  · exact qCtrl_ne_qTarget sub j
  · exact (qTarget_ne_qFan hkn sub j _).symm

private lemma qCtrlCopy_ne_qMeas (hkn : k ≤ n) (i j : Fin k) :
    qCtrlCopy hkn i ≠ qMeas hkn j := by
  unfold qCtrlCopy; split_ifs
  · exact qCtrl_ne_qMeas hkn j
  · exact (qMeas_ne_qFan hkn j _).symm

private lemma qCtrlCopy_injective (hkn : k ≤ n) : Function.Injective (qCtrlCopy hkn) := by
  intro i j h
  unfold qCtrlCopy at h
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · exact Fin.ext (by omega)
  · simp only [hi, hj, ↓reduceDIte] at h
    exact absurd h (qCtrl_ne_qFan hkn _)
  · simp only [hi, hj, ↓reduceDIte] at h
    exact absurd h.symm (qCtrl_ne_qFan hkn _)
  · simp only [hi, hj, ↓reduceDIte] at h
    have hv := congrArg Fin.val h
    simp only [qFan, ancEmb_val] at hv
    exact Fin.ext (by omega)

private lemma qTarget_injective (sub : Fin k ↪ Fin n) : Function.Injective (qTarget sub) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [qTarget, mainEmb_val, Fin.val_succ, Nat.add_right_cancel_iff] at hv
  exact sub.injective (Fin.ext hv)

private lemma qMeas_injective (hkn : k ≤ n) : Function.Injective (qMeas hkn) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [qMeas, ancEmb_val, measAncEmb, Nat.add_left_cancel_iff] at hv
  exact Fin.ext hv

/-- Fanout CNOT circuit copying `qCtrl` into `qFan 0, ..., qFan (k - 2)`. -/
private noncomputable def fanoutCircuit (hkn : k ≤ n) : Circuit (totalQubits n) :=
  (List.finRange (k - 1)).map fun j ↦ placedCNOT (qCtrl n) (qFan hkn j) (qCtrl_ne_qFan hkn j)

private lemma fanoutCircuit_isOver (hkn : k ≤ n) :
    Circuit.IsOver cnotGateSet (fanoutCircuit hkn) := by
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact placedCNOT_mem_cnot _ _ _

private lemma fanoutCircuit_matrix_apply (hkn : k ≤ n) (y x : Fin (totalQubits n) → Bool) :
    ((fanoutCircuit hkn).matrix : Matrix _ _ ℂ) y x =
      if y = (fun q ↦ if ∃ j : Fin (k - 1), qFan hkn j = q then x q ^^ x (qCtrl n) else x q)
      then 1 else 0 := by
  have haux : ∀ (l : List (Fin (k - 1))), l.Nodup →
      ∀ (y x : Fin (totalQubits n) → Bool),
        (Circuit.matrix (l.map fun j ↦ placedCNOT (qCtrl n) (qFan hkn j) (qCtrl_ne_qFan hkn j)) :
            Matrix _ _ ℂ) y x =
          if y = (fun q ↦ if ∃ j ∈ l, qFan hkn j = q then x q ^^ x (qCtrl n) else x q)
          then 1 else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ y x
      simp [Matrix.one_apply]
    | cons a l ih =>
      intro hnd y x
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul]
      rw [perm_mul_perm_apply _ _ _ _ (ih hlnd) (placedCNOT_matrix_apply _ _ _)]
      congr 1
      have hfn : (fun q ↦ if ∃ j ∈ l, qFan hkn j = q then
            Function.update x (qFan hkn a) (x (qFan hkn a) ^^ x (qCtrl n)) q ^^
              Function.update x (qFan hkn a) (x (qFan hkn a) ^^ x (qCtrl n)) (qCtrl n)
          else Function.update x (qFan hkn a) (x (qFan hkn a) ^^ x (qCtrl n)) q) =
          (fun q ↦ if ∃ j ∈ a :: l, qFan hkn j = q then x q ^^ x (qCtrl n) else x q) := by
        funext q
        rw [Function.update_of_ne (qCtrl_ne_qFan hkn a)]
        by_cases hqa : q = qFan hkn a
        · subst hqa
          have hnotl : ¬∃ j ∈ l, qFan hkn j = qFan hkn a := by
            rintro ⟨j, hjl, hj⟩
            have hv := congrArg Fin.val hj
            simp only [qFan, ancEmb_val, Nat.add_left_cancel_iff] at hv
            exact hanl (Fin.ext hv ▸ hjl)
          rw [ite_eq_right hnotl, Function.update_self, ite_eq_left ⟨a, List.mem_cons_self, rfl⟩]
        · rw [Function.update_of_ne hqa]
          have hiff : (∃ j ∈ l, qFan hkn j = q) ↔ (∃ j ∈ a :: l, qFan hkn j = q) := by
            constructor
            · rintro ⟨j, hjl, rfl⟩; exact ⟨j, List.mem_cons_of_mem _ hjl, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              rcases List.mem_cons.mp hj with rfl | hjl
              · exact absurd rfl hqa
              · exact ⟨j, hjl, rfl⟩
          exact if_congr hiff rfl rfl
      rw [hfn]
  rw [fanoutCircuit, haux (List.finRange (k - 1)) (List.nodup_finRange _)]
  congr 2
  funext q
  exact if_congr (by simp) rfl rfl

/-- Explicit CNOT circuit `U_D` computing `|x, y⟩ ↦ |x, y + D *ᵥ x⟩` from `qTarget` into `qMeas`
for any `k × k` binary matrix `D`. -/
private noncomputable def uDCircuit (hkn : k ≤ n) (sub : Fin k ↪ Fin n)
    (D : Matrix (Fin k) (Fin k) (ZMod 2)) : Circuit (totalQubits n) :=
  ((List.finRange k).map fun i ↦
    ((List.finRange k).filter fun j ↦ decide (D i j = 1)).map fun j ↦
      placedCNOT (qTarget sub j) (qMeas hkn i) (qTarget_ne_qMeas hkn sub j i)).flatten

private lemma uDCircuit_isOver (hkn : k ≤ n) (sub : Fin k ↪ Fin n)
    (D : Matrix (Fin k) (Fin k) (ZMod 2)) :
    Circuit.IsOver cnotGateSet (uDCircuit hkn sub D) := by
  intro g hg
  obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hgL
  exact placedCNOT_mem_cnot _ _ _

private lemma uDCircuit_matrix_apply (hkn : k ≤ n) (sub : Fin k ↪ Fin n)
    (D : Matrix (Fin k) (Fin k) (ZMod 2))
    (y x : Fin (totalQubits n) → Bool) :
    ((uDCircuit hkn sub D).matrix : Matrix _ _ ℂ) y x =
      if y = (fun q ↦
        if h : ∃ i : Fin k, qMeas hkn i = q then
          let i := Classical.choose h
          boolToZMod2.symm (boolToZMod2 (x q) + (D *ᵥ fun j ↦ boolToZMod2 (x (qTarget sub j))) i)
        else x q) then 1 else 0 := by
  -- Single-row CNOT loop for row `i` XORs `∑_{j ∈ l} D i j * x (qTarget sub j)` into `qMeas i`.
  have hrow : ∀ (i : Fin k) (l : List (Fin k)) (y x : Fin (totalQubits n) → Bool),
      (Circuit.matrix ((l.filter fun j ↦ decide (D i j = 1)).map fun j ↦
          placedCNOT (qTarget sub j) (qMeas hkn i) (qTarget_ne_qMeas hkn sub j i)) :
          Matrix _ _ ℂ) y x =
        if y = Function.update x (qMeas hkn i)
          (boolToZMod2.symm (boolToZMod2 (x (qMeas hkn i)) +
            (l.map fun j ↦ D i j * boolToZMod2 (x (qTarget sub j))).sum))
        then 1 else 0 := by
    intro i l
    induction l with
    | nil =>
      intro y x
      simp [Matrix.one_apply]
    | cons j l ih =>
      intro y x
      rw [List.filter_cons]
      by_cases h1 : D i j = 1
      · simp only [decide_eq_true h1, ↓reduceIte, List.map_cons, Circuit.matrix_cons,
          Submonoid.coe_mul]
        rw [perm_mul_perm_apply _ _ _ _ ih (placedCNOT_matrix_apply _ _ _)]
        congr 2
        funext q
        by_cases hqi : q = qMeas hkn i
        · subst hqi
          simp only [Function.update_self]
          have hne_all : ∀ j' : Fin k, qTarget sub j' ≠ qMeas hkn i :=
            fun j' ↦ qTarget_ne_qMeas hkn sub j' i
          have hmap : l.map (fun j' ↦ D i j' * boolToZMod2
              (Function.update x (qMeas hkn i) (x (qMeas hkn i) ^^ x (qTarget sub j))
                (qTarget sub j'))) =
              l.map (fun j' ↦ D i j' * boolToZMod2 (x (qTarget sub j'))) := by
            refine List.map_congr_left fun j' _ ↦ ?_
            rw [Function.update_of_ne (hne_all j')]
          rw [hmap, boolToZMod2_xor, h1, one_mul]
          simp only [List.sum_cons, add_assoc]
        · simp [Function.update_of_ne hqi]
      · have h0 : D i j = 0 := zmod2_eq_zero_of_ne_one h1
        rw [ite_eq_right (by simp [h1])]
        simp only [List.map_cons, List.sum_cons, h0, zero_mul, zero_add]
        exact ih y x
  -- Induction over distinct rows `rows : List (Fin k)`.
  have hrows : ∀ (rows : List (Fin k)), rows.Nodup →
      ∀ (y x : Fin (totalQubits n) → Bool),
        (Circuit.matrix ((rows.map fun i ↦
          ((List.finRange k).filter fun j ↦ decide (D i j = 1)).map fun j ↦
            placedCNOT (qTarget sub j) (qMeas hkn i)
              (qTarget_ne_qMeas hkn sub j i)).flatten) : Matrix _ _ ℂ) y x =
          if y = (fun q ↦
            if h : ∃ i ∈ rows, qMeas hkn i = q then
              let i := Classical.choose h
              boolToZMod2.symm (boolToZMod2 (x q) +
                (D *ᵥ fun j ↦ boolToZMod2 (x (qTarget sub j))) i)
            else x q) then 1 else 0 := by
    intro rows
    induction rows with
    | nil =>
      intro _ y x
      simp [Matrix.one_apply]
    | cons a rows ih =>
      intro hnd y x
      obtain ⟨hanr, hrnd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.flatten_cons, Circuit.matrix_append, Submonoid.coe_mul]
      rw [perm_mul_perm_apply _ _ _ _ (ih hrnd) (hrow a (List.finRange k))]
      congr 2
      have hsum_eq : ∀ (x' : Fin (totalQubits n) → Bool) (i : Fin k),
          ((List.finRange k).map fun j ↦ D i j * boolToZMod2 (x' (qTarget sub j))).sum =
            (D *ᵥ fun j ↦ boolToZMod2 (x' (qTarget sub j))) i := by
        intro x' i
        rw [Matrix.mulVec, dotProduct, ← Fin.sum_univ_def]
      funext q
      by_cases hqa : q = qMeas hkn a
      · subst hqa
        have hnotr : ¬∃ i ∈ rows, qMeas hkn i = qMeas hkn a := by
          rintro ⟨i, hir, hi⟩; exact hanr (qMeas_injective hkn hi ▸ hir)
        have hmem : ∃ i ∈ a :: rows, qMeas hkn i = qMeas hkn a := ⟨a, List.mem_cons_self, rfl⟩
        rw [dite_eq_right hnotr, Function.update_self, dite_eq_left hmem, hsum_eq]
        have hch : Classical.choose hmem = a := qMeas_injective hkn (Classical.choose_spec hmem).2
        rw [hch]
      · have hiff : (∃ i ∈ rows, qMeas hkn i = q) ↔ (∃ i ∈ a :: rows, qMeas hkn i = q) := by
          constructor
          · rintro ⟨i, hir, rfl⟩; exact ⟨i, List.mem_cons_of_mem _ hir, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            rcases List.mem_cons.mp hi with rfl | hir
            · exact absurd rfl hqa
            · exact ⟨i, hir, rfl⟩
        by_cases hqr : ∃ i ∈ rows, qMeas hkn i = q
        · have hqr' : ∃ i ∈ a :: rows, qMeas hkn i = q := hiff.mp hqr
          rw [dite_eq_left hqr, dite_eq_left hqr', Function.update_of_ne hqa]
          have hch : Classical.choose hqr = Classical.choose hqr' :=
            qMeas_injective hkn
              ((Classical.choose_spec hqr).2.trans (Classical.choose_spec hqr').2.symm)
          rw [hch]
          have hfn_eq : (fun j ↦ boolToZMod2 (Function.update x (qMeas hkn a)
              (boolToZMod2.symm (boolToZMod2 (x (qMeas hkn a)) +
                ((List.finRange k).map fun j ↦ D a j * boolToZMod2 (x (qTarget sub j))).sum))
              (qTarget sub j))) =
              (fun j ↦ boolToZMod2 (x (qTarget sub j))) :=
            funext fun j ↦ by rw [Function.update_of_ne (qTarget_ne_qMeas hkn sub j a)]
          simp only [hfn_eq]
        · rw [dite_eq_right hqr, dite_eq_right (mt hiff.mpr hqr), Function.update_of_ne hqa]
  rw [uDCircuit, hrows (List.finRange k) (List.nodup_finRange k)]
  congr 2
  funext q
  have hiff : (∃ i ∈ List.finRange k, qMeas hkn i = q) ↔ (∃ i : Fin k, qMeas hkn i = q) := by simp
  by_cases h : ∃ i : Fin k, qMeas hkn i = q
  · have h' : ∃ i ∈ List.finRange k, qMeas hkn i = q := hiff.mpr h
    rw [dite_eq_left h', dite_eq_left h]
    have hch : Classical.choose h' = Classical.choose h :=
      qMeas_injective hkn ((Classical.choose_spec h').2.trans (Classical.choose_spec h).symm)
    rw [hch]
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]

/-- Depth-1 layer of `k` parallel Toffoli gates on `(qCtrlCopy i, qMeas i, qTarget i)`. -/
private noncomputable def parToffoliCircuit (hkn : k ≤ n) (sub : Fin k ↪ Fin n) :
    Circuit (totalQubits n) :=
  (List.finRange k).map fun i ↦
    placedToffoli (qCtrlCopy hkn i) (qMeas hkn i) (qTarget sub i)
      (qCtrlCopy_ne_qMeas hkn i i) (qCtrlCopy_ne_qTarget hkn sub i i)
      (qTarget_ne_qMeas hkn sub i i).symm

private lemma parToffoliCircuit_isOver (hkn : k ≤ n) (sub : Fin k ↪ Fin n) :
    Circuit.IsOver cliffordToffoliGateSet (parToffoliCircuit hkn sub) := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  exact placedToffoli_mem_cliffordToffoli _ _ _ _ _ _

private lemma parToffoliCircuit_toffoliCount (hkn : k ≤ n) (sub : Fin k ↪ Fin n) :
    toffoliCount (parToffoliCircuit hkn sub) = k := by
  have haux : ∀ (l : List (Fin k)),
      toffoliCount (l.map fun i ↦
        placedToffoli (qCtrlCopy hkn i) (qMeas hkn i) (qTarget sub i)
          (qCtrlCopy_ne_qMeas hkn i i) (qCtrlCopy_ne_qTarget hkn sub i i)
          (qTarget_ne_qMeas hkn sub i i).symm) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      classical
      rw [List.map_cons, toffoliCount_cons, ite_eq_left (placedToffoli_mem_toffoliOnly _ _ _ _ _ _),
        List.length_cons, Nat.add_comm]
      exact congrArg (· + 1) ih
  rw [parToffoliCircuit, haux, List.length_finRange]

private lemma parToffoliCircuit_toffoliDepth (hk1 : 1 ≤ k) (hkn : k ≤ n) (sub : Fin k ↪ Fin n) :
    toffoliDepth (parToffoliCircuit hkn sub) = 1 := by
  have hle : toffoliDepth (parToffoliCircuit hkn sub) ≤ 1 := by
    refine gateDepth_of_disjoint_wires toffoliOnlySet (parToffoliCircuit hkn sub) ?_
    unfold parToffoliCircuit
    rw [List.pairwise_map]
    refine (List.nodup_finRange k).imp ?_
    intro i j hij a b
    fin_cases a <;> fin_cases b
    · exact fun h ↦ hij (qCtrlCopy_injective hkn h)
    · exact qCtrlCopy_ne_qMeas hkn i j
    · exact qCtrlCopy_ne_qTarget hkn sub i j
    · exact (qCtrlCopy_ne_qMeas hkn j i).symm
    · exact fun h ↦ hij (qMeas_injective hkn h)
    · exact (qTarget_ne_qMeas hkn sub j i).symm
    · exact (qCtrlCopy_ne_qTarget hkn sub j i).symm
    · exact qTarget_ne_qMeas hkn sub i j
    · exact fun h ↦ hij (qTarget_injective sub h)
  have hge : 1 ≤ toffoliDepth (parToffoliCircuit hkn sub) := by
    let i0 : Fin k := ⟨0, hk1⟩
    have hmem : placedToffoli (qCtrlCopy hkn i0) (qMeas hkn i0) (qTarget sub i0)
        (qCtrlCopy_ne_qMeas hkn i0 i0) (qCtrlCopy_ne_qTarget hkn sub i0 i0)
        (qTarget_ne_qMeas hkn sub i0 i0).symm ∈ parToffoliCircuit hkn sub :=
      List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩
    exact one_le_toffoliDepth_of_mem hmem (placedToffoli_mem_toffoliOnly _ _ _ _ _ _)
      (exists_wire_placedToffoli_target _ _ _ _ _ _)
  omega

private lemma parToffoliCircuit_matrix_apply (hkn : k ≤ n) (sub : Fin k ↪ Fin n)
    (y x : Fin (totalQubits n) → Bool) :
    ((parToffoliCircuit hkn sub).matrix : Matrix _ _ ℂ) y x =
      if y = (fun q ↦
        if h : ∃ i : Fin k, qTarget sub i = q then
          let i := Classical.choose h
          x q ^^ (x (qCtrlCopy hkn i) && x (qMeas hkn i))
        else x q) then 1 else 0 := by
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      ∀ (y x : Fin (totalQubits n) → Bool),
        (Circuit.matrix (l.map fun i ↦
          placedToffoli (qCtrlCopy hkn i) (qMeas hkn i) (qTarget sub i)
            (qCtrlCopy_ne_qMeas hkn i i) (qCtrlCopy_ne_qTarget hkn sub i i)
            (qTarget_ne_qMeas hkn sub i i).symm) : Matrix _ _ ℂ) y x =
          if y = (fun q ↦
            if h : ∃ i ∈ l, qTarget sub i = q then
              let i := Classical.choose h
              x q ^^ (x (qCtrlCopy hkn i) && x (qMeas hkn i))
            else x q) then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _ y x; simp [Matrix.one_apply]
    | cons a l ih =>
      intro hnd y x
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul]
      rw [perm_mul_perm_apply _ _ _ _ (ih hlnd) (placedToffoli_matrix_apply _ _ _ _ _ _)]
      congr 2
      funext q
      by_cases hqa : q = qTarget sub a
      · subst hqa
        have hnotl : ¬∃ i ∈ l, qTarget sub i = qTarget sub a := by
          rintro ⟨i, hil, hi⟩; exact hanl (qTarget_injective sub hi ▸ hil)
        have hmem : ∃ i ∈ a :: l, qTarget sub i = qTarget sub a := ⟨a, List.mem_cons_self, rfl⟩
        rw [dite_eq_right hnotl, Function.update_self, dite_eq_left hmem]
        have hch : Classical.choose hmem = a := qTarget_injective sub (Classical.choose_spec hmem).2
        rw [hch]
      · have hiff : (∃ i ∈ l, qTarget sub i = q) ↔ (∃ i ∈ a :: l, qTarget sub i = q) := by
          constructor
          · rintro ⟨i, hil, rfl⟩; exact ⟨i, List.mem_cons_of_mem _ hil, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            rcases List.mem_cons.mp hi with rfl | hil
            · exact absurd rfl hqa
            · exact ⟨i, hil, rfl⟩
        by_cases hql : ∃ i ∈ l, qTarget sub i = q
        · have hql' : ∃ i ∈ a :: l, qTarget sub i = q := hiff.mp hql
          rw [dite_eq_left hql, dite_eq_left hql', Function.update_of_ne hqa]
          have hch : Classical.choose hql = Classical.choose hql' :=
            qTarget_injective sub
              ((Classical.choose_spec hql).2.trans (Classical.choose_spec hql').2.symm)
          dsimp only
          rw [hch, Function.update_of_ne (qCtrlCopy_ne_qTarget hkn sub _ a),
            Function.update_of_ne (qTarget_ne_qMeas hkn sub a _).symm]
        · rw [dite_eq_right hql, dite_eq_right (mt hiff.mpr hql), Function.update_of_ne hqa]
  rw [parToffoliCircuit, haux (List.finRange k) (List.nodup_finRange k)]
  congr 2
  funext q
  have hiff : (∃ i ∈ List.finRange k, qTarget sub i = q) ↔ (∃ i : Fin k, qTarget sub i = q) := by
    simp
  by_cases h : ∃ i : Fin k, qTarget sub i = q
  · have h' : ∃ i ∈ List.finRange k, qTarget sub i = q := hiff.mpr h
    rw [dite_eq_left h', dite_eq_left h]
    have hch : Classical.choose h' = Classical.choose h :=
      qTarget_injective sub ((Classical.choose_spec h').2.trans (Classical.choose_spec h).symm)
    rw [hch]
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]

/-- Outcome-conditioned parallel `Z` and `CZ` phase correction + ancilla reset Clifford circuit. -/
private noncomputable def zLayer (sub : Fin k ↪ Fin n) (u : Fin k → ZMod 2) :
    Circuit (totalQubits n) :=
  (((List.finRange k).filter fun i ↦ decide (u i = 1)).map fun i ↦
    circuitZ (qTarget sub i)).flatten

private noncomputable def czLayer (hkn : k ≤ n) (sub : Fin k ↪ Fin n) (v : Fin k → ZMod 2) :
    Circuit (totalQubits n) :=
  (((List.finRange k).filter fun i ↦ decide (v i = 1)).map fun i ↦
    circuitCZ (qCtrlCopy hkn i) (qTarget sub i) (qCtrlCopy_ne_qTarget hkn sub i i)).flatten

private noncomputable def resetMeasLayer (hkn : k ≤ n) (μ : Fin k → Bool) :
    Circuit (totalQubits n) :=
  (((List.finRange k).filter fun i ↦ μ i).map fun i ↦ circuitX (qMeas hkn i)).flatten

private lemma zLayer_isOver (sub : Fin k ↪ Fin n) (u : Fin k → ZMod 2) :
    Circuit.IsOver cliffordGateSet (zLayer sub u) := by
  intro g hg
  obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
  exact circuitZ_isOver _ g hgL

private lemma czLayer_isOver (hkn : k ≤ n) (sub : Fin k ↪ Fin n) (v : Fin k → ZMod 2) :
    Circuit.IsOver cliffordGateSet (czLayer hkn sub v) := by
  intro g hg
  obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
  exact circuitCZ_isOver _ _ _ g hgL

private lemma resetMeasLayer_isOver (hkn : k ≤ n) (μ : Fin k → Bool) :
    Circuit.IsOver cliffordGateSet (resetMeasLayer hkn μ) := by
  intro g hg
  obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
  exact circuitX_isOver _ g hgL

private lemma zLayer_matrix_apply (sub : Fin k ↪ Fin n) (u : Fin k → ZMod 2)
    (y x : Fin (totalQubits n) → Bool) :
    ((zLayer sub u).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        (-1 : ℂ) ^ (∑ i : Fin k, u i * boolToZMod2 (x (qTarget sub i))).val
      else 0 := by
  have haux : ∀ (l : List (Fin k)) (y x : Fin (totalQubits n) → Bool),
      (Circuit.matrix (((l.filter fun i ↦ decide (u i = 1)).map fun i ↦
          circuitZ (qTarget sub i)).flatten) : Matrix _ _ ℂ) y x =
        if y = x then
          (-1 : ℂ) ^ (l.map fun i ↦ u i * boolToZMod2 (x (qTarget sub i))).sum.val
        else 0 := by
    intro l
    induction l with
    | nil => intro y x; simp [Matrix.one_apply]
    | cons a l ih =>
      intro y x
      rw [List.filter_cons]
      by_cases h1 : u a = 1
      · simp only [decide_eq_true h1, ↓reduceIte, List.map_cons, List.flatten_cons,
          Circuit.matrix_append, Submonoid.coe_mul]
        rw [diag_mul_diag_apply _ _ _ _ ih (circuitZ_matrix_apply _)]
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte, List.sum_cons, zmod2_neg_one_pow_add,
            h1, one_mul, neg_one_pow_bool_val, mul_comm]
        · simp [hyx]
      · have h0 : u a = 0 := zmod2_eq_zero_of_ne_one h1
        rw [ite_eq_right (by simp [h1])]
        simp only [List.map_cons, List.sum_cons, h0, zero_mul, zero_add]
        exact ih y x
  rw [zLayer, haux (List.finRange k), ← Fin.sum_univ_def]

private lemma czLayer_matrix_apply (hkn : k ≤ n) (sub : Fin k ↪ Fin n) (v : Fin k → ZMod 2)
    (y x : Fin (totalQubits n) → Bool) :
    ((czLayer hkn sub v).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        (-1 : ℂ) ^ (∑ i : Fin k, v i * (boolToZMod2 (x (qCtrlCopy hkn i)) *
          boolToZMod2 (x (qTarget sub i)))).val
      else 0 := by
  have haux : ∀ (l : List (Fin k)) (y x : Fin (totalQubits n) → Bool),
      (Circuit.matrix (((l.filter fun i ↦ decide (v i = 1)).map fun i ↦
          circuitCZ (qCtrlCopy hkn i) (qTarget sub i)
            (qCtrlCopy_ne_qTarget hkn sub i i)).flatten) : Matrix _ _ ℂ) y x =
        if y = x then
          (-1 : ℂ) ^ (l.map fun i ↦ v i * (boolToZMod2 (x (qCtrlCopy hkn i)) *
            boolToZMod2 (x (qTarget sub i)))).sum.val
        else 0 := by
    intro l
    induction l with
    | nil => intro y x; simp [Matrix.one_apply]
    | cons a l ih =>
      intro y x
      rw [List.filter_cons]
      by_cases h1 : v a = 1
      · simp only [decide_eq_true h1, ↓reduceIte, List.map_cons, List.flatten_cons,
          Circuit.matrix_append, Submonoid.coe_mul]
        rw [diag_mul_diag_apply _ _ _ _ ih (circuitCZ_matrix_apply _ _ _)]
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte, List.sum_cons, zmod2_neg_one_pow_add,
            h1, one_mul, neg_one_pow_bool_and, mul_comm]
        · simp [hyx]
      · have h0 : v a = 0 := zmod2_eq_zero_of_ne_one h1
        rw [ite_eq_right (by simp [h1])]
        simp only [List.map_cons, List.sum_cons, h0, zero_mul, zero_add]
        exact ih y x
  rw [czLayer, haux (List.finRange k), ← Fin.sum_univ_def]

private lemma resetMeasLayer_matrix_apply (hkn : k ≤ n) (μ : Fin k → Bool)
    (y x : Fin (totalQubits n) → Bool) :
    ((resetMeasLayer hkn μ).matrix : Matrix _ _ ℂ) y x =
      if y = (fun q ↦ if h : ∃ i : Fin k, qMeas hkn i = q then x q ^^ μ (Classical.choose h)
        else x q) then 1 else 0 := by
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      ∀ (y x : Fin (totalQubits n) → Bool),
        (Circuit.matrix (((l.filter fun i ↦ μ i).map fun i ↦
            circuitX (qMeas hkn i)).flatten) : Matrix _ _ ℂ) y x =
          if y = (fun q ↦ if h : ∃ i ∈ l, qMeas hkn i = q then x q ^^ μ (Classical.choose h)
            else x q) then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _ y x; simp [Matrix.one_apply]
    | cons a l ih =>
      intro hnd y x
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      cases hμa : μ a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih hlnd]
        congr 2
        funext q
        by_cases hqa : q = qMeas hkn a
        · subst hqa
          have hnotl : ¬∃ i ∈ l, qMeas hkn i = qMeas hkn a := by
            rintro ⟨i, hil, hi⟩; exact hanl (qMeas_injective hkn hi ▸ hil)
          have hmem : ∃ i ∈ a :: l, qMeas hkn i = qMeas hkn a := ⟨a, List.mem_cons_self, rfl⟩
          rw [dite_eq_right hnotl, dite_eq_left hmem]
          have hch : Classical.choose hmem = a := qMeas_injective hkn (Classical.choose_spec hmem).2
          rw [hch, hμa]; cases x (qMeas hkn a) <;> rfl
        · have hiff : (∃ i ∈ l, qMeas hkn i = q) ↔ (∃ i ∈ a :: l, qMeas hkn i = q) := by
            constructor
            · rintro ⟨i, hil, rfl⟩; exact ⟨i, List.mem_cons_of_mem _ hil, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              rcases List.mem_cons.mp hi with rfl | hil
              · exact absurd rfl hqa
              · exact ⟨i, hil, rfl⟩
          by_cases hql : ∃ i ∈ l, qMeas hkn i = q
          · have hql' := hiff.mp hql
            rw [dite_eq_left hql, dite_eq_left hql']
            have hch : Classical.choose hql = Classical.choose hql' :=
              qMeas_injective hkn
                ((Classical.choose_spec hql).2.trans (Classical.choose_spec hql').2.symm)
            rw [hch]
          · rw [dite_eq_right hql, dite_eq_right (mt hiff.mpr hql)]
      · simp only [↓reduceIte, List.map_cons, List.flatten_cons, Circuit.matrix_append,
          Submonoid.coe_mul]
        rw [perm_mul_perm_apply _ _ _ _ (ih hlnd) (circuitX_matrix_apply _)]
        congr 2
        funext q
        by_cases hqa : q = qMeas hkn a
        · subst hqa
          have hnotl : ¬∃ i ∈ l, qMeas hkn i = qMeas hkn a := by
            rintro ⟨i, hil, hi⟩; exact hanl (qMeas_injective hkn hi ▸ hil)
          have hmem : ∃ i ∈ a :: l, qMeas hkn i = qMeas hkn a := ⟨a, List.mem_cons_self, rfl⟩
          rw [dite_eq_right hnotl, Function.update_self, dite_eq_left hmem]
          have hch : Classical.choose hmem = a := qMeas_injective hkn (Classical.choose_spec hmem).2
          rw [hch, hμa]; cases x (qMeas hkn a) <;> rfl
        · have hiff : (∃ i ∈ l, qMeas hkn i = q) ↔ (∃ i ∈ a :: l, qMeas hkn i = q) := by
            constructor
            · rintro ⟨i, hil, rfl⟩; exact ⟨i, List.mem_cons_of_mem _ hil, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              rcases List.mem_cons.mp hi with rfl | hil
              · exact absurd rfl hqa
              · exact ⟨i, hil, rfl⟩
          by_cases hql : ∃ i ∈ l, qMeas hkn i = q
          · have hql' := hiff.mp hql
            rw [dite_eq_left hql, dite_eq_left hql', Function.update_of_ne hqa]
            have hch : Classical.choose hql = Classical.choose hql' :=
              qMeas_injective hkn
                ((Classical.choose_spec hql).2.trans (Classical.choose_spec hql').2.symm)
            rw [hch]
          · rw [dite_eq_right hql, dite_eq_right (mt hiff.mpr hql), Function.update_of_ne hqa]
  rw [resetMeasLayer, haux (List.finRange k) (List.nodup_finRange k)]
  congr 2
  funext q
  have hiff : (∃ i ∈ List.finRange k, qMeas hkn i = q) ↔ (∃ i : Fin k, qMeas hkn i = q) := by simp
  by_cases h : ∃ i : Fin k, qMeas hkn i = q
  · have h' := hiff.mpr h
    rw [dite_eq_left h', dite_eq_left h]
    have hch : Classical.choose h' = Classical.choose h :=
      qMeas_injective hkn ((Classical.choose_spec h').2.trans (Classical.choose_spec h).symm)
    rw [hch]
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]

/-- Master depth-1 measurement-assisted construction for `c(place sub (cnotUnitary B))` acting on
a `k`-qubit subset (`1 ≤ k ≤ n`) inside `n + 1` main qubits using `2 * n - 1` clean ancillas. -/
theorem controlled_cnot_depth_one_on_subset (hk1 : 1 ≤ k) (hkn : k ≤ n) (sub : Fin k ↪ Fin n)
    (B : GL (Fin k) (ZMod 2)) :
    ∃ (pre : Circuit ((n + 1) + (2 * n - 1)))
      (corr : (Fin k → Bool) → Circuit ((n + 1) + (2 * n - 1))),
      Circuit.IsOver cliffordToffoliGateSet pre ∧
      ImplementsWithXMeasurement (measAncEmb hkn) pre corr
        (controlledUnitary (place sub (cnotUnitary B))) ∧
      toffoliDepth pre = 1 ∧
      toffoliCount pre = k := by
  let D : Matrix (Fin k) (Fin k) (ZMod 2) := B.val + 1
  let pre : Circuit (totalQubits n) :=
    fanoutCircuit hkn ++ uDCircuit hkn sub D ++ parToffoliCircuit hkn sub
  let corr : (Fin k → Bool) → Circuit (totalQubits n) := fun μ ↦
    let μv : Fin k → ZMod 2 := vecBoolToZMod2 μ
    let u : Fin k → ZMod 2 := D.transpose *ᵥ μv
    let v : Fin k → ZMod 2 := (B.val + B.inv).transpose *ᵥ μv
    zLayer sub u ++ czLayer hkn sub v ++ resetMeasLayer hkn μ ++ fanoutCircuit hkn
  have hdisj : Disjoint cnotGateSet toffoliOnlySet := disjoint_cnot_toffoliOnly
  have hfan_ct : Circuit.IsOver cliffordToffoliGateSet (fanoutCircuit hkn) :=
    isOver_mono (cnotGateSet_subset_clifford.trans cliffordGateSet_subset_cliffordToffoli)
      (fanoutCircuit_isOver hkn)
  have huD_ct : Circuit.IsOver cliffordToffoliGateSet (uDCircuit hkn sub D) :=
    isOver_mono (cnotGateSet_subset_clifford.trans cliffordGateSet_subset_cliffordToffoli)
      (uDCircuit_isOver hkn sub D)
  refine ⟨pre, corr,
    isOver_append (isOver_append hfan_ct huD_ct) (parToffoliCircuit_isOver hkn sub),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro μ
    exact isOver_append (isOver_append (isOver_append (zLayer_isOver sub _)
      (czLayer_isOver hkn sub _)) (resetMeasLayer_isOver hkn μ))
      (isOver_mono cnotGateSet_subset_clifford (fanoutCircuit_isOver hkn))
  · intro μ z x
    -- Define the exact intermediate basis states along the circuit for input `padZero x`.
    let a : Bool := x 0
    let xsub : Fin k → ZMod 2 := fun i ↦ boolToZMod2 (x (sub i).succ)
    let ysub : Fin k → ZMod 2 := if a then B.val *ᵥ xsub else xsub
    let dx : Fin k → ZMod 2 := D *ᵥ xsub
    let xOut : Fin (n + 1) → Bool := fun p ↦
      if h : ∃ i : Fin k, (sub i).succ = p then boolToZMod2.symm (ysub (Classical.choose h))
      else x p
    -- State after `pre` on `padZero x`: main = `xOut`, `qMeas i = dx i`, `qFan j = a`, rest
    -- `false`.
    let sPre : Fin (totalQubits n) → Bool := fun q ↦
      if h : ∃ i : Fin k, qMeas hkn i = q then boolToZMod2.symm (dx (Classical.choose h))
      else if ∃ j : Fin (k - 1), qFan hkn j = q then a
      else padZero (a := 2 * n - 1) xOut q
    -- State after `hadamardLayer` + `projBasis μ`: identical to `sPre`, except `qMeas i = μ i`.
    let sMid : Fin (totalQubits n) → Bool := fun q ↦
      if h : ∃ i : Fin k, qMeas hkn i = q then μ (Classical.choose h)
      else sPre q
    -- Helper evaluations of `sPre` and `sMid`.
    have hsPre_ctrl : sPre (qCtrl n) = a := by
      have h1 : ¬∃ i : Fin k, qMeas hkn i = qCtrl n := fun ⟨i, h⟩ ↦ qCtrl_ne_qMeas hkn i h.symm
      have h2 : ¬∃ j : Fin (k - 1), qFan hkn j = qCtrl n :=
        fun ⟨j, h⟩ ↦ qCtrl_ne_qFan hkn j h.symm
      have h3 : ¬∃ i : Fin k, (sub i).succ = (0 : Fin (n + 1)) :=
        fun ⟨i, h⟩ ↦ Fin.succ_ne_zero _ h
      dsimp only [sPre]
      rw [dite_eq_right h1, ite_eq_right h2]
      simp only [qCtrl, padZero_main, xOut, dite_eq_right h3, a]
    have hsPre_fan (j : Fin (k - 1)) : sPre (qFan hkn j) = a := by
      have h1 : ¬∃ i : Fin k, qMeas hkn i = qFan hkn j := fun ⟨i, h⟩ ↦ qMeas_ne_qFan hkn i j h
      simp [sPre, h1]
    have hsPre_ctrlCopy (i : Fin k) : sPre (qCtrlCopy hkn i) = a := by
      unfold qCtrlCopy; split_ifs
      · exact hsPre_ctrl
      · exact hsPre_fan _
    have hsPre_target (i : Fin k) : sPre (qTarget sub i) = boolToZMod2.symm (ysub i) := by
      have h1 : ¬∃ j : Fin k, qMeas hkn j = qTarget sub i :=
        fun ⟨j, h⟩ ↦ qTarget_ne_qMeas hkn sub i j h.symm
      have h2 : ¬∃ j : Fin (k - 1), qFan hkn j = qTarget sub i :=
        fun ⟨j, h⟩ ↦ qTarget_ne_qFan hkn sub i j h.symm
      have h3 : ∃ j : Fin k, (sub j).succ = (sub i).succ := ⟨i, rfl⟩
      dsimp only [sPre]
      rw [dite_eq_right h1, ite_eq_right h2]
      simp only [qTarget, padZero_main, xOut, dite_eq_left h3]
      have hch : Classical.choose h3 = i :=
        sub.injective (Fin.succ_injective _ (Classical.choose_spec h3))
      rw [hch]
    have hsPre_meas (i : Fin k) : sPre (qMeas hkn i) = boolToZMod2.symm (dx i) := by
      have h1 : ∃ j : Fin k, qMeas hkn j = qMeas hkn i := ⟨i, rfl⟩
      simp only [sPre, dite_eq_left h1]
      have hch : Classical.choose h1 = i := qMeas_injective hkn (Classical.choose_spec h1)
      rw [hch]
    have hsMid_ctrlCopy (i : Fin k) : sMid (qCtrlCopy hkn i) = a := by
      have h1 : ¬∃ j : Fin k, qMeas hkn j = qCtrlCopy hkn i :=
        fun ⟨j, h⟩ ↦ qCtrlCopy_ne_qMeas hkn i j h.symm
      simp [sMid, h1, hsPre_ctrlCopy]
    have hsMid_target (i : Fin k) : sMid (qTarget sub i) = boolToZMod2.symm (ysub i) := by
      have h1 : ¬∃ j : Fin k, qMeas hkn j = qTarget sub i :=
        fun ⟨j, h⟩ ↦ qTarget_ne_qMeas hkn sub i j h.symm
      simp [sMid, h1, hsPre_target]
    have hsMid_meas (i : Fin k) : sMid (qMeas hkn i) = μ i := by
      have h1 : ∃ j : Fin k, qMeas hkn j = qMeas hkn i := ⟨i, rfl⟩
      simp only [sMid, dite_eq_left h1]
      have hch : Classical.choose h1 = i := qMeas_injective hkn (Classical.choose_spec h1)
      rw [hch]
    -- Step 1: `pre.matrix.1 w (padZero x) = if w = sPre then 1 else 0`.
    have hpre_act : ∀ w : Fin (totalQubits n) → Bool,
        pre.matrix.1 w (padZero x) = if w = sPre then 1 else 0 := by
      intro w
      simp only [pre, Circuit.matrix_append, Submonoid.coe_mul]
      rw [perm_mul_perm_apply _ _ _ _ (parToffoliCircuit_matrix_apply hkn sub)
        (perm_mul_perm_apply _ _ _ _ (uDCircuit_matrix_apply hkn sub D)
          (fanoutCircuit_matrix_apply hkn))]
      congr 2
      -- Let `s1` = after fanout, `s2` = after `uD`, verify `f_parToffoli s2 = sPre`.
      let s1 : Fin (totalQubits n) → Bool := fun q ↦
        if ∃ j : Fin (k - 1), qFan hkn j = q then padZero (a := 2 * n - 1) x q ^^
          padZero (a := 2 * n - 1) x (qCtrl n) else padZero (a := 2 * n - 1) x q
      let s2 : Fin (totalQubits n) → Bool := fun q ↦
        if h : ∃ i : Fin k, qMeas hkn i = q then
          boolToZMod2.symm (boolToZMod2 (s1 q) + (D *ᵥ fun j ↦ boolToZMod2 (s1 (qTarget sub j)))
            (Classical.choose h))
        else s1 q
      have hs1_ctrl : s1 (qCtrl n) = a := by
        have hno : ¬∃ j : Fin (k - 1), qFan hkn j = qCtrl n :=
          fun ⟨j, h⟩ ↦ qCtrl_ne_qFan hkn j h.symm
        dsimp only [s1]; rw [ite_eq_right hno]; simp [qCtrl, padZero_main, a]
      have hs1_target (j : Fin k) : s1 (qTarget sub j) = x (sub j).succ := by
        have hno : ¬∃ l : Fin (k - 1), qFan hkn l = qTarget sub j :=
          fun ⟨l, h⟩ ↦ qTarget_ne_qFan hkn sub j l h.symm
        dsimp only [s1]; rw [ite_eq_right hno]; simp [qTarget, padZero_main]
      have hs1_meas (i : Fin k) : s1 (qMeas hkn i) = false := by
        have hno : ¬∃ l : Fin (k - 1), qFan hkn l = qMeas hkn i :=
          fun ⟨l, h⟩ ↦ qMeas_ne_qFan hkn i l h.symm
        dsimp only [s1]; rw [ite_eq_right hno]; simp [qMeas, padZero_anc]
      have hs1_fan (j : Fin (k - 1)) : s1 (qFan hkn j) = a := by
        have hmem : ∃ l : Fin (k - 1), qFan hkn l = qFan hkn j := ⟨j, rfl⟩
        dsimp only [s1]; rw [ite_eq_left hmem]; simp [qFan, qCtrl, padZero_anc, padZero_main, a]
      have hs2_ctrlCopy (i : Fin k) : s2 (qCtrlCopy hkn i) = a := by
        have hno : ¬∃ j : Fin k, qMeas hkn j = qCtrlCopy hkn i :=
          fun ⟨j, h⟩ ↦ qCtrlCopy_ne_qMeas hkn i j h.symm
        simp only [s2, dite_eq_right hno]
        unfold qCtrlCopy; split_ifs
        · exact hs1_ctrl
        · exact hs1_fan _
      have hs2_meas (i : Fin k) : s2 (qMeas hkn i) = boolToZMod2.symm (dx i) := by
        have hmem : ∃ j : Fin k, qMeas hkn j = qMeas hkn i := ⟨i, rfl⟩
        simp only [s2, dite_eq_left hmem]
        have hch : Classical.choose hmem = i := qMeas_injective hkn (Classical.choose_spec hmem)
        rw [hch, hs1_meas i]
        have hvec : (fun j ↦ boolToZMod2 (s1 (qTarget sub j))) = xsub := by
          funext j; simp [hs1_target, xsub]
        rw [hvec]; simp [boolToZMod2_apply, dx]
      funext q
      change (if h : ∃ i : Fin k, qTarget sub i = q then
        s2 q ^^ (s2 (qCtrlCopy hkn (Classical.choose h)) && s2 (qMeas hkn (Classical.choose h)))
        else s2 q) = sPre q
      by_cases hqt : ∃ i : Fin k, qTarget sub i = q
      · rw [dite_eq_left hqt]
        set i := Classical.choose hqt
        have hqi : qTarget sub i = q := Classical.choose_spec hqt
        rw [← hqi, hs2_ctrlCopy i, hs2_meas i, hsPre_target i]
        have hno : ¬∃ j : Fin k, qMeas hkn j = qTarget sub i :=
          fun ⟨j, h⟩ ↦ qTarget_ne_qMeas hkn sub i j h.symm
        have hs2t : s2 (qTarget sub i) = x (sub i).succ := by
          simp [s2, hno, hs1_target]
        rw [hs2t]
        apply boolToZMod2.injective
        rw [Equiv.apply_symm_apply, boolToZMod2_xor]
        cases ha : a
        · simp [ysub, ha, xsub, boolToZMod2_apply]
        · simp only [Bool.true_and, Equiv.apply_symm_apply, ysub, ha, ↓reduceIte, dx, D,
            Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, xsub]
          have hadd : ∀ u v : ZMod 2, u + (v + u) = v := by decide
          exact hadd _ _
      · rw [dite_eq_right hqt]
        by_cases hqm : ∃ i : Fin k, qMeas hkn i = q
        · set i := Classical.choose hqm
          have hqi : qMeas hkn i = q := Classical.choose_spec hqm
          rw [← hqi, hs2_meas i, hsPre_meas i]
        · simp only [s2, sPre, dite_eq_right hqm]
          by_cases hqf : ∃ j : Fin (k - 1), qFan hkn j = q
          · obtain ⟨j, rfl⟩ := hqf
            rw [hs1_fan j, ite_eq_left ⟨j, rfl⟩]
          · simp only [s1, ite_eq_right hqf]
            by_cases hlt : q.1 < n + 1
            · let p : Fin (n + 1) := ⟨q.1, hlt⟩
              have hqp : q = mainEmb (n + 1) (2 * n - 1) p := Fin.ext rfl
              rw [hqp, padZero_main, padZero_main]
              have hnot : ¬∃ i : Fin k, (sub i).succ = p := by
                rintro ⟨i, hi⟩
                exact hqt ⟨i, by rw [hqp, ← hi]; rfl⟩
              dsimp only [xOut]; rw [dite_eq_right hnot]
            · have hq : q = ancEmb (n + 1) (2 * n - 1) ⟨q.1 - (n + 1), by
                  have := q.2; dsimp only [totalQubits] at this; omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hq, padZero_anc, padZero_anc]
    -- Step 2: Evaluate `(projBasis μ * hadamardLayer * pre) w (padZero x)`.
    have hmid_act : ∀ w : Fin (totalQubits n) → Bool,
        (projBasis ((measAncEmb hkn).trans (ancEmb (n + 1) (2 * n - 1))) μ *
          (hadamardLayer ((measAncEmb hkn).trans (ancEmb (n + 1) (2 * n - 1)))).matrix.1 *
          pre.matrix.1) w (padZero x) =
        if w = sMid then
          ((Real.sqrt 2 : ℂ)⁻¹) ^ k * (-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val
        else 0 := by
      intro w
      rw [Matrix.mul_apply, Finset.sum_eq_single sPre]
      · rw [hpre_act sPre, ite_eq_left rfl, mul_one, projBasis_mul_apply,
          hadamardLayer_matrix_apply]
        have hiff_mid : (((fun j : Fin k ↦ w (qMeas hkn j)) = μ) ∧
            (∀ q, (¬∃ j : Fin k, qMeas hkn j = q) → w q = sPre q)) ↔ w = sMid := by
          constructor
          · rintro ⟨hμw, hoff⟩; funext q
            by_cases hqm : ∃ i : Fin k, qMeas hkn i = q
            · set i := Classical.choose hqm
              have hqi : qMeas hkn i = q := Classical.choose_spec hqm
              rw [← hqi, hsMid_meas i]; exact congrFun hμw i
            · simp only [sMid, dite_eq_right hqm]; exact hoff q hqm
          · intro hw; subst hw
            refine ⟨funext hsMid_meas, fun q hqm ↦ by simp [sMid, hqm]⟩
        change (if (fun j : Fin k ↦ w (qMeas hkn j)) = μ then (1 : ℂ) else 0) *
            (if ∀ q, (¬∃ j : Fin k, qMeas hkn j = q) → w q = sPre q then
              ((Real.sqrt 2 : ℂ)⁻¹) ^ k *
                ∏ j : Fin k, (if w (qMeas hkn j) && sPre (qMeas hkn j) then (-1 : ℂ) else 1)
            else 0) = _
        by_cases hmw : w = sMid
        · subst hmw
          obtain ⟨h1, h2⟩ := hiff_mid.mpr rfl
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left rfl, one_mul]
          congr 1
          have hprod : (∏ j : Fin k,
              (if sMid (qMeas hkn j) && sPre (qMeas hkn j) then (-1 : ℂ) else 1)) =
              ∏ j : Fin k, (-1 : ℂ) ^ (vecBoolToZMod2 μ j * dx j).val := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [hsMid_meas j, hsPre_meas j, neg_one_pow_bool_and, Equiv.apply_symm_apply]
            rfl
          rw [hprod, prod_neg_one_pow_zmod2]
        · rw [ite_eq_right hmw]
          have hnot : ¬(((fun j : Fin k ↦ w (qMeas hkn j)) = μ) ∧
              (∀ q, (¬∃ j : Fin k, qMeas hkn j = q) → w q = sPre q)) := mt hiff_mid.mp hmw
          by_cases h1 : (fun j : Fin k ↦ w (qMeas hkn j)) = μ
          · have h2 : ¬(∀ q, (¬∃ j : Fin k, qMeas hkn j = q) → w q = sPre q) := fun h2 ↦
              hnot ⟨h1, h2⟩
            rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
      · intro w' _ hw'; rw [hpre_act w', ite_eq_right hw', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 3: Evaluate `(corr μ).matrix.1 z sMid`.
    have hcorr_act : (corr μ).matrix.1 z sMid =
        (if z = padZero (a := 2 * n - 1) xOut then 1 else 0) *
          (-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val := by
      simp only [corr, Circuit.matrix_append, Submonoid.coe_mul]
      let μv : Fin k → ZMod 2 := vecBoolToZMod2 μ
      let u : Fin k → ZMod 2 := D.transpose *ᵥ μv
      let v : Fin k → ZMod 2 := (B.val + B.inv).transpose *ᵥ μv
      -- First combine the diagonal phase layers `czLayer * zLayer` applied to `sMid`.
      have hphase : ∀ w : Fin (totalQubits n) → Bool,
          ((czLayer hkn sub v).matrix.1 * (zLayer sub u).matrix.1) w sMid =
            if w = sMid then (-1 : ℂ) ^ (∑ i : Fin k, μv i * dx i).val else 0 := by
        intro w
        rw [diag_mul_diag_apply _ _ _ _ (czLayer_matrix_apply hkn sub v)
          (zLayer_matrix_apply sub u)]
        by_cases hwm : w = sMid
        · subst hwm
          rw [ite_eq_left rfl, ite_eq_left rfl, ← zmod2_neg_one_pow_add]
          congr 2
          -- Evaluate the exponent using `zmod2_uncompute_identity`!
          have hv_sum : (∑ i : Fin k, v i * (boolToZMod2 (sMid (qCtrlCopy hkn i)) *
              boolToZMod2 (sMid (qTarget sub i)))) =
              ∑ i : Fin k, μv i * (if a then (B.val + B.inv) *ᵥ ysub else 0) i := by
            cases ha : a
            · simp [hsMid_ctrlCopy, ha, boolToZMod2_apply]
            · simp only [hsMid_ctrlCopy, hsMid_target, ha, boolToZMod2_apply,
                Equiv.apply_symm_apply, one_mul, ↓reduceIte]
              have hdot : dotProduct v ysub = dotProduct μv ((B.val + B.inv) *ᵥ ysub) := by
                simp only [v]
                rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
              exact hdot
          have hu_sum : (∑ i : Fin k, u i * boolToZMod2 (sMid (qTarget sub i))) =
              ∑ i : Fin k, μv i * (D *ᵥ ysub) i := by
            simp only [hsMid_target, Equiv.apply_symm_apply]
            have hdot : dotProduct u ysub = dotProduct μv (D *ᵥ ysub) := by
              simp only [u]
              rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
            exact hdot
          rw [hv_sum, hu_sum, ← Finset.sum_add_distrib]
          have hid := zmod2_uncompute_identity B a xsub
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_add, add_comm]
          have hi := congrFun hid i
          simpa [dx, D, ysub, Pi.add_apply] using congrArg (μv i * ·) hi
        · rw [ite_eq_right hwm, ite_eq_right hwm]
      -- Next combine the reset permutation `fanout * resetMeas` applied to `sMid`.
      have hreset : ∀ w : Fin (totalQubits n) → Bool,
          ((fanoutCircuit hkn).matrix.1 * (resetMeasLayer hkn μ).matrix.1) w sMid =
            if w = padZero (a := 2 * n - 1) xOut then 1 else 0 := by
        intro w
        rw [perm_mul_perm_apply _ _ _ _ (fanoutCircuit_matrix_apply hkn)
          (resetMeasLayer_matrix_apply hkn μ)]
        congr 2
        funext q
        have hctrl : (if h : ∃ i : Fin k, qMeas hkn i = qCtrl n then
            sMid (qCtrl n) ^^ μ (Classical.choose h) else sMid (qCtrl n)) = a := by
          have h1 : ¬∃ i : Fin k, qMeas hkn i = qCtrl n := fun ⟨i, h⟩ ↦ qCtrl_ne_qMeas hkn i h.symm
          simp [h1, sMid, hsPre_ctrl]
        dsimp only
        rw [hctrl]
        by_cases hqf : ∃ j : Fin (k - 1), qFan hkn j = q
        · rw [ite_eq_left hqf]
          obtain ⟨j, rfl⟩ := hqf
          have h1 : ¬∃ i : Fin k, qMeas hkn i = qFan hkn j := fun ⟨i, h⟩ ↦ qMeas_ne_qFan hkn i j h
          rw [dite_eq_right h1]
          dsimp only [sMid]
          rw [dite_eq_right h1, hsPre_fan j]
          simp [qFan, padZero_anc]
        · rw [ite_eq_right hqf]
          by_cases hqm : ∃ i : Fin k, qMeas hkn i = q
          · rw [dite_eq_left hqm]
            set i := Classical.choose hqm
            have hqi : qMeas hkn i = q := Classical.choose_spec hqm
            rw [← hqi, hsMid_meas i]
            simp [qMeas, padZero_anc]
          · simp [sMid, sPre, hqm, hqf]
      -- Multiply `(fanout * resetMeas) * (czLayer * zLayer)` at `(z, sMid)`.
      rw [← Matrix.mul_assoc (fanoutCircuit hkn).matrix.1,
        Matrix.mul_apply, Finset.sum_eq_single sMid]
      · rw [hphase sMid, ite_eq_left rfl, hreset z]
      · intro w _ hw; rw [hphase w, ite_eq_right hw, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 4: Multiply `corr * (projBasis * hadamardLayer * pre)` and match with `c(place sub
    -- U_B)`.
    rw [Matrix.mul_assoc ((corr μ).matrix.1), Matrix.mul_assoc ((corr μ).matrix.1),
      Matrix.mul_apply, Finset.sum_eq_single sMid]
    · rw [hmid_act sMid, ite_eq_left rfl, hcorr_act]
      have hphase_cancel :
          ((-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val) *
          ((-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsimp :
          ((if z = padZero (a := 2 * n - 1) xOut then (1 : ℂ) else 0) *
            (-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val) *
          (((Real.sqrt 2 : ℂ)⁻¹) ^ k *
            (-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val) =
          ((Real.sqrt 2 : ℂ)⁻¹) ^ k * (if z = padZero (a := 2 * n - 1) xOut then 1 else 0) := by
        calc _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ k *
              (if z = padZero (a := 2 * n - 1) xOut then (1 : ℂ) else 0) *
              (((-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val) *
                ((-1 : ℂ) ^ (∑ i : Fin k, vecBoolToZMod2 μ i * dx i).val)) := by ring
          _ = _ := by rw [hphase_cancel, mul_one]
      rw [hsimp]
      congr 1
      -- Compare `if z = padZero xOut then 1 else 0` with the RHS `c(place sub (cnotUnitary B))`.
      rw [controlledUnitary_apply, place_apply, cnotUnitary_apply]
      have hmain_eq : (z = padZero (a := 2 * n - 1) xOut) ↔
          ((∀ j : Fin (2 * n - 1), z (ancEmb (n + 1) (2 * n - 1) j) = false) ∧
            (fun i : Fin (n + 1) ↦ z (mainEmb (n + 1) (2 * n - 1) i)) = xOut) := by
        constructor
        · intro hz; subst hz
          exact ⟨fun j ↦ padZero_anc xOut j, funext fun i ↦ padZero_main xOut i⟩
        · rintro ⟨hanc, hmain⟩
          funext q
          by_cases hlt : q.1 < n + 1
          · have hq : q = mainEmb (n + 1) (2 * n - 1) ⟨q.1, hlt⟩ := Fin.ext rfl
            rw [hq, padZero_main]; exact congrFun hmain ⟨q.1, hlt⟩
          · have hq : q = ancEmb (n + 1) (2 * n - 1) ⟨q.1 - (n + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hq, padZero_anc]; exact hanc _
      have hxout_iff : ∀ yM : Fin (n + 1) → Bool,
          (yM = xOut) ↔
          (yM 0 = x 0 ∧
            if x 0 = true then
              (∀ j : Fin n, (¬∃ i : Fin k, sub i = j) → yM j.succ = x j.succ) ∧
              vecBoolToZMod2 ((yM ∘ Fin.succ) ∘ sub) =
                B.val *ᵥ vecBoolToZMod2 ((x ∘ Fin.succ) ∘ sub)
            else yM ∘ Fin.succ = x ∘ Fin.succ) := by
        intro yM
        constructor
        · intro hy; subst hy
          have h0 : xOut 0 = x 0 := by
            have hnot : ¬∃ i : Fin k, (sub i).succ = (0 : Fin (n + 1)) :=
              fun ⟨i, h⟩ ↦ Fin.succ_ne_zero _ h
            dsimp only [xOut]; rw [dite_eq_right hnot]
          refine ⟨h0, ?_⟩
          cases ha : x 0
          · funext j
            simp only [Function.comp_apply, xOut]
            by_cases hsub : ∃ i : Fin k, (sub i).succ = j.succ
            · rw [dite_eq_left hsub]
              have hch := Classical.choose_spec hsub
              simp only [ysub, a, ha, Bool.false_eq_true, ↓reduceIte, xsub,
                Equiv.symm_apply_apply, hch]
            · rw [dite_eq_right hsub]
          · refine ⟨fun j hj ↦ ?_, ?_⟩
            · have hnot : ¬∃ i : Fin k, (sub i).succ = j.succ :=
                fun ⟨i, hi⟩ ↦ hj ⟨i, Fin.succ_injective _ hi⟩
              dsimp only [xOut]; rw [dite_eq_right hnot]
            · funext i
              have hmem : ∃ i' : Fin k, (sub i').succ = (sub i).succ := ⟨i, rfl⟩
              have hch : Classical.choose hmem = i :=
                sub.injective (Fin.succ_injective _ (Classical.choose_spec hmem))
              change boolToZMod2 (xOut (sub i).succ) =
                (B.val *ᵥ fun j ↦ boolToZMod2 (x (sub j).succ)) i
              dsimp only [xOut]
              rw [dite_eq_left hmem, hch, Equiv.apply_symm_apply]
              simp [ysub, a, ha, xsub]
        · rintro ⟨h0, hrest⟩
          funext p
          refine Fin.cases ?_ (fun j ↦ ?_) p
          · have hnot : ¬∃ i : Fin k, (sub i).succ = (0 : Fin (n + 1)) :=
              fun ⟨i, h⟩ ↦ Fin.succ_ne_zero _ h
            dsimp only [xOut]; rw [dite_eq_right hnot, h0]
          · cases ha : x 0
            · rw [ha] at hrest
              simp only [Bool.false_eq_true, ↓reduceIte] at hrest
              have hj := congrFun hrest j
              simp only [xOut]
              by_cases hsub : ∃ i : Fin k, (sub i).succ = j.succ
              · rw [dite_eq_left hsub]
                have hch := Classical.choose_spec hsub
                simp only [ysub, a, ha, Bool.false_eq_true, ↓reduceIte, xsub, hch,
                  Equiv.symm_apply_apply]
                exact hj
              · rw [dite_eq_right hsub]; exact hj
            · rw [ha] at hrest
              simp only [↓reduceIte] at hrest
              obtain ⟨hoff, hmat⟩ := hrest
              simp only [xOut]
              by_cases hsub : ∃ i : Fin k, (sub i).succ = j.succ
              · rw [dite_eq_left hsub]
                set i := Classical.choose hsub
                have hji : sub i = j := Fin.succ_injective _ (Classical.choose_spec hsub)
                have hi := congrFun hmat i
                change boolToZMod2 (yM (sub i).succ) = (B.val *ᵥ xsub) i at hi
                apply boolToZMod2.injective
                rw [Equiv.apply_symm_apply, ← hji]
                simpa [ysub, a, ha] using hi
              · rw [dite_eq_right hsub]
                exact hoff j (fun ⟨i, hi⟩ ↦ hsub ⟨i, congrArg Fin.succ hi⟩)
      by_cases hanc : ∀ j : Fin (2 * n - 1), z (ancEmb (n + 1) (2 * n - 1) j) = false
      · rw [ite_eq_left hanc]
        let yM : Fin (n + 1) → Bool := fun i ↦ z (mainEmb (n + 1) (2 * n - 1) i)
        have hEq : (z = padZero (a := 2 * n - 1) xOut) ↔ yM = xOut := by
          rw [hmain_eq]; simp [hanc, yM]
        rw [if_congr hEq rfl rfl]
        change (if yM = xOut then (1 : ℂ) else 0) =
          if yM 0 = x 0 then
            if x 0 = true then
              if ∀ j : Fin n, (¬∃ i : Fin k, sub i = j) → (yM ∘ Fin.succ) j = (x ∘ Fin.succ) j then
                if vecBoolToZMod2 ((yM ∘ Fin.succ) ∘ sub) =
                    B.val *ᵥ vecBoolToZMod2 ((x ∘ Fin.succ) ∘ sub) then 1 else 0
              else 0
            else if yM ∘ Fin.succ = x ∘ Fin.succ then 1 else 0
          else 0
        rw [if_congr (hxout_iff yM) rfl rfl]
        by_cases h0 : yM 0 = x 0
        · rw [ite_eq_left h0]
          cases hx0 : x 0
          · simp [h0, hx0]
          · simp only [h0, hx0, true_and, ↓reduceIte]
            split_ifs <;> simp_all
        · simp [h0]
      · rw [ite_eq_right hanc]
        have hne : z ≠ padZero (a := 2 * n - 1) xOut := fun h ↦ hanc (hmain_eq.mp h).1
        rw [ite_eq_right hne]
    · intro w _ hw; rw [hmid_act w, ite_eq_right hw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- `toffoliDepth pre = 1`: `fanout` and `uD` have Toffoli-depth 0, `parToffoli` has depth 1.
    have hd_fan : toffoliDepth (fanoutCircuit hkn) = 0 :=
      gateDepth_eq_zero_of_disjoint (fanoutCircuit_isOver hkn) hdisj
    have hd_uD : toffoliDepth (uDCircuit hkn sub D) = 0 :=
      gateDepth_eq_zero_of_disjoint (uDCircuit_isOver hkn sub D) hdisj
    have hd_tof : toffoliDepth (parToffoliCircuit hkn sub) = 1 :=
      parToffoliCircuit_toffoliDepth hk1 hkn sub
    have hle : toffoliDepth pre ≤ 1 := by
      have h1 := gateDepth_append_le toffoliOnlySet
        (fanoutCircuit hkn ++ uDCircuit hkn sub D) (parToffoliCircuit hkn sub)
      have h2 := gateDepth_append_le toffoliOnlySet (fanoutCircuit hkn) (uDCircuit hkn sub D)
      have hfan0 : gateDepth toffoliOnlySet (fanoutCircuit hkn) = 0 := hd_fan
      have huD0 : gateDepth toffoliOnlySet (uDCircuit hkn sub D) = 0 := hd_uD
      have htof1 : gateDepth toffoliOnlySet (parToffoliCircuit hkn sub) = 1 := hd_tof
      change gateDepth toffoliOnlySet
        (fanoutCircuit hkn ++ uDCircuit hkn sub D ++ parToffoliCircuit hkn sub) ≤ 1
      omega
    have hge : 1 ≤ toffoliDepth pre := by
      have hle_app := gateDepth_le_append_right toffoliOnlySet
        (fanoutCircuit hkn ++ uDCircuit hkn sub D) (parToffoliCircuit hkn sub)
      have htof1 : gateDepth toffoliOnlySet (parToffoliCircuit hkn sub) = 1 := hd_tof
      change 1 ≤ gateDepth toffoliOnlySet
        (fanoutCircuit hkn ++ uDCircuit hkn sub D ++ parToffoliCircuit hkn sub)
      omega
    exact le_antisymm hle hge
  · -- `toffoliCount pre = k`.
    have hc_fan : toffoliCount (fanoutCircuit hkn) = 0 :=
      gateCount_eq_zero_of_disjoint (fanoutCircuit_isOver hkn) hdisj
    have hc_uD : toffoliCount (uDCircuit hkn sub D) = 0 :=
      gateCount_eq_zero_of_disjoint (uDCircuit_isOver hkn sub D) hdisj
    have hc_tof : toffoliCount (parToffoliCircuit hkn sub) = k :=
      parToffoliCircuit_toffoliCount hkn sub
    change gateCount toffoliOnlySet
      (fanoutCircuit hkn ++ uDCircuit hkn sub D ++ parToffoliCircuit hkn sub) = k
    rw [gateCount_append, gateCount_append,
      show gateCount toffoliOnlySet (fanoutCircuit hkn) = 0 from hc_fan,
      show gateCount toffoliOnlySet (uDCircuit hkn sub D) = 0 from hc_uD,
      show gateCount toffoliOnlySet (parToffoliCircuit hkn sub) = k from hc_tof]
    omega

end SubsetConstruction

/-! ### Theorem 4 (`thm:cnotoptimaldepth`) and reduced-block variant for Theorem 8 -/

/-- **Theorem 4 (`thm:cnotoptimaldepth`)**: For any `n ≥ 1` and any `n`-qubit CNOT circuit with
parity matrix `A : GL (Fin n) (ZMod 2)`, its controlled version `c(U_A)` can be deterministically
implemented via measurement-based uncomputation using `2 * n - 1` clean ancillas, Toffoli-depth
exactly `1`, and Toffoli-count `n` (`≤ n`). -/
theorem controlled_cnot_depth_one {n : ℕ} (hn : 1 ≤ n) (A : GL (Fin n) (ZMod 2)) :
    ∃ (meas : Fin n ↪ Fin (2 * n - 1))
      (pre : Circuit ((n + 1) + (2 * n - 1)))
      (corr : (Fin n → Bool) → Circuit ((n + 1) + (2 * n - 1))),
      Circuit.IsOver cliffordToffoliGateSet pre ∧
      ImplementsWithXMeasurement meas pre corr (controlledUnitary (cnotUnitary A)) ∧
      toffoliDepth pre = 1 ∧
      toffoliCount pre = n := by
  obtain ⟨pre, corr, hpre_over, himpl, hdep, hcnt⟩ :=
    controlled_cnot_depth_one_on_subset hn le_rfl (Function.Embedding.refl (Fin n)) A
  have hplace_refl : place (Function.Embedding.refl (Fin n)) (cnotUnitary A) = cnotUnitary A := by
    apply Subtype.ext; ext y x
    rw [place_apply]
    have htriv : ∀ j : Fin n, (¬∃ i : Fin n, (Function.Embedding.refl (Fin n)) i = j) → y j = x j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left htriv]; rfl
  rw [hplace_refl] at himpl
  exact ⟨measAncEmb le_rfl, pre, corr, hpre_over, himpl, hdep, hcnt⟩


end Papers.arxiv_2512_24982
