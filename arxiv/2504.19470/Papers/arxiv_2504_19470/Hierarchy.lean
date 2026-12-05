module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Hierarchy Closure and Union Identities for `QCPH` and `polyQCPH`

This module proves the alternating-quantifier padding lemmas and the `Σ`/`Π` union equalities
for `QCPH^U` (Definition 2.8) and `polyQCPH^U` (Definition 2.11).

## Main results

* `Papers.arxiv_2504_19470.alternation_cons_ignore` and `alternation_append_ignore`:
  vacuous leading and trailing quantifier blocks.
* `Papers.arxiv_2504_19470.PromiseQCPHWithOracle_eq_iUnion_pi`:
  `QCPH^U = ⋃_i QCΣ_i^U = ⋃_i QCΠ_i^U`.
* `Papers.arxiv_2504_19470.PromisePolyQCPHWithOracle_eq_iUnion_pi`:
  `polyQCPH^U = ⋃_i polyQCΣ_i^U = ⋃_i polyQCΠ_i^U`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Finset Turing.MultiTapeTM

/-! ### Alternation Padding Lemmas -/

/-- A leading quantified block ignored by the predicate flips the starting quantifier. -/
theorem alternation_cons_ignore {q : Bool} {m : ℕ} {ns : List ℕ} {P : List Bool → Prop} :
    Alternation q (m :: ns) (fun w => P (w.drop m)) ↔ Alternation (!q) ns P := by
  cases q
  · simp only [alternation_false_cons, Bool.not_false]
    constructor
    · intro h
      have h0 := h (List.replicate m false) List.length_replicate
      refine h0.mono fun v hv => ?_
      simpa [List.drop_append_of_le_length] using hv
    · intro h w hw
      refine h.mono fun v hv => ?_
      simpa [hw] using hv
  · simp only [alternation_true_cons, Bool.not_true]
    constructor
    · rintro ⟨w, hw, h⟩
      refine h.mono fun v hv => ?_
      simpa [hw] using hv
    · intro h
      refine ⟨List.replicate m false, List.length_replicate, h.mono fun v hv => ?_⟩
      simpa [List.drop_append_of_le_length] using hv

/-- Trailing quantified blocks ignored by the predicate are vacuous. -/
theorem alternation_append_ignore {q : Bool} {ns ms : List ℕ} {P : List Bool → Prop} :
    Alternation q (ns ++ ms) (fun w => P (w.take ns.sum)) ↔ Alternation q ns P := by
  induction ns generalizing q P with
  | nil =>
    simp only [List.nil_append, List.sum_nil, List.take_zero, alternation_nil]
    induction ms generalizing q with
    | nil => simp
    | cons m ms ih =>
      cases q
      · simp only [alternation_false_cons]
        constructor
        · intro h
          exact (ih (q := true)).mp (h (List.replicate m false) List.length_replicate)
        · intro h _ _
          exact (ih (q := true)).mpr h
      · simp only [alternation_true_cons]
        constructor
        · rintro ⟨_, _, h⟩
          exact (ih (q := false)).mp h
        · intro h
          exact ⟨List.replicate m false, List.length_replicate, (ih (q := false)).mpr h⟩
  | cons n ns ih =>
    cases q
    · simp only [List.cons_append, alternation_false_cons, List.sum_cons]
      refine forall_congr' fun w => imp_congr_right fun hw => ?_
      have htake (v : List Bool) : (w ++ v).take (n + ns.sum) = w ++ v.take ns.sum := by
        rw [List.take_append, hw, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      simp only [htake]
      exact ih (q := true) (P := fun v => P (w ++ v))
    · simp only [List.cons_append, alternation_true_cons, List.sum_cons]
      refine exists_congr fun w => and_congr_right fun hw => ?_
      have htake (v : List Bool) : (w ++ v).take (n + ns.sum) = w ++ v.take ns.sum := by
        rw [List.take_append, hw, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      simp only [htake]
      exact ih (q := false) (P := fun v => P (w ++ v))

/-! ### Classical Wire Swap and Shifted Circuit Padding -/

/-- A classical SWAP on wires `a` and `b` using three CNOTs. -/
@[expose] def swapGateCodes (a b : ℕ) : List UnitaryOracleGateCode :=
  if a = b then []
  else [.gate (false, false, a, [b]), .gate (false, false, b, [a]),
    .gate (false, false, a, [b])]

theorem swapGateCodes_eq (a b : ℕ) :
    swapGateCodes a b =
      if a = b then []
      else [.gate (false, false, a, [b]), .gate (false, false, b, [a]),
        .gate (false, false, a, [b])] := rfl

theorem wellFormed_swapGateCodes {m a b : ℕ} (ha : a < m) (hb : b < m) :
    ∀ g ∈ swapGateCodes a b, g.WellFormed m := by
  intro g hg
  unfold swapGateCodes at hg
  split_ifs at hg with hab
  · cases hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨by simp, by simp [hab], by simp [ha, hb]⟩
    · exact ⟨by simp, by simp [Ne.symm hab], by simp [ha, hb]⟩
    · exact ⟨by simp, by simp [hab], by simp [ha, hb]⟩

theorem eval_swapGateCodes_ket {m a b : ℕ} (ha : a < m) (hb : b < m)
    (U : QuantumOracle) (x : Fin m → Bool) :
    (ofOracleCodes m U (swapGateCodes a b)).eval (ket x) =
      ket (Function.update (Function.update x ⟨a, ha⟩ (x ⟨b, hb⟩)) ⟨b, hb⟩ (x ⟨a, ha⟩)) := by
  unfold swapGateCodes
  split_ifs with hab
  · subst hab
    simp [ofOracleCodes_eq_filterMap, Function.update_eq_self]
  · have h1 : GateCode.toPlacedGate? m (false, a, [b]) =
        some ⟨2, Gate.cnot, ⟨![⟨b, hb⟩, ⟨a, ha⟩], by
          intro i j hij; fin_cases i <;> fin_cases j <;>
            first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
      simp [GateCode.toPlacedGate?, ha, hb, Ne.symm hab]
    have h2 : GateCode.toPlacedGate? m (false, b, [a]) =
        some ⟨2, Gate.cnot, ⟨![⟨a, ha⟩, ⟨b, hb⟩], by
          intro i j hij; fin_cases i <;> fin_cases j <;>
            first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
      simp [GateCode.toPlacedGate?, ha, hb, hab]
    have hg1 := GateCode.eval_toPlacedGate_ket h1 ha
    have hg2 := GateCode.eval_toPlacedGate_ket h2 hb
    simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?_gate,
        PhaseGateCode.toPlacedGate?, h1, h2,
      Circuit.eval_cons, Circuit.eval_nil]
    rw [hg1, hg2, hg1]
    congr 1
    funext i
    have hne : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)
    have hread (y : Fin m → Bool) (k : Fin m) : (List.ofFn y).getD k.1 false = y k := by
      simp [List.getD_eq_getElem?_getD]
    simp only [List.all_cons, List.all_nil, Bool.and_true,
      hread _ ⟨b, hb⟩, hread _ ⟨a, ha⟩]
    by_cases hia : i = ⟨a, ha⟩
    · subst hia
      simp only [Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne.symm]
      cases x ⟨a, ha⟩ <;> cases x ⟨b, hb⟩ <;> rfl
    · by_cases hib : i = ⟨b, hb⟩
      · subst hib
        simp only [Function.update_self, Function.update_of_ne hne.symm, Function.update_of_ne hne]
        cases x ⟨a, ha⟩ <;> cases x ⟨b, hb⟩ <;> rfl
      · simp [Function.update_of_ne hia, Function.update_of_ne hib]

/-- Wire embedding `i ↦ i + o` for `Fin m ↪ Fin N`. -/
private def shiftEmb {m o N : ℕ} (hmo : m + o ≤ N) : Fin m ↪ Fin N :=
  blockEmb o (by omega)

/-- Helper to prove equality of two `PlacedGate`s with provably equal arities. -/
private theorem placedGate_mk_eq {m k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {g₁ : Gate k₁} {g₂ : Gate k₂} {w₁ : Fin k₁ ↪ Fin m} {w₂ : Fin k₂ ↪ Fin m}
    (hg : HEq g₁ g₂)
    (hw : ∀ (i : Fin k₁), (w₁ i : ℕ) = (w₂ ⟨i.1, hk ▸ i.2⟩ : ℕ)) :
    (⟨k₁, g₁, w₁⟩ : PlacedGate m) = ⟨k₂, g₂, w₂⟩ := by
  subst hk
  have hg' : g₁ = g₂ := eq_of_heq hg
  subst hg'
  congr 1
  ext i
  exact hw i

private theorem toPlacedGate?_shift {m o N : ℕ} (hmo : m + o ≤ N) (U : QuantumOracle)
    (g : UnitaryOracleGateCode) (hg : g.WellFormed m) :
    (g.shift o).toPlacedGate? N U =
      (g.toPlacedGate? m U).map (PlacedGate.mapWires (shiftEmb hmo)) := by
  cases g with
  | gate c =>
    rcases c with ⟨_ | _, fl, t, cs⟩
    · have h := GateCode.toPlacedGate?_shift (o := o) (N := N) (by omega) hg
      simpa only [UnitaryOracleGateCode.shift_gate, UnitaryOracleGateCode.shift_oracle,
        UnitaryOracleGateCode.toPlacedGate?_gate, UnitaryOracleGateCode.toPlacedGate?_oracle_none,
          UnitaryOracleGateCode.toPlacedGate?_oracle_some,
        PhaseGateCode.toPlacedGate?, GateCode.shift, shiftEmb, Nat.add_comm] using h
    · match cs with
      | [] =>
        have ht : t < m := hg.2.2 t List.mem_cons_self
        have hto : t + o < N := by omega
        simp only [UnitaryOracleGateCode.shift_gate,
          List.map_nil, UnitaryOracleGateCode.toPlacedGate?_gate,
          PhaseGateCode.toPlacedGate?]
        rw [dite_eq_left_of_eq_true (eq_true hto), dite_eq_left_of_eq_true (eq_true ht),
          Option.map_some, PlacedGate.mapWires_ctrlPhase]
        congr 2
        ext i
        fin_cases i
        rfl
      | [c] =>
        have hc : c < m := hg.2.2 c (List.mem_cons_of_mem _ List.mem_cons_self)
        have ht : t < m := hg.2.2 t List.mem_cons_self
        have hct : c ≠ t := fun h => (List.nodup_cons.mp hg.2.1).1 (h ▸ List.mem_cons_self)
        have h1 : c < m ∧ t < m ∧ c ≠ t := ⟨hc, ht, hct⟩
        have h2 : c + o < N ∧ t + o < N ∧ c + o ≠ t + o := ⟨by omega, by omega, by omega⟩
        simp only [UnitaryOracleGateCode.shift_gate,
          List.map_cons, List.map_nil,
          UnitaryOracleGateCode.toPlacedGate?_gate,
            PhaseGateCode.toPlacedGate?]
        rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1),
          Option.map_some, PlacedGate.mapWires_ctrlPhase]
        congr 2
        ext i
        fin_cases i <;> rfl
      | _ :: _ :: _ => exact absurd hg.1 (by simp)
  | oracle kind ctrl targets =>
    cases ctrl with
    | none =>
      have h1 : targets.Nodup ∧ ∀ i ∈ targets, i < m := hg
      have h2 : (targets.map (· + o)).Nodup ∧ ∀ i ∈ targets.map (· + o), i < N :=
        UnitaryOracleGateCode.wellFormed_shift hmo hg
      have hlen : (targets.map (· + o)).length = targets.length := List.length_map (· + o)
      have hgate : ∀ {a b : ℕ}, a = b → HEq (kind.apply (U a)) (kind.apply (U b)) := by
        rintro a _ rfl; rfl
      simp only [UnitaryOracleGateCode.shift_oracle,
        Option.map_none,
          UnitaryOracleGateCode.toPlacedGate?_oracle_none]
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1),
        Option.map_some]
      congr 1
      refine placedGate_mk_eq hlen (hgate hlen) fun i => ?_
      change (targets.map (· + o))[i.1] = targets[i.1] + o
      simp
    | some c =>
      have h1 : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m := hg
      have h2 : ((c + o) :: targets.map (· + o)).Nodup ∧
          ∀ i ∈ (c + o) :: targets.map (· + o), i < N :=
        UnitaryOracleGateCode.wellFormed_shift hmo hg
      have hlen : (targets.map (· + o)).length = targets.length := List.length_map (· + o)
      have hgate : ∀ {a b : ℕ}, a = b →
          HEq (controlledGate (kind.apply (U a))) (controlledGate (kind.apply (U b))) := by
        rintro a _ rfl; rfl
      simp only [UnitaryOracleGateCode.shift_oracle,
        Option.map_some,
            UnitaryOracleGateCode.toPlacedGate?_oracle_some]
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1),
        Option.map_some]
      congr 1
      refine placedGate_mk_eq (congrArg (· + 1) hlen) (hgate hlen) fun i => ?_
      change ((c + o) :: targets.map (· + o))[i.1] = (c :: targets)[i.1] + o
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp

/-- Copy `n` input qubits and `wLen` chosen witness qubits into a fresh shifted register starting at
`o = n + padPre + wLen + padPost`, run `V` shifted by `o`, and swap output qubit `o` into `0`. -/
@[expose] def padVerifierCodes (n padPre wLen padPost : ℕ) (gs : List UnitaryOracleGateCode) :
    List UnitaryOracleGateCode :=
  let o := n + padPre + wLen + padPost
  let copyX : List UnitaryOracleGateCode :=
    (List.range n).map fun j => .gate (false, false, o + j, [j])
  let copyW : List UnitaryOracleGateCode :=
    (List.range wLen).map fun j => .gate (false, false, o + n + j, [n + padPre + j])
  copyX ++ copyW ++ gs.map (UnitaryOracleGateCode.shift o) ++ swapGateCodes 0 o

private theorem eval_copyBits_ket {W : ℕ} (k src dst : ℕ)
    (hsrc : src + k ≤ W) (hdst : dst + k ≤ W) (hdisj : src + k ≤ dst)
    (U : QuantumOracle) (y : Fin W → Bool)
    (hzero : ∀ j (hj : j < k), y ⟨dst + j, by omega⟩ = false) :
    (ofOracleCodes W U
      ((List.range k).map fun j => .gate (false, false, dst + j, [src + j]))).eval (ket y) =
      ket (fun i =>
        if h : dst ≤ i.1 ∧ i.1 < dst + k then y ⟨src + (i.1 - dst), by omega⟩ else y i) := by
  induction k generalizing y with
  | zero =>
    simp only [List.range_zero, List.map_nil, ofOracleCodes_nil, Circuit.eval_nil]
    congr 1; funext i; split_ifs with h <;> [omega; rfl]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ofOracleCodes_append,
      Circuit.eval_append, ih (by omega) (by omega) (by omega) y
        (fun j hj => hzero j (Nat.lt_succ_of_lt hj))]
    have h1 : GateCode.toPlacedGate? W (false, dst + k, [src + k]) =
        some ⟨2, Gate.cnot, ⟨![⟨src + k, by omega⟩, ⟨dst + k, by omega⟩], by
          intro i j hij; fin_cases i <;> fin_cases j <;>
            first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
      have hc : src + k < W ∧ dst + k < W ∧ src + k ≠ dst + k := ⟨by omega, by omega, by omega⟩
      rw [GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true hc)]
    simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?_gate,
        PhaseGateCode.toPlacedGate?, h1,
      Circuit.eval_cons, Circuit.eval_nil]
    rw [GateCode.eval_toPlacedGate_ket h1 (by omega)]
    congr 1
    funext i
    have hread (z : Fin W → Bool) (idx : Fin W) : (List.ofFn z).getD idx.1 false = z idx := by
      simp [List.getD_eq_getElem?_getD]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hread _ ⟨src + k, by omega⟩]
    by_cases hik : i = ⟨dst + k, by omega⟩
    · subst hik
      have h0 := hzero k (Nat.lt_succ_self k)
      have hnot1 : ¬(dst ≤ dst + k ∧ dst + k < dst + k) := by omega
      have hnot2 : ¬(dst ≤ src + k ∧ src + k < dst + k) := by omega
      have hpos3 : dst ≤ dst + k ∧ dst + k < dst + (k + 1) := by omega
      rw [Function.update_self, dite_eq_right_of_eq_false (eq_false hnot1),
        dite_eq_right_of_eq_false (eq_false hnot2), dite_eq_left_of_eq_true (eq_true hpos3), h0,
        Bool.false_xor]
      simp only [Nat.add_sub_cancel_left]
    · have hne : i.1 ≠ dst + k := fun h => hik (Fin.ext h)
      rw [Function.update_of_ne hik]
      by_cases hlt : dst ≤ i.1 ∧ i.1 < dst + k
      · simp [hlt, show dst ≤ i.1 ∧ i.1 < dst + (k + 1) by omega]
      · simp [hlt, show ¬(dst ≤ i.1 ∧ i.1 < dst + (k + 1)) by omega]

private theorem ofOracleCodes_shift {m o N : ℕ} (hmo : m + o ≤ N) (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (hgs : ∀ g ∈ gs, g.WellFormed m) :
    ofOracleCodes N U (gs.map (UnitaryOracleGateCode.shift o)) =
      Circuit.mapWires (shiftEmb hmo) (ofOracleCodes m U gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hgs' : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    simp only [List.map_cons, ofOracleCodes_eq_filterMap, List.filterMap_cons,
      toPlacedGate?_shift hmo U g hg]
    cases hp : g.toPlacedGate? m U with
    | none => exact ih hgs'
    | some p =>
      simp only [Option.map_some, Circuit.mapWires, List.map_cons]
      exact congrArg (p.mapWires (shiftEmb hmo) :: ·) (ih hgs')

private theorem wellFormed_padVerifierCodes {n m padPre wLen padPost : ℕ}
    (hnw : n + wLen ≤ m) (hm : 0 < m) {gs : List UnitaryOracleGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    let o := n + padPre + wLen + padPost
    ∀ g ∈ padVerifierCodes n padPre wLen padPost gs, g.WellFormed (o + m) := by
  intro o g hg
  unfold padVerifierCodes at hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact UnitaryOracleGateCode.wellFormed_shift (by omega) (hgs g' hg')
  · exact wellFormed_swapGateCodes (by omega) (by omega) g hg

private theorem measureProb_swap_zero_emb {m o N : ℕ} (hmo : m + o ≤ N) (hm : 0 < m)
    (U : QuantumOracle) (x : Fin N → Bool) (ψ : Qubits m) :
    measureProb ((ofOracleCodes N U (swapGateCodes 0 o)).eval
        (embedState (shiftEmb hmo) x ψ)) (accepting N) =
      measureProb ψ (accepting m) := by
  have h0N : 0 < N := by omega
  have hoN : o < N := by omega
  let sw : (Fin N → Bool) → Fin N → Bool := fun y =>
    Function.update (Function.update y ⟨0, h0N⟩ (y ⟨o, hoN⟩)) ⟨o, hoN⟩ (y ⟨0, h0N⟩)
  have hsw_inv : Function.Involutive sw := by
    intro y
    funext i
    by_cases ho0 : o = 0
    · subst ho0
      simp [sw, Function.update_eq_self]
    · have hne : (⟨0, h0N⟩ : Fin N) ≠ ⟨o, hoN⟩ := fun h => ho0 (congrArg Fin.val h).symm
      by_cases hi0 : i = ⟨0, h0N⟩
      · subst hi0; simp [sw, hne]
      · by_cases hio : i = ⟨o, hoN⟩
        · subst hio; simp [sw, hne]
        · simp [sw, hi0, hio]
  have hket (z : Fin N → Bool) :
      (ofOracleCodes N U (swapGateCodes 0 o)).eval (ket z) = ket (sw z) :=
    eval_swapGateCodes_ket h0N hoN U z
  have hstep : (ofOracleCodes N U (swapGateCodes 0 o)).eval
      (embedState (shiftEmb hmo) x ψ) =
      ∑ z : Fin m → Bool, ψ.ofLp z • ket (sw (glue (shiftEmb hmo) z x)) := by
    rw [embedState_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, hket]
  have hamp (y : Fin N → Bool) :
      ((ofOracleCodes N U (swapGateCodes 0 o)).eval
        (embedState (shiftEmb hmo) x ψ)).ofLp y =
      if AgreeOff (shiftEmb hmo) (sw y) x then ψ.ofLp (sw y ∘ shiftEmb hmo) else 0 := by
    rw [hstep, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases ha : AgreeOff (shiftEmb hmo) (sw y) x
    · simp only [ha, ↓reduceIte]
      have huniq (z : Fin m → Bool) :
          y = sw (glue (shiftEmb hmo) z x) ↔ z = sw y ∘ shiftEmb hmo := by
        constructor
        · intro hy; rw [hy, hsw_inv, glue_comp]
        · intro hz; rw [hz, glue_comp_of_agreeOff ha, hsw_inv]
      simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [ite_eq_right]
      intro hy
      apply ha
      have : sw y = glue (shiftEmb hmo) z x := by rw [hy, hsw_inv]
      rw [this]
      exact agreeOff_glue _ _ _
  rw [measureProb, measureProb]
  simp only [hamp]
  have hacc_sw (y : Fin N → Bool) :
      y ∈ accepting N ↔ (sw y) ⟨o, hoN⟩ = true := by
    rw [mem_accepting h0N]
    by_cases ho0 : o = 0
    · subst ho0; simp [sw]
    · have hne : (⟨0, h0N⟩ : Fin N) ≠ ⟨o, hoN⟩ := fun h => ho0 (congrArg Fin.val h).symm
      simp [sw]
  have hsum : ∑ y ∈ accepting N,
      ‖if AgreeOff (shiftEmb hmo) (sw y) x then ψ.ofLp (sw y ∘ shiftEmb hmo) else 0‖ ^ 2 =
      ∑ y ∈ (accepting N).filter (fun y => AgreeOff (shiftEmb hmo) (sw y) x),
        ‖ψ.ofLp (sw y ∘ shiftEmb hmo)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [hsum]
  symm
  have h0_emb : shiftEmb hmo ⟨0, hm⟩ = ⟨o, hoN⟩ := by
    ext; change 0 + o = o; omega
  refine Finset.sum_nbij' (fun z : Fin m → Bool => sw (glue (shiftEmb hmo) z x))
    (fun y : Fin N → Bool => sw y ∘ shiftEmb hmo) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, hacc_sw, hsw_inv]
    refine ⟨?_, agreeOff_glue _ _ _⟩
    rw [← h0_emb, glue_apply_emb]
    exact (mem_accepting hm).mp hz
  · intro y hy
    rw [Finset.mem_filter, hacc_sw] at hy
    rw [mem_accepting hm]
    simpa [Function.comp_apply, h0_emb] using hy.1
  · intro z _
    rw [hsw_inv, glue_comp]
  · intro y hy
    rw [Finset.mem_filter] at hy
    rw [glue_comp_of_agreeOff hy.2, hsw_inv]
  · intro z _
    rw [hsw_inv, glue_comp]

private theorem padVerifierCodes_acceptProb (V : UniformUnitaryOracleVerifierFamily)
    (U : QuantumOracle) (x : List Bool) (padPre padPost : ℕ) (w : List Bool)
    (hw : w.length = padPre + V.witnessLength x.length + padPost) :
    let n := x.length
    let o := n + padPre + V.witnessLength n + padPost
    let W := o + V.width n
    oracleAcceptProb W U
      (padVerifierCodes n padPre (V.witnessLength n) padPost (V.gates n)) (x ++ w) =
      V.classicalAcceptProb U x ((w.drop padPre).take (V.witnessLength n)) := by
  intro n o W
  set wMid := (w.drop padPre).take (V.witnessLength n)
  have hwMid_len : wMid.length = V.witnessLength n := by simp [wMid, hw, n]; omega
  have hmo : V.width n + o ≤ W := by omega
  have hlen_xw : (x ++ w).length = o := by simp [n, o, hw]; omega
  have hcopy1 := eval_copyBits_ket (W := W) n 0 o (by omega) (by have := V.le_width n; omega)
    (by omega) U (inputState W (x ++ w)) (fun j hj => by
      simp only [inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show (x ++ w).length ≤ o + j by omega)]
      rfl)
  set y1 : Fin W → Bool := fun i =>
    if h : o ≤ i.1 ∧ i.1 < o + n then inputState W (x ++ w) ⟨0 + (i.1 - o), by omega⟩
    else inputState W (x ++ w) i
  have hcopy2 := eval_copyBits_ket (W := W) (V.witnessLength n) (n + padPre) (o + n)
    (by omega) (by have := V.add_witnessLength_le n; omega) (by omega) U y1 (fun j hj => by
      simp only [y1, show ¬(o ≤ o + n + j ∧ o + n + j < o + n) by omega, ↓reduceDIte,
        inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show (x ++ w).length ≤ o + n + j by omega)]
      rfl)
  set y2 : Fin W → Bool := fun i =>
    if h : o + n ≤ i.1 ∧ i.1 < o + n + V.witnessLength n then
      y1 ⟨n + padPre + (i.1 - (o + n)), by omega⟩
    else y1 i
  have hy2_glue : y2 = glue (shiftEmb hmo) (inputState (V.width n) (x ++ wMid)) y2 := by
    funext i
    by_cases hi : ∃ j : Fin (V.width n), shiftEmb hmo j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [glue_apply_emb]
      have hjv : (shiftEmb hmo j).1 = o + j.1 := by change j.1 + o = o + j.1; omega
      by_cases hjn : j.1 < n
      · have hcond1 : ¬(o + n ≤ o + j.1 ∧ o + j.1 < o + n + V.witnessLength n) := by omega
        have hcond2 : o ≤ o + j.1 ∧ o + j.1 < o + n := by omega
        simp only [y2, y1, hjv, dite_eq_right_iff.mpr (fun h => absurd h hcond1),
          dite_eq_left_iff.mpr (fun h => absurd hcond2 h), Nat.add_sub_cancel_left, zero_add,
          inputState, List.getD_eq_getElem?_getD, List.getElem?_append_left hjn]
      · by_cases hjw : j.1 < n + V.witnessLength n
        · have hcond1 : o + n ≤ o + j.1 ∧ o + j.1 < o + n + V.witnessLength n := by omega
          have hidx : o + j.1 - (o + n) = j.1 - n := by omega
          have hcond2 : ¬(o ≤ n + padPre + (j.1 - n) ∧ n + padPre + (j.1 - n) < o + n) := by
            omega
          simp only [y2, y1, hjv, dite_eq_left_iff.mpr (fun h => absurd hcond1 h), hidx,
            dite_eq_right_iff.mpr (fun h => absurd h hcond2), inputState,
            List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (show x.length ≤ n + padPre + (j.1 - n) by omega),
            List.getElem?_append_right (show x.length ≤ j.1 by omega)]
          have h1 : n + padPre + (j.1 - n) - x.length = padPre + (j.1 - n) := by omega
          rw [h1]
          have hltw : j.1 - x.length < V.witnessLength n := by omega
          simp only [wMid, List.getElem?_take_of_lt hltw, List.getElem?_drop, n]
        · have hcond1 : ¬(o + n ≤ o + j.1 ∧ o + j.1 < o + n + V.witnessLength n) := by omega
          have hcond2 : ¬(o ≤ o + j.1 ∧ o + j.1 < o + n) := by omega
          simp only [y2, y1, hjv, dite_eq_right_iff.mpr (fun h => absurd h hcond1),
            dite_eq_right_iff.mpr (fun h => absurd h hcond2), inputState,
            List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (show (x ++ w).length ≤ o + j.1 by omega),
            List.getElem?_eq_none (show (x ++ wMid).length ≤ j.1 by
              rw [List.length_append, hwMid_len]; dsimp only [n] at hjw; omega)]
    · rw [glue_of_not _ _ _ (not_exists.mp hi)]
  simp only [oracleAcceptProb_eq, UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq,
    oracleAcceptProb_eq]
  unfold padVerifierCodes
  simp only [Circuit.run, ofOracleCodes_append, Circuit.eval_append]
  simp only [zero_add] at hcopy1
  rw [hcopy1, hcopy2, hy2_glue, ← embedState_ket,
    ofOracleCodes_shift hmo U (V.gates n) (V.wellFormed n),
    Circuit.eval_mapWires_embedState,
    measureProb_swap_zero_emb hmo (V.width_pos n) U y2]

private theorem computableInPolyTime_shift :
    ComputableInPolyTime (fun p : ℕ × UnitaryOracleGateCode => p.2.shift p.1)
      (encPair encUnary encUnitaryOracleGateCode) encUnitaryOracleGateCode := by
  have hphase : ComputableInPolyTime
      (fun p : ℕ × PhaseGateCode =>
        UnitaryOracleGateCode.gate (p.2.1, p.2.2.1, p.2.2.2.1 + p.1,
          p.2.2.2.2.map (· + p.1)))
      (encPair encUnary encPhaseGateCode) encUnitaryOracleGateCode := by
    have hmap : ComputableInPolyTime
        (fun p : ℕ × PhaseGateCode => p.2.2.2.2.map (· + p.1))
        (encPair encUnary encPhaseGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + q.1)
          (encPair encUnary encUnary) encUnary)
        (by fun_prop) (by fun_prop)
    have hpg : ComputableInPolyTime
        (fun p : ℕ × PhaseGateCode =>
          ((p.2.1, p.2.2.1, p.2.2.2.1 + p.1, p.2.2.2.2.map (· + p.1)) : PhaseGateCode))
        (encPair encUnary encPhaseGateCode) encPhaseGateCode := by
      fun_prop
    exact computableInPolyTime_unitaryOracleGateCode_gate hpg
  have horacle : ComputableInPolyTime
      (fun p : ℕ × (OracleOpKind × Option ℕ × List ℕ) =>
        UnitaryOracleGateCode.oracle p.2.1 (p.2.2.1.map (· + p.1)) (p.2.2.2.map (· + p.1)))
      (encPair encUnary encOracleCallPayload) encUnitaryOracleGateCode := by
    have hopt : ComputableInPolyTime
        (fun p : ℕ × (OracleOpKind × Option ℕ × List ℕ) => p.2.2.1.map (· + p.1))
        (encPair encUnary encOracleCallPayload) (encOption encUnary) :=
      ComputableInPolyTime.optionMapWithInput (by fun_prop) (by fun_prop)
    have hlist : ComputableInPolyTime
        (fun p : ℕ × (OracleOpKind × Option ℕ × List ℕ) => p.2.2.2.map (· + p.1))
        (encPair encUnary encOracleCallPayload) (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + q.1)
          (encPair encUnary encUnary) encUnary)
        (by fun_prop) (by fun_prop)
    have htuple : ComputableInPolyTime
        (fun p : ℕ × (OracleOpKind × Option ℕ × List ℕ) =>
          (p.2.1, p.2.2.1.map (· + p.1), p.2.2.2.map (· + p.1)))
        (encPair encUnary encOracleCallPayload) encOracleCallPayload := by
      fun_prop
    exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp
      htuple).of_enc_eq fun _ => rfl
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun o (c : PhaseGateCode) =>
      UnitaryOracleGateCode.gate (c.1, c.2.1, c.2.2.1 + o, c.2.2.2.map (· + o)))
    (right := fun o (p : OracleOpKind × Option ℕ × List ℕ) =>
      UnitaryOracleGateCode.oracle p.1 (p.2.1.map (· + o)) (p.2.2.map (· + o)))
    hphase horacle
  have hconv : ComputableInPolyTime
      (fun p : ℕ × UnitaryOracleGateCode =>
        (p.1, match p.2 with
          | .gate c => Sum.inl c
          | .oracle k c t => Sum.inr (k, c, t)))
      (encPair encUnary encUnitaryOracleGateCode)
      (encPair encUnary (encSum encPhaseGateCode encOracleCallPayload)) :=
    (ComputableInPolyTime.id' (encIn := encPair encUnary encUnitaryOracleGateCode)).of_enc_eq
      fun ⟨o, g⟩ => by
        cases g <;> simp [encPair_apply, encUnitaryOracleGateCode_gate,
          encUnitaryOracleGateCode_oracle]
  refine (hsum.comp hconv).of_enc_eq fun p => ?_
  rcases p with ⟨o, g⟩
  cases g with
  | gate c =>
    rcases c with ⟨_ | _, fl, t, cs⟩ <;> rfl
  | oracle k c t => rfl

private theorem computableInPolyTime_padVerifierCodes
    {padPre wLen padPost : ℕ → ℕ} {gs : ℕ → List UnitaryOracleGateCode}
    (hpre : ComputableInPolyTime padPre encUnary encUnary)
    (hw : ComputableInPolyTime wLen encUnary encUnary)
    (hpost : ComputableInPolyTime padPost encUnary encUnary)
    (hgs : ComputableInPolyTime gs encUnary (encList encUnitaryOracleGateCode)) :
    ComputableInPolyTime
      (fun n => padVerifierCodes n (padPre n) (wLen n) (padPost n) (gs n))
      encUnary (encList encUnitaryOracleGateCode) := by
  let o : ℕ → ℕ := fun n => n + padPre n + wLen n + padPost n
  have ho : ComputableInPolyTime o encUnary encUnary := by dsimp only [o]; fun_prop
  have hcopyX : ComputableInPolyTime
      (fun n => (List.range n).map fun j =>
        UnitaryOracleGateCode.gate (false, false, o n + j, [j]))
      encUnary (encList encUnitaryOracleGateCode) :=
    ComputableInPolyTime.mapWith
      (by
        have h1 : ComputableInPolyTime
            (fun q : ℕ × ℕ => ((false, false, q.1 + q.2, [q.2]) : PhaseGateCode))
            (encPair encUnary encUnary) encPhaseGateCode := by fun_prop
        exact computableInPolyTime_unitaryOracleGateCode_gate h1)
      ho ComputableInPolyTime.range
  have hcopyW : ComputableInPolyTime
      (fun n => (List.range (wLen n)).map fun j =>
        UnitaryOracleGateCode.gate (false, false, o n + n + j, [n + padPre n + j]))
      encUnary (encList encUnitaryOracleGateCode) :=
    ComputableInPolyTime.mapWith
      (by
        have h1 : ComputableInPolyTime
            (fun q : (ℕ × ℕ) × ℕ => ((false, false, q.1.1 + q.2, [q.1.2 + q.2]) : PhaseGateCode))
            (encPair (encPair encUnary encUnary) encUnary) encPhaseGateCode := by fun_prop
        exact computableInPolyTime_unitaryOracleGateCode_gate h1)
      (by fun_prop : ComputableInPolyTime (fun n => (o n + n, n + padPre n))
        encUnary (encPair encUnary encUnary))
      (ComputableInPolyTime.range.comp hw)
  have hshift : ComputableInPolyTime
      (fun n => (gs n).map (UnitaryOracleGateCode.shift (o n)))
      encUnary (encList encUnitaryOracleGateCode) :=
    ComputableInPolyTime.mapWith computableInPolyTime_shift ho hgs
  have hswap : ComputableInPolyTime (fun n => swapGateCodes 0 (o n))
      encUnary (encList encUnitaryOracleGateCode) := by
    have h1 : ComputableInPolyTime
        (fun a : ℕ => ([UnitaryOracleGateCode.gate (false, false, 0, [a]),
          UnitaryOracleGateCode.gate (false, false, a, [0]),
          UnitaryOracleGateCode.gate (false, false, 0, [a])] : List UnitaryOracleGateCode))
        encUnary (encList encUnitaryOracleGateCode) := by
      have ha : ComputableInPolyTime
          (fun a : ℕ => UnitaryOracleGateCode.gate (false, false, 0, [a]))
          encUnary encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
      have hb : ComputableInPolyTime
          (fun a : ℕ => UnitaryOracleGateCode.gate (false, false, a, [0]))
          encUnary encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
      fun_prop
    have h0 : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by fun_prop
    have hcond : ComputableInPolyTime (fun n => decide (0 = o n)) encUnary encBool :=
      (h0.comp ho).of_enc_eq fun n => by simp [eq_comm]
    exact (hcond.ite' (ComputableInPolyTime.const []) (h1.comp ho)).of_enc_eq fun n => by
      simp [swapGateCodes]
  have happ1 := (ComputableInPolyTime.listAppend encUnitaryOracleGateCode).comp (hcopyX.prod hcopyW)
  have happ2 := (ComputableInPolyTime.listAppend encUnitaryOracleGateCode).comp (happ1.prod hshift)
  have happ3 := (ComputableInPolyTime.listAppend encUnitaryOracleGateCode).comp (happ2.prod hswap)
  exact happ3.of_enc_eq fun n => rfl

/-- Build a verifier with `k'` alternating blocks from a verifier `V` with `k` blocks, padding by
1 leading ignored block (flipping `∃ ↔ ∀`) and trailing ignored blocks on `n ≥ 2`, and hardcoding
the ≤ 3 inputs of length `≤ 1`. -/
private theorem isQuantumAlternatingVerifier_flip_lift (U : QuantumOracle) (q : Bool)
    {k k' : ℕ → ℕ} {p : Polynomial ℕ} {V : UniformUnitaryOracleVerifierFamily}
    {L : PromiseProblem (List Bool)}
    (hV : IsQuantumAlternatingVerifier U q k p V L)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hk' : ComputableInPolyTime k' encUnary encUnary)
    (hle : ∀ n ≥ 2, k n + 1 ≤ k' n) :
    ∃ V' : UniformUnitaryOracleVerifierFamily,
      IsQuantumAlternatingVerifier U (!q) k' p V' L := by
  classical
  let b0 : Bool := decide ([] ∈ L.yes)
  let b10 : Bool := decide ([false] ∈ L.yes)
  let b11 : Bool := decide ([true] ∈ L.yes)
  let z : ℕ → ℕ := fun n => n + k' n * p.eval n
  let padPre : ℕ → ℕ := fun n => p.eval n
  let padPost : ℕ → ℕ := fun n => (k' n - (k n + 1)) * p.eval n
  let o : ℕ → ℕ := fun n => n + padPre n + V.witnessLength n + padPost n
  let smallCodes (n : ℕ) : List UnitaryOracleGateCode :=
    match n with
    | 0 => swapGateCodes 0 (z 0) ++ (if b0 then [.gate (false, false, 0, [])] else [])
    | 1 =>
      let compute : List UnitaryOracleGateCode :=
        match b10, b11 with
        | false, false => []
        | false, true => [.gate (false, false, z 1, [0])]
        | true, false => [.gate (false, false, z 1, [0]), .gate (false, false, z 1, [])]
        | true, true => [.gate (false, false, z 1, [])]
      compute ++ swapGateCodes 0 (z 1)
    | _ => []
  let W : ℕ → ℕ := fun n => if n < 2 then z n + 1 else o n + V.width n
  let G : ℕ → List UnitaryOracleGateCode := fun n =>
    if n < 2 then smallCodes n
    else padVerifierCodes n (padPre n) (V.witnessLength n) (padPost n) (V.gates n)
  have hp_pt : ComputableInPolyTime (fun n => p.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_eval p
  have hz_pt : ComputableInPolyTime z encUnary encUnary := by dsimp only [z]; fun_prop
  have hpre_pt : ComputableInPolyTime padPre encUnary encUnary := hp_pt
  have hpost_pt : ComputableInPolyTime padPost encUnary encUnary := by
    dsimp only [padPost]; fun_prop
  have ho_pt : ComputableInPolyTime o encUnary encUnary := by
    have := V.computableInPolyTime_witnessLength
    dsimp only [o]; fun_prop
  have hW_pt : ComputableInPolyTime W encUnary encUnary := by
    have := V.computableInPolyTime_width
    have hlt : ComputableInPolyTime (fun n : ℕ => decide (n < 2)) encUnary encBool := by fun_prop
    have hW1 : ComputableInPolyTime (fun n => z n + 1) encUnary encUnary := by fun_prop
    have hW2 : ComputableInPolyTime (fun n => o n + V.width n) encUnary encUnary := by fun_prop
    exact (hlt.ite' hW1 hW2).of_enc_eq fun n => by simp [W]
  have hsmall_pt : ComputableInPolyTime smallCodes encUnary (encList encUnitaryOracleGateCode) := by
    have h0 : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by fun_prop
    have h1 : ComputableInPolyTime (fun n : ℕ => decide (n = 1)) encUnary encBool := by fun_prop
    exact (h0.ite' (ComputableInPolyTime.const (smallCodes 0))
      (h1.ite' (ComputableInPolyTime.const (smallCodes 1))
        (ComputableInPolyTime.const []))).of_enc_eq fun n => by
      cases n with
      | zero => rfl
      | succ k => cases k <;> rfl
  have hpad_pt := computableInPolyTime_padVerifierCodes hpre_pt
    V.computableInPolyTime_witnessLength hpost_pt V.computableInPolyTime_gates
  have hG_pt : ComputableInPolyTime G encUnary (encList encUnitaryOracleGateCode) := by
    have hlt : ComputableInPolyTime (fun n : ℕ => decide (n < 2)) encUnary encBool := by fun_prop
    exact (hlt.ite' hsmall_pt hpad_pt).of_enc_eq fun n => by simp [G]
  let V' : UniformUnitaryOracleVerifierFamily :=
    { width := W
      gates := G
      witnessLength := fun n => k' n * p.eval n
      computableInPolyTime_width := hW_pt
      computableInPolyTime_gates := hG_pt
      computableInPolyTime_witnessLength := by fun_prop
      le_width := fun n => by
        dsimp only [W]
        split_ifs with hn
        · dsimp only [z]; omega
        · dsimp only [o]; have := V.width_pos n; omega
      width_pos := fun n => by
        dsimp only [W]
        split_ifs with hn
        · omega
        · have := V.width_pos n; omega
      add_witnessLength_le := fun n => by
        dsimp only [W]
        split_ifs with hn
        · dsimp only [z]; omega
        · have hkn := hle n (by omega)
          have hVw := hV.1 n
          have hprod : k' n * p.eval n = padPre n + V.witnessLength n + padPost n := by
            dsimp only [padPre, padPost]
            rw [hVw]
            have hsum : 1 + k n + (k' n - (k n + 1)) = k' n := by omega
            calc k' n * p.eval n = (1 + k n + (k' n - (k n + 1))) * p.eval n := by rw [hsum]
              _ = p.eval n + k n * p.eval n + (k' n - (k n + 1)) * p.eval n := by ring
          dsimp only [o]
          have := V.width_pos n
          omega
      wellFormed := fun n g hg => by
        dsimp only [W, G] at hg ⊢
        split_ifs at hg ⊢ with hn
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn0 | hn1
          · obtain rfl : n = 0 := by omega
            dsimp only [smallCodes] at hg
            rcases List.mem_append.mp hg with hg | hg
            · exact wellFormed_swapGateCodes (by omega) (by omega) g hg
            · split_ifs at hg
              · rw [List.mem_singleton.mp hg]
                exact ⟨by simp, by simp, by simp⟩
              · cases hg
          · obtain rfl : n = 1 := hn1
            dsimp only [smallCodes] at hg
            have hz1 : 0 < z 1 := by dsimp only [z]; omega
            rcases List.mem_append.mp hg with hg | hg
            · cases hb10 : b10 <;> cases hb11 : b11
              · simp only [hb10, hb11, List.not_mem_nil] at hg
              · simp only [hb10, hb11, List.mem_singleton] at hg
                subst hg
                exact ⟨by simp, by simp; omega, by simp⟩
              · simp only [hb10, hb11, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact ⟨by simp, by simp; omega, by simp⟩
                · exact ⟨by simp, by simp, by simp⟩
              · simp only [hb10, hb11, List.mem_singleton] at hg
                subst hg
                exact ⟨by simp, by simp, by simp⟩
            · exact wellFormed_swapGateCodes (by omega) (by omega) g hg
        · exact wellFormed_padVerifierCodes (V.add_witnessLength_le n) (V.width_pos n)
            (V.wellFormed n) g hg }
  have htriv : ∀ (q0 : Bool) (ns : List ℕ) (P : List Bool → Prop),
      (∀ w, w.length = ns.sum → P w) → Alternation q0 ns P := by
    intro q0 ns
    induction ns generalizing q0 with
    | nil => intro P hP; simpa using hP [] rfl
    | cons m ms ih =>
      intro P hP
      cases q0
      · intro w hw
        exact ih true _ fun v hv => hP (w ++ v) (by simp [hw, hv])
      · refine ⟨List.replicate m false, List.length_replicate,
          ih false _ fun v hv => hP _ (by simp [hv])⟩
  have hlen_congr : ∀ (q0 : Bool) (ns : List ℕ) (P Q : List Bool → Prop),
      (∀ w, w.length = ns.sum → (P w ↔ Q w)) →
      (Alternation q0 ns P ↔ Alternation q0 ns Q) := by
    intro q0 ns
    induction ns generalizing q0 with
    | nil => intro P Q hPQ; simpa using hPQ [] rfl
    | cons m ms ih =>
      intro P Q hPQ
      cases q0
      · refine forall_congr' fun w => imp_congr_right fun hw =>
          ih true _ _ fun v hv => hPQ (w ++ v) (by simp [hw, hv])
      · refine exists_congr fun w => and_congr_right fun hw =>
          ih false _ _ fun v hv => hPQ (w ++ v) (by simp [hw, hv])
  have hsmall_prob : ∀ (x w : List Bool), x.length < 2 →
      w.length = k' x.length * p.eval x.length →
      V'.classicalAcceptProb U x w = if decide (x ∈ L.yes) then 1 else 0 := by
    intro x w hxn hw
    have hlen_xw : (x ++ w).length = z x.length := by simp [z, hw]
    have hm0 : 0 < W x.length := V'.width_pos x.length
    have hzm : z x.length < W x.length := by simp only [W, hxn, ↓reduceIte]; omega
    have hket_acc (y : Fin (W x.length) → Bool) :
        measureProb (ket y) (accepting (W x.length)) = if y ⟨0, hm0⟩ then 1 else 0 := by
      rw [measureProb]
      simp only [ket_apply]
      by_cases hy : y ∈ accepting (W x.length)
      · rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [hy']) (fun h => absurd hy h)]
        simp [(mem_accepting hm0).mp hy]
      · rw [Finset.sum_eq_zero (fun y' hy' => by
          have hne : y' ≠ y := fun h => hy (h ▸ hy')
          simp [hne])]
        have hf : y ⟨0, hm0⟩ = false := by
          cases h0 : y ⟨0, hm0⟩
          · rfl
          · exact absurd ((mem_accepting hm0).mpr h0) hy
        simp [hf]
    have hz_zero : inputState (W x.length) (x ++ w) ⟨z x.length, hzm⟩ = false := by
      simp [inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show (x ++ w).length ≤ z x.length by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hxn with hx0 | hx1
    · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [List.length_nil, List.nil_append] at hm0 hzm hket_acc hz_zero
      have hnot0 : GateCode.toPlacedGate? (W 0) (false, 0, []) =
          some ⟨1, Gate.not, ⟨![⟨0, hm0⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
        simp [GateCode.toPlacedGate?, hm0]
      have hswap0 : (ofOracleCodes (W 0) U (swapGateCodes 0 (z 0))).eval
          (ket (inputState (W 0) w)) =
          ket (Function.update (Function.update (inputState (W 0) w) ⟨0, hm0⟩ false)
            ⟨z 0, hzm⟩ (inputState (W 0) w ⟨0, hm0⟩)) := by
        rw [eval_swapGateCodes_ket hm0 hzm U (inputState (W 0) w), hz_zero]
      have hbit0 : Function.update (Function.update (inputState (W 0) w) ⟨0, hm0⟩ false)
          ⟨z 0, hzm⟩ (inputState (W 0) w ⟨0, hm0⟩) ⟨0, hm0⟩ = false := by
        by_cases hz0 : z 0 = 0
        · have hfin : (⟨z 0, hzm⟩ : Fin (W 0)) = ⟨0, hm0⟩ := Fin.ext hz0
          rw [hfin, Function.update_self, ← hfin, hz_zero]
        · have hne : (⟨0, hm0⟩ : Fin (W 0)) ≠ ⟨z 0, hzm⟩ := fun h => hz0 (congrArg Fin.val h).symm
          rw [Function.update_of_ne hne, Function.update_self]
      cases hb0 : b0
      · have hL : decide ([] ∈ L.yes) = false := hb0
        simp only [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, oracleAcceptProb_eq,
          V', G, List.length_nil, show (0 : ℕ) < 2 by omega, ↓reduceIte, smallCodes, hb0,
          Bool.false_eq_true, List.append_nil, List.nil_append, Circuit.run]
        rw [hswap0, hket_acc, hbit0, hL]
      · have hL : decide ([] ∈ L.yes) = true := hb0
        simp only [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, oracleAcceptProb_eq,
          V', G, List.length_nil, show (0 : ℕ) < 2 by omega, ↓reduceIte, smallCodes, hb0,
          List.nil_append, Circuit.run, ofOracleCodes_append, Circuit.eval_append]
        rw [hswap0]
        have h1 : ofOracleCodes (W 0) U [.gate (false, false, 0, [])] =
            [⟨1, Gate.not, ⟨![⟨0, hm0⟩], fun i j _ => Subsingleton.elim i j⟩⟩] := by
          simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
            UnitaryOracleGateCode.toPlacedGate?_gate,
                PhaseGateCode.toPlacedGate?, hnot0]
        rw [h1, Circuit.eval_cons, Circuit.eval_nil, GateCode.eval_toPlacedGate_ket hnot0 hm0,
          hket_acc, Function.update_self, hbit0, hL]
        rfl
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hx1
      simp only [List.length_singleton] at hm0 hzm hket_acc hz_zero
      have hz1 : 0 < z 1 := by dsimp only [z]; omega
      have hne0z : (⟨0, hm0⟩ : Fin (W 1)) ≠ ⟨z 1, hzm⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hx0_bit : inputState (W 1) ([b] ++ w) ⟨0, hm0⟩ = b := by simp [inputState]
      have hcnot : GateCode.toPlacedGate? (W 1) (false, z 1, [0]) =
          some ⟨2, Gate.cnot, ⟨![⟨0, hm0⟩, ⟨z 1, hzm⟩], by
            intro i j hij; fin_cases i <;> fin_cases j <;>
              first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
        simp [GateCode.toPlacedGate?, hm0, hzm, show 0 ≠ z 1 by omega]
      have hnotz : GateCode.toPlacedGate? (W 1) (false, z 1, []) =
          some ⟨1, Gate.not, ⟨![⟨z 1, hzm⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
        simp [GateCode.toPlacedGate?, hzm]
      have hread0 (y : Fin (W 1) → Bool) : (List.ofFn y).getD 0 false = y ⟨0, hm0⟩ := by
        simp [List.getD_eq_getElem?_getD]
      have hstep_cnot (y : Fin (W 1) → Bool) :
          (ofOracleCodes (W 1) U [.gate (false, false, z 1, [0])]).eval (ket y) =
            ket (Function.update y ⟨z 1, hzm⟩ (y ⟨z 1, hzm⟩ ^^ y ⟨0, hm0⟩)) := by
        have h1 : ofOracleCodes (W 1) U [.gate (false, false, z 1, [0])] =
            [⟨2, Gate.cnot, ⟨![⟨0, hm0⟩, ⟨z 1, hzm⟩], by
              intro i j hij; fin_cases i <;> fin_cases j <;>
                first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩] := by
          simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
            UnitaryOracleGateCode.toPlacedGate?_gate,
                PhaseGateCode.toPlacedGate?, hcnot]
        rw [h1, Circuit.eval_cons, Circuit.eval_nil, GateCode.eval_toPlacedGate_ket hcnot hzm]
        simp only [List.all_cons, List.all_nil, Bool.and_true, hread0]
      have hstep_notz (y : Fin (W 1) → Bool) :
          (ofOracleCodes (W 1) U [.gate (false, false, z 1, [])]).eval (ket y) =
            ket (Function.update y ⟨z 1, hzm⟩ (!y ⟨z 1, hzm⟩)) := by
        have h1 : ofOracleCodes (W 1) U [.gate (false, false, z 1, [])] =
            [⟨1, Gate.not, ⟨![⟨z 1, hzm⟩], fun i j _ => Subsingleton.elim i j⟩⟩] := by
          simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
            UnitaryOracleGateCode.toPlacedGate?_gate,
                PhaseGateCode.toPlacedGate?, hnotz]
        rw [h1, Circuit.eval_cons, Circuit.eval_nil, GateCode.eval_toPlacedGate_ket hnotz hzm]
        simp only [List.all_nil, Bool.xor_true]
      have hswap_acc (y : Fin (W 1) → Bool) :
          measureProb ((ofOracleCodes (W 1) U (swapGateCodes 0 (z 1))).eval (ket y))
            (accepting (W 1)) = if y ⟨z 1, hzm⟩ then 1 else 0 := by
        rw [eval_swapGateCodes_ket hm0 hzm U y, hket_acc, Function.update_of_ne hne0z,
          Function.update_self]
      cases b <;> cases hb10 : b10 <;> cases hb11 : b11
      all_goals
        simp only [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, oracleAcceptProb_eq,
          V', G, List.length_singleton, show (1 : ℕ) < 2 by omega, ↓reduceIte, smallCodes,
          hb10, hb11, Circuit.run, ofOracleCodes_append, Circuit.eval_append]
      · rw [ofOracleCodes_nil, Circuit.eval_nil, hswap_acc, hz_zero]
        have hL : decide ([false] ∈ L.yes) = false := hb10
        rw [hL]
      · rw [hstep_cnot, hswap_acc, Function.update_self, hz_zero, hx0_bit]
        have hL : decide ([false] ∈ L.yes) = false := hb10
        rw [hL]; rfl
      · rw [show ([UnitaryOracleGateCode.gate (false, false, z 1, [0]),
            .gate (false, false, z 1, [])]) =
            [.gate (false, false, z 1, [0])] ++ [.gate (false, false, z 1, [])] from rfl,
          ofOracleCodes_append, Circuit.eval_append, hstep_cnot, hstep_notz, hswap_acc,
          Function.update_self, Function.update_self, hz_zero, hx0_bit]
        have hL : decide ([false] ∈ L.yes) = true := hb10
        rw [hL]; rfl
      · rw [hstep_notz, hswap_acc, Function.update_self, hz_zero]
        have hL : decide ([false] ∈ L.yes) = true := hb10
        rw [hL]; rfl
      · rw [ofOracleCodes_nil, Circuit.eval_nil, hswap_acc, hz_zero]
        have hL : decide ([true] ∈ L.yes) = false := hb11
        rw [hL]
      · rw [hstep_cnot, hswap_acc, Function.update_self, hz_zero, hx0_bit]
        have hL : decide ([true] ∈ L.yes) = true := hb11
        rw [hL]; rfl
      · rw [show ([UnitaryOracleGateCode.gate (false, false, z 1, [0]),
            .gate (false, false, z 1, [])]) =
            [.gate (false, false, z 1, [0])] ++ [.gate (false, false, z 1, [])] from rfl,
          ofOracleCodes_append, Circuit.eval_append, hstep_cnot, hstep_notz, hswap_acc,
          Function.update_self, Function.update_self, hz_zero, hx0_bit]
        have hL : decide ([true] ∈ L.yes) = false := hb11
        rw [hL]; rfl
      · rw [hstep_notz, hswap_acc, Function.update_self, hz_zero]
        have hL : decide ([true] ∈ L.yes) = true := hb11
        rw [hL]; rfl
  refine ⟨V', fun _ => rfl, ?_, ?_⟩
  · intro x hx
    by_cases hxn : x.length < 2
    · exact htriv (!q) _ _ fun w hw => by
        rw [List.sum_replicate, smul_eq_mul] at hw
        rw [hsmall_prob x w hxn hw, decide_eq_true hx]
        norm_num
    · have hkn : k x.length + 1 ≤ k' x.length := hle x.length (by omega)
      have hrep : List.replicate (k' x.length) (p.eval x.length) =
          p.eval x.length ::
            (List.replicate (k x.length) (p.eval x.length) ++
              List.replicate (k' x.length - (k x.length + 1)) (p.eval x.length)) := by
        rw [← List.replicate_add, ← List.replicate_succ]; congr 1; omega
      rw [hrep]
      have hpad := (alternation_append_ignore
        (ms := List.replicate (k' x.length - (k x.length + 1)) (p.eval x.length))).mpr (hV.2.1 x hx)
      have hcons := (alternation_cons_ignore (q := !q) (m := p.eval x.length)).mpr
        (by rw [Bool.not_not]; exact hpad)
      refine (hlen_congr (!q) _ _ _ fun w hw => ?_).mp hcons
      have hwlen : w.length = padPre x.length + V.witnessLength x.length + padPost x.length := by
        simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul] at hw
        rw [hV.1 x.length]; simpa [padPre, padPost, Nat.add_assoc] using hw
      have hacc : V'.classicalAcceptProb U x w =
          V.classicalAcceptProb U x
            ((w.drop (p.eval x.length)).take (V.witnessLength x.length)) := by
        have h := padVerifierCodes_acceptProb V U x (padPre x.length) (padPost x.length) w hwlen
        simpa only [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, V', G, W, hxn,
          ↓reduceIte, padPre, padPost, o] using h
      simp only [List.sum_replicate, smul_eq_mul, hacc, hV.1 x.length]
  · intro x hx
    by_cases hxn : x.length < 2
    · have hxnot : x ∉ L.yes := Set.disjoint_right.mp L.disjoint hx
      exact htriv (!!q) _ _ fun w hw => by
        rw [List.sum_replicate, smul_eq_mul] at hw
        rw [hsmall_prob x w hxn hw, decide_eq_false hxnot]
        norm_num
    · have hkn : k x.length + 1 ≤ k' x.length := hle x.length (by omega)
      have hrep : List.replicate (k' x.length) (p.eval x.length) =
          p.eval x.length ::
            (List.replicate (k x.length) (p.eval x.length) ++
              List.replicate (k' x.length - (k x.length + 1)) (p.eval x.length)) := by
        rw [← List.replicate_add, ← List.replicate_succ]; congr 1; omega
      rw [hrep]
      have hpad := (alternation_append_ignore
        (ms := List.replicate (k' x.length - (k x.length + 1)) (p.eval x.length))).mpr (hV.2.2 x hx)
      have hcons := (alternation_cons_ignore (q := !!q) (m := p.eval x.length)).mpr
        (by rw [Bool.not_not]; exact hpad)
      refine (hlen_congr (!!q) _ _ _ fun w hw => ?_).mp hcons
      have hwlen : w.length = padPre x.length + V.witnessLength x.length + padPost x.length := by
        simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul] at hw
        rw [hV.1 x.length]; simpa [padPre, padPost, Nat.add_assoc] using hw
      have hacc : V'.classicalAcceptProb U x w =
          V.classicalAcceptProb U x
            ((w.drop (p.eval x.length)).take (V.witnessLength x.length)) := by
        have h := padVerifierCodes_acceptProb V U x (padPre x.length) (padPost x.length) w hwlen
        simpa only [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, V', G, W, hxn,
          ↓reduceIte, padPre, padPost, o] using h
      simp only [List.sum_replicate, smul_eq_mul, hacc, hV.1 x.length]

/-- **Definition 2.8 identity**: `QCPH^U = ⋃_i QCΣ_i^U = ⋃_i QCΠ_i^U`. -/
theorem PromiseQCPHWithOracle_eq_iUnion_pi (U : QuantumOracle) :
    PromiseQCPHWithOracle U = ⋃ i : ℕ, PromiseQCPiWithOracle U i := by
  ext L
  simp only [mem_PromiseQCPHWithOracle_iff, Set.mem_iUnion, mem_PromiseQCSigmaWithOracle_iff,
    mem_PromiseQCPiWithOracle_iff]
  constructor
  · rintro ⟨i, p, V, hV⟩
    obtain ⟨V', hV'⟩ := isQuantumAlternatingVerifier_flip_lift U true hV
      (ComputableInPolyTime.const i) (ComputableInPolyTime.const (i + 1)) (fun _ _ => le_rfl)
    exact ⟨i + 1, p, V', hV'⟩
  · rintro ⟨i, p, V, hV⟩
    obtain ⟨V', hV'⟩ := isQuantumAlternatingVerifier_flip_lift U false hV
      (ComputableInPolyTime.const i) (ComputableInPolyTime.const (i + 1)) (fun _ _ => le_rfl)
    exact ⟨i + 1, p, V', hV'⟩

/-- **Definition 2.11 identity**: `polyQCPH^U = ⋃_i polyQCΣ_i^U = ⋃_i polyQCΠ_i^U`. -/
theorem PromisePolyQCPHWithOracle_eq_iUnion_pi (U : QuantumOracle) :
    PromisePolyQCPHWithOracle U = ⋃ i : ℕ, PromisePolyQCPiWithOracle U i := by
  ext L
  simp only [mem_PromisePolyQCPHWithOracle_iff, Set.mem_iUnion,
    mem_PromisePolyQCSigmaWithOracle_iff,
    mem_PromisePolyQCPiWithOracle_iff]
  have hpow_pt (i : ℕ) : ComputableInPolyTime (fun n : ℕ => n ^ i) encUnary encUnary := by
    have := ComputableInPolyTime.unary_eval (Polynomial.X ^ i)
    refine this.of_enc_eq fun n => by simp
  have hpow_le (i : ℕ) : ∀ n ≥ 2, n ^ i + 1 ≤ n ^ (i + 1) := fun n hn => by
    have h1 : 1 ≤ n ^ i := Nat.one_le_pow i n (by omega)
    calc n ^ i + 1 ≤ n ^ i + n ^ i := Nat.add_le_add_left h1 _
      _ = n ^ i * 2 := by ring
      _ ≤ n ^ i * n := Nat.mul_le_mul_left _ hn
      _ = n ^ (i + 1) := by rw [pow_succ]
  constructor
  · rintro ⟨i, p, V, hV⟩
    obtain ⟨V', hV'⟩ := isQuantumAlternatingVerifier_flip_lift U true hV
      (hpow_pt i) (hpow_pt (i + 1)) (hpow_le i)
    exact ⟨i + 1, p, V', hV'⟩
  · rintro ⟨i, p, V, hV⟩
    obtain ⟨V', hV'⟩ := isQuantumAlternatingVerifier_flip_lift U false hV
      (hpow_pt i) (hpow_pt (i + 1)) (hpow_le i)
    exact ⟨i + 1, p, V', hV'⟩

end Papers.arxiv_2504_19470
