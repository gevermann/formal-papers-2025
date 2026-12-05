module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.LayeredCircuit

import Papers.arxiv_2505_00701.BlockPhaseCircuit
import Mathlib.Tactic.Ring

/-!
# Reversible Basis Action Helpers and 5-Gate 2-Qubit Toffoli Decomposition

This module provides reusable computational-basis evaluation lemmas for `LayeredCircuit`
(including `eval_parallelList_disjoint_updates` for parallel disjoint classical-update stages) and
constructs a 5-gate, depth-5, `ArityBounded 2` decomposition of `Cslib.Quantum.Gate.toffoli` via
controlled-`√X`, `CNOT`, and controlled-`√X†` gates.

## Main definitions

* `Papers.arxiv_2505_00701.singlePlacedGate`: single-gate `LayeredCircuit n` constructor with
  transparent depth, gate count, matrix, and arity-bound lemmas.
* `Papers.arxiv_2505_00701.toffoli2QubitCircuit`: 5-gate, depth-5, `ArityBounded 2` circuit
  implementing `Cslib.Quantum.Gate.toffoli`.
* `Papers.arxiv_2505_00701.toffoliOnWires`: `toffoli2QubitCircuit` embedded onto any three
  distinct wires of `Fin n`.

## Main results

* `Papers.arxiv_2505_00701.eval_parallelList_disjoint_updates`: exact computational-basis action
  of a parallel list of pairwise wire-disjoint classical-update circuits.
* `Papers.arxiv_2505_00701.matrix_toffoli2QubitCircuit`:
  `toffoli2QubitCircuit.matrix = Cslib.Quantum.Gate.toffoli`.
* `Papers.arxiv_2505_00701.eval_toffoliOnWires_ket`: computational-basis action of
  `toffoliOnWires`.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum

/-! ### Computational-Basis Action Helpers -/

section BasisHelpers

/-- `LayeredCircuit.eval C` is `unitaryEquiv C.matrix`. -/
theorem layeredCircuit_eval_eq {n : ℕ} (C : LayeredCircuit n) :
    C.eval = unitaryEquiv C.matrix :=
  rfl

/-- Two `Gate n` unitaries agreeing on all computational basis states `|x⟩` are equal. -/
theorem gate_eq_of_eval_ket {n : ℕ} {U V : Gate n}
    (h : ∀ x : Fin n → Bool, unitaryEquiv U (ket x) = unitaryEquiv V (ket x)) : U = V := by
  apply Subtype.ext
  ext y x
  have hxy := congrArg (fun ψ : Qubits n => ψ.ofLp y) (h x)
  simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] using hxy

/-- Action of a placed gate on `|x⟩` when the local gate is a classical permutation `f`. -/
theorem unitaryEquiv_place_ket_of_perm {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k)
    (f : (Fin k → Bool) → Fin k → Bool)
    (hU : ∀ u : Fin k → Bool, unitaryEquiv U (ket u) = ket (f u))
    (x y : Fin n → Bool) (hoff : ∀ j, (¬∃ i, e i = j) → y j = x j)
    (hon : y ∘ e = f (x ∘ e)) :
    unitaryEquiv (place e U) (ket x) = ket y := by
  ext z
  have hcol : ∀ u w : Fin k → Bool, (U : Matrix _ _ ℂ) w u = if w = f u then 1 else 0 := by
    intro u w
    have h1 := congrArg (fun ψ : Qubits k => ψ.ofLp w) (hU u)
    simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] using h1
  have hz_iff : z = y ↔ (∀ j, (¬∃ i, e i = j) → z j = x j) ∧ z ∘ e = f (x ∘ e) := by
    constructor
    · rintro rfl; exact ⟨hoff, hon⟩
    · rintro ⟨hzoff, hzon⟩
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (congrFun hzon i).trans (congrFun hon i).symm
      · exact (hzoff j hj).trans (hoff j hj).symm
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    place_apply, hcol]
  by_cases h1 : ∀ j, (¬∃ i, e i = j) → z j = x j
  · by_cases h2 : z ∘ e = f (x ∘ e)
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hz_iff.mpr ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hz => h2 (hz_iff.mp hz).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun hz => h1 (hz_iff.mp hz).1)]

/-- Action of `C.mapWires e` on `|x⟩` when `C` maps `|u⟩ ↦ |f u⟩` on `Fin k → Bool`. -/
theorem eval_mapWires_ket_of_perm {k n : ℕ} (C : LayeredCircuit k) (e : Fin k ↪ Fin n)
    (f : (Fin k → Bool) → Fin k → Bool)
    (hC : ∀ u : Fin k → Bool, C.eval (ket u) = ket (f u))
    (x y : Fin n → Bool) (hoff : ∀ j, (¬∃ i, e i = j) → y j = x j)
    (hon : y ∘ e = f (x ∘ e)) :
    (C.mapWires e).eval (ket x) = ket y := by
  rw [layeredCircuit_eval_eq, LayeredCircuit.matrix_mapWires]
  exact unitaryEquiv_place_ket_of_perm e C.matrix f hC x y hoff hon

/-- Action of `C.mapWires e` on `|x⟩` for a single input `x` when `C.eval |x ∘ e⟩ = |v⟩`. -/
theorem eval_mapWires_ket_single {k n : ℕ} (C : LayeredCircuit k) (e : Fin k ↪ Fin n)
    {x y : Fin n → Bool} {v : Fin k → Bool}
    (hC : C.eval (ket (x ∘ e)) = ket v)
    (hoff : ∀ j, (¬∃ i, e i = j) → y j = x j) (hon : y ∘ e = v) :
    (C.mapWires e).eval (ket x) = ket y := by
  rw [layeredCircuit_eval_eq] at hC ⊢
  rw [LayeredCircuit.matrix_mapWires]
  ext z
  have hcol : ∀ w : Fin k → Bool, (C.matrix : Matrix _ _ ℂ) w (x ∘ e) = if w = v then 1 else 0 := by
    intro w
    have h1 := congrArg (fun ψ : Qubits k => ψ.ofLp w) hC
    simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] using h1
  have hz_iff : z = y ↔ (∀ j, (¬∃ i, e i = j) → z j = x j) ∧ z ∘ e = v := by
    constructor
    · rintro rfl; exact ⟨hoff, hon⟩
    · rintro ⟨hzoff, hzon⟩
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (congrFun hzon i).trans (congrFun hon i).symm
      · exact (hzoff j hj).trans (hoff j hj).symm
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    place_apply, hcol]
  by_cases h1 : ∀ j, (¬∃ i, e i = j) → z j = x j
  · by_cases h2 : z ∘ e = v
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hz_iff.mpr ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hz => h2 (hz_iff.mp hz).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun hz => h1 (hz_iff.mp hz).1)]

/-- Inverse action: if `C.eval |x⟩ = |y⟩`, then `C.inv.eval |y⟩ = |x⟩`. -/
theorem eval_inv_ket_of_eval_ket {n : ℕ} (C : LayeredCircuit n) {x y : Fin n → Bool}
    (h : C.eval (ket x) = ket y) : C.inv.eval (ket y) = ket x := by
  rw [← h, layeredCircuit_eval_eq, layeredCircuit_eval_eq, LayeredCircuit.matrix_inv,
    ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]

/-- Action of `LayeredCircuit.concat` on a state: `concat (C :: Cs)` applies `C` then
`concat Cs`. -/
theorem eval_concat_cons {n : ℕ} (C : LayeredCircuit n) (Cs : List (LayeredCircuit n))
    (ψ : Qubits n) :
    (LayeredCircuit.concat (C :: Cs)).eval ψ = (LayeredCircuit.concat Cs).eval (C.eval ψ) := by
  rw [layeredCircuit_eval_eq, layeredCircuit_eval_eq, layeredCircuit_eval_eq,
    LayeredCircuit.matrix_concat, List.map_cons, List.reverse_cons, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one, ← LayeredCircuit.matrix_concat, unitaryEquiv_mul]

/-- Action of `LayeredCircuit.concat []` is the identity. -/
@[simp] theorem eval_concat_nil {n : ℕ} (ψ : Qubits n) :
    (LayeredCircuit.concat ([] : List (LayeredCircuit n))).eval ψ = ψ := by
  rw [layeredCircuit_eval_eq, LayeredCircuit.matrix_concat]
  simp

/-- Action of `LayeredCircuit.empty` is the identity. -/
@[simp] theorem eval_empty {n : ℕ} (ψ : Qubits n) :
    (LayeredCircuit.empty (n := n)).eval ψ = ψ := by
  rw [layeredCircuit_eval_eq, LayeredCircuit.matrix_empty]
  simp

/-- Single-gate `LayeredCircuit n` from wire embedding `e` and gate `U`. -/
@[expose] def singlePlacedGate {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) : LayeredCircuit n :=
  ⟨[[⟨k, U, e⟩]], by
    intro L hL
    simp only [List.mem_singleton] at hL
    subst hL
    exact List.pairwise_singleton _ _⟩

/-- Layers of `singlePlacedGate e U`. -/
theorem singlePlacedGate_layers {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) :
    (singlePlacedGate e U).layers = [[⟨k, U, e⟩]] := by rfl

/-- Depth of `singlePlacedGate` is `1`. -/
@[simp] theorem depth_singlePlacedGate {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) :
    (singlePlacedGate e U).depth = 1 :=
  rfl

/-- Gate count of `singlePlacedGate` is `1`. -/
@[simp] theorem gateCount_singlePlacedGate {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) :
    (singlePlacedGate e U).gateCount = 1 := by
  simp [singlePlacedGate_layers, LayeredCircuit.gateCount_eq_length,
    LayeredCircuit.toCircuit_eq_flatten]

/-- Matrix of `singlePlacedGate e U` is `place e U`. -/
@[simp] theorem matrix_singlePlacedGate {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) :
    (singlePlacedGate e U).matrix = place e U := by
  simp [singlePlacedGate_layers, LayeredCircuit.matrix_eq_toCircuit,
    LayeredCircuit.toCircuit_eq_flatten, PlacedGate.matrix]

/-- `singlePlacedGate e U` has arity bounded by `b` whenever `k ≤ b`. -/
theorem arityBounded_singlePlacedGate {k b n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) (hk : k ≤ b) :
    (singlePlacedGate e U).ArityBounded b := by
  intro L hL g hg
  simp only [singlePlacedGate, List.mem_singleton] at hL
  subst hL
  simp only [List.mem_singleton] at hg
  subst hg
  exact hk

/-- Action of `singlePlacedGate e U` is `unitaryEquiv (place e U)`. -/
theorem eval_singlePlacedGate {k n : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) (ψ : Qubits n) :
    (singlePlacedGate e U).eval ψ = unitaryEquiv (place e U) ψ := by
  rw [layeredCircuit_eval_eq, matrix_singlePlacedGate]

/-- Action of `Gate.not` on `|x⟩`: flips bit `0`. -/
theorem eval_not_ket (x : Fin 1 → Bool) :
    unitaryEquiv Gate.not (ket x) = ket (fun _ => !x 0) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
  rfl

/-- Action of `Gate.cnot` on `|x⟩`: flips bit `1` when bit `0` is `true`. -/
theorem eval_cnot_ket (x : Fin 2 → Bool) :
    unitaryEquiv Gate.cnot (ket x) = ket (Function.update x 1 (x 1 ^^ x 0)) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply]
  rfl

/-- Action of `Gate.toffoli` on `|x⟩`: flips bit `2` when bits `0` and `1` are `true`. -/
theorem eval_toffoli_ket (x : Fin 3 → Bool) :
    unitaryEquiv Gate.toffoli (ket x) = ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm_apply]
  rfl

/-- Action of placed `Gate.not` on wire `a`: updates only wire `a` to `!x a`. -/
theorem eval_place_not_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    unitaryEquiv (place (wireSingle a) Gate.not) (ket x) =
      ket (Function.update x a (!x a)) := by
  refine unitaryEquiv_place_ket_of_perm (wireSingle a) Gate.not (fun u _ => !u 0) eval_not_ket
    x _ (fun j hj => ?_) ?_
  · have hja : j ≠ a := fun h => hj ⟨0, by simp [h]⟩
    simp [Function.update, hja]
  · funext i; fin_cases i; simp

/-- Action of placed `Gate.cnot` on wires `(a, b)`: updates only wire `b` to `x b ^^ x a`. -/
theorem eval_place_cnot_ket {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    unitaryEquiv (place (wirePair a b hab) Gate.cnot) (ket x) =
      ket (Function.update x b (x b ^^ x a)) := by
  refine unitaryEquiv_place_ket_of_perm (wirePair a b hab) Gate.cnot
    (fun u => Function.update u 1 (u 1 ^^ u 0)) eval_cnot_ket x _ (fun j hj => ?_) ?_
  · have hjb : j ≠ b := fun h => hj ⟨1, by simp [h]⟩
    simp [Function.update, hjb]
  · funext i; fin_cases i
    · simp [hab]
    · simp

/-- Action of placed `Gate.toffoli` on wires `(a, b, c)`: updates only wire `c` to
`x c ^^ (x a && x b)`. -/
theorem eval_place_toffoli_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    unitaryEquiv (place (wireTriple a b c hab hac hbc) Gate.toffoli) (ket x) =
      ket (Function.update x c (x c ^^ (x a && x b))) := by
  refine unitaryEquiv_place_ket_of_perm (wireTriple a b c hab hac hbc) Gate.toffoli
    (fun u => Function.update u 2 (u 2 ^^ (u 0 && u 1))) eval_toffoli_ket x _ (fun j hj => ?_) ?_
  · have hjc : j ≠ c := fun h => hj ⟨2, by simp [h]⟩
    simp [Function.update, hjc]
  · funext i; fin_cases i
    · simp [hac]
    · simp [hbc]
    · simp

/-- Sequential evaluation of `LayeredCircuit.parallelList`: equals applying each subcircuit
in order. -/
theorem eval_parallelList_eq_foldl {n : ℕ} (Cs : List (LayeredCircuit n))
    (hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint) (ψ : Qubits n) :
    (LayeredCircuit.parallelList Cs hdisj).eval ψ =
      Cs.foldl (fun φ C => C.eval φ) ψ := by
  rw [layeredCircuit_eval_eq, LayeredCircuit.matrix_parallelList]
  induction Cs generalizing ψ with
  | nil => simp
  | cons C Cs ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, unitaryEquiv_mul, List.foldl_cons]
    have htail : Cs.Pairwise LayeredCircuit.WiresDisjoint := (List.pairwise_cons.mp hdisj).2
    rw [ih htail, layeredCircuit_eval_eq]

/-- Generic computational-basis evaluation for a parallel list of pairwise wire-disjoint
subcircuits `F : Fin K → LayeredCircuit n`, where subcircuit `k` reads any state agreeing with
`st₀` off all modified sets `mod k'` and on `mod k`, and overwrites only `mod k` with `target`. -/
theorem eval_parallelList_disjoint_updates {n K : ℕ}
    (F : Fin K → LayeredCircuit n)
    (hdisj : ((List.finRange K).map F).Pairwise LayeredCircuit.WiresDisjoint)
    (mod : Fin K → Fin n → Prop) [∀ k, DecidablePred (mod k)]
    (hmod_disj : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ i, mod k₁ i → ¬mod k₂ i)
    (st₀ target : Fin n → Bool)
    (hstep : ∀ (k : Fin K) (st : Fin n → Bool),
      (∀ i, (∀ k', ¬mod k' i) → st i = st₀ i) →
      (∀ i, mod k i → st i = st₀ i) →
      (F k).eval (ket st) = ket (fun i => if mod k i then target i else st i)) :
    (LayeredCircuit.parallelList ((List.finRange K).map F) hdisj).eval (ket st₀) =
      ket (fun i => by
        classical
        exact if ∃ k : Fin K, mod k i then target i else st₀ i) := by
  classical
  rw [eval_parallelList_eq_foldl]
  have hfold : ∀ (ls : List (Fin K)) (hnd : ls.Nodup) (st : Fin n → Bool),
      (∀ i, (∀ k', ¬mod k' i) → st i = st₀ i) →
      (∀ k ∈ ls, ∀ i, mod k i → st i = st₀ i) →
      (ls.map F).foldl (fun φ C => C.eval φ) (ket st) =
        ket (fun i => if ∃ k ∈ ls, mod k i then target i else st i) := by
    intro ls
    induction ls with
    | nil => intro _ st _ _; simp
    | cons k ks ih =>
      intro hnd st hbase hrem
      obtain ⟨hknot, hndks⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.foldl_cons]
      let st' : Fin n → Bool := fun i => if mod k i then target i else st i
      rw [hstep k st hbase (hrem k List.mem_cons_self)]
      have hbase' : ∀ i, (∀ k', ¬mod k' i) → st' i = st₀ i := fun i hi => by
        simp [st', hi k, hbase i hi]
      have hrem' : ∀ k' ∈ ks, ∀ i, mod k' i → st' i = st₀ i := fun k' hk' i hi => by
        have hne : k ≠ k' := fun h => hknot (h ▸ hk')
        have hnotk : ¬mod k i := fun hk => hmod_disj k k' hne i hk hi
        simp [st', hnotk, hrem k' (List.mem_cons_of_mem k hk') i hi]
      rw [ih hndks st' hbase' hrem']
      congr 1; funext i
      by_cases hki : mod k i
      · have hno : ¬∃ k' ∈ ks, mod k' i := by
          rintro ⟨k', hk', hk'i⟩
          exact hmod_disj k k' (fun h => hknot (h ▸ hk')) i hki hk'i
        simp [st', hki, hno]
      · simp [st', hki]
  rw [hfold (List.finRange K) (List.nodup_finRange K) st₀ (fun _ _ => rfl) (fun _ _ _ _ => rfl)]
  congr 1; funext i
  simp [List.mem_finRange]

/-- Sum of a constant function mapped over `List.finRange K` equals `K * c`. -/
theorem sum_map_const_finRange (K c : ℕ) :
    ((List.finRange K).map fun _ => c).sum = K * c := by
  have h : ∀ (ls : List (Fin K)), (ls.map fun _ => c).sum = ls.length * c := by
    intro ls
    induction ls with
    | nil => simp
    | cons _ ls ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  rw [h, List.length_finRange]

end BasisHelpers

/-! ### 5-Gate 2-Qubit Decomposition of the Toffoli Gate -/

section Toffoli2Qubit

/-- The 1-qubit `V = √X = [[(1+i)/2, (1-i)/2], [(1-i)/2, (1+i)/2]]` matrix. -/
private noncomputable def sqrtXMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun b c => if b = c then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

private theorem sqrtXMatrix_mem_unitaryGroup : sqrtXMatrix ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases b <;> cases c <;>
    simp [sqrtXMatrix, Matrix.star_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

private theorem sqrtXMatrix_mul_self :
    sqrtXMatrix * sqrtXMatrix = Matrix.of fun b c => if b = !c then 1 else 0 := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [sqrtXMatrix] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Controlled 1-qubit unitary matrix `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on 2 qubits. -/
private noncomputable def ctrlSingleMatrix (U : Matrix Bool Bool ℂ) :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun y x =>
    if y 0 ≠ x 0 then 0
    else if x 0 = false then (if y 1 = x 1 then 1 else 0)
    else U (y 1) (x 1)

/-- Controlled 1-qubit unitary gate `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on 2 qubits. -/
private noncomputable def ctrlSingleGate (U : Matrix Bool Bool ℂ)
    (hU : U ∈ unitaryGroup Bool ℂ) : Gate 2 :=
  ⟨ctrlSingleMatrix U, by
    have hU' := Matrix.mem_unitaryGroup_iff.mp hU
    change ctrlSingleMatrix U ∈ unitaryGroup (Fin 2 → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∀ f : (Fin 2 → Bool) → ℂ,
        ∑ z : Fin 2 → Bool, f z =
          ∑ b0 : Bool, ∑ b1 : Bool, f (fun i => if i = 0 then b0 else b1) := fun f => by
      let e : Bool × Bool ≃ (Fin 2 → Bool) :=
        { toFun := fun p i => if i = 0 then p.1 else p.2
          invFun := fun z => (z 0, z 1)
          left_inv := fun ⟨a, b⟩ => by simp
          right_inv := fun z => by funext i; fin_cases i <;> simp }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rfl
    rw [hsum]
    by_cases h0 : y 0 = x 0
    · have hyx : y = x ↔ y 1 = x 1 := by
        constructor
        · intro h; rw [h]
        · intro h1; funext i; fin_cases i
          · exact h0
          · exact h1
      rw [if_congr hyx rfl rfl]
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      cases hx0 : x 0 <;> rw [hx0] at h0
      · simp only [ctrlSingleMatrix, Matrix.of_apply, Matrix.star_apply, h0, hx0, ↓reduceIte,
          ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true, zero_mul,
          add_zero, zero_add]
        cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp
      · have hentry := congrFun (congrFun hU' (y 1)) (x 1)
        rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] at hentry
        simpa [ctrlSingleMatrix, Matrix.star_apply, h0, hx0] using hentry
    · rw [ite_eq_right (fun h => h0 (congrFun h 0))]
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp_all [ctrlSingleMatrix, Matrix.star_apply]⟩

private theorem ctrlSingleGate_apply (U : Matrix Bool Bool ℂ) (hU : U ∈ unitaryGroup Bool ℂ)
    (y x : Fin 2 → Bool) :
    (ctrlSingleGate U hU : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 ≠ x 0 then 0
      else if x 0 = false then (if y 1 = x 1 then 1 else 0)
      else U (y 1) (x 1) :=
  rfl

/-- Controlled-`√X` 2-qubit gate. -/
private noncomputable def ctrlSqrtXGate : Gate 2 :=
  ctrlSingleGate sqrtXMatrix sqrtXMatrix_mem_unitaryGroup

/-- Controlled-`√X†` 2-qubit gate. -/
private noncomputable def ctrlSqrtXAdjGate : Gate 2 :=
  ctrlSingleGate (star sqrtXMatrix) (Unitary.star_mem sqrtXMatrix_mem_unitaryGroup)

private theorem eval_place_ctrlSingleGate_ket {n : ℕ} (U : Matrix Bool Bool ℂ)
    (hU : U ∈ unitaryGroup Bool ℂ) (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    unitaryEquiv (place (wirePair a b hab) (ctrlSingleGate U hU)) (ket x) =
      if x a = false then ket x
      else ∑ d : Bool, U d (x b) • ket (Function.update x b d) := by
  by_cases hxa : x a = false
  · rw [ite_eq_left hxa]
    ext z
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, place_apply, ctrlSingleGate_apply, Function.comp_apply, wirePair_zero,
      wirePair_one]
    by_cases hzx : z = x
    · subst hzx; simp [hxa]
    · rw [ite_eq_right hzx]
      simp only [hxa, ↓reduceIte]
      split_ifs with hoff hza hzb
      · rfl
      · exfalso; apply hzx; funext j
        by_cases hj1 : j = a
        · subst hj1; exact (not_ne_iff.mp hza).trans hxa.symm
        · by_cases hj2 : j = b
          · subst hj2; exact hzb
          · refine hoff j ?_; rintro ⟨i, hi⟩
            fin_cases i
            · exact hj1 (by simpa using hi.symm)
            · exact hj2 (by simpa using hi.symm)
      · rfl
      · rfl
  · rw [ite_eq_right hxa]
    have hxaT : x a = true := by cases h : x a <;> simp_all
    ext z
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, place_apply, ctrlSingleGate_apply, Function.comp_apply, wirePair_zero,
      wirePair_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hupd : ∀ j, j ≠ b → z j = x j
    · have hza : z a = x a := hupd a hab
      have hsum : (∑ d : Bool, if z = Function.update x b d then U d (x b) else 0) =
          U (z b) (x b) := by
        rw [Finset.sum_eq_single (z b)]
        · have hz_eq : z = Function.update x b (z b) := by
            funext j; by_cases hj : j = b
            · subst hj; simp
            · simp [Function.update, hj, hupd j hj]
          rw [ite_eq_left hz_eq]
        · intro d _ hdb
          have hne : z ≠ Function.update x b d := fun h => hdb (by
            have := congrFun h b; simpa using this.symm)
          rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hoff : ∀ j, (¬∃ i, wirePair a b hab i = j) → z j = x j := fun j hj =>
        hupd j (fun h => hj ⟨1, by simp [h]⟩)
      rw [ite_eq_left hoff]
      simp [hza, hxaT]
    · push Not at hupd
      obtain ⟨j₀, hj₀b, hj₀ne⟩ := hupd
      have hsum0 : (∑ d : Bool, if z = Function.update x b d then U d (x b) else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hne : z ≠ Function.update x b d := fun h => hj₀ne (by
          have := congrFun h j₀; simpa [Function.update, hj₀b] using this)
        rw [ite_eq_right hne]
      rw [hsum0]
      by_cases hj₀a : j₀ = a
      · subst hj₀a
        split_ifs with hoff
        · simp
        · rfl
      · rw [ite_eq_right]
        intro hoff
        refine hj₀ne (hoff j₀ ?_)
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hj₀a (by simpa using hi.symm)
        · exact hj₀b (by simpa using hi.symm)

/-- Explicit 5-gate, depth-5, `ArityBounded 2` circuit implementing `Gate.toffoli` via
controlled-`√X`, `CNOT`, and controlled-`√X†`. -/
noncomputable def toffoli2QubitCircuit : LayeredCircuit 3 :=
  LayeredCircuit.concat
    [ singlePlacedGate (wirePair (1 : Fin 3) 2 (by decide)) ctrlSqrtXGate
    , singlePlacedGate (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot
    , singlePlacedGate (wirePair (1 : Fin 3) 2 (by decide)) ctrlSqrtXAdjGate
    , singlePlacedGate (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot
    , singlePlacedGate (wirePair (0 : Fin 3) 2 (by decide)) ctrlSqrtXGate ]

/-- `toffoli2QubitCircuit` has depth `5`. -/
theorem depth_toffoli2QubitCircuit : toffoli2QubitCircuit.depth = 5 := by
  simp [toffoli2QubitCircuit, LayeredCircuit.depth_concat]

/-- `toffoli2QubitCircuit` uses `5` gates. -/
theorem gateCount_toffoli2QubitCircuit : toffoli2QubitCircuit.gateCount = 5 := by
  simp [toffoli2QubitCircuit, LayeredCircuit.gateCount_concat]

/-- `toffoli2QubitCircuit` uses only 2-qubit gates (`ArityBounded 2`). -/
theorem arityBounded_toffoli2QubitCircuit : toffoli2QubitCircuit.ArityBounded 2 := by
  unfold toffoli2QubitCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl <;>
    exact arityBounded_singlePlacedGate _ _ le_rfl

/-- Exact correctness of `toffoli2QubitCircuit`: its unitary matrix equals `Gate.toffoli`. -/
theorem matrix_toffoli2QubitCircuit : toffoli2QubitCircuit.matrix = Gate.toffoli := by
  refine gate_eq_of_eval_ket fun x => ?_
  change toffoli2QubitCircuit.eval (ket x) = unitaryEquiv Gate.toffoli (ket x)
  rw [eval_toffoli_ket]
  unfold toffoli2QubitCircuit
  simp only [eval_concat_cons, eval_concat_nil, eval_singlePlacedGate]
  have hVVadj : star sqrtXMatrix * sqrtXMatrix = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp sqrtXMatrix_mem_unitaryGroup
  have hVadjV : sqrtXMatrix * star sqrtXMatrix = 1 :=
    Matrix.mem_unitaryGroup_iff.mp sqrtXMatrix_mem_unitaryGroup
  have hstep : ∀ (U V : Matrix Bool Bool ℂ) (x₀ : Fin 3 → Bool),
      ∑ d : Bool, U d (x₀ 2) •
        (∑ e : Bool, V e (Function.update x₀ 2 d 2) •
          ket (Function.update (Function.update x₀ 2 d) 2 e)) =
      ∑ e : Bool, (V * U) e (x₀ 2) • ket (Function.update x₀ 2 e) := fun U V x₀ => by
    simp_rw [Function.update_self, Function.update_idem, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hket_id : ∀ (x₀ : Fin 3 → Bool),
      ∑ e : Bool, (1 : Matrix Bool Bool ℂ) e (x₀ 2) • ket (Function.update x₀ 2 e) = ket x₀ := by
    intro x₀
    rw [Fintype.sum_bool]
    cases hx2 : x₀ 2 <;> simp [← hx2]
  have hket_not : ∀ (x₀ : Fin 3 → Bool),
      ∑ e : Bool, (Matrix.of fun b c => if b = !c then (1 : ℂ) else 0) e (x₀ 2) •
          ket (Function.update x₀ 2 e) =
        ket (Function.update x₀ 2 (!x₀ 2)) := by
    intro x₀
    rw [Fintype.sum_bool]
    cases hx2 : x₀ 2 <;> simp
  cases hx0 : x 0 <;> cases hx1 : x 1
  · rw [ctrlSqrtXGate, eval_place_ctrlSingleGate_ket, ite_eq_left hx1, eval_place_cnot_ket]
    have h1 : Function.update x 1 (x 1 ^^ x 0) = x := by
      rw [hx0, hx1]; exact Function.update_eq_self_iff.mpr hx1.symm
    rw [h1, ctrlSqrtXAdjGate, eval_place_ctrlSingleGate_ket, ite_eq_left hx1, eval_place_cnot_ket,
      h1, eval_place_ctrlSingleGate_ket, ite_eq_left hx0]
    simp
  · rw [ctrlSqrtXGate, eval_place_ctrlSingleGate_ket, ite_eq_right (by simp [hx1])]
    simp_rw [map_sum, map_smul]
    have hc1 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot)
          (ket (Function.update x 2 d)) = ket (Function.update x 2 d) := fun d => by
      rw [eval_place_cnot_ket]
      congr 1; funext i; fin_cases i <;> simp [Function.update, hx0, hx1]
    simp_rw [hc1]
    have hc2 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (1 : Fin 3) 2 (by decide)) ctrlSqrtXAdjGate)
          (ket (Function.update x 2 d)) =
        ∑ e : Bool, (star sqrtXMatrix) e (Function.update x 2 d 2) •
          ket (Function.update (Function.update x 2 d) 2 e) := fun d => by
      rw [ctrlSqrtXAdjGate, eval_place_ctrlSingleGate_ket,
        ite_eq_right (by simp [Function.update, hx1])]
    simp_rw [hc2]
    have hcomb : ∑ d : Bool, sqrtXMatrix d (x 2) •
        (∑ e : Bool, (star sqrtXMatrix) e (Function.update x 2 d 2) •
          ket (Function.update (Function.update x 2 d) 2 e)) = ket x := by
      rw [hstep, hVVadj, hket_id]
    have hre1 : ∑ d : Bool, sqrtXMatrix d (x 2) •
        unitaryEquiv (place (wirePair (0 : Fin 3) 2 (by decide))
            (ctrlSingleGate sqrtXMatrix sqrtXMatrix_mem_unitaryGroup))
          (unitaryEquiv (place (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot)
            (∑ e : Bool, (star sqrtXMatrix) e (Function.update x 2 d 2) •
              ket (Function.update (Function.update x 2 d) 2 e))) =
        unitaryEquiv (place (wirePair (0 : Fin 3) 2 (by decide))
            (ctrlSingleGate sqrtXMatrix sqrtXMatrix_mem_unitaryGroup))
          (unitaryEquiv (place (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot)
            (∑ d : Bool, sqrtXMatrix d (x 2) •
              ∑ e : Bool, (star sqrtXMatrix) e (Function.update x 2 d 2) •
                ket (Function.update (Function.update x 2 d) 2 e))) := by
      simp only [map_sum, map_smul]
    rw [hre1, hcomb, eval_place_cnot_ket]
    have h1 : Function.update x 1 (x 1 ^^ x 0) = x := by
      rw [hx0, hx1]; exact Function.update_eq_self_iff.mpr hx1.symm
    rw [h1, eval_place_ctrlSingleGate_ket, ite_eq_left hx0]
    simp
  · rw [ctrlSqrtXGate, eval_place_ctrlSingleGate_ket, ite_eq_left hx1, eval_place_cnot_ket]
    set x' := Function.update x 1 (x 1 ^^ x 0)
    have hx'1 : x' 1 = true := by simp [x', hx0, hx1]
    have hx'2 : x' 2 = x 2 := by simp [x']
    rw [ctrlSqrtXAdjGate, eval_place_ctrlSingleGate_ket, ite_eq_right (by simp [hx'1])]
    simp_rw [map_sum, map_smul]
    have hc1 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot)
          (ket (Function.update x' 2 d)) = ket (Function.update x 2 d) := fun d => by
      rw [eval_place_cnot_ket]
      congr 1; funext i; fin_cases i <;> simp [Function.update, x', hx0, hx1]
    simp_rw [hc1]
    have hc2 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (0 : Fin 3) 2 (by decide))
            (ctrlSingleGate sqrtXMatrix sqrtXMatrix_mem_unitaryGroup))
          (ket (Function.update x 2 d)) =
        ∑ e : Bool, sqrtXMatrix e (Function.update x 2 d 2) •
          ket (Function.update (Function.update x 2 d) 2 e) := fun d => by
      rw [eval_place_ctrlSingleGate_ket, ite_eq_right (by simp [Function.update, hx0])]
    simp_rw [hc2, hx'2]
    rw [hstep, hVadjV, hket_id]
    simp
  · rw [ctrlSqrtXGate, eval_place_ctrlSingleGate_ket, ite_eq_right (by simp [hx1])]
    simp_rw [map_sum, map_smul]
    let x' := Function.update x 1 false
    have hc1 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot)
          (ket (Function.update x 2 d)) = ket (Function.update x' 2 d) := fun d => by
      rw [eval_place_cnot_ket]
      congr 1; funext i; fin_cases i <;> simp [Function.update, x', hx0, hx1]
    have hc2 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (1 : Fin 3) 2 (by decide)) ctrlSqrtXAdjGate)
          (ket (Function.update x' 2 d)) = ket (Function.update x' 2 d) := fun d => by
      rw [ctrlSqrtXAdjGate, eval_place_ctrlSingleGate_ket,
        ite_eq_left (by simp [Function.update, x'])]
    have hc3 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (0 : Fin 3) 1 (by decide)) Gate.cnot)
          (ket (Function.update x' 2 d)) = ket (Function.update x 2 d) := fun d => by
      rw [eval_place_cnot_ket]
      congr 1; funext i; fin_cases i <;> simp [Function.update, x', hx0, hx1]
    have hc4 : ∀ d : Bool,
        unitaryEquiv (place (wirePair (0 : Fin 3) 2 (by decide))
            (ctrlSingleGate sqrtXMatrix sqrtXMatrix_mem_unitaryGroup))
          (ket (Function.update x 2 d)) =
        ∑ e : Bool, sqrtXMatrix e (Function.update x 2 d 2) •
          ket (Function.update (Function.update x 2 d) 2 e) := fun d => by
      rw [eval_place_ctrlSingleGate_ket, ite_eq_right (by simp [Function.update, hx0])]
    simp_rw [hc1, hc2, hc3, hc4]
    rw [hstep, sqrtXMatrix_mul_self, hket_not]
    simp

/-- Helper embedding `toffoli2QubitCircuit` onto any 3 distinct wires `(a, b, c)` of `Fin n`. -/
noncomputable def toffoliOnWires {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : LayeredCircuit n :=
  toffoli2QubitCircuit.mapWires (wireTriple a b c hab hac hbc)

/-- Depth of `toffoliOnWires` is `5`. -/
theorem depth_toffoliOnWires {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (toffoliOnWires a b c hab hac hbc).depth = 5 := by
  rw [toffoliOnWires, LayeredCircuit.depth_mapWires, depth_toffoli2QubitCircuit]

/-- Gate count of `toffoliOnWires` is `5`. -/
theorem gateCount_toffoliOnWires {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (toffoliOnWires a b c hab hac hbc).gateCount = 5 := by
  rw [toffoliOnWires, LayeredCircuit.gateCount_mapWires, gateCount_toffoli2QubitCircuit]

/-- `toffoliOnWires` uses only 2-qubit gates (`ArityBounded 2`). -/
theorem arityBounded_toffoliOnWires {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (toffoliOnWires a b c hab hac hbc).ArityBounded 2 :=
  LayeredCircuit.arityBounded_mapWires _ arityBounded_toffoli2QubitCircuit

/-- Exact basis action of `toffoliOnWires`: flips bit `c` iff bits `a` and `b` are `true`. -/
theorem eval_toffoliOnWires_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    (toffoliOnWires a b c hab hac hbc).eval (ket x) =
      ket (Function.update x c (x c ^^ (x a && x b))) := by
  rw [toffoliOnWires, layeredCircuit_eval_eq, LayeredCircuit.matrix_mapWires,
    matrix_toffoli2QubitCircuit]
  exact eval_place_toffoli_ket a b c hab hac hbc x

end Toffoli2Qubit

end Papers.arxiv_2505_00701
