module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hang Liu, Yuan-Hong Tao, jing-Run Lan,
   Shao-Ming Fei, "Quantum Algorithms for Matrix Operations Based on Unitary Transformations and
   Ancillary State Measurements", arXiv:2501.15137, https://arxiv.org/abs/2501.15137. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15137.RowSwap

/-!
# Elementary `{H, NOT, CNOT, Toffoli}` Circuit for Row Swapping (Section 2.2)

Explicit compilation of Steps 2–6 of the Section 2.2 row-swapping algorithm (`RowSwap.lean`) into
a well-formed `Cslib.Quantum.GateCode` circuit over `{H, NOT, CNOT, Toffoli}` of gate count
`≤ 30 * n + 45` (`O(n)`), using `2 * n + 1` clean scratch ancillas uncomputed back to `|0⟩`.

## Main definitions

* `rowSwapWidth`, `rowSwapScratchWires`: qubit layout on `5 * n + m + 5` wires.
* `rowSwapClassicalCodes`, `rowSwapCodes`: explicit `{H, NOT, CNOT, Toffoli}` circuit.
* `rowSwapWireEquiv`, `rowSwapCircuitInit`: wire-layout equivalence and flat initial state.

## Main results

* `rowSwapCodes_wellFormed`: every gate code in `rowSwapCodes n m k l` is well formed.
* `rowSwap_circuit_complexity`: `rowSwapCodes n m k l` uses exclusively `elementaryGateSet` gates
  with total count `≤ 30 * n + 45` (`O(n)`).
* `rowSwapClassicalCodes_eval_init`, `rowSwap_circuit_correct`: exact equivalence between running
  the elementary circuit and the unitary evolution `rowSwapPhi5` on the `|0001⟩_{B₁ B₂ B₃}` slice.
-/

public section

namespace Papers.arxiv_2501_15137

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-- Total qubit count for the elementary row-swapping circuit:
`R₁` (`n`), `C₁` (`m`), `R₂` (`n`), `C₂` (`n`), `B₁, B₂¹, B₂², B₃` (`4`), and `2 * n + 1` clean
scratch ancillas. -/
abbrev rowSwapWidth (n m : ℕ) : ℕ := 5 * n + m + 5

/-- Scratch ancilla wire indices `[3 * n + m + 4, 5 * n + m + 5)`. -/
def rowSwapScratchWires (n m : ℕ) : List ℕ :=
  (List.range (2 * n + 1)).map fun j ↦ 3 * n + m + 4 + j

/-- Classical reversible part of the Section 2.2 circuit (Steps 2–5: `W^{(1)}`, `W^{(2)}`,
`W^{(3)}`, `W^{(4)}`) over `{NOT, CNOT, Toffoli}`. -/
def rowSwapClassicalCodes (n m : ℕ) (k l : Fin (2 ^ n)) : List GateCode :=
  let kBits := (BitString.equivFin n).symm k
  let lBits := (BitString.equivFin n).symm l
  let b1 := 3 * n + m
  let b21 := 3 * n + m + 1
  let b22 := 3 * n + m + 2
  let b3 := 3 * n + m + 3
  let sc := rowSwapScratchWires n m
  let sc0 := [3 * n + m + 4]
  mcxCodes (regCtrlList (n + m) lBits ++ regCtrlList (2 * n + m) kBits) b1 sc ++
  mcxCodes (regCtrlList 0 kBits ++ regCtrlList (n + m) lBits) b21 sc ++
  mcxCodes (regCtrlList 0 lBits ++ regCtrlList (2 * n + m) kBits) b22 sc ++
  cswapRegCodes b21 0 (2 * n + m) n ++
  cswapRegCodes b22 0 (n + m) n ++
  mcxCodes [(b1, false), (b21, true), (b22, false)] b3 sc0 ++
  mcxCodes [(b1, false), (b21, false), (b22, true)] b3 sc0 ++
  mcxCodes [(b1, true), (b21, false), (b22, false)] b3 sc0

/-- Full elementary `{H, NOT, CNOT, Toffoli}` circuit for Section 2.2 (Steps 2–6). -/
def rowSwapCodes (n m : ℕ) (k l : Fin (2 ^ n)) : List GateCode :=
  rowSwapClassicalCodes n m k l ++ hadamardCodes (3 * n + m) 3

/-- Explicit linear gate-count bound `(rowSwapCodes n m k l).length ≤ 30 * n + 45` (`O(n)`). -/
theorem rowSwapCodes_length_le (n m : ℕ) (k l : Fin (2 ^ n)) :
    (rowSwapCodes n m k l).length ≤ 30 * n + 45 := by
  simp only [rowSwapCodes, rowSwapClassicalCodes, List.length_append, length_hadamardCodes,
    length_cswapRegCodes]
  have h1 := length_mcxCodes_le
    (regCtrlList (n + m) ((BitString.equivFin n).symm l) ++
      regCtrlList (2 * n + m) ((BitString.equivFin n).symm k))
    (3 * n + m) (rowSwapScratchWires n m)
  have h2 := length_mcxCodes_le
    (regCtrlList 0 ((BitString.equivFin n).symm k) ++
      regCtrlList (n + m) ((BitString.equivFin n).symm l))
    (3 * n + m + 1) (rowSwapScratchWires n m)
  have h3 := length_mcxCodes_le
    (regCtrlList 0 ((BitString.equivFin n).symm l) ++
      regCtrlList (2 * n + m) ((BitString.equivFin n).symm k))
    (3 * n + m + 2) (rowSwapScratchWires n m)
  have h4 := length_mcxCodes_le
    [(3 * n + m, false), (3 * n + m + 1, true), (3 * n + m + 2, false)]
    (3 * n + m + 3) [3 * n + m + 4]
  have h5 := length_mcxCodes_le
    [(3 * n + m, false), (3 * n + m + 1, false), (3 * n + m + 2, true)]
    (3 * n + m + 3) [3 * n + m + 4]
  have h6 := length_mcxCodes_le
    [(3 * n + m, true), (3 * n + m + 1, false), (3 * n + m + 2, false)]
    (3 * n + m + 3) [3 * n + m + 4]
  simp only [List.length_append, length_regCtrlList] at h1 h2 h3
  simp only [List.length_cons, List.length_nil] at h4 h5 h6
  omega

private lemma nodup_map_add_swap (o len : ℕ) : ((List.range len).map fun j ↦ o + j).Nodup :=
  List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range

private lemma mem_map_range_iff_swap {o len w : ℕ} :
    w ∈ (List.range len).map (fun j ↦ o + j) ↔ o ≤ w ∧ w < o + len := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨w - o, by omega, by omega⟩

private lemma nodup_two_reg_mcx (t o₁ o₂ n os ns : ℕ)
    (h12 : o₁ + n ≤ o₂) (h2t : o₂ + n ≤ t) (hts : t < os) :
    ((t :: (((List.range n).map fun j ↦ o₁ + j) ++
      ((List.range n).map fun j ↦ o₂ + j))) ++
      ((List.range ns).map fun j ↦ os + j)).Nodup := by
  rw [List.cons_append, List.nodup_cons, List.nodup_append, List.nodup_append]
  refine ⟨?_, ⟨nodup_map_add_swap o₁ n, nodup_map_add_swap o₂ n, ?_⟩,
    nodup_map_add_swap os ns, ?_⟩
  · simp only [List.mem_append, mem_map_range_iff_swap]; omega
  · intro a ha b hb; simp only [mem_map_range_iff_swap] at ha hb; omega
  · intro a ha b hb; simp only [List.mem_append, mem_map_range_iff_swap] at ha hb; omega

private lemma nodup_v_mcx (b1 : ℕ) :
    (([b1 + 3, b1, b1 + 1, b1 + 2] : List ℕ) ++ [b1 + 4]).Nodup := by
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
  omega

/-- Classicality and well-formedness of `rowSwapClassicalCodes`. -/
theorem isClassical_rowSwapClassicalCodes (n m : ℕ) (k l : Fin (2 ^ n)) :
    IsClassical (rowSwapWidth n m) (rowSwapClassicalCodes n m k l) := by
  simp only [rowSwapClassicalCodes, IsClassical.append]
  have hsc_len : (rowSwapScratchWires n m).length = 2 * n + 1 := by simp [rowSwapScratchWires]
  have h1 : IsClassical (rowSwapWidth n m)
      (mcxCodes (regCtrlList (n + m) ((BitString.equivFin n).symm l) ++
        regCtrlList (2 * n + m) ((BitString.equivFin n).symm k))
        (3 * n + m) (rowSwapScratchWires n m)) := by
    refine isClassical_mcxCodes _ _ _ (by simp [hsc_len]; omega) ?_ ?_
    · rw [List.map_append, map_fst_regCtrlList, map_fst_regCtrlList]
      exact nodup_two_reg_mcx (3 * n + m) (n + m) (2 * n + m) n (3 * n + m + 4) (2 * n + 1)
        (by omega) (by omega) (by omega)
    · intro w hw
      simp only [List.map_append, map_fst_regCtrlList, rowSwapScratchWires, List.mem_append,
        List.mem_cons, mem_map_range_iff_swap] at hw
      dsimp only [rowSwapWidth]; omega
  have h2 : IsClassical (rowSwapWidth n m)
      (mcxCodes (regCtrlList 0 ((BitString.equivFin n).symm k) ++
        regCtrlList (n + m) ((BitString.equivFin n).symm l))
        (3 * n + m + 1) (rowSwapScratchWires n m)) := by
    refine isClassical_mcxCodes _ _ _ (by simp [hsc_len]; omega) ?_ ?_
    · rw [List.map_append, map_fst_regCtrlList, map_fst_regCtrlList]
      exact nodup_two_reg_mcx (3 * n + m + 1) 0 (n + m) n (3 * n + m + 4) (2 * n + 1)
        (by omega) (by omega) (by omega)
    · intro w hw
      simp only [List.map_append, map_fst_regCtrlList, rowSwapScratchWires, List.mem_append,
        List.mem_cons, mem_map_range_iff_swap] at hw
      dsimp only [rowSwapWidth]; omega
  have h3 : IsClassical (rowSwapWidth n m)
      (mcxCodes (regCtrlList 0 ((BitString.equivFin n).symm l) ++
        regCtrlList (2 * n + m) ((BitString.equivFin n).symm k))
        (3 * n + m + 2) (rowSwapScratchWires n m)) := by
    refine isClassical_mcxCodes _ _ _ (by simp [hsc_len]; omega) ?_ ?_
    · rw [List.map_append, map_fst_regCtrlList, map_fst_regCtrlList]
      exact nodup_two_reg_mcx (3 * n + m + 2) 0 (2 * n + m) n (3 * n + m + 4) (2 * n + 1)
        (by omega) (by omega) (by omega)
    · intro w hw
      simp only [List.map_append, map_fst_regCtrlList, rowSwapScratchWires, List.mem_append,
        List.mem_cons, mem_map_range_iff_swap] at hw
      dsimp only [rowSwapWidth]; omega
  have h4 : IsClassical (rowSwapWidth n m)
      (cswapRegCodes (3 * n + m + 1) 0 (2 * n + m) n) :=
    isClassical_cswapRegCodes _ _ _ _ (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (by dsimp only [rowSwapWidth]; omega) (by dsimp only [rowSwapWidth]; omega)
      (by dsimp only [rowSwapWidth]; omega)
  have h5 : IsClassical (rowSwapWidth n m)
      (cswapRegCodes (3 * n + m + 2) 0 (n + m) n) :=
    isClassical_cswapRegCodes _ _ _ _ (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (by dsimp only [rowSwapWidth]; omega) (by dsimp only [rowSwapWidth]; omega)
      (by dsimp only [rowSwapWidth]; omega)
  have hv : ∀ a b c : Bool, IsClassical (rowSwapWidth n m)
      (mcxCodes [(3 * n + m, a), (3 * n + m + 1, b), (3 * n + m + 2, c)]
        (3 * n + m + 3) [3 * n + m + 4]) := fun a b c ↦ by
    refine isClassical_mcxCodes _ _ _ (by simp) (nodup_v_mcx (3 * n + m)) fun w hw ↦ ?_
    simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    dsimp only [rowSwapWidth] at hw ⊢
    omega
  exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hv false true false⟩, hv false false true⟩,
    hv true false false⟩

/-- Every gate code in `rowSwapCodes n m k l` is well formed on `rowSwapWidth n m` qubits. -/
theorem rowSwapCodes_wellFormed (n m : ℕ) (k l : Fin (2 ^ n)) :
    ∀ g ∈ rowSwapCodes n m k l, g.WellFormed (rowSwapWidth n m) := by
  intro g hg
  rcases List.mem_append.mp hg with hc | hh
  · exact (isClassical_rowSwapClassicalCodes n m k l g hc).2
  · exact wellFormed_hadamardCodes (W := rowSwapWidth n m)
      (by dsimp only [rowSwapWidth]; omega) g hh

/-- The compiled quantum circuit `Circuit.ofCodes (rowSwapWidth n m) (rowSwapCodes n m k l)` uses
exclusively gates from `elementaryGateSet` and has `≤ 30 * n + 45` gates (`O(n)`). -/
theorem rowSwap_circuit_complexity (n m : ℕ) (k l : Fin (2 ^ n)) :
    (Circuit.ofCodes (rowSwapWidth n m) (rowSwapCodes n m k l)).IsOver elementaryGateSet ∧
    (Circuit.ofCodes (rowSwapWidth n m) (rowSwapCodes n m k l)).length ≤ 30 * n + 45 :=
  ⟨isOver_ofCodes _ _, (length_ofCodes_le _ _).trans (rowSwapCodes_length_le n m k l)⟩

/-- Wire-layout equivalence packing `RowSwapFull n m × BitString (2 * n + 1)` onto
`BitString (rowSwapWidth n m)`. -/
def rowSwapWireEquiv (n m : ℕ) :
    (RowSwapFull n m × BitString (2 * n + 1)) ≃ BitString (rowSwapWidth n m) where
  toFun s q :=
    if h1 : q.val < n then s.1.1.r₁ ⟨q.val, h1⟩
    else if h2 : q.val < n + m then s.1.1.c₁ ⟨q.val - n, by omega⟩
    else if h3 : q.val < 2 * n + m then s.1.1.r₂ ⟨q.val - (n + m), by omega⟩
    else if h4 : q.val < 3 * n + m then s.1.1.c₂ ⟨q.val - (2 * n + m), by omega⟩
    else if h5 : q.val = 3 * n + m then s.1.2.1 0
    else if h6 : q.val = 3 * n + m + 1 then s.1.2.1 1
    else if h7 : q.val = 3 * n + m + 2 then s.1.2.1 2
    else if h8 : q.val = 3 * n + m + 3 then s.1.2.2
    else s.2 ⟨q.val - (3 * n + m + 4), by
      have hq : q.val < 5 * n + m + 5 := q.isLt
      omega⟩
  invFun x :=
    ((⟨fun i ↦ x ⟨i.val, by dsimp only [rowSwapWidth]; omega⟩,
       fun j ↦ x ⟨n + j.val, by dsimp only [rowSwapWidth]; omega⟩,
       fun i ↦ x ⟨n + m + i.val, by dsimp only [rowSwapWidth]; omega⟩,
       fun i ↦ x ⟨2 * n + m + i.val, by dsimp only [rowSwapWidth]; omega⟩⟩,
      (![x ⟨3 * n + m, by dsimp only [rowSwapWidth]; omega⟩,
         x ⟨3 * n + m + 1, by dsimp only [rowSwapWidth]; omega⟩,
         x ⟨3 * n + m + 2, by dsimp only [rowSwapWidth]; omega⟩],
       x ⟨3 * n + m + 3, by dsimp only [rowSwapWidth]; omega⟩)),
     fun i ↦ x ⟨3 * n + m + 4 + i.val, by dsimp only [rowSwapWidth]; omega⟩)
  left_inv s := by
    rcases s with ⟨⟨⟨r₁, c₁, r₂, c₂⟩, ⟨b, b₃⟩⟩, sc⟩
    refine Prod.ext (Prod.ext (RowSwapReg.ext ?_ ?_ ?_ ?_) (Prod.ext ?_ ?_)) ?_
    · funext i; exact dite_eq_left i.isLt
    · funext j; have := j.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · funext i
      match i with
      | 0 =>
        dsimp only
        rw [Matrix.cons_val_zero, dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
      | 1 =>
        dsimp only
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left rfl]
      | 2 =>
        dsimp only
        rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
    · dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left rfl]
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv x := by
    funext q; dsimp only
    by_cases h1 : q.val < n
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]; by_cases h2 : q.val < n + m
      · rw [dite_eq_left h2]; congr 1; apply Fin.ext; dsimp; omega
      · rw [dite_eq_right h2]; by_cases h3 : q.val < 2 * n + m
        · rw [dite_eq_left h3]; congr 1; apply Fin.ext; dsimp; omega
        · rw [dite_eq_right h3]; by_cases h4 : q.val < 3 * n + m
          · rw [dite_eq_left h4]; congr 1; apply Fin.ext; dsimp; omega
          · rw [dite_eq_right h4]; by_cases h5 : q.val = 3 * n + m
            · rw [dite_eq_left h5, Matrix.cons_val_zero]; congr 1; apply Fin.ext; dsimp; omega
            · rw [dite_eq_right h5]; by_cases h6 : q.val = 3 * n + m + 1
              · rw [dite_eq_left h6, Matrix.cons_val_one, Matrix.cons_val_zero]
                congr 1; apply Fin.ext; dsimp; omega
              · rw [dite_eq_right h6]; by_cases h7 : q.val = 3 * n + m + 2
                · rw [dite_eq_left h7, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                  congr 1; apply Fin.ext; dsimp; omega
                · rw [dite_eq_right h7]; by_cases h8 : q.val = 3 * n + m + 3
                  · rw [dite_eq_left h8]; congr 1; apply Fin.ext; dsimp; omega
                  · rw [dite_eq_right h8]; congr 1; apply Fin.ext; dsimp; omega

/-- Initial flat qubit state for the elementary row-swapping circuit:
`|Φ₀⟩ ⊗ |0000⟩_{B₁ B₂ B₃} ⊗ |0^{2n+1}⟩_{scratch}`. -/
noncomputable def rowSwapCircuitInit {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : Qubits (rowSwapWidth n m) :=
  stateEquiv (rowSwapWireEquiv n m)
    (prodState
      (prodState (stateEquiv (rowSwapSysEquiv n m).symm (rowSwapPhi0 A k l))
        (ket (allZeros 3, false)))
      (ket (allZeros (2 * n + 1))))

/-- Classical basis map induced by Steps 2–5 (`W^{(4)} W^{(3)} W^{(2)} W^{(1)}`) on any input
computational basis state `s : RowSwapReg n m` with ancillas initialized to `|0000⟩`. -/
private def rowSwapStepMap {n m : ℕ} (k l : Fin (2 ^ n)) (s : RowSwapReg n m) : RowSwapFull n m :=
  let kBits := (BitString.equivFin n).symm k
  let lBits := (BitString.equivFin n).symm l
  let b0 : Bool := decide (s.r₂ = lBits ∧ s.c₂ = kBits)
  let b1 : Bool := decide (s.r₁ = kBits ∧ s.r₂ = lBits)
  let b2 : Bool := decide (s.r₁ = lBits ∧ s.c₂ = kBits)
  let b : BitString 3 := ![b0, b1, b2]
  let r₁' := if b1 then s.c₂ else s.r₁
  let c₂' := if b1 then s.r₁ else s.c₂
  let r₁'' := if b2 then s.r₂ else r₁'
  let r₂' := if b2 then r₁' else s.r₂
  let b3 : Bool := decide (b = ![true, false, false] ∨ b = ![false, false, true] ∨
    b = ![false, true, false])
  (⟨r₁'', s.c₁, r₂', c₂'⟩, (b, b3))

private lemma eval_classical_apply_swap {W : ℕ} {gs : List GateCode} (hcl : IsClassical W gs)
    (ψ : Qubits W) (y : BitString W) :
    (Circuit.eval (Circuit.ofCodes W gs) ψ).ofLp y =
      ∑ x : BitString W, if y = classicalRun gs x then ψ.ofLp x else 0 := by
  conv_lhs => rw [(sum_smul_ket ψ).symm]
  simp only [map_sum, map_smul, Circuit.eval_ofCodes_ket hcl, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]

/-- Exact computational-basis action of `rowSwapClassicalCodes` on clean ancillas. -/
private lemma rowSwapClassicalCodes_run (n m : ℕ) (k l : Fin (2 ^ n)) (s : RowSwapReg n m) :
    classicalRun (rowSwapClassicalCodes n m k l)
      (rowSwapWireEquiv n m ((s, (allZeros 3, false)), allZeros (2 * n + 1))) =
    rowSwapWireEquiv n m (rowSwapStepMap k l s, allZeros (2 * n + 1)) := by
  rcases s with ⟨r₁, c₁, r₂, c₂⟩
  set kBits := (BitString.equivFin n).symm k
  set lBits := (BitString.equivFin n).symm l
  set b0 : Bool := decide (r₂ = lBits ∧ c₂ = kBits)
  set b1 : Bool := decide (r₁ = kBits ∧ r₂ = lBits)
  set b2 : Bool := decide (r₁ = lBits ∧ c₂ = kBits)
  set b : BitString 3 := ![b0, b1, b2]
  set b3 : Bool := decide (b = ![true, false, false] ∨ b = ![false, false, true] ∨
    b = ![false, true, false])
  set x0 := rowSwapWireEquiv n m
    ((⟨r₁, c₁, r₂, c₂⟩, (allZeros 3, false)), allZeros (2 * n + 1))
  have hx0_r1 : ∀ i : Fin n, readBit x0 i.val = r₁ i := fun i ↦ by
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    exact dite_eq_left i.isLt
  have hx0_c1 : ∀ j : Fin m, readBit x0 (n + j.val) = c₁ j := fun j ↦ by
    have := j.isLt
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  have hx0_r2 : ∀ i : Fin n, readBit x0 (n + m + i.val) = r₂ i := fun i ↦ by
    have := i.isLt
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  have hx0_c2 : ∀ i : Fin n, readBit x0 (2 * n + m + i.val) = c₂ i := fun i ↦ by
    have := i.isLt
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  have hx0_b0 : readBit x0 (3 * n + m) = false := by
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left rfl]
    exact allZeros_apply 3 0
  have hx0_b1 : readBit x0 (3 * n + m + 1) = false := by
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
    exact allZeros_apply 3 1
  have hx0_b2 : readBit x0 (3 * n + m + 2) = false := by
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left rfl]
    exact allZeros_apply 3 2
  have hx0_b3 : readBit x0 (3 * n + m + 3) = false := by
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left rfl]
  have hx0_sc : ∀ a ∈ rowSwapScratchWires n m, readBit x0 a = false := fun a ha ↦ by
    simp only [rowSwapScratchWires, mem_map_range_iff_swap] at ha
    rw [readBit_of_lt _ (by dsimp only [rowSwapWidth]; omega)]
    dsimp only [x0, rowSwapWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
    exact allZeros_apply (2 * n + 1) _
  have hsc_len : (rowSwapScratchWires n m).length = 2 * n + 1 := by simp [rowSwapScratchWires]
  -- Step 2: W1
  set x1 := classicalRun
    (mcxCodes (regCtrlList (n + m) lBits ++ regCtrlList (2 * n + m) kBits)
      (3 * n + m) (rowSwapScratchWires n m)) x0
  have hx1 : ∀ q, readBit x1 q = if q = 3 * n + m then b0 else readBit x0 q := fun q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := rowSwapWidth n m)
      (regCtrlList (n + m) lBits ++ regCtrlList (2 * n + m) kBits)
      (3 * n + m) (rowSwapScratchWires n m)
      (by simp [hsc_len]; omega)
      (by
        rw [List.map_append, map_fst_regCtrlList, map_fst_regCtrlList]
        exact nodup_two_reg_mcx (3 * n + m) (n + m) (2 * n + m) n (3 * n + m + 4) (2 * n + 1)
          (by omega) (by omega) (by omega))
      (fun w hw ↦ by
        simp only [List.map_append, map_fst_regCtrlList, rowSwapScratchWires, List.mem_append,
          List.mem_cons, mem_map_range_iff_swap] at hw
        dsimp only [rowSwapWidth]; omega)
      x0 hx0_sc q
    rw [List.all_append, all_regCtrlList, all_regCtrlList] at h
    have heq1 : (∀ i : Fin n, readBit x0 (n + m + i.val) = lBits i) ↔ r₂ = lBits := by
      simp [hx0_r2, funext_iff]
    have heq2 : (∀ i : Fin n, readBit x0 (2 * n + m + i.val) = kBits i) ↔ c₂ = kBits := by
      simp [hx0_c2, funext_iff]
    have hcond : (decide (∀ i : Fin n, readBit x0 (n + m + i.val) = lBits i) &&
        decide (∀ i : Fin n, readBit x0 (2 * n + m + i.val) = kBits i)) = b0 := by
      dsimp only [b0]
      by_cases p1 : r₂ = lBits <;> by_cases p2 : c₂ = kBits <;> simp [heq1, heq2, p1, p2]
    rw [hx0_b0, hcond, Bool.false_xor] at h
    exact h
  -- Step 3a: W2_1
  set x2 := classicalRun
    (mcxCodes (regCtrlList 0 kBits ++ regCtrlList (n + m) lBits)
      (3 * n + m + 1) (rowSwapScratchWires n m)) x1
  have hx2 : ∀ q, readBit x2 q = if q = 3 * n + m + 1 then b1 else readBit x1 q := fun q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := rowSwapWidth n m)
      (regCtrlList 0 kBits ++ regCtrlList (n + m) lBits)
      (3 * n + m + 1) (rowSwapScratchWires n m)
      (by simp [hsc_len]; omega)
      (by
        rw [List.map_append, map_fst_regCtrlList, map_fst_regCtrlList]
        exact nodup_two_reg_mcx (3 * n + m + 1) 0 (n + m) n (3 * n + m + 4) (2 * n + 1)
          (by omega) (by omega) (by omega))
      (fun w hw ↦ by
        simp only [List.map_append, map_fst_regCtrlList, rowSwapScratchWires, List.mem_append,
          List.mem_cons, mem_map_range_iff_swap] at hw
        dsimp only [rowSwapWidth]; omega)
      x1 (fun a ha ↦ by
        rw [hx1 a]
        have hne : a ≠ 3 * n + m := by
          simp only [rowSwapScratchWires, mem_map_range_iff_swap] at ha; omega
        simp [hne, hx0_sc a ha]) q
    rw [List.all_append, all_regCtrlList, all_regCtrlList] at h
    have hr1' : ∀ i : Fin n, readBit x1 i.val = r₁ i := fun i ↦ by
      rw [hx1 i.val, ite_eq_right_iff.mpr (by omega), hx0_r1 i]
    have hr2' : ∀ i : Fin n, readBit x1 (n + m + i.val) = r₂ i := fun i ↦ by
      rw [hx1 (n + m + i.val), ite_eq_right_iff.mpr (by omega), hx0_r2 i]
    have hcond : (decide (∀ i : Fin n, readBit x1 (0 + i.val) = kBits i) &&
        decide (∀ i : Fin n, readBit x1 (n + m + i.val) = lBits i)) = b1 := by
      dsimp only [b1]
      simp only [zero_add, hr1', hr2', ← funext_iff]
      by_cases p1 : r₁ = kBits <;> by_cases p2 : r₂ = lBits <;> simp [p1, p2]
    have htb : readBit x1 (3 * n + m + 1) = false := by
      rw [hx1, ite_eq_right_iff.mpr (by omega), hx0_b1]
    rw [htb, hcond, Bool.false_xor] at h
    exact h
  -- Step 3b: W2_2
  set x3 := classicalRun
    (mcxCodes (regCtrlList 0 lBits ++ regCtrlList (2 * n + m) kBits)
      (3 * n + m + 2) (rowSwapScratchWires n m)) x2
  have hx3 : ∀ q, readBit x3 q = if q = 3 * n + m + 2 then b2 else readBit x2 q := fun q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := rowSwapWidth n m)
      (regCtrlList 0 lBits ++ regCtrlList (2 * n + m) kBits)
      (3 * n + m + 2) (rowSwapScratchWires n m)
      (by simp [hsc_len]; omega)
      (by
        rw [List.map_append, map_fst_regCtrlList, map_fst_regCtrlList]
        exact nodup_two_reg_mcx (3 * n + m + 2) 0 (2 * n + m) n (3 * n + m + 4) (2 * n + 1)
          (by omega) (by omega) (by omega))
      (fun w hw ↦ by
        simp only [List.map_append, map_fst_regCtrlList, rowSwapScratchWires, List.mem_append,
          List.mem_cons, mem_map_range_iff_swap] at hw
        dsimp only [rowSwapWidth]; omega)
      x2 (fun a ha ↦ by
        rw [hx2 a, ite_eq_right_iff.mpr (by
          simp only [rowSwapScratchWires, mem_map_range_iff_swap] at ha; omega),
          hx1 a, ite_eq_right_iff.mpr (by
          simp only [rowSwapScratchWires, mem_map_range_iff_swap] at ha; omega), hx0_sc a ha]) q
    rw [List.all_append, all_regCtrlList, all_regCtrlList] at h
    have hr1' : ∀ i : Fin n, readBit x2 i.val = r₁ i := fun i ↦ by
      rw [hx2 i.val, ite_eq_right_iff.mpr (by omega), hx1 i.val,
        ite_eq_right_iff.mpr (by omega), hx0_r1 i]
    have hc2' : ∀ i : Fin n, readBit x2 (2 * n + m + i.val) = c₂ i := fun i ↦ by
      rw [hx2 (2 * n + m + i.val), ite_eq_right_iff.mpr (by omega), hx1 (2 * n + m + i.val),
        ite_eq_right_iff.mpr (by omega), hx0_c2 i]
    have hcond : (decide (∀ i : Fin n, readBit x2 (0 + i.val) = lBits i) &&
        decide (∀ i : Fin n, readBit x2 (2 * n + m + i.val) = kBits i)) = b2 := by
      dsimp only [b2]
      simp only [zero_add, hr1', hc2', ← funext_iff]
      by_cases p1 : r₁ = lBits <;> by_cases p2 : c₂ = kBits <;> simp [p1, p2]
    have htb : readBit x2 (3 * n + m + 2) = false := by
      rw [hx2, ite_eq_right_iff.mpr (by omega), hx1, ite_eq_right_iff.mpr (by omega), hx0_b2]
    rw [htb, hcond, Bool.false_xor] at h
    exact h
  -- Step 4a: W3_1 (C-SWAP R₁, C₂ controlled by B₂¹)
  set x4 := classicalRun (cswapRegCodes (3 * n + m + 1) 0 (2 * n + m) n) x3
  have hx4 : ∀ q, readBit x4 q =
      if b1 then
        if q < n then readBit x0 (2 * n + m + q)
        else if 2 * n + m ≤ q ∧ q < 3 * n + m then readBit x0 (q - (2 * n + m))
        else readBit x3 q
      else readBit x3 q := fun q ↦ by
    have h := readBit_classicalRun_cswapRegCodes (W := rowSwapWidth n m)
      (3 * n + m + 1) 0 (2 * n + m) n (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (by dsimp only [rowSwapWidth]; omega) (by dsimp only [rowSwapWidth]; omega) x3 q
    have hctrl : readBit x3 (3 * n + m + 1) = b1 := by
      rw [hx3, ite_eq_right_iff.mpr (by omega), hx2]; simp
    have h3n : 2 * n + m + n = 3 * n + m := by omega
    rw [hctrl, h3n] at h
    cases hb1 : b1
    · simpa [hb1] using h
    · simp only [hb1, ↓reduceIte, zero_le, true_and, Nat.sub_zero, zero_add] at h ⊢
      rw [h]
      split_ifs with hq1 hq2
      · rw [hx3, ite_eq_right_iff.mpr (by omega), hx2, ite_eq_right_iff.mpr (by omega), hx1,
          ite_eq_right_iff.mpr (by omega)]
      · rw [hx3, ite_eq_right_iff.mpr (by omega), hx2, ite_eq_right_iff.mpr (by omega), hx1,
          ite_eq_right_iff.mpr (by omega)]
      · rfl
  -- Step 4b: W3_2 (C-SWAP R₁, R₂ controlled by B₂²)
  set x5 := classicalRun (cswapRegCodes (3 * n + m + 2) 0 (n + m) n) x4
  have hx5 : ∀ q, readBit x5 q =
      if b2 then
        if q < n then readBit x4 (n + m + q)
        else if n + m ≤ q ∧ q < 2 * n + m then readBit x4 (q - (n + m))
        else readBit x4 q
      else readBit x4 q := fun q ↦ by
    have h := readBit_classicalRun_cswapRegCodes (W := rowSwapWidth n m)
      (3 * n + m + 2) 0 (n + m) n (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (by dsimp only [rowSwapWidth]; omega) (by dsimp only [rowSwapWidth]; omega) x4 q
    have hctrl : readBit x4 (3 * n + m + 2) = b2 := by
      rw [hx4]
      split_ifs <;> first | omega | simp [hx3]
    have h2n : n + m + n = 2 * n + m := by omega
    rw [hctrl, h2n] at h
    simpa [zero_le, true_and, Nat.sub_zero, zero_add] using h
  -- Shared ancilla values on x5
  have hx5_b0 : readBit x5 (3 * n + m) = b0 := by
    rw [hx5]; split_ifs <;> first | omega |
      (rw [hx4]; split_ifs <;> first | omega |
        (rw [hx3, ite_eq_right_iff.mpr (by omega), hx2,
          ite_eq_right_iff.mpr (by omega), hx1]; simp))
  have hx5_b1 : readBit x5 (3 * n + m + 1) = b1 := by
    rw [hx5]; split_ifs <;> first | omega |
      (rw [hx4]; split_ifs <;> first | omega |
        (rw [hx3, ite_eq_right_iff.mpr (by omega), hx2]; simp))
  have hx5_b2 : readBit x5 (3 * n + m + 2) = b2 := by
    rw [hx5]; split_ifs <;> first | omega |
      (rw [hx4]; split_ifs <;> first | omega | simp [hx3])
  have hx5_b3 : readBit x5 (3 * n + m + 3) = false := by
    rw [hx5]; split_ifs <;> first | omega |
      (rw [hx4]; split_ifs <;> first | omega |
        (rw [hx3, ite_eq_right_iff.mpr (by omega), hx2, ite_eq_right_iff.mpr (by omega),
          hx1, ite_eq_right_iff.mpr (by omega), hx0_b3]))
  have hx5_sc0 : readBit x5 (3 * n + m + 4) = false := by
    have hmem : 3 * n + m + 4 ∈ rowSwapScratchWires n m := by
      simp only [rowSwapScratchWires, mem_map_range_iff_swap]; omega
    rw [hx5]; split_ifs <;> first | omega |
      (rw [hx4]; split_ifs <;> first | omega |
        (rw [hx3, ite_eq_right_iff.mpr (by omega), hx2, ite_eq_right_iff.mpr (by omega),
          hx1, ite_eq_right_iff.mpr (by omega), hx0_sc _ hmem]))
  -- Step 5: V^{(3)}, V^{(2)}, V^{(1)}
  have hstepV : ∀ (x : BitString (rowSwapWidth n m)) (a₀ a₁ a₂ : Bool),
      readBit x (3 * n + m + 4) = false →
      ∀ q, readBit (classicalRun
          (mcxCodes [(3 * n + m, a₀), (3 * n + m + 1, a₁), (3 * n + m + 2, a₂)]
            (3 * n + m + 3) [3 * n + m + 4]) x) q =
        if q = 3 * n + m + 3 then
          readBit x (3 * n + m + 3) ^^
            ((readBit x (3 * n + m) == a₀) && (readBit x (3 * n + m + 1) == a₁) &&
              (readBit x (3 * n + m + 2) == a₂))
        else readBit x q := fun x a₀ a₁ a₂ hsc q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := rowSwapWidth n m)
      [(3 * n + m, a₀), (3 * n + m + 1, a₁), (3 * n + m + 2, a₂)]
      (3 * n + m + 3) [3 * n + m + 4]
      (by simp) (nodup_v_mcx (3 * n + m))
      (fun w hw ↦ by
        simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        dsimp only [rowSwapWidth] at hw ⊢; omega)
      x (fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact hsc) q
    simpa [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc] using h
  set x6 := classicalRun
    (mcxCodes [(3 * n + m, false), (3 * n + m + 1, true), (3 * n + m + 2, false)]
      (3 * n + m + 3) [3 * n + m + 4]) x5
  have hx6 : ∀ q, readBit x6 q =
      if q = 3 * n + m + 3 then (!b0 && b1 && !b2) else readBit x5 q := fun q ↦ by
    have h := hstepV x5 false true false hx5_sc0 q
    simpa [x6, hx5_b0, hx5_b1, hx5_b2, hx5_b3] using h
  set x7 := classicalRun
    (mcxCodes [(3 * n + m, false), (3 * n + m + 1, false), (3 * n + m + 2, true)]
      (3 * n + m + 3) [3 * n + m + 4]) x6
  have hx7 : ∀ q, readBit x7 q =
      if q = 3 * n + m + 3 then ((!b0 && b1 && !b2) ^^ (!b0 && !b1 && b2))
      else readBit x5 q := fun q ↦ by
    have hsc6 : readBit x6 (3 * n + m + 4) = false := by
      rw [hx6, ite_eq_right_iff.mpr (by omega), hx5_sc0]
    have h := hstepV x6 false false true hsc6 q
    have h60 : readBit x6 (3 * n + m) = b0 := by
      rw [hx6, ite_eq_right_iff.mpr (by omega), hx5_b0]
    have h61 : readBit x6 (3 * n + m + 1) = b1 := by
      rw [hx6, ite_eq_right_iff.mpr (by omega), hx5_b1]
    have h62 : readBit x6 (3 * n + m + 2) = b2 := by
      rw [hx6, ite_eq_right_iff.mpr (by omega), hx5_b2]
    have h63 : readBit x6 (3 * n + m + 3) = (!b0 && b1 && !b2) := by simp [hx6]
    by_cases hq : q = 3 * n + m + 3
    · subst hq; simpa [x7, h60, h61, h62, h63] using h
    · rw [hx6 q, ite_eq_right_iff.mpr (fun he ↦ (hq he).elim)] at h
      simpa [x7, hq] using h
  set x8 := classicalRun
    (mcxCodes [(3 * n + m, true), (3 * n + m + 1, false), (3 * n + m + 2, false)]
      (3 * n + m + 3) [3 * n + m + 4]) x7
  have hx8 : ∀ q, readBit x8 q = if q = 3 * n + m + 3 then b3 else readBit x5 q := fun q ↦ by
    have hsc7 : readBit x7 (3 * n + m + 4) = false := by
      rw [hx7, ite_eq_right_iff.mpr (by omega), hx5_sc0]
    have h := hstepV x7 true false false hsc7 q
    have h70 : readBit x7 (3 * n + m) = b0 := by
      rw [hx7, ite_eq_right_iff.mpr (by omega), hx5_b0]
    have h71 : readBit x7 (3 * n + m + 1) = b1 := by
      rw [hx7, ite_eq_right_iff.mpr (by omega), hx5_b1]
    have h72 : readBit x7 (3 * n + m + 2) = b2 := by
      rw [hx7, ite_eq_right_iff.mpr (by omega), hx5_b2]
    have h73 : readBit x7 (3 * n + m + 3) = ((!b0 && b1 && !b2) ^^ (!b0 && !b1 && b2)) := by
      simp [hx7]
    have hb3_eq : ((!b0 && b1 && !b2) ^^ (!b0 && !b1 && b2) ^^ (b0 && !b1 && !b2)) = b3 := by
      have heq_b : ∀ a₀ a₁ a₂ : Bool,
          (b = ![a₀, a₁, a₂]) ↔ (b0 = a₀ ∧ b1 = a₁ ∧ b2 = a₂) := fun a₀ a₁ a₂ ↦ by
        constructor
        · intro he
          exact ⟨by simpa [b] using congrFun he 0, by simpa [b] using congrFun he 1,
            by simpa [b] using congrFun he 2⟩
        · rintro ⟨rfl, rfl, rfl⟩; rfl
      simp only [b3, heq_b]
      cases b0 <;> cases b1 <;> cases b2 <;> rfl
    by_cases hq : q = 3 * n + m + 3
    · subst hq
      simpa [x8, h70, h71, h72, h73, hb3_eq] using h
    · rw [hx7 q, ite_eq_right_iff.mpr (fun he ↦ (hq he).elim)] at h
      simpa [x8, hq] using h
  -- Assemble x8 = target wire string (linear 9-way dispatch)
  simp only [rowSwapClassicalCodes, classicalRun_append]
  change x8 = rowSwapWireEquiv n m
    ((⟨if b2 then r₂ else if b1 then c₂ else r₁, c₁,
       if b2 then (if b1 then c₂ else r₁) else r₂,
       if b1 then r₁ else c₂⟩, (b, b3)), allZeros (2 * n + 1))
  have hx3_of_lt : ∀ w, w < 3 * n + m → readBit x3 w = readBit x0 w := fun w hw ↦ by
    rw [hx3 w, ite_eq_right_iff.mpr (by omega), hx2 w, ite_eq_right_iff.mpr (by omega),
      hx1 w, ite_eq_right_iff.mpr (by omega)]
  refine funext_readBit fun q ↦ ?_
  by_cases hq : q < rowSwapWidth n m
  · conv_rhs => rw [readBit_of_lt _ hq]
    rw [hx8 q]
    dsimp only [rowSwapWireEquiv, Equiv.coe_fn_mk]
    by_cases h1 : q < n
    · rw [dite_eq_left h1, ite_eq_right_iff.mpr (by omega), hx5 q]
      cases hb2 : b2
      · simp only [Bool.false_eq_true, ↓reduceIte, hx4 q, h1]
        cases hb1 : b1
        · simp only [Bool.false_eq_true, ↓reduceIte, hx3_of_lt q (by omega)]
          exact hx0_r1 ⟨q, h1⟩
        · simp only [↓reduceIte]
          exact hx0_c2 ⟨q, h1⟩
      · simp only [↓reduceIte, h1, hx4 (n + m + q)]
        have hn1 : ¬ (n + m + q < n) := by omega
        have hn2 : ¬ (2 * n + m ≤ n + m + q ∧ n + m + q < 3 * n + m) := by omega
        simp only [hn1, hn2, ↓reduceIte, ite_self, hx3_of_lt (n + m + q) (by omega)]
        exact hx0_r2 ⟨q, h1⟩
    · rw [dite_eq_right h1]; by_cases h2 : q < n + m
      · rw [dite_eq_left h2, ite_eq_right_iff.mpr (by omega), hx5 q]
        have hn1 : ¬ (n + m ≤ q ∧ q < 2 * n + m) := by omega
        have hn2 : ¬ (2 * n + m ≤ q ∧ q < 3 * n + m) := by omega
        simp only [h1, hn1, ↓reduceIte, ite_self, hx4 q, hn2, hx3_of_lt q (by omega)]
        have heq : q = n + (q - n) := by omega
        conv_lhs => rw [heq]
        exact hx0_c1 ⟨q - n, by omega⟩
      · rw [dite_eq_right h2]; by_cases h3 : q < 2 * n + m
        · rw [dite_eq_left h3, ite_eq_right_iff.mpr (by omega), hx5 q]
          cases hb2 : b2
          · have hn2 : ¬ (2 * n + m ≤ q ∧ q < 3 * n + m) := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, hx4 q, h1, hn2, ite_self,
              hx3_of_lt q (by omega)]
            have heq : q = n + m + (q - (n + m)) := by omega
            conv_lhs => rw [heq]
            exact hx0_r2 ⟨q - (n + m), by omega⟩
          · have hq_sub : n + m ≤ q ∧ q < 2 * n + m := by omega
            have hq_lt : q - (n + m) < n := by omega
            simp only [↓reduceIte, h1, hq_sub, hx4 (q - (n + m)), hq_lt]
            cases hb1 : b1
            · simp only [Bool.false_eq_true, ↓reduceIte, hx3_of_lt (q - (n + m)) (by omega)]
              exact hx0_r1 ⟨q - (n + m), hq_lt⟩
            · simp only [↓reduceIte]
              exact hx0_c2 ⟨q - (n + m), hq_lt⟩
        · rw [dite_eq_right h3]; by_cases h4 : q < 3 * n + m
          · rw [dite_eq_left h4, ite_eq_right_iff.mpr (by omega), hx5 q]
            have hnot1 : ¬ (n + m ≤ q ∧ q < 2 * n + m) := by omega
            have hq_sub : 2 * n + m ≤ q ∧ q < 3 * n + m := by omega
            have hq_lt : q - (2 * n + m) < n := by omega
            have heq : q = 2 * n + m + (q - (2 * n + m)) := by omega
            simp only [h1, hnot1, ↓reduceIte, ite_self, hx4 q, hq_sub]
            cases hb1 : b1
            · simp only [Bool.false_eq_true, ↓reduceIte, hx3_of_lt q (by omega)]
              conv_lhs => rw [heq]
              exact hx0_c2 ⟨q - (2 * n + m), hq_lt⟩
            · simp only [↓reduceIte]
              exact hx0_r1 ⟨q - (2 * n + m), hq_lt⟩
          · rw [dite_eq_right h4]; by_cases h5 : q = 3 * n + m
            · subst h5; rw [dite_eq_left rfl, ite_eq_right_iff.mpr (by omega), hx5_b0]; rfl
            · rw [dite_eq_right h5]; by_cases h6 : q = 3 * n + m + 1
              · subst h6; rw [dite_eq_left rfl, ite_eq_right_iff.mpr (by omega), hx5_b1]; rfl
              · rw [dite_eq_right h6]; by_cases h7 : q = 3 * n + m + 2
                · subst h7; rw [dite_eq_left rfl, ite_eq_right_iff.mpr (by omega), hx5_b2]; rfl
                · rw [dite_eq_right h7]; by_cases h8 : q = 3 * n + m + 3
                  · subst h8; rw [dite_eq_left rfl]; simp only [↓reduceIte]
                  · rw [dite_eq_right h8, ite_eq_right_iff.mpr (fun he ↦ (h8 he).elim), hx5 q]
                    have hn1 : ¬ (n + m ≤ q ∧ q < 2 * n + m) := by omega
                    have hn2 : ¬ (2 * n + m ≤ q ∧ q < 3 * n + m) := by omega
                    have hsc_mem : q ∈ rowSwapScratchWires n m := by
                      simp only [rowSwapScratchWires, mem_map_range_iff_swap]
                      dsimp only [rowSwapWidth] at hq; omega
                    have hne5 : q ≠ 3 * n + m := h5
                    have hne6 : q ≠ 3 * n + m + 1 := h6
                    have hne7 : q ≠ 3 * n + m + 2 := h7
                    simp only [h1, hn1, ↓reduceIte, ite_self, hx4 q, hn2,
                      hx3 q, hne7, hx2 q, hne6, hx1 q, hne5, hx0_sc q hsc_mem]
                    exact (allZeros_apply (2 * n + 1) _).symm
  · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]

/-- Exact action of `rowSwapClassicalCodes` on `rowSwapCircuitInit A k l`: it reproduces
`|Φ₄⟩ ⊗ |0^{2n+1}⟩_{scratch}` and uncomputes all `2 * n + 1` scratch ancillas cleanly to `|0⟩`. -/
theorem rowSwapClassicalCodes_eval_init {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) :
    Circuit.eval (Circuit.ofCodes (rowSwapWidth n m) (rowSwapClassicalCodes n m k l))
        (rowSwapCircuitInit A k l) =
      stateEquiv (rowSwapWireEquiv n m)
        (prodState (rowSwapPhi4 A k l) (ket (allZeros (2 * n + 1)))) := by
  have hcl := isClassical_rowSwapClassicalCodes n m k l
  ext y
  rw [eval_classical_apply_swap hcl, stateEquiv_apply, prodState_apply, ket_apply]
  rw [← (rowSwapWireEquiv n m).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcollapse : ∀ s : RowSwapReg n m,
      (∑ anc : BitString 3 × Bool, ∑ sc : BitString (2 * n + 1),
        if y = classicalRun (rowSwapClassicalCodes n m k l) (rowSwapWireEquiv n m ((s, anc), sc))
        then (rowSwapCircuitInit A k l).ofLp (rowSwapWireEquiv n m ((s, anc), sc))
        else 0) =
      if y = classicalRun (rowSwapClassicalCodes n m k l)
          (rowSwapWireEquiv n m ((s, (allZeros 3, false)), allZeros (2 * n + 1))) then
        (rowSwapPhi0 A k l).ofLp ((s.r₁, s.c₁), (s.r₂, s.c₂))
      else 0 := fun s ↦ by
    rw [Finset.sum_eq_single (allZeros 3, false)]
    · rw [Finset.sum_eq_single (allZeros (2 * n + 1))]
      · simp [rowSwapCircuitInit, rowSwapSysEquiv_apply]
      · intro sc _ hsc; simp [rowSwapCircuitInit, hsc]
      · simp
    · intro anc _ hanc
      exact Finset.sum_eq_zero fun sc _ ↦ by simp [rowSwapCircuitInit, hanc]
    · simp
  simp_rw [hcollapse]
  rcases hy : (rowSwapWireEquiv n m).symm y with ⟨⟨⟨r₁, c₁, r₂, c₂⟩, ⟨b, b₃⟩⟩, scy⟩
  have hy_eq : y = rowSwapWireEquiv n m ((⟨r₁, c₁, r₂, c₂⟩, (b, b₃)), scy) := by
    rw [← hy]; exact ((rowSwapWireEquiv n m).apply_symm_apply y).symm
  set s₀ : RowSwapReg n m :=
    ⟨if b 1 then c₂ else if b 2 then r₂ else r₁, c₁,
     if b 2 then r₁ else r₂,
     if b 1 then (if b 2 then r₂ else r₁) else c₂⟩
  rw [Finset.sum_eq_single s₀]
  · rw [rowSwapClassicalCodes_run n m k l s₀, hy_eq, rowSwapPhi4_apply, rowSwapPhi3_apply,
      rowSwapPhi2_apply]
    simp only [(rowSwapWireEquiv n m).injective.eq_iff]
    by_cases hsc : scy = allZeros (2 * n + 1)
    · subst hsc
      simp only [Prod.mk.injEq, and_true, ↓reduceIte, mul_one]
      have hiff :
          ((⟨r₁, c₁, r₂, c₂⟩, (b, b₃)) = rowSwapStepMap k l s₀) ↔
          (b 0 = decide (s₀.r₂ = (BitString.equivFin n).symm l ∧
              s₀.c₂ = (BitString.equivFin n).symm k) ∧
           b 1 = decide (s₀.r₁ = (BitString.equivFin n).symm k ∧
              s₀.r₂ = (BitString.equivFin n).symm l) ∧
           b 2 = decide (s₀.r₁ = (BitString.equivFin n).symm l ∧
              s₀.c₂ = (BitString.equivFin n).symm k) ∧
           b₃ = decide (b = ![true, false, false] ∨ b = ![false, false, true] ∨
              b = ![false, true, false])) := by
        constructor
        · intro hEq
          have hb_eq : b = (rowSwapStepMap k l s₀).2.1 := congrArg (fun u ↦ u.2.1) hEq
          have hb3_eq : b₃ = (rowSwapStepMap k l s₀).2.2 := congrArg (fun u ↦ u.2.2) hEq
          refine ⟨by simpa [rowSwapStepMap] using congrFun hb_eq 0,
            by simpa [rowSwapStepMap] using congrFun hb_eq 1,
            by simpa [rowSwapStepMap] using congrFun hb_eq 2, ?_⟩
          dsimp only [rowSwapStepMap] at hb_eq hb3_eq
          rw [← hb_eq] at hb3_eq
          exact hb3_eq
        · rintro ⟨h0, h1, h2, h3⟩
          have hb_eq : b = ![b 0, b 1, b 2] := by funext i; fin_cases i <;> rfl
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only [rowSwapStepMap, s₀]
            rw [← h1, ← h2]
            cases b 1 <;> cases b 2 <;> rfl
          · dsimp only [rowSwapStepMap]
            rw [← h0, ← h1, ← h2]; exact hb_eq
          · dsimp only [rowSwapStepMap]
            rw [← h0, ← h1, ← h2, ← hb_eq]; exact h3
      simp only [hiff]
      by_cases h3 : b₃ = decide (b = ![true, false, false] ∨ b = ![false, false, true] ∨
          b = ![false, true, false])
      · simp only [h3, and_true, ↓reduceIte, mul_one]; rfl
      · simp only [h3, and_false, ↓reduceIte, mul_zero]
    · simp [hsc]
  · intro s _ hs
    rw [rowSwapClassicalCodes_run n m k l s, hy_eq]
    simp only [(rowSwapWireEquiv n m).injective.eq_iff]
    have hne : ((⟨r₁, c₁, r₂, c₂⟩, (b, b₃)), scy) ≠
        (rowSwapStepMap k l s, allZeros (2 * n + 1)) := by
      intro hEq
      apply hs
      have h1 : (⟨r₁, c₁, r₂, c₂⟩ : RowSwapReg n m) = (rowSwapStepMap k l s).1 :=
        congrArg (fun u ↦ u.1.1) hEq
      have hb_eq : b = (rowSwapStepMap k l s).2.1 := congrArg (fun u ↦ u.1.2.1) hEq
      have hb1 : b 1 = decide (s.r₁ = (BitString.equivFin n).symm k ∧
          s.r₂ = (BitString.equivFin n).symm l) := by simpa [rowSwapStepMap] using congrFun hb_eq 1
      have hb2 : b 2 = decide (s.r₁ = (BitString.equivFin n).symm l ∧
          s.c₂ = (BitString.equivFin n).symm k) := by simpa [rowSwapStepMap] using congrFun hb_eq 2
      have hr1 := congrArg RowSwapReg.r₁ h1
      have hc1 := congrArg RowSwapReg.c₁ h1
      have hr2 := congrArg RowSwapReg.r₂ h1
      have hc2 := congrArg RowSwapReg.c₂ h1
      dsimp only [rowSwapStepMap] at hr1 hc1 hr2 hc2
      rw [← hb1, ← hb2] at hr1
      rw [← hb1, ← hb2] at hr2
      rw [← hb1] at hc2
      refine RowSwapReg.ext ?_ hc1.symm ?_ ?_ <;>
        (simp only [s₀, hr1, hr2, hc2]; cases b 1 <;> cases b 2 <;> simp)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  · simp

/-- **Full elementary circuit correctness for Section 2.2**: running the `O(n)`-gate
`{H, NOT, CNOT, Toffoli}` circuit `rowSwapCodes n m k l` on `rowSwapCircuitInit A k l` reproduces
the exact final state `|Φ₅⟩ ⊗ |0^{2n+1}⟩_{scratch}` on the `|0001⟩_{B₁ B₂ B₃}` measurement slice
(with zero amplitude on non-zero scratch states). -/
theorem rowSwap_circuit_correct {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) (r₁ : BitString n) (c₁ : BitString m)
    (r₂ c₂ : BitString n) (sc : BitString (2 * n + 1)) :
    (Circuit.eval (Circuit.ofCodes (rowSwapWidth n m) (rowSwapCodes n m k l))
        (rowSwapCircuitInit A k l)).ofLp
      (rowSwapWireEquiv n m ((⟨r₁, c₁, r₂, c₂⟩, (allZeros 3, true)), sc)) =
      if sc = allZeros (2 * n + 1) then
        (ancillaCondState (allZeros 3, true) (rowSwapPhi5 A k l)).ofLp ((r₁, c₁), (r₂, c₂))
      else 0 := by
  rw [rowSwapCodes, Circuit.ofCodes_append, Circuit.eval_append,
    rowSwapClassicalCodes_eval_init A k l]
  have hblk : (3 * n + m) + 3 ≤ rowSwapWidth n m := by dsimp only [rowSwapWidth]; omega
  set y := rowSwapWireEquiv n m ((⟨r₁, c₁, r₂, c₂⟩, (allZeros 3, true)), sc)
  have hy : ∀ i : Fin 3, y (blockEmb (3 * n + m) hblk i) = false := fun i ↦ by
    have hval := blockEmb_apply_val (3 * n + m) hblk i
    fin_cases i
    · dsimp only at hval ⊢
      dsimp only [y, rowSwapWireEquiv, Equiv.coe_fn_mk]
      simp only [hval, zero_add]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left trivial]
      exact allZeros_apply 3 0
    · dsimp only at hval ⊢
      dsimp only [y, rowSwapWireEquiv, Equiv.coe_fn_mk]
      simp only [hval]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact allZeros_apply 3 1
    · dsimp only at hval ⊢
      dsimp only [y, rowSwapWireEquiv, Equiv.coe_fn_mk]
      simp only [hval]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      exact allZeros_apply 3 2
  rw [eval_hadamardCodes_apply_zero hblk _ y hy]
  have hglue : ∀ r : BitString 3,
      glue (blockEmb (3 * n + m) hblk) r y =
        rowSwapWireEquiv n m ((⟨r₁, c₁, r₂, c₂⟩, (r, true)), sc) := fun r ↦ by
    funext q
    rw [glue_blockEmb_apply]
    by_cases hq : 3 * n + m ≤ (q : ℕ) ∧ (q : ℕ) < 3 * n + m + 3
    · rw [dite_eq_left hq]
      dsimp only [rowSwapWireEquiv, Equiv.coe_fn_mk]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      by_cases h5 : q.val = 3 * n + m
      · rw [dite_eq_left h5]; congr 1; apply Fin.ext; dsimp; omega
      · rw [dite_eq_right h5]; by_cases h6 : q.val = 3 * n + m + 1
        · rw [dite_eq_left h6]; congr 1; apply Fin.ext; dsimp; omega
        · rw [dite_eq_right h6, dite_eq_left (by omega)]; congr 1; apply Fin.ext; dsimp; omega
    · rw [dite_eq_right hq]
      dsimp only [y, rowSwapWireEquiv, Equiv.coe_fn_mk]
      by_cases h1 : q.val < n
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1]; by_cases h2 : q.val < n + m
        · rw [dite_eq_left h2, dite_eq_left h2]
        · rw [dite_eq_right h2, dite_eq_right h2]; by_cases h3 : q.val < 2 * n + m
          · rw [dite_eq_left h3, dite_eq_left h3]
          · rw [dite_eq_right h3, dite_eq_right h3]; by_cases h4 : q.val < 3 * n + m
            · rw [dite_eq_left h4, dite_eq_left h4]
            · rw [dite_eq_right h4, dite_eq_right h4]
              simp only [dite_eq_right (show ¬ q.val = 3 * n + m by omega),
                dite_eq_right (show ¬ q.val = 3 * n + m + 1 by omega),
                dite_eq_right (show ¬ q.val = 3 * n + m + 2 by omega)]
  simp_rw [hglue, stateEquiv_apply, Equiv.symm_apply_apply, prodState_apply, ket_apply]
  by_cases hsc : sc = allZeros (2 * n + 1)
  · simp only [hsc, ↓reduceIte, mul_one]
    exact (rowSwapPhi5_apply_allZeros A k l r₁ c₁ r₂ c₂ true).symm
  · simp [hsc]

end Papers.arxiv_2501_15137
