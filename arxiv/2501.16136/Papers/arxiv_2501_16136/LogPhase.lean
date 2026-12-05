module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Quantum binary field
   multiplication with subquadratic Toffoli gate count and low space-time cost",
   arXiv:2501.16136, https://arxiv.org/abs/2501.16136. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16136.MultiplierWrapper

import Mathlib.Tactic.Ring

/-!
# Section 4 Fully-Parallel Logarithmic-Depth Recursive Phase Core

This module constructs the fully-parallel logarithmic-depth recursive phase circuit
`logDepthPhaseCircuit k` required by Section 4 (`main.tex:73, 97, 597`) for logarithmic-depth
binary field multiplication over trinomials and equally spaced polynomials.

Using a depth-3 parallel CNOT preparation circuit (`prepThreeCallsCircuit k`), all three recursive
calls of Theorem 1 execute simultaneously on pairwise-disjoint wire blocks, yielding:
* exact depth `6 * k + 1 = O(log_2 N)` for `N = 2^k`,
* exact CCZ count `3^k = O(N^{log_2 3})`,
* exact internal ancilla count `4 * (3^k - 2^k) = O(N^{log_2 3})`.

## Main definitions

* `Papers.arxiv_2501_16136.logPhaseAncillas`: `4 * (3^k - 2^k)` internal phase ancillas.
* `Papers.arxiv_2501_16136.prepThreeCallsCircuit`: depth-3 parallel CNOT preparation for all
  three Theorem 1 calls simultaneously.
* `Papers.arxiv_2501_16136.logDepthPhaseCircuit`: Section 4 logarithmic-depth recursive phase
  circuit.

## Main results

* `Papers.arxiv_2501_16136.eval_logDepthPhaseCircuit_ket`, `depth_logDepthPhaseCircuit`,
  `cczCount_logDepthPhaseCircuit`, `logPhaseAncillas_eq`: exact diagonal phase semantics and exact
  depth, CCZ, and ancilla counts.
-/

public section

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Polynomial Finset

/-- Internal ancilla count of the Section 4 fully-parallel logarithmic-depth phase circuit:
`4 * (3^k - 2^k) = O(3^k)`. -/
def logPhaseAncillas : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * 2 ^ k + 3 * logPhaseAncillas k

theorem logPhaseAncillas_eq (k : ℕ) : logPhaseAncillas k = 4 * (3 ^ k - 2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [logPhaseAncillas, ih]
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := two_pow_succ k
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := Nat.pow_succ'
    omega

private theorem logWires_eq (k : ℕ) :
    12 * 2 ^ k + 3 * logPhaseAncillas k = 4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1) := by
  simp only [logPhaseAncillas, two_pow_succ k]
  omega

/-- Depth-3 CNOT preparation circuit enabling all three Theorem 1 recursive calls to execute
simultaneously on 12 pairwise-disjoint `2^k`-qubit blocks. -/
def prepThreeCallsCircuit (k : ℕ) :
    LayeredCircuit (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)) :=
  let m := 2 ^ k
  let W := 4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)
  have hW : 12 * m ≤ W := by have := logWires_eq k; omega
  let eAL := sliceEmb 0 m W (by omega)
  let eAR := sliceEmb m m W (by omega)
  let eBL := sliceEmb (2 * m) m W (by omega)
  let eBR := sliceEmb (3 * m) m W (by omega)
  let eCL := sliceEmb (4 * m) m W (by omega)
  let eCR := sliceEmb (5 * m) m W (by omega)
  let eC'L := sliceEmb (6 * m) m W (by omega)
  let eC'R := sliceEmb (7 * m) m W (by omega)
  let eFA := sliceEmb (8 * m) m W (by omega)
  let eFB := sliceEmb (9 * m) m W (by omega)
  let eFC := sliceEmb (10 * m) m W (by omega)
  let eFC' := sliceEmb (11 * m) m W (by omega)
  -- Layer 1: A_L→fA, B_L→fB, C_R→C_L, C'_L→C'_R
  let a1 := regCnotLayer eAL eFA (sliceEmb_ne _ _ (Or.inl (by omega)))
  let b1 := regCnotLayer eBL eFB (sliceEmb_ne _ _ (Or.inl (by omega)))
  let c1 := regCnotLayer eCR eCL (sliceEmb_ne _ _ (Or.inr (by omega)))
  let d1 := regCnotLayer eC'L eC'R (sliceEmb_ne _ _ (Or.inl (by omega)))
  have h1ab : Disjoint a1.wires b1.wires :=
    disjoint_regCnotLayer_slices
      ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
  have h1cd : Disjoint c1.wires d1.wires :=
    disjoint_regCnotLayer_slices
      ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have h1abcd : Disjoint (a1.merge b1 h1ab).wires (c1.merge d1 h1cd).wires := by
    rw [GateLayer.wires_merge, GateLayer.wires_merge]
    refine Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (by omega), Or.inr (by omega)⟩,
         disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (by omega), Or.inr (by omega)⟩⟩,
       Finset.disjoint_union_right.mpr
        ⟨disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (by omega), Or.inr (by omega)⟩,
         disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (by omega), Or.inr (by omega)⟩⟩⟩
  let layer1 := (a1.merge b1 h1ab).merge (c1.merge d1 h1cd) h1abcd
  -- Layer 2: A_R→A_L, B_R→B_L, C_R→fC, C'_L→fC'
  let a2 := regCnotLayer eAR eAL (sliceEmb_ne _ _ (Or.inr (by omega)))
  let b2 := regCnotLayer eBR eBL (sliceEmb_ne _ _ (Or.inr (by omega)))
  let c2 := regCnotLayer eCR eFC (sliceEmb_ne _ _ (Or.inl (by omega)))
  let d2 := regCnotLayer eC'L eFC' (sliceEmb_ne _ _ (Or.inl (by omega)))
  have h2ab : Disjoint a2.wires b2.wires :=
    disjoint_regCnotLayer_slices
      ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have h2cd : Disjoint c2.wires d2.wires :=
    disjoint_regCnotLayer_slices
      ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
  have h2abcd : Disjoint (a2.merge b2 h2ab).wires (c2.merge d2 h2cd).wires := by
    rw [GateLayer.wires_merge, GateLayer.wires_merge]
    refine Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩,
         disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩⟩,
       Finset.disjoint_union_right.mpr
        ⟨disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩,
         disjoint_regCnotLayer_slices
            ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩⟩⟩
  let layer2 := (a2.merge b2 h2ab).merge (c2.merge d2 h2cd) h2abcd
  -- Layer 3: C'_L→fC, C_R→fC'
  let c3 := regCnotLayer eC'L eFC (sliceEmb_ne _ _ (Or.inl (by omega)))
  let d3 := regCnotLayer eCR eFC' (sliceEmb_ne _ _ (Or.inl (by omega)))
  have h3cd : Disjoint c3.wires d3.wires :=
    disjoint_regCnotLayer_slices
      ⟨Or.inr (by omega), Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
  let layer3 := c3.merge d3 h3cd
  (LayeredCircuit.ofLayer layer1).append
    ((LayeredCircuit.ofLayer layer2).append (LayeredCircuit.ofLayer layer3))

theorem depth_prepThreeCallsCircuit (k : ℕ) : (prepThreeCallsCircuit k).depth = 3 := by
  simp [prepThreeCallsCircuit]

theorem isCnotOnly_prepThreeCallsCircuit (k : ℕ) : (prepThreeCallsCircuit k).IsCnotOnly :=
  LayeredCircuit.isCnotOnly_append
    (LayeredCircuit.isCnotOnly_ofLayer
      (GateLayer.isCnotOnly_merge _
        (GateLayer.isCnotOnly_merge _ (isCnotOnly_regCnotLayer _ _ _)
          (isCnotOnly_regCnotLayer _ _ _))
        (GateLayer.isCnotOnly_merge _ (isCnotOnly_regCnotLayer _ _ _)
          (isCnotOnly_regCnotLayer _ _ _))))
    (LayeredCircuit.isCnotOnly_append
      (LayeredCircuit.isCnotOnly_ofLayer
        (GateLayer.isCnotOnly_merge _
          (GateLayer.isCnotOnly_merge _ (isCnotOnly_regCnotLayer _ _ _)
            (isCnotOnly_regCnotLayer _ _ _))
          (GateLayer.isCnotOnly_merge _ (isCnotOnly_regCnotLayer _ _ _)
            (isCnotOnly_regCnotLayer _ _ _))))
      (LayeredCircuit.isCnotOnly_ofLayer
        (GateLayer.isCnotOnly_merge _ (isCnotOnly_regCnotLayer _ _ _)
          (isCnotOnly_regCnotLayer _ _ _))))

/-- Explicit post-state of `prepThreeCallsCircuit k`. -/
def prepThreeState (k : ℕ) (x : Fin (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)) → Bool) :
    Fin (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)) → Bool :=
  let m := 2 ^ k
  have hW : 12 * m ≤ 4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1) := by have := logWires_eq k; omega
  fun w ↦
    if h1 : (w : ℕ) < m then x w ^^ x ⟨m + w, by omega⟩
    else if h2 : 2 * m ≤ (w : ℕ) ∧ (w : ℕ) < 3 * m then
      x w ^^ x ⟨3 * m + ((w : ℕ) - 2 * m), by omega⟩
    else if h3 : 4 * m ≤ (w : ℕ) ∧ (w : ℕ) < 5 * m then
      x w ^^ x ⟨5 * m + ((w : ℕ) - 4 * m), by omega⟩
    else if h4 : 7 * m ≤ (w : ℕ) ∧ (w : ℕ) < 8 * m then
      x w ^^ x ⟨6 * m + ((w : ℕ) - 7 * m), by omega⟩
    else if h5 : 8 * m ≤ (w : ℕ) ∧ (w : ℕ) < 9 * m then
      x w ^^ x ⟨(w : ℕ) - 8 * m, by omega⟩
    else if h6 : 9 * m ≤ (w : ℕ) ∧ (w : ℕ) < 10 * m then
      x w ^^ x ⟨2 * m + ((w : ℕ) - 9 * m), by omega⟩
    else if h7 : 10 * m ≤ (w : ℕ) ∧ (w : ℕ) < 11 * m then
      (x w ^^ x ⟨5 * m + ((w : ℕ) - 10 * m), by omega⟩) ^^
        x ⟨6 * m + ((w : ℕ) - 10 * m), by omega⟩
    else if h8 : 11 * m ≤ (w : ℕ) ∧ (w : ℕ) < 12 * m then
      (x w ^^ x ⟨6 * m + ((w : ℕ) - 11 * m), by omega⟩) ^^
        x ⟨5 * m + ((w : ℕ) - 11 * m), by omega⟩
    else x w

private def sliceXorLog {N : ℕ} (a b m : ℕ) (ha : a + m ≤ N) (x : Fin N → Bool) : Fin N → Bool :=
  fun w ↦
    if hw : b ≤ (w : ℕ) ∧ (w : ℕ) < b + m then
      x w ^^ x ⟨a + ((w : ℕ) - b), by omega⟩
    else x w

private theorem eval_regCnotLayer_sliceLog_ket {a b m N : ℕ} (ha : a + m ≤ N) (hb : b + m ≤ N)
    (h : ∀ i j, sliceEmb a m N ha i ≠ sliceEmb b m N hb j) (x : Fin N → Bool) :
    (regCnotLayer (sliceEmb a m N ha) (sliceEmb b m N hb) h).eval (ket x) =
      ket (sliceXorLog a b m ha x) := by
  rw [eval_regCnotLayer_ket]
  congr 1
  funext w
  exact glue_regCnot_slice_apply ha hb x w

private theorem sliceXorLog_of_mem {N a b m : ℕ} {ha : a + m ≤ N} {x : Fin N → Bool} {w : Fin N}
    (hw : b ≤ (w : ℕ) ∧ (w : ℕ) < b + m) :
    sliceXorLog a b m ha x w = (x w ^^ x ⟨a + ((w : ℕ) - b), by omega⟩) := by
  simp [sliceXorLog, hw]

private theorem sliceXorLog_of_not_mem {N a b m : ℕ} {ha : a + m ≤ N} {x : Fin N → Bool}
    {w : Fin N} (hw : ¬ (b ≤ (w : ℕ) ∧ (w : ℕ) < b + m)) :
    sliceXorLog a b m ha x w = x w := by
  simp [sliceXorLog, hw]

theorem eval_prepThreeCallsCircuit_ket (k : ℕ)
    (x : Fin (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)) → Bool) :
    (prepThreeCallsCircuit k).eval (ket x) = ket (prepThreeState k x) := by
  have hW : 12 * 2 ^ k ≤ 4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1) := by
    have := logWires_eq k; omega
  unfold prepThreeCallsCircuit
  simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_ofLayer, GateLayer.eval_merge,
    eval_regCnotLayer_sliceLog_ket]
  apply congr_arg ket
  funext w
  dsimp only [prepThreeState]
  by_cases h1 : (w : ℕ) < 2 ^ k
  · rw [dite_eq_left h1]
    iterate 5 rw [sliceXorLog_of_not_mem]
    · rw [sliceXorLog_of_mem]
      · iterate 8 rw [sliceXorLog_of_not_mem]
        · congr 2
        all_goals ((try dsimp only); omega)
      · omega
    all_goals omega
  · rw [dite_eq_right h1]
    by_cases h2 : 2 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 3 * 2 ^ k
    · rw [dite_eq_left h2]
      iterate 4 rw [sliceXorLog_of_not_mem]
      · rw [sliceXorLog_of_mem]
        · iterate 10 rw [sliceXorLog_of_not_mem]
          all_goals ((try dsimp only); omega)
        · omega
      all_goals omega
    · rw [dite_eq_right h2]
      by_cases h3 : 4 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 5 * 2 ^ k
      · rw [dite_eq_left h3]
        iterate 7 rw [sliceXorLog_of_not_mem]
        · rw [sliceXorLog_of_mem]
          · iterate 4 rw [sliceXorLog_of_not_mem]
            all_goals ((try dsimp only); omega)
          · omega
        all_goals omega
      · rw [dite_eq_right h3]
        by_cases h4 : 7 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 8 * 2 ^ k
        · rw [dite_eq_left h4]
          iterate 6 rw [sliceXorLog_of_not_mem]
          · rw [sliceXorLog_of_mem]
            · iterate 6 rw [sliceXorLog_of_not_mem]
              all_goals ((try dsimp only); omega)
            · omega
          all_goals omega
        · rw [dite_eq_right h4]
          by_cases h5 : 8 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 9 * 2 ^ k
          · rw [dite_eq_left h5]
            iterate 9 rw [sliceXorLog_of_not_mem]
            · rw [sliceXorLog_of_mem]
              · congr 2; apply Fin.ext; dsimp only; omega
              · omega
            all_goals omega
          · rw [dite_eq_right h5]
            by_cases h6 : 9 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 10 * 2 ^ k
            · rw [dite_eq_left h6]
              iterate 8 rw [sliceXorLog_of_not_mem]
              · rw [sliceXorLog_of_mem]
                · iterate 2 rw [sliceXorLog_of_not_mem]
                  all_goals ((try dsimp only); omega)
                · omega
              all_goals omega
            · rw [dite_eq_right h6]
              by_cases h7 : 10 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 11 * 2 ^ k
              · rw [dite_eq_left h7, sliceXorLog_of_not_mem, sliceXorLog_of_mem,
                  sliceXorLog_of_not_mem, sliceXorLog_of_mem]
                iterate 20 rw [sliceXorLog_of_not_mem]
                all_goals ((try dsimp only); omega)
              · rw [dite_eq_right h7]
                by_cases h8 : 11 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 12 * 2 ^ k
                · rw [dite_eq_left h8, sliceXorLog_of_mem, sliceXorLog_of_not_mem,
                    sliceXorLog_of_mem]
                  iterate 23 rw [sliceXorLog_of_not_mem]
                  all_goals ((try dsimp only); omega)
                · rw [dite_eq_right h8]
                  iterate 10 rw [sliceXorLog_of_not_mem]
                  all_goals omega

private def logEmb1 (k : ℕ) :
    Fin (4 * 2 ^ k + logPhaseAncillas k) ↪
      Fin (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)) :=
  have hW : 12 * 2 ^ k + 3 * logPhaseAncillas k =
      4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1) := logWires_eq k
  callSliceEmb 0 (2 * 2 ^ k) (5 * 2 ^ k) (6 * 2 ^ k) (12 * 2 ^ k) (2 ^ k) (logPhaseAncillas k)
    (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1))
    (fun _ hidx ↦ callSliceIdx_lt (by omega) (by omega) (by omega) (by omega) (by omega) hidx)
    (fun _ _ hx hy heq ↦ callSliceIdx_inj (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx hy heq)

private def logEmb2 (k : ℕ) :
    Fin (4 * 2 ^ k + logPhaseAncillas k) ↪
      Fin (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)) :=
  have hW : 12 * 2 ^ k + 3 * logPhaseAncillas k =
      4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1) := logWires_eq k
  callSliceEmb (2 ^ k) (3 * 2 ^ k) (10 * 2 ^ k) (7 * 2 ^ k) (12 * 2 ^ k + logPhaseAncillas k)
    (2 ^ k) (logPhaseAncillas k) (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1))
    (fun _ hidx ↦ callSliceIdx_lt (by omega) (by omega) (by omega) (by omega) (by omega) hidx)
    (fun _ _ hx hy heq ↦ callSliceIdx_inj (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx hy heq)

private def logEmb3 (k : ℕ) :
    Fin (4 * 2 ^ k + logPhaseAncillas k) ↪
      Fin (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)) :=
  have hW : 12 * 2 ^ k + 3 * logPhaseAncillas k =
      4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1) := logWires_eq k
  callSliceEmb (8 * 2 ^ k) (9 * 2 ^ k) (4 * 2 ^ k) (11 * 2 ^ k)
    (12 * 2 ^ k + 2 * logPhaseAncillas k)
    (2 ^ k) (logPhaseAncillas k) (4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1))
    (fun _ hidx ↦ callSliceIdx_lt (by omega) (by omega) (by omega) (by omega) (by omega) hidx)
    (fun _ _ hx hy heq ↦ callSliceIdx_inj (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx hy heq)

/-- **Section 4 fully-parallel logarithmic-depth recursive phase circuit** on
`4 * 2^k + 4 * (3^k - 2^k)` qubits, achieving exact depth `6 * k + 1` and exact CCZ count
`3^k`. -/
def logDepthPhaseCircuit : (k : ℕ) → LayeredCircuit (4 * 2 ^ k + logPhaseAncillas k)
  | 0 =>
      LayeredCircuit.ofGate
        (PaperGate.ccz ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
          (by decide) (by decide) (by decide))
  | k + 1 =>
      let sub := logDepthPhaseCircuit k
      let c1 := sub.mapWires (logEmb1 k)
      let c2 := sub.mapWires (logEmb2 k)
      let c3 := sub.mapWires (logEmb3 k)
      have h23 : Disjoint c2.wires c3.wires :=
        disjoint_wires_mapWires sub sub (logEmb2 k) (logEmb3 k) fun i j h ↦ by
          have hv := congr_arg Fin.val h
          simp only [logEmb2, logEmb3, val_callSliceEmb] at hv
          have h1 := callSliceIdx_mem (oA := 2 ^ k) (oB := 3 * 2 ^ k) (oC := 10 * 2 ^ k)
            (oC' := 7 * 2 ^ k) (oAnc := 12 * 2 ^ k + logPhaseAncillas k) (m := 2 ^ k)
            (a := logPhaseAncillas k) i.isLt
          have h2 := callSliceIdx_mem (oA := 8 * 2 ^ k) (oB := 9 * 2 ^ k) (oC := 4 * 2 ^ k)
            (oC' := 11 * 2 ^ k) (oAnc := 12 * 2 ^ k + 2 * logPhaseAncillas k) (m := 2 ^ k)
            (a := logPhaseAncillas k) j.isLt
          rw [hv] at h1
          rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
            rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      have h12 : Disjoint c1.wires c2.wires :=
        disjoint_wires_mapWires sub sub (logEmb1 k) (logEmb2 k) fun i j h ↦ by
          have hv := congr_arg Fin.val h
          simp only [logEmb1, logEmb2, val_callSliceEmb] at hv
          have h1 := callSliceIdx_mem (oA := 0) (oB := 2 * 2 ^ k) (oC := 5 * 2 ^ k)
            (oC' := 6 * 2 ^ k) (oAnc := 12 * 2 ^ k) (m := 2 ^ k) (a := logPhaseAncillas k) i.isLt
          have h2 := callSliceIdx_mem (oA := 2 ^ k) (oB := 3 * 2 ^ k) (oC := 10 * 2 ^ k)
            (oC' := 7 * 2 ^ k) (oAnc := 12 * 2 ^ k + logPhaseAncillas k) (m := 2 ^ k)
            (a := logPhaseAncillas k) j.isLt
          rw [hv] at h1
          rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
            rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      have h13 : Disjoint c1.wires c3.wires :=
        disjoint_wires_mapWires sub sub (logEmb1 k) (logEmb3 k) fun i j h ↦ by
          have hv := congr_arg Fin.val h
          simp only [logEmb1, logEmb3, val_callSliceEmb] at hv
          have h1 := callSliceIdx_mem (oA := 0) (oB := 2 * 2 ^ k) (oC := 5 * 2 ^ k)
            (oC' := 6 * 2 ^ k) (oAnc := 12 * 2 ^ k) (m := 2 ^ k) (a := logPhaseAncillas k) i.isLt
          have h2 := callSliceIdx_mem (oA := 8 * 2 ^ k) (oB := 9 * 2 ^ k) (oC := 4 * 2 ^ k)
            (oC' := 11 * 2 ^ k) (oAnc := 12 * 2 ^ k + 2 * logPhaseAncillas k) (m := 2 ^ k)
            (a := logPhaseAncillas k) j.isLt
          rw [hv] at h1
          rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
            rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      have h123 : Disjoint c1.wires (c2.parallel c3 h23).wires := by
        rw [LayeredCircuit.wires_parallel]
        exact Finset.disjoint_union_right.mpr ⟨h12, h13⟩
      let p := prepThreeCallsCircuit k
      p.append ((c1.parallel (c2.parallel c3 h23) h123).append p.reverse)

theorem depth_logDepthPhaseCircuit (k : ℕ) : (logDepthPhaseCircuit k).depth = 6 * k + 1 := by
  induction k with
  | zero => simp [logDepthPhaseCircuit]
  | succ k ih =>
    simp only [logDepthPhaseCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_parallel,
      LayeredCircuit.depth_reverse, LayeredCircuit.depth_mapWires,
      depth_prepThreeCallsCircuit, max_self, ih]
    omega

theorem cczCount_logDepthPhaseCircuit (k : ℕ) : (logDepthPhaseCircuit k).cczCount = 3 ^ k := by
  induction k with
  | zero => simp [logDepthPhaseCircuit]
  | succ k ih =>
    simp only [logDepthPhaseCircuit, LayeredCircuit.cczCount_append,
      LayeredCircuit.cczCount_parallel, LayeredCircuit.cczCount_reverse,
      LayeredCircuit.cczCount_mapWires,
      LayeredCircuit.cczCount_eq_zero_of_isCnotOnly (isCnotOnly_prepThreeCallsCircuit k), ih]
    rw [Nat.pow_succ']
    omega

theorem isCnotCcz_logDepthPhaseCircuit (k : ℕ) : (logDepthPhaseCircuit k).IsCnotCcz := by
  induction k with
  | zero => exact LayeredCircuit.isCnotCcz_ofGate (Or.inr (by simp))
  | succ k ih =>
    exact LayeredCircuit.isCnotCcz_append
      (LayeredCircuit.isCnotOnly_to_isCnotCcz (isCnotOnly_prepThreeCallsCircuit k))
      (LayeredCircuit.isCnotCcz_append
        (LayeredCircuit.isCnotCcz_parallel _
          (LayeredCircuit.isCnotCcz_mapWires _ ih)
          (LayeredCircuit.isCnotCcz_parallel _
            (LayeredCircuit.isCnotCcz_mapWires _ ih)
            (LayeredCircuit.isCnotCcz_mapWires _ ih)))
        (LayeredCircuit.isCnotOnly_to_isCnotCcz
          (LayeredCircuit.isCnotOnly_reverse (isCnotOnly_prepThreeCallsCircuit k))))

/-- Exact diagonal phase action of `logDepthPhaseCircuit k` on any computational-basis state with
zeroed internal ancillas. -/
theorem eval_logDepthPhaseCircuit_ket (k : ℕ)
    (x : Fin (4 * 2 ^ k + logPhaseAncillas k) → Bool) (hx : phaseAncZero x) :
    (logDepthPhaseCircuit k).eval (ket x) =
      zmod2Phase (polyG (phaseRegA x) (phaseRegB x) (phaseRegC x) +
        polyH (phaseRegA x) (phaseRegB x) (phaseRegC' x)) • ket x := by
  induction k with
  | zero =>
    simp only [logDepthPhaseCircuit, LayeredCircuit.eval_ofGate, PaperGate.eval_ccz_ket]
    rw [gf_mult_one]
    congr 1
    simp only [phaseRegA_apply, phaseRegB_apply, phaseRegC_apply]
    change (if (x ⟨0, by decide⟩ && x ⟨1, by decide⟩ && x ⟨2, by decide⟩) = true then (-1 : ℂ)
        else 1) =
      zmod2Phase (bitEquiv.symm (x ⟨0, by decide⟩) * bitEquiv.symm (x ⟨1, by decide⟩) *
        bitEquiv.symm (x ⟨2, by decide⟩))
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
      simp [zmod2Phase_zero, zmod2Phase_one, bitEquiv_symm_false, bitEquiv_symm_true]
  | succ k ih =>
    let m := 2 ^ k
    let a := logPhaseAncillas k
    let W := 4 * 2 ^ (k + 1) + logPhaseAncillas (k + 1)
    have hW : 12 * m + 3 * a = W := logWires_eq k
    let e := finCongr (two_pow_succ k)
    let aV := phaseRegA x ∘ e.symm
    let bV := phaseRegB x ∘ e.symm
    let cV := phaseRegC x ∘ e.symm
    let c'V := phaseRegC' x ∘ e.symm
    have hxFA : ∀ i : Fin m, x ⟨8 * m + i, by omega⟩ = false := fun i ↦ by
      have h := phaseAncZero_apply hx ⟨i, by unfold logPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxFB : ∀ i : Fin m, x ⟨9 * m + i, by omega⟩ = false := fun i ↦ by
      have h := phaseAncZero_apply hx ⟨m + i, by unfold logPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxFC : ∀ i : Fin m, x ⟨10 * m + i, by omega⟩ = false := fun i ↦ by
      have h := phaseAncZero_apply hx ⟨2 * m + i, by unfold logPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxFC' : ∀ i : Fin m, x ⟨11 * m + i, by omega⟩ = false := fun i ↦ by
      have h := phaseAncZero_apply hx ⟨3 * m + i, by unfold logPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxA1 : ∀ j : Fin a, x ⟨12 * m + j, by omega⟩ = false := fun j ↦ by
      have h := phaseAncZero_apply hx ⟨4 * m + j, by unfold logPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxA2 : ∀ j : Fin a, x ⟨12 * m + a + j, by omega⟩ = false := fun j ↦ by
      have h := phaseAncZero_apply hx ⟨4 * m + a + j, by unfold logPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxA3 : ∀ j : Fin a, x ⟨12 * m + 2 * a + j, by omega⟩ = false := fun j ↦ by
      have h := phaseAncZero_apply hx ⟨4 * m + 2 * a + j, by unfold logPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hAL : ∀ i : Fin m, bitEquiv.symm (x ⟨i, by omega⟩) = leftHalf aV i := fun i ↦ by
      simp [aV, leftHalf_apply, phaseRegA_apply, e]
    have hAR : ∀ i : Fin m, bitEquiv.symm (x ⟨m + i, by omega⟩) = rightHalf aV i := fun i ↦ by
      simp [aV, rightHalf_apply, phaseRegA_apply, e, m]
    have hBL : ∀ i : Fin m, bitEquiv.symm (x ⟨2 * m + i, by omega⟩) = leftHalf bV i := fun i ↦ by
      simp only [bV, leftHalf_apply, phaseRegB_apply, e, Function.comp_apply, finCongr_symm_apply]
      congr 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]
    have hBR : ∀ i : Fin m, bitEquiv.symm (x ⟨3 * m + i, by omega⟩) = rightHalf bV i := fun i ↦ by
      simp only [bV, rightHalf_apply, phaseRegB_apply, e, Function.comp_apply, finCongr_symm_apply]
      congr 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hCL : ∀ i : Fin m, bitEquiv.symm (x ⟨4 * m + i, by omega⟩) = leftHalf cV i := fun i ↦ by
      simp only [cV, leftHalf_apply, phaseRegC_apply, e, Function.comp_apply, finCongr_symm_apply]
      congr 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hCR : ∀ i : Fin m, bitEquiv.symm (x ⟨5 * m + i, by omega⟩) = rightHalf cV i := fun i ↦ by
      simp only [cV, rightHalf_apply, phaseRegC_apply, e, Function.comp_apply, finCongr_symm_apply]
      congr 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hC'L : ∀ i : Fin m, bitEquiv.symm (x ⟨6 * m + i, by omega⟩) = leftHalf c'V i := fun i ↦ by
      simp only [c'V, leftHalf_apply, phaseRegC'_apply, e, Function.comp_apply, finCongr_symm_apply]
      congr 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hC'R : ∀ i : Fin m, bitEquiv.symm (x ⟨7 * m + i, by omega⟩) = rightHalf c'V i := fun i ↦ by
      simp only [c'V, rightHalf_apply, phaseRegC'_apply, e, Function.comp_apply,
        finCongr_symm_apply]
      congr 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    unfold logDepthPhaseCircuit
    dsimp only
    simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_parallel]
    rw [eval_prepThreeCallsCircuit_ket]
    have hr1 : (phaseRegA (prepThreeState k x ∘ logEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨0 + i, by omega⟩)) ∧
        (phaseRegB (prepThreeState k x ∘ logEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨2 * m + i, by omega⟩)) ∧
        (phaseRegC (prepThreeState k x ∘ logEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨5 * m + i, by omega⟩)) ∧
        (phaseRegC' (prepThreeState k x ∘ logEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨6 * m + i, by omega⟩)) ∧
        (phaseAncZero (prepThreeState k x ∘ logEmb1 k) ↔
          ∀ j : Fin a, prepThreeState k x ⟨12 * m + j, by omega⟩ = false) :=
      phaseRegs_comp_callSliceEmb 0 (2 * m) (5 * m) (6 * m) (12 * m) m a W
        _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (prepThreeState k x)
    have hr2 : (phaseRegA (prepThreeState k x ∘ logEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨m + i, by omega⟩)) ∧
        (phaseRegB (prepThreeState k x ∘ logEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨3 * m + i, by omega⟩)) ∧
        (phaseRegC (prepThreeState k x ∘ logEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨10 * m + i, by omega⟩)) ∧
        (phaseRegC' (prepThreeState k x ∘ logEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨7 * m + i, by omega⟩)) ∧
        (phaseAncZero (prepThreeState k x ∘ logEmb2 k) ↔
          ∀ j : Fin a, prepThreeState k x ⟨12 * m + a + j, by omega⟩ = false) :=
      phaseRegs_comp_callSliceEmb m (3 * m) (10 * m) (7 * m) (12 * m + a) m a W
        _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (prepThreeState k x)
    have hr3 : (phaseRegA (prepThreeState k x ∘ logEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨8 * m + i, by omega⟩)) ∧
        (phaseRegB (prepThreeState k x ∘ logEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨9 * m + i, by omega⟩)) ∧
        (phaseRegC (prepThreeState k x ∘ logEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨4 * m + i, by omega⟩)) ∧
        (phaseRegC' (prepThreeState k x ∘ logEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨11 * m + i, by omega⟩)) ∧
        (phaseAncZero (prepThreeState k x ∘ logEmb3 k) ↔
          ∀ j : Fin a, prepThreeState k x ⟨12 * m + 2 * a + j, by omega⟩ = false) :=
      phaseRegs_comp_callSliceEmb (8 * m) (9 * m) (4 * m) (11 * m) (12 * m + 2 * a) m a W
        _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (prepThreeState k x)
    have hancP : ∀ (w : Fin W), 12 * m ≤ (w : ℕ) → prepThreeState k x w = x w := fun w hw ↦ by
      dsimp only [prepThreeState, m]; split_ifs <;> first | omega | rfl
    rw [LayeredCircuit.eval_mapWires_phase_ket (logEmb1 k) (logDepthPhaseCircuit k) ih
          (hr1.2.2.2.2.mpr fun j ↦ by rw [hancP _ (by dsimp; omega)]; exact hxA1 j)]
    simp only [map_smul]
    rw [LayeredCircuit.eval_mapWires_phase_ket (logEmb2 k) (logDepthPhaseCircuit k) ih
          (hr2.2.2.2.2.mpr fun j ↦ by rw [hancP _ (by dsimp; omega)]; exact hxA2 j)]
    simp only [map_smul]
    rw [LayeredCircuit.eval_mapWires_phase_ket (logEmb3 k) (logDepthPhaseCircuit k) ih
          (hr3.2.2.2.2.mpr fun j ↦ by rw [hancP _ (by dsimp; omega)]; exact hxA3 j),
      ← eval_prepThreeCallsCircuit_ket]
    simp only [map_smul]
    rw [LayeredCircuit.eval_reverse_eval, smul_smul, smul_smul, ← zmod2Phase_add, ← zmod2Phase_add]
    congr 1
    rw [hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1,
      hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2.1,
      hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2.1]
    dsimp only [m] at hAL hAR hBL hBR hCL hCR hC'L hC'R hxFA hxFB hxFC hxFC'
    have h1A : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨0 + i, by omega⟩)) =
        leftHalf aV + rightHalf aV := by
      funext i; dsimp only [prepThreeState, m]; rw [dite_eq_left (by omega)]
      simp only [zero_add, bitEquiv_symm_xor, Pi.add_apply]; rw [hAL, hAR]
    have h1B : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨2 * m + i, by omega⟩)) =
        leftHalf bV + rightHalf bV := by
      funext i; dsimp only [prepThreeState, m]
      rw [dite_eq_right (by omega), dite_eq_left (by omega), bitEquiv_symm_xor]
      have hidx : (⟨3 * 2 ^ k + (2 * 2 ^ k + (i : ℕ) - 2 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨3 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hBL, hBR]; rfl
    have h1C : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨5 * m + i, by omega⟩)) =
        rightHalf cV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 8 rw [dite_eq_right (by omega)]
      exact hCR i
    have h1C' : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨6 * m + i, by omega⟩)) =
        leftHalf c'V := by
      funext i; dsimp only [prepThreeState, m]
      iterate 8 rw [dite_eq_right (by omega)]
      exact hC'L i
    have h2A : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨m + i, by omega⟩)) =
        rightHalf aV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 8 rw [dite_eq_right (by omega)]
      exact hAR i
    have h2B : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨3 * m + i, by omega⟩)) =
        rightHalf bV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 8 rw [dite_eq_right (by omega)]
      exact hBR i
    have h2C : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨10 * m + i, by omega⟩)) =
        leftHalf c'V + rightHalf cV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 6 rw [dite_eq_right (by omega)]
      rw [dite_eq_left (by omega), hxFC i, Bool.false_xor, bitEquiv_symm_xor]
      have h1 : (⟨5 * 2 ^ k + (10 * 2 ^ k + (i : ℕ) - 10 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨5 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨6 * 2 ^ k + (10 * 2 ^ k + (i : ℕ) - 10 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨6 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2, hCR, hC'L, add_comm]; rfl
    have h2C' : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨7 * m + i, by omega⟩)) =
        leftHalf c'V + rightHalf c'V := by
      funext i; dsimp only [prepThreeState, m]
      iterate 3 rw [dite_eq_right (by omega)]
      rw [dite_eq_left (by omega), bitEquiv_symm_xor]
      have h1 : (⟨6 * 2 ^ k + (7 * 2 ^ k + (i : ℕ) - 7 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨6 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, hC'R, hC'L, add_comm]; rfl
    have h3A : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨8 * m + i, by omega⟩)) =
        leftHalf aV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 4 rw [dite_eq_right (by omega)]
      rw [dite_eq_left (by omega), hxFA i, Bool.false_xor]
      have h1 : (⟨8 * 2 ^ k + (i : ℕ) - 8 * 2 ^ k, by omega⟩ : Fin W) =
          ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, hAL]
    have h3B : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨9 * m + i, by omega⟩)) =
        leftHalf bV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 5 rw [dite_eq_right (by omega)]
      rw [dite_eq_left (by omega), hxFB i, Bool.false_xor]
      have h1 : (⟨2 * 2 ^ k + (9 * 2 ^ k + (i : ℕ) - 9 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨2 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, hBL]
    have h3C : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨4 * m + i, by omega⟩)) =
        leftHalf cV + rightHalf cV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 2 rw [dite_eq_right (by omega)]
      rw [dite_eq_left (by omega), bitEquiv_symm_xor]
      have h1 : (⟨5 * 2 ^ k + (4 * 2 ^ k + (i : ℕ) - 4 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨5 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, hCL, hCR]; rfl
    have h3C' : (fun i : Fin m ↦ bitEquiv.symm (prepThreeState k x ⟨11 * m + i, by omega⟩)) =
        leftHalf c'V + rightHalf cV := by
      funext i; dsimp only [prepThreeState, m]
      iterate 7 rw [dite_eq_right (by omega)]
      rw [dite_eq_left (by omega), hxFC' i, Bool.false_xor, bitEquiv_symm_xor]
      have h1 : (⟨6 * 2 ^ k + (11 * 2 ^ k + (i : ℕ) - 11 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨6 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨5 * 2 ^ k + (11 * 2 ^ k + (i : ℕ) - 11 * 2 ^ k), by omega⟩ : Fin W) =
          ⟨5 * 2 ^ k + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2, hC'L, hCR]; rfl
    rw [h1A, h1B, h1C, h1C', h2A, h2B, h2C, h2C', h3A, h3B, h3C, h3C']
    have heq : polyG (phaseRegA x) (phaseRegB x) (phaseRegC x) +
        polyH (phaseRegA x) (phaseRegB x) (phaseRegC' x) =
        polyG aV bV cV + polyH aV bV c'V := by
      have hpa : ∀ {N M : ℕ} (h : N = M) (u v w : Fin N → ZMod 2),
          polyG u v w = polyG (u ∘ (finCongr h).symm) (v ∘ (finCongr h).symm)
            (w ∘ (finCongr h).symm) := fun h _ _ _ ↦ by subst h; rfl
      have hph : ∀ {N M : ℕ} (h : N = M) (u v w : Fin N → ZMod 2),
          polyH u v w = polyH (u ∘ (finCongr h).symm) (v ∘ (finCongr h).symm)
            (w ∘ (finCongr h).symm) := fun h _ _ _ ↦ by subst h; rfl
      rw [hpa (two_pow_succ k), hph (two_pow_succ k)]
    rw [heq, gf_mult_even aV bV cV c'V]

end Papers.arxiv_2501_16136
