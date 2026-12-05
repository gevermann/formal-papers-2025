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

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Linear-Depth Subquadratic Binary Field Multiplier

This module formalizes Section 3.2 (`sub:gf_linear_depth`, `main.tex:432-475`) and Appendix C
Figure 4 (`app:gf_example`, `main.tex:671-683`):

* `linearDepthPhaseCircuit k`: recursive `{CNOT, CCZ}` phase circuit on
  `4 * 2^k + k * 2^(k - 1)` qubits executing the first two Theorem 1 recursive calls in parallel
  via the depth-2 preparation of Eq. `eq:gf_map_par` (`prepTwoCallsCircuit`) and the third call
  sequentially via the depth-2 preparation `prepThirdCallCircuit`, reusing internal ancillas.
  Achieves exact depth `9 * 2^k - 8` and exact CCZ count `3^k`.
* `linearDepthMultiplier` and `linearDepthMultiplierToffoli`: complete `GF(2^n)` multipliers for
  arbitrary monic degree-`n` polynomials `P`, combining `linearMapCnotCircuit` (depth `n`) and
  `linearDepthPhaseCircuit` inside `buildMultiplierFromPhase`.
* Formal Table 1 (`main.tex:93`) `Asymptotics.IsBigO` complexity bounds: Toffoli count
  `O(n^{log_2 3})`, qubit count `O(n log_2 n)`, circuit depth `O(n)`, and space-time cost
  `O(n^2 log_2 n)`.
* Explicit `GF(2^4)` witness (`gf4_linearDepth_witness`) for `P(x) = x^4 + x + 1`.

## Main definitions

* `Papers.arxiv_2501_16136.linPhaseAncillas`: `k * 2^(k - 1)` internal phase ancillas.
* `Papers.arxiv_2501_16136.prepTwoCallsCircuit`, `prepThirdCallCircuit`: depth-2 CNOT
  preparations for Theorem 1 recursive calls.
* `Papers.arxiv_2501_16136.linearDepthPhaseCircuit`: Section 3.2 linear-depth phase core.
* `Papers.arxiv_2501_16136.linearDepthMultiplier`, `linearDepthMultiplierToffoli`: Section 3.2
  linear-depth multipliers over `{H, CNOT, CCZ}` and `{H, CNOT, Toffoli}`.

## Main results

* `Papers.arxiv_2501_16136.eval_linearDepthMultiplier_ket`, `depth_linearDepthMultiplier`,
  `cczCount_linearDepthMultiplier`: exact correctness, depth, and CCZ count.
* `Papers.arxiv_2501_16136.isBigO_linearDepth_qubits`, `isBigO_linearDepth_depth`,
  `isBigO_linearDepth_spacetime`: formal Table 1 (`main.tex:93`) complexity bounds.
* `Papers.arxiv_2501_16136.gf4_linearDepth_witness`: Appendix C Figure 4 concrete `GF(2^4)`
  non-vacuity witness.
-/

public section

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Polynomial Finset Filter Asymptotics

/-! ### Section 3.2 Linear-Depth Recursive Phase Core -/

/-- Internal ancilla count of the Section 3.2 linear-depth recursive phase circuit at level `k`. -/
def linPhaseAncillas : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ k + 2 * linPhaseAncillas k

theorem linPhaseAncillas_eq (k : ℕ) : linPhaseAncillas k = k * 2 ^ (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ r =>
      rw [linPhaseAncillas, ih, Nat.add_sub_cancel, Nat.add_sub_cancel, two_pow_succ r]
      ring

private theorem linWires_eq (k : ℕ) :
    9 * 2 ^ k + 2 * linPhaseAncillas k = 4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1) := by
  simp only [linPhaseAncillas, two_pow_succ k]
  omega

/-- Depth-2 CNOT preparation circuit implementing Equation `eq:gf_map_par` (`main.tex:442`)
to enable simultaneous execution of the first two Theorem 1 recursive calls. -/
def prepTwoCallsCircuit (k : ℕ) :
    LayeredCircuit (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) :=
  let m := 2 ^ k
  let W := 4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)
  have hW : 9 * m ≤ W := by have := linWires_eq k; omega
  let eAL := sliceEmb 0 m W (by omega)
  let eAR := sliceEmb m m W (by omega)
  let eBL := sliceEmb (2 * m) m W (by omega)
  let eBR := sliceEmb (3 * m) m W (by omega)
  let eCR := sliceEmb (5 * m) m W (by omega)
  let eC'L := sliceEmb (6 * m) m W (by omega)
  let eC'R := sliceEmb (7 * m) m W (by omega)
  let eFr := sliceEmb (8 * m) m W (by omega)
  let lA := regCnotLayer eAR eAL (sliceEmb_ne _ _ (Or.inr (by omega)))
  let lB := regCnotLayer eBR eBL (sliceEmb_ne _ _ (Or.inr (by omega)))
  let lC' := regCnotLayer eC'L eC'R (sliceEmb_ne _ _ (Or.inl (by omega)))
  let lF := regCnotLayer eCR eFr (sliceEmb_ne _ _ (Or.inl (by omega)))
  have hAB : Disjoint lA.wires lB.wires :=
    disjoint_regCnotLayer_slices
      ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have hC'F : Disjoint lC'.wires lF.wires :=
    disjoint_regCnotLayer_slices
      ⟨Or.inr (by omega), Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
  have h12 : Disjoint (lA.merge lB hAB).wires (lC'.merge lF hC'F).wires := by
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
  let layer1 := (lA.merge lB hAB).merge (lC'.merge lF hC'F) h12
  let layer2 := regCnotLayer eC'L eFr (sliceEmb_ne _ _ (Or.inl (by omega)))
  (LayeredCircuit.ofLayer layer1).append (LayeredCircuit.ofLayer layer2)

/-- Depth-2 CNOT preparation circuit (`main.tex:459-461`) preparing the third Theorem 1 recursive
call: `c_L ↦ c_L ⊕ c_R` and `c'_L ↦ c'_L ⊕ c_R`. -/
def prepThirdCallCircuit (k : ℕ) :
    LayeredCircuit (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) :=
  let m := 2 ^ k
  let W := 4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)
  have hW : 9 * m ≤ W := by have := linWires_eq k; omega
  let eCL := sliceEmb (4 * m) m W (by omega)
  let eCR := sliceEmb (5 * m) m W (by omega)
  let eC'L := sliceEmb (6 * m) m W (by omega)
  (LayeredCircuit.ofLayer (regCnotLayer eCR eCL (sliceEmb_ne _ _ (Or.inr (by omega))))).append
    (LayeredCircuit.ofLayer (regCnotLayer eCR eC'L (sliceEmb_ne _ _ (Or.inl (by omega)))))

theorem depth_prepTwoCallsCircuit (k : ℕ) : (prepTwoCallsCircuit k).depth = 2 := by
  simp [prepTwoCallsCircuit]

theorem isCnotOnly_prepTwoCallsCircuit (k : ℕ) : (prepTwoCallsCircuit k).IsCnotOnly :=
  LayeredCircuit.isCnotOnly_append
    (LayeredCircuit.isCnotOnly_ofLayer
      (GateLayer.isCnotOnly_merge _
        (GateLayer.isCnotOnly_merge _ (isCnotOnly_regCnotLayer _ _ _)
          (isCnotOnly_regCnotLayer _ _ _))
        (GateLayer.isCnotOnly_merge _ (isCnotOnly_regCnotLayer _ _ _)
          (isCnotOnly_regCnotLayer _ _ _))))
    (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))

theorem depth_prepThirdCallCircuit (k : ℕ) : (prepThirdCallCircuit k).depth = 2 := by
  simp [prepThirdCallCircuit]

theorem isCnotOnly_prepThirdCallCircuit (k : ℕ) : (prepThirdCallCircuit k).IsCnotOnly :=
  LayeredCircuit.isCnotOnly_append
    (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))
    (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))

/-- Explicit post-state of `prepTwoCallsCircuit k` (Eq. `eq:gf_map_par`). -/
def prepTwoState (k : ℕ) (x : Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) → Bool) :
    Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) → Bool :=
  let m := 2 ^ k
  have hW : 9 * m ≤ 4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1) := by have := linWires_eq k; omega
  fun w ↦
    if h1 : (w : ℕ) < m then x w ^^ x ⟨m + w, by omega⟩
    else if h2 : 2 * m ≤ (w : ℕ) ∧ (w : ℕ) < 3 * m then
      x w ^^ x ⟨3 * m + ((w : ℕ) - 2 * m), by omega⟩
    else if h3 : 7 * m ≤ (w : ℕ) ∧ (w : ℕ) < 8 * m then
      x w ^^ x ⟨6 * m + ((w : ℕ) - 7 * m), by omega⟩
    else if h4 : 8 * m ≤ (w : ℕ) ∧ (w : ℕ) < 9 * m then
      (x w ^^ x ⟨5 * m + ((w : ℕ) - 8 * m), by omega⟩) ^^ x ⟨6 * m + ((w : ℕ) - 8 * m), by omega⟩
    else x w

private def sliceXor {N : ℕ} (a b m : ℕ) (ha : a + m ≤ N) (x : Fin N → Bool) : Fin N → Bool :=
  fun w ↦
    if hw : b ≤ (w : ℕ) ∧ (w : ℕ) < b + m then
      x w ^^ x ⟨a + ((w : ℕ) - b), by omega⟩
    else x w

private theorem eval_regCnotLayer_slice_ket {a b m N : ℕ} (ha : a + m ≤ N) (hb : b + m ≤ N)
    (h : ∀ i j, sliceEmb a m N ha i ≠ sliceEmb b m N hb j) (x : Fin N → Bool) :
    (regCnotLayer (sliceEmb a m N ha) (sliceEmb b m N hb) h).eval (ket x) =
      ket (sliceXor a b m ha x) := by
  rw [eval_regCnotLayer_ket]
  congr 1
  funext w
  exact glue_regCnot_slice_apply ha hb x w

private theorem sliceXor_of_mem {N a b m : ℕ} {ha : a + m ≤ N} {x : Fin N → Bool} {w : Fin N}
    (hw : b ≤ (w : ℕ) ∧ (w : ℕ) < b + m) :
    sliceXor a b m ha x w = (x w ^^ x ⟨a + ((w : ℕ) - b), by omega⟩) := by
  simp [sliceXor, hw]

private theorem sliceXor_of_not_mem {N a b m : ℕ} {ha : a + m ≤ N} {x : Fin N → Bool} {w : Fin N}
    (hw : ¬ (b ≤ (w : ℕ) ∧ (w : ℕ) < b + m)) :
    sliceXor a b m ha x w = x w := by
  simp [sliceXor, hw]

theorem eval_prepTwoCallsCircuit_ket (k : ℕ)
    (x : Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) → Bool) :
    (prepTwoCallsCircuit k).eval (ket x) = ket (prepTwoState k x) := by
  have hW : 9 * 2 ^ k ≤ 4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1) := by
    have := linWires_eq k; omega
  unfold prepTwoCallsCircuit
  simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_ofLayer, GateLayer.eval_merge,
    eval_regCnotLayer_slice_ket]
  apply congr_arg ket
  funext w
  dsimp only [prepTwoState]
  by_cases h1 : (w : ℕ) < 2 ^ k
  · rw [dite_eq_left h1]
    iterate 4 rw [sliceXor_of_not_mem]
    · rw [sliceXor_of_mem]
      · congr 2
      · omega
    all_goals omega
  · rw [dite_eq_right h1]
    by_cases h2 : 2 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 3 * 2 ^ k
    · rw [dite_eq_left h2]
      iterate 3 rw [sliceXor_of_not_mem]
      · rw [sliceXor_of_mem]
        · iterate 2 rw [sliceXor_of_not_mem]
          all_goals ((try dsimp only); omega)
        · omega
      all_goals omega
    · rw [dite_eq_right h2]
      by_cases h3 : 7 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 8 * 2 ^ k
      · rw [dite_eq_left h3]
        iterate 2 rw [sliceXor_of_not_mem]
        · rw [sliceXor_of_mem]
          · iterate 4 rw [sliceXor_of_not_mem]
            all_goals ((try dsimp only); omega)
          · omega
        all_goals omega
      · rw [dite_eq_right h3]
        by_cases h4 : 8 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 9 * 2 ^ k
        · rw [dite_eq_left h4]
          iterate 2 rw [sliceXor_of_mem]
          iterate 10 rw [sliceXor_of_not_mem]
          all_goals ((try dsimp only); omega)
        · rw [dite_eq_right h4]
          iterate 5 rw [sliceXor_of_not_mem]
          all_goals omega

/-- Explicit post-state of `prepThirdCallCircuit k` (`main.tex:459-461`). -/
def prepThirdState (k : ℕ) (x : Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) → Bool) :
    Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) → Bool :=
  let m := 2 ^ k
  have hW : 9 * m ≤ 4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1) := by have := linWires_eq k; omega
  fun w ↦
    if h1 : 4 * m ≤ (w : ℕ) ∧ (w : ℕ) < 5 * m then
      x w ^^ x ⟨5 * m + ((w : ℕ) - 4 * m), by omega⟩
    else if h2 : 6 * m ≤ (w : ℕ) ∧ (w : ℕ) < 7 * m then
      x w ^^ x ⟨5 * m + ((w : ℕ) - 6 * m), by omega⟩
    else x w

theorem eval_prepThirdCallCircuit_ket (k : ℕ)
    (x : Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) → Bool) :
    (prepThirdCallCircuit k).eval (ket x) = ket (prepThirdState k x) := by
  unfold prepThirdCallCircuit
  simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_ofLayer, eval_regCnotLayer_slice_ket]
  apply congr_arg ket
  funext w
  dsimp only [prepThirdState]
  by_cases h1 : 4 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 5 * 2 ^ k
  · rw [dite_eq_left h1, sliceXor_of_not_mem, sliceXor_of_mem]
    all_goals omega
  · rw [dite_eq_right h1]
    by_cases h2 : 6 * 2 ^ k ≤ (w : ℕ) ∧ (w : ℕ) < 7 * 2 ^ k
    · rw [dite_eq_left h2, sliceXor_of_mem, sliceXor_of_not_mem, sliceXor_of_not_mem]
      all_goals ((try dsimp only); omega)
    · rw [dite_eq_right h2, sliceXor_of_not_mem, sliceXor_of_not_mem]
      all_goals omega

private def linEmb1 (k : ℕ) :
    Fin (4 * 2 ^ k + linPhaseAncillas k) ↪
      Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) :=
  have hW : 9 * 2 ^ k + 2 * linPhaseAncillas k =
      4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1) := linWires_eq k
  callSliceEmb 0 (2 * 2 ^ k) (5 * 2 ^ k) (6 * 2 ^ k) (9 * 2 ^ k) (2 ^ k) (linPhaseAncillas k)
    (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1))
    (fun _ hidx ↦ callSliceIdx_lt (by omega) (by omega) (by omega) (by omega) (by omega) hidx)
    (fun _ _ hx hy heq ↦ callSliceIdx_inj (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx hy heq)

private def linEmb2 (k : ℕ) :
    Fin (4 * 2 ^ k + linPhaseAncillas k) ↪
      Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) :=
  have hW : 9 * 2 ^ k + 2 * linPhaseAncillas k =
      4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1) := linWires_eq k
  callSliceEmb (2 ^ k) (3 * 2 ^ k) (8 * 2 ^ k) (7 * 2 ^ k) (9 * 2 ^ k + linPhaseAncillas k)
    (2 ^ k) (linPhaseAncillas k) (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1))
    (fun _ hidx ↦ callSliceIdx_lt (by omega) (by omega) (by omega) (by omega) (by omega) hidx)
    (fun _ _ hx hy heq ↦ callSliceIdx_inj (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx hy heq)

private def linEmb3 (k : ℕ) :
    Fin (4 * 2 ^ k + linPhaseAncillas k) ↪
      Fin (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)) :=
  have hW : 9 * 2 ^ k + 2 * linPhaseAncillas k =
      4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1) := linWires_eq k
  callSliceEmb 0 (2 * 2 ^ k) (4 * 2 ^ k) (6 * 2 ^ k) (9 * 2 ^ k) (2 ^ k) (linPhaseAncillas k)
    (4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1))
    (fun _ hidx ↦ callSliceIdx_lt (by omega) (by omega) (by omega) (by omega) (by omega) hidx)
    (fun _ _ hx hy heq ↦ callSliceIdx_inj (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx hy heq)

/-- **Section 3.2 linear-depth recursive phase circuit** (`main.tex:440-475`) on
`4 * 2^k + k * 2^(k - 1)` qubits, executing Call 1 and Call 2 in parallel and Call 3 sequentially
with exact depth `9 * 2^k - 8` and exact CCZ count `3^k`. -/
def linearDepthPhaseCircuit : (k : ℕ) → LayeredCircuit (4 * 2 ^ k + linPhaseAncillas k)
  | 0 =>
      LayeredCircuit.ofGate
        (PaperGate.ccz ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
          (by decide) (by decide) (by decide))
  | k + 1 =>
      let sub := linearDepthPhaseCircuit k
      let c1 := sub.mapWires (linEmb1 k)
      let c2 := sub.mapWires (linEmb2 k)
      let c3 := sub.mapWires (linEmb3 k)
      have hdisj : Disjoint c1.wires c2.wires :=
        disjoint_wires_mapWires sub sub (linEmb1 k) (linEmb2 k) fun i j h ↦ by
          have hv := congr_arg Fin.val h
          simp only [linEmb1, linEmb2, val_callSliceEmb] at hv
          have h1 := callSliceIdx_mem (oA := 0) (oB := 2 * 2 ^ k) (oC := 5 * 2 ^ k)
            (oC' := 6 * 2 ^ k) (oAnc := 9 * 2 ^ k) (m := 2 ^ k) (a := linPhaseAncillas k) i.isLt
          have h2 := callSliceIdx_mem (oA := 2 ^ k) (oB := 3 * 2 ^ k) (oC := 8 * 2 ^ k)
            (oC' := 7 * 2 ^ k) (oAnc := 9 * 2 ^ k + linPhaseAncillas k) (m := 2 ^ k)
            (a := linPhaseAncillas k) j.isLt
          rw [hv] at h1
          rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
            rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      let p1 := prepTwoCallsCircuit k
      let p3 := prepThirdCallCircuit k
      p1.append
        (((c1.parallel c2 hdisj).append p1.reverse).append (p3.append (c3.append p3.reverse)))

theorem depth_linearDepthPhaseCircuit (k : ℕ) :
    (linearDepthPhaseCircuit k).depth = 9 * 2 ^ k - 8 := by
  induction k with
  | zero => simp [linearDepthPhaseCircuit]
  | succ k ih =>
    simp only [linearDepthPhaseCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_parallel,
      LayeredCircuit.depth_reverse, LayeredCircuit.depth_mapWires,
      depth_prepTwoCallsCircuit, depth_prepThirdCallCircuit, max_self, ih]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [two_pow_succ k]
    omega

theorem cczCount_linearDepthPhaseCircuit (k : ℕ) :
    (linearDepthPhaseCircuit k).cczCount = 3 ^ k := by
  induction k with
  | zero => simp [linearDepthPhaseCircuit]
  | succ k ih =>
    simp only [linearDepthPhaseCircuit, LayeredCircuit.cczCount_append,
      LayeredCircuit.cczCount_parallel, LayeredCircuit.cczCount_reverse,
      LayeredCircuit.cczCount_mapWires,
      LayeredCircuit.cczCount_eq_zero_of_isCnotOnly (isCnotOnly_prepTwoCallsCircuit k),
      LayeredCircuit.cczCount_eq_zero_of_isCnotOnly (isCnotOnly_prepThirdCallCircuit k), ih]
    rw [Nat.pow_succ']
    omega

theorem isCnotCcz_linearDepthPhaseCircuit (k : ℕ) :
    (linearDepthPhaseCircuit k).IsCnotCcz := by
  induction k with
  | zero => exact LayeredCircuit.isCnotCcz_ofGate (Or.inr (by simp))
  | succ k ih =>
    exact LayeredCircuit.isCnotCcz_append
      (LayeredCircuit.isCnotOnly_to_isCnotCcz (isCnotOnly_prepTwoCallsCircuit k))
      (LayeredCircuit.isCnotCcz_append
        (LayeredCircuit.isCnotCcz_append
          (LayeredCircuit.isCnotCcz_parallel _
            (LayeredCircuit.isCnotCcz_mapWires _ ih)
            (LayeredCircuit.isCnotCcz_mapWires _ ih))
          (LayeredCircuit.isCnotOnly_to_isCnotCcz
            (LayeredCircuit.isCnotOnly_reverse (isCnotOnly_prepTwoCallsCircuit k))))
        (LayeredCircuit.isCnotCcz_append
          (LayeredCircuit.isCnotOnly_to_isCnotCcz (isCnotOnly_prepThirdCallCircuit k))
          (LayeredCircuit.isCnotCcz_append (LayeredCircuit.isCnotCcz_mapWires _ ih)
            (LayeredCircuit.isCnotOnly_to_isCnotCcz
              (LayeredCircuit.isCnotOnly_reverse (isCnotOnly_prepThirdCallCircuit k))))))

/-- Exact diagonal phase action of `linearDepthPhaseCircuit k` on any computational-basis state
with zeroed internal ancillas. -/
theorem eval_linearDepthPhaseCircuit_ket (k : ℕ)
    (x : Fin (4 * 2 ^ k + linPhaseAncillas k) → Bool) (hx : phaseAncZero x) :
    (linearDepthPhaseCircuit k).eval (ket x) =
      zmod2Phase (polyG (phaseRegA x) (phaseRegB x) (phaseRegC x) +
        polyH (phaseRegA x) (phaseRegB x) (phaseRegC' x)) • ket x := by
  induction k with
  | zero =>
    simp only [linearDepthPhaseCircuit, LayeredCircuit.eval_ofGate, PaperGate.eval_ccz_ket]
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
    let a := linPhaseAncillas k
    let W := 4 * 2 ^ (k + 1) + linPhaseAncillas (k + 1)
    have hW : 9 * m + 2 * a = W := linWires_eq k
    let e := finCongr (two_pow_succ k)
    let aV := phaseRegA x ∘ e.symm
    let bV := phaseRegB x ∘ e.symm
    let cV := phaseRegC x ∘ e.symm
    let c'V := phaseRegC' x ∘ e.symm
    have hxFr : ∀ i : Fin m, x ⟨8 * m + i, by omega⟩ = false := fun i ↦ by
      have h := phaseAncZero_apply hx ⟨i, by unfold linPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxA1 : ∀ j : Fin a, x ⟨9 * m + j, by omega⟩ = false := fun j ↦ by
      have h := phaseAncZero_apply hx ⟨m + j, by unfold linPhaseAncillas; omega⟩
      convert h using 2; apply Fin.ext; dsimp [m]; rw [two_pow_succ k]; omega
    have hxA2 : ∀ j : Fin a, x ⟨9 * m + a + j, by omega⟩ = false := fun j ↦ by
      have h := phaseAncZero_apply hx ⟨m + a + j, by unfold linPhaseAncillas; omega⟩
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
    unfold linearDepthPhaseCircuit
    dsimp only
    simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_parallel]
    rw [eval_prepTwoCallsCircuit_ket]
    have hr1 : (phaseRegA (prepTwoState k x ∘ linEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨0 + i, by omega⟩)) ∧
        (phaseRegB (prepTwoState k x ∘ linEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨2 * m + i, by omega⟩)) ∧
        (phaseRegC (prepTwoState k x ∘ linEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨5 * m + i, by omega⟩)) ∧
        (phaseRegC' (prepTwoState k x ∘ linEmb1 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨6 * m + i, by omega⟩)) ∧
        (phaseAncZero (prepTwoState k x ∘ linEmb1 k) ↔
          ∀ j : Fin a, prepTwoState k x ⟨9 * m + j, by omega⟩ = false) :=
      phaseRegs_comp_callSliceEmb 0 (2 * m) (5 * m) (6 * m) (9 * m) m a W
        _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (prepTwoState k x)
    have hr2 : (phaseRegA (prepTwoState k x ∘ linEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨m + i, by omega⟩)) ∧
        (phaseRegB (prepTwoState k x ∘ linEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨3 * m + i, by omega⟩)) ∧
        (phaseRegC (prepTwoState k x ∘ linEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨8 * m + i, by omega⟩)) ∧
        (phaseRegC' (prepTwoState k x ∘ linEmb2 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨7 * m + i, by omega⟩)) ∧
        (phaseAncZero (prepTwoState k x ∘ linEmb2 k) ↔
          ∀ j : Fin a, prepTwoState k x ⟨9 * m + a + j, by omega⟩ = false) :=
      phaseRegs_comp_callSliceEmb m (3 * m) (8 * m) (7 * m) (9 * m + a) m a W
        _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (prepTwoState k x)
    have hr3 : (phaseRegA (prepThirdState k x ∘ linEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨0 + i, by omega⟩)) ∧
        (phaseRegB (prepThirdState k x ∘ linEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨2 * m + i, by omega⟩)) ∧
        (phaseRegC (prepThirdState k x ∘ linEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨4 * m + i, by omega⟩)) ∧
        (phaseRegC' (prepThirdState k x ∘ linEmb3 k) =
          fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨6 * m + i, by omega⟩)) ∧
        (phaseAncZero (prepThirdState k x ∘ linEmb3 k) ↔
          ∀ j : Fin a, prepThirdState k x ⟨9 * m + j, by omega⟩ = false) :=
      phaseRegs_comp_callSliceEmb 0 (2 * m) (4 * m) (6 * m) (9 * m) m a W
        _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (prepThirdState k x)
    have hA1p : ∀ j : Fin a, prepTwoState k x ⟨9 * m + j, by omega⟩ = false := fun j ↦ by
      dsimp only [prepTwoState, m]; split_ifs <;> try omega
      exact hxA1 j
    have hA2p : ∀ j : Fin a, prepTwoState k x ⟨9 * m + a + j, by omega⟩ = false := fun j ↦ by
      dsimp only [prepTwoState, m]; split_ifs <;> try omega
      exact hxA2 j
    have hA1q : ∀ j : Fin a, prepThirdState k x ⟨9 * m + j, by omega⟩ = false := fun j ↦ by
      dsimp only [prepThirdState, m]; split_ifs <;> try omega
      exact hxA1 j
    rw [LayeredCircuit.eval_mapWires_phase_ket (linEmb1 k) (linearDepthPhaseCircuit k) ih
          (hr1.2.2.2.2.mpr hA1p)]
    simp only [map_smul]
    rw [LayeredCircuit.eval_mapWires_phase_ket (linEmb2 k) (linearDepthPhaseCircuit k) ih
          (hr2.2.2.2.2.mpr hA2p),
      ← eval_prepTwoCallsCircuit_ket]
    simp only [map_smul]
    rw [LayeredCircuit.eval_reverse_eval, eval_prepThirdCallCircuit_ket,
      LayeredCircuit.eval_mapWires_phase_ket (linEmb3 k) (linearDepthPhaseCircuit k) ih
          (hr3.2.2.2.2.mpr hA1q),
      ← eval_prepThirdCallCircuit_ket]
    simp only [map_smul]
    rw [LayeredCircuit.eval_reverse_eval, smul_smul, smul_smul, ← zmod2Phase_add, ← zmod2Phase_add]
    congr 1
    rw [hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1,
      hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2.1,
      hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2.1]
    dsimp only [m] at hAL hAR hBL hBR hCL hCR hC'L hC'R hxFr
    have h1A : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨0 + i, by omega⟩)) =
        leftHalf aV + rightHalf aV := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      simp only [zero_add, bitEquiv_symm_xor, Pi.add_apply]; rw [hAL, hAR]
    have h1B : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨2 * m + i, by omega⟩)) =
        leftHalf bV + rightHalf bV := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      simp only [Nat.add_sub_cancel_left, bitEquiv_symm_xor, Pi.add_apply]; rw [hBL, hBR]
    have h1C : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨5 * m + i, by omega⟩)) =
        rightHalf cV := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      exact hCR i
    have h1C' : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨6 * m + i, by omega⟩)) =
        leftHalf c'V := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      exact hC'L i
    have h2A : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨m + i, by omega⟩)) =
        rightHalf aV := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      exact hAR i
    have h2B : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨3 * m + i, by omega⟩)) =
        rightHalf bV := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      exact hBR i
    have h2C : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨8 * m + i, by omega⟩)) =
        leftHalf c'V + rightHalf cV := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      simp only [Nat.add_sub_cancel_left, hxFr i, Bool.false_xor, bitEquiv_symm_xor, Pi.add_apply]
      rw [hCR, hC'L, add_comm]
    have h2C' : (fun i : Fin m ↦ bitEquiv.symm (prepTwoState k x ⟨7 * m + i, by omega⟩)) =
        leftHalf c'V + rightHalf c'V := by
      funext i; dsimp only [prepTwoState, m]; split_ifs <;> try omega
      simp only [Nat.add_sub_cancel_left, bitEquiv_symm_xor, Pi.add_apply]
      rw [hC'R, hC'L, add_comm]
    have h3A : (fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨0 + i, by omega⟩)) =
        leftHalf aV := by
      funext i; dsimp only [prepThirdState, m]; split_ifs <;> try omega
      simp only [zero_add]; exact hAL i
    have h3B : (fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨2 * m + i, by omega⟩)) =
        leftHalf bV := by
      funext i; dsimp only [prepThirdState, m]; split_ifs <;> try omega
      exact hBL i
    have h3C : (fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨4 * m + i, by omega⟩)) =
        leftHalf cV + rightHalf cV := by
      funext i; dsimp only [prepThirdState, m]; split_ifs <;> try omega
      simp only [Nat.add_sub_cancel_left, bitEquiv_symm_xor, Pi.add_apply]; rw [hCL, hCR]
    have h3C' : (fun i : Fin m ↦ bitEquiv.symm (prepThirdState k x ⟨6 * m + i, by omega⟩)) =
        leftHalf c'V + rightHalf cV := by
      funext i; dsimp only [prepThirdState, m]; split_ifs <;> try omega
      simp only [Nat.add_sub_cancel_left, bitEquiv_symm_xor, Pi.add_apply]; rw [hC'L, hCR]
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

/-! ### Section 3.2 Linear-Depth Multiplier, Table 1 Asymptotics, and `GF(2^4)` Witness -/

/-- Qubit count of the Section 3.2 linear-depth binary field multiplier (`O(n log n)`). -/
abbrev linearDepthQubits (n : ℕ) : ℕ :=
  multQubits n (linPhaseAncillas (Nat.clog 2 n))

/-- Exact parallel depth of the Section 3.2 `{H, CNOT, CCZ}` linear-depth multiplier (`O(n)`). -/
def linearDepthDepthBound (n : ℕ) : ℕ :=
  2 + 2 * n + (9 * 2 ^ Nat.clog 2 n - 8)

/-- **Section 3.2 linear-depth `{H, CNOT, CCZ}` binary field multiplier** (`main.tex:432-475`) for
any monic degree-`n` polynomial `P`, achieving `O(n)` depth, `O(n log n)` qubits, and
`3 ^ ⌈log₂ n⌉ = O(n^{log₂ 3})` CCZ gates. -/
noncomputable def linearDepthMultiplier {n : ℕ} (hn : 0 < n) (P : (ZMod 2)[X]) :
    LayeredCircuit (linearDepthQubits n) :=
  buildMultiplierFromPhase hn (linPhaseAncillas (Nat.clog 2 n))
    (linearMapCnotCircuit (reductionTransposeMat n P)
      (multEmbC n (linPhaseAncillas (Nat.clog 2 n)))
      (multEmbC' n (linPhaseAncillas (Nat.clog 2 n)))
      (fun j i h ↦ by
        have hv := congr_arg Fin.val h; rw [val_multEmbC, val_multEmbC'] at hv; omega))
    (linearDepthPhaseCircuit (Nat.clog 2 n))

theorem depth_linearDepthMultiplier {n : ℕ} (hn : 0 < n) (P : (ZMod 2)[X]) :
    (linearDepthMultiplier hn P).depth = linearDepthDepthBound n := by
  rw [linearDepthMultiplier, depth_buildMultiplierFromPhase, depth_linearMapCnotCircuit,
    depth_linearDepthPhaseCircuit, linearDepthDepthBound]

theorem cczCount_linearDepthMultiplier {n : ℕ} (hn : 0 < n) (P : (ZMod 2)[X]) :
    (linearDepthMultiplier hn P).cczCount = subquadraticToffoliBound n := by
  rw [linearDepthMultiplier,
    cczCount_buildMultiplierFromPhase _ _ _ _ (isCnotOnly_linearMapCnotCircuit _ _ _ _),
    cczCount_linearDepthPhaseCircuit, subquadraticToffoliBound_eq]

theorem isHadamardCnotCcz_linearDepthMultiplier {n : ℕ} (hn : 0 < n) (P : (ZMod 2)[X]) :
    (linearDepthMultiplier hn P).IsHadamardCnotCcz :=
  isHadamardCnotCcz_buildMultiplierFromPhase _ _ _ _
    (isCnotOnly_linearMapCnotCircuit _ _ _ _) (isCnotCcz_linearDepthPhaseCircuit _)

/-- Exact multiplication semantics of the Section 3.2 linear-depth `{H, CNOT, CCZ}` multiplier:
`|a, b, y, 0⟩ ↦ |a, b, y ⊕ (a · b mod P), 0⟩`, cleanly uncomputing all ancillas. -/
theorem eval_linearDepthMultiplier_ket {n : ℕ} (hn : 0 < n) {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (a b y : Fin n → Bool) :
    (linearDepthMultiplier hn P).eval
      (ket (multInitState n (linPhaseAncillas (Nat.clog 2 n)) a b y)) =
      ket (multInitState n (linPhaseAncillas (Nat.clog 2 n)) a b fun i ↦
        y i ^^ bitEquiv (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i)) := by
  apply eval_buildMultiplierFromPhase_ket hn _ hPm hPd
  · intro a' b' c'
    rw [eval_linearMapCnotCircuit_ket]
    congr 1
    rw [← glue_multEmbC'_initState]
    congr 1
    funext i
    rw [multInitState_embC', Bool.false_xor]
    have hsrc : (fun j : Fin n ↦ bitEquiv.symm
        (multInitState n (linPhaseAncillas (Nat.clog 2 n)) a' b' c' (multEmbC n _ j))) =
        bitEquiv.symm ∘ c' := by
      funext j; simp [multInitState_embC]
    rw [hsrc, ← reductionTransposeVec_eq_mulVec]
    rfl
  · exact eval_linearDepthPhaseCircuit_ket (Nat.clog 2 n)

/-- Section 3.2 linear-depth `{H, CNOT, Toffoli}` binary field multiplier. -/
noncomputable def linearDepthMultiplierToffoli {n : ℕ} (hn : 0 < n) (P : (ZMod 2)[X]) :
    LayeredCircuit (linearDepthQubits n) :=
  (linearDepthMultiplier hn P).cczToToffoli

theorem isHadamardCnotToffoli_linearDepthMultiplierToffoli {n : ℕ} (hn : 0 < n)
    (P : (ZMod 2)[X]) :
    (linearDepthMultiplierToffoli hn P).IsHadamardCnotToffoli :=
  LayeredCircuit.isHadamardCnotToffoli_cczToToffoli _

theorem toffoliCount_linearDepthMultiplierToffoli {n : ℕ} (hn : 0 < n) (P : (ZMod 2)[X]) :
    (linearDepthMultiplierToffoli hn P).toffoliCount = subquadraticToffoliBound n := by
  rw [linearDepthMultiplierToffoli, LayeredCircuit.toffoliCount_cczToToffoli _
    (LayeredCircuit.toffoliCount_eq_zero_of_isHadamardCnotCcz
      (isHadamardCnotCcz_linearDepthMultiplier hn P)),
    cczCount_linearDepthMultiplier]

theorem depth_linearDepthMultiplierToffoli_le {n : ℕ} (hn : 0 < n) (P : (ZMod 2)[X]) :
    (linearDepthMultiplierToffoli hn P).depth ≤ 3 * linearDepthDepthBound n := by
  rw [linearDepthMultiplierToffoli, ← depth_linearDepthMultiplier hn P]
  exact LayeredCircuit.depth_cczToToffoli_le _

theorem eval_linearDepthMultiplierToffoli_ket {n : ℕ} (hn : 0 < n) {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (a b y : Fin n → Bool) :
    (linearDepthMultiplierToffoli hn P).eval
      (ket (multInitState n (linPhaseAncillas (Nat.clog 2 n)) a b y)) =
      ket (multInitState n (linPhaseAncillas (Nat.clog 2 n)) a b fun i ↦
        y i ^^ bitEquiv (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i)) := by
  rw [linearDepthMultiplierToffoli, LayeredCircuit.eval_cczToToffoli,
    eval_linearDepthMultiplier_ket hn hPm hPd]

/-- Table 1 (`main.tex:93`): Section 3.2 qubit count is `O(n log_2 n)`. -/
theorem isBigO_linearDepth_qubits :
    (fun n : ℕ ↦ (linearDepthQubits n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨12, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) h2
  have hN : 2 ^ Nat.clog 2 n < 2 * n := pow_clog_two_lt_two_mul (by omega)
  have hanc : linPhaseAncillas (Nat.clog 2 n) ≤ n * Nat.clog 2 n := by
    rw [linPhaseAncillas_eq]
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mp (Nat.sub_lt hpos (by omega : 0 < 1))
    nlinarith
  have hq : linearDepthQubits n ≤ 10 * n + n * Nat.clog 2 n := by
    unfold linearDepthQubits
    rw [multQubits_eq]
    omega
  have hqR : (linearDepthQubits n : ℝ) ≤ 10 * (n : ℝ) + (n : ℝ) * (Nat.clog 2 n : ℝ) := by
    exact_mod_cast hq
  have hcl := clog_two_le_logb_add_one hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- Table 1 (`main.tex:93`): Section 3.2 circuit depth is `O(n)`. -/
theorem isBigO_linearDepth_depth :
    (fun n : ℕ ↦ (linearDepthDepthBound n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hN : 2 ^ Nat.clog 2 n < 2 * n := pow_clog_two_lt_two_mul (by omega)
  have hd : linearDepthDepthBound n ≤ 20 * n := by
    unfold linearDepthDepthBound; omega
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hd

/-- Table 1 (`main.tex:93`): Section 3.2 space-time cost (`qubits * depth`) is
`O(n^2 log_2 n)`. -/
theorem isBigO_linearDepth_spacetime :
    (fun n : ℕ ↦ ((linearDepthQubits n * linearDepthDepthBound n : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) := by
  have h := isBigO_linearDepth_qubits.mul isBigO_linearDepth_depth
  refine h.congr (fun n ↦ by push_cast; rfl) (fun n ↦ by ring)

/-- Concrete non-vacuity witness for Appendix C Figure 4 (`GF(2^4)` with `P(x) = x^4 + x + 1`):
`linearDepthMultiplier` implements exact `GF(2^4)` multiplication with `9` CCZ gates, depth `38`,
and `4` recursive phase ancillas. -/
theorem gf4_linearDepth_witness :
    Irreducible gf4Poly ∧
    (linearDepthMultiplier (by omega : 0 < 4) gf4Poly).cczCount = 9 ∧
    (linearDepthMultiplier (by omega : 0 < 4) gf4Poly).depth = 38 ∧
    linPhaseAncillas (Nat.clog 2 4) = 4 := by
  refine ⟨irreducible_gf4Poly, ?_, ?_, by decide⟩
  · rw [cczCount_linearDepthMultiplier]; decide
  · rw [depth_linearDepthMultiplier]; decide

end Papers.arxiv_2501_16136
