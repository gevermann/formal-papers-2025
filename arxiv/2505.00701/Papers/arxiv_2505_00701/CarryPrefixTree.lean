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

public import Papers.arxiv_2505_00701.ToffoliDecomp

import Papers.arxiv_2505_00701.BlockPhaseCircuit
import Mathlib.Tactic.Linarith

/-!
# Log-Depth Binary Parallel Prefix-Carry Circuit

This module constructs an `ArityBounded 2`, depth-`O(d)`, linear-size binary parallel prefix-carry
tree `prefixCarryCircuit d` on `2^d` generate/propagate blocks, used as the carry-lookahead spine
for the log-depth, sublinear-ancilla classical-quantum and quantum-quantum adders of Theorems 4
and 5 (`cor:rand-qft` and `thm:purified-approx-qft`).

## Main definitions

* `Papers.arxiv_2505_00701.gpCompose`, `Papers.arxiv_2505_00701.carrySeq`: associative
  generate/propagate composition and prefix-carry recurrence.
* `Papers.arxiv_2505_00701.prefixCarryWires`, `Papers.arxiv_2505_00701.prefixCarryCircuit`:
  depth-`≤ 34 * d + 1`, gate-count-`≤ 35 * 2^d`, `ArityBounded 2` binary prefix-carry circuit
  XORing `carrySeq` into `2^d` target qubits with clean ancilla uncomputation.

## Main results

* `Papers.arxiv_2505_00701.eval_prefixCarryCircuit_ket`: exact computational-basis action of
  `prefixCarryCircuit d`, together with `depth_prefixCarryCircuit_le`,
  `gateCount_prefixCarryCircuit_le`, and `arityBounded_prefixCarryCircuit`.
-/

public section

namespace Papers.arxiv_2505_00701

open Cslib.Quantum

section PrefixCarryTree

/-- Associative generate/propagate composition:
`(gL, pL) ⋆ (gR, pR) = (gR || (pR && gL), pR && pL)`. -/
@[expose] def gpCompose (a b : Bool × Bool) : Bool × Bool :=
  (b.1 || (b.2 && a.1), b.2 && a.2)

/-- Sequential carry recurrence on a stream of `(g, p)` pairs:
`c_0 = false`, `c_{j+1} = g_j || (p_j && c_j)`. -/
@[expose] def carrySeq (gp : ℕ → Bool × Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => (gp j).1 || ((gp j).2 && carrySeq gp j)

/-- Base case of `carrySeq`. -/
theorem carrySeq_zero (gp : ℕ → Bool × Bool) : carrySeq gp 0 = false := by rfl

/-- Step recurrence of `carrySeq`. -/
theorem carrySeq_succ (gp : ℕ → Bool × Bool) (j : ℕ) :
    carrySeq gp (j + 1) = ((gp j).1 || ((gp j).2 && carrySeq gp j)) := by rfl

/-- Paired `(g, p)` stream merging adjacent blocks `(2k, 2k+1)`. -/
@[expose] def pairGP (gp : ℕ → Bool × Bool) (k : ℕ) : Bool × Bool :=
  gpCompose (gp (2 * k)) (gp (2 * k + 1))

/-- Mutual exclusion `!(g && p)` is preserved by `gpCompose`. -/
theorem gpCompose_mutex {a b : Bool × Bool} (ha : !(a.1 && a.2)) (hb : !(b.1 && b.2)) :
    !((gpCompose a b).1 && (gpCompose a b).2) := by
  rcases a with ⟨g1, p1⟩; rcases b with ⟨g2, p2⟩
  cases g1 <;> cases p1 <;> cases g2 <;> cases p2 <;> simp_all [gpCompose]

/-- Under mutual exclusion `!(g && p)`, `g || (p && c) = g ^^ (p && c)`. -/
theorem or_and_eq_xor_and_of_mutex {g p c : Bool} (h : !(g && p)) :
    (g || (p && c)) = (g ^^ (p && c)) := by
  cases g <;> cases p <;> cases c <;> simp_all

/-- Even carries of `gp` equal the carries of the paired stream `pairGP gp`. -/
theorem carrySeq_pairGP (gp : ℕ → Bool × Bool) (k : ℕ) :
    carrySeq (pairGP gp) k = carrySeq gp (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, carrySeq, carrySeq, carrySeq, ih, pairGP, gpCompose]
    cases (gp (2 * k)).1 <;> cases (gp (2 * k)).2 <;>
      cases (gp (2 * k + 1)).1 <;> cases (gp (2 * k + 1)).2 <;>
      cases carrySeq gp (2 * k) <;> rfl

/-- Total number of `(g, p)` pairs in a complete binary tree of depth `d` (`= 2^(d+1) - 1`). -/
@[expose] def upNodes : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 ^ (d + 1) + upNodes d

/-- Closed form: `upNodes d = 2 ^ (d + 1) - 1`. -/
theorem upNodes_eq (d : ℕ) : upNodes d = 2 ^ (d + 1) - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [upNodes, ih]
    have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ']
    omega

/-- `2 ^ d ≤ upNodes d` for all `d`. -/
theorem pow_le_upNodes (d : ℕ) : 2 ^ d ≤ upNodes d := by
  rw [upNodes_eq, pow_succ']
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- 6-qubit merge gadget `(gL, pL, gR, pR, G, P)` computing
`G ↦ G ^^ gR ^^ (pR && gL)` and `P ↦ P ^^ (pR && pL)` in depth `11`, `11` 2-qubit gates. -/
private noncomputable def gpMergeGadget : LayeredCircuit 6 :=
  LayeredCircuit.concat
    [ singlePlacedGate (wirePair (2 : Fin 6) 4 (by decide)) Gate.cnot
    , toffoliOnWires (3 : Fin 6) 0 4 (by decide) (by decide) (by decide)
    , toffoliOnWires (3 : Fin 6) 1 5 (by decide) (by decide) (by decide) ]

private theorem depth_gpMergeGadget : gpMergeGadget.depth = 11 := by
  simp [gpMergeGadget, LayeredCircuit.depth_concat, depth_toffoliOnWires]

private theorem gateCount_gpMergeGadget : gpMergeGadget.gateCount = 11 := by
  simp [gpMergeGadget, LayeredCircuit.gateCount_concat, gateCount_toffoliOnWires]

private theorem arityBounded_gpMergeGadget : gpMergeGadget.ArityBounded 2 := by
  unfold gpMergeGadget
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact arityBounded_singlePlacedGate _ _ le_rfl
  · exact arityBounded_toffoliOnWires _ _ _ _ _ _
  · exact arityBounded_toffoliOnWires _ _ _ _ _ _

private theorem eval_gpMergeGadget_ket (u : Fin 6 → Bool) (hmut : !(u 2 && u 3)) :
    gpMergeGadget.eval (ket u) =
      ket (fun i : Fin 6 =>
        if i = 4 then u 4 ^^ (gpCompose (u 0, u 1) (u 2, u 3)).1
        else if i = 5 then u 5 ^^ (gpCompose (u 0, u 1) (u 2, u 3)).2
        else u i) := by
  unfold gpMergeGadget
  simp only [eval_concat_cons, eval_concat_nil, eval_singlePlacedGate, eval_place_cnot_ket,
    eval_toffoliOnWires_ket]
  congr 1; funext i
  fin_cases i
  · simp [Function.update]
  · simp [Function.update]
  · simp [Function.update]
  · simp [Function.update]
  · simp only [Function.update, Fin.isValue, show (⟨4, by decide⟩ : Fin 6) = 4 from rfl,
      show (4 : Fin 6) ≠ 5 by decide, show (3 : Fin 6) ≠ 4 by decide,
      show (0 : Fin 6) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte]
    rw [gpCompose, or_and_eq_xor_and_of_mutex hmut]
    cases u 4 <;> cases u 2 <;> cases u 3 <;> cases u 0 <;> rfl
  · simp [Function.update, gpCompose]

/-- 4-qubit odd-carry gadget `(g, p, cEven, cOdd)` computing
`cOdd ↦ cOdd ^^ g ^^ (p && cEven)` in depth `6`, `6` 2-qubit gates. -/
private noncomputable def oddCarryGadget : LayeredCircuit 4 :=
  LayeredCircuit.concat
    [ singlePlacedGate (wirePair (0 : Fin 4) 3 (by decide)) Gate.cnot
    , toffoliOnWires (1 : Fin 4) 2 3 (by decide) (by decide) (by decide) ]

private theorem depth_oddCarryGadget : oddCarryGadget.depth = 6 := by
  simp [oddCarryGadget, LayeredCircuit.depth_concat, depth_toffoliOnWires]

private theorem gateCount_oddCarryGadget : oddCarryGadget.gateCount = 6 := by
  simp [oddCarryGadget, LayeredCircuit.gateCount_concat, gateCount_toffoliOnWires]

private theorem arityBounded_oddCarryGadget : oddCarryGadget.ArityBounded 2 := by
  unfold oddCarryGadget
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact arityBounded_singlePlacedGate _ _ le_rfl
  · exact arityBounded_toffoliOnWires _ _ _ _ _ _

private theorem eval_oddCarryGadget_ket (u : Fin 4 → Bool) (hmut : !(u 0 && u 1)) :
    oddCarryGadget.eval (ket u) =
      ket (Function.update u 3 (u 3 ^^ (u 0 || (u 1 && u 2)))) := by
  unfold oddCarryGadget
  simp only [eval_concat_cons, eval_concat_nil, eval_singlePlacedGate, eval_place_cnot_ket,
    eval_toffoliOnWires_ket]
  congr 1; funext i
  fin_cases i
  · simp [Function.update]
  · simp [Function.update]
  · simp [Function.update]
  · simp only [Function.update, Fin.isValue, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, ↓reduceDIte]
    rw [or_and_eq_xor_and_of_mutex hmut]
    cases u 3 <;> cases u 0 <;> cases u 1 <;> cases u 2 <;> rfl

/-- Raw target index function for `upMergeEmb`. -/
private def upMergeIdx (d : ℕ) (k : ℕ) (i : Fin 6) : ℕ :=
  if i.val = 0 then 4 * k
  else if i.val = 1 then 4 * k + 1
  else if i.val = 2 then 4 * k + 2
  else if i.val = 3 then 4 * k + 3
  else if i.val = 4 then 2 * 2 ^ (d + 1) + 2 * k
  else 2 * 2 ^ (d + 1) + 2 * k + 1

/-- Embedding of the `k`-th merge gadget (`0 ≤ k < 2^d`) into `2 * upNodes (d + 1)` wires. -/
private def upMergeEmb (d : ℕ) (k : Fin (2 ^ d)) : Fin 6 ↪ Fin (2 * upNodes (d + 1)) where
  toFun i :=
    ⟨upMergeIdx d k.val i, by
      have hpow : 2 ^ d ≤ upNodes d := pow_le_upNodes d
      have hlt := k.isLt
      unfold upMergeIdx
      split_ifs <;> (rw [upNodes, pow_succ']; omega)⟩
  inj' i j h := by
    have hv := congrArg Fin.val h
    have hlt := k.isLt
    fin_cases i <;> fin_cases j <;> simp [upMergeIdx, pow_succ'] at hv ⊢ <;> omega

private theorem upMergeEmb_val (d : ℕ) (k : Fin (2 ^ d)) (i : Fin 6) :
    (upMergeEmb d k i : ℕ) = upMergeIdx d k.val i :=
  rfl

private theorem upMergeEmb_disjoint (d : ℕ) {k₁ k₂ : Fin (2 ^ d)} (hne : k₁ ≠ k₂)
    (i j : Fin 6) : upMergeEmb d k₁ i ≠ upMergeEmb d k₂ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [upMergeEmb_val, upMergeEmb_val] at hv
  have h1 := k₁.isLt; have h2 := k₂.isLt
  have hk : k₁.val ≠ k₂.val := fun he => hne (Fin.ext he)
  fin_cases i <;> fin_cases j <;> simp [upMergeIdx, pow_succ'] at hv <;> omega

/-- Parallel merge stage for level `d + 1` of the up-sweep. -/
private noncomputable def upMergeStage (d : ℕ) : LayeredCircuit (2 * upNodes (d + 1)) :=
  let Cs : List (LayeredCircuit (2 * upNodes (d + 1))) :=
    (List.finRange (2 ^ d)).map fun k => gpMergeGadget.mapWires (upMergeEmb d k)
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange (2 ^ d)).imp fun {k₁ k₂} hne =>
      LayeredCircuit.wiresDisjoint_mapWires (upMergeEmb_disjoint d hne) _ _
  LayeredCircuit.parallelList Cs hdisj

/-- Embedding of the suffix `2 * upNodes d` wires into `2 * upNodes (d + 1)` wires. -/
private def upTailEmb (d : ℕ) : Fin (2 * upNodes d) ↪ Fin (2 * upNodes (d + 1)) :=
  blockEmb (2 * 2 ^ (d + 1)) (by rw [upNodes]; omega)

/-- Recursive up-sweep circuit of depth `d` on `2 * upNodes d` wires. -/
private noncomputable def upSweepCircuit : (d : ℕ) → LayeredCircuit (2 * upNodes d)
  | 0 => LayeredCircuit.empty
  | d + 1 =>
    LayeredCircuit.concat
      [ upMergeStage d
      , (upSweepCircuit d).mapWires (upTailEmb d) ]

/-- Expected bit value of the up-sweep state on `2 * upNodes d` wires given leaf pairs `gp`. -/
private def upTreeState : (d : ℕ) → (ℕ → Bool × Bool) → (Fin (2 * upNodes d) → Bool)
  | 0, gp => fun i => if i.val = 0 then (gp 0).1 else (gp 0).2
  | d + 1, gp => fun i =>
    if h : i.val < 2 * 2 ^ (d + 1) then
      if i.val % 2 = 0 then (gp (i.val / 2)).1 else (gp (i.val / 2)).2
    else
      upTreeState d (pairGP gp) ⟨i.val - 2 * 2 ^ (d + 1), by
        have hi := i.isLt; have hu : upNodes (d + 1) = 2 ^ (d + 1) + upNodes d := rfl; omega⟩

/-- Initial state before up-sweep: leaf pairs `gp` in `[0, 2 * 2^d)`, zeros elsewhere. -/
private def upInitState (d : ℕ) (gp : ℕ → Bool × Bool) (i : Fin (2 * upNodes d)) : Bool :=
  if i.val < 2 * 2 ^ d then
    if i.val % 2 = 0 then (gp (i.val / 2)).1 else (gp (i.val / 2)).2
  else false

private theorem depth_upSweepCircuit_le (d : ℕ) : (upSweepCircuit d).depth ≤ 11 * d := by
  induction d with
  | zero => simp [upSweepCircuit]
  | succ d ih =>
    simp only [upSweepCircuit, LayeredCircuit.depth_concat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_mapWires]
    have hstage : (upMergeStage d).depth ≤ 11 := by
      unfold upMergeStage
      refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
      simp only [List.mem_map] at hC
      obtain ⟨k, _, rfl⟩ := hC
      rw [LayeredCircuit.depth_mapWires, depth_gpMergeGadget]
    omega

private theorem gateCount_upSweepCircuit (d : ℕ) :
    (upSweepCircuit d).gateCount = 11 * (2 ^ d - 1) := by
  induction d with
  | zero => simp [upSweepCircuit]
  | succ d ih =>
    simp only [upSweepCircuit, LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.gateCount_mapWires, ih]
    have hstage : (upMergeStage d).gateCount = 11 * 2 ^ d := by
      unfold upMergeStage
      rw [LayeredCircuit.gateCount_parallelList, List.map_map]
      have hconst : ((List.finRange (2 ^ d)).map
          (LayeredCircuit.gateCount ∘ fun k => gpMergeGadget.mapWires (upMergeEmb d k))).sum =
          ((List.finRange (2 ^ d)).map fun _ => 11).sum := by
        congr 1; refine List.map_congr_left fun k _ => ?_
        simp [gateCount_gpMergeGadget]
      rw [hconst, sum_map_const_finRange, mul_comm]
    rw [hstage, pow_succ']
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
    omega

private theorem arityBounded_upSweepCircuit (d : ℕ) : (upSweepCircuit d).ArityBounded 2 := by
  induction d with
  | zero => exact LayeredCircuit.arityBounded_empty 2
  | succ d ih =>
    unfold upSweepCircuit
    refine LayeredCircuit.arityBounded_concat fun C hC => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · unfold upMergeStage
      refine LayeredCircuit.arityBounded_parallelList _ _ fun C hC => ?_
      simp only [List.mem_map] at hC
      obtain ⟨k, _, rfl⟩ := hC
      exact LayeredCircuit.arityBounded_mapWires _ arityBounded_gpMergeGadget
    · exact LayeredCircuit.arityBounded_mapWires _ ih

private theorem eval_upSweepCircuit_ket (d : ℕ) (gp : ℕ → Bool × Bool)
    (hmut : ∀ j < 2 ^ d, !((gp j).1 && (gp j).2)) :
    (upSweepCircuit d).eval (ket (upInitState d gp)) = ket (upTreeState d gp) := by
  induction d generalizing gp with
  | zero =>
    simp only [upSweepCircuit, eval_empty]
    congr 1; funext i
    have hi : i.val < 2 := by simpa [upNodes] using i.isLt
    unfold upInitState upTreeState
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : i.val = 1 := by omega
      simp [h1]
  | succ d ih =>
    unfold upSweepCircuit
    simp only [eval_concat_cons, eval_concat_nil]
    let midState : Fin (2 * upNodes (d + 1)) → Bool := fun i =>
      if i.val < 2 * 2 ^ (d + 1) then
        if i.val % 2 = 0 then (gp (i.val / 2)).1 else (gp (i.val / 2)).2
      else if i.val < 2 * 2 ^ (d + 1) + 2 * 2 ^ d then
        let rel := i.val - 2 * 2 ^ (d + 1)
        if rel % 2 = 0 then (pairGP gp (rel / 2)).1 else (pairGP gp (rel / 2)).2
      else false
    have hstage : (upMergeStage d).eval (ket (upInitState (d + 1) gp)) = ket midState := by
      unfold upMergeStage
      let mod (k : Fin (2 ^ d)) (i : Fin (2 * upNodes (d + 1))) : Prop :=
        i = upMergeEmb d k 4 ∨ i = upMergeEmb d k 5
      have hmod_disj : ∀ k₁ k₂ : Fin (2 ^ d), k₁ ≠ k₂ → ∀ i, mod k₁ i → ¬mod k₂ i := by
        rintro k₁ k₂ hne i (rfl | rfl) (h | h)
        · exact upMergeEmb_disjoint d hne 4 4 h
        · exact upMergeEmb_disjoint d hne 4 5 h
        · exact upMergeEmb_disjoint d hne 5 4 h
        · exact upMergeEmb_disjoint d hne 5 5 h
      let target (i : Fin (2 * upNodes (d + 1))) : Bool :=
        let rel := i.val - 2 * 2 ^ (d + 1)
        if rel % 2 = 0 then (pairGP gp (rel / 2)).1 else (pairGP gp (rel / 2)).2
      rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj (upInitState (d + 1) gp)
        target]
      · congr 1; funext i
        by_cases hi1 : i.val < 2 * 2 ^ (d + 1)
        · have hno : ¬∃ k : Fin (2 ^ d), mod k i := by
            rintro ⟨k, rfl | rfl⟩
            · rw [upMergeEmb_val] at hi1; simp [upMergeIdx] at hi1
            · rw [upMergeEmb_val] at hi1; simp [upMergeIdx] at hi1; omega
          simp [hno, midState, upInitState, hi1]
        · by_cases hi2 : i.val < 2 * 2 ^ (d + 1) + 2 * 2 ^ d
          · set rel := i.val - 2 * 2 ^ (d + 1)
            have hex : ∃ k : Fin (2 ^ d), mod k i := by
              refine ⟨⟨rel / 2, by omega⟩, ?_⟩
              by_cases hev : rel % 2 = 0
              · left; exact Fin.ext (by rw [upMergeEmb_val]; simp [upMergeIdx]; omega)
              · right; exact Fin.ext (by rw [upMergeEmb_val]; simp [upMergeIdx]; omega)
            simp [hex, midState, target, hi1, hi2]
          · have hno : ¬∃ k : Fin (2 ^ d), mod k i := by
              rintro ⟨k, rfl | rfl⟩
              · have := k.isLt; rw [upMergeEmb_val] at hi2; simp [upMergeIdx] at hi2
              · have := k.isLt; rw [upMergeEmb_val] at hi2; simp [upMergeIdx] at hi2; omega
            simp [hno, midState, upInitState, hi1, hi2]
      · intro k st hbase hown
        have hleaf : ∀ i : Fin (2 * upNodes (d + 1)), i.val < 2 * 2 ^ (d + 1) →
            st i = upInitState (d + 1) gp i := fun i hi => hbase i fun k' hk' => by
          rcases hk' with rfl | rfl
          · rw [upMergeEmb_val] at hi; simp [upMergeIdx] at hi
          · rw [upMergeEmb_val] at hi; simp [upMergeIdx] at hi; omega
        have hval_leaf : ∀ (m : Fin 6) (v : ℕ), (upMergeEmb d k m : ℕ) = v →
            v < 2 * 2 ^ (d + 1) →
            st (upMergeEmb d k m) =
              if v % 2 = 0 then (gp (v / 2)).1 else (gp (v / 2)).2 := fun m v hv hlt => by
          rw [hleaf _ (by omega)]
          unfold upInitState
          rw [hv, ite_eq_left hlt]
        have h0_val : st (upMergeEmb d k 0) = (gp (2 * k.val)).1 := by
          rw [hval_leaf 0 (4 * k.val) (by simp [upMergeEmb_val, upMergeIdx])
            (by rw [pow_succ']; have := k.isLt; omega)]
          rw [ite_eq_left (by omega), show 4 * k.val / 2 = 2 * k.val by omega]
        have h1_val : st (upMergeEmb d k 1) = (gp (2 * k.val)).2 := by
          rw [hval_leaf 1 (4 * k.val + 1) (by simp [upMergeEmb_val, upMergeIdx])
            (by rw [pow_succ']; have := k.isLt; omega)]
          rw [ite_eq_right (by omega), show (4 * k.val + 1) / 2 = 2 * k.val by omega]
        have h2_val : st (upMergeEmb d k 2) = (gp (2 * k.val + 1)).1 := by
          rw [hval_leaf 2 (4 * k.val + 2) (by simp [upMergeEmb_val, upMergeIdx])
            (by rw [pow_succ']; have := k.isLt; omega)]
          rw [ite_eq_left (by omega), show (4 * k.val + 2) / 2 = 2 * k.val + 1 by omega]
        have h3_val : st (upMergeEmb d k 3) = (gp (2 * k.val + 1)).2 := by
          rw [hval_leaf 3 (4 * k.val + 3) (by simp [upMergeEmb_val, upMergeIdx])
            (by rw [pow_succ']; have := k.isLt; omega)]
          rw [ite_eq_right (by omega), show (4 * k.val + 3) / 2 = 2 * k.val + 1 by omega]
        have hz4 : st (upMergeEmb d k 4) = false := by
          rw [hown _ (Or.inl rfl)]; unfold upInitState
          rw [upMergeEmb_val]; simp [upMergeIdx]
        have hz5 : st (upMergeEmb d k 5) = false := by
          rw [hown _ (Or.inr rfl)]; unfold upInitState
          rw [upMergeEmb_val]; simp [upMergeIdx]; omega
        have hmut_k : !((st ∘ upMergeEmb d k) 2 && (st ∘ upMergeEmb d k) 3) := by
          simp only [Function.comp_apply, h2_val, h3_val]
          exact hmut (2 * k.val + 1) (by rw [pow_succ']; have := k.isLt; omega)
        refine eval_mapWires_ket_single gpMergeGadget (upMergeEmb d k)
          (eval_gpMergeGadget_ket (st ∘ upMergeEmb d k) hmut_k) ?_ ?_
        · intro j hj
          have hnot : ¬mod k j := by
            rintro (rfl | rfl)
            · exact hj ⟨4, rfl⟩
            · exact hj ⟨5, rfl⟩
          simp [hnot]
        · funext i
          fin_cases i
          · have hnot : ¬mod k (upMergeEmb d k 0) := by
              rintro (h | h)
              · exact (upMergeEmb d k).injective.ne (by decide : (0 : Fin 6) ≠ 4) h
              · exact (upMergeEmb d k).injective.ne (by decide : (0 : Fin 6) ≠ 5) h
            simp [hnot]
          · have hnot : ¬mod k (upMergeEmb d k 1) := by
              rintro (h | h)
              · exact (upMergeEmb d k).injective.ne (by decide : (1 : Fin 6) ≠ 4) h
              · exact (upMergeEmb d k).injective.ne (by decide : (1 : Fin 6) ≠ 5) h
            simp [hnot]
          · have hnot : ¬mod k (upMergeEmb d k 2) := by
              rintro (h | h)
              · exact (upMergeEmb d k).injective.ne (by decide : (2 : Fin 6) ≠ 4) h
              · exact (upMergeEmb d k).injective.ne (by decide : (2 : Fin 6) ≠ 5) h
            simp [hnot]
          · have hnot : ¬mod k (upMergeEmb d k 3) := by
              rintro (h | h)
              · exact (upMergeEmb d k).injective.ne (by decide : (3 : Fin 6) ≠ 4) h
              · exact (upMergeEmb d k).injective.ne (by decide : (3 : Fin 6) ≠ 5) h
            simp [hnot]
          · rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl]
            dsimp only [Function.comp_apply]
            rw [ite_eq_left (show mod k (upMergeEmb d k 4) from Or.inl rfl), ite_eq_left rfl]
            have hv4 : (upMergeEmb d k 4 : ℕ) = 2 * 2 ^ (d + 1) + 2 * k.val := by
              simp [upMergeEmb_val, upMergeIdx]
            simp only [target, hv4, hz4, h0_val, h1_val, h2_val, h3_val, pairGP, Bool.false_xor]
            rw [ite_eq_left (by omega : (2 * 2 ^ (d + 1) + 2 * k.val - 2 * 2 ^ (d + 1)) % 2 = 0),
              show (2 * 2 ^ (d + 1) + 2 * k.val - 2 * 2 ^ (d + 1)) / 2 = k.val by omega]
          · rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl]
            dsimp only [Function.comp_apply]
            rw [ite_eq_left (show mod k (upMergeEmb d k 5) from Or.inr rfl),
              ite_eq_right (by decide : (5 : Fin 6) ≠ 4), ite_eq_left rfl]
            have hv5 : (upMergeEmb d k 5 : ℕ) = 2 * 2 ^ (d + 1) + 2 * k.val + 1 := by
              simp [upMergeEmb_val, upMergeIdx]
            simp only [target, hv5, hz5, h0_val, h1_val, h2_val, h3_val, pairGP, Bool.false_xor]
            rw [ite_eq_right
                (by omega : ¬(2 * 2 ^ (d + 1) + 2 * k.val + 1 - 2 * 2 ^ (d + 1)) % 2 = 0),
              show (2 * 2 ^ (d + 1) + 2 * k.val + 1 - 2 * 2 ^ (d + 1)) / 2 = k.val by omega]
    rw [hstage]
    have hmut_pair : ∀ k < 2 ^ d, !((pairGP gp k).1 && (pairGP gp k).2) := fun k hk =>
      gpCompose_mutex (hmut (2 * k) (by rw [pow_succ']; omega))
        (hmut (2 * k + 1) (by rw [pow_succ']; omega))
    have hcomp : midState ∘ upTailEmb d = upInitState d (pairGP gp) := by
      funext j
      have hval : (upTailEmb d j : ℕ) = j.val + 2 * 2 ^ (d + 1) := blockEmb_apply_val _ _ j
      simp only [Function.comp_apply, midState, upInitState]
      rw [ite_eq_right (by rw [hval]; omega)]
      by_cases hj : j.val < 2 * 2 ^ d
      · rw [ite_eq_left (by rw [hval]; omega), ite_eq_left hj, hval]
        have hsub : j.val + 2 * 2 ^ (d + 1) - 2 * 2 ^ (d + 1) = j.val := by omega
        simp [hsub]
      · rw [ite_eq_right (by rw [hval]; omega), ite_eq_right hj]
    refine eval_mapWires_ket_single (upSweepCircuit d) (upTailEmb d)
      (by rw [hcomp]; exact ih (pairGP gp) hmut_pair) ?_ ?_
    · intro j hj
      have hjlt : j.val < 2 * 2 ^ (d + 1) := by
        by_contra hge
        have hlt := j.isLt
        have hu : upNodes (d + 1) = 2 ^ (d + 1) + upNodes d := rfl
        exact hj ⟨⟨j.val - 2 * 2 ^ (d + 1), by omega⟩,
          Fin.ext (by simp [upTailEmb, blockEmb_apply_val]; omega)⟩
      simp [upTreeState, midState, hjlt]
    · funext j
      have hval : (upTailEmb d j : ℕ) = j.val + 2 * 2 ^ (d + 1) := blockEmb_apply_val _ _ j
      simp only [Function.comp_apply, upTreeState]
      rw [dite_eq_right (by rw [hval]; omega)]
      congr 1; exact Fin.ext (by dsimp; rw [hval]; omega)

/-- Raw target index function for `downRecEmb`. -/
private def downRecIdx (d : ℕ) (i : ℕ) : ℕ :=
  if i < 2 * upNodes d then 2 * 2 ^ (d + 1) + i
  else 2 * upNodes (d + 1) + 2 * (i - 2 * upNodes d)

/-- Embedding of the recursive `downSweepCircuit d` into `2 * upNodes (d + 1) + 2^(d + 1)`. -/
private def downRecEmb (d : ℕ) :
    Fin (2 * upNodes d + 2 ^ d) ↪ Fin (2 * upNodes (d + 1) + 2 ^ (d + 1)) where
  toFun i :=
    ⟨downRecIdx d i.val, by
      have hi := i.isLt
      have hu : upNodes (d + 1) = 2 ^ (d + 1) + upNodes d := rfl
      unfold downRecIdx
      split_ifs
      · omega
      · rw [pow_succ']; omega⟩
  inj' i j h := by
    have hv := congrArg Fin.val h
    have hi := i.isLt; have hj := j.isLt
    have hu : upNodes (d + 1) = 2 ^ (d + 1) + upNodes d := rfl
    dsimp only at hv
    unfold downRecIdx at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem downRecEmb_val (d : ℕ) (i : Fin (2 * upNodes d + 2 ^ d)) :
    (downRecEmb d i : ℕ) = downRecIdx d i.val :=
  rfl

/-- Raw target index function for `downOddEmb`. -/
private def downOddIdx (d : ℕ) (k : ℕ) (i : Fin 4) : ℕ :=
  if i.val = 0 then 4 * k
  else if i.val = 1 then 4 * k + 1
  else if i.val = 2 then 2 * upNodes (d + 1) + 2 * k
  else 2 * upNodes (d + 1) + 2 * k + 1

/-- Embedding of the `k`-th odd-carry gadget (`0 ≤ k < 2^d`). -/
private def downOddEmb (d : ℕ) (k : Fin (2 ^ d)) :
    Fin 4 ↪ Fin (2 * upNodes (d + 1) + 2 ^ (d + 1)) where
  toFun i :=
    ⟨downOddIdx d k.val i, by
      have hlt := k.isLt
      have hu : upNodes (d + 1) = 2 ^ (d + 1) + upNodes d := rfl
      unfold downOddIdx
      split_ifs <;> (rw [pow_succ']; omega)⟩
  inj' i j h := by
    have hv := congrArg Fin.val h
    have hlt := k.isLt
    have hup := pow_le_upNodes (d + 1)
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    fin_cases i <;> fin_cases j <;> simp [downOddIdx] at hv ⊢ <;> omega

private theorem downOddEmb_val (d : ℕ) (k : Fin (2 ^ d)) (i : Fin 4) :
    (downOddEmb d k i : ℕ) = downOddIdx d k.val i :=
  rfl

private theorem downOddEmb_disjoint (d : ℕ) {k₁ k₂ : Fin (2 ^ d)} (hne : k₁ ≠ k₂)
    (i j : Fin 4) : downOddEmb d k₁ i ≠ downOddEmb d k₂ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [downOddEmb_val, downOddEmb_val] at hv
  have h1 := k₁.isLt; have h2 := k₂.isLt
  have hk : k₁.val ≠ k₂.val := fun he => hne (Fin.ext he)
  have hup := pow_le_upNodes (d + 1)
  have hp : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
  fin_cases i <;> fin_cases j <;> simp [downOddIdx] at hv <;> omega

/-- Parallel odd-carry stage for level `d + 1` of the down-sweep. -/
private noncomputable def downOddStage (d : ℕ) :
    LayeredCircuit (2 * upNodes (d + 1) + 2 ^ (d + 1)) :=
  let Cs : List (LayeredCircuit (2 * upNodes (d + 1) + 2 ^ (d + 1))) :=
    (List.finRange (2 ^ d)).map fun k => oddCarryGadget.mapWires (downOddEmb d k)
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange (2 ^ d)).imp fun {k₁ k₂} hne =>
      LayeredCircuit.wiresDisjoint_mapWires (downOddEmb_disjoint d hne) _ _
  LayeredCircuit.parallelList Cs hdisj

/-- Recursive down-sweep circuit of depth `d` on `2 * upNodes d + 2^d` wires. -/
private noncomputable def downSweepCircuit : (d : ℕ) → LayeredCircuit (2 * upNodes d + 2 ^ d)
  | 0 => LayeredCircuit.empty
  | d + 1 =>
    LayeredCircuit.concat
      [ (downSweepCircuit d).mapWires (downRecEmb d)
      , downOddStage d ]

/-- State entering `downSweepCircuit d`: `upTreeState d gp` followed by `2^d` zeros. -/
private def downInitState (d : ℕ) (gp : ℕ → Bool × Bool)
    (i : Fin (2 * upNodes d + 2 ^ d)) : Bool :=
  if h : i.val < 2 * upNodes d then upTreeState d gp ⟨i.val, h⟩ else false

/-- State leaving `downSweepCircuit d`: `upTreeState d gp` followed by `carrySeq gp j`. -/
private def downFinalState (d : ℕ) (gp : ℕ → Bool × Bool)
    (i : Fin (2 * upNodes d + 2 ^ d)) : Bool :=
  if h : i.val < 2 * upNodes d then upTreeState d gp ⟨i.val, h⟩
  else carrySeq gp (i.val - 2 * upNodes d)

private theorem depth_downSweepCircuit_le (d : ℕ) : (downSweepCircuit d).depth ≤ 6 * d := by
  induction d with
  | zero => simp [downSweepCircuit]
  | succ d ih =>
    simp only [downSweepCircuit, LayeredCircuit.depth_concat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_mapWires]
    have hstage : (downOddStage d).depth ≤ 6 := by
      unfold downOddStage
      refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
      simp only [List.mem_map] at hC
      obtain ⟨k, _, rfl⟩ := hC
      rw [LayeredCircuit.depth_mapWires, depth_oddCarryGadget]
    omega

private theorem gateCount_downSweepCircuit (d : ℕ) :
    (downSweepCircuit d).gateCount = 6 * (2 ^ d - 1) := by
  induction d with
  | zero => simp [downSweepCircuit]
  | succ d ih =>
    simp only [downSweepCircuit, LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.gateCount_mapWires, ih]
    have hstage : (downOddStage d).gateCount = 6 * 2 ^ d := by
      unfold downOddStage
      rw [LayeredCircuit.gateCount_parallelList, List.map_map]
      have hconst : ((List.finRange (2 ^ d)).map
          (LayeredCircuit.gateCount ∘ fun k => oddCarryGadget.mapWires (downOddEmb d k))).sum =
          ((List.finRange (2 ^ d)).map fun _ => 6).sum := by
        congr 1; refine List.map_congr_left fun k _ => ?_
        simp [gateCount_oddCarryGadget]
      rw [hconst, sum_map_const_finRange, mul_comm]
    rw [hstage, pow_succ']
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
    omega

private theorem arityBounded_downSweepCircuit (d : ℕ) : (downSweepCircuit d).ArityBounded 2 := by
  induction d with
  | zero => exact LayeredCircuit.arityBounded_empty 2
  | succ d ih =>
    unfold downSweepCircuit
    refine LayeredCircuit.arityBounded_concat fun C hC => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact LayeredCircuit.arityBounded_mapWires _ ih
    · unfold downOddStage
      refine LayeredCircuit.arityBounded_parallelList _ _ fun C hC => ?_
      simp only [List.mem_map] at hC
      obtain ⟨k, _, rfl⟩ := hC
      exact LayeredCircuit.arityBounded_mapWires _ arityBounded_oddCarryGadget

private theorem eval_downSweepCircuit_ket (d : ℕ) (gp : ℕ → Bool × Bool)
    (hmut : ∀ j < 2 ^ d, !((gp j).1 && (gp j).2)) :
    (downSweepCircuit d).eval (ket (downInitState d gp)) = ket (downFinalState d gp) := by
  induction d generalizing gp with
  | zero =>
    simp only [downSweepCircuit, eval_empty]
    congr 1; funext i
    unfold downInitState downFinalState
    split_ifs with h
    · rfl
    · have hi := i.isLt
      have hu : upNodes 0 = 1 := rfl
      have h0 : i.val - 2 * upNodes 0 = 0 := by omega
      rw [h0]; rfl
  | succ d ih =>
    unfold downSweepCircuit
    simp only [eval_concat_cons, eval_concat_nil]
    have hu : upNodes (d + 1) = 2 ^ (d + 1) + upNodes d := rfl
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    let midState : Fin (2 * upNodes (d + 1) + 2 ^ (d + 1)) → Bool := fun i =>
      if h : i.val < 2 * upNodes (d + 1) then upTreeState (d + 1) gp ⟨i.val, h⟩
      else
        let rel := i.val - 2 * upNodes (d + 1)
        if rel % 2 = 0 then carrySeq gp rel else false
    have hmut_pair : ∀ k < 2 ^ d, !((pairGP gp k).1 && (pairGP gp k).2) := fun k hk =>
      gpCompose_mutex (hmut (2 * k) (by omega)) (hmut (2 * k + 1) (by omega))
    have hstep1 : ((downSweepCircuit d).mapWires (downRecEmb d)).eval
        (ket (downInitState (d + 1) gp)) = ket midState := by
      have hcomp : downInitState (d + 1) gp ∘ downRecEmb d = downInitState d (pairGP gp) := by
        funext j
        simp only [Function.comp_apply, downInitState, downRecEmb_val, downRecIdx]
        by_cases hj : j.val < 2 * upNodes d
        · have h1 : 2 * 2 ^ (d + 1) + j.val < 2 * upNodes (d + 1) := by omega
          simp only [hj, ↓reduceIte, ↓reduceDIte, h1]
          conv_lhs => unfold upTreeState
          rw [dite_eq_right (by omega : ¬2 * 2 ^ (d + 1) + j.val < 2 * 2 ^ (d + 1))]
          congr 1; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬2 * upNodes (d + 1) + 2 * (j.val - 2 * upNodes d) < 2 * upNodes (d + 1) := by
            omega
          simp [hj, h1]
      refine eval_mapWires_ket_single (downSweepCircuit d) (downRecEmb d)
        (by rw [hcomp]; exact ih (pairGP gp) hmut_pair) ?_ ?_
      · intro j hj
        by_cases h1 : j.val < 2 * upNodes (d + 1)
        · simp [midState, downInitState, h1]
        · have hodd : (j.val - 2 * upNodes (d + 1)) % 2 ≠ 0 := by
            intro hev
            set k := (j.val - 2 * upNodes (d + 1)) / 2
            have hjlt := j.isLt
            have hk : k < 2 ^ d := by omega
            refine hj ⟨⟨2 * upNodes d + k, by omega⟩, Fin.ext ?_⟩
            rw [downRecEmb_val]; unfold downRecIdx; dsimp only
            rw [ite_eq_right (by omega)]; omega
          simp [midState, downInitState, h1, hodd]
      · funext j
        simp only [Function.comp_apply, midState, downFinalState, downRecEmb_val, downRecIdx]
        by_cases hj : j.val < 2 * upNodes d
        · have h1 : 2 * 2 ^ (d + 1) + j.val < 2 * upNodes (d + 1) := by omega
          simp only [hj, ↓reduceIte, ↓reduceDIte, h1]
          conv_lhs => unfold upTreeState
          rw [dite_eq_right (by omega : ¬2 * 2 ^ (d + 1) + j.val < 2 * 2 ^ (d + 1))]
          congr 1; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬2 * upNodes (d + 1) + 2 * (j.val - 2 * upNodes d) < 2 * upNodes (d + 1) := by
            omega
          simp only [hj, ↓reduceIte, ↓reduceDIte, h1]
          have hrel : 2 * upNodes (d + 1) + 2 * (j.val - 2 * upNodes d) -
              2 * upNodes (d + 1) = 2 * (j.val - 2 * upNodes d) := by omega
          have hev : (2 * (j.val - 2 * upNodes d)) % 2 = 0 := by omega
          simp only [hrel, hev, ↓reduceIte]
          exact (carrySeq_pairGP gp _).symm
    rw [hstep1]
    unfold downOddStage
    let mod (k : Fin (2 ^ d)) (i : Fin (2 * upNodes (d + 1) + 2 ^ (d + 1))) : Prop :=
      i = downOddEmb d k 3
    have hmod_disj : ∀ k₁ k₂ : Fin (2 ^ d), k₁ ≠ k₂ → ∀ i, mod k₁ i → ¬mod k₂ i := by
      rintro k₁ k₂ hne i rfl h
      exact downOddEmb_disjoint d hne 3 3 h
    let target (i : Fin (2 * upNodes (d + 1) + 2 ^ (d + 1))) : Bool :=
      carrySeq gp (i.val - 2 * upNodes (d + 1))
    rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj midState target]
    · congr 1; funext i
      by_cases hi : i.val < 2 * upNodes (d + 1)
      · have hno : ¬∃ k : Fin (2 ^ d), mod k i := by
          rintro ⟨k, rfl⟩; rw [downOddEmb_val] at hi; simp [downOddIdx] at hi; omega
        simp [hno, midState, downFinalState, hi]
      · set rel := i.val - 2 * upNodes (d + 1)
        by_cases hev : rel % 2 = 0
        · have hno : ¬∃ k : Fin (2 ^ d), mod k i := by
            rintro ⟨k, rfl⟩
            have hrel : rel = 2 * k.val + 1 := by
              change (downOddEmb d k 3 : ℕ) - 2 * upNodes (d + 1) = 2 * k.val + 1
              rw [downOddEmb_val]; simp [downOddIdx]; omega
            omega
          simp [hno, midState, downFinalState, hi, rel, hev]
        · have hex : ∃ k : Fin (2 ^ d), mod k i :=
            ⟨⟨rel / 2, by have := i.isLt; omega⟩,
              Fin.ext (by rw [downOddEmb_val]; simp [downOddIdx]; omega)⟩
          simp [hex, downFinalState, target, hi]
    · intro k st hbase hown
      have h0_val : st (downOddEmb d k 0) = (gp (2 * k.val)).1 := by
        have hnot : ∀ k', ¬mod k' (downOddEmb d k 0) := fun k' h => by
          have hv := congrArg Fin.val h; rw [downOddEmb_val, downOddEmb_val] at hv
          simp [downOddIdx] at hv; have := k.isLt; omega
        rw [hbase _ hnot]
        have hv : (downOddEmb d k 0 : ℕ) = 4 * k.val := by simp [downOddEmb_val, downOddIdx]
        have hlt1 : (downOddEmb d k 0 : ℕ) < 2 * upNodes (d + 1) := by
          rw [hv]; have := k.isLt; omega
        dsimp only [midState]
        rw [dite_eq_left hlt1]
        dsimp only [upTreeState]
        rw [dite_eq_left (by rw [hv]; have := k.isLt; omega), hv,
          ite_eq_left (by omega), show 4 * k.val / 2 = 2 * k.val by omega]
      have h1_val : st (downOddEmb d k 1) = (gp (2 * k.val)).2 := by
        have hnot : ∀ k', ¬mod k' (downOddEmb d k 1) := fun k' h => by
          have hv := congrArg Fin.val h; rw [downOddEmb_val, downOddEmb_val] at hv
          simp [downOddIdx] at hv; have := k.isLt; omega
        rw [hbase _ hnot]
        have hv : (downOddEmb d k 1 : ℕ) = 4 * k.val + 1 := by simp [downOddEmb_val, downOddIdx]
        have hlt1 : (downOddEmb d k 1 : ℕ) < 2 * upNodes (d + 1) := by
          rw [hv]; have := k.isLt; omega
        dsimp only [midState]
        rw [dite_eq_left hlt1]
        dsimp only [upTreeState]
        rw [dite_eq_left (by rw [hv]; have := k.isLt; omega), hv,
          ite_eq_right (by omega), show (4 * k.val + 1) / 2 = 2 * k.val by omega]
      have h2_val : st (downOddEmb d k 2) = carrySeq gp (2 * k.val) := by
        have hnot : ∀ k', ¬mod k' (downOddEmb d k 2) := fun k' h => by
          have hv := congrArg Fin.val h; rw [downOddEmb_val, downOddEmb_val] at hv
          simp [downOddIdx] at hv; omega
        rw [hbase _ hnot]
        have hv : (downOddEmb d k 2 : ℕ) = 2 * upNodes (d + 1) + 2 * k.val := by
          simp [downOddEmb_val, downOddIdx]
        simp only [midState, hv, show ¬2 * upNodes (d + 1) + 2 * k.val <
          2 * upNodes (d + 1) by omega, ↓reduceDIte]
        have hsub : 2 * upNodes (d + 1) + 2 * k.val - 2 * upNodes (d + 1) = 2 * k.val := by omega
        simp [hsub]
      have h3_val : st (downOddEmb d k 3) = false := by
        rw [hown _ rfl]
        have hv : (downOddEmb d k 3 : ℕ) = 2 * upNodes (d + 1) + 2 * k.val + 1 := by
          simp [downOddEmb_val, downOddIdx]
        simp only [midState, hv, show ¬2 * upNodes (d + 1) + 2 * k.val + 1 <
          2 * upNodes (d + 1) by omega, ↓reduceDIte]
        have hsub : 2 * upNodes (d + 1) + 2 * k.val + 1 - 2 * upNodes (d + 1) = 2 * k.val + 1 :=
          by omega
        simp [hsub]
      have hmut_k : !((st ∘ downOddEmb d k) 0 && (st ∘ downOddEmb d k) 1) := by
        simp only [Function.comp_apply, h0_val, h1_val]
        exact hmut (2 * k.val) (by have := k.isLt; omega)
      refine eval_mapWires_ket_single oddCarryGadget (downOddEmb d k)
        (eval_oddCarryGadget_ket (st ∘ downOddEmb d k) hmut_k) ?_ ?_
      · intro j hj
        have hnot : ¬mod k j := fun h => hj ⟨3, h.symm⟩
        simp [hnot]
      · funext i
        fin_cases i
        · simp [mod, (downOddEmb d k).injective.ne (by decide : (0 : Fin 4) ≠ 3)]
        · simp [mod, (downOddEmb d k).injective.ne (by decide : (1 : Fin 4) ≠ 3)]
        · simp [mod, (downOddEmb d k).injective.ne (by decide : (2 : Fin 4) ≠ 3)]
        · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
          dsimp only [Function.comp_apply]
          rw [ite_eq_left (show mod k (downOddEmb d k 3) from rfl), Function.update_self]
          have hv3 : (downOddEmb d k 3 : ℕ) = 2 * upNodes (d + 1) + 2 * k.val + 1 := by
            simp [downOddEmb_val, downOddIdx]
          simp only [target, hv3, h0_val, h1_val, h2_val, h3_val, Bool.false_xor]
          have hsub : 2 * upNodes (d + 1) + 2 * k.val + 1 - 2 * upNodes (d + 1) = 2 * k.val + 1 :=
            by omega
          rw [hsub, carrySeq]

/-- Number of scratch ancillas used by `prefixCarryCircuit d`:
`2 * (upNodes d - 2^d) + 2^d = 3 * 2^d - 2`. -/
@[expose] def prefixCarryScratch (d : ℕ) : ℕ :=
  2 * (upNodes d - 2 ^ d) + 2 ^ d

/-- Upper bound `prefixCarryScratch d ≤ 3 * 2 ^ d`. -/
theorem prefixCarryScratch_le (d : ℕ) : prefixCarryScratch d ≤ 3 * 2 ^ d := by
  unfold prefixCarryScratch
  rw [upNodes_eq, pow_succ']
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Total wire count of `prefixCarryCircuit d`:
`2 * 2^d` leaf `(g, p)` wires + `2^d` target carry wires + `prefixCarryScratch d` ancillas. -/
@[expose] def prefixCarryWires (d : ℕ) : ℕ :=
  2 * 2 ^ d + 2 ^ d + prefixCarryScratch d

/-- Wire count decomposition of `prefixCarryWires d`. -/
theorem prefixCarryWires_eq_add (d : ℕ) :
    prefixCarryWires d = 2 * 2 ^ d + 2 ^ d + prefixCarryScratch d := by rfl

/-- Upper bound `prefixCarryWires d ≤ 6 * 2 ^ d`. -/
theorem prefixCarryWires_le (d : ℕ) : prefixCarryWires d ≤ 6 * 2 ^ d := by
  unfold prefixCarryWires
  have := prefixCarryScratch_le d
  omega

private def prefixUpIdx (d i : ℕ) : ℕ :=
  if i < 2 * 2 ^ d then i else 3 * 2 ^ d + (i - 2 * 2 ^ d)

/-- Embedding of the `2 * upNodes d` up-sweep wires into `prefixCarryWires d`. -/
private def prefixUpEmb (d : ℕ) : Fin (2 * upNodes d) ↪ Fin (prefixCarryWires d) where
  toFun i :=
    ⟨prefixUpIdx d i.val, by
      have hpow := pow_le_upNodes d
      have hi := i.isLt
      unfold prefixUpIdx prefixCarryWires prefixCarryScratch
      split_ifs <;> omega⟩
  inj' i j h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    unfold prefixUpIdx at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem prefixUpEmb_val (d : ℕ) (i : Fin (2 * upNodes d)) :
    (prefixUpEmb d i : ℕ) = prefixUpIdx d i.val :=
  rfl

private def prefixDownIdx (d i : ℕ) : ℕ :=
  if i < 2 * upNodes d then prefixUpIdx d i
  else 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + (i - 2 * upNodes d)

/-- Embedding of the `2 * upNodes d + 2^d` down-sweep wires into `prefixCarryWires d`. -/
private def prefixDownEmb (d : ℕ) : Fin (2 * upNodes d + 2 ^ d) ↪ Fin (prefixCarryWires d) where
  toFun i :=
    ⟨prefixDownIdx d i.val, by
      have hpow := pow_le_upNodes d
      have hi := i.isLt
      unfold prefixDownIdx prefixUpIdx prefixCarryWires prefixCarryScratch
      split_ifs <;> omega⟩
  inj' i j h := by
    have hpow := pow_le_upNodes d
    have hv := congrArg Fin.val h
    dsimp only at hv
    unfold prefixDownIdx prefixUpIdx at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem prefixDownEmb_val (d : ℕ) (i : Fin (2 * upNodes d + 2 ^ d)) :
    (prefixDownEmb d i : ℕ) = prefixDownIdx d i.val :=
  rfl

private def prefixCopySrc (d : ℕ) (k : Fin (2 ^ d)) : Fin (prefixCarryWires d) :=
  ⟨3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + k.val, by
    have hk := k.isLt; unfold prefixCarryWires prefixCarryScratch; omega⟩

private def prefixCopyDst (d : ℕ) (k : Fin (2 ^ d)) : Fin (prefixCarryWires d) :=
  ⟨2 * 2 ^ d + k.val, by
    have hk := k.isLt; unfold prefixCarryWires prefixCarryScratch; omega⟩

private theorem prefixCopySrc_ne_dst (d : ℕ) (k : Fin (2 ^ d)) :
    prefixCopySrc d k ≠ prefixCopyDst d k := fun h => by
  have hv := congrArg Fin.val h
  unfold prefixCopySrc prefixCopyDst at hv
  dsimp only at hv
  omega

/-- Single parallel layer of `2^d` CNOT gates copying `tmp_c[j]` into target `couts[j]`. -/
private noncomputable def prefixCopyLayer (d : ℕ) : LayeredCircuit (prefixCarryWires d) :=
  let Cs : List (LayeredCircuit (prefixCarryWires d)) :=
    (List.finRange (2 ^ d)).map fun k =>
      singlePlacedGate (wirePair (prefixCopySrc d k) (prefixCopyDst d k)
        (prefixCopySrc_ne_dst d k)) Gate.cnot
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange (2 ^ d)).imp fun {k₁ k₂} hne L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂ i j h => by
      simp only [singlePlacedGate_layers, List.mem_singleton] at hL₁ hL₂
      subst hL₁; subst hL₂
      simp only [List.mem_singleton] at hg₁ hg₂
      subst hg₁; subst hg₂
      have hv := congrArg Fin.val h
      have h1 := k₁.isLt; have h2 := k₂.isLt
      have hk : k₁.val ≠ k₂.val := fun he => hne (Fin.ext he)
      fin_cases i <;> fin_cases j <;> simp [prefixCopySrc, prefixCopyDst] at hv <;> omega
  LayeredCircuit.parallelList Cs hdisj

/-- **Log-depth binary parallel prefix-carry circuit** (`prefixCarryCircuit d`):
on `prefixCarryWires d = 2 * 2^d + 2^d + prefixCarryScratch d` wires
`(leaves (g_j, p_j), target carries c_j, clean ancillas)`, XORs `carrySeq gp j` into `c_j` for all
`0 ≤ j < 2^d` while preserving `(g_j, p_j)` and restoring all `prefixCarryScratch d` ancillas to
`false`, in depth `≤ 34 * d + 1`, gate count `≤ 35 * 2^d`, and `ArityBounded 2`. -/
noncomputable def prefixCarryCircuit (d : ℕ) : LayeredCircuit (prefixCarryWires d) :=
  LayeredCircuit.concat
    [ (upSweepCircuit d).mapWires (prefixUpEmb d)
    , (downSweepCircuit d).mapWires (prefixDownEmb d)
    , prefixCopyLayer d
    , ((downSweepCircuit d).mapWires (prefixDownEmb d)).inv
    , ((upSweepCircuit d).mapWires (prefixUpEmb d)).inv ]

/-- Depth bound: `(prefixCarryCircuit d).depth ≤ 34 * d + 1`. -/
theorem depth_prefixCarryCircuit_le (d : ℕ) : (prefixCarryCircuit d).depth ≤ 34 * d + 1 := by
  unfold prefixCarryCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LayeredCircuit.depth_inv, LayeredCircuit.depth_mapWires]
  have hup := depth_upSweepCircuit_le d
  have hdn := depth_downSweepCircuit_le d
  have hcopy : (prefixCopyLayer d).depth ≤ 1 := by
    unfold prefixCopyLayer
    refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
    simp only [List.mem_map] at hC
    obtain ⟨k, _, rfl⟩ := hC
    simp
  omega

/-- Gate count bound: `(prefixCarryCircuit d).gateCount ≤ 35 * 2 ^ d`. -/
theorem gateCount_prefixCarryCircuit_le (d : ℕ) :
    (prefixCarryCircuit d).gateCount ≤ 35 * 2 ^ d := by
  unfold prefixCarryCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_inv, LayeredCircuit.gateCount_mapWires,
    gateCount_upSweepCircuit, gateCount_downSweepCircuit]
  have hcopy : (prefixCopyLayer d).gateCount = 2 ^ d := by
    unfold prefixCopyLayer
    rw [LayeredCircuit.gateCount_parallelList, List.map_map]
    have hconst : ((List.finRange (2 ^ d)).map
        (LayeredCircuit.gateCount ∘ fun k =>
          singlePlacedGate (wirePair (prefixCopySrc d k) (prefixCopyDst d k)
            (prefixCopySrc_ne_dst d k)) Gate.cnot)).sum =
        ((List.finRange (2 ^ d)).map fun _ => 1).sum := by
      congr 1
    rw [hconst, sum_map_const_finRange, mul_one]
  rw [hcopy]
  omega

/-- `prefixCarryCircuit d` uses only 1- and 2-qubit gates (`ArityBounded 2`). -/
theorem arityBounded_prefixCarryCircuit (d : ℕ) : (prefixCarryCircuit d).ArityBounded 2 := by
  unfold prefixCarryCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_upSweepCircuit d)
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_downSweepCircuit d)
  · unfold prefixCopyLayer
    refine LayeredCircuit.arityBounded_parallelList _ _ fun C hC => ?_
    simp only [List.mem_map] at hC
    obtain ⟨k, _, rfl⟩ := hC
    exact arityBounded_singlePlacedGate _ _ le_rfl
  · exact LayeredCircuit.arityBounded_inv
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_downSweepCircuit d))
  · exact LayeredCircuit.arityBounded_inv
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_upSweepCircuit d))

/-- **Exact computational-basis action of `prefixCarryCircuit d`**:
for any leaf `(g, p)` pairs satisfying mutual exclusion `!(g_j && p_j)` and any initial carry
register `couts : Fin (2^d) → Bool`, starting with clean `false` scratch ancillas produces
`(gp, couts ⊕ carrySeq gp, false)`. -/
theorem eval_prefixCarryCircuit_ket (d : ℕ) (gp : ℕ → Bool × Bool)
    (hmut : ∀ j < 2 ^ d, !((gp j).1 && (gp j).2)) (couts : Fin (2 ^ d) → Bool) :
    let mkState (c : Fin (2 ^ d) → Bool) : Fin (prefixCarryWires d) → Bool := fun i =>
      if i.val < 2 * 2 ^ d then
        if i.val % 2 = 0 then (gp (i.val / 2)).1 else (gp (i.val / 2)).2
      else if h : i.val < 3 * 2 ^ d then c ⟨i.val - 2 * 2 ^ d, by omega⟩
      else false
    (prefixCarryCircuit d).eval (ket (mkState couts)) =
      ket (mkState (fun j => couts j ^^ carrySeq gp j)) := by
  dsimp only
  let mkState (c : Fin (2 ^ d) → Bool) : Fin (prefixCarryWires d) → Bool := fun i =>
    if i.val < 2 * 2 ^ d then
      if i.val % 2 = 0 then (gp (i.val / 2)).1 else (gp (i.val / 2)).2
    else if h : i.val < 3 * 2 ^ d then c ⟨i.val - 2 * 2 ^ d, by omega⟩
    else false
  let afterUp (c : Fin (2 ^ d) → Bool) : Fin (prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < 2 * 2 ^ d then upTreeState d gp ⟨i.val, by have := pow_le_upNodes d; omega⟩
    else if h2 : i.val < 3 * 2 ^ d then c ⟨i.val - 2 * 2 ^ d, by omega⟩
    else if h3 : i.val < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) then
      upTreeState d gp ⟨2 * 2 ^ d + (i.val - 3 * 2 ^ d), by have := pow_le_upNodes d; omega⟩
    else false
  let afterDown (c : Fin (2 ^ d) → Bool) : Fin (prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < 2 * 2 ^ d then upTreeState d gp ⟨i.val, by have := pow_le_upNodes d; omega⟩
    else if h2 : i.val < 3 * 2 ^ d then c ⟨i.val - 2 * 2 ^ d, by omega⟩
    else if h3 : i.val < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) then
      upTreeState d gp ⟨2 * 2 ^ d + (i.val - 3 * 2 ^ d), by have := pow_le_upNodes d; omega⟩
    else carrySeq gp (i.val - (3 * 2 ^ d + 2 * (upNodes d - 2 ^ d)))
  have hup : ∀ c : Fin (2 ^ d) → Bool,
      ((upSweepCircuit d).mapWires (prefixUpEmb d)).eval (ket (mkState c)) =
        ket (afterUp c) := fun c => by
    have hcomp : mkState c ∘ prefixUpEmb d = upInitState d gp := by
      funext j
      simp only [Function.comp_apply, mkState, upInitState, prefixUpEmb_val, prefixUpIdx]
      by_cases hj : j.val < 2 * 2 ^ d
      · simp [hj]
      · simp [hj, show ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 2 * 2 ^ d by omega,
          show ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 3 * 2 ^ d by omega]
    refine eval_mapWires_ket_single (upSweepCircuit d) (prefixUpEmb d)
      (by rw [hcomp]; exact eval_upSweepCircuit_ket d gp hmut) ?_ ?_
    · intro j hj
      have hnot1 : ¬j.val < 2 * 2 ^ d := fun hlt =>
        hj ⟨⟨j.val, by have := pow_le_upNodes d; omega⟩,
          Fin.ext (by rw [prefixUpEmb_val]; simp [prefixUpIdx, hlt])⟩
      have hnot3 : ¬(3 * 2 ^ d ≤ j.val ∧ j.val < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d)) := by
        rintro ⟨ha, hb⟩
        have := pow_le_upNodes d
        refine hj ⟨⟨2 * 2 ^ d + (j.val - 3 * 2 ^ d), by omega⟩, Fin.ext ?_⟩
        rw [prefixUpEmb_val]; unfold prefixUpIdx; dsimp only
        rw [ite_eq_right (by omega)]; omega
      simp only [afterUp, mkState, hnot1, ↓reduceDIte, ↓reduceIte]
      by_cases h2 : j.val < 3 * 2 ^ d
      · simp [h2]
      · have h3 : ¬j.val < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) := fun h => hnot3 ⟨by omega, h⟩
        simp [h2, h3]
    · funext j
      simp only [Function.comp_apply, afterUp, prefixUpEmb_val, prefixUpIdx]
      by_cases hj : j.val < 2 * 2 ^ d
      · simp [hj]
      · have hpow := pow_le_upNodes d
        have hjlt := j.isLt
        have h1 : ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 2 * 2 ^ d := by omega
        have h2 : ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 3 * 2 ^ d := by omega
        have h3 : 3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) := by omega
        simp only [hj, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hdown : ∀ c : Fin (2 ^ d) → Bool,
      ((downSweepCircuit d).mapWires (prefixDownEmb d)).eval (ket (afterUp c)) =
        ket (afterDown c) := fun c => by
    have hcomp : afterUp c ∘ prefixDownEmb d = downInitState d gp := by
      funext j
      simp only [Function.comp_apply, afterUp, downInitState, prefixDownEmb_val, prefixDownIdx,
        prefixUpIdx]
      by_cases hj : j.val < 2 * upNodes d
      · simp only [hj, ↓reduceIte, ↓reduceDIte]
        by_cases hj1 : j.val < 2 * 2 ^ d
        · simp [hj1]
        · have hpow := pow_le_upNodes d
          have h1 : ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 2 * 2 ^ d := by omega
          have h2 : ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 3 * 2 ^ d := by omega
          have h3 : 3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) := by
            omega
          simp only [hj1, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [hj, ↓reduceIte, ↓reduceDIte]
        have hpow := pow_le_upNodes d
        have h1 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + (j.val - 2 * upNodes d) < 2 * 2 ^ d := by
          omega
        have h2 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + (j.val - 2 * upNodes d) < 3 * 2 ^ d := by
          omega
        have h3 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + (j.val - 2 * upNodes d) <
            3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) := by omega
        simp [h1, h2, h3]
    refine eval_mapWires_ket_single (downSweepCircuit d) (prefixDownEmb d)
      (by rw [hcomp]; exact eval_downSweepCircuit_ket d gp hmut) ?_ ?_
    · intro j hj
      have hnot1 : ¬j.val < 2 * 2 ^ d := fun hlt => by
        have := pow_le_upNodes d
        refine hj ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
        rw [prefixDownEmb_val]; unfold prefixDownIdx prefixUpIdx; dsimp only
        rw [ite_eq_left (by omega), ite_eq_left hlt]
      have h2 : j.val < 3 * 2 ^ d := by
        by_contra hge
        have hpow := pow_le_upNodes d
        have hjlt := j.isLt
        unfold prefixCarryWires prefixCarryScratch at hjlt
        by_cases h3 : j.val < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d)
        · refine hj ⟨⟨2 * 2 ^ d + (j.val - 3 * 2 ^ d), by omega⟩, Fin.ext ?_⟩
          rw [prefixDownEmb_val]; unfold prefixDownIdx prefixUpIdx; dsimp only
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
        · refine hj ⟨⟨2 * upNodes d + (j.val - (3 * 2 ^ d + 2 * (upNodes d - 2 ^ d))), by omega⟩,
            Fin.ext ?_⟩
          rw [prefixDownEmb_val]; unfold prefixDownIdx; dsimp only
          rw [ite_eq_right (by omega)]; omega
      simp [afterDown, afterUp, hnot1, h2]
    · funext j
      simp only [Function.comp_apply, afterDown, downFinalState, prefixDownEmb_val, prefixDownIdx,
        prefixUpIdx]
      by_cases hj : j.val < 2 * upNodes d
      · simp only [hj, ↓reduceIte, ↓reduceDIte]
        by_cases hj1 : j.val < 2 * 2 ^ d
        · simp [hj1]
        · have hpow := pow_le_upNodes d
          have h1 : ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 2 * 2 ^ d := by omega
          have h2 : ¬3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 3 * 2 ^ d := by omega
          have h3 : 3 * 2 ^ d + (j.val - 2 * 2 ^ d) < 3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) := by
            omega
          simp only [hj1, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [hj, ↓reduceIte, ↓reduceDIte]
        have hpow := pow_le_upNodes d
        have h1 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + (j.val - 2 * upNodes d) < 2 * 2 ^ d := by
          omega
        have h2 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + (j.val - 2 * upNodes d) < 3 * 2 ^ d := by
          omega
        have h3 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + (j.val - 2 * upNodes d) <
            3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1; omega
  have hcopy : (prefixCopyLayer d).eval (ket (afterDown couts)) =
      ket (afterDown (fun j => couts j ^^ carrySeq gp j)) := by
    unfold prefixCopyLayer
    let mod (k : Fin (2 ^ d)) (i : Fin (prefixCarryWires d)) : Prop := i = prefixCopyDst d k
    have hmod_disj : ∀ k₁ k₂ : Fin (2 ^ d), k₁ ≠ k₂ → ∀ i, mod k₁ i → ¬mod k₂ i := by
      rintro k₁ k₂ hne i rfl h
      have hv := congrArg Fin.val h; simp [prefixCopyDst] at hv
      exact hne (Fin.ext (by omega))
    let target (i : Fin (prefixCarryWires d)) : Bool :=
      afterDown couts i ^^ carrySeq gp (i.val - 2 * 2 ^ d)
    rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj (afterDown couts) target]
    · congr 1; funext i
      by_cases h1 : i.val < 2 * 2 ^ d
      · have hno : ¬∃ k : Fin (2 ^ d), mod k i := by
          rintro ⟨k, rfl⟩; simp [prefixCopyDst] at h1
        simp [hno, afterDown, h1]
      · by_cases h2 : i.val < 3 * 2 ^ d
        · have hex : ∃ k : Fin (2 ^ d), mod k i :=
            ⟨⟨i.val - 2 * 2 ^ d, by omega⟩, Fin.ext (by simp [prefixCopyDst]; omega)⟩
          simp [hex, afterDown, target, h1, h2]
        · have hno : ¬∃ k : Fin (2 ^ d), mod k i := by
            rintro ⟨k, rfl⟩; simp [prefixCopyDst] at h2; have := k.isLt; omega
          simp [hno, afterDown, h1, h2]
    · intro k st hbase hown
      have hsrc_not : ∀ k', ¬mod k' (prefixCopySrc d k) := fun k' h => by
        have hv := congrArg Fin.val h; simp [prefixCopySrc, prefixCopyDst] at hv
        have := k'.isLt; omega
      have hsrc : st (prefixCopySrc d k) = carrySeq gp k.val := by
        rw [hbase _ hsrc_not]
        simp only [afterDown, prefixCopySrc]
        have h1 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + k.val < 2 * 2 ^ d := by omega
        have h2 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + k.val < 3 * 2 ^ d := by omega
        have h3 : ¬3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) + k.val <
            3 * 2 ^ d + 2 * (upNodes d - 2 ^ d) := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1; omega
      have hdst : st (prefixCopyDst d k) = afterDown couts (prefixCopyDst d k) := hown _ rfl
      rw [eval_singlePlacedGate, eval_place_cnot_ket, hsrc]
      congr 1; funext i
      by_cases hi : i = prefixCopyDst d k
      · subst hi
        rw [Function.update_self, ite_eq_left (show mod k (prefixCopyDst d k) from rfl), hdst]
        dsimp only [target, prefixCopyDst]
        have hsub : 2 * 2 ^ d + k.val - 2 * 2 ^ d = k.val := by omega
        rw [hsub]
      · simp [Function.update, mod, hi]
  unfold prefixCarryCircuit
  simp only [eval_concat_cons, eval_concat_nil]
  rw [hup couts, hdown couts, hcopy,
    eval_inv_ket_of_eval_ket _ (hdown (fun j => couts j ^^ carrySeq gp j)),
    eval_inv_ket_of_eval_ket _ (hup (fun j => couts j ^^ carrySeq gp j))]

end PrefixCarryTree

end Papers.arxiv_2505_00701
