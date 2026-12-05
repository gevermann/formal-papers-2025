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

public import Papers.arxiv_2505_00701.ClassicalQuantumAdder

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Log-Depth Sublinear-Ancilla Quantum-Quantum Adder

This module constructs the explicit `ArityBounded 2` log-depth, sublinear-ancilla
quantum-quantum modular adder `quantumQuantumAdderCircuit n L` on
`2 * n + blockedAdderAncillas n L` qubits (`|a, b, 0⟩ ↦ |a, (b + a) mod 2^n, 0⟩`, little-endian),
instantiating the Takahashi–Kunihiro blocked carry-lookahead quantum-quantum adder cited in
Theorem 5 (`thm:purified-approx-qft`) of `arXiv:2505.00701`.

## Main definitions

* `Papers.arxiv_2505_00701.quantumQuantumAdderCircuit`: explicit `ArityBounded 2` circuit on
  `2 * n + blockedAdderAncillas n L` qubits implementing `|a, b, 0⟩ ↦ |a, (b + a) mod 2^n, 0⟩`.

## Main results

* `Papers.arxiv_2505_00701.eval_quantumQuantumAdderCircuit_ket`: exact modular addition on
  computational basis states, leaving all `blockedAdderAncillas n L` ancillas cleanly in `|0⟩`.
* `Papers.arxiv_2505_00701.depth_quantumQuantumAdderCircuit_le`,
  `Papers.arxiv_2505_00701.gateCount_quantumQuantumAdderCircuit_le`,
  `Papers.arxiv_2505_00701.arityBounded_quantumQuantumAdderCircuit`: `O(L + log(n / L))` depth,
  `O(n L)` gate count, `O(n / L)` ancillas, and `ArityBounded 2`.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum

section QuantumQuantumAdder

/-- Embedding of block `j`'s `(a_j, b_j, g_j, p_j)` (`2 * s_j + 2` wires) into
`2 * n + prefixCarryWires d` (with `a` in `[0, n)`, `b` in `[n, 2*n)`, ancillas in
`[2*n, 2*n + prefixCarryWires d)`). -/
private def qqGPEmb (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L)) :
    Fin (2 * blockSize n L j.val + 2) ↪ Fin (2 * n + prefixCarryWires d) where
  toFun i :=
    let s := blockSize n L j.val
    let o := blockOffset n L j.val
    ⟨if i.val < s then o + i.val
     else if i.val < 2 * s then n + o + (i.val - s)
     else if i.val = 2 * s then 2 * n + 2 * j.val
     else 2 * n + 2 * j.val + 1, by
      have h1 := blockOffset_add_blockSize_le n L j.val
      have hj := j.isLt
      rw [prefixCarryWires_eq_add]
      split_ifs <;> omega⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have h1 := blockOffset_add_blockSize_le n L j.val
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem qqGPEmb_val (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L))
    (i : Fin (2 * blockSize n L j.val + 2)) :
    (qqGPEmb n L d hd j i : ℕ) =
      let s := blockSize n L j.val
      let o := blockOffset n L j.val
      if i.val < s then o + i.val
      else if i.val < 2 * s then n + o + (i.val - s)
      else if i.val = 2 * s then 2 * n + 2 * j.val
      else 2 * n + 2 * j.val + 1 := rfl

private theorem qqGPEmb_val_g (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L)) :
    (qqGPEmb n L d hd j ⟨2 * blockSize n L j.val, by omega⟩ : ℕ) = 2 * n + 2 * j.val := by
  rw [qqGPEmb_val]; dsimp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem qqGPEmb_val_p (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L)) :
    (qqGPEmb n L d hd j ⟨2 * blockSize n L j.val + 1, by omega⟩ : ℕ) = 2 * n + 2 * j.val + 1 := by
  rw [qqGPEmb_val]; dsimp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem qqGPEmb_disjoint (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d)
    {j₁ j₂ : Fin (numBlocks n L)} (hne : j₁ ≠ j₂)
    (i₁ : Fin (2 * blockSize n L j₁.val + 2)) (i₂ : Fin (2 * blockSize n L j₂.val + 2)) :
    qqGPEmb n L d hd j₁ i₁ ≠ qqGPEmb n L d hd j₂ i₂ := by
  intro h
  have hv := congrArg Fin.val h
  rw [qqGPEmb_val, qqGPEmb_val] at hv
  dsimp only at hv
  have h1 := blockOffset_add_blockSize_le n L j₁.val
  have h2 := blockOffset_add_blockSize_le n L j₂.val
  have hjne : j₁.val ≠ j₂.val := fun he => hne (Fin.ext he)
  split_ifs at hv with ha hb hc hd' he hf
  · exact block_interval_disjoint hne (i₁ := ⟨i₁.val, ha⟩) (i₂ := ⟨i₂.val, hb⟩) hv
  · omega
  · omega
  · omega
  · omega
  · exact block_interval_disjoint hne
      (i₁ := ⟨i₁.val - blockSize n L j₁.val, by omega⟩)
      (i₂ := ⟨i₂.val - blockSize n L j₂.val, by omega⟩) (by dsimp; omega)
  all_goals omega

private noncomputable def qqGPStage (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) :
    LayeredCircuit (2 * n + prefixCarryWires d) :=
  let Cs : List (LayeredCircuit (2 * n + prefixCarryWires d)) :=
    (List.finRange (numBlocks n L)).map fun j =>
      (blockQuantGPCircuit (blockSize n L j.val)).mapWires (qqGPEmb n L d hd j)
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun {_ _} hne =>
      LayeredCircuit.wiresDisjoint_mapWires (qqGPEmb_disjoint n L d hd hne) _ _
  LayeredCircuit.parallelList Cs hdisj

/-- Embedding of `(a_j, carry_j, b_j)` (`(s_j + 1) + s_j` wires) into
`2 * n + prefixCarryWires d`. -/
private def qqAddEmb (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L)) :
    Fin ((blockSize n L j.val + 1) + blockSize n L j.val) ↪ Fin (2 * n + prefixCarryWires d) where
  toFun i :=
    let s := blockSize n L j.val
    let o := blockOffset n L j.val
    ⟨if i.val < s then o + i.val
     else if i.val = s then 2 * n + 2 * 2 ^ d + j.val
     else n + o + (i.val - (s + 1)), by
      have h1 := blockOffset_add_blockSize_le n L j.val
      have hj := j.isLt; have hi := i.isLt
      rw [prefixCarryWires_eq_add]
      split_ifs <;> omega⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have h1 := blockOffset_add_blockSize_le n L j.val
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem qqAddEmb_val (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) (j : Fin (numBlocks n L))
    (i : Fin ((blockSize n L j.val + 1) + blockSize n L j.val)) :
    (qqAddEmb n L d hd j i : ℕ) =
      let s := blockSize n L j.val
      let o := blockOffset n L j.val
      if i.val < s then o + i.val
      else if i.val = s then 2 * n + 2 * 2 ^ d + j.val
      else n + o + (i.val - (s + 1)) := rfl

private theorem qqAddEmb_disjoint (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d)
    {j₁ j₂ : Fin (numBlocks n L)} (hne : j₁ ≠ j₂)
    (i₁ : Fin ((blockSize n L j₁.val + 1) + blockSize n L j₁.val))
    (i₂ : Fin ((blockSize n L j₂.val + 1) + blockSize n L j₂.val)) :
    qqAddEmb n L d hd j₁ i₁ ≠ qqAddEmb n L d hd j₂ i₂ := by
  intro h
  have hv := congrArg Fin.val h
  rw [qqAddEmb_val, qqAddEmb_val] at hv
  dsimp only at hv
  have h1 := blockOffset_add_blockSize_le n L j₁.val
  have h2 := blockOffset_add_blockSize_le n L j₂.val
  have hjne : j₁.val ≠ j₂.val := fun he => hne (Fin.ext he)
  have hi1 := i₁.isLt; have hi2 := i₂.isLt
  split_ifs at hv with ha hb hc hd'
  · exact block_interval_disjoint hne (i₁ := ⟨i₁.val, ha⟩) (i₂ := ⟨i₂.val, hb⟩) hv
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact block_interval_disjoint hne
      (i₁ := ⟨i₁.val - (blockSize n L j₁.val + 1), by omega⟩)
      (i₂ := ⟨i₂.val - (blockSize n L j₂.val + 1), by omega⟩) (by dsimp; omega)

private noncomputable def qqAddStage (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) :
    LayeredCircuit (2 * n + prefixCarryWires d) :=
  let Cs : List (LayeredCircuit (2 * n + prefixCarryWires d)) :=
    (List.finRange (numBlocks n L)).map fun j =>
      (draperQuantAddCarryCircuit (blockSize n L j.val)).mapWires (qqAddEmb n L d hd j)
  have hdisj : Cs.Pairwise LayeredCircuit.WiresDisjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun {_ _} hne =>
      LayeredCircuit.wiresDisjoint_mapWires (qqAddEmb_disjoint n L d hd hne) _ _
  LayeredCircuit.parallelList Cs hdisj

private noncomputable def qqCarryStage (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) :
    LayeredCircuit (2 * n + prefixCarryWires d) :=
  LayeredCircuit.concat
    [ qqGPStage n L d hd
    , (prefixCarryCircuit d).mapWires (rightBlockEmb (2 * n) (prefixCarryWires d))
    , (qqGPStage n L d hd).inv ]

private noncomputable def qqBlockedCore (n L d : ℕ) (hd : numBlocks n L ≤ 2 ^ d) :
    LayeredCircuit (2 * n + prefixCarryWires d) :=
  LayeredCircuit.concat
    [ qqCarryStage n L d hd
    , qqAddStage n L d hd
    , notSliceLayer n n (by omega)
    , qqCarryStage n L d hd
    , notSliceLayer n n (by omega) ]

/-- **Log-depth sublinear-ancilla quantum-quantum adder** on `2 * n + blockedAdderAncillas n L`
qubits (wire layout: `a` in `[0, n)`, `b` in `[n, 2*n)`, clean ancillas in
`[2*n, 2*n + blockedAdderAncillas n L)`): maps `|a, b, 0⟩ ↦ |a, (b + a) mod 2^n, 0⟩`
(little-endian) with `ArityBounded 2`, depth `O(L + log(n / L))`, `O(n L)` gates, and
`≤ 12 * ⌈n / L⌉` ancillas (`0` when `n ≤ L`). -/
noncomputable def quantumQuantumAdderCircuit (n L : ℕ) :
    LayeredCircuit (2 * n + blockedAdderAncillas n L) :=
  if h : n ≤ L ∨ L = 0 then
    castCircuit (by simp [blockedAdderAncillas_eq_ite, h]; omega) (draperQuantConstAddCircuit n n 0)
  else
    let d := Nat.clog 2 (numBlocks n L)
    have hd : numBlocks n L ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (numBlocks n L)
    castCircuit (by simp [blockedAdderAncillas_eq_ite, h, d]) (qqBlockedCore n L d hd)

private theorem eval_qqGPStage_ket {n L d : ℕ} (hd : numBlocks n L ≤ 2 ^ d)
    (a b : Fin n → Bool) (couts : Fin (2 ^ d) → Bool) :
    let init : Fin (2 * n + prefixCarryWires d) → Bool := fun i =>
      if h1 : i.val < n then a ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
      else if h3 : 2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d then
        couts ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩
      else false
    let out : Fin (2 * n + prefixCarryWires d) → Bool := fun i =>
      if h1 : i.val < n then a ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
      else if i.val < 2 * n + 2 * 2 ^ d then
        let rel := i.val - 2 * n
        if rel % 2 = 0 then (blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b) (rel / 2)).1
        else (blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b) (rel / 2)).2
      else if h3 : 2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d then
        couts ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩
      else false
    (qqGPStage n L d hd).eval (ket init) = ket out := by
  dsimp only
  let init : Fin (2 * n + prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < n then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
    else if h3 : 2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d then
      couts ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩
    else false
  let mod (j : Fin (numBlocks n L)) (i : Fin (2 * n + prefixCarryWires d)) : Prop :=
    i = qqGPEmb n L d hd j ⟨2 * blockSize n L j.val, by omega⟩ ∨
      i = qqGPEmb n L d hd j ⟨2 * blockSize n L j.val + 1, by omega⟩
  have hmod_disj : ∀ j₁ j₂ : Fin (numBlocks n L), j₁ ≠ j₂ → ∀ i, mod j₁ i → ¬mod j₂ i := by
    rintro j₁ j₂ hne i (rfl | rfl) (h | h)
    · exact qqGPEmb_disjoint n L d hd hne _ _ h
    · exact qqGPEmb_disjoint n L d hd hne _ _ h
    · exact qqGPEmb_disjoint n L d hd hne _ _ h
    · exact qqGPEmb_disjoint n L d hd hne _ _ h
  let target (i : Fin (2 * n + prefixCarryWires d)) : Bool :=
    let rel := i.val - 2 * n
    if rel % 2 = 0 then (blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b) (rel / 2)).1
    else (blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b) (rel / 2)).2
  unfold qqGPStage
  rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj init target]
  · congr 1; funext i
    by_cases h1 : i.val < 2 * n
    · have hno : ¬∃ j, mod j i := by
        rintro ⟨j, rfl | rfl⟩
        · rw [qqGPEmb_val_g] at h1; omega
        · rw [qqGPEmb_val_p] at h1; omega
      by_cases h1a : i.val < n
      · simp [hno, init, h1a]
      · simp [hno, init, h1a, h1]
    · by_cases hgp : i.val < 2 * n + 2 * numBlocks n L
      · have hex : ∃ j : Fin (numBlocks n L), mod j i := by
          refine ⟨⟨(i.val - 2 * n) / 2, by omega⟩, ?_⟩
          by_cases hev : (i.val - 2 * n) % 2 = 0
          · left; exact Fin.ext (by rw [qqGPEmb_val_g]; dsimp; omega)
          · right; exact Fin.ext (by rw [qqGPEmb_val_p]; dsimp; omega)
        simp [hex, target, show ¬i.val < n by omega, h1, show i.val < 2 * n + 2 * 2 ^ d by omega]
      · have hno : ¬∃ j, mod j i := by
          rintro ⟨j, rfl | rfl⟩
          · have := j.isLt; rw [qqGPEmb_val_g] at hgp; omega
          · have := j.isLt; rw [qqGPEmb_val_p] at hgp; omega
        rw [ite_eq_right hno]
        by_cases hgp2 : i.val < 2 * n + 2 * 2 ^ d
        · simp only [init, show ¬i.val < n by omega, h1, ↓reduceDIte, hgp2, ↓reduceIte,
            show ¬(2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d) by omega]
          have hgeB : numBlocks n L ≤ (i.val - 2 * n) / 2 := by omega
          rw [blockGPFunc_of_ge hgeB]
          split_ifs <;> rfl
        · simp [init, show ¬i.val < n by omega, h1, hgp2]
  · intro j st hbase hown
    have hos : blockOffset n L j.val + blockSize n L j.val ≤ n :=
      blockOffset_add_blockSize_le n L j.val
    let aj : Fin (blockSize n L j.val) → Bool :=
      fun k => a ⟨blockOffset n L j.val + k.val, by omega⟩
    let bj : Fin (blockSize n L j.val) → Bool :=
      fun k => b ⟨blockOffset n L j.val + k.val, by omega⟩
    have haj_nat : bitsToNatLittle aj =
        (bitsToNatLittle a / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val :=
      bitsToNatLittle_slice hos a
    have hbj_nat : bitsToNatLittle bj =
        (bitsToNatLittle b / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val :=
      bitsToNatLittle_slice hos b
    have hcomp : st ∘ qqGPEmb n L d hd j = fun k : Fin (2 * blockSize n L j.val + 2) =>
        if h1 : k.val < blockSize n L j.val then aj ⟨k.val, h1⟩
        else if h2 : k.val < 2 * blockSize n L j.val then bj ⟨k.val - blockSize n L j.val, by omega⟩
        else false := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk1 : k.val < blockSize n L j.val
      · have hv : (qqGPEmb n L d hd j k : ℕ) = blockOffset n L j.val + k.val := by
          rw [qqGPEmb_val]; dsimp; rw [ite_eq_left hk1]
        have hnot : ∀ j', ¬mod j' (qqGPEmb n L d hd j k) := fun j' h' => by
          rcases h' with h' | h'
          · have hvv := congrArg Fin.val h'; rw [hv, qqGPEmb_val_g] at hvv; omega
          · have hvv := congrArg Fin.val h'; rw [hv, qqGPEmb_val_p] at hvv; omega
        rw [hbase _ hnot, dite_eq_left hk1]
        dsimp only [init]
        rw [dite_eq_left (by omega : (qqGPEmb n L d hd j k : ℕ) < n)]
        congr 1; exact Fin.ext hv
      · by_cases hk2 : k.val < 2 * blockSize n L j.val
        · have hv : (qqGPEmb n L d hd j k : ℕ) =
              n + blockOffset n L j.val + (k.val - blockSize n L j.val) := by
            rw [qqGPEmb_val]; dsimp; rw [ite_eq_right hk1, ite_eq_left hk2]
          have hnot : ∀ j', ¬mod j' (qqGPEmb n L d hd j k) := fun j' h' => by
            rcases h' with h' | h'
            · have hvv := congrArg Fin.val h'; rw [hv, qqGPEmb_val_g] at hvv; omega
            · have hvv := congrArg Fin.val h'; rw [hv, qqGPEmb_val_p] at hvv; omega
          rw [hbase _ hnot, dite_eq_right hk1, dite_eq_left hk2]
          dsimp only [init]
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right hk1, dite_eq_right hk2]
          by_cases hks : k.val = 2 * blockSize n L j.val
          · have hk' : k = ⟨2 * blockSize n L j.val, by omega⟩ := Fin.ext hks
            rw [hk', hown _ (Or.inl rfl)]
            have hv := qqGPEmb_val_g n L d hd j
            dsimp only [init]
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by have := j.isLt; omega)]
          · have hk' : k = ⟨2 * blockSize n L j.val + 1, by omega⟩ :=
              Fin.ext (by have := k.isLt; dsimp; omega)
            rw [hk', hown _ (Or.inr rfl)]
            have hv := qqGPEmb_val_p n L d hd j
            dsimp only [init]
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by have := j.isLt; omega)]
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]; exact eval_blockQuantGPCircuit_ket (blockSize n L j.val) aj bj) ?_ ?_
    · intro i hi
      have hnot : ¬mod j i := by
        rintro (rfl | rfl)
        · exact hi ⟨⟨2 * blockSize n L j.val, by omega⟩, rfl⟩
        · exact hi ⟨⟨2 * blockSize n L j.val + 1, by omega⟩, rfl⟩
      simp [hnot]
    · funext k
      simp only [Function.comp_apply]
      by_cases hk2 : k.val < 2 * blockSize n L j.val
      · have hnot : ¬mod j (qqGPEmb n L d hd j k) := by
          rintro (h' | h')
          · have := congrArg Fin.val ((qqGPEmb n L d hd j).injective h'); dsimp at this; omega
          · have := congrArg Fin.val ((qqGPEmb n L d hd j).injective h'); dsimp at this; omega
        rw [ite_eq_right hnot]
        have hcompk := congrFun hcomp k
        simp only [Function.comp_apply] at hcompk
        by_cases hk1 : k.val < blockSize n L j.val
        · simp only [hk1, ↓reduceDIte] at hcompk ⊢; exact hcompk
        · simp only [hk1, hk2, ↓reduceDIte] at hcompk ⊢; exact hcompk
      · by_cases hks : k.val = 2 * blockSize n L j.val
        · have hk' : k = ⟨2 * blockSize n L j.val, by omega⟩ := Fin.ext hks
          rw [hk', ite_eq_left (Or.inl rfl)]
          have hv := qqGPEmb_val_g n L d hd j
          simp only [target, hv, show (2 * n + 2 * j.val - 2 * n) % 2 = 0 by omega, ↓reduceIte,
            show (2 * n + 2 * j.val - 2 * n) / 2 = j.val by omega, blockGPFunc_of_lt j.isLt,
            haj_nat, hbj_nat, show ¬2 * blockSize n L j.val < blockSize n L j.val by omega,
            show ¬2 * blockSize n L j.val < 2 * blockSize n L j.val by omega, ↓reduceDIte]
        · have hk' : k = ⟨2 * blockSize n L j.val + 1, by omega⟩ :=
            Fin.ext (by have := k.isLt; dsimp; omega)
          rw [hk', ite_eq_left (Or.inr rfl)]
          have hv := qqGPEmb_val_p n L d hd j
          simp only [target, hv, show ¬(2 * n + 2 * j.val + 1 - 2 * n) % 2 = 0 by omega,
            ↓reduceIte, show (2 * n + 2 * j.val + 1 - 2 * n) / 2 = j.val by omega,
            blockGPFunc_of_lt j.isLt, haj_nat, hbj_nat,
            show ¬2 * blockSize n L j.val + 1 < blockSize n L j.val by omega,
            show ¬2 * blockSize n L j.val + 1 < 2 * blockSize n L j.val by omega,
            show ¬2 * blockSize n L j.val + 1 = 2 * blockSize n L j.val by omega, ↓reduceDIte]

private theorem eval_qqCarryStage_ket {n L d : ℕ} (hd : numBlocks n L ≤ 2 ^ d)
    (a b : Fin n → Bool) (couts : Fin (2 ^ d) → Bool) :
    let mkState (c : Fin (2 ^ d) → Bool) : Fin (2 * n + prefixCarryWires d) → Bool := fun i =>
      if h1 : i.val < n then a ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
      else if h3 : 2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d then
        c ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩
      else false
    (qqCarryStage n L d hd).eval (ket (mkState couts)) =
      ket (mkState fun j =>
        couts j ^^ carrySeq (blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b)) j.val) := by
  dsimp only
  set gp := blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b)
  let mkState (c : Fin (2 ^ d) → Bool) : Fin (2 * n + prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < n then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
    else if h3 : 2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d then
      c ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩
    else false
  let withGP (c : Fin (2 ^ d) → Bool) : Fin (2 * n + prefixCarryWires d) → Bool := fun i =>
    if h1 : i.val < n then a ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
    else if i.val < 2 * n + 2 * 2 ^ d then
      let rel := i.val - 2 * n
      if rel % 2 = 0 then (gp (rel / 2)).1 else (gp (rel / 2)).2
    else if h3 : 2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d then
      c ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩
    else false
  let couts' : Fin (2 ^ d) → Bool := fun j => couts j ^^ carrySeq gp j.val
  have h1 : (qqGPStage n L d hd).eval (ket (mkState couts)) = ket (withGP couts) :=
    eval_qqGPStage_ket hd a b couts
  have h2 : ((prefixCarryCircuit d).mapWires (rightBlockEmb (2 * n) (prefixCarryWires d))).eval
      (ket (withGP couts)) = ket (withGP couts') := by
    have hcomp : withGP couts ∘ rightBlockEmb (2 * n) (prefixCarryWires d) = fun i =>
        if i.val < 2 * 2 ^ d then
          if i.val % 2 = 0 then (gp (i.val / 2)).1 else (gp (i.val / 2)).2
        else if h : i.val < 3 * 2 ^ d then couts ⟨i.val - 2 * 2 ^ d, by omega⟩
        else false := by
      funext i
      simp only [Function.comp_apply, withGP, rightBlockEmb_apply, Fin.val_natAdd,
        show ¬2 * n + i.val < n by omega, show ¬2 * n + i.val < 2 * n by omega, ↓reduceDIte]
      by_cases hi1 : i.val < 2 * 2 ^ d
      · rw [ite_eq_left (by omega), ite_eq_left hi1]
        have hsub : 2 * n + i.val - 2 * n = i.val := by omega
        rw [hsub]
      · rw [ite_eq_right (by omega), ite_eq_right hi1]
        by_cases hi2 : i.val < 3 * 2 ^ d
        · rw [dite_eq_left (by omega), dite_eq_left hi2]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right (by omega), dite_eq_right hi2]
    refine eval_mapWires_ket_single _ _ (by
      rw [hcomp]
      exact eval_prefixCarryCircuit_ket d gp (fun j _ => blockGPFunc_mutex _ _ _ _ j) couts) ?_ ?_
    · intro j hj
      have hjlt : j.val < 2 * n := by
        by_contra hge
        have := j.isLt
        exact hj ⟨⟨j.val - 2 * n, by omega⟩, Fin.ext (by simp; omega)⟩
      by_cases hj1 : j.val < n
      · simp [withGP, hj1]
      · simp [withGP, hj1, hjlt]
    · funext i
      simp only [Function.comp_apply, withGP, rightBlockEmb_apply, Fin.val_natAdd,
        show ¬2 * n + i.val < n by omega, show ¬2 * n + i.val < 2 * n by omega, ↓reduceDIte]
      by_cases hi1 : i.val < 2 * 2 ^ d
      · rw [ite_eq_left (by omega), ite_eq_left hi1]
        have hsub : 2 * n + i.val - 2 * n = i.val := by omega
        rw [hsub]
      · rw [ite_eq_right (by omega), ite_eq_right hi1]
        by_cases hi2 : i.val < 3 * 2 ^ d
        · rw [dite_eq_left (by omega), dite_eq_left hi2]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right (by omega), dite_eq_right hi2]
  have h3 : (qqGPStage n L d hd).inv.eval (ket (withGP couts')) = ket (mkState couts') :=
    eval_inv_ket_of_eval_ket _ (eval_qqGPStage_ket hd a b couts')
  unfold qqCarryStage
  simp only [eval_concat_cons, eval_concat_nil]
  rw [h1, h2, h3]

/-- Exact computational-basis action of `quantumQuantumAdderCircuit n L`:
maps `|a, b, 0⟩ ↦ |a, (b + a) mod 2^n, 0⟩` (little-endian), leaving all ancillas in `|0⟩`. -/
theorem eval_quantumQuantumAdderCircuit_ket (n L : ℕ) (a b : Fin n → Bool) :
    let mkIn (u v : Fin n → Bool) : Fin (2 * n + blockedAdderAncillas n L) → Bool := fun i =>
      if h1 : i.val < n then u ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then v ⟨i.val - n, by omega⟩
      else false
    (quantumQuantumAdderCircuit n L).eval (ket (mkIn a b)) =
      ket (mkIn a (natToBitsLittle n ((bitsToNatLittle b + bitsToNatLittle a) % 2 ^ n))) := by
  dsimp only
  unfold quantumQuantumAdderCircuit
  split_ifs with h
  · have hA : blockedAdderAncillas n L = 0 := by simp [blockedAdderAncillas_eq_ite, h]
    have hcast : ∀ (A : ℕ) (_hA : A = 0) (heq : n + n = 2 * n + A),
        (castCircuit heq (draperQuantConstAddCircuit n n 0)).eval
          (ket fun i : Fin (2 * n + A) =>
            if h1 : i.val < n then a ⟨i.val, h1⟩
            else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
            else false) =
        ket fun i : Fin (2 * n + A) =>
          if h1 : i.val < n then a ⟨i.val, h1⟩
          else if h2 : i.val < 2 * n then
            natToBitsLittle n ((bitsToNatLittle b + bitsToNatLittle a) % 2 ^ n)
              ⟨i.val - n, by omega⟩
          else false := by
      intro A hA' heq
      subst hA'
      have hfin : ∀ u v : Fin n → Bool,
          (fun i : Fin (n + n) =>
            if h1 : i.val < n then u ⟨i.val, h1⟩
            else if h2 : i.val < 2 * n then v ⟨i.val - n, by omega⟩
            else false) = Fin.append u v := fun u v => by
        funext i
        by_cases h1 : i.val < n
        · rw [dite_eq_left h1]
          have hci : i = Fin.castAdd n ⟨i.val, h1⟩ := Fin.ext rfl
          conv_rhs => rw [hci, Fin.append_left]
        · have h2 : i.val < 2 * n := by have := i.isLt; omega
          rw [dite_eq_right h1, dite_eq_left h2]
          have hci : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
          conv_rhs => rw [hci, Fin.append_right]
      have heval := eval_draperQuantConstAddCircuit_ket n n 0 a b
      rw [add_zero] at heval
      have hcast0 : ∀ (m : ℕ) (heq' : n + n = m),
          (castCircuit heq' (draperQuantConstAddCircuit n n 0)).eval
            (ket fun i : Fin m =>
              if h1 : i.val < n then a ⟨i.val, h1⟩
              else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
              else false) =
          ket fun i : Fin m =>
            if h1 : i.val < n then a ⟨i.val, h1⟩
            else if h2 : i.val < 2 * n then
              natToBitsLittle n ((bitsToNatLittle b + bitsToNatLittle a) % 2 ^ n)
                ⟨i.val - n, by omega⟩
            else false := by
        rintro _ rfl
        simpa only [castCircuit_rfl, hfin] using heval
      exact hcast0 (2 * n + 0) heq
    exact hcast (blockedAdderAncillas n L) hA _
  · push Not at h
    have hL : 1 ≤ L := by omega
    set d := Nat.clog 2 (numBlocks n L)
    have hd : numBlocks n L ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (numBlocks n L)
    have hA : blockedAdderAncillas n L = prefixCarryWires d := by
      simp [blockedAdderAncillas_eq_ite, show ¬(n ≤ L ∨ L = 0) by omega, d]
    have hcast : ∀ (A : ℕ) (_hA : A = prefixCarryWires d)
          (heq : 2 * n + prefixCarryWires d = 2 * n + A),
        (castCircuit heq (qqBlockedCore n L d hd)).eval
          (ket fun i : Fin (2 * n + A) =>
            if h1 : i.val < n then a ⟨i.val, h1⟩
            else if h2 : i.val < 2 * n then b ⟨i.val - n, by omega⟩
            else false) =
        ket fun i : Fin (2 * n + A) =>
          if h1 : i.val < n then a ⟨i.val, h1⟩
          else if h2 : i.val < 2 * n then
            natToBitsLittle n ((bitsToNatLittle b + bitsToNatLittle a) % 2 ^ n)
              ⟨i.val - n, by omega⟩
          else false := by
      intro A hA' heq
      subst hA'
      set b' : Fin n → Bool := natToBitsLittle n ((bitsToNatLittle b + bitsToNatLittle a) % 2 ^ n)
      set bbar : Fin n → Bool := fun i => !(b' i)
      have hb'_nat : bitsToNatLittle b' = (bitsToNatLittle a + bitsToNatLittle b) % 2 ^ n := by
        rw [bitsToNatLittle_natToBitsLittle n (Nat.mod_lt _ (by positivity)), add_comm]
      have hbbar_nat : bitsToNatLittle bbar =
          2 ^ n - 1 - (bitsToNatLittle a + bitsToNatLittle b) % 2 ^ n := by
        rw [bitsToNatLittle_not, hb'_nat]
      let mkState (v : Fin n → Bool) (c : Fin (2 ^ d) → Bool) :
          Fin (2 * n + prefixCarryWires d) → Bool := fun i =>
        if h1 : i.val < n then a ⟨i.val, h1⟩
        else if h2 : i.val < 2 * n then v ⟨i.val - n, by omega⟩
        else if h3 : 2 * n + 2 * 2 ^ d ≤ i.val ∧ i.val < 2 * n + 3 * 2 ^ d then
          c ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩
        else false
      have hmk0 : ∀ v : Fin n → Bool,
          (fun i : Fin (2 * n + prefixCarryWires d) =>
            if h1 : i.val < n then a ⟨i.val, h1⟩
            else if h2 : i.val < 2 * n then v ⟨i.val - n, by omega⟩
            else false) = mkState v (fun _ => false) := fun v => by
        funext i; simp only [mkState]; split_ifs <;> rfl
      let carries : Fin (2 ^ d) → Bool := fun j =>
        carrySeq (blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b)) j.val
      have hstep1 : (qqCarryStage n L d hd).eval (ket (mkState b (fun _ => false))) =
          ket (mkState b carries) := by
        simpa only [Bool.false_xor] using eval_qqCarryStage_ket hd a b (fun _ => false)
      have hstep2 : (qqAddStage n L d hd).eval (ket (mkState b carries)) =
          ket (mkState b' carries) := by
        unfold qqAddStage
        let mod (j : Fin (numBlocks n L)) (i : Fin (2 * n + prefixCarryWires d)) : Prop :=
          n + blockOffset n L j.val ≤ i.val ∧
            i.val < n + blockOffset n L j.val + blockSize n L j.val
        have hmod_disj : ∀ j₁ j₂ : Fin (numBlocks n L), j₁ ≠ j₂ → ∀ i, mod j₁ i → ¬mod j₂ i := by
          rintro j₁ j₂ hne i ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
          exact block_interval_disjoint hne
            (i₁ := ⟨i.val - (n + blockOffset n L j₁.val), by omega⟩)
            (i₂ := ⟨i.val - (n + blockOffset n L j₂.val), by omega⟩) (by dsimp; omega)
        let target (i : Fin (2 * n + prefixCarryWires d)) : Bool :=
          if h2 : n ≤ i.val ∧ i.val < 2 * n then b' ⟨i.val - n, by omega⟩ else false
        rw [eval_parallelList_disjoint_updates _ _ (mod := mod) hmod_disj (mkState b carries)
          target]
        · congr 1; funext i
          by_cases h1 : i.val < n
          · have hno : ¬∃ j, mod j i := by rintro ⟨j, h1a, _⟩; omega
            simp [hno, mkState, h1]
          · by_cases h2 : i.val < 2 * n
            · obtain ⟨j, hj1, hj2⟩ := exists_block_of_lt hL (show i.val - n < n by omega)
              have hex : ∃ j, mod j i := ⟨j, by omega, by omega⟩
              simp [hex, target, mkState, h1, h2, show n ≤ i.val by omega]
            · have hno : ¬∃ j, mod j i := by
                rintro ⟨j, _, h2b⟩
                have := blockOffset_add_blockSize_le n L j.val; omega
              simp [hno, mkState, h1, h2]
        · intro j st hbase hown
          have hos : blockOffset n L j.val + blockSize n L j.val ≤ n :=
            blockOffset_add_blockSize_le n L j.val
          let aj : Fin (blockSize n L j.val) → Bool :=
            fun k => a ⟨blockOffset n L j.val + k.val, by omega⟩
          let cj : Bool := carries ⟨j.val, by have := j.isLt; omega⟩
          let bj : Fin (blockSize n L j.val) → Bool :=
            fun k => b ⟨blockOffset n L j.val + k.val, by omega⟩
          have haj_nat : bitsToNatLittle aj =
              (bitsToNatLittle a / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val :=
            bitsToNatLittle_slice hos a
          have hbj_nat : bitsToNatLittle bj =
              (bitsToNatLittle b / 2 ^ blockOffset n L j.val) % 2 ^ blockSize n L j.val :=
            bitsToNatLittle_slice hos b
          have hcj_eq : cj = decide (2 ^ blockOffset n L j.val ≤
              bitsToNatLittle a % 2 ^ blockOffset n L j.val +
              bitsToNatLittle b % 2 ^ blockOffset n L j.val) :=
            carrySeq_blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle b) j.val
              (by have := j.isLt; omega)
          have hcomp : st ∘ qqAddEmb n L d hd j =
              Fin.append (Fin.append aj (fun _ : Fin 1 => cj)) bj := by
            funext k
            simp only [Function.comp_apply]
            by_cases hk1 : k.val < blockSize n L j.val
            · have hv : (qqAddEmb n L d hd j k : ℕ) = blockOffset n L j.val + k.val := by
                rw [qqAddEmb_val]; dsimp; rw [ite_eq_left hk1]
              have hnot : ∀ j', ¬mod j' (qqAddEmb n L d hd j k) := fun j' ⟨h1a, _⟩ => by omega
              rw [hbase _ hnot]
              have hk' : k = Fin.castAdd (blockSize n L j.val) (Fin.castAdd 1 ⟨k.val, hk1⟩) :=
                Fin.ext rfl
              conv_rhs => rw [hk', Fin.append_left, Fin.append_left]
              dsimp only [mkState]
              rw [dite_eq_left (by omega : (qqAddEmb n L d hd j k : ℕ) < n)]
              congr 1; exact Fin.ext hv
            · by_cases hks : k.val = blockSize n L j.val
              · have hv : (qqAddEmb n L d hd j k : ℕ) = 2 * n + 2 * 2 ^ d + j.val := by
                  rw [qqAddEmb_val]; dsimp; rw [ite_eq_right hk1, ite_eq_left hks]
                have hnot : ∀ j', ¬mod j' (qqAddEmb n L d hd j k) := fun j' ⟨_, h2b⟩ => by
                  have := blockOffset_add_blockSize_le n L j'.val; omega
                rw [hbase _ hnot]
                have hk' : k = Fin.castAdd (blockSize n L j.val)
                    (Fin.natAdd (blockSize n L j.val) 0) := Fin.ext (by simp; omega)
                conv_rhs => rw [hk', Fin.append_left, Fin.append_right]
                dsimp only [mkState]
                rw [dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_left (by have := j.isLt; omega)]
                congr 1; exact Fin.ext (by dsimp; omega)
              · have hv : (qqAddEmb n L d hd j k : ℕ) =
                    n + blockOffset n L j.val + (k.val - (blockSize n L j.val + 1)) := by
                  rw [qqAddEmb_val]; dsimp; rw [ite_eq_right hk1, ite_eq_right hks]
                have hown_k : mod j (qqAddEmb n L d hd j k) := by
                  have := k.isLt; exact ⟨by omega, by omega⟩
                rw [hown _ hown_k]
                have hk' : k = Fin.natAdd (blockSize n L j.val + 1)
                    ⟨k.val - (blockSize n L j.val + 1), by have := k.isLt; omega⟩ :=
                  Fin.ext (by simp; omega)
                conv_rhs => rw [hk', Fin.append_right]
                dsimp only [mkState]
                rw [dite_eq_right (by omega), dite_eq_left (by have := k.isLt; omega)]
                congr 1; exact Fin.ext (by dsimp; omega)
          have hslice_b' : natToBitsLittle (blockSize n L j.val)
              ((bitsToNatLittle bj + bitsToNatLittle aj + (if cj then 1 else 0)) %
                2 ^ blockSize n L j.val) =
              fun k : Fin (blockSize n L j.val) =>
                b' ⟨blockOffset n L j.val + k.val, by omega⟩ := by
            have heq_val :
                (bitsToNatLittle bj + bitsToNatLittle aj + (if cj then 1 else 0)) %
                  2 ^ blockSize n L j.val =
                bitsToNatLittle (fun k : Fin (blockSize n L j.val) =>
                  b' ⟨blockOffset n L j.val + k.val, by omega⟩) := by
              rw [bitsToNatLittle_slice hos b', hb'_nat, haj_nat, hbj_nat, hcj_eq]
              exact block_add_with_carry_eq hos (bitsToNatLittle a) (bitsToNatLittle b)
            rw [heq_val, natToBitsLittle_bitsToNatLittle]
          refine eval_mapWires_ket_single _ _ (by
            rw [hcomp, eval_draperQuantAddCarryCircuit_ket, hslice_b']) ?_ ?_
          · intro i hi
            have hnot : ¬mod j i := by
              rintro ⟨h1a, h1b⟩
              exact hi ⟨⟨i.val - (n + blockOffset n L j.val) + (blockSize n L j.val + 1),
                  by omega⟩,
                Fin.ext (by
                  rw [qqAddEmb_val]; dsimp
                  rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega)⟩
            simp [hnot]
          · funext k
            simp only [Function.comp_apply]
            by_cases hk2 : k.val < blockSize n L j.val + 1
            · have hnot : ¬mod j (qqAddEmb n L d hd j k) := by
                rintro ⟨h1a, h1b⟩
                rw [qqAddEmb_val] at h1a h1b; dsimp at h1a h1b
                split_ifs at h1a h1b <;> omega
              rw [ite_eq_right hnot]
              have hck := congrFun hcomp k
              simp only [Function.comp_apply] at hck
              have hk' : k = Fin.castAdd (blockSize n L j.val) ⟨k.val, hk2⟩ := Fin.ext rfl
              conv_rhs => rw [hk', Fin.append_left]
              rw [hck]
              conv_lhs => rw [hk', Fin.append_left]
            · have hv : (qqAddEmb n L d hd j k : ℕ) =
                  n + blockOffset n L j.val + (k.val - (blockSize n L j.val + 1)) := by
                rw [qqAddEmb_val]; dsimp
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              have hown_k : mod j (qqAddEmb n L d hd j k) := by
                have := k.isLt; exact ⟨by omega, by omega⟩
              rw [ite_eq_left hown_k]
              have hk' : k = Fin.natAdd (blockSize n L j.val + 1)
                  ⟨k.val - (blockSize n L j.val + 1), by have := k.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              conv_rhs => rw [hk', Fin.append_right]
              dsimp only [target]
              rw [dite_eq_left (by have := k.isLt; omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
      have hnot_act : ∀ (v : Fin n → Bool) (c : Fin (2 ^ d) → Bool),
          (notSliceLayer n n (by omega : n + n ≤ 2 * n + prefixCarryWires d)).eval
            (ket (mkState v c)) = ket (mkState (fun i => !(v i)) c) := fun v c => by
        rw [eval_notSliceLayer_ket]
        congr 1; funext i
        by_cases h1 : i.val < n
        · simp [mkState, h1]
        · by_cases h2 : i.val < 2 * n
          · simp [mkState, h1, h2, show n ≤ i.val by omega, show i.val < n + n by omega]
          · simp [mkState, h1, h2, show ¬(n ≤ i.val ∧ i.val < n + n) by omega]
      have hstep3 := hnot_act b' carries
      have hstep4 : (qqCarryStage n L d hd).eval (ket (mkState bbar carries)) =
          ket (mkState bbar (fun _ => false)) := by
        refine (eval_qqCarryStage_ket hd a bbar carries).trans ?_
        congr 1; funext i
        dsimp only [mkState]
        split_ifs with h1 h2 h3
        · rfl
        · rfl
        · have hce : carrySeq (blockGPFunc n L (bitsToNatLittle a) (bitsToNatLittle bbar))
              (i.val - (2 * n + 2 * 2 ^ d)) = carries ⟨i.val - (2 * n + 2 * 2 ^ d), by omega⟩ := by
            rw [hbbar_nat]
            exact carrySeq_blockGPFunc_bitwiseNot n L (bitsToNatLittle a) (bitsToNatLittle b) _
          rw [hce, Bool.xor_self]
        · rfl
      have hstep5 : (notSliceLayer n n (by omega : n + n ≤ 2 * n + prefixCarryWires d)).eval
          (ket (mkState bbar (fun _ => false))) = ket (mkState b' (fun _ => false)) := by
        refine (hnot_act bbar (fun _ => false)).trans ?_
        have hbb : (fun i => !(bbar i)) = b' := funext fun i => Bool.not_not (b' i)
        rw [hbb]
      rw [hmk0 b, hmk0 b', castCircuit_rfl]
      unfold qqBlockedCore
      simp only [eval_concat_cons, eval_concat_nil]
      rw [hstep1, hstep2, hstep3, hstep4, hstep5]
    exact hcast (blockedAdderAncillas n L) hA _

theorem depth_quantumQuantumAdderCircuit_le (n L : ℕ) (hL : 1 ≤ L) :
    (quantumQuantumAdderCircuit n L).depth ≤
      172 * L + 68 * Nat.clog 2 (numBlocks n L) + 100 := by
  unfold quantumQuantumAdderCircuit
  split_ifs with h
  · rw [depth_castCircuit, depth_draperQuantConstAddCircuit]
    rcases h with hle | h0 <;> omega
  · push Not at h
    rw [depth_castCircuit]
    unfold qqBlockedCore qqCarryStage
    simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, LayeredCircuit.depth_inv, LayeredCircuit.depth_mapWires]
    have hgp : (qqGPStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _)).depth ≤ 40 * L + 23 := by
      unfold qqGPStage
      refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
      simp only [List.mem_map] at hC; obtain ⟨j, _, rfl⟩ := hC
      rw [LayeredCircuit.depth_mapWires, depth_blockQuantGPCircuit]
      have hle := (blockSize_pos_and_le hL j.isLt).2
      omega
    have hadd : (qqAddStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _)).depth ≤ 11 * L + 1 := by
      unfold qqAddStage
      refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
      simp only [List.mem_map] at hC; obtain ⟨j, _, rfl⟩ := hC
      rw [LayeredCircuit.depth_mapWires, depth_draperQuantAddCarryCircuit]
      have hle := (blockSize_pos_and_le hL j.isLt).2
      omega
    have hp := depth_prefixCarryCircuit_le (Nat.clog 2 (numBlocks n L))
    have hn1 := depth_notSliceLayer_le
      (total := 2 * n + prefixCarryWires (Nat.clog 2 (numBlocks n L))) n n (by omega)
    omega

theorem gateCount_quantumQuantumAdderCircuit_le (n L : ℕ) (hL : 1 ≤ L) :
    (quantumQuantumAdderCircuit n L).gateCount ≤ 340 * n * L + 320 * n := by
  unfold quantumQuantumAdderCircuit
  split_ifs with h
  · rw [gateCount_castCircuit]
    have h1 := gateCount_draperQuantConstAddCircuit_le n n 0
    rcases h with hle | h0
    · have hsq : n * n ≤ n * L := Nat.mul_le_mul_left n hle
      nlinarith
    · omega
  · push Not at h
    rw [gateCount_castCircuit]
    unfold qqBlockedCore qqCarryStage
    simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, LayeredCircuit.gateCount_inv, LayeredCircuit.gateCount_mapWires,
      gateCount_notSliceLayer]
    have hsum_s := sum_blockSize_eq (n := n) hL
    have hsum_sq := sum_blockSize_add_one_sq_le (n := n) hL
    have hBn := numBlocks_le_n (n := n) hL
    have hgp : (qqGPStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _)).gateCount ≤ 80 * (n * L) + 25 * n := by
      unfold qqGPStage
      rw [LayeredCircuit.gateCount_parallelList, List.map_map]
      have hle : ((List.finRange (numBlocks n L)).map
            (LayeredCircuit.gateCount ∘ fun j =>
              (blockQuantGPCircuit (blockSize n L j.val)).mapWires
                (qqGPEmb n L (Nat.clog 2 (numBlocks n L))
                  (Nat.le_pow_clog (by decide : 1 < 2) _) j))).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            20 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              12 * (blockSize n L j.val + 1) + 1).sum := by
        refine List.sum_le_sum fun j _ => ?_
        simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
        exact gateCount_blockQuantGPCircuit_le _
      have h1 : ((List.finRange (numBlocks n L)).map fun j =>
            20 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              12 * (blockSize n L j.val + 1) + 1).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            20 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1))).sum +
          ((List.finRange (numBlocks n L)).map fun j => 12 * blockSize n L j.val).sum +
          ((List.finRange (numBlocks n L)).map fun _ => 13).sum := by
        clear hle
        induction List.finRange (numBlocks n L) with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [List.sum_map_mul_left, List.sum_map_mul_left, hsum_s, sum_map_const_finRange] at h1
      nlinarith
    have hadd : (qqAddStage n L (Nat.clog 2 (numBlocks n L))
        (Nat.le_pow_clog (by decide : 1 < 2) _)).gateCount ≤ 20 * (n * L) + 3 * n := by
      unfold qqAddStage
      rw [LayeredCircuit.gateCount_parallelList, List.map_map]
      have hle : ((List.finRange (numBlocks n L)).map
            (LayeredCircuit.gateCount ∘ fun j =>
              (draperQuantAddCarryCircuit (blockSize n L j.val)).mapWires
                (qqAddEmb n L (Nat.clog 2 (numBlocks n L))
                  (Nat.le_pow_clog (by decide : 1 < 2) _) j))).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            5 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              3 * blockSize n L j.val).sum := by
        refine List.sum_le_sum fun j _ => ?_
        simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
        have hg := gateCount_draperQuantAddCarryCircuit_le (blockSize n L j.val)
        have hsq : blockSize n L j.val * blockSize n L j.val ≤
            (blockSize n L j.val + 1) * (blockSize n L j.val + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have h1 : ((List.finRange (numBlocks n L)).map fun j =>
            5 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1)) +
              3 * blockSize n L j.val).sum ≤
          ((List.finRange (numBlocks n L)).map fun j =>
            5 * ((blockSize n L j.val + 1) * (blockSize n L j.val + 1))).sum +
          ((List.finRange (numBlocks n L)).map fun j => 3 * blockSize n L j.val).sum := by
        clear hle
        induction List.finRange (numBlocks n L) with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [List.sum_map_mul_left, List.sum_map_mul_left, hsum_s] at h1
      nlinarith
    have hp := gateCount_prefixCarryCircuit_le (Nat.clog 2 (numBlocks n L))
    have hB2 : 2 ≤ numBlocks n L := by
      rw [numBlocks_eq_div, Nat.le_div_iff_mul_le (by omega : 0 < L)]; omega
    have h2d := two_pow_clog_le_two_mul hB2
    nlinarith

theorem arityBounded_quantumQuantumAdderCircuit (n L : ℕ) :
    (quantumQuantumAdderCircuit n L).ArityBounded 2 := by
  unfold quantumQuantumAdderCircuit
  split_ifs with h
  · exact arityBounded_castCircuit _ (arityBounded_draperQuantConstAddCircuit n n 0)
  · refine arityBounded_castCircuit _ ?_
    set d := Nat.clog 2 (numBlocks n L)
    have hd : numBlocks n L ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) _
    unfold qqBlockedCore
    refine LayeredCircuit.arityBounded_concat fun C hC => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    have hgp_b : (qqGPStage n L d hd).ArityBounded 2 := by
      unfold qqGPStage
      refine LayeredCircuit.arityBounded_parallelList _ _ fun D hD => ?_
      simp only [List.mem_map] at hD; obtain ⟨j, _, rfl⟩ := hD
      exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_blockQuantGPCircuit _)
    have hcarry_b : (qqCarryStage n L d hd).ArityBounded 2 := by
      unfold qqCarryStage
      refine LayeredCircuit.arityBounded_concat fun D hD => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl
      · exact hgp_b
      · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_prefixCarryCircuit d)
      · exact LayeredCircuit.arityBounded_inv hgp_b
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact hcarry_b
    · unfold qqAddStage
      refine LayeredCircuit.arityBounded_parallelList _ _ fun D hD => ?_
      simp only [List.mem_map] at hD; obtain ⟨j, _, rfl⟩ := hD
      exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperQuantAddCarryCircuit _)
    · exact arityBounded_notSliceLayer _ _ _
    · exact hcarry_b
    · exact arityBounded_notSliceLayer _ _ _

end QuantumQuantumAdder

end Papers.arxiv_2505_00701
