module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.Decoder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Quantitative Energy Barrier (Lemma 1), Decoder Distance (Lemma 2), and Full Pauli CMD

This module proves the two core quantitative performance guarantees of Algorithm 1
(`cmdXDecoder`, `cmdZDecoder`, `cmdPauliDecoder`) on the 3D extended Layer Code
`layerCode C coords`:

1. **Lemma 1 (Energy barrier preservation, `arXiv:2510.09218` L359–370)**: Algorithm 1 preserves
   the input decoder's energy barrier up to the constant factor `max 1 (max w' (w * w' / 2))`
   depending only on the check weight `w` and qubit degree `w'` of the input qLDPC code.
2. **Lemma 2 (Decoder distance, `arXiv:2510.09218` Appendix B, L475–495)**: Algorithm 1 achieves
   Pauli decoder distance at least `min (Lx + 1, Ly + 1, Lz + 1) * d_in / (4 * max 1 w)`, scaling
   as `α L^2` for Layer Codes based on good Quantum Tanner Codes.

## Main definitions

* `Papers.arxiv_2510_09218.cmdZDecoder`: Algorithm 1 for $Z$-type errors, obtained by exact
  $X \leftrightarrow Z$ self-duality from `cmdXDecoder C.swapXZ coords.dual`.
* `Papers.arxiv_2510_09218.cmdPauliDecoder`: full Pauli Concatenated Matching Decoder.

## Main results

* `xEnergyPenalty_cmdEffectiveInputError_le`, `hammingNorm_cmdEffectiveInputError_add_le`:
  syndrome-weight inflation and step-locality bounds for the effective input error.
* `cmdXDecoder_energyBarrier`, `cmdPauliDecoder_energyBarrier`: quantitative Lemma 1.
* `cmdXDecoder_distance`, `cmdPauliDecoder_distance`: quantitative Lemma 2.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding

private lemma zmod2_add_self₄ (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_eq_zero_or_one₄ (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ZMod 2) : hammingNorm (f ∘ e) = hammingNorm f := by
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private lemma hammingNorm_three_eq' {B G R : Type*} [Fintype B] [Fintype G] [Fintype R]
    (v : ThreeSector B G R → ZMod 2) :
    hammingNorm v = hammingNorm (bluePart v) + hammingNorm (greyPart v) +
      hammingNorm (redPart v) := by
  simp only [hammingNorm, Finset.card_filter, sum_three, bluePart_apply, greyPart_apply,
    redPart_apply]
  omega

private lemma hammingNorm_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ZMod 2) :
    hammingNorm f = ∑ a : α, hammingNorm (fun b ↦ f (a, b)) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]

/-! ### 1. Quantitative Lemma 1: Energy Barrier Preservation of Algorithm 1 -/

section EnergyBarrier

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq Q] {Lx Ly Lz : ℕ}

/-- By CSS orthogonality `C.hX * C.hZᵀ = 0`, any pair of an $X$-check `a` and a $Z$-check `b`
that share at least one qubit share at least `2` qubits. -/
private lemma card_shared_qubits_ge_two (C : CSSCode rowX rowZ Q) (a : rowX) (b : rowZ)
    (hshared : ∃ q : Q, C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0) :
    2 ≤ (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0).card := by
  let S := Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0
  have hpos : 0 < S.card := by
    obtain ⟨q, hq⟩ := hshared
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
  have hsum : ∑ q : Q, C.hX a q * C.hZ b q = 0 := by
    have h := congrFun (congrFun C.orth a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  have hcard_zmod : (S.card : ZMod 2) = 0 := by
    have hterm : ∀ q : Q, C.hX a q * C.hZ b q = if q ∈ S then 1 else 0 := by
      intro q
      by_cases hq : C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0
      · have hm : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
        rcases zmod2_eq_zero_or_one₄ (C.hX a q) with h1 | h1
        · exact (hq.1 h1).elim
        · rcases zmod2_eq_zero_or_one₄ (C.hZ b q) with h2 | h2
          · exact (hq.2 h2).elim
          · simp [hm, h1, h2]
      · have hm : q ∉ S := fun hm ↦ hq (Finset.mem_filter.mp hm).2
        simp only [hm, ↓reduceIte]
        by_cases h1 : C.hX a q = 0
        · simp [h1]
        · have h2 : C.hZ b q = 0 := by
            by_contra h2; exact hq ⟨h1, h2⟩
          simp [h2]
    simp_rw [hterm] at hsum
    simpa using hsum
  have heven : 2 ∣ S.card := (ZMod.natCast_eq_zero_iff S.card 2).mp hcard_zmod
  change 2 ≤ S.card
  omega

/-- Each blue layer `a` overlaps with at most `w * w' / 2` red layers `b` (combining green-defect
`layerBRB` couplings and two-hop `layerBGB → layerBRG` couplings). -/
private lemma card_overlapping_red_le (C : CSSCode rowX rowZ Q) {w w' : ℕ}
    (hwX : ∀ a : rowX, hammingNorm (C.hX.row a) ≤ w)
    (hwZ : ∀ q : Q, hammingNorm (C.hZ.col q) ≤ w') (a : rowX) (B : Finset rowZ)
    (hB : ∀ b ∈ B, ∃ q : Q, C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0) :
    B.card ≤ w * w' / 2 := by
  classical
  have hdouble : 2 * B.card ≤
      ∑ b ∈ B, (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0).card := by
    calc
      2 * B.card = ∑ _b ∈ B, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ B, (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0).card :=
        Finset.sum_le_sum fun b hb ↦ card_shared_qubits_ge_two C a b (hB b hb)
  have hswap :
      (∑ b ∈ B, (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0).card) ≤ w * w' := by
    calc
      (∑ b ∈ B, (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0).card)
        ≤ ∑ b : rowZ, (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ q : Q, ∑ b : rowZ, if C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0 then 1 else 0 := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ q ∈ Finset.univ.filter (fun q : Q ↦ C.hX a q ≠ 0), hammingNorm (C.hZ.col q) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hq : C.hX a q = 0
          · simp [hq]
          · simp only [hq, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
            rw [hammingNorm, Finset.card_filter]
            refine Finset.sum_congr rfl fun b _ ↦ by
              by_cases hb : C.hZ b q = 0 <;> simp [Matrix.col_apply, hb]
      _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Q ↦ C.hX a q ≠ 0), w' :=
          Finset.sum_le_sum fun q _ ↦ hwZ q
      _ = hammingNorm (C.hX.row a) * w' := by
          rw [Finset.sum_const, smul_eq_mul, hammingNorm]
          rfl
      _ ≤ w * w' := Nat.mul_le_mul_right w' (hwX a)
  change B.card ≤ w * w' / 2
  omega

/-- **Syndrome-weight inflation bound (Lemma 1 core)**:
the input-code syndrome weight of `cmdEffectiveInputError C coords e` is at most
`max 1 (max w' (w * w' / 2))` times the Layer Code energy penalty of `e`. -/
theorem xEnergyPenalty_cmdEffectiveInputError_le [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) {w w' : ℕ}
    (hwX : ∀ a : rowX, hammingNorm (C.hX.row a) ≤ w)
    (hwZ : ∀ q : Q, hammingNorm (C.hZ.col q) ≤ w')
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    xEnergyPenalty C (cmdEffectiveInputError C coords e) ≤
      max 1 (max w' (w * w' / 2)) * xEnergyPenalty (layerCode C coords) e := by
  classical
  let ξ₀ := (layerCode C coords).hZ *ᵥ e
  let rB := cmdStage1Blue ξ₀
  let rG := cmdStage2Grey C coords ξ₀
  let actB : Finset rowX := Finset.univ.filter fun a : rowX ↦ ∃ c, bluePart ξ₀ (a, c) ≠ 0
  let actG : Finset Q := Finset.univ.filter fun q : Q ↦ ∃ c, greyPart ξ₀ (q, c) ≠ 0
  let actR : Finset rowZ := Finset.univ.filter fun b : rowZ ↦ ∃ c, redPart ξ₀ (b, c) ≠ 0
  have hactB : actB.card ≤ hammingNorm (bluePart ξ₀) := by
    rw [hammingNorm_prod_eq_sum]
    calc
      actB.card = ∑ _a ∈ actB, 1 := by simp
      _ ≤ ∑ a ∈ actB, hammingNorm (fun c ↦ bluePart ξ₀ (a, c)) :=
        Finset.sum_le_sum fun a ha ↦ by
          obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
      _ ≤ ∑ a : rowX, hammingNorm (fun c ↦ bluePart ξ₀ (a, c)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hactG : actG.card ≤ hammingNorm (greyPart ξ₀) := by
    rw [hammingNorm_prod_eq_sum]
    calc
      actG.card = ∑ _q ∈ actG, 1 := by simp
      _ ≤ ∑ q ∈ actG, hammingNorm (fun c ↦ greyPart ξ₀ (q, c)) :=
        Finset.sum_le_sum fun q hq ↦ by
          obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hq).2
          exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
      _ ≤ ∑ q : Q, hammingNorm (fun c ↦ greyPart ξ₀ (q, c)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hactR : actR.card ≤ hammingNorm (redPart ξ₀) := by
    rw [hammingNorm_prod_eq_sum]
    calc
      actR.card = ∑ _b ∈ actR, 1 := by simp
      _ ≤ ∑ b ∈ actR, hammingNorm (fun c ↦ redPart ξ₀ (b, c)) :=
        Finset.sum_le_sum fun b hb ↦ by
          obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hb).2
          exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
      _ ≤ ∑ b : rowZ, hammingNorm (fun c ↦ redPart ξ₀ (b, c)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hrB_zero : ∀ a : rowX, a ∉ actB → ∀ j, rB (a, j) = 0 := by
    intro a ha j
    have h0 : (fun c ↦ bluePart ξ₀ (a, c)) = 0 := by
      funext c; by_contra hne
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, c, hne⟩)
    simp [rB, cmdStage1Blue_apply, h0]
  have hrG_zero : ∀ q : Q, q ∉ actG → (∀ a ∈ actB, C.hX a q = 0) → ∀ j, rG (q, j) = 0 := by
    intro q hq hnoa j
    have hξ1_zero : (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) = 0 := by
      funext ⟨x, z⟩
      change greyPart ξ₀ (q, (x, z)) +
        ((layerCode C coords).hZ *ᵥ mkThree rB 0 0) (.grey (q, (x, z))) = 0
      have hg0 : greyPart ξ₀ (q, (x, z)) = 0 := by
        by_contra hne; exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, (x, z), hne⟩)
      rw [hg0, zero_add, layerHZ_mulVec_grey]
      have hG0 : (fun j' ↦ greyPart (mkThree rB (0 : Q × GreyQubit Lx Lz → ZMod 2)
          (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (q, j')) = 0 := rfl
      rw [hG0, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
      change (layerBGB C coords *ᵥ rB) (q, (x, z)) = 0
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases ha : a ∈ actB
      · rcases p with p' | ⟨x', y'⟩
        · simp [layerBGB_apply_inl]
        · simp [layerBGB_apply_inr, hnoa a ha]
      · simp [hrB_zero a ha p]
    simp [rG, cmdStage2Grey_apply, hξ1_zero]
  let redFromB : Finset rowZ :=
    actB.biUnion fun a ↦ Finset.univ.filter fun b : rowZ ↦ ∃ q : Q, C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0
  let redFromG : Finset rowZ :=
    actG.biUnion fun q ↦ Finset.univ.filter fun b : rowZ ↦ C.hZ b q ≠ 0
  have hsub : (Finset.univ.filter fun b : rowZ ↦ cmdStage3Parity C coords ξ₀ b ≠ 0) ⊆
      actR ∪ (redFromG ∪ redFromB) := by
    intro b hb
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    rcases hnot with ⟨hnotR, hnotG, hnotB⟩
    have hpar0 : cmdStage3Parity C coords ξ₀ b = 0 := by
      refine Finset.sum_eq_zero fun ⟨y, z⟩ _ ↦ ?_
      change redPart ξ₀ (b, (y, z)) +
        ((layerCode C coords).hZ *ᵥ mkThree rB 0 0) (.red (b, (y, z))) +
        ((layerCode C coords).hZ *ᵥ mkThree 0 rG 0) (.red (b, (y, z))) = 0
      have h0R : redPart ξ₀ (b, (y, z)) = 0 := by
        by_contra hne; exact hnotR (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (y, z), hne⟩)
      have h0B : ((layerCode C coords).hZ *ᵥ mkThree rB 0 0) (.red (b, (y, z))) = 0 := by
        rw [layerHZ_mulVec_red]
        have hG0 : greyPart (mkThree rB (0 : Q × GreyQubit Lx Lz → ZMod 2)
            (0 : rowZ × RedQubit Ly Lz → ZMod 2)) = 0 := rfl
        have hR0 : (fun j ↦ redPart (mkThree rB (0 : Q × GreyQubit Lx Lz → ZMod 2)
            (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (b, j)) = 0 := rfl
        rw [hG0, hR0, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply,
          add_zero, add_zero]
        change (layerBRB C coords *ᵥ rB) (b, (y, z)) = 0
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases ha : a ∈ actB
        · rcases j with ⟨x', y'⟩ | j'
          · rw [layerBRB_apply_inl]
            have hdisj : ∀ q : Q, C.hX a q * C.hZ b q = 0 := fun q ↦ by
              by_cases h1 : C.hX a q = 0
              · simp [h1]
              · by_cases h2 : C.hZ b q = 0
                · simp [h2]
                · exfalso
                  exact hnotB (Finset.mem_biUnion.mpr ⟨a, ha,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ b, q, h1, h2⟩⟩)
            have hgd : greenDefect C coords a b y' = 0 :=
              congrFun (greenDefect_eq_zero_of_disjoint C coords hdisj) y'
            simp [hgd]
          · simp [layerBRB_apply_inr]
        · simp [hrB_zero a ha j]
      have h0G : ((layerCode C coords).hZ *ᵥ mkThree 0 rG 0) (.red (b, (y, z))) = 0 := by
        rw [layerHZ_mulVec_red]
        have hB0 : bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rG
            (0 : rowZ × RedQubit Ly Lz → ZMod 2)) = 0 := rfl
        have hR0 : (fun j ↦ redPart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rG
            (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (b, j)) = 0 := rfl
        rw [hB0, hR0, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply,
          zero_add, add_zero]
        change (layerBRG C coords *ᵥ rG) (b, (y, z)) = 0
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hzb : C.hZ b q = 0
        · rcases j with ⟨x', z'⟩ | j'
          · simp [layerBRG_apply_inl, hzb]
          · simp [layerBRG_apply_inr]
        · have hqNotG : q ∉ actG := fun hqG ↦
            hnotG (Finset.mem_biUnion.mpr ⟨q, hqG,
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hzb⟩⟩)
          have hnoa : ∀ a ∈ actB, C.hX a q = 0 := fun a ha ↦ by
            by_contra hxa
            exact hnotB (Finset.mem_biUnion.mpr ⟨a, ha,
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, q, hxa, hzb⟩⟩)
          simp [hrG_zero q hqNotG hnoa j]
      rw [h0R, h0B, h0G, add_zero, add_zero]
    exact (Finset.mem_filter.mp hb).2 hpar0
  have hcardB : redFromB.card ≤ (w * w' / 2) * actB.card := by
    calc
      redFromB.card ≤ ∑ a ∈ actB,
          (Finset.univ.filter fun b : rowZ ↦ ∃ q : Q, C.hX a q ≠ 0 ∧ C.hZ b q ≠ 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ actB, (w * w' / 2) :=
        Finset.sum_le_sum fun a _ ↦
          card_overlapping_red_le C hwX hwZ a _ fun _ hb ↦ (Finset.mem_filter.mp hb).2
      _ = (w * w' / 2) * actB.card := by simp [mul_comm]
  have hcardG : redFromG.card ≤ w' * actG.card := by
    calc
      redFromG.card ≤ ∑ q ∈ actG, (Finset.univ.filter fun b : rowZ ↦ C.hZ b q ≠ 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ actG, w' := Finset.sum_le_sum fun q _ ↦ by
          have h := hwZ q
          rw [hammingNorm] at h
          have heq : (Finset.univ.filter fun b : rowZ ↦ C.hZ b q ≠ 0) =
              Finset.univ.filter fun b : rowZ ↦ C.hZ.col q b ≠ 0 := by ext b; rfl
          rw [heq]; exact h
      _ = w' * actG.card := by simp [mul_comm]
  have hpen_eq : xEnergyPenalty C (cmdEffectiveInputError C coords e) =
      hammingNorm (cmdStage3Parity C coords ξ₀) := by
    rw [xEnergyPenalty_eq, ← cmdXDecoder_stage3_valid_syndrome C coords e]
  rw [hpen_eq, hammingNorm]
  let K := max 1 (max w' (w * w' / 2))
  have h1K : 1 ≤ K := le_max_left _ _
  have hw'K : w' ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hww'K : w * w' / 2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  calc
    (Finset.univ.filter fun b : rowZ ↦ cmdStage3Parity C coords ξ₀ b ≠ 0).card
      ≤ (actR ∪ (redFromG ∪ redFromB)).card := Finset.card_le_card hsub
    _ ≤ actR.card + (redFromG.card + redFromB.card) :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ 1 * hammingNorm (redPart ξ₀) + (w' * hammingNorm (greyPart ξ₀) +
          (w * w' / 2) * hammingNorm (bluePart ξ₀)) := by
        have hB' := le_trans hcardB (Nat.mul_le_mul_left _ hactB)
        have hG' := le_trans hcardG (Nat.mul_le_mul_left _ hactG)
        omega
    _ ≤ K * hammingNorm (redPart ξ₀) + (K * hammingNorm (greyPart ξ₀) +
          K * hammingNorm (bluePart ξ₀)) := by
        refine Nat.add_le_add (Nat.mul_le_mul_right _ h1K)
          (Nat.add_le_add (Nat.mul_le_mul_right _ hw'K) (Nat.mul_le_mul_right _ hww'K))
    _ = K * xEnergyPenalty (layerCode C coords) e := by
        simp only [xEnergyPenalty_eq, hammingNorm_three_eq', ξ₀]
        ring

/-- **Step-locality bound (Lemma 1 core)**: flipping a Layer Code error `e` by `δ` of Hamming
weight `≤ s₀` changes `cmdEffectiveInputError C coords e` on at most `max 1 w * s₀` input
qubits. -/
theorem hammingNorm_cmdEffectiveInputError_add_le [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) {w : ℕ}
    (hwX : ∀ a : rowX, hammingNorm (C.hX.row a) ≤ w)
    (e δ : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    hammingNorm (cmdEffectiveInputError C coords (e + δ) +
      cmdEffectiveInputError C coords e) ≤ max 1 w * hammingNorm δ := by
  classical
  let chgB : Finset rowX := Finset.univ.filter fun a : rowX ↦ ∃ j, bluePart δ (a, j) ≠ 0
  let chgG : Finset Q := Finset.univ.filter fun q : Q ↦ ∃ j, greyPart δ (q, j) ≠ 0
  have hchgB : chgB.card ≤ hammingNorm (bluePart δ) := by
    rw [hammingNorm_prod_eq_sum]
    calc
      chgB.card = ∑ _a ∈ chgB, 1 := by simp
      _ ≤ ∑ a ∈ chgB, hammingNorm (fun j ↦ bluePart δ (a, j)) :=
        Finset.sum_le_sum fun a ha ↦ by
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      _ ≤ ∑ a : rowX, hammingNorm (fun j ↦ bluePart δ (a, j)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hchgG : chgG.card ≤ hammingNorm (greyPart δ) := by
    rw [hammingNorm_prod_eq_sum]
    calc
      chgG.card = ∑ _q ∈ chgG, 1 := by simp
      _ ≤ ∑ q ∈ chgG, hammingNorm (fun j ↦ greyPart δ (q, j)) :=
        Finset.sum_le_sum fun q hq ↦ by
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hq).2
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      _ ≤ ∑ q : Q, hammingNorm (fun j ↦ greyPart δ (q, j)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hblue_eq : ∀ a : rowX, a ∉ chgB →
      (∀ j, bluePart (e + δ) (a, j) = bluePart e (a, j)) ∧
      (∀ j, cmdStage1Blue ((layerCode C coords).hZ *ᵥ (e + δ)) (a, j) =
        cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j)) ∧
      (∀ p, cmdBlueClean C coords (e + δ) (a, p) = cmdBlueClean C coords e (a, p)) := by
    intro a ha
    have hδ0 : ∀ j, bluePart δ (a, j) = 0 := fun j ↦ by
      by_contra hne; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, j, hne⟩)
    have hbe : ∀ j, bluePart (e + δ) (a, j) = bluePart e (a, j) := fun j ↦ by
      change bluePart e (a, j) + bluePart δ (a, j) = _; rw [hδ0 j, add_zero]
    have hsyn : (fun c ↦ bluePart ((layerCode C coords).hZ *ᵥ (e + δ)) (a, c)) =
        (fun c ↦ bluePart ((layerCode C coords).hZ *ᵥ e) (a, c)) := by
      funext c; rw [bluePart_apply, bluePart_apply, layerHZ_mulVec_blue, layerHZ_mulVec_blue]
      congr 1; funext j; exact hbe j
    have hrB : ∀ j, cmdStage1Blue ((layerCode C coords).hZ *ᵥ (e + δ)) (a, j) =
        cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j) := fun j ↦ by
      simp only [cmdStage1Blue_apply, hsyn]
    exact ⟨hbe, hrB, cmdBlueClean_eq_of_bluePart_eq C coords hbe⟩
  let fromB : Finset Q := chgB.biUnion fun a ↦ Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0
  have hsub : (Finset.univ.filter fun q : Q ↦
      (cmdEffectiveInputError C coords (e + δ) + cmdEffectiveInputError C coords e) q ≠ 0) ⊆
      chgG ∪ fromB := by
    intro q hq
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    rcases hnot with ⟨hnotG, hnotB⟩
    have hδG : ∀ j, greyPart δ (q, j) = 0 := fun j ↦ by
      by_contra hne; exact hnotG (Finset.mem_filter.mpr ⟨Finset.mem_univ q, j, hne⟩)
    have hge : ∀ j, greyPart (e + δ) (q, j) = greyPart e (q, j) := fun j ↦ by
      change greyPart e (q, j) + greyPart δ (q, j) = _; rw [hδG j, add_zero]
    have hnoa : ∀ a ∈ chgB, C.hX a q = 0 := fun a ha ↦ by
      by_contra hxa
      exact hnotB (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hxa⟩⟩)
    have habg : ∀ j, (cmdBlueClean C coords (e + δ) ᵥ* layerABG C coords) (q, j) =
        (cmdBlueClean C coords e ᵥ* layerABG C coords) (q, j) := by
      intro j
      rcases j with ⟨x, z⟩ | p'
      · simp only [vecMul_layerABG_inl]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ chgB
        · simp [hnoa a ha]
        · rw [(hblue_eq a ha).2.2]
      · simp [vecMul_layerABG_inr]
    have hξ1G :
        (fun c ↦ greyPart (cmdSyndrome1 C coords ((layerCode C coords).hZ *ᵥ (e + δ))) (q, c)) =
        (fun c ↦ greyPart (cmdSyndrome1 C coords ((layerCode C coords).hZ *ᵥ e)) (q, c)) := by
      funext ⟨x, z⟩
      change ((layerCode C coords).hZ *ᵥ (e + δ)) (.grey (q, (x, z))) +
          ((layerCode C coords).hZ *ᵥ
            mkThree (cmdStage1Blue ((layerCode C coords).hZ *ᵥ (e + δ))) 0 0) (.grey (q, (x, z))) =
        ((layerCode C coords).hZ *ᵥ e) (.grey (q, (x, z))) +
          ((layerCode C coords).hZ *ᵥ
            mkThree (cmdStage1Blue ((layerCode C coords).hZ *ᵥ e)) 0 0) (.grey (q, (x, z)))
      rw [layerHZ_mulVec_grey, layerHZ_mulVec_grey, layerHZ_mulVec_grey, layerHZ_mulVec_grey]
      have hG0 : (fun j ↦ greyPart (mkThree (cmdStage1Blue ((layerCode C coords).hZ *ᵥ (e + δ)))
          (0 : Q × GreyQubit Lx Lz → ZMod 2) (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (q, j)) = 0 :=
        rfl
      have hG0' : (fun j ↦ greyPart (mkThree (cmdStage1Blue ((layerCode C coords).hZ *ᵥ e))
          (0 : Q × GreyQubit Lx Lz → ZMod 2) (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (q, j)) = 0 :=
        rfl
      rw [hG0, hG0', Matrix.mulVec_zero, Pi.zero_apply, add_zero, add_zero]
      have hterm1 : (layerBGB C coords *ᵥ bluePart (e + δ)) (q, (x, z)) =
          (layerBGB C coords *ᵥ bluePart e) (q, (x, z)) := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases ha : a ∈ chgB
        · rcases p with p' | ⟨x', y'⟩
          · simp [layerBGB_apply_inl]
          · simp [layerBGB_apply_inr, hnoa a ha]
        · rw [(hblue_eq a ha).1 p]
      have hterm2 : (layerBGB C coords *ᵥ
            cmdStage1Blue ((layerCode C coords).hZ *ᵥ (e + δ))) (q, (x, z)) =
          (layerBGB C coords *ᵥ cmdStage1Blue ((layerCode C coords).hZ *ᵥ e)) (q, (x, z)) := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases ha : a ∈ chgB
        · rcases p with p' | ⟨x', y'⟩
          · simp [layerBGB_apply_inl]
          · simp [layerBGB_apply_inr, hnoa a ha]
        · rw [(hblue_eq a ha).2.1 p]
      have hge_fun : (fun j ↦ greyPart (e + δ) (q, j)) = fun j ↦ greyPart e (q, j) := funext hge
      rw [bluePart_mkThree, bluePart_mkThree, hterm1, hterm2, hge_fun]
    have hrG_eq : ∀ j, cmdStage2Grey C coords ((layerCode C coords).hZ *ᵥ (e + δ)) (q, j) =
        cmdStage2Grey C coords ((layerCode C coords).hZ *ᵥ e) (q, j) := fun j ↦ by
      simp only [cmdStage2Grey_apply, hξ1G]
    have heff :
        cmdEffectiveInputError C coords (e + δ) q = cmdEffectiveInputError C coords e q := by
      simp only [cmdEffectiveInputError_eq, cmdEffectiveInputErrorOf_apply]
      congr 1; funext j; rw [hge j, habg j, hrG_eq j]
    have h0 :
        (cmdEffectiveInputError C coords (e + δ) + cmdEffectiveInputError C coords e) q = 0 := by
      change cmdEffectiveInputError C coords (e + δ) q + cmdEffectiveInputError C coords e q = 0
      rw [heff, zmod2_add_self₄]
    exact (Finset.mem_filter.mp hq).2 h0
  have hcardB : fromB.card ≤ w * chgB.card := by
    calc
      fromB.card ≤ ∑ a ∈ chgB, (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ chgB, w := Finset.sum_le_sum fun a _ ↦ by
          have h := hwX a
          rw [hammingNorm] at h
          have heq : (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0) =
              Finset.univ.filter fun q : Q ↦ C.hX.row a q ≠ 0 := by ext q; rfl
          rw [heq]; exact h
      _ = w * chgB.card := by simp [mul_comm]
  rw [hammingNorm]
  let M := max 1 w
  have h1M : 1 ≤ M := le_max_left _ _
  have hwM : w ≤ M := le_max_right _ _
  calc
    (Finset.univ.filter fun q : Q ↦
        (cmdEffectiveInputError C coords (e + δ) + cmdEffectiveInputError C coords e) q ≠ 0).card
      ≤ (chgG ∪ fromB).card := Finset.card_le_card hsub
    _ ≤ chgG.card + fromB.card := Finset.card_union_le _ _
    _ ≤ 1 * hammingNorm (greyPart δ) + w * hammingNorm (bluePart δ) := by
        have hB' := le_trans hcardB (Nat.mul_le_mul_left _ hchgB)
        omega
    _ ≤ M * hammingNorm (greyPart δ) + M * hammingNorm (bluePart δ) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h1M) (Nat.mul_le_mul_right _ hwM)
    _ ≤ M * hammingNorm δ := by
        rw [hammingNorm_three_eq']
        have hmul : M * (hammingNorm (bluePart δ) + hammingNorm (greyPart δ) +
            hammingNorm (redPart δ)) =
            M * hammingNorm (greyPart δ) + M * hammingNorm (bluePart δ) +
              M * hammingNorm (redPart δ) := by ring
        omega

/-- **Quantitative Lemma 1 ($X$-error energy-barrier reduction)** (`arXiv:2510.09218`, L364–366):
if `qtcd` achieves `(max 1 w * s₀)`-local energy barrier `m_in` on the input code `C`, then
Algorithm 1 (`cmdXDecoder`) achieves `s₀`-local energy barrier `m` on `layerCode C coords`
whenever `max 1 (max w' (w * w' / 2)) * m ≤ m_in`. -/
theorem cmdXDecoder_energyBarrier [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    {w w' s₀ m m_in : ℕ}
    (hwX : ∀ a : rowX, hammingNorm (C.hX.row a) ≤ w)
    (hwZ : ∀ q : Q, hammingNorm (C.hZ.col q) ≤ w')
    (hqtcd : qtcd.HasEnergyBarrier (max 1 w * s₀) m_in)
    (hm : max 1 (max w' (w * w' / 2)) * m ≤ m_in) :
    (cmdXDecoder C coords qtcd).HasEnergyBarrier s₀ m := by
  intro steps hloc hpen
  rw [cmdXDecoder_decodes_iff]
  let xSeq : ℕ → (Q → ZMod 2) := fun j ↦ cmdEffectiveInputError C coords (xPartialSum steps j)
  have hx0 : xSeq 0 = 0 := by
    have h0 : xPartialSum steps 0 = 0 := xPartialSum_zero steps
    funext q
    simp only [xSeq, h0, cmdEffectiveInputError_eq, cmdEffectiveInputErrorOf_apply]
    rw [Matrix.mulVec_zero, cmdBlueClean_zero, cmdStage2Grey_zero, Matrix.zero_vecMul]
    rw [greyLogicalXParity_eq]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl
  let inSteps : List (Q → ZMod 2) :=
    (List.range steps.length).map fun k ↦ xSeq (k + 1) + xSeq k
  have hin_len : inSteps.length = steps.length := by simp [inSteps]
  have hin_part : ∀ j ≤ steps.length, xPartialSum inSteps j = xSeq j := by
    intro j hj
    induction j with
    | zero => simp [hx0]
    | succ k ih =>
      have hk : k < inSteps.length := by omega
      have hget : inSteps[k] = xSeq (k + 1) + xSeq k := by
        simp [inSteps, List.getElem_map, List.getElem_range]
      rw [xPartialSum_succ hk, hget, ih (Nat.le_of_succ_le hj)]
      funext q; simp only [Pi.add_apply]
      calc
        xSeq k q + (xSeq (k + 1) q + xSeq k q)
          = (xSeq k q + xSeq k q) + xSeq (k + 1) q := by ring
        _ = xSeq (k + 1) q := by rw [zmod2_add_self₄, zero_add]
  have hin_sum : inSteps.sum = cmdEffectiveInputError C coords steps.sum := by
    have h1 := hin_part steps.length le_rfl
    have h2 : xPartialSum inSteps steps.length = inSteps.sum := by
      rw [← hin_len, xPartialSum_length]
    have h3 : xPartialSum steps steps.length = steps.sum := xPartialSum_length steps
    rw [h2] at h1
    simpa [xSeq, h3] using h1
  rw [← hin_sum]
  refine hqtcd inSteps ?_ ?_
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hklt : k < steps.length := List.mem_range.mp hk
    have hstep : xPartialSum steps (k + 1) = xPartialSum steps k + steps[k] :=
      xPartialSum_succ hklt
    change hammingNorm (cmdEffectiveInputError C coords (xPartialSum steps (k + 1)) +
      cmdEffectiveInputError C coords (xPartialSum steps k)) ≤ max 1 w * s₀
    rw [hstep]
    exact le_trans (hammingNorm_cmdEffectiveInputError_add_le C coords hwX _ _)
      (Nat.mul_le_mul_left _ (hloc steps[k] (List.getElem_mem hklt)))
  · intro j hj
    rw [hin_len] at hj
    rw [hin_part j hj]
    have hpenj := hpen j hj
    have hinf := xEnergyPenalty_cmdEffectiveInputError_le C coords hwX hwZ (xPartialSum steps j)
    let K := max 1 (max w' (w * w' / 2))
    have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hlt : K * xEnergyPenalty (layerCode C coords) (xPartialSum steps j) < K * m :=
      Nat.mul_lt_mul_of_pos_left hpenj hKpos
    exact lt_of_le_of_lt hinf (lt_of_lt_of_le hlt hm)

end EnergyBarrier

/-! ### 2. Quantitative Lemma 2: Decoder Distance of Algorithm 1 -/

section Distance

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
  {Lx Ly Lz : ℕ}

/-- **Quantitative Lemma 2 ($X$-error distance bound)** (`arXiv:2510.09218`, Appendix B):
if `qtcd` has $X$-decoder distance `d_in` on an input CSS code `C` with $X$-check weight `≤ w`,
then Algorithm 1 (`cmdXDecoder`) decodes every Layer Code $X$-error `e` satisfying
`4 * max 1 w * hammingNorm e < min (Lx + 1) (Ly + 1) * d_in`. -/
theorem cmdXDecoder_distance (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    {w d_in d_cmd : ℕ}
    (hwX : ∀ a : rowX, hammingNorm (C.hX.row a) ≤ w)
    (hdist : qtcd.HasDistance d_in)
    (hd : 4 * max 1 w * d_cmd ≤ min (Lx + 1) (Ly + 1) * d_in) :
    (cmdXDecoder C coords qtcd).HasDistance d_cmd := by
  intro e he_lt
  let L := min (Lx + 1) (Ly + 1)
  let ξ₀ := (layerCode C coords).hZ *ᵥ e
  let rB := cmdStage1Blue ξ₀
  let rG := cmdStage2Grey C coords ξ₀
  let uRaw := cmdBlueClean C coords e
  let cutB : rowX → BlueQubit Lx Ly → ZMod 2 :=
    fun a j ↦ bluePart e (a, j) + rB (a, j)
  have hcut_wt : ∀ a : rowX,
      hammingNorm (cutB a) ≤ 2 * hammingNorm (fun j ↦ bluePart e (a, j)) := by
    intro a
    have hrB_le : hammingNorm (fun j ↦ rB (a, j)) ≤ hammingNorm (fun j ↦ bluePart e (a, j)) := by
      have hsyn : (fun c ↦ bluePart ξ₀ (a, c)) =
          (blueLayerCode Lx Ly).hZ *ᵥ (fun j ↦ bluePart e (a, j)) :=
        funext fun c ↦ layerHZ_mulVec_blue C coords e a c
      simpa [rB, cmdStage1Blue_apply, hsyn] using
        hammingNorm_mwpmBlue_le Lx Ly (fun j ↦ bluePart e (a, j))
    have hcut_eq : cutB a = (fun j ↦ bluePart e (a, j)) + (fun j ↦ rB (a, j)) := rfl
    have htri := hammingNorm_add_le_add (fun j ↦ bluePart e (a, j)) (fun j ↦ rB (a, j))
    rw [hcut_eq]; omega
  have hraw_vecMul : ∀ a : rowX, (fun i ↦ uRaw (a, i)) ᵥ* (blueLayerCode Lx Ly).hX = cutB a :=
    cmdBlueClean_vecMul_hX C coords e
  let heavyB : Finset rowX := Finset.univ.filter fun a : rowX ↦ L ≤ hammingNorm (cutB a)
  classical
  let offsetB : rowX → ZMod 2 := fun a ↦
    if h : hammingNorm (cutB a) < L then
      Classical.choose (blueLayerCode_cut_weight_bound Lx Ly (fun i ↦ uRaw (a, i))
        (by rw [hraw_vecMul a]; exact h))
    else 0
  let uOpt : rowX × BlueXCheck Lx Ly → ZMod 2 := fun p ↦ uRaw p + offsetB p.1
  have huOpt_vecMul : ∀ a : rowX, (fun i ↦ uOpt (a, i)) ᵥ* (blueLayerCode Lx Ly).hX = cutB a := by
    intro a
    have hsplit : (fun i ↦ uOpt (a, i)) = (fun i ↦ uRaw (a, i)) + fun _ ↦ offsetB a := rfl
    rw [hsplit, Matrix.add_vecMul, hraw_vecMul a]
    have hconst :=
      (blueLayerCode_vecMul_hX_eq_zero_iff Lx Ly (fun _ ↦ offsetB a)).mpr (fun _ _ ↦ rfl)
    rw [hconst, add_zero]
  have huOpt_light : ∀ a : rowX, a ∉ heavyB → ∀ y : Fin (Ly + 1),
      (Finset.univ.filter fun x : Fin (Lx + 1) ↦ uOpt (a, (x, y)) ≠ 0).card ≤
        2 * hammingNorm (fun j ↦ bluePart e (a, j)) := by
    intro a ha y
    have hlt : hammingNorm (cutB a) < L := by
      have hnot : ¬ L ≤ hammingNorm (cutB a) := fun hle ↦
        ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hle⟩)
      omega
    have hspec := Classical.choose_spec (blueLayerCode_cut_weight_bound Lx Ly (fun i ↦ uRaw (a, i))
      (by rw [hraw_vecMul a]; exact hlt)) y
    have hcard : (Finset.univ.filter fun x : Fin (Lx + 1) ↦ uOpt (a, (x, y)) ≠ 0).card ≤
        hammingNorm (cutB a) := by
      have hset : (Finset.univ.filter fun x : Fin (Lx + 1) ↦ uOpt (a, (x, y)) ≠ 0) =
          Finset.univ.filter fun x : Fin (Lx + 1) ↦
            uRaw (a, (x, y)) + Classical.choose (blueLayerCode_cut_weight_bound Lx Ly
              (fun i ↦ uRaw (a, i)) (by rw [hraw_vecMul a]; exact hlt)) ≠ 0 := by
        ext x; simp [uOpt, offsetB, hlt]
      rw [hset]
      exact le_trans hspec (le_of_eq (congrArg hammingNorm (hraw_vecMul a)))
    exact le_trans hcard (hcut_wt a)
  rw [cmdXDecoder_decodes_iff_of C coords qtcd e huOpt_vecMul]
  let xOpt := cmdEffectiveInputErrorOf C coords e uOpt
  have hxOpt_lt : hammingNorm xOpt < d_in := by
    let Qheavy : Finset Q := heavyB.biUnion fun a ↦ Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0
    let Qlight : Finset Q := (Finset.univ.filter fun q : Q ↦ xOpt q ≠ 0) \ Qheavy
    have hheavy_bound : Qheavy.card * L ≤
        2 * w * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j)) := by
      have hQh_card : Qheavy.card ≤ w * heavyB.card := by
        calc
          Qheavy.card ≤ ∑ a ∈ heavyB, (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ heavyB, w := Finset.sum_le_sum fun a _ ↦ by
              have h := hwX a
              rw [hammingNorm] at h
              have heq : (Finset.univ.filter fun q : Q ↦ C.hX a q ≠ 0) =
                  Finset.univ.filter fun q : Q ↦ C.hX.row a q ≠ 0 := by ext q; rfl
              rw [heq]; exact h
          _ = w * heavyB.card := by simp [mul_comm]
      have hHB : heavyB.card * L ≤
          2 * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j)) := by
        calc
          heavyB.card * L = ∑ _a ∈ heavyB, L := by simp
          _ ≤ ∑ a ∈ heavyB, hammingNorm (cutB a) :=
            Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2
          _ ≤ ∑ a ∈ heavyB, 2 * hammingNorm (fun j ↦ bluePart e (a, j)) :=
            Finset.sum_le_sum fun a _ ↦ hcut_wt a
          _ = 2 * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j)) :=
            (Finset.mul_sum _ _ _).symm
      calc
        Qheavy.card * L ≤ (w * heavyB.card) * L := Nat.mul_le_mul_right L hQh_card
        _ = w * (heavyB.card * L) := by ring
        _ ≤ w * (2 * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j))) :=
          Nat.mul_le_mul_left w hHB
        _ = 2 * w * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j)) := by ring
    have hkerG := (cmdStage3Parity_eq_input_syndrome_of C coords e huOpt_vecMul).1
    have hlight_pt : ∀ q ∈ Qlight, L ≤
        2 * hammingNorm (fun j ↦ greyPart e (q, j)) +
          4 * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
            hammingNorm (fun j ↦ bluePart e (a, j)) := by
      intro q hq
      have hq_mem := Finset.mem_sdiff.mp hq
      have hpar_ne : xOpt q ≠ 0 := (Finset.mem_filter.mp hq_mem.1).2
      have hq_notH : q ∉ Qheavy := hq_mem.2
      let gq : GreyQubit Lx Lz → ZMod 2 :=
        fun j ↦ greyPart e (q, j) + (uOpt ᵥ* layerABG C coords) (q, j)
      have hsyn_gq : (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) =
          (greyLayerCode Lx Lz).hZ *ᵥ gq := by
        funext c
        change ((layerCode C coords).hZ *ᵥ e) (.grey (q, c)) +
          ((layerCode C coords).hZ *ᵥ mkThree rB 0 0) (.grey (q, c)) = _
        rw [layerHZ_mulVec_grey, layerHZ_mulVec_grey]
        have hG0 : (fun j ↦ greyPart (mkThree rB (0 : Q × GreyQubit Lx Lz → ZMod 2)
            (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (q, j)) = 0 := rfl
        rw [bluePart_mkThree, hG0, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
        have hbr := congrFun (layerHZ_G_mulVec_vecMul_ABG C coords uOpt) (q, c)
        have hbd : blockDiag (α := Q) (greyLayerCode Lx Lz).hZ *ᵥ (uOpt ᵥ* layerABG C coords) =
            fun p ↦ ((greyLayerCode Lx Lz).hZ *ᵥ
              fun j ↦ (uOpt ᵥ* layerABG C coords) (p.1, j)) p.2 :=
          funext fun ⟨q', c'⟩ ↦ blockDiag_mulVec_apply _ _ q' c'
        have hbu : uOpt ᵥ* blockDiag (α := rowX) (blueLayerCode Lx Ly).hX = bluePart e + rB := by
          funext ⟨a, j⟩
          rw [vecMul_blockDiag_apply]
          exact congrFun (huOpt_vecMul a) j
        rw [hbd, hbu, Matrix.mulVec_add, Pi.add_apply] at hbr
        dsimp only at hbr
        have hgq_add : (greyLayerCode Lx Lz).hZ *ᵥ gq =
            ((greyLayerCode Lx Lz).hZ *ᵥ fun j ↦ greyPart e (q, j)) +
              ((greyLayerCode Lx Lz).hZ *ᵥ fun j ↦ (uOpt ᵥ* layerABG C coords) (q, j)) :=
          Matrix.mulVec_add _ _ _
        rw [hgq_add, Pi.add_apply, hbr]
        ring
      have hrG_le : hammingNorm (fun j ↦ rG (q, j)) ≤ hammingNorm gq := by
        simpa [rG, cmdStage2Grey_apply, hsyn_gq] using hammingNorm_mwpmGrey_le Lx Lz gq
      have hdistG : Lx + 1 ≤ hammingNorm (gq + fun j ↦ rG (q, j)) :=
        greyLayerCode_logicalX_weight_ge (hkerG q) hpar_ne
      have habg_le : hammingNorm (fun j ↦ (uOpt ᵥ* layerABG C coords) (q, j)) ≤
          2 * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
            hammingNorm (fun j ↦ bluePart e (a, j)) := by
        have hsum_inl : hammingNorm (fun j ↦ (uOpt ᵥ* layerABG C coords) (q, j)) =
            ∑ x : Fin (Lx + 1), ∑ z : Fin (Lz + 1),
              if (uOpt ᵥ* layerABG C coords) (q, .inl (x, z)) ≠ 0 then 1 else 0 := by
          rw [hammingNorm, Finset.card_filter, Fintype.sum_sum_type]
          have h0 : ∑ p : Fin Lx × Fin Lz,
              (if (uOpt ᵥ* layerABG C coords) (q, .inr p) ≠ 0 then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by simp [vecMul_layerABG_inr]
          rw [h0, add_zero, Fintype.sum_prod_type]
        have hper_x : ∀ x : Fin (Lx + 1),
            (∑ z : Fin (Lz + 1),
              if (uOpt ᵥ* layerABG C coords) (q, .inl (x, z)) ≠ 0 then 1 else 0) ≤
            ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
              if uOpt (a, (x, coords.yGrey q)) ≠ 0 then 1 else 0 := by
          intro x
          let f : rowX → Fin (Lz + 1) := coords.zBlue
          have hsub_z : (Finset.univ.filter fun z : Fin (Lz + 1) ↦
              (uOpt ᵥ* layerABG C coords) (q, .inl (x, z)) ≠ 0) ⊆
              (Finset.univ.filter fun a : rowX ↦
                C.hX a q ≠ 0 ∧ a ∉ heavyB ∧ uOpt (a, (x, coords.yGrey q)) ≠ 0).image f := by
            intro z hz
            have hne := (Finset.mem_filter.mp hz).2
            rw [vecMul_layerABG_inl] at hne
            have hex : ∃ a : rowX,
                (if z = coords.zBlue a then uOpt (a, (x, coords.yGrey q)) * C.hX a q
                  else 0) ≠ 0 := by
              by_contra hno; push Not at hno
              exact hne (Finset.sum_eq_zero fun a _ ↦ hno a)
            obtain ⟨a, ha⟩ := hex
            have hza : z = coords.zBlue a := by by_contra h; simp [h] at ha
            have hmul : uOpt (a, (x, coords.yGrey q)) * C.hX a q ≠ 0 := by simpa [hza] using ha
            have hu_ne : uOpt (a, (x, coords.yGrey q)) ≠ 0 := left_ne_zero_of_mul hmul
            have hx_ne : C.hX a q ≠ 0 := right_ne_zero_of_mul hmul
            have ha_notH : a ∉ heavyB := fun haH ↦
              hq_notH (Finset.mem_biUnion.mpr ⟨a, haH,
                Finset.mem_filter.mpr ⟨Finset.mem_univ q, hx_ne⟩⟩)
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
              hx_ne, ha_notH, hu_ne⟩, hza.symm⟩
          have hcard1 := le_trans (Finset.card_le_card hsub_z) Finset.card_image_le
          rw [Finset.card_filter] at hcard1
          calc
            (∑ z : Fin (Lz + 1),
                if (uOpt ᵥ* layerABG C coords) (q, .inl (x, z)) ≠ 0 then 1 else 0)
              ≤ (Finset.univ.filter fun a : rowX ↦
                  C.hX a q ≠ 0 ∧ a ∉ heavyB ∧ uOpt (a, (x, coords.yGrey q)) ≠ 0).card := hcard1
            _ = ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                  if uOpt (a, (x, coords.yGrey q)) ≠ 0 then 1 else 0 := by
                rw [Finset.card_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                by_cases h1 : C.hX a q ≠ 0 ∧ a ∉ heavyB
                · simp [h1]
                · have h2 : ¬ (C.hX a q ≠ 0 ∧ a ∉ heavyB ∧ uOpt (a, (x, coords.yGrey q)) ≠ 0) :=
                    fun h ↦ h1 ⟨h.1, h.2.1⟩
                  simp [h1, h2]
        rw [hsum_inl]
        calc
          (∑ x : Fin (Lx + 1), ∑ z : Fin (Lz + 1),
              if (uOpt ᵥ* layerABG C coords) (q, .inl (x, z)) ≠ 0 then 1 else 0)
            ≤ ∑ x : Fin (Lx + 1),
                ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                  if uOpt (a, (x, coords.yGrey q)) ≠ 0 then 1 else 0 :=
              Finset.sum_le_sum fun x _ ↦ hper_x x
          _ = ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                (Finset.univ.filter fun x : Fin (Lx + 1) ↦
                  uOpt (a, (x, coords.yGrey q)) ≠ 0).card := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ _).symm
          _ ≤ ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                2 * hammingNorm (fun j ↦ bluePart e (a, j)) :=
              Finset.sum_le_sum fun a ha ↦
                huOpt_light a (Finset.mem_filter.mp ha).2.2 (coords.yGrey q)
          _ = 2 * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                hammingNorm (fun j ↦ bluePart e (a, j)) := (Finset.mul_sum _ _ _).symm
      have hgq_le : hammingNorm gq ≤
          hammingNorm (fun j ↦ greyPart e (q, j)) +
            hammingNorm (fun j ↦ (uOpt ᵥ* layerABG C coords) (q, j)) :=
        hammingNorm_add_le_add _ _
      have htri := hammingNorm_add_le_add gq (fun j ↦ rG (q, j))
      have hL_le : L ≤ Lx + 1 := min_le_left _ _
      omega
    have hlight_bound : Qlight.card * L ≤
        2 * hammingNorm (greyPart e) +
          4 * w * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ a ∉ heavyB),
            hammingNorm (fun j ↦ bluePart e (a, j)) := by
      calc
        Qlight.card * L = ∑ _q ∈ Qlight, L := by simp
        _ ≤ ∑ q ∈ Qlight, (2 * hammingNorm (fun j ↦ greyPart e (q, j)) +
              4 * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                hammingNorm (fun j ↦ bluePart e (a, j))) :=
            Finset.sum_le_sum hlight_pt
        _ = 2 * (∑ q ∈ Qlight, hammingNorm (fun j ↦ greyPart e (q, j))) +
              4 * (∑ q ∈ Qlight,
                ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                  hammingNorm (fun j ↦ bluePart e (a, j))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * hammingNorm (greyPart e) +
              4 * (w * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ a ∉ heavyB),
                hammingNorm (fun j ↦ bluePart e (a, j))) := by
            refine Nat.add_le_add ?_ ?_
            · rw [hammingNorm_prod_eq_sum]
              exact Nat.mul_le_mul_left 2
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
            · refine Nat.mul_le_mul_left 4 ?_
              have hle_univ :
                  (∑ q ∈ Qlight,
                    ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ C.hX a q ≠ 0 ∧ a ∉ heavyB),
                      hammingNorm (fun j ↦ bluePart e (a, j))) ≤
                  ∑ q : Q, ∑ a : rowX,
                    if C.hX a q ≠ 0 ∧ a ∉ heavyB then hammingNorm (fun j ↦ bluePart e (a, j))
                    else 0 := by
                calc
                  _ = ∑ q ∈ Qlight, ∑ a : rowX,
                        if C.hX a q ≠ 0 ∧ a ∉ heavyB then hammingNorm (fun j ↦ bluePart e (a, j))
                        else 0 := Finset.sum_congr rfl fun q _ ↦ Finset.sum_filter _ _
                  _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                      Finset.sum_nonneg fun _ _ ↦ Nat.zero_le _
              refine le_trans hle_univ ?_
              rw [Finset.sum_comm]
              calc
                (∑ a : rowX, ∑ q : Q,
                    if C.hX a q ≠ 0 ∧ a ∉ heavyB then hammingNorm (fun j ↦ bluePart e (a, j))
                    else 0)
                  = ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ a ∉ heavyB),
                      hammingNorm (C.hX.row a) * hammingNorm (fun j ↦ bluePart e (a, j)) := by
                    rw [Finset.sum_filter]
                    refine Finset.sum_congr rfl fun a _ ↦ ?_
                    by_cases ha : a ∈ heavyB
                    · simp [ha]
                    · simp only [ha, not_false_eq_true, and_true, ↓reduceIte]
                      have hrow : hammingNorm (C.hX.row a) =
                          ∑ q : Q, if C.hX a q ≠ 0 then 1 else 0 := by
                        rw [hammingNorm, Finset.card_filter]; rfl
                      rw [hrow, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun q _ ↦ by
                        by_cases h : C.hX a q = 0 <;> simp [h]
                _ ≤ ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ a ∉ heavyB),
                      w * hammingNorm (fun j ↦ bluePart e (a, j)) :=
                    Finset.sum_le_sum fun a _ ↦ Nat.mul_le_mul_right _ (hwX a)
                _ = w * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ a ∉ heavyB),
                      hammingNorm (fun j ↦ bluePart e (a, j)) := (Finset.mul_sum _ _ _).symm
        _ = _ := by ring
    have hblue_split :
        (∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j))) +
          (∑ a ∈ Finset.univ.filter (fun a : rowX ↦ a ∉ heavyB),
            hammingNorm (fun j ↦ bluePart e (a, j))) = hammingNorm (bluePart e) := by
      rw [hammingNorm_prod_eq_sum]
      have hcompl : (Finset.univ.filter fun a : rowX ↦ a ∉ heavyB) = heavyBᶜ := by
        ext a; simp
      rw [hcompl]
      exact Finset.sum_add_sum_compl heavyB _
    have hcard_x : hammingNorm xOpt ≤ Qlight.card + Qheavy.card := by
      have hsub_x : (Finset.univ.filter fun q : Q ↦ xOpt q ≠ 0) ⊆ Qlight ∪ Qheavy := by
        intro q hq
        by_cases hh : q ∈ Qheavy
        · exact Finset.mem_union_right _ hh
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hh⟩)
      exact le_trans (Finset.card_le_card hsub_x) (Finset.card_union_le _ _)
    have htotal : hammingNorm xOpt * L ≤ 4 * max 1 w * hammingNorm e := by
      have h1 : hammingNorm xOpt * L ≤ Qlight.card * L + Qheavy.card * L := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right L hcard_x
      have h2 : Qlight.card * L + Qheavy.card * L ≤
          2 * hammingNorm (greyPart e) + 4 * w * hammingNorm (bluePart e) := by
        have hstep := Nat.add_le_add hlight_bound hheavy_bound
        have hw_le : 2 * w * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j)) ≤
            4 * w * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j)) :=
          Nat.mul_le_mul_right _ (by omega)
        have hcomb : 4 * w * ∑ a ∈ Finset.univ.filter (fun a : rowX ↦ a ∉ heavyB),
            hammingNorm (fun j ↦ bluePart e (a, j)) +
            4 * w * ∑ a ∈ heavyB, hammingNorm (fun j ↦ bluePart e (a, j)) =
            4 * w * hammingNorm (bluePart e) := by
          rw [← Nat.mul_add, add_comm, hblue_split]
        omega
      have hM1 : 2 ≤ 4 * max 1 w := by
        have : 1 ≤ max 1 w := le_max_left _ _; omega
      have hMw : 4 * w ≤ 4 * max 1 w := Nat.mul_le_mul_left 4 (le_max_right _ _)
      have h3 : 2 * hammingNorm (greyPart e) + 4 * w * hammingNorm (bluePart e) ≤
          4 * max 1 w * hammingNorm e := by
        rw [hammingNorm_three_eq']
        have hmul : 4 * max 1 w * (hammingNorm (bluePart e) + hammingNorm (greyPart e) +
            hammingNorm (redPart e)) =
            4 * max 1 w * hammingNorm (greyPart e) + 4 * max 1 w * hammingNorm (bluePart e) +
              4 * max 1 w * hammingNorm (redPart e) := by ring
        have ha1 := Nat.mul_le_mul_right (hammingNorm (greyPart e)) hM1
        have ha2 := Nat.mul_le_mul_right (hammingNorm (bluePart e)) hMw
        omega
      exact le_trans h1 (le_trans h2 h3)
    have hLpos : 0 < L := lt_min (Nat.succ_pos Lx) (Nat.succ_pos Ly)
    have hstrict : hammingNorm xOpt * L < d_in * L := by
      have h4pos : 0 < 4 * max 1 w := by have : 1 ≤ max 1 w := le_max_left _ _; omega
      have h1 : 4 * max 1 w * hammingNorm e < 4 * max 1 w * d_cmd :=
        Nat.mul_lt_mul_of_pos_left he_lt h4pos
      have h2 : hammingNorm xOpt * L < L * d_in := lt_of_le_of_lt htotal (lt_of_lt_of_le h1 hd)
      rwa [mul_comm L d_in] at h2
    exact Nat.lt_of_mul_lt_mul_right hstrict
  exact hdist xOpt hxOpt_lt

end Distance

/-! ### 3. Exact $X \leftrightarrow Z$ Duality Transport and Full Pauli Decoder (Lemmas 1 & 2) -/

section FullPauli

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
  {Lx Ly Lz : ℕ}

private lemma dual_hZ_mulVec (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (eZ : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) (i : LayerZCheck rowZ Q rowX Lz Ly Lx) :
    ((layerCode C.swapXZ coords.dual).hZ *ᵥ (eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz)) i =
      ((layerCode C coords).hX *ᵥ eZ) (dualZToXEquiv rowX Q rowZ Lx Ly Lz i) := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hterm : ∀ j, (layerCode C.swapXZ coords.dual).hZ i j *
      (eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz) j =
      (layerCode C coords).hX (dualZToXEquiv rowX Q rowZ Lx Ly Lz i)
        (dualQubitEquiv rowX Q rowZ Lx Ly Lz j) *
        eZ (dualQubitEquiv rowX Q rowZ Lx Ly Lz j) := fun j ↦ by
    rw [layerCode_dual_hZ_eq]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (dualQubitEquiv rowX Q rowZ Lx Ly Lz)
    (fun j ↦ (layerCode C coords).hX (dualZToXEquiv rowX Q rowZ Lx Ly Lz i) j * eZ j)

private lemma dual_mem_generatedBy_hX_iff (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (eZ : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz ∈ (layerCode C.swapXZ coords.dual).hX.generatedBy ↔
      eZ ∈ (layerCode C coords).hZ.generatedBy := by
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u ∘ (dualXToZEquiv rowX Q rowZ Lx Ly Lz).symm, funext fun j ↦ ?_⟩
    have hj := congrFun hu ((dualQubitEquiv rowX Q rowZ Lx Ly Lz).symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hj
    rw [← hj, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct]
    rw [← Equiv.sum_comp (dualXToZEquiv rowX Q rowZ Lx Ly Lz)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [layerCode_dual_hX_eq, Equiv.apply_symm_apply]
  · rintro ⟨v, hv⟩
    refine ⟨v ∘ dualXToZEquiv rowX Q rowZ Lx Ly Lz, funext fun j ↦ ?_⟩
    have hj := congrFun hv (dualQubitEquiv rowX Q rowZ Lx Ly Lz j)
    simp only [Function.comp_apply]
    rw [← hj, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct]
    rw [← Equiv.sum_comp (dualXToZEquiv rowX Q rowZ Lx Ly Lz)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [layerCode_dual_hX_eq]; rfl

/-- Algorithm 1 for $Z$-type errors on `layerCode C coords`, constructed via exact
$X \leftrightarrow Z$ self-duality from `cmdXDecoder C.swapXZ coords.dual qtcdZ`. -/
noncomputable def cmdZDecoder (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcdZ : CSSXDecoder C.swapXZ) :
    CSSXDecoder (layerCode C coords).swapXZ where
  decode s :=
    (cmdXDecoder C.swapXZ coords.dual qtcdZ).decode
      (s ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz) ∘
        (dualQubitEquiv rowX Q rowZ Lx Ly Lz).symm
  decode_zero := by
    have h0 : ((0 : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2) ∘
        dualZToXEquiv rowX Q rowZ Lx Ly Lz) = 0 := rfl
    rw [h0, (cmdXDecoder C.swapXZ coords.dual qtcdZ).decode_zero]; rfl
  syndrome_decode := by
    intro eZ
    rw [CSSCode.hZ_swapXZ]
    ext idx
    have hdual := (cmdXDecoder C.swapXZ coords.dual qtcdZ).syndrome_decode
      (eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz)
    have hsyn : (layerCode C.swapXZ coords.dual).hZ *ᵥ
        (eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz) =
        ((layerCode C coords).hX *ᵥ eZ) ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz :=
      funext (dual_hZ_mulVec C coords eZ)
    rw [hsyn] at hdual
    have hcomp :
        (((cmdXDecoder C.swapXZ coords.dual qtcdZ).decode
          (((layerCode C coords).hX *ᵥ eZ) ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz) ∘
            (dualQubitEquiv rowX Q rowZ Lx Ly Lz).symm) ∘
            dualQubitEquiv rowX Q rowZ Lx Ly Lz) =
        (cmdXDecoder C.swapXZ coords.dual qtcdZ).decode
          (((layerCode C coords).hX *ᵥ eZ) ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz) := by
      funext j; simp
    have h1 := dual_hZ_mulVec C coords
      ((cmdXDecoder C.swapXZ coords.dual qtcdZ).decode
        (((layerCode C coords).hX *ᵥ eZ) ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz) ∘
          (dualQubitEquiv rowX Q rowZ Lx Ly Lz).symm)
      ((dualZToXEquiv rowX Q rowZ Lx Ly Lz).symm idx)
    rw [hcomp, hdual, Equiv.apply_symm_apply] at h1
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using h1.symm

/-- Full Pauli Concatenated Matching Decoder (Algorithm 1) for `layerCode C coords`. -/
noncomputable def cmdPauliDecoder (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSPauliDecoder C) :
    CSSPauliDecoder (layerCode C coords) where
  xDec := cmdXDecoder C coords qtcd.xDec
  zDec := cmdZDecoder C coords qtcd.zDec

private lemma cmdZDecoder_decodes_iff (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcdZ : CSSXDecoder C.swapXZ)
    (eZ : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    (cmdZDecoder C coords qtcdZ).Decodes eZ ↔
      (cmdXDecoder C.swapXZ coords.dual qtcdZ).Decodes
        (eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz) := by
  simp only [CSSXDecoder.decodes_iff, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ, cmdZDecoder]
  rw [← dual_mem_generatedBy_hX_iff C coords]
  have hsyn : (layerCode C.swapXZ coords.dual).hZ *ᵥ
      (eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz) =
      ((layerCode C coords).hX *ᵥ eZ) ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz :=
    funext (dual_hZ_mulVec C coords eZ)
  rw [hsyn]
  have heq : (eZ + (cmdXDecoder C.swapXZ coords.dual qtcdZ).decode
      (((layerCode C coords).hX *ᵥ eZ) ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz) ∘
        (dualQubitEquiv rowX Q rowZ Lx Ly Lz).symm) ∘
      dualQubitEquiv rowX Q rowZ Lx Ly Lz =
      eZ ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz +
      (cmdXDecoder C.swapXZ coords.dual qtcdZ).decode
        (((layerCode C coords).hX *ᵥ eZ) ∘ dualZToXEquiv rowX Q rowZ Lx Ly Lz) := by
    funext j; simp
  rw [heq]

private lemma sum_map_comp {α β : Type*} (e : α → β) (l : List (β → ZMod 2)) :
    (l.map (· ∘ e)).sum = l.sum ∘ e := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
    rfl

/-- **Quantitative Lemma 1 (Full Pauli energy-barrier preservation)** (`arXiv:2510.09218`,
Lemma 1): if `qtcd` achieves `(max 1 w * s₀)`-local energy barrier `m_in` on an input CSS code `C`
of check weight `≤ w` and qubit degree `≤ w'`, then Algorithm 1 (`cmdPauliDecoder`) achieves
`s₀`-local Pauli energy barrier `m` on `layerCode C coords` whenever
`max 1 (max w' (w * w' / 2)) * m ≤ m_in`. -/
theorem cmdPauliDecoder_energyBarrier (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSPauliDecoder C)
    {w w' s₀ m m_in : ℕ}
    (hwX : ∀ a : rowX, hammingNorm (C.hX.row a) ≤ w)
    (hwZ : ∀ b : rowZ, hammingNorm (C.hZ.row b) ≤ w)
    (hdX : ∀ q : Q, hammingNorm (C.hX.col q) ≤ w')
    (hdZ : ∀ q : Q, hammingNorm (C.hZ.col q) ≤ w')
    (hX_in : qtcd.xDec.HasEnergyBarrier (max 1 w * s₀) m_in)
    (hZ_in : qtcd.zDec.HasEnergyBarrier (max 1 w * s₀) m_in)
    (hm : max 1 (max w' (w * w' / 2)) * m ≤ m_in) :
    (cmdPauliDecoder C coords qtcd).HasEnergyBarrier s₀ m := by
  refine CSSPauliDecoder.hasEnergyBarrier_of_xz
    (cmdXDecoder_energyBarrier C coords qtcd.xDec hwX hdZ hX_in hm) ?_
  intro steps hloc hpen
  change (cmdZDecoder C coords qtcd.zDec).Decodes steps.sum
  rw [cmdZDecoder_decodes_iff]
  let dSteps : List (LayerQubit rowZ Q rowX Lz Ly Lx → ZMod 2) :=
    steps.map (· ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz)
  have hsum_d : steps.sum ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz = dSteps.sum :=
    (sum_map_comp (dualQubitEquiv rowX Q rowZ Lx Ly Lz) steps).symm
  rw [hsum_d]
  have hbarZ := cmdXDecoder_energyBarrier C.swapXZ coords.dual qtcd.zDec
    (by simpa [CSSCode.hX_swapXZ] using hwZ)
    (by simpa [CSSCode.hZ_swapXZ] using hdX) hZ_in hm
  refine hbarZ dSteps ?_ ?_
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [hammingNorm_comp_equiv]
    exact hloc q hq
  · intro j hj
    rw [List.length_map] at hj
    have hpart : xPartialSum dSteps j =
        xPartialSum steps j ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz := by
      simp only [xPartialSum_eq_take_sum, dSteps]
      rw [← List.map_take]
      exact sum_map_comp (dualQubitEquiv rowX Q rowZ Lx Ly Lz) (steps.take j)
    rw [hpart, xEnergyPenalty_eq]
    have hsyn : (layerCode C.swapXZ coords.dual).hZ *ᵥ
        (xPartialSum steps j ∘ dualQubitEquiv rowX Q rowZ Lx Ly Lz) =
        ((layerCode C coords).hX *ᵥ xPartialSum steps j) ∘
          dualZToXEquiv rowX Q rowZ Lx Ly Lz :=
      funext (dual_hZ_mulVec C coords _)
    rw [hsyn, hammingNorm_comp_equiv]
    simpa [xEnergyPenalty_eq, CSSCode.hZ_swapXZ] using hpen j hj

/-- **Quantitative Lemma 2 (Full Pauli decoder distance)** (`arXiv:2510.09218`, Appendix B):
if `qtcd` has $X$- and $Z$-decoder distance `d_in` on an input CSS code `C` of check weight `≤ w`,
then Algorithm 1 (`cmdPauliDecoder`) achieves Pauli decoder distance `d_cmd` on `layerCode C coords`
whenever `4 * max 1 w * d_cmd ≤ min (min (Lx + 1) (Ly + 1)) (Lz + 1) * d_in`. -/
theorem cmdPauliDecoder_distance (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSPauliDecoder C)
    {w d_in d_cmd : ℕ}
    (hwX : ∀ a : rowX, hammingNorm (C.hX.row a) ≤ w)
    (hwZ : ∀ b : rowZ, hammingNorm (C.hZ.row b) ≤ w)
    (hX_dist : qtcd.xDec.HasDistance d_in)
    (hZ_dist : qtcd.zDec.HasDistance d_in)
    (hd : 4 * max 1 w * d_cmd ≤ min (min (Lx + 1) (Ly + 1)) (Lz + 1) * d_in) :
    (cmdPauliDecoder C coords qtcd).HasDistance d_cmd := by
  have hdXY : 4 * max 1 w * d_cmd ≤ min (Lx + 1) (Ly + 1) * d_in :=
    le_trans hd (Nat.mul_le_mul_right d_in (min_le_left _ _))
  have hdZY : 4 * max 1 w * d_cmd ≤ min (Lz + 1) (Ly + 1) * d_in := by
    have hmin : min (min (Lx + 1) (Ly + 1)) (Lz + 1) ≤ min (Lz + 1) (Ly + 1) :=
      le_min (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    exact le_trans hd (Nat.mul_le_mul_right d_in hmin)
  refine CSSPauliDecoder.hasDistance_of_xz
    (cmdXDecoder_distance C coords qtcd.xDec hwX hX_dist hdXY) ?_
  intro eZ heZ
  change (cmdZDecoder C coords qtcd.zDec).Decodes eZ
  rw [cmdZDecoder_decodes_iff]
  have hdistZ := cmdXDecoder_distance C.swapXZ coords.dual qtcd.zDec
    (by simpa [CSSCode.hX_swapXZ] using hwZ) hZ_dist hdZY
  exact hdistZ _ (by rwa [hammingNorm_comp_equiv])

end FullPauli

end Papers.arxiv_2510_09218
