module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticOneWayBlockRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Weight-Isolation, Block-Compression, and Stage Composition Helpers

This module provides reusable building blocks for the two-round `CL^{NP}_{2-round}` algorithms in
`OracleCatalyticSAT.lean` (Unique-SAT Lemma & `thm:fsat`) and `OracleCatalyticDerand.lean`
(`BPP`, `MA`, `coMA`, `ZPP^{NP[1]} ⊆ CL^{NP}_{2-round}`):

* Fixed-width little-endian weight encoding (`encFixed`, `decFixed`, `blockWeightAt`, `weightSum`),
  its polynomial-time computability, and the isolation-vs-threshold reconstruction lemma
  `minWeight_iso_or_threshold`.
* Exact two-command `BlockOpCmd` slice compression and reverse-order restoration invariants
  (`compressSlice_spec`, `restoreSlice_spec`) preserving arbitrary compressed prefixes and
  tolerating arbitrary scratch data written in the freed trailing region, plus bit-range overwrite
  (`overwriteRange_spec`) and logspace `encBlockCmd` constructors.
* Modular stage composition (`idStageTM`, `liftLogSpaceStage`, `padCatalyticTM`, `stageFrom3`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Fixed-Width Little-Endian Encoding and Isolation-vs-Threshold Lemma -/

section WeightIsolation

/-- Fixed-width `B`-bit little-endian binary encoding of `v : ℕ`. -/
@[expose] def encFixed (B v : ℕ) : List Bool :=
  (List.range B).map (Nat.testBit v)

theorem encFixed_eq (B v : ℕ) : encFixed B v = (List.range B).map (Nat.testBit v) := rfl

/-- Little-endian binary decoding of a bit list. -/
@[expose] def decFixed : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * decFixed l

theorem decFixed_nil : decFixed [] = 0 := rfl

theorem decFixed_cons (b : Bool) (l : List Bool) :
    decFixed (b :: l) = (if b then 1 else 0) + 2 * decFixed l := rfl

theorem length_encFixed (B v : ℕ) : (encFixed B v).length = B := by
  simp [encFixed]

theorem decFixed_lt (l : List Bool) : decFixed l < 2 ^ l.length := by
  induction l with
  | nil => simp [decFixed]
  | cons b l ih =>
    simp only [decFixed, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem decFixed_encFixed {B v : ℕ} (hv : v < 2 ^ B) : decFixed (encFixed B v) = v := by
  induction B generalizing v with
  | zero => simp [encFixed, decFixed]; omega
  | succ B ih =>
    have hcons : encFixed (B + 1) v = Nat.testBit v 0 :: encFixed B (v / 2) := by
      unfold encFixed
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [Nat.testBit_succ]
    rw [hcons, decFixed, ih (by rw [pow_succ] at hv; omega)]
    have h0 : (if Nat.testBit v 0 then 1 else 0) = v % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
    omega

theorem encFixed_decFixed (l : List Bool) : encFixed l.length (decFixed l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hcons : encFixed (l.length + 1) (decFixed (b :: l)) =
        Nat.testBit (decFixed (b :: l)) 0 :: encFixed l.length (decFixed (b :: l) / 2) := by
      unfold encFixed
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [Nat.testBit_succ]
    rw [List.length_cons, hcons]
    have h0 : Nat.testBit (decFixed (b :: l)) 0 = b := by
      rw [decFixed, Nat.testBit_zero]; cases b <;> simp
    have hd : decFixed (b :: l) / 2 = decFixed l := by
      rw [decFixed]
      cases b
      · simp
      · simp; omega
    rw [h0, hd, ih]

theorem decFixed_eq_binaryValue_reverse (l : List Bool) :
    decFixed l = Cslib.BitString.binaryValue l.reverse := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [decFixed, List.reverse_cons, Cslib.BitString.binaryValue_snoc, ih]
    cases b <;> simp [Nat.add_comm]

private theorem bits_cons_div (v : ℕ) (hv : v ≠ 0) :
    v.bits = Nat.testBit v 0 :: (v / 2).bits := by
  rcases Nat.even_or_odd' v with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by omega
    rw [show 2 * m = Nat.bit false m from by simp [Nat.bit], Nat.bits_append_bit _ _ (by simp [hm])]
    simp [Nat.testBit_zero]
  · rw [show 2 * m + 1 = Nat.bit true m from by simp [Nat.bit], Nat.bits_append_bit _ _ (by simp)]
    simp [Nat.testBit_zero, show (2 * m + 1) / 2 = m by omega]

theorem encFixed_eq_take_append_replicate (B v : ℕ) :
    encFixed B v = (Nat.bits v).take B ++ List.replicate (B - (Nat.bits v).length) false := by
  induction B generalizing v with
  | zero => simp [encFixed]
  | succ B ih =>
    have hcons : encFixed (B + 1) v = Nat.testBit v 0 :: encFixed B (v / 2) := by
      unfold encFixed
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [Nat.testBit_succ]
    rw [hcons, ih (v / 2)]
    by_cases hv : v = 0
    · subst hv; simp [List.replicate_succ]
    · rw [bits_cons_div v hv, List.take_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.cons_append]

/-- Weight of coordinate `j` in a packed weight table `W` with `B`-bit entries. -/
@[expose] def blockWeightAt (B : ℕ) (W : List Bool) (j : ℕ) : ℕ :=
  decFixed ((W.drop (j * B)).take B)

theorem blockWeightAt_eq (B : ℕ) (W : List Bool) (j : ℕ) :
    blockWeightAt B W j = decFixed ((W.drop (j * B)).take B) := rfl

theorem blockWeightAt_lt (B : ℕ) (W : List Bool) (j : ℕ) : blockWeightAt B W j < 2 ^ B := by
  unfold blockWeightAt
  refine (decFixed_lt _).trans_le (Nat.pow_le_pow_right two_pos ?_)
  exact List.length_take_le B _

/-- Sum of weights `blockWeightAt B W j` over coordinates `j < m` with `y[j] = true`. -/
@[expose] def weightSum (m B : ℕ) (W y : List Bool) : ℕ :=
  ((List.range m).filter fun j => y.getD j false).foldl (fun acc j => acc + blockWeightAt B W j) 0

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem weightSum_eq_sum (m B : ℕ) (W y : List Bool) :
    weightSum m B W y =
      ∑ j ∈ Finset.range m, if y.getD j false then blockWeightAt B W j else 0 := by
  unfold weightSum
  rw [foldl_add_eq_sum, Nat.zero_add]
  have haux : ∀ k : ℕ, (((List.range k).filter fun j => y.getD j false).map
      (blockWeightAt B W)).sum =
      ∑ j ∈ Finset.range k, if y.getD j false then blockWeightAt B W j else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      by_cases hk : y.getD k false = true
      · simp only [List.filter_cons, List.filter_nil, hk, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
      · have hkf : y.getD k false = false := Bool.eq_false_iff.mpr hk
        simp only [List.filter_cons, List.filter_nil, hkf, Bool.false_eq_true, ↓reduceIte,
          List.map_nil, List.sum_nil]
  exact haux m

theorem weightSum_le (m B : ℕ) (W y : List Bool) : weightSum m B W y ≤ m * 2 ^ B := by
  rw [weightSum_eq_sum]
  calc ∑ j ∈ Finset.range m, (if y.getD j false then blockWeightAt B W j else 0)
      ≤ ∑ _j ∈ Finset.range m, 2 ^ B :=
        Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact (blockWeightAt_lt B W j).le
          · exact Nat.zero_le _
    _ = m * 2 ^ B := by simp

/-- Replace the `j`-th `B`-bit block of `W` by all zeros (`W^j` with `W^j(j) = 0`). -/
@[expose] def zeroBlockWeight (B j : ℕ) (W : List Bool) : List Bool :=
  W.take (j * B) ++ List.replicate B false ++ W.drop ((j + 1) * B)

theorem zeroBlockWeight_eq (B j : ℕ) (W : List Bool) :
    zeroBlockWeight B j W =
      W.take (j * B) ++ List.replicate B false ++ W.drop ((j + 1) * B) := rfl

theorem length_zeroBlockWeight {B j : ℕ} {W : List Bool} (h : (j + 1) * B ≤ W.length) :
    (zeroBlockWeight B j W).length = W.length := by
  unfold zeroBlockWeight
  simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop]
  have h2 : (j + 1) * B = j * B + B := by ring
  have h1 : j * B ≤ W.length := by omega
  omega

theorem decFixed_replicate_false (B : ℕ) : decFixed (List.replicate B false) = 0 := by
  induction B with
  | zero => rfl
  | succ B ih => simp [List.replicate_succ, decFixed, ih]

theorem blockWeightAt_zeroBlockWeight_eq {B j : ℕ} {W : List Bool} (h : (j + 1) * B ≤ W.length) :
    blockWeightAt B (zeroBlockWeight B j W) j = 0 := by
  unfold blockWeightAt zeroBlockWeight
  have hlen : (W.take (j * B)).length = j * B := by
    rw [List.length_take]; exact Nat.min_eq_left (by nlinarith)
  rw [List.append_assoc, List.drop_append, hlen, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by omega), List.nil_append,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  exact decFixed_replicate_false B

theorem blockWeightAt_zeroBlockWeight_ne {B j k : ℕ} {W : List Bool}
    (h : (j + 1) * B ≤ W.length) (hne : k ≠ j) :
    blockWeightAt B (zeroBlockWeight B j W) k = blockWeightAt B W k := by
  unfold blockWeightAt zeroBlockWeight
  congr 1
  have hlen1 : (W.take (j * B)).length = j * B := by
    rw [List.length_take]; exact Nat.min_eq_left (by nlinarith)
  have hlen12 : (W.take (j * B) ++ List.replicate B false).length = (j + 1) * B := by
    simp [hlen1]; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkb : (k + 1) * B ≤ j * B := Nat.mul_le_mul_right B (by omega)
    have hkb_eq : (k + 1) * B = k * B + B := by ring
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hlen1]; omega)]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · have hjk : (j + 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega)
    rw [List.drop_append, hlen12, List.drop_of_length_le (by omega), List.nil_append,
      List.drop_drop]
    congr 2; omega

theorem weightSum_zeroBlockWeight {m B j : ℕ} {W y : List Bool}
    (hj : j < m) (hW : (j + 1) * B ≤ W.length) :
    weightSum m B W y =
      weightSum m B (zeroBlockWeight B j W) y +
        if y.getD j false then blockWeightAt B W j else 0 := by
  rw [weightSum_eq_sum, weightSum_eq_sum]
  have hmem : j ∈ Finset.range m := Finset.mem_range.mpr hj
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have herase :
      ∑ k ∈ (Finset.range m).erase j, (if y.getD k false then blockWeightAt B W k else 0) =
      ∑ k ∈ (Finset.range m).erase j,
        (if y.getD k false then blockWeightAt B (zeroBlockWeight B j W) k else 0) :=
    Finset.sum_congr rfl fun k hk => by
      rw [blockWeightAt_zeroBlockWeight_ne hW (Finset.ne_of_mem_erase hk)]
  rw [herase, blockWeightAt_zeroBlockWeight_eq hW]
  split_ifs <;> omega

/-- **Isolation-vs-Threshold Reconstruction Lemma (`oracle.tex:260-262, 310`)**:
Given any nonempty predicate `P` on `m`-bit strings and any weight table `W` (`m * B ≤ W.length`):
let `wMin` be the minimum weight of a valid `m`-bit string under `W`.
1. If at `wMin` no coordinate `j < m` has both a `y[j] = true` and a `y[j] = false` min-weight
   solution, then the bitstring `y*` with `y*[j] = 1 ↔ ∃ min-weight y with y[j] = 1` is the
   **unique** min-weight solution (in particular, `P y*` holds!).
2. Otherwise, for ANY threshold coordinate `j < m` admitting both a `y[j] = true` and a
   `y[j] = false` min-weight solution, letting `w₀` (resp. `w₁`) be the minimum weight under
   `W^j = zeroBlockWeight B j W` among valid strings with `y[j] = true` (resp. `y[j] = false`):
   `w₁ = wMin`, `w₀ + blockWeightAt B W j = wMin`, and hence `blockWeightAt B W j = w₁ - w₀`. -/
theorem minWeight_iso_or_threshold {m B : ℕ} {W : List Bool} {P : List Bool → Prop}
    (hW : m * B ≤ W.length)
    (hne : ∃ y : List Bool, y.length = m ∧ P y) :
    ∃ wMin : ℕ,
      (∃ y, y.length = m ∧ P y ∧ weightSum m B W y = wMin) ∧
      (∀ y, y.length = m → P y → wMin ≤ weightSum m B W y) ∧
      ((∀ j < m, ¬ ((∃ y, y.length = m ∧ P y ∧ y.getD j false = true ∧ weightSum m B W y = wMin) ∧
          (∃ y, y.length = m ∧ P y ∧ y.getD j false = false ∧ weightSum m B W y = wMin))) →
        ∃ yStar : List Bool, yStar.length = m ∧ P yStar ∧ weightSum m B W yStar = wMin ∧
          (∀ j < m, yStar.getD j false = true ↔
            ∃ y, y.length = m ∧ P y ∧ y.getD j false = true ∧ weightSum m B W y = wMin) ∧
          (∀ y, y.length = m → P y → weightSum m B W y = wMin → y = yStar)) ∧
      (∀ j < m,
        (∃ y, y.length = m ∧ P y ∧ y.getD j false = true ∧ weightSum m B W y = wMin) →
        (∃ y, y.length = m ∧ P y ∧ y.getD j false = false ∧ weightSum m B W y = wMin) →
        ∃ w₀ w₁ : ℕ,
          (∃ y, y.length = m ∧ P y ∧ y.getD j false = true ∧
            weightSum m B (zeroBlockWeight B j W) y = w₀) ∧
          (∀ y, y.length = m → P y → y.getD j false = true →
            w₀ ≤ weightSum m B (zeroBlockWeight B j W) y) ∧
          (∃ y, y.length = m ∧ P y ∧ y.getD j false = false ∧
            weightSum m B (zeroBlockWeight B j W) y = w₁) ∧
          (∀ y, y.length = m → P y → y.getD j false = false →
            w₁ ≤ weightSum m B (zeroBlockWeight B j W) y) ∧
          w₁ = wMin ∧ w₀ + blockWeightAt B W j = wMin ∧ blockWeightAt B W j = w₁ - w₀) := by
  classical
  have hexW : ∃ w : ℕ, ∃ y, y.length = m ∧ P y ∧ weightSum m B W y = w := by
    obtain ⟨y, hy, hPy⟩ := hne
    exact ⟨weightSum m B W y, y, hy, hPy, rfl⟩
  let wMin := Nat.find hexW
  have hwMin_ex : ∃ y, y.length = m ∧ P y ∧ weightSum m B W y = wMin := Nat.find_spec hexW
  have hwMin_le : ∀ y, y.length = m → P y → wMin ≤ weightSum m B W y := fun y hy hPy =>
    Nat.find_min' hexW ⟨y, hy, hPy, rfl⟩
  refine ⟨wMin, hwMin_ex, hwMin_le, ?_, ?_⟩
  · intro hiso
    obtain ⟨y0, hy0, hPy0, hw0⟩ := hwMin_ex
    refine ⟨y0, hy0, hPy0, hw0, fun j hj => ?_, fun y hy hPy hwy => ?_⟩
    · constructor
      · intro hbj; exact ⟨y0, hy0, hPy0, hbj, hw0⟩
      · intro htr
        by_contra hfl
        have hbf : y0.getD j false = false := Bool.eq_false_iff.mpr hfl
        exact hiso j hj ⟨htr, y0, hy0, hPy0, hbf, hw0⟩
    · refine List.ext_getElem (hy.trans hy0.symm) fun j h1 h2 => ?_
      have hj : j < m := by omega
      have hget1 : y.getD j false = y[j]'h1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
      have hget2 : y0.getD j false = y0[j]'h2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
      by_contra hne_b
      cases hb1 : y[j]'h1 <;> cases hb2 : y0[j]'h2
      · exact hne_b (hb1.trans hb2.symm)
      · exact hiso j hj ⟨⟨y0, hy0, hPy0, hget2.trans hb2, hw0⟩,
          ⟨y, hy, hPy, hget1.trans hb1, hwy⟩⟩
      · exact hiso j hj ⟨⟨y, hy, hPy, hget1.trans hb1, hwy⟩,
          ⟨y0, hy0, hPy0, hget2.trans hb2, hw0⟩⟩
      · exact hne_b (hb1.trans hb2.symm)
  · intro j hj ⟨yt, hyt, hPyt, hbt, hwt⟩ ⟨yf, hyf, hPyf, hbf, hwf⟩
    have hWj : (j + 1) * B ≤ W.length := (Nat.mul_le_mul_right B (by omega)).trans hW
    have hwt_split := weightSum_zeroBlockWeight (W := W) (y := yt) hj hWj
    simp only [hbt, ↓reduceIte, hwt] at hwt_split
    have hwf_split := weightSum_zeroBlockWeight (W := W) (y := yf) hj hWj
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, add_zero, hwf] at hwf_split
    refine ⟨wMin - blockWeightAt B W j, wMin, ?_, ?_, ?_, ?_, rfl, by omega, by omega⟩
    · exact ⟨yt, hyt, hPyt, hbt, by omega⟩
    · intro y hy hPy hby
      have hs := weightSum_zeroBlockWeight (W := W) (y := y) hj hWj
      simp only [hby, ↓reduceIte] at hs
      have hge := hwMin_le y hy hPy
      omega
    · exact ⟨yf, hyf, hPyf, hbf, hwf_split.symm⟩
    · intro y hy hPy hby
      have hs := weightSum_zeroBlockWeight (W := W) (y := y) hj hWj
      simp only [hby, Bool.false_eq_true, ↓reduceIte, add_zero] at hs
      rw [← hs]
      exact hwMin_le y hy hPy

section PolyTimeWeights

attribute [local irreducible] ComputableInPolyTime

open ComputableInPolyTime

/-- Polynomial-time computability of `decFixed`. -/
theorem computableInPolyTime_decFixed {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List Bool} (hl : ComputableInPolyTime l encIn encBits) :
    ComputableInPolyTime (fun a => decFixed (l a)) encIn encNat := by
  have heq : (fun a => decFixed (l a)) = (Cslib.BitString.binaryValue ∘ List.reverse) ∘ l :=
    funext fun a => decFixed_eq_binaryValue_reverse (l a)
  rw [heq]
  exact (bitsBinaryValue.comp bitsReverse).comp hl

/-- Polynomial-time computability of `blockWeightAt`. -/
theorem computableInPolyTime_blockWeightAt {γ : Type} {encIn : γ ↪ List Bool}
    {B j : γ → ℕ} {W : γ → List Bool}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hW : ComputableInPolyTime W encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => blockWeightAt (B a) (W a) (j a)) encIn encNat := by
  have hmul : ComputableInPolyTime (fun a => j a * B a) encIn encUnary :=
    unary_mul' hj hB
  have hslice : ComputableInPolyTime (fun a => ((W a).drop (j a * B a)).take (B a)) encIn encBits :=
    bitsTakeWithInput (bitsDropWithInput hW hmul) hB
  exact computableInPolyTime_decFixed hslice

/-- Polynomial-time computability of `zeroBlockWeight`. -/
theorem computableInPolyTime_zeroBlockWeight {γ : Type} {encIn : γ ↪ List Bool}
    {B j : γ → ℕ} {W : γ → List Bool}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hW : ComputableInPolyTime W encIn encBits) :
    ComputableInPolyTime (fun a => zeroBlockWeight (B a) (j a) (W a)) encIn encBits := by
  have hjb : ComputableInPolyTime (fun a => j a * B a) encIn encUnary := unary_mul' hj hB
  have hj1b : ComputableInPolyTime (fun a => (j a + 1) * B a) encIn encUnary :=
    unary_mul' (unary_add' hj (const 1)) hB
  have h1 : ComputableInPolyTime (fun a => (W a).take (j a * B a)) encIn encBits :=
    bitsTakeWithInput hW hjb
  have h2 : ComputableInPolyTime (fun a => List.replicate (B a) false) encIn encBits :=
    (bitsReplicate false).comp hB
  have h3 : ComputableInPolyTime (fun a => (W a).drop ((j a + 1) * B a)) encIn encBits :=
    bitsDropWithInput hW hj1b
  exact bitsAppend (bitsAppend h1 h2) h3

private theorem length_encNat_add_le (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  rw [encNat_apply, encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len,
    Nat.size_eq_bits_len]
  refine Nat.size_le.mpr ?_
  have h1 : a < 2 ^ a.size := Nat.lt_size_self a
  have h2 : b < 2 ^ b.size := Nat.lt_size_self b
  have hp1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) :=
    Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hp2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) :=
    Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
  rw [pow_succ]; omega

/-- Polynomial-time computability of `weightSum`. -/
theorem computableInPolyTime_weightSum {γ : Type} {encIn : γ ↪ List Bool}
    {m B : γ → ℕ} {W y : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hB : ComputableInPolyTime B encIn encUnary)
    (hW : ComputableInPolyTime W encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => weightSum (m a) (B a) (W a) (y a)) encIn encNat := by
  let step : γ → ℕ × ℕ → ℕ × ℕ := fun a st =>
    (st.1 + 1, st.2 + if (y a).getD st.1 false then blockWeightAt (B a) (W a) st.1 else 0)
  have hiter_eq : ∀ a k, (step a)^[k] (0, 0) =
      (k, ∑ j ∈ Finset.range k, if (y a).getD j false then blockWeightAt (B a) (W a) j else 0) := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ]
  have hstep : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => step p.1 p.2)
      (encPair encIn (encPair encUnary encNat)) (encPair encUnary encNat) := by
    let encP := encPair encIn (encPair encUnary encNat)
    have hp1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.1) encP encIn := fst _ _
    have hpj : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.1) encP encUnary :=
      (fst encUnary encNat).comp (snd _ _)
    have hpacc : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2) encP encNat :=
      (snd encUnary encNat).comp (snd _ _)
    have hbit : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (y p.1).getD p.2.1 false)
        encP encBool := bitsGetDWithInput (hy.comp hp1) hpj false
    have hwt : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => blockWeightAt (B p.1) (W p.1) p.2.1)
        encP encNat :=
      computableInPolyTime_blockWeightAt (hB.comp hp1) (hW.comp hp1) hpj
    have hterm : ComputableInPolyTime
        (fun p : γ × (ℕ × ℕ) =>
          if (y p.1).getD p.2.1 false then blockWeightAt (B p.1) (W p.1) p.2.1 else 0)
        encP encNat := ite' hbit hwt (const 0)
    have hnextj : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.1 + 1) encP encUnary :=
      unary_add' hpj (const 1)
    have hnexta : ComputableInPolyTime
        (fun p : γ × (ℕ × ℕ) => p.2.2 +
          if (y p.1).getD p.2.1 false then blockWeightAt (B p.1) (W p.1) p.2.1 else 0)
        encP encNat := binary_add' hpacc hterm
    exact prod hnextj hnexta
  have hloop : ComputableInPolyTime (fun a => (step a)^[m a] (0, 0)) encIn
      (encPair encUnary encNat) := by
    refine iterateWithInput_of_bounded_growth hm (const (0, 0)) hstep
      (growth := fun a => B a + 4) ⟨hB.polyBounded.add (.const 4), fun a st => ?_⟩
    simp only [step, length_encPair, encUnary_apply, List.length_replicate]
    have hterm_len :
        (encNat (if (y a).getD st.1 false then blockWeightAt (B a) (W a) st.1 else 0)).length ≤
          B a := by
      split_ifs
      · rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (blockWeightAt_lt (B a) (W a) st.1)
      · simp [encNat_apply]
    have hadd := length_encNat_add_le st.2
      (if (y a).getD st.1 false then blockWeightAt (B a) (W a) st.1 else 0)
    omega
  have heq : (fun a => weightSum (m a) (B a) (W a) (y a)) =
      (fun p : ℕ × ℕ => p.2) ∘ (fun a => (step a)^[m a] (0, 0)) :=
    funext fun a => by simp [hiter_eq, weightSum_eq_sum]
  rw [heq]
  exact (snd encUnary encNat).comp hloop

end PolyTimeWeights

end WeightIsolation

/-! ### 2. Two-Op Block Compression, Reverse Restoration, and Logspace `encBlockCmd` -/

section BlockCompression

/-- First compression op: delete `B` bits starting at `prefLen + off`, shifting `tailLen` bits
left by `B` and padding with `B` zeros immediately after. -/
@[expose] def compressSliceCmd1 (prefLen off B tailLen : ℕ) : BlockOpCmd :=
  .delWindow (prefLen + off) tailLen (List.replicate B false)

theorem compressSliceCmd1_eq (prefLen off B tailLen : ℕ) :
    compressSliceCmd1 prefLen off B tailLen =
      .delWindow (prefLen + off) tailLen (List.replicate B false) := rfl

/-- Second compression op: insert `hdr` at `prefLen`, shifting `bodyLen` bits right by `hdr.length`
and overwriting the leading `hdr.length` zeros of the `B`-zero pad (leaving `Δ = B - hdr.length`
zeros at the tail). -/
@[expose] def compressSliceCmd2 (prefLen bodyLen : ℕ) (hdr : List Bool) : BlockOpCmd :=
  .insWindow prefLen bodyLen hdr

theorem compressSliceCmd2_eq (prefLen bodyLen : ℕ) (hdr : List Bool) :
    compressSliceCmd2 prefLen bodyLen hdr = .insWindow prefLen bodyLen hdr := rfl

/-- First reverse-restoration op: delete `hLen` header bits at `prefLen`, shifting `bodyLen` bits
left by `hLen` and placing `hLen` zeros before the trailing scratch region. -/
@[expose] def restoreSliceCmd1 (prefLen bodyLen hLen : ℕ) : BlockOpCmd :=
  .delWindow prefLen bodyLen (List.replicate hLen false)

theorem restoreSliceCmd1_eq (prefLen bodyLen hLen : ℕ) :
    restoreSliceCmd1 prefLen bodyLen hLen =
      .delWindow prefLen bodyLen (List.replicate hLen false) := rfl

/-- Second reverse-restoration op: insert the `B`-bit restored slice `wSlot` at `prefLen + off`,
shifting `tailLen` bits right by `B` and consuming `hLen` zeros plus `Δ` trailing scratch bits. -/
@[expose] def restoreSliceCmd2 (prefLen off tailLen : ℕ) (wSlot : List Bool) : BlockOpCmd :=
  .insWindow (prefLen + off) tailLen wSlot

theorem restoreSliceCmd2_eq (prefLen off tailLen : ℕ) (wSlot : List Bool) :
    restoreSliceCmd2 prefLen off tailLen wSlot = .insWindow (prefLen + off) tailLen wSlot := rfl

private theorem take_append_exact {α : Type*} (u v : List α) : (u ++ v).take u.length = u := by
  rw [List.take_append_of_le_length le_rfl, List.take_length]

private theorem drop_append_exact {α : Type*} (u v : List α) : (u ++ v).drop u.length = v := by
  rw [List.drop_append, Nat.sub_self, List.drop_zero, List.drop_length, List.nil_append]

/-- Exact invariant of two-op slice compression (`compressSliceCmd1` followed by
`compressSliceCmd2`): compresses `blk` of length `L` into `hdr ++ blkL ++ blkR` of length `L - Δ`
while appending `Δ` zero bits ahead of `trail`. -/
theorem compressSlice_spec {pref blk suf trail hdr : List Bool} {off B hLen Δ : ℕ}
    (hhdr : hdr.length = hLen) (hB : B = hLen + Δ) (hoff : off + B ≤ blk.length) :
    let tailLen := (blk.length - (off + B)) + suf.length
    let bodyLen := (blk.length - B) + suf.length
    let cblk := hdr ++ blk.take off ++ blk.drop (off + B)
    cblk.length + Δ = blk.length ∧
    applyBlockCmd (compressSliceCmd2 pref.length bodyLen hdr)
      (applyBlockCmd (compressSliceCmd1 pref.length off B tailLen) (pref ++ blk ++ suf ++ trail)) =
      pref ++ cblk ++ suf ++ (List.replicate Δ false ++ trail) := by
  intro tailLen bodyLen cblk
  set blkL := blk.take off
  set wSlot := (blk.drop off).take B
  set blkR := blk.drop (off + B)
  have hL : blkL.length = off := by simp [blkL, List.length_take]; omega
  have hW : wSlot.length = B := by simp [wSlot, List.length_take, List.length_drop]; omega
  have hR : blkR.length = blk.length - (off + B) := by simp [blkR, List.length_drop]
  have hblk_eq : blk = blkL ++ wSlot ++ blkR := by
    have h1 : blk = blk.take off ++ blk.drop off := (List.take_append_drop off blk).symm
    have h2 : blk.drop off = wSlot ++ blkR := by
      conv_lhs => rw [← List.take_append_drop B (blk.drop off)]
      rw [List.drop_drop]
    rw [h1, h2, List.append_assoc]
  have hcblk_len : cblk.length + Δ = blk.length := by
    simp [cblk, hhdr, List.length_take, List.length_drop]; omega
  refine ⟨hcblk_len, ?_⟩
  set z := pref ++ blk ++ suf ++ trail
  have hz_eq : z = (pref ++ blkL) ++ (wSlot ++ (blkR ++ suf) ++ trail) := by
    simp [z, hblk_eq, List.append_assoc]
  have hz_len : z.length = pref.length + blk.length + suf.length + trail.length := by
    simp [z, List.length_append]; omega
  have hcond1 : pref.length + off + tailLen + (List.replicate B false).length ≤ z.length := by
    simp only [tailLen, List.length_replicate, hz_len]; omega
  have h1 : applyBlockCmd (compressSliceCmd1 pref.length off B tailLen) z =
      pref ++ (blkL ++ blkR ++ suf) ++ (List.replicate B false ++ trail) := by
    unfold compressSliceCmd1; rw [applyBlockCmd_delWindow]
    rw [ite_eq_left hcond1]
    have ht1 : z.take (pref.length + off) = pref ++ blkL := by
      rw [hz_eq, ← hL, ← List.length_append, take_append_exact]
    have hd1 : (z.drop (pref.length + off + B)).take tailLen = blkR ++ suf := by
      have hz2 : z = ((pref ++ blkL) ++ wSlot) ++ ((blkR ++ suf) ++ trail) := by
        simp [hz_eq, List.append_assoc]
      have hlen1 : ((pref ++ blkL) ++ wSlot).length = pref.length + off + B := by
        simp [hL, hW]; omega
      have hlen2 : (blkR ++ suf).length = tailLen := by simp [tailLen, hR]
      rw [hz2, ← hlen1, drop_append_exact, ← hlen2, take_append_exact]
    have hd2 : z.drop (pref.length + off + tailLen + B) = trail := by
      have hz3 : z = ((pref ++ blkL ++ wSlot) ++ (blkR ++ suf)) ++ trail := by
        simp [hz_eq, List.append_assoc]
      have hlen3 : ((pref ++ blkL ++ wSlot) ++ (blkR ++ suf)).length =
          pref.length + off + tailLen + B := by
        simp [tailLen, hL, hW, hR]; omega
      rw [hz3, ← hlen3, drop_append_exact]
    simp only [List.length_replicate]
    rw [ht1, hd1, hd2]
    simp only [List.append_assoc]
  rw [h1]
  set z1 := pref ++ (blkL ++ blkR ++ suf) ++ (List.replicate B false ++ trail)
  have hbody_len : (blkL ++ blkR ++ suf).length = bodyLen := by
    simp [bodyLen, hL, hR]; omega
  have hcond2 : pref.length + bodyLen + hdr.length ≤ z1.length := by
    simp [z1, hhdr, hB, bodyLen, hL, hR]; omega
  unfold compressSliceCmd2; rw [applyBlockCmd_insWindow]
  rw [ite_eq_left hcond2]
  have ht2 : z1.take pref.length = pref := by
    rw [show z1 = pref ++ ((blkL ++ blkR ++ suf) ++ (List.replicate B false ++ trail)) by
      simp [z1, List.append_assoc], take_append_exact]
  have hd2a : (z1.drop pref.length).take bodyLen = blkL ++ blkR ++ suf := by
    rw [show z1 = pref ++ ((blkL ++ blkR ++ suf) ++ (List.replicate B false ++ trail)) by
      simp [z1, List.append_assoc], drop_append_exact, ← hbody_len, take_append_exact]
  have hd2b : z1.drop (pref.length + bodyLen + hdr.length) = List.replicate Δ false ++ trail := by
    have hz1' : z1 = (pref ++ (blkL ++ blkR ++ suf) ++ List.replicate hLen false) ++
        (List.replicate Δ false ++ trail) := by
      have hrep : List.replicate B false = List.replicate hLen false ++ List.replicate Δ false := by
        rw [hB, List.replicate_add]
      dsimp only [z1]
      rw [hrep]
      simp only [List.append_assoc]
    have hlen_p : (pref ++ (blkL ++ blkR ++ suf) ++ List.replicate hLen false).length =
        pref.length + bodyLen + hdr.length := by
      simp [hhdr, bodyLen, hL, hR]; omega
    rw [hz1', ← hlen_p, drop_append_exact]
  rw [ht2, hd2a, hd2b]
  simp only [cblk, blkL, blkR, List.append_assoc]

/-- Exact invariant of reverse-order two-op slice restoration (`restoreSliceCmd1` followed by
`restoreSliceCmd2`): given ANY trailing scratch `trail'` of length `≥ Δ`, restores `blk` identically
and drops the first `Δ` bits of `trail'`. -/
theorem restoreSlice_spec {pref blk suf trail' hdr : List Bool} {off B hLen Δ : ℕ}
    (hhdr : hdr.length = hLen) (hB : B = hLen + Δ) (hoff : off + B ≤ blk.length)
    (htrail : Δ ≤ trail'.length) :
    let tailLen := (blk.length - (off + B)) + suf.length
    let bodyLen := (blk.length - B) + suf.length
    let wSlot := (blk.drop off).take B
    let cblk := hdr ++ blk.take off ++ blk.drop (off + B)
    applyBlockCmd (restoreSliceCmd2 pref.length off tailLen wSlot)
      (applyBlockCmd (restoreSliceCmd1 pref.length bodyLen hLen)
        (pref ++ cblk ++ suf ++ trail')) =
      pref ++ blk ++ suf ++ trail'.drop Δ := by
  intro tailLen bodyLen wSlot cblk
  set blkL := blk.take off
  set blkR := blk.drop (off + B)
  have hL : blkL.length = off := by simp [blkL, List.length_take]; omega
  have hW : wSlot.length = B := by simp [wSlot, List.length_take, List.length_drop]; omega
  have hR : blkR.length = blk.length - (off + B) := by simp [blkR, List.length_drop]
  have hblk_eq : blk = blkL ++ wSlot ++ blkR := by
    have h1 : blk = blk.take off ++ blk.drop off := (List.take_append_drop off blk).symm
    have h2 : blk.drop off = wSlot ++ blkR := by
      conv_lhs => rw [← List.take_append_drop B (blk.drop off)]
      rw [List.drop_drop]
    rw [h1, h2, List.append_assoc]
  have hbody_len : (blkL ++ blkR ++ suf).length = bodyLen := by
    simp [bodyLen, hL, hR]; omega
  set z := pref ++ cblk ++ suf ++ trail'
  have hz_eq : z = pref ++ (hdr ++ ((blkL ++ blkR ++ suf) ++ trail')) := by
    simp [z, cblk, blkL, blkR, List.append_assoc]
  have hcond1 : pref.length + bodyLen + (List.replicate hLen false).length ≤ z.length := by
    simp [z, cblk, hhdr, bodyLen, List.length_take, List.length_drop]; omega
  have h1 : applyBlockCmd (restoreSliceCmd1 pref.length bodyLen hLen) z =
      pref ++ blkL ++ blkR ++ suf ++ (List.replicate hLen false ++ trail') := by
    unfold restoreSliceCmd1; rw [applyBlockCmd_delWindow]
    rw [ite_eq_left hcond1]
    simp only [List.length_replicate]
    have ht1 : z.take pref.length = pref := by rw [hz_eq, take_append_exact]
    have hd1 : (z.drop (pref.length + hLen)).take bodyLen = blkL ++ blkR ++ suf := by
      have hz2 : z = (pref ++ hdr) ++ ((blkL ++ blkR ++ suf) ++ trail') := by
        simp [hz_eq, List.append_assoc]
      have hlen1 : (pref ++ hdr).length = pref.length + hLen := by simp [hhdr]
      rw [hz2, ← hlen1, drop_append_exact, ← hbody_len, take_append_exact]
    have hd2 : z.drop (pref.length + bodyLen + hLen) = trail' := by
      have hz3 : z = ((pref ++ hdr) ++ (blkL ++ blkR ++ suf)) ++ trail' := by
        simp [hz_eq, List.append_assoc]
      have hlen3 : ((pref ++ hdr) ++ (blkL ++ blkR ++ suf)).length =
          pref.length + bodyLen + hLen := by
        simp [hhdr, bodyLen, hL, hR]; omega
      rw [hz3, ← hlen3, drop_append_exact]
    rw [ht1, hd1, hd2]
    simp only [List.append_assoc]
  rw [h1]
  set z1 := pref ++ blkL ++ blkR ++ suf ++ (List.replicate hLen false ++ trail')
  have hcond2 : pref.length + off + tailLen + wSlot.length ≤ z1.length := by
    simp [z1, tailLen, hL, hR, hW, hB]; omega
  unfold restoreSliceCmd2; rw [applyBlockCmd_insWindow]
  rw [ite_eq_left hcond2]
  have ht2 : z1.take (pref.length + off) = pref ++ blkL := by
    have hz1' : z1 =
        (pref ++ blkL) ++ (blkR ++ suf ++ (List.replicate hLen false ++ trail')) := by
      simp [z1, List.append_assoc]
    have hlen1 : (pref ++ blkL).length = pref.length + off := by simp [hL]
    rw [hz1', ← hlen1, take_append_exact]
  have hd2a : (z1.drop (pref.length + off)).take tailLen = blkR ++ suf := by
    have hz1' : z1 =
        (pref ++ blkL) ++ ((blkR ++ suf) ++ (List.replicate hLen false ++ trail')) := by
      simp [z1, List.append_assoc]
    have hlen1 : (pref ++ blkL).length = pref.length + off := by simp [hL]
    have hlen2 : (blkR ++ suf).length = tailLen := by simp [tailLen, hR]
    rw [hz1', ← hlen1, drop_append_exact, ← hlen2, take_append_exact]
  have hd2b : z1.drop (pref.length + off + tailLen + wSlot.length) = trail'.drop Δ := by
    have htsplit : trail' = trail'.take Δ ++ trail'.drop Δ := (List.take_append_drop Δ trail').symm
    have hz1' : z1 = ((pref ++ blkL ++ blkR ++ suf) ++
        (List.replicate hLen false ++ trail'.take Δ)) ++ trail'.drop Δ := by
      conv_lhs => simp only [z1]; rw [htsplit]
      simp only [List.append_assoc]
    have hlen_p : ((pref ++ blkL ++ blkR ++ suf) ++
        (List.replicate hLen false ++ trail'.take Δ)).length =
        pref.length + off + tailLen + wSlot.length := by
      simp [tailLen, hL, hR, hW, hB, List.length_take]; omega
    rw [hz1', ← hlen_p, drop_append_exact]
  rw [ht2, hd2a, hd2b, hblk_eq]
  simp only [List.append_assoc]

/-- Unified exact semantics of `oneWayBlockOpFn` on any in-bounds `BlockOpCmd`. -/
theorem oneWayBlockOpFn_apply_valid (cmd : BlockOpCmd) (z : List Bool)
    (hvalid : match cmd with
      | .nop => True
      | .delWindow a d data | .insWindow a d data => a + d + data.length ≤ z.length) :
    oneWayBlockOpFn (encBlockCmd cmd, z) = applyBlockCmd cmd z := by
  cases cmd with
  | nop => exact oneWayBlockOpFn_nop z
  | delWindow a d data => exact oneWayBlockOpFn_delWindow hvalid
  | insWindow a d data => exact oneWayBlockOpFn_insWindow hvalid

/-- Bit-by-bit overwrite of `[base, base + len)` via `delWindow (base + k) 0 [src.getD k false]`. -/
theorem overwriteRange_spec (base len : ℕ) (src z : List Bool)
    (hz : base + len ≤ z.length) (hsrc : len ≤ src.length) :
    (List.range len).foldl
        (fun cur k => applyBlockCmd (.delWindow (base + k) 0 [src.getD k false]) cur) z =
      z.take base ++ src.take len ++ z.drop (base + len) := by
  induction len with
  | zero =>
    simp [List.take_append_drop]
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (by omega) (by omega)]
    set cur := z.take base ++ src.take len ++ z.drop (base + len)
    have hcur_len : cur.length = z.length := by
      simp [cur, List.length_take, List.length_drop]; omega
    rw [applyBlockCmd_overwrite (by rw [hcur_len]; omega)]
    have htake : cur.take (base + len) = z.take base ++ src.take len := by
      have hlen : (z.take base ++ src.take len).length = base + len := by
        simp [List.length_take]; omega
      rw [show cur = (z.take base ++ src.take len) ++ z.drop (base + len) from rfl,
        ← hlen, take_append_exact]
    have hdrop : cur.drop (base + len + [src.getD len false].length) =
        z.drop (base + (len + 1)) := by
      have hlen : (z.take base ++ src.take len).length = base + len := by
        simp [List.length_take]; omega
      rw [show cur = (z.take base ++ src.take len) ++ z.drop (base + len) from rfl,
        List.length_singleton, List.drop_append, hlen,
        List.drop_of_length_le (by omega), List.nil_append,
        show base + len + 1 - (base + len) = 1 by omega, List.drop_drop, Nat.add_assoc]
    rw [htake, hdrop]
    have hsnoc : src.take (len + 1) = src.take len ++ [src.getD len false] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      simp [List.getD_eq_getElem?_getD, show len < src.length by omega]
    rw [hsnoc]
    simp only [List.append_assoc]

/-- 1-state finite-state transducer emitting `encTwoBitStream`. -/
@[simps q₀ step final]
private def twoBitStreamT : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), [true, b])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem twoBitStreamT_run (v : List Bool) : twoBitStreamT.run () v = encTwoBitStream v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [encTwoBitStream_cons, ih]

/-- `encTwoBitStream` is computable in logarithmic space. -/
theorem computableInLogSpace_encTwoBitStream :
    ComputableInLogSpace encTwoBitStream encBits encBits :=
  twoBitStreamT.computableInLogSpace fun v => (twoBitStreamT_run v).symm

/-- Logspace construction of `encBlockCmd (.delWindow (a x) (d x) (data x))`. -/
theorem computableInLogSpace_encBlockCmd_delWindow {α : Type} {encIn : α ↪ List Bool}
    {a d : α → ℕ} {data : α → List Bool}
    (ha : ComputableInLogSpace a encIn encNat)
    (hd : ComputableInLogSpace d encIn encNat)
    (hdata : ComputableInLogSpace data encIn encBits) :
    ComputableInLogSpace (fun x => encBlockCmd (.delWindow (a x) (d x) (data x)))
      encIn encBits := by
  have h1 : ComputableInLogSpace (fun x => encTwoBitStream (Nat.bits (a x))) encIn encBits :=
    computableInLogSpace_encTwoBitStream.comp (ComputableInLogSpace.encoding_comp ha)
  have h2 : ComputableInLogSpace (fun x => encTwoBitStream (Nat.bits (d x))) encIn encBits :=
    computableInLogSpace_encTwoBitStream.comp (ComputableInLogSpace.encoding_comp hd)
  have h3 : ComputableInLogSpace (fun x => encTwoBitStream (data x)) encIn encBits :=
    computableInLogSpace_encTwoBitStream.comp hdata
  have hall := ComputableInLogSpace.bitsAppend
    (ComputableInLogSpace.bitsAppend
      (ComputableInLogSpace.bitsAppend
        (ComputableInLogSpace.bitsAppend
          (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const [true, false]) h1)
          (ComputableInLogSpace.const [false, false]))
        h2)
      (ComputableInLogSpace.const [false, false]))
    h3
  exact hall.congr_fun fun x => by simp [encBlockCmd_delWindow,
    List.append_assoc]

/-- Logspace construction of `encBlockCmd (.insWindow (a x) (d x) (data x))`. -/
theorem computableInLogSpace_encBlockCmd_insWindow {α : Type} {encIn : α ↪ List Bool}
    {a d : α → ℕ} {data : α → List Bool}
    (ha : ComputableInLogSpace a encIn encNat)
    (hd : ComputableInLogSpace d encIn encNat)
    (hdata : ComputableInLogSpace data encIn encBits) :
    ComputableInLogSpace (fun x => encBlockCmd (.insWindow (a x) (d x) (data x)))
      encIn encBits := by
  have h1 : ComputableInLogSpace (fun x => encTwoBitStream (Nat.bits (a x))) encIn encBits :=
    computableInLogSpace_encTwoBitStream.comp (ComputableInLogSpace.encoding_comp ha)
  have h2 : ComputableInLogSpace (fun x => encTwoBitStream (Nat.bits (d x))) encIn encBits :=
    computableInLogSpace_encTwoBitStream.comp (ComputableInLogSpace.encoding_comp hd)
  have h3 : ComputableInLogSpace (fun x => encTwoBitStream (data x)) encIn encBits :=
    computableInLogSpace_encTwoBitStream.comp hdata
  have hall := ComputableInLogSpace.bitsAppend
    (ComputableInLogSpace.bitsAppend
      (ComputableInLogSpace.bitsAppend
        (ComputableInLogSpace.bitsAppend
          (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const [true, true]) h1)
          (ComputableInLogSpace.const [false, false]))
        h2)
      (ComputableInLogSpace.const [false, false]))
    h3
  exact hall.congr_fun fun x => by simp [encBlockCmd_insWindow,
    List.append_assoc]

end BlockCompression

/-! ### 3. Modular Stage Composition Helpers (`idStageTM`, `padCatalyticTM`, `stageFrom3`) -/

section StageGadgets

/-- Trivial 0-work-tape `CatalyticTM` halting in 1 step with empty output and unchanged
`catTape`. -/
@[expose] def idStageTM : CatalyticTM 0 Unit where
  q₀ := ()
  tr _ _ _ _ :=
    { base :=
        { state := none, inputTape := 0, workTapes := fun i => Fin.elim0 i, output := none }
      catWrite := none
      catMove := 0 }

theorem idStageTM_run (inp : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) :
    (idStageTM.run inp τ 1).tapes.state = none ∧
    (idStageTM.run inp τ 1).tapes.output = [] ∧
    (idStageTM.run inp τ 1).catTape = τ ∧
    idStageTM.workSpace (idStageTM.initCfg inp τ) 1 = 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [CatalyticTM.workSpace_eq]

/-- Pad a `CatalyticTM k State` to `k' ≥ k` work tapes without moving the extra work tapes. -/
@[expose] def padCatalyticTM {k k' : ℕ} {State : Type*} (h : k ≤ k')
    (M : CatalyticTM k State) : CatalyticTM k' State where
  q₀ := M.q₀
  tr q inp w cat :=
    let act := M.tr q inp (fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) cat
    { base :=
        { state := act.base.state
          inputTape := act.base.inputTape
          workTapes := fun i =>
            if hi : i.val < k then act.base.workTapes ⟨i.val, hi⟩ else (none, 0)
          output := act.base.output }
      catWrite := act.catWrite
      catMove := act.catMove }

private theorem padCatalyticTM_runFrom {k k' : ℕ} {State : Type*} (h : k ≤ k')
    (M : CatalyticTM k State) (inp : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) (t : ℕ) :
    let c := M.run inp τ t
    let c' := (padCatalyticTM h M).run inp τ t
    c'.tapes.state = c.tapes.state ∧
    c'.tapes.inputPos = c.tapes.inputPos ∧
    c'.tapes.output = c.tapes.output ∧
    c'.catTape = c.catTape ∧
    c'.catPos = c.catPos ∧
    (∀ (i : Fin k'),
      if hi : i.val < k then
        c'.tapes.workTapePos i = c.tapes.workTapePos ⟨i.val, hi⟩ ∧
        c'.tapes.workTapes i = c.tapes.workTapes ⟨i.val, hi⟩
      else c'.tapes.workTapePos i = 0) := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun i => ?_⟩
    split_ifs <;> simp [CatalyticTM.run_eq, CatalyticTM.initCfg_eq, CatalyticCfg.init_eq, Cfg.init]
  | succ t ih =>
    obtain ⟨hst, hinp, hout, hcat, hcpos, hwk⟩ := ih
    dsimp only
    have hstep1 : (padCatalyticTM h M).run inp τ (t + 1) =
        (padCatalyticTM h M).step ((padCatalyticTM h M).run inp τ t) :=
      (padCatalyticTM h M).runFrom_succ _ t
    have hstep2 : M.run inp τ (t + 1) = M.step (M.run inp τ t) := M.runFrom_succ _ t
    rw [hstep1, hstep2]
    set c' := (padCatalyticTM h M).run inp τ t
    set c := M.run inp τ t
    dsimp only [CatalyticTM.step_eq]
    rw [hst]
    cases hq : c.tapes.state with
    | none => exact ⟨hst, hinp, hout, hcat, hcpos, hwk⟩
    | some q =>
      have hin_sym : c'.tapes.inputSymbol = c.tapes.inputSymbol := by
        simp only [Cfg.inputSymbol, hinp]
      have hcat_sym : c'.catSymbol = c.catSymbol := by
        simp only [CatalyticCfg.catSymbol_eq, hcpos, hcat]
      have hwk_sym : (fun i : Fin k => c'.tapes.workTapeSymbols
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) = c.tapes.workTapeSymbols := by
        funext i
        have hi := hwk ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
        simp only [i.isLt, ↓reduceDIte] at hi
        unfold Cfg.workTapeSymbols
        simp [hi.1, hi.2]
      dsimp only [padCatalyticTM, CatalyticAction.apply_eq, Action.apply]
      simp only [hin_sym, hwk_sym, hcat_sym, hinp, hout, hcat, hcpos, true_and]
      intro i
      by_cases hi : i.val < k
      · have hwi := hwk i
        simp only [hi, ↓reduceDIte] at hwi ⊢
        refine ⟨by rw [hwi.1], ?_⟩
        rw [hwi.1, hwi.2]
      · have hwi := hwk i
        simp only [hi, ↓reduceDIte] at hwi ⊢
        simp [hwi]

theorem padCatalyticTM_spec {k k' : ℕ} {State : Type*} (h : k ≤ k')
    (M : CatalyticTM k State) (inp : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) (t : ℕ) :
    ((padCatalyticTM h M).run inp τ t).tapes.state = (M.run inp τ t).tapes.state ∧
    ((padCatalyticTM h M).run inp τ t).tapes.output = (M.run inp τ t).tapes.output ∧
    ((padCatalyticTM h M).run inp τ t).catTape = (M.run inp τ t).catTape ∧
    (padCatalyticTM h M).workSpace ((padCatalyticTM h M).initCfg inp τ) t ≤
      M.workSpace (M.initCfg inp τ) t + k' := by
  have hr := padCatalyticTM_runFrom h M inp τ t
  refine ⟨hr.1, hr.2.2.1, hr.2.2.2.1, ?_⟩
  dsimp only [CatalyticTM.workSpace_eq]
  have hterm : ∀ i : Fin k',
      ((padCatalyticTM h M).visitedByTape ((padCatalyticTM h M).initCfg inp τ) t i).card ≤
      (if hi : i.val < k then
        (M.visitedByTape (M.initCfg inp τ) t ⟨i.val, hi⟩).card else 0) + 1 := by
    intro i
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
      have heq : (padCatalyticTM h M).visitedByTape ((padCatalyticTM h M).initCfg inp τ) t i =
          M.visitedByTape (M.initCfg inp τ) t ⟨i.val, hi⟩ := by
        ext z; simp only [CatalyticTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range]
        constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
        · have hjw := (padCatalyticTM_runFrom h M inp τ j).2.2.2.2.2 i
          simp only [hi, ↓reduceDIte] at hjw; exact hjw.1.symm
        · have hjw := (padCatalyticTM_runFrom h M inp τ j).2.2.2.2.2 i
          simp only [hi, ↓reduceDIte] at hjw; exact hjw.1
      rw [heq]; omega
    · simp only [hi, ↓reduceDIte, zero_add]
      have hsub : (padCatalyticTM h M).visitedByTape ((padCatalyticTM h M).initCfg inp τ) t i ⊆
          {0} := by
        intro z hz
        simp only [CatalyticTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range] at hz
        obtain ⟨j, _, rfl⟩ := hz
        have hjw := (padCatalyticTM_runFrom h M inp τ j).2.2.2.2.2 i
        simp only [hi, ↓reduceDIte] at hjw
        exact Finset.mem_singleton.mpr hjw
      exact (Finset.card_le_card hsub).trans (by simp)
  calc ∑ i : Fin k',
        ((padCatalyticTM h M).visitedByTape ((padCatalyticTM h M).initCfg inp τ) t i).card
      ≤ ∑ i : Fin k',
          ((if hi : i.val < k then
              (M.visitedByTape (M.initCfg inp τ) t ⟨i.val, hi⟩).card else 0) + 1) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin k',
          if hi : i.val < k then (M.visitedByTape (M.initCfg inp τ) t ⟨i.val, hi⟩).card else 0) +
        k' := by simp [Finset.sum_add_distrib]
    _ = (∑ i : Fin k, (M.visitedByTape (M.initCfg inp τ) t i).card) + k' := by
        congr 1
        let g : ℕ → ℕ := fun n =>
          if hn : n < k then (M.visitedByTape (M.initCfg inp τ) t ⟨n, hn⟩).card else 0
        have h1 : (∑ i : Fin k',
            if hi : i.val < k then (M.visitedByTape (M.initCfg inp τ) t ⟨i.val, hi⟩).card else 0) =
            ∑ n ∈ Finset.range k', g n := by
          rw [Fin.sum_univ_eq_sum_range g k']
        have h2 : (∑ i : Fin k, (M.visitedByTape (M.initCfg inp τ) t i).card) =
            ∑ n ∈ Finset.range k, g n := by
          have h2a : (∑ i : Fin k, (M.visitedByTape (M.initCfg inp τ) t i).card) =
              ∑ i : Fin k, g i.val :=
            Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
          rw [h2a, Fin.sum_univ_eq_sum_range g k]
        rw [h1, h2]
        exact (Finset.sum_subset (Finset.range_mono h) fun n _ hn => by
          simp only [Finset.mem_range] at hn
          simp [g, hn]).symm

/-- Lift any `ComputableInLogSpace` function `f` into a `CatalyticTM` stage that never touches
`catTape` and halts in `O(log |inp|)` workspace. -/
theorem liftLogSpaceStage {f : List Bool × List Bool → List Bool}
    (hf : ComputableInLogSpace f (encPair encBits encBits) encBits) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CatalyticTM k State) (cS : ℕ),
      ∀ (x u : List Bool) (catLen : ℕ),
        ∃ t : ℕ, ∀ τ : Fin catLen → Bool,
          (M.run (encPair encBits encBits (x, u)) τ t).tapes.state = none ∧
          (M.run (encPair encBits encBits (x, u)) τ t).tapes.output = f (x, u) ∧
          (M.run (encPair encBits encBits (x, u)) τ t).catTape = τ ∧
          M.workSpace (M.initCfg (encPair encBits encBits (x, u)) τ) t ≤
            cS * (Nat.log2 (encPair encBits encBits (x, u)).length + 1) := by
  obtain ⟨tFn, cS, k, State, hFin, tm, htm⟩ := hf
  refine ⟨k, State, hFin, CatalyticTM.liftTM tm, cS, fun x u catLen =>
    ⟨tFn (x, u), CatalyticTM.liftTM_computesCatalytically (htm (x, u)) catLen⟩⟩

/-- Embed a `CatalyticTM k State₁` into a larger state space `State₂` via a partial retraction. -/
@[expose] def embedStateTM {k : ℕ} {S₁ S₂ : Type*} (toS : S₁ → S₂) (ofS : S₂ → Option S₁)
    (M : CatalyticTM k S₁) : CatalyticTM k S₂ where
  q₀ := toS M.q₀
  tr q inp w cat :=
    match ofS q with
    | none =>
      { base := { state := none, inputTape := 0, workTapes := fun _ => (none, 0), output := none }
        catWrite := none, catMove := 0 }
    | some q₁ =>
      let act := M.tr q₁ inp w cat
      { base := { act.base with state := act.base.state.map toS }
        catWrite := act.catWrite
        catMove := act.catMove }

theorem embedStateTM_runFrom {k : ℕ} {S₁ S₂ : Type*} (toS : S₁ → S₂) (ofS : S₂ → Option S₁)
    (hret : ∀ s, ofS (toS s) = some s) (M : CatalyticTM k S₁)
    (inp : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) (t : ℕ) :
    (embedStateTM toS ofS M).run inp τ t = (M.run inp τ t).mapState (Option.map toS) := by
  induction t with
  | zero =>
    ext <;> simp [embedStateTM, CatalyticTM.run_eq, CatalyticTM.initCfg_eq, CatalyticCfg.init_eq,
      CatalyticCfg.mapState_eq, Cfg.init, Cfg.mapState]
  | succ t ih =>
    rw [CatalyticTM.run_eq, CatalyticTM.runFrom_succ, CatalyticTM.run_eq, CatalyticTM.runFrom_succ]
    change (embedStateTM toS ofS M).step ((embedStateTM toS ofS M).run inp τ t) =
      (M.step (M.run inp τ t)).mapState (Option.map toS)
    rw [ih]
    dsimp only [CatalyticTM.step_eq]
    cases hq : (M.run inp τ t).tapes.state with
    | none => simp [CatalyticCfg.mapState_eq, Cfg.mapState, hq]
    | some q =>
      simp only [CatalyticCfg.mapState_eq, Cfg.mapState, hq, Option.map_some, embedStateTM, hret]
      rfl

theorem embedStateTM_spec {k : ℕ} {S₁ S₂ : Type*} (toS : S₁ → S₂) (ofS : S₂ → Option S₁)
    (hret : ∀ s, ofS (toS s) = some s) (M : CatalyticTM k S₁)
    (inp : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) (t : ℕ) :
    (((embedStateTM toS ofS M).run inp τ t).tapes.state = none ↔
      (M.run inp τ t).tapes.state = none) ∧
    ((embedStateTM toS ofS M).run inp τ t).tapes.output = (M.run inp τ t).tapes.output ∧
    ((embedStateTM toS ofS M).run inp τ t).catTape = (M.run inp τ t).catTape ∧
    (embedStateTM toS ofS M).workSpace ((embedStateTM toS ofS M).initCfg inp τ) t =
      M.workSpace (M.initCfg inp τ) t := by
  have hr := embedStateTM_runFrom toS ofS hret M inp τ t
  refine ⟨?_, by rw [hr]; rfl, by rw [hr]; rfl, ?_⟩
  · rw [hr]; simp [CatalyticCfg.mapState_eq, Cfg.mapState]
  · refine Finset.sum_congr rfl fun i _ => congrArg Finset.card (Finset.ext fun z => ?_)
    simp only [CatalyticTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range]
    constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
    · have hjr := embedStateTM_runFrom toS ofS hret M inp τ j
      exact (congrArg (fun c => c.tapes.workTapePos i) hjr).symm
    · have hjr := embedStateTM_runFrom toS ofS hret M inp τ j
      exact congrArg (fun c => c.tapes.workTapePos i) hjr

/-- Combine three `CatalyticTM` stages (possibly with different tape counts and state types) into
a uniform `Fin 3 → CatalyticTM kMax (S0 ⊕ S1 ⊕ S2)`. -/
@[expose] def stageFrom3 {k0 k1 k2 : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2) :
    Fin 3 → CatalyticTM (max k0 (max k1 k2)) (S0 ⊕ S1 ⊕ S2)
  | ⟨0, _⟩ =>
    embedStateTM Sum.inl (fun s => match s with | .inl a => some a | _ => none)
      (padCatalyticTM (le_max_left _ _) M0)
  | ⟨1, _⟩ =>
    embedStateTM (fun s => Sum.inr (Sum.inl s))
      (fun s => match s with | .inr (.inl a) => some a | _ => none)
      (padCatalyticTM ((le_max_left _ _).trans (le_max_right _ _)) M1)
  | ⟨2, _⟩ =>
    embedStateTM (fun s => Sum.inr (Sum.inr s))
      (fun s => match s with | .inr (.inr a) => some a | _ => none)
      (padCatalyticTM ((le_max_right _ _).trans (le_max_right _ _)) M2)

theorem stageFrom3_zero {k0 k1 k2 : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2) :
    stageFrom3 M0 M1 M2 ⟨0, by decide⟩ =
      embedStateTM Sum.inl (fun s => match s with | .inl a => some a | _ => none)
        (padCatalyticTM (le_max_left _ _) M0) := rfl

theorem stageFrom3_one {k0 k1 k2 : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2) :
    stageFrom3 M0 M1 M2 ⟨1, by decide⟩ =
      embedStateTM (fun s => Sum.inr (Sum.inl s))
        (fun s => match s with | .inr (.inl a) => some a | _ => none)
        (padCatalyticTM ((le_max_left _ _).trans (le_max_right _ _)) M1) := rfl

theorem stageFrom3_two {k0 k1 k2 : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2) :
    stageFrom3 M0 M1 M2 ⟨2, by decide⟩ =
      embedStateTM (fun s => Sum.inr (Sum.inr s))
        (fun s => match s with | .inr (.inr a) => some a | _ => none)
        (padCatalyticTM ((le_max_right _ _).trans (le_max_right _ _)) M2) := rfl

end StageGadgets

end Papers.arxiv_2512_09374
