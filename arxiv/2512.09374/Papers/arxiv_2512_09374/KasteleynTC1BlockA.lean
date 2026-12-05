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

public import Papers.arxiv_2512_09374.KasteleynTC1Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `UniformTC1` Circuit Block for Deterministic BFS Kasteleyn Orientations

Defines the `O(log Ecap)`-depth, `O(Ecap^5)`-width threshold circuit block `kasteleynOriBlock Ecap`
computing the deterministic BFS dual-spanning-forest Kasteleyn orientation
`kasteleynOriOfForest P (detBfsDualSpanningForest P)` from the dart-next adjacency matrix of a
planar rotation system. Semantic correctness is proved in `KasteleynTC1` and logspace uniformity
in `KasteleynTC1Uniform`.

## Main definitions

* `Papers.arxiv_2512_09374.kasWidth`: total wire capacity for edge-count cap `Ecap`.
* `Papers.arxiv_2512_09374.EncodesPlanarFaceNext`: input wire encoding of `P.rot.faceNext`.
* `Papers.arxiv_2512_09374.kasteleynOriBlock`: complete `O(log Ecap)`-depth threshold block.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph

/-! ### 1. Wire Layout Parameters and Basic Bounds -/

section KasParams

/-- Dart / face-ID universe size `D = 2 * Ecap`. -/
@[expose] def kasD (Ecap : ℕ) : ℕ := 2 * Ecap

theorem kasD_eq (Ecap : ℕ) : kasD Ecap = 2 * Ecap := rfl

/-- Binary-tree Boolean IMM depth parameter `L = log2 (D + 1) + 1`, so `D + 1 < 2 ^ L`. -/
@[expose] def kasL (Ecap : ℕ) : ℕ := Nat.log2 (kasD Ecap + 1) + 1

theorem kasL_eq (Ecap : ℕ) : kasL Ecap = Nat.log2 (kasD Ecap + 1) + 1 := rfl

/-- Single Boolean IMM bank width `Wimm = boolImmWidth D L = 2 ^ L * (D + 1) ^ 3 + 1`. -/
abbrev kasWimm (Ecap : ℕ) : ℕ := boolImmWidth (kasD Ecap) (kasL Ecap)

theorem kasWimm_eq (Ecap : ℕ) : kasWimm Ecap = boolImmWidth (kasD Ecap) (kasL Ecap) := rfl

/-- Total circuit width: bank 0 (carry-through register, width `Wimm`) plus `D + 1` parallel
Boolean IMM banks `1 .. D + 1`. -/
abbrev kasWidth (Ecap : ℕ) : ℕ := kasWimm Ecap + (kasD Ecap + 1) * kasWimm Ecap

theorem kasWidth_eq (Ecap : ℕ) :
    kasWidth Ecap = kasWimm Ecap + (kasD Ecap + 1) * kasWimm Ecap := rfl

/-- Carry-through slot offsets inside bank 0 (`0 .. kasWimm Ecap - 1`):
- Slot A `[0, D * D)`: `faceNextMat` (input) then `faceOf[d, f]`.
- Slot B `[kasOffPres, kasOffEven)`: `present[e]` (`e < Ecap`).
- Slot C `[kasOffEven, kasOffPE)`: `faceEvenBase[f]` (`f < D`).
- Slot D `[kasOffPE, kasCarryEnd)`: `parentEdge[f, e]` (`f < D, e < Ecap`). -/
@[expose] def kasOffPres (Ecap : ℕ) : ℕ := kasD Ecap * kasD Ecap

theorem kasOffPres_eq (Ecap : ℕ) : kasOffPres Ecap = kasD Ecap * kasD Ecap := rfl

/-- Wire offset for the even-cycle parity bits in the Kasteleyn layout. -/
@[expose] def kasOffEven (Ecap : ℕ) : ℕ := kasD Ecap * kasD Ecap + Ecap

theorem kasOffEven_eq (Ecap : ℕ) : kasOffEven Ecap = kasD Ecap * kasD Ecap + Ecap := rfl

/-- Wire offset for the dual parent-edge indicator table in the Kasteleyn layout. -/
@[expose] def kasOffPE (Ecap : ℕ) : ℕ := kasD Ecap * kasD Ecap + Ecap + kasD Ecap

theorem kasOffPE_eq (Ecap : ℕ) : kasOffPE Ecap = kasD Ecap * kasD Ecap + Ecap + kasD Ecap := rfl

/-- End wire offset of the carried state block in the Kasteleyn layout. -/
@[expose] def kasCarryEnd (Ecap : ℕ) : ℕ := kasOffPE Ecap + kasD Ecap * Ecap

theorem kasCarryEnd_eq (Ecap : ℕ) : kasCarryEnd Ecap = kasOffPE Ecap + kasD Ecap * Ecap := rfl

/-- Reverse dart index on `ℕ`: maps `2e ↦ 2e + 1` and `2e + 1 ↦ 2e`. -/
@[expose] def revDartIdx (d : ℕ) : ℕ := 2 * (d / 2) + (1 - d % 2)

theorem revDartIdx_ne (d : ℕ) : revDartIdx d ≠ d := by unfold revDartIdx; omega

theorem revDartIdx_invol (d : ℕ) : revDartIdx (revDartIdx d) = d := by unfold revDartIdx; omega

theorem revDartIdx_lt {d E : ℕ} (hd : d < 2 * E) : revDartIdx d < 2 * E := by
  unfold revDartIdx; omega

theorem revDartIdx_dart_index {G : Graph} (d : Dart G) :
    revDartIdx d.index = d.reverse.index := by
  unfold revDartIdx Dart.index Dart.reverse
  cases d.2 with
  | false => simp
  | true => simp; omega

theorem kasD_add_one_lt_two_pow_kasL (Ecap : ℕ) : kasD Ecap + 1 < 2 ^ kasL Ecap := by
  unfold kasL
  have hne : kasD Ecap + 1 ≠ 0 := by omega
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (kasD Ecap + 1)
  simpa [Nat.log2_eq_log_two] using this

theorem kasD_lt_two_pow_kasL (Ecap : ℕ) : kasD Ecap < 2 ^ kasL Ecap :=
  lt_of_le_of_lt (Nat.le_succ _) (kasD_add_one_lt_two_pow_kasL Ecap)

theorem two_mul_cube_lt_kasWimm (Ecap : ℕ) :
    2 * (kasD Ecap + 1) ^ 3 < kasWimm Ecap := by
  unfold kasWimm; dsimp only [boolImmWidth_eq]
  have h2L : 2 ≤ 2 ^ kasL Ecap := by
    have := kasD_add_one_lt_two_pow_kasL Ecap; omega
  have h1 := Nat.mul_le_mul_right ((kasD Ecap + 1) ^ 3) h2L
  omega

theorem kasCarryEnd_lt_kasWimm (Ecap : ℕ) : kasCarryEnd Ecap < kasWimm Ecap := by
  have hcube := two_mul_cube_lt_kasWimm Ecap
  unfold kasD at hcube
  unfold kasCarryEnd kasOffPE kasD
  have h3 : (2 * Ecap + 1) ^ 3 = (2 * Ecap + 1) * (2 * Ecap + 1) * (2 * Ecap + 1) := by ring
  nlinarith only [hcube, h3]

theorem kasWimm_pos (Ecap : ℕ) : 0 < kasWimm Ecap := by
  unfold kasWimm; dsimp only [boolImmWidth_eq]; omega

theorem kasWimm_le_kasWidth (Ecap : ℕ) : kasWimm Ecap ≤ kasWidth Ecap := by
  unfold kasWidth; omega

theorem two_mul_kasWimm_le_kasWidth (Ecap : ℕ) : 2 * kasWimm Ecap ≤ kasWidth Ecap := by
  unfold kasWidth
  have := kasWimm_pos Ecap
  nlinarith only [this]

/-- Dart reconstructed from its index `d < 2 * G.edges.length`. -/
@[expose] def dartOfIdx {G : Graph} {d : ℕ} (hd : d < 2 * G.edges.length) : Dart G :=
  (⟨d / 2, by omega⟩, decide (d % 2 = 1))

theorem dartOfIdx_eq {G : Graph} {d : ℕ} (hd : d < 2 * G.edges.length) :
    dartOfIdx hd = (⟨d / 2, by omega⟩, decide (d % 2 = 1)) := rfl

theorem dartOfIdx_index {G : Graph} {d : ℕ} (hd : d < 2 * G.edges.length) :
    (dartOfIdx hd).index = d := by
  unfold dartOfIdx Dart.index
  by_cases hm : d % 2 = 1 <;> simp [hm] <;> omega

theorem dart_index_lt {G : Graph} (d : Dart G) : d.index < 2 * G.edges.length := by
  unfold Dart.index; cases d.2 with | false => simp | true => simp; omega

theorem dartOfIdx_eq_of_index {G : Graph} (d : Dart G) :
    dartOfIdx (dart_index_lt d) = d := by
  apply (Dart.indexEquiv G).injective
  apply Fin.ext
  change (dartOfIdx (G := G) (dart_index_lt d)).index = d.index
  exact dartOfIdx_index (dart_index_lt d)

/-- Input wire encoding of `P.rot.faceNext` and edge-presence mask on `Fin (kasWidth Ecap) → Bool`.
-/
@[expose] def EncodesPlanarFaceNext {m Ecap : ℕ} (P : SimplePlanarGraph m)
    (_hE : P.graph.edges.length ≤ Ecap) (x : Fin (kasWidth Ecap) → Bool) : Prop :=
  (∀ d d' : Fin (kasD Ecap), ∀ hlt : d.val * kasD Ecap + d'.val < kasWidth Ecap,
    x ⟨d.val * kasD Ecap + d'.val, hlt⟩ =
      decide (∃ hd : d.val < 2 * P.graph.edges.length,
        (P.rot.faceNext (dartOfIdx hd)).index = d'.val)) ∧
  (∀ e : Fin Ecap, ∀ hlt : kasOffPres Ecap + e.val < kasWidth Ecap,
    x ⟨kasOffPres Ecap + e.val, hlt⟩ = decide (e.val < P.graph.edges.length))

end KasParams

/-! ### 2. Shared Parallel-IMM Stage and Layer Definitions -/

section KasLayers

theorem sum_ite_eq_le_one {W : ℕ} (s0 : ℕ) :
    (∑ src : Fin W, if src.val = s0 then 1 else 0) ≤ 1 := by
  by_cases h : s0 < W
  · rw [Finset.sum_eq_single ⟨s0, h⟩]
    · simp
    · intro src _ hne; simp [show src.val ≠ s0 from fun heq => hne (Fin.ext heq)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · exact (Finset.sum_eq_zero fun src _ => by simp [show src.val ≠ s0 by omega]).le.trans
      (Nat.zero_le 1)

theorem sum_two_ite_eq_le_two {W : ℕ} (s1 s2 : ℕ) :
    (∑ src : Fin W,
      ((if src.val = s1 then 1 else 0) + (if src.val = s2 then 1 else 0))) ≤ 2 := by
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (sum_ite_eq_le_one s1) (sum_ite_eq_le_one s2)

theorem sum_three_ite_eq_le_three {W : ℕ} (s1 s2 s3 : ℕ) :
    (∑ src : Fin W,
      (((if src.val = s1 then 1 else 0) + (if src.val = s2 then 1 else 0)) +
        (if src.val = s3 then 1 else 0))) ≤ 3 := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact Nat.add_le_add
    (Nat.add_le_add (sum_ite_eq_le_one s1) (sum_ite_eq_le_one s2))
    (sum_ite_eq_le_one s3)

theorem sum_filter_le_card_range {W B : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hB : ∀ k, p k → k < B) :
    (∑ src : Fin W, if p src.val then 1 else 0) ≤ B := by
  rw [← Finset.card_filter]
  have hinj : ∀ a ∈ (Finset.univ.filter fun src : Fin W => p src.val),
      a.val ∈ Finset.range B := fun a ha =>
    Finset.mem_range.mpr (hB a.val (Finset.mem_filter.mp ha).2)
  calc (Finset.univ.filter fun src : Fin W => p src.val).card
      ≤ (Finset.range B).card :=
        Finset.card_le_card_of_injOn Fin.val hinj (fun _ _ _ _ h => Fin.ext h)
    _ = B := Finset.card_range B

theorem sum_ite_sub_range_le {W off B : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hB : ∀ r, p r → r < B) :
    (∑ src : Fin W, if off ≤ src.val ∧ p (src.val - off) then 1 else 0) ≤ B := by
  rw [← Finset.card_filter]
  have hmap : ∀ a ∈ (Finset.univ.filter fun src : Fin W => off ≤ src.val ∧ p (src.val - off)),
      a.val - off ∈ Finset.range B := fun a ha =>
    Finset.mem_range.mpr (hB _ (Finset.mem_filter.mp ha).2.2)
  have hinj : Set.InjOn (fun a : Fin W => a.val - off)
      (Finset.univ.filter fun src : Fin W => off ≤ src.val ∧ p (src.val - off)) := by
    intro a ha b hb heq
    dsimp only at heq
    have ha1 := (Finset.mem_filter.mp ha).2.1
    have hb1 := (Finset.mem_filter.mp hb).2.1
    exact Fin.ext (by omega)
  calc (Finset.univ.filter fun src : Fin W => off ≤ src.val ∧ p (src.val - off)).card
      ≤ (Finset.range B).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = B := Finset.card_range B

theorem boolImmBlock_depth (s L : ℕ) : (boolImmBlock s L).depth = L * 2 := by
  dsimp only [boolImmBlock_eq, LayeredBlock.iter_depth, boolStepBlock_depth]

theorem boolImmBlock_fanInBound (s L : ℕ) : (boolImmBlock s L).fanInBound ≤ s + 2 := by
  dsimp only [boolImmBlock_eq, LayeredBlock.iter_fanInBound, boolStepBlock_fanInBound]
  omega

/-- Shared `2 * kasL Ecap`-layer parallel Boolean IMM stage running `kasD Ecap + 1` copies of
`boolImmBlock (kasD Ecap) (kasL Ecap)` in banks `1 .. D + 1`, leaving carry-through bank 0
untouched. -/
@[expose] def kasImmStage (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  (LayeredBlock.parRep (K := kasD Ecap + 1) (W := kasWimm Ecap) (D := kasL Ecap * 2)
    (fun _ => boolImmBlock (kasD Ecap) (kasL Ecap))
    (fun _ => boolImmBlock_depth (kasD Ecap) (kasL Ecap))
    (kasD Ecap + 2) (fun _ => boolImmBlock_fanInBound (kasD Ecap) (kasL Ecap))).shift
    (kasWimm Ecap)

theorem kasImmStage_eq (Ecap : ℕ) :
    kasImmStage Ecap =
      (LayeredBlock.parRep (K := kasD Ecap + 1) (W := kasWimm Ecap) (D := kasL Ecap * 2)
        (fun _ => boolImmBlock (kasD Ecap) (kasL Ecap))
        (fun _ => boolImmBlock_depth (kasD Ecap) (kasL Ecap))
        (kasD Ecap + 2) (fun _ => boolImmBlock_fanInBound (kasD Ecap) (kasL Ecap))).shift
        (kasWimm Ecap) := rfl

/-! #### Stage 1 (`routeLayer`): setup `boolPowBank faceNextMat L D` in bank 1, carry `present` -/

/-- Kasteleyn stage `S1` wire-source routing map. -/
@[expose] def kasS1Src (Ecap dst : ℕ) : Option ℕ :=
  if Ecap = 0 then none
  else if kasOffPres Ecap ≤ dst ∧ dst < kasOffEven Ecap then some dst
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
      let w := dst - W
      let d' := w % D; let d := w / D % D; let q := w / D / D
      if q < D ∧ d ≠ d' then some (d * D + d') else none
    else none

theorem kasS1Src_eq (Ecap dst : ℕ) :
    kasS1Src Ecap dst =
      if Ecap = 0 then none
      else if kasOffPres Ecap ≤ dst ∧ dst < kasOffEven Ecap then some dst
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
          let w := dst - W
          let d' := w % D; let d := w / D % D; let q := w / D / D
          if q < D ∧ d ≠ d' then some (d * D + d') else none
        else none := rfl

/-- Kasteleyn stage `S1` constant-bit initialization map. -/
@[expose] def kasS1Const (Ecap dst : ℕ) : Bool :=
  if Ecap = 0 then false
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
      let w := dst - W
      decide (w / D % D = w % D)
    else false

theorem kasS1Const_eq (Ecap dst : ℕ) :
    kasS1Const Ecap dst =
      if Ecap = 0 then false
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < W + 2 ^ kasL Ecap * D * D then
          let w := dst - W
          decide (w / D % D = w % D)
        else false := rfl

/-- Kasteleyn stage `S1` layered `TC^1` block. -/
@[expose] def kasS1Block (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.routeLayer (kasWidth Ecap) (kasS1Src Ecap) (kasS1Const Ecap)

theorem kasS1Block_eq (Ecap : ℕ) :
    kasS1Block Ecap =
      LayeredBlock.routeLayer (kasWidth Ecap) (kasS1Src Ecap) (kasS1Const Ecap) := rfl

/-! #### Stage 3a: carry `present` & `sameFace`, compute `noSmallerFace[d, f]` -/

/-- Kasteleyn stage `S3a` wire-weight function. -/
@[expose] def kasS3aWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if (kasOffPres Ecap ≤ dst ∧ dst < kasOffEven Ecap) ∨ (W ≤ dst ∧ dst < W + D * D) then
      if src = dst then 1 else 0
    else if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then
      let rel := dst - (W + D * D); let d := rel / D; let f := rel % D
      if W + d * D ≤ src ∧ src < W + d * D + f then 1 else 0
    else 0

theorem kasS3aWW_eq (Ecap dst src : ℕ) :
    kasS3aWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if (kasOffPres Ecap ≤ dst ∧ dst < kasOffEven Ecap) ∨ (W ≤ dst ∧ dst < W + D * D) then
          if src = dst then 1 else 0
        else if W + D * D ≤ dst ∧ dst < W + 2 * (D * D) then
          let rel := dst - (W + D * D); let d := rel / D; let f := rel % D
          if W + d * D ≤ src ∧ src < W + d * D + f then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S3a` gate-negation flag. -/
@[expose] def kasS3aNeg (Ecap dst : ℕ) : Bool :=
  if Ecap = 0 then false
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    decide (W + D * D ≤ dst ∧ dst < W + 2 * (D * D))

theorem kasS3aNeg_eq (Ecap dst : ℕ) :
    kasS3aNeg Ecap dst =
      if Ecap = 0 then false
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        decide (W + D * D ≤ dst ∧ dst < W + 2 * (D * D)) := rfl

theorem kasS3a_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS3aWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS3aWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs with h1 h2
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · set D := kasD Ecap; set W := kasWimm Ecap
      set rel := dst.val - (W + D * D); set d := rel / D; set f := rel % D
      have hf : f < D := Nat.mod_lt _ (by dsimp only [D]; unfold kasD; omega)
      have hle : (∑ src : Fin (kasWidth Ecap),
          if W + d * D ≤ src.val ∧ src.val < W + d * D + f then 1 else 0) ≤ f := by
        have hrew : ∀ src : Fin (kasWidth Ecap),
            (if W + d * D ≤ src.val ∧ src.val < W + d * D + f then 1 else 0) =
              if W + d * D ≤ src.val ∧ src.val - (W + d * D) < f then 1 else 0 := fun src => by
          by_cases hc : W + d * D ≤ src.val ∧ src.val < W + d * D + f
          · have hc' : W + d * D ≤ src.val ∧ src.val - (W + d * D) < f := by omega
            simp [hc, hc']
          · have hc' : ¬ (W + d * D ≤ src.val ∧ src.val - (W + d * D) < f) := by omega
            simp [hc, hc']
        simp_rw [hrew]
        exact sum_ite_sub_range_le (off := W + d * D) (fun r => r < f) (fun _ hr => hr)
      omega
    · simp

/-- Kasteleyn stage `S3a` layered `TC^1` block. -/
@[expose] def kasS3aBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS3aWW Ecap d.val s.val)
    (fun _ => 1) (fun d => kasS3aNeg Ecap d.val) (kasD Ecap + 1) (kasS3a_fanIn Ecap)

theorem kasS3aBlock_eq (Ecap : ℕ) :
    kasS3aBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS3aWW Ecap d.val s.val)
        (fun _ => 1) (fun d => kasS3aNeg Ecap d.val) (kasD Ecap + 1) (kasS3a_fanIn Ecap) := rfl

/-! #### Stage 3b: compute `faceOf[d, f]` in Slot A, carry `present` -/

/-- Kasteleyn stage `S3b` wire-weight function. -/
@[expose] def kasS3bWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < D * D then
      let d := dst / D; let f := dst % D
      (if src = kasOffPres Ecap + d / 2 then 1 else 0) +
      (if src = W + d * D + f then 1 else 0) +
      (if src = W + D * D + d * D + f then 1 else 0)
    else if kasOffPres Ecap ≤ dst ∧ dst < kasOffEven Ecap then
      if src = dst then 1 else 0
    else 0

theorem kasS3bWW_eq (Ecap dst src : ℕ) :
    kasS3bWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < D * D then
          let d := dst / D; let f := dst % D
          (if src = kasOffPres Ecap + d / 2 then 1 else 0) +
          (if src = W + d * D + f then 1 else 0) +
          (if src = W + D * D + d * D + f then 1 else 0)
        else if kasOffPres Ecap ≤ dst ∧ dst < kasOffEven Ecap then
          if src = dst then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S3b` gate-threshold function. -/
@[expose] def kasS3bTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else if dst < kasD Ecap * kasD Ecap then 3 else 1

theorem kasS3bTh_eq (Ecap dst : ℕ) :
    kasS3bTh Ecap dst =
      if Ecap = 0 then 1
      else if dst < kasD Ecap * kasD Ecap then 3 else 1 := rfl

theorem kasS3b_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS3bWW Ecap dst.val src.val) ≤ 3 := by
  unfold kasS3bWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs with h1 h2
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have a := sum_ite_eq_le_one (W := kasWidth Ecap) (kasOffPres Ecap + dst.val / kasD Ecap / 2)
      have b := sum_ite_eq_le_one (W := kasWidth Ecap)
        (kasWimm Ecap + dst.val / kasD Ecap * kasD Ecap + dst.val % kasD Ecap)
      have c := sum_ite_eq_le_one (W := kasWidth Ecap)
        (kasWimm Ecap + kasD Ecap * kasD Ecap + dst.val / kasD Ecap * kasD Ecap +
          dst.val % kasD Ecap)
      omega
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · simp

/-- Kasteleyn stage `S3b` layered `TC^1` block. -/
@[expose] def kasS3bBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS3bWW Ecap d.val s.val)
    (fun d => kasS3bTh Ecap d.val) (fun _ => false) 3 (kasS3b_fanIn Ecap)

theorem kasS3bBlock_eq (Ecap : ℕ) :
    kasS3bBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS3bWW Ecap d.val s.val)
        (fun d => kasS3bTh Ecap d.val) (fun _ => false) 3 (kasS3b_fanIn Ecap) := rfl

/-! #### Stage 4a: carry Slots A,B; compute `isFaceId`, `cntCmp`, `dartBridge` in bank 1 -/

/-- Kasteleyn stage `S4a` wire-layout offset `OffCnt`. -/
@[expose] def kasS4aOffCnt (Ecap : ℕ) : ℕ := kasWimm Ecap + kasD Ecap

theorem kasS4aOffCnt_eq (Ecap : ℕ) : kasS4aOffCnt Ecap = kasWimm Ecap + kasD Ecap := rfl

/-- Kasteleyn stage `S4a` wire-layout offset `OffBr`. -/
@[expose] def kasS4aOffBr (Ecap : ℕ) : ℕ :=
  kasWimm Ecap + kasD Ecap + kasD Ecap * (kasD Ecap + 1) * 2

theorem kasS4aOffBr_eq (Ecap : ℕ) :
    kasS4aOffBr Ecap = kasWimm Ecap + kasD Ecap + kasD Ecap * (kasD Ecap + 1) * 2 := rfl

/-- Kasteleyn stage `S4a` wire-weight function. -/
@[expose] def kasS4aWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffEven Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < W + D then
      let f := dst - W
      if src < D * D ∧ src % D = f then 1 else 0
    else if kasS4aOffCnt Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap then
      let f := (dst - kasS4aOffCnt Ecap) / 2 / (D + 1)
      if src < D * D ∧ src % D = f ∧ src / D % 2 = 1 then 1 else 0
    else if kasS4aOffBr Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap + D * D * D then
      let rel := dst - kasS4aOffBr Ecap
      let g := rel % D; let f := rel / D % D; let d := rel / D / D
      (if src = d * D + f then 1 else 0) + (if src = revDartIdx d * D + g then 1 else 0)
    else 0

theorem kasS4aWW_eq (Ecap dst src : ℕ) :
    kasS4aWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffEven Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < W + D then
          let f := dst - W
          if src < D * D ∧ src % D = f then 1 else 0
        else if kasS4aOffCnt Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap then
          let f := (dst - kasS4aOffCnt Ecap) / 2 / (D + 1)
          if src < D * D ∧ src % D = f ∧ src / D % 2 = 1 then 1 else 0
        else if kasS4aOffBr Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap + D * D * D then
          let rel := dst - kasS4aOffBr Ecap
          let g := rel % D; let f := rel / D % D; let d := rel / D / D
          (if src = d * D + f then 1 else 0) + (if src = revDartIdx d * D + g then 1 else 0)
        else 0 := rfl

/-- Kasteleyn stage `S4a` gate-threshold function. -/
@[expose] def kasS4aTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap
    if kasS4aOffCnt Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap then
      let rel := dst - kasS4aOffCnt Ecap
      let side := rel % 2; let c := rel / 2 % (D + 1)
      if side = 0 then c else c + 1
    else if kasS4aOffBr Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap + D * D * D then 2
    else 1

theorem kasS4aTh_eq (Ecap dst : ℕ) :
    kasS4aTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap
        if kasS4aOffCnt Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap then
          let rel := dst - kasS4aOffCnt Ecap
          let side := rel % 2; let c := rel / 2 % (D + 1)
          if side = 0 then c else c + 1
        else if kasS4aOffBr Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap + D * D * D then 2
        else 1 := rfl

/-- Kasteleyn stage `S4a` gate-negation flag. -/
@[expose] def kasS4aNeg (Ecap dst : ℕ) : Bool :=
  if Ecap = 0 then false
  else if kasS4aOffCnt Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap then
    decide ((dst - kasS4aOffCnt Ecap) % 2 = 1)
  else false

theorem kasS4aNeg_eq (Ecap dst : ℕ) :
    kasS4aNeg Ecap dst =
      if Ecap = 0 then false
      else if kasS4aOffCnt Ecap ≤ dst ∧ dst < kasS4aOffBr Ecap then
        decide ((dst - kasS4aOffCnt Ecap) % 2 = 1)
      else false := rfl

theorem kasS4a_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS4aWW Ecap dst.val src.val) ≤ kasD Ecap + 2 := by
  unfold kasS4aWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hD : 0 < kasD Ecap := by unfold kasD; omega
    split_ifs with h1 h2 h3 h4
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · rw [← Finset.card_filter]
      have hmap : ∀ a ∈ (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
          src.val < kasD Ecap * kasD Ecap ∧ src.val % kasD Ecap = dst.val - kasWimm Ecap),
          a.val / kasD Ecap ∈ Finset.range (kasD Ecap) := fun a ha =>
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_filter.mp ha).2.1)
      have hinj : Set.InjOn (fun a : Fin (kasWidth Ecap) => a.val / kasD Ecap)
          (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
            src.val < kasD Ecap * kasD Ecap ∧ src.val % kasD Ecap = dst.val - kasWimm Ecap) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha2 := (Finset.mem_filter.mp ha).2.2
        have hb2 := (Finset.mem_filter.mp hb).2.2
        have ea := Nat.div_add_mod a.val (kasD Ecap)
        have eb := Nat.div_add_mod b.val (kasD Ecap)
        rw [heq, ha2, ← hb2] at ea
        exact Fin.ext (by omega)
      calc (Finset.univ.filter _).card
          ≤ (Finset.range (kasD Ecap)).card := Finset.card_le_card_of_injOn _ hmap hinj
        _ = kasD Ecap := Finset.card_range _
        _ ≤ kasD Ecap + 2 := by omega
    · rw [← Finset.card_filter]
      have hmap : ∀ a ∈ (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
          src.val < kasD Ecap * kasD Ecap ∧
            src.val % kasD Ecap = (dst.val - kasS4aOffCnt Ecap) / 2 / (kasD Ecap + 1) ∧
            src.val / kasD Ecap % 2 = 1),
          a.val / kasD Ecap ∈ Finset.range (kasD Ecap) := fun a ha =>
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_filter.mp ha).2.1)
      have hinj : Set.InjOn (fun a : Fin (kasWidth Ecap) => a.val / kasD Ecap)
          (Finset.univ.filter fun src : Fin (kasWidth Ecap) =>
            src.val < kasD Ecap * kasD Ecap ∧
              src.val % kasD Ecap = (dst.val - kasS4aOffCnt Ecap) / 2 / (kasD Ecap + 1) ∧
              src.val / kasD Ecap % 2 = 1) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha2 := (Finset.mem_filter.mp ha).2.2.1
        have hb2 := (Finset.mem_filter.mp hb).2.2.1
        have ea := Nat.div_add_mod a.val (kasD Ecap)
        have eb := Nat.div_add_mod b.val (kasD Ecap)
        rw [heq, ha2, ← hb2] at ea
        exact Fin.ext (by omega)
      calc (Finset.univ.filter _).card
          ≤ (Finset.range (kasD Ecap)).card := Finset.card_le_card_of_injOn _ hmap hinj
        _ = kasD Ecap := Finset.card_range _
        _ ≤ kasD Ecap + 2 := by omega
    · rw [Finset.sum_add_distrib]
      have a := sum_ite_eq_le_one (W := kasWidth Ecap)
        ((dst.val - kasS4aOffBr Ecap) / kasD Ecap / kasD Ecap * kasD Ecap +
          (dst.val - kasS4aOffBr Ecap) / kasD Ecap % kasD Ecap)
      have b := sum_ite_eq_le_one (W := kasWidth Ecap)
        (revDartIdx ((dst.val - kasS4aOffBr Ecap) / kasD Ecap / kasD Ecap) * kasD Ecap +
          (dst.val - kasS4aOffBr Ecap) % kasD Ecap)
      omega
    · simp

/-- Kasteleyn stage `S4a` layered `TC^1` block. -/
@[expose] def kasS4aBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS4aWW Ecap d.val s.val)
    (fun d => kasS4aTh Ecap d.val) (fun d => kasS4aNeg Ecap d.val)
    (kasD Ecap + 2) (kasS4a_fanIn Ecap)

theorem kasS4aBlock_eq (Ecap : ℕ) :
    kasS4aBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS4aWW Ecap d.val s.val)
        (fun d => kasS4aTh Ecap d.val) (fun d => kasS4aNeg Ecap d.val)
        (kasD Ecap + 2) (kasS4a_fanIn Ecap) := rfl

/-! #### Stage 4b: carry Slots A,B; compute `cntEqEven[f, c]` and `dualAdj[f, g]` in bank 1 -/

/-- Kasteleyn stage `S4b` wire-layout offset `OffAdj`. -/
@[expose] def kasS4bOffAdj (Ecap : ℕ) : ℕ := kasWimm Ecap + kasD Ecap * (kasD Ecap + 1)

theorem kasS4bOffAdj_eq (Ecap : ℕ) :
    kasS4bOffAdj Ecap = kasWimm Ecap + kasD Ecap * (kasD Ecap + 1) := rfl

/-- Kasteleyn stage `S4b` wire-weight function. -/
@[expose] def kasS4bWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffEven Ecap then
      if src = dst then 1 else 0
    else if W ≤ dst ∧ dst < kasS4bOffAdj Ecap then
      let rel := dst - W; let f := rel / (D + 1); let c := rel % (D + 1)
      if c % 2 = 0 then
        (if src = W + f then 1 else 0) +
        (if src = kasS4aOffCnt Ecap + rel * 2 then 1 else 0) +
        (if src = kasS4aOffCnt Ecap + rel * 2 + 1 then 1 else 0)
      else 0
    else if kasS4bOffAdj Ecap ≤ dst ∧ dst < kasS4bOffAdj Ecap + D * D then
      let rel := dst - kasS4bOffAdj Ecap; let f := rel / D; let g := rel % D
      if f ≠ g ∧ kasS4aOffBr Ecap ≤ src ∧ src < kasS4aOffBr Ecap + D * D * D ∧
          (src - kasS4aOffBr Ecap) % (D * D) = rel then 1 else 0
    else 0

theorem kasS4bWW_eq (Ecap dst src : ℕ) :
    kasS4bWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffEven Ecap then
          if src = dst then 1 else 0
        else if W ≤ dst ∧ dst < kasS4bOffAdj Ecap then
          let rel := dst - W; let f := rel / (D + 1); let c := rel % (D + 1)
          if c % 2 = 0 then
            (if src = W + f then 1 else 0) +
            (if src = kasS4aOffCnt Ecap + rel * 2 then 1 else 0) +
            (if src = kasS4aOffCnt Ecap + rel * 2 + 1 then 1 else 0)
          else 0
        else if kasS4bOffAdj Ecap ≤ dst ∧ dst < kasS4bOffAdj Ecap + D * D then
          let rel := dst - kasS4bOffAdj Ecap; let f := rel / D; let g := rel % D
          if f ≠ g ∧ kasS4aOffBr Ecap ≤ src ∧ src < kasS4aOffBr Ecap + D * D * D ∧
              (src - kasS4aOffBr Ecap) % (D * D) = rel then 1 else 0
        else 0 := rfl

/-- Kasteleyn stage `S4b` gate-threshold function. -/
@[expose] def kasS4bTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst ∧ dst < kasS4bOffAdj Ecap then
      if (dst - W) % (D + 1) % 2 = 0 then 3 else 1
    else 1

theorem kasS4bTh_eq (Ecap dst : ℕ) :
    kasS4bTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst ∧ dst < kasS4bOffAdj Ecap then
          if (dst - W) % (D + 1) % 2 = 0 then 3 else 1
        else 1 := rfl

theorem card_filter_mod_slice_le (W off D rem : ℕ) (P : Fin W → Prop) [DecidablePred P]
    (hP : ∀ src : Fin W, P src →
      off ≤ src.val ∧ src.val < off + D * D * D ∧ (src.val - off) % (D * D) = rem) :
    (Finset.univ.filter P).card ≤ D := by
  have hmap : ∀ a ∈ Finset.univ.filter P, (a.val - off) / (D * D) ∈ Finset.range D := fun a ha => by
    have ⟨h1, h2, _⟩ := hP a (Finset.mem_filter.mp ha).2
    have hlt : a.val - off < D * (D * D) := by
      have : D * D * D = D * (D * D) := by ring
      omega
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (mul_comm D (D * D) ▸ hlt))
  have hinj : Set.InjOn (fun a : Fin W => (a.val - off) / (D * D)) (Finset.univ.filter P) := by
    intro a ha b hb heq
    dsimp only at heq
    have ⟨ha1, _, ha2⟩ := hP a (Finset.mem_filter.mp ha).2
    have ⟨hb1, _, hb2⟩ := hP b (Finset.mem_filter.mp hb).2
    have ea := Nat.div_add_mod (a.val - off) (D * D)
    have eb := Nat.div_add_mod (b.val - off) (D * D)
    rw [heq, ha2, ← hb2] at ea
    exact Fin.ext (by omega)
  calc (Finset.univ.filter P).card
      ≤ (Finset.range D).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = D := Finset.card_range _

theorem kasS4b_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS4bWW Ecap dst.val src.val) ≤ kasD Ecap + 3 := by
  unfold kasS4bWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hD : 0 < kasD Ecap := by unfold kasD; omega
    split_ifs with h1 h2 h3 h4
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have a := sum_ite_eq_le_one (W := kasWidth Ecap)
        (kasWimm Ecap + (dst.val - kasWimm Ecap) / (kasD Ecap + 1))
      have b := sum_ite_eq_le_one (W := kasWidth Ecap)
        (kasS4aOffCnt Ecap + (dst.val - kasWimm Ecap) * 2)
      have c := sum_ite_eq_le_one (W := kasWidth Ecap)
        (kasS4aOffCnt Ecap + (dst.val - kasWimm Ecap) * 2 + 1)
      omega
    · simp
    · rw [← Finset.card_filter]
      exact (card_filter_mod_slice_le (kasWidth Ecap) (kasS4aOffBr Ecap) (kasD Ecap)
        (dst.val - kasS4bOffAdj Ecap) _ fun _ h => h.2).trans (by omega)
    · simp

/-- Kasteleyn stage `S4b` layered `TC^1` block. -/
@[expose] def kasS4bBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS4bWW Ecap d.val s.val)
    (fun d => kasS4bTh Ecap d.val) (fun _ => false) (kasD Ecap + 3) (kasS4b_fanIn Ecap)

theorem kasS4bBlock_eq (Ecap : ℕ) :
    kasS4bBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS4bWW Ecap d.val s.val)
        (fun d => kasS4bTh Ecap d.val) (fun _ => false) (kasD Ecap + 3) (kasS4b_fanIn Ecap) := rfl

/-! #### Stage 4c: carry Slots A,B; write `faceEvenBase` (Slot C); setup `parRep (D+1)` banks -/

/-- Kasteleyn stage `S4c` wire-weight function. -/
@[expose] def kasS4cWW (Ecap dst src : ℕ) : ℕ :=
  if Ecap = 0 then 0
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if dst < kasOffEven Ecap then
      if src = dst then 1 else 0
    else if kasOffEven Ecap ≤ dst ∧ dst < kasOffPE Ecap then
      let f := dst - kasOffEven Ecap
      if W + f * (D + 1) ≤ src ∧ src < W + (f + 1) * (D + 1) then 1 else 0
    else if W ≤ dst then
      let t := (dst - W) / W; let w := (dst - W) % W
      if t ≤ D ∧ w < 2 ^ kasL Ecap * D * D then
        let g := w % D; let f := w / D % D; let q := w / D / D
        if q < t ∧ f ≠ g then
          if src = kasS4bOffAdj Ecap + f * D + g then 1 else 0
        else 0
      else 0
    else 0

theorem kasS4cWW_eq (Ecap dst src : ℕ) :
    kasS4cWW Ecap dst src =
      if Ecap = 0 then 0
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if dst < kasOffEven Ecap then
          if src = dst then 1 else 0
        else if kasOffEven Ecap ≤ dst ∧ dst < kasOffPE Ecap then
          let f := dst - kasOffEven Ecap
          if W + f * (D + 1) ≤ src ∧ src < W + (f + 1) * (D + 1) then 1 else 0
        else if W ≤ dst then
          let t := (dst - W) / W; let w := (dst - W) % W
          if t ≤ D ∧ w < 2 ^ kasL Ecap * D * D then
            let g := w % D; let f := w / D % D; let q := w / D / D
            if q < t ∧ f ≠ g then
              if src = kasS4bOffAdj Ecap + f * D + g then 1 else 0
            else 0
          else 0
        else 0 := rfl

/-- Kasteleyn stage `S4c` gate-threshold function. -/
@[expose] def kasS4cTh (Ecap dst : ℕ) : ℕ :=
  if Ecap = 0 then 1
  else
    let D := kasD Ecap; let W := kasWimm Ecap
    if W ≤ dst then
      let t := (dst - W) / W; let w := (dst - W) % W
      if t ≤ D ∧ w < 2 ^ kasL Ecap * D * D then
        let g := w % D; let f := w / D % D
        if f = g then 0 else 1
      else 1
    else 1

theorem kasS4cTh_eq (Ecap dst : ℕ) :
    kasS4cTh Ecap dst =
      if Ecap = 0 then 1
      else
        let D := kasD Ecap; let W := kasWimm Ecap
        if W ≤ dst then
          let t := (dst - W) / W; let w := (dst - W) % W
          if t ≤ D ∧ w < 2 ^ kasL Ecap * D * D then
            let g := w % D; let f := w / D % D
            if f = g then 0 else 1
          else 1
        else 1 := rfl

theorem kasS4c_fanIn (Ecap : ℕ) (dst : Fin (kasWidth Ecap)) :
    (∑ src : Fin (kasWidth Ecap), kasS4cWW Ecap dst.val src.val) ≤ kasD Ecap + 1 := by
  unfold kasS4cWW
  by_cases h0 : Ecap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split_ifs with h1 h2 h3 h4 h5
    · exact (sum_ite_eq_le_one dst.val).trans (by omega)
    · set D := kasD Ecap; set W := kasWimm Ecap; set f := dst.val - kasOffEven Ecap
      have hrew : ∀ src : Fin (kasWidth Ecap),
          (if W + f * (D + 1) ≤ src.val ∧ src.val < W + (f + 1) * (D + 1) then 1 else 0) =
            if W + f * (D + 1) ≤ src.val ∧ src.val - (W + f * (D + 1)) < D + 1 then 1 else 0 :=
        fun src => by
          have hmul : (f + 1) * (D + 1) = f * (D + 1) + (D + 1) := by ring
          by_cases hc : W + f * (D + 1) ≤ src.val ∧ src.val < W + (f + 1) * (D + 1)
          · have hc' : W + f * (D + 1) ≤ src.val ∧ src.val - (W + f * (D + 1)) < D + 1 := by omega
            rw [ite_eq_left hc, ite_eq_left hc']
          · have hc' : ¬ (W + f * (D + 1) ≤ src.val ∧ src.val - (W + f * (D + 1)) < D + 1) := by
              omega
            rw [ite_eq_right hc, ite_eq_right hc']
      simp_rw [hrew]
      exact sum_ite_sub_range_le (off := W + f * (D + 1)) (fun r => r < D + 1) (fun _ hr => hr)
    · exact (sum_ite_eq_le_one _).trans (by omega)
    · simp
    · simp
    · simp

/-- Kasteleyn stage `S4c` layered `TC^1` block. -/
@[expose] def kasS4cBlock (Ecap : ℕ) : LayeredBlock (kasWidth Ecap) :=
  LayeredBlock.oneLayer (fun d s => kasS4cWW Ecap d.val s.val)
    (fun d => kasS4cTh Ecap d.val) (fun _ => false) (kasD Ecap + 1) (kasS4c_fanIn Ecap)

theorem kasS4cBlock_eq (Ecap : ℕ) :
    kasS4cBlock Ecap =
      LayeredBlock.oneLayer (fun d s => kasS4cWW Ecap d.val s.val)
        (fun d => kasS4cTh Ecap d.val) (fun _ => false) (kasD Ecap + 1) (kasS4c_fanIn Ecap) := rfl


end KasLayers

end Papers.arxiv_2512_09374
