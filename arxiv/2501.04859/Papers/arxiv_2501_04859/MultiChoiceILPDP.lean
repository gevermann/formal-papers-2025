/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.MultiChoiceILP
public import Papers.arxiv_2501_04859.MultiChoiceILPSlack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Layered-Graph DP for Multi-Choice Integer Programming

This module implements the padded pull-style dynamic program (`solveRawMCILPPad`) on the layered
DAG of Section 3.1 (`main.tex:405-482`) and proves its exact correctness (`solveRawMCILPPad_spec`)
using `MultiChoiceILP.isFeasibleEq_pathVector` and `MultiChoiceILP.lemma_steinitz_path`
(Lemma `lem:steinitz-path`). It also implements the raw inequality-to-equality reduction
(`rawReduceLeToEq`) and solver (`solveRawMCILPLePad`) for Corollary `cor:ilp2`
(`main.tex:484-512`).

Every subroutine is expressed via simple list folds and maps with explicit size bounds so that
`MultiChoiceILPComplexity.lean` directly certifies polynomial-time computability on a multi-tape
Turing machine in the input length plus the unary padding parameter `pad`.

## Main definitions

* `Papers.arxiv_2501_04859.decodeDigits`, `Papers.arxiv_2501_04859.encodeDigits`:
  LSB-first base-`W` radix encoding of `d`-dimensional offset vectors.
* `Papers.arxiv_2501_04859.rawLayerCenter`, `Papers.arxiv_2501_04859.offsetEncode`,
  `Papers.arxiv_2501_04859.offsetDecode`: layered-graph state encoding around `layerCenter k`.
* `Papers.arxiv_2501_04859.solveRawMCILPPad`: padded pull-style layered-graph DP for equality
  Multi-Choice ILP (`thm:ilp`).
* `Papers.arxiv_2501_04859.rawReduceLeToEq`, `Papers.arxiv_2501_04859.solveRawMCILPLePad`:
  raw slack reduction and padded DP solver for inequality Multi-Choice ILP (`cor:ilp2`).

## Main results

* `Papers.arxiv_2501_04859.solveRawMCILPPad_spec`: exact optimality and infeasibility certificate
  for `solveRawMCILPPad` once `pad ≥ max ((8 * I.d * I.Δ * I.numParts + 1) ^ I.d)
  (I.totalTarget + 1)`.
* `Papers.arxiv_2501_04859.rawReduceLeToEq_toRaw`: exact agreement between `rawReduceLeToEq` and
  `MultiChoiceILP.reduceLeToEq`.
* `Papers.arxiv_2501_04859.solveRawMCILPLePad_spec`: exact optimality and infeasibility
  certificate for `solveRawMCILPLePad` (Corollary `cor:ilp2`).
-/

public section

namespace Papers.arxiv_2501_04859

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### 1. Base-`W` Radix Encoding for `d`-Dimensional Offset Vectors -/

/-- Decode a natural number `idx` into `d` LSB-first base-`W` digits. -/
def decodeDigits : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | d + 1, W, idx => (idx % W) :: decodeDigits d W (idx / W)

/-- Encode a list of LSB-first base-`W` digits into a natural number. -/
def encodeDigits (W : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + W * encodeDigits W rest

/-- Iterative form of `decodeDigits` (used for multi-tape TM complexity). -/
@[expose]
def decodeDigitsIter (d W idx : ℕ) : List ℕ :=
  ((fun p : ℕ × List ℕ => (p.1 / W, (p.1 % W) :: p.2))^[d] (idx, [])).2.reverse

/-- Iterative fold form of `encodeDigits` (used for multi-tape TM complexity). -/
@[expose]
def encodeDigitsFold (W : ℕ) (ds : List ℕ) : ℕ :=
  ds.reverse.foldl (fun acc a => acc * W + a) 0

theorem decodeDigits_length (d W idx : ℕ) : (decodeDigits d W idx).length = d := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih => simp [decodeDigits, ih]

theorem decodeDigits_getD (d W idx r : ℕ) (hr : r < d) :
    (decodeDigits d W idx).getD r 0 = (idx / W ^ r) % W := by
  induction d generalizing idx r with
  | zero => omega
  | succ d ih =>
    cases r with
    | zero => simp [decodeDigits]
    | succ r =>
      simp only [decodeDigits, List.getD_cons_succ, ih (idx / W) r (by omega),
        Nat.div_div_eq_div_mul, pow_succ']

theorem decodeDigits_lt {d W idx : ℕ} (hW : 0 < W) {a : ℕ} (ha : a ∈ decodeDigits d W idx) :
    a < W := by
  induction d generalizing idx with
  | zero => simp [decodeDigits] at ha
  | succ d ih =>
    simp only [decodeDigits, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact Nat.mod_lt _ hW
    · exact ih hrest

theorem encodeDigits_decodeDigits (d W idx : ℕ) :
    encodeDigits W (decodeDigits d W idx) = idx % W ^ d := by
  induction d generalizing idx with
  | zero => simp [decodeDigits, encodeDigits, Nat.mod_one]
  | succ d ih =>
    simp only [decodeDigits, encodeDigits, ih, pow_succ']
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · simp
    · have hpow_pos : 0 < W ^ d := Nat.pow_pos hW
      have hdiv_mod : idx = W * (idx / W) + idx % W := (Nat.div_add_mod idx W).symm
      have hq_div_mod : idx / W = W ^ d * (idx / W / W ^ d) + idx / W % W ^ d :=
        (Nat.div_add_mod (idx / W) (W ^ d)).symm
      have hidx_eq :
          idx = idx % W + W * (idx / W % W ^ d) + (W * W ^ d) * (idx / W / W ^ d) := by
        calc idx = W * (idx / W) + idx % W := hdiv_mod
          _ = W * (W ^ d * (idx / W / W ^ d) + idx / W % W ^ d) + idx % W := by rw [← hq_div_mod]
          _ = idx % W + W * (idx / W % W ^ d) + (W * W ^ d) * (idx / W / W ^ d) := by ring
      have hlt : idx % W + W * (idx / W % W ^ d) < W * W ^ d := by
        have h1 : idx % W < W := Nat.mod_lt _ hW
        have h2 : idx / W % W ^ d < W ^ d := Nat.mod_lt _ hpow_pos
        have h3 : W * (idx / W % W ^ d) + W ≤ W * W ^ d := by nlinarith
        omega
      conv_rhs => rw [hidx_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem encodeDigits_decodeDigits_of_lt {d W idx : ℕ} (hidx : idx < W ^ d) :
    encodeDigits W (decodeDigits d W idx) = idx := by
  rw [encodeDigits_decodeDigits, Nat.mod_eq_of_lt hidx]

theorem encodeDigits_lt {W : ℕ} {ds : List ℕ} (hds : ∀ a ∈ ds, a < W) :
    encodeDigits W ds < W ^ ds.length := by
  induction ds with
  | nil => simp [encodeDigits]
  | cons a rest ih =>
    have ha : a < W := hds a (by simp)
    have hrest : encodeDigits W rest < W ^ rest.length :=
      ih fun b hb => hds b (by simp [hb])
    simp only [encodeDigits, List.length_cons, pow_succ']
    have hW : 1 ≤ W := Nat.pos_of_ne_zero (by omega)
    have h1 : W * encodeDigits W rest + W ≤ W * W ^ rest.length := by
      have : encodeDigits W rest + 1 ≤ W ^ rest.length := hrest
      nlinarith
    omega

theorem decodeDigits_encodeDigits {W : ℕ} {ds : List ℕ} (hds : ∀ a ∈ ds, a < W) :
    decodeDigits ds.length W (encodeDigits W ds) = ds := by
  induction ds with
  | nil => rfl
  | cons a rest ih =>
    have ha : a < W := hds a (by simp)
    have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have hrest : ∀ b ∈ rest, b < W := fun b hb => hds b (by simp [hb])
    simp only [List.length_cons, encodeDigits, decodeDigits]
    have hmod : (a + W * encodeDigits W rest) % W = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : (a + W * encodeDigits W rest) / W = encodeDigits W rest := by
      rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt ha, zero_add]
    rw [hmod, hdiv, ih hrest]

theorem decodeDigitsIter_eq (d W idx : ℕ) : decodeDigitsIter d W idx = decodeDigits d W idx := by
  unfold decodeDigitsIter
  have hgen : ∀ (k q : ℕ) (acc : List ℕ),
      (((fun p : ℕ × List ℕ => (p.1 / W, (p.1 % W) :: p.2))^[k] (q, acc)).2).reverse =
        acc.reverse ++ decodeDigits k W q := by
    intro k
    induction k with
    | zero => intro q acc; simp [decodeDigits]
    | succ k ih =>
      intro q acc
      rw [Function.iterate_succ_apply]
      dsimp only
      rw [ih (q / W) ((q % W) :: acc)]
      simp [decodeDigits, List.append_assoc]
  simpa using hgen d idx []

theorem encodeDigitsFold_eq (W : ℕ) (ds : List ℕ) : encodeDigitsFold W ds = encodeDigits W ds := by
  unfold encodeDigitsFold
  induction ds with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, encodeDigits,
      ih]
    ring

/-! ### 2. Layered-Graph Center, Box Encoding, and DP Transitions -/

/-- Raw layer center vector `center_k(r) = truncDiv (bpNum bps k * b_r) (bpDen targets bps k)`. -/
@[expose]
def rawLayerCenter (b : List ℤ) (targets : List ℕ) (bps : List (ℕ × ℕ)) (k : ℕ) : List ℤ :=
  let num : ℤ := (bpNum bps k : ℤ)
  let den : ℕ := bpDen targets bps k
  b.map fun br => truncDiv (num * br) den

/-- Encode a `d`-vector `z : List ℤ` relative to `center` and radius `R` as a base-`(2R+1)` index
in `[0, (2R+1)^d)`, returning `none` if any coordinate lies outside `[center_r - R, center_r + R]`.
-/
@[expose]
def offsetEncode (d R : ℕ) (center z : List ℤ) : Option ℕ :=
  let diffs := (List.range d).map fun r => z.getD r 0 - center.getD r 0 + (R : ℤ)
  if diffs.all fun v => decide (0 ≤ v) && decide (v ≤ (2 * R : ℤ)) then
    some (encodeDigitsFold (2 * R + 1) (diffs.map Int.toNat))
  else
    none

/-- Decode a base-`(2R+1)` index `idx` relative to `center` and radius `R` into a `d`-vector
`z : List ℤ`. -/
@[expose]
def offsetDecode (d R : ℕ) (center : List ℤ) (idx : ℕ) : List ℤ :=
  let digits := decodeDigitsIter d (2 * R + 1) idx
  (List.range d).map fun r => center.getD r 0 + (digits.getD r 0 : ℤ) - (R : ℤ)

/-- Keep the higher-weight DP entry between two `Option (ℤ × List ℕ)` candidates. -/
@[expose]
def bestDPEntry (a b : Option (ℤ × List ℕ)) : Option (ℤ × List ℕ) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some p, some q => if p.1 < q.1 then some q else some p

/-- Initial DP table at layer `k = 0`: `some (0, [])` at the index encoding `0 ∈ ℤ^d`, and `none`
elsewhere. -/
@[expose]
def initMCILPDP (d R M : ℕ) : List (Option (ℤ × List ℕ)) :=
  let idx0 := encodeDigitsFold (2 * R + 1) (List.replicate d R)
  (List.range M).map fun idx => if idx == idx0 then some (0, []) else none

/-- Pull-style DP computation of one entry at layer `k + 1` and vertex index `idx`. -/
@[expose]
def mcilpDPEntry (d R : ℕ) (cols : List (List ℤ)) (c : List ℤ)
    (centerPrev centerNext : List ℤ) (cands : List ℕ)
    (prevDP : List (Option (ℤ × List ℕ))) (idx : ℕ) : Option (ℤ × List ℕ) :=
  let zNext := offsetDecode d R centerNext idx
  cands.foldl (fun acc j =>
    let col := cols.getD j []
    let zPrev := (List.range d).map fun r => zNext.getD r 0 - col.getD r 0
    match offsetEncode d R centerPrev zPrev with
    | none => acc
    | some prevIdx =>
      match prevDP.getD prevIdx none with
      | none => acc
      | some (prevW, prevSeq) =>
        bestDPEntry acc (some (prevW + c.getD j 0, j :: prevSeq))) none

/-- One pull-style layer transition from layer `k` to layer `k + 1`. -/
@[expose]
def mcilpDPStep (d R M numParts : ℕ) (b : List ℤ) (cols : List (List ℤ)) (c : List ℤ)
    (part capT : List ℕ) (bps : List (ℕ × ℕ))
    (prevDP : List (Option (ℤ × List ℕ))) (k : ℕ) : List (Option (ℤ × List ℕ)) :=
  let blk := (bps.getD k (0, 0)).1
  let cands := (List.range cols.length).filter fun j => part.getD j numParts == blk
  let centerPrev := rawLayerCenter b capT bps k
  let centerNext := rawLayerCenter b capT bps (k + 1)
  (List.range M).map fun idx =>
    mcilpDPEntry d R cols c centerPrev centerNext cands prevDP idx

/-- **Padded Multi-Choice ILP Solver (`thm:ilp`, `main.tex:190-196`, `405-482`)**:
runs pull-style longest-path dynamic programming over the layered Steinitz DAG using at most
`pad` states per layer and capping each block target by `pad`. When
`pad ≥ max ((8 * I.d * I.Δ * I.numParts + 1) ^ I.d) (I.totalTarget + 1)`, returns `some x` for an
optimal feasible integer solution `x` (or `none` iff infeasible). -/
@[expose]
def solveRawMCILPPad (raw : RawMCILP) (pad : ℕ) : Option (List ℕ) :=
  let Δ := raw.1.2
  let b := raw.2.1.1
  let cols := raw.2.1.2
  let c := raw.2.2.1
  let part := raw.2.2.2.1
  let targets := raw.2.2.2.2
  let d := b.length
  let n := cols.length
  let numParts := targets.length
  let R := 4 * d * Δ * numParts
  let W := 2 * R + 1
  let capT := targets.map (min pad)
  let bps := sortedBreakpoints capT
  let tCap := bps.length
  let M := min pad (W ^ d)
  let initDP := initMCILPDP d R M
  let finalDP := (List.range tCap).foldl
    (mcilpDPStep d R M numParts b cols c part capT bps) initDP
  let centerT := rawLayerCenter b capT bps tCap
  match offsetEncode d R centerT b with
  | none => none
  | some idxB =>
    match finalDP.getD idxB none with
    | none => none
    | some (_, revSeq) => some ((List.range n).map fun j => revSeq.count j)

/-! ### 3. Lemmas for `offsetEncode`, `offsetDecode`, and `bestDPEntry` -/

theorem offsetDecode_length (d R : ℕ) (center : List ℤ) (idx : ℕ) :
    (offsetDecode d R center idx).length = d := by
  simp [offsetDecode]

theorem offsetDecode_getD (d R : ℕ) (center : List ℤ) (idx r : ℕ) (hr : r < d) :
    (offsetDecode d R center idx).getD r 0 =
      center.getD r 0 + ((decodeDigits d (2 * R + 1) idx).getD r 0 : ℤ) - (R : ℤ) := by
  unfold offsetDecode
  rw [list_getD_eq_getElem _ (by simp [hr])]
  simp [decodeDigitsIter_eq]

theorem offsetDecode_dist_le {d R idx : ℕ} (center : List ℤ) {r : ℕ} (hr : r < d) :
    ((offsetDecode d R center idx).getD r 0 - center.getD r 0).natAbs ≤ R := by
  rw [offsetDecode_getD d R center idx r hr]
  have hlt : (decodeDigits d (2 * R + 1) idx).getD r 0 < 2 * R + 1 := by
    rw [decodeDigits_getD d (2 * R + 1) idx r hr]
    exact Nat.mod_lt _ (by omega)
  omega

theorem offsetEncode_eq_some_iff (d R : ℕ) (center z : List ℤ) (idx : ℕ) :
    offsetEncode d R center z = some idx ↔
      (∀ r < d, (z.getD r 0 - center.getD r 0).natAbs ≤ R) ∧
      idx = encodeDigits (2 * R + 1)
        ((List.range d).map fun r => (z.getD r 0 - center.getD r 0 + (R : ℤ)).toNat) := by
  unfold offsetEncode
  dsimp only
  rw [encodeDigitsFold_eq]
  have hall :
      (((List.range d).map fun r => z.getD r 0 - center.getD r 0 + (R : ℤ)).all
          fun v => decide (0 ≤ v) && decide (v ≤ (2 * R : ℤ))) = true ↔
        ∀ r < d, (z.getD r 0 - center.getD r 0).natAbs ≤ R := by
    simp only [List.all_eq_true, List.mem_map, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    omega
  by_cases hbox :
      (((List.range d).map fun r => z.getD r 0 - center.getD r 0 + (R : ℤ)).all
          fun v => decide (0 ≤ v) && decide (v ≤ (2 * R : ℤ))) = true
  · simp only [hbox, ↓reduceIte, Option.some.injEq, List.map_map, Function.comp_def]
    exact ⟨fun heq => ⟨hall.mp hbox, heq.symm⟩, fun ⟨_, heq⟩ => heq.symm⟩
  · simp only [hbox, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hdist
    exact absurd (hall.mpr hdist) hbox

theorem offsetEncode_lt_pow {d R : ℕ} {center z : List ℤ} {idx : ℕ}
    (h : offsetEncode d R center z = some idx) :
    idx < (2 * R + 1) ^ d := by
  obtain ⟨hdist, rfl⟩ := (offsetEncode_eq_some_iff d R center z idx).mp h
  have hlt := encodeDigits_lt (W := 2 * R + 1)
    (ds := (List.range d).map fun r => (z.getD r 0 - center.getD r 0 + (R : ℤ)).toNat)
    fun a ha => by
      rcases List.mem_map.mp ha with ⟨r, hr, rfl⟩
      have hrb := hdist r (List.mem_range.mp hr)
      omega
  simpa using hlt

theorem offsetEncode_offsetDecode {d R idx : ℕ} (center : List ℤ)
    (hidx : idx < (2 * R + 1) ^ d) :
    offsetEncode d R center (offsetDecode d R center idx) = some idx := by
  rw [offsetEncode_eq_some_iff]
  refine ⟨fun r hr => offsetDecode_dist_le center hr, ?_⟩
  have hmap :
      ((List.range d).map fun r =>
          ((offsetDecode d R center idx).getD r 0 - center.getD r 0 + (R : ℤ)).toNat) =
        decodeDigits d (2 * R + 1) idx := by
    refine List.ext_getElem ?_ fun r h1 h2 => ?_
    · simp [decodeDigits_length]
    · have hr : r < d := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [offsetDecode_getD d R center idx r hr]
      have hsub :
          center.getD r 0 + ((decodeDigits d (2 * R + 1) idx).getD r 0 : ℤ) - (R : ℤ) -
              center.getD r 0 + (R : ℤ) =
            ((decodeDigits d (2 * R + 1) idx).getD r 0 : ℤ) := by ring
      rw [hsub, Int.toNat_natCast, list_getD_eq_getElem _ h2]
  rw [hmap, encodeDigits_decodeDigits_of_lt hidx]

theorem offsetDecode_offsetEncode_getD {d R idx : ℕ} {center z : List ℤ}
    (h : offsetEncode d R center z = some idx) {r : ℕ} (hr : r < d) :
    (offsetDecode d R center idx).getD r 0 = z.getD r 0 := by
  obtain ⟨hdist, rfl⟩ := (offsetEncode_eq_some_iff d R center z idx).mp h
  let ds := (List.range d).map fun i => (z.getD i 0 - center.getD i 0 + (R : ℤ)).toNat
  have hds_len : ds.length = d := by simp [ds]
  have hds_lt : ∀ a ∈ ds, a < 2 * R + 1 := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    have hi' := hdist i (List.mem_range.mp hi)
    omega
  rw [offsetDecode_getD d R center _ r hr]
  have hdec : decodeDigits d (2 * R + 1) (encodeDigits (2 * R + 1) ds) = ds := by
    rw [← hds_len]
    exact decodeDigits_encodeDigits hds_lt
  rw [hdec]
  have hr_ds : r < ds.length := by simpa [hds_len] using hr
  rw [list_getD_eq_getElem ds hr_ds]
  simp only [ds, List.getElem_map, List.getElem_range]
  have hrb := hdist r hr
  omega

theorem offsetEncode_eq_some_of_dist {d R : ℕ} {center z : List ℤ}
    (hdist : ∀ r < d, (z.getD r 0 - center.getD r 0).natAbs ≤ R) :
    ∃ idx < (2 * R + 1) ^ d,
      offsetEncode d R center z = some idx ∧
      ∀ r < d, (offsetDecode d R center idx).getD r 0 = z.getD r 0 := by
  let idx := encodeDigits (2 * R + 1)
    ((List.range d).map fun r => (z.getD r 0 - center.getD r 0 + (R : ℤ)).toNat)
  have henc : offsetEncode d R center z = some idx :=
    (offsetEncode_eq_some_iff d R center z idx).mpr ⟨hdist, rfl⟩
  exact ⟨idx, offsetEncode_lt_pow henc, henc,
    fun r hr => offsetDecode_offsetEncode_getD henc hr⟩

theorem bestDPEntry_eq_none_iff (a b : Option (ℤ × List ℕ)) :
    bestDPEntry a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [bestDPEntry]
  split_ifs <;> simp

theorem bestDPEntry_mem {a b : Option (ℤ × List ℕ)} {p : ℤ × List ℕ}
    (h : bestDPEntry a b = some p) :
    a = some p ∨ b = some p := by
  cases a <;> cases b <;> dsimp only [bestDPEntry] at h
  · simp at h
  · right; exact h
  · left; exact h
  · split_ifs at h <;> [right; left] <;> exact h

theorem bestDPEntry_ge_left {a b : Option (ℤ × List ℕ)} {pa : ℤ × List ℕ}
    (ha : a = some pa) :
    ∃ p, bestDPEntry a b = some p ∧ pa.1 ≤ p.1 := by
  subst ha
  cases b with
  | none => exact ⟨pa, rfl, le_rfl⟩
  | some pb =>
    dsimp only [bestDPEntry]
    split_ifs with hlt
    · exact ⟨pb, rfl, le_of_lt hlt⟩
    · exact ⟨pa, rfl, le_rfl⟩

theorem bestDPEntry_ge_right {a b : Option (ℤ × List ℕ)} {pb : ℤ × List ℕ}
    (hb : b = some pb) :
    ∃ p, bestDPEntry a b = some p ∧ pb.1 ≤ p.1 := by
  subst hb
  cases a with
  | none => exact ⟨pb, rfl, le_rfl⟩
  | some pa =>
    dsimp only [bestDPEntry]
    split_ifs with hlt
    · exact ⟨pb, rfl, le_rfl⟩
    · exact ⟨pa, rfl, not_lt.mp hlt⟩

/-! ### 4. Inductive Prefix Paths, DP Invariant, and Equality Solver Correctness (`thm:ilp`) -/

/-- A valid `k`-step prefix path (`revSeq` in reverse order, length `k`) in the layered Steinitz
DAG of `I` ending at RHS vector `z : Fin I.d → ℤ` with weight `w : ℤ`. -/
inductive IsPrefixLayeredPath (I : MultiChoiceILP) :
    ℕ → List ℕ → ℤ → (Fin I.d → ℤ) → Prop
  | nil :
      IsPrefixLayeredPath I 0 [] 0 (fun _ => 0)
  | cons {k : ℕ} {revSeq : List ℕ} {w : ℤ} {zPrev : Fin I.d → ℤ} {j : ℕ}
      (hprev : IsPrefixLayeredPath I k revSeq w zPrev)
      (hj : j < I.n)
      (hblk : (I.part ⟨j, hj⟩).val = (I.breakpoints.getD k (0, 0)).1)
      (hbox : ∀ r : Fin I.d,
        (zPrev r + I.A r ⟨j, hj⟩ - I.layerCenter (k + 1) r).natAbs ≤ I.layerRadius) :
      IsPrefixLayeredPath I (k + 1) (j :: revSeq) (w + I.c ⟨j, hj⟩)
        (fun r => zPrev r + I.A r ⟨j, hj⟩)

theorem IsPrefixLayeredPath.dist_le {I : MultiChoiceILP} {k : ℕ} {revSeq : List ℕ} {w : ℤ}
    {z : Fin I.d → ℤ} (h : IsPrefixLayeredPath I k revSeq w z) (r : Fin I.d) :
    (z r - I.layerCenter k r).natAbs ≤ I.layerRadius := by
  cases h with
  | nil =>
    rw [I.layerCenter_zero r]
    simp
  | cons _ _ _ hbox => exact hbox r

theorem IsPrefixLayeredPath.eval_properties {I : MultiChoiceILP} {k : ℕ} {revSeq : List ℕ}
    {w : ℤ} {z : Fin I.d → ℤ} (h : IsPrefixLayeredPath I k revSeq w z)
    (hk : k ≤ I.totalTarget) :
    (∀ r : Fin I.d, I.evalA (fun j => revSeq.count j.val) r = z r) ∧
    I.evalObj (fun j => revSeq.count j.val) = w ∧
    (∀ q : Fin I.numParts,
      ∑ j : Fin I.n with I.part j = q, revSeq.count j.val =
        ((I.breakpoints.take k).filter fun p => p.1 == q.val).length) := by
  induction h with
  | nil =>
    refine ⟨fun r => ?_, ?_, fun q => ?_⟩
    · simp [MultiChoiceILP.evalA_eq]
    · simp [MultiChoiceILP.evalObj_eq]
    · simp
  | @cons k revSeq w zPrev j hprev hj hblk hbox ih =>
    obtain ⟨hA, hObj, hPart⟩ := ih (Nat.le_of_succ_le hk)
    let jFin : Fin I.n := ⟨j, hj⟩
    have hcnt : ∀ i : Fin I.n,
        (j :: revSeq).count i.val = revSeq.count i.val + if i = jFin then 1 else 0 := by
      intro i
      rw [List.count_cons]
      by_cases hij : i = jFin
      · subst hij; simp [jFin]
      · have hne : j ≠ i.val := fun heq => hij (Fin.ext heq.symm)
        simp [hij, beq_eq_false_iff_ne.mpr hne]
    refine ⟨fun r => ?_, ?_, fun q => ?_⟩
    · rw [I.evalA_eq]
      have hsplit :
          ∑ i : Fin I.n, I.A r i * (((j :: revSeq).count i.val : ℕ) : ℤ) =
            ∑ i : Fin I.n, I.A r i * (revSeq.count i.val : ℤ) +
              ∑ i : Fin I.n, if i = jFin then I.A r i else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcnt i]
        split_ifs <;> push_cast <;> ring
      rw [hsplit, ← I.evalA_eq, hA r, Finset.sum_ite_eq']
      simp [jFin]
    · rw [I.evalObj_eq]
      have hsplit :
          ∑ i : Fin I.n, I.c i * (((j :: revSeq).count i.val : ℕ) : ℤ) =
            ∑ i : Fin I.n, I.c i * (revSeq.count i.val : ℤ) +
              ∑ i : Fin I.n, if i = jFin then I.c i else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcnt i]
        split_ifs <;> push_cast <;> ring
      rw [hsplit, ← I.evalObj_eq, hObj, Finset.sum_ite_eq']
      simp [jFin]
    · have hk_lt : k < I.breakpoints.length := by
        rw [I.length_breakpoints]; omega
      have htake : I.breakpoints.take (k + 1) =
          I.breakpoints.take k ++ [I.breakpoints[k]] := List.take_succ_eq_append_getElem hk_lt
      rw [htake, List.filter_append, List.length_append]
      have hsplit :
          ∑ i : Fin I.n with I.part i = q, (j :: revSeq).count i.val =
            (∑ i : Fin I.n with I.part i = q, revSeq.count i.val) +
              ∑ i : Fin I.n with I.part i = q, if i = jFin then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => hcnt i
      rw [hsplit, hPart q, Finset.sum_ite_eq']
      have hget : I.breakpoints.getD k (0, 0) = I.breakpoints[k] :=
        list_getD_eq_getElem I.breakpoints hk_lt (0, 0)
      rw [hget] at hblk
      by_cases hpq : I.part jFin = q
      · have h1 : (I.breakpoints[k].1 == q.val) = true := by
          rw [beq_iff_eq, ← hblk]; exact congrArg Fin.val hpq
        simp [hpq, h1]
      · have h0 : (I.breakpoints[k].1 == q.val) = false := by
          rw [beq_eq_false_iff_ne, ← hblk]
          intro heq
          exact hpq (Fin.ext heq)
        simp [hpq, h0]

theorem IsPrefixLayeredPath.of_isLayeredPath {I : MultiChoiceILP}
    {seq : Fin I.totalTarget → Fin I.n} (hpath : I.IsLayeredPath seq) :
    ∀ k ≤ I.totalTarget,
      ∃ revSeq : List ℕ,
        IsPrefixLayeredPath I k revSeq
          (∑ s : Fin I.totalTarget with s.val < k, I.c (seq s))
          (I.pathPartialRHS seq k) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], ?_⟩
    have hw0 : (∑ s : Fin I.totalTarget with s.val < 0, I.c (seq s)) = 0 := by simp
    have hz0 : I.pathPartialRHS seq 0 = fun _ => 0 := by
      ext r; rw [I.pathPartialRHS_eq]; simp
    rw [hw0, hz0]
    exact IsPrefixLayeredPath.nil
  | succ k ih =>
    obtain ⟨revSeq, hprev⟩ := ih (Nat.le_of_succ_le hk)
    let kFin : Fin I.totalTarget := ⟨k, hk⟩
    have hw_step :
        (∑ s : Fin I.totalTarget with s.val < k + 1, I.c (seq s)) =
          (∑ s : Fin I.totalTarget with s.val < k, I.c (seq s)) + I.c (seq kFin) := by
      have hfilt :
          (Finset.univ.filter fun s : Fin I.totalTarget => s.val < k + 1) =
            insert kFin (Finset.univ.filter fun s : Fin I.totalTarget => s.val < k) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          kFin]
        omega
      rw [hfilt, Finset.sum_insert (by simp [kFin]), add_comm]
    have hz_step :
        I.pathPartialRHS seq (k + 1) =
          fun r => I.pathPartialRHS seq k r + I.A r (seq kFin) := by
      ext r
      rw [I.pathPartialRHS_eq, I.pathPartialRHS_eq]
      have hfilt :
          (Finset.univ.filter fun s : Fin I.totalTarget => s.val < k + 1) =
            insert kFin (Finset.univ.filter fun s : Fin I.totalTarget => s.val < k) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          kFin]
        omega
      rw [hfilt, Finset.sum_insert (by simp [kFin]), add_comm]
    rw [hw_step, hz_step]
    refine ⟨(seq kFin).val :: revSeq,
      IsPrefixLayeredPath.cons hprev (seq kFin).isLt ?_ ?_⟩
    · have hb := hpath.mem_block kFin
      rw [I.stepBlock_eq] at hb
      simpa [kFin] using hb
    · intro r
      have hin := hpath.in_layer (k + 1) hk r
      rwa [hz_step] at hin

private theorem rawLayerCenter_toRaw (I : MultiChoiceILP) (k : ℕ) (r : Fin I.d) :
    (rawLayerCenter (List.ofFn I.b) (List.ofFn I.target) I.breakpoints k).getD r.val 0 =
      I.layerCenter k r := by
  unfold rawLayerCenter
  rw [I.layerCenter_eq]
  rw [list_getD_eq_getElem _ (by simp)]
  simp

private theorem capTargets_eq_self {targets : List ℕ} {pad : ℕ} (hpad : targets.sum ≤ pad) :
    targets.map (min pad) = targets := by
  induction targets with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.sum_cons] at hpad
    simp only [List.map_cons, Nat.min_eq_right (by omega : a ≤ pad), ih (by omega)]

/-- Exact DP layer invariant: `dp` has length `M = (2R+1)^d`, and for every `idx < M` representing
`z = offsetDecode I.d I.layerRadius (rawLayerCenter ... k) idx`:
1. If `dp.getD idx none = some (w, revSeq)`, then `IsPrefixLayeredPath I k revSeq w z`.
2. For every `IsPrefixLayeredPath I k revSeq w z`, `dp.getD idx none = some (w', revSeq')` with
   `w ≤ w'`. -/
private def DPInvariant (I : MultiChoiceILP) (k : ℕ)
    (dp : List (Option (ℤ × List ℕ))) : Prop :=
  let R := I.layerRadius
  let W := 2 * R + 1
  let center := rawLayerCenter (List.ofFn I.b) (List.ofFn I.target) I.breakpoints k
  dp.length = W ^ I.d ∧
  ∀ idx < W ^ I.d,
    let z : Fin I.d → ℤ := fun r => (offsetDecode I.d R center idx).getD r.val 0
    (∀ w revSeq, dp.getD idx none = some (w, revSeq) → IsPrefixLayeredPath I k revSeq w z) ∧
    (∀ w revSeq, IsPrefixLayeredPath I k revSeq w z →
      ∃ w' revSeq', dp.getD idx none = some (w', revSeq') ∧ w ≤ w')

private theorem dpInvariant_init (I : MultiChoiceILP) :
    DPInvariant I 0 (initMCILPDP I.d I.layerRadius ((2 * I.layerRadius + 1) ^ I.d)) := by
  let R := I.layerRadius
  let W := 2 * R + 1
  let center0 := rawLayerCenter (List.ofFn I.b) (List.ofFn I.target) I.breakpoints 0
  have hcenter0 : ∀ r < I.d, center0.getD r 0 = 0 := by
    intro r hr
    have h := rawLayerCenter_toRaw I 0 ⟨r, hr⟩
    rw [I.layerCenter_zero] at h
    exact h
  let idx0 := encodeDigits W (List.replicate I.d R)
  have hidx0_lt : idx0 < W ^ I.d := by
    have h := encodeDigits_lt (W := W) (ds := List.replicate I.d R) fun a ha => by
      have : a = R := (List.mem_replicate.mp ha).2
      omega
    simpa [idx0] using h
  have hdecode0 : ∀ r < I.d, (offsetDecode I.d R center0 idx0).getD r 0 = 0 := by
    intro r hr
    rw [offsetDecode_getD I.d R center0 idx0 r hr, hcenter0 r hr]
    have hrep : decodeDigits I.d W idx0 = List.replicate I.d R := by
      have hdec := decodeDigits_encodeDigits (W := W) (ds := List.replicate I.d R) fun a ha => by
        have : a = R := (List.mem_replicate.mp ha).2; omega
      simpa [idx0] using hdec
    rw [hrep, list_getD_eq_getElem _ (by simp [hr]), List.getElem_replicate]
    ring
  refine ⟨by simp [initMCILPDP], fun idx hidx => ?_⟩
  have hget :
      (initMCILPDP I.d R (W ^ I.d)).getD idx none =
        if idx == idx0 then some (0, []) else none := by
    unfold initMCILPDP
    rw [encodeDigitsFold_eq, list_getD_eq_getElem _ (by simp [W, R, hidx])]
    simp [idx0, W]
  rw [hget]
  constructor
  · intro w revSeq hsome
    by_cases heq : idx = idx0
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      have hz0 : (fun r : Fin I.d => (offsetDecode I.d R center0 idx0).getD r.val 0) =
          fun _ => 0 := by
        ext r; exact hdecode0 r.val r.isLt
      rw [hz0]
      exact IsPrefixLayeredPath.nil
    · simp [beq_eq_false_iff_ne.mpr heq] at hsome
  · intro w revSeq hpath
    generalize hz : (fun r : Fin I.d => (offsetDecode I.d R center0 idx).getD r.val 0) = z at hpath
    cases hpath with
    | nil =>
      have hidx_eq : idx = idx0 := by
        have henc1 : offsetEncode I.d R center0 (offsetDecode I.d R center0 idx) = some idx :=
          offsetEncode_offsetDecode center0 hidx
        have henc2 : offsetEncode I.d R center0 (offsetDecode I.d R center0 idx) = some idx0 := by
          rw [offsetEncode_eq_some_iff]
          refine ⟨fun r hr => offsetDecode_dist_le center0 hr, ?_⟩
          dsimp only [idx0, W]
          congr 1
          refine List.ext_getElem (by simp) fun r h1 h2 => ?_
          have hr : r < I.d := by simpa using h1
          have hz_r : (offsetDecode I.d R center0 idx).getD r 0 = 0 := congrFun hz ⟨r, hr⟩
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
          rw [hz_r, hcenter0 r hr]
          have h0 : (0 : ℤ) - 0 + (R : ℤ) = (R : ℤ) := by ring
          rw [h0, Int.toNat_natCast]
        exact Option.some.inj (henc1.symm.trans henc2)
      subst hidx_eq
      exact ⟨0, [], by simp, le_rfl⟩

private theorem dpInvariant_step (I : MultiChoiceILP) {k : ℕ}
    {prevDP : List (Option (ℤ × List ℕ))} (hprev : DPInvariant I k prevDP) :
    DPInvariant I (k + 1)
      (mcilpDPStep I.d I.layerRadius ((2 * I.layerRadius + 1) ^ I.d) I.numParts
        (List.ofFn I.b) (List.ofFn fun j => List.ofFn fun r => I.A r j)
        (List.ofFn I.c) (List.ofFn fun j => (I.part j).val) (List.ofFn I.target)
        I.breakpoints prevDP k) := by
  let R := I.layerRadius
  let W := 2 * R + 1
  let bL := List.ofFn I.b
  let colsL := List.ofFn fun j => List.ofFn fun r => I.A r j
  let cL := List.ofFn I.c
  let partL := List.ofFn fun j => (I.part j).val
  let targetL := List.ofFn I.target
  let centerPrev := rawLayerCenter bL targetL I.breakpoints k
  let centerNext := rawLayerCenter bL targetL I.breakpoints (k + 1)
  let blk := (I.breakpoints.getD k (0, 0)).1
  let cands := (List.range colsL.length).filter fun j => partL.getD j I.numParts == blk
  have hcands_iff : ∀ j : ℕ, j ∈ cands ↔ ∃ hj : j < I.n, (I.part ⟨j, hj⟩).val = blk := by
    intro j
    simp only [cands, colsL, List.length_ofFn, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hj, hpart⟩
      refine ⟨hj, ?_⟩
      have hget : partL.getD j I.numParts = (I.part ⟨j, hj⟩).val := by
        rw [list_getD_eq_getElem partL (by simp [partL, hj])]; simp [partL]
      rwa [← hget]
    · rintro ⟨hj, hpart⟩
      refine ⟨hj, ?_⟩
      rw [list_getD_eq_getElem partL (by simp [partL, hj])]
      simpa [partL] using hpart
  have hcol_get : ∀ (j : ℕ) (hj : j < I.n) (r : Fin I.d),
      (colsL.getD j []).getD r.val 0 = I.A r ⟨j, hj⟩ := by
    intro j hj r
    rw [list_getD_eq_getElem colsL (by simp [colsL, hj])]
    simp only [colsL, List.getElem_ofFn]
    rw [list_getD_eq_getElem _ (by simp [r.isLt])]
    simp
  have hc_get : ∀ (j : ℕ) (hj : j < I.n), cL.getD j 0 = I.c ⟨j, hj⟩ := by
    intro j hj
    rw [list_getD_eq_getElem cL (by simp [cL, hj])]
    simp [cL]
  refine ⟨by simp [mcilpDPStep], fun idx hidx => ?_⟩
  have hget_step :
      (mcilpDPStep I.d R (W ^ I.d) I.numParts bL colsL cL partL targetL
          I.breakpoints prevDP k).getD idx none =
        mcilpDPEntry I.d R colsL cL centerPrev centerNext cands prevDP idx := by
    unfold mcilpDPStep
    rw [list_getD_eq_getElem _ (by simp [W, R, hidx])]
    simp [W, R, bL, colsL, cL, partL, targetL, centerPrev, centerNext, blk, cands]
  rw [hget_step]
  let zNextL := offsetDecode I.d R centerNext idx
  let zNext : Fin I.d → ℤ := fun r => zNextL.getD r.val 0
  let stepFn : Option (ℤ × List ℕ) → ℕ → Option (ℤ × List ℕ) := fun acc j =>
    let col := colsL.getD j []
    let zPrev := (List.range I.d).map fun r => zNextL.getD r 0 - col.getD r 0
    match offsetEncode I.d R centerPrev zPrev with
    | none => acc
    | some prevIdx =>
      match prevDP.getD prevIdx none with
      | none => acc
      | some (prevW, prevSeq) =>
        bestDPEntry acc (some (prevW + cL.getD j 0, j :: prevSeq))
  have hfold_sound : ∀ (ls : List ℕ) (acc : Option (ℤ × List ℕ)),
      (∀ j ∈ ls, j ∈ cands) →
      (∀ w revSeq, acc = some (w, revSeq) → IsPrefixLayeredPath I (k + 1) revSeq w zNext) →
      ∀ w revSeq, ls.foldl stepFn acc = some (w, revSeq) →
        IsPrefixLayeredPath I (k + 1) revSeq w zNext := by
    intro ls
    induction ls with
    | nil => intro acc _ hacc w revSeq h; exact hacc w revSeq h
    | cons j rest ih =>
      intro acc hls hacc w revSeq h
      refine ih (stepFn acc j) (fun x hx => hls x (by simp [hx])) ?_ w revSeq h
      intro w1 revSeq1 hs1
      obtain ⟨hj, hblk_j⟩ := (hcands_iff j).mp (hls j (by simp))
      dsimp only [stepFn] at hs1
      set zPrevL := (List.range I.d).map fun r => zNextL.getD r 0 - (colsL.getD j []).getD r 0
      cases henc : offsetEncode I.d R centerPrev zPrevL with
      | none =>
        rw [henc] at hs1
        dsimp only at hs1
        exact hacc w1 revSeq1 hs1
      | some prevIdx =>
        rw [henc] at hs1
        dsimp only at hs1
        cases hdp : prevDP.getD prevIdx none with
        | none =>
          rw [hdp] at hs1
          dsimp only at hs1
          exact hacc w1 revSeq1 hs1
        | some pPrev =>
          rcases pPrev with ⟨prevW, prevSeq⟩
          rw [hdp] at hs1
          dsimp only at hs1
          rcases bestDPEntry_mem hs1 with hleft | hright
          · exact hacc w1 revSeq1 hleft
          · simp only [Option.some.injEq, Prod.mk.injEq] at hright
            rcases hright with ⟨rfl, rfl⟩
            have hprevIdx_lt : prevIdx < W ^ I.d := offsetEncode_lt_pow henc
            have hpathPrev := (hprev.2 prevIdx hprevIdx_lt).1 prevW prevSeq hdp
            have hz_eq : ∀ r : Fin I.d,
                (offsetDecode I.d R centerPrev prevIdx).getD r.val 0 + I.A r ⟨j, hj⟩ =
                  zNext r := by
              intro r
              rw [offsetDecode_offsetEncode_getD henc r.isLt]
              dsimp only [zPrevL, zNext]
              rw [list_getD_eq_getElem _ (by simp [r.isLt])]
              simp only [List.getElem_map, List.getElem_range, hcol_get j hj r]
              ring
            have hbox : ∀ r : Fin I.d,
                ((offsetDecode I.d R centerPrev prevIdx).getD r.val 0 + I.A r ⟨j, hj⟩ -
                  I.layerCenter (k + 1) r).natAbs ≤ I.layerRadius := by
              intro r
              rw [hz_eq r, ← rawLayerCenter_toRaw I (k + 1) r]
              exact offsetDecode_dist_le centerNext r.isLt
            have hcons := IsPrefixLayeredPath.cons hpathPrev hj hblk_j hbox
            have hzfun :
                (fun r : Fin I.d =>
                  (offsetDecode I.d R centerPrev prevIdx).getD r.val 0 + I.A r ⟨j, hj⟩) =
                  zNext := funext hz_eq
            rw [hc_get j hj]
            rwa [hzfun] at hcons
  have hfold_mono : ∀ (ls : List ℕ) (acc : Option (ℤ × List ℕ)) (w : ℤ) (revSeq : List ℕ),
      acc = some (w, revSeq) →
      ∃ w' revSeq', ls.foldl stepFn acc = some (w', revSeq') ∧ w ≤ w' := by
    intro ls
    induction ls with
    | nil => intro acc w revSeq h; exact ⟨w, revSeq, h, le_rfl⟩
    | cons j rest ih =>
      intro acc w revSeq h
      have h1 : ∃ w1 revSeq1, stepFn acc j = some (w1, revSeq1) ∧ w ≤ w1 := by
        dsimp only [stepFn]
        cases offsetEncode I.d R centerPrev
            ((List.range I.d).map fun r => zNextL.getD r 0 - (colsL.getD j []).getD r 0) with
        | none => exact ⟨w, revSeq, h, le_rfl⟩
        | some prevIdx =>
          dsimp only
          cases prevDP.getD prevIdx none with
          | none => exact ⟨w, revSeq, h, le_rfl⟩
          | some pPrev =>
            dsimp only
            obtain ⟨p, hp, hle⟩ := bestDPEntry_ge_left h
            exact ⟨p.1, p.2, hp, hle⟩
      obtain ⟨w1, revSeq1, h1_eq, hle1⟩ := h1
      obtain ⟨w2, revSeq2, h2_eq, hle2⟩ := ih (stepFn acc j) w1 revSeq1 h1_eq
      exact ⟨w2, revSeq2, h2_eq, hle1.trans hle2⟩
  have hfold_comp : ∀ (ls : List ℕ) (acc : Option (ℤ × List ℕ)) (j : ℕ),
      j ∈ ls →
      ∀ (prevIdx : ℕ) (prevW : ℤ) (prevSeq : List ℕ),
        offsetEncode I.d R centerPrev
          ((List.range I.d).map fun r => zNextL.getD r 0 - (colsL.getD j []).getD r 0) =
            some prevIdx →
        prevDP.getD prevIdx none = some (prevW, prevSeq) →
        ∃ w' revSeq', ls.foldl stepFn acc = some (w', revSeq') ∧
          prevW + cL.getD j 0 ≤ w' := by
    intro ls
    induction ls with
    | nil => intro _ _ hj; simp at hj
    | cons a rest ih =>
      intro acc j hj prevIdx prevW prevSeq henc hdp
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hrest
      · have hstep : ∃ p, stepFn acc j = some p ∧ prevW + cL.getD j 0 ≤ p.1 := by
          dsimp only [stepFn]
          rw [henc]
          dsimp only
          rw [hdp]
          dsimp only
          exact bestDPEntry_ge_right rfl
        obtain ⟨p, hp, hle⟩ := hstep
        obtain ⟨w', revSeq', hfin, hle'⟩ := hfold_mono rest (stepFn acc j) p.1 p.2 hp
        exact ⟨w', revSeq', hfin, hle.trans hle'⟩
      · exact ih (stepFn acc a) j hrest prevIdx prevW prevSeq henc hdp
  constructor
  · intro w revSeq hsome
    exact hfold_sound cands none (fun _ h => h) (fun _ _ h => by simp at h) w revSeq hsome
  · intro w revSeq hpath
    generalize hz : (fun r : Fin I.d => zNextL.getD r.val 0) = z at hpath
    cases hpath with
    | @cons _ revPrev wPrev zPrev j hpathPrev hj hblk_j hbox =>
      have hj_mem : j ∈ cands := (hcands_iff j).mpr ⟨hj, hblk_j⟩
      let zPrevL := (List.range I.d).map fun r => zNextL.getD r 0 - (colsL.getD j []).getD r 0
      have hzPrevL_eq : ∀ r : Fin I.d, zPrevL.getD r.val 0 = zPrev r := by
        intro r
        dsimp only [zPrevL]
        rw [list_getD_eq_getElem _ (by simp [r.isLt])]
        simp only [List.getElem_map, List.getElem_range, hcol_get j hj r]
        have hzn : zNextL.getD r.val 0 = zPrev r + I.A r ⟨j, hj⟩ := congrFun hz r
        omega
      have hdist_prev : ∀ r < I.d, (zPrevL.getD r 0 - centerPrev.getD r 0).natAbs ≤ R := by
        intro r hr
        rw [hzPrevL_eq ⟨r, hr⟩, rawLayerCenter_toRaw I k ⟨r, hr⟩]
        exact hpathPrev.dist_le ⟨r, hr⟩
      obtain ⟨prevIdx, hprevIdx_lt, henc, hdec⟩ := offsetEncode_eq_some_of_dist hdist_prev
      have hpathPrev' : IsPrefixLayeredPath I k revPrev wPrev
          (fun r => (offsetDecode I.d R centerPrev prevIdx).getD r.val 0) := by
        have hfun : (fun r : Fin I.d => (offsetDecode I.d R centerPrev prevIdx).getD r.val 0) =
            zPrev := by
          ext r
          rw [hdec r.val r.isLt, hzPrevL_eq r]
        rwa [hfun]
      obtain ⟨wPrev', revPrev', hdp, hle_prev⟩ :=
        (hprev.2 prevIdx hprevIdx_lt).2 wPrev revPrev hpathPrev'
      obtain ⟨w', revSeq', hfin, hle'⟩ :=
        hfold_comp cands none j hj_mem prevIdx wPrev' revPrev' henc hdp
      refine ⟨w', revSeq', hfin, ?_⟩
      rw [hc_get j hj] at hle'
      omega

/-- **Correctness of `solveRawMCILPPad` (`thm:ilp`, `main.tex:190-196`, `405-482`)**:
Whenever `pad ≥ max ((8 * I.d * I.Δ * I.numParts + 1) ^ I.d) (I.totalTarget + 1)`,
1. If `solveRawMCILPPad I.toRaw pad = some l`, then `l.length = I.n` and
   `fun j => l.getD j.val 0` is an **optimal** feasible solution to `I` (`I.IsOptimalEq`).
2. If `solveRawMCILPPad I.toRaw pad = none`, then `I` has **no** feasible solution. -/
theorem solveRawMCILPPad_spec (I : MultiChoiceILP) {pad : ℕ}
    (hpadW : (8 * I.d * I.Δ * I.numParts + 1) ^ I.d ≤ pad)
    (hpadT : I.totalTarget ≤ pad) :
    match solveRawMCILPPad I.toRaw pad with
    | some l => l.length = I.n ∧ I.IsOptimalEq (fun j => l.getD j.val 0)
    | none => ∀ x : Fin I.n → ℕ, ¬ I.IsFeasibleEq x := by
  let R := I.layerRadius
  let W := 2 * R + 1
  have hW_eq : W = 8 * I.d * I.Δ * I.numParts + 1 := by
    dsimp only [W, R]; rw [I.layerRadius_eq]; ring
  have hcapT : (List.ofFn I.target).map (min pad) = List.ofFn I.target :=
    capTargets_eq_self (by simpa [MultiChoiceILP.totalTarget_eq, List.sum_ofFn] using hpadT)
  have hM : min pad (W ^ I.d) = W ^ I.d := Nat.min_eq_right (hW_eq ▸ hpadW)
  have hlen_bp : I.breakpoints.length = I.totalTarget := I.length_breakpoints
  let bL := List.ofFn I.b
  let colsL := List.ofFn fun j => List.ofFn fun r => I.A r j
  let cL := List.ofFn I.c
  let partL := List.ofFn fun j => (I.part j).val
  let targetL := List.ofFn I.target
  let step := mcilpDPStep I.d R (W ^ I.d) I.numParts bL colsL cL partL targetL I.breakpoints
  let init := initMCILPDP I.d R (W ^ I.d)
  have hfold_inv : ∀ k : ℕ, DPInvariant I k ((List.range k).foldl step init) := by
    intro k
    induction k with
    | zero => simpa [init] using dpInvariant_init I
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact dpInvariant_step I ih
  have hfinal_inv := hfold_inv I.totalTarget
  set finalDP := (List.range I.totalTarget).foldl step init
  let centerT := rawLayerCenter bL targetL I.breakpoints I.totalTarget
  have hsolve_eq :
      solveRawMCILPPad I.toRaw pad =
        match offsetEncode I.d R centerT bL with
        | none => none
        | some idxB =>
          match finalDP.getD idxB none with
          | none => none
          | some (_, revSeq) => some ((List.range I.n).map fun j => revSeq.count j) := by
    rw [I.toRaw_eq]
    unfold solveRawMCILPPad
    dsimp only
    simp only [List.length_ofFn, hcapT, ← I.layerRadius_eq, ← I.breakpoints_eq]
    change (match offsetEncode I.d R
        (rawLayerCenter bL targetL I.breakpoints I.breakpoints.length) bL with
      | none => none
      | some idxB =>
        match ((List.range I.breakpoints.length).foldl
            (mcilpDPStep I.d R (min pad (W ^ I.d)) I.numParts bL colsL cL partL targetL
              I.breakpoints)
            (initMCILPDP I.d R (min pad (W ^ I.d)))).getD idxB none with
        | none => none
        | some (_, revSeq) => some ((List.range I.n).map fun j => revSeq.count j)) = _
    rw [hlen_bp, hM]
  rw [hsolve_eq]
  have hb_get : ∀ r : Fin I.d, bL.getD r.val 0 = I.b r := fun r => by
    rw [list_getD_eq_getElem bL (by simp [bL, r.isLt])]; simp [bL]
  cases hencB : offsetEncode I.d R centerT bL with
  | none =>
    dsimp only
    intro x hx
    obtain ⟨seq, hpath, -, -⟩ := I.lemma_steinitz_path hx
    have hdist : ∀ r < I.d, (bL.getD r 0 - centerT.getD r 0).natAbs ≤ R := by
      intro r hr
      rw [hb_get ⟨r, hr⟩, rawLayerCenter_toRaw I I.totalTarget ⟨r, hr⟩,
        ← hpath.end_eq ⟨r, hr⟩]
      exact hpath.in_layer I.totalTarget le_rfl ⟨r, hr⟩
    obtain ⟨idxB, _, henc', _⟩ := offsetEncode_eq_some_of_dist hdist
    rw [hencB] at henc'
    exact absurd henc' (by simp)
  | some idxB =>
    dsimp only
    have hidxB_lt : idxB < W ^ I.d := offsetEncode_lt_pow hencB
    have hdecB : (fun r : Fin I.d => (offsetDecode I.d R centerT idxB).getD r.val 0) = I.b := by
      ext r
      rw [offsetDecode_offsetEncode_getD hencB r.isLt, hb_get r]
    cases hdpB : finalDP.getD idxB none with
    | none =>
      dsimp only
      intro x hx
      obtain ⟨seq, hpath, _, hweight⟩ := I.lemma_steinitz_path hx
      obtain ⟨revSeq, hpref⟩ := IsPrefixLayeredPath.of_isLayeredPath hpath I.totalTarget le_rfl
      have hpref' : IsPrefixLayeredPath I I.totalTarget revSeq
          (∑ s : Fin I.totalTarget with s.val < I.totalTarget, I.c (seq s))
          (fun r => (offsetDecode I.d R centerT idxB).getD r.val 0) := by
        rw [hdecB]
        have hend : I.pathPartialRHS seq I.totalTarget = I.b := funext hpath.end_eq
        rwa [← hend]
      obtain ⟨w', revSeq', hsome, _⟩ := (hfinal_inv.2 idxB hidxB_lt).2 _ revSeq hpref'
      rw [hdpB] at hsome
      exact absurd hsome (by simp)
    | some pOpt =>
      dsimp only
      rcases pOpt with ⟨wOpt, revOpt⟩
      refine ⟨by simp, (I.isOptimalEq_iff _).mpr ⟨?_, ?_⟩⟩
      · have hpref := (hfinal_inv.2 idxB hidxB_lt).1 wOpt revOpt hdpB
        rw [hdecB] at hpref
        obtain ⟨hA, hObj, hPart⟩ := hpref.eval_properties le_rfl
        have hvec : (fun j : Fin I.n =>
            ((List.range I.n).map fun i => revOpt.count i).getD j.val 0) =
            fun j : Fin I.n => revOpt.count j.val := by
          ext j
          rw [list_getD_eq_getElem _ (by simp [j.isLt])]
          simp
        rw [hvec]
        refine (I.isFeasibleEq_iff _).mpr ⟨hA, (I.satisfiesParts_iff _).mpr fun q => ?_⟩
        rw [hPart q]
        have htake : I.breakpoints.take I.totalTarget = I.breakpoints := by
          rw [← hlen_bp, List.take_length]
        rw [htake, I.breakpoints_eq]
        have hq_lt : q.val < (List.ofFn I.target).length := by simp
        rw [count_sortedBreakpoints_block (List.ofFn I.target) hq_lt,
          list_getD_eq_getElem (List.ofFn I.target) hq_lt]
        simp
      · intro y hy
        have hprefOpt := (hfinal_inv.2 idxB hidxB_lt).1 wOpt revOpt hdpB
        rw [hdecB] at hprefOpt
        have hObjOpt := (hprefOpt.eval_properties le_rfl).2.1
        have hvec : (fun j : Fin I.n =>
            ((List.range I.n).map fun i => revOpt.count i).getD j.val 0) =
            fun j : Fin I.n => revOpt.count j.val := by
          ext j
          rw [list_getD_eq_getElem _ (by simp [j.isLt])]
          simp
        rw [hvec, hObjOpt]
        obtain ⟨seq, hpath, _, hweight⟩ := I.lemma_steinitz_path hy
        obtain ⟨revY, hprefY⟩ := IsPrefixLayeredPath.of_isLayeredPath hpath I.totalTarget le_rfl
        have hsum_w :
            (∑ s : Fin I.totalTarget with s.val < I.totalTarget, I.c (seq s)) = I.evalObj y := by
          rw [← hweight, I.pathWeight_eq]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s; simp
        rw [hsum_w] at hprefY
        have hprefY' : IsPrefixLayeredPath I I.totalTarget revY (I.evalObj y)
            (fun r => (offsetDecode I.d R centerT idxB).getD r.val 0) := by
          rw [hdecB]
          have hend : I.pathPartialRHS seq I.totalTarget = I.b := funext hpath.end_eq
          rwa [← hend]
        obtain ⟨w', revSeq', hsome, hle⟩ :=
          (hfinal_inv.2 idxB hidxB_lt).2 (I.evalObj y) revY hprefY'
        rw [hdpB] at hsome
        have hw_eq : w' = wOpt := (Prod.mk.inj (Option.some.inj hsome)).1.symm
        omega

/-! ### 5. Raw Inequality Reduction and Solver (`cor:ilp2`, `main.tex:484-512`) -/

/-- Raw executable slack reduction implementing `MultiChoiceILP.reduceLeToEq`
(`main.tex:499-512`): drops redundant rows `b_r ≥ Δ * t`, adds paired slack variables `(s_r, s̄_r)`
in a new block of target `2 * t * max Δ 1` for each kept row. -/
@[expose]
def rawReduceLeToEq (raw : RawMCILP) : RawMCILP :=
  let Δ := raw.1.2
  let b := raw.2.1.1
  let cols := raw.2.1.2
  let c := raw.2.2.1
  let part := raw.2.2.2.1
  let targets := raw.2.2.2.2
  let d := b.length
  let numParts := targets.length
  let t := targets.sum
  let Δ' := max Δ 1
  let slackCap := 2 * t * Δ'
  let kept := (List.range d).filter fun r => decide (b.getD r 0 < (Δ * t : ℤ))
  let d' := kept.length
  let b' := kept.map fun r => b.getD r 0
  let origCols := cols.map fun col => kept.map fun r => col.getD r 0
  let slackCols := (List.range d').flatMap fun r' =>
    [(List.range d').map fun i => if i == r' then (1 : ℤ) else 0,
     List.replicate d' (0 : ℤ)]
  let cols' := origCols ++ slackCols
  let c' := c ++ List.replicate (2 * d') (0 : ℤ)
  let part' := part ++ (List.range d').flatMap fun r' => [numParts + r', numParts + r']
  let targets' := targets ++ List.replicate d' slackCap
  ((d', Δ'), (b', cols'), (c', part', targets'))

/-- **Padded Inequality Multi-Choice ILP Solver (`cor:ilp2`, `main.tex:484-512`)**:
reduces `Ax ≤ b` to equality form via `rawReduceLeToEq`, invokes `solveRawMCILPPad`, and restricts
the solution to the original `n` variables. -/
@[expose]
def solveRawMCILPLePad (raw : RawMCILP) (pad : ℕ) : Option (List ℕ) :=
  match solveRawMCILPPad (rawReduceLeToEq raw) pad with
  | none => none
  | some y => some (y.take raw.2.1.2.length)

theorem rawReduceLeToEq_toRaw (I : MultiChoiceILP) :
    rawReduceLeToEq I.toRaw = I.reduceLeToEq.toRaw := by
  have hkept_map :
      ((List.range I.d).filter
          fun r => decide ((List.ofFn I.b).getD r 0 < (I.Δ * I.totalTarget : ℤ))) =
        I.keptRows.map Fin.val := by
    rw [I.keptRows_eq]
    have hmap_filter :
        ((List.finRange I.d).filter
            fun r => decide (I.b r < (I.Δ * I.totalTarget : ℤ))).map Fin.val =
          ((List.finRange I.d).map Fin.val).filter
            fun r => decide ((List.ofFn I.b).getD r 0 < (I.Δ * I.totalTarget : ℤ)) := by
      have hgen : ∀ (l : List (Fin I.d)),
          (l.filter fun r => decide (I.b r < (I.Δ * I.totalTarget : ℤ))).map Fin.val =
            (l.map Fin.val).filter
              fun r => decide ((List.ofFn I.b).getD r 0 < (I.Δ * I.totalTarget : ℤ)) := by
        intro l
        induction l with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.filter_cons, List.map_cons]
          have ha : (List.ofFn I.b).getD a.val 0 = I.b a := by
            rw [list_getD_eq_getElem _ (by simp [a.isLt])]; simp
          rw [ha]
          split_ifs <;> simp [ih]
      exact hgen (List.finRange I.d)
    rw [hmap_filter]
    have hrange : (List.finRange I.d).map Fin.val = List.range I.d := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [hrange]
  rw [I.toRaw_eq, I.reduceLeToEq.toRaw_eq]
  unfold rawReduceLeToEq
  dsimp only
  simp only [List.length_ofFn, List.sum_ofFn, ← I.totalTarget_eq, hkept_map, List.length_map]
  refine Prod.ext (Prod.ext rfl rfl) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · -- `b'`
    refine List.ext_getElem (by simp [I.reduceLeToEq_d]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_ofFn, I.reduceLeToEq_b]
    have hlt : (I.keptRows[i]'(by simpa using h1)).val < (List.ofFn I.b).length := by simp
    rw [list_getD_eq_getElem _ hlt]
    simp
  · -- `cols'`
    refine List.ext_getElem (by simp [I.reduceLeToEq_n, Nat.mul_comm]) fun j h1 h2 => ?_
    have hj_lt : j < I.n + 2 * I.keptRows.length := by simpa [I.reduceLeToEq_n] using h2
    simp only [List.getElem_ofFn]
    by_cases hjn : j < I.n
    · rw [List.getElem_append_left (by simp [hjn])]
      simp only [List.getElem_map, List.getElem_ofFn]
      refine List.ext_getElem (by simp [I.reduceLeToEq_d]) fun r hr1 hr2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn, I.reduceLeToEq_A, hjn, ↓reduceDIte]
      have hrlt : (I.keptRows[r]'(by simpa using hr1)).val <
          (List.ofFn fun r0 => I.A r0 ⟨j, hjn⟩).length := by simp
      rw [list_getD_eq_getElem _ hrlt]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_ofFn]
      let off := j - I.n
      have hoff_lt : off < 2 * I.keptRows.length := by omega
      have hflat_get : ∀ (m : ℕ) (f : ℕ → List ℤ × List ℤ) (k : ℕ) (hk : k < 2 * m),
          ((List.range m).flatMap fun r' => [(f r').1, (f r').2])[k]'(by
            rw [List.length_flatMap]; simp; omega) =
          if k % 2 = 0 then (f (k / 2)).1 else (f (k / 2)).2 := by
        intro m f
        induction m with
        | zero => intro k hk; omega
        | succ m ih =>
          intro k hk
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          by_cases hkm : k < 2 * m
          · rw [List.getElem_append_left (by rw [List.length_flatMap]; simp; omega)]
            exact ih k hkm
          · rw [List.getElem_append_right (by rw [List.length_flatMap]; simp; omega)]
            have hlen_l :
                ((List.range m).flatMap fun r' => [(f r').1, (f r').2]).length = 2 * m := by
              rw [List.length_flatMap]; simp [Nat.mul_comm]
            have hcases : k = 2 * m ∨ k = 2 * m + 1 := by omega
            rcases hcases with rfl | rfl
            · simp [hlen_l]
            · have hsub : 2 * m + 1 - 2 * m = 1 := by omega
              have hmod : (2 * m + 1) % 2 = 1 := by omega
              have hdiv : (2 * m + 1) / 2 = m := by omega
              simp [hlen_l, hsub, hmod, hdiv]
      have hget := hflat_get I.keptRows.length
        (fun r' => ((List.range I.keptRows.length).map fun i => if i == r' then (1 : ℤ) else 0,
          List.replicate I.keptRows.length (0 : ℤ))) off hoff_lt
      rw [hget]
      refine List.ext_getElem (by split_ifs <;> simp [I.reduceLeToEq_d]) fun r hr1 hr2 => ?_
      simp only [List.getElem_ofFn, I.reduceLeToEq_A, hjn, ↓reduceDIte]
      by_cases hmod : off % 2 = 0
      · simp only [hmod, ↓reduceIte, List.getElem_map, List.getElem_range, off, true_and]
        rcases eq_or_ne r ((j - I.n) / 2) with h | h
        · simp [h]
        · simp [h, h.symm]
      · simp only [hmod, ↓reduceIte, List.getElem_replicate, off, false_and]
  · -- `c'`
    refine List.ext_getElem (by simp [I.reduceLeToEq_n]) fun j h1 h2 => ?_
    simp only [List.getElem_ofFn, I.reduceLeToEq_c]
    by_cases hjn : j < I.n
    · rw [List.getElem_append_left (by simp [hjn])]
      simp [hjn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hjn]
  · -- `part'`
    have hlen_p :
        ((List.range I.keptRows.length).flatMap fun r' =>
          [I.numParts + r', I.numParts + r']).length = 2 * I.keptRows.length := by
      rw [List.length_flatMap]; simp [Nat.mul_comm]
    refine List.ext_getElem (by simp [I.reduceLeToEq_n, hlen_p]) fun j h1 h2 => ?_
    have hj_lt : j < I.n + 2 * I.keptRows.length := by simpa [I.reduceLeToEq_n] using h2
    simp only [List.getElem_ofFn, I.reduceLeToEq_part_val]
    by_cases hjn : j < I.n
    · rw [List.getElem_append_left (by simp [hjn])]
      simp [hjn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      have hflat_p : ∀ (m : ℕ) (k : ℕ) (hk : k < 2 * m),
          ((List.range m).flatMap fun r' => [I.numParts + r', I.numParts + r'])[k]'(by
            rw [List.length_flatMap]; simp; omega) = I.numParts + k / 2 := by
        intro m
        induction m with
        | zero => intro k hk; omega
        | succ m ih =>
          intro k hk
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          by_cases hkm : k < 2 * m
          · rw [List.getElem_append_left (by rw [List.length_flatMap]; simp; omega)]
            exact ih k hkm
          · rw [List.getElem_append_right (by rw [List.length_flatMap]; simp; omega)]
            have hlen_l :
                ((List.range m).flatMap fun r' => [I.numParts + r', I.numParts + r']).length =
                2 * m := by rw [List.length_flatMap]; simp [Nat.mul_comm]
            have hcases : k = 2 * m ∨ k = 2 * m + 1 := by omega
            rcases hcases with rfl | rfl
            · simp [hlen_l]
            · have hsub : 2 * m + 1 - 2 * m = 1 := by omega
              have hdiv : (2 * m + 1) / 2 = m := by omega
              simp [hlen_l, hsub, hdiv]
      simp only [hjn, ↓reduceDIte]
      exact hflat_p I.keptRows.length (j - I.n) (by omega)
  · -- `targets'`
    refine List.ext_getElem (by simp [I.reduceLeToEq_numParts]) fun q h1 h2 => ?_
    simp only [List.getElem_ofFn, I.reduceLeToEq_target]
    by_cases hq : q < I.numParts
    · rw [List.getElem_append_left (by simp [hq])]
      simp [hq]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hq]

/-- **Correctness of `solveRawMCILPLePad` (`cor:ilp2`, `main.tex:484-512`)**:
Whenever `pad` exceeds both the state-space bound and total target of `I.reduceLeToEq`,
`solveRawMCILPLePad I.toRaw pad` returns `some l` with `l.length = I.n` and
`I.IsOptimalLe (fun j => l.getD j.val 0)` if `I` is feasible, and `none` otherwise. -/
theorem solveRawMCILPLePad_spec (I : MultiChoiceILP) {pad : ℕ}
    (hpadW : (8 * I.reduceLeToEq.d * I.reduceLeToEq.Δ * I.reduceLeToEq.numParts + 1) ^
        I.reduceLeToEq.d ≤ pad)
    (hpadT : I.reduceLeToEq.totalTarget ≤ pad) :
    match solveRawMCILPLePad I.toRaw pad with
    | some l => l.length = I.n ∧ I.IsOptimalLe (fun j => l.getD j.val 0)
    | none => ∀ x : Fin I.n → ℕ, ¬ I.IsFeasibleLe x := by
  unfold solveRawMCILPLePad
  rw [rawReduceLeToEq_toRaw I]
  have hspec := solveRawMCILPPad_spec I.reduceLeToEq hpadW hpadT
  cases hsol : solveRawMCILPPad I.reduceLeToEq.toRaw pad with
  | none =>
    rw [hsol] at hspec
    intro x hx
    obtain ⟨y, hy, _, _⟩ := I.reduceLeToEq_equiv.1 x hx
    exact hspec y hy
  | some yList =>
    rw [hsol] at hspec
    obtain ⟨hlen_y, hopt_y⟩ := hspec
    have hn_le : I.n ≤ yList.length := by
      rw [hlen_y, I.reduceLeToEq_n]
      omega
    have hraw_len : I.toRaw.2.1.2.length = I.n := by
      rw [I.toRaw_eq]; simp
    rw [hraw_len]
    have htake_len : (yList.take I.n).length = I.n := by
      rw [List.length_take, Nat.min_eq_left hn_le]
    refine ⟨htake_len, ?_⟩
    have hvec : (fun j : Fin I.n => (yList.take I.n).getD j.val 0) =
        I.restrictFromReduceLe (fun j' => yList.getD j'.val 0) := by
      ext j
      rw [list_getD_eq_getElem (yList.take I.n) (by rw [htake_len]; exact j.isLt),
        List.getElem_take, I.restrictFromReduceLe_apply,
        list_getD_eq_getElem yList (Nat.lt_of_lt_of_le j.isLt hn_le)]
    rw [hvec]
    exact I.isOptimalLe_of_isOptimalEq_reduceLeToEq hopt_y

/-! ### 5. Public API Lemmas for Layered DP and Slack Reduction -/

theorem rawLayerCenter_eq_map (b : List ℤ) (targets : List ℕ) (bps : List (ℕ × ℕ)) (k : ℕ) :
    rawLayerCenter b targets bps k =
      b.map fun br => truncDiv ((bpNum bps k : ℤ) * br) (bpDen targets bps k) := by rfl

theorem bestDPEntry_none_left (b : Option (ℤ × List ℕ)) : bestDPEntry none b = b := by rfl

theorem bestDPEntry_none_right (a : Option (ℤ × List ℕ)) : bestDPEntry a none = a := by
  cases a <;> rfl

theorem bestDPEntry_some_some (p q : ℤ × List ℕ) :
    bestDPEntry (some p) (some q) = if p.1 < q.1 then some q else some p := by rfl

theorem initMCILPDP_length (d R M : ℕ) : (initMCILPDP d R M).length = M := by
  simp [initMCILPDP]

theorem mem_initMCILPDP_some {d R M : ℕ} {e : Option (ℤ × List ℕ)}
    (he : e ∈ initMCILPDP d R M) {w : ℤ} {s : List ℕ} (hsome : e = some (w, s)) :
    w = 0 ∧ s = [] := by
  unfold initMCILPDP at he
  rcases List.mem_map.mp he with ⟨idx, _, hite⟩
  split_ifs at hite with hcond
  · rw [← hite] at hsome
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    exact hsome.imp Eq.symm Eq.symm
  · rw [← hite] at hsome
    exact absurd hsome (by simp)

theorem mcilpDPStep_eq_map (d R M numParts : ℕ) (b : List ℤ) (cols : List (List ℤ)) (c : List ℤ)
    (part capT : List ℕ) (bps : List (ℕ × ℕ))
    (prevDP : List (Option (ℤ × List ℕ))) (k : ℕ) :
    mcilpDPStep d R M numParts b cols c part capT bps prevDP k =
      let cands := (List.range cols.length).filter fun j =>
        part.getD j numParts == (bps.getD k (0, 0)).1
      (List.range M).map fun idx =>
        mcilpDPEntry d R cols c (rawLayerCenter b capT bps k) (rawLayerCenter b capT bps (k + 1))
          cands prevDP idx := by rfl

theorem solveRawMCILPPad_eq_elim (raw : RawMCILP) (pad : ℕ) :
    let d := raw.2.1.1.length
    let R := 4 * d * raw.1.2 * raw.2.2.2.2.length
    let capT := raw.2.2.2.2.map (min pad)
    let bps := sortedBreakpoints capT
    let M := min pad ((2 * R + 1) ^ d)
    let finalDP := (List.range bps.length).foldl
      (mcilpDPStep d R M raw.2.2.2.2.length raw.2.1.1 raw.2.1.2 raw.2.2.1
        raw.2.2.2.1 capT bps) (initMCILPDP d R M)
    solveRawMCILPPad raw pad =
      (offsetEncode d R (rawLayerCenter raw.2.1.1 capT bps bps.length) raw.2.1.1).elim none
        fun idxB => (finalDP.getD idxB none).elim none
          fun pr => some ((List.range raw.2.1.2.length).map fun j => pr.2.count j) := by
  unfold solveRawMCILPPad
  dsimp only
  cases offsetEncode _ _ _ _ with
  | none => rfl
  | some idxB =>
    simp only [Option.elim_some]
    cases ((List.range _).foldl (mcilpDPStep _ _ _ _ _ _ _ _ _ _)
      (initMCILPDP _ _ _)).getD idxB none <;> rfl

theorem solveRawMCILPLePad_eq_map (raw : RawMCILP) (pad : ℕ) :
    solveRawMCILPLePad raw pad =
      (solveRawMCILPPad (rawReduceLeToEq raw) pad).map (List.take raw.2.1.2.length) := by
  unfold solveRawMCILPLePad
  cases solveRawMCILPPad (rawReduceLeToEq raw) pad <;> rfl

/-- Raw parameter bounds for `rawReduceLeToEq` (`main.tex:510`). -/
theorem rawReduceLeToEq_bounds (raw : RawMCILP) :
    let r' := rawReduceLeToEq raw
    r'.2.1.1.length ≤ raw.2.1.1.length ∧
    r'.1.2 ≤ raw.1.2 + 1 ∧
    r'.2.2.2.2.length ≤ raw.2.2.2.2.length + raw.2.1.1.length ∧
    r'.2.2.2.2.sum ≤ raw.2.2.2.2.sum + 2 * raw.2.1.1.length * raw.2.2.2.2.sum * (raw.1.2 + 1) := by
  dsimp only [rawReduceLeToEq]
  have hfl : ((List.range raw.2.1.1.length).filter fun r =>
      decide (raw.2.1.1.getD r 0 < (raw.1.2 * raw.2.2.2.2.sum : ℤ))).length ≤
      raw.2.1.1.length :=
    (List.length_filter_le _ _).trans (by simp)
  refine ⟨by simpa only [List.length_map] using hfl, by omega,
    by simp only [List.length_append, List.length_replicate]; omega, ?_⟩
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul]
  have hmul : ((List.range raw.2.1.1.length).filter fun r =>
      decide (raw.2.1.1.getD r 0 < (raw.1.2 * raw.2.2.2.2.sum : ℤ))).length *
        (2 * raw.2.2.2.2.sum * max raw.1.2 1) ≤
      raw.2.1.1.length * (2 * raw.2.2.2.2.sum * (raw.1.2 + 1)) :=
    Nat.mul_le_mul hfl (Nat.mul_le_mul_left _ (by omega))
  have hrew : raw.2.1.1.length * (2 * raw.2.2.2.2.sum * (raw.1.2 + 1)) =
      2 * raw.2.1.1.length * raw.2.2.2.2.sum * (raw.1.2 + 1) := by ring
  omega

end Papers.arxiv_2501_04859
