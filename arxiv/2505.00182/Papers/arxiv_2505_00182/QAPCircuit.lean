module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.GateGadgets
public import Papers.arxiv_2505_00182.QAPReduction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed 2D Grid Circuit and UDG Compilation for the Reduced QAP (Section 4.3)

This module constructs the explicit closed 2D Carcassonne weighted circuit `qapCircuit hm I` and
its `4 × 4` king's graph unit disk graph compilation `qapCompiled hm I` for every
`(m + 1) × (m + 1)` QAP instance `I` (`m ≥ 1`), corresponding to Section 4.3 (`main.tex:727-750`) of
*Quantum Approaches to the Quadratic Assignment Problem* (`arXiv:2505.00182`).

- **Grid layout**: Closed-form cell classifier `qapClassify hm p : Option (QAPTileTag m)` placing
  the `m²` biased variable caps along the top row, the upper-triangular crossing lattice (`XingBias`
  for `i ≠ j` and `Xing11Restr` for `i = j`), the `C_OR` chain in column `m`, the planar left bus
  in columns `0 .. m - 1`, and the `C_AND` chain in row `0`.
- **Main results**:
  - `qapCircuit_isClosed`: `qapCircuit hm I` is closed (`V_con = ∅`).
  - `isUnitDiskGraph_qapGraph`: `(qapCompiled hm I).graph` is a genuine Euclidean unit disk graph.
  - `qapCompiled_isCorrect`: Theorem 3.5 correctness of `qapCompiled hm I` with explicit integer
    parameter `qapCompiledK hm I`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Grid Coordinate Functions -/

/-- Top row index `1 + m(m + 1)` holding the `m²` biased variable caps. -/
@[expose]
def qapTopRow (m : ℕ) : ℤ :=
  1 + (m : ℤ) * ((m : ℤ) + 1)

/-- Lattice column index `m + 1 + x * m + i` of vertical wire `(x, i)`. -/
@[expose]
def qapCol (m : ℕ) (x i : Fin m) : ℤ :=
  (m : ℤ) + 1 + (x : ℤ) * (m : ℤ) + (i : ℤ)

/-- Spacer row index `1 + x * (m + 1)` carrying the `C_OR` output `y_x` leftward to bus `x`. -/
@[expose]
def qapSpRow (m : ℕ) (x : Fin m) : ℤ :=
  1 + (x : ℤ) * ((m : ℤ) + 1)

/-- Lattice row index `1 + x * (m + 1) + (m - i)` of horizontal wire `(x, i)`. -/
@[expose]
def qapRow (m : ℕ) (x i : Fin m) : ℤ :=
  1 + (x : ℤ) * ((m : ℤ) + 1) + ((m : ℤ) - (i : ℤ))

/-- Left-bus column index `m - 1 - x` routing `y_x` downward into `C_AND`. -/
@[expose]
def qapBusCol (m : ℕ) (x : Fin m) : ℤ :=
  (m : ℤ) - 1 - (x : ℤ)

theorem qapTopRow_eq (m : ℕ) : qapTopRow m = 1 + (m : ℤ) * ((m : ℤ) + 1) := rfl
theorem qapCol_eq (m : ℕ) (x i : Fin m) :
    qapCol m x i = (m : ℤ) + 1 + (x : ℤ) * (m : ℤ) + (i : ℤ) := rfl
theorem qapSpRow_eq (m : ℕ) (x : Fin m) : qapSpRow m x = 1 + (x : ℤ) * ((m : ℤ) + 1) := rfl
theorem qapRow_eq (m : ℕ) (x i : Fin m) :
    qapRow m x i = 1 + (x : ℤ) * ((m : ℤ) + 1) + ((m : ℤ) - (i : ℤ)) := rfl
theorem qapBusCol_eq (m : ℕ) (x : Fin m) : qapBusCol m x = (m : ℤ) - 1 - (x : ℤ) := rfl

theorem qapCol_bounds {m : ℕ} (x i : Fin m) :
    (m : ℤ) + 1 ≤ qapCol m x i ∧ qapCol m x i ≤ (m : ℤ) + (m : ℤ) * (m : ℤ) := by
  dsimp only [qapCol]
  have hx : (x : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hi : (i : ℤ) ≤ (m : ℤ) - 1 := by omega
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℤ) x.1, Nat.cast_nonneg (α := ℤ) i.1,
      Nat.cast_nonneg (α := ℤ) m]
  · nlinarith

theorem qapRow_bounds {m : ℕ} (x i : Fin m) :
    1 ≤ qapRow m x i ∧ qapRow m x i ≤ (m : ℤ) * ((m : ℤ) + 1) := by
  dsimp only [qapRow]
  have hx : (x : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hi : (i : ℤ) ≤ (m : ℤ) - 1 := by omega
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℤ) x.1, Nat.cast_nonneg (α := ℤ) m]
  · nlinarith

theorem qapSpRow_bounds {m : ℕ} (x : Fin m) :
    1 ≤ qapSpRow m x ∧ qapSpRow m x ≤ (m : ℤ) * ((m : ℤ) + 1) := by
  dsimp only [qapSpRow]
  have hx : (x : ℤ) ≤ (m : ℤ) - 1 := by omega
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℤ) x.1, Nat.cast_nonneg (α := ℤ) m]
  · nlinarith

theorem qapCol_div {m : ℕ} (x i : Fin m) :
    (qapCol m x i - ((m : ℤ) + 1)) / (m : ℤ) = (x : ℤ) := by
  dsimp only [qapCol]
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hm : (0 : ℤ) < (m : ℤ) := by omega
  have heq : (m : ℤ) + 1 + (x : ℤ) * (m : ℤ) + (i : ℤ) - ((m : ℤ) + 1) =
      (i : ℤ) + (x : ℤ) * (m : ℤ) := by ring
  rw [heq, Int.add_mul_ediv_right _ _ (ne_of_gt hm),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem qapCol_mod {m : ℕ} (x i : Fin m) :
    (qapCol m x i - ((m : ℤ) + 1)) % (m : ℤ) = (i : ℤ) := by
  dsimp only [qapCol]
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hm : (0 : ℤ) < (m : ℤ) := by omega
  have heq : (m : ℤ) + 1 + (x : ℤ) * (m : ℤ) + (i : ℤ) - ((m : ℤ) + 1) =
      (i : ℤ) + (x : ℤ) * (m : ℤ) := by ring
  rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

theorem qapRow_div {m : ℕ} (x i : Fin m) :
    (qapRow m x i - 1) / ((m : ℤ) + 1) = (x : ℤ) := by
  dsimp only [qapRow]
  have hm : (0 : ℤ) < (m : ℤ) + 1 := by omega
  have heq : 1 + (x : ℤ) * ((m : ℤ) + 1) + ((m : ℤ) - (i : ℤ)) - 1 =
      ((m : ℤ) - (i : ℤ)) + (x : ℤ) * ((m : ℤ) + 1) := by ring
  rw [heq, Int.add_mul_ediv_right _ _ (ne_of_gt hm),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem qapRow_mod {m : ℕ} (x i : Fin m) :
    (qapRow m x i - 1) % ((m : ℤ) + 1) = (m : ℤ) - (i : ℤ) := by
  dsimp only [qapRow]
  have heq : 1 + (x : ℤ) * ((m : ℤ) + 1) + ((m : ℤ) - (i : ℤ)) - 1 =
      ((m : ℤ) - (i : ℤ)) + (x : ℤ) * ((m : ℤ) + 1) := by ring
  rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

theorem qapSpRow_div {m : ℕ} (x : Fin m) :
    (qapSpRow m x - 1) / ((m : ℤ) + 1) = (x : ℤ) := by
  dsimp only [qapSpRow]
  have hm : (0 : ℤ) < (m : ℤ) + 1 := by omega
  have heq : 1 + (x : ℤ) * ((m : ℤ) + 1) - 1 = (x : ℤ) * ((m : ℤ) + 1) := by ring
  rw [heq, Int.mul_ediv_cancel _ (ne_of_gt hm)]

theorem qapSpRow_mod {m : ℕ} (x : Fin m) :
    (qapSpRow m x - 1) % ((m : ℤ) + 1) = 0 := by
  dsimp only [qapSpRow]
  have heq : 1 + (x : ℤ) * ((m : ℤ) + 1) - 1 = (x : ℤ) * ((m : ℤ) + 1) := by ring
  rw [heq, Int.mul_emod_left]

/-! ### Tile Tag Inductive and Closed-Form Grid Classifier -/

/-- Structural classification of each occupied grid tile in `qapCircuit hm I`. -/
inductive QAPTileTag (m : ℕ) : Type
  | varBias (x i : Fin m)
  | varCap3
  | wireH
  | wireV
  | turn12
  | turn14
  | turn23
  | xingBias (x i y j : Fin m) (hxy : x < y) (hij : i ≠ j)
  | xing11Restr (x y : Fin m) (hxy : x < y) (i : Fin m)
  | or11
  | and00

/-- Circuit tile corresponding to a `QAPTileTag` for QAP instance `I`. -/
@[expose]
def qapTileOfTag {m : ℕ} (I : QAPInstance (m + 1)) : QAPTileTag m → CircuitTile
  | .varBias x i => varBiasTile (reducedLinearWeight I x i)
  | .varCap3 => varCap3Tile
  | .wireH => wireHTile
  | .wireV => wireVTile
  | .turn12 => turn12Tile
  | .turn14 => turn14Tile
  | .turn23 => turn23Tile
  | .xingBias x i y j _ _ => xingBiasTile (reducedQuadWeight I x i y j)
  | .xing11Restr _ _ _ _ => xing11RestrTile
  | .or11 => or11Tile
  | .and00 => and00Tile

@[simp] theorem qapTileOfTag_varBias {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) :
    qapTileOfTag I (.varBias x i) = varBiasTile (reducedLinearWeight I x i) := rfl
@[simp] theorem qapTileOfTag_varCap3 {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .varCap3 =
  varCap3Tile := rfl
@[simp] theorem qapTileOfTag_wireH {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .wireH =
  wireHTile := rfl
@[simp] theorem qapTileOfTag_wireV {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .wireV =
  wireVTile := rfl
@[simp] theorem qapTileOfTag_turn12 {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .turn12 =
  turn12Tile := rfl
@[simp] theorem qapTileOfTag_turn14 {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .turn14 =
  turn14Tile := rfl
@[simp] theorem qapTileOfTag_turn23 {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .turn23 =
  turn23Tile := rfl
@[simp] theorem qapTileOfTag_xingBias {m : ℕ} (I : QAPInstance (m + 1)) {x i y j : Fin m}
    (hxy : x < y) (hij : i ≠ j) :
    qapTileOfTag I (.xingBias x i y j hxy hij) = xingBiasTile (reducedQuadWeight I x i y j) := rfl
@[simp] theorem qapTileOfTag_xing11Restr {m : ℕ} (I : QAPInstance (m + 1)) {x y : Fin m}
    (hxy : x < y) (i : Fin m) : qapTileOfTag I (.xing11Restr x y hxy i) = xing11RestrTile := rfl
@[simp] theorem qapTileOfTag_or11 {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .or11 =
  or11Tile := rfl
@[simp] theorem qapTileOfTag_and00 {m : ℕ} (I : QAPInstance (m + 1)) : qapTileOfTag I .and00 =
  and00Tile := rfl

/-- Compiled `4 × 4` king's graph gadget corresponding to a `QAPTileTag`. -/
@[expose]
noncomputable def qapCompiledOfTag {m : ℕ} (I : QAPInstance (m + 1)) :
    (t : QAPTileTag m) → CompiledTile (qapTileOfTag I t)
  | .varBias x i => varBiasCompiled (reducedLinearWeight I x i)
  | .varCap3 => varCap3Compiled
  | .wireH => wireHCompiled
  | .wireV => wireVCompiled
  | .turn12 => turn12Compiled
  | .turn14 => turn14Compiled
  | .turn23 => turn23Compiled
  | .xingBias x i y j _ _ => xingBiasCompiled (reducedQuadWeight I x i y j)
  | .xing11Restr _ _ _ _ => xing11RestrCompiled
  | .or11 => or11Compiled
  | .and00 => and00Compiled

@[simp] theorem qapCompiledOfTag_varBias {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) :
    qapCompiledOfTag I (.varBias x i) = varBiasCompiled (reducedLinearWeight I x i) := rfl
@[simp] theorem qapCompiledOfTag_varCap3 {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .varCap3 = varCap3Compiled := rfl
@[simp] theorem qapCompiledOfTag_wireH {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .wireH = wireHCompiled := rfl
@[simp] theorem qapCompiledOfTag_wireV {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .wireV = wireVCompiled := rfl
@[simp] theorem qapCompiledOfTag_turn12 {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .turn12 = turn12Compiled := rfl
@[simp] theorem qapCompiledOfTag_turn14 {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .turn14 = turn14Compiled := rfl
@[simp] theorem qapCompiledOfTag_turn23 {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .turn23 = turn23Compiled := rfl
@[simp] theorem qapCompiledOfTag_xingBias {m : ℕ} (I : QAPInstance (m + 1)) {x i y j : Fin m}
    (hxy : x < y) (hij : i ≠ j) : qapCompiledOfTag I (.xingBias x i y j hxy hij) =
      xingBiasCompiled (reducedQuadWeight I x i y j) := rfl
@[simp] theorem qapCompiledOfTag_xing11Restr {m : ℕ} (I : QAPInstance (m + 1)) {x y : Fin m}
    (hxy : x < y) (i : Fin m) :
    qapCompiledOfTag I (.xing11Restr x y hxy i) = xing11RestrCompiled := rfl
@[simp] theorem qapCompiledOfTag_or11 {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .or11 = or11Compiled := rfl
@[simp] theorem qapCompiledOfTag_and00 {m : ℕ} (I : QAPInstance (m + 1)) :
    qapCompiledOfTag I .and00 = and00Compiled := rfl

/-- Integer parameter `k_T` of each tile gadget. -/
@[expose]
def qapTagK {m : ℕ} : QAPTileTag m → ℤ
  | .varBias _ _ => 2
  | .varCap3 => 2
  | .wireH => 5
  | .wireV => 5
  | .turn12 => 3
  | .turn14 => 4
  | .turn23 => 4
  | .xingBias _ _ _ _ _ _ => 10
  | .xing11Restr _ _ _ _ => 10
  | .or11 => 6
  | .and00 => 6

/-- Real parameter `wTilde_T` of each tile gadget. -/
@[expose]
def qapTagWTilde {m : ℕ} (I : QAPInstance (m + 1)) : QAPTileTag m → ℝ
  | .varBias x i => |reducedLinearWeight I x i|
  | .xingBias x i y j _ _ => |reducedQuadWeight I x i y j|
  | _ => 0

theorem qapTag_localCorrect {m : ℕ} (I : QAPInstance (m + 1)) (t : QAPTileTag m) :
    IsLocalCorrectCompilation (qapCompiledOfTag I t) (qapTagK t) (qapTagWTilde I t) := by
  cases t with
  | varBias x i => exact varBias_localCorrect _
  | varCap3 => exact varCap3_localCorrect
  | wireH => exact wireH_localCorrect
  | wireV => exact wireV_localCorrect
  | turn12 => exact turn12_localCorrect
  | turn14 => exact turn14_localCorrect
  | turn23 => exact turn23_localCorrect
  | xingBias x i y j _ _ => exact xingBias_localCorrect _
  | xing11Restr _ _ _ _ => exact xing11Restr_localCorrect
  | or11 => exact or11_localCorrect
  | and00 => exact and00_localCorrect

theorem qapDiv_lt_of_le_mul {a b : ℤ} {m : ℕ} (hab : a < (m : ℤ) * b) (hb : 0 < b) :
    a / b < (m : ℤ) := by
  rw [Int.ediv_lt_iff_lt_mul hb]
  linarith

/-- Closed-form classifier placing every tile of `qapCircuit hm I` on `ℤ × ℤ`. -/
@[expose]
def qapClassify {m : ℕ} (hm : 1 ≤ m) (p : ℤ × ℤ) : Option (QAPTileTag m) :=
  let c := p.1
  let r := p.2
  if hr0 : r = 0 then
    if c = 0 then some .turn12
    else if 1 ≤ c ∧ c < (m : ℤ) then some .and00
    else if c = (m : ℤ) then some .varCap3
    else none
  else if hrTop : r = qapTopRow m then
    if hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ) then
      have hmpos : (0 : ℤ) < (m : ℤ) := by omega
      have hdiff0 : 0 ≤ c - ((m : ℤ) + 1) := by omega
      have hdiffLt : c - ((m : ℤ) + 1) < (m : ℤ) * (m : ℤ) := by nlinarith
      let xVal := (c - ((m : ℤ) + 1)) / (m : ℤ)
      let iVal := (c - ((m : ℤ) + 1)) % (m : ℤ)
      have hx0 : 0 ≤ xVal := Int.ediv_nonneg hdiff0 (le_of_lt hmpos)
      have hxlt : xVal < (m : ℤ) := qapDiv_lt_of_le_mul hdiffLt hmpos
      have hi0 : 0 ≤ iVal := Int.emod_nonneg _ (ne_of_gt hmpos)
      have hilt : iVal < (m : ℤ) := Int.emod_lt_of_pos _ hmpos
      some (.varBias ⟨xVal.toNat, by omega⟩ ⟨iVal.toNat, by omega⟩)
    else none
  else if hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1) then
    have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
    have hr1 : 0 ≤ r - 1 := by omega
    have hrLt : r - 1 < (m : ℤ) * ((m : ℤ) + 1) := by omega
    let yVal := (r - 1) / ((m : ℤ) + 1)
    let dVal := (r - 1) % ((m : ℤ) + 1)
    have hy0 : 0 ≤ yVal := Int.ediv_nonneg hr1 (le_of_lt hmp)
    have hylt : yVal < (m : ℤ) := qapDiv_lt_of_le_mul hrLt hmp
    have hd0 : 0 ≤ dVal := Int.emod_nonneg _ (ne_of_gt hmp)
    have hdlt : dVal < (m : ℤ) + 1 := Int.emod_lt_of_pos _ hmp
    let y : Fin m := ⟨yVal.toNat, by omega⟩
    if hcBus : 0 ≤ c ∧ c < (m : ℤ) then
      let rSp := 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1)
      if r < rSp then some .wireV
      else if r = rSp then some .turn14
      else if dVal = 0 then some .wireH
      else none
    else if hcOR : c = (m : ℤ) then
      if dVal = 0 then some .turn23
      else if dVal = (m : ℤ) then some .turn14
      else some .or11
    else if hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ) then
      have hmpos : (0 : ℤ) < (m : ℤ) := by omega
      have hdiff0 : 0 ≤ c - ((m : ℤ) + 1) := by omega
      have hdiffLt : c - ((m : ℤ) + 1) < (m : ℤ) * (m : ℤ) := by nlinarith
      let xVal := (c - ((m : ℤ) + 1)) / (m : ℤ)
      let iVal := (c - ((m : ℤ) + 1)) % (m : ℤ)
      have hx0 : 0 ≤ xVal := Int.ediv_nonneg hdiff0 (le_of_lt hmpos)
      have hxlt : xVal < (m : ℤ) := qapDiv_lt_of_le_mul hdiffLt hmpos
      have hi0 : 0 ≤ iVal := Int.emod_nonneg _ (ne_of_gt hmpos)
      have hilt : iVal < (m : ℤ) := Int.emod_lt_of_pos _ hmpos
      let x : Fin m := ⟨xVal.toNat, by omega⟩
      let i : Fin m := ⟨iVal.toNat, by omega⟩
      if hd0eq : dVal = 0 then
        if x < y then some .wireV else none
      else
        let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
        if hxy : x < y then
          if hij : i = j then some (.xing11Restr x y hxy i)
          else some (.xingBias x i y j hxy hij)
        else if x = y then
          if j < i then some .wireV
          else if j = i then some .turn23
          else some .wireH
        else none
    else none
  else none

/-! ### Exact Edge Wire Predicates and Closedness / Matching Proof -/

/-- Closed-form predicate for whether cell `(c, r)` has a wire on its `top` edge. -/
private def qapHasTop (m : ℕ) (c r : ℤ) : Prop :=
  (0 ≤ c ∧ c < (m : ℤ) ∧ 0 ≤ r ∧ r < 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1)) ∨
  (c = (m : ℤ) ∧ 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1) ∧ (r - 1) % ((m : ℤ) + 1) ≠ (m : ℤ)) ∨
  ((m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ) ∧
    1 + ((c - ((m : ℤ) + 1)) / (m : ℤ)) * ((m : ℤ) + 1) +
      ((m : ℤ) - (c - ((m : ℤ) + 1)) % (m : ℤ)) ≤ r ∧
    r < qapTopRow m)

/-- Closed-form predicate for whether cell `(c, r)` has a wire on its `right` edge. -/
private def qapHasRight (m : ℕ) (c r : ℤ) : Prop :=
  (r = 0 ∧ 0 ≤ c ∧ c < (m : ℤ)) ∨
  (1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1) ∧ (r - 1) % ((m : ℤ) + 1) = 0 ∧
    (m : ℤ) - 1 - (r - 1) / ((m : ℤ) + 1) ≤ c ∧ c < (m : ℤ)) ∨
  (1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1) ∧ (r - 1) % ((m : ℤ) + 1) ≠ 0 ∧
    (m : ℤ) ≤ c ∧
    c < (m : ℤ) + 1 + ((r - 1) / ((m : ℤ) + 1)) * (m : ℤ) +
      ((m : ℤ) - (r - 1) % ((m : ℤ) + 1)))

private def qapHasEdge (m : ℕ) (p : ℤ × ℤ) : Edge → Prop
  | .right => qapHasRight m p.1 p.2
  | .top => qapHasTop m p.1 p.2
  | .left => qapHasRight m (p.1 - 1) p.2
  | .bottom => qapHasTop m p.1 (p.2 - 1)

private theorem qapHasEdge_neighbor_opp (m : ℕ) (p : ℤ × ℤ) (e : Edge) :
    qapHasEdge m (Edge.neighbor p e) e.opp ↔ qapHasEdge m p e := by
  rcases p with ⟨c, r⟩
  cases e <;> simp [qapHasEdge]

private theorem tag_wires_iff {m : ℕ} (I : QAPInstance (m + 1)) (t : QAPTileTag m) (e : Edge) :
    e ∈ (qapTileOfTag I t).wires ↔
      match t, e with
      | .varBias _ _, .bottom => True
      | .varCap3, .left => True
      | .wireH, .right | .wireH, .left => True
      | .wireV, .top | .wireV, .bottom => True
      | .turn12, .right | .turn12, .top => True
      | .turn14, .right | .turn14, .bottom => True
      | .turn23, .top | .turn23, .left => True
      | .xingBias _ _ _ _ _ _, _ => True
      | .xing11Restr _ _ _ _, _ => True
      | .or11, .right | .or11, .top | .or11, .bottom => True
      | .and00, .right | .and00, .top | .and00, .left => True
      | _, _ => False := by
  cases t <;> cases e <;> simp

private theorem int_div_mod_rel {a b : ℤ} (hb : 0 < b) :
    b * (a / b) + a % b = a ∧ 0 ≤ a % b ∧ a % b < b :=
  ⟨by linarith [Int.emod_add_mul_ediv a b], Int.emod_nonneg a (ne_of_gt hb),
    Int.emod_lt_of_pos a hb⟩

private theorem lattice_row_cmp {m : ℕ} (hm : 1 ≤ m) {c r : ℤ}
    (hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ))
    (hr : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)) :
    let x := (c - ((m : ℤ) + 1)) / (m : ℤ)
    let i := (c - ((m : ℤ) + 1)) % (m : ℤ)
    let y := (r - 1) / ((m : ℤ) + 1)
    let d := (r - 1) % ((m : ℤ) + 1)
    let rC := 1 + x * ((m : ℤ) + 1) + ((m : ℤ) - i)
    (rC ≤ r ↔ (d = 0 ∧ x < y) ∨ (d ≠ 0 ∧ (x < y ∨ (x = y ∧ (m : ℤ) - d ≤ i)))) ∧
    (rC < r ↔ (d = 0 ∧ x < y) ∨ (d ≠ 0 ∧ (x < y ∨ (x = y ∧ (m : ℤ) - d < i)))) := by
  have hmpos : (0 : ℤ) < (m : ℤ) := by omega
  have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
  have hcm := int_div_mod_rel (a := c - ((m : ℤ) + 1)) hmpos
  have hrm := int_div_mod_rel (a := r - 1) hmp
  have hxm : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) ∧ (c - ((m : ℤ) + 1)) / (m : ℤ) < (m : ℤ) :=
    ⟨Int.ediv_nonneg (by omega) (by omega), qapDiv_lt_of_le_mul (by nlinarith) hmpos⟩
  have hym : 0 ≤ (r - 1) / ((m : ℤ) + 1) ∧ (r - 1) / ((m : ℤ) + 1) < (m : ℤ) :=
    ⟨Int.ediv_nonneg (by omega) (by omega), qapDiv_lt_of_le_mul (by omega) hmp⟩
  dsimp only
  set x := (c - ((m : ℤ) + 1)) / (m : ℤ)
  set i := (c - ((m : ℤ) + 1)) % (m : ℤ)
  set y := (r - 1) / ((m : ℤ) + 1)
  set d := (r - 1) % ((m : ℤ) + 1)
  have hreq : r = 1 + y * ((m : ℤ) + 1) + d := by linarith [hrm.1]
  rw [hreq]
  constructor
  · constructor
    · intro hle
      have hxy : x ≤ y := by
        by_contra hgt; push Not at hgt
        have h1 : y + 1 ≤ x := by omega
        nlinarith [hcm.2.1, hcm.2.2, hrm.2.1, hrm.2.2]
      by_cases hd : d = 0
      · left; refine ⟨hd, ?_⟩
        by_contra hge
        have hxyeq : x = y := by omega
        rw [hxyeq, hd] at hle; omega
      · right; refine ⟨hd, ?_⟩
        rcases lt_or_eq_of_le hxy with hlt | hxyeq
        · exact Or.inl hlt
        · right; refine ⟨hxyeq, ?_⟩; rw [hxyeq] at hle; omega
    · rintro (⟨hd, hlt⟩ | ⟨_, hlt | ⟨hxyeq, hle⟩⟩)
      · have : x + 1 ≤ y := by omega
        nlinarith [hcm.2.1, hcm.2.2, hrm.2.1]
      · have : x + 1 ≤ y := by omega
        nlinarith [hcm.2.1, hcm.2.2, hrm.2.1]
      · rw [hxyeq]; omega
  · constructor
    · intro hlt
      have hxy : x ≤ y := by
        by_contra hgt; push Not at hgt
        have h1 : y + 1 ≤ x := by omega
        nlinarith [hcm.2.1, hcm.2.2, hrm.2.1, hrm.2.2]
      by_cases hd : d = 0
      · left; refine ⟨hd, ?_⟩
        by_contra hge
        have hxyeq : x = y := by omega
        rw [hxyeq, hd] at hlt; omega
      · right; refine ⟨hd, ?_⟩
        rcases lt_or_eq_of_le hxy with hlt' | hxyeq
        · exact Or.inl hlt'
        · right; refine ⟨hxyeq, ?_⟩; rw [hxyeq] at hlt; omega
    · rintro (⟨hd, hlt⟩ | ⟨_, hlt | ⟨hxyeq, hle⟩⟩)
      · have : x + 1 ≤ y := by omega
        nlinarith [hcm.2.1, hcm.2.2, hrm.2.1]
      · have : x + 1 ≤ y := by omega
        nlinarith [hcm.2.1, hcm.2.2, hrm.2.1]
      · rw [hxyeq]; omega

private theorem lattice_col_cmp {m : ℕ} (hm : 1 ≤ m) {c r : ℤ}
    (_hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ))
    (_hr : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1))
    (hdne : (r - 1) % ((m : ℤ) + 1) ≠ 0) :
    let x := (c - ((m : ℤ) + 1)) / (m : ℤ)
    let i := (c - ((m : ℤ) + 1)) % (m : ℤ)
    let y := (r - 1) / ((m : ℤ) + 1)
    let j := (m : ℤ) - (r - 1) % ((m : ℤ) + 1)
    let cC := (m : ℤ) + 1 + y * (m : ℤ) + j
    (c < cC ↔ x < y ∨ (x = y ∧ i < j)) ∧
    (c ≤ cC ↔ x < y ∨ (x = y ∧ i ≤ j)) := by
  have hmpos : (0 : ℤ) < (m : ℤ) := by omega
  have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
  have hcm := int_div_mod_rel (a := c - ((m : ℤ) + 1)) hmpos
  have hrm := int_div_mod_rel (a := r - 1) hmp
  dsimp only
  set x := (c - ((m : ℤ) + 1)) / (m : ℤ)
  set i := (c - ((m : ℤ) + 1)) % (m : ℤ)
  set y := (r - 1) / ((m : ℤ) + 1)
  set d := (r - 1) % ((m : ℤ) + 1)
  have hceq : c = (m : ℤ) + 1 + x * (m : ℤ) + i := by linarith [hcm.1]
  rw [hceq]
  have hj0 : 0 ≤ (m : ℤ) - d ∧ (m : ℤ) - d < (m : ℤ) := by omega
  constructor
  · constructor
    · intro hlt
      have hxy : x ≤ y := by
        by_contra hgt; push Not at hgt
        have h1 : y + 1 ≤ x := by omega
        nlinarith [hcm.2.1, hcm.2.2, hj0.1, hj0.2]
      rcases lt_or_eq_of_le hxy with h | hxyeq
      · exact Or.inl h
      · exact Or.inr ⟨hxyeq, by rw [hxyeq] at hlt; omega⟩
    · rintro (hlt | ⟨hxyeq, hilt⟩)
      · have : x + 1 ≤ y := by omega
        nlinarith [hcm.2.1, hcm.2.2, hj0.1, hj0.2]
      · rw [hxyeq]; omega
  · constructor
    · intro hle
      have hxy : x ≤ y := by
        by_contra hgt; push Not at hgt
        have h1 : y + 1 ≤ x := by omega
        nlinarith [hcm.2.1, hcm.2.2, hj0.1, hj0.2]
      rcases lt_or_eq_of_le hxy with h | hxyeq
      · exact Or.inl h
      · exact Or.inr ⟨hxyeq, by rw [hxyeq] at hle; omega⟩
    · rintro (hlt | ⟨hxyeq, hile⟩)
      · have : x + 1 ≤ y := by omega
        nlinarith [hcm.2.1, hcm.2.2, hj0.1, hj0.2]
      · rw [hxyeq]; omega

/-- Master characterization: cell `p` carries a wire on edge `e` in `qapClassify hm` if and only
if the pure arithmetic predicate `qapHasEdge m p e` holds. -/
private theorem qapClassify_hasEdge_iff {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (p : ℤ × ℤ) (e : Edge) :
    (∃ t, qapClassify hm p = some t ∧ e ∈ (qapTileOfTag I t).wires) ↔ qapHasEdge m p e := by
  rcases p with ⟨c, r⟩
  have hmpos : (0 : ℤ) < (m : ℤ) := by omega
  have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
  have hTop_eq : qapTopRow m = 1 + (m : ℤ) * ((m : ℤ) + 1) := rfl
  have hTop_pos : 1 < qapTopRow m := by dsimp [qapTopRow]; nlinarith
  by_cases hr0 : r = 0
  · subst hr0
    have hcl : qapClassify hm (c, 0) =
        if c = 0 then some .turn12
        else if 1 ≤ c ∧ c < (m : ℤ) then some .and00
        else if c = (m : ℤ) then some .varCap3 else none := by
      unfold qapClassify; simp only [↓reduceDIte]
    cases e
    · -- right at r = 0
      rw [hcl]; simp only [qapHasEdge, qapHasRight]
      constructor
      · rintro ⟨t, ht, he⟩
        split_ifs at ht <;> cases ht <;> simp only [tag_wires_iff] at he
        · left; exact ⟨trivial, by omega, by omega⟩
        · left; exact ⟨trivial, by omega, by omega⟩
      · rintro (⟨_, hc0, hcm⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · by_cases h0 : c = 0
          · exact ⟨.turn12, by simp [h0], by simp⟩
          · exact ⟨.and00, by simp [h0, (show 1 ≤ c ∧ c < (m : ℤ) by omega)],
              by simp⟩
        · omega
        · omega
    · -- top at r = 0
      rw [hcl]; simp only [qapHasEdge, qapHasTop]
      constructor
      · rintro ⟨t, ht, he⟩
        split_ifs at ht <;> cases ht <;> simp only [tag_wires_iff] at he
        · left; refine ⟨by omega, by omega, le_refl 0, ?_⟩; nlinarith
        · left; refine ⟨by omega, by omega, le_refl 0, ?_⟩; nlinarith
      · rintro (⟨hc0, hcm, _, _⟩ | ⟨_, h1, _⟩ | ⟨hc1, hc2, hle, _⟩)
        · by_cases h0 : c = 0
          · exact ⟨.turn12, by simp [h0], by simp⟩
          · exact ⟨.and00, by simp [h0, (show 1 ≤ c ∧ c < (m : ℤ) by omega)],
              by simp⟩
        · omega
        · have hcm := int_div_mod_rel (a := c - ((m : ℤ) + 1)) hmpos
          have hx0 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
          nlinarith [hcm.2.2]
    · -- left at r = 0
      rw [hcl]; simp only [qapHasEdge, qapHasRight]
      constructor
      · rintro ⟨t, ht, he⟩
        split_ifs at ht <;> cases ht <;> simp only [tag_wires_iff] at he
        · left; exact ⟨trivial, by omega, by omega⟩
        · left; exact ⟨trivial, by omega, by omega⟩
      · rintro (⟨_, hc0, hcm⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · by_cases hceq : c = (m : ℤ)
          · refine ⟨.varCap3, ?_, by simp⟩
            rw [hceq]
            have hm0 : (m : ℤ) ≠ 0 := by omega
            have hnot : ¬ (1 ≤ (m : ℤ) ∧ (m : ℤ) < (m : ℤ)) := by omega
            simp only [hm0, hnot, ↓reduceIte]
          · refine ⟨.and00, ?_, by simp⟩
            simp [(show c ≠ 0 by omega), (show 1 ≤ c ∧ c < (m : ℤ) by omega)]
        · omega
        · omega
    · -- bottom at r = 0
      rw [hcl]; simp only [qapHasEdge, qapHasTop]
      constructor
      · rintro ⟨t, ht, he⟩
        split_ifs at ht <;> cases ht <;> simp only [tag_wires_iff] at he
      · rintro (⟨_, _, h0, _⟩ | ⟨_, h1, _⟩ | ⟨hc1, hc2, hle, _⟩)
        · omega
        · omega
        · have hcm := int_div_mod_rel (a := c - ((m : ℤ) + 1)) hmpos
          have hx0 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
          nlinarith [hcm.2.2]
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop
      have hcl : qapClassify hm (c, qapTopRow m) =
          if hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ) then
            some (.varBias
              ⟨((c - ((m : ℤ) + 1)) / (m : ℤ)).toNat, by
                have h1 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
                have h2 := qapDiv_lt_of_le_mul (m := m) (a := c - ((m : ℤ) + 1)) (b := m)
                  (by nlinarith) hmpos
                omega⟩
              ⟨((c - ((m : ℤ) + 1)) % (m : ℤ)).toNat, by
                have h1 := Int.emod_nonneg (c - ((m : ℤ) + 1)) (ne_of_gt hmpos)
                have h2 := Int.emod_lt_of_pos (c - ((m : ℤ) + 1)) hmpos
                omega⟩)
          else none := by
        unfold qapClassify; simp only [hr0, ↓reduceDIte]
      cases e
      · -- right at top row
        rw [hcl]; simp only [qapHasEdge, qapHasRight]
        constructor
        · rintro ⟨t, ht, he⟩; split_ifs at ht; cases ht; simp only [tag_wires_iff] at he
        · rintro (⟨h, _⟩ | ⟨_, hle, _⟩ | ⟨_, hle, _⟩) <;> dsimp [qapTopRow] at * <;> nlinarith
      · -- top at top row
        rw [hcl]; simp only [qapHasEdge, qapHasTop]
        constructor
        · rintro ⟨t, ht, he⟩; split_ifs at ht; cases ht; simp only [tag_wires_iff] at he
        · rintro (⟨hc0, _, _, hlt⟩ | ⟨_, _, hle, _⟩ | ⟨_, _, _, hlt⟩) <;>
            dsimp [qapTopRow] at * <;> nlinarith
      · -- left at top row
        rw [hcl]; simp only [qapHasEdge, qapHasRight]
        constructor
        · rintro ⟨t, ht, he⟩; split_ifs at ht; cases ht; simp only [tag_wires_iff] at he
        · rintro (⟨h, _⟩ | ⟨_, hle, _⟩ | ⟨_, hle, _⟩) <;> dsimp [qapTopRow] at * <;> nlinarith
      · -- bottom at top row
        rw [hcl]; simp only [qapHasEdge, qapHasTop]
        constructor
        · rintro ⟨t, ht, _⟩
          by_cases hc : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
          · right; right
            have hcm := int_div_mod_rel (a := c - ((m : ℤ) + 1)) hmpos
            have hxlt := qapDiv_lt_of_le_mul (m := m) (a := c - ((m : ℤ) + 1)) (b := m)
              (by nlinarith) hmpos
            refine ⟨hc.1, hc.2, ?_, by dsimp [qapTopRow]; omega⟩
            have hxle : (c - ((m : ℤ) + 1)) / (m : ℤ) ≤ (m : ℤ) - 1 := by omega
            dsimp [qapTopRow]
            nlinarith [hcm.2.1, hcm.2.2]
          · simp only [hc, ↓reduceDIte, reduceCtorEq] at ht
        · rintro (⟨hc0, hcm, _, hlt⟩ | ⟨_, _, hle, hmod⟩ | ⟨hc1, hc2, _, _⟩)
          · dsimp [qapTopRow] at hlt; nlinarith
          · have hmod_m : (qapTopRow m - 1 - 1) % ((m : ℤ) + 1) = (m : ℤ) := by
              have heq : qapTopRow m - 1 - 1 = (m : ℤ) + ((m : ℤ) - 1) * ((m : ℤ) + 1) := by
                dsimp [qapTopRow]; ring
              rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
            exact absurd hmod_m hmod
          · refine ⟨.varBias
              ⟨((c - ((m : ℤ) + 1)) / (m : ℤ)).toNat, by
                have h1 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) :=
                  Int.ediv_nonneg (by omega) (by omega)
                have h2 := qapDiv_lt_of_le_mul (m := m) (a := c - ((m : ℤ) + 1)) (b := m)
                  (by nlinarith) hmpos
                omega⟩
              ⟨((c - ((m : ℤ) + 1)) % (m : ℤ)).toNat, by
                have h1 := Int.emod_nonneg (c - ((m : ℤ) + 1)) (ne_of_gt hmpos)
                have h2 := Int.emod_lt_of_pos (c - ((m : ℤ) + 1)) hmpos
                omega⟩,
              by simp only [hc1, hc2, and_self, ↓reduceDIte], by simp⟩
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · -- Middle rows `1 ≤ r ≤ m(m+1)`
        have hrm := int_div_mod_rel (a := r - 1) hmp
        have hy0 : 0 ≤ (r - 1) / ((m : ℤ) + 1) := Int.ediv_nonneg (by omega) (by omega)
        have hylt : (r - 1) / ((m : ℤ) + 1) < (m : ℤ) :=
          qapDiv_lt_of_le_mul (by omega) hmp
        have hreq : r = 1 + ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) +
            (r - 1) % ((m : ℤ) + 1) := by linarith [hrm.1]
        by_cases hcBus : 0 ≤ c ∧ c < (m : ℤ)
        · -- Left bus columns `0 ≤ c < m`
          set rSp := 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1)
          have hcl : qapClassify hm (c, r) =
              if r < rSp then some .wireV
              else if r = rSp then some .turn14
              else if (r - 1) % ((m : ℤ) + 1) = 0 then some .wireH
              else none := by
            unfold qapClassify
            simp only [hr0, hrTop, hrMid, hcBus, and_self, ↓reduceDIte, rSp]
          have hrSp_rel :
              (r = rSp → (r - 1) % ((m : ℤ) + 1) = 0 ∧ (r - 1) / ((m : ℤ) + 1) = (m : ℤ) - 1 - c) ∧
              ((r - 1) % ((m : ℤ) + 1) = 0 →
                ((m : ℤ) - 1 - (r - 1) / ((m : ℤ) + 1) ≤ c ↔ rSp ≤ r) ∧
                ((m : ℤ) - 1 - (r - 1) / ((m : ℤ) + 1) < c ↔ rSp < r)) := by
            refine ⟨fun h ↦ ?_, fun hd0 ↦ ?_⟩
            · have heq : r - 1 = ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) := by dsimp [rSp] at h; omega
              rw [heq, Int.mul_emod_left, Int.mul_ediv_cancel _ (ne_of_gt hmp)]
              exact ⟨rfl, rfl⟩
            · constructor <;> constructor <;> intro h <;> dsimp [rSp] at * <;> nlinarith [hreq, hd0]
          cases e
          · -- right in left bus
            rw [hcl]; simp only [qapHasEdge, qapHasRight]
            constructor
            · rintro ⟨t, ht, he⟩
              split_ifs at ht with hlt heq hd0 <;> cases ht <;> simp only [tag_wires_iff] at he
              · right; left; have h' := hrSp_rel.1 heq
                exact ⟨hrMid.1, hrMid.2, h'.1, by omega, hcBus.2⟩
              · right; left
                exact ⟨hrMid.1, hrMid.2, hd0, (hrSp_rel.2 hd0).1.mpr (by omega), hcBus.2⟩
            · rintro (⟨h, _⟩ | ⟨_, _, hd0, hle, _⟩ | ⟨_, _, _, hle, _⟩)
              · omega
              · have hge := (hrSp_rel.2 hd0).1.mp hle
                by_cases heq : r = rSp
                · exact ⟨.turn14, by simp [heq], by simp⟩
                · exact ⟨.wireH, by simp [(show ¬ r < rSp by omega), heq, hd0],
                    by simp⟩
              · omega
          · -- top in left bus
            rw [hcl]; simp only [qapHasEdge, qapHasTop]
            constructor
            · rintro ⟨t, ht, he⟩
              split_ifs at ht with hlt heq hd0 <;> cases ht <;> simp only [tag_wires_iff] at he
              left; exact ⟨hcBus.1, hcBus.2, by omega, hlt⟩
            · rintro (⟨_, _, _, hlt⟩ | ⟨hc, _⟩ | ⟨hc, _⟩)
              · exact ⟨.wireV, by simp [(show r < rSp from hlt)], by simp⟩
              · omega
              · omega
          · -- left in left bus
            rw [hcl]; simp only [qapHasEdge, qapHasRight]
            constructor
            · rintro ⟨t, ht, he⟩
              split_ifs at ht with hlt heq hd0 <;> cases ht <;> simp only [tag_wires_iff] at he
              right; left
              have hgt := (hrSp_rel.2 hd0).2.mpr (by omega)
              exact ⟨hrMid.1, hrMid.2, hd0, by omega, by omega⟩
            · rintro (⟨h, _⟩ | ⟨_, _, hd0, hle, _⟩ | ⟨_, _, _, hle, _⟩)
              · omega
              · have hgt := (hrSp_rel.2 hd0).2.mp (by omega)
                exact ⟨.wireH, by simp [(show ¬ r < rSp by omega), (show r ≠ rSp by omega), hd0],
                  by simp⟩
              · omega
          · -- bottom in left bus
            rw [hcl]; simp only [qapHasEdge, qapHasTop]
            constructor
            · rintro ⟨t, ht, he⟩
              split_ifs at ht with hlt heq hd0 <;> cases ht <;> simp only [tag_wires_iff] at he
              · left; exact ⟨hcBus.1, hcBus.2, by omega, by omega⟩
              · left; exact ⟨hcBus.1, hcBus.2, by omega, by omega⟩
            · rintro (⟨_, _, _, hlt⟩ | ⟨hc, _⟩ | ⟨hc, _⟩)
              · by_cases hlt' : r < rSp
                · exact ⟨.wireV, by simp [hlt'], by simp⟩
                · exact ⟨.turn14, by simp [(show r = rSp by omega)], by simp⟩
              · omega
              · omega
        · by_cases hcOR : c = (m : ℤ)
          · -- Column `c = m` (`C_OR`)
            subst hcOR
            have hnotBus : ¬ (0 ≤ (m : ℤ) ∧ (m : ℤ) < (m : ℤ)) := by omega
            have hcl : qapClassify hm ((m : ℤ), r) =
                if (r - 1) % ((m : ℤ) + 1) = 0 then some .turn23
                else if (r - 1) % ((m : ℤ) + 1) = (m : ℤ) then some .turn14
                else some .or11 := by
              unfold qapClassify
              simp only [hr0, hrTop, hrMid, hnotBus, and_self, ↓reduceDIte]
            cases e
            · -- right in col m
              rw [hcl]; simp only [qapHasEdge, qapHasRight]
              constructor
              · rintro ⟨t, ht, he⟩
                split_ifs at ht with hd0 hdm <;> cases ht <;> simp only [tag_wires_iff] at he
                · right; right; refine ⟨hrMid.1, hrMid.2, hd0, le_refl _, ?_⟩
                  nlinarith [hy0, hrm.2.2]
                · right; right; refine ⟨hrMid.1, hrMid.2, hd0, le_refl _, ?_⟩
                  nlinarith [hy0, hrm.2.2]
              · rintro (⟨h, _⟩ | ⟨_, _, _, _, hlt⟩ | ⟨_, _, hdne, _, _⟩)
                · omega
                · omega
                · by_cases hdm : (r - 1) % ((m : ℤ) + 1) = (m : ℤ)
                  · exact ⟨.turn14, by simp [hdm, (show m ≠ 0 by omega)],
                      by simp⟩
                  · exact ⟨.or11, by simp [hdne, hdm], by simp⟩
            · -- top in col m
              rw [hcl]; simp only [qapHasEdge, qapHasTop]
              constructor
              · rintro ⟨t, ht, he⟩
                split_ifs at ht with hd0 hdm <;> cases ht <;> simp only [tag_wires_iff] at he
                · right; left; exact ⟨trivial, hrMid.1, hrMid.2, by omega⟩
                · right; left; exact ⟨trivial, hrMid.1, hrMid.2, hdm⟩
              · rintro (⟨_, hlt, _⟩ | ⟨_, _, _, hdm⟩ | ⟨hle, _⟩)
                · omega
                · by_cases hd0 : (r - 1) % ((m : ℤ) + 1) = 0
                  · exact ⟨.turn23, by simp [hd0], by simp⟩
                  · exact ⟨.or11, by simp [hd0, hdm], by simp⟩
                · omega
            · -- left in col m
              rw [hcl]; simp only [qapHasEdge, qapHasRight]
              constructor
              · rintro ⟨t, ht, he⟩
                split_ifs at ht with hd0 hdm <;> cases ht <;> simp only [tag_wires_iff] at he
                right; left; exact ⟨hrMid.1, hrMid.2, hd0, by omega, by omega⟩
              · rintro (⟨h, _⟩ | ⟨_, _, hd0, _, _⟩ | ⟨_, _, _, hle, _⟩)
                · omega
                · exact ⟨.turn23, by simp [hd0], by simp⟩
                · omega
            · -- bottom in col m
              rw [hcl]; simp only [qapHasEdge, qapHasTop]
              constructor
              · rintro ⟨t, ht, he⟩
                split_ifs at ht with hd0 hdm <;> cases ht <;> simp only [tag_wires_iff] at he
                · right; left
                  have hr2 : 1 ≤ r - 1 := by
                    by_contra hlt; have : r = 1 := by omega
                    subst this; simp at hd0
                  have hmod_prev : (r - 1 - 1) % ((m : ℤ) + 1) = (r - 1) % ((m : ℤ) + 1) - 1 := by
                    have heq : r - 1 - 1 = ((r - 1) % ((m : ℤ) + 1) - 1) +
                        ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) := by linarith [hrm.1]
                    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
                  exact ⟨trivial, hr2, by omega, by rw [hmod_prev]; omega⟩
                · right; left
                  have hr2 : 1 ≤ r - 1 := by
                    by_contra hlt; have : r = 1 := by omega
                    subst this; simp at hd0
                  have hmod_prev : (r - 1 - 1) % ((m : ℤ) + 1) = (r - 1) % ((m : ℤ) + 1) - 1 := by
                    have heq : r - 1 - 1 = ((r - 1) % ((m : ℤ) + 1) - 1) +
                        ((r - 1) / ((m : ℤ) + 1)) * ((m : ℤ) + 1) := by linarith [hrm.1]
                    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
                  exact ⟨trivial, hr2, by omega, by rw [hmod_prev]; omega⟩
              · rintro (⟨_, hlt, _⟩ | ⟨_, hr2, _, hmod⟩ | ⟨hle, _⟩)
                · omega
                · have hdne : (r - 1) % ((m : ℤ) + 1) ≠ 0 := by
                    intro hd0
                    have heq : r - 1 - 1 = (m : ℤ) +
                        ((r - 1) / ((m : ℤ) + 1) - 1) * ((m : ℤ) + 1) := by linarith [hrm.1]
                    have hmod_m : (r - 1 - 1) % ((m : ℤ) + 1) = (m : ℤ) := by
                      rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
                    exact hmod hmod_m
                  by_cases hdm : (r - 1) % ((m : ℤ) + 1) = (m : ℤ)
                  · exact ⟨.turn14, by simp [hdm, (show m ≠ 0 by omega)],
                      by simp⟩
                  · exact ⟨.or11, by simp [hdne, hdm], by simp⟩
                · omega
          · by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
            · -- Lattice region `m + 1 ≤ c ≤ m + m²`
              have hnotBus : ¬ (0 ≤ c ∧ c < (m : ℤ)) := by omega
              have hcm := int_div_mod_rel (a := c - ((m : ℤ) + 1)) hmpos
              have hx0 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
              have hxlt : (c - ((m : ℤ) + 1)) / (m : ℤ) < (m : ℤ) :=
                qapDiv_lt_of_le_mul (by nlinarith) hmpos
              have hrow := lattice_row_cmp hm hcLat hrMid
              set xVal := (c - ((m : ℤ) + 1)) / (m : ℤ)
              set iVal := (c - ((m : ℤ) + 1)) % (m : ℤ)
              set yVal := (r - 1) / ((m : ℤ) + 1)
              set dVal := (r - 1) % ((m : ℤ) + 1)
              let x : Fin m := ⟨xVal.toNat, by omega⟩
              let i : Fin m := ⟨iVal.toNat, by omega⟩
              let y : Fin m := ⟨yVal.toNat, by omega⟩
              have hxy_lt_iff : x < y ↔ xVal < yVal := by simp only [Fin.lt_def, x, y]; omega
              have hxy_eq_iff : x = y ↔ xVal = yVal := by simp only [Fin.ext_iff, x, y]; omega
              have hcl : qapClassify hm (c, r) =
                  if hd0 : dVal = 0 then
                    if x < y then some .wireV else none
                  else
                    let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
                    if hxy : x < y then
                      if hij : i = j then some (.xing11Restr x y hxy i)
                      else some (.xingBias x i y j hxy hij)
                    else if x = y then
                      if j < i then some .wireV
                      else if j = i then some .turn23
                      else some .wireH
                    else none := by
                unfold qapClassify
                simp only [hr0, hrTop, hrMid, hnotBus, hcOR, hcLat, and_self, ↓reduceDIte]
                rfl
              cases e
              · -- right in lattice
                rw [hcl]; simp only [qapHasEdge, qapHasRight]
                constructor
                · rintro ⟨t, ht, he⟩
                  by_cases hd0 : dVal = 0
                  · simp only [hd0, ↓reduceDIte] at ht
                    split_ifs at ht; cases ht; simp only [tag_wires_iff] at he
                  · simp only [hd0, ↓reduceDIte] at ht
                    split_ifs at ht with hxy hij hxye hjlt hjeq <;>
                      cases ht <;> simp only [tag_wires_iff] at he
                    · right; right
                      exact ⟨hrMid.1, hrMid.2, hd0, by omega,
                        (lattice_col_cmp hm hcLat hrMid hd0).1.mpr (Or.inl (hxy_lt_iff.mp hxy))⟩
                    · right; right
                      exact ⟨hrMid.1, hrMid.2, hd0, by omega,
                        (lattice_col_cmp hm hcLat hrMid hd0).1.mpr (Or.inl (hxy_lt_iff.mp hxy))⟩
                    · right; right
                      have hjlt' : ¬ ((m : ℤ) - dVal < iVal) := by
                        intro h; exact hjlt (by simp only [Fin.lt_def, i]; omega)
                      have hjeq' : (m : ℤ) - dVal ≠ iVal := by
                        intro h; exact hjeq (by ext; simp only [i]; omega)
                      exact ⟨hrMid.1, hrMid.2, hd0, by omega,
                        (lattice_col_cmp hm hcLat hrMid hd0).1.mpr
                          (Or.inr ⟨hxy_eq_iff.mp hxye, by omega⟩)⟩
                · rintro (⟨h, _⟩ | ⟨_, _, _, _, hlt⟩ | ⟨_, _, hdne, _, hclt⟩)
                  · omega
                  · omega
                  · have hcol := (lattice_col_cmp hm hcLat hrMid hdne).1.mp hclt
                    have hdne' : dVal ≠ 0 := hdne
                    let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
                    have hji_lt : j < i ↔ (m : ℤ) - dVal < iVal := by
                      simp only [Fin.lt_def, j, i]; omega
                    have hji_eq : j = i ↔ (m : ℤ) - dVal = iVal := by
                      simp only [Fin.ext_iff, j, i]; omega
                    rcases hcol with hlt | ⟨heq, hilt⟩
                    · have hxy : x < y := hxy_lt_iff.mpr hlt
                      by_cases hij : i = j
                      · exact ⟨.xing11Restr x y hxy i,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte],
                          by simp⟩
                      · exact ⟨.xingBias x i y j hxy hij,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte]; rfl,
                          by simp⟩
                    · have hxye : x = y := hxy_eq_iff.mpr heq
                      have hnotjlt : ¬ j < i := by omega
                      have hnotjeq : j ≠ i := by omega
                      exact ⟨.wireH,
                        by dsimp only [j] at hnotjlt hnotjeq
                           simp only [hdne', hxye, lt_irrefl, hnotjlt, hnotjeq, ↓reduceDIte,
                             ↓reduceIte],
                        by simp⟩
              · -- top in lattice
                rw [hcl]; simp only [qapHasEdge, qapHasTop]
                constructor
                · rintro ⟨t, ht, he⟩
                  right; right
                  refine ⟨hcLat.1, hcLat.2, hrow.1.mpr ?_, by dsimp [qapTopRow]; omega⟩
                  by_cases hd0 : dVal = 0
                  · simp only [hd0, ↓reduceDIte] at ht
                    split_ifs at ht with hxy; cases ht
                    exact Or.inl ⟨hd0, hxy_lt_iff.mp hxy⟩
                  · simp only [hd0, ↓reduceDIte] at ht
                    split_ifs at ht with hxy hij hxye hjlt hjeq <;>
                      cases ht <;> simp only [tag_wires_iff] at he
                    · exact Or.inr ⟨hd0, Or.inl (hxy_lt_iff.mp hxy)⟩
                    · exact Or.inr ⟨hd0, Or.inl (hxy_lt_iff.mp hxy)⟩
                    · have : (m : ℤ) - dVal < iVal := by simp only [Fin.lt_def, i] at hjlt; omega
                      exact Or.inr ⟨hd0, Or.inr ⟨hxy_eq_iff.mp hxye, by omega⟩⟩
                    · have : (m : ℤ) - dVal = iVal := by
                        have := congrArg Fin.val hjeq; dsimp only [i] at this; omega
                      exact Or.inr ⟨hd0, Or.inr ⟨hxy_eq_iff.mp hxye, by omega⟩⟩
                · rintro (⟨_, hlt, _⟩ | ⟨hc, _⟩ | ⟨_, _, hrle, _⟩)
                  · omega
                  · omega
                  · have hcond := hrow.1.mp hrle
                    rcases hcond with ⟨hd0, hlt⟩ | ⟨hdne, hlt | ⟨heq, hle⟩⟩
                    · have hd0' : dVal = 0 := hd0
                      have hxy : x < y := hxy_lt_iff.mpr hlt
                      exact ⟨.wireV, by simp only [hd0', hxy, ↓reduceDIte, ↓reduceIte],
                        by simp⟩
                    · have hdne' : dVal ≠ 0 := hdne
                      have hxy : x < y := hxy_lt_iff.mpr hlt
                      let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
                      by_cases hij : i = j
                      · exact ⟨.xing11Restr x y hxy i,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte],
                          by simp⟩
                      · exact ⟨.xingBias x i y j hxy hij,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte]; rfl,
                          by simp⟩
                    · have hdne' : dVal ≠ 0 := hdne
                      have hxye : x = y := hxy_eq_iff.mpr heq
                      let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
                      have hji_lt : j < i ↔ (m : ℤ) - dVal < iVal := by
                        simp only [Fin.lt_def, j, i]; omega
                      have hji_eq : j = i ↔ (m : ℤ) - dVal = iVal := by
                        simp only [Fin.ext_iff, j, i]; omega
                      by_cases hjlt : j < i
                      · exact ⟨.wireV,
                          by dsimp only [j] at hjlt
                             simp only [hdne', hxye, lt_irrefl, hjlt, ↓reduceDIte, ↓reduceIte],
                          by simp⟩
                      · have hjeq : j = i := hji_eq.mpr (by omega)
                        exact ⟨.turn23,
                          by dsimp only [j] at hjeq
                             simp only [hdne', hxye, hjeq, lt_irrefl, ↓reduceDIte, ↓reduceIte],
                          by simp⟩
              · -- left in lattice
                rw [hcl]; simp only [qapHasEdge, qapHasRight]
                constructor
                · rintro ⟨t, ht, he⟩
                  by_cases hd0 : dVal = 0
                  · simp only [hd0, ↓reduceDIte] at ht
                    split_ifs at ht; cases ht; simp only [tag_wires_iff] at he
                  · simp only [hd0, ↓reduceDIte] at ht
                    split_ifs at ht with hxy hij hxye hjlt hjeq <;>
                      cases ht <;> simp only [tag_wires_iff] at he
                    · right; right
                      have hcle := (lattice_col_cmp hm hcLat hrMid hd0).2.mpr
                        (Or.inl (hxy_lt_iff.mp hxy))
                      exact ⟨hrMid.1, hrMid.2, hd0, by omega, by omega⟩
                    · right; right
                      have hcle := (lattice_col_cmp hm hcLat hrMid hd0).2.mpr
                        (Or.inl (hxy_lt_iff.mp hxy))
                      exact ⟨hrMid.1, hrMid.2, hd0, by omega, by omega⟩
                    · right; right
                      have hjeq' : (m : ℤ) - dVal = iVal := by
                        have := congrArg Fin.val hjeq; dsimp only [i] at this; omega
                      have hcle := (lattice_col_cmp hm hcLat hrMid hd0).2.mpr
                        (Or.inr ⟨hxy_eq_iff.mp hxye, by omega⟩)
                      exact ⟨hrMid.1, hrMid.2, hd0, by omega, by omega⟩
                    · right; right
                      have hjlt' : ¬ ((m : ℤ) - dVal < iVal) := by
                        intro h; exact hjlt (by simp only [Fin.lt_def, i]; omega)
                      have hcle := (lattice_col_cmp hm hcLat hrMid hd0).2.mpr
                        (Or.inr ⟨hxy_eq_iff.mp hxye, by omega⟩)
                      exact ⟨hrMid.1, hrMid.2, hd0, by omega, by omega⟩
                · rintro (⟨h, _⟩ | ⟨_, _, _, _, hlt⟩ | ⟨_, _, hdne, _, hclt⟩)
                  · omega
                  · omega
                  · have hcol := (lattice_col_cmp hm hcLat hrMid hdne).2.mp (by omega)
                    have hdne' : dVal ≠ 0 := hdne
                    let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
                    have hji_lt : j < i ↔ (m : ℤ) - dVal < iVal := by
                      simp only [Fin.lt_def, j, i]; omega
                    have hji_eq : j = i ↔ (m : ℤ) - dVal = iVal := by
                      simp only [Fin.ext_iff, j, i]; omega
                    rcases hcol with hlt | ⟨heq, hile⟩
                    · have hxy : x < y := hxy_lt_iff.mpr hlt
                      by_cases hij : i = j
                      · exact ⟨.xing11Restr x y hxy i,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte],
                          by simp⟩
                      · exact ⟨.xingBias x i y j hxy hij,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte]; rfl,
                          by simp⟩
                    · have hxye : x = y := hxy_eq_iff.mpr heq
                      have hnotjlt : ¬ j < i := by omega
                      by_cases hjeq : j = i
                      · exact ⟨.turn23,
                          by dsimp only [j] at hjeq
                             simp only [hdne', hxye, hjeq, lt_irrefl, ↓reduceDIte, ↓reduceIte],
                          by simp⟩
                      · exact ⟨.wireH,
                          by dsimp only [j] at hnotjlt hjeq
                             simp only [hdne', hxye, lt_irrefl, hnotjlt, hjeq, ↓reduceDIte,
                               ↓reduceIte],
                          by simp⟩
              · -- bottom in lattice
                rw [hcl]; simp only [qapHasEdge, qapHasTop]
                constructor
                · rintro ⟨t, ht, he⟩
                  right; right
                  refine ⟨hcLat.1, hcLat.2, ?_, by dsimp [qapTopRow]; omega⟩
                  have hlt : 1 + xVal * ((m : ℤ) + 1) + ((m : ℤ) - iVal) < r := by
                    refine hrow.2.mpr ?_
                    by_cases hd0 : dVal = 0
                    · simp only [hd0, ↓reduceDIte] at ht
                      split_ifs at ht with hxy; cases ht
                      exact Or.inl ⟨hd0, hxy_lt_iff.mp hxy⟩
                    · simp only [hd0, ↓reduceDIte] at ht
                      split_ifs at ht with hxy hij hxye hjlt hjeq <;>
                        cases ht <;> simp only [tag_wires_iff] at he
                      · exact Or.inr ⟨hd0, Or.inl (hxy_lt_iff.mp hxy)⟩
                      · exact Or.inr ⟨hd0, Or.inl (hxy_lt_iff.mp hxy)⟩
                      · have : (m : ℤ) - dVal < iVal := by simp only [Fin.lt_def, i] at hjlt; omega
                        exact Or.inr ⟨hd0, Or.inr ⟨hxy_eq_iff.mp hxye, this⟩⟩
                  dsimp only [xVal, iVal] at hlt
                  omega
                · rintro (⟨_, hlt, _⟩ | ⟨hc, _⟩ | ⟨_, _, hrle, _⟩)
                  · omega
                  · omega
                  · have hcond := hrow.2.mp (by dsimp only [xVal, iVal]; omega)
                    rcases hcond with ⟨hd0, hlt⟩ | ⟨hdne, hlt | ⟨heq, hlt⟩⟩
                    · have hd0' : dVal = 0 := hd0
                      have hxy : x < y := hxy_lt_iff.mpr hlt
                      exact ⟨.wireV, by simp only [hd0', hxy, ↓reduceDIte, ↓reduceIte],
                        by simp⟩
                    · have hdne' : dVal ≠ 0 := hdne
                      have hxy : x < y := hxy_lt_iff.mpr hlt
                      let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
                      by_cases hij : i = j
                      · exact ⟨.xing11Restr x y hxy i,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte],
                          by simp⟩
                      · exact ⟨.xingBias x i y j hxy hij,
                          by dsimp only [j] at hij; simp only [hdne', hxy, hij, ↓reduceDIte]; rfl,
                          by simp⟩
                    · have hdne' : dVal ≠ 0 := hdne
                      have hxye : x = y := hxy_eq_iff.mpr heq
                      let j : Fin m := ⟨((m : ℤ) - dVal).toNat, by omega⟩
                      have hjlt : j < i := by simp only [Fin.lt_def, j, i]; omega
                      exact ⟨.wireV,
                        by dsimp only [j] at hjlt
                           simp only [hdne', hxye, lt_irrefl, hjlt, ↓reduceDIte, ↓reduceIte],
                        by simp⟩
            · -- Outside horizontal bounds in middle rows (`c < 0` or `c > m + m²`)
              have hnotBus : ¬ (0 ≤ c ∧ c < (m : ℤ)) := by omega
              have hc_out : c < 0 ∨ (m : ℤ) + (m : ℤ) * (m : ℤ) < c := by omega
              have hcl : qapClassify hm (c, r) = none := by
                unfold qapClassify
                simp only [hr0, hrTop, hrMid, hnotBus, hcOR, hcLat, and_self, ↓reduceDIte]
              cases e <;> simp only [hcl, qapHasEdge, qapHasTop, qapHasRight, reduceCtorEq,
                false_and, exists_false, false_iff]
              · rintro (⟨h, _⟩ | ⟨_, _, _, hle, hlt⟩ | ⟨_, _, _, hle, hlt⟩)
                · omega
                · omega
                · have hylt' : (r - 1) / ((m : ℤ) + 1) ≤ (m : ℤ) - 1 := by omega
                  rcases hc_out with hlt0 | hgtM <;> nlinarith [hrm.2.1, hrm.2.2]
              · rintro (⟨hc0, hcm, _⟩ | ⟨hc, _⟩ | ⟨hc1, hc2, _⟩) <;> omega
              · rintro (⟨h, _⟩ | ⟨_, _, _, hle, hlt⟩ | ⟨_, _, _, hle, hlt⟩)
                · omega
                · have : (m : ℤ) - 1 - (r - 1) / ((m : ℤ) + 1) ≥ 0 := by omega
                  omega
                · have hylt' : (r - 1) / ((m : ℤ) + 1) ≤ (m : ℤ) - 1 := by omega
                  have hd1 : 1 ≤ (r - 1) % ((m : ℤ) + 1) := by omega
                  rcases hc_out with hlt0 | hgtM <;> nlinarith [hrm.2.2]
              · rintro (⟨hc0, hcm, _⟩ | ⟨hc, _⟩ | ⟨hc1, hc2, _⟩) <;> omega
      · -- Outside vertical bounds (`r < 0` or `r > qapTopRow m`)
        have hout : r < 0 ∨ qapTopRow m < r := by dsimp [qapTopRow] at hrTop ⊢; omega
        have hcl : qapClassify hm (c, r) = none := by
          unfold qapClassify; simp only [hr0, hrTop, hrMid, ↓reduceDIte]
        have hnot_top : ∀ r', (r' = r ∨ r' = r - 1) → ¬ qapHasTop m c r' := by
          intro r' hr'
          rintro (⟨hc0, _, h0, hlt⟩ | ⟨_, h1, h2, _⟩ | ⟨hc1, _, hle, hlt⟩)
          · rcases hout with hlt0 | hgtT <;> rcases hr' with rfl | rfl <;>
              dsimp [qapTopRow] at * <;> nlinarith
          · rcases hout with hlt0 | hgtT <;> rcases hr' with rfl | rfl <;>
              dsimp [qapTopRow] at * <;> nlinarith
          · have hcm := int_div_mod_rel (a := c - ((m : ℤ) + 1)) hmpos
            have hx0 : 0 ≤ (c - ((m : ℤ) + 1)) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
            rcases hout with hlt0 | hgtT <;> rcases hr' with rfl | rfl <;>
              dsimp [qapTopRow] at * <;> nlinarith [hcm.2.1, hcm.2.2]
        cases e <;> simp only [hcl, qapHasEdge, reduceCtorEq, false_and, exists_false, false_iff]
        · rintro (⟨h, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> dsimp [qapTopRow] at * <;> omega
        · exact hnot_top r (Or.inl rfl)
        · rintro (⟨h, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> dsimp [qapTopRow] at * <;> omega
        · exact hnot_top (r - 1) (Or.inr rfl)

/-! ### Construction of `qapCircuit`, `qapCompiled`, Closedness, and UDG Proof -/

/-- The finite set of grid cells occupied by `qapCircuit hm I`. -/
def qapCells {m : ℕ} (hm : 1 ≤ m) : Finset (ℤ × ℤ) :=
  (Finset.Icc 0 ((m : ℤ) + (m : ℤ) * (m : ℤ)) ×ˢ Finset.Icc 0 (qapTopRow m)).filter fun p ↦
    (qapClassify hm p).isSome

theorem mem_qapCells_iff {m : ℕ} (hm : 1 ≤ m) {p : ℤ × ℤ} :
    p ∈ qapCells hm ↔ (qapClassify hm p).isSome := by
  unfold qapCells
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsome; rcases p with ⟨c, r⟩
  have hmpos : (0 : ℤ) < (m : ℤ) := by omega
  have hTop_ge : (m : ℤ) * ((m : ℤ) + 1) + 1 = qapTopRow m := by dsimp [qapTopRow]; ring
  by_cases hr0 : r = 0
  · subst hr0; simp only [qapClassify, ↓reduceDIte] at hsome
    refine ⟨?_, ⟨le_refl 0, by dsimp [qapTopRow]; nlinarith⟩⟩
    split_ifs at hsome <;> simp at hsome <;> exact ⟨by omega, by nlinarith⟩
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop; simp only [qapClassify, hr0, ↓reduceDIte] at hsome
      split_ifs at hsome with hc
      · exact ⟨⟨by omega, hc.2⟩, ⟨by dsimp [qapTopRow]; nlinarith, le_refl _⟩⟩
      · simp at hsome
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · simp only [qapClassify, hr0, hrTop, hrMid, and_self, ↓reduceDIte] at hsome
        refine ⟨?_, ⟨by omega, by omega⟩⟩
        by_cases h1 : 0 ≤ c ∧ c < (m : ℤ); · exact ⟨h1.1, by nlinarith⟩
        by_cases h2 : c = (m : ℤ); · exact ⟨by omega, by nlinarith⟩
        by_cases h3 : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ); · exact ⟨by omega, h3.2⟩
        simp only [h1, h2, h3, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at hsome
      · simp [qapClassify, hr0, hrTop, hrMid] at hsome

/-- The tile placed at cell `p` in `qapCircuit hm I` (dummy `varCap3Tile` off `qapCells hm`). -/
@[expose]
def qapTile {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (p : ℤ × ℤ) : CircuitTile :=
  match qapClassify hm p with
  | some t => qapTileOfTag I t
  | none => varCap3Tile

/-- The closed 2D Carcassonne weighted circuit for an `(m + 1) × (m + 1)` QAP instance `I`
(`m ≥ 1`; Section 4.3, `main.tex:727-750`). -/
def qapCircuit {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) : WeightedCircuit where
  cells := qapCells hm
  tile := qapTile hm I
  wire_match p hp e hq := by
    rw [mem_qapCells_iff] at hp hq
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hq
    have h1 : e ∈ (qapTile hm I p).wires ↔ qapHasEdge m p e := by
      rw [← qapClassify_hasEdge_iff hm I p e]
      simp [qapTile, ht]
    have h2 : e.opp ∈ (qapTile hm I (Edge.neighbor p e)).wires ↔
        qapHasEdge m (Edge.neighbor p e) e.opp := by
      rw [← qapClassify_hasEdge_iff hm I (Edge.neighbor p e) e.opp]
      simp [qapTile, ht']
    rw [h1, h2, qapHasEdge_neighbor_opp]

theorem qapCircuit_cells_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    (qapCircuit hm I).cells = qapCells hm := by rfl

theorem qapCircuit_tile_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (p : ℤ × ℤ) :
    (qapCircuit hm I).tile p = qapTile hm I p := by rfl

theorem qapCircuit_tile_of_some {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) {p : ℤ × ℤ}
    {t : QAPTileTag m} (ht : qapClassify hm p = some t) :
    (qapCircuit hm I).tile p = qapTileOfTag I t := by
  rw [qapCircuit_tile_eq, qapTile, ht]

theorem qapCells_bounds {m : ℕ} (hm : 1 ≤ m) {p : ℤ × ℤ} (hp : p ∈ qapCells hm) :
    0 ≤ p.1 ∧ p.1 ≤ (m : ℤ) + (m : ℤ) * (m : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ qapTopRow m := by
  unfold qapCells at hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2⟩

/-- `qapCircuit hm I` is closed (`V_con = ∅`) for every `m ≥ 1` and every `QAPInstance (m + 1)`. -/
theorem qapCircuit_isClosed {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    (qapCircuit hm I).IsClosed := by
  rw [WeightedCircuit.isClosed_iff]
  intro p hp e he
  rw [qapCircuit_cells_eq, mem_qapCells_iff] at hp ⊢
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hp
  have hedge : qapHasEdge m p e :=
    (qapClassify_hasEdge_iff hm I p e).mp ⟨t, ht, by simpa [qapCircuit_tile_eq, qapTile,
      ht] using he⟩
  have hnb := (qapClassify_hasEdge_iff hm I (Edge.neighbor p e) e.opp).mpr
    ((qapHasEdge_neighbor_opp m p e).mpr hedge)
  obtain ⟨t', ht', _⟩ := hnb
  simp [ht']

/-- The compiled `4 × 4` king's graph UDG `G_C` for `qapCircuit hm I`
(Section 4.3, `main.tex:727-750`). -/
noncomputable def qapCompiled {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    CompiledCircuit (qapCircuit hm I) where
  compile p :=
    match h : qapClassify hm p with
    | some t =>
      cast (by rw [qapCircuit_tile_eq, qapTile, h]) (qapCompiledOfTag I t)
    | none =>
      cast (by rw [qapCircuit_tile_eq, qapTile, h]) varCap3Compiled

/-- The compiled QAP graph `(qapCompiled hm I).graph` is a genuine Euclidean unit disk graph. -/
theorem isUnitDiskGraph_qapGraph {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    IsUnitDiskGraph (qapCompiled hm I).graph :=
  (qapCompiled hm I).isUnitDiskGraph

/-! ### Explicit Classification Evaluations at Key Grid Cells -/

theorem qapClassify_varBias {m : ℕ} (hm : 1 ≤ m) (x i : Fin m) :
    qapClassify hm (qapCol m x i, qapTopRow m) = some (.varBias x i) := by
  have hTop_ne0 : qapTopRow m ≠ 0 := by dsimp [qapTopRow]; nlinarith
  have hcb := qapCol_bounds x i
  simp only [qapClassify, hTop_ne0, ↓reduceDIte, hcb.1, hcb.2, and_self, Option.some.injEq]
  congr 1 <;> ext <;> simp [qapCol_div, qapCol_mod]

theorem qapClassify_lat_row {m : ℕ} (hm : 1 ≤ m) (x i y j : Fin m) :
    qapClassify hm (qapCol m x i, qapRow m y j) =
      if hxy : x < y then if hij : i = j then some (.xing11Restr x y hxy i)
        else some (.xingBias x i y j hxy hij)
      else if x = y then if j < i then some .wireV else if j = i then some .turn23 else some .wireH
      else none := by
  have hcb := qapCol_bounds x i; have hrb := qapRow_bounds y j
  have h0 : qapRow m y j ≠ 0 := by omega
  have hT : qapRow m y j ≠ qapTopRow m := by dsimp [qapTopRow]; omega
  have hnb : ¬ (0 ≤ qapCol m x i ∧ qapCol m x i < (m : ℤ)) := by omega
  have hno : qapCol m x i ≠ (m : ℤ) := by omega
  have hmj : (m : ℤ) - (j : ℤ) ≠ 0 := by omega
  simp only [qapClassify, h0, hT, hrb.1, hrb.2, hnb, hno, hcb.1, hcb.2, and_self, ↓reduceDIte,
    qapCol_div, qapCol_mod, qapRow_div, qapRow_mod, hmj, sub_sub_cancel, Int.toNat_natCast, Fin.eta]

theorem qapClassify_turnCorner {m : ℕ} (hm : 1 ≤ m) (x i : Fin m) :
    qapClassify hm (qapCol m x i, qapRow m x i) = some .turn23 := by
  rw [qapClassify_lat_row]; simp

theorem qapClassify_xing11Restr {m : ℕ} (hm : 1 ≤ m) {x y : Fin m} (hxy : x < y) (i : Fin m) :
    qapClassify hm (qapCol m x i, qapRow m y i) = some (.xing11Restr x y hxy i) := by
  rw [qapClassify_lat_row]; simp [hxy]

theorem qapClassify_xingBias {m : ℕ} (hm : 1 ≤ m) {x y : Fin m} (hxy : x < y)
    {i j : Fin m} (hij : i ≠ j) :
    qapClassify hm (qapCol m x i, qapRow m y j) = some (.xingBias x i y j hxy hij) := by
  rw [qapClassify_lat_row]; simp [hxy, hij]

/-! ### Exact Integer Compilation Parameter `k` and Theorem 3.5 Correctness -/

/-- Explicit integer parameter `k` of `qapCompiled hm I`:
`k = ∑_{p ∈ C.cells} k_p - |E_shared(C)|`. -/
@[expose]
def qapCompiledK {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) : ℤ :=
  (∑ p ∈ (qapCells hm).attach,
      match qapClassify hm p.1 with | some t => qapTagK t | none => 2) -
    ((qapCircuit hm I).sharedWireEdges.card : ℤ)

theorem qapCompiledK_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    qapCompiledK hm I =
      (∑ p ∈ (qapCells hm).attach,
        match qapClassify hm p.1 with | some t => qapTagK t | none => 2) -
      ((qapCircuit hm I).sharedWireEdges.card : ℤ) := rfl

theorem qapClassify_row0_eq {m : ℕ} (hm : 1 ≤ m) (c : ℤ) :
    qapClassify hm (c, 0) = if c = 0 then some .turn12
      else if 1 ≤ c ∧ c < (m : ℤ) then some .and00
      else if c = (m : ℤ) then some .varCap3 else none := by simp [qapClassify]

theorem qapClassify_topRow_of_not_lat {m : ℕ} (hm : 1 ≤ m) {c : ℤ}
    (hc : ¬ ((m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ))) :
    qapClassify hm (c, qapTopRow m) = none := by
  have h0 : qapTopRow m ≠ 0 := by dsimp [qapTopRow]; nlinarith
  simp only [qapClassify, h0, hc, ↓reduceDIte]

theorem qapClassify_bus_eq {m : ℕ} (hm : 1 ≤ m) {c r : ℤ}
    (hr : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)) (hc : 0 ≤ c ∧ c < (m : ℤ)) :
    qapClassify hm (c, r) = if r < 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) then some .wireV
      else if r = 1 + ((m : ℤ) - 1 - c) * ((m : ℤ) + 1) then some .turn14
      else if (r - 1) % ((m : ℤ) + 1) = 0 then some .wireH else none := by
  have h0 : r ≠ 0 := by omega
  have hT : r ≠ qapTopRow m := by dsimp [qapTopRow]; omega
  simp only [qapClassify, h0, hT, hr, hc, and_self, ↓reduceDIte]

theorem qapClassify_colM_eq {m : ℕ} (hm : 1 ≤ m) {r : ℤ}
    (hr : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)) :
    qapClassify hm ((m : ℤ), r) = if (r - 1) % ((m : ℤ) + 1) = 0 then some .turn23
      else if (r - 1) % ((m : ℤ) + 1) = (m : ℤ) then some .turn14 else some .or11 := by
  have h0 : r ≠ 0 := by omega
  have hT : r ≠ qapTopRow m := by dsimp [qapTopRow]; omega
  have hnb : ¬ (0 ≤ (m : ℤ) ∧ (m : ℤ) < (m : ℤ)) := by omega
  simp only [qapClassify, h0, hT, hr, hnb, and_self, ↓reduceDIte]

theorem qapClassify_lat_spRow {m : ℕ} (hm : 1 ≤ m) (x i y : Fin m) :
    qapClassify hm (qapCol m x i, qapSpRow m y) = if x < y then some .wireV else none := by
  have hcb := qapCol_bounds x i; have hrb := qapSpRow_bounds y
  have h0 : qapSpRow m y ≠ 0 := by omega
  have hT : qapSpRow m y ≠ qapTopRow m := by dsimp [qapTopRow]; omega
  have hnb : ¬ (0 ≤ qapCol m x i ∧ qapCol m x i < (m : ℤ)) := by omega
  have hno : qapCol m x i ≠ (m : ℤ) := by omega
  simp only [qapClassify, h0, hT, hrb.1, hrb.2, hnb, hno, hcb.1, hcb.2, and_self, ↓reduceDIte,
    qapCol_div, qapSpRow_div, qapSpRow_mod, Int.toNat_natCast, Fin.eta]

theorem qapClassify_none_of_row_out {m : ℕ} (hm : 1 ≤ m) {c r : ℤ} (hr0 : r ≠ 0)
    (hrT : r ≠ qapTopRow m) (hrM : ¬ (1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1))) :
    qapClassify hm (c, r) = none := by simp [qapClassify, hr0, hrT, hrM]

theorem qapClassify_none_of_col_out {m : ℕ} (hm : 1 ≤ m) {c r : ℤ}
    (hr : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)) (h1 : ¬ (0 ≤ c ∧ c < (m : ℤ))) (h2 : c ≠ (m : ℤ))
    (h3 : ¬ ((m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ))) :
    qapClassify hm (c, r) = none := by
  have h0 : r ≠ 0 := by omega
  have hT : r ≠ qapTopRow m := by dsimp [qapTopRow]; omega
  simp only [qapClassify, h0, hT, hr, h1, h2, h3, and_self, ↓reduceDIte]

theorem qapCompiled_compile_of_some {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {p : ℤ × ℤ} {t : QAPTileTag m} (ht : qapClassify hm p = some t) :
    (qapCompiled hm I).compile p =
      cast (by rw [qapCircuit_tile_eq, qapTile, ht]) (qapCompiledOfTag I t) := by
  dsimp only [qapCompiled]
  split
  · rename_i t' ht'
    cases ht.symm.trans ht'
    rfl
  · rename_i hnone
    exact absurd (ht.symm.trans hnone) (by simp)

/-- Every tile subcircuit of `qapCompiled hm I` is a correct compilation with parameters
`(qapTagK t, qapTagWTilde I t)`. -/
theorem qapCompiled_tile_correct {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (p : ℤ × ℤ) (hp : p ∈ (qapCircuit hm I).cells) :
    IsCorrectCompilationWith ((qapCompiled hm I).tileSubcircuit p hp)
      (match qapClassify hm p with | some t => qapTagK t | none => 2)
      (match qapClassify hm p with | some t => qapTagWTilde I t | none => 0) := by
  refine isCorrectCompilationWith_tileSubcircuit_of_local (qapCompiled hm I) hp ?_
  have hsome : (qapClassify hm p).isSome := by rwa [qapCircuit_cells_eq, mem_qapCells_iff] at hp
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  rw [ht, qapCompiled_compile_of_some hm I ht]
  have hloc := qapTag_localCorrect I t
  generalize_proofs pf
  revert pf
  rw [qapCircuit_tile_eq, qapTile, ht]
  intro pf
  simpa using hloc

/-- Double-counting connecting vertices across all tiles of a closed circuit:
`∑_{p ∈ C.cells} |V_con(G_p)| = 2 * |E_shared(C)|`. -/
theorem sum_tile_connectingVertices_eq_two_mul_shared {C : WeightedCircuit} (G : CompiledCircuit C)
    (hclosed : C.IsClosed) :
    ∑ p ∈ C.cells.attach, (G.tileSubcircuit p.1 p.2).connectingVertices.card =
      2 * C.sharedWireEdges.card := by
  classical
  have htile_card : ∀ (p : ℤ × ℤ) (hp : p ∈ C.cells),
      (G.tileSubcircuit p hp).connectingVertices.card = (C.tile p).wires.card := by
    intro p hp
    have hcc : ∀ (e : Edge) (he : e ∈ ((C.tileSubcircuit p hp).tile p).wires),
        (G.tileSubcircuit p hp).conCoord p e he = G.conCoord p e he := fun e he ↦
      (CompiledCircuit.conCoord_eq (G.tileSubcircuit p hp) p e he).trans
        (CompiledCircuit.conCoord_eq G p e he).symm
    have hcon : (G.tileSubcircuit p hp).connectingVertices =
        ((C.tile p).wires.attach).image (fun e ↦ G.conCoord p e.1 e.2) := by
      ext v
      rw [CompiledCircuit.mem_connectingVertices_iff]
      constructor
      · rintro ⟨q, hq, e, he, _, rfl⟩
        have hqp : q = p := by simpa using hq
        subst hqp
        exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, (hcc e he).symm⟩
      · intro hv
        obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hv
        refine ⟨p, by simp, e, he, by simp [Edge.neighbor_ne], hcc e he⟩
    rw [hcon, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (G.conCoord_eq_iff.mp hab).2
  have hLHS : ∑ p ∈ C.cells.attach, (G.tileSubcircuit p.1 p.2).connectingVertices.card =
      ((C.cells ×ˢ (Finset.univ : Finset Edge)).filter
        fun pe ↦ pe.2 ∈ (C.tile pe.1).wires).card := by
    rw [Finset.sum_congr rfl fun p _ ↦ htile_card p.1 p.2,
      Finset.sum_attach C.cells (fun p ↦ (C.tile p).wires.card),
      Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]; congr 1; ext e; simp
  rw [hLHS]
  let allWires :=
    (C.cells ×ˢ (Finset.univ : Finset Edge)).filter fun pe ↦ pe.2 ∈ (C.tile pe.1).wires
  let rtWires := allWires.filter fun pe ↦ pe.2 = .right ∨ pe.2 = .top
  let lbWires := allWires.filter fun pe ↦ pe.2 = .left ∨ pe.2 = .bottom
  have hpart : allWires = rtWires ∪ lbWires := by
    ext ⟨p, e⟩; simp only [rtWires, lbWires, Finset.mem_union, Finset.mem_filter]; cases e <;> simp
  have hdisj : Disjoint rtWires lbWires := by
    rw [Finset.disjoint_left]; intro ⟨p, e⟩ h1 h2
    simp only [rtWires, lbWires, Finset.mem_filter] at h1 h2; cases e <;> simp at h1 h2
  have hrt_eq : rtWires = C.sharedWireEdges := by
    ext ⟨p, e⟩; rw [WeightedCircuit.mem_sharedWireEdges_iff]
    simp only [rtWires, allWires, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun ⟨⟨hp, he⟩, hrt⟩ ↦ ⟨hp, hrt, he,
      (WeightedCircuit.isClosed_iff C).mp hclosed p hp e he⟩,
      fun ⟨hp, hrt, he, _⟩ ↦ ⟨⟨hp, he⟩, hrt⟩⟩
  have hbij : lbWires.card = rtWires.card := by
    refine Finset.card_bij (fun pe _ ↦ (Edge.neighbor pe.1 pe.2, pe.2.opp)) ?_ ?_ ?_
    · rintro ⟨p, e⟩ hpe
      simp only [lbWires, rtWires, allWires, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] at hpe ⊢
      obtain ⟨⟨hp, he⟩, hlb⟩ := hpe
      have hnb := (WeightedCircuit.isClosed_iff C).mp hclosed p hp e he
      exact ⟨⟨hnb, (C.wire_match p hp e hnb).mp he⟩, by rcases hlb with rfl | rfl <;> simp⟩
    · rintro ⟨p₁, e₁⟩ _ ⟨p₂, e₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have he : e₁ = e₂ := Edge.opp_injective heq.2; subst he
      have hp : p₁ = p₂ := by simpa using congrArg (fun q ↦ Edge.neighbor q e₁.opp) heq.1
      subst hp; rfl
    · rintro ⟨q, e⟩ hqe
      simp only [rtWires, lbWires, allWires, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] at hqe ⊢
      obtain ⟨⟨hq, he⟩, hrt⟩ := hqe
      have hnb := (WeightedCircuit.isClosed_iff C).mp hclosed q hq e he
      refine ⟨(Edge.neighbor q e, e.opp), ⟨⟨hnb, (C.wire_match q hq e hnb).mp he⟩, ?_⟩, ?_⟩
      · rcases hrt with rfl | rfl <;> simp
      · simp
  change allWires.card = 2 * C.sharedWireEdges.card
  rw [hpart, Finset.card_union_of_disjoint hdisj, hbij, hrt_eq]
  omega

/-- **Theorem 3.5 applied to `qapCompiled hm I`**: `qapCompiled hm I` is a correct compilation of
`qapCircuit hm I` with explicit integer parameter `qapCompiledK hm I`. -/
theorem qapCompiled_isCorrect {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    IsCorrectCompilationWith (qapCompiled hm I) (qapCompiledK hm I)
      (∑ p ∈ qapCells hm,
        match qapClassify hm p with | some t => qapTagWTilde I t | none => 0) := by
  let kTile : ℤ × ℤ → ℤ := fun p ↦ match qapClassify hm p with | some t => qapTagK t | none => 2
  let wTile : ℤ × ℤ → ℝ :=
    fun p ↦ match qapClassify hm p with | some t => qapTagWTilde I t | none => 0
  obtain ⟨k, hk_eq, hcorr⟩ := isCorrectCompilationWith_closed (qapCompiled hm I)
    (qapCircuit_isClosed hm I) kTile wTile (qapCompiled_tile_correct hm I)
  have hsum_con := sum_tile_connectingVertices_eq_two_mul_shared (qapCompiled hm I)
    (qapCircuit_isClosed hm I)
  have hk_val : k = qapCompiledK hm I := by
    have hR : (k : ℝ) = (qapCompiledK hm I : ℝ) := by
      have hconR : (∑ p ∈ (qapCircuit hm I).cells.attach,
          (((qapCompiled hm I).tileSubcircuit p.1 p.2).connectingVertices.card : ℝ)) =
          2 * ((qapCircuit hm I).sharedWireEdges.card : ℝ) := by exact_mod_cast hsum_con
      rw [hk_eq, Finset.sum_sub_distrib, ← Finset.sum_div, hconR]
      dsimp only [qapCompiledK, kTile]
      rw [qapCircuit_cells_eq]; push_cast; ring
    exact_mod_cast hR
  rwa [← hk_val]

end Papers.arxiv_2505_00182

end
