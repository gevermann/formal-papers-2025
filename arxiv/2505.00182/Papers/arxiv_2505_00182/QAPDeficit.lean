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

public import Papers.arxiv_2505_00182.QAPEncoding

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tilewise Deficit Decomposition and Telescoping Bounds for `qapCompiled`

This module develops the per-tile deficit/bias decomposition and the structural wire-propagation
and telescoping bounds on `(qapCompiled hm I).graph` needed for the sharp repaired Theorem 4.1
(`δ > 2 * qapWireWeightBound hm I`).

## Main definitions

- `qapWireWeightBound`: the maximum wire-flip weight sensitivity
  `M = max_{x, i} (|w_{xi}| + ∑_{y ≠ x, j ≠ i} |w_{xi, yj}|)` (`main.tex:754`).
- `qapTileDeficit`, `qapTileBias`, `qapTotalDeficit`, `qapLocalWVal`: per-tile deficit, per-tile
  bias weight, total deficit, and local wire value of an independent set `S ⊆ V(G_I)`.
- `qapWireDef`, `qapColCollDef`, `qapORDef`, `qapBusDef`, `qapANDDef`: five disjoint deficit
  buckets.

## Main results

- `qapCompiled_circuitWeight_eq_deficit_add_bias`: exact identity
  `w_circ(S) = (qapCompiledK - qapTotalDeficit S) * δ + ∑_p qapTileBias S p`.
- `isValidAssignment_of_qapTotalDeficit_eq_zero`: zero total deficit implies a valid circuit
  assignment.
- `qapLocalWVal_eq_colM_of_wireDef_zero`, `qapAND_telescoping`, `qapBus_telescoping`,
  `qapOR_telescoping`, and `qapCol_collision_bound`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Wire-Flip Weight Sensitivity Bound `M` -/

/-- Maximum wire-flip weight sensitivity `M = max_{x, i} (|w_{xi}| + ∑_{y ≠ x, j ≠ i} |w_{xi, yj}|)`
from Theorem 4.1 (`thm:qap-reduction`, `main.tex:754`). -/
@[expose]
noncomputable def qapWireWeightBound {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) : ℝ :=
  (Finset.univ : Finset (Fin m × Fin m)).sup'
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
    fun xi ↦
      |reducedLinearWeight I xi.1 xi.2| +
        ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ xi.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
            |reducedQuadWeight I xi.1 xi.2 y j|

theorem qapWireWeightBound_eq_sup' {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    qapWireWeightBound hm I =
      (Finset.univ : Finset (Fin m × Fin m)).sup'
        ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
        fun xi ↦
          |reducedLinearWeight I xi.1 xi.2| +
            ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ xi.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
                |reducedQuadWeight I xi.1 xi.2 y j| := rfl

theorem le_qapWireWeightBound {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (x i : Fin m) :
    |reducedLinearWeight I x i| +
      (∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ x),
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ i),
          |reducedQuadWeight I x i y j|) ≤
      qapWireWeightBound hm I :=
  Finset.le_sup' (f := fun xi : Fin m × Fin m ↦
    |reducedLinearWeight I xi.1 xi.2| +
      ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ xi.1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
          |reducedQuadWeight I xi.1 xi.2 y j|) (Finset.mem_univ (x, i))

theorem qapWireWeightBound_nonneg {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) :
    0 ≤ qapWireWeightBound hm I := by
  have h1 : 0 ≤ |reducedLinearWeight I ⟨0, hm⟩ ⟨0, hm⟩| +
      ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ ⟨0, hm⟩),
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ ⟨0, hm⟩),
          |reducedQuadWeight I ⟨0, hm⟩ ⟨0, hm⟩ y j| :=
    add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact le_trans h1 (le_qapWireWeightBound hm I ⟨0, hm⟩ ⟨0, hm⟩)

/-! ### Tilewise Deficit, Bias, and Local Wire Assignment -/

/-- Natural-number target delta-weight `k_T` of each tile tag. -/
@[expose]
def qapTagKNat {m : ℕ} : QAPTileTag m → ℕ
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

theorem qapTagKNat_cast {m : ℕ} (t : QAPTileTag m) : (qapTagKNat t : ℤ) = qapTagK t := by
  cases t <;> rfl

@[simp] theorem qapTagKNat_varBias {m : ℕ} (x i : Fin m) : qapTagKNat (.varBias x i) = 2 := rfl
@[simp] theorem qapTagKNat_varCap3 {m : ℕ} : qapTagKNat (m := m) .varCap3 = 2 := rfl
@[simp] theorem qapTagKNat_wireH {m : ℕ} : qapTagKNat (m := m) .wireH = 5 := rfl
@[simp] theorem qapTagKNat_wireV {m : ℕ} : qapTagKNat (m := m) .wireV = 5 := rfl
@[simp] theorem qapTagKNat_turn12 {m : ℕ} : qapTagKNat (m := m) .turn12 = 3 := rfl
@[simp] theorem qapTagKNat_turn14 {m : ℕ} : qapTagKNat (m := m) .turn14 = 4 := rfl
@[simp] theorem qapTagKNat_turn23 {m : ℕ} : qapTagKNat (m := m) .turn23 = 4 := rfl
@[simp] theorem qapTagKNat_xingBias {m : ℕ} {x i y j : Fin m} (hxy : x < y) (hij : i ≠ j) :
    qapTagKNat (.xingBias x i y j hxy hij) = 10 := rfl
@[simp] theorem qapTagKNat_xing11Restr {m : ℕ} {x y : Fin m} (hxy : x < y) (i : Fin m) :
    qapTagKNat (.xing11Restr x y hxy i) = 10 := rfl
@[simp] theorem qapTagKNat_or11 {m : ℕ} : qapTagKNat (m := m) .or11 = 6 := rfl
@[simp] theorem qapTagKNat_and00 {m : ℕ} : qapTagKNat (m := m) .and00 = 6 := rfl

/-- Local delta-weight `d_T(S_loc) ∈ ℕ` of a local vertex subset on a `QAPTileTag`. -/
@[expose]
noncomputable def qapTagDeltaWeight {m : ℕ} (I : QAPInstance (m + 1)) (t : QAPTileTag m)
    (S_loc : Finset (Fin 4 × Fin 4)) : ℕ :=
  match t with
  | .varBias x i => localDeltaWeight varBiasDwt (varBiasCompiled (reducedLinearWeight I x i)) S_loc
  | .varCap3 => localDeltaWeight varCap3Dwt varCap3Compiled S_loc
  | .wireH => localDeltaWeight uniformTwoDwt wireHCompiled S_loc
  | .wireV => localDeltaWeight uniformTwoDwt wireVCompiled S_loc
  | .turn12 => localDeltaWeight uniformTwoDwt turn12Compiled S_loc
  | .turn14 => localDeltaWeight uniformTwoDwt turn14Compiled S_loc
  | .turn23 => localDeltaWeight uniformTwoDwt turn23Compiled S_loc
  | .xingBias x i y j _ _ =>
      localDeltaWeight xingDwt (xingBiasCompiled (reducedQuadWeight I x i y j)) S_loc
  | .xing11Restr _ _ _ _ => localDeltaWeight xingDwt xing11RestrCompiled S_loc
  | .or11 => localDeltaWeight uniformTwoDwt or11Compiled S_loc
  | .and00 => localDeltaWeight uniformTwoDwt and00Compiled S_loc

@[simp] theorem qapTagDeltaWeight_varBias {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m)
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagDeltaWeight I (.varBias x i) S_loc =
      localDeltaWeight varBiasDwt (varBiasCompiled (reducedLinearWeight I x i)) S_loc := rfl
@[simp] theorem qapTagDeltaWeight_varCap3 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .varCap3 S_loc = localDeltaWeight varCap3Dwt varCap3Compiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_wireH {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .wireH S_loc = localDeltaWeight uniformTwoDwt wireHCompiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_wireV {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .wireV S_loc = localDeltaWeight uniformTwoDwt wireVCompiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_turn12 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .turn12 S_loc = localDeltaWeight uniformTwoDwt turn12Compiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_turn14 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .turn14 S_loc = localDeltaWeight uniformTwoDwt turn14Compiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_turn23 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .turn23 S_loc = localDeltaWeight uniformTwoDwt turn23Compiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_xingBias {m : ℕ} (I : QAPInstance (m + 1)) {x i y j : Fin m}
    (hxy : x < y) (hij : i ≠ j) (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I (.xingBias x i y j hxy hij) S_loc =
      localDeltaWeight xingDwt (xingBiasCompiled (reducedQuadWeight I x i y j)) S_loc := rfl
@[simp] theorem qapTagDeltaWeight_xing11Restr {m : ℕ} (I : QAPInstance (m + 1)) {x y : Fin m}
    (hxy : x < y) (i : Fin m) (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I (.xing11Restr x y hxy i) S_loc =
      localDeltaWeight xingDwt xing11RestrCompiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_or11 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .or11 S_loc = localDeltaWeight uniformTwoDwt or11Compiled S_loc := rfl
@[simp] theorem qapTagDeltaWeight_and00 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagDeltaWeight I .and00 S_loc = localDeltaWeight uniformTwoDwt and00Compiled S_loc := rfl

/-- Local bias weight of a local vertex subset on a `QAPTileTag`. -/
@[expose]
noncomputable def qapTagBias {m : ℕ} (I : QAPInstance (m + 1)) (t : QAPTileTag m)
    (S_loc : Finset (Fin 4 × Fin 4)) : ℝ :=
  match t with
  | .varBias x i =>
      if localWireAssign (varBiasCompiled (reducedLinearWeight I x i)) S_loc .bottom then
        reducedLinearWeight I x i
      else 0
  | .xingBias x i y j _ _ => ∑ u ∈ S_loc, xingBiasBwt (reducedQuadWeight I x i y j) u
  | _ => 0

@[simp] theorem qapTagBias_varBias {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m)
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I (.varBias x i) S_loc =
      if localWireAssign (varBiasCompiled (reducedLinearWeight I x i)) S_loc .bottom then
        reducedLinearWeight I x i else 0 := rfl
@[simp] theorem qapTagBias_varCap3 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .varCap3 S_loc = 0 := rfl
@[simp] theorem qapTagBias_wireH {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .wireH S_loc = 0 := rfl
@[simp] theorem qapTagBias_wireV {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .wireV S_loc = 0 := rfl
@[simp] theorem qapTagBias_turn12 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .turn12 S_loc = 0 := rfl
@[simp] theorem qapTagBias_turn14 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .turn14 S_loc = 0 := rfl
@[simp] theorem qapTagBias_turn23 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .turn23 S_loc = 0 := rfl
@[simp] theorem qapTagBias_xingBias {m : ℕ} (I : QAPInstance (m + 1)) {x i y j : Fin m}
    (hxy : x < y) (hij : i ≠ j) (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagBias I (.xingBias x i y j hxy hij) S_loc =
      ∑ u ∈ S_loc, xingBiasBwt (reducedQuadWeight I x i y j) u := rfl
@[simp] theorem qapTagBias_xing11Restr {m : ℕ} (I : QAPInstance (m + 1)) {x y : Fin m}
    (hxy : x < y) (i : Fin m) (S_loc : Finset (Fin 4 × Fin 4)) :
    qapTagBias I (.xing11Restr x y hxy i) S_loc = 0 := rfl
@[simp] theorem qapTagBias_or11 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .or11 S_loc = 0 := rfl
@[simp] theorem qapTagBias_and00 {m : ℕ} (I : QAPInstance (m + 1))
    (S_loc : Finset (Fin 4 × Fin 4)) : qapTagBias I .and00 S_loc = 0 := rfl

/-- Per-tile deficit `k_T - d_T(S_loc) ∈ ℕ` at cell `p` of `qapCompiled hm I`. -/
@[expose]
noncomputable def qapTileDeficit {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  match qapClassify hm p with
  | some t => qapTagKNat t - qapTagDeltaWeight I t (localTileSlice (qapCompiled hm I) p S)
  | none => 0

/-- Per-tile bias weight at cell `p` of `qapCompiled hm I`. -/
@[expose]
noncomputable def qapTileBias {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℝ :=
  match qapClassify hm p with
  | some t => qapTagBias I t (localTileSlice (qapCompiled hm I) p S)
  | none => 0

theorem qapTileBias_of_some {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ))
    {p : ℤ × ℤ} {t : QAPTileTag m} (ht : qapClassify hm p = some t) :
    qapTileBias hm I S p = qapTagBias I t (localTileSlice (qapCompiled hm I) p S) := by
  simp [qapTileBias, ht]

theorem qapTileBias_of_none {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ))
    {p : ℤ × ℤ} (ht : qapClassify hm p = none) : qapTileBias hm I S p = 0 := by
  simp [qapTileBias, ht]

/-- Total deficit of `S` on `qapCompiled hm I`: sum of all tile deficits plus all shared-edge
disagreements. -/
@[expose]
noncomputable def qapTotalDeficit {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) : ℕ :=
  (∑ p ∈ qapCells hm, qapTileDeficit hm I S p) +
    ∑ pe ∈ (qapCircuit hm I).sharedWireEdges, edgeDisagreement (qapCompiled hm I) S pe

theorem qapTotalDeficit_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    qapTotalDeficit hm I S = (∑ p ∈ qapCells hm, qapTileDeficit hm I S p) +
      ∑ pe ∈ (qapCircuit hm I).sharedWireEdges, edgeDisagreement (qapCompiled hm I) S pe := rfl

/-- Local wire value induced by `S` at cell `p`, edge `e`. -/
@[expose]
noncomputable def qapLocalWVal {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (e : Edge) : Bool :=
  localWireAssign ((qapCompiled hm I).compile p) (localTileSlice (qapCompiled hm I) p S) e

theorem qapLocalWVal_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ))
    (p : ℤ × ℤ) (e : Edge) :
    qapLocalWVal hm I S p e =
      localWireAssign ((qapCompiled hm I).compile p) (localTileSlice (qapCompiled hm I) p S) e :=
        rfl

/-- Cast-elimination bridge connecting `(qapCompiled hm I).compile p` to `qapCompiledOfTag I t`
whenever `qapClassify hm p = some t`. -/
theorem qapTag_bridge {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) {p : ℤ × ℤ} {t : QAPTileTag m}
    (ht : qapClassify hm p = some t) (δ : ℝ) (S : Finset (ℤ × ℤ)) :
    let S_loc := localTileSlice (qapCompiled hm I) p S
    S_loc ⊆ (qapCompiledOfTag I t).verts ∧
    localCircuitWeight ((qapCompiled hm I).compile p) δ S_loc =
      localCircuitWeight (qapCompiledOfTag I t) δ S_loc ∧
    ∀ e : Edge,
      localWireAssign ((qapCompiled hm I).compile p) S_loc e =
        localWireAssign (qapCompiledOfTag I t) S_loc e := by
  have hsub := localTileSlice_subset (qapCompiled hm I) p S
  dsimp only
  have hcomp := qapCompiled_compile_of_some hm I ht
  rw [hcomp] at hsub ⊢
  generalize_proofs pf at hsub ⊢
  revert pf hsub
  rw [qapCircuit_tile_of_some hm I ht]
  intro pf hsub
  exact ⟨hsub, rfl, fun _ ↦ rfl⟩

theorem edgeDisagreement_eq_localWVal {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) {p : ℤ × ℤ} {e : Edge}
    (hp : p ∈ (qapCircuit hm I).cells) (he : e ∈ ((qapCircuit hm I).tile p).wires)
    (hq : Edge.neighbor p e ∈ (qapCircuit hm I).cells) :
    edgeDisagreement (qapCompiled hm I) S (p, e) =
      if qapLocalWVal hm I S p e = qapLocalWVal hm I S (Edge.neighbor p e) e.opp then 0 else 1 := by
  rw [edgeDisagreement_of_mem (qapCompiled hm I) S hp he hq,
    wireAssignment_eq_localWireAssign (qapCompiled hm I) hp he S,
    wireAssignment_eq_localWireAssign (qapCompiled hm I) hq
      (((qapCircuit hm I).wire_match p hp e hq).mp he) S]
  rfl

theorem qapLocalWVal_of_tag {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) {p : ℤ × ℤ} {t : QAPTileTag m} (ht : qapClassify hm p = some t)
    (e : Edge) :
    qapLocalWVal hm I S p e =
      localWireAssign (qapCompiledOfTag I t) (localTileSlice (qapCompiled hm I) p S) e :=
  (qapTag_bridge hm I ht 1 S).2.2 e

theorem cell_tileDeficit_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) {p : ℤ × ℤ} {t : QAPTileTag m} (ht : qapClassify hm p = some t) :
    qapTileDeficit hm I S p =
      qapTagKNat t - qapTagDeltaWeight I t (localTileSlice (qapCompiled hm I) p S) := by
  simp [qapTileDeficit, ht]

/-- Per-tag delta bound and weight decomposition on any local independent set `S_loc`. -/
theorem qapTag_decomp {m : ℕ} (I : QAPInstance (m + 1)) (t : QAPTileTag m) (δ : ℝ)
    {S_loc : Finset (Fin 4 × Fin 4)} (hS : S_loc ⊆ (qapCompiledOfTag I t).verts)
    (hSind : IsLocalIndep S_loc) :
    qapTagDeltaWeight I t S_loc ≤ qapTagKNat t ∧
    localCircuitWeight (qapCompiledOfTag I t) δ S_loc =
      (qapTagDeltaWeight I t S_loc : ℝ) * δ + qapTagBias I t S_loc := by
  cases t with
  | varBias x i =>
    have h := varBias_localWeight_decomp (reducedLinearWeight I x i) δ hS hSind
    exact ⟨h.1, h.2⟩
  | varCap3 =>
    have h := varCap3_localWeight_decomp δ hS hSind
    exact ⟨h.1, by simpa using h.2⟩
  | wireH =>
    have h := wireH_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2⟩
  | wireV =>
    have h := wireV_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2⟩
  | turn12 =>
    have h := turn12_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2⟩
  | turn14 =>
    have h := turn14_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2⟩
  | turn23 =>
    have h := turn23_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2⟩
  | xingBias x i y j _ _ =>
    have h := xingBias_deficit_and_bias (reducedQuadWeight I x i y j) δ hS hSind
    exact ⟨h.1, h.2.2.1⟩
  | xing11Restr _ _ _ _ =>
    have h := xing11Restr_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2⟩
  | or11 =>
    have h := or11_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2⟩
  | and00 =>
    have h := and00_deficit δ hS hSind
    exact ⟨h.1, by simpa using h.2.2.2.2⟩

/-- **Master weight decomposition identity**: for any independent set `S ⊆ V(G_I)`,
`w_circ(S) = (qapCompiledK - qapTotalDeficit S) * δ + ∑_p qapTileBias S p`. -/
theorem qapCompiled_circuitWeight_eq_deficit_add_bias {m : ℕ} (hm : 1 ≤ m)
    (I : QAPInstance (m + 1)) (δ : ℝ) {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ (qapCompiled hm I).vertexSet) (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) :
    (qapCompiled hm I).circuitWeight δ S =
      ((qapCompiledK hm I : ℝ) - (qapTotalDeficit hm I S : ℝ)) * δ +
        ∑ p ∈ qapCells hm, qapTileBias hm I S p := by
  rw [circuitWeight_eq_sum_tiles (qapCompiled hm I) δ hS hSind]
  have htile : ∀ p ∈ (qapCircuit hm I).cells.attach,
      ((qapCompiled hm I).tileSubcircuit p.1 p.2).circuitWeight δ
          (S ∩ ((qapCompiled hm I).tileSubcircuit p.1 p.2).vertexSet) =
        (((match qapClassify hm p.1 with | some t => qapTagK t | none => 2 : ℤ) : ℝ) -
          (qapTileDeficit hm I S p.1 : ℝ)) * δ + qapTileBias hm I S p.1 := by
    intro p _
    rw [tileSubcircuit_circuitWeight_eq_local (qapCompiled hm I) p.2 δ S]
    have hpCells : p.1 ∈ qapCells hm := qapCircuit_cells_eq hm I ▸ p.2
    have hsome : (qapClassify hm p.1).isSome := (mem_qapCells_iff hm).mp hpCells
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hsub_loc, hlcw, _⟩ := qapTag_bridge hm I ht δ S
    have hind_loc : IsLocalIndep (localTileSlice (qapCompiled hm I) p.1 S) :=
      localTileSlice_isLocalIndep (qapCompiled hm I) p.2 hSind
    obtain ⟨hdle, hdecomp⟩ := qapTag_decomp I t δ hsub_loc hind_loc
    rw [hlcw, hdecomp]
    simp only [qapTileDeficit, qapTileBias, ht, ← qapTagKNat_cast t]
    have hsubR : ((qapTagKNat t - qapTagDeltaWeight I t
        (localTileSlice (qapCompiled hm I) p.1 S) : ℕ) : ℝ) =
        (qapTagKNat t : ℝ) - (qapTagDeltaWeight I t
        (localTileSlice (qapCompiled hm I) p.1 S) : ℝ) := by
      rw [Nat.cast_sub hdle]
    rw [hsubR]
    push_cast
    ring
  rw [Finset.sum_congr rfl htile, Finset.sum_add_distrib]
  have hsum_att_def :
      (∑ p ∈ (qapCircuit hm I).cells.attach,
          (((match qapClassify hm p.1 with | some t => qapTagK t | none => 2 : ℤ) : ℝ) -
            (qapTileDeficit hm I S p.1 : ℝ)) * δ) =
        ((∑ p ∈ qapCells hm,
            ((match qapClassify hm p with | some t => qapTagK t | none => 2 : ℤ) : ℝ)) -
          (∑ p ∈ qapCells hm, (qapTileDeficit hm I S p : ℝ))) * δ := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    congr 2
    · rw [Finset.sum_attach (qapCircuit hm I).cells
            (fun p ↦ ((match qapClassify hm p with | some t => qapTagK t | none => 2 : ℤ) : ℝ)),
          qapCircuit_cells_eq]
    · rw [Finset.sum_attach (qapCircuit hm I).cells (fun p ↦ (qapTileDeficit hm I S p : ℝ)),
        qapCircuit_cells_eq]
  have hsum_att_bias :
      (∑ p ∈ (qapCircuit hm I).cells.attach, qapTileBias hm I S p.1) =
        ∑ p ∈ qapCells hm, qapTileBias hm I S p := by
    rw [Finset.sum_attach (qapCircuit hm I).cells (qapTileBias hm I S), qapCircuit_cells_eq]
  rw [hsum_att_def, hsum_att_bias]
  have hK : (qapCompiledK hm I : ℝ) =
      (∑ p ∈ qapCells hm,
          ((match qapClassify hm p with | some t => qapTagK t | none => 2 : ℤ) : ℝ)) -
        ((qapCircuit hm I).sharedWireEdges.card : ℝ) := by
    rw [qapCompiledK_eq]
    push_cast
    congr 1
    calc _ = ∑ x ∈ (qapCells hm).attach,
              ((Option.elim' (2 : ℤ) qapTagK (qapClassify hm x.1) : ℤ) : ℝ) :=
            Finset.sum_congr rfl fun x _ ↦ by cases qapClassify hm x.1 <;> rfl
      _ = ∑ p ∈ qapCells hm, ((Option.elim' (2 : ℤ) qapTagK (qapClassify hm p) : ℤ) : ℝ) :=
            Finset.sum_attach (qapCells hm)
              (fun p ↦ ((Option.elim' (2 : ℤ) qapTagK (qapClassify hm p) : ℤ) : ℝ))
      _ = _ := Finset.sum_congr rfl fun p _ ↦ by cases qapClassify hm p <;> rfl
  rw [hK]
  dsimp only [qapTotalDeficit]
  push_cast
  ring

/-- Zero total deficit implies `(qapCompiled hm I).wireAssignment S` is a valid circuit assignment
of `qapCircuit hm I`. -/
theorem isValidAssignment_of_qapTotalDeficit_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (I : QAPInstance (m + 1)) {S : Finset (ℤ × ℤ)}
    (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)))
    (hdef0 : qapTotalDeficit hm I S = 0) :
    (qapCircuit hm I).IsValidAssignment ((qapCompiled hm I).wireAssignment S) := by
  have htiles0 : ∀ p ∈ qapCells hm, qapTileDeficit hm I S p = 0 := by
    have hsum0 : ∑ p ∈ qapCells hm, qapTileDeficit hm I S p = 0 := by
      dsimp only [qapTotalDeficit] at hdef0; omega
    exact Finset.sum_eq_zero_iff.mp hsum0
  have hedges0 : ∀ pe ∈ (qapCircuit hm I).sharedWireEdges,
      edgeDisagreement (qapCompiled hm I) S pe = 0 := by
    have hsum0 : ∑ pe ∈ (qapCircuit hm I).sharedWireEdges,
        edgeDisagreement (qapCompiled hm I) S pe = 0 := by
      dsimp only [qapTotalDeficit] at hdef0; omega
    exact Finset.sum_eq_zero_iff.mp hsum0
  rw [WeightedCircuit.isValidAssignment_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp e he hq ↦ ?_⟩
  · have hp' : p ∈ qapCells hm := by rwa [qapCircuit_cells_eq] at hp
    have hsome := (mem_qapCells_iff hm).mp hp'
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    have htd : qapTileDeficit hm I S p = 0 := htiles0 p hp'
    simp only [qapTileDeficit, ht] at htd
    obtain ⟨hsub_loc, _, hw_eq⟩ := qapTag_bridge hm I ht 1 S
    have hind_loc := localTileSlice_isLocalIndep (qapCompiled hm I) hp hSind
    have hcongr : ∀ e ∈ ((qapCircuit hm I).tile p).wires,
        (qapCircuit hm I).tileEval ((qapCompiled hm I).wireAssignment S) p hp e =
          localWireAssign (qapCompiledOfTag I t) (localTileSlice (qapCompiled hm I) p S) e := by
      intro e he
      rw [WeightedCircuit.tileEval_of_mem _ _ hp he,
        wireAssignment_eq_localWireAssign (qapCompiled hm I) hp he S, hw_eq e]
    refine (((qapCircuit hm I).tile p).valid_congr _ _ hcongr).mpr ?_
    rw [qapCircuit_tile_of_some hm I ht]
    cases t with
    | varBias _ _ => trivial
    | varCap3 => trivial
    | wireH =>
      have h := (wireH_deficit 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_wireH, qapTagDeltaWeight_wireH] at htd
      simp only [qapTileOfTag_wireH, qapCompiledOfTag_wireH]
      change localWireAssign wireHCompiled _ .right = localWireAssign wireHCompiled _ .left
      by_contra hne; simp [hne, htd] at h
    | wireV =>
      have h := (wireV_deficit 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_wireV, qapTagDeltaWeight_wireV] at htd
      simp only [qapTileOfTag_wireV, qapCompiledOfTag_wireV]
      change localWireAssign wireVCompiled _ .top = localWireAssign wireVCompiled _ .bottom
      by_contra hne; simp [hne, htd] at h
    | turn12 =>
      have h := (turn12_deficit 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_turn12, qapTagDeltaWeight_turn12] at htd
      simp only [qapTileOfTag_turn12, qapCompiledOfTag_turn12]
      change localWireAssign turn12Compiled _ .right = localWireAssign turn12Compiled _ .top
      by_contra hne; simp [hne, htd] at h
    | turn14 =>
      have h := (turn14_deficit 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_turn14, qapTagDeltaWeight_turn14] at htd
      simp only [qapTileOfTag_turn14, qapCompiledOfTag_turn14]
      change localWireAssign turn14Compiled _ .right = localWireAssign turn14Compiled _ .bottom
      by_contra hne; simp [hne, htd] at h
    | turn23 =>
      have h := (turn23_deficit 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_turn23, qapTagDeltaWeight_turn23] at htd
      simp only [qapTileOfTag_turn23, qapCompiledOfTag_turn23]
      change localWireAssign turn23Compiled _ .top = localWireAssign turn23Compiled _ .left
      by_contra hne; simp [hne, htd] at h
    | xingBias x i y j _ _ =>
      have h := (xingBias_deficit_and_bias (reducedQuadWeight I x i y j) 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_xingBias, qapTagDeltaWeight_xingBias] at htd
      simp only [qapTileOfTag_xingBias, qapCompiledOfTag_xingBias]
      change localWireAssign (xingBiasCompiled _) _ .right =
          localWireAssign (xingBiasCompiled _) _ .left ∧
        localWireAssign (xingBiasCompiled _) _ .top =
          localWireAssign (xingBiasCompiled _) _ .bottom
      constructor
      · by_contra hne; simp [hne, htd] at h
      · by_contra hne; simp [hne, htd] at h
    | xing11Restr _ _ _ _ =>
      have h := (xing11Restr_deficit 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_xing11Restr, qapTagDeltaWeight_xing11Restr] at htd
      simp only [qapTileOfTag_xing11Restr, qapCompiledOfTag_xing11Restr]
      have h13 : localWireAssign xing11RestrCompiled (localTileSlice (qapCompiled hm I) p S)
          .right = localWireAssign xing11RestrCompiled (localTileSlice (qapCompiled hm I) p S)
          .left := by by_contra hne; simp [hne, htd] at h
      have h24 : localWireAssign xing11RestrCompiled (localTileSlice (qapCompiled hm I) p S)
          .top = localWireAssign xing11RestrCompiled (localTileSlice (qapCompiled hm I) p S)
          .bottom := by by_contra hne; simp [hne, htd] at h
      refine ⟨h13, h24, fun ⟨h1, h2⟩ ↦ ?_⟩
      have h3 : localWireAssign xing11RestrCompiled (localTileSlice (qapCompiled hm I) p S)
          .left = true := h13.symm.trans h1
      have h4 : localWireAssign xing11RestrCompiled (localTileSlice (qapCompiled hm I) p S)
          .bottom = true := h24.symm.trans h2
      simp [h1, h2, h3, h4, htd] at h
    | or11 =>
      have h := (or11_deficit 1 hsub_loc hind_loc).2.1
      simp only [qapTagKNat_or11, qapTagDeltaWeight_or11] at htd
      simp only [qapTileOfTag_or11, qapCompiledOfTag_or11]
      rw [htd] at h
      change ¬ (localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .right = true ∧
          localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .top = true) ∧
        localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .bottom =
          (localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .right ||
           localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .top)
      cases h1 : localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .right <;>
        cases h2 : localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .top <;>
        cases h4 : localWireAssign or11Compiled (localTileSlice (qapCompiled hm I) p S) .bottom <;>
        simp [h1, h2, h4] at h ⊢
    | and00 =>
      have h := (and00_deficit 1 hsub_loc hind_loc).2.2.2.1
      simp only [qapTagKNat_and00, qapTagDeltaWeight_and00] at htd
      simp only [qapTileOfTag_and00, qapCompiledOfTag_and00]
      by_contra hnot
      have hd5 := h hnot
      omega
  · by_cases heRT : e = .right ∨ e = .top
    · have hmem : (p, e) ∈ (qapCircuit hm I).sharedWireEdges :=
        (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr ⟨hp, heRT, he, hq⟩
      have h0 := hedges0 (p, e) hmem
      rw [edgeDisagreement_of_mem (qapCompiled hm I) S hp he hq] at h0
      by_contra hne; simp [hne] at h0
    · have heOppRT : e.opp = .right ∨ e.opp = .top := by cases e <;> simp_all
      have he' : e.opp ∈ ((qapCircuit hm I).tile (Edge.neighbor p e)).wires :=
        ((qapCircuit hm I).wire_match p hp e hq).mp he
      have hnb' : Edge.neighbor (Edge.neighbor p e) e.opp ∈ (qapCircuit hm I).cells := by
        simpa using hp
      have hmem : (Edge.neighbor p e, e.opp) ∈ (qapCircuit hm I).sharedWireEdges :=
        (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr ⟨hq, heOppRT, he', hnb'⟩
      have h0 := hedges0 (Edge.neighbor p e, e.opp) hmem
      rw [edgeDisagreement_of_mem (qapCompiled hm I) S hq he' hnb'] at h0
      simp at h0
      exact h0.symm

/-! ### Five Disjoint Deficit Buckets -/

/-- Wire-path deficit `qapWireDef S (x, i)` summing internal tile wire-breaks and shared-edge
disagreements along wire `(x, i)` from `(qapCol m x i, qapTopRow m)` down to
`(qapCol m x i, qapRow m x i)` and left to `(m, qapRow m x i).right`. -/
@[expose]
noncomputable def qapWireDef {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (xi : Fin m × Fin m) : ℕ :=
  let x := xi.1
  let i := xi.2
  (∑ r ∈ Finset.Ioo (qapRow m x i) (qapTopRow m),
      if qapLocalWVal hm I S (qapCol m x i, r) .top ≠
          qapLocalWVal hm I S (qapCol m x i, r) .bottom then 1 else 0) +
  (∑ r ∈ Finset.Ico (qapRow m x i) (qapTopRow m),
      edgeDisagreement (qapCompiled hm I) S ((qapCol m x i, r), .top)) +
  (if qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .top ≠
      qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .left then 1 else 0) +
  (∑ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m x i),
      if qapLocalWVal hm I S (c, qapRow m x i) .right ≠
          qapLocalWVal hm I S (c, qapRow m x i) .left then 1 else 0) +
  (∑ c ∈ Finset.Ico (m : ℤ) (qapCol m x i),
      edgeDisagreement (qapCompiled hm I) S ((c, qapRow m x i), .right))

/-- Column-collision `(1,1,1,1)` deficit across all `Xing11Restr` tiles. -/
@[expose]
noncomputable def qapColCollDef {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) : ℕ :=
  ∑ i : Fin m, ∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ x < y),
    if qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .right &&
       qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .top &&
       qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .left &&
       qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .bottom then 1 else 0

/-- `C_OR(x)` chain deficit in column `m`, block `x`. -/
@[expose]
noncomputable def qapORDef {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (x : Fin m) : ℕ :=
  (∑ r ∈ Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
      qapTileDeficit hm I S ((m : ℤ), r)) +
  (∑ r ∈ Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
      edgeDisagreement (qapCompiled hm I) S (((m : ℤ), r), .top))

/-- Left-bus deficit for row `x` from `(m, qapSpRow m x).left` to `(qapBusCol m x, 0).top`. -/
@[expose]
noncomputable def qapBusDef {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (x : Fin m) : ℕ :=
  (∑ c ∈ Finset.Ioo (qapBusCol m x) (m : ℤ),
      qapTileDeficit hm I S (c, qapSpRow m x)) +
  (∑ c ∈ Finset.Ico (qapBusCol m x) (m : ℤ),
      edgeDisagreement (qapCompiled hm I) S ((c, qapSpRow m x), .right)) +
  qapTileDeficit hm I S (qapBusCol m x, qapSpRow m x) +
  (∑ r ∈ Finset.Ico 1 (qapSpRow m x),
      qapTileDeficit hm I S (qapBusCol m x, r)) +
  (∑ r ∈ Finset.Ico 0 (qapSpRow m x),
      edgeDisagreement (qapCompiled hm I) S ((qapBusCol m x, r), .top))

/-- `C_AND` chain deficit along row `0`. -/
@[expose]
noncomputable def qapANDDef {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) : ℕ :=
  (∑ c ∈ Finset.Ico 0 (m : ℤ), qapTileDeficit hm I S (c, 0)) +
  (∑ c ∈ Finset.Ico 0 ((m : ℤ) - 1), edgeDisagreement (qapCompiled hm I) S ((c, 0), .right))

theorem qapWireDef_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ))
    (x i : Fin m) :
    qapWireDef hm I S (x, i) =
      (∑ r ∈ Finset.Ioo (qapRow m x i) (qapTopRow m),
          if qapLocalWVal hm I S (qapCol m x i, r) .top ≠
              qapLocalWVal hm I S (qapCol m x i, r) .bottom then 1 else 0) +
      (∑ r ∈ Finset.Ico (qapRow m x i) (qapTopRow m),
          edgeDisagreement (qapCompiled hm I) S ((qapCol m x i, r), .top)) +
      (if qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .top ≠
          qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .left then 1 else 0) +
      (∑ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m x i),
          if qapLocalWVal hm I S (c, qapRow m x i) .right ≠
              qapLocalWVal hm I S (c, qapRow m x i) .left then 1 else 0) +
      (∑ c ∈ Finset.Ico (m : ℤ) (qapCol m x i),
          edgeDisagreement (qapCompiled hm I) S ((c, qapRow m x i), .right)) := rfl

theorem qapColCollDef_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    qapColCollDef hm I S =
      ∑ i : Fin m, ∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ x < y),
        if qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .right &&
           qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .top &&
           qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .left &&
           qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .bottom then 1 else 0 := rfl

theorem qapORDef_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ))
    (x : Fin m) :
    qapORDef hm I S x =
      (∑ r ∈ Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
          qapTileDeficit hm I S ((m : ℤ), r)) +
      (∑ r ∈ Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
          edgeDisagreement (qapCompiled hm I) S (((m : ℤ), r), .top)) := rfl

theorem qapBusDef_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ))
    (x : Fin m) :
    qapBusDef hm I S x =
      (∑ c ∈ Finset.Ioo (qapBusCol m x) (m : ℤ), qapTileDeficit hm I S (c, qapSpRow m x)) +
      (∑ c ∈ Finset.Ico (qapBusCol m x) (m : ℤ),
          edgeDisagreement (qapCompiled hm I) S ((c, qapSpRow m x), .right)) +
      qapTileDeficit hm I S (qapBusCol m x, qapSpRow m x) +
      (∑ r ∈ Finset.Ico 1 (qapSpRow m x), qapTileDeficit hm I S (qapBusCol m x, r)) +
      (∑ r ∈ Finset.Ico 0 (qapSpRow m x),
          edgeDisagreement (qapCompiled hm I) S ((qapBusCol m x, r), .top)) := rfl

theorem qapANDDef_eq {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    qapANDDef hm I S =
      (∑ c ∈ Finset.Ico 0 (m : ℤ), qapTileDeficit hm I S (c, 0)) +
      (∑ c ∈ Finset.Ico 0 ((m : ℤ) - 1),
          edgeDisagreement (qapCompiled hm I) S ((c, 0), .right)) := rfl

/-! ### Wire Propagation When `qapWireDef S xi = 0` -/

/-- If `qapWireDef hm I S (x, i) = 0`, then every edge along wire `(x, i)` agrees with the
column-`m` value `v = qapLocalWVal hm I S (m, qapRow m x i) .right`. -/
theorem qapLocalWVal_eq_colM_of_wireDef_zero {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (x i : Fin m) (h0 : qapWireDef hm I S (x, i) = 0) :
    let v := qapLocalWVal hm I S ((m : ℤ), qapRow m x i) .right
    qapLocalWVal hm I S (qapCol m x i, qapTopRow m) .bottom = v ∧
    (∀ r : ℤ, qapRow m x i < r → r < qapTopRow m →
      qapLocalWVal hm I S (qapCol m x i, r) .top = v ∧
      qapLocalWVal hm I S (qapCol m x i, r) .bottom = v) ∧
    (∀ c : ℤ, (m : ℤ) + 1 ≤ c → c < qapCol m x i →
      qapLocalWVal hm I S (c, qapRow m x i) .right = v ∧
      qapLocalWVal hm I S (c, qapRow m x i) .left = v) := by
  dsimp only [qapWireDef] at h0
  have hv_tile : ∀ r ∈ Finset.Ioo (qapRow m x i) (qapTopRow m),
      qapLocalWVal hm I S (qapCol m x i, r) .top =
        qapLocalWVal hm I S (qapCol m x i, r) .bottom := by
    have hsum : ∑ r ∈ Finset.Ioo (qapRow m x i) (qapTopRow m),
        (if qapLocalWVal hm I S (qapCol m x i, r) .top ≠
            qapLocalWVal hm I S (qapCol m x i, r) .bottom then 1 else 0) = 0 := by omega
    intro r hr
    have h := Finset.sum_eq_zero_iff.mp hsum r hr
    by_contra hne; simp [hne] at h
  have hv_edge : ∀ r ∈ Finset.Ico (qapRow m x i) (qapTopRow m),
      qapLocalWVal hm I S (qapCol m x i, r) .top =
        qapLocalWVal hm I S (qapCol m x i, r + 1) .bottom := by
    have hsum : ∑ r ∈ Finset.Ico (qapRow m x i) (qapTopRow m),
        edgeDisagreement (qapCompiled hm I) S ((qapCol m x i, r), .top) = 0 := by omega
    intro r hr
    have h := Finset.sum_eq_zero_iff.mp hsum r hr
    have hrI := Finset.mem_Ico.mp hr
    have hcell : (qapCol m x i, r) ∈ (qapCircuit hm I).cells ∧
        Edge.top ∈ ((qapCircuit hm I).tile (qapCol m x i, r)).wires := by
      by_cases heq : r = qapRow m x i
      · subst heq
        exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_turnCorner]; rfl,
          by rw [qapCircuit_tile_of_some hm I (qapClassify_turnCorner hm x i)]; simp⟩
      · have hseg := qapCell_vert_segment hm I x i (by omega) hrI.2; exact ⟨hseg.1, hseg.2.1⟩
    have hnb : Edge.neighbor (qapCol m x i, r) .top ∈ (qapCircuit hm I).cells :=
      (WeightedCircuit.isClosed_iff _).mp (qapCircuit_isClosed hm I) _ hcell.1 _ hcell.2
    rw [edgeDisagreement_eq_localWVal hm I S hcell.1 hcell.2 hnb] at h
    have hnb_eq : Edge.neighbor (qapCol m x i, r) .top = (qapCol m x i, r + 1) := by simp
    rw [hnb_eq] at h
    by_contra hne; simp [hne] at h
  have hcor : qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .top =
      qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .left := by
    have h : (if qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .top ≠
        qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .left then 1 else 0) = 0 := by omega
    by_contra hne; simp [hne] at h
  have hh_tile : ∀ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m x i),
      qapLocalWVal hm I S (c, qapRow m x i) .right =
        qapLocalWVal hm I S (c, qapRow m x i) .left := by
    have hsum : ∑ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m x i),
        (if qapLocalWVal hm I S (c, qapRow m x i) .right ≠
            qapLocalWVal hm I S (c, qapRow m x i) .left then 1 else 0) = 0 := by omega
    intro c hc
    have h := Finset.sum_eq_zero_iff.mp hsum c hc
    by_contra hne; simp [hne] at h
  have hh_edge : ∀ c ∈ Finset.Ico (m : ℤ) (qapCol m x i),
      qapLocalWVal hm I S (c, qapRow m x i) .right =
        qapLocalWVal hm I S (c + 1, qapRow m x i) .left := by
    have hsum : ∑ c ∈ Finset.Ico (m : ℤ) (qapCol m x i),
        edgeDisagreement (qapCompiled hm I) S ((c, qapRow m x i), .right) = 0 := by omega
    intro c hc
    have h := Finset.sum_eq_zero_iff.mp hsum c hc
    have hcI := Finset.mem_Ico.mp hc
    have hcell : (c, qapRow m x i) ∈ (qapCircuit hm I).cells ∧
        Edge.right ∈ ((qapCircuit hm I).tile (c, qapRow m x i)).wires := by
      by_cases heq : c = (m : ℤ)
      · subst heq
        by_cases hi0 : i.1 = 0
        · have hi' : i = ⟨0, hm⟩ := Fin.ext hi0; subst hi'
          exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_colM_turn14]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_colM_turn14 hm x)]; simp⟩
        · exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
              qapClassify_colM_or11 hm x i (Nat.pos_of_ne_zero hi0)]; rfl,
            by rw [qapCircuit_tile_of_some hm I
                (qapClassify_colM_or11 hm x i (Nat.pos_of_ne_zero hi0))]; simp⟩
      · have hseg := qapCell_horiz_segment hm I x i (by omega) hcI.2; exact ⟨hseg.1, hseg.2.1⟩
    have hnb : Edge.neighbor (c, qapRow m x i) .right ∈ (qapCircuit hm I).cells :=
      (WeightedCircuit.isClosed_iff _).mp (qapCircuit_isClosed hm I) _ hcell.1 _ hcell.2
    rw [edgeDisagreement_eq_localWVal hm I S hcell.1 hcell.2 hnb] at h
    have hnb_eq : Edge.neighbor (c, qapRow m x i) .right = (c + 1, qapRow m x i) := by simp
    rw [hnb_eq] at h
    by_contra hne; simp [hne] at h
  set v := qapLocalWVal hm I S ((m : ℤ), qapRow m x i) .right
  have hhoriz_ind : ∀ k : ℕ, ∀ c : ℤ, c = (m : ℤ) + (k : ℤ) → c ≤ qapCol m x i →
      ((m : ℤ) + 1 ≤ c → qapLocalWVal hm I S (c, qapRow m x i) .left = v) ∧
      (c < qapCol m x i → qapLocalWVal hm I S (c, qapRow m x i) .right = v) := by
    intro k
    induction k with
    | zero =>
      intro c hc _
      have hc' : c = (m : ℤ) := by omega
      subst hc'; exact ⟨fun h ↦ by omega, fun _ ↦ rfl⟩
    | succ k ih =>
      intro c hc hle
      have hprev := (ih (c - 1) (by omega) (by omega)).2 (by omega)
      have hedge := hh_edge (c - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hsub1 : c - 1 + 1 = c := by omega
      rw [hsub1] at hedge
      have hl : qapLocalWVal hm I S (c, qapRow m x i) .left = v := hedge.symm.trans hprev
      refine ⟨fun _ ↦ hl, fun hlt ↦ ?_⟩
      exact (hh_tile c (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)).trans hl
  have hcor_val : qapLocalWVal hm I S (qapCol m x i, qapRow m x i) .top = v := by
    have hcb := qapCol_bounds x i
    have hl := (hhoriz_ind (qapCol m x i - (m : ℤ)).toNat (qapCol m x i) (by omega) (le_refl _)).1
      (by omega)
    exact hcor.trans hl
  have hvert_ind : ∀ k : ℕ, ∀ r : ℤ, r = qapRow m x i + (k : ℤ) → r ≤ qapTopRow m →
      (qapRow m x i < r → qapLocalWVal hm I S (qapCol m x i, r) .bottom = v) ∧
      (r < qapTopRow m → qapLocalWVal hm I S (qapCol m x i, r) .top = v) := by
    intro k
    induction k with
    | zero =>
      intro r hr _
      have hr' : r = qapRow m x i := by omega
      subst hr'; exact ⟨fun h ↦ by omega, fun _ ↦ hcor_val⟩
    | succ k ih =>
      intro r hr hle
      have hprev := (ih (r - 1) (by omega) (by omega)).2 (by omega)
      have hedge := hv_edge (r - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hsub1 : r - 1 + 1 = r := by omega
      rw [hsub1] at hedge
      have hb : qapLocalWVal hm I S (qapCol m x i, r) .bottom = v := hedge.symm.trans hprev
      refine ⟨fun _ ↦ hb, fun hlt ↦ ?_⟩
      exact (hv_tile r (Finset.mem_Ioo.mpr ⟨by omega, hlt⟩)).trans hb
  have hrb := qapRow_bounds x i
  have htop_gt : qapRow m x i < qapTopRow m := by rw [qapTopRow_eq]; omega
  refine ⟨(hvert_ind (qapTopRow m - qapRow m x i).toNat (qapTopRow m) (by omega)
      (le_refl _)).1 htop_gt,
    fun r hr1 hr2 ↦
      ⟨(hvert_ind (r - qapRow m x i).toNat r (by omega) (le_of_lt hr2)).2 hr2,
       (hvert_ind (r - qapRow m x i).toNat r (by omega) (le_of_lt hr2)).1 hr1⟩,
    fun c hc1 hc2 ↦
      ⟨(hhoriz_ind (c - (m : ℤ)).toNat c (by omega) (le_of_lt hc2)).2 hc2,
       (hhoriz_ind (c - (m : ℤ)).toNat c (by omega) (le_of_lt hc2)).1 hc1⟩⟩

/-! ### Telescoping Bounds for `C_AND`, Left Bus, `C_OR`, and Column Collisions -/

private theorem bool_one_sub_le_of_ne (a b : Bool) :
    (1 - boolToNat a) ≤ (1 - boolToNat b) + (if a = b then 0 else 1) := by
  cases a <;> cases b <;> simp

private theorem bool_natAbs_sub_le_of_ne (a b : Bool) :
    ((boolToNat a : ℤ) - (boolToNat b : ℤ)).natAbs ≤ if b = a then 0 else 1 := by
  cases a <;> cases b <;> simp

private theorem bool_one_sub_le_of_neq (a b : Bool) :
    (1 - boolToNat a) ≤ (1 - boolToNat b) + (if b ≠ a then 1 else 0) := by
  cases a <;> cases b <;> simp

/-- **`C_AND` telescoping bound**: `m - 1 ≤ (∑ x, boolToNat u_x) + qapANDDef hm I S`, where
`u_x = qapLocalWVal hm I S (qapBusCol m x, 0) .top`. -/
theorem qapAND_telescoping {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {S : Finset (ℤ × ℤ)} (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) :
    m - 1 ≤
      (∑ x : Fin m, boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top)) +
        qapANDDef hm I S := by
  have hind : ∀ (c : ℕ), c < m →
      (∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ)),
          (1 - boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top))) ≤
        (1 - boolToNat (qapLocalWVal hm I S ((c : ℤ), 0) .right)) +
        (∑ k ∈ Finset.Ico 0 ((c : ℤ) + 1), qapTileDeficit hm I S (k, 0)) +
        (∑ k ∈ Finset.Ico 0 (c : ℤ), edgeDisagreement (qapCompiled hm I) S ((k, 0), .right)) := by
    intro c
    induction c with
    | zero =>
      intro _hc
      let xm : Fin m := ⟨m - 1, by omega⟩
      have hfilt : Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - ((0 : ℕ) : ℤ) ≤ (x : ℤ)) =
          {xm} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Nat.cast_zero, xm]; omega
      have hbc : qapBusCol m xm = 0 := by rw [qapBusCol_eq]; dsimp only [xm]; omega
      have hcl := qapClassify_row0_turn12 hm
      have hp : ((0 : ℤ), 0) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hdef := (turn12_deficit 1 hsub (localTileSlice_isLocalIndep (qapCompiled hm I) hp
        hSind)).2.1
      rw [hfilt, Finset.sum_singleton, hbc]
      have hIco1 : Finset.Ico (0 : ℤ) (((0 : ℕ) : ℤ) + 1) = {0} := by decide
      have hIco0 : Finset.Ico (0 : ℤ) ((0 : ℕ) : ℤ) = ∅ := by decide
      rw [hIco1, hIco0, Finset.sum_singleton, Finset.sum_empty, add_zero, Nat.cast_zero,
        cell_tileDeficit_eq hm I S hcl, qapLocalWVal_of_tag hm I S hcl,
        qapLocalWVal_of_tag hm I S hcl]
      simp only [qapTileOfTag_turn12, qapCompiledOfTag_turn12, qapTagKNat_turn12,
        qapTagDeltaWeight_turn12]
      have h1 : ∀ a b : Bool, 1 - boolToNat b ≤ (1 - boolToNat a) + (if a ≠ b then 1 else 0) := by
        intro a b; cases a <;> cases b <;> simp
      have h2 := h1
        (localWireAssign turn12Compiled (localTileSlice (qapCompiled hm I) (0, 0) S) .right)
        (localWireAssign turn12Compiled (localTileSlice (qapCompiled hm I) (0, 0) S) .top)
      omega
    | succ c ih =>
      intro hc
      have hprev := ih (by omega)
      let xc : Fin m := ⟨m - 1 - (c + 1), by omega⟩
      have hbc : qapBusCol m xc = ((c + 1 : ℕ) : ℤ) := by rw [qapBusCol_eq]; dsimp only [xc]; omega
      have hcl := qapClassify_row0_and00 hm (c := ((c + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have hp : (((c + 1 : ℕ) : ℤ), 0) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hand := (and00_deficit 1 hsub (localTileSlice_isLocalIndep (qapCompiled hm I) hp
        hSind)).2.2.1
      have htile_step :
          (1 - boolToNat (qapLocalWVal hm I S (((c + 1 : ℕ) : ℤ), 0) .top)) +
          (1 - boolToNat (qapLocalWVal hm I S (((c + 1 : ℕ) : ℤ), 0) .left)) ≤
            (1 - boolToNat (qapLocalWVal hm I S (((c + 1 : ℕ) : ℤ), 0) .right)) +
            qapTileDeficit hm I S (((c + 1 : ℕ) : ℤ), 0) := by
        rw [cell_tileDeficit_eq hm I S hcl, qapLocalWVal_of_tag hm I S hcl,
          qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl]
        exact hand
      have hp_prev : ((c : ℤ), 0) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff]
        by_cases hc0 : c = 0
        · subst hc0; rw [Nat.cast_zero, qapClassify_row0_turn12 hm]; rfl
        · rw [qapClassify_row0_and00 hm (by omega) (by omega)]; rfl
      have hr_prev : Edge.right ∈ ((qapCircuit hm I).tile ((c : ℤ), 0)).wires := by
        by_cases hc0 : c = 0
        · subst hc0; rw [Nat.cast_zero, qapCircuit_tile_of_some hm I (qapClassify_row0_turn12 hm)]
          simp
        · rw [qapCircuit_tile_of_some hm I (qapClassify_row0_and00 hm (by omega) (by omega))]; simp
      have hnb_eq : Edge.neighbor ((c : ℤ), 0) .right = (((c + 1 : ℕ) : ℤ), 0) := by simp
      have hedge_step :
          (1 - boolToNat (qapLocalWVal hm I S ((c : ℤ), 0) .right)) ≤
            (1 - boolToNat (qapLocalWVal hm I S (((c + 1 : ℕ) : ℤ), 0) .left)) +
            edgeDisagreement (qapCompiled hm I) S (((c : ℤ), 0), .right) := by
        rw [edgeDisagreement_eq_localWVal hm I S hp_prev hr_prev (by rw [hnb_eq]; exact hp),
          hnb_eq]
        exact bool_one_sub_le_of_ne _ _
      have hsplit : Finset.univ.filter (fun x : Fin m ↦
            (m : ℤ) - 1 - ((c + 1 : ℕ) : ℤ) ≤ (x : ℤ)) =
          insert xc (Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ))) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, xc]; omega
      have hnotmem : xc ∉ Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - (c : ℤ) ≤ (x : ℤ)) := by
        simp [xc]; omega
      have hIco_tile : Finset.Ico (0 : ℤ) (((c + 1 : ℕ) : ℤ) + 1) =
          insert ((c + 1 : ℕ) : ℤ) (Finset.Ico 0 ((c : ℤ) + 1)) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIco_edge : Finset.Ico (0 : ℤ) ((c + 1 : ℕ) : ℤ) =
          insert (c : ℤ) (Finset.Ico 0 (c : ℤ)) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert hnotmem, hbc, hIco_tile,
        Finset.sum_insert (by simp), hIco_edge, Finset.sum_insert (by simp)]
      omega
  have hfull := hind (m - 1) (by omega)
  have hfilt : Finset.univ.filter (fun x : Fin m ↦ (m : ℤ) - 1 - ((m - 1 : ℕ) : ℤ) ≤ (x : ℤ)) =
      Finset.univ := by ext x; simp; omega
  have hm_eq1 : (((m - 1 : ℕ) : ℤ) + 1) = (m : ℤ) := by omega
  have hm_eq2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [hfilt, hm_eq1, hm_eq2] at hfull
  have hlast_le : 1 - boolToNat (qapLocalWVal hm I S ((m : ℤ) - 1, 0) .right) ≤ 1 := by omega
  have hadd :
      (∑ x : Fin m, (1 - boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top))) +
        (∑ x : Fin m, boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top)) = m := by
    rw [← Finset.sum_add_distrib]
    have : ∀ x : Fin m,
        (1 - boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top)) +
          boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top) = 1 := by
      intro x; cases qapLocalWVal hm I S (qapBusCol m x, 0) .top <;> simp
    simp [this]
  dsimp only [qapANDDef]
  omega

/-- **Left-bus telescoping bound**: `boolToNat u_x ≤ boolToNat y_x + qapBusDef hm I S x`. -/
theorem qapBus_telescoping {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {S : Finset (ℤ × ℤ)} (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) (x : Fin m) :
    boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top) ≤
      boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left) +
        qapBusDef hm I S x := by
  by_cases h0 : qapBusDef hm I S x = 0
  · rw [h0, add_zero]
    suffices heq : qapLocalWVal hm I S (qapBusCol m x, 0) .top =
        qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left by rw [heq]
    dsimp only [qapBusDef] at h0
    have hht : ∀ c ∈ Finset.Ioo (qapBusCol m x) (m : ℤ),
        qapLocalWVal hm I S (c, qapSpRow m x) .right =
          qapLocalWVal hm I S (c, qapSpRow m x) .left := by
      have hsum : ∑ c ∈ Finset.Ioo (qapBusCol m x) (m : ℤ),
          qapTileDeficit hm I S (c, qapSpRow m x) = 0 := by omega
      intro c hc
      have hcI := Finset.mem_Ioo.mp hc
      have hcl := qapClassify_bus_wireH hm x hcI.1 hcI.2
      have hp : (c, qapSpRow m x) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      have htd := Finset.sum_eq_zero_iff.mp hsum c hc
      rw [cell_tileDeficit_eq hm I S hcl] at htd
      obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hdef := (wireH_deficit 1 hsub (localTileSlice_isLocalIndep (qapCompiled hm I) hp
        hSind)).2.1
      rw [qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl]
      simp only [qapTileOfTag_wireH, qapCompiledOfTag_wireH, qapTagKNat_wireH,
        qapTagDeltaWeight_wireH] at htd ⊢
      by_contra hne
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, htd] at hdef
      omega
    have hhe : ∀ c ∈ Finset.Ico (qapBusCol m x) (m : ℤ),
        qapLocalWVal hm I S (c, qapSpRow m x) .right =
          qapLocalWVal hm I S (c + 1, qapSpRow m x) .left := by
      have hsum : ∑ c ∈ Finset.Ico (qapBusCol m x) (m : ℤ),
          edgeDisagreement (qapCompiled hm I) S ((c, qapSpRow m x), .right) = 0 := by omega
      intro c hc
      have hcI := Finset.mem_Ico.mp hc
      have h := Finset.sum_eq_zero_iff.mp hsum c hc
      have hcell : (c, qapSpRow m x) ∈ (qapCircuit hm I).cells ∧
          Edge.right ∈ ((qapCircuit hm I).tile (c, qapSpRow m x)).wires := by
        by_cases heq : c = qapBusCol m x
        · subst heq
          exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_bus_turn14]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_bus_turn14 hm x)]; simp⟩
        · exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
              qapClassify_bus_wireH hm x (by omega) hcI.2]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_bus_wireH hm x (by omega) hcI.2)]
               simp⟩
      have hnb := (WeightedCircuit.isClosed_iff _).mp (qapCircuit_isClosed hm I) _ hcell.1 _ hcell.2
      rw [edgeDisagreement_eq_localWVal hm I S hcell.1 hcell.2 hnb] at h
      have hnb_eq : Edge.neighbor (c, qapSpRow m x) .right = (c + 1, qapSpRow m x) := by simp
      rw [hnb_eq] at h; by_contra hne; simp [hne] at h
    have hcor : qapLocalWVal hm I S (qapBusCol m x, qapSpRow m x) .right =
        qapLocalWVal hm I S (qapBusCol m x, qapSpRow m x) .bottom := by
      have hcl := qapClassify_bus_turn14 hm x
      have hp : (qapBusCol m x, qapSpRow m x) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      have htd : qapTileDeficit hm I S (qapBusCol m x, qapSpRow m x) = 0 := by omega
      rw [cell_tileDeficit_eq hm I S hcl] at htd
      obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hdef := (turn14_deficit 1 hsub (localTileSlice_isLocalIndep (qapCompiled hm I) hp
        hSind)).2.1
      rw [qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl]
      simp only [qapTileOfTag_turn14, qapCompiledOfTag_turn14, qapTagKNat_turn14,
        qapTagDeltaWeight_turn14] at htd ⊢
      by_contra hne
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, htd] at hdef
      omega
    have hvt : ∀ r ∈ Finset.Ico 1 (qapSpRow m x),
        qapLocalWVal hm I S (qapBusCol m x, r) .top =
          qapLocalWVal hm I S (qapBusCol m x, r) .bottom := by
      have hsum : ∑ r ∈ Finset.Ico 1 (qapSpRow m x),
          qapTileDeficit hm I S (qapBusCol m x, r) = 0 := by omega
      intro r hr
      have hrI := Finset.mem_Ico.mp hr
      have hcl := qapClassify_bus_wireV hm x hrI.1 hrI.2
      have hp : (qapBusCol m x, r) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      have htd := Finset.sum_eq_zero_iff.mp hsum r hr
      rw [cell_tileDeficit_eq hm I S hcl] at htd
      obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hdef := (wireV_deficit 1 hsub (localTileSlice_isLocalIndep (qapCompiled hm I) hp
        hSind)).2.1
      rw [qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl]
      simp only [qapTileOfTag_wireV, qapCompiledOfTag_wireV, qapTagKNat_wireV,
        qapTagDeltaWeight_wireV] at htd ⊢
      by_contra hne
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, htd] at hdef
      omega
    have hve : ∀ r ∈ Finset.Ico 0 (qapSpRow m x),
        qapLocalWVal hm I S (qapBusCol m x, r) .top =
          qapLocalWVal hm I S (qapBusCol m x, r + 1) .bottom := by
      have hsum : ∑ r ∈ Finset.Ico 0 (qapSpRow m x),
          edgeDisagreement (qapCompiled hm I) S ((qapBusCol m x, r), .top) = 0 := by omega
      intro r hr
      have hrI := Finset.mem_Ico.mp hr
      have h := Finset.sum_eq_zero_iff.mp hsum r hr
      have hcell : (qapBusCol m x, r) ∈ (qapCircuit hm I).cells ∧
          Edge.top ∈ ((qapCircuit hm I).tile (qapBusCol m x, r)).wires := by
        by_cases hr0 : r = 0
        · subst hr0
          by_cases hbc0 : qapBusCol m x = 0
          · rw [hbc0]
            exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_row0_turn12]; rfl,
              by rw [qapCircuit_tile_of_some hm I (qapClassify_row0_turn12 hm)]; simp⟩
          · have hbc_b : 1 ≤ qapBusCol m x ∧ qapBusCol m x < (m : ℤ) := by
              rw [qapBusCol_eq] at hbc0 ⊢; omega
            exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
                qapClassify_row0_and00 hm hbc_b.1 hbc_b.2]; rfl,
              by rw [qapCircuit_tile_of_some hm I (qapClassify_row0_and00 hm hbc_b.1 hbc_b.2)]
                 simp⟩
        · exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
              qapClassify_bus_wireV hm x (by omega) hrI.2]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_bus_wireV hm x (by omega) hrI.2)]
               simp⟩
      have hnb := (WeightedCircuit.isClosed_iff _).mp (qapCircuit_isClosed hm I) _ hcell.1 _ hcell.2
      rw [edgeDisagreement_eq_localWVal hm I S hcell.1 hcell.2 hnb] at h
      have hnb_eq : Edge.neighbor (qapBusCol m x, r) .top = (qapBusCol m x, r + 1) := by simp
      rw [hnb_eq] at h; by_contra hne; simp [hne] at h
    have hV : ∀ k : ℕ, ∀ r : ℤ, r = (k : ℤ) → r ≤ qapSpRow m x →
        (1 ≤ r → qapLocalWVal hm I S (qapBusCol m x, r) .bottom =
            qapLocalWVal hm I S (qapBusCol m x, 0) .top) ∧
        (r < qapSpRow m x → qapLocalWVal hm I S (qapBusCol m x, r) .top =
            qapLocalWVal hm I S (qapBusCol m x, 0) .top) := by
      intro k
      induction k with
      | zero =>
        intro r hr _
        have hr' : r = 0 := by omega
        subst hr'
        exact ⟨fun h ↦ by omega, fun _ ↦ rfl⟩
      | succ k ih =>
        intro r hr hle
        have hprev := (ih (r - 1) (by omega) (by omega)).2 (by omega)
        have hedge := hve (r - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have hsub1 : r - 1 + 1 = r := by omega
        rw [hsub1] at hedge
        have hb : qapLocalWVal hm I S (qapBusCol m x, r) .bottom =
            qapLocalWVal hm I S (qapBusCol m x, 0) .top := hedge.symm.trans hprev
        refine ⟨fun _ ↦ hb, fun hlt ↦ (hvt r (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)).trans hb⟩
    have hrb := qapSpRow_bounds x
    have hcor_b := (hV (qapSpRow m x).toNat (qapSpRow m x) (by omega) (le_refl _)).1 hrb.1
    have hH : ∀ k : ℕ, ∀ c : ℤ, c = qapBusCol m x + (k : ℤ) → c ≤ (m : ℤ) →
        (qapBusCol m x < c → qapLocalWVal hm I S (c, qapSpRow m x) .left =
            qapLocalWVal hm I S (qapBusCol m x, 0) .top) ∧
        (c < (m : ℤ) → qapLocalWVal hm I S (c, qapSpRow m x) .right =
            qapLocalWVal hm I S (qapBusCol m x, 0) .top) := by
      intro k
      induction k with
      | zero =>
        intro c hc _
        have hc' : c = qapBusCol m x := by omega
        subst hc'
        exact ⟨fun h ↦ by omega, fun _ ↦ hcor.trans hcor_b⟩
      | succ k ih =>
        intro c hc hle
        have hprev := (ih (c - 1) (by omega) (by omega)).2 (by omega)
        have hedge := hhe (c - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have hsub1 : c - 1 + 1 = c := by omega
        rw [hsub1] at hedge
        have hl : qapLocalWVal hm I S (c, qapSpRow m x) .left =
            qapLocalWVal hm I S (qapBusCol m x, 0) .top := hedge.symm.trans hprev
        refine ⟨fun _ ↦ hl, fun hlt ↦ (hht c (Finset.mem_Ioo.mpr ⟨by omega, hlt⟩)).trans hl⟩
    have hbc_lt : qapBusCol m x < (m : ℤ) := by rw [qapBusCol_eq]; omega
    exact ((hH ((m : ℤ) - qapBusCol m x).toNat (m : ℤ) (by omega) (le_refl _)).1 hbc_lt).symm
  · have hge1 : 1 ≤ qapBusDef hm I S x := by omega
    have hu_le : boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top) ≤ 1 := by
      cases qapLocalWVal hm I S (qapBusCol m x, 0) .top <;> simp
    omega

/-- **`C_OR` telescoping bound**: for each row `x : Fin m`, the discrepancy between the row sum
`r_x = ∑_i boolToNat (v (x, i))` and the `C_OR` output `y_x` is bounded by `qapORDef hm I S x`. -/
theorem qapOR_telescoping {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {S : Finset (ℤ × ℤ)} (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) (x : Fin m) :
    (((∑ i : Fin m, boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x i) .right) : ℕ) : ℤ) -
        (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left) : ℤ)).natAbs ≤
      qapORDef hm I S x := by
  have hind : ∀ (k : ℕ) (hk : k < m),
      (((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k),
            boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x i) .right) : ℕ) : ℤ) -
          (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x ⟨k, hk⟩) .bottom) : ℤ)).natAbs ≤
        (∑ r ∈ Finset.Icc (qapRow m x ⟨k, hk⟩) (qapRow m x ⟨0, hm⟩),
            qapTileDeficit hm I S ((m : ℤ), r)) +
        (∑ r ∈ Finset.Ico (qapRow m x ⟨k, hk⟩) (qapRow m x ⟨0, hm⟩),
            edgeDisagreement (qapCompiled hm I) S (((m : ℤ), r), .top)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ 0) = {⟨0, hk⟩} := by
        ext i; simp [Fin.ext_iff]
      have hcl := qapClassify_colM_turn14 hm x
      have hp : ((m : ℤ), qapRow m x ⟨0, hk⟩) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hdef := (turn14_deficit 1 hsub (localTileSlice_isLocalIndep (qapCompiled hm I) hp
        hSind)).2.1
      rw [hfilt, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self,
        Finset.sum_empty, add_zero, cell_tileDeficit_eq hm I S hcl,
        qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl]
      simp only [qapCompiledOfTag_turn14, qapTagKNat_turn14, qapTagDeltaWeight_turn14]
      have h1 : ∀ a b : Bool, ((boolToNat a : ℤ) - (boolToNat b : ℤ)).natAbs ≤
          if a ≠ b then 1 else 0 := by intro a b; cases a <;> cases b <;> simp
      exact le_trans (h1 _ _) hdef
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have hprev := ih hk'
      have hcl := qapClassify_colM_or11 hm x ⟨k + 1, hk⟩ (Nat.succ_pos k)
      have hp : ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hor := (or11_deficit 1 hsub (localTileSlice_isLocalIndep (qapCompiled hm I) hp
        hSind)).2.1
      have htile_step :
          ((boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) .right) : ℤ) +
            (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) .top) : ℤ) -
            (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) .bottom) : ℤ)).natAbs
            ≤ qapTileDeficit hm I S ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) := by
        rw [cell_tileDeficit_eq hm I S hcl, qapLocalWVal_of_tag hm I S hcl,
          qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl]
        exact hor
      have hrow_step : qapRow m x ⟨k + 1, hk⟩ + 1 = qapRow m x ⟨k, hk'⟩ := by
        rw [qapRow_eq, qapRow_eq]; dsimp only; omega
      have ht_mem : Edge.top ∈ ((qapCircuit hm I).tile ((m : ℤ), qapRow m x ⟨k +
        1, hk⟩)).wires := by
        rw [qapCircuit_tile_of_some hm I hcl]; simp
      have hnb := (WeightedCircuit.isClosed_iff _).mp (qapCircuit_isClosed hm I) _ hp _ ht_mem
      have hnb_eq : Edge.neighbor ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) .top =
          ((m : ℤ), qapRow m x ⟨k, hk'⟩) := by simp [hrow_step]
      have hedge_step :
          ((boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x ⟨k, hk'⟩) .bottom) : ℤ) -
            (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x ⟨k + 1, hk⟩) .top) : ℤ)).natAbs ≤
            edgeDisagreement (qapCompiled hm I) S (((m : ℤ), qapRow m x ⟨k + 1, hk⟩), .top) := by
        rw [edgeDisagreement_eq_localWVal hm I S hp ht_mem hnb, hnb_eq]
        exact bool_natAbs_sub_le_of_ne _ _
      have hsplit : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hIcc : Finset.Icc (qapRow m x ⟨k + 1, hk⟩) (qapRow m x ⟨0, hm⟩) =
          insert (qapRow m x ⟨k + 1, hk⟩) (Finset.Icc (qapRow m x ⟨k, hk'⟩) (qapRow m x ⟨0, hm⟩)) :=
        by ext r; simp only [Finset.mem_Icc, Finset.mem_insert, qapRow_eq]; omega
      have hIco : Finset.Ico (qapRow m x ⟨k + 1, hk⟩) (qapRow m x ⟨0, hm⟩) =
          insert (qapRow m x ⟨k + 1, hk⟩) (Finset.Ico (qapRow m x ⟨k, hk'⟩) (qapRow m x ⟨0, hm⟩)) :=
        by ext r; simp only [Finset.mem_Ico, Finset.mem_insert, qapRow_eq]; omega
      rw [hsplit, Finset.sum_insert (by simp), hIcc,
        Finset.sum_insert (by simp [qapRow_eq]; omega), hIco,
        Finset.sum_insert (by simp [qapRow_eq]; omega)]
      push_cast at hprev ⊢
      omega
  have hlast := hind (m - 1) (by omega)
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ m - 1) = Finset.univ := by
    ext i; simp; omega
  rw [hfilt] at hlast
  have hcl23 := qapClassify_colM_turn23 hm x
  have hp23 : ((m : ℤ), qapSpRow m x) ∈ (qapCircuit hm I).cells := by
    rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl23]; rfl
  obtain ⟨hsub23, _, _⟩ := qapTag_bridge hm I hcl23 1 S
  have h23_def := (turn23_deficit 1 hsub23 (localTileSlice_isLocalIndep (qapCompiled hm I) hp23
    hSind)).2.1
  have h23_step :
      ((boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .top) : ℤ) -
        (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left) : ℤ)).natAbs ≤
        qapTileDeficit hm I S ((m : ℤ), qapSpRow m x) := by
    rw [cell_tileDeficit_eq hm I S hcl23, qapLocalWVal_of_tag hm I S hcl23,
      qapLocalWVal_of_tag hm I S hcl23]
    simp only [qapCompiledOfTag_turn23, qapTagKNat_turn23, qapTagDeltaWeight_turn23]
    have h1 : ∀ a b : Bool, ((boolToNat a : ℤ) - (boolToNat b : ℤ)).natAbs ≤
        if a ≠ b then 1 else 0 := by intro a b; cases a <;> cases b <;> simp
    exact le_trans (h1 _ _) h23_def
  have hsp_step : qapSpRow m x + 1 = qapRow m x ⟨m - 1, by omega⟩ := by
    rw [qapSpRow_eq, qapRow_eq]; dsimp only; omega
  have ht23 : Edge.top ∈ ((qapCircuit hm I).tile ((m : ℤ), qapSpRow m x)).wires := by
    rw [qapCircuit_tile_of_some hm I hcl23]; simp
  have hnb23 := (WeightedCircuit.isClosed_iff _).mp (qapCircuit_isClosed hm I) _ hp23 _ ht23
  have hnb23_eq : Edge.neighbor ((m : ℤ), qapSpRow m x) .top =
      ((m : ℤ), qapRow m x ⟨m - 1, by omega⟩) := by simp [hsp_step]
  have hedge23 :
      ((boolToNat (qapLocalWVal hm I S ((m : ℤ), qapRow m x ⟨m - 1, by omega⟩) .bottom) : ℤ) -
        (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .top) : ℤ)).natAbs ≤
        edgeDisagreement (qapCompiled hm I) S (((m : ℤ), qapSpRow m x), .top) := by
    rw [edgeDisagreement_eq_localWVal hm I S hp23 ht23 hnb23, hnb23_eq]
    exact bool_natAbs_sub_le_of_ne _ _
  have hIcc : Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩) =
      insert (qapSpRow m x) (Finset.Icc (qapRow m x ⟨m - 1, by omega⟩) (qapRow m x ⟨0, hm⟩)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, qapSpRow_eq, qapRow_eq]; omega
  have hIco : Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩) =
      insert (qapSpRow m x) (Finset.Ico (qapRow m x ⟨m - 1, by omega⟩) (qapRow m x ⟨0, hm⟩)) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert, qapSpRow_eq, qapRow_eq]; omega
  dsimp only [qapORDef]
  rw [hIcc, Finset.sum_insert (by simp [qapSpRow_eq, qapRow_eq]; omega),
    hIco, Finset.sum_insert (by simp [qapSpRow_eq, qapRow_eq]; omega)]
  omega

/-- **Column-collision counting bound**: for the unbroken column-`m` active entries
`v₁ (x, i) := if qapWireDef S (x, i) = 0 then v (x, i) else false`, the total number of column
duplicates `∑_i (|{x | v₁ (x, i) = true}| - 1)` is bounded by `qapColCollDef hm I S`. -/
theorem qapCol_collision_bound {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) :
    let v₁ : Fin m × Fin m → Bool := fun xi ↦
      if qapWireDef hm I S xi = 0 then qapLocalWVal hm I S ((m : ℤ), qapRow m xi.1 xi.2) .right
      else false
    (∑ i : Fin m, ((Finset.univ.filter fun x : Fin m ↦ v₁ (x, i) = true).card - 1)) ≤
      qapColCollDef hm I S := by
  dsimp only [qapColCollDef]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let Ci := Finset.univ.filter fun x : Fin m ↦
    (if qapWireDef hm I S (x, i) = 0 then qapLocalWVal hm I S ((m : ℤ), qapRow m x i) .right
     else false) = true
  by_cases hne : Ci.Nonempty
  · let x₀ := Ci.min' hne
    have hx₀_mem : x₀ ∈ Ci := Finset.min'_mem Ci hne
    have hx₀_spec := (Finset.mem_filter.mp hx₀_mem).2
    have hx₀_def : qapWireDef hm I S (x₀, i) = 0 := by
      by_contra h; simp [h] at hx₀_spec
    have hx₀_val : qapLocalWVal hm I S ((m : ℤ), qapRow m x₀ i) .right = true := by
      simpa [hx₀_def] using hx₀_spec
    have hcard : Ci.card - 1 = (Ci.erase x₀).card := by
      rw [Finset.card_erase_of_mem hx₀_mem]
    have hsub : Ci.erase x₀ ⊆ Finset.univ.filter (fun y : Fin m ↦ x₀ < y) := by
      intro y hy
      obtain ⟨hne', hyCi⟩ := Finset.mem_erase.mp hy
      have hle : x₀ ≤ y := Finset.min'_le Ci y hyCi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, lt_of_le_of_ne hle (Ne.symm hne')⟩
    have hones : ∀ y ∈ Ci.erase x₀,
        (if qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .right &&
            qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .top &&
            qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .left &&
            qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .bottom then 1 else 0) = 1 := by
      intro y hy
      have hlt : x₀ < y := (Finset.mem_filter.mp (hsub hy)).2
      have hy_spec := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
      have hy_def : qapWireDef hm I S (y, i) = 0 := by
        by_contra h; simp [h] at hy_spec
      have hy_val : qapLocalWVal hm I S ((m : ℤ), qapRow m y i) .right = true := by
        simpa [hy_def] using hy_spec
      have hrow_lt : qapRow m x₀ i < qapRow m y i := by
        rw [qapRow_eq, qapRow_eq]; have : (x₀ : ℤ) < (y : ℤ) := by exact_mod_cast hlt
        nlinarith
      have hrb := qapRow_bounds y i
      have hcol_lt : qapCol m x₀ i < qapCol m y i := by
        rw [qapCol_eq, qapCol_eq]; have : (x₀ : ℤ) < (y : ℤ) := by exact_mod_cast hlt
        nlinarith
      have hcb := qapCol_bounds x₀ i
      have hpx := (qapLocalWVal_eq_colM_of_wireDef_zero hm I S x₀ i hx₀_def).2.1
        (qapRow m y i) hrow_lt (by rw [qapTopRow_eq]; omega)
      have hpy := (qapLocalWVal_eq_colM_of_wireDef_zero hm I S y i hy_def).2.2
        (qapCol m x₀ i) hcb.1 hcol_lt
      simp [hpx.1, hpx.2, hpy.1, hpy.2, hx₀_val, hy_val]
    calc
      Ci.card - 1 = (Ci.erase x₀).card := hcard
      _ = ∑ y ∈ Ci.erase x₀,
            (if qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .right &&
                qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .top &&
                qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .left &&
                qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .bottom then 1 else 0) := by
          rw [Finset.sum_congr rfl hones]; simp
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ x₀ < y),
            (if qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .right &&
                qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .top &&
                qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .left &&
                qapLocalWVal hm I S (qapCol m x₀ i, qapRow m y i) .bottom then 1 else 0) :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ x < y),
            (if qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .right &&
                qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .top &&
                qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .left &&
                qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .bottom then 1 else 0) :=
          Finset.single_le_sum
            (f := fun x : Fin m ↦ ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ x < y),
              (if qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .right &&
                  qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .top &&
                  qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .left &&
                  qapLocalWVal hm I S (qapCol m x i, qapRow m y i) .bottom then 1 else 0))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)
  · have h0 : Ci = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change Ci.card - 1 ≤ _
    rw [h0]; simp

end Papers.arxiv_2505_00182

end
