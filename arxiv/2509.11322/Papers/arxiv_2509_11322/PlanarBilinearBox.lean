module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarRibbonInflate

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# `18 × 52` Planar Bilinearization Disk-Gadget Blueprints

This module defines the three fixed `18 × 52` (`936`-gate) triangular-grid disk blueprints
(`bpA`, `bpB`, `bpL`) used in `PlanarBilinearize.lean` to prove `Lemma lemma:bil`
(`planar-circuit.tex:16-54`), together with their closed-form topological ranks (`rankA`, `rankB`)
and kernel-checked structural validity lemmas (adjacency in `triGrid 18 52`, strict rank increase,
distinct binary inputs, and exact locations of `.mul` gates).

## Main definitions

* `bpt`, `rot180Pt`, `portSlot`, `portPt`: `18 × 52` grid coordinates, 180° rotational symmetry,
  and four `3`-lane perimeter ports (`S = 0`, `E = 1`, `N = 2`, `W = 3`).
* `WTag`, `CellSpec`: local gate blueprints on `Fin 936`.
* `bpA`, `bpB`, `bpL`: non-alternating (`CaseA`), alternating (`CaseB`), and leaf blueprints.
* `rankA`, `rankB`: closed-form intra-box topological orderings (`< 200000`).

## Main results

* `bpA_valid`, `bpB_valid`, `bpL_valid`: every wire in all three boxes is a valid `triGrid 18 52`
  edge strictly increasing the local rank.
* `bpA_no_mul_outside`, `bpB_no_mul_outside`, `bpL_no_mul`: exact classification of `.mul` gates.
-/

public section

namespace Papers.arxiv_2509_11322

section PlanarBilinearBox

/-! ### 1. `18 × 52` Grid Geometry, `rot180Pt`, and Perimeter Ports -/

/-- Encode grid coordinates `(r, c) ∈ [0, 18) × [0, 52)` as `Fin (18 * 52)`. -/
@[expose] def bpt (r c : ℕ) (hr : r < 18 := by omega) (hc : c < 52 := by omega) :
    Fin (18 * 52) :=
  ⟨r * 52 + c, by omega⟩

lemma bpt_row (r c : ℕ) (hr : r < 18) (hc : c < 52) : (bpt r c hr hc).val / 52 = r := by
  dsimp [bpt]; omega

lemma bpt_col (r c : ℕ) (hr : r < 18) (hc : c < 52) : (bpt r c hr hc).val % 52 = c := by
  dsimp [bpt]; omega

lemma bpt_div_mod (p : Fin (18 * 52)) :
    bpt (p.val / 52) (p.val % 52) (by omega) (by omega) = p := by
  apply Fin.ext; dsimp [bpt]; omega

lemma bpt_inj {r₁ c₁ r₂ c₂ : ℕ} {hr₁ hr₂ hc₁ hc₂}
    (h : bpt r₁ c₁ hr₁ hc₁ = bpt r₂ c₂ hr₂ hc₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have h1 := congrArg (fun x : Fin (18 * 52) => x.val / 52) h
  have h2 := congrArg (fun x : Fin (18 * 52) => x.val % 52) h
  rw [bpt_row, bpt_row] at h1; rw [bpt_col, bpt_col] at h2
  exact ⟨h1, h2⟩

/-- 180° point reflection `(r, c) ↦ (17 - r, 51 - c)` on `Fin (18 * 52)`. -/
@[expose] def rot180Pt (p : Fin (18 * 52)) : Fin (18 * 52) :=
  bpt (17 - p.val / 52) (51 - p.val % 52) (by omega) (by omega)

lemma rot180Pt_bpt (r c : ℕ) (hr : r < 18) (hc : c < 52) :
    rot180Pt (bpt r c hr hc) = bpt (17 - r) (51 - c) (by omega) (by omega) := by
  apply Fin.ext; dsimp [rot180Pt, bpt]; omega

lemma rot180Pt_involutive : Function.Involutive rot180Pt := by
  intro p
  rw [← bpt_div_mod p, rot180Pt_bpt, rot180Pt_bpt]
  apply Fin.ext; dsimp [bpt]; omega

lemma triGrid_adj_bpt {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < 18) (hc₁ : c₁ < 52)
    (hr₂ : r₂ < 18) (hc₂ : c₂ < 52)
    (h : (r₁ = r₂ ∧ (c₁ + 1 = c₂ ∨ c₂ + 1 = c₁)) ∨
         (c₁ = c₂ ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁)) ∨
         (r₁ + 1 = r₂ ∧ c₁ + 1 = c₂) ∨ (r₂ + 1 = r₁ ∧ c₂ + 1 = c₁)) :
    (triGrid 18 52).Adj (bpt r₁ c₁ hr₁ hc₁) (bpt r₂ c₂ hr₂ hc₂) := by
  rw [triGrid_adj_iff, triGridStep_iff, triGridStep_iff]
  rw [bpt_row, bpt_row, bpt_col, bpt_col]
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, Or.inl ⟨h1.symm, h2.symm⟩⟩
  · exact Or.inr ⟨by omega, Or.inl ⟨h1, h2.symm⟩⟩
  · exact Or.inl ⟨by omega, Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨h2.symm, h1⟩)⟩
  · exact Or.inl ⟨by omega, Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩

lemma triGrid_adj_rot180Pt {p q : Fin (18 * 52)} (h : (triGrid 18 52).Adj p q) :
    (triGrid 18 52).Adj (rot180Pt p) (rot180Pt q) := by
  rw [triGrid_adj_iff, triGridStep_iff, triGridStep_iff] at h
  rw [← bpt_div_mod p, ← bpt_div_mod q, rot180Pt_bpt, rot180Pt_bpt]
  refine triGrid_adj_bpt _ _ _ _ ?_
  rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega

/-- Strictly decreasing perimeter slots for the four `3`-lane ports `S = 0`, `E = 1`, `N = 2`,
`W = 3` on `triGrid 18 52` (`perimeter = 2 * 17 + 2 * 51 = 136`). -/
@[expose] def portSlot : Fin 4 → Fin 3 → Fin (2 * (18 - 1) + 2 * (52 - 1))
  | 0, 0 => ⟨106, by omega⟩
  | 0, 1 => ⟨105, by omega⟩
  | 0, 2 => ⟨104, by omega⟩
  | 1, 0 => ⟨70, by omega⟩
  | 1, 1 => ⟨69, by omega⟩
  | 1, 2 => ⟨68, by omega⟩
  | 2, 0 => ⟨38, by omega⟩
  | 2, 1 => ⟨37, by omega⟩
  | 2, 2 => ⟨36, by omega⟩
  | 3, 0 => ⟨2, by omega⟩
  | 3, 1 => ⟨1, by omega⟩
  | 3, 2 => ⟨0, by omega⟩

/-- Perimeter grid coordinates of the four `3`-lane ports (`S = 0`, `E = 1`, `N = 2`, `W = 3`). -/
@[expose] def portPt : Fin 4 → Fin 3 → Fin (18 * 52)
  | 0, 0 => bpt 17 30
  | 0, 1 => bpt 17 31
  | 0, 2 => bpt 17 32
  | 1, 0 => bpt 2 51
  | 1, 1 => bpt 1 51
  | 1, 2 => bpt 0 51
  | 2, 0 => bpt 0 21
  | 2, 1 => bpt 0 20
  | 2, 2 => bpt 0 19
  | 3, 0 => bpt 15 0
  | 3, 1 => bpt 16 0
  | 3, 2 => bpt 17 0

lemma portSlot_anti (p₁ p₂ : Fin 4) (j₁ j₂ : Fin 3)
    (h : 3 * p₁.val + j₁.val < 3 * p₂.val + j₂.val) :
    (portSlot p₂ j₂).val < (portSlot p₁ j₁).val := by
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [portSlot] at h ⊢

lemma triGridPerimPoint_portSlot (p : Fin 4) (j : Fin 3) :
    triGridPerimPoint 18 52 (by omega) (by omega) (portSlot p j) = portPt p j := by
  fin_cases p <;> fin_cases j <;> decide

lemma portPt_inj {p₁ p₂ : Fin 4} {j₁ j₂ : Fin 3}
    (h : portPt p₁ j₁ = portPt p₂ j₂) : p₁ = p₂ ∧ j₁ = j₂ := by
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [portPt, bpt] at h ⊢

lemma rot180Pt_portPt (p : Fin 4) (j : Fin 3) :
    rot180Pt (portPt p j) = portPt ⟨(p.val + 2) % 4, Nat.mod_lt _ (by omega)⟩ j := by
  fin_cases p <;> fin_cases j <;> decide

/-! ### 2. Composable `CellSpec` Blueprints and Closed-Form Acyclicity Ranks -/

/-- Symbolic scalar weight tags for additive gates inside a bilinearization box. -/
inductive WTag where
  | one | negOne | alpha | beta | gamma
  deriving DecidableEq

/-- Evaluate a symbolic weight tag against concrete gate scalars `(al, be, ga)`. -/
@[expose] def WTag.eval {F : Type*} [CommRing F] (al be ga : F) : WTag → F
  | .one => 1
  | .negOne => -1
  | .alpha => al
  | .beta => be
  | .gamma => ga

@[simp] lemma WTag.eval_one {F : Type*} [CommRing F] (al be ga : F) :
    WTag.one.eval al be ga = 1 := rfl

@[simp] lemma WTag.eval_negOne {F : Type*} [CommRing F] (al be ga : F) :
    WTag.negOne.eval al be ga = -1 := rfl

@[simp] lemma WTag.eval_alpha {F : Type*} [CommRing F] (al be ga : F) :
    WTag.alpha.eval al be ga = al := rfl

@[simp] lemma WTag.eval_beta {F : Type*} [CommRing F] (al be ga : F) :
    WTag.beta.eval al be ga = be := rfl

@[simp] lemma WTag.eval_gamma {F : Type*} [CommRing F] (al be ga : F) :
    WTag.gamma.eval al be ga = ga := rfl

/-- Specification of a single cell inside the `18 × 52` triangular-grid bilinearization box. -/
inductive CellSpec where
  | empty
  | extIn (port : Fin 4) (lane : Fin 3)
  | leafX
  | leafY
  | copy (src : Fin (18 * 52))
  | add (s1 s2 : Fin (18 * 52)) (w1 w2 : WTag)
  | mul (s1 s2 : Fin (18 * 52))
  deriving DecidableEq

/-- 180° rotation of a `CellSpec`, swapping ports `0 ↔ 2`, `1 ↔ 3` and weights `alpha ↔ beta`. -/
@[expose] def CellSpec.rot180 : CellSpec → CellSpec
  | .empty => .empty
  | .extIn p j => .extIn ⟨(p.val + 2) % 4, Nat.mod_lt _ (by omega)⟩ j
  | .leafX => .leafX
  | .leafY => .leafY
  | .copy s => .copy (rot180Pt s)
  | .add s1 s2 w1 w2 =>
      let sw : WTag → WTag
        | .alpha => .beta
        | .beta => .alpha
        | w => w
      .add (rot180Pt s1) (rot180Pt s2) (sw w1) (sw w2)
  | .mul s1 s2 => .mul (rot180Pt s1) (rot180Pt s2)

@[simp] lemma CellSpec.rot180_empty : CellSpec.empty.rot180 = .empty := rfl

@[simp] lemma CellSpec.rot180_extIn (p : Fin 4) (j : Fin 3) :
    (CellSpec.extIn p j).rot180 =
      .extIn ⟨(p.val + 2) % 4, Nat.mod_lt _ (by omega)⟩ j := rfl

@[simp] lemma CellSpec.rot180_leafX : CellSpec.leafX.rot180 = .leafX := rfl

@[simp] lemma CellSpec.rot180_leafY : CellSpec.leafY.rot180 = .leafY := rfl

@[simp] lemma CellSpec.rot180_copy (s : Fin (18 * 52)) :
    (CellSpec.copy s).rot180 = .copy (rot180Pt s) := rfl

@[simp] lemma CellSpec.rot180_mul (s1 s2 : Fin (18 * 52)) :
    (CellSpec.mul s1 s2).rot180 = .mul (rot180Pt s1) (rot180Pt s2) := rfl

@[simp] lemma CellSpec.rot180_add (s1 s2 : Fin (18 * 52)) (w1 w2 : WTag) :
    (CellSpec.add s1 s2 w1 w2).rot180 =
      let sw : WTag → WTag
        | .alpha => .beta
        | .beta => .alpha
        | w => w
      .add (rot180Pt s1) (rot180Pt s2) (sw w1) (sw w2) := rfl

/-- One `3`-column additive swap round on `nTracks` horizontal tracks across columns `c0 + 1..3`. -/
@[expose] def swapRoundSpec (c0 nTracks : ℕ) (swaps : List ℕ) (r c : ℕ)
    (hc0 : c0 + 3 < 52) (hn : nTracks ≤ 18) : Option CellSpec :=
  if hbound : r < nTracks ∧ c0 < c ∧ c ≤ c0 + 3 then
    if htop : r ∈ swaps then
      if h1 : c = c0 + 1 then some (.copy (bpt r c0 (by omega) (by omega)))
      else if h2 : c = c0 + 2 then
        if hrt : r + 1 < 18 then
          some (.add (bpt (r + 1) (c0 + 2) hrt (by omega))
            (bpt r (c0 + 1) (by omega) (by omega)) .one .negOne)
        else none
      else some (.copy (bpt r (c0 + 2) (by omega) (by omega)))
    else if hbot : 0 < r ∧ (r - 1) ∈ swaps then
      if h1 : c = c0 + 1 then
        some (.add (bpt (r - 1) c0 (by omega) (by omega))
          (bpt r c0 (by omega) (by omega)) .one .one)
      else if h2 : c = c0 + 2 then some (.copy (bpt r (c0 + 1) (by omega) (by omega)))
      else
        some (.add (bpt r (c0 + 2) (by omega) (by omega))
          (bpt (r - 1) (c0 + 2) (by omega) (by omega)) .one .negOne)
    else some (.copy (bpt r (c - 1) (by omega) (by omega)))
  else none

/-- `9`-column `Fork3` block duplicating `[a, b, d]` at `c0` into `[a, b, d, a, b, d]`
at `c0 + 9`. -/
@[expose] def fork3Spec (c0 : ℕ) (hc0 : c0 + 9 < 52) (r c : ℕ) : Option CellSpec :=
  if h1 : c = c0 + 1 ∧ r < 4 then
    if hr : r < 3 then some (.copy (bpt r c0 (by omega) (by omega)))
    else some (.copy (bpt 2 c0 (by omega) (by omega)))
  else if h2 : c = c0 + 2 ∧ r < 5 then
    if hr : r < 2 then some (.copy (bpt r (c0 + 1) (by omega) (by omega)))
    else some (.copy (bpt (r - 1) (c0 + 1) (by omega) (by omega)))
  else if h3 : c = c0 + 3 ∧ r < 6 then
    if hr : r = 0 then some (.copy (bpt 0 (c0 + 2) (by omega) (by omega)))
    else some (.copy (bpt (r - 1) (c0 + 2) (by omega) (by omega)))
  else
    swapRoundSpec (c0 + 3) 6 [1, 3] r c (by omega) (by omega) <|>
    swapRoundSpec (c0 + 6) 6 [2] r c (by omega) (by omega)

/-- `19`-column `HalfBox` block computing `(v_xy, v_y, v_x)` from two `3`-lane bundles
at `c0 - 1`. -/
@[expose] def halfBoxSpec (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r c : ℕ) :
    Option CellSpec :=
  if h0 : c = c0 then
    if hr1 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 9 ∨ r = 10 ∨ r = 11 then
      some (.copy (bpt r (c0 - 1) (by omega) (by omega)))
    else if hr2 : 5 ≤ r ∧ r ≤ 8 then
      some (.copy (bpt (r + 1) c0 (by omega) (by omega)))
    else none
  else if h1 : c = c0 + 1 then
    if hr : r < 3 then some (.copy (bpt r c0 (by omega) (by omega)))
    else if r = 3 then some (.copy (bpt 2 c0 (by omega) (by omega)))
    else if hr2 : r = 5 ∨ r = 10 ∨ r = 11 then some (.copy (bpt r c0 (by omega) (by omega)))
    else if hr3 : 6 ≤ r ∧ r ≤ 9 then some (.copy (bpt (r + 1) (c0 + 1) (by omega) (by omega)))
    else none
  else if h2 : c = c0 + 2 then
    if hr : r < 2 then some (.copy (bpt r (c0 + 1) (by omega) (by omega)))
    else if hr2 : 2 ≤ r ∧ r ≤ 4 then some (.copy (bpt (r - 1) (c0 + 1) (by omega) (by omega)))
    else if hr3 : (5 ≤ r ∧ r ≤ 7) ∨ r = 11 then
      some (.copy (bpt r (c0 + 1) (by omega) (by omega)))
    else if hr4 : 8 ≤ r ∧ r ≤ 10 then some (.copy (bpt (r + 1) (c0 + 2) (by omega) (by omega)))
    else none
  else if hsw : c0 + 3 ≤ c ∧ c ≤ c0 + 14 then
    swapRoundSpec (c0 + 2) 10 [2, 4] r c (by omega) (by omega) <|>
    swapRoundSpec (c0 + 5) 10 [1, 3, 5, 7] r c (by omega) (by omega) <|>
    swapRoundSpec (c0 + 8) 10 [2, 4, 6] r c (by omega) (by omega) <|>
    swapRoundSpec (c0 + 11) 10 [1, 3, 5, 7] r c (by omega) (by omega)
  else if hop : c = c0 + 15 then
    if hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 then
      some (.copy (bpt r (c0 + 14) (by omega) (by omega)))
    else if r = 0 then
      some (.add (bpt 0 (c0 + 14) (by omega) (by omega))
        (bpt 1 (c0 + 15) (by omega) (by omega)) .alpha .beta)
    else if r = 2 then
      some (.mul (bpt 2 (c0 + 14) (by omega) (by omega))
        (bpt 3 (c0 + 15) (by omega) (by omega)))
    else if r = 4 then
      some (.mul (bpt 4 (c0 + 14) (by omega) (by omega))
        (bpt 5 (c0 + 15) (by omega) (by omega)))
    else if r = 6 then
      some (.add (bpt 6 (c0 + 14) (by omega) (by omega))
        (bpt 7 (c0 + 15) (by omega) (by omega)) .alpha .beta)
    else if r = 8 then
      some (.add (bpt 8 (c0 + 14) (by omega) (by omega))
        (bpt 9 (c0 + 15) (by omega) (by omega)) .alpha .beta)
    else none
  else if hc2 : c = c0 + 16 then
    if hr : r = 4 ∨ r = 6 ∨ r = 8 then some (.copy (bpt r (c0 + 15) (by omega) (by omega)))
    else if hr2 : r = 3 ∨ r = 1 then some (.copy (bpt (r + 1) (c0 + 16) (by omega) (by omega)))
    else if hr3 : r = 2 ∨ r = 0 then
      some (.add (bpt r (c0 + 15) (by omega) (by omega))
        (bpt (r + 1) (c0 + 16) (by omega) (by omega)) .one .one)
    else none
  else if hc3 : c = c0 + 17 then
    if hr : r = 0 ∨ r = 6 ∨ r = 8 then some (.copy (bpt r (c0 + 16) (by omega) (by omega)))
    else if hr2 : 1 ≤ r ∧ r ≤ 5 then some (.copy (bpt (r + 1) (c0 + 17) (by omega) (by omega)))
    else none
  else if hc4 : c = c0 + 18 then
    if hr : r = 0 ∨ r = 1 ∨ r = 8 then some (.copy (bpt r (c0 + 17) (by omega) (by omega)))
    else if hr2 : 2 ≤ r ∧ r ≤ 7 then some (.copy (bpt (r + 1) (c0 + 18) (by omega) (by omega)))
    else none
  else none

/-- Entry routing from port `N` (`2`) to `(0..2, 21)`. -/
@[expose] def nInSpec (r c : ℕ) : Option CellSpec :=
  if r = 0 ∧ c = 21 then some (.extIn 2 0)
  else if r = 0 ∧ c = 20 then some (.extIn 2 1)
  else if r = 0 ∧ c = 19 then some (.extIn 2 2)
  else if r = 1 ∧ c = 20 then some (.copy (bpt 0 20))
  else if r = 1 ∧ c = 21 then some (.copy (bpt 1 20))
  else if r = 1 ∧ c = 19 then some (.copy (bpt 0 19))
  else if r = 2 ∧ c = 19 then some (.copy (bpt 1 19))
  else if r = 2 ∧ c = 20 then some (.copy (bpt 2 19))
  else if r = 2 ∧ c = 21 then some (.copy (bpt 2 20))
  else none

/-- North-port fork & split routing inside `bpB` (`0 ≤ r ≤ 8`, `19 ≤ c ≤ 32`). -/
@[expose] def nSplitSpec (r c : ℕ) : Option CellSpec :=
  if hbox : r ≤ 8 ∧ 19 ≤ c ∧ c ≤ 32 then
    nInSpec r c <|>
    fork3Spec 21 (by omega) r c <|>
    (if h1 : r ≤ 2 ∧ (c = 31 ∨ c = 32) then some (.copy (bpt r (c - 1) (by omega) (by omega)))
     else if r = 6 ∧ c = 30 then some (.copy (bpt 5 30))
     else if h2 : r = 6 ∧ 19 ≤ c ∧ c ≤ 29 then some (.copy (bpt 6 (c + 1) (by omega) (by omega)))
     else if r = 4 ∧ c = 31 then some (.copy (bpt 4 30))
     else if h3 : (r = 5 ∨ r = 6 ∨ r = 7) ∧ c = 31 then
       some (.copy (bpt (r - 1) 31 (by omega) (by omega)))
     else if h4 : r = 7 ∧ 19 ≤ c ∧ c ≤ 30 then some (.copy (bpt 7 (c + 1) (by omega) (by omega)))
     else if h5 : r = 3 ∧ (c = 31 ∨ c = 32) then
       some (.copy (bpt 3 (c - 1) (by omega) (by omega)))
     else if h6 : 4 ≤ r ∧ r ≤ 8 ∧ c = 32 then some (.copy (bpt (r - 1) 32 (by omega) (by omega)))
     else if h7 : r = 8 ∧ 19 ≤ c ∧ c ≤ 31 then some (.copy (bpt 8 (c + 1) (by omega) (by omega)))
     else none)
  else none

/-- West-port entry routing inside `bpA` from port `W` (`3`) to `(9..11, 21)`. -/
@[expose] def wInASpec (r c : ℕ) : Option CellSpec :=
  if r = 15 ∧ c = 0 then some (.extIn 3 0)
  else if r = 16 ∧ c = 0 then some (.extIn 3 1)
  else if r = 17 ∧ c = 0 then some (.extIn 3 2)
  else if h1 : 9 ≤ r ∧ r ≤ 14 ∧ c = 0 then some (.copy (bpt (r + 1) 0 (by omega) (by omega)))
  else if h2 : r = 9 ∧ 1 ≤ c ∧ c ≤ 21 then some (.copy (bpt 9 (c - 1) (by omega) (by omega)))
  else if r = 16 ∧ c = 1 then some (.copy (bpt 16 0))
  else if h3 : 10 ≤ r ∧ r ≤ 15 ∧ c = 1 then some (.copy (bpt (r + 1) 1 (by omega) (by omega)))
  else if h4 : r = 10 ∧ 2 ≤ c ∧ c ≤ 21 then some (.copy (bpt 10 (c - 1) (by omega) (by omega)))
  else if h5 : r = 17 ∧ (c = 1 ∨ c = 2) then some (.copy (bpt 17 (c - 1) (by omega) (by omega)))
  else if h6 : 11 ≤ r ∧ r ≤ 16 ∧ c = 2 then some (.copy (bpt (r + 1) 2 (by omega) (by omega)))
  else if h7 : r = 11 ∧ 3 ≤ c ∧ c ≤ 21 then some (.copy (bpt 11 (c - 1) (by omega) (by omega)))
  else none

/-- Shared output-fork tail routing `(0..2, 40)` to ports `E` (`1`) and `S` (`0`). -/
@[expose] def outTailSpec (r c : ℕ) : Option CellSpec :=
  fork3Spec 40 (by omega) r c <|>
  (if h1 : r ≤ 2 ∧ (c = 50 ∨ c = 51) then some (.copy (bpt r (c - 1) (by omega) (by omega)))
   else if h2 : 6 ≤ r ∧ r ≤ 15 ∧ c = 49 then some (.copy (bpt (r - 1) 49 (by omega) (by omega)))
   else if h3 : r = 15 ∧ 30 ≤ c ∧ c ≤ 48 then some (.copy (bpt 15 (c + 1) (by omega) (by omega)))
   else if h4 : (r = 16 ∨ r = 17) ∧ c = 30 then
     some (.copy (bpt (r - 1) 30 (by omega) (by omega)))
   else if r = 4 ∧ c = 50 then some (.copy (bpt 4 49))
   else if h5 : 5 ≤ r ∧ r ≤ 16 ∧ c = 50 then some (.copy (bpt (r - 1) 50 (by omega) (by omega)))
   else if h6 : r = 16 ∧ 31 ≤ c ∧ c ≤ 49 then some (.copy (bpt 16 (c + 1) (by omega) (by omega)))
   else if r = 17 ∧ c = 31 then some (.copy (bpt 16 31))
   else if h7 : r = 3 ∧ (c = 50 ∨ c = 51) then some (.copy (bpt 3 (c - 1) (by omega) (by omega)))
   else if h8 : 4 ≤ r ∧ r ≤ 17 ∧ c = 51 then some (.copy (bpt (r - 1) 51 (by omega) (by omega)))
   else if h9 : r = 17 ∧ 32 ≤ c ∧ c ≤ 50 then some (.copy (bpt 17 (c + 1) (by omega) (by omega)))
   else none)

/-- Alternating-port bilinearization box (`N = IN₁`, `S = IN₂`, `E = OUT₁`, `W = OUT₂`). -/
@[expose] def bpB (p : Fin (18 * 52)) : CellSpec :=
  let r := p.val / 52
  let c := p.val % 52
  if 33 ≤ c then (halfBoxSpec 33 (by omega) (by omega) r c).getD .empty
  else if c ≤ 18 then
    ((halfBoxSpec 33 (by omega) (by omega) (17 - r) (51 - c)).map CellSpec.rot180).getD .empty
  else if r ≤ 8 then (nSplitSpec r c).getD .empty
  else ((nSplitSpec (17 - r) (51 - c)).map CellSpec.rot180).getD .empty

/-- Non-alternating-port bilinearization box (`N = IN₁`, `W = IN₂`, `E = OUT₁`, `S = OUT₂`). -/
@[expose] def bpA (p : Fin (18 * 52)) : CellSpec :=
  let r := p.val / 52
  let c := p.val % 52
  if c ≤ 21 then (nInSpec r c <|> wInASpec r c).getD .empty
  else if c ≤ 40 ∧ r ≤ 11 then (halfBoxSpec 22 (by omega) (by omega) r c).getD .empty
  else (outTailSpec r c).getD .empty

/-- Leaf bilinearization box (`E = OUT₁`, `S = OUT₂`, at most one `.var` cell). -/
@[expose] def bpL (isX isY : Bool) (p : Fin (18 * 52)) : CellSpec :=
  let r := p.val / 52
  let c := p.val % 52
  if r = 2 ∧ c = 40 then if isX then .leafX else .empty
  else if r = 1 ∧ c = 40 then if isY then .leafY else .empty
  else (outTailSpec r c).getD .empty

/-- Auxiliary topological rank inside `nSplitSpec`. -/
@[expose] def rankNSplit (r c : ℕ) : ℕ :=
  if 6 ≤ r ∨ (r = 5 ∧ c = 31) ∨ (4 ≤ r ∧ c = 32) then 20000 + r * 60 + (51 - c)
  else if c ≤ 20 then c * 10 + r
  else 1000 + c * 18 + (17 - r)

/-- Closed-form topological rank for `bpB`. -/
@[expose] def rankB (p : Fin (18 * 52)) : ℕ :=
  let r := p.val / 52
  let c := p.val % 52
  if 33 ≤ c then 100000 + c * 18 + (17 - r)
  else if c ≤ 18 then 100000 + (51 - c) * 18 + r
  else if r ≤ 8 then rankNSplit r c
  else rankNSplit (17 - r) (51 - c)

/-- Closed-form topological rank for `bpA` and `bpL`. -/
@[expose] def rankA (p : Fin (18 * 52)) : ℕ :=
  let r := p.val / 52
  let c := p.val % 52
  if c ≤ 21 then
    if r ≤ 2 then c * 10 + r
    else 500 + c * 18 + (17 - r)
  else if (6 ≤ r ∧ c = 49) ∨ (5 ≤ r ∧ c = 50) ∨ (4 ≤ r ∧ c = 51) ∨
      (15 ≤ r ∧ 30 ≤ c ∧ c ≤ 48) then
    50000 + r * 60 + (51 - c)
  else 10000 + c * 18 + (17 - r)

lemma rankA_lt (p : Fin (18 * 52)) : rankA p < 200000 := by
  dsimp [rankA]; split_ifs <;> omega

lemma rankB_lt (p : Fin (18 * 52)) : rankB p < 200000 := by
  dsimp [rankB, rankNSplit]; split_ifs <;> omega

/-! ### 3. Decidable Structural Verification of the Three Fixed `936`-Cell Blueprints -/

/-- Decidable adjacency test for `triGrid 18 52`. -/
@[expose] def triGridAdjBool (p q : Fin (18 * 52)) : Bool :=
  let r1 := p.val / 52; let c1 := p.val % 52
  let r2 := q.val / 52; let c2 := q.val % 52
  decide ((r1 = r2 ∧ (c1 + 1 = c2 ∨ c2 + 1 = c1)) ∨
          (c1 = c2 ∧ (r1 + 1 = r2 ∨ r2 + 1 = r1)) ∨
          (r1 + 1 = r2 ∧ c1 + 1 = c2) ∨ (r2 + 1 = r1 ∧ c2 + 1 = c1))

lemma triGrid_adj_of_bool {p q : Fin (18 * 52)} (h : triGridAdjBool p q = true) :
    (triGrid 18 52).Adj p q := by
  rw [← bpt_div_mod p, ← bpt_div_mod q]
  exact triGrid_adj_bpt (by omega) (by omega) (by omega) (by omega) (of_decide_eq_true h)

/-- Local validity check for a single cell `p` in a box blueprint `(bp, rk)`. -/
@[expose] def cellValid (bp : Fin (18 * 52) → CellSpec) (rk : Fin (18 * 52) → ℕ)
    (allowPorts : List (Fin 4)) (allowLeaf : Bool) (p : Fin (18 * 52)) : Bool :=
  match bp p with
  | .empty => true
  | .extIn port lane => decide (port ∈ allowPorts ∧ p = portPt port lane)
  | .leafX => allowLeaf && decide (p = bpt 2 40)
  | .leafY => allowLeaf && decide (p = bpt 1 40)
  | .copy s => triGridAdjBool p s && decide (rk s < rk p)
  | .add s1 s2 _ _ =>
      decide (s1 ≠ s2) && triGridAdjBool p s1 && triGridAdjBool p s2 &&
        decide (rk s1 < rk p ∧ rk s2 < rk p)
  | .mul s1 s2 =>
      decide (s1 ≠ s2) && triGridAdjBool p s1 && triGridAdjBool p s2 &&
        decide (rk s1 < rk p ∧ rk s2 < rk p)

private lemma forall_bpt_of_grid_all (P : Fin (18 * 52) → Bool)
    (h : (List.finRange 18).all (fun r =>
      (List.finRange 52).all (fun c => P (bpt r.val c.val r.isLt c.isLt))) = true) :
    ∀ p : Fin (18 * 52), P p = true := by
  intro p
  have hr := List.all_eq_true.mp h ⟨p.val / 52, by omega⟩ (List.mem_finRange _)
  have hc := List.all_eq_true.mp hr ⟨p.val % 52, by omega⟩ (List.mem_finRange _)
  rwa [bpt_div_mod p] at hc

lemma bpA_valid : ∀ p : Fin (18 * 52), cellValid bpA rankA [2, 3] false p = true :=
  forall_bpt_of_grid_all _ (by decide)

lemma bpB_valid : ∀ p : Fin (18 * 52), cellValid bpB rankB [0, 2] false p = true :=
  forall_bpt_of_grid_all _ (by decide)

lemma bpL_valid (isX isY : Bool) :
    ∀ p : Fin (18 * 52), cellValid (bpL isX isY) rankA [] true p = true := by
  cases isX <;> cases isY
  · exact forall_bpt_of_grid_all _ (by decide)
  · exact forall_bpt_of_grid_all _ (by decide)
  · exact forall_bpt_of_grid_all _ (by decide)
  · exact forall_bpt_of_grid_all _ (by decide)

lemma bpA_no_mul_outside :
    ∀ p : Fin (18 * 52), ∀ s1 s2, bpA p = .mul s1 s2 →
      p = bpt 2 37 ∨ p = bpt 4 37 := by
  have hall := forall_bpt_of_grid_all (fun p =>
      match bpA p with
      | .mul _ _ => decide (p = bpt 2 37 ∨ p = bpt 4 37)
      | _ => true) (by decide)
  intro p s1 s2 hp
  have := hall p
  rw [hp] at this; exact of_decide_eq_true this

lemma bpB_no_mul_outside :
    ∀ p : Fin (18 * 52), ∀ s1 s2, bpB p = .mul s1 s2 →
      p = bpt 2 48 ∨ p = bpt 4 48 ∨
      p = rot180Pt (bpt 2 48) ∨ p = rot180Pt (bpt 4 48) := by
  have hall := forall_bpt_of_grid_all (fun p =>
      match bpB p with
      | .mul _ _ =>
          decide (p = bpt 2 48 ∨ p = bpt 4 48 ∨
            p = rot180Pt (bpt 2 48) ∨ p = rot180Pt (bpt 4 48))
      | _ => true) (by decide)
  intro p s1 s2 hp
  have := hall p
  rw [hp] at this; exact of_decide_eq_true this

lemma bpL_no_mul (isX isY : Bool) :
    ∀ p : Fin (18 * 52), ∀ s1 s2, bpL isX isY p ≠ .mul s1 s2 := by
  have hall : ∀ a b : Bool, ∀ p : Fin (18 * 52),
      (match bpL a b p with | .mul _ _ => false | _ => true) = true := by
    intro a b; cases a <;> cases b <;> exact forall_bpt_of_grid_all _ (by decide)
  intro p s1 s2 hp
  have := hall isX isY p
  rw [hp] at this; exact Bool.false_ne_true this

lemma bpA_mul_1 : bpA (bpt 2 37) = .mul (bpt 2 36) (bpt 3 37) := by
  simp [bpA, halfBoxSpec, bpt]

lemma bpA_mul_2 : bpA (bpt 4 37) = .mul (bpt 4 36) (bpt 5 37) := by
  simp [bpA, halfBoxSpec, bpt]

lemma bpB_mul_1 : bpB (bpt 2 48) = .mul (bpt 2 47) (bpt 3 48) := by
  simp [bpB, halfBoxSpec, bpt]

lemma bpB_mul_2 : bpB (bpt 4 48) = .mul (bpt 4 47) (bpt 5 48) := by
  simp [bpB, halfBoxSpec, bpt]

lemma bpB_mul_3 :
    bpB (rot180Pt (bpt 2 48)) = .mul (rot180Pt (bpt 2 47)) (rot180Pt (bpt 3 48)) := by
  simp [bpB, halfBoxSpec, rot180Pt, bpt, CellSpec.rot180]

lemma bpB_mul_4 :
    bpB (rot180Pt (bpt 4 48)) = .mul (rot180Pt (bpt 4 47)) (rot180Pt (bpt 5 48)) := by
  simp [bpB, halfBoxSpec, rot180Pt, bpt, CellSpec.rot180]

/-! ### 4. Semantic Specification Lemmas for `cellValid` and Blueprint Regions -/

lemma cellValid_of_copy {bp rk allowPorts allowLeaf p s}
    (hv : cellValid bp rk allowPorts allowLeaf p = true) (hp : bp p = .copy s) :
    (triGrid 18 52).Adj p s ∧ rk s < rk p := by
  dsimp only [cellValid] at hv; rw [hp] at hv
  exact ⟨triGrid_adj_of_bool (Bool.and_eq_true_iff.mp hv).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2⟩

lemma cellValid_of_add {bp rk allowPorts allowLeaf p s1 s2 w1 w2}
    (hv : cellValid bp rk allowPorts allowLeaf p = true) (hp : bp p = .add s1 s2 w1 w2) :
    s1 ≠ s2 ∧ (triGrid 18 52).Adj p s1 ∧ (triGrid 18 52).Adj p s2 ∧
      rk s1 < rk p ∧ rk s2 < rk p := by
  dsimp only [cellValid] at hv; rw [hp] at hv
  have h12 := (Bool.and_eq_true_iff.mp hv).1
  have hrk := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2
  have h1 := (Bool.and_eq_true_iff.mp h12).1
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1,
    triGrid_adj_of_bool (Bool.and_eq_true_iff.mp h1).2,
    triGrid_adj_of_bool (Bool.and_eq_true_iff.mp h12).2, hrk.1, hrk.2⟩

lemma cellValid_of_mul {bp rk allowPorts allowLeaf p s1 s2}
    (hv : cellValid bp rk allowPorts allowLeaf p = true) (hp : bp p = .mul s1 s2) :
    s1 ≠ s2 ∧ (triGrid 18 52).Adj p s1 ∧ (triGrid 18 52).Adj p s2 ∧
      rk s1 < rk p ∧ rk s2 < rk p := by
  dsimp only [cellValid] at hv; rw [hp] at hv
  have h12 := (Bool.and_eq_true_iff.mp hv).1
  have hrk := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2
  have h1 := (Bool.and_eq_true_iff.mp h12).1
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1,
    triGrid_adj_of_bool (Bool.and_eq_true_iff.mp h1).2,
    triGrid_adj_of_bool (Bool.and_eq_true_iff.mp h12).2, hrk.1, hrk.2⟩

lemma cellValid_of_extIn {bp rk allowPorts allowLeaf p port lane}
    (hv : cellValid bp rk allowPorts allowLeaf p = true) (hp : bp p = .extIn port lane) :
    port ∈ allowPorts ∧ p = portPt port lane := by
  dsimp only [cellValid] at hv; rw [hp] at hv
  exact of_decide_eq_true hv

lemma cellValid_of_leafX {bp rk allowPorts allowLeaf p}
    (hv : cellValid bp rk allowPorts allowLeaf p = true) (hp : bp p = .leafX) :
    allowLeaf = true ∧ p = bpt 2 40 := by
  dsimp only [cellValid] at hv; rw [hp] at hv
  exact ⟨(Bool.and_eq_true_iff.mp hv).1, of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2⟩

lemma cellValid_of_leafY {bp rk allowPorts allowLeaf p}
    (hv : cellValid bp rk allowPorts allowLeaf p = true) (hp : bp p = .leafY) :
    allowLeaf = true ∧ p = bpt 1 40 := by
  dsimp only [cellValid] at hv; rw [hp] at hv
  exact ⟨(Bool.and_eq_true_iff.mp hv).1, of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2⟩

private lemma orElse_none_left' {α : Type*} (o : Option α) : (none <|> o) = o := rfl

private lemma orElse_none_right' {α : Type*} (o : Option α) : (o <|> none) = o := by
  cases o <;> rfl

lemma swapRoundSpec_none_of_not_bounds (c0 nTracks : ℕ) (swaps : List ℕ) {r c : ℕ}
    (hc0 : c0 + 3 < 52) (hn : nTracks ≤ 18) (h : ¬ (r < nTracks ∧ c0 < c ∧ c ≤ c0 + 3)) :
    swapRoundSpec c0 nTracks swaps r c hc0 hn = none := by
  dsimp only [swapRoundSpec]; rw [dite_eq_right h]

lemma swapRoundSpec_in_bounds (c0 nTracks : ℕ) (swaps : List ℕ) {r c : ℕ}
    (hc0 : c0 + 3 < 52) (hn : nTracks ≤ 18) (hr : r < nTracks) (hc : c0 < c ∧ c ≤ c0 + 3) :
    (r ∈ swaps →
      (c = c0 + 1 → swapRoundSpec c0 nTracks swaps r c hc0 hn =
        some (.copy (bpt r c0 (by omega) (by omega)))) ∧
      (c = c0 + 2 → ∀ hrt : r + 1 < 18, swapRoundSpec c0 nTracks swaps r c hc0 hn =
        some (.add (bpt (r + 1) (c0 + 2) hrt (by omega))
          (bpt r (c0 + 1) (by omega) (by omega)) .one .negOne)) ∧
      (c = c0 + 3 → swapRoundSpec c0 nTracks swaps r c hc0 hn =
        some (.copy (bpt r (c0 + 2) (by omega) (by omega))))) ∧
    (r ∉ swaps → 0 < r → (r - 1) ∈ swaps →
      (c = c0 + 1 → swapRoundSpec c0 nTracks swaps r c hc0 hn =
        some (.add (bpt (r - 1) c0 (by omega) (by omega))
          (bpt r c0 (by omega) (by omega)) .one .one)) ∧
      (c = c0 + 2 → swapRoundSpec c0 nTracks swaps r c hc0 hn =
        some (.copy (bpt r (c0 + 1) (by omega) (by omega)))) ∧
      (c = c0 + 3 → swapRoundSpec c0 nTracks swaps r c hc0 hn =
        some (.add (bpt r (c0 + 2) (by omega) (by omega))
          (bpt (r - 1) (c0 + 2) (by omega) (by omega)) .one .negOne))) ∧
    (r ∉ swaps → (r = 0 ∨ (r - 1) ∉ swaps) →
      swapRoundSpec c0 nTracks swaps r c hc0 hn =
        some (.copy (bpt r (c - 1) (by omega) (by omega)))) := by
  dsimp only [swapRoundSpec]; rw [dite_eq_left ⟨hr, hc.1, hc.2⟩]
  refine ⟨fun htop => ?_, fun htop hpos hbot => ?_, fun htop hno => ?_⟩
  · rw [dite_eq_left htop]
    refine ⟨fun h => ?_, fun h hrt => ?_, fun h => ?_⟩
    · rw [dite_eq_left h]
    · rw [dite_eq_right (by omega), dite_eq_left h, dite_eq_left hrt]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  · rw [dite_eq_right htop, dite_eq_left ⟨hpos, hbot⟩]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [dite_eq_left h]
    · rw [dite_eq_right (by omega), dite_eq_left h]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  · have hnb : ¬ (0 < r ∧ (r - 1) ∈ swaps) := by
      rintro ⟨hpos, hmem⟩; rcases hno with rfl | h
      · omega
      · exact h hmem
    rw [dite_eq_right htop, dite_eq_right hnb]

lemma fork3Spec_col1 (c0 : ℕ) (hc0 : c0 + 9 < 52) (r : ℕ) (hr : r < 4) :
    fork3Spec c0 hc0 r (c0 + 1) =
      if hr3 : r < 3 then some (.copy (bpt r c0 (by omega) (by omega)))
      else some (.copy (bpt 2 c0 (by omega) (by omega))) := by
  dsimp only [fork3Spec]; rw [dite_eq_left ⟨rfl, hr⟩]

lemma fork3Spec_col2 (c0 : ℕ) (hc0 : c0 + 9 < 52) (r : ℕ) (hr : r < 5) :
    fork3Spec c0 hc0 r (c0 + 2) =
      if hr2 : r < 2 then some (.copy (bpt r (c0 + 1) (by omega) (by omega)))
      else some (.copy (bpt (r - 1) (c0 + 1) (by omega) (by omega))) := by
  dsimp only [fork3Spec]; rw [dite_eq_right (by omega), dite_eq_left ⟨rfl, hr⟩]

lemma fork3Spec_col3 (c0 : ℕ) (hc0 : c0 + 9 < 52) (r : ℕ) (hr : r < 6) :
    fork3Spec c0 hc0 r (c0 + 3) =
      if r = 0 then some (.copy (bpt 0 (c0 + 2) (by omega) (by omega)))
      else some (.copy (bpt (r - 1) (c0 + 2) (by omega) (by omega))) := by
  dsimp only [fork3Spec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨rfl, hr⟩]
  split_ifs <;> rfl

lemma fork3Spec_round1 (c0 : ℕ) (hc0 : c0 + 9 < 52) {r c : ℕ}
    (hc : c0 + 3 < c ∧ c ≤ c0 + 6) :
    fork3Spec c0 hc0 r c = swapRoundSpec (c0 + 3) 6 [1, 3] r c (by omega) (by omega) := by
  dsimp only [fork3Spec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 6) 6 [2] (by omega) (by omega) (by omega),
    orElse_none_right']

lemma fork3Spec_round2 (c0 : ℕ) (hc0 : c0 + 9 < 52) {r c : ℕ}
    (hc : c0 + 6 < c ∧ c ≤ c0 + 9) :
    fork3Spec c0 hc0 r c = swapRoundSpec (c0 + 6) 6 [2] r c (by omega) (by omega) := by
  dsimp only [fork3Spec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 3) 6 [1, 3] (by omega) (by omega) (by omega),
    orElse_none_left']

lemma fork3Spec_none_of_not_box (c0 : ℕ) (hc0 : c0 + 9 < 52) {r c : ℕ}
    (h : ¬ (r < 6 ∧ c0 < c ∧ c ≤ c0 + 9)) : fork3Spec c0 hc0 r c = none := by
  dsimp only [fork3Spec, swapRoundSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), orElse_none_left']

lemma fork3Spec_add_weights (c0 : ℕ) (hc0 : c0 + 9 < 52) {r c : ℕ}
    {s1 s2 : Fin (18 * 52)} {w1 w2 : WTag}
    (hf : fork3Spec c0 hc0 r c = some (.add s1 s2 w1 w2)) :
    (w1 = .one ∨ w1 = .negOne) ∧ (w2 = .one ∨ w2 = .negOne) := by
  have hsw : ∀ (d : ℕ) (sw : List ℕ) (hd : d + 3 < 52),
      swapRoundSpec d 6 sw r c hd (by omega) = some (.add s1 s2 w1 w2) →
      (w1 = .one ∨ w1 = .negOne) ∧ (w2 = .one ∨ w2 = .negOne) := by
    intro d sw hd h
    dsimp only [swapRoundSpec] at h
    by_cases hbound : r < 6 ∧ d < c ∧ c ≤ d + 3
    · rw [dite_eq_left hbound] at h
      by_cases htop : r ∈ sw
      · rw [dite_eq_left htop] at h
        by_cases h1 : c = d + 1
        · rw [dite_eq_left h1] at h; cases h
        · rw [dite_eq_right h1] at h
          by_cases h2 : c = d + 2
          · rw [dite_eq_left h2] at h
            by_cases hrt : r + 1 < 18
            · rw [dite_eq_left hrt] at h; cases h; exact ⟨Or.inl rfl, Or.inr rfl⟩
            · rw [dite_eq_right hrt] at h; cases h
          · rw [dite_eq_right h2] at h; cases h
      · rw [dite_eq_right htop] at h
        by_cases hbot : 0 < r ∧ (r - 1) ∈ sw
        · rw [dite_eq_left hbot] at h
          by_cases h1 : c = d + 1
          · rw [dite_eq_left h1] at h; cases h; exact ⟨Or.inl rfl, Or.inl rfl⟩
          · rw [dite_eq_right h1] at h
            by_cases h2 : c = d + 2
            · rw [dite_eq_left h2] at h; cases h
            · rw [dite_eq_right h2] at h; cases h; exact ⟨Or.inl rfl, Or.inr rfl⟩
        · rw [dite_eq_right hbot] at h; cases h
    · rw [dite_eq_right hbound] at h; cases h
  dsimp only [fork3Spec] at hf
  by_cases h1 : c = c0 + 1 ∧ r < 4
  · rw [dite_eq_left h1] at hf
    by_cases hr : r < 3 <;> [rw [dite_eq_left hr] at hf; rw [dite_eq_right hr] at hf] <;> cases hf
  · rw [dite_eq_right h1] at hf
    by_cases h2 : c = c0 + 2 ∧ r < 5
    · rw [dite_eq_left h2] at hf
      by_cases hr : r < 2 <;> [rw [dite_eq_left hr] at hf; rw [dite_eq_right hr] at hf] <;> cases hf
    · rw [dite_eq_right h2] at hf
      by_cases h3 : c = c0 + 3 ∧ r < 6
      · rw [dite_eq_left h3] at hf
        by_cases hr : r = 0 <;>
          [rw [dite_eq_left hr] at hf; rw [dite_eq_right hr] at hf] <;> cases hf
      · rw [dite_eq_right h3] at hf
        cases hs1 : swapRoundSpec (c0 + 3) 6 [1, 3] r c (by omega) (by omega) with
        | none =>
          rw [hs1, orElse_none_left'] at hf
          exact hsw (c0 + 6) [2] (by omega) hf
        | some cs =>
          have : some cs = some (.add s1 s2 w1 w2) := by simpa [hs1] using hf
          rw [this] at hs1; exact hsw (c0 + 3) [1, 3] (by omega) hs1

lemma halfBoxSpec_col0 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r : ℕ) :
    halfBoxSpec c0 hc0 hc0p r c0 =
      if hr1 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 9 ∨ r = 10 ∨ r = 11 then
        some (.copy (bpt r (c0 - 1) (by omega) (by omega)))
      else if hr2 : 5 ≤ r ∧ r ≤ 8 then
        some (.copy (bpt (r + 1) c0 (by omega) (by omega)))
      else none := by
  dsimp only [halfBoxSpec]; rw [dite_eq_left rfl]

lemma halfBoxSpec_col1 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r : ℕ) :
    halfBoxSpec c0 hc0 hc0p r (c0 + 1) =
      if hr : r < 3 then some (.copy (bpt r c0 (by omega) (by omega)))
      else if r = 3 then some (.copy (bpt 2 c0 (by omega) (by omega)))
      else if hr2 : r = 5 ∨ r = 10 ∨ r = 11 then some (.copy (bpt r c0 (by omega) (by omega)))
      else if hr3 : 6 ≤ r ∧ r ≤ 9 then some (.copy (bpt (r + 1) (c0 + 1) (by omega) (by omega)))
      else none := by
  dsimp only [halfBoxSpec]; rw [dite_eq_right (by omega), dite_eq_left rfl]

lemma halfBoxSpec_col2 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r : ℕ) :
    halfBoxSpec c0 hc0 hc0p r (c0 + 2) =
      if hr : r < 2 then some (.copy (bpt r (c0 + 1) (by omega) (by omega)))
      else if hr2 : 2 ≤ r ∧ r ≤ 4 then some (.copy (bpt (r - 1) (c0 + 1) (by omega) (by omega)))
      else if hr3 : (5 ≤ r ∧ r ≤ 7) ∨ r = 11 then
        some (.copy (bpt r (c0 + 1) (by omega) (by omega)))
      else if hr4 : 8 ≤ r ∧ r ≤ 10 then some (.copy (bpt (r + 1) (c0 + 2) (by omega) (by omega)))
      else none := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]

lemma halfBoxSpec_swap1 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) {r c : ℕ}
    (hc : c0 + 2 < c ∧ c ≤ c0 + 5) :
    halfBoxSpec c0 hc0 hc0p r c =
      swapRoundSpec (c0 + 2) 10 [2, 4] r c (by omega) (by omega) := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 5) 10 [1, 3, 5, 7] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 8) 10 [2, 4, 6] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 11) 10 [1, 3, 5, 7] (by omega) (by omega) (by omega),
    orElse_none_right', orElse_none_right', orElse_none_right']

lemma halfBoxSpec_swap2 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) {r c : ℕ}
    (hc : c0 + 5 < c ∧ c ≤ c0 + 8) :
    halfBoxSpec c0 hc0 hc0p r c =
      swapRoundSpec (c0 + 5) 10 [1, 3, 5, 7] r c (by omega) (by omega) := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 2) 10 [2, 4] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 8) 10 [2, 4, 6] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 11) 10 [1, 3, 5, 7] (by omega) (by omega) (by omega),
    orElse_none_left', orElse_none_right', orElse_none_right']

lemma halfBoxSpec_swap3 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) {r c : ℕ}
    (hc : c0 + 8 < c ∧ c ≤ c0 + 11) :
    halfBoxSpec c0 hc0 hc0p r c =
      swapRoundSpec (c0 + 8) 10 [2, 4, 6] r c (by omega) (by omega) := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 2) 10 [2, 4] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 5) 10 [1, 3, 5, 7] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 11) 10 [1, 3, 5, 7] (by omega) (by omega) (by omega),
    orElse_none_left', orElse_none_left', orElse_none_right']

lemma halfBoxSpec_swap4 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) {r c : ℕ}
    (hc : c0 + 11 < c ∧ c ≤ c0 + 14) :
    halfBoxSpec c0 hc0 hc0p r c =
      swapRoundSpec (c0 + 11) 10 [1, 3, 5, 7] r c (by omega) (by omega) := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 2) 10 [2, 4] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 5) 10 [1, 3, 5, 7] (by omega) (by omega) (by omega),
    swapRoundSpec_none_of_not_bounds (c0 + 8) 10 [2, 4, 6] (by omega) (by omega) (by omega),
    orElse_none_left', orElse_none_left', orElse_none_left']

lemma halfBoxSpec_col15 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r : ℕ) :
    halfBoxSpec c0 hc0 hc0p r (c0 + 15) =
      if hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 then
        some (.copy (bpt r (c0 + 14) (by omega) (by omega)))
      else if r = 0 then
        some (.add (bpt 0 (c0 + 14) (by omega) (by omega))
          (bpt 1 (c0 + 15) (by omega) (by omega)) .alpha .beta)
      else if r = 2 then
        some (.mul (bpt 2 (c0 + 14) (by omega) (by omega))
          (bpt 3 (c0 + 15) (by omega) (by omega)))
      else if r = 4 then
        some (.mul (bpt 4 (c0 + 14) (by omega) (by omega))
          (bpt 5 (c0 + 15) (by omega) (by omega)))
      else if r = 6 then
        some (.add (bpt 6 (c0 + 14) (by omega) (by omega))
          (bpt 7 (c0 + 15) (by omega) (by omega)) .alpha .beta)
      else if r = 8 then
        some (.add (bpt 8 (c0 + 14) (by omega) (by omega))
          (bpt 9 (c0 + 15) (by omega) (by omega)) .alpha .beta)
      else none := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left rfl]

lemma halfBoxSpec_col16 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r : ℕ) :
    halfBoxSpec c0 hc0 hc0p r (c0 + 16) =
      if hr : r = 4 ∨ r = 6 ∨ r = 8 then some (.copy (bpt r (c0 + 15) (by omega) (by omega)))
      else if hr2 : r = 3 ∨ r = 1 then some (.copy (bpt (r + 1) (c0 + 16) (by omega) (by omega)))
      else if hr3 : r = 2 ∨ r = 0 then
        some (.add (bpt r (c0 + 15) (by omega) (by omega))
          (bpt (r + 1) (c0 + 16) (by omega) (by omega)) .one .one)
      else none := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]

lemma halfBoxSpec_col17 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r : ℕ) :
    halfBoxSpec c0 hc0 hc0p r (c0 + 17) =
      if hr : r = 0 ∨ r = 6 ∨ r = 8 then some (.copy (bpt r (c0 + 16) (by omega) (by omega)))
      else if hr2 : 1 ≤ r ∧ r ≤ 5 then some (.copy (bpt (r + 1) (c0 + 17) (by omega) (by omega)))
      else none := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left rfl]

lemma halfBoxSpec_col18 (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0) (r : ℕ) :
    halfBoxSpec c0 hc0 hc0p r (c0 + 18) =
      if hr : r = 0 ∨ r = 1 ∨ r = 8 then some (.copy (bpt r (c0 + 17) (by omega) (by omega)))
      else if hr2 : 2 ≤ r ∧ r ≤ 7 then some (.copy (bpt (r + 1) (c0 + 18) (by omega) (by omega)))
      else none := by
  dsimp only [halfBoxSpec]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left rfl]

lemma nInSpec_none_of_not_box {r c : ℕ} (h : ¬ (r ≤ 2 ∧ 19 ≤ c ∧ c ≤ 21)) :
    nInSpec r c = none := by
  dsimp only [nInSpec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma outTailSpec_of_fork3 {r c : ℕ} {cs : CellSpec} (h : fork3Spec 40 (by omega) r c = some cs) :
    outTailSpec r c = some cs := by
  dsimp only [outTailSpec]; rw [h]; rfl

lemma outTailSpec_col49 {r : ℕ} (hr : 6 ≤ r ∧ r ≤ 15) :
    outTailSpec r 49 = some (.copy (bpt (r - 1) 49 (by omega) (by omega))) := by
  dsimp only [outTailSpec]
  rw [fork3Spec_none_of_not_box 40 (by omega) (by omega), orElse_none_left',
    dite_eq_right (by omega), dite_eq_left (by omega)]

lemma outTailSpec_row15 {c : ℕ} (hc : 30 ≤ c ∧ c ≤ 48) :
    outTailSpec 15 c = some (.copy (bpt 15 (c + 1) (by omega) (by omega))) := by
  dsimp only [outTailSpec]
  rw [fork3Spec_none_of_not_box 40 (by omega) (by omega), orElse_none_left',
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

lemma outTailSpec_col50 {r : ℕ} (hr : 5 ≤ r ∧ r ≤ 16) :
    outTailSpec r 50 = some (.copy (bpt (r - 1) 50 (by omega) (by omega))) := by
  dsimp only [outTailSpec]
  rw [fork3Spec_none_of_not_box 40 (by omega) (by omega), orElse_none_left',
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]

lemma outTailSpec_row16 {c : ℕ} (hc : 31 ≤ c ∧ c ≤ 49) :
    outTailSpec 16 c = some (.copy (bpt 16 (c + 1) (by omega) (by omega))) := by
  dsimp only [outTailSpec]
  rw [fork3Spec_none_of_not_box 40 (by omega) (by omega), orElse_none_left',
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]

private lemma outTailSpec_after_row16 {r c : ℕ}
    (hfk : ¬ (r < 6 ∧ 40 < c ∧ c ≤ 49))
    (h1 : ¬ (r ≤ 2 ∧ (c = 50 ∨ c = 51))) (h2 : ¬ (6 ≤ r ∧ r ≤ 15 ∧ c = 49))
    (h3 : ¬ (r = 15 ∧ 30 ≤ c ∧ c ≤ 48)) (h4 : ¬ ((r = 16 ∨ r = 17) ∧ c = 30))
    (h5 : ¬ (r = 4 ∧ c = 50)) (h6 : ¬ (5 ≤ r ∧ r ≤ 16 ∧ c = 50))
    (h7 : ¬ (r = 16 ∧ 31 ≤ c ∧ c ≤ 49)) (h8 : ¬ (r = 17 ∧ c = 31))
    (h9 : ¬ (r = 3 ∧ (c = 50 ∨ c = 51))) :
    outTailSpec r c =
      if h10 : 4 ≤ r ∧ r ≤ 17 ∧ c = 51 then
        some (.copy (bpt (r - 1) 51 (by omega) (by omega)))
      else if h11 : r = 17 ∧ 32 ≤ c ∧ c ≤ 50 then
        some (.copy (bpt 17 (c + 1) (by omega) (by omega)))
      else none := by
  dsimp only [outTailSpec]
  rw [fork3Spec_none_of_not_box 40 (by omega) hfk, orElse_none_left',
    dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
    ite_eq_right h5, dite_eq_right h6, dite_eq_right h7, ite_eq_right h8, dite_eq_right h9]

lemma outTailSpec_col51 {r : ℕ} (hr : 4 ≤ r ∧ r ≤ 17) :
    outTailSpec r 51 = some (.copy (bpt (r - 1) 51 (by omega) (by omega))) := by
  rw [outTailSpec_after_row16 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega), dite_eq_left (by omega)]

lemma outTailSpec_row17 {c : ℕ} (hc : 32 ≤ c ∧ c ≤ 50) :
    outTailSpec 17 c = some (.copy (bpt 17 (c + 1) (by omega) (by omega))) := by
  rw [outTailSpec_after_row16 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]

lemma outTailSpec_none_of_left {r c : ℕ} (h : c ≤ 21 ∨ (c ≤ 40 ∧ r ≤ 11)) :
    outTailSpec r c = none := by
  rw [outTailSpec_after_row16 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega)]

lemma wInASpec_col0 {r : ℕ} (hr : 9 ≤ r ∧ r ≤ 14) :
    wInASpec r 0 = some (.copy (bpt (r + 1) 0 (by omega) (by omega))) := by
  dsimp only [wInASpec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left (by omega)]

lemma wInASpec_row9 {c : ℕ} (hc : 1 ≤ c ∧ c ≤ 21) :
    wInASpec 9 c = some (.copy (bpt 9 (c - 1) (by omega) (by omega))) := by
  dsimp only [wInASpec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]

lemma wInASpec_col1 {r : ℕ} (hr : 10 ≤ r ∧ r ≤ 15) :
    wInASpec r 1 = some (.copy (bpt (r + 1) 1 (by omega) (by omega))) := by
  dsimp only [wInASpec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left (by omega)]

lemma wInASpec_row10 {c : ℕ} (hc : 2 ≤ c ∧ c ≤ 21) :
    wInASpec 10 c = some (.copy (bpt 10 (c - 1) (by omega) (by omega))) := by
  dsimp only [wInASpec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]

lemma wInASpec_col2 {r : ℕ} (hr : 11 ≤ r ∧ r ≤ 16) :
    wInASpec r 2 = some (.copy (bpt (r + 1) 2 (by omega) (by omega))) := by
  dsimp only [wInASpec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]

lemma wInASpec_row11 {c : ℕ} (hc : 3 ≤ c ∧ c ≤ 21) :
    wInASpec 11 c = some (.copy (bpt 11 (c - 1) (by omega) (by omega))) := by
  dsimp only [wInASpec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]

lemma nSplitSpec_of_fork3 {r c : ℕ} {cs : CellSpec} (hr : r ≤ 8) (hc : 19 ≤ c ∧ c ≤ 32)
    (hn : nInSpec r c = none) (hf : fork3Spec 21 (by omega) r c = some cs) :
    nSplitSpec r c = some cs := by
  dsimp only [nSplitSpec]; rw [dite_eq_left ⟨hr, hc.1, hc.2⟩, hn, orElse_none_left', hf]; rfl

lemma nSplitSpec_row6 {c : ℕ} (hc : 19 ≤ c ∧ c ≤ 29) :
    nSplitSpec 6 c = some (.copy (bpt 6 (c + 1) (by omega) (by omega))) := by
  dsimp only [nSplitSpec]
  rw [dite_eq_left (by omega), nInSpec_none_of_not_box (by omega), orElse_none_left',
    fork3Spec_none_of_not_box 21 (by omega) (by omega), orElse_none_left',
    dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]

lemma nSplitSpec_row7 {c : ℕ} (hc : 19 ≤ c ∧ c ≤ 30) :
    nSplitSpec 7 c = some (.copy (bpt 7 (c + 1) (by omega) (by omega))) := by
  dsimp only [nSplitSpec]
  rw [dite_eq_left (by omega), nInSpec_none_of_not_box (by omega), orElse_none_left',
    fork3Spec_none_of_not_box 21 (by omega) (by omega), orElse_none_left',
    dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

lemma nSplitSpec_row8 {c : ℕ} (hc : 19 ≤ c ∧ c ≤ 31) :
    nSplitSpec 8 c = some (.copy (bpt 8 (c + 1) (by omega) (by omega))) := by
  dsimp only [nSplitSpec]
  rw [dite_eq_left (by omega), nInSpec_none_of_not_box (by omega), orElse_none_left',
    fork3Spec_none_of_not_box 21 (by omega) (by omega), orElse_none_left',
    dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

lemma bpA_of_col_le {r c : ℕ} (hr : r < 18) (hc : c ≤ 21) :
    bpA (bpt r c hr (by omega)) = (nInSpec r c <|> wInASpec r c).getD .empty := by
  dsimp only [bpA]; rw [bpt_row, bpt_col, ite_eq_left hc]

lemma bpA_of_mid {r c : ℕ} (hr : r ≤ 11) (hc : 22 ≤ c ∧ c ≤ 40) :
    bpA (bpt r c (by omega) (by omega)) =
      (halfBoxSpec 22 (by omega) (by omega) r c).getD .empty := by
  dsimp only [bpA]; rw [bpt_row, bpt_col, ite_eq_right (by omega), ite_eq_left ⟨hc.2, hr⟩]

lemma bpA_of_tail {r c : ℕ} (hr : r < 18) (hc : c < 52)
    (h1 : ¬ c ≤ 21) (h2 : ¬ (c ≤ 40 ∧ r ≤ 11)) :
    bpA (bpt r c hr hc) = (outTailSpec r c).getD .empty := by
  dsimp only [bpA]; rw [bpt_row, bpt_col, ite_eq_right h1, ite_eq_right h2]

lemma bpB_of_right {r c : ℕ} (hr : r < 18) (hc : 33 ≤ c ∧ c < 52) :
    bpB (bpt r c hr hc.2) = (halfBoxSpec 33 (by omega) (by omega) r c).getD .empty := by
  dsimp only [bpB]; rw [bpt_row, bpt_col, ite_eq_left hc.1]

lemma bpB_of_left {r c : ℕ} (hr : r < 18) (hc : 33 ≤ c ∧ c < 52) :
    bpB (rot180Pt (bpt r c hr hc.2)) =
      ((halfBoxSpec 33 (by omega) (by omega) r c).map CellSpec.rot180).getD .empty := by
  rw [rot180Pt_bpt]
  dsimp only [bpB]
  rw [bpt_row, bpt_col, ite_eq_right (by omega), ite_eq_left (by omega)]
  have h1 : 17 - (17 - r) = r := by omega
  have h2 : 51 - (51 - c) = c := by omega
  rw [h1, h2]

lemma bpB_of_north {r c : ℕ} (hr : r ≤ 8) (hc : 19 ≤ c ∧ c ≤ 32) :
    bpB (bpt r c (by omega) (by omega)) = (nSplitSpec r c).getD .empty := by
  dsimp only [bpB]
  rw [bpt_row, bpt_col, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]

lemma bpB_of_south {r c : ℕ} (hr : r ≤ 8) (hc : 19 ≤ c ∧ c ≤ 32) :
    bpB (rot180Pt (bpt r c (by omega) (by omega))) =
      ((nSplitSpec r c).map CellSpec.rot180).getD .empty := by
  rw [rot180Pt_bpt]
  dsimp only [bpB]
  rw [bpt_row, bpt_col, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have h1 : 17 - (17 - r) = r := by omega
  have h2 : 51 - (51 - c) = c := by omega
  rw [h1, h2]

lemma bpL_of_ne (isX isY : Bool) {r c : ℕ} (hr : r < 18) (hc : c < 52)
    (h1 : ¬ (r = 2 ∧ c = 40)) (h2 : ¬ (r = 1 ∧ c = 40)) :
    bpL isX isY (bpt r c hr hc) = (outTailSpec r c).getD .empty := by
  dsimp only [bpL]; rw [bpt_row, bpt_col, ite_eq_right h1, ite_eq_right h2]

end PlanarBilinearBox

end Papers.arxiv_2509_11322
