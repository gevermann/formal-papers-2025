module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.AIPWarmup
public import Papers.arxiv_2504_04639.SuperGridCoords
public import Papers.arxiv_2504_04639.SourcesHardnessSuperGrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.2.1 (Base): AIP Super-Grid Interpretation, Stability, and Block Specification

This module formalizes Section 6.2.1 of Larrauri (`arXiv:2504.04639`, `main.tex:1362-1540`):

- `aipSuperInterp`: 4-ary super-grid interpretation `I` over `M_AIP` with `Γ^+ ≅ S_I`
  (`aipSuperGlobalIso`).
- `aipSuperDesc`: finite description `D = {D_1, D_<}` with arities `≤ 3`, and
  `aipSuperInterp_isDescStable` (**Claim 1**, `main.tex:1413`).
- `aipSuperBlockSpec`, `aipSuperPatternInst`, `aipSuperPattern`: 5-ary polynomial-time pattern
  for `aipSuperInterp` over `M_AIP` using the binary climb `superGridClimbTags`.
- `tfnpHard_sPCSP_aip` (**Theorem `th:AIP_main` (1)**, `main.tex:471-472, 1498-1537`):
  `TFNP`-hardness of `sPCSP_AIP(K_4^5, B)` over finite templates solved by `AIP`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section AIPSuperGrid

/-- Construct `(a, b, c, 1 - a - b - c) ∈ M_AIP(4)`. -/
@[expose] def aipElem4 (a b c : ℤ) : AIPElem 4 where
  val := ![a, b, c, 1 - a - b - c]
  sum_eq := by
    change ∑ i : Fin 4, ![a, b, c, 1 - a - b - c] i = 1
    rw [Fin.sum_univ_four]; dsimp; ring

/-- Construct `(a, b, c, d, 1 - a - b - c - d) ∈ M_AIP(5)`. -/
@[expose] def aipElem5E (a b c d : ℤ) : AIPElem 5 where
  val := ![a, b, c, d, 1 - a - b - c - d]
  sum_eq := by
    change ∑ i : Fin 5, ![a, b, c, d, 1 - a - b - c - d] i = 1
    rw [Fin.sum_univ_five]; dsimp; ring

/-- Extensionality for `AIPElem 4` via its first three coordinates. -/
theorem aipElem4_eq_of_coords {x y : AIPElem 4}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2) : x = y := by
  apply AIPElem.ext; funext k
  have hsx := aip_sum_4 x; have hsy := aip_sum_4 y
  fin_cases k <;> [exact h0; exact h1; exact h2; (change x.val 3 = y.val 3; linarith)]

/-- Super-grid interpretation `I` over `M_AIP` (`main.tex:1377-1395`).
Note: `O^I = {(1, 1, 1, -2)}` (correcting the `-4` sum typo in `main.tex:1382`, since
`1 + 1 + 1 + (-2) = 1`). -/
@[expose] def aipSuperInterp : Interpretation superGridSig aipMinion where
  dom := ⟨4, {f | 0 < f.val 0 ∧ 0 < f.val 1 ∧ 0 < f.val 2}⟩
  rel
    | .O => ⟨4, {f | f.val 0 = 1 ∧ f.val 1 = 1 ∧ f.val 2 = 1}⟩
    | .E1 => ⟨5, {g | g.val 3 = 1}⟩
    | .E2 => ⟨5, {g | g.val 3 = 1}⟩
    | .E3 => ⟨5, {g | g.val 3 = 1}⟩
    | .Ebb1 => ⟨5, {g | g.val 3 = g.val 0}⟩
    | .Ebb2 => ⟨5, {g | g.val 3 = g.val 1}⟩
    | .Ebb3 => ⟨5, {g | g.val 3 = g.val 2}⟩
  proj
    | .O, _ => id
    | .E1, i => if i.val = 0 then ![0, 1, 2, 3, 3] else ![0, 1, 2, 0, 3]
    | .E2, i => if i.val = 0 then ![0, 1, 2, 3, 3] else ![0, 1, 2, 1, 3]
    | .E3, i => if i.val = 0 then ![0, 1, 2, 3, 3] else ![0, 1, 2, 2, 3]
    | .Ebb1, i => if i.val = 0 then ![0, 1, 2, 3, 3] else ![0, 1, 2, 0, 3]
    | .Ebb2, i => if i.val = 0 then ![0, 1, 2, 3, 3] else ![0, 1, 2, 1, 3]
    | .Ebb3, i => if i.val = 0 then ![0, 1, 2, 3, 3] else ![0, 1, 2, 2, 3]

/-- Finite description `D = {D_1, D_<}` over `M_AIP` (`main.tex:1404-1406`). -/
@[expose] def aipSuperDesc : Description aipMinion where
  Idx := Fin 2
  prop
    | ⟨0, _⟩ => ⟨2, {f | f.val 0 = 1}⟩
    | ⟨1, _⟩ => ⟨3, {f | f.val 0 < f.val 1}⟩

/-- `aipSuperDesc` is finite. -/
theorem aipSuperDesc_isFinite : aipSuperDesc.IsFinite := inferInstanceAs (Finite (Fin 2))

private def projPos3 {n : ℕ+} (i : Fin n) : Fin n → Fin (3 : ℕ+) :=
  fun j => if j = i then 1 else 2

private theorem aip_minor_projPos3 {n : ℕ+} (f : AIPElem n) (i : Fin n) :
    (aipMinion.minor f (projPos3 i)).val 0 = 0 ∧
    (aipMinion.minor f (projPos3 i)).val 1 = f.val i := by
  have h0 : Finset.univ.filter (fun j : Fin n => projPos3 i j = 0) = ∅ := by
    ext j; rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, projPos3]
    split_ifs <;> decide
  have h1 : Finset.univ.filter (fun j : Fin n => projPos3 i j = 1) = {i} := by
    ext j; rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, projPos3]
    split_ifs with hj
    · exact ⟨fun _ => hj, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (hj h).elim⟩
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_empty],
         by rw [aipMinion_minor_val, h1, Finset.sum_singleton]⟩

/-- Pair-coordinate projection `Fin n → Fin (3 : ℕ+)`. -/
@[expose] def projPair3 {n : ℕ+} (i j : Fin n) : Fin n → Fin (3 : ℕ+) :=
  fun k => if k = i then 0 else if k = j then 1 else 2

/-- Coordinates `0, 1` of `aipMinion.minor f (projPair3 i j)`. -/
theorem aip_minor_projPair3 {n : ℕ+} (f : AIPElem n) {i j : Fin n} (hij : i ≠ j) :
    (aipMinion.minor f (projPair3 i j)).val 0 = f.val i ∧
    (aipMinion.minor f (projPair3 i j)).val 1 = f.val j := by
  have h0 : Finset.univ.filter (fun k : Fin n => projPair3 i j k = 0) = {i} := by
    ext k; rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, projPair3]
    split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (h1 h).elim⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (h1 h).elim⟩
  have h1 : Finset.univ.filter (fun k : Fin n => projPair3 i j k = 1) = {j} := by
    ext k; rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, projPair3]
    split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h => (hij (h1.symm.trans h)).elim⟩
    · exact ⟨fun _ => h2, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (h2 h).elim⟩
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h1, Finset.sum_singleton]⟩

private theorem descEquiv_aipSuper_facts {n : ℕ+} {f g : AIPElem n}
    (h : descEquiv aipSuperDesc f g) :
    (∀ i : Fin n, f.val i = 1 ↔ g.val i = 1) ∧
    (∀ i : Fin n, 0 < f.val i ↔ 0 < g.val i) ∧
    (∀ i j : Fin n, i ≠ j → (f.val i < f.val j ↔ g.val i < g.val j)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have h0 := h ⟨0, by decide⟩ (projCoord2 i)
    change (aipMinion.minor f (projCoord2 i)).val 0 = 1 ↔
      (aipMinion.minor g (projCoord2 i)).val 0 = 1 at h0
    rwa [aip_minor_projCoord2_val0, aip_minor_projCoord2_val0] at h0
  · have h1 := h ⟨1, by decide⟩ (projPos3 i)
    change (aipMinion.minor f (projPos3 i)).val 0 < (aipMinion.minor f (projPos3 i)).val 1 ↔
      (aipMinion.minor g (projPos3 i)).val 0 < (aipMinion.minor g (projPos3 i)).val 1 at h1
    rwa [(aip_minor_projPos3 f i).1, (aip_minor_projPos3 f i).2,
      (aip_minor_projPos3 g i).1, (aip_minor_projPos3 g i).2] at h1
  · have h1 := h ⟨1, by decide⟩ (projPair3 i j)
    change (aipMinion.minor f (projPair3 i j)).val 0 < (aipMinion.minor f (projPair3 i j)).val 1 ↔
      (aipMinion.minor g (projPair3 i j)).val 0 < (aipMinion.minor g (projPair3 i j)).val 1 at h1
    rwa [(aip_minor_projPair3 f hij).1, (aip_minor_projPair3 f hij).2,
      (aip_minor_projPair3 g hij).1, (aip_minor_projPair3 g hij).2] at h1

/-- **Claim 1 (`main.tex:1413`)**: `aipSuperInterp` is `aipSuperDesc`-stable. -/
theorem aipSuperInterp_isDescStable : aipSuperInterp.IsDescStable aipSuperDesc := by
  refine ⟨fun hfg hf => ?_, fun R f g hfg hf => ?_⟩
  · have h := (descEquiv_aipSuper_facts hfg).2.1
    exact ⟨(h 0).mp hf.1, (h 1).mp hf.2.1, (h 2).mp hf.2.2⟩
  · have h := descEquiv_aipSuper_facts hfg
    cases R with
    | O => exact ⟨(h.1 0).mp hf.1, (h.1 1).mp hf.2.1, (h.1 2).mp hf.2.2⟩
    | E1 => exact (h.1 3).mp hf
    | E2 => exact (h.1 3).mp hf
    | E3 => exact (h.1 3).mp hf
    | Ebb1 =>
      have h1 := h.2.2 3 0 (by decide); have h2 := h.2.2 0 3 (by decide)
      have hfeq : f.val 3 = f.val 0 := hf; change g.val 3 = g.val 0; omega
    | Ebb2 =>
      have h1 := h.2.2 3 1 (by decide); have h2 := h.2.2 1 3 (by decide)
      have hfeq : f.val 3 = f.val 1 := hf; change g.val 3 = g.val 1; omega
    | Ebb3 =>
      have h1 := h.2.2 3 2 (by decide); have h2 := h.2.2 2 3 (by decide)
      have hfeq : f.val 3 = f.val 2 := hf; change g.val 3 = g.val 2; omega

/-- Base projection `Fin 5 → Fin 4` for the AIP super-grid interpretation. -/
@[expose] def sgMapBase : Fin (5 : ℕ+) → Fin (4 : ℕ+) := ![0, 1, 2, 3, 3]
/-- Coordinate-0 increment projection `Fin 5 → Fin 4`. -/
@[expose] def sgMapAdd0 : Fin (5 : ℕ+) → Fin (4 : ℕ+) := ![0, 1, 2, 0, 3]
/-- Coordinate-1 increment projection `Fin 5 → Fin 4`. -/
@[expose] def sgMapAdd1 : Fin (5 : ℕ+) → Fin (4 : ℕ+) := ![0, 1, 2, 1, 3]
/-- Coordinate-2 increment projection `Fin 5 → Fin 4`. -/
@[expose] def sgMapAdd2 : Fin (5 : ℕ+) → Fin (4 : ℕ+) := ![0, 1, 2, 2, 3]

/-- Coordinate values of `aipMinion.minor g sgMapBase`. -/
theorem aipSuper_minor_base (g : AIPElem 5) :
    (aipMinion.minor g sgMapBase).val 0 = g.val 0 ∧
    (aipMinion.minor g sgMapBase).val 1 = g.val 1 ∧
    (aipMinion.minor g sgMapBase).val 2 = g.val 2 := by
  have h0 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapBase j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapBase j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapBase j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val]
            rw [h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val]
            rw [h1, Finset.sum_singleton],
         by rw [aipMinion_minor_val]
            rw [h2, Finset.sum_singleton]⟩

/-- Coordinate values of `aipMinion.minor g sgMapAdd0`. -/
theorem aipSuper_minor_add0 (g : AIPElem 5) :
    (aipMinion.minor g sgMapAdd0).val 0 = g.val 0 + g.val 3 ∧
    (aipMinion.minor g sgMapAdd0).val 1 = g.val 1 ∧
    (aipMinion.minor g sgMapAdd0).val 2 = g.val 2 := by
  have h0 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd0 j = 0) = {0, 3} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd0 j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd0 j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val]
            rw [h0, Finset.sum_pair (by decide)],
         by rw [aipMinion_minor_val]
            rw [h1, Finset.sum_singleton],
         by rw [aipMinion_minor_val]
            rw [h2, Finset.sum_singleton]⟩

/-- Coordinate values of `aipMinion.minor g sgMapAdd1`. -/
theorem aipSuper_minor_add1 (g : AIPElem 5) :
    (aipMinion.minor g sgMapAdd1).val 0 = g.val 0 ∧
    (aipMinion.minor g sgMapAdd1).val 1 = g.val 1 + g.val 3 ∧
    (aipMinion.minor g sgMapAdd1).val 2 = g.val 2 := by
  have h0 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd1 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd1 j = 1) = {1, 3} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd1 j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val]
            rw [h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val]
            rw [h1, Finset.sum_pair (by decide)],
         by rw [aipMinion_minor_val]
            rw [h2, Finset.sum_singleton]⟩

/-- Coordinate values of `aipMinion.minor g sgMapAdd2`. -/
theorem aipSuper_minor_add2 (g : AIPElem 5) :
    (aipMinion.minor g sgMapAdd2).val 0 = g.val 0 ∧
    (aipMinion.minor g sgMapAdd2).val 1 = g.val 1 ∧
    (aipMinion.minor g sgMapAdd2).val 2 = g.val 2 + g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd2 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd2 j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (5 : ℕ+) => sgMapAdd2 j = 2) = {2, 3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val]
            rw [h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val]
            rw [h1, Finset.sum_singleton],
         by rw [aipMinion_minor_val]
            rw [h2, Finset.sum_pair (by decide)]⟩

/-- Global structure isomorphism `Γ^+ ≅ S_I` for the AIP super-grid interpretation
(`main.tex:1400`). -/
def aipSuperGlobalIso : RelIso superGridStruct (globalStruct aipSuperInterp) where
  toEquiv :=
    { toFun := fun p => ⟨aipElem4 p.fst.val p.snd.val p.thd.val,
        ⟨Int.natCast_pos.mpr p.fst.pos, Int.natCast_pos.mpr p.snd.pos,
         Int.natCast_pos.mpr p.thd.pos⟩⟩
      invFun := fun x =>
        ⟨⟨(x.val.val 0).toNat, by have h0 : 0 < x.val.val 0 := x.2.1; omega⟩,
         ⟨(x.val.val 1).toNat, by have h1 : 0 < x.val.val 1 := x.2.2.1; omega⟩,
         ⟨(x.val.val 2).toNat, by have h2 : 0 < x.val.val 2 := x.2.2.2; omega⟩⟩
      left_inv := fun p => SuperGridPt.ext
        (PNat.eq (by change (p.fst.val : ℤ).toNat = p.fst.val; omega))
        (PNat.eq (by change (p.snd.val : ℤ).toNat = p.snd.val; omega))
        (PNat.eq (by change (p.thd.val : ℤ).toNat = p.thd.val; omega))
      right_inv := fun x => Subtype.ext (aipElem4_eq_of_coords
        (by change ((x.val.val 0).toNat : ℤ) = x.val.val 0; have h0 : 0 < x.val.val 0 :=
          x.2.1; omega)
        (by change ((x.val.val 1).toNat : ℤ) = x.val.val 1; have h1 : 0 < x.val.val 1 :=
          x.2.2.1; omega)
        (by change ((x.val.val 2).toNat : ℤ) = x.val.val 2; have h2 : 0 < x.val.val 2 :=
          x.2.2.2; omega)) }
  map_rel_iff R t := by
    have hBaseEq : ∀ (g : AIPElem 5) (p : SuperGridPt),
        aipElem4 p.fst.val p.snd.val p.thd.val = aipMinion.minor g sgMapBase →
        (p.fst.val : ℤ) = g.val 0 ∧ (p.snd.val : ℤ) = g.val 1 ∧ (p.thd.val : ℤ) = g.val 2 :=
      fun g p h => by
        have mb := aipSuper_minor_base g
        exact ⟨(congrArg (fun x : AIPElem 4 => x.val 0) h).trans mb.1,
          (congrArg (fun x : AIPElem 4 => x.val 1) h).trans mb.2.1,
          (congrArg (fun x : AIPElem 4 => x.val 2) h).trans mb.2.2⟩
    cases R with
    | O =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        have h0 := hgt 0; erw [aipMinion.minor_id] at h0
        have c0 := congrArg (fun x : AIPElem 4 => x.val 0) h0
        have c1 := congrArg (fun x : AIPElem 4 => x.val 1) h0
        have c2 := congrArg (fun x : AIPElem 4 => x.val 2) h0
        have hg0 : g.val 0 = 1 := hg.1; have hg1 : g.val 1 = 1 := hg.2.1
        have hg2 : g.val 2 = 1 := hg.2.2
        change ((t 0).fst.val : ℤ) = g.val 0 at c0
        change ((t 0).snd.val : ℤ) = g.val 1 at c1
        change ((t 0).thd.val : ℤ) = g.val 2 at c2
        exact SuperGridPt.ext
          (PNat.eq (by change (t 0).fst.val = 1; omega))
          (PNat.eq (by change (t 0).snd.val = 1; omega))
          (PNat.eq (by change (t 0).thd.val = 1; omega))
      · intro ht
        have h0 : t 0 = ⟨1, 1, 1⟩ := ht
        refine ⟨aipElem4 1 1 1, ⟨rfl, rfl, rfl⟩, fun i => ?_⟩
        fin_cases i; erw [aipMinion.minor_id]
        exact aipElem4_eq_of_coords
          (by change ((t 0).fst.val : ℤ) = 1; rw [h0]; rfl)
          (by change ((t 0).snd.val : ℤ) = 1; rw [h0]; rfl)
          (by change ((t 0).thd.val : ℤ) = 1; rw [h0]; rfl)
    | E1 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        obtain ⟨h0a, h0b, h0c⟩ := hBaseEq g (t 0) (hgt 0); have ma := aipSuper_minor_add0 g
        have a1 := (congrArg (fun x : AIPElem 4 => x.val 0) (hgt 1)).trans ma.1
        have b1 := (congrArg (fun x : AIPElem 4 => x.val 1) (hgt 1)).trans ma.2.1
        have c1 := (congrArg (fun x : AIPElem 4 => x.val 2) (hgt 1)).trans ma.2.2
        change ((t 1).fst.val : ℤ) = g.val 0 + g.val 3 at a1
        change ((t 1).snd.val : ℤ) = g.val 1 at b1
        change ((t 1).thd.val : ℤ) = g.val 2 at c1
        have hg3 : g.val 3 = 1 := hg
        refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq ?_) (PNat.eq ?_)
        · change (t 1).fst.val = ((t 0).fst + 1 : ℕ+).val
          rw [PNat.add_coe, PNat.val_ofNat]
          exact Int.natCast_inj.mp (by push_cast; erw [a1, hg3, ← h0a])
        · exact Int.ofNat.inj (b1.trans h0b.symm)
        · exact Int.ofNat.inj (c1.trans h0c.symm)
      · intro ht
        have ht1 : t 1 = ⟨(t 0).fst + 1, (t 0).snd, (t 0).thd⟩ := ht
        refine ⟨aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1, rfl, fun i => ?_⟩
        fin_cases i
        · have m := aipSuper_minor_base (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1)
          exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm
        · have m := aipSuper_minor_add0 (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1)
          exact aipElem4_eq_of_coords
            (by erw [m.1]; change ((t 1).fst.val : ℤ) = ((t 0).fst.val : ℤ) + 1
                rw [ht1]; simp [PNat.add_coe])
            (by erw [m.2.1]; change ((t 1).snd.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.2]; change ((t 1).thd.val : ℤ) = _; rw [ht1]; rfl)
    | E2 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        obtain ⟨h0a, h0b, h0c⟩ := hBaseEq g (t 0) (hgt 0); have ma := aipSuper_minor_add1 g
        have a1 := (congrArg (fun x : AIPElem 4 => x.val 0) (hgt 1)).trans ma.1
        have b1 := (congrArg (fun x : AIPElem 4 => x.val 1) (hgt 1)).trans ma.2.1
        have c1 := (congrArg (fun x : AIPElem 4 => x.val 2) (hgt 1)).trans ma.2.2
        change ((t 1).fst.val : ℤ) = g.val 0 at a1
        change ((t 1).snd.val : ℤ) = g.val 1 + g.val 3 at b1
        change ((t 1).thd.val : ℤ) = g.val 2 at c1
        have hg3 : g.val 3 = 1 := hg
        refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq ?_) (PNat.eq ?_)
        · exact Int.ofNat.inj (a1.trans h0a.symm)
        · change (t 1).snd.val = ((t 0).snd + 1 : ℕ+).val
          rw [PNat.add_coe, PNat.val_ofNat]
          exact Int.natCast_inj.mp (by push_cast; erw [b1, hg3, ← h0b])
        · exact Int.ofNat.inj (c1.trans h0c.symm)
      · intro ht
        have ht1 : t 1 = ⟨(t 0).fst, (t 0).snd + 1, (t 0).thd⟩ := ht
        refine ⟨aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1, rfl, fun i => ?_⟩
        fin_cases i
        · have m := aipSuper_minor_base (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1)
          exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm
        · have m := aipSuper_minor_add1 (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1)
          exact aipElem4_eq_of_coords
            (by erw [m.1]; change ((t 1).fst.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.1]; change ((t 1).snd.val : ℤ) = ((t 0).snd.val : ℤ) + 1
                rw [ht1]; simp [PNat.add_coe])
            (by erw [m.2.2]; change ((t 1).thd.val : ℤ) = _; rw [ht1]; rfl)
    | E3 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        obtain ⟨h0a, h0b, h0c⟩ := hBaseEq g (t 0) (hgt 0); have ma := aipSuper_minor_add2 g
        have a1 := (congrArg (fun x : AIPElem 4 => x.val 0) (hgt 1)).trans ma.1
        have b1 := (congrArg (fun x : AIPElem 4 => x.val 1) (hgt 1)).trans ma.2.1
        have c1 := (congrArg (fun x : AIPElem 4 => x.val 2) (hgt 1)).trans ma.2.2
        change ((t 1).fst.val : ℤ) = g.val 0 at a1
        change ((t 1).snd.val : ℤ) = g.val 1 at b1
        change ((t 1).thd.val : ℤ) = g.val 2 + g.val 3 at c1
        have hg3 : g.val 3 = 1 := hg
        refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq ?_) (PNat.eq ?_)
        · exact Int.ofNat.inj (a1.trans h0a.symm)
        · exact Int.ofNat.inj (b1.trans h0b.symm)
        · change (t 1).thd.val = ((t 0).thd + 1 : ℕ+).val
          rw [PNat.add_coe, PNat.val_ofNat]
          exact Int.natCast_inj.mp (by push_cast; erw [c1, hg3, ← h0c])
      · intro ht
        have ht1 : t 1 = ⟨(t 0).fst, (t 0).snd, (t 0).thd + 1⟩ := ht
        refine ⟨aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1, rfl, fun i => ?_⟩
        fin_cases i
        · have m := aipSuper_minor_base (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1)
          exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm
        · have m := aipSuper_minor_add2 (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val 1)
          exact aipElem4_eq_of_coords
            (by erw [m.1]; change ((t 1).fst.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.1]; change ((t 1).snd.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.2]; change ((t 1).thd.val : ℤ) = ((t 0).thd.val : ℤ) + 1
                rw [ht1]; simp [PNat.add_coe])
    | Ebb1 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        obtain ⟨h0a, h0b, h0c⟩ := hBaseEq g (t 0) (hgt 0); have ma := aipSuper_minor_add0 g
        have a1 := (congrArg (fun x : AIPElem 4 => x.val 0) (hgt 1)).trans ma.1
        have b1 := (congrArg (fun x : AIPElem 4 => x.val 1) (hgt 1)).trans ma.2.1
        have c1 := (congrArg (fun x : AIPElem 4 => x.val 2) (hgt 1)).trans ma.2.2
        change ((t 1).fst.val : ℤ) = g.val 0 + g.val 3 at a1
        change ((t 1).snd.val : ℤ) = g.val 1 at b1
        change ((t 1).thd.val : ℤ) = g.val 2 at c1
        have hg3 : g.val 3 = g.val 0 := hg
        refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq ?_) (PNat.eq ?_)
        · change (t 1).fst.val = (2 * (t 0).fst : ℕ+).val
          rw [PNat.mul_coe, PNat.val_ofNat]
          exact Int.natCast_inj.mp (by push_cast; erw [a1, hg3, ← h0a]; ring)
        · exact Int.ofNat.inj (b1.trans h0b.symm)
        · exact Int.ofNat.inj (c1.trans h0c.symm)
      · intro ht
        have ht1 : t 1 = ⟨2 * (t 0).fst, (t 0).snd, (t 0).thd⟩ := ht
        refine ⟨aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).fst.val, rfl, fun i => ?_⟩
        fin_cases i
        · have m := aipSuper_minor_base
            (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).fst.val)
          exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm
        · have m := aipSuper_minor_add0
            (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).fst.val)
          exact aipElem4_eq_of_coords
            (by erw [m.1]; change ((t 1).fst.val : ℤ) = ((t 0).fst.val : ℤ) + ((t 0).fst.val : ℤ)
                rw [ht1]; simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring)
            (by erw [m.2.1]; change ((t 1).snd.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.2]; change ((t 1).thd.val : ℤ) = _; rw [ht1]; rfl)
    | Ebb2 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        obtain ⟨h0a, h0b, h0c⟩ := hBaseEq g (t 0) (hgt 0); have ma := aipSuper_minor_add1 g
        have a1 := (congrArg (fun x : AIPElem 4 => x.val 0) (hgt 1)).trans ma.1
        have b1 := (congrArg (fun x : AIPElem 4 => x.val 1) (hgt 1)).trans ma.2.1
        have c1 := (congrArg (fun x : AIPElem 4 => x.val 2) (hgt 1)).trans ma.2.2
        change ((t 1).fst.val : ℤ) = g.val 0 at a1
        change ((t 1).snd.val : ℤ) = g.val 1 + g.val 3 at b1
        change ((t 1).thd.val : ℤ) = g.val 2 at c1
        have hg3 : g.val 3 = g.val 1 := hg
        refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq ?_) (PNat.eq ?_)
        · exact Int.ofNat.inj (a1.trans h0a.symm)
        · change (t 1).snd.val = (2 * (t 0).snd : ℕ+).val
          rw [PNat.mul_coe, PNat.val_ofNat]
          exact Int.natCast_inj.mp (by push_cast; erw [b1, hg3, ← h0b]; ring)
        · exact Int.ofNat.inj (c1.trans h0c.symm)
      · intro ht
        have ht1 : t 1 = ⟨(t 0).fst, 2 * (t 0).snd, (t 0).thd⟩ := ht
        refine ⟨aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).snd.val, rfl, fun i => ?_⟩
        fin_cases i
        · have m := aipSuper_minor_base
            (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).snd.val)
          exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm
        · have m := aipSuper_minor_add1
            (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).snd.val)
          exact aipElem4_eq_of_coords
            (by erw [m.1]; change ((t 1).fst.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.1]; change ((t 1).snd.val : ℤ) = ((t 0).snd.val : ℤ) + ((t 0).snd.val : ℤ)
                rw [ht1]; simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring)
            (by erw [m.2.2]; change ((t 1).thd.val : ℤ) = _; rw [ht1]; rfl)
    | Ebb3 =>
      constructor
      · rintro ⟨g, hg, hgt⟩
        obtain ⟨h0a, h0b, h0c⟩ := hBaseEq g (t 0) (hgt 0); have ma := aipSuper_minor_add2 g
        have a1 := (congrArg (fun x : AIPElem 4 => x.val 0) (hgt 1)).trans ma.1
        have b1 := (congrArg (fun x : AIPElem 4 => x.val 1) (hgt 1)).trans ma.2.1
        have c1 := (congrArg (fun x : AIPElem 4 => x.val 2) (hgt 1)).trans ma.2.2
        change ((t 1).fst.val : ℤ) = g.val 0 at a1
        change ((t 1).snd.val : ℤ) = g.val 1 at b1
        change ((t 1).thd.val : ℤ) = g.val 2 + g.val 3 at c1
        have hg3 : g.val 3 = g.val 2 := hg
        refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq ?_) (PNat.eq ?_)
        · exact Int.ofNat.inj (a1.trans h0a.symm)
        · exact Int.ofNat.inj (b1.trans h0b.symm)
        · change (t 1).thd.val = (2 * (t 0).thd : ℕ+).val
          rw [PNat.mul_coe, PNat.val_ofNat]
          exact Int.natCast_inj.mp (by push_cast; erw [c1, hg3, ← h0c]; ring)
      · intro ht
        have ht1 : t 1 = ⟨(t 0).fst, (t 0).snd, 2 * (t 0).thd⟩ := ht
        refine ⟨aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).thd.val, rfl, fun i => ?_⟩
        fin_cases i
        · have m := aipSuper_minor_base
            (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).thd.val)
          exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm
        · have m := aipSuper_minor_add2
            (aipElem5E (t 0).fst.val (t 0).snd.val (t 0).thd.val (t 0).thd.val)
          exact aipElem4_eq_of_coords
            (by erw [m.1]; change ((t 1).fst.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.1]; change ((t 1).snd.val : ℤ) = _; rw [ht1]; rfl)
            (by erw [m.2.2]; change ((t 1).thd.val : ℤ) = ((t 0).thd.val : ℤ) + ((t 0).thd.val : ℤ)
                rw [ht1]; simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring)

/-- Fixed-point equation under `![0, 0]` forces coordinate `0` to equal `1`. -/
theorem aipSuper_quot_D1_of_fix {q : (quotMinion aipSuperDesc).Elem 2}
    (hq : q = (quotMinion aipSuperDesc).minor q (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+))) :
    ∀ f : AIPElem 2, (quotMk aipSuperDesc).toFun f = q → f.val 0 = 1 := by
  intro f hf; subst hf
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have heq : descEquiv aipSuperDesc f (aipMinion.minor f π00) := (quotMk_eq_iff aipSuperDesc).mp hq
  have h1 : (aipMinion.minor f π00).val 0 = 1 := by
    rw [aipMinion_minor_val]
    have hfilt : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
      ext j; fin_cases j <;> decide
    rw [hfilt]; exact f.sum_eq
  exact ((descEquiv_aipSuper_facts heq).1 0).mpr h1

/-- Quotient invariance under transposition forces equal AIP coordinates. -/
theorem aipSuper_quot_eq_of_swap {n : ℕ+} {i j : Fin n} (hij : i ≠ j) {f : AIPElem n}
    (hq : (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun f) (projPair3 i j) =
      (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun f) (projPair3 j i)) :
    f.val i = f.val j := by
  have heq : descEquiv aipSuperDesc (aipMinion.minor f (projPair3 i j))
      (aipMinion.minor f (projPair3 j i)) := (quotMk_eq_iff aipSuperDesc).mp hq
  have hlt := (descEquiv_aipSuper_facts heq).2.2 0 1 (by decide)
  rw [(aip_minor_projPair3 f hij).1, (aip_minor_projPair3 f hij).2,
    (aip_minor_projPair3 f hij.symm).1, (aip_minor_projPair3 f hij.symm).2] at hlt
  omega

/-- 5-ary `PatternBlockSpec` for the AIP super-grid interpretation (`main.tex:1498-1536`). -/
@[expose] def aipSuperBlockSpec : PatternBlockSpec superGridSig 5 where
  domAr := 4
  domAr_le := by decide
  relAr
    | .O => 4
    | _ => 5
  relAr_le R := by cases R <;> decide
  projMap
    | .O, _ => [0, 1, 2, 3]
    | .E1, i => if i.val = 0 then [0, 1, 2, 3, 3] else [0, 1, 2, 0, 3]
    | .E2, i => if i.val = 0 then [0, 1, 2, 3, 3] else [0, 1, 2, 1, 3]
    | .E3, i => if i.val = 0 then [0, 1, 2, 3, 3] else [0, 1, 2, 2, 3]
    | .Ebb1, i => if i.val = 0 then [0, 1, 2, 3, 3] else [0, 1, 2, 0, 3]
    | .Ebb2, i => if i.val = 0 then [0, 1, 2, 3, 3] else [0, 1, 2, 1, 3]
    | .Ebb3, i => if i.val = 0 then [0, 1, 2, 3, 3] else [0, 1, 2, 2, 3]
  projMap_len R i := by cases R <;> fin_cases i <;> decide
  projMap_lt R i y hy := by
    cases R <;> fin_cases i <;> (change y < 4; simp at hy; omega)
  globArs _ := [2]
  globEqs _ := [((0, 0), [0, 0])]
  refIdx _ := 0
  refIdx_lt _ := by decide
  refAr := 2
  refAr_eq _ := rfl
  globValid _ := by
    refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he
    exact ⟨by decide, by decide, by decide, fun y hy => by simp at hy ⊢; omega⟩
  relGadget
    | .O => ⟨[], [⟨.ref, .prev, [0, 1, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1, 1]⟩,
                  ⟨.ref, .prev, [1, 1, 0, 1]⟩]⟩
    | .E1 => ⟨[], [⟨.ref, .prev, [1, 1, 1, 0, 1]⟩]⟩
    | .E2 => ⟨[], [⟨.ref, .prev, [1, 1, 1, 0, 1]⟩]⟩
    | .E3 => ⟨[], [⟨.ref, .prev, [1, 1, 1, 0, 1]⟩]⟩
    | .Ebb1 => ⟨[3], [⟨.aux 0, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [1, 2, 2, 0, 2]⟩]⟩
    | .Ebb2 => ⟨[3], [⟨.aux 0, .prev, [2, 0, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 1, 2, 0, 2]⟩]⟩
    | .Ebb3 => ⟨[3], [⟨.aux 0, .prev, [2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 1, 0, 2]⟩]⟩
  relGadget_valid _ R := by
    cases R with
    | O =>
      refine ⟨(fun _ ha => nomatch ha), fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    | E1 =>
      refine ⟨(fun _ ha => nomatch ha), fun e he => ?_⟩
      simp only [List.mem_singleton] at he; subst he
      exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    | E2 =>
      refine ⟨(fun _ ha => nomatch ha), fun e he => ?_⟩
      simp only [List.mem_singleton] at he; subst he
      exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    | E3 =>
      refine ⟨(fun _ ha => nomatch ha), fun e he => ?_⟩
      simp only [List.mem_singleton] at he; subst he
      exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    | Ebb1 =>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    | Ebb2 =>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    | Ebb3 =>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  originGadget := ⟨[], [⟨.ref, .prev, [0, 1, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1, 1]⟩,
                        ⟨.ref, .prev, [1, 1, 0, 1]⟩]⟩
  originGadget_valid _ := by
    refine ⟨(fun a ha => by cases ha), fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  stepGadgets :=
    [ ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩]⟩,
      ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 1, 3]⟩]⟩,
      ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 2, 3]⟩]⟩,
      ⟨[5, 3], [⟨.aux 1, .aux 0, [0, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [1, 2, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩]⟩,
      ⟨[5, 3], [⟨.aux 1, .aux 0, [2, 0, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 1, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 1, 3]⟩]⟩,
      ⟨[5, 3], [⟨.aux 1, .aux 0, [2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 1, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 2, 3]⟩]⟩ ]
  defaultStep :=
    ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩]⟩
  stepAuxLen := 2
  stepAuxLen_eq g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  stepGadget_valid _ g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
      first
      | (rcases he with rfl | rfl | rfl <;>
          exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩)
      | (rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩)
  steps J := (superGridCoordsPoly J).map superGridClimbTags
  globArs_poly := ComputableInPolyTime.const [2]
  globEqs_poly := ComputableInPolyTime.const [((0, 0), [0, 0])]
  refIdx_poly := ComputableInPolyTime.const 0
  steps_poly := computableInPolyTime_superGridClimbTags

@[simp] theorem aipSuperBlockSpec_domAr : aipSuperBlockSpec.domAr = 4 := rfl
@[simp] theorem aipSuperBlockSpec_relAr_O : aipSuperBlockSpec.relAr .O = 4 := rfl
@[simp] theorem aipSuperBlockSpec_relAr_E1 : aipSuperBlockSpec.relAr .E1 = 5 := rfl
@[simp] theorem aipSuperBlockSpec_relAr_E2 : aipSuperBlockSpec.relAr .E2 = 5 := rfl
@[simp] theorem aipSuperBlockSpec_relAr_E3 : aipSuperBlockSpec.relAr .E3 = 5 := rfl
@[simp] theorem aipSuperBlockSpec_relAr_Ebb1 : aipSuperBlockSpec.relAr .Ebb1 = 5 := rfl
@[simp] theorem aipSuperBlockSpec_relAr_Ebb2 : aipSuperBlockSpec.relAr .Ebb2 = 5 := rfl
@[simp] theorem aipSuperBlockSpec_relAr_Ebb3 : aipSuperBlockSpec.relAr .Ebb3 = 5 := rfl
@[simp] theorem aipSuperBlockSpec_globArs (N : ℕ) : aipSuperBlockSpec.globArs N = [2] := rfl
@[simp] theorem aipSuperBlockSpec_globEqs (N : ℕ) :
    aipSuperBlockSpec.globEqs N = [((0, 0), [0, 0])] := rfl
@[simp] theorem aipSuperBlockSpec_refIdx (N : ℕ) : aipSuperBlockSpec.refIdx N = 0 := rfl
@[simp] theorem aipSuperBlockSpec_refAr : aipSuperBlockSpec.refAr = 2 := rfl
@[simp] theorem aipSuperBlockSpec_stepAuxLen : aipSuperBlockSpec.stepAuxLen = 2 := rfl
@[simp] theorem aipSuperBlockSpec_steps (J : FinRelStruct superGridSig) :
    aipSuperBlockSpec.steps J = (superGridCoordsPoly J).map superGridClimbTags := rfl
@[simp] theorem aipSuperBlockSpec_relGadget_O : aipSuperBlockSpec.relGadget .O =
    ⟨[], [⟨.ref, .prev, [0, 1, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1, 1]⟩,
          ⟨.ref, .prev, [1, 1, 0, 1]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_relGadget_E1 : aipSuperBlockSpec.relGadget .E1 =
    ⟨[], [⟨.ref, .prev, [1, 1, 1, 0, 1]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_relGadget_E2 : aipSuperBlockSpec.relGadget .E2 =
    ⟨[], [⟨.ref, .prev, [1, 1, 1, 0, 1]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_relGadget_E3 : aipSuperBlockSpec.relGadget .E3 =
    ⟨[], [⟨.ref, .prev, [1, 1, 1, 0, 1]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_relGadget_Ebb1 : aipSuperBlockSpec.relGadget .Ebb1 =
    ⟨[3], [⟨.aux 0, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [1, 2, 2, 0, 2]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_relGadget_Ebb2 : aipSuperBlockSpec.relGadget .Ebb2 =
    ⟨[3], [⟨.aux 0, .prev, [2, 0, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 1, 2, 0, 2]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_relGadget_Ebb3 : aipSuperBlockSpec.relGadget .Ebb3 =
    ⟨[3], [⟨.aux 0, .prev, [2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 1, 0, 2]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_originGadget : aipSuperBlockSpec.originGadget =
    ⟨[], [⟨.ref, .prev, [0, 1, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1, 1]⟩,
          ⟨.ref, .prev, [1, 1, 0, 1]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_stepAt_0 : aipSuperBlockSpec.stepAt 0 =
    ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_stepAt_1 : aipSuperBlockSpec.stepAt 1 =
    ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 1, 3]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_stepAt_2 : aipSuperBlockSpec.stepAt 2 =
    ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 2, 3]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_stepAt_3 : aipSuperBlockSpec.stepAt 3 =
    ⟨[5, 3], [⟨.aux 1, .aux 0, [0, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [1, 2, 2, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_stepAt_4 : aipSuperBlockSpec.stepAt 4 =
    ⟨[5, 3], [⟨.aux 1, .aux 0, [2, 0, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 1, 2, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 1, 3]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_stepAt_5 : aipSuperBlockSpec.stepAt 5 =
    ⟨[5, 3], [⟨.aux 1, .aux 0, [2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 1, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 2, 3]⟩]⟩ := rfl
@[simp] theorem aipSuperBlockSpec_stepAt_add6 (k : ℕ) : aipSuperBlockSpec.stepAt (k + 6) =
    ⟨[5, 3], [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩]⟩ :=
  aipSuperBlockSpec.stepAt_of_ge (by change 6 ≤ k + 6; omega)

/-- First auxiliary arity of `aipSuperBlockSpec.stepAt t` is `5`. -/
theorem aipSuper_stepAt_aux0 (t : ℕ) :
    (aipSuperBlockSpec.stepAt t).auxArs.getD 0 0 = 5 := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => rw [aipSuperBlockSpec_stepAt_add6]; rfl

/-- Second auxiliary arity of `aipSuperBlockSpec.stepAt t` is `3`. -/
theorem aipSuper_stepAt_aux1 (t : ℕ) :
    (aipSuperBlockSpec.stepAt t).auxArs.getD 1 0 = 3 := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => rw [aipSuperBlockSpec_stepAt_add6]; rfl


end AIPSuperGrid

end Papers.arxiv_2504_04639
