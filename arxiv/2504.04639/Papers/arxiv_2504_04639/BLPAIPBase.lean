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

public import Papers.arxiv_2504_04639.BLPGrid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.4 (Part 1): `BLP+AIP` Super-Grid Interpretation, Stability, Equivalence, and Internality

This module formalizes the interpretation-theoretic core of Section 6.4 of Larrauri
(`arXiv:2504.04639`, `main.tex:2186-2418`):

- `blpAipSuperInterp`: 5-ary super-grid interpretation `I` over `M_{BLP+AIP}`.
- `blpAipSuperDesc`: 3-element finite description `D = {U^I, D_<, D_{∤2}}` of arities `≤ 5`.
- `blpAipSuperInterp_finitelyEquivalent` (**Claim 1**): `S_I` is finitely equivalent to `Γ^+`.
- `blpAipSuperInterp_isDescStable` (**Claim 2**): `I` is `D`-stable.
- `blpAipSuperInterp_isInternal` (**Claims 3–9**): `I` is internal at arity `6` w.r.t. `D`.
-/

public section

namespace Papers.arxiv_2504_04639

section BLPAIPSuperGridBase

/-- Coordinate `0` of `blpAipMinion.minor p (projCoord2 i)`. -/
theorem blpAip_minor_projCoord2_val0 {n : ℕ+} (p : BLPAIPElem n) (i : Fin n) :
    (blpAipMinion.minor p (projCoord2 i)).blp.val 0 = p.blp.val i ∧
    (blpAipMinion.minor p (projCoord2 i)).aip.val 0 = p.aip.val i :=
  ⟨by change (p.minor (projCoord2 i)).blp.val 0 = _
      rw [BLPAIPElem.minor_blp]; exact blp_minor_projCoord2_val0 p.blp i,
   by change (p.minor (projCoord2 i)).aip.val 0 = _
      rw [BLPAIPElem.minor_aip]; exact aip_minor_projCoord2_val0 p.aip i⟩

private theorem aip_minor_projPair3 {n : ℕ+} (g : AIPElem n) {i j : Fin n} (hij : i ≠ j) :
    (aipMinion.minor g (blpProjPair3 i j)).val 0 = g.val i ∧
    (aipMinion.minor g (blpProjPair3 i j)).val 1 = g.val j :=
  ⟨by rw [aipMinion_minor_val, blpProjPair3_filter_zero, Finset.sum_singleton],
   by rw [aipMinion_minor_val, blpProjPair3_filter_one hij, Finset.sum_singleton]⟩

/-- Coordinates `0, 1` of `blpAipMinion.minor p (blpProjPair3 i j)` for `i ≠ j`. -/
theorem blpAip_minor_projPair3 {n : ℕ+} (p : BLPAIPElem n) {i j : Fin n} (hij : i ≠ j) :
    (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 0 = p.blp.val i ∧
    (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 1 = p.blp.val j ∧
    (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 0 = p.aip.val i ∧
    (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 1 = p.aip.val j := by
  have hb := blp_minor_projPair3 p.blp hij
  have ha := aip_minor_projPair3 p.aip hij
  exact ⟨by change (p.minor _).blp.val 0 = _; rw [BLPAIPElem.minor_blp]; exact hb.1,
         by change (p.minor _).blp.val 1 = _; rw [BLPAIPElem.minor_blp]; exact hb.2,
         by change (p.minor _).aip.val 0 = _; rw [BLPAIPElem.minor_aip]; exact ha.1,
         by change (p.minor _).aip.val 1 = _; rw [BLPAIPElem.minor_aip]; exact ha.2⟩

/-- Coordinate values of `aipMinion.minor g bsgMapBase`. -/
theorem aipSuper6_minor_base (g : AIPElem 6) :
    (aipMinion.minor g bsgMapBase).val 0 = g.val 0 ∧
    (aipMinion.minor g bsgMapBase).val 1 = g.val 1 ∧
    (aipMinion.minor g bsgMapBase).val 2 = g.val 2 ∧
    (aipMinion.minor g bsgMapBase).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h1, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h2, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h3, Finset.sum_singleton]⟩

/-- Coordinate values of `aipMinion.minor g bsgMapAdd0`. -/
theorem aipSuper6_minor_add0 (g : AIPElem 6) :
    (aipMinion.minor g bsgMapAdd0).val 0 = g.val 0 + g.val 4 ∧
    (aipMinion.minor g bsgMapAdd0).val 1 = g.val 1 ∧
    (aipMinion.minor g bsgMapAdd0).val 2 = g.val 2 ∧
    (aipMinion.minor g bsgMapAdd0).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 0) = {0, 4} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_pair (by decide)],
         by rw [aipMinion_minor_val, h1, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h2, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h3, Finset.sum_singleton]⟩

/-- Coordinate values of `aipMinion.minor g bsgMapAdd1`. -/
theorem aipSuper6_minor_add1 (g : AIPElem 6) :
    (aipMinion.minor g bsgMapAdd1).val 0 = g.val 0 ∧
    (aipMinion.minor g bsgMapAdd1).val 1 = g.val 1 + g.val 4 ∧
    (aipMinion.minor g bsgMapAdd1).val 2 = g.val 2 ∧
    (aipMinion.minor g bsgMapAdd1).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 1) = {1, 4} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h1, Finset.sum_pair (by decide)],
         by rw [aipMinion_minor_val, h2, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h3, Finset.sum_singleton]⟩

/-- Coordinate values of `aipMinion.minor g bsgMapAdd2`. -/
theorem aipSuper6_minor_add2 (g : AIPElem 6) :
    (aipMinion.minor g bsgMapAdd2).val 0 = g.val 0 ∧
    (aipMinion.minor g bsgMapAdd2).val 1 = g.val 1 ∧
    (aipMinion.minor g bsgMapAdd2).val 2 = g.val 2 + g.val 4 ∧
    (aipMinion.minor g bsgMapAdd2).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 2) = {2, 4} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [aipMinion_minor_val, h0, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h1, Finset.sum_singleton],
         by rw [aipMinion_minor_val, h2, Finset.sum_pair (by decide)],
         by rw [aipMinion_minor_val, h3, Finset.sum_singleton]⟩

/-- An odd AIP coordinate forces a strictly positive BLP coordinate via `BLPAIPElem.supp`. -/
theorem blpAip_pos_of_odd {n : ℕ+} (p : BLPAIPElem n) {i : Fin n}
    (hodd : ¬ (2 ∣ p.aip.val i)) : 0 < p.blp.val i := by
  have hne : p.blp.val i ≠ 0 := fun h0 => hodd ⟨0, by simpa using p.supp i h0⟩
  exact lt_of_le_of_ne (p.blp.nonneg i) hne.symm

/-- Extensionality for `BLPAIPElem 5` via its first four coordinates. -/
theorem blpAip5_eq_of_first4 {p q : BLPAIPElem 5}
    (hb0 : p.blp.val 0 = q.blp.val 0) (hb1 : p.blp.val 1 = q.blp.val 1)
    (hb2 : p.blp.val 2 = q.blp.val 2) (hb3 : p.blp.val 3 = q.blp.val 3)
    (ha0 : p.aip.val 0 = q.aip.val 0) (ha1 : p.aip.val 1 = q.aip.val 1)
    (ha2 : p.aip.val 2 = q.aip.val 2) (ha3 : p.aip.val 3 = q.aip.val 3) :
    p = q := by
  apply BLPAIPElem.ext
  · apply BLPElem.ext; funext i
    have hsp := blp_sum_5 p.blp; have hsq := blp_sum_5 q.blp
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · change p.blp.val 4 = q.blp.val 4; linarith
  · apply AIPElem.ext; funext i
    have hsp := aip_sum_5 p.aip; have hsq := aip_sum_5 q.aip
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
    · change p.aip.val 4 = q.aip.val 4; linarith

/-- Equal BLP and AIP coordinates at `i ≠ j` yield equal swapped `blpProjPair3` minors. -/
theorem blpAip_minor_projPair3_swap_eq {n : ℕ+} (p : BLPAIPElem n) {i j : Fin n} (hij : i ≠ j)
    (hb : p.blp.val i = p.blp.val j) (ha : p.aip.val i = p.aip.val j) :
    blpAipMinion.minor p (blpProjPair3 i j) = blpAipMinion.minor p (blpProjPair3 j i) := by
  have h1 := blpAip_minor_projPair3 p hij
  have h2 := blpAip_minor_projPair3 p hij.symm
  apply BLPAIPElem.ext
  · apply BLPElem.ext; funext k
    have hs1 := blp_sum_3 (blpAipMinion.minor p (blpProjPair3 i j)).blp
    have hs2 := blp_sum_3 (blpAipMinion.minor p (blpProjPair3 j i)).blp
    fin_cases k
    · change (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 0 =
        (blpAipMinion.minor p (blpProjPair3 j i)).blp.val 0; linarith [h1.1, h2.1, hb]
    · change (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 1 =
        (blpAipMinion.minor p (blpProjPair3 j i)).blp.val 1; linarith [h1.2.1, h2.2.1, hb]
    · change (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 2 =
        (blpAipMinion.minor p (blpProjPair3 j i)).blp.val 2
      linarith [h1.1, h2.1, h1.2.1, h2.2.1, hb]
  · apply AIPElem.ext; funext k
    have hs1 := aip_sum_3 (blpAipMinion.minor p (blpProjPair3 i j)).aip
    have hs2 := aip_sum_3 (blpAipMinion.minor p (blpProjPair3 j i)).aip
    fin_cases k
    · change (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 0 =
        (blpAipMinion.minor p (blpProjPair3 j i)).aip.val 0; linarith [h1.2.2.1, h2.2.2.1, ha]
    · change (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 1 =
        (blpAipMinion.minor p (blpProjPair3 j i)).aip.val 1; linarith [h1.2.2.2, h2.2.2.2, ha]
    · change (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 2 =
        (blpAipMinion.minor p (blpProjPair3 j i)).aip.val 2
      linarith [h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2, ha]

/-- The 5-ary super-grid interpretation `I` over `M_{BLP+AIP}` (`main.tex:2208-2240`). -/
@[expose] def blpAipSuperInterp : Interpretation superGridSig blpAipMinion where
  dom := ⟨5, {p : BLPAIPElem 5 |
    p.blp.val 3 < 1 / 3 ∧ ¬ (2 ∣ p.aip.val 3) ∧
    (∃ m : ℕ+, p.blp.val 0 = (m.val : ℚ) * p.blp.val 3 ∧ p.aip.val 0 = (m.val : ℤ) * p.aip.val 3) ∧
    (∃ n : ℕ+, p.blp.val 1 = (n.val : ℚ) * p.blp.val 3 ∧ p.aip.val 1 = (n.val : ℤ) * p.aip.val 3) ∧
    (∃ o : ℕ+, p.blp.val 2 = (o.val : ℚ) * p.blp.val 3 ∧ p.aip.val 2 = (o.val : ℤ) * p.aip.val 3)}⟩
  rel
    | .O => ⟨5, {p : BLPAIPElem 5 |
        p.blp.val 3 < 1 / 3 ∧ ¬ (2 ∣ p.aip.val 3) ∧
        p.blp.val 0 = p.blp.val 3 ∧ p.aip.val 0 = p.aip.val 3 ∧
        p.blp.val 1 = p.blp.val 3 ∧ p.aip.val 1 = p.aip.val 3 ∧
        p.blp.val 2 = p.blp.val 3 ∧ p.aip.val 2 = p.aip.val 3}⟩
    | .E1 => ⟨6, {p : BLPAIPElem 6 | p.blp.val 3 = p.blp.val 4 ∧ p.aip.val 3 = p.aip.val 4}⟩
    | .E2 => ⟨6, {p : BLPAIPElem 6 | p.blp.val 3 = p.blp.val 4 ∧ p.aip.val 3 = p.aip.val 4}⟩
    | .E3 => ⟨6, {p : BLPAIPElem 6 | p.blp.val 3 = p.blp.val 4 ∧ p.aip.val 3 = p.aip.val 4}⟩
    | .Ebb1 => ⟨6, {p : BLPAIPElem 6 | p.blp.val 0 = p.blp.val 4 ∧ p.aip.val 0 = p.aip.val 4}⟩
    | .Ebb2 => ⟨6, {p : BLPAIPElem 6 | p.blp.val 1 = p.blp.val 4 ∧ p.aip.val 1 = p.aip.val 4}⟩
    | .Ebb3 => ⟨6, {p : BLPAIPElem 6 | p.blp.val 2 = p.blp.val 4 ∧ p.aip.val 2 = p.aip.val 4}⟩
  proj
    | .O, _ => id
    | .E1, i => if i.val = 0 then bsgMapBase else bsgMapAdd0
    | .E2, i => if i.val = 0 then bsgMapBase else bsgMapAdd1
    | .E3, i => if i.val = 0 then bsgMapBase else bsgMapAdd2
    | .Ebb1, i => if i.val = 0 then bsgMapBase else bsgMapAdd0
    | .Ebb2, i => if i.val = 0 then bsgMapBase else bsgMapAdd1
    | .Ebb3, i => if i.val = 0 then bsgMapBase else bsgMapAdd2

/-- Finite description `D = {U^I, D_<, D_{∤2}}` of arities `≤ 5` (`main.tex:2262-2274`). -/
@[expose] def blpAipSuperDesc : Description blpAipMinion where
  Idx := Fin 3
  prop
    | 0 => blpAipSuperInterp.dom
    | 1 => ⟨3, {p : BLPAIPElem 3 |
        p.blp.val 0 < p.blp.val 1 ∨ (p.blp.val 0 = p.blp.val 1 ∧ p.aip.val 0 < p.aip.val 1)}⟩
    | 2 => ⟨2, {p : BLPAIPElem 2 | p.blp.val 0 < 1 / 3 ∧ ¬ (2 ∣ p.aip.val 0)}⟩

/-- `blpAipSuperDesc` is finite (3 properties). -/
theorem blpAipSuperDesc_isFinite : blpAipSuperDesc.IsFinite := inferInstanceAs (Finite (Fin 3))

/-- Every property in `blpAipSuperDesc` has arity `≤ 5`. -/
theorem blpAipSuperDesc_ar_le_five : ∀ k : blpAipSuperDesc.Idx, (blpAipSuperDesc.prop k).ar ≤ 5 :=
  fun k => match k with
    | ⟨0, _⟩ => by change (5 : ℕ+) ≤ 5; decide
    | ⟨1, _⟩ => by change (3 : ℕ+) ≤ 5; decide
    | ⟨2, _⟩ => by change (2 : ℕ+) ≤ 5; decide

private theorem descEquiv_blpAip_lex {n : ℕ+} {p q : BLPAIPElem n}
    (h : descEquiv blpAipSuperDesc p q) {i j : Fin n} (hij : i ≠ j) :
    (p.blp.val i < p.blp.val j ∨ (p.blp.val i = p.blp.val j ∧ p.aip.val i < p.aip.val j)) ↔
    (q.blp.val i < q.blp.val j ∨ (q.blp.val i = q.blp.val j ∧ q.aip.val i < q.aip.val j)) := by
  have h1 := h ⟨1, by decide⟩ (blpProjPair3 i j)
  have hp := blpAip_minor_projPair3 p hij
  have hq := blpAip_minor_projPair3 q hij
  change ((blpAipMinion.minor p (blpProjPair3 i j)).blp.val 0 <
        (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 1 ∨
      ((blpAipMinion.minor p (blpProjPair3 i j)).blp.val 0 =
        (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 1 ∧
       (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 0 <
        (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 1)) ↔
    ((blpAipMinion.minor q (blpProjPair3 i j)).blp.val 0 <
        (blpAipMinion.minor q (blpProjPair3 i j)).blp.val 1 ∨
      ((blpAipMinion.minor q (blpProjPair3 i j)).blp.val 0 =
        (blpAipMinion.minor q (blpProjPair3 i j)).blp.val 1 ∧
       (blpAipMinion.minor q (blpProjPair3 i j)).aip.val 0 <
        (blpAipMinion.minor q (blpProjPair3 i j)).aip.val 1)) at h1
  simpa only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2] using h1

private theorem descEquiv_blpAip_pairEq {n : ℕ+} {p q : BLPAIPElem n}
    (h : descEquiv blpAipSuperDesc p q) {i j : Fin n} (hij : i ≠ j) :
    (p.blp.val i = p.blp.val j ∧ p.aip.val i = p.aip.val j) ↔
    (q.blp.val i = q.blp.val j ∧ q.aip.val i = q.aip.val j) := by
  have hlt1 := descEquiv_blpAip_lex h hij
  have hlt2 := descEquiv_blpAip_lex h hij.symm
  constructor <;> rintro ⟨hb, ha⟩
  · have hno1 : ¬ (q.blp.val i < q.blp.val j ∨
        (q.blp.val i = q.blp.val j ∧ q.aip.val i < q.aip.val j)) := by
      rw [← hlt1]; rintro (h' | ⟨_, h'⟩) <;> linarith
    have hno2 : ¬ (q.blp.val j < q.blp.val i ∨
        (q.blp.val j = q.blp.val i ∧ q.aip.val j < q.aip.val i)) := by
      rw [← hlt2]; rintro (h' | ⟨_, h'⟩) <;> linarith
    rcases lt_trichotomy (q.blp.val i) (q.blp.val j) with hlt | heq | hgt
    · exact (hno1 (Or.inl hlt)).elim
    · rcases lt_trichotomy (q.aip.val i) (q.aip.val j) with ha1 | ha2 | ha3
      · exact (hno1 (Or.inr ⟨heq, ha1⟩)).elim
      · exact ⟨heq, ha2⟩
      · exact (hno2 (Or.inr ⟨heq.symm, ha3⟩)).elim
    · exact (hno2 (Or.inl hgt)).elim
  · have hno1 : ¬ (p.blp.val i < p.blp.val j ∨
        (p.blp.val i = p.blp.val j ∧ p.aip.val i < p.aip.val j)) := by
      rw [hlt1]; rintro (h' | ⟨_, h'⟩) <;> linarith
    have hno2 : ¬ (p.blp.val j < p.blp.val i ∨
        (p.blp.val j = p.blp.val i ∧ p.aip.val j < p.aip.val i)) := by
      rw [hlt2]; rintro (h' | ⟨_, h'⟩) <;> linarith
    rcases lt_trichotomy (p.blp.val i) (p.blp.val j) with hlt | heq | hgt
    · exact (hno1 (Or.inl hlt)).elim
    · rcases lt_trichotomy (p.aip.val i) (p.aip.val j) with ha1 | ha2 | ha3
      · exact (hno1 (Or.inr ⟨heq, ha1⟩)).elim
      · exact ⟨heq, ha2⟩
      · exact (hno2 (Or.inr ⟨heq.symm, ha3⟩)).elim
    · exact (hno2 (Or.inl hgt)).elim

/-- Quotient swap invariance in `M_{BLP+AIP} / D` forces equal BLP and AIP coordinates. -/
theorem blpAipSuper_quot_eq_of_swap {n : ℕ+} {i j : Fin n} (hij : i ≠ j)
    {p : BLPAIPElem n}
    (h : (quotMinion blpAipSuperDesc).minor ((quotMk blpAipSuperDesc).toFun p) (blpProjPair3 i j) =
      (quotMinion blpAipSuperDesc).minor ((quotMk blpAipSuperDesc).toFun p) (blpProjPair3 j i)) :
    p.blp.val i = p.blp.val j ∧ p.aip.val i = p.aip.val j := by
  have hdeq : descEquiv blpAipSuperDesc
      (blpAipMinion.minor p (blpProjPair3 i j)) (blpAipMinion.minor p (blpProjPair3 j i)) :=
    (quotMk_eq_iff blpAipSuperDesc).mp h
  have h1 := hdeq ⟨1, by decide⟩ id
  erw [blpAipMinion.minor_id, blpAipMinion.minor_id] at h1
  change ((blpAipMinion.minor p (blpProjPair3 i j)).blp.val 0 <
        (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 1 ∨
      ((blpAipMinion.minor p (blpProjPair3 i j)).blp.val 0 =
        (blpAipMinion.minor p (blpProjPair3 i j)).blp.val 1 ∧
       (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 0 <
        (blpAipMinion.minor p (blpProjPair3 i j)).aip.val 1)) ↔
    ((blpAipMinion.minor p (blpProjPair3 j i)).blp.val 0 <
        (blpAipMinion.minor p (blpProjPair3 j i)).blp.val 1 ∨
      ((blpAipMinion.minor p (blpProjPair3 j i)).blp.val 0 =
        (blpAipMinion.minor p (blpProjPair3 j i)).blp.val 1 ∧
       (blpAipMinion.minor p (blpProjPair3 j i)).aip.val 0 <
        (blpAipMinion.minor p (blpProjPair3 j i)).aip.val 1)) at h1
  have hij' := blpAip_minor_projPair3 p hij
  have hji' := blpAip_minor_projPair3 p hij.symm
  rw [hij'.1, hij'.2.1, hij'.2.2.1, hij'.2.2.2,
    hji'.1, hji'.2.1, hji'.2.2.1, hji'.2.2.2] at h1
  rcases lt_trichotomy (p.blp.val i) (p.blp.val j) with hlt | heq | hgt
  · rcases h1.mp (Or.inl hlt) with h' | ⟨h', _⟩ <;> linarith
  · rcases lt_trichotomy (p.aip.val i) (p.aip.val j) with ha1 | ha2 | ha3
    · rcases h1.mp (Or.inr ⟨heq, ha1⟩) with h' | ⟨_, h'⟩ <;> linarith
    · exact ⟨heq, ha2⟩
    · rcases h1.mpr (Or.inr ⟨heq.symm, ha3⟩) with h' | ⟨_, h'⟩ <;> linarith
  · rcases h1.mpr (Or.inl hgt) with h' | ⟨h', _⟩ <;> linarith

/-- **Claim 2 (`main.tex:2278-2279`)**: `blpAipSuperInterp` is `blpAipSuperDesc`-stable. -/
theorem blpAipSuperInterp_isDescStable : blpAipSuperInterp.IsDescStable blpAipSuperDesc := by
  refine ⟨isDescStable_of_mem_desc blpAipSuperDesc ⟨0, by decide⟩, fun R => ?_⟩
  cases R with
  | O =>
    intro p q hpq hp
    have hpU : p ∈ blpAipSuperInterp.dom.pred :=
      ⟨hp.1, hp.2.1, ⟨1, by simp [hp.2.2.1], by simp [hp.2.2.2.1]⟩,
        ⟨1, by simp [hp.2.2.2.2.1], by simp [hp.2.2.2.2.2.1]⟩,
        ⟨1, by simp [hp.2.2.2.2.2.2.1], by simp [hp.2.2.2.2.2.2.2]⟩⟩
    have hqU := isDescStable_of_mem_desc blpAipSuperDesc ⟨0, by decide⟩ hpq hpU
    have h0 := (descEquiv_blpAip_pairEq hpq (i := 0) (j := 3) (by decide)).mp
      ⟨hp.2.2.1, hp.2.2.2.1⟩
    have h1 := (descEquiv_blpAip_pairEq hpq (i := 1) (j := 3) (by decide)).mp
      ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
    have h2 := (descEquiv_blpAip_pairEq hpq (i := 2) (j := 3) (by decide)).mp
      ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
    exact ⟨hqU.1, hqU.2.1, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  | E1 => intro p q hpq hp; exact (descEquiv_blpAip_pairEq hpq (i := 3) (j := 4) (by decide)).mp hp
  | E2 => intro p q hpq hp; exact (descEquiv_blpAip_pairEq hpq (i := 3) (j := 4) (by decide)).mp hp
  | E3 => intro p q hpq hp; exact (descEquiv_blpAip_pairEq hpq (i := 3) (j := 4) (by decide)).mp hp
  | Ebb1 =>
    intro p q hpq hp; exact (descEquiv_blpAip_pairEq hpq (i := 0) (j := 4) (by decide)).mp hp
  | Ebb2 =>
    intro p q hpq hp; exact (descEquiv_blpAip_pairEq hpq (i := 1) (j := 4) (by decide)).mp hp
  | Ebb3 =>
    intro p q hpq hp; exact (descEquiv_blpAip_pairEq hpq (i := 2) (j := 4) (by decide)).mp hp

private theorem blpAipSuper_pnat_unique {a : ℚ} (ha : 0 < a) {m₁ m₂ : ℕ+}
    (h : (m₁.val : ℚ) * a = (m₂.val : ℚ) * a) : m₁ = m₂ := by
  have hq : (m₁.val : ℚ) = (m₂.val : ℚ) := mul_right_cancel₀ (ne_of_gt ha) h
  exact PNat.eq (by exact_mod_cast hq)

private theorem blpAipSuper_proj_edge {g : BLPAIPElem 6}
    {u0 u1 : (globalStruct blpAipSuperInterp).Dom}
    (h0 : u0.val = blpAipMinion.minor g bsgMapBase)
    (π : Fin (6 : ℕ+) → Fin (5 : ℕ+))
    (h1 : u1.val = blpAipMinion.minor g π)
    (hπ3 : (blpAipMinion.minor g π).blp.val 3 = g.blp.val 3) :
    0 < g.blp.val 3 ∧
    g.blp.val 0 = (u0.2.2.2.1.choose.val : ℚ) * g.blp.val 3 ∧
    g.blp.val 1 = (u0.2.2.2.2.1.choose.val : ℚ) * g.blp.val 3 ∧
    g.blp.val 2 = (u0.2.2.2.2.2.choose.val : ℚ) * g.blp.val 3 ∧
    (blpAipMinion.minor g π).blp.val 0 = (u1.2.2.2.1.choose.val : ℚ) * g.blp.val 3 ∧
    (blpAipMinion.minor g π).blp.val 1 = (u1.2.2.2.2.1.choose.val : ℚ) * g.blp.val 3 ∧
    (blpAipMinion.minor g π).blp.val 2 = (u1.2.2.2.2.2.choose.val : ℚ) * g.blp.val 3 := by
  have hb0 := blpSuper_minor_base g.blp
  have ha : 0 < g.blp.val 3 := by
    have hpos := blpAip_pos_of_odd u0.val u0.2.2.1
    rw [h0] at hpos
    change 0 < (g.minor bsgMapBase).blp.val 3 at hpos
    rw [BLPAIPElem.minor_blp] at hpos
    rwa [show (g.blp.minor bsgMapBase).val 3 = g.blp.val 3 from hb0.2.2.2] at hpos
  have h0c0 : u0.val.blp.val 0 = g.blp.val 0 :=
    (congrArg (fun x : BLPAIPElem 5 => x.blp.val 0) h0).trans hb0.1
  have h0c1 : u0.val.blp.val 1 = g.blp.val 1 :=
    (congrArg (fun x : BLPAIPElem 5 => x.blp.val 1) h0).trans hb0.2.1
  have h0c2 : u0.val.blp.val 2 = g.blp.val 2 :=
    (congrArg (fun x : BLPAIPElem 5 => x.blp.val 2) h0).trans hb0.2.2.1
  have h0c3 : u0.val.blp.val 3 = g.blp.val 3 :=
    (congrArg (fun x : BLPAIPElem 5 => x.blp.val 3) h0).trans hb0.2.2.2
  have h1c0 : u1.val.blp.val 0 = (blpAipMinion.minor g π).blp.val 0 :=
    congrArg (fun x : BLPAIPElem 5 => x.blp.val 0) h1
  have h1c1 : u1.val.blp.val 1 = (blpAipMinion.minor g π).blp.val 1 :=
    congrArg (fun x : BLPAIPElem 5 => x.blp.val 1) h1
  have h1c2 : u1.val.blp.val 2 = (blpAipMinion.minor g π).blp.val 2 :=
    congrArg (fun x : BLPAIPElem 5 => x.blp.val 2) h1
  have h1c3 : u1.val.blp.val 3 = g.blp.val 3 :=
    (congrArg (fun x : BLPAIPElem 5 => x.blp.val 3) h1).trans hπ3
  have e0 : g.blp.val 0 = (u0.2.2.2.1.choose.val : ℚ) * g.blp.val 3 :=
    h0c0.symm.trans (u0.2.2.2.1.choose_spec.1.trans
      (congrArg ((u0.2.2.2.1.choose.val : ℚ) * ·) h0c3))
  have e1 : g.blp.val 1 = (u0.2.2.2.2.1.choose.val : ℚ) * g.blp.val 3 :=
    h0c1.symm.trans (u0.2.2.2.2.1.choose_spec.1.trans
      (congrArg ((u0.2.2.2.2.1.choose.val : ℚ) * ·) h0c3))
  have e2 : g.blp.val 2 = (u0.2.2.2.2.2.choose.val : ℚ) * g.blp.val 3 :=
    h0c2.symm.trans (u0.2.2.2.2.2.choose_spec.1.trans
      (congrArg ((u0.2.2.2.2.2.choose.val : ℚ) * ·) h0c3))
  have f0 : (blpAipMinion.minor g π).blp.val 0 = (u1.2.2.2.1.choose.val : ℚ) * g.blp.val 3 :=
    h1c0.symm.trans (u1.2.2.2.1.choose_spec.1.trans
      (congrArg ((u1.2.2.2.1.choose.val : ℚ) * ·) h1c3))
  have f1 : (blpAipMinion.minor g π).blp.val 1 = (u1.2.2.2.2.1.choose.val : ℚ) * g.blp.val 3 :=
    h1c1.symm.trans (u1.2.2.2.2.1.choose_spec.1.trans
      (congrArg ((u1.2.2.2.2.1.choose.val : ℚ) * ·) h1c3))
  have f2 : (blpAipMinion.minor g π).blp.val 2 = (u1.2.2.2.2.2.choose.val : ℚ) * g.blp.val 3 :=
    h1c2.symm.trans (u1.2.2.2.2.2.choose_spec.1.trans
      (congrArg ((u1.2.2.2.2.2.choose.val : ℚ) * ·) h1c3))
  exact ⟨ha, e0, e1, e2, f0, f1, f2⟩

private theorem blpAipSuper_one_eq {a : ℕ+} {z : ℚ} (hz : 0 < z)
    (ha : z = (a.val : ℚ) * z) : a = 1 :=
  blpAipSuper_pnat_unique hz (ha.symm.trans (by simp))

private theorem blpAipSuper_step_eq {a b : ℕ+} {y z : ℚ} (hz : 0 < z)
    (hb : y = (b.val : ℚ) * z) (ha : y + z = (a.val : ℚ) * z) : a = b + 1 :=
  blpAipSuper_pnat_unique hz (ha.symm.trans (by rw [hb]; simp [PNat.add_coe]; ring))

private theorem blpAipSuper_dbl_eq {a b : ℕ+} {y z : ℚ} (hz : 0 < z)
    (hb : y = (b.val : ℚ) * z) (ha : y + y = (a.val : ℚ) * z) : a = 2 * b :=
  blpAipSuper_pnat_unique hz (ha.symm.trans (by
    rw [hb]; simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring))

/-- Projection `S_I → Γ^+` extracting the unique `ℕ+`-multipliers `(m, n, o)` of `f(3)`. -/
noncomputable def blpAipSuperGlobalProj :
    RelHom (globalStruct blpAipSuperInterp) superGridStruct where
  toFun u := ⟨u.2.2.2.1.choose, u.2.2.2.2.1.choose, u.2.2.2.2.2.choose⟩
  map_rel R t ht := by
    obtain ⟨g, hgR, hgP⟩ := ht
    cases R with
    | O =>
      let g5 : BLPAIPElem 5 := g
      have hu : (t 0).val = g5 := (hgP 0).trans (blpAipMinion.minor_id g5)
      have ha : 0 < g5.blp.val 3 := hu ▸ blpAip_pos_of_odd (t 0).val (t 0).2.2.1
      have hu0 : (t 0).val.blp.val 0 = g5.blp.val 0 :=
        congrArg (fun x : BLPAIPElem 5 => x.blp.val 0) hu
      have hu1 : (t 0).val.blp.val 1 = g5.blp.val 1 :=
        congrArg (fun x : BLPAIPElem 5 => x.blp.val 1) hu
      have hu2 : (t 0).val.blp.val 2 = g5.blp.val 2 :=
        congrArg (fun x : BLPAIPElem 5 => x.blp.val 2) hu
      have hu3 : (t 0).val.blp.val 3 = g5.blp.val 3 :=
        congrArg (fun x : BLPAIPElem 5 => x.blp.val 3) hu
      have hm : g5.blp.val 0 = ((t 0).2.2.2.1.choose.val : ℚ) * g5.blp.val 3 :=
        hu0.symm.trans ((t 0).2.2.2.1.choose_spec.1.trans
          (congrArg (((t 0).2.2.2.1.choose.val : ℚ) * ·) hu3))
      have hn : g5.blp.val 1 = ((t 0).2.2.2.2.1.choose.val : ℚ) * g5.blp.val 3 :=
        hu1.symm.trans ((t 0).2.2.2.2.1.choose_spec.1.trans
          (congrArg (((t 0).2.2.2.2.1.choose.val : ℚ) * ·) hu3))
      have ho : g5.blp.val 2 = ((t 0).2.2.2.2.2.choose.val : ℚ) * g5.blp.val 3 :=
        hu2.symm.trans ((t 0).2.2.2.2.2.choose_spec.1.trans
          (congrArg (((t 0).2.2.2.2.2.choose.val : ℚ) * ·) hu3))
      have h03 : g5.blp.val 0 = g5.blp.val 3 := hgR.2.2.1
      have h13 : g5.blp.val 1 = g5.blp.val 3 := hgR.2.2.2.2.1
      have h23 : g5.blp.val 2 = g5.blp.val 3 := hgR.2.2.2.2.2.2.1
      exact SuperGridPt.ext
        (blpAipSuper_one_eq ha (h03.symm.trans hm))
        (blpAipSuper_one_eq ha (h13.symm.trans hn))
        (blpAipSuper_one_eq ha (h23.symm.trans ho))
    | E1 =>
      let g6 : BLPAIPElem 6 := g
      have hb := blpSuper_minor_add0 g6.blp
      obtain ⟨ha, e0, e1, e2, f0, f1, f2⟩ := blpAipSuper_proj_edge
        (g := g6) (hgP 0) bsgMapAdd0 (hgP 1) hb.2.2.2
      have f0' : g6.blp.val 0 + g6.blp.val 4 = _ := hb.1.symm.trans f0
      have f1' : g6.blp.val 1 = _ := hb.2.1.symm.trans f1
      have f2' : g6.blp.val 2 = _ := hb.2.2.1.symm.trans f2
      have hg1 : g6.blp.val 3 = g6.blp.val 4 := hgR.1
      exact SuperGridPt.ext
        (blpAipSuper_step_eq ha e0 (hg1 ▸ f0'))
        (blpAipSuper_pnat_unique ha (f1'.symm.trans e1))
        (blpAipSuper_pnat_unique ha (f2'.symm.trans e2))
    | E2 =>
      let g6 : BLPAIPElem 6 := g
      have hb := blpSuper_minor_add1 g6.blp
      obtain ⟨ha, e0, e1, e2, f0, f1, f2⟩ := blpAipSuper_proj_edge
        (g := g6) (hgP 0) bsgMapAdd1 (hgP 1) hb.2.2.2
      have f0' : g6.blp.val 0 = _ := hb.1.symm.trans f0
      have f1' : g6.blp.val 1 + g6.blp.val 4 = _ := hb.2.1.symm.trans f1
      have f2' : g6.blp.val 2 = _ := hb.2.2.1.symm.trans f2
      have hg1 : g6.blp.val 3 = g6.blp.val 4 := hgR.1
      exact SuperGridPt.ext
        (blpAipSuper_pnat_unique ha (f0'.symm.trans e0))
        (blpAipSuper_step_eq ha e1 (hg1 ▸ f1'))
        (blpAipSuper_pnat_unique ha (f2'.symm.trans e2))
    | E3 =>
      let g6 : BLPAIPElem 6 := g
      have hb := blpSuper_minor_add2 g6.blp
      obtain ⟨ha, e0, e1, e2, f0, f1, f2⟩ := blpAipSuper_proj_edge
        (g := g6) (hgP 0) bsgMapAdd2 (hgP 1) hb.2.2.2
      have f0' : g6.blp.val 0 = _ := hb.1.symm.trans f0
      have f1' : g6.blp.val 1 = _ := hb.2.1.symm.trans f1
      have f2' : g6.blp.val 2 + g6.blp.val 4 = _ := hb.2.2.1.symm.trans f2
      have hg1 : g6.blp.val 3 = g6.blp.val 4 := hgR.1
      exact SuperGridPt.ext
        (blpAipSuper_pnat_unique ha (f0'.symm.trans e0))
        (blpAipSuper_pnat_unique ha (f1'.symm.trans e1))
        (blpAipSuper_step_eq ha e2 (hg1 ▸ f2'))
    | Ebb1 =>
      let g6 : BLPAIPElem 6 := g
      have hb := blpSuper_minor_add0 g6.blp
      obtain ⟨ha, e0, e1, e2, f0, f1, f2⟩ := blpAipSuper_proj_edge
        (g := g6) (hgP 0) bsgMapAdd0 (hgP 1) hb.2.2.2
      have f0' : g6.blp.val 0 + g6.blp.val 4 = _ := hb.1.symm.trans f0
      have f1' : g6.blp.val 1 = _ := hb.2.1.symm.trans f1
      have f2' : g6.blp.val 2 = _ := hb.2.2.1.symm.trans f2
      have hg1 : g6.blp.val 0 = g6.blp.val 4 := hgR.1
      exact SuperGridPt.ext
        (blpAipSuper_dbl_eq ha e0 (hg1 ▸ f0'))
        (blpAipSuper_pnat_unique ha (f1'.symm.trans e1))
        (blpAipSuper_pnat_unique ha (f2'.symm.trans e2))
    | Ebb2 =>
      let g6 : BLPAIPElem 6 := g
      have hb := blpSuper_minor_add1 g6.blp
      obtain ⟨ha, e0, e1, e2, f0, f1, f2⟩ := blpAipSuper_proj_edge
        (g := g6) (hgP 0) bsgMapAdd1 (hgP 1) hb.2.2.2
      have f0' : g6.blp.val 0 = _ := hb.1.symm.trans f0
      have f1' : g6.blp.val 1 + g6.blp.val 4 = _ := hb.2.1.symm.trans f1
      have f2' : g6.blp.val 2 = _ := hb.2.2.1.symm.trans f2
      have hg1 : g6.blp.val 1 = g6.blp.val 4 := hgR.1
      exact SuperGridPt.ext
        (blpAipSuper_pnat_unique ha (f0'.symm.trans e0))
        (blpAipSuper_dbl_eq ha e1 (hg1 ▸ f1'))
        (blpAipSuper_pnat_unique ha (f2'.symm.trans e2))
    | Ebb3 =>
      let g6 : BLPAIPElem 6 := g
      have hb := blpSuper_minor_add2 g6.blp
      obtain ⟨ha, e0, e1, e2, f0, f1, f2⟩ := blpAipSuper_proj_edge
        (g := g6) (hgP 0) bsgMapAdd2 (hgP 1) hb.2.2.2
      have f0' : g6.blp.val 0 = _ := hb.1.symm.trans f0
      have f1' : g6.blp.val 1 = _ := hb.2.1.symm.trans f1
      have f2' : g6.blp.val 2 + g6.blp.val 4 = _ := hb.2.2.1.symm.trans f2
      have hg1 : g6.blp.val 2 = g6.blp.val 4 := hgR.1
      exact SuperGridPt.ext
        (blpAipSuper_pnat_unique ha (f0'.symm.trans e0))
        (blpAipSuper_pnat_unique ha (f1'.symm.trans e1))
        (blpAipSuper_dbl_eq ha e2 (hg1 ▸ f2'))

/-- Construct a 5-ary `BLPAIPElem 5` encoding `(m, n, o)` with denominator `d > m + n + o + 1`. -/
@[expose] def mkBlpAipNode (d m n o : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hsum : m + n + o + 1 < d) : BLPAIPElem 5 where
  blp :=
    { val := ![(m : ℚ) / d, (n : ℚ) / d, (o : ℚ) / d, 1 / (d : ℚ),
               1 - ((m + n + o + 1 : ℕ) : ℚ) / d]
      nonneg := fun i => by
        have hd : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
        have hlt : ((m + n + o + 1 : ℕ) : ℚ) / d < 1 := by
          rw [div_lt_one hd]; exact_mod_cast hsum
        fin_cases i <;>
          [(change 0 ≤ (m : ℚ) / d; positivity); (change 0 ≤ (n : ℚ) / d; positivity);
           (change 0 ≤ (o : ℚ) / d; positivity); (change 0 ≤ 1 / (d : ℚ); positivity);
           (change 0 ≤ 1 - _; linarith)]
      sum_eq := by
        have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        change ∑ i : Fin 5, ![(m : ℚ) / d, (n : ℚ) / d, (o : ℚ) / d, 1 / (d : ℚ),
          1 - ((m + n + o + 1 : ℕ) : ℚ) / d] i = 1
        rw [Fin.sum_univ_five]; dsimp; push_cast; field_simp; ring }
  aip :=
    { val := ![(m : ℤ), (n : ℤ), (o : ℤ), 1, 1 - ((m + n + o + 1 : ℕ) : ℤ)]
      sum_eq := by
        change ∑ i : Fin 5, ![(m : ℤ), (n : ℤ), (o : ℤ), 1, 1 - ((m + n + o + 1 : ℕ) : ℤ)] i = 1
        rw [Fin.sum_univ_five]; dsimp; ring }
  supp i hi := by
    have hd : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
    have hlt : ((m + n + o + 1 : ℕ) : ℚ) / d < 1 := by
      rw [div_lt_one hd]; exact_mod_cast hsum
    have hm' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hn' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have ho' : (0 : ℚ) < (o : ℚ) := by exact_mod_cast (show 0 < o by omega)
    exfalso; fin_cases i
    · exact ne_of_gt (div_pos hm' hd) hi
    · exact ne_of_gt (div_pos hn' hd) hi
    · exact ne_of_gt (div_pos ho' hd) hi
    · exact ne_of_gt (div_pos one_pos hd) hi
    · change 1 - ((m + n + o + 1 : ℕ) : ℚ) / d = 0 at hi; linarith

@[simp] theorem mkBlpAipNode_blp_val (d m n o : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hsum : m + n + o + 1 < d) :
    (mkBlpAipNode d m n o hm hn ho hsum).blp.val =
      ![(m : ℚ) / d, (n : ℚ) / d, (o : ℚ) / d, 1 / (d : ℚ),
        1 - ((m + n + o + 1 : ℕ) : ℚ) / d] := rfl

@[simp] theorem mkBlpAipNode_aip_val (d m n o : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hsum : m + n + o + 1 < d) :
    (mkBlpAipNode d m n o hm hn ho hsum).aip.val =
      ![(m : ℤ), (n : ℤ), (o : ℤ), 1, 1 - ((m + n + o + 1 : ℕ) : ℤ)] := rfl

/-- Construct a 6-ary `BLPAIPElem 6` edge element `(m, n, o, 1, c, rest)` with denominator
`d > m + n + o + 1 + c`. -/
@[expose] def mkBlpAipEdge (d m n o c : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o) (hc : 1 ≤ c)
    (hsum : m + n + o + 1 + c < d) : BLPAIPElem 6 where
  blp :=
    { val := ![(m : ℚ) / d, (n : ℚ) / d, (o : ℚ) / d, 1 / (d : ℚ), (c : ℚ) / d,
               1 - ((m + n + o + 1 + c : ℕ) : ℚ) / d]
      nonneg := fun i => by
        have hd : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
        have hlt : ((m + n + o + 1 + c : ℕ) : ℚ) / d < 1 := by
          rw [div_lt_one hd]; exact_mod_cast hsum
        fin_cases i <;>
          [(change 0 ≤ (m : ℚ) / d; positivity); (change 0 ≤ (n : ℚ) / d; positivity);
           (change 0 ≤ (o : ℚ) / d; positivity); (change 0 ≤ 1 / (d : ℚ); positivity);
           (change 0 ≤ (c : ℚ) / d; positivity); (change 0 ≤ 1 - _; linarith)]
      sum_eq := by
        have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        change ∑ i : Fin 6, ![(m : ℚ) / d, (n : ℚ) / d, (o : ℚ) / d, 1 / (d : ℚ), (c : ℚ) / d,
          1 - ((m + n + o + 1 + c : ℕ) : ℚ) / d] i = 1
        rw [Fin.sum_univ_six]; dsimp; push_cast; field_simp; ring }
  aip :=
    { val := ![(m : ℤ), (n : ℤ), (o : ℤ), 1, (c : ℤ), 1 - ((m + n + o + 1 + c : ℕ) : ℤ)]
      sum_eq := by
        change ∑ i : Fin 6, ![(m : ℤ), (n : ℤ), (o : ℤ), 1, (c : ℤ),
          1 - ((m + n + o + 1 + c : ℕ) : ℤ)] i = 1
        rw [Fin.sum_univ_six]; dsimp; ring }
  supp i hi := by
    have hd : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
    have hlt : ((m + n + o + 1 + c : ℕ) : ℚ) / d < 1 := by
      rw [div_lt_one hd]; exact_mod_cast hsum
    have hm' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hn' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have ho' : (0 : ℚ) < (o : ℚ) := by exact_mod_cast (show 0 < o by omega)
    have hc' : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
    exfalso; fin_cases i
    · exact ne_of_gt (div_pos hm' hd) hi
    · exact ne_of_gt (div_pos hn' hd) hi
    · exact ne_of_gt (div_pos ho' hd) hi
    · exact ne_of_gt (div_pos one_pos hd) hi
    · exact ne_of_gt (div_pos hc' hd) hi
    · change 1 - ((m + n + o + 1 + c : ℕ) : ℚ) / d = 0 at hi; linarith

/-- Every `mkBlpAipNode` lies in `blpAipSuperInterp.dom`. -/
theorem mkBlpAipNode_mem_dom {d m n o : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hsum : m + n + o + 1 < d) :
    mkBlpAipNode d m n o hm hn ho hsum ∈ blpAipSuperInterp.dom.pred := by
  have hd3 : (3 : ℚ) < (d : ℚ) := by exact_mod_cast (show 3 < d by omega)
  refine ⟨by change 1 / (d : ℚ) < 1 / 3; exact one_div_lt_one_div_of_lt (by norm_num) hd3,
    by change ¬ (2 ∣ (1 : ℤ)); decide,
    ⟨⟨m, hm⟩, by change (m : ℚ) / d = (m : ℚ) * (1 / (d : ℚ)); ring,
              by change (m : ℤ) = (m : ℤ) * 1; ring⟩,
    ⟨⟨n, hn⟩, by change (n : ℚ) / d = (n : ℚ) * (1 / (d : ℚ)); ring,
              by change (n : ℤ) = (n : ℤ) * 1; ring⟩,
    ⟨⟨o, ho⟩, by change (o : ℚ) / d = (o : ℚ) * (1 / (d : ℚ)); ring,
              by change (o : ℤ) = (o : ℤ) * 1; ring⟩⟩

/-- Base minor of `mkBlpAipEdge`. -/
theorem mkBlpAipEdge_minor_base {d m n o c : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hsum : m + n + o + 1 + c < d) :
    blpAipMinion.minor (mkBlpAipEdge d m n o c hm hn ho hc hsum) bsgMapBase =
      mkBlpAipNode d m n o hm hn ho (by omega) := by
  have hb := blpSuper_minor_base (mkBlpAipEdge d m n o c hm hn ho hc hsum).blp
  have ha := aipSuper6_minor_base (mkBlpAipEdge d m n o c hm hn ho hc hsum).aip
  exact blpAip5_eq_of_first4 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

/-- Coordinate-0 increment minor of `mkBlpAipEdge`. -/
theorem mkBlpAipEdge_minor_add0 {d m n o c : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hsum : m + n + o + 1 + c < d) :
    blpAipMinion.minor (mkBlpAipEdge d m n o c hm hn ho hc hsum) bsgMapAdd0 =
      mkBlpAipNode d (m + c) n o (by omega) hn ho (by omega) := by
  have hb := blpSuper_minor_add0 (mkBlpAipEdge d m n o c hm hn ho hc hsum).blp
  have ha := aipSuper6_minor_add0 (mkBlpAipEdge d m n o c hm hn ho hc hsum).aip
  exact blpAip5_eq_of_first4
    (by rw [show (blpAipMinion.minor _ bsgMapAdd0).blp.val 0 = _ from hb.1]
        change (m : ℚ) / d + (c : ℚ) / d = ((m + c : ℕ) : ℚ) / d; push_cast; ring)
    hb.2.1 hb.2.2.1 hb.2.2.2
    (by rw [show (blpAipMinion.minor _ bsgMapAdd0).aip.val 0 = _ from ha.1]
        change (m : ℤ) + (c : ℤ) = ((m + c : ℕ) : ℤ); push_cast; ring)
    ha.2.1 ha.2.2.1 ha.2.2.2

/-- Coordinate-1 increment minor of `mkBlpAipEdge`. -/
theorem mkBlpAipEdge_minor_add1 {d m n o c : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hsum : m + n + o + 1 + c < d) :
    blpAipMinion.minor (mkBlpAipEdge d m n o c hm hn ho hc hsum) bsgMapAdd1 =
      mkBlpAipNode d m (n + c) o hm (by omega) ho (by omega) := by
  have hb := blpSuper_minor_add1 (mkBlpAipEdge d m n o c hm hn ho hc hsum).blp
  have ha := aipSuper6_minor_add1 (mkBlpAipEdge d m n o c hm hn ho hc hsum).aip
  exact blpAip5_eq_of_first4 hb.1
    (by rw [show (blpAipMinion.minor _ bsgMapAdd1).blp.val 1 = _ from hb.2.1]
        change (n : ℚ) / d + (c : ℚ) / d = ((n + c : ℕ) : ℚ) / d; push_cast; ring)
    hb.2.2.1 hb.2.2.2 ha.1
    (by rw [show (blpAipMinion.minor _ bsgMapAdd1).aip.val 1 = _ from ha.2.1]
        change (n : ℤ) + (c : ℤ) = ((n + c : ℕ) : ℤ); push_cast; ring)
    ha.2.2.1 ha.2.2.2

/-- Coordinate-2 increment minor of `mkBlpAipEdge`. -/
theorem mkBlpAipEdge_minor_add2 {d m n o c : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ho : 1 ≤ o)
    (hc : 1 ≤ c) (hsum : m + n + o + 1 + c < d) :
    blpAipMinion.minor (mkBlpAipEdge d m n o c hm hn ho hc hsum) bsgMapAdd2 =
      mkBlpAipNode d m n (o + c) hm hn (by omega) (by omega) := by
  have hb := blpSuper_minor_add2 (mkBlpAipEdge d m n o c hm hn ho hc hsum).blp
  have ha := aipSuper6_minor_add2 (mkBlpAipEdge d m n o c hm hn ho hc hsum).aip
  exact blpAip5_eq_of_first4 hb.1 hb.2.1
    (by rw [show (blpAipMinion.minor _ bsgMapAdd2).blp.val 2 = _ from hb.2.2.1]
        change (o : ℚ) / d + (c : ℚ) / d = ((o + c : ℕ) : ℚ) / d; push_cast; ring)
    hb.2.2.2 ha.1 ha.2.1
    (by rw [show (blpAipMinion.minor _ bsgMapAdd2).aip.val 2 = _ from ha.2.2.1]
        change (o : ℤ) + (c : ℤ) = ((o + c : ℕ) : ℤ); push_cast; ring)
    ha.2.2.2

/-- **Claim 1 (`main.tex:2245-2256`)**: `globalStruct blpAipSuperInterp` is finitely equivalent to
`superGridStruct`. -/
theorem blpAipSuperInterp_finitelyEquivalent :
    FinitelyEquivalent (globalStruct blpAipSuperInterp) superGridStruct := by
  intro J
  constructor
  · rintro ⟨F⟩; exact ⟨blpAipSuperGlobalProj.comp F⟩
  · rintro ⟨F⟩
    set B : ℕ := (Finset.univ : Finset (Fin J.size)).sup
      (fun v => (F.toFun v).fst.val + (F.toFun v).snd.val + (F.toFun v).thd.val)
    set d : ℕ := 2 * B + 5
    have hB : ∀ v : Fin J.size,
        (F.toFun v).fst.val + (F.toFun v).snd.val + (F.toFun v).thd.val ≤ B := fun v =>
      Finset.le_sup (f := fun v => (F.toFun v).fst.val + (F.toFun v).snd.val + (F.toFun v).thd.val)
        (Finset.mem_univ v)
    let toF : Fin J.size → (globalStruct blpAipSuperInterp).Dom := fun v =>
      ⟨mkBlpAipNode d (F.toFun v).fst.val (F.toFun v).snd.val (F.toFun v).thd.val
        (F.toFun v).fst.pos (F.toFun v).snd.pos (F.toFun v).thd.pos (by have := hB v; omega),
       mkBlpAipNode_mem_dom _ _ _ _⟩
    refine ⟨⟨toF, fun R t ht => ?_⟩⟩
    have hF := F.map_rel R t ht
    cases R with
    | O =>
      have hO : F.toFun (t 0) = ⟨1, 1, 1⟩ := hF
      have hm1 : (F.toFun (t 0)).fst.val = 1 := by rw [hO]; rfl
      have hn1 : (F.toFun (t 0)).snd.val = 1 := by rw [hO]; rfl
      have ho1 : (F.toFun (t 0)).thd.val = 1 := by rw [hO]; rfl
      refine ⟨(toF (t 0)).val, ?_, fun i => by
        fin_cases i; exact (blpAipMinion.minor_id (toF (t 0)).val).symm⟩
      have hd3 : (3 : ℚ) < (d : ℚ) := by exact_mod_cast (show 3 < d by omega)
      refine ⟨by change 1 / (d : ℚ) < 1 / 3; exact one_div_lt_one_div_of_lt (by norm_num) hd3,
        by change ¬ (2 ∣ (1 : ℤ)); decide,
        by change ((F.toFun (t 0)).fst.val : ℚ) / d = 1 / (d : ℚ); rw [hm1]; norm_num,
        by change ((F.toFun (t 0)).fst.val : ℤ) = 1; rw [hm1]; rfl,
        by change ((F.toFun (t 0)).snd.val : ℚ) / d = 1 / (d : ℚ); rw [hn1]; norm_num,
        by change ((F.toFun (t 0)).snd.val : ℤ) = 1; rw [hn1]; rfl,
        by change ((F.toFun (t 0)).thd.val : ℚ) / d = 1 / (d : ℚ); rw [ho1]; norm_num,
        by change ((F.toFun (t 0)).thd.val : ℤ) = 1; rw [ho1]; rfl⟩
    | E1 =>
      have hE : F.toFun (t 1) =
          ⟨(F.toFun (t 0)).fst + 1, (F.toFun (t 0)).snd, (F.toFun (t 0)).thd⟩ := hF
      refine ⟨mkBlpAipEdge d (F.toFun (t 0)).fst.val (F.toFun (t 0)).snd.val (F.toFun (t 0)).thd.val
        1 (F.toFun (t 0)).fst.pos (F.toFun (t 0)).snd.pos (F.toFun (t 0)).thd.pos le_rfl
        (by have := hB (t 0); omega),
        ⟨by change 1 / (d : ℚ) = (1 : ℕ) / (d : ℚ); simp, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact (mkBlpAipEdge_minor_base _ _ _ _ _).symm
      · change (toF (t 1)).val = _
        refine Eq.trans ?_ (mkBlpAipEdge_minor_add0 _ _ _ _ _).symm
        apply blpAip5_eq_of_first4 <;> simp [toF, mkBlpAipNode, hE, PNat.add_coe]
    | E2 =>
      have hE : F.toFun (t 1) =
          ⟨(F.toFun (t 0)).fst, (F.toFun (t 0)).snd + 1, (F.toFun (t 0)).thd⟩ := hF
      refine ⟨mkBlpAipEdge d (F.toFun (t 0)).fst.val (F.toFun (t 0)).snd.val (F.toFun (t 0)).thd.val
        1 (F.toFun (t 0)).fst.pos (F.toFun (t 0)).snd.pos (F.toFun (t 0)).thd.pos le_rfl
        (by have := hB (t 0); omega),
        ⟨by change 1 / (d : ℚ) = (1 : ℕ) / (d : ℚ); simp, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact (mkBlpAipEdge_minor_base _ _ _ _ _).symm
      · change (toF (t 1)).val = _
        refine Eq.trans ?_ (mkBlpAipEdge_minor_add1 _ _ _ _ _).symm
        apply blpAip5_eq_of_first4 <;> simp [toF, mkBlpAipNode, hE, PNat.add_coe]
    | E3 =>
      have hE : F.toFun (t 1) =
          ⟨(F.toFun (t 0)).fst, (F.toFun (t 0)).snd, (F.toFun (t 0)).thd + 1⟩ := hF
      refine ⟨mkBlpAipEdge d (F.toFun (t 0)).fst.val (F.toFun (t 0)).snd.val (F.toFun (t 0)).thd.val
        1 (F.toFun (t 0)).fst.pos (F.toFun (t 0)).snd.pos (F.toFun (t 0)).thd.pos le_rfl
        (by have := hB (t 0); omega),
        ⟨by change 1 / (d : ℚ) = (1 : ℕ) / (d : ℚ); simp, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact (mkBlpAipEdge_minor_base _ _ _ _ _).symm
      · change (toF (t 1)).val = _
        refine Eq.trans ?_ (mkBlpAipEdge_minor_add2 _ _ _ _ _).symm
        apply blpAip5_eq_of_first4 <;> simp [toF, mkBlpAipNode, hE, PNat.add_coe]
    | Ebb1 =>
      have hE : F.toFun (t 1) =
          ⟨2 * (F.toFun (t 0)).fst, (F.toFun (t 0)).snd, (F.toFun (t 0)).thd⟩ := hF
      refine ⟨mkBlpAipEdge d (F.toFun (t 0)).fst.val (F.toFun (t 0)).snd.val (F.toFun (t 0)).thd.val
        (F.toFun (t 0)).fst.val (F.toFun (t 0)).fst.pos (F.toFun (t 0)).snd.pos
        (F.toFun (t 0)).thd.pos (F.toFun (t 0)).fst.pos (by have := hB (t 0); omega),
        ⟨rfl, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact (mkBlpAipEdge_minor_base _ _ _ _ _).symm
      · change (toF (t 1)).val = _
        refine Eq.trans ?_ (mkBlpAipEdge_minor_add0 _ _ _ _ _).symm
        have h2 : (F.toFun (t 0)).fst.val + (F.toFun (t 0)).fst.val = 2 * (F.toFun (t 0)).fst.val :=
          by omega
        apply blpAip5_eq_of_first4 <;> simp [toF, mkBlpAipNode, hE, PNat.mul_coe, h2]
    | Ebb2 =>
      have hE : F.toFun (t 1) =
          ⟨(F.toFun (t 0)).fst, 2 * (F.toFun (t 0)).snd, (F.toFun (t 0)).thd⟩ := hF
      refine ⟨mkBlpAipEdge d (F.toFun (t 0)).fst.val (F.toFun (t 0)).snd.val (F.toFun (t 0)).thd.val
        (F.toFun (t 0)).snd.val (F.toFun (t 0)).fst.pos (F.toFun (t 0)).snd.pos
        (F.toFun (t 0)).thd.pos (F.toFun (t 0)).snd.pos (by have := hB (t 0); omega),
        ⟨rfl, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact (mkBlpAipEdge_minor_base _ _ _ _ _).symm
      · change (toF (t 1)).val = _
        refine Eq.trans ?_ (mkBlpAipEdge_minor_add1 _ _ _ _ _).symm
        have h2 : (F.toFun (t 0)).snd.val + (F.toFun (t 0)).snd.val = 2 * (F.toFun (t 0)).snd.val :=
          by omega
        apply blpAip5_eq_of_first4 <;> simp [toF, mkBlpAipNode, hE, PNat.mul_coe, h2]
    | Ebb3 =>
      have hE : F.toFun (t 1) =
          ⟨(F.toFun (t 0)).fst, (F.toFun (t 0)).snd, 2 * (F.toFun (t 0)).thd⟩ := hF
      refine ⟨mkBlpAipEdge d (F.toFun (t 0)).fst.val (F.toFun (t 0)).snd.val (F.toFun (t 0)).thd.val
        (F.toFun (t 0)).thd.val (F.toFun (t 0)).fst.pos (F.toFun (t 0)).snd.pos
        (F.toFun (t 0)).thd.pos (F.toFun (t 0)).thd.pos (by have := hB (t 0); omega),
        ⟨rfl, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact (mkBlpAipEdge_minor_base _ _ _ _ _).symm
      · change (toF (t 1)).val = _
        refine Eq.trans ?_ (mkBlpAipEdge_minor_add2 _ _ _ _ _).symm
        have h2 : (F.toFun (t 0)).thd.val + (F.toFun (t 0)).thd.val = 2 * (F.toFun (t 0)).thd.val :=
          by omega
        apply blpAip5_eq_of_first4 <;> simp [toF, mkBlpAipNode, hE, PNat.mul_coe, h2]

/-- **Claim 5 (`main.tex:2295-2330`)**: Quotient inference of `D_{∤2}` from the 5-ary symmetry
witness `y`. -/
theorem blpAipSuper_quot_not_div2 {q : (quotMinion blpAipSuperDesc).Elem 2}
    {y : (quotMinion blpAipSuperDesc).Elem 5}
    (h01 : (quotMinion blpAipSuperDesc).minor y (blpProjPair3 0 1) =
      (quotMinion blpAipSuperDesc).minor y (blpProjPair3 1 0))
    (h02 : (quotMinion blpAipSuperDesc).minor y (blpProjPair3 0 2) =
      (quotMinion blpAipSuperDesc).minor y (blpProjPair3 2 0))
    (h34 : (quotMinion blpAipSuperDesc).minor y (blpProjPair3 3 4) =
      (quotMinion blpAipSuperDesc).minor y (blpProjPair3 4 3))
    (hq : q = (quotMinion blpAipSuperDesc).minor y (projCoord2 0)) :
    ∀ r : BLPAIPElem 2, (quotMk blpAipSuperDesc).toFun r = q →
      r.blp.val 0 < 1 / 3 ∧ ¬ (2 ∣ r.aip.val 0) := by
  intro r hr
  obtain ⟨ry, hry⟩ := Quotient.exists_rep y
  rw [← hry] at h01 h02 h34 hq
  have e01 := blpAipSuper_quot_eq_of_swap (by decide) h01
  have e02 := blpAipSuper_quot_eq_of_swap (by decide) h02
  have e34 := blpAipSuper_quot_eq_of_swap (by decide) h34
  have hsumB := blp_sum_5 ry.blp
  have hsumA := aip_sum_5 ry.aip
  have h3a : 3 * ry.aip.val 0 + 2 * ry.aip.val 3 = 1 := by linarith [e01.2, e02.2, e34.2]
  have h3b : 3 * ry.blp.val 0 + 2 * ry.blp.val 3 = 1 := by linarith [e01.1, e02.1, e34.1]
  have hodd : ¬ (2 ∣ ry.aip.val 0) := by rintro ⟨k, hk⟩; omega
  have hne3 : ry.aip.val 3 ≠ 0 := by intro h0; omega
  have hpos3 : 0 < ry.blp.val 3 := by
    have hnz : ry.blp.val 3 ≠ 0 := fun h0 => hne3 (ry.supp 3 h0)
    exact lt_of_le_of_ne (ry.blp.nonneg 3) hnz.symm
  have hlt0 : ry.blp.val 0 < 1 / 3 := by linarith
  have hdeq : descEquiv blpAipSuperDesc (blpAipMinion.minor ry (projCoord2 0)) r :=
    (quotMk_eq_iff blpAipSuperDesc).mp (hq.symm.trans hr.symm)
  have hmem :
      blpAipMinion.minor ry (projCoord2 0) ∈ (blpAipSuperDesc.prop ⟨2, by decide⟩).pred := by
    have hmc := blpAip_minor_projCoord2_val0 ry 0
    exact ⟨hmc.1.symm ▸ hlt0, hmc.2.symm ▸ hodd⟩
  exact isDescStable_of_mem_desc blpAipSuperDesc ⟨2, by decide⟩ hdeq hmem

private theorem blpAipSuper_step_dom_of_E (z : BLPAIPElem 6)
    (hz34 : z.blp.val 3 = z.blp.val 4 ∧ z.aip.val 3 = z.aip.val 4)
    (hU : blpAipMinion.minor z bsgMapBase ∈ blpAipSuperInterp.dom.pred) :
    blpAipMinion.minor z bsgMapAdd0 ∈ blpAipSuperInterp.dom.pred ∧
    blpAipMinion.minor z bsgMapAdd1 ∈ blpAipSuperInterp.dom.pred ∧
    blpAipMinion.minor z bsgMapAdd2 ∈ blpAipSuperInterp.dom.pred := by
  obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hU
  have hb0 := blpSuper_minor_base z.blp; have ha0 := aipSuper6_minor_base z.aip
  rw [show (blpAipMinion.minor z bsgMapBase).blp.val 3 = _ from hb0.2.2.2] at hB3 hmB hnB hoB
  rw [show (blpAipMinion.minor z bsgMapBase).aip.val 3 = _ from ha0.2.2.2] at hA3 hmA hnA hoA
  rw [show (blpAipMinion.minor z bsgMapBase).blp.val 0 = _ from hb0.1] at hmB
  rw [show (blpAipMinion.minor z bsgMapBase).aip.val 0 = _ from ha0.1] at hmA
  rw [show (blpAipMinion.minor z bsgMapBase).blp.val 1 = _ from hb0.2.1] at hnB
  rw [show (blpAipMinion.minor z bsgMapBase).aip.val 1 = _ from ha0.2.1] at hnA
  rw [show (blpAipMinion.minor z bsgMapBase).blp.val 2 = _ from hb0.2.2.1] at hoB
  rw [show (blpAipMinion.minor z bsgMapBase).aip.val 2 = _ from ha0.2.2.1] at hoA
  refine ⟨?_, ?_, ?_⟩
  · have hb := blpSuper_minor_add0 z.blp; have ha := aipSuper6_minor_add0 z.aip
    exact ⟨(show _ = z.blp.val 3 from hb.2.2.2).symm ▸ hB3,
      (show _ = z.aip.val 3 from ha.2.2.2).symm ▸ hA3,
      ⟨m + 1, by erw [hb.1, hb.2.2.2]; rw [← hz34.1, hmB]; simp [PNat.add_coe]; ring,
        by erw [ha.1, ha.2.2.2]; rw [← hz34.2, hmA]; simp [PNat.add_coe]; ring⟩,
      ⟨n, by erw [hb.2.1, hb.2.2.2]; exact hnB, by erw [ha.2.1, ha.2.2.2]; exact hnA⟩,
      ⟨o, by erw [hb.2.2.1, hb.2.2.2]; exact hoB, by erw [ha.2.2.1, ha.2.2.2]; exact hoA⟩⟩
  · have hb := blpSuper_minor_add1 z.blp; have ha := aipSuper6_minor_add1 z.aip
    exact ⟨(show _ = z.blp.val 3 from hb.2.2.2).symm ▸ hB3,
      (show _ = z.aip.val 3 from ha.2.2.2).symm ▸ hA3,
      ⟨m, by erw [hb.1, hb.2.2.2]; exact hmB, by erw [ha.1, ha.2.2.2]; exact hmA⟩,
      ⟨n + 1, by erw [hb.2.1, hb.2.2.2]; rw [← hz34.1, hnB]; simp [PNat.add_coe]; ring,
        by erw [ha.2.1, ha.2.2.2]; rw [← hz34.2, hnA]; simp [PNat.add_coe]; ring⟩,
      ⟨o, by erw [hb.2.2.1, hb.2.2.2]; exact hoB, by erw [ha.2.2.1, ha.2.2.2]; exact hoA⟩⟩
  · have hb := blpSuper_minor_add2 z.blp; have ha := aipSuper6_minor_add2 z.aip
    exact ⟨(show _ = z.blp.val 3 from hb.2.2.2).symm ▸ hB3,
      (show _ = z.aip.val 3 from ha.2.2.2).symm ▸ hA3,
      ⟨m, by erw [hb.1, hb.2.2.2]; exact hmB, by erw [ha.1, ha.2.2.2]; exact hmA⟩,
      ⟨n, by erw [hb.2.1, hb.2.2.2]; exact hnB, by erw [ha.2.1, ha.2.2.2]; exact hnA⟩,
      ⟨o + 1, by erw [hb.2.2.1, hb.2.2.2]; rw [← hz34.1, hoB]; simp [PNat.add_coe]; ring,
        by erw [ha.2.2.1, ha.2.2.2]; rw [← hz34.2, hoA]; simp [PNat.add_coe]; ring⟩⟩

private theorem blpAipSuper_hom_eq {k : ℕ+} (hk : k ≤ 6)
    (F : PartialMinionHom blpAipMinion (quotMinion blpAipSuperDesc) 6)
    (g : BLPAIPElem k) {i j : Fin k} (hij : i ≠ j)
    (hb : g.blp.val i = g.blp.val j) (ha : g.aip.val i = g.aip.val j) :
    ∀ r : BLPAIPElem k, (quotMk blpAipSuperDesc).toFun r = F.toFun hk g →
      r.blp.val i = r.blp.val j ∧ r.aip.val i = r.aip.val j := by
  intro r hr
  have hsw := blpAip_minor_projPair3_swap_eq g hij hb ha
  have hqSw : (quotMinion blpAipSuperDesc).minor ((quotMk blpAipSuperDesc).toFun r)
        (blpProjPair3 i j) =
      (quotMinion blpAipSuperDesc).minor ((quotMk blpAipSuperDesc).toFun r)
        (blpProjPair3 j i) := by
    erw [hr, ← F.map_minor hk (by decide), ← F.map_minor hk (by decide), hsw]
  exact blpAipSuper_quot_eq_of_swap hij hqSw

private theorem blpAipSuper_hom_not_div2
    (F : PartialMinionHom blpAipMinion (quotMinion blpAipSuperDesc) 6)
    (p : BLPAIPElem 2) (hpB : p.blp.val 0 < 1 / 3) (hpA : ¬ (2 ∣ p.aip.val 0)) :
    ∀ r : BLPAIPElem 2, (quotMk blpAipSuperDesc).toFun r = F.toFun (by decide) p →
      r.blp.val 0 < 1 / 3 ∧ ¬ (2 ∣ r.aip.val 0) := by
  intro r hr
  have hpos0 : 0 < p.blp.val 0 := blpAip_pos_of_odd p hpA
  obtain ⟨t, ht⟩ : 2 ∣ (1 - 3 * p.aip.val 0) := ⟨(1 - 3 * p.aip.val 0) / 2, by omega⟩
  let y : BLPAIPElem 5 :=
    { blp :=
        { val := ![p.blp.val 0, p.blp.val 0, p.blp.val 0,
                   (1 - 3 * p.blp.val 0) / 2, (1 - 3 * p.blp.val 0) / 2]
          nonneg := fun i => by
            fin_cases i
            · exact le_of_lt hpos0
            · exact le_of_lt hpos0
            · exact le_of_lt hpos0
            · change 0 ≤ (1 - 3 * p.blp.val 0) / 2; linarith
            · change 0 ≤ (1 - 3 * p.blp.val 0) / 2; linarith
          sum_eq := by
            change ∑ i : Fin 5, ![p.blp.val 0, p.blp.val 0, p.blp.val 0,
              (1 - 3 * p.blp.val 0) / 2, (1 - 3 * p.blp.val 0) / 2] i = 1
            rw [Fin.sum_univ_five]; dsimp; ring }
      aip :=
        { val := ![p.aip.val 0, p.aip.val 0, p.aip.val 0, t, t]
          sum_eq := by
            change ∑ i : Fin 5, ![p.aip.val 0, p.aip.val 0, p.aip.val 0, t, t] i = 1
            rw [Fin.sum_univ_five]; dsimp; linarith }
      supp := fun i hi => by
        exfalso; fin_cases i
        · exact ne_of_gt hpos0 hi
        · exact ne_of_gt hpos0 hi
        · exact ne_of_gt hpos0 hi
        · change (1 - 3 * p.blp.val 0) / 2 = 0 at hi; linarith
        · change (1 - 3 * p.blp.val 0) / 2 = 0 at hi; linarith }
  have hpY : p = blpAipMinion.minor y (projCoord2 0) := by
    have hm := blpAip_minor_projCoord2_val0 y 0
    exact BLPAIPElem.ext (blpElem2_eq_of_val0 hm.1.symm) (aipElem2_eq_of_val0 hm.2.symm)
  have hsw : ∀ {i j : Fin (5 : ℕ+)} (hij : i ≠ j),
      y.blp.val i = y.blp.val j → y.aip.val i = y.aip.val j →
      (quotMinion blpAipSuperDesc).minor (F.toFun (by decide) y) (blpProjPair3 i j) =
      (quotMinion blpAipSuperDesc).minor (F.toFun (by decide) y) (blpProjPair3 j i) := by
    intro i j hij hb ha
    erw [← F.map_minor (by decide) (by decide), ← F.map_minor (by decide) (by decide),
      blpAip_minor_projPair3_swap_eq y hij hb ha]
  exact blpAipSuper_quot_not_div2
    (hsw (i := 0) (j := 1) (by decide) rfl rfl)
    (hsw (i := 0) (j := 2) (by decide) rfl rfl)
    (hsw (i := 3) (j := 4) (by decide) rfl rfl)
    (by erw [← F.map_minor (by decide) (by decide), ← hpY]) r hr

private theorem blpAipSuper_hom_O
    (F : PartialMinionHom blpAipMinion (quotMinion blpAipSuperDesc) 6)
    (p : BLPAIPElem 5) (hp : p ∈ (blpAipSuperInterp.rel .O).pred) :
    ∀ r : BLPAIPElem 5, (quotMk blpAipSuperDesc).toFun r = F.toFun (by decide) p →
      r ∈ (blpAipSuperInterp.rel .O).pred := by
  intro r hr
  have h01 := blpAipSuper_hom_eq (by decide) F p (i := 0) (j := 1) (by decide)
    (hp.2.2.1.trans hp.2.2.2.2.1.symm) (hp.2.2.2.1.trans hp.2.2.2.2.2.1.symm) r hr
  have h02 := blpAipSuper_hom_eq (by decide) F p (i := 0) (j := 2) (by decide)
    (hp.2.2.1.trans hp.2.2.2.2.2.2.1.symm) (hp.2.2.2.1.trans hp.2.2.2.2.2.2.2.symm) r hr
  have h03 := blpAipSuper_hom_eq (by decide) F p (i := 0) (j := 3) (by decide)
    hp.2.2.1 hp.2.2.2.1 r hr
  have hp0 := blpAip_minor_projCoord2_val0 p 0
  have hr0 := blpAip_minor_projCoord2_val0 r 0
  have hnd := blpAipSuper_hom_not_div2 F (blpAipMinion.minor p (projCoord2 0))
    (by rw [hp0.1, hp.2.2.1]; exact hp.1) (by rw [hp0.2, hp.2.2.2.1]; exact hp.2.1)
    (blpAipMinion.minor r (projCoord2 0)) (by
      have hm := (quotMk blpAipSuperDesc).map_minor r (projCoord2 0)
      erw [hm, hr, ← F.map_minor (by decide) (by decide)])
  rw [hr0.1, hr0.2] at hnd
  exact ⟨h03.1 ▸ hnd.1, h03.2 ▸ hnd.2, h03.1, h03.2, h01.1.symm.trans h03.1,
    h01.2.symm.trans h03.2, h02.1.symm.trans h03.1, h02.2.symm.trans h03.2⟩

private def blpAipDec0 (p : BLPAIPElem 5) (m m' : ℕ+) (hpos3 : 0 < p.blp.val 3)
    (hmEq : (m'.val : ℚ) + 1 = (m.val : ℚ)) (hmEqZ : (m'.val : ℤ) + 1 = (m.val : ℤ))
    (hmB : p.blp.val 0 = (m.val : ℚ) * p.blp.val 3)
    (hmA : p.aip.val 0 = (m.val : ℤ) * p.aip.val 3) : BLPAIPElem 6 where
  blp :=
    { val := ![(m'.val : ℚ) * p.blp.val 3, p.blp.val 1, p.blp.val 2,
               p.blp.val 3, p.blp.val 3, p.blp.val 4]
      nonneg := fun i => by
        fin_cases i
        · change 0 ≤ (m'.val : ℚ) * p.blp.val 3; positivity
        · exact p.blp.nonneg 1
        · exact p.blp.nonneg 2
        · exact p.blp.nonneg 3
        · exact p.blp.nonneg 3
        · exact p.blp.nonneg 4
      sum_eq := by
        have hsumB := blp_sum_5 p.blp
        change ∑ i : Fin 6, ![(m'.val : ℚ) * p.blp.val 3, p.blp.val 1, p.blp.val 2,
          p.blp.val 3, p.blp.val 3, p.blp.val 4] i = 1
        rw [Fin.sum_univ_six]; dsimp; linear_combination hmEq * p.blp.val 3 - hmB + hsumB }
  aip :=
    { val := ![(m'.val : ℤ) * p.aip.val 3, p.aip.val 1, p.aip.val 2,
               p.aip.val 3, p.aip.val 3, p.aip.val 4]
      sum_eq := by
        have hsumA := aip_sum_5 p.aip
        change ∑ i : Fin 6, ![(m'.val : ℤ) * p.aip.val 3, p.aip.val 1, p.aip.val 2,
          p.aip.val 3, p.aip.val 3, p.aip.val 4] i = 1
        rw [Fin.sum_univ_six]; dsimp; linear_combination hmEqZ * p.aip.val 3 - hmA + hsumA }
  supp := fun i hi => by
    fin_cases i
    · exfalso; exact ne_of_gt (mul_pos (by exact_mod_cast m'.pos) hpos3) hi
    · exact p.supp 1 hi
    · exact p.supp 2 hi
    · exact p.supp 3 hi
    · exact p.supp 3 hi
    · exact p.supp 4 hi

private def blpAipDec1 (p : BLPAIPElem 5) (n n' : ℕ+) (hpos3 : 0 < p.blp.val 3)
    (hnEq : (n'.val : ℚ) + 1 = (n.val : ℚ)) (hnEqZ : (n'.val : ℤ) + 1 = (n.val : ℤ))
    (hnB : p.blp.val 1 = (n.val : ℚ) * p.blp.val 3)
    (hnA : p.aip.val 1 = (n.val : ℤ) * p.aip.val 3) : BLPAIPElem 6 where
  blp :=
    { val := ![p.blp.val 0, (n'.val : ℚ) * p.blp.val 3, p.blp.val 2,
               p.blp.val 3, p.blp.val 3, p.blp.val 4]
      nonneg := fun i => by
        fin_cases i
        · exact p.blp.nonneg 0
        · change 0 ≤ (n'.val : ℚ) * p.blp.val 3; positivity
        · exact p.blp.nonneg 2
        · exact p.blp.nonneg 3
        · exact p.blp.nonneg 3
        · exact p.blp.nonneg 4
      sum_eq := by
        have hsumB := blp_sum_5 p.blp
        change ∑ i : Fin 6, ![p.blp.val 0, (n'.val : ℚ) * p.blp.val 3, p.blp.val 2,
          p.blp.val 3, p.blp.val 3, p.blp.val 4] i = 1
        rw [Fin.sum_univ_six]; dsimp; linear_combination hnEq * p.blp.val 3 - hnB + hsumB }
  aip :=
    { val := ![p.aip.val 0, (n'.val : ℤ) * p.aip.val 3, p.aip.val 2,
               p.aip.val 3, p.aip.val 3, p.aip.val 4]
      sum_eq := by
        have hsumA := aip_sum_5 p.aip
        change ∑ i : Fin 6, ![p.aip.val 0, (n'.val : ℤ) * p.aip.val 3, p.aip.val 2,
          p.aip.val 3, p.aip.val 3, p.aip.val 4] i = 1
        rw [Fin.sum_univ_six]; dsimp; linear_combination hnEqZ * p.aip.val 3 - hnA + hsumA }
  supp := fun i hi => by
    fin_cases i
    · exact p.supp 0 hi
    · exfalso; exact ne_of_gt (mul_pos (by exact_mod_cast n'.pos) hpos3) hi
    · exact p.supp 2 hi
    · exact p.supp 3 hi
    · exact p.supp 3 hi
    · exact p.supp 4 hi

private def blpAipDec2 (p : BLPAIPElem 5) (o o' : ℕ+) (hpos3 : 0 < p.blp.val 3)
    (hoEq : (o'.val : ℚ) + 1 = (o.val : ℚ)) (hoEqZ : (o'.val : ℤ) + 1 = (o.val : ℤ))
    (hoB : p.blp.val 2 = (o.val : ℚ) * p.blp.val 3)
    (hoA : p.aip.val 2 = (o.val : ℤ) * p.aip.val 3) : BLPAIPElem 6 where
  blp :=
    { val := ![p.blp.val 0, p.blp.val 1, (o'.val : ℚ) * p.blp.val 3,
               p.blp.val 3, p.blp.val 3, p.blp.val 4]
      nonneg := fun i => by
        fin_cases i
        · exact p.blp.nonneg 0
        · exact p.blp.nonneg 1
        · change 0 ≤ (o'.val : ℚ) * p.blp.val 3; positivity
        · exact p.blp.nonneg 3
        · exact p.blp.nonneg 3
        · exact p.blp.nonneg 4
      sum_eq := by
        have hsumB := blp_sum_5 p.blp
        change ∑ i : Fin 6, ![p.blp.val 0, p.blp.val 1, (o'.val : ℚ) * p.blp.val 3,
          p.blp.val 3, p.blp.val 3, p.blp.val 4] i = 1
        rw [Fin.sum_univ_six]; dsimp; linear_combination hoEq * p.blp.val 3 - hoB + hsumB }
  aip :=
    { val := ![p.aip.val 0, p.aip.val 1, (o'.val : ℤ) * p.aip.val 3,
               p.aip.val 3, p.aip.val 3, p.aip.val 4]
      sum_eq := by
        have hsumA := aip_sum_5 p.aip
        change ∑ i : Fin 6, ![p.aip.val 0, p.aip.val 1, (o'.val : ℤ) * p.aip.val 3,
          p.aip.val 3, p.aip.val 3, p.aip.val 4] i = 1
        rw [Fin.sum_univ_six]; dsimp; linear_combination hoEqZ * p.aip.val 3 - hoA + hsumA }
  supp := fun i hi => by
    fin_cases i
    · exact p.supp 0 hi
    · exact p.supp 1 hi
    · exfalso; exact ne_of_gt (mul_pos (by exact_mod_cast o'.pos) hpos3) hi
    · exact p.supp 3 hi
    · exact p.supp 3 hi
    · exact p.supp 4 hi

private theorem blpAipSuper_hom_lift
    (F : PartialMinionHom blpAipMinion (quotMinion blpAipSuperDesc) 6)
    (p : BLPAIPElem 5) (z : BLPAIPElem 6) (π : Fin (6 : ℕ+) → Fin (5 : ℕ+))
    (hzB : z.blp.val 3 = z.blp.val 4) (hzA : z.aip.val 3 = z.aip.val 4)
    (hzAdd : blpAipMinion.minor z π = p)
    (hyIH : F.toFun (by decide) (blpAipMinion.minor z bsgMapBase) ∈
      (blpAipSuperInterp.dom.quot blpAipSuperDesc).pred)
    (hstep : ∀ rz : BLPAIPElem 6, rz.blp.val 3 = rz.blp.val 4 ∧ rz.aip.val 3 = rz.aip.val 4 →
      blpAipMinion.minor rz bsgMapBase ∈ blpAipSuperInterp.dom.pred →
      blpAipMinion.minor rz π ∈ blpAipSuperInterp.dom.pred) :
    F.toFun (by decide) p ∈ (blpAipSuperInterp.dom.quot blpAipSuperDesc).pred := by
  obtain ⟨ry, hryU, hryEq⟩ := hyIH
  obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep (F.toFun (by decide) z)
  change (quotMk blpAipSuperDesc).toFun rz = _ at hrzEq
  have hrz34 := blpAipSuper_hom_eq (by decide) F z (i := 3) (j := 4) (by decide) hzB hzA rz hrzEq
  have heqY : descEquiv blpAipSuperDesc ry (blpAipMinion.minor rz bsgMapBase) := by
    apply (quotMk_eq_iff blpAipSuperDesc).mp
    have hm := (quotMk blpAipSuperDesc).map_minor rz bsgMapBase
    erw [hm, hryEq, hrzEq, ← F.map_minor (by decide) (by decide)]
  refine ⟨blpAipMinion.minor rz π,
    hstep rz hrz34 (blpAipSuperInterp_isDescStable.1 heqY hryU), ?_⟩
  have hm := (quotMk blpAipSuperDesc).map_minor rz π
  erw [hm, hrzEq, ← F.map_minor (by decide) (by decide), hzAdd]

private theorem blpAipSuper_hom_dom_ind
    (F : PartialMinionHom blpAipMinion (quotMinion blpAipSuperDesc) 6) :
    ∀ k : ℕ, ∀ (p : BLPAIPElem 5) (m n o : ℕ+),
      (m.val - 1) + (n.val - 1) + (o.val - 1) = k →
      p.blp.val 3 < 1 / 3 → ¬ (2 ∣ p.aip.val 3) →
      p.blp.val 0 = (m.val : ℚ) * p.blp.val 3 → p.aip.val 0 = (m.val : ℤ) * p.aip.val 3 →
      p.blp.val 1 = (n.val : ℚ) * p.blp.val 3 → p.aip.val 1 = (n.val : ℤ) * p.aip.val 3 →
      p.blp.val 2 = (o.val : ℚ) * p.blp.val 3 → p.aip.val 2 = (o.val : ℤ) * p.aip.val 3 →
      F.toFun (by decide) p ∈ (blpAipSuperInterp.dom.quot blpAipSuperDesc).pred := by
  intro k
  induction k with
  | zero =>
    intro p m n o hk hB3 hA3 hmB hmA hnB hnA hoB hoA
    have hm1 : m.val = 1 := by have := m.pos; omega
    have hn1 : n.val = 1 := by have := n.pos; omega
    have ho1 : o.val = 1 := by have := o.pos; omega
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) p)
    change (quotMk blpAipSuperDesc).toFun r = _ at hr
    have hrO := blpAipSuper_hom_O F p ⟨hB3, hA3, by rw [hmB, hm1]; simp, by rw [hmA, hm1]; simp,
      by rw [hnB, hn1]; simp, by rw [hnA, hn1]; simp,
      by rw [hoB, ho1]; simp, by rw [hoA, ho1]; simp⟩ r hr
    exact ⟨r, ⟨hrO.1, hrO.2.1, ⟨1, by simp [hrO.2.2.1], by simp [hrO.2.2.2.1]⟩,
      ⟨1, by simp [hrO.2.2.2.2.1], by simp [hrO.2.2.2.2.2.1]⟩,
      ⟨1, by simp [hrO.2.2.2.2.2.2.1], by simp [hrO.2.2.2.2.2.2.2]⟩⟩, hr⟩
  | succ k ih =>
    intro p m n o hk hB3 hA3 hmB hmA hnB hnA hoB hoA
    have hpos3 : 0 < p.blp.val 3 := blpAip_pos_of_odd p hA3
    by_cases hm2 : 2 ≤ m.val
    · let m' : ℕ+ := ⟨m.val - 1, by omega⟩
      have hmEq : (m'.val : ℚ) + 1 = (m.val : ℚ) := by
        change ((m.val - 1 : ℕ) : ℚ) + 1 = (m.val : ℚ)
        exact_mod_cast (by omega : m.val - 1 + 1 = m.val)
      have hmEqZ : (m'.val : ℤ) + 1 = (m.val : ℤ) := by
        change ((m.val - 1 : ℕ) : ℤ) + 1 = (m.val : ℤ)
        exact_mod_cast (by omega : m.val - 1 + 1 = m.val)
      set z := blpAipDec0 p m m' hpos3 hmEq hmEqZ hmB hmA
      have hyB := blpSuper_minor_base z.blp; have hyA := aipSuper6_minor_base z.aip
      have hb := blpSuper_minor_add0 z.blp; have ha := aipSuper6_minor_add0 z.aip
      exact blpAipSuper_hom_lift F p z bsgMapAdd0 rfl rfl (blpAip5_eq_of_first4
        (hb.1.trans (by change (m'.val : ℚ) * p.blp.val 3 + p.blp.val 3 = _
                        linear_combination hmEq * p.blp.val 3 - hmB))
        hb.2.1 hb.2.2.1 hb.2.2.2
        (ha.1.trans (by change (m'.val : ℤ) * p.aip.val 3 + p.aip.val 3 = _
                        linear_combination hmEqZ * p.aip.val 3 - hmA))
        ha.2.1 ha.2.2.1 ha.2.2.2)
        (ih _ m' n o (by dsimp [m']; omega)
          (hyB.2.2.2.symm ▸ hB3) (hyA.2.2.2.symm ▸ hA3)
          (hyB.1.trans (congrArg ((m'.val : ℚ) * ·) hyB.2.2.2.symm))
          (hyA.1.trans (congrArg ((m'.val : ℤ) * ·) hyA.2.2.2.symm))
          (hyB.2.1.trans (hnB.trans (congrArg ((n.val : ℚ) * ·) hyB.2.2.2.symm)))
          (hyA.2.1.trans (hnA.trans (congrArg ((n.val : ℤ) * ·) hyA.2.2.2.symm)))
          (hyB.2.2.1.trans (hoB.trans (congrArg ((o.val : ℚ) * ·) hyB.2.2.2.symm)))
          (hyA.2.2.1.trans (hoA.trans (congrArg ((o.val : ℤ) * ·) hyA.2.2.2.symm))))
        (fun rz hrz hU => (blpAipSuper_step_dom_of_E rz hrz hU).1)
    · by_cases hn2 : 2 ≤ n.val
      · let n' : ℕ+ := ⟨n.val - 1, by omega⟩
        have hnEq : (n'.val : ℚ) + 1 = (n.val : ℚ) := by
          change ((n.val - 1 : ℕ) : ℚ) + 1 = (n.val : ℚ)
          exact_mod_cast (by omega : n.val - 1 + 1 = n.val)
        have hnEqZ : (n'.val : ℤ) + 1 = (n.val : ℤ) := by
          change ((n.val - 1 : ℕ) : ℤ) + 1 = (n.val : ℤ)
          exact_mod_cast (by omega : n.val - 1 + 1 = n.val)
        set z := blpAipDec1 p n n' hpos3 hnEq hnEqZ hnB hnA
        have hyB := blpSuper_minor_base z.blp; have hyA := aipSuper6_minor_base z.aip
        have hb := blpSuper_minor_add1 z.blp; have ha := aipSuper6_minor_add1 z.aip
        exact blpAipSuper_hom_lift F p z bsgMapAdd1 rfl rfl (blpAip5_eq_of_first4 hb.1
          (hb.2.1.trans (by change (n'.val : ℚ) * p.blp.val 3 + p.blp.val 3 = _
                            linear_combination hnEq * p.blp.val 3 - hnB))
          hb.2.2.1 hb.2.2.2 ha.1
          (ha.2.1.trans (by change (n'.val : ℤ) * p.aip.val 3 + p.aip.val 3 = _
                            linear_combination hnEqZ * p.aip.val 3 - hnA))
          ha.2.2.1 ha.2.2.2)
          (ih _ m n' o (by dsimp [n']; omega)
            (hyB.2.2.2.symm ▸ hB3) (hyA.2.2.2.symm ▸ hA3)
            (hyB.1.trans (hmB.trans (congrArg ((m.val : ℚ) * ·) hyB.2.2.2.symm)))
            (hyA.1.trans (hmA.trans (congrArg ((m.val : ℤ) * ·) hyA.2.2.2.symm)))
            (hyB.2.1.trans (congrArg ((n'.val : ℚ) * ·) hyB.2.2.2.symm))
            (hyA.2.1.trans (congrArg ((n'.val : ℤ) * ·) hyA.2.2.2.symm))
            (hyB.2.2.1.trans (hoB.trans (congrArg ((o.val : ℚ) * ·) hyB.2.2.2.symm)))
            (hyA.2.2.1.trans (hoA.trans (congrArg ((o.val : ℤ) * ·) hyA.2.2.2.symm))))
          (fun rz hrz hU => (blpAipSuper_step_dom_of_E rz hrz hU).2.1)
      · have ho2 : 2 ≤ o.val := by have := m.pos; have := n.pos; have := o.pos; omega
        let o' : ℕ+ := ⟨o.val - 1, by omega⟩
        have hoEq : (o'.val : ℚ) + 1 = (o.val : ℚ) := by
          change ((o.val - 1 : ℕ) : ℚ) + 1 = (o.val : ℚ)
          exact_mod_cast (by omega : o.val - 1 + 1 = o.val)
        have hoEqZ : (o'.val : ℤ) + 1 = (o.val : ℤ) := by
          change ((o.val - 1 : ℕ) : ℤ) + 1 = (o.val : ℤ)
          exact_mod_cast (by omega : o.val - 1 + 1 = o.val)
        set z := blpAipDec2 p o o' hpos3 hoEq hoEqZ hoB hoA
        have hyB := blpSuper_minor_base z.blp; have hyA := aipSuper6_minor_base z.aip
        have hb := blpSuper_minor_add2 z.blp; have ha := aipSuper6_minor_add2 z.aip
        exact blpAipSuper_hom_lift F p z bsgMapAdd2 rfl rfl (blpAip5_eq_of_first4 hb.1 hb.2.1
          (hb.2.2.1.trans (by change (o'.val : ℚ) * p.blp.val 3 + p.blp.val 3 = _
                              linear_combination hoEq * p.blp.val 3 - hoB))
          hb.2.2.2 ha.1 ha.2.1
          (ha.2.2.1.trans (by change (o'.val : ℤ) * p.aip.val 3 + p.aip.val 3 = _
                              linear_combination hoEqZ * p.aip.val 3 - hoA))
          ha.2.2.2)
          (ih _ m n o' (by dsimp [o']; omega)
            (hyB.2.2.2.symm ▸ hB3) (hyA.2.2.2.symm ▸ hA3)
            (hyB.1.trans (hmB.trans (congrArg ((m.val : ℚ) * ·) hyB.2.2.2.symm)))
            (hyA.1.trans (hmA.trans (congrArg ((m.val : ℤ) * ·) hyA.2.2.2.symm)))
            (hyB.2.1.trans (hnB.trans (congrArg ((n.val : ℚ) * ·) hyB.2.2.2.symm)))
            (hyA.2.1.trans (hnA.trans (congrArg ((n.val : ℤ) * ·) hyA.2.2.2.symm)))
            (hyB.2.2.1.trans (congrArg ((o'.val : ℚ) * ·) hyB.2.2.2.symm))
            (hyA.2.2.1.trans (congrArg ((o'.val : ℤ) * ·) hyA.2.2.2.symm)))
          (fun rz hrz hU => (blpAipSuper_step_dom_of_E rz hrz hU).2.2)

/-- **Claims 3–9 (`main.tex:2281-2418`)**: `blpAipSuperInterp` is internal at arity `6` w.r.t.
`blpAipSuperDesc`. -/
theorem blpAipSuperInterp_isInternal : blpAipSuperInterp.IsInternal blpAipSuperDesc 6 := by
  have hstab := blpAipSuperInterp_isDescStable
  refine ⟨⟨by decide, hstab.1, fun F p _ hp => ?_⟩, fun R => ?_⟩
  · obtain ⟨hpB3, hpA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hp
    exact blpAipSuper_hom_dom_ind F _ p m n o rfl hpB3 hpA3 hmB hmA hnB hnA hoB hoA
  · cases R with
    | O =>
      refine ⟨by decide, hstab.2 .O, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk blpAipSuperDesc).toFun r = _ at hr
      exact ⟨r, blpAipSuper_hom_O F g hg r hr, hr⟩
    | E1 =>
      refine ⟨by decide, hstab.2 .E1, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk blpAipSuperDesc).toFun r = _ at hr
      exact ⟨r, blpAipSuper_hom_eq (by decide) F g (i := 3) (j := 4) (by decide) hg.1 hg.2 r hr, hr⟩
    | E2 =>
      refine ⟨by decide, hstab.2 .E2, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk blpAipSuperDesc).toFun r = _ at hr
      exact ⟨r, blpAipSuper_hom_eq (by decide) F g (i := 3) (j := 4) (by decide) hg.1 hg.2 r hr, hr⟩
    | E3 =>
      refine ⟨by decide, hstab.2 .E3, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk blpAipSuperDesc).toFun r = _ at hr
      exact ⟨r, blpAipSuper_hom_eq (by decide) F g (i := 3) (j := 4) (by decide) hg.1 hg.2 r hr, hr⟩
    | Ebb1 =>
      refine ⟨by decide, hstab.2 .Ebb1, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk blpAipSuperDesc).toFun r = _ at hr
      exact ⟨r, blpAipSuper_hom_eq (by decide) F g (i := 0) (j := 4) (by decide) hg.1 hg.2 r hr, hr⟩
    | Ebb2 =>
      refine ⟨by decide, hstab.2 .Ebb2, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk blpAipSuperDesc).toFun r = _ at hr
      exact ⟨r, blpAipSuper_hom_eq (by decide) F g (i := 1) (j := 4) (by decide) hg.1 hg.2 r hr, hr⟩
    | Ebb3 =>
      refine ⟨by decide, hstab.2 .Ebb3, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk blpAipSuperDesc).toFun r = _ at hr
      exact ⟨r, blpAipSuper_hom_eq (by decide) F g (i := 2) (j := 4) (by decide) hg.1 hg.2 r hr, hr⟩

end BLPAIPSuperGridBase

end Papers.arxiv_2504_04639
