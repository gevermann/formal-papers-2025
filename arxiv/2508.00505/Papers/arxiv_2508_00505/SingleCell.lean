/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Erika Ábrahám, "A Variant
   of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination",
   arXiv:2508.00505, https://arxiv.org/abs/2508.00505. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00505.Implicants
public import Papers.arxiv_2508_00505.NuCADStructure
public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-Cell Construction (Algorithms 1–3)

This module formalizes the levelwise single-cell construction machinery from Section 2.3 of
`arXiv:2508.00505` (`main.tex:532-586`):

- **Algorithm 2 (`chooseInterval`)**: isolates the real roots of `P` over `s_{[i-1]}` and selects
  the symbolic interval (section `[e, e]` or open sector `(lo, hi)`) containing `s_i`.
- **Source Note #2 (`chooseInterval_literal_spec_false`)**: proves that the literal output equality
  in `main.tex:554` (`s_{[i-1]} × I = s_{[i-1]} × {r | (s_{[i-1]}, r) ∈ C(P, s)}`) is false for
  `i ≥ 2` on `P = {x₁² + x₂² - 1}`, `s = (0, 2)` (whose fiber is `(-∞, -1) ∪ (1, ∞)`), and proves
  the exact repaired fiber characterization `chooseInterval_fiber_eq_connectedComponent`.
- **Algorithm 3 (`collinsCellProjection`)**: unconditionally realized via TauCeti's Collins
  projection `Finset.collinsProjection` and
  `TauCeti.nonempty_delineation_of_signInvariant_collinsProjection`.
- **Root-index stability over a delineated base**: proves that over any base cell `B` delineated by
  `D`, every `IndexedRootExpr` with defining polynomial in `P` evaluates uniformly to a fixed
  continuous root function `D.root j` on `B`.
- **Algorithm 1 (`constructCellSlice`, `constructCell`, `constructCellInBox`)**: iteratively
  constructs a locally cylindrical single cell `B × I'_{base+1} × ⋯ × I'_{top} ⊆ C(P, s)` (and
  inside any bounding symbolic box `box` for Algorithm 5).

## Main definitions

- `Papers.arxiv_2508_00505.chooseInterval` (Algorithm 2)
- `Papers.arxiv_2508_00505.collinsCellProjection` (Algorithm 3)
- `Papers.arxiv_2508_00505.constructCellSlice`, `Papers.arxiv_2508_00505.constructCell`
  (Algorithm 1)
- `Papers.arxiv_2508_00505.constructCellInBox` (Algorithm 5, lines 818–827)

## Main results

- `Papers.arxiv_2508_00505.chooseInterval_fiber_eq_connectedComponent`
- `Papers.arxiv_2508_00505.chooseInterval_literal_spec_false`
- `Papers.arxiv_2508_00505.collinsCellProjection_spec`
- `Papers.arxiv_2508_00505.constructCellSlice_spec`,
  `Papers.arxiv_2508_00505.constructCell_spec`,
  `Papers.arxiv_2508_00505.constructCellInBox_spec`

## References

- J. Nalbach, E. Ábrahám, *A Variant of Non-uniform Cylindrical Algebraic Decomposition for Real
  Quantifier Elimination*, SC² 2025, `arXiv:2508.00505`, Section 2.3 (`main.tex:532-586`).
- G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, LNCS 33 (1975), 134–183.
-/

public section

open Polynomial Set Topology Function

namespace Papers.arxiv_2508_00505

/-! ### Univariate root helpers and `polyLevel` -/

/-- Lifting a polynomial `q ∈ ℚ[x₁, …, xₖ]` to `ℚ[x₁, …, xₖ₊₁]` gives a constant univariate
polynomial in `xₖ₊₁`. -/
theorem toLastPoly_liftPoly {k : ℕ} (q : MvPolynomial (Fin k) ℚ) :
    toLastPoly (liftPoly q) = Polynomial.C q := by
  rw [toLastPoly_eq, liftPoly_eq_rename]
  have hcast : (Fin.castSucc : Fin k → Fin (k + 1)) = (Fin.last k).succAbove := by
    ext j
    simp [Fin.succAbove_last]
  rw [hcast]
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv'_C]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
  | mul_X a j ha =>
    simp only [map_mul, ha, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv'_X_succAbove]

/-- A polynomial of level `≤ k` maps under `toLastPoly` to `Polynomial.C (restrictPoly p)`. -/
theorem toLastPoly_eq_C_of_polyLevel_le {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℚ}
    (hp : polyLevel p ≤ k) :
    toLastPoly p = Polynomial.C (restrictPoly p) := by
  have hlift : liftPoly (restrictPoly p) = p := by
    have h1 := embedPoly_restrictPoly_of_polyLevel_le (Nat.le_succ k) hp
    have hfn : (Fin.castLE (Nat.le_succ k) : Fin k → Fin (k + 1)) = Fin.castSucc := by
      ext j; rfl
    simpa [liftPoly_eq_rename, embedPoly_eq_rename, hfn] using h1
  conv_lhs => rw [← hlift]
  exact toLastPoly_liftPoly (restrictPoly p)

/-- If `specializeLast s p` is nonzero and has a real root `r`, then `polyLevel p = k + 1`. -/
theorem polyLevel_eq_succ_of_isRoot {k : ℕ} {s : Fin k → ℝ}
    {p : MvPolynomial (Fin (k + 1)) ℚ} {r : ℝ}
    (hne : specializeLast s p ≠ 0) (hroot : (specializeLast s p).IsRoot r) :
    polyLevel p = k + 1 := by
  have hle : polyLevel p ≤ k + 1 := polyLevel_le_iff.2 fun j _ ↦ j.isLt
  by_contra hne_lev
  have hlek : polyLevel p ≤ k := by omega
  have hC : toLastPoly p = Polynomial.C (restrictPoly p) := toLastPoly_eq_C_of_polyLevel_le hlek
  have hsp : specializeLast s p = Polynomial.C (evalQ s (restrictPoly p)) := by
    rw [specializeLast_eq, hC, Polynomial.map_C]; rfl
  rw [hsp] at hne hroot
  have h0 : evalQ s (restrictPoly p) = 0 := by simpa [Polynomial.IsRoot] using hroot
  rw [h0, map_zero] at hne
  exact hne rfl

/-- Construct an `IndexedRootExpr k` evaluating to `r` at `s` whenever `r ∈ realRoots (p(s))`. -/
theorem exists_indexedRootExpr_of_mem_realRoots {k : ℕ} {s : Fin k → ℝ}
    {p : MvPolynomial (Fin (k + 1)) ℚ} {r : ℝ}
    (hr : r ∈ realRoots (specializeLast s p)) :
    ∃ e : IndexedRootExpr k, e.poly = p ∧ e.eval s = some r := by
  have hmem : r ∈ sortedRealRoots (specializeLast s p) := mem_sortedRealRoots_iff.2 hr
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
  obtain ⟨hne, hroot⟩ := mem_realRoots_iff.1 hr
  refine ⟨⟨p, polyLevel_eq_succ_of_isRoot hne hroot, idx + 1, Nat.succ_pos idx⟩, rfl, ?_⟩
  rw [indexedRootExpr_eval_eq]
  simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hidx, hget]

/-- If `q : ℝ[X]` has no real root in `Set.uIcc a b`, then `q.eval a` and `q.eval b` have the same
sign. -/
theorem sign_eval_eq_of_no_root_uIcc {q : ℝ[X]} {a b : ℝ}
    (hno : ∀ t ∈ uIcc a b, ¬ q.IsRoot t) :
    SignType.sign (q.eval a) = SignType.sign (q.eval b) := by
  have ha0 : q.eval a ≠ 0 := hno a left_mem_uIcc
  have hb0 : q.eval b ≠ 0 := hno b right_mem_uIcc
  have hcont : ContinuousOn (fun t : ℝ ↦ q.eval t) (uIcc a b) := q.continuous.continuousOn
  rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · exfalso
    have h0 : (0 : ℝ) ∈ uIcc (q.eval a) (q.eval b) := by
      rw [uIcc_of_le (le_of_lt (ha.trans hb))]
      exact ⟨le_of_lt ha, le_of_lt hb⟩
    obtain ⟨t, ht, hqt⟩ := intermediate_value_uIcc hcont h0
    exact hno t ht hqt
  · exfalso
    have h0 : (0 : ℝ) ∈ uIcc (q.eval a) (q.eval b) := by
      rw [uIcc_comm, uIcc_of_le (le_of_lt (hb.trans ha))]
      exact ⟨le_of_lt hb, le_of_lt ha⟩
    obtain ⟨t, ht, hqt⟩ := intermediate_value_uIcc hcont h0
    exact hno t ht hqt
  · rw [sign_pos ha, sign_pos hb]

/-- Every symbolic interval has an order-connected 1D real fiber at any base point `s`. -/
theorem ordConnected_symbolicInterval_fiber {k : ℕ} (I : SymbolicInterval k) (s : Fin k → ℝ) :
    (I.fiber s).OrdConnected := by
  refine ⟨fun a ha b hb r hr ↦ ?_⟩
  rw [mem_fiber_iff] at ha hb ⊢
  constructor
  · cases hlb : I.lower with
    | negInf => simp
    | finite e closed =>
      rw [hlb] at ha
      rw [lowerBound_satisfies_finite_iff] at ha ⊢
      obtain ⟨l, hev, hle⟩ := ha.1
      refine ⟨l, hev, ?_⟩
      cases closed
      · simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
        exact hle.trans_le hr.1
      · simp only [↓reduceIte] at hle ⊢
        exact hle.trans hr.1
  · cases hub : I.upper with
    | posInf => simp
    | finite e closed =>
      rw [hub] at hb
      rw [upperBound_satisfies_finite_iff] at hb ⊢
      obtain ⟨u, hev, hle⟩ := hb.2
      refine ⟨u, hev, ?_⟩
      cases closed
      · simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
        exact hr.2.trans_lt hle
      · simp only [↓reduceIte] at hle ⊢
        exact hr.2.trans hle

/-! ### Algorithm 2 (`choose_interval`, `main.tex:549-572`) -/

/-- Auxiliary lower-bound selector for `chooseInterval` in the open-sector branch. -/
private noncomputable def chooseOpenLower {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s' : Fin k → ℝ) (r₀ : ℝ) : LowerBound k := by
  classical
  let Ξ := P.biUnion fun p ↦ realRoots (specializeLast s' p)
  let loSet := Ξ.filter (· < r₀)
  if hlo : loSet.Nonempty then
    let l := loSet.max' hlo
    have hl : l ∈ Ξ := (Finset.mem_filter.1 (Finset.max'_mem loSet hlo)).1
    have hex : ∃ p ∈ P, l ∈ realRoots (specializeLast s' p) := Finset.mem_biUnion.1 hl
    let e :=
      Classical.choose (exists_indexedRootExpr_of_mem_realRoots (Classical.choose_spec hex).2)
    exact .finite e false
  else
    exact .negInf

/-- Auxiliary upper-bound selector for `chooseInterval` in the open-sector branch. -/
private noncomputable def chooseOpenUpper {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s' : Fin k → ℝ) (r₀ : ℝ) : UpperBound k := by
  classical
  let Ξ := P.biUnion fun p ↦ realRoots (specializeLast s' p)
  let hiSet := Ξ.filter (r₀ < ·)
  if hhi : hiSet.Nonempty then
    let u := hiSet.min' hhi
    have hu : u ∈ Ξ := (Finset.mem_filter.1 (Finset.min'_mem hiSet hhi)).1
    have hex : ∃ p ∈ P, u ∈ realRoots (specializeLast s' p) := Finset.mem_biUnion.1 hu
    let e :=
      Classical.choose (exists_indexedRootExpr_of_mem_realRoots (Classical.choose_spec hex).2)
    exact .finite e false
  else
    exact .posInf

/-- **Algorithm 2 (`choose_interval`, `main.tex:549-572`)**: given `P ⊆ ℚ[x₁, …, x_{k+1}]` and
`s ∈ ℝ^{k+1}`, isolates the real roots `Ξ = ⋃_{p ∈ P} realRoots(p(s_{[k]}))` and returns either the
section `[e, e]` (if `s_{k+1} ∈ Ξ`) or the open sector `(lo, hi)` bounded by the tightest roots
immediately below and above `s_{k+1}` (or `±∞`). -/
noncomputable def chooseInterval {k : ℕ} (P : Finset (MvPolynomial (Fin (k + 1)) ℚ))
    (s : Fin (k + 1) → ℝ) : SymbolicInterval k := by
  classical
  let s' : Fin k → ℝ := Fin.init s
  let r₀ : ℝ := s (Fin.last k)
  let Ξ : Finset ℝ := P.biUnion fun p ↦ realRoots (specializeLast s' p)
  if hmem : r₀ ∈ Ξ then
    have hex : ∃ p ∈ P, r₀ ∈ realRoots (specializeLast s' p) := Finset.mem_biUnion.1 hmem
    let e :=
      Classical.choose (exists_indexedRootExpr_of_mem_realRoots (Classical.choose_spec hex).2)
    exact SymbolicInterval.sectionInterval e
  else
    exact ⟨chooseOpenLower P s' r₀, chooseOpenUpper P s' r₀⟩

private theorem chooseOpenLower_spec {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s' : Fin k → ℝ) (r₀ : ℝ) :
    (∀ e c, chooseOpenLower P s' r₀ = .finite e c → c = false ∧ e.poly ∈ P) ∧
    (∀ r : ℝ, (chooseOpenLower P s' r₀).satisfies s' r ↔
      ∀ ξ ∈ P.biUnion fun p ↦ realRoots (specializeLast s' p), ξ < r₀ → ξ < r) := by
  classical
  unfold chooseOpenLower
  dsimp only
  split_ifs with hlo
  · have hl := (Finset.mem_filter.1 (Finset.max'_mem _ hlo)).1
    have hp := Classical.choose_spec (Finset.mem_biUnion.1 hl)
    have he := Classical.choose_spec (exists_indexedRootExpr_of_mem_realRoots hp.2)
    refine ⟨fun e c hEq ↦ ?_, fun r ↦ ?_⟩
    · injection hEq with heq hc
      refine ⟨hc.symm, ?_⟩
      rw [← heq, he.1]
      exact hp.1
    · rw [lowerBound_satisfies_finite_iff, he.2]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
      constructor
      · intro hlt ξ hξ hξlt
        exact lt_of_le_of_lt (Finset.le_max' _ ξ (Finset.mem_filter.2 ⟨hξ, hξlt⟩)) hlt
      · intro hall
        have hm := Finset.mem_filter.1 (Finset.max'_mem _ hlo)
        exact hall _ hm.1 hm.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hlo
    refine ⟨fun _ _ h ↦ (by cases h), fun r ↦ ?_⟩
    simp only [lowerBound_satisfies_negInf, true_iff]
    intro ξ hξ hξlt
    have hmemf : ξ ∈ (P.biUnion fun p ↦ realRoots (specializeLast s' p)).filter (· < r₀) :=
      Finset.mem_filter.2 ⟨hξ, hξlt⟩
    rw [hlo] at hmemf
    exact (Finset.notMem_empty ξ hmemf).elim

private theorem chooseOpenUpper_spec {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s' : Fin k → ℝ) (r₀ : ℝ) :
    (∀ e c, chooseOpenUpper P s' r₀ = .finite e c → c = false ∧ e.poly ∈ P) ∧
    (∀ r : ℝ, (chooseOpenUpper P s' r₀).satisfies s' r ↔
      ∀ ξ ∈ P.biUnion fun p ↦ realRoots (specializeLast s' p), r₀ < ξ → r < ξ) := by
  classical
  unfold chooseOpenUpper
  dsimp only
  split_ifs with hhi
  · have hu := (Finset.mem_filter.1 (Finset.min'_mem _ hhi)).1
    have hp := Classical.choose_spec (Finset.mem_biUnion.1 hu)
    have he := Classical.choose_spec (exists_indexedRootExpr_of_mem_realRoots hp.2)
    refine ⟨fun e c hEq ↦ ?_, fun r ↦ ?_⟩
    · injection hEq with heq hc
      refine ⟨hc.symm, ?_⟩
      rw [← heq, he.1]
      exact hp.1
    · rw [upperBound_satisfies_finite_iff, he.2]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
      constructor
      · intro hlt ξ hξ hξgt
        exact lt_of_lt_of_le hlt (Finset.min'_le _ ξ (Finset.mem_filter.2 ⟨hξ, hξgt⟩))
      · intro hall
        have hm := Finset.mem_filter.1 (Finset.min'_mem _ hhi)
        exact hall _ hm.1 hm.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hhi
    refine ⟨fun _ _ h ↦ (by cases h), fun r ↦ ?_⟩
    simp only [upperBound_satisfies_posInf, true_iff]
    intro ξ hξ hξgt
    have hmemf : ξ ∈ (P.biUnion fun p ↦ realRoots (specializeLast s' p)).filter (r₀ < ·) :=
      Finset.mem_filter.2 ⟨hξ, hξgt⟩
    rw [hhi] at hmemf
    exact (Finset.notMem_empty ξ hmemf).elim

/-- Every defining polynomial of `chooseInterval P s` belongs to `P`. -/
theorem chooseInterval_definingPolys_subset {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s : Fin (k + 1) → ℝ) :
    (chooseInterval P s).definingPolys ⊆ P := by
  classical
  unfold chooseInterval
  dsimp only
  split_ifs with hmem
  · intro q hq
    rw [SymbolicInterval.mem_definingPolys_iff] at hq
    have hp := Classical.choose_spec (Finset.mem_biUnion.1 hmem)
    have he := Classical.choose_spec (exists_indexedRootExpr_of_mem_realRoots hp.2)
    rcases hq with ⟨e', c', hlb, rfl⟩ | ⟨e', c', hub, rfl⟩
    · simp only [SymbolicInterval.sectionInterval_lower] at hlb
      injection hlb with heq _
      rw [← heq, he.1]; exact hp.1
    · simp only [SymbolicInterval.sectionInterval_upper] at hub
      injection hub with heq _
      rw [← heq, he.1]; exact hp.1
  · intro q hq
    rw [SymbolicInterval.mem_definingPolys_iff] at hq
    rcases hq with ⟨e', c', hlb, rfl⟩ | ⟨e', c', hub, rfl⟩
    · exact ((chooseOpenLower_spec P (Fin.init s) (s (Fin.last k))).1 e' c' hlb).2
    · exact ((chooseOpenUpper_spec P (Fin.init s) (s (Fin.last k))).1 e' c' hub).2

/-- `chooseInterval P s` is always either a section `[e, e]` or an open sector. -/
theorem chooseInterval_isSection_or_isOpenSector {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s : Fin (k + 1) → ℝ) :
    (chooseInterval P s).isSection ∨ (chooseInterval P s).isOpenSector = true := by
  classical
  unfold chooseInterval
  dsimp only
  split_ifs with hmem
  · exact Or.inl ⟨_, rfl⟩
  · right
    simp only [SymbolicInterval.isOpenSector_eq, Bool.and_eq_true]
    constructor
    · cases hlb : chooseOpenLower P (Fin.init s) (s (Fin.last k)) with
      | negInf => rfl
      | finite e c =>
        have hc := ((chooseOpenLower_spec P (Fin.init s) (s (Fin.last k))).1 e c hlb).1
        simp [hc]
    · cases hub : chooseOpenUpper P (Fin.init s) (s (Fin.last k)) with
      | posInf => rfl
      | finite e c =>
        have hc := ((chooseOpenUpper_spec P (Fin.init s) (s (Fin.last k))).1 e c hub).1
        simp [hc]

/-- Explicit description of the 1D fiber of `chooseInterval P s` over `Fin.init s`. -/
theorem mem_chooseInterval_fiber_iff {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s : Fin (k + 1) → ℝ) (r : ℝ) :
    r ∈ (chooseInterval P s).fiber (Fin.init s) ↔
      (s (Fin.last k) ∈ (P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p)) ∧
        r = s (Fin.last k)) ∨
      (s (Fin.last k) ∉ (P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p)) ∧
        (∀ ξ ∈ P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p),
          ξ < s (Fin.last k) → ξ < r) ∧
        (∀ ξ ∈ P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p),
          s (Fin.last k) < ξ → r < ξ)) := by
  classical
  unfold chooseInterval
  dsimp only
  split_ifs with hmem
  · have hp := Classical.choose_spec (Finset.mem_biUnion.1 hmem)
    have he := Classical.choose_spec (exists_indexedRootExpr_of_mem_realRoots hp.2)
    rw [mem_fiber_iff]
    simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
      lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, ↓reduceIte, he.2,
      Option.some.injEq, exists_eq_left']
    constructor
    · intro ⟨h1, h2⟩; exact Or.inl ⟨hmem, le_antisymm h2 h1⟩
    · rintro (⟨_, rfl⟩ | ⟨hnot, _⟩)
      · exact ⟨le_rfl, le_rfl⟩
      · exact (hnot hmem).elim
  · rw [mem_fiber_iff]
    dsimp only
    rw [(chooseOpenLower_spec P (Fin.init s) (s (Fin.last k))).2 r,
      (chooseOpenUpper_spec P (Fin.init s) (s (Fin.last k))).2 r]
    constructor
    · intro ⟨h1, h2⟩; exact Or.inr ⟨hmem, h1, h2⟩
    · rintro (⟨h1, _⟩ | ⟨_, h1, h2⟩)
      · exact (hmem h1).elim
      · exact ⟨h1, h2⟩

/-- The sample coordinate `s (Fin.last k)` always lies in `(chooseInterval P s).fiber (Fin.init s)`.
-/
theorem mem_chooseInterval_fiber_self {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s : Fin (k + 1) → ℝ) :
    s (Fin.last k) ∈ (chooseInterval P s).fiber (Fin.init s) := by
  classical
  rw [mem_chooseInterval_fiber_iff]
  by_cases h : s (Fin.last k) ∈ P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p)
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, fun _ _ hlt ↦ hlt, fun _ _ hgt ↦ hgt⟩

/-- When `chooseInterval P s` is an open sector, `s (Fin.last k)` is not a root of any
non-nullified `p ∈ P`, and any root `ξ ≤ s (Fin.last k)` forces a finite lower bound `≥ ξ`. -/
private theorem chooseInterval_open_lower_of_root_le {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {s : Fin (k + 1) → ℝ}
    (hopen : (chooseInterval P s).isOpenSector = true) {ξ : ℝ}
    (hξ : ξ ∈ P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p))
    (hle : ξ ≤ s (Fin.last k)) :
    ∃ e : IndexedRootExpr k, (chooseInterval P s).lower = .finite e false ∧
      ∃ l : ℝ, e.eval (Fin.init s) = some l ∧ ξ ≤ l ∧ l < s (Fin.last k) := by
  classical
  have hnot : s (Fin.last k) ∉ P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p) := by
    intro hmem
    unfold chooseInterval at hopen
    dsimp only at hopen
    simp only [hmem, ↓reduceDIte] at hopen
    simp at hopen
  have hlt : ξ < s (Fin.last k) := lt_of_le_of_ne hle (fun heq ↦ hnot (heq ▸ hξ))
  have hIeq : chooseInterval P s =
      ⟨chooseOpenLower P (Fin.init s) (s (Fin.last k)),
       chooseOpenUpper P (Fin.init s) (s (Fin.last k))⟩ := by
    unfold chooseInterval; dsimp only; simp only [hnot, ↓reduceDIte]
  have hlo : ((P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p)).filter
      (· < s (Fin.last k))).Nonempty := ⟨ξ, Finset.mem_filter.2 ⟨hξ, hlt⟩⟩
  rw [hIeq]
  dsimp only
  unfold chooseOpenLower
  dsimp only
  simp only [hlo, ↓reduceDIte]
  have hl := (Finset.mem_filter.1 (Finset.max'_mem _ hlo)).1
  have hp := Classical.choose_spec (Finset.mem_biUnion.1 hl)
  have he := Classical.choose_spec (exists_indexedRootExpr_of_mem_realRoots hp.2)
  refine ⟨_, rfl, _, he.2, Finset.le_max' _ ξ (Finset.mem_filter.2 ⟨hξ, hlt⟩),
    (Finset.mem_filter.1 (Finset.max'_mem _ hlo)).2⟩

/-- Symmetric upper-bound lemma: when `chooseInterval P s` is an open sector and
`ξ ≥ s (Fin.last k)` is a root, `chooseInterval P s` has a finite upper bound `u` with
`s (Fin.last k) < u ≤ ξ`. -/
private theorem chooseInterval_open_upper_of_le_root {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {s : Fin (k + 1) → ℝ}
    (hopen : (chooseInterval P s).isOpenSector = true) {ξ : ℝ}
    (hξ : ξ ∈ P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p))
    (hle : s (Fin.last k) ≤ ξ) :
    ∃ e : IndexedRootExpr k, (chooseInterval P s).upper = .finite e false ∧
      ∃ u : ℝ, e.eval (Fin.init s) = some u ∧ s (Fin.last k) < u ∧ u ≤ ξ := by
  classical
  have hnot : s (Fin.last k) ∉ P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p) := by
    intro hmem
    unfold chooseInterval at hopen
    dsimp only at hopen
    simp only [hmem, ↓reduceDIte] at hopen
    simp at hopen
  have hlt : s (Fin.last k) < ξ := lt_of_le_of_ne hle (fun heq ↦ hnot (heq.symm ▸ hξ))
  have hIeq : chooseInterval P s =
      ⟨chooseOpenLower P (Fin.init s) (s (Fin.last k)),
       chooseOpenUpper P (Fin.init s) (s (Fin.last k))⟩ := by
    unfold chooseInterval; dsimp only; simp only [hnot, ↓reduceDIte]
  have hhi : ((P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p)).filter
      (s (Fin.last k) < ·)).Nonempty := ⟨ξ, Finset.mem_filter.2 ⟨hξ, hlt⟩⟩
  rw [hIeq]
  dsimp only
  unfold chooseOpenUpper
  dsimp only
  simp only [hhi, ↓reduceDIte]
  have hu := (Finset.mem_filter.1 (Finset.min'_mem _ hhi)).1
  have hp := Classical.choose_spec (Finset.mem_biUnion.1 hu)
  have he := Classical.choose_spec (exists_indexedRootExpr_of_mem_realRoots hp.2)
  refine ⟨_, rfl, _, he.2, (Finset.mem_filter.1 (Finset.min'_mem _ hhi)).2,
    Finset.min'_le _ ξ (Finset.mem_filter.2 ⟨hξ, hlt⟩)⟩

/-- **Repaired characterization of Algorithm 2 (`choose_interval`, `main.tex:554`)**: the 1D fiber
`(chooseInterval P s).fiber (Fin.init s)` is the exact connected component of `s (Fin.last k)` in
the 1D slice `{r : ℝ | ∀ p ∈ P, sign(p(s_{[k]}, r)) = sign(p(s))}`. -/
theorem chooseInterval_fiber_eq_connectedComponent {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s : Fin (k + 1) → ℝ) :
    (chooseInterval P s).fiber (Fin.init s) =
      connectedComponentIn
        {r : ℝ | ∀ p ∈ P,
          SignType.sign (evalQ (Fin.snoc (Fin.init s) r) p) = SignType.sign (evalQ s p)}
        (s (Fin.last k)) := by
  classical
  set s' := Fin.init s
  set r₀ := s (Fin.last k)
  set S : Set ℝ :=
    {r : ℝ | ∀ p ∈ P, SignType.sign (evalQ (Fin.snoc s' r) p) = SignType.sign (evalQ s p)}
  set Ξ := P.biUnion fun p ↦ realRoots (specializeLast s' p)
  have hr₀S : r₀ ∈ S := fun p _ ↦ by simp [s', r₀, Fin.snoc_init_self]
  have hsub : (chooseInterval P s).fiber s' ⊆ S := by
    intro r hr p hp
    rw [mem_chooseInterval_fiber_iff] at hr
    rcases hr with ⟨_, rfl⟩ | ⟨hnot, hlo, hhi⟩
    · exact hr₀S p hp
    · rw [← eval_specializeLast, ← Fin.snoc_init_self s, ← eval_specializeLast]
      by_cases hzero : specializeLast s' p = 0
      · simp [s', hzero]
      · refine sign_eval_eq_of_no_root_uIcc fun t ht hroot ↦ ?_
        have htΞ : t ∈ Ξ := Finset.mem_biUnion.2 ⟨p, hp, mem_realRoots_iff.2 ⟨hzero, hroot⟩⟩
        rcases lt_trichotomy t r₀ with hlt | rfl | hgt
        · have htr : t < r := hlo t htΞ hlt
          have h1 : t < min r r₀ := lt_min htr hlt
          have h2 : min r r₀ ≤ t := ht.1
          linarith
        · exact hnot htΞ
        · have hrt : r < t := hhi t htΞ hgt
          have hmax : t ≤ max r r₀ := ht.2
          have hltmax : max r r₀ < t := max_lt hrt hgt
          linarith
  have hpre : IsPreconnected ((chooseInterval P s).fiber s') :=
    (ordConnected_symbolicInterval_fiber (chooseInterval P s) s').isPreconnected
  have hdir1 : (chooseInterval P s).fiber s' ⊆ connectedComponentIn S r₀ :=
    hpre.subset_connectedComponentIn (mem_chooseInterval_fiber_self P s) hsub
  refine Subset.antisymm hdir1 ?_
  intro r hr
  have hcc_sub : connectedComponentIn S r₀ ⊆ S := connectedComponentIn_subset S r₀
  have hcc_ord : (connectedComponentIn S r₀).OrdConnected :=
    (isPreconnected_connectedComponentIn (F := S) (x := r₀)).ordConnected
  rw [mem_chooseInterval_fiber_iff]
  by_cases hmem : r₀ ∈ Ξ
  · left
    refine ⟨hmem, ?_⟩
    obtain ⟨p, hp, hr₀p⟩ := Finset.mem_biUnion.1 hmem
    obtain ⟨hne, hroot₀⟩ := mem_realRoots_iff.1 hr₀p
    have hsub_roots : connectedComponentIn S r₀ ⊆ (realRoots (specializeLast s' p) : Set ℝ) := by
      intro t ht
      have htS := hcc_sub ht p hp
      rw [← eval_specializeLast, ← Fin.snoc_init_self s, ← eval_specializeLast] at htS
      have hqt : (specializeLast s' p).eval t = 0 := by
        rw [← sign_eq_zero_iff, htS, sign_eq_zero_iff]
        exact hroot₀
      exact mem_realRoots_iff.2 ⟨hne, hqt⟩
    by_contra hrne
    have hfin : (connectedComponentIn S r₀).Finite :=
      (realRoots (specializeLast s' p)).finite_toSet.subset hsub_roots
    have hIcc : uIcc r₀ r ⊆ connectedComponentIn S r₀ :=
      hcc_ord.uIcc_subset (mem_connectedComponentIn hr₀S) hr
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · rw [uIcc_of_ge (le_of_lt hlt)] at hIcc
      exact Set.not_infinite.2 (hfin.subset hIcc) (Set.Icc_infinite hlt)
    · rw [uIcc_of_le (le_of_lt hgt)] at hIcc
      exact Set.not_infinite.2 (hfin.subset hIcc) (Set.Icc_infinite hgt)
  · right
    refine ⟨hmem, ?_, ?_⟩
    · intro ξ hξ hξlt
      by_contra hle
      push Not at hle
      have hξS := hcc_sub (hcc_ord.out hr (mem_connectedComponentIn hr₀S) ⟨hle, le_of_lt hξlt⟩)
      obtain ⟨p, hp, hξp⟩ := Finset.mem_biUnion.1 hξ
      obtain ⟨hne, hrootξ⟩ := mem_realRoots_iff.1 hξp
      have hsp := hξS p hp
      rw [← eval_specializeLast, ← Fin.snoc_init_self s, ← eval_specializeLast] at hsp
      have hr₀root : (specializeLast s' p).IsRoot r₀ := by
        change (specializeLast s' p).eval r₀ = 0
        rw [← sign_eq_zero_iff, ← hsp, sign_eq_zero_iff]
        exact hrootξ
      exact hmem (Finset.mem_biUnion.2 ⟨p, hp, mem_realRoots_iff.2 ⟨hne, hr₀root⟩⟩)
    · intro ξ hξ hξgt
      by_contra hle
      push Not at hle
      have hξS := hcc_sub (hcc_ord.out (mem_connectedComponentIn hr₀S) hr ⟨le_of_lt hξgt, hle⟩)
      obtain ⟨p, hp, hξp⟩ := Finset.mem_biUnion.1 hξ
      obtain ⟨hne, hrootξ⟩ := mem_realRoots_iff.1 hξp
      have hsp := hξS p hp
      rw [← eval_specializeLast, ← Fin.snoc_init_self s, ← eval_specializeLast] at hsp
      have hr₀root : (specializeLast s' p).IsRoot r₀ := by
        change (specializeLast s' p).eval r₀ = 0
        rw [← sign_eq_zero_iff, ← hsp, sign_eq_zero_iff]
        exact hrootξ
      exact hmem (Finset.mem_biUnion.2 ⟨p, hp, mem_realRoots_iff.2 ⟨hne, hr₀root⟩⟩)

/-- Every point `Fin.snoc (Fin.init s) r` for `r ∈ (chooseInterval P s).fiber (Fin.init s)` belongs
to `maxSignInvariantCell P s`. -/
theorem chooseInterval_subset_maxSignInvariantCell {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s : Fin (k + 1) → ℝ) :
    ∀ r ∈ (chooseInterval P s).fiber (Fin.init s),
      Fin.snoc (Fin.init s) r ∈ maxSignInvariantCell P s := by
  intro r hr
  let g : ℝ → Fin (k + 1) → ℝ := fun t ↦ Fin.snoc (Fin.init s) t
  have hg : Continuous g := by
    refine continuous_pi fun j ↦ ?_
    refine Fin.lastCases ?_ (fun m ↦ ?_) j
    · have : (fun t : ℝ ↦ g t (Fin.last k)) = id := by ext t; simp [g]
      rw [this]; exact continuous_id
    · simpa [g] using continuous_const
  have hpre : IsPreconnected (g '' (chooseInterval P s).fiber (Fin.init s)) :=
    (ordConnected_symbolicInterval_fiber _ _).isPreconnected.image g hg.continuousOn
  have hs_mem : s ∈ g '' (chooseInterval P s).fiber (Fin.init s) :=
    ⟨s (Fin.last k), mem_chooseInterval_fiber_self P s, Fin.snoc_init_self s⟩
  have hsub : g '' (chooseInterval P s).fiber (Fin.init s) ⊆ signEqSet P s := by
    rintro _ ⟨t, ht, rfl⟩
    rw [chooseInterval_fiber_eq_connectedComponent] at ht
    exact connectedComponentIn_subset _ (s (Fin.last k)) ht
  exact hpre.subset_connectedComponentIn hs_mem hsub ⟨r, hr, rfl⟩

/-- At level `1` (`k = 0`), the literal Algorithm 2 equality holds:
`extSet Set.univ (chooseInterval P s) = maxSignInvariantCell P s`. -/
theorem chooseInterval_eq_maxSignInvariantCell_one
    (P : Finset (MvPolynomial (Fin 1) ℚ)) (s : Fin 1 → ℝ) :
    extSet Set.univ (chooseInterval P s) = maxSignInvariantCell P s := by
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have hsnoc (t : ℝ) : Fin.snoc (Fin.init s) t = e.symm t := by
    ext j
    fin_cases j
    change Fin.snoc (Fin.init s) t (Fin.last 0) = t
    exact Fin.snoc_last t (Fin.init s)
  refine Subset.antisymm ?_ ?_
  · intro y hy
    rw [mem_extSet_iff] at hy
    have hinit : Fin.init y = Fin.init s := Subsingleton.elim _ _
    have h := chooseInterval_subset_maxSignInvariantCell P s (y (Fin.last 0)) (hinit ▸ hy.2)
    rwa [← hinit, Fin.snoc_init_self] at h
  · intro y hy
    rw [mem_extSet_iff]
    refine ⟨mem_univ _, ?_⟩
    have hinit : Fin.init y = Fin.init s := Subsingleton.elim _ _
    rw [hinit, chooseInterval_fiber_eq_connectedComponent]
    have hpre : IsPreconnected (e '' maxSignInvariantCell P s) :=
      (isPreconnected_connectedComponentIn (F := signEqSet P s) (x := s)).image e
        e.continuous.continuousOn
    have hsub : e '' maxSignInvariantCell P s ⊆
        {r : ℝ | ∀ p ∈ P,
          SignType.sign (evalQ (Fin.snoc (Fin.init s) r) p) = SignType.sign (evalQ s p)} := by
      rintro _ ⟨x, hx, rfl⟩ p hp
      have heq : Fin.snoc (Fin.init s) (e x) = x := by
        rw [hsnoc]; exact e.symm_apply_apply x
      rw [heq]
      exact maxSignInvariantCell_subset_signEqSet P s hx p hp
    have hs_mem : s (Fin.last 0) ∈ e '' maxSignInvariantCell P s :=
      ⟨s, mem_maxSignInvariantCell_self P s, rfl⟩
    exact hpre.subset_connectedComponentIn hs_mem hsub ⟨y, hy, rfl⟩

/-! ### Source Note #2: Algorithm 2 literal output disproof at `i = 2` (`main.tex:554`) -/

/-- **Formalization Note disproof (Algorithm 2, `main.tex:554`)**: for `P = {x₁² + x₂² - 1}` and
`s = (0, 2) ∈ ℝ²`, the fiber `{r ∈ ℝ | (0, r) ∈ C(P, s)}` is `(-∞, -1) ∪ (1, ∞)` (disconnected,
containing `-2` and `2` but not `0`), so NO symbolic interval `I : SymbolicInterval 1` (in
particular not `chooseInterval P s`) satisfies `I.fiber (Fin.init s) = {r | (0, r) ∈ C(P, s)}`. -/
theorem chooseInterval_literal_spec_false :
    let p : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    let P : Finset (MvPolynomial (Fin 2) ℚ) := {p}
    let s : Fin 2 → ℝ := ![0, 2]
    ¬ ∃ I : SymbolicInterval 1,
        I.fiber (Fin.init s) = {r : ℝ | Fin.snoc (Fin.init s) r ∈ maxSignInvariantCell P s} := by
  classical
  dsimp only
  set p : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  set P : Finset (MvPolynomial (Fin 2) ℚ) := {p}
  set s : Fin 2 → ℝ := ![0, 2]
  have heval (x : Fin 2 → ℝ) : evalQ x p = x 0 ^ 2 + x 1 ^ 2 - 1 := by
    have hsub : evalQ x (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) =
        evalQ x (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - evalQ x 1 :=
      map_sub (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x) _ _
    have hadd : evalQ x (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) =
        evalQ x (MvPolynomial.X 0 ^ 2) + evalQ x (MvPolynomial.X 1 ^ 2) :=
      map_add (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x) _ _
    have hpow (j : Fin 2) : evalQ x (MvPolynomial.X j ^ 2) = x j ^ 2 := by
      simp [evalQ_eq_eval₂, MvPolynomial.eval₂_pow]
    rw [hsub, hadd, hpow 0, hpow 1]
    simp [evalQ_eq_eval₂]
  have hs_pos : 0 < evalQ s p := by
    rw [heval]; simp [s]
  have hmem_of_pos (x : Fin 2 → ℝ) (hx : 0 < evalQ x p) : x ∈ signEqSet P s := by
    intro q hq
    rw [Finset.mem_singleton.1 hq, sign_pos hx, sign_pos hs_pos]
  let seg1 : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ ![2 * t, 2]) '' Icc 0 1
  let seg2 : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ ![2, 2 - 4 * t]) '' Icc 0 1
  let seg3 : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ ![2 * (1 - t), -2]) '' Icc 0 1
  have hcont_pair (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t : ℝ ↦ (![f t, g t] : Fin 2 → ℝ)) := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · simpa using hf
    · simpa using hg
  have hc1 : IsPreconnected seg1 :=
    isPreconnected_Icc.image _ (hcont_pair _ _ (by fun_prop) continuous_const).continuousOn
  have hc2 : IsPreconnected seg2 :=
    isPreconnected_Icc.image _ (hcont_pair _ _ continuous_const (by fun_prop)).continuousOn
  have hc3 : IsPreconnected seg3 :=
    isPreconnected_Icc.image _ (hcont_pair _ _ (by fun_prop) continuous_const).continuousOn
  have h12 : (seg1 ∩ seg2).Nonempty :=
    ⟨![2, 2], ⟨1, ⟨by norm_num, le_rfl⟩, by ext j; fin_cases j <;> simp⟩,
      ⟨0, ⟨le_rfl, by norm_num⟩, by ext j; fin_cases j <;> simp⟩⟩
  have h23 : ((seg1 ∪ seg2) ∩ seg3).Nonempty :=
    ⟨![2, -2], Or.inr ⟨1, ⟨by norm_num, le_rfl⟩, by ext j; fin_cases j <;> norm_num⟩,
      ⟨0, ⟨le_rfl, by norm_num⟩, by ext j; fin_cases j <;> norm_num⟩⟩
  have hc123 : IsPreconnected ((seg1 ∪ seg2) ∪ seg3) := (hc1.union' h12 hc2).union' h23 hc3
  have hsub123 : (seg1 ∪ seg2) ∪ seg3 ⊆ signEqSet P s := by
    rintro x ((⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩)
    · apply hmem_of_pos; rw [heval]; simp; nlinarith
    · apply hmem_of_pos; rw [heval]; simp; nlinarith
    · apply hmem_of_pos; rw [heval]; simp; nlinarith
  have hs_in : s ∈ (seg1 ∪ seg2) ∪ seg3 :=
    Or.inl (Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, by ext j; fin_cases j <;> simp [s]⟩)
  have hneg2_in : (![0, -2] : Fin 2 → ℝ) ∈ maxSignInvariantCell P s :=
    hc123.subset_connectedComponentIn hs_in hsub123
      (Or.inr ⟨1, ⟨by norm_num, le_rfl⟩, by ext j; fin_cases j <;> norm_num⟩)
  have hsnoc_eq (r : ℝ) : Fin.snoc (Fin.init s) r = ![0, r] := by
    ext j
    fin_cases j
    · simp [s, Fin.init]
    · change Fin.snoc (Fin.init s) r (Fin.last 1) = r
      exact Fin.snoc_last r (Fin.init s)
  rintro ⟨I, hI⟩
  have h2_mem : (2 : ℝ) ∈ I.fiber (Fin.init s) := by
    rw [hI]
    change Fin.snoc (Fin.init s) 2 ∈ maxSignInvariantCell P s
    rw [hsnoc_eq]
    exact mem_maxSignInvariantCell_self P s
  have hm2_mem : (-2 : ℝ) ∈ I.fiber (Fin.init s) := by
    rw [hI]
    change Fin.snoc (Fin.init s) (-2) ∈ maxSignInvariantCell P s
    rwa [hsnoc_eq]
  have h0_mem : (0 : ℝ) ∈ I.fiber (Fin.init s) :=
    (ordConnected_symbolicInterval_fiber I (Fin.init s)).out hm2_mem h2_mem
      ⟨by norm_num, by norm_num⟩
  rw [hI] at h0_mem
  have h0_sign := maxSignInvariantCell_subset_signEqSet P s h0_mem p (Finset.mem_singleton_self p)
  rw [hsnoc_eq, heval, heval] at h0_sign
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s] at h0_sign
  have hneg : SignType.sign ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - 1) = -1 := sign_neg (by norm_num)
  have hpos : SignType.sign ((0 : ℝ) ^ 2 + (2 : ℝ) ^ 2 - 1) = 1 := sign_pos (by norm_num)
  rw [hneg, hpos] at h0_sign
  cases h0_sign

/-! ### Algorithm 3 (`compute_cell_projection`, `main.tex:575-580`) and delineability -/

/-- **Algorithm 3 (`compute_cell_projection`, `main.tex:575-580`)**: unconditionally realized via
TauCeti's Collins projection `(P.image toLastPoly).collinsProjection`. -/
noncomputable def collinsCellProjection {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) : Finset (MvPolynomial (Fin k) ℚ) := by
  classical
  exact (P.image toLastPoly).collinsProjection

/-- `collinsCellProjection` is monotone in `P`. -/
@[gcongr]
theorem collinsCellProjection_mono {k : ℕ}
    {P Q : Finset (MvPolynomial (Fin (k + 1)) ℚ)} (h : P ⊆ Q) :
    collinsCellProjection P ⊆ collinsCellProjection Q := by
  classical
  exact Finset.collinsProjection_mono (Finset.image_subset_image h)

/-- If every `q ∈ collinsCellProjection P` is sign-invariant on a preconnected base `B ⊆ ℝᵏ`, then
the family `p ∈ P ↦ (x : B ↦ specializeLast x.1 p.1)` admits a `TauCeti.Delineation` over `B`. -/
theorem nonempty_delineation_of_signInvariant_collinsCellProjection {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {B : Set (Fin k → ℝ)}
    (hB : IsPreconnected B)
    (hsign : ∀ q ∈ collinsCellProjection P, SignInvariantPoly q B) :
    Nonempty (TauCeti.Delineation fun (p : P) (x : B) ↦ specializeLast x.1 p.1) := by
  classical
  obtain ⟨D⟩ := TauCeti.nonempty_delineation_of_signInvariant_collinsProjection
    (F := P.image toLastPoly) (φ := Rat.castHom ℝ) hB hsign
  refine D.nonempty_of_forall_exists_eq ?_ ?_
  · intro p
    exact ⟨⟨toLastPoly p.1, Finset.mem_image_of_mem _ p.2⟩, fun _ ↦ rfl⟩
  · intro f
    obtain ⟨p, hp, hfp⟩ := Finset.mem_image.1 f.2
    exact ⟨⟨p, hp⟩, fun x ↦ by simp [specializeLast_eq, hfp]⟩

/-- Two strictly increasing lists of reals with the same elements are equal. -/
private theorem list_eq_of_pairwise_lt_of_mem_iff {L₁ L₂ : List ℝ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  have hnd₁ : L₁.Nodup := h₁.imp fun h ↦ ne_of_lt h
  have hnd₂ : L₂.Nodup := h₂.imp fun h ↦ ne_of_lt h
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).2 hmem
  exact hperm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (h₁.imp fun h ↦ le_of_lt h) (h₂.imp fun h ↦ le_of_lt h)

/-- Over a delineated base `B`, `sortedRealRoots (specializeLast x.1 p)` equals the image of the
fixed index list `{j | 0 < D.multiplicity ⟨p, hp⟩ j}` under `j ↦ D.root j x`, whenever `p` is
non-nullified on `B`. -/
theorem delineation_sortedRealRoots_eq_map_root {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {B : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : B) ↦ specializeLast x.1 p.1)
    {p : MvPolynomial (Fin (k + 1)) ℚ} (hp : p ∈ P)
    (hne : ∀ x : B, specializeLast x.1 p ≠ 0) (x : B) :
    sortedRealRoots (specializeLast x.1 p) =
      ((Finset.univ.filter fun j : Fin D.count ↦
        0 < D.multiplicity ⟨p, hp⟩ j).sort (· ≤ ·)).map (fun j ↦ D.root j x) := by
  classical
  set S := Finset.univ.filter fun j : Fin D.count ↦ 0 < D.multiplicity ⟨p, hp⟩ j
  set J := S.sort (· ≤ ·)
  have hP1 : (sortedRealRoots (specializeLast x.1 p)).Pairwise (· < ·) :=
    sortedRealRoots_pairwise_lt _
  have hJlt : J.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro a b ha hb hab
    exact lt_of_le_of_ne (hle a b ha hb hab)
      (fun heq ↦ hab.ne ((List.Nodup.getElem_inj_iff hnd).1 heq))
  have hP2 : (J.map fun j ↦ D.root j x).Pairwise (· < ·) :=
    List.pairwise_map.2 (hJlt.imp fun hij ↦ D.strictMono_root x hij)
  refine list_eq_of_pairwise_lt_of_mem_iff hP1 hP2 fun t ↦ ?_
  rw [mem_sortedRealRoots_iff, mem_realRoots_iff, List.mem_map]
  simp only [true_and, J, S, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ]
  rw [D.isRoot_iff (k := ⟨p, hp⟩) (hne x) t]
  tauto

/-- **Root-index stability**: over a delineated base `B`, if `e : IndexedRootExpr k` has
`e.poly ∈ P` and `e.eval x₀.1 = some r₀` at some `x₀ : B`, then there is a fixed root index
`j : Fin D.count` such that `e.eval x.1 = some (D.root j x)` for EVERY `x : B`. -/
theorem delineation_exists_root_eq_indexedRootExpr {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {B : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : B) ↦ specializeLast x.1 p.1)
    {e : IndexedRootExpr k} (he : e.poly ∈ P) {x₀ : B} {r₀ : ℝ}
    (hev : e.eval x₀.1 = some r₀) :
    ∃ j : Fin D.count, ∀ x : B, e.eval x.1 = some (D.root j x) := by
  classical
  have hne₀ : specializeLast x₀.1 e.poly ≠ 0 := by
    intro h0
    rw [indexedRootExpr_eval_eq, h0] at hev
    have : sortedRealRoots (0 : ℝ[X]) = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun r hr ↦
        (mem_realRoots_iff.1 (mem_sortedRealRoots_iff.1 hr)).1 rfl
    rw [this] at hev
    simp at hev
  have hne : ∀ x : B, specializeLast x.1 e.poly ≠ 0 := by
    rcases D.eq_zero_or_ne_zero ⟨e.poly, he⟩ with hzero | hne
    · exact (hne₀ (hzero x₀)).elim
    · exact hne
  set J := (Finset.univ.filter fun j : Fin D.count ↦
    0 < D.multiplicity ⟨e.poly, he⟩ j).sort (· ≤ ·)
  have hev₀ : (J.map fun j ↦ D.root j x₀)[e.idx - 1]? = some r₀ := by
    rw [indexedRootExpr_eval_eq, delineation_sortedRealRoots_eq_map_root D he hne x₀] at hev
    exact hev
  rw [List.getElem?_map] at hev₀
  cases hJ : J[e.idx - 1]? with
  | none => rw [hJ] at hev₀; simp at hev₀
  | some j =>
    refine ⟨j, fun x ↦ ?_⟩
    rw [indexedRootExpr_eval_eq, delineation_sortedRealRoots_eq_map_root D he hne x,
      List.getElem?_map, hJ]
    rfl

/-- Over a delineated base `B`, every `SymbolicInterval k` whose defining polynomials lie in `P`,
which is either a section or an open sector and has a nonempty fiber at some `x₀ : B`, extends `B`
to a section or open sector (`IsSectionOrSector (extSet B I)`) projecting onto `B`. -/
theorem delineation_extSet_isSectionOrSector {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {B : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : B) ↦ specializeLast x.1 p.1)
    {I : SymbolicInterval k} (hdef : I.definingPolys ⊆ P)
    (hkind : I.isSection ∨ I.isOpenSector = true)
    {x₀ : B} {r₀ : ℝ} (hr₀ : r₀ ∈ I.fiber x₀.1) :
    Fin.init '' extSet B I = B ∧ IsSectionOrSector (extSet B I) ∧
      (IsCell B → IsCell (extSet B I)) := by
  rcases hkind with ⟨e, rfl⟩ | hopen
  · rw [mem_fiber_iff] at hr₀
    simp only [SymbolicInterval.sectionInterval_lower] at hr₀
    rw [lowerBound_satisfies_finite_iff] at hr₀
    obtain ⟨l, hev, _⟩ := hr₀.1
    have heP : e.poly ∈ P :=
      hdef ((SymbolicInterval.mem_definingPolys_iff _ e.poly).2 (Or.inl ⟨e, true, rfl, rfl⟩))
    obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP hev
    have hEq : extSet B (SymbolicInterval.sectionInterval e) = sectionOver B (D.root j) := by
      ext y
      rw [mem_extSet_iff, mem_fiber_iff]
      simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
        lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, ↓reduceIte,
        mem_sectionOver_iff]
      constructor
      · rintro ⟨hyB, ⟨l₁, hl₁, hle1⟩, ⟨u₁, hu₁, hle2⟩⟩
        have h1 : D.root j ⟨Fin.init y, hyB⟩ = l₁ :=
          Option.some.inj ((hj ⟨Fin.init y, hyB⟩).symm.trans hl₁)
        have h2 : D.root j ⟨Fin.init y, hyB⟩ = u₁ :=
          Option.some.inj ((hj ⟨Fin.init y, hyB⟩).symm.trans hu₁)
        exact ⟨hyB, le_antisymm (h2 ▸ hle2) (h1 ▸ hle1)⟩
      · rintro ⟨hyB, hyl⟩
        refine ⟨hyB, ⟨D.root j ⟨Fin.init y, hyB⟩, hj ⟨Fin.init y, hyB⟩, hyl.ge⟩,
          ⟨D.root j ⟨Fin.init y, hyB⟩, hj ⟨Fin.init y, hyB⟩, hyl.le⟩⟩
    have hproj : Fin.init '' extSet B (SymbolicInterval.sectionInterval e) = B :=
      hEq ▸ image_init_sectionOver B (D.root j)
    refine ⟨hproj, isSectionOrSector_iff.2 (Or.inl ?_), fun hB ↦
      hEq ▸ isCell_sectionOver hB (D.continuous_root j)⟩
    rw [hproj]
    exact ⟨D.root j, D.continuous_root j, hEq⟩
  · rcases I with ⟨lb, ub⟩
    simp only [SymbolicInterval.isOpenSector_eq, Bool.and_eq_true] at hopen
    rw [mem_fiber_iff] at hr₀
    have hlo_ex : ∃ lo : Option (Fin D.count),
        (∀ x : B, ∀ r : ℝ, lb.satisfies x.1 r ↔ ∀ j, lo = some j → D.root j x < r) := by
      cases lb with
      | negInf => exact ⟨none, fun _ _ ↦ by simp⟩
      | finite e closed =>
        have hcl : closed = false := by cases closed <;> simp_all
        subst hcl
        rw [lowerBound_satisfies_finite_iff] at hr₀
        obtain ⟨l, hev, _⟩ := hr₀.1
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff
          ⟨.finite e false, ub⟩ e.poly).2 (Or.inl ⟨e, false, rfl, rfl⟩))
        obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP hev
        refine ⟨some j, fun x r ↦ ?_⟩
        rw [lowerBound_satisfies_finite_iff, hj x]
        simp
    have hhi_ex : ∃ hi : Option (Fin D.count),
        (∀ x : B, ∀ r : ℝ, ub.satisfies x.1 r ↔ ∀ j, hi = some j → r < D.root j x) := by
      cases ub with
      | posInf => exact ⟨none, fun _ _ ↦ by simp⟩
      | finite e closed =>
        have hcl : closed = false := by cases closed <;> simp_all
        subst hcl
        rw [upperBound_satisfies_finite_iff] at hr₀
        obtain ⟨u, hev, _⟩ := hr₀.2
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff
          ⟨lb, .finite e false⟩ e.poly).2 (Or.inr ⟨e, false, rfl, rfl⟩))
        obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP hev
        refine ⟨some j, fun x r ↦ ?_⟩
        rw [upperBound_satisfies_finite_iff, hj x]
        simp
    obtain ⟨lo, hlo⟩ := hlo_ex
    obtain ⟨hi, hhi⟩ := hhi_ex
    let loFn : Option (B → ℝ) := lo.map D.root
    let hiFn : Option (B → ℝ) := hi.map D.root
    have hloCont : ∀ f, loFn = some f → Continuous f := by
      intro f hf
      cases lo with
      | none => simp only [loFn, Option.map_none, reduceCtorEq] at hf
      | some j =>
        simp only [loFn, Option.map_some, Option.some.injEq] at hf
        subst hf
        exact D.continuous_root j
    have hhiCont : ∀ g, hiFn = some g → Continuous g := by
      intro g hg
      cases hi with
      | none => simp only [hiFn, Option.map_none, reduceCtorEq] at hg
      | some j =>
        simp only [hiFn, Option.map_some, Option.some.injEq] at hg
        subst hg
        exact D.continuous_root j
    have hlt : ∀ f g, loFn = some f → hiFn = some g → ∀ x, f x < g x := by
      intro f g hf hg x
      cases lo with
      | none => simp only [loFn, Option.map_none, reduceCtorEq] at hf
      | some j₁ =>
        cases hi with
        | none => simp only [hiFn, Option.map_none, reduceCtorEq] at hg
        | some j₂ =>
          simp only [loFn, hiFn, Option.map_some, Option.some.injEq] at hf hg
          subst hf; subst hg
          have h1 : D.root j₁ x₀ < r₀ := (hlo x₀ r₀).1 hr₀.1 j₁ rfl
          have h2 : r₀ < D.root j₂ x₀ := (hhi x₀ r₀).1 hr₀.2 j₂ rfl
          exact D.strictMono_root x ((D.strictMono_root x₀).lt_iff_lt.1 (h1.trans h2))
    have hEq : extSet B ⟨lb, ub⟩ = sectorOver B loFn hiFn := by
      ext y
      rw [mem_extSet_iff, mem_fiber_iff]
      simp only [mem_sectorOver_iff]
      constructor
      · rintro ⟨hyB, h1, h2⟩
        refine ⟨hyB, fun f hf ↦ ?_, fun g hg ↦ ?_⟩
        · cases lo with
          | none => simp only [loFn, Option.map_none, reduceCtorEq] at hf
          | some j =>
            simp only [loFn, Option.map_some, Option.some.injEq] at hf
            subst hf
            exact (hlo ⟨Fin.init y, hyB⟩ _).1 h1 j rfl
        · cases hi with
          | none => simp only [hiFn, Option.map_none, reduceCtorEq] at hg
          | some j =>
            simp only [hiFn, Option.map_some, Option.some.injEq] at hg
            subst hg
            exact (hhi ⟨Fin.init y, hyB⟩ _).1 h2 j rfl
      · rintro ⟨hyB, h1, h2⟩
        refine ⟨hyB, (hlo ⟨Fin.init y, hyB⟩ _).2 fun j hj ↦ ?_,
          (hhi ⟨Fin.init y, hyB⟩ _).2 fun j hj ↦ ?_⟩
        · exact h1 (D.root j) (by simp [loFn, hj])
        · exact h2 (D.root j) (by simp [hiFn, hj])
    have hproj : Fin.init '' extSet B ⟨lb, ub⟩ = B :=
      hEq ▸ image_init_sectorOver B loFn hiFn hlt
    refine ⟨hproj, isSectionOrSector_iff.2 (Or.inr ?_), fun hB ↦
      hEq ▸ isCell_sectorOver hB hloCont hhiCont hlt⟩
    rw [hproj]
    exact ⟨loFn, hiFn, hloCont, hhiCont, hlt, hEq⟩

/-- Over a delineated base `B` containing `Fin.init s`, `extSet B (chooseInterval P s)` is
`P`-sign-invariant. -/
theorem delineation_signInvariant_extSet_chooseInterval {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {B : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : B) ↦ specializeLast x.1 p.1)
    {s : Fin (k + 1) → ℝ} (hsB : Fin.init s ∈ B) :
    ∀ p ∈ P, SignInvariantPoly p (extSet B (chooseInterval P s)) := by
  classical
  set I := chooseInterval P s
  set x₀ : B := ⟨Fin.init s, hsB⟩
  set r₀ : ℝ := s (Fin.last k)
  have hdef : I.definingPolys ⊆ P := chooseInterval_definingPolys_subset P s
  have hroot_mem (j : Fin D.count) :
      D.root j x₀ ∈ P.biUnion fun p ↦ realRoots (specializeLast x₀.1 p) := by
    obtain ⟨⟨p, hp⟩, hpos⟩ := D.exists_multiplicity_pos j
    have ⟨hne, hrt⟩ := (D.multiplicity_pos_iff x₀).1 hpos
    exact Finset.mem_biUnion.2 ⟨p, hp, mem_realRoots_iff.2 ⟨hne, hrt⟩⟩
  rcases chooseInterval_isSection_or_isOpenSector P s with ⟨e, hIeq⟩ | hopen
  · have hr₀ := mem_chooseInterval_fiber_self P s
    rw [hIeq, mem_fiber_iff] at hr₀
    simp only [SymbolicInterval.sectionInterval_lower] at hr₀
    rw [lowerBound_satisfies_finite_iff] at hr₀
    obtain ⟨l, hev, _⟩ := hr₀.1
    have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
      (Or.inl ⟨e, true, by change (chooseInterval P s).lower = _; rw [hIeq]; rfl, rfl⟩))
    obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x₀) hev
    intro p hp
    refine TauCeti.signInvariant_def.2 fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hsec (y : Fin (k + 1) → ℝ) (hy : y ∈ extSet B I) :
        ∃ hyB : Fin.init y ∈ B, ((⟨Fin.init y, hyB⟩ : B), y (Fin.last k)) ∈
          TauCeti.sectionSet D.root j := by
      rw [mem_extSet_iff] at hy
      dsimp only [I] at hy
      rw [hIeq, mem_fiber_iff] at hy
      simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
        lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, ↓reduceIte] at hy
      obtain ⟨hyB, ⟨l₁, hl₁, hle1⟩, ⟨u₁, hu₁, hle2⟩⟩ := hy
      have h1 : D.root j ⟨Fin.init y, hyB⟩ = l₁ :=
        Option.some.inj ((hj ⟨Fin.init y, hyB⟩).symm.trans hl₁)
      have h2 : D.root j ⟨Fin.init y, hyB⟩ = u₁ :=
        Option.some.inj ((hj ⟨Fin.init y, hyB⟩).symm.trans hu₁)
      exact ⟨hyB, TauCeti.mem_sectionSet.2 (le_antisymm (h1 ▸ hle1) (h2 ▸ hle2))⟩
    obtain ⟨hy₁B, hz₁⟩ := hsec y₁ hy₁
    obtain ⟨hy₂B, hz₂⟩ := hsec y₂ hy₂
    have hsi := TauCeti.signInvariant_def.1 (D.signInvariant_sectionSet ⟨p, hp⟩ j) _ hz₁ _ hz₂
    simpa [eval_specializeLast, Fin.snoc_init_self] using hsi
  · have hcov : (x₀, r₀) ∈ (⋃ i, TauCeti.sectionSet D.root i) ∪
        ⋃ m, TauCeti.sectorSet D.root m := by
      rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet
        fun x ↦ (D.strictMono_root x).monotone]
      exact mem_univ _
    have hnot : r₀ ∉ P.biUnion fun p ↦ realRoots (specializeLast x₀.1 p) := by
      intro hmem
      unfold chooseInterval at hopen
      dsimp only at hopen
      have hmem' : s (Fin.last k) ∈
          P.biUnion fun p ↦ realRoots (specializeLast (Fin.init s) p) := hmem
      simp only [hmem', ↓reduceDIte] at hopen
      simp at hopen
    rcases hcov with hsec | hsec
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hsec
      have hjeq : D.root j x₀ = r₀ := TauCeti.mem_sectionSet.1 hj
      exact (hnot (hjeq ▸ hroot_mem j)).elim
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hsec
      rw [TauCeti.mem_sectorSet_iff_of_monotone fun x ↦ (D.strictMono_root x).monotone] at hm
      have hm_all (y : Fin (k + 1) → ℝ) (hy : y ∈ extSet B I) :
          ∃ hyB : Fin.init y ∈ B,
            ((⟨Fin.init y, hyB⟩ : B), y (Fin.last k)) ∈ TauCeti.sectorSet D.root m := by
        rw [mem_extSet_iff, mem_fiber_iff] at hy
        obtain ⟨hyB, hylo, hyhi⟩ := hy
        refine ⟨hyB, (TauCeti.mem_sectorSet_iff_of_monotone
          fun x ↦ (D.strictMono_root x).monotone).2 ⟨?_, ?_⟩⟩
        · intro j hj
          have hjlt : D.root j x₀ < r₀ := hm.1 j hj
          obtain ⟨e, hlb, l, hel, hle, _⟩ :=
            chooseInterval_open_lower_of_root_le hopen (hroot_mem j) (le_of_lt hjlt)
          have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
            (Or.inl ⟨e, false, hlb, rfl⟩))
          obtain ⟨j', hj'⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x₀) hel
          have hj'₀ : D.root j' x₀ = l := Option.some.inj ((hj' x₀).symm.trans hel)
          have hjj' : j ≤ j' := (D.strictMono_root x₀).le_iff_le.1 (hj'₀.symm ▸ hle)
          rw [hlb, lowerBound_satisfies_finite_iff] at hylo
          obtain ⟨ly, hly, hly_lt⟩ := hylo
          simp only [Bool.false_eq_true, ↓reduceIte] at hly_lt
          have hly_eq : D.root j' ⟨Fin.init y, hyB⟩ = ly :=
            Option.some.inj ((hj' ⟨Fin.init y, hyB⟩).symm.trans hly)
          exact ((D.strictMono_root ⟨Fin.init y, hyB⟩).monotone hjj').trans_lt (hly_eq ▸ hly_lt)
        · intro j hj
          have hjgt : r₀ < D.root j x₀ := hm.2 j hj
          obtain ⟨e, hub, u, heu, _, hle⟩ :=
            chooseInterval_open_upper_of_le_root hopen (hroot_mem j) (le_of_lt hjgt)
          have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
            (Or.inr ⟨e, false, hub, rfl⟩))
          obtain ⟨j', hj'⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x₀) heu
          have hj'₀ : D.root j' x₀ = u := Option.some.inj ((hj' x₀).symm.trans heu)
          have hjj' : j' ≤ j := (D.strictMono_root x₀).le_iff_le.1 (hj'₀.symm ▸ hle)
          rw [hub, upperBound_satisfies_finite_iff] at hyhi
          obtain ⟨uy, huy, huy_lt⟩ := hyhi
          simp only [Bool.false_eq_true, ↓reduceIte] at huy_lt
          have huy_eq : D.root j' ⟨Fin.init y, hyB⟩ = uy :=
            Option.some.inj ((hj' ⟨Fin.init y, hyB⟩).symm.trans huy)
          exact (huy_eq ▸ huy_lt).trans_le ((D.strictMono_root ⟨Fin.init y, hyB⟩).monotone hjj')
      intro p hp
      refine TauCeti.signInvariant_def.2 fun y₁ hy₁ y₂ hy₂ ↦ ?_
      obtain ⟨hy₁B, hz₁⟩ := hm_all y₁ hy₁
      obtain ⟨hy₂B, hz₂⟩ := hm_all y₂ hy₂
      have hsi := TauCeti.signInvariant_def.1 (D.signInvariant_sectorSet ⟨p, hp⟩ m) _ hz₁ _ hz₂
      simpa [eval_specializeLast, Fin.snoc_init_self] using hsi

/-- **Soundness of Algorithm 3 (`compute_cell_projection`, `main.tex:575-580`)**:
for any `P ⊆ ℚ[x₁, …, x_{k+1}]` and `s ∈ ℝ^{k+1}`, let `I := chooseInterval P s` and
`Q := collinsCellProjection P`. Then for any connected cell
`B ⊆ maxSignInvariantCell Q (Fin.init s)` containing `Fin.init s`:
1. `s ∈ extSet B I`,
2. `Fin.init '' extSet B I = B`,
3. `extSet B I` is a connected section or open sector (`IsCell` and `IsSectionOrSector`),
4. `extSet B I ⊆ maxSignInvariantCell P s`. -/
theorem collinsCellProjection_spec {k : ℕ}
    (P : Finset (MvPolynomial (Fin (k + 1)) ℚ)) (s : Fin (k + 1) → ℝ)
    {B : Set (Fin k → ℝ)} (hBcell : IsCell B) (hsB : Fin.init s ∈ B)
    (hBsub : B ⊆ maxSignInvariantCell (collinsCellProjection P) (Fin.init s)) :
    let I := chooseInterval P s
    s ∈ extSet B I ∧
      Fin.init '' extSet B I = B ∧
      IsCell (extSet B I) ∧
      IsSectionOrSector (extSet B I) ∧
      extSet B I ⊆ maxSignInvariantCell P s := by
  dsimp only
  have hsign : ∀ q ∈ collinsCellProjection P, SignInvariantPoly q B := by
    intro q hq
    refine TauCeti.signInvariant_def.2 fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have h1 := maxSignInvariantCell_subset_signEqSet _ (Fin.init s) (hBsub hx₁) q hq
    have h2 := maxSignInvariantCell_subset_signEqSet _ (Fin.init s) (hBsub hx₂) q hq
    exact h1.trans h2.symm
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsCellProjection hBcell.isPreconnected
    hsign
  have hs_in : s ∈ extSet B (chooseInterval P s) :=
    (mem_extSet_iff B (chooseInterval P s) s).2 ⟨hsB, mem_chooseInterval_fiber_self P s⟩
  obtain ⟨hproj, hss, hcell_fn⟩ := delineation_extSet_isSectionOrSector D
    (chooseInterval_definingPolys_subset P s)
    (chooseInterval_isSection_or_isOpenSector P s)
    (x₀ := ⟨Fin.init s, hsB⟩) (mem_chooseInterval_fiber_self P s)
  have hcell : IsCell (extSet B (chooseInterval P s)) := hcell_fn hBcell
  have hsi := delineation_signInvariant_extSet_chooseInterval D hsB
  have hsub : extSet B (chooseInterval P s) ⊆ maxSignInvariantCell P s := by
    refine hcell.isPreconnected.subset_connectedComponentIn hs_in fun y hy p hp ↦ ?_
    exact TauCeti.signInvariant_def.1 (hsi p hp) y hy s hs_in
  exact ⟨hs_in, hproj, hcell, hss, hsub⟩

/-- Over a delineated base `B`, if `I` has `I.definingPolys ⊆ P` and `s ∈ extSet B I`, then
`extSet B (chooseInterval P s) ⊆ extSet B I` (ensuring Algorithm 5 stays inside `R`). -/
theorem delineation_extSet_chooseInterval_subset {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {B : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : B) ↦ specializeLast x.1 p.1)
    {I : SymbolicInterval k} (hdef : I.definingPolys ⊆ P)
    {s : Fin (k + 1) → ℝ} (hs : s ∈ extSet B I) :
    extSet B (chooseInterval P s) ⊆ extSet B I := by
  classical
  set I' := chooseInterval P s
  rw [mem_extSet_iff] at hs
  obtain ⟨hsB, hsfib⟩ := hs
  set x₀ : B := ⟨Fin.init s, hsB⟩
  set r₀ : ℝ := s (Fin.last k)
  have hdef' : I'.definingPolys ⊆ P := chooseInterval_definingPolys_subset P s
  have hroot_mem (j : Fin D.count) :
      D.root j x₀ ∈ P.biUnion fun p ↦ realRoots (specializeLast x₀.1 p) := by
    obtain ⟨⟨p, hp⟩, hpos⟩ := D.exists_multiplicity_pos j
    have ⟨hne, hrt⟩ := (D.multiplicity_pos_iff x₀).1 hpos
    exact Finset.mem_biUnion.2 ⟨p, hp, mem_realRoots_iff.2 ⟨hne, hrt⟩⟩
  intro y hy
  rw [mem_extSet_iff] at hy ⊢
  obtain ⟨hyB, hyfib⟩ := hy
  refine ⟨hyB, (mem_fiber_iff I _ _).2 ⟨?_, ?_⟩⟩
  · -- Lower bound of `I`:
    cases hlb : I.lower with
    | negInf => simp
    | finite e c =>
      rw [mem_fiber_iff, hlb, lowerBound_satisfies_finite_iff] at hsfib
      obtain ⟨l₀, hel₀, hl₀_cmp⟩ := hsfib.1
      have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
        (Or.inl ⟨e, c, hlb, rfl⟩))
      obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x₀) hel₀
      have hj₀ : D.root j x₀ = l₀ := Option.some.inj ((hj x₀).symm.trans hel₀)
      rw [lowerBound_satisfies_finite_iff]
      refine ⟨D.root j ⟨Fin.init y, hyB⟩, hj ⟨Fin.init y, hyB⟩, ?_⟩
      rcases chooseInterval_isSection_or_isOpenSector P s with ⟨e₀, hsec⟩ | hopen
      · have hr₀f := mem_chooseInterval_fiber_self P s
        dsimp only [I'] at hyfib
        rw [hsec, mem_fiber_iff] at hr₀f hyfib
        simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
          lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff,
          ↓reduceIte] at hr₀f hyfib
        obtain ⟨⟨l', hel', h1⟩, ⟨u', heu', h2⟩⟩ := hr₀f
        have hl'eq : l' = r₀ := by
          rw [hel'] at heu'
          have := Option.some.inj heu'
          linarith
        have he₀P : e₀.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff I' e₀.poly).2
          (Or.inl ⟨e₀, true, by change (chooseInterval P s).lower = _; rw [hsec]; rfl, rfl⟩))
        obtain ⟨j', hj'⟩ := delineation_exists_root_eq_indexedRootExpr D he₀P (x₀ := x₀) hel'
        have hj'₀ : D.root j' x₀ = r₀ := hl'eq ▸ Option.some.inj ((hj' x₀).symm.trans hel')
        obtain ⟨⟨ly', hly', hly1⟩, ⟨uy', huy', huy2⟩⟩ := hyfib
        have hj'y : D.root j' ⟨Fin.init y, hyB⟩ = ly' :=
          Option.some.inj ((hj' ⟨Fin.init y, hyB⟩).symm.trans hly')
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at hl₀_cmp ⊢
          have hjj' : j < j' :=
            (D.strictMono_root x₀).lt_iff_lt.1 (by rw [hj₀, hj'₀]; exact hl₀_cmp)
          exact (D.strictMono_root ⟨Fin.init y, hyB⟩ hjj').trans_le
            (by dsimp only; rw [hj'y]; exact hly1)
        · simp only [↓reduceIte] at hl₀_cmp ⊢
          have hjj' : j ≤ j' :=
            (D.strictMono_root x₀).le_iff_le.1 (by rw [hj₀, hj'₀]; exact hl₀_cmp)
          exact ((D.strictMono_root ⟨Fin.init y, hyB⟩).monotone hjj').trans
            (by rw [hj'y]; exact hly1)
      · have hjle_r₀ : D.root j x₀ ≤ r₀ := by
          rw [hj₀]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl₀_cmp
          · exact le_of_lt hl₀_cmp
          · exact hl₀_cmp
        obtain ⟨e', hlb', l', hel', hle_l', _⟩ :=
          chooseInterval_open_lower_of_root_le hopen (hroot_mem j) hjle_r₀
        have he'P : e'.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff I' e'.poly).2
          (Or.inl ⟨e', false, hlb', rfl⟩))
        obtain ⟨j', hj'⟩ := delineation_exists_root_eq_indexedRootExpr D he'P (x₀ := x₀) hel'
        have hj'₀ : D.root j' x₀ = l' := Option.some.inj ((hj' x₀).symm.trans hel')
        have hjj' : j ≤ j' := (D.strictMono_root x₀).le_iff_le.1 (hj'₀.symm ▸ hle_l')
        rw [mem_fiber_iff, hlb', lowerBound_satisfies_finite_iff] at hyfib
        obtain ⟨ly', hly', hly_lt⟩ := hyfib.1
        simp only [Bool.false_eq_true, ↓reduceIte] at hly_lt
        have hj'y : D.root j' ⟨Fin.init y, hyB⟩ = ly' :=
          Option.some.inj ((hj' ⟨Fin.init y, hyB⟩).symm.trans hly')
        have hstrict : D.root j ⟨Fin.init y, hyB⟩ < y (Fin.last k) :=
          ((D.strictMono_root ⟨Fin.init y, hyB⟩).monotone hjj').trans_lt
            (by rw [hj'y]; exact hly_lt)
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hstrict
        · exact le_of_lt hstrict
  · -- Upper bound of `I`:
    cases hub : I.upper with
    | posInf => simp
    | finite e c =>
      rw [mem_fiber_iff, hub, upperBound_satisfies_finite_iff] at hsfib
      obtain ⟨u₀, heu₀, hu₀_cmp⟩ := hsfib.2
      have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
        (Or.inr ⟨e, c, hub, rfl⟩))
      obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x₀) heu₀
      have hj₀ : D.root j x₀ = u₀ := Option.some.inj ((hj x₀).symm.trans heu₀)
      rw [upperBound_satisfies_finite_iff]
      refine ⟨D.root j ⟨Fin.init y, hyB⟩, hj ⟨Fin.init y, hyB⟩, ?_⟩
      rcases chooseInterval_isSection_or_isOpenSector P s with ⟨e₀, hsec⟩ | hopen
      · have hr₀f := mem_chooseInterval_fiber_self P s
        dsimp only [I'] at hyfib
        rw [hsec, mem_fiber_iff] at hr₀f hyfib
        simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
          lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff,
          ↓reduceIte] at hr₀f hyfib
        obtain ⟨⟨l', hel', h1⟩, ⟨u', heu', h2⟩⟩ := hr₀f
        have hu'eq : u' = r₀ := by
          rw [hel'] at heu'
          have := Option.some.inj heu'
          linarith
        have he₀P : e₀.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff I' e₀.poly).2
          (Or.inr ⟨e₀, true, by change (chooseInterval P s).upper = _; rw [hsec]; rfl, rfl⟩))
        obtain ⟨j', hj'⟩ := delineation_exists_root_eq_indexedRootExpr D he₀P (x₀ := x₀) heu'
        have hj'₀ : D.root j' x₀ = r₀ := hu'eq ▸ Option.some.inj ((hj' x₀).symm.trans heu')
        obtain ⟨_, ⟨uy', huy', huy2⟩⟩ := hyfib
        have hj'y : D.root j' ⟨Fin.init y, hyB⟩ = uy' :=
          Option.some.inj ((hj' ⟨Fin.init y, hyB⟩).symm.trans huy')
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at hu₀_cmp ⊢
          have hjj' : j' < j :=
            (D.strictMono_root x₀).lt_iff_lt.1 (by rw [hj₀, hj'₀]; exact hu₀_cmp)
          exact (by rw [hj'y]; exact huy2 : y (Fin.last k) ≤ D.root j' ⟨Fin.init y, hyB⟩).trans_lt
            (D.strictMono_root ⟨Fin.init y, hyB⟩ hjj')
        · simp only [↓reduceIte] at hu₀_cmp ⊢
          have hjj' : j' ≤ j :=
            (D.strictMono_root x₀).le_iff_le.1 (by rw [hj₀, hj'₀]; exact hu₀_cmp)
          exact (by rw [hj'y]; exact huy2 : y (Fin.last k) ≤ D.root j' ⟨Fin.init y, hyB⟩).trans
            ((D.strictMono_root ⟨Fin.init y, hyB⟩).monotone hjj')
      · have hr₀_le_j : r₀ ≤ D.root j x₀ := by
          rw [hj₀]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu₀_cmp
          · exact le_of_lt hu₀_cmp
          · exact hu₀_cmp
        obtain ⟨e', hub', u', heu', _, hle_u'⟩ :=
          chooseInterval_open_upper_of_le_root hopen (hroot_mem j) hr₀_le_j
        have he'P : e'.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff I' e'.poly).2
          (Or.inr ⟨e', false, hub', rfl⟩))
        obtain ⟨j', hj'⟩ := delineation_exists_root_eq_indexedRootExpr D he'P (x₀ := x₀) heu'
        have hj'₀ : D.root j' x₀ = u' := Option.some.inj ((hj' x₀).symm.trans heu')
        have hjj' : j' ≤ j := (D.strictMono_root x₀).le_iff_le.1 (hj'₀.symm ▸ hle_u')
        rw [mem_fiber_iff, hub', upperBound_satisfies_finite_iff] at hyfib
        obtain ⟨uy', huy', huy_lt⟩ := hyfib.2
        simp only [Bool.false_eq_true, ↓reduceIte] at huy_lt
        have hj'y : D.root j' ⟨Fin.init y, hyB⟩ = uy' :=
          Option.some.inj ((hj' ⟨Fin.init y, hyB⟩).symm.trans huy')
        have hstrict : y (Fin.last k) < D.root j ⟨Fin.init y, hyB⟩ :=
          (by rw [hj'y]; exact huy_lt : y (Fin.last k) < D.root j' ⟨Fin.init y, hyB⟩).trans_le
            ((D.strictMono_root ⟨Fin.init y, hyB⟩).monotone hjj')
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hstrict
        · exact le_of_lt hstrict

/-! ### Algorithm 1 (`construct_cell`, `main.tex:535-547`) and box-constrained slice -/

/-- Predicate asserting that every symbolic interval in a `SymbolicBox` is a section or an open
sector. -/
def SymbolicBox.AllSectionOrOpenSector {base : ℕ} :
    {top : ℕ} → SymbolicBox base top → Prop
  | _, .nil => True
  | _, .snoc init last =>
      init.AllSectionOrOpenSector ∧ (last.isSection ∨ last.isOpenSector = true)

/-- **Algorithm 1 slice (`constructCellSlice`)**: runs the downward loop of Algorithm 1
(`main.tex:542-545`) from `top` down to `base`, returning `(box', P_base)` where `box'` is a
`SymbolicBox base top` and `P_base ⊆ ℚ[x₁, …, x_{base}]` is the accumulated Collins projection. -/
noncomputable def constructCellSlice (base : ℕ) :
    {top : ℕ} → (h : base ≤ top) → Finset (MvPolynomial (Fin top) ℚ) → (Fin top → ℝ) →
    SymbolicBox base top × Finset (MvPolynomial (Fin base) ℚ)
  | top, h, P, s =>
      if hlt : base < top then
        match top, h, hlt, P, s with
        | _ + 1, _, hlt', P', s' =>
            let I := chooseInterval P' s'
            let P_proj := collinsCellProjection P'
            let res := constructCellSlice base (Nat.lt_succ_iff.mp hlt') P_proj (Fin.init s')
            (.snoc res.1 I, res.2)
      else
        have heq : base = top := le_antisymm h (Nat.le_of_not_lt hlt)
        (heq ▸ .nil, heq ▸ P)

/-- **Algorithm 1 (`construct_cell`, `main.tex:535-547`)**: builds a full symbolic box
`I₁ × ⋯ × Iₙ ⊆ C(P, s)` containing `s ∈ ℝⁿ`. -/
noncomputable def constructCell {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℚ)) (s : Fin n → ℝ) :
    SymbolicBox 0 n :=
  (constructCellSlice 0 (Nat.zero_le n) P s).1

/-- **Soundness of `constructCellSlice`**: for any connected cell
`B ⊆ maxSignInvariantCell P_base (projPrefix base h s)` containing `projPrefix base h s`, the box
`box.boxSet B` contains `s`, projects onto `B`, is a connected locally-cylindrical-above-`base`
cell, has all intervals sections or open sectors, and satisfies `box.boxSet B ⊆ C(P, s)`. -/
theorem constructCellSlice_spec (base : ℕ) :
    ∀ {top : ℕ} (h : base ≤ top) (P : Finset (MvPolynomial (Fin top) ℚ)) (s : Fin top → ℝ)
      {B : Set (Fin base → ℝ)},
      IsCell B → projPrefix base h s ∈ B →
      B ⊆ maxSignInvariantCell (constructCellSlice base h P s).2 (projPrefix base h s) →
      let box := (constructCellSlice base h P s).1
      s ∈ box.boxSet B ∧
        projSet base h (box.boxSet B) = B ∧
        IsCell (box.boxSet B) ∧
        IsLocallyCylindricalAbove base h (box.boxSet B) ∧
        box.AllSectionOrOpenSector ∧
        box.boxSet B ⊆ maxSignInvariantCell P s
  | top, h, P, s, B, hBcell, hsB, hBsub => by
    by_cases hlt : base < top
    · cases top with
      | zero => omega
      | succ k =>
        have hle : base ≤ k := Nat.lt_succ_iff.mp hlt
        have hunf : constructCellSlice base h P s =
            (.snoc (constructCellSlice base hle (collinsCellProjection P) (Fin.init s)).1
              (chooseInterval P s),
             (constructCellSlice base hle (collinsCellProjection P) (Fin.init s)).2) := by
          conv_lhs => unfold constructCellSlice
          simp [hlt]
        have hproj_s : projPrefix base hle (Fin.init s) = projPrefix base h s := by
          rw [← projPrefix_eq_init, projPrefix_comp]
        rw [hunf] at hBsub ⊢
        dsimp only at hBsub ⊢
        rw [SymbolicBox.boxSet_snoc]
        obtain ⟨hs_k, hproj_k, hcell_k, hloc_k, hall_k, hsub_k⟩ :=
          constructCellSlice_spec base hle (collinsCellProjection P) (Fin.init s) hBcell
            (hproj_s.symm ▸ hsB) (hproj_s.symm ▸ hBsub)
        set Bk := (constructCellSlice base hle (collinsCellProjection P) (Fin.init s)).1.boxSet B
        obtain ⟨hs_top, hinit_top, hcell_top, hss_top, hsub_top⟩ :=
          collinsCellProjection_spec P s hcell_k hs_k hsub_k
        refine ⟨hs_top, ?_, hcell_top, ?_, ⟨hall_k, chooseInterval_isSection_or_isOpenSector P s⟩,
          hsub_top⟩
        · have hinit' : Fin.init '' extSet Bk (chooseInterval P s) =
              projSet k (Nat.le_succ k) (extSet Bk (chooseInterval P s)) := by
            ext x; simp [projSet_eq_image, projPrefix_eq_init]
          rw [← projSet_comp hle (Nat.le_succ k), ← hinit', hinit_top, hproj_k]
        · exact (isLocallyCylindricalAbove_succ_iff hle _).2 ⟨hss_top, hinit_top.symm ▸ hloc_k⟩
    · have heq : base = top := le_antisymm h (Nat.le_of_not_lt hlt)
      subst heq
      have hunf : constructCellSlice base le_rfl P s = (.nil, P) := by
        conv_lhs => unfold constructCellSlice
        simp
      rw [hunf] at hBsub ⊢
      dsimp only [SymbolicBox.AllSectionOrOpenSector] at hBsub ⊢
      rw [SymbolicBox.boxSet_nil]
      simp only [projPrefix_self] at hsB hBsub
      exact ⟨hsB, by simp, hBcell, (isLocallyCylindricalAbove_self B).2 trivial, trivial, hBsub⟩

/-- **Soundness of Algorithm 1 (`construct_cell`, `main.tex:535-547`)**: for any
`P ⊆ ℚ[x₁, …, xₙ]` and `s ∈ ℝⁿ`, `box := constructCell P s` defines a connected,
rational-semialgebraic, locally cylindrical cell `R = box.boxSet Set.univ` with
`s ∈ R ⊆ maxSignInvariantCell P s`. -/
theorem constructCell_spec {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℚ)) (s : Fin n → ℝ) :
    let R := (constructCell P s).boxSet Set.univ
    s ∈ R ∧ IsCell R ∧ IsQSemialgebraic R ∧ IsLocallyCylindrical R ∧
      R ⊆ maxSignInvariantCell P s := by
  dsimp only
  have hBcell : IsCell (Set.univ : Set (Fin 0 → ℝ)) :=
    ⟨⟨0, mem_univ _⟩, isPreconnected_univ⟩
  have hBsub : (Set.univ : Set (Fin 0 → ℝ)) ⊆
      maxSignInvariantCell (constructCellSlice 0 (Nat.zero_le n) P s).2
        (projPrefix 0 (Nat.zero_le n) s) := by
    intro x _
    have hx : x = projPrefix 0 (Nat.zero_le n) s := Subsingleton.elim _ _
    rw [hx]
    exact mem_maxSignInvariantCell_self _ _
  obtain ⟨hs, -, hcell, hloc, -, hsub⟩ :=
    constructCellSlice_spec 0 (Nat.zero_le n) P s hBcell (mem_univ _) hBsub
  exact ⟨hs, hcell, isQSemialgebraic_boxSet isQSemialgebraic_univ _,
    hloc.to_isLocallyCylindrical, hsub⟩

/-- **Box-constrained single-cell construction (Algorithm 5, lines 818–827, `main.tex:818-827`)**:
given a bounding box `box : SymbolicBox base top`, polynomials `P ⊆ ℚ[x₁, …, x_{top}]`, and sample
`r ∈ ℝ^{top}`, adds each level's `last.definingPolys` directly at its own level (matching the
levelwise semantics of lines 818–827) and constructs `(box', P_base)`. -/
noncomputable def constructCellInBox {base : ℕ} :
    {top : ℕ} → SymbolicBox base top → Finset (MvPolynomial (Fin top) ℚ) → (Fin top → ℝ) →
    SymbolicBox base top × Finset (MvPolynomial (Fin base) ℚ)
  | _, .nil, P, _ => (.nil, P)
  | _, .snoc init last, P, r =>
      let P_cur := P ∪ last.definingPolys
      let I' := chooseInterval P_cur r
      let P_proj := collinsCellProjection P_cur
      let res := constructCellInBox init P_proj (Fin.init r)
      (.snoc res.1 I', res.2)

/-- Unfolding `constructCellInBox` on `SymbolicBox.nil`. -/
@[simp]
theorem constructCellInBox_nil {base : ℕ} (P : Finset (MvPolynomial (Fin base) ℚ))
    (r : Fin base → ℝ) :
    constructCellInBox (.nil : SymbolicBox base base) P r = (.nil, P) := by
  rfl

/-- Unfolding `constructCellInBox` on `SymbolicBox.snoc`. -/
theorem constructCellInBox_snoc {base k : ℕ} (init : SymbolicBox base k)
    (last : SymbolicInterval k) (P : Finset (MvPolynomial (Fin (k + 1)) ℚ))
    (r : Fin (k + 1) → ℝ) :
    constructCellInBox (init.snoc last) P r =
      let P_cur := P ∪ last.definingPolys
      let res := constructCellInBox init (collinsCellProjection P_cur) (Fin.init r)
      (.snoc res.1 (chooseInterval P_cur r), res.2) := by
  rfl

/-- **Soundness of `constructCellInBox`**: if
`B ⊆ maxSignInvariantCell P_base (projPrefix base h r)` is a connected cell containing
`projPrefix base h r`, and `r ∈ box.boxSet B`, then:
1. `r ∈ box'.boxSet B`,
2. `box'.boxSet B ⊆ box.boxSet B`,
3. `box'.boxSet B ⊆ maxSignInvariantCell P r`,
4. `projSet base h (box'.boxSet B) = B`,
5. `IsCell (box'.boxSet B)`, `IsLocallyCylindricalAbove base h (box'.boxSet B)`, and
   `box'.AllSectionOrOpenSector`. -/
theorem constructCellInBox_spec {base : ℕ} :
    ∀ {top : ℕ} (box : SymbolicBox base top) (P : Finset (MvPolynomial (Fin top) ℚ))
      (r : Fin top → ℝ) {B : Set (Fin base → ℝ)},
      IsCell B → projPrefix base box.le_top r ∈ B → r ∈ box.boxSet B →
      B ⊆ maxSignInvariantCell (constructCellInBox box P r).2 (projPrefix base box.le_top r) →
      let box' := (constructCellInBox box P r).1
      r ∈ box'.boxSet B ∧
        box'.boxSet B ⊆ box.boxSet B ∧
        box'.boxSet B ⊆ maxSignInvariantCell P r ∧
        projSet base box.le_top (box'.boxSet B) = B ∧
        IsCell (box'.boxSet B) ∧
        IsLocallyCylindricalAbove base box.le_top (box'.boxSet B) ∧
        box'.AllSectionOrOpenSector
  | _, .nil, P, r, B, hBcell, hrB, _, hBsub => by
    dsimp only [constructCellInBox, SymbolicBox.AllSectionOrOpenSector] at hBsub ⊢
    rw [SymbolicBox.boxSet_nil]
    simp only [projPrefix_self] at hrB hBsub
    exact ⟨hrB, Subset.rfl, hBsub, by simp, hBcell, (isLocallyCylindricalAbove_self B).2 trivial,
      trivial⟩
  | _, .snoc (k := k) init last, P, r, B, hBcell, hrB, hr_box, hBsub => by
    dsimp only [constructCellInBox] at hBsub ⊢
    simp only [SymbolicBox.boxSet_snoc] at hr_box ⊢
    set P_cur := P ∪ last.definingPolys
    set I' := chooseInterval P_cur r
    set P_proj := collinsCellProjection P_cur
    have hproj_r : projPrefix base init.le_top (Fin.init r) =
        projPrefix base (Nat.le_succ_of_le init.le_top) r := by
      rw [← projPrefix_eq_init, projPrefix_comp]
    have hr_init : Fin.init r ∈ init.boxSet B := ((mem_extSet_iff _ _ r).1 hr_box).1
    obtain ⟨hr_k, hsub_box_k, hsub_proj_k, hproj_k, hcell_k, hloc_k, hall_k⟩ :=
      constructCellInBox_spec init P_proj (Fin.init r) hBcell
        (hproj_r.symm ▸ hrB) hr_init (hproj_r.symm ▸ hBsub)
    set Bk := (constructCellInBox init P_proj (Fin.init r)).1.boxSet B
    obtain ⟨hr_top, hinit_top, hcell_top, hss_top, hsub_Pcur⟩ :=
      collinsCellProjection_spec P_cur r hcell_k hr_k hsub_proj_k
    have hsign_k : ∀ q ∈ collinsCellProjection P_cur, SignInvariantPoly q Bk := by
      intro q hq
      refine TauCeti.signInvariant_def.2 fun x₁ hx₁ x₂ hx₂ ↦ ?_
      have h1 := maxSignInvariantCell_subset_signEqSet _ (Fin.init r) (hsub_proj_k hx₁) q hq
      have h2 := maxSignInvariantCell_subset_signEqSet _ (Fin.init r) (hsub_proj_k hx₂) q hq
      exact h1.trans h2.symm
    obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsCellProjection hcell_k.isPreconnected
      hsign_k
    have hr_Bk_last : r ∈ extSet Bk last :=
      (mem_extSet_iff Bk last r).2 ⟨hr_k, ((mem_extSet_iff _ last r).1 hr_box).2⟩
    have hsub_ext_Bk : extSet Bk I' ⊆ extSet Bk last :=
      delineation_extSet_chooseInterval_subset D Finset.subset_union_right hr_Bk_last
    have hsub_ext : extSet Bk I' ⊆ extSet (init.boxSet B) last :=
      hsub_ext_Bk.trans fun y hy ↦
        (mem_extSet_iff _ last y).2 ⟨hsub_box_k ((mem_extSet_iff Bk last y).1 hy).1,
          ((mem_extSet_iff Bk last y).1 hy).2⟩
    have hsub_P : extSet Bk I' ⊆ maxSignInvariantCell P r :=
      hsub_Pcur.trans (maxSignInvariantCell_mono Finset.subset_union_left r)
    refine ⟨hr_top, hsub_ext, hsub_P, ?_, hcell_top, ?_,
      ⟨hall_k, chooseInterval_isSection_or_isOpenSector P_cur r⟩⟩
    · have hinit' : Fin.init '' extSet Bk I' = projSet k (Nat.le_succ k) (extSet Bk I') := by
        ext x; simp [projSet_eq_image, projPrefix_eq_init]
      rw [← projSet_comp init.le_top (Nat.le_succ k), ← hinit', hinit_top, hproj_k]
    · exact (isLocallyCylindricalAbove_succ_iff init.le_top _).2 ⟨hss_top, hinit_top.symm ▸ hloc_k⟩

end Papers.arxiv_2508_00505
