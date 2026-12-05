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

public import Papers.arxiv_2508_00505.SingleCell
import Mathlib.Tactic.Linarith

/-!
# Collins Projection Tower and Adapted Finite CAD

This module constructs a finite Collins-adapted CAD `towerCAD T` for any projection-closed tower
`T : PolyTower top` of rational polynomials, yielding two key consequences used throughout the
NuCAD and quantifier-elimination proofs:

1. **Rational semialgebraicity of `C(P, s)` (`isQSemialgebraic_maxSignInvariantCell`)**: every
   maximal sign-invariant cell `maxSignInvariantCell P s` is a finite union of `towerCAD` cells,
   each of which is a rational-semialgebraic symbolic box, so `IsQSemialgebraic (C(P, s))` holds
   unconditionally.
2. **Exact termination measure for Algorithms 5 and 7 (`fiberCellCount`)**: over the fixed base
   CAD cell `E_s = towerCADCell T base h s ⊆ C(P, s)`, every tower-adapted symbolic box
   `box.boxSet E_s` is an exact union of cells of `towerCAD T top le_rfl`. Removing a nonempty
   subbox `box'.boxSet E_s` strictly decreases `fiberCellCount`, establishing well-founded
   termination of both versions of Algorithm 5 and of Algorithm 7.

## Main definitions

- `Papers.arxiv_2508_00505.PolyTower`, `Papers.arxiv_2508_00505.mkPolyTower`,
  `Papers.arxiv_2508_00505.formulaTower`
- `Papers.arxiv_2508_00505.SymbolicBox.AdaptedTo`
- `Papers.arxiv_2508_00505.towerCAD`, `Papers.arxiv_2508_00505.towerCADCell`
- `Papers.arxiv_2508_00505.fiberCellCount`

## Main results

- `Papers.arxiv_2508_00505.towerCAD_spec`: `towerCAD` is a finite `T`-sign-invariant CAD into
  locally cylindrical rational-semialgebraic cells.
- `Papers.arxiv_2508_00505.towerCAD_subset_or_disjoint_boxSet`: every `towerCAD` cell is either
  contained in or disjoint from any tower-adapted symbolic box over a tower-compatible base.
- `Papers.arxiv_2508_00505.isQSemialgebraic_maxSignInvariantCell`
- `Papers.arxiv_2508_00505.fiberCellCount_lt_of_disjoint_sub`

## References

- J. Nalbach, E. Ábrahám, *A Variant of Non-uniform Cylindrical Algebraic Decomposition for Real
  Quantifier Elimination*, SC² 2025, `arXiv:2508.00505`, Sections 2–4.
- G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, LNCS 33 (1975), 134–183.
-/

public section

open Polynomial Set Topology Function

namespace Papers.arxiv_2508_00505

/-! ### Projection-closed polynomial towers -/

/-- A level-indexed family of finite sets of rational polynomials up to level `top`, closed under
the Collins cell projection `collinsCellProjection`. -/
structure PolyTower (top : ℕ) where
  /-- Polynomials at each level `j ≤ top`. -/
  polys : (j : ℕ) → j ≤ top → Finset (MvPolynomial (Fin j) ℚ)
  /-- Projection closure: `collinsCellProjection (polys (k + 1)) ⊆ polys k`. -/
  closed : ∀ (k : ℕ) (hk : k + 1 ≤ top),
    collinsCellProjection (polys (k + 1) hk) ⊆ polys k (Nat.le_of_succ_le hk)

/-- Auxiliary downward closure building a `PolyTower` from arbitrary level seeds. -/
private noncomputable def mkPolyTowerPolys {top : ℕ}
    (seed : (j : ℕ) → j ≤ top → Finset (MvPolynomial (Fin j) ℚ))
    (j : ℕ) (h : j ≤ top) : Finset (MvPolynomial (Fin j) ℚ) := by
  classical
  exact if hlt : j < top then
    seed j h ∪ collinsCellProjection (mkPolyTowerPolys seed (j + 1) hlt)
  else
    seed j h
termination_by top - j

/-- Construct the smallest `PolyTower top` containing a given family of seed polynomial sets at
each level `j ≤ top`. -/
noncomputable def mkPolyTower {top : ℕ}
    (seed : (j : ℕ) → j ≤ top → Finset (MvPolynomial (Fin j) ℚ)) : PolyTower top where
  polys j h := mkPolyTowerPolys seed j h
  closed k hk := by
    classical
    conv_rhs => unfold mkPolyTowerPolys
    have hlt : k < top := hk
    simp only [hlt, ↓reduceDIte]
    exact Finset.subset_union_right

/-- Every seed polynomial belongs to `mkPolyTower seed`. -/
theorem seed_subset_mkPolyTower {top : ℕ}
    (seed : (j : ℕ) → j ≤ top → Finset (MvPolynomial (Fin j) ℚ)) (j : ℕ) (h : j ≤ top) :
    seed j h ⊆ (mkPolyTower seed).polys j h := by
  classical
  change seed j h ⊆ mkPolyTowerPolys seed j h
  conv_rhs => unfold mkPolyTowerPolys
  split_ifs
  · exact Finset.subset_union_left
  · exact Subset.rfl

/-- The canonical `PolyTower` associated to a single polynomial set `P` at level `top`. -/
noncomputable def singleLevelTower {top : ℕ} (P : Finset (MvPolynomial (Fin top) ℚ)) :
    PolyTower top :=
  mkPolyTower fun j _ ↦ if h : j = top then h ▸ P else ∅

/-- `P` is contained in the top level of `singleLevelTower P`. -/
theorem subset_singleLevelTower_top {top : ℕ} (P : Finset (MvPolynomial (Fin top) ℚ)) :
    P ⊆ (singleLevelTower P).polys top le_rfl := by
  unfold singleLevelTower
  have h := seed_subset_mkPolyTower (fun j _ ↦ if h : j = top then h ▸ P else ∅) top le_rfl
  simpa using h

/-- The canonical `PolyTower φ.totalVars` associated to a prenex formula `φ`, seeded at every
level `j ≤ φ.totalVars` by all restricted polynomials of `φ.matrix` of level `≤ j`. -/
noncomputable def formulaTower {k : ℕ} (φ : PrenexFormula k) : PolyTower φ.totalVars := by
  classical
  exact mkPolyTower fun j _ ↦
    (φ.matrix.polys.filter fun p ↦ polyLevel p ≤ j).image restrictPoly

/-- Stripping a leading quantifier leaves `formulaTower` unchanged. -/
@[simp]
theorem formulaTower_quant {k : ℕ} (q : Quantifier) (body : PrenexFormula (k + 1)) :
    formulaTower (PrenexFormula.quant q body) = formulaTower body := by
  rfl

/-- Every polynomial produced by `chooseEnclosingCell` at level `j ≤ φ.totalVars` lies in
`formulaTower φ` at level `j` (generalized to any `P` whose embeddings lie in `φ.matrix.polys`). -/
theorem subset_formulaTower_of_embed {k j : ℕ} (φ : PrenexFormula k) (hj : j ≤ φ.totalVars)
    {P : Finset (MvPolynomial (Fin j) ℚ)}
    (hP : ∀ p ∈ P, embedPoly hj p ∈ φ.matrix.polys) :
    P ⊆ (formulaTower φ).polys j hj := by
  classical
  intro p hp
  apply seed_subset_mkPolyTower
  rw [Finset.mem_image]
  have hlev : polyLevel (embedPoly hj p) ≤ j := by
    refine polyLevel_le_iff.2 fun m hm ↦ ?_
    rw [embedPoly_eq_rename] at hm
    have hvars := MvPolynomial.vars_rename (Fin.castLE hj) p hm
    rw [Finset.mem_image] at hvars
    obtain ⟨m', _, rfl⟩ := hvars
    exact m'.isLt
  refine ⟨embedPoly hj p, Finset.mem_filter.2 ⟨hP p hp, hlev⟩, ?_⟩
  have heq : embedPoly hj (restrictPoly (embedPoly hj p)) = embedPoly hj p :=
    embedPoly_restrictPoly_of_polyLevel_le hj hlev
  exact MvPolynomial.rename_injective (Fin.castLE hj) (Fin.castLE_injective hj) heq

/-- Restrict a `PolyTower top` to a lower top level `m ≤ top`. -/
def PolyTower.truncate {top m : ℕ} (T : PolyTower top) (hm : m ≤ top) : PolyTower m where
  polys j hj := T.polys j (hj.trans hm)
  closed k hk := T.closed k (hk.trans hm)

/-- Polynomials at level `j` of a truncated tower agree with the original tower. -/
@[simp]
theorem PolyTower.truncate_polys {top m : ℕ} (T : PolyTower top) (hm : m ≤ top) (j : ℕ)
    (hj : j ≤ m) : (T.truncate hm).polys j hj = T.polys j (hj.trans hm) := by
  rfl

/-! ### Tower-adapted symbolic boxes -/

/-- A `SymbolicBox base m` (`m ≤ top`) is adapted to `T : PolyTower top` if every symbolic interval
at level `k + 1` has its defining polynomials inside `T.polys (k + 1)`. -/
def SymbolicBox.AdaptedTo {base top : ℕ} (T : PolyTower top) :
    {m : ℕ} → m ≤ top → SymbolicBox base m → Prop
  | _, _, .nil => True
  | _, hm, .snoc init last =>
      init.AdaptedTo T (Nat.le_of_succ_le hm) ∧ last.definingPolys ⊆ T.polys _ hm

/-- The empty symbolic box is adapted to every `PolyTower`. -/
@[simp]
theorem SymbolicBox.adaptedTo_nil {base top : ℕ} (T : PolyTower top) (hm : base ≤ top) :
    (SymbolicBox.nil : SymbolicBox base base).AdaptedTo T hm ↔ True := by
  rfl

/-- Characterization of `AdaptedTo` on `init.snoc last`. -/
theorem SymbolicBox.adaptedTo_snoc_iff {base top k : ℕ} (T : PolyTower top) (hm : k + 1 ≤ top)
    (init : SymbolicBox base k) (last : SymbolicInterval k) :
    (init.snoc last).AdaptedTo T hm ↔
      init.AdaptedTo T (Nat.le_of_succ_le hm) ∧ last.definingPolys ⊆ T.polys (k + 1) hm := by
  rfl

/-- `SymbolicBox.univ` is adapted to every `PolyTower`. -/
theorem SymbolicBox.adaptedTo_univ {base top : ℕ} (T : PolyTower top) :
    ∀ (m : ℕ) (hbm : base ≤ m) (hmt : m ≤ top),
      (SymbolicBox.univ base m hbm).AdaptedTo T hmt
  | m, hbm, hmt => by
      by_cases hlt : base < m
      · cases m with
        | zero => omega
        | succ k =>
          have hle : base ≤ k := Nat.lt_succ_iff.mp hlt
          rw [SymbolicBox.univ_succ hle]
          exact ⟨SymbolicBox.adaptedTo_univ T k hle (Nat.le_of_succ_le hmt), by simp⟩
      · have heq : base = m := le_antisymm hbm (Nat.le_of_not_lt hlt)
        subst heq
        rw [SymbolicBox.univ_self]
        trivial

/-- `constructCellInBox` preserves tower adaptation and outputs base polynomials inside
`T.polys base`. -/
theorem constructCellInBox_adaptedTo {base top : ℕ} (T : PolyTower top) :
    ∀ {m : ℕ} (hm : m ≤ top) (box : SymbolicBox base m)
      (P : Finset (MvPolynomial (Fin m) ℚ)) (r : Fin m → ℝ),
      box.AdaptedTo T hm → P ⊆ T.polys m hm →
      (constructCellInBox box P r).1.AdaptedTo T hm ∧
        (constructCellInBox box P r).2 ⊆ T.polys base (box.le_top.trans hm)
  | _, _, .nil, _, _, _, hP => by
      rw [constructCellInBox_nil]
      exact ⟨trivial, hP⟩
  | _, hm, .snoc init last, P, r, hbox, hP => by
      rw [constructCellInBox_snoc]
      dsimp only
      have hPcur : P ∪ last.definingPolys ⊆ T.polys _ hm :=
        Finset.union_subset hP hbox.2
      have hPproj : collinsCellProjection (P ∪ last.definingPolys) ⊆
          T.polys _ (Nat.le_of_succ_le hm) :=
        (collinsCellProjection_mono hPcur).trans (T.closed _ hm)
      have hrec := constructCellInBox_adaptedTo T (Nat.le_of_succ_le hm) init
        (collinsCellProjection (P ∪ last.definingPolys)) (Fin.init r) hbox.1 hPproj
      exact ⟨⟨hrec.1, (chooseInterval_definingPolys_subset _ r).trans hPcur⟩, hrec.2⟩

/-! ### Finite Collins-adapted CAD (`towerCAD`) -/

/-- Lift a single base cell `C ⊆ ℝᵏ` along a delineation `D` of `P ⊆ ℚ[x₁, …, xₖ₊₁]` into its
`D.count` sections and `D.count + 1` open sectors, each paired with a certifying `SymbolicInterval`
whose defining polynomials lie in `P`. -/
private noncomputable def liftDelineationCells {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {C : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : C) ↦ specializeLast x.1 p.1) :
    Finset (Set (Fin (k + 1) → ℝ)) := by
  classical
  let secs : Finset (Set (Fin (k + 1) → ℝ)) :=
    Finset.univ.image fun i : Fin D.count ↦ sectionOver C (D.root i)
  let scts : Finset (Set (Fin (k + 1) → ℝ)) :=
    Finset.univ.image fun m : Fin (D.count + 1) ↦
      let lo : Option (C → ℝ) :=
        if h : 0 < m.val then some (D.root ⟨m.val - 1, by omega⟩) else none
      let hi : Option (C → ℝ) :=
        if h : m.val < D.count then some (D.root ⟨m.val, h⟩) else none
      sectorOver C lo hi
  exact secs ∪ scts

/-- Every root function `D.root i` of a delineation of `P` over a nonempty base `C` is realized
uniformly on `C` by an `IndexedRootExpr k` with polynomial in `P`. -/
private theorem delineation_root_eq_indexedRootExpr {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {C : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : C) ↦ specializeLast x.1 p.1)
    (hCne : C.Nonempty) (i : Fin D.count) :
    ∃ e : IndexedRootExpr k, e.poly ∈ P ∧ ∀ x : C, e.eval x.1 = some (D.root i x) := by
  obtain ⟨x₀, hx₀⟩ := hCne
  obtain ⟨⟨p, hp⟩, hpos⟩ := D.exists_multiplicity_pos i
  obtain ⟨hne, hrt⟩ := (D.multiplicity_pos_iff ⟨x₀, hx₀⟩).1 hpos
  obtain ⟨e, hepoly, hev⟩ :=
    exists_indexedRootExpr_of_mem_realRoots (mem_realRoots_iff.2 ⟨hne, hrt⟩)
  subst hepoly
  obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D hp (x₀ := ⟨x₀, hx₀⟩) hev
  have hji : j = i := by
    have h1 := hj ⟨x₀, hx₀⟩
    rw [hev] at h1
    exact (D.strictMono_root ⟨x₀, hx₀⟩).injective (Option.some.inj h1.symm)
  subst hji
  exact ⟨e, hp, hj⟩

/-- Properties of the lifted stack `liftDelineationCells D` over a connected, locally cylindrical,
rational-semialgebraic base cell `C`. -/
private theorem liftDelineationCells_spec {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {C : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : C) ↦ specializeLast x.1 p.1)
    (hCcell : IsCell C) (hCsemi : IsQSemialgebraic C) (hCloc : IsLocallyCylindrical C) :
    (∀ E ∈ liftDelineationCells D,
      IsCell E ∧ IsQSemialgebraic E ∧ IsLocallyCylindrical E ∧ Fin.init '' E = C ∧
        (∀ p ∈ P, SignInvariantPoly p E) ∧
        (∀ I : SymbolicInterval k, I.definingPolys ⊆ P →
          E ⊆ extSet C I ∨ Disjoint E (extSet C I))) ∧
    (∀ E₁ ∈ liftDelineationCells D, ∀ E₂ ∈ liftDelineationCells D,
      E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
    (∀ y : Fin (k + 1) → ℝ, Fin.init y ∈ C → ∃ E ∈ liftDelineationCells D, y ∈ E) := by
  classical
  have hCne : C.Nonempty := hCcell.nonempty
  have hsec_sub (i : Fin D.count) :
      ∀ y ∈ sectionOver C (D.root i),
        ∃ hyC : Fin.init y ∈ C,
          ((⟨Fin.init y, hyC⟩ : C), y (Fin.last k)) ∈ TauCeti.sectionSet D.root i :=
    fun _ hy ↦ ⟨hy.1, TauCeti.mem_sectionSet.2 hy.2.symm⟩
  let loOf (m : Fin (D.count + 1)) : Option (C → ℝ) :=
    if h : 0 < m.val then some (D.root ⟨m.val - 1, by omega⟩) else none
  let hiOf (m : Fin (D.count + 1)) : Option (C → ℝ) :=
    if h : m.val < D.count then some (D.root ⟨m.val, h⟩) else none
  have hsct_mem_iff (m : Fin (D.count + 1)) (y : Fin (k + 1) → ℝ) :
      y ∈ sectorOver C (loOf m) (hiOf m) ↔
        ∃ hyC : Fin.init y ∈ C,
          ((⟨Fin.init y, hyC⟩ : C), y (Fin.last k)) ∈ TauCeti.sectorSet D.root m := by
    simp only [mem_sectorOver_iff]
    constructor
    · rintro ⟨hyC, h1, h2⟩
      refine ⟨hyC, (TauCeti.mem_sectorSet_iff_of_monotone
        fun x ↦ (D.strictMono_root x).monotone).2 ⟨?_, ?_⟩⟩
      · intro i hi
        have hpos : 0 < m.val := by rw [← hi]; exact Nat.succ_pos _
        have hi_eq : (⟨m.val - 1, by omega⟩ : Fin D.count) = i := by
          ext; simp [← hi]
        have hlo : loOf m = some (D.root i) := by
          simp only [loOf, hpos, ↓reduceDIte, hi_eq]
        exact h1 (D.root i) hlo
      · intro i hi
        have hlt : m.val < D.count := by rw [← hi]; exact i.isLt
        have hi_eq : (⟨m.val, hlt⟩ : Fin D.count) = i := by
          ext; simp [← hi]
        have hhi : hiOf m = some (D.root i) := by
          simp only [hiOf, hlt, ↓reduceDIte, hi_eq]
        exact h2 (D.root i) hhi
    · rintro ⟨hyC, hm⟩
      rw [TauCeti.mem_sectorSet_iff_of_monotone fun x ↦ (D.strictMono_root x).monotone] at hm
      refine ⟨hyC, fun f hf ↦ ?_, fun g hg ↦ ?_⟩
      · simp only [loOf] at hf
        split_ifs at hf with hpos
        injection hf with hfeq; subst hfeq
        exact hm.1 ⟨m.val - 1, by omega⟩ (by ext; simp; omega)
      · simp only [hiOf] at hg
        split_ifs at hg with hlt
        injection hg with hgeq; subst hgeq
        exact hm.2 ⟨m.val, hlt⟩ (by ext; simp)
  -- Compare any bound `I` with `definingPolys ⊆ P` on a single `sectionSet` or `sectorSet`.
  have hbound_const (I : SymbolicInterval k) (hdef : I.definingPolys ⊆ P) :
      (∀ i : Fin D.count, sectionOver C (D.root i) ⊆ extSet C I ∨
          Disjoint (sectionOver C (D.root i)) (extSet C I)) ∧
      (∀ m : Fin (D.count + 1), sectorOver C (loOf m) (hiOf m) ⊆ extSet C I ∨
          Disjoint (sectorOver C (loOf m) (hiOf m)) (extSet C I)) := by
    obtain ⟨x₀, hx₀⟩ := hCne
    -- Every `LowerBound`/`UpperBound` with defining poly in `P` either is everywhere `none` or
    -- equals `D.root j` on `C`!
    have hlb_class :
        (∀ x : C, ∀ r, I.lower.satisfies x.1 r) ∨
        (∀ x : C, ∀ r, ¬ I.lower.satisfies x.1 r) ∨
        ∃ j : Fin D.count, ∃ closed : Bool,
          ∀ x : C, ∀ r, I.lower.satisfies x.1 r ↔
            (if closed then D.root j x ≤ r else D.root j x < r) := by
      cases hlb : I.lower with
      | negInf => exact Or.inl fun _ _ ↦ by simp
      | finite e closed =>
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
          (Or.inl ⟨e, closed, hlb, rfl⟩))
        cases hev : e.eval x₀ with
        | none =>
          right; left; intro x r
          rw [lowerBound_satisfies_finite_iff]
          rintro ⟨l, hl, _⟩
          obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x) hl
          have := hj ⟨x₀, hx₀⟩
          rw [hev] at this
          cases this
        | some r₀ =>
          right; right
          obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := ⟨x₀, hx₀⟩) hev
          refine ⟨j, closed, fun x r ↦ ?_⟩
          rw [lowerBound_satisfies_finite_iff, hj x]
          simp
    have hub_class :
        (∀ x : C, ∀ r, I.upper.satisfies x.1 r) ∨
        (∀ x : C, ∀ r, ¬ I.upper.satisfies x.1 r) ∨
        ∃ j : Fin D.count, ∃ closed : Bool,
          ∀ x : C, ∀ r, I.upper.satisfies x.1 r ↔
            (if closed then r ≤ D.root j x else r < D.root j x) := by
      cases hub : I.upper with
      | posInf => exact Or.inl fun _ _ ↦ by simp
      | finite e closed =>
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
          (Or.inr ⟨e, closed, hub, rfl⟩))
        cases hev : e.eval x₀ with
        | none =>
          right; left; intro x r
          rw [upperBound_satisfies_finite_iff]
          rintro ⟨u, hu, _⟩
          obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x) hu
          have := hj ⟨x₀, hx₀⟩
          rw [hev] at this
          cases this
        | some r₀ =>
          right; right
          obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := ⟨x₀, hx₀⟩) hev
          refine ⟨j, closed, fun x r ↦ ?_⟩
          rw [upperBound_satisfies_finite_iff, hj x]
          simp
    -- Clean direct proof for sections and sectors using `hlb_class` and `hub_class`:
    have hsec_lb (i : Fin D.count) :
        (∀ x : C, I.lower.satisfies x.1 (D.root i x)) ∨
        (∀ x : C, ¬ I.lower.satisfies x.1 (D.root i x)) := by
      rcases hlb_class with h | h | ⟨j, closed, h⟩
      · exact Or.inl fun x ↦ h x _
      · exact Or.inr fun x ↦ h x _
      · cases closed
        · by_cases hji : j < i
          · exact Or.inl fun x ↦ (h x _).2 (by simpa using D.strictMono_root x hji)
          · exact Or.inr fun x hx ↦
              hji ((D.strictMono_root x).lt_iff_lt.1 (by simpa using (h x _).1 hx))
        · by_cases hji : j ≤ i
          · exact Or.inl fun x ↦ (h x _).2 (by simpa using (D.strictMono_root x).monotone hji)
          · exact Or.inr fun x hx ↦
              hji ((D.strictMono_root x).le_iff_le.1 (by simpa using (h x _).1 hx))
    have hsec_ub (i : Fin D.count) :
        (∀ x : C, I.upper.satisfies x.1 (D.root i x)) ∨
        (∀ x : C, ¬ I.upper.satisfies x.1 (D.root i x)) := by
      rcases hub_class with h | h | ⟨j, closed, h⟩
      · exact Or.inl fun x ↦ h x _
      · exact Or.inr fun x ↦ h x _
      · cases closed
        · by_cases hij : i < j
          · exact Or.inl fun x ↦ (h x _).2 (by simpa using D.strictMono_root x hij)
          · exact Or.inr fun x hx ↦
              hij ((D.strictMono_root x).lt_iff_lt.1 (by simpa using (h x _).1 hx))
        · by_cases hij : i ≤ j
          · exact Or.inl fun x ↦ (h x _).2 (by simpa using (D.strictMono_root x).monotone hij)
          · exact Or.inr fun x hx ↦
              hij ((D.strictMono_root x).le_iff_le.1 (by simpa using (h x _).1 hx))
    have hsct_lb (m : Fin (D.count + 1)) :
        (∀ z ∈ TauCeti.sectorSet D.root m, I.lower.satisfies z.1.1 z.2) ∨
        (∀ z ∈ TauCeti.sectorSet D.root m, ¬ I.lower.satisfies z.1.1 z.2) := by
      rcases hlb_class with h | h | ⟨j, closed, h⟩
      · exact Or.inl fun z _ ↦ h z.1 z.2
      · exact Or.inr fun z _ ↦ h z.1 z.2
      · by_cases hjm : j.castSucc < m
        · refine Or.inl fun z hz ↦ (h z.1 z.2).2 ?_
          have hlt : D.root j z.1 < z.2 := (TauCeti.mem_sectorSet.1 hz).1 j hjm
          cases closed <;> simp [hlt, le_of_lt hlt]
        · refine Or.inr fun z hz hsat ↦ ?_
          have hgt : z.2 < D.root j z.1 := (TauCeti.mem_sectorSet.1 hz).2 j (not_lt.1 hjm)
          have hle := (h z.1 z.2).1 hsat
          cases closed <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle <;> linarith
    have hsct_ub (m : Fin (D.count + 1)) :
        (∀ z ∈ TauCeti.sectorSet D.root m, I.upper.satisfies z.1.1 z.2) ∨
        (∀ z ∈ TauCeti.sectorSet D.root m, ¬ I.upper.satisfies z.1.1 z.2) := by
      rcases hub_class with h | h | ⟨j, closed, h⟩
      · exact Or.inl fun z _ ↦ h z.1 z.2
      · exact Or.inr fun z _ ↦ h z.1 z.2
      · by_cases hmj : m ≤ j.castSucc
        · refine Or.inl fun z hz ↦ (h z.1 z.2).2 ?_
          have hlt : z.2 < D.root j z.1 := (TauCeti.mem_sectorSet.1 hz).2 j hmj
          cases closed <;> simp [hlt, le_of_lt hlt]
        · refine Or.inr fun z hz hsat ↦ ?_
          have hgt : D.root j z.1 < z.2 := (TauCeti.mem_sectorSet.1 hz).1 j (not_le.1 hmj)
          have hle := (h z.1 z.2).1 hsat
          cases closed <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle <;> linarith
    constructor
    · intro i
      rcases hsec_lb i with hl | hl
      · rcases hsec_ub i with hu | hu
        · left
          intro y hy
          exact (mem_extSet_iff C I y).2
            ⟨hy.1, (mem_fiber_iff I _ _).2 ⟨hy.2 ▸ hl ⟨Fin.init y, hy.1⟩,
              hy.2 ▸ hu ⟨Fin.init y, hy.1⟩⟩⟩
        · right
          refine disjoint_left.2 fun y hy hyI ↦
            hu ⟨Fin.init y, hy.1⟩ (hy.2 ▸ ((mem_fiber_iff I _ _).1
              ((mem_extSet_iff C I y).1 hyI).2).2)
      · right
        refine disjoint_left.2 fun y hy hyI ↦
          hl ⟨Fin.init y, hy.1⟩ (hy.2 ▸ ((mem_fiber_iff I _ _).1
            ((mem_extSet_iff C I y).1 hyI).2).1)
    · intro m
      rcases hsct_lb m with hl | hl
      · rcases hsct_ub m with hu | hu
        · left
          intro y hy
          obtain ⟨hyC, hz⟩ := (hsct_mem_iff m y).1 hy
          exact (mem_extSet_iff C I y).2 ⟨hyC, (mem_fiber_iff I _ _).2 ⟨hl _ hz, hu _ hz⟩⟩
        · right
          refine disjoint_left.2 fun y hy hyI ↦ ?_
          obtain ⟨hyC, hz⟩ := (hsct_mem_iff m y).1 hy
          exact hu _ hz ((mem_fiber_iff I _ _).1 ((mem_extSet_iff C I y).1 hyI).2).2
      · right
        refine disjoint_left.2 fun y hy hyI ↦ ?_
        obtain ⟨hyC, hz⟩ := (hsct_mem_iff m y).1 hy
        exact hl _ hz ((mem_fiber_iff I _ _).1 ((mem_extSet_iff C I y).1 hyI).2).1
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    unfold liftDelineationCells at hE
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
    rcases hE with ⟨i, -, rfl⟩ | ⟨m, -, rfl⟩
    · have hproj : Fin.init '' sectionOver C (D.root i) = C := image_init_sectionOver C (D.root i)
      have hss : IsSectionOrSector (sectionOver C (D.root i)) := by
        refine isSectionOrSector_iff.2 (Or.inl ?_)
        rw [hproj]
        exact ⟨D.root i, D.continuous_root i, rfl⟩
      have hloc : IsLocallyCylindrical (sectionOver C (D.root i)) := by
        cases k with
        | zero => simp
        | succ k' =>
          rw [isLocallyCylindrical_succ_succ, hproj]
          exact ⟨hss, hCloc⟩
      have hsemi : IsQSemialgebraic (sectionOver C (D.root i)) := by
        obtain ⟨e, _, he⟩ := delineation_root_eq_indexedRootExpr D hCne i
        have hEq : sectionOver C (D.root i) = extSet C (SymbolicInterval.sectionInterval e) := by
          ext y
          rw [mem_extSet_iff, mem_fiber_iff]
          simp only [mem_sectionOver_iff, SymbolicInterval.sectionInterval_lower,
            SymbolicInterval.sectionInterval_upper,
            lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, ↓reduceIte]
          constructor
          · rintro ⟨hyC, hyl⟩
            refine ⟨hyC, ⟨D.root i ⟨Fin.init y, hyC⟩, he ⟨Fin.init y, hyC⟩, hyl.ge⟩,
              ⟨D.root i ⟨Fin.init y, hyC⟩, he ⟨Fin.init y, hyC⟩, hyl.le⟩⟩
          · rintro ⟨hyC, ⟨l, hl, h1⟩, ⟨u, hu, h2⟩⟩
            have h1' : D.root i ⟨Fin.init y, hyC⟩ = l :=
              Option.some.inj ((he ⟨Fin.init y, hyC⟩).symm.trans hl)
            have h2' : D.root i ⟨Fin.init y, hyC⟩ = u :=
              Option.some.inj ((he ⟨Fin.init y, hyC⟩).symm.trans hu)
            exact ⟨hyC, le_antisymm (h2' ▸ h2) (h1' ▸ h1)⟩
        rw [hEq]
        exact isQSemialgebraic_extSet hCsemi _
      have hsi : ∀ p ∈ P, SignInvariantPoly p (sectionOver C (D.root i)) := by
        intro p hp
        refine TauCeti.signInvariant_def.2 fun y₁ hy₁ y₂ hy₂ ↦ ?_
        obtain ⟨_, hz₁⟩ := hsec_sub i y₁ hy₁
        obtain ⟨_, hz₂⟩ := hsec_sub i y₂ hy₂
        have h := TauCeti.signInvariant_def.1 (D.signInvariant_sectionSet ⟨p, hp⟩ i) _ hz₁ _ hz₂
        simpa [eval_specializeLast, Fin.snoc_init_self] using h
      exact ⟨isCell_sectionOver hCcell (D.continuous_root i), hsemi, hloc, hproj, hsi,
        fun I hdef ↦ (hbound_const I hdef).1 i⟩
    · have hloCont : ∀ f, loOf m = some f → Continuous f := by
        intro f hf
        simp only [loOf] at hf
        split_ifs at hf with hpos
        injection hf with hfeq; subst hfeq; exact D.continuous_root _
      have hhiCont : ∀ g, hiOf m = some g → Continuous g := by
        intro g hg
        simp only [hiOf] at hg
        split_ifs at hg with hlt
        injection hg with hgeq; subst hgeq; exact D.continuous_root _
      have hlt : ∀ f g, loOf m = some f → hiOf m = some g → ∀ x, f x < g x := by
        intro f g hf hg x
        simp only [loOf] at hf
        simp only [hiOf] at hg
        split_ifs at hf with hpos
        split_ifs at hg with hlt
        injection hf with hfeq; injection hg with hgeq; subst hfeq; subst hgeq
        exact D.strictMono_root x (by change m.val - 1 < m.val; omega)
      have hproj : Fin.init '' sectorOver C (loOf m) (hiOf m) = C :=
        image_init_sectorOver C (loOf m) (hiOf m) hlt
      have hss : IsSectionOrSector (sectorOver C (loOf m) (hiOf m)) := by
        refine isSectionOrSector_iff.2 (Or.inr ?_)
        rw [hproj]
        exact ⟨loOf m, hiOf m, hloCont, hhiCont, hlt, rfl⟩
      have hloc : IsLocallyCylindrical (sectorOver C (loOf m) (hiOf m)) := by
        cases k with
        | zero => simp
        | succ k' =>
          rw [isLocallyCylindrical_succ_succ, hproj]
          exact ⟨hss, hCloc⟩
      have hsemi : IsQSemialgebraic (sectorOver C (loOf m) (hiOf m)) := by
        have hlb_ex : ∃ lb : LowerBound k, ∀ x : C, ∀ r,
            lb.satisfies x.1 r ↔ ∀ f, loOf m = some f → f x < r := by
          by_cases hpos : 0 < m.val
          · obtain ⟨e, _, he⟩ :=
              delineation_root_eq_indexedRootExpr D hCne ⟨m.val - 1, by omega⟩
            refine ⟨.finite e false, fun x r ↦ ?_⟩
            rw [lowerBound_satisfies_finite_iff, he x]
            simp only [loOf, hpos, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, exists_eq_left', forall_eq']
          · refine ⟨.negInf, fun _ _ ↦ ?_⟩
            simp only [lowerBound_satisfies_negInf, loOf, hpos, ↓reduceDIte, reduceCtorEq,
              false_implies, forall_const]
        have hub_ex : ∃ ub : UpperBound k, ∀ x : C, ∀ r,
            ub.satisfies x.1 r ↔ ∀ g, hiOf m = some g → r < g x := by
          by_cases hlt' : m.val < D.count
          · obtain ⟨e, _, he⟩ := delineation_root_eq_indexedRootExpr D hCne ⟨m.val, hlt'⟩
            refine ⟨.finite e false, fun x r ↦ ?_⟩
            rw [upperBound_satisfies_finite_iff, he x]
            simp only [hiOf, hlt', ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, exists_eq_left', forall_eq']
          · refine ⟨.posInf, fun _ _ ↦ ?_⟩
            simp only [upperBound_satisfies_posInf, hiOf, hlt', ↓reduceDIte, reduceCtorEq,
              false_implies, forall_const]
        obtain ⟨lb, hlb⟩ := hlb_ex
        obtain ⟨ub, hub⟩ := hub_ex
        have hEq : sectorOver C (loOf m) (hiOf m) = extSet C ⟨lb, ub⟩ := by
          ext y
          rw [mem_extSet_iff, mem_fiber_iff]
          simp only [mem_sectorOver_iff]
          exact ⟨fun ⟨hyC, h1, h2⟩ ↦ ⟨hyC, (hlb ⟨Fin.init y, hyC⟩ _).2 h1,
            (hub ⟨Fin.init y, hyC⟩ _).2 h2⟩,
            fun ⟨hyC, h1, h2⟩ ↦ ⟨hyC, (hlb ⟨Fin.init y, hyC⟩ _).1 h1,
              (hub ⟨Fin.init y, hyC⟩ _).1 h2⟩⟩
        rw [hEq]
        exact isQSemialgebraic_extSet hCsemi ⟨lb, ub⟩
      have hsi : ∀ p ∈ P, SignInvariantPoly p (sectorOver C (loOf m) (hiOf m)) := by
        intro p hp
        refine TauCeti.signInvariant_def.2 fun y₁ hy₁ y₂ hy₂ ↦ ?_
        obtain ⟨_, hz₁⟩ := (hsct_mem_iff m y₁).1 hy₁
        obtain ⟨_, hz₂⟩ := (hsct_mem_iff m y₂).1 hy₂
        have h := TauCeti.signInvariant_def.1 (D.signInvariant_sectorSet ⟨p, hp⟩ m) _ hz₁ _ hz₂
        simpa [eval_specializeLast, Fin.snoc_init_self] using h
      exact ⟨isCell_sectorOver hCcell hloCont hhiCont hlt, hsemi, hloc, hproj, hsi,
        fun I hdef ↦ (hbound_const I hdef).2 m⟩
  · intro E₁ hE₁ E₂ hE₂ hne
    unfold liftDelineationCells at hE₁ hE₂
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE₁ hE₂
    rcases hE₁ with ⟨i₁, -, rfl⟩ | ⟨m₁, -, rfl⟩ <;>
    rcases hE₂ with ⟨i₂, -, rfl⟩ | ⟨m₂, -, rfl⟩
    · refine disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
      have hi : i₁ ≠ i₂ := fun h ↦ hne (h ▸ rfl)
      obtain ⟨_, hz₁⟩ := hsec_sub i₁ y hy₁
      obtain ⟨_, hz₂⟩ := hsec_sub i₂ y hy₂
      exact disjoint_left.1
        (TauCeti.pairwise_disjoint_sectionSet (fun x ↦ (D.strictMono_root x).injective) hi)
        hz₁ hz₂
    · refine disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
      obtain ⟨_, hz₁⟩ := hsec_sub i₁ y hy₁
      obtain ⟨_, hz₂⟩ := (hsct_mem_iff m₂ y).1 hy₂
      exact disjoint_left.1 (TauCeti.disjoint_sectionSet_sectorSet D.root i₁ m₂) hz₁ hz₂
    · refine disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
      obtain ⟨_, hz₁⟩ := (hsct_mem_iff m₁ y).1 hy₁
      obtain ⟨_, hz₂⟩ := hsec_sub i₂ y hy₂
      exact disjoint_left.1 (TauCeti.disjoint_sectionSet_sectorSet D.root i₂ m₁).symm hz₁ hz₂
    · refine disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
      have hm : m₁ ≠ m₂ := fun h ↦ hne (h ▸ rfl)
      obtain ⟨_, hz₁⟩ := (hsct_mem_iff m₁ y).1 hy₁
      obtain ⟨_, hz₂⟩ := (hsct_mem_iff m₂ y).1 hy₂
      exact disjoint_left.1 (TauCeti.pairwise_disjoint_sectorSet D.root hm) hz₁ hz₂
  · intro y hyC
    have hcov : ((⟨Fin.init y, hyC⟩ : C), y (Fin.last k)) ∈
        (⋃ i, TauCeti.sectionSet D.root i) ∪ ⋃ m, TauCeti.sectorSet D.root m := by
      rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet fun x ↦ (D.strictMono_root x).monotone]
      exact mem_univ _
    rcases hcov with hsec | hsct
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hsec
      refine ⟨sectionOver C (D.root i), ?_, ⟨hyC, (TauCeti.mem_sectionSet.1 hi).symm⟩⟩
      unfold liftDelineationCells
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hsct
      refine ⟨sectorOver C (loOf m) (hiOf m), ?_, (hsct_mem_iff m y).2 ⟨hyC, hm⟩⟩
      unfold liftDelineationCells
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))

/-- Internal inductive bundle packaging `towerCAD` together with its sign-invariance and
partition invariants at level `j ≤ top`. -/
private structure TowerCADData {top : ℕ} (T : PolyTower top) (j : ℕ) (hj : j ≤ top) where
  cells : Finset (Set (Fin j → ℝ))
  isCell : ∀ E ∈ cells, IsCell E
  isQSemialgebraic : ∀ E ∈ cells, IsQSemialgebraic E
  isLocallyCylindrical : ∀ E ∈ cells, IsLocallyCylindrical E
  signInvariant : ∀ E ∈ cells, ∀ p ∈ T.polys j hj, SignInvariantPoly p E
  pairwiseDisjoint : ∀ E₁ ∈ cells, ∀ E₂ ∈ cells, E₁ ≠ E₂ → Disjoint E₁ E₂
  cover : ∀ x : Fin j → ℝ, ∃ E ∈ cells, x ∈ E

/-- Construct the Collins-adapted finite CAD bottom-up from level `0` to `j ≤ top`. -/
private noncomputable def buildTowerCAD {top : ℕ} (T : PolyTower top) :
    (j : ℕ) → (hj : j ≤ top) → TowerCADData T j hj
  | 0, _ => by
      classical
      exact {
        cells := {Set.univ}
        isCell := fun E hE ↦ by
          rw [Finset.mem_singleton.1 hE]
          exact ⟨⟨0, mem_univ _⟩, isPreconnected_univ⟩
        isQSemialgebraic := fun E hE ↦ by
          rw [Finset.mem_singleton.1 hE]
          exact isQSemialgebraic_univ
        isLocallyCylindrical := fun E _ ↦ by simp
        signInvariant := fun E hE p _ ↦
          TauCeti.signInvariant_def.2 fun x _ y _ ↦ by rw [Subsingleton.elim x y]
        pairwiseDisjoint := fun E₁ h₁ E₂ h₂ hne ↦ by
          rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂] at hne
          exact (hne rfl).elim
        cover := fun _ ↦ ⟨Set.univ, Finset.mem_singleton_self _, mem_univ _⟩
      }
  | k + 1, hk => by
      classical
      let prev := buildTowerCAD T k (Nat.le_of_succ_le hk)
      let delin (C : Set (Fin k → ℝ)) (hC : C ∈ prev.cells) :
          TauCeti.Delineation fun (p : T.polys (k + 1) hk) (x : C) ↦ specializeLast x.1 p.1 :=
        Classical.choice <| nonempty_delineation_of_signInvariant_collinsCellProjection
          (prev.isCell C hC).isPreconnected fun q hq ↦
            prev.signInvariant C hC q (T.closed k hk hq)
      let cells' : Finset (Set (Fin (k + 1) → ℝ)) :=
        prev.cells.attach.biUnion fun C ↦ liftDelineationCells (delin C.1 C.2)
      have hspec (C : {x // x ∈ prev.cells}) :=
        liftDelineationCells_spec (delin C.1 C.2)
          (prev.isCell C.1 C.2) (prev.isQSemialgebraic C.1 C.2) (prev.isLocallyCylindrical C.1 C.2)
      exact {
        cells := cells'
        isCell := fun E hE ↦ by
          obtain ⟨C, _, hEC⟩ := Finset.mem_biUnion.1 hE
          exact ((hspec C).1 E hEC).1
        isQSemialgebraic := fun E hE ↦ by
          obtain ⟨C, _, hEC⟩ := Finset.mem_biUnion.1 hE
          exact ((hspec C).1 E hEC).2.1
        isLocallyCylindrical := fun E hE ↦ by
          obtain ⟨C, _, hEC⟩ := Finset.mem_biUnion.1 hE
          exact ((hspec C).1 E hEC).2.2.1
        signInvariant := fun E hE p hp ↦ by
          obtain ⟨C, _, hEC⟩ := Finset.mem_biUnion.1 hE
          exact ((hspec C).1 E hEC).2.2.2.2.1 p hp
        pairwiseDisjoint := fun E₁ h₁ E₂ h₂ hne ↦ by
          obtain ⟨C₁, _, hE₁⟩ := Finset.mem_biUnion.1 h₁
          obtain ⟨C₂, _, hE₂⟩ := Finset.mem_biUnion.1 h₂
          rcases eq_or_ne C₁.1 C₂.1 with hCeq | hCne
          · have hsub : C₁ = C₂ := Subtype.ext hCeq
            subst hsub
            exact (hspec C₁).2.1 E₁ hE₁ E₂ hE₂ hne
          · have hdisj := prev.pairwiseDisjoint C₁.1 C₁.2 C₂.1 C₂.2 hCne
            have h1 := ((hspec C₁).1 E₁ hE₁).2.2.2.1
            have h2 := ((hspec C₂).1 E₂ hE₂).2.2.2.1
            refine disjoint_left.2 fun y hy₁ hy₂ ↦
              disjoint_left.1 hdisj (h1 ▸ mem_image_of_mem Fin.init hy₁)
                (h2 ▸ mem_image_of_mem Fin.init hy₂)
        cover := fun y ↦ by
          obtain ⟨C, hC, hyC⟩ := prev.cover (Fin.init y)
          obtain ⟨E, hEC, hyE⟩ := (hspec ⟨C, hC⟩).2.2 y hyC
          exact ⟨E, Finset.mem_biUnion.2 ⟨⟨C, hC⟩, Finset.mem_attach _ _, hEC⟩, hyE⟩
      }

/-- The finite Collins-adapted CAD of `ℝʲ` associated to a `PolyTower top` (`j ≤ top`). -/
noncomputable def towerCAD {top : ℕ} (T : PolyTower top) (j : ℕ) (hj : j ≤ top) :
    Finset (Set (Fin j → ℝ)) :=
  (buildTowerCAD T j hj).cells

/-- Full specification of `towerCAD T j hj`: finite pairwise-disjoint decomposition of `ℝʲ` into
connected, rational-semialgebraic, locally cylindrical `T`-sign-invariant cells. -/
theorem towerCAD_spec {top : ℕ} (T : PolyTower top) (j : ℕ) (hj : j ≤ top) :
    (∀ E ∈ towerCAD T j hj,
      IsCell E ∧ IsQSemialgebraic E ∧ IsLocallyCylindrical E ∧
        ∀ p ∈ T.polys j hj, SignInvariantPoly p E) ∧
    (∀ E₁ ∈ towerCAD T j hj, ∀ E₂ ∈ towerCAD T j hj, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
    (∀ x : Fin j → ℝ, ∃ E ∈ towerCAD T j hj, x ∈ E) :=
  ⟨fun E hE ↦ ⟨(buildTowerCAD T j hj).isCell E hE,
    (buildTowerCAD T j hj).isQSemialgebraic E hE,
    (buildTowerCAD T j hj).isLocallyCylindrical E hE,
    (buildTowerCAD T j hj).signInvariant E hE⟩,
   (buildTowerCAD T j hj).pairwiseDisjoint,
   (buildTowerCAD T j hj).cover⟩

/-- The unique cell of `towerCAD T j hj` containing a point `x : Fin j → ℝ`. -/
noncomputable def towerCADCell {top : ℕ} (T : PolyTower top) (j : ℕ) (hj : j ≤ top)
    (x : Fin j → ℝ) : Set (Fin j → ℝ) :=
  Classical.choose ((towerCAD_spec T j hj).2.2 x)

/-- Membership of `towerCADCell T j hj x` in `towerCAD T j hj` and containment of `x`. -/
theorem towerCADCell_spec {top : ℕ} (T : PolyTower top) (j : ℕ) (hj : j ≤ top) (x : Fin j → ℝ) :
    towerCADCell T j hj x ∈ towerCAD T j hj ∧ x ∈ towerCADCell T j hj x :=
  Classical.choose_spec ((towerCAD_spec T j hj).2.2 x)

/-- Every `towerCAD` cell containing `x` lies inside `maxSignInvariantCell P x` whenever
`P ⊆ T.polys j hj`. -/
theorem towerCAD_subset_maxSignInvariantCell {top : ℕ} (T : PolyTower top) (j : ℕ) (hj : j ≤ top)
    {P : Finset (MvPolynomial (Fin j) ℚ)} (hP : P ⊆ T.polys j hj) {x : Fin j → ℝ}
    {E : Set (Fin j → ℝ)} (hE : E ∈ towerCAD T j hj) (hxE : x ∈ E) :
    E ⊆ maxSignInvariantCell P x := by
  have hspec := (towerCAD_spec T j hj).1 E hE
  refine hspec.1.isPreconnected.subset_connectedComponentIn hxE fun y hy p hp ↦ ?_
  exact TauCeti.signInvariant_def.1 (hspec.2.2.2 p (hP hp)) y hy x hxE

/-- Every cell of `towerCAD T j hj` is either contained in or disjoint from
`maxSignInvariantCell P x` whenever `P ⊆ T.polys j hj`. -/
theorem towerCAD_subset_or_disjoint_maxSignInvariantCell {top : ℕ} (T : PolyTower top) (j : ℕ)
    (hj : j ≤ top) {P : Finset (MvPolynomial (Fin j) ℚ)} (hP : P ⊆ T.polys j hj)
    (x : Fin j → ℝ) {E : Set (Fin j → ℝ)} (hE : E ∈ towerCAD T j hj) :
    E ⊆ maxSignInvariantCell P x ∨ Disjoint E (maxSignInvariantCell P x) := by
  by_cases hne : (E ∩ maxSignInvariantCell P x).Nonempty
  · left
    obtain ⟨y, hyE, hyC⟩ := hne
    have hsub : E ⊆ maxSignInvariantCell P y :=
      towerCAD_subset_maxSignInvariantCell T j hj hP hE hyE
    have hsame : maxSignInvariantCell P y = maxSignInvariantCell P x := by
      have hyS : y ∈ signEqSet P x := maxSignInvariantCell_subset_signEqSet P x hyC
      have hseq : signEqSet P y = signEqSet P x := by
        ext z
        exact ⟨fun h p hp ↦ (h p hp).trans (hyS p hp),
          fun h p hp ↦ (h p hp).trans (hyS p hp).symm⟩
      rw [maxSignInvariantCell_eq, maxSignInvariantCell_eq, hseq]
      exact (connectedComponentIn_eq hyC).symm
    rwa [← hsame]
  · right
    exact Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne)

/-- Finite unions over a `Finset` preserve `IsQSemialgebraic`. -/
theorem isQSemialgebraic_biUnion_finset {i : ℕ} {α : Type*} (F : Finset α)
    (f : α → Set (Fin i → ℝ)) (hf : ∀ a ∈ F, IsQSemialgebraic (f a)) :
    IsQSemialgebraic (⋃ a ∈ F, f a) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using (isQSemialgebraic_empty (n := i))
  | insert a s ha ih =>
    have hEq : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by
      ext x; simp
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Rational semialgebraicity of `C(P, s)`**: every maximal sign-invariant cell
`maxSignInvariantCell P s` is `IsQSemialgebraic` (realized as a finite union of `towerCAD` cells).
-/
theorem isQSemialgebraic_maxSignInvariantCell {i : ℕ}
    (P : Finset (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) :
    IsQSemialgebraic (maxSignInvariantCell P s) := by
  classical
  let T := singleLevelTower P
  let F := (towerCAD T i le_rfl).filter fun E ↦ E ⊆ maxSignInvariantCell P s
  have hEq : maxSignInvariantCell P s = ⋃ E ∈ F, E := by
    ext x
    simp only [mem_iUnion, exists_prop, F, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨E, hE, hxE⟩ := (towerCAD_spec T i le_rfl).2.2 x
      rcases towerCAD_subset_or_disjoint_maxSignInvariantCell T i le_rfl
        (subset_singleLevelTower_top P) s hE with hsub | hdisj
      · exact ⟨E, ⟨hE, hsub⟩, hxE⟩
      · exact (disjoint_left.1 hdisj hxE hx).elim
    · rintro ⟨E, ⟨_, hsub⟩, hxE⟩
      exact hsub hxE
  rw [hEq]
  exact isQSemialgebraic_biUnion_finset F id fun E hE ↦
    ((towerCAD_spec T i le_rfl).1 E (Finset.mem_filter.1 hE).1).2.1

/-- **Step compatibility**: if `B ⊆ ℝᵏ` is compatible with `towerCAD T k _` (every cell is `⊆ B`
or disjoint from `B`), and `I : SymbolicInterval k` has `I.definingPolys ⊆ T.polys (k + 1) hk`,
then `extSet B I` is compatible with `towerCAD T (k + 1) hk`. -/
theorem towerCAD_subset_or_disjoint_extSet {top k : ℕ} (T : PolyTower top) (hk : k + 1 ≤ top)
    {B : Set (Fin k → ℝ)}
    (hB : ∀ C ∈ towerCAD T k (Nat.le_of_succ_le hk), C ⊆ B ∨ Disjoint C B)
    {I : SymbolicInterval k} (hI : I.definingPolys ⊆ T.polys (k + 1) hk) :
    ∀ E ∈ towerCAD T (k + 1) hk, E ⊆ extSet B I ∨ Disjoint E (extSet B I) := by
  classical
  intro E hE
  unfold towerCAD buildTowerCAD at hE
  dsimp only at hE
  obtain ⟨C, _, hEC⟩ := Finset.mem_biUnion.1 hE
  let prev := buildTowerCAD T k (Nat.le_of_succ_le hk)
  let delin : TauCeti.Delineation fun (p : T.polys (k + 1) hk) (x : C.1) ↦
      specializeLast x.1 p.1 :=
    Classical.choice <| nonempty_delineation_of_signInvariant_collinsCellProjection
      (prev.isCell C.1 C.2).isPreconnected fun q hq ↦
        prev.signInvariant C.1 C.2 q (T.closed k hk hq)
  have hspec := liftDelineationCells_spec delin
    (prev.isCell C.1 C.2) (prev.isQSemialgebraic C.1 C.2) (prev.isLocallyCylindrical C.1 C.2)
  have hproj : Fin.init '' E = C.1 := ((hspec.1 E hEC).2.2.2.1)
  rcases hB C.1 C.2 with hCB | hCdisj
  · rcases (hspec.1 E hEC).2.2.2.2.2 I hI with hsub | hdisj
    · left
      exact hsub.trans fun y hy ↦
        (mem_extSet_iff B I y).2 ⟨hCB ((mem_extSet_iff C.1 I y).1 hy).1,
          ((mem_extSet_iff C.1 I y).1 hy).2⟩
    · right
      refine disjoint_left.2 fun y hyE hyBI ↦ ?_
      have hyC : Fin.init y ∈ C.1 := hproj ▸ mem_image_of_mem Fin.init hyE
      exact disjoint_left.1 hdisj hyE
        ((mem_extSet_iff C.1 I y).2 ⟨hyC, ((mem_extSet_iff B I y).1 hyBI).2⟩)
  · right
    refine disjoint_left.2 fun y hyE hyBI ↦
      disjoint_left.1 hCdisj (hproj ▸ mem_image_of_mem Fin.init hyE)
        ((mem_extSet_iff B I y).1 hyBI).1

/-- **Box compatibility**: over any base `B ⊆ ℝ^{base}` compatible with `towerCAD T base _`, every
tower-adapted `SymbolicBox base m` (`m ≤ top`) is compatible with `towerCAD T m _`. -/
theorem towerCAD_subset_or_disjoint_boxSet {base top : ℕ} (T : PolyTower top) :
    ∀ {m : ℕ} (hm : m ≤ top) (box : SymbolicBox base m) {B : Set (Fin base → ℝ)},
      (∀ C ∈ towerCAD T base (box.le_top.trans hm), C ⊆ B ∨ Disjoint C B) →
      box.AdaptedTo T hm →
      ∀ E ∈ towerCAD T m hm, E ⊆ box.boxSet B ∨ Disjoint E (box.boxSet B)
  | _, _, .nil, _, hB, _ => by
      simpa using hB
  | _, hm, .snoc init last, B, hB, hbox => by
      rw [SymbolicBox.boxSet_snoc]
      exact towerCAD_subset_or_disjoint_extSet T hm
        (towerCAD_subset_or_disjoint_boxSet T (Nat.le_of_succ_le hm) init hB hbox.1) hbox.2

/-- A single `towerCAD` cell `C₀ ∈ towerCAD T j hj` is compatible with `towerCAD T j hj`. -/
theorem towerCAD_compat_singleton {top j : ℕ} (T : PolyTower top) (hj : j ≤ top)
    {C₀ : Set (Fin j → ℝ)} (hC₀ : C₀ ∈ towerCAD T j hj) :
    ∀ C ∈ towerCAD T j hj, C ⊆ C₀ ∨ Disjoint C C₀ := by
  intro C hC
  rcases eq_or_ne C C₀ with rfl | hne
  · exact Or.inl Subset.rfl
  · exact Or.inr ((towerCAD_spec T j hj).2.1 C hC C₀ hC₀ hne)

/-! ### Termination measure `fiberCellCount` -/

/-- The finite number of cells of `towerCAD T top le_rfl` contained in `box.boxSet E_s`, where
`E_s = towerCADCell T base h s`. Used as the strictly decreasing well-founded measure for
Algorithms 5 and 7. -/
noncomputable def fiberCellCount {base top : ℕ} (T : PolyTower top) (h : base ≤ top)
    (s : Fin base → ℝ) (box : SymbolicBox base top) : ℕ := by
  classical
  exact ((towerCAD T top le_rfl).filter fun E ↦
    E ⊆ box.boxSet (towerCADCell T base h s)).card

/-- **Strict decrease lemma for `fiberCellCount`**: whenever `box_q` and `box'` are disjoint
tower-adapted subboxes of `box` over `E_s = towerCADCell T base h s`, and `box'` contains a point
`r ∈ box'.boxSet E_s`, we have `fiberCellCount T h s box_q < fiberCellCount T h s box`. -/
theorem fiberCellCount_lt_of_disjoint_sub {base top : ℕ} (T : PolyTower top) (h : base ≤ top)
    (s : Fin base → ℝ) {box box' box_q : SymbolicBox base top}
    (hbox' : box'.AdaptedTo T le_rfl)
    {r : Fin top → ℝ} (hr : r ∈ box'.boxSet (towerCADCell T base h s))
    (hsub' : box'.boxSet (towerCADCell T base h s) ⊆ box.boxSet (towerCADCell T base h s))
    (hsubq : box_q.boxSet (towerCADCell T base h s) ⊆ box.boxSet (towerCADCell T base h s))
    (hdisj : Disjoint (box_q.boxSet (towerCADCell T base h s))
      (box'.boxSet (towerCADCell T base h s))) :
    fiberCellCount T h s box_q < fiberCellCount T h s box := by
  classical
  unfold fiberCellCount
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro E hE
    rw [Finset.mem_filter] at hE ⊢
    exact ⟨hE.1, hE.2.trans hsubq⟩
  · intro hEq
    set Er := towerCADCell T top le_rfl r
    have hEr_mem : Er ∈ towerCAD T top le_rfl := (towerCADCell_spec T top le_rfl r).1
    have hr_Er : r ∈ Er := (towerCADCell_spec T top le_rfl r).2
    have hcompat := towerCAD_subset_or_disjoint_boxSet T le_rfl box'
      (towerCAD_compat_singleton T h (towerCADCell_spec T base h s).1) hbox' Er hEr_mem
    have hEr_sub' : Er ⊆ box'.boxSet (towerCADCell T base h s) := by
      rcases hcompat with hsub | hd
      · exact hsub
      · exact (disjoint_left.1 hd hr_Er hr).elim
    have hEr_in : Er ∈ (towerCAD T top le_rfl).filter
        fun E ↦ E ⊆ box.boxSet (towerCADCell T base h s) :=
      Finset.mem_filter.2 ⟨hEr_mem, hEr_sub'.trans hsub'⟩
    rw [← hEq, Finset.mem_filter] at hEr_in
    exact disjoint_left.1 hdisj (hEr_in.2 hr_Er) hr

end Papers.arxiv_2508_00505
