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

public import Papers.arxiv_2508_00505.QuantifierElim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendix A Optimizations, Post-Processing, and Concrete Non-Degenerate Witnesses

This module formalizes Appendix A of the paper (`main.tex:1067-1113`) together with concrete
non-degenerate witnesses for the core definitions and headline theorems:

- **Appendix A.1 — Algorithm 8 (`splitIntervalImproved`, `splitBoxImproved`,
  `main.tex:1069-1100`)**: half-closed symbolic-interval splitting that emits at most **2**
  subintervals per level (vs. up to 4 in Algorithm 5), proved to yield an exact pairwise-disjoint
  partition over any delineated base (`splitIntervalImproved_partition`) with
  `(splitBoxImproved r box box').length ≤ 2 * (top - base)`.
- **Appendix A.2 — Post-processing and dual-polarity encoding (`main.tex:1103-1113`)**:
  - Adjacent same-label leaf merging (`mergeAdjacent`, `extSet_union_mergeAdjacent`,
    `NuCADBranches.mergeAdjacentLeaves`);
  - Uniform-label subtree collapsing (`NuCADNode.uniformLabel`, `NuCADNode.collapseUniform`,
    `collapseUniform_preserves_semantics`);
  - Complementarity (`trueSet_eq_compl_falseSet`) and dual `true` / `¬false` `QFFormula`
    encoding (`nucad_encode_true_and_neg_false`).
- **Concrete non-degenerate witnesses & worked examples**:
  - `example_nucad_noncylindrical_witness`: an explicit 2D `NuCADTree 0 2` (with `.refine`)
    witnessing `IsNuCAD Set.univ D ∧ ¬ IsCylindrical D`, proving Definition 3.1 strictly
    generalizes uniform CADs;
  - `example_nucad_over_witness`: non-vacuity witness for Definition 4.1 `IsNuCADOver` over the
    nontrivial base cell `{x ∈ ℝ¹ | x₁ > 0}`;
  - `example_qe_parabola`: worked bivariate quantifier elimination witness for
    `∃ x₂, x₂² + x₁ = 0 ↔ x₁ ≤ 0`.
-/

public section

namespace Papers.arxiv_2508_00505

open Set

/-! ### Appendix A.1: Algorithm 8 — Improved splitting with half-closed intervals -/

/-- Semantic equality of two lower bounds (including both root value and strict/weak flag) at a
base sample `s ∈ ℝᵏ`. -/
def LowerBound.sameBound {k : ℕ} (s : Fin k → ℝ) : LowerBound k → LowerBound k → Prop
  | .negInf, .negInf => True
  | .finite e₁ c₁, .finite e₂ c₂ => e₁.eval s = e₂.eval s ∧ c₁ = c₂
  | _, _ => False

/-- Semantic equality of two upper bounds (including both root value and strict/weak flag) at a
base sample `s ∈ ℝᵏ`. -/
def UpperBound.sameBound {k : ℕ} (s : Fin k → ℝ) : UpperBound k → UpperBound k → Prop
  | .posInf, .posInf => True
  | .finite e₁ c₁, .finite e₂ c₂ => e₁.eval s = e₂.eval s ∧ c₁ = c₂
  | _, _ => False

/-- Lower half-closed piece emitted by Algorithm 8 (`main.tex:1078-1086`): when `I'.lower` is
finite and semantically distinct from `I.lower`, emits the single interval `? I.l, I'.l ?'` with
upper strictness complementary to `I'.lower`. -/
noncomputable def splitIntervalImprovedLo {k : ℕ} (s : Fin k → ℝ)
    (I I' : SymbolicInterval k) : List (SymbolicInterval k) := by
  classical
  exact
    match I'.lower with
    | .negInf => []
    | .finite e' c' =>
        if LowerBound.sameBound s I.lower (.finite e' c') then []
        else [⟨I.lower, .finite e' (!c')⟩]

/-- Upper half-closed piece emitted by Algorithm 8 (`main.tex:1087-1089`): when `I'.upper` is
finite and semantically distinct from `I.upper`, emits the single interval `?' I'.u, I.u ?` with
lower strictness complementary to `I'.upper`. -/
noncomputable def splitIntervalImprovedHi {k : ℕ} (s : Fin k → ℝ)
    (I I' : SymbolicInterval k) : List (SymbolicInterval k) := by
  classical
  exact
    match I'.upper with
    | .posInf => []
    | .finite e' c' =>
        if UpperBound.sameBound s I.upper (.finite e' c') then []
        else [⟨.finite e' (!c'), I.upper⟩]

/-- **Algorithm 8 (Improved symbolic-interval splitting, `main.tex:1075-1090`)**: splits an
arbitrary (open, closed, or half-closed) interval `I` around a subinterval `I' ⊆ I` into at most
two complementary (possibly half-closed) symbolic intervals. -/
noncomputable def splitIntervalImproved {k : ℕ} (s : Fin k → ℝ)
    (I I' : SymbolicInterval k) : List (SymbolicInterval k) :=
  splitIntervalImprovedLo s I I' ++ splitIntervalImprovedHi s I I'

/-- Algorithm 8 emits at most 2 subintervals per level (compared to at most 4 in Algorithm 5). -/
theorem splitIntervalImproved_length_le {k : ℕ} (s : Fin k → ℝ)
    (I I' : SymbolicInterval k) :
    (splitIntervalImproved s I I').length ≤ 2 := by
  classical
  have hlo : (splitIntervalImprovedLo s I I').length ≤ 1 := by
    unfold splitIntervalImprovedLo
    cases I'.lower with
    | negInf => simp
    | finite e' c' => dsimp only; split_ifs <;> simp
  have hhi : (splitIntervalImprovedHi s I I').length ≤ 1 := by
    unfold splitIntervalImprovedHi
    cases I'.upper with
    | posInf => simp
    | finite e' c' => dsimp only; split_ifs <;> simp
  unfold splitIntervalImproved
  rw [List.length_append]
  omega

/-- Every defining polynomial of an Algorithm 8 piece comes from `I` or `I'`. -/
theorem splitIntervalImproved_definingPolys_subset {k : ℕ} (s : Fin k → ℝ)
    (I I' : SymbolicInterval k) :
    ∀ J ∈ splitIntervalImproved s I I', J.definingPolys ⊆ I.definingPolys ∪ I'.definingPolys := by
  classical
  intro J hJ p hp
  unfold splitIntervalImproved splitIntervalImprovedLo splitIntervalImprovedHi at hJ
  rw [List.mem_append] at hJ
  rw [Finset.mem_union]
  rcases hJ with hlo | hhi
  · cases hlb' : I'.lower with
    | negInf => simp [hlb'] at hlo
    | finite e' c' =>
      simp only [hlb'] at hlo
      split_ifs at hlo with hsame
      · cases hlo
      · rw [List.mem_singleton] at hlo
        subst hlo
        rw [SymbolicInterval.mem_definingPolys_iff] at hp
        rcases hp with ⟨e, c, hEq, rfl⟩ | ⟨e, c, hEq, rfl⟩
        · exact Or.inl ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
            (Or.inl ⟨e, c, hEq, rfl⟩))
        · injection hEq with he _
          subst he
          exact Or.inr ((SymbolicInterval.mem_definingPolys_iff I' e'.poly).2
            (Or.inl ⟨e', c', hlb', rfl⟩))
  · cases hub' : I'.upper with
    | posInf => simp [hub'] at hhi
    | finite e' c' =>
      simp only [hub'] at hhi
      split_ifs at hhi with hsame
      · cases hhi
      · rw [List.mem_singleton] at hhi
        subst hhi
        rw [SymbolicInterval.mem_definingPolys_iff] at hp
        rcases hp with ⟨e, c, hEq, rfl⟩ | ⟨e, c, hEq, rfl⟩
        · injection hEq with he _
          subst he
          exact Or.inr ((SymbolicInterval.mem_definingPolys_iff I' e'.poly).2
            (Or.inr ⟨e', c', hub', rfl⟩))
        · exact Or.inl ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
            (Or.inr ⟨e, c, hEq, rfl⟩))

private theorem not_lowerBound_finite_iff {k : ℕ} {e : IndexedRootExpr k} {c : Bool}
    {x : Fin k → ℝ} {v r : ℝ} (he : e.eval x = some v) :
    ¬ (LowerBound.finite e c).satisfies x r ↔ (UpperBound.finite e (!c)).satisfies x r := by
  rw [lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, he]
  cases c <;> simp

private theorem not_upperBound_finite_iff {k : ℕ} {e : IndexedRootExpr k} {c : Bool}
    {x : Fin k → ℝ} {v r : ℝ} (he : e.eval x = some v) :
    ¬ (UpperBound.finite e c).satisfies x r ↔ (LowerBound.finite e (!c)).satisfies x r := by
  rw [upperBound_satisfies_finite_iff, lowerBound_satisfies_finite_iff, he]
  cases c <;> simp

/-- **Exact Partition Theorem for Algorithm 8 (`splitIntervalImproved_partition`)**:
over any base `Bk ⊆ ℝᵏ` admitting a delineation `D` of `P ⊇ I.definingPolys ∪ I'.definingPolys`,
if `x₀ ∈ Bk`, `I'.fiber x₀` is nonempty, and `extSet Bk I' ⊆ extSet Bk I`, then `I'` together with
the at most 2 half-closed intervals in `splitIntervalImproved x₀.1 I I'` form an exact
pairwise-disjoint partition of `extSet Bk I`. -/
theorem splitIntervalImproved_partition {k : ℕ} {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)}
    {Bk : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : Bk) ↦ specializeLast x.1 p.1)
    {I I' : SymbolicInterval k} (hdef : I.definingPolys ⊆ P) (hdef' : I'.definingPolys ⊆ P)
    {x₀ : Bk} {r₀ : ℝ} (hr₀' : r₀ ∈ I'.fiber x₀.1) (hsub : extSet Bk I' ⊆ extSet Bk I) :
    let pieces := splitIntervalImproved x₀.1 I I'
    (I' :: pieces).Pairwise (fun A B ↦ Disjoint (extSet Bk A) (extSet Bk B)) ∧
    extSet Bk I = extSet Bk I' ∪ ⋃ J ∈ pieces, extSet Bk J := by
  classical
  have hr₀ : r₀ ∈ I.fiber x₀.1 := by
    have h := hsub ((mem_extSet_iff Bk I' (Fin.snoc x₀.1 r₀)).2
      ⟨by simp [x₀.2], by simpa using hr₀'⟩)
    simpa [mem_extSet_iff] using h
  -- Every root appearing in `I` or `I'` has a uniform root function `D.root j` on `Bk`.
  have hroot_of_eval {e : IndexedRootExpr k} (heP : e.poly ∈ P) {v : ℝ}
      (hev : e.eval x₀.1 = some v) :
      ∃ j : Fin D.count, D.root j x₀ = v ∧ ∀ x : Bk, e.eval x.1 = some (D.root j x) := by
    obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP hev
    have hj0 := hj x₀
    rw [hev] at hj0
    exact ⟨j, Option.some.inj hj0.symm, hj⟩
  -- Extract uniform root functions for `I'.lower` and `I'.upper` whenever finite:
  have hlb'_eval : ∀ e' c', I'.lower = .finite e' c' →
      ∃ j : Fin D.count, D.root j x₀ ≤ r₀ ∧ (c' = false → D.root j x₀ < r₀) ∧
        ∀ x : Bk, e'.eval x.1 = some (D.root j x) := by
    intro e' c' hlb'
    have h1 := ((mem_fiber_iff I' x₀.1 r₀).1 hr₀').1
    rw [hlb', lowerBound_satisfies_finite_iff] at h1
    obtain ⟨v, hev, hcmp⟩ := h1
    have heP : e'.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff I' e'.poly).2
      (Or.inl ⟨e', c', hlb', rfl⟩))
    obtain ⟨j, hj0, hj⟩ := hroot_of_eval heP hev
    refine ⟨j, ?_, ?_, hj⟩
    · cases c' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp <;> linarith
    · intro hc; subst hc; simp only [Bool.false_eq_true, ↓reduceIte] at hcmp; linarith
  have hub'_eval : ∀ e' c', I'.upper = .finite e' c' →
      ∃ j : Fin D.count, r₀ ≤ D.root j x₀ ∧ (c' = false → r₀ < D.root j x₀) ∧
        ∀ x : Bk, e'.eval x.1 = some (D.root j x) := by
    intro e' c' hub'
    have h2 := ((mem_fiber_iff I' x₀.1 r₀).1 hr₀').2
    rw [hub', upperBound_satisfies_finite_iff] at h2
    obtain ⟨v, hev, hcmp⟩ := h2
    have heP : e'.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff I' e'.poly).2
      (Or.inr ⟨e', c', hub', rfl⟩))
    obtain ⟨j, hj0, hj⟩ := hroot_of_eval heP hev
    refine ⟨j, ?_, ?_, hj⟩
    · cases c' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp <;> linarith
    · intro hc; subst hc; simp only [Bool.false_eq_true, ↓reduceIte] at hcmp; linarith
  -- Lower-bound consistency across `Bk`: if `I.lower.sameBound x₀ I'.lower`, they agree everywhere.
  have hsame_lo_eq (hs : LowerBound.sameBound x₀.1 I.lower I'.lower) (x : Bk) (r : ℝ) :
      I.lower.satisfies x.1 r ↔ I'.lower.satisfies x.1 r := by
    cases hlb : I.lower with
    | negInf =>
      cases hlb' : I'.lower with
      | negInf => simp
      | finite _ _ => simp [LowerBound.sameBound, hlb, hlb'] at hs
    | finite e c =>
      cases hlb' : I'.lower with
      | negInf => simp [LowerBound.sameBound, hlb, hlb'] at hs
      | finite e' c' =>
        simp only [LowerBound.sameBound, hlb, hlb'] at hs
        rcases hs with ⟨heval_eq, rfl⟩
        obtain ⟨j', _, _, hj'⟩ := hlb'_eval e' c hlb'
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
          (Or.inl ⟨e, c, hlb, rfl⟩))
        obtain ⟨j, hj0, hj⟩ := hroot_of_eval heP (heval_eq.trans (hj' x₀))
        have hjeq : j = j' := (D.strictMono_root x₀).injective hj0
        subst hjeq
        simp only [lowerBound_satisfies_finite_iff, hj x, hj' x]
  have hsame_hi_eq (hs : UpperBound.sameBound x₀.1 I.upper I'.upper) (x : Bk) (r : ℝ) :
      I.upper.satisfies x.1 r ↔ I'.upper.satisfies x.1 r := by
    cases hub : I.upper with
    | posInf =>
      cases hub' : I'.upper with
      | posInf => simp
      | finite _ _ => simp [UpperBound.sameBound, hub, hub'] at hs
    | finite e c =>
      cases hub' : I'.upper with
      | posInf => simp [UpperBound.sameBound, hub, hub'] at hs
      | finite e' c' =>
        simp only [UpperBound.sameBound, hub, hub'] at hs
        rcases hs with ⟨heval_eq, rfl⟩
        obtain ⟨j', _, _, hj'⟩ := hub'_eval e' c hub'
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
          (Or.inr ⟨e, c, hub, rfl⟩))
        obtain ⟨j, hj0, hj⟩ := hroot_of_eval heP (heval_eq.trans (hj' x₀))
        have hjeq : j = j' := (D.strictMono_root x₀).injective hj0
        subst hjeq
        simp only [upperBound_satisfies_finite_iff, hj x, hj' x]
  -- Key separation: at every `x : Bk` and `r : ℝ`, `¬ I'.lower.satisfies x r` implies
  -- `I'.upper.satisfies x r` (and `I.upper.satisfies x r` when `I.lower.satisfies x r` holds).
  have hnot_lo_imp_hi (x : Bk) (r : ℝ) (hno : ¬ I'.lower.satisfies x.1 r) :
      I'.upper.satisfies x.1 r := by
    cases hlb' : I'.lower with
    | negInf => simp [hlb'] at hno
    | finite el cl =>
      obtain ⟨jl, hjl0, hjl_lt, hjl⟩ := hlb'_eval el cl hlb'
      rw [hlb', not_lowerBound_finite_iff (hjl x)] at hno
      rw [upperBound_satisfies_finite_iff, hjl x] at hno
      obtain ⟨_, hEq, hle⟩ := hno
      injection hEq with hEq'; subst hEq'
      cases hub' : I'.upper with
      | posInf => simp
      | finite eu cu =>
        obtain ⟨ju, hju0, hju_lt, hju⟩ := hub'_eval eu cu hub'
        rw [upperBound_satisfies_finite_iff, hju x]
        refine ⟨D.root ju x, rfl, ?_⟩
        have hle_j : jl ≤ ju := (D.strictMono_root x₀).le_iff_le.1 (hjl0.trans hju0)
        have hroot_le : D.root jl x ≤ D.root ju x := (D.strictMono_root x).monotone hle_j
        cases cl <;> cases cu <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte] at hle ⊢
        · have hlt_j : jl < ju :=
            (D.strictMono_root x₀).lt_iff_lt.1 ((hjl_lt rfl).trans (hju_lt rfl))
          linarith [D.strictMono_root x hlt_j]
        · linarith
        · linarith
        · linarith
  have hnot_lo_imp_Ihi (x : Bk) (r : ℝ) (hno : ¬ I'.lower.satisfies x.1 r) :
      I.upper.satisfies x.1 r := by
    cases hlb' : I'.lower with
    | negInf => simp [hlb'] at hno
    | finite el cl =>
      obtain ⟨jl, hjl0, hjl_lt, hjl⟩ := hlb'_eval el cl hlb'
      rw [hlb', not_lowerBound_finite_iff (hjl x), upperBound_satisfies_finite_iff, hjl x] at hno
      obtain ⟨_, hEq, hle⟩ := hno
      injection hEq with hEq'; subst hEq'
      cases hub : I.upper with
      | posInf => simp
      | finite eu cu =>
        have h2 := ((mem_fiber_iff I x₀.1 r₀).1 hr₀).2
        rw [hub, upperBound_satisfies_finite_iff] at h2
        obtain ⟨v, hev, hcmp⟩ := h2
        have heP : eu.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I eu.poly).2
          (Or.inr ⟨eu, cu, hub, rfl⟩))
        obtain ⟨ju, hju0, hju⟩ := hroot_of_eval heP hev
        rw [upperBound_satisfies_finite_iff, hju x]
        refine ⟨D.root ju x, rfl, ?_⟩
        cases cl <;> cases cu <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte] at hle hcmp ⊢
        · have hlt_j : jl < ju := (D.strictMono_root x₀).lt_iff_lt.1
            ((hjl_lt rfl).trans (by linarith))
          linarith [D.strictMono_root x hlt_j]
        · have hle_j : jl ≤ ju := (D.strictMono_root x₀).le_iff_le.1 (by linarith)
          linarith [(D.strictMono_root x).monotone hle_j]
        · have hle_j : jl ≤ ju := (D.strictMono_root x₀).le_iff_le.1 (by linarith)
          linarith [(D.strictMono_root x).monotone hle_j]
        · have hle_j : jl ≤ ju := (D.strictMono_root x₀).le_iff_le.1 (by linarith)
          linarith [(D.strictMono_root x).monotone hle_j]
  have hnot_hi_imp_Ilo (x : Bk) (r : ℝ) (hno : ¬ I'.upper.satisfies x.1 r) :
      I.lower.satisfies x.1 r := by
    cases hub' : I'.upper with
    | posInf => simp [hub'] at hno
    | finite eu cu =>
      obtain ⟨ju, hju0, hju_lt, hju⟩ := hub'_eval eu cu hub'
      rw [hub', not_upperBound_finite_iff (hju x), lowerBound_satisfies_finite_iff, hju x] at hno
      obtain ⟨_, hEq, hle⟩ := hno
      injection hEq with hEq'; subst hEq'
      cases hlb : I.lower with
      | negInf => simp
      | finite el cl =>
        have h1 := ((mem_fiber_iff I x₀.1 r₀).1 hr₀).1
        rw [hlb, lowerBound_satisfies_finite_iff] at h1
        obtain ⟨v, hev, hcmp⟩ := h1
        have heP : el.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff I el.poly).2
          (Or.inl ⟨el, cl, hlb, rfl⟩))
        obtain ⟨jl, hjl0, hjl⟩ := hroot_of_eval heP hev
        rw [lowerBound_satisfies_finite_iff, hjl x]
        refine ⟨D.root jl x, rfl, ?_⟩
        cases cu <;> cases cl <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte] at hle hcmp ⊢
        · have hlt_j : jl < ju := (D.strictMono_root x₀).lt_iff_lt.1
            ((by linarith : D.root jl x₀ < r₀).trans (hju_lt rfl))
          linarith [D.strictMono_root x hlt_j]
        · have hle_j : jl ≤ ju := (D.strictMono_root x₀).le_iff_le.1 (by linarith)
          linarith [(D.strictMono_root x).monotone hle_j]
        · have hle_j : jl ≤ ju := (D.strictMono_root x₀).le_iff_le.1 (by linarith)
          linarith [(D.strictMono_root x).monotone hle_j]
        · have hle_j : jl ≤ ju := (D.strictMono_root x₀).le_iff_le.1 (by linarith)
          linarith [(D.strictMono_root x).monotone hle_j]
  -- Characterize membership in `splitIntervalImprovedLo` and `splitIntervalImprovedHi`:
  set loL := splitIntervalImprovedLo x₀.1 I I'
  set hiL := splitIntervalImprovedHi x₀.1 I I'
  have hlo_mem (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
      (∃ J ∈ loL, y ∈ extSet Bk J) ↔
        I.lower.satisfies (Fin.init y) (y (Fin.last k)) ∧
        ¬ I'.lower.satisfies (Fin.init y) (y (Fin.last k)) := by
    unfold loL splitIntervalImprovedLo
    cases hlb' : I'.lower with
    | negInf => simp
    | finite e' c' =>
      obtain ⟨j', _, _, hj'⟩ := hlb'_eval e' c' hlb'
      dsimp only
      split_ifs with hsame
      · have heq := hsame_lo_eq (hlb'.symm ▸ hsame) ⟨Fin.init y, hyB⟩ (y (Fin.last k))
        rw [hlb'] at heq
        simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and, not_not]
        exact heq.1
      · simp only [List.mem_singleton, exists_eq_left, mem_extSet_iff, mem_fiber_iff, hyB, true_and]
        rw [← not_lowerBound_finite_iff (hj' ⟨Fin.init y, hyB⟩)]
  have hhi_mem (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
      (∃ J ∈ hiL, y ∈ extSet Bk J) ↔
        ¬ I'.upper.satisfies (Fin.init y) (y (Fin.last k)) ∧
        I.upper.satisfies (Fin.init y) (y (Fin.last k)) := by
    unfold hiL splitIntervalImprovedHi
    cases hub' : I'.upper with
    | posInf => simp
    | finite e' c' =>
      obtain ⟨j', _, _, hj'⟩ := hub'_eval e' c' hub'
      dsimp only
      split_ifs with hsame
      · have heq := hsame_hi_eq (hub'.symm ▸ hsame) ⟨Fin.init y, hyB⟩ (y (Fin.last k))
        rw [hub'] at heq
        simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
        intro hno h2
        exact hno (heq.1 h2)
      · simp only [List.mem_singleton, exists_eq_left, mem_extSet_iff, mem_fiber_iff, hyB, true_and]
        rw [← not_upperBound_finite_iff (hj' ⟨Fin.init y, hyB⟩)]
  have hlo_len : loL.length ≤ 1 := by
    unfold loL splitIntervalImprovedLo
    cases I'.lower with | negInf => simp | finite _ _ => dsimp only; split_ifs <;> simp
  have hhi_len : hiL.length ≤ 1 := by
    unfold hiL splitIntervalImprovedHi
    cases I'.upper with | posInf => simp | finite _ _ => dsimp only; split_ifs <;> simp
  have hpw_le1 {L : List (SymbolicInterval k)} (hL : L.length ≤ 1) :
      L.Pairwise (fun A B ↦ Disjoint (extSet Bk A) (extSet Bk B)) := by
    cases L with
    | nil => exact List.Pairwise.nil
    | cons a t =>
      cases t with
      | nil => exact List.pairwise_singleton _ _
      | cons _ _ => simp at hL
  dsimp only [splitIntervalImproved]
  refine ⟨?_, ?_⟩
  · refine List.pairwise_cons.2 ⟨fun J hJ ↦ ?_, List.pairwise_append.2 ⟨hpw_le1 hlo_len,
      hpw_le1 hhi_len, fun J₁ hJ₁ J₂ hJ₂ ↦ ?_⟩⟩
    · rw [List.mem_append] at hJ
      rcases hJ with hJlo | hJhi
      · refine disjoint_left.2 fun y hy' hyJ ↦ ?_
        have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy').1
        have h1 := ((mem_fiber_iff _ _ _).1 ((mem_extSet_iff _ _ _).1 hy').2).1
        exact ((hlo_mem y hyB).1 ⟨J, hJlo, hyJ⟩).2 h1
      · refine disjoint_left.2 fun y hy' hyJ ↦ ?_
        have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy').1
        have h2 := ((mem_fiber_iff _ _ _).1 ((mem_extSet_iff _ _ _).1 hy').2).2
        exact ((hhi_mem y hyB).1 ⟨J, hJhi, hyJ⟩).1 h2
    · refine disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
      have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy₁).1
      have hno_lo := ((hlo_mem y hyB).1 ⟨J₁, hJ₁, hy₁⟩).2
      have hno_hi := ((hhi_mem y hyB).1 ⟨J₂, hJ₂, hy₂⟩).1
      exact hno_hi (hnot_lo_imp_hi ⟨Fin.init y, hyB⟩ (y (Fin.last k)) hno_lo)
  · ext y
    simp only [mem_union, mem_iUnion, List.mem_append, exists_prop]
    constructor
    · intro hyI
      have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hyI).1
      have hfib := (mem_fiber_iff _ _ _).1 ((mem_extSet_iff _ _ _).1 hyI).2
      by_cases hlo' : I'.lower.satisfies (Fin.init y) (y (Fin.last k))
      · by_cases hhi' : I'.upper.satisfies (Fin.init y) (y (Fin.last k))
        · exact Or.inl ((mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2 ⟨hlo', hhi'⟩⟩)
        · obtain ⟨J, hJ, hyJ⟩ := (hhi_mem y hyB).2 ⟨hhi', hfib.2⟩
          exact Or.inr ⟨J, Or.inr hJ, hyJ⟩
      · obtain ⟨J, hJ, hyJ⟩ := (hlo_mem y hyB).2 ⟨hfib.1, hlo'⟩
        exact Or.inr ⟨J, Or.inl hJ, hyJ⟩
    · rintro (hy' | ⟨J, hJlo | hJhi, hyJ⟩)
      · exact hsub hy'
      · have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hyJ).1
        obtain ⟨h1, hno⟩ := (hlo_mem y hyB).1 ⟨J, hJlo, hyJ⟩
        exact (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
          ⟨h1, hnot_lo_imp_Ihi ⟨Fin.init y, hyB⟩ (y (Fin.last k)) hno⟩⟩
      · have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hyJ).1
        obtain ⟨hno, h2⟩ := (hhi_mem y hyB).1 ⟨J, hJhi, hyJ⟩
        exact (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
          ⟨hnot_hi_imp_Ilo ⟨Fin.init y, hyB⟩ (y (Fin.last k)) hno, h2⟩⟩

/-- **Algorithm 8 lifted to symbolic boxes (`splitBoxImproved`, `main.tex:1075-1100`)**: replaces
Algorithm 5's `splitInterval` with `splitIntervalImproved`, emitting at most `2 * (top - base)`
subboxes instead of `4 * (top - base)`. -/
noncomputable def splitBoxImproved :
    {base top : ℕ} → (Fin top → ℝ) → SymbolicBox base top → SymbolicBox base top →
    List (SymbolicBox base top)
  | _, _, _, .nil, .nil => []
  | _, _, r, .snoc init last, .snoc init' last' =>
      (splitBoxImproved (Fin.init r) init init').map (fun q ↦ SymbolicBox.snoc q last) ++
      (splitIntervalImproved (Fin.init r) last last').map (fun J ↦ SymbolicBox.snoc init' J)
  | _ + 1, _, _, .nil, .snoc init' _ => (Nat.not_succ_le_self _ init'.le_top).elim
  | _ + 1, _, _, .snoc init _, .nil => (Nat.not_succ_le_self _ init.le_top).elim

/-- Upper bound on the number of subboxes emitted by Algorithm 8: at most `2 * (top - base)`. -/
theorem splitBoxImproved_length_le :
    ∀ {base top : ℕ} (r : Fin top → ℝ) (box box' : SymbolicBox base top),
      (splitBoxImproved r box box').length ≤ 2 * (top - base)
  | _, _, _, .nil, .nil => by simp [splitBoxImproved]
  | _ + 1, _, _, .nil, .snoc init' _ => (Nat.not_succ_le_self _ init'.le_top).elim
  | _ + 1, _, _, .snoc init _, .nil => (Nat.not_succ_le_self _ init.le_top).elim
  | base, k + 1, r, .snoc init last, .snoc init' last' => by
      have hEq : splitBoxImproved r (init.snoc last) (init'.snoc last') =
          (splitBoxImproved (Fin.init r) init init').map (fun q ↦ SymbolicBox.snoc q last) ++
          (splitIntervalImproved (Fin.init r) last last').map (fun J ↦ SymbolicBox.snoc init' J) :=
        rfl
      rw [hEq, List.length_append, List.length_map, List.length_map]
      have h1 := splitBoxImproved_length_le (Fin.init r) init init'
      have h2 := splitIntervalImproved_length_le (Fin.init r) last last'
      have hle : base ≤ k := init.le_top
      omega

/-! ### Appendix A.2: NuCAD Post-Processing and Dual-Polarity Encoding -/

/-- Adjacent interval merging (`main.tex:1106`, Rule 1): combines `I₁` and `I₂` into
`⟨I₁.lower, I₂.upper⟩`. -/
@[expose]
def mergeAdjacent {k : ℕ} (I₁ I₂ : SymbolicInterval k) : SymbolicInterval k :=
  ⟨I₁.lower, I₂.upper⟩

/-- **Soundness of Rule (1) interval merging (`extSet_union_mergeAdjacent`, `main.tex:1106`)**:
when `I₁` ends at `e` (`c₁`) and `I₂` begins at `e` (`c₂`) with at least one bound closed
(`c₁ || c₂ = true`), and on `S` the root `e` evaluates to a real value lying within
`[I₁.lower, I₂.upper]`, then `extSet S I₁ ∪ extSet S I₂ = extSet S (mergeAdjacent I₁ I₂)`. -/
theorem extSet_union_mergeAdjacent {k : ℕ} {S : Set (Fin k → ℝ)}
    {I₁ I₂ : SymbolicInterval k} {e : IndexedRootExpr k} {c₁ c₂ : Bool}
    (h1 : I₁.upper = .finite e c₁) (h2 : I₂.lower = .finite e c₂)
    (hclosed : (c₁ || c₂) = true)
    (hroot : ∀ x ∈ S, ∃ v : ℝ, e.eval x = some v ∧
      I₁.lower.satisfies x v ∧ I₂.upper.satisfies x v) :
    extSet S I₁ ∪ extSet S I₂ = extSet S (mergeAdjacent I₁ I₂) := by
  ext y
  simp only [mem_union, mem_extSet_iff, mem_fiber_iff, mergeAdjacent]
  constructor
  · rintro (⟨hyS, hlo1, hhi1⟩ | ⟨hyS, hlo2, hhi2⟩)
    · obtain ⟨v, hv, _, hhi2v⟩ := hroot (Fin.init y) hyS
      rw [h1, upperBound_satisfies_finite_iff, hv] at hhi1
      obtain ⟨_, hEq, hle⟩ := hhi1
      injection hEq with hEq'; subst hEq'
      refine ⟨hyS, hlo1, ?_⟩
      cases hub2 : I₂.upper with
      | posInf => simp
      | finite eu cu =>
        rw [hub2, upperBound_satisfies_finite_iff] at hhi2v
        rw [upperBound_satisfies_finite_iff]
        obtain ⟨u, heu, hvu⟩ := hhi2v
        refine ⟨u, heu, ?_⟩
        cases c₁ <;> cases cu <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle hvu ⊢ <;>
          linarith
    · obtain ⟨v, hv, hlo1v, _⟩ := hroot (Fin.init y) hyS
      rw [h2, lowerBound_satisfies_finite_iff, hv] at hlo2
      obtain ⟨_, hEq, hle⟩ := hlo2
      injection hEq with hEq'; subst hEq'
      refine ⟨hyS, ?_, hhi2⟩
      cases hlb1 : I₁.lower with
      | negInf => simp
      | finite el cl =>
        rw [hlb1, lowerBound_satisfies_finite_iff] at hlo1v
        rw [lowerBound_satisfies_finite_iff]
        obtain ⟨l, hel, hlv⟩ := hlo1v
        refine ⟨l, hel, ?_⟩
        cases c₂ <;> cases cl <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle hlv ⊢ <;>
          linarith
  · rintro ⟨hyS, hlo1, hhi2⟩
    obtain ⟨v, hv, _, _⟩ := hroot (Fin.init y) hyS
    rcases lt_trichotomy (y (Fin.last k)) v with hlt | heq | hgt
    · left
      refine ⟨hyS, hlo1, ?_⟩
      rw [h1, upperBound_satisfies_finite_iff, hv]
      exact ⟨v, rfl, by cases c₁ <;> simp [le_of_lt hlt, hlt]⟩
    · cases c₁ with
      | true =>
        left
        refine ⟨hyS, hlo1, ?_⟩
        rw [h1, upperBound_satisfies_finite_iff, hv]
        exact ⟨v, rfl, by simp [heq]⟩
      | false =>
        cases c₂ with
        | false => simp at hclosed
        | true =>
          right
          refine ⟨hyS, ?_, hhi2⟩
          rw [h2, lowerBound_satisfies_finite_iff, hv]
          exact ⟨v, rfl, by simp [heq]⟩
    · right
      refine ⟨hyS, ?_, hhi2⟩
      rw [h2, lowerBound_satisfies_finite_iff, hv]
      exact ⟨v, rfl, by cases c₂ <;> simp [le_of_lt hgt, hgt]⟩

mutual
/-- Returns `some b` iff every leaf inside the `NuCADNode` carries truth label `b` (and the
subtree has at least one leaf), implementing the check for Rule (2) (`main.tex:1106`). -/
def NuCADNode.uniformLabel {base top : ℕ} : {lvl : ℕ} → NuCADNode base top lvl → Option Bool
  | _, .leaf b => some b
  | _, .branch _ ch => NuCADBranches.uniformLabel ch
  | _, .refine _ ch => NuCADBranches.uniformLabel ch

/-- Returns `some b` iff the branch list is nonempty and every child has `uniformLabel = some b`. -/
def NuCADBranches.uniformLabel {base top : ℕ} :
    {lvl : ℕ} → NuCADBranches base top lvl → Option Bool
  | _, .nil => none
  | _, .cons _ child .nil => NuCADNode.uniformLabel child
  | _, .cons _ child (.cons I₂ child₂ rest) =>
      match NuCADNode.uniformLabel child, NuCADBranches.uniformLabel (.cons I₂ child₂ rest) with
      | some b₁, some b₂ => if b₁ = b₂ then some b₁ else none
      | _, _ => none
end

mutual
/-- Every labeled cell of a node with `uniformLabel = some b₀` carries label `b₀`. -/
theorem NuCADNode.label_eq_of_uniformLabel {base top : ℕ} (B : Set (Fin base → ℝ)) :
    ∀ {lvl : ℕ} (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl) (b₀ : Bool),
      t.uniformLabel = some b₀ →
      ∀ C b, (C, b) ∈ t.denoteLabeledCells B h S → b = b₀
  | _, _, _, .leaf b₁, b₀, hu, _, _, hmem => by
      simp only [NuCADNode.uniformLabel, Option.some.injEq] at hu
      simp only [NuCADNode.denoteLabeledCells_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem.2.trans hu
  | _, _, S, .branch hlt ch, b₀, hu, C, b, hmem => by
      rw [NuCADNode.denoteLabeledCells_branch] at hmem
      exact NuCADBranches.label_eq_of_uniformLabel B hlt S ch b₀ hu C b hmem
  | _, _, S, .refine hlt ch, b₀, hu, C, b, hmem => by
      simp only [NuCADNode.denoteLabeledCells_refine, List.mem_map] at hmem
      obtain ⟨⟨C', b'⟩, hmem', hEq⟩ := hmem
      have hb' : b' = b := congrArg Prod.snd hEq
      exact hb' ▸ NuCADBranches.label_eq_of_uniformLabel B hlt B ch b₀ hu C' b' hmem'

/-- Every labeled cell of a branch list with `uniformLabel = some b₀` carries label `b₀`. -/
theorem NuCADBranches.label_eq_of_uniformLabel {base top : ℕ} (B : Set (Fin base → ℝ)) :
    ∀ {lvl : ℕ} (hlt : lvl < top) (S : Set (Fin lvl → ℝ)) (ch : NuCADBranches base top lvl)
      (b₀ : Bool), ch.uniformLabel = some b₀ →
      ∀ C b, (C, b) ∈ ch.denoteLabeledCells B hlt S → b = b₀
  | _, _, _, .nil, _, hu, _, _, _ => by cases hu
  | _, hlt, S, .cons I child .nil, b₀, hu, C, b, hmem => by
      simp only [NuCADBranches.denoteLabeledCells_cons, NuCADBranches.denoteLabeledCells_nil,
        List.append_nil] at hmem
      exact NuCADNode.label_eq_of_uniformLabel B hlt (extSet S I) child b₀ hu C b hmem
  | _, hlt, S, .cons I₁ child₁ (.cons I₂ child₂ rest), b₀, hu, C, b, hmem => by
      unfold NuCADBranches.uniformLabel at hu
      cases h1 : child₁.uniformLabel with
      | none => simp [h1] at hu
      | some b₁ =>
        cases h2 : (NuCADBranches.cons I₂ child₂ rest).uniformLabel with
        | none => simp [h1, h2] at hu
        | some b₂ =>
          simp only [h1, h2] at hu
          split_ifs at hu with hbeq
          · injection hu with hb10; subst hb10; subst hbeq
            rw [NuCADBranches.denoteLabeledCells_cons, List.mem_append] at hmem
            rcases hmem with hmem1 | hmem2
            · exact NuCADNode.label_eq_of_uniformLabel B hlt (extSet S I₁) child₁ b₁ h1 C b hmem1
            · exact NuCADBranches.label_eq_of_uniformLabel B hlt S (.cons I₂ child₂ rest) b₁ h2
                C b hmem2
end

mutual
/-- **Rule (2) post-processing (`collapseUniform`, `main.tex:1106`)**: recursively replaces every
subtree whose leaves all carry the same truth label `b` by `NuCADNode.leaf b`. -/
def NuCADNode.collapseUniform {base top : ℕ} :
    {lvl : ℕ} → NuCADNode base top lvl → NuCADNode base top lvl
  | _, .leaf b => .leaf b
  | _, .branch hlt ch =>
      let ch' := NuCADBranches.collapseUniform ch
      match NuCADBranches.uniformLabel ch' with
      | some b => .leaf b
      | none => .branch hlt ch'
  | _, .refine hlt ch =>
      let ch' := NuCADBranches.collapseUniform ch
      match NuCADBranches.uniformLabel ch' with
      | some b => .leaf b
      | none => .refine hlt ch'

/-- Apply Rule (2) recursively to every child in a `NuCADBranches` list. -/
def NuCADBranches.collapseUniform {base top : ℕ} :
    {lvl : ℕ} → NuCADBranches base top lvl → NuCADBranches base top lvl
  | _, .nil => .nil
  | _, .cons I child rest =>
      .cons I (NuCADNode.collapseUniform child) (NuCADBranches.collapseUniform rest)
end

/-- **Soundness of Rule (2) single-node uniform collapse (`collapse_uniform_preserves_semantics`,
`main.tex:1106`)**: whenever a covering node `t` (whose cells cover `projPrefix lvl h ⁻¹' S`)
has `t.uniformLabel = some b₀`, replacing `t` by `NuCADNode.leaf b₀` preserves `trueSet`,
`falseSet`, and `RepresentsTruth` for any formula `φ`. -/
theorem collapse_uniform_preserves_semantics {base top lvl : ℕ} {B : Set (Fin base → ℝ)}
    {h : lvl ≤ top} {S : Set (Fin lvl → ℝ)} {t : NuCADNode base top lvl} {b₀ : Bool}
    (hu : t.uniformLabel = some b₀) (hcov : ⋃₀ t.denoteCells B h S = projPrefix lvl h ⁻¹' S) :
    (NuCADNode.leaf b₀ : NuCADNode base top lvl).trueSet B h S = t.trueSet B h S ∧
    (NuCADNode.leaf b₀ : NuCADNode base top lvl).falseSet B h S = t.falseSet B h S ∧
    ∀ φ : PrenexFormula top, t.RepresentsTruth B h S φ →
      (NuCADNode.leaf b₀ : NuCADNode base top lvl).RepresentsTruth B h S φ := by
  have hall := NuCADNode.label_eq_of_uniformLabel B h S t b₀ hu
  have htrue : (NuCADNode.leaf b₀ : NuCADNode base top lvl).trueSet B h S = t.trueSet B h S := by
    ext x
    rw [NuCADNode.mem_trueSet_iff, NuCADNode.mem_trueSet_iff, NuCADNode.denoteLabeledCells_leaf]
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨C, ⟨rfl, hb⟩, hx⟩
      obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 (hcov.symm ▸ hx)
      obtain ⟨b', hb'⟩ := (NuCADNode.mem_denoteCells_iff B h S t E).1 hE
      have hbt : b' = true := (hall E b' hb').trans hb.symm
      subst hbt
      exact ⟨E, hb', hxE⟩
    · rintro ⟨E, hE, hxE⟩
      have hbt : b₀ = true := (hall E true hE).symm
      have hEsub : E ⊆ projPrefix lvl h ⁻¹' S :=
        hcov ▸ subset_sUnion_of_mem ((NuCADNode.mem_denoteCells_iff B h S t E).2 ⟨true, hE⟩)
      exact ⟨projPrefix lvl h ⁻¹' S, ⟨rfl, hbt.symm⟩, hEsub hxE⟩
  have hfalse :
      (NuCADNode.leaf b₀ : NuCADNode base top lvl).falseSet B h S = t.falseSet B h S := by
    ext x
    rw [NuCADNode.mem_falseSet_iff, NuCADNode.mem_falseSet_iff, NuCADNode.denoteLabeledCells_leaf]
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨C, ⟨rfl, hb⟩, hx⟩
      obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 (hcov.symm ▸ hx)
      obtain ⟨b', hb'⟩ := (NuCADNode.mem_denoteCells_iff B h S t E).1 hE
      have hbf : b' = false := (hall E b' hb').trans hb.symm
      subst hbf
      exact ⟨E, hb', hxE⟩
    · rintro ⟨E, hE, hxE⟩
      have hbf : b₀ = false := (hall E false hE).symm
      have hEsub : E ⊆ projPrefix lvl h ⁻¹' S :=
        hcov ▸ subset_sUnion_of_mem ((NuCADNode.mem_denoteCells_iff B h S t E).2 ⟨false, hE⟩)
      exact ⟨projPrefix lvl h ⁻¹' S, ⟨rfl, hbf.symm⟩, hEsub hxE⟩
  refine ⟨htrue, hfalse, fun φ hrep ↦ ?_⟩
  refine (NuCADNode.representsTruth_iff B h S (.leaf b₀) φ).2 fun C b hmem x hx ↦ ?_
  simp only [NuCADNode.denoteLabeledCells_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩
  obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 (hcov.symm ▸ hx)
  obtain ⟨b', hb'⟩ := (NuCADNode.mem_denoteCells_iff B h S t E).1 hE
  rw [← hall E b' hb']
  exact (NuCADNode.representsTruth_iff B h S t φ).1 hrep E b' hb' x hxE

/-- **Dual-polarity complementarity (`trueSet_eq_compl_falseSet`, Appendix A.2, `main.tex:1112`)**:
for any covering, truth-invariant `NuCADTree 0 n` of `ℝⁿ`, the union of `true`-labeled leaves
equals the complement of the union of `false`-labeled leaves, justifying encoding either the
`true` leaves or the negation of the `false` leaves. -/
theorem trueSet_eq_compl_falseSet {n : ℕ} {t : NuCADTree 0 n} {φ : PrenexFormula n}
    (hcov : ⋃₀ t.denoteCells Set.univ (Nat.zero_le n) Set.univ = Set.univ)
    (hrep : t.RepresentsTruth Set.univ (Nat.zero_le n) Set.univ φ) :
    t.trueSet Set.univ (Nat.zero_le n) Set.univ =
      (t.falseSet Set.univ (Nat.zero_le n) Set.univ)ᶜ := by
  ext x
  rw [NuCADNode.mem_trueSet_iff, mem_compl_iff, NuCADNode.mem_falseSet_iff]
  constructor
  · rintro ⟨C₁, h1, hx1⟩ ⟨C₂, h2, hx2⟩
    have hφ := ((NuCADNode.representsTruth_iff _ _ _ _ _).1 hrep C₁ true h1 x hx1).2 rfl
    have hnf := ((NuCADNode.representsTruth_iff _ _ _ _ _).1 hrep C₂ false h2 x hx2).1 hφ
    cases hnf
  · intro hnotf
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ x)
    obtain ⟨b, hb⟩ := (NuCADNode.mem_denoteCells_iff _ _ _ _ _).1 hC
    cases b with
    | true => exact ⟨C, hb, hxC⟩
    | false => exact (hnotf ⟨C, hb, hxC⟩).elim

/-- **Dual `QFFormula` encoding of a NuCAD (`nucad_encode_true_and_neg_false`, Appendix A.2,
`main.tex:1112`)**: for any `φ : PrenexFormula k`, the NuCAD `tree := nucadFullFreeSpace φ` admits
quantifier-free encodings `ψ_true` (encoding the `true` leaves) and `ψ_false` (encoding the `false`
leaves) such that both `ψ_true` and `QFFormula.not ψ_false` define `{s ∈ ℝᵏ | φ.eval s}`. -/
theorem nucad_encode_true_and_neg_false {k : ℕ} (φ : PrenexFormula k) :
    let tree := nucadFullFreeSpace φ
    ∃ ψ_true ψ_false : QFFormula k,
      ψ_true.solutionSet = tree.trueSet Set.univ (Nat.zero_le k) Set.univ ∧
      ψ_false.solutionSet = tree.falseSet Set.univ (Nat.zero_le k) Set.univ ∧
      (QFFormula.not ψ_false).solutionSet = {s | φ.eval s} := by
  classical
  obtain ⟨hNu, hRep, hTrue⟩ := nucadFullFreeSpace_spec φ
  set tree := nucadFullFreeSpace φ
  have hcov : ⋃₀ tree.denoteCells Set.univ (Nat.zero_le k) Set.univ = Set.univ :=
    (isDecompositionOf_iff.1 hNu.isDecompositionOf).2.2.2
  have hcompl := trueSet_eq_compl_falseSet hcov hRep
  have hsemi_t : IsQSemialgebraic (tree.trueSet Set.univ (Nat.zero_le k) Set.univ) := by
    obtain ⟨_, _, _, ψ, hψ⟩ := nucad_quantifier_elimination φ
    rw [hTrue]
    exact isQSemialgebraic_iff.2 ⟨ψ, by ext s; simpa using hψ s⟩
  obtain ⟨ψ_t, hψ_t⟩ := isQSemialgebraic_iff.1 hsemi_t
  have hsemi_f : IsQSemialgebraic (tree.falseSet Set.univ (Nat.zero_le k) Set.univ) := by
    have hfeq : tree.falseSet Set.univ (Nat.zero_le k) Set.univ =
        (tree.trueSet Set.univ (Nat.zero_le k) Set.univ)ᶜ := by
      rw [hcompl, compl_compl]
    rw [hfeq]
    exact hsemi_t.compl
  obtain ⟨ψ_f, hψ_f⟩ := isQSemialgebraic_iff.1 hsemi_f
  refine ⟨ψ_t, ψ_f, hψ_t, hψ_f, ?_⟩
  ext s
  have hsf := Set.ext_iff.1 hψ_f s
  have hsc := Set.ext_iff.1 hcompl s
  have hst := Set.ext_iff.1 hTrue s
  simp only [QFFormula.mem_solutionSet_iff, QFFormula.eval_not, mem_ofPred_eq] at hsf hst ⊢
  rw [← hst, hsc, mem_compl_iff, ← hsf]

/-! ### Concrete non-degenerate joint-hypothesis witnesses and worked examples -/

/-- Helper: `IsQSemialgebraic` of an explicit 1-variable comparison `{x : Fin 1 → ℝ | c.eval x}`. -/
private theorem isQSemialgebraic_of_atom {n : ℕ} (c : Constraint n) :
    IsQSemialgebraic {x : Fin n → ℝ | c.eval x} :=
  isQSemialgebraic_iff.2 ⟨.atom c, rfl⟩

/-- Helper: `IsCell` of `{x : Fin 1 → ℝ | x 0 < 0}`, `{x | x 0 = 0}`, `{x | 0 < x 0}`. -/
private theorem isCell_fin1_Iio (a : ℝ) : IsCell {x : Fin 1 → ℝ | x 0 < a} := by
  have hEq : {x : Fin 1 → ℝ | x 0 < a} = (fun r : ℝ ↦ (![r] : Fin 1 → ℝ)) '' Iio a := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_Iio]
    constructor
    · intro hx; exact ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact hr
  rw [hEq]
  exact isConnected_Iio.image _
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id).continuousOn

private theorem isCell_fin1_Ioi (a : ℝ) : IsCell {x : Fin 1 → ℝ | a < x 0} := by
  have hEq : {x : Fin 1 → ℝ | a < x 0} = (fun r : ℝ ↦ (![r] : Fin 1 → ℝ)) '' Ioi a := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_Ioi]
    constructor
    · intro hx; exact ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact hr
  rw [hEq]
  exact isConnected_Ioi.image _
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id).continuousOn

private theorem isCell_fin1_eq (a : ℝ) : IsCell {x : Fin 1 → ℝ | x 0 = a} := by
  have hEq : {x : Fin 1 → ℝ | x 0 = a} = {![a]} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by rw [h]; rfl⟩
  rw [hEq]
  exact isConnected_singleton

private theorem isCell_fin1_Ioo (a b : ℝ) (hab : a < b) :
    IsCell {x : Fin 1 → ℝ | a < x 0 ∧ x 0 < b} := by
  have hEq : {x : Fin 1 → ℝ | a < x 0 ∧ x 0 < b} =
      (fun r : ℝ ↦ (![r] : Fin 1 → ℝ)) '' Ioo a b := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_Ioo]
    constructor
    · intro hx; exact ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact hr
  rw [hEq]
  exact (isConnected_Ioo hab).image _
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id).continuousOn

/-- Shared helper: `IsCell`, `IsQSemialgebraic`, `IsLocallyCylindrical`, and `Fin.init`-image for
vertical columns and constant-0 sections/sectors over any 1D cell `B`. -/
private theorem fin2_sector_none_none_props {B : Set (Fin 1 → ℝ)} (hBcell : IsCell B)
    (hBsemi : IsQSemialgebraic B) :
    IsCell (sectorOver B none none) ∧ IsQSemialgebraic (sectorOver B none none) ∧
    IsLocallyCylindrical (sectorOver B none none) ∧ Fin.init '' sectorOver B none none = B := by
  have hinit : Fin.init '' sectorOver B none none = B :=
    image_init_sectorOver B none none (fun _ _ h _ ↦ (by cases h))
  have hcell : IsCell (sectorOver B none none) :=
    isCell_sectorOver hBcell (fun _ h ↦ (by cases h)) (fun _ h ↦ (by cases h))
      (fun _ _ h _ ↦ (by cases h))
  have hss : IsSectionOrSector (sectorOver B none none) :=
    isSectionOrSector_iff.2 (Or.inr ⟨none, none, (fun _ h ↦ (by cases h)),
      (fun _ h ↦ (by cases h)), (fun _ _ h _ ↦ (by cases h)), by rw [hinit]⟩)
  have hsemi : IsQSemialgebraic (sectorOver B none none) := by
    have hEq : sectorOver B none none = projPrefix 1 (by omega) ⁻¹' B := by
      ext y; simp [mem_sectorOver_iff, projPrefix_eq_init]
    rw [hEq]
    exact hBsemi.preimage_projPrefix (by omega)
  exact ⟨hcell, hsemi, (isLocallyCylindrical_succ_succ _).2 ⟨hss, by simp⟩, hinit⟩

private theorem fin2_sector_gt0_props {B : Set (Fin 1 → ℝ)} (hBcell : IsCell B)
    (hBsemi : IsQSemialgebraic B) :
    IsCell (sectorOver B (some fun _ ↦ 0) none) ∧
    IsQSemialgebraic (sectorOver B (some fun _ ↦ 0) none) ∧
    IsLocallyCylindrical (sectorOver B (some fun _ ↦ 0) none) ∧
    Fin.init '' sectorOver B (some fun _ ↦ 0) none = B := by
  have hinit : Fin.init '' sectorOver B (some fun _ ↦ 0) none = B :=
    image_init_sectorOver B (some fun _ ↦ 0) none (fun _ _ _ h ↦ (by cases h))
  have hcont : ∀ f : B → ℝ, (some fun _ ↦ (0 : ℝ)) = some f → Continuous f := by
    intro f hf; injection hf with h; subst h; exact continuous_const
  have hcell : IsCell (sectorOver B (some fun _ ↦ 0) none) :=
    isCell_sectorOver hBcell hcont (fun _ h ↦ (by cases h)) (fun _ _ _ h ↦ (by cases h))
  have hss : IsSectionOrSector (sectorOver B (some fun _ ↦ 0) none) := by
    refine isSectionOrSector_iff.2 (Or.inr ⟨some fun _ ↦ 0, none, ?_, (fun _ h ↦ (by cases h)),
      (fun _ _ _ h ↦ (by cases h)), ?_⟩)
    · intro f hf; injection hf with h; subst h; exact continuous_const
    · rw [hinit]
  have hsemi : IsQSemialgebraic (sectorOver B (some fun _ ↦ 0) none) := by
    have hEq : sectorOver B (some fun _ ↦ 0) none =
        (projPrefix 1 (by omega) ⁻¹' B) ∩
          {y : Fin 2 → ℝ | (⟨MvPolynomial.X 1, .gt⟩ : Constraint 2).eval y} := by
      ext y; simp [mem_sectorOver_iff, projPrefix_eq_init]
    rw [hEq]
    exact (hBsemi.preimage_projPrefix (by omega)).inter (isQSemialgebraic_of_atom _)
  exact ⟨hcell, hsemi, (isLocallyCylindrical_succ_succ _).2 ⟨hss, by simp⟩, hinit⟩

private theorem fin2_sector_lt0_props {B : Set (Fin 1 → ℝ)} (hBcell : IsCell B)
    (hBsemi : IsQSemialgebraic B) :
    IsCell (sectorOver B none (some fun _ ↦ 0)) ∧
    IsQSemialgebraic (sectorOver B none (some fun _ ↦ 0)) ∧
    IsLocallyCylindrical (sectorOver B none (some fun _ ↦ 0)) ∧
    Fin.init '' sectorOver B none (some fun _ ↦ 0) = B := by
  have hinit : Fin.init '' sectorOver B none (some fun _ ↦ 0) = B :=
    image_init_sectorOver B none (some fun _ ↦ 0) (fun _ _ h _ ↦ (by cases h))
  have hcont : ∀ g : B → ℝ, (some fun _ ↦ (0 : ℝ)) = some g → Continuous g := by
    intro g hg; injection hg with h; subst h; exact continuous_const
  have hcell : IsCell (sectorOver B none (some fun _ ↦ 0)) :=
    isCell_sectorOver hBcell (fun _ h ↦ (by cases h)) hcont (fun _ _ h _ ↦ (by cases h))
  have hss : IsSectionOrSector (sectorOver B none (some fun _ ↦ 0)) := by
    refine isSectionOrSector_iff.2 (Or.inr ⟨none, some fun _ ↦ 0, (fun _ h ↦ (by cases h)), ?_,
      (fun _ _ h _ ↦ (by cases h)), ?_⟩)
    · intro g hg; injection hg with h; subst h; exact continuous_const
    · rw [hinit]
  have hsemi : IsQSemialgebraic (sectorOver B none (some fun _ ↦ 0)) := by
    have hEq : sectorOver B none (some fun _ ↦ 0) =
        (projPrefix 1 (by omega) ⁻¹' B) ∩
          {y : Fin 2 → ℝ | (⟨MvPolynomial.X 1, .lt⟩ : Constraint 2).eval y} := by
      ext y; simp [mem_sectorOver_iff, projPrefix_eq_init]
    rw [hEq]
    exact (hBsemi.preimage_projPrefix (by omega)).inter (isQSemialgebraic_of_atom _)
  exact ⟨hcell, hsemi, (isLocallyCylindrical_succ_succ _).2 ⟨hss, by simp⟩, hinit⟩

private theorem fin2_section_0_props {B : Set (Fin 1 → ℝ)} (hBcell : IsCell B)
    (hBsemi : IsQSemialgebraic B) :
    IsCell (sectionOver B fun _ ↦ 0) ∧
    IsQSemialgebraic (sectionOver B fun _ ↦ 0) ∧
    IsLocallyCylindrical (sectionOver B fun _ ↦ 0) ∧
    Fin.init '' sectionOver B (fun _ ↦ 0) = B := by
  have hinit : Fin.init '' sectionOver B (fun _ ↦ 0) = B := image_init_sectionOver B (fun _ ↦ 0)
  have hcell : IsCell (sectionOver B fun _ ↦ 0) := isCell_sectionOver hBcell continuous_const
  have hss : IsSectionOrSector (sectionOver B fun _ ↦ 0) :=
    isSectionOrSector_iff.2 (Or.inl ⟨fun _ ↦ 0, continuous_const, by rw [hinit]⟩)
  have hsemi : IsQSemialgebraic (sectionOver B fun _ ↦ 0) := by
    have hEq : sectionOver B (fun _ ↦ 0) =
        (projPrefix 1 (by omega) ⁻¹' B) ∩
          {y : Fin 2 → ℝ | (⟨MvPolynomial.X 1, .eq⟩ : Constraint 2).eval y} := by
      ext y; simp [mem_sectionOver_iff, projPrefix_eq_init]
    rw [hEq]
    exact (hBsemi.preimage_projPrefix (by omega)).inter (isQSemialgebraic_of_atom _)
  exact ⟨hcell, hsemi, (isLocallyCylindrical_succ_succ _).2 ⟨hss, by simp⟩, hinit⟩

/-- Helper: splitting `sectorOver B none none` vertically at `x₂ = 0` gives a cylindrical
decomposition over `B`. -/
private theorem isCylindricalOver_split_zero {B : Set (Fin 1 → ℝ)} (hBcell : IsCell B)
    (hBsemi : IsQSemialgebraic B) :
    IsCylindricalOver (sectorOver B none none)
      {sectorOver B none (some fun _ ↦ 0), sectionOver B (fun _ ↦ 0),
        sectorOver B (some fun _ ↦ 0) none} := by
  have h1 := fin2_sector_lt0_props hBcell hBsemi
  have h2 := fin2_section_0_props hBcell hBsemi
  have h3 := fin2_sector_gt0_props hBcell hBsemi
  refine isCylindricalOver_succ_succ.2 ⟨isDecompositionOf_iff.2 ⟨?_, ?_, ?_, ?_⟩,
    isCylindricalOver_one.2 ?_⟩
  · exact ((finite_singleton _).insert _).insert _
  · rintro C (rfl | rfl | rfl)
    · exact h1.1
    · exact h2.1
    · exact h3.1
  · rintro C₁ (rfl | rfl | rfl) C₂ (rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · exact disjoint_left.2 fun y hA hB ↦ by
        have hA2 : y (Fin.last 1) < 0 := hA.2.2 _ rfl
        have hB2 : y (Fin.last 1) = 0 := hB.2
        linarith
    · exact disjoint_left.2 fun y hA hB ↦ by
        have hA2 : y (Fin.last 1) < 0 := hA.2.2 _ rfl
        have hB2 : 0 < y (Fin.last 1) := hB.2.1 _ rfl
        linarith
    · exact disjoint_left.2 fun y hA hB ↦ by
        have hA2 : y (Fin.last 1) = 0 := hA.2
        have hB2 : y (Fin.last 1) < 0 := hB.2.2 _ rfl
        linarith
    · exact (hne rfl).elim
    · exact disjoint_left.2 fun y hA hB ↦ by
        have hA2 : y (Fin.last 1) = 0 := hA.2
        have hB2 : 0 < y (Fin.last 1) := hB.2.1 _ rfl
        linarith
    · exact disjoint_left.2 fun y hA hB ↦ by
        have hA2 : 0 < y (Fin.last 1) := hA.2.1 _ rfl
        have hB2 : y (Fin.last 1) < 0 := hB.2.2 _ rfl
        linarith
    · exact disjoint_left.2 fun y hA hB ↦ by
        have hA2 : 0 < y (Fin.last 1) := hA.2.1 _ rfl
        have hB2 : y (Fin.last 1) = 0 := hB.2
        linarith
    · exact (hne rfl).elim
  · ext y
    simp only [mem_sUnion, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (hA | hA | hA)
      · exact ⟨hA.1, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
      · exact ⟨hA.1, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
      · exact ⟨hA.1, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
    · intro hA
      rcases lt_trichotomy (y (Fin.last 1)) 0 with hlt | heq | hgt
      · exact Or.inl ⟨hA.1, fun _ h ↦ (by cases h),
          fun g hg ↦ by injection hg with h; subst h; exact hlt⟩
      · exact Or.inr (Or.inl ⟨hA.1, heq⟩)
      · exact Or.inr (Or.inr ⟨hA.1, fun f hf ↦ by injection hf with h; subst h; exact hgt,
          fun _ h ↦ (by cases h)⟩)
  · have himg : Fin.init '' sectorOver B none none = B :=
      image_init_sectorOver B none none (fun _ _ h _ ↦ (by cases h))
    have himg_set : Set.image Fin.init ''
        ({sectorOver B none (some fun _ ↦ 0), sectionOver B (fun _ ↦ 0),
          sectorOver B (some fun _ ↦ 0) none} : Set _) = {B} := by
      ext E
      simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨C, rfl | rfl | rfl, rfl⟩
        · exact h1.2.2.2
        · exact h2.2.2.2
        · exact h3.2.2.2
      · rintro rfl; exact ⟨_, Or.inl rfl, h1.2.2.2⟩
    rw [himg, himg_set]
    exact isCylindricalOver_one.1 (isCylindricalOver_singleton hBcell)

/-- **Concrete Non-Degenerate Witness 1 (Non-cylindrical 2D NuCAD, Definition 3.1 vs.
Definition 2.2)**: constructs an explicit 7-cell decomposition `D` of `ℝ²` that satisfies
`IsNuCAD Set.univ D` (with genuine multi-level refinement: `x₁ < 0` and `x₁ = 0` stay undivided,
`x₁ > 0` splits vertically at `x₂ = 0`, and the quadrant `x₁ > 0 ∧ x₂ > 0` refines horizontally
at `x₁ = 1`) AND proves `¬ IsCylindrical D`, witnessing both non-vacuity of Definition 3.1 and
its strict generality over uniform CADs. -/
theorem example_nucad_noncylindrical_witness :
    ∃ D : Set (Set (Fin 2 → ℝ)), IsNuCAD Set.univ D ∧ ¬ IsCylindrical D := by
  let Bneg : Set (Fin 1 → ℝ) := {x | x 0 < 0}
  let Bzero : Set (Fin 1 → ℝ) := {x | x 0 = 0}
  let Bpos : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  let Cneg : Set (Fin 2 → ℝ) := sectorOver Bneg none none
  let Czero : Set (Fin 2 → ℝ) := sectorOver Bzero none none
  let Cpos : Set (Fin 2 → ℝ) := sectorOver Bpos none none
  have hBneg_semi : IsQSemialgebraic Bneg := by
    have hEq : Bneg = {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0, .lt⟩ : Constraint 1).eval x} := by
      ext x; simp [Bneg]
    rw [hEq]; exact isQSemialgebraic_of_atom _
  have hBzero_semi : IsQSemialgebraic Bzero := by
    have hEq : Bzero = {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0, .eq⟩ : Constraint 1).eval x} := by
      ext x; simp [Bzero]
    rw [hEq]; exact isQSemialgebraic_of_atom _
  have hBpos_semi : IsQSemialgebraic Bpos := by
    have hEq : Bpos = {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0, .gt⟩ : Constraint 1).eval x} := by
      ext x; simp [Bpos]
    rw [hEq]; exact isQSemialgebraic_of_atom _
  let Cpos_lt : Set (Fin 2 → ℝ) := sectorOver Bpos none (some fun _ ↦ 0)
  let Cpos_eq : Set (Fin 2 → ℝ) := sectionOver Bpos (fun _ ↦ 0)
  let Cpos_gt : Set (Fin 2 → ℝ) := sectorOver Bpos (some fun _ ↦ 0) none
  let B01 : Set (Fin 1 → ℝ) := {x | 0 < x 0 ∧ x 0 < 1}
  let B1 : Set (Fin 1 → ℝ) := {x | x 0 = 1}
  let B1inf : Set (Fin 1 → ℝ) := {x | 1 < x 0}
  let Q1 : Set (Fin 2 → ℝ) := sectorOver B01 (some fun _ ↦ 0) none
  let Q2 : Set (Fin 2 → ℝ) := sectorOver B1 (some fun _ ↦ 0) none
  let Q3 : Set (Fin 2 → ℝ) := sectorOver B1inf (some fun _ ↦ 0) none
  have hv0 (x : Fin 1 → ℝ) : evalQ x (MvPolynomial.X 0) = x 0 := evalQ_X x 0
  have hv1 (x : Fin 1 → ℝ) : evalQ x (MvPolynomial.X 0 - 1) = x 0 - 1 := by
    change MvPolynomial.eval₂Hom (Rat.castHom ℝ) x (MvPolynomial.X 0 - 1) = _
    rw [map_sub, map_one]; simp
  have hB01_semi : IsQSemialgebraic B01 := by
    have hEq : B01 = {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0, .gt⟩ : Constraint 1).eval x} ∩
        {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0 - 1, .lt⟩ : Constraint 1).eval x} := by
      ext x
      simp only [B01, mem_inter_iff, mem_ofPred_eq, Constraint.eval_iff, RelOp.eval_gt,
        RelOp.eval_lt, hv0, hv1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [hEq]; exact (isQSemialgebraic_of_atom _).inter (isQSemialgebraic_of_atom _)
  have hB1_semi : IsQSemialgebraic B1 := by
    have hEq : B1 = {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0 - 1, .eq⟩ : Constraint 1).eval x} := by
      ext x
      simp only [B1, mem_ofPred_eq, Constraint.eval_iff, RelOp.eval_eq, hv1]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hEq]; exact isQSemialgebraic_of_atom _
  have hB1inf_semi : IsQSemialgebraic B1inf := by
    have hEq : B1inf = {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0 - 1, .gt⟩ : Constraint 1).eval x} := by
      ext x
      simp only [B1inf, mem_ofPred_eq, Constraint.eval_iff, RelOp.eval_gt, hv1]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hEq]; exact isQSemialgebraic_of_atom _
  have hQ1 := fin2_sector_gt0_props (isCell_fin1_Ioo 0 1 zero_lt_one) hB01_semi
  have hQ2 := fin2_sector_gt0_props (isCell_fin1_eq 1) hB1_semi
  have hQ3 := fin2_sector_gt0_props (isCell_fin1_Ioi 1) hB1inf_semi
  have hNu_Q : IsNuCAD Cpos_gt {Q1, Q2, Q3} := by
    refine IsNuCAD.refine {Q1, Q2, Q3} (fun C ↦ {C}) ?_ ?_ ?_ (by ext E; simp; grind)
    · refine isCylindricalOver_succ_succ.2 ⟨isDecompositionOf_iff.2 ⟨?_, ?_, ?_, ?_⟩,
        isCylindricalOver_one.2 (isDecompositionOf_iff.2 ⟨?_, ?_, ?_, ?_⟩)⟩
      · exact ((finite_singleton Q3).insert Q2).insert Q1
      · rintro C (rfl | rfl | rfl)
        · exact hQ1.1
        · exact hQ2.1
        · exact hQ3.1
      · rintro C₁ (rfl | rfl | rfl) C₂ (rfl | rfl | rfl) hne
        · exact (hne rfl).elim
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have h1b : Fin.init y 0 < 1 := h1.1.2
            have h2b : Fin.init y 0 = 1 := h2.1
            linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have h1b : Fin.init y 0 < 1 := h1.1.2
            have h2b : 1 < Fin.init y 0 := h2.1
            linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have h1b : Fin.init y 0 = 1 := h1.1
            have h2b : Fin.init y 0 < 1 := h2.1.2
            linarith
        · exact (hne rfl).elim
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have h1b : Fin.init y 0 = 1 := h1.1
            have h2b : 1 < Fin.init y 0 := h2.1
            linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have h1b : 1 < Fin.init y 0 := h1.1
            have h2b : Fin.init y 0 < 1 := h2.1.2
            linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have h1b : 1 < Fin.init y 0 := h1.1
            have h2b : Fin.init y 0 = 1 := h2.1
            linarith
        · exact (hne rfl).elim
      · ext y
        simp only [mem_sUnion, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
        constructor
        · rintro (hA | hA | hA)
          · exact ⟨hA.1.1, fun f hf ↦ by injection hf with h; subst h; exact hA.2.1 _ rfl,
              fun _ h ↦ (by cases h)⟩
          · exact ⟨by have : Fin.init y 0 = 1 := hA.1; change 0 < Fin.init y 0; linarith,
              fun f hf ↦ by injection hf with h; subst h; exact hA.2.1 _ rfl,
              fun _ h ↦ (by cases h)⟩
          · exact ⟨by have : 1 < Fin.init y 0 := hA.1; change 0 < Fin.init y 0; linarith,
              fun f hf ↦ by injection hf with h; subst h; exact hA.2.1 _ rfl,
              fun _ h ↦ (by cases h)⟩
        · intro hA
          have hpos : 0 < Fin.init y 0 := hA.1
          have hy1 : 0 < y (Fin.last 1) := hA.2.1 _ rfl
          rcases lt_trichotomy (Fin.init y 0) 1 with hlt | heq | hgt
          · exact Or.inl ⟨⟨hpos, hlt⟩, fun f hf ↦ by injection hf with h; subst h; exact hy1,
              fun _ h ↦ (by cases h)⟩
          · exact Or.inr (Or.inl ⟨heq, fun f hf ↦ by injection hf with h; subst h; exact hy1,
              fun _ h ↦ (by cases h)⟩)
          · exact Or.inr (Or.inr ⟨hgt, fun f hf ↦ by injection hf with h; subst h; exact hy1,
              fun _ h ↦ (by cases h)⟩)
      · exact (((finite_singleton Q3).insert Q2).insert Q1).image _
      · rintro _ ⟨C, rfl | rfl | rfl, rfl⟩
        · rw [hQ1.2.2.2]; exact isCell_fin1_Ioo 0 1 zero_lt_one
        · rw [hQ2.2.2.2]; exact isCell_fin1_eq 1
        · rw [hQ3.2.2.2]; exact isCell_fin1_Ioi 1
      · rintro _ ⟨C₁, rfl | rfl | rfl, rfl⟩ _ ⟨C₂, rfl | rfl | rfl, rfl⟩ hne
        · exact (hne rfl).elim
        · rw [hQ1.2.2.2, hQ2.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 < 1 := h1.2; have : x 0 = 1 := h2; linarith
        · rw [hQ1.2.2.2, hQ3.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 < 1 := h1.2; have : 1 < x 0 := h2; linarith
        · rw [hQ2.2.2.2, hQ1.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 = 1 := h1; have : x 0 < 1 := h2.2; linarith
        · exact (hne rfl).elim
        · rw [hQ2.2.2.2, hQ3.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 = 1 := h1; have : 1 < x 0 := h2; linarith
        · rw [hQ3.2.2.2, hQ1.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : 1 < x 0 := h1; have : x 0 < 1 := h2.2; linarith
        · rw [hQ3.2.2.2, hQ2.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : 1 < x 0 := h1; have : x 0 = 1 := h2; linarith
        · exact (hne rfl).elim
      · have himg : Fin.init '' Cpos_gt = Bpos :=
          image_init_sectorOver Bpos (some fun _ ↦ 0) none (fun _ _ _ h ↦ (by cases h))
        rw [himg]
        ext x
        simp only [mem_sUnion, mem_image, mem_insert_iff, mem_singleton_iff,
          exists_exists_and_eq_and]
        constructor
        · rintro ⟨C, rfl | rfl | rfl, hx⟩
          · change x ∈ Fin.init '' sectorOver B01 _ _ at hx
            rw [hQ1.2.2.2] at hx; exact hx.1
          · change x ∈ Fin.init '' sectorOver B1 _ _ at hx
            rw [hQ2.2.2.2] at hx; have : x 0 = 1 := hx; change 0 < x 0; linarith
          · change x ∈ Fin.init '' sectorOver B1inf _ _ at hx
            rw [hQ3.2.2.2] at hx; have : 1 < x 0 := hx; change 0 < x 0; linarith
        · intro hx
          have hpos : 0 < x 0 := hx
          rcases lt_trichotomy (x 0) 1 with hlt | heq | hgt
          · refine ⟨Q1, Or.inl rfl, ?_⟩
            change x ∈ Fin.init '' sectorOver B01 _ _; rw [hQ1.2.2.2]; exact ⟨hpos, hlt⟩
          · refine ⟨Q2, Or.inr (Or.inl rfl), ?_⟩
            change x ∈ Fin.init '' sectorOver B1 _ _; rw [hQ2.2.2.2]; exact heq
          · refine ⟨Q3, Or.inr (Or.inr rfl), ?_⟩
            change x ∈ Fin.init '' sectorOver B1inf _ _; rw [hQ3.2.2.2]; exact hgt
    · rintro C (rfl | rfl | rfl)
      · exact ⟨hQ1.2.1, hQ1.2.2.1⟩
      · exact ⟨hQ2.2.1, hQ2.2.2.1⟩
      · exact ⟨hQ3.2.1, hQ3.2.2.1⟩
    · rintro C (rfl | rfl | rfl)
      · exact IsNuCAD.single hQ1.1 hQ1.2.1 hQ1.2.2.1
      · exact IsNuCAD.single hQ2.1 hQ2.2.1 hQ2.2.2.1
      · exact IsNuCAD.single hQ3.1 hQ3.2.1 hQ3.2.2.1
  have hCpos_lt := fin2_sector_lt0_props (isCell_fin1_Ioi 0) hBpos_semi
  have hCpos_eq := fin2_section_0_props (isCell_fin1_Ioi 0) hBpos_semi
  have hCpos_gt := fin2_sector_gt0_props (isCell_fin1_Ioi 0) hBpos_semi
  let subPos : Set (Fin 2 → ℝ) → Set (Set (Fin 2 → ℝ)) := fun C ↦
    if C = Cpos_gt then {Q1, Q2, Q3} else {C}
  have hlt_ne_gt : Cpos_lt ≠ Cpos_gt := fun h ↦ by
    have hmem : (![1, -1] : Fin 2 → ℝ) ∈ Cpos_lt := by
      simp [Cpos_lt, mem_sectorOver_iff, Bpos, Fin.init]
    rw [h] at hmem
    have h2 : (0 : ℝ) < (![1, -1] : Fin 2 → ℝ) (Fin.last 1) := hmem.2.1 _ rfl
    simp at h2
    linarith
  have heq_ne_gt : Cpos_eq ≠ Cpos_gt := fun h ↦ by
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ Cpos_eq := by
      simp [Cpos_eq, mem_sectionOver_iff, Bpos, Fin.init]
    rw [h] at hmem
    have h2 : (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) (Fin.last 1) := hmem.2.1 _ rfl
    simp at h2
  have hNu_Pos : IsNuCAD Cpos (⋃ C ∈ ({Cpos_lt, Cpos_eq, Cpos_gt} : Set _), subPos C) := by
    refine IsNuCAD.refine {Cpos_lt, Cpos_eq, Cpos_gt} subPos
      (isCylindricalOver_split_zero (isCell_fin1_Ioi 0) hBpos_semi) ?_ ?_ rfl
    · rintro C (rfl | rfl | rfl)
      · exact ⟨hCpos_lt.2.1, hCpos_lt.2.2.1⟩
      · exact ⟨hCpos_eq.2.1, hCpos_eq.2.2.1⟩
      · exact ⟨hCpos_gt.2.1, hCpos_gt.2.2.1⟩
    · rintro C (rfl | rfl | rfl)
      · simp only [subPos, hlt_ne_gt, ↓reduceIte]
        exact IsNuCAD.single hCpos_lt.1 hCpos_lt.2.1 hCpos_lt.2.2.1
      · simp only [subPos, heq_ne_gt, ↓reduceIte]
        exact IsNuCAD.single hCpos_eq.1 hCpos_eq.2.1 hCpos_eq.2.2.1
      · simp only [subPos, ↓reduceIte]
        exact hNu_Q
  have hCneg := fin2_sector_none_none_props (isCell_fin1_Iio 0) hBneg_semi
  have hCzero := fin2_sector_none_none_props (isCell_fin1_eq 0) hBzero_semi
  have hCpos := fin2_sector_none_none_props (isCell_fin1_Ioi 0) hBpos_semi
  let Dpos := ⋃ C ∈ ({Cpos_lt, Cpos_eq, Cpos_gt} : Set _), subPos C
  let subTop : Set (Fin 2 → ℝ) → Set (Set (Fin 2 → ℝ)) := fun C ↦
    if C = Cpos then Dpos else {C}
  have hneg_ne_pos : Cneg ≠ Cpos := fun h ↦ by
    have hmem : (![-1, 0] : Fin 2 → ℝ) ∈ Cneg := by
      simp [Cneg, mem_sectorOver_iff, Bneg, Fin.init]
    rw [h] at hmem
    have h1 : (0 : ℝ) < Fin.init (![-1, 0] : Fin 2 → ℝ) 0 := hmem.1
    simp [Fin.init] at h1
    linarith
  have hzero_ne_pos : Czero ≠ Cpos := fun h ↦ by
    have hmem : (![0, 0] : Fin 2 → ℝ) ∈ Czero := by
      simp [Czero, mem_sectorOver_iff, Bzero, Fin.init]
    rw [h] at hmem
    have h1 : (0 : ℝ) < Fin.init (![0, 0] : Fin 2 → ℝ) 0 := hmem.1
    simp [Fin.init] at h1
  let D : Set (Set (Fin 2 → ℝ)) := ⋃ C ∈ ({Cneg, Czero, Cpos} : Set _), subTop C
  refine ⟨D, ?_, ?_⟩
  · refine IsNuCAD.refine {Cneg, Czero, Cpos} subTop ?_ ?_ ?_ rfl
    · refine isCylindricalOver_succ_succ.2 ⟨isDecompositionOf_iff.2 ⟨?_, ?_, ?_, ?_⟩,
        isCylindricalOver_one.2 (isDecompositionOf_iff.2 ⟨?_, ?_, ?_, ?_⟩)⟩
      · exact ((finite_singleton Cpos).insert Czero).insert Cneg
      · rintro C (rfl | rfl | rfl)
        · exact hCneg.1
        · exact hCzero.1
        · exact hCpos.1
      · rintro C₁ (rfl | rfl | rfl) C₂ (rfl | rfl | rfl) hne
        · exact (hne rfl).elim
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have : Fin.init y 0 < 0 := h1.1; have : Fin.init y 0 = 0 := h2.1; linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have : Fin.init y 0 < 0 := h1.1; have : 0 < Fin.init y 0 := h2.1; linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have : Fin.init y 0 = 0 := h1.1; have : Fin.init y 0 < 0 := h2.1; linarith
        · exact (hne rfl).elim
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have : Fin.init y 0 = 0 := h1.1; have : 0 < Fin.init y 0 := h2.1; linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have : 0 < Fin.init y 0 := h1.1; have : Fin.init y 0 < 0 := h2.1; linarith
        · exact disjoint_left.2 fun y h1 h2 ↦ by
            have : 0 < Fin.init y 0 := h1.1; have : Fin.init y 0 = 0 := h2.1; linarith
        · exact (hne rfl).elim
      · ext y
        simp only [mem_sUnion, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
          mem_univ, iff_true]
        rcases lt_trichotomy (Fin.init y 0) 0 with hlt | heq | hgt
        · exact Or.inl ⟨hlt, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
        · exact Or.inr (Or.inl ⟨heq, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩)
        · exact Or.inr (Or.inr ⟨hgt, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩)
      · exact (((finite_singleton Cpos).insert Czero).insert Cneg).image _
      · rintro _ ⟨C, rfl | rfl | rfl, rfl⟩
        · rw [hCneg.2.2.2]; exact isCell_fin1_Iio 0
        · rw [hCzero.2.2.2]; exact isCell_fin1_eq 0
        · rw [hCpos.2.2.2]; exact isCell_fin1_Ioi 0
      · rintro _ ⟨C₁, rfl | rfl | rfl, rfl⟩ _ ⟨C₂, rfl | rfl | rfl, rfl⟩ hne
        · exact (hne rfl).elim
        · rw [hCneg.2.2.2, hCzero.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 < 0 := h1; have : x 0 = 0 := h2; linarith
        · rw [hCneg.2.2.2, hCpos.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 < 0 := h1; have : 0 < x 0 := h2; linarith
        · rw [hCzero.2.2.2, hCneg.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 = 0 := h1; have : x 0 < 0 := h2; linarith
        · exact (hne rfl).elim
        · rw [hCzero.2.2.2, hCpos.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : x 0 = 0 := h1; have : 0 < x 0 := h2; linarith
        · rw [hCpos.2.2.2, hCneg.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : 0 < x 0 := h1; have : x 0 < 0 := h2; linarith
        · rw [hCpos.2.2.2, hCzero.2.2.2]
          exact disjoint_left.2 fun x h1 h2 ↦ by
            have : 0 < x 0 := h1; have : x 0 = 0 := h2; linarith
        · exact (hne rfl).elim
      · have himg_univ : Fin.init '' (Set.univ : Set (Fin 2 → ℝ)) = Set.univ := by
          ext z; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨Fin.snoc z 0, mem_univ _, Fin.init_snoc _ _⟩⟩
        rw [himg_univ]
        ext x
        simp only [mem_sUnion, mem_image, mem_insert_iff, mem_singleton_iff,
          exists_exists_and_eq_and, mem_univ, iff_true]
        rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
        · refine ⟨Cneg, Or.inl rfl, ?_⟩
          change x ∈ Fin.init '' sectorOver Bneg _ _; rw [hCneg.2.2.2]; exact hlt
        · refine ⟨Czero, Or.inr (Or.inl rfl), ?_⟩
          change x ∈ Fin.init '' sectorOver Bzero _ _; rw [hCzero.2.2.2]; exact heq
        · refine ⟨Cpos, Or.inr (Or.inr rfl), ?_⟩
          change x ∈ Fin.init '' sectorOver Bpos _ _; rw [hCpos.2.2.2]; exact hgt
    · rintro C (rfl | rfl | rfl)
      · exact ⟨hCneg.2.1, hCneg.2.2.1⟩
      · exact ⟨hCzero.2.1, hCzero.2.2.1⟩
      · exact ⟨hCpos.2.1, hCpos.2.2.1⟩
    · rintro C (rfl | rfl | rfl)
      · simp only [subTop, hneg_ne_pos, ↓reduceIte]
        exact IsNuCAD.single hCneg.1 hCneg.2.1 hCneg.2.2.1
      · simp only [subTop, hzero_ne_pos, ↓reduceIte]
        exact IsNuCAD.single hCzero.1 hCzero.2.1 hCzero.2.2.1
      · simp only [subTop, ↓reduceIte]
        exact hNu_Pos
  · intro hcyl
    have hdec1 :=
      isDecompositionOf_iff.1 (isCylindricalOver_one.1 (isCylindricalOver_succ_succ.1 hcyl).2)
    have hCpos_lt_D : Cpos_lt ∈ D := by
      refine mem_iUnion₂.2 ⟨Cpos, Or.inr (Or.inr rfl), ?_⟩
      simp only [subTop, ↓reduceIte]
      refine mem_iUnion₂.2 ⟨Cpos_lt, Or.inl rfl, ?_⟩
      simp [subPos, hlt_ne_gt]
    have hQ1_D : Q1 ∈ D := by
      refine mem_iUnion₂.2 ⟨Cpos, Or.inr (Or.inr rfl), ?_⟩
      simp only [subTop, ↓reduceIte]
      refine mem_iUnion₂.2 ⟨Cpos_gt, Or.inr (Or.inr rfl), ?_⟩
      simp [subPos]
    have hBpos_in : Bpos ∈ Set.image Fin.init '' D := ⟨Cpos_lt, hCpos_lt_D, hCpos_lt.2.2.2⟩
    have hB01_in : B01 ∈ Set.image Fin.init '' D := ⟨Q1, hQ1_D, hQ1.2.2.2⟩
    have hne : Bpos ≠ B01 := fun h ↦ by
      have h2 : (![2] : Fin 1 → ℝ) ∈ Bpos := by simp [Bpos]
      rw [h] at h2
      have h2b : (![2] : Fin 1 → ℝ) 0 < 1 := h2.2
      simp at h2b
    have hdisj := hdec1.2.2.1 hBpos_in hB01_in hne
    have hhalf_pos : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) ∈ Bpos := by simp [Bpos]
    have hhalf_01 : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) ∈ B01 := by simp [B01]; norm_num
    exact disjoint_left.1 hdisj hhalf_pos hhalf_01

/-- **Concrete Non-Degenerate Witness 2 (Definition 4.1 `IsNuCADOver`)**:
over the nontrivial proper base cell `B = {x ∈ ℝ¹ | 0 < x 0} ⊆ ℝ¹`, constructs a 3-cell NuCAD of
`B × ℝ` over `B` (`x₂ < 0`, `x₂ = 0`, `x₂ > 0`), witnessing joint non-vacuity of `IsNuCADOver`. -/
theorem example_nucad_over_witness :
    let B : Set (Fin 1 → ℝ) := {x | 0 < x 0}
    let R : Set (Fin 2 → ℝ) := projPrefix 1 (by omega) ⁻¹' B
    ∃ D : Set (Set (Fin 2 → ℝ)), IsNuCADOver 1 (by omega) R D ∧ D.ncard = 3 := by
  dsimp only
  set B : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  set R : Set (Fin 2 → ℝ) := projPrefix 1 (by omega) ⁻¹' B
  have hBcell : IsCell B := isCell_fin1_Ioi 0
  have hBsemi : IsQSemialgebraic B := by
    have hEq : B = {x : Fin 1 → ℝ | (⟨MvPolynomial.X 0, .gt⟩ : Constraint 1).eval x} := by
      ext x; simp [B]
    rw [hEq]; exact isQSemialgebraic_of_atom _
  let C1 : Set (Fin 2 → ℝ) := sectorOver B none (some fun _ ↦ 0)
  let C2 : Set (Fin 2 → ℝ) := sectionOver B (fun _ ↦ 0)
  let C3 : Set (Fin 2 → ℝ) := sectorOver B (some fun _ ↦ 0) none
  have h1 := fin2_sector_lt0_props hBcell hBsemi
  have h2 := fin2_section_0_props hBcell hBsemi
  have h3 := fin2_sector_gt0_props hBcell hBsemi
  have hR_eq : R = sectorOver B none none := by
    ext y; simp [R, mem_sectorOver_iff, projPrefix_eq_init]
  have hR_init : Fin.init '' R = B := by
    rw [hR_eq]
    exact image_init_sectorOver B none none (fun _ _ h _ ↦ (by cases h))
  have hproj_eq (S : Set (Fin 2 → ℝ)) : projSet 1 (by omega) S = Fin.init '' S := by
    ext x; simp [projSet_eq_image, projPrefix_eq_init]
  refine ⟨{C1, C2, C3}, isNuCADOver_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [hR_eq]
    refine IsNuCAD.refine {C1, C2, C3} (fun C ↦ {C}) (isCylindricalOver_split_zero hBcell hBsemi)
      ?_ ?_ (by ext E; simp; grind)
    · rintro C (rfl | rfl | rfl)
      · exact ⟨h1.2.1, h1.2.2.1⟩
      · exact ⟨h2.2.1, h2.2.2.1⟩
      · exact ⟨h3.2.1, h3.2.2.1⟩
    · rintro C (rfl | rfl | rfl)
      · exact IsNuCAD.single h1.1 h1.2.1 h1.2.2.1
      · exact IsNuCAD.single h2.1 h2.2.1 h2.2.2.1
      · exact IsNuCAD.single h3.1 h3.2.1 h3.2.2.1
  · rintro C (rfl | rfl | rfl)
    · rw [hproj_eq, hproj_eq, h1.2.2.2, hR_init]
    · rw [hproj_eq, hproj_eq, h2.2.2.2, hR_init]
    · rw [hproj_eq, hproj_eq, h3.2.2.2, hR_init]
  · have h12 : C1 ≠ C2 := fun h ↦ by
      have hm : (![1, -1] : Fin 2 → ℝ) ∈ C1 := by simp [C1, mem_sectorOver_iff, B, Fin.init]
      rw [h] at hm
      have h2 : (![1, -1] : Fin 2 → ℝ) (Fin.last 1) = 0 := hm.2
      simp at h2
    have h13 : C1 ≠ C3 := fun h ↦ by
      have hm : (![1, -1] : Fin 2 → ℝ) ∈ C1 := by simp [C1, mem_sectorOver_iff, B, Fin.init]
      rw [h] at hm
      have h2 : (0 : ℝ) < (![1, -1] : Fin 2 → ℝ) (Fin.last 1) := hm.2.1 _ rfl
      simp at h2
      linarith
    have h23 : C2 ≠ C3 := fun h ↦ by
      have hm : (![1, 0] : Fin 2 → ℝ) ∈ C2 := by simp [C2, mem_sectionOver_iff, B, Fin.init]
      rw [h] at hm
      have h2 : (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) (Fin.last 1) := hm.2.1 _ rfl
      simp at h2
    rw [ncard_insert_of_notMem (by simp [h12, h13]),
      ncard_insert_of_notMem (by simp [h23]), ncard_singleton]

/-- **Concrete Non-Degenerate Witness 3 (Worked Bivariate Real Quantifier Elimination)**:
for `φ(x₁) := ∃ x₂, x₂² + x₁ = 0`:
1. `φ.eval s ↔ s 0 ≤ 0` for all `s ∈ ℝ¹`;
2. `nucadFullFreeSpace φ` computes a truth-invariant NuCAD of `ℝ¹` with `trueSet = {s | s 0 ≤ 0}`;
3. Algorithm 6 (`nucadRecurse`) returns `true` at `s = (-1)` and `false` at `s = (1)`. -/
theorem example_qe_parabola :
    let φ : PrenexFormula 1 :=
      .quant .existsQ (.qf (.atom ⟨MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0, .eq⟩))
    (∀ s : Fin 1 → ℝ, φ.eval s ↔ s 0 ≤ 0) ∧
    (nucadFullFreeSpace φ).trueSet Set.univ (Nat.zero_le 1) Set.univ = {s | s 0 ≤ 0} ∧
    (nucadRecurse φ ![-1]).2 = true ∧
    (nucadRecurse φ ![1]).2 = false := by
  dsimp only
  set φ : PrenexFormula 1 :=
    .quant .existsQ (.qf (.atom ⟨MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0, .eq⟩))
  have hev (s : Fin 1 → ℝ) : φ.eval s ↔ s 0 ≤ 0 := by
    have hp (r : ℝ) : evalQ (Fin.snoc s r) (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0) =
        r ^ 2 + s 0 := by
      change MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.snoc s r)
        (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0) = _
      rw [map_add, map_pow]
      simp [Fin.snoc]
    simp only [φ, PrenexFormula.eval_quant_exists, PrenexFormula.eval_qf, QFFormula.eval_atom,
      Constraint.eval_iff, RelOp.eval_eq, hp]
    constructor
    · rintro ⟨r, hr⟩
      nlinarith [sq_nonneg r]
    · intro hs
      exact ⟨Real.sqrt (-s 0), by rw [Real.sq_sqrt (by linarith)]; linarith⟩
  refine ⟨hev, ?_, ?_, ?_⟩
  · rw [(nucadFullFreeSpace_spec φ).2.2]
    ext s
    exact hev s
  · have h := (nucadRecurse_spec φ ![-1]).2 ![-1] (mem_maxSignInvariantCell_self _ _)
    exact h.1 ((hev ![-1]).2 (by norm_num))
  · have h := (nucadRecurse_spec φ ![1]).2 ![1] (mem_maxSignInvariantCell_self _ _)
    cases ht : (nucadRecurse φ ![1]).2 with
    | false => rfl
    | true =>
      have hle := (hev ![1]).1 (h.2 ht)
      simp at hle
      linarith

end Papers.arxiv_2508_00505
