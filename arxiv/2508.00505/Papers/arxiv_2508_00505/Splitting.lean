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

public import Papers.arxiv_2508_00505.CollinsTower
import Mathlib.Tactic.Linarith

/-!
# Box Splitting and Cylindricity for NuCAD (Algorithm 5, lines 832–847)

This module formalizes the symbolic-interval and symbolic-box splitting loop shared by
Algorithm 5 (`nucad_full`, `main.tex:832-847`) and Algorithm 7 (`nucad_quantifier`,
`main.tex:949-951`):

- `SymbolicBox.ValidOver B box`: loop invariant certifying that each level of `box` extends its
  prefix as a nonempty section or open sector projecting onto the prefix.
- `splitInterval r_k I I'`: splits an interval `I` around a subinterval `I' ⊆ I` using semantic
  root-value comparison at `r_k` (over a delineated base, ensuring no degenerate or out-of-bounds
  pieces are emitted when distinct polynomials share a root at `r_k`).
- `splitBox r box box'`: produces the list `Q` of unexplored locally cylindrical subboxes
  partitioning `box \ box'` cylindrically over `B`.

## Main definitions

- `Papers.arxiv_2508_00505.SymbolicBox.ValidOver`
- `Papers.arxiv_2508_00505.LowerBound.sameVal`,
  `Papers.arxiv_2508_00505.UpperBound.sameVal`
- `Papers.arxiv_2508_00505.splitInterval`
- `Papers.arxiv_2508_00505.splitBox`

## Main results

- `Papers.arxiv_2508_00505.SymbolicBox.validOver_univ`,
  `Papers.arxiv_2508_00505.SymbolicBox.ValidOver.restrict`
- `Papers.arxiv_2508_00505.splitInterval_spec`
- `Papers.arxiv_2508_00505.splitBox_spec`: `{box'.boxSet B} ∪ {q.boxSet B | q ∈ Q}` is a
  cylindrical decomposition of `box.boxSet B` into nonempty valid tower-adapted subboxes.

## References

- J. Nalbach, E. Ábrahám, *A Variant of Non-uniform Cylindrical Algebraic Decomposition for Real
  Quantifier Elimination*, SC² 2025, `arXiv:2508.00505`, Sections 3–4 (`main.tex:832-847, 949-951`).
-/

public section

open Polynomial Set Topology Function

namespace Papers.arxiv_2508_00505

/-! ### Validity invariant `SymbolicBox.ValidOver` -/

/-- A symbolic box `box : SymbolicBox base top` is *valid over `B ⊆ ℝ^{base}`* if `B` is a cell
and every level `init.snoc last` extends `init.boxSet B` as a section or open sector projecting
onto `init.boxSet B` (with each interval itself a section or open sector). -/
def SymbolicBox.ValidOver {base : ℕ} (B : Set (Fin base → ℝ)) :
    {top : ℕ} → SymbolicBox base top → Prop
  | _, .nil => IsCell B
  | _, .snoc init last =>
      init.ValidOver B ∧
      Fin.init '' extSet (init.boxSet B) last = init.boxSet B ∧
      IsSectionOrSector (extSet (init.boxSet B) last) ∧
      (last.isSection ∨ last.isOpenSector = true)

/-- A valid symbolic box defines a connected nonempty cell (`IsCell`), is locally cylindrical above
`base`, and projects onto `B`. -/
theorem SymbolicBox.ValidOver.props {base : ℕ} {B : Set (Fin base → ℝ)} :
    ∀ {top : ℕ} {box : SymbolicBox base top}, box.ValidOver B →
      IsCell (box.boxSet B) ∧
        IsLocallyCylindricalAbove base box.le_top (box.boxSet B) ∧
        projSet base box.le_top (box.boxSet B) = B
  | _, .nil, h => by
      rw [SymbolicBox.boxSet_nil]
      exact ⟨h, (isLocallyCylindricalAbove_self B).2 trivial, by simp⟩
  | _, .snoc (k := k) init last, ⟨hinit, hproj, hss, _⟩ => by
      rw [SymbolicBox.boxSet_snoc]
      obtain ⟨hcell_i, hloc_i, hproj_i⟩ := hinit.props
      have hcell : IsCell (extSet (init.boxSet B) last) := by
        rcases isSectionOrSector_iff.1 hss with ⟨f, hf, hEq⟩ | ⟨lo, hi, hlo, hhi, hlt, hEq⟩
        · rw [hEq]
          exact isCell_sectionOver (hproj.symm ▸ hcell_i) hf
        · rw [hEq]
          exact isCell_sectorOver (hproj.symm ▸ hcell_i) hlo hhi hlt
      have hloc : IsLocallyCylindricalAbove base (Nat.le_succ_of_le init.le_top)
          (extSet (init.boxSet B) last) :=
        (isLocallyCylindricalAbove_succ_iff init.le_top _).2 ⟨hss, hproj.symm ▸ hloc_i⟩
      have hproj_top : projSet base (Nat.le_succ_of_le init.le_top)
          (extSet (init.boxSet B) last) = B := by
        have hinit' : Fin.init '' extSet (init.boxSet B) last =
            projSet k (Nat.le_succ k) (extSet (init.boxSet B) last) := by
          ext x; simp [projSet_eq_image, projPrefix_eq_init]
        rw [← projSet_comp init.le_top (Nat.le_succ k), ← hinit', hproj, hproj_i]
      exact ⟨hcell, hloc, hproj_top⟩

/-- Every valid box over `B` contains a sample point `r ∈ box.boxSet B` lying above any `s ∈ B`. -/
theorem SymbolicBox.ValidOver.exists_sample {base top : ℕ} {B : Set (Fin base → ℝ)}
    {box : SymbolicBox base top} (hv : box.ValidOver B) {s : Fin base → ℝ} (hs : s ∈ B) :
    ∃ r ∈ box.boxSet B, projPrefix base box.le_top r = s := by
  have hproj := hv.props.2.2
  rw [← hproj] at hs
  exact hs

/-- `SymbolicBox.univ` is valid over every connected cell `B`. -/
theorem SymbolicBox.validOver_univ {base : ℕ} {B : Set (Fin base → ℝ)} (hB : IsCell B) :
    ∀ (top : ℕ) (h : base ≤ top), (SymbolicBox.univ base top h).ValidOver B
  | top, h => by
      by_cases hlt : base < top
      · cases top with
        | zero => omega
        | succ k =>
          have hle : base ≤ k := Nat.lt_succ_iff.mp hlt
          rw [SymbolicBox.univ_succ hle]
          set S := (SymbolicBox.univ base k hle).boxSet B
          have hEq : extSet S (SymbolicInterval.univ k) = sectorOver S none none := by
            ext y
            rw [mem_extSet_iff, mem_fiber_iff]
            simp [mem_sectorOver_iff]
          have hproj : Fin.init '' extSet S (SymbolicInterval.univ k) = S :=
            hEq ▸ image_init_sectorOver S none none (fun _ _ h _ ↦ by cases h)
          have hss : IsSectionOrSector (extSet S (SymbolicInterval.univ k)) := by
            refine isSectionOrSector_iff.2 (Or.inr ?_)
            rw [hproj]
            exact ⟨none, none, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h),
              fun _ _ h _ ↦ (by cases h), hEq⟩
          exact ⟨SymbolicBox.validOver_univ hB k hle, hproj, hss, Or.inr (by simp)⟩
      · have heq : base = top := le_antisymm h (Nat.le_of_not_lt hlt)
        subst heq
        rw [SymbolicBox.univ_self]
        exact hB

/-- Extending a connected subset `S ⊆ init.boxSet B` by an interval `last` that is valid over
`init.boxSet B` restricts via `IsSectionOrSector.restrict`. -/
theorem extSet_restrict_eq {k : ℕ} {A S : Set (Fin k → ℝ)} (hSA : S ⊆ A)
    (I : SymbolicInterval k) :
    extSet S I = extSet A I ∩ Fin.init ⁻¹' S := by
  ext y
  simp only [mem_extSet_iff, mem_inter_iff, mem_preimage]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hSA h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩

/-- Restricting a valid box `box.ValidOver B` to any connected subcell `B' ⊆ B` yields a valid box
over `B'`, with `box.boxSet B' ⊆ box.boxSet B`. -/
theorem SymbolicBox.ValidOver.restrict {base : ℕ} {B B' : Set (Fin base → ℝ)}
    (hB'sub : B' ⊆ B) (hB'cell : IsCell B') :
    ∀ {top : ℕ} {box : SymbolicBox base top}, box.ValidOver B →
      box.ValidOver B' ∧ box.boxSet B' ⊆ box.boxSet B
  | _, .nil, _ => by
      simp only [SymbolicBox.boxSet_nil]
      exact ⟨hB'cell, hB'sub⟩
  | _, .snoc init last, hv => by
      dsimp only [SymbolicBox.ValidOver] at hv ⊢
      rcases hv with ⟨hinit, hproj, hss, hkind⟩
      obtain ⟨hinit', hsub_i⟩ := hinit.restrict hB'sub hB'cell
      have hcell_i' : IsCell (init.boxSet B') := hinit'.props.1
      have hEq : extSet (init.boxSet B') last =
          extSet (init.boxSet B) last ∩ Fin.init ⁻¹' (init.boxSet B') :=
        extSet_restrict_eq hsub_i last
      obtain ⟨hproj', _, hss'⟩ := hss.restrict (hproj.symm ▸ hsub_i) hcell_i'
      rw [← hEq] at hproj' hss'
      refine ⟨⟨hinit', hproj', hss', hkind⟩, ?_⟩
      simp only [SymbolicBox.boxSet_snoc]
      rw [hEq]
      exact inter_subset_left

/-- `constructCellInBox` always produces a `box'` that is `ValidOver B` whenever `B` satisfies
the base projection condition. -/
theorem constructCellInBox_validOver {base : ℕ} :
    ∀ {top : ℕ} (box : SymbolicBox base top) (P : Finset (MvPolynomial (Fin top) ℚ))
      (r : Fin top → ℝ) {B : Set (Fin base → ℝ)},
      IsCell B → projPrefix base box.le_top r ∈ B → r ∈ box.boxSet B →
      B ⊆ maxSignInvariantCell (constructCellInBox box P r).2 (projPrefix base box.le_top r) →
      (constructCellInBox box P r).1.ValidOver B
  | _, .nil, _, _, _, hBcell, _, _, _ => by
      rw [constructCellInBox_nil]
      exact hBcell
  | _, .snoc init last, P, r, B, hBcell, hrB, hr_box, hBsub => by
      rw [constructCellInBox_snoc] at hBsub ⊢
      dsimp only at hBsub ⊢
      rw [SymbolicBox.boxSet_snoc] at hr_box
      set P_cur := P ∪ last.definingPolys
      have hproj_r : projPrefix base init.le_top (Fin.init r) =
          projPrefix base (Nat.le_succ_of_le init.le_top) r := by
        rw [← projPrefix_eq_init, projPrefix_comp]
      have hr_init : Fin.init r ∈ init.boxSet B := ((mem_extSet_iff _ _ r).1 hr_box).1
      have hv_init := constructCellInBox_validOver init (collinsCellProjection P_cur) (Fin.init r)
        hBcell (hproj_r.symm ▸ hrB) hr_init (hproj_r.symm ▸ hBsub)
      obtain ⟨hr_k, _, hsub_proj_k, _, hcell_k, _, _⟩ :=
        constructCellInBox_spec init (collinsCellProjection P_cur) (Fin.init r) hBcell
          (hproj_r.symm ▸ hrB) hr_init (hproj_r.symm ▸ hBsub)
      obtain ⟨_, hinit_top, _, hss_top, _⟩ :=
        collinsCellProjection_spec P_cur r hcell_k hr_k hsub_proj_k
      exact ⟨hv_init, hinit_top, hss_top, chooseInterval_isSection_or_isOpenSector P_cur r⟩

/-! ### Semantic bound comparison and `splitInterval` (Algorithm 5, lines 834–845) -/

/-- Semantic lower-bound equality at a base point `s ∈ ℝᵏ`: both are `-∞`, or both are finite
indexed root expressions evaluating to the same real value at `s`. -/
noncomputable def LowerBound.sameVal {k : ℕ} (s : Fin k → ℝ) :
    LowerBound k → LowerBound k → Prop
  | .negInf, .negInf => True
  | .finite e₁ _, .finite e₂ _ => e₁.eval s = e₂.eval s
  | _, _ => False

/-- Semantic upper-bound equality at a base point `s ∈ ℝᵏ`: both are `+∞`, or both are finite
indexed root expressions evaluating to the same real value at `s`. -/
noncomputable def UpperBound.sameVal {k : ℕ} (s : Fin k → ℝ) :
    UpperBound k → UpperBound k → Prop
  | .posInf, .posInf => True
  | .finite e₁ _, .finite e₂ _ => e₁.eval s = e₂.eval s
  | _, _ => False

/-- Lower-side pieces of `splitInterval s I I'` (Algorithm 5, lines 834–839). -/
private noncomputable def splitIntervalLo {k : ℕ} (s : Fin k → ℝ)
    (I I' : SymbolicInterval k) : List (SymbolicInterval k) := by
  classical
  exact if LowerBound.sameVal s I.lower I'.lower then []
    else match I'.lower with
      | .negInf => []
      | .finite e' _ =>
          let gap : SymbolicInterval k := ⟨I.lower, .finite e' false⟩
          if I'.isOpenSector then [gap, SymbolicInterval.sectionInterval e'] else [gap]

/-- Upper-side pieces of `splitInterval s I I'` (Algorithm 5, lines 840–845). -/
private noncomputable def splitIntervalHi {k : ℕ} (s : Fin k → ℝ)
    (I I' : SymbolicInterval k) : List (SymbolicInterval k) := by
  classical
  exact if UpperBound.sameVal s I.upper I'.upper then []
    else match I'.upper with
      | .posInf => []
      | .finite e' _ =>
          let gap : SymbolicInterval k := ⟨.finite e' false, I.upper⟩
          if I'.isOpenSector then [SymbolicInterval.sectionInterval e', gap] else [gap]

/-- **Interval splitting (Algorithm 5, lines 834–845, `main.tex:834-845`)**: given outer interval
`I` and inner subinterval `I'` at level `k + 1` together with base point `s ∈ ℝᵏ`, returns the
list of `(≤ 4)` disjoint symbolic intervals partitioning `I \ I'`, comparing bounds semantically
at `s`. -/
noncomputable def splitInterval {k : ℕ} (s : Fin k → ℝ) (I I' : SymbolicInterval k) :
    List (SymbolicInterval k) :=
  splitIntervalLo s I I' ++ splitIntervalHi s I I'

/-- Every defining polynomial of every piece emitted by `splitInterval s I I'` comes from
`I.definingPolys ∪ I'.definingPolys`. -/
theorem splitInterval_definingPolys_subset {k : ℕ} (s : Fin k → ℝ) (I I' : SymbolicInterval k) :
    ∀ J ∈ splitInterval s I I', J.definingPolys ⊆ I.definingPolys ∪ I'.definingPolys := by
  classical
  intro J hJ
  unfold splitInterval at hJ
  rw [List.mem_append] at hJ
  rcases hJ with hlo | hhi
  · unfold splitIntervalLo at hlo
    by_cases hsame : LowerBound.sameVal s I.lower I'.lower
    · simp only [hsame, ↓reduceIte, List.not_mem_nil] at hlo
    · simp only [hsame, ↓reduceIte] at hlo
      cases hlb' : I'.lower with
      | negInf => rw [hlb'] at hlo; cases hlo
      | finite e' c' =>
        rw [hlb'] at hlo
        have he' : e'.poly ∈ I'.definingPolys :=
          (SymbolicInterval.mem_definingPolys_iff I' e'.poly).2 (Or.inl ⟨e', c', hlb', rfl⟩)
        have hgap : ({ lower := I.lower, upper := UpperBound.finite e' false } :
            SymbolicInterval k).definingPolys ⊆ I.definingPolys ∪ I'.definingPolys := by
          intro p hp
          rw [SymbolicInterval.mem_definingPolys_iff] at hp
          rcases hp with ⟨e, c, hlb, rfl⟩ | ⟨e, c, hub, rfl⟩
          · exact Finset.mem_union_left _ ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
              (Or.inl ⟨e, c, hlb, rfl⟩))
          · injection hub with heq _; subst heq; exact Finset.mem_union_right _ he'
        have hsec : (SymbolicInterval.sectionInterval e').definingPolys ⊆
            I.definingPolys ∪ I'.definingPolys := by
          intro p hp
          rw [SymbolicInterval.mem_definingPolys_iff] at hp
          rcases hp with ⟨e, _, hlb, rfl⟩ | ⟨e, _, hub, rfl⟩
          · simp only [SymbolicInterval.sectionInterval_lower] at hlb
            injection hlb with heq _; subst heq; exact Finset.mem_union_right _ he'
          · simp only [SymbolicInterval.sectionInterval_upper] at hub
            injection hub with heq _; subst heq; exact Finset.mem_union_right _ he'
        split_ifs at hlo
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlo
          rcases hlo with rfl | rfl
          · exact hgap
          · exact hsec
        · simp only [List.mem_singleton] at hlo
          subst hlo
          exact hgap
  · unfold splitIntervalHi at hhi
    by_cases hsame : UpperBound.sameVal s I.upper I'.upper
    · simp only [hsame, ↓reduceIte, List.not_mem_nil] at hhi
    · simp only [hsame, ↓reduceIte] at hhi
      cases hub' : I'.upper with
      | posInf => rw [hub'] at hhi; cases hhi
      | finite e' c' =>
        rw [hub'] at hhi
        have he' : e'.poly ∈ I'.definingPolys :=
          (SymbolicInterval.mem_definingPolys_iff I' e'.poly).2 (Or.inr ⟨e', c', hub', rfl⟩)
        have hgap : ({ lower := LowerBound.finite e' false, upper := I.upper } :
            SymbolicInterval k).definingPolys ⊆ I.definingPolys ∪ I'.definingPolys := by
          intro p hp
          rw [SymbolicInterval.mem_definingPolys_iff] at hp
          rcases hp with ⟨e, c, hlb, rfl⟩ | ⟨e, c, hub, rfl⟩
          · injection hlb with heq _; subst heq; exact Finset.mem_union_right _ he'
          · exact Finset.mem_union_left _ ((SymbolicInterval.mem_definingPolys_iff I e.poly).2
              (Or.inr ⟨e, c, hub, rfl⟩))
        have hsec : (SymbolicInterval.sectionInterval e').definingPolys ⊆
            I.definingPolys ∪ I'.definingPolys := by
          intro p hp
          rw [SymbolicInterval.mem_definingPolys_iff] at hp
          rcases hp with ⟨e, _, hlb, rfl⟩ | ⟨e, _, hub, rfl⟩
          · simp only [SymbolicInterval.sectionInterval_lower] at hlb
            injection hlb with heq _; subst heq; exact Finset.mem_union_right _ he'
          · simp only [SymbolicInterval.sectionInterval_upper] at hub
            injection hub with heq _; subst heq; exact Finset.mem_union_right _ he'
        split_ifs at hhi
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhi
          rcases hhi with rfl | rfl
          · exact hsec
          · exact hgap
        · simp only [List.mem_singleton] at hhi
          subst hhi
          exact hgap

/-- **Exact specification of `splitInterval` over a delineated base `B_k`**:
given `P_cur` delineated by `D` over a connected base `B_k`, outer interval `I` (section or open
sector) and inner subinterval `I'` (section or open sector) with `I.definingPolys ⊆ P_cur`,
`I'.definingPolys ⊆ P_cur`, `r_k ∈ B_k`, `r_last ∈ I'.fiber r_k`, and
`extSet B_k I' ⊆ extSet B_k I`:
1. Every `J ∈ splitInterval r_k I I'` is a section or open sector with `J.fiber r_k` nonempty,
   hence `extSet B_k J` is a nonempty connected `IsSectionOrSector` projecting onto `B_k`;
2. The sets `extSet B_k I'` and `extSet B_k J` (`J ∈ splitInterval r_k I I'`) are pairwise
   disjoint (`List.Pairwise` on `I' :: splitInterval r_k I I'`);
3. Their union equals `extSet B_k I`. -/
theorem splitInterval_spec {k : ℕ}
    {P : Finset (MvPolynomial (Fin (k + 1)) ℚ)} {Bk : Set (Fin k → ℝ)}
    (D : TauCeti.Delineation fun (p : P) (x : Bk) ↦ specializeLast x.1 p.1)
    {I I' : SymbolicInterval k}
    (hdef : I.definingPolys ⊆ P) (hdef' : I'.definingPolys ⊆ P)
    (hkind : I.isSection ∨ I.isOpenSector = true)
    (hkind' : I'.isSection ∨ I'.isOpenSector = true)
    {x₀ : Bk} {r₀ : ℝ} (hr₀' : r₀ ∈ I'.fiber x₀.1)
    (hsub : extSet Bk I' ⊆ extSet Bk I) :
    (∀ J ∈ splitInterval x₀.1 I I',
      (J.isSection ∨ J.isOpenSector = true) ∧
      (J.fiber x₀.1).Nonempty ∧
      Fin.init '' extSet Bk J = Bk ∧
      IsSectionOrSector (extSet Bk J) ∧
      extSet Bk J ⊆ extSet Bk I) ∧
    (I' :: splitInterval x₀.1 I I').Pairwise (fun A B ↦ Disjoint (extSet Bk A) (extSet Bk B)) ∧
    extSet Bk I = extSet Bk I' ∪ ⋃ J ∈ splitInterval x₀.1 I I', extSet Bk J := by
  classical
  have hr₀ : r₀ ∈ I.fiber x₀.1 := by
    have hmem : Fin.snoc x₀.1 r₀ ∈ extSet Bk I' :=
      (mem_extSet_iff Bk I' _).2 ⟨by simp [x₀.2], by simpa using hr₀'⟩
    have hmemI := hsub hmem
    rw [mem_extSet_iff] at hmemI
    simpa using hmemI.2
  have hdef_piece : ∀ J ∈ splitInterval x₀.1 I I', J.definingPolys ⊆ P := fun J hJ ↦
    (splitInterval_definingPolys_subset x₀.1 I I' J hJ).trans (Finset.union_subset hdef hdef')
  -- Helper: any interval `J` with `definingPolys ⊆ P`, section or open sector, nonempty at `x₀`,
  -- has `Fin.init '' extSet Bk J = Bk` and `IsSectionOrSector (extSet Bk J)`.
  have hmk_piece (J : SymbolicInterval k) (hJd : J.definingPolys ⊆ P)
      (hJk : J.isSection ∨ J.isOpenSector = true) (hJne : (J.fiber x₀.1).Nonempty) :
      Fin.init '' extSet Bk J = Bk ∧ IsSectionOrSector (extSet Bk J) := by
    obtain ⟨t, ht⟩ := hJne
    obtain ⟨h1, h2, _⟩ := delineation_extSet_isSectionOrSector D hJd hJk (x₀ := x₀) ht
    exact ⟨h1, h2⟩
  -- Helper: evaluating a finite root expression `e` with `e.poly ∈ P` across `Bk`.
  have heval_root {e : IndexedRootExpr k} (heP : e.poly ∈ P) {v : ℝ} (hev : e.eval x₀.1 = some v) :
      ∃ j : Fin D.count, D.root j x₀ = v ∧ ∀ x : Bk, e.eval x.1 = some (D.root j x) := by
    obtain ⟨j, hj⟩ := delineation_exists_root_eq_indexedRootExpr D heP (x₀ := x₀) hev
    exact ⟨j, Option.some.inj ((hj x₀).symm.trans hev), hj⟩
  -- Case split on whether `I` is a section or an open sector!
  rcases hkind with ⟨e, hIeq⟩ | hIopen
  · -- Case 1: `I = [e, e]` is a section, so `I'` is a section `[e', e']` with `e' = e` on `Bk`.
    subst hIeq
    have hr₀_eq : ∃ v, e.eval x₀.1 = some v ∧ r₀ = v := by
      rw [mem_fiber_iff] at hr₀
      simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
        lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, ↓reduceIte] at hr₀
      obtain ⟨⟨l, hl, h1⟩, ⟨u, hu, h2⟩⟩ := hr₀
      rw [hl] at hu
      have hlu := Option.some.inj hu
      exact ⟨l, hl, le_antisymm (hlu ▸ h2) h1⟩
    obtain ⟨v, hev, rfl⟩ := hr₀_eq
    have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff _ e.poly).2
      (Or.inl ⟨e, true, rfl, rfl⟩))
    obtain ⟨je, hje₀, hje⟩ := heval_root heP hev
    -- `I'` cannot be an open sector because its fiber over `x₀` is a subset of `{v}`!
    have hI'sec : I'.isSection := by
      rcases hkind' with hsec | hopen'
      · exact hsec
      · exfalso
        rw [mem_fiber_iff] at hr₀'
        have hopen_ex : ∃ t, t ≠ r₀ ∧ t ∈ I'.fiber x₀.1 := by
          cases hlb' : I'.lower with
          | negInf =>
            cases hub' : I'.upper with
            | posInf => exact ⟨r₀ + 1, by linarith, by rw [mem_fiber_iff, hlb', hub']; simp⟩
            | finite eu cu =>
              have hcu : cu = false := by
                cases cu
                · rfl
                · simp [SymbolicInterval.isOpenSector_eq, hub'] at hopen'
              subst hcu
              rw [hub', upperBound_satisfies_finite_iff] at hr₀'
              obtain ⟨u, heu, hvu⟩ := hr₀'.2
              simp only [Bool.false_eq_true, ↓reduceIte] at hvu
              refine ⟨(r₀ + u) / 2, by linarith, ?_⟩
              rw [mem_fiber_iff, hlb', hub', upperBound_satisfies_finite_iff]
              exact ⟨by simp, u, heu, by simp; linarith⟩
          | finite el cl =>
            have hcl : cl = false := by
              cases cl
              · rfl
              · simp [SymbolicInterval.isOpenSector_eq, hlb'] at hopen'
            subst hcl
            rw [hlb', lowerBound_satisfies_finite_iff] at hr₀'
            obtain ⟨l, hel, hlv⟩ := hr₀'.1
            simp only [Bool.false_eq_true, ↓reduceIte] at hlv
            refine ⟨(l + r₀) / 2, by linarith, ?_⟩
            rw [mem_fiber_iff, hlb', lowerBound_satisfies_finite_iff]
            refine ⟨⟨l, hel, by simp; linarith⟩, ?_⟩
            cases hub' : I'.upper with
            | posInf => simp
            | finite eu cu =>
              rw [hub'] at hr₀'
              rw [upperBound_satisfies_finite_iff] at hr₀' ⊢
              obtain ⟨u, heu, hvu⟩ := hr₀'.2
              refine ⟨u, heu, ?_⟩
              cases cu <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvu ⊢ <;> linarith
        obtain ⟨t, hne, ht⟩ := hopen_ex
        have htI := hsub ((mem_extSet_iff Bk I' (Fin.snoc x₀.1 t)).2
          ⟨by simp [x₀.2], by simpa using ht⟩)
        rw [mem_extSet_iff, mem_fiber_iff] at htI
        simp only [Fin.init_snoc, Fin.snoc_last, SymbolicInterval.sectionInterval_lower,
          SymbolicInterval.sectionInterval_upper, lowerBound_satisfies_finite_iff,
          upperBound_satisfies_finite_iff, ↓reduceIte, hev, Option.some.injEq,
          exists_eq_left'] at htI
        exact hne (le_antisymm htI.2.2 htI.2.1)
    obtain ⟨e', hI'eq⟩ := hI'sec
    subst hI'eq
    have hev' : e'.eval x₀.1 = some r₀ := by
      rw [mem_fiber_iff] at hr₀'
      simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
        lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, ↓reduceIte] at hr₀'
      obtain ⟨⟨l', hl', h1⟩, ⟨u', hu', h2⟩⟩ := hr₀'
      rw [hl'] at hu'
      have := Option.some.inj hu'
      have : l' = r₀ := le_antisymm h1 (this ▸ h2)
      rwa [this] at hl'
    have he'P : e'.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff _ e'.poly).2
      (Or.inl ⟨e', true, rfl, rfl⟩))
    obtain ⟨je', hje'₀, hje'⟩ := heval_root he'P hev'
    have hje_eq : je = je' := (D.strictMono_root x₀).injective (hje₀.trans hje'₀.symm)
    subst hje_eq
    have hsplit_nil : splitInterval x₀.1 (SymbolicInterval.sectionInterval e)
        (SymbolicInterval.sectionInterval e') = [] := by
      unfold splitInterval splitIntervalLo splitIntervalHi
      have hsame_lo : LowerBound.sameVal x₀.1 (.finite e true) (.finite e' true) := by
        change e.eval x₀.1 = e'.eval x₀.1; rw [hev, hev']
      have hsame_hi : UpperBound.sameVal x₀.1 (.finite e true) (.finite e' true) := by
        change e.eval x₀.1 = e'.eval x₀.1; rw [hev, hev']
      simp [hsame_lo, hsame_hi]
    rw [hsplit_nil]
    refine ⟨fun _ h ↦ (by cases h), by simp, ?_⟩
    simp only [List.not_mem_nil, iUnion_false, iUnion_empty, union_empty]
    ext y
    simp only [mem_extSet_iff, mem_fiber_iff, SymbolicInterval.sectionInterval_lower,
      SymbolicInterval.sectionInterval_upper, lowerBound_satisfies_finite_iff,
      upperBound_satisfies_finite_iff, ↓reduceIte]
    constructor
    · rintro ⟨hyB, ⟨l, hl, h1⟩, ⟨u, hu, h2⟩⟩
      rw [hje ⟨Fin.init y, hyB⟩, Option.some.injEq] at hl hu
      subst hl; subst hu
      exact ⟨hyB, ⟨_, hje' ⟨Fin.init y, hyB⟩, h1⟩, ⟨_, hje' ⟨Fin.init y, hyB⟩, h2⟩⟩
    · rintro ⟨hyB, ⟨l, hl, h1⟩, ⟨u, hu, h2⟩⟩
      rw [hje' ⟨Fin.init y, hyB⟩, Option.some.injEq] at hl hu
      subst hl; subst hu
      exact ⟨hyB, ⟨_, hje ⟨Fin.init y, hyB⟩, h1⟩, ⟨_, hje ⟨Fin.init y, hyB⟩, h2⟩⟩
  · -- Case 2: `I` is an open sector `(lo, hi)`.
    -- Extract root indices for `I.lower` and `I.upper`:
    rcases I with ⟨lb, ub⟩
    simp only [SymbolicInterval.isOpenSector_eq, Bool.and_eq_true] at hIopen
    have hlb_open : ∀ e c, lb = .finite e c → c = false := by
      intro e c h; subst h; cases c <;> simp_all
    have hub_open : ∀ e c, ub = .finite e c → c = false := by
      intro e c h; subst h; cases c <;> simp_all
    -- Characterize `lb` on `Bk` as an optional root index `j_lo`:
    have hlb_info : ∃ jlo : Option (Fin D.count),
        (jlo = none ↔ lb = .negInf) ∧
        (∀ j, jlo = some j → ∃ e, lb = .finite e false ∧ ∀ x : Bk, e.eval x.1 = some (D.root j x)) ∧
        (∀ x : Bk, ∀ r, lb.satisfies x.1 r ↔ ∀ j, jlo = some j → D.root j x < r) := by
      cases lb with
      | negInf => exact ⟨none, by simp, fun _ h ↦ (by cases h), fun _ _ ↦ by simp⟩
      | finite e c =>
        have hc := hlb_open e c rfl; subst hc
        rw [mem_fiber_iff, lowerBound_satisfies_finite_iff] at hr₀
        obtain ⟨l, hel, _⟩ := hr₀.1
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff
          ⟨.finite e false, ub⟩ e.poly).2 (Or.inl ⟨e, false, rfl, rfl⟩))
        obtain ⟨j, _, hj⟩ := heval_root heP hel
        refine ⟨some j, by simp, fun j' hj' ↦ ⟨e, rfl, by injection hj' with h; exact h ▸ hj⟩,
          fun x r ↦ ?_⟩
        rw [lowerBound_satisfies_finite_iff, hj x]
        simp
    have hub_info : ∃ jhi : Option (Fin D.count),
        (jhi = none ↔ ub = .posInf) ∧
        (∀ j, jhi = some j → ∃ e, ub = .finite e false ∧ ∀ x : Bk, e.eval x.1 = some (D.root j x)) ∧
        (∀ x : Bk, ∀ r, ub.satisfies x.1 r ↔ ∀ j, jhi = some j → r < D.root j x) := by
      cases ub with
      | posInf => exact ⟨none, by simp, fun _ h ↦ (by cases h), fun _ _ ↦ by simp⟩
      | finite e c =>
        have hc := hub_open e c rfl; subst hc
        rw [mem_fiber_iff, upperBound_satisfies_finite_iff] at hr₀
        obtain ⟨u, heu, _⟩ := hr₀.2
        have heP : e.poly ∈ P := hdef ((SymbolicInterval.mem_definingPolys_iff
          ⟨lb, .finite e false⟩ e.poly).2 (Or.inr ⟨e, false, rfl, rfl⟩))
        obtain ⟨j, _, hj⟩ := heval_root heP heu
        refine ⟨some j, by simp, fun j' hj' ↦ ⟨e, rfl, by injection hj' with h; exact h ▸ hj⟩,
          fun x r ↦ ?_⟩
        rw [upperBound_satisfies_finite_iff, hj x]
        simp
    obtain ⟨jlo, hjlo_none, hjlo_some, hlb_sat⟩ := hlb_info
    obtain ⟨jhi, hjhi_none, hjhi_some, hub_sat⟩ := hub_info
    -- Now subcase on `I'`: either a section `[e', e']` or an open sector `(lb', ub')`.
    rcases hkind' with ⟨e', hI'eq⟩ | hI'open
    · -- Subcase 2a: `I' = [e', e']` is a section inside open sector `I = (lb, ub)`.
      subst hI'eq
      have hev' : e'.eval x₀.1 = some r₀ := by
        rw [mem_fiber_iff] at hr₀'
        simp only [SymbolicInterval.sectionInterval_lower, SymbolicInterval.sectionInterval_upper,
          lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, ↓reduceIte] at hr₀'
        obtain ⟨⟨l', hl', h1⟩, ⟨u', hu', h2⟩⟩ := hr₀'
        rw [hl'] at hu'
        have := Option.some.inj hu'
        have : l' = r₀ := le_antisymm h1 (this ▸ h2)
        rwa [this] at hl'
      have he'P : e'.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff _ e'.poly).2
        (Or.inl ⟨e', true, rfl, rfl⟩))
      obtain ⟨j', hj'₀, hj'⟩ := heval_root he'P hev'
      have hlo_lt_j' : ∀ j, jlo = some j → j < j' := by
        intro j hj
        have h1 : D.root j x₀ < r₀ := (hlb_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀).1 j hj
        exact (D.strictMono_root x₀).lt_iff_lt.1 (hj'₀.symm ▸ h1)
      have hj'_lt_hi : ∀ j, jhi = some j → j' < j := by
        intro j hj
        have h1 : r₀ < D.root j x₀ := (hub_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀).2 j hj
        exact (D.strictMono_root x₀).lt_iff_lt.1 (hj'₀.symm ▸ h1)
      have hnot_lo : ¬ LowerBound.sameVal x₀.1 lb (SymbolicInterval.sectionInterval e').lower := by
        intro hsame
        cases hjlo : jlo with
        | none =>
          rw [hjlo_none.1 hjlo] at hsame
          exact hsame
        | some j =>
          obtain ⟨el, hlb_eq, hel⟩ := hjlo_some j hjlo
          rw [hlb_eq] at hsame
          change el.eval x₀.1 = e'.eval x₀.1 at hsame
          rw [hel x₀, hj' x₀] at hsame
          have heq := (D.strictMono_root x₀).injective (Option.some.inj hsame)
          exact (hlo_lt_j' j hjlo).ne heq
      have hnot_hi : ¬ UpperBound.sameVal x₀.1 ub (SymbolicInterval.sectionInterval e').upper := by
        intro hsame
        cases hjhi : jhi with
        | none =>
          rw [hjhi_none.1 hjhi] at hsame
          exact hsame
        | some j =>
          obtain ⟨eu, hub_eq, heu⟩ := hjhi_some j hjhi
          rw [hub_eq] at hsame
          change eu.eval x₀.1 = e'.eval x₀.1 at hsame
          rw [heu x₀, hj' x₀] at hsame
          have heq := (D.strictMono_root x₀).injective (Option.some.inj hsame)
          exact (hj'_lt_hi j hjhi).ne' heq
      have hnot_open' : (SymbolicInterval.sectionInterval e').isOpenSector = false := rfl
      set Jlo : SymbolicInterval k := ⟨lb, .finite e' false⟩
      set Jhi : SymbolicInterval k := ⟨.finite e' false, ub⟩
      have hsplit_eq : splitInterval x₀.1 ⟨lb, ub⟩ (SymbolicInterval.sectionInterval e') =
          [Jlo, Jhi] := by
        unfold splitInterval splitIntervalLo splitIntervalHi
        simp only [hnot_lo, hnot_hi, hnot_open', ↓reduceIte, Bool.false_eq_true]
        rfl
      rw [hsplit_eq]
      have hJlo_open : Jlo.isOpenSector = true := by
        simp only [SymbolicInterval.isOpenSector_eq, Jlo, Bool.not_false, Bool.and_true]
        cases lb with
        | negInf => rfl
        | finite e c => simp [hlb_open e c rfl]
      have hJhi_open : Jhi.isOpenSector = true := by
        simp only [SymbolicInterval.isOpenSector_eq, Jhi, Bool.not_false, Bool.true_and]
        cases ub with
        | posInf => rfl
        | finite e c => simp [hub_open e c rfl]
      have hJlo_ne : (Jlo.fiber x₀.1).Nonempty := by
        cases hjlo : jlo with
        | none =>
          refine ⟨r₀ - 1, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
          · dsimp only [Jlo]; rw [hjlo_none.1 hjlo]; simp
          · rw [upperBound_satisfies_finite_iff]; exact ⟨r₀, hev', by simp⟩
        | some j =>
          have hlt : D.root j x₀ < r₀ := hj'₀ ▸ D.strictMono_root x₀ (hlo_lt_j' j hjlo)
          refine ⟨(D.root j x₀ + r₀) / 2, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
          · exact (hlb_sat x₀ _).2 fun j₁ hj₁ ↦ by
              rw [hjlo] at hj₁; injection hj₁ with h; subst h; linarith
          · rw [upperBound_satisfies_finite_iff]; exact ⟨r₀, hev', by simp; linarith⟩
      have hJhi_ne : (Jhi.fiber x₀.1).Nonempty := by
        cases hjhi : jhi with
        | none =>
          refine ⟨r₀ + 1, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
          · rw [lowerBound_satisfies_finite_iff]; exact ⟨r₀, hev', by simp⟩
          · dsimp only [Jhi]; rw [hjhi_none.1 hjhi]; simp
        | some j =>
          have hlt : r₀ < D.root j x₀ := hj'₀ ▸ D.strictMono_root x₀ (hj'_lt_hi j hjhi)
          refine ⟨(r₀ + D.root j x₀) / 2, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
          · rw [lowerBound_satisfies_finite_iff]; exact ⟨r₀, hev', by simp; linarith⟩
          · exact (hub_sat x₀ _).2 fun j₁ hj₁ ↦ by
              rw [hjhi] at hj₁; injection hj₁ with h; subst h; linarith
      -- Characterize fibers on `Bk`:
      have hsec_iff (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
          y ∈ extSet Bk (SymbolicInterval.sectionInterval e') ↔
            y (Fin.last k) = D.root j' ⟨Fin.init y, hyB⟩ := by
        rw [mem_extSet_iff, mem_fiber_iff]
        simp only [hyB, true_and, SymbolicInterval.sectionInterval_lower,
          SymbolicInterval.sectionInterval_upper, lowerBound_satisfies_finite_iff,
          upperBound_satisfies_finite_iff, ↓reduceIte, hj' ⟨Fin.init y, hyB⟩, Option.some.injEq,
          exists_eq_left']
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
      have hJlo_iff (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
          y ∈ extSet Bk Jlo ↔
            (∀ j, jlo = some j → D.root j ⟨Fin.init y, hyB⟩ < y (Fin.last k)) ∧
            y (Fin.last k) < D.root j' ⟨Fin.init y, hyB⟩ := by
        rw [mem_extSet_iff, mem_fiber_iff]
        simp only [hyB, true_and, Jlo, hlb_sat ⟨Fin.init y, hyB⟩,
          upperBound_satisfies_finite_iff, Bool.false_eq_true, ↓reduceIte,
          hj' ⟨Fin.init y, hyB⟩, Option.some.injEq, exists_eq_left']
      have hJhi_iff (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
          y ∈ extSet Bk Jhi ↔
            D.root j' ⟨Fin.init y, hyB⟩ < y (Fin.last k) ∧
            (∀ j, jhi = some j → y (Fin.last k) < D.root j ⟨Fin.init y, hyB⟩) := by
        rw [mem_extSet_iff, mem_fiber_iff]
        simp only [hyB, true_and, Jhi, hub_sat ⟨Fin.init y, hyB⟩,
          lowerBound_satisfies_finite_iff, Bool.false_eq_true, ↓reduceIte,
          hj' ⟨Fin.init y, hyB⟩, Option.some.injEq, exists_eq_left']
      have hJlo_sub : extSet Bk Jlo ⊆ extSet Bk ⟨lb, ub⟩ := by
        intro y hy
        have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
        obtain ⟨h1, h2⟩ := (hJlo_iff y hyB).1 hy
        refine (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
          ⟨(hlb_sat ⟨Fin.init y, hyB⟩ _).2 h1,
          (hub_sat ⟨Fin.init y, hyB⟩ _).2 fun j hj ↦
            h2.trans (D.strictMono_root ⟨Fin.init y, hyB⟩ (hj'_lt_hi j hj))⟩⟩
      have hJhi_sub : extSet Bk Jhi ⊆ extSet Bk ⟨lb, ub⟩ := by
        intro y hy
        have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
        obtain ⟨h1, h2⟩ := (hJhi_iff y hyB).1 hy
        refine (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
          ⟨(hlb_sat ⟨Fin.init y, hyB⟩ _).2 fun j hj ↦
            (D.strictMono_root ⟨Fin.init y, hyB⟩ (hlo_lt_j' j hj)).trans h1,
           (hub_sat ⟨Fin.init y, hyB⟩ _).2 h2⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro J hJ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl
        · have hd := hdef_piece Jlo (by rw [hsplit_eq]; simp)
          obtain ⟨hp, hs⟩ := hmk_piece Jlo hd (Or.inr hJlo_open) hJlo_ne
          exact ⟨Or.inr hJlo_open, hJlo_ne, hp, hs, hJlo_sub⟩
        · have hd := hdef_piece Jhi (by rw [hsplit_eq]; simp)
          obtain ⟨hp, hs⟩ := hmk_piece Jhi hd (Or.inr hJhi_open) hJhi_ne
          exact ⟨Or.inr hJhi_open, hJhi_ne, hp, hs, hJhi_sub⟩
      · refine List.pairwise_cons.2 ⟨?_, List.pairwise_pair.2 (disjoint_left.2 fun y h1 h2 ↦ ?_)⟩
        · intro J hJ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
          rcases hJ with rfl | rfl
          · exact disjoint_left.2 fun y h1 h2 ↦ by
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 h1).1
              linarith [(hsec_iff y hyB).1 h1, ((hJlo_iff y hyB).1 h2).2]
          · exact disjoint_left.2 fun y h1 h2 ↦ by
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 h1).1
              linarith [(hsec_iff y hyB).1 h1, ((hJhi_iff y hyB).1 h2).1]
        · have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 h1).1
          linarith [((hJlo_iff y hyB).1 h1).2, ((hJhi_iff y hyB).1 h2).1]
      · ext y
        simp only [mem_union, mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
        constructor
        · intro hy
          have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
          have hfib := (mem_fiber_iff _ _ _).1 ((mem_extSet_iff _ _ _).1 hy).2
          have h1 := (hlb_sat ⟨Fin.init y, hyB⟩ _).1 hfib.1
          have h2 := (hub_sat ⟨Fin.init y, hyB⟩ _).1 hfib.2
          rcases lt_trichotomy (y (Fin.last k)) (D.root j' ⟨Fin.init y, hyB⟩) with hlt | heq | hgt
          · exact Or.inr ⟨Jlo, Or.inl rfl, (hJlo_iff y hyB).2 ⟨h1, hlt⟩⟩
          · exact Or.inl ((hsec_iff y hyB).2 heq)
          · exact Or.inr ⟨Jhi, Or.inr rfl, (hJhi_iff y hyB).2 ⟨hgt, h2⟩⟩
        · rintro (hy | ⟨J, rfl | rfl, hy⟩)
          · exact hsub hy
          · exact hJlo_sub hy
          · exact hJhi_sub hy
    · -- Subcase 2b: `I' = (lb', ub')` is an open sector inside open sector `I = (lb, ub)`.
      rcases I' with ⟨lb', ub'⟩
      have hI'open_b : ({ lower := lb', upper := ub' } : SymbolicInterval k).isOpenSector = true :=
        hI'open
      simp only [SymbolicInterval.isOpenSector_eq, Bool.and_eq_true] at hI'open
      have hlb'_open : ∀ e c, lb' = .finite e c → c = false := by
        intro e c h; subst h; cases c <;> simp_all
      have hub'_open : ∀ e c, ub' = .finite e c → c = false := by
        intro e c h; subst h; cases c <;> simp_all
      -- Characterize `lb'` and `ub'` on `Bk` via root indices `jlo'`, `jhi'`:
      have hlb'_info : ∃ jlo' : Option (Fin D.count),
          (jlo' = none ↔ lb' = .negInf) ∧
          (∀ j, jlo' = some j →
            ∃ e', lb' = .finite e' false ∧ ∀ x : Bk, e'.eval x.1 = some (D.root j x)) ∧
          (∀ x : Bk, ∀ r, lb'.satisfies x.1 r ↔ ∀ j, jlo' = some j → D.root j x < r) := by
        cases lb' with
        | negInf => exact ⟨none, by simp, fun _ h ↦ (by cases h), fun _ _ ↦ by simp⟩
        | finite e c =>
          have hc := hlb'_open e c rfl; subst hc
          rw [mem_fiber_iff, lowerBound_satisfies_finite_iff] at hr₀'
          obtain ⟨l, hel, _⟩ := hr₀'.1
          have heP : e.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff
            ⟨.finite e false, ub'⟩ e.poly).2 (Or.inl ⟨e, false, rfl, rfl⟩))
          obtain ⟨j, _, hj⟩ := heval_root heP hel
          refine ⟨some j, by simp, fun j' hj' ↦ ⟨e, rfl, by injection hj' with h; exact h ▸ hj⟩,
            fun x r ↦ ?_⟩
          rw [lowerBound_satisfies_finite_iff, hj x]
          simp
      have hub'_info : ∃ jhi' : Option (Fin D.count),
          (jhi' = none ↔ ub' = .posInf) ∧
          (∀ j, jhi' = some j →
            ∃ e', ub' = .finite e' false ∧ ∀ x : Bk, e'.eval x.1 = some (D.root j x)) ∧
          (∀ x : Bk, ∀ r, ub'.satisfies x.1 r ↔ ∀ j, jhi' = some j → r < D.root j x) := by
        cases ub' with
        | posInf => exact ⟨none, by simp, fun _ h ↦ (by cases h), fun _ _ ↦ by simp⟩
        | finite e c =>
          have hc := hub'_open e c rfl; subst hc
          rw [mem_fiber_iff, upperBound_satisfies_finite_iff] at hr₀'
          obtain ⟨u, heu, _⟩ := hr₀'.2
          have heP : e.poly ∈ P := hdef' ((SymbolicInterval.mem_definingPolys_iff
            ⟨lb', .finite e false⟩ e.poly).2 (Or.inr ⟨e, false, rfl, rfl⟩))
          obtain ⟨j, _, hj⟩ := heval_root heP heu
          refine ⟨some j, by simp, fun j' hj' ↦ ⟨e, rfl, by injection hj' with h; exact h ▸ hj⟩,
            fun x r ↦ ?_⟩
          rw [upperBound_satisfies_finite_iff, hj x]
          simp
      obtain ⟨jlo', hjlo'_none, hjlo'_some, hlb'_sat⟩ := hlb'_info
      obtain ⟨jhi', hjhi'_none, hjhi'_some, hub'_sat⟩ := hub'_info
      -- Prove the ordering on `jlo, jlo', jhi', jhi` from `I' ⊆ I` and `r₀ ∈ I'`:
      have hlo'_lt_hi' : ∀ a b, jlo' = some a → jhi' = some b → a < b := by
        intro a b ha hb
        have h1 : D.root a x₀ < r₀ := (hlb'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').1 a ha
        have h2 : r₀ < D.root b x₀ := (hub'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').2 b hb
        exact (D.strictMono_root x₀).lt_iff_lt.1 (h1.trans h2)
      have hlo_le_lo' :
          (jlo' = none → jlo = none) ∧ (∀ a b, jlo = some a → jlo' = some b → a ≤ b) := by
        constructor
        · intro hnone
          by_contra hne
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
          have hmem' : Fin.snoc x₀.1 (min (D.root a x₀ - 1) (r₀ - 1)) ∈ extSet Bk ⟨lb', ub'⟩ := by
            rw [mem_extSet_iff, mem_fiber_iff]
            refine ⟨by simp [x₀.2], ?_, ?_⟩
            · rw [Fin.init_snoc, hlb'_sat x₀]; simp [hnone]
            · simp only [Fin.init_snoc, Fin.snoc_last]
              refine (hub'_sat x₀ _).2 fun b hb ↦ ?_
              have hr0b := (hub'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').2 b hb
              linarith [min_le_right (D.root a x₀ - 1) (r₀ - 1)]
          have hmemI := hsub hmem'
          rw [mem_extSet_iff, mem_fiber_iff] at hmemI
          have hlt := (hlb_sat x₀ _).1 (by simpa using hmemI.2.1) a ha
          linarith [min_le_left (D.root a x₀ - 1) (r₀ - 1)]
        · intro a b ha hb
          by_contra hgt
          have hba : b < a := not_le.1 hgt
          have hlt_ba : D.root b x₀ < D.root a x₀ := D.strictMono_root x₀ hba
          have hlt_br : D.root b x₀ < r₀ := (hlb'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').1 b hb
          let t := min ((D.root b x₀ + D.root a x₀) / 2) ((D.root b x₀ + r₀) / 2)
          have hmem' : Fin.snoc x₀.1 t ∈ extSet Bk ⟨lb', ub'⟩ := by
            rw [mem_extSet_iff, mem_fiber_iff]
            refine ⟨by simp [x₀.2], ?_, ?_⟩
            · simp only [Fin.init_snoc, Fin.snoc_last]
              refine (hlb'_sat x₀ t).2 fun b₁ hb₁ ↦ ?_
              rw [hb] at hb₁; injection hb₁ with h; subst h
              exact lt_min (by linarith) (by linarith)
            · simp only [Fin.init_snoc, Fin.snoc_last]
              refine (hub'_sat x₀ t).2 fun c hc ↦ ?_
              have hrc := (hub'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').2 c hc
              exact (min_le_right _ _).trans_lt (by linarith)
          have hmemI := hsub hmem'
          rw [mem_extSet_iff, mem_fiber_iff] at hmemI
          have hlt := (hlb_sat x₀ t).1 (by simpa using hmemI.2.1) a ha
          have hle := min_le_left ((D.root b x₀ + D.root a x₀) / 2) ((D.root b x₀ + r₀) / 2)
          linarith
      have hhi'_le_hi :
          (jhi' = none → jhi = none) ∧ (∀ a b, jhi' = some a → jhi = some b → a ≤ b) := by
        constructor
        · intro hnone
          by_contra hne
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
          have hmem' : Fin.snoc x₀.1 (max (D.root b x₀ + 1) (r₀ + 1)) ∈ extSet Bk ⟨lb', ub'⟩ := by
            rw [mem_extSet_iff, mem_fiber_iff]
            refine ⟨by simp [x₀.2], ?_, ?_⟩
            · simp only [Fin.init_snoc, Fin.snoc_last]
              refine (hlb'_sat x₀ _).2 fun a ha ↦ ?_
              have har := (hlb'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').1 a ha
              linarith [le_max_right (D.root b x₀ + 1) (r₀ + 1)]
            · rw [Fin.init_snoc, hub'_sat x₀]; simp [hnone]
          have hmemI := hsub hmem'
          rw [mem_extSet_iff, mem_fiber_iff] at hmemI
          have hlt := (hub_sat x₀ _).1 (by simpa using hmemI.2.2) b hb
          linarith [le_max_left (D.root b x₀ + 1) (r₀ + 1)]
        · intro a b ha hb
          by_contra hgt
          have hba : b < a := not_le.1 hgt
          have hlt_ba : D.root b x₀ < D.root a x₀ := D.strictMono_root x₀ hba
          have hlt_ra : r₀ < D.root a x₀ := (hub'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').2 a ha
          let t := max ((D.root b x₀ + D.root a x₀) / 2) ((r₀ + D.root a x₀) / 2)
          have hmem' : Fin.snoc x₀.1 t ∈ extSet Bk ⟨lb', ub'⟩ := by
            rw [mem_extSet_iff, mem_fiber_iff]
            refine ⟨by simp [x₀.2], ?_, ?_⟩
            · simp only [Fin.init_snoc, Fin.snoc_last]
              refine (hlb'_sat x₀ t).2 fun c hc ↦ ?_
              have hcr := (hlb'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').1 c hc
              exact (by linarith : D.root c x₀ < (r₀ + D.root a x₀) / 2).trans_le (le_max_right _ _)
            · simp only [Fin.init_snoc, Fin.snoc_last]
              refine (hub'_sat x₀ t).2 fun a₁ ha₁ ↦ ?_
              rw [ha] at ha₁; injection ha₁ with h; subst h
              exact max_lt (by linarith) (by linarith)
          have hmemI := hsub hmem'
          rw [mem_extSet_iff, mem_fiber_iff] at hmemI
          have hlt := (hub_sat x₀ t).1 (by simpa using hmemI.2.2) b hb
          have hle := le_max_left ((D.root b x₀ + D.root a x₀) / 2) ((r₀ + D.root a x₀) / 2)
          linarith
      -- Relate `LowerBound.sameVal` / `UpperBound.sameVal` to `jlo = jlo'` / `jhi = jhi'`:
      have hsame_lo_iff : LowerBound.sameVal x₀.1 lb lb' ↔ jlo = jlo' := by
        cases hjlo : jlo <;> cases hjlo' : jlo'
        · rw [hjlo_none.1 hjlo, hjlo'_none.1 hjlo']; simp [LowerBound.sameVal]
        · obtain ⟨e', hlb', _⟩ := hjlo'_some _ hjlo'
          rw [hjlo_none.1 hjlo, hlb']; simp [LowerBound.sameVal]
        · obtain ⟨e, hlb, _⟩ := hjlo_some _ hjlo
          rw [hlb, hjlo'_none.1 hjlo']; simp [LowerBound.sameVal]
        · rename_i a b
          obtain ⟨e, hlb, he⟩ := hjlo_some a hjlo
          obtain ⟨e', hlb', he'⟩ := hjlo'_some b hjlo'
          rw [hlb, hlb']
          change e.eval x₀.1 = e'.eval x₀.1 ↔ some a = some b
          rw [he x₀, he' x₀, Option.some.injEq, Option.some.injEq]
          exact (D.strictMono_root x₀).injective.eq_iff
      have hsame_hi_iff : UpperBound.sameVal x₀.1 ub ub' ↔ jhi = jhi' := by
        cases hjhi : jhi <;> cases hjhi' : jhi'
        · rw [hjhi_none.1 hjhi, hjhi'_none.1 hjhi']; simp [UpperBound.sameVal]
        · obtain ⟨e', hub', _⟩ := hjhi'_some _ hjhi'
          rw [hjhi_none.1 hjhi, hub']; simp [UpperBound.sameVal]
        · obtain ⟨e, hub, _⟩ := hjhi_some _ hjhi
          rw [hub, hjhi'_none.1 hjhi']; simp [UpperBound.sameVal]
        · rename_i a b
          obtain ⟨e, hub, he⟩ := hjhi_some a hjhi
          obtain ⟨e', hub', he'⟩ := hjhi'_some b hjhi'
          rw [hub, hub']
          change e.eval x₀.1 = e'.eval x₀.1 ↔ some a = some b
          rw [he x₀, he' x₀, Option.some.injEq, Option.some.injEq]
          exact (D.strictMono_root x₀).injective.eq_iff
      -- Decompose `splitInterval` into lower and upper lists via `splitIntervalLo`/`Hi`:
      set loPieces : List (SymbolicInterval k) := splitIntervalLo x₀.1 ⟨lb, ub⟩ ⟨lb', ub'⟩
      set hiPieces : List (SymbolicInterval k) := splitIntervalHi x₀.1 ⟨lb, ub⟩ ⟨lb', ub'⟩
      have hsplit_eq : splitInterval x₀.1 ⟨lb, ub⟩ ⟨lb', ub'⟩ = loPieces ++ hiPieces := rfl
      rw [hsplit_eq]
      -- Lower pieces characterization:
      have hlo_spec :
          (∀ J ∈ loPieces,
            (J.isSection ∨ J.isOpenSector = true) ∧ (J.fiber x₀.1).Nonempty ∧
            extSet Bk J ⊆ extSet Bk ⟨lb, ub⟩ ∧
            ∀ y ∈ extSet Bk J, ∃ b, jlo' = some b ∧
              ∀ hyB : Fin.init y ∈ Bk, y (Fin.last k) ≤ D.root b ⟨Fin.init y, hyB⟩) ∧
          loPieces.Pairwise (fun A B ↦ Disjoint (extSet Bk A) (extSet Bk B)) ∧
          ∀ y : Fin (k + 1) → ℝ, ∀ hyB : Fin.init y ∈ Bk,
            (y ∈ ⋃ J ∈ loPieces, extSet Bk J) ↔
              (∀ a, jlo = some a → D.root a ⟨Fin.init y, hyB⟩ < y (Fin.last k)) ∧
              (∃ b, jlo' = some b ∧ y (Fin.last k) ≤ D.root b ⟨Fin.init y, hyB⟩) := by
        by_cases hsame : jlo = jlo'
        · have hlo_nil : loPieces = [] := by
            simp only [loPieces, splitIntervalLo, hsame_lo_iff.2 hsame, ↓reduceIte]
          rw [hlo_nil]
          refine ⟨fun _ h ↦ (by cases h), List.Pairwise.nil, fun y hyB ↦ ?_⟩
          simp only [List.not_mem_nil, iUnion_false, iUnion_empty, mem_empty_iff_false, false_iff,
            not_and, not_exists]
          intro h1 b hb hle
          have hlt := h1 b (hsame.trans hb)
          linarith
        · cases hjlo' : jlo' with
          | none => exact (hsame ((hlo_le_lo'.1 hjlo').trans hjlo'.symm)).elim
          | some b =>
            obtain ⟨e', hlb'_eq, he'⟩ := hjlo'_some b hjlo'
            have hlo_lt_b : ∀ a, jlo = some a → a < b := fun a ha ↦
              lt_of_le_of_ne (hlo_le_lo'.2 a b ha hjlo') fun hab ↦
                hsame (ha.trans (hab ▸ hjlo'.symm))
            have hnot_same : ¬ LowerBound.sameVal x₀.1 lb lb' := fun h ↦ hsame (hsame_lo_iff.1 h)
            have hlo_eq :
                loPieces = [⟨lb, .finite e' false⟩, SymbolicInterval.sectionInterval e'] := by
              have hns : ¬ LowerBound.sameVal x₀.1 lb (.finite e' false) := hlb'_eq ▸ hnot_same
              have hop : ({ lower := .finite e' false, upper := ub' } :
                  SymbolicInterval k).isOpenSector = true := hlb'_eq ▸ hI'open_b
              unfold loPieces splitIntervalLo
              rw [hlb'_eq]
              simp only [hns, hop, ↓reduceIte]
            rw [hlo_eq]
            set G : SymbolicInterval k := ⟨lb, .finite e' false⟩
            set S : SymbolicInterval k := SymbolicInterval.sectionInterval e'
            have hG_open : G.isOpenSector = true := by
              simp only [SymbolicInterval.isOpenSector_eq, G, Bool.not_false, Bool.and_true]
              cases lb with
              | negInf => rfl
              | finite e c => simp [hlb_open e c rfl]
            have hG_ne : (G.fiber x₀.1).Nonempty := by
              cases hjlo : jlo with
              | none =>
                refine ⟨D.root b x₀ - 1, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
                · dsimp only [G]; rw [hjlo_none.1 hjlo]; simp
                · rw [upperBound_satisfies_finite_iff, he' x₀]; exact ⟨_, rfl, by simp⟩
              | some a =>
                have hlt : D.root a x₀ < D.root b x₀ := D.strictMono_root x₀ (hlo_lt_b a hjlo)
                refine ⟨(D.root a x₀ + D.root b x₀) / 2, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
                · exact (hlb_sat x₀ _).2 fun a₁ ha₁ ↦ by
                    rw [hjlo] at ha₁; injection ha₁ with h; subst h; linarith
                · rw [upperBound_satisfies_finite_iff, he' x₀]; exact ⟨_, rfl, by simp; linarith⟩
            have hS_ne : (S.fiber x₀.1).Nonempty := by
              refine ⟨D.root b x₀, (mem_fiber_iff _ _ _).2 ?_⟩
              simp [S, lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, he' x₀]
            have hG_iff (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
                y ∈ extSet Bk G ↔
                  (∀ a, jlo = some a → D.root a ⟨Fin.init y, hyB⟩ < y (Fin.last k)) ∧
                  y (Fin.last k) < D.root b ⟨Fin.init y, hyB⟩ := by
              rw [mem_extSet_iff, mem_fiber_iff]
              simp [hyB, G, hlb_sat ⟨Fin.init y, hyB⟩, upperBound_satisfies_finite_iff,
                he' ⟨Fin.init y, hyB⟩]
            have hS_iff (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
                y ∈ extSet Bk S ↔ y (Fin.last k) = D.root b ⟨Fin.init y, hyB⟩ := by
              rw [mem_extSet_iff, mem_fiber_iff]
              simp only [hyB, true_and, S, SymbolicInterval.sectionInterval_lower,
                SymbolicInterval.sectionInterval_upper, lowerBound_satisfies_finite_iff,
                upperBound_satisfies_finite_iff, ↓reduceIte, he' ⟨Fin.init y, hyB⟩,
                Option.some.injEq, exists_eq_left']
              exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
            have hb_lt_hi : ∀ c, jhi = some c → b < c := by
              intro c hc
              have hbr := (hlb'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').1 b hjlo'
              have hrc : r₀ < D.root c x₀ := (hub_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀).2 c hc
              exact (D.strictMono_root x₀).lt_iff_lt.1 (hbr.trans hrc)
            have hG_sub : extSet Bk G ⊆ extSet Bk ⟨lb, ub⟩ := by
              intro y hy
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
              obtain ⟨h1, h2⟩ := (hG_iff y hyB).1 hy
              exact (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
                ⟨(hlb_sat ⟨Fin.init y, hyB⟩ _).2 h1,
                 (hub_sat ⟨Fin.init y, hyB⟩ _).2 fun c hc ↦
                   h2.trans (D.strictMono_root ⟨Fin.init y, hyB⟩ (hb_lt_hi c hc))⟩⟩
            have hS_sub : extSet Bk S ⊆ extSet Bk ⟨lb, ub⟩ := by
              intro y hy
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
              have h1 := (hS_iff y hyB).1 hy
              exact (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
                ⟨(hlb_sat ⟨Fin.init y, hyB⟩ _).2 fun a ha ↦
                   h1.symm ▸ D.strictMono_root ⟨Fin.init y, hyB⟩ (hlo_lt_b a ha),
                 (hub_sat ⟨Fin.init y, hyB⟩ _).2 fun c hc ↦
                   h1.symm ▸ D.strictMono_root ⟨Fin.init y, hyB⟩ (hb_lt_hi c hc)⟩⟩
            refine ⟨?_, ?_, ?_⟩
            · intro J hJ
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
              rcases hJ with rfl | rfl
              · exact ⟨Or.inr hG_open, hG_ne, hG_sub, fun y hy ↦
                  ⟨b, rfl, fun hyB ↦ le_of_lt ((hG_iff y hyB).1 hy).2⟩⟩
              · exact ⟨Or.inl ⟨e', rfl⟩, hS_ne, hS_sub, fun y hy ↦
                  ⟨b, rfl, fun hyB ↦ le_of_eq ((hS_iff y hyB).1 hy)⟩⟩
            · refine List.pairwise_pair.2 (disjoint_left.2 fun y h1 h2 ↦ ?_)
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 h1).1
              linarith [((hG_iff y hyB).1 h1).2, (hS_iff y hyB).1 h2]
            · intro y hyB
              simp only [mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
              constructor
              · rintro ⟨J, rfl | rfl, hyJ⟩
                · obtain ⟨h1, h2⟩ := (hG_iff y hyB).1 hyJ
                  exact ⟨h1, b, rfl, le_of_lt h2⟩
                · have h1 := (hS_iff y hyB).1 hyJ
                  exact ⟨fun a ha ↦ h1.symm ▸ D.strictMono_root ⟨Fin.init y, hyB⟩ (hlo_lt_b a ha),
                    b, rfl, le_of_eq h1⟩
              · rintro ⟨h1, b', hb', hle⟩
                injection hb' with hb_eq; subst hb_eq
                rcases lt_or_eq_of_le hle with hlt | heq
                · exact ⟨G, Or.inl rfl, (hG_iff y hyB).2 ⟨h1, hlt⟩⟩
                · exact ⟨S, Or.inr rfl, (hS_iff y hyB).2 heq⟩
      -- Upper pieces characterization (exact dual of `hlo_spec`):
      have hhi_spec :
          (∀ J ∈ hiPieces,
            (J.isSection ∨ J.isOpenSector = true) ∧ (J.fiber x₀.1).Nonempty ∧
            extSet Bk J ⊆ extSet Bk ⟨lb, ub⟩ ∧
            ∀ y ∈ extSet Bk J, ∃ b, jhi' = some b ∧
              ∀ hyB : Fin.init y ∈ Bk, D.root b ⟨Fin.init y, hyB⟩ ≤ y (Fin.last k)) ∧
          hiPieces.Pairwise (fun A B ↦ Disjoint (extSet Bk A) (extSet Bk B)) ∧
          ∀ y : Fin (k + 1) → ℝ, ∀ hyB : Fin.init y ∈ Bk,
            (y ∈ ⋃ J ∈ hiPieces, extSet Bk J) ↔
              (∀ c, jhi = some c → y (Fin.last k) < D.root c ⟨Fin.init y, hyB⟩) ∧
              (∃ b, jhi' = some b ∧ D.root b ⟨Fin.init y, hyB⟩ ≤ y (Fin.last k)) := by
        by_cases hsame : jhi = jhi'
        · have hhi_nil : hiPieces = [] := by
            simp only [hiPieces, splitIntervalHi, hsame_hi_iff.2 hsame, ↓reduceIte]
          rw [hhi_nil]
          refine ⟨fun _ h ↦ (by cases h), List.Pairwise.nil, fun y hyB ↦ ?_⟩
          simp only [List.not_mem_nil, iUnion_false, iUnion_empty, mem_empty_iff_false, false_iff,
            not_and, not_exists]
          intro h1 b hb hle
          have hlt := h1 b (hsame.trans hb)
          linarith
        · cases hjhi' : jhi' with
          | none => exact (hsame ((hhi'_le_hi.1 hjhi').trans hjhi'.symm)).elim
          | some b =>
            obtain ⟨e', hub'_eq, he'⟩ := hjhi'_some b hjhi'
            have hb_lt_hi : ∀ c, jhi = some c → b < c := fun c hc ↦
              lt_of_le_of_ne (hhi'_le_hi.2 b c hjhi' hc) fun hbc ↦
                hsame (hc.trans (hbc ▸ hjhi'.symm))
            have hnot_same : ¬ UpperBound.sameVal x₀.1 ub ub' := fun h ↦ hsame (hsame_hi_iff.1 h)
            have hhi_eq :
                hiPieces = [SymbolicInterval.sectionInterval e', ⟨.finite e' false, ub⟩] := by
              have hns : ¬ UpperBound.sameVal x₀.1 ub (.finite e' false) := hub'_eq ▸ hnot_same
              have hop : ({ lower := lb', upper := .finite e' false } :
                  SymbolicInterval k).isOpenSector = true := hub'_eq ▸ hI'open_b
              unfold hiPieces splitIntervalHi
              rw [hub'_eq]
              simp only [hns, hop, ↓reduceIte]
            rw [hhi_eq]
            set S : SymbolicInterval k := SymbolicInterval.sectionInterval e'
            set G : SymbolicInterval k := ⟨.finite e' false, ub⟩
            have hG_open : G.isOpenSector = true := by
              simp only [SymbolicInterval.isOpenSector_eq, G, Bool.not_false, Bool.true_and]
              cases ub with
              | posInf => rfl
              | finite e c => simp [hub_open e c rfl]
            have hG_ne : (G.fiber x₀.1).Nonempty := by
              cases hjhi : jhi with
              | none =>
                refine ⟨D.root b x₀ + 1, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
                · rw [lowerBound_satisfies_finite_iff, he' x₀]; exact ⟨_, rfl, by simp⟩
                · dsimp only [G]; rw [hjhi_none.1 hjhi]; simp
              | some c =>
                have hlt : D.root b x₀ < D.root c x₀ := D.strictMono_root x₀ (hb_lt_hi c hjhi)
                refine ⟨(D.root b x₀ + D.root c x₀) / 2, (mem_fiber_iff _ _ _).2 ⟨?_, ?_⟩⟩
                · rw [lowerBound_satisfies_finite_iff, he' x₀]; exact ⟨_, rfl, by simp; linarith⟩
                · exact (hub_sat x₀ _).2 fun c₁ hc₁ ↦ by
                    rw [hjhi] at hc₁; injection hc₁ with h; subst h; linarith
            have hS_ne : (S.fiber x₀.1).Nonempty := by
              refine ⟨D.root b x₀, (mem_fiber_iff _ _ _).2 ?_⟩
              simp [S, lowerBound_satisfies_finite_iff, upperBound_satisfies_finite_iff, he' x₀]
            have hG_iff (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
                y ∈ extSet Bk G ↔
                  D.root b ⟨Fin.init y, hyB⟩ < y (Fin.last k) ∧
                  (∀ c, jhi = some c → y (Fin.last k) < D.root c ⟨Fin.init y, hyB⟩) := by
              rw [mem_extSet_iff, mem_fiber_iff]
              simp [hyB, G, hub_sat ⟨Fin.init y, hyB⟩, lowerBound_satisfies_finite_iff,
                he' ⟨Fin.init y, hyB⟩]
            have hS_iff (y : Fin (k + 1) → ℝ) (hyB : Fin.init y ∈ Bk) :
                y ∈ extSet Bk S ↔ y (Fin.last k) = D.root b ⟨Fin.init y, hyB⟩ := by
              rw [mem_extSet_iff, mem_fiber_iff]
              simp only [hyB, true_and, S, SymbolicInterval.sectionInterval_lower,
                SymbolicInterval.sectionInterval_upper, lowerBound_satisfies_finite_iff,
                upperBound_satisfies_finite_iff, ↓reduceIte, he' ⟨Fin.init y, hyB⟩,
                Option.some.injEq, exists_eq_left']
              exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
            have hlo_lt_b : ∀ a, jlo = some a → a < b := by
              intro a ha
              have har : D.root a x₀ < r₀ := (hlb_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀).1 a ha
              have hrb := (hub'_sat x₀ r₀).1 ((mem_fiber_iff _ _ _).1 hr₀').2 b hjhi'
              exact (D.strictMono_root x₀).lt_iff_lt.1 (har.trans hrb)
            have hG_sub : extSet Bk G ⊆ extSet Bk ⟨lb, ub⟩ := by
              intro y hy
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
              obtain ⟨h1, h2⟩ := (hG_iff y hyB).1 hy
              exact (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
                ⟨(hlb_sat ⟨Fin.init y, hyB⟩ _).2 fun a ha ↦
                   (D.strictMono_root ⟨Fin.init y, hyB⟩ (hlo_lt_b a ha)).trans h1,
                 (hub_sat ⟨Fin.init y, hyB⟩ _).2 h2⟩⟩
            have hS_sub : extSet Bk S ⊆ extSet Bk ⟨lb, ub⟩ := by
              intro y hy
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
              have h1 := (hS_iff y hyB).1 hy
              exact (mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
                ⟨(hlb_sat ⟨Fin.init y, hyB⟩ _).2 fun a ha ↦
                   h1.symm ▸ D.strictMono_root ⟨Fin.init y, hyB⟩ (hlo_lt_b a ha),
                 (hub_sat ⟨Fin.init y, hyB⟩ _).2 fun c hc ↦
                   h1.symm ▸ D.strictMono_root ⟨Fin.init y, hyB⟩ (hb_lt_hi c hc)⟩⟩
            refine ⟨?_, ?_, ?_⟩
            · intro J hJ
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
              rcases hJ with rfl | rfl
              · exact ⟨Or.inl ⟨e', rfl⟩, hS_ne, hS_sub, fun y hy ↦
                  ⟨b, rfl, fun hyB ↦ le_of_eq ((hS_iff y hyB).1 hy).symm⟩⟩
              · exact ⟨Or.inr hG_open, hG_ne, hG_sub, fun y hy ↦
                  ⟨b, rfl, fun hyB ↦ le_of_lt ((hG_iff y hyB).1 hy).1⟩⟩
            · refine List.pairwise_pair.2 (disjoint_left.2 fun y h1 h2 ↦ ?_)
              have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 h1).1
              linarith [(hS_iff y hyB).1 h1, ((hG_iff y hyB).1 h2).1]
            · intro y hyB
              simp only [mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
              constructor
              · rintro ⟨J, rfl | rfl, hyJ⟩
                · have h1 := (hS_iff y hyB).1 hyJ
                  exact ⟨fun c hc ↦ h1.symm ▸ D.strictMono_root ⟨Fin.init y, hyB⟩ (hb_lt_hi c hc),
                    b, rfl, le_of_eq h1.symm⟩
                · obtain ⟨h1, h2⟩ := (hG_iff y hyB).1 hyJ
                  exact ⟨h2, b, rfl, le_of_lt h1⟩
              · rintro ⟨h1, b', hb', hle⟩
                injection hb' with hb_eq; subst hb_eq
                rcases lt_or_eq_of_le hle with hlt | heq
                · exact ⟨G, Or.inr rfl, (hG_iff y hyB).2 ⟨hlt, h1⟩⟩
                · exact ⟨S, Or.inl rfl, (hS_iff y hyB).2 heq.symm⟩
      -- Assemble all 3 conclusions for Subcase 2b!
      refine ⟨?_, ?_, ?_⟩
      · intro J hJ
        have hJd := hdef_piece J (by rw [hsplit_eq]; exact hJ)
        rw [List.mem_append] at hJ
        rcases hJ with hJlo | hJhi
        · obtain ⟨hJk, hJne, hJsub, _⟩ := hlo_spec.1 J hJlo
          obtain ⟨hp, hs⟩ := hmk_piece J hJd hJk hJne
          exact ⟨hJk, hJne, hp, hs, hJsub⟩
        · obtain ⟨hJk, hJne, hJsub, _⟩ := hhi_spec.1 J hJhi
          obtain ⟨hp, hs⟩ := hmk_piece J hJd hJk hJne
          exact ⟨hJk, hJne, hp, hs, hJsub⟩
      · rw [List.pairwise_cons, List.pairwise_append]
        refine ⟨?_, hlo_spec.2.1, hhi_spec.2.1, ?_⟩
        · intro J hJ
          rw [List.mem_append] at hJ
          rcases hJ with hJlo | hJhi
          · refine disjoint_left.2 fun y hy' hyJ ↦ ?_
            have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy').1
            obtain ⟨b, hb, hle⟩ := (hlo_spec.1 J hJlo).2.2.2 y hyJ
            have hlt := (hlb'_sat ⟨Fin.init y, hyB⟩ _).1
              ((mem_fiber_iff _ _ _).1 ((mem_extSet_iff _ _ _).1 hy').2).1 b hb
            linarith [hle hyB]
          · refine disjoint_left.2 fun y hy' hyJ ↦ ?_
            have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy').1
            obtain ⟨b, hb, hle⟩ := (hhi_spec.1 J hJhi).2.2.2 y hyJ
            have hlt := (hub'_sat ⟨Fin.init y, hyB⟩ _).1
              ((mem_fiber_iff _ _ _).1 ((mem_extSet_iff _ _ _).1 hy').2).2 b hb
            linarith [hle hyB]
        · intro A hA B hB
          refine disjoint_left.2 fun y hyA hyB' ↦ ?_
          have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hyA).1
          obtain ⟨a, ha, hlea⟩ := (hlo_spec.1 A hA).2.2.2 y hyA
          obtain ⟨b, hb, hleb⟩ := (hhi_spec.1 B hB).2.2.2 y hyB'
          have hab : D.root a ⟨Fin.init y, hyB⟩ < D.root b ⟨Fin.init y, hyB⟩ :=
            D.strictMono_root ⟨Fin.init y, hyB⟩ (hlo'_lt_hi' a b ha hb)
          linarith [hlea hyB, hleb hyB]
      · ext y
        simp only [mem_union, mem_iUnion, List.mem_append, exists_prop]
        constructor
        · intro hy
          have hyB : Fin.init y ∈ Bk := ((mem_extSet_iff _ _ _).1 hy).1
          have hfib := (mem_fiber_iff _ _ _).1 ((mem_extSet_iff _ _ _).1 hy).2
          have h1 := (hlb_sat ⟨Fin.init y, hyB⟩ _).1 hfib.1
          have h2 := (hub_sat ⟨Fin.init y, hyB⟩ _).1 hfib.2
          by_cases hlo_sat' : ∀ b, jlo' = some b → D.root b ⟨Fin.init y, hyB⟩ < y (Fin.last k)
          · by_cases hhi_sat' : ∀ b, jhi' = some b → y (Fin.last k) < D.root b ⟨Fin.init y, hyB⟩
            · exact Or.inl ((mem_extSet_iff _ _ _).2 ⟨hyB, (mem_fiber_iff _ _ _).2
                ⟨(hlb'_sat ⟨Fin.init y, hyB⟩ _).2 hlo_sat',
                 (hub'_sat ⟨Fin.init y, hyB⟩ _).2 hhi_sat'⟩⟩)
            · push Not at hhi_sat'
              obtain ⟨b, hb, hle⟩ := hhi_sat'
              have hmem := (hhi_spec.2.2 y hyB).2 ⟨h2, b, hb, hle⟩
              obtain ⟨J, hJ, hyJ⟩ := mem_iUnion₂.1 hmem
              exact Or.inr ⟨J, Or.inr hJ, hyJ⟩
          · push Not at hlo_sat'
            obtain ⟨b, hb, hle⟩ := hlo_sat'
            have hmem := (hlo_spec.2.2 y hyB).2 ⟨h1, b, hb, hle⟩
            obtain ⟨J, hJ, hyJ⟩ := mem_iUnion₂.1 hmem
            exact Or.inr ⟨J, Or.inl hJ, hyJ⟩
        · rintro (hy | ⟨J, hJlo | hJhi, hy⟩)
          · exact hsub hy
          · exact (hlo_spec.1 J hJlo).2.2.1 hy
          · exact (hhi_spec.1 J hJhi).2.2.1 hy

/-! ### Box splitting `splitBox` (Algorithm 5, lines 832–847) -/

/-- **Box splitting (Algorithm 5, lines 832–847, `main.tex:832-847`)**: given `box` and subbox
`box'` over `base ≤ top` and sample `r ∈ ℝ^{top}`, recursively emits the list `Q` of unexplored
subboxes partitioning `box \ box'`:
- for `box = .nil`: `[]`,
- for `box = .snoc init last`, `box' = .snoc init' last'`:
  `(splitBox (Fin.init r) init init').map (·.snoc last)` appended with
  `(splitInterval (Fin.init r) last last').map (init'.snoc ·)`. -/
noncomputable def splitBox :
    {base top : ℕ} → (Fin top → ℝ) → SymbolicBox base top → SymbolicBox base top →
    List (SymbolicBox base top)
  | _, _, _, .nil, .nil => []
  | _, _, r, .snoc init last, .snoc init' last' =>
      (splitBox (Fin.init r) init init').map (fun q ↦ SymbolicBox.snoc q last) ++
      (splitInterval (Fin.init r) last last').map (fun J ↦ SymbolicBox.snoc init' J)
  | _ + 1, _, _, .nil, .snoc init' _ => (Nat.not_succ_le_self _ init'.le_top).elim
  | _ + 1, _, _, .snoc init _, .nil => (Nat.not_succ_le_self _ init.le_top).elim

/-- Splitting an empty box produces the empty list. -/
@[simp]
theorem splitBox_nil {base : ℕ} (r : Fin base → ℝ) :
    splitBox r (.nil : SymbolicBox base base) .nil = [] := by
  cases base <;> rfl

/-- Splitting `init.snoc last` by `init'.snoc last'`. -/
theorem splitBox_snoc {base k : ℕ} (r : Fin (k + 1) → ℝ)
    (init init' : SymbolicBox base k) (last last' : SymbolicInterval k) :
    splitBox r (init.snoc last) (init'.snoc last') =
      (splitBox (Fin.init r) init init').map (fun q ↦ SymbolicBox.snoc q last) ++
      (splitInterval (Fin.init r) last last').map (fun J ↦ SymbolicBox.snoc init' J) := by
  rfl

/-- Every subbox emitted by `splitBox` inherits tower adaptation `AdaptedTo T`. -/
theorem splitBox_adaptedTo {top : ℕ} (T : PolyTower top) :
    ∀ {base m : ℕ} (hm : m ≤ top) (r : Fin m → ℝ) (box box' : SymbolicBox base m),
      box.AdaptedTo T hm → box'.AdaptedTo T hm →
      ∀ q ∈ splitBox r box box', q.AdaptedTo T hm
  | _, _, _, _, .nil, .nil, _, _, _, hq => by rw [splitBox_nil] at hq; cases hq
  | _ + 1, _, _, _, .nil, .snoc init' _, _, _, _, _ => (Nat.not_succ_le_self _ init'.le_top).elim
  | _ + 1, _, _, _, .snoc init _, .nil, _, _, _, _ => (Nat.not_succ_le_self _ init.le_top).elim
  | _, _, hm, r, .snoc init last, .snoc init' last', hbox, hbox', q, hq => by
      rw [SymbolicBox.adaptedTo_snoc_iff] at hbox hbox'
      rw [splitBox_snoc, List.mem_append, List.mem_map, List.mem_map] at hq
      rcases hq with ⟨q₀, hq₀, rfl⟩ | ⟨J, hJ, rfl⟩
      · exact (SymbolicBox.adaptedTo_snoc_iff T hm q₀ last).2
          ⟨splitBox_adaptedTo T (Nat.le_of_succ_le hm) (Fin.init r) init init'
            hbox.1 hbox'.1 q₀ hq₀, hbox.2⟩
      · exact (SymbolicBox.adaptedTo_snoc_iff T hm init' J).2
          ⟨hbox'.1, (splitInterval_definingPolys_subset (Fin.init r) last last' J hJ).trans
            (Finset.union_subset hbox.2 hbox'.2)⟩

/-- **Partition & Cylindricity Theorem for Algorithm 5 splitting (`splitBox_spec`)**:
for any `box : SymbolicBox base top`, `P : Finset (MvPolynomial (Fin top) ℚ)`, sample `r`, and
connected base cell `B ⊆ maxSignInvariantCell P_base (projPrefix base h r)` containing
`projPrefix base h r` with `box.ValidOver B` and `r ∈ box.boxSet B`, let
`(box', P_base) := constructCellInBox box P r` and `Q := splitBox r box box'`. Then:
1. Every `q ∈ Q` is `ValidOver B` (hence nonempty connected, locally cylindrical above `base`, and
   projecting onto `B`) with `q.boxSet B ⊆ box.boxSet B`;
2. The list `box' :: Q` has pairwise disjoint `boxSet B`s;
3. The collection `M := {C | ∃ q ∈ box' :: Q, q.boxSet B = C}` is a **cylindrical decomposition**
   of `box.boxSet B` (`IsCylindricalOver (box.boxSet B) M`)! -/
theorem splitBox_spec {base : ℕ} :
    ∀ {top : ℕ} (box : SymbolicBox base top) (P : Finset (MvPolynomial (Fin top) ℚ))
      (r : Fin top → ℝ) {B : Set (Fin base → ℝ)},
      IsCell B → projPrefix base box.le_top r ∈ B → box.ValidOver B → r ∈ box.boxSet B →
      B ⊆ maxSignInvariantCell (constructCellInBox box P r).2 (projPrefix base box.le_top r) →
      let box' := (constructCellInBox box P r).1
      let Q := splitBox r box box'
      (∀ q ∈ Q, q.ValidOver B ∧ q.boxSet B ⊆ box.boxSet B) ∧
      (box' :: Q).Pairwise (fun a b ↦ Disjoint (a.boxSet B) (b.boxSet B)) ∧
      IsCylindricalOver (box.boxSet B) {C | ∃ q ∈ box' :: Q, q.boxSet B = C}
  | _, .nil, P, r, B, hBcell, _, _, _, _ => by
      dsimp only
      rw [constructCellInBox_nil, splitBox_nil]
      refine ⟨fun _ h ↦ (by cases h), by simp, ?_⟩
      have hM : ({C | ∃ q ∈ ([SymbolicBox.nil] : List (SymbolicBox base base)),
          q.boxSet B = C} : Set (Set (Fin base → ℝ))) = {B} := by
        ext C; simp [eq_comm]
      rw [SymbolicBox.boxSet_nil, hM]
      exact isCylindricalOver_singleton hBcell
  | _, .snoc (k := k) init last, P, r, B, hBcell, hrB, hv_box, hr_box, hBsub => by
      dsimp only
      rw [constructCellInBox_snoc] at hBsub ⊢
      dsimp only at hBsub ⊢
      set P_cur := P ∪ last.definingPolys
      set I' := chooseInterval P_cur r
      set res := constructCellInBox init (collinsCellProjection P_cur) (Fin.init r)
      set init' := res.1
      set Q_init := splitBox (Fin.init r) init init'
      set J_list := splitInterval (Fin.init r) last I'
      set Q : List (SymbolicBox base (k + 1)) :=
        Q_init.map (fun q ↦ SymbolicBox.snoc q last) ++
        J_list.map (fun J ↦ SymbolicBox.snoc init' J)
      have hQ_eq : splitBox r (init.snoc last) (init'.snoc I') = Q := rfl
      rw [hQ_eq]
      rw [SymbolicBox.boxSet_snoc] at hr_box
      have hproj_r : projPrefix base init.le_top (Fin.init r) =
          projPrefix base (Nat.le_succ_of_le init.le_top) r := by
        rw [← projPrefix_eq_init, projPrefix_comp]
      have hr_init : Fin.init r ∈ init.boxSet B := ((mem_extSet_iff _ _ r).1 hr_box).1
      -- Apply IH to `init`:
      obtain ⟨hQ_init, hPw_init, hCyl_init⟩ :=
        splitBox_spec init (collinsCellProjection P_cur) (Fin.init r) hBcell
          (hproj_r.symm ▸ hrB) hv_box.1 hr_init (hproj_r.symm ▸ hBsub)
      -- Get delineation `D` of `P_cur` over `Bk := init'.boxSet B`:
      obtain ⟨hr_k, hsub_init', hsub_proj_k, _, hcell_k, _, _⟩ :=
        constructCellInBox_spec init (collinsCellProjection P_cur) (Fin.init r) hBcell
          (hproj_r.symm ▸ hrB) hr_init (hproj_r.symm ▸ hBsub)
      have hv_init' : init'.ValidOver B :=
        constructCellInBox_validOver init (collinsCellProjection P_cur) (Fin.init r) hBcell
          (hproj_r.symm ▸ hrB) hr_init (hproj_r.symm ▸ hBsub)
      set Bk := init'.boxSet B
      have hsign_k : ∀ q ∈ collinsCellProjection P_cur, SignInvariantPoly q Bk := by
        intro q hq
        refine TauCeti.signInvariant_def.2 fun x₁ hx₁ x₂ hx₂ ↦ ?_
        have h1 := maxSignInvariantCell_subset_signEqSet _ (Fin.init r) (hsub_proj_k hx₁) q hq
        have h2 := maxSignInvariantCell_subset_signEqSet _ (Fin.init r) (hsub_proj_k hx₂) q hq
        exact h1.trans h2.symm
      obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsCellProjection
        hcell_k.isPreconnected hsign_k
      have hr_Bk_last : r ∈ extSet Bk last :=
        (mem_extSet_iff Bk last r).2 ⟨hr_k, ((mem_extSet_iff _ last r).1 hr_box).2⟩
      have hsub_I'_last : extSet Bk I' ⊆ extSet Bk last :=
        delineation_extSet_chooseInterval_subset D Finset.subset_union_right hr_Bk_last
      obtain ⟨hJ_spec, hJ_pw, hJ_union⟩ := splitInterval_spec D
        Finset.subset_union_right
        ((chooseInterval_definingPolys_subset P_cur r).trans Subset.rfl)
        hv_box.2.2.2
        (chooseInterval_isSection_or_isOpenSector P_cur r)
        (x₀ := ⟨Fin.init r, hr_k⟩)
        (mem_chooseInterval_fiber_self P_cur r)
        hsub_I'_last
      -- Part 1: every `q ∈ Q` is `ValidOver B` and `q.boxSet B ⊆ (init.snoc last).boxSet B`.
      have hPart1 : ∀ q ∈ Q, q.ValidOver B ∧ q.boxSet B ⊆ (init.snoc last).boxSet B := by
        intro q hq
        rw [List.mem_append, List.mem_map, List.mem_map] at hq
        rcases hq with ⟨q₀, hq₀, rfl⟩ | ⟨J, hJ, rfl⟩
        · obtain ⟨hv_q₀, hsub_q₀⟩ := hQ_init q₀ hq₀
          have hEq := extSet_restrict_eq hsub_q₀ last
          obtain ⟨hproj', _, hss'⟩ :=
            hv_box.2.2.1.restrict (hv_box.2.1.symm ▸ hsub_q₀) hv_q₀.props.1
          rw [← hEq] at hproj' hss'
          refine ⟨⟨hv_q₀, hproj', hss', hv_box.2.2.2⟩, ?_⟩
          simp only [SymbolicBox.boxSet_snoc]
          rw [hEq]
          exact inter_subset_left
        · obtain ⟨hJk, _, hJproj, hJss, hJsub⟩ := hJ_spec J hJ
          refine ⟨⟨hv_init', hJproj, hJss, hJk⟩, ?_⟩
          simp only [SymbolicBox.boxSet_snoc]
          exact hJsub.trans fun y hy ↦ (mem_extSet_iff _ last y).2
            ⟨hsub_init' ((mem_extSet_iff Bk last y).1 hy).1,
             ((mem_extSet_iff Bk last y).1 hy).2⟩
      -- Also `init'.snoc I'` is `ValidOver B`:
      have hv_center : (init'.snoc I').ValidOver B := by
        have h := constructCellInBox_validOver (init.snoc last) P r hBcell hrB
          ((SymbolicBox.boxSet_snoc B init last).symm ▸ hr_box)
          (by rw [constructCellInBox_snoc]; exact hBsub)
        rw [constructCellInBox_snoc] at h
        exact h
      -- Part 2: pairwise disjointness on `(init'.snoc I') :: Q`.
      have hDisj_init (a b : SymbolicBox base k) (hd : Disjoint (a.boxSet B) (b.boxSet B))
          (I₁ I₂ : SymbolicInterval k) :
          Disjoint ((a.snoc I₁).boxSet B) ((b.snoc I₂).boxSet B) := by
        simp only [SymbolicBox.boxSet_snoc]
        refine disjoint_left.2 fun y h1 h2 ↦
          disjoint_left.1 hd ((mem_extSet_iff _ _ y).1 h1).1 ((mem_extSet_iff _ _ y).1 h2).1
      have hPart2 : ((init'.snoc I') :: Q).Pairwise
          (fun a b ↦ Disjoint (a.boxSet B) (b.boxSet B)) := by
        have hPw_init' := List.pairwise_cons.1 hPw_init
        have hJ_pw' := List.pairwise_cons.1 hJ_pw
        rw [List.pairwise_cons, List.pairwise_append]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro q hq
          rw [List.mem_append, List.mem_map, List.mem_map] at hq
          rcases hq with ⟨q₀, hq₀, rfl⟩ | ⟨J, hJ, rfl⟩
          · exact hDisj_init init' q₀ (hPw_init'.1 q₀ hq₀) I' last
          · simp only [SymbolicBox.boxSet_snoc]
            exact hJ_pw'.1 J hJ
        · rw [List.pairwise_map]
          exact hPw_init'.2.imp fun hd ↦ hDisj_init _ _ hd last last
        · rw [List.pairwise_map]
          exact hJ_pw'.2.imp fun hd ↦ by simpa only [SymbolicBox.boxSet_snoc] using hd
        · intro a ha b hb
          rw [List.mem_map] at ha hb
          obtain ⟨q₀, hq₀, rfl⟩ := ha
          obtain ⟨J, _, rfl⟩ := hb
          exact hDisj_init q₀ init' (hPw_init'.1 q₀ hq₀).symm last J
      -- Part 3: `IsCylindricalOver`!
      set M : Set (Set (Fin (k + 1) → ℝ)) :=
        {C | ∃ q ∈ (init'.snoc I') :: Q, q.boxSet B = C}
      have hDecomp : IsDecompositionOf ((init.snoc last).boxSet B) M := by
        refine isDecompositionOf_iff.2 ⟨?_, ?_, ?_, ?_⟩
        · have hfin : (Set.image (fun q : SymbolicBox base (k + 1) ↦ q.boxSet B)
              {q | q ∈ (init'.snoc I') :: Q}).Finite :=
            (List.finite_toSet ((init'.snoc I') :: Q)).image _
          exact hfin.subset fun C ⟨q, hq, hEq⟩ ↦ ⟨q, hq, hEq⟩
        · rintro C ⟨q, hq, rfl⟩
          rw [List.mem_cons] at hq
          rcases hq with rfl | hqQ
          · exact hv_center.props.1
          · exact (hPart1 q hqQ).1.props.1
        · rintro C₁ ⟨q₁, hq₁, rfl⟩ C₂ ⟨q₂, hq₂, rfl⟩ hne
          have hqne : q₁ ≠ q₂ := fun h ↦ hne (h ▸ rfl)
          obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hq₁
          obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 hq₂
          rcases lt_or_gt_of_ne (fun h : i₁ = i₂ ↦ hqne (by subst h; rfl)) with hlt | hlt
          · exact (List.pairwise_iff_getElem.1 hPart2) i₁ i₂ hi₁ hi₂ hlt
          · exact ((List.pairwise_iff_getElem.1 hPart2) i₂ i₁ hi₂ hi₁ hlt).symm
        · ext y
          simp only [mem_sUnion, M, mem_ofPred_eq, SymbolicBox.boxSet_snoc]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, hyq⟩
            rw [List.mem_cons] at hq
            rcases hq with rfl | hqQ
            · rw [SymbolicBox.boxSet_snoc] at hyq
              exact (mem_extSet_iff _ last y).2
                ⟨hsub_init' ((mem_extSet_iff Bk last y).1 (hsub_I'_last hyq)).1,
                 ((mem_extSet_iff Bk last y).1 (hsub_I'_last hyq)).2⟩
            · exact (SymbolicBox.boxSet_snoc B init last) ▸ (hPart1 q hqQ).2 hyq
          · intro hy
            have hy_init : Fin.init y ∈ init.boxSet B := ((mem_extSet_iff _ last y).1 hy).1
            have hy_fib : y (Fin.last k) ∈ last.fiber (Fin.init y) :=
              ((mem_extSet_iff _ last y).1 hy).2
            have hdec_i := isDecompositionOf_iff.1 hCyl_init.isDecompositionOf
            obtain ⟨C₀, ⟨q₀, hq₀, rfl⟩, hyq₀⟩ := mem_sUnion.1 (hdec_i.2.2.2 ▸ hy_init)
            rw [List.mem_cons] at hq₀
            rcases hq₀ with rfl | hq₀Q
            · have hy_Bk_last : y ∈ extSet Bk last :=
                (mem_extSet_iff Bk last y).2 ⟨hyq₀, hy_fib⟩
              rw [hJ_union] at hy_Bk_last
              rcases hy_Bk_last with hyI' | hyJ
              · exact ⟨(init'.snoc I').boxSet B, ⟨init'.snoc I', List.mem_cons_self, rfl⟩,
                  by simpa [SymbolicBox.boxSet_snoc] using hyI'⟩
              · obtain ⟨J, hJ, hyJ'⟩ := mem_iUnion₂.1 hyJ
                exact ⟨(init'.snoc J).boxSet B,
                  ⟨init'.snoc J, List.mem_cons_of_mem _
                    (List.mem_append_right _ (List.mem_map_of_mem hJ)), rfl⟩,
                  by simpa [SymbolicBox.boxSet_snoc] using hyJ'⟩
            · exact ⟨(q₀.snoc last).boxSet B,
                ⟨q₀.snoc last, List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_map_of_mem hq₀Q)), rfl⟩,
                by simpa [SymbolicBox.boxSet_snoc, mem_extSet_iff] using ⟨hyq₀, hy_fib⟩⟩
      refine ⟨hPart1, hPart2, ?_⟩
      cases k with
      | zero => exact isCylindricalOver_one.2 hDecomp
      | succ k' =>
        refine isCylindricalOver_succ_succ.2 ⟨hDecomp, ?_⟩
        have hinit_box : Fin.init '' (init.snoc last).boxSet B = init.boxSet B := by
          rw [SymbolicBox.boxSet_snoc]; exact hv_box.2.1
        have hinit_M : Set.image Fin.init '' M =
            {C | ∃ q ∈ init' :: Q_init, q.boxSet B = C} := by
          ext D₀
          simp only [mem_image, M, mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            rw [List.mem_cons] at hq
            rcases hq with rfl | hqQ
            · refine ⟨init', List.mem_cons_self, ?_⟩
              rw [SymbolicBox.boxSet_snoc]; exact hv_center.2.1.symm
            · rw [List.mem_append, List.mem_map, List.mem_map] at hqQ
              rcases hqQ with ⟨q₀, hq₀, rfl⟩ | ⟨J, hJ, rfl⟩
              · refine ⟨q₀, List.mem_cons_of_mem _ hq₀, ?_⟩
                rw [SymbolicBox.boxSet_snoc]
                exact (hPart1 (q₀.snoc last) (List.mem_append_left _
                  (List.mem_map_of_mem hq₀))).1.2.1.symm
              · refine ⟨init', List.mem_cons_self, ?_⟩
                rw [SymbolicBox.boxSet_snoc]
                exact (hJ_spec J hJ).2.2.1.symm
          · rintro ⟨q₀, hq₀, rfl⟩
            rw [List.mem_cons] at hq₀
            rcases hq₀ with rfl | hq₀Q
            · refine ⟨(init'.snoc I').boxSet B, ⟨init'.snoc I', List.mem_cons_self, rfl⟩, ?_⟩
              rw [SymbolicBox.boxSet_snoc]; exact hv_center.2.1
            · refine ⟨(q₀.snoc last).boxSet B,
                ⟨q₀.snoc last, List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_map_of_mem hq₀Q)), rfl⟩, ?_⟩
              rw [SymbolicBox.boxSet_snoc]
              exact (hPart1 (q₀.snoc last) (List.mem_append_left _
                (List.mem_map_of_mem hq₀Q))).1.2.1
        rw [hinit_box, hinit_M]
        exact hCyl_init

end Papers.arxiv_2508_00505
