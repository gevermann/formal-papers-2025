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

public import Papers.arxiv_2508_00505.Semialgebraic
import Mathlib.Tactic.Linarith

/-!
# Structural Theorems for Non-uniform CADs

This module establishes the structural properties of `IsLocallyCylindrical`,
`IsLocallyCylindricalAbove`, `IsCylindricalOver`, `IsNuCAD`, `IsNuCADAbove`, and
`IsNuCADAboveOver` (Definitions 2.4, 3.1, and 4.1 of `arXiv:2508.00505`), including connectedness
of sections and open sectors and the base-restriction theorem `IsNuCADAboveOver.restrict`.
-/

public section

open Set Function

namespace Papers.arxiv_2508_00505

/-! ### Local cylindricity and cylindrical decomposition helpers -/

/-- Local cylindricity above level `0` implies Definition 2.4 local cylindricity
`IsLocallyCylindrical`. -/
theorem IsLocallyCylindricalAbove.to_isLocallyCylindrical :
    ∀ {i : ℕ} {R : Set (Fin i → ℝ)},
      IsLocallyCylindricalAbove 0 (Nat.zero_le i) R → IsLocallyCylindrical R
  | 0, _, _ => isLocallyCylindrical_zero _ |>.2 trivial
  | 1, _, _ => isLocallyCylindrical_one _ |>.2 trivial
  | k + 2, R, h => by
    rw [isLocallyCylindricalAbove_succ_iff (Nat.zero_le (k + 1))] at h
    exact (isLocallyCylindrical_succ_succ R).2 ⟨h.1, h.2.to_isLocallyCylindrical⟩

/-- If `R` is locally cylindrical above `base` and its projection `projSet base h R` is locally
cylindrical, then `R` is locally cylindrical. -/
theorem IsLocallyCylindricalAbove.to_isLocallyCylindrical_of_proj :
    ∀ {base i : ℕ} {h : base ≤ i} {R : Set (Fin i → ℝ)},
      IsLocallyCylindricalAbove base h R →
      IsLocallyCylindrical (projSet base h R) →
      IsLocallyCylindrical R
  | _, 0, _, _, _, _ => isLocallyCylindrical_zero _ |>.2 trivial
  | _, 1, _, _, _, _ => isLocallyCylindrical_one _ |>.2 trivial
  | base, k + 2, h, R, habove, hproj => by
    by_cases hlt : base < k + 2
    · have hle : base ≤ k + 1 := Nat.lt_succ_iff.mp hlt
      rw [isLocallyCylindricalAbove_succ_iff hle] at habove
      have hproj' : projSet base hle (Fin.init '' R) = projSet base h R := by
        have hinit : Fin.init '' R = projSet (k + 1) (Nat.le_succ (k + 1)) R := by
          ext x; simp [projSet_eq_image, projPrefix_eq_init]
        rw [hinit, projSet_comp]
      exact (isLocallyCylindrical_succ_succ R).2
        ⟨habove.1, habove.2.to_isLocallyCylindrical_of_proj (hproj'.symm ▸ hproj)⟩
    · have heq : base = k + 2 := le_antisymm h (Nat.le_of_not_lt hlt)
      subst heq
      simpa using hproj

/-- Every cylindrical decomposition of `R` is in particular a decomposition of `R`. -/
theorem IsCylindricalOver.isDecompositionOf :
    ∀ {i : ℕ} {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))},
      IsCylindricalOver R D → IsDecompositionOf R D
  | 0, _, _, h => isCylindricalOver_zero.1 h
  | 1, _, _, h => isCylindricalOver_one.1 h
  | _ + 2, _, _, h => (isCylindricalOver_succ_succ.1 h).1

/-- Every singleton cell `{R}` is a cylindrical decomposition of `R`. -/
theorem isCylindricalOver_singleton :
    ∀ {i : ℕ} {R : Set (Fin i → ℝ)}, IsCell R → IsCylindricalOver R {R}
  | 0, R, hR =>
      isCylindricalOver_zero.2 <| isDecompositionOf_iff.2
        ⟨finite_singleton R, fun C hC ↦ mem_singleton_iff.1 hC ▸ hR,
          pairwiseDisjoint_singleton _ _, sUnion_singleton R⟩
  | 1, R, hR =>
      isCylindricalOver_one.2 <| isDecompositionOf_iff.2
        ⟨finite_singleton R, fun C hC ↦ mem_singleton_iff.1 hC ▸ hR,
          pairwiseDisjoint_singleton _ _, sUnion_singleton R⟩
  | k + 2, R, hR => by
    refine isCylindricalOver_succ_succ.2 ⟨isDecompositionOf_iff.2
      ⟨finite_singleton R, fun C hC ↦ mem_singleton_iff.1 hC ▸ hR,
        pairwiseDisjoint_singleton _ _, sUnion_singleton R⟩, ?_⟩
    rw [image_singleton]
    have hcont : Continuous (Fin.init : (Fin (k + 2) → ℝ) → Fin (k + 1) → ℝ) :=
      continuous_pi fun j ↦ continuous_apply j.castSucc
    exact isCylindricalOver_singleton (hR.image _ hcont.continuousOn)

/-! ### Decomposition, semialgebraicity, and local cylindricity of NuCADs -/

/-- Every NuCAD of `R` is a finite pairwise-disjoint decomposition of `R` into connected cells. -/
theorem IsNuCAD.isDecompositionOf {i : ℕ} {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))}
    (h : IsNuCAD R D) : IsDecompositionOf R D := by
  induction h with
  | single hcell _ _ =>
    exact isDecompositionOf_iff.2 ⟨finite_singleton _, fun _ hC ↦ mem_singleton_iff.1 hC ▸ hcell,
      pairwiseDisjoint_singleton _ _, sUnion_singleton _⟩
  | refine M sub hcyl _ _ hEq ih =>
    subst hEq
    have hM := isDecompositionOf_iff.1 hcyl.isDecompositionOf
    refine isDecompositionOf_iff.2 ⟨hM.1.biUnion fun C hC ↦ (isDecompositionOf_iff.1 (ih C hC)).1,
      ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hE
      exact (isDecompositionOf_iff.1 (ih C hC)).2.1 E hEC
    · rintro E₁ hE₁ E₂ hE₂ hne
      obtain ⟨C₁, hC₁, hEC₁⟩ := mem_iUnion₂.1 hE₁
      obtain ⟨C₂, hC₂, hEC₂⟩ := mem_iUnion₂.1 hE₂
      rcases eq_or_ne C₁ C₂ with rfl | hCC
      · exact (isDecompositionOf_iff.1 (ih C₁ hC₁)).2.2.1 hEC₁ hEC₂ hne
      · have hdisj : Disjoint C₁ C₂ := hM.2.2.1 hC₁ hC₂ hCC
        have hs₁ : E₁ ⊆ C₁ :=
          (isDecompositionOf_iff.1 (ih C₁ hC₁)).2.2.2 ▸ subset_sUnion_of_mem hEC₁
        have hs₂ : E₂ ⊆ C₂ :=
          (isDecompositionOf_iff.1 (ih C₂ hC₂)).2.2.2 ▸ subset_sUnion_of_mem hEC₂
        exact hdisj.mono hs₁ hs₂
    · calc ⋃₀ (⋃ C ∈ M, sub C)
          = ⋃ C ∈ M, ⋃₀ sub C := by
            ext x
            simp only [mem_sUnion, mem_iUnion₂, exists_prop]
            exact ⟨fun ⟨E, ⟨C, hCM, hEC⟩, hxE⟩ ↦ ⟨C, hCM, E, hEC, hxE⟩,
              fun ⟨C, hCM, E, hEC, hxE⟩ ↦ ⟨E, ⟨C, hCM, hEC⟩, hxE⟩⟩
        _ = ⋃ C ∈ M, C := iUnion₂_congr fun C hC ↦ (isDecompositionOf_iff.1 (ih C hC)).2.2.2
        _ = ⋃₀ M := sUnion_eq_biUnion.symm
        _ = _ := hM.2.2.2

/-- Every cell of a NuCAD is rational-semialgebraic. -/
theorem IsNuCAD.isQSemialgebraic {i : ℕ} {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))}
    (h : IsNuCAD R D) {C : Set (Fin i → ℝ)} (hC : C ∈ D) : IsQSemialgebraic C := by
  induction h with
  | single _ hsemi _ => exact mem_singleton_iff.1 hC ▸ hsemi
  | refine M sub _ _ _ hEq ih =>
    subst hEq
    obtain ⟨B, hB, hCB⟩ := mem_iUnion₂.1 hC
    exact ih B hB hCB

/-- Every cell of a NuCAD is locally cylindrical. -/
theorem IsNuCAD.isLocallyCylindrical {i : ℕ} {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))}
    (h : IsNuCAD R D) {C : Set (Fin i → ℝ)} (hC : C ∈ D) : IsLocallyCylindrical C := by
  induction h with
  | single _ _ hloc => exact mem_singleton_iff.1 hC ▸ hloc
  | refine M sub _ _ _ hEq ih =>
    subst hEq
    obtain ⟨B, hB, hCB⟩ := mem_iUnion₂.1 hC
    exact ih B hB hCB

/-- Every cylindrical decomposition into locally cylindrical rational-semialgebraic cells is a
NuCAD. -/
theorem IsNuCAD.of_cylindrical {i : ℕ} {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))}
    (hcyl : IsCylindricalOver R D)
    (hcells : ∀ C ∈ D, IsQSemialgebraic C ∧ IsLocallyCylindrical C) :
    IsNuCAD R D := by
  refine IsNuCAD.refine D (fun C ↦ {C}) hcyl hcells
    (fun C hC ↦ IsNuCAD.single ((isDecompositionOf_iff.1 hcyl.isDecompositionOf).2.1 C hC)
      (hcells C hC).1 (hcells C hC).2) ?_
  ext E
  simp

/-- Every `IsNuCADAbove` is a finite pairwise-disjoint decomposition of `R` into connected cells. -/
theorem IsNuCADAbove.isDecompositionOf {base i : ℕ} {h : base ≤ i} {R : Set (Fin i → ℝ)}
    {D : Set (Set (Fin i → ℝ))} (hn : IsNuCADAbove base h R D) : IsDecompositionOf R D := by
  induction hn with
  | single hcell _ _ =>
    exact isDecompositionOf_iff.2 ⟨finite_singleton _, fun _ hC ↦ mem_singleton_iff.1 hC ▸ hcell,
      pairwiseDisjoint_singleton _ _, sUnion_singleton _⟩
  | refine M sub hcyl _ _ hEq ih =>
    subst hEq
    have hM := isDecompositionOf_iff.1 hcyl.isDecompositionOf
    refine isDecompositionOf_iff.2 ⟨hM.1.biUnion fun C hC ↦ (isDecompositionOf_iff.1 (ih C hC)).1,
      ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hE
      exact (isDecompositionOf_iff.1 (ih C hC)).2.1 E hEC
    · rintro E₁ hE₁ E₂ hE₂ hne
      obtain ⟨C₁, hC₁, hEC₁⟩ := mem_iUnion₂.1 hE₁
      obtain ⟨C₂, hC₂, hEC₂⟩ := mem_iUnion₂.1 hE₂
      rcases eq_or_ne C₁ C₂ with rfl | hCC
      · exact (isDecompositionOf_iff.1 (ih C₁ hC₁)).2.2.1 hEC₁ hEC₂ hne
      · have hdisj : Disjoint C₁ C₂ := hM.2.2.1 hC₁ hC₂ hCC
        have hs₁ : E₁ ⊆ C₁ :=
          (isDecompositionOf_iff.1 (ih C₁ hC₁)).2.2.2 ▸ subset_sUnion_of_mem hEC₁
        have hs₂ : E₂ ⊆ C₂ :=
          (isDecompositionOf_iff.1 (ih C₂ hC₂)).2.2.2 ▸ subset_sUnion_of_mem hEC₂
        exact hdisj.mono hs₁ hs₂
    · calc ⋃₀ (⋃ C ∈ M, sub C)
          = ⋃ C ∈ M, ⋃₀ sub C := by
            ext x
            simp only [mem_sUnion, mem_iUnion₂, exists_prop]
            exact ⟨fun ⟨E, ⟨C, hCM, hEC⟩, hxE⟩ ↦ ⟨C, hCM, E, hEC, hxE⟩,
              fun ⟨C, hCM, E, hEC, hxE⟩ ↦ ⟨E, ⟨C, hCM, hEC⟩, hxE⟩⟩
        _ = ⋃ C ∈ M, C := iUnion₂_congr fun C hC ↦ (isDecompositionOf_iff.1 (ih C hC)).2.2.2
        _ = ⋃₀ M := sUnion_eq_biUnion.symm
        _ = _ := hM.2.2.2

/-- Every cell of an `IsNuCADAbove` is rational-semialgebraic. -/
theorem IsNuCADAbove.isQSemialgebraic {base i : ℕ} {h : base ≤ i} {R : Set (Fin i → ℝ)}
    {D : Set (Set (Fin i → ℝ))} (hn : IsNuCADAbove base h R D) {C : Set (Fin i → ℝ)} (hC : C ∈ D) :
    IsQSemialgebraic C := by
  induction hn with
  | single _ hsemi _ => exact mem_singleton_iff.1 hC ▸ hsemi
  | refine M sub _ _ _ hEq ih =>
    subst hEq
    obtain ⟨B, hB, hCB⟩ := mem_iUnion₂.1 hC
    exact ih B hB hCB

/-- Every cell of an `IsNuCADAbove` is locally cylindrical above `base`. -/
theorem IsNuCADAbove.isLocallyCylindricalAbove {base i : ℕ} {h : base ≤ i} {R : Set (Fin i → ℝ)}
    {D : Set (Set (Fin i → ℝ))} (hn : IsNuCADAbove base h R D) {C : Set (Fin i → ℝ)} (hC : C ∈ D) :
    IsLocallyCylindricalAbove base h C := by
  induction hn with
  | single _ _ hloc => exact mem_singleton_iff.1 hC ▸ hloc
  | refine M sub _ _ _ hEq ih =>
    subst hEq
    obtain ⟨B, hB, hCB⟩ := mem_iUnion₂.1 hC
    exact ih B hB hCB

/-- An `IsNuCADAbove 0` is an honest Definition 3.1 `IsNuCAD`. -/
theorem IsNuCADAbove.to_isNuCAD {i : ℕ} {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))}
    (hn : IsNuCADAbove 0 (Nat.zero_le i) R D) : IsNuCAD R D := by
  induction hn with
  | single hcell hsemi hloc => exact IsNuCAD.single hcell hsemi hloc.to_isLocallyCylindrical
  | refine M sub hcyl hcells _ hEq ih =>
    exact IsNuCAD.refine M sub hcyl
      (fun C hC ↦ ⟨(hcells C hC).1, (hcells C hC).2.to_isLocallyCylindrical⟩) ih hEq

/-- An `IsNuCADAboveOver base` whose base projection `projSet base h R` is locally cylindrical
is an honest Definition 4.1 `IsNuCADOver`. -/
theorem IsNuCADAboveOver.to_isNuCADOver {base i : ℕ} {h : base ≤ i} {R : Set (Fin i → ℝ)}
    {D : Set (Set (Fin i → ℝ))} (hn : IsNuCADAboveOver base h R D)
    (hloc : IsLocallyCylindrical (projSet base h R)) :
    IsNuCADOver base h R D := by
  rcases isNuCADAboveOver_iff.1 hn with ⟨hA, hproj⟩
  clear hn
  refine isNuCADOver_iff.2 ⟨?_, hproj⟩
  revert hloc hproj
  induction hA with
  | single hcell hsemi hlab =>
    intro hloc _
    exact IsNuCAD.single hcell hsemi (hlab.to_isLocallyCylindrical_of_proj hloc)
  | @refine R₀ D₀ M sub hcyl hcells hsub hEq ih =>
    intro hloc hproj
    have hMd := isDecompositionOf_iff.1 hcyl.isDecompositionOf
    have hprojM (C : Set (Fin i → ℝ)) (hC : C ∈ M) : projSet base h C = projSet base h R₀ := by
      have hdecompC := isDecompositionOf_iff.1 (hsub C hC).isDecompositionOf
      have hCsub : C ⊆ R₀ := hMd.2.2.2 ▸ subset_sUnion_of_mem hC
      refine Subset.antisymm (image_mono hCsub) ?_
      obtain ⟨x, hxC⟩ := (hMd.2.1 C hC).nonempty
      obtain ⟨E, hEC, _⟩ := mem_sUnion.1 (hdecompC.2.2.2 ▸ hxC)
      have hED : E ∈ D₀ := hEq ▸ mem_iUnion₂.2 ⟨C, hC, hEC⟩
      have hEsub : E ⊆ C := hdecompC.2.2.2 ▸ subset_sUnion_of_mem hEC
      rw [← hproj E hED]
      exact image_mono hEsub
    refine IsNuCAD.refine M sub hcyl
      (fun C hC ↦ ⟨(hcells C hC).1,
        (hcells C hC).2.to_isLocallyCylindrical_of_proj (hprojM C hC ▸ hloc)⟩)
      (fun C hC ↦ ih C hC (hprojM C hC ▸ hloc) fun E hEC ↦
        (hproj E (hEq ▸ mem_iUnion₂.2 ⟨C, hC, hEC⟩)).trans (hprojM C hC).symm)
      hEq

/-! ### Connectedness and projections of sections and open sectors -/

/-- Connectedness of a section `sectionOver B f` over a connected base `B` when `f` is continuous.
-/
theorem isCell_sectionOver {i : ℕ} {B : Set (Fin i → ℝ)} (hB : IsCell B) {f : B → ℝ}
    (hf : Continuous f) : IsCell (sectionOver B f) := by
  have : ConnectedSpace B := isConnected_iff_connectedSpace.1 hB
  let g : B → Fin (i + 1) → ℝ := fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 (f x)
  have hg : Continuous g := by
    refine continuous_pi fun j ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [g] using hf
    · have hfn : (fun x : B ↦ g x k.castSucc) = (fun p : Fin i → ℝ ↦ p k) ∘ Subtype.val := by
        ext x; simp [g]
      rw [hfn]
      exact (continuous_apply k).comp continuous_subtype_val
  have hrange : sectionOver B f = range g := by
    ext y
    simp only [mem_sectionOver_iff, mem_range, g]
    constructor
    · rintro ⟨hy, hyl⟩
      refine ⟨⟨Fin.init y, hy⟩, ?_⟩
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simpa using hyl.symm
      · simp [Fin.init]
    · rintro ⟨x, rfl⟩
      exact ⟨by simp, by simp⟩
  rw [hrange]
  exact isConnected_range hg

/-- Projection of `sectionOver B f` onto `Fin i → ℝ` equals `B`. -/
theorem image_init_sectionOver {i : ℕ} (B : Set (Fin i → ℝ)) (f : B → ℝ) :
    Fin.init '' sectionOver B f = B := by
  ext x
  simp only [mem_image, mem_sectionOver_iff]
  constructor
  · rintro ⟨y, ⟨hy, _⟩, rfl⟩
    exact hy
  · intro hx
    exact ⟨Fin.snoc (α := fun _ ↦ ℝ) x (f ⟨x, hx⟩), ⟨by simpa using hx, by simp⟩,
      Fin.init_snoc _ _⟩

/-- Projection of `sectorOver B lo hi` onto `Fin i → ℝ` equals `B` whenever `lo < hi` pointwise. -/
theorem image_init_sectorOver {i : ℕ} (B : Set (Fin i → ℝ)) (lo hi : Option (B → ℝ))
    (hlt : ∀ f g, lo = some f → hi = some g → ∀ x, f x < g x) :
    Fin.init '' sectorOver B lo hi = B := by
  ext x
  simp only [mem_image, mem_sectorOver_iff]
  constructor
  · rintro ⟨y, ⟨hy, _⟩, rfl⟩
    exact hy
  · intro hx
    have hfiber : ∃ r : ℝ, (∀ f, lo = some f → f ⟨x, hx⟩ < r) ∧
        (∀ g, hi = some g → r < g ⟨x, hx⟩) := by
      cases lo with
      | none =>
        cases hi with
        | none => exact ⟨0, by simp, by simp⟩
        | some g => exact ⟨g ⟨x, hx⟩ - 1, by simp, fun _ h ↦ by cases h; linarith⟩
      | some f =>
        cases hi with
        | none => exact ⟨f ⟨x, hx⟩ + 1, fun _ h ↦ by cases h; linarith, by simp⟩
        | some g =>
          have hfg := hlt f g rfl rfl ⟨x, hx⟩
          exact ⟨(f ⟨x, hx⟩ + g ⟨x, hx⟩) / 2, fun _ h ↦ by cases h; linarith,
            fun _ h ↦ by cases h; linarith⟩
    obtain ⟨r, hlo, hhi⟩ := hfiber
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) x r, ⟨by simpa using hx, ?_, ?_⟩, Fin.init_snoc _ _⟩
    · intro f hf; simpa using hlo f hf
    · intro g hg; simpa using hhi g hg

/-- Connectedness of an open sector `sectorOver B lo hi` over a connected base `B` with continuous
strictly ordered bounds. -/
theorem isCell_sectorOver {i : ℕ} {B : Set (Fin i → ℝ)} (hB : IsCell B)
    {lo hi : Option (B → ℝ)} (hlo : ∀ f, lo = some f → Continuous f)
    (hhi : ∀ g, hi = some g → Continuous g)
    (hlt : ∀ f g, lo = some f → hi = some g → ∀ x, f x < g x) :
    IsCell (sectorOver B lo hi) := by
  have : ConnectedSpace B := isConnected_iff_connectedSpace.1 hB
  have hsec : ∃ σ : B → ℝ, Continuous σ ∧ ∀ x,
      (∀ f, lo = some f → f x < σ x) ∧ (∀ g, hi = some g → σ x < g x) := by
    cases lo with
    | none =>
      cases hi with
      | none => exact ⟨fun _ ↦ 0, continuous_const, by simp⟩
      | some g =>
        exact ⟨fun x ↦ g x - 1, (hhi g rfl).sub continuous_const,
          fun x ↦ ⟨by simp, fun _ h ↦ by cases h; linarith⟩⟩
    | some f =>
      cases hi with
      | none =>
        exact ⟨fun x ↦ f x + 1, (hlo f rfl).add continuous_const,
          fun x ↦ ⟨fun _ h ↦ by cases h; linarith, by simp⟩⟩
      | some g =>
        refine ⟨fun x ↦ (f x + g x) / 2, ((hlo f rfl).add (hhi g rfl)).div_const 2, fun x ↦ ?_⟩
        have hfg := hlt f g rfl rfl x
        exact ⟨fun _ h ↦ by cases h; linarith, fun _ h ↦ by cases h; linarith⟩
  obtain ⟨σ, hσc, hσ⟩ := hsec
  let g : B → Fin (i + 1) → ℝ := fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 (σ x)
  have hg : Continuous g := by
    refine continuous_pi fun j ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [g] using hσc
    · have hfn : (fun x : B ↦ g x k.castSucc) = (fun p : Fin i → ℝ ↦ p k) ∘ Subtype.val := by
        ext x; simp [g]
      rw [hfn]
      exact (continuous_apply k).comp continuous_subtype_val
  have hgmem (x : B) : g x ∈ sectorOver B lo hi := by
    refine ⟨by simp [g], ?_, ?_⟩
    · intro f hf; simpa [g] using (hσ x).1 f hf
    · intro g' hg'; simpa [g] using (hσ x).2 g' hg'
  have hne : (sectorOver B lo hi).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hB.nonempty
    exact ⟨g ⟨x₀, hx₀⟩, hgmem ⟨x₀, hx₀⟩⟩
  refine ⟨hne, ?_⟩
  have hrange_pre : IsPreconnected (range g) := isPreconnected_range hg
  refine isPreconnected_iff_subset_of_disjoint_closed.2 fun U V hU hV hsub hdisj ↦ ?_
  have hdisj_sub : ∀ {A : Set (Fin (i + 1) → ℝ)}, A ⊆ sectorOver B lo hi → A ∩ (U ∩ V) = ∅ := by
    intro A hA
    rw [eq_empty_iff_forall_notMem]
    intro y ⟨hyA, hyUV⟩
    have hne' : y ∈ sectorOver B lo hi ∩ (U ∩ V) := ⟨hA hyA, hyUV⟩
    rw [hdisj] at hne'
    exact hne'
  have hrange_sub : range g ⊆ sectorOver B lo hi := by
    rintro _ ⟨x, rfl⟩; exact hgmem x
  have hrange_side := isPreconnected_iff_subset_of_disjoint_closed.1 hrange_pre U V hU hV
    (hrange_sub.trans hsub) (hdisj_sub hrange_sub)
  have hfiber_conn (x : B) :
      IsPreconnected ((fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) ''
        {r : ℝ | (∀ f, lo = some f → f x < r) ∧ (∀ g', hi = some g' → r < g' x)}) := by
    have hord : ({r : ℝ | (∀ f, lo = some f → f x < r) ∧
        (∀ g', hi = some g' → r < g' x)} : Set ℝ).OrdConnected :=
      ⟨fun _ ha _ hb _ hc ↦ ⟨fun f hf ↦ (ha.1 f hf).trans_le hc.1,
        fun g' hg' ↦ hc.2.trans_lt (hb.2 g' hg')⟩⟩
    have hcont : Continuous (fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) := by
      refine continuous_pi fun j ↦ ?_
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have hid : (fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r (Fin.last i)) = id := by
          ext r; simp
        rw [hid]
        exact continuous_id
      · simpa only [Fin.snoc_castSucc] using continuous_const
    exact hord.isPreconnected.image _ hcont.continuousOn
  have hfiber_side (x : B) :
      let F := (fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) ''
        {r : ℝ | (∀ f, lo = some f → f x < r) ∧ (∀ g', hi = some g' → r < g' x)}
      F ⊆ U ∨ F ⊆ V := by
    dsimp only
    have hfy_sub : ((fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) ''
        {r : ℝ | (∀ f, lo = some f → f x < r) ∧ (∀ g', hi = some g' → r < g' x)}) ⊆
        sectorOver B lo hi := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨by simp, fun f hf ↦ by simpa using hr.1 f hf,
        fun g' hg' ↦ by simpa using hr.2 g' hg'⟩
    exact isPreconnected_iff_subset_of_disjoint_closed.1 (hfiber_conn x) U V hU hV
      (hfy_sub.trans hsub) (hdisj_sub hfy_sub)
  rcases hrange_side with hGU | hGV
  · left
    intro y hy
    rcases hy with ⟨hyB, hylo, hyhi⟩
    let x : B := ⟨Fin.init y, hyB⟩
    have hgx_mem : g x ∈ (fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) ''
        {r : ℝ | (∀ f, lo = some f → f x < r) ∧ (∀ g', hi = some g' → r < g' x)} :=
      ⟨σ x, hσ x, rfl⟩
    have hy_mem : y ∈ (fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) ''
        {r : ℝ | (∀ f, lo = some f → f x < r) ∧ (∀ g', hi = some g' → r < g' x)} :=
      ⟨y (Fin.last i), ⟨hylo, hyhi⟩, Fin.snoc_init_self y⟩
    rcases hfiber_side x with hFU | hFV
    · exact hFU hy_mem
    · exfalso
      have hbad : g x ∈ sectorOver B lo hi ∩ (U ∩ V) := ⟨hgmem x, hGU ⟨x, rfl⟩, hFV hgx_mem⟩
      rw [hdisj] at hbad
      exact hbad
  · right
    intro y hy
    rcases hy with ⟨hyB, hylo, hyhi⟩
    let x : B := ⟨Fin.init y, hyB⟩
    have hgx_mem : g x ∈ (fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) ''
        {r : ℝ | (∀ f, lo = some f → f x < r) ∧ (∀ g', hi = some g' → r < g' x)} :=
      ⟨σ x, hσ x, rfl⟩
    have hy_mem : y ∈ (fun r : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 r) ''
        {r : ℝ | (∀ f, lo = some f → f x < r) ∧ (∀ g', hi = some g' → r < g' x)} :=
      ⟨y (Fin.last i), ⟨hylo, hyhi⟩, Fin.snoc_init_self y⟩
    rcases hfiber_side x with hFU | hFV
    · exfalso
      have hbad : g x ∈ sectorOver B lo hi ∩ (U ∩ V) := ⟨hgmem x, hFU hgx_mem, hGV ⟨x, rfl⟩⟩
      rw [hdisj] at hbad
      exact hbad
    · exact hFV hy_mem

/-! ### Base-restriction theorems for NuCADs over a cell -/

/-- Restricting a section or open sector `C ⊆ ℝⁱ⁺¹` to a nonempty connected subset
`B' ⊆ Fin.init '' C` produces a section or open sector over `B'` whose projection is `B'`. -/
theorem IsSectionOrSector.restrict {i : ℕ} {C : Set (Fin (i + 1) → ℝ)}
    (hC : IsSectionOrSector C) {B' : Set (Fin i → ℝ)} (hB'sub : B' ⊆ Fin.init '' C)
    (hB'cell : IsCell B') :
    let C' := C ∩ Fin.init ⁻¹' B'
    Fin.init '' C' = B' ∧ IsCell C' ∧ IsSectionOrSector C' := by
  dsimp only
  set C' := C ∩ Fin.init ⁻¹' B'
  have hinc : Continuous (Set.inclusion hB'sub) := continuous_inclusion hB'sub
  rcases isSectionOrSector_iff.1 hC with ⟨f, hf, hCeq⟩ | ⟨lo, hi, hlo, hhi, hlt, hCeq⟩
  · let f' : B' → ℝ := f ∘ Set.inclusion hB'sub
    have hC'eq : C' = sectionOver B' f' := by
      ext y
      change y ∈ C ∩ Fin.init ⁻¹' B' ↔ y ∈ sectionOver B' f'
      rw [hCeq]
      simp only [mem_sectionOver_iff, mem_inter_iff, mem_preimage, f',
        comp_apply, Set.inclusion_mk]
      exact ⟨fun ⟨⟨_, hyl⟩, hy'⟩ ↦ ⟨hy', hyl⟩, fun ⟨hy', hyl⟩ ↦ ⟨⟨hB'sub hy', hyl⟩, hy'⟩⟩
    have hproj : Fin.init '' C' = B' := hC'eq ▸ image_init_sectionOver B' f'
    have hcell : IsCell C' := hC'eq ▸ isCell_sectionOver hB'cell (hf.comp hinc)
    refine ⟨hproj, hcell, isSectionOrSector_iff.2 (Or.inl ?_)⟩
    rw [hproj]
    exact ⟨f', hf.comp hinc, hC'eq⟩
  · let lo' : Option (B' → ℝ) := lo.map (· ∘ Set.inclusion hB'sub)
    let hi' : Option (B' → ℝ) := hi.map (· ∘ Set.inclusion hB'sub)
    have hlo' : ∀ f, lo' = some f → Continuous f := by
      intro f hf
      cases lo with
      | none => simp [lo'] at hf
      | some f₀ =>
        simp only [lo', Option.map_some, Option.some.injEq] at hf
        subst hf
        exact (hlo f₀ rfl).comp hinc
    have hhi' : ∀ g, hi' = some g → Continuous g := by
      intro g hg
      cases hi with
      | none => simp [hi'] at hg
      | some g₀ =>
        simp only [hi', Option.map_some, Option.some.injEq] at hg
        subst hg
        exact (hhi g₀ rfl).comp hinc
    have hlt' : ∀ f g, lo' = some f → hi' = some g → ∀ x, f x < g x := by
      intro f g hf hg x
      cases lo with
      | none => simp [lo'] at hf
      | some f₀ =>
        cases hi with
        | none => simp [hi'] at hg
        | some g₀ =>
          simp only [lo', hi', Option.map_some, Option.some.injEq] at hf hg
          subst hf; subst hg
          exact hlt f₀ g₀ rfl rfl (Set.inclusion hB'sub x)
    have hC'eq : C' = sectorOver B' lo' hi' := by
      ext y
      change y ∈ C ∩ Fin.init ⁻¹' B' ↔ y ∈ sectorOver B' lo' hi'
      rw [hCeq]
      simp only [mem_sectorOver_iff, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨⟨_, h1, h2⟩, hy'⟩
        refine ⟨hy', fun f hf ↦ ?_, fun g hg ↦ ?_⟩
        · cases lo with
          | none => simp [lo'] at hf
          | some f₀ =>
            simp only [lo', Option.map_some, Option.some.injEq] at hf
            subst hf
            exact h1 f₀ rfl
        · cases hi with
          | none => simp [hi'] at hg
          | some g₀ =>
            simp only [hi', Option.map_some, Option.some.injEq] at hg
            subst hg
            exact h2 g₀ rfl
      · rintro ⟨hy', h1, h2⟩
        refine ⟨⟨hB'sub hy', fun f₀ hf₀ ↦ ?_, fun g₀ hg₀ ↦ ?_⟩, hy'⟩
        · exact h1 (f₀ ∘ Set.inclusion hB'sub) (by simp [lo', hf₀])
        · exact h2 (g₀ ∘ Set.inclusion hB'sub) (by simp [hi', hg₀])
    have hproj : Fin.init '' C' = B' := hC'eq ▸ image_init_sectorOver B' lo' hi' hlt'
    have hcell : IsCell C' := hC'eq ▸ isCell_sectorOver hB'cell hlo' hhi' hlt'
    refine ⟨hproj, hcell, isSectionOrSector_iff.2 (Or.inr ?_)⟩
    rw [hproj]
    exact ⟨lo', hi', hlo', hhi', hlt', hC'eq⟩

/-- Restricting a locally-cylindrical-above-`base` cell `C ⊆ ℝⁱ` to a nonempty connected subset
`B' ⊆ projSet base h C` yields a nonempty connected locally-cylindrical-above-`base` cell projecting
onto `B'`. -/
theorem IsLocallyCylindricalAbove.restrict {base : ℕ} :
    ∀ {i : ℕ} {h : base ≤ i} {C : Set (Fin i → ℝ)},
      IsLocallyCylindricalAbove base h C →
      ∀ {B' : Set (Fin base → ℝ)}, B' ⊆ projSet base h C → IsCell B' →
      let C' := C ∩ projPrefix base h ⁻¹' B'
      projSet base h C' = B' ∧ IsCell C' ∧ IsLocallyCylindricalAbove base h C'
  | i, h, C, hloc, B', hB'sub, hB'cell => by
    by_cases hlt : base < i
    · cases i with
      | zero => omega
      | succ k =>
        have hle : base ≤ k := Nat.lt_succ_iff.mp hlt
        rw [isLocallyCylindricalAbove_succ_iff hle] at hloc
        have hproj_eq : projSet base hle (Fin.init '' C) = projSet base h C := by
          have hinit : Fin.init '' C = projSet k (Nat.le_succ k) C := by
            ext x; simp [projSet_eq_image, projPrefix_eq_init]
          rw [hinit, projSet_comp]
        obtain ⟨hproj_k, hcell_k, hloc_k⟩ :=
          IsLocallyCylindricalAbove.restrict (h := hle) hloc.2 (hproj_eq.symm ▸ hB'sub) hB'cell
        have hsub_k : (Fin.init '' C) ∩ projPrefix base hle ⁻¹' B' ⊆ Fin.init '' C :=
          inter_subset_left
        obtain ⟨hinit_C', hcell_C', hss_C'⟩ := hloc.1.restrict hsub_k hcell_k
        have hC'eq : C ∩ projPrefix base h ⁻¹' B' =
            C ∩ Fin.init ⁻¹' ((Fin.init '' C) ∩ projPrefix base hle ⁻¹' B') := by
          ext y
          simp only [mem_inter_iff, mem_preimage, mem_image]
          constructor
          · rintro ⟨hyC, hyB⟩
            refine ⟨hyC, ⟨y, hyC, rfl⟩, ?_⟩
            have : projPrefix base hle (Fin.init y) = projPrefix base h y := by
              rw [← projPrefix_eq_init, projPrefix_comp]
            rwa [this]
          · rintro ⟨hyC, -, hyB⟩
            refine ⟨hyC, ?_⟩
            have : projPrefix base hle (Fin.init y) = projPrefix base h y := by
              rw [← projPrefix_eq_init, projPrefix_comp]
            rwa [← this]
        rw [hC'eq]
        refine ⟨?_, hcell_C', (isLocallyCylindricalAbove_succ_iff hle _).2
          ⟨hss_C', hinit_C'.symm ▸ hloc_k⟩⟩
        have hinit' : Fin.init ''
              (C ∩ Fin.init ⁻¹' ((Fin.init '' C) ∩ projPrefix base hle ⁻¹' B')) =
            projSet k (Nat.le_succ k)
              (C ∩ Fin.init ⁻¹' ((Fin.init '' C) ∩ projPrefix base hle ⁻¹' B')) := by
          ext x; simp [projSet_eq_image, projPrefix_eq_init]
        rw [← projSet_comp hle (Nat.le_succ k), ← hinit', hinit_C', hproj_k]
    · have heq : base = i := le_antisymm h (Nat.le_of_not_lt hlt)
      subst heq
      have hC'eq : C ∩ projPrefix base le_rfl ⁻¹' B' = B' := by
        have hB'C : B' ⊆ C := by simpa using hB'sub
        ext x
        simp only [mem_inter_iff, mem_preimage, projPrefix_self]
        exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hB'C hx, hx⟩⟩
      rw [hC'eq]
      exact ⟨by simp, hB'cell, isLocallyCylindricalAbove_self B' |>.2 trivial⟩

/-- Restricting a cylindrical decomposition `M` of `R ⊆ ℝⁱ` (whose cells are locally cylindrical
above `base` and project onto `projSet base h R`) to a nonempty connected subset
`B' ⊆ projSet base h R` preserves `IsCylindricalOver`. -/
theorem IsCylindricalOver.restrictAbove {base : ℕ} :
    ∀ {i : ℕ} {h : base ≤ i} {R : Set (Fin i → ℝ)} {M : Set (Set (Fin i → ℝ))},
      IsCylindricalOver R M →
      (∀ C ∈ M, IsLocallyCylindricalAbove base h C ∧ projSet base h C = projSet base h R) →
      ∀ {B' : Set (Fin base → ℝ)}, B' ⊆ projSet base h R → IsCell B' →
      IsCylindricalOver (R ∩ projPrefix base h ⁻¹' B')
        ((fun C ↦ C ∩ projPrefix base h ⁻¹' B') '' M)
  | i, h, R, M, hcyl, hM, B', hB'sub, hB'cell => by
    have hMd := isDecompositionOf_iff.1 hcyl.isDecompositionOf
    have hdecomp : IsDecompositionOf (R ∩ projPrefix base h ⁻¹' B')
        ((fun C ↦ C ∩ projPrefix base h ⁻¹' B') '' M) := by
      refine isDecompositionOf_iff.2 ⟨hMd.1.image _, ?_, ?_, ?_⟩
      · rintro _ ⟨C, hCM, rfl⟩
        exact ((hM C hCM).1.restrict ((hM C hCM).2.symm ▸ hB'sub) hB'cell).2.1
      · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
        have hCne : C₁ ≠ C₂ := fun hEq ↦ hne (hEq ▸ rfl)
        exact (hMd.2.2.1 hC₁ hC₂ hCne).mono inter_subset_left inter_subset_left
      · ext x
        simp only [mem_sUnion, mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨_, ⟨C, hCM, rfl⟩, hxC, hxB⟩
          exact ⟨hMd.2.2.2 ▸ mem_sUnion.2 ⟨C, hCM, hxC⟩, hxB⟩
        · rintro ⟨hxR, hxB⟩
          obtain ⟨C, hCM, hxC⟩ := mem_sUnion.1 (hMd.2.2.2 ▸ hxR)
          exact ⟨C ∩ projPrefix base h ⁻¹' B', ⟨C, hCM, rfl⟩, hxC, hxB⟩
    match i, h, R, M, hcyl, hM, hMd, hdecomp with
    | 0, _, _, _, _, _, _, hd => exact isCylindricalOver_zero.2 hd
    | 1, _, _, _, _, _, _, hd => exact isCylindricalOver_one.2 hd
    | k + 2, h, R, M, hcyl, hM, hMd, hd =>
      refine isCylindricalOver_succ_succ.2 ⟨hd, ?_⟩
      by_cases hlt : base < k + 2
      · have hle : base ≤ k + 1 := Nat.lt_succ_iff.mp hlt
        have hprojR : projSet base hle (Fin.init '' R) = projSet base h R := by
          have : Fin.init '' R = projSet (k + 1) (Nat.le_succ (k + 1)) R := by
            ext x; simp [projSet_eq_image, projPrefix_eq_init]
          rw [this, projSet_comp]
        have hR' : Fin.init '' (R ∩ projPrefix base h ⁻¹' B') =
            (Fin.init '' R) ∩ projPrefix base hle ⁻¹' B' := by
          ext x
          simp only [mem_image, mem_inter_iff, mem_preimage]
          constructor
          · rintro ⟨y, ⟨hyR, hyB⟩, rfl⟩
            refine ⟨⟨y, hyR, rfl⟩, ?_⟩
            have : projPrefix base hle (Fin.init y) = projPrefix base h y := by
              rw [← projPrefix_eq_init, projPrefix_comp]
            rwa [this]
          · rintro ⟨⟨y, hyR, rfl⟩, hyB⟩
            refine ⟨y, ⟨hyR, ?_⟩, rfl⟩
            have : projPrefix base hle (Fin.init y) = projPrefix base h y := by
              rw [← projPrefix_eq_init, projPrefix_comp]
            rwa [← this]
        have hM' : Set.image Fin.init '' ((fun C ↦ C ∩ projPrefix base h ⁻¹' B') '' M) =
            (fun D ↦ D ∩ projPrefix base hle ⁻¹' B') '' (Set.image Fin.init '' M) := by
          rw [image_image, image_image]
          refine image_congr fun C _ ↦ ?_
          ext x
          simp only [mem_image, mem_inter_iff, mem_preimage]
          constructor
          · rintro ⟨y, ⟨hyC, hyB⟩, rfl⟩
            refine ⟨⟨y, hyC, rfl⟩, ?_⟩
            have : projPrefix base hle (Fin.init y) = projPrefix base h y := by
              rw [← projPrefix_eq_init, projPrefix_comp]
            rwa [this]
          · rintro ⟨⟨y, hyC, rfl⟩, hyB⟩
            refine ⟨y, ⟨hyC, ?_⟩, rfl⟩
            have : projPrefix base hle (Fin.init y) = projPrefix base h y := by
              rw [← projPrefix_eq_init, projPrefix_comp]
            rwa [← this]
        rw [hR', hM']
        refine IsCylindricalOver.restrictAbove (h := hle)
          (isCylindricalOver_succ_succ.1 hcyl).2 ?_ (hprojR.symm ▸ hB'sub) hB'cell
        rintro _ ⟨C, hCM, rfl⟩
        have hlocC := (isLocallyCylindricalAbove_succ_iff hle C).1 (hM C hCM).1
        have hprojC : projSet base hle (Fin.init '' C) = projSet base h C := by
          have : Fin.init '' C = projSet (k + 1) (Nat.le_succ (k + 1)) C := by
            ext x; simp [projSet_eq_image, projPrefix_eq_init]
          rw [this, projSet_comp]
        exact ⟨hlocC.2, hprojC.trans ((hM C hCM).2.trans hprojR.symm)⟩
      · have heq : base = k + 2 := le_antisymm h (Nat.le_of_not_lt hlt)
        subst heq
        have hB'R : B' ⊆ R := by simpa using hB'sub
        have hR' : R ∩ projPrefix (k + 2) le_rfl ⁻¹' B' = B' := by
          ext x; simp only [mem_inter_iff, mem_preimage, projPrefix_self]
          exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hB'R hx, hx⟩⟩
        have hM' : (fun C ↦ C ∩ projPrefix (k + 2) le_rfl ⁻¹' B') '' M = {B'} := by
          ext E
          simp only [mem_image, mem_singleton_iff]
          constructor
          · rintro ⟨C, hCM, rfl⟩
            have hCR : C = R := by simpa using (hM C hCM).2
            rw [hCR, hR']
          · rintro rfl
            obtain ⟨x₀, hx₀⟩ := hB'cell.nonempty
            obtain ⟨C, hCM, _⟩ := mem_sUnion.1 (hMd.2.2.2 ▸ hB'R hx₀)
            have hCR : C = R := by simpa using (hM C hCM).2
            exact ⟨C, hCM, by rw [hCR, hR']⟩
        rw [hR', hM', image_singleton]
        have hcont : Continuous (Fin.init : (Fin (k + 2) → ℝ) → Fin (k + 1) → ℝ) :=
          continuous_pi fun j ↦ continuous_apply j.castSucc
        exact isCylindricalOver_singleton (hB'cell.image _ hcont.continuousOn)

/-- **Restriction of a NuCAD over `B` to a subcell `B' ⊆ B`** (key ingredient for Algorithm 5
Version B, `main.tex:851`): intersecting every cell of an `IsNuCADAboveOver base h R D` with
`projPrefix base h ⁻¹' B'` (for a nonempty connected rational-semialgebraic `B' ⊆ projSet base h R`)
yields an `IsNuCADAboveOver base h (R ∩ projPrefix base h ⁻¹' B')`. -/
theorem IsNuCADAboveOver.restrict {base i : ℕ} {h : base ≤ i} {R : Set (Fin i → ℝ)}
    {D : Set (Set (Fin i → ℝ))} (hn : IsNuCADAboveOver base h R D)
    {B' : Set (Fin base → ℝ)} (hB'sub : B' ⊆ projSet base h R) (hB'cell : IsCell B')
    (hB'semi : IsQSemialgebraic B') :
    IsNuCADAboveOver base h (R ∩ projPrefix base h ⁻¹' B')
      ((fun C ↦ C ∩ projPrefix base h ⁻¹' B') '' D) := by
  rcases isNuCADAboveOver_iff.1 hn with ⟨hA, hproj⟩
  clear hn
  revert hproj hB'sub
  induction hA with
  | @single R₀ hcell hsemi hloc =>
    intro hB'sub _
    obtain ⟨hproj', hcell', hloc'⟩ := hloc.restrict hB'sub hB'cell
    have hsemi' : IsQSemialgebraic (R₀ ∩ projPrefix base h ⁻¹' B') :=
      hsemi.inter (hB'semi.preimage_projPrefix h)
    refine isNuCADAboveOver_iff.2 ⟨?_, ?_⟩
    · rw [image_singleton]
      exact IsNuCADAbove.single hcell' hsemi' hloc'
    · intro E hE
      rw [image_singleton, mem_singleton_iff] at hE
      rw [hE]
  | @refine R₀ D₀ M sub hcyl hcells hsub hEq ih =>
    intro hB'sub hproj
    have hMd := isDecompositionOf_iff.1 hcyl.isDecompositionOf
    have hprojM (C : Set (Fin i → ℝ)) (hC : C ∈ M) : projSet base h C = projSet base h R₀ := by
      have hdecompC := isDecompositionOf_iff.1 (hsub C hC).isDecompositionOf
      have hCsub : C ⊆ R₀ := hMd.2.2.2 ▸ subset_sUnion_of_mem hC
      refine Subset.antisymm (image_mono hCsub) ?_
      obtain ⟨x, hxC⟩ := (hMd.2.1 C hC).nonempty
      obtain ⟨E, hEC, _⟩ := mem_sUnion.1 (hdecompC.2.2.2 ▸ hxC)
      have hED : E ∈ D₀ := hEq ▸ mem_iUnion₂.2 ⟨C, hC, hEC⟩
      have hEsub : E ⊆ C := hdecompC.2.2.2 ▸ subset_sUnion_of_mem hEC
      rw [← hproj E hED]
      exact image_mono hEsub
    have hcyl' := hcyl.restrictAbove (fun C hC ↦ ⟨(hcells C hC).2, hprojM C hC⟩) hB'sub hB'cell
    have hprojR' : projSet base h (R₀ ∩ projPrefix base h ⁻¹' B') = B' := by
      ext x
      simp only [projSet_eq_image, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, ⟨_, hyB⟩, rfl⟩; exact hyB
      · intro hxB
        obtain ⟨y, hyR, rfl⟩ := hB'sub hxB
        exact ⟨y, ⟨hyR, hxB⟩, rfl⟩
    let sub' : Set (Fin i → ℝ) → Set (Set (Fin i → ℝ)) := fun C' ↦
      ⋃ C ∈ {C ∈ M | C ∩ projPrefix base h ⁻¹' B' = C'},
        (fun E ↦ E ∩ projPrefix base h ⁻¹' B') '' sub C
    have hsub'_eq (C : Set (Fin i → ℝ)) (hC : C ∈ M) :
        sub' (C ∩ projPrefix base h ⁻¹' B') = (fun E ↦ E ∩ projPrefix base h ⁻¹' B') '' sub C := by
      ext E'
      simp only [sub', mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨C₁, ⟨hC₁M, hEqC⟩, hE'⟩
        have hCeq : C₁ = C := by
          by_contra hne
          have hdisj : Disjoint C₁ C := hMd.2.2.1 hC₁M hC hne
          have hne' : (C ∩ projPrefix base h ⁻¹' B').Nonempty :=
            ((hcells C hC).2.restrict (hprojM C hC ▸ hB'sub) hB'cell).2.1.nonempty
          obtain ⟨y, hyC, hyB⟩ := hne'
          have hmem : y ∈ C₁ ∩ projPrefix base h ⁻¹' B' := hEqC.symm ▸ ⟨hyC, hyB⟩
          exact disjoint_left.1 hdisj hmem.1 hyC
        rwa [← hCeq]
      · intro hE'
        exact ⟨C, ⟨hC, rfl⟩, hE'⟩
    have hNuCAD' : IsNuCADAbove base h (R₀ ∩ projPrefix base h ⁻¹' B')
        ((fun C ↦ C ∩ projPrefix base h ⁻¹' B') '' D₀) := by
      refine IsNuCADAbove.refine ((fun C ↦ C ∩ projPrefix base h ⁻¹' B') '' M) sub' hcyl' ?_ ?_ ?_
      · rintro _ ⟨C, hC, rfl⟩
        exact ⟨(hcells C hC).1.inter (hB'semi.preimage_projPrefix h),
          ((hcells C hC).2.restrict (hprojM C hC ▸ hB'sub) hB'cell).2.2⟩
      · rintro _ ⟨C, hC, rfl⟩
        rw [hsub'_eq C hC]
        exact (isNuCADAboveOver_iff.1 (ih C hC (hprojM C hC ▸ hB'sub) fun E hEC ↦
          (hproj E (hEq ▸ mem_iUnion₂.2 ⟨C, hC, hEC⟩)).trans (hprojM C hC).symm)).1
      · ext E'
        simp only [mem_image, mem_iUnion₂]
        constructor
        · rintro ⟨E, hED, rfl⟩
          rw [hEq] at hED
          obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hED
          refine ⟨C ∩ projPrefix base h ⁻¹' B', ⟨C, hC, rfl⟩, ?_⟩
          rw [hsub'_eq C hC]
          exact ⟨E, hEC, rfl⟩
        · rintro ⟨_, ⟨C, hC, rfl⟩, hE'⟩
          rw [hsub'_eq C hC] at hE'
          obtain ⟨E, hEC, rfl⟩ := hE'
          exact ⟨E, hEq ▸ mem_iUnion₂.2 ⟨C, hC, hEC⟩, rfl⟩
    refine isNuCADAboveOver_iff.2 ⟨hNuCAD', ?_⟩
    rintro _ ⟨E, hED, rfl⟩
    rw [hEq] at hED
    obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hED
    have hih := (isNuCADAboveOver_iff.1 (ih C hC (hprojM C hC ▸ hB'sub) fun E₁ hE₁ ↦
      (hproj E₁ (hEq ▸ mem_iUnion₂.2 ⟨C, hC, hE₁⟩)).trans (hprojM C hC).symm)).2 _ ⟨E, hEC, rfl⟩
    have hprojC' : projSet base h (C ∩ projPrefix base h ⁻¹' B') = B' :=
      ((hcells C hC).2.restrict (hprojM C hC ▸ hB'sub) hB'cell).1
    rw [hih, hprojC', hprojR']

end Papers.arxiv_2508_00505
