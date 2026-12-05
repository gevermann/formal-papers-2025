module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.AmalgamFunctoriality
public import Papers.arxiv_2502_14813.HyperbolicExamples
public import Papers.arxiv_2502_14813.RealIntervalTreeExamples
import Mathlib.NumberTheory.Real.Irrational

/-!
# Stationary Independence Relations: Invariance, Symmetry, Existence, and Stationarity

Formalizes boundary cases, axioms (1), (3), (4), and (5) of Proposition 5.2,
unconditional nontrivial witnesses, and infinite-class counterexamples for Corollary 5.1 and
Proposition 5.2 of Katrin Tent,
*On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`):
- Boundary cases: `markedStationaryIndep_empty_left`, `markedStationaryIndep_empty_right` and
  `stationaryIndep_empty_left`, `stationaryIndep_empty_right`.
- Automorphism invariance (`\label{prop:SIR}` (1)): `MarkedStationaryIndep.map_aut`,
  `markedStationaryIndep_map_aut_iff`, `StationaryIndep.map_aut`, `stationaryIndep_map_aut_iff`
  (without finiteness assumptions on `C₀`).
- Symmetry (`\label{prop:SIR}` (3)): `markedStationaryIndep_comm`, `stationaryIndep_comm`
  (without finiteness assumptions on `C₀`).
- Existence (`\label{prop:SIR}` (4)): `exists_markedStationaryIndep`, `exists_stationaryIndep`.
- Stationarity (`\label{prop:SIR}` (5)): `MarkedStationaryIndep.iso_union`,
  `StationaryIndep.iso_union`.
- Unconditional witnesses: `exists_nontrivial_stationaryIndep_finiteRatDist`,
  `exists_nontrivial_stationaryIndep`.
- Infinite-class counterexamples: `not_markedClosure_mem_distinguished_realIntervalHyperbolicLimit`,
  `exists_isMarkedDeltaClass_not_markedClosure_mem`,
  `exists_isMarkedDeltaClass_not_exists_stationaryIndep`,
  `exists_isMarkedDeltaClass_not_stationaryIndep_mono_right`.

## Main declarations

- `markedStationaryIndep_empty_left`, `markedStationaryIndep_empty_right`,
  `MarkedStationaryIndep.map_aut`, `markedStationaryIndep_map_aut_iff`,
  `markedStationaryIndep_comm`, `exists_markedStationaryIndep`, `MarkedStationaryIndep.iso_union`
- `stationaryIndep_empty_left`, `stationaryIndep_empty_right`, `StationaryIndep.map_aut`,
  `stationaryIndep_map_aut_iff`, `stationaryIndep_comm`, `exists_stationaryIndep`,
  `StationaryIndep.iso_union`
- `exists_nontrivial_stationaryIndep_finiteRatDist`, `exists_nontrivial_stationaryIndep`,
  `not_markedClosure_mem_distinguished_realIntervalHyperbolicLimit`,
  `exists_isMarkedDeltaClass_not_markedClosure_mem`,
  `exists_isMarkedDeltaClass_not_exists_stationaryIndep`,
  `exists_isMarkedDeltaClass_not_stationaryIndep_mono_right`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{cor: marked closure}`, `\label{prop:SIR}` (1), (2), (3), (4), (5).

## Formalization Notes

- `\label{cor: marked closure}` (`hyperbolicUrysohn.tex:601-604`) and `\label{prop:SIR}`
  (`hyperbolicUrysohn.tex:614-627`) fail for general `IsMarkedDeltaClass δ C₀` when infinite
  spaces belong to `C₀` (disproved on `realIntervalHyperbolicLimit hδ` from Example 3.17(iii));
  see `README.md#formalization-notes` item 8.
-/

public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

universe u

/-! ### General Engine for `MarkedStationaryIndep` -/

section MarkedStationaryIndepBasic

variable {M : MarkedMetricSpace.{u}} {δ : ℝ}

/-- Empty left set is always stationary independent from `C` over any finite nonempty `B`. -/
lemma markedStationaryIndep_empty_left
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished)
    {B C : Set M} (hBfin : B.Finite) (hBne : B.Nonempty) (hCfin : C.Finite) :
    MarkedStationaryIndep hdc ∅ B C := by
  have hUnion : markedClosure M (∅ ∪ B ∪ C) =
      markedClosure M (∅ ∪ B) ∪ markedClosure M (B ∪ C) := by
    rw [Set.empty_union, Set.union_eq_right.mpr (markedClosure_mono Set.subset_union_left)]
  rw [markedStationaryIndep_iff_dist_eq hdc hmem]
  refine ⟨Set.finite_empty, hBfin, hBne, hCfin, hUnion, fun hB_dc ↦ ⟨?_, ?_⟩⟩
  · intro x hx y _
    rw [Set.empty_union] at hx
    have hgx : Metric.gate (markedClosure M B) hB_dc.isGated x = x :=
      Metric.gate_of_mem hB_dc.isGated hx
    rw [hgx, dist_self, zero_add, dist_comm x y]
    have h := Metric.dist_eq_dist_gate_add (markedClosure M B) hB_dc.isGated y hx
    rw [dist_comm y (Metric.gate (markedClosure M B) hB_dc.isGated y),
      dist_comm (Metric.gate (markedClosure M B) hB_dc.isGated y) x] at h
    linarith
  · intro hB hEB hBC T
    let eR := markedClosureAmalgamInr hdc hB hEB hBC
    have hSurj : Surjective eR := fun z ↦ by
      rcases markedClosureAmalgam_union_eq_univ hdc hB hEB hBC z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · have hx : x.1 ∈ markedClosure M B := by simpa [Set.empty_union] using x.2
        exact ⟨restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left) ⟨x.1, hx⟩,
          (markedClosureAmalgamInl_comp_eq_inr_comp hdc hB hEB hBC ⟨x.1, hx⟩).symm⟩
      · exact ⟨y, rfl⟩
    exact glue_distinguished_of_iso_surj hBC eR hSurj
      (markedClosureAmalgamGlue hdc hB hEB hBC) (markedClosureAmalgamGlue_inr hdc hB hEB hBC) T

/-- Empty right set is always stationary independent from `A` over any finite nonempty `B`. -/
lemma markedStationaryIndep_empty_right
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished)
    {A B : Set M} (hAfin : A.Finite) (hBfin : B.Finite) (hBne : B.Nonempty) :
    MarkedStationaryIndep hdc A B ∅ := by
  have hUnion : markedClosure M (A ∪ B ∪ ∅) =
      markedClosure M (A ∪ B) ∪ markedClosure M (B ∪ ∅) := by
    rw [Set.union_empty, Set.union_empty,
      Set.union_eq_left.mpr (markedClosure_mono Set.subset_union_right)]
  rw [markedStationaryIndep_iff_dist_eq hdc hmem]
  refine ⟨hAfin, hBfin, hBne, Set.finite_empty, hUnion, fun hB_dc ↦ ⟨?_, ?_⟩⟩
  · intro x _ y hy
    rw [Set.union_empty] at hy
    have hgy : Metric.gate (markedClosure M B) hB_dc.isGated y = y :=
      Metric.gate_of_mem hB_dc.isGated hy
    rw [hgy, dist_self, add_zero]
    exact Metric.dist_eq_dist_gate_add (markedClosure M B) hB_dc.isGated x hy
  · intro hB hAB hBE T
    let eL := markedClosureAmalgamInl hdc hB hAB hBE
    have hSurj : Surjective eL := fun z ↦ by
      rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBE z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨x, rfl⟩
      · have hy : y.1 ∈ markedClosure M B := by simpa [Set.union_empty] using y.2
        exact ⟨restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right) ⟨y.1, hy⟩,
          markedClosureAmalgamInl_comp_eq_inr_comp hdc hB hAB hBE ⟨y.1, hy⟩⟩
    exact glue_distinguished_of_iso_surj hAB eL hSurj
      (markedClosureAmalgamGlue hdc hB hAB hBE) (markedClosureAmalgamGlue_inl hdc hB hAB hBE) T

/-- **Proposition 5.2 (1)**: automorphism invariance of
`MarkedStationaryIndep`. -/
theorem MarkedStationaryIndep.map_aut
    {hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S}
    {A B C : Set M} (hInd : MarkedStationaryIndep hdc A B C)
    (σ : MarkedMetricIso M M) :
    MarkedStationaryIndep hdc (σ '' A) (σ '' B) (σ '' C) := by
  rw [markedStationaryIndep_iff] at hInd ⊢
  rcases hInd with ⟨hAfin, hBfin, hBne, hCfin, hB, hAB, hBC, hABC, φ, hφL, hφR⟩
  have hEqB : σ '' markedClosure M B = markedClosure M (σ '' B) :=
    (markedClosure_image_aut σ B).symm
  have hEqAB : σ '' markedClosure M (A ∪ B) = markedClosure M (σ '' A ∪ σ '' B) := by
    rw [← Set.image_union, markedClosure_image_aut]
  have hEqBC : σ '' markedClosure M (B ∪ C) = markedClosure M (σ '' B ∪ σ '' C) := by
    rw [← Set.image_union, markedClosure_image_aut]
  have hEqABC : σ '' markedClosure M (A ∪ B ∪ C) =
      markedClosure M (σ '' A ∪ σ '' B ∪ σ '' C) := by
    rw [← Set.image_union, ← Set.image_union, markedClosure_image_aut]
  have hσB : markedClosure M (σ '' B) ∈ M.distinguished :=
    hEqB ▸ (σ.image_mem_distinguished_iff _).mpr hB
  have hσAB : markedClosure M (σ '' A ∪ σ '' B) ∈ M.distinguished :=
    hEqAB ▸ (σ.image_mem_distinguished_iff _).mpr hAB
  have hσBC : markedClosure M (σ '' B ∪ σ '' C) ∈ M.distinguished :=
    hEqBC ▸ (σ.image_mem_distinguished_iff _).mpr hBC
  have hσABC : markedClosure M (σ '' A ∪ σ '' B ∪ σ '' C) ∈ M.distinguished :=
    hEqABC ▸ (σ.image_mem_distinguished_iff _).mpr hABC
  let φB := (restrictAutIso M σ hB).trans (restrictCongrEq M _ hσB hEqB)
  let φAB := (restrictAutIso M σ hAB).trans (restrictCongrEq M _ hσAB hEqAB)
  let φBC := (restrictAutIso M σ hBC).trans (restrictCongrEq M _ hσBC hEqBC)
  let φABC := (restrictAutIso M σ hABC).trans (restrictCongrEq M _ hσABC hEqABC)
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBC
    (markedClosure_mono Set.subset_union_left)
  have hj₁ := range_restrictInclEmb_deltaClosed_of hdc hσB hσAB
    (markedClosure_mono Set.subset_union_right)
  have hj₂ := range_restrictInclEmb_deltaClosed_of hdc hσB hσBC
    (markedClosure_mono Set.subset_union_left)
  let α := canonicalAmalgamMarkedCongr hA₁ hA₂ hj₁ hj₂ φB φAB φBC
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨hAfin.image σ, hBfin.image σ, hBne.image σ, hCfin.image σ,
    hσB, hσAB, hσBC, hσABC, α.symm.trans (φ.trans φABC), fun x ↦ ?_, fun y ↦ ?_⟩
  · have hα_inl : α (markedClosureAmalgamInl hdc hB hAB hBC (φAB.symm x)) =
        markedClosureAmalgamInl hdc hσB hσAB hσBC x := by
      have h1 := canonicalAmalgamMarkedCongr_inl hA₁ hA₂ hj₁ hj₂ φB φAB φBC
        (fun _ ↦ rfl) (fun _ ↦ rfl) (φAB.symm x)
      rwa [φAB.apply_symm_apply] at h1
    have hα_symm : α.symm (markedClosureAmalgamInl hdc hσB hσAB hσBC x) =
        markedClosureAmalgamInl hdc hB hAB hBC (φAB.symm x) :=
      α.injective ((α.apply_symm_apply _).trans hα_inl.symm)
    change (φABC (φ (α.symm (markedClosureAmalgamInl hdc hσB hσAB hσBC x)))).1 = x.1
    rw [hα_symm]
    change σ (φ (markedClosureAmalgamInl hdc hB hAB hBC (φAB.symm x))).1 = x.1
    rw [hφL (φAB.symm x)]
    exact congrArg Subtype.val (φAB.apply_symm_apply x)
  · have hα_inr : α (markedClosureAmalgamInr hdc hB hAB hBC (φBC.symm y)) =
        markedClosureAmalgamInr hdc hσB hσAB hσBC y := by
      have h1 := canonicalAmalgamMarkedCongr_inr hA₁ hA₂ hj₁ hj₂ φB φAB φBC
        (fun _ ↦ rfl) (fun _ ↦ rfl) (φBC.symm y)
      rwa [φBC.apply_symm_apply] at h1
    have hα_symm : α.symm (markedClosureAmalgamInr hdc hσB hσAB hσBC y) =
        markedClosureAmalgamInr hdc hB hAB hBC (φBC.symm y) :=
      α.injective ((α.apply_symm_apply _).trans hα_inr.symm)
    change (φABC (φ (α.symm (markedClosureAmalgamInr hdc hσB hσAB hσBC y)))).1 = y.1
    rw [hα_symm]
    change σ (φ (markedClosureAmalgamInr hdc hB hAB hBC (φBC.symm y))).1 = y.1
    rw [hφR (φBC.symm y)]
    exact congrArg Subtype.val (φBC.apply_symm_apply y)

/-- Equivalence form of automorphism invariance (`\label{prop:SIR}` (1)). -/
theorem markedStationaryIndep_map_aut_iff
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    {A B C : Set M} (σ : MarkedMetricIso M M) :
    MarkedStationaryIndep hdc (σ '' A) (σ '' B) (σ '' C) ↔ MarkedStationaryIndep hdc A B C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_aut σ⟩
  have h1 := h.map_aut σ.symm
  have hImg : ∀ S : Set M, σ.symm '' (σ '' S) = S := fun S ↦ by
    ext x; simp [σ.symm_apply_apply]
  rwa [hImg A, hImg B, hImg C] at h1

private lemma markedStationaryIndep_symm
    {hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S}
    {A B C : Set M} (hInd : MarkedStationaryIndep hdc A B C) :
    MarkedStationaryIndep hdc C B A := by
  rw [markedStationaryIndep_iff] at hInd ⊢
  rcases hInd with ⟨hAfin, hBfin, hBne, hCfin, hB, hAB, hBC, hABC, φ, hφL, hφR⟩
  have hEqCB : B ∪ C = C ∪ B := Set.union_comm B C
  have hEqBA : A ∪ B = B ∪ A := Set.union_comm A B
  have hEqCBA : A ∪ B ∪ C = C ∪ B ∪ A := by ext z; simp only [Set.mem_union]; tauto
  have hCB : markedClosure M (C ∪ B) ∈ M.distinguished := hEqCB ▸ hBC
  have hBA : markedClosure M (B ∪ A) ∈ M.distinguished := hEqBA ▸ hAB
  have hCBA : markedClosure M (C ∪ B ∪ A) ∈ M.distinguished := hEqCBA ▸ hABC
  let j₁ := restrictInclEmb M hB hCB (markedClosure_mono Set.subset_union_right)
  let j₂ := restrictInclEmb M hB hBA (markedClosure_mono Set.subset_union_left)
  have hj₁ := range_restrictInclEmb_deltaClosed_of hdc hB hCB
    (markedClosure_mono Set.subset_union_right)
  have hj₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBA
    (markedClosure_mono Set.subset_union_left)
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBC
    (markedClosure_mono Set.subset_union_left)
  let φB := restrictCongrEq M hB hB rfl
  let φCB := restrictCongrEq M hCB hBC (congrArg (markedClosure M) hEqCB.symm)
  let φBA := restrictCongrEq M hBA hAB (congrArg (markedClosure M) hEqBA.symm)
  let φCBA := restrictCongrEq M hABC hCBA (congrArg (markedClosure M) hEqCBA)
  let ψ₁ := canonicalAmalgamMarkedSwap j₁ j₂ hj₁ hj₂
  let ψ₂ := canonicalAmalgamMarkedCongr hj₂ hj₁ hA₁ hA₂ φB φBA φCB
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨hCfin, hBfin, hBne, hAfin, hB, hCB, hBA, hCBA,
    (ψ₁.trans ψ₂).trans (φ.trans φCBA), fun x ↦ ?_, fun y ↦ ?_⟩
  · have h1 : ψ₁ (markedClosureAmalgamInl hdc hB hCB hBA x) =
        CanonicalAmalgam.inr hj₂.isGated hj₁.isGated (canonicalAmalgamBridge j₂ j₁) x :=
      canonicalAmalgamMarkedSwap_inl j₁ j₂ hj₁ hj₂ x
    have h2 : ψ₂ (CanonicalAmalgam.inr hj₂.isGated hj₁.isGated
          (canonicalAmalgamBridge j₂ j₁) x) =
        markedClosureAmalgamInr hdc hB hAB hBC (φCB x) :=
      canonicalAmalgamMarkedCongr_inr hj₂ hj₁ hA₁ hA₂ φB φBA φCB (fun _ ↦ rfl) (fun _ ↦ rfl) x
    change (φCBA (φ (ψ₂ (ψ₁ (markedClosureAmalgamInl hdc hB hCB hBA x))))).1 = x.1
    rw [h1, h2]
    exact hφR (φCB x)
  · have h1 : ψ₁ (markedClosureAmalgamInr hdc hB hCB hBA y) = CanonicalAmalgam.inl y :=
      canonicalAmalgamMarkedSwap_inr j₁ j₂ hj₁ hj₂ y
    have h2 : ψ₂ (CanonicalAmalgam.inl y) =
        markedClosureAmalgamInl hdc hB hAB hBC (φBA y) :=
      canonicalAmalgamMarkedCongr_inl hj₂ hj₁ hA₁ hA₂ φB φBA φCB (fun _ ↦ rfl) (fun _ ↦ rfl) y
    change (φCBA (φ (ψ₂ (ψ₁ (markedClosureAmalgamInr hdc hB hCB hBA y))))).1 = y.1
    rw [h1, h2]
    exact hφL (φBA y)

/-- **Proposition 5.2 (3)**: symmetry of `MarkedStationaryIndep`. -/
theorem markedStationaryIndep_comm
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    {A B C : Set M} :
    MarkedStationaryIndep hdc A B C ↔ MarkedStationaryIndep hdc C B A :=
  ⟨markedStationaryIndep_symm, markedStationaryIndep_symm⟩

/-- **Proposition 5.2 (4)**: existence of an independent realization over
$\mathrm{cl}(B)$ fixing $\mathrm{cl}(B)$ pointwise. -/
theorem exists_markedStationaryIndep {C : Set MarkedMetricSpace.{u}}
    (hL : IsMarkedFraisseLimit C M)
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hfin : ∀ S ∈ M.distinguished, S.Finite)
    {A B P : Set M} (hAfin : A.Finite) (hBfin : B.Finite) (hBne : B.Nonempty) (hPfin : P.Finite)
    (hAmalg : ∀ (hB : markedClosure M B ∈ M.distinguished)
        (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
        (hBP : markedClosure M (B ∪ P) ∈ M.distinguished),
        markedClosureAmalgam hdc hB hAB hBP ∈ C) :
    ∃ (A' : Set M)
      (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
      (hA'B : markedClosure M (A' ∪ B) ∈ M.distinguished)
      (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
        (M.restrict (markedClosure M (A' ∪ B)) hA'B)),
      A'.Finite ∧ (∀ b : markedClosure M B,
        (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) ∧
      MarkedStationaryIndep hdc A' B P := by
  obtain ⟨hB, hAB, hBP, -⟩ := markedClosure_quad_mem_distinguished
    (markedClosure_mem_distinguished_of_finite hL hfin) hAfin hBfin hBne hPfin
  let D := markedClosureAmalgam hdc hB hAB hBP
  let eL := markedClosureAmalgamInl hdc hB hAB hBP
  let eR := markedClosureAmalgamInr hdc hB hAB hBP
  obtain ⟨k, hk⟩ := hL.exists_emb_extending _ hBP D (hAmalg hB hAB hBP) eR
  let A' : Set M := Set.range (k.comp eL)
  have hA'fin : A'.Finite := by
    have _ : Finite (M.restrict (markedClosure M (A ∪ B)) hAB) := (hfin _ hAB).to_subtype
    exact Set.finite_range (k.comp eL)
  have hA'mem : A' ∈ M.distinguished := (k.comp eL).range_mem_distinguished
  have heL_comp : ∀ b : M.restrict (markedClosure M B) hB,
      eL ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩ =
        eR ⟨b.1, markedClosure_mono Set.subset_union_left b.2⟩ :=
    markedClosureAmalgamInl_comp_eq_inr_comp hdc hB hAB hBP
  have hBsubA' : markedClosure M B ⊆ A' := fun b hb ↦ by
    refine ⟨⟨b, markedClosure_mono Set.subset_union_right hb⟩, ?_⟩
    change k (eL ⟨b, markedClosure_mono Set.subset_union_right hb⟩) = b
    rw [heL_comp ⟨b, hb⟩]
    exact hk ⟨b, markedClosure_mono Set.subset_union_left hb⟩
  have hA'B_eq : markedClosure M (A' ∪ B) = A' :=
    Subset.antisymm
      (markedClosure_subset hA'mem
        (Set.union_subset Subset.rfl ((subset_markedClosure B).trans hBsubA')))
      (Set.subset_union_left.trans (subset_markedClosure (A' ∪ B)))
  have hA'B : markedClosure M (A' ∪ B) ∈ M.distinguished := hA'B_eq.symm ▸ hA'mem
  let φ := (k.comp eL).toIsoRestrict.trans (restrictCongrEq M hA'mem hA'B hA'B_eq.symm)
  have hFix : ∀ b : markedClosure M B,
      (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1 := fun b ↦ by
    change k (eL ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩) = b.1
    rw [heL_comp ⟨b.1, b.2⟩]
    exact hk ⟨b.1, markedClosure_mono Set.subset_union_left b.2⟩
  have hRange_k : Set.range k = A' ∪ markedClosure M (B ∪ P) := by
    ext z; constructor
    · rintro ⟨w, rfl⟩
      rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBP w with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · have hky : k (markedClosureAmalgamInr hdc hB hAB hBP y) = y.1 := hk ⟨y.1, y.2⟩
        exact Or.inr (hky ▸ y.2)
    · rintro (⟨x, rfl⟩ | hy)
      · exact ⟨eL x, rfl⟩
      · exact ⟨eR ⟨z, hy⟩, hk ⟨z, hy⟩⟩
  have hA'BP_eq : markedClosure M (A' ∪ B ∪ P) = Set.range k := by
    refine (eq_markedClosure_of_least k.range_mem_distinguished ?_ ?_).symm
    · rintro z ((hz | hz) | hz)
      · rw [hRange_k]; exact Or.inl hz
      · rw [hRange_k]; exact Or.inr (subset_markedClosure _ (Or.inl hz))
      · rw [hRange_k]; exact Or.inr (subset_markedClosure _ (Or.inr hz))
    · intro K hK hSub
      rw [hRange_k]
      refine Set.union_subset (fun z hz ↦ hSub (Or.inl (Or.inl hz))) ?_
      exact markedClosure_subset hK fun z hz ↦
        hz.elim (fun h ↦ hSub (Or.inl (Or.inr h))) (fun h ↦ hSub (Or.inr h))
  have hA'BP : markedClosure M (A' ∪ B ∪ P) ∈ M.distinguished :=
    hA'BP_eq ▸ k.range_mem_distinguished
  let k' := k.toIsoRestrict.trans (restrictCongrEq M k.range_mem_distinguished hA'BP hA'BP_eq.symm)
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBP
    (markedClosure_mono Set.subset_union_left)
  have hA₁' := range_restrictInclEmb_deltaClosed_of hdc hB hA'B
    (markedClosure_mono Set.subset_union_right)
  have hA₂' := range_restrictInclEmb_deltaClosed_of hdc hB hBP
    (markedClosure_mono Set.subset_union_left)
  have hc₁ : ∀ b, φ (restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right) b) =
      restrictInclEmb M hB hA'B (markedClosure_mono Set.subset_union_right) b :=
    fun b ↦ Subtype.ext (hFix ⟨b.1, b.2⟩)
  have hc₂ : ∀ b, (MarkedMetricIso.refl _)
      (restrictInclEmb M hB hBP (markedClosure_mono Set.subset_union_left) b) =
      restrictInclEmb M hB hBP (markedClosure_mono Set.subset_union_left) b := fun _ ↦ rfl
  let ψCongr := canonicalAmalgamMarkedCongr hA₁ hA₂ hA₁' hA₂' (.refl _) φ (.refl _) hc₁ hc₂
  let Φ : MarkedMetricIso (markedClosureAmalgam hdc hB hA'B hBP)
      (M.restrict (markedClosure M (A' ∪ B ∪ P)) hA'BP) :=
    ψCongr.symm.trans k'
  refine ⟨A', hAB, hA'B, φ, hA'fin, hFix, hA'fin, hBfin, hBne, hPfin, hB, hA'B, hBP, hA'BP, Φ,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx := canonicalAmalgamMarkedCongr_inl hA₁ hA₂ hA₁' hA₂' (.refl _) φ (.refl _) hc₁ hc₂
      (φ.symm x)
    have hPre : ψCongr.symm (markedClosureAmalgamInl hdc hB hA'B hBP x) = eL (φ.symm x) := by
      apply ψCongr.injective
      refine (ψCongr.apply_symm_apply _).trans ?_
      have hx' : ψCongr (eL (φ.symm x)) =
          markedClosureAmalgamInl hdc hB hA'B hBP (φ (φ.symm x)) := hx
      rw [hx', φ.apply_symm_apply]
    change (k' (ψCongr.symm (markedClosureAmalgamInl hdc hB hA'B hBP x))).1 = x.1
    rw [hPre]
    have hkeL : (k' (eL (φ.symm x))).1 = (φ (φ.symm x)).1 := rfl
    rw [hkeL, φ.apply_symm_apply]
  · have hy := canonicalAmalgamMarkedCongr_inr hA₁ hA₂ hA₁' hA₂' (.refl _) φ (.refl _) hc₁ hc₂ y
    have hPre : ψCongr.symm (markedClosureAmalgamInr hdc hB hA'B hBP y) = eR y := by
      apply ψCongr.injective
      exact (ψCongr.apply_symm_apply _).trans hy.symm
    change (k' (ψCongr.symm (markedClosureAmalgamInr hdc hB hA'B hBP y))).1 = y.1
    rw [hPre]
    exact hk ⟨y.1, y.2⟩

/-- **Proposition 5.2 (5)**: stationarity of `MarkedStationaryIndep`
(uniqueness of independent realizations over $\mathrm{cl}(B)$). -/
theorem MarkedStationaryIndep.iso_union
    {hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S}
    {A B C D : Set M}
    {hAB : markedClosure M (A ∪ B) ∈ M.distinguished}
    {hDB : markedClosure M (D ∪ B) ∈ M.distinguished}
    (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
      (M.restrict (markedClosure M (D ∪ B)) hDB))
    (hFix : ∀ b : markedClosure M B,
      (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1)
    (hAC : MarkedStationaryIndep hdc A B C)
    (hDC : MarkedStationaryIndep hdc D B C) :
    ∃ (hABC : markedClosure M (A ∪ B ∪ C) ∈ M.distinguished)
      (hDBC : markedClosure M (D ∪ B ∪ C) ∈ M.distinguished)
      (ψ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)
        (M.restrict (markedClosure M (D ∪ B ∪ C)) hDBC)),
      (∀ x : markedClosure M (A ∪ B),
        (ψ ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩).1 = (φ x).1) ∧
      (∀ y : markedClosure M (B ∪ C),
        (ψ ⟨y.1, markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right) y.2⟩).1 =
          y.1) := by
  rcases hAC with ⟨_, _, _, _, hB₁, hAB₁, hBC₁, hABC, Φ₁, hΦ₁L, hΦ₁R⟩
  rcases hDC with ⟨_, _, _, _, hB₂, hDB₂, hBC₂, hDBC, Φ₂, hΦ₂L, hΦ₂R⟩
  let φ' := ((restrictCongrEq M hAB₁ hAB rfl).trans φ).trans (restrictCongrEq M hDB hDB₂ rfl)
  let φB := restrictCongrEq M hB₁ hB₂ rfl
  let φBC := restrictCongrEq M hBC₁ hBC₂ rfl
  have hc₁ : ∀ b, φ' (restrictInclEmb M hB₁ hAB₁ (markedClosure_mono Set.subset_union_right) b) =
      restrictInclEmb M hB₂ hDB₂ (markedClosure_mono Set.subset_union_right) (φB b) :=
    fun b ↦ Subtype.ext (hFix ⟨b.1, b.2⟩)
  have hc₂ : ∀ b, φBC (restrictInclEmb M hB₁ hBC₁ (markedClosure_mono Set.subset_union_left) b) =
      restrictInclEmb M hB₂ hBC₂ (markedClosure_mono Set.subset_union_left) (φB b) := fun _ ↦ rfl
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB₁ hAB₁
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB₁ hBC₁
    (markedClosure_mono Set.subset_union_left)
  have hB₁' := range_restrictInclEmb_deltaClosed_of hdc hB₂ hDB₂
    (markedClosure_mono Set.subset_union_right)
  have hB₂' := range_restrictInclEmb_deltaClosed_of hdc hB₂ hBC₂
    (markedClosure_mono Set.subset_union_left)
  let ψCongr := canonicalAmalgamMarkedCongr hA₁ hA₂ hB₁' hB₂' φB φ' φBC hc₁ hc₂
  let ψ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)
      (M.restrict (markedClosure M (D ∪ B ∪ C)) hDBC) :=
    (Φ₁.symm.trans ψCongr).trans Φ₂
  refine ⟨hABC, hDBC, ψ, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx₁ : Φ₁.symm ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩ =
        markedClosureAmalgamInl hdc hB₁ hAB₁ hBC₁ ⟨x.1, x.2⟩ := by
      apply Φ₁.injective
      exact (Φ₁.apply_symm_apply _).trans (Subtype.ext (hΦ₁L ⟨x.1, x.2⟩).symm)
    have hx₂ := canonicalAmalgamMarkedCongr_inl hA₁ hA₂ hB₁' hB₂' φB φ' φBC hc₁ hc₂ ⟨x.1, x.2⟩
    change (Φ₂ (ψCongr (Φ₁.symm ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩))).1 = (φ x).1
    rw [hx₁]
    have hx₂' : ψCongr (markedClosureAmalgamInl hdc hB₁ hAB₁ hBC₁ ⟨x.1, x.2⟩) =
        markedClosureAmalgamInl hdc hB₂ hDB₂ hBC₂ (φ' ⟨x.1, x.2⟩) := hx₂
    rw [hx₂']
    exact hΦ₂L (φ' ⟨x.1, x.2⟩)
  · have hy₁ : Φ₁.symm ⟨y.1, markedClosure_mono
          (Set.union_assoc A B C ▸ Set.subset_union_right) y.2⟩ =
        markedClosureAmalgamInr hdc hB₁ hAB₁ hBC₁ ⟨y.1, y.2⟩ := by
      apply Φ₁.injective
      exact (Φ₁.apply_symm_apply _).trans (Subtype.ext (hΦ₁R ⟨y.1, y.2⟩).symm)
    have hy₂ := canonicalAmalgamMarkedCongr_inr hA₁ hA₂ hB₁' hB₂' φB φ' φBC hc₁ hc₂ ⟨y.1, y.2⟩
    change (Φ₂ (ψCongr (Φ₁.symm _))).1 = y.1
    rw [hy₁]
    have hy₂' : ψCongr (markedClosureAmalgamInr hdc hB₁ hAB₁ hBC₁ ⟨y.1, y.2⟩) =
        markedClosureAmalgamInr hdc hB₂ hDB₂ hBC₂ (φBC ⟨y.1, y.2⟩) := hy₂
    rw [hy₂']
    exact hΦ₂R (φBC ⟨y.1, y.2⟩)

end MarkedStationaryIndepBasic

/-! ### Specialization to `markedHyperbolicLimit hC₀` -/

section MarkedLimitSIRBasic

variable {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}} (hC₀ : IsMarkedDeltaClass δ C₀)

/-- Empty left set is always independent of `C` over any finite nonempty `B`. -/
lemma stationaryIndep_empty_left (hfin : ∀ M ∈ C₀, Finite M)
    {B C : Set (markedHyperbolicLimit hC₀)}
    (hBfin : B.Finite) (hBne : B.Nonempty) (hCfin : C.Finite) :
    StationaryIndep hC₀ ∅ B C :=
  markedStationaryIndep_empty_left (limit_props hC₀).2.2
    (markedClosure_mem_distinguished_limit hC₀ hfin) hBfin hBne hCfin

/-- Empty right set is always independent of `A` over any finite nonempty `B`. -/
lemma stationaryIndep_empty_right (hfin : ∀ M ∈ C₀, Finite M)
    {A B : Set (markedHyperbolicLimit hC₀)}
    (hAfin : A.Finite) (hBfin : B.Finite) (hBne : B.Nonempty) :
    StationaryIndep hC₀ A B ∅ :=
  markedStationaryIndep_empty_right (limit_props hC₀).2.2
    (markedClosure_mem_distinguished_limit hC₀ hfin) hAfin hBfin hBne

/-- **Proposition 5.2 (1)**: invariance of `StationaryIndep` under marked
automorphisms of `markedHyperbolicLimit hC₀`. -/
theorem StationaryIndep.map_aut
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hInd : StationaryIndep hC₀ A B C)
    (σ : MarkedMetricIso (markedHyperbolicLimit hC₀) (markedHyperbolicLimit hC₀)) :
    StationaryIndep hC₀ (σ '' A) (σ '' B) (σ '' C) :=
  MarkedStationaryIndep.map_aut hInd σ

/-- Equivalence form of automorphism invariance (`\label{prop:SIR}` (1)). -/
theorem stationaryIndep_map_aut_iff
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (σ : MarkedMetricIso (markedHyperbolicLimit hC₀) (markedHyperbolicLimit hC₀)) :
    StationaryIndep hC₀ (σ '' A) (σ '' B) (σ '' C) ↔ StationaryIndep hC₀ A B C :=
  markedStationaryIndep_map_aut_iff (limit_props hC₀).2.2 σ

/-- **Proposition 5.2 (3)**: symmetry of `StationaryIndep`. -/
theorem stationaryIndep_comm
    {A B C : Set (markedHyperbolicLimit hC₀)} :
    StationaryIndep hC₀ A B C ↔ StationaryIndep hC₀ C B A :=
  markedStationaryIndep_comm (limit_props hC₀).2.2

/-- **Proposition 5.2 (4)**: existence of an independent realization fixing
$\mathrm{cl}(B)$ pointwise. -/
theorem exists_stationaryIndep (hfin : ∀ M ∈ C₀, Finite M)
    {A B C : Set (markedHyperbolicLimit hC₀)}
    (hAfin : A.Finite) (hBfin : B.Finite) (hBne : B.Nonempty) (hCfin : C.Finite) :
    ∃ (A' : Set (markedHyperbolicLimit hC₀))
      (hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
        (markedHyperbolicLimit hC₀).distinguished)
      (hA'B : markedClosure (markedHyperbolicLimit hC₀) (A' ∪ B) ∈
        (markedHyperbolicLimit hC₀).distinguished)
      (φ : MarkedMetricIso
        ((markedHyperbolicLimit hC₀).restrict
          (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B)) hAB)
        ((markedHyperbolicLimit hC₀).restrict
          (markedClosure (markedHyperbolicLimit hC₀) (A' ∪ B)) hA'B)),
      A'.Finite ∧ (∀ b : markedClosure (markedHyperbolicLimit hC₀) B,
        (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) ∧
      StationaryIndep hC₀ A' B C :=
  exists_markedStationaryIndep (limit_props hC₀).1 (limit_props hC₀).2.2
    (limit_props_finite hC₀ hfin) hAfin hBfin hBne hCfin
    (stationaryIndepAmalgam_mem_markedDeltaClosureClass hC₀)

/-- **Proposition 5.2 (5)**: stationarity of `StationaryIndep` (uniqueness of
independent realizations over $\mathrm{cl}(B)$). -/
theorem StationaryIndep.iso_union
    {A B C D : Set (markedHyperbolicLimit hC₀)}
    {hAB : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished}
    {hDB : markedClosure (markedHyperbolicLimit hC₀) (D ∪ B) ∈
      (markedHyperbolicLimit hC₀).distinguished}
    (φ : MarkedMetricIso
      ((markedHyperbolicLimit hC₀).restrict
        (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B)) hAB)
      ((markedHyperbolicLimit hC₀).restrict
        (markedClosure (markedHyperbolicLimit hC₀) (D ∪ B)) hDB))
    (hFix : ∀ b : markedClosure (markedHyperbolicLimit hC₀) B,
      (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1)
    (hAC : StationaryIndep hC₀ A B C) (hDC : StationaryIndep hC₀ D B C) :
    ∃ (hABC : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B ∪ C) ∈
        (markedHyperbolicLimit hC₀).distinguished)
      (hDBC : markedClosure (markedHyperbolicLimit hC₀) (D ∪ B ∪ C) ∈
        (markedHyperbolicLimit hC₀).distinguished)
      (ψ : MarkedMetricIso
        ((markedHyperbolicLimit hC₀).restrict
          (markedClosure (markedHyperbolicLimit hC₀) (A ∪ B ∪ C)) hABC)
        ((markedHyperbolicLimit hC₀).restrict
          (markedClosure (markedHyperbolicLimit hC₀) (D ∪ B ∪ C)) hDBC)),
      (∀ x : markedClosure (markedHyperbolicLimit hC₀) (A ∪ B),
        (ψ ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩).1 = (φ x).1) ∧
      (∀ y : markedClosure (markedHyperbolicLimit hC₀) (B ∪ C),
        (ψ ⟨y.1, markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right) y.2⟩).1 =
          y.1) :=
  MarkedStationaryIndep.iso_union φ hFix hAC hDC

end MarkedLimitSIRBasic

/-! ### Unconditional Nontrivial Witnesses and Infinite-Class Counterexamples -/

section WitnessesAndCounterexamples

/-- Unconditional nontrivial witness in $\mathbb{H}_\delta$: for every $\delta \ge 0$, there exist
pairwise distinct points `a, b, c` in `markedHyperbolicLimit (isMarkedDeltaClass_finiteRatDist hδ)`
such that `{a}` is stationary independent from `{c}` over `{b}`. -/
theorem exists_nontrivial_stationaryIndep_finiteRatDist {δ : ℝ} (hδ : 0 ≤ δ) :
    let hC₀ := isMarkedDeltaClass_finiteRatDist hδ
    ∃ a b c : markedHyperbolicLimit hC₀,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ StationaryIndep hC₀ {a} {b} {c} := by
  let hC₀ := isMarkedDeltaClass_finiteRatDist hδ
  let H := markedHyperbolicLimit hC₀
  have hfin : ∀ M ∈ finiteRatDistDeltaHyperbolicMarkedClass.{0} δ, Finite M := fun _ hM ↦ hM.1
  let S2 : Set ℝ := {(0 : ℝ), (1 : ℝ)}
  have hhyp : Metric.IsDeltaHyperbolic S2 δ :=
    (Metric.isDeltaHyperbolic_real_zero.subtype S2).mono hδ
  have hrat : HasRatDist S2 := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
    rcases hu with rfl | hu1 <;> rcases hv with rfl | hv1
    · exact ⟨0, by simp⟩
    · rw [Set.mem_singleton_iff] at hv1; subst hv1
      refine ⟨1, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one, Rat.cast_one]
    · rw [Set.mem_singleton_iff] at hu1; subst hu1
      refine ⟨1, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_one, Rat.cast_one]
    · rw [Set.mem_singleton_iff] at hu1 hv1; subst hu1; subst hv1
      exact ⟨0, by simp⟩
  have hfinS2 : Finite S2 := ((Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)).to_subtype
  have hneS2 : Nonempty S2 := ⟨⟨0, Or.inl rfl⟩⟩
  let A2 : MarkedMetricSpace.{0} := mkFiniteDeltaClosedMarkedSpace.{0} S2 δ
  have hA2_mem : A2 ∈ finiteRatDistDeltaHyperbolicMarkedClass.{0} δ :=
    ⟨hfinS2, hneS2, hhyp, hrat, rfl⟩
  obtain ⟨e⟩ := (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).2.2.2.1 A2 hA2_mem
  let p0 : A2 := (⟨0, Or.inl rfl⟩ : S2)
  let p1 : A2 := (⟨1, Or.inr rfl⟩ : S2)
  let x₀ : H := e p0
  let y₀ : H := e p1
  have hxy1 : dist x₀ y₀ = 1 := by
    rw [e.dist_eq]
    change dist (⟨0, Or.inl rfl⟩ : S2) (⟨1, Or.inr rfl⟩ : S2) = 1
    rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one]
  have hxy_ne : x₀ ≠ y₀ := fun h ↦ by
    have h0 : dist x₀ y₀ = 0 := by rw [h, dist_self]
    linarith
  obtain ⟨A', hxy_m, hA'y_m, φ, hA'fin, hFix, hIndA'⟩ :=
    exists_stationaryIndep hC₀ hfin (Set.finite_singleton x₀) (Set.finite_singleton y₀)
      (Set.singleton_nonempty y₀) (Set.finite_singleton x₀)
  have hx₀y₀_m : markedClosure H ({x₀} ∪ {y₀}) = {x₀, y₀} := by
    have hRange : Set.range e = {x₀, y₀} := by
      ext z; constructor
      · rintro ⟨⟨t, rfl | ht1⟩, rfl⟩
        · exact Or.inl rfl
        · rw [Set.mem_singleton_iff] at ht1; subst ht1; exact Or.inr rfl
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have hDist : ({x₀, y₀} : Set H) ∈ H.distinguished := hRange ▸ e.range_mem_distinguished
    simpa only [Set.singleton_union] using markedClosure_of_mem_distinguished hDist
  have hx₀_sub : x₀ ∈ markedClosure H ({x₀} ∪ {y₀}) := by rw [hx₀y₀_m]; exact Or.inl rfl
  let a : H := (φ ⟨x₀, hx₀_sub⟩).1
  have ha_mem : a ∈ markedClosure H (A' ∪ {y₀}) := (φ ⟨x₀, hx₀_sub⟩).2
  have hy₀_mem : y₀ ∈ markedClosure H {y₀} := subset_markedClosure _ rfl
  have ha_dist : dist a y₀ = 1 := by
    have h1 := φ.dist_eq ⟨x₀, hx₀_sub⟩ ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩
    change dist a (φ ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩).1 = dist x₀ y₀ at h1
    rw [hFix ⟨y₀, hy₀_mem⟩] at h1
    exact h1.trans hxy1
  have hay_ne : a ≠ y₀ := fun h ↦ by rw [h, dist_self] at ha_dist; norm_num at ha_dist
  have ha_sub_A' : ({a} : Set H) ⊆ markedClosure H (A' ∪ {y₀}) :=
    Set.singleton_subset_iff.mpr ha_mem
  have hInd_a : StationaryIndep hC₀ {a} {y₀} {x₀} := by
    have hA'y_eq : markedClosure H ({a} ∪ {y₀}) = markedClosure H (A' ∪ {y₀}) := by
      refine Set.Subset.antisymm
        (markedClosure_subset hA'y_m
          (Set.union_subset ha_sub_A'
            (Set.subset_union_right.trans (subset_markedClosure _)))) ?_
      have hay_m := markedClosure_mem_distinguished_limit hC₀ hfin
        ((Set.finite_singleton a).union (Set.finite_singleton y₀)) ⟨a, Or.inl rfl⟩
      have hPre : ((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹' markedClosure H ({a} ∪ {y₀}) ∈
          (H.restrict (markedClosure H (A' ∪ {y₀})) hA'y_m).distinguished := by
        change Subtype.val '' _ ∈ H.distinguished
        have hImg : Subtype.val ''
            (((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹' markedClosure H ({a} ∪ {y₀})) =
            markedClosure H ({a} ∪ {y₀}) ∩ markedClosure H (A' ∪ {y₀}) := by
          ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨hw, w.2⟩,
            by rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz2⟩, hz1, rfl⟩⟩
        rw [hImg]
        exact H.inter_mem hay_m hA'y_m ⟨a, subset_markedClosure _ (Or.inl rfl), ha_mem⟩
      have hPull := (φ.symm.image_mem_distinguished_iff _).mpr hPre
      change Subtype.val '' _ ∈ H.distinguished at hPull
      have hSub_x0 : x₀ ∈ Subtype.val ''
          (φ.symm '' (((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹'
            markedClosure H ({a} ∪ {y₀}))) :=
        ⟨⟨x₀, hx₀_sub⟩, ⟨⟨a, ha_mem⟩, subset_markedClosure _ (Or.inl rfl),
          φ.symm_apply_apply _⟩, rfl⟩
      let yL : H.restrict (markedClosure H ({x₀} ∪ {y₀})) hxy_m :=
        ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩
      let yR : H.restrict (markedClosure H (A' ∪ {y₀})) hA'y_m :=
        ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩
      have hSub_y0 : y₀ ∈ Subtype.val ''
          (φ.symm '' (((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹'
            markedClosure H ({a} ∪ {y₀}))) := by
        refine ⟨yL, ⟨yR, subset_markedClosure _ (Or.inr rfl), ?_⟩, rfl⟩
        exact φ.injective ((φ.apply_symm_apply yR).trans (Subtype.ext (hFix ⟨y₀, hy₀_mem⟩)).symm)
      have hAll := markedClosure_subset hPull (Set.union_subset
        (Set.singleton_subset_iff.mpr hSub_x0) (Set.singleton_subset_iff.mpr hSub_y0))
      intro z hz
      let zR : H.restrict (markedClosure H (A' ∪ {y₀})) hA'y_m := ⟨z, hz⟩
      obtain ⟨v, ⟨u, hu, huv⟩, hvz⟩ := hAll (φ.symm zR).2
      have huz : u = zR := φ.symm.injective (huv.trans (Subtype.ext hvz))
      change zR.1 ∈ markedClosure H ({a} ∪ {y₀})
      rwa [← huz]
    have hA'yx_eq : markedClosure H ({a} ∪ {y₀} ∪ {x₀}) = markedClosure H (A' ∪ {y₀} ∪ {x₀}) := by
      have hm1 := markedClosure_mem_distinguished_limit hC₀ hfin
        ((hA'fin.union (Set.finite_singleton y₀)).union (Set.finite_singleton x₀))
        ⟨x₀, Or.inr rfl⟩
      have hm2 := markedClosure_mem_distinguished_limit hC₀ hfin
        (((Set.finite_singleton a).union (Set.finite_singleton y₀)).union
          (Set.finite_singleton x₀))
        ⟨x₀, Or.inr rfl⟩
      refine Set.Subset.antisymm (markedClosure_subset hm1 ?_) (markedClosure_subset hm2 ?_)
      · exact Set.union_subset (Set.union_subset
          (ha_sub_A'.trans (markedClosure_mono Set.subset_union_left))
          ((Set.subset_union_right.trans Set.subset_union_left).trans (subset_markedClosure _)))
          (Set.subset_union_right.trans (subset_markedClosure _))
      · exact Set.union_subset
          (((subset_markedClosure (A' ∪ {y₀})).trans hA'y_eq.symm.subset).trans
            (markedClosure_mono Set.subset_union_left))
          (Set.subset_union_right.trans (subset_markedClosure _))
    rw [stationaryIndep_iff_dist_eq hC₀ hfin] at hIndA' ⊢
    rcases hIndA' with ⟨_, hBfin', hBne', hCfin', hUn', hProp'⟩
    refine ⟨Set.finite_singleton a, hBfin', hBne', hCfin', ?_, fun hB_dc ↦ ⟨fun x hx y hy ↦ ?_, ?_⟩⟩
    · change markedClosure H ({a} ∪ {y₀} ∪ {x₀}) =
        markedClosure H ({a} ∪ {y₀}) ∪ markedClosure H ({y₀} ∪ {x₀})
      rw [hA'yx_eq, hA'y_eq]; exact hUn'
    · change x ∈ markedClosure H ({a} ∪ {y₀}) at hx
      rw [hA'y_eq] at hx
      exact (hProp' hB_dc).1 x hx y hy
    · intro hB hAB hBC S
      let am₁ := stationaryIndepAmalgam hC₀ hB hAB hBC
      let am₂ := stationaryIndepAmalgam hC₀ hB hA'y_m hBC
      let φId := restrictCongrEq H hAB hA'y_m hA'y_eq
      let φB := restrictCongrEq H hB hB rfl
      let φC := restrictCongrEq H hBC hBC rfl
      have hA₁ : IsDeltaClosed δ (Set.range (restrictInclEmb H hB hAB
          (markedClosure_mono Set.subset_union_right))) :=
        range_restrictInclEmb_deltaClosed hC₀ hB hAB (markedClosure_mono Set.subset_union_right)
      have hA₂ : IsDeltaClosed δ (Set.range (restrictInclEmb H hB hBC
          (markedClosure_mono Set.subset_union_left))) :=
        range_restrictInclEmb_deltaClosed hC₀ hB hBC (markedClosure_mono Set.subset_union_left)
      have hB₁ : IsDeltaClosed δ (Set.range (restrictInclEmb H hB hA'y_m
          (markedClosure_mono Set.subset_union_right))) :=
        range_restrictInclEmb_deltaClosed hC₀ hB hA'y_m (markedClosure_mono Set.subset_union_right)
      have hB₂ : IsDeltaClosed δ (Set.range (restrictInclEmb H hB hBC
          (markedClosure_mono Set.subset_union_left))) :=
        range_restrictInclEmb_deltaClosed hC₀ hB hBC (markedClosure_mono Set.subset_union_left)
      let α : MarkedMetricIso am₁ am₂ :=
        canonicalAmalgamMarkedCongr hA₁ hA₂ hB₁ hB₂ φB φId φC (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hGlue : ∀ w : am₁,
          stationaryIndepGlue hC₀ hB hA'y_m hBC (α w) =
            stationaryIndepGlue hC₀ hB hAB hBC w := fun w ↦ by
        rcases stationaryIndepAmalgam_union_eq_univ hC₀ hB hAB hBC w with ⟨u, rfl⟩ | ⟨v, rfl⟩
        · have h1 := canonicalAmalgamMarkedCongr_inl hA₁ hA₂ hB₁ hB₂ φB φId φC
            (fun _ ↦ rfl) (fun _ ↦ rfl) u
          change stationaryIndepGlue hC₀ hB hA'y_m hBC
            (α (stationaryIndepInl hC₀ hB hAB hBC u)) =
            stationaryIndepGlue hC₀ hB hAB hBC (stationaryIndepInl hC₀ hB hAB hBC u)
          have h1' : α (stationaryIndepInl hC₀ hB hAB hBC u) =
              stationaryIndepInl hC₀ hB hA'y_m hBC (φId u) := h1
          rw [h1', stationaryIndepGlue_inl, stationaryIndepGlue_inl]; rfl
        · have h1 := canonicalAmalgamMarkedCongr_inr hA₁ hA₂ hB₁ hB₂ φB φId φC
            (fun _ ↦ rfl) (fun _ ↦ rfl) v
          change stationaryIndepGlue hC₀ hB hA'y_m hBC
            (α (stationaryIndepInr hC₀ hB hAB hBC v)) =
            stationaryIndepGlue hC₀ hB hAB hBC (stationaryIndepInr hC₀ hB hAB hBC v)
          have h1' : α (stationaryIndepInr hC₀ hB hAB hBC v) =
              stationaryIndepInr hC₀ hB hA'y_m hBC (φC v) := h1
          rw [h1', stationaryIndepGlue_inr, stationaryIndepGlue_inr]; rfl
      have hImg : stationaryIndepGlue hC₀ hB hA'y_m hBC '' (α '' S) =
          stationaryIndepGlue hC₀ hB hAB hBC '' S := by
        ext z; simp only [Set.mem_image]; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (hGlue w).symm⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨α w, ⟨w, hw, rfl⟩, hGlue w⟩
      rw [← α.image_mem_distinguished_iff S, (hProp' hB_dc).2 hB hA'y_m hBC (α '' S), hImg]
  have hy₀_cl : markedClosure H {y₀} = {y₀} := by
    have hSin : ({y₀} : Set H) ∈ H.distinguished := by
      have hEq : ({y₀} : Set H) = e '' ({p1} : Set _) := Set.image_singleton.symm
      rw [hEq, e.image_mem_distinguished_iff]
      exact isDeltaClosed_singleton hδ p1
    exact markedClosure_of_mem_distinguished hSin
  have hB_dc := isDeltaClosed_markedClosure hC₀ hfin (Set.finite_singleton y₀)
    (Set.singleton_nonempty y₀)
  have hDist := ((stationaryIndep_iff_dist_eq hC₀ hfin).mp hInd_a).2.2.2.2.2 hB_dc |>.1
    a (subset_markedClosure _ (Or.inl rfl)) x₀ (subset_markedClosure _ (Or.inr rfl))
  have hg_eq : ∀ z, Metric.gate (markedClosure H {y₀}) hB_dc.isGated z = y₀ := fun z ↦ by
    have hmem := Metric.gate_mem (markedClosure H {y₀}) hB_dc.isGated z
    exact Set.mem_singleton_iff.mp ((Set.ext_iff.mp hy₀_cl _).mp hmem)
  rw [hg_eq a, hg_eq x₀, dist_self, add_zero] at hDist
  have hax_ne : a ≠ x₀ := fun h ↦ by
    have h0 : dist a x₀ = 0 := by rw [h, dist_self]
    have hyx : dist y₀ x₀ = 1 := by rw [dist_comm, hxy1]
    linarith
  exact ⟨a, y₀, x₀, hay_ne, hxy_ne.symm, hax_ne, hInd_a⟩

/-- Unconditional joint-hypothesis witness theorem for `StationaryIndep` under
`(∀ M ∈ C₀, Finite M)` on nontrivial pairwise distinct elements `a, b, c`. -/
theorem exists_nontrivial_stationaryIndep {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (C₀ : Set MarkedMetricSpace.{0}) (hC₀ : IsMarkedDeltaClass δ C₀),
      (∀ M ∈ C₀, Finite M) ∧
      ∃ a b c : markedHyperbolicLimit hC₀,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ StationaryIndep hC₀ {a} {b} {c} :=
  ⟨finiteRatDistDeltaHyperbolicMarkedClass.{0} δ, isMarkedDeltaClass_finiteRatDist hδ,
    fun _ hM ↦ hM.1, exists_nontrivial_stationaryIndep_finiteRatDist hδ⟩

private lemma realRationalInterval_Icc_mem {δ : ℝ} (hδ : 0 ≤ δ)
    (f : MarkedMetricEmb realRationalIntervalMarkedSpace (realIntervalHyperbolicLimit hδ))
    {q r : ℚ} (hqr : q ≤ r) :
    ((f : ℝ → realIntervalHyperbolicLimit hδ) ''
        (Set.Icc (q : ℝ) (r : ℝ) : Set ℝ)) ∈
      (realIntervalHyperbolicLimit hδ).distinguished := by
  have hmem : (Set.Icc (q : ℝ) (r : ℝ) : Set ℝ) ∈
      realRationalIntervalMarkedSpace.distinguished :=
    Or.inr ⟨q, r, hqr, rfl⟩
  exact (f.image_mem_distinguished_iff _).mpr hmem

private lemma markedClosure_realInterval_singleton_sqrt_two {δ : ℝ} (hδ : 0 ≤ δ)
    (f : MarkedMetricEmb realRationalIntervalMarkedSpace (realIntervalHyperbolicLimit hδ)) :
    markedClosure (realIntervalHyperbolicLimit hδ) {f (Real.sqrt 2)} = {f (Real.sqrt 2)} := by
  let fℝ : ℝ → realIntervalHyperbolicLimit hδ := f
  refine Set.Subset.antisymm ?_ (subset_markedClosure _)
  intro y hy
  have h0_lt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_lt_2 : Real.sqrt 2 < (2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h02_mem : (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ)) ∈
      (realIntervalHyperbolicLimit hδ).distinguished :=
    realRationalInterval_Icc_mem hδ f (by norm_num : (0 : ℚ) ≤ 2)
  have hx_mem02 : fℝ (Real.sqrt 2) ∈
      fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ) :=
    ⟨Real.sqrt 2, ⟨by simp [h0_lt.le], by simp [h_lt_2.le]⟩, rfl⟩
  obtain ⟨t, ht02, hyt⟩ := markedClosure_subset h02_mem
    (Set.singleton_subset_iff.mpr hx_mem02) hy
  have ht_eq : t = Real.sqrt 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with ht | ht
    · obtain ⟨q, htq, hq_sqrt⟩ := exists_rat_btwn ht
      have hq2 : q ≤ 2 := by exact_mod_cast (hq_sqrt.trans h_lt_2).le
      have hq2_mem : (fℝ '' (Set.Icc (q : ℝ) ((2 : ℚ) : ℝ) : Set ℝ)) ∈
          (realIntervalHyperbolicLimit hδ).distinguished :=
        realRationalInterval_Icc_mem hδ f hq2
      have hx_mem : fℝ (Real.sqrt 2) ∈ fℝ '' (Set.Icc (q : ℝ) ((2 : ℚ) : ℝ) : Set ℝ) :=
        ⟨Real.sqrt 2, ⟨hq_sqrt.le, by simp [h_lt_2.le]⟩, rfl⟩
      obtain ⟨s, hs, hfs⟩ := markedClosure_subset hq2_mem
        (Set.singleton_subset_iff.mpr hx_mem) hy
      have hst : s = t := f.injective (hfs.trans hyt.symm)
      linarith [hs.1]
    · obtain ⟨r, hsqrt_r, hrt⟩ := exists_rat_btwn ht
      have h0r : (0 : ℚ) ≤ r := by exact_mod_cast (h0_lt.le.trans hsqrt_r.le)
      have h0r_mem : (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) (r : ℝ) : Set ℝ)) ∈
          (realIntervalHyperbolicLimit hδ).distinguished :=
        realRationalInterval_Icc_mem hδ f h0r
      have hx_mem : fℝ (Real.sqrt 2) ∈ fℝ '' (Set.Icc ((0 : ℚ) : ℝ) (r : ℝ) : Set ℝ) :=
        ⟨Real.sqrt 2, ⟨by simp [h0_lt.le], hsqrt_r.le⟩, rfl⟩
      obtain ⟨s, hs, hfs⟩ := markedClosure_subset h0r_mem
        (Set.singleton_subset_iff.mpr hx_mem) hy
      have hst : s = t := f.injective (hfs.trans hyt.symm)
      linarith [hs.2]
  exact Set.mem_singleton_iff.mpr (hyt.symm.trans (congrArg fℝ ht_eq))

/-- **Counterexample to Corollary 5.1 without finiteness**:
in `H = realIntervalHyperbolicLimit hδ` (Example 3.17(iii)), the singleton `{f √2}` of an
irrational point along an embedded copy of `ℝ` has `markedClosure H {f √2} = {f √2}`, which does
not belong to `H.distinguished`. -/
theorem not_markedClosure_mem_distinguished_realIntervalHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ x : realIntervalHyperbolicLimit hδ,
      markedClosure (realIntervalHyperbolicLimit hδ) {x} = {x} ∧
      markedClosure (realIntervalHyperbolicLimit hδ) {x} ∉
        (realIntervalHyperbolicLimit hδ).distinguished := by
  let hC₀ := isMarkedDeltaClass_realRationalInterval hδ
  obtain ⟨f₀⟩ := (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).2.2.2.1
    realRationalIntervalMarkedSpace rfl
  let f : MarkedMetricEmb realRationalIntervalMarkedSpace (realIntervalHyperbolicLimit hδ) := f₀
  refine ⟨f (Real.sqrt 2), markedClosure_realInterval_singleton_sqrt_two hδ f, fun hmem ↦ ?_⟩
  rw [markedClosure_realInterval_singleton_sqrt_two hδ f,
    ← isMetricTripodCenter_realIntervalHyperbolicLimit_iff hδ (f (Real.sqrt 2)),
    isMetricTripodCenter_realRationalIntervalEmb_iff hδ f (Real.sqrt 2)] at hmem
  obtain ⟨q, hq⟩ := hmem
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- Existential refutation of Corollary 5.1 for general
`IsMarkedDeltaClass δ C₀`: without `(∀ M ∈ C₀, Finite M)`, there exist `C₀`
(`IsMarkedDeltaClass δ C₀`) and a nonempty finite subset `A` of `markedHyperbolicLimit hC₀` whose
`markedClosure` is not distinguished. -/
theorem exists_isMarkedDeltaClass_not_markedClosure_mem {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (C₀ : Set MarkedMetricSpace.{0}) (hC₀ : IsMarkedDeltaClass δ C₀)
      (A : Set (markedHyperbolicLimit hC₀)),
      A.Finite ∧ A.Nonempty ∧
      markedClosure (markedHyperbolicLimit hC₀) A ∉ (markedHyperbolicLimit hC₀).distinguished := by
  obtain ⟨x, -, hx⟩ := not_markedClosure_mem_distinguished_realIntervalHyperbolicLimit hδ
  exact ⟨{realRationalIntervalMarkedSpace}, isMarkedDeltaClass_realRationalInterval hδ,
    {x}, Set.finite_singleton x, Set.singleton_nonempty x, hx⟩

/-- Refutation of Proposition 5.2(4) (`exists_stationaryIndep`) and empty-set independence without
`(∀ M ∈ C₀, Finite M)`: on `realIntervalHyperbolicLimit hδ`, taking `B = {f √2}` makes
`markedClosure H B ∉ H.distinguished`, so neither `StationaryIndep hC₀ ∅ B ∅` nor
`exists_stationaryIndep` holds. -/
theorem exists_isMarkedDeltaClass_not_exists_stationaryIndep {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (C₀ : Set MarkedMetricSpace.{0}) (hC₀ : IsMarkedDeltaClass δ C₀)
      (B : Set (markedHyperbolicLimit hC₀)),
      B.Finite ∧ B.Nonempty ∧
      ¬ StationaryIndep hC₀ ∅ B ∅ ∧
      ¬ ∃ (A' : Set (markedHyperbolicLimit hC₀))
          (hAB : markedClosure (markedHyperbolicLimit hC₀) (B ∪ B) ∈
            (markedHyperbolicLimit hC₀).distinguished)
          (hA'B : markedClosure (markedHyperbolicLimit hC₀) (A' ∪ B) ∈
            (markedHyperbolicLimit hC₀).distinguished)
          (φ : MarkedMetricIso
            ((markedHyperbolicLimit hC₀).restrict
              (markedClosure (markedHyperbolicLimit hC₀) (B ∪ B)) hAB)
            ((markedHyperbolicLimit hC₀).restrict
              (markedClosure (markedHyperbolicLimit hC₀) (A' ∪ B)) hA'B)),
          A'.Finite ∧ (∀ b : markedClosure (markedHyperbolicLimit hC₀) B,
            (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) ∧
          StationaryIndep hC₀ A' B B := by
  obtain ⟨x, -, hx⟩ := not_markedClosure_mem_distinguished_realIntervalHyperbolicLimit hδ
  refine ⟨{realRationalIntervalMarkedSpace}, isMarkedDeltaClass_realRationalInterval hδ,
    {x}, Set.finite_singleton x, Set.singleton_nonempty x, ?_, ?_⟩
  · rintro ⟨_, _, _, _, hB, -⟩
    exact hx hB
  · rintro ⟨_, hAB, -⟩
    rw [Set.union_self] at hAB
    exact hx hAB

/-- Refutation of Proposition 5.2(2) monotonicity (`StationaryIndep hC₀ A B (C ∪ D) →
StationaryIndep hC₀ A B C`) without `(∀ M ∈ C₀, Finite M)`: in `realIntervalHyperbolicLimit hδ`,
`StationaryIndep hC₀ ∅ {f 0} ({f √2} ∪ {f 2})` holds (with closures `{f 0}` and `f '' [0, 2]`),
whereas `StationaryIndep hC₀ ∅ {f 0} {f √2}` fails because `markedClosure H {f 0, f √2} =
f '' [0, √2] ∉ H.distinguished`. -/
theorem exists_isMarkedDeltaClass_not_stationaryIndep_mono_right {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (C₀ : Set MarkedMetricSpace.{0}) (hC₀ : IsMarkedDeltaClass δ C₀)
      (A B C D : Set (markedHyperbolicLimit hC₀)),
      A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧ D.Finite ∧
      StationaryIndep hC₀ A B (C ∪ D) ∧ ¬ StationaryIndep hC₀ A B C := by
  let hC₀ := isMarkedDeltaClass_realRationalInterval hδ
  obtain ⟨f₀⟩ := (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).2.2.2.1
    realRationalIntervalMarkedSpace rfl
  let f : MarkedMetricEmb realRationalIntervalMarkedSpace (markedHyperbolicLimit hC₀) := f₀
  let fℝ : ℝ → markedHyperbolicLimit hC₀ := f
  let z₀ : markedHyperbolicLimit hC₀ := fℝ 0
  let x : markedHyperbolicLimit hC₀ := fℝ (Real.sqrt 2)
  let z₂ : markedHyperbolicLimit hC₀ := fℝ 2
  have h0_lt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_lt_2 : Real.sqrt 2 < (2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hz₀_dist : ({z₀} : Set (markedHyperbolicLimit hC₀)) ∈
      (markedHyperbolicLimit hC₀).distinguished := by
    have hEq : ({z₀} : Set (markedHyperbolicLimit hC₀)) = fℝ '' ({0} : Set ℝ) :=
      Set.image_singleton.symm
    rw [hEq]
    exact (f.image_mem_distinguished_iff ({0} : Set ℝ)).mpr
      (singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨0, Rat.cast_zero.symm⟩)
  have hcl_z₀ : markedClosure (markedHyperbolicLimit hC₀) {z₀} = {z₀} :=
    markedClosure_of_mem_distinguished hz₀_dist
  have h02_mem : (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ)) ∈
      (markedHyperbolicLimit hC₀).distinguished :=
    realRationalInterval_Icc_mem hδ f (by norm_num : (0 : ℚ) ≤ 2)
  have hsub02 : ({z₀} ∪ ({x} ∪ {z₂}) : Set (markedHyperbolicLimit hC₀)) ⊆
      fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ) := by
    rintro w (rfl | rfl | rfl)
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    · exact ⟨Real.sqrt 2, ⟨by simp [h0_lt.le], by simp [h_lt_2.le]⟩, rfl⟩
    · exact ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hcl_0x2 : markedClosure (markedHyperbolicLimit hC₀) ({z₀} ∪ ({x} ∪ {z₂})) =
      fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ) := by
    refine Set.Subset.antisymm (markedClosure_subset h02_mem hsub02) ?_
    intro w hw
    rw [mem_markedClosure_iff]
    intro B hB hSubB
    have hInter : (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ))) ∈
        (markedHyperbolicLimit hC₀).distinguished :=
      (markedHyperbolicLimit hC₀).inter_mem hB h02_mem
        ⟨z₀, hSubB (Or.inl rfl), ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    have hPreImg : fℝ '' (fℝ ⁻¹' (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ)))) =
        B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ)) :=
      Set.image_preimage_eq_iff.mpr (Set.inter_subset_right.trans (Set.image_subset_range fℝ _))
    have hPreMem : fℝ ⁻¹' (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ))) ∈
        realRationalIntervalMarkedSpace.distinguished :=
      (f.image_mem_distinguished_iff _).mp (hPreImg.symm ▸ hInter)
    have h0_pre : (0 : ℝ) ∈ fℝ ⁻¹' (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ))) :=
      ⟨hSubB (Or.inl rfl), ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    have h2_pre : (2 : ℝ) ∈ fℝ ⁻¹' (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ))) :=
      ⟨hSubB (Or.inr (Or.inr rfl)), ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    obtain ⟨t, ht, rfl⟩ := hw
    have ht_pre : t ∈ fℝ ⁻¹' (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ))) := by
      rcases (show (fℝ ⁻¹' (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ))) :
            Set ℝ) = Set.univ ∨
          ∃ q r : ℚ, q ≤ r ∧
            (fℝ ⁻¹' (B ∩ (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) ((2 : ℚ) : ℝ) : Set ℝ))) : Set ℝ) =
            Set.Icc (q : ℝ) (r : ℝ) from hPreMem) with hU | ⟨q, r, _, hI⟩
      · rw [hU]; trivial
      · rw [hI] at h0_pre h2_pre ⊢
        have ht1 : (0 : ℝ) ≤ t := by exact_mod_cast ht.1
        have ht2 : t ≤ (2 : ℝ) := by exact_mod_cast ht.2
        exact ⟨h0_pre.1.trans ht1, ht2.trans h2_pre.2⟩
    exact ht_pre.1
  have hz₀_cl_mem : z₀ ∈ markedClosure (markedHyperbolicLimit hC₀) {z₀} :=
    subset_markedClosure _ rfl
  have hInd : StationaryIndep hC₀ ∅ {z₀} ({x} ∪ {z₂}) := by
    rw [stationaryIndep_iff]
    have hB_m : markedClosure (markedHyperbolicLimit hC₀) {z₀} ∈
        (markedHyperbolicLimit hC₀).distinguished := by
      rw [hcl_z₀]; exact hz₀_dist
    have hAB_m : markedClosure (markedHyperbolicLimit hC₀) (∅ ∪ {z₀}) ∈
        (markedHyperbolicLimit hC₀).distinguished := by
      rw [Set.empty_union]; exact hB_m
    have hBC_m : markedClosure (markedHyperbolicLimit hC₀) ({z₀} ∪ ({x} ∪ {z₂})) ∈
        (markedHyperbolicLimit hC₀).distinguished := by
      rw [hcl_0x2]; exact h02_mem
    have hABC_m : markedClosure (markedHyperbolicLimit hC₀) (∅ ∪ {z₀} ∪ ({x} ∪ {z₂})) ∈
        (markedHyperbolicLimit hC₀).distinguished := by
      rw [Set.empty_union]; exact hBC_m
    have hSurj : Surjective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) := fun w ↦ by
      rcases stationaryIndepAmalgam_union_eq_univ hC₀ hB_m hAB_m hBC_m w with
        ⟨u, rfl⟩ | ⟨v, rfl⟩
      · have hu_mem : u.1 ∈ markedClosure (markedHyperbolicLimit hC₀) {z₀} := by
          simpa [Set.empty_union] using u.2
        have hu_eq : u.1 = z₀ :=
          Set.mem_singleton_iff.mp (by rw [hcl_z₀] at hu_mem; exact hu_mem)
        have hz₀_BC : z₀ ∈ markedClosure (markedHyperbolicLimit hC₀) ({z₀} ∪ ({x} ∪ {z₂})) :=
          subset_markedClosure _ (Or.inl rfl)
        refine ⟨⟨z₀, hz₀_BC⟩, ?_⟩
        have h1 := stationaryIndepInl_comp_eq_inr_comp hC₀ hB_m hAB_m hBC_m ⟨z₀, hz₀_cl_mem⟩
        have hu_sub : u = restrictInclEmb (markedHyperbolicLimit hC₀) hB_m hAB_m
            (markedClosure_mono Set.subset_union_right) ⟨z₀, hz₀_cl_mem⟩ :=
          Subtype.ext hu_eq
        rw [hu_sub, h1]
        rfl
      · exact ⟨v, rfl⟩
    have hBij : Bijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) :=
      ⟨(stationaryIndepInr hC₀ hB_m hAB_m hBC_m).isometry.injective, hSurj⟩
    refine ⟨Set.finite_empty, Set.finite_singleton z₀, Set.singleton_nonempty z₀,
      (Set.finite_singleton x).union (Set.finite_singleton z₂),
      hB_m, hAB_m, hBC_m, hABC_m, ?_, ?_, ?_⟩
    · let Am := stationaryIndepAmalgam hC₀ hB_m hAB_m hBC_m
      let eR := stationaryIndepInr hC₀ hB_m hAB_m hBC_m
      let φR₀ : (markedHyperbolicLimit hC₀).restrict
          (markedClosure (markedHyperbolicLimit hC₀) ({z₀} ∪ ({x} ∪ {z₂}))) hBC_m ≃ᵢ Am :=
        { toEquiv := Equiv.ofBijective eR hBij
          isometry_toFun := eR.isometry }
      let φR := φR₀.symm
      have hφR_iso : MarkedMetricIso Am
          ((markedHyperbolicLimit hC₀).restrict
            (markedClosure (markedHyperbolicLimit hC₀) ({z₀} ∪ ({x} ∪ {z₂}))) hBC_m) :=
        { toIsometryEquiv := φR
          map_distinguished_iff := fun S ↦ by
            have hImg : eR '' (φR '' S : Set _) = S := by
              ext w; simp only [Set.mem_image]; constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                change φR₀ (φR₀.symm y) ∈ S
                rwa [φR₀.apply_symm_apply]
              · intro hw
                refine ⟨φR w, ⟨w, hw, rfl⟩, ?_⟩
                exact φR₀.apply_symm_apply w
            rw [← eR.image_mem_distinguished_iff (φR '' S), hImg] }
      exact hφR_iso.trans
        (restrictCongrEq (markedHyperbolicLimit hC₀) hBC_m hABC_m (by rw [Set.empty_union]))
    · intro u
      have hu_mem : u.1 ∈ markedClosure (markedHyperbolicLimit hC₀) {z₀} := by
        simpa [Set.empty_union] using u.2
      have hu_eq : u.1 = z₀ := Set.mem_singleton_iff.mp (by rw [hcl_z₀] at hu_mem; exact hu_mem)
      have hz₀_BC : z₀ ∈ markedClosure (markedHyperbolicLimit hC₀) ({z₀} ∪ ({x} ∪ {z₂})) :=
        subset_markedClosure _ (Or.inl rfl)
      have h1 := stationaryIndepInl_comp_eq_inr_comp hC₀ hB_m hAB_m hBC_m ⟨z₀, hz₀_cl_mem⟩
      have hu_sub : u = restrictInclEmb (markedHyperbolicLimit hC₀) hB_m hAB_m
          (markedClosure_mono Set.subset_union_right) ⟨z₀, hz₀_cl_mem⟩ :=
        Subtype.ext hu_eq
      change ((restrictCongrEq (markedHyperbolicLimit hC₀) hBC_m hABC_m (by rw [Set.empty_union]))
        ((Equiv.ofBijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) hBij).symm
          (stationaryIndepInl hC₀ hB_m hAB_m hBC_m u))).1 = u.1
      rw [hu_sub, h1]
      have h2 : (Equiv.ofBijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) hBij).symm
          (stationaryIndepInr hC₀ hB_m hAB_m hBC_m ⟨z₀, hz₀_BC⟩) = ⟨z₀, hz₀_BC⟩ :=
        hBij.injective
          ((Equiv.ofBijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) hBij).apply_symm_apply _)
      have h2' : (Equiv.ofBijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) hBij).symm
          (stationaryIndepInr hC₀ hB_m hAB_m hBC_m
            (restrictInclEmb (markedHyperbolicLimit hC₀) hB_m hBC_m
              (markedClosure_mono Set.subset_union_left) ⟨z₀, hz₀_cl_mem⟩)) =
          ⟨z₀, hz₀_BC⟩ := h2
      rw [h2']; rfl
    · intro v
      change ((restrictCongrEq (markedHyperbolicLimit hC₀) hBC_m hABC_m (by rw [Set.empty_union]))
        ((Equiv.ofBijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) hBij).symm
          (stationaryIndepInr hC₀ hB_m hAB_m hBC_m v))).1 = v.1
      have h2 : (Equiv.ofBijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) hBij).symm
          (stationaryIndepInr hC₀ hB_m hAB_m hBC_m v) = v :=
        hBij.injective
          ((Equiv.ofBijective (stationaryIndepInr hC₀ hB_m hAB_m hBC_m) hBij).apply_symm_apply _)
      rw [h2]; rfl
  have hNotInd : ¬ StationaryIndep hC₀ ∅ {z₀} {x} := by
    rintro ⟨_, _, _, _, _, _, _, hABC, -⟩
    have hEq : (∅ ∪ {z₀} ∪ {x} : Set (markedHyperbolicLimit hC₀)) = {z₀, x} := by
      ext w; simp [or_comm]
    rw [hEq] at hABC
    set S := markedClosure (markedHyperbolicLimit hC₀) {z₀, x}
    have hS_sub : S ⊆ fℝ '' (Set.Icc (0 : ℝ) (Real.sqrt 2) : Set ℝ) := by
      intro w hw
      obtain ⟨t, ht02, rfl⟩ := markedClosure_subset h02_mem (fun u hu ↦ by
        rcases hu with rfl | rfl
        · exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
        · exact ⟨Real.sqrt 2, ⟨by simp [h0_lt.le], by simp [h_lt_2.le]⟩, rfl⟩) hw
      refine ⟨t, ⟨by exact_mod_cast ht02.1, ?_⟩, rfl⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hsqrt_r, hrt⟩ := exists_rat_btwn hlt
      have h0r : (0 : ℚ) ≤ r := by exact_mod_cast (h0_lt.le.trans hsqrt_r.le)
      have h0r_mem : (fℝ '' (Set.Icc ((0 : ℚ) : ℝ) (r : ℝ) : Set ℝ)) ∈
          (markedHyperbolicLimit hC₀).distinguished :=
        realRationalInterval_Icc_mem hδ f h0r
      obtain ⟨s, hs, hfs⟩ := markedClosure_subset h0r_mem (fun u hu ↦ by
        rcases hu with rfl | rfl
        · exact ⟨0, ⟨by norm_num, by simp [h0_lt.le.trans hsqrt_r.le]⟩, rfl⟩
        · exact ⟨Real.sqrt 2, ⟨by simp [h0_lt.le], hsqrt_r.le⟩, rfl⟩) hw
      have hst : s = t := f.injective hfs
      linarith [hs.2]
    have hPreImg : fℝ '' (fℝ ⁻¹' S) = S :=
      Set.image_preimage_eq_iff.mpr (hS_sub.trans (Set.image_subset_range fℝ _))
    have hPreMem : fℝ ⁻¹' S ∈ realRationalIntervalMarkedSpace.distinguished :=
      (f.image_mem_distinguished_iff _).mp (hPreImg.symm ▸ hABC)
    have hx_pre : Real.sqrt 2 ∈ fℝ ⁻¹' S := subset_markedClosure _ (Or.inr rfl)
    rcases (show (fℝ ⁻¹' S : Set ℝ) = Set.univ ∨
        ∃ q r : ℚ, q ≤ r ∧ (fℝ ⁻¹' S : Set ℝ) = Set.Icc (q : ℝ) (r : ℝ)
        from hPreMem) with hU | ⟨q, r, _, hI⟩
    · have h2_in : fℝ 2 ∈ S := by change (2 : ℝ) ∈ fℝ ⁻¹' S; rw [hU]; trivial
      obtain ⟨t, ht, hft⟩ := hS_sub h2_in
      have ht2 : t = 2 := f.injective hft
      linarith [ht.2]
    · rw [hI] at hx_pre
      have hne : Real.sqrt 2 ≠ (r : ℝ) := fun h ↦ irrational_sqrt_two ⟨r, h.symm⟩
      have hlt : Real.sqrt 2 < (r : ℝ) := lt_of_le_of_ne hx_pre.2 hne
      have hr_in : fℝ (r : ℝ) ∈ S := by
        change (r : ℝ) ∈ fℝ ⁻¹' S; rw [hI]; exact ⟨hx_pre.1.trans hx_pre.2, le_rfl⟩
      obtain ⟨t, ht, hft⟩ := hS_sub hr_in
      have htr : t = (r : ℝ) := f.injective hft
      linarith [ht.2]
  exact ⟨{realRationalIntervalMarkedSpace}, hC₀, ∅, {z₀}, {x}, {z₂},
    Set.finite_empty, Set.finite_singleton z₀, Set.singleton_nonempty z₀,
    Set.finite_singleton x, Set.finite_singleton z₂, hInd, hNotInd⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2502_14813
